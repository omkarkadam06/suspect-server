'use strict';
const http = require('http');
const os = require('os');
const { WebSocketServer } = require('ws');
const crypto = require('crypto');
const PORT = Number(process.env.PORT) || 8080;
const MIN_PLAYERS = Number(process.env.MIN_PLAYERS) || 3; // set MIN_PLAYERS=2 for testing with 2 phones

const TABLE = { x: 340, y: 260 }, PANEL = { x: 520, y: 1040 };
const MAP_W = 2000, MAP_H = 1200;
const SPOTS = [
  { x: 150, y: 220 }, { x: 960, y: 230 }, { x: 1700, y: 230 },
  { x: 170, y: 900 }, { x: 960, y: 980 }, { x: 1700, y: 980 },
];
const ROOMS = [
  ['Cafeteria', 80, 80, 520, 360], ['Medbay', 760, 80, 400, 360], ['Weapons', 1320, 80, 600, 360],
  ['Electrical', 80, 760, 520, 360], ['Storage', 760, 760, 400, 360], ['Navigation', 1320, 760, 600, 360],
];

const roomAt = (x, y) => {
  for (const [n, rx, ry, w, h] of ROOMS) if (x >= rx && x <= rx + w && y >= ry && y <= ry + h) return n;
  return 'Hallway';
};
const dist = (a, b) => Math.hypot(a.x - b.x, a.y - b.y);
const clamp = (v, lo, hi) => Math.max(lo, Math.min(hi, v));
const shuffle = (a) => {
  for (let i = a.length - 1; i > 0; i--) {
    const j = Math.floor(Math.random() * (i + 1));
    [a[i], a[j]] = [a[j], a[i]];
  }
  return a;
};

const rooms = new Map();
let nextId = 1;

const send = (p, o) => { if (p.ws.readyState === 1) p.ws.send(JSON.stringify(o)); };
const bcast = (r, o, except) => {
  const s = JSON.stringify(o);
  for (const p of r.players.values()) if (p.id !== except && p.ws.readyState === 1) p.ws.send(s);
};
const pub = (p) => ({ id: p.id, name: p.name, color: p.color, hat: p.hat });
const lobbyInfo = (r) => ({ code: r.code, hostId: r.hostId, settings: r.settings, players: [...r.players.values()].map(pub) });

function genCode() {
  const c = 'ABCDEFGHJKLMNPQRSTUVWXYZ23456789';
  let s;
  do { s = ''; for (let i = 0; i < 6; i++) s += c[Math.floor(Math.random() * c.length)]; } while (rooms.has(s));
  return s;
}

function newRoom(code, host, settings) {
  return {
    code, hostId: host.id, settings, players: new Map(), state: 'lobby',
    lights: true, lightsTimer: null, bodies: [], meeting: null, timers: [],
    tasksDone: 0, totalTasks: 0,
  };
}

function addPlayer(r, p, m) {
  let name = String(m.name || 'Player').replace(/[^\w \-]/g, '').trim().slice(0, 10) || 'Player';
  const names = new Set([...r.players.values()].map((x) => x.name));
  const base = name; let n = 2;
  while (names.has(name)) name = base.slice(0, 8) + n++;
  const used = new Set([...r.players.values()].map((x) => x.color));
  let color = Number.isInteger(m.color) && m.color >= 0 && m.color < 12 ? m.color : 0;
  if (used.has(color)) for (let i = 0; i < 12; i++) if (!used.has(i)) { color = i; break; }
  Object.assign(p, { name, color, hat: clamp(Number(m.hat) | 0, 0, 9), room: r });
  r.players.set(p.id, p);
}

function after(r, ms, fn) {
  const t = setTimeout(() => { if (rooms.get(r.code) === r) fn(); }, ms);
  r.timers.push(t);
}
function clearTimers(r) { r.timers.forEach(clearTimeout); r.timers = []; }
function destroyRoom(r) { clearTimers(r); clearTimeout(r.lightsTimer); rooms.delete(r.code); }

// ───────── game flow ─────────
function startGame(r) {
  const list = [...r.players.values()];
  const n = list.length;
  const impCount = Math.min(r.settings.impostors, n >= 7 ? 2 : 1);
  const order = shuffle([...list]);
  order.forEach((p, i) => { p.imp = i < impCount; });
  const impIds = list.filter((p) => p.imp).map((p) => p.id);
  const now = Date.now();
  list.forEach((p, i) => {
    const a = (2 * Math.PI * i) / n;
    p.x = TABLE.x + Math.cos(a) * 130; p.y = TABLE.y + Math.sin(a) * 130; p.f = 1; p.m = 0;
    p.alive = true; p.done = new Set(); p.emergency = 1; p.voted = false; p.vote = null;
    p.killReadyAt = now + (r.settings.killCd + 5) * 1000;
    p.sabReadyAt = now + 20000;
    p.tasks = shuffle([0, 1, 2, 3, 4, 5]).slice(0, 3);
  });
  r.totalTasks = list.filter((p) => !p.imp).length * 3;
  r.tasksDone = 0; r.state = 'playing'; r.lights = true; r.bodies = []; r.meeting = null;
  const players = list.map(pub);
  for (const p of list) {
    send(p, {
      t: 'start', you: p.id, players, imp: p.imp,
      mates: p.imp ? impIds.filter((x) => x !== p.id) : [],
      tasks: p.tasks, totalTasks: r.totalTasks, settings: { killCd: r.settings.killCd },
    });
  }
}

function checkWin(r) {
  if (r.state === 'ended') return true;
  let imps = 0, good = 0;
  for (const p of r.players.values()) if (p.alive) (p.imp ? imps++ : good++);
  if (imps === 0) { endGame(r, true, 'All impostors were eliminated'); return true; }
  if (good <= imps) { endGame(r, false, 'Impostors outnumber the crew'); return true; }
  return false;
}

function endGame(r, crewWon, reason) {
  if (r.state === 'ended') return;
  r.state = 'ended'; clearTimers(r); clearTimeout(r.lightsTimer);
  const roles = {};
  for (const p of r.players.values()) roles[p.id] = p.imp;
  bcast(r, { t: 'end', crewWon, reason, roles });
}

function startMeeting(r, caller, body) {
  if (r.state !== 'playing') return;
  clearTimers(r);
  r.state = 'meeting';
  for (const p of r.players.values()) { p.voted = false; p.vote = null; }
  r.meeting = { phase: 'splash', resolving: false };
  bcast(r, { t: 'meeting', caller: caller.id, body: body ? { victim: body.victim, room: body.room } : null });
  after(r, 3000, () => setPhase(r, 'discuss', 30));
}

function setPhase(r, name, secs) {
  if (!r.meeting) return;
  r.meeting.phase = name;
  bcast(r, { t: 'phase', name, secs });
  if (name === 'discuss') after(r, secs * 1000, () => setPhase(r, 'vote', 20));
  if (name === 'vote') after(r, secs * 1000, () => resolveVotes(r));
}

function maybeResolveEarly(r) {
  if (!r.meeting || r.meeting.phase !== 'vote' || r.meeting.resolving) return;
  const alive = [...r.players.values()].filter((x) => x.alive);
  if (alive.every((x) => x.voted)) after(r, 1500, () => resolveVotes(r));
}

function resolveVotes(r) {
  const mt = r.meeting;
  if (!mt || mt.resolving) return;
  mt.resolving = true; mt.phase = 'result';
  const alive = [...r.players.values()].filter((x) => x.alive);
  const votes = {}, tally = {};
  let skips = 0;
  for (const v of alive) {
    votes[v.id] = v.vote;
    if (v.vote == null) skips++; else tally[v.vote] = (tally[v.vote] || 0) + 1;
  }
  let best = 0, top = null, tie = false;
  for (const [id, n] of Object.entries(tally)) {
    if (n > best) { best = n; top = id; tie = false; } else if (n === best) tie = true;
  }
  let ejected = null, wasImp = null;
  if (top && !tie && skips < best) {
    const e = r.players.get(top);
    if (e) { e.alive = false; ejected = e.id; wasImp = e.imp; }
  }
  bcast(r, { t: 'result', votes, ejected, wasImp });
  after(r, 10500, () => afterMeeting(r));
}

function afterMeeting(r) {
  clearTimers(r);
  r.meeting = null; r.bodies = []; r.state = 'playing';
  if (checkWin(r)) return;
  const alive = [...r.players.values()].filter((x) => x.alive);
  const pos = {};
  alive.forEach((x, i) => {
    const a = (2 * Math.PI * i) / alive.length;
    x.x = TABLE.x + Math.cos(a) * 140; x.y = TABLE.y + Math.sin(a) * 140;
    pos[x.id] = [Math.round(x.x), Math.round(x.y)];
    x.killReadyAt = Math.max(x.killReadyAt, Date.now() + 10000);
  });
  bcast(r, { t: 'resume', pos });
}

function leave(p) {
  const r = p.room;
  if (!r) return;
  p.room = null;
  r.players.delete(p.id);
  if (r.players.size === 0) { destroyRoom(r); return; }
  if (r.state === 'lobby') {
    if (r.hostId === p.id) r.hostId = r.players.keys().next().value;
    bcast(r, { t: 'lobby', ...lobbyInfo(r) });
    return;
  }
  if (r.state === 'ended') return;
  p.alive = false;
  bcast(r, { t: 'left', id: p.id, name: p.name });
  if (r.state === 'playing') checkWin(r);
  else if (r.state === 'meeting') maybeResolveEarly(r);
}

// ───────── message handling ─────────
function handle(p, m) {
  const r = p.room;
  switch (m.t) {
    case 'create': {
      if (r) return;
      const s = m.settings || {};
      const settings = {
        max: clamp((Number(s.max) | 0) || 8, 2, 10),
        impostors: clamp((Number(s.impostors) | 0) || 1, 1, 2),
        killCd: clamp((Number(s.killCd) | 0) || 20, 10, 30),
      };
      const room = newRoom(genCode(), p, settings);
      rooms.set(room.code, room);
      addPlayer(room, p, m);
    send(p, { t: 'joined', you: p.id, token: p.token, ...lobbyInfo(room) });
      break;
    }
    case 'join': {
      if (r) return;
      const room = rooms.get(String(m.code || '').toUpperCase().trim());
      if (!room) return send(p, { t: 'error', msg: 'Room not found. Check the code.' });
      if (room.state !== 'lobby') return send(p, { t: 'error', msg: 'That game already started.' });
      if (room.players.size >= room.settings.max) return send(p, { t: 'error', msg: 'Room is full.' });
      addPlayer(room, p, m);
      send(p, { t: 'joined', you: p.id, ...lobbyInfo(room) });
      bcast(room, { t: 'lobby', ...lobbyInfo(room) }, p.id);
      break;
    }
    case 'start': {
      if (!r || r.state !== 'lobby' || r.hostId !== p.id) return;
            for (const x of [...r.players.values()]) if (x.offline) leave(x); // do not start with players who are away
      if (r.players.size < MIN_PLAYERS) return send(p, { t: 'error', msg: `Need at least ${MIN_PLAYERS} players.` });
      startGame(r);
      break;
    }
    case 'leave': leave(p); break;
        case 'rejoin': {
      if (r) return; // this socket is already in a room
      const room = rooms.get(String(m.code || '').toUpperCase().trim());
      let old = null;
      if (room) for (const x of room.players.values()) if (x.id === m.id && x.token && x.token === m.token) old = x;
      if (!old) return send(p, { t: 'error', msg: 'Room not found. Check the code.' });
      clearTimeout(old.grace);
      old.offline = false;
      const stale = old.ws;
      old.ws = p.ws;
      try { if (stale !== p.ws) stale.terminate(); } catch {}
      p.redirect = old; // this socket now belongs to the returning player
      send(old, { t: 'joined', you: old.id, token: old.token, ...lobbyInfo(room) });
      break;
    }
    case 'pos': {
      if (!r || r.state !== 'playing') return;
      const x = Number(m.x), y = Number(m.y);
      if (!Number.isFinite(x) || !Number.isFinite(y)) return;
      p.x = clamp(x, 0, MAP_W); p.y = clamp(y, 0, MAP_H);
      p.f = m.f ? 1 : 0; p.m = m.m ? 1 : 0;
      break;
    }
    case 'kill': {
      if (!r || r.state !== 'playing' || !p.imp || !p.alive) return;
      const now = Date.now();
      if (now < p.killReadyAt - 1500) return;
      const v = r.players.get(m.target);
      if (!v || !v.alive || v.imp || v === p) return;
      if (dist(p, v) > 160) return;
      p.killReadyAt = now + r.settings.killCd * 1000;
      v.alive = false;
      r.bodies.push({ victim: v.id, x: v.x, y: v.y, room: roomAt(v.x, v.y) });
      bcast(r, { t: 'killed', victim: v.id, killer: p.id, x: Math.round(v.x), y: Math.round(v.y) });
      p.x = v.x; p.y = v.y;
      checkWin(r);
      break;
    }
    case 'task': {
      if (!r || r.state !== 'playing' || p.imp) return;
      const i = m.i;
      if (!p.tasks.includes(i) || p.done.has(i)) return;
      if (Math.hypot(p.x - SPOTS[i].x, p.y - SPOTS[i].y) > 280) return;
      p.done.add(i); r.tasksDone++;
      bcast(r, { t: 'progress', done: r.tasksDone, total: r.totalTasks });
      if (r.tasksDone >= r.totalTasks) endGame(r, true, 'All tasks completed!');
      break;
    }
    case 'report': {
      if (!r || r.state !== 'playing' || !p.alive) return;
      const b = r.bodies.find((x) => dist(p, x) < 190);
      if (b) startMeeting(r, p, b);
      break;
    }
    case 'emergency': {
      if (!r || r.state !== 'playing' || !p.alive || p.emergency <= 0) return;
      if (dist(p, TABLE) > 190) return;
      p.emergency--;
      startMeeting(r, p, null);
      break;
    }
    case 'sabotage': {
      if (!r || r.state !== 'playing' || !p.imp || !p.alive || !r.lights) return;
      const now = Date.now();
      if (now < p.sabReadyAt - 1000) return;
      p.sabReadyAt = now + 40000; r.lights = false;
      bcast(r, { t: 'lights', on: false });
      clearTimeout(r.lightsTimer);
      r.lightsTimer = setTimeout(() => {
        if (rooms.get(r.code) === r && !r.lights) { r.lights = true; bcast(r, { t: 'lights', on: true }); }
      }, 45000);
      break;
    }
    case 'fixlights': {
      if (!r || r.state !== 'playing' || p.imp || r.lights) return;
      if (dist(p, PANEL) > 220) return;
      r.lights = true; clearTimeout(r.lightsTimer);
      bcast(r, { t: 'lights', on: true });
      break;
    }
    case 'chat': {
      if (!r || r.state !== 'meeting' || !r.meeting || r.meeting.phase !== 'discuss' || !p.alive) return;
      const now = Date.now();
      if (p.lastChat && now - p.lastChat < 400) return;
      p.lastChat = now;
      const text = String(m.text || '').trim().slice(0, 120);
      if (text) bcast(r, { t: 'chat', from: p.id, text });
      break;
    }
    case 'vote': {
      if (!r || r.state !== 'meeting' || !r.meeting || r.meeting.phase !== 'vote' || !p.alive || p.voted) return;
      let target = null;
      if (m.target != null) {
        const v = r.players.get(m.target);
        if (!v || !v.alive || v === p) return;
        target = v.id;
      }
      p.voted = true; p.vote = target;
      bcast(r, { t: 'voted', id: p.id });
      maybeResolveEarly(r);
      break;
    }
  }
}

// ───────── server ─────────
const server = http.createServer((req, res) => { res.writeHead(200); res.end('Suspect server is running\n'); });
const wss = new WebSocketServer({ server, maxPayload: 4096 });

const GRACE_MS = 120000; // how long a lobby seat is kept after a connection drops

function onSocketClosed(p, ws) {
  if (p.ws !== ws) return; // an old socket closing after a successful rejoin
  const r = p.room;
  if (r && r.state === 'lobby') {
    p.offline = true;
    clearTimeout(p.grace);
    p.grace = setTimeout(() => { if (p.offline) leave(p); }, GRACE_MS);
  } else {
    leave(p);
  }
}

wss.on('connection', (ws) => {
  let p = { id: 'p' + nextId++, token: crypto.randomBytes(8).toString('hex'), ws, room: null };
  ws.isAlive = true;
  ws.on('pong', () => { ws.isAlive = true; });
  ws.on('message', (raw) => {
    let m;
    try { m = JSON.parse(raw); } catch { return; }
    if (m && typeof m === 'object') {
      try { handle(p, m); } catch (e) { console.error(e); }
      if (p.redirect) p = p.redirect; // this socket now belongs to a player who rejoined
    }
  });
  ws.on('close', () => onSocketClosed(p, ws));
  ws.on('error', () => {});
});

setInterval(() => {
  for (const r of rooms.values()) {
    if (r.state !== 'playing') continue;
    bcast(r, { t: 'snap', p: [...r.players.values()].map((p) => [p.id, Math.round(p.x), Math.round(p.y), p.f, p.m]) });
  }
}, 80);

setInterval(() => {
  wss.clients.forEach((ws) => {
    if (!ws.isAlive) return ws.terminate();
    ws.isAlive = false; ws.ping();
  });
}, 30000);

server.listen(PORT, '0.0.0.0', () => {
  console.log(`Suspect server listening on port ${PORT} (min players: ${MIN_PLAYERS})`);
  for (const list of Object.values(os.networkInterfaces()))
    for (const i of list || []) if (i.family === 'IPv4' && !i.internal) console.log(`  Phones on the same Wi-Fi use:  ws://${i.address}:${PORT}`);
});
