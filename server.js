'use strict';
// Brydż online – serwer bez zależności (Node 16+). Uruchom: node server.js
const http = require('http'), fs = require('fs'), path = require('path'), crypto = require('crypto');
const SEATS = ['N', 'E', 'S', 'W'], RANKS = '23456789TJQKA', STR = 'CDHSN';
const side = s => (s === 'N' || s === 'S') ? 'NS' : 'EW';
const nxt = s => SEATS[(SEATS.indexOf(s) + 1) % 4];
const par = s => SEATS[(SEATS.indexOf(s) + 2) % 4];
const SYM = { C: '♣', D: '♦', H: '♥', S: '♠', N: 'BA' };
const rooms = new Map();

const newRub = () => ({ below: { NS: 0, EW: 0 }, above: { NS: 0, EW: 0 }, sum: { NS: 0, EW: 0 }, games: { NS: 0, EW: 0 }, done: null });
const mkRoom = id => ({ id, players: new Map(), seats: { N: null, E: null, S: null, W: null }, queue: [], rub: newRub(), dealer: 0, D: null, log: [], t: Date.now() });
const nm = (R, s) => R.seats[s] ? R.players.get(R.seats[s]).name : s;
const sn = (R, sd) => sd === 'NS' ? nm(R, 'N') + ' + ' + nm(R, 'S') : nm(R, 'E') + ' + ' + nm(R, 'W');
const full = R => SEATS.every(s => R.seats[s]);

function shuffle(a) { for (let i = a.length - 1; i > 0; i--) { const j = crypto.randomInt(i + 1); [a[i], a[j]] = [a[j], a[i]]; } return a; }
function startDeal(R) {
  const d = []; for (const s of 'CDHS') for (const r of RANKS) d.push(r + s);
  shuffle(d); const hands = {}; SEATS.forEach((s, i) => hands[s] = d.slice(i * 13, i * 13 + 13));
  R.D = { phase: 'bid', hands, dealer: SEATS[R.dealer], bids: [], turn: SEATS[R.dealer], trick: [], n: 0, tricks: { NS: 0, EW: 0 }, shown: false, contract: null, result: null };
}
const isBid = c => /^\d/.test(c);
function legalBids(D, seat) {
  const L = ['P'];
  const lb = [...D.bids].reverse().find(b => b.c !== 'P');
  const lastBid = [...D.bids].reverse().find(b => isBid(b.c));
  const min = lastBid ? (+lastBid.c[0] - 1) * 5 + STR.indexOf(lastBid.c[1]) + 1 : 0;
  for (let l = 1; l <= 7; l++) for (let i = 0; i < 5; i++) if ((l - 1) * 5 + i >= min) L.push(l + STR[i]);
  if (lb && isBid(lb.c) && side(lb.seat) !== side(seat)) L.push('X');
  if (lb && lb.c === 'X' && side(lb.seat) !== side(seat)) L.push('XX');
  return L;
}
function doBid(R, seat, c) {
  const D = R.D; D.bids.push({ seat, c }); D.turn = nxt(seat);
  const b = D.bids;
  if (b.length === 4 && b.every(x => x.c === 'P')) {
    R.log.push('Wszyscy pas – nowe rozdanie'); R.dealer = (R.dealer + 1) % 4; startDeal(R); return;
  }
  if (b.length >= 4 && b.slice(-3).every(x => x.c === 'P') && b.some(x => isBid(x.c))) {
    let li = b.length - 1; while (!isBid(b[li].c)) li--;
    const last = b[li], strain = last.c[1];
    let dbl = 0; for (let i = li + 1; i < b.length; i++) { if (b[i].c === 'X') dbl = 1; if (b[i].c === 'XX') dbl = 2; }
    const declarer = b.find(x => isBid(x.c) && x.c[1] === strain && side(x.seat) === side(last.seat)).seat;
    D.contract = { level: +last.c[0], strain, dbl, declarer };
    D.dummy = par(declarer); D.turn = nxt(declarer); D.phase = 'play';
  }
}
const ctl = D => D.turn === D.dummy ? D.contract.declarer : D.turn;
function legalCards(D) {
  const hand = D.hands[D.turn], tr = D.trick.length === 4 ? [] : D.trick;
  if (!tr.length) return hand;
  const has = hand.filter(c => c[1] === tr[0].card[1]);
  return has.length ? has : hand;
}
function playCard(R, card) {
  const D = R.D; if (D.trick.length === 4) D.trick = [];
  D.hands[D.turn] = D.hands[D.turn].filter(c => c !== card);
  D.trick.push({ seat: D.turn, card });
  D.shown = true;
  if (D.trick.length < 4) { D.turn = nxt(D.turn); return; }
  const trump = D.contract.strain === 'N' ? null : D.contract.strain, led = D.trick[0].card[1];
  let best = D.trick[0];
  for (const t of D.trick.slice(1)) {
    const bs = best.card[1], ts = t.card[1];
    if ((ts === bs && RANKS.indexOf(t.card[0]) > RANKS.indexOf(best.card[0])) || (ts === trump && bs !== trump)) best = t;
  }
  D.tricks[side(best.seat)]++; D.turn = best.seat; D.n++;
  if (D.n === 13) finishDeal(R);
}
function finishDeal(R) {
  const D = R.D, K = D.contract, sd = side(K.declarer), op = sd === 'NS' ? 'EW' : 'NS', U = R.rub;
  const vul = U.games[sd] > 0, need = 6 + K.level, made = D.tricks[sd];
  const add = (s, b, a) => { U.below[s] += b; U.above[s] += a; U.sum[s] += b + a; };
  const tag = `${K.level}${SYM[K.strain]}${['', ' X', ' XX'][K.dbl]} (${nm(R, K.declarer)})`;
  let txt, pts;
  if (made >= need) {
    const per = 'HSN'.includes(K.strain) ? 30 : 20, ov = made - need;
    const below = (K.level * per + (K.strain === 'N' ? 10 : 0)) * [1, 2, 4][K.dbl];
    let above = K.dbl === 0 ? ov * per : ov * (vul ? 200 : 100) * K.dbl;
    above += 50 * K.dbl;
    if (K.level === 6) above += vul ? 750 : 500;
    if (K.level === 7) above += vul ? 1500 : 1000;
    add(sd, below, above); pts = below + above;
    txt = `${tag}: wpadło${ov ? ' +' + ov : ''}, ${pts} pkt dla ${sn(R, sd)}`;
    if (U.below[sd] >= 100) { U.games[sd]++; U.below.NS = U.below.EW = 0; txt += ' – GEM!'; }
  } else {
    const u = need - made; let p = 0;
    for (let i = 1; i <= u; i++) p += K.dbl === 0 ? (vul ? 100 : 50) : (vul ? (i === 1 ? 200 : 300) : (i === 1 ? 100 : i <= 3 ? 200 : 300)) * K.dbl;
    add(op, 0, p);
    txt = `${tag}: -${u}, ${p} pkt dla ${sn(R, op)}`;
  }
  if (U.games[sd] === 2) {
    const bonus = U.games[op] === 0 ? 700 : 500; add(sd, 0, bonus);
    U.done = { winner: sd, bonus }; txt += ` | ROBER dla ${sn(R, sd)} (+${bonus})`;
  }
  R.log.push(txt); D.result = txt; D.phase = 'done'; R.dealer = (R.dealer + 1) % 4;
}

// ---------- miejsca i kolejka ----------
function promote(R, except) {
  for (const s of ['S', 'N', 'E', 'W']) {
    if (R.seats[s]) continue;
    const i = R.queue.findIndex(t => t !== except && R.players.get(t).c.size > 0);
    if (i < 0) return;
    const [t] = R.queue.splice(i, 1); R.seats[s] = t; R.players.get(t).seat = s;
  }
}
function unseat(R, tok) {
  const p = R.players.get(tok); if (!p || !p.seat) return;
  R.seats[p.seat] = null; p.seat = null;
}
function tick(R) { if (full(R) && !R.D) startDeal(R); }

function act(b) {
  const R = rooms.get(b.r); if (!R) return; const p = R.players.get(b.t); if (!p) return;
  const D = R.D, seat = p.seat;
  if (b.a === 'sit' && SEATS.includes(b.v) && !R.seats[b.v] && (!seat || !D || D.phase === 'done')) {
    if (seat) unseat(R, b.t); else R.queue = R.queue.filter(t => t !== b.t);
    R.seats[b.v] = b.t; p.seat = b.v; tick(R);
  } else if (b.a === 'leave' && seat) {
    unseat(R, b.t); R.queue.push(b.t); promote(R, b.t); tick(R);
  } else if (b.a === 'kick' && SEATS.includes(b.v) && R.seats[b.v]) {
    const k = R.players.get(R.seats[b.v]);
    if (k.c.size === 0) { unseat(R, k.tok); R.players.delete(k.tok); promote(R); tick(R); }
  } else if (b.a === 'next' && seat && D && D.phase === 'done') {
    if (R.rub.done) R.rub = newRub();
    startDeal(R);
  } else if (b.a === 'bid' && seat && D && D.phase === 'bid' && full(R) && D.turn === seat && legalBids(D, seat).includes(b.v)) {
    doBid(R, seat, b.v);
  } else if (b.a === 'play' && seat && D && D.phase === 'play' && full(R) && ctl(D) === seat && legalCards(D).includes(b.v)) {
    playCard(R, b.v);
  } else return;
  broadcast(R);
}

function view(R, tok) {
  const p = R.players.get(tok), D = R.D, seat = p.seat, fu = full(R);
  const v = {
    me: { name: p.name, seat, q: R.queue.indexOf(tok) + 1 }, full: fu, seats: {}, queue: R.queue.map(t => R.players.get(t).name),
    rub: R.rub, log: R.log.slice(-6), sn: { NS: sn(R, 'NS'), EW: sn(R, 'EW') }, canSit: !seat || !D || D.phase === 'done', phase: D ? D.phase : 'wait'
  };
  for (const s of SEATS) { const t = R.seats[s]; v.seats[s] = t ? { name: R.players.get(t).name, on: R.players.get(t).c.size > 0, n: D ? D.hands[s].length : 0 } : null; }
  if (D) {
    Object.assign(v, { dealer: D.dealer, bids: D.bids, turn: D.turn, trick: D.trick, tricks: D.tricks, contract: D.contract, dummy: D.dummy, shown: D.shown, result: D.result });
    v.hands = {};
    if (seat) v.hands[seat] = D.hands[seat];
    if (D.shown && D.dummy) v.hands[D.dummy] = D.hands[D.dummy];
    if (D.phase === 'bid' && seat && fu && D.turn === seat) v.legalBids = legalBids(D, seat);
    if (D.phase === 'play' && seat && fu && ctl(D) === seat) { v.ctl = D.turn; v.legal = legalCards(D); }
  }
  return v;
}
function broadcast(R) {
  R.t = Date.now();
  for (const [tok, p] of R.players) {
    const data = 'data: ' + JSON.stringify(view(R, tok)) + '\n\n';
    for (const res of p.c) res.write(data);
  }
}

const INDEX = path.join(__dirname, 'index.html');
const server = http.createServer((req, res) => {
  const u = new URL(req.url, 'http://x');
  if (u.pathname === '/e') {
    const id = (u.searchParams.get('r') || '').toLowerCase(), tok = u.searchParams.get('t') || '';
    if (!/^[a-z0-9]{3,12}$/.test(id) || !/^[a-z0-9]{8,64}$/i.test(tok)) { res.writeHead(400); return res.end(); }
    const name = (u.searchParams.get('n') || 'Gracz').trim().slice(0, 20) || 'Gracz';
    let R = rooms.get(id); if (!R) rooms.set(id, R = mkRoom(id));
    let p = R.players.get(tok);
    if (!p) {
      p = { tok, name, seat: null, c: new Set() }; R.players.set(tok, p);
      const free = ['S', 'N', 'E', 'W'].find(s => !R.seats[s]);
      if (free && (!R.D || R.D.phase === 'done' || true)) { R.seats[free] = tok; p.seat = free; } else R.queue.push(tok);
    }
    p.name = name; p.c.add(res);
    res.writeHead(200, { 'Content-Type': 'text/event-stream', 'Cache-Control': 'no-cache', Connection: 'keep-alive', 'X-Accel-Buffering': 'no' });
    req.on('close', () => { p.c.delete(res); if (R.players.has(tok)) broadcast(R); });
    tick(R); broadcast(R);
  } else if (u.pathname === '/a' && req.method === 'POST') {
    let b = ''; req.on('data', c => { b += c; if (b.length > 5000) req.destroy(); });
    req.on('end', () => { try { act(JSON.parse(b)); } catch (e) { } res.writeHead(204); res.end(); });
  } else if (u.pathname === '/health') { res.end('ok'); }
  else { res.writeHead(200, { 'Content-Type': 'text/html; charset=utf-8' }); res.end(fs.readFileSync(INDEX)); }
});
setInterval(() => {
  for (const R of rooms.values()) for (const p of R.players.values()) for (const r of p.c) r.write(': ping\n\n');
  for (const [id, R] of rooms) if (Date.now() - R.t > 12 * 3600e3 && [...R.players.values()].every(p => !p.c.size)) rooms.delete(id);
}, 20000);

module.exports = { mkRoom, startDeal, legalBids, doBid, legalCards, playCard, ctl, full };
if (require.main === module) server.listen(process.env.PORT || 3000, () => console.log('Brydż online: port ' + (process.env.PORT || 3000)));
