//! Command link between an untrusted network and a robot's motor controller
//! (design/cmdlink.md): a bounded FIFO queue, a gate (authentication, replay protection,
//! input validation, E-stop latch) and the controller step.

pub const MOVE: u8 = 0;
pub const STOP: u8 = 1;
pub const RESET: u8 = 2;

#[derive(Clone, Copy)]
pub struct Msg {
    pub sender: u32,
    pub seq: u64,
    pub kind: u8,
    pub value: i64,
}

/// Ring buffer: `buf.len()` is the capacity; the contents are the `len` slots starting at `head`
/// (wrapping around).
pub struct Queue {
    pub buf: Vec<Msg>,
    pub head: usize,
    pub len: usize,
}

pub fn queue_new(cap: usize) -> Queue {
    let mut buf: Vec<Msg> = Vec::new();
    let mut i = 0;
    while i < cap {
        buf.push(Msg { sender: 0, seq: 0, kind: 0, value: 0 });
        i += 1;
    }
    Queue { buf, head: 0, len: 0 }
}

/// Add `m` at the back. Refused (returns false, queue unchanged) when full.
pub fn push(q: &mut Queue, m: Msg) -> bool {
    let cap = q.buf.len();
    if q.len >= cap {
        return false;
    }
    // index of the slot after the last element, without overflowing `head + len`
    let idx = if q.head >= cap - q.len { q.head - (cap - q.len) } else { q.head + q.len };
    q.buf[idx] = m;
    q.len += 1;
    true
}

/// Remove and return the oldest message, if any.
pub fn pop(q: &mut Queue) -> Option<Msg> {
    if q.len == 0 {
        return None;
    }
    let m = q.buf[q.head];
    q.head = if q.head + 1 == q.buf.len() { 0 } else { q.head + 1 };
    q.len -= 1;
    Some(m)
}

pub struct Gate {
    pub operator: u32,
    pub max_speed: i64,
    pub last_seq: u64,
    pub stopped: bool,
}

/// Decide whether `m` may drive the motor. Returns the commanded velocity if accepted.
pub fn accept(g: &mut Gate, m: Msg) -> Option<i64> {
    if m.sender != g.operator {
        return None;
    }
    if m.seq <= g.last_seq {
        return None;
    }
    if m.kind == STOP {
        g.last_seq = m.seq;
        g.stopped = true;
        return Some(0);
    }
    if m.kind == RESET {
        g.last_seq = m.seq;
        g.stopped = false;
        return Some(0);
    }
    if m.kind != MOVE || g.stopped {
        return None;
    }
    // `-m.value` would overflow for i64::MIN (found by tools/pdd falsify); compare against
    // `-max_speed` instead, which cannot overflow because max_speed >= 0.
    if m.value > g.max_speed || m.value < -g.max_speed {
        return None;
    }
    g.last_seq = m.seq;
    Some(m.value)
}

/// Whether the stop is latched (for callers outside this crate).
pub fn is_stopped(g: &Gate) -> bool {
    g.stopped
}

/// E-stop button handler (runs on the controller, never blocked by the queue).
pub fn emergency_stop(g: &mut Gate) {
    g.stopped = true;
}

/// One controller step: a pending E-stop first, otherwise the oldest queued message.
pub fn step(q: &mut Queue, g: &mut Gate, stop_pending: &mut bool, vel: &mut i64) {
    if *stop_pending {
        emergency_stop(g);
        *vel = 0;
        *stop_pending = false;
        return;
    }
    match pop(q) {
        None => {}
        Some(m) => match accept(g, m) {
            Some(v) => *vel = v,
            None => {}
        },
    }
}
