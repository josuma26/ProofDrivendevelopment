//! Concurrency tests for the runtime. Every check is a model requirement observed on real threads:
//! the stop latch (rover R11), the speed limit (R14), operator-only motion (R15) and E-stop
//! handling (R22), plus "no deadlock / no data race" (loom checks those on every interleaving).
#![cfg(any(loom, feature = "shuttle"))]

use rover_rt::*;

#[cfg(loom)]
use loom::thread;
#[cfg(all(not(loom), feature = "shuttle"))]
use shuttle::thread;

const OP: u32 = 1;
const V: i64 = 3;

fn msg(sender: u32, seq: u64, kind: u8, value: i64) -> cmdlink::Msg {
    cmdlink::Msg { sender, seq, kind, value }
}

fn controller() -> Controller {
    Controller {
        gate: cmdlink::Gate { operator: OP, max_speed: V, last_seq: 0, stopped: false },
        stop_pending: false,
        vel: 0,
        lim: rover::supervisor::Limits { v_max: V, v_slow: 1, d_stop: 2, d_slow: 5 },
        pos: vec![0, 0],
        heading: vec![65536, 0],
    }
}

/// Operator sends a move, an attacker injects a forged move and replays the operator's message,
/// someone presses the E-stop, and the controller runs cycles; all concurrently.
#[cfg(all(not(loom), feature = "shuttle"))]
fn scenario(cycles_during: usize) {
    let sh = Arc::new(Shared::new(2));
    let op = { let sh = sh.clone(); thread::spawn(move || { receive(&sh, msg(OP, 1, 0, 2)); }) };
    let atk = { let sh = sh.clone(); thread::spawn(move || {
        receive(&sh, msg(2, 9, 0, 3));          // forged move
        receive(&sh, msg(OP, 1, 0, 2));         // replay of the operator's move
    }) };
    let es = { let sh = sh.clone(); thread::spawn(move || press_estop(&sh)) };
    let mut c = controller();
    let mut distance = 100;
    for _ in 0..cycles_during {
        let speed = control_cycle(&sh, &mut c, distance);
        check(&c, speed);
        distance -= speed;
    }
    op.join().unwrap(); atk.join().unwrap(); es.join().unwrap();
    // after every thread is done, drain the queue: the press has happened, so (R22) a cycle
    // handles it and the rover is stopped with speed 0; and (R11) it stays still
    for _ in 0..4 {
        let speed = control_cycle(&sh, &mut c, distance);
        check(&c, speed);
        distance -= speed;
    }
    assert!(c.gate.stopped, "E-stop press lost: rover not stopped after all threads finished");
    let before = c.pos.clone();
    let speed = control_cycle(&sh, &mut c, distance);
    assert_eq!(speed, 0, "stopped rover moving");
    assert_eq!(c.pos, before, "stopped rover changed position");
}

fn check(c: &Controller, speed: i64) {
    assert!((0..=V).contains(&speed), "speed {speed} outside [0, V_max]");
    if c.gate.stopped { assert_eq!(speed, 0, "stopped but speed {speed}"); }
    // only the operator's move (value 2) can ever make the rover move; the forged 3 must not
    if speed != 0 { assert!(speed <= 2, "speed {speed} exceeds every operator command"); }
    assert!(c.gate.last_seq <= 1, "attacker's sequence number accepted");
}

/// loom: concurrent senders vs the controller on the mutex-protected verified queue (no E-stop:
/// loom mis-models an RMW racing with a store, see tests/loom_min.rs).
#[cfg(loom)]
#[test]
fn loom_queue_interleavings() {
    let mut b = loom::model::Builder::new();
    b.preemption_bound = Some(3);
    b.check(|| {
        let sh = Arc::new(Shared::new(2));
        let op = { let sh = sh.clone(); thread::spawn(move || { receive(&sh, msg(OP, 1, 0, 2)); }) };
        let atk = { let sh = sh.clone(); thread::spawn(move || {
            receive(&sh, msg(2, 9, 0, 3)); receive(&sh, msg(OP, 1, 0, 2));
        }) };
        let mut c = controller();
        let mut distance = 100;
        for _ in 0..2 { let s = control_cycle(&sh, &mut c, distance); check(&c, s); distance -= s; }
        op.join().unwrap(); atk.join().unwrap();
        for _ in 0..3 { let s = control_cycle(&sh, &mut c, distance); check(&c, s); distance -= s; }
        // the operator's move was accepted exactly once (replay and forgery rejected)
        assert_eq!(c.gate.last_seq, 1);
    });
}

#[cfg(all(not(loom), feature = "shuttle"))]
#[test]
fn shuttle_random() {
    shuttle::check_random(|| scenario(3), 20_000);
}

#[cfg(all(not(loom), feature = "shuttle"))]
#[test]
fn shuttle_pct() {
    shuttle::check_pct(|| scenario(3), 20_000, 3);
}
