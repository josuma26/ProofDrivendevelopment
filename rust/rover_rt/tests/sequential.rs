//! Single-threaded sanity checks (std).
#![cfg(not(any(loom, feature = "shuttle")))]
use rover_rt::*;

#[test]
fn estop_then_cycle_stops() {
    let sh = Shared::new(2);
    let mut c = Controller {
        gate: cmdlink::Gate { operator: 1, max_speed: 3, last_seq: 0, stopped: false },
        stop_pending: false, vel: 0,
        lim: rover::supervisor::Limits { v_max: 3, v_slow: 1, d_stop: 2, d_slow: 5 },
        pos: vec![0, 0], heading: vec![65536, 0],
    };
    press_estop(&sh);
    let s = control_cycle(&sh, &mut c, 100);
    eprintln!("speed {s} stopped {} pending {}", c.gate.stopped, c.stop_pending);
    assert!(c.gate.stopped);
}

#[test]
fn std_threads_stress() {
    use std::thread;
    for _ in 0..(if cfg!(miri) { 3 } else { 20000 }) {
        let sh = Arc::new(Shared::new(2));
        let es = { let sh = sh.clone(); thread::spawn(move || press_estop(&sh)) };
        let op = { let sh = sh.clone(); thread::spawn(move || { receive(&sh, cmdlink::Msg { sender: 1, seq: 1, kind: 0, value: 2 }); }) };
        let mut c = Controller {
            gate: cmdlink::Gate { operator: 1, max_speed: 3, last_seq: 0, stopped: false },
            stop_pending: false, vel: 0,
            lim: rover::supervisor::Limits { v_max: 3, v_slow: 1, d_stop: 2, d_slow: 5 },
            pos: vec![0, 0], heading: vec![65536, 0],
        };
        control_cycle(&sh, &mut c, 100);
        es.join().unwrap(); op.join().unwrap();
        for _ in 0..4 { control_cycle(&sh, &mut c, 100); }
        assert!(c.gate.stopped);
    }
}
