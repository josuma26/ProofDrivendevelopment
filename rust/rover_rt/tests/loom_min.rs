//! Kept as documentation: loom reports a C11-impossible outcome for an RMW that races with another
//! thread's store, followed by a load after join (e=false, l=false). Every loom version tried
//! (0.5.6, 0.7.0–0.7.3) agrees, so loom is not used for the E-stop flag; shuttle and Miri cover it.
//! Run with `RUSTFLAGS="--cfg loom --cfg loom_repro"` to see it.
#![cfg(all(loom, loom_repro))]
use loom::sync::{Arc, atomic::{AtomicBool, Ordering}};
#[test]
fn early_swap_load_after_join() {
    loom::model(|| {
        let f = Arc::new(AtomicBool::new(false));
        let t = { let f = f.clone(); loom::thread::spawn(move || f.store(true, Ordering::SeqCst)) };
        let e = f.swap(false, Ordering::SeqCst);
        t.join().unwrap();
        let l = f.load(Ordering::SeqCst);
        assert!(e || l, "e={e} l={l}");
    });
}
