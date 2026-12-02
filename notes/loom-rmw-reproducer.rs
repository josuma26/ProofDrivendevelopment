#![cfg(loom)]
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
