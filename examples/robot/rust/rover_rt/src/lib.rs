//! Runtime around the verified rover (design/rover.md, M5 T5.3c).
//!
//! The proofs (cmdlink, rover) are about single steps and assume that operator/attacker messages,
//! E-stop presses and control cycles happen *one at a time* (rover R2, review note G3). This crate
//! is the code that makes that true with real threads, and is therefore the trusted base:
//! * the verified queue lives behind one `Mutex`; `push` (receiver threads) and the controller's
//!   `rover::cycle` only ever touch it while holding the lock, so every run is equivalent to some
//!   sequential order of model actions;
//! * the E-stop button sets an `AtomicBool`; each control cycle atomically *takes* it (`swap`) and
//!   turns it into the cycle's `stop_pending`, so a press is never lost and is handled by the next
//!   cycle at the latest (rover R22).
//! It is tested exhaustively for small cases with loom (`RUSTFLAGS="--cfg loom" cargo test
//! --release`) and randomly for larger ones with shuttle (`cargo test --features shuttle`).

mod sync {
    #[cfg(loom)]
    pub use loom::sync::{atomic::{AtomicBool, Ordering}, Arc, Mutex};
    #[cfg(all(not(loom), feature = "shuttle"))]
    pub use shuttle::sync::{atomic::{AtomicBool, Ordering}, Arc, Mutex};
    #[cfg(all(not(loom), not(feature = "shuttle")))]
    pub use std::sync::{atomic::{AtomicBool, Ordering}, Arc, Mutex};
}
pub use sync::{Arc, Mutex};
use sync::{AtomicBool, Ordering};

/// State shared between threads.
pub struct Shared {
    pub queue: Mutex<cmdlink::Queue>,
    pub estop: AtomicBool,
}

impl Shared {
    pub fn new(capacity: usize) -> Shared {
        Shared { queue: Mutex::new(cmdlink::queue_new(capacity)), estop: AtomicBool::new(false) }
    }
}

/// Network receiver: offer a message to the queue (refused when full).
pub fn receive(sh: &Shared, m: cmdlink::Msg) -> bool {
    let mut q = sh.queue.lock().unwrap();
    cmdlink::push(&mut q, m)
}

/// E-stop button handler: callable from any thread at any time, never blocks.
pub fn press_estop(sh: &Shared) {
    sh.estop.store(true, Ordering::SeqCst);
}

/// State owned by the control loop.
pub struct Controller {
    pub gate: cmdlink::Gate,
    pub stop_pending: bool,
    pub vel: i64,
    pub lim: rover::supervisor::Limits,
    pub pos: Vec<i64>,
    pub heading: Vec<i64>,
}

/// Take a pending E-stop press, atomically.
#[cfg(not(mutant_lost_estop))]
fn take_estop(sh: &Shared) -> bool {
    sh.estop.swap(false, Ordering::AcqRel)
}

/// MUTANT (for validating the tests): check the flag, then clear it unconditionally ("reset the
/// request after looking at it"). A press that lands between the load and the store is lost.
#[cfg(mutant_lost_estop)]
fn take_estop(sh: &Shared) -> bool {
    let p = sh.estop.load(Ordering::SeqCst);
    sh.estop.store(false, Ordering::SeqCst);
    p
}

/// One control cycle with the given sensor reading; returns the motor speed.
pub fn control_cycle(sh: &Shared, c: &mut Controller, distance: i64) -> i64 {
    if take_estop(sh) {
        c.stop_pending = true;
    }
    let mut q = sh.queue.lock().unwrap();
    let (speed, pos) = rover::cycle(&mut q, &mut c.gate, &mut c.stop_pending, &mut c.vel, &c.lim,
                                    distance, &c.pos, &c.heading);
    drop(q);
    c.pos = pos;
    speed
}
