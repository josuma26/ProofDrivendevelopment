//! A coin-operated turnstile, as an actor (the same machine as ts/turnstile, in Rust).

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Mode {
    Locked,
    Unlocked,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Msg {
    Coin,
    Push,
}

#[derive(Clone, Copy)]
pub struct State {
    pub mode: Mode,
    pub coins: u64,
    pub passes: u64,
}

pub fn init() -> State {
    State { mode: Mode::Locked, coins: 0, passes: 0 }
}

/// A coin unlocks it (a coin while unlocked is refused); a push while unlocked lets one person
/// through and locks it again; a push while locked is refused. Counting past u64::MAX panics,
/// which refuses the message.
pub fn step(s: State, m: Msg) -> Option<State> {
    match m {
        Msg::Coin => match s.mode {
            Mode::Unlocked => None,
            Mode::Locked => Some(State { mode: Mode::Unlocked, coins: s.coins + 1, passes: s.passes }),
        },
        Msg::Push => match s.mode {
            Mode::Locked => None,
            Mode::Unlocked => Some(State { mode: Mode::Locked, coins: s.coins, passes: s.passes + 1 }),
        },
    }
}
