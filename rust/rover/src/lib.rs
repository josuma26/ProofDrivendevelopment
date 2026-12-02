//! Rover control (design/rover.md). Modules mirror the component diagram; the closed-world
//! reading is checked by `tools/pdd diagrams rover --code` against Charon's call graph.

pub mod kinematics {
    /// Move the 2D position (2×1, fixed point) along the heading (2×1 unit vector) by `speed`.
    pub fn advance(pos: &[i64], heading: &[i64], speed: i64) -> Vec<i64> {
        let s = [speed];
        let disp = fixmat::mat_mul(heading, &s, 2, 1, 1);
        fixmat::mat_add(pos, &disp, 2, 1)
    }
}

pub mod motor {
    /// Apply `speed` for one control cycle.
    pub fn drive(pos: &[i64], heading: &[i64], speed: i64) -> Vec<i64> {
        crate::kinematics::advance(pos, heading, speed)
    }
}

pub mod planner {
    /// Desired speed: the commanded speed, or 0 if negative (forwards only).
    pub fn desired(commanded: i64) -> i64 {
        if commanded < 0 { 0 } else { commanded }
    }
}

pub mod supervisor {
    pub struct Limits {
        pub v_max: i64,
        pub v_slow: i64,
        pub d_stop: i64,
        pub d_slow: i64,
    }

    /// The speed actually sent to the motor.
    pub fn limit(lim: &Limits, stopped: bool, desired: i64, distance: i64) -> i64 {
        if stopped || distance < lim.d_stop {
            return 0;
        }
        let cap = if distance < lim.d_slow { lim.v_slow } else { lim.v_max };
        if desired > cap { cap } else { desired }
    }

    /// Decide the speed and drive the motor; returns (speed, new position).
    pub fn control(lim: &Limits, stopped: bool, desired: i64, distance: i64,
                   pos: &[i64], heading: &[i64]) -> (i64, Vec<i64>) {
        let speed = limit(lim, stopped, desired, distance);
        (speed, crate::motor::drive(pos, heading, speed))
    }
}

/// One control cycle: a command-link step, then planner → supervisor → motor.
pub fn cycle(q: &mut cmdlink::Queue, g: &mut cmdlink::Gate, stop_pending: &mut bool,
             vel: &mut i64, lim: &supervisor::Limits, distance: i64,
             pos: &[i64], heading: &[i64]) -> (i64, Vec<i64>) {
    cmdlink::step(q, g, stop_pending, vel);
    let desired = planner::desired(*vel);
    supervisor::control(lim, cmdlink::is_stopped(g), desired, distance, pos, heading)
}
