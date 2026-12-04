# Rover

A small warehouse rover drives along aisles. A remote operator sets its speed; an on-board
distance sensor looks ahead for obstacles. The rover reuses the verified **command link**
(design/cmdlink.md) for operator commands and the **fixed-point matrix library**
(design/fixmat.md) for its motion.

## Components

```mermaid
flowchart LR
  OP[Operator] -->|speed commands| CL[Command link]
  ES[E-stop button] -->|stop request| CL
  CL -->|commanded speed| PL[Planner]
  SN[Distance sensor] -->|distance ahead| SV[Safety supervisor]
  PL -->|desired speed| SV
  SV -->|speed| MO[Motor]
  MO -->|position update| KN[Kinematics]
```

- **Command link**: the verified link from design/cmdlink.md; it outputs the operator's commanded
  speed and whether the rover is stopped.
- **E-stop button**: sets the command link's pending stop request; this works at any time.
- **Planner**: turns the commanded speed into a desired speed for this control cycle: the commanded
  speed itself, or 0 if it is negative (the rover only drives forwards).
- **Distance sensor**: reports the distance to the nearest obstacle ahead.
- **Safety supervisor**: decides the speed actually sent to the motor.
- **Motor**: applies the speed for one control cycle.
- **Kinematics**: moves the rover's 2D position along its heading by the speed, using the
  fixed-point matrix library.

The diagram shows every interaction (closed world): a component only calls or sends to the
components it has an arrow to. Only the safety supervisor may drive the motor.

## Units and configuration
Positions, distances and speeds are fixed-point numbers (design/fixmat.md). Speeds are measured in
metres per control cycle. The configuration has a maximum speed `V_max`, a slow speed `V_slow`, a
stop distance `D_stop` and a slow distance `D_slow`, such that
`0 ≤ V_slow ≤ V_max`, `V_slow < D_stop ≤ D_slow` and `V_max < D_slow`. The command link's maximum
speed is `V_max`.

## Behaviour

```mermaid
stateDiagram-v2
  [*] --> Idle
  Idle --> Driving: operator sets a speed
  Driving --> Slowing: obstacle near
  Slowing --> Driving: path clear
  Driving --> Stopped: E-stop
  Slowing --> Stopped: E-stop
  Stopped --> Idle: operator reset
```

The states describe the rover: **Idle** means not stopped and not moving; **Driving** means moving
with no obstacle nearer than `D_slow`; **Slowing** means an obstacle is nearer than `D_slow`;
**Stopped** means the command link's stop is latched.

The control loop keeps running: however busy the network is, control cycles keep happening.
Each control cycle the rover runs one command-link step, reads the sensor, runs the planner and the
supervisor, and moves. The supervisor commands speed 0 if the rover is stopped or the distance
ahead is below `D_stop`; otherwise the desired speed, but at most `V_slow` if the distance is below
`D_slow`. Obstacles do not move and the sensor is accurate, so each cycle the distance ahead shrinks
by exactly the distance the rover drives. Messages and E-stop presses never change the rover's
speed or position; only a control cycle does.

## Safety
- Every E-stop press is eventually handled: the rover then is stopped with speed 0.
- Once an E-stop press has been handled by a control cycle, the rover does not move in any later
  cycle (its speed is 0 and its position does not change) until the operator resets it.
- Near obstacles the rover slows down: its speed is 0 below `D_stop` and at most `V_slow` below
  `D_slow`.
- The rover never hits an obstacle and keeps a margin: the distance ahead never drops below the
  smallest of its starting distance, `D_slow − V_max` and `D_stop − V_slow` (all above 0).
- The speed limits always hold: in every cycle the speed is between 0 and `V_max`.
- Only the operator can make the rover move: a non-zero speed is never more than a speed the
  operator sent.
