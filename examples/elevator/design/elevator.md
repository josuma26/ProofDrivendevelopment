# elevator: an elevator controller, written in OCaml as an actor

The controller is written in OCaml (`ocaml/elevator`) as an actor: a state, the messages it
reacts to, an initial state and a step function that handles one message. pdd-ml translates it to
Lean and builds its transition system from that code: the requirements below are about every
sequence of messages the building can send.

## The building

The building has floors 0 to 3. The car is at one floor, may have a target floor it was called
to, has a door that is open or closed, and is moving or stopped. Initially the car is stopped at
floor 0 with its door closed and no target.

## Messages

- A call to a floor sets the car's target, when the floor exists and the car has no target yet;
  otherwise the call is refused.
- The door button opens the door, unless the car is moving.
- The close button closes an open door.
- A tick moves a car whose door is closed one floor toward its target; when the car is already at
  its target, it stops, opens its door and forgets the target. A tick does nothing to a car with
  no target or an open door.

The building can send any of these messages at any time, with calls to floors 0 to 3.

## Safety

**The door is never open while the car moves.** In every state the controller can reach, an open
door means the car is stopped.

**The car stays in the building.** In every state the controller can reach, the car is at a floor
between 0 and 3.

**The controller never gets stuck.** In every state the controller can reach, some message is
accepted.

## Liveness

**A call is answered.** Once the car has a target, it eventually arrives at that floor and opens
its door. This needs two promises from the building: an open door is eventually closed (nobody
holds the door button forever), and time keeps passing (a tick that keeps becoming possible is
eventually sent).
