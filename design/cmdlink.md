# Command link (robot motion commands over an untrusted network)

The robot's motor controller receives motion commands from a remote **operator** over a
network that other parties can also reach. The command link sits between the network and the
motors. It has three parts: a bounded **queue** of incoming messages, a **gate** that decides
which messages may drive the motor, and a **controller step** that the robot's control loop
runs to take one message off the queue and apply it.

```mermaid
flowchart LR
  OP[Operator] -->|messages| Q[(Queue)]
  AT[Attacker] -->|messages| Q
  ES[E-stop button] -->|stop request| C
  Q -->|oldest message| C[Controller step]
  C -->|check| G{Gate}
  C -->|velocity| M[Motor]
```

The diagram shows every interaction (closed world): in particular, the operator and the attacker
reach the motor only through the queue, the controller step and the gate.

## Threat model
- The network transport tells us **who sent each message** (for example mutual TLS); a sender
  cannot pretend to be someone else.
- Anybody else on the network (the **attacker**) can send as many messages as they like, with
  any contents, and can record the operator's messages and send copies of them again later.
- The robot's own code, configuration and the E-stop button are trusted.
- Out of scope: **availability** of normal commands. An attacker who keeps the queue full can make
  the operator's commands be refused; the link does not prevent this (the E-stop is not
  affected).

## Messages
A message has a sender id, a sequence number, a kind and a value. The kinds are **move** (set
the motor velocity to the value), **stop** and **reset**. Any other kind is invalid.

## Queue
The queue holds at most a fixed number of messages (its capacity, at least one). Adding a
message to a full queue is refused and leaves the queue unchanged; the sender is told it was
refused. Messages are taken out in the order they were added (first in, first out).

## Gate
The gate is configured with the operator's id and a maximum speed (never negative). It remembers
the highest sequence number it has accepted so far (initially 0) and whether the robot is
stopped.

A message is accepted only if all of the following hold, otherwise it is rejected and changes
nothing:
- it comes from the operator;
- its sequence number is higher than any accepted before;
- it is a stop or a reset; or it is a move whose value is between minus the maximum speed and
  the maximum speed, sent while the robot is not stopped.

An accepted stop makes the robot stopped and commands velocity 0. An accepted reset clears the
stopped state and commands velocity 0. An accepted move commands its value. Accepting a message
records its sequence number.

## Controller step
Pressing the E-stop button sets a pending stop request; this works at any time, however full the
queue is. Each controller step first handles a pending stop request: the gate becomes stopped,
the motor velocity becomes 0 and the request is cleared. Otherwise, if the queue is not empty,
it takes the oldest message and passes it to the gate: if accepted, the motor velocity becomes
the commanded value; if rejected, the velocity stays as it was.

## Security requirements
1. No message, whatever its contents, can crash the link.
2. The queue never holds more than its capacity.
3. The robot only ever moves at a velocity the operator actually sent.
4. A command is never carried out twice, even if an attacker replays it.
5. The motor velocity never exceeds the maximum speed in either direction.
6. Once the robot is stopped, it does not move until the operator resets it; the attacker cannot
   reset it.
7. The E-stop button always works, even while the queue is flooded.
