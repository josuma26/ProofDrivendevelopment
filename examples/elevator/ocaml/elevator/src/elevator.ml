(* An elevator controller, as an actor: it reacts to one message at a time. *)

type door = Open | Closed

type state = {
  floor : int;           (* where the car is: 0 .. top *)
  target : int option;   (* the floor it was called to, if any *)
  door : door;
  moving : bool;
}

type msg =
  | Call of int    (* a passenger calls the car to a floor *)
  | Tick           (* time passes: the car moves one floor toward its target, or arrives *)
  | Open_door      (* the door button *)
  | Close_door

let top = 3

let init = { floor = 0; target = None; door = Closed; moving = false }

let step (s : state) (m : msg) : state option =
  match m with
  | Call f ->
      if f < 0 || f > top then None
      else if s.target <> None then None
      else Some { s with target = Some f }
  | Open_door -> if s.moving then None else Some { s with door = Open }
  | Close_door -> if s.door = Open then Some { s with door = Closed } else None
  | Tick -> (
      match s.target with
      | None -> None
      | Some t ->
          if s.door = Open then None
          else if t = s.floor then Some { s with target = None; moving = false; door = Open }
          else if t > s.floor then Some { s with floor = s.floor + 1; moving = true }
          else Some { s with floor = s.floor - 1; moving = true })

(* the messages the building can send: calls to existing floors, and the rest *)
let msgs (_ : state) : msg list = [ Tick; Open_door; Close_door; Call 0; Call 1; Call 2; Call 3 ]
