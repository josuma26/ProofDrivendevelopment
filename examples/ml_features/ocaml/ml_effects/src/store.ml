(* Stateful code: a key-value store reached through a port, local mutable state, loops, errors. *)

type kv = {
  get : string -> int option;
  put : string -> int -> unit;
} [@@pdd.port]

(* local state only: a pure function from outside *)
let sum_squares (xs : int list) : int =
  let total = ref 0 in
  List.iter (fun x -> total := !total + (x * x)) xs;
  !total

let count_up (n : int) : int list =
  let acc = ref [] in
  for i = 1 to n do
    acc := i :: !acc
  done;
  List.rev !acc

let first_negative (xs : int list) : int option =
  let found = ref None in
  List.iter (fun x -> if x < 0 && !found = None then found := Some x) xs;
  !found

(* errors *)
let checked_sub (a : int) (b : int) : int =
  if b > a then failwith "would go negative" else a - b

let safe_sub (a : int) (b : int) : int =
  try checked_sub a b with Failure _ -> 0

(* through the port *)
let incr (s : kv) (k : string) : int =
  let v = match s.get k with Some v -> v | None -> 0 in
  s.put k (v + 1);
  v + 1

let move (s : kv) (src : string) (dst : string) (amount : int) : unit =
  let a = match s.get src with Some v -> v | None -> failwith "no source" in
  if amount > a then failwith "insufficient";
  let b = match s.get dst with Some v -> v | None -> 0 in
  s.put src (a - amount);
  s.put dst (b + amount)

let total (s : kv) (keys : string list) : int =
  let t = ref 0 in
  List.iter (fun k -> match s.get k with Some v -> t := !t + v | None -> ()) keys;
  !t

let reset_all (s : kv) (keys : string list) : int =
  let n = ref 0 in
  List.iter (fun k -> s.put k 0; n := !n + 1) keys;
  !n
