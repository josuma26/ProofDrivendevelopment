(* Money movements on the bank database, through the queries port (Bank_db.queries). *)

let balance (q : Bank_db.queries) (id : string) : int =
  match q.balanceOf id with
  | [ r ] -> r.balance
  | _ -> failwith "no such account"

let deposit (q : Bank_db.queries) (id : string) (amount : int) : unit =
  if amount <= 0 then failwith "amount must be positive";
  let b = balance q id in
  q.setBalance (b + amount) id

let withdraw (q : Bank_db.queries) (id : string) (amount : int) : unit =
  if amount <= 0 then failwith "amount must be positive";
  let b = balance q id in
  if amount > b then failwith "insufficient funds";
  q.setBalance (b - amount) id

let transfer (q : Bank_db.queries) (src : string) (dst : string) (amount : int) : unit =
  if src = dst then failwith "same account";
  withdraw q src amount;
  deposit q dst amount

let total (q : Bank_db.queries) : int =
  List.fold_left (fun t (r : Bank_db.allAccounts_row) -> t + r.balance) 0 (q.allAccounts ())
