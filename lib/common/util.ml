open Base

(* Splits a name at its last "::". The "::" in the type arguments of a
   template instance, as in "Pair<ns::A, int>", do not split the name. *)
let parse_qualified_name name =
  let rec find i depth =
    if i < 1 then None
    else
      match name.[i] with
      | '>' -> find (i - 1) (depth + 1)
      | '<' -> find (i - 1) (depth - 1)
      | ':' when depth = 0 && Char.(name.[i - 1] = ':') -> Some i
      | _ -> find (i - 1) depth
  in
  match find (String.length name - 1) 0 with
  | Some i ->
      let left = String.sub name ~pos:0 ~len:(i - 1) in
      let right =
        String.sub name ~pos:(i + 1) ~len:(String.length name - i - 1)
      in
      (Some left, right)
  | None -> (None, name)
