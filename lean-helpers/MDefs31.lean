import Twin31
namespace Cap31
namespace M
set_option maxHeartbeats 0
set_option maxRecDepth 100000
abbrev I := Fin 5
abbrev V := Fin 7
abbrev Row := I → V
abbrev Key := I × I × V × V

def ok (b : Bool) (i j : I) (u v : V) : Bool :=
  u != v && (u != X b j || v != X b i)

def good (b : Bool) (i j : I) (u v : V) : Bool :=
  (u != X b i && v != X b j) && ok b i j u v

-- Construct the allowed tuples lexicographically, checking each new entry
-- against those already chosen; use the same order in the bitsets below.
def rows (b : Bool) : List Row :=
  let T := List.finRange 7
  T.flatMap fun x => if x != X b 0 then
    T.flatMap fun y => if y != X b 1 && ok b 0 1 x y then
      T.flatMap fun z => if z != X b 2 && ok b 0 2 x z && ok b 1 2 y z then
        T.flatMap fun t => if t != X b 3 && ok b 0 3 x t && ok b 1 3 y t && ok b 2 3 z t then
          T.flatMap fun s => if s != X b 4 && ok b 0 4 x s && ok b 1 4 y s && ok b 2 4 z s && ok b 3 4 t s then
            [![x,y,z,t,s]]
          else []
        else []
      else []
    else []
  else []

def pairs := ((List.finRange 5).product (List.finRange 5)).filter (fun p => p.1 < p.2)
def keys (b : Bool) : List Key := pairs.flatMap fun p =>
  (List.finRange 7).flatMap fun u => (List.finRange 7).flatMap fun v =>
    if good b p.1 p.2 u v then [(p.1,p.2,u,v)] else []

def mark (i : I) (v : V) : List Row → ℕ
  | [] => 0
  | x::xs => (if x i == v then 1 else 0) ||| (mark i v xs <<< 1)

-- Table of 35 masks of tuples with a specified entry at a specified position.
def table (b : Bool) : List (List ℕ) :=
  (List.finRange 5).map fun i => (List.finRange 7).map fun v => mark i v (rows b)

def atCell (T : List (List ℕ)) (i : I) (v : V) := (T.getD i.val []).getD v.val 0

def col (T : List (List ℕ)) (k : Key) :=
  atCell T k.1 k.2.2.1 &&& atCell T k.2.1 k.2.2.2

def unionMasks : List ℕ → ℕ
  | [] => 0
  | x::xs => x ||| unionMasks xs

def deny (T : List (List ℕ)) (x : Row) :=
  unionMasks (pairs.map fun p => col T (p.1,p.2,x p.1,x p.2))
end M
open M

def cols (b : Bool) : List ℕ := (keys b).map (col (table b))
def compat (b : Bool) : List ℕ := (rows b).map fun x => (2^(rows b).length-1) ^^^ deny (table b) x

end Cap31
