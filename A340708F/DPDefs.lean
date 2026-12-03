/-
Executable definitions for the degree-sequence recursion (core Lean only).

A table entry `(d, s, p', o)` claims: every simple graph with degree list `d` (ascending) has at most
`s` spanning trees, and, when `p' = p + 1 > 0`, every graph with those degrees and a multiple edge
has at most `p` (`p' = 0` means that no such bound is recorded).
`o = true` marks an entry whose `s` comes from the exhaustive search instead of the recursion.
The meaning of the checks is proved in `DPSound.lean`.
-/

namespace A340708F.DP

/-- Insert into an ascending list. -/
def ins (x : Nat) : List Nat → List Nat
  | [] => [x]
  | a :: l => bif Nat.ble x a then x :: a :: l else a :: ins x l

/-- Insert all elements of the first list into the second. -/
def insAll : List Nat → List Nat → List Nat
  | [], o => o
  | a :: m, o => ins a (insAll m o)

def beqL : List Nat → List Nat → Bool
  | [], [] => true
  | a :: l, b :: m => Nat.beq a b && beqL l m
  | _, _ => false

def sumN : List Nat → Nat
  | [] => 0
  | a :: l => Nat.add a (sumN l)

def maxL : List Nat → Nat
  | [] => 0
  | a :: l => bif Nat.ble a (maxL l) then maxL l else a

def erase1 : List Nat → Nat → List Nat
  | [], _ => []
  | a :: l, x => bif Nat.beq a x then l else a :: erase1 l x

def diffL : List Nat → List Nat → List Nat
  | l, [] => l
  | l, a :: as => diffL (erase1 l a) as

/-- Distinct values of a list. -/
def dd : List Nat → List Nat
  | [] => []
  | a :: l => bif l.any (fun b => Nat.beq b a) then dd l else a :: dd l

def key : List Nat → Nat
  | [] => 0
  | a :: l => Nat.add (Nat.mul (key l) 64) (Nat.add a 1)

inductive Tab where
  | leaf
  | node (l : Tab) (k : Nat) (d : List Nat) (s p : Nat) (o : Bool) (r : Tab)

def Tab.find : Tab → Nat → List Nat → Option (Nat × Nat)
  | Tab.leaf, _, _ => none
  | Tab.node l k d s p _ r, x, q =>
    bif Nat.blt x k then l.find x q
    else bif Nat.blt k x then r.find x q
    else bif beqL d q then some (s, p) else none

def Tab.all (f : List Nat → Nat → Nat → Bool → Bool) : Tab → Bool
  | Tab.leaf => true
  | Tab.node l _ d s p o r => l.all f && f d s p o && r.all f

theorem Tab.all_node {f : List Nat → Nat → Nat → Bool → Bool} {l r : Tab} {k : Nat} {d : List Nat}
    {s p : Nat} {o : Bool} (hl : l.all f = true) (hf : f d s p o = true) (hr : r.all f = true) :
    (Tab.node l k d s p o r).all f = true := by
  show (l.all f && f d s p o && r.all f) = true
  rw [hl, hf, hr]
  rfl

def pickS : Option (Nat × Nat) → Option Nat
  | some sp => some sp.1
  | none => none

def pickM : Option (Nat × Nat) → Option Nat
  | some sp =>
    bif Nat.beq sp.2 0 then none
    else some (bif Nat.ble sp.1 (Nat.pred sp.2) then Nat.pred sp.2 else sp.1)
  | none => none

/-- Bound for simple graphs with ascending degree list `d`. -/
def getS (T : Tab) : List Nat → Option Nat
  | [] => some 0
  | [_] => some 1
  | a :: b :: l =>
    bif Nat.beq a 0 then some 0
    else bif Nat.ble (Nat.add l.length 2) (maxL (a :: b :: l)) then some 0
    else pickS (T.find (key (a :: b :: l)) (a :: b :: l))

/-- Bound for all graphs with ascending degree list `d`. -/
def getM (T : Tab) : List Nat → Option Nat
  | [] => some 0
  | [_] => some 1
  | a :: b :: l =>
    bif Nat.beq a 0 then some 0
    else pickM (T.find (key (a :: b :: l)) (a :: b :: l))

/-- Degrees of the neighbours in the successive contractions `G_1, ..., G_δ`
(neighbour degrees listed in the order the edges are processed). -/
def mods : List Nat → List (List Nat)
  | [] => []
  | a :: as => ((a + as.length + 1 - 2) :: as) :: (mods as).map (fun m => (a - 1) :: m)

def isSkip : Option Nat → Nat → Bool
  | some x, a => Nat.beq x a
  | none, _ => false

/-- Sublists of length `k`, each distinct list once. -/
def subsD : Option Nat → List Nat → Nat → List (List Nat)
  | _, _, 0 => [[]]
  | _, [], _ + 1 => []
  | skip, a :: l, k + 1 =>
    bif isSkip skip a then subsD skip l (k + 1)
    else (subsD none l k).map (fun t => a :: t) ++ subsD (some a) l (k + 1)

def addO : Option Nat → Option Nat → Option Nat
  | some b, some r => some (Nat.add b r)
  | _, _ => none

def leO : Option Nat → Nat → Bool
  | some t, s => Nat.ble t s
  | none, _ => false

def ltO : Option Nat → Nat → Bool
  | some t, s => Nat.blt t s
  | none, _ => false

/-- Sum of the bounds of the pieces; the last piece is a simple graph. -/
def sumPieces (T : Tab) (o : List Nat) : List (List Nat) → Option Nat
  | [] => some 0
  | [m] => getS T (insAll m o)
  | m :: m' :: ms => addO (getM T (insAll m o)) (sumPieces T o (m' :: ms))

/-- The simple-graph bound `s` follows from the recursion at a vertex of minimum degree. -/
def checkS (T : Tab) : List Nat → Nat → Bool
  | [], _ => true
  | δ :: rest, s =>
    bif Nat.beq δ 0 then true
    else bif Nat.ble (Nat.add rest.length 1) (maxL (δ :: rest)) then true
    else (subsD none rest δ).all (fun as =>
      leO (sumPieces T (diffL rest as) (mods as.reverse)) s)

/-- The multigraph bound `p` follows from deletion–contraction of a multiple edge. -/
def checkP (T : Tab) (d : List Nat) (p : Nat) : Bool :=
  bif Nat.blt (sumN d) (Nat.mul 2 (maxL d)) then true
  else (dd d).all (fun e1 => (dd (erase1 d e1)).all (fun e2 =>
    bif Nat.blt e1 e2 then true else
    (List.range' 2 (Nat.sub e2 1)).all (fun mu =>
      leO (addO (getM T (ins (Nat.sub e1 1) (ins (Nat.sub e2 1) (erase1 (erase1 d e1) e2))))
        (getM T (ins (Nat.sub (Nat.add e1 e2) (Nat.mul 2 mu)) (erase1 (erase1 d e1) e2)))) p)))

/-- Check of one table entry; `O` lists the enumerated classes `(d, s)`. -/
def chkE (T : Tab) (O : List (List Nat × Nat)) (d : List Nat) (s p : Nat) (o : Bool) : Bool :=
  (bif o then O.any (fun e => beqL e.1 d && Nat.beq e.2 s) else checkS T d s) &&
    (bif Nat.beq p 0 then true else checkP T d (Nat.pred p))

/-- Ascending lists with parts `≥ lo` and sum `left` (at most `fuel` parts). -/
def parts : Nat → Nat → Nat → List (List Nat)
  | 0, _, left => bif Nat.beq left 0 then [[]] else []
  | fuel + 1, lo, left =>
    bif Nat.beq left 0 then [[]]
    else (List.range' lo (left + 1 - lo)).flatMap (fun x =>
      (parts fuel x (left - x)).map (fun t => x :: t))

/-- All simple graphs with minimum degree `≥ 3` and degree sum `2m` obey `τ ≤ u`. -/
def coarseOK (T : Tab) (m u : Nat) : Bool :=
  (parts 14 3 (2 * m)).all (fun d => leO (getS T d) u)

/-- Top level: every class with degree sum `2m` is below `t` or is one of the listed classes. -/
def topOK (T : Tab) (m t : Nat) (tops : List (List Nat)) : Bool :=
  (parts 14 3 (2 * m)).all (fun d => tops.any (fun e => beqL e d) || ltO (getS T d) t)

/-- The coarse table `U` is ≥ 1, monotone, and closed under `U m + U (m+1) ≤ U (m+2)`. -/
def uOK (U : List Nat) : Bool :=
  Nat.ble 1 (U.getD 0 0) &&
  (List.range (U.length - 1)).all (fun m => Nat.ble (U.getD m 0) (U.getD (m + 1) 0)) &&
  (List.range (U.length - 2)).all (fun m =>
    Nat.ble (Nat.add (U.getD m 0) (U.getD (m + 1) 0)) (U.getD (m + 2) 0))

end A340708F.DP
