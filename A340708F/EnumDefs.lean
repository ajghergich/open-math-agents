/-
Executable definitions for the certified search over labelled simple graphs with a fixed
degree vector. Core Lean only (no Mathlib), written with primitive `Nat` operations so the
kernel can evaluate them quickly. The meaning of every function is proved in `EnumSound.lean`.

A graph on labels `0..v-1` is a code `c < 2^P`, `P = v(v-1)/2`. The pair `(i,j)`, `i<j`, sits at
position `pos v i j` in row-major order, and position `q` is bit `P-1-q` of `c` (position 0 is the
most significant bit). A search node is a prefix `(p,b)`: the first `p` positions, `b < 2^p`.
-/

namespace A340708F.Enum

structure Cls where
  v : Nat
  P : Nat
  pairs : List (Nat × Nat)
  inc : List (List Nat)
  degs : List Nat

def pos (v i j : Nat) : Nat := i * v - i * (i + 1) / 2 + (j - i - 1)

def upos (v a b : Nat) : Nat := bif Nat.blt a b then pos v a b else pos v b a

/-- Bit `k` of `c` as a number. -/
def nb (c k : Nat) : Nat := Nat.mod (Nat.shiftRight c k) 2

/-- Position `q` of the prefix `(p,b)`. -/
def pb (p b q : Nat) : Nat := nb b (Nat.sub (Nat.sub p 1) q)

/-- Number of decided positions in the list that carry an edge. -/
def ones (p b : Nat) : List Nat → Nat
  | [] => 0
  | q :: qs => bif Nat.blt q p then Nat.add (pb p b q) (ones p b qs) else ones p b qs

/-- Number of decided positions in the list. -/
def decd (p : Nat) : List Nat → Nat
  | [] => 0
  | q :: qs => bif Nat.blt q p then Nat.add (decd p qs) 1 else decd p qs

/-- Vertex `i` already has too many edges or too many non-edges. -/
def over (C : Cls) (p b i : Nat) : Bool :=
  Nat.blt (C.degs.getD i 0) (ones p b (C.inc.getD i [])) ||
    Nat.blt (Nat.sub (Nat.sub C.v 1) (C.degs.getD i 0))
      (Nat.sub (decd p (C.inc.getD i [])) (ones p b (C.inc.getD i [])))

/-- Image of label `i` under the packed relabelling `s` (base 16). -/
def sg (s i : Nat) : Nat := Nat.mod (Nat.shiftRight s (Nat.mul 4 i)) 16

def permOK (C : Cls) (s : Nat) : Bool :=
  (List.range C.v).all (fun i =>
    Nat.blt (sg s i) C.v && Nat.beq (C.degs.getD (sg s i) 0) (C.degs.getD i 0)) &&
  (List.range C.v).all (fun i => (List.range C.v).all (fun j =>
    Nat.beq i j || !(Nat.beq (sg s i) (sg s j))))

/-- Compare the prefix with its relabelling position by position; `true` when the relabelled
graph is certainly smaller. -/
def walk (v s p b : Nat) : List (Nat × Nat) → Nat → Bool
  | [], _ => false
  | (i, j) :: rest, q =>
    bif Nat.blt q p then
      bif Nat.blt (upos v (sg s i) (sg s j)) p then
        bif Nat.beq (pb p b q) (pb p b (upos v (sg s i) (sg s j))) then
          walk v s p b rest (Nat.add q 1)
        else Nat.beq (pb p b q) 1
      else false
    else false

def symCheck (C : Cls) (s p b : Nat) : Bool := permOK C s && walk C.v s p b C.pairs 0

/-! ### Division-free elimination for the tree count -/

def zipW (p ci : Nat) : List Nat → List Nat → List Nat
  | w :: ws, cj :: cs => Nat.add (Nat.mul p w) (Nat.mul ci cj) :: zipW p ci ws cs
  | _, _ => []

def elimRows (p : Nat) : List Nat → List (List Nat) → List (List Nat)
  | ci :: c', r :: rs => zipW p ci r c' :: elimRows p c' rs
  | _, _ => []

def elimMu (p mu0 : Nat) : List Nat → List Nat → List Nat
  | m :: ms, ci :: cs => Nat.add (Nat.mul p m) (Nat.mul ci mu0) :: elimMu p mu0 ms cs
  | _, _ => []

def sumL : List Nat → Nat
  | [] => 0
  | a :: l => Nat.add a (sumL l)

/-- Returns `(num, den)` with `det * den = num`; `(0,0)` signals malformed input. -/
def detQ : Nat → List Nat → List (List Nat) → Nat × Nat
  | 0, _, _ => (0, 0)
  | fuel + 1, m0 :: ms, c :: rs =>
    bif Nat.beq (Nat.add m0 (sumL c)) 0 then (0, 1) else
    match ms with
    | [] => (m0, 1)
    | _ :: _ =>
      ((detQ fuel (elimMu (Nat.add m0 (sumL c)) m0 ms c) (elimRows (Nat.add m0 (sumL c)) c rs)).1,
       Nat.mul (detQ fuel (elimMu (Nat.add m0 (sumL c)) m0 ms c) (elimRows (Nat.add m0 (sumL c)) c rs)).2
         (Nat.pow (Nat.add m0 (sumL c)) (Nat.sub ms.length 1)))
  | _ + 1, _, _ => (0, 0)

/-- Row `i` of the upper triangle of the code: the bits of the pairs `(i,j)`, `j>i`. -/
def rowOf (v P c i : Nat) : List Nat :=
  (List.range' (i + 1) (v - 1 - i)).map (fun j => nb c (Nat.sub (Nat.sub P 1) (pos v i j)))

def rowsOf (v P c : Nat) : List (List Nat) := (List.range v).map (rowOf v P c)

/-- Tree count of the code is at most `B` (vertex 0 is the ground). -/
def tauLe (C : Cls) (B c : Nat) : Bool :=
  match rowsOf C.v C.P c with
  | mus :: rs =>
    Nat.blt 0 (detQ C.v mus rs).2 && Nat.ble (detQ C.v mus rs).1 (Nat.mul B (detQ C.v mus rs).2)
  | [] => false

def leafCheck (C : Cls) (B : Nat) (exc : List Nat) (c : Nat) : Bool :=
  tauLe C B c || exc.contains c

/-! ### The search -/

/-- Outcome of the local tests at a search node. -/
inductive Step where
  | stop (certs : List Nat)
  | fail
  | cont (certs : List Nat)

/-- Local tests at the prefix `(p,b)`; `hi hj` are the endpoints of the pair decided last.
Certificates are consumed in order: `s * 2^20 + k` says "after `k` more unpruned nodes, prune with
the relabelling `s`". -/
def nodeStep (C : Cls) (p b hi hj : Nat) (certs : List Nat) : Step :=
  bif over C p b hi || over C p b hj then Step.stop certs else
  match certs with
  | [] => Step.cont []
  | c :: cs =>
    bif Nat.beq (Nat.mod c 1048576) 0 then
      (bif symCheck C (Nat.div c 1048576) p b then Step.stop cs else Step.fail)
    else Step.cont (Nat.sub c 1 :: cs)

/-- Depth-first check of the subtree below the prefix `(p,b)`; the list holds the remaining
pairs. Returns the unused certificates. -/
def visit (C : Cls) (B : Nat) (exc : List Nat) :
    List (Nat × Nat) → Nat → Nat → Nat → Nat → List Nat → Option (List Nat)
  | [], p, b, hi, hj, certs =>
    match nodeStep C p b hi hj certs with
    | Step.stop r => some r
    | Step.fail => none
    | Step.cont certs' => bif leafCheck C B exc b then some certs' else none
  | (i, j) :: rest, p, b, hi, hj, certs =>
    match nodeStep C p b hi hj certs with
    | Step.stop r => some r
    | Step.fail => none
    | Step.cont certs' =>
      match visit C B exc rest (Nat.add p 1) (Nat.mul 2 b) i j certs' with
      | none => none
      | some c1 => visit C B exc rest (Nat.add p 1) (Nat.add (Nat.mul 2 b) 1) i j c1

/-- A list of subtree roots `(p, b, hi, hj)` checked one after another. -/
def visitList (C : Cls) (B : Nat) (exc : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → Bool
  | [], certs => certs.isEmpty
  | (p, b, hi, hj) :: rest, certs =>
    match visit C B exc (C.pairs.drop p) p b hi hj certs with
    | some c1 => visitList C B exc rest c1
    | none => false

def chk (C : Cls) (B : Nat) (exc : List Nat) (ch : List (Nat × Nat × Nat × Nat) × List Nat) : Bool :=
  visitList C B exc ch.1 ch.2

/-- The roots, in order, cut the code range `[nxt, 2^P)` into consecutive intervals. -/
def tiles (P : Nat) : List (Nat × Nat × Nat × Nat) → Nat → Bool
  | [], nxt => Nat.beq nxt (Nat.pow 2 P)
  | (p, b, _, _) :: rest, nxt =>
    Nat.ble p P && Nat.beq (Nat.shiftLeft b (Nat.sub P p)) nxt &&
      tiles P rest (Nat.shiftLeft (Nat.add b 1) (Nat.sub P p))

/-- Consistency of the class tables with the closed-form position map. -/
def wf (C : Cls) : Bool :=
  Nat.blt 1 C.v && Nat.blt C.v 16 && Nat.beq C.pairs.length C.P && Nat.beq C.degs.length C.v &&
  Nat.beq C.inc.length C.v &&
  (List.range C.v).all (fun i => (List.range C.v).all (fun j =>
    !(Nat.blt i j) || (Nat.blt (pos C.v i j) C.P && Nat.beq (C.pairs.getD (pos C.v i j) (0, 0)).1 i &&
      Nat.beq (C.pairs.getD (pos C.v i j) (0, 0)).2 j))) &&
  (List.range C.P).all (fun q =>
    Nat.blt (C.pairs.getD q (0, 0)).1 (C.pairs.getD q (0, 0)).2 &&
    Nat.blt (C.pairs.getD q (0, 0)).2 C.v &&
    Nat.beq (pos C.v (C.pairs.getD q (0, 0)).1 (C.pairs.getD q (0, 0)).2) q) &&
  (List.range C.v).all (fun i =>
    C.inc.getD i [] == ((List.range C.v).filter (fun j => !(Nat.beq j i))).map (fun j => upos C.v i j))

/-! ### Terminal-pair certificates for the exceptional graphs -/

/-- `Σ_{j ≠ i} bit(i,j) * ys[j]`. -/
def lapSum (C : Cls) (c : Nat) (ys : List Nat) (i : Nat) : List Nat → Nat
  | [] => 0
  | j :: js =>
    bif Nat.beq j i then lapSum C c ys i js
    else Nat.add (Nat.mul (nb c (Nat.sub (Nat.sub C.P 1) (upos C.v i j))) (ys.getD j 0))
      (lapSum C c ys i js)

/-- `Σ_{j ≠ i} bit(i,j)`. -/
def degSum (C : Cls) (c : Nat) (i : Nat) : List Nat → Nat
  | [] => 0
  | j :: js =>
    bif Nat.beq j i then degSum C c i js
    else Nat.add (nb c (Nat.sub (Nat.sub C.P 1) (upos C.v i j))) (degSum C c i js)

/-- Certificate `(D, q, ys)` for the terminal pair `(a,b)`: `ys` is `D` times a voltage vector for a
unit current from `a` to `b`, and `q ≤ T` clears the denominator of the resistance. -/
def pairOK (C : Cls) (T c a b : Nat) (cert : Nat × Nat × List Nat) : Bool :=
  Nat.blt 0 cert.1 && Nat.blt 0 cert.2.1 && Nat.ble cert.2.1 T &&
  Nat.ble (cert.2.2.getD b 0) (cert.2.2.getD a 0) &&
  Nat.beq (Nat.mod (Nat.mul cert.2.1 (Nat.sub (cert.2.2.getD a 0) (cert.2.2.getD b 0))) cert.1) 0 &&
  (List.range C.v).all (fun i => Nat.beq i b ||
    Nat.beq (Nat.mul (degSum C c i (List.range C.v)) (cert.2.2.getD i 0))
      (Nat.add (lapSum C c cert.2.2 i (List.range C.v)) (bif Nat.beq i a then cert.1 else 0)))

def pairsOK (C : Cls) (T c : Nat) : List (Nat × Nat) → List (Nat × Nat × List Nat) → Bool
  | [], [] => true
  | (a, b) :: ps, cert :: cs => pairOK C T c a b cert && pairsOK C T c ps cs
  | _, _ => false

def excOK (C : Cls) (T c : Nat) (certs : List (Nat × Nat × List Nat)) : Bool :=
  pairsOK C T c C.pairs certs

end A340708F.Enum
