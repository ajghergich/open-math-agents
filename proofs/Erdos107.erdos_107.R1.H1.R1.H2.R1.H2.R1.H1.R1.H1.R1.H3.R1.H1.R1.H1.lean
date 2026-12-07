import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1

-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1: part 1 of the decision list in reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1
-- Credit: @ajghergich
-- Written by the Opus math desk (claude-code, claude-opus-5-5). The CC8 resolution checker below is copied
-- unchanged from the merged proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H4.R1.H1.lean
-- (by fastnormal1); only the pins, the certificate stream and the final theorem are new.

/-!
# A packet case by compact linear resolution

We assume a packet table on sixteen labels with the fixed values listed in `pins`,
and that the table has no cup-cap witness. These assumptions give a set of clauses
over the variables `turn a b c` (the value `h a b c`): the packet stripes, no positive
five-chain, no negative six-chain, no (4,4) witness, no (3,5) witness, and the pins.

Every clause is named by a 28-bit code and rebuilt by `premise`; `premise_sat` proves
it once for all codes. Clauses are pairs of bit masks. The certificate is a stream of
references: each derived clause is the linear resolvent of the clauses it names, and is
computed by the kernel, not stored. Derived clauses live in a binary trie. The last
derived clause must be empty.
-/

namespace CC8

abbrev Lit := Nat × Bool
abbrev Clause := List Lit

def flip (l : Lit) : Lit := (l.1, !l.2)
def Holds (v : Nat → Bool) (l : Lit) : Prop := v l.1 = l.2
def Sat (v : Nat → Bool) (c : Clause) : Prop := ∃ l ∈ c, Holds v l

abbrev P := Fin 16
abbrev Table := P → P → P → Bool

def turn (a b c : P) : Nat := 256*a.val + 16*b.val + c.val
def digit (n : Nat) : P := ⟨n%16, Nat.mod_lt _ (by decide)⟩
def value (g : Table) (n : Nat) : Bool := g (digit (n/256)) (digit (n/16)) (digit n)
def lt (x y : P) : Bool := Nat.blt x.val y.val

theorem lt_sound {x y : P} (h : lt x y = true) : x < y :=
  @Nat.le_of_ble_eq_true (x.val + 1) y.val h

theorem value_turn (g : Table) (a b c : P) : value g (turn a b c) = g a b c := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  unfold value turn
  congr 1 <;> apply Fin.ext <;> simp only [digit] <;> omega

def stripe (x y z : Nat) : List Clause :=
  [[(x,false),(y,true),(z,false)],[(x,true),(y,false),(z,true)]]

def quads (a b c d : P) : List Clause :=
  let x := turn a b c; let y := turn a b d; let z := turn a c d; let w := turn b c d
  stripe x y z ++ stripe x y w ++ stripe x z w ++ stripe y z w

def trueRow : Clause := [(0,true),(0,false)]

def pins : List Clause :=
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,true)],[(3038,true)],[(1692,true)],[(837,true)]]

def premise (code : Nat) : Clause :=
  let tag := code % 16
  let a := digit (code >>> 4)
  let b := digit (code >>> 8)
  let c := digit (code >>> 12)
  let d := digit (code >>> 16)
  let e := digit (code >>> 20)
  let f := digit (code >>> 24)
  if Nat.beq tag 15 then pins[code/16]?.getD trueRow
  else if Nat.blt tag 8 then
    (if lt a b && (lt b c && lt c d) then (quads a b c d)[tag]?.getD trueRow else trueRow)
  else if Nat.beq tag 8 then
    (if lt a b && (lt b c && (lt c d && lt d e)) then
      [(turn a b c,false),(turn b c d,false),(turn c d e,false)] else trueRow)
  else if Nat.beq tag 9 then
    (if lt a b && (lt b c && (lt c d && (lt d e && lt e f))) then
      [(turn a b c,true),(turn b c d,true),(turn c d e,true),(turn d e f,true)] else trueRow)
  else if Nat.beq tag 10 then
    (if lt a b && (lt b c && (lt c d && (lt a e && (lt e f && lt f d)))) then
      [(turn a b c,false),(turn b c d,false),(turn a e f,true),(turn e f d,true)] else trueRow)
  else if Nat.beq tag 11 then
    (if lt a b && (lt b c && (lt a d && (lt d e && (lt e f && lt f c)))) then
      [(turn a b c,false),(turn a d e,true),(turn d e f,true),(turn e f c,true)] else trueRow)
  else trueRow

theorem trueRow_sat (v) : Sat v trueRow := by
  cases h : v 0 <;> simp_all [Sat, Holds, trueRow]

theorem read_sat {v} {db : List Clause} (hm : ∀ c ∈ db, Sat v c) (i : Nat) :
    Sat v (db[i]?.getD trueRow) := by
  cases h : db[i]? with
  | none => exact trueRow_sat v
  | some c => exact hm c (List.mem_of_getElem? h)

def Packet (g : Table) : Prop := ∀ a b c d : P, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)

theorem quads_sat {g : Table} (hp : Packet g) {a b c d : P} (ab : a < b) (bc : b < c)
    (cd : c < d) : ∀ r ∈ quads a b c d, Sat (value g) r := by
  have pa := hp a b c d ab bc cd
  intro r h
  simp only [quads, stripe, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at h
  revert pa
  rcases h with h|h|h|h|h|h|h|h <;> subst r <;>
    simp only [Sat, Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, value_turn] <;>
    cases g a b c <;> cases g a b d <;> cases g a c d <;> cases g b c d <;> first | decide | simp

theorem clause_of {v : Nat → Bool} {c : Clause} (h : (∀ l ∈ c, v l.1 = !l.2) → False) :
    Sat v c := by
  refine Classical.byContradiction fun hn => h ?_
  intro l hl
  obtain ⟨i, t⟩ := l
  have hne : v i ≠ t := fun e => hn ⟨(i, t), hl, e⟩
  cases hv : v i <;> cases t <;> first | rfl | exact absurd hv hne

theorem premise_sat {g : Table} (hp : Packet g) (hg : ∀ r ∈ pins, Sat (value g) r)
    (n5 : ∀ a b c d e : P, a < b → b < c → c < d → d < e →
      ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true))
    (n6 : ∀ a b c d e f : P, a < b → b < c → c < d → d < e → e < f →
      ¬ (g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false))
    (n44 : ∀ a b x y u v : P, a < x → x < y → y < b → a < u → u < v → v < b →
      ¬ (g a x y = true ∧ g x y b = true ∧ g a u v = false ∧ g u v b = false))
    (n35 : ∀ a b x u v w : P, a < x → x < b → a < u → u < v → v < w → w < b →
      ¬ (g a x b = true ∧ g a u v = false ∧ g u v w = false ∧ g v w b = false))
    (code : Nat) : Sat (value g) (premise code) := by
  unfold premise
  dsimp only
  split
  · exact read_sat hg _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      exact read_sat (quads_sat hp (lt_sound h.1) (lt_sound h.2.1) (lt_sound h.2.2)) _
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      apply clause_of; intro hc; apply n5 _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      apply clause_of; intro hc; apply n6 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of; intro hc; apply n44 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5) (lt_sound h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of; intro hc; apply n35 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5) (lt_sound h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  exact trueRow_sat _

/-! ## Clauses as bit masks -/

/-- A clause: bit `i` of `p` is the literal `value i`, bit `i` of `q` is its negation. -/
structure Cl where
  p : Nat
  q : Nat

def CSat (g : Table) (c : Cl) : Prop :=
  ∃ i, (c.p.testBit i = true ∧ value g i = true) ∨ (c.q.testBit i = true ∧ value g i = false)

def taut : Cl := ⟨1, 1⟩

theorem taut_sat (g : Table) : CSat g taut := by
  cases h : value g 0
  · exact ⟨0, Or.inr ⟨by decide, h⟩⟩
  · exact ⟨0, Or.inl ⟨by decide, h⟩⟩

theorem tb_or (x y i : Nat) : (Nat.lor x y).testBit i = (x.testBit i || y.testBit i) :=
  Nat.testBit_or x y i

theorem tb_and (x y i : Nat) : (Nat.land x y).testBit i = (x.testBit i && y.testBit i) :=
  Nat.testBit_and x y i

theorem tb_one (u i : Nat) : (Nat.shiftLeft 1 u).testBit i = decide (u = i) := by
  show (1 <<< u).testBit i = _
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

def addLit (c : Cl) (l : Lit) : Cl :=
  cond l.2 ⟨Nat.lor c.p (Nat.shiftLeft 1 l.1), c.q⟩ ⟨c.p, Nat.lor c.q (Nat.shiftLeft 1 l.1)⟩

def ofClause : Clause → Cl
  | [] => ⟨0, 0⟩
  | l :: ls => addLit (ofClause ls) l

theorem addLit_mono {g : Table} {c : Cl} (l : Lit) (h : CSat g c) : CSat g (addLit c l) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨x, t⟩ := l
  refine ⟨i, ?_⟩
  cases t
  · show ((c.p).testBit i = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit i = true ∧ _)
    rw [tb_or]
    rcases hi with h | h
    · exact Or.inl h
    · exact Or.inr ⟨by rw [h.1]; rfl, h.2⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit i = true ∧ _) ∨ ((c.q).testBit i = true ∧ _)
    rw [tb_or]
    rcases hi with h | h
    · exact Or.inl ⟨by rw [h.1]; rfl, h.2⟩
    · exact Or.inr h

theorem addLit_hit {g : Table} (c : Cl) (l : Lit) (h : Holds (value g) l) : CSat g (addLit c l) := by
  obtain ⟨x, t⟩ := l
  refine ⟨x, ?_⟩
  unfold Holds at h
  cases t
  · show ((c.p).testBit x = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit x = true ∧ _)
    rw [tb_or, tb_one]
    exact Or.inr ⟨by simp, h⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit x = true ∧ _) ∨ ((c.q).testBit x = true ∧ _)
    rw [tb_or, tb_one]
    exact Or.inl ⟨by simp, h⟩

theorem ofClause_sat {g : Table} : ∀ (cl : Clause), Sat (value g) cl → CSat g (ofClause cl) := by
  intro cl
  induction cl with
  | nil => intro h; obtain ⟨_, hl, _⟩ := h; exact absurd hl List.not_mem_nil
  | cons l ls ih =>
    intro h
    obtain ⟨x, hx, hv⟩ := h
    show CSat g (addLit (ofClause ls) l)
    rcases List.mem_cons.mp hx with e | hx'
    · subst e; exact addLit_hit _ _ hv
    · exact addLit_mono l (ih ⟨x, hx', hv⟩)

/-! ## Resolution on masks -/

theorem pow2_of_and_pred : ∀ R : Nat, R ≠ 0 → R &&& (R - 1) = 0 → ∃ u, R = 2 ^ u := by
  intro R
  induction R using Nat.strongRecOn with
  | ind R ih =>
    intro h0 h
    rcases Nat.mod_two_eq_zero_or_one R with hk | hk
    · have hR : R = 2 * (R / 2) := by omega
      have hk0 : R / 2 ≠ 0 := by omega
      have : (R / 2) &&& (R / 2 - 1) = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun x => x.testBit (i + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at this ⊢
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        rwa [show (R - 1) / 2 = R / 2 - 1 by omega] at this
      obtain ⟨u, hu⟩ := ih (R / 2) (by omega) hk0 this
      exact ⟨u + 1, by rw [hR, hu, Nat.pow_succ]; omega⟩
    · have : R / 2 = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun x => x.testBit (i + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at this ⊢
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        rw [show (R - 1) / 2 = R / 2 by omega] at this
        simpa using this
      exact ⟨0, by omega⟩

/-- the lowest set bit -/
def low (c : Nat) : Nat := Nat.xor c (Nat.land c (Nat.sub c 1))
/-- `x` is a power of two inside `c` -/
def single (c x : Nat) : Bool :=
  Nat.beq (Nat.land x (Nat.sub x 1)) 0 && (!Nat.beq x 0 && Nat.beq (Nat.land c x) x)
/-- `a` without the bits of `x` -/
def drop (a x : Nat) : Nat := Nat.xor a (Nat.land a x)

theorem tb_drop (a x i : Nat) : (drop a x).testBit i = (a.testBit i && !x.testBit i) := by
  show (a ^^^ (a &&& x)).testBit i = _
  simp only [Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases x.testBit i <;> rfl

theorem single_bit {c x : Nat} (h : single c x = true) : ∃ u, x = 2 ^ u ∧ c.testBit u = true := by
  unfold single at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hx0 : x ≠ 0 := fun e => by rw [e] at h2; exact absurd h2 (by decide)
  obtain ⟨u, hu⟩ := pow2_of_and_pred x hx0 (Nat.eq_of_beq_eq_true h1)
  refine ⟨u, hu, ?_⟩
  have h3' : Nat.land c x = x := Nat.eq_of_beq_eq_true h3
  have := congrArg (fun y => y.testBit u) h3'
  simp only [tb_and, hu, Nat.testBit_two_pow_self, Bool.and_true] at this
  exact this

/-- resolve on a variable that is positive in the first clause and negative in the second -/
theorem resolve_core {g : Table} {ap aq bp bq u : Nat} (_hau : ap.testBit u = true)
    (_hbu : bq.testBit u = true) (ha : CSat g ⟨ap, aq⟩) (hb : CSat g ⟨bp, bq⟩) :
    CSat g ⟨Nat.lor (drop ap (2 ^ u)) bp, Nat.lor aq (drop bq (2 ^ u))⟩ := by
  cases hv : value g u
  · obtain ⟨i, h | h⟩ := ha
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2
      refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop ap (2 ^ u)) bp).testBit i = true
      rw [tb_or, tb_drop, Nat.testBit_two_pow, h.1]; simp [hi]
    · refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop bq (2 ^ u))).testBit i = true
      rw [tb_or, h.1]; rfl
  · obtain ⟨i, h | h⟩ := hb
    · refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop ap (2 ^ u)) bp).testBit i = true
      rw [tb_or, h.1, Bool.or_true]
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2.symm
      refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop bq (2 ^ u))).testBit i = true
      rw [tb_or, tb_drop, Nat.testBit_two_pow, h.1]; simp [hi]

/-- Linear resolution step: the first clash, positive in `a` first. No clash keeps `a`. -/
-- The first test reads all four masks, so the kernel evaluates them here and no chain of
-- unevaluated clauses builds up.
def resolve (a b : Cl) : Cl :=
  let c1 := Nat.land a.p b.q
  let c2 := Nat.land a.q b.p
  cond (Nat.beq (Nat.lor c1 c2) 0) a
    (cond (Nat.beq c1 0)
      (let x := low c2
       cond (single c2 x) ⟨Nat.lor (drop b.p x) a.p, Nat.lor b.q (drop a.q x)⟩ taut)
      (let x := low c1
       cond (single c1 x) ⟨Nat.lor (drop a.p x) b.p, Nat.lor a.q (drop b.q x)⟩ taut))

theorem resolve_sound {g : Table} {a b : Cl} (ha : CSat g a) (hb : CSat g b) :
    CSat g (resolve a b) := by
  obtain ⟨ap, aq⟩ := a
  obtain ⟨bp, bq⟩ := b
  unfold resolve
  dsimp only
  cases Nat.beq (Nat.lor (Nat.land ap bq) (Nat.land aq bp)) 0
  case true => exact ha
  cases Nat.beq (Nat.land ap bq) 0
  · cases hs : single (Nat.land ap bq) (low (Nat.land ap bq))
    · exact taut_sat g
    · obtain ⟨u, hu, hcu⟩ := single_bit hs
      show CSat g ⟨Nat.lor (drop ap (low (Nat.land ap bq))) bp, Nat.lor aq (drop bq (low (Nat.land ap bq)))⟩
      rw [hu]
      rw [tb_and] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core hcu.1 hcu.2 ha hb
  · cases hs : single (Nat.land aq bp) (low (Nat.land aq bp))
    · exact taut_sat g
    · obtain ⟨u, hu, hcu⟩ := single_bit hs
      show CSat g ⟨Nat.lor (drop bp (low (Nat.land aq bp))) ap, Nat.lor bq (drop aq (low (Nat.land aq bp)))⟩
      rw [hu]
      rw [tb_and] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core hcu.2 hcu.1 hb ha

/-! ## The clause database: a binary trie keyed by `index + 2 ^ D` -/

inductive DB where
  | e : DB
  | n : Cl → DB → DB → DB

def DB.get : DB → Nat → Cl
  | .e, _ => taut
  | .n v l r, k => cond (Nat.beq k 1) v
      (cond (Nat.beq (Nat.land k 1) 0) (DB.get l (Nat.shiftRight k 1)) (DB.get r (Nat.shiftRight k 1)))

/-- A node whose new left (right) child is evaluated before the node is built: the trie never
holds a chain of pending updates. -/
def DB.nl (v : Cl) (l r : DB) : DB :=
  match l with
  | .e => .n v .e r
  | .n a b c => .n v (.n a b c) r

def DB.nr (v : Cl) (l r : DB) : DB :=
  match r with
  | .e => .n v l .e
  | .n a b c => .n v l (.n a b c)

def DB.set : Nat → DB → Nat → Cl → DB
  | 0, t, _, _ => t
  | f + 1, .e, k, x => cond (Nat.beq k 1) (.n x .e .e)
      (cond (Nat.beq (Nat.land k 1) 0) (DB.nl taut (DB.set f .e (Nat.shiftRight k 1) x) .e)
        (DB.nr taut .e (DB.set f .e (Nat.shiftRight k 1) x)))
  | f + 1, .n v l r, k, x => cond (Nat.beq k 1) (.n x l r)
      (cond (Nat.beq (Nat.land k 1) 0) (DB.nl v (DB.set f l (Nat.shiftRight k 1) x) r)
        (DB.nr v l (DB.set f r (Nat.shiftRight k 1) x)))

def Good (g : Table) : DB → Prop
  | .e => True
  | .n v l r => CSat g v ∧ Good g l ∧ Good g r

theorem get_sat {g : Table} : ∀ (t : DB) (k : Nat), Good g t → CSat g (t.get k)
  | .e, _, _ => taut_sat g
  | .n v l r, k, h => by
    have h' : CSat g v ∧ Good g l ∧ Good g r := h
    unfold DB.get
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact get_sat r _ h'.2.2
      · exact get_sat l _ h'.2.1
    · exact h'.1

theorem nl_good {g : Table} {v : Cl} {l r : DB} (hv : CSat g v) (hl : Good g l) (hr : Good g r) :
    Good g (DB.nl v l r) := by
  cases l with
  | e => exact ⟨hv, trivial, hr⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem nr_good {g : Table} {v : Cl} {l r : DB} (hv : CSat g v) (hl : Good g l) (hr : Good g r) :
    Good g (DB.nr v l r) := by
  cases r with
  | e => exact ⟨hv, hl, trivial⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem set_good {g : Table} {x : Cl} (hx : CSat g x) :
    ∀ (f : Nat) (t : DB) (k : Nat), Good g t → Good g (DB.set f t k x)
  | 0, t, _, ht => ht
  | f + 1, .e, k, _ => by
    unfold DB.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good (taut_sat g) trivial (set_good hx f .e _ trivial)
      · exact nl_good (taut_sat g) (set_good hx f .e _ trivial) trivial
    · exact (⟨hx, trivial, trivial⟩ : CSat g x ∧ True ∧ True)
  | f + 1, .n v l r, k, h => by
    have h' : CSat g v ∧ Good g l ∧ Good g r := h
    unfold DB.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good h'.1 h'.2.1 (set_good hx f r _ h'.2.2)
      · exact nl_good h'.1 (set_good hx f l _ h'.2.1) h'.2.2
    · exact (⟨hx, h'.2.1, h'.2.2⟩ : CSat g x ∧ Good g l ∧ Good g r)

/-! ## The certificate stream

A block is a number whose top set bit marks its end. Tokens are read low bits first, as groups of six
bits: five value bits and a continuation bit. Token 0 ends a derived clause, token 1 is a new premise
whose 28-bit code follows, token `v + 1` refers to the entry `v` places back. -/

def rdv : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, s, v, _ => (v, s)
  | f + 1, s, v, sh =>
    cond (Nat.beq (Nat.land s 32) 0)
      (Nat.lor v (Nat.shiftLeft (Nat.land s 31) sh), Nat.shiftRight s 6)
      (rdv f (Nat.shiftRight s 6) (Nat.lor v (Nat.shiftLeft (Nat.land s 31) sh)) (sh + 5))

-- The test on the resolvent makes the kernel evaluate it at once (a tautology is replaced by `taut`).
def join (acc : Option Cl) (c : Cl) : Option Cl :=
  match acc with
  | none => some c
  | some a =>
    let r := resolve a c
    cond (Nat.beq (Nat.land r.p r.q) 0) (some r) (some taut)

def KEY : Nat := 262144

structure St where
  db : DB
  n : Nat
  acc : Option Cl
  last : Cl

def St.ok (g : Table) (t : St) : Prop :=
  Good g t.db ∧ (∀ c, t.acc = some c → CSat g c) ∧ CSat g t.last

/-- The tokens of one block. -/
def inner : Nat → St → Nat → St
  | 0, t, _ => t
  | f + 1, t, s =>
    cond (Nat.beq s 1) t
      (match rdv 8 s 0 0 with
       | (v, s') =>
         cond (Nat.beq v 0)
           (match t.acc with
            | none => inner f t s'
            | some c => inner f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, none, c⟩ s')
           (cond (Nat.beq v 1)
             (let c := ofClause (premise (Nat.land s' 268435455))
              inner f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, join t.acc c, t.last⟩
                (Nat.shiftRight s' 28))
             (inner f ⟨t.db, t.n, join t.acc (DB.get t.db (Nat.add (Nat.sub t.n (Nat.sub v 1)) KEY)),
               t.last⟩ s')))

/-- All blocks. The test on the counter makes the kernel finish a block before the next one. -/
def outer (blk : Nat → Nat) (NB F : Nat) : Nat → Nat → St → St
  | 0, _, t => t
  | f + 1, j, t =>
    cond (Nat.blt j NB)
      (let t' := inner F t (blk j)
       cond (Nat.beq t'.n 0) (outer blk NB F f (j + 1) t') (outer blk NB F f (j + 1) t'))
      t

theorem join_sat {g : Table} {acc : Option Cl} {x : Cl} (ha : ∀ c, acc = some c → CSat g c)
    (hx : CSat g x) : ∀ c, join acc x = some c → CSat g c := by
  intro c h
  cases acc with
  | none => simp only [join, Option.some.injEq] at h; subst h; exact hx
  | some a =>
    simp only [join] at h
    cases hb : Nat.beq (Nat.land (resolve a x).p (resolve a x).q) 0
    · rw [hb] at h; simp only [cond_false, Option.some.injEq] at h; subst h; exact taut_sat g
    · rw [hb] at h; simp only [cond_true, Option.some.injEq] at h; subst h
      exact resolve_sound (ha a rfl) hx

theorem inner_ok {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) :
    ∀ f t s, St.ok g t → St.ok g (inner f t s) := by
  intro f
  induction f with
  | zero => intro t s h; exact h
  | succ f ih =>
    intro t s ht
    obtain ⟨hdb, hacc, hlast⟩ := ht
    rw [inner]
    cases Nat.beq s 1
    · simp only [cond_false]
      generalize rdv 8 s 0 0 = r
      obtain ⟨v, s'⟩ := r
      dsimp only
      cases Nat.beq v 0
      · cases Nat.beq v 1
        · exact ih _ _ ⟨hdb, join_sat hacc (get_sat t.db _ hdb), hlast⟩
        · have hc := ofClause_sat _ (hprem (Nat.land s' 268435455))
          exact ih _ _ ⟨set_good hc _ _ _ hdb, join_sat hacc hc, hlast⟩
      · cases ha : t.acc with
        | none => exact ih _ _ ⟨hdb, hacc, hlast⟩
        | some c =>
          exact ih _ _ ⟨set_good (hacc c ha) _ _ _ hdb, (fun _ h => by cases h), hacc c ha⟩
    · exact ⟨hdb, hacc, hlast⟩

theorem outer_ok {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) (blk : Nat → Nat)
    (NB F : Nat) : ∀ f j t, St.ok g t → St.ok g (outer blk NB F f j t) := by
  intro f
  induction f with
  | zero => intro j t h; exact h
  | succ f ih =>
    intro j t ht
    rw [outer]
    cases Nat.blt j NB
    · exact ht
    · simp only [cond_true]
      have h' := inner_ok hprem F t (blk j) ht
      cases Nat.beq (inner F t (blk j)).n 0
      · exact ih _ _ h'
      · exact ih _ _ h'

def empty (c : Cl) : Bool := match c with
  | ⟨p, q⟩ => Nat.beq p 0 && Nat.beq q 0

def start : St := ⟨.e, 0, none, taut⟩

theorem refute {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) (blk : Nat → Nat)
    (NB F G : Nat) (h : empty (outer blk NB F G 0 start).last = true) : False := by
  have hs := (outer_ok hprem blk NB F G 0 start ⟨trivial, (fun _ h => by cases h), taut_sat g⟩).2.2
  generalize (outer blk NB F G 0 start).last = r at h hs
  obtain ⟨p, q⟩ := r
  simp only [empty, Bool.and_eq_true] at h
  have hp : p = 0 := Nat.eq_of_beq_eq_true h.1
  have hq : q = 0 := Nat.eq_of_beq_eq_true h.2
  subst hp hq
  obtain ⟨i, hi | hi⟩ := hs <;> simp at hi

end CC8

namespace CC8

def blk (j : Nat) : Nat :=
  (cond (Nat.blt j 39) (cond (Nat.blt j 19) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1ca95409042c970e7a8dc96a06e3725a810e60edb878043b61ce0187ba95a061ed94a8100dba91076d950241feda9090403b6d9010eda878043b594a01ba8760905977252810dcba8807250c8241cba9409061ea50e810145565db782902ca594c4241b7ca96a041f42e194a010a607fb8dca6a042a61e994a810ba6528042ea1ce010fba87806ebfb5a81987320907b59502410b7321806df594e81002e1c860107f2c60261c842410073210041f03fb6de010fedb88043fb6ea0100dcb72076dcc424100dcb82076e1d824100dcba20402e1cd810b83218041841dadf259681b8c965a06eb2596810b75438042e150e010ba54380661d502410b87528042e1d4e019752109054dd90a8196421090617259281a5c964a04b0dc85280773aa6281ea97609042ea5d6010ca97580402ea58c16616a592810dca5280402a148810261484241a8521090432a616014837294e010dca858054ea1ca81a87c96b0400b76528042a194a010c86528042e594a01cba860907b7218241a965409042ea1ca010dc8728061f2a5a81ca8760907b72a42410dca83806df729a8183a652a072995024103fb7242410dc9658061f725a819652109043b61ca010d8652807fb618241 0x19842109041d83fb6d6010fc0fd0fe00dcb52043f8484489c177125127edc94090449c2dd4860112812912b4402ea1c41225d4c824112b0075321044ac3b61ea5928187c964a072ea582410dc8738044b44ac4b006ceb5c943a06d7258e8136a50c8241a9632090448ad72a528100a96520541600dca65804f0160ca8758057cba840907b72a024100a86320443c02d50d01b5c964a041803e06307003d94ea10a810f61260f8004c002595141703d029d90e01736e9d82410ac132134ca63209044d450660680ba65380436994e01dba860904d0ad0ae0b00af0b20b10b3001842d4c86017ed7618e81b5da63a0490ba87580402a1d481ba8c96b043ee9d6010a8642806ebfb6281ed86409040da87609061e990a810feda8807b69902410048c18037258e010dc96480448848dfca9630906590c82410b7643806df725a810edb758044742e194e0175b863a0492006c03b6e10187ba96a05a0ed875805c87b953a0661d4c241701d4c8601965320907254c82410a86538061ed94e81b6dc95a04e5d80ed653805969b71d780005321004014c848106c0075213041a4021d4901879542a041f02dd50a0100b76540570e5fedca0904394398372a62010e6) (cond (Nat.blt j 3) 0x10065427041a82c46b06b46b82c86bc6c86cd71bc1be0600fb8758041e86e460f50e80e9128b5d643a042e190e01ed6420906e3fb5a81002c04c2eb25d6811b4347e8c0f20f40a864380448438adf2592810b54318042d5086010b742180552a18a81987420906618842410b87438050dd88681007b828c6001cc32a596011aea9642090401a3186807004b86ec1baa5f25ac1a8532090451a51a387a965a041d50860196542090400f7079a7532090402e1d5010dc9758043729d6011790b8531807b724824185a974a054dd08681a74c92b065d0c82410ba74380401be0bc1461c06542109043c41d9486017451bb0b90dc9628072e548241009652104006113d13e06216216313800b8722044e801cc848100752100401d4848100b73250402dd494198731090661d4424113c00b8756045944f058401d94c01281f01bc192d761ce81b5c873a041b8193b61d82411a20ac1641a407287dca6a041c81cc1e8417f00a8722041fc3ee9ca01005fc28068428a0e990a810a2002cd313d13513e13813f1600c5f8032a58c116d16616f16e17c005ac58e614c82411600dc8538044f800b9122cb954090401d084410074213042e5d06010087424040261d1c1 0x14d4caa42c143fb70c2410650dc321804cb2a4281fedca9904372a1e0108f17c40000987550449c4a07cb8760905387b965a0402ea1c81badcb8a041946c803b6e9012a21b31ec1e2001ac78db1b01b21a7a86c90b04784a80022422522622722a22b088d08c48b86b86c05a85b07e07e47ec7e87f47f07f8023517013c23712d16b13e07707f2680a023223a1a0006ac5b06a9d4ea42c113e16e0da875804212522212616b16813e17d16307d164173170172012feda809041b43b69d601249e05e29f725a8117913f01700ba903061dae42c10ba985805d1b514306300ca901041a40876c90b057067014cae42c10ee0dcb53804900cb75104aedc7509040372dc011efedcf98b043a8317816f1aab86c90b049a002681f72671fa854c90b0400b81f71f81fa1fc0b91fe0f417422507200ca973040b75c90b06dd7282c160000cb90304032e414154032a414100cba0106e57282c1876ca0b0488e1dae82c10b9543804372e1e01b85ca0b06e1b282c11e813b854ca0b0441630b40b32350b50e32341f21eb1b9ea95409047a06eedf2a56811e4004fc480314c860113db53ca0b07b714c2410dc8758040372d401fedc809042d4006e07642180661908241)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x13ae1f65ac10ae875ba0b061d6e42c123932523f0f50f223a26126d33033227027326227727926427d65dcb4a059772928127dcb4320907290c82410edb438061ee90e8100dba4107fb690241272a87b96b049e09d49dc00f02680e023522c0bf267326003fb6c6012a92aa2abb1d760a04aacab6e1f25ac112c2b9d98740904ad83fb662012b213023c2afb7d865a07b65942412f31e522d2722b822fba8d96b0472eaa87d96b061d2a42c11f72f52f72f62f9b7da65a061e994e811f600b8734045d0a98027127027327527627400ed865049c43fb61e011e000da870076995024100da767040008760304021d8141e98760907e61d82410097603061da602c13c02a1814100a8705042ea18e010ca86380436a18e011f7dcae98b045532a80b047ccab8b94326926b26c2702732752762782792a00a87538047949f03942f0007a6cb882d81cc01ef1b01ee753a80b046883078edaf98b042cc1a01c0afc6fc1a478469c01682651691ae1a11e01a60e01a71b61b31b500d06800c86050403260041b93c80b0437218e0100ca903041e82e4c860100dcb84040372e18127306d00cba91049f418419baa4c824113d1a2b5ca93a044f40654a90b061daa42c1 0x12e612207512c0763b53b72f52f82e72fc2fe2e93220a70a83240a90aa0ab0ac0ad0ae2ff0af326323325005f86f9716c23516e0712e32ba0040e4876950b04021941810e1010c9d82c168af4214c86010a53218049f0ae802150d0153a760a049b54edd82813c03b72541248cccb8cbccc08d09e4cc4ccccd49809b02a2e9f25ac1ed9630904980aa46c4beed7190e81edc64090422772780a927a1a727c27d00dc6a1f71ac10a927f37d37f36e26d85a643a049cc9fc03a1163854b90b04372e160107e1a9f987409061d3242c113517100df8a80a9c0361d4812a000edb740403b6e181b8ed75a0402e1d401014c9d82c10b97538040261d5c11f306f0e70e832c760a07fb71da410dc7538045087543804361d4e01754c90b04dbcdb40f98750904c8048c29d50e012fc0d75438042c47a9d772c2814dd6a1828175b860a0480c38970e3d9654090449c1a4d94390a94abc012e2a60fe2a5f965409049c8d8fb73e5ac10dc653805953242c1019875a90b04ab03b6ea2010c49c9fc3dc9f8cc8cf6e32a5a810a5036e1d42410b62c98ccbc9a43f0990ce8a80aa8cf2eb725a812a127c87ba65a04aa4198a9c03b699012a426b00032180c1fedc6090403725801) (cond (Nat.blt j 7) 0x130ef8efcf8003fb6d013e013a3e23e42683e71370b142de96540904bf8d983fae9e013aa3f0367ba8e96b044fd088613e3e3110bf72ba5ac11a50ca653804042e42d4302ae2fdcba6409040873a90b044dd0a50b50ac01a21a332c960a0402590041250843a8cecd33d3320d8653804032194010ebed8f96b043990a4ccd0acda4dbcdb0cecdc0dc8cf4dd83ecde03f61ee50e810fe00db94107fb65024100eda9504dbc3fcdd8dccdd400b96538045ffd94c82411ec987f65b046ec6e4a8800be32f0bf0e000c008540104021500c1008640104021d00c100853050432150e0112a06c00c8654041a82900321d8410f32210d8743804298fe029cfd82dc2a82a05ca1f7196810b30b40056c0261004100a94000402a60101000295004100a540304029d004100a74030402a1004100a530504df832950e0100a730505c0a7321804d8c40e436e00dcb1204dcac72a02813763b20a12f433e2f60e903fb7296410dca80804ebc212006e2710f30f61211fc00bb8dd8021d4dc10075430041d8c0da7438042a1d0e0100a76540459a1d2e42c13bb17d00800753050401d501410076501042e5d4201432750b04b8c19c18c2c48d420b413133f3aa0732e42be2bf074 (cond (Nat.blt j 8) 0x40261944198651090478419029d946010b765180593e268736a865c94b04896df218e8147a43a07c438077430a75c94b04032a50c1865a94b041d47cd81f5680872940b06196502c1437217650a04046b2ed328160363007532305198f8881e62b442f07846746c2ac2e03312e50ba965804347f3602244aca9b540a051f0dd0b911acba0042940e907b0ac8ec8dcd1b2a2d502814791ec008a0eeccb903bde653209054c9902c14ad43b87c965a0661f996c106f12243c00b7534061d6592c14263aaed964090508cdbee9f65ac133a0ba75380518e9f259681ea9640904adc02a1cc810ca8738043729ce011bc002dd94e013af3a407c3a23720f6ed965490493f63f9738540a061ce502c13f93273fab7c943a06e17252c1e943209043ee14e01d65e94b049d4046217a3712d8ca502c1b8c963a06eb258e814200ba3218060ca502c132a940a0402a60c810ca9838051a3b72a524100bdc43e7745ccfa6997252c1b7d963a04efcc8918cef40087321804c9d50281875a94b061d7252c1eda940904bdee36a5a81420ea965490400065403040195014198654090661d902417801d500410075403042882943b03c4fb03c8da03a01fcdd8035d95012b9 0x400075434061d650ec11213fd00f921d4c82414720076536041d8c8601986320907e58c82410ec2a719194b4a00d87308052821ee98e81467da63209058caa42c14a12928d2b08952a91bd2a0007e0a200c940305dfedc40905b865dc4b043b618e01010ec4ad1d84b51dd1e03b614e0143e0b985dc94a076ea502414a14a300553107827a0ed1230ec0eb00194c860143d1a20d5321804a52ffedc94907b73ea6c152c2ee853b90b046b48aae0f242c14b810a842f8ce3e60c82412e12fd0642ba705efea5902413323ba011954889c20caa42c100026194013eb653940b06a594c241f9853090508cae4bd53e49e13b14f728281853a90b04ab93fd4846910a908bb7f2a2813ff2a5024100e983fb6da014a04a14a23a6db632090528929129802e58d811f82635909cfa1098eeed7218e813af3e83bb3b1d96320907a58c82410a33f8dc8e96b04ba53b72a4c8241b5da93a04c00a8763047dcfb82c369fa5ac1876a94b06d769ce81537640a04fc430a887a643a042fcfa939cef93a4edc0ca7320905ccaa42c14e43254e675a643a04eccf98ee803ba3bbbadc98a04eecdccba4df61db252c106f3aed86e94b044f8ef0ee80448f8fc57d98654907a6195241)))) (cond (Nat.blt j 14) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x10e44ae4e9091d858c1a49e86857a42ec2f179c4b41c0cc0cf83f85a000b82390096535048e802614d412463b85bc117989a4361d46014ee4e6759321a043943cc3bc399216f0a200c0b55e1876c93b04e0a0580fedc83904dd8320c86010b5011d6596a52c107b473876943b0401b700b9652056e4372d9601fedc939042a82ad6d8324c8601fa9320904dd90cb242c10093203061daa4ec10713d2fc89089872fe1653bf75ba93a0616ea4e814680dcb758048c2df258e812ac13b52b53b0a53653a10e833e327640a047f8294ed90f804293220f22f45760a585a943a041c15b54e3e50c82414abedcf94b0489ee9b712c1b8dc43a0616e98e810edb8580400053205043dccd4cd83bc02e1d8c132e00cb761048b08c03f0021d4d012300fc13975c964a041dceb0bd4b9c3fc2d402f75dc4ab74ff5e481c41c95f470cec4900ca9610404aa10bc81acb9001cc81410601340dca63804a844c002e52c0f986549042e8cb8af801733a92f11740ea00fa965041b4cfaa1fd96c10b964180548bb73ea2c1fa641090548cfc617299281011f7ea595241473477232337011ad5b55b80372610123342447a2b320372a5a012b7fedca49051ce197292c133246e22d 0x1328540a042ea086015fea8c542a06e3714e8148057c0a957b12f069758643a061d6e4ec132a5e74355e9b86c94b06df718e8157056e00021d8dc11285e31270d73218042b4035d0d010bded7f94b042f43b5d960176dc43a04056000dc964043d837190e0100c654107fb715241603f15ac3f4014c80c14bc56b0fd0fe1e90052101046f835d94e013a24ac53eed7f96b043b6dce010ed751804c0ff12024021950c19865209043b83fd1ec3b44817f0eb54fb2a195241b85dc4b04db1cee14a8116c26c0edba78069ee14e81015814d55bd5c15e436a14e015703adba8dc5b04ea8075dc94a055e02d4c5d5028153e5300a87318055c95aadb72528156a87b643a0400e10087535043856872e50c2415735a2875b94b0402dd0d01564b7dc94a06e372528152575b843a0405ccf13c0e913c401d94c810097533052ad80098537049bdd0dc865804fb8427f1344fd0edba58044d296dd8e815677c00620eb5f7604c8ee42dc2e58cb242c100f986504ad2a3718e813360a8321804df20cb242c1832b90b069f718e8100c873504372e0e012282ed063a5b873a06193242c10dcba5804fb52fc00f900a876504b8d6d94dcab49881b4021d95c127a40025d9401) (cond (Nat.blt j 12) 0x15f3a76c93b0579d3c86c08b06c6df618e8100021d8d410a71ad096f169158c9e83005ac8e405ad5bb5ae2245ed0048418cba002e595016ea4b21bd1beedcfe9b05ba3fa61da414a9135432b90b05a4245b846c5b95a400ba984050851c54810caa42c10dca4380690b242c108cd8db8fd91cd1e92d80398f41ec02a1cd010ee0f00f33bf0f40f65b42538978aeb2592814402e90d810ba4218049b4ca9d0281091d15c11b4d8031003ef33e421760b042a1d0a01004470f98764907e619024112b00ff55a43a87c04a8026e2ee0074323040261cd4100a7434069f258e810690f2a7c964a069f218e814a25b00b8000261d4c1426428211d97b93b58f01958fcc0b70d6e859c2a21d658ec122462716d5ad62936a0600630625b05b2014a94cb242c12a81fe2a94613f152a502f9990b8d6ac6881e92ad2dd342057d4215400e2009865704025950c156d009754704026151c15a64e598432090429818c3b85dc5e1a8c032e4cc14640f06c218c860112b0ac632b90b04372d8e01b65c94b05207653280402194c015ad0c865380403194c01123fedc86904fc0fc442332b35aba7b653a056e8372e9e010d5ac05f223152a233002ea14e01a85c94b0486150281 (cond (Nat.blt j 13) 0x43b56c43b819466ec32b0fb0a412a3b1008754307b721524122e0c8530804014c404106500e95ba42ec5a8bcae9f252c156d16a6220702f307a33566c00d964504f841d6df2a5281ed9320905400864340489c8982d8c8601007653405daa10e81b76c93b069db64ec100b653106ea3a52c12a20feda78076a3a52c1b5da83a0464b4a86c94b072a0c82410ba865805960c868101cc772ba52c1073b7ca43a0400087633049e0196df5d8e81276143660875d93b043990f49b405bf63f2a8b7d965a04063f6ad6222b96a84396a943a5f943ba65d94b050f001e61eb63a1ec0f11ab1ed0f215aa0e6aa0b75408045fc02dd8d016b95e367e6394322e1726b7ca63a05c8c7bc02e20b873080401cc80c122b00eddaf102346f21d92bf42e1e569accde17d179d6f2d72a0e8157a5795e722f5bdda8320905bec8fb61fa5ac16245fe1770fed858058908c48da1769ce81019ed9f401d0c84106c0fd2a50b874280548002dd50415b4d94320904a917f56d48b2a1f652c15fd22e0076434057d46e769ba52c1b7da63a057846f5bcdbc405e85e95b42305eadc9320906ea324ec11221c18d9c3a60c824132d67106142f063ba7c93b049e54b41902e9d96015e627a 0x106b005430604e9cea0ea4015040410054201040194c0413a700642010661d8c2419876209049fca810391c4e9801d0c0412402a61c4167b6b04fb00a9756047802a550e01340250804100943010426e84657ba4ea4ed4f801a9d6a5a00c530305b37801e8c34292a70085303040088d12cd0e53fded13f16a11a0ef9595191181194076a5ec1b766276c43f7666e25ed5e05257b34fc014b1afdb818c8ebce94ecd9530c2c1018e8ad9cd5cd9cdd8edbdcaddce1ce9cf0184ae12bd5e53e8025500c10095405047f4024c814111ae9d89aedcfd6f5ba6df5d968173b4ae6736bb7a13767666bd7206a04b677908dedea1ce9ea92d52d003787a53794fc002e1d420176000b87520578401d4c04173a3ab00854050476756352f44325625a77224b94b600ba53604030c8141ba9c30b04ccd3e00328c8c14f400dca3404c852f4000b530306d4f0c2c100b310104cf800054205042c83fb6d2016242a06ff720721363db43209058900372d88172072272447719b9c6fc8e08e72d8c824127f4e11e611bd5bcc1c87f821730ac66662e5ec32477962301a90c9d4c2812b22801e806b32167862000032e50c10f500b94360402e595814ba5391bf06c0e54ea0ec))) (cond (Nat.blt j 16) (cond (Nat.blt j 15) 0x42b5ee83c5df41bc0150810129ddc1878061e4cb5decec54d5e899adde81fc9fc183b7f26281a5b764a04c643921b045fc92109041b10d88428107998762190401953724a8169c001abfb724a411a6061b53b5d4f24ac1854c92b046958b41fdf40a841f02950c601182675584340f98762905062063c013f9621090470153258a81854962b0437150e01dce985a0404ffedf965a04d3001b84fcf985409053f17d4b6312862007302dfc1fb402e9d501bac875a053e12ce1db24ac1c87f96b053dc29d88601edfc85a05887242c10ed54380553718a81018e41929db24ac1547620a0618b242c1f986209055d97980190dc842813d52a1ca8125efca4cc352ec006806a0074201058881ad20a321080401484101007210404cfedc919041825752c91b0477f0a3b872a05fb4372e8e012a953242c17b5badc75a06eb1d96814af021cb246c1f987219057c16d006ff335a3b762a043b6e8e010036f87f97393327b262e2201e96e1928101fd91d96e29cb242c10074325048542760b044e97e029508601b54c90b06952e42c154a760a0568c8954ee9ca81467014855f9695784026c4eb47146e7ec46d5ae0000c84101003210604010c80c100432050401084041 0x10fc0087627040218c94107c06390366e6600638a152a42c10018be0b96ad6e9776876c91b0418ec853961b0551d84281fa961090400628d3e1d7294f9181857bd3e818f23235a00a4063c0f960ee58a8183ba72a056881a43e95fc18e6319940393d5a0854218053d40321d501713d418ed57b07f063acf815fc3fd5f08c818a40b97428042e9d0a01006421307ea5d0241a74c90b04463d062f818a7a96210905d4e58ac10018216fe00ca92305d4ea4ac1003d41876061dc4e5be401d94881061e1f91ae050638018bf3b453f0f30ec2266e40ef67353b962a054ee1ca81621caa42c16ea625008d5e8818b0579062f81fc18750b85218059c9afdab818b26310629614aa42c1622062e418bb7bd7e453b762a052c03b6d4e01b5d864a040061a036150e010e85438042150c6016eb00d8654040361d50100e875405ee40361d841062c21fb65a81cba9209049d018018ac2a1daa4ac1754a92b05d5364ac16e400ed75405ba01d5ba81d9acc1d00063fa9620904025880c10da965805acbfb64824100da923057e6152a4ac1061b00fca910904032a44c13a1edc910905ea0187f01db9ce9dbc02a1d5015b90a8752807fb72a2410a854380418316b3) (cond (Nat.blt j 17) 0x1008764304021d0d815eb0087426041e19c59d96843a8197953106394ea989d1ac5cc4acac0197746c5f000ba8320489562bd421c90b042b02b4921bb0196d4290659c4626064b82bbd908424166a5fd92c10b0064d0075ca94a04fd3ea50824146975c942a04c380062b1f99fb12d54943012ccafd3a419270649800aa4ed7a773a942a05ce994a8153e50842410648c03e591413e173a642a04cbe993242c10ed753805485902c175dc42a0421d4860101d076210804214842010872108041c01c60ee50a81fa96219069cb246c1fe94219041864064caea7246c16b07b1774a62c91b05d6a59281752a91b060ee98a8183b752a06e9b252c1b75e94b05eb803b6dd81642c91b04e0ed7528057b9d7719281000150c1011684ee4ef546320a053c95d0015081810b40053204053b8019480410075201045a440b000a8654042b07620063cc187457f5da0832108040139062ec5f418bd060a5bf480609019263ba060a1ccfe5908241642910b04182d6f6060941ad3e818fa06c67906d72672796431090418bb243e849c7a5fcc02a1d841063b428508dd4ea46c1ca7f96b05ce400f90b1236063f4fc88ddae021286d8e5eede0000c84001547210a04014c4101 (cond (Nat.blt j 18) 0x400042105041d9082011004f9edfa98a041a25064b8006506f85b963a0419c18b36a3720b8c964a0419c182a4c213c17b060ac1a01a40843962b0613258a810dc84380407ef131766066e5ecce8ffb72124100cb85305be01b9dfea96490403aa594100f987506617d92c100cb843059f832a5d2010b96208042e590a01009864107e5d0ca4107c0b8421805187fa988241b7c864a05fdbe61082410b74208061d298ac10018f20678032a592012607bb43a77f064eccc661fe5ac1063a7e590ca41003067959a6a594ca41566012d85d92dc032e48c117947500fa9630419b25be006532107ea58ca413480dec8197c4ffaa58a41065f83e805d887c963a04197420197624186d060f18f596ba1360f77e50b8731804c5d882817e40543108040065b821d4c2016b5536420a058dfea590a4185b964a04006110321d4e0166200c8763059800753b92b0508487a200cb87104196b7657e6fea976907faa58241f985329042e14c201065a9d4e582c103b721da41876ca4b04193e0064203042883fc193f853962b041824004ac19355aa0ef00865410402150c815f5008542204021d50410b308542080402150901768542a05da1502810751207b35a30b00ea0eb 0x137606681a99e902d50c201069ead3618a81643910b0618aa46c122b00a948f6a4b246c1862c91b048f21d324ac1226062c01a71069cc197827a0a543080696e1d281062ad2e81978001a5509d86c10dc9858046b89f4006705421080429508201f964219072d9086414a873b18196e06088196f2a27be278060945b69f719281a5dc64a0429d082010eda5380418fd069909ec077106991cec372a120124032a1181149c41a7773d0668002e991815770ba420807f29086410058a10b246c1b8dc64a04502e3729281b5dca4a042e1082011b5842a91b046cc7b5bbc99807b60a20002a6198100ba961041a284eb06392a7f29a814f90a600ba865042ea612017f10668403fb29c10698c1934fedca39053e54d47d41a610a11f92752c14c8420113c12112543b962a046885c4372d0e017f2471b4c962a05cf019ed0b421080419f3067be615086410ad0b542080432508201063f0025909c100a63f1a66ac6606616e724019508c1754c92b04289b980371d5010b96438047c87c05bc6b94dd88681431620b04214c42010048c2b8006b50214c82010a8876ca3b042a13b01bcc6ae72b1857002a591415240bc217640a061f250a81066a800751c18ba36f32c))))) (cond (Nat.blt j 29) (cond (Nat.blt j 24) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x100dca8404ae91ac4f0032e18c100ca863047801ab8070f98621907e6190a41a3b862a054ea18a812fa06b941aaca5c864a041aae005d05a80321d9417a82caa21da50ac12bf2ab06be4193177c06888361d4201759210a04a8060679d8bd3f459876429058bc19084201fc94219040067d09f4a801b4006af49997cff2a48641006bc5066d419ee06aa55c44f019a006ac4ba8a88196f77f77006ae432484201538742a05fac1ab90640b87418041b4196f2ee2e906adcba81ab5069f01aa7069fc0155a9fa5dbd3f5db01a745be2e627e067cd8944a819f5854b92b0614ee4ac1065801a96d46c46d0206c1b97a718006a8018257e1068d45c86d419630018b0068a01a7d33f00cb867053a419ea3801084101256e0b809e17fc88c8889e41a7d1e21b54f07a385dc64a06df7192811418680609042e60659c2dc8420100b74240402bd06aacb9c1a0b801981a73017b41aab1e106aa578614ea4ac15aa001abd06af8b88d653942b0419e63a3066b4025080c11bb06a9d6f7f2a482411bc1f9063d00102d0019080815f20b76208056a9cec0007642504025909410096213053007542304f076241ab206acdcd8adfe594ca41066ec19b343b762a0552dd8a81 0x1b5dc64a043d8ae403b6d5010f73a10ed53180694ed8ac153a761a05b995cc03203383353370037258601066bc1a6806da97f9fb5a880258844132206c841a72064ec02e1d84156e32f2f13702f43752f7001afe0064212052b818fc064e19ff250842416370a906d900671060f01b2f06ac01881b2d7bb064d81b250c19a906d8c1b647e7069b5fd5b942dd886016640b2702a4990a84197c01ee18d0bd01b60fed9649059e89f828cafc021d4d816f8101af7437642a0419350d7642805fbc197e1e81f01ef002a4206bc81974279065dc4a8bd9107e001839060a5ef01a6385ba74a041a64626066c699324ac185ba64a06e9b24ac1303234642c90b05fd01cc01821d4c6016af315420a059e021cc42016b273a621a04026d0fe065be9cf24ac10ff0ba731804c5d0828100bdcb98031909417e906800ac81abc2762780fb2242af065889e81e48a81823068cc1b2b069dde84af477a22e12a02ef065901abd065a552a58a81065abfb658a41064c9886482c12e12727e500398884bf8434ab81ab82720854308043d87fcaa8193d2750742257fe0608c1a2e06c981a725373202b8ba9c92b05df09e88d8193e1e90658cbe01965005c818f6526061b418ba4aa) (cond (Nat.blt j 22) 0x470f4722fc9420904c59082810b7310805f873921b057dd7adbf41ab506ec1bd1b9bf2a50a41001ae436e22a378631920b04db17a1be81ab206eb4cd9b8c4a0007e06ac4196506ac8d9418fd366067e978dcb401d8c9c17c31d88601007621204e981f06ac186c0dc72180418600a8531804031d48416ad36d4f206ee7fb714a41a76c94b047dc3714c60106dbc8a43bcbbd8a41838062d43ae1d601496f019a9864c92b061cf24ac15ab0cda8029d5041066f467f612d00dfe964290485bc061bc18f2064e4312b7f412d066ed7987e41aa41f80a8621804e8400a74218044cd90f24ac1078066a419ae0a1eb8f96b05ddc60feba5804400794a9c01d90c01066a9fb01a7c1235be07da53b92b04294c4201013068dcdddfa47b419b01ee00193c52cf9873290429c6e14f218a8157a066a0dd7e61d0a411e97e51ea066b00006210304018841410669e61d8424164019081c100864250537f332f4b406ded2d4193d3af367621b90b041c43065b819321b53353361538489d38a61fd92c10080ccd0ccbe5950a41060d8d80e00e9440e46f03315a2060d418b853dc62a0418fe1a9f718a81001b2fa5b964a041b3c5a807806998006cad2e01a234b900197537f (cond (Nat.blt j 23) 0x106cc696d90e8106cb99c0020d0019a3067c17816884e432190a01a7c862a0429d90a01216819ac8b018ae4000a96218041e03ccff42a1c8601062dc18aa72667d070c84b01f158c1a2a6f206aecaf80310c941141a25065f019e95b9238f986329044c69f210a81a5b863a0496367a9000321c941224821c90b04b8c03e611416a3065b0ea5dc43a0419b20eda518041b33a7dc42a041b300ba721806e3710a817a0a5b821a058b00063f41bf006dc448c1bee067de16a58e810628565080670e20d762180418a66f566c07085da1cf0bbd9899e019f96e130ab4ae4ae99e97a4406cb003b61c01062a1c8ee3a1d6813418a906fec1b24001a7687dc42a0698f24ac106df59e018fb061f800063212042dc0258c941621940b04ecc18b721bb01bf873f7332e606584f919bd886a42c10094325040298c9410dca62804ab19c0abf29be52c1061d47a9bd818f206dd01afe87dc62a04006fcc187606bf02dd90a016f37216f400032589013a206fc0187306be42b8de44f4df000f73a5007642404e81bf41bee2c1af76ef00d007652404e8c3d0e888b019a237e98763290419bd06ba01ae906fa81beb061b81af466976c4e00b7631804dccdd994e486c1 0x429418ec2ee6e81305f46aa097e4cfd7e84e801255f5131063d4206ae92901abc2f92fa009a4c862a057b401b713e863c92b043e832508601fed942905406ad11dc4c86883b6d8a0100b64250486bf6b106df41aab43a862a0579834632e4a4c962a057a57ac06b20659419e8badc64a043b690e015e8a4dc62a040075304c41a5206884af81a2b06584187a228a8dc64a040371888106eac3d02a108601874d62b0761fe5ac184dc62a047e43f610e01065ea10ed8ac10dcb8480404623c1aee97652c100ba5450449419f5a43b92b0419fea7dcb6a057ded9324ac10edb65805900db86104398ab41930061a769fe5ac11f61f706dec3f69460100a7436061f719281a5b621a0418a6062c2d8b242c10b9069d998cad0acc06a000ba7500418e206cf41b6e00ba870042e81a6a00c8623050e42f3fb718a411a5069b15a41aa60b406aa0ab41a712ae2af0018ea77f3f166d000190c9412730098647041801b34067a01b35069f433cfecfe81dc19fa3f6068d81c640639ddf1df41b6d66a3ed66bfc9432905aa000063210041981a680fc987631904da07665068c820638dde199d9980062d5cc41c3d0ff778067fcba490e434372d8a01108cd9c6d93242c1))) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x5c94c865943b04a247b0006de81b3006f8c698025908c13f927d06cc018b7ca94329041861cba9429044e2a5324ac1a94c42b05ecdfac1c217fa4a5fedc429041c24070e099c1c370765318041bfb1e47bf076310805efe18e486c101cac19a42ef2ab2aa069a47b87a84a0b98294c820100a5434042b47f40190c84112771ff819e9072f01c3d1ef072e89e819686f6072c83b81ca923d2c94a742e13c1af3819740659c6c4232b06bb0196e1b806d9c1c6506fe81bf80019ad1bfb61da4106d946d83c8196c16222b0a10ed851806169886811b6767065b5da019ea27d06bd42e10c60106bd4006fd0b7ec28fb03729d201011ec3e41ce9065b10f41bf2120fa9210904498047506bb9283658842412330f616a0668f2a484241843a92b04b00a754505d0ea4ac1081ce2073812b06dc5001bea063a81be8062de1d2a4ac1066b41ae4537b7d864a041be2000361d8c106f6a31c3b5d0e0174dc62a04000a7650041af206dccee8681ee8193606f883b610e0112b072e01a81cb60874218052841af5685f4ba1cc899c006e981b72068e81ba706bbc1c0192c7a8468072d0bd11b01a764e81c1aa8067fc1a6c63c2ef0a51b81b51b6627a7c864a0432190e01 0x428c99c18620a50a606b80186340187b586dc1cb601db72528176c0d765180435d44201f9651090401837248601009421204192e5324ac1060768102a803f6d881072c019c00618418625fc062d03881921dae52c100ca92604ff1c7b20609c1b350a6060adc88206acddc81e41bc1e01dc8e80865ca2b0618f28ac1071b82e18c601536421a046893009c81dc5f41a81ca306ac8032a598107287fb728a417fb00cba4305c5019ba060d818370b700fa9670473222e307421080661d4ca419875429047a019a00754308041b71065a0eaa1d258ac132a4214eb0093290708818b4fa64329041ab6075431805fd01b6e00a6545041b22b8ca65a041ceafa85429052d9fa12c1f981c41bb7326853921b041d4c420100dbd0c4e801c3606d9c1ca7070f46f5e981afd06da1d6ea5281067dfe61d524100a9425047441ae806b7ec17d070f81a782a179c747fc006dd81c2f074c00259084142c1b800c942504a06cc837250e01b5dc94a0418e727ea50ca4196fdb5a041c6bdbfa98a04000c9826052ebfb720a41070941d263614231af070a01d5082012a6070a21d6e92c1921ca0b041c27066a41c64875921b041c626eb75b864a05bda19328ac1943ca2b041a66) (cond (Nat.blt j 27) 0x10764318041be908898aec1cf20f9062d83e818b7003dc2e03bce864dc2b05100c920304f22a3428c07e6073cae5328ac1071942941d2500ec41bbe0640652a32f4067063dc1c2c5d5e81de7077a12081d27074a01cef06a06b0a506e061f83b81d24073c01c64005865942b05965086810b865180400b206a0ec2c1cff2200ff0e8ca942090418e30609c187c065062821e50c6811c3ac2b038c7ec3b61960107886dc43a0618f70ac1431c20b07fb708241001d0aa01cbf0e60628c39c18a4001b207bf0e60bc0e50e42a7001cf40750b6942ca0b042e5ff41872061d81b41afe7bd0e40ba0e30e22a501eb8032a50417c0372510116200dca4005dc07b76da4b041a3801f0640fb621805fb6dc92a05f13d00edb620428402dd948100eb76505647b7690003ee580100fc9620403fb25c16e1101da90bb061ec03b7214100dc872041962063ec1bba22f00180dbc1b7c0864218042d9086010c6421804abc1bb6005421205ba818b1fedc649041be506cdc1a6d394cd4b41da007f244fdf98183b072b4bc02ac19220728c3b6dc601101a6d876ba4b041ca6703b61c601060d04072e82901bfa072980072f402e1c481072ee1e508681071fc032508411b3 (cond (Nat.blt j 28) 0x5d3bf003d17c4193947e4a5009d8032589815f613500c6421041d60075841e620798c1b2916c0096541041b80150c981986542904486a5950a410ff061901def121125075e41d6106098e06e157a83075f81d63065070e89dc4fc4a81c790fbc943109041d7a062cc1c89ec193f001d7d075901b24075941d7e7c58c6076b05943c21b04000c921307fb7086410c1d78075e41b2007585bba9dc2b040741de85b5084d05cc1d72075cc024a30d0c1d72366064dc1dc1ac1c315e3643c10b052500075bcc643ca0b04c070b8000c9545044901d7c441d71075c2e37256810b86508054077801cc84201004210205964842815aa73b862a041d904201141d66fedca1906193286c1862ca1b041c225b400cd81927067381c215b3643920b0618b706c1a92c10b07fb704241001ae8074a6997712c1654a92b041d63572cba921907fb6a4a411c1ae50e8074bc8d400748002e19501076b15e420f8137074d81d37016948c81bf50e586dc94a06a50c4241431920b05886ca94a0418f733c00dd41c28066bc3ec390c074d41d34181d31074c02c43c83cc37e90e87bd0ea00ed87404fc0000c964605b0f3643ca2b05806fb03c4022d12c0f53c18f1062a802590cc1 0x1670203076a4183f1051873a400eace81a81ce188681181da7060f69d6e52c1a7b643a0429d4c6010a7310804df80060ec2ea10e010ba8318054e188681a84c92b045dcc6108281001ba2079d402a1d541077d41b6b0fe062cc1b66070fc388ed06e4afc19539d4864b92b04e13717a138081cbb062912077a139c1de7065ec00671686ce16716d700371948106ac00371950123206ab99888cc031508c1069e86b41de5127081ea306da85dc1de30660a407790007a8419764e2207918842945881e34b8dc65a041de206da61ed50e81cbaf96b04da6d5324ac187a621a07b7f2d681667668669016e4de01b3f076901c64004a4196d065b9ca12e81cad075805161072b9898f654b92b0436190e0106a8c18e1069bc8941dba0fc061c61ea48681071816d41b3b001a31061cc19bc070fc1b3a0093f6072a41a3000875450419ec9874329045e059858c1a2f0ee086b548c5a42982ec1c6f2bf00196646f64dc92a041fc6dc9071d81870075d45c66190ca410790ed64380403b6190100f12f654c92b041872073077f44bc4cc01d50c81b7dc65a04ad81dfc060c81af0071997a46c16a06141d695fa74dc92a06a590ca41c8fa96a0449c6840661064e8681a5f4)))) (cond (Nat.blt j 34) (cond (Nat.blt j 31) (cond (Nat.blt j 30) 0x419712b60c9543804032e18412b5062b41801b7d721060f81f25067ebfb655241060f9b073b81e66064681eb7008542306615082416b86be008432106e1324ac100c87570403721481075fedf721681a7dc85a041db00edb748041ba206cf803b69c013c1bbf071c58e41c7243e0710662471bba74b92b05d2a18a81062881dec06c74ba82a050e084281a82c91b04019b801bb306bb1b8803b615016e000d9018060650ea7318041de5a7b843a04187a00de5aaa9ee59681360438621a0418018770778405395b16674ba0624bc1b9001e7b06c37506ea802a30719802e1d541ba7d95b04dc90801c6706e9d9c41e32a8dc65a04007ba00372488167707899ac81e27077b8de01e28b54d92b041980465073e17e05906cc1c41a3c071ec1c82173078905d01e25175063840066d81ee2066dddc48dc1a7f063812ac1d76072b01e24b86c92b04032e1941069a01877071e4036e194162613d00db761054ac9b01ba3070d41c36061b073334fa06df418a65b14702250ed75080418a74f0758621a0536a822433007389188fec1de175ba84a04036ea04106ff01c6306dd29d6e12c1076b41863001cba061b402190c81077940214c841a83c92b042061dc1b745b3 0x13ae1b43830088c1844edc809c5f13c6fd2c1eaf064c01eb02b026376da94a04c07aec1eb1089f4389a0e0060e4196106aac022b0a765380439d94e01a76b94b05dbb61281064f210f70ac106a9418f80bf538421a049011d88f04a49d019372d81326f7268584cdbd3b7f25e8107a958901ea62a623975da94a07b6bf26c107ac01ea60ddc02ea19201065b41a7f003d8021908c117a079981e2ba84dc2b06dfb61a81073ac3add4e010c2982bc1a7a064c006ec079881d3c0789c1e63073a419280da75380402e1cc8137b0da7318043064b01a76063a48a09a050658c182423eca86429047e41cb3029ee19681064aa6194ca4122426400fc8f6eb078d81e3707ce01f39079e019b4079e41e60070d81cb41bc072d46fc1cb61e007a849881e77212e41d6c064d72e50ca41cb942090402e50941b94dc2b04197a067bc5d72e48424117916a085d419fd23626023e23f4210019fb07988dac7f85dcdc85d44003c93ec3cc7cc7c85cd8ac1e611f41f86b946800db9230433696bc1fc074c45985d859c5d4dc05cc2a18c601024b7246810f5b92dc1b043d44b0588032440c1074b128005690670eb4f41ec0bf0b21eb06f801ebb0c75438047b07c02fc03259581) (cond (Nat.blt j 32) 0x1658421a06a0f70ac14c294906c82eb725e8113976ba84a0596ea0e81063cc1e43add9601075b2dbb61281ebfda7a043fad96010019e60edba680419ad26996e4ac10700720ea7658069bb61281eafc97a043fa99601007d8187f1fa06bc403619141066f819a606ca5b843a04ea01f6e1370ac11f9758421a05458c82810a7510804000ca98404193d2b636f06806a065e41a40069b41ebc069b90201da608ae960774f4066906d87e01dea07498f009a0197407acc8e07a8032508c11f62b707ba81d241f2a194a4107bd41ce608ae4ae11e8f987b0199b01ce0ba3b7f25a8106465da92a041ebc009e859cac81975a85dc4b041ef000feda507faa1524110709cc8a8dd7c1ee1660781ee22752e201cc0ef41da007aa41d7c4722b02b1073ac3aa18e012a4065bc9801cfa00ab45076f41a8a8b2a14ca410669c1cf82a223e0044ac5c0150c4811b30b75318044bc9f80075d0b1ffb61524100db8530432a60d75318052fc1b61065bc78c1eb7073c46008cc990a065ac1925074881cba06ac9b0eda7380419677801a51fb064d07f88847fc780a841eb4073b832621be065a4188031080c1186f002a02610e575c065901aae060f01eb4ca86329041ebd22d3af (cond (Nat.blt j 33) 0x1edfa97a0448dfa9bac1860541922076c41920076c8057f873942b041bbb0fc07cf01a2100010840c107afc37210a01281af407d8c1af5153ce18e50ac157a853942b043941a26067801dbd075d41b6d0bd0688e9ee18e810037250a0106898aec1bed6e80d7530805bac19f6986530904b068d721be52c100bb81ae8875c93b04cec1f62436943c92b0697724e81a94210905b80acc1a290da521805db2a52810679296e10a81075f3b7f21e81068b01d7cfc84109041b3d7c2ea10601064cb2a3e52c146bedfca7a0400a64218049f52ed4b0182d27f0dc6218041e6308ab4ab8bc419f62a83ac271066ec9c89cdbb4006f068801f292be06ae0cb039d09cd2a52fc0dc751804207ce5aac99499c0075c4c841d721a196486c100b865204e9c19f1b6da94a04edc2c9e881f6107cdc18bf06106cc48f819e70a3166516420a041980201b3706ce0a842a41ef92a00a5067941efa3b50b006cbc1f3f13b31d6ea0e81ca8432904b518430a04d943c20b048e000bf1b977e2ef1ba77b0a907cb419ae07cb89ecbdc2802ac1f3a07cc36bf262816480765108041b300e7651804014c40010a00a11b1066f02880210c48106c945802ea1460115460c82810018b1 0x1074b41ef12d99c9edd9cda1327e73b642a04021884c176014bbc1916cc1fe12a50fc060bc1fe22a3b82dc1b04b99a16c07edd976a528113d07fb04b1fa73b82b05a069c41bbb001a7607fb41a790075424050b81fe807521080429c1fe9986521904007c941fff008432504369c8601201fa81d4e01cdcc81fe7069ee9ee10a81069a41bb3075847b4216206a8019612a6064fc1df0077c40074e01f7e07eb01f6365ca94a041bbf070b81dee0dca86807b7f29a8107500184189c06884706eb818c1a64001b2f069d51f81a745310001d95181066ec1cd314306cb51f0025084c152e7fe2fb129068b8006cb81f7d7c1b2f52d71d5c19fc0a73208041ba8741a3e018b8988186632f572e508641355ee50b286c17f6124265068a41fa90778f2a5086410fa12507ed01faa201d94c2010fb06fb03f41f6d068e41a3207db81ba373ba82a046b819f5ca84219054e108281538210a045a82dc1b04994012c2a6064ac1b7d061ac1a335681b20a753080486ae261942c10b049880068d8bad26fc0689c66ac0739c71297f06f106199b064a01db7064981db800372482010093202040324c941197f48c418352fe10cc01a322e739be01a23536210a05a9c1ce2))) (cond (Nat.blt j 36) (cond (Nat.blt j 35) 0x42061dc6890c0c00a841f2842f0e9001e3e0a091d32a4a813e542127600be81fe80764308041fe807fa48a81ae6ca843090508a10e486c1078e8ff41fff2723e1001ae906ac41e60063ac8c09cc1e6a07ea41e6b00bc44d4ed16dcfac1aae28287a181b7b06df0e8c6acf8d28018ef37e17907ff81e384273e70c206fe81ae806ac01e3f063a88bc9c81e6907ea01e6a005ec9c45f4bd01fe22a607f8caa41fe412c22506b843b4007ff869028283bf17907f8c5e2df6a528106a9c1ee33bd74da92a04fe8007fa423ab37e13d063a80075c4e881eef17c27d2a3061a0ee41fe01a22a413207fdce06aa803b5950107fdc1bf306298fdc19a154da92a041ff81730a08807bd6782ac062c1c80de45e4a80a8436392ad27a37a2b006af81d6e0a1a4dec5fc1ff32a606a9c1fbb078bc1bf106a80197f2af17dca86219041eb306194098642190661d08641642ca1b05fad784021951410eb8648041ead007642104aa449c183a16807ed7aff2628107fb0bc5da994f70ac10640859ceb85a01fb207fdc18b307fb45a400a0f8dc2dfb596812790feb73804aaca88aa406740b8642805707a8001d90d816a34bc4b847306d9c1fab078c43b6dca01069bc1fab 0x41f7f070881c21521c40b055861b714a815a900cae1e4842811c3f88ac3a8cd81b3387b940a06e4b042c1430065e8042507f0a3b190a486c10e60ed864804c941b2e873b92b04fcddbc88488c000b876504372e1a010edb8680428c1f2563843d3fe0a506c066e8bf50801cb306cb003725501063a4e0778428bc3ee3f206f969f725681b7dc95a042836075ac1af11ea1c28e206f07cf418ba2eb5b2063d47c3b7ea568106bdd1881c61badc95a05532a4a81067b428b9079f295324ac1079f3b7f296816c02f72fa0da90be0b94bec1b291ea06bc81c3c067a82079e8bf0bc4bf81ae4062c401e706c07bf818b0001b418390700dc8648069ee192812fa06bb8be01c38079d819e60690261d506413bf06bc81cb940282a076b5ee0035d4d01076883e0388036dccc107ff8fc402dd4c01071f02dd906017a8061887859a41e6f3ee06bfc1e706bf07bf402d509010b54108041efe7730a2c0019040c1067fc862090418ed0b5210807f2184241063e02ea18a01752861b0402ea1d011c2e9d4a010ef070d003af3fd0b5320805ab4ff41fae0a298f883b6d46012c1c2512707cb4727d7271a73ec07fc002dd448106ba8fa81ef010282807988fc72a3e5ac1) (cond (Nat.blt j 37) 0x10a2c8ebc1b773ad3a60019f110889af058d2e019383a70a3c028eb07c95ce150a8116322d227071e428f685da94a04998037c37d0a4f41b3807c881f210c293c0076541051b440a20a806dc8006df8183806193ea50864116e002938078f81fc49c1b6f1220028e60a39c28ae0a6a428e842a0690e595086410c1bc02fc26d00293c56006787b642a041b6406d9431720a3b81b7a0671325300a3a81b362700a2d428af653b92b04000cb947058f32d0842415a887b942a043b6d0a0106f881c3700db641041c3a0a2a0189b805a04c828ac581e740a3ac28e8078f8c0a2901ff8963a42b0428b7ca4210907e90842410a2d2e57292c1ed6fa4b07b73e92c1421ca0b06e53282c187b952a0428a565dc42a04707ed80ba9dc5b06ea7712c10a2f61ea54e8187a952a041c34476521940b0654f102c1ba9c42b041fae0a1ecbcc28b1921c40b04287b65dc92a04007b881b37ba8654904000a98560418eb2bc00a975504021d51c12ef0dc74380522290a281c941bbc0a284286800ba8520428a10ed8708041c7707af028a70a1f4c0dc642804283206bfc1b201c25fa56706e8c1bf806ff0286a100067a8d96196e52c137d017dc4999fc1c240a1a8dd81c23 (cond (Nat.blt j 38) 0x13f8001fe846f1eb43c01bf03cc03ff2634e24f900c6427043069fc6349a01ca90a4dd6b53c019782a84ab0a4ac1f651fb23e5384ed23b52b84da92a0400634af0a0801fe33ae06fc8fcc297eca85429041f624a83b94ec0b864180404b8069e83b52ac029d50c10054210048e4282c017c0025508c1475629421a041c7f07fe019f2464063e11cc79d2cc282923601f40297c0a1ac29c4ec5a01ba5061881ba600a85450402a190411d9f97ac1c27071f01ca00a3b86b46a1c981f2800b8634045c828e50a5b46b8ff01c7806da42825071df2ea152410a3f01ef706eac1ca50a6e579c1d42e18860183a952a07f2a55241072f81ca6072942941ca40a4001a691ab0a49cf901b68a85b94b045a818711b200ba86604584407cc01f2f1b33e55e906efedf721a812a00a2f01d4c8201164001bed075c41cfd071c01bbc3f80a38cf881cb807cb13cd78d94ea4ac10a1c007743a847517b077d41e64164076f81df61211c1beb0a68043a5081ba9075bc186f34f89ec400a5911d84d0d0ab13507eb03fc18eb06dec4d82d09d8eaa1cea4ac13ad3ae3ab0a3bc06bf166064ecea828f30a3b859c1ce1075b01cf80a48401d909810a5851ccfc818700a3ae50f042c1 0x5a8429370a3f0283d07df01c3b00dc864041f69f721a812362fb06fd0293707ae4bd4fc94f818ee3a172175dc84a041bbb070854f8032109c1badc86a054f58942e990e015696f764ca92a041fa407e941cb53a463a821a04dc9000282852c6a00619c02dd4c8107ba419746bc001ee00a14f107390283e0a084fb10c4bc429bc06ecc1bf906797e6150a41066f81fe00a2a403721501badc85a041c2d0679429ba6731230a08c037294010c28ec066fc1a403218941067d97e9fd13c53c14fc19a412007dec29ef0a7b891cb80800183f066c0192307b88ee14f93c03fc1f7a0a7b829ed1019f000eda54044801f6413a0da865804054dc82a0419ed5f5067ad4ea08681062ba8c92b06a1b24ac106b9007bc3f077d4bc7293f14bd3be4be0754108041e3c4220a6b12f828240a6b59ea153246c107ec4bf41c2006f89998fc41ff6773066a000a0fc28f70a3e029f906ee429fa0dc9848041cad00dc97404edc371d96010b300a8751041e3907df81c03a03a9336d068e027b57767224b64b7721078d829a64b8078dc29300f30a3e01bbd00f181aa23e54e806fd2a37256813e50da87480429a43a006dfc2cc1f6907da020d2e41cac0a098ed19ec1bf83a6)))))) (cond (Nat.blt j 58) (cond (Nat.blt j 48) (cond (Nat.blt j 43) (cond (Nat.blt j 41) (cond (Nat.blt j 40) 0x15a406ab5be018bf0a6a01cab07d89f89b0a2a428e50a38c28be75a863a0429c6e8398a8c1a6e5e95ea007c41d2b0610086525050c8cf80218c8c10a2a12d029a20a59ce80fac3a41b829a407c981ca175b643a04aac182610c424162b3e406d356a81ce707efc1c670a7980194c5c10a0969d6e46c175a621a050b41c2476564dc82a041f402e9948166e65a821a0400a1b87bc9e53d41b3c34700ba87604ab01ba56bf0a2c033cfb0abcaa01db82adb76c94b04f801ce72a1016c9565ba84a06db72128162000edc1fb2129d7652c12003b69d01401c2c3c05b70a2a03b6996016b6a6dc84a041b7b076b4d0ca941c7336c2b7012a41c7106cc873030a295ad01b7abadc87a041c7163c2b55bd36a2b82b72b900eddd6a10e8106fc45001d250a5d01ef707499c3f84c283e2694fa063d81fbd066941fbea85c92b041b2b10296b071b01b2d5205b900c864504ed54c53f8ecda801bee42ea3252c15e500cae19724ac156d2f3070a0b90bd5db72128106fa81c30843c92b04192d0a4aa99724ac107398418523fb648641066ec963a921a052951a15a4006fa0ebcbc8ec80ba8d94b06ea364ac165a842a0403210941842c90b058adc90a56201d84bc9ae8282d 0x107c002a7722a066b8186106ad82cc1f7ca3b542a0419af06b901978074078e01e2275a864a04af07cc0775071c4ff0ff42066ac183e07de41ca2066b4197601ce190a81538642a0429ad26a072a01c640718429ab0019661305bc2a42a327f0a4dc1ffe075812ae17250a81067f0207de81d69076b82aa7065c8022d0a8a41ce9065c40075b829e0575075bfe61d4e4106e881c682a8460078ac014c80015e1061c9af16a0e0a1ec29f30aaa11802a6b0765208042939064f01968079b02f02a3366e2366a0074a41c65074ac1c670a8f880704428b90c20a09c1ffd2ab57f6e10a6d43e800a09cfec66f90a3a81a41a0abcaf0ac01d22071b5c0ddbc006ef81a7806676dc42a041cb5071ae96dd0e8107ccc1c6900db7430406bb6760f40790a6bcadcfc418c1fec0a0cc02b2072c18e12dadb710e8107ffc1b640a08218f10ac106db59e829c6072bc1fe97c28306a26a100ffc4917ec5e85ec5f17f02b01f95d81b381ab569434077fe1d7652c107988283d078b438028aa06ad10d003721d810a3a819eb0b01667c1ca8566075816d15ec207ff01ffb07fc4193427f5732aa0a1f01cf75a41be06cf428aa00bd41a2b7c19e239ec16d47f43072a9bc17dc28a0) (cond (Nat.blt j 42) 0x1009d81a91069915fc021d49c14b4badc65a055f955a20828725281752e90670a5f000a8e02978079841a39141be000a86430428710ab90292d87a942a0528c183c061a419b0075c459217710a8107bbc1de4003d81bbe0b40a6ec2ae04419ae6ed075bc283848187f001eb907380994ef81d7f078e485d50281079f2190842412e00e10e216d066ac1fb327a078ec1d6c27d074ac286a0a1ac1ca1401ce3a7b642a069ee14a811780aae3b5be52c10a4d82a241a1016fc1ba15b2079a01ced07ab028b90a8c429a300dc874041e7607dfd90a1941e3507aa82866071f1549606ed0e0a5dc197a2ba00c8641055bc53b000a7534041f262b5066901d6508ed41e3037e0bb001cf260afc29d486012e7066a019a60048d0e01c73072e6e97252c1141cef0e806ec150a0a82982e9486010a6b02ab1061c297250a81a5dc42a04197d074f803ad075b81e282b10b6065f029af074f41e7b075b18ea10a8163a852a049ac2aa91730a4a004b606ae8aa98dc23aa078949e4dcc1e6412b0b0072a81f683a4065f41e274300b1079881c6b061c8407f071b89e89f4fb400739c29e60e006ea01f42822061c4227f078f0a981e0183a06ba1f94007142e369071a5cea10a81 0x100ba73205cee90a817fd73a862a0690b246c106acc2a3d53ba82a04300842130418fe473063c8033273b842a04032a11c1063d828bc0a9b46d02aa7001ced00dcba0051d69cee4ac10a38063eb0a0829f719681002a02a350d864280429f207ad0507bd427018af07ff41f3607da82aa1002a280c283714cf965219041ffc07fec00aaa42ab4068a42b280a6dc2b360029b20aac02a7d0a98c00aac836a1ce010a8b2a372da8106cd81cbaa3b652a040073b0032190c10759c28fe0aaf96d88982a3d0a9de1f72da8107cfc1cb6652c91b060ed94a8100890894898293a2d49419f12b3241dbb073ecfe41dba079d0ad01eb82fd068e83f85e83fc28437194a016a51a92ac073e0ae41e77b82c91b041cfd73b652a0428a407594021480c1b65d94b0428a3a82c90b042a732e30a8f91c5977212810a1ac18ba3b32a906c072cc39c0074bc2a2e0628865200dcb738041cf00aad92fc187807f9800a6bcbc419b2421b90b04bc6107242c11aa414b01d2b0a8a8fb02ab7653c92b041cad073cc70aaf41a3c00864210419af0a7a42abdedcf64b042ab20a6894f710a810aad0197e4350aaf01abb0a4b829b106b8828777b40a1e02aeaa8c964a054ea10681)) (cond (Nat.blt j 45) (cond (Nat.blt j 44) 0x43880075d95b01d770a1d41d780e10acd61f714a81066ac2af6069ac1fab069b000a7e02a200accc20a99819aa069a81e2b069aded81faa0abd400fa3641d8cc287000cb6430617190a8100ca641041a674fe0085212042aa8069941d370a496a3250a810aa801d3d001d6d075b81d6f0dc521804032149c177f0829210b20aa9028b106985edc29c1e2207ab14a81e7606bc02cc00add47529b8da65a0429597250a81074bc1a3e074c01dffc65f94b042a79edafc6b041d350abbaa3710a81002b350ea074c0007bdc70a6d42a350acd03a428f9074bc00a3dffb729a410a3b0c0dc8748045066b81860082968074d428630e8078c81e770a7fc2b70068ec30028f90aa9c1e3100287b0a1842abe078c01972b8d965a047d41ae20e7001ab30acd299084241066ce1ee59281661068f42962662067d82b2b0a7e42b33015b01a7306dc01a382fa862b91b0418840a3b430a8aa1ce58ac1267068e8293f0a0e8007ba82b6c078a000aac429f106bd81ab254296d06990189107fb01d631428600a0c98063dc28ef0ac882b240a69c293d06d0ac9c28eb065d150aa46c106080e66f32b008420306a0b182c1013b41f7b5276eb06cb81d38542c91b05ced50a81 0x10a5f94eae1f656c10dcb828041e33064e42b29821b90b041eec441fb90aacc3982b6207ed83b61f6996810768470620b08418c3b81ab50a83208041f7ea8b653a042b6a0a1d44076f82828076fc28bd077804a5fde9f250a81a7dc52a041ab24a406acc188067b0a2e030a2ddfd049800a8f82a660c282467a06b06406ac9f9c1f790a3ca9f190a810ad95fc82870000319494107006f841aad00f9545041e6d06ab7b5fe56c173dc42a05fda9b710a81643b5cc6017bf0638428ea47a0acf9fa828697eb00b841de90a3981fe80a8ec9d828e77fa06a9c1e68120edaf94b061f710e810f70d87218059c420acd8a0aef01ae70afbcc0028e587a542a042ae50ace028ae06ae048eeb710a810a2ca1ee94a8187ba21a048d1486a42c1a21c90b042af90a8ad97728a81002b41841d660ea8218042b270af949cc2a148601a8ed65a0400a6a42b21520075d8036e18c10acd01d611280aad01f750a8fde35487242c10af800194c9410da65280461240a38cdb8293307591a075941f630aabc4075f42b41d7e0a1f01d7f075a81d6c42a3714a81069c82b24069cfb6be5ac1018e82877a8c642a042875075a01d66002a6a47a075fc36380a1d61f190a810a1cc2b36) (cond (Nat.blt j 46) 0x10afec2b25063807cb52109041b2500b532504282c07f8402dd4d81060c82bff0af901fe10a3cc2bfd0aaa028f40a9e81afa0b0b429be07f9ea325968173a852a04017d0abc093f4e94210907b24842410619802990c01075f87dc8e94b0440a9cdc841fb5758642a0429b61f6074901fba07499d6a10a81073fc00a8c02bf307ddc2bf50111760b0940a5c842a04032a10410b0882afd0003fb7141765076ac29b023f0a2b81f2a070c81bea07a841d6f0b0d81f2bfedc959041ce400cb913041a74076cc1ea0075b829f652ffed9329041db05301ae00432100490a5f42bf00a7a81dba068e41a6d07af5c886842832060a7e6108641064c82c22068f81db70a3a02be30acfc03d951414f8a7c865a06df219681065fc1db898fca7a0449c2bbe067b03a588bd948424106b901ab9166068f059c1a350a8e829a307dcc2bf653a942a04017807ba42b380a1b01eea13c0a3842bbc5230a388a88286f0ad9bfb71d6412eb742c91b0401d509812790f82ee078b82c42a6c0aac01ab31237f72ad0a80ad942aa507db81b660a5c1086a42c100a43250437290a010c48c2bbe0abad4dc2a38076b8297c0aed44982bb80ba84280418b101f801a32063901902921 (cond (Nat.blt j 47) 0x1b7c853a042c3306db02836a7c852a041ffa062bc78400af902ba70829bb0a6f05e42c61002c2b0b0b1ce194a810b0b018828380b0c018bc0a0f01c0007588286c078f82a28001af10650b2c95460d942109041b43fb6520107594f07f9c2ba1ba8c95b049a9b0ae883b02b710b1d854780711e078407acc2bbdc86e94b046a598c6c42c3d06488286842ebb21e81015c81fed0a0b0bcc072306ad87e94b041fe3b7c843a06eb210e8106d0b08c3fae8e011be1e7bad875a06eb6196810a08c69d5ae197a52c1061cc2c24533ba7e86b04187b001f48ac03aea1010c197e06000ca84304046806173e141ff80018a66b865a942a0419e0b8c943a0428200ad902b7f0aea82c270afdc1e300adb44fc7880ed94219050a167b51030a5f0283307ea21d6a4ac10adc82c280629c2ae40b1c82bf70a0b42b710a5f41d7f0029ed0c007eb82b68074d830ada98078ac6a02b21182bb062c2be17207ee02b7a001c42bec182baf073a0db15dcaf7b7248641853c92b041fb5077f8297322d077fc394b981e220b73208042e81d63dc6e94b045b589c00b08002e1d4411ff0ec074c01d33074c41d35b7da86a054d41fef00026194c10b1ac3b2596010afe02b240afe828e1 0x41d6e0f32250f40b1e41de4102c760aeb0da001c54f000a95450428b20b2a11e02ae50ad902cf00b1dc3c43ca1f290a81077842ba90b1ce1ce90ac10018fe875942b0428790ad802c700b1cd2ec1aea0ae9800a1c4036a1c810a7f024e9063ed2e428770a1001ae5151a02c83a190a012370a6cc2b7b00ed867041fbb72a4a410a7cc28770b1acce406f80a09c2ce50a7b43982b7875ca42a0400aeac2b7f063d13882a02ba3076d02ce3b5ca43a0438c39000b0942b650a0b8f33206aecff02bfe07e88293c0aea42b7db5c843a04286e069edef018f1070b4dbc293eedc9329051d980a40e1074ed92109041d7c0a600d93250470e126f077cc5079e21d690ec10a8e81da8076a8282632c2b10b76508041da4658320a041da462c0769400aacc2bb107fe81f200b2b029e4063c01f7f0b2a82bbb0b2ec18e485a642a042baf0779c00aec49ec9d82bb30abe0307b9020aac41ff807bf818a907df42936060c42bb20aeb42bb407fe404b2076b09d029e8077b01ff8075e82bac07df0183000021d940107ff92c0c909c818eb077a8192400b0abfc3f829d94a010b29c2caa537652a0429300b2cc1e310a0cc286e0b1f82c2f00853250440a1e81ea1381d69)))) (cond (Nat.blt j 53) (cond (Nat.blt j 50) (cond (Nat.blt j 49) 0x1b3c872a041a650b3faa6cc82811780aabc2d210a2f42a7901ff8b2890a3c42d36103ece0610a9e02868068f419260c2cb10ca8658041bf80630188c28a20a2f4d0019645260a3802cb75220828780a2842a750a9cc01028b8edca869042a730b0b42d27e986409041bf3002b690a3c48f82d380b2d82d262620a18428ff002b620b2a02d370b48c00a3cc28b10b4941bf0002b7808287952b0610aefc2c6e0b3842ca60a3c80083c0193c06076e0a2e02bbe0adfc2caf0b3802cb24fa069dc8e82c620b2a82c250003a61141503c42a6b0a0ecc063e435f80a1dc28b2b7ca86a040077d4482a1ba52c10b2f82bb90a3a1d7210a81dcea87a0429bb00037260014f400dca85040372a1c10eb07e0a89c0321d04100cba83042a7e7e607cac1dec28f06be844838c9dc7e94b041dee0a3c029b43432990a01078ac00b3a01b002194d810c70b10a1e01def078c828a70b2bc192bed94329042d220be1640c1df2002bb20b1dc28bb0b3d828740b48458c20bd06bd82c7f22b075d028e80003a591410779c50028624f40649828a20b1e53902baf0a2e02cf30a1c41af30b3c02c7c2280098c1a9c9c1bb70b3d2192a42c10028b40acb02caa0b3ec2ae713d342cf2 0x15d0f41c63407ac3bd20a7fc2d2456f73a952a042cfe0a4982c79182cb61c28ee0170abf818660b5ac28630a7983bc28640b97438042bad0085430042c2a50196006db41bb20608c0215080176206ddc1b850a0dc2d3f244441aa10e91e60ea0b5b82c2d2829fa4382cd0b3fd5a81c370b3e829220b1d69f254a810b2c42e9c82010a3a000630b0a8743520a0b3f159c19c28bd0650aae801003b7294107600dca95041cc30b09c4077b50c851c2cf95640b0bc28fb2429370b3f0aa00286fc2d690b1fbb72552410e10b097b7250a4142f009532506e3254e81b7c953a042d230b3ce0ea50a8153d0b5bc2c280b5861f254a810b3b02e1c82010b19828bb0b28c00b5d01c2e1270b5c8025900c10aff000ada42d720b3f82d21060c828e87f00b4a400b4942e1d46010b48c2ba60a2ec2dc01d484410b4929d484241521760b042cfd0b5b41c270065213042cec0ae8c2b6a0a9e82a7c876910b04292d0adc4021cc9410a6fc2cfb073ac2d20ed976090419ec2050b2902ba10af901c2c0a2d420b0e01d3c067d1f9c2d200028740aadc2c3f242c61b3da72a07b69d8241032b65d6810a9f42bff0aacc2d270b4ec2cfe85ca94a0400b3f41bba0b4cc2cfe) (cond (Nat.blt j 51) 0x43fb5ce0111b95681abacf594a810a9d029a60fba738041ce11400b4aaeb2196811eb071903ee94e010b6a6ebfa6281d75e94b07fa50824103aa50ca4130007aedc9419041afa872941b041cb00b49c1b2f862941b0402dd4901b7d862a042d7b00dc8670594a506c1edc654906cf194a8100292eb3c942a07aa50864142006bcc0195054106bc401948441ea962190402a591010b4d5fd42ce401d4429750b6a42b42da712b102d7e0ae0a6801bf00098643042d700710b5cc2d750087526041aa10b5d81d42aef0abc428000b5e85135008652604021d88c1082d720afd06801baa0b5b81cf70b5d81b29001b03801ba5060ec000c9644040325d1017781c01d4c9410b5b028750680a1d81ba13418370b4d16bd5fc2c6a87ca95a04292ba952109055f1c0b1801881942d3506eac2920070c2596902c1edca4090400b5a450afac60b0f400b3b828f7062dea725d281a9c964a041ff576f0a1b88142d2c0b4ec2d3c102d640b599485d02c10af9c025d00c10b0e00741b76060b16915d02c3f0a4842dae5734c2c3719188fc190b699a0b5e028f40b4902d7b0b1fc007a841ffe0b2b80258c8c1442c35551800254c9c100283d06a9cf0b0cd00b5d0032a54c1 (cond (Nat.blt j 52) 0x1ed85219042e31135e987219040361d401078ac3fb5d601b3d762a06cf1d8a812850b8c7b71d9241d76e94b043f71d601074f018805e10c29a0edc862905506c840070b5c864a0419bf06de01be5142e3b7c653a762a05d0aba470b2c829a0184b48074d81df4001bf1064c01c347f30b1d9529d8a8156b0b2b81be20ab9c037294816c2caf0feda58059437620a07fa588641862910b042979077b6d369ca81074b800af84192998752190401d94981b3c752a06cf5d4a8107493b6588641202c3c5e6091f559c2df40b7c48d430a5b805ae14296de96521907a59086410b7b9d76592810b7c0023075c864a042dee001c2606da55e98732904e8d2bd707c801eed62cf214a8164f00a8652041848ac1f200b3d02dea0b752080614a442c1076e81cffb3da62a045073f018373fa6281783f729601a53c92b040743564223a7d865a0429b107bcc1cea07ce4000ba75506ebfb5e8153a752a05602619506416f35ae6bc0a6b500aa8c2e2653d0a7841ce10b3d429ab442da500ba86404296f5029b4430fe9410904007f841f210a6982da0007530204029d4c010b3e42cfbedc864906cf218a81e98621907b618864100d87650403618c8100d8732043fb58e01 0x42e310ec8758042ea65f900600ca870042db00fdc878057d82ea30ba8053b6062dcaf96b0418f4b7ca65a0400c19b05f30acc02ea00b3e2df6a5681068c1e006802ce01a10bb90e06c0019ed864a21b07b728864100297e0658c2ea60758c2b601ab0f80a1ac48c1f790b2c4025509c10095213049d4025085c1b73c92b041b210f2065169602cbe06fc59a05f01e741230a306d1d3fc30e24438c18760b0802de71aa0b8e2192a4ac10788800a7b860a30b9c42e730b3c02e740b9d818979c01d5054154a861a045d42db4872a91b042db1018acb0a7abb721864107f07e074073df23659281cad964a042e6a00fea9505ab3c842a06cf290a810b9a81c6f42a861a041e82a300fea848046801d02d740b7bbaa1c8641002c81e02cc2bf017aea86219041c2a4ecf2a4a81fea921907b6a48641dcfea8a071f6a5a81680072f6cf190a8106ee81ca2085cc6002e780af9fa61d8a41e98764907a61cc641341d690b9842de00a2066006905b450a6cc037219410a30beedc641904fb82f94a1906810b7f419439c2cb800284321946010e0078c81bf92fb72a46410b7d59f01ab2001ba00b9b5a0a2e42e371340b5c838c0321d4810799802194881076f04cc2d72))) (cond (Nat.blt j 55) (cond (Nat.blt j 54) 0x10fb8728042f3c0ca8728041942e0842010bcec2f650abe08aa0aa506810abf85cc2ef417d242eb717b1680b5845e82aedb8fdc6a041e28069002ef70b4d02ce60bbe42f380a9c42af5002d39068c9b8c7df6d9486410b69c296553e07bb83f41cad0064217041fee0b4981cd02e73040bbbc2db00bbc030b4c4b0bcd5e0bd2820f40ff0650bbe019000aca4283b0a7b8283c060fc00f60f80f91000b9d82ee90bab83ec2e82b27652a91b041ac00fb4b475d864a043e42c630ac9363aa5a8175ca64a045c590aa46c1077902d000b2e41a000bbd05c47a96521906a59086410b2f870bafc2ee00b7cc90bb882ee30f30aaa617659281073d43b42d230a0bc1cf60b99ca076b1030d380569072c019ef073cce962a21b045b002a588c1a9654190418c3faa62010bcac2eb90baead5328ac1fea621904adc2eba0baec1c7c62d06807af82cfc1bd060ae1d328ac10a09c2d31d87ea6b042f2d361ca81962a10b061cb286c1edca10904028f0ba886c02ef8b3d872a04021d0941eda7219042ef60bc802d2823307e0ad801a3f72a910a072dd4c64107a802d6f0babd4921769d2810fdc858041ffadcafe9b041ff80b0032a550641ea95219042e6a0bbbb23aa5a81 0x107bc41eb2073dc2e41e2b0b7cd4dd08281002aeb0ba94d801f350b6cc1f6606ffc1fb20a2ac2f65141d25007430206d771d281743c92b0400748c2e3f070ec2db7165163001cba3710bd9422357630ab982abd0b9f80073c5d4e50ac10beac2f3b00a9752046e8037251410b78e1da506c11b92360620a8729410a04193b61d9241edc4109069cb106c1260082f700bde42f6f0b9e86b40b3ca82a040372a00182a761a042e7beda764904022227827706392cf6a0a815280a2b3b729da41b3ca72a05c076a81ca8381d70082f310b5b8b902f33232077d83100068ec4d04d44dc1e3a1381b8962a41b041bfb72906410e0fea42190430bd945f1783597a92c10a8b82eea2e50b5d0e01be0190297b0adc82f750bc8c2aea87d965a07727a92c10bc902dd4c2010b8942c7d1acd75ea4b041dbc4b91751761ba92c173d862a041b4196a00e128129078b83d41cbc1c30bc0b5ec2ee10bd942f82f3c0abc01b7e072e019e97fd6f1072cc1cb70b1e46a650a842c10a5cd706b0c1968002b200eb23256b0738acf618a810910bbf02b260790aba89ec1e9ccd2cc2c760720aa981e3100ae42ebe1a216f0fb8738042ee10b59c6802af3471201e2f0700002e1c901) (cond (Nat.blt j 56) 0x107aff617a52c1002a2e0bf8c2ea40b3ec2e2a0ba9c2ff10fdca88042ef11b629eb19c82bb183a542a042fa606bc42f30128b7dca5a041ef20bbdc593b6a4424107dd81d6907b8d386953246c1a52c91b052897decf694a81dcfe96a0479f697a52c10189c1aad6f106cbc2f7e13d120002a240be889fc2e240b6fc29f20a7bccd4a802f7e078f0a8c025c84c107de86a45c9f073dc1abd101d6c0c3ad59c2c7007fb85c4e08de510bba82c6f0ac902eed074f42ebc074f82fb712c0758124c007ca01c3607da590bed02ebb0bed800bfa8ddc1f2707df81f68063ad78c2fb30a3a02f7c0bed5607ef80734181ef00e80bfa4dd81f7c07c9420bab82faa0bde02fb20bdec2fb4071d42eb9006a371fa5ac10a3901fe60a39418e885dc74a04dd17078f02dee7324c1ee307da01eaa2a1082cbe0baec2fb01ee015bc2eb50a3cc2ce80abcc2ebf000321c84107f97b71c8641402eb20beb42ce500a8723044842faa0baec38aa15086410be84a0b1905975fb25a81ec942190460b186cf724a8106ac42ebefec9219041d2e0feca88041d2feca910904036607cec1ef607bd41eb6073ec1d7e078bed769d281142df6002fb787da96a07b61c864136207cdc49028b3 (cond (Nat.blt j 57) 0x10bd88383aba6d94b04fb0b982bf40e0e82d640bca07f8296653b07c9019f5070002db408383e0bd802b760b5a0382b071b5f801ae70a490285e9ce0f300fa8b90ecd40a9882bb7142f2f0bdb0382b0bcc54e42067cc4482f3206fd49893c800bfb08902ba00065203042bba4f0076cc7c41fbd002fe70b4e87e42b74238401eff4ef26323f0028ff0bec028fd5a0002e3006ca5ee82e7f1720a8f7b6548641ca9521905f0b6b0032a19c1119b81db5084210805cdc2fe40bdb819360bcd8f841fe8067a019a907eec1eb3ba8c65b0419a501df430e0c82f340b4f02f6c0bf882a260fa075d8ec96a0403bd2b71c2baa0eea3656c10c1fb6002fa51c1c7a0b4e01aa8002eff0bcf02e2d5715290bef41aef0bee819e30bbc87b3b71886410768003a6194106f8c1fad4e00c8c02f200019615e00b2fc2be5002ba322e56d2320bee41eee064ad13d0016c828ee0bdfc2ba20b9a01c741360c29b40a6cced8192a0bee02d82b7f853910b0479c1fa90c007eb59e4f81a840b52c91b041ef307bac7b880a3976a3a5ac10a60fda87804192cdafe96a042f4021484c107b9402e14981b8d852a0460beb19c59e40a7d965a0418ff076819de14b246c1319bacf614a81 0x4b84187e0aab04e85c1d1a413c06a840082fa832a0b09c2fe0072d4187f134061f4186a00cb10c8fec2fa90c1826061a6dd724ac1132002f2a37901ed41e610bca65d084241074f418250a2b029a3069c4ee4edc0072a41da80619c1abb0076320041ee40bcc42bfd0bfd82bfc063bcddc2bb70bdc42fae25ec81e3eb5c973a042f330bcc82ef10097325041ca30bc9c1ca4721940b0428640bfec2cf32a1bafdc8a042f70dc9fe4b0761f90ac1fe42109040076ec38260afad6bc382c43a2a60ee0bc87b7108641b53c42b0442a6075e4383da5c972a0697258a81141c7a240073881e3f862940b042d4c420107ad80071d8a803881d73537210a042e94c201002fa00be84aac1f70068fc1f660b3210806cf25ca81b3c962a04680d82cf720a810b59c3a82fa40bb902e7807c0b7801b282210b2a08888902e7007c9c7b88941db5441e31079d81d740689c8060bca842efa0aef01dac060b818f80afa4bb89dc2fc2cbf0e18acf254a8127827c0fc5b6529410a0438698b106c122f0c2fbc0af882f3726a0bdd02f3aed865490400e0b82d660e0f02f3d0e0fbb699524100025508013e87f52830e0ac2d630b9c82b6f0afe8383906a0bce81c6f0bfc02eba))))) (cond (Nat.blt j 68) (cond (Nat.blt j 63) (cond (Nat.blt j 60) (cond (Nat.blt j 59) 0x10bcf49077061882948420107e81fb01e01e4998186000a5424041f627e727cb75d94b041c66b85d94b042f7e0a0989f43dc40b5a0387216b0b5a58dc2de70ad0b798483b59086410a9a01bb00b30b0da9d7592c15ff0a5f02fad0b90a9984f818750b506794283d001b7a0bab02faa0f20beb04a01b41e3206e076f800e1c42ee00bdf838660e1a038690e1ac2c30075942fa9001c7407b98025d91c1071d01a76600250c841061950f8186900d954505407bd41ceb074b02ebd282ff10b8ac2f31061a840cceccf11890ad1e02aba07d06dd41c270be9c60bf9020bcf10940060d418784458800bed42beb0b0d02fed0be8c197a06dcc1ec5841d6f061dc00838b20bed02bea0b6f02c33065e41e829780f5075b9fec2881a059c033733843e4274740aad81e41b710a80708c2fa36770b0ac02190c010befc2060c42f3742001d6a18a814702c1e2613c0a0c01ef8842910b04032f3a53a40b8c15cceec032a1c8106dad7c82db56261b9b86d94b05ad050a0e04331437420202aaf6a80beb8180182b1c4e01ef4088a06c01dff07dbc4fc2be400032a518106acc7bcb884ec5f46944c41aa213813d0038a60bea4cac2c28072d81df006280196e07b8c1def 0x10b1061f02c82cc187b2061428a90788c1d2e876a42b0528addb652c1edca42905b0b1e41f72062f02eea1a606ee0007ed89f81e641800e0c838bf0bc9818ab00a9852043002c230b2b838ab0e2a40420062fc38a80bca81f690abd4298598000edca3042062e0ff82fa30e2986c038a817807dac5e4022a4784c20e2952cc6bc2af22ff07cb038ef001baf4784b066917deca9219041942df80683754640abcc2ff206607ce00077e02824060e0287b7ed0b3d4507ab028c186e07eb5fe42942989cc186d07dc1fd4aa81bbe078e82fae0a0d91d46f0ab510c2cb8b5ca64a046dc9a82fa40e388c981b661b50b7d800e09c38b4062802ca5b5da94a04387f0baf04888e41f41e2c07d8000e2842fae0bea838760e1dc2fa90e1e4387a0bed82c600e2882ebb0bda019ea0bde429e70a7ac2a2e0bdb02e390bcf8386a1e83ab0b9d42ea5920107d902822002929401df207ff81832079a828757e700b6545042cee0a5d42ead09fe41ea50be98387e0be9c00c18ac06ed82c63b5c962a04ef1fc0c00187246b3c33bc0b99cfc81ba30b7b58f82d7208387b0bea02c3a0e1c038730018637ee06189fa82c390a0ac6c4a886ac2cad2fc1ac07dc06b498000bff42e37) (cond (Nat.blt j 61) 0x10bf9d0c018e44780b9e908d0ec2df00e0c01b40095320804187107bf402550d010bff43802fb1b5c974a06d72612810bff030648838f3073dc5010c42e390740e4946e4383406e073d81f680a4073dc1af90600ba0bf8429650a8f018be34186d0bd0bfbc2a350097323040258c9c1081d61063fc30bfb02fab074fc39380bf880063a82d80074fc1e3e063f42b7b0bfaad7650e810b7075e01df30b8f01f7a0bf9c03b651410e2cc3836007631207b50842416391a91bf0bef18c6502c100dc42305429ed8b0e4982ce313a0e4a82de98f10ac10b80bff88001f6e07590d0e1a838f70e49c4e02faa68a078d818f5063e8b0b8d41f730bf801d71077b038ba0e2b438300e4a2df6a5a813b807c8c6902d02ce90b80b6a65c42b0420e3842f6307be42f66010e02c7f0bed994a502c10b8bcc5d48281da6e42b042e0c420183a621a040062e81de146b06bd40063ac2e2b0e2c20ea58a813ae074a82c680beb43922063a400a0076f81e2a063a42fb41430b1d8025949410639c1d280beac00bcdc6fc28650e380283a0bab217258a8107dec2f7e001d61076f0387d0e0818946ac2cb1ea421090438e40e3ce59690ac1063a038aa0b1c02f360e2c41ee9001eba (cond (Nat.blt j 62) 0x41ca8071d438690e10e4c418b00e4d052c80b3ec39391ca0e1802ebe0bad661f992c10aba02aa5003b458c193152a064d50a4ef3b7254a4152e2828b8063b09062a418ad53e0e4e7990842410e194392d0e4c02cf70e4d4710318383c0bae82eb1987e94b042ae40aa84007ed8393d0a2e028b902a5f992c10e4e428b10ab8400bfdc39730e0a82eeb0a9f42ae0001e780e20e59400e0e8c9cce42ca3001d3407e981def074d42a2e0be8018e4644b818f90b90629018f8ba5c92b04187f0a40e0bc28b4142836b76c92b042cf70e3064e81c360a2d04a960bebd4e9d0a810a58ee9f652c10aa8800a484be8be510bba40372a1810c39272f20e18839292e82fa340371d4810a0d8bd8be800ab8c1c305313cdacdb030a8c5c802cea00a753204187f0b3a0ddca0e0d4d8428342f800507da01d7d074e039680b7942ce8a75c92b0460fdca7804cdc2831fe97549042a2d0a9c873350bf0a0c828ed001c82ceb07acc1a317b53201320e09028ec0a0c4cd050a0bcbcc2a712ef00eda7505d6990a8100da75204033136f33236e33300aad49c38285250b2fcdb4282abafe97a0402e10d493a61d4a4133d0b9f0cf909d0981eb70038f60bff438f80b9ecadc04fd 0x153b2c182b063d49084b42b00077a82c260b5982c7b0b1fc029d8d010aad51c82ff70779819ab0b8dc38e20e6e945cc82810abbc2d220b8d48d838690b8510807b658ca41168077902bc2ae50839a80bb8039a61e70e2dc1cf11640b61660038ac0e2b438ae0e2bc38b0078b038b13b7d86e42b045845905880edca749053bc1e75077882bfe0b1cc2c770aab819a40e2ec2cfc2660bd060fc392b0b5b1b80b9838a90beac38ab3b40e2b4007fe03866077b838630aab439650e2e8543b090fd5d44d95e00077801efb0b4f052643ed0bb00dca65042ec032994810e49d4e82d680038f00e6b838300b0076f41bef07be02d390e4c438e3b7c653a048a838a53e913e0a80bae4387c0e4ac392cbafdc6a0759790ac113813a001dc2c640e5b028290b8981c81ff007798f07ae0197706fac1ff50e090d141eae0e5ec39270b4b438a20b4bc38a43ab3b75a16e80e0ed2f439650e59c4082fb73e11663bf3e9001eb3a5c862a04397600297513c077d438370050d2e438370bfe038e60e4e4392bea9652905ac838fd0b4f800b8e8393f0b70e5847fc2d3dea97649043968002d260680bb891c01c684b5987e96b0438b60075312043831e9653190439320028bb))) (cond (Nat.blt j 65) (cond (Nat.blt j 64) 0x419e2069f82b3e0640acfd6074bc1e794090e1a82af243a75a421a056600201e65069f01881d2d56a56b1c20abc0d0abb42b210acf510bc43842107a855100101b650bb00dba73041d75079fc394fd74e92b050d52002b393c1e730799838647ad75a431a0407b3142b370adac1e71202f82aea3f444f02d75d8e81078f81d339863109041e610dec002ea11010accc2b67079b440ba0ab98fc0d2c0102ae50feda68069db652c10abd02b30110acfd053ab00506ce02d7a075a40369d8010fba658042b26428fe943290400acac03ee9d01079910942d7bfe9210905ce908681da4e92b040b5dc84a05eb1edc1a2f53b06db038307af03724842410e0c01cf307ce88067f8047b0739839f40e3d82d2c068b82efe0b4d4392e0e3902b220b2b82f7cec94329042ab40fec968076bb262811e1b5da84a0438be067f2d7610e810c2dd442010b4b41a3b0aad01a7a001a39073af613b0ac106ecffb084241036a1d92410b3e038e3073bbb6a50a410709c1cb70b0b42f08cc1d24077fc2abd0e0ec1e24078881e2300015084c15c21cc8201065d95d02ae60acc41bb80e0be1e550e810087434042b310af802c350a3e039620098745042fe30e1a4397a065981d7e 0x438e4210ea48681437610a048dba92090407039a107adc2dd84201070bc1dab282be1242ef60a44a81c443a962a041df507fad0a81f3c42c0a9b038a00e2e50ea186810c00aee0f077d02a2707fa43a3607ce83a640aaf02a6a0a1a838b722d861920b054ea1868100392e0b683fa58ca410b68800b814a242a220e4dc3938002bb6bac864a07a590ca410b5f8043a761a04029d0c010e1cc1bfeb5c874a0400aeac2e90c6010779829f907eec3a2807cb03a360aab81f220a0f07fc09876419041f77067e828f2008764504f84025d90c1876984b05fd02da20064210042831073941a69009642006dd7252c10afec1bf30fb7658042da60b7981f230e1a02a72b6dca4a042930073f5dec2e94c60106b946069a50a838fd1438350e4d130e1f01eab0adc42af80a74318041eb4065fc386857ba6c843a047c82e98c601079e800b3e41a81a14fc343a1ab0abd4a017ad5e690f24ac100d9525040365094100d9625061db64ac1081890d04002c6f0e4a42ebc3ff0e1c4ef5a07a811842b66783941eaa0e0f8db6d743a0430abc47a01e6d079c41e6e001cf60b3c01969b5d743a06d7690e810b4ec3001db3069adfbc2af9001ba7edc8429055a830ac98db01e67) (cond (Nat.blt j 66) 0x418aa0e6fc3925ed86329041f2806ee800758429610b80aab43a7a0608166756233c39b50e5d868dd4f64ac107ee03b51b0a071dc20e3a439a8500103aa007dc82c360eab829ed0e3b43a67082f3d0aad039260e3bc00afcc2aadba7c92b042b241028b2275001f320a78500b7b49d038e613507fa02ab7a54d92b0438e90eaa83a634750a2bd4e9c8681da7e92b042aae0da76580400e2f835d90e010e68c01d90c810e2cc1f60d76e92b042f320e38828a80e3ec1fad26c0e3e41fae00397a5f30e5efb610ca4100d854504036194010fed6580430e5f038b00bcb7593a4ac10e6a02ed2f80071901851882dbe021da486c14c20e5c839675eb17817b067bc1fff301f2243e00397e082f280aef839777c1c61702bed0afcc1901e290a8f01ffe0e9ac2a790e9e42af107d94287f2620039a34b92c30a1f02bf00e9a81f3c0b0802e90c2010620e9dc38b60e3bc38b8382aef13a0a1f438ea260556007e01e6b07bf42db8202a39067add0e486c10e2b69f210e810e3b038a3864921b041f7d537641a048ec1f7d317640a0438e7864920b0438e30038a9072e90d41c37001dfd00a8430050c420798819e20e29c1cb8433070d400e5942bf407fd838a6 (cond (Nat.blt j 67) 0x10afa04b403b699c1072b7d643a041f6007fc81ce607799bd83ab5001cb40b1071069c82e2e0e49d3981de506fec0069801e210c2aae0039e70b9e43aaf0eac800e4843a220e79c38f80bde02e9d4601103c13ed9e430b9fc2e7d07cf01f3b081fed073841de16f10eac00078a41ba106f99bc006ee0b9881cbf077e40065959cc1f680e8b03938076081de807cd43aaa0b9c5ad839af07ce01f39014c5902c1074941f6006df617250e8106ff000b4c03aae0eab439ea0e4c920e3ac2cfe0a5a050e3e41d2c0e6fc1f640bdc049439340e7b01bc1c839ee070ed864290432a9074881c21f250e810b3b400e6a839e4074801e220788400729450e6d439aa0e6d82a3e0ff0a232f3650c2aa00a4f09062d4393007cd01be60a7631804c0bdac39e90e79c06a0364062cc38fb1250a1b01f650aea039e60e7a13f3613a4ac10f80039be0c20e6d839b20e6843aa00a18c38f40e3e43aa30e3d83aab0e3e03ab90e3e82b310aadc28bf0fd0e4b0a881801e01c01dc007d0a7b82a7b32a2a167d0e4b42ab60aa8c28690a2f42aef0e3e038f70ea88d8438f53600e3cc00a4d81b700aa9038f10b94318042a10c6010fb53180418230e6b42a350f600964370403ee9501 0x43b280e4d43a600bef028260ece406ad0b3c43b270b0881cb30b0904b02ea00b9fc19a6003a82a3b07ec0014c408107fb05bc5fc26ab06ea03b25072c400e8acddc3b260aff03b2436585a421a04dac5885800077e42a770e8a439720ec902aad2660ec8828370aadc287b85a962a043af962f0e4ec39720e0dc1e2c0e5d42925ed9642905b9050e5d4dcce8000b1c0382e0b9b83a286316a9063c82fac6700aaf41eb60b1842ebc0ea0e4b01e6607db054ab1b0e9864290439350e20e7e839f60e4d83ae40e4dc39380e4e43ae70a0b3a61d0a41e96210904393b0e4f006838aa067c42cad072fd12039f20e79802e14c8163127d0daf99b06072cd9b4197a0e5902bff0e0ec2383a320e7dc392b0ecac2fa807fe02e67064883a2453a0eaa84dc1f4032713a063c058818e77c3a23136539001e2d077e430b7a02075883b81cbf0af901873400069ac2ab90639439f43c2fa5003a39064881df8b53c92b0439c3967077c81d360039f8077ac2241bac077c41bad0e601add9943bc23216a00b4bc2ea407dd4186e0eae8393d070b02abe0060e4a43a2a0e7bc392007eb54903b230be8039302c1ff00ba8c18fa0ea643804b07fc42ea71bd00dca72041ff64f2)))) (cond (Nat.blt j 73) (cond (Nat.blt j 70) (cond (Nat.blt j 69) 0x43b700a2940372a0810e5f0ac81bc3b670e5e03aa007ad828f30a7d41fbc384cc02590d410acc0efc2eb30a7b039a73f53ee079e4af060e783b6a482413f575a921a0616a4868100743120439ba1e40a1cc28721e3001d7c07efc1fb70edeb2990ca41b5da64a07b698ca4174a631a061698c6810a2bc6f81d28517430a0400be076b03a7a0e6843a7b0edce1d2486c12439b300dc92507b7084241103b41e60641920b0429eb537410a0400e6b42de80bfc01d7deda6429041e7d3230e98698f086c10110acd82fed0a4f439aa0038e76be06e078c01e2f079b43b3806e90397206a886881c2146482c1079881ba40e6a41cb8073860f248681b5dc83a042e42cff0ba882c30342c32063dc1b720bab4007a9d30a4f41a7e0053214043a2a0e7fc39fe0e8ac28fd078f88cc2fe06f76a566a12e131137245d0c064a83f40290c501072ec1b7d00ba74404029d04c1072e801d0c4010a6ac40f307ee41ff60dad5d610c6810ecb81b7a178072bc1b7b017d83a342819b21a71a6001d76182e720e8cc00a1802bc3b2d0e8cba61d4e410b3d02cf60b09419a80b09c19320818ec1390ba881cb606de400e4d83a610a09c3b3a005a418ff072c43083a2f0eca82e6e 0x419b57607ab0e7fc3a240ed881da528007be81c72063b03b2a1ab07698197b0e7f839e60759860758ea3190e81002b7906cad9075803b7e0699039fc0e8843b7b3fa0e7902bc1da2077c01ae9066fc1da40ee8002a1518185a543a07b7190a41275b8c643a043b761420a08899520a8bc1d3d061074d039600020e4fc38ef07ca82a2e0a2f00a8c653a041d3c074e81d3d001eb1701ffe1c01f10e88100edd439f80ebfc3b72076983bbfe96542905952486c1654920b05ecc2f770bbb019e7073901b8c241ffa0eaac2aae1430eeb438e80eeec38e983a641a04aec00ecdc3b3807ff03b3907fefb5950a410ecf000b6cc1de80a97318042a220098737043b2b831920b043931074b84001ea52350085312041de30a7f81d2c0eca2a3250e810e4b8007a842f82acda01de1005c5c941c380b5841ea0001ea906ab039b80ed941e760020edf42d3f065e1d881974072d86f83b640e6dc1e7501c883b630e798efc2b3106ab83b640ed96e1724ac100ba654048ec70eca03b29738521a06ebfb5681bafe96a041fe91b4b7d543a07553a4ac1003b7687a543a043ba30e2c60e9486812a3001c29079b81c2a163002e601620e7e03b380abb1d658e43a770edc82eb6) (cond (Nat.blt j 71) 0x44753921b043a660e984025d08c16af00ee03b030bb841f25edc9439048e43b280ed8000e8f03af52680efc03bee331859421a05aac3b260ec94292f23b001f3f07ac9ec1f841ef20f08c3b250ed8839ab2320e4b41e760ecf402e195810b38cfc83bb323208ecc39c3ae22350adac8cc1db207cfc3b232340bcc48d83af20261d4c6419865319041eb80ebbc2ce553b0efa82b680efa03a220adf400baec38a90eca83bb307ba41f290e2a8207ce9eadef03bfe0ec8039280bdfc3b383ee073941eb70eeb82ce453a07afc2b670e884007b9c1f290b6a03934083be87b7071c460a0d43b2107a8c3b3c6a40039720efd43a2e0beb428340bdf43afe6a26a3539421a060e5086816a32f4001eeb0acd81bee07aa01e7f0b8f82ea1c60107c8c3be3639421a043bf00be8e0ea486812f0002ca20b5d82f3a07da02ca43600e6f02e548601077902fc197e0b4881b8387f0ec8038340eea438a00e7f03cc2d6f06d060402b311c307afc276307ad43bbd066e039f7066d07f85841d3c0b6a42cb8068ec2cba067941cbb0b50bdd4197f003ba30e8983ba0076d01df541f902efd060002af0065d01d64083bbb0e5a1d842f2107ccc3a200b30a3942f240a8dc0075982 (cond (Nat.blt j 72) 0x16f507d802f220edc1bc8032a48810e8fc02a508410f188dd41e240ab983b6d0029730a9421804907db81ea60bff488c3a600f0c43a760b96218042927b76ca4b04195ad4aae58a902c1517620a0400ee843ae10e9d41c5ab1ab40325d1810788c70e4f02f7c0ecd9baf7250ca410ebb4296b649421a041e7d07d981ee80ba9c7ec3b710a86518041efa00a8712042efe0b0a01e7c0dca718041c2a0e2d83bec074c01ce10690ebd02dae3ee0a4c40067a1efc2d6c54a07da076f00e9d43b2e0076512043a770f0a03c2636985a973a0436e365ce50868127e0aa809f41c22003c390f0e83b3c079d83964082f690babc3b3b268077f41dea42a0e8f02ba3001f3e079e02e7e079ac28700ece828730a59000c3a6a083b64072e8297c0edc9afc3b3a002ef00bbc42ff107cf000e6b1f07af1af43b380edc03be6072e01ef707bd83a3906da498c0072db1d0c42410e8f060e6b2614c42410b6f8207b89ae83c320ecd43ba40bed000839a86dfb01eb80a1a9ae42fb30ecd000eff03a630ac0a1a43b2b0bec83b333256b80eaefb6a5524173d58c9cca01ae30a9d400ef903aff531760b065d4c42410e9aa1da482c10efa81f6deba92090400a9c52342e2c202bb5 0x43bae07d9829b8008e590ea42c10e1d8f800074b05bd0ec2f642bd7e32bc7aa07ea01cf6068909e839b45b81b95b02b00039f4244079842a7d483aac0eaf09901d2b0bd8c1f690b7f5ea5ad81bbc0688d5f83c650e6ccacc20abc061caed6fc5001eb1a963109041eba0a6c81a320bfa028be2b20a2f41a67073d058cae800efe02ff30bf9c3be00f0d81d2807d9c2f6007d983aa97a606ee43b3e068801f756b30e6c1557b0f1895bd42b00edd210f28ac12b7081eae2a01610a2f0ae028bb073c800abac5a650e886c12b6281cefd84ea2b0400a21038220eeec1f3a0f0c429ac07d881ba80ee883aa40096413041e30078e01eb20ece3b6a506410afa13a9ab039a9568001a290efc03a74078d82bb800a962507aa590a410eaa55c43c3806b9050eabc29692370e0dc2ff207bd83b2e0a2dc39a60a2e01de800a9213041839fea21090428e5d86ea2b041e21001e3a07ce43c250f0a006be07a981e362836fe0a5fc1ab23967a40eaa8382a2300ec8829350f092dd7292c10efa0dfcdec00f1d03b776f90bed82ff60eebc032a508107ac01f630fb728824107dd01ea30bcb43b74073d4297e07cb0000a920306486882c1651920b041f6d2a201c803aa5484))) (cond (Nat.blt j 75) (cond (Nat.blt j 74) 0x61f2992810120ebfc3b20431760b04029d80c176b320a07b7298241660b3ca62a043cea0a3e800afbc1ea927e0ebcc3c630e2f109818246c00aaf08d41c2b07c8c2ab70ebe0010c4041143bab0c18220f1842ae30740ebf01ef80f2ac3ae11f90acd099c29e2964a20b057981f0007107ef080f0fc3af10f3942df04840094315043c3b0acc429bf65a6c38b7003a257b31b70ebac07bb0ee998983ae511b87a50c4241b8fe96a043c37582b2d0a6ec00b6c1fa82db10e2c83c633fc06cd540acb029ba006cc28270e8803ba2007904c42aac00edc9304393a7fe7038770f2f1fdc20f1c49fc3af712107b9838af5f4003c7307e93a61d5241079b8387d0e1f03ae50e7f01e6f0e182d72a12817bc07ff91341d6307e841bf4282e7406c802e76edca64906d7298e81631a90b041f76142fff0a3d428f4074acbc41fbc074a85e9fe402a108c1431a90b0729364ac17f2002d777ab0bde218ea4ac1009942bb6643a92b0438a20b74318045001d360a6882bb30eaec90eae41a600eaad90aa42c1e96420906df2992810e1f40205a02c9dd94fc38270b5dc0150c0810a3ac28ec7eb144068ec3aa65ec0eaaee1b64ac1077ec5f428b70e1e8029909413e300382e 0x43a700efcaa1fa5ac10c3d2b0ec9c3cf12a2ea92109043b37070b82cb20b3c43003d2b6b1061984191a029f10ecd8293b0b2c49dcea85a042cef003c330bec080eeb43d296af0619190ea46c10c22bd0e3ed5a91957e82afb0efc03b330b3b538460abf42938003bf40efc03cbe0efbc3b320f3853802a260c2afc01a8c2ca20e9a03bea007ec29350e3e373a5968154ca62a042ce8003cf10f1f01ee20efac3ce30efa83b2d4bb0b3982c640abdced418b707fd04883ba90f3a43ce6ea97629040081ab30ebf99603bed0efa43b290f2dc3b2a0ecac3b2c0f2e82af60b5a1ae52060ec3cef0ecd02ce40b1882af50ed88e00607fd850f0a002dd91010700eca81843b2e0c3cfe083be70eca110e8dc3a760e9803be2002c232b20ec9c38f043a003ceb1c06790e0c83a3d0eefc000a9826041834edca829043ce70eef030f0842a2b0e0bc38390ebc83cbc72dea94209042f640a4e42936021d90ca41082bfb07ad4aa89dc3cf30e09c3aef003bbd0acd03afe0ebfc2aea0b2e02d3c0b0d829ba001aa60ebc4c2c3be00eef03afc0f2a83afd0eeec3aff2b9a643109042ae80ef9c2d3a6a910182d0f3841fb50acc82b76ea96209042c330f2d43b220ebac3b21) (cond (Nat.blt j 76) 0x400ee903cfe241efd19bac18a07f10600a80a92108042cea063e42c2b0edd0032a140100da850041eec0b9a02abc0b4f426ff67066f0af8c182b6aa6ed0f0983aa4014fc2e660ea8d9a03c256a9003d2f0a08f66150a410760e99820adfc3d3d2f40b3c83b390f48cad038710aae42cf40b3d5ac9bb8007bf83c270aae02cf30b3d1e8dc8d8ec3d2263663d0ece02e640efd98fc3b6e6650b4e5be998998598c00acc41ec29bc0f1983c210edb428a6061e03cb70ea203d2167b0ecdd8f401207e70ee0bb9428b70b7cd2bc3b2b07cd02802f7b0e7d03cf90edec3b3d0f3d5d0aeacc0acc0b076d12f43c200ca4218040290c841edca3290420f1882d438700e1e93c83b330efd43cfd76e001aeb0f2caddb28ec10ecd4a90286a0e40ed9d8d03cfb06e9c3b310d3c03b7c2b6637964a21b059d000efc83b37963a21b059c838c283cd64ea2b043b360ece000e3b4186d603b300b9809fc1c028650ed89ff81d59d83b770ecd53ac3b370e6cc3b341702a63a55f807c66006bf4d8002440f0dc3bfa0f3c83bf90ecf13a820eed43d31061b0b3000f3fc2b700b3d02c720bc0a7d82364142cfe0f3d03b2a00282112f0eed83cf60f3ccf001eee2e30b3854b03921 (cond (Nat.blt j 77) 0x107654380402e5d94100c9765040372e4810b6f419710fedb38042e2d0f0c038ac0f4ac3d2c0f4b4396f00dcb32043c300b8b83d2d0f4bc3d310ea903fae1e0153b0efa8f8018c2caa0ad9418c8420153b074993982b250a190250842010aac01f780afac29ba53c07d942aaf07ded7cb754290428640efd03d380f4d130f2fc3bff182b6f0a7e83ca4072f83c690f29439fa060a83be30e3a050b3801930649210a050e4842812f70e2c82a1902010afd83c720bfd43c700f5a43d6b002cbd503bb8064b03bbd0030f18c3c3f4b70f4fc2c660f4b42af00f59c3bb70f4c02d2b0f5a42eee0b4b02aeb0f1b9cbf6ea486410a8a439f477a0eef42d707312dccc03290b49d5c8b077102aee0b74308041efd07ca01928b5d874a043d7a002d260abb41f750b49dbfe96dd8a8100b7624043d290aad45077eca9209042aeda8b762a042cf70f1943d750f58039f95bb6fafec9109056d800b2c42cf10eeb03d3c0f4f83c630b59c38ab0f19419200b3d5c8c2d750ed9400f1d018ff0b2b81ef43fc3fd0eec02ae40f491c8c2ae6071b439e90b3d1c903bb27250b59438a00b0d8182d01fd3b7294a411039a6eda54290400f3f81b730f2a03cfb4eb1ac0f1c018fb 0x40000000f04000007c1000002f0400000fc1000005f0400001bc1000007f04000023c1000009f0400002bc10098763040261d9410edb96804150c860100edcb50661f25ac1)))))))

theorem ok : empty (outer blk 78 700 79 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 78 700 79 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v837 : CC8.value h 837 = h 3 4 5 := CC8.value_turn h 3 4 5
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1692 : CC8.value h 1692 = h 6 9 12 := CC8.value_turn h 6 9 12
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · revert x0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1656]
      cases h 6 7 8 <;> decide
    · revert x1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1929]
      cases h 7 8 9 <;> decide
    · revert x2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1383]
      cases h 5 6 7 <;> decide
    · revert x3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2202]
      cases h 8 9 10 <;> decide
    · revert x4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2748, v3294]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert x5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert x6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
    · revert x7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> cases h 11 13 14 <;> decide
    · revert x7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 1 2 3 <;> cases h 11 13 14 <;> decide
    · revert x8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1692]
      cases h 6 9 12 <;> cases h 3 4 5 <;> decide
    · revert x8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v837]
      cases h 6 9 12 <;> cases h 3 4 5 <;> decide
  · intro a b c d e ab bc cd de hx
    exact hc (Or.inl ⟨a, b, c, d, e, ab, bc, cd, de, hx.1, hx.2.1, hx.2.2⟩)
  · intro a b c d e f ab bc cd de ef hx
    exact hc (Or.inr (Or.inl ⟨a, b, c, d, e, f, ab, bc, cd, de, ef, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩))
  · intro a b x y u v ax xy yb au uv vb hx
    exact hc (Or.inr (Or.inr (Or.inl
      ⟨a, b, x, y, u, v, ax, xy, yb, au, uv, vb, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩)))
  · intro a b x u v w ax xb au uv vw wb hx
    exact hc (Or.inr (Or.inr (Or.inr
      ⟨a, b, x, u, v, w, ax, xb, au, uv, vw, wb, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩)))
