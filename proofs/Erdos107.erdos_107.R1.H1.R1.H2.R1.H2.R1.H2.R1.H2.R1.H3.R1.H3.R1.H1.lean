import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1

-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1.H1: part 1 of the decision list in reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1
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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,true)],[(2475,true)],[(1400,true)],[(291,false),(632,false)],[(291,false)],[(888,true)],[(2219,true)],[(3021,true)]]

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
  (cond (Nat.blt j 26) (cond (Nat.blt j 13) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x7fb21c241036e79d6c10a307424049b0e2070071343fb72a010edc738043b7216010edca980403721c41fdc870906a571cec1fed870907aff72a8106a0feb96806e7b6168103b721c241b9dc85a06db721681064074ca95309041d01d41d81dc00a52f2994c2410edca6804a2cc07234e002969539cec100ca65504032a554100ea6550403aa5541582e595201096532804c0a20a3070064065b9dca6a0460fedb9807b7f29a810670ed6548059771ce8103b6e9c241dbeca6a0596e9ce810db65480403ae72a1a810edcb98043f72e6013d9729ce810dc65480773aa1a81dcfea6a050019661ce810670b65328041a180db9548042e54ca0130372a1601b6ca85a043b72da010fdcb6807b729c24195ca73a0437255201dcfea9a07727aa2c1fea87090400600613aa1f1c2c10edca5806db729681dbeca9a043fb6da01edfca9a07fb71c2410ed9548065771ce8102e571cec14c3654ca01515fca8709065b7296815767b29681583fb65a01edbfcab04009654280426150a010b95428061529cec100ba854065aea16810ba542804372e5a01a54c73b04032e5541b9ca85a06d531cec1dca870907b2a1c2410db542806e7729681dbeca5a043b6e5a01 (cond (Nat.blt j 2) 0x6a179cec1a85f73b0402a14cc1cba530904180b0edb738043204883dc53d045213e0f575578036e1c410e1003ff2e5942413c3c8012d85ca73a06e729da8106300dcb9207b73ea2c10ef01d140372e9810f2283aea194c2410f3dbea86a043cc00dca73804372a1a0100ca703061969cec10e4b96c75b065ae9d68196b875a07b2e9c241fcba7090439bb6e1c2410fecb98065b6e968128f2767b2a28112d124edfcb8a061771ce810ed854804000b9867044c82d4372e1a010e9b85c73b043a436e152010eb85480490e8138071b9c875a04b00edcb4076fb2a2810a1feca7090437215201dbfec8a072179cec1036e7aa2c1b9dca8a04b0bfb9ca75a06e769d6810e2fdca7090500bf30b0eb9648041cd9261ce81ebfdc8a042d90c601c85d73b06db215281032e54c2410eb954806e7b6a28117fb69c241ed9fa8b065769ce810e2003fb72e010bd0b20b6b6dc95a042c800ec854c73b061535cec100a86550436ea16010eba8580402ea19010ba654804700ca98504032a15010c39c1a83a81f828aa579cec10038c1a7a994c241073003a03a42d8032a1cc10a92c2e41b4907c95ba73a042cc20bf065701ac000db962043f6e5a010b4dbfecaa0767b21681 0x47dc6b01e01ec00087506042861e90c281ba4c73b04a078085ec7d42e42e81c42887cc6a01d01dc00b712d12e2cc00ca9650471fa1e807f1bc16217a17216f0edb918045e802e9500191b530a046fc3b6d5201b5dc73a0400ae17f17e1a007c1eb0a30038c51720af1250dba868044945e29971cec1a65e73b045e05d45e47c429c5e81dc00631e80ac0ad85a530a041cc7945ec196e971cec10e80a5002d879c5a82dc5fc2e068002ea15810ba532804a06d748594c2815d8a54c2811331b40fe17d0ec00dba940430be1ac06eca5e73b045e000c1f82f44b4032a1c4107f1b20691350680f11371aa1ab1ac1ad1ae032975cec117406806906a0e70eb0e90e81ab0ea010a61c2812ce216430a042f002e591010b96428042e508601764210904000543030580065305044dcc0b9632804a629870a050e61c281543870b042e58860100964310469c0190c981754210904019084810110ba493515581dc01a606a06bb96d75b0514935468e14e9c2c113706b00cba7106e9f1c2c14c1b01ec1b84744bd8661c28106c0ed96180400edba9804498036e9cc116c0aa06b00eda84041ac0119661c281653870b043fc000a8703042a82ea15201a85c73b06a175cec1)) (cond (Nat.blt j 4) 0x429c02d95101145e42eca903f060838c6803130008f592741c01ea1e923dca9e75b043846f08e001210a62a00f32aa0f887a530a04d17317d270b9dc75a058654c281dc7210904d4d5a96c72b06a5b5d2c150184180c00a85350720c84241d8321090499c03210d41ca5d83b06db7212811e11ea005f08b878c6b82d000f0321870b041c82ea586010ba83280489ea5b5d6c1a96c75b0402a14c412250a57836e586010eb9618042f42e59060100b9612045a8372d860116bb6c954a06db29d6812cc869c2c1237279d6c10dc9618065b20ca8196ca32a077239cec1dcae73b044ec3a0f0e71a5170146d801aab9edc8a0461611f9162238003eca0edb61806db71d681b6da75a0431671a5163ca8d73b045847d038801f62231330feda98042ff6a39cec1b6da85a04012712e1791f2a86e73b072a39cec10ef008b43c43c88ac7802ac8a4294b4a5ae152812e5ae952810fe308b83c87b767b2e2812200ab001dc19402ea5881441e8b1e20a32280ec426530a04198894372e46010d9621804885696dcb5a041f08a826108601225aea128196db54a0610a9c2c1db5e73b047007e4025951011a30750e00964218042ea19201642870b0401f90bd0be0750a6 (cond (Nat.blt j 5) 0x11611029400632ee0f7279062605ac3e06d85f890f91a12819c6c4b068001b001084141004320105a17a0af1700a20a30a40a700a8431044a83ec92027c3cc9d5e503d06c85e850f517d1818c6b4706400aa0bb85a402e594c12eb676db9d6c13818510dba548043876eb9cec10ef64ba32a04026d0a00a32a21e62310a42a31760bb2a700726c0a00a22a107d0a30b02a20c5c8a987ec2cc032a0cc12602350aa005c8b8c5887c47476979cec1241fadb6952811e70b64328040149ec698b844f44f0694d13f16d2bf269274098641804261506011c41a00b5864a73b05100d263315069c2c117f1641670ec1681690dcb548045f09b6e76a1a810b526d2620ebfedca7906d729ce81005082c03802fc723d185e858858c5985e09a45b49a8023b2e22702710c4c03d50594c28106f1b9606ec013406606706d06f06806906a07007207c00c13306506706a0ee144f87a95061c2c123f0965418042e5506011751fa068004f4ab46b419c60b32350964328045c42d03905b19061c2c123a0db64180592e9ce81005bc8dc5c4036ea10117417d12a17c0a0002c82f4aa88b4488c203a46989136001fc0188414100642030401908581542b84b89f83f02a42d908601 0x478ccc45b822b91f61691f12e02e32e2007d87dc2a46c0afc02e9c0c11f91f80096414047ec7e84948a488c7f0ca3fb6dc2411fc85db73a047f401fe32f2b20e71ff2e72312202e823316a16b0c6e46eccacd388849c87b40372a101224226225228227006d89888fcae152e9ce81142f01e480be07b2436d5060126e32e32cca8f73b076ff296810029cb887f0cacbe4cb8becbe8bfc9a401a81c7d8c9caa8cc42fc7dcafc8a47e0b808ac58858c51b023d23923a0c2d4bdc7ec9fae761d68116a27c27523527827727927a002d41c82dc1d02e9506013273250ee32c006b46bc2acbfc8f08807d822e10bf2290e722322827622600b88b98880b90af4b8c00f812706f2a51e213613712d181b86a86ac6b8ac4780ac86d4034025840410096103042ea582010c1a419848c1aca846f88d08d44c84cc4a4206a1a61a71aa2ad1bc2ae1b1004b8c84bbcb8c9a4a84a88a8cba4a90a9401a30b80ab0ad0b0134089f82c82d122b30af0b50e22b454690ae08b439542732680bd005101a0bcc3f09f819c5c03f46ec68c3f86906981b0aa86e4aac2f4abd9328ca810dc64180402af1b91ba2f51711700612a81731a12f327d59775a1b60eb601a0008ab85bc7133060))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x402e151010fdb54805a1c036e144185dc32a0400e50edb648043a05bcdc0dd3297dcec1321c70b07b7f2a28186dc32a043b61920100cc498c988c94026f3a03232703382713391bd2732721f34cea89f482af33e2ac142f4a88a843b6592012a996da32a07b6bdcec100a88580a843ae486012ee449fb72bdcec100cf403b7294113b33a0b313995ca32a043725920127827a114869c2c100a5425042c0cfc8b02e89b08a400985218042e54860185ca32a049b89d82d80372d88133a0098c9a899036e486012b0b9c832a06e728ca8112decaf73b0498898c990006a006410104019040c100654060426190201387b44890661c2810f40f60f917d288ccd903f08d09988d49a042fe36e0db941804a98d94d9c21ed33f0a32350a62391868c01eb3650af65f60d8da0021ea7401ea1ec33c23d0a033a1a40a31b6b6ca54a06e72952812fc1a83221210dc9418065328ca81003082a4cd04f4afc2a06c44f87f079079479cbac7e8bb03f8bc018c19001fc1fd3381b42eb1b61e43362e007a0a007d1f912e07b0ab00194cdc1accd41b01e4ccc2b01f06bc1b44b41b84f01bc000a75060402994081408ac8086fc9a89accd0290ae828c5ac5b0b80cf0b9401bf1e1 (cond (Nat.blt j 8) 0x1060429871a04194190000321030428550a21f729d50c42412e42e52e60ba03b7294e410e0eda853904f00e753504b845c371b9d6c13f83f6285eb72bb5ec150ff83fb6d2013d458307a1ef219870a04af82c800674c5589e6e7fb628106ad85e73b056b4d852a04032e06b16906c0c03293ec3e6000372d8011651e506b28000ea732054579cc8424100eda7705473b5cc86410fecb48043fb2da011bedcafe7b07b729c641853a71b0614a9c6c100543110422ff70c85d0bf7c00fb964804992e7f7228154bfc2d084201b4c852a0400dcb94804fd8ab4e9caf8df003b6e5011403b1cc81fe732190403fb1d41009f423752b22b03a61373a53a400ea0accad04880194c90126bcba721904032e1c4113300a872307fb721e412aa2e34419484201204ec1b04adc3be098642804e853c71b0694b1c6c1426531a0652e94a810942108040649872a046d46d819084201b85e73b0550a9c6c100edb86040329c4c12aafedc71904aa00d73210907dcc8424122f1761f6edcf73b046d0261886014071aa1ab2a8b85d73b0418c372e120100edb840418212e8ca812a0062badc73a04a37f3801221b44c3c839d92e94a811ab96dc75a0402e19001dbaf73b0593b137a 0x112b732c10b06e9f706c1fedc1090403b44684ef0edb868051f0f851f43db2a1c8641ca85319043e4194c4201ca85219051edc321906a1770ec1b85dc3b0481502602a5a8fc75a06a1b1d6c14764a63e70eda868052a043e7003e43843e192e14a813b90be1323e22a1edafc7b042982a42ac2a800b000eb7320438d600feb750509cef803fb694147e27b183cc3c82e5d072a85ec3b07fb0c4241003b71d601274c75421904ebc3b83b4000c753504cd8b94f9402e9d4010dcb758042d0032e614112937a42c4b337c4613a64620c65328042e8194c82010073201060ca9c2c1872a70b041b4ecc3b72d2014613ee23f00dca71041a02e4d07c0b000e73250403fa9d4100fed7507b6bf9ec100ed7220403fb69c100d7321051fed320906a17b4ec10fea86806e7faa281281f430b60b700e3780b51b30b637cd75421904dbc03b721813611432b83792381363e70b6377fdca71904034e3c03f69d411c000da85706a1b5d6c1da54219043b2a1a0112e2ac00dd7aff6a2813bd00da81bcac4acae7b2a28122d2600b94208049fed730907f5cc864100eda7507b2bf5ec136db9fec8a076a14c641da8521904ce81ec1a41a002ea364369feda7190402a1c4c1)) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x14bb0630ba5290953108043f6e520100db764050d36ffb1e810e60e700fdc03b72c010e900c8732040329cc81dc7321907b1cc8641fc7321904031d4c4100c731304031cc8c1c73210904032e9dc100dc8750403729d4100ec8750403f21d4100fca75072dcc8641cb7540904fd028050a600dc53505d5370ec14c2941cc6885fc6464793a2e5b716c12a64e5422002c83b72a20132400edca4042c41f01f45f85ec5f40190c901009432404707ffdc321904e067152fcff03aea1a011d2b252e9ce810feb9480403fa3042c6001f4fdc9df2a194a414b907516c3f83f972ebb71e81b8edc7a043faea2010eb8648047ba5dc3b07f70c4241e9fdc8a07aff71e81665badd681003ae94a0196eba5a055e9fda8a052fda521906e1b696c103b67f22c11a611084f8c687a7f2a28144f90fc0f13f4a713507d85da73a044e5b06c74d2c07f2a0c8641098720804260c820100a720505660a3be865a72b052804ccefcdda5b69d681736ebf1ec12019252e14a811357694b706c1e9fdb8a065bb696810fe96480402396c3b6e52017652e9ca8100dba7104006300c765506e771da814740faedfc76a051d4316f13f4713ae65da73a0535803ed2bf96ba74a04190c8201 0x100a91bd9eba8a0767fae281ebafc7b0401f816a22c17f16b3c3faea601202b42c42d86fec321906a13b0ec1ba5ec3b0767faa2814e24800a24a5b6dd68140042f4e74bf24f03b6e94e41fedba79041e41cc28d61b71f51f64b53a70987108048b47f56908bc8b81c43e938c0372e1014e92061ff220cbafe7b043fb2a601d9fcb8a07b29486411978401b83ec4e6088f8810026d10f8051800a21eaedc7109047dce3e94e3149ac3f6592013bdd9fec8a07fb2e9e4100f8365b9d6c1b52c71b043fb6520194db52a0403e400ba86204fcd2bc195f06fec75409046887807851a12bd2803fa5ae14a8147c4af1e856f60a1bd0e51ebfe75409047e5f2ef5150db6428052b64c73b04047acba653904ef002ea18013eb2fc00ba760052995c130096426047c825884201127e75421904394039d95410c1898dbec76a054f94fc043a4a146f5604a25620c6f86c373f9da81562563010e9137146a53c53b65b873a06d9728ec133b6e1c6410dcb628046b190a1c6c162b831a0425908201831a70b05094c4281001a4842e47546353400b8542051d46b94d4b9e52d4ca8106a2e9edba719046860ca9c6c11ae94b832a076e39cec100b350dcaec7b076ebb1ec143a528) (cond (Nat.blt j 12) 0x1fcba719051c99cd5a3fb6dc64156936d00b8d0e0c9c36e8ca0132900cba35072eb9cec1cbaf73b072cc8424146b66cedbf73b05582176cca81561002803cc3e519c48d50a9c2c12b4563098420804ac4af49b10b8afce9800ba964804f8045f25f306153012426a4e542c0ba8628052893e13e91c58861c2c13a252c5293a34305155c062462527e0065302047940194c8811e61402ea1d8178d27d1251260600614a806247d3bf06354ea94ed585b0db8648041ac3f6e1b1cec15614a007d5300216e9ce815283b9538452d0d00edb87055836e7b22c13ffb6c875a0403aa1cc1ea85319043e403b61dc10ef23c4e9a96c73b0490110e3dbaed7b042f03b01fc8e48f9398fc07393f88dca912c8fe51e48a0dc50e10fcdbcaa8dc836d8c2010db621804a98372d920152acb6e73b06db28ca815294ff52d2ee0036e592011fb53153226c4e1ea85219049888d03f72d20123800036ea0811fc00edba504000da985041d96c979c9813c53c8994032e9cc100cba75049832dd486410e706c36c2635c3f6ea20100dcba10436ea120137e00dca86053e53fca1f3268521091813e13c1d002d42dc54ef409e018f2e948641edbfc7b045dc18cfc0984cfe53694a81 0x15d8ca8f75b042ea10a016ef6ee0db8ae76a128161c018e41b18eae531cec1ec8f75b043650ca01d9ec84a0767b1d281842c71b07fb1c4241017ac76312090dc84280578f2139cec1ecaf75b0579002e42f82f726b60be4ddcae75b0450dca848058842a71b0436e10a0102a131cec1ca8e75b043f6a12010f4626dafe75a06a531cec162316e769528102db294e813a067c0b9432804b94ca53a0437250a010002194dc1a853219055950fd4c85896b02981a12e56e59bc5ec7bd9c0ba48c88cc8d145a66b700b976005698372dda0117144298f53f5a65ee5a85a727b0725ab2f51232803a1cc812ae2e2076235a8fe75a04ac0318aa51bd9d59cb727ea2c1016b95c17d2a1b9d6c1dbfea8a0404f22ae2a766dcb6e75b0405384ec5a86665ef5aa0cab49c0bb89c4dbc36e50a0100290372952015a12eb5a3feca71905684013413513713813c16012d1622e706567e1fa6615e967d5e7d9ec75a059e0007d4e44b93fb5635e757757613513613a0c580b947e07ad5bd9ecc882895c8dd804771bb078079160492e0313313413513900eca75044f8b8c7d87a4bd55b59e4c802815c0dd004bb5734760dba528055a8bb504422e127c1c02e2842b71b07b2e9c641)))) (cond (Nat.blt j 19) (cond (Nat.blt j 16) (cond (Nat.blt j 14) 0x10e610dbc0372d081b4ca53a041d01e81f4d8c7d8395689d883bc0fedc9890538909e5b29d681018e19ddb9d6f0288b815f87c80321c4c10087105041d01b89ec9e423fa3ea3bd56436706210000eda9405d88180d96d36a0e8100ce47b03b650a015bc00ed985049bd9d363b1d68173c4aeb6d854a040664699c52b08cca9d3b0ebc1a4014c804106a4a106b852a70b041ac1b01b8cc931fa1fb1fd1fe73c852a048943ab6fb1d68122600cb857044a32d4c86417230bf84db53a06e7b1d6816baebfc75a04700edba3076eb9d6c173b00eba570652e94e81738d9ea54a041bc01395740dba538041e4a96ebf1d6810ed84280589fb7eea28173200031d0d41b84c73b0421324af073074004a50da8e75b0400e857f12257e4eaa96e75b04036e61416306fe0796803aa15410a412007100feca50428ba94c86415350690770fec9480725b9d6c13ba00dc98505bc77239d6c10fb336b4c853a04cd02d0c82011a31faa1c4241011987b49840190c8814a5368532a70b04ca61c281532710b050e002950d4100a7105061c69c2c10db632804036e58012e50ba9428056197b9ca53a04188f8436e4ca016bc0625f9063a94e73b07aa3dd6c10626be003d01c97c8d (cond (Nat.blt j 15) 0x5efc07702e67eb0eda738043b6a160100da8710462af2b12b42b52b72edda8fc7b04dc17913d1ff83ad50a01771ebfda5a05dbe95370ec12e200dc1dadcb5ff16bdd9dfe86b761508641542871b05beddfed871907f721c64132fa9ed85a05da03c83faa5a017687b0fea871906e7aa168101fb8032a14c100ca85505fab2950864136237bf75421904cd03d97c8ad4836073b2b127d5a20eda548044a99dc5fc036a14410f551bbbb63dd6c13230e73cec03b44b04c0b5dcf9cf7723dd6c1fdc7109043b7212010f903b73dd6c108bf9ba05e15e9ec8b4684380032e20627b127f00d9544049d43c99b8494c0e60e03a92007b122a371d68156532900b954404498327127227b32b6ee94da73a05dec1b42f04019a65371ce81181b02e8e8f2a1c424103fb71ce41420665063542c71b042614ca0137eb9dc54a054cb1c6c10650fc94dc53a040b9ed84a06e7b5d681842d71b07fb5c424100d8ea135cec136436acaed75a04013f5f66ae5f55615600f2532a35d6c135aecca8742e2b211ad8cfd6c089150a80a22afb4ca83a076a0c864103b6bdd6c136b94da53a04dad536c0003b725016b1ed9f75b06a1bdd6c100dc9530569ad3254e811f9077281f400b8 0x10edc748059c41c5ffc1c1ff81b48067fdc410904000fedc3052fc19508c733833a732c41b04f84d8883e33a52450ec60c081ac186306e7b506d3f206c0a810062a0a400c754506a1f712c106a069001f59061d803f83c52b212ba87c41b0539ffb710641624b98dc4b04183b5400e338f0dc8438043b654a01202d7fb71d241432c71b0614b1c6c100c874105fc1d060d0d95dc43a07b73dd2c1017e41865060c40fed984904dc7f21486417ea060b880b7432871b054a61c681282ea54a017e0060f32a3dd2c1fca874907dd0c8641440066432710b04eac021d0c01394e6106810ba8438049ca8410904c9d0428103214c8641532741b054e61ca81532871b05ee32a1d06410ba953804f0e70b9543804261d0e014a2c743219065771d281a95c74b043b654e010609400654328055261ce810098546042ea55201098432804189af01830769451a453a87657aa96dc85a04182d6bf2a1c6410750b947609fb04b4da5ccc78d2cd795ff407a07ff7fc7fe00af8b80031cc0c12e8fedc30904ca9fec036e55c1b54dc3b04237e4d1f41bd2b5cb4d8c49cd904366001825060a4d7291cf37432e7b6968135df000073101048d8d9ea1f706c1953dc1b06e76a1681)) (cond (Nat.blt j 17) 0x10124d4564100064f753219051c5cfc19222330fb0620eb005c92903060fc19210bd063f43b90ca1c2c10bd0e20bb03f2a1524146841ec53063f83b0ee150dba73806169d0e81322ba7fc4b057d47a43b614a01010fc192c7ff06184032a1d4143fca73219040261c901659872a04029d4d410e675432190400000bc10985438054c4f00a8545050eaa171d2c10098520042f02ec2e002a1d0410b413e7a0a85c43b04e9b710c8641fc4321904eb6a17712c1b85dc4b04fb83ae14a010740dfbd0eb69ff12c14a50018a90eb952805fe9fdd0dc00ba8528042ea14e010639c1820061060dceb418b20e90ea0eb1b1d4c86410a6d8532190429829c2a10e99f018340a90aa0f10f20987428043c81839dc74219043c818390ad0f30f40a9010fc9f1c85cd19060c0aa03b6a5a0110bcc1e818ea1f506c10a70a47c1f995018354818360f1b98ed4b04187d07700494ca61c68106f0700ba9328041e297210e81a9d843a041b8182d061e10101830060bf723dd2c1fdc8749041bc1fc00e8181fb5d0c864106da8ed74a07b63dd2c1127060ae14b5c6c1032a1d0241fed874906a1fb52c10074100041825fed41090614b506c101fe99cd506084398182000cf06364 (cond (Nat.blt j 18) 0x57a436e50e01b9ca74a0501745c36e1ce0107b3bea148641fa75219042dc18ab0db95280400aa06283fb6e624100fedb50403fb714122d37400986420418a90740658c18662e0a8642190401950981642a82ac2b16f141ed4ff1c29818dcca906c10dca7480403ea1d41a743219041b459514c813cca43219048241977280060f4b3c30db852804186f42f43937b5fb66f07c0214a906c157f1c4c8580029d0c0136e1f292c1135fca4109072e904241065bc36e90e01011381c4196d00184186ba86f74b07fb29d24112706f001a04c0af07c1e0db87680436e14e01cb8741906e171d2c1132133004dd2944e04e4192f13b00cb957049060a81968065985ffb6fdd6c11e95c183deb8f75b04626622222311097f29c42413fa2a32310eb8428040064f97901888af2e9c42412a0006b5000197e9cc864100a7323043729d601edbfa7b069d50864175db73a04036dd50154db73a0419630ed542806d5328ec100ed75407f28c8241edfca7a040064c819302b21692b01b40609fb6fea2c10609c0511cbfb2a1e41516572205ec70fd0c192ffca853904192c2ae064a407ba064b8186676d33f064a0c89898487fb694e411380da5428041936fca5439041937 0x43c019615e6076066a98a61c681064e41e32135cec1b6c842a040061f12ac7060dc193f2b10019300a30eb953804dda5329ce81256b819eeb4ca73a06db29d28132476b32a064c0187708193a20ab1298183201abd4cc44a5060c57801937eda710904a914ca9c6c1017bb6a1c42415ec064cc02ad4cab0dbc192a5ed560324fa87109054062fc3721ce0103729cc241da7321904384029cc4c10e1a73210904036a1d4107fdca321904192b754ca3b0419ec1f300dcb5204390ba7532190418fa0eda7580767e9d68152023a43333f063f1cdd4c9dddcca842c12f57b5feda1090419b600dca1307fb7282411c18ae7c3721da01238871ca0b04a896e4023b066b1896e1728ec1085f5591b640edcfa7b0419ae7ac3afa754319042c4193d00654200419e8067a47c7b63e9ec1060da15328ec1b95ca3b0403ae1501063b01936064310807723e9ec1a853109044feda31907f68c424157b0215368ec1064dc3ae58a01064d58a54c681ebfdc5a042d884201c54da3b06db150a810018b14c985c8bfb729241fedca1907fb728a413a5732ca1b06e63286c1b98ca2b0590a606c144317f1a0065dc196f06a062cc19b9fa75439041d819bb075078002e50ca606c1))) (cond (Nat.blt j 22) (cond (Nat.blt j 20) 0x1401e419a7066c6e729ce81123752a41b042e44c49d6e71d0e810087415049ab72904241344d7690c8641fa43219043ae1ce01c87da4b0419addc7fa4b07f7284241b9dc73a043c0006853e7ec06a535069910ca9c6c16a76a8065d97946d8c0e4067e03ae4ca0106febfca8a06e7290e810e42c6066972175d2c1c85d43b047a3f50c424117bca7fd4b040dcaf74b07f729d24122f177018cc183f218a419a4065fffb69d241b6c852a045d02e88b018ea17dd2c1edaf74b0419a296da43a043b658a0102a175d2c1a85d43b046e7b50c424116cca7ed4b0402380074322048e08e48ec1a45c41a6900a7435041a66063897e09fcb84c2b40689440c239491ec904fb068a99b9ab8cd136a77a9062d4196e019841827068b41a292f0018b8d84da4e769060981a280098d1e16a58b58a72e14c641fa8531904193a065cc1a350c197162a24197463d0c95328040066e0196e00fecb4041938065881963fec8719057c57c83b21520106594196702a54c86413c03729cc14f77a54ee5bd067f4c9c246e33b62357733556262206584ad4ad81969065800dca7109058859fd888477a00b964604193e3a10eb942804901bf2db2a128100dca530772bdd6c12a83712b0 (cond (Nat.blt j 21) 0x13c6aaa1d042412ed001ae667a0639139da9d22332622ecdc74209049bcaec6e82db2975d2c10b00eb8538041a31214d09983a43ee1529c6c1427468326541a0428002e4c88100b6326041970068ac58ffb6952410eb96da53a042b006e20e26ac6e10074103041a270654108041a6f0b9067fc2eb721506410ec85380403616734b0065a176bd1520bd2f32af6391f5853a41b07729d064100ca74504ac41a401f975e1690650fd0601750f61742b91c1ac212048d2ef635001ab24b300c874304900eb964041a650eb6328044067d3f7290241069144e41941a3b068005d8684188aa80065dc8741904184aa2db290e817c0067d418b0feda41904184012f1300f40fa06684358186c0f526c06a9042a12a41400679818a406a8c1aa612e12f0f3b98ca4b0442e127d6272ab0a127f065fc3cc9aa1d3286c1841ca0b04a8000be0f1065f02fc04f22242736a87912419e1061fc1a7e06a854e61c6813671281296220dc95280657290e81432ca1b07e90c424100fa84507b73e92c1067a0994980000a7505046f8029d5141da75219044b0029c4041732a40b044d82dc4d49e819e00678bfb6902410be2390bf0fe752ca1b048fc3941a72061e51ccb001a261e7 0x106d881aa206dedae0ea02f4de91f1b801b3b953ca1b0406fc0edcb58041b3b069c81ba71c1a7b423064e41b7806a98ef418fa06cd802d94d017283af3a44e1062e41a7e52e06794247817617006aa004710b6320806d3258e81a963219040066e49e3729c864162eca7421905ea98919dc1aa706de41ae1113dc87109041b7706cc401c8404106db81b2c6ff3a613300cc8de81b2b06dc41b6a06db4dd41b2fdca543904dbbf72a1e41feda8790461ae07e06b8819bf1b0ebfca5a043ad88201ca8fd7b046c1ca31535cec102e7b29681361ca8ed7b069535cec1764009add90c864126b4c5062ac1b2306c8b72a1d241dca871904c9cbc8aacbf32a35d2c1001a3f00ca7520418fc32300dcb64041afd0dc643804f8c6906945a41e069c6a190b286c11b97741c1e8cdd9f432fb532981b0418110614806b506bd8bc4bccbc8bfcbd04067cfea1d0641fa8410904bd001642bb0730742f300bdcb9c1af21ac07706be07d46d85a01a632e22bb0002a6140117a5e106cfc3a08e8010c854123a0b65438048e88ec02a150c1a8542190772a15241a8432190419508201006542405d9151322652eb0ee47718ec818731740dc9538041a2a2ef954ca1b065729d281)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x59b819fa111d01aae009d0d06ab43b590a010dc8648059ac043a2c1ba3064e1d2395e600cba33047d08e882b323e06fa81beb27022206ad6152e8ec106bf0186254dc73a04372e160117b2b4cb8fa7b065ad50a81edfcb5a04ac80781aad06f8c1b6e3fd06306406df81b7d2a81fbedfa76a041b7206dc40081a7e6a0219dc9069c81aaa069c41be13f00046c52a907706f80601ea829107640edcb88041b7606dd47141a7b00a764505800a754104a941cc1bbcb96ca5b0402e26790618771d50e4100790bdf5d4c864117f49cc2e1b1d6c1069fddc002594d81069c99ac19be2bd17e1a076a064b5dfd2e018fd06b98a4b2096320805aad39ea18c86416a3b4c863a041abcc86d75b040063f7fb728e411fd1e10f35aa1b93b00074101042e801508441108247069a81aa44b07bf2c250c820194b873a0401e32732251e90065422041ba91e106ac818220d9642804000a7655041a7086ba75a041a6206e941b30069f0372e56013beb87ca1b0656e1ce8100f7655058bfb73ddac1653ca1b041b3a001a7406e941b284f0069d41b3d4f166100b7535047e81bcaec1a2d00a8757041ba078db401d0c80136d008543304db84edca8790509479c6ad0901ba3 0x41bf206fcc0070841c6706cb41c65fcb8719072e1c424107187b7f2e6814607b97a6062e07fc18e8068e4006c8cb8cc943b729e013223232642e1326cba3219044dc1c3c070f4187a06fec1b277bdb8dca7a049a8442c073754ba3b041d03b6e16017b70743216fc3252fd32607600afd08d42c1c81b2f11200ba41505648b1b32bf5e1772928106ca0cec0fcba10906e87042c106c95dd43b61da01874dc1b061f7292813f22b82e085ba43a0402bc2e72b63f02be2bd86ba43a04af81c2b7710113380ef33900654340425950e010ff338070bc1af5121125061a0b06f88197727727862500cba4304032e84c127817c06bc9ccae86c12331762a20dcb738051d4ab4ab08f8fc41b3906be4187f00b874304acc3b658e017a5ae90e81852ba1b045f8c9f2dfe92c106bcc006ba4198cff71d48641dca5219051b5af4029d48c10e400fb42886dcfb801d0c1c13ef758c5f9d12270652f83e207607b33900a8651051db29b5d6c118789ae019661e433b06ec47d81bb0b96c74b05ec91f4197006cae19294ec1060d990a9c6c1b9ca64a055847891d01b26017be1b29d68106ac01abd06eac19fc261435074065ad4cb286c164dc53a0442b664ca73a0437190a01) (cond (Nat.blt j 25) 0x4f0dcb8380419220e906e9802ea0c8100ba8420612e9ce8100ba85206152dcec1781a6684a653a05baca067c01caa070d0182a06a941823ba6c75b044081c7c201b6f5f7001920064c01aa2063c0da58c92a01b797ee06dee14f706c106de5fa1f980fcba539041ae406dd9ce9cf01b782c197c0edba6805a9c02dae06738071d998c0321c0c106da1706f803072981ca409854080419e7072857bc009654080419f3071f92b57b41b2e002070f01b65071f41ab806d8dfdd2dd2b0406cb41b2e5ac4e3735071eded400709c1ca106d981c7f33e071f418a57f60639418be063d439c3d41a7606a801a77b8dc75a041b73badc75a05ef9cc81ab567e73c7e784db73a04ce8052700c73110418e3fedc319049102070841c7b06cfc1c797f0071dc0070d0906cf4a071d4b06ac01b3b7ef06ed13811b1eb91d81c737af31ee43b6e56013407b27f4095320805df0010c808106de81b396f206cdf1d9086417787aa95ba83a041c300018a00eb341bf9865b73b041b35865dc3b0402ea198106a981b3106ea92d91891b01c690edb75805eb830bf77494ba83a05dc401039dbdb2994c64106fd41bf606fdd94f706c17a67a8001afdb87dc1b051d1e9803b619017a3 0x43b721a017a1d864219054c86d4037215c1281c79623dc5321905fbc5d2e5314ec1019b93913850f40214c8c1070e41d21072fc0321954100d8655043c418225653f64265fd16f0b2060bee761da81b9dc86a054a14a6e7b61a81071c1f9c05656660b97b306cfcff9ee5084029d8d411790634211b84220054321043a83ad08826190e011ee061d1ac41cf806ef81bbd064c50887a47b113b5063f49d837290e0100ca5410427ba701ba27a700dc11bc192dfedc5490437214a017b515e911e94b41b7f85c743a051e92a09f91f81c2085dc43a04fc41970ca5f74b041ce6349fc3a5cd8306f8c1bbd00b12406f842f1ccc4592952db2ebdd2c185dc74a041bba3ed0002e9d0c1fcba749041bb73ea066f41bb8fedb749051901b6c46b4404e44a0060a8f987cf2e9d064100ba7450528cdc4025bd418f31c4ac1939060903658ca0127306596b843a05ca6e371d2810639d2a6e9f106c14a7463b87dc4b04043c752c41b05295180ef06003b6ea20106bc8ec8d80006ec9dfdea90c81b3e3e97a44a23ea86a743a06e9f712c1012904e529402150c411654a50c3d41c6a070d42060ac182c072c81cb3072dc1cb501d9c3e59c81b7a067070f01bf006bb40330))))) (cond (Nat.blt j 39) (cond (Nat.blt j 32) (cond (Nat.blt j 29) (cond (Nat.blt j 27) 0x618a906c186dc53a043b618a01014f80150c80153e0085435054f9580194fac19a85ad0dc8538059f9886dc75a056bc18a3301b720096534041ae0206cc466b1bd061c86d43070b97b41ab01b672894b863a050e8187c01188186e061ec3f801018b257d6745b006dc018b3ca5321905f8d79193694e81061177073c4187e7dfec0070a01aaa0668419e80679984215c5b40066d01c380b6864b73b0419e6070c926eb84ba53a04cf00070a019b77a01c19b106ce9dec2c84ec1c67061f5985080ced9fe10e9c6c10dca538065ae94e8137a00cba5704c0e1cb53109041c2b0a36243f65f90068d7d97dc47f07f97faedfc75a04183b067801c6006cec1b31061d82f58e8187b43300edb5504fdd7d80624081bfb6755ba071a0ba419be201c3e676061d0fdd8e004306780659c1b38066f407e9065fc197e5a45a1330065f213714e81181aaa06cd81b2d96dc54a06e5b152c1671cbaf75b043c57e81c212e35fe96b842a04013d101bf366d13766e065b17e04e019b10dca6480729bdd6c1001877639a85c71b041b34642851b04613c101cb6001cbf7f0072a9fc418a006fc01874061d5ef41b3006cc9fd4036a14c1069f958e9931cec1864c73b042e990a01 (cond (Nat.blt j 28) 0x56c96d002a10cc1348a470c1b261f377ec86e75b041cba0dcf4186c072f4006cd018fb063e9afd1f80181cb894b853a07b29c424122e6bc00ed5be41f01f4506c802590c60106f801bb1072836e39d6c1cb8e75b05bdc1ca46a46f2061ac1ca6068b81db20019f37741bf072c42a729b9d6c1001a251271819fb27b2e90e4100ba644041be106eb06ec1867076b419efdaec75a065b69528106bd81b2601cdd1bc183406ea5ac1fcc88818b794dba3a0402a0c84117000e9c1b32eb9d6c166d06e9436e99201076946ce5b6e9281067981aff06bbc04b217d4b4071c01c6f27c0e54b8571e743219055c4b0c1c76072881da296db85a041c74075fd0f8182b061071ecaa0e2a9500ca5e74b0419cdfdc89cb01c71008905d82b1d94c86413acb753219052f91f1d4c84241005321304014c8541561463063e818b506f95290183f0a04ba1a30f5412a05cd2a81c66071952ac9c82ec1d344ae066e56f959d353756832d4acba5c74b041cae071846435071c830679c19f40b41780ed8538041801c6c3777250019e4854c71b04dd49f61ae94e811c096b853a045c819ee075c019e1075a69531c6c10aa00ca545057914849fc9e019f77bea41c70b042618ca017e5 0x40065b8e070b01c3c201a6c15fe5b944074a819601dc91ca59b01a4ff41dfe067b58c10a5ca81cb16390be63a3018b873a060e81d6c764769075aff9d0864176cdb9e74b0407b77f1071b81bb9061f41def600077bc19f30c1d267b6071b41bb7061f01bf0668eda871905bfdbe419266af06490006cfc193a06dfdbf81bea060e8006794fdc1a63060c019e6629632871b041878722072a41c6963007489bd01b3d06df42077ac1bad06fa018af060e1cf5cc5ca407f06bc06cc9ba42e9c81bfc1df50c18afec7421905cd5c940062d9de1eed8e9dcdcadaf005019625bd0ba8638041bff074c81c2f5355bf2a7ed742190460a81419be3f0068f188818720728c3c58a9ce1bb8307681adc1bee06dad92e94e81060fc1da5061a43b818a902e5b5d2c1064a83e41b68062983b40068e83013e96e87953f01df34fe0120c1d7a0649c18a3060b03a818230f6edc8719040db9e76b041871072d25ae9ce8106d903659520119ff9bafb2a1c64123c234062db218c8641061d4036e5081074c0182b3aad9ec86a04062e2c18620e1060c0183a075d8187a0bf001da5073981ca87220dca828041abb00dca820479dcc41d6d0feda88044e1a5b02650745b1075272)) (cond (Nat.blt j 30) 0x137500e7435040258c981841a70b043f5dd018e10f77b80759018eb52762b841a054936e39d2c1001e71181e3c06c8c1c39060c01c2d078bbb71d0641069c4db4df81a3446636e6347b4072fc39402d8c90196ca53a0564b0078c90e437258a01003069b41a30462874a71b056b18addb98bd689dbc3801d674c0070981d68078a58b4d0db976805ecb97219072e5d0641626532971b054e5d0a81b97ca1b06a1d08641edca1090589a1ca842c1743a10b050e5c82814b04af03b6e60641074e4c8803aa1d41ea87419057f55d57ffa9d086410af331a85e74b06a579d2c132d56f077ed7e199404f7071e54e1c074981e37076e81d27254f0c954f85065d4197d5f85f6071ad7ed7e57f15815b97dd7d01941a98981daf078b41e22081d7f078857e97f80075e4b075eae571d2c13f30d95438041d79001d6c077bc1d3006c98777d322075d41d762438c1e29073f5ec7b29d06410638a5a9d0e816f80a64e4c85e74b042a13841d290ee7a9426017e4ab82f57e97ed7f17f4fc08075a01deb074b1da0372a52010dca968041e29076cc36e54e017f8075b836e58e0100b9656041d2c07880acc1962073d1c99ea01ac18ba420069b1d9250a9c6c12dbc5d901b7f (cond (Nat.blt j 31) 0x41ee619a8c1e7d076fdeebaa0c86416ef7be067e9ee01de4738061d01b6d062c1eb81ea5003c40372e5815018b42e7075d81da333506bac1e720f2073881db0070c6e329d681257d57d81df30085321059fb2e0c864118ad9ea76a048063ec1e6a071e018a464b873a076e3a9ec127494db83a05ed4c9c0070b019a006280c981c747b407999ebc1d7400182164b853a043d8187e324071c9ec81e64dbea76a07a9cc86412be17fa9c4241081bf40c1d6f7aa001cb62e00608ce00192954af01abf0648c0069d12990ae9c68145cc8e0819274cae81abd06484006b981cb22bc2b27ff2872405ae06ab81e6d069c528c1aef5ee069c9ad613294e8116707281ec1fcc1d3506be01bfd7af7f22f00b464ca53a041e3d2f9061cc1aab7ef06ae4f06b8c1caf06190abdff21969c6c10ee1c1bbd42b651a04b72c236fa99281dbec84a07a9bdd6c10e3dcfea8a04acc000db64405e8c36d0ca01326510a05c921469c2c10dcb428050ae14681001bbe063d45d0aa29939cec1078c41e327a2016801950c20126a3685a1281d3c079e01d3d073d0372e4e01078adf8d684186d1b1077fc02ea4c81068981a78078e019305a306eae4ca9c6c146d37406a94863b13637c 0x1001aa34e806b9c18200689ddec1a6b078b8d981e25018e58e81e372720666e36e063c33606b9c888029c8441181e3106a801eb3069d1e8ad321ce81079bdcab27b616810ec96480423bd741eaf07a880079ac7ec1cb207a840101d3f06bf84ac1eb96ed067f9d84ab992ea0e817f8068a81b761fe079d01e7f3a1072c1bace8c1b7e3a507ba2d3658e8106ba805baedca21904206c901db0368079fcdc15800b94ca2b041dad00b9640041e79062f9de8806b95de0016e078903fb5d6010bedcae76b04182b37400cba63043299520100cba53048079d81ebb06afc1da706e89dc826f80c1d79001ab306bc01da5072ac1e72071b0dd1dd41c2c077c418a106de8dd41eb37eb7e6001ab3081da4072a81e71071addd01c2b077c01b79074dc1eb206598183f073c805ee06bb81ead4e306cbc1d7506ec01baf060c81c2a060cc1def060d37279dac100cb963043259520173e009076e01ee9079b01db91818333b97b40985308041dea070941a207e107195f901bfb7e8101aad7ea097a41ea8075c1de80077941ca307a85c9c1ea60778c182c0ac7b57ed51edfa95086414b7060a4182d060d01ea906bd1fac006aa5ef01ae6077841de30ba017e97ee5b2a1681))) (cond (Nat.blt j 35) (cond (Nat.blt j 33) 0x4186e061bc007da81eed0a7062d01835001dea067d419cda418b32bb60306284207bbc1f3406ce01e2006fedfadfa41edfb01d27065e14fc1bf452d7ef077fc1eec001cae7ec064f01eeb3bd077f81e3806dcc2a86a00627076a59a0a07bb41a757a2068bcbe252e98e8194ba82a046941b7806de999db1c1e2470606ea81ba97af53b632a71b0419e50608c7b419e6dbaf75b047bae3714e81edfdb8a041be0007c4afc1bbf06eb407701c7d41ba47fe2bf001e3b069f01aa4061f1dbc186676e660164075887d0183250707b841cf2073c419700dde41f2a06f801bb006e8df99ea04fe5b714e81076b0006cac1d28b4da53a0418251a6b4da82a05f9aa0b1c6c1068e8186b068f01835001a6b23a1a1931cac100317610ad40b94c72b05fcfb71c86412b3001e6106ac0db81ee306a90182737606784183e346079fc19f407be819f5073981873069e07a03b694e0107ad03aea5201074d1d94899d988a1d9c1ea2067e48cee7b5da81864d73b041b2b01e88ee1e8ed32a0a8106d84962e06bc148826084201064e9eb93d13d5e904078b019f407aed3a21929cac1060dc19fa0ec8648041e2c372001ae1078c9deea0b5c6c177700cb53e07f94932369d681 (cond (Nat.blt j 34) 0x41bb106f981a6d00b4324041a6d07aa8193a060079f4a1b80c18e0717bc185e768b853219041bb23ba3f63fe019981de86a7259ed8f01e6500a865304182307398bdd9c4193e3fa3e9066cc8f836e98e0186db75a061b72d6810649c183a00ba713061b6d4e81748a4007c88196b581d3307da46c818bd73f6b6006b8036ea401172075a4706bd41e3f3e11af0dacdad01eb207e80381cf5ce86c01a7e17b27c32e94da83a041a24066ec1ee01b253a0018e5061941f77065d41e73088c55c5eb01e3a072f019343a9079c41986e018f40688c1e74008e0306b8018b8075f81dae066068886bc1ebe066e418a7d9ec76a046bc1a2926f001e3737b064c4e981e6e0631b5062b81a20079c4006e8802ea5081327481a3e94a653a041ba82e706ea99dc1ac02a084c11818be1b41b8148c818331e5060c41e3c076a079818aa06ae81ac1e3e070c0192d066ccee1fba536e8a811e01beba2c71b05929c42810628c02265667a11bd078bced019c1929001ea400a85360419ee564001e273ee06294182a105f42b81bf80c1b7807bfcef252d94e81060ad5881afa067b01d287f23e1068d0193417e078f02e42b82c42cc2dc19ab26a0b40b0001e2106db01b2f5616ac 0x10bd07aa01ab0070b9c881a2f0f6068e02070f4dec1ffe07ff0de81d6007fe81968002ec1be494b632a041aa00ab070fb6db9cec106a83b6e88641964b72b041fa9188b41f7f3a806d07baee0b1c6c1cb8e73b06536e0a81d9ecb6a041a36001fae965ba2b041ff3070b01ff106884dbc000cb975041c73b9c876a041eb45addb1d6c113e6af00a730305abc1f74db9ea7b07723a9ec1edca3090619728ec1b94ca3b041a6000dc864041a7207de01f7e069cf6fb21a81dbfea7a07b23e9ec1fea3219076ffb1a81c65ea3b04023c63a074a58a90b819f1fedba1907fb6e8a4107ded8a8ed002dd8d413b4b72ca1b04407af41eb36e362c872ca1b056f98f57bd9fc1bfe07ba81a6706ff41c6007db019aa070c0032e594107d841a32001be707ef0600f7535041c2306fe01aa042a23fb6e1e4107da002e194c100db86404043066dedbf76b0436d4ca0107d8c2069e81bf25b5072a81cfc073e40423069f19c96d18cd7959d41bf407b82592e8ac107e841c3595db72a041c240952108041f35652ba1b04cf6d971cec165db73a041e7e0ed652804f87b7f2da81008956c0899b8cfbb9d4c86416a022622723856b3fe06c841abc00d76550419f8069942d41be9)) (cond (Nat.blt j 37) (cond (Nat.blt j 36) 0x41da8db4e73b041d2a07ff55dc010840410042103041ef8078b558c36d0820154ba32a0652e8ca81b4ca32a04365086010dcb408076539cec100b540204283e96dcb4a041e6a075f41a2f19df41f7b0a1942824521870b041fea07fd025948601079ec1f2165ca32a07aa3dcec107fdc1ff900283e066a80060cba7309046b5bf81c5bfdcca886c12241a6edba309041c818c0372e1813fd66906ed01af9541c7d071e82ac1abc481ff50690d65328041bb6071cd9907efb6e84241972ca1b040261c98112f251b0ea614ee86c107cc01b78060c85072ab73fa9e81069bc1c9d53a8ec1db5ea3b041a7100282a069b41e29068f3b2fe9ec106e069b7217a8ec101980e21ad01ef964db82a0614b286c10690fed648075bb21681008f81fb03b907bf01d72e1c8641201fb972d07bcc1aa0121541a6a505cee0b286c116e0c1b2d63200323b0a0881fad6eb3b647d07be45b98e06069a01efb07bc45c4183116d4a006cb3fb284241630001fbf07ba81ba16e962f0a08436550a011e543766f43900db854049ef2e3a9ec10a0ac1ffa0a0a367b2d68101c98c9d6dc1aea067d819f7070d4036e9d4106a841fac06a9c1ab9070841abd070dbb6dc864106f901aa1 0x17780eb7796ba27f0eeeda3219041fb5754da3b04287206a901ffb1e507eb028ba6ee07ed99254ca81072d03a9df81cf77790a2c428be07fa9bb1def6fb2168100dc856043b83bc37150a010efdbfec5a07153a8ec10002e5d90107a9d40095431053f41b74101c07f0381abdadc1c838c1cec26e0c28a80a0cddc6196e8ec152207df87e9af4283c06c887d54941fa0062d8007dc47d029c07b03b1661074b0283e0c02a594410a2a41f6e0a29c2836425077ac28a507ccc1a804260a28c1eac0a0b81dfb07dac1eae07f841fe200a653307b6994e4100da760043fb5da010728c50738c1af4062e41af51028330a0d01f620818ae07cbc1f31078b87d81a784b007e980071a418b2065f01c33061fc283806cb02839ea6531904283a001b230a0b81c6707cacff8006cdc1c7d073a81ef8079941db707ae01ea5081f3e0a0c03d0282f069a8282d076e01e3f001f2d7b7081f290a0c00078c1b078c9c00ea83505dea321090428346c2832002a88941ca800dcb9404282e00b9431053a90b03725da01078bc02a18c41edca639046a18070fc00c841417632109059dadcc8424106ca81cbc071c01cbd070f5de4de98a81b3d46900d753504035d0d41070fc1e36) (cond (Nat.blt j 38) 0x100ca831041eea0a18028b30a0f028ea0a0f428eb0c283e001df107aa01eaa07ba41e3107b9c28b20a0ec28e90a0f028eaec8f73b04283c001fb0075fd5dc03b728c113306507f9002ea59810a3d02877068fc1fe40a0b028ac0698028ad074981c6e06aaf2dd50e41071b9a7f73f86a864706ea01cee074ec1fe4072fc1eb607cb81e2607cbc19f30c28b3077c81ce9b6ca73a041fa707df828b46ad0a2c41deb0a0b428b507a882c01ea4001f7907ab81ce107a841da707a8c1da5078a01fed0a0e40258858107df02b828ab07ac428ad066fc282b0fec9680428aec95e73b0428b10a2c0007490015085c10c1aa40a1dc1b720e207dd01b7c07ef41f2707ca07074b01d2b00b964204406acc50a2a02a8000ba756041aa507c944074a41bad07fac1e3d0b96408041ab000654020428a407a8c28a707dbc298006cd01c72077e47cc036e1801073883fb61a01201f6d07ed81caf068e41a31072f81cf200eca770403fa1d4106dc840a2843f71d601079f41aa00a0bc1a34ed87209040072ff727fa2c1072d028a00028b90639428e00a1e81ca16740a1dc28780a1f01c6b062dc1fb90a1f81bfd063a8287fea9531904287f0028b50a2d828b70a2f806b7227 0x41924001864060061d41fe80a4f028740a3ec1b30071f5f3c293e0a4e84ebb6950e4100b975404293f00dca56042a43db9ec7b04296306fac293c00287c0a1f42930d9ea85a04506adc1827eca5439041be80a4f0293f078c029b2a3f9ec1c54e73b041d6400292a0a1e4293606f941be606fa41bbbea8fc7b041b39078a6953b0ec10a4eb6ffa9681001983075c01d7106aac1b7f064e7215086410798cd8c1a310a1dc29260a3a828730a48428740a489bb82875001ae106bec197b6a5964106bb00372a581ec85219041db7a96c85b043f72a6010a3d1fe0700e875007f9d50641fe8521907723f9ec1db9fe8b04287d0c0078dc19f60fdb648076ffb268100de9de01d6106bb41d60001fae06bbc28fc0a3e8207ff4306bb0de42822075801be4001c3d07ea41baf06ee01abd06bac1d3e069ec1a79001ffb06ba828600a08028f406f881fe8074f81a7a00eca73041b6b069dc1fee07fbc1a72069b41d2b071f800738c1bb10758c1cf7075901ce407fb42a42a81ce8076d01f37078bd8842b01f38067f57bc28f2081fa60a3e01def07fe41fe647607fb81ff40a0fc1ff607fd41ff307e902ec007e9028300a2dc282d101fa307ae01eab0dca328041eac)))) (cond (Nat.blt j 46) (cond (Nat.blt j 42) (cond (Nat.blt j 40) 0x41b620719c862c1c18b00c9543804196d0095434041d7f0a6b00254c881076a7b729d2417230628cff019f72b9d2c10a3b9c941aaa00196f739065cc2c17999981c3d00286207f986070e41d7f077b018aaca72109041cf80a1d01d6f065b5889cdc197100a74250429dfec3081ce807ed82979079e4297507cd01f3200293d0a1dc297d0a1cc0078dc186e0a1dc2c00076d81841950c601065a018a536b06584010c84410613f628283c079c029390a1e828bf0a38029730a19c1afb070b4286e207061e5aa0db01938eca41090418216a54a87ff072f02875dbfca8a0721790ec1ca7fe4b07f90c424100fb0192d3b8075e928dfe8da02870001aef06091bc92ed1f8192aecaf74b040407072d4187d07ff818a0064e41c240628bb10c8641061bd9a85ec4b0428b40a2d4296806dcb67a9d681ba7ec4b07a9ff12c106cac1ae17f20018a40a5ac28a307ea81b3f3428b00a2c429640a2c960a58c210306ba418e9064cc19323341419291800a2c828ae181865062c00063ce14b106c1069f41921064bccc6a1fb12c106497fb10424103b23dd2c1fec87490418fa064a80378eca87490418f3064a018fd3b9ca8e74b0400a2a8193f00e754507b6a1d2413b5 (cond (Nat.blt j 41) 0x41c760a5f4297e2390718028ac301d220bd0758c1e2d94b872a041c77dbfea6a0428e7a65ec3b041bf2017b01f740a1e81bbb0a7a0287606efd59829e6071f01ca0072841ca50b20a698506fc43fb1d601074f81e28078ac1cb0078a830a5bc28ae06fd01c710fdba980400a2a81ffd071b40754ec3b041d36081fe90a5ac1f3806ee428a807fec28a30a5c829750a5d000a2a428aa063a41c6cdb8ec7b041dfc06ef01bbe07fe428b7074aee17b0ec1074dc1e240788c1bbf06f9c0063a0010c84c16af063a13a16c56c9ac018e943b6b6074f01b790a29429e0077e41bb64f90a1c01bb1063a9ac4187d3fd6b473e077941de40748890c18ee3eeec431090418bd0720c1be10739c29b70028aa0a2d829b60618c1ce65ab1418bcda7ec4b07b6e9d24106c0a29ee9710ec1010c419a1dbae74b050e828a4001d81b38ec75219041e390a5ac60a1e01eac0644e50a287b2e9d241062d10b41e0ea72eb9d2c106cac3fb21a015a300cb860040381db4738062c3f9d48641fe743190568e17290e8107b915f12f41ab100b8522041bf4dc8e74b05b90372d4a0106feed7210e81070918ad4c68100287a0b80a6ac292e06bd8287b0a38c296306bdc2964076f41d25 0x107c9429b50a6d99770ca810a6d81ea90a7e800a4842885f4282306a067d9f8019fa0a87e10a3a81ce20a1b81ce813a26d3403b7280106ea7b29c8641072ebb1d50e41078f8192b27b2a14e41a86c73b041b64063d42a2d43a0a2c02a250a4f828240a88029ab0a4fd6068bc680283c07284037299810a6ac29ba081e2107ed81ff707ee002fb0798bb2a086412e0501cac06fb09d829b2dbfca6a048fc3b71979cec1078c000a38029bd07a849f428e20a7f429a557b07d8429fb0a390b0a39828f80a3a402c28ea0feca88041db40dca838041b370a6eaa772a28107d2790a2f81fb20a7e41bb90a6841e2f57707cf429f7078c01e321c28e30a6a01bf4101e340c1cac072c41c225da081e3d078f01c2006fe00475075bc29f2079b800a0d01c260a3901e3a0a7c41e3b474001caf0072103041d6e0a0c828b607b981c2406a899261c68100287f1b6001d34063e0b0a1fc292a0a4ae1aea16810a7cc292c0a7b81ff70a5e4292d081caa077c0286b0a0a81f2a07fe029a10a5fc29a307ec899c1f2b06ef402ea1428290a6803fb29a010a5f429a10a1ec99429a0542870b041bba071e01c72071b192ea0a81076d4ae41c2006c8c0072801ca1072901ca90b6)) (cond (Nat.blt j 44) (cond (Nat.blt j 43) 0x106e9c1ce2070b4c0a7f829ff5e42ed0a7dc3ad9520172b101968733060dc1e770758e9975cec1b9eda6a040b9eca6a0403b29901074f83b195201ebfdc6a07aff29a81c65d73b05c981e2d002a280a9b819730a0902a290709c28bf0a5c41ea70a6f5c85cb81c7f101ca2242ea0c6010a0e41e2b00fd8750543d0440726081def079ec0064e9c9428ac060a41abcb4ca52a04ea52d71b06dbb69681001c7a00eca9404da4b0a889e981da71428abc96d73b06dbb29681ebfdc9a047000361cc01077fbf60c42411fae7f62c1b6ec85a043fad920101bd6e7b216810a283b23f5ec1077dc0073bc1ea1078d41ea2076bd40a39029710748419700a38c2a370a5c8296c0a5b428765392c29bd0a99029f20a7cc70a5a41dac5320a6a00372a041081feb07fa428e10a8f829a80a6a81fe70a6ac29ad0a6b0007dc4282200da83307723dcec10a68fb63dcec10a69c29a50a6a029f00a6a400829ff0a6b029aa07fd81fe407db41fe6001e69079f029aa0a7b829a30828bb07f84007f887b41fe407b881f290a7f81a230a88029ff95dc32a041ead0028270a8b829b40a19428660a0f0207f801fe207fe829ac0a6d429b6079e430028b707cd0007ef87a41fe01ea 0x429bc067c7ae7f22c1852dc1b041f2dbb616810029e60a8f43fb6e2010aa8403fb6d01077dfb7148641075d0287c075cc1df80a89cf8428ef07ac4207bd01e270aab82aaf0aacc2ab006ac5db8406ab00063981ef2077bc1c650a28428660c287f002a6a63f0a5cc2a35661075e488c29ea1029e10a8e01df407fdc7da8ec7b043fb69a01014a01eec07bbc1d740c1d7cb9edc7a041d710a8ec1d76075dc1df5542a2006ac01d74143001aa10649a99770ec1072c454c4076eae769da8107fc01df506ab54ebfda6a041d7300d958e81d71076a81ebc076b01db60778850779000a8d596ea0e81b65ec3b041eb9072a01da7069076cc1da90b6a82dc1b041dbe077800077e41f8292e0a5d429bb0a4b42aa16650a6f029b60a38168ca7250c90a8a81db24fd07b841d6936063536c076941ee90749ae371ce81002a260a8ec1eb40aa801eb9093ec1eb807b8829fa07b841efc1b8002a6c079c029f90a1a42a6a00edc85052b82aa1ed85439041cae0a9f81cb706a9c1eb907a9c1ebfb4da52a041ebd070c2a5b616c10a0c4286917407ee05e01eab002a340a2c429ff0a88400a6a81df90a8e42a2c077b55cd3d029e906307ae01ea307aedcb41d60074fc1eba) (cond (Nat.blt j 45) 0x420ab9018af0a0fc007ea828e10aad428b400dca7704287f0a6945c41ef80aadc1da6067cc1ebb0a5fc29720819fd07cb8307be8006b802af223c0a0d81e6a0019fa061c55a85b06d45c028b316596ca43a04187d4a8064d818bf00032ea0010a8c419f2078c0032e1dc1067cc1dad76e0a684e067d84c019f75f76e06e17bf067e12f81ab456a7e5079ac2a200a9dc2abc741f287720a6a029f00aae8c0a990807998297b069f01a270abb828bf0a4b450a2f44a9dc85a07b721d2410a9941ab30679d5901a32161006901a75074981aa406ac81aaf069a81aa92001aeeda8709041ab0067915841aa5da8e74b040075e41a6307684286d0a9841a6500c8545041aaec843219041aac06a8419f306aa41aa3edc4109041a61067d819f30a7c45d44a400769829a84c031d48c1001aae0ab3ba061075cc1d74075d41ab7075dc1d78075f01d7b075f41d7e00c53200520a99c2a7c07bd41e3d07be81dfc354f01de00654218041eff07c881f21071d01f6496d875a041de7ed8fc7b041e2a081e310aaf8296e07684007884c077e81d7ea96dc5b043b6a520194a532a041dad082aba0a4d8297f077f41dea0778c1ef8077901de5078801de7077981de8001df71f1 0x12721ad07ca428ef061cc2af2276002ab80abf42a2f07f9028fbb6ca95a0428ed0abb9b1ab07cc81de0068b418ad952a71b041bf75a54fc4f81ab0abac2af4061c41870001afb06bf049029b0076edd202a3e07ab42aed76b0ab801df15a81b316e06e1b200743120490638c623b0aac42b380a9982ae60ab9c1f600abac28ea0aca81de6063c1ee5aa0286e063981dbd07d8c4e018f20a7fc2a2e0a8e41f30079b8207dd41f290a6e4282c0a8e0286b0a8bc2a30001f6407cd41f6d07cc01f6c07cd82a2e07cc81f3307b98035cc4c10a88ffb4c424107bab217b4ec10029bf7690101ce0a79c4ac2ae40a895588e9029e90a2f42aae078d82aac07ce968429eb1ac1670670074210041f3a0a6a58fc6a82610c60107cee1529cac167f0a1944bc29e50a8c2e9f042c1ba7c30b0429a3078f81af7076d01db8077d01dbe07ce81f6007d8c1e2107cfc1f62078b01e2f078b80073d9db29ce8100ca766040329cd010fca7380429b40a7850b81f290a6d42ab00a7982af70aa881de60aa9003fb29c16230aac029befea6539041de15750aac01f390aac41ef707d909f00076cc2861edc7509042aa007de829b1002af90a9f02b230aac429f60aac81f2b072c02968))) (cond (Nat.blt j 49) (cond (Nat.blt j 47) 0x41b61072ed2d021e25fc529001b6c064d81b6d06db81b6f3f806dc004e25392c1ab97e43f8069dd7f41b3f077c01cb94af4b24b04b11d4a41fac7f70ae854a802ea5481102a63075d1ae01fa10a398c065d94a82b260098744041c3e0094326041fbb52406db18b13c8076d2001d50c4106a841b683f206da804310ae94036e59010aaf42b286c307ca02a780acd00261508106d914807f01b635301fd001f3c065b81ab9071ec1c7c001bbf073801a40259508106d842b2e1f906d80186407ea01ef01fa069f17bc1fad0abf06d02b76141e2e1f007ddc02a1d0c107ce4261d020106c93b71d0241067a14fc00a9c018e10a4b8c0679c1c7606cd8025d0c0106c8419e1214afb2e5d2415c1b2b07dbc03b29141feca4090489a1c6902c1b97c41b04ca5c4281013329740a041861874a10b052527400063f01afd066e32e5c4241066d90ca5c6c100183000a95450402a54dc1a94321904c4f90aa9019b100fdcb404307d8418e446e57292c1066d000a8f018ad066bc19b30718818f3952a41b064ca842c106c83b72906414fab97ca4b06e53286c1529741a04ca504281060bc00a8cbb6e60a41edb9549041cf4074853f029e00abbc1a3e5a907d8a569d0e81 (cond (Nat.blt j 48) 0x40254c90106de01dfa070b01b6706df81b7d06eb3663b12c106ea09fc1ba2001a3b5b227306eac2bb80fd9528072e54c6410b2b95c43b042b23d9fba8a041f22fc43109041abe002abd0fb27c482bab12c0a6a6db61d6810acc8e0c1ba406c9c1ae8a95d74b0429ac0a6a83c8006dd01ba106dd81ae806df83bc0369d14106ddc2b34203b95dc4b043c83d42a6527106bc400add43ee54a0107eac03b61d41d87ec4b041fb4265a95d73b041ae20a68829a40ea036a5486410780a683b6904241001b6306dd2db6a568106d841bf506cc01b6706d981b75a98dc4b041b710ea06dac00aaac1d6d141f02b79075bc03b21dc10ada41e3e0abf81b6306cfc1ca506cf80060bbb72a62412b8302a63071e4a06fd01cf507e5d406ddc2b6422f06dd8187a07ef81f2623006ac98941fe30e707b0aaa3b6e61241edb8539041dc1d6a0a7942b650a79819c2b670ada4607e80506d841b6e06d8d5c3faa1d24106d93aa104241529841a041b380639cba82b6a2e60ab881fb5001b3a5fb06cf01c7d06cd81b3506cdc18e606cfd5bc2b690c01ff07e981fa5441f69064841fb306da41b3506cd14c01b3906cd81b3e220ea8f74b055b418e50ad9c18e4001abb7e63fa5ff 0x107adc286706ba42c213740b0b82b3906bac2b6c460461462375376002ba90affc2baa46a06ba10ec1e7b0a18c2bb4141eaf43e07ab90fd18118918518c00a0c02c253c026149814fa1080b654280652d94a8106b90283f0002e1d50177007d902bfa0abe01ae20a0f4286007b941ee40ac8832e9eca3219041a2e3f43ec0afcc00c2ae8101e3d001830142bb5079c42bf65643fa06afc2ae50a0e81ee2136fb29e810ab9a536dce81078e800cfbc00adf4ef82abd5603f666f069f02ae10afbd0cc2ae33f2feca31904fa8fa02b3d0a0e0fcc1aba0002594881952ba1b0654b286c1ecba10904ee42abb0aaf0fb02be90aaf4006bd9bdc1982ab00a8d0306ef0187106ef401d085c1070070e41d3a0e3001af522f062f41af67bf7e0062f81af7669081b28060cd19c1ae606eb81f224fd078fd6e80070dc282107da41da6074e03842826082bef0aa988b42b75001f663d1c96982b740a6e88b04882a3d0acc42b30077a02be40caa8506dfc1bb00dba958041b7d0acc41c3106db01ba306e881bb11c1bae2a506ea000ac942aab0aea02ab65e0277075a81e7c0aaf49d81a725bc6f45bb06e9c9c41a716f8069bc9c82ae5274273fe432190402a6172a548641)) (cond (Nat.blt j 51) (cond (Nat.blt j 50) 0x1002b210ad9c60c0282833edca319041a6b07de8dcc50afb82c330a0dc2aff0a3e840b08018a70b0841fe20a8c02a310789c1a7053647b62700c8723042bbf069f10e42c6106ca4286f0a29c283b0a298286d0a0e41ff1d85ea3b0528400afa02be947447a47876701af41a750abf02b7006aac28a10a2900371d901069bc2c3106ab12982bf706fb828a2652ca1b041f700a39018428b40a8a82be600edb64042bea0afa4006c803729da0100dca740429310acec029d50c1a765219041a680afd8407ed8014c80810afcc25948201001a613dac82b651780a1d8287907bf81efd0acec1e250a2ec50a19018a87f8081afa2c1e630aef5f992b02b294ad061b52b8007dd5fe5f95bc82bbc4f90b0b1d530cac1fca5429041f7806c801f3407bd4707d8804791c3b6e420107d8ae70842814690628bfb70864106bedfc5d5370ac106bec1f2f07db81f3d7be96ed75a042bb4001af006a9c1eb8078e42bbd0aecffad94e417bb07a8d28403ae180106bd928403b619810a2a400feda78042bb02ed37200da65504bb803728d812230aef040b0a82342af22c2bfe07bb41e320a1942c2106ba802f0241a2a068f41aee0afe420afec18660aff41df30ada81da2371 0x41e224eb1020aea52a4c1776406fb21d0641641c69000321d401067e51ed2942ba5001b3206cf4cc01c66002bc2b7407ad02ca0002ca90adb4187e0c1f65061f0032e1d410b646e0a9f42b710b1f8006490187b082c7d07ac428f90ac1800adc01eba0b1e9f8430adb82a7bfeca419041b2c00aecba409053061e80067bcba91ec03b2dd410ada400ace8598286a63fedba4190519419ec061c81873182c7f0ad8c2c7d0ad8828b35e600a85470419e64b1065c01afe0708436e10e01071841c2500b8741041b23062bc1867332dfa92c1282a700a3b42c71001ff2161062e41ae40aef42bbc06ba42c7006ba81aeb06be81c3e06c841aec077b030adbae721ce8106bb81d7d1300019a6066cc1c33161329741a07fa90424106bac1d7ac87ea4b0418ed067d02b6e0b19c19ea077c3b1fe92c1002bf90b0f82b700a4942a3c139632078c819bb067812981af30a8ec2beb7a02e3dc7ea4b07a90c8641001c3a063bc1a24070ec18300a0070f01c3d0b0c802dd954107f983b81c3d07cac1cb7076e070a2992fc28a10a80095426042c267fb00954360440b09c18e50c1a7e0ade42c3b95db73a042c3b06cb41ab507ea41ab3060ac00afc56c81b81b41aa1460) (cond (Nat.blt j 52) 0x1009875404261cc201098731804261cca010098732040261cd01007321105c0b08828710b2c43b72de010b28c03b72c8176a07eb4dd4cc08c07ad4c8dd05c01cbc074e41e3a601bf1062b8f0b1d02af30b1d54802ba70b2842af40aecb6a194e41da7642907e9d94e41764a32b041aed06bbc292a06bc01f6252207ec8283f2747e55230b0ec03add90106c941b20149e403b21901c8eda7a054910c81aa7865da3b041fb27ec00307ec42bf2b9edc6a050bc4009d3aff69e81c65da3b048002c7b0b1f028f50a0f41ea20a9fc1be70a7da75429041b2f754a32b041ae106ba4197106b881b6006b8c28e90a48428f8064801ae407e9428330af8ed9328ec10b0b828e60af841af4b9fda8a042be9eb9fa8b042aa3fda3219041ae62a0c85da3b0489428e5852da1b04006eef29d50e417be1ab0039d1e41bb906ad98941b7600a763104029d4c4106ad41b7506ad81b3306ed99ec1b35061d00294c9c10b1e402e98d4100ba535050e82beb06406ee0bc818a20628c19a100a543405cac206adc4c01b72001cf90a38c282b079a028e8067f01ab97c2bad669481b2f0740a6901b3106af41c7524282900cb977041ea61c1ee40b29018ef0b2982bf3181b22 0x100000003c1000001f04000017c1000006f0400001fc1000009f0400002bc100000bf04000033c1098763804261d92010987658040261d8810098764042ea1da010a98768042e61da010c98768043661da010e9876804261952010dcba9804261d4201098752804261d4e010987548040261d481))))))

theorem ok : empty (outer blk 53 700 54 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 53 700 54 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v632 : CC8.value h 632 = h 2 7 8 := CC8.value_turn h 2 7 8
    have v888 : CC8.value h 888 = h 3 7 8 := CC8.value_turn h 3 7 8
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2219 : CC8.value h 2219 = h 8 10 11 := CC8.value_turn h 8 10 11
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v18, v291, v564]
      cases h 0 1 2 <;> cases h 1 2 3 <;> cases h 2 3 4 <;> decide
    · revert x3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021, v3294, v3567]
      cases h 11 12 13 <;> cases h 12 13 14 <;> cases h 13 14 15 <;> decide
    · revert x4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110, v2475]
      cases h 4 5 6 <;> cases h 9 10 11 <;> decide
    · revert x5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> decide
    · revert x6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 9 10 11 <;> decide
    · revert x7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 5 7 8 <;> decide
    · revert x8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v632]
      cases h 1 2 3 <;> cases h 2 7 8 <;> decide
    · revert x9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert x10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v888]
      cases h 3 7 8 <;> decide
    · revert x11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2219]
      cases h 8 10 11 <;> cases h 11 12 13 <;> decide
    · revert x11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 8 10 11 <;> cases h 11 12 13 <;> decide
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
