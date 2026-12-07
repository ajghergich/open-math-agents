import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1

-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1.H4: part 4 of the decision list in reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1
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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,true)],[(2475,true)],[(1400,true)],[(291,false),(632,false)],[(291,false)],[(888,true)],[(2219,false),(3021,false)],[(2219,false)],[(2748,false)]]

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
  (cond (Nat.blt j 16) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x195a873a042e02e54ca010c95328040254c8810b400ba9600436ea5a010eba968043eea5a0106b0ba9328042b80321c0c10b64318041dc60a0132eb5d6c1cb9d75b041b01c41c81d1307807907a07b01c00edcb204000dca8506ebb722810dca968051ca9e73b076179cec12c7db9e75b06e77216810fedb68061531cec1b6d854a040203f6e5a01dbaec8b076ffb2a810a9001cbfb6ea241b9d875a043b6e5a010003b6a141bafed8a043b6a5a01fedc70906a771d6810018bf721c2410627c1941921535cec1b6ca54a04196ebb61681b9ed85a04b0feb968072975cec1ebfdcaa04000cb87306eb21da81b9c875a06eb21d6810ba6548042e94ca0165a873a041881825b21d68196b875a05d0dcb968043b2e5a010fcb968059edcba89072ebb62c10c64318043b725a01c9d875a04e0fedc68072ffb6a81c6da54a076979cec1032175cec1edc87090403721cc10ec8548043fb72e010edcb68043b72e60163fb61c241b6c854a06e721528100fecb4042d90ca010feb948059261ce810ba9648065aa1d6810b96548042594ca01b9ed86a076194c2410003721901badc86a04371952010edba98043f6ea601c65e73b076fb21a81dbfec6a07fb21c241 0x11250fa0f70fc0057062890039402e59541b96c75b065aa0ca81a96c75b06a5b5d6c116a009621604372a520194a832a045216530a042a54e61c2810a50d95328042841e01c400ba62180429c2b42b83b01e9307c09643280429c02990c410a1ba4c73b041a3fb6a1e41edcf73b043d43b699201321c70b069b70ca81032ea0824100a832404020c80c1002e58ca01062439870a0550e1c2c10096436065aa15281001f828028652a1ce811370a10a20b94318044e03c13865d73b043d83d0032e9941cbad76b06d971cec10db6548043ad952011351220e2123127125b9c654a0449f1975cec1baed86a07aff71a810feba980402c4a8d0ba9618041b98654c2810025950a0100965440449d6865c73b0418437219201642870b04000a965106e5b5d6c1ba6c75b04c47b6ea1e41002e588601216430a043e002e591010b9642804a764210904006f0edca980540feda98043fb6e60107f072070074098542806e76152817542109042e5086010036e98a010dba6480436e90a0100a86200592a0ca8100a8420058861c2c1421870b04365886010964218065b6e928103b67dd6c10ed9618065b71d68196dc85a041b614f1c2c1032ea1c2410da87380552a1ce81) (cond (Nat.blt j 3) 0x551761ba16d587f06e46d800ae0b00e54c2cc00c96548043ec3f08884c552a0ca810eb865e73b06197dcec1653870b044e44d114031bb0e91b80ebfedc879043b07c84029975cec11ba0b50b3006dd6edaf86b0460a81290e90ea0edc64806ebb71a8164c832a043ab723dcec10e8003aea52010eda94804392a760ca81ed8f73b040107880dcba879042e46b06a80dc8e73b07727a1ac1a9c832a06eb20ca8100dca90043c88edca879056074601d468c369952010f500eda6504d383c0a0dba548046ba5c73b048694c2810086a1c28117e0dba218043ee8860117a0ca6548076eb9dac1bafed6a0772ba1ac10e5d65e73b0419ae759528107f0b9432804012c00dcb85043720ca01182b46cc2ac2b8259082011b60e81b80dca648046e8032e99c1a65c73b041f05b01f46d06d86dc6e46e87002b59661ce810ae0ba632804c0f31aa0f4786a43dc3e03e43e84946a04904983f48144ac3b44a43fb65a0112dd9ec85a044bbb23dcec100372152012f2179cec112901e12b12db9dc75a044844c7217dcec17bb6bf22c1144b8020717e0ed0ee0ef0fa17d0a3ba8dc7b043e2a571cec10f01270e70fc0fe11a0d7604aea770ca81003ec4a03f43e00129 0x11a327f1ed1ef1e527e265219530a061f14c2811f11f3589d01c09dc8cb60c8424123000ca537072bb60e8123107423207623400327c16316623b0aa23916e0040a96548049e85845d48e436ea520123627e005dc9d85e49d478c7907947989d07b87a4026a0fedc88049807a02a772e1c2411e8dc87109048c89d08d48e05a432e5920123e87c610a059261c68123e00c6414048f00219870a04c661c281321870b042ea486010ba93180436a0ca010b52380671680bd16a0b65328052288ec03fb710123107b1b9cbad74b072db5d6c10fecb68046a86ac9888882e90ca011ab2601ae43a870a072e79d6c123d0c64308048908b08ac8b40224075077078188f06a86e08ec8841eb72b9d6c11af586906964aa1c2811ef0db9208046900372d8811b71b9003908e01d43804e84e05983c6eb21528113b0fd07c21a430a040101b5bfedca89041b8032a1cc11ae23300e17a17b23217c23117f1a01a12301ba1a51bc1069c7dc32e486011f9b9d832a0418c02252262281e31e21418803720cc10600681bc1a9edaf75b04037294c1007872bb616810eb9218047803b2a5a01b9c832a072a75cec1506fc06c2fc7ec7f02c042241741b3223feba87906a575cec1)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x4280af8bf8c98b80b8cb88b902e94c2012e5dca53190400610b9b6c842a0418819403c61753201f200d8732072361ce81063140261080100bd83c4c27f009b4a105c07b4181d0b22cc0fc580078068f753209054c9c42c10087101072ea04241532a81b0654aa06c14c32e54a0100b95440459c7917502a6a721d681b6c875a043c4bbb72ea0241971a80b0492eecb9d87b06a761d681cbd874a050ae5c6812a00cb4328043b6d0a010e4b4da53a0402b60ed8768042b3f61c4241ecafd8b0402712b22af23f2a72e027c07927e329871a058a61c681429871a050aa1c6812370b62108042ea50a01b6ca42a046b44c040bc0be27c27ab9ed75a06e7b61281185032bb61281caed75a0610b5c6c1fed71090403889489c03214d4126122b2a227f22f2772b026c2b326e26d2700b12710b32730b50000c840c1003210505d4c842417632109071cc84241d732109079cc84241f7321090401c840c1000002f042614ca0100c753506ea31cec100d753504035d8d4100e753504039d8d4100f7535041950ca010074322072ea14e41549873a05d50c424100d7435042ea5520113f5079879c7a07a47a87ac7b08e87c47c88271272232273309e09a071a12a0 0x40372e4810dcb94804372d920137ca6c875a04ba252e1ce810e23bb22b009432404250c82010db6538042d82ddb0942108076fa1da81e86f75b041ad0ae1c681642871b04372d0a01dbe864a05a6002243ae0ba962804eb002ea58812fa2fb2fc3aa3a80c64328040190c90106432080402d9510100c654404019509810642108049901948420100a982305e3303cda8dd4d9ccf82ac2b2e721d28133f54b873a04bf03f72da011681ed0db953804ba4372d5201edca8090772bfa2c12fc26607d0b90a70b6536e7a1ec1dbe874a072fa1d6810a80db4328043b2d0a01b4c873a04036a361c6d875a04d8803b61d4100ed87307b5d50e41ed7421904b904b44c043362e5cb9d74b04ae46f01c08e7b61c42410ab0a8032ebfa2c133900fe875058da4e73b04ce4ca81affa1c42410a20a40c62108071b690a8100bb8bc018df2ed2ef32e00dc87704cab71cc86413212f657fb5cc241fd7321904035cc8c100fd87507fb4c8241ebafd8b05d53b4ec12f407cd754319075d5086410643108049a42e950a01d75310904ae6ebf9d681baec85a058a54c681fe7321904d881c03ceebfb1681b6c542a071539cec10029b2135cec12a43252e31801cc40413c194c4201) (cond (Nat.blt j 7) 0x46942df61bdd6c10b80ed8648045b82f468803e100cb965042af2e79dac15ad931cec150fed0f1184c16a1f81a31a63332b6b9c864a04ce82e02a83ad90a0118cf5188cf3aff5da81ec6f75b044903b190a01c64d73b040baed76a04cd7b5cc8641864d73b0400a8341d4ca2e531cec1401d49b52b4ca63a050fccc10e4fecfd729b5d6c10160bc0eb9538045801e56b9d876a06e7b5da812a4dc87219043b72d20142d2ff96a872a050dc5c418440b42108045b47884d02d0c82010691470002d0c901b4c862a06d3218e81862d71b07618c864117106312d001a90803fb726010fedc48043fb71e01dcba819046d72761da810e3110a0c2cf0cb9538072e75dac1008e0f900361d801d76321904a3e0ed865390439ae9b1cec13ac06b94a632a043eea5201035d4c8641e75321904014c84c10fd00d765504db0db43f4b983ee9520100ba53404025949813b45ce8825884201ed872190761b9d6c11c3cc294caa1c68162a871a04c703108420194ba32a0713698a811883ba0160c4320804258c8201498ea1ca810fcb9480713698e813b4da6e75b0400ff5448b276192812ae0c943280403a93b437d37eb9c876a0592e1ce8137f0ba6428043f72e601 0x49eb723dd6c113a0a40a70a53bf1a90a8008f13acf992a8ee12a0ee856da2f9fdc853907f721c6413b148cd04cd38550a1c6c103f5d90e410ed24a2c6a8c344c02c8e3cbd03a1047b23f5ec11b04524ee4c013526b4e33bd3be009653604de192a1ce817dd17c4b817ddc754390529d50750ff0aa47195a872a042ac254842010ea412fcee91f8eb11f0eb8e0e6d76531905d8b4c6c1d76521904680254c4201fed310904490299d93b4ec194a872a04b982eaebb21a81bafe76a05388686ebfb1a810fecb48052f6d3194a810023a62e03a506b37a16f2fd3a33a200e8c1bcdec1c000b40b5f753219042d882403dd95413000ecb95805285c2380f20eb0f30ecb648043d45bf9d508641f754219042c321b5d6c126400e765504ae8980d00036e1cc14760e443f0e33b847a42b44e490011d09bd0f8bd11843a400edc758044f419c80ec06e0e936a00ba942048a4abd09c3b6e5201067db95219051d42a51942a8f3f20bd06906842f06017e22c0aeb4ca62a043479ebaf76b050d10e8184006447d06a00e00cba97051bce900372e8c12253653ff0b84360b90edb64805c0eca64804546db6d875a072f61da810cb65480404391a50fecb98043b2e5201))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x489c9e4bf08ac8a88b08b404b15324f01853a9426279b6ca94a050a54c681274514c61c2c1181cd3c88814c93c074ef002e841c000fd752042c07d51947f93a53ac06c1bc8a07f08a77214c64152ed85431904ca93a4cb13a8d4ec00261c420126a26d113a14b07d3aebdd6c1647c47e0ca47bc1aea7215281520009b49b83bc9cc8809c889801330a106222e4a200854350525222652664e05252682690633f637912ebfb2281526c8ed75a053843ac9bc9a87f09b888804bb23dd6c1321ca9d75b053812f899ae7b212810e71f8005e94965aa1ce8196a874a04ff8ee8190efc20ac4fa0b50b442f0a53ed16c16d16f1e907d12c3f13384e21655250e92240af248e45cc2d82dc00b81620ba0ed0650ef06612f69d94c864112707512a07c0760fe0ed3538058c3ae99201da65219042594820152a870a044088dc5b48e82d8f9cda8000871050551fc0be005983a058c3ac286d3294a810bd4f64f4ecaf75b042902f92c523d4ca1c6c1b4c853a0400858438c4f81801f02e4c953c81ec00cfa02cc29c2b403f721413600b63bd1f42302a222d00fa03aea4e0132100eba94053ae4ea1ca813b90eb932804cec4e2e7194e810a6532870b047b42a2e7214e81 0x1433000372e0410ef06ffed843907fb61964100d8740046b0037218c100d754505a2205ab0a80a94a64620ec2c7dc5e47d05f11d44b4cd4eed4cc4b85d08e46e41945b03b8b8c6ec3bd94a1c6c1187b832e4ca013becbad73b056a82e8c82010fb0bc062b9d853a040cb9d86b04790ea85c03d05dd8ca1c6c11ba096943dc2e1e0ae1005634755613ae003edc00dc8530421e057368ae82ecaf55e91a8fb40128091a4af10bcae4db190fc007a020a4609fd5c56814e94fd4f402b80b836733d4b300ba42204cf50ea1c6815232ac09431080423a05713af1d5f0aa82bc6014d69321ce815371ba0dca428054e10994c681363795b6d3614e81cbd854a0432d0c201015cd5c87995c53813855c13e87a47a93f07b801cc80414300087205042a084201fed8219040361c80100d73250422a62a94363b90d4c13808d039829c747c001c4526c4f44b5007a6e761d281cb9d84b04dbbfb61c64153d2a02a30c38428bb63dd6c1476008b48d2ebb71681c54d73b0404ee00edc85054a49d47f47f9d5625263b75611b55604b04b153f53d1b81b91ba1bc1bd23f1be4fe54ad06fd7521904035d494122422500d7321048951b489bfb4c86412264be22822122907b) (cond (Nat.blt j 11) 0x56f16f96cd5916f56d41b81b402c0150c8013d016d562118c53a43725920163117274032e59c1014ac4b52e95f56e56dc0008750605897fb614241098b149d8b8698684300a815e56c80c753219044cc61c207416a4e05251274b45775b00002ea59014f43c4958c12f885c74f76d8525277787841886fc18004b65a14f062612426f2705214bd272167c754219045fd1dc031d9541b86c75b045e02fbb73dd6c14752c533d397e99361ce810d88c4ac1b0962a00fedb5050513c13f912705c6e9b1b86405e05d6f93bc73d8a000b8fc87109072e1c424147d0db8738052dd0a6d875a0588d6e6eb61da8100bacbe45817e96e72d94c641c865319056d53997f465ff00394cc04c11c43b934eb0eba42806eb6152815fcedbf75b07b6fddac14e1eb6f75b0485f2cb5320905936d4e81093b08f851a824698701bedbfc8b0436e1920123b483b590a010c5012e3f1cc8641ed8fc7b07b7f1da8165d873a043b5952010045e55a4653871b056844a84b84ec73109052f800f52d38c4b2ebb1da811653fdfec730907fb1c424100fedb707b6bddac1864c73b054cb1c6c15e322eb619281a4dc53a04ddc01f800ba64404894dd52ce93614e81c86f75b043b690a01 0x403b6e14100edb8705aa469d6915802947a829d3ec2fc036e188100eb864053e8bdc03b619012600bd23e64db73a042fbb6ff1ec1000321c4c100d871304031cc44145a805f95ed4dcd981f07e8784aa41f47d53c94f13cc356a2ea0a90a53b51429bb6ff62c16a8012b92bd7e2a771da813c00a13e10eb87380442c8eff71c4241570ebfdc8a040637179a6dc75a057c403b71d410003219541a6dc85a059e98c80633631badc76a059e0cb95b805bf5fe5eafedc71907fb70c6415fe06a57d336854dc3b058880edfdc8a042f803b7210100fedc7040372198167006300cba900441213740c26676662bc5b55f56655ef4e82bf5f106b3685f05b10199d5855887f08bc7813f46ec69c1a41bcac14c07a0fc07a57b802e12b12bc2ae66352f6641e73ef6655ed6661e822e00021c854137b5b414afcabd9261ca811ad6611e43ec6625ea6631e522bb9dc86a041ec1e94f998c6d45ac3f02bea7614e814e147100de4de8df14a52b0aa4d98900654360402194cc1cb865390402594cc15fc00c6533045effb614e4163a5345f8fedc539047b941b2546b5106463000a106ac6c58e5598bfd8dd696eb721681bad875a056d81bc1b801a90ef4c26366342a95a2)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x42ea50e01008843bd1a59661ca816a13ada9c543a054a61c681fedc549042ea54a010646750c194c82011231736b6071001cd9d1000c750507f1d4864100c754505d4b106c100c71010403f21d41c74321907fb710641fedc10907aebf22c1a9d743a049752dc1b05ad7f10c864143ced7fc4b0406ab6a6fedc749050cb1c2c1a9c743a06a7710e81f74321907b73dd2c1011bc01d0c80146f47163b008743504026151814720984328058e4580037261416680dc8768043729520100cb87704032e95c1cb73219041fd9d8ff883663363613336e85b46e94744fa4fb6ea6640c3888f839c3a41b41a44c908aa7714e8163a00254c82016e96a80766a6764c32b056ebb70c8241865dc3b0400611b30a13fd3fe2264201322275ad53032d64036ea14166a30cdd8c58c99c19b18f2a77216810d9b19c4606cb9dc54a04dc02fc6a8000c751505d4b0c6c106e00031c414100c73050550b1c6c163a5e8002c0b66301adc6d56c95b8df42cc8c47c87e2e1b5d6c10b353257206500c865105adc26741b62f77d8bc600191aecdc43ec26190a010eb864804362c5a86b71bdd6c1612f0503fb7196410ae63e061532c70b0590b1c6c10f7badc64a051b006b45f9 0x11829a5aa10e810b910064385da45b1ecbfb61d241ba8c74b043810ca1c2c10a10da84380437210e0195a843a042fe10b1c2c166700f7545042f9bca9b710e8125cb1ec65aa10a8166a0ed962804ef03b698a016f162a841a061531c6c1841c70b04195042010058d8d98d1bddcddcc58a9ccc201bc9bd1c9d89dbe450af0b10b3001a92a3f21d06411aa0702b00b10dc853807217dd2c101007807623d00dc8760485dbcd04524c289407124186a761d28125428000c9750045dd3cc1e4032551c1246ddccb106c15c1ef250c86413f91b607b07c06606b4a9a9d873a05aa94dc1b041bdbacd329410a0721d0424101c8d2adc9419c3d84a5906d006532404fcc26bf7266e06e206f4ea0700716e7073401d01d41e02801dc1d81e9cb41e41ed2d400ba9518041a49ca97109061c7042c1871c40b050ca5c6c1070fedc40905e39d529741a041b21d3706c15c043f432710b050fd500953110456bba93dc1b06a771ce81068732c10b040329710a06a5f106c1a97dc1b0418818ea5f712c1874c10b04ca5d0281004dd4c9d06c16eeca97419042ea54e01539872a054e5d0a81872dc1b0721d0864160261d0e01872c10b05d0f042c1439720a06a771d281) (cond (Nat.blt j 15) 0x6a721d2810e1168f87410905d07202c1edcf87b04371d0e01018e9200ed9850559c50dde72ea1ca4107707c5c48c3f01f92bc4c04f4307b13e73507d7be7e007665a77477543f7e11e413a6c29dc0a96a90a80a20a60a501de018317bd7bf004a84a44b84b43e9c07500036ea40100dba9204036a6141da9721905b46f202d92a06edc750904031d40c16acfedc509041828b96dc5b05dd9ddc2c406b36b17757760b076ccba871904a0f87760fa12b00de039888decddd85dc913c77503fb61524100dc8560437150e01347e10a01e9c8fb67f22c10cf07d13f52cc85321905fd86fc376f009763062067329870a04cc43981a036a14e010770f967c0647a97c3b658e01009632605ced099ea06ae1531c2c106d326540a041b99b81b69b614e8106a06901cf1fd59d9e8c056707f0065320051c020ed0740ec0f10f00bd61ce9fcd9d1e8406f5669280372a48106f1317a1da9521904032151410f6009532007210c864185c743a05cf6a7610e810f6ed8f74b040282f836ea56010eda958042e8a6681ebfeda849041f002a610c10087430042b94a6106813defc8410904c9d042810077220d9632804372d73a00dba8305985672701ef5c8f2ea1d241 0x11bf060957c12243a802d8c901283a801a84b817537721d064147c062905ec5dd8e61ca8153a872a075d0c86411b91730b63208072175d2c1a95d74b04908d9438978d80e17fc001872061bdffc18a0b6ca53a06db214e813b2d85321904f859f8183d6a0060f8e84186002eb21ce815ae2ff061ed2d51fd86c5a96b56c99f8cfc186d5b8061a801d040c17f90fb0b9543806552a06c100186866e1f30dc643805c1760983208049dcfcc5889f8b0720730740750afa96dc5b076a5d06410777ec7ed1836d695e162a97c81b04301a84494313d060ac5814ca5c6c116016113816317a0fa165169167003e08accccb856c46c5fa800746666fb5b067e22a7e9a9dc83a060cb1c6c10060710ba663432871b04df84f99e81e83c05c85fdcb82f6e171d2c10f00608436e14e012a70b8061ed2a5bd4c99506812230e601edc187007c0604e57be7eb7fe7f8feda8190598dfe402a604c15720da543806e7694e81532981b0437294e01ca54219042e4c820112d5a05703220e37f195a874a042e550a0100010c80c1443721ce01631fedc84907fb720241fedc81904186000c98030590b202c17b9432980b052e1596a721ce81a97c84b044a92e04c1eb03baa53206c1)))) (cond (Nat.blt j 24) (cond (Nat.blt j 20) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x11bd1b722c062a09985d4ca6042810ba743807fb610641fed810906a5f612c1a74d81b047900063e199018f56ef063b42b831fa0ea0f81e62250eca9580598888800087437040361d1410c8841875da954190418751a21ee1c0168fec841904663f722a9c843a0772a5d241dca94190418771b91aed874109040fd8741907f6104241162013b018f400dc875050e61ca811f00705bc1ee57c67306c67206b0639c18e40631e900c874507f721d24100c8743041b04f3721042410c21f01ee13914678700186306190186606194186b1c0632629841a0721f506c100a9841059ba8ed4b0400a62108058bca21bb0032a588100eca8507fb21d241483fb25a016aefed4319051c9ed85a04739400f9b2a750ec13ac1875ac356b8f8418a2204003b729a010628818a0b9ec75a04187e1b21750ec1fed432907f50c86411fb1ff52c13ba029b214a81b9ec85a0614b506c1c87ed4b07fb5042410101e8173333499b01a86c17d94aa1c6811b15f806094a060981831062cadb294a81b6c852a06db210e81dc8f74b0426b13b2061c4186f5f7061b97f43017e9ab97f214b5c6c100dbc3f57b41885fc18261e00eb0ec012e85dd6d45e861198c5e45f97b01857b41b87 0x1b97d84b041e09801edd06a02c1b94d81b048cc0cb9da4b05ad54ae506810b9743806506a02c1974a81b04794026e2a22af27e1ed0edc748047c818a6068497e018f1064c4798192b064bffb6a02411347766c183c064b04d5c972a81b0590aa06c11346d0ca606c15fa542a81b057ecb6a7065d0a438cbd875a050d432d50a010cb943806d761d2816a60edb538043b6d4a0153b972a054ae5c68126c6a122c01ab49a0fb49a8193212f0f30003721c41280065c818b816e00ba87505e9d185aa43fb2e9c42410659c6d9fec183400b9634042e590e010fe127964a71b055061c2c1326410a0405be5bf062e018b9063e06b418f20639003b72901063d43efb6bdd2c10608818f2533167422432a81b055dc8e19fda82e7690e81cada43a05788ef5a86db28ca81237064e88e72e7616c10fd0e1004d8036a5d41104f44c0699ddeea361ec17e343023122a064dc19360ac5fd5bd0b36b42333b67eb2357ee0b65b4062bc2f99e418ba73dba8ed7b059ec2d018f66a40a6063d42a80064f96c82ea58e015b2337062b018ad0ba64380418b60ab0f9703b21ce016645a2064c41cd9954d772ea124100a98030590aa02c10eb1740fc5b32275b5242932eb61ec1664) (cond (Nat.blt j 19) 0x1067911649532a07fb6e1e416b4315cc184000d8764040361d50154d873a043d4036a1cc100da871056c0036ea50100da86404036a15810da8548048d0036e158100db8660436e55201061a54d4d063ec4068b490db96480419ee3e900cb95505a95591a6d23d4711898019769ce81cba65390518fb7f2da81edfba6a0418f34d0f4096d875a04901dfaea31d6c17733f8003b5506010da54180436d506011b2e950e4118e4342801bb7f2e68124ee19d54d0a2c36d50a01edfcb5a04bb54c73b04942f14006282e5b216c12edfc8541906ea3f1ec11f40ed964804ec19b54b03b550a010da542807b7ee9681cba5419040064cc02a1cd012f801d50c8641764321904010c84c10043215041950c20100654340425950e010a65438042d950e010c654380426150e01cba8549044f81f5b2232ed0b20649419be1ae00974300419bc632064ac196b00da96404dcc890aac02a590410658c1cda16d1f600dca630419ad942a81b04196316c687d4032a58016e106586e761ce816320668419ad13563406689b0a10a3089f0316d2ad0018ff135064848b49e4b00aa89e87cc5ac28832d4ca01cbad84b06d7610e816d4ae90681feda4190470cb97680509c32e50a01 0x40068a41a6817c67b7ffa94d73b040371c4c1064950801ab23f906aa52dc1a320002195001543871b056a802190dc15be532061bc19780dca01ab3068881a237ed4732f7064dc5d9fc1cc0196e7716755ef069881a3500da95504fcd0062e41aa956f01d00edcb4059f41aa70edcb58041ab92f3064cc196a76da96c73b042e819bb4d78018ac171670fed721905fcea5b5cec100dc7230418bd06a1802ea5441266069ad7981a63727679b64c72b056c83fad92011edbb6968102e7b71681b9eda5a0558e9535cec1a52d71b0436ef67194a532a056a81a3a016f1bc6e7150a810ca54280419a8641a37069f64a94c681765566003ae592010d0ec3ad50a016f75b6001a310eb962804187696a532a0403ae9501062e00fedc98904187b0dc9328043725520100cb9570532600ed95280491fb71cc2414a900c73030418f2fedc309041a7779088fac19403b6150154db73a050ac1f5ba169c0067b01d8037214814003002e54901066c980b92108054e61c68100c95310657720e812a70639dce10b418fe721067cc79c3b6a4a017b8831c70b064aa0c681008fd1e91e419e106bb6dc85a0450db9528047e7fb6e62415785e86b964b952a040066eae571cec1)) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x1067c404f57236716274fa4fb066a1c999c992a14e81009652405ca027676e9764599f418a5064ac192c065f818f81bd4bc06be018605b606bf8191bbd58d0cd3e9b9c1a756ed676001834060dd50659dd9019ec06bd027b7533065f4a53506c8c453147747601ac48063fc346773b0db6428054fd4a01aff06c84076752d6b00e006c80197a46806a992a559a1971c6c142a851a0425944201851c70b040062a8edc7a041afa11d85181aa99b01a6a069ac3b729201067997c51e10f51dd4fe90b1c6c1010f1cc1aa14d51a03b721a0156e6245a86ac0678c1ae80678bae3f5ec16a87ab6a96aa001aec06abc19615419fa00a8540042f419a40eda548047069c4196c069cde98373d1ad06ba01a38069dc1822192a018e61ab06095d941aa0779060b81823663352060992a90c44a9dc54a0568c19354e77ef06af81a625bb0019af06c067bd7e019341a9777065d418f894a853a0652a18e815ef563066a58e61c6810c0068c42cc19ab0ba02e171cec10db8548042a41ae9069a8196311cf1cb1ab91fc1abf065497c4689a8418255097818f17e52a14a81852c71b04193a06391aa819ea5e6069d807f76377fa1019a50679819e55680b9420805691098c4281 0x17ba5a15a40fd642805ef400638018e156a2db819d9b855ad9941c429c1a286f87b67b5066fdee1c90206dd44d55f16881d5ef00067b81afa4fd4be4b0a6dc53a06eb715281064a56cd6e00299088107442a631a05edc1d43b219201863c71b041c02618ca01326510a040062d418a90a20a312b06dac19e506bc53d13b614f1c6c10a472296a852a0652e14a8176c7ab102994ca015e9060c81a610fd7a05e9935cec13b0001a39068e81b637ac06bec19ad066c0a583ed501bc5f062b802194dc15418ae062bee1b1cec1b96c73b05bc01e019e336007906ce9d944855dc1a3506d840150c441066e8f06b09e8dc95e8160018707fc6b0061cdcfc80668c1ec3ae50a0100b942405094c42816fdb9eda6a043b18c61c2c16f2064e41e41af00ef73392a631a04006885bcc1b296e85b6061d81b2000dc85505dfb720c42417ebdc5421905f147bae9b152c10eba628040063d8192f06ae019a51c1b30061c16c01ae80e8065f58aa0c6810dca6280407e353f066a55801b2f0ed85480528a176dce810018776e7063066b81901b250ec06881a9938c06ee499c9efd991b9819ad06c9019f1067cc4064c803ae990194a652a041a230018fc1e106bf1b82e7b71a81) (cond (Nat.blt j 23) 0x419c1be8214f2576dce8100193206985efe56a0ca8106dec1a301c03fb714106787fb2a1e41d9eca6a043b65520195dc73a045d15a4d88006eb41ae217d00dca83043ae55201069b9b9428c9d819bc775012998a85f403661c010e80609decb8543905a9802e195416ba0c1ba712006e981bb9068cc186d6f2068ec1aab06ec9bac1a7f7fc77e06a85fe54a82bc03aea04100197b066d1506488192306cbd4ed3b85955b856e906aa41a3906bc46d90801a3a96b542a046e06dc6f95371ce8154dc83a054f4cd8006099fd80150840156820fb01b31068b14d55d01a6372c00edb94054e819b900eda640652e94a811b6a52c71b041a365e296dca5a04cbc1ba665dc83a04006eac192c16b121068cc5d8036e19010678b2e0c8641069c0036e948154db83a04306e825b6e16811a4001a6b65db83a045dd6e00060dd6cc4b019fd5b4ed9fc7b044b01ba24f052d4f686db85a044b04b53cc6a56d5acd976dce817f306de54da5b6dd6811a6002615060106a8c2ac59c3aa15201068ec1a2d068a82ad906da9eb1c901960065e403b729c16f400dca520419ed4a718182e5aa06c067d16ac18e40ac06de81b53a15a5b972d4c86417b957f00d8651055b75bf1d681 0x4192eb6d542a075539cec1001aeb3c372a4a0100b9624046fc7d8006ea48ad1fc7f836e58a01066d48c878c9941a7b26300dba54040062b41ae3061f1fa41b6607f06cf01b6c0dba61804f96dba5a041b78cba521906e971d2c1069d7b71c424100a5420040294c80196a542a041b660dba32804183c06ba2e8f1c6c12d8a90c68100a631105bd05e0258c420196a543a04006a851ac36590a0146c0709819a3066985d15063bf67b2d681d9eca5a05bb88c69531cec1079069941832069998a94c6810018e0ec73219058ec1aa5ba8ec7b041b6f3f506bdc1b2eeb8fc7b076a3b1ec10da8638047bc36a14a011f042367b068edc9cb0065326053c83594ca0106ff4187896da85a053b72e148641069c50ef5bae1681d9eb85a050ec3fb59201065c593654a81065cc18710d9542805cbc0069a47b9306bbb67ae9a8172d0fed94804183d94da82a040226224065a81b353eb3be43400ba873049f81a24ecba87907f2ea1e41066eaea32dec1065a5aec19230098744072e9cc241520cb7543904196906ce53e72ea10e41541864085210805ca8014c84417ed4b60085324040254c9810965318041be30d96548042a00365d90163e95a632a043061f17e01a62))) (cond (Nat.blt j 28) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x767b2da810e194dc73a06536e8a8107dba2c71b04006306eeee7729a8106c801c6b062b818af0ee062c1fc01ac1af5723065e41af7b4d652a040062c018b27b4532a71b05df802150dc14370654318041a222e52e600a543004010c84417c1ba8063d4706eb81a37141ba906ca01c25073125aa14e81063e01bf406ffc19bd070c6a7214e81066fde1e606000cd01b6643b432338337001bef2714e70db963804006caa5ae14e8106e80182f4a606eb018ab06e8b6e3b1ec106ec436e90e010dba5380436e98e016beba4c71b041998ca9c6c162a541a0418ae32c4ec32a410a06eb214e810670019e7137068bd5a81e81c764ff0065322041b76063c1598b05421080418ee062f818602ac0054324058c01c7006bf92841b2106df87c01ab2101afc062d4182206dfc2e01b7506ac5c06d00d9642075bb2968107a009943ee5920123d00fba94041b7006bbcb0fedb48041beb6419381039c1c3ab4da52a0407a4062e52070b41b7206cb41c673c1b6d06bb01be95edb7296811819e3e74321904fd12ac18bb06edc1be2066801bf43600668f6179d2c1dc8e74b06db614a812261a7006bdf064a8192b72b06a906062dc1bb3065f2ea3f9ec1bafed5a04197d 0x100790182777b073fdcf01bfa06dc5af41cbcedc85390418fe073d82068d81c018ea001a382601e87ed1e92b50bf1eb1ec001d2406a913b81b3a00fdcb4041c2606ce83ec02a54c41136060f1dbc5069ac0294c8812a0525783a4192406fe01ba206fe818a806db81c2c070adcec1baf64a532a043cc3a41baf06d9def81c2c42a310a0407f4063ec18687fe061c07e48bc1b66070a4193d064f81b6706fdc18f60658018ac06cc830e27383f500dc7640480658c51fc181d2006780702e971c6c1739318f41828dc6e75b0464450658037190a011f8dbfe76a041cfb066ef1939cec101c881bea185000190c80176863e0db86380481f21b9d6c1dbfec8a04006ac01c81bfc0b818ca944281651870b04062f7fa061fc37218e011c7b4842a651a041b7a06fdc017d00a6322042c41aeeb194e817b7061e89864c53b045e58ac5dd8c41bf3daec64a041b750da4328040068b48e41cbc1fa06499be41bb700a6533047e90a94c68106bdb6e3f9ec106fb76bb21a810668c1aa006ccc0220463301a2806217c2f206cadccc1a332ed072d83d42595020106ebc1a357ef0648018a2063f4806ee01a3e233062dc1af5062d81af400dba64055288428106e881ba1) (cond (Nat.blt j 27) 0x1ec85319041a35013f81cfd066cc1caa061d40060bc1a79061a41a7c072a41c2906eb01d39060bafdc8a041bb900e8732041a2a067cf73f9d681dbafe8b041cbf06ee99f04a5a8c0072814d94a55fc5b4fa81b7016e06ca0182a069c80261c9016231703ea074b81caa0982108041b75cba8219044d41aab00c763504031d0d4173357e0a10985408041c633760098540049a8c983ea1520136a06acea3fb5e81662ed7540904b074c41cf426e06e998841c3406ecc19ad072c03f81af8107dc183a7ae06bac1bf426d0c1a6a062a42074a81d29275074b01d2e070e5eec9d9fe001ef41ee81c38074b41bf7074ac1c7f06ea83b819fc0019aa065e818fc6ed074b41bbb06ef01bbe070ecab4384006a8019340819a9065e5bb01976074b09a01bba06ef40069981a6926706de41c340749802e5918106fcccb6dc84a04197e071ea10b1c6c1069883a01cb60699419f6b6d842a076139cec100197b06fb81bbd341c2a06ea42f01c340f4edc7219040372d081065a01e41c26b96c72b0419301c1a76064a9dac3068f41a6023e06dc01cfd06fd4451b8ee771928106667667000196d063bc196a063c88f0182c064977239d6c1072b5b80192f862c71b06d3618a81 0x41d6f069901d7c075f81a65069f0006c8418a300985300419b4064859c01b283ed3ee6721c1da2075e419a7068e9583b61d0641632981b059d459459b1b614e810c63208040318c90106aa41a61068ec1ae1001d6e075ac6623062f4306afcd0db93280407c906ab81aad075881d25068981d205230689fb6ea0641068a54f9081acffa1d06413fd068a4000ca850056cc1b66073f135470087411044074801d25ec8541907b21042415f500192a068c019ab069f93e93b93c57d05ed854190400087415041ab37f866453406ad84d13e13a04d41cf8b6d853a041cf9001ca73ba0087541040261508100985440402a15081007542105dbc18ec063b4eac1af46a4067ac1d6f067a41cbc067b019ed067fc1d3a074dcc06b981a74281aad06ab01ab006abcab81be00d94328041a79075b2e729528100d9544041c41b354c1cebca9e75b0446b70c1ced6b0b9dc84a041cee4c1981a3b067068001c7b073c41cf2073cc1866004e81cae06fac1be4073c367b1d681073c5ebc0061c019fd066f418f767d073abb21c4241073b80289edc8719041be306f895a8b00ea732041a33072c019fc00fea7504b0fea968041ce8a9ec75a041cec00fec750419f5060e01a35)) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x1077f41b7f075a402150cc172f069e41ba1075a43842dc2e81af306c841d7906b9c1d6a075ef2150c641e854319041d7dca9e85b041d2b076841da20768ffb21c6410018eb7b906ccc193606cd018790649596a1ca8106cd81ab36f0069dd5a14fdbb5bbc1d63075941d64072b802e5d501069077801dbd076d8e06dd01d61365ed85439041ae006afc6e08141d26075e06e46d49d54ec3b041d761a14b0c6c1063b3fb0c4241001d79dbae75b07b2150e4179ef46004069c8306b80006ee06c41abf1b2edc5439041abcbafdc5a07723f9ec10109d5e55075d426dad869831a8075a94d01d6c06ed00075902b81d6a07598800e754504691ad17fc1c4862a246075a81d6fdb9ec7b0721790ec1ec7521907f90c864107194b005199a472091a206ae4a2cc001d6207607590c6ae5f906bd87ec4b0588fb10c8641b6dc43a07b7104241664852c41b0614f106c1b6dc73a045e81ab1dc7fe4b0761790ec1fe431090406b71736b317406e1762fc001ce6074f13074f43801fae7210e8100ec873041a6cfe75219043074b81d30067074ed39bb23dd2c167e6bf03b721d2414fb67c6bd001da6066a01d7d075f31b694a81068fc1a3eed75219041d240748c1d75 0x107194372d8e015fa077f002e98c81edba809043dc1b98caa06c162c6b527e4fb06bd9da018ddb9cf9add8bfb721064176e301b6b72e06db1d8831530f35637343ae5f206c101706bed8077c58efb2a5c64107799cc401dad1c9d3bffa104241a97e84b076e7a12c1dbea95a054ee506815804ea0ec4e806bd0006de0021c40c1edc810904463306ba81de61c1af006c8d1dcae87b041af0453d6d729ce8148077753c236eba1ec1314cc36e5da010db943804382e5f212c1b94c81b05bacca5d06814b7001af900fec85041ae50feca68041dba624eca941905d076bdbc5b9ba1d04241036fa1d68106b8436d4ca014e5b5c843a04372d4a01001da006cfd7c56d81da1076c9d99ab9be92b1880329d0e01dcaf87b040076b5d9c1daf18063606de9ca43067801db3076e03cfb20c424106c98006b901b246e706c95bec3c41d02981bc1927671fec41090403f10dc8528041dae076cc2afb6ea12410780e5ec872190515bf668007510105252d06aa1be87076bc1daa5a90b9510804495a841a056a2a57212c167f0ab01bf1bb19956f5bf5af5991bc59cfb21d06410a9666003ac1dabfe85219072a79d2c1eca97490461bc6f76ec6b50a0001b7c72f06df41a79) (cond (Nat.blt j 31) 0x1065941b300749c1966079f81b2107a801b2f065a819a7a4c853a0419e9065a01b6706d8c1b3006cb00074e418291ee087d81e62077ac6f0706de8aac1924060c4182b001ee3076e81afe06cb0007b95abc1df0077c478c1de8076a01dbebac654a041ca4060a81cf81bb14ae41d73069c8880206ca819213e31ec2251ed066cc1ba707b9c7b800609c7b81a75063f47f8182d0018bd066f818be06ab9fac1c65060dc5c0a9ae771da810799c1de5077901e3c07b841dec1f1076e818fb073d76bb1da810002ea598107ad41e73074a81eb406ca15e01eb3078881e240098630041eb1079815e04f04982e4021cc581501ea7071b81e7e06ab15e59954cc4a01b2d06cbcf098742805dec306d901b3ec6d874a053c41b264e8001ba206e8fb614c641cbad85b04806ad198c1bb10085323041bad771ed83219041b231235ff665cb6d83b053889931b694e81071a02e950e01626da5e74b041c69079d01e6d003194ca0177b73b070801afb0708c1ded070981b31077b807b30075431053901b3006cc41b360f85780f506dd801d50441765077d81b766f9079894ea10681ed84109040079981e6307f4b74bf06d06c00edc83044e01ba706b96e721ce81078e81afe (cond (Nat.blt j 32) 0x107bf8183607af418ab07aefb1d88641060d802e9d9010758eebfb1e81fec3209076ebb1ec1d65ec3b04ab09b00063b41afc069a419ff063c81a711a777108aac1e231f27c7d4b8c0401e794419ed079e800819f906e981ae906af01826078846ac1e78001be50e8068e8ffccbbb619464106bc1007ae0f1ab079a8207bcc18e906be018ee069b4900187fc765319040681b6307bb819eb073bc25950601077a14ac02595081077a0015084410639c1bb1069901a65523078cc1c6c0768818e8063a41af40699c1e34068b0c06ef819bb068cca07ac891a5079901d3d074f8307bd41c756bf078801db5077e01dee06cd41e77074a41bec06be9607bb418a42ea063d41de807bcc1dbb236ec65319043bc1ef700187807bac1bea06ccc1ab806c801db3069ac1aed075e41e7617b06be0427f077ded3618e81062a3218c8641001e6bdb9e76b043a83f6e5201079a80079f81e7f06c8c1ea206ca01ea406cac1ee506cb41be4001eb706ae41aba06af01cf706aff72e1c64106af01be607b8c1be706b980241bfb06fe819fb06ff41daa074b4207ad41ab7071f01dae06af41a7106c881ea806bf01aef001ea614306ad47801eb9072a41b2206c8c1c7f065901ded 0x40000000f04000007c1000005f0400001bc1000007f04000027c100000af04000033c100000df04261d8a01098763804261d92010987658040261d8810098764042a61da010b98768043261da010d987680426195201098750804261d4601098752804261d4e010987548040261d481009875404261cc201098731804261cca010098732040261cd0100cba8304032ea1410ba9768072ea1964100732110402a1d801071bd49cce47b81e6e00a8732054f192b506e881b7206bd01b382a256006df41b6f2a007c901a67077c01ca4079b81f2506aa01cb006ca81ca707c981a2307acc1e6f07c9c1d275019f6063901c3e06bcc1a6906ccc1a6a06cdc197d2c307bec1afd06bf81aff06c841b3a06f8c1bb406c93b5d90a4107c9c1df306c881b2c07b901b3e06d801ef2001eeb06da41b646252f214407c981ee507b8c1d6cfe76219044dc70fdcb48045069c8006ca01a2b069f48881a37745f002b6078b87f49d81a70081f2206c9c1a2a220001ee0edc6539041ebdbafdc6a041d66131075a01bea001e75075ac1ca9076b08))))))

theorem ok : empty (outer blk 33 700 34 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H4]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 33 700 34 CC8.ok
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
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v2219, v3021]
      cases h 8 10 11 <;> cases h 11 12 13 <;> decide
    · revert x12
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2219]
      cases h 8 10 11 <;> decide
    · revert x13
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2748]
      cases h 10 11 12 <;> decide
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
