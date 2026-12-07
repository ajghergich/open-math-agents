import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1

-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1.H3: part 3 of the decision list in reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1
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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,true)],[(2475,true)],[(1400,true)],[(291,false),(632,false)],[(291,false)],[(888,true)],[(2219,false),(3021,false)],[(2219,false)],[(2748,true)]]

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
  (cond (Nat.blt j 16) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x43fb6a6010a400eda8507b6a1c241d86e73b0429019100651c1998653b70b0418836e15201702affae142410372a1c24107f2ee194c241d86530905f06d481a00854b73b061535cec100b865504036195410770c9654804025951010965328042590ca01583b6e16010db876804036e1901c9db86a0402e1c0c10db654806d979cec12c1d81e47551cadb86a04285765db73a05ba65b73b043b59520106dedfba6a0400a3dceb86a05972dce810dc654804006600eba650592a1ce810cba64804000dba8104a1184520fedc9805adcbe76b040076fed8709043b72a60100da873072b61da811c329952010003b6e141cbed86a05b415b65d73b0596a1ce8100dba65042e9952010084d96e1ce8194a873a0490c94318072ffb5a81c9d654a07b594c24101148032e19010fedb680432d95201db6530904096a875a059661ce81dba870907aea1c241fba87090402ea1c41a87b70b043194ca010edba98043faea601dcb870907b6e1c241feb8709065b2e168196db85a071b6e168128372552010c953280773aea6810fedc6807b7eea681fedb709043b65520195db73a040c9db85a043b725a01000003f07b72dc2410fed96806572dce81d9eb85a043654ca01 0x42df71b9d6c10be0cb83280769b9d6c100ba8370460600dc9618043f718601171dcfeb9a07aebdcec10028c5a45e03882a940b30b4590854c2c106e0da64180555c01210edc738042ac3298ca01068541f81fe5b2a168196cba5a040372dc4100edc94072a35cec1588604e9eba4d73b06e975cec10f10cba428065b2e928142a531a059294ca811c000dba85044e04c82c04fc26150a010a10777542109050594c2810964218043299060164a832a04000c9612043b718601c6db75a052feda8790403b6a5010ed9618047125edbf73b07fb6e1e41130129321b70b041a25b6cca81216530a04e02ea35cec1ba6d73b0402a0c9012432e98a012402a18801621870b04006a0b4123631b6a1681da8e73b0652a0ca8196a832a0432588601216430a059261ce810c9642804d76421090432508601000150c0c1650e61c28191a870a058c61c2c1543870b0594e1c2c10b50d943180438d606a0a65328040325910100d9644041a25b2dd681c96d75b065b6dd68100643030590e1c2c100a8640041dae9b5d6c10bc2214edc2c1a63b70b0432e152010ca631807b72e1e41ca6d75b041d800e90e20710110ca85480436a1520196a854a056281c40372a4810e306d) (cond (Nat.blt j 3) 0x11e01b100021d41811360fe287846da5aa1d28116a0d96548045ada16c0650661af1aa0da65480441a61731a81aa1a51a21b6706d403b699411ba1371ac38036e59c1007d86837279dac11b700dca90045b46b44cc5dc1c878879401bd1bb1be87a530a04780a1e31e91f30dc9608043f4589c1700246a142810f091a430a0531287461ee00edcb5045df6e79cec11ae00dba90044a821b51b31b612c1b91271bc1361381af16a13c006bc913b7151a3745846e05a46ec0176786144e950c36a1ce011c5f45cde1787c01ae1b01b212e1b400ca864047805d858458858c59001aa1a912c130120005b46f021351b01a90640bb125123006a4e1321391c5f552a1ce811770c94308043f29520117017dcafed6a075979cec10069c6906b46a80619870a042fcc861c2c1531870b0432e586011a25c01950d8117d865b73b061975cec10bc0b209654180425950a0191a530a05d541870b041c402a150010eb0ec0cba54804196e979cec117b00dba92045ec713aca5d73b041803b2952010a406d0ab13112713bcaed86a044936179cec1074c9d854a044c401a70be0e62832e1920107eeb8f73b059061c2c1066daeb86a04f003cc2ac5baa5b5d6c1b96e75b04d1a0 0x407401884041006210304019040410065406044076009640404025941011ad2341bb002d82dc1887805e02d94ca0123a2330eecb6d75b048dce1fa7c6943f0329902010c4ed026b2391a91371b70bc26a0c9541804000cb960045d43e570fd16312b009621404365886010e962080571211b216c13196ed85a043908cbb63dcec121a430a06eb60ca810cba2180402601770e217f0e30e40ea00dc96004325882010c96408048fc4dc5eaea39cec11a70ac22a0d95418042dc8fc006b009610104025840c10cb960805b07e07f286a058088c7f02de5ae1d6810b70c8d85b42e05d42e42e83803e82f02f7727ae2c10bd0b1007845b038c60f71601610e400dcb730439839c3f03b83f888049032e986011b80f40c4e02c58690c281003b45b43b83c001b822712516e12613213516f1ea0a80a7001e07d01e41e84d44ac5f41ec1f02e43b81f81fc5a45a828061f8106ec38849c3c04b86d06a86f86a0a210694c2810e31fac9dba4a043dc6d405c58981600a5183fae1a010106a1c2811bd0cba418046dcf0c6d059489c6c45987a4294782e179cec113d13b005fee175cec1139cb8d73b0692e0ca8164b832a0432908601cadb64a072b6152811b2076)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x11be95cb32a04000dca9404b9bb72a1e410b30ca83280402ec27922417b187e46ec6bcae4025885811b51b696a852a047901add17e2e32252e52352e82e00c9521804b96576cca812e21b4005e8b983b6486011f21761770b400dca83045e46b06fc0365890130ac46806d4036e95411790e0269b54d73b04ad19294c6811a3cb8ed7b04259042010b0fed7109065b2d5281175229cbed85a06e935c6c107800a4210041e41e801a31a42b32ac1a52241ec0aa1a717b0ca6218043b699201a6db32a0400b965480488c8908945d03fc4806ec92b4261188c09900299508122d1250ca83b6fddac117d22a26b0059c99c8694c28126407027206f26306d008d45c4f17fba8f73b04f27b22c345e08ad976cca812281792a7009239235c9da86a044a65d73b048983fb69a0122f1a116b008e02c329b5cec194a632a0469898c3a42bc9887949a02f08e8036e59410372f9cec122d0af2650b01fc23c1e21ba126147fc622909652180592a14a81521870b0402360a72230fd26d0fb0196a0ca811f9062dceba6a049a87f83e1972cca811fa167001fc6d01fa5a94c2810b12790ad2230ae23b0af0b01b82612641ba27027a1b526e27c1e40095304048f002594181 0x4f00584ad48e4defb72dd241edcb71904ea02ea14adc6c100b874306596dc6c10da85280652a14a810b90987438049e425084201096210804039d0d41da8e74b0772f9d2c1301dc26150e01432b71b06152dc6c100b85450419504201326541a06106dc2c1358aa10681a6cb43a0437298a0101d50c86412bb2ad2e23a14edc6c106164a853a054cadc6c107700da644069b2d4e810da4328043698ca01a4cb53a04c99442810dca42806146dc2c142a851a0400653108050994c681831b70b0436990a0162a831a06992dcec12300000c840c1753210905d8c84241a73210906dcc84241c732109075cc84241e73210907dcc84241a9321090401c840c1000002f042614ca0109863280432e9ce0100b753504035d4d4100e753504039d8d4100f76350432e4ca0106543280401d0c881a85b73b06a1adcec10085431055261ce81754310904021d0d41a84b73b042a4010840c100431010428c8661c28116216306700a965104afc5e8b80b90b98f2390ec17e12e07823117c17ddb8e73b04a2ee148946a4bacbe8c26422c1e52350ea1e71f11bb0da62180437299201a6cb32a0400b70dc962804372592012f5287b48c01d02e08f8b845bcbdcbc036548601) (cond (Nat.blt j 7) 0x4e8003258901ca8d74b07b6ea1e41edb710904b84df43248420192a851a04c06894a853a04194d00a6321043903cccb3b61442411801950c010bd0da643804a9a992dc6c1326410a0400e40085435043250ca012aa000194c8011213fb0c9632804a9b1b6e9681639871a065aa10e81008432304496952dcec110d98a88c9c325082010e8426310a049bc00086540055543871b0590a1c6c10da542804c836979cec12fe92a531a04190c42012670002a14d011e228facfa403fb6d012f32312f423233b0372f9d6c13a433112b27d2270dc932804ce09f41c437258e0112512600dc962065aa14e8112d2f0333649872a04fdc0214c8c11b92ec064210804f849bc50ee0f333e3e83f73f80d9542804fd550a1c6c106b00b871304000843210436a10a0100ba84506e90c82417c372a16010eca85804c0dc95280563edd9eb75a0767aa16813eaea8f73b0418214ad06c100feca507fadc42410fec968048c9e743a0418003add1c11ca200529871a06ea1c4241a87b41b050c9c42c16aea1d0641327410a06ea104241feb4109054a610681d98eb4b04095ca73a0657290e81edca7490772b9d2c196a743a05102a32dce81146a8b743a0523aa32d0e81 0x147a1b6372478eb8f75b05384000f7535042808f825950e0146046109653180402594d0117f460d753209040214c8410f9532710b040258c98117d0fed7580432a14a011661670ec0af0087105045a51b7b5cc86411670b60614257d1bc3b51c12a0609864280469c1a2192dcec136864b873a06d939cec13f9264365002fc72e9a6b875a06e9b9d6c13f64ad3620cb852804ce4ceb72bae2c11e7a6cb75a044d92f5216c036badda8133e0ca65380772b9dac10fdca98048332fdcb8790772ffa2c147fe86f75b050aa1c681dae864a04da45a692e1ce8102e1b9d6c100eba85051f3adbdd6c10ec161642b71b06196dc6c1daeb64a050a994681160164162001db276992812c02bc00db98504886e1b5d6c1b64d73b0440a1a9d864a04bf48cbfed8a040a9d642a0432d90a010d0e802a63bdd64e73b0761b9d6c1c9d864a041e190e1c6c10fd64280727590a8109431080403f6190168014c40c1fd85109059005e50dd9661ca8143b0652108041d8ff4fe51a01cc3ea0ca011a300a832204d9cda036a0ca01a8fed7a0772a1d241dca8719072a36dec10ea0cb9628075d79cec1098742804261c4201659871a06e5b5d6c12e3370ed74219043fb6e601))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x107c1e84e81601f30986438044c42e93a85a13ad48c29cda42891e0f90ef02902cc2949ac2986ed58a996dc6c11f0008c52c11a0bc80194c901005432605488ca0f84bc48f0036a180123f0fed8680424e42691624721b33be009b09ad4c84f49b83b50cd0d186c00065426041d03a512330690a65438042d950e010c65438046ec4b13e8ee4ba53fcb1270d1889984a14b44ad0b3b6a1d2411b81b41b7012f04e91a8ed832e10e011aa00ba847044908f84ec59c49c9a10ad4ccbd86953fc5a05d05a85fd4d85b05ac35351ac16e1701781b1179a87eb4b045e45ec0eb8f74b07fae1d241f743219046b000601380610642621360e40e90eb092d08e04c918868ceb8023c4370e24280fd0ee964b71b046d03d8de402281b90098546042610ca01229292cd2bd3f84a43aa0ca012390b83fe3ff0b900eda870432e8ca010bc104c0014c854160b0e9702d90ca010f11b407a007c91c4de1396e5b616c142c0b60bf0e0dbae73b0438c3bc01244a70a0191b9099388e8539c8b90d13c8e805d449c8ac8a93fd0e8fdd1a0b893ac312d12efeb8719045d94813fd484096a542a044a43cb67ae968103dd4c8241304900150c9c10085425050c919c6a125192e14e81 0x72e3f9ec11a4268eba710904feb832090402e14d415b74fa00cb854046dc72bf2e40c1a421f41f21f00a30671a206a1a45b81a706806601a6cc89785c0671a606500bc0bbd31ee96a532a047be972e0e811f00ca5428044010ca1c6c1606cd902952e0ec154cb83a0463c043c06dcb5d73b05854e14039d51415b9d0c86414732b15215a82e31c2f481ae2b73ee968128096fe75a043e58ca010f9642804b4ee2ac1e14fc5a30fdc9680772ff9ec1dcfe75a05532dce810dc54280404b817e4a94e81bb0cb54280442a52aa4f52e90c95428043fb6d6015a616b30a005fb9d0c824117cba8e74b0407d90a9c6c1e754219054a039001af2221ad22047aeb85219051c15c83f6ea6012ad00c9642076e3f9ec1dcfba9a055c03f719201009c49c82a403f9cc0100fe7320403fb4d0100fed740403b5cc4112f3068c7d8010c84c11a00094324047ca52a1ca8146b139a94d73b0652994e810a553a00ba83306a2d94e8117100b8531052b12f90cb8e73b04c815932d79cec13ef0fc27c1e32790044a9a96d73b04fa402e58d010794b84b91f907e4ba0a20e300f0065422045c8898019084c1f75421904015084c10cb964804407716f07807b1e006e2e2166129) (cond (Nat.blt j 11) 0x53907b61935cec14e703aea14e41ba8e75b04cedc02ea3b5ec162c6214b51782f84a60f54b92e8baed75a075d5086410058403b69dc100feda5045f4ce1400654340402194cc10086535058952a8bc16b92b492e00ed5f9629075076078632871b057f8ee58817c97fc8843803896d179c50b05bfa6cb73a056fd7b773ee9a81eba65390401a40fdc94804db2532a0a81002d8b357e57ad7c17e01c0426757256cedb8539056b16fc21a017f3695e65eb0029da5b65b7001ad595a873a057a001cc40415e90953108056d7ad94c641001879d4c864100e7655072ff9d68117e1b2cbfe76a05b6001d50c4132a2bb13532c0b81fa0943208040250c8812a900c9544044f727f9d6810600fc9328054ca9c6c10cba5380403ae9541eb532090485aa1099bae1c42414260cb8738055c45ad6905a56945a05856bc03c8b94ed5c0ac5932d4e815a313f165166167169dcfe76a051dc37190a011f9006872761d281c9db53a07b61c4241dbfe75a048987d01e14cc5e76eb9d6c15675b617300bbc4949e96e56f8b30d149d032e14e017ae179d2c1006e16ad4ca1c6c11c00653208040194c8812bf53e4f65b90b05b217e5b7ba8721906ea3f9ec1eba871907aea1d241 0x5e63b6a511b854895a99b819da841bc3fa99201262a6eb75a05488006863500da8540485663272f796da85a069532cec16f8d9eca5a072a3adec132b5a4dcaeb7b045915329ce8116516701c321b8542190418f27add68133463cdceb76a05509c42c166fc6eb75a04a5f84f363cd9eb86a04259082010fed9480430e136536a0e813400611fd218e07642cb1b0597b1ce810fec648041a003230ec9648041996fcc69ccb2c6c16fb72c424101afc1b99b03b72520169b6580b60983208059deea0c864127494ca83a0404a60edc7580771cc864100ec73205b26dd50864152457312e67b5e3854db3b07276a1681c9d875a04bcf6a3adec1c9ed85a057c3b63f9ec10002dd9541c9db76a057f25badd6810fe9648056a03190ca0106432080403195101732b10b055b59fd6fedb1090403b5cc81732db1b04037800eb73206a1add6c100ecb770403fadd4100a87600403fb1d4166b0cba768043fb2a60100eba83047b403ae9cc1eba72190403faa14100a9721040261c981098210807aea08641306b803fb5d4136820f00edba00403b6e9c15af3e852c631da93219043fd3bc7b00250c9814bc17f5be2ef0ed2ff5e0062a64d73b0418d7cd8bc6bd8857f5f)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x44aa5b729681ca5eb3b040121a8eb75a043faa1a010002a195410fea85805c054210804ea4ff0010c84412270654318040190c901226478078079675764eb3b05cc43b4e77776eedcb21905ad5291dac395aca1532cac1255f367f9da810fd95480430f7d9ec75a042f02a82c82ac2cc2dc3b02d800f707e3a807f64ca73a065329ce810ac304dc2845d0189bc5b83197acec1025bb216815fc00fec85041e03c406f73223a25a53a86fa09aa5bcd50b90bc4e075ae5cd9cc000f8128fedb219042aa9bb5d68196ed75a072536cec106b6b40fec948069936cac1c9eda6a0407cfc9d90c8641a943219043fc9c08adc905d0b6ec2f73775ef37d37f283b83fbfb6d06410ba0eda858042eaa1f6d2c10b73bc0b6d743219045b8035d51413b27b5d6813c32550e0195ed74a04067572e0a562d01cd5cb3b72d06416730dc943804289d7350d9643804d10594a5e296cb74a06a1f2d2c128ec00b75321906a54c8641532741b04d9803a54d0137333a3ab95eb74a0440028c1a81a41cc2b4da727add281b74321904e9cdbc7e0dc0dc80549872a041c036550e0133e00ff801d0c801422754cb3b05d536cec1754eb3b07a1d086410f200fe764043f9952010636f1 0x1469013acc9938002a15141a85b74b06ea1506411314e14b74a2edb41090402d040c147d00a8741043e721f6d2c11280ec8728054901ced3f9ce8130780182a1ac0ed9528046b617b5ce810fe8528050143b254a0146d07cecfda8a0769fed2c10327a1d6810797fffeda749065769ce8101d95ff81df1b69d6810003a1cc8100e97300403a5cc81fe732190403fa1d4100fe975045f372dcc24100b8732076dcc8641eb732190402dd4c4100b732305ccac86c1732b41b0402ea1dc100db97504036e9d4100eb8750403ae9d41dcb321906e9cc86416257bc7bd00a75350403a9cc81edb321907facc864100fea7504036d4d4106c00a8754047f40261c9010670ba00b7545052e2ea14c64100a85330402a14d41a85db3b06a17acec1a85b43b0449418b27faa281d9fea8a04036d0d4100eb43504482ea194a41ba86539044d0dadcad1e6ea1486410098520043f254a0139fb74310906169d0e811dd8b29f6d2c10eca7380503f17b23f3c9da75a0727b6a281da7eb4b0407a60f00ef0f9133135ca7eb4b061729ce812837214a011fddcfea8a0400aa0abba85439059983d0edced43fc3f2592010fd9648065bb1d681061c96db5b065b29d68112813372d0b2) (cond (Nat.blt j 15) 0x41ac3b721a010f00629993a9ce81683f990a0107dc8db75a047e653214e8194c852a04ab14d4fa92c93e405a506091d0fa65ea73a044d03a40061dd1851883e43e8a060e93a818b07640682ac12e7bd06906b00dca750403729c411a200b7525043a76dd4864107157f00b7321042e83a43b41879db4eb3b0438003b6d4c10f70e90f6e9fda8a0468c481690000dc9850420ad0af0b0342d4e123061d0f015ed68c4995e002614c0100fea55075d4c86411787aea35d6c14ea00ea53204186e323521dbfe53a0403b6dcc100b743504191a0670ec9538043b548c0261508152d48187414a0028428c2902982a02a402d4c9c16b00619fb6d486410ae06057457917a0f173678f7b8061c43fb712013b0195a81864a85e73b042d1cf41cf1b65d68100eda710403b65c410ab0770b60b70eb00598e1f31e8daeb75a05ce313694e810fa8648047a40310c9010c4320804794310842013a376a4b20e96428051a801fa00fed770418631320ed976805a0fc95480498803f65d41437244eae94c86411e6a8db75a05dcc3f6a1a010bedafe75a05d811be53694e811ba4700ed942804ddd0a61c6814a5014c4183507e6727f6a28100fda75040405ef276dd6814671a6 0x1786abb2bedec1780064c09986b253694a81a52cb1b04017c17e399064b4037b534533638064b14d985382757e71a21b2175fb43109055f05f15e05f4192e17e345ffa9fed2c1032ff9ce81ebfe73a0403f9d501ebfe75a06a3f9d6812263382a422700ecb730418c1921735063e003b6ccc10770a272d060fda063992c0db92c45a05a54e4bed25f23340aa13c13da85cb3b04580db96f8591013a1069c5a95c85c25b69d68106480c17117b56d17236f0648c5cf67a9d681173134017f05d1ee499d4a94a05d45e65b21d681dc8eb7b0437215201c85e73b044d9fe75a0403fb658116d0018f00fd95280767b2a281d9fec8a07b2bf9ec1009c1ff8d063c87f94a94fc18f5007887902a89bca7fb2dff48854dcc5fd52f3418f156f1fd7ec4fb27374ca53a054a0029d0d4195ca74a053eb67b1d2811e857c2630d943280508253294e8152e0dc9428042a406ee3f8281837545d15e018391ba0a217523a267a8cb75a0773add6814ff0741f80760dca86804037295411fb0619593294e810a1c6fe75a043f190a0136e2b85613f64be52500186c3c182e3f0009654204182ec9fe76a055b81d8182f2c6c1b005321306e14c864123b86cb75a044e99122)))) (cond (Nat.blt j 24) (cond (Nat.blt j 20) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x1065cc04375a81610ed9648047ac1fbb6bedec1015f90901922065c448b6e79d6c1ed7521905eb418a4062d8f119a419636741b800eb731045f06ec183c1711b11e22706711ee060ccb856904a968861ef7eec9fed8a04026726912f2f45bc3c036a1881490e440f5122d8eb75a041838122c4d852a050f4ba8495888ba0490186e4a7061bd6d95bc028e1395f662146b673c6da84a04b98186c061b434a52b31222b4c4da83a0405b25ac56b34487136a0a8100196b77f06589ba55c9de169018aa00c9651076a39d6c17eb4ffadd4241feb730904b9d99036a192010da8638058dfdd4c86412394725acfeb7419040261d10112b5e85f343d66557620186e5bc573a82b71b057d4c9002d50d4196cb53a05a8c3658ca01062c365b9d6c136127536394da82a054e96f40565669064f418385672b35694715a057a0fc5ef842b71b041cf67ae128194cb53a041bc05c03adcd8100eb756042dc322822a2b507006184186357d072663064dd6d498c183256156f06906a56323200d9544057941acab07991a81b55e43d406253666300bd16f170545d3edcc86412ac5f1da5eb3b041885d89c85b081ae5c8fd81a668717d17c1b91a97ee27c53f5b253d1365bad6c1 0x55fc50605a2edfb76a041974fb7310905ae4015c6256a85f27832990a0171adc1971004fceec4f42c9a00d941967fedb739054b40066d55fd6808dc8e0294197c07768b885b42b0b906a8dbc5bb2a35d6c1ba8f75b058d432a192010ca86380419b806790261d020166aedbf75b046e80372d4c100d965107b5bdd6c13019e51035f45f206c063d0e5f767a3a996db53a056e000c18e106a0638818f25e2317d406be6692bd1ac01b899cd3b4ce93e189c68c688317e1a878ef3b6bdd6c15b11a00019ba214cadc2c1542b71b06536d4e81c9db54a056b000639c8ddea772dd02412fdfedb719046897a81e59b58fce881e99a98e9bf56dc192b0ed642805936d4e8101aa0fa5acf6ea14e41fba8539047c07c6a16d4ec11f41b7786e4288cb419a0066b19cb6d79cec1db4e73b042c8cb068b2976cec11ef32d208b418bc22c00dca730772bedec11fb1e92f1547e87e48d8898186b2f95bc62f5ba0fb94ca52a047a52db1b07a7f7228196eda5a04c80000c98670419a70f0c85d73b043b214a012d6d0332616c0eda86804197b305fc000b7543046f8bb802e951c1060fc7e88a87b6e90c42410791ed0c3b69ce011f01765e017503b6bed2c11657690e811ec) (cond (Nat.blt j 19) 0x10619463ad217e91bd8f11b032a14e016f0062e168ddc019e30fda64805bc56b96b5d99bcf6bfae2815a067a060a419746ef4fc6f4096510805bd5bd9bdc0065d43d1add9a5156e47067e37e0689d5bd4f90c4dbcdc8dc406666b94e52e14e66b7064d419f24685ff56d766068881a2617e46937d065bc19a5068abb6a1c64153c370060f8dbcdb4026f00ba8530402ea1541a8b875a0402a194413e81b127a46767a1ed0688018a60098524044adac54fc19703be06f0e90636e20ec06680183806685e9c19a3066e98e066b24bf0ced9eb76a046fcda07bc056c36536700dc942043ce532dce810ed6a70022306a656963d6e0066b18a90c10c80166570168dcae75b045a45628b864219059b819a933f53f00dc64404d810800372500113f01442c3397ab0e06ea01bdc19767221af26c0b000eb73305de803b2ccc1066b049773aa1a8113f06690cc19729ce81001a20066b466f2065c5bf41b08fb72a14e412660aa0ee067b0d90612016723e07b7750a636265da73a072369ce8194c832a04197967d1cd9cdbc02ee1790b81601b636e37b17a064cce3c98d000ca8620419e7162db8e75b05124cf0867a186d72b6dd68107413060fc193694e8152d63c5f5 0x59fc19e86613d5e0324c820101de8e66f7325fa5f8066f80069d418aa067b41a634b57b14af062000372e5c1062a41a250dc9538058ec19ba6a2068941a3d0642c509ddc19ed3f377d062856c5b80072b5ab068fc1a646e2a87b71b0418d2c1be5bcc63a30699cdce572dd2811be069e95f4dd41a7c00ca61c6814a7008741505dbd9f436a14e0167f61bd003258d0152c5aa6f66f56f709c912dd6914f5be41a38060f8197f063dde9819aa06185bb419ac4a15627276fb6fd6fe6ff72b72072972201db419e4661066bc063b065b8cc95f14c1dfc35ad5f43a85af5b03a5066a02067d9c91ad92880067d9cc819f45b7068f89ddabd6b4b063b92855f91f8052b3c32a1ce01068a019f3466067d169086e81035b87785b3061d8a5b52dab56fd6e818650cb8768051b805b05b546d067f16b4047c6695b1241873eb532190402e14c815ae00eb85505dc96b006fb099945019dd1a169c19f6061b96bf6ba1da815affe87109056c004745b15a9063e8186b6f85a56fa068c5bf292e14e815706fd5a6001a2b065e04768063c418f2068cc196d06395dd07f069c182f2656bb065e802a14d816276f36f46bd4386f576a6f66f06f76f8a4cb83a05be5be9bedbf00)) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x14fe4ff3f567c73206bb46b8021d0c0176a00a74300436a10e017303b972b7312257217337365b906bb5c8c07e27e7854cb3b041abb00c8655046edca71905ccc1ae94b40c1a35b8653190438c1a6306994033f3ec7f006b9019bf06b99b92e150c641003729ce016f600dca86040372998100ca87107b2a1c641a87cb1b041a3c4603fbfec8719044069fe5b7216814eb06ae90cb67b2168106ae81abc0018bd0689f67b21a81068d8fb50bd2b4fe4fb8fe80069e41a6e4a2062ec1922068940254c88106aa40150c8410699d195a881a690698818ba0ea654805cc91b4ff17a50917b018fd5770f7279d6c1068e818bd069c819ef069a41a295f7068d0adc1a7e063ed6d4192e001a3c068e01a3e069b12e418f247e069ac03b699c147e069c019eddb653190418e3062dc07653219069d4c864137d22816737e1ef5a937f0cba75804ff10a578432e54e012ba5e307331ee8b06a808c481dce450ea8738041a6c0698419f647fc9d876a056f12c189968da067976e1c4241062ed884063b6e9dba87190419d6e418f76b023606788fa04d81b405b356e0699c1922065e419e106c018f4c4b277b399a1ab01950d14e9c8837323625b2727561069998fc19ae 0x41aa106a819ecd9c19b81c1af0065a018b9062e8196932177000542110419a2066e194a1c6c1c9d652a05cd9c89094c428192a631a041a600329b9d6c106ad4032e9981c9dba6a041af96fa06bac1af800183d06bf1b995a41b226e70886236f07b60698dee5ca5ee8772c060c55e80069d003fb6881066a019b400fdba50403b5d4c100fedb6053ac1aff036a3b5ec147e069c01a6feda7109075d79d2c1334eb7543906ddb9d6c10668c1a385b2067c5bf80214c801ed8321905bf91eb8321904806bd99a819fb0dcd8d734eba521905799bedb95ba9b9c02e75a3281a247237360688dca0196e10032e95016f957c6e8b54d83b055f40569065d98a98a94c6817a403faea1e4172573f00edba305bcd59694adc6c10cafc272e6f96256e36bf001a3a065d819fb6f67bd6f706594077d2b094a532a0713694a816fa0003b6e04100edb86041aeb6bb77200186c067b41a6506b881abc00021c844106100ba8730402ea1d4152752973707a00a871305cdc1bcc8ccac1abf4e006594c917d81a300bb0cdd42069e81ae90619c19e8069801abd06adc0061b8ef41ae776a1000bb0bc1e900b9850044801a3d0ea00dc41a2900da86404677d6d2b17f401950901) (cond (Nat.blt j 23) 0x57a0b2ac4fb4b906ae01ae8060a92d94c802dd41413e6752b41b07edd4864106eac02dc4041475ec8fb7b053a11e214b2c6c10609b5bb216810ef47f0fed64804187f64d952a0418a37b17b27b300ea403add4c17f9017c5dcdea818ae062b41a2606e881abd069f5eb018b75e07ae7a07b05f777f44c061ed7902e59bded5ed83081b6e5b85e30608006711c047b06e8dfb2572e0e817b413b72dd6413a07f666a832b71b04006df448ce951d119dfe91ac07b406df5fd1ed9ee2a3add2814727f8ba87409059a001d040017e1001875229539cec147f7a34a07af119e85c498d287aa3edec17aadcfea5a0479579d28406e4064d81c81a6b181a97996e00069a12fd8f65aa0c6813767ef7f27f37655b3061a8186f76cb54e73b059d1dc1b841bfae0c4241dcfeb5a056cd7840061f41b62065dc2f37279cec1161061f41ad6881ab973d06d803ac3294ca0106a91fa41b2f6f95ac066f01b356fa06191cf5eb418690cb952805782e579cec1777067bddd57b593254a81001af206bb803fb710106cf0bb53a81bc036a1d413818b006ac8196a066c019b106ad194e1c6c10c1aa13c1978066daa75952813c196b06691106bf41b2f06c8d3e81af567c0124af 0x106efd0c4bcc006ed9a824aa1c681064f41a3e06d801b61061c5ed44fc1b6206e956b0182053b00c9424041b7f067ddc9d589ca81a3b76a6b506cb81a67736069a0fd81b78068e81b79738069b41bb1739067a81ba873a06c9000fc0aa06888196c7f506de01b250688dec41bb0068901b2d0a40625ae068e01bb40ad06d9c187f06bac19f5068ec1a3c343bc4061bc025909810af061bc2c0259482013806790659b69b9cec1067c9455952294da73a046f3b69c864194ca72a06532e0a81feb82190432a02aa1b72a51e200b7103053c9495fed2001abb532201822001bb07350669d5c01b66066f41b6806bddfc9fc0186306a916a42ef73fada8165cb83a041b6200380606add4b8f99ff81a2a068e83061819b652994a810c8246c4d4f601fb5eed9e81af806bc93d1bac18f05f90a2068ec1b3c06794187e2018a0061b0066a06ad6532e0e81061001af60da8508043b9fa40214804106780183936ca65e73b069972cec1664368dc4e73b0444ed1af27a467275a82b10b05fcd3d538aa0b2c6c17ea0367ae9a81d9ea86a0767b29a8106cac6b09f92f1d7e64bd1af46106cc55df73fa9a81001afe0d65328059bd6fc1ab573d068c1fc1f94d06df81a3c2b2))) (cond (Nat.blt j 28) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x1dcb7109044ec0294c801735281c2900dcb8104197706c85dc5fc019790708c1aec06da2e8f5c6c113b67506ca01bbb062d818b76b3134069f614f5c6c1101864060c40295088162a431a041ae906b9c006dbaeb61528156706b9d0a8c4281019a818a906de418e0062b4196506bac1b6b062bc18b006e817a818ee06d99da8f8c8f1dad3a5da41ae2068ad78818ec0edb868041b66001af306ed0036ea0c11b80659c1b6700dcb83041bf776ca85a043b71da012c186d1b0138061bbeea1c6415f626ffeda719053a41bff06394de0306484192607085080273c06ddc1bfc06ad95cc1c25015f57f41b224b72ab56852f065ec1b740018b573506ad01c23571c98db4b053b044f74f80ed953804186a95db74a0418a14fb018cc1bf60619d4e610681136061fc4e01867061a41868018bc1b6f6e106fa81aae7af06bd41bfd061883b71920156a06fcc2e14e61c681060a818bb060b19d018fc4a4063dd981bac4d5bb09f0406fd4fb4fd8a80fd7b6bdd2c195a743a05bbc0fba874906ea3dd2c1061ddbb0016b063a002194dc11217b10087215045fd6dd0b818ee5a11048848d09909c306d9438024781c05a92ab06f84494043906ee0506d8418ef23e1ee27d 0x50b0dac0150c80100d76550721b5d6c106a06fec1bfd0818677e106189a8d7bd7c57c00063bdaec187126e00a85320402150dc1064edcd9a80186006fbda981c2e064a52b94073cb8d75b0419e8fecb879041b717b37e1067a58b01c73532d71b06e975c6c106ed8d0628990b5c6c118ca9946817fa7a006ce6eb594e81ba4d53b04aec1872bb59281019461c2c1865d71b04ca9442810ed864805de05bad853a0407b47fb00a6422058b01c2a06cbbb63dd6c106700032e198106ea482bc00db71305c0718019b664cb73a041b2e070a32a3b5ec1b8ed75a05fb57d83ae19201061b5fc8a7edecfd76a0440019212b02c1bfd241c3a06ca41c237ea06ba0186b7f07ebfed730907f5cc8641cbed75a072bb5da81b8fd75a059b17bbb3ee1a810ec642804027d06cc32b6d528106ef857ba19ef09001b7b06dd5c903070c08a8427b070f418ff141920200065a41af206db81b7a7f97fa7fe6737ff2c18291f1063d418f66f063a06fa003299101066ac18e206dcc3290ca01070b49e01b2b06de6936d4e81a6db53a069b6e16810eda428041aeb063e418f6063e00064b41bac6fe06d901aeb4b806bb1fb1fc9fcc1ba27f7461db7543907729c4241060c41b65) (cond (Nat.blt j 27) 0x418fd064c0192277806da020b50b66ba069841cee73d5595c19607742c0c54d73b041bef06406fc45dca543904190032e9581c9eda5a05dc8193b068e96001b6c060841bb0065f07e4006fdddf18e1ddcc071fc1bea001c2506ea01c241bf5d48641ecbfd7b042999f000648c19760648419741fb7b4db85219043070841ce6fed7509041a340018e5775631141ba8b96d73b041b63ecfdb9a05762dc6eda5a0400a30a46a8301cbcecfba9a07ae3f5ec1629c6eb85a040db854390418f97607613f27ae1681064a03b258a01ecfdb5a05fb41a25dba5439041efb3ee9681ba8fd7b04006eb42e4b06ffc18ee854c73b0418ef00cb8560418f00cb532805cdccb81cbd53b070a8da9394eb98e4f801877da8fb7b04b639c54db3b058a4032a150162c6390ec542805bf418fba54d73b07b3f6968100cf81cab00b853304c994cc1bb55f673a081969064c81977064d8193800187a0f3061b81be463106fc44b98cc1c22fb8543907b63edec1ec9fb8b071bb616815ef016910bc1bbe09b8818782818a106fb81bbb0018f523822e7e6071f58a0be01bad06ef8cd8006ff81afd06ffc1c20070856890b4db18884146623061ac8dc8b4bdc1c7c017c41cad0745a1 0x10718c32e98e01062998ca9c6c1067c019610963208043a58ca01067e41bfd627ba5d74b041aae62a541a041ab006eea1535c6c132a410a041b240619bfb610641bad843a040070c04f0a06fd41d37063f418fb00b85430419ed3ac00edb75041d3d09874180419e2fedb5490419e9066f019e8fed7419041835ca6db5b0419e9067a81a7606484f067ac1bee067869b6d0e81067ac3b698a01001d3b0c964380419673418f72e6065fddfc1a351f452c1c24b94a106598bfdfd0ba41ca2060c8af00068b1db8192d064c02063c8d061cd8d01977066e97f57fc03a11bb6ff5ec1066ce16dd0e81fd7431904186f063e00763074cdd997f81d2b18df7fb6dd241066ee56dd0e8195db43a041827edbf74b040130074b18a94ec19b05f35f50019742b7065d418e63775f25f4066bd8a4197656aa8db74a05d853d032a10e016215f6b843219044ae576e1281001a25068a81824060941f41f2a5b9d6c1062e403b6a581062e41d2300dc957041dc19f973a073cdcec32af2a5a87db1b041cf336e6a16a0067ec1d224ec073f00063841901cf206f854cff6ea1e41073af6e9c42415290ea3cc00ca961041bb10c1c6ddb85319041c3e067841bff008070f41bfd)) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x1067dc19f5069a1932a0a817af1ea6a3065ecfda6a04194017900d873205d80186f00ed87504281cf403b6cd41065e4036dcc81865db3b05ce727b61a81722095320805372295ca83a040076a06c41c775e9dba8219042dcce01ca1db86539056fc197527877c0b7081a3a775067a5b073d01bb616e16f16917273f1730e4641d3a00af9027b0952108040254c90195b632a072db9cec1075d88071a81d680709b27b6da81e9fdb6a05528842811c3fa5520195cba2a0657b5ce81581af10058858dd9c1d7b0e2c9eb86a043b25520195ca82a041dad13a0b573000025949011eb068a81d2434032e99016ea075a403725941104ec4f1d8039327ae9a81662ecfba6a042bc407494006be81d37c65d73b059843b19520163eecfdb6a040066bd50a9c6c1072cc1bf006afc3e418b9724070d01bea00a6533041c36074b41c3406fd05b81bf500182a1bf76594cba2a04dbc1cf716406da802988441ba2d71b041abc06ae84a46f9bfc1c690a412f005b4fe58f0036a1c4100dca77040372a1c16be06c068998d8010c854106294183e067e81b0192406d064950075841d3b2f2dba874904192f2fe7b7067cc1c58e50ca9c6c1639ba8d74b0432e90e01072881966 0x1077b40381ca2068e819781fb073840073d01b78077881da100cd8cdc183d63a66263b7b508fd0fd4fddef8cec1df652243a075dc1c76064e41d7806ae41d7a42901aac2c1f9c1c717e87e9077b4df61979cec106c981ab70748c1d750e965480425950201071c832e55201069073b87e8180035d8d41071b95141ce933706cf81d3e06de01c2a072d5d941dfd0c19be481a3206d953881aa3cb7d71b0418af3f56b34f04734a8001a653301fa7ef1fb4235fa075f5fc01d7eba6531904047f6e20a814e9819b50f9fed871905195de003b619817dd52c42c1075e01c57841d7673e7757f373f7617600019b62b906cf40369c4c1a82d71b043081c33201da86b506dbdadc0066bc1cab5fd43f077c41c62075b41d7173a0769c8f09841b6e069e08ac30bb06d841875069e41d7472e06ae842bc06ae001c1c61075b01d70739076989801e803b69981071a81d72075c1976e0e8143c27a13fb2a1e410729c1c6954a832a040074b1ee81a21069c805f64bf00db7310419a71320689c1c2a4e1075fcfbc706f2c000ed766042af6fb5ce81c9ed76a041d680668cfb81d66070981d2600eda75052e41d7a6ae12da65db3b07a7f69a8165b31d89d8c38ea0b6c6c1) (cond (Nat.blt j 31) 0x10987548040261d481009875404261cc201098731804261cca010098732040261cd010dcba98043b2ea6010fcba980432e5da010073211041b3066806d881b63276079ac1df8064072901e30078941cb9065f01dbb061881afc072a81dbd063e41863072f41df006bb01df17b60609c19287be1e000f765505e076ec197c06681800d743504a078d81d25bad875a041dfe075e819e5067981df8181a7832a871a0419b51f0065941cfe0699479c1cfcbad864a041ce14a1227d86f75b0587ebcaed74a047981ba71e200efff61c424100d8713041863501ba47e71f9011e05065e830db87380419a0077c41def077ac1dee001db5fb87109041e3725206e9c1ded1c0066a8186d073cc54a4078d91fc1af01f91fd43a871a0419ab3fa1fd067981d26220067a07edaf76b041af61c1afc642851b04400d077a11981979a6db75a041a35074881ba10db864807b6bee2c1b86f75b0401e80711e97b01ea00fd875043077fc3c1eb4036dc50126e001cec06db81d62066b76d4c8641076fc18331e77b5ecbfd8b04784f881ca91e93aa068b007ee077881dbdcadb76a041dbb632071dc1da6101df907788308784788791ec86fc4dc2b01dad001c77076fc1dbe 0x40000000f04000007c1000005f0400001bc1000007f04000027c100000af04000033c100000df04261d8e01098764804261d96010098762040261d9010b98768043261da010d98768043a61da0109865480432ea46010cba9280432ea4e010cba9480432ea56010cba96804032ea48100cba9404261d4201098752804261d4e01)))))

theorem ok : empty (outer blk 32 700 33 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 32 700 33 CC8.ok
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
