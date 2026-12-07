import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1

-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2: part 2 of the decision list in reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1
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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,true)],[(2475,true)],[(1400,true)],[(291,false),(632,false)],[(291,false)],[(888,true)],[(2219,false),(3021,false)],[(2219,true)]]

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
  (cond (Nat.blt j 23) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x400e596da85a043883f725a01063dcbfeab043fb65a01fea87090767aa1681003b69ce010a500da8710429440720730eda858042942c02f3b2ff6ac1002ea152014ea175cec102a194c241653ba0b0429429c2d82a41fc00edc738047c9dba8a042bc3fb7260196ca75a07fb69c24100dca710404bb6e9c2415b27b6e281003b2ea6010a506796ba75a0400feda88043b6a1a0100eda840727b6a281000003f061969cec10ed8548041ba176dce81fedb709043b6ea601dba53090460cb8548072fb6a281dcb8709041d65ae1d6810216e9ce81b85d73b053fdba709065b2e968186cba5a041c83b721a01ecfdb8a072175cec10ec8548040854a73b061535cec100a86550402ea15010cba8580402ea19010ba532807b72e824100dcba50772e9c2410ba65480772a1c24195ba73a043254ca012e9761ce81da5e73b07697dcec118a597603f2e5a01672ffb6a816bfb61c241c9ed85a040da6530904518730938b34000da65504d09653280596e9ce810cb6548040372d941cbda86a077194c2413ff6a1c2410ec6548072fb69a81ecfda6a043fb2e601025aea168196ca85a043b2e5a010edc96807fb2e8241c9da85a043fb25a01eda87090727b69681 0x45c04984e4012d301b41b81bc48c1c41883a4016f06606707b12c2c1b01b41b81bc4881c01c43d03e81c82ec1cc1d01d41d81dc2ac1e41e01e800c718029d8181019661c281653870b044dc000a870304b00b87030402e9c04100ba7030432e1ca0100ba605041c0484216369b0ac130501bdf00290294469712212f123965b70b042dc032e58811250e61261330a81270a50a713f0f5128003584144c861c824a2cc40d6ce014380372e541532e75d6c1cb9d76b044b82e54ca010b96548076a54c241dc95309059661ce81cbeda9a043b25520117b3f6a6813c3fb2da01009183f82d94ca010a63030ed34e3c38d1a84d73b042a006c02e9d5010ed0a50e70ee743c81b800760e51429c3a83a43fc3d4012bcb9da8b0432e552010c3d81cc32ea1a010f90e50f70f60002e59441dcb65090510e200ba7050432ea0e010cba84804032ea1010b400a853106a139cec10a40aab85e73b041abb72dc241dc9ea8b06172dce8196cb75a0560dc85480773fae281dceba8a07fae9c2410032e9ce0107e0b406c0b50d953280432e5920100cb960042d8b649873a06a179cec10a30c64318041cf72faa2c10e9c9da75a05d0fedc68072ffb6281c6d854a076179cec1) (cond (Nat.blt j 3) 0x10ba0bb1e10bd0bc003941d06b49006a42a03ac6903943b02f86805ac5985a05a45c4516a16c16d16e16fba5d73b045d001ad487a8384032ea4010e1402594c2010b653080520624c3cc02ea1d811a30a216d17e0bf17a4c5ad4171259619530a0450dc954804482572dce81fdcb70904012fc95d73b045b03f2552015000e516b0e23c3b72a60196ca54a072975cec1004e42cc6ac5dc6a46a005576f6a39cec10af7c21a51370b11a91751a71a6002884bc6c10594c28117307216a0986418042b82d61929cec11390964308044f860bac96e75b044fc2d803b72581a54b73b05c96da54a040583f2586010fbc9fdb8a044e0078517807c19a1d4e61c28120a07130d381bc2ad11221a30bc13e4059c1982a84bc4d530f60ae0af0b1480005430305b0065305045d01e32db5d6c1558661c281439870a04c861c2c1543870b042ea586010b94318042ea0ca010e6a96e75b06a5b5d6c1cb9d74b041f42ba14e9c2c10cb9618043c84dd607a0ff1250c3981f81fc284372586010003b6a5810feda98043b6586010f396db75a0439c3d83b6ea20100b102d02d42581a5716565b71e7c18418000690e7081f83a44c419121361322c4dce1380f71640b90b60b8 (cond (Nat.blt j 4) 0x11f22201f100036ea08100da873046c40372e9c11af1ff2202611fd22517854ba73a0460e506a07a0e91bd0ba54180432d506010aea54d73b072fb69681008d49883c403f7294117d084984a01cc2884b44b84c04bc01381b62252201a52260c95308048f889889c0126069240259510122a123402590ca01706ec7d44d47e980680c28c7e418192e9ce8122e23b288ac8c01a08c88bc8c400f3101b581a1246888ac00b10af78029c81410f1321a70b042cc2d42dc2e44e1a06f12f0be1418825950a01223201a491b517d0ba8648044b85f59061c2c13c8943003f82dc4b88b01f82b85ec79c1fc32d9060109854180426150a01541a70b05d5084241098421804e1f0204b049832e95201842a70b061929cac1ba5e73b0425908201d9eba8a041e42cc0cbad73b072eb5d6c164ba32a065ae95281096421804017b0ab17d06d17e0ec9618041b418c19019400f50e31663c59510081ea405f07ac5907b05947b8000a7306040294c08144f0dba7380402e9d90100edba5046d450bf09654180478c2f1d1e4a65d73b044f47904f07947a88c65d73b047ac79c7a07a800be16b343b6e5a0106d00dcb970450e80b61390b80b95418044dea575cec1415061c2c1 0x47ac7fcc86dc2c113286cb32a042903721920112b00294019040410064103042619020107d1a51ab1350a97c28c5cc2901944e14c61c2c10bc06513b0f11b11ba5d30a90aa2200ab0ac22113f00da985044c4d27b1c032a58811e70b20a53a5ad4c6810f9cb5d73b05506dc2c196cb54a0400c964180448c30a600dba53042a07f82a8ab07b88b800ab2e52e8ca811ea0c94218051002b44dc3b6952012280096414048a09b83b83c21b2952810ee2382a823aecfda8a048e8023b0ba23e23f2a00c9541804187f72e9e411b52a00621e1fecba7904a88a8c3b4a9401b022d747ed31b326827e5051eb0ec00da833047a49a08dc2d7b63dcec1cbed85a05c014262088cc2c916c006e1e52230701b01b2c9da54a049e400a2485cc2d05d07c8612b0a3088986a11002d88e04dc2c08885e88cc5d05f48bc3a0880822617e0be00db9850482761e800dba73047b47a83fb6e601010661c2810f40cb9418043dc5d8423213117422d16e1751772290e21fa0964318047fc5dc2dc22701e20aa1e81fd1e9005dc5e05e46bc5ec5f05f45f801fc307a88ca52e9ce811a12362320c943180450c89028f2f6a16812c01b51f31a01a226a1a3c9d854a046f869869001b0))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x72179cec1036eb9cec100dba33043fb6e201076003b68ca0100da8310460ecba880432ea5a012352ee0cba328046e489cba47803a8ac8accb80cd0cc4b90a8cb9b6ebdcec12e62e4001904bc2bc4f5526f58af8227a27b1b922a0e806132e4c02e62e718cac9d872821f71f91641731fe1ff221220008a4bd8cb256e8ca812f60ad0c95218042bccb8bdc020b88021509412e32e5521870b04b94ba04a0bab2a35cec13251f32f84c259486011f0136173da8f73b0596e8ca812f72f82fd1352ff2fc2fe009baa171cec126e1ac00ca985041b87f07f4798d1f022c2204c0372dcc117f4cb27f1af2a02a216816a10ac44e85d46c85a7b6fdcec12a50e806417086db32a041800483f44ae5ae8ca8184ba32a043b6e12010e9621804aa25bb696810b10b90ecb648043d802bd1800bd2e60f92781f20dba86807276a1a812e80f324b983d499ad975cec134b007807f325b5d6c11ef216530a045b8261886010cb621804a00dcba3043b3b72e9e4186ba32a048f4032e180123fb6e9e4127bb6da32a043b6d920127b0e896c854a043a401e12750e0ba5f73b044e0384612b23612dedaf73b07b7eea28112a86da32a042a43b6192011300098372f9cec11e5 (cond (Nat.blt j 7) 0x4e8899ce847b8980a84a8ca48bb543d300c2a00b954280442ab2a12351ec1fb2a62a70ecb548042fcaa049592d4ca812a606358c5c034f55a3b2e7b62c1242d0c82012e6cb4d73b042ea592010ec9648043fb2d20123527f00aa0afceacdc0b859261ca810643208054064210804194842011ceac5532871b054c9c42c1da8710904000a532004da0703b2fdd6c12ea0cb542807f6a1c641542871b0403a2c9ed75a04da294b5c6c1fed871907fb5c424109871080407532109045da3210904cccce8af803694d41377379008fcd908f468cd94d98d9cdb0690db8dacdb4036906e1f41f8009b04a8bc0dc0bd0bb4d8801ccc48c09c89cccb09b49d09d49989d8ca0bcc2f4be4d84bfc9dc21a91ff2f02f22f42e72f52222f600327a0a00702772e200dba7104b8c0183fce36deda320904afae9768ec12e32f82e40089c4e08661c2811eb1ef26e06000c9867043259520123623c1e6486d098898c32e486011c1ec5983981f01b1b2a608bf9e3687dc00ac07bc1dc3258860106927732d27927b0c28c1f6e768ca81176009f31b6e128127d2f027e2ea27c00e2fc26440be0ba4bbc99c72b22a036000dc96204b84a844f7aebdcec126b00fecb5049a43fb21a01 0x12f542fda54219041bccb82c020e10bf07c33007e27b00270cbc1c0014620d5cf019d853219040214c841539872a054c9d06c10b8da83219042ea54e0106e0b800a87130772a1c6410bc0e10eca83804261d0a0100741030769d0864106541080474380ec953804df7fb29c641dc95419050c6e729d6810b954380403fb0c95438076a55064195ba74a04bf832e54e012fe2fb00194c82013e749037242c0cfb8b2f9cb9ea8b048f880617c042cc9ea85a042ac60af702ba97610e81852d71b04fc3b63dd2c1fed874905e7c007d14f793a87ed4b0541803e30cb952805507aa87d41b04b25ac98ed4b04efed410904f00fc55432870b0564554c03f72ebdcb984904b80b888f0307338c0ec95280400073101050c9c42c1065310804021d0c01394e610681236a1d0641da8410904c9d04281010ca1c6c1529871a042ea10e010ba9528047f8aeb6a3dd2c1fda87490403dd0d410987438040549873a05d50c864117f37937a0ba954804ca36a1c8641659872a047202e8c82010a914ac88f022a620aa07cc888ab4ab890e72b012d28abc1b1f5418002b82ef3bb3a048e842501acc94efcea0e9c5808f82a4988068ef8f80e9c5f01882e950a017404d4540)) (cond (Nat.blt j 9) 0x14e0db9741906a58c86413f04244650098746040190c981fda74190432e14e0112f85ba74a0470f612d0984328044c212e9ce810690cb84280610a9c6c1010fc3098543804fecff1f16001600fd73207dcc842414c3bcfe43c019c49865c3b09ad1983b83d853a232c0cdd8de03e0bc8b8cdf8df46dce8002e5908137e12212e12412f00ef92a8e9c4851bc48d1c03c7dd5086410f112b26b26c003c43dc480ef0ef800e800432130523262419c1a41a94ca106c112006b0b8db984190448449c261d020106d0074101041bbf5d0864106e08dac1dd1ad2841d51b0fac4a52951b800727b2575d2c132f06d127072001dd0f43082a4da0da8b902ac3ec2d82e02a8ad4dc4dbcdc8046747d4683e74a10a04634a307912307e1270b412607a07b46a07d07c0bb0c04740b80a50ba0b5f743219042d803763e33fc47a433291f909450732cf90c343d0e3d00a90b84520af4c000f7535042dc1950c6010654328042d950e010ba543804010c8441000002f04bc8c36e3bb3f4472a853219051d4ff01a80194c9013ba0cb87680432e14a010e8852a71b0614a906c1fda7109041e82a76e1d0641b87da4b041fbf6904241002a8ed02ac2ea14a010e0190c43fb69601 (cond (Nat.blt j 10) 0x4b84be369bdd6c15970eda6480571bd642a71b043d80782ea18e0132f864d73b046095320805852e1eb4a936d52f5341bf4a8530632870b046ff2db5cec15343652d8ca813c2b87a4058790a2024a2646ed51b30021b41b330bb031148851bf1801b135331628bac3f2e520100cb942053fc3fb2520106dc9ed86a0402432d90a01294a8052b0ecb94804b8c0250c901094320804250842011741a7206a0c642871b042e990a010ec6428069935cec152200fd928cce8cec8e01dc2614ca010ba853807dd4c86411af0e7064166a86d75b04036a14c1da8f75b044ccbc44f80261d10100d743506a175d2c106f13e06a3f40ba84280553a60b94328072535cec10cfac416e0ec9428050bc5c05c45c85d5417600e84516b190b85bc5c05c45d1317500217417316f168305a45a85b0e80fa80659871a0443e837ea94d73b0459c2ea50a0116a385b003e6167372cb6d74b0458c2d9442010b643280402d0c901da851090592614e810b421080590a146c10c964280403fc4b24e83fe13f4b3432160161ed8f75b053ac58c5910a61c6810cb9428049e83250ca01c9ed84a0727b5d281842d71b045a8022e3bc0eda848051843b6a5a010cb97680432e58e013f04bc 0x10be060343989a43900190c901515461dca721905b632a71b04cc002a1c8410741a00986328041840261c90194ca53a04261482011826084201dca520905e00a821104034eb90d8280c9dadb732190470b8111d81915a94cadc2c1a71b70b0501313c0ba6d75b076e9c4241141fc094ca73a0653298e81588604ac1f192432e9920126e9b5cec1691b003a196cba4a065b29d2814e2ba4d73b07729c42414519c4912543b610a0184db53a04023b22d00b8713048a0294260c820142194cba3a0402a0c8c12f0dba3219061b6dd68143efedb71904007f22207d94cba2a0653294a813a394cb73a072bb5d6812e8dcb7109048b54cadc6c1ba2d71b061b6d4e81434edbf75b0402b53a118eb872092cd2a73ae1b5d6c13832e18a010003b72c414f757706e37ddcba719054ca9c6c1932a71b065ae94e8100a54350612e94e8194ba53a040258c98137727b067096210804cf08068862a71b04f8c80ec862804c2ee44f4004a137c00ba7340519e1ae9d68137b52e37c5300edb868040372e1c1c86d75b041950dc894ce825950e01009654204cc50cc6a4cc9194ccd4b4a900372d9c1c64d73b0484e64ea3b853809864280432e192010ec8648041847bd3b94fd6)))) (cond (Nat.blt j 17) (cond (Nat.blt j 14) (cond (Nat.blt j 12) 0x1853db1b0435ff4a85200e42d7cdccac42c100c959b19bd7fd6f98841b1889880010266b5bd4794a50ad752016f97ec2dae9508641412c9c4321244ba007d518072e113d2e007957d2bb5bc3795f90b406e4a21fb0e14fa0a0fba52190694ac42c1e9fba8a07fb6c42415294b6c6c136c02dcc84241246d402dd4d412f100dd10fd18372e9ca415ff3be0e446c00ba73705d52e8ec1070222843a71b0614e9c6c12e3310c83e732109046b4bc002b112d2b01eb2ae56b2abb96d75b04da03b6e52010fdc9480652e94a8194c852a057a3a7f722810fe964804cea5bb5d6812b62b8010994c681542a71b043a21ae9528147d0e03f55bb42f3e562b02dd4c86411272b500532130472e262927c0ec9638058ad6ed5e94f45bb2135cec116f27e27f2a20690ae1760ec84280424273a70af625014a4917336e135cec15b8013a029d6b429122a310ab09f81c87a41cc9e89fecb719051cd5d0e0befdba719042f828d6d400dc1849d5ca50a9c6c1061003cc9d83c4f46f0ba3600a00736c91b30a50cba53804600c9847043b7252010edc848055b02c36ebdd6c10b65ad02532d4e8107107407300ee8dcc2ce1b2dd6810ab0710fdc848041c6132d4e81003fb29a01 (cond (Nat.blt j 13) 0x13f75a816c00eb9bd5be1aa199f721506410f40ec853805a9c013413e6646666f2005e18832a71b061d29c6c10f328cb04907c49d019ee975d2c12c1a1681980d16416e0676ee6a106a16bc8db53a065b20ca8186db43a045e43b618a0117900ff93a8e16f00a8741045bcf27b3250eda53804c99506811e826bda5f74b043eb2975d2c100fdba5061b294e8186ba53a043f6e1a01673b85d74b072175d2c1228759a10edae401b82b506f7ccdcba749059f45881810ca9c2c1854a71b049b46f0a9b2eb5d2c1841a70b0616e90e81269cb8d74b05981ad43b2d8a0196b852a058ae10681161016d8f62666396cb85a043f53ac99158c3b614a011d485b743a0729f6d2c1fedb74907fb6d0641631732b41b04022fb74321907b6fdd2c185db74a06176d0e810fc432b71b04033d6a46a76375f66390e6432a71b048d892350ec8528058c58dbf6e9d241dbaf74b04422500ab0ca0ab4ab8994029d0c0185a743a0614e906c11220cba4380445ef67b5eddba4109076e9d06412ad000329d141dca741907729042412a9007f801d0c8812b262b00a743504026151814665f51bd00a8431041985ad9849a088002a14cc14b944cf50a17f8527c2f827e2350bf 0x13f31601ef3e264ba53a0498d28b6a1486412661ff2200939c8d48cc8f08c88ec7c88e400ecb86805cfc8db2e35d6c194b852a048dc8e032990a0123923a73b018a18a91c58b003f973f0c96328058b4376162f3b14bf5a396ba84a04ecdcf18997998a0988fa098ced49909dc0108e4f9c78ced87948e15bc8ec8f025e526126426662c01c91ce99b9c9503b12743e33b327527a276278b94d73b049d8023433162e6a55b86a4736543871b055ac363466bb95d73b04eb5bf1cf13e0df8ee83d8ebc0cb9d73b057f9880e815acee03d1894eb50fd92e4ca8100dccb842c4da4ae00190c8411e92bd2a30eda43804da4019509815af23300da84104da72a35d2c13a72e822a72b72c3653a872e3671c26f85bd6f75645f75f900cac472c330cbaed7b0656e90e813b36f03286f7017ccde4bed7f6a575d2c15fb01cacccd2a4aa5c9cbe57c404746220eda838059b9a9499c3b6a06010eda82805a91a95a883b6a56010eda948049903b6a4e0153d00a865105a8da895a329b5d6c100dca770771cc86410aa33d2772ab1b42a826e57ca8542190402a150c1006542404dcde0f11f72bd2a90ed85380515fd2632402e9c4c11cb88b936e1506410daa188b6e950641)) (cond (Nat.blt j 15) 0x100e7535054b8010840c10654218056f068c01fc091f5f990d95910e5f890edf81799dec6dd6e0000ca96005a981c403b69d4100edca605d5602ac00fec9404aa8d2b34362b15350680690722e400a3213054b46b43b9cc372e8864194cb52a041c13d118c1ba532e0a81b82d71b043b6e160126c853b71b04192196e8ac10965318050ba5bb6d681b52d71b0402ec00954260425484201652a71b04467e4e06ae7ac72262e17676720d893a101a23be5a426a27f2c68edb6952811a35f7249880259098173c23b33f28180057b57477d0096524050bb9d50864172d5cc2386f5da8e75b055e52dddf802a14d4133b27e6fb77b5a54e14b7425310a048ec3b6d8a01831a70b05cd18ae0c6813365c077e27500fedc407fb2a1e41feda539049115bddc45d05653871b0453eb193bd0ad4c681019b1dec59189dcd45c15c85c550adc6c15e5cbda54a04f9d5e03b2d0a014ea42b530a04026d3f026b94b532a046a25929cac12939829cb25300ecb8406196dcec1864ba3b05d908c25bb2d681228162161001ac036ea0016bc1f26bb76d53f7613f35a02650feda68049885309872e35cec194ba83a0652e0ca81330013b01808e0fcc8dea0b5c6c194ba82a040265 (cond (Nat.blt j 16) 0x52955cd82fd379006432005dd84903190ca01084e99b9cd8494d90025ea8183c4e22818280c9542804a2d0e4186035d93fb6a1e416aa36177754ba83a050861c2c14bc272ffb5681c6d542a075539cec101fbd8b0eb82b98b88ac2bd8e832e58a017ff629871a072ebf9ec10c6210807f9cc864111fe6e7695281c6da54a0598dda95a402ba2bb36b5b7c9da84a05c37d768c6d842a04def6139cec176700019508014a01fd4ad00c964405dd0d947c0ad4c90ac004e25f75f037f07f4ab5f17730c2814d9ead9e5fe4b8cabd90adc6c12b22b32cd8c0120c9eda6a04c8cbf97d4394bec06f9d4c86413204ae2aa47d2ad2ae2ff64abc0250c98133e2f62f714a9c18210ecb8480589372e196410be5e947364b853a04a0c3e42e0bf57bc057f06085b8d88579c2e09083e0bb4bf0bd17b80da6e75b041d022b72ec66d7f100bc4aed7af2f699281c9da64a061969c6c115dac2594420153014c4fe1c9e492b32c2d403216f552767576900cb64404b954b832d0ca012ea4fb52f5e42762f22b00ee0b2edaf75b06db694e81b4da53a0432d8ca010edb42804c994428142b851a061469c2c100af4add5b0ae002e57a86342000c840c10032105046c0cf1d50c4241 0x5588cf8eb0aeceab6eb9d6c117d66300ec09d0186406752d52e52b4683543dcb9fcb6ebf9ec10a3017a018736b36b4cbad76b049d4187300cba75072eb71ec16305e6336cbada7b049cc9d0187100a872305dac6c91d06c0261c82012e3536329871a04ca032e4ca010a800edc92041a50dc39da8819117794ed7a95bb28cc4e952889a4dfdc5225235207bd0fc9648049cc18a600fcb94050ec1d41dc3167060dc18215e16327fb628119f90000db942049c0036611c15bd0fed8480537e0c4d852a040060fc1fcdf94b0dd934f9374293dccb5ed2e5b9d6c126a3290feb948049a858badbdd6c15b700edb63058cadc6c133136d8e81014d198b25b5cec16623262169dff1ba8186a07737652432007e36e2cc9cdb00310c9013273243630d6c429898ee7694e81006c4d862a0713698e81d86e75b04a99eb8aa0cbc6cc037058cd03fb7120130258c820124dac186122f2a93650c4210807b6a0864195ba82a044942f8ce02fdac4d652a05bd65e73b05ae32ffb5a8165ba83a04183c00199388380d90016167536573d329637632871b043298ca01127576c96d74b041818b59d0c9c18353323614ef2eb4be339a6d853a04cd8df0bbc182d32e00df0df5b731))) (cond (Nat.blt j 20) (cond (Nat.blt j 18) 0x11a2063c002e084c16a1edcb21905d532cac11fb71cc241ec73219065b71d68100eca75041876d9eca8a04044b0fdca8804833d59d4ac42c1ba5eb3b07697acec1edcb10905cac190186f165b729681a52cb1b040060c8c343e418f172694da52a05c9c1800dcaeb7b0772b9d6c100dca7507adcc864137dedc710904df4198190000fe75305d53acec1141828dcbfe7b0694adc2c10fdca9804dd9d9c000cb73604c9e532cca81eb7520907facc824100eba75043faea60100bb03ccfc9680df12d8fa95b4be4fa1bc0ec4ddee1b9d6c15be7c18660619f72f9d6c110b84bf37239d6c1dcb7309058e0bf402bc1727aea28100ec985046c86e75b05fe98d0000dc94204ee03fb652015ae6e8ebaf75b040060b878800dabc18b86b00e53e457236e7383bc2eb3a33ba36908183a5b1060e5200f0f4060e0a2ec2fd00a060dc18382eb063941839061d803729cc1125edafb7b055afedd50e4100dc71305fb0032dc4c108eec9fc83b553972a3390c03bc56a2b70ed3b4a52b71b04037294c1336003060bc1b065ed20ee559cd8d4d0b814c8b91fbc3f6e52012a5017cc33b527984a532a0418685316f3060c94bc186a52c00ed4cfc398af18b40060a819d7a030b5 (cond (Nat.blt j 19) 0x13e33fe7539d490890e853f2dd508641a86e75b05e90261082014f83a7619d03d418fc7eb063f437250a010b70d290197a062b8dc0df1191fe9dc8266b063a418eb7a7242cde942985e0d0ab3018b3062d40062cdbe818b038018376f7707f84624673edba6e75b0418b46ed3cec8ed108908c000c9651049dc6e75b0406640638818e47a000eba73042e403ae9541eb5321904eb48dcfea8a0418ab00fea7504a16c0018a70ac06290e94ee950adc2c10f9432804ea1bb003e591010dc842805d865bf9d68106295932d4e811650ae0fdc64806e139cec1062840063d4685eec2ddba09d418e5065ccde5ef1cf1f910b8d990ccce8ee51bae9bdd6c13ae6b201da45063cdee72935cec100ca740043b71d2012720a8001e51a0193e0b5063f045e55e65e37685200c18fe063fc70e56b4062fdf9819220ba73c852a044ec2c418a2061d407a5062f418be100c73210904ca003a143d5e05e143b5be7634fb0dc964804dfc18bb3003dd50c100f95400453331ac063e8c6ac34e00fc75207f1cc864108186b6819819cef1eb40061b419c1a9351571676007906291a5d800cb403f250815f27eea281061a803ee9d41fb7520904008ca01c5306e0619c1981900329 0x10b36751ae674952a71b0592e54a81c4d952a043f2d9201cbfed9a072e7f9ec1d95e73b047900060c018f01626e26e3063d818f7066c018f100cba820418f73a4063a4bd019ab065d8197c098540805f9c4ac18c029d45812fa2402e9d5c1066886065c8f4114c19625fd6795ff113ac19e1eb853190418fa96dba5a04192e064c1fb03e030eb063ec18f8063e801eb6686644e1060f92a5cd03e818fb5bfae9c6413818f93b800183308193e064f50b4c6b546d065e929d398183c6666620037761049c193c067a8fc0197b43442e066edecd2f8183b66572c15ca801c183117fb69c64177486da75a0449019390679cfb4193b43142b066e1ec12ec1838662729fba710905c980064e01937edba51905ff9099ab8dd91992fd2818fc183563b00196500edcb507b72dc641edba7190419323036691d8dd2d16e018313b71be4bd47c3ec0ed7270f1265321ce8100ceda710905eec18eb063fe5b69d68196da74a0419ac7a43b2060b0f9dc8805e76636355e94b5066ae5b21d68106393b721c641754b10b0418e30ab853cb1b04006f6770dc96280418e9063d98adecbae9c42415e062e5e296a532a07ae94c64100029c8541575872a71b04afcdd21969cac1636)) (cond (Nat.blt j 21) 0x16a6fed7409057b4ec0724428b8c187b069941810bcb841859dcb913d8b9400688402a18dc15f942d675101a66329066e1fc9dfce417ac5b9da43a04036e90c1061ddc001928067d1de0ea01a2477c34afd5957a0eafb6bdd2c186ba43a04eaedb690e814f43ad2bbb8da43a053b4af00067e4183f3a53032ea0a01064e8de018a553b47233f17600ca76007fb6952410edc76805ebc19ac068e86c419ae066c3fb69d24182a741a061a9d0e815bc00f754504b15dd94c43694ca013a4012e8032ea481064c0187b53116c06c7bf1700669419a7068cc05f83643b04b91a76686ac5fb66f66a52edc74219054cd6d802a15041a85c74b04dd94c97883b72a2015fa369064a459cdad18c8fc6908f08f46e0400cba5306e97dd2c1064b8192976c33433c010bc36e94e0136a067acdc9d8cdcc183d4be2a596ba43a04dac0258c9015ba4b6373376016c4ed5998ed94a4edd9a15cd4edcb98904032ea501cbdba9a04032e6141063f8bbc18ec063b72e771ec1062acb8c18234a8dcb87290772e1c641066ad3f818f666b063b0c91495aa45d50e61c6814e17ef523063b99882e4c82014e308789cdcb8001ad09aa06d949418ac013dc18e7063c41968061ec196767f (cond (Nat.blt j 22) 0x101e43318700b75450418b8067a019fc96dc85a04196a85cb43a046434012b99e94f950a16ae979d2c15772f9d2c1062cc19e3067dc196696da53a07b6dc42410ac42f56186cb43a0558437218a0101c0fed738043fb72a01067a01a21c6da75a0419ff7bedba7219047fdbbdc94367242a7356e259b901f4e141a6606398efcedd0f99e169fb5d0424166e014c13b03ac1a66066b9dd0266d6396745f46763b401691a850ac066e4267316be6e048a06989698fbd8ec19a33e34bd36b1568c4066b10b98e81a37772dbae74b07b6e9d241241c003ea06f5a720fb41f4fbc9c01a6e637271067809ccd38066752b00a7415054b01b49b8626fda5e74b049c31b694e8100c6324040561065f08e8f90d8976686bc2b9d0c86413e6da8e74b041d4197800da862071b6a16812660fed868058b499b6179d2c1267c6d852a040371575539065d08c8ef0f6606b4ed7421904ef8d90006263b0e83f36fe1ea6ab4ab6b86ad4ae6ee0666002e9954100ba76704032e980100cb760043b729a015c256d6337c056a00653220402194dc127e0ba6328042066c8d995a819693b111aa55b8ed0ce8022f06598784500ba8600419677773af068ac6f1e8c02a1d0c12aa4fd5e6 0x4000d753504035d8d4112b771764321905aa8010c85416bd00654340579429950e016b80c65438059f426190e01066a81f01aad16a06187b72e1e410fcba8805fe01a2b068b01ae50689819b10fa42e066e10c1e89443216a169069eca00ba5450466237200bc068b4216c17616d064981a6a01cd1cd5cd83c52b05dc1925069a45b3b69d064100da74505ce7b6904241013e9b981a2e00a741105f901a6406483ae9506412dbb4006ac81ab11330698037258e010698402618c01063f05b04cdcac03fb2dc172c7e2157e199db81b9dba7ae150641ec85419041a280dc85380406a847e6f172747c0e347feba741907ae90424172b01af11d10f5aa5dfd1f1b890c5aa14acd4fa06a9d5f57c52f5c9470e007967ba86e74b041bee179d2c1060067f449c1a34068d818f200eba4507aebdd2c1eb432190419fe6920002e9d0c106a201a61122068bc1a31063b47e7fae9d2411eb067e0f4019fbba7fe4b06e1790ec1fe43109040edba549041a3b4d79019ee3dc982cd0efb72dd2411c032a1c41edc8749047067c078d0f07c03faea2010638ffad042410689b69fad2c1128001a3685ca73a041a210dc85280419eedcfba8a06e9790ec1ba5fe4b07f90c8641))))) (cond (Nat.blt j 35) (cond (Nat.blt j 29) (cond (Nat.blt j 26) (cond (Nat.blt j 24) 0x106a9bb2bf5ec1001b6b4f876457877d7e07b706706ce03b6dd6014ee00dba47057b36d0c8641141d5fac5e002e1d0c14f207a061ec1b3e2bf06106ec01ab752c06e064aae9ff52c1075fd4310904000d754505ab15e81aa406ca8a0c187706ab41b3acbed74a05ce81bab0f14ea06cf149c0cbafd7b053b81b6f17e01a81a871d4c864131d9c3b71d6015740688803f71d411310fdca680434e86284b34bc5a57be0e96328051d419d8a41b7f6a3069ec06254ae069f01aa306cc1da59f5ba5dac1b204a94ab001b3900ba8560528d28b72e15241dcba54905288032ea001061a01a7c069ddfcc5b4c675d75321905cf2e94c8641baed75a055a2ebf5d6814b02a85320fe9638041e037b213f72b4a7a874109053fdd801ae84a001a4eb4a6a5db74a043f6ea20100fdb750406fe069d039ee97b4ec147d2a04b572153573a77d774101af54a1255cb7ed4b0696dd0e810003b6c4c152700edb370403acc50100b310304000dba7506e9750ec15a1db7521907f50c8641069b01a6dba5fd4b053801b64ecfba8a0400fed768043fb5d201bafed7a041abad763219075d0c86410fba86804fa95b848ea1b50ec100edb8507b50c864100fedb406e9fb52c123f (cond (Nat.blt j 25) 0x10feb968041af2203062b4187546e72a16812406fd0628372e50a41061f402e59001061e0187922f2803b2a501b6ca85a044001c21c96d85b041b36ca8ed7b048d854219041878061db72d90a41061c43fad9201dca965906dbb216810feca9805500186506186e7b29681dca5439040067b01b62dca853905ea56f51069a434d7a97a579c1a750e96428041b29067e006e9729061b0186a3532418ee7b2a2810eb964806e5b1d6c14274b05beb85c73b0772948641e9fcb8a065bb296815bd001be7b9fec8a0772e596410fb964804006df88ec8fd7b04183b00187f1c251506ae418ab060e81a6514319bec06e3d75421905be4183c060e819bf060dda87b27f62c1c85ed3b041836b4c852a04006aec1b6106ea418330678c18365b4060e0006dec1ae306dc019b806ddc19b406da16cee17b4ec1060d81834060c4cd8bc327fae281ebafd7b0406611a906ddc1b6d06db01a2306dcc1b6e4ea7e87eadc85319076a14c64106dbc1b3a064d81bbc01fe1cc82a82ad9bc2b1d8dca41e81b3afed321905a1641e84c5ac263d1a506dcc19ff7664e612f01df08a54d1fb0dc5fe403690d017ed060b8506ac81b754fa00cba73052a45b1fc41ecc4a7068cc3b2a1a01 0x41b74060981bfa071a00070d98e438cf9dbf15acfa55e8183c6ac063c1abc1c6706fe41c330eba868041c370baa65c73b04407407fdca821906e7b29a8106ef4fd018f552a767002fee72a1a810bf071ac076a76b0f776c570295530c9ed76a041bf006aa81ab62850bb6f40e95636f50fcb938041c6800ba5340402ea4c010ba0b97696ef001b6c06d9d9b81bfc76806aedbc419ac72786dba5a0419e66ab7366b8001b3735d8dd903c11980150c80100d765504c63706fa08071981bb80688c6ef2a35d6c13b8081b626697636ec06f995d018b8063801b7a062f00070942c5ba82fd4e4182a6eb0a576f6ee762068d03f2a1a010b1cafd75a042c41b35062d81ae1b6ca54a06d3294e8177077177247506dd5dd5dd9ddc006fc01ab25206e547506c91b99badba43a50ca010698403a5910100e0fed758043f8482e3fb5e813b406ee0388036dd48100db767043eea160100fba520418780c65328040372ddc16ed06fb371be96c1537068a03ee1520100fedc6041b818818a90fecb880418a65253a806f84006ec41e5d53b4ec10742a07f42a1062a0187106c8c18a707006fb81ecdfc2a548c5a14cb71d486415c1be5854c73b043aea1601070a01c01bf4)) (cond (Nat.blt j 27) 0x100da73207b5cc8641fd7321904035d4c4100d7323075cc84241732d41b05ccb6c6c100ed8750548003f61d4100fda75040354c9c11250619818fb66c060a01981c775bd071d01ab1601bab5819aa1b42aa06efc1bb92ea49edc186c66e064d4d754db3b043e1ec019336ec06fc02433064b90d4fb44945b801c493fb54864100edb350725bb56c1070f85cf6e94864117406f84b0feca8805e88772e001c32cbfed7a055915b81bbe00db87505bab6dd48241001d9a85eb84ec1c320fa070c4706e85a801be56e1064a19a0c94306be41bbbca5ed3b0440b5001cae072c7276dd681ecbfd7b045b5ba41bb607188013307167c7a91362c1c2d0f5070b3a7f6a28106bc84d99e81bbf6bb064841922064956e59c1fe4190c420113f070c0f465b2d4e816b6072ada8c5a4006aa372e94e4112e6387a1001b71069b41a6e081aa6404b5e800065c81ba606e841ba80709c1af5071d5cfc19e676067b12112c67c6f9d865219061b71d6817240687a0cbed75a044c803b6dd4109652080403b71d4106fdc3f6ea601dba520904036e954100a8523076d4c86416a76a072f736c8ed75a0419f57656666e776d6b800aa1006d8c1931069981a3f069809081c33 (cond (Nat.blt j 28) 0x114f001cf720928b072b01c7ddcbea7b04192400cb86405fb1972dce8107591cf4b072c8d40f491001c6d071d01ca176cba5a04032e9901ea865390418feea7321907e9cc864100a7323041d3d071cd97bc865ba3b05972e8e817340dc6548040371d901dceb86a0773fa9e81eb8fa7b07fa8c8641dcfeb6a06d97a8ec1001b3d611d97001c3600ba756041cf8a75321904029d494100a7533041c0029d50c100b752505be42c8183300a73210402e94d41a73210905cca906c122d00b732104c84b9de9fae8c8641fba32190772cc86410edba78041ca106cb5bafb6cc86410602c2595020106bf01cfe377005432105a865cb3b061976cec17ff7fd11184ac65361ce81d8eba7a040072a41a676e4072e9cb48872db1b04494c872a04006fccdb018fc062d3236e9e816b7065f12072941a63edfba7a05afc1b6a072d43b7216010ed8768040372c4c1752db1b072936c6c1d8fba7a05ccb2c6c1852cb1b05bae1b290e81071a83f614a016e8ba43219071cb6c6c1964c72b04187f065b61536cec1a754219041ae8001c3407194f9b73ae9e81752cb1b04ef00066c41cef070c41c71001b2d00ba97606e9cc864100a753504029d8d411b800d8732040369cc01 0x45ea8f75b040066e3b729c641101a6c063941ba5060d55b5ef54a01d32d9ea86a07faa1c641007ea871090432e1ce0107490000ea875041d861c1d2221484197b94d853a0418bc062f418be0699018bf871ba0b04043d073fc18a3075c01c38852ba0b041ec1cb67a9da81d8ea75a0437190a014fa94d852a06a1908641062d80074cd5c11556501871eda7219058dd7925ae9ca8106bb0186c070bc1879061e842a8073e41b6b062a6e76992816a494ba72a0418b0062c41a37061f108005690fd8648072761928100fda840418f406db018f3115a818f2ed87109041a325680c432080440c053e561c4d863a041863a863219041968564068b80065841cfe0768c1d30865d73b04ce12074915841d2306aff2761da8100edba1041d32063ed872190769cc8641062064c9da76a041ece0640bac9db86a0418a053d201c6c65b873a0656e1ca8194b872a041d7b5f9061cd4fea1948641cbfea8a054ec197597a8ec1036e3a9ec1cb8da7b043fb6da01401ab0075d001c1873061d018750ae5f700a76550432e9d60100e7655041d3cdcbe76b05ccae82c1075b81d6d4091cb54070bedcba3907b72e864141ccae86c11002a1d9c1075ac1d69075a0b1373a9da81))) (cond (Nat.blt j 32) (cond (Nat.blt j 30) 0x17022ea1fd22817d063cde5fb00193c078c81e33dca6539041e33061c03bc83e7b9fed8a041d7a0afd863219043ee552011780096322041e2022223c0095326049e07b1ab01930064986e652d94a81005efb6190e41173ed7540907b5d90e41cb9d86b072ff61a810768018e5063fc1d7f401d81e41ab7064a4016ffd7543907f5d90e416f2074b53064b41d7c077ac02a1d5c1077b0f9152084281077a02e81dec077bc3fb61601077c04076856f81fc28c1b3c0a2062fc1c1784a95ba72a041aa706ac19f81dfe064896fd94a1c6c1070f01dfe6e45e1077fc18f75e32d788a5fb011a803b72941077a42cc2d0307e0bf00da875041f81942dc2a95801dfa53f06a8c18a37018fd06a900077b25ae9ce811c1df80095322041c360a7077e018b3eda8719041df8062cd7801aa8063ac2a818fa063b3f9d88641063bf6a3f9ec1cbfda6a0405ff069ec2976e79d6c13c801c80eb01b82614c601063e402194cc1008543504014c84410e05f9063e002594d0107c07d062b41f81dba6d0e77279dac1076e02881f949f6e79dac1532ba1b041dea4a2db6e75b0594ae86c100db860045d8dece06f90a0a906ef818e40c18ea063a418e706ea1ff95c1f814ac1d35 (cond (Nat.blt j 31) 0x106dd4197d065e48e761908641061f419a4001af6069b819a200432020403619541071801ca9065d4197e077d40066981e7c079f41b01e7e0eb6548055581e7f66e347947987a0bd2997b4ec120b98197e065f01c3d108e8aa72a3f5ec1237ebfca6a058a40065c41978cbfea6a072faa1a81ea8fd7b04023d763cbed76a041e7c065cfb3f5da81070d01e78065cd9729ce81065d08bc1a662aa06c881dea00db4db8192f001b281691bc061941e6e1b31b436c36d079bc1e20079c08241e72064b81ea1073a81cff0748c006a451dd2ec1d78246c86cc1dad064bc1ca9078f01e3bdcbedab041e3d081cec077f81937079b01db36794f1001c6a08c881e88d498019761b507c001974079a81e6beda6539041e6b00da860072f61da81cbda76a041e6a3fc1b8740ca732190439c029d8c4112900ca875041a492803698d4128b0da6548048d4ff06a81c4196b076e81e29078ae1b6a16810dca858050843e0fd018c0076fcefdbac2f46bc900a8653041e251c2fc48b2e769ec10feda7807b68c864107591d5368ec1764da3b041a08b0684017b17c7c1de8063e01e362ed66322072622b0a61a0001926070d03bc02ea1881078801b710b8078942df69d50241 0x107ae46a01e231a412d065d15c81a34001e7bedfa76a07b67ea2c107aab2369d681181bb007bd81e72078bc1d2932500c954407fb6e864171d341e29068c05f9e064941b6b94db73a041b6b06db83b650a0112b068b00166070b418f7072ea53214e810678c19e406795cca842c1dcba109045e0312e642ba1b049070a16003b590a010fb642805936dce816ebedbfa7b06e369d681065ec01fc1fd077dc1cf2072c01979073cc1ea607aa08074dc1e690668836e1920107ad80372e14136c06784197a27f7a50678aa1bdd6c106680c06ff82078a41e6d078a81ebe066071807fc89c06f0081b93ec4901aa8065a58dc196c63876866c6ef062b5bc849dbd019b70c007ad1bb486ee4fa12306a9c19686366f16376f366b42ba71a0418ab066d449400ba8628041cae50d9819bb062d89e5dfdf80032a180121a841beb07ac818e307ac019ad066a41c71066c019b1066c81b38066cfea1c4241871a70b041e30b6da75a041bf5fedba0907b6fea2c10f10db8768040077f01e35077f591f11f2a6ed75a049a07e48066c49c5dc0036a1541272008652107694c864127164ca53a042074c11301eac071941e120669419a6066a41b2c0669c1b2d0019a006ee81df9)) (cond (Nat.blt j 33) 0x10eda758072f69d6810f507cf02c2dbe9d681581ba806b881950c201067f90f032d50e0107b881eba5ab4ba101ea007aa07bc1e7e06a542ba1b041af60d9542804f401b2606e841b3a441b39001ee507d8c1e7c06cd8d075d92db97219041aa706ce01b24532981b054e5d0a81b98da1b06a1d08641feda109041b7a872a10b05d0e842c1439720a06e769d2810cb94380400640a00a1872ba1b061d2e86c106bdc1b7206cae9d0c864106ca4006af4bb41b72078bee769d681b9ea75a05007484f07acda6c1ee470206fac1f3107ab41e6a07590d81d781e41e81a81e66069b46ec1edf065881ba806006ea41bac069ac5a801a507a901936073e019fc073e42068941a23063f8184193a06bc41baa13a15d00c0085323041ba80db2250ae86c1700067801c67db832190592e1ce811a9db8710906532e0e8106e8c19fc01406f070832ba1b041c2536e0e8113e067e41ba0015067e01b7f5971ae658067e81c3f06c06d13d06e006077bc1bbd147dc1ceb0a8073b0007af01ab10985308044980150c1c1203077b01bba0d96548041ce70a4073a00079e958ccb41e60078cf67a9d6816be064b81b7400d9544071b65528106dcc1b76343650ca01078d0d (cond (Nat.blt j 34) 0x100a8545042e6a10c8641070a1407bbc032e9d0107dec1b7b06b062b5c072d0407fa81f2407cf1aedba10907b6e906416d35c007bc03725da012f807c981de423fae8424100ba10305ae0407bc43721da011e1d32c6c14ec06fd80064eb8741905b06fd019664ea00a00ba415042a42aa1f2e92810658e5f2e92810655c1994a5d0681dc8ea4b05d06895c843a041ee607bac191f0372e906410ea261752ba1b050cae86c10f25b696c107afc1f272620018764c1eed060cb1b6dd681c6d875a041fb4101d3e07caae5b68ec107de421e507bac8acd001b6506d981be34ac036e7a9ec118353447700db8620402881b6ffa9e815a20fdb96804056886b743a07a90c8641db7ea4b040ed874190761fa92c106ed93001f6022f07ae41eaa0cb7438041eaa06cc4f2b207b801ac1b01ee106ed104772fa92c14ae1fa92c140c95cb43a041eafd9ec85a0767add681d9eb85a0721fa92c10638c3721ca01fa43219041ea4eb7fa4b0401f80fea758056e53a029c1eb607ab87f81e01f3322207ab01e7d07a981b25076d837254a0106ea86b01ba106e8c1bb00cb843805e06e9a106e82c1fea4109054a610681d98ea4b04023206cc07bc7c036e9d601067fe1b29d681 0x41af753506ec419675f3070e01cb917207107f885a81841d750aa1732ea0ab141c7d12d071b81d03b69d20107eec1fb31230a0ff263686c107ddd0ca606c1070c04981c32125071801e70071d06946989d869c0008743504025d0c01123409bc36e1ce0107f94688283807bf81e6cecbfa8b041fe20a0ed00fcb97da4b05d4b686c1b94da1b0421c67ab0bf5f1013861d3686c1329410a06e761ce817a7001d8ca5d0681070c9e9656e1ce81b9d743a041ff2ed7fa4b041cb100aa91fc02e1d1410f6070f850a0a84078e05c858ffb6906410b937dc98da4b041fed0ba5d800f10007cc41976cb7da4b04196f3c0072f418e707edc207606eec1fa5381bbc0a09d7f01f6d0a08c007df01ab7061b028265e3852ba1b04c0acc85da4b04c066801fb5001f2307c9032e9d201581fb107ec1506ec02b83b02801fb207ffc1c3c07dc4b1bf6e8424100dba13043841f7e0a0803066901c31dc87419041bb2141fb001f066844141faf06ec802a4743b6dce0174197f0ec873807690c86410a106ebb6dfe92c107dbc1faa07fe4012213d12efedba49049f9f0e036898cba4a041c2707ee028e576dce810a40ed9528040079fc6a7b694864107b00a875004029d5141)))) (cond (Nat.blt j 41) (cond (Nat.blt j 38) (cond (Nat.blt j 36) 0x13ed141f771372e8c241069d820fe07ef0282433f006c8e901e7f079e08d41e7900286b0a180bf81e7e001d6807df51e81c3e661072981d27065c4780d33c07edcf801fee07bbdda01eac77c07f8cdf7b28c864106af81a72754ca3b041d2400cb7540437a83350feb75804398054cb73a041eea07ee86b0ed81e7d074a437150a01300371d501dceb85a04d88d8cd9373fad681b54ea3b0400fedc88041fbb060c721768ec1c6dba5a057cc032e158106bc860b62fc169c6db85a06152e8ec107b079c4ea8182e073d1fec1cf27f4c9fea8a05fd4ceb617a8ec1001e260fedb5806e5b5cec1b95da3b06d535cec107ea01cf64ce8c1ced00aa69ae1ce8154b873a041941faa0a0dc0254c90106cd418e21c1f2007eac1fe422a0a307ea8287322ba754319050d8eac5074a81ffc0a0e4183b07e8cbac1fa538cbcfa01ce8a85310904df58a54c681073bc183c060d41836d54ea3b0400b92bb078ec0141f3007fdc1e3a0a0f0b88283e1f61f71cbb69d94864137806cfc8c41b3506cf07cbed86a048865da3b04007484286707fcc1fa0c9d875a04282f0a1941f79ed8fa7b072ff6a281359254ca81fda3209042865072e8282e370854da3b041e36001ca0335533 (cond (Nat.blt j 37) 0x1001b781fd325b2e0e810edc9580418b637aa763219040281be706dd0014c808195d873a0528c2f42e2e194864147e32c06fb836e9da010eda768048ac1feffeda219041bb195cb83a06e0f68ac1008b080ecba78041ff637c3734270096522041bed0098526041bea06cc020a1f81b6b06af0ebd5a0b06cd0023f081afc0a1a0db01b6a3ae001b67737edba31904fc800632263ab37d972ba1b04bf819af0098726041b2a148e88a8d9c0372dc4165db73a041af537f0ed65280441f706f8cdc0ff0006e876e3e9ec11521b01a30a1b533fa37c06f8428e494c652a0403b1d90106edd6182a6d9768ec1002877077dc2871c9edb6a04406ef0606bb41bb400dc96507b3f6da8107bd828bd0019e90759c282cb87da1b0469c006ed4192906cf2e0b686c120694007ebc1a300a1c42834071c01cb800b853304f074e07c41aa40641f207fa81eb41aa853ba1b042f41dbfdcbfa7b04fac1cec1f606ec81d35073a81d33096b01dee06b8c1aab2c03f8732da1b055b05ff2fb69e81065dd2ac5fda5219041de2b86da5b041aa8e9fdb8a04042decfda7a041aa596ec75a0405a20788c2868063e41aa206a8c192006a901921074ec007d849ac98c1d3f26c26447863f 0x10a2b81def0a4f4297c077c01df1077856d8293e077f8007db41dbf064ec1de3077e43ad50a010a4be9531cec11310a2bc1f2c064e8be52c52c92d1782953b4ec1115b4293e0a5d32ffa9681cbea85a04bc405722eb579ebfca5a055a002fe3e44254262ff00a753104029cc0c100a731305091cca886c14392fc36400da97504e8803ea1d4100a5327042864072b07f41c646fd12a073cc1da80a1943d8fa02e028eb2730edca78043b655201dca3219042ec031d95415e3641dff4770a0d028b700dc957054c01d3c06ee09d81b295d6d41ba100db871043fce07ce019260e8c9db85a043b2e160100cb854041d41de11bfb68c641fda32190428bf0a5b8fda7a0429600b6ecfb85a0450315368ec10fab54da3b043b150a010a493b3f6d6810a4e8020f081dac076b91901cc9c028bf001da800c96420428b5ec9fa8b04bb07dc3fb19201b85da3b041df1bb616810a2e428e9001be30a2a01be2076890f428640769c1b600099c8ed288ee028f313d001b81efc0a3fa19728ec100cb8660428be0a3f89065f02ec02550d810898d5139078fced08dc00a2c01b7d06bb8f855e819e606ef41b667b6e1c864106cf81b61088e81841b87b028a906f07fe41f6a)) (cond (Nat.blt j 39) 0x10a6f727ad5281078f81cf50a5f81f6d078d01cf42b1073cc0b9da85a04296f0a5802965072c81cf77f006794be01c3e067a419e70020a2c429b50a3a429600a3adfbc1be7075f01e2e074b41cf006ea819e4073c419a6001df7065e41df8338078b93c13c53cd3dd3e17fcd072c01cb163d322571a8ed75a041cb23235720fea868041fa3070f55cbabf5d681081ce7078a81ce4078a15cc28e5078941e215f00789800c29b00a39190a39829b4078a327a95281078ac1cec078b01f64073a81ceb001dfeb9ca54a041cb306f945063857b01e335370a2841e22b6c954a06d3214e81072f41dfc0a3841e270b96428041e27072840077f41cb10a2fc1ce4078841e26078940401df8cb9fd8b04d0eb954807ae7f62c10c1df90a1dc29a90a2ec1dfc077f41dfe077b978c2871072925729ce815f45f3075b16c01e280a3c00062dd78978c2877077e060a4f04072e41dfc57db4c652a041df90a1e01c18ac1cb1bb5d681016f81e240a0801e26077f42876077f01d63077c6d3254e810028eab6c854a041d2d068e568428735beb6ed75a041cb25ba00287b0a196e721d6815b8072c01df3574077c42933068d81dee5b4062b96e800a5e428ad0a1dbb2ff62c1 (cond (Nat.blt j 40) 0x41e2b0098522041e3e6d474f0a0eae769ce81065f09075acca5d0281176e5c424100a7103050ca5c6c12e62eb1ee2ea1ef06ec41e3f001e2f1c1e3eb97da1b061d2842c12e3001e322641e8feda40904e871a40b041e22329710a06e5f506c100d8bfb6e124133d00b9843041e252a90789c1e34078bfea1d0641fa84109041e29001da50c1ca833c22142d87ba41a041e211eb0788c7b0a88a94502e1f506c12e9077fc1e2e0769c1da80789403b69141077d802fc33742827f077f41e23078b0aec00c1da008182707ff01d74072880076cc1da00789029ef077c029b20a6c4000dcb81046a0297500feda705ec818230ba7438041daf06d9c1d6e064f81dff07881ea0193f078841decc9da43a05e93aa3dd2c10a6ac3b24ca0107fe429ab32f07786a17dd2c1001ce10769c308296e067c9ff41daa071ac1939065b8193a001d74075e42f01dac076941dae076e41d2e341d2d075c800a4a0ac4a801db8fa87219041da3001d6a0074320041dfe07df401d085c106db81d2a074ac19c23b62ad0a2e428ba00292421eec1d6e069e8032e11010a3bc28b80b5067a428f10a6801e32078cc1e345f9074cc506680cfd3dd3e2e7b5d6814ff5b20a493aff5d681 0x5d992f828d8e61ca81078b1fb41e607f2078fc1e3d0d9543804507bc81e770c632080420a69c2a6a0a6a829a80a6b029a947a001df6271b614e810a5f829a0001dfa4af068c41ebf068cc1d61181df8001d3f077d01e3c0a7c81ebd7428f3301eed079e81e7b068c01e7c0799c1a320a8a02a290a5d88062a07077f81df62210a5fc57e707cda7fe4b05ea361790ec1a85e43b05fa829790a5ec07e8a85e74b05fa029770a5e40072077c55c0297e0a688297f10006289ec429760a5fc29770a5f4d84297efea71090420a5d029a0077b81def03faa1d241074079dc1dbf001dff241dea072a47061f9eb4297b0a5cc29f84e246c2018790799c19cae81e7600b874704c901e6c2e80829fc0a7f4296a0a5c4afc29782bb0a5e4ba40078e8032e54812e8edc984904ba03f7256012e50a5d40061dc1e60079841e6206b72e72f0799dcc01841bb8edcba4905ee0296c007b8296c102978061d41e3e078fc1e60079b81a40361d1412ae72c07993b61042410779c1bb407f95ed430a5a451002e67a20cb53280429670a597b72e12410a7ad0fc1e39078e81e3b078f01e6953b841a041e63ea8741907aa104241078f400a6a82a280a6edb0a5b829610a7b429ec))) (cond (Nat.blt j 44) (cond (Nat.blt j 42) 0x41a710a6fc2a6b0a9a829a20098542041ee4078bc1e33062015c04d40568076801f2e63d525526074d829ff1340a9b02aa2069b829b6070c81df00a6e01efa07bf83372c9da74a0428b5076f8fa82836101dbc4bb3e726a3eb006078c8a0a8a840a0b01d35c9db84a04fa01dbc4b90a0d01dba0db9428040fedb859042f828b0008e42a26078c7b6bf9ec1079841c6f074881a6a0699c1db5069a41db6069b4007ae81e2833476f077ac4ad6c029ab0a2981d2d0a7d82a630a9e41dbe069957069e01c72078f490a7f02a7a10300dcb83048d82a230b60778818b20a2b02c41e3f3e2077f81ef30b5075d40078a440029bd0a6c0cd41e6a12e0b70a2078e41e60079b7e9d08641079ac000dba700420a2881cea060f01ce4076fc1eee076f800749c28a60b1002921101e230d2d1db419e5076f41e34076f01e68078841eec0799c29b17f807994a0a6d029acdc9e75b0429b50a6c528c29b20018b57e40a6c829aa4f933c33b07ab41e3206ffc1e66076ec1e65076e81e63201dff07ba829a90a6d128829b00a6c4022c0a6a857e30a6a7b72e06410a69802e604c14a406432d078d81eaa0798fa9d086417ef07984e078fc1d680a9b81ee60a6b11f829ad0029b2 (cond (Nat.blt j 43) 0x10a2e509428b30029b50a6b828fc0a6e02ae912a0029b00639829e3cb9dc8b041f2906aad1a988988d8958998a58a9cc41f360c29b0085c1c901f3f07cf5bd85887002a621050a2d428af421001f3013f1601402e5954196ba74a04032e58c10a2acff400a6b429b007c9029b612d07ce819290a8d41ff26fe077d81f3907cdc20a8b1bb01b7c6ef6fa7307206f6002a78dc8543905af4007bf81e6c5b37b1075d41e69078bc1be507ad82a3a07cdd20a6981ee8062f029b906a891857e57e97f98818841f2d081ef007bede941eec73607ce8293d0a69c1ef50a6c41f296fc078fc1ee900261d06010ba7418041eef00a87450772a1d241dcb8749041eeb07af83ae1ce013691d0776101ea72729ff52c16e4ebfca8a05ab000a5fc3ae54a016e116db29d68112e0a6941ebd6f0003b2a16016ad6a8ca7ed4b0429a20a5e9bb44ac1eba001ebb07ae81ebd0a5e5bd9a980077c029720a9d82aac07d982981a71078c50c029f65e85ed0aac01eaf0a9cb27a9d68107cc727ae168172377207ba038c1ebd07afc1eb1b87ed4b041eab4bf52507a97a9ff52c1a85d43b05d9c047f13d067910cc29a286ca73a042a79077a42a780a9dd9c829fa0a8882aa60a9bc2aa5 0x14a663e001dfd07be8407cfc4e81a867300754a507df98f41a7766407dc539029f50fb9328041c32e750ec10727eb01f9818a207cb5f8c1f7b63a07cd52881f370628c00798429e30ab9c1fb70aba03eda8749053e41f3a07ccc18a007cd418a10028690a3013dc1ab4002a7c2dd94c86417767a107e901ebc7776b406ff4507ce41e733b3076c01ea40a9d429780a0c42a2d0abe43078f02af80a30a98020a198280007ce81abc07ca81eba47b07b841eee63363407b8c1eed63c07bac2a6107df42afb0372e606410a7c429bf3b60a2c93b81aba07ca01ee707aed1e41f336316327bd63863a079dc1bed07b8c0079fc1ca307cd01ca407294b0798429e1140372e4c10a6f32e76e2c106ed3fb6e62411330029ed0a6d82a240abc42a26074881f6906f0a2b53a48001deb0aab818a40a9f81a82a3706fcc1bf44c1e7a071f81f2f0a2b81c7f2429ec0aad02ab51c1fa006dc54c819290a9941a6307ad860a6f029b50a88c29bf0abc01f661af1790abca1529cac10a5e42a78101e63219530a0428bca85f73b04282c07ea10d81fab0a480007d904dc1e26073801b828740a2801e28002a67241fa50a2e91bd09828b4001b7b06ab828f846d629082a66201fa4)) (cond (Nat.blt j 45) 0x55c400abd829330ab9c1bb507ad42a760ee56c0a9f82a7f001b7507fa019f567c074941eb1007210506a1c842414bf06dd41e360ac802a6d060a8182b078f41b7607b8c28a30aadc19b80aba41b770a8802b240a9b81b780a9c01afc143ad9b42a7b43f0a9f3a9c84241081b15a02ae30a9c800a9dc2a7d0a6efaa3dcec10a6f800a9c41ff6062f42aef0028f252e07de00372a1c14c1e30201e78099d01cfd4b80a6882b390a6ec29b700607fb82ab00abf41aff0a99c2afe07ea94c3b6a14e4107eac1aff0a9f81fb606c841f7a07ed3b6950e4106be72ff6968152f06c83f9d50e4106be41a3e06be02a6a0029f40aaaca800064a429f606af81bad0c02e5d9010aaa41b12c49f800a7e029fb07dbc2a211199d9a19ad9b81b6d6f207ded3bbaffb6a810a7f9d8dc8adb21d68107e80507e881add9c28ff01fe12b02a750a6a029f25250acb42a740a7d01f740a4fc1fac081cf10a6ac29760a6bc007e841fa006ae81f3f064bc1930064c41932cbfda9a04193352506bd806616656686ec07dd41aa00a7e41a7e07df01f7e7630a3edcb42abe726723001f65079fdfe01dbc07ac02aa1201920481f2f0a8801ba40a3853f4311bf003b6e4c17f001eac96e9 (cond (Nat.blt j 46) 0x1000007f04000027c100000af04000033c1098762804261d8e01098764804261d96010098762040261d9010ba8768042a61da010b98768043261da010d98768043a61da01098654804261d4a01098753804261d5201009875404261cc201098731804261cca010098732040261cd0100000bf042ea5da01007321105a918d03b9a9daa02aa20a5f43ae9ce0175ba73a0402e9cc81078842b2e07506a07be01cfc07eb4292c073f41cfe07ebc02e9518107ae42e90ca0107ae570a99c2aea07abc2a680acc107828260a8ec2ae80acd41b3707ac02a7f061bc2aa1075f41b2d07f8c0190c88107f8c0319510125fc81b680799c1fe57247306a5067ec3066b819af062f82aac0aa902b2957d07a901ea50a3f81ea64710e9d9ea74a042aa912e0aaa8007cb81def074f01fe206cd01ea200ca540041e6306cd41ea2063a028fb07a8d1b8032551810c90f6070919e02aa607ad02aa707ad55d367aa1281002a7e0aadc1b36c6da84a0418e306cc81eb2101eb1320001e3d0ac9c2a740abc040abe850a4dc2aeb0a9f02f01bb90a9f4bfc2a7eed85319042a7e07dc01b3007dbb6bf9d681066901b31074d000aaa828f50a9f82b6107f802aa10a9fc1fe20aa8c2aa0 0x40000000f04000007c1000005f0400001bc1))))))

theorem ok : empty (outer blk 47 700 48 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 47 700 48 CC8.ok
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
        exists_eq_left, v2219, v3021]
      cases h 8 10 11 <;> cases h 11 12 13 <;> decide
    · revert x12
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2219]
      cases h 8 10 11 <;> decide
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
