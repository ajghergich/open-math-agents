import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1

-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H4.R1.H1: part 1 of the decision list in reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H4.R1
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,false)],[(1385,false),(294,false)],[(1385,false)],[(1110,false)],[(1930,true)],[(2219,true)]]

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
  (cond (Nat.blt j 15) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x6dd7252c17c00a806606706806a0710b57aa1b652c1442190ca01da643090400a906e0620640003b6a5410c19c29c2902886070066eda63090400660ad07c0a707306700dba630618ea42c1653a90b041a42e18ca010a0b86d94b072e369ac1008764105a0610ad3c1d90ca0175ba64a0590ea42c100019500c198654090765950241f9654090661d502410ba8658042dd506010c75418041d5086010754328065908424106b654a90b06192a42c107206507ce432109041f01f9d07653280402594d41963210904f064cb8d96b0510ecb878043f2e1e010cb8328072ebb66c12369b90ec1c7da65a043fb71e01fedba99041a03b6e1e01b8d943a040cbfedaa05f06406a01a6edf29968121d068062381802e990a010ba6328059dca6409069b250e81ebfdcaa07f72502410003b7290124037298c101c95321090480da653806ebb65a8123b655024132a3654e81edaf96b04d0135150ba653806ebb71a81cbad96b04f1530372ea4241feba909043b72de010fedcb8043fae1e01feda909043b6a1e01da86409042e190a01b8ed96a06e3b71a81fed94090771950241181d4c86010b7321806594c8241b7c653a04094321090660c84241a8d943a042ea0ca01 (cond (Nat.blt j 2) 0x4075ba43a05dae90e811721c5d2618c82410b86538042ea18e01865a94b0407d316d0763218045b98caa42c113ac7da63a07b69952410365950e41d965209048550c281070003add46010b7521805e06c0b76528042ea14a0132a17652c1580383b058f50c84241004321304580e76a943a05c65a943a059d942109042dd4c2010b76328042e83b6996010ac0a41340a0120b7ed96a044c44a83d03adc860112bb7c942a043c03db29b50ec10f4004c4014c840175d6a50e816b650c82415c1e42c400b40b74328042a50ca01ed94309071d7652c1cb7d94b0431d486010cb751806594842410a00c76528042831db652c107d021aa50e81865943b0428c00a60b8432805d6ea1281843a90b0400cb86580432e14a0198652090661484241076521804006c0a406e083ec29c2b83e81f01bc1c01c400543218043ce590c8241758643a0400f6321540b041ec2dd4ca010c75328066194c241d96530907e594c2410770065303041b01dd800edba504384280036a18c100da865076a18c24100db867076994c241676d94c24140c0b707f243802b02f802e995810a00b80ba5328077298c241ebafd9b043b72960107ffd943090697250e8107e00037250c10bd 0x4c0b64218072d7652c16661d90a4107977b2bf66c16ff648424103b659524106107b0ec0631280eb875942b059cb8d94b042e10c601182e10860140f65946482c1875921b042dd44201006b0025084c1e94210905f0600614f6a3a52c106116c0ff06200d93250468c3b1d9601cbeda7a066194ca410630b53208041972d764ec102a1364ac1eda842907fb648241203fb69e01643921b0560b764380400ea00d9425061d650ec1ed92109042dd4c601653921b040cb7d96b0723b65a810b7653806d7219281536421a0594e086c1da86429045a4016df94210905d6190a810b76428076a3e52c112c0bfa76d94b041c858c3b1d8e019863109066194c64100ec87407b3f69e810b531080723b652810fecb5806d7210e81001d8c8201516320a0772dd8e410b76518040da843290402610c4198431090402ea11010b74318042e90c6010a4b7ca84a077290ca410a0caed98a06dfb2928101d6a4ca8175ba32a0764c84241cbad93b0400c3f82c82cc014c41412018c1d849c40e90001d50d010700e7dc9430904069b068078700432a90b04317f06c0f70ab0765308044981e049c3bc00c73218044cbad94b041b45d01a1c12c1762ca178185bc7236a195241)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x77298ca41dca64290402190c0100a8633042e990e0100ba864040103d418c00b8a76c94b042d441850329f65ac13c3fb29e0133b3f662812adbb212810ee0b00b2002a6d72a12810b1128002886dc2942b83cc2dd086010ac1260ecb518042b402dd44810e80b6f964309066190ca410ba8648076a3e5ac1ca8d96b041fc2a02a69d364ac1c74d92b043e83b1d0e0102610842411790ba8428040210c941072021ce50ac10094325042dcc82010bb3000a94218041dc025909c13c2f772dd9241d964309076588424107642180765908241202e190e011b2dcb86290402dd4d010b2738621a04c55082810b73108040302dd4b7ca86a04000b8761043a02c1358444e062d96532906597486c106907c5d80e00e164006f758421a059610868100b8644041bc7da192a4ec10086423042f36a18ca410a90b8631804014c4081006431204c0372e10a4100a84250772a10a41061821a90b0511000096433041d81cc1e1707f03f650ca41943d21b07650c424153fb4842410fec878042a7213b4ac10730a90a60003659141503ff2a3652c10ed9428072db652c106f4802e10c810fa0eca8780402d90d8106e1610b63218043d661d8ca410b76318041c02d508601 0x402dd9501dcb75490772dd4e41cb7d95b046bc7a01d50c60132000d9545045b4be365950a41bafed9a04bf08f83a83ac25513222262a822b003ac1d4c82011e0cb7d43b050b7c943a0594e50ac1963d42b058ea50a81fed431904dc7f5084241b7ca63a07197b52c1dca654904ce6ebb25a81bafec6a07b27f52c10052f2278367086321806df258e81d963209040364965d43b04d84894000b87510402dd94010b75438042e150e012be987542907661d5241e98754907e61d5241dc8754904526926a16733c22c23022e00d9435046d21d64cac10075216047cc6e48c02bc7d0ab82b800a93218049804987320904cc82c802dd0d0116022922300289712416406c0eb7658045944f089c68d507f681f85fa10e486c10fb07113e07907a0fc74380403f29d01444bbb6be62c10fedc58047103e84dba590c241070da8e96b041c000f513fb6ca84a046287cbafe9b048107001bb2bfa628106b2a5fe92109041a45944b8314c42010f1c5d743a043bb5d3a4ac10e5cbfed7a043f2d960100578016b0ee003fb662012ab0ecb65804198395a085a01b800ba8438077210ca4116600c9841042c08d83fad96010feb75805216a2c1b80190c84124496dfb29a8106a) (cond (Nat.blt j 6) 0x14c0da843090500f82e800b9143382a80f62e93262e62ea2ae1a50a73a400ff372ea4e41dcba949040372e94100dcb75072f6a1e8100dcb850428c2a50c2010096437041b49171004210304010c8481170965410904010c41c110e85d2b92bc0e9758432a049eaa1364ec1001f81fc8bc288ad00081f41f88b8dfc28c010ac8ac403658d413250b75208049d0388022a3a4c87d96b04ad0bc0acc380e0e420de878943223fa3a2272e93210907e4c842413fa2bc0bda76d93b076a3a4ec1da8f93b071db64ec11be1f11f02372340261950a410b236f3700cde89a8d8aa1b64ec100fad518c868100b7634046d000543208042d0c8201986543907a5950e41f9654390661d50e413640ba7548042dd5020136312912a0b9546320a05952486c11a616e186fb1d764ac1a75d92b072d364ec10ec7548047fc6f03006ac7a46a8dac5e43fb2d2011edb4c863a04096543290661d0ca41004320504010c81c1dc94329040150c0810754308042dd0c2010042105048d01cd12a506fed94329045a0bb82e858764329076590ca4100b7644046f400764308042190c201b76c94b06e1b252c11f212e1390b84308047cc2bc7e42f07ec096543090661d0c2410ba743805f 0x5e2ec2a200688f841d0c8601066183c43cadd364ec1b76d93b051d10d0d9450b30f41870672e10fb209748621a04023636e3aa36d17a0b3fed93290483bb0610ea0ec0ed430471431b4ca63a043c0390af618ea4ac100a6325043d5886a42c1c86d92b042e188601010d02d4c86a42c107436fedaf93b0403728cc175da32a05d728ca810edc758042cca0730e00b5432804786d71d92813a3a84f93b0661d90e41248590c2810ed7658042dd8860176da32a0400ac13d3fa0ed754806a1be4ec1edfa87a04006478cc84fc1e061fb0d24794212f14c29d1eccf41e49869db24ec11b438188037f142b82c4fd02c8fdcfd42942d42a4021cc841208861d724ac124b1ba238302e0a00c37c0b43218042a82b4fc02b8fc43add520100b7544041b82bccdc2dd04201dc92109049e9d20c8681a75c92b06a0f64ac10edca7806d32a0e811af021cc8424146842a3f02e0dc93219041c001d4c9814683ec3e1d724ec100da83304c0740edc87807b63e4ec10edca3804ef8032a0c41865d93b07723e4ec1b7ed86a04fe459c033200542120401950941003fdd618ca812b0068ca8d93b046dc06542109045fd10b75428042e150a0117e06d08ba4bb03e522ab))) (cond (Nat.blt j 11) (cond (Nat.blt j 9) (cond (Nat.blt j 8) 0x1367365538421a04ba0db8ce01c1460c828106b0f61000b54308046ac6d1088a841b4a881a4a92d72a0e8127a13e518430a04ccdd60c86813310f1367014b81dc1d01c92954b42ac032a1c81fed9429043dd1eeddb652c164abcc82192a4ac12c1b421ac0c74f510011183e590ca414ab4f3b5ca64a04033f2ae00b75320490d3e41c990ea4ac134aa8000f9655049c09f95310904a9cab0d2aa3393802e2337b7d943a06d7250e812a43370edb53804606a4f1feda62907e5908241f9621090402a188c12a32a22a40190aa42c100a642504a801d4a861ce486c127e32db86d92b0404a2337421a90b04cdc03e59141edaf94b05d7690a81c86d94b07b5fe5ac1b5c863a043b5d4e010b5321804500fb0fe8014c8481215420a04ebe61d4ca4126e4ee261738652a06ea508241dc9420904df6a17252c126f013b4fe8be0fec0879432a0402550dc10e50bc0734be4aafeda92907fb6a4e414334bb22000dca8307fb650e4100ca870050a0291313db7da86a050e49b8d46d6c6654932b046a82c4df402dd48810fd0edb52805e378438223b5da64a052a00383a403e58d41592990b053783b500654270436994a01475654a93b050c8dc802f30a4510f721b64ec1 0x46955f4bac0232375322482b08acc8e97219281561875c94b069d7252c14f117b0ba7508042e9d4601ed8f96b07723e5ac1875910b04eb4cf95d05aaa1324ac12e1a43c92b069d324ac12bb42347b4252f3fed910906dfb61281843d91b0400772a26821aa1fb0731fc2202281c88cbcd1dcbd0aed1a4bd93b8e98cdcbb4df8ecc01c89c63252f20064325041ec1b51d4bc94c72ea482412b82f337607e00fecb404dc01ebb2be5ac100610cad3c0f811b4c8800bb42800c942504ecc4eced4c902a0c98c9c03e03214b23b43236d1b8bf8c80c94c9829cc904eae1b24ac10372a1524148fe0f40b08180ba12bc184ba91a12d40dca864905480ad4ad05076431804be4ac0900eca64043b190e01007d9daea12810af330518420a04c901d94420100b950f4b98ce802f92a82a02a62682a412c4b7b64c92b04d98a40e00d9c1803992e81850d02ea146010ba8538057407b8ae12ec02ea19812f52a6334dcaf98b04afc9e8afa10e482c12ea377b64d92b0699364ac10eb643806dfb69a812790eb75380403add501ebfdc6a0661d4c241c64d92b043ad4c201b5c643a040008654504aa4df802194c812aa4e732d2a1091bcdc4dc84370367011b590e482c1) (cond (Nat.blt j 10) 0x4036a1c810cf906818cd4e4e401ac74393ea17233b5f548cf8cd89c5da84a04a1c90002a191410c032e1d012322b76303b717712a018b94d092f72ea4a414333e416c468335128843a92b04b2ad3373b41260645ee32f0fed8780717610e81d84e92b040091b95f8ec0aa4ac118c300da8ee0da54b432dd4e0144032dd4810fcb758050a8eec58ffb2ea64132b43f0c53218043fb1d60132c4340b50c7643804ea03871fb69a81321da8e92b04c8592ea0a81c5d643a0432d90e01d64e92b072ffb5a81015cc03b6e5412ad5b55fb3d6c8cb03b2dd6011f90edcb48043b72d60113913813052a4be009652504fd0e07a449ec01e30edca48055803b729a011b70edca88056fc3fb72a01dbedcaa04032e91c100cba5004032e9c010edb758044b83b6d960112c1244b20ba521804fa32ea50a41109b9b007643405c25294fad48071a82c432836d327a64c92b04023f06b1ed00cf50a92d772508641a5c842a04ebd44b71af2fb456b400b85320b94e997252c14c6b52d140ba7538061d6482c14f73f1a86c94b06d8f64ac10ba8628051d8bf002e98d8198621090618f64ac12f80ba3218042e98860107533c32f3fca6d842a068f210a81ed8f94b07723e52c1 0x5ab7b5fe52c16ab1bd23a1bb76da42a0405fca86f94b05aa48f5aa06e88dc6e06dd161db690e81579002c82b128cfac7bc9c9e6363fe2af3ff20ba56f18a000c8404100b76450430732a400cb745042b4185a842e0794067f5a51c1ed9f61d64c6c11cab88a8897b64c42411d6b569949c8b81a01a401e0879321a05467b0cb72180568032dd4a010740a407507667767547f875941b051e53846dc1d8890e806acee92d3b6504241fe94109052f81d41d80290c941875d92b054a94b9dae90a8153320dd98e41a51fb69ba52c1d86e94b0717698e81c5d863a047c618e90ac11f1c7da86a059018b8292df690a81b7d842a045905fc2e81ad9bb1fb61a815bf0b452601a26b18690707520966957e5320a00a11e707646900db7630478c28949c3a00879421a048ec315086013e807f52e33b246a028875899c032dd9412eb00dcb81041bc03b72c8100edcb4059841f035d90e010770784ff0e0018f9591906969b63a4643f517d57970d98e811e9d2de3691a8421ca8d92b043c5e3e50fe0617c18ccfc194d8019018801a22a257526c5e1006432407b64c8241c84d93b06ddb212c1006421204cb58dd36354e11e31be56076ba32a0431d88601005e01c8d638)) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x72bb65a814f247412e66d2e51701733a217546d52417b2e10001950cc13eb3ec6a93ed3ee3f007a0cb76580436dd96013f84ad0b76508055cd7914ed4c43acbf0036e1d014a25ff4f41241250b96f95e213123d4f937123c13313616c43e2e72bf519cdbf054735605eb1af0734744ec6a600da845072bb65281525da42109048c028418804ed4ee4b953853123322f21a8a196486c14ab150a91810ad5dc6c403b29d014ff0d2eadbb652815fa42b062018f90d50a8056b4b25225644e34ed00d9213053ad2e52e92ec01330be6634e15694b500d9433057a95853a7fb50ca414b7a86ed4b0721bb52c10fea8780488403faa5414a353f4ee4ed47e3f2c84e92b0401be1fc5d2f92fd2a94a5488890881b1fe299cc032194810b563a0edc65805b9c8adb989902e0318c8601537111e53a54e95d3e50c8241c6da43a047d401a10aa42c14fa516420a0538d3900865920b051cc4fd3c321364ac1b84d92b054b802ea11810ad0ba421805092db6a1281ca4d92b045cceded7290e81a43d92b071fb69281b6eda4a052f8fad6ebaff71e81010a92e13dc5990b13aca0f763d0f9658321a052f498720f64ac11e800c843006d71d0e8117f0edc438049c00371d041 0x12f15f416077d3641354ce9955241b20fe1b413601cac684688476966f0f117476736d0ec46056a37972733fb64c64156876cb64d93b04d8d584300da08015943001a81ac4d8d9c5c05c4495d94aa4021c94b888f05ecafc57630ea16e13f25d8458458ceb8667c7677746fc37db7d832a04cf031d8ca013313a20f96ef865d94b04057f16b16c2a40039443a96773782e52e6b7da32a04043f73d73a57c6621390cb75480558518dc850b0e995dd1983e19d159c3a003a4c94176b6f33742e15e413076d33464ba32a04dd761ba4ec1c5db64a0449b176192812e54f0dbfa86a04a883f6dd60100eaceb1d8c0250c8c13b5e964329052906d08b8eb50810842e950e013be00d98650528db8803e619411a23ff5270eb2fd3cebe1d7652c130243016072e1230e612163312812a5334e426c4356f343812c4321250fc12412201bb8590473000dca86049cdc8c3908b2df69928110066e1a1083884e59e0bc04ec5ec062e0cb7438044c848d4b52f849558d4e849edd364ac143d0c742180610f64ac1c7ed84a040212d4e983d0c952ed6891c44bdc8d4994e6ea4842412e453d22217e1ff2e86f047772546e534019eced9af9c91aec4ad998c8f6990ca4112c1fd) (cond (Nat.blt j 14) 0x15707224cd7b26227650fcb7480402e9d0811800c841417a237066f76a6ee11bb188d2fd8946c0025884c12cdb5dda1aa4ca81011e5ddd0b8cd1dd19bd09c016b6fe33f3d0b50c29d364ec174b863a05dc46a8d915f50982e1906010754108041a4009be50a10a5db939407783666657a96e407032d865932b0596a4ca8176e76b77d763eda864907b6990e4173201ef83f6a1e011a700fda95046b860bd064321805da4cf98f5af1aeb653f8ec1d94e32b07f8c8424100d8d4edd1396ec32d0c4321804fe8fecff4ca1d80c75dca152a4ec1fda6439076bfa5a810ba64180504b9d93e92b041d31d764ec179edd2853a92b050c4d853a05d2148681d85e92b0406ac7370fc754804031d510175ba62a04ec8fccf9c03f2dd013260c7410804c8d2a8bff13618e814acd86e92b0403ee874921b04215042010cb741805d2e98e81eda632904c416320a07fa4c824101cc0bf97f5d859f31f6a16811cb9216a4ca8164a932a04215086010b852180616e99281017e4ea519b69ba4ec167272f720654a92b04043a00ba756050e81c0bf14c802590d416480d1b9cb1db1085da4dbd5ad6ad9c43cc5a115714624737313b65a74766a40c54328055d83dd177b723 0x1061c418731dde1e991a6a3594a810ed652804021508013925ea218430a06a1358ec10084402ea1501b7ca85a04e2a3ca8e96b043b150a01a5c542a0403b2950100ba85d91b04b008521004c0ba8218045a8d632a040060a4182800da63105fc7b5be4ec17ee548632a042ea15201a85d93b042e14ca010c8531806e3b59681c8ed65a0418380608d5fb29b64ec13a1b8ca65a05881fbc8c80060d8eec182b3ba00dba33071f68ca817af6b9414a423a755fc5ce1cd807e242dd7652c173400dcb7605bd56003fb712017ed060b403fb71014e1060a47fd0bd8ac182766b0fecb7805e4277bd5a533d4377f30064320056940210c80100a432005ab5fc4183a4ff40182b06f0702974606310b9cbae94b042e90ca01da4e93b071f690a810ec72180437b429ba71d7a52c1726011acdd831d50a017bf0047a506f0dc95b942e994a0137301cc9c84181ef001207ad0db88eb1cc5c809a1f6fe7bb066da6e32b0419c04a66f8005eda8439050cc021d0c4142f09e91cf1b71db4043d61bd1cadaf007ba62a0feda6805db01c5fe43f1d4a01100250c80167a6e4a64d93b058f1dd4009df50dd27a17256f26b66f1016a087643736f037f006a4f8c010c8581)))) (cond (Nat.blt j 23) (cond (Nat.blt j 19) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x175cb84a04292e1364ec1002d90ca0106191afc186f0cb6218057f1ff91f72e3e52c17f8011adeadd3218e811270628c32e152010cb841805d32e0e8131c46ab83d92b0552188681418320a0448c071fed0f04b13bc210c860152952b52c437c74d93b052d8186e67a1018e44280638c18b8060f818a0b7da65a05f90186f504f13b4019504c152146113d510fd0ec3f0fbc04ee0608c18224fe0ba841804cd168c021904814698f64ac139efc031d950112e0680639072e5062e4032dd0410de9480085412044bd3944d8037206e258b2dfb61681062883fadd2010018af6f31391380ecb748044a8ac2a1764ac10fec74804db31fb61681853d92b040105062a43b6dd20113201b9db813e840eb0018aa07d3add764ac146c6be4f8641920b043a00062e000c840c1060fc1879321910b052f92fc024c84c1062dc183b32200e943504fd919a594c4241070062991c0036a0d4100d87310768c84241ed7f93b043724b75c92b04187d015d03b5d4a0100dc757044060b02150ca017eb7a877c766061e52a831d44201333061d818740a036d0148c01950c414be4e13ecc54d93b0595364ec106089da92d4294021d8c41133dc7f96b054061bbaebe5ac1 0x10b85761e052a001920064e838d684f94300186d061ed4f83dc3e4499b883e95dc012212b0fc0fd12a37f6bb00a54240418b3a54c93b040064b049003298cc1dc6f93b040064f7f72ea641565064ea63f71e8100cb742058f83060061ac18e2060a55b41828061c41872658432a0418e90628418b116c062c802018ec062fd6892c039c18e813e060c15ec186116b1ad0b01018f3064b55d1384014c84410eda328043e804b15fe1bd07e00193a00da87404192547d064e003729cc147e4a05235c01d950410639418b857b57d4a9654b93b0418e0064a819210ca652804da9bac18af073b8da65a0418f8060dc7a829419301bf7bacbda65a0432d48601292a01b8de9d32a0e811b37c0298c9c14af0637225f356fcb6d93b06e1b64ec116a0cb641804183b1b1cb8d93b060caa42c10b83218040064d94fd2b00214c9814acb5da32a0402150c410edb54805354ba32a0418b1062cd9ec19260cb84280418b9015a4021d5041061c41836b85d94b0418fc5364a3063e1e9803e50d414a3b8da32a0418a018d8802ea1881cbda86a04d88d18cc596e8ca81076520804182c0609def5be0182301ecc02e1940132db6da32a046061e9ab5d6e19281062b032e08601) (cond (Nat.blt j 18) 0x13e1965d32b047d5ce7fb4c8241064ff253b4ec1ba9ed3b06e3b25a811e8533032ea4ca41481927065a819b00659c2061c578418e5060d400668018a22818347b7063914947d56e17cd7d94854edccc19397f12019ab065ccab9dfdc8440c3e03add0601063e08b5ea000611e71019b0065d819ab01d92a1b24ec15eafdc932907724c82411e5065c88b419a71e4066b003785aa7e4064f9be85ec3cc78878dde1e85497f64c82415e622b1e300c678c94d93b042062c018f55b20668418af7a3001b81932064958b17a17a93d84b4d6c192e6f53caf97846c434fa53f4d5bc27e0064e83bc6f803ab065fd7d419675cfe0a883b0196c7736f50019af064dc19715b8066066c43f8581d00fdca70773f29a8101dec03fb65414e54f9fe965490418ec00db9330403724cc10b60edc748054881858065d8cd97f818ea063ec19280065437058856f56fd3ac48995324ec10648adf2196816e80fda65804193a2b0062dd6cc18e81a33ea349065c4488fdc02e995013f73ab7656e7064f8fa83b72160153f854c93b061d324ec113407432080539c02a149c1065e419255a64f352a368ca81280065b044e40aab74c93b055e82d82b82d42be15364ec10be12e0b2 0x1009430304d063a81939431756a019a5066982190860113252e3650a81003b819b2066c419a56ac66866a066cddec19ae77c181a245690688c19f8067bd5d9ee94cc3c436990a010679c1a251e700a64330419fe066843f7fb690e410ffb8da42a044b84b0318013fb64c24162ba8d932a046b46e40821930b0491b7a8d942a040065c019b3067a818ec0ed96280419f8066bc18ec1c38819a606694197963c0669c19a2066f4193a5369950e41067e419ad067e819f3067d6df24ca81066eb72990e41066fbf724c2411d0864c2c1063a009875419058e03c43065ec8c03e019230648818b4062e40250c141061ec18b9061dd4bc193c1e37e07e9009064fc187afdc94390418b1064807cba930907faea4e41698864c2c1067a7b4c84241067b6a1b4cac156a007f88a019ac2e77b873a066c419e6067ac3cd5a4457500032e9dc1067886e56a5798197c7381fc0f17b6567da864390419377be572064c407e0fd965490418a4065f4192d065c459c19e13419334341b600ecb7205695eec03fadd017b10fe7528051a5d7b252810629c02614841063bc025949c1063bdd8081fcfd32109041966ec9fd3b0772a18a41a8c932a0402188481174001862061e818e9)) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x41a62b7c952a05486502c101db0010c80c1fd43209043adcca01fd9420905c9c3069e0192d069e9ca98ca502c106999cb01a3a72e068e40069f0c86502c1069f41a38fec9409041a3600eca95072a350ec1060ec06c0260c8415b36cfaccd01a786bf321410b041933067ebd0c84241061f99c6ea750ec100a9322045065f819f8067e4196d5419ef1019bc067fc1a36064e01a65067f01a2b064e419a73699750ec10678419fa0699c1a60069881bc1a28dc9f43b041939068b0024406988000954030419e40019f2065e819f3965f43b04e0c1a3a068effb6a5241068a0192b068840068d98f41a340658c192a0688819b9067dc19f2067e019f9067ebb6bd0ec1067e84f8196e16706980702a1b50ec106992a3658e81da8e43b047066d019aced9f43b041a3b6a086502c11f1015d95dd8ef2ea50e41223067c419f20a30095323040258c8c10097321055e9c8e1e4c82813b13aa06c5d5d8197e319d84bc193a065fc4c01a2b068a58bc1a2784a932a0419f4066c0adc313fb698e41068b4197f066808066c0f0019b613026b133064f81939063bc182a064d400639498443ae364ca81084d419385ab7e0060a16dc193300193c066a049c4d44dc6e40 0x1062b81a3c061c01aec1f55e3069e5de4183b069dc18fd06392a1b64ac1a54d92b059a7b3f696816660ec54380553298a810018a6063edd067ac186a06984187d064981a7906baddec19b307406490a6000edcb68041abe2c1ae00feb738041ae400b8654042e194a01065dc02ea15813ab1418a0063d57774061901920081ae5066a41a730a6068ec0006532105dcc1874066ad7e81875063f0c59082813c00a806b99cc8196306b841a2ada6532905da01a7d3b8062a4182b4fb06890183f06aec18ec069a19e01a66200feba92907faea5241068814dc193f007653604d06b84183172d061e41abc06896d97252c1a65d94b05d8819fa06aa41a773a03b20628c1825067f81a7c1295324ac1068fc1a611edf190a8103f724824166e431920b0418e80753108040063c018b1dc6f94b059a8f9594f24ac100186b0ed943805f9803f6514100a654107fae952414418f873924c067d6dd7292c11c1a6d7f6061d19feca54907fb290241fec942906df294a81521a40b047066c401c1a68108246066c00069cc1a6173437c062cc186d061ddfbc18b7067a01a660ba53180419e9fdc94290403290689c19697f5065bdccd96a50a8121cd419ab7370698bf7255241) (cond (Nat.blt j 22) 0x58981b330086432057d01b33061bc1a25c65d94b04182706d96e3194e8106d888c59d9ce150a81068f060999418e40ac065a819686fb35101bdc19702019676fa5900638cc000194c94106cffe594ca41068e019c2b11bde2e106ccda06b8a59508241381878062999f019242e85b6067f4bdc18fc0608110c854380403b21541b85c92b0418643c6060e01969c54e92b04193fb8c543a06df150e81225062e5bc0c6108281140064fc19660a00085312041fbe50c42410ba831804193aa8d643a0565cbb80069c9ba94d41d8fd0aeaebb71681067bea1724ac1008543205ce148681060d82e9cc601579a7c543a05c6108281c54d92b042e9c4201063e29f248681001aab06484196057b738642a045064cc18785b326df190e810678c037190c17e520afc0068fcf94806a9c18fd064f01abd538642a04192f00da6430729b652c100ca643056b194f64ac1ed6f94b041a019bb06aedef81af02b8001875069f94a8180d801a3c2630618ca2a500da85504000dc92305ab418ff064a01841880069901aa70ed9638041abd066fc1aec06a8c19e0068b8197f0c1ae82a1e50c281765763068ec006b91badbb0192606a80183c2bd2c19a2062e8d3e90638cedc7 0x106a0615ab0bb065e5aec029908c16bbfeda42905cb84067a50ea48681122b8da43a044805066f82853c40062cc19e4c86e92b04b8d3bd4e1886810cb8318043f41f4006d955e81aa706aa43f1d4e0100c75340431d4c6013fe75ba42a04ff8bfc19be7236b3062a0c062ac19e4064b59ed08436190e01009b031d50e01060c0b06cf95cc1b3d4283effe94329054ac18be06d957066cc1b2f0629c1b2dda6e92b06152a4ac1061a836150e0185ba62a0403b61541079d54e92b0431cc4201c7d543a04006cd41b6b06cd8997236996812630cb54380499018c406bcd9b01aa3063e41973063b019b96a453b842a05a959e2d7690a8100d066a8306bfc1b2106dd01f01b280cb853804054ba82a0552e98a812ad5364ac1064b5bb12c59c4506c8f2e364ac1063c94ee086819643109042f80069dc32e10e01675438621a040065ac19790618419a006bcc18ec061e42e8021508c106bee12a486810b727a065d52a005314fd7f11ed06acdf9c2c14801b607bd7f2067b41b2200fed9304795af41b69181b6206cb9a9818a66aa72d00dc865059d070cd653a92b041b2b06c9000765318041b6806d998f01901b2906bb41b2206bacfb40069fc1aaf0ab06c8471e5))) (cond (Nat.blt j 27) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x44b8006ec82cffb6a1a4108bcc1b7506af1bc1aac1881b2a06fe83f5ac01a24067b45981a2d1670018a1069f01bf90be0658c506dfc20688c19ec165068b0598012a1223b30a207d00dcb55072fb696810f13e212a129001b7d067cc1a3206ecc1bf00f8068983e41ba46a633a0fc0fd06e9595e83b5066d8006fb50c56dce4c2c09d5ad81aa50d865380432194e0106f84192906e84037219c16fd47906de81ba207a0b0063b803194c8106a1c1b7606de01a2d6f80ef069e8306e9dbe81ba81ea2ea2f5218540a04006e916e71f594e8100ed86507597a52c100b8cb901ba206e841ba05b506b88031d4d81069cdbf83a0029949416eb760065ac1a5bb4196a063a10f8006f9d6ec1a75069a81a6efda43290559c1aea06d85bb96c1af1d6e10e8106bd72e3692c16f006dd41aeb0c865180418e006ce9d06dec1b7a062ec1b795ae5af06aed5a15a9ce41a30361066f8196f0638d6c006f6006532307a594ca410a40a507a73606af182b900b7543041ae306ceb217652c1066b96a1ad0321486012a5008532104e06dcc8e01b742b60c1b336ac06b8c196e066cc2064b019f96e40626e60636b90019f4066d04a13cc3e802be08643180432190e0106d9c1b68 0x10065423041bbd3771c1bec06c990e01b3b141a700819b3068d418ef06ce41c3f063b01bea1f21eb06fb5eec1ae51fd06eb40069b61f650e8106ba18a02bc2d81be3c7d865a041a3b5e100eb41a6e070ec1af00b01a8063ac1bf0068e41be106ccc617a067b42e98c60106ea12d800f506f941aea068070a01b6b06fa01ba776506bc41aee06fab2ebf66c10819ac063a81ae206bbc00699bb6508241068a419b90c5002b019b407e06f901ba306f9819322b2064bd1c97e090f106f85bdc1c240be4bd06ef81aed06d9c1aea188a5ce019b807631080430699714f64ac118073763a921a042c81ae8001bb812f06aeb1f650e8106b981af70638405bf06ed01a3d065001bba06bd10981b290c1be20a200c7532041901b263a0068fd1f82b41a3d7a4066b9e940eda64290769be52c1da6fe4b047f3f9084241069900390c941062d81bba070981be506ed00761060947b01c2a065e81876061ec0258c9c106adc18ad0bb06fe4032e1c0106fd97b01bf406abb2eb656c17e64e83c036ea00106cf01b6c16806de81bf03fa0076436041afc06ad460c18fa47c06175ba63a041bff001a2906db03fb69601a75d94b04197b06fdc18a4068a01ba4068b41ba2) (cond (Nat.blt j 26) 0x1168531070c81bbb081c38071f81cac072a9eac6a001313a20ba52b3ad06b95ec0a89ec80067ed8e03072801be21eeda65409050072901bb8449ac1b3b0729d0ed6001c6a262071f59064f14ea50a81225070b6db694e8106eb81bb5069b9486a42c10728c1934601937071dc1c3112b3a72670b407280df00071c03a994e01071c403b699c1071d3fb59524107284037194c1001bb7348801ba7381c6b071b01c6d2c1c71071fc000865410402a190c14c02a1504144f06ca419ec62900ed945041c75fed4219048888ec1b2b071dd0ac418006ca2a1b656c1231071b40071881c3c0718c1c64381c68071b01c761319750ac11f606df40101c6a06eb2a3654a81a65d42b047cc1b7a001c3322bfeda549041924063fc7b8192236d071894aa5028106feee3694a8137000036a50c106f801afc06be8067873606bec1bbf06be4006fd01b680c1c67063dc4b04ad9ddcd41b6306d9c1b2e06ec81bbe071801b6e067e5e901c3f070affb6992417360708c1c3b068f4cb42b0cb819b606a8ddb83b1dc1d8c3b401f106fcf2ea50241071881b6406eec1bba00193b06fe43fb72201070e01c35dcba919058a8183b069d81c3206bd01b61065e0d73106fae192a46c1 0x1064981c77070e8182876f069d018a90be100327065e88070cc1bb800d9423041ce6071d41c3806099db41a720629c2f1fd218e486c1069c81ba0066ac1ba1241b7f06abae1bb52c100ed4250407ac068d05881a6a1a97ad070a019f777c541ae032200d9655041c6a065d2597652c1965dc4b041c7b070ac1bfa072fd98c1b7d330141bb0071b8af15ac1a66069ac2d44070c5d9b253b4ac1061fc1aa77ec963d21b041a6a0668c02f94b1062841ab776706ab80068e21e508281674068e01ce4dc421090442f64ae061f81ab406aadd903d11df2a350ac1a8c942a041974065e80065b81ce2065f01970fed4209041972ba9ed4b07257b52c1065c81976065badf254e81065d019700095327041ca9d9521090699710ac106f8c02671e4fed9549042c8b0729432994e01072941ca6072a83b72e201101a28665081cad071e14070d41cb506f98009d072c5e23f278072d11a18001bfa072d81961072cc077f06fe41c6a065801bfa0c1c75072a81cb506dcc1cb83a1072c819761a27e617206eb45dc5cded81a35831920b045f41aba06ae00f96542906597e52c1070cc1aea00029950c100a654504477806fc87c61f250e8106f90186d072882e5f981ca1)) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x100765340439d94e01066b01c0384c0098421041aae853942b041aa97e9181d2d6ed081ca00ef061c01abe00037251c10c1ca6074bf6a1502410719dac01bea141be726206f84db01b01be6071e01c81d2c37d001b2907f074c8b90b801be9101be60ba0e0001d26064b6152a42c107191ab41be7863942b041be306f901be2dcb8649041ce00738c1b2507b0b601cfc0250c84174d881d23063a81d216f7081b23365066e01981ce106a06fd93e9efc1cb406c81fcc1c3206bdc1ae6001cfe073f16d41cb6070fc1be20dfec1bf506cf01ce023a072cd3e41bbf070c420fa06ac062b67be0690077c1ae406bfc1af506bf800e242506ed89c81bbd401cb166a070bc02a109c1070bc1ae32478874285124420f774406bf4006ab2614c42416601b106c841aff018e10868163b821a059886cc6dc006f99ed5fa614e482c106cac1b2d001c7275ed94a05dbb65281073e43f9d4e01069f39ff69a8106abbf6a10a41001a6c06ce41824069b58ee90a810edb63806d97652c100dcb670432d94e011b63f50ec653807fb6a124106cd72fb69a81ecfda6a052fc00c2070e81c690a9070ede901ba3069e01ce10649dca81c786f877e01efc1bb91fe06e8c1c74 0x46e41b74008d0fe018f03fb3c1c61281c2e06b941cff4802194c4106ff93b85d93b041c7e075bc1d6d76307095d901c281b6070841b710cb85180456b66bc06ca41b2606bd818240c76518071db692c1060f418f84a875cb83a04006e981b7f678851920b05ffc016f0ff06cb81be506e8e1da50ec1070e41d2b0ea069f81d720f8462064d88dc7a41af11bb3667bf7e00c1d670bf074bc1a210e20608d3fe17650e8106af12c81d332aa001d63075841cff06a9c1d202221e1061d01873763063a01b3108af41ba306d8c6f818261f9436008f0381ab01b79001cf606af81bab7e606afc50758c5b01d61074fc1bf9061d81aa56ef06ff01bfd105a83e83d01c3565d943a041d2606bb15981cfc071a41cfd073fdd801d7306cb81d6d2701f685ba42a050c86c09c14b09d0006ff41cee071a81b6f075c01d6b01cc6dd724ec1b76c93b04206fe81ceb0719c1b6c075b41d680058c3cc3b41c2e067d89981d240edb738042d42dadf6a1681001ab9067d01b2a87c942a041b73070a81cfc071881d633bf0649c1d692f6073c41d673e0c8d943a041cf42fe072e03218ca01074e83b20ca01cb8e96b07b23e5ac1074894a81cfb001be51f9073a4ef801d94c81) (cond (Nat.blt j 30) 0x10eba878043eea1e010098547040261c8c100987250661c842410098735042e9d960100dba9304036ea54100eba9306ebb72681dc96549058e01a3300ba75204dd019fb067f0c06a981d64076901a3907685ddc19a806e8ccf81d7f201c3626a074e90bc1cc1d031d94e01075f019ff635074d81cbf071882070fc307d5b02f417806ef01b3006ef85e838001a816a001c3d734638542a041ebb6a15241060e8206be41ba806be81ba9001d2e061b41cac06ec40101dac067f468c1c32074a9d06ead8f41c2a070d5dec3fb61a01072a86adc9ddc01bb1062b8789dcbb690ca4106df1a901d3672e06a88e6a806cc81aa5772001b3f06ed132b3685880074e81d3b067074c07081b78061c41da1067e4ccc1a3306ecccbc1da3001cf2074d41d7b074c8206bdc1a3206ec81ca3068bc1d2506984cc8abc07b1074071a41c6608ab8ee01a2b067e41b2a0749c1da106ec41cb1067c9ef01cea06da95b41b73001c3206ba41d23581c7f12775ba83a041c22067c01b3c071c81ca3073a1fa42ec1bf0075d15ac193b060bc6ec1b7106cd41b6806cb372a0ca41060a41864001a2606d844d41ce532d682073b41d302aa075d81d2d4c1c20072841ce606fb81d72 0x100000003c1000001f0400000bc1000005f0400001fc1000008f0400002bc100000bf04000033c100000df040261d941000004f04032ea4c1009865704025950c10096545042ea1c2010ba8718042ea1ca010ba8738042ea1d2010ba87580402ea1c8100ba8740436ea1e01)))))

theorem ok : empty (outer blk 31 700 32 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H1]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 31 700 32 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v294 : CC8.value h 294 = h 1 2 6 := CC8.value_turn h 1 2 6
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1385 : CC8.value h 1385 = h 5 6 9 := CC8.value_turn h 5 6 9
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2219 : CC8.value h 2219 = h 8 10 11 := CC8.value_turn h 8 10 11
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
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
        exists_eq_left, v18, v3021]
      cases h 0 1 2 <;> cases h 11 12 13 <;> decide
    · revert x7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
    · revert x8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 9 10 11 <;> decide
    · revert x9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v294, v1385]
      cases h 5 6 9 <;> cases h 1 2 6 <;> decide
    · revert x10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1385]
      cases h 5 6 9 <;> decide
    · revert x11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> decide
    · revert x12
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1930]
      cases h 7 8 10 <;> cases h 8 10 11 <;> decide
    · revert x12
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2219]
      cases h 7 8 10 <;> cases h 8 10 11 <;> decide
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
