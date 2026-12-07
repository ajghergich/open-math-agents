import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1

-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2: part 2 of the decision list in reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H4.R1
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,false)],[(1385,false),(294,false)],[(1385,false)],[(1110,false)],[(1930,false),(2219,false)],[(1930,true)]]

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
  (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x100f986507fb6502410ba531807b6be62c1ba8d94b043b699601a63d92b04b0753208042d4c820100532020401d50d01a75c93b06d7298e810750edca780729b652c175a643a040614ea18a810b753180721b64ac1077002e9d0e010e5d0c4241002d50c6010a7431806d721d28198743290400087645071db652c1987420906d71d8e8153a742a042d4c860102e9724ec1bac875a04294c860198753290409876429072e990a410a764380402a19181009643106590c42410a84318077250ca410a543180610f24ac1ba5c94b07f72482410feba5805a02df619681b7ed85a07b63e5ac1010b75c93b0721b64ec10753218042a18ca01963210904075a864a0661908241cb86439041d9086010eb8658066108424175a842a042dd48201b7c865a06dd7252c1dc8643907f7250241baedc8a07aff722810feba780400edc968043b725e010edc9880725950e41965c43b07258c8241c97510907261d8e410a87518041d8c8601c9875490710c842410754328040321540b041d94ca01865943b04a2eddb252c10764328040ba7c96b0429d8ca019876309061da50ec10064301077250c2419432109042a190201ba7c94b04021d91c10a743280661d0c241 0x4800dc93307724c4241fed9309040258c441482a18c6012f7218ca412459801c02e99501bac865a043f802e9d981c86d94b043f87066d942109045e44ec00b8102f44c43add460100eba740471540214e50ac10e253a642a05ffed920906e9b252c1baed98a043ae99601003d4021908c1dc864290419f2ea10a411320670a00bb002a190e011280f50754318040987d96b0766195241d965109041f005fe61d924100a764304288707907a07b516320a041f028c1f41fc2902802bae9b652c10a40ba631805d6a18e819863109040986510907721952410b7651806ddb24ec113734037250c1dc94209041d18863942b06196502c1076520806df218e81317650a0614a502c171f73a852a0400076436041d8c8201062f98654906619502410086545041a66190ca410e70764318043a2610c42410e9626194ca41076531806614c424130187b65086410096403054c6502c1865942b04c5d90281b7c953a041d9486010a87318047521940b061ce54ac103217652c162df214e810b7321805cea10a810eda738042e9cc601a75d94b04c5d5028100194c8201483b1d6a10e8107aba8c94b0400a865180402a194810a8653807e5944241651940b06594c4241) (cond (Nat.blt j 3) 0x11302251e8133101f01f4016222c16176a843a047b479888e614c824107a005842a194a011620a116496521090402594cc100965350458a594c8241cba93090418002614dc10075310044c4a98432090460c18c4d7250c8241135006e45b86ef50c842411e41b9c86d43b040507995747a06d86e08907d46de9f250e81b86c43b0478c6f079400543218047c99650ca8198321090440b75218046ec6f02fc6f87f04cd4590c2810a41b41bc1e01b61bf01d6a4ca8175a832a07724c8241ba8c93b040003210504150c82010e5164543b7216010edc868043b721e011b300ca87005a1b4072a7c963a043add9601283f43fdd121122cba940905f185fe14f24ac1653942b045d06b8696e1b252c1cb86429042b1c0049dd6a50e81875c94b045ac0cb86549047865c94b04e0b81c80b00a60a76c3ae18e01631940b046906880302b82be619506419865429041f01f43d81f890b30076534042ccc55082810a91730c015084011740b81b20b507e005d42ed907e0b40a10b70be9852109061ce50ac10a20b60eba738041fdf07c0ed006b02a84ec3806b42a42a000e40e50e60096513040259454106b651920b059464c2c10e5dc95109042a14c6016545908281 0x41b41f370c84241070875932b07fb650e410ba13e27427a089e49c09b860c4009d48590c2810a862180721b4cac1b86c32b07f4c8424126a00fd93507aff66281006e839099c6005320304327e749ac2d97121875931b04017b208f0290aa82ea1f250e81002d02d45e4623a1ef267138102d89aa17250e810bc26b431920b048bc9a4012f140195084103661d4e411166802331e812523f2600ff0754218043fc01bef987539046a87888f46d85c449491b81272e1d6486c100da64504490b30012e169865921b061964c6c117326f16d37724842410ed38f40032509410a14069121af205a079c9dc8a468c89c5a81bc2dd442010b7431804381d690c6810a70f6b7eda4a043ee90f64ac1fed921904007126207322f07822d0048261d44241cbad98b043b72d6010edcb780403b72d010fedcb8043b6e1e010edba7804036ea041071544d028c4d42a04905f8498b0670054322048dc8e88ee19660ec1067108ec88c8f26190c2411458019c7069cba9329040260c94d93b048550c281d932109044ee1964cac1004b54004320304010c81411f122d101a41a87f01e01ac2907f86fc1b08dc8a6618c8241632940b041dc7e47ec00f60c6f03e88d21d650ec1)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x44b3e4c84241008762704c076381dfb63e4ec1a7d832a040007642204bf02e9d0a012fd129f650a8107125c864c2c1186d80f942109050864c2c11b3864d93b069d364ec10ed86580485d0c281ed8f94b041a29f610a81007b29db652c126d2401f62ca104db253f4ec10a4985d32b043986e83a81f4012c072064985f43b043906e03a099bb67d0ec1267072721940b043b69d601a7d932a05c004b0be8ac0ca00082f86c83889801945a87b868801bbd98632907658c424117f002f03b2dd6010b9cbaed9b07b661da410002a1d4811af3240086541072ea152410b1005210104014840c1005310104014c40c10765108042a1442011bf0a85208041d94c2010a95308042a14c20100875270439c3a8021d4dc19872109042e9c86010770da86580488050a60a4d987649041ba61750ec11f66190e412e50e827f001806b803725141406f09c0ba02da1650c681231dc4310904a9c827b2b8d985329045b01f06aff7250a4107ffed9429045b8aa822a02a913f17013e1000fdcb8632904c590828113b00c85442c1275f432109042e89cc3c0a882fc3c4a909e8a8ca87727d0ec1321940b069f24ca81002f4ab82fb661d52412bafdc9439041ef25370ec1 0x4c80bac2a4bb1d7038800a8642804a980190c841379f96432904d88de4684ca81eadf61928107a26d3a207e26cb7ed84a04b843d92b049e002e20c00600e83bf003b7fb64ca411a21a30c39403650d413bc3ea002dc9a8af801d90d012be3ba2898ed7218e81631920b07e58c424133f26e2fd537642a04bfcdfa19364ac10baa7d863a069d364ac12eb317420a040008763707e618ca41987310904bdcb982cc9a7d843a07e50c42411380a62630a4863d92b0401e736f9732109046f4db42e9cca0118ee43e82a4eda1b650e81a7d943a042a02dd8ca01cb7d86b042a45b4bb400b54328046d42a10ca0157661d8e410e30af2630a000d9835076618c241217630a04e982aeebfb6681d96210907fb4c86410fc16e0bb0bf0f9984fd3b0483c3b2192010fecb5807b23f4ec1ecaf98b069f20ca810eca75804086c932a0721bb4ec1ec9fd3b06ebfb2281004c889aebf662811321350e80683753ad7219281491ebaf98b04acc021d94011210086525044f6197652c10feb758041ac021d4941fd9210906618842413428e9db64ac10a30b7621804eb7ed86a04c00c8403b64d411e5fed3209058864c2c10bc0bb004abe6190e412a37c8864932b0402190941) (cond (Nat.blt j 7) 0x5900fecb404029d448165a0b3b5c843a04b93fb2192412f8dc8420904be03b21d601758421a0402ca9843673f63f4345b0fed726100a76340572462b51b34363384382ab2be3ff3f0a5b873a04007d32207e3f550fe152ae0ab1cfc000730a52e6ba7c93b0429cc8601181e8bfc021d90c107a3f13f200a764404f3f33ba40aa41c42983ae1d6010edc848050b8bd4fa4033c3eb3e93213a33a5109ee1db252c1876c93b04cacb37f2a9001acf80dfc3b6e960118bc003ae9501ba6d93b043ad4c60126d721ce8110ab0517e2ff2e107a02ebb71e811661d8ca411370a7631806e9f652c117c3af010b0298c8601132439876d93b050f6ebb61e813a632d07ea6d843a0448800ba7658044d802a1d5810ba7528042e9d4e010eba7580436e9d6010ba75180402e9d4810fba7580401d948810097525065d484241007653204025d4cc10097535065d4c42413eabaec98a04036ea0c1007651206ebf262810096525042a1486011f51f82740fd0ef32f068223659321a0521b52a90a51b61b81b9fed96590530edb7580721f65ac136700a874204db462ee34bac292196506c11a30a43f2865d93b04284ccc021d4d41fed94190429429828c3b5b0e40a70a8 (cond (Nat.blt j 8) 0x6dd324ac12ba111fd2b661d50a410a542180404ac0bd0a60eb5438046981c11c3723e5ac1ec7f96b0661d0c6410ec7438043add0e01ebfd97a041c469f1d364ac100388032e9d414f20da76580429d942010a765180429d94a010a7653804029d948100a765404036a1d0133e0ee2e12e22e34240a754380429d486010a7531804b8c22a52a113d1e54e80019cbe1280bbd3951fd39c2950c2010b54308059650c281139f987639049f10809f508872f72f84aa0a02f133c4c8c9907c2350096211044f05ecf27033dfdc9309054864c92b06e3b65a814a7a5b864a051b40dc87639050c1820284da48b0e8c3390453ed931090401d0ca1db652c11c8ac31d886010a4364202e988601175a6d832a045d803631a61d90e410a6430804894cfc900c9435061da4cac12bf0029d906010a7642806d71d9281864931b045a45a0c984f89d05a8dc829d88601c76d93b04b8a96dd928176c832a050df723e4ec1ebfdc7a0400b4704be59084241710e829d0860126b874932b0402a70a60b723a23b00edcb2048f1432d32e4033345d0a36590ca415c29cfc00374423421dc8764904306306717800a643404ca0030189133c2f71be008643704bd0fdd0a43ae94601 0x721ba4ac153b54a862a043b61d6010b54218061d364ac14f80002d50d01b5c743a053d53d805a80610a85255232b743b12433942d33a0edcb6804ceccf003fb64c1fed93190403b6e8814b93f5ba7d93b052e84c429cc42011024611620d0012d0ae418c1903bc057f1000a87538041b42bc1b9a46f6ca2b653623e3f90be3f71620c990b013c82e94860112d7250e814ef15d4e50ac15cac8553223a0ba4ed13e189807000250c9412e00b84e813c4ea4ec0b531080549742109054b88d93a48f03b694e01a5d842a040987631904021d8d411340a63108042d8c4201216310a061ce486c13b3131126b6c743a047d42b81c03894908b29b610a812310003b2e8c13ef6e6190c6414e59876409053889d838cbe0be423eb2c3904944a404254e8121d650ac132d3e1076536421a0400e94ba00ec984053a438ffb250241fec942905886502c1876942b042b0053c3e153121a640a04299086010a6420804da83ae886014f1bac942a06eb210a811f73b3009421307723e52c13b02bb00c93250424a9152ed28829c00a7532804029d4c814220eba53804ea401363bb0be0a44ae643921b076590c641f964319042f028b7250c6412b100d9765044ab2eb65ac1)))) (cond (Nat.blt j 14) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x4025080c1f98631904be12d4ad49d0ae4afc0115908d880f3863941b04dec990800cf8bdd2d003b65141561233366ed94329043bd94e506c1659420a05894dd82d7fb5082415f6c86d42b053a88f4012e5ff1e512f1301311321331341352252233f63f8138145b46dc01950c410643218044ac150c420107e24016e1b4184a48c94d4184b3b54a91357cd3cee08d0e442851d428925791b253898732090431e14d058c82814401e0552e88d98a5d863a0528d6ad21e40000c84041659310a0575909c010c8101d96543907e5950e410043100043c003e5d94165aedaf97b043b72d20107200edba006d321ce81465072b54c93b046841c82d5042010a6546321a0571afc75d92b061cf64ac1b4c763a05529d8e81b4c753a046c31db64ac10eda548054fd5d44e01bc9d297618a810055310f71800b43218042d0c42019654329043cc2001e8681c1ea46f1721380b60b70b81731393690ba1e34f50b0ba7c92b0590f24ac1cbad97b06ebb65e81baec87a043b71920136f37200fed9505ced92109053c3fa4842410be414b81904742a82d21d7652c10650b417da5d864a0558c052c5300ba54380452382952a1ca81a54d92b04b801814e9c86810003721841 0x42d908601071632019941d4c42015a6006532507e594ca414e60775e04a15e53ebba92109050e03e179d7a194f24ac15e80edc65804266b152c58ad9a45b59a000ff52a5f463a2b66625f222413b42d854d92b043eeebb616810f8029f2196816665ea4ac0b754380402dd4d0175a862a059869d764ac1754a92b042dcc420132f63d5a863b0f973a621a0699364ac1b5ca64a0729b64ac1014bcff0b62f009a09a49ac9b02e9d420126c00ba754042e9d520126c759321a0401d940810e527506c0c4a4ab40190c4c1019901d8c4201193f1498ee8db76594ca41965d43b047bc7ed6bffb50ca415202a8c86ed4b0402a2ba8d93b042a0c8601249dd3f002a191011e42781620a8421805680fd02d0bc568c2bb21364ac12f433e0b12f8116e4bbd6e82f56c96d17e1d2a18a813c2dd086010f52761ee277002f83842f03d0bd14dd88681019a14d96d42dd90e015ae1cce15f003b6a141987f96b054fed864907e594c64100dc863043b09d80286d93abe6190a412e32e7b7edc6a0440e9537421a0594e486c12770a302d7190e8126fc64d92b0618e486c13e6001d9082015ed26e5ef5710084325047c46e4021cc9c100dc84304d80d8444af2f12682f4) (cond (Nat.blt j 12) 0x13311604e81b266c5a60e5162654c93b0458add324ec10e40ff0a41a71620edb748043fadd2010b74108050f0581952486c143c4b5175c85d92b0718f64ac1665b4c853a06d3298e81142c0ff089551cc86813b513c547621a045f0ecdad29f618a810075bfa75c63b069d764ec100863250598c3b69d2013ad0a374a621a0406b0853d92b05aa14841e01e69d724ac107b3a963eb4ca73a041ec1f804fb0f9640006543704bb94f02dd94e016285a62e46e60a45aa5e55e653a0086543056d52a95f8df3b6fe62c162d3f74ab545d4f5b762e37e6ec109b4eb51d8e897f5ad17ecdfc1c002a1cc810600731ab181d11f47ba6c92b0406ab6ad63a842a043b698e01a65d94b042e994e01baed86a06ebb71a81573c65d94b06df194e815ee73a642a057bd7c485d502813f83a83b23ab3b1017f4bbd0896b0bb02ed78485d942813ed5ad5e33f6851940b04191791cea14681a7d952a057a400673e206647656a13f478479fed954904586ea3656c10a8543804d5fe4624aa63b9875319059d0d917d998d7ed7f0014c40815ae5eab65c94b069d7252c167a6784665ff0feb658057f0d919d90f99d448dd6908681ca4d92b06d7290e8146643cb6eda4a06dfb69a81 (cond (Nat.blt j 13) 0x100d98750721fb5ac124a810d972109044b18ddca02a1c860100a8750058c9e81cfcde3f508424162442787c942a07b27f52c10120032103056b4aa5950c82410065433041a86a06a402550cc1419525cec1654983b04b91aad5b01adac5cc0f8d5fc025948c137956c52f6230a76b372e0097527050ad4c13947e9ce17d98f15f8888946e19dd1df1dd4ba0bc8bcc53ad433c932109047e8cfc6a8d807c10d1529cca81a5d832a046c400cbc07b5b94033f3670fd42a3f837f2ed1ec654932b0551d8ca813a64404725784bc531005b4ced933a1b1006543505b17917a654963b041d0c86011ac6a267d67e71d6a35e036e5225f63f407a6a63a117c5241ee6a85e212117e17f7cec01801859d4b754a83b043007653105bf9acdcedca9bdd7941c17917c8e900b75d93b058941a42dd502010b75418058901a5952482c19654109045e57b1a6a174a631a0400eb0ec438a76d93b050a5cc801d8c5810ba74180401d90401129cf64ac14ef5e551906482c117001716f0ba54180505cc828154a863a05488013f0610609654309065950c6419865439044fc580584850c42810743108045cd98d49199002a1950100d98650599ccc948d3996e8ee1e66a365 0x17f57be7f7020e5086812f25bc56c3660a53108056e97f0ba0f94ef9fd1eec07b037e3e37b243c3263a83295b93a966b854c92b061d324ac13e232c0a874380696e1d281743c92b05ed43b71d2017eddc7f96b0407ee7f0c96210907261d8a4137701fff2e9d8e41cba764904183259502417eb965c64b06597252c17ef7e77e80a75408047fb261952417eec986329072590c6415ec0ea865805cb02a1d4a016a9965c42b072594ca413ecc98642905dcb25c842417af070dc421090725084241fc4210907261c824100dc645069fb71a81ba7dc6b043a9c82010fea75804e9e9ee50a81a5b863a076e7f12c1b86dc4b07abf6e28102ebb726817a8dc98769077259524100dca81040372e0413bcb87c96b06ea325ac1310575dcba849055cd3c52f7f661da41670559c4036614c100d9845052e72ebf66c11e45ab6ecd8fcb5a050ccb886e4181023b2bf62c11282b0d98431905f6677386e44766190a417b14347704e74d8d95a7c942a04056d5694e74b36676684291be6e56e60fba65804af06cf6594c641dcba64904484aa5bd9cc8e91eb00400321d9413b332f66ffed964904036594c11b7965d94b055f41edaf98d7fb5952412b41ab4a59750ac1))) (cond (Nat.blt j 16) (cond (Nat.blt j 15) 0x1469a7b932a04fb36e7f0ec1b86dc3b043940503061c41873061e02b8187a7bc0af67e723c9631090400e50e60e90628cec4ed4ed8edc5ccba44acac8acc4ed2a59e9ef4010c840113b0a4321804fbd298ee8eef2e9d0e413f3300321d8c14a86b36850a741080587e1d24c6c16c3ae1d20118013c0a854180615324ec16a86f42a10096313050fd1800381827501860fdc93290400944247f533d3018252b23ff43c35180e01018b654931b05fc5bb8027e0743a33a53a627f659320a051d59a19a59a91d8ea99b41c02cc2d02ddc1601611622a02a12a21630a4310804ad4594dc4a90a47918f3029d50601185a9bc57f8ddadd724ac13640eb75480527eb00eb8740542aa5e53e82a64fe00fe9facccc3ae952017fa2a73f4322fec932904c8ee9b24ec1019ed9f19f4032a140148700a75420695324ec1cba54390661d50e41fdc931905fc4fec182a00d902950420113a5eeb85c92b04cd16875c92b06e9324ec10eb8548042a1d52010feba4805d5324ac1060843b71d60154023b17e36e63d27d66a66b66c00c876104c7b93f25715313343fccba632904f9802a18d812bb0a8310804606406500c4325061d710ac1876c42b059acfa4e99ec0beae9710ec1 0x123915b9c18286e82be72d4f66a00b46a172c0e926a062d83ae14e0126a677062e51b96e6df190a81dc6f94b0407307310dcc818b60092bd67b03f725524162a062c60f254a817e97ee7ec002a0ef818b16772b52b97ff72d72b01ae1c9b2ea50e41006d06d45f06d8290bd86e09bc1e49199fcbf8781a859d018a9863c92b0404b232916b17a1b42f216c17b0a21b807767d67f0629c3176b7c932a059a51813c818a806281be018a2062ad8bd08c5956b001c5e9d2a18e810818a673f1418b52f97a711bbcba006f5874c93b05bb5ce41a41b018a7075410804187d061ed8802a1906012e40194c84241061d1a8d5e45a01873b7c632a04186eb86d93b046b818782320628771be4ec10129c029d94015384a976400cba7705013a0c3d83dc3e818b43e23e713c1a52e316c13e4b86ab4223b5061b9484fb50a11b59bc186d062d50c90cc267d1624722eb46a6ea331061ac58dcd81ac01664241646234333b742a4bc47146d0ae56d3f40618c187c003b724e01061f4187e061fc4fc18a0c987649042e5a982f1f9c4f12d25970cac1061fe59718ec113b0096321042b17f3f0c842410628c2f4186500dc6350418a90a54328044a838438b26190e410be0e20e3) (cond (Nat.blt j 17) 0x41936064dc5c7261d4e41064f4187e064fc1937176064f818ff006a06a46b019667257b60eba728043ae9d2017ec064b83ae9c20127600a8722055b1ded3b002a1c0816760eb7218041f8db079a1e4c4281879320a041e9dc418b40665dfdde85e99e9c18340608dbe018353e16fa18706b060ac02194d410ec86380402994c010619508d0d5ea9ce950a81424063a00060b18d4182b064d804ff06088bacca4cc9b9dba0a8c1935076430804a062e418310630eb65380418fb00eb864041e41d5082016bb6adfd941090418f0063d17f0196df210a81ec6f94b050983b194e01ebfdc6a049ac0060f81870dc8430904c841877063bae9b212c1063ac03ae9901b64c92b043ad90e0101bf8183e1fc060fdbfdedcac94b5b89b8db9060d3bc8b9e9caed6ec18ec2f97af6b775a621a048ec0006432305fe1885da990e817b101f9018bb2783c9e9cfcbc018e76b2ec8f96b050a4395ac818e70d6d19edd9c03ae150173e427531191fdaa001fc00d94250403b215017a20ec5438054b51eda92d5324ac1c54d92b05087aff71681003b720e0172c72d72e00cb87005100765360418ae26b0eb753804aa018ea39c94abca00a8632043ae98e01cba65490402a19581 (cond (Nat.blt j 18) 0x400002fc100000df040261d8c1009876504000013c100cba9504025d9401009865704025950c10096545072e59524100000cf04025d51c10098547072ea5524100cba8304032ea14122800ecba1052a003b7298100edcb6043b6a1e010edb968041f32ea18241cba8639072ea1924100ba8650772ea1a41225008760304021d8cc15740eb77a1ff00c965304032595411bfc9654290419a8965c54b046f86fc19a50669803b7250119fa4c85d82c1066c02a1cca01066c261f10ec17ad066ac197f066b1af419aa062818126060723965dc3b0407b90669f2590ca41694758643a0419a6065a13a0bbdcdc19c6fc8c078c3b710a0100dc54504791cb95dc4b043a994e011e10ed9428046fe9fb716815eea371ac11e2503aa1ce01768a7b952a07abf65a81c987319047832548424100fd945043a9cc6011bf062948929ed94e81eafdb6a06d9750ac1010a83aa1d601975c63b06a3ae5a8123f718ca41ebfdc9a040064a003fae9010fea87806a3b65a81a8edc6a06597712c12819690659c680ffc3ea1d601574975c42b0725d4ca41a8feb6a07197486c11a0063bffb484241064b296d90e81b64ed2b0402a96f11ea17c987c42b0400b347e66e0c1934 0x100000003c1000001f0400000bc1000005f0400001fc1000008f0400002bc1)))))

theorem ok : empty (outer blk 19 700 20 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H2]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 19 700 20 CC8.ok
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
        exists_eq_left, v1930, v2219]
      cases h 7 8 10 <;> cases h 8 10 11 <;> decide
    · revert x13
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1930]
      cases h 7 8 10 <;> decide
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
