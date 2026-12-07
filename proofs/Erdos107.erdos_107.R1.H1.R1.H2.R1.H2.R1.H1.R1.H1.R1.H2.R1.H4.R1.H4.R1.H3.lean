import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1

-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H4.R1.H3: part 3 of the decision list in reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H4.R1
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,false)],[(1385,false),(294,false)],[(1385,false)],[(1110,false)],[(1930,false),(2219,false)],[(1930,false)]]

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
  (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1521940b041c000a90ae865a94b042e194a0100b865406594842410b8521804000d96550765948241d9521090419800bd00c965306ebb72681fdc6549043faea201ebfdc9a0407365950e41ba7c96b042dc2e9d42010b80750af7dd52a4ec187ba65a0421d50601003fb716010fedc88043fb6a201c87d96b0769fa5ac10c8741804321d0a01741a90b058c5da74a043150860103fb6ea641fed9309043b6e1601079b74d93b0616e9d2810cb742805d0aa42c10325950e41c965209048550c2810765218040854a93b05952a4ec10b854180421508601b8ca65a065908424197421090772990e410b87428061e990a81874a93b046217430a040185872940b0485d4c2810b87218040cba9409072ea50e41751940b061d650ec10b87518040dcba9390772ea5241876a93b061daa52c1217630a04a863a90b072e365ac10b863280406b2e1d9241c9643090659710ec11b10c84241036590c241965d43b041d90ca01d432109040a43210905575ba43a06df650e810edb758040d96540905952a42c1cbad96b042e994e01036bb7268100eda950772595241ed9654906e1f25ac1cb7d96b043b72e201001d50ca01327541a0650c842410b87328061ea50e81 0x42f85a61ea54a810e8137865942b042e1946010c1887a87c42b0419c0539421a05ce50868187a953a04f01c7c3ad946010fb65180403ae5901383b698e0100dca67044ed42109041fc193ae7f52c10e8001ff19750ac187a653a060e994681b8c653a042e1cc6010b8310805cc6502c1032e98ca4100a6534041bc1c01c41c81cc1d01d41d800a30765108041d9482010a9520806196506c1659421a040259494107f00421050771084241621940b041e659710ac1b65c42b042dd88601121a87c96b043b72a201068503ae1d60100b8754042e1d4e0100b87520403aea1010b8510805d4e50ac1ba9ed4b05b0b5320807fb5082410feb75806a1f50ac1b7eda6a043b6a1601a63d42b0616988681b5ca63a0729b50ac1021d6506c1875a93b0401d440810753218042e1c4201653942b061e9886810fb6538043ad94e010b8653806e9b10ac112400fba640403ae9901ba9fd4b07faea5241fd42109043fae1e01a65d42b06e3b69a81018ca502c100532010402594d410765308040321540b04c86502c1076532804a653940b042e1c82010ae0ab217650a05c86502c100521010596548281009752704087a932a061ee8ca81d932109072eb64ec10194a502c1) (cond (Nat.blt j 3) 0x42e1d4a010042101061d6a52c19654109049b8014c848100a5325041882a86843b72de0106f621e950a810b79872109061ea50a8187a652a07e5484241c9421090765084241a65c94b0403e59541b86c94b06997652c10edca6807b63e5ac1ca5d94b06df294a81b7ca53a043adc86010b73218043f1ce190a81feda549043b61ce0187da52a0401e800b87220401cc84812402dcc941f9654090489402e1cd810da6528041d7b6be5ac183a652a041ac01ff166217540a041dc6f801bfcba9419072ea50a4100ba9430478c025500c1009640304025508c1876942b0402e591810edcb58043b72da0100edcb4043fb72e010edb968043b6ea2010edb87804036ea44100db94306ea7712c1feda949043e01d8c86010a93218041f06a5946502c10ac0e0875942b043841d94c601347b4507b12c780254c9c11a4064217640a048da876490553560048259750ac1181d50860175cd98754905e2c3b660e0100b8734051481ac00770620e007a0a5744abadbf52c1000365d941a87d96b043b6a0e0100a983004c0a9731804025d8dc10ed973806e365ce8100a96300403b651410b8321805383a952a043b43ac4f0c5d482816d8839421a042c9200025cc9c1 (cond (Nat.blt j 4) 0x10752a730a98d38fc5d843a05a4180b74218072df652c1071cbafe9b041cbfa484241d84e92b040753a92b072f69d6810cb543804c27dc5da84a049ee10ea42c1743a90b042e10c60136590c4241643921b049ed92109054dd08681c53d92b04314c42010001d508c154b862a061d2a4ac1862a90b042e1d0e01437620a0400875438044a802a1d541854a92b0406542109049e8010840c1421a90b04015084410a90aae94210907e50842410b76428049e00290c941863a42b06e9b252c1ca6e94b05906a42c1da6e94b05d308c43fb71e010e72a52e10b864180441ad0741af0c75418053c7da65a040178179243f2dd6010c53218072ffb6281c5d863a0761ba52c1008c5700dba430581c1a85c45c94dd90a812a90b5321806df690a81b5ca43a0432dc82010b42b1002dd506010075434045f594e90ac153ba42a06df2996810edb5380418ad7690a81cbda65a0432d486010002194c010d86538045e49f49a2997e52c16c2a02a7b63e9ac10abedaf94b043b614e0100dca430617690a8187da42a06df290e811b8069066b85d94b05ce150a81004947f80195094100654270401d948810b765280436194a010086522046b001508081005421205486a42c1 0x11ed2a900db86704dcba92090402ea4941cba21090482ad1741f8db654290422b42b32bd2b72bb20065a943a0594e886c1431920b041d4c4201009c89d49d89f3faea4a41001f8c0a01ef2b516b2700003b7290100edca607b6a1da4100dcba1040372a4c13ad3afca7d96b043881d908601073329feda929046dc1d01d451621e60bcf96542905952a4ac10771a2b8da65a0402632640875218049909941d001d94c0137c0621ab302c82d001d90c01743a92b04186d729d281a87f96b045e82d5086010b54318042cd0dd88681edfa85a041843b550e0154da62a0400710a15819ae3b71a8121887a643a045c7fb698a411fef96210907e594ca4173a621a04392d729ce810190aa42c100a642307fb690a410f4182fc2d4c4201007532104c5d08281873a92b047c80b5c643a042ef19364ac143a920a07fb648241003584f8400cad0f96432905413cb7da64a072f6992816032d0860106d06f07006e0b86218050ee18a81621a90b043b6d0e01b4da62a0402ac163dcba929049ccc80cd21daa4ac1864a92b0772e14a4122e0b864380402e191010b85438048e3a590ca4100964310590ea4ac10b8421804a97b650ca417c395d6e992811eb240150c841))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x106000dcb85045acfa05a83b21d60117fecfda8a0468369fe5ac10ee0eda748040b5ca64a043b372be5ac116e17b1791631730ffb5c843a046f721364ac11baff7228110cbc042f63ae3e5ac126d12232d0e616917617413e16eb7eda4a049a43d92b0614ea4ac11b40f21b6ca4d92b05ce90868185a421a04ba0c883dd45cc8281002f01fc4ac5b85b05982e14c601350fff6595241d96532905fcbaed9b07aebf66c11aa70c805ecafd9b043b2a1601b7eca6a05e069003fb2d601b8fec6a043b3193b4ac1009d6e3b65a812fa6038699364ac1517420a07fb6486412ef85a921a04006ecba9219043cd90e482c1654920b05952486c1876921b048b478819819d21be2e32e43e62e507200eb98404b9801d94401753920b05d4e486c1b7edc6a06ea7b4ac10b8530804d93fb4842412b9965d21b04ae4986dfb65a812e6fed94290616a50e8185a643a0418f29b652c10763108042ae98f486c12e3002dd50e0123007541080725950a41d9654290769950a41641920b04aa88cc5a4aac8d372990a4107883a641a049d48b09d8c5d5028100036a19410eda648043b69960100eda84072fb6a281643a90b072e990a410ed86580403b72d810764318042dd90e01 (cond (Nat.blt j 7) 0x10af00af369be52c10fca6580432642663e0cafd94a049064009842bcec0aa61f2996810fd0edc878049a7217652c10fecb78043b214e0107d012ccfb42f0bc8a9cac87c899698f64ac10f73b72a223b3a923a004fc3fc036a18410be1b21b300762160418cee09fc01d50c013220754318047dc7d6595082410f30f413c13d1b31f20edc96804df8c9d084032e154147137e32700cb865052a41dc3d04d32d950a4127c105a8da0bfcb176369542c5b83a921a0479ae9764ac1557002d590e442c11e11e2cba91090772484241b54c92b043ad50e0100eb65404a0eb87380403ae1d013b5873a91b043adcc601ebfd96a07aff71681b7c543a07f6484241140b8edc5a06e3b6968107d168c54d92b0695364ac1b8c543a042e950e01331ba5c92b060e9486810036e1d6013613624643633640fb875804394d905c8280480fa9290cf8cfc19b6590ca41161db6432906590c82411720782e40f50eda848042e8da46843b2dd6011b31206002ea184116b00ba646045bc6802e9086011a0244403eed7219281405f723b65a811a92469cfbc5c520cd801f8027f0651d1f0fb802dd91010b7610804616e1c6908fda6109046948743a61b04007912f48727a 0x157d4f40d87d69d4f96a0e90e9d698ddd256f00dca63044c46e000642cc10e8958c2e190a0152a262edbf98b047d0027728e84e88ba4ba14a07cc00eda7280403b6a1811b04ea43f0eda628044986ca16a50a8185a932a0448c4fc56c01cc8401008731506d721ce812e02bf4ff0eb0094a4415e21698ca81578495d82d50ca0153e1211a80002a1c941328872a90b051f4ca2086a42c14000c84141321760b0724c8424147b0073201055b801d0c0c187a963a055b4021d0d01a87c93b0658c8424156800a874504fea1e98ca8152f23fca6d93b045e02e10ca01b8ca64a040054321804da869c40704ad37c53a168bafed9a04dcc03eea1012ee0b4013953989b8bdcbe0025084c1270421910b049c139c0190c9414e500a9426049bc9c2a1f252c100d964506a1f652c10743ea1681693f813716c16d33b170b65d94b04f310803acb42d0eb8218043ae14e0100fecb406e3190a81b8ca42a052dfb1be52c1449fcffc3b194e01ebfdc6a07197652c10193fc461107c07c88005fcfccefc021d51815c2e18c6011ed1403260ecb538072eb652c15212760a03f04f300837b1353e5631a90b0594ea46c11651ae75b863a049b2d7218e813bfdcaf94b0721b652c1)) (cond (Nat.blt j 9) 0x4032e1c810ecb878043f2e1e010cb87480432e1d6012ec5e600dcba3061ea486810b83e02b887a543a058affb2ea6411e62f93334f03b753b5e40b8ed94309043fb21e015ff3242f8fe943090431d50e016220cb8218043b43f97d988d3b431cc86011b70cb853804b56d00edba505090e8432150e0100c86540723b69681c8eda6a045a8ee90bd1e168ccbd94f64ac1b8d642a07b5be52c1c8ed65a040da5e94b04c2ed20cc71f694e813a73a1575115f10a099552e98a81332da6e92b04023f57d32232c65ba42a04cbcd8032d94e012c05643f300db85506e3694a81b54d92b04de0ffcd84bf0bfccfcd9c0cb5d94b0402d950c100cb6540473fb56f2f82fb57332233c3370d4f4d8cfb2e3690a8100c872ffb5a81c7d653a07597a52c1008c48c8cd8eccbf72ffb5681c7d543a07553a4ac100ecd3c55e8d84025948c14684f34e606a4e1008762506a6e1ca8156c3a60db87280401c84041007621204f9dc86a42c1007521207e5c8424100b752504036e6101871a90b0401d841c126dc962109048cfa5884241d96210906192a42c1875a92b04029d494100f98750402e1d5813ae43ba87e96b04f8d0f92fd0ec7f07d12961729ca810edc858053cc4b47 (cond (Nat.blt j 10) 0x111880fe317619281d86e93b04062849a8adf68ca8100ca0032dd50122e6ab4b1141ecbf436190a016393bf63b63c6605ba87a432a059feda43904b42c46d400188e04a3fb698e4147c74a632a04597e59082410074202056b0064a932a04cbc0299094140029d09c1360965f93b07b6be4ec10ec00dca33058c8e87da32a04361886010ed8758050f806d1ed9e51c98e50b1e5315326345341f27d4d56d07ed6ed9d54bd4c2d72a12812c00c840c112d321a90b044cc2e9cca017dcc6a42c1007631605e4b25380fd1225a4f932109044c888a99364ec10f953507a56e3315331fc32f5e286ca32a0489372be4ec1004c91ec010c81c11e73384fd4ac2bd5322e824aac8fcad1d46482c136d5290543108058c6482c10b76318061698c68152cdca6329076990ca411f600c2bf3545d0c28132db8eda4a054808bee3fa5a812321fe364338ba4e92b047e42e90c2010372ea46413225fc876a91b057f4fc01d90c201553de192a4ec1103fc6d51e97f86e0c9210ea4ac10b843080400f50b7632804247663626d1b5002b659364ec10076210055957a558c0007642004a8c2d17817d578a597652c15e23ef5e63eb001dd8c032e1c6010cb87280432e1ce01 0x14ed002e1d52015ea4e2799b06e826ee154cc06ef6b6547632a042e150a01004141898654932b04ea40066cba9309072ea4ca4100a963405b96a6d50e810096303040258c8c1876932b054994a14a54a94ad4b6ea750ec1ba9dc3b07fb6a4e41642ac6d9bbf70c84241722ba9c32b0486b74b25b74b06ba5bb00975250401d9448139c864c2c1fed310904e6b0965d31b06a1f4cac1116f804a1e50ca816b86ac016b96bd29dac56c56c801d94801975210905d650ca81751930b07faea4e41ba9ed3b055fe5970cac162a6a75ac5b1fed3209058864c2c15a36ad1762bd5b45a25a4421930b0402484141ca6d32b056b8ba8cece849e8adc01ad4f60094323061da50ec101a942dc1d50c2010c54308042d50c20100543020599579199978d5c41a8cb4cbccc0cc5af5afccc8c1a624cd3fb69da4163a4ed3a66a14740a60ba57c37b3ae6b44b637c1610b74308049c0ce801d0c8c14e1cbda74a04dc1a8432d0c20156037c986210904f98cecc5d88281071018a12fced8df99e02842a50c20146c0a13a80b2cb8d94b04016d062174321430b0401d8c98107f659432a059b19d119c1e42b55bc1e884b66b36773f86786766756690cb72180578818ba4c84241)))) (cond (Nat.blt j 16) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x57ac2d0c860176d0065327046d03ae1d20100b8744042e1d02010b874180402e1d0816f13ed6730ecb74804a0edcb48043fb2d20106c47806d7b36ea852a90b051e1c9196680b75208043b21d201da62109048a4cf00298c94107f33c754a63b04702d329ce81b4c763a04a07b6646f50b8540805cc80329d4810eda758043b29d60137b37c547321a069cf64ac143c2f2c7ed96a04da03fb1d601014d59b801d500810075412059b8dd14d0dd4ef82e1042013381f884a521a06d3214e810b752180402dd95014f032c19ad824322e837b33e1001b21764ac11ccb460feb74806dfb6968101abcb98d891e329764ac1a53d92b06d3294e810089e60c842416532109065cc8424122c0ed8328042e84e0036e0dc111db596f67dd6390075326042dd4ca01580dcba909050b40372e1c173f76700dcb37043c9ae02e994a010ba6328041983b68ca0167e00da6310521bc1b26f86726740093213043c488995364ec1da6f93b07b5be4ec10eca65804513b32037413d4600cb8548045aae1764ac10c852180401302696702e6ecaf93b043b21520185ca32a0404ed7364ab095b52f8b6706671a51f66eb1f50119d1a1ae93a402cc654930b04852b56a6e8068 0x4bd0f9007be56656b5e7060d1799bb1791bb5bb85815f9bd5db82e14ca014326f62bc060434fed93290478418357fe00bd18f545e36fc36716c438007543205bf54e8f714e0d7ba5622f92c225c8dbfc85ed5a4433003ae1c60172887a941a051dc9410906d97252c15650eba65805c8194ea4ac16fb01c90fcffb6502415e842a57b012aa0e990a8163e66c011d18e94c16b0ced1911dd3b5cf55e1cf10c4d892a1a98da52d0fbcdc52e8037248c1010fcfcc02a5090143f1873f43f33f5460075420804846042600dba63050c9181bc9bc5bedbd5be4301ad5ad96b9ee1addae0dd9ae539c4a91d7faea42417376fd6be2a5210e8025080c1421920b04fba1da482c107642080402d50081a9b760a05ae8f9c6ec6f06a4052500a920404377f5b253f85a642a054ad4fcfdcfcdaddaed2a8c94046346f46d46c4fd4fb4f54e53b13773a93ab3f26b653e4a947c3243bf3aa6ba3f5560ca6d92b04db590f64ac13aa00a620406dfb5928175a421a04ea7fb5882410656a9a73d62b04ea00876a90b042fc09654309065950ca4100654330401950d41986543905d93e5950e4100954330595258ec1654973b05d99d959d5ddcfcd9d90b50bc79179c1b81d0c8601) (cond (Nat.blt j 14) 0x100b8740057f818365ff0e9231235b5da32a048a00637007543305fb49f01833060c43b0182f08d805d5481fe87b406af6b00e6863a92b041c403724cc12e15324ec12fe7f011a857e0186254b863a04c0cb541804c294f40576b54c93b0439cbb4c873a058caa42c152b417320a043cc2d50420101ff802e15081547621a043b6d52015330e5b5da62a06d3298e815ea0bd56b00186d061951ededc9810c829c99802a541014049d9a002e54041673060b8c7242d885c99c9d7fc18297287293e772a5f817b1724e60736fd7a946d965d93b076594c24142d72e2e30085324051a402d4c10146652f0772b76ff7ffb7ec96a05de188dde989ccb52e8f8d4bd4c50c3fb2a4241fec9209050b2e3b29a81a64c92b051a0067b63c6227f95fe00183f1de95bfc86fb5fd5f662067a01a85ec9a891ddc9cefda8c1ec1e402a5818100ba903043e198998d7dc18606646396676687770608002a5010147800b9401051ec46f56f4060e91a2597252c177f6f90eb872805bd17d97bd7e59cc000dca95052abf72a424128279bd4dfdbc4183f5ec060f4183b0060043213040150c901060e0b982a50ca01060897917a002590dc16ed6ef2f176f6f61fe2e32be6f87651e4 (cond (Nat.blt j 15) 0x17fa7f8001874060e8187a063c418f31ab063a818f227e060f86b832dd52010e8754804183d060ae1fb65a811959fb64c424175ba32a041820007932ea4c641186e99524c6c1062d001d50101063b018300002ea1c41206fc78078418a5ba9c43b0478878c6f0791ba5badbb1bb5bb9bc079879c31b46fe061fdbc9de07c00310c94100226f37a062b87987b879c187d67877d67606281e847a07a47d87a87ac7e0187a1ec1ed67f1b97aa007f1d64c8681987543904187d0018a00720a052c52f5300a8531062f02061fdae818e10018a0583fb712015fe6e41772a25a3062d83dc3d96903e43e83ec3f3a5950e410ff06197b6550e412a3060bc5e1fdc66700609cad96dc18a02ab061a0237a1af53a060d089c06e929c7c3f2d52017d8844db61fa5ac156cc4d873a0401a85e77a4875a91b04cc001d4840113b0c7521804186acb7d95b057d9f8c86e10f70c4321805e87b698ca41061891add2e98e812a90fac4d853a043f2dd2015f57e51305a4d85e92b0528d690036a1fc169da6e93b0404fd1eb06093fb6a424156f6b20e20e10e40e50e70e90eb060c59fcca99f93fdf91f94717a5b9323334060c04bd600b854406df6996815fd583b6dd20163e 0x418be0874108059c18b818e7b75d92b043b6d96010e6b63d92b05d2d8868184cb63a072db64ac10019d57a6b87d96b0418b640e7fc062b819647fd065996d07f98a81923064f4dac19250edb84805dc861a0063b0210c8601578062be12e98e81062bc3e1d520147453787fd96a052b8027c66e062ad6d01936777738674686601a81c5c8bfb65524113a33d6fd0659596a50a8141fa55061c43b69ce01a7d952a0406f587ba42a05be10e40c965409055883f0373076f6f50616f2400063b9cc818f5734736064ddcedcbddb8193573e064cc037258417610edc98805e7e6987c42b04c0019304f3064a14f8187a323965dc4b053d1ca9da4fd8491bc1f8c0250c9410076436041ad573d0873218045063b4192f064b6e1f10ac1963c42b0450eb9638055061b006e573a942a043a1c8601452061a5efc18710649e1fb25a817bf0ba7218043fb2e2014ea0eca7380729f50ac1a7c942a05ff7b27f52c100aad53c8f4192362f00431010418e90649018eef43210905acc1922103a1cca010818f3063a8182206090073c10186d02e1f10ec10648418fb062e4087eb96a04a87edc6a061fb69a81060dfb67d0ec1063d018f6063b41861a65d93b0769950241))) (cond (Nat.blt j 19) (cond (Nat.blt j 17) 0x1065b1760afc3064d4cd01937066bc02ea14810658419640659dbbc1939728064dcca419352e0001928064a41927064ac315042017c192d064bd09c8008064981927064a4321cca010c8752805c066f1d8108c1977424066e8186542ceda63090419a20c54328041926064ab1769928100a7425057a419260658c196200192a064b09065f82150ca0100a64310616e99281064af72e90e413255e4064c02a548601623062e425fd52d32b32d062f4cecfe818be2fa0bf2fe00183b6bf75ba42a04197d6f72f8064ecabc19220019ad0ab75a943a07b6bd0ec10ba75280402e9d4012a8065e019772f81a02f3062bc0062a81978062a00007654105c5ed5f05f1065ec197d7390b1065fc8e9998193f06583f72ea641065e0196008cac2bc19a36af0669418ec5e4065dc18a70629407ae7addcb932904d4636ad6f1063a8186d00a6543057c81974177dcba54905ed1dd5ac418cbac3e1c86010c87218061ff71a81063ac18e9765063cc406a7419a0063f81b1caadf694a8173ba52a04401cd5ab91bd1d9bda1f194e816e30680edb73805cee90a81006b86c018fa654b93b046d4f1b7062f41922062b0321d5201062f57a018e272556675ba62a043b721201 (cond (Nat.blt j 18) 0x1065d97c41933064d478e59770ec1064fccbccaca00cb987041a2d0ecb8580449c3e019e9067a940725f0068a12d819ec7bf067d819af066c1a8c3a148601062ea5974cac106700e875405283f4c842412a2121475ec9fd3b044869f24ca81001a23067a8cdc19a5062c000618c2fca0689018280688b2e1d5241060a819ff0eeba7d96b043b724e010edc9780419621294b700ca970043ae9d6010e87528069d70cac164bf4bec02b36bf066e019b9cbada9b0772e9da413f3067c019f82313a46be066e019b97ac4af0649ce9432dcca01075063e4aa52d421d4ca012b32e900a7531053df72e94e41547631a042e950a015c18b80658cfe0196e4841d6d44903b2dca010ea00ba722050fc0661065e40190c98106236f36e00a76200418ff43c37e0e60f800197834543a06081ab5fad92a4c28100a6403051cc7981965dcba40904de819b9066dc00e30e10f31019ed0eb062a6d943a043cc98478e9f64ca81063b00066cc6c97f4dd87065a7b64c8241064fd8f1d6a4ca812f923da7d942a0401fe222065a4192c065a09f57d9e065ac1871560065b56902e990a01fed943904dc0193a2f42f50ba6218069b650a810019b81848002950cc113a06498192e 0x5b91095eac407a1230854318041a38008543405eb92fc476e0c077a42d67a6e876d5fa764537621a04b44214c42016f0731920b069f650e810ba7318040754a92b069d7652c1068b85a43e1dc9cc5b8032190e0111df41ce16e98e81450ea486817a45b41ac4ab06562d5c19f359484006208753180471aa06c66d06d5ed73a921a040068a5ec9edc30087536041b05bdfa01b450c8177278062c0187b019f8a0bd57b00800875340432dd4e0116b10183727475a942a045bc21d4820113b066a84f00575b75d94b0448848407bf0ed0630b585ba43a055c8063400ecb84041985b17f02dc91a2067881a68069c11483a1d46014934ef07f5ee0a000ba75205cfd2f5375a921a05cec599485c643a0426be7a113301cc89e8fdc6a07a3f65a816ff5b7018a59d10e578f2ebf66c162c582a5086016b8009642705cb3659082414bc0e8643804d67200ca765061fb29a812bc00e8752043a1d4e0100e8756043fa1d601753a91b07a3f2da810e853180772d90a4185b643a0406bd0ba6438058eb72e98a41157dc18676ae315420a04508731080456bd1300019be7f1123068e58d4494214c860112977d12e0ba753807729d524100ee5390c068b17bc1a24)) (cond (Nat.blt j 20) 0x5fec2900060d01a7b069e9df8321d0e0187ba64a04182b7ef7ae060941fdbc03214c601c8fed6a04321442016b86ef06191fd717590e81d64e92b04076d0619c18300618478b1769ce811a1569063ac029cc941003063f803fb7101069a019419371f306bd5ae80116ec306bdc18fb06bd41abd0f5063f8c06ab818f20648818f500964230419297670669c7a47a87b87ac7fc1a36001ab306ad418a806000cbc1a75068eccd41a7b272068f86c41a3c06bc819331af009632705c9c29436e9d60136b06bc819b74f73aa7b606bc41ae9069e06b9edd9c06c1ad0d91890b89ec9ea69d364ec127e0096203042e9d060108541080505d88281016c1706bb018f006babf2e1da41063c81ae7fc9654904abb2590ca410ea068af6ebf26c1723068b03aea160100fecb60430b5c975329042987b47b81a2501b99b9c0250c9c1943c21b04187ffec210905cca993b0ac1cb8642905bdc03ae998107b87eba6a043ad90e0107fe8fba6a07a3f6da81bafdc9a06d9370ac1fdc210904036e47977a1360be4b000dcba50772e1da417794b906306ac403fb64c1175063c85b81aaa06acb2eb656c1065dc1a2d541b1c8dacdde16c4c0a200a7657044b4ca8025d4d41 (cond (Nat.blt j 21) 0x1128276065f44a44066c81ab222b4edb7d952a0400a806ca0186377e67c6fe060acf7f67b81670fa4418294fd060f46121144f83f85b449480f812916922916a00ba73205ced886810fd061f452340cb64380400ea0ee1800fd1600f7061ead9364ac187edb6a0723b6da8113872012a06b984a57d001630ea061b50c6a42c112506d9adf690e810cb73180418220e8b74d92b041827001829060f0196400a654504183e1e1063981b610e006bdc1869060995fc32dd0e01060b5fb006303af2293ab754b93b05d5364ec1548a3b5fe5ac106cf0bc4eec1ae5060a432dd06012f5500215048107ac8ed75a04bbdd06482c10ec841805fee132dce81b73d92b0402a306abc1ab006ac83f21d60100c8752040321d5010c8753804321d46011a700fcb8404032dd581467060bd083fa59524106aade06b91ffc85fd2a737c06ba41aac18a80b00db8520616e98a81854b93b05fd8321506012e2009f097e687ba63a04eb8aec5ecaf0036d538060b4f00da85204036194010fed858043fb5960127515fecd0d87438071761d2810c54318041aa27aa53c7eb01e8dd943d087b67b7060cf72e90a41060b03061b8182e7b97ba7bb0c873180402b1761ce812a1ee90e81 0x100000003c1000001f0400000bc1000005f0400001fc1000008f0400002bc100000bf04000037c10098763040261d94100a87630402a1d941000004f04032ea4c100cba9504025d9401cba965904025950c10096545072e595241cba8769072ea5da41cb9876904025d51c1cba954904afc02e1d8c100b87650488c5dc347d47e06d892841ba5066cb2e1d8e41001b62066c419b00ab7ee7f07f17f206df81b7c06e80032e9d41064e4032e1d4123c06de10e4186506cfc88488c186606ae01b61064d01841afa26337100edb84041afb23c7b91e600d87610543ba0dfc018b3062e049048c5b89c418ea16f12712a7a037a)))))

theorem ok : empty (outer blk 22 700 23 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H3]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 22 700 23 CC8.ok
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
