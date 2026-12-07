import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1

-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2: part 2 of the decision list in reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,true)],[(3038,true)],[(1692,false),(837,false)],[(1692,true)]]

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
  (cond (Nat.blt j 33) (cond (Nat.blt j 16) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x661948241ed8650905cb4d863a04600025950c16543209069f2596810b43218042e9d5201b4d873a0551cc868106200010c8401004321205950c4241954310906950c4241b54310907150c424100543150429d952010b765480431d952010b96548043b6d5201005421107b71d82419652109050dd94a810b97438065d0842410a60710edb8780580abedc950905d0fedba8061f25528100dcb70076e9d8241b7c954a042e9d0e0100b7434069f2552810b732180403729c019873209043fb69e010dc87380773aa6281ea9650906df6a5a81b7ca96a07b6a54241edca909041b83729ce0100a87320400dc9648069f725a81b7dc96a06e3725a81683b6dca010fedb780402e18c810b864280402e1c8815ffb7282410edb6380661c8424158372a6201b6dc54a04369c8601429ed90a810edba7806eb7262810ba8638072a19024186a954a07b7f2a281fca9509040661ee9528187b964a0403b6e10160036e94419642109043b618e01fedc509055feda509061b71528196dc54a043b6a62010a8642804036a58c1a8dc96a061eea5a810eda87806ea1d824187a954a04372ea201cba95090400b8742804361d0a01db87609061f725a810fedb8807fb724241 0x4298207012807306f0b40720b80740bb0bd03b690824100eda6504297b59482410a507800da84006a1f25ac10fed848042b42d82c42a194a01002e550601b8c954a043daeb2552810b742180661d082410b87418042e1d0e01245b8032a54c10c3803883f06a9652090460e60b100025950410ad0ba9648042baa58c8241b4c963a0400ba95480432a5520100a95420402ea48c10f3202e9d86010b300a76340402ea1d810a10a20a7321806eb2596810a20e60fba5480428d24c00bd1c3edd86010ad00b76340403ee9d0100a6541041e82f83729920107b0bf141f5234630806c2c000cb76106df729a810abca6320904e0baeda76090769d042410feda88043fb692010fba748076a1d8241062066bafed8a07b61d824106b0679865109041a10dd94681a4d863a042e90c601002bdaca8760904372a120100dca84043721d2011c191d50c824107a843a92b041d100b84318041de61d48241437521a040084321805fb4da63a06d369ce81eda65090612994e8115887c965a04600a754105c4329cc82410001d950010660b8754806594c82419875309041d4c8601002ea1d2010da874804036a1c0100a874206ea325ac100eda85043729d201182a195201) (cond (Nat.blt j 3) 0x43c84b448c4e44904f85d05d46d80361dae42c1060261db282c1185b41c05bc310c8601071b43ca0b07b710c24112700dcb40043063005e05e452c5f501a6fedc809046f8000ca901045ace0082c900032e40c100cb90504a16816716a00cba01045c05c61dae82c1b76ca0b045cd017cb86ca0b046d02e195201edcf98b06197282c10dc8638040076421806619082411c7dc7887e47e837258e011a71f70ab0ed8748047b1900dba91056feda9090541c2a190e011e81ea1eb1ec1ed1ee00372e1e011691c684372596011a3642e190e0113d964320904680f0edb74805d2e18e81007b7b72482411630fedb48043fb6da0117d16200cb92304032e54c100dcb42040372d88100dcb72040372e8810699543209041d0c86010e20a43218043fe61d0c241cba430906d3218e810710f70690ba421807b721824106e0b587ca96a045956965430906e32596810760be0e3a754309075d50c2410dca758043fb5d6013060f61370bc0f50b70a507e00eda710403b6a1c100a87630403aa1d01002e15060126a150c24154a863a04372a1601cba860904d0ba003fb69601074da54309041d82e9506010650b60e80761290770e7003c43c82b84841b6d3594e8106d 0x6614842411418c3e81903e03df6d0c824123423700b7436049888ddcea14a810190a874280479991a6227427651a05b0a84318047c03d84b47ac00f81ed0f01ef0f207d002a829c1f802ea40c1543b90b040321414100c8605042ea616010dcb548042bad7218e810ab0b53218042f88ee614c82410e10e3b4c853a042947907c8788000a92050550ea42c1876a90b041a81d9506011ec1ed1ee76ca90a04e0b60b723327f1f800fedb4042e82ec8bc9f02f07e87d83fae9e011c19c6b42a1d0e011af0a874180402e1d101065eba86090459c02e9d10113e1af1680b71b11b71b20261d042410b80ba7418042d42d07c87d47d07d87e1ccaa42c10ca8738047fde008fc1d7fb72a6410dca8780560098745042c42bf150c824198432090461e400edb82048d5c00ba872048cc03aea14123606607c00edba6048e09a81d88fc8f40b8dc54a044228865a90b06a1b242c10672661f700036ea0412860dcba78069ee10e81a76b90b043b69ce016c7bc9800ba8c90b072e9d824123d1fb1fc005b05b84d7b6be62c1183b69d20123a1e9002805d41a01e05dc1e832a1d201167edca809043648dc4c21db242c1001ac8d06b41bc0372e08123107107707c0f10a5079)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x10f926e00ba05ac600ba870076e1d0241252320fcb950907b7f2ea8132132b32432916200aacb984d85944e04f0b884ec030caccb0cb4213c2e21e61653282aa2e513516413713b2e113a00aa8ccc037255c1505ac1c4036a54c1521ee552810b8653806e36a5a812a4002c46e4321d0e010d8743804021d0d01a87b96b04c9c21cc86013203282ae9f25ac128998bec5b69d7242c1ba9c90b042d02c4ac0016322438594f2853222b40d87548044b04d4bac02e1d081db87509040320edcfa9b04bfa9650904b30d38f2a622800ca903061d6a42c1002a1d520122a22c343803843f0aa47ccbea1d7242c1004fc8d049c4dc7e0350c86012f743dcb0a04032e4041843b90b05d0ee42c10dcb84804372dd201b87c96b06dcf242c11f926ff987509047cc9c03c09c80008760307a61d8241f98760905b06806906600a84050402a1414100a860504a9c32a18e010da86380772ba62c124ac03982a83a0212b2200f31232e41250af1bd008b88c47e42a09865c90b0448e6150c2412e112026f2702a0b543209041c83c429c9f88bc3b29ee152812ad00db85104aa7fb614241003c89bcaec8d03e0ae43e49ec8ccc22722a1f22370098657046b07c81d948601 0x10e71f232b1b632d33801e00b53050402d9404100b75010402e1404100ba5010449c02dcc1410dcb708043b6dc2010dcb80804372e82013290ba32b0b8731804608ac4bd0ac8ce02ecea06a82c0cb00f65430904b882bfb73d96c10af510f7142810b8006e46f4b207a8afc6c8b8403b72541b43c50b048d0b842d7b658c24187d965a054c9d82c10b875380402a52e82a42a600b76030402194c01340e987409044893007431004bb8af0c9cb8c0100325404100cb503045bc3ac39c00a7543760b042e5d52010098757042c0c1a632336f2e81aa1ac13d1ad0a127ae987509049ec9f03a421b0286b8b98aacbfcaec01fa3690f4431760b04c421760b049a06b0aa90e9d82811ad43b760a047f4a8c3941906b87f3b72142412f126226e1b02741e50f6a1d424106d2332f222f1e5230269009d89e49e88d09f48d89fc01a71a52a21a40af2b12b22b42e22bf0600b02e32e62e52e82ea2eb2ec2ee1f333d0f32f20a32f100cc41b81d950a012af2b02b20611a20a50f60054321050c9d82c10b926d00cb505055f98740904588590d1cadcd80e1792b906c07f1f51f644b909d82c83bc5b8b890caa42c10efb85c90b047e8029d0d81a85c90b041f82ea15201) (cond (Nat.blt j 7) 0x4db89d10edd4281b4c953a04b84aa8d9fb654c241a95320907a58c82410e5b7ca95a06a1f656c12f4da7e96b04ca841213681b4d87e96b04ec4aa8a90bba13698e812ee021cea42c187a653a04eb4c98ba8c90bac00ab0bd0090e21b226222326022523f1b31b418de108448c8e8de85804903c8e94cdc8888bce8ee32a5a81b84c90b04aecab06b86f8fd86f46bcccaa32552810ba84380400dc954804032540c13e60e70e100b2382f923914fdcea48888ac03b6dc8100edb86043d803ae1d4100fd43dc7c03e290ee42c11220dcba480448c494decdcc3dc688dd610ea42c12e92740ba873804c90c9fe619424112f1f21f4008b50c9d42c127a1720e30e40e50e63ec0e73e63653ee0f00e81e90f136b3e223436d16017d17a37900a3402194041008750104021d40c10ff0087405041e03c0bcc321d520123700b8763043e3b721da4100dcb8004f903b8ccc3882e429000097503061da542c107207100f00a530504029d40c100a850104029d4d8127933f10cd47e822e63282fc0b70088cbe09e4be90ee9428103fb70c2410dc321804cb2a02812390a873180421fd2fb0bf1e50600653b61600ed1a11b82af00af8c80c84c8c369d52010bb0ba0b1363 0x48172475702add2ab43c46c06443946f79f2ad06047617947847947a001bc32b643347f3f82bc43026d2bd3f71b132b987e54b044e8000fedc50429661fd52c127e2a0110a8288ab428ffb2542414671686ee3b25e8116b1620a416417446516546846f2a646d00fc11e45ecac8fc86e05f05a8ff4ebc9e8a9cfec1e8c80cd48a0c988e11c08dc8a4eb01f01f4015f00843050402190041008740304dd46a8ec4dbc4d0f80f84f8cc845a81906982c02c51d01f45a4000652050429d942010b765080485d94281327650a050dd942811b51673ee2adf98730905ce194281873950b04588fa4aa46b07f50c9942c13b940ff49b09b8c2724680702fc0d87218041c325484241434204c61ee54a8143b87b643a050b8036e544126f42043020ff50cc03b6a541cb63209049bea372da8143713a43943a43b00edcfc89c49a2193282c12663ed002f8edbfb65424127786c954a044b89b4ecee1b656c1009dcfacedcec8006e00751050401d4c141007650104d90527e373276337375278438750a04887b965a06df25968113316400df8dfce84025940c133d489a0f950c4ea89b09b8f887fc9bc2c4ea458c4b02e1d4601410b0af44c06dc3983943c002e9d18132c))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x4e90042a46f1bb42b0f9872a90b061d724ec13ea4a942c3e642a3e737b37cb7da63a040008763706618c82419873109041d8c8601007321006ddb24ec10b8721807b724c241872930b0401079139c2b92ec2bcbf52b92f82d92ad3842c02c4bfc2c93a07ad3a93ad3b000065406043802dd29132f32f507947f0f73220f84bd1bd1beb87dc4b047842ac6e12e06e92ac7a92ed2a06ed2f82b9394bf02bc068190030c814100c4303040314c04100c6301040318c0c100c7303044c8ae80325818100c96360431cc860100dc434040371cd0100dc934040372cd013fe7c182ccb242c107300dcb4607b73d52c100dcb740771f952c113c42942b00b3212042ad2ed0d3b6594241b76c90b04372c86010e0b87d96b04bd45decb1d02813630b600019081410065401040190c801007650404188190bc099001d900011aa431065738640a04199ced902813c1d5188ac4acc1cc2d91ed1f51a91e919c03b6d8810b846200eb865040987640905400741050401d0c1410075401042e5d0201007543104b940261d1c13b23e12e31e6237e54320907d50c82412363ee3ef3f13f23ae115685f108d7738740a05761cedd028106743414a8ca9418caa429cccc2a0746d061 0x7b64c8241dc9320905bfedc7690568ca958cb242c1b65c90b043a1d07242c123f23500dc74404efc2e1086010dc4218050b258281fed9609051181c4b4a54e90c8654804dfedc869043b6e9201471a4b653a041e528929000620d542180552e58e8154dc63a0418bb73e5ac10019dff654209051e91d661fd96c1468371012f1290dbc9c6ea365ac116e47c2fc2713ef842a90b0518c017c2aa36d36f00e803fb6d6014e13a3b54d93b04e9500765408051c12c92d4015040410054201051bc8fc2ac4d04d92f0b1ff790c064654a34a93a83f81383a93f713b00d9535053ad3b1713d00da933050f11961d6a4ec146f46d3be081a53901ad3881b4188023a4a12ed13b4eb3e44283be42913c00010c8141432530b050c9cc2c11fc0e6b76c30b0400d86548051cd1c51e12b40654d93b051f51d03fb5960147a475ed63209042d5086013783e800d963306595082413e5129f96320906eb659681b8d965a0432a59601dc8e96b072a4c8241426432437754a93b05509d82c1152b51ac49433e454a763a04f94fa0fe4022314fe10e2a1f65ac12a73f34b212137342a42f00f8d1a2e9f24ec13783a00fba75806152a4ec1378542a90b06ea3e5ac14ac431377) (cond (Nat.blt j 11) 0x435b75b5b7c963a05a1230e30002e1cd01a4b873a0580b83218048f8ea60caa42c153a0dca838042a194e014af56053c010525fedc839050b42cc320c860100cb86107e60c8241a4b863a040261cd410ca983805d2a60e812322eeb21ce813b253837c0ba3218054fc032a1c412a432a760a04ca9d428132500754350405222a12a0376115fe1f258e8157c0ebb7dc63a042a802f354b873a05ccb242c1567b5dc73a0403250dcb85804f8907d6f53b83900258c8c13fd0a3cb93209057c61f72da81854b93b057c43b6152013eb0703bb06f84b653a061f718e8185dc63a04b994732b90b049bd3dc372dce0184b753a046dc000421010542f90dcb83804bd8ed00372e1015ae5e54bf3ef5e45e6fedc93904f80ec21db24ec1842b90b060cae42c10ea0ed8428042a0c8601008632305e00a86340402a1d8411802150c414bc008743604214c86014f64b43f836c13807c2792b35280ea2ae0073205046a13904f0084b963a0613718e810a506500f8d4ac2e1d020143f5af4602b333a00764020401d080412e23e4006410104032dd94100cb76304036dd94153e9876109048b02c4021d8cc108632180505d8c281db632090402e58d810b9321804024c80c1 0x10c5321806e1758ec11e4a75c93b06e9764ec100dc535057a4b017f8ae16b55f16ae96e1ce813b70a532180429d94e015e6014895df73a596815be5e31ae158ec2a17e42a8acc354a873a0579d5d969c05265391b000ca832056842a0abd9816e14856f405715f6ba7d93b054994b8371506011af1b05271b25e253552863ddcae96b058caa42c154ca63a0401b7006321204018c850100765340401d94d81e98763906ddb64ec1b76dc3b046caddb28ec1edc7639042e588601006531304483b70c82411af0053210042a4c8601876932b05924c868174c321a040328c8c1865930b04f8c29d88601b5c964a072e9d8e411653979d3854d9518c86814ea0b54108053c61524cac1854a32b0505d88281a5dc74a0432a616010fe985807fa588241862930b0539cc0a86218076a3a5ac14e257d4ef00025d9401659321a0402595141965a32b0594a4c2c1759321a04361946015ed4f62352ffedca93906ea70cac1875a92b072a1d4e41528417520a054de9970cac10b841080612994681008164f987639050f54d01e01dd8e43725d2010d8741805189d24c8681edfc98a07f24c8241004ec180d98cd0d9519c29829d7942cd8d4cdc2d03ac5f0a3385bd3e4339)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x15fe6e20073214061d258ec14116795a30ad00b7534057c41accd52232007531305b9bb6188241442f01c1287a965a042dd48601299e9675a862a042a69f65968166c4e96bca8c965a043b0ff9552a0f24ac100c95ab555f26b60a3123b7d863a06df218e815e632a2276bc00e98650489c198fbadf298e811f40a1571670874d93b061d324ec1874a93b043fb61e010dc8758052f599661d50e41748653a059a98d98e05cadd764ec175a863a069d764ec1a85c93b042dd506016396a93ec0ba548321a06d36a0e81ca832090406a416a008743704021d0d416200074302049f0ee8a8400087645044d401084141004320104010c80c10874308057e54e58dc2f94bc6c54c1ab1be19c54cc0372d4815335346a84e55355ab5be3774295a347e0076412041a47f58ca482c15a8d96320904bac7904898b94e14a99f771fa5ac1170edc93290479aa4f24ac15ebb4dc83a058255815cc7a96f0ba97cc45f2b4ca63a057cdf5e75f45fb5fd107ca9cf24ac15f953a1e4016d9e5b5678017e84d121efb85d93b04d5f61e1754c93b05700dc7540405fb5f800ca870045f2ea324ec153b12800c83230419096685a24d6cce816d401950d4100ed865057bc6bd7c44ac9 0x4bce9dae4ec1a75b93b04372dd601731754b93b045b818403c1e02e01b02e4ae02d9daea4e815735ed35e8491766060605a02d6a5db720e81a7dc83a0403b69d010ed76480400b8a85c32b046a04ed6a85dc3b05ec40a86c93b047d8695eb537af01de1ee47d60cb242c10f21f9012c527224c58000a700cb870047c5d95d983b6dc6010edb7580403b6dd010b862180402e1c481b7c321a072dd50e410ed7658040219484150030c80c117627ffedc20905db6a4e8107bedafc9b054e1df5deea1770ac111d99d952872e9d4e416f10a75418044b800ba865805daea0e814689865439041fc1f548405b65b773377f6f85ba5bb5bc73056d5bd3ff4b174aa07d83d43da1da54ec10f70f82a90f92a3006543104be7b7254e411f90fb2a9431720b0661d90e410fb874932b061e4c86810fd874930b05aed8842e1c42010074100055f2df2592816f1541930b061924cac10f5964a32b0590a4c2c14f1b7c864a042a1906016f7edc863905a844ac3721c6010ba8718058cd7ba9930cac15e085a641a044120654932b044901d5082013387405af66c0b8510804cd945d08281009a8018c80c13211bc1bd1be1bf07157839ac40325950132f67e0615a16a0) (cond (Nat.blt j 15) 0x59aed721ce8157f5e14eb01dd13addcbd94c824176b2f873f668005a17d839819e1d8c824136a122006320504018840412b66c9942e5d4e0176e007654604021d51014f0005432704014c80c10053205056d801484041005420704e9cd00b8743041820425009640505d8c025880410765318045c85f21ed9528100b65030402d48041159ca1d254ec1380254c4c1cb9310904066d5e13ad1362f15e23b426836133e27752801e90266d76a66c5e03ac1355e177977c3b33fd6306323b67bc43463f4353ee004b83b8e7af2fc060b5eb4af0ab0b8d4cb242c123212200c6533058f6e371968174b853a0403a31290e97aa2f72357a80d7321804ad88d4035d8d01874b93b07b5fe5ac177a1418242a322a75dc63a06e3718e8107051d52e0ec101ec1ec58c98cc032727517217317417500876350479002194c4117a0a037877f5ff17c0a36b9338564fedc73904371d96011c52377f9136e1d0e4115f888a03b61c6010a101db8d316d803ce876b93b056d1db0a03fb728e415a37ab876ca3b045b5db2a4e810a60e676c07a0e7061932ca0b07ea4c82410ed7548053c5d7724e8101e9ca00322877c65a7402e1d4810730e01f910573606717400032e4cc1 0x61d64cac12616240754218046889d61964cac1173b7c865a0418623d8e85b49ddfb5524c868116d16e760060c9cedd91ec105d9428184a321a049e803bc1740747681e24ac2e3632950b04688684019481c1006530704183b3a6330060a80194c8011e5b7c953a07a54c82413b31c40c03721c811a214695bb8182d6ed475005fc18276ed6ec01efdef1de9f81df02a194201d86e95b0403a34a8775da6e95b04006400b8761053842dd94e017f200b765404372e1a010edb86805efdb89e8df8526b97fb6bd6e073610180ea5cd46bd1e4dc8ac1d9002e18d017bb6e50fed96804dd018212722fd1b10608c68418257e16e7061fcdd47a0bf9eb06e5eb8d807adeacdd803a81f32290a3d987639047d8f17a060843fb662011ff17373a2fa1eb0ba76580431712ba0ab206ac928183c060dc2ea1d60137016e00037261017ff2f7ea93209069db24ec136d19b8c32a1d6015b400acc29069003724c4100dca35041833060b9e8cda21daa4ec100437a1e51fb2380b76218045b19cc7c8598594ab8ab48f0186f23b0ed875804030dd5cc152dd8e817ee5e57bd7f016e2056727f200c876104bac3061b59f0186b778b5d873a0579406362724ee5e403fb721e41)))) (cond (Nat.blt j 24) (cond (Nat.blt j 20) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x593724a810000c841010032106042ac01d940814e04e10d76508042e594201317650a053802e5cc6016267e9062b40261cdc106a4b0504b83a50c83a8495507a060e4b0dc962805ccc2c80258c8417bc07672e3380c18a012676976866b6bc4a84e15fb061e51b10e2e57142c1063d40129062e5d9e9ee18e81765a54320905ae12f418e452c736063954b61b2952810639418f1fedca5906a1b152c10639418f1062f418e7063b818e601684cf8192230d13a383ddcecf25c9847610f10fe1f84f65818784e7edcf95b05cd2df714e8173201cf51f52d90cb242c15ef4e246072e72c061d2e1b256c1b8dc43a04ca1942812ec01bf082f32f1017c134213ff1b70b706600653000419819d1334063e3b73fa6c1fedc95904324c8601374fe932090437ed6f6dc8e93b04bb0ba8000c8735061f254e8187c653a044e3fa54c241f9532090771ba56c1ec6f95b04360c86012fdd8ec63a05bc80063983a5bc418b000ab7fb5d8e416e87bf3233220639018766ef00ed87005bdd3bc03ae1cc15e300187606388183b6ff061cdac1c80ac17d16f42e1d42011b70a334fa8ce261d8c2412361633eb0076434048e48e94c58c2c1432630b045887b08f08f4182223e166 0x4f2819b6310ba9dc3b050ba9dc2b061ea4c681409901b64c7082c101186dc95a057c037254e01b6dc95a044f6a550ca4100edb640419b987ba95a043b59420165dc93a046b886bb066ec1b2eb725681066a150ea4ac1cba9219072ea48241543921b054c6482c17406a4066c4a2c000cb957072550ca4100c95350403254dc1b54c93b05a9c03150d41064915c4036d94416d9f2eb725e8100edba40419a7066942a18c6010a86308048077639210a061ec84281071873b92b06e4b2c6c100cb211045fedc21904029ed41ae57724a81b95dc2b0402e549411fdcb9210904032480c1643921b058c6482c10743108040065b8196c0615a7864c52b05886542c17a4331f54210905087142c14be86dc42a04067287a953a0419710edba8806eb725a8187ba63a069b724e8144196900ca96306a590ca41064b41d90c60106ffedca2904192800cba5304032e88c1b95ca2b041934873ba2b061e548681fa54319052ed6fa5b07b73e96c1521ca0b06950842413d93714a8176c01dbc193eba9dc5b072ea54a41ba9c54b07fb6a5641064b7fb714a41643952b061ce54ac187a942a0403b69901ba9c52b041cc842010ed6438061ea48681421950b06487142c173c) (cond (Nat.blt j 19) 0x1068b01a29010ec1a34fc9510907f2a54a410765108041a28865ca1b07fb728641002899c428ee3725681068d7e550ca410a37ab00fed8507b7ea628186ca95a041a24e86f95b05fd01a240ef068942e994e01a86c95b041a267f3ca6f95b041926104a42d21cea4ac1fca9219040954210904186413ea484241fca9209041fc2802f00643a92b06192a4ac10e86438040b87dc6b0488819fe068843b61ce0123d0ed8728043b61c20119970c828120307806963806a06b065a01b01b41a2506e0ed6548041d81bdca47f01a290ba070067dc1c41c81cc1d01d42c401120750688c28019661c8067865c20b0490772a6065f9c802a57acb0f20f6001900324c94100c932307fb70ca41341c019fe07b1a007c0096313061b72d6810600096301072d50ca4106f065d9be178c30ee93c210a043a41f4280007dc54210904182a0c3981f89ec1ed9543c21b0428c018182e543c20b0619370ac127701bdc19f70a80a987ba64a04f0666ef067d4e0b30e00e10764308043903067c42e89fedc5490400a8963a52b0419b4fa521090419b00b10b2921ca0b06e7714a8187b921a0400b40b20b187a943a0419e0a6dc94a0650f142c1002902bc28419e5066ac1f805f6 0x46e8706ab01ab006e06ac5936a4a817b736a36b06b9801b707a9875219041df2e5486410076526041d29ee5528107621080654b042c11c1aa8008621307fb70424106af41aa7a82dc1b05ceea0a81001ab8281aba146b06a0206c06d181bcb0e9063001c7f25482410da954804cec0102060a19e868c18f15418e717b0be1bd1bf1be061c40ca8652905a061bc5bc006388400ca8630506c1a7f061b41881a85b01a7474399c680064f81ab31018e00dc864804e863a92b0587c19c2f85a4185a0626419175838c1a74069c4068b29e00c9523041945e5f0614ccbc4bc5a04d6197086c1069c41ab2a5442411990e546c1135134531c20b042e18c60186dc53a0400b5063842c41a7f005c818e01018b60ad134069f97c81a7c6b7135133136320008171863952b0418be069e619254ac1067069c01d908201062c803ea5541fa54209044b869869c1a64ca9f54b041a6d16d1730002a5494150e865ca2b044d81a60632a484241069a01a704218e486c19864329041d8c4201131431520b04000321000459a1e4842810fe1610095217040325494130032484c10f2201d94820198652190619770ac1435210a043b61920107a9864319040ca952090654b282c1)) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x10eb1fb0ea18196d0e86548058c81afcfe86329061b724e8106afc3fa1c601179001885f8cc83c86ac1b2a12c008b5524842810eb00c9215046944946ec6801b27863dc2b041ab95740ee0fa0e13859c60ed00c91030614b706c107a032a18ca41069d45d8d0bd1631ee543910b0550e482c11a000c92050403244041074b92dc1b0618ee4ac12b70f0061ec1af706be1ffea37256810eda8680441fe0e173b852a072a148641003dc1882c0193a0633ad0641fc0160be06b901afb005e8a00b8765043f0182206be72e54ca41338879531a0460a2078cb9520906e572cac11a71ee3a41a400cb2130618ec86c10aa0ab0781ba07a0a90b600192e0f4001a7f00b8702041abe00b8732041ab8064a26194ca412f106200a876505000ca86204032a61011828449c6c831e60760a73208041ae21fc06b841ae00029bfb254a411c0218c94141ae01866068d8c07f141f80a7b864a042ea1920106ae81abb001e04077681d4006ae8183606ae76bb2628106adc18ba1f30218f086c107416e145c4dc0c06bb01ab537106ad9ef40063e9c0dc8628041a01cc1e83e469066ae06994183c063ec1a2c0086523041d01cc1c7f248424107916f0fcedfc96a045a45b41aa9 0x5952486c174b653a07f2a4ca41067981ba8285c0006dd42b01b3a06eb09801bb8067b458419ee3e016300db93306e4f70ac13b3fed9329050e0ec5df88f8eb080ab0aa0a85418059524c6c1541920b041af407641080619770ec1864921b04598006eb41bc7fc1bb24accba93290400054323040150c9419654329065d50ca419854329059b419330076544041afd06bf837195201062bc3721520106cfc1b60987532904182506d843b6dce0106780ff5490ba9ad8a94698743290419b600d87420402e1d0017b5b8ed74a040061fc369d0e010777ae1e01601e200a9655055066ac3b4372196011241aa2350dc6438041a01a47a0b26c12f12d12c1c313c32306db92c10b041ac2f40063941b81b61852c10b041b610bb061a01881ba14aa46c15b2fca9109041b63001b3900cba91044cc6ea14b286c1066ac1a2e32a5681004f87dc19a10632f9132062f41b3906ce889418610ba643804406cd1932a4a8106cc04f468bb7ea5a812642600019260f30be2f2a3e56c15c98a99324ac123dedfca6a0400c4f41ae906d06c9019740b86308041b44a0cf40863ca2b0618f24ac1863c32b047f85901b283c372a1a01063f6ea18ca410b306d907d470e80e91af) (cond (Nat.blt j 23) 0x1163f98632905a8a618842410dc6218040318c841233b94dc3b04406fb01ba80b763180692dd8e814ba1b76e31b606fe46852e00069ad29d2a12b5c3c021d9001864dc3b0425c1be606e896f4f4b77c6d081656210064b66f0066da152482c1854921b04ac06c002e4c94106417a7c19549439c1bf1068f41bf20604fd2b01614aa4aca83dc2b041c27003b61960106fe3fb60ca4100db833069d2e0ec106fac1bec4ab0ef864a93b041bef06800021950011700bc3069c19029d8c60106ee09102f83ac1c21069f9c981c41941bfd06fb01a3743f1b4cb86329053f43982e190601151f862a401d12b0f44b8067b01be50e40eda758041be347ca75b94b04a841d504201641920b04016eb69d2810679c9bc01a512d2765e90bd1aa00700ba74006e9370ec12a526b063d019e306fc41bab0e506d9d689d0a8540804a55952482c176dc92a049d849d1c178c2dc690018032a48c1b93c92b044f69d2e4ec10a906ecd2fc1bb474ba83a0404038cdc418f21aa3eb064d41a6506ec41bb2062e42f0900865410402195101105b43fc02a4c94113774ba93a042e419f94680214e486c14cee110e8415320a0400da86480402e190810ab1300edb6480419781642214ba 0x1071c4c881ca6081a3306ff81be9071883e03981a7a1a1014c98ec80eda768042b43b69c6014e90ada7b865a069ee506810ed0ac070fd4947071da507082c153f07e86dc94a040070ea9f7256810a7641805495058c82810ee57d0a54108050e296e19281071b81c370261d8ca4137b06448029d910174a863a041c753c1c7a065f092fe1fe0700b3101aab43300ed874041c6c47d5735762b806fdc1c764b35774a2006532704ff01bf25666c41ae001c676694a01ad581beb3fb27306fc57565a74c93b05d7724a8106ba1dc8197b4af63cedfca7a041a2cca8f96b040285071891ec1c2b06f990b53a82d3fb618a4100b5412041bb10edb418040069fd09d5ac247706fb01c6a064f82f95a0006f84fc42bd5c00065b01c33071a4b8c00a74218041ba72002588441101c306fa2e0601a384723aa070801be757206906cad1b61ce486c12674610a731080402f7070b8af1ac81c61067e61d2486c13a6069d81b7d3fd06bbff29d8a41070bc02e71e7242dd94a0106ed8f99106ef3e5950e416f252f2b7070a0fb41bf8ca7f96b041a2f0c5da9d724ac106e994f0fb0fe01ae9070a80630edfc97a052f8fd9d76a4a8153947601190df01bb9874b92b040))) (cond (Nat.blt j 28) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x1009b4ac8a889a05b0ac0ede1d294ec10765308055f21b729681a53c20b040341cea6ec1622ed072cd48c5801a2157206c8c9fc9d44b93c42d8a84025484c1072fc3b5d06010699c1cbf74dc93a055d3f24c4241fed8529053b5d3614e814e712f2622211ad23e0673ac072fc1cb6138010ec1e19c19c53f80194c0c1006532304021d4c410053200049f86072d82901901cb5073a8300ed98405b804d94134070c54bc1c61001afe4a60a95ea081a750f357506e0e65a70bf004b84a41c2a0a74108044e04987840073a8decd80e069c81c3e0d76548044990addb724e811340a4fec9329044d401d040812341f348727913306bbc1c7f071921ecc8681874ba3b05800ba32706592886c1cba2109040d8ec96a05eba19728ec12274f33c1ca0015941c20a965439059b44fd0070e81c7515abbf2550e41081a72200071f01b284ef5b6864ca3b056d82ec2fda011c42c56d42a82f82e990159dc64c82810d8710804000c932104ac42808072ccd90ca47070c41c6c154ed9914e42111b02b16c02942e42d54001a6a43fca86429056b82cc2dd2001b3a466071ec3d00068dc1ab80fc0ea2621bc865a93b049d03c81c79001ca9065f43f518c0071cc1843b6e9601 0x469c5a4007585d8ccccd901d2a2a7fa9642904cf0db153724e81079b4dc93a0435d086010ff00edb440403b55001343076320805bec28c28800ee0d7c41cbd074855c81ba32e4069c1d2ea4a812f553f1f3065d81aff130007a81a610b86528041b6f2200096533041cbf072a04955b952e18e813b547b63e5ac14e7072e81afab5d863a058c01bb006b8dd72a4a8163d1bb0dc75380400ed54180402d50401b5e541a0403b6d581003c8372486010a7337126067061a4c5e1071f03e41f995254ec117a1bb00f986504572907d100372e90100dcba604fb4eac7b83900073d82e0006d913b04b18c049439d8d96dc1ceb00a7654041b6c073a44e84074b439c1d32068d039402194d811ea1fb3e9073cc1ae912f62b06eac686e1770ec1074b01cae002d84c8006ad81ca10728848c1ce5073981b685a5136541b3f3245250ea0095327056557069f003254c411402a618410b2071a4ac0ac822be1665374fe2c3073a81939161073b401773694fdc9531090400748c2f41d28068a8606cc41ce1072994b019f887b940a06e4f28ac116d6203be5a5176073a2a53082c187ba94a0401402190d410ff13d2a752e2a94f54fa531ca0b072a4c4241072fc1ce2) (cond (Nat.blt j 27) 0x5d2a14e810ba654805d2e98e8100853270698f24ac106cb81caa06cb4029948c165dc82a06e9724ac1821c90b05d2e94e8154a821a0592a086810dca5480488a94f24ac11f200372582010dc9618052c01be2075a01be900dc964041db798dc96a043726160153e0dc9718043725d60100dc974047f4190c8201074320804250c82010a43208042d0c82010432108041cf20043204058cc1bb30ef06c009321004024840c14270093107045e1206ecd4ec4a95e56999fd7f96f01d80254c1c1073fc1d3a38498b1d8a41cf4073d41d38074e56a81bbb7eb1a91b50759c1d681b6081d633251ba2f067b1bb23d06ecd9cccbcadd0818885e01d7e010e01d3f2393b100dc86204deccb003b619010a833d37649d2e14a8165dc92a041aec06bac01fe581ba4174073d41cbe0e0090cc1d3a2343ac5a41274ff669001d3c0672fe95c320a06553086c10be1b13763f767216a23e5a112e4fc2a3666075cc4ec1d75001aff17d0075412059e57f8010c400107e4f916e07f57e3b223b5f400b6f10ad0a43703713223a52aa3723f3074cc1d362f81ad66e5f45f5075c4206bf02f57f007241b0073981ce706df06fd6d01d2b1e0074e41bad326074e9920c8681 0x58ec18f30130640b6441c6c1e363263f72412f071c40258c941455982701bf12e5077a9306dc85881c7506ea4bd0dbcea0c27563a0003724801fed921905ad8025884c122b1f213e6ae2af13f06e940218c84100c865105d3720e8136806600c652306e0f24ac183c921a06e1724ac137d4f80b83108049a5d3714e813a20b853180403d1781b7206de819e406064193e541b6432f06cac1b62581e2b061f58fa96329056071e01b41be14403af07690dddc00fd0985d32a4e812610dc7428041b3e076d802a5894106cc2596a4ac1a96fc5b061d258ac1066ec1b71075f7f1484241074881c323ca064d212ea4e8106ce41b37001de100ca93304f00dc870040361d94187dc86a061f729a81865d92b041b60701b68075d0210c8201073066c4d18192b0a87218041b302fb06bdc1b2e00a8653041df684ba63a06e9b256c1021f714a8187c952a053e45001c213e526cf987439057997cdba41a01a838c1c2506e9c1db04fb3b51c1bfb7f117606cce19724ac1068901bbc06cf41af006ef7e5484241521c90b042e9c86014f3a7dc52a040060cca8e18f64ac16bab7dc86a069f721a8106907080ef87b87ec7e81bac076b2ea3256c1ba8c92b06eb721a81)) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x41ded076f9e0095203061f248281077c4187f0ba87080418a0074fe12a48681076cc006fb01bea25d2994e8187b653a0418eb077b81bb27eb08ca41968681bc3101c28141eb106ecc1df8189cc18001dc06f437621a04210c420107096a2d9528107ab41baf077d02e9cc60126e6c010c8c1bc031949410652e706938906ee41baa07aa81bacba6c92b041df029fc41de603fb718a41064f8032d88c100ca623041a818c180214c82012e184b621a0418f00874108042a10420174a621a06a12e4ec1076f01e7f7e706e841de6001db0070b21d764ec1875d92b041db1076881da0081db7076cc1d26075ec1da80600612f4064cc006ac41c6118bcc03b71941064c7fb594a41f96520905d87d653a04192906be051806994b242c10649e9ed94e810a43108041d37317520a061cf24ac106bc80072840361d5812eb0a167373876d0e8072941ded581987e01a7800cb86706e1b24ac10779c1c24070b63c92b05d981c243436a1520106ce42a148601070e01da5701aa0070c292e14e81a74b63b0614f24ac1070d81d4c82012a376717c0a7521805d2188681f96210905887242c1063e5d7718a8102a1724ac17610b852180418ad653c92b07e594ca41 0x43ac3aa17718a81067880114754a91b041e72132075f212e9ce810618800dc7548041e6d75c962a04b9c1e62604ba12e94e8113007c0838838c19bb7290e473e014e9886810a3087531804281d4ea4ac133d005e820c8420138dcbd950ca41743b92b04de150f24ac10e506dfc1c33077f01d2c0dc5408061db64ac106bb81e26546210a0550dd8ac1078a41c26070c01d6e06fdc193907bde0ee58a8183b752a041bf7fa96219041e3b141d622b6181cab078c47001e24079981e67079a01e69065e41c610b9376073f01e31008654204dac192b285b42e484201079b0db42ecb077c81d2287da96a041d3e00da923041ca6743a92b041e2b0c1d4842010722af06ff01e3406fb41bef07bb40652c91b07e594864136206684007a0ed06481f861db24ac1157b41c7f074d82fc1bf3fa9652906a5be96c1069fc1c35079853d83be1f294a81064dc19f806ff01bfe001ea60eb2f61271c1e3e0f926d078fc3c83b44f4206be81ee4065d81be4065b03b81a7d001dfe077e81d6d077881def0f000ca65306997242c10edfedc659041a790edb848052c819f2001c2d0c952180402594941b65c92b0699724ac10fa201dec075b41c6875e875c92b0428ffb648241) (cond (Nat.blt j 31) 0x44901a8196c066b41cad066b019a801ddc186b061b0186d076a41ef172c074addc818701347ad0c1ba9074e40372e801065d04a84ad7a44991075844c4413212e02e9324ec106884807ade9f719681101da90b7410806df719681060eccbc4b41eaa12c2f412a1803742f307a9c1c3a3a1061c0183e00c075f1c90bccf9ddbc183406190186500987550418671e3076804c41d227a4076e8183b141e2f2e0badc87a041eb007ab81ea62f007a92a1b24ac1070d82ea14a011c186b072dc4984941839067f8df049c1c7f060d41b3c001b7c074b019680fea7b965a043f83e4412412300c63250419fb066804903b614a010ff072cc00ff548621a049dcee8df83ec0164060e01e41d33079b4406dd81f6007182a2e59681071b85069501ea8306e03f83bc3da92e58e81064d84941c770fc065c819f5065d94065dc0078888071b0036a1c81079cc2a1d4a01401e77079d880fa076dc2e9486011a50eda5480697258a81a5dc62a043d419ee001dad077801c38076cc1e35068ec196f20014c8481521760b05486a42c10b87528042e9d4a0100a5325041c69079d41c67079b4d063078e0007a9c21d48601141c65066e41c67075fa12a58a81078fc3c151d88681 (cond (Nat.blt j 32) 0x1375002ea0c6010ba84180418bd418320a04006fa01bf2074841e24003d81870064b0019509c1654b93b0595324ec14683be0dcb65805e811f80361d841178069a4395900dca75041d79065e42062f81ee3062fdf9818ab0bd077e06e41beb06af01dfd3a242407cf01dfc069e56b81d8a8818b0003e81db4078bfea594e411b700fa965041eec74c963a0615258ec11b8436071e801508501202a4019484c1f652109042e5d4a010a81aa5fd96c1073c432a5d201073b9d0e58ac1068a06fc00a81c2fc2a86faa5884241fa62109041a2585c962a05d5298ac1073a05d2e329d681002a81ee10ab75c963a041ce70bbfa96209042b41ce40ff531620b0419fe0ff001f6d6603bd1ae072dc032a44c1654a93b04372996011eb78ff0da25950424107c848801a3e7ac005421605407a9c1db70bf075e61f719681078416068daeb71968106b081eb6072cc1cbd077ec1cbb072981f8007807bb1d5364ec10062103045804c403b5d501a61c90b0553718a810680ed54080430740bf77c160073066da152986c1077e41e2607ad018ed07ae01900ba7dc6b04036e9cc154a760a0403b69d417c006eb01d3c07dda9d6e4ac1071d402a1d5810728c4ac1a41ebd133 0x12eb064f401d509c100d875404361506011460799c1aedf9854390553218e81dce985a0419b0010893cc1e635a70003721d813804b2309a018ff064bcabc1e6022d064c92e419334f043c2e1064e435d50601062e41841b4035d9501077ac8dc192e077b01903068066071a81dfa068d83c0036e18413f32f1000218c481060f963109047f818353390003b7214106707e800150c5c1076d41ebb066d018b5068069fa95439052bc1a5fa13987841ab24c300874330418f40648c889f9019284312b6064b818af5d9001f2b1631720875418044cc2a019672322a200dc75604197e54c963a047f81e75076f88a81b24079e8ec860b806ae2eb71d68107aa01b25a54c93b041ea10749c1f60076e01f3c07abc1ea206ca81e7f085410806e37296811c594193d0fc00372e96010a0842c2952e4ec1074819dc029504813a1076b03b6906012905cc8281a4dc73a05cc7242c11ab071b800dc7528043b06d418e70075214041936007541004ff4371d0601004310205d0f24ac15c7f47ac207bd41e2507c841c0ed01aab01fdc18eb078a4decbf07860c7242c1281da91f5063b01daaa84c93b0450c1db71aa0ad00da74204ec02881aa702e9f196c107ca41da1)))))) (cond (Nat.blt j 49) (cond (Nat.blt j 41) (cond (Nat.blt j 37) (cond (Nat.blt j 35) (cond (Nat.blt j 34) 0x1ed8f95b04087ca95a041eff1eb076f19801c6afa95209041be32e000ca878d48c282a1e400207ed81fb20a0a41fb40a0a000c1dfc065ecb801831b7d865a041f7b36a1f346c27107ee01fea07eac1fe707cd81fe30028252e00a76528051a50cc3901dac07de4bb450a1acae8b80af803e6154100f965505ec0d98afc1b770828702b366e66f0a1cc00769c1e6c07f841e75079d80071987901c3f07f901ded0018650a0c81eaffedc859041b340778fe61d8a41987f96b0403e61d4106a84197633e0a0a41e20f9873290418610d87318041e203839c5b81d3806ce49210fc1ff207fcc1ea80a0bc1b3d47e6194641078d5de58b41ff963907de01f7e22cf98520904be3e614424100ca853041a7d070d1d2a14681072c01fb7075f29f214a812af00607fb81c6d17c06598bcc2fc030d39047faa59641fea9629042ea5d2010b96528041c680be06584bb82e80007652207e61d4a41f986529041d7506bf85905e7e5d50e41f96541904b98ba01a6f22b13a0728c1f321341362002ea58c100ca96106a7f29a810ba97580403fb29c1fea976904053a962a041b3f0dca538041dfb001fb5077ac1ef107eb818eb07e07f603b6d960134021d91c1068c421d08601 0x436a14a0100c652104ae4accce81ee906ec81bac07baa9f718a811b23300020679cad41cee1b5067a41e3107afc6b800cad822b11b006ea4ac01afa1b72ac001ebd0a0f92e4283447e0a0c86c01de51b7001bad3b40e40a0dc1f3106be12a01d2c06e9c02dd04811ad07a9c283c1a54b7064bd28828324a347c001ae4077ec1ea2078b01f2e00b764004372d920106e0bc07fcd9808ac1ee5876c91b0580a1239077dc2822547653a0550dd86c11e40a0e07e4283a27f36836936a13406bfc1ae70a0dc6f0ab8286606e803b6d0201062aeeb61d68100b5402041e6d1b328212b07a8c1aa312c0028ad7a04fd301f3e1ffa5886412a800f9765041ba0edf965a0451b22003b6940107ea0900eba5604a002806b803ae06ded2946b828af07db81ffc068d41eb21ac001aa11fdfe96529041d94901d41f303ac06de5ab81e791acb5dc62a05d52a4ac10eb5218041f3200eba54042061a91fc28a907da01ff6068bc1eac1a602e9fa5ac114597b6be5ec11a3004886a41d7306f900321d54107f981fee2732c8079c0c073bc1e7f00dba710430789c1fbe2741fe2eba7d865a04988dd49f09801b697f12656499800a0c0283132fa4b953a049b4ea4036e14c12e8) (cond (Nat.blt j 36) 0x11c3017cc282107dc5cb8063a852a0436a14e010eda638041f2d00036a14c15f0101f6b984210905c9c36a10a010759807fd5ee060a97bc000764370401d90c810064327044a02926fed8769041f2a00db873043c8b4fd863962b07b618ca4106df1889ab57b03e81f3c00dc866056d1489adc02619541066e0eac28a30a2916a0dacda81f6a0669d4e0be15901ef60a3d8db8dc0dc4dce98f64ac1101e7e06299486e42c1079f8d883b6d4a01441ec192d079e006613702fe372064b0dd159dbe1595972a4a81068941ee207b8c1ff7067f55801ef036807be5fe1c8cdc0dc8dd4dd15dcdd95a0ddc04295d698480cf01921067cc1a233a33a43a5b84d93b041f333fd2f0ed9632904bfc3721ca0100b8640043c19d01a220a39d55671bd0688caec8848081ebd074bc1f61078f828b64e5062a92e828a0067d1bc8f9800a39cca019ff07af45079d0ce01a232e62bc2f7081d3b07bacaf41b272be0f32b93e31e42e30031600b817e341bbb1b40d752180402310a1801df00a0f401ed079c4287b335141e12a81bc1b019ff074ddb9c1e235604a833707bbe9f614a8107bbc00ad00c9652041f6e06fe019eb07ad41eb6067bc61ea079b8ccc5900214c941 0x1060a589829af075e4be29ed952810a743180559c029d0d01874c92b04293a738521a0559dcd4ce4cd98941c640218b246c136a32208d881a7c2f05ff3696230718801f936807184a818881be35fe4680a2dc99b23e59681365edfc87a05d7618a8106784007db01e760a490333d0a5067642a14c6011f406ba4aa57e428e03c1c3f0a1a8d90d8c1f7326c070f09b49bc03e0069d4d94d98ba436994e012c30fc32c76316e3655281076b46076b87201a74060a86dc9001c38edaf96b055ac90a5f4298cb018690054203041f60a8dc54a042e108201076a40210c841438521a041a6d0608c6c0c614828100ce0cdcbc01c300dc6538040543621b041b317fe862c90b047a8053d67e6646ef62e13c07df8021d89c153d063e018f95f63f500dc86405be16a57ac2933060a429d90e015f55e932b3ac0a4d57c8507b8028b06a66f936300c852505bdc1eba3b76f507cd8293673c3ae6bf0663b067407c9cadc1f2820cc98ea086810ba853804eac007af4e88e851d6a5484241061d1ce01f2d6bb670281f2307c9060ba3ef060f0182f07de91737a7b842a041d760a4c58ea10a813a80dca638057e29b255281001eb2a7b852a04292c3a40ba6218057d29b714a81)) (cond (Nat.blt j 39) (cond (Nat.blt j 38) 0x107fd4c463062eca34287b001bb200762100435d8860106ee89cbfb658a414350a9652805607fc029f007be829a8242836a8c863a0428331a6987f95b07e610ca41076d2eb21528143a00a84300418b10dca438042870a4c952a0400c5ed0d8b141bbd00862120430a4f004ea072dd7ad1467190f029e80ba821805f96a3254a81438652a050c41e29064941e28a84c92b041fbd7e70729c00bc0ae43a852a041fe80a4d43b690e0106ed21b254a8142c0648293714a81badc54a0428620bb7e1481de202e9f65ac1061ac29f1502820450a05b418fc072ac19f987dc54a06a3714a815bd0ed743804032189c174dc52a050d83aa08601201ba90d8621805ecea3b6da814aab6dc52a05efe9ed88681738652a05589bc29f714e81021b714a810a6e44d01f3107cc15f42adec402190981076c40009532504fce9ee54e810a5b828a6062b40070901feb13ef987429041d6d00cb85304186b07ca55d800054213041f2c321fed952904207f981c6c071d85b8b801c6b001fe76343ee00ca86704dd0c85500ba87404e1e14b242c137a0790d8b018c9d0900a75440400a3d2a1ae4ac1075f0bec5195b0773d215bc2961738621a040068c0da81b6eba8d95b041aa3 0x42e990a01064001f751828b20a4c4507a954dc007e9aa5bd52c10610b96428040074d819a47c2a350029350a9d8282e0a0bc077c0a4801fbb064adaa01fa20a4ac282207e9418be0b907f98014840c17af4aa179987510905ec00314c9410076516041958f10c5886a42c10dca628041841d206e9443060ed20a7c5eb41e3c0a798e9429fc0e20a4d02a1ce190a81074b5600287c722864c92b04d1e40d765280418d107db828b10638c2a69101832748652a041bd8881fb57a807ed8182b1b9065cc90ee84dc52a05a0029a700a864604032194c15cea0021d09c184dc62a042891e46f81a6a07574dc62a057ec1fae77007ebc19701b207dec3b610e01843b92b0400a6ecaa0296e2fd07b942ad7e11801ccffc1c42e42e800a0982a2607cc029be1029ba2a70a6d81b310a4941ee4073e99508424112006600ba54604282c0a2a81981a0050019509411048418270084325041e660789c1e674770a5d84e82a34073e5085942c1006106c81961073c01901ffa0a2941ce4a4dc62a05d0829737fe07991c001f7b2428257c046a7f643a952a0428e54828a14c01b334e3f27f40dc8438041e3e84c962a042a10860100283c77c0a0e86b41c10ea18a81201dbc) (cond (Nat.blt j 40) 0x41a150e58ac13f9077981bb90a28c28a40031d94a0107f2780af075c0371d0e013c9075e41f4190af96062a5dad7067c498818b50f7066b019311c28a10a7a14d1f0a7b3b2be56c14f5116982ab30d864380418ae062d83b2992010028c1af507c075c028a60a98e1ed88681063bc3e818b30649c19b40019e80a1e8197c86ca92a042ab006ce828f807bac02428ed0c862180403b2e101202a6c0a3a429bf473249a88fbe6190a410a1d428f60ca964807e590ca41011e803190941183b218e010a39403b2a1010a99428e20a6e003fb29412622360a1b832a58a01474001d6540aa802550541061d002548441066ec8b0187f00dc544043801d6906adc1d3e736067d8031d09c106281c87242c1103a1c8601002aae57907eb828660028731036194a010b056a06a063074dc286d0a8a81f7c062de1e9952814b800186d4b50a1841fb64b70a6a429766a1ee98a81843a62b04186f0a8982a73b8dc64a041941d3278007dfd00a2f04ec2935843952b041d3007384c952a040168061b8192f0650a88032a10a010a7e0edea2e552810aa841fa30a8982a281c2078b860a2ac1e6d0a2b4007df8321d0a0107df828ed07e8028360a8c9299ce994a811373be4ab 0x40150c4c1072cc1bba0a8b6e1b24ec13e2070a02a760a1e829390c28b30a9f82a7f0a4d1e8dda01b6c072ad4f9ddc28f10abc42965061e55a56e95ad1ca99764ec11ff001bb1072e9eb1cbc2f5aa9cac00a9f8026194c1072e1ea9cb42edaa1ca406ab1ee001ea80075433042aa00a5ac1ca206bb02a3906bb41ea877742a543b92b041e3307ef02a7a7791b00ae0a1981d6f0760a0942aa80859c28400a4c100a1c454e1479102a784260c282806bb0321d4e013f444b8920769d94d2fc1db806c993841b3b001ef4076e829360a4a829707794e336f42d077e81bed0a2dc28b801dcd191ddd2f41db6001ca2181ae80c2e594e010a9cc1ef14211a80a4cc1db706694296d0a49ddd92dd3c8dc8dc41bea077dc28b50a2d00770710d94bc29250828b37a707c942af80a4c800aaf428b372d0710658d1894fee3729a815600a9e02ae8001ff72ba07fe01ff60874318069d324ac1206881d7d0a9b56e10c429650a2b82aaa4fe43e53746f73a621a0421cc4201061f5d4b242c14a047d3e7370076ac000542170549c607fc0acc1fef00d8763040321d8c1075d8874c962a05d3254a81522067d84803f81af32674ac27c334001ab70c2a673333340769c28f7))) (cond (Nat.blt j 45) (cond (Nat.blt j 43) (cond (Nat.blt j 42) 0x17fa6402e9cc810638428f15ba0018371f30c00aadc196207ed06d000a2fdcea18a810acb42b21064e8bc81aa20a5a29f7152810a588034293e0a6f68ed94a81a73b92b0419ed0a4fe9f72da815b0b65c91b047a83280067bc1ee40a1b02b63064cc1967069ec68400a6a02af0a3b872a041a7d1a9728651a050a1946810abec29c842012240abbc292f064b81a76002801fd1e91063f028bc2be2029f70a3e448c6b9cd019330a5dc29a37e6069e46d840dcba38042932a3b862a0521e17ec5a600286c0abbdd2a18a8174a852a046f818a85a45a2a82c91b05f8818aa002e428680abadd2994a815720869860a5bdef8000c87420428610a7dc29b10a1f028fa076955aa0ee98a81a62c91b04006ca820abc1fa81d7e0028f67710a3de1d2a4ac1011c821484201063b81968071b029d0c201063845f1c8a9d2e4ac13220a59029700a480296656d0a58c8e41f634fc0a3c41800061dc218842010c621080478801d949012b4876b92b041bb24af7ad37b0a4fc296b4f900521020418e67ad4e8063bc1960fec852904282d865c91b0418b80ec864804030b5e7086320804318c8201072a81cab073f01b61075cffb718e41072c81bb863d0a4dc29630aaac1c29 0x106ae53b428c842010b32108053b8399db438c2967065bc1f6b0e50ad901a7006ec01bb107db028a1060f82c0e060f1ffd3b0706ec82af507ef01ea20a7f829f20a8e01861064d82b745a2653d41ee2072d4297f0a6801cb927b101f429aea3b852a042931852c91b042b0197802e8f24ac10abfc3b6e8e0106747b0ada000a5b81cf20a2fc2a760a38819740f30a3ec2be2b52c91b041e670788c2aa60f94ec00ba526060ee94a814eca52c91b041ec2a2c00ba625042974543a62b0589c0079f42b2e0acbc2b300acc41e61fed9659043c81b801d509810742108053b13b41967404ac032ea0c1102bba0a3c01df900ba832053860e994a814e25e2072001b7e0620a7a8a060b43088188a800a5a9f942a680a5ac4f44a4197b065cc18b506aec182e1e10aa8819a7065e82b7e0018344bffa95409061ce58ac10acc42b3c002b3f07ee01ded73b862a0400a6e579c1928060a3ea548641060d800ace029b50aaaccb02962edcfeab0418ac335077a02b3a002a330a3b829355c29bf2c29b3326078e7e618c64107cd4cb3e6188641f98421906e3215281b3c852a0418f02a8ee10a8154fcb3a042e9d0a015bf2e9da4101fe07a080a2842b24103062cd6e418bf) (cond (Nat.blt j 44) 0x42ae34d4541ee6438621a048fc2866011fc29a9006521104ebdfdc2f42a1946010a4e59c41df20aef018f12600afffa54842416720a6a43bc2be9582bbd0acb41a2106ed02a640ab9c7a9201ffc193f065a49f040a695006300c92140418a86b20aea3b72442410afac02760a6859955e430a09c2b3f0748c02dd51014e92e40ab882bb60adb03a40062915d42b6e32f6705fbe962109042b6a5f10fba87806ebfa5a81bafed6a07fa484241d65e92b06df595281b8d654a042dd0c60107ac8ab48b02833001854061e82ba00ade42b7a0ab0a4a02b640afb82b42f42bab0aee460aeb42afd067c470a8d02ab706e906eadf61928101db3d862a06cf254a8145d4018760add429240ae9c40a70ad802bea0a90aed43ee9ce010aea02af8e954329041b7e018c94d7a59486410acf0bf61f195281061d69f195281a8c654a06df195281074bc2b350fdc8780773fa5a810ae8480a093fa5486410ae890e084281da8e95b042becf6a0a81002b20073912ac29660ace82ba60ace0023606691b0b7430806dd324ac1001f7b63c0a1d81e330afdc1b210a3e7fb724641fedc929041b20070b41b210a7c3fa61da410a8b02a2d060d02f4197666705321080418c84201 0x10b0e42c3173a952a0429f80700b10030b0ac40a500186d104a04a82c36a7c854a042c29dc8e95b042880068b42bff06dac287706cac2c340a0e42c336b6a7c962a04000dca8504d17a0acc4e071981d64068a818f1876952b041b670afbc2bf00a2d02c280b0c0297e0b0d02bb7076f61f25928107b0afebb725464106d92ebf722810adc028700aab7727f96c1067d3f950ca410aa97727952c1d86e54b0430a0b81b676aba7c942a0400ac066c41c618a546c10018ed075f42b720aea0ced6a82bac66957b0aebc2ba3063942b7e001ff316d0afb02b24077b81c380a3f01c3907fd01fa00a4a418e6063a40321d44162900c76540520a707db3dc92a041b019a7066a419ab3818e10af802be10a5bda9c2b3c0afc819270c19fc0f20b0d5aa426cb8c1a803c29bf0affc70afcc1d76064dc0067ec1b81b56c82ba936a65aac2ba662d652910b05d0ba83080428a12eb738520a05d700214c0810ba730807b594864106f653910b069f594e816dc0afb81ccb9c1be10e442c12670da84380400a0d41b82dd4820107a852910b04c00914a8429ac0818b12e80a0c973400aec19d82b2b66f5a30ade8ced9f02b774f55fe3c28744712b0442dcc42012e2)) (cond (Nat.blt j 47) (cond (Nat.blt j 46) 0x1ed962190490a8f419fb72a12410a28567fa610ca41e986219042a10c20107ee654309043f21ce011321bf96c13f001cec5065902c630b19029f20aefc2c750c1a7d07706eec1fc2928b3c862a042c2a0630b0b400ed06b501a42ca10b1e555974250f807fa41b81f7d16b069f81a7d2710b1071b82f2cf698a811ad011e82c620a3842bb1076f723659681242b42bb10a6e45a0a0065203042b6ebfa628107a882df5fa5968112bbafed7a06cf694a810b0b76ba59681076d42c700070b0e828b90aea41db5e65432904a942cca9829b1987e65b042f02b730acb82bfd0a89cdb5b85cb418ac0b4cae965a04acc1fbc0eca4380693218a810019320b0c42c320a782ddb24ac10b188b0a8b0025948c1069a59202bab0fdca780560b1b98882c6600a873005beba61cca41631dcfe98a04fdc1fb3079d01f6713f0afdc19ed0628bb7214a411e2b7c854a041f02c01a3e0029fa13a6194a413b3002a230b0b450a7e3b72a16410a0f003a61541e98742904ebc707b102abe0ad841a2c075a403401d884816e4201a3b0b0b41b790a3982c620afa42c610afb3b7219641a7c864a041a28068a42aba842950b0795084241a7c842a07723952c1002b3c1003729c81 0x41c390bea8c942a043c40067e54067d2ebf71a811390edd64e52b07f9484241002ce536406cb058818690adbc1fec00e9655041c7d067d0ae87b7d643a0419ee134133d64e92b044d00079fc2c7807e98583c952a042ce012706c9c1c790adaadf71928106f9590f24ac10adb8006b982cb80708c2b6d06ad42b67070ac2c20f250a810e3002dc4e02cbb06b901f01ab22b3070842aa6078aedf210e81b7c643a07b548424100dc867042b319354ac10a90ad800b73c92b0402e1cd8107ca01e210b2072f8297200dca810429b5502ca9066a99841e3a0b196eb21d28100a7640042c6741ddc2c690afe1de01e6667300a86560420b0f02c7e42a0a8b41abb0b1a82c726a0063b42c316ba140079b8197e0680afbc2c6fdc8e65b042bef0ba531804736c5ef0add17c443b30b43108055f261d8824163007ad02c6d0a8a00158bc2c370b1b01902a27750e9d8a8143b0ba430804c801ffe06ad419418ed015a261d8864162b0a6e42c330b1a029ba060068edb650e9d4a812fd0c4e42a702e2a4c852a042b6b005190d57002a62069e98762905a6266c2c2e00287e1f80b1dc2baf0738c29a707390287f0a6d01971604d04aacf258a81068d01a36b3d752a041a37) (cond (Nat.blt j 48) 0x41ef707ad56d01ffe0a3a41a730b0d42c7f0b0ec2cb00b48829bb7690b48400b3a83670ba7c95b05bfddcc00b3f4307dc5da8ab81a700b3dd7a0193d061842cab067e02cad0eed86e92b046ac007cbddfc197e069b89b01ea307ad02ca907a882ce90b2ac3b061aa76ed85e92b06d3614e81002ce80b1d01d3e06af979c1eae0b3e070a9fe15324ec1b7dc85a069f7216810b75408042d38548320a041f68079f81eb102152a4ac176c008541204362363c002cfc7e27bb0b39929c2ce376a0b2fc1e65748521a041ea5078dc1ba3b74c93b056d81ea86395ba060c80214c4819653109040067d419f6db5432906d0f24ac16a706fa41c421cc82010b73208041c6e00732120401d0c8c100753230550dccac10087534042d2007dbc1e640b97218041ef7075898c002dd9101b7c984a06df715281078a8296b00987270428a5067ac2d2d00edc550419e807ea42fc1eaa17b783e1ebadf721281b7dc83a042c61843c92b0440ab802dbb7194a4173f6b77a306bf56dc5e92b05ebd1b82cf37ab585c05881c26401bba16316503b71486412f96bb7144241404fc2978a84c52b06a13146c110db002108401821950b041b330a4d801c1af40b3981c314c90c2b75 0x107ce41eb9001fe00adc1d9c507b8c2d50820107bf81c74b5dc94a042a1d460107cd41fe202d5324ac1063076b17c02a600aa92d321ce812c2ba40b4b42d6f0b5c05a02afe0b3ac2d63763060f1dd040b4cc1eb900ba864041eab06d9c1b6506fdc28f64fa07be7a594ca4107bf1ddc00b4d018350b4ddec01d670086525045945881bf4067882b7b07307ce82861edc832904412f1ec0c2d34a75c83b042d2b06be41de90b1e81a321ed1ec01d91dd81af86a8068c800b3a42cbe7750fb7418040079e81eb2654a92b05906fb41ee70a3b029f306c0acd81b3d07582eb2196810b0ec2ca1669079d81ebe07cc828390087327040218c9c10b6bc19b8283edd520106107bc1518c8281068b9998182fed92109059f82cf4132e9d0e4124029d50011230b2bc00b4bc2cb2066aa9d764ac10ff0b4902d721bd768da6e92b04007b894980361d4810b0dc2c382ee0c1d700adde9db24ac16b807dd4186f5e70a3c81efd738002ae4ba7c92b041f6f06584354a721a0430b2983e0007dc42c610658028be06590007dbc1a200658c6d2d35d8e81d76e92b040501e63654c92b041e7ae965429041a3c06ed41eaf075d4db545e907bb82c6a242cf47f5770081eb6)))) (cond (Nat.blt j 57) (cond (Nat.blt j 53) (cond (Nat.blt j 51) (cond (Nat.blt j 50) 0x10760b6f82e250b6a401d484c1733002d79077bc2ea18a016f80709c2bb13f76fb0b6ec1f32002baf7a600b9656042e54860106fadd0b6d0ce02c7500a9652042a320b2b42d2207cb82ae407cac1820102d20077a81ee30acac1f3a875962b05bd7b72a1a410af07cf82da26fb0b0067f48b41f2d1b607d802de607fdc0ba8c94b042d74142b3b079066e4207fd01fe74e713e07f89dc82dfa070d5bc41cac2c1ec2ca407fa81e819be0b3fc1f41a3917317106ef81f88bc00063210041fb20688661d8c6417fd06d8029350b3e08a02ca10b3f02cfa0a4c42d2d6ee0a8e1f982d7e001de1081fb0067fdff01f2406cfc89c2d7c0a4e42ca00b2c4293007cc82d2c0b2dc1f310a8dc2d7e0b5f5f94007fbdfa051b806adcfa01a36101f3107cc1db5ca42cb60b2c01aee063ac19b50a1e41fe67b407daad7261281849321a04007cd0ca54ec1aeb002a7317aedc86290540aec82c7a30292300b75460401d508411c2b726a6182ae50b4fc2841f300610b5d02ae6062067bc18700b5a82d360db81d2a486810620650018b7069a2614c424106a902dd4c601015a42c7b332102bbb001fa6e9863290429360018dbe81fb7062c58a4293407cfdde80071ded7219281 0x418f9ca6210905fcd50b6e018707602b52a2da5e92b061294868173a521a0428740aca9ab61ce98ac1001ffe0b8e41fe043700a63250400b3ced32a4e81062a01abd07dffaa484241d8ea96a0400a0a1db49b2d4f246c1182dfa068fd20b8c2d3194e81076f2d3718e8173b0c2e3007fd50b803298881002d7b0b5ac2da8062fc1dfc0b69400fa9658042a6f1b60a5d01c6600b753606d3694e810b881da41fb27660b8a82c300b3ac1f655b90b6a8006df42d21074b01aa90f5063b418ee0628018f1063c82de300432020418f207c902d310b292d9324ac100b9646042e50860100c942505373e0d2e82b740a76518057a08e82deb682d3600c6b6068bd7f80194c9410b89c2bbd07fb02bbf0a5fd5cc28a40afc81c6b0ea0b48080b699ca41e66874952b041f6c1bd00a86510654f24ac1237521910b041c310b4e818781eb2390b8cc18ae0ba63180418a4863c91b0400b68c28230b3d02687a02cb323306f8c0062841b210b6a019ee0b4f02d3e1ef0779761b94ac123112546f1ef00f07f801a2f639321a04182b06db81c60073bc8d82da50bf063dc2de307ce82cf50a8fc2ba9064e08bc30b5fc1fa62fc0a2b42da10b4e42d3b0a9981de20b6b02cf0) (cond (Nat.blt j 52) 0x470ba942ea60ba9c03aa5941ea621090430b4942da8964a62b041faa012f09b11f6a5b952c1021f258a810b9cc2a250b9c42aab0aba4006c8fb72a56410ba881d384a006b082eef3b3072ecbc42da124a002ca40ca8728042eaf08b8018b533f0a38c5c000a1902822b7ca62a041fe34240fb7218042e7374ca62a06dffa5a81076d1484bcc1c76077d42cabdcae95b06df2952810b5e01cb24ae0bac42ea4002c350ef384060ac1b3a7332b80b8e8283d0b9d8329952010b9dc02994941474002ab807ec42a1cc0ad41fb00a6f4283aa8e965a042e74dcea87a051c5ef1d7298a81001c610a2981ca707eb5ba02de50ad802ab40aaf86e401d4c481317510a042e6f13a651a90b07a59442410ca6538042831002e7b0b1c42db8075b81aeb0b6f01fa60a2801b2d0b388efc2d6d0b19c2dbf0b6f401380b5ced31d8e810b7e02d22065a8192e063802e23009631504187d131b84c93b0429a90096103041a6c721074fca982d652a20b8cc1fe90a6bc2aaf00dca800419a70b6982ab40b6f530b088f06b941fea342c6b0fdca88042d2f0b6c4dd44a42d65142de400b87540429ae0b85408042d23547320a041fe90028750a5d41f7c0b78c1e32b7dca5a042d7c 0x61f250a81b7c943a042ee60bb881e25002d670b7a81fed0baf659294ac1103002df2102ee706ee41d665ecea52109055d3727a96c10acc000650bb9a1ea54a8106084bf8182406cb4ca53a0400bbcc2ce90b8c428100b8c0292c0b8800372a581077941b620a19e1e994a810b8881972146a82eaa0a0a402e1d181064dc19a80b7842e2f0b8dc2cc2e392f9079fc193e0a3e4ade129886811ecda6e52b0400b5c82dbf3ee87a964a043073d4a842f29da9e54b042eba077d41dfb002d360b6e41bbc201ea80b8ccbcc1df287a643a041bb60aea028fe061fc1e2283a621a0418f9003bc28a022506bbde943c018ba070bc39429a60a69c1d21075e01b82e6b06de150e18ac1060b832a1520107bb02bbb0b8d5e182ee50b2ec2e2300dca82041db706cd02df507fbc2e7c06dd81ae10b9f42eba0bac42df10b6d8f951e03076b42eb30bc841ced3230b4c02db307a881bb6b7da64a04043587a962a04d5f90056ac0b9d02af30b8af994842414bf0f00b6b8306de42cee0b7f81fea0baa9ac9daaa5f996c17676a9002daf063e9da0bb41fe80a7d42872682ead6d2ad0cd2002e7406ae50c42e750bac82dae282eaa76706384025949c1063e10b828ee0ba841de4)) (cond (Nat.blt j 55) (cond (Nat.blt j 54) 0x42d270b6a02ec1933653a92b04193b06eec1831006b6df2996810a1fdfd81bbe060bcdc819391e8001efd0bbbc1eff06cbc1ff30a08c28691ef1b10a08419201b0073a828760baf02de61e716d3713a3dcafe9b0400bca43d82b780bbb41b2d06ec87b428210f71ae0bc9b73aa5e8106fec3d01c320bae40eda9529041cf80bc9418a70bba81efa06ca8287107ff87a83d06ac2f230f506fe42eb7070c000a4d81abaea9652907b728ca410b3ec2ee70bc82dd328ec1066b019a50b5ec28700649aa594ca41064b81bae060900060f1ed81f3b43b06cbd29dbf84894d4b8c2f28b7ca86a0428ec06f982aa20a9fc1e6e075adf3c2d600b49020bbfc1bf14189019e65ad07d98007f0bc80183c00a542504183e082ee807d9019e706985c3380a6002db3061c8610294cdd4e01e371ee0bbcadf290e811f72b952c10b5e0b8400a3b7ca53a042df90bbc01d33282f324fa003e8cc88a0280287c74ca52a051f801f007fe41fc7c81f88c8cc01e2f078c192a54a811e6b7ca64a048bc0372994123100b0ba9c2ebc0b7d420bbc41b73072424076a4f0bd80cb01d2c07a0b7c81ec006f897d41da20f320019084c12b64e72ea06c00a9645042eeba942109040250c941 0x10bbe4cac19392e1102f7706fe42f790a6b81daf0a2d42c68065d994aa42c1e965209041a8293c002e7a0710bdc42ee5064b01974065cc2c65001a39068f42f2f0043214045b42870b4ca73a042bbc0b7bc0259084116f5c79147a00b9cc3ee1d2010b6c01cec0a3c470a6801b24071841b01b42ef00bccc3faa62010bdac2ef0067e02ebf875ca3b0419f00bbc82de606d181fb00b98654e886c1d65ea2b07fa88424100c51907dc42f690bdac297e28296b062b82eeb0a6802aa00a29c2eee242de2b8fed6a0420a4bc1dc6fc9a44e800ca621805b00a6521058edca529041fa71360b8e028d4ea486812643aab8fdc6a04ea190121e10a4a1601ef1ed1cc6a42c1075dc2c30001be00bcf82bb70b7f02f220a0982eaf280d98743905807cdc02a5d9410c00a1ac6a828a7077f46ac2ba20a380296d006b460a28c296e0bce42bb20b7dc2b610bbf42dd9060107d802820659320a061daa4ac10828a20a28d03800bcc85dc48c2df006f9c1d2a0a4dc1b7306c981b2a00032a1c810ca8718041f340a0c8287f075f87f4c281bb42140aad2196a4ac10aac4287f073c02ee20b7b031730a9f0193e1a8e9654390418330b4a01bbd001ef93a70a1e866be0a3d83) (cond (Nat.blt j 56) 0x1066dc01d8c4810b29c00a6dc29f036d72a128107dd82c80067fc29ea07e0abf42f350bed429e8064b418f80a6ac1a7d077fc18c1e760740a6d40071f828eb0b9ac1a7c1ad1819fe0abf029e70a6a828fc077f82801fb427d062e428ff0bda49d82925eda7529048d82f3a075c028fc0bd882e6c110a42a3fa58ca41d8e965a049b87d418b2066f01bbb26b3f5007c0da019bb0b68418b11f402ea724ac10b5e82ea5960100a96330431fa0a6a6d5328ec10a2c029c01fc1ec1eb66b0a29c1df4101f7a07107ec0bcc20be9450a6a41b790a6a8007dc41c7a0a3cc28f20a3d028fa4f0541620b043072c018a9642f371c00ac9c2b25ea963290570be87fa98ca41068b41f6d0a3bc1cad0a3b828f00bcd028f61018a61e9a6541090498763a996810019ad06eb361ba8ac100a9213055013a8f9cef400a6a860adbc2e330ba802f21070fc1c606300bd801f820bdf02ea2071b81e41e2e0bde42f6d0bdc01a260bde02f723e6067fc1d740b7d4ec819a0639001bfd0fc0bdf41ac1e330b7d0197f102da06380c29620aa1c7c89f0fcadf194e813e43b0075c805049551161230bdbcf8cebc1d71002fe74ab3e90b9e448448801499c1c6326b070ec1c3c0b6e02f3b 0x499c2b3e23e0a3e429a006fd42dfd0b5b01bea2ac0029623ef0a5fc29f30a3fc2923002ef252b0a9c02ee50a4aa16a48681007c12c02f2907fc858829ea0f70b6d402594841077c940e09c2dfd0bd946d02ee21640bd901efaa97c96b041c760bbe402a614810bcd82f81ffb3b60bfec2f32066a885260e1896e401d08581009543305bb02cf3edc9439042ce1078a040bac0292d302c380ad9545cc82810a5d82922859321a0400a7ec1cb106ad07a029370b40a5d028fd002ef00e0fc2eef0b7a82f3d066b801d084c10bcfc2f6720215086011820bad01ae51aa0a4dc0064b82f6b0668418620a49edf6996810c1a78066c04b02a2306190183c2b50788001d4c4010b2e0027d0b7062c01c78063a90fc2a2142c12a271002ea50a4882eaf0bd9c192a002b3985a974a04296a0a890000edca507b729da410655340be994a82c250ba8028bb6bb0a2d828fe067cc28be0bdec2e3e0643c2ee30b6f82e210a588e542dae5881c18740bbac2eaa0bdd8ca820bef42f31065a41978064942f62006b7aa5882410628c89a1d658ec10bcfc1937754921b07aa5d8a417e30035c2f2b0bedc00a6e81baa1400658419700bce818fd101ba9060d0182c06eb6a58c4241))) (cond (Nat.blt j 61) (cond (Nat.blt j 59) (cond (Nat.blt j 58) 0x1070d800bd9c2e620a7982c02b018e00a9a5f070e41f3b963a20b041ca1edca20906ddb28ac1004982baa0b60da965806ea7086c1682f610b8f029e00bec85702602a633b31290b7cc2e7f0030b9f82df23b2e9875290419a10bef800a5e04982fbd0668004419250a8eed53086c1070b99b060bc802f330a5d82f261a80bea02fbb854a91b042f7b84a963a04197f065f081f807cb82efaeda762904e80c0bec29cf086c1002fbb0bef82fbf0bf842a3f0bfa440bed8029d50810bfa82fb006bb82da50be901ca3275078a02eeea5c863a042fe8379001976547631a041e250bbf02e9502010bd941aea0bddbb61d8a410cde018f307c94dde97258e81002f370bf901f23070d551cc4281002ef40bbf04741920b044067863920b042ef50bbd02f220becc2faf002a290a9889941eea2660a6b4006fdc2af506fec0070c7a61d0e411c2977242971edca9290430a08002a1d4810beb42ee50a8b4a0a5b89909bc2b662660a48429a806ff42e250b5d01bf22b4002efbda8743904296a0bdc02eed0bd8fb6a4ca410a5acd0a3f920a4c400075413041e10f4192000296f0a5a42c6475a921a0420b6c02a3007ff42965002ebd0c1ff70be942a2508296623c 0x10b68400e2bc2f6d072cc3820edc92190428ad004f01a6f7a80e1e10841e390e1c42eee0ab9038ad0ab01e062c41c61075f838370ba984804382c0e1bc38320e0b438b30bce1765a009720305a0b87208044069ac2ff3069965a21b04032884c1002ffa34025d8dc10c2ff60e28848baa594e4106eac2a710050c2aa80aaf8b882a290b0942bfd0b08c38281201a31bd1360a39a125486811391371c2ced002a7a4760610a89c60600afec2cec0e09a54e882c11a006fd0000b54310438343e80b9bd9a9cc6482c117dedc9529042d6d0a2fc2825a9531090400be9438303e40e1945dc2fa00e1dc2feb0abdc2d6b069e41fe5875ca2b06596882c15c00b965180418745ea0e0f02efd0b2ec2f360bead2bc29717710bc8c03724941dc9210907727a8ac10a6c43dc29710e0b8025880c1edc2109042eef006420305100a9866041874061d41f7406aec2e3d00ca8650438a01829f4142a6f071072cc1c63071e820bfc02feb0befc386b0eb0bde438243b80b00019b20b27818750b31200e1a84901d36963a21b042f7785c963a04ed41ab0064c000bcd029bd063f829b71c4001fb807c516320a04297b001f2a0a6c02a690a6cc3864ea964390438c2e590601) (cond (Nat.blt j 60) 0x10f63330028620f50a9e42c2aa65c93b0505d4c28106e842b2ccba6329061298c68100196a0aca4cb43c02c250a3d01d4c420107b9194e486c1a63c21b0438670e193b6994a41001ee80baa01aa33f81938800e1bc38720e3fc38730e1d42f75dc9e52b041d02af20759838aa0e1d42e39865920b04382b0e1f4382d1c2ff1141db0078e42ab4101ebd07aec2fa10e1dcca3b6194a414bd07b902ea4069fcfd0032549014bd001fba0c1fab001aed067f82a7a0ba842a680a28000a4902aae07df42c610b4b01eac0660018c387642a0bac438ab0a0ac1e330ec06a942923065a7c953a041f7b001a23123441eb20e3d46a4386501208383f1224028bc102a290bdec00a8a50382e88f42af1dcaec9b040372a5410aacbb24842410bd982a3f0097213041d6a072f019c2c3a0b0ec387b0b0e03e4700dca87043828b7da86a04383e0b0c06842aed1f407fdc383b0aaec1a700a6e02af107ad53a1c6a482811a584ca71a042f2d0fdc848045b06a818620a9e85b438693fd3a7101eeb0b6900082ef32e80b99d1b838602fd0e1f51d81b7c0bdb40078945f02ae81ef0afa01a6b0e0d81eb04e31a1061d828703ef0aff0ec8ca0a8c4e0fec38a9317620a041ee8 0x4010197e0a5fc1ff40a5ec20aaf828f80a8dc392c0e0e40422066dc1a3a07792106482c107aa419bc0e39038e1002d280bfb15fc38ba0094321055f039280aae802550d4107fbc297606207a9bb594ca4106f8838e0ba8ed6b055d95d000e0a9bd890e3ac28370b8c82e211c20e1bcc0e5fc28300a3c01fec0aad829737c00c1f2e0bbb81ae9009542504cc49b0998abc392e001be11ea0c2fe45770a8c4adc283354a921a04392c12a0029720a9d41fe70ad80296e0e4ac8ac2b3c076e08a41a2e22a0028220669801cc4081068b02a2b3f40a8a42aaf006de61d0c64107f8839760caa039272380bb984cd94a482c12230ab07bf839230e3dc38fa0e48838fc074bd4f000e4dcb90382a742a84c400aa8038280e09c2be91b60bc88183e0aa981a039360a0a419c38a6007540204906b95ff8386d0e39c392bb76dc2b042faf0af0b2651920b061d6486c1865921b041ff5437510a0438ac0e09c2e10c2010e2a038210ea46c10e28c386b0bfd800e1bd40bfd4386a2ba26a00a984204390383d0839220a4881cfe1e507bb800be9829530a600dca91041d770a8073f03837404907ce12a54e8110246128007fb41fb20a4e594e482c10c006fec1ce50a3e82b2f)) (cond (Nat.blt j 63) (cond (Nat.blt j 62) 0x41d6c001dc2fa31039f00a5e439a20e6c42ae50e4f82a72078f81e2c0adec1e6d0a9c01c640e2075bc1d2c0b7630804392a863a20b041ea107cdc4dc1f6c0e6a800e09048c2c44904983ba1d2482c1126078a01dbb076883b82eab078f439390e4e8021d51810bb9c2f700ba74080419592a6225edc94290470a1e82e7506a181e3f1700a6e81c3d0a0bc29b60ada82f320838b20bdedb002f272610a9c82af843d0fb7408041a7400fb87406dffb5a81077f01e3926f07b88f98edc396f0bfa02b3616d2290038255b80a9c828a80a1d03cc396e6838ad27c16c07eb401fc0670a0a01fe3110c6482c107d90a8c1b2600652010439630a2d828a60b8f001c6ac2afb181f690bca42881b24852920b049e9784db01f3500c8524043968dc8ea5b0438680a9c0ba3a950ca4152a2720e3d02dee0e3c401715210ea0bda83939075b8393b57b0038a30bdb021700e90e4ec39380e59c393a0e5a15e81d6d001f620bc881ec1afd00c5213053e01f2ea64c52b069f2592810a0d82fe4078fc38eba86c52b042de75a27fc46c06c93b7190a41a7c643a04007ca42fba009420305488032509015350038f40a1802e3b0bedd01ea082a350be0a6802ff05a30a1cc2a3d 0x6cf294a8100da984049c439bb07ef41866952a10b041af2fea5209041c66edca109042b26d86ea5b0618b286c16270019b60e5f82dfd0bac845ea3fb0ac8d4fd8e091460b488dd471fb5f626b0e6d4807a848e198cb00397b0a6ac2dd882014af079ea9950ca415e76350babd50d842c10abfcdc57c8500ca966042cfdb3ca62a047d499439affea6209041e7a23163c1000e6ca14aa42c1b3d852a059ec8814d019356262a50038340e6d41e710e5c401b700c9624040325c90100c98260420add01de306f901f230fc0f10e0c039ff0e6c42af40e5b41d3b079b4393a071cc01320aed82f663c2fa00aa8001950cc1cb65439041e6a654943b041d3a2760aed42aa3071b01bfe071bce802aeb009764004026191c11038301b426a0aacc2b290a1981a2f0ae941dfa06e17b075cc9b031d906010e2942ef40e6882d240ac9c2aeb0be941bf50b4881bf6075f42aec0abb420bcdc68098829a40abd42aef002fa90e1901a210b3b81a270abd01a230659818e00039f60a5fc1c630e6a039b70e6a41ca3074e8297426900b8656042af20e1a42aec42c0abac297c0e18c383d0e1e4398386c0b3d3b2a4ca410feca88041d27d7ec96a06d75d928142f0adf41d70) (cond (Nat.blt j 64) 0x42e1cc2010e8a41bb1181ef90e7e01bb00e0ada8039ba1310b9f90dc84281437520a06cf69ca81a72c91b058c199c00e4b02ba236f7ee73b6e11c50e9dc39f9eda9519048620298a544281620294af69b952c12d6a40e954309041f3e0a7cd98569dccc00839f3071fc1f3d25981cc8000dc955057dd7e4025944c1642951b057e0282983a642a057e148ae9b252c1a62c51b042e9882010039bf0e2e42b363ba0e5ec1b7206dcd5a400c38203f20e2945ac69c1ff3070cc1fed06ed01fa60e68dccc28e157f0a388014840010e48828225610f9063c839a5008d861a50c19f40e6f02e3b56a543620b050e0383667507b8400b0881eb807ae439b80e5d8307e89cbd6a16c059c32a1c20107fb80070b4594fb02ff70e0cc292d07af85dc1bac67107fc41f7c3d99589080aee4b9ca00387e009210404fa94c5380025885c16a90a7c42ff42bd0e0c18954e41af60acf0292a07aee1ce546c19854319042a2617266c0bcac1f77ed95219041f7807de959562ee541eb027b72a4641862a91b055b18e03061c98f594aa46c10aec0dd40a86d95b06196a46c15aa06bec1ff163e0acc4af429b4fe951090400e790032a5581eda962907aa588641a965219041eb2 (cond (Nat.blt j 65) 0x100edcb70661f25ac1000009f0402e5d94100c9765040372e4810a6b5ba83fb6ce010e3d42d770e3d83a720eaf83a370e1840372cc810e3e02be70e3e438fa0e2ac38fb0bfbc2ec2860074c5bb1bb429a506ee424c842016ee07ca14d01e3a5bc0a0f02e42f3c0afac1b8392c0e4fd5456d402588541071fd6f6cf1d8a8106ef46d82f6b0e7954cc2f6c07cb402a1d5415ac07ca0d07c983a260c1f2e0e8b439ac26e083a620a20a30e8fc1be60e6cc1bfa0040773f30796b43ed0b0a000e591afc1826edca659042b850e8ff72a486410743bf0a3d8287607cd83aad2e772be95421904f998b61f2952810e8e00962a51b041e81f2c07bedca51904bb03a360a3ac283807bfea6219041ce207ddc7ea6b04dcda983a2807b072ac3a3307d0ae8818bf07f07e6a501e0e6cc1d83a330e69c1f226b507f801fc007f8c0188410176f2ff5bb232782c3b0a0fc1efa0839fa0e3d01bad3f5001ef70e7dc7cc3a33edca219046ac00e98cdc839a13f03a00e3f82c7c0e68029360729039740b69990b0fc1ef507bd82d630e7d439b30e5c01efb1650c1fbf76c6265e506b9c6d8cb0690283307d945983930076944d54e48428113a001c6aeda92190428660e6842c65 0x100000003c1000001f0400000bc1000003f04000017c1000006f0400001fc1000008f0400002bc10098763040261d9410edb9680403b72d41)))))))

theorem ok : empty (outer blk 66 700 67 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 66 700 67 CC8.ok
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
        exists_eq_left, v837, v1692]
      cases h 6 9 12 <;> cases h 3 4 5 <;> decide
    · revert x9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1692]
      cases h 6 9 12 <;> decide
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
