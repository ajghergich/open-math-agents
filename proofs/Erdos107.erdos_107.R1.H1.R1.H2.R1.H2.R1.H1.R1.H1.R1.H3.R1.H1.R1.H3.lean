import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1

-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H3: part 3 of the decision list in reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,true)],[(291,true)],[(3038,true)],[(1692,false),(837,false)],[(1692,false)],[(837,true)]]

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
  (cond (Nat.blt j 33) (cond (Nat.blt j 16) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x10630dcba88041932e9d82410620ba751804098721090401cc840100732120661cc424173b962a043b6dce0106400b86340402e1cd0183b962a04036e1841db87609061ee596810a83218040361d8410fedb880421d50e0100a863406a2e58e81062fedca0907fb5d824100a8761043b6ea201badc65a0429b6e9d82410ba543805a27190c824106f0b96438041c32a5902410ba753805cea58a81ca75409043729ce0101d7719281a5dc64a043b5d4a0169b0da975805cfeda909054ea58a810eda5380400dcb838043b6e0e01cb87609041d018dc00c9643042e590a01a642109061729928106906dca95409072a5d824123fb7182414c0372e8014d1da8540904e0feda880419bb6a5824122df6a568119415601185dc64a0520ed85280530b87528065d4842410ba9758043725d60100ba96307f25d824185a964a07b7f262810ba8528043fb6ea01badc98a0404f19084241b7dc65a054dd90a810b75438042e1d4e0198754090400a85418042e150601a8b965a0402e1d501b8ca65a06e371968140032ea1010ba8728061ea59681edca60907b7190241c952109072ea582410dca98806a57192c10ba9528040985410907255042410b8542806e3725681 0x616e5928112e0ba842804372e16011380fe0edba580429a96e58e810a20a532180589853209044ec2a14c6010ed8538044e04be5d4c424112c12a004ee16a58e810bf0853218042fc3bc3843c03ac0a6521090719484241985210904014c8401005321204019484410dc852806614c4241c962109041f801d484410075315041883a43a83acf0da96280438860ee0e10e30be0ba5428042c41bc2c01b2a1ee5ac10a75438042a1d4e01124001842943ec3fb662010a01340fbed9540904d12112b382ea1ce013e61cc8241c953109042dcc8601b7d953a04000a98660402ea58410ec00ba8650402e995810ee0a31c2f5507900dcb70041d04a02e1d46010f50b7541806df299681b7dc95a043f43fc48448c2d80204802dbf2a582411841250d85428043d803619501541bc1b41d41c428800ba5c2efb7f2a28100906d0690f20b75000700f51c1b02b6e36996810fb0ec003d01d429d90e01075c9641090401950441141d03d01ac037299c10fedb7804196e1f69ac10bc0032a58a01edca90904a08754180429d506010e7729ee596810dca878043b6e1e010edba78043802c82e150e010afca854090400b60087536042a1d4601087321806ea1d8241) (cond (Nat.blt j 3) 0x11e11a91aae64210905d241d02cde073cb8530905b07906ab5ca64a06d77252810791c7bc1b86b47cc1ee16a50a81ca93209076a7992c1b5da93a0400a55c1c030721be1e4da8760905f1271a71a11b31a81e91761ed1a30261d442411c80eb0eac953209047982e54c6011e90b817e1ad0ba9538040443fb6d6010f51391af0b61351b01261d482410620b75218041886c419000671b31b90690fd0c5d0600cba91046983d46a01a8013f1ad1601afed96409048b5d963a0400dc642806d771928116f00b543404029951410b53218041c0b0dc8538045e83805b86e0012e1b716d382bc2c05ec2e44dc2c42ea5d2011781689742109046841809129644edb0bb0ed8638043b61d60112587dc64a044a82e1d0a010ed7538045825d4c824106206c85b963a0400fd28394b1a50640e70b8521804e16aca85209041902c400ba96380436a58e0113248032591c1125173c942109042c4f0e70e8cba94090489875309045fc1d4c86010eda87807194c824162a37196810ba85380400ba87580421d48601ca8760905d6a50a810dca858043e95167580162064302c4d0ae381945985a4198000c65450449c37190601006421105b3c3b6a16010a8543806a3719281 0x1d98760904025d80c100c760307b71d8241edc860907b725824100cb60704372612010dc985804f28600ba984048fc9a83f88e44a403b6e90123d1235e96e5928122a7c7c8295086011f00790fc002ea18e010f400a8603061daa42c13c01bd0a30ea23e1a50eb13a0ed12400a765404688029d80c11a4308d402a581410ec854a90b0468c9849c088110a01380a100032e8041876ca0b061dae82c10dc875804372e1e010e0b85ca0b043805f03e6153282c10aa001941d908601c964209046f402e59101a643209046e82e5086010a20e6483c841ab22c1730754218046c954209045cc98001ac75b964a04372dd6014041a91ff1a522022c17023a98542090401508401067007a86a8e1b92333c7a420a51f6147e03887e87c43b000d87538042880361d8c11a8007c87c46e325d082411f21b80a9743804b0e80854318043cd0dd88681002a039c3801c829dd6e58e810085434041ec2f41b83b6dd6010ba0bb1b71f10ab0ad206f85fadf7192812260ae0b74218046ee61d0824185a974a042e1d0e0197432090406c3c0eed9420907250c8241b5d943a040654210906610842410b8506c403725981504a05b07883a5a00dcb52043d00372e001166)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x402194181009f820b20740a017207d072001b45909f0bc84c81acc98ae8aa03b9220037261010b30c1c07944853960b0400792f63018001e216d1e80fe17816bb5dc93a045e44c7b24c82413c000ca98207b261da41987ca6b0403261cc1332a5d0241edc87690725d502410a9753804af0188af86dc6c05886d94ea582810f22e11402e2dba8769041982a1d0e01005e4900ca9800403261d41c987309072614824122c2300ba9858043eea16012aebfb668118500037260010fec988046efb65d0241b5d973a04500874360439c89ee3725e81c97320904087a964a076a1d0241874a60b049f3fb29824127c0eca988043c83c00987dc6b04c1ae2ae1849849048048c3fc8f08f40fedc76907fb721a41fedc409041dcc532760b045d85bc484354c860112b16d53b960a054f7242810edb858045a40325804126bb87dc6b042cb261d0241874ca0b049ec8a04d4ac72a1d024113816c2301b222f1b622e0fe0ff002e5d4e010dc753804021d4d0117a754960b05d53282c1754c60b047a002a1d8c11741ff23f2222a8ba7dc6b048a08a88ac412122522606a2270690ff122ba9dc4b05cea50a81008d48a9d6a592810f41a5edfca7a040008760307261d8241 0x12350a5b85dc4b069ee14e81edafc9b04bc88e0e8ea17712c123a00b98ca8e80a9c0372e8813a008190f00a0662e597292c166e3658e812a80a02a6327640a060ca502c12a3876a94b0402a500c122b4089cebf2a5952410113ca894c9902c145ded965490400b9c98754904ba0d00037260810a0277261d6592c11e72c9ec9e49e03721ce01875a64b061d6a52c1875ca4b04029900c11fdedca409047e0e80c8000b7540804c9d5028127d2721b4b7d963a049c86f7657992c12fae64320904000654030661950241c965409072d950241987640904025900410b96518042e594a010b965380402e595010b954380418d0c9d82c10b97438049009874706610c8241028ee58281482e8c86010ba983804caa58281329012009875504acc780cd09ec7848c0cca994c82411e2d653209047e09de61f196c1987d65b049e180dc983804ca069c780800c960304426c22d00dcb72048f08b48ec5cc8c88c48bc8b8cdcc8002a580c11743372f033b00bc4cc8c9c9d0a904983e89d402e1cc811202b027087a963a04ce0ae08e8ba88f8c907c4bd8083b960a060ca582c10b832180402a7007540305505d82c120031500c1954c40b043715060100dc9540400ad0ac) (cond (Nat.blt j 7) 0x431a942600c9755045bc017c2a63ea3f6010cc032a588142e0f802e1f29ac14204263fe36a1f33e43af1f500bb09dcbc8a889d44b09c4a908c04b49c00250c9410b9641804eb3b59042411f123920dac53e608a948f83c88f10a10b0034f9869c5a2d769ce8117b69d82410bd0be13d008f2a1f592c10bb528740a042ec4e8087a943a061ce982c1a87d93b04ff8ef1088423223400407b0fa0e41ac1be188f0cc0dd0fa8bc41b0fac1b4a949fcaf89a47209da87649041c4ee81cbb6a502410a02313ff22f03261d924112c06c33c0069c727a2b92b2537640a0614e502c12af876ca4b04e2ad24580f8cfe4627d267ca87649041a4bfbf2a5024100ab41acccc01d94c010a63341e50641a1db712c1184ec00b12702712aa06a06d0ec0b623c74ea890680a4fc9654905f3b9fedca4904fc41909a9910b901d4c9d942814e597102c13c4d8032d4c6873940b042d8600c9401049acc944cd53b626e0003190041131201b8ca4f2bf39ce150281a7b963a05ced502811a532000cb85704ec32d4c82412670edb53804d22936236314633b3e436423d0ad3098c0008754305d875dc4b07f2590241964ca0b04e98cd83b61ce013be87b963a04ac0cf4bd429cc8601 0x4999328c85932268600c9645072590ca4126a0e83b22694750ef3221fc3753e63733e84213232212234280eda738069d7712c10108c889088337200a8754047acbd4cc88951991848b91a0ce91a8cf001fb36e3fc1fc4231ea768540a04c9d19cca404641b13372e9150832a58824106a3fe53b962a043b6e06013fb0ba14b88047c06a3f306c2360be0dcb818054cae82c13f981b540a04372d4e0123d2a500bd4cd0cb4afc9bcba8cb09c478ccac79494612fb3c643b0d1dc194fb82e48c8fd84ac8f09da1f29928100fd4ddcfd0fcc9c14edd0281089cc9d04a0afd0a801e42e23792e10032a58e012ea32d00dca9504be0bf8bd82e04902c49bc6b4017c1f1fc987690726190241c985309072a14c2410ff0da9858049a42c882f83e8a87dc6b042a190e012ecba8dc6b0402a13b942f26f00dcb820471651e71731740f91a73a40fa4621a0a97c64b0661f192c1975c64b042ea5ce0116c1b442532d1a92fe2a92fd538740a045e05c85dc5cc00b91e91381ea42932f0f61f02e3ed9320904edc03658c010fed63804e2f32a52be30a1c31ff27d42ab87d96b050ac03b94200e10b8540804ca1502810be43f12526fb8d953a0403fa3b63b53b443726f26d))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x178e88f95f3b108eb53ccaac2f46f48d039d29c30e20e300eb86f034b9169fedc649045bc2fced404a52630723250732740764bd00ff4ff93a583ff1e00ba98480528cea06ecba52881c037210e0107000cb847072d0c82411d2e0bf09bc02dd0d8100b8736047b07ac24ff0ed4760aa2ba2fe1b30108022fd2fe1b23694b402a1f192c136b42236a006fc1b079ee3710e811e700014c80c10053205040148404134a3ef4ba00a97610402e9d9411d1cdb2b94721a61a7153d03853d421d4c60147432ca75c64b054c6582c11b526e4a80119c62ab75ca64a048dc98c046e1304ee46500032a58011ffb729a41004fc01d94d010086532043cc2a614e01005cc0190804100643010661d882419876309041d8c8601986320907258c8241cb632090402e58d013353360edb638042e4c8601382bd1b50e80259514165b964a04019505c100654270401950c01f6432090459fb73d92c116709146b239107f10b8e88e80000954030469c8907e80175432c60b045b2eb710e81169010fc7209c43bc025900c1964c40b052a4edc9b91e83d07ccc9c884de8facde0fb5098ca08988a10b4720016f00c9605048c88cc4c8ca5502810b73fd0a91361370e00641ef4601f0 0x14bd42557d4bfa85c64b054e12ec2e803fc240edc6549054e0032594c1261264532c60b048c13bc98bd94c82414b626aedcf65b06e3714e812690044fa0e21f687b964a0439519d2c8fe92c15c92cd2d085600da853804000965410402590141964c60b06593242c11b50e91bc2bb3f30c23f42251ff24688a06a4e506b13d0691bd53e3f6008d0fd14f4fd404ab4ec1ab4e81b74e3007320504020c814117e1f8007e145200e8069372561d650ec10ae3ec0af0b00771e3541e47fc5f46ef2594424117d56d1e03e61b538fb092b4965dc4b06a3658e814bc328640a06a1b712c10a865180726195241865dc4b054b4ecc0493177a8dc63a04c5d942814b40b97318046c80261cdc1003e08a403b6a10147e1a21e317017f1712a600021d95c14b12fa0653bb3fa3f3542e5902014ed0b558cfe1da50ec107b07d0b96318041f8cc8eb4fbc280cd0a98fb8e353f87d462a1114e85a92c45898c7282c11a8b7dc63a050b40367fca964904600032500c1631c40b0468ee3718e811ff02a5b712c1b7da93a050905f84e04f10d4df400633ea1f706446d3b617d13700ec528d3dd1f84c3260c82410a87308040261cd41001981a01a41acc84df0ef8c8cef09d4ef45) (cond (Nat.blt j 11) 0x765ba92c1da7ec6b0471ec20d427da9ec6b04af55d94cc000dc6450771ba92c100dc43707a90c8241b5ca43a04642000dca970435a7eda9649052a0ad51d14ac7d48ec0a87d43b047ad4a48e403f9932a40b057a09a40009875305200edc6504194198a9ae1f196c1275276277009754704f8cf88f8020a823813c4613e6076009bc3f96fc01d90d81007642607b71882415700ff863c62b0658f18ac11b153c238121406c89916b048d0ee61f592c10e50e64ac0e72621cd93727992c1432960b06eb250e81b8c943a049c8a94028c814106826f009e52d88e0fb52b06812aca8c19819ca888f8000dc96504bdd29030f00f10f20f30f40f50f60f81c3e90c82f42f82fc279f0600613f52222392a14a90650641e223c014c88b83f96890cd680023b07712b70ed41e01943c90c03d08988a89d55f07f80fedc96904bd4bd81cc9b8188019501c10eb0ec0ed0ee0ef0f00f10f20f3875963b043cc3d10b001d50c010b60b74640b83f6309189d96a13b08e0025950c1009650506597182c1965c90b0591b7015b02ec98d49c3bc3ccdb54993e10a1382a1f196c157f4e100b8534055914e89cd0fc2f09c92b16992a002b00d1f51f82e11fd490c4270f036a523 0x143f0d8d54c1254a962a0400b32108050dc84281b3d872a072a1c86410000c84101003210604010c80c1004320504010840410ad4780fedb68055ad6bd895194c847e0a9c1d96c1f70ba40190404117717817917a17b17c17d17f009653504680bb0bb4400dc86504298df0e9cdecfd94a58bcee8eecfd15ccf9188d094fa92f4facfb11dcfec2d5086013fb47d5b75b6001cf718c8241edc6109058c8032184c15e5b75c64b0489d6c88a0fe0ae8713c13ddb53209044f402dd4d815260e11036211333792fe3b23b50e2008610604698057e3693771ee3a200ed81d01d41d81dcba0bec1e02fcb9804ea47547343a0ced41cc1d2d7250e8100ca10e4ca5142e4824af5f53ad1e92bf336013d885ee2e533b0ba94380661770ec1985c63b053dccf47a835662265e1438439437932a60b04d9cd9804f8095c4bc8bc47cd0d50dd0d96fd0e47fcae5090057333e2b833f2b933c0c01f247b4bf3602ec1b44ab3355624a93362b72b8422d97e64b04cf0ce8cf400e62765b217aedc96490508c398580588018c80c10e61630f3165378100007653204ab97b41f8dac1f404b94642f943e00c932307b70c824120cf6d7718e811b14e9ec63109056cbb6588241)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x1874ca2b0438590e842c100b742404d0b72108061cb286c1010dd882811159c1ea58a842c1962ca1b047021729d281854ca2b05d0e842c100b542407b72842410b521080614b286c100031d91c100c64350590f28ac1ec643290765fb1ac10fa07d5e76b20fb00ba63604ff8e9d4074075442a2cf65ca8115bb01f3b728864100ca6420590e886c1004436210a048753962b04189aa0b206001f02e50c201065640536210a054dc84281ca96219072a5c8641743962b054a406a91d80660b85308054f89066753960b0496bb67d2cdc0e442900641c9a6dc6baedca32905c00ca63005d00936c4b60d606f5d865adca95a00ca63205b01c41d0b8531805d537421a05d874a92b05ac9fca9742905d4e486c167200d5976196af294c45078b5d974a04f0097433072a50c64102152a4ac1854962b056570743921b051f93cf2a5d8a410214e58ac12c02a5894103190c4241682e50c601b5da94a072a50ca4167f26dedca20905d3298e81631a20b04005431080590f086c1edc21090403728941b53dc2b059d82d4c4201ca921090614e486c10069d8e0ebc0372994100da852051bd3e03fb6160174a963a072a1d8a41d87ec6b06d769d2810b54308042d50c601 0x11a90bf01ea978853254f18ac100dc95205eb83fb656016e02000762108042f801884081da87629042f82e58420173beda9619040edc621907b658864100b9624043e02e4842010e05fda85d64b047ddcd0342f33733a73c973c62b042d12cdda401ec0b60ba972807b6a5da4134eb3da92a04f42a4b186c154013b4b64e132b4ed5306637630fb875805da1cb002e9d58100fba8405aa9bb41f96d55adcb849c4a16d8489d3215c4ac2aacf718a81b3da82a040318854129cc42b91f82a03943a5cbecf550a810b15ee00d8532072a5d8641eca9769047983fb54e01537610a043fb2a201d5ec64a046016f1ca92857b158f2a1d86410fd0ff437610a043dfb61c8641fec61090402e1c901bafec9a042e084201ec96109060aa586810027204775e25395aa0ee5e05301988448c3cc06fd46a08fb8bd9bec1d02d8aec398b0aa0e50001d0c941084802bc2b41e16fd4b43ac0421760b05685bad68007340ca985804c8bb729da410e2287531182bea588424152726f876ca2b050c5882c10b20bb921a20b0450bc6e2577002a42955d83d9b85b8002b7a6431090590e882c16bd0b60ad0781c00e4063b3d852a06cf298a81987621904029884c16c75245742b0) (cond (Nat.blt j 15) 0x6cf654a8100dc7b73e9ac1060c7e994ca4101edc2e990e017e8238edca649052c0f873962b05e8a16e58a817e27e3085210805090182a0fb873804346206532c47f060a938d94f286c1003fb6ce016ffb3d962a05293b65906412384bd43a9948641652a41b06e3fa9a81fea410904012d962a41b05aedca41905de5bd91cee36596810a9002844f801884101007642405e84019080c1964ca2b0401084001135076410806592886c10261d4ca417f100c8754053fc60b96208042e988201edca62904fa1885da8afedca29043ec39c1cc00de8d7fdd89da258b282c176b02e329d6813e3753a62b0772988241010b18a8dcbfb7286410f30068ed771d2813ba9d0ca41dcfea7a0771fa9ac1380b85c64b04e0b97428051ed8c43725d2010c1883ffb65d8a4117b1370019c4fc4ec4a18b0150842010054302044843a3a9d08641743a62b043a003aa5d410e90fea98804ffea6219043c4d014b9eacde93d400c5c43d1e183d40325d14177c0179ad72a52810d40f10a80f40ed943a21b040619943c62b044c03bc3c43e57f5ddddd83d25d318ac1537420a045766ea64319042bf65fa9ac10bb0e5972ca1b040dcafe6b07b7298641fe64209065ca986c1 0x1005006432505aad58832a1d60117400588f41153257622412a590c6411fe6a80754308049e88814f9a806d03b87e5bf84b89900061850ec67f15a71401d951814e9b75ca4b059f42dd4c2010e500d0bb003c03a250b286c10bd064210804076b2bb43446b2ee4a900da9820402a590c10a3208d42c44d61da50ac100a942107b7290a4100cba43048672876ba4b041d90c2010af002e5886017fd009642504183d006421206e17292c1062912f77290864107e77c06b07f52253d01ce9f9432150e01008654104021950c1085430805a8002a19501edca8590402e19501008764304214c42017fb5af171150cffb72a641edca9690462a1edc965905fc81ad0ec90ae061e97f5fcc06bd46d00ba96604288bc41e819aa590c2413e73e352e52f0fb7258a410744f50002e588810657e606600ba6260432a1ce010609418260650ba210807b6a1da41b8ca95a046a8036a6001653ca2b04186a60191d880372cc812118818680606700b87308061d258ac10075302041d0842012aa550864108542080400bf952a61b06cf254a8137b72552414ed0fdc98807f990c6410b903a994c641653a42b0594e842c1dc9ea6b057fea4209045a81866d95ea4b0654b286c1)))) (cond (Nat.blt j 24) (cond (Nat.blt j 20) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x1b3c872a07b725da4166d1231a101ae83001a17841a819350fd064880062e41935975a64b06e32a5e8100a889f46e41924014c80329918123ab3ca42a07b69882411fb72586410fe842961b07a990c241b3c842a0418eec8da64a05e8806310f35b47a1063b3a9908641235709885effa9086410f90fb0c192600b87500478c5b80596bd80648c3e01834019e51a5df018e7fa642190403ea59410f8edfa98a0418ee7e90018e03300a10096427052fcd8832a50a0176c1fb62d4fc07500a96410402ea49812a76240f60b62705a74fc261094ed0955e14cd6f018f90ba063ec18f85aa063e800fc7fab3dc92a043f2cf650a8157e92ca61a05da03eccc96dd6e14d904281ed94109061da506c11418f41be52a753942b0498c029840c1ed976490418e422c236173021d658ac187ca65a041d4842010f20f300ea965043d0580000c9623042812accb97e8032a6101baca98a0539e5b2a4a817d7c108c02a588c11204e7487c44a07ec3c258a886c11781282200f022b0e706091f947e558a58f28ac1b63ca2b0428d6e05dc2dd882010b9650806df659681b76ca4b0401948041062f42dd4820118186c96ca94a043b418ba07642080418bb942a10b061d650ac1 0x1066ec18b9769754962b05ce1d8c18b6065ac8a419e7061b03eea0e01bafed7a06e9ff9ac122d85a962a07f99086410a91b3d75e64b05d4a586c1b3d752a040066f038d8f018b30e5062b819b6a8b962a0418f6061bc2a0842010fba73806ebfb62816f0ed9876906cf660a811c19a56bcc9854190726148641982c41b049ec62b1fec410907617b12c1001e54854961b0522ad0754108050d85e64b07f9904241bafdc8a07727f9ac1000372e90100dcba60403b729411210f200b985604183d6f663d0b01b20fb0096325044c48b98ee58a8152b174063c46e88b94c418f207a064e8192776c692f55dc196e064cd2f94e45e9cc01b01844e1cb086fb0087530040261d5c1060a032a14e01061c53061cfb72152410a6b3c852a0429e14a586c100af2eb25d681063f42e94c201edca54904afacf294a8172a961a061ca586c152a961a06cf69ca81b3ca72a0502a400dca77049999f2d7720a81edc7219042e9d82016ed00dca8504032a0881ba8c72b0402ea1d01001867061a0193347b0f0edca8690418680f746b67f23d66e0f80f92ea2e60fa2a42b31ad0fc27f1ae70580183e0fe161b3ca92a07b6a4864130bf04dc784718ab0b872a61b06cf25ca81) (cond (Nat.blt j 19) 0x55f82a60c201853c62b06eb7216810fba53805dcc294298a01fc019310ba8308041d819b72fc667bafdc9a05dc14dd90681068a82848c028819bb06080ba803b718c12be753c62b0447e53b6062f0d07506880bd08a0197442606986e371d6813771ff9ac11fd11af807382fa00fec6507f990ca416bb1fa155beeb6616810b62ee538210a04ffe60b186c100eb403261541985c62b040214c0811fc2e8952c61b04fe4077f4a00a60a76419bd42d5a64b600c6541049065fd0b819fb063e421d4c20187b962a05dddd8c18f5087210807b71906415214367c4887e7b7104241739972c41b07b65d52413390051f51f61018ef064067b53e419589dc912f5b906d8192e4a376677d5bd063cc1a41982a194e011f6d96ec4b041a8b903f01ac0063c98067edccd9d804f93dd888fed954907fb6592410c18ef067e2a1f656c162b1d9900067956d52d59cc2a194a01067a40259494112a0003b6a5410eda83806a1f716c10639c19bf257e4406481dbc04b95e806698197353b53f291949067bd9bc18e66ff0638419e3066f8192a125987c54b05ad03ae9ce01fedc54907f194c641987dc5b07b67f1ac1baed98a0400658019bc23273a067a401bd17b2c193f 0x126d0c1a6b4ef1d3a4d986d42d6a4b106c1015f5ccc1ab506a9c1ab9066e018f133100af4a3f2069e72a5d924100ca973041e81aa316eca96419041a33061e0d881e93c02bbb590ca4132b00192a064ae0ea58a81068f01a330dca8380437294e010a42b56bbdb7532904fa72594ca4100b975605cfc74fd1704ad16527e068aea325d68112c23b068a01b04b51929725d2813ea2e93ed742961b044bc585199eb82065ec192b7e6540065d03e43b1ecc3eb61f992c1073001a6900c987105ea957ea39fa1fcc3ae1ce01069e819be081a6e4c1976069a9ab47d81a7201a9d8d81a716eb1f50ae068bc1a2263b065d487cb183b65d6010b6d97fc6b043fae8e01ebfd98a040fed9769042c131019fa001a43b661601067e01a22a5d964a07f190ca410ac00bed5cbfb7186417aeb71d6817819f3066c10bd3ccad45629498d1af96c01a22538742a069771d281742c61b040068f1ff418f43ee0098c8849913068ec1a66c987619059d1dc418ff068f8019081c11e1067b8a7b2321064fc63ebc98542904a0a8530804ab3b19086413ac37f1aeb65d681428310802bc05c03661481283acfeccb0ea7fb188241c98721904ff10900301a632e9985c64b0660f18ac1)) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x4187b281ae72a827f621630061e418a4081b2647106c901af80a1003778068ec03b6610107513806c8c994087da65a061f719681feda6490594f106c14ffb7106415ff017c81abf06ab32990ca41348b81a7c7a72300a906bec1841bc8f4032950c113b137081af83ae0740194b086c113afedc21905113b643dc2b04bda9fc6b06a57592c1ebfda8a04193d0feb7380654f70ac1b7ed95a04013543b06b8bf2a5da4124186da97dc6b041af40eda988041a3747533c0c19b61ee0688ea5ff1ac157910006ae617699281fc6421907b6bf1ac100de97c42f9ad02fdeb01a31743c62b055ce1771d281067ec19ae00b98a90b9de0619d5a01a75354c15d19ed65329046dd3d3b7248641372069c590f24ac14bd0c1a6506b85882e3729e81007c6a1f596c15687691f206aa03f72a20106af04fedf7296810b8a52c61b07697992c1b3da52a040060ac183637a6a0066e09e41ab80639c1aa227b1ea27a1ec27c181a7a76300c6421041ab6281ab4253d0706a8cbca9521907fb1086412aad95ec4b0404f84038fb2a592410fda98804db46f0912b37cca87549054e81aafec6531906df699681dafec6a04053c33fa97c65b059ecd8ea3725e817f4069d09ac1aaa 0x41afa06ccc1b68064cc02ea0c8106ce474353b64f7007652404180019480c10619c2bc01484001965c21b041d944201001a01bc1c1fe82941c61fb69a817be064b1d52a4ac183a942a04fb81bcb960e990a81942c10b06e9b712c1fedc109060ee98a81a62dc1b0407b40fc0ba96580436a596014c36a1d60100a87520418af15085a0616c1dc1f4233806406dc9ea1ec41b6b067c80c987429061d370ac106da019ef03261d8a412e9876c42b076bb262815c5fedc209041d4031080c100c421304e37c2e037d140876dc2b069db70ac1067941aa206cfa61d90a41fc9421904aec0063b41a6006ad41aee063b82e9d0e0120fc0af61daa4ac1cba9429050ba9dc2b05f84025084c1068004210206593086c137003f25886412658b086c119ec89063008764505d4ea4ac106cd83b69d6011e9d370ac12fa0258b106c10096213056cba92190418bd4b17b32f606cc325908641012872a590a4100a964504eeca932a5086412a700d90ab46d0f846d618e58ac16be32706a901aa8a3b962a04f81ddd3981aa406ba4372e8e010edba380429c1a30068c41afc6647ab665068c818697e87e900b965205fa41a294b3ca65319041a317e9066e01ab30635a7) (cond (Nat.blt j 23) 0x72550864101d06fe41d50820106ad01bfa43234021484c10733429c4bcf73ba82a040084210804f8aa1370ac10ac06fdc1bf40ba8658042ea10e01ca862190402150c01438620a050e084281853dc2b041a2dfb6168107b0eb743806a0b706c174ba82a04006dd419be06506ecc1ba07681019ad07b06a9558bf2a58a4147d47e5b44a006c9aa5b086c1069b43e02a0000dba91041be1065ed706bac1aa177b06ab01aae065a4196b091e94dc1fc506f9c19ab06ac404f70b20b3061903d500e506ac01b35a3b872a0419a9a7b964a042950c20108eb41dc19245b54fc1b36c1be006f0699c70070668c1bbf9854219041a6500a5422042950820100a742604fd055a1cb706c10690068c6b1509d86c10a72108040295090100a75260407a706edc18fbc9862190725d4ca410a86208054ea18a812c1b757c5b8817c1a50ed96580509c3c05ac0065801ab377f06d841961293881f4182f069d42841bad06c84d841bbd064d41b7683ba72a046074a7dc64a069f659281643c10b0658b706c160057d4e4a72dc1b0658b042c154043b4f8572338069981ba401cd9cdc01d90c0107d541aaa06eb03a1d4e01066ac6c8193406a9c192987ba96a061f6a5a81 0x418f4065e01c7c071fc18f800ed87404d953501b25070d45e1d76a5281060bc18fb06cc8182e76b063f1cea18a810698c29c1b3400862130618f70ac1009865105e009853104032595410765308042dd94e01953c10b05a1200eb75380429edd7712c107906fc8006dd01c760075424041d6e9f716c100b765404ea002ea1c0106eeda06dd5ce190a81873942b0419ae1b712c11640f40719c02ea19810f5942dc1b04606bf418e60f986da94a05976a52815803b619010ed6528040731dafc98a042ea186010ba8628041ac02188441862dc1b06619486419865319041c2dfb61a810ba6528058eea0a8106016da65d94b05ecfaff69a81b65dc4b043ad94e0102eb6a6281cba8329041822070c818b072234192926f267389e7259486417e227027a3800f11263b54a598654290725950a419875429042f81b30070c818ab06de41ae206df15001bf406f85ea6196592c1062f1eb018f306ec41b2e070c0dfc18f4069801b7757b06de83dc3e16884e81c3c0da9648042ea5920106dd818a706af9198742190401d5098136117261cca41063f402a1cc8106cb49b1ed89a89bc9ba9f659681001c23070801b2b0eba87807aebf26c1141ae6738542a06a3725681))) (cond (Nat.blt j 28) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x46c01c221e9065f41c6b22e06ed01c6e141cff03f2590a411bf479001cf9065e81fc6b41ba30ef5710ad1f60a002a1b70ac1a85dc2b044901bb10a10be0a20a30a40a50a62fd76ba82a046904b00074a03a95b02a07c419ab007887a47a878c7fc895300a8765041bf70638c1d26072943a1956a181cf2083950bd18c2987bc19a90030aa0661ee865a94b040008763704196a06dd05bdf881c431407e0403ac1c03a194e014290bf0c4a6e36a5a8116b070f00a95dc4b04196a32d83a652a058171b8eda6a043fa1ce0127c87ba95a041a6cdbafc9b041cace8fdb6a060ed94a810b0001c31068942d4019508c143f0651e20edba68041c3106a9447b2065c3261d4a410bc06f90fed1070b42c462fe0aca8edb6a040072f1306f881c01aaa070acfe725950641c965319042b4d868ed94a8100c410304cec29859e9fb6da81b92dc1b0698ee4ac1a73b92b043b698e010fea73806997712c1eafc98a043a994e010ea87380403aa1981738652a06197b12c10019230649818818ee5370ac1a75b94b061d6e52c10a75308043a9d4e0106fd9fa3b862a0459865309054d9082810ed8658044b819c4c000a76538042e194e01a7ed86a05dc4006480f063d4192d 0x42fc5be597152c10bf060c4ffd09d5068112b17f06bf9fc52d18b45a89b49bacf594a813aa00dc54506cf710a8114186717238eb15f019673c1c7f1cee4fdf6bfb26810fda83806e3f69a810aa0e1001d7306afffb108241d65ec4b046072f81c790fba8780438aebfb5a810620ba6538041802ec8a03fb69a01001e0eb81d3c4373e1cea4ac10795700b8652806e3fb5a8103661d5241875954b0419f4067df6e1d5241071ac1d65063d08ec02ea1d81073ecbda87549041d742ba067dc1d33ec9654904298ba48f01aae0ee4e24b0b7da96a057d11efb6a55241eda9419076a7b12c123112e83a952a04ef41d948201529410a0400729c1c620f00ef5fb2508641ed94219041aa4875d94b06e1b652c1b75d94b069d7652c12a60fed878052ac3fb69e01d86ec4b047aecf618a81101d02f02c2df6a1a81ca86549040067d02d5a884e04e8000fedc5041aa7fedc62907fb258a4106a884fc19fd5657b30753108043f41cef062dc18b87e81ff33436e4d6ec218842011a70076526046f929802194841067f803250841fedc42904d1851f91e0542621b072e5086415362300b206590606ed87074841c70a76b94b041d81fc1e19d4047b5741e81e00f20f3538) (cond (Nat.blt j 27) 0x1076f81a60701d697f8369314ec250842016335a827f281ce0219c5ccc9db6e1d8a412a26727a73ea06df81de9076b41c7b074b5ce03076dcad3b6a58a41075c41bb672b009ac1db7dba942904abc196a85a943a054f90e4842810052ab72e67026706cc01b3b06694ab01cbd67c0778dcf19c59f81d2706fb1ac1d908c89071d5dfb2590c64177e31e85e8de980072e41c6f065a41b77076d41c7a26d06bb0df99a19b88801b2e0669488888ce8803db97b25886412a62a772a66cb3d762a049881b2b06cd8a9c1cb8076e19dc1dbe2a166c074883071b2ea365ac1076c4de019eb1fc1f7076d47f87fca9cdf861db81bc50bdbcc006cfc1cb2065f99dc1da06a9fec621905fc40369d4810fed758044076c4a8c1b2085d964a041da8b5d964a041be0773071a5de1deddd809876419075dbb12c10679d0a0be81c664b9963c42b041c79722018e4019084c123d5255ba076949fc1c3f068b00069e1780182e07d0856fb27b0719c19ae013fd7e15b45d85dc1d29076a13dc1bb84ead987429041ca863ced9642905bc41d360190769401d95041132072d5f101a650699c1d254e600c6521041a6706ecc6845dc4bdfd52e18c7b71486416373e50728c06c1833 0x1069072368064e802e58c81066d8306ed41a2a720075881e2c0b53208042801a0ec40241e6d061a90b17bc1c65762001ae962a06da01d3f070b0f00eda91041f4036a58c1062840372a401da96209041e2500ed965040372a08106884ec1ba0edfb718ca41975c63b041a61a87c63b041e280874218041da4ca9732907aa5d0a41064881af8317620a041c387e900e856079841ba266b068c81e37075ec5005431204181cc7b288424177700a9213041df27ec0729c0005431604709f8dfd1ef01f01c6a07285029db019237a3000190c441081c67071fddc9daddc00071fd8ed5068107281f91b9aa58c42410003725841061df71ba8ac1ed963290418fa09fac1c797257bf001c3f0718002990d41ea643290773fa9a81fea210905d99ed5eb9ece50f28ac17b00167b9066bb2a58ca41320065bca09eddbf5f8deadeb1eb40071c01c6c070f1eaed769928100d96230765bb0ac17a97a76f90b9310806a4f086c17aefec210904037189c1367071a1cd40773537621a041de377b0000c8400105321080418c8420107321080420c842010a3210805ed5e8661d8ca410763108051ac1df800ca96704af0025d89c14fd00c9625055ec2d179c1c30074901d68)) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x1301d2e3466706b6eda64290443f26190a41341c20da9ec2b04398016a13f284f439407aa180c943109041ae20f7062075b4c5d08281ca874290400eb061bad7590e810748e58f086c1061a42f4dc7593b0ac1864a92b045802e190e01001ae03c1abd06b941b2d0719c1eb2076e41e7607590183e060a41d780668819fcec96329043fc1bf117b6a50a41167009742105e132517420a05e00cc8bfd0ae59710ec100d875204197fb10ca410f2b5d763a043d80079d8182f5bd06f8de0798c1a2c3751fb7190a41071cc219086011b661d9241cb87649041aafedc8649041d7d07a8c1daa0799c1c6a0bc100061d01bef06fe81a64071a41d7c079f01ea2076a41e660bb0d4d90868133636d6ac47007aadf85abc0441eaa2c1ab2071b001d90d010764318043c9aa4182b7be964a20b046317640a050c6882c10b87318061f290e81002ac182e963a21b041ce3017b01b21876a42b057aa58a902c1517620a06165086810b85108040eca962904cedfec1c3b064fcf901aa2066e41e3b73406f759421a04193f066f32a508241316420a041822071072e01ca807007207300193a069a41e27077d01c39070fd2a80190c84100a632104506dcc1b750608019f5 0x41982e90c6017a9061feeb725281bac974a057cc0431760b041bed008743204f95e94cb6eb725e812c1cbec94d62b050c6582c1742960b04197c318420a041bff0ba8318052840062ddabc18bc077b01d76075c81db8071881c63575ed9610906d7661281843961b04c8e12a58a810b842180402e1d101071e1eb455e3a8c974a04186c3b7b5d743a0558558b5d398ac1100074d13a81c60773774074a81bbbd94e62b050c3f98842417394ed019d04b98a9aa41c802a5d94106bc41ab3441a7c00643230419e62e3070f94d82f401d0c84138c071b84bb6e1cca41070e4196100dc625042dc18a700c9633045062919f018a90873108041cf2076e25cf086c106ec01c2d070cc1c2eed974290400b87eb066e01cee062c421d0c60107afb25d0ca41070a4186a070abb65cca4101e901eeb073d1e981e2f070a01ebb075f418a9ca87329041cea071061ec18ac0b3134063f800b40f31213a20629c1ee9073c818a0075ec1e2d061b01cf1001e7107a8c1a6b0c1a0df41885071801ee20f24b7b76dc2b04e94187a015072c81a01a401d90c810b764380402590841072c3b2590a41705d81c2f070e81aa4076f1dec1ee2073ac1ea613677d060e531c3d41878) (cond (Nat.blt j 31) 0x1ca6210907653b0ac194da62a046c13dc000c63250568dff819b9070addb019a9076d41ea11b653a8ac10ac07ec05fc2b4182401606cc8192b081e31001ee800b8536041925071e8197611788183b076ec18fb063a019e9060c1fe81f704fb56a06695fec1834768a94c62b041c6107d981fac4b77e0061efb69d0a41500067dddaf727b5ac1662060b3a98842414f6b5c974a0418ea4350c1f770769818f5874a62b040b87d64b045829d318ac1974a62b052cd981c8c006ad82ea58a0143a962a061ea58a810719c1cbb07af44e81f2074a962a0401d509c174b962a0560053214041f25481ce807ca9ff5485d82c1281d216320d2141ef64eb064c818680658ad729d281001e28b8c975a0495ad001eaf381f3b0ba5218041df6a5c972a054e1c8681721960b040089154c56d41ca3001e2007dd821508601954c62b04007a98507cc81ee9077b93ec1925538421a0661318ac1064cdd01fe01f3f0607fa00ba85605e071ec1ee5756b4192133e064c610e58ac1680181835063d81f62dcaed6b040329d101b5ca73a05f981cf91c3290c601063b8a012101f3700ba871041d3f079e802e9d18107c9440779c8077940072b01eee065e9f87b58842411418bd (cond (Nat.blt j 32) 0x1001e790a0b41ee3061fc007edc1fa4077a403190941078bc1fb7141dac7e5069a9086582c107c06fd87067e0032a50c1079a8197e953a62b04196e7ae002079cc282707af4187900196c079d0197b5c6bc01d50d01069c41e64073ec1981ea2078ac2ea50a010c1ffd063a2a4f18ac1060dc1e2e06ee41e2d07ef81fb606eed58c0dcae64b041ff693ca42a05086982c100019084017690064107041b3f76764b962a057f196e58a8107dc81db700ba646041ca407bb41db80ba4218041ca407db830a307cac1969066e801508481076dc1dfe079941c6b076e9f079d01e38062065b0193d001d777b00676a8edc94290419d4f02c851019662295318ac107c9ddeae372968176d0019b4076c81c66079bc18800c1937201966079b81d4c8201068f00079e41e3b072076f41edd9c1fb7954a62b0695358ac1e643109042c81fa10feda58041df5066f0007bf41930064ec193f066b05cdd066e0192600974270650e98ac146f071060add0b8721805d86a1f58ac1a87c62b06d772928107ddd3c690f18ac162eb5da43a042e369398ac1001de7200060ec031884c1ec62109041cf906db81dfb064fc1ea607dc018e70678c19604f6064dc1fb6064e07801dba 0x1ea5f64b05ca8183cb87ea5b041cea073aca2c2c0007385c073f81d206c3681d210a198286f0a1ac06e407e9c3841d20074e98a81ce7075981f3d07ad8a06cc81fff06ed01bb706a079e0282000c6525041cf20a08056a10669c01d4c9410a0b420a1ac1936070a018a6001c428660730788217290a810f107af800738c1fb80a0dc1f680a0d418e15b107cf82868070d81f3d06f0a192152582c1060cc1c085d502810738a1f290a810a6001f707377ad382864060bc1c352ddf02241f230c1cf4781cb107394007d89d981a33072fc1f38060bc000a632506df298e8107cd4182c072f1d8e1f298a8107bf82801cef217650a041cab965a40b041cbe001d948601079e198ddb01cec06999fe8f001a3d077dc282a0065327057f81ce6071845072e81eae4e17298a81001fb7ca96109041ca907399485902c10b9521806a5718ac1079b018ac07ccc1e707350dd4e586c106ff82822075b00076901ff35f657c000194c48107bc419f6073841e672c1fe0068c1de0031909c124197b066a81986f81aa1068d81d2b07ac8282b068fba90842415450a0b52078fc1a6207f9d5d01c2e1e7217640a041fee0b9721806a5f10ac101fd01caa93ca62a05886902c1)))))) (cond (Nat.blt j 49) (cond (Nat.blt j 41) (cond (Nat.blt j 37) (cond (Nat.blt j 35) (cond (Nat.blt j 34) 0x10f2068fc1ae20a2d42871ca9542904038c573101b267b507cc41c360c28b30749828330758c1d6407f07bc028a07e4653c42b05ac89001a61101bc2ac1d81d3207dc01cfe07584007cd01e6d0a2801c680a1a81abd1428b000eca90041a3f063cc032988810a8074bd8b290681072d418a50a1ec1ab823d07bbc0108f01eee07af9ab2a4f10ac1ec421090400a1dc19e45f40a1ac00a0e82827079b0287407ccc1eed0a1d41eee0a1dc1ef00748c1f2c064d800f70b10042103041dc4b41c2906889100edc95041e2d06a981827061981e290a3071e42837074dc3f81971071e02a7a990424107abc1d37062fc2e9d0a0100e6545041ae8b7c943a04032a504107f07dd40329d1410a1fc186b6f507ac0707ee5911ce419ba542861127a97e64b041ef31617250a8107b98007fb01cf70a1ad70a0e02f4a87c942a0773aa6281073d8000cb8530418250629f723996c10770c0281c41eaf242876075d81965073c01d6f062941f6609efc18610719c286d0a1b1de1b541f35070074981cf70738c00a09c1bbc06ef41ea0f642109042827074981f6f07b07aec1d2707fc4286b073eaa57992c10bf0a1bc1c3d07da418b70628c1f2552982c10feb838041f66 0x44f84a5d6190e8106ee3261d4e41ec943290403250cc12f606a9250e8cac1078dfb710ca4126d0a4801e61075811e403b291c10699c1aa23b7d86ea4b0619728ec1067c250e882c10d86518061d6486c1516430a042dd442010018fd0076536041c361028f6075a4bb2a5b10ac15b7076981bbc3fd26b07af063b846e2a0edc4209040072901b27063f41df3060ec1dec07f8c3420075801ee0060fc2e659690ac1001da20768c507ca42dd4c6013b307fc0182195ca63a0654f28ac12bc069c41bb5069cc0263337964a42b0418ed7fd060e01a6f0a2ec02dd4d0100a62030419bd075a54c5882c1075942dcc4201873921b0400a1941c2d070c41d78075e490a0e828b50754318043a01eac07f95fd9100c954307b7150a416f507ecc1aed066d4e9834028e3067e418ed653a21b041fe1001efa0a1f654f086c1a96dc2b041a68001d3907d889a80006321004018c848107e88018840c173273306ff81c2050193d12412506a881b27077f41e280698c03b2594107ea470e4060b03941c23060adb8439c2838079f41d6b07ed16cc1e7f075b028360fed648045f0307a881d3300b8756041f3b065944a499c9f09fc48000a2941e7d07ed83c655328ac1) (cond (Nat.blt j 36) 0x1ed7fa6b040062981c2107fb04062fc20a5b81d7e0a3941dbb301dfe077fc2f44e8293b07eac0377077806e41dfd077f80299494113807ea429396af0bb63d659c01c3d001a3b06ba1020296bb7dca6a041dbd07606bdc1dfb0096526056fc4210904025484c1ca65329041c3700fc645041fa266966e6a8001d740a2ec1db1065c5087282c1061cc1df4061d82c818770a4c00064d028710a2d403fb6d01063c41e26073f429418b20ba6218041867063981abd641f663a696a542a0428f100c642404025d91c1072d81fa907ee01a27074c018a70708c2dd88601071f08061d01bef07ee860a4f01e3c7bf065981db696ca52a04282b101da8ca42109041dbb069521a40b043fc00779c1de907ff01f75061a4283706d8c18f712c001daa0a2dc18c1de70a29c48c40ae07cd81f74987dc4b0418670a099cd8010293532b061edc4219042ac1b63b76dc4b041e7607a8428230a48dccc292107dd4b8c00738c1b66064f01e32061e81d23063b428220a4a02922332069fe14e50ac12e107cd403b65141ed4210904607dc765b90ac106ce7f9084241121dcafe4b065b290a8100183736e06ad0037108410018c1ca1072897ac20a1f01b2b07eb0898044194c8201 0x428e20a1d432418c1f23001d6c077ac293207aec1e28079068079ac1e6c12a1a70a6cc283017385dc62a0550a1cf25be92c10a68003e406cd418e34428200a81829b8077a0292f078942b81da487282c106f481c403ea51414c18a73a5b710a810a1b8283a85dc42a0429240a0a428ec066c003bd0789870bf06d801e6406b07a0a006c63a06d06e07292a5bf12c13af6b60628f69bb0ac148286a1a17690a810a0d428250a48028b90a3a0006207db11069fc35d886010731c1ff60641029ae00ca947042e41d01e81981c7e07b0696b10a5ed5381ffe75da42a040076ec2922076cc2841a429791803e991411dc75dc42a041ffa001fee06ec07076e028ff63ca42a04197e908424100c432507b73e92c1b5dc43a0400a688798de02b81a41fe406f6e5b690a81071cbb6bf12c16a40018f07f710cbc1fe106e9de8c7bd9b0c181fed0a3d81ee687dca6a041c6f1ea6a213e66fb5da63a04020297c3a60f40719d01e80a3f41f6c07db46fc6210905887102c1ed7fc6b041ee007fa81c6a75da62a059f19a40a75c62b04607bd41fe7001cab0769428ec077881d7d621ca0b041e240d7643804296113f07b9c1ff875ca62a05d7718a81fa62109041fe1)) (cond (Nat.blt j 39) (cond (Nat.blt j 38) 0x1012ec1cf40678419210a6ac196b06dd829790ab0a18c90a6ba572992812ac07bb553298a810dc543804022e3a60a0f028240a08cfa81ca907ecc1dfe07ee2d9328ac1067d802e591810a5cc1b31643ca0b07e990ca410a0dc19b9005b110779429a3074e0287e416320a0429bc07fec5f429a307a8828b70a1ec1d3d0a0dc1ea3061a023a00a0d81b8283506c0a69c6001b6b0a1c440a7bc1d25062f429660a4a4032e80c10a7941fac0a4f81faa0a5881aba074801a2907d8a5f29928106ca029b00029ed06adc29ee0a0941a27076a429ae06c9c296d141a6f0a68c1eb0421c60b047a5486582c11ee2421e50a488293a0a4f8286f073e41881f690a0ec00a48c283e0719960a3bc28a20060a4f029380a48029e00a48aa17992c10719029a50a28028ed00eda860450a3a3fb6a5a410da9428047880073c8296907d8028341e107d8879f2a7d92c1002972074e81d3b6a4064a81cf46a1072ec283c07c901db4064ac1ca70748530a4ac1fbb00db756049064c418380a4a41fb8087320804283d0788c2bc28f70a18428281429bf3e9078c81caa22b079bc1e700741ab0c2b01e01cb039b8c18b06b00a1e028e885da62a042833004b029b50a0caa1710ac1 0x173fb8eda5a07aff696810feb87804006cc01bbd065ac1de2a96ca2b059805ac1bec5272c29be0a08dcd06072c829af07ae82977065f45ec282606cc46b14881bed0a38457e7643c20b0403f259416e217f761b8da95a04a0a5d9d8dfbc28f50a88c00a3982a330a5d429f9072e028f40a58400a6b820a1fc29e006fc828a006cb01be64390a6ec28ab075a41fb9001b697e10c1be006ed01be1066e01be243817b0a0a5cf4282a1c385d76992810a2a40631c20b041b7d6bb17801be1bdc1d260096437041ff63aa73807987fb698a410828b70a2841e3c0a4e400739429a24f50a5a8ef4293b3bc06dfc48800759c1e610a6a01a64068f2197292c1079f4032e88c107b801ee107b89a006532306d4f28ac1066f0193a073d1400dc654056210e01afc068e41d850a6ac1da5068b41fee3a2078d01bb80dc871804eda1e508681942ca0b04006ce4286d06f801bf106be85d01bb406ed8287106cc029620a8bc29600a5e21dae8ac10a5ed09dd5328ac107de80065d88c019780b2964ca1b04884286995dc64a041bec06bdcc54dc62a04293c0d85438042c83b550e012b20a49003b655010a4dc2971ed9fa6b04296e0b000d962404297100ed75405d5364ac1) (cond (Nat.blt j 40) 0x107ce82a24181d27568076842a3e066b82a38067e0286b0a1b4bf01c7f06bd0032551410a2d01c6f06ff829e00aab429be0a7d829fa062f42a687a8a97c62b05727b0a6721c60b055371ca810102ba0853208050c428e7072a428e60c19ac0636a21ad56909d91d8c1c230a18c1d3407ab829250a3bc1eaa0a69c00a8c829ff0a1910b5dd4182847642e4780759dea41a9e901c271e2070a01c29001aa7067c01a27006320004018c8081067c0ba402d90941ca96309040318c1412ea23a0a7073b428720a3b428bc00c6201043fc3f4283f0a3f41fe56fe062b1e881e3107f9ddf43ae1d60177ba94dc2b05dc828e2071bddd01bba943dc2b043fadd6010a1d2dfb65281068982870001984b91a41d3a0098633050841ba607cb13069e819e30062101049f019e42bd27d7be00a64250429ef1428fb0a2d41c3906fa029aa0a9a029a80a78029e40629c2a32772773774081c41bc80f677903b7f19681edfca5a043cca8402697f400c620305bc050a6fc406e99d4f70ac10a8b1db5dbddb8193b7730a2dd18829bc070cc3c953698a8106e06a001fbb061f4187f07ed0bec28f90029b707b88297f0a0b86d01bbf54b962a0695370ac10a5fc3ad50e010a5b4976d 0x1a5b974a042a1c86010a1f81b0e8c1b7b7f256810ef00bf4eca9371ca81438721a041a0000985470418bb07184e8c28780a1dc297d0aacc296d6bf0a098ef9294efee371d2813bf7f30a0881f7d06cd800a6fc29e00aaac1df3077d0032e99015ef0a7801fa10778c1ff70603a007c8c3b6d52016bb0778c1e680a02fd0650a6a0de01d380a2f429380a5a4296a0a2fc29780a0c450ab941dfb0a8f01af017206fd8306ab05d83d04b8ca64a04ee8020ee613298a81285cd7066c819b3013accb5ed8a079e4282f06a14af81869077766091d5f91ef01ac18f40a4b1ef81cb9070901b41b028e006e069cc28bd01f91fa6df699281b8da64a0428ba3b4069c045937e3066bc0061e428b8b8dc64a0428b83b2069b828bb06ffc29277be7bf7e00c588281f942aa384da62a0500213718a811ce0a6fc05790a9bfb73f9ac132c3b4072bc1b24b7dc94a06e37252810a2c4eac1a67a84e62b06a1318ac1103bc3b8884dc72a04f2a8382a740a3f65d718ac106fd01feb0a2c007b423fb69da417b100ca97504a0a6d02e5c82010ed8438069cb182c184da72a0400a3d2e36a5e8106fac28a70028b0166567073e01fec07fb42dc1dc2aa74b107be81f3877107ce429a2))) (cond (Nat.blt j 45) (cond (Nat.blt j 43) (cond (Nat.blt j 42) 0x10a9bc2a240acbc2a6d0a9c42a700abf418e6001aa907a80d8c1aa8064f858c2ab507fa028fc07fa4025509c106f0a7fceddb0a1e1a0a28d61bb0eb0f9987fc6b05ee41f7c0603c1b04073b41cac954dc2b042ab00a7882a6d0aca02b2906cbc2b2e06599bf2ebb656810028f83e40a3801fac0a2bc2af70a2fc2e9fac29bf0a7941ee90a6d6a2e592810abe82a108601c984209044071c4292d06b8029d0820173476a0eba75804193f0658000097545043062b8193dbad974a04633900193c0629c3fae96010629c18a90018acedf985a041938126a4d962a0553658a813330a2caeb6592810a2c029b6001fbf07df01c790a3a002fd3b20650a8e8fd8021509c10828aa581c7707de828e6001eb13b507d98b07ed0a3293718a8132d3029b13828ac0fc3b10fe4000aaac28680a8d02a690a6b42a6c0cebc2a700a9c42a72072d428e60a9d42a760a9e4287606eb005bc077d42ab207efc4c840aaa828670a9a029ac0a8320804eb42a70072cceb82a740a9deeb72568100ea82a320a5b42071c0f0a2fc1f730019720a2882aba07aaa61f18ac107ad01f3e4b20eda438041b6307ea8182038faceb02a610e01843c62b047badc84a0402ea11810a69429bd 0x10a8a02ab317906bc41af20a5c81af40a9f41af70a8d82af20ad9d807ee070a996ea3716c10adb42ab107e9c282307ec4ccc1fbd0aa06d9041fe1ffed8fc6b0428be07ee81e2c87d962a04087dc62a041fc1fb70acec00aad02aedcba95490428ec342aaa0ada833273e20a0881e6107e841ffd0a0fc1fba2418e22c197da8dc62a0401f61261f71347f50a2dc1fb81828210adac1b6c2bf653dc2b05ce0036590c1227738ed6fc4b044b6e3b59681001ff61c1e20218540a04c943b658e010ba821804ea4196ba8d952a04fa829e6002ab607ea81f7507fc4025949c10aa901fad32073a952a041ebf106a7d962a047a81df80a2a800aad81ee00a9fc1eb50a8b82aa13370aaf02ae40a2f02ae30ba721805d6a58a810a794cb01ff007dbc1fa807aec1ebca7dc62a0428a61e6001e230abc01ea56fe0aca8bac29e9202ab20a2f040a7b4293706ae429f900a87560429fa0aad82bc1fa50ab9c28f00da7538041c28071dc1b770abfc4002b210a7b02af90a78c28a70a2a419701029bf0828e60a2f41ef90709c29ab0018f60ac9029ee0a7bc29f0072d81c750a7cc2afd0ac842affc97f64b041c2506dd000a1d429be0a6a01c24001daa0aa9c1fb207fe029b5) (cond (Nat.blt j 44) 0x429300ad9c2aa707dcc2afa00da854042b340acf01e4293407cd41fe707c0a4841e81fec37d002877078b01abb0a8dc2b64074d4a0abe82b337640a8ec1a02b320a4cc707fa0286406784282137f18292007a981feb521c40b048fcdeceb81e00261c9c1a7dc52a06086502c107cc01b82b370651f70a8d0287e001ffd0a4bc2a334370a0c81bcdbcfd400a18c28640aeb82b230aba82aebfca85490422382391760a3e41ffa07fec2a3100e90d987d42a3237d0a8c01ff207fe400a9f02b260ac842afd0acfc28fe00dba810470c2a7c08283f0ab94d902ae8078f4007ef428393690e00b9682b7806de82ae7481fe70028250addc2ae607f981ff206de4307ef190add0fb83b61ca0136f07fb01fbe0a3cc00a0ec2ae13600a7521804187a37607fb41feb0adc4022f23000fc865045b028efedafc8b05cf01fed07fc02b330eb853804207f981ffe0adc02b6d0aafc1fe907efc1b7207fac00a9c880a0d428360aaec2abe064d01e330a994bd029fa23e0a2d44066a765bf12c1066e019260feba78040a5d962a06eb6596810ba52080400a0a418f2078ccce42c091029eb07f841e3906da8197d0a73208041f37a7b653a042ab5002b62141e350d86538040 0x10a09000a20aef50dc2a643eb07ffa1db692c10a097fb6902410afd02866064fc3071f80063dc1eb5063d81ee40a9841c7d0a4e81ee027a721940b041fd0cc007c998ea58a810aae91c41f260b30ae841f6907da81e7a062c019e6068801e1807ad062762771b40a4dc2838082aa40ada82aa50aaf02aa60aaf82bbe07fd01ffd0aedc2a3e00296a102abb0aee4d061b01ff3121062a42afac9872090429680ba7208043882ac1a21067c407770a9c02b6507e90283d0a9e82aa80aaa42bba0ab010ec507df81ffa0a0b0287b3b73a00a9c02b030aed5dd82a6f0ad911b8a0a597fb6a52410adac283b0aee0efc5a90ac2a3d0a4e02936002a7d0ad8c2a7e0aad42a7f0aadc1d240aedc2bacfc976490400a0bcb0a1dcdf060a9ac2ab5061902b3d062842b38a7dc63a042b330a0ac2b7506ec829340aef81c909c40a9e82a7b0a9f01d210aed02ba90a1cc1feac97210904ec429700aeb214e5cac10a8e42a7d22b001f7d0aeb41f7c07f9c1f773b800293b0aab828ab07de82b3c0ac8419ed0a9c0293c0acf42b64064c82a7e07cf5da0c82810a9fa9f7196810adac2e9d4a010adad19e97718a8146b001da40765328041de072507bd402994c010aaa429ab)) (cond (Nat.blt j 47) (cond (Nat.blt j 46) 0x10a87528042a1d0a010ab852e81ff00a852180429bc27e0f80029a90abf02b710aea8f0abe92cc29ae0a5b42a2f083e02bf30a5a93ec297c0aec42aa3075ac2aed002877063a69f710a81152f86ac3f25ca0107fb0724a218740a04031d49410e4066d864b80aae490ab9c2bb70aba02bb6010803a8021c848197dc42a053cc3841fe7974c60b06a3710a810b975280419bb521740b042ab24b10ab8297710a810ab802baf0aeb800abec2be607cbc29334262341a20a9d4296e081fe12360af901f3807efc2c2200b0a4ed2c42a7146207c981fac87dc42a041f360a9b82c200ac988fc00a588f0abdc2af80af8c1f2b07cb04e9ca02af90a2e829301790a0f01fa243717f0ab881e720a7dc2a720a9d029bc0aa8c29f90a5ac1fb70a5b430aec42bb20afaceb020a9bc1f2307ea81f350affc2b2123e3fd423001cea073a429b90aff82b75001f76063801b6607cc0b063b852a32aa2a41e10add029640aff589c1ee8469090f8fc828210a0a82be40a9ac087da62a042a690ac841aeca87c42b049a4acc0469067ac1ee20abb81be5109849d0243a43c0a63b50a99c28290abfc2bf907b9003ed0a08028214428280dc9728042bf7181ee207b902afd0a4f82a65 0x6087102c10a4d04f259710ac1a8dc52a0519c3a800a7ec28e986a942a042bb90086212044dea3590a81a8d942a041dccd41923130ed9fc4b041e2413013312d07cc0292c008f828a931da17c96fc4b07f250ca410a4a02929521620b041f3d07ca81fb70abd7f258ca41fc65329041f3c0b1b42aea08192732e3652ba0abdc026b5eafc9420905cd97f800a1982bf10098643041833060c828ec0abf82ea192013ac4730a8dc40abbc28b8fc9620907f2550a412c1d600b1d5cc42ba8077f02c340abc0024183722d1818630abf6a3659281077d3fb658a41077d04e4183fb8ed95a04021508c10ae8c0438621a04573800c9213041def008a7f2484241067b210e486c10abcc1839001c6a06ecc026188c106fa47940218c9410edb628041ab712a3ba0042105041801e7a62a07af81f38070942bf51a8fed654904036594c10afb4bb429e10a4809c828ec0a3b828300afb8bc41d2843a0a3bfe990424106aacfa01d25071d81fa82028f907ab82bab0a3f028b60aae42b730aaac37260a010ac9c1fbd821960b042b6f0a1d8372e9e010adc419e70b0883c530829750c2ab7002bfb267002b200aff0287e0adc3257d92c10b0f000aea029f1141fb20aae02b22) (cond (Nat.blt j 48) 0x429750a5982ce40adfc50a0d96cc807ee018f1062b5d6ea1281061d003f653327b4fe07eb8fdcfe2a1770ec1079f01fb20b38418a30ba85180418ee00ba86404186a00c8655041fb207384d0638470862cc3db0aae50140079fc197b865c21b06147082c10658801aa0f70ac101960c8681518320a04193d0196ea0e8175ba83a04d0ab98e3ba3c906388c06380065ba94a0570edb658042ae3342aab0b64218069db712c13b50eb7658042dd942010b7651807aff69e81965c20b05961086810feb658041965b6ed84a0418b3843dc2b0418b40019686365f0943c21b04186c079949a299370ac1b64dc2b04186e0eb64380400acdc036a1c810a3fc18bb064c9ed0182b061d02cb50a9f91f4292f0b1f818240ed76580444ee07da41e3876da94a05d6ea52815e70aab9cf800065321041cb806899ae82b23076531805fedffddb802a5094163a0a9841e3d315420a0618e486c16b701bcc2b280a2801f7307d801fed0acae18e50ac137c0a8f42b2e76921bc1dd0d941933078d658f70ac1082b2a0a3cc19267a8067fdfd4000da86304036a19c1779a8d965a05ef8a067edc90582ebb65a812cc002afd0abf8186f0a3b49942b2407ccc6dc421090429eb3f3 0x106af82b315fdb95dc4b042e418b20a78429a90b4c02d330ed87180429ab0b284cfc307bc419ed1234a9067b928a9ee54e810b94400629418a7060c418a60b1f82b28062a429ac062c428210a1fc30029f40a7d818b70b2d42d3a0b1f42bf40a6aca141eb26bb082d2c0a6f41af80acb00062ac2bfd1a15370ac10aca829be0a6ec29a30a2f42b260b4b429a66a70b50b1f060a6a9ce1886813001c2d280b4ac18a80afd42c7a0b1dc2c2e2018ff6b7538621a042aef864dc2b06e1b70ac1a5b864a04007b9419e10f72f2132614ca4107ba42d250a75318042c730b1c0007a980194c4414704d9e41a280a7e41fe60b3fc2c710a5ec29714720a731080400b2c002ea1c8106f982ea1d2010b0982ea1c601063f02c6b0ba7658040261d1410a0a21e550e81879321a040324c841fedc329042f02cbe0a29828a706c8c1b3d0b40a13241f900c942305fd01d52074c90dc286c3c29bd061f81921ca86329041fe30086430042190c60167a063fc2aec241eb2066b819bd00c92030447eb538641a0594f086c107ed00831920b050c7082c15f3a8dc43a040964dc2b0418f407a0ae880214c8c15b539f897bd7b8007dfc18bb069c8032195c10ab916c01b41873)))) (cond (Nat.blt j 57) (cond (Nat.blt j 53) (cond (Nat.blt j 51) (cond (Nat.blt j 50) 0x1854921b0428a60b5802c750adbc2c760a54318042950420107ac41fa52bf25842415ad7be0b687f25d8a41002d6e0adf9cc829350a78029e9069802da60b0a81a760b1c003b6e1010b6883d42b291640a762180402e1d4810a1fc1d230aecc29d8c6011664a6763a5b763a04294c420100187d1460abf070aa068e258b102c10add9ce029b80a85108042b3e738002a70288061e80372510100dc64404031908c10a4062dc2b710739ce9978029b322600a8712055d2ebb262810eba718044ac2ce200371086011000a4f029b81660b5cc2a384614b04630b3882cbf0b1d8881e0a8901ce10a4881877137516420a0400a7bde5bf0a53208056a428394a30a8872e50ca410b5b02d6f0a3f828ff063982c39062b82cbe4a10b2f696d90e81a65b94b0418e3064936ff262810eda658041a3ba5b863a05318a0a8bc18f20639c18f100d864504298c8201516320a043812a6b843a04b340068983843882ca60ea643807abf6da81062a83fa9d60100299086010ace02c03a9d96012c03aa1d010a0a018ac243fa99601758421a069bb61281b84dc2b042ce96e10e81001ef7067cc4a42ce50f082c14746e60a75108042991d029d94601001d701818be0649c1fbf 0x41aaa0a6ac3aa1d6010a0c02cbb07807106addee5d80183406b0a9d01ae678032e600106ef01aad0ace5d88032e1dc10076210041c018291c20a68c4a860a7881d01863064d02cbd1700a6002cb90add02b76102d612fd0a7881c3c0a86218046f7261882410698d7064002b7f0620b2e404e80a5f82be712572e0a6f42b2f060f8192f06a8c2d3d16b76179a0a9a419e9001fac06aa261f086c1b75c21b04edc2a1c42010afe9e925c7082c106d85b971a06617086c10ada43f66160106e882b6a00fed97046c7fb650a4100db94304a078d1ed401d085810afd01e600a6d801d04081b7d964a05907082c10a5bcafe96429042a19060176cba8e96b04182c1372e70b29a9ee50e81242a3676c066d8701bc41a6f066d42bef182be67af07ddc00ade82db90649c2db60b28c2d280780b0f4807de01a741aa3a50c2d6e0adf419f74002950d013b107b802dac642ca707df000a59c1aa1964c20b05d941bb111d9c3a82a1cc60187dc43a0407f251ca82c7e001a713dfa018f90b2804bc50a5882bab6fa065a7b643a0616d90e810abc510a8ac2b3206999c8e1cf70ac10accdd8800adc819eb1429d086010aee41a610abb800a5d45d05fc18b016d0adb42dac) (cond (Nat.blt j 52) 0x1064d828e70aeec2bbc235075f418a20b4f41938064dc2bb910000dba83042cf30b08400670b1e418b996c542a041dac0b8914d41ca20a7ac032d91c10b3b32d0842410a98c1dba0edb4280429350b600762120429ae3a01e3542b2c0e60a4841da60aad82cec53e2829280ab9990b4ec193652752a202da70a8a0bdc036ea141071d02a26071b002a14c8100652130419ec06efc2df70eb86580432201f02eba5d942a05bd8006a841c7c2e52e606fa800a5d02d7da63b42b041bba065ecbb4bb03002e2f0b8b02d7e0b2c86f820abd02d7b0b4a4af00066e01bb81c197b0a3fc28f9065f41c63193f4306790ba0ba41d019f950196f0ec0fea878040065f02aa5a8ed96a061f650a811e60098018a30aa882a78066fc2aa40019260ae946f418a2063b58902a77952c40b04a982aa287dc52a061ce54ac10a9f800b4a01ab70a6e0f060e82cf2081fe306b84187e142be50b8914a82cee0b50b3bc00829ec0c2aa106bcc00af8c2e225280b3b02cc2ced14187c4f1002a3b987c42b042e244ef0b10c2cea0aec0bd8cae9f650a81071a46ec0a5b943a042ce80b400db941076e7f12c11a71b7b8ed96a069fb65a813b80b80adf7abf6e281001f02bea0b3ec2d6b 0x10a2a3613b0ac17b12c2a10c601344002d210a9e828740a2942cbb54a862a042cb106bc00fec64290428380a1b828650a09c18b906ce02da0b5d874a0428710a284027a68f0b0e7261d8e410aae82be40a5c01fa20a7d81ef12a5c986329042b6b07bf42a73c984329042d2f0ba802aa70b998b0b6881b310ba883ee9d6010618c2be6073ded7618e81b5d843a041cf600ed84506d7660e815a100d432506ea350ec10b7fa60f10ac15796230a2ec19660a9982a190a0100293d0ac882b6b0b4a02e790a4a82bed0a9902d7a072a41bfe5f9076ed8841caa002e730b0c41e2f0a2a81e2b0a3d82c2d6a70a5b82e3b0b9f81f750a9f02ea60b2d02d382786273828ef3d00a1f98a428f10b3c42d7e0ad8c2e340b8ae8f250a8106fe82e2c00dca3204fa7c942a043fb68e01365da7e64b0430a6ce9f26168163e63d00369d4a0100da754049f4369486010070b9a02c2607890287f0788028eb074dc2c2267c0a58c2e300b6d01f6a0a9c42e7b0b2a42d6b26db87c64b0661f992c10a3882af7874960b042e6b0b8ef72ba62c10a1bc9dc2ce2075e02e25073ec1bec727a5c942a0400afe82a7c07d9099c2a360b99029d90a010afc42e740a2999b1690ea41880)) (cond (Nat.blt j 55) (cond (Nat.blt j 54) 0x10b9b42ee30b48c2bbf0aad82b6500cba810418cb282ee37e406dec1902afd0aff029b30a8e42cbb0aff81830102c3c0aacc2c730b7a41e74582cae16000a7644042da73ea0b79661884241135101b767620b088282a06084286a3ee0a3801cad742e74002976062bc18663a61f18ec1382ab30b6904acf9c2c2008293707de018b40b3ac287c00ffdead08508803215141b5dc84a041cb20a2ec2e6f54a872a040079d828f1079c81da906bdc2e2612e0b6f41ea20afec28333e776a075c428b90b9b428a9001a6d182eb966b079d428f0079c41da8074d01e603e00bb90f842d7e3ef0b6f41b6c750074cc2e6c0a2a028b87e27697a90a0c82bfa07a84283d0ba5318042e79061f9eb5c843a0761398ac1edc842905fa01d3c074f4006db02aee0afac29a40b2b01821181cb0062d8296a060eaea3196c10aeaaea3192c10aa982d7706d94ee82d38072916242bfb0b9941d2d0ed082daf7330a285dfc28b17bb001e380f8fd962090400b0a02a7f0b6d42a7e0798002a191010a8f82d733b61002a5d48175a864a041d3d0b2a41c75002e623c02e9d501074901fa30b8f456bd081e310ba0bb0f107bec2cbc0add83acd062e84062f42868002da67290a1e018bc 0x69f710e8101d6990e811c9fc9f828e2002eb90b2b42a660aad0aa82ab3060f69cf086c12028e0249f41f2100025d9401202ab10aac002a5cc810c28bd279060e9d6a50e810acc018380a984a94027916d87b643a042dee072941b672a106ddca8c1ba1060d81a6873a621a0419adba6dc2b0400babc2e7106d9054ae0a2dc5a49d400bbf42f234b6064b41a2e0a1e8193f85a643a049c49c828b5001eaf06dc82eed07bd42e284b4975c21b041a2b0a2cc9c000b8882eed0af902c3a4a3001efa0b58c2e370b9ec1eb80b4c420b8842eec0af8c2c394a20020a69c18e0061dc29a80afa0182b0bae02bb80aee42e7b060942ceb0aee82dee66e0b3b5e9c00b1d02abe0bb8020b3b428ef7b90b2d41c670b5ac292906091c8c2ded771075f81e780a4c828b5001ae20aed82f200b9e42efb0608def82dec0ba8828be007c01db50b7d87c81aed065fc2da80b8f029fb1f506ba448c2be20adf02be50b732080428ac0b3abf1950a413f006afc1cb50b8f01efe00db85504306dec1aeb07f9138418fe2b8063ec1d34102e30b7d543a0400b7e02ee3479001b780a2dc1fe10b9ec18fbbafed5a07553b0ac1002ca70b79c1aff0bafea5ee5ac10a60a50b4d42e29) (cond (Nat.blt j 56) 0x1242cf33419a2102bed0da9848041b650f107abd7d139d3982e10c6010b5fc2d79063842da2001ca60b8c1b902f68002f20063e9c0abe81c63062801842d7b1e96dd6e50e8106f9c292206e901aa40afa1d002928070914d49060c870a985180402e14481985c94b041d6d0b8b6547082c1070f421d44201061e5a17a0b5d00a85c21b045f02e260acbc2be0000150c98106ccc91020b8942e24074a42bbe0acb402f2a14ca410b5a41ef30a19800bbc818ec0abb01c3506fb41bee0708c2bbb0b8841c2d5c006a061c4b06cbc2f6d06fb01bed0bb981c220aee951d8868100754230725d50a41ca75429043b6a12010b7ec2ce00709c02a61001ca8542904196b00c9845042d3f0854108042d3f06fdc1c2406e941bee345d42b3d002d2f0a4c5fec1ca90b5d880b5896a42d321b000ba7520418b30ab842d2a06eb81baf063803a190e01069a81bf60aeb825032ab0a3bc006eace06ed4075b643a04a2aa06ecc1a680fe875804000db7650419ea0aea02dee0bc982d3e0aae82d23061a818b9062901bee581bf0502cae0b2b0b00a9652046fc8064fc606fe432a606fe85e8f07af82e7e061f29cf70ac10c00a3981be22a2172065bc1ebc062e08ec2e9cc601 0x1b86d92b07b6484241001ab70b90abd850b6a0187409542180430a5c02b780bb0bde82e680be982b3a0096423041f31063c82ea6069a419260b0f429e2062f400a8f81977064b82a3f063882f6f0b1bc2fb90b68818bc0b6902ea5725060f8006de82e42c6e0b1bc2fb80b4ac2c700bcc418bb065d8192d0095423042ea3723063802f6d94b962a04183b009079ac1a610bdf82d3306ac02d280a8e81973064a82a3b0a7deea7196c1062f42f6aba9c64b042c690bcb018b60a95438042d7b0a94218042e7d6fd060d80edc9869042ce10b2d06a81c360ff0aee02cb50ad9c2cb60b2dc2ce20a9b86ac2af40b5d82cb900ca877041ba8063a82f2c0b01402ea5d8100dba75042d2b0bdd4207e8c2dec0bc901f610b6e82ac0069c02cf536f069c41eb7002a01a6f0b3d0db81eb60b9d818e3073a41a70674069dc2b67783b6d46010afac036e554100b95120440b091aa402a1d5410b5c82e29601b6800b8532042efa0aa0bb8800bbf430b3f02d7900b753205a0b5c82b220b5ac1c6a06406fc02bf00019a7241ae60d206d9186820afbc2e3507185d071882d7c070d42d7d002b3d070841d39071a02b280b8d42f25480060e050abfc1c7a0b5bc2e360b5fc2cf1))) (cond (Nat.blt j 61) (cond (Nat.blt j 59) (cond (Nat.blt j 58) 0x10b0f03fc1d820bffc2ba10738429ac0bdf829ad0a3c41ae2002f750a0a4282b66807ffc29ac0bdf41ae10a3c000acc82bec0acccba02f34001fee0b8dc2f2b0bdbc1fac0b8942ce10aee018cbadc0bbb8ba81a770ba80bb57cc20bbd03d000acc090679c2a7b066d0196b0a9f018ff0beb01c750a9b82f7a0b1d82d2e0bfa9cdc2de2ed9542904307dac1f2107e802a2400d96250418fc0bbe428eb6029a206af1ccdce9cc82eef002ebfdc62109041fe30a6c018ab0f50bdd02ef7b7c543a043dc3e9cd355398ac1bafdc5a0418f10799800a9802d360a68c2ee30bca830bae81e6b077ec1f654f307efc2f724bd0b7a018a60f100c9657042e7d0f310297a0f5001f620dc6218041d2a0c2fbf72c0b6dc2ef00bef41badec95429042e7a07c802d25068e419e90bdb819ec0a5dc00b1a41bac0ad9c2b680648c2db1068e029b70659c19210b4905071c81aa7069b026ea0aa8463332f70a5dc1fb8334002e6b0bdb82b6906ed01aa400dc425041d6000d942504297433b28cf5c9419f4724064b02c70001aa6334ca86429041aa1b5d864a04192c6e400ed865042e65103b75d64b041ef7064a01d3a0678ccd8ce019ef6ff0649c2c6b01bedbd9bf8cdc02a36fe 0x40258f41fb70b8d80361d5010c1fbb0a4b82b7a962c20b04fb42e31073802ca3073a41cf6073d40068e81ce90738c29e7feda9290429e2072fa1da486c1073c829e00befc1c740bf901ce653a961a0428f6961c20b0400bb982ffb0b6842ebd0b68c29e90b8d02e2b002fb3066b41c790aeb41b22073882c7c2b4182fb50b6a42b620aec01ca50aebc1ce5cba92090429bc072e0025880c107399da82835064de507082c173a941a0400f6073a41cea0a6e02f41ce3077d000bfc849829ab0b1ac20a0bc1cf00a0e4382e002fac0b7dc29830b5e42ebe0b8882e2608382d0aebc29ba068b028ff07eb000be8c28370a0e428fd0a3f81a2c07eac00b5e4036e15c162a2029b11c30e0a82fa10a0d42837873ca2b0428fa0669819e8001c290aea819fe0bcb82aef0b9d83066961f718e812635f2072b000679429a0072bc2be6072adcc6482c12fe001f2c0a6e019310ae9819e306684008282e0c29b7065842df90b88800a3fc28f30b8842df80038210baa41c220a5dc2f270b8802e6f0ac941ca10a6a429aa001bbe0a0982ffb0bdc1cf03e0297d0bce02c3d1200770c38200ae881ce20a6b42f7f0a6b828f206b8c02eb0ba8c2f3706ef4282573b0c3dc297c) (cond (Nat.blt j 60) 0x10a294287d643ca1b041c02e6c0b9b400a1c41d320a1ec3870002ba40b0f82ba540f0afa02be90b8c81b3d072d03836073f430e1a82caf0b3b42cb20a7c42dea3e00b4e02b22072d829fc0bbb42fa70778cefcf841a783e2066c02ebc0a7e219770ac15f806ee01b6b002b310baec1bb4072d42cb50bbec30b788383d072cc2b7b129072d01cbd3bf0bfc41cfd065c84f9e08ecc4fc28370029f5073c41d2070286f002a6f081cfa073d029f80a7d14073fc1e30101a7407fa819ac0bc9c00076214041a69081a7207fa04f82f25066a829f232b3af5f3124066b41cb913d1280b6dc1cb00b6d41b6d2a406db8ec000669070be9c500763100419e206693258c4241ca63109042bb90a8b02ebd06de82ee15c0129067843a1cc601072a81cb3073cc4a81cfd126127009e42c3f3605ec0739c00b5f8d0029e7066e42bba070842d7d0bbc43826067f02dac0bba02eee065842dae0a7d0196d0b2a019bd3f2067fc00ea06fec1bfc070d02cf00bee02db90610afdc1802fb30bb902dfc0f000753210510adcc2c2d120072e01cb90add01cee2c2bb80b5ec2e280b6f028ee0befc2fbb0829e50b8cc2eef0e0902daa0bb982eec0b6b029f2065ac2ca6066ecfc019fd 0x106dd02fb20b2e42efa002b3e0e2982f290b2e90a81dff0e1c81b733fb0b2e02e26364073c9a882fe3068d4ff01c2c3fd0a8e01bf506ad02b663fe0bbe000be882fa30aed81fb5075b42bb71a20b39c3f802e54c81382b6f0afa470b2c860e2a41eff0b2e41ff60ca4218042cb007fdbfb690a410b9919f42fbfb86da4b06e17692c10ace19f03f07001ca5069e9ec02faa0adac406db019fa0b2c4cf42ef267b0acdc1a2e06d9c1a2f00dbcdc42f270beed9e82b361a33780bc843e81b6b0709050e28c1ca4069e42cf6ca95329042b690096530059b402a595c1002ff60a2a9ba59de18f28ac10a8b02e18c60106d801a28001a700a7f828a70e1f000af941d26068a01aa30a006cec2aec0b7802de143a0ec0b8981fa206a9c2f62066bc032189c1076d08c01b62702e61064b420bbf81f82cf52c00b7c82c310b7ccb0e0f41fa40a7d8a0bfe02cf40b98c2f2a0b8d82e730b7942de7142a200838790bfc028a40a29829aa0a5a82e74068e02e75067d8197a071001aa2069b82b3f503176b7da63a042b606656620f6073f0006f0730040e1d41a7f071d82a22075a830b9d02b79077f429fd6390a7f8383c0f40bb8d98e1f699281002e690a7b029ed0baf80)) (cond (Nat.blt j 63) (cond (Nat.blt j 62) 0x10e2d02f6c0bce41eff0beadea41ae47b20a8c51842fa006ca000bef06ec2bf0004b81a01bea0e1d028350ba901a333fb063cc2ea9065d42c3b0ab8c2833068d01a36062a02e6d0b6941fe906bb81a520a2d02efd0aa9c2ff10e0d42fb20a1c82eeb0b1fb6e1d924106da0ec02102ba50bd942ae4072d819bf001fe80b2bc032a18811b7002c6f101bb406d982d2f1b60e1e02a600e2e42ba40adc50f42d340bcf01e3242e070d1eb01b687eb0f3068950c02a67839421a041ae60b831080419fd0b4a800beb4ea42ff26b23b0202ce83f57a9070d01b7306dd0fe01c31068c5fb02b2e0adb828e17b9069ac2df1074fedb6a1281ca84329048a44074067d42dd8c601758431a041abf7e033b002a3d005310204fe9ef81ab23641f801ed4037251817e00e87b20e90a8f02b790ad983c82bf37ed0ef081abc06dd9fb019f4068a42d380b5902d29010901a3d4220ade419fd06a801fe30048880af982ca00af9c20bcd42d400b2e42d210bce150add82bf018407fe81a357750c1cf70b8ac1b780b7dd0bc1af42fd0b5842f6c0b5e41a260bdb42fef0a0bc2bbe07eb81a6f0e1cc2b6f973c42b0400e290bd82fab068d02ea8068c9df0bec2df500e8bf2a50a41 0x418a3221002e700acfc2ba2002be50e1d42fa50ac901cf60b9e9f068802c360b3c1306ab82ee40064205041b66421610b042f2a0b1981ce10b8f02e7d0bf982db107ddc2de80e0f838a13c032e1cc10b9b0386d0b88c29a10aba829ea0a4e4c0c2ea607edc2b64063f02cf10abcc2b670bd982deb07aa81e6e0be801e6f0e3901e74a8c942a042e735b65b4001f310b8db25d0424100c97430771f992c1114e1d0681753c61b042f7907afc38bd0e0c400bcb82002e2f063c0297d0a98a16a5ce8107a802e2606a902e270b8b02af30029e2066c4329d4a010a4842f3a062a41e7e0bcec00e39d6e82f610e0ac29bd0e2de1da982c10bde038ec0038a10e2802c680abc02ffb0bda82ca00b38828390aed42c2f062dcc0b76428041b780c1eb30e2f0566e069f880abf5db02e3c0b29bb10c42410e29c506de82cea074fc38391800b8fc38bc07c842e3a0b89818b80abec2f71469975c42b0400a1a42a76102af97680b8e02ca27660e292d76a0e81061801b760b3981d3b0e0d42e0c820101fa11901a3206cac1d610be8c2db00bca42df90bdbc382607aac2dfa4ee0bca018bc062f419280b8d42e21dc6fe4b0587ba0b7fb65f90ac1002d71102ced062c038ba) (cond (Nat.blt j 64) 0x10bebdec82ff9002bee7ee0bee403b6dd01060a82fab1b17a823a0e4e838720b5a838aa0b69c00a4ac3fb6d2010bdcc38670e2ac28e8db42109042f600b7f02cf300b43250560b7d1506ef50941dc20e0b88b804c2ce61839300aed81ca90b7802baa0b1f2597252c10aed02faf0b9dc2cec0b49c38240e3b82bfa0af9c2daa0b1d02fb207aa01caa06ef81bbf0c1be10b4d818ab0b2a12cc1b78063e82da20e4c82e2106f8a1ea54a8107a9019740b4f01928002db087a942a0418ec065c800e088ff81bab0e19d08430beac2d23072c02bf60af8c8b82c700beb818661018200e0c12802a7d879531a042fb107a8c8281da90a4ac18a60b9881f2f01aa42ca70e0b82da90e3f400b4812881cad7fd0baf88ac2faf06fa818630e0b480e2f8506dc5fe818a4076d02ab64a30a0f81c3b070a6df594e8106e9803b619c106e9c1be306ea11d41c6200da8650400be842dae0b8f01eed0b5fc2f6a07ca42db90b6e82dbb063d418a0063d81878953c42b0438f50bff818f65790ac17fb002cfa0e2e038a5073a002590d810e3ac1aec0bec82f3000b6431042e37061f4383e0b6a829a70bfe818ff002eab0ac9028a50648438b50e3f82cf60bcb82ff50ada41ca3 (cond (Nat.blt j 65) 0x10bfec2e6c065a42deb1038e20e6859802cfe5765ee0bba97b000e3d838260bcfc2d3a7c2cb700ca647041868682eef077a02eed076976ea5524100ba85205100a85330438bb0e2f4306df8029d4cc12b02be0038fd0b2a860e4a00369d4410838200e0882ef64f838300cc02e2a073b839786370b3d42cf65e50bb8578c00e081fc42ff50bb802ced34475a921a047fc05ae0b6fc2ffe0b6982ffc0b89ccb40081cea4f507094193c33a5bf6335e10b3c400a2942e240b89801944041651c40b054c5902c1961c40b056c81a7673a961a042ceb0060bba96993b02eb606eceea710ac13bb921c40b042c340bf814ea486810e0a428eb0b1e9d4e90ac106ca82c39078948c1698053a942a041b7b6e901bc419a90e4f8ec03938602f6206da01bf20aad55fc036a50c10bfd4382306eac1820077bb6a7f12c14ec0abbc1e634bc6f2b7ed96a04023c0a2b4286f0ab865aa50a810edb52804032d4841102eaf0668820e5842d710e2e018377ff7bc7ac7be0a0c95882faf01ed0186c0609c182d7f90b0c5ebc1e640a0c5f842fae87da42a0400baa8e902fac08393e06cd0186a0bec4182b7f70bfec2d6b7fa0e4b1eb1f982faf0038b40a5a1487282c10a1a42fe1 0x40000000f04000007c1000002f0400000fc1000005f0400001bc1000007f04000023c100000af0400002fc10098763040261d9410edb9680661ee5ac105432180403b72d4100cb96004032e588107654380402e5d94100c976104032618410adb41baf2b40e3bc39280ed0bed0010c8401064a15c01d41c6d0aff82ef20bbcd5b07f828b406ee4387433c13400cb627041bf207ef0393e061bc2d250b0d838270b5fc28f60b1c8fcccfc18717ff0b3b02f2666c5210bcf4b0b9a82c3f0e0a822a40a3d428b70aca42cbf0b7a41c801af0e6982dba073fc1eff241878061902c600619d8c42ff80b1981cf5082df3076bc1ca8077c838e3001eae11fb02da787a653a042f24064073801df0072a838e176900db865041d3c074f41d3e001d27082f22061077b94b41f24378001d82f220e87218042d2087ed96a04dc14a8006f9d4882ffc)))))))

theorem ok : empty (outer blk 66 700 67 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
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
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
    · revert x10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v837]
      cases h 3 4 5 <;> decide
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
