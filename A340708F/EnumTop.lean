/-
Per-class conclusions of the certified search, in the form the generated class modules use.
-/
import A340708F.EnumSem

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace A340708F

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Enum

/-- An exceptional code: its tree count is at most `Bmax`, and every terminal pair has a
certificate showing reduced denominator at most `T`. -/
def ExcOK (C : Cls) (Bmax T c : ℕ) : Prop :=
  tauLe C Bmax c = true ∧ ∃ certs, excOK C T c certs = true

theorem excs_nil {P : ℕ → Prop} : ∀ c ∈ ([] : List ℕ), P c :=
  fun _ h => absurd h List.not_mem_nil

theorem excs_cons {P : ℕ → Prop} {a : ℕ} {l : List ℕ} (h : P a) (ht : ∀ c ∈ l, P c) :
    ∀ c ∈ a :: l, P c :=
  List.forall_mem_cons.mpr ⟨h, ht⟩

/-- Tree-count bound for a whole class. -/
theorem class_sb {C : Cls} (hwf : wf C = true) {B Bmax T S : ℕ} {exc : List ℕ}
    (hall : ∀ c, c < 2 ^ C.P → Closed C B exc c) (hexc : ∀ c ∈ exc, ExcOK C Bmax T c)
    (hB : B ≤ S) (hBm : Bmax ≤ S) (w : V → V → ℕ) (A : Finset V) (g : V) (hw : Symm w)
    (hs : Simple w A) (hg : g ∈ A) (hd : degs w A = (C.degs : Multiset ℕ)) :
    tau w A g ≤ (S : ℤ) := by
  rcases class_bound (WF.of_wf hwf) hall hw hs hd hg with h | ⟨e, c, hl, hc, hmem⟩
  · have : (B : ℤ) ≤ (S : ℤ) := by exact_mod_cast hB
    exact le_trans h this
  · have h := exc_tau (WF.of_wf hwf) hw hl hc (hexc c hmem).1 hg
    have : (Bmax : ℤ) ≤ (S : ℤ) := by exact_mod_cast hBm
    exact le_trans h this

/-- Denominator bound for a top class: below the threshold by tree count, or by the terminal-pair
certificates of an exceptional graph. -/
theorem class_den {C : Cls} (hwf : wf C = true) {B Bmax T : ℕ} {exc : List ℕ}
    (hall : ∀ c, c < 2 ^ C.P → Closed C B exc c) (hexc : ∀ c ∈ exc, ExcOK C Bmax T c)
    (hBT : B ≤ T) {w : V → V → ℕ} {A : Finset V} {s t : V} {r : ℚ} (hw : Symm w)
    (hs : Simple w A) (hd : degs w A = (C.degs : Multiset ℕ)) (hsA : s ∈ A) (htA : t ∈ A)
    (hst : s ≠ t) (hc : Conn w A) (hr : IsRes w A s t r) : r.den ≤ T := by
  rcases class_bound (WF.of_wf hwf) hall hw hs hd htA with h | ⟨e, c, hl, hcode, hmem⟩
  · exact le_trans (den_le_of_tau_le hw hsA htA hst hc hr h) hBT
  · obtain ⟨_, certs, hok⟩ := hexc c hmem
    exact excOK_sound (WF.of_wf hwf) hw hl hcode hok hsA htA hst hr

end Enum

end A340708F
