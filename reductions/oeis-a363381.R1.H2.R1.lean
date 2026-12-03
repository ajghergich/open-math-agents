import OMAReductions.R_oeis_a363381_R1

namespace OMA.R_oeis_a363381_R1_H2_R1
open OMA.S_oeis_a363381

/-- A pattern that meets opposite edges of an odd square is a bar. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → ∀ Q : Finset Cell, IsPattern n Q →
    (((∃ c ∈ Q, c.1 = 0) ∧ (∃ d ∈ Q, d.1 = (n : ℤ) - 1)) ∨
     ((∃ c ∈ Q, c.2 = 0) ∧ (∃ d ∈ Q, d.2 = (n : ℤ) - 1))) →
    Congruent ((Finset.range n).image (fun i : ℕ => ((i : ℤ), (0 : ℤ)))) Q

/-- Every odd-prime pattern meets opposite edges of the board. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → ∀ Q : Finset Cell, IsPattern p Q →
    (((∃ c ∈ Q, c.1 = 0) ∧ (∃ d ∈ Q, d.1 = (p : ℤ) - 1)) ∨
     ((∃ c ∈ Q, c.2 = 0) ∧ (∃ d ∈ Q, d.2 = (p : ℤ) - 1)))


/-- Once opposite-edge contact is known for all odd-prime patterns, apply
the odd-square spanning theorem to the same pattern and the same board. -/
theorem main : H1 → H2 → OMA.R_oeis_a363381_R1.H2 := by
  intro spansBar hits p hp ho Q pattern
  exact spansBar p ho Q pattern (hits p hp ho Q pattern)

end OMA.R_oeis_a363381_R1_H2_R1
