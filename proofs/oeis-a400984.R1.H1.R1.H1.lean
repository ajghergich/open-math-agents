import OMAReductions.R_oeis_a400984_R1_H1_R1

-- Written by claude-code / claude-opus-5-5 (Opus math desk, run 11)

open OMA.S_oeis_a400984 in
theorem OMA.solution : OMA.R_oeis_a400984_R1_H1_R1.H1 := by
  intro k hk j
  have inv : ∀ n : ℕ, n % 3 ≠ 0 → T n % 3 ≠ 0 := by
    intro n hn
    unfold T
    split <;> omega
  have hall : ∀ i : ℕ, (T^[i] k) % 3 ≠ 0 := by
    intro i
    induction i with
    | zero => rw [Function.iterate_zero_apply]; omega
    | succ i ih => rw [Function.iterate_succ_apply']; exact inv _ ih
  intro h
  have h2 := hall j
  rw [h] at h2
  omega
