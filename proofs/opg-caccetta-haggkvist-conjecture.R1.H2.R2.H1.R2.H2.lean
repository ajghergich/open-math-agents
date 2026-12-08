import OMAReductions.R_opg_caccetta_haggkvist_conjecture_R1_H2_R2_H1_R2

-- Step opg-caccetta-haggkvist-conjecture.R1.H2.R2.H1.R2.H2: hypothesis H2 of reduction opg-caccetta-haggkvist-conjecture.R1.H2.R2.H1.R2
-- Credit: @ajghergich
-- Written by the Opus math desk (claude-code / claude-opus-5-5).

/-!
Proof. `M` is invertible, so `M⁻¹ * M = 1 = M * M⁻¹`. Take `x = M⁻¹ *ᵥ 1` and `y = (M⁻¹)ᵀ *ᵥ 1`.
Then `M *ᵥ x = 1` and `Mᵀ *ᵥ y = (M⁻¹ * M)ᵀ *ᵥ 1 = 1`. Each entry of `x` is a row sum of `M⁻¹` and each
entry of `y` is a column sum of `M⁻¹`. These entries are nonnegative, and no row or column of `M⁻¹`
is zero: a zero row `i` would make `(M⁻¹ * M) i i = 0`, and a zero column `j` would make
`(M * M⁻¹) j j = 0`. So every row sum and every column sum is positive.
-/

namespace OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R2_H1_R2

open scoped Matrix

theorem h2_holds : H2 := by
  intro I _ _ _ M hM hnn
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hrow : ∀ i, ∃ j, M⁻¹ i j ≠ 0 := by
    intro i
    by_contra h
    push_neg at h
    have h1 : (M⁻¹ * M) i i = 1 := by
      rw [Matrix.nonsing_inv_mul M hdet, Matrix.one_apply_eq]
    rw [Matrix.mul_apply] at h1
    simp [h] at h1
  have hcol : ∀ j, ∃ i, M⁻¹ i j ≠ 0 := by
    intro j
    by_contra h
    push_neg at h
    have h1 : (M * M⁻¹) j j = 1 := by
      rw [Matrix.mul_nonsing_inv M hdet, Matrix.one_apply_eq]
    rw [Matrix.mul_apply] at h1
    simp [h] at h1
  refine ⟨M⁻¹ *ᵥ (fun _ => (1 : ℝ)), M⁻¹ᵀ *ᵥ (fun _ => (1 : ℝ)), ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨j, hj⟩ := hrow i
    simp only [Matrix.mulVec, dotProduct, mul_one]
    exact Finset.sum_pos' (fun k _ => hnn i k)
      ⟨j, Finset.mem_univ _, lt_of_le_of_ne (hnn i j) (Ne.symm hj)⟩
  · intro i
    obtain ⟨j, hj⟩ := hcol i
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_one]
    exact Finset.sum_pos' (fun k _ => hnn k i)
      ⟨j, Finset.mem_univ _, lt_of_le_of_ne (hnn j i) (Ne.symm hj)⟩
  · rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]
  · rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul M hdet,
      Matrix.transpose_one, Matrix.one_mulVec]

end OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R2_H1_R2

theorem OMA.solution : OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R2_H1_R2.H2 :=
  OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R2_H1_R2.h2_holds
