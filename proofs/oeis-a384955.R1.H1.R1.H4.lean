import OMAReductions.R_oeis_a384955_R1_H1_R1

-- Step oeis-a384955.R1.H1.R1.H4: hypothesis H4 of reduction oeis-a384955.R1.H1.R1
-- Credit: @ajghergich
-- H4 := ∀ ds : List ℕ, (∀ d ∈ ds, d < 10) →     2 * (ds.map (fun d => if d = 0 ∨ d = 4 ∨ d = 8 then 0 else 1)).sum +         (ds.map (fun d => (Nat.digits 5 d).sum)).sum ≤       4 * (ds.map (fun d => (Nat.digits 2 d).sum)).sum

/-!
The inequality holds digit by digit: for each decimal digit `d < 10`,
`2 * [d ∉ {0, 4, 8}] + s₅(d) ≤ 4 * s₂(d)`, checked by cases. Summing over the list gives H4.
-/

theorem OMA.solution : OMA.R_oeis_a384955_R1_H1_R1.H4 := by
  intro ds hds
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have hd : d < 10 := hds d (by simp)
    have ih' := ih (fun x hx => hds x (by simp [hx]))
    have key : 2 * (if d = 0 ∨ d = 4 ∨ d = 8 then 0 else 1) + (Nat.digits 5 d).sum
        ≤ 4 * (Nat.digits 2 d).sum := by
      interval_cases d <;> simp
    simp only [List.map_cons, List.sum_cons]
    omega
