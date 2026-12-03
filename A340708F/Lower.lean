import A340708F.Statement
/- Vendored from lefttosolve2/open-math-agents PR 175551 (author Air-crypto, GPT-6.2 Codex);
   git blob 9e5e0cd09d1cb006eea4207acf9f25c0dc484660. Only the import line and the `type_of%`
   reference to the catalog placeholder were changed (see tools/mkstatement.py). -/

/-!
The numbers 22233 and 39918 are attained by explicit networks of 19 and 20
unit resistors. For each network, a set of simple terminal paths covers
every edge, and the scaled voltage vector satisfies the current equations.
Only the upper bounds on reduced denominators remain.
-/

namespace OMA.R_oeis_a340708_R1

open OMA.S_oeis_a340708
private theorem resistance_scaled {n : ℕ} (edges : Resistors n) (s t : Vertex n) (hst : s ≠ t)
    (paths : ∀ e, OnTerminalPath edges s t e) (volts : Vertex n → ℤ) (d : ℤ)
    (hd : 0 < d)
    (balance : ∀ v : Vertex n,
      (∑ e : Fin n,
        ((if (edges e).1 = v then volts v - volts (edges e).2 else 0) +
         (if (edges e).2 = v then volts v - volts (edges e).1 else 0))) =
           (if v = s then d else if v = t then -d else 0)) :
    IsResistance n (((volts s - volts t : ℤ) : ℚ) / (d : ℚ)) := by
  refine ⟨edges, s, t, hst, paths, (fun v => (volts v : ℚ) / (d : ℚ)), ?_, ?_⟩
  · rw [Int.cast_sub, sub_div]
  · intro v
    have h := congrArg (fun a : ℤ => (a : ℚ) / (d : ℚ)) (balance v)
    have hne : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    push_cast at h
    simpa only [Finset.sum_div, add_div, ite_div, sub_div, zero_div, div_self hne,
       neg_div, Int.cast_one] using h
private theorem case_19 : 22233 ∈ Denominators 19 := by
  let edges : Resistors 19 := ![(4,1), (7,6), (1,5), (5,6), (7,0), (3,1), (1,0), (2,4), (2,9), (8,0), (9,5), (3,6), (2,0), (8,4), (4,6), (7,9), (7,3), (2,3), (8,5)]
  let volts : Vertex 19 → ℤ := ![0, 10039, 4152, 5932, 5920, 6071, 5492, 4045, 3997, 4756, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have hvolts : volts 1 - volts 0 = 10039 := by decide
  refine ⟨(10039 : ℚ)/22233, ?_, ?_⟩
  · have h := resistance_scaled edges 1 0 (by decide) ?_ volts 22233 (by decide) ?_
    · simpa [hvolts] using h
    ·

      have path0 (e : Fin 19) (he : ∃ j : Fin 9, (![0, 7, 8, 15, 16, 11, 3, 18, 9] : Fin 9 → Fin 19) j = e) :
          OnTerminalPath edges 1 0 e := by
        refine ⟨9, ![1, 4, 2, 9, 7, 3, 6, 5, 8, 0], ![0, 7, 8, 15, 16, 11, 3, 18, 9], by decide, by decide, by decide, ?_, he⟩
        decide
      have path1 (e : Fin 19) (he : ∃ j : Fin 9, (![5, 17, 8, 10, 18, 13, 14, 1, 4] : Fin 9 → Fin 19) j = e) :
          OnTerminalPath edges 1 0 e := by
        refine ⟨9, ![1, 3, 2, 9, 5, 8, 4, 6, 7, 0], ![5, 17, 8, 10, 18, 13, 14, 1, 4], by decide, by decide, by decide, ?_, he⟩
        decide
      have path2 (e : Fin 19) (he : ∃ j : Fin 9, (![2, 18, 13, 14, 11, 16, 15, 8, 12] : Fin 9 → Fin 19) j = e) :
          OnTerminalPath edges 1 0 e := by
        refine ⟨9, ![1, 5, 8, 4, 6, 3, 7, 9, 2, 0], ![2, 18, 13, 14, 11, 16, 15, 8, 12], by decide, by decide, by decide, ?_, he⟩
        decide
      have path3 (e : Fin 19) (he : ∃ j : Fin 1, (![6] : Fin 1 → Fin 19) j = e) :
          OnTerminalPath edges 1 0 e := by
        refine ⟨1, ![1, 0], ![6], by decide, by decide, by decide, ?_, he⟩
        decide
      intro e
      fin_cases e
      · exact path0 _ ⟨0, rfl⟩
      · exact path1 _ ⟨7, rfl⟩
      · exact path2 _ ⟨0, rfl⟩
      · exact path0 _ ⟨6, rfl⟩
      · exact path1 _ ⟨8, rfl⟩
      · exact path1 _ ⟨0, rfl⟩
      · exact path3 _ ⟨0, rfl⟩
      · exact path0 _ ⟨1, rfl⟩
      · exact path0 _ ⟨2, rfl⟩
      · exact path0 _ ⟨8, rfl⟩
      · exact path1 _ ⟨3, rfl⟩
      · exact path0 _ ⟨5, rfl⟩
      · exact path2 _ ⟨8, rfl⟩
      · exact path1 _ ⟨5, rfl⟩
      · exact path1 _ ⟨6, rfl⟩
      · exact path0 _ ⟨3, rfl⟩
      · exact path0 _ ⟨4, rfl⟩
      · exact path1 _ ⟨1, rfl⟩
      · exact path0 _ ⟨7, rfl⟩
    · decide
  · exact Int.ofNat_inj.mp (Rat.den_div_eq_of_coprime (a := 10039) (b := 22233) (by decide) (by decide))

private theorem case_20 : 39918 ∈ Denominators 20 := by
  let edges : Resistors 20 := ![(6,5), (9,2), (10,6), (7,6), (5,8), (10,4), (0,4), (4,5), (9,0), (3,1), (5,1), (10,1), (8,0), (3,7), (2,4), (6,2), (7,0), (3,2), (8,3), (1,9)]
  let volts : Vertex 20 → ℤ := ![0, 23629, 12017, 13333, 10350, 13889, 12503, 8612, 9074, 11882, 15494, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have hvolts : volts 1 - volts 0 = 23629 := by decide
  refine ⟨(23629 : ℚ)/39918, ?_, ?_⟩
  · have h := resistance_scaled edges 1 0 (by decide) ?_ volts 39918 (by decide) ?_
    · simpa [hvolts] using h
    ·

      have path0 (e : Fin 20) (he : ∃ j : Fin 10, (![10, 4, 18, 13, 3, 2, 5, 14, 1, 8] : Fin 10 → Fin 20) j = e) :
          OnTerminalPath edges 1 0 e := by
        refine ⟨10, ![1, 5, 8, 3, 7, 6, 10, 4, 2, 9, 0], ![10, 4, 18, 13, 3, 2, 5, 14, 1, 8], by decide, by decide, by decide, ?_, he⟩
        decide
      have path1 (e : Fin 20) (he : ∃ j : Fin 8, (![11, 5, 7, 0, 15, 17, 13, 16] : Fin 8 → Fin 20) j = e) :
          OnTerminalPath edges 1 0 e := by
        refine ⟨8, ![1, 10, 4, 5, 6, 2, 3, 7, 0], ![11, 5, 7, 0, 15, 17, 13, 16], by decide, by decide, by decide, ?_, he⟩
        decide
      have path2 (e : Fin 20) (he : ∃ j : Fin 10, (![19, 1, 17, 13, 3, 2, 5, 7, 4, 12] : Fin 10 → Fin 20) j = e) :
          OnTerminalPath edges 1 0 e := by
        refine ⟨10, ![1, 9, 2, 3, 7, 6, 10, 4, 5, 8, 0], ![19, 1, 17, 13, 3, 2, 5, 7, 4, 12], by decide, by decide, by decide, ?_, he⟩
        decide
      have path3 (e : Fin 20) (he : ∃ j : Fin 7, (![9, 18, 4, 0, 2, 5, 6] : Fin 7 → Fin 20) j = e) :
          OnTerminalPath edges 1 0 e := by
        refine ⟨7, ![1, 3, 8, 5, 6, 10, 4, 0], ![9, 18, 4, 0, 2, 5, 6], by decide, by decide, by decide, ?_, he⟩
        decide
      intro e
      fin_cases e
      · exact path1 _ ⟨3, rfl⟩
      · exact path0 _ ⟨8, rfl⟩
      · exact path0 _ ⟨5, rfl⟩
      · exact path0 _ ⟨4, rfl⟩
      · exact path0 _ ⟨1, rfl⟩
      · exact path0 _ ⟨6, rfl⟩
      · exact path3 _ ⟨6, rfl⟩
      · exact path1 _ ⟨2, rfl⟩
      · exact path0 _ ⟨9, rfl⟩
      · exact path3 _ ⟨0, rfl⟩
      · exact path0 _ ⟨0, rfl⟩
      · exact path1 _ ⟨0, rfl⟩
      · exact path2 _ ⟨9, rfl⟩
      · exact path0 _ ⟨3, rfl⟩
      · exact path0 _ ⟨7, rfl⟩
      · exact path1 _ ⟨4, rfl⟩
      · exact path1 _ ⟨7, rfl⟩
      · exact path1 _ ⟨5, rfl⟩
      · exact path0 _ ⟨2, rfl⟩
      · exact path2 _ ⟨0, rfl⟩
    · decide
  · exact Int.ofNat_inj.mp (Rat.den_div_eq_of_coprime (a := 23629) (b := 39918) (by decide) (by decide))


/-- Upper bound for a network of 19 unit resistors. -/
def H1 : Prop := ∀ d ∈ Denominators 19, d ≤ 22233

/-- Upper bound for a network of 20 unit resistors. -/
def H2 : Prop := ∀ d ∈ Denominators 20, d ≤ 39918

theorem main : H1 → H2 → (IsGreatest (Denominators 19) 22233 ∧ IsGreatest (Denominators 20) 39918) := by
  intro h19 h20
  exact ⟨⟨case_19, h19⟩, ⟨case_20, h20⟩⟩

end OMA.R_oeis_a340708_R1
