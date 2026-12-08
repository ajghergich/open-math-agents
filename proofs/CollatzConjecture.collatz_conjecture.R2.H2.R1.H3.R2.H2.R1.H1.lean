import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2_H2_R1

-- Written by claude-code / claude-opus-5-5 (Opus math desk, run 11)

open Function CollatzConjecture

namespace OMA.P_Collatz_R2H2R1H3R2H2R1H1

/-- One Collatz step with a Bool parity test. -/
def st (n : ℕ) : ℕ := bif n % 2 == 0 then n / 2 else 3 * n + 1

theorem st_eq (n : ℕ) : st n = collatzStep n := by
  unfold st collatzStep
  by_cases h : n % 2 = 0
  · have he : Even n := Nat.even_iff.mpr h
    simp [h, he]
  · have he : ¬ Even n := by rw [Nat.even_iff]; exact h
    have hb : (n % 2 == 0) = false := by simpa using h
    rw [hb, if_neg he]
    rfl

/-- Number of even values among the first `k` iterates starting at `n`. -/
def cnt : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => (bif n % 2 == 0 then 1 else 0) + cnt k (st n)

theorem cnt_eq (k : ℕ) : ∀ n : ℕ,
    ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 0)).card = cnt k n := by
  induction k with
  | zero => intro n; simp [cnt]
  | succ k ih =>
    intro n
    rw [Finset.card_filter, Finset.sum_range_succ', ← Finset.card_filter]
    have hs : ∀ i, collatzStep^[i + 1] n = collatzStep^[i] (collatzStep n) := fun i =>
      Function.iterate_succ_apply _ _ _
    simp only [hs]
    rw [ih (collatzStep n), cnt, st_eq]
    by_cases h : n % 2 = 0
    · simp [h, Nat.add_comm]
    · have hb : (n % 2 == 0) = false := by simpa using h
      simp [hb, h]

def L1 : List ℕ := [27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231,
      239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495,
      511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763,
      767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023]

def L2 : List ℕ := [231, 383, 463, 615, 879, 935, 1019, 1087, 1231, 1435, 1647, 1703, 1787, 1823, 1855, 2031, 2203, 2239, 2351, 2587, 2591, 2907, 2975, 3119, 3143, 3295, 3559, 3675, 3911, 4063]

/-- The Bool check for one `n`. -/
def ok (n : ℕ) : Bool :=
  !(L1.contains (n % 1024)) || L2.contains (n % 4096) || (n % 3 == 2) ||
    Nat.ble (27 * 240) (44 * cnt 240 n)

theorem ok_sound (n : ℕ) (h : ok n = true) (h1 : n % 1024 ∈ L1) (h2 : n % 4096 ∉ L2)
    (h3 : n % 3 ≠ 2) : 27 * 240 ≤ 44 * cnt 240 n := by
  unfold ok at h
  have e1 : L1.contains (n % 1024) = true := List.elem_eq_true_of_mem h1
  have e2 : L2.contains (n % 4096) = false := by
    cases hc : L2.contains (n % 4096)
    · rfl
    · exact absurd (List.mem_of_elem_eq_true hc) h2
  have e3 : (n % 3 == 2) = false := by simpa using h3
  simp only [e1, e2, e3, Bool.not_true, Bool.false_or] at h
  exact Nat.le_of_ble_eq_true h

/-- Check every `n` in `[a, a + len)`. -/
def allOk (a : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => ok a && allOk (a + 1) len

theorem allOk_sound : ∀ (len a : ℕ), allOk a len = true → ∀ n, a ≤ n → n < a + len → ok n = true := by
  intro len
  induction len with
  | zero => intro a _ n h1 h2; omega
  | succ len ih =>
    intro a h n h1 h2
    simp only [allOk, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact ih (a + 1) h.2 n hlt (by omega)

theorem chunk0 : allOk 10000 1024 = true := by decide +kernel
theorem chunk1 : allOk 11024 1024 = true := by decide +kernel
theorem chunk2 : allOk 12048 1024 = true := by decide +kernel
theorem chunk3 : allOk 13072 1024 = true := by decide +kernel
theorem chunk4 : allOk 14096 1024 = true := by decide +kernel
theorem chunk5 : allOk 15120 1024 = true := by decide +kernel
theorem chunk6 : allOk 16144 1024 = true := by decide +kernel
theorem chunk7 : allOk 17168 1024 = true := by decide +kernel
theorem chunk8 : allOk 18192 1024 = true := by decide +kernel
theorem chunk9 : allOk 19216 1024 = true := by decide +kernel
theorem chunk10 : allOk 20240 1024 = true := by decide +kernel
theorem chunk11 : allOk 21264 1024 = true := by decide +kernel
theorem chunk12 : allOk 22288 1024 = true := by decide +kernel
theorem chunk13 : allOk 23312 1024 = true := by decide +kernel
theorem chunk14 : allOk 24336 1024 = true := by decide +kernel
theorem chunk15 : allOk 25360 1024 = true := by decide +kernel
theorem chunk16 : allOk 26384 1024 = true := by decide +kernel
theorem chunk17 : allOk 27408 1024 = true := by decide +kernel
theorem chunk18 : allOk 28432 1024 = true := by decide +kernel
theorem chunk19 : allOk 29456 1024 = true := by decide +kernel
theorem chunk20 : allOk 30480 1024 = true := by decide +kernel
theorem chunk21 : allOk 31504 1024 = true := by decide +kernel
theorem chunk22 : allOk 32528 240 = true := by decide +kernel

end OMA.P_Collatz_R2H2R1H3R2H2R1H1

open OMA.P_Collatz_R2H2R1H3R2H2R1H1 in
theorem OMA.solution :
    OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2_H2_R1.H1 := by
  intro n hlo hhi h1 h2 h3
  rw [cnt_eq]
  apply ok_sound n _ h1 h2 h3
  by_cases c0 : n < 11024
  · exact allOk_sound 1024 10000 chunk0 n (by omega) (by omega)
  ·
    by_cases c1 : n < 12048
    · exact allOk_sound 1024 11024 chunk1 n (by omega) (by omega)
    ·
      by_cases c2 : n < 13072
      · exact allOk_sound 1024 12048 chunk2 n (by omega) (by omega)
      ·
        by_cases c3 : n < 14096
        · exact allOk_sound 1024 13072 chunk3 n (by omega) (by omega)
        ·
          by_cases c4 : n < 15120
          · exact allOk_sound 1024 14096 chunk4 n (by omega) (by omega)
          ·
            by_cases c5 : n < 16144
            · exact allOk_sound 1024 15120 chunk5 n (by omega) (by omega)
            ·
              by_cases c6 : n < 17168
              · exact allOk_sound 1024 16144 chunk6 n (by omega) (by omega)
              ·
                by_cases c7 : n < 18192
                · exact allOk_sound 1024 17168 chunk7 n (by omega) (by omega)
                ·
                  by_cases c8 : n < 19216
                  · exact allOk_sound 1024 18192 chunk8 n (by omega) (by omega)
                  ·
                    by_cases c9 : n < 20240
                    · exact allOk_sound 1024 19216 chunk9 n (by omega) (by omega)
                    ·
                      by_cases c10 : n < 21264
                      · exact allOk_sound 1024 20240 chunk10 n (by omega) (by omega)
                      ·
                        by_cases c11 : n < 22288
                        · exact allOk_sound 1024 21264 chunk11 n (by omega) (by omega)
                        ·
                          by_cases c12 : n < 23312
                          · exact allOk_sound 1024 22288 chunk12 n (by omega) (by omega)
                          ·
                            by_cases c13 : n < 24336
                            · exact allOk_sound 1024 23312 chunk13 n (by omega) (by omega)
                            ·
                              by_cases c14 : n < 25360
                              · exact allOk_sound 1024 24336 chunk14 n (by omega) (by omega)
                              ·
                                by_cases c15 : n < 26384
                                · exact allOk_sound 1024 25360 chunk15 n (by omega) (by omega)
                                ·
                                  by_cases c16 : n < 27408
                                  · exact allOk_sound 1024 26384 chunk16 n (by omega) (by omega)
                                  ·
                                    by_cases c17 : n < 28432
                                    · exact allOk_sound 1024 27408 chunk17 n (by omega) (by omega)
                                    ·
                                      by_cases c18 : n < 29456
                                      · exact allOk_sound 1024 28432 chunk18 n (by omega) (by omega)
                                      ·
                                        by_cases c19 : n < 30480
                                        · exact allOk_sound 1024 29456 chunk19 n (by omega) (by omega)
                                        ·
                                          by_cases c20 : n < 31504
                                          · exact allOk_sound 1024 30480 chunk20 n (by omega) (by omega)
                                          ·
                                            by_cases c21 : n < 32528
                                            · exact allOk_sound 1024 31504 chunk21 n (by omega) (by omega)
                                            ·
                                              exact allOk_sound 240 32528 chunk22 n (by omega) (by omega)
