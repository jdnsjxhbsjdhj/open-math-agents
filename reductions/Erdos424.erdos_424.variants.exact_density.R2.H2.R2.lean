import OMAReductions.R_Erdos424_erdos_424_variants_exact_density_R2

namespace OMA.R_Erdos424_erdos_424_variants_exact_density_R2_H2_R2

open Filter Erdos424

/-- The positive lower density result of Korsky. -/
def H1 : Prop := 0 < generatedSet.lowerDensity

/-- Each large endpoint admits a preceding block of comparable length
whose proportion is at most the lower density plus the given error. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ n ≥ B, ∃ m : ℕ, n ≤ 3 * m ∧ 2 * m ≤ n ∧
    (((generatedSet ∩ Set.Iio n).ncard : ℝ)) - (((generatedSet ∩ Set.Iio m).ncard : ℝ)) ≤ (generatedSet.lowerDensity + ε) * ((n : ℝ) - m)

lemma lower (a : ℝ) (ha : a < generatedSet.lowerDensity) :
    ∃ B : ℕ, ∀ n ≥ B, a * n ≤ (((generatedSet ∩ Set.Iio n).ncard : ℝ)) := by
  have h : ∀ᶠ n : ℕ in atTop, a < generatedSet.partialDensity Set.univ n :=
    eventually_lt_of_lt_liminf ha ⟨0, eventually_map.mpr (Eventually.of_forall fun n => by
      change 0 ≤ generatedSet.partialDensity Set.univ n
      unfold Set.partialDensity
      positivity)⟩
  apply eventually_atTop.1
  filter_upwards [h, eventually_gt_atTop 0] with n hn hp
  have hh : a < (((generatedSet ∩ Set.Iio n).ncard : ℝ)) / n := by
    simpa [Set.partialDensity] using hn
  exact ((lt_div_iff₀ (by positivity : (0 : ℝ) < n)).mp hh).le

lemma upper (h₁ : H1) (h₂ : H2) (e : ℝ) (he : 0 < e) :
    ∃ B : ℕ, ∀ n ≥ B, (((generatedSet ∩ Set.Iio n).ncard : ℝ)) ≤ (generatedSet.lowerDensity + 2 * e) * n := by
  obtain ⟨B, hb⟩ := h₂ e he
  change 0 < generatedSet.lowerDensity at h₁
  have aux (n : ℕ) : (((generatedSet ∩ Set.Iio n).ncard : ℝ)) ≤ (generatedSet.lowerDensity + e) * n + (B + 1 : ℝ) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : B < n
      · obtain ⟨m, _, hm, h⟩ := hb n hn.le
        linarith [ih m (by omega)]
      · have hc : (((generatedSet ∩ Set.Iio n).ncard : ℝ)) ≤ n := by
          exact_mod_cast (show (generatedSet ∩ Set.Iio n).ncard ≤ n from by
            simpa using Set.ncard_le_ncard (Set.inter_subset_right (s := generatedSet)
              (t := Set.Iio n)) (Set.finite_Iio n))
        have hn' : (n : ℝ) ≤ B := by exact_mod_cast le_of_not_gt hn
        linarith [show 0 ≤ (generatedSet.lowerDensity + e) * n by positivity]
  obtain ⟨L, hl⟩ := exists_nat_gt (((B : ℝ) + 1) / e)
  refine ⟨L, fun n hn => ?_⟩
  have h := (div_lt_iff₀ he).mp (hl.trans_le (Nat.cast_le.mpr hn))
  linarith [aux n]

theorem main : H1 → H2 → OMA.R_Erdos424_erdos_424_variants_exact_density_R2.H2 := by
  intro h₁ h₂
  constructor
  · intro M hM
    have hp : (0 : ℝ) < M := by exact_mod_cast hM
    let e : ℝ := 1 / (3 * M : ℝ)
    have he : 0 < e := by unfold e; positivity
    obtain ⟨A, ha⟩ := lower (generatedSet.lowerDensity - e) (by linarith)
    obtain ⟨B, hb⟩ := upper h₁ h₂ e he
    let N := A + B + 1
    refine ⟨N, by unfold N; omega, fun n hn => ?_⟩
    have bound (x y : ℕ) (hx : N ≤ x) (hy : N ≤ y) :
        (M : ℝ) * ((((generatedSet ∩ Set.Iio x).ncard : ℝ)) * y - (((generatedSet ∩ Set.Iio y).ncard : ℝ)) * x) ≤ x * (y : ℝ) := by
      have u := mul_le_mul_of_nonneg_right (hb x (by unfold N at hx; omega)) (Nat.cast_nonneg (α := ℝ) y)
      have l := mul_le_mul_of_nonneg_right (ha y (by unfold N at hy; omega)) (Nat.cast_nonneg (α := ℝ) x)
      calc
        _ ≤ (M : ℝ) * (3 * e * x * y) := by
          apply mul_le_mul_of_nonneg_left _ hp.le
          linarith
        _ = _ := by unfold e; field_simp
    have hr : (M : ℝ) * |(((generatedSet ∩ Set.Iio N).ncard : ℝ)) * n - (((generatedSet ∩ Set.Iio n).ncard : ℝ)) * N| ≤ (N : ℝ) * n := by
      rw [← abs_of_pos hp, ← abs_mul, abs_le]
      constructor
      · linarith [bound n N hn le_rfl]
      · exact bound N n le_rfl hn
    exact_mod_cast hr
  · change 0 < generatedSet.lowerDensity at h₁
    obtain ⟨K, hk⟩ := exists_nat_gt (2 / generatedSet.lowerDensity)
    obtain ⟨A, ha⟩ := lower (generatedSet.lowerDensity / 2) (by linarith)
    have hp : 0 < K := by exact_mod_cast (show (0 : ℝ) < K from lt_trans (by positivity) hk)
    refine ⟨K, hp, A, fun n hn => ?_⟩
    have hr : (n : ℝ) ≤ K * (((generatedSet ∩ Set.Iio n).ncard : ℝ)) := by
      linarith [mul_le_mul_of_nonneg_left (ha n hn) (Nat.cast_nonneg (α := ℝ) K),
        mul_le_mul_of_nonneg_right ((div_lt_iff₀ h₁).mp hk).le (Nat.cast_nonneg (α := ℝ) n)]
    exact_mod_cast hr

end OMA.R_Erdos424_erdos_424_variants_exact_density_R2_H2_R2
