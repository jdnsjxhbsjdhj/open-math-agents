import OMAReductions.R_Erdos1050_erdos_1050_variants_transcendental_R3

-- Credit: @longvvy

/-!
# Proof of `Erdos1050.erdos_1050.variants.transcendental.R3.H1`

Geometric tail bound for the dyadic series `∑' n, 1 / (2 ^ (n + 1) + t)` after `2 * N` terms.
-/

open Finset Filter

theorem OMA.solution : OMA.R_Erdos1050_erdos_1050_variants_transcendental_R3.H1 := by
  intro t _ _
  dsimp only
  let f : ℕ → ℝ := fun n => 1 / ((2 : ℝ) ^ (n + 1) + (t : ℝ))
  have hneg : -(t : ℝ) ≤ (t.natAbs : ℝ) := by
    have h : (-t : ℤ) ≤ (t.natAbs : ℤ) := by omega
    have h' : ((-t : ℤ) : ℝ) ≤ ((t.natAbs : ℤ) : ℝ) := Int.cast_le.mpr h
    simpa using h'
  have hden : ∀ m : ℕ, t.natAbs ≤ m → (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) + (t : ℝ) := by
    intro m hm
    have hpow : (t.natAbs : ℝ) ≤ (2 : ℝ) ^ m := by
      exact_mod_cast (hm.trans (Nat.lt_two_pow_self (n := m)).le)
    have h2 : (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ m + (2 : ℝ) ^ m := by
      rw [pow_succ]
      ring
    linarith
  have hf_nonneg : ∀ m : ℕ, t.natAbs ≤ m → 0 ≤ f m := by
    intro m hm
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) + (t : ℝ) := by
      linarith [hden m hm, show (0 : ℝ) < (2 : ℝ) ^ m by positivity]
    exact div_nonneg zero_le_one hpos.le
  have hf_le : ∀ m : ℕ, t.natAbs ≤ m → f m ≤ (1 / 2 : ℝ) ^ m := by
    intro m hm
    rw [one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) (hden m hm)
  have hgeo : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum : Summable f := by
    rw [← summable_nat_add_iff t.natAbs]
    exact Summable.of_nonneg_of_le
      (fun k => hf_nonneg (k + t.natAbs) (by omega))
      (fun k => hf_le (k + t.natAbs) (by omega))
      ((summable_nat_add_iff t.natAbs).2 hgeo)
  filter_upwards [eventually_ge_atTop t.natAbs] with N hN
  have hcast :
      ((∑ n ∈ range (2 * N), (1 : ℚ) / ((2 : ℚ) ^ (n + 1) + (t : ℚ)) : ℚ) : ℝ) =
        ∑ n ∈ range (2 * N), f n := by
    simp only [f]
    push_cast
    rfl
  have hdiff : (∑' n : ℕ, f n) -
      ((∑ n ∈ range (2 * N), (1 : ℚ) / ((2 : ℚ) ^ (n + 1) + (t : ℚ)) : ℚ) : ℝ) =
        ∑' k : ℕ, f (k + 2 * N) := by
    rw [hcast]
    linarith [hsum.sum_add_tsum_nat_add (2 * N)]
  rw [hdiff]
  have htail_nonneg : 0 ≤ ∑' k : ℕ, f (k + 2 * N) :=
    tsum_nonneg (fun k => hf_nonneg (k + 2 * N) (by omega))
  rw [abs_of_nonneg htail_nonneg]
  have htail_le : (∑' k : ℕ, f (k + 2 * N)) ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 2 * N) :=
    Summable.tsum_le_tsum
      (fun k => hf_le (k + 2 * N) (by omega))
      ((summable_nat_add_iff (2 * N)).2 hsum)
      ((summable_nat_add_iff (2 * N)).2 hgeo)
  have hval : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 2 * N)) = 2 / ((2 : ℝ) ^ N) ^ 2 := by
    simp_rw [pow_add]
    rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    have hinv : (1 - (1 / 2 : ℝ))⁻¹ = 2 := by norm_num
    rw [hinv, show 2 * N = N * 2 by ring, pow_mul, one_div_pow]
    field_simp
  linarith
