import OMAReductions.R_Erdos30_erdos_30_R3_H1_R2

/-!
# The lower sign at doubled squares, split at the exponent 21/40

The target step `OMA.R_Erdos30_erdos_30_R3_H1_R2.H2` asks that for every `δ > 0`, eventually
`2m - m^δ ≤ h((2m)^2)`, where `h(N)` is the largest size of a Sidon set in `{1, …, N}`.

Inside `main` we prove unconditionally that every exponent `δ > 21/40` follows from a purely
arithmetic statement about prime powers in short intervals. The transfer goes through Bose's
construction (proved in the ancestor reduction `R3` as `bose_sidon`): a prime power `q` carries
a Sidon set of size `q` inside `{1, …, q^2 - 1}`. If `q ≤ 2m` is a prime power with
`q ≥ 2m - (2m)^δ' / 2`, then monotonicity of `h` gives `q ≤ h((2m)^2)`, and since
`(2m)^δ' ≤ 2 m^δ'` for `δ' ≤ 1`, this yields `2m - m^δ ≤ h((2m)^2)`. Exponents `δ > 1` are
reduced to `δ' = 1` because `m^1 ≤ m^δ` for `m ≥ 1`.

This leaves two hypotheses:
- `H1`: short-interval prime powers in the Baker–Harman–Pintz band `21/40 < δ ≤ 1`: eventually
  every `n` has a prime power `q ∈ [n - n^δ / 2, n]`. This no longer mentions Sidon sets at all;
  it follows from the Baker–Harman–Pintz theorem on primes in `[x - x^0.525, x]`.
- `H2`: the lower sign at doubled squares for the remaining exponents `0 < δ ≤ 21/40`, which is
  the genuinely open part (beyond the reach of known prime-gap results).
-/

namespace OMA.R_Erdos30_erdos_30_R3_H1_R2_H2_R1

open Filter

/-- Short-interval prime powers in the Baker–Harman–Pintz band: for `21/40 < δ ≤ 1`, eventually
every `n` has a prime power `q` with `n - n^δ / 2 ≤ q ≤ n`. -/
def H1 : Prop :=
  ∀ δ : ℝ, (21 : ℝ) / 40 < δ → δ ≤ 1 → ∃ K : ℕ, ∀ n : ℕ, K ≤ n →
    ∃ q : ℕ, IsPrimePow q ∧ q ≤ n ∧ (n : ℝ) - (n : ℝ) ^ δ / 2 ≤ (q : ℝ)

/-- The lower sign at doubled squares below the Baker–Harman–Pintz exponent: for
`0 < δ ≤ 21/40`, eventually `2m - m^δ ≤ h((2m)^2)`. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ (21 : ℝ) / 40 → ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
    (2 * m : ℝ) - (m : ℝ) ^ δ ≤ (Erdos30.h ((2 * m) ^ 2) : ℝ)

/-- A prime power `q ≤ n` gives `q ≤ h(n^2)` by Bose's construction and monotonicity. -/
lemma primePow_le_h_sq {q n : ℕ} (hq : IsPrimePow q) (hqn : q ≤ n) :
    q ≤ Erdos30.h (n ^ 2) := by
  refine (OMA.R_Erdos30_erdos_30_R3.bose_sidon hq).trans ?_
  apply OMA.R_Erdos30_erdos_30_R3.h_mono
  exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_left hqn 2)

/-- The transfer: a prime-power gap statement at exponent `δ' ≤ 1` gives the lower sign at
every exponent `δ ≥ δ'`. -/
lemma lower_of_primePow_gap {δ δ' : ℝ} (hδ'1 : δ' ≤ 1) (hδ'δ : δ' ≤ δ)
    (hgap : ∃ K : ℕ, ∀ n : ℕ, K ≤ n →
      ∃ q : ℕ, IsPrimePow q ∧ q ≤ n ∧ (n : ℝ) - (n : ℝ) ^ δ' / 2 ≤ (q : ℝ)) :
    ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
      (2 * m : ℝ) - (m : ℝ) ^ δ ≤ (Erdos30.h ((2 * m) ^ 2) : ℝ) := by
  obtain ⟨K, hK⟩ := hgap
  refine ⟨K + 1, fun m hm => ?_⟩
  obtain ⟨q, hq, hqn, hlo⟩ := hK (2 * m) (by omega)
  have hqh : (q : ℝ) ≤ (Erdos30.h ((2 * m) ^ 2) : ℝ) := by
    exact_mod_cast primePow_le_h_sq hq hqn
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
  have hcast : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
  rw [hcast] at hlo
  have hsplit : (2 * (m : ℝ)) ^ δ' = (2 : ℝ) ^ δ' * (m : ℝ) ^ δ' :=
    Real.mul_rpow (by norm_num) hm0
  have h2 : (2 : ℝ) ^ δ' ≤ 2 := by
    calc (2 : ℝ) ^ δ' ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hδ'1
      _ = 2 := Real.rpow_one 2
  have hmono : (m : ℝ) ^ δ' ≤ (m : ℝ) ^ δ :=
    Real.rpow_le_rpow_of_exponent_le hm1 hδ'δ
  have hnn : (0 : ℝ) ≤ (m : ℝ) ^ δ' := Real.rpow_nonneg hm0 _
  have hbound : (2 * (m : ℝ)) ^ δ' / 2 ≤ (m : ℝ) ^ δ := by
    rw [hsplit]
    have : (2 : ℝ) ^ δ' * (m : ℝ) ^ δ' ≤ 2 * (m : ℝ) ^ δ' :=
      mul_le_mul_of_nonneg_right h2 hnn
    linarith
  linarith

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R3_H1_R2.H2 := by
  intro h1 h2 δ hδ
  by_cases hsmall : δ ≤ (21 : ℝ) / 40
  · exact h2 δ hδ hsmall
  · push Not at hsmall
    have hmin1 : min δ 1 ≤ 1 := min_le_right _ _
    have hminδ : min δ 1 ≤ δ := min_le_left _ _
    have hband : (21 : ℝ) / 40 < min δ 1 := lt_min hsmall (by norm_num)
    exact lower_of_primePow_gap hmin1 hminδ (h1 (min δ 1) hband hmin1)

end OMA.R_Erdos30_erdos_30_R3_H1_R2_H2_R1
