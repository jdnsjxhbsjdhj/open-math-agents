import FormalConjectures.ErdosProblems.«1050»

-- Reduction Erdos1050.erdos_1050.variants.transcendental.R3 of Erdős Problem 1050, variant [Er88c] (open).
-- Credit: @Ethant35

/-!
# Simultaneous dyadic returns of powers

Author: Ethan

A degree d certificate does not depend on a candidate polynomial or a height bound.
Its entries involve only rational arithmetic. The shifts occupy at most half the
truncation length so that multiplying by the shift preserves the limiting errors.
-/

namespace OMA.R_Erdos1050_erdos_1050_variants_transcendental_R3

open Finset Filter Polynomial
open scoped Topology

/-- Truncating after 2N terms leaves a geometric tail, uniformly for all sufficiently
large N once the shift is fixed. -/
def H1 : Prop :=
  ∀ t : ℤ, t ≠ 0 → (∀ n : ℕ, 1 ≤ n → t ≠ -(2 : ℤ) ^ n) →
    let x : ℝ := ∑' n : ℕ, 1 / ((2 : ℝ) ^ (n + 1) + (t : ℝ))
    let A (N : ℕ) : ℚ := ∑ n ∈ range (2 * N), 1 / ((2 : ℚ) ^ (n + 1) + (t : ℚ))
    ∀ᶠ N : ℕ in atTop, |x - (A N : ℝ)| ≤ 2 / ((2 : ℝ) ^ N) ^ 2

/-- A simultaneous approximation test entirely on finite rational sums. For each
degree the same dyadic shift must work for every power through that degree.
The normalized signed errors approach the last coordinate vector. -/
def H2 : Prop :=
  ∀ t : ℤ, t ≠ 0 → (∀ n : ℕ, 1 ≤ n → t ≠ -(2 : ℤ) ^ n) →
    ∀ d : ℕ, 0 < d → ∀ k : ℕ, ∃ N ≥ k, ∃ m ≤ N, ∃ z : ℕ → ℤ,
      let a : ℚ := ∑ n ∈ range (2 * N), 1 / ((2 : ℚ) ^ (n + 1) + (t : ℚ))
      ∀ i ≤ d,
        |((k : ℚ) + 1) * ((2 : ℚ) ^ m * a ^ i - z i) - (if i = d then 1 else 0)| ≤
          1 / ((k : ℚ) + 1)

/-- A convergent sequence of multiples of growing integers is eventually zero. -/
lemma integer_limit {z : ℕ → ℤ} {L : ℝ}
    (h : Tendsto (fun k : ℕ => ((k : ℝ) + 1) * (z k : ℝ)) atTop (𝓝 L)) : L = 0 := by
  have hsmall := h.abs.eventually_lt_const (show |L| < |L| + 1 by linarith)
  have hlarge : ∀ᶠ k : ℕ in atTop, |L| + 1 ≤ (k : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have heq : (fun k : ℕ => ((k : ℝ) + 1) * (z k : ℝ)) =ᶠ[atTop] fun _ => 0 := by
    filter_upwards [hsmall, hlarge] with k hk hK
    by_cases hz : z k = 0
    · simp [hz]
    have h1 : (1 : ℝ) ≤ |(z k : ℝ)| := by exact_mod_cast Int.one_le_abs hz
    rw [abs_mul, abs_of_pos (show 0 < (k : ℝ) + 1 by positivity)] at hk
    nlinarith [show 0 ≤ (k : ℝ) by positivity]
  exact tendsto_nhds_unique (h.congr' heq) tendsto_const_nhds

/-- One family of simultaneous returns eliminates all relations of a fixed degree.
The integer combination dictated by a polynomial would converge to its leading
coefficient while taking values in (k+1) times the integers. -/
lemma transcendental_of_returns (x : ℝ)
    (h : ∀ d : ℕ, 0 < d → ∃ (m : ℕ → ℕ) (z : ℕ → ℕ → ℤ),
      ∀ i ≤ d, Tendsto
        (fun k : ℕ => ((k : ℝ) + 1) * ((2 : ℝ) ^ m k * x ^ i - z k i))
        atTop (𝓝 (if i = d then 1 else 0))) : Transcendental ℚ x := by
  intro ha
  obtain ⟨P, hP, hx⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).2 ha
  have hdeg : 0 < P.natDegree := by
    by_contra! hz
    have hc := P.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hz)
    rw [hc, aeval_C] at hx
    have h0 : P.coeff 0 = 0 := by simpa using hx
    exact hP (by rw [hc, h0, map_zero])
  obtain ⟨m, z, hz⟩ := h P.natDegree hdeg
  let I := range (P.natDegree + 1)
  let f (i k : ℕ) : ℝ := (P.coeff i : ℝ) *
    (((k : ℝ) + 1) * ((2 : ℝ) ^ m k * x ^ i - z k i))
  have hf : Tendsto (fun k => ∑ i ∈ I, f i k) atTop (𝓝 (P.leadingCoeff : ℝ)) := by
    have hlim : Tendsto (fun k => ∑ i ∈ I, f i k) atTop
        (𝓝 (∑ i ∈ I, (P.coeff i : ℝ) * (if i = P.natDegree then 1 else 0))) := by
      apply tendsto_finsetSum
      intro i hi
      exact tendsto_const_nhds.mul (hz i (Nat.le_of_lt_succ (mem_range.1 hi)))
    simpa [I, mul_ite, coeff_natDegree] using hlim
  have hp : ∑ i ∈ I, (P.coeff i : ℝ) * x ^ i = 0 := by
    rw [aeval_eq_sum_range] at hx
    simpa [I, zsmul_eq_mul] using hx
  let w (k : ℕ) : ℤ := -(∑ i ∈ I, P.coeff i * z k i)
  have heq (k : ℕ) : (∑ i ∈ I, f i k) = ((k : ℝ) + 1) * (w k : ℝ) := by
    calc
      _ = ((k : ℝ) + 1) * ((2 : ℝ) ^ m k * (∑ i ∈ I, (P.coeff i : ℝ) * x ^ i) -
            ∑ i ∈ I, (P.coeff i : ℝ) * z k i) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
        apply sum_congr rfl
        intro i _
        unfold f
        ring
      _ = _ := by simp [hp, w]
  have hzero : (P.leadingCoeff : ℝ) = 0 := integer_limit (z := w) (hf.congr (fun k => heq k))
  exact (leadingCoeff_ne_zero.mpr hP) (by exact_mod_cast hzero)

/-- The spare half of the truncation absorbs both the dyadic shift and the
normalizing factor. -/
lemma small_error {x : ℝ} {A : ℕ → ℚ} {N m : ℕ → ℕ}
    (hA : ∀ᶠ n : ℕ in atTop, |x - (A n : ℝ)| ≤ 2 / ((2 : ℝ) ^ n) ^ 2)
    (hN : ∀ k, k ≤ N k) (hm : ∀ k, m k ≤ N k) :
    Tendsto (fun k : ℕ => (((k : ℝ) + 1) * (2 : ℝ) ^ m k) * (x - A (N k)))
      atTop (𝓝 0) := by
  have hN' : Tendsto N atTop atTop := tendsto_atTop_mono hN tendsto_id
  have hgeo : Tendsto (fun k : ℕ => 2 * (((k : ℝ) + 1) / 2 ^ k)) atTop (𝓝 0) := by
    have hu := tendsto_pow_const_div_const_pow_of_one_lt 1 (show (1 : ℝ) < 2 by norm_num)
    have hv := tendsto_pow_const_div_const_pow_of_one_lt 0 (show (1 : ℝ) < 2 by norm_num)
    simpa only [pow_one, pow_zero, ← add_div, add_zero, mul_zero] using
      (hu.add hv).const_mul (2 : ℝ)
  apply (tendsto_zero_iff_abs_tendsto_zero _).2
  refine squeeze_zero' (Eventually.of_forall fun k => abs_nonneg _) ?_ hgeo
  filter_upwards [hN'.eventually hA] with k hk
  simp only [Function.comp_apply]
  rw [abs_mul, abs_of_pos (show 0 < ((k : ℝ) + 1) * (2 : ℝ) ^ m k by positivity)]
  calc
    _ ≤ (((k : ℝ) + 1) * (2 : ℝ) ^ N k) * (2 / ((2 : ℝ) ^ N k) ^ 2) := by
      gcongr
      · norm_num
      · exact hm k
    _ = 2 * (((k : ℝ) + 1) / 2 ^ N k) := by field_simp
    _ ≤ 2 * (((k : ℝ) + 1) / 2 ^ k) := by
      gcongr
      · norm_num
      · exact hN k

lemma error_powers {x : ℝ} {u a : ℕ → ℝ} (hu : ∀ k, 1 ≤ u k)
    (h : Tendsto (fun k => u k * (x - a k)) atTop (𝓝 0)) (i : ℕ) :
    Tendsto (fun k => u k * (x ^ i - a k ^ i)) atTop (𝓝 0) := by
  have ha : Tendsto a atTop (𝓝 x) := by
    apply tendsto_iff_dist_tendsto_zero.2
    refine squeeze_zero (fun _ => dist_nonneg) ?_ ((tendsto_zero_iff_abs_tendsto_zero _).1 h)
    intro k
    simp only [Real.dist_eq, Function.comp_apply, abs_mul, abs_of_nonneg
      (show 0 ≤ u k by linarith [hu k]), abs_sub_comm (a k) x]
    exact le_mul_of_one_le_left (abs_nonneg _) (hu k)
  induction i with
  | zero => simp
  | succ i ih =>
    have ht := (ih.mul_const x).add ((ha.pow i).mul h)
    rw [zero_mul, mul_zero, add_zero] at ht
    refine ht.congr (fun k => ?_)
    simp only [pow_succ]
    ring

theorem main : H1 → H2 → type_of% @Erdos1050.erdos_1050.variants.transcendental := by
  intro htail htest t ht hne
  let x : ℝ := ∑' n : ℕ, 1 / ((2 : ℝ) ^ (n + 1) + (t : ℝ))
  let A (N : ℕ) : ℚ := ∑ n ∈ range (2 * N), 1 / ((2 : ℚ) ^ (n + 1) + (t : ℚ))
  apply transcendental_of_returns x
  intro d hd
  choose N hN hrest using htest t ht hne d hd
  choose m hm hz' using hrest
  choose z hz using hz'
  refine ⟨m, z, ?_⟩
  intro i hi
  let L : ℝ := if i = d then 1 else 0
  have hlim : Tendsto (fun k : ℕ =>
      ((k : ℝ) + 1) * ((2 : ℝ) ^ m k * (A (N k) : ℝ) ^ i - z k i)) atTop (𝓝 L) := by
    apply tendsto_iff_dist_tendsto_zero.2
    have hr : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    refine squeeze_zero (fun _ => dist_nonneg) ?_ hr
    intro k
    rw [Real.dist_eq]
    have hq : |((k : ℚ) + 1) * ((2 : ℚ) ^ m k * A (N k) ^ i - z k i) -
        (if i = d then 1 else 0)| ≤ 1 / ((k : ℚ) + 1) := hz k i hi
    unfold L
    have hq' := (Rat.cast_le (K := ℝ)).2 hq
    push_cast at hq'
    simpa [apply_ite Rat.cast] using hq'
  have he : Tendsto (fun k : ℕ =>
      (((k : ℝ) + 1) * (2 : ℝ) ^ m k) * (x - (A (N k) : ℝ))) atTop (𝓝 0) :=
    small_error (x := x) (A := A) (htail t ht hne) hN hm
  have hu (k : ℕ) : 1 ≤ ((k : ℝ) + 1) * (2 : ℝ) ^ m k :=
    one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ (by norm_num))
  have hp := error_powers (a := fun k => (A (N k) : ℝ)) hu he i
  have hj := hlim.add hp
  rw [add_zero] at hj
  refine hj.congr (fun k => ?_)
  ring

end OMA.R_Erdos1050_erdos_1050_variants_transcendental_R3
