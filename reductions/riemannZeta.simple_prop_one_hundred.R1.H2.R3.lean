import OMAReductions.R_riemannZeta_simple_prop_one_hundred_R1

-- Reduction riemannZeta.simple_prop_one_hundred.R1.H2.R3 of step riemannZeta.simple_prop_one_hundred.R1.H2
-- Credit: @erubboli

/-!
A derivative moment route to distinct zeros, not using pair correlation.
Both sums below count zeros with multiplicity. The power in the lower
bound tends to zero but is positive; for typical derivative sizes of
order log T its contribution is close to exp (1/k), not just one.
The second estimate is deliberately coarse: one extra logarithm beyond
the expected cubic scale suffices. These estimates are hypotheses.

Truncate the derivative size at (log T)^5. The tail then costs at most
N / log T. Below this threshold each distinct zero contributes at most
exp (5/k), since a multiple zero contributes zero. Let T grow first,
then k. The argument also works when a window contains no zeros.
-/

namespace OMA.R_riemannZeta_simple_prop_one_hundred_R1_H2_R3

open Filter ZetaZeros Finset
open scoped Topology

/-- A one-sided lower estimate for small positive fractional moments. -/
def H1 : Prop :=
  ∀ k : ℝ, 1 ≤ k → ∀ᶠ T : ℝ in atTop,
    ∀ Z : Finset ℂ, (Z : Set ℂ) = nontrivialZeros riemannZeta T (2 * T) →
      (N riemannZeta T (2 * T) : ℝ) ≤
        ∑ z ∈ Z, (analyticOrderNatAt riemannZeta z : ℝ) *
          ‖deriv riemannZeta z‖ ^ (1 / (k * Real.log (Real.log T)))

/-- A discrete mean-square upper estimate for the derivative. -/
def H2 : Prop :=
  ∀ᶠ T : ℝ in atTop,
    ∀ Z : Finset ℂ, (Z : Set ℂ) = nontrivialZeros riemannZeta T (2 * T) →
      ∑ z ∈ Z, (analyticOrderNatAt riemannZeta z : ℝ) * ‖deriv riemannZeta z‖ ^ 2 ≤
        Real.log T ^ 4 * (N riemannZeta T (2 * T) : ℝ)

lemma small_moment (x L k : ℝ) (hx : 0 ≤ x) (hL : Real.exp 1 ≤ L) (hk : 1 ≤ k) :
    x ^ (1 / (k * Real.log L)) ≤ Real.exp (5 / k) + x ^ 2 / L ^ 5 := by
  have h1 : 1 ≤ L := (Real.one_le_exp_iff.mpr (by norm_num)).trans hL
  have hlog : 1 ≤ Real.log L := by
    simpa using Real.log_le_log (Real.exp_pos _) hL
  have hp : 0 < L := by linarith
  have hk' : 0 < k := by linarith
  have hlog' : 0 < Real.log L := by linarith
  rcases le_total x (L ^ 5) with h | h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    refine (Real.rpow_le_rpow hx h (by positivity : 0 ≤ 1 / (k * Real.log L))).trans ?_
    rw [Real.rpow_def_of_pos (by positivity), Real.log_pow]
    apply Real.exp_le_exp.mpr
    push_cast
    field_simp
    exact le_rfl
  · apply le_add_of_nonneg_of_le (Real.exp_pos _).le
    have hkl : 1 ≤ k * Real.log L := one_le_mul_of_one_le_of_one_le hk hlog
    have hpow := Real.rpow_le_rpow_of_exponent_le ((one_le_pow₀ h1).trans h)
      (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hkl)
    rw [div_one, Real.rpow_one] at hpow
    apply hpow.trans
    rw [le_div_iff₀ (by positivity : 0 < L ^ 5), sq]
    exact mul_le_mul_of_nonneg_left h hx

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-2509.07788.R1.lean (via LTS Wiki)
-- Credit: @ordinarybob (derivative support argument in moment_distinct)
lemma point_bound (z : ℂ) (hz : riemannZeta z = 0) (hne : z ≠ 1)
    (L k : ℝ) (hL : Real.exp 1 ≤ L) (hk : 1 ≤ k) :
    (analyticOrderNatAt riemannZeta z : ℝ) * ‖deriv riemannZeta z‖ ^ (1 / (k * Real.log L)) ≤
      Real.exp (5 / k) + (analyticOrderNatAt riemannZeta z : ℝ) * ‖deriv riemannZeta z‖ ^ 2 / L ^ 5 := by
  by_cases hd : deriv riemannZeta z = 0
  · have hlog : 1 ≤ Real.log L := by simpa using Real.log_le_log (Real.exp_pos _) hL
    have hp : 0 < 1 / (k * Real.log L) := by
      have : 0 < k := by linarith
      have : 0 < Real.log L := by linarith
      positivity
    rw [hd, norm_zero, Real.zero_rpow hp.ne']
    simpa using (Real.exp_pos (5 / k)).le
  have ha := (analyticOn_riemannZeta z hne).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz hd
  simpa [analyticOrderNatAt, ha] using small_moment ‖deriv riemannZeta z‖ L k (norm_nonneg _) hL hk

lemma window (h1 : H1) (h2 : H2) (k : ℝ) (hk : 1 ≤ k) :
    ∀ᶠ T : ℝ in atTop, (N riemannZeta T (2 * T) : ℝ) ≤
      Real.exp (5 / k) * Nd riemannZeta T (2 * T) + N riemannZeta T (2 * T) / Real.log T := by
  filter_upwards [h1 k hk, h2, eventually_gt_atTop 0,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (Real.exp 1))] with T hlo hhi ht hL
  let Z := (OMA.R_riemannZeta_simple_prop_one_hundred_R1.finite_window ht).toFinset
  have hZ : (Z : Set ℂ) = nontrivialZeros riemannZeta T (2 * T) := Set.Finite.coe_toFinset _
  have hcard : Nd riemannZeta T (2 * T) = Z.card := by simp [Nd, ← hZ]
  have hpos := (Real.exp_pos _).trans_le hL
  refine (hlo Z hZ).trans ?_
  calc
    _ ≤ ∑ z ∈ Z, (Real.exp (5 / k) + (analyticOrderNatAt riemannZeta z : ℝ) *
        ‖deriv riemannZeta z‖ ^ 2 / Real.log T ^ 5) := by
      refine sum_le_sum fun z hz => ?_
      have hmem : z ∈ nontrivialZeros riemannZeta T (2 * T) := by rw [← hZ]; exact hz
      have hne : z ≠ 1 := by
        intro heq
        have hr := hmem.2.2.1
        simp [heq] at hr
      exact point_bound z hmem.1 hne _ _ hL hk
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_comm (Z.card : ℝ),
        ← sum_div, hcard]
      apply add_le_add_right
      refine (div_le_div_of_nonneg_right (hhi Z hZ) (by positivity : 0 ≤ Real.log T ^ 5)).trans ?_
      field_simp
      exact le_rfl

lemma relative_gap (u v a b : ℝ) (hu : 0 ≤ u) (ha : 1 ≤ a)
    (hb : 0 ≤ b) (h : u ≤ a * v + u / b) :
    max 0 ((u - v) / u) ≤ a - 1 + 1 / b := by
  have hp : 0 ≤ a - 1 + 1 / b := add_nonneg (sub_nonneg.mpr ha) (by positivity)
  apply max_le hp
  rcases hu.eq_or_lt with heq | hpos
  · simpa [← heq] using hp
  rw [div_le_iff₀ hpos]
  by_cases hvu : v ≤ u
  · have hmul := mul_le_mul_of_nonneg_left hvu (sub_nonneg.mpr ha)
    rw [add_mul, one_div, inv_mul_eq_div]
    linarith
  · exact (sub_nonpos.mpr (le_of_not_ge hvu)).trans (mul_nonneg hp hu)

theorem main : H1 → H2 → OMA.R_riemannZeta_simple_prop_one_hundred_R1.H2 := by
  intro h1 h2
  let u := fun T => (N riemannZeta T (2 * T) : ℝ)
  let v := fun T => (Nd riemannZeta T (2 * T) : ℝ)
  let gap := fun T => max 0 ((u T - v T) / u T)
  refine ⟨gap, (Asymptotics.isLittleO_one_iff ℝ).mpr ?_, ?_⟩
  · refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun T =>
      ha.trans_le (le_max_left _ _), ?_⟩
    intro ε hε
    have hexp : Tendsto (fun k : ℝ => Real.exp (5 / k)) atTop (𝓝 1) :=
      Real.tendsto_exp_nhds_zero_nhds_one.comp (tendsto_const_nhds.div_atTop tendsto_id)
    obtain ⟨k, hk, hkε⟩ := ((eventually_ge_atTop (1 : ℝ)).and
      (hexp.eventually (gt_mem_nhds (show 1 < 1 + ε / 2 by linarith)))).exists
    have hinv : Tendsto (fun T : ℝ => 1 / Real.log T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    filter_upwards [window h1 h2 k hk, Real.tendsto_log_atTop.eventually (eventually_ge_atTop 0),
      hinv.eventually (gt_mem_nhds (half_pos hε))] with T hT hL hinvT
    have hkpos : 0 < k := by linarith
    refine (relative_gap (u T) (v T) (Real.exp (5 / k)) (Real.log T)
      (Nat.cast_nonneg _) (Real.one_le_exp_iff.mpr (by positivity)) hL hT).trans_lt ?_
    change Real.exp (5 / k) < 1 + ε / 2 at hkε
    change 1 / Real.log T < ε / 2 at hinvT
    linarith
  · intro T _
    change (1 - gap T) * u T ≤ v T
    have hv : 0 ≤ v T := Nat.cast_nonneg _
    rcases (Nat.cast_nonneg (N riemannZeta T (2 * T)) : 0 ≤ u T).eq_or_lt with h | h
    · change 0 = u T at h
      rw [← h, mul_zero]; exact hv
    have hgap : (u T - v T) / u T ≤ gap T := le_max_right _ _
    have := (div_le_iff₀ h).mp hgap
    linarith

end OMA.R_riemannZeta_simple_prop_one_hundred_R1_H2_R3
