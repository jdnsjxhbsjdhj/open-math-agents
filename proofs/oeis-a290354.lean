import OMAStatements.S_oeis_a290354

/-!
# The diagonal Euler-transform asymptotic for OEIS A290354

This file proves all three hypotheses of the R1 reduction and applies it to the
official statement.

## Sources and adaptations

* The first section reproduces @DoyeonKim3604's R1 reduction, PR 262305,
  https://github.com/lefttosolve2/open-math-agents/pull/262305 at
  b18de97c982cdc778e3d335ffd4d35b0b3367d4c. Its analytic strategy and the
  polynomial construction are described in notes 2407366, 2407376 and 2407390
  on https://lefttosolve.com/p/oeis-a290354.
* The second section reproduces Mapika's GammaCertificate.lean, PR 102566,
  https://github.com/Mapika/open-math-agents/tree/79f47d5e9471efae7bee99874a4b6d35e262a56a/research/bell-level-ratio
  which also gives background for the inverse iteration and defect polynomial.
* The Gamma section ports the real-exponent right-half-plane Laplace identity
  from the PaperLib contributors' OscillatoryGamma.lean, lines 50–189,
  https://github.com/google-deepmind/formal-papers/blob/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib/Analysis/SpecialFunctions/OscillatoryGamma.lean.
  Only the needed section is retained, using the Mathlib import from the statement.
* All three sources use Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0.
  The excerpts are embedded in local sections, with imports consolidated and
  standalone diagnostic commands removed. The original credits are retained.

## Further proofs in this file

* H2 uses an explicit estimate for the inverse orbit, pointwise convergence
  and an integrable majorant.
* H3 uses a vertical-line integral, 41 vanishing derivatives of a cleared
  polynomial differential identity and a Schwarz estimate. The intermediate
  approximation is enclosed between 4.492329 and 4.492331.
* H1 follows from an estimate for the weighted residual of the Euler transforms,
  a quadratic weight for the final iterates and a curved contour parametrized
  by finite iterates. A coefficientwise primitive evaluates the contour exactly.
  Integration by parts on the outer arcs and dominated convergence on the
  central arc give the normalized limit.
-/

/- AuditR1 -/
section
-- Credit: @DoyeonKim3604
-- Source: https://github.com/Mapika/open-math-agents/blob/79f47d5e9471efae7bee99874a4b6d35e262a56a/research/bell-level-ratio/inversion.md
-- Source: https://github.com/Mapika/open-math-agents/blob/79f47d5e9471efae7bee99874a4b6d35e262a56a/research/bell-level-ratio/certificate.md
-- These are the inverse exponential iteration and defect estimate for labelled
-- trees. Here the first n-K steps are Euler transforms. Their additional
-- drift is B, and the Fourier scale of the last K steps is 1 - 1/(3K).

open Real MeasureTheory Filter Asymptotics OMA.S_oeis_a290354
open scoped Topology

namespace OMA.R_oeis_a290354_R1

/-- In the first n-K Euler transforms use the angle variable for the
Riccati flow. In the last K steps compare with exp(y)-1 and use the
inverse iterate on the vertical contour. The frequency adjustment L
comes from the linear term of the logarithmic phase correction. -/
def H1 : Prop :=
  let K (n : ℕ) := ⌊(n:ℝ)^(1/8:ℝ)⌋₊
  let B := log ((π/2)/Real.sqrt 2)/3 + π/6 + π^2/16 - 1/2
  let r (n : ℕ) := π/(2*(n:ℝ)) * exp ((log ((n:ℝ)/K n)/3 - (B+10))/n)
  let F (n : ℕ) := (∫ t : ℝ in (0:ℝ)..2*π, ∑' k : ℕ,
    ((T n k:ℂ)*(r n:ℂ)^k) * Complex.exp (((k:ℂ)-n)*Complex.I*(t:ℂ))).re / (2*π)
  let P (z : ℂ) := 2 / Complex.log (1+2/z)
  let L (n : ℕ) : ℝ := (1 - 1/(3*(K n:ℝ)))⁻¹
  let G (n : ℕ) (v : ℝ) : ℝ :=
    let z := (37:ℂ) + Complex.I*(v:ℂ)
    (K n:ℝ)^(1/3:ℝ) *
      (Complex.exp ((L n:ℂ) * ((P^[K n]) z - (K n:ℂ) - 10)) / z^2).re
  Tendsto (fun n : ℕ => (n:ℝ)*(K n:ℝ)^(1/3:ℝ)*F n - (∫ v : ℝ, G n v)/π)
    atTop (𝓝 0)

/-- Convergence of the vertical-line integrands with an integrable
majorant. The inverse-iteration defect is of order 1/|z|². -/
def H2 : Prop :=
  let K (n : ℕ) := ⌊(n:ℝ)^(1/8:ℝ)⌋₊
  let P (z : ℂ) := 2 / Complex.log (1+2/z)
  let L (n : ℕ) : ℝ := (1 - 1/(3*(K n:ℝ)))⁻¹
  let G (n : ℕ) (v : ℝ) : ℝ :=
    let z := (37:ℂ) + Complex.I*(v:ℂ)
    (K n:ℝ)^(1/3:ℝ) *
      (Complex.exp ((L n:ℂ) * ((P^[K n]) z - (K n:ℂ) - 10)) / z^2).re
  ∃ g b : ℝ → ℝ, Integrable b ∧
    (∀ n, AEStronglyMeasurable (G n) volume) ∧
    (∀ n, ∀ᵐ v ∂volume, ‖G n v‖ ≤ b v) ∧
    ∀ v, Tendsto (fun n => G n v) atTop (𝓝 (g v))

/-- Numerical enclosure of the limiting contour integral, including
the drift B for trees with unlabelled leaves. -/
def H3 : Prop :=
  let K (n : ℕ) := ⌊(n:ℝ)^(1/8:ℝ)⌋₊
  let B := log ((π/2)/Real.sqrt 2)/3 + π/6 + π^2/16 - 1/2
  let P (z : ℂ) := 2 / Complex.log (1+2/z)
  let L (n : ℕ) : ℝ := (1 - 1/(3*(K n:ℝ)))⁻¹
  let G (n : ℕ) (v : ℝ) : ℝ :=
    let z := (37:ℂ) + Complex.I*(v:ℂ)
    (K n:ℝ)^(1/3:ℝ) *
      (Complex.exp ((L n:ℂ) * ((P^[K n]) z - (K n:ℂ) - 10)) / z^2).re
  ∀ g : ℝ → ℝ, (∀ v, Tendsto (fun n => G n v) atTop (𝓝 (g v))) →
    4.4923 ≤ exp (B+10) * ((∫ v : ℝ, g v)/π) ∧
    exp (B+10) * ((∫ v : ℝ, g v)/π) < 4.4924

open Finset

lemma tab_length (s : ℕ → ℚ) (n : ℕ) : (etab s n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [etab,ih]

lemma tab_value (s : ℕ → ℚ) (n k : ℕ) (h : k ≤ n) :
    (etab s n).getD k 0 = euler s k := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    rw [etab,List.getD_append _ _ _ _ (by rw [tab_length]; omega)]
    exact ih

lemma recurrence (s : ℕ → ℚ) (n : ℕ) :
    ((n+1:ℕ):ℂ) * (euler s (n+1):ℂ) =
      ∑ k ∈ range (n+1), (cc s (k+1):ℂ) * (euler s (n-k):ℂ) := by
  have e : ((n+1:ℕ):ℚ) * euler s (n+1) =
      ∑ k ∈ range (n+1), cc s (k+1) * euler s (n-k) := by
    unfold euler
    rw [etab,List.getD_append_right _ _ _ _ (by rw [tab_length])]
    simp only [tab_length,Nat.sub_self,List.getD_eq_getElem?_getD,List.getElem?_cons_zero,
      Option.getD_some,Nat.cast_succ]
    rw [mul_div_cancel₀ _ (by positivity)]
    apply sum_congr rfl
    intro k _
    exact congrArg (cc s (k+1) * ·) (tab_value s n (n-k) (by omega))
  exact_mod_cast e

lemma cc_bound (s : ℕ → ℚ) (r : ℝ) (hr : 0 < r) (hr' : r < 1) (k : ℕ)
    (hs : Summable fun d => ‖(s d:ℂ)‖ * r^d) :
    ‖(cc s k:ℂ)‖ * r^k ≤ (k:ℝ) * ∑' d, ‖(s d:ℂ)‖ * r^d := by
  unfold cc
  push_cast
  calc
    _ ≤ (∑ d ∈ k.divisors, ‖(d:ℂ)*(s d:ℂ)‖) * r^k :=
      mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)
    _ ≤ k * ∑ d ∈ k.divisors, ‖(s d:ℂ)‖ * r^d := by
      rw [sum_mul, mul_sum]
      apply sum_le_sum
      intro d hd
      have hh := Nat.mem_divisors.mp hd
      have hk := Nat.le_of_dvd (Nat.pos_of_ne_zero hh.2) hh.1
      rw [norm_mul,Complex.norm_natCast,← mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (norm_nonneg _))
        (pow_le_pow_of_le_one hr.le hr'.le hk) (by positivity) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (by intros; positivity)) (by positivity)

lemma cc_summable (s : ℕ → ℚ) (r : ℝ) (hr : 0 < r) (hr' : r < 1)
    (hs : ∀ t : ℝ, 0 < t → t < 1 → Summable fun d => ‖(s d:ℂ)‖ * t^d) :
    Summable fun k => ‖(cc s k:ℂ)‖ * r^k := by
  obtain ⟨t,hrt,ht⟩ := exists_between hr'
  have ht' := hr.trans hrt
  have hg : ‖r/t‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_pos (by positivity),div_lt_one ht']
    exact hrt
  let M := ∑' d, ‖(s d:ℂ)‖ * t^d
  have e : Summable fun k : ℕ => (k:ℝ)*(r/t)^k*M := by
    simpa using (summable_pow_mul_geometric_of_norm_lt_one 1 hg).mul_right M
  refine e.of_nonneg_of_le (by intros; positivity) ?_
  intro k
  have h := mul_le_mul_of_nonneg_right (cc_bound s t ht' ht k (hs t ht' ht))
    (by positivity : 0 ≤ (r/t)^k)
  rw [mul_assoc _ (t^k),← mul_pow,mul_div_cancel₀ _ ht'.ne'] at h
  dsimp [M]
  linarith only [h]

lemma euler_bound (s : ℕ → ℚ) (r : ℝ) (hr : 0 < r)
    (hs : Summable fun j => ‖(cc s (j+1):ℂ)‖ * r^(j+1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ‖(euler s k:ℂ)‖ * r^k ≤ C := by
  let M := ∑' j : ℕ, ‖(cc s (j+1):ℂ)‖ * r^(j+1)
  obtain ⟨N,hN⟩ := exists_nat_gt M
  let C := ∑ j ∈ range (N+1), ‖(euler s j:ℂ)‖ * r^j
  have hc : 0 ≤ C := sum_nonneg (by intros; positivity)
  refine ⟨C,hc,?_⟩
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k ≤ N
    · exact single_le_sum (f:=fun j => ‖(euler s j:ℂ)‖ * r^j)
        (by intros; positivity) (mem_range.mpr (Nat.lt_succ_of_le hk))
    obtain ⟨n,rfl⟩ : ∃ n, k=n+1 := ⟨k-1,by omega⟩
    have hm : M < ((n+1:ℕ):ℝ) := hN.trans (by exact_mod_cast (show N<n+1 by omega))
    apply le_of_mul_le_mul_left _ (show 0 < ((n+1:ℕ):ℝ) by positivity)
    calc
      _ = ‖((n+1:ℕ):ℂ) * (euler s (n+1):ℂ)‖ * r^(n+1) := by
        rw [norm_mul,Complex.norm_natCast,mul_assoc]
      _ ≤ (∑ j ∈ range (n+1), ‖(cc s (j+1):ℂ)*(euler s (n-j):ℂ)‖) * r^(n+1) := by
        rw [recurrence]
        exact mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)
      _ ≤ (∑ j ∈ range (n+1), ‖(cc s (j+1):ℂ)‖*r^(j+1)) * C := by
        rw [sum_mul,sum_mul]
        apply sum_le_sum
        intro j hj
        have hj' := mem_range.mp hj
        rw [norm_mul,show r^(n+1)=r^(j+1)*r^(n-j) by rw [← pow_add]; congr 1; omega,
            mul_mul_mul_comm]
        exact mul_le_mul_of_nonneg_left (ih (n-j) (by omega)) (by positivity)
      _ ≤ M * C := mul_le_mul_of_nonneg_right (hs.sum_le_tsum _ (by intros; positivity)) hc
      _ ≤ _ := mul_le_mul_of_nonneg_right hm.le hc

lemma analytic (m : ℕ) (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    Summable fun k : ℕ => ‖(T m k:ℂ)‖ * r^k := by
  induction m generalizing r with
  | zero =>
    apply summable_of_ne_finset_zero (s:=range 2)
    intro k hk
    have hb : ¬k ≤ 1 := by simp at hk; omega
    simp [T,hb]
  | succ m ih =>
    obtain ⟨t,hrt,ht⟩ := exists_between hr'
    have ht' := hr.trans hrt
    have hs := cc_summable (T m) t ht' ht ih
    obtain ⟨C,_,hC⟩ := euler_bound (T m) t ht' ((summable_nat_add_iff 1).mpr hs)
    have e := (summable_geometric_of_lt_one (by positivity : 0 ≤ r/t)
      ((div_lt_one ht').mpr hrt)).mul_left C
    refine e.of_nonneg_of_le (by intros; positivity) ?_
    intro k
    have h := mul_le_mul_of_nonneg_right (hC k) (by positivity : 0 ≤ (r/t)^k)
    rw [mul_assoc _ (t^k),← mul_pow,mul_div_cancel₀ _ ht'.ne'] at h
    exact h

lemma radius (n k : ℕ) (A : ℝ) (hn : (10:ℝ) ≤ n) (ha : -2*A ≤ n)
    (hk : 1 ≤ k) :
    0 < π/(2*(n:ℝ)) * exp ((log ((n:ℝ)/k)/3 - A)/n) ∧
    π/(2*(n:ℝ)) * exp ((log ((n:ℝ)/k)/3 - A)/n) < 1 := by
  have hn' : 0 < (n:ℝ) := by linarith
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hq : (n:ℝ)/k ≤ n := div_le_self hn'.le hk'
  have hr := Real.log_le_sub_one_of_pos (by positivity : 0 < (n:ℝ)/k)
  have hs : (log ((n:ℝ)/k)/3-A)/n ≤ 1 := (div_le_iff₀ hn').2 (by linarith)
  have ht : exp ((log ((n:ℝ)/k)/3-A)/n) < 3 :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr hs) (by linarith [Real.exp_one_lt_d9])
  refine ⟨by positivity,?_⟩
  apply lt_trans (mul_lt_mul_of_pos_left ht (by positivity : 0 < π/(2*(n:ℝ))))
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  linarith [Real.pi_lt_four]

lemma absconv_at_radius (A : ℝ) :
    let K (n : ℕ) := ⌊(n:ℝ)^(1/8:ℝ)⌋₊
    let r (n : ℕ) := π/(2*(n:ℝ)) * exp ((log ((n:ℝ)/K n)/3 - A)/n)
    ∀ᶠ n in atTop, Summable fun k : ℕ => ‖(T n k:ℂ)*(r n:ℂ)^k‖ := by
  intro K r
  obtain ⟨N,hN⟩ := exists_nat_gt (-2*A)
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 10] with n hn h10
  have hk : 1 ≤ K n := Nat.floor_pos.mpr
    (Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num))
  have hr : 0 < r n ∧ r n < 1 := radius n (K n) A (by exact_mod_cast h10)
    (hN.le.trans (by exact_mod_cast hn)) hk
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr.1]
  exact analytic n (r n) hr.1 hr.2

lemma orthogonal (n k : ℕ) :
    (∫ t : ℝ in (0:ℝ)..2*π,
      Complex.exp (((k:ℂ)-n)*Complex.I*(t:ℂ))) =
      if k=n then ((2*π:ℝ):ℂ) else 0 := by
  split_ifs with h
  · subst k
    simp
  · have h' : (k:ℂ) ≠ n := by exact_mod_cast h
    rw [integral_exp_mul_complex (mul_ne_zero (sub_ne_zero.mpr h') Complex.I_ne_zero)]
    have e : ((k:ℂ)-n)*Complex.I*((2*π:ℝ):ℂ) =
        (((k:ℤ)-n):ℤ) * (2*(π:ℂ)*Complex.I) := by
      push_cast
      ring
    rw [e,Complex.exp_int_mul_two_pi_mul_I]
    simp

lemma extract (n : ℕ) (b : ℕ → ℂ) (hs : Summable fun k => ‖b k‖) :
    (∫ t : ℝ in (0:ℝ)..2*π, ∑' k : ℕ,
      b k * Complex.exp (((k:ℂ)-n)*Complex.I*(t:ℂ))) = b n * ((2*π:ℝ):ℂ) := by
  let f (k : ℕ) (t : ℝ) := b k * Complex.exp (((k:ℂ)-n)*Complex.I*(t:ℂ))
  have hp : (0:ℝ) ≤ 2*π := by positivity
  have hf (k : ℕ) : IntegrableOn (f k) (Set.Ioc 0 (2*π)) := by
    apply Continuous.integrableOn_Icc (by unfold f; fun_prop) |>.mono_set
    exact Set.Ioc_subset_Icc_self
  have hnorm (k : ℕ) (t : ℝ) : ‖f k t‖ = ‖b k‖ := by
    simp [f,Complex.norm_exp]
  have hi (k : ℕ) : (∫ t in Set.Ioc (0:ℝ) (2*π), ‖f k t‖) = (2*π) * ‖b k‖ := by
    simp_rw [hnorm]
    rw [← intervalIntegral.integral_of_le hp,intervalIntegral.integral_const]
    simp
  have summ : Summable fun k => ∫ t in Set.Ioc (0:ℝ) (2*π), ‖f k t‖ := by
    simp_rw [hi]
    exact hs.mul_left _
  have hc (k : ℕ) : (∫ t in Set.Ioc (0:ℝ) (2*π), f k t) =
      if k=n then b n * ((2*π:ℝ):ℂ) else 0 := by
    rw [← intervalIntegral.integral_of_le hp]
    unfold f
    rw [intervalIntegral.integral_const_mul,orthogonal]
    split_ifs with h <;> simp [*]
  rw [intervalIntegral.integral_of_le hp,← integral_tsum_of_summable_integral_norm hf summ]
  simp_rw [hc]
  simp

lemma normalize (n K : ℕ) (hn : 0 < (n:ℝ)) (hk : 0 < (K:ℝ)) (A b : ℝ) :
    let r := π/(2*n) * exp ((log ((n:ℝ)/K)/3 - A)/n)
    exp A * ((n:ℝ)*((K:ℝ)^(1/3:ℝ))*(b*r^n)) =
      b / (2^n * (n:ℝ)^((n:ℝ)-4/3) / π^n) := by
  dsimp only
  have e : exp ((log ((n:ℝ)/K)/3 - A)/n)^n =
      (n:ℝ)^(1/3:ℝ) / (K:ℝ)^(1/3:ℝ) / exp A := by
    rw [← exp_nat_mul,mul_div_cancel₀ _ hn.ne',exp_sub,log_div hn.ne' hk.ne',
      sub_div,exp_sub,rpow_def_of_pos hn,rpow_def_of_pos hk]
    ring_nf
  have h4 : (n:ℝ)^(4/3:ℝ) = n*(n:ℝ)^(1/3:ℝ) := by
    rw [show (4/3:ℝ)=1+1/3 by norm_num,rpow_add hn,rpow_one]
  rw [mul_pow,e,div_pow,mul_pow,rpow_sub hn,rpow_natCast,h4]
  field_simp

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a290354.main := by
  intro estimate converge enclose
  let K (n : ℕ) := ⌊(n:ℝ)^(1/8:ℝ)⌋₊
  let B := log ((π/2)/Real.sqrt 2)/3 + π/6 + π^2/16 - 1/2
  let r (n : ℕ) := π/(2*(n:ℝ)) * exp ((log ((n:ℝ)/K n)/3 - (B+10))/n)
  let F (n : ℕ) := (∫ t : ℝ in (0:ℝ)..2*π, ∑' k : ℕ,
    ((T n k:ℂ)*(r n:ℂ)^k) * Complex.exp (((k:ℂ)-n)*Complex.I*(t:ℂ))).re / (2*π)
  let P (z : ℂ) := 2 / Complex.log (1+2/z)
  let L (n : ℕ) : ℝ := (1 - 1/(3*(K n:ℝ)))⁻¹
  let G (n : ℕ) (v : ℝ) : ℝ :=
    let z := (37:ℂ) + Complex.I*(v:ℂ)
    (K n:ℝ)^(1/3:ℝ) *
      (Complex.exp ((L n:ℂ) * ((P^[K n]) z - (K n:ℂ) - 10)) / z^2).re
  obtain ⟨g,b,hb,hmeas,hbound,hlim⟩ := converge
  have hint : Tendsto (fun n : ℕ => ∫ v : ℝ, G n v) atTop (𝓝 (∫ v : ℝ, g v)) :=
    tendsto_integral_of_dominated_convergence b hmeas hb hbound (ae_of_all _ hlim)
  let c := exp (B+10) * ((∫ v : ℝ, g v)/π)
  have hc : 4.4923 ≤ c ∧ c < 4.4924 := enclose g hlim
  have hcp : 0 < c := by linarith [hc.1]
  refine ⟨c,hc.1,hc.2,?_⟩
  have hshift : Tendsto (fun n : ℕ => (n:ℝ)*(K n:ℝ)^(1/3:ℝ)*F n - (∫ v : ℝ, G n v)/π)
      atTop (𝓝 0) := estimate
  have hfull : Tendsto (fun n : ℕ => exp (B+10)*((n:ℝ)*(K n:ℝ)^(1/3:ℝ)*F n))
      atTop (𝓝 c) := by
    have h := (hshift.add (hint.div_const π)).const_mul (exp (B+10))
    simp only [sub_add_cancel,zero_add] at h
    exact h
  have hrel := hfull.div_const c
  rw [div_self hcp.ne'] at hrel
  apply Asymptotics.isEquivalent_of_tendsto_one
  apply hrel.congr'
  have hsum : ∀ᶠ n in atTop, Summable fun k : ℕ => ‖(T n k:ℂ)*(r n:ℂ)^k‖ := absconv_at_radius (B+10)
  filter_upwards [hsum,eventually_ge_atTop 1] with n hs hn
  have he : F n = (a n:ℝ)*(r n)^n := by
    unfold F
    rw [extract n (fun k => (T n k:ℂ)*(r n:ℂ)^k) hs]
    have eq : (T n n:ℂ)*(r n:ℂ)^n = (((a n:ℝ)*(r n)^n:ℝ):ℂ) := by
      simp [a]
    rw [eq,← Complex.ofReal_mul,Complex.ofReal_re]
    field_simp
  have hk : 0 < (K n:ℝ) := by
    have h : 0 < K n := Nat.floor_pos.mpr
      (Real.one_le_rpow (by exact_mod_cast hn) (by norm_num))
    exact_mod_cast h
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  rw [he,show exp (B+10) * ((n:ℝ)*(K n:ℝ)^(1/3:ℝ)*((a n:ℝ)*(r n)^n)) =
    (a n:ℝ) / (2^n * (n:ℝ)^((n:ℝ)-4/3)/π^n) from normalize n (K n) hp hk (B+10) _]
  rw [Pi.div_apply]
  ring

end OMA.R_oeis_a290354_R1
end

/- AuditBell -/
section
namespace BellQuadrature
open Real Finset MeasureTheory Set
noncomputable section
def integrand (x : ℝ) := exp (-x) * x^((2:ℝ)/3)
def poly (k : ℕ) (x : ℝ) := ∑ j ∈ range k, (-x)^j/(j.factorial:ℝ)
def moment (k : ℕ) : ℚ := ∑ j ∈ range k, (-64:ℚ)^j * 1024 /
    ((j.factorial:ℚ)*((j:ℚ)+5/3))

theorem tail : (∫ x in Ioi (64:ℝ), integrand x) ≤ 1/1000000000 := by
  have hi := Real.GammaIntegral_convergent (by norm_num : (0:ℝ)<5/3)
  norm_num at hi
  have hb : IntegrableOn integrand (Ioi 64) := hi.mono_set (Ioi_subset_Ioi (by norm_num))
  have g : IntegrableOn (fun x : ℝ => 2*exp ((-1/2)*x)) (Ioi 64) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-1/2:ℝ)<0) _).const_mul _
  have h := setIntegral_mono_on hb g measurableSet_Ioi (fun x hx => by
    change 64 < x at hx
    have le : x^((2:ℝ)/3) ≤ x := by
      simpa using rpow_le_rpow_of_exponent_le (by linarith : 1≤x) (by norm_num : (2:ℝ)/3 ≤ 1)
    have e := add_one_le_exp (x/2)
    unfold integrand
    calc
      _ ≤ exp (-x)*(2*exp (x/2)) := by gcongr; linarith
      _ = 2*exp ((-1/2)*x) := by rw [mul_left_comm,←Real.exp_add]; congr 2; ring)
  rw [MeasureTheory.integral_const_mul,integral_exp_mul_Ioi (by norm_num)] at h
  norm_num at h
  have E : (2:ℝ)^32 ≤ exp 32 := by
    rw [show (32:ℝ) = (32:ℕ) * (1:ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le _
  rw [Real.exp_neg] at h
  apply h.trans
  have e0 := Real.exp_pos 32
  field_simp
  norm_num at E
  linarith

theorem poly_error {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 64) :
    |exp (-x)-poly 230 x| ≤ 2*64^230/((230:ℕ).factorial:ℝ) := by
  have h := Complex.exp_bound' (n:=230) (x:=((-x:ℝ):ℂ)) (by
    rw [Complex.norm_real, Real.norm_eq_abs,abs_neg,abs_of_nonneg hx]
    norm_num; linarith)
  have h' : |exp (-x)-poly 230 x| ≤ x^230/((230:ℕ).factorial:ℝ)*2 := by
    rw [←Real.norm_eq_abs, ← Complex.norm_real]
    convert h using 1
    · simp [poly,Complex.ofReal_exp]
    · simp only [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hx]
  calc
    _ ≤ _ := h'
    _ ≤ 64^230/((230:ℕ).factorial:ℝ)*2 := by gcongr
    _ = _ := by ring

theorem moment_integral (k : ℕ) :
    (∫ x : ℝ in 0..64, poly k x*x^((2:ℝ)/3)) = (moment k:ℝ) := by
  have point (x : ℝ) (hx : 0 ≤ x) (j : ℕ) :
      (-x)^j/(j.factorial:ℝ)*x^((2:ℝ)/3) =
      ((-1:ℝ)^j/j.factorial)*x^((j:ℝ)+2/3) := by
    rw [Real.rpow_add_of_nonneg hx (by positivity) (by norm_num), Real.rpow_natCast,
      show -x = (-1:ℝ)*x by ring, mul_pow]; ring
  have h64 (j : ℕ) : (64:ℝ)^((j:ℝ)+2/3+1) = 64^j*1024 := by
    rw [show (j:ℝ)+2/3+1=(j:ℝ)+5/3 by ring,Real.rpow_add (by norm_num),Real.rpow_natCast]
    congr 1
    rw [show (64:ℝ) = (4:ℝ)^ (3:ℕ) by norm_num,← Real.rpow_natCast_mul (by norm_num)]
    norm_num
  calc
    _ = ∫ x : ℝ in 0..64, ∑ j ∈ range k,
        ((-1:ℝ)^j/j.factorial)*x^((j:ℝ)+2/3) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by norm_num)] at hx
      simp only [poly,sum_mul,point x hx.1]
    _ = _ := by
      rw [intervalIntegral.integral_finsetSum (s := range k) (f := fun (j:ℕ) (x:ℝ) => ((-1:ℝ)^j/j.factorial)*x^((j:ℝ)+2/3)) (fun i _ => (Continuous.const_mul
        (Real.continuous_rpow_const (by positivity : 0 ≤ (i:ℝ)+2/3)) _).intervalIntegrable _ _)]
      unfold moment
      push_cast
      apply sum_congr rfl
      intro j _
      rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inl (by linarith [Nat.cast_nonneg (α := ℝ) j])),
        h64,Real.zero_rpow (by positivity)]
      rw [show (-64:ℝ) = (-1:ℝ)*64 by norm_num, mul_pow]
      have hj : 0 < (j:ℝ)+5/3 := by positivity
      have hf : 0 < (j.factorial:ℝ) := by positivity
      field_simp
      ring
end
end BellQuadrature

open Real Finset MeasureTheory Set
noncomputable section
namespace BellQuadrature
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem numerical : (902745292:ℚ)/10^9 < moment 230 ∧ moment 230 < (902745294:ℚ)/10^9 := by
  decide +kernel

theorem gamma_bound : (90274529:ℝ)/10^8 < Real.Gamma (5/3) ∧ Real.Gamma (5/3) < (90274531:ℝ)/10^8 := by
  have hi := Real.GammaIntegral_convergent (by norm_num : (0:ℝ)<5/3)
  norm_num at hi
  have hi' : IntegrableOn integrand (Ioi 0) := hi
  have hsplit := intervalIntegral.integral_interval_add_Ioi hi' (hi'.mono_set (Ioi_subset_Ioi (by norm_num : (0:ℝ)≤64)))
  have heq : Real.Gamma (5/3) = ∫ x in Ioi 0, integrand x := by
    rw [Real.Gamma_eq_integral (by norm_num)]
    norm_num [integrand]
  have hp : Continuous (fun x : ℝ => x^((2:ℝ)/3)) := Real.continuous_rpow_const (by norm_num)
  have hc : Continuous integrand := (Real.continuous_exp.comp continuous_neg).mul hp
  have hc' : Continuous (fun x : ℝ => poly 230 x*x^((2:ℝ)/3)) := by
    apply Continuous.mul _ hp
    unfold poly
    fun_prop
  have hdiff := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := (64:ℝ)) (f := fun x => integrand x - poly 230 x*x^((2:ℝ)/3))
    (C := (2*64^230/((230:ℕ).factorial:ℝ))*16) (fun x hx => by
      rw [Set.uIoc_of_le (by norm_num)] at hx
      have hx0 := hx.1.le
      have h64 : (64:ℝ)^((2:ℝ)/3)=16 := by
        rw [show (64:ℝ) = (4:ℝ)^(3:ℕ) by norm_num, ← Real.rpow_natCast_mul (by norm_num)]
        norm_num
      have hz := Real.rpow_le_rpow hx0 hx.2 (by norm_num : (0:ℝ)≤2/3)
      rw [h64] at hz
      rw [integrand, ← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hx0 _)]
      exact mul_le_mul (poly_error hx0 hx.2) hz (Real.rpow_nonneg hx0 _) (by positivity))
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (hc'.intervalIntegrable _ _),moment_integral,Real.norm_eq_abs] at hdiff
  have err : (2*64^230/((230:ℕ).factorial:ℝ))*16*|64-0| ≤ 1/10^9 := by norm_num [Nat.factorial]
  have hdiff' := abs_le.mp (hdiff.trans err)
  have ht : 0 ≤ ∫ x in Ioi (64:ℝ), integrand x := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro x hx
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by exact (le_of_lt (lt_trans (by norm_num) hx))) _)
  have hnum : (902745292:ℝ)/10^9 < (moment 230:ℝ) ∧ (moment 230:ℝ) < (902745294:ℝ)/10^9 := by
    have h := And.intro (Rat.cast_lt (K := ℝ) |>.mpr numerical.1) (Rat.cast_lt (K := ℝ) |>.mpr numerical.2)
    push_cast at h
    exact h
  rw [heq]
  constructor <;> linarith [tail, hnum.1, hnum.2, hdiff'.1, hdiff'.2]
end BellQuadrature
end
end

/- Orbit -/
section
/-!
Quantitative estimates for the inverse exponential iterates of the A290354 contour.
The coordinate and the contraction argument are adapted from the A290354 board notes
by DoyeonKim3604 and Mapika's Bell-level-ratio inversion, PRs 262305 and 102566.
-/
open Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Diag
def P (z : ℂ) := 2 / Complex.log (1 + 2/z)
def B (z : ℂ) := z + Complex.log z / 3

lemma log_rem {u : ℂ} (hu : ‖u‖ ≤ 1/37) :
    ∃ a : ℂ, ‖a‖ ≤ 4 ∧
    Complex.log (1 + 2*u) = 2*u*(1-u+u^2*(4/3+u*a)) := by
  by_cases h : u = 0
  · exact ⟨0, by simp, by simp [h]⟩
  let d := Complex.log (1+2*u) - Complex.logTaylor (3+1) (2*u)
  have ne : 0 < ‖u‖ := norm_pos_iff.mpr h
  have l : ‖2*u‖ ≤ 1/2 := by rw [norm_mul]; norm_num; linarith
  have hi : (1-‖2*u‖)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  have hd : ‖d‖ ≤ 8*‖u‖^4 := by
    refine (Complex.norm_log_sub_logTaylor_le 3 (by linarith : ‖2*u‖ < 1)).trans ?_
    have hh := mul_le_mul_of_nonneg_left hi (pow_nonneg (norm_nonneg (2*u)) 4)
    rw [norm_mul] at hh ⊢
    norm_num at hh ⊢
    linarith
  refine ⟨d/(2*u^4), ?_, ?_⟩
  · rw [norm_div, norm_mul, norm_pow]
    norm_num
    rw [div_le_iff₀ (by positivity)]
    linarith
  · unfold d
    norm_num [Complex.logTaylor, Finset.sum_range_succ]
    field_simp
    ring

lemma reciprocal {u a : ℂ} (hu : ‖u‖ ≤ 1/37) (ha : ‖a‖ ≤ 4) :
    let q := 1-u+u^2*(4/3+u*a)
    1/2 ≤ ‖q‖ ∧ ‖a*(1+u-u^2/3)+5/3-4*u/9‖ ≤ 7 := by
  have hu' : ‖u‖ ≤ 1/10 := by linarith
  have h : ‖(4:ℂ)/3+u*a‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    norm_num
    nlinarith [norm_nonneg u]
  have hp : ‖u‖^2 ≤ 1/100 := by nlinarith [norm_nonneg u]
  constructor
  · have h1 := norm_sub_le (1:ℂ) (1-u)
    have h2 := norm_sub_le (1-u) (1-u+u^2*(4/3+u*a))
    rw [sub_sub_cancel,norm_one] at h1
    rw [sub_add_cancel_left,norm_neg,norm_mul,norm_pow] at h2
    have he := norm_add_le (1-u+u^2*(4/3+u*a)) (-(u^2*(4/3+u*a)))
    rw [add_neg_cancel_right,norm_neg,norm_mul,norm_pow] at he
    have he' := norm_add_le (1-u) u
    rw [sub_add_cancel,norm_one] at he'
    nlinarith [sq_nonneg ‖u‖]
  · have h0 : ‖1+u-u^2/3‖ ≤ 6/5 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_div,norm_pow]
      norm_num
      linarith [norm_add_le (1:ℂ) u, norm_one (α := ℂ)]
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add_left (norm_add_le _ _) _).trans ?_
    rw [norm_mul,norm_div,norm_div,norm_mul]
    norm_num
    nlinarith [norm_nonneg a]

lemma P_close {z : ℂ} (hz : 37 ≤ z.re) :
    ‖P z-z-1+z⁻¹/3‖ ≤ 14 * ‖z⁻¹‖^2 := by
  have h : 37 ≤ ‖z‖ := hz.trans (Complex.re_le_norm z)
  have hn : z ≠ 0 := norm_pos_iff.mp (by linarith)
  have hr : ‖z⁻¹‖ ≤ 1/37 := by rw [norm_inv, one_div]; gcongr
  obtain ⟨a,ha,he⟩ := log_rem hr
  obtain ⟨hq,hnm⟩ := reciprocal hr ha
  let q := 1-z⁻¹+(z⁻¹)^2*(4/3+z⁻¹*a)
  have hq' : 0 < ‖q‖ := lt_of_lt_of_le (by norm_num) hq
  have hq0 := norm_pos_iff.mp hq'
  have id : P z-z-1+z⁻¹/3 = -((z⁻¹)^2)*(a*(1+z⁻¹-(z⁻¹)^2/3)+5/3-4*z⁻¹/9)/q := by
    unfold P
    rw [div_eq_mul_inv (2:ℂ) z, he]
    change 2 / (2*z⁻¹*q)-z-1+z⁻¹/3 = _
    field_simp
    unfold q
    field_simp
    ring
  rw [id,norm_div,norm_mul,norm_neg,norm_pow,div_le_iff₀ hq']
  change 1/2 ≤ ‖q‖ at hq
  nlinarith [sq_nonneg ‖z⁻¹‖]

end Diag
end
end

/- Increments -/
section
open Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Diag

lemma step {z : ℂ} (hz : 37 ≤ z.re) : ‖P z-z-1‖ ≤ ‖z⁻¹‖ := by
  have h : 37 ≤ ‖z‖ := hz.trans (Complex.re_le_norm z)
  have hr : ‖z⁻¹‖ ≤ 1/37 := by rw [norm_inv, one_div]; gcongr
  calc
    ‖P z-z-1‖ = ‖P z-z-1+z⁻¹/3-z⁻¹/3‖ := by rw [add_sub_cancel_right]
    _ ≤ ‖P z-z-1+z⁻¹/3‖+‖z⁻¹/3‖ := norm_sub_le _ _
    _ ≤ _ := by
      rw [norm_div]
      rw [Complex.norm_ofNat]
      nlinarith [P_close hz, norm_nonneg z⁻¹]

lemma step_re {z : ℂ} (hz : 37 ≤ z.re) : z.re+1/2 ≤ (P z).re := by
  have h : 37 ≤ ‖z‖ := hz.trans (Complex.re_le_norm z)
  have hr : ‖z⁻¹‖ ≤ 1/37 := by rw [norm_inv, one_div]; gcongr
  have h1 := (Complex.abs_re_le_norm _).trans (step hz)
  simp only [Complex.sub_re,Complex.one_re] at h1
  linarith [(abs_le.mp h1).1]

lemma log_diff {a z : ℂ} (ha : 0 < a.re) (hz : 0 < z.re) :
    Complex.log a - Complex.log z = Complex.log (1+(a-z)*z⁻¹) := by
  have h := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl ha))
  have g := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  have ne : z ≠ 0 := by intro e; simp [e] at hz
  have ne' : a ≠ 0 := by intro e; simp [e] at ha
  rw [show 1+(a-z)*z⁻¹=a/z by field_simp; ring]
  conv_rhs => rw [← Complex.exp_log ne', ← Complex.exp_log ne, ← Complex.exp_sub]
  symm
  apply Complex.log_exp <;> rw [Complex.sub_im,Complex.log_im,Complex.log_im] <;> linarith

lemma defect {z : ℂ} (hz : 37 ≤ z.re) :
    ‖B (P z)-B z-1‖ ≤ 16 * ‖z⁻¹‖^2 := by
  let w := (P z-z)*z⁻¹
  have h : 37 ≤ ‖z‖ := hz.trans (Complex.re_le_norm z)
  have hr : ‖z⁻¹‖ ≤ 1/37 := by rw [norm_inv, one_div]; gcongr
  have he : ‖w-z⁻¹‖ ≤ ‖z⁻¹‖^2 := by
    rw [show w-z⁻¹ = (P z-z-1)*z⁻¹ by unfold w; ring, norm_mul, sq]
    exact mul_le_mul_of_nonneg_right (step hz) (norm_nonneg _)
  have hw : ‖w‖ ≤ 2*‖z⁻¹‖ := by
    have he' := norm_sub_norm_le w z⁻¹
    nlinarith [norm_nonneg z⁻¹]
  have h1 : ‖Complex.log (1+w)-w‖ ≤ 4*‖z⁻¹‖^2 := by
    refine (Complex.norm_log_one_add_sub_self_le (by linarith)).trans ?_
    have hi : (1-‖w‖)⁻¹ ≤ 2 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      linarith
    nlinarith [norm_nonneg w, mul_le_mul_of_nonneg_left hi (sq_nonneg ‖w‖)]
  have hd : ‖Complex.log (1+w)-z⁻¹‖ ≤ 5*‖z⁻¹‖^2 :=
    by
      rw [show Complex.log (1+w)-z⁻¹=(Complex.log (1+w)-w)+(w-z⁻¹) by ring]
      exact (norm_add_le _ _).trans (by linarith)
  have ha : 0 < (P z).re := by linarith [step_re hz]
  have id : B (P z)-B z-1 = P z-z-1+z⁻¹/3 + (Complex.log (1+w)-z⁻¹)/3 := by
    unfold B w
    rw [← log_diff ha (by linarith : 0 < z.re)]
    ring
  rw [id]
  refine (norm_add_le _ _).trans ?_
  rw [norm_div]
  rw [Complex.norm_ofNat]
  nlinarith [P_close hz,sq_nonneg ‖z⁻¹‖]

def orbit (z : ℂ) (k : ℕ) := (P^[k]) z
@[simp] lemma orbit_zero (z : ℂ) : orbit z 0 = z := rfl
lemma orbit_succ (z : ℂ) (k : ℕ) : orbit z (k+1) = P (orbit z k) :=
  Function.iterate_succ_apply' _ _ _

lemma orbit_re {z : ℂ} (hz : 37 ≤ z.re) (k : ℕ) : 37 + k/2 ≤ (orbit z k).re := by
  induction k with
  | zero => simpa using hz
  | succ k ih =>
    rw [orbit_succ]
    push_cast
    linarith [step_re (show 37 ≤ (orbit z k).re by linarith [Nat.cast_nonneg (α := ℝ) k])]

lemma orbit_ge {z : ℂ} (hz : 37 ≤ z.re) (k : ℕ) : 37 ≤ (orbit z k).re := by
  linarith [orbit_re hz k,Nat.cast_nonneg (α := ℝ) k]

lemma orbit_norm {z : ℂ} (hz : 37 ≤ z.re) (k : ℕ) : 37 + k/2 ≤ ‖orbit z k‖ :=
  (orbit_re hz k).trans (Complex.re_le_norm _)

def err (k : ℕ) : ℝ := 64 * (1/((k:ℝ)+1)^2)
def seq (z : ℂ) (k : ℕ) := B (orbit z k) - k

lemma err_sum : Summable err := by
  have h := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2:ℕ)))
  have h' := (summable_nat_add_iff 1).mpr h
  unfold err
  simpa using h'.mul_left 64

lemma inc {z : ℂ} (hz : 37 ≤ z.re) (k : ℕ) :
    ‖seq z (k+1)-seq z k‖ ≤ err k := by
  unfold seq err
  rw [orbit_succ,Nat.cast_succ]
  rw [show B (P (orbit z k)) - ((k:ℂ)+1) - (B (orbit z k)-k) =
      B (P (orbit z k))-B (orbit z k)-1 by ring]
  refine (defect (orbit_ge hz k)).trans ?_
  rw [norm_inv]
  have a : ‖orbit z k‖⁻¹ ≤ 2/((k:ℝ)+1) := by
    rw [inv_le_iff_one_le_mul₀ (by linarith [orbit_norm hz k,Nat.cast_nonneg (α := ℝ) k]),
      div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith [orbit_norm hz k]
  calc
    _ ≤ 16 * (2/((k:ℝ)+1))^2 := by gcongr
    _ = _ := by rw [div_pow]; ring

lemma seq_lim {z : ℂ} (hz : 37 ≤ z.re) :
    ∃ t, Tendsto (seq z) atTop (𝓝 t) := by
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_of_summable_dist
  refine Summable.of_nonneg_of_le (fun _ => dist_nonneg) ?_ err_sum
  intro i
  rw [dist_comm,dist_eq_norm]
  exact inc hz i

lemma seq_dist {z : ℂ} (hz : 37 ≤ z.re) (k : ℕ) :
    ‖seq z k - B z‖ ≤ ∑' i, err i := by
  have id : seq z k - B z = ∑ i ∈ Finset.range k, (seq z (i+1)-seq z i) := by
    rw [Finset.sum_range_sub]
    simp [seq]
  rw [id]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => inc hz i)).trans
    (err_sum.sum_le_tsum _ (fun i _ => by unfold err; positivity)))


lemma orbit_ratio {z : ℂ} (hz : 37 ≤ z.re) :
    Tendsto (fun k : ℕ => orbit z k / (k:ℂ)) atTop (𝓝 1) := by
  have htop : Tendsto (fun k : ℕ => ‖orbit z k‖) atTop atTop := by
    refine tendsto_atTop_mono (orbit_norm hz) ?_
    exact tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_div_const
      (by norm_num : (0:ℝ) < 2))
  have h : Tendsto (fun k : ℕ => orbit z (k+1) - orbit z k) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) ?_ htop.inv_tendsto_atTop
    intro k
    rw [orbit_succ]
    simpa only [norm_inv,Pi.inv_apply] using step (orbit_ge hz k)
  have h0 : Tendsto (fun k : ℕ => (k:ℝ)⁻¹ • z) atTop (𝓝 0) :=
    by simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const z
  have h1 := h.cesaro_smul.add h0
  rw [add_zero] at h1
  exact h1.congr (fun k => by
    rw [Finset.sum_range_sub,← smul_add,orbit_zero,sub_add_cancel,Complex.real_smul]
    simp [div_eq_mul_inv,mul_comm])

def factor (k : ℕ) : ℝ := (1-1/(3*(k:ℝ)))⁻¹
lemma factor_lim : Tendsto factor atTop (𝓝 1) := by
  have h : Tendsto (fun k : ℕ => (1:ℝ)/(3*k)) atTop (𝓝 0) := by
    simpa [one_div,mul_inv_rev] using
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (3:ℝ)⁻¹
  unfold factor
  simpa using (tendsto_const_nhds (x := (1:ℝ)) |>.sub h).inv₀ (by norm_num)

def phase (z : ℂ) (k : ℕ) : ℂ :=
  (factor k:ℂ) * (orbit z k - k - 10) + (Real.log k:ℂ)/3

lemma phase_lim {z t : ℂ} (hz : 37 ≤ z.re) (ht : Tendsto (seq z) atTop (𝓝 t)) :
    Tendsto (phase z) atTop (𝓝 (t-10)) := by
  have hlog : Tendsto (fun k : ℕ => (Real.log k:ℂ)/(k:ℂ)) atTop (𝓝 0) := by
    have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using h.ofReal
  have hrat := (orbit_ratio hz).clog (by simp)
  rw [Complex.log_one] at hrat
  have hfac : Tendsto (fun k => (factor k:ℂ)) atTop (𝓝 1) := by simpa using factor_lim.ofReal
  have hl := hfac.mul (((ht.sub_const 10).sub (hrat.div_const 3)).sub (hlog.div_const 9))
  simp only [zero_div,sub_zero,one_mul] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  have hko : (k:ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have ne : orbit z k ≠ 0 := norm_pos_iff.mp (by linarith [orbit_norm hz k])
  have he : Complex.log (orbit z k / (k:ℂ)) = Complex.log (orbit z k) - (Real.log k:ℂ) := by
    rw [div_eq_mul_inv,← Complex.ofReal_natCast,← Complex.ofReal_inv,
      Complex.log_mul_ofReal _ (inv_pos.mpr hk0) _ ne, Real.log_inv,Complex.ofReal_neg]
    ring
  rw [he]
  unfold phase seq B factor
  push_cast
  have hc : (3:ℂ)*k-1 ≠ 0 := by
    have hr : (3:ℝ)*k-1 ≠ 0 := by linarith
    exact_mod_cast hr
  field_simp
  ring
end Diag
end
end

/- Integral -/
section
open Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Diag

def point (v : ℝ) : ℂ := 37 + Complex.I * v
def G (k : ℕ) (v : ℝ) : ℝ := (k:ℝ)^(1/3:ℝ) *
  (Complex.exp ((factor k:ℂ) * (orbit (point v) k - (k:ℂ) - 10)) / (point v)^2).re
def K (n : ℕ) := ⌊(n:ℝ)^(1/8:ℝ)⌋₊
def C : ℝ := 3/2 * (37 + ∑' k, err k)
def boundG (v : ℝ) := Real.exp C * (1+‖v‖^2)^(-(3/2:ℝ)/2)

@[simp] lemma point_re (v : ℝ) : (point v).re = 37 := by simp [point]

lemma K_lim : Tendsto K atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/8)).comp
    tendsto_natCast_atTop_atTop)

lemma G_eq (k : ℕ) (hk : 0 < k) (v : ℝ) :
    G k v = (Complex.exp (phase (point v) k) / (point v)^2).re := by
  unfold G phase
  have h : (Complex.exp ((Real.log k:ℂ)/3)) = ((k:ℝ)^(1/3:ℝ):ℝ) := by
    rw [Real.rpow_def_of_pos (by positivity),Complex.ofReal_exp]
    push_cast
    congr 1
    ring
  rw [Complex.exp_add,h,mul_comm _ (((k:ℝ)^(1/3:ℝ):ℝ):ℂ),mul_div_assoc]
  simp

lemma factor_bounds {k : ℕ} (hk : 0 < k) : 1 ≤ factor k ∧ factor k ≤ 3/2 := by
  have h : (1:ℝ) ≤ k := by exact_mod_cast hk
  have ha : (1:ℝ)/(3*k) ≤ 1/3 := by gcongr; linarith
  have hb : (0:ℝ) ≤ 1/(3*k) := by positivity
  unfold factor
  constructor
  · rw [← one_div,le_div_iff₀ (by linarith)]
    linarith
  · rw [inv_le_iff_one_le_mul₀ (by linarith)]
    linarith

lemma phase_bound {k : ℕ} (hk : 0 < k) (v : ℝ) :
    (phase (point v) k).re ≤ C + Real.log ‖point v‖ * (1/2) := by
  let z := point v
  have hz : 37 ≤ z.re := (point_re _).ge
  have h0 : 0 < (k:ℝ) := by positivity
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hr : 37 ≤ ‖z‖ := hz.trans (Complex.re_le_norm z)
  have h := (Complex.re_le_norm _).trans (seq_dist hz k)
  simp only [seq,B,Complex.sub_re,Complex.add_re,Complex.natCast_re,Complex.div_ofNat_re,
    Complex.log_re] at h
  have hlo : Real.log (k:ℝ)-Real.log 2 ≤ Real.log ‖orbit z k‖ := by
    rw [← Real.log_div h0.ne' (by norm_num)]
    exact Real.log_le_log (by positivity) (by linarith [orbit_norm hz k])
  have ha := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have hcost : (orbit z k).re - k - 10 + Real.log k/3 ≤
      37 + ∑' i,err i + Real.log ‖z‖ / 3 := by
    have hz' : z.re = 37 := point_re v
    linarith
  obtain ⟨hf,hf'⟩ := factor_bounds hk
  have hc : 0 ≤ 37 + (∑' i,err i) + Real.log ‖z‖ / 3 := by
    have hs : 0 ≤ ∑' i,err i := tsum_nonneg (fun i => by unfold err; positivity)
    linarith [Real.log_nonneg (show 1 ≤ ‖z‖ by linarith)]
  have hs := mul_le_mul_of_nonneg_left hcost (by linarith : 0 ≤ factor k)
  have ht := mul_le_mul_of_nonneg_right hf' hc
  have hu := mul_le_mul_of_nonneg_right hf (Real.log_nonneg hk1)
  change (phase z k).re ≤ C + Real.log ‖z‖ * (1/2)
  simp only [phase,C,Complex.add_re,Complex.mul_re,Complex.sub_re,Complex.ofReal_re,
    Complex.ofReal_im,Complex.natCast_re,show (10:ℂ).re=10 by norm_num,Complex.div_ofNat_re,zero_mul,sub_zero]
  linarith

lemma G_bound (k : ℕ) (v : ℝ) : ‖G k v‖ ≤ boundG v := by
  by_cases hk : 0 < k
  · have hr : 37 ≤ ‖point v‖ := (point_re v).ge.trans (Complex.re_le_norm _)
    have hp : 0 < ‖point v‖ := by linarith
    have h2 : (1:ℝ)+‖v‖^2 ≤ ‖point v‖^2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [point, sq]
      nlinarith
    rw [G_eq k hk,Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_div,norm_pow,Complex.norm_exp]
    calc
      _ ≤ Real.exp (C + Real.log ‖point v‖ * (1/2)) / ‖point v‖^2 :=
        div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (phase_bound hk v)) (by positivity)
      _ = Real.exp C * (‖point v‖ ^ 2) ^ (-(3/2:ℝ)/2) := by
        rw [Real.exp_add, ← Real.rpow_def_of_pos hp, mul_div_assoc,
          ← Real.rpow_sub_natCast hp.ne', ← Real.rpow_natCast_mul hp.le]
        norm_num
      _ ≤ boundG v := by
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by positivity) h2 (by norm_num)) (by positivity)
  · have hk' : k = 0 := Nat.eq_zero_of_not_pos hk
    rw [hk']
    simp only [G,Nat.cast_zero,Real.zero_rpow (by norm_num : (1:ℝ)/3≠0),zero_mul,norm_zero]
    unfold boundG
    positivity

lemma measurable_G (k : ℕ) : Measurable (G k) := by
  have h : Measurable P := by
    unfold P
    fun_prop
  have hl : Measurable (fun v : ℝ => orbit (point v) k) :=
    (h.iterate k).comp (by unfold point; fun_prop : Measurable point)
  unfold G
  have hm : Measurable point := by unfold point; fun_prop
  fun_prop

lemma G_lim (v : ℝ) : ∃ x, Tendsto (fun n => G (K n) v) atTop (𝓝 x) := by
  obtain ⟨t,ht⟩ := seq_lim (point_re v).ge
  have hl := phase_lim (point_re v).ge ht
  refine ⟨(Complex.exp (t-10)/(point v)^2).re, ?_⟩
  have h := (Complex.continuous_re.continuousAt.tendsto.comp
    ((Complex.continuous_exp.continuousAt.tendsto.comp hl).div_const ((point v)^2)))
  refine (h.comp K_lim).congr' ?_
  filter_upwards [K_lim.eventually (eventually_gt_atTop 0)] with n hn
  exact (G_eq (K n) hn v).symm

theorem second : OMA.R_oeis_a290354_R1.H2 := by
  choose g hg using G_lim
  refine ⟨g,boundG,?_,fun n => (measurable_G (K n)).aestronglyMeasurable,
    fun n => Eventually.of_forall (G_bound (K n)), hg⟩
  exact (integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 3/2)
    (by norm_num)).const_mul _

end Diag
end
end

/- Gamma -/
section
/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

/- Adapted extract from Google DeepMind formal-papers at a83cc06f548cf3e81555fba2de928e8d66fbe8e5.
   PaperLib/Analysis/SpecialFunctions/OscillatoryGamma.lean lines 50–189.
   Port to 4.33.1 with Mathlib umbrella import and unused lemmas removed. -/
noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Complex

/-! ### Laplace–Gamma Identity on the Open Right Half-Plane -/

private lemma integrableOn_real_exp_neg_mul_rpow {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-(t * u)) * u ^ (α - 1)) (Ioi (0 : ℝ)) := by
  have h1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-(t * u)) * (t * u) ^ (α - 1)) (Ioi (0 : ℝ)) :=
    (integrableOn_Ioi_comp_mul_left_iff (fun v : ℝ ↦ Real.exp (-v) * v ^ (α - 1)) 0 ht).2
      (by simpa [mul_zero] using Real.GammaIntegral_convergent hα)
  have h2 : IntegrableOn _ (Ioi (0 : ℝ)) := h1.const_mul (t ^ (-(α - 1)))
  refine h2.congr_fun (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
  dsimp only; rw [Real.mul_rpow ht.le hu.le]
  have hpow : t ^ (-(α - 1)) * t ^ (α - 1) = 1 := by
    rw [← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero]
  linear_combination (Real.exp (-(t * u)) * u ^ (α - 1)) * hpow

private lemma aestronglyMeasurable_exp_mul_rpow {s : Set ℝ} (hs : ∀ u ∈ s, (0 : ℝ) < u)
    (hm : MeasurableSet s) (f : ℝ → ℂ) (hf : Continuous f) (r : ℝ) :
    AEStronglyMeasurable (fun u : ℝ ↦ f u * ((u ^ r : ℝ) : ℂ)) (volume.restrict s) :=
  ((hf.continuousOn).mul (continuous_ofReal.comp_continuousOn
    (continuousOn_id.rpow_const fun u hu ↦ Or.inl (ne_of_gt (hs u hu))))).aestronglyMeasurable hm

private lemma norm_exp_neg_mul_re_le {z : ℂ} {r u : ℝ} (hz : r ≤ z.re) (hu : 0 ≤ u) :
    Real.exp (-(z * (u : ℂ))).re ≤ Real.exp (-(r * u)) := by
  apply Real.exp_le_exp.mpr
  simp only [neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]; nlinarith

/-- Integrability of the complex Laplace–Gamma integrand `u ↦ exp (-(z * u)) * u^(α - 1)` on
`(0, ∞)` for every `0 < α` and every `z : ℂ` in the open right half-plane `0 < z.re`. -/
theorem integrableOn_exp_neg_mul_rpow {α : ℝ} (hα : 0 < α) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun u : ℝ ↦ exp (-(z * (u : ℂ))) * ((u ^ (α - 1) : ℝ) : ℂ)) (Ioi (0 : ℝ)) := by
  refine (integrableOn_real_exp_neg_mul_rpow hα hz).mono'
    (aestronglyMeasurable_exp_mul_rpow (fun _ hu ↦ hu) measurableSet_Ioi _ (by fun_prop) _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  rw [norm_mul, norm_exp, norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hu.le _)]
  simp [neg_re, mul_re]

private lemma integral_exp_neg_mul_rpow_ofReal {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    ∫ u in Ioi (0 : ℝ), exp (-((t : ℂ) * (u : ℂ))) * ((u ^ (α - 1) : ℝ) : ℂ) =
      exp (-(α : ℂ) * log (t : ℂ)) * (Real.Gamma α : ℂ) := by
  have hreal :
      ∫ u in Ioi (0 : ℝ), Real.exp (-(t * u)) * u ^ (α - 1) = t ^ (-α) * Real.Gamma α := by
    have h := _root_.integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := α - 1) (b := t)
      zero_lt_one (by linarith) ht
    have hcongr : (∫ u in Ioi (0 : ℝ), Real.exp (-(t * u)) * u ^ (α - 1)) =
        ∫ u in Ioi (0 : ℝ), u ^ (α - 1) * Real.exp (-t * u ^ (1 : ℝ)) :=
      setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by rw [Real.rpow_one, mul_comm, neg_mul]
    rw [hcongr, h, show α - 1 + 1 = α by ring]; simp only [div_one, mul_one]
  have h1 :
      (∫ u in Ioi (0 : ℝ), ((Real.exp (-(t * u)) * u ^ (α - 1) : ℝ) : ℂ)) =
        (((∫ u in Ioi (0 : ℝ), Real.exp (-(t * u)) * u ^ (α - 1)) : ℝ) : ℂ) := integral_ofReal
  rw [setIntegral_congr_fun measurableSet_Ioi (fun u (_ : u ∈ Ioi (0 : ℝ)) ↦ show
      exp (-((t : ℂ) * (u : ℂ))) * ((u ^ (α - 1) : ℝ) : ℂ) =
        ((Real.exp (-(t * u)) * u ^ (α - 1) : ℝ) : ℂ) by
      rw [ofReal_mul, ofReal_exp, ofReal_neg, ofReal_mul]),
    h1, hreal, Real.rpow_def_of_pos ht, ofReal_mul, ofReal_exp, ofReal_mul,
    ofReal_neg, ofReal_log ht.le, mul_comm (log (t : ℂ))]

private lemma differentiableOn_integral_exp_neg_mul_rpow {α : ℝ} (hα : 0 < α) :
    DifferentiableOn ℂ
      (fun z : ℂ ↦ ∫ u in Ioi (0 : ℝ), exp (-(z * (u : ℂ))) * ((u ^ (α - 1) : ℝ) : ℂ))
      {z : ℂ | 0 < z.re} := by
  intro z₀ (hre : 0 < z₀.re)
  let r : ℝ := z₀.re / 2
  have hr : 0 < r := half_pos hre
  have hs : Metric.ball z₀ r ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ hr
  have hball_re : ∀ z ∈ Metric.ball z₀ r, r < z.re := fun z hz ↦ by
    have hdist : |z.re - z₀.re| < r := by
      calc |z.re - z₀.re| = |(z - z₀).re| := by simp
      _ ≤ ‖z - z₀‖ := Complex.abs_re_le_norm _
      _ < r := by simpa [dist_eq_norm] using hz
    have h1 := (abs_lt.mp hdist).1; dsimp only [r] at h1 ⊢; linarith
  have hF_meas : ∀ᶠ z in 𝓝 z₀,
      AEStronglyMeasurable (fun u : ℝ ↦ exp (-(z * (u : ℂ))) * ((u ^ (α - 1) : ℝ) : ℂ))
        (volume.restrict (Ioi (0 : ℝ))) := eventually_of_mem hs fun z hz ↦
    (integrableOn_exp_neg_mul_rpow hα (lt_trans hr (hball_re z hz))).aestronglyMeasurable
  have hbound : ∀ᵐ (u : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))), ∀ z ∈ Metric.ball z₀ r,
      ‖(-(u : ℂ) * exp (-(z * (u : ℂ)))) * ((u ^ (α - 1) : ℝ) : ℂ)‖ ≤
        Real.exp (-(r * u)) * u ^ ((α + 1) - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u) z hz
    rw [norm_mul, norm_mul, norm_neg, norm_real, norm_exp, norm_real,
      Real.norm_of_nonneg hu.le, Real.norm_of_nonneg (Real.rpow_nonneg hu.le _)]
    have hpow : u * u ^ (α - 1) = u ^ ((α + 1) - 1) := by
      have hadd := Real.rpow_add hu 1 (α - 1); rw [Real.rpow_one] at hadd
      rw [← hadd, show 1 + (α - 1) = (α + 1) - 1 by ring]
    calc u * Real.exp (-(z * (u : ℂ))).re * u ^ (α - 1)
        = Real.exp (-(z * (u : ℂ))).re * (u * u ^ (α - 1)) := by ring
      _ ≤ Real.exp (-(r * u)) * u ^ ((α + 1) - 1) := by
        rw [hpow]; exact mul_le_mul_of_nonneg_right
          (norm_exp_neg_mul_re_le (hball_re z hz).le hu.le) (Real.rpow_nonneg hu.le _)
  have hdiff : ∀ᵐ (u : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))), ∀ z ∈ Metric.ball z₀ r,
      HasDerivAt (fun w : ℂ ↦ exp (-(w * (u : ℂ))) * ((u ^ (α - 1) : ℝ) : ℂ))
        ((-(u : ℂ) * exp (-(z * (u : ℂ)))) * ((u ^ (α - 1) : ℝ) : ℂ)) z :=
    Eventually.of_forall fun u z _ ↦ by
      have h1 : HasDerivAt (fun w : ℂ ↦ -(w * (u : ℂ))) (-(u : ℂ)) z := by
        simpa using ((hasDerivAt_id z).mul_const (u : ℂ)).fun_neg
      simpa [mul_comm] using h1.cexp.mul_const ((u ^ (α - 1) : ℝ) : ℂ)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas
    (integrableOn_exp_neg_mul_rpow hα hre)
    (aestronglyMeasurable_exp_mul_rpow (fun _ hu ↦ hu) measurableSet_Ioi _ (by fun_prop) _)
    hbound (integrableOn_real_exp_neg_mul_rpow (by linarith) hr) hdiff).2.differentiableAt
    |>.differentiableWithinAt

/-- Complex Laplace–Gamma identity on the open right half-plane: for `0 < α` and `0 < z.re`,
`∫ u in Ioi 0, exp (-(z * u)) * u^(α - 1) = exp (-α * log z) * Γ(α)`. -/
theorem integral_exp_neg_mul_rpow_eq {α : ℝ} (hα : 0 < α) {z : ℂ} (hz : 0 < z.re) :
    ∫ u in Ioi (0 : ℝ), exp (-(z * (u : ℂ))) * ((u ^ (α - 1) : ℝ) : ℂ) =
      exp (-(α : ℂ) * log z) * (Real.Gamma α : ℂ) := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  let f : ℂ → ℂ := fun w ↦ ∫ u in Ioi (0 : ℝ), exp (-(w * (u : ℂ))) * ((u ^ (α - 1) : ℝ) : ℂ)
  let g : ℂ → ℂ := fun w ↦ exp (-(α : ℂ) * log w) * (Real.Gamma α : ℂ)
  have hUopen : IsOpen U := isOpen_lt continuous_const continuous_re
  have hUpreconn : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have hf : AnalyticOnNhd ℂ f U :=
    (differentiableOn_integral_exp_neg_mul_rpow hα).analyticOnNhd hUopen
  have hg : AnalyticOnNhd ℂ g U := DifferentiableOn.analyticOnNhd (fun w hw ↦
    (((differentiableAt_const _).mul (differentiableAt_log (Or.inl hw))).cexp.mul_const
      _).differentiableWithinAt) hUopen
  have hclos : (1 : ℂ) ∈ closure ({w : ℂ | f w = g w} \ {(1 : ℂ)}) := by
    rw [mem_closure_iff_seq_limit]
    refine ⟨fun n : ℕ ↦ (((1 : ℝ) + 1 / ((n : ℝ) + 1) : ℝ) : ℂ), fun n ↦ ⟨?_, ?_⟩, ?_⟩
    · exact integral_exp_neg_mul_rpow_ofReal hα (by positivity)
    · intro heq; have hre := congr_arg re heq; simp only [ofReal_re, one_re] at hre
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    · have ht : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 : ℝ)) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [Function.comp_def] using (continuous_ofReal.tendsto (1 : ℝ)).comp ht
  exact hf.eqOn_of_preconnected_of_mem_closure hg hUpreconn (by simp [U]) hclos hz


end Complex
end
end

/- Bromwich -/
section
open Filter MeasureTheory Set Real
open scoped Topology FourierTransform RealInnerProductSpace
noncomputable section
namespace Diag
def density (s : ℝ) : ℝ → ℂ :=
  (Ioi 0).indicator (fun t : ℝ => Complex.exp (-(37*(t:ℂ))) * ((t^(s-1):ℝ):ℂ))
def ray (s : ℝ) (v : ℝ) : ℂ := Complex.exp (-(s:ℂ)*Complex.log (point v))
def ker (s : ℝ) (v : ℝ) : ℂ := Complex.exp (point v)*ray s v

lemma point_pos (v : ℝ) : 0 < (point v).re := by rw [point_re]; norm_num

lemma density_int {s : ℝ} (hs : 0 < s) : Integrable (density s) := by
  exact (integrable_indicator_iff measurableSet_Ioi).mpr (Complex.integrableOn_exp_neg_mul_rpow hs
    (show 0 < (37:ℂ).re by norm_num))

lemma trans_eq {s : ℝ} (hs : 0 < s) (w : ℝ) :
    𝓕 (density s) w = ray s (2*π*w)*(Real.Gamma s:ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  unfold ray
  rw [← Complex.integral_exp_neg_mul_rpow_eq hs (point_pos _),
    ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Eventually.of_forall (fun t => ?_))
  dsimp only [density]
  by_cases h : t ∈ Ioi (0:ℝ)
  · rw [indicator_of_mem h,indicator_of_mem h, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
    unfold point
    push_cast
    congr 2
    ring
  · simp [indicator_of_notMem h]

lemma sq_point (v : ℝ) : 1+‖v‖^2 ≤ ‖point v‖^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [point,sq]
  nlinarith

lemma ray_norm (s v : ℝ) : ‖ray s v‖ = ‖point v‖^(-s) := by
  have hp := (point_pos v).trans_le (Complex.re_le_norm _)
  rw [ray,Complex.norm_exp,Real.rpow_def_of_pos hp]
  simp [Complex.mul_re,Complex.log_re,mul_comm]

lemma ray_int {s : ℝ} (hs : 1 < s) : Integrable (ray s) := by
  refine (integrable_rpow_neg_one_add_norm_sq (E := ℝ) (r := s)
    (by simpa using hs)).mono' ?_ (Eventually.of_forall (fun v => ?_))
  · unfold ray point
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · rw [ray_norm]
    have ht := Real.rpow_le_rpow_of_nonpos (by positivity) (sq_point v)
      (show -s / 2 ≤ 0 by linarith)
    rw [← Real.rpow_natCast_mul (norm_nonneg _),show ((2:ℕ):ℝ)*(-s/2)=-s by push_cast; ring] at ht
    exact ht

lemma ker_int {s : ℝ} (hs : 1 < s) : Integrable (ker s) := by
  refine ((ray_int hs).norm.const_mul (exp 37)).mono' ?_ (Eventually.of_forall (fun v => ?_))
  · unfold ker ray point
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · rw [ker,norm_mul,Complex.norm_exp,point_re]

lemma bromwich {s : ℝ} (hs : 1 < s) :
    ∫ v, ker s v = (2*(π:ℂ))/(Real.Gamma s:ℂ) := by
  have hs' : 0 < s := by linarith
  have hr := trans_eq hs'
  have hg : (Real.Gamma s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Gamma_pos_of_pos hs').ne'
  have hπ : 0 < 2*π := by positivity
  have hfi : Integrable (𝓕 (density s)) := by
    rw [funext hr]
    exact ((ray_int hs).comp_mul_left' hπ.ne').mul_const _
  have hc : ContinuousAt (density s) (1:ℝ) := by
    have hh : ContinuousAt
        (fun t : ℝ => Complex.exp (-(37*(t:ℂ))) * ((t^(s-1):ℝ):ℂ)) 1 := by fun_prop (disch := norm_num)
    refine hh.congr ?_
    filter_upwards [Ioi_mem_nhds (show (0:ℝ)<1 by norm_num)] with x hx
    simp [density,hx]
  have h := (density_int hs').fourierInv_fourier_eq hfi hc
  rw [Real.fourierInv_eq'] at h
  have he : (∫ w : ℝ, ker s (2*π*w)) =
      Complex.exp 37 * (density s 1) / (Real.Gamma s:ℂ) := by
    conv_rhs => rw [← h]
    rw [← integral_const_mul, ← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    dsimp only
    rw [hr,smul_eq_mul,real_inner_comm,Real.inner_apply,one_mul]
    unfold ker point
    rw [Complex.exp_add]
    push_cast
    field_simp
  rw [Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hπ),Complex.real_smul] at he
  have hval : density s 1 = Complex.exp (-37) := by simp [density]
  rw [hval, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero] at he
  push_cast at he
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  field_simp at he ⊢
  exact he
end Diag
end
end

/- Coeffs -/
section
/- Generated by buildcoef.py from certificate.py, according to the defect polynomial
   construction by DoyeonKim3604 (A290354) and Mapika (A261280). -/
namespace Diag
def scale : ℤ := 13788531083605098593728414146817940072188908704404995517326176453347354887530001046930304658309120000000000000000000000
def coeffs : List ℤ := [
  13788531083605098593728414146817940072188908704404995517326176453347354887530001046930304658309120000000000000000000000,
  766029504644727699651578563712107781788272705800277528740343136297075271529444502607239147683840000000000000000000000,
  (-80858669934721257185444403947389154744317674501140405811480664386913500883663586386319687811072000000000000000000000),
  (-19465976095395858211310689839186277994002403120644912510171271056108805768289381907817702621184000000000000000000000),
  35409005816570509508467504767225304799542662566176514903129182570415026771794960424892913785241600000000000000000000,
  (-21567471788785891310162373659678609067883511865127463904508709933446199319836536392247874326364160000000000000000000),
  (-2816431932202894411380986420865201544982377192840935327226184973558262963623077175936267048714240000000000000000000),
  19671083864536154640440497257094961165908746807723102773783440265753499781318743773056446366744576000000000000000000,
  (-12310182211120423985620009311446976492287474161444301884161365439617368267752056994320967039713280000000000000000000),
  (-18596331472860894251309432226076372609149123723640283455288178697300849565642165620596570124504268800000000000000000),
  36058406204885863111449856874020623232345697935694452509296637278800467256477891802597731629457735680000000000000000,
  16055366537409828269923829900635979093974292738290585408930707252840064054043034868858226557971333120000000000000000,
  (-111589720861076576642312382254941982505545852185787867126647274910476721243622557146572730021317705728000000000000000),
  25676072131357556508495422476062160493015477179066815278031351589194748665205119209232332000738672640000000000000000,
  422179108511663453818054682566636973656363514803734264440809662001212630842739446536908268502283347558400000000000000,
  (-414937780541477743292831698210436058475839194785405368158724189054142844614370377186741255940686699560960000000000000),
  (-1954084249061889286739988210597565539709114861262320069745779111123284132894605078989412983033847139532800000000000000),
  3885513087752253807827949730227220363241361888182415894789612977567867664089565271367864267641184411713536000000000000,
  10757056572817984029518621581666107333018716302220946290576176642694372187030019533160223562914182415253504000000000000,
  (-37581715686038085414757071094745831368878926699802604867667376707027249484758847619285520842037651078696140800000000000),
  (-67153539746142020588610533985933041238136055639936019903440091382695433381989142742502966236749907390103552000000000000),
  408157730587789681201648529637782457721522340617240000874030043795254228131353883000891365840504015142162268160000000000,
  432813857404619218466230120720910480633644657209930061465470062977609303335765279167628670254325416205080330240000000000,
  (-5074718336871577653893981729258477365531633337334081788725471772544110139948024250361870460280618998003779764224000000000),
  (-2057249968551336271165330998517445784482630264380496611057539664399226743514555319878801477244711664660394704896000000000),
  72371296443570871842247678467753745992713081228265444741206559620717084203922615938548064278466190039134620225503232000000,
  (-18376572224058561012710664206814957594370260933572099641107618191218399450090607494434195904079588841842708950450176000000),
  (-1179016783624566774595100485760904111418891932400257071339092984468732967316440390743799918755373023487310154365399859200000),
  1133728086167271530711782429247962366248356594888745614697736816207691677111578614216091139581717100081937809596551577600000,
  21803327801089491103759875269426243045555930154941668819404347246799260543999071532723487292539014785333073227910305013760000,
  (-38213557463095112085034569082135071440672990496591465849508010114807752228544499193579303881232599321345663499027501725696000),
  (-454419675868365076224943954596738600768308126307501998734413431869919684369302396027500444388793019850991886725060408546304000),
  1210133014355594516521656523629798499534612304389274398486307971533621348134389755070314669131476856987639066660851146506505600,
  10594129274832504305139364729924876898149297235401568078496039826262778642800527998509747888420358789643744518077964318673656000,
  (-39584921547089081280830196738527866111647402531133889716740065707763844160815876691206134863037241268414218898259096247017987280),
  (-274159214936003478212194484310125144088076262365616060495604904691653807090713490421023371954189643575012581763243855888503208792),
  1379699412484325135563321527675935961684211794802947623887127415756323213734412324727376864055273582270367040643356266656246003897]
end Diag
end

/- Jets -/
section
namespace Diag
abbrev Co := List ℤ

def plus : Co → Co → Co
  | [], b => b
  | a, [] => a
  | a::as, b::bs => (a+b)::plus as bs

def mulI (r : ℤ) (c : Co) : Co := c.map (r*·)
def weight : ℕ → Co → Co
  | _, [] => []
  | n, a :: c => (n*a) :: weight (n+1) c

def dop (r : ℤ) (c : Co) : Co :=
  let w := weight 0 c
  plus w.tail (mulI r w)

def shift (r : ℤ) (c : Co) := plus c (0::mulI r c)
def V (c : Co) : Co := 0::0::c
def U (c : Co) : Co :=
  plus (mulI 3 (V (dop 0 c))) (plus (mulI (-3) c) (0::mulI (-1) c))
def coeffjet (r : ℤ) (c : Co) (i : ℕ) : ℤ := ((dop r)^[i] c).headD 0
def jet (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (n+1), (n.choose j : ℤ) *
    (coeffjet 0 (U coeffs) j * coeffjet 2 (V coeffs) (n-j) -
    coeffjet 0 (V coeffs) j * coeffjet 2 (shift 2 (U coeffs)) (n-j))
end Diag
end

/- CheckJets -/
section
namespace Diag
def mnorm : Co → ℚ
  | [] => 0
  | a::c => |(a:ℚ)| + 2/5 * mnorm c

def moment : ℚ → Co → ℚ
  | _, [] => 0
  | s, a::c => a + moment (s+1) c / s

theorem scale_pos : (0:ℤ) < scale := by decide +kernel
theorem coeffs_zero : coeffs.headD 0 = scale := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4500000 in
theorem small_tail : mnorm coeffs.tail ≤ (scale:ℚ)/4 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4500000 in
theorem small_deriv : mnorm (dop 0 coeffs) ≤ (scale:ℚ)/4 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4500000 in
theorem small_sum : (103195738:ℚ)/10^8 < moment (5/3) coeffs / scale ∧
    moment (5/3) coeffs / scale < (103195739:ℚ)/10^8 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4500000 in
theorem check_derivatives : ∀ n < 41, jet n = 0 := by
  have h : ∀ n : Fin 41, jet n = 0 := by decide +kernel
  exact fun n hn => h ⟨n,hn⟩
end Diag
end

/- JetLemmas -/
section
open Filter
open scoped Topology
noncomputable section
namespace Diag

def val : Co → ℂ → ℂ
  | [], _ => 0
  | a::c, z => (a:ℂ) + z * val c z

@[simp] theorem val_nil (z : ℂ) : val [] z = 0 := rfl
@[simp] theorem val_cons (a : ℤ) (c : Co) (z : ℂ) : val (a::c) z = a + z * val c z := rfl

lemma val_plus (a b : Co) (z : ℂ) : val (plus a b) z = val a z + val b z := by
  induction a generalizing b with
  | nil => simp [plus]
  | cons x xs ih =>
    cases b with
    | nil => simp [plus]
    | cons y ys => simp [plus,ih]; ring

lemma val_mulI (r : ℤ) (a : Co) (z : ℂ) : val (mulI r a) z = r*val a z := by
  induction a with
  | nil => simp [mulI]
  | cons x xs ih =>
    change val ((r*x)::(mulI r xs)) z = _
    rw [val_cons, ih, val_cons,Int.cast_mul]
    ring

lemma val_weight_succ (n : ℕ) (c : Co) (z : ℂ) :
    val (weight (n+1) c) z = val c z + val (weight n c) z := by
  induction c generalizing n with
  | nil => simp [weight]
  | cons x xs ih =>
    simp only [weight,val_cons,ih (n+1)]
    push_cast
    ring

lemma val_dop_zero (c : Co) (z : ℂ) :
    val (dop 0 c) z = val (weight 1 c.tail) z := by
  cases c <;> simp [dop,weight,val_plus,val_mulI]

lemma val_weight_zero (c : Co) (z : ℂ) :
    val (weight 0 c) z = z * val (dop 0 c) z := by
  rw [val_dop_zero]
  cases c <;> simp [weight]

lemma val_dop (r : ℤ) (c : Co) (z : ℂ) :
    val (dop r c) z = (1 + r*z)*val (dop 0 c) z := by
  unfold dop
  rw [val_plus, val_plus, val_mulI, val_mulI]
  have h : val (weight 0 c) z = z * val (weight 0 c).tail z := by
    cases c <;> simp [weight]
  rw [h]
  simp
  ring

lemma val_deriv (c : Co) (z : ℂ) : HasDerivAt (val c) (val (dop 0 c) z) z := by
  induction c with
  | nil => simp [val_dop_zero,val,weight,hasDerivAt_const]
  | cons a c ih =>
    rw [val_dop_zero,List.tail_cons, show 1=0+1 from rfl, val_weight_succ,val_weight_zero]
    convert! (((hasDerivAt_id' z).mul ih).const_add (a:ℂ)) using 1
    simp

lemma val_diff (c : Co) : Differentiable ℂ (val c) := fun z => (val_deriv c z).differentiableAt
lemma val_analytic (c : Co) (z : ℂ) : AnalyticAt ℂ (val c) z :=
  (val_diff c).analyticAt z

lemma val_head (c : Co) : val c 0 = (c.headD 0:ℤ) := by cases c <;> simp

lemma val_iDeriv {f : ℂ → ℂ} {r : ℤ} (h : ∀ z, HasDerivAt f (1+r*f z) z)
    (n : ℕ) (c : Co) (z : ℂ) :
    iteratedDeriv n (fun t => val c (f t)) z = val ((dop r)^[n] c) (f z) := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ',Function.iterate_succ_apply]
    have he : deriv (fun t => val c (f t)) = fun t => val (dop r c) (f t) := by
      funext t
      have hd := ((val_deriv c (f t)).comp t (h t)).deriv
      rw [val_dop,mul_comm]
      exact hd
    rw [he,ih]

def X (z : ℂ) := (Complex.exp (2*z)-1)/2
@[simp] lemma X_zero : X 0 = 0 := by simp [X]
lemma X_deriv (z : ℂ) : HasDerivAt X (1+(2:ℤ)*X z) z := by
  convert! (((((hasDerivAt_id' z).const_mul (2:ℂ)).cexp).sub_const 1).div_const 2) using 1
  unfold X
  push_cast
  ring
lemma X_diff : Differentiable ℂ X := fun z => (X_deriv z).differentiableAt
lemma val_jet (c : Co) (n : ℕ) :
    iteratedDeriv n (val c) 0 = (coeffjet 0 c n:ℂ) := by
  have h : ∀ z : ℂ, HasDerivAt (fun t => t) (1+(0:ℤ)*z) z := by
    intro z
    simpa using hasDerivAt_id' z
  rw [val_iDeriv (f := fun t => t) (r := 0) h n c 0, val_head]
  rfl
lemma valX_jet (c : Co) (n : ℕ) :
    iteratedDeriv n (fun z => val c (X z)) 0 = (coeffjet 2 c n:ℂ) := by
  rw [val_iDeriv X_deriv,X_zero,val_head]
  rfl

def raw (t : ℂ) : ℂ := val (U coeffs) t * val (V coeffs) (X t) -
  val (V coeffs) t * val (shift 2 (U coeffs)) (X t)

lemma raw_jet (n : ℕ) : iteratedDeriv n raw 0 = (jet n : ℂ) := by
  have h (c : Co) : ContDiffAt ℂ n (val c) 0 := (val_analytic c 0).contDiffAt
  have hX (c : Co) : ContDiffAt ℂ n (fun z => val c (X z)) 0 :=
    ((val_analytic c _).comp (X_diff.analyticAt _)).contDiffAt
  unfold raw jet
  rw [iteratedDeriv_fun_sub ((h _).mul (hX _)) ((h _).mul (hX _)),
    iteratedDeriv_fun_mul (h _) (hX _), iteratedDeriv_fun_mul (h _) (hX _),
    ← Finset.sum_sub_distrib, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [val_jet,val_jet,valX_jet,valX_jet]
  push_cast
  ring

end Diag
end
end

/- Schwarz -/
section
open Filter Asymptotics Set Metric
open scoped Topology
noncomputable section
namespace Diag

lemma norm_val (c : Co) {z : ℂ} (hz : ‖z‖ ≤ 2/5) : ‖val c z‖ ≤ (mnorm c:ℝ) := by
  induction c with
  | nil => simp [mnorm]
  | cons a c ih =>
    rw [val_cons,mnorm]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_intCast]
    push_cast
    exact add_le_add le_rfl (mul_le_mul hz ih (norm_nonneg _) (by norm_num))

def A (t : ℂ) := val coeffs t / (scale:ℂ)
def Ad (t : ℂ) := val (dop 0 coeffs) t / (scale:ℂ)
def Uc (t : ℂ) := 3*t^2*Ad t - (3+t)*A t

lemma sp : (0:ℝ) < scale := by exact_mod_cast scale_pos
lemma sc : (scale:ℂ) ≠ 0 := by exact_mod_cast scale_pos.ne'
lemma s_norm : ‖(scale:ℂ)‖ = (scale:ℝ) := by rw [Complex.norm_intCast,abs_of_pos sp]
lemma val_decomp (c : Co) (t : ℂ) : val c t = (c.headD 0:ℤ) + t * val c.tail t := by
  cases c <;> simp
lemma A_close {t : ℂ} (ht : ‖t‖ ≤ 2/5) : ‖A t-1‖ ≤ 1/2 := by
  have hp : ‖val coeffs.tail t‖ ≤ (scale:ℝ)/4 := by
    refine (norm_val _ ht).trans ?_
    exact_mod_cast small_tail
  have hid : A t - 1 = t * val coeffs.tail t / scale := by
    rw [A,val_decomp,coeffs_zero]
    have h := sc
    field_simp
    ring
  rw [hid,norm_div,s_norm,norm_mul,div_le_iff₀ sp]
  nlinarith [sp,norm_nonneg (val coeffs.tail t)]
lemma A_lower {t : ℂ} (ht : ‖t‖ ≤ 2/5) : 1/2 ≤ ‖A t‖ := by
  have h := norm_sub_norm_le (1:ℂ) (A t)
  rw [norm_one,norm_sub_rev] at h
  linarith [A_close ht]
lemma A_upper {t : ℂ} (ht : ‖t‖ ≤ 2/5) : ‖A t‖ ≤ 2 := by
  have h := norm_sub_norm_le (A t) (1:ℂ)
  rw [norm_one] at h
  linarith [A_close ht]
lemma A_nonzero {t : ℂ} (ht : ‖t‖ ≤ 2/5) : A t ≠ 0 :=
  norm_pos_iff.mp (by linarith [A_lower ht])
lemma Ad_bound {t : ℂ} (ht : ‖t‖ ≤ 2/5) : ‖Ad t‖ ≤ 1/4 := by
  rw [Ad,norm_div,s_norm,div_le_iff₀ sp]
  refine (norm_val _ ht).trans ?_
  rw [one_div,inv_mul_eq_div]
  exact_mod_cast small_deriv
lemma A_deriv (t : ℂ) : HasDerivAt A (Ad t) t := (val_deriv coeffs t).div_const _
lemma A_zero : A 0 = 1 := by rw [A,val_head,coeffs_zero,div_self sc]

lemma U_bound {t : ℂ} (ht : ‖t‖ ≤ 2/5) : ‖Uc t‖ ≤ 8 := by
  unfold Uc
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_mul,norm_pow,Complex.norm_ofNat]
  have h : ‖(3:ℂ)+t‖ ≤ 3+2/5 := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_ofNat]
    linarith
  calc
    _ ≤ 3 * ((2:ℝ)/5)^2*(1/4)+(3+2/5)*2 := by
      have := Ad_bound ht
      have := A_upper ht
      gcongr
    _ ≤ 8 := by norm_num

def J (t : ℂ) := raw t / (scale:ℂ)^2

lemma J_eq (t : ℂ) : J t = Uc t * (X t)^2 * A (X t) -
      t^2 * A t * (1+2*X t)*Uc (X t) := by
  unfold J raw Uc Ad A U V shift
  simp only [val_plus,val_mulI,val_cons,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero]
  have := sc
  field_simp
  ring

lemma X_small {t : ℂ} (ht : ‖t‖ ≤ 1/4) : ‖X t-t‖ ≤ 2*‖t‖^2 := by
  have h : ‖2*t‖ ≤ 1 := by rw [norm_mul,Complex.norm_ofNat]; linarith
  rw [show X t - t = (Complex.exp (2*t)-1-2*t)/2 by unfold X; ring, norm_div,Complex.norm_ofNat]
  have ha := Complex.norm_exp_sub_one_sub_id_le h
  rw [norm_mul,Complex.norm_ofNat] at ha
  nlinarith
lemma X_upper {t : ℂ} (ht : ‖t‖ ≤ 1/4) : ‖X t‖ ≤ 2/5 := by
  nlinarith [X_small ht, norm_sub_norm_le (X t) t, norm_nonneg t]
lemma X_lower {t : ℂ} (ht : ‖t‖ ≤ 1/4) : ‖t‖/2 ≤ ‖X t‖ := by
  have h := norm_sub_norm_le t (X t)
  rw [norm_sub_rev] at h
  nlinarith [X_small ht, norm_nonneg t]
lemma J_upper {t : ℂ} (ht : ‖t‖ ≤ 1/4) : ‖J t‖ ≤ 8 := by
  have hx := X_upper ht
  have ht' : ‖t‖ ≤ 2/5 := by linarith
  have h1 : ‖1+2*X t‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one,norm_mul,Complex.norm_ofNat]
    linarith
  rw [J_eq]
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_mul,norm_pow]
  calc
    _ ≤ 8 * ((2:ℝ)/5)^2 * 2 + ((1:ℝ)/4)^2 * 2 * 2 * 8 := by
      have := U_bound ht'
      have := U_bound hx
      have := A_upper ht'
      have := A_upper hx
      gcongr
    _ ≤ 8 := by norm_num

lemma raw_diff : Differentiable ℂ raw := by
  exact ((val_diff _).mul ((val_diff _).comp X_diff)).sub
    ((val_diff _).mul ((val_diff _).comp X_diff))

lemma raw_order : raw =o[𝓝 0] (fun z => z^40) := by
  have h0 := raw_diff.analyticAt 0
  obtain ⟨F,hF,h⟩ := h0.exists_eventuallyEq_sum_add_pow_mul 41
  have he : raw =ᶠ[𝓝 0] fun z => z^41*F z := by
    filter_upwards [h] with z hz
    rw [hz,Finset.sum_eq_zero,zero_add,smul_eq_mul]
    intro i hi
    rw [raw_jet,check_derivatives i (Finset.mem_range.mp hi),Int.cast_zero,smul_zero]
  have ho : F =O[𝓝 0] (fun _ => (1:ℂ)) := hF.continuousAt.isBigO_one ℂ
  simpa only [mul_one] using
    (((isLittleO_pow_pow (𝕜 := ℂ) (by norm_num : 40 < 41)).mul_isBigO ho).congr' he.symm
      (EventuallyEq.refl _ _))

lemma J_zero : J 0 = 0 := by simp [J_eq]

lemma J_bound {t : ℂ} (ht : ‖t‖ < 1/4) : ‖J t‖ ≤ 8 * (4*‖t‖)^41 := by
  have hd : Differentiable ℂ J := raw_diff.div_const _
  have hm : MapsTo J (ball 0 (1/4)) (closedBall (J 0) 8) := by
    intro z hz
    rw [J_zero,mem_closedBall,dist_zero_right]
    exact J_upper (show ‖z‖ < 1/4 by simpa [mem_ball] using hz).le
  have ho : (fun z => J z-J 0) =o[𝓝 0] (fun z => ‖z-0‖^40) := by
    rw [J_zero]
    simpa only [J,sub_zero,div_eq_mul_inv,norm_pow,mul_comm] using
      (raw_order.const_mul_left ((scale:ℂ)^2)⁻¹).norm_right
  have h := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO hd.differentiableOn hm ho
    (show t ∈ ball 0 (1/4) by simpa [mem_ball] using ht)
  rw [J_zero,dist_zero_right,dist_zero_right,show ‖t‖/(1/4)=4*‖t‖ by ring] at h
  exact h

end Diag
end
end

/- Ratio -/
section
open Filter Set
open scoped Topology
noncomputable section
namespace Diag

def e (t : ℂ) := if t=0 then 0 else
  1/t-1/X t-1+Complex.log (X t/t)/3
def H (t : ℂ) := Complex.exp (e t) * A t / A (X t)
def Hd (t : ℂ) := Complex.exp (e t) * J t / (3*t^2*(X t)^2*(A (X t))^2)

lemma X_three {t : ℂ} (ht : ‖t‖ ≤ 1/4) : ‖X t-t-t^2‖ ≤ 2*‖t‖^3 := by
  have a := Complex.exp_bound (show ‖2*t‖ ≤ 1 by rw [norm_mul,Complex.norm_ofNat]; linarith)
    (show 0 < 3 by norm_num)
  rw [norm_mul,Complex.norm_ofNat] at a
  norm_num [Finset.sum_range_succ,Nat.factorial] at a
  rw [show X t-t-t^2 = (Complex.exp (2*t) - (1+2*t+(2*t)^2/2))/2 by unfold X; ring,
    norm_div,Complex.norm_ofNat]
  linarith [pow_nonneg (norm_nonneg t) 3]

lemma X_nonzero {t : ℂ} (ht : ‖t‖ ≤ 1/4) (hn : t ≠ 0) : X t ≠ 0 :=
  norm_pos_iff.mp (by linarith [X_lower ht,norm_pos_iff.mpr hn])

lemma Xt_close {t : ℂ} (ht : ‖t‖ ≤ 1/4) (hn : t ≠ 0) : ‖X t/t-1‖ ≤ 2*‖t‖ := by
  rw [show X t/t-1=(X t-t)/t by field_simp, norm_div,div_le_iff₀ (norm_pos_iff.mpr hn)]
  linarith [X_small ht]

lemma e_bound {t : ℂ} (ht : ‖t‖ ≤ 1/4) : ‖e t‖ ≤ 9*‖t‖ := by
  unfold e
  split
  · simp_all
  rename_i hn
  have h0 := norm_pos_iff.mpr hn
  have hx := X_nonzero ht hn
  have he : ‖1/t-1/X t-1‖ ≤ 8*‖t‖ := by
    rw [show 1/t-1/X t-1=(X t-t-t^2-t*(X t-t))/(t*X t) by field_simp; ring,
      norm_div,norm_mul,div_le_iff₀ (mul_pos h0 (norm_pos_iff.mpr hx))]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    have h1 := mul_le_mul_of_nonneg_left (X_small ht) (norm_nonneg t)
    have h2 := mul_le_mul_of_nonneg_left (X_lower ht) (sq_nonneg ‖t‖)
    linarith [X_three ht]
  have hl := Complex.norm_log_one_add_half_le_self
    (show ‖X t/t-1‖ ≤ 1/2 by linarith [Xt_close ht hn])
  rw [add_sub_cancel] at hl
  refine (norm_add_le _ _).trans ?_
  rw [norm_div,Complex.norm_ofNat]
  linarith [Xt_close ht hn]

lemma e_cont : ContinuousAt e 0 := by
  have he : e 0 = 0 := by simp [e]
  rw [ContinuousAt,he,tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (g := fun t => 9*‖t‖) (Eventually.of_forall fun t => norm_nonneg _) ?_ ?_
  · filter_upwards [Metric.ball_mem_nhds (0:ℂ) (show (0:ℝ)<1/4 by norm_num)] with t ht
    exact e_bound (show ‖t‖<1/4 by simpa [Metric.mem_ball] using ht).le
  · simpa using (tendsto_norm_zero (E := ℂ)).const_mul 9

lemma H_cont : ContinuousAt H 0 := by
  have hc : ContinuousAt A 0 := (A_deriv 0).continuousAt
  have hcx : ContinuousAt A (X 0) := (A_deriv _).continuousAt
  exact (e_cont.cexp.mul hc).div (hcx.comp (X_deriv 0).continuousAt)
    (by simp [A_zero])

lemma H_zero : H 0 = 1 := by simp [H,e,X_zero,A_zero]

set_option maxHeartbeats 900000 in
lemma H_deriv {t : ℂ} (ht : ‖t‖ ≤ 1/4) (hn : t ≠ 0) :
    HasDerivAt H (Hd t) t := by
  have hxn := X_nonzero ht hn
  have ha := A_nonzero (X_upper ht)
  have hlog : X t/t ∈ Complex.slitPlane := by
    apply Or.inl
    have h := (Complex.abs_re_le_norm _).trans (Xt_close ht hn)
    rw [Complex.sub_re,Complex.one_re] at h
    linarith [(abs_le.mp h).1]
  have hX : HasDerivAt X (1+2*X t) t := by simpa using X_deriv t
  have h1 := (hasDerivAt_const t (1:ℂ)).div (hasDerivAt_id' t) hn
  have h2 := (hasDerivAt_const t (1:ℂ)).div hX hxn
  have h3 := ((hX.div (hasDerivAt_id' t) hn).clog hlog).div_const (3:ℂ)
  have he := ((h1.sub h2).sub_const 1).add h3
  have he' := he.congr_of_eventuallyEq (f₁ := e) (by
    filter_upwards [eventually_ne_nhds hn] with u hu
    simp [e,hu])
  have hd := (he'.cexp.mul (A_deriv t)).div ((A_deriv _).comp t hX) ha
  convert! hd using 1
  unfold Hd
  rw [J_eq]
  simp only [Function.comp_apply,Pi.div_apply,Pi.mul_apply,Uc]
  field_simp
  ring

lemma Hd_bound {t : ℂ} (ht : ‖t‖ ≤ 1/37) (hn : t ≠ 0) :
    ‖Hd t‖ ≤ 32768 * (4*‖t‖)^37 := by
  have ht' : ‖t‖ < 1/4 := by linarith
  have h0 := norm_pos_iff.mpr hn
  have hx := X_nonzero ht'.le hn
  have ha := A_nonzero (X_upper ht'.le)
  have he : ‖Complex.exp (e t)‖ ≤ 3 := by
    rw [Complex.norm_exp]
    exact (Real.exp_le_exp.mpr (by linarith [Complex.re_le_norm (e t),e_bound ht'.le])).trans
      Real.exp_one_lt_three.le
  unfold Hd
  rw [norm_div,norm_mul,norm_mul,norm_mul,norm_mul,Complex.norm_ofNat,norm_pow,norm_pow,norm_pow,
    div_le_iff₀ (by positivity)]
  calc
    _ ≤ 3 * (8 * (4*‖t‖)^41) := mul_le_mul he (J_bound ht') (norm_nonneg _) (by norm_num)
    _ = 32768 * (4*‖t‖)^37 * (3*‖t‖^2*(‖t‖/2)^2*(1/2)^2) := by ring
    _ ≤ _ := by
      have h1 := X_lower ht'.le
      have h2 := A_lower (X_upper ht'.le)
      gcongr


lemma H_bound {t : ℂ} (ht : ‖t‖ ≤ 1/37) :
    ‖H t-1‖ ≤ 8192*(4*‖t‖)^38 := by
  by_cases hn : t=0
  · simp [hn,H_zero]
  let y (v : ℝ) := (1-(v:ℂ))*t
  have hy (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) : ‖y v‖ ≤ ‖t‖ := by
    unfold y
    rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_of_nonneg (by linarith [hv.2])]
    nlinarith [norm_nonneg t,hv.1]
  have hy' (v : ℝ) (hv : v ∈ Ico (0:ℝ) 1) : y v ≠ 0 := by
    apply mul_ne_zero _ hn
    intro h
    have h0 := congr_arg Complex.re h
    simp at h0
    linarith [hv.2]
  have hc : ContinuousOn (fun v => H (y v)) (Icc (0:ℝ) 1) := by
    refine continuousOn_of_forall_continuousAt fun v hv => ?_
    have h1 : ContinuousAt H (y v) := by
      by_cases h : y v = 0
      · rw [h]; exact H_cont
      exact (H_deriv (by linarith [hy v hv]) h).continuousAt
    exact h1.comp (by unfold y; fun_prop : ContinuousAt y v)
  have hd : ∀ v ∈ Ico (0:ℝ) 1,
      HasDerivWithinAt (fun u => H (y u)) (Hd (y v) * (-t)) (Ici v) v := by
    intro v hv
    have hd' := H_deriv (by linarith [hy v ⟨hv.1,hv.2.le⟩]) (hy' v hv)
    have hu : HasDerivAt (fun w : ℂ => (1-w)*t) (-t) (v:ℂ) := by
      simpa using ((hasDerivAt_id' (v:ℂ)).const_sub 1).mul_const t
    exact (hd'.comp (v:ℂ) hu).comp_ofReal.hasDerivWithinAt
  have bound (v : ℝ) (hv : v ∈ Ico (0:ℝ) 1) :
      ‖Hd (y v) * (-t)‖ ≤ 8192*(4*‖t‖)^38 := by
    rw [norm_mul,norm_neg]
    have h1 := hy v ⟨hv.1,hv.2.le⟩
    have h2 := Hd_bound (h1.trans ht) (hy' v hv)
    calc
      _ ≤ 32768 * (4*‖y v‖)^37 * ‖t‖ := by gcongr
      _ ≤ 32768 * (4*‖t‖)^37 * ‖t‖ := by gcongr
      _ = _ := by ring
  have h := norm_image_sub_le_of_norm_deriv_right_le_segment hc hd bound 1 (by simp)
  simpa [y,H_zero,norm_sub_rev] using h

end Diag
end
end

/- Telescoping -/
section
open Filter Set
open scoped Topology
noncomputable section
namespace Diag

def ψ (z : ℂ) := limUnder atTop (seq z)
lemma tpsi {z : ℂ} (hz : 37 ≤ z.re) : Tendsto (seq z) atTop (𝓝 (ψ z)) := by
  obtain ⟨t,ht⟩ := seq_lim hz
  unfold ψ
  rwa [ht.limUnder_eq]

lemma orbit_positive {z : ℂ} (hz : 37 ≤ z.re) (k : ℕ) : 0 < ‖orbit z k‖ :=
  by linarith [orbit_norm hz k,Nat.cast_nonneg (α := ℝ) k]

lemma orbit_small {z : ℂ} (hz : 37 ≤ z.re) (k : ℕ) : ‖(orbit z k)⁻¹‖ ≤ 1/37 := by
  rw [norm_inv,one_div]
  have h := (orbit_ge hz k).trans (Complex.re_le_norm _)
  gcongr

lemma X_inv {z : ℂ} (hz : 37 ≤ z.re) : X (P z)⁻¹ = z⁻¹ := by
  have h := hz.trans (Complex.re_le_norm z)
  have ht : ‖2/z‖ < 1 := by
    rw [norm_div, Complex.norm_ofNat,div_lt_iff₀ (by linarith)]
    linarith
  have hn : 1+2/z ≠ 0 := by
    intro e
    have he : 2/z = -1 := by linear_combination e
    rw [he,norm_neg,norm_one] at ht
    linarith
  unfold X P
  rw [inv_div, mul_div_cancel₀ _ (by norm_num : (2:ℂ) ≠ 0),Complex.exp_log hn]
  ring

lemma e_step {z : ℂ} (hz : 37 ≤ z.re) : e (P z)⁻¹ = B (P z) - B z - 1 := by
  have hr : 0 < (P z).re := by linarith [step_re hz]
  have hn : P z ≠ 0 := by intro h; simp [h] at hr
  have h0 : 0 < z.re := by linarith
  have hn' : z ≠ 0 := by intro h; simp [h] at h0
  rw [e,if_neg (inv_ne_zero hn),X_inv hz,one_div,one_div,inv_inv,inv_inv,
    show z⁻¹/(P z)⁻¹ = 1+(P z-z)*z⁻¹ by field_simp; ring,← log_diff hr h0]
  unfold B
  ring

lemma seq_tight {z : ℂ} (hz : 37 ≤ z.re) (k : ℕ) :
    ‖seq z k - B z‖ ≤ 1 - 32/(36+k/2) := by
  induction k with
  | zero => norm_num [seq]
  | succ k ih =>
    have hk := Nat.cast_nonneg (α := ℝ) k
    have hn := orbit_positive hz k
    have h1 : ‖seq z (k+1)-seq z k‖ ≤ 16 / (37 + k/2)^2 := by
      rw [seq,seq,orbit_succ,Nat.cast_succ]
      rw [show B (P (orbit z k)) - ((k:ℂ)+1) - (B (orbit z k)-k) =
        B (P (orbit z k))-B (orbit z k)-1 by ring]
      refine (defect (orbit_ge hz k)).trans ?_
      rw [norm_inv, inv_pow, ← div_eq_mul_inv]
      gcongr
      exact orbit_norm hz k
    have h2 : 16 / (37 + (k:ℝ)/2)^2 ≤ 32/(36+k/2)-32/(36+(k+1)/2) := by
      field_simp
      linarith
    rw [show seq z (k+1)-B z = (seq z (k+1)-seq z k)+(seq z k - B z) by ring]
    refine (norm_add_le _ _).trans ?_
    push_cast
    linarith

lemma orbit_drift {z : ℂ} (hz : 37 ≤ z.re) (k : ℕ) :
    ‖orbit z k-z‖ ≤ 2*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [orbit_succ,Nat.cast_succ]
    have hs := step (orbit_ge hz k)
    have h := norm_sub_norm_le (P (orbit z k)-orbit z k) (1:ℂ)
    rw [norm_one] at h
    rw [show P (orbit z k)-z = P (orbit z k)-orbit z k+(orbit z k-z) by ring]
    exact (norm_add_le _ _).trans (by linarith [orbit_small hz k])

lemma orbit_lower {z : ℂ} (hz : 37 ≤ z.re) (k : ℕ) :
    ‖z‖ ≤ 5*‖orbit z k‖ := by
  have h := norm_sub_norm_le z (orbit z k)
  rw [norm_sub_rev] at h
  linarith [orbit_norm hz k,orbit_drift hz k]

def tailScale (k : ℕ) : ℝ := 4/(37+k/2)

lemma tail_decay (k : ℕ) :
    (tailScale (k+1))^37 ≤ (tailScale k)^36-(tailScale (k+1))^36 := by
  let a := tailScale (k+1)
  have hp : 0 < a := by unfold a tailScale; positivity
  have h : a * (1+a/8) ≤ tailScale k := by
    unfold a tailScale
    push_cast
    field_simp
    linarith
  have h1 := one_add_mul_le_pow (show -2 ≤ a/8 by linarith) 36
  norm_num at h1
  apply le_sub_iff_add_le.mpr
  calc
    _ = a^36*(1+a) := by change a^37 + a^36 = _; ring
    _ ≤ a^36*(1+a/8)^36 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (a*(1+a/8))^36 := (mul_pow _ _ _).symm
    _ ≤ _ := by gcongr

def approx (z : ℂ) (k : ℕ) := Complex.exp (seq z k - B z)*A (orbit z k)⁻¹

lemma approx_step {z : ℂ} (hz : 37 ≤ z.re) (k : ℕ) :
    approx z (k+1) = approx z k * H (orbit z (k+1))⁻¹ := by
  have hx := X_inv (orbit_ge hz k)
  rw [← orbit_succ] at hx
  have id : seq z (k+1)-B z = (seq z k-B z)+e (orbit z (k+1))⁻¹ := by
    rw [orbit_succ,e_step (orbit_ge hz k),seq,seq,orbit_succ,Nat.cast_succ]
    ring
  rw [approx,approx,H,hx,id,Complex.exp_add]
  have hn := A_nonzero (show ‖(orbit z k)⁻¹‖ ≤ 2/5 by linarith [orbit_small hz k])
  rw [← mul_div_assoc,eq_div_iff hn]
  ring

lemma approx_norm {z : ℂ} (hz : 37 ≤ z.re) (k : ℕ) : ‖approx z k‖ ≤ 6 := by
  have h := (Complex.re_le_norm _).trans (seq_tight hz k)
  have ht : 0 ≤ 32/(36+(k:ℝ)/2) := by positivity
  rw [approx,norm_mul,Complex.norm_exp]
  calc
    _ ≤ 3*2 := mul_le_mul
      ((Real.exp_le_exp.mpr (by linarith)).trans Real.exp_one_lt_three.le)
      (A_upper (show ‖(orbit z k)⁻¹‖ ≤ 2/5 by linarith [orbit_small hz k]))
      (norm_nonneg _) (by norm_num)
    _ = _ := by norm_num

lemma approx_inc {z : ℂ} (hz : 37 ≤ z.re) (k : ℕ) :
    ‖approx z (k+1)-approx z k‖ * ‖z‖ ≤
      1000000 * (tailScale k ^ 36 - tailScale (k+1) ^ 36) := by
  let w := orbit z (k+1)
  have ha : 4*‖w⁻¹‖ ≤ tailScale (k+1) := by
    rw [norm_inv,← div_eq_mul_inv,tailScale]
    have h := orbit_norm hz (k+1)
    gcongr
  have hb : 4*‖w⁻¹‖*‖z‖ ≤ 20 := by
    rw [norm_inv,← div_eq_mul_inv,div_mul_eq_mul_div,div_le_iff₀ (orbit_positive hz (k+1))]
    linarith [orbit_lower hz (k+1)]
  rw [approx_step hz,← mul_sub_one,norm_mul]
  calc
    _ ≤ 6*(8192*(4*‖w⁻¹‖)^38)*‖z‖ := by
      have hc : ‖H w⁻¹-1‖ ≤ 8192*(4*‖w⁻¹‖)^38 := H_bound (orbit_small hz (k+1))
      have := approx_norm hz k
      gcongr
    _ = (6*8192*(4*‖w⁻¹‖*‖z‖))*(4*‖w⁻¹‖)^37 := by ring
    _ ≤ 1000000 * (tailScale (k+1))^37 := by
      gcongr
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (tail_decay k) (by norm_num)

def gap : ℝ := 1000000 * ((4:ℝ)/37)^36
lemma approx_bound {z : ℂ} (hz : 37 ≤ z.re) (k : ℕ) :
    ‖approx z k - A z⁻¹‖ * ‖z‖ ≤ gap - 1000000 * tailScale k ^ 36 := by
  induction k with
  | zero => norm_num [approx,seq,gap,tailScale]
  | succ k ih =>
    rw [show approx z (k+1)-A z⁻¹ =
        approx z (k+1)-approx z k+(approx z k-A z⁻¹) by ring]
    refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)).trans ?_
    rw [add_mul]
    linarith [approx_inc hz k]

lemma psi_bound {z : ℂ} (hz : 37 ≤ z.re) :
    ‖Complex.exp (ψ z - B z) - A z⁻¹‖ * ‖z‖ ≤ gap := by
  have htop : Tendsto (fun k : ℕ => ‖orbit z k‖) atTop atTop := by
    refine tendsto_atTop_mono (orbit_norm hz) ?_
    exact tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_div_const
      (by norm_num : (0:ℝ) < 2))
  have h0 : Tendsto (fun k => (orbit z k)⁻¹) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_inv]
    exact htop.inv_tendsto_atTop
  have hA := (A_deriv 0).continuousAt.tendsto.comp h0
  rw [A_zero] at hA
  have h := ((tpsi hz).sub_const (B z)).cexp.mul hA
  rw [mul_one] at h
  refine le_of_tendsto (((h.sub_const (A z⁻¹)).norm).mul_const ‖z‖) ?_
  exact Eventually.of_forall fun k => (approx_bound hz k).trans
    (sub_le_self _ (by unfold tailScale; positivity))

end Diag
end
end

/- Moments -/
section
open MeasureTheory Real
noncomputable section
namespace Diag

def profile (s : ℚ) (c : Co) (v : ℝ) := ker (s:ℝ) v * val c (point v)⁻¹

lemma ker_succ (s : ℚ) (v : ℝ) :
    ker ((s:ℝ)+1) v = ker s v * (point v)⁻¹ := by
  have hp : point v ≠ 0 := norm_pos_iff.mp ((point_pos v).trans_le (Complex.re_le_norm _))
  unfold ker ray
  rw [Complex.ofReal_add,Complex.ofReal_one,neg_add,add_mul,Complex.exp_add]
  simp [Complex.exp_neg,Complex.exp_log hp,mul_assoc]

lemma prof_cons (s : ℚ) (a : ℤ) (c : Co) :
    profile s (a::c) = fun v => a * ker s v + profile (s+1) c v := by
  ext v : 1
  simp only [profile,val_cons,Rat.cast_add,Rat.cast_one,ker_succ]
  ring

lemma prof_int {s : ℚ} (hs : 1 < s) (c : Co) :
    Integrable (profile s c) ∧
    (∫ v, profile s c v) = (2*(π:ℂ))*(moment s c:ℂ)/(Gamma (s:ℝ):ℂ) := by
  induction c generalizing s with
  | nil => unfold profile; simp [moment]
  | cons a c ih =>
    obtain ⟨hi,he⟩ := ih (show 1 < s+1 by linarith)
    have hr : 1 < (s:ℝ) := by exact_mod_cast hs
    have hk := (ker_int hr).const_mul (a:ℂ)
    rw [prof_cons]
    refine ⟨hk.add hi, ?_⟩
    rw [integral_add hk hi,integral_const_mul,bromwich hr,he,moment,Rat.cast_add,Rat.cast_one]
    have hpos : 0 < (s:ℝ) := by linarith
    have hsp : (s:ℂ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by linarith)
    have hga : (Gamma (s:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Gamma_pos_of_pos hpos).ne'
    rw [Gamma_add_one hpos.ne']
    push_cast
    field_simp

def model (v : ℝ) := ker (5/3) v * A (point v)⁻¹
def S : ℝ := (moment (5/3) coeffs:ℝ)/scale
lemma model_id : model = fun v => profile (5/3) coeffs v / (scale:ℂ) := by
  ext v : 1
  simp [profile,A,model,mul_div_assoc]

lemma model_int : Integrable model ∧
    (∫ v, model v) = ((2*π*S/Gamma (5/3):ℝ):ℂ) := by
  obtain ⟨hi,he⟩ := prof_int (show 1 < (5/3:ℚ) by norm_num) coeffs
  rw [model_id]
  refine ⟨hi.div_const _, ?_⟩
  rw [integral_div,he,S]
  push_cast
  ring

lemma ker_B (v : ℝ) : ker (5/3) v = Complex.exp (B (point v)) / (point v)^2 := by
  have hp : point v ≠ 0 := norm_pos_iff.mp ((point_pos v).trans_le (Complex.re_le_norm _))
  unfold ker ray B
  rw [← Complex.exp_add,eq_div_iff (pow_ne_zero 2 hp)]
  have he : point v ^ 2 = Complex.exp (2*Complex.log (point v)) := by
    rw [two_mul,Complex.exp_add,Complex.exp_log hp,sq]
  rw [he, ← Complex.exp_add]
  push_cast
  congr 1
  ring

end Diag
end
end

/- Numeric -/
section
open Real
noncomputable section
namespace Diag

def drift : ℝ := log ((π/2)/Real.sqrt 2)/3 + π/6 + π^2/16 - 1/2
def quad : ℝ := (π+3*π^2/8-3)/4

lemma pi_low : 3.1415926535 < π := by linarith [Real.pi_gt_d20]
lemma pi_high : π < 3.1415926536 := by linarith [Real.pi_lt_d20]

set_option maxHeartbeats 800000 in
lemma exp_low : 2.6134562 < exp quad := by
  have ha : 0.96067357 ≤ quad := by unfold quad; nlinarith [pi_low]
  apply lt_of_lt_of_le _ (Real.exp_le_exp.mpr ha)
  have h := Real.exp_bound (by norm_num : |(0.96067357:ℝ)| ≤ 1) (by norm_num : 0 < 13)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith [(abs_le.mp h).1]

set_option maxHeartbeats 800000 in
lemma exp_high : exp quad < 2.6134563 := by
  have ha : quad ≤ 0.96067358 := by unfold quad; nlinarith [pi_high,pi_pos]
  apply lt_of_le_of_lt (Real.exp_le_exp.mpr ha)
  have h := Real.exp_bound (by norm_num : |(0.96067358:ℝ)| ≤ 1) (by norm_num : 0 < 13)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith [(abs_le.mp h).2]

lemma drift_pow : exp drift ^ 6 = π^2/8 * exp quad ^ 4 := by
  have ht : 0 < π/2/Real.sqrt 2 := by positivity
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,
    show (6:ℕ)*drift=(2:ℕ)*log (π/2/Real.sqrt 2)+(4:ℕ)*quad by
      unfold drift quad; push_cast; ring,Real.exp_add,Real.exp_nat_mul,Real.exp_log ht]
  rw [div_pow,Real.sq_sqrt (by norm_num)]
  ring

lemma drift_lt : exp drift ≤ 3 := by
  apply le_of_pow_le_pow_left₀ (show 6 ≠ (0:ℕ) by norm_num) (by norm_num)
  rw [drift_pow]
  calc
    _ ≤ (3.1415926536:ℝ)^2/8 * 2.6134563^4 := by
      have := pi_high.le
      have := exp_high.le
      gcongr
    _ ≤ _ := by norm_num

lemma S_bounds : 1.03195738 < S ∧ S < 1.03195739 := by
  obtain ⟨h1,h2⟩ := small_sum
  have h1' := Rat.cast_lt (K := ℝ) |>.mpr h1
  have h2' := Rat.cast_lt (K := ℝ) |>.mpr h2
  simp only [Rat.cast_div,Rat.cast_pow,Rat.cast_intCast,Rat.cast_ofNat] at h1' h2'
  unfold S
  constructor <;> norm_num <;> linarith

def c₀ : ℝ := 2 * exp drift * S / Gamma (5/3)
lemma c₀_pow : c₀^6 = 8 * π^2 * exp quad^4 * S^6 / Gamma (5/3)^6 := by
  rw [c₀,div_pow,mul_pow,mul_pow,drift_pow]
  ring

lemma c₀_range : 4.492329 < c₀ ∧ c₀ < 4.492331 := by
  have hlo : 0.90274529 < Gamma (5/3) := by linarith [BellQuadrature.gamma_bound.1]
  have hhi : Gamma (5/3) < 0.90274531 := by linarith [BellQuadrature.gamma_bound.2]
  have hg : 0 < Gamma (5/3) := by linarith
  have hs : 0 < S := by linarith [S_bounds.1]
  have hc : 0 < c₀ := by unfold c₀; positivity
  have hp := pi_high.le
  have hp' := pi_low.le
  have he := exp_high.le
  have he' := exp_low.le
  have hs' := S_bounds.1.le
  have hs'' := S_bounds.2.le
  constructor
  · apply lt_of_pow_lt_pow_left₀ 6 hc.le
    rw [c₀_pow]
    calc
      _ < (8:ℝ)*3.1415926535^2*2.6134562^4*1.03195738^6/0.90274531^6 := by norm_num
      _ ≤ _ := by gcongr
  · apply lt_of_pow_lt_pow_left₀ 6 (by norm_num)
    rw [c₀_pow]
    calc
      _ ≤ (8:ℝ)*3.1415926536^2*2.6134563^4*1.03195739^6/0.90274529^6 := by gcongr
      _ < _ := by norm_num

end Diag
end
end

/- Third -/
section
open MeasureTheory Filter Real
open scoped Topology
noncomputable section
namespace Diag

def result (v : ℝ) : ℂ := Complex.exp (ψ (point v)) / (point v)^2

lemma result_gap (v : ℝ) :
    ‖result v - model v‖ ≤ Real.exp 37 * gap * (1 + v^2)⁻¹ := by
  let z := point v
  have hz : 37 ≤ z.re := (point_re v).ge
  have hr : 37 ≤ ‖z‖ := hz.trans (Complex.re_le_norm z)
  have hp : 0 < ‖z‖ := by linarith
  have hk : 1+v^2 ≤ ‖z‖^2 := by simpa [Real.norm_eq_abs] using sq_point v
  have hB : ‖Complex.exp (B z)‖ ≤ Real.exp 37 * ‖z‖ := by
    rw [Complex.norm_exp,B,Complex.add_re,Complex.div_ofNat_re,Complex.log_re,
      show z.re = 37 from point_re v,Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    calc
      _ ≤ Real.exp (Real.log ‖z‖) := Real.exp_le_exp.mpr (by
        linarith [Real.log_nonneg (show 1 ≤ ‖z‖ by linarith)])
      _ = ‖z‖ := Real.exp_log hp
  have hd : result v - model v = Complex.exp (B z) *
      (Complex.exp (ψ z-B z)-A z⁻¹) / z^2 := by
    rw [result,model,ker_B]
    change Complex.exp (ψ z)/z^2 - Complex.exp (B z)/z^2*A z⁻¹ = _
    rw [mul_sub,← Complex.exp_add,add_sub_cancel]
    ring
  rw [hd,norm_div,norm_pow,norm_mul,← div_eq_mul_inv]
  have hh : 0 ≤ gap := by unfold gap; positivity
  refine div_le_div₀ (by positivity) ?_ (by positivity) hk
  calc
    _ ≤ Real.exp 37*‖z‖*‖Complex.exp (ψ z-B z)-A z⁻¹‖ :=
      mul_le_mul_of_nonneg_right hB (norm_nonneg _)
    _ = Real.exp 37 * (‖Complex.exp (ψ z-B z)-A z⁻¹‖*‖z‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (psi_bound hz) (by positivity)

lemma pointwise_limit (v : ℝ) :
    Tendsto (fun n => G (K n) v) atTop (𝓝 ((result v).re / Real.exp 10)) := by
  have hl := phase_lim (point_re v).ge (tpsi (point_re v).ge)
  have h := (Complex.continuous_re.continuousAt.tendsto.comp
    ((Complex.continuous_exp.continuousAt.tendsto.comp hl).div_const ((point v)^2)))
  have he : (Complex.exp (ψ (point v)-10) / (point v)^2).re = (result v).re / Real.exp 10 := by
    rw [Complex.exp_sub, div_right_comm,result,← Complex.div_ofReal_re,Complex.ofReal_exp]
    norm_num
  rw [← he]
  refine (h.comp K_lim).congr' ?_
  filter_upwards [K_lim.eventually (eventually_gt_atTop 0)] with n hn
  exact (G_eq (K n) hn v).symm

lemma result_int : Integrable (fun v => (result v).re) := by
  have hg : Integrable (fun v => (result v).re / Real.exp 10) := by
    have hm : Measurable (fun v => (result v).re / Real.exp 10) :=
      measurable_of_tendsto_metrizable (fun n => measurable_G (K n))
        (tendsto_pi_nhds.mpr pointwise_limit)
    have hb : Integrable boundG :=
      (integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 3/2)
        (by norm_num)).const_mul _
    refine hb.mono' hm.aestronglyMeasurable (Eventually.of_forall fun v =>
      le_of_tendsto (pointwise_limit v).norm ?_)
    exact Eventually.of_forall (fun n => G_bound (K n) v)
  simpa [div_mul_cancel₀ _ (Real.exp_pos 10).ne'] using hg.mul_const (Real.exp 10)

lemma integral_gap :
    |(∫ v, (result v).re) - 2*π*S / Gamma (5/3)| ≤ Real.exp 37*gap*π := by
  have hi : Integrable (fun v => (model v).re) := model_int.1.re
  have hm : (∫ v, (model v).re) = 2*π*S / Gamma (5/3) := by
    have h := integral_re model_int.1
    rw [model_int.2] at h
    exact h
  rw [← hm,← integral_sub result_int hi,← Real.norm_eq_abs]
  have he := (integrable_inv_one_add_sq.const_mul (Real.exp 37*gap))
  have hd : ∀ᵐ v : ℝ, ‖(result v).re - (model v).re‖ ≤ Real.exp 37*gap*(1+v^2)⁻¹ := by
    refine Eventually.of_forall (fun v => ?_)
    rw [Real.norm_eq_abs,← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (result_gap v)
  have h := norm_integral_le_of_norm_le he hd
  rw [integral_const_mul,integral_univ_inv_one_add_sq] at h
  exact h

lemma final_range :
    4.4923 ≤ Real.exp drift * ((∫ v, (result v).re) / π) ∧
    Real.exp drift * ((∫ v, (result v).re) / π) < 4.4924 := by
  have h1 : Real.exp 37 ≤ (3:ℝ)^37 := by
    have h := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le 37
    rw [← Real.exp_nat_mul] at h
    norm_num at h ⊢
    exact h
  have h2 : Real.exp drift * (Real.exp 37 * gap) ≤ 1/10^8 := by
    have hg : 0 ≤ gap := by unfold gap; positivity
    calc
      _ ≤ 3*(3^37*gap) := by have := drift_lt; gcongr
      _ ≤ _ := by norm_num [gap]
  have h3 : |Real.exp drift*((∫ v, (result v).re) / π)-c₀| ≤ 1/10^8 := by
    rw [show Real.exp drift*((∫ v, (result v).re) / π)-c₀ =
        Real.exp drift*(((∫ v, (result v).re)-2*π*S /Gamma (5/3)) / π) by
          unfold c₀; have hp := Real.pi_pos.ne'; field_simp,
        abs_mul,abs_div,abs_of_pos (Real.exp_pos _),abs_of_pos Real.pi_pos]
    calc
      _ ≤ Real.exp drift*(Real.exp 37 * gap * π / π) := by
        have := integral_gap
        gcongr
      _ ≤ _ := by rw [mul_div_cancel_right₀ _ Real.pi_pos.ne']; exact h2
  constructor <;> linarith [c₀_range.1,c₀_range.2,(abs_le.mp h3).1,(abs_le.mp h3).2]

theorem third : OMA.R_oeis_a290354_R1.H3 := by
  intro g hg
  have he : g = fun v => (result v).re / Real.exp 10 := by
    funext v
    exact tendsto_nhds_unique (hg v) (pointwise_limit v)
  have h : Real.exp (drift+10)*((∫ v,g v)/π) = Real.exp drift*((∫ v, (result v).re)/π) := by
    rw [he,integral_div,Real.exp_add]
    have := (Real.exp_pos 10).ne'
    field_simp
  change 4.4923 ≤ Real.exp (drift+10)*((∫ v,g v)/π) ∧
    Real.exp (drift+10)*((∫ v,g v)/π) < 4.4924
  rw [h]
  exact final_range

theorem conditional : OMA.R_oeis_a290354_R1.H1 → type_of% @OMA.S_oeis_a290354.main :=
  fun h => OMA.R_oeis_a290354_R1.main h second third

end Diag
end
end

/- Euler -/
section
open OMA.S_oeis_a290354 OMA.R_oeis_a290354_R1
open Filter MeasureTheory Finset Metric
open scoped Topology
noncomputable section
namespace Diag

def Y (m : ℕ) (z : ℂ) : ℂ := ∑' j : ℕ, (T m (j+1) : ℂ) * z^(j+1)
def F (m : ℕ) (z : ℂ) : ℂ :=
  ∑' j : ℕ, ((cc (T m) (j+1):ℂ) / (j+1)) * z^(j+1)
def D (m : ℕ) (z : ℂ) : ℂ := ∑' j : ℕ, (cc (T m) (j+1):ℂ)*z^j
@[simp] lemma Y_zero (m : ℕ) : Y m 0 = 0 := by simp [Y]
@[simp] lemma F_zero (m : ℕ) : F m 0 = 0 := by simp [F]
@[simp] lemma T_zero (m : ℕ) : T m 0 = 1 := by cases m <;> simp [T,euler,etab]
@[simp] lemma Y_base (z : ℂ) : Y 0 z = z := by
  rw [Y,tsum_eq_single 0]
  · simp [T]
  · intro b hb
    simp [T,hb]

lemma Y_norm_sum (m : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun k : ℕ => ‖(T m k : ℂ) * z^k‖) := by
  obtain ⟨r,hr,h1⟩ := exists_between hz
  refine (analytic m r ((norm_nonneg _).trans_lt hr) h1).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun k => ?_)
  rw [norm_mul,norm_pow]
  gcongr

lemma Y_plus (m : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    Y m z + 1 = ∑' k : ℕ, (T m k : ℂ) * z^k := by
  rw [((Y_norm_sum m hz).of_norm).tsum_eq_zero_add,add_comm]
  simp [Y]

lemma D_norm_sum (m : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun k : ℕ => ‖(cc (T m) (k+1):ℂ) * z^k‖) := by
  obtain ⟨r,hr,h1⟩ := exists_between hz
  have hp := (norm_nonneg _).trans_lt hr
  have h := (summable_nat_add_iff 1).mpr (cc_summable (T m) r hp h1 (analytic m))
  refine (h.div_const r).of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
  rw [norm_mul,norm_pow,pow_succ,← mul_assoc,mul_div_cancel_right₀ _ hp.ne']
  gcongr

lemma deriv_sum {c d : ℕ → ℂ} (he : ∀ k, c k * ((k:ℂ) + 1) = d k)
    (hs : ∀ w : ℂ, ‖w‖ < 1 → Summable fun k => ‖d k * w^k‖)
    {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (fun w => ∑' k, c k * w^(k+1)) (∑' k, d k*z^k) z := by
  obtain ⟨r,hr,h1⟩ := exists_between hz
  have hp := (norm_nonneg _).trans_lt hr
  have hr' : ‖(r:ℂ)‖ = r := by simp [abs_of_pos hp]
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun k w => c k * w^(k+1)) (g' := fun k w => d k * w^k)
    (hs (r:ℂ) (by rwa [hr'])) isOpen_ball (convex_ball (0:ℂ) r).isPreconnected
    (fun k w _ => ?_) (fun k w hw => ?_) (mem_ball_self hp) ?_ (by simpa [mem_ball] using hr)
  · convert! ((hasDerivAt_pow (k+1) w).const_mul (c k)) using 1
    simp [← mul_assoc,he]
  · rw [norm_mul,norm_mul,norm_pow,norm_pow,hr']
    have hw' : ‖w‖ < r := by simpa [mem_ball] using hw
    gcongr
  · simp

lemma F_deriv (m : ℕ) {z : ℂ} (hz : ‖z‖ < 1) : HasDerivAt (F m) (D m z) z := by
  refine deriv_sum (c := fun k => (cc (T m) (k+1):ℂ)/(k+1))
    (d := fun k => (cc (T m) (k+1):ℂ)) ?_ (fun w hw => D_norm_sum m hw) hz
  intro k
  rw [div_mul_cancel₀ _ (by exact_mod_cast (Nat.succ_ne_zero k) : (k:ℂ)+1 ≠ 0)]

def Yd (m k : ℕ) : ℂ := (T (m+1) (k+1):ℂ)*(k+1)

lemma coeff_id (m k : ℕ) (z : ℂ) :
    Yd m k * z^k = ∑ j ∈ range (k+1),
      ((cc (T m) (j+1):ℂ)*z^j)*((T (m+1) (k-j):ℂ)*z^(k-j)) := by
  rw [Yd,mul_comm _ ((k:ℂ)+1),T,← Nat.cast_succ,recurrence,sum_mul]
  refine sum_congr rfl fun j hj => ?_
  have h : j+(k-j) = k := Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hj))
  rw [mul_mul_mul_comm _ (z^j),← pow_add,h]

lemma yd_summable (m : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun k => ‖Yd m k * z^k‖) := by
  have h := summable_norm_sum_mul_range_of_summable_norm (D_norm_sum m hz)
    (Y_norm_sum (m+1) hz)
  exact h.congr (fun k => congrArg norm (coeff_id m k z).symm)

lemma yd_eq (m : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    (∑' k, Yd m k * z^k) = D m z * (Y (m+1) z+1) := by
  rw [Y_plus _ hz,D,tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
    (D_norm_sum m hz) (Y_norm_sum (m+1) hz)]
  exact tsum_congr fun k => coeff_id m k z

lemma Y_deriv (m : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (Y (m+1)) (D m z * (Y (m+1) z+1)) z := by
  rw [← yd_eq m hz]
  unfold Y
  exact deriv_sum (d := Yd m) (c := fun k => (T (m+1) (k+1):ℂ)) (fun k => rfl)
    (fun _ hw => yd_summable m hw) hz

lemma euler_exp (m : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    Y (m+1) z = Complex.exp (F m z)-1 := by
  let f := fun w => (Y (m+1) w+1)*Complex.exp (-F m w)
  have hd (w : ℂ) (hw : w ∈ ball (0:ℂ) 1) : HasDerivAt f 0 w := by
    have ht : ‖w‖ < 1 := by simpa [mem_ball] using hw
    convert! ((Y_deriv m ht).add_const 1).mul ((F_deriv m ht).neg.cexp) using 1
    simp
    ring
  have he := isOpen_ball.eqOn_of_deriv_eq (convex_ball (0:ℂ) 1).isPreconnected
    (f := f) (g := fun _ => (1:ℂ))
    (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
    (differentiableOn_const _) (fun w hw => by rw [(hd w hw).deriv,deriv_const])
    (mem_ball_self (show (0:ℝ) < 1 by norm_num)) (by simp [f])
  have h : f z = 1 := he (by simpa [mem_ball] using hz)
  unfold f at h
  rw [Complex.exp_neg,← div_eq_mul_inv, div_eq_one_iff_eq (Complex.exp_ne_zero _)] at h
  exact eq_sub_of_add_eq h

end Diag
end
end

/- Fubini -/
section
open OMA.S_oeis_a290354 OMA.R_oeis_a290354_R1
open Filter MeasureTheory Finset
open scoped Topology
noncomputable section
namespace Diag

def pair (m : ℕ) (z : ℂ) (p : ℕ × ℕ) : ℂ :=
  if p.2 = 0 then 0 else (T m p.2:ℂ) * z^(p.1*p.2) / p.1

lemma pair_sum (m : ℕ) {z : ℂ} (hz : ‖z‖ < 1) : Summable (pair m z) := by
  have hr : Summable (fun n : ℕ => ‖‖z‖^(n-1)‖) := by
    apply (summable_nat_add_iff 1).mp
    simpa using (summable_geometric_of_lt_one (norm_nonneg _) hz).norm
  have ht := summable_mul_of_summable_norm hr (Y_norm_sum m hz).norm
  apply Summable.of_norm_bounded ht
  rintro ⟨l,d⟩
  simp only [pair,norm_mul,norm_pow]
  split
  · rw [norm_zero]
    positivity
  rename_i hd
  by_cases hl : l = 0
  · simp [hl]; positivity
  have he : l-1+d ≤ l*d := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
    simp
    nlinarith
  rw [norm_div,Complex.norm_natCast,norm_mul,norm_pow]
  calc
    _ ≤ ‖(T m d:ℂ)‖*‖z‖^(l*d) :=
      div_le_self (by positivity) (by exact_mod_cast (show 1 ≤ l by omega))
    _ ≤ ‖(T m d:ℂ)‖*‖z‖^(l-1+d) := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg z) hz.le he) (norm_nonneg _)
    _ = _ := by rw [pow_add]; ring

def term (m : ℕ) (z : ℂ) (n : ℕ) := (cc (T m) n:ℂ) / (n:ℂ) * z^n

open Set in
lemma fiber (m : ℕ) (z : ℂ) (n : ℕ) :
    (∑' p : (fun q : ℕ × ℕ => q.1*q.2) ⁻¹' {n}, pair m z p.val) = term m z n := by
  by_cases hn : n=0
  · subst n
    have h : ∀ p : (fun q : ℕ × ℕ => q.1*q.2) ⁻¹' {0}, pair m z p.val = 0 := by
      rintro ⟨⟨l,d⟩,hp⟩
      have he : l*d=0 := hp
      rcases Nat.mul_eq_zero.mp he with h|h <;> simp [pair,h]
    simp [h,term]
  rw [show (fun p : ℕ × ℕ => p.1*p.2) ⁻¹' {n} = n.divisorsAntidiagonal by ext; simp [hn],
    Finset.tsum_subtype' n.divisorsAntidiagonal (pair m z)]
  unfold term cc
  push_cast
  rw [Finset.sum_div, Finset.sum_mul]
  rw [← Nat.sum_divisorsAntidiagonal' (fun _ d => (d:ℂ) * (T m d:ℂ) / (n:ℂ) * z^n)]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  obtain ⟨ha,hb⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal hp
  have he := (Nat.mem_divisorsAntidiagonal.mp hp).1
  rw [pair,if_neg hb,← he,Nat.cast_mul]
  have h1 : (p.1:ℂ) ≠ 0 := by exact_mod_cast ha
  have h2 : (p.2:ℂ) ≠ 0 := by exact_mod_cast hb
  field_simp

lemma sum_pair (m : ℕ) {z : ℂ} (hz : ‖z‖ < 1) : ∑' p, pair m z p = F m z := by
  have h := (pair_sum m hz).hasSum.tsum_fiberwise (fun p : ℕ × ℕ => p.1*p.2)
  simp_rw [fiber] at h
  rw [← h.tsum_eq,h.summable.tsum_eq_zero_add]
  simp [term,F]

lemma row (m : ℕ) {z : ℂ} (hz : ‖z‖ < 1) (l : ℕ) :
    ∑' d, pair m z (l,d) = Y m (z^l)/l := by
  rw [((pair_sum m hz).prod_factor l).tsum_eq_zero_add,Y,← tsum_div_const]
  simp [pair,pow_mul]

lemma norm_series (m : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun l : ℕ => Y m (z^l)/l) := by
  simp_rw [← row m hz]
  exact (pair_sum m hz).prod

def extra (m : ℕ) (z : ℂ) := ∑' j : ℕ, Y m (z^(j+2))/((j:ℂ)+2)
lemma extra_sum (m : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun j : ℕ => Y m (z^(j+2))/((j:ℂ)+2)) := by
  simpa using (summable_nat_add_iff 2).mpr (norm_series m hz)

lemma next (m : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    Y (m+1) z = Complex.exp (Y m z + extra m z) - 1 := by
  rw [euler_exp m hz,← sum_pair m hz,(pair_sum m hz).tsum_prod]
  simp_rw [row m hz]
  rw [(norm_series m hz).sum_add_tsum_nat_add 2 |>.symm]
  norm_num [extra,Finset.sum_range_succ]

end Diag
end
end

/- Small -/
section
open Filter
noncomputable section
namespace Diag

def rest (m k : ℕ) (z : ℂ) := ∑' j : ℕ, Y m (z^(j+k))/((j:ℂ)+k)
lemma rest_summable (m k : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun j : ℕ => Y m (z^(j+k))/((j:ℂ)+k)) := by
  simpa using (summable_nat_add_iff k).mpr (norm_series m hz)

lemma rest_split (m k : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    rest m k z = Y m (z^k)/k + rest m (k+1) z := by
  rw [rest,(rest_summable m k hz).tsum_eq_zero_add,rest]
  simp [add_assoc,add_comm 1,add_comm (1:ℂ)]

lemma rest2 (m : ℕ) (z : ℂ) : extra m z = rest m 2 z := by simp [extra,rest]

lemma rest_bound (m k : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1/2) (hk : 1 ≤ k)
    (h : ∀ l : ℕ, k ≤ l → ‖Y m (z^l)‖ ≤ 2*‖z^l‖) :
    ‖rest m k z‖ ≤ 4*‖z‖^k := by
  have hr : ‖z‖ < 1 := by linarith
  have hs := summable_geometric_of_lt_one (norm_nonneg z) hr
  rw [rest]
  refine (norm_tsum_le_tsum_norm (rest_summable m k hr).norm).trans ?_
  calc
    _ ≤ ∑' j : ℕ, 2*‖z‖^k*‖z‖^j := by
      refine (rest_summable m k hr).norm.tsum_le_tsum (fun j => ?_) (hs.mul_left _)
      rw [norm_div,← Nat.cast_add,Complex.norm_natCast]
      have ht : (1:ℝ) ≤ ((j+k:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ j+k by omega)
      refine (div_le_self (norm_nonneg _) ht).trans ?_
      simpa [norm_pow,pow_add,mul_comm,mul_left_comm,mul_assoc] using h (j+k) (by omega)
    _ ≤ _ := by
      rw [tsum_mul_left,tsum_geometric_of_lt_one (norm_nonneg z) hr]
      have ht : (1-‖z‖)⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
      linarith [mul_le_mul_of_nonneg_left ht (pow_nonneg (norm_nonneg z) k)]

def Tiny (m : ℕ) (z : ℂ) : Prop := ((m:ℝ)+1)*‖z‖ ≤ 1/100
lemma Tiny.small {m : ℕ} {z : ℂ} (h : Tiny m z) : ‖z‖ ≤ 1/100 := by
  unfold Tiny at h
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (norm_nonneg z)]

lemma Tiny.pow {m : ℕ} {z : ℂ} (h : Tiny m z) {l : ℕ} (hl : 1 ≤ l) : Tiny m (z^l) := by
  unfold Tiny
  rw [norm_pow]
  refine le_trans ?_ h
  exact mul_le_mul_of_nonneg_left
    (pow_le_of_le_one (norm_nonneg z) (by linarith [h.small]) (by omega)) (by positivity)

lemma Tiny.prev {m : ℕ} {z : ℂ} (h : Tiny (m+1) z) : Tiny m z := by
  unfold Tiny at *
  push_cast at h
  linarith [norm_nonneg z]

lemma Y_first (m : ℕ) {z : ℂ} (h : Tiny m z) :
    ‖Y m z-z‖ ≤ 20*m*‖z‖^2 ∧ ‖Y m z‖ ≤ 2*‖z‖ := by
  induction m generalizing z with
  | zero => simp [Y_base]; linarith [norm_nonneg z]
  | succ m ih =>
    have hr := h.small
    have hz := norm_nonneg z
    have hu : ‖extra m z‖ ≤ 4*‖z‖^2 := by
      rw [rest2]
      exact rest_bound m 2 (by linarith) (by omega)
        (fun l hl => (ih (h.prev.pow (by omega : 1 ≤ l))).2)
    obtain ⟨hd,hy⟩ := ih h.prev
    have ha : ‖Y m z + extra m z‖ ≤ 3*‖z‖ :=
      (norm_add_le _ _).trans (by nlinarith)
    have he := Complex.norm_exp_sub_one_sub_id_le
      (show ‖Y m z + extra m z‖ ≤ 1 by linarith)
    have he' := pow_le_pow_left₀ (norm_nonneg _) ha 2
    have hs : ‖Y (m+1) z-z‖ ≤ 20*(m+1:ℕ)*‖z‖^2 := by
      rw [next m (by linarith : ‖z‖<1),Nat.cast_succ]
      generalize Y m z = y, extra m z = u at he he' hd hu ⊢
      rw [show Complex.exp (y+u)-1-z = Complex.exp (y+u)-1-(y+u)+(y-z)+u by ring]
      refine (norm_add_le _ _).trans ?_
      linarith [norm_add_le (Complex.exp (y+u)-1-(y+u)) (y-z),sq_nonneg ‖z‖]
    refine ⟨hs,?_⟩
    unfold Tiny at h
    nlinarith [norm_sub_norm_le (Y (m+1) z) z,mul_le_mul_of_nonneg_right h hz,
      sq_nonneg ‖z‖]

lemma extra_bound (m : ℕ) {z : ℂ} (h : Tiny m (z^2)) (hr : ‖z‖ ≤ 1/2) :
    ‖extra m z‖ ≤ 4*‖z‖^2 := by
  rw [rest2]
  refine rest_bound m 2 hr (by norm_num) (fun l hl => (Y_first m ?_).2)
  unfold Tiny
  rw [norm_pow]
  refine le_trans ?_ h
  rw [norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg z) (by linarith) hl)
    (by positivity)

lemma exp3 {a : ℂ} (ha : ‖a‖ ≤ 1) :
    ‖Complex.exp a - 1 - a - a^2/2‖ ≤ ‖a‖^3 := by
  have h := Complex.exp_bound ha (show 0<3 by norm_num)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  rw [show Complex.exp a-1-a-a^2/2=Complex.exp a-(1+a+a^2/2) by ring]
  linarith [pow_nonneg (norm_nonneg a) 3]

lemma exp4 {a : ℂ} (ha : ‖a‖ ≤ 1) :
    ‖Complex.exp a - 1 - a - a^2/2 - a^3/6‖ ≤ ‖a‖^4 := by
  have h := Complex.exp_bound ha (show 0<4 by norm_num)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  rw [show Complex.exp a-1-a-a^2/2-a^3/6=Complex.exp a-(1+a+a^2/2+a^3/6) by ring]
  linarith [pow_nonneg (norm_nonneg a) 4]

lemma Y_second (m : ℕ) {z : ℂ} (h : Tiny m z) :
    ‖Y m z-z-m*z^2‖ ≤ 100*(m:ℝ)^2*‖z‖^3 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hr := h.small
    have hz := norm_nonneg z
    have h0 : (m:ℝ)*‖z‖ ≤ 1/100 := by
      have h1 := h.prev
      unfold Tiny at h1
      linarith
    have ht := h.prev.pow (by norm_num : 1≤2)
    have hu := extra_bound m ht (by linarith)
    have hr3 : ‖rest m 3 z‖ ≤ 4 * ‖z‖^3 :=
      rest_bound m 3 (by linarith) (by norm_num)
        (fun l hl => (Y_first m (h.prev.pow (by omega : 1≤l))).2)
    have hu' : ‖extra m z-z^2/2‖ ≤ 5*‖z‖^3 := by
      rw [rest2,rest_split m 2 (by linarith),Nat.cast_ofNat,
        show Y m (z^2)/2+rest m (2+1) z-z^2/2=(Y m (z^2)-z^2)/2+rest m 3 z by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_div,Complex.norm_ofNat]
      have ha := (Y_first m ht).1
      rw [norm_pow] at ha
      linarith [mul_le_mul_of_nonneg_right h0 (pow_nonneg hz 3),pow_nonneg hz 3]
    obtain ⟨hd,hy⟩ := Y_first m h.prev
    let a := Y m z+extra m z
    have ha : ‖a‖ ≤ 3*‖z‖ := (norm_add_le _ _).trans (by nlinarith)
    have hb : ‖a-z‖ ≤ (20*m+4)*‖z‖^2 := by
      rw [show a-z=(Y m z-z)+extra m z by unfold a; ring]
      exact (norm_add_le _ _).trans (by linarith)
    have hc : ‖(a-z)*(a+z)/2‖ ≤ (40*m+8)*‖z‖^3 := by
      rw [norm_div,norm_mul,Complex.norm_ofNat]
      have h1 : ‖a+z‖ ≤ 4*‖z‖ := (norm_add_le _ _).trans (by linarith)
      linarith [mul_le_mul hb h1 (norm_nonneg _) (by positivity)]
    have he : ‖Complex.exp a-1-a-a^2/2‖ ≤ (3*‖z‖)^3 :=
      (exp3 (by linarith)).trans (pow_le_pow_left₀ (norm_nonneg _) ha 3)
    have heq : Y (m+1) z-z-(m+1:ℕ)*z^2 = (Complex.exp a-1-a-a^2/2) +
        ((a-z)*(a+z)/2 + (extra m z-z^2/2)) + (Y m z-z-m*z^2) := by
      rw [next m (by linarith : ‖z‖<1)]
      unfold a
      push_cast
      ring
    rw [heq,Nat.cast_succ]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add_left (norm_add_le _ _) _).trans ?_
    have hu2 := norm_add_le ((a-z)*(a+z)/2) (extra m z-z^2/2)
    linarith [ih h.prev,pow_nonneg hz 3, mul_nonneg (Nat.cast_nonneg (α := ℝ) m)
      (pow_nonneg hz 3)]

lemma extra_fine (m : ℕ) {z : ℂ} (h : Tiny m (z^2)) (hr : ‖z‖ ≤ 1/2)
    (hm : (m:ℝ)*‖z‖ ≤ 4) :
    ‖extra m z - z^2/2 - z^3*(1/3+m*z/2)‖ ≤ 1000*‖z‖^4 := by
  have hz : ‖z‖ < 1 := by linarith
  have ht (l : ℕ) (hl : 2≤l) : Tiny m (z^l) := by
    unfold Tiny
    rw [norm_pow]
    refine le_trans ?_ h
    rw [norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg z) hz.le hl) (by positivity)
  have hr4 := rest_bound m 4 hr (by norm_num)
    (fun l hl => (Y_first m (ht l (by omega))).2)
  have ha := Y_second m h
  have hb := (Y_first m (ht 3 (by norm_num))).1
  rw [norm_pow] at ha hb
  have h0 : 0 ≤ (m:ℝ)*‖z‖ := by positivity
  have h1 : ‖(Y m (z^2)-z^2-m*(z^2)^2)/2‖ ≤ 800*‖z‖^4 := by
    rw [norm_div,Complex.norm_ofNat]
    linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hm 2)
      (pow_nonneg (norm_nonneg z) 4)]
  have h2 : ‖(Y m (z^3)-z^3)/3‖ ≤ 20*‖z‖^4 := by
    rw [norm_div,Complex.norm_ofNat]
    have h3 : (m:ℝ)*‖z‖^2 ≤ 2 := by nlinarith [norm_nonneg z]
    linarith [mul_le_mul_of_nonneg_right h3 (pow_nonneg (norm_nonneg z) 4),
      pow_nonneg (norm_nonneg z) 4]
  rw [show extra m z - z^2/2 - z^3*(1/3+m*z/2)=
      (Y m (z^2)-z^2-m*(z^2)^2)/2+((Y m (z^3)-z^3)/3+rest m 4 z) by
        rw [rest2,rest_split m 2 hz,rest_split m 3 hz]
        norm_num
        ring]
  refine (norm_add_le _ _).trans ?_
  linarith [norm_add_le ((Y m (z^3)-z^3)/3) (rest m 4 z),pow_nonneg (norm_nonneg z) 4]
end Diag
end
end

/- Trig -/
section
open Complex
noncomputable section
namespace Diag

def T₀ : ℝ := Real.pi/2
def d (t : ℂ) := (T₀:ℂ)-t
def q (t : ℂ) := 1 - sin t
def p (t : ℂ) := cos t
def v (t : ℂ) := sin (d t / 2)

lemma T₀_range : 1 < T₀ ∧ T₀ < 7/4 := by
  unfold T₀
  constructor <;> linarith [Real.pi_gt_d2,Real.pi_lt_d2]

lemma Tnorm : ‖(T₀:ℂ)‖ = T₀ := by
  rw [norm_real,Real.norm_of_nonneg (by linarith [T₀_range.1])]

lemma dnonzero {t : ℂ} (ht : ‖t‖ < T₀) : d t ≠ 0 := by
  have h := norm_sub_norm_le (T₀:ℂ) t
  rw [Tnorm] at h
  exact norm_pos_iff.mp (by unfold d; linarith)

lemma dlt {t : ℂ} (ht : ‖t‖ < T₀) : ‖d t‖ < 4 := by
  have h := norm_sub_le (T₀:ℂ) t
  rw [Tnorm] at h
  unfold d
  linarith [T₀_range.2]

lemma p_eq (t : ℂ) : p t = sin (d t) := by
  unfold p d T₀
  push_cast
  rw [sin_pi_div_two_sub]

lemma q_eq (t : ℂ) : q t = 1 - cos (d t) := by
  unfold q d T₀
  push_cast
  rw [cos_pi_div_two_sub]

lemma q_sq (t : ℂ) : q t = 2*v t^2 := by
  rw [q_eq,v,show cos (d t)=1-2*sin (d t/2)^2 by rw [← Complex.cos_two_mul_eq_one_sub]; ring_nf]
  ring

lemma pq (t : ℂ) : p t ^ 2 = q t * (2-q t) := by
  unfold p q
  rw [Complex.cos_sq']
  ring

lemma sc_small {z : ℂ} (h : ‖z‖ ≤ 1) : ‖sin z-z‖ ≤ ‖z‖^3/4 ∧
    ‖cos z-1‖ ≤ (3/5)*‖z‖^2 := by
  constructor
  · rw [show sin z-z=sin z-(z-z^3/6)-z^3/6 by ring]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_div,norm_pow,Complex.norm_ofNat]
    have he := pow_le_pow_of_le_one (norm_nonneg z) h (show 3≤5 by norm_num)
    linarith [Complex.sin_bound h,pow_nonneg (norm_nonneg z) 3]
  · rw [show cos z-1=cos z-(1-z^2/2)-z^2/2 by ring]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_div,norm_pow,Complex.norm_ofNat]
    have he := pow_le_pow_of_le_one (norm_nonneg z) h (show 2≤4 by norm_num)
    linarith [Complex.cos_bound h,sq_nonneg ‖z‖]

lemma v_bounds {t : ℂ} (ht : ‖t‖ < T₀) :
    ‖d t‖/10 ≤ ‖v t‖ ∧ ‖v t‖ ≤ 2*‖d t‖ ∧ ‖cos (d t/2)‖ ≤ 10 := by
  let w := d t/4
  have he : ‖w‖ = ‖d t‖/4 := by rw [show w=d t/4 from rfl,norm_div,Complex.norm_ofNat]
  have hw : ‖w‖ ≤ 1 := by linarith [dlt ht]
  have hs := (sc_small hw).1
  have hc := (sc_small hw).2
  have h3 := pow_le_of_le_one (norm_nonneg w) hw (show 3≠0 by norm_num)
  have h2 := pow_le_of_le_one (norm_nonneg w) hw (show 2≠0 by norm_num)
  have hu : ‖sin w‖ ≤ 2*‖w‖ := by linarith [norm_sub_norm_le (sin w) w,norm_nonneg w]
  have hl : 3/4*‖w‖ ≤ ‖sin w‖ := by
    rw [norm_sub_rev] at hs
    linarith [norm_sub_norm_le w (sin w)]
  have hu' : ‖cos w‖ ≤ 2 := by linarith [norm_sub_norm_le (cos w) 1,norm_one (α := ℂ)]
  have hl' : 2/5 ≤ ‖cos w‖ := by
    rw [norm_sub_rev] at hc
    linarith [norm_sub_norm_le 1 (cos w),norm_one (α := ℂ)]
  unfold v
  rw [show d t / 2=2*w by unfold w; ring,Complex.sin_two_mul,Complex.cos_two_mul,
    norm_mul,norm_mul,Complex.norm_ofNat]
  refine ⟨?_,?_,?_⟩
  · nlinarith [mul_le_mul hl hl' (by norm_num) (norm_nonneg _),norm_nonneg w]
  · nlinarith [mul_le_mul hu hu' (norm_nonneg _) (by positivity)]
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,norm_pow,Complex.norm_ofNat,norm_one]
    nlinarith [norm_nonneg (cos w)]

lemma qlower {t : ℂ} (ht : ‖t‖ < T₀) : ‖d t‖^2/50 ≤ ‖q t‖ := by
  rw [q_sq,norm_mul,norm_pow,Complex.norm_ofNat]
  nlinarith [pow_le_pow_left₀ (by positivity) (v_bounds ht).1 2]

lemma qnonzero {t : ℂ} (ht : ‖t‖ < T₀) : q t ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by have := dnonzero ht; positivity) (qlower ht))
lemma qupper {t : ℂ} (ht : ‖t‖ < T₀) : ‖q t‖ ≤ 8 * ‖d t‖^2 := by
  rw [q_sq,norm_mul,norm_pow,Complex.norm_ofNat]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) (v_bounds ht).2.1 2]
lemma pupper {t : ℂ} (ht : ‖t‖ < T₀) : ‖p t‖ ≤ 40 * ‖d t‖ := by
  rw [p_eq,show sin (d t)=2*v t*cos (d t/2) by
    rw [v,← Complex.sin_two_mul]; ring_nf,norm_mul,norm_mul,Complex.norm_ofNat]
  have h := v_bounds ht
  nlinarith [mul_le_mul h.2.1 h.2.2 (norm_nonneg _) (by positivity)]

lemma vpos {t : ℂ} (ht : ‖t‖ < T₀) : 0 < (v t).re := by
  unfold v
  have hs (z : ℂ) : (sin z).re = Real.sin z.re * Real.cosh z.im := by
    conv_lhs => rw [← Complex.re_add_im z, sin_add, cos_mul_I, sin_mul_I]
    simp [mul_re,mul_im,Complex.sin_ofReal_re]
  rw [hs]
  apply mul_pos _ (Real.cosh_pos _)
  apply Real.sin_pos_of_pos_of_lt_pi
  · rw [div_ofNat_re,d,sub_re,ofReal_re]
    linarith [re_le_norm t]
  · rw [div_ofNat_re,d,sub_re,ofReal_re]
    unfold T₀ at *
    linarith [(abs_le.mp (abs_re_le_norm t)).1,norm_nonneg t]

end Diag
end
end

/- Cost -/
section
open Complex Set Filter Metric
noncomputable section
namespace Diag

def R (t : ℂ) := (p t-1)/3 + t/3 + t^2/4 + t*p t/2 - sin t/6
def cost (t : ℂ) := (log (v t)-log (v 0))/3 + R t
def R₁ (t : ℂ) := p t/3 + q t*(1/3+t/2)
def C₁ (t : ℂ) := -(p t/q t)/6 + R₁ t
def C₂ (t : ℂ) := -(1/q t)/6 + (q t-1)/3 - p t*(1/3+t/2)+q t/2

@[simp] lemma R_zero : R 0 = 0 := by simp [R,p]
@[simp] lemma cost_zero : cost 0 = 0 := by simp [cost]
lemma v_zero : v 0 = ((Real.sqrt 2 / 2:ℝ):ℂ) := by
  unfold v d T₀
  rw [sub_zero,← ofReal_ofNat,← ofReal_div,← ofReal_sin,
    show Real.pi/2/2=Real.pi/4 by ring,Real.sin_pi_div_four]
lemma R_T : R T₀ = ((Real.pi/6+Real.pi^2/16-1/2:ℝ):ℂ) := by
  unfold R p T₀
  push_cast
  rw [Complex.cos_pi_div_two,Complex.sin_pi_div_two]
  ring

lemma p' (t : ℂ) : HasDerivAt p (q t-1) t := by
  simpa [p,q] using! Complex.hasDerivAt_cos t
lemma q' (t : ℂ) : HasDerivAt q (-p t) t := by
  simpa [p,q] using! (Complex.hasDerivAt_sin t).const_sub 1
lemma v' (t : ℂ) : HasDerivAt v (-cos (d t/2)/2) t := by
  convert! ((((hasDerivAt_id' t).const_sub (T₀:ℂ)).div_const 2).csin) using 1
  unfold d
  ring

lemma R' (t : ℂ) : HasDerivAt R (R₁ t) t := by
  have h := hasDerivAt_id' t
  convert! ((((((p' t).sub_const 1).div_const 3).add (h.div_const 3)).add
    ((h.pow 2).div_const 4)).add ((h.mul (p' t)).div_const 2)).sub
    ((Complex.hasDerivAt_sin t).div_const 6) using 1
  unfold R₁ p
  ring

lemma cost' {t : ℂ} (ht : ‖t‖<T₀) : HasDerivAt cost (C₁ t) t := by
  have hv := (v' t).clog (Or.inl (vpos ht))
  convert! (((hv.sub_const (log (v 0))).div_const 3).add (R' t)) using 1
  have hne : v t ≠ 0 := by intro h; have := vpos ht; rw [h,zero_re] at this; linarith
  have hid : p t=2*v t*cos (d t/2) := by
    rw [v,p_eq,← Complex.sin_two_mul]
    ring_nf
  rw [C₁,hid,q_sq]
  field_simp
  ring

lemma C₁' {t : ℂ} (ht : ‖t‖<T₀) : HasDerivAt C₁ (C₂ t) t := by
  have hn := qnonzero ht
  have h : HasDerivAt (fun z => p z/q z) (1/q t) t := by
    convert! (p' t).div (q' t) hn using 1
    field_simp
    linear_combination -pq t
  convert! (h.neg.div_const 6).add (((p' t).div_const 3).add
    ((q' t).mul (((hasDerivAt_id' t).div_const 2).const_add (1/3:ℂ)))) using 1
  unfold C₂
  ring

lemma pq_abs {t : ℂ} (ht : ‖t‖<T₀) : ‖p t‖ ≤ 160 ∧ ‖q t‖ ≤ 128 := by
  constructor <;> nlinarith [pupper ht,qupper ht,dlt ht,norm_nonneg (d t)]
lemma fac_abs {t : ℂ} (ht : ‖t‖<T₀) : ‖1/3+t/2‖ ≤ 2 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_div,norm_div,norm_one,Complex.norm_ofNat,Complex.norm_ofNat]
  linarith [T₀_range.2]

lemma R₁_bound {t : ℂ} (ht : ‖t‖<T₀) : ‖R₁ t‖ ≤ 400 := by
  unfold R₁
  refine (norm_add_le _ _).trans ?_
  rw [norm_div,norm_mul,Complex.norm_ofNat]
  linarith [(pq_abs ht).1, mul_le_mul (pq_abs ht).2 (fac_abs ht) (norm_nonneg _) (by norm_num)]

lemma C₂_bound {t : ℂ} (ht : ‖t‖ < T₀) : ‖C₂ t‖ ≤ 10^5 / ‖d t‖^2 := by
  have hr := norm_pos_iff.mpr (dnonzero ht)
  have hc : 1 / ‖q t‖ ≤ 50 / ‖d t‖^2 := by
    rw [div_le_div_iff₀ (norm_pos_iff.mpr (qnonzero ht)) (by positivity)]
    linarith [qlower ht]
  have hq : ‖q t-1‖ ≤ 129 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    linarith [(pq_abs ht).2]
  have ha : ‖p t*(1/3+t/2)‖ ≤ 320 := by
    rw [norm_mul]
    exact (mul_le_mul (pq_abs ht).1 (fac_abs ht) (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have he : ‖C₂ t‖ ≤ (50 / ‖d t‖^2)/6 + 500 := by
    rw [C₂]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add_left (norm_sub_le _ _) _).trans ?_
    refine (add_le_add_left (add_le_add_left (norm_add_le _ _) _) _).trans ?_
    simp only [norm_div,norm_neg,norm_one,Complex.norm_ofNat]
    linarith [(pq_abs ht).2]
  refine he.trans ?_
  field_simp
  nlinarith [dlt ht]

lemma cost_rem {t x : ℂ} (ht : ‖t‖ < T₀) (hu : ‖t+x‖ < T₀)
    (hx : ‖x‖ ≤ ‖d t‖/2) : ‖cost (t+x)-cost t-x*C₁ t‖ ≤ 10^6*(‖x‖/‖d t‖)^2 := by
  let s := ball (0:ℂ) T₀ ∩ closedBall t ‖x‖
  have hc : Convex ℝ s := (convex_ball _ _).inter (convex_closedBall _ _)
  have h0 : t ∈ s := ⟨by simpa [mem_ball] using ht,mem_closedBall_self (norm_nonneg _)⟩
  have h1 : t+x ∈ s := ⟨by simpa [mem_ball] using hu,by simp [mem_closedBall,dist_eq_norm]⟩
  have h2 (z : ℂ) (hz : z ∈ s) : ‖z‖ < T₀ := by simpa [mem_ball] using hz.1
  have h3 (z : ℂ) (hz : z ∈ s) : ‖z-t‖ ≤ ‖x‖ := by simpa [mem_closedBall,dist_eq_norm] using hz.2
  have h4 (z : ℂ) (hz : z ∈ s) : ‖C₂ z‖ ≤ 10^6 / ‖d t‖^2 := by
    have hr := norm_pos_iff.mpr (dnonzero (h2 z hz))
    have hr' := norm_pos_iff.mpr (dnonzero ht)
    have h5 := norm_sub_norm_le (d t) (d z)
    rw [show d t-d z=z-t by unfold d; ring] at h5
    refine (C₂_bound (h2 z hz)).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h6 : ‖d t‖ ≤ 2*‖d z‖ := by linarith [h3 z hz]
    nlinarith [pow_le_pow_left₀ hr'.le h6 2]
  have h5 (z : ℂ) (hz : z ∈ s) :
      ‖C₁ z-C₁ t‖ ≤ 10^6 / ‖d t‖^2 * ‖x‖ := by
    refine (hc.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w hw => (C₁' (h2 w hw)).hasDerivWithinAt) h4 h0 hz).trans ?_
    exact mul_le_mul_of_nonneg_left (h3 z hz) (by positivity)
  have h6 := hc.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z => cost z - z*C₁ t) (f' := fun z => C₁ z-C₁ t)
    (fun z hz => (show HasDerivAt (fun z => cost z-z*C₁ t) (C₁ z-C₁ t) z by
      simpa using! (cost' (h2 z hz)).sub ((hasDerivAt_id' z).mul_const (C₁ t))).hasDerivWithinAt)
    h5 h0 h1
  rw [show cost (t+x)-cost t-x*C₁ t = cost (t+x)-(t+x)*C₁ t-(cost t-t*C₁ t) by ring]
  refine h6.trans ?_
  rw [add_sub_cancel_left,div_pow]
  apply le_of_eq
  ring

end Diag
end
end

/- Bounds -/
section
namespace Diag

/-- A norm bound with an inferred right hand side for finite polynomial expressions. -/
class QB (x : ℂ) (b : outParam ℝ) : Prop where
  le : ‖x‖ ≤ b

namespace QB
variable {x y : ℂ} {a b : ℝ}
scoped instance mul [hx : QB x a] [hy : QB y b] : QB (x*y) (a*b) :=
  ⟨by rw [norm_mul]; exact mul_le_mul hx.le hy.le (norm_nonneg _) ((norm_nonneg _).trans hx.le)⟩
scoped instance add [hx : QB x a] [hy : QB y b] : QB (x+y) (a+b) :=
  ⟨(norm_add_le _ _).trans (add_le_add hx.le hy.le)⟩
scoped instance sub [hx : QB x a] [hy : QB y b] : QB (x-y) (a+b) :=
  ⟨(norm_sub_le _ _).trans (add_le_add hx.le hy.le)⟩
scoped instance neg [hx : QB x a] : QB (-x) a := ⟨by rw [norm_neg]; exact hx.le⟩
scoped instance pow [hx : QB x a] (n : ℕ) : QB (x^n) (a^n) :=
  ⟨by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg x) hx.le n⟩
scoped instance one : QB 1 1 := ⟨by simp⟩
scoped instance ofNat (n : ℕ) [n.AtLeastTwo] : QB (ofNat(n)) (ofNat(n)) :=
  ⟨by rw [Complex.norm_ofNat]⟩
scoped instance divNat (n : ℕ) [n.AtLeastTwo] [hx : QB x a] : QB (x/ofNat(n)) (a/ofNat(n)) :=
  ⟨by rw [norm_div,Complex.norm_ofNat]; exact div_le_div_of_nonneg_right hx.le (by rw [← Complex.norm_ofNat]; exact norm_nonneg _)⟩

theorem bound [h : QB x a] (H : a ≤ b) : ‖x‖ ≤ b := h.le.trans H

end QB
end Diag
end

/- Local -/
section
open scoped Diag.QB
noncomputable section
namespace Diag

/-- Remove a bounded remainder by division, including at possible zeroes. -/
lemma rem_exists {z w : ℂ} {M : ℝ} (hm : 0 ≤ M) (h : ‖z‖ ≤ ‖w‖*M) :
    ∃ b : ℂ, ‖b‖ ≤ M ∧ z=w*b := by
  by_cases hw : w=0
  · subst w
    have : z=0 := norm_le_zero_iff.mp (by simpa using h)
    exact ⟨0,by simpa using hm,by simp [this]⟩
  refine ⟨z/w,?_,by field_simp⟩
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr hw)]
  linarith

set_option maxHeartbeats 800000 in
lemma y_expansion (r s w y d f b u : ℂ) (hrs : r=w*s)
    (hr : ‖r‖ ≤ 1/10^10) (hs : ‖s‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hy : ‖y‖ ≤ 2000) (hd : ‖d‖ ≤ 4) (hf : ‖f‖ ≤ 2) (hb : ‖b‖ ≤ 10^6)
    (hu : ‖u‖ ≤ 1000) :
    ∃ L : ℂ, ‖L‖ ≤ 10^30 ∧
      Complex.exp (r*(y+w*b)+(r*d)^2/2+(r*d)^3*f+(r*d)^4*u)-1 =
      r*(y+w*b)+r^2*((y^2+d^2)/2+
        w*(y*b+s*(y^3/6+y*d^2/2+d^3*f))+w^2*L) := by
  have : QB r 1 := ⟨by linarith⟩
  have : QB s 1 := ⟨hs⟩
  have : QB w 1 := ⟨hw⟩
  have : QB y 2000 := ⟨hy⟩
  have : QB d 4 := ⟨hd⟩
  have : QB f 2 := ⟨hf⟩
  have : QB b (10^6) := ⟨hb⟩
  have : QB u 1000 := ⟨hu⟩
  let D := d^2/2 + r*d^3*f + r^2*d^4*u
  let Z := b+s*D
  let I := y+w*Z
  have hD : QB D (10^6) := ⟨by unfold D; exact QB.bound (by norm_num)⟩
  have hZ : QB Z (2*10^6) := ⟨by unfold Z; exact QB.bound (by norm_num)⟩
  have hI : QB I (3*10^6) := ⟨by unfold I; exact QB.bound (by norm_num)⟩
  have hn : ‖r*I‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_mul hr hI.le (norm_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨R,hR,hE⟩ := rem_exists (w := (r*I)^4) (by norm_num : (0:ℝ)≤1)
    (by simpa using exp4 hn : ‖Complex.exp (r*I)-1-r*I-(r*I)^2/2-(r*I)^3/6‖ ≤ ‖(r*I)^4‖*1)
  have : QB R 1 := ⟨hR⟩
  let L := s^2*d^4*u + y*s^2*(d^3*f+r*d^4*u)+Z^2/2+
    s*Z*(I^2+I*y+y^2)/6+s^2*I^4*R
  refine ⟨L,by unfold L; exact QB.bound (by norm_num), ?_⟩
  have he : r*(y+w*b)+(r*d)^2/2+(r*d)^3*f+(r*d)^4*u=r*I := by
    unfold I Z D
    rw [hrs]
    ring
  rw [he]
  have hI3 : I^3=y^3+w*Z*(I^2+I*y+y^2) := by
    rw [show w*Z=I-y by unfold I; ring]
    ring
  have hI2 : I^2=y^2+2*w*Z*y+w^2*Z^2 := by unfold I; ring
  have hZI : r*I=r*(y+w*b)+r^2*D := by unfold I Z; rw [hrs]; ring
  rw [mul_pow _ I 2,mul_pow _ I 3,mul_pow _ I 4,hI2,hI3] at hE
  rw [hZI] at hE ⊢
  unfold L
  have hZ1 : Z=b+s*d^2/2+w*s^2*(d^3*f+r*d^4*u) := by unfold Z D; rw [hrs]; ring
  have hD1 : D=d^2/2+r*d^3*f+r^2*d^4*u := rfl
  rw [hD1] at hE ⊢
  rw [hrs] at hE ⊢
  rw [hrs] at hZ1
  linear_combination hE + w^3*s^2*y*hZ1

set_option maxHeartbeats 700000 in
lemma local_cancel (r s w y d f b A B α β U L C : ℂ)
    (hrs : r=w*s) (hyB : y*A=B) (hyq : y*B=2-d^2*A)
    (hs : ‖s‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hy : ‖y‖ ≤ 2000) (hd : ‖d‖ ≤ 4) (hf : ‖f‖ ≤ 2) (hb : ‖b‖ ≤ 10^6)
    (hA : ‖A‖ ≤ 8) (hB : ‖B‖ ≤ 40) (ha : ‖α‖ ≤ 10^8)
    (hβ : ‖β‖ ≤ 10^8) (hU : ‖U‖ ≤ 10^6) (hL : ‖L‖ ≤ 10^30) :
    let Z := r*(y+w*b)
    let Z₁ := Z+r^2*((y^2+d^2)/2 + w*(y*b+s*(y^3/6+y*d^2/2+d^3*f))+w^2*L)
    let A₁ := A-r*B+r^2*(1-d^2*A)/2+r^3*α
    let B₁ := B+r*(d^2*A-1)-r^2*d^2*B/2+r^3*β
    let Cn := C+r*(-y/6+d^2*B/3+d^3*A*f)+r^2*U
    ‖Z₁*A₁-r*B₁-r^2*Cn - (Z*A-r*B-r^2*C)‖ ≤ ‖r‖^2*‖w‖^2*10^42 := by
  have : QB s 1 := ⟨hs⟩
  have : QB w 1 := ⟨hw⟩
  have : QB r 1 := ⟨by rw [hrs]; exact QB.bound (by norm_num)⟩
  have : QB y 2000 := ⟨hy⟩
  have : QB d 4 := ⟨hd⟩
  have : QB f 2 := ⟨hf⟩
  have : QB b (10^6) := ⟨hb⟩
  have : QB A 8 := ⟨hA⟩
  have : QB B 40 := ⟨hB⟩
  have : QB α (10^8) := ⟨ha⟩
  have : QB β (10^8) := ⟨hβ⟩
  have : QB U (10^6) := ⟨hU⟩
  have : QB L (10^30) := ⟨hL⟩
  let L₀ := (y^2+d^2)/2
  let L₁ := y*b+s*(y^3/6+y*d^2/2+d^3*f)
  let G := L₀+w*L₁+w^2*L
  let c := (1-d^2*A)/2
  let g := -y/6+d^2*B/3+d^3*A*f
  have h0 : A*L₀-y*B-(d^2*A-1)=0 := by
    unfold L₀
    linear_combination y/2*hyB - hyq/2
  have h1 : A*L₁-b*B+s*(-B*L₀+c*y+d^2*B/2-g)=0 := by
    unfold L₁ L₀ c g
    linear_combination (b+s*(y^2/6+d^2/3))*hyB - s*y/3*hyq
  have : QB L₀ (10^7) := ⟨by unfold L₀; exact QB.bound (by norm_num)⟩
  have : QB L₁ (10^10) := ⟨by unfold L₁; exact QB.bound (by norm_num)⟩
  have : QB G (10^31) := ⟨by unfold G; exact QB.bound (by norm_num)⟩
  have : QB c 100 := ⟨by unfold c; exact QB.bound (by norm_num)⟩
  let F := A*L+s*(-B*(L₁+w*L)+c*(b+s*G))+s^2*(α*(y+w*b+r*G)-β-U)
  have hF : ‖F‖ ≤ 10^42 := by unfold F; exact QB.bound (by norm_num)
  dsimp only
  have he : (r*(y+w*b)+r^2*G)*(A-r*B+r^2*(1-d^2*A)/2+r^3*α)-
      r*(B+r*(d^2*A-1)-r^2*d^2*B/2+r^3*β)-r^2*(C+r*g+r^2*U)-
      (r*(y+w*b)*A-r*B-r^2*C)=r^2*w^2*F := by
    unfold F G c
    unfold c at h1
    rw [hrs]
    linear_combination (w*s)^2*h0+(w*s)^2*w*h1
  rw [he,norm_mul,norm_mul,norm_pow,norm_pow]
  exact mul_le_mul_of_nonneg_left hF (by positivity)
end Diag
end
end

/- Defect -/
section
open scoped Diag.QB
noncomputable section
namespace Diag

lemma trig_rem {x : ℂ} (hx : ‖x‖ ≤ 1) :
    ∃ a b : ℂ, ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 ∧ Complex.sin x = x+x^3*a ∧
      Complex.cos x = 1-x^2/2+x^4*b := by
  obtain ⟨a,ha,he⟩ := rem_exists (z:=Complex.sin x-x) (w:=x^3) (by norm_num : (0:ℝ)≤1) (by
    rw [norm_pow]
    linarith [(sc_small hx).1,pow_nonneg (norm_nonneg x) 3])
  obtain ⟨b,hb,hf⟩ := rem_exists (z:=Complex.cos x-(1-x^2/2)) (w:=x^4)
    (by norm_num : (0:ℝ)≤1) (by
      rw [norm_pow]
      linarith [Complex.cos_bound hx,pow_nonneg (norm_nonneg x) 4])
  exact ⟨a,b,ha,hb,sub_eq_iff_eq_add'.mp he,sub_eq_iff_eq_add'.mp hf⟩

lemma trig_rec {t a b r D : ℂ} (h1 : q t = D^2*a) (h2 : p t = D*b)
    (hd : ‖D‖ ≤ 4) (hr : ‖r‖ ≤ 1) (ha : ‖a‖ ≤ 8) (hb : ‖b‖ ≤ 40) (hx : ‖r*D‖ ≤ 1) :
    ∃ α β : ℂ, ‖α‖ ≤ 10^8 ∧ ‖β‖ ≤ 10^8 ∧
      q (t+r*D) = D^2 * (a-r*b+r^2*(1-D^2*a)/2+r^3*α) ∧
      p (t+r*D) = D * (b+r*(D^2*a-1)-r^2*D^2*b/2+r^3*β) := by
  obtain ⟨u,v,hu,hv,hs,hc⟩ := trig_rem hx
  have : QB u 1 := ⟨hu⟩
  have : QB v 1 := ⟨hv⟩
  have : QB r 1 := ⟨hr⟩
  have : QB D 4 := ⟨hd⟩
  have : QB a 8 := ⟨ha⟩
  have : QB b 40 := ⟨hb⟩
  refine ⟨-D^2*b*u-(1-D^2*a)*r*D^2*v, r*D^4*b*v+(D^2*a-1)*D^2*u,
    QB.bound (by norm_num),QB.bound (by norm_num),?_ ,?_⟩
  · rw [q,Complex.sin_add,hc,hs,← p,h2,show Complex.sin t=1-D^2*a by rw [← h1,q]; ring]
    ring
  · rw [p,Complex.cos_add,hc,hs,← p,h2,show Complex.sin t=1-D^2*a by rw [← h1,q]; ring]
    ring

def residual (m : ℕ) (x : ℂ) := Y m x*q (m*x)-x*p (m*x)-x^2*cost (m*x)

lemma normalize_step {m : ℕ} {D r s w x y f b a c α β U L : ℂ}
    (hx : x=r*D) (hq : q (m*x) = D^2*a) (hp : p (m*x) = D*c)
    (hY : Y m x = r*(y+w*b))
    (hY' : Y (m+1) x = r*(y+w*b)+r^2*((y^2+D^2)/2+
        w*(y*b+s*(y^3/6+y*D^2/2+D^3*f))+w^2*L))
    (hq' : q (m*x+x) = D^2 * (a-r*c+r^2*(1-D^2*a)/2+r^3*α))
    (hp' : p (m*x+x) = D * (c+r*(D^2*a-1)-r^2*D^2*c/2+r^3*β))
    (hc' : cost (m*x+x) = cost (m*x)+r*(-y/6+D^2*c/3+D^3*a*f)+r^2*U)
    (hrs : r=w*s) (hyB : y*a=c) (hyq : y*c=2-D^2*a)
    (hs : ‖s‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hy : ‖y‖ ≤ 2000) (hd : ‖D‖ ≤ 4) (hf : ‖f‖ ≤ 2) (hb : ‖b‖ ≤ 10^6)
    (hA : ‖a‖ ≤ 8) (hB : ‖c‖ ≤ 40) (ha : ‖α‖ ≤ 10^8)
    (hβ : ‖β‖ ≤ 10^8) (hU : ‖U‖ ≤ 10^6) (hL : ‖L‖ ≤ 10^30) :
    ‖residual (m+1) x-residual m x‖ ≤ ‖x‖^2*‖w‖^2*10^42 := by
  have h := local_cancel r s w y D f b a c α β U L (cost (m*x)) hrs hyB hyq
    hs hw hy hd hf hb hA hB ha hβ hU hL
  have h' := mul_le_mul_of_nonneg_left h (sq_nonneg ‖D‖)
  rw [← norm_pow,← norm_mul] at h'
  unfold residual
  rw [Nat.cast_succ,add_mul,one_mul,hq',hp',hc',hY',hY,hq,hp]
  convert! h' using 1
  · congr 1
    rw [hx]
    ring
  · rw [hx,norm_mul,norm_pow]
    ring

lemma normed_pq {t : ℂ} (ht : ‖t‖ < T₀) :
    ∃ a c y : ℂ, ‖a‖ ≤ 8 ∧ ‖c‖ ≤ 40 ∧ ‖y‖ ≤ 2000 ∧
      q t = d t^2*a ∧ p t = d t*c ∧ y*a=c ∧ y*c=2-d t^2*a ∧ 1 ≤ 50*‖a‖ := by
  have hn := norm_pos_iff.mpr (dnonzero ht)
  have hq := norm_pos_iff.mpr (qnonzero ht)
  let a := q t/(d t)^2
  let c := p t/d t
  let y := c/a
  have ha : 1 ≤ 50*‖a‖ := by
    unfold a
    rw [norm_div,norm_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith [qlower ht]
  have hc : ‖c‖ ≤ 40 := by
    unfold c
    rw [norm_div,div_le_iff₀ hn]
    exact pupper ht
  have hn' : 0 < ‖a‖ := by linarith
  refine ⟨a,c,y,?_,hc,?_,?_,?_,?_,?_,ha⟩
  · unfold a
    rw [norm_div,norm_pow,div_le_iff₀ (by positivity)]
    exact qupper ht
  · unfold y
    rw [norm_div,div_le_iff₀ hn']
    linarith
  · exact (mul_div_cancel₀ _ (pow_ne_zero _ (dnonzero ht))).symm
  · exact (mul_div_cancel₀ _ (dnonzero ht)).symm
  · exact div_mul_cancel₀ _ (norm_pos_iff.mp hn')
  · unfold y c a
    have h1 := dnonzero ht
    have h2 := qnonzero ht
    field_simp
    linear_combination pq t

end Diag
end
end

/- Window -/
section
open scoped Diag.QB
open Filter
noncomputable section
namespace Diag

lemma log_upper {z : ℂ} {n : ℝ} (hn : 0<n) (hL : 1≤Real.log n)
    (lo : 1/(20*n) ≤ ‖z‖) (hi : ‖z‖ ≤ 8) : ‖Complex.log z‖ ≤ 30 * Real.log n := by
  have h1 := Real.log_le_log (by positivity) lo
  rw [one_div,Real.log_inv,Real.log_mul (by norm_num) hn.ne'] at h1
  have h2 := Real.log_le_log (lt_of_lt_of_le (by positivity) lo) hi
  have hh : |Real.log ‖z‖| ≤ 22*Real.log n := by
    rw [abs_le]
    constructor <;> linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<20),
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.log_re,Complex.log_im]
  linarith [Complex.abs_arg_le_pi z,Real.pi_lt_d2]

lemma R_bound {t : ℂ} (ht : ‖t‖ < T₀) : ‖R t‖ ≤ 1000 := by
  have : QB t 2 := ⟨by linarith [T₀_range.2]⟩
  have : QB (p t) 160 := ⟨(pq_abs ht).1⟩
  have : QB (Complex.sin t) 129 := ⟨by
    rw [show Complex.sin t=1-q t by unfold q; ring]
    exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith [(pq_abs ht).2])⟩
  unfold R
  exact QB.bound (by norm_num)

lemma cost_bound {t : ℂ} {n : ℝ} (hn : 1≤n) (hL : 1≤Real.log n) (ht : ‖t‖<T₀)
    (hd : 1/(2*n) ≤ ‖d t‖) : ‖cost t‖ ≤ 2000*Real.log n := by
  have hp : 0 < n := by linarith
  have hv (z : ℂ) (hz : ‖z‖ < T₀) (h : 1/(2*n) ≤ ‖d z‖) :
      ‖Complex.log (v z)‖ ≤ 30*Real.log n := by
    refine log_upper hp hL ?_ ?_
    · rw [show 1/(20*n)=1/(2*n)/10 by field_simp; ring]
      linarith [(v_bounds hz).1]
    · linarith [(v_bounds hz).2.1,dlt hz]
  have h0 : 1/(2*n) ≤ ‖d 0‖ := by
    rw [d,sub_zero,Tnorm,div_le_iff₀ (by positivity)]
    nlinarith [T₀_range.1]
  have hz : ‖(0:ℂ)‖ < T₀ := by rw [norm_zero]; linarith [T₀_range.1]
  rw [cost]
  refine (norm_add_le _ _).trans ?_
  rw [norm_div,Complex.norm_ofNat]
  linarith [norm_sub_le (Complex.log (v t)) (Complex.log (v 0)),hv t ht hd,hv 0 hz h0,
    R_bound ht]

lemma normalize_y {m : ℕ} {x r a c y : ℂ} {l : ℝ} (hl : 1 ≤ l)
    (h0 : x ≠ 0) (hr : x=r*d (m*x)) (hA : q (m*x)=d (m*x)^2*a)
    (hB : p (m*x)=d (m*x)*c) (hya : y*a=c) (ha : 1 ≤ 50*‖a‖)
    (he : ‖residual m x‖ ≤ ‖x‖^2) (hc : ‖cost (m*x)‖ ≤ 2000*l) :
    ∃ b : ℂ, ‖b‖ ≤ 10^6 ∧ Y m x = r*(y + (r*l)*b) := by
  have hlp : 0<l := by linarith
  have hl0 : (l:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hlp.ne'
  have ha0 : a ≠ 0 := norm_pos_iff.mp (by linarith)
  have hd : d (m*x) ≠ 0 := by intro h; rw [h,mul_zero] at hr; contradiction
  let b := (cost (m*x)+residual m x/x^2)/(a*l)
  refine ⟨b,?_,?_⟩
  · have h1 : ‖residual m x/x^2‖ ≤ 1 := by
      rw [norm_div,norm_pow,div_le_iff₀ (by positivity)]
      simpa using he
    unfold b
    rw [norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg hlp.le,
      div_le_iff₀ (by positivity)]
    refine (norm_add_le _ _).trans ?_
    linarith [mul_le_mul_of_nonneg_right ha hlp.le]
  · have h1 : r=x/d (m*x) := (eq_div_iff hd).mpr hr.symm
    unfold b residual
    rw [hA,hB,← hya,h1]
    field_simp
    ring_nf
    rw [mul_comm x (m:ℂ)]
    field_simp
    ring

set_option maxHeartbeats 900000 in
lemma local_res {m : ℕ} {x : ℂ} {l : ℝ}
    (hl : 1≤l) (hx : x≠0) (hx1 : ‖x‖ ≤ 1/2) (hu : Tiny m (x^2))
    (ht : ‖(m:ℂ)*x‖ < T₀) (ht' : ‖(m:ℂ)*x+x‖ < T₀)
    (hc : ‖cost (m*x)‖ ≤ 2000*l)
    (hr : ‖x/d (m*x)‖ * l ≤ 1/10^10)
    (he : ‖residual m x‖ ≤ ‖x‖^2) :
    ‖residual (m+1) x-residual m x‖ ≤ ‖x‖^2*(‖x/d (m*x)‖*l)^2*10^42 := by
  let t := (m:ℂ)*x
  let D := d t
  let r := x/D
  let f := 1/3+t/2
  let w := r*l
  let s : ℂ := (l:ℂ)⁻¹
  have hd : D ≠ 0 := dnonzero ht
  have hh : r*D=x := div_mul_cancel₀ x hd
  have hlp : 0<l := by linarith
  have hl0 : (l:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlp.ne'
  have hrs : r=w*s := by unfold w s; field_simp
  have hs : ‖s‖ ≤ 1 := by
    rw [show s=(l:ℂ)⁻¹ from rfl,norm_inv,Complex.norm_real,Real.norm_of_nonneg hlp.le,
      inv_le_iff_one_le_mul₀ hlp]
    linarith
  have hwr : ‖w‖ = ‖r‖*l := by unfold w; rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hlp.le]
  change ‖r‖*l ≤ 1/10^10 at hr
  have hw : ‖w‖ ≤ 1 := by linarith
  have hr' : ‖r‖ ≤ 1/10^10 := by nlinarith [norm_nonneg r]
  have hd' : ‖D‖ ≤ 4 := (dlt ht).le
  have hf : ‖f‖ ≤ 2 := fac_abs ht
  obtain ⟨a,c,y,ha,hc',hy,hq,hp,hya,hyc,ha'⟩ := normed_pq ht
  obtain ⟨b,hb,hY⟩ := normalize_y hl hx hh.symm hq hp hya ha' he hc
  obtain ⟨α,β,hα,hβ,hq',hp'⟩ :=
    trig_rec hq hp hd' (by linarith : ‖r‖ ≤ 1) ha hc' (by rw [hh]; linarith)
  rw [hh] at hq' hp'
  have hm : (m:ℝ)*‖x‖ ≤ 4 := by rw [norm_mul,Complex.norm_natCast] at ht; linarith [T₀_range.2]
  obtain ⟨u,hu',heu⟩ := rem_exists (w:=x^4) (by norm_num : (0:ℝ)≤1000)
    (by rw [norm_pow,mul_comm _ 1000]; exact extra_fine m hu hx1 hm :
      ‖extra m x-x^2/2-x^3*f‖ ≤ ‖x^4‖*1000)
  obtain ⟨L,hL,hL'⟩ := y_expansion r s w y D f b u hrs hr' hs hw hy hd' hf hb hu'
  have hY' : Y (m+1) x = r*(y+w*b)+r^2*((y^2+D^2)/2+
        w*(y*b+s*(y^3/6+y*D^2/2+D^3*f))+w^2*L) := by
    rw [next m (by linarith : ‖x‖<1),← hL',hh,hY]
    change Complex.exp (r*(y+w*b)+extra m x) - 1 = _
    congr 2
    linear_combination heu
  have hxc : ‖x‖ ≤ ‖d t‖/2 := by
    have ha1 : ‖r‖ ≤ 1/2 := by linarith
    unfold r D at ha1
    rwa [norm_div,div_le_iff₀ (norm_pos_iff.mpr (dnonzero ht)),one_div,inv_mul_eq_div] at ha1
  obtain ⟨U,hU,hU'⟩ := rem_exists (w:=r^2) (by norm_num : (0:ℝ)≤10^6)
    (by rw [norm_pow,mul_comm _ (10^6)]; simpa [r,D,t,norm_div] using cost_rem ht ht' hxc :
      ‖cost (t+x)-cost t-x*C₁ t‖ ≤ ‖r^2‖*10^6)
  have hg : D*C₁ t = -y/6+D^2*c/3+D^3*a*f := by
    unfold C₁ R₁ f D t
    rw [hq,hp,← hya]
    have h1 := dnonzero ht
    have h2 : a ≠ 0 := norm_pos_iff.mp (by linarith)
    field_simp
    ring
  have hC : cost (t+x) = cost t+r*(-y/6+D^2*c/3+D^3*a*f)+r^2*U := by
    rw [← hg,← mul_assoc,hh]
    linear_combination hU'
  rw [← hwr]
  exact normalize_step hh.symm hq hp hY hY' hq' hp' hC hrs hya hyc hs hw hy hd' hf hb
    ha hc' hα hβ hU hL
end Diag
end
end

/- Stage -/
section
open Filter
open scoped Topology
noncomputable section
namespace Diag

def ℓ (n : ℕ) : ℝ := Real.log n

structure Stage (n k : ℕ) : Prop where
  hL : 1 ≤ ℓ n
  hK : 10^150*(ℓ n)^4 ≤ (k:ℝ)
  hN : (k:ℝ)^8 ≤ (n:ℝ)

namespace Stage
variable {n k : ℕ} (h : Stage n k)
include h
lemma lpos : 0 < ℓ n := by linarith [h.hL]
lemma ll : ℓ n ≤ ℓ n ^ 2 := by nlinarith [h.hL]
lemma lhs : ℓ n^2 ≤ ℓ n^4 := by
  exact pow_le_pow_right₀ h.hL (by norm_num)
lemma kl : 10^150*ℓ n ≤ (k:ℝ) := by linarith [h.hK,h.ll,h.lhs]
lemma kl2 : 10^150*ℓ n^2 ≤ (k:ℝ) := by linarith [h.hK,h.lhs]
lemma big : (10:ℝ)^150 ≤ k := by linarith [h.kl,h.hL]
lemma kone : (1:ℝ) ≤ k := by linarith [h.big]
lemma kp : 0 < (k:ℝ) := by linarith [h.kone]
lemma klt : (k:ℝ) ≤ n := (le_self_pow₀ h.kone (by norm_num : (8:ℕ)≠0)).trans h.hN
lemma kn : k ≤ n := by exact_mod_cast h.klt
lemma np : 0 < (n:ℝ) := by linarith [h.klt,h.kp]
lemma none : 1 ≤ (n:ℝ) := by linarith [h.klt,h.kone]
lemma nbig : (10:ℝ)^150 ≤ n := h.big.trans h.klt
lemma klN : 10^150*ℓ n ≤ (n:ℝ) := h.kl.trans h.klt
lemma rem {m : ℕ} (hm : m ≤ n-k) : (k:ℝ) ≤ (n:ℝ)-m := by
  rw [le_sub_iff_add_le]
  exact_mod_cast (show k+m ≤ n by have := h.kn; omega)
lemma remp {m : ℕ} (hm : m ≤ n-k) : 0 < (n:ℝ)-m := h.kp.trans_le (h.rem hm)

end Stage

structure Win (n k : ℕ) (x : ℂ) : Prop extends Stage n k where
  lo : 1 ≤ (n:ℝ)*‖x‖
  hi : (n:ℝ)*‖x‖ ≤ T₀+1000*ℓ n/n

namespace Win
variable {n k m : ℕ} {x : ℂ} (h : Win n k x)
include h

lemma xne : x≠0 := by intro e; have := h.lo; norm_num [e] at this
lemma xmax : (n:ℝ)*‖x‖ ≤ 2 := by
  have h0 : 1000*ℓ n/n ≤ 1/4 := by
    rw [div_le_iff₀ h.np]
    linarith [h.klN,h.lpos]
  linarith [h.hi,T₀_range.2]
lemma x2 : ‖x‖ ≤ 2/(n:ℝ) := by rw [le_div_iff₀ h.np]; linarith [h.xmax]
lemma xsmall : ‖x‖ ≤ 1/2 := h.x2.trans (by
  rw [div_le_iff₀ h.np]; linarith [h.nbig])
lemma tiny (hm : m ≤ n) : Tiny m (x^2) := by
  have hm' : (m:ℝ) ≤ n := by exact_mod_cast hm
  have hn := h.np
  unfold Tiny
  rw [norm_pow]
  calc
    _ ≤ ((n:ℝ)+1)*(2/n)^2 := by have := h.x2; gcongr
    _ ≤ _ := by
      field_simp
      nlinarith [h.nbig]

lemma pre_gap (hm : m≤n-k) :
    ((n:ℝ)-m)/(2*n) ≤ T₀-‖(m:ℂ)*x‖ := by
  have hm' := h.rem hm
  rw [norm_mul,Complex.norm_natCast,div_le_iff₀ (by have := h.np; positivity)]
  have hhi := h.hi
  rw [← sub_le_iff_le_add',le_div_iff₀ h.np] at hhi
  have he := mul_le_mul_of_nonneg_left h.lo (h.remp hm).le
  linarith [h.kl,h.lpos]

lemma inside (hm : m≤n-k) : ‖(m:ℂ)*x‖ < T₀ := by
  have hp : 0 < ((n:ℝ)-m)/(2*n) := div_pos (h.remp hm) (mul_pos (by norm_num) h.np)
  linarith [h.pre_gap hm]
lemma gap (hm : m≤n-k) : ((n:ℝ)-m)/(2*n) ≤ ‖d (m*x)‖ := by
  have he := norm_sub_norm_le (T₀:ℂ) ((m:ℂ)*x)
  rw [Tnorm] at he
  exact (h.pre_gap hm).trans he
lemma cost (hm : m≤n-k) : ‖Diag.cost (m*x)‖ ≤ 2000*ℓ n := by
  apply cost_bound h.none h.hL (h.inside hm)
  refine le_trans ?_ (h.gap hm)
  have := h.kone.trans (h.rem hm)
  gcongr

lemma ratio (hm : m≤n-k) : ‖x/d (m*x)‖ ≤ 4/((n:ℝ)-m) := by
  rw [norm_div]
  have hn := h.np
  have hm' := h.remp hm
  calc
    _ ≤ (2/(n:ℝ))/(((n:ℝ)-m)/(2*n)) :=
      div_le_div₀ (by positivity) h.x2 (by positivity) (h.gap hm)
    _ = _ := by field_simp; norm_num

lemma small_E (hm : m≤n-k) : 10^44*ℓ n^2/((n:ℝ)-m) ≤ 1 := by
  rw [div_le_iff₀ (h.remp hm)]
  linarith [h.kl2,h.rem hm,sq_nonneg (ℓ n)]

theorem E (hm : m≤n-k) :
    ‖residual m x‖ ≤ ‖x‖^2 * (10^44*ℓ n^2/((n:ℝ)-m)) := by
  induction m with
  | zero =>
    have hn := h.np
    simpa [residual,p,q,Y_base] using
      (show 0 ≤ ‖x‖^2 * (10^44*ℓ n^2/(n:ℝ)) by positivity)
  | succ m ih =>
    have hm0 : m≤n-k := by omega
    have hm' := h.remp hm0
    have hh := h.remp hm
    rw [Nat.cast_succ] at hh ⊢
    have he := ih hm0
    have he' : ‖residual m x‖ ≤ ‖x‖^2 := he.trans
      (mul_le_of_le_one_right (sq_nonneg _) (h.small_E hm0))
    have ht := h.inside hm
    rw [Nat.cast_succ,add_mul,one_mul] at ht
    have hr : ‖x/d (m*x)‖*ℓ n ≤ 4/((n:ℝ)-m)*ℓ n :=
      mul_le_mul_of_nonneg_right (h.ratio hm0) h.lpos.le
    have hr' : ‖x/d (m*x)‖*ℓ n ≤ 1/10^10 := by
      refine hr.trans ?_
      rw [div_mul_eq_mul_div,div_le_iff₀ hm']
      linarith [h.kl,h.rem hm0,h.lpos]
    have hs := local_res h.hL h.xne h.xsmall (h.tiny (show m≤n by omega))
      (h.inside hm0) ht (h.cost hm0) hr' he'
    have hd : ‖residual (m+1) x‖-‖residual m x‖ ≤
        ‖x‖^2*(4/((n:ℝ)-m)*ℓ n)^2*10^42 := by
      refine ((norm_sub_norm_le _ _).trans hs).trans ?_
      have := h.lpos
      gcongr
    have htel : 10^44*ℓ n^2/((n:ℝ)-m)+(4/((n:ℝ)-m)*ℓ n)^2*10^42 ≤
        10^44*ℓ n^2/((n:ℝ)-(m+1)) := by
      field_simp
      nlinarith [sq_nonneg (ℓ n),mul_nonneg (sq_nonneg (ℓ n)) hm'.le]
    linarith [mul_le_mul_of_nonneg_left htel (sq_nonneg ‖x‖)]

end Win
end Diag
end
end

/- Stability -/
section
noncomputable section
namespace Diag

lemma Stage.pow_le {n k a : ℕ} (h : Stage n k) (ha : a ≤ 7) :
    10^150 * (k:ℝ)^a ≤ (n:ℝ) := by
  calc
    _ ≤ (k:ℝ)*k^7 := by
      have := h.big
      exact mul_le_mul this (pow_le_pow_right₀ h.kone ha) (by positivity) (by positivity)
    _ = (k:ℝ)^8 := by ring
    _ ≤ _ := h.hN

lemma large_orbit {z : ℂ} {k j : ℕ} (hk : 1 ≤ (k:ℝ)) (hz : 37 ≤ z.re)
    (hz' : ‖z‖ ≤ 2*(k:ℝ)^2) (hj : j ≤ k) :
    ‖orbit z j‖ ≤ 4*(k:ℝ)^2 := by
  have hj' : (j:ℝ) ≤ k := by exact_mod_cast hj
  nlinarith [norm_sub_norm_le (orbit z j) z, orbit_drift hz j]

lemma P_sq {z : ℂ} (hz : 37 ≤ z.re) : ‖P z ^ 2 - z*(z+2)‖ ≤ 5 := by
  have hg := hz.trans (Complex.re_le_norm z)
  have hsmall : ‖z⁻¹‖ ≤ 1/37 := by rw [norm_inv, one_div]; gcongr
  have hf := norm_sub_norm_le (P z-z) 1
  rw [norm_one] at hf
  have hp : ‖P z+z+1‖ ≤ 4*‖z‖ := by
    have ha := norm_add_le (P z+z) 1
    rw [norm_one] at ha
    linarith [norm_add_le (P z) z,norm_sub_norm_le (P z) z,step hz]
  rw [show P z ^ 2 - z*(z+2) = 1 + (P z-z-1)*(P z+z+1) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_one,norm_mul]
  have hn : 0 < ‖z‖ := by linarith
  calc
    _ ≤ 1 + ‖z⁻¹‖*(4*‖z‖) := by have := step hz; gcongr
    _ = 5 := by rw [norm_inv]; field_simp; ring

lemma exp_affine {z : ℂ} (hz : 37 ≤ z.re) :
    Complex.exp (2/P z) = 1+2/z := by
  have hh := X_inv hz
  unfold X at hh
  rw [div_eq_mul_inv,div_eq_mul_inv]
  linear_combination 2*hh

lemma affine_step {y b z : ℂ} {ε : ℝ} (hz : 37 ≤ z.re)
    (he : ‖b‖*‖P z‖^2 ≤ ε) (ht : ‖y-2/P z‖*‖P z‖^2+ε ≤ 2) :
    ‖Complex.exp (y+b)-1-2/z‖ * ‖z‖^2 ≤
    (1+10/‖P z‖^2)*(‖y-2/P z‖*‖P z‖^2+ε) := by
  let u := y-2/P z+b
  let r := ‖P z‖^2
  have hz' : z ≠ 0 := by intro h; norm_num [h] at hz
  have hp : 37 ≤ ‖P z‖ := by linarith [step_re hz,Complex.re_le_norm (P z)]
  have hr : 100 ≤ r := by unfold r; nlinarith
  have hrp : 0 < r := by linarith
  have hu : ‖u‖*r ≤ ‖y-2/P z‖*‖P z‖^2+ε := by
    refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) hrp.le).trans ?_
    unfold r
    linarith
  have hu' : ‖u‖ ≤ 1 := by nlinarith [hu.trans ht]
  have hm : ‖z*(z+2)‖ ≤ r+5 := by
    have hh := norm_sub_norm_le (z*(z+2)) (P z ^2)
    rw [norm_sub_rev,norm_pow] at hh
    unfold r
    linarith [P_sq hz]
  have heq : (Complex.exp (y+b)-1-2/z)*z^2 = z*(z+2)*(Complex.exp u-1) := by
    rw [show y+b=2/P z+u by unfold u; ring,Complex.exp_add,exp_affine hz]
    field_simp
    ring
  have hu'' : ‖Complex.exp u-1‖ ≤ ‖u‖+‖u‖^2 := by
    linarith [norm_sub_norm_le (Complex.exp u-1) u,Complex.norm_exp_sub_one_sub_id_le hu']
  rw [← norm_pow,← norm_mul,heq,norm_mul]
  calc
    _ ≤ (r+5)*(‖u‖+‖u‖^2) := mul_le_mul hm hu'' (norm_nonneg _) (by positivity)
    _ ≤ (1+10/r)*(‖u‖*r) := by
      have hu2 : (r+5)*‖u‖ ≤ 5 := by
        have h0 : ‖u‖*r ≤ 2 := hu.trans ht
        nlinarith [norm_nonneg u]
      rw [show (1+10/r)*(‖u‖*r) = ‖u‖*r+10*‖u‖ by field_simp]
      nlinarith [mul_le_mul_of_nonneg_right hu2 (norm_nonneg u)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hu (by positivity)

def potential (j : ℕ) : ℝ := 20/(36+(j:ℝ)/2)
lemma potential_small (j : ℕ) : potential j ≤ 1 := by
  unfold potential
  rw [div_le_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) j]
lemma potential_step {r : ℝ} {j : ℕ} (hr : 37 + (j:ℝ)/2 ≤ r) :
    1+10/r^2 ≤ Real.exp (potential j-potential (j+1)) := by
  refine le_trans ?_ (Real.add_one_le_exp _)
  rw [add_comm]
  apply add_le_add_left
  have hj := Nat.cast_nonneg (α := ℝ) j
  calc
    _ ≤ 10 / (37+(j:ℝ)/2)^2 := by gcongr
    _ ≤ _ := by
      unfold potential
      push_cast
      field_simp
      linarith

lemma Win.tail {n k m : ℕ} {x u : ℂ} (h : Win n k x) (hm : m ≤ n)
    (hu : ‖u‖ ≤ 4*(k:ℝ)^2) : ‖extra m x‖*‖u‖^2 ≤ 1/(k:ℝ)^2 := by
  have hn := h.np
  have hk := h.kp
  calc
    _ ≤ (4*(2/(n:ℝ))^2)*(4*(k:ℝ)^2)^2 := by
      have := (extra_bound m (h.tiny hm) h.xsmall).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h.x2 2) (by norm_num))
      gcongr
    _ ≤ _ := by
      have hu : 16*(k:ℝ)^3 ≤ n := by
        linarith [h.pow_le (show 3 ≤ 7 by norm_num),pow_nonneg hk.le 3]
      have hh := pow_le_pow_left₀ (show 0 ≤ 16*(k:ℝ)^3 by positivity) hu 2
      field_simp
      linarith

end Diag
end
end

/- Tail -/
section
noncomputable section
namespace Diag

def tol (n k : ℕ) : ℝ := 10^70*ℓ n^2/k

namespace Win
variable {n k : ℕ} {x z : ℂ} (h : Win n k x)
include h
lemma band {i j : ℕ} (hi : i ≤ k) :
    Real.exp (potential j) * (tol n k + i/(k:ℝ)^2) ≤ 10^72*ℓ n^2/k := by
  have hk := h.kp
  have hl : 1 ≤ ℓ n^2 := by nlinarith [h.hL]
  have hi' : (i:ℝ)≤ k := by exact_mod_cast hi
  have he := (Real.exp_le_exp.mpr (potential_small j)).trans Real.exp_one_lt_three.le
  unfold tol
  calc
    _ ≤ 3*(10^70*ℓ n^2/k+(k:ℝ)/k^2) := by gcongr
    _ ≤ _ := by field_simp; linarith

lemma stability (hz : 37 ≤ z.re) (hz' : ‖z‖ ≤ 2*(k:ℝ)^2)
    (hy : ‖Y (n-k) x - 2/orbit z k‖ * ‖orbit z k‖^2 ≤ tol n k) :
    ‖Y n x - 2/z‖ * ‖z‖^2 ≤ 10^72*ℓ n^2/k := by
  have hk := h.kp
  have hnk := h.kn
  have he (i : ℕ) (hi : i ≤ k) :
      ‖Y (n-k+i) x - 2/orbit z (k-i)‖ * ‖orbit z (k-i)‖^2 ≤
      Real.exp (potential (k-i)) * (tol n k + i/(k:ℝ)^2) := by
    induction i with
    | zero =>
      simp only [Nat.sub_zero,Nat.cast_zero,zero_div,add_zero]
      have he : 1 ≤ Real.exp (potential k) :=
        Real.one_le_exp_iff.mpr (by unfold potential; positivity)
      have hp : 0 ≤ tol n k := (mul_nonneg (norm_nonneg _) (sq_nonneg _)).trans hy
      exact hy.trans (le_mul_of_one_le_left hp he)
    | succ i ih =>
      let j := k-(i+1)
      have hj : k-i=j+1 := by unfold j; omega
      have hs := ih (by omega)
      rw [hj,orbit_succ] at hs
      have ha := h.band (j:=j+1) (show i ≤ k by omega)
      have ha' : 10^72*ℓ n^2/k ≤ 1 := by
        rw [div_le_iff₀ hk]
        linarith [h.kl2,sq_nonneg (ℓ n)]
      have hb : 1/(k:ℝ)^2 ≤ 1 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [h.kone]
      have hu := large_orbit h.kone hz hz' (show j+1 ≤ k by omega)
      rw [orbit_succ] at hu
      have ht := h.tail (show n-k+i ≤ n by omega) hu
      rw [← Nat.add_assoc,next _ (by linarith [h.xsmall] : ‖x‖<1)]
      refine (affine_step (y := Y (n-k+i) x) (orbit_ge hz j) ht (by linarith)).trans ?_
      have hv : 37+(j:ℝ)/2 ≤ ‖P (orbit z j)‖ := by
        rw [← orbit_succ]
        exact le_trans (by push_cast; linarith) (orbit_norm hz (j+1))
      have hh : 1 ≤ Real.exp (potential (j+1)) :=
        Real.one_le_exp_iff.mpr (by unfold potential; positivity)
      have he := le_mul_of_one_le_left (show 0 ≤ 1/(k:ℝ)^2 by positivity) hh
      calc
        _ ≤ Real.exp (potential j-potential (j+1)) *
            (Real.exp (potential (j+1))*(tol n k+(i:ℝ)/k^2)+
              Real.exp (potential (j+1))*(1/(k:ℝ)^2)) :=
          mul_le_mul (potential_step hv) (add_le_add hs he) (by positivity) (by positivity)
        _ = _ := by
          rw [← mul_add,← mul_assoc,← Real.exp_add,sub_add_cancel,Nat.cast_succ]
          change Real.exp (potential j) * _ = Real.exp (potential j) * _
          ring
  have hh := (he k le_rfl).trans (h.band le_rfl)
  simpa [Nat.sub_add_cancel hnk] using hh

end Win
end Diag
end
end

/- Scale -/
section
noncomputable section
namespace Diag

def ω (n : ℕ) (u : ℂ) : ℂ := drift + u - (ℓ n:ℂ)/3
def radiusMap (n : ℕ) (u : ℂ) : ℂ := (T₀:ℂ)/n * Complex.exp (-(ω n u/n))
def adjust (n : ℕ) (z : ℂ) : ℂ := Complex.log z/3 + drift - (ℓ n:ℂ)/3
def sep (n k : ℕ) (x : ℂ) : ℂ := d ((n-k:ℕ)*x)/x

lemma Tabs : 3/2 ≤ T₀ := by unfold T₀; linarith [Real.pi_gt_d2]
lemma drift_bounds : 0 ≤ drift ∧ drift ≤ 2 := by
  refine ⟨?_,by linarith [Real.add_one_le_exp drift,drift_lt]⟩
  have h : 1 ≤ (Real.pi/2)/Real.sqrt 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt (show (0:ℝ)≤2 by norm_num),Real.pi_gt_d2]
  unfold drift
  linarith [Real.log_nonneg h,Real.pi_gt_d2,sq_nonneg Real.pi]

lemma exp_linear {t : ℂ} (ht : ‖t‖ ≤ 1) :
    ‖Complex.exp t-1‖ ≤ 2*‖t‖ := by
  nlinarith [norm_sub_norm_le (Complex.exp t-1) t,Complex.norm_exp_sub_one_sub_id_le ht,
    norm_nonneg t]

namespace Stage
variable {n k : ℕ} (h : Stage n k)
include h

lemma nne : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by exact_mod_cast h.np.ne')
lemma log_norm {u : ℂ} (hu : 37 ≤ u.re) (hu' : ‖u‖ ≤ n) :
    ‖Complex.log u‖ ≤ 5*ℓ n := by
  have hg := hu.trans (Complex.re_le_norm _)
  have hu0 : 0 < ‖u‖ := by linarith
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.log_re,Complex.log_im,abs_of_nonneg (Real.log_nonneg (by linarith))]
  have hh : Real.log ‖u‖ ≤ ℓ n := Real.log_le_log hu0 hu'
  linarith [h.hL,Complex.abs_arg_le_pi u,Real.pi_lt_d2]

lemma bound_shift {z : ℂ} (hz : 37 ≤ z.re) (hz' : ‖z‖ ≤ n) :
    ‖adjust n z‖ ≤ 5*ℓ n := by
  unfold adjust
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add_left (norm_add_le _ _) _).trans ?_
  rw [norm_div,norm_div,Complex.norm_ofNat,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg drift_bounds.1,Real.norm_of_nonneg h.lpos.le]
  linarith [h.log_norm hz hz',drift_bounds.2,h.hL]

lemma win {u : ℂ} (hu : |u.re| ≤ 40*ℓ n) : Win n k (radiusMap n u) := by
  have hn := h.np
  have hl := h.lpos
  have hr : |(-(ω n u/n)).re| ≤ 50*ℓ n/n := by
    rw [Complex.neg_re,abs_neg,Complex.div_natCast_re,abs_div,abs_of_pos hn]
    unfold ω
    simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re,Complex.div_ofNat_re]
    apply div_le_div_of_nonneg_right _ hn.le
    obtain ⟨hu₁,hu₂⟩ := abs_le.mp hu
    rw [abs_le]
    constructor <;> linarith [drift_bounds.1,drift_bounds.2,h.hL]
  have ht : 50*ℓ n/n ≤ 1/100 := by
    rw [div_le_iff₀ hn]
    linarith [h.klN]
  have hb : |Real.exp (-(ω n u/n)).re-1| ≤ 2*(50*ℓ n/n) := by
    let r := (-(ω n u/n)).re
    have he := exp_linear (t:=(r:ℂ)) (by
      rw [Complex.norm_real,Real.norm_eq_abs]; exact hr.trans (by linarith))
    rw [← Complex.ofReal_exp,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs] at he
    exact he.trans (by gcongr)
  obtain ⟨ha,hb⟩ := abs_le.mp hb
  have hx : (n:ℝ)*‖radiusMap n u‖ = T₀ * Real.exp (-(ω n u/n)).re := by
    rw [radiusMap,norm_mul,norm_div,Tnorm,Complex.norm_natCast,Complex.norm_exp]
    field_simp
  refine ⟨h,?_,?_⟩ <;> rw [hx]
  · nlinarith [Tabs,Real.exp_pos (-(ω n u/n)).re]
  · have hh := mul_le_mul_of_nonneg_left hb (show 0 ≤ T₀ by linarith [Tabs])
    have hq := mul_le_mul_of_nonneg_right T₀_range.2.le (show 0 ≤ 2*(50*ℓ n/n) by positivity)
    have ha := hh.trans hq
    field_simp at ha ⊢
    linarith [show 0 ≤ ℓ n by positivity]

lemma scale_diff {u : ℂ} (hu : ‖ω n u‖ ≤ 10*(k:ℝ)^2) :
    ‖radiusMap n u - (T₀:ℂ)/n‖ ≤ 40*(k:ℝ)^2/n^2 := by
  have hn := h.np
  have hr : ‖-(ω n u/n)‖ ≤ 10*(k:ℝ)^2/n := by
    rw [norm_neg,norm_div,Complex.norm_natCast]; gcongr
  have h1 : 10*(k:ℝ)^2/n ≤ 1 := by
    rw [div_le_iff₀ hn]; linarith [h.pow_le (show 2 ≤ 7 by norm_num),sq_nonneg (k:ℝ)]
  rw [radiusMap,← mul_sub_one,norm_mul,norm_div,Tnorm,Complex.norm_natCast]
  have he := exp_linear (hr.trans h1)
  calc
    _ ≤ 2/(n:ℝ) * (2*(10*(k:ℝ)^2/n)) := by
      have ht : T₀ ≤ 2 := by linarith [T₀_range.2]
      gcongr
      exact he.trans (by gcongr)
    _ = _ := by ring

lemma sep_diff {u : ℂ} (hu : ‖ω n u‖ ≤ 10*(k:ℝ)^2) :
    ‖sep n k (radiusMap n u) - ((k:ℂ)+ω n u)‖ ≤ 100/(k:ℝ) := by
  have hn := h.np
  have hk := h.kp
  have hr : ‖ω n u/n‖ ≤ 10*(k:ℝ)^2/n := by
    rw [norm_div,Complex.norm_natCast]; gcongr
  have h1 : 10*(k:ℝ)^2/n ≤ 1 := by
    rw [div_le_iff₀ hn]; linarith [h.pow_le (show 2 ≤ 7 by norm_num),sq_nonneg (k:ℝ)]
  have ht : (T₀:ℂ) ≠ 0 := by exact_mod_cast (show T₀ ≠ 0 by linarith [Tabs])
  have hn' := h.nne
  have hq := Complex.exp_ne_zero (ω n u/n)
  rw [show sep n k (radiusMap n u) - ((k:ℂ)+ω n u) =
      n*(Complex.exp (ω n u/n)-1-ω n u/n) by
    unfold sep d radiusMap
    rw [Nat.cast_sub h.kn,Complex.exp_neg]
    field_simp
    ring,norm_mul,Complex.norm_natCast]
  calc
    _ ≤ (n:ℝ)*(10*(k:ℝ)^2/n)^2 := mul_le_mul_of_nonneg_left
      ((Complex.norm_exp_sub_one_sub_id_le (hr.trans h1)).trans
        (pow_le_pow_left₀ (norm_nonneg _) hr 2)) hn.le
    _ ≤ _ := by
      field_simp
      linarith [h.pow_le (show 5≤7 by norm_num),pow_nonneg hk.le 5]
end Stage
end Diag
end
end

/- Curve -/
section
open Complex
open scoped ComplexConjugate
noncomputable section
namespace Diag

lemma right_side {z : ℂ} (hz : 37 ≤ z.re) : 0 < (1+2/z).re := by
  have h := hz.trans (Complex.re_le_norm _)
  have ht : ‖2/z‖ < 1 := by
    rw [norm_div,norm_ofNat,div_lt_iff₀ (by linarith)]
    linarith
  rw [add_re,one_re]
  linarith [(abs_le.mp (Complex.abs_re_le_norm (2/z))).1]

lemma right_ne {z : ℂ} (hz : 37 ≤ z.re) : z ≠ 0 := by intro e; norm_num [e] at hz
lemma plus_ne {z : ℂ} (hz : 37 ≤ z.re) : z+2 ≠ 0 := by
  intro hh
  have he := congrArg Complex.re hh
  norm_num at he
  linarith

lemma P' {z : ℂ} (hz : 37 ≤ z.re) :
    HasDerivAt P ((P z)^2/(z*(z+2))) z := by
  have hn := right_ne hz
  have hh := plus_ne hz
  have hs : log (1+2/z) ≠ 0 := by
    intro e
    have h := step_re hz
    simp [P,e] at h
    linarith
  have h1 := (((hasDerivAt_const z (2:ℂ)).div (hasDerivAt_id' z) hn).const_add 1).clog
    (Or.inl (right_side hz))
  convert! (hasDerivAt_const z (2:ℂ)).div h1 hs using 1
  unfold P
  simp only [Pi.div_apply,zero_mul,mul_one]
  have he : 1+2/z = (z+2)/z := by field_simp
  rw [he] at hs ⊢
  field_simp
  ring

lemma P'_bound {z : ℂ} (hz : 37 ≤ z.re) :
    ‖(P z)^2/(z*(z+2))‖ ≤ 1+10/‖z‖^2 := by
  have hg := hz.trans (Complex.re_le_norm z)
  have hz0 : 0 < ‖z‖ := by linarith
  have ht : ‖z‖ ≤ ‖z+2‖ := by
    have he : ‖z+2‖^2 = ‖z‖^2+4*z.re+4 := by
      simp only [Complex.sq_norm,Complex.normSq_apply,add_re,add_im]
      norm_num
      ring
    nlinarith [norm_nonneg (z+2)]
  have hlow : ‖z‖^2 ≤ ‖z*(z+2)‖ := by
    rw [sq,norm_mul]
    exact mul_le_mul_of_nonneg_left ht hz0.le
  have hq := lt_of_lt_of_le (by positivity) hlow
  rw [norm_div,div_le_iff₀ hq,add_mul,one_mul]
  have hh := mul_le_mul_of_nonneg_left hlow (show 0 ≤ 10/‖z‖^2 by positivity)
  rw [div_mul_cancel₀ _ (by positivity)] at hh
  linarith [norm_sub_norm_le (P z^2) (z*(z+2)),P_sq hz]

lemma log_symm {z : ℂ} (hz : 0 < z.re) : log (conj z) = conj (log z) := by
  apply Complex.log_conj
  have h := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  linarith [Real.pi_pos]

lemma orbit_symm {z : ℂ} (hz : 37 ≤ z.re) (k : ℕ) :
    orbit (conj z) k = conj (orbit z k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [orbit_succ,orbit_succ,ih,P,P,map_div₀,map_ofNat,
      ← log_symm (right_side (orbit_ge hz k))]
    simp [map_ofNat]

def chain (k : ℕ) (v : ℝ) := orbit (point v) k
def dchain : ℕ → ℝ → ℂ
  | 0, _ => I
  | k+1, v => (chain (k+1) v)^2/(chain k v*(chain k v+2))*dchain k v

lemma point' (v : ℝ) : HasDerivAt point I v := by
  have hh : HasDerivAt (fun w : ℂ => 37+I*w) I (v:ℂ) := by
    simpa using (((hasDerivAt_id' (v:ℂ)).const_mul I).const_add 37)
  exact hh.comp_ofReal
lemma chain_re (k : ℕ) (v : ℝ) : 37 ≤ (chain k v).re := orbit_ge (point_re v).ge k
lemma chain' (k : ℕ) (v : ℝ) : HasDerivAt (chain k) (dchain k v) v := by
  induction k with
  | zero => exact point' v
  | succ k ih =>
    have hh : chain (k+1) = P ∘ chain k := by
      funext a
      exact orbit_succ (point a) k
    rw [dchain,hh]
    exact (P' (chain_re k v)).comp v ih
lemma chain_cont (k : ℕ) : Continuous (chain k) :=
  continuous_iff_continuousAt.mpr (fun v => (chain' k v).continuousAt)
lemma dchain_cont (k : ℕ) : Continuous (dchain k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    exact (((chain_cont (k+1)).pow 2).div
      ((chain_cont k).mul ((chain_cont k).add continuous_const)) (fun v =>
        mul_ne_zero (right_ne (chain_re k v)) (plus_ne (chain_re k v)))).mul ih

lemma dchain_bound (k : ℕ) (v : ℝ) : ‖dchain k v‖ ≤ 3 := by
  suffices ‖dchain k v‖ ≤ Real.exp (1-potential k) from
    this.trans ((Real.exp_le_exp.mpr (by unfold potential; simp; positivity)).trans
      Real.exp_one_lt_three.le)
  induction k with
  | zero =>
    rw [dchain,Complex.norm_I,Real.one_le_exp_iff]
    linarith [potential_small 0]
  | succ k ih =>
    rw [dchain,norm_mul,show chain (k+1) v=P (chain k v) from orbit_succ _ _]
    refine (mul_le_mul ((P'_bound (chain_re k v)).trans
      (potential_step (orbit_norm (point_re v).ge k))) ih (norm_nonneg _) (by positivity)).trans ?_
    rw [← Real.exp_add]
    exact le_of_eq (by congr 1; ring)

def curve (k : ℕ) (v : ℝ) := seq (point v) k
def dcurve (k : ℕ) (v : ℝ) := (1 + 1/chain k v/3)*dchain k v

lemma curve' (k : ℕ) (v : ℝ) : HasDerivAt (curve k) (dcurve k v) v := by
  have h := chain' k v
  have hl := h.clog_real (Or.inl (by linarith [chain_re k v]))
  convert! (h.add (hl.div_const 3)).sub_const (k:ℂ) using 1
  unfold dcurve
  ring
lemma curve_cont (k : ℕ) : Continuous (curve k) :=
  continuous_iff_continuousAt.mpr (fun v => (curve' k v).continuousAt)
lemma dcurve_cont (k : ℕ) : Continuous (dcurve k) := by
  exact (continuous_const.add ((continuous_const.div (chain_cont k)
    (fun v => right_ne (chain_re k v))).div_const 3)).mul (dchain_cont k)
lemma dcurve_bound (k : ℕ) (v : ℝ) : ‖dcurve k v‖ ≤ 6 := by
  have hh : ‖1+1/chain k v/3‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [one_div,norm_div,Complex.norm_ofNat,norm_one]
    have hn : ‖(chain k v)⁻¹‖ ≤ 1/37 := orbit_small (point_re v).ge k
    linarith
  rw [dcurve,norm_mul]
  exact (mul_le_mul hh (dchain_bound k v) (norm_nonneg _) (by norm_num)).trans (by norm_num)
lemma curve_symm (k : ℕ) (v : ℝ) : curve k (-v) = conj (curve k v) := by
  have hp : point (-v) = conj (point v) := by simp [point,map_ofNat]
  have hh : 0 < (orbit (point v) k).re := by linarith [orbit_ge (point_re v).ge k]
  rw [curve,curve,hp,seq,seq,orbit_symm (point_re v).ge,B,B,log_symm hh]
  simp [map_ofNat]

end Diag
end
end

/- Primitive -/
section
open OMA.S_oeis_a290354
noncomputable section
namespace Diag

def damp (n j : ℕ) : ℂ := (n:ℂ)/(n-j:ℂ)
def pc (n j : ℕ) : ℂ := damp n (j+1)*T n (j+1)
def pd (n j : ℕ) : ℂ := pc n j*((j:ℂ)+1)
def prim (n : ℕ) (z : ℂ) := ∑' j : ℕ, pc n j*z^(j+1)
def primD (n : ℕ) (z : ℂ) := ∑' j : ℕ, pd n j*z^j

lemma norm_gap {j n : ℕ} (h : j<n) : 1 ≤ ‖(n:ℂ)-j‖ := by
  rw [← Nat.cast_sub h.le,Complex.norm_natCast]
  exact_mod_cast (show 1 ≤ n-j by omega)
lemma damp_bound (n j : ℕ) : ‖damp n j‖ ≤ (n:ℝ) := by
  rcases lt_trichotomy j n with h|h|h
  · rw [damp,norm_div,Complex.norm_natCast]
    exact div_le_self (by positivity) (norm_gap h)
  · simp [damp,h]
  · rw [damp,norm_div,Complex.norm_natCast,norm_sub_rev]
    exact div_le_self (by positivity) (norm_gap h)

lemma damp_series (n : ℕ) {f : ℕ → ℂ} (hf : Summable fun j => ‖f j‖) :
    Summable fun j => ‖damp n (j+1)*f j‖ := by
  apply (hf.mul_left (n:ℝ)).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro j
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (damp_bound _ _) (norm_nonneg _)
lemma c_sum (n : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun j : ℕ => pc n j*z^(j+1) := by
  unfold pc
  simp_rw [mul_assoc]
  apply Summable.of_norm
  exact damp_series n ((summable_nat_add_iff 1).mpr (Y_norm_sum n hz))

lemma d_sum {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun j : ℕ => ‖pd n j*z^j‖ := by
  cases n with
  | zero => omega
  | succ m =>
    simpa only [pd,pc,Yd,mul_assoc] using damp_series (m+1) (yd_summable m hz)

lemma prim' {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (prim n) (primD n z) z :=
  deriv_sum (c:=pc n) (d:=pd n) (fun _ => rfl) (fun _ hw => d_sum hn hw) hz

lemma Y_cont {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : ‖z‖ < 1) :
    ContinuousAt (Y n) z := by
  cases n with
  | zero => omega
  | succ m => exact (Y_deriv m hz).continuousAt

lemma prim_eq {n : ℕ} (hn : 0<n) {z : ℂ} (hz : ‖z‖ < 1) :
    prim n z - z/n*primD n z = Y n z - (T n n:ℂ)*z^n := by
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hs := ((d_sum hn hz).of_norm.mul_left (z/n))
  have hy := (summable_nat_add_iff 1).mpr (Y_norm_sum n hz).of_norm
  rw [prim,primD,← tsum_mul_left,← (c_sum n hz).tsum_sub hs]
  symm
  rw [sub_eq_iff_eq_add,add_comm,← sub_eq_iff_eq_add,Y]
  rw [← hy.tsum_sub ((c_sum n hz).sub hs)]
  rw [tsum_eq_single (n-1)]
  · simp [pc,pd,damp,Nat.sub_add_cancel hn]
  · intro j hj
    have hne : (n:ℂ)-(j+1:ℕ) ≠ 0 := sub_ne_zero.mpr
      (by exact_mod_cast (show n≠j+1 by omega))
    simp only [pd,pc,damp,← Nat.cast_succ,pow_succ]
    field_simp
    ring

end Diag
end
end

/- Join -/
section
open Complex
noncomputable section
namespace Diag

def refv (n : ℕ) (z : ℂ) : ℂ := ((T₀/(2*n):ℝ):ℂ)*z

lemma shift_identity {n : ℕ} {z : ℂ} (hn : 0 < (n:ℝ)) (hz : z ≠ 0) :
    adjust n z = (log (refv n z)-log (v 0))/3 + R T₀ := by
  have hp : 0 < T₀ := by linarith [Tabs]
  rw [refv,log_ofReal_mul (by positivity) hz,v_zero,← ofReal_log (by positivity),R_T,
    Real.log_div hp.ne' (by positivity),Real.log_mul (by norm_num) hn.ne',
    Real.log_div (by positivity) (by norm_num)]
  unfold adjust drift ℓ T₀
  rw [Real.log_div (by positivity : Real.pi/2 ≠ 0) (by positivity)]
  push_cast
  ring

lemma Rdiff {t : ℂ} (ht : ‖t‖ < T₀) : ‖R t-R T₀‖ ≤ 100*‖d t‖ := by
  have he : R t - R T₀ = p t*(1/3+t/2) - d t * (1/3+(t+T₀)/4) + q t/6 := by
    rw [R_T,R,q,d,T₀]
    push_cast
    ring
  have ha : ‖1/3+(t+T₀)/4‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_div,norm_div,Complex.norm_ofNat,Complex.norm_ofNat,norm_one]
    have hh := norm_add_le t (T₀:ℂ)
    rw [Tnorm] at hh
    linarith [T₀_range.2]
  rw [he]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add_left (norm_sub_le _ _) _).trans ?_
  rw [norm_mul,norm_mul,norm_div,Complex.norm_ofNat]
  nlinarith [mul_le_mul (pupper ht) (fac_abs ht) (norm_nonneg _)
    (by positivity),qupper ht,dlt ht,norm_nonneg (d t)]

structure Join (n k : ℕ) (x z : ℂ) : Prop extends Win n k x where
  re : 37 ≤ z.re
  zlo : (k:ℝ)/2 ≤ ‖z‖
  zhi : ‖z‖ ≤ 4*(k:ℝ)^2
  dx : ‖x - (T₀:ℂ)/n‖ ≤ 40*(k:ℝ)^2/n^2
  ds : ‖sep n k x - z - adjust n z‖ ≤ 100/(k:ℝ)

namespace Join
variable {n k : ℕ} {x z : ℂ} (h : Join n k x z)
include h
lemma zp : 0 < ‖z‖ := by linarith [h.zlo,h.kp]
lemma zne : z ≠ 0 := norm_pos_iff.mp h.zp
lemma pre : ‖((n-k:ℕ):ℂ)*x‖ < T₀ := h.inside le_rfl
lemma sd : ‖sep n k x - z‖ ≤ 6*ℓ n := by
  have hu : ‖z‖ ≤ n := by
    linarith [h.zhi,h.pow_le (show 2≤7 by norm_num),sq_nonneg (k:ℝ)]
  have ha : 100/(k:ℝ) ≤ 1 := by rw [div_le_iff₀ h.kp]; linarith [h.big]
  linarith [norm_sub_norm_le (sep n k x-z) (adjust n z),h.ds,h.bound_shift h.re hu,h.hL]
lemma slo : (k:ℝ)/4 ≤ ‖sep n k x‖ := by
  have hh := norm_sub_norm_le z (sep n k x)
  rw [norm_sub_rev] at hh
  linarith [h.sd,h.kl,h.lpos,h.zlo]
lemma shi : ‖sep n k x‖ ≤ 5*(k:ℝ)^2 := by
  nlinarith [norm_sub_norm_le (sep n k x) z,h.sd,h.kl,h.zhi,h.kone]
lemma sz : ‖z‖ ≤ 2*‖sep n k x‖ := by
  have hh := norm_sub_norm_le z (sep n k x)
  rw [norm_sub_rev] at hh
  linarith [h.sd,h.kl,h.lpos,h.slo]

lemma short : ‖d ((n-k:ℕ)*x)‖ ≤ 10*(k:ℝ)^2/n := by
  rw [show d ((n-k:ℕ)*x)=x*sep n k x by unfold sep; rw [mul_div_cancel₀ _ h.xne],norm_mul]
  exact (mul_le_mul h.x2 h.shi (norm_nonneg _) (by positivity)).trans (by exact le_of_eq (by ring))
lemma dsmall : ‖d ((n-k:ℕ)*x)‖ ≤ 1/(k:ℝ)^3 := by
  refine h.short.trans ?_
  have hn := h.np
  have hk := h.kp
  field_simp
  linarith [h.pow_le (show 5≤7 by norm_num),pow_nonneg hk.le 5]
lemma done : ‖d ((n-k:ℕ)*x)‖ ≤ 1 := h.dsmall.trans (by
  rw [div_le_iff₀ (by have := h.kp; positivity),one_mul]; exact one_le_pow₀ h.kone)
lemma d2 : ‖d ((n-k:ℕ)*x)‖^2 ≤ 1/(n:ℝ) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) h.short 2).trans ?_
  have hn := h.np
  field_simp
  linarith [h.pow_le (show 4≤7 by norm_num),sq_nonneg ((k:ℝ)^2)]

lemma vdiff : ‖v ((n-k:ℕ)*x) - refv n z‖ ≤ 20*ℓ n/n := by
  have hn := h.np
  have hk := h.kp
  have hl := h.lpos
  let t := ((n-k:ℕ):ℂ)*x
  have ha : ‖v t - d t/2‖ ≤ 1/(n:ℝ) := by
    have hh : ‖d t / 2‖ ≤ 1 := by rw [norm_div,Complex.norm_ofNat]; linarith [show ‖d t‖≤1 from h.done]
    refine (sc_small hh).1.trans ?_
    rw [norm_div,Complex.norm_ofNat]
    have ht : ‖d t‖^3 ≤ ‖d t‖^2 := pow_le_pow_of_le_one (norm_nonneg _) h.done (by norm_num)
    linarith [show ‖d t‖^2 ≤ 1/(n:ℝ) from h.d2,pow_nonneg (norm_nonneg (d t)) 3]
  have hq : ‖(x - (T₀:ℂ)/n)*z‖ ≤ 1/(n:ℝ) := by
    rw [norm_mul]
    refine (mul_le_mul h.dx h.zhi (norm_nonneg _) (by positivity)).trans ?_
    field_simp
    linarith [h.pow_le (show 4≤7 by norm_num),sq_nonneg ((k:ℝ)^2)]
  have hh : ‖x*(sep n k x-z)‖ ≤ 2/(n:ℝ)*(6*ℓ n) := by
    rw [norm_mul]
    exact mul_le_mul h.x2 h.sd (norm_nonneg _) (by positivity)
  have he : d t/2-refv n z = (x*(sep n k x-z)+(x-(T₀:ℂ)/n)*z)/2 := by
    unfold refv
    push_cast
    rw [show x*(sep n k x-z)=d t-x*z by rw [mul_sub]; unfold sep; rw [mul_div_cancel₀ _ h.xne]]
    ring
  change ‖v t-refv n z‖ ≤ _
  rw [show v t-refv n z=v t-d t/2+(d t/2-refv n z) by ring,he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_div,Complex.norm_ofNat]
  refine (add_le_add ha (div_le_div_of_nonneg_right
    ((norm_add_le _ _).trans (add_le_add hh hq)) (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  field_simp
  linarith [h.hL]
lemma rlow : (k:ℝ)/(4*n) ≤ ‖refv n z‖ := by
  have hn := h.np
  have ht : 0 < T₀ := by linarith [Tabs]
  rw [refv,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  calc
    _ = 1/(2*(n:ℝ)) * (k/2) := by ring
    _ ≤ _ := mul_le_mul (by gcongr; linarith [Tabs]) h.zlo (by positivity) (by positivity)

lemma cost_shift : ‖cost ((n-k:ℕ)*x)-adjust n z‖ ≤ 1000*ℓ n/k := by
  have hk := h.kp
  have hn := h.np
  have hl := h.lpos
  have ht : 0 < T₀ := by linarith [Tabs]
  have hp : 0 < (refv n z).re := by
    rw [refv,Complex.re_ofReal_mul]
    have := h.re
    exact mul_pos (by positivity) (by linarith)
  let t := ((n-k:ℕ):ℂ)*x
  have hv : ‖(v t-refv n z)*(refv n z)⁻¹‖ ≤ 80*ℓ n/k := by
    rw [norm_mul,norm_inv,← div_eq_mul_inv]
    refine (div_le_div₀ (by positivity) h.vdiff (by positivity) h.rlow).trans ?_
    field_simp; norm_num
  have hb : 80*ℓ n/k ≤ 1/2 := by
    rw [div_le_iff₀ hk]; linarith [h.kl]
  have hr : ‖R t-R T₀‖ ≤ 100/(k:ℝ) := by
    refine (Rdiff h.pre).trans ?_
    have hh := h.dsmall.trans (one_div_le_one_div_of_le hk
      (le_self_pow₀ h.kone (show (3:ℕ) ≠ 0 by norm_num)))
    exact (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 100)).trans (by exact le_of_eq (by ring))
  change ‖cost t - adjust n z‖ ≤ _
  rw [shift_identity hn h.zne,cost,show (log (v t)-log (v 0))/3+R t-
      ((log (refv n z)-log (v 0))/3+R T₀) =
      (log (v t)-log (refv n z))/3+(R t-R T₀) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [log_diff (vpos h.pre) hp,norm_div,Complex.norm_ofNat]
  refine (add_le_add (div_le_div_of_nonneg_right
    ((Complex.norm_log_one_add_half_le_self (hv.trans hb)).trans
      (mul_le_mul_of_nonneg_left hv (by norm_num))) (by norm_num : (0:ℝ)≤3)) hr).trans ?_
  field_simp
  linarith [h.hL]
end Join
end Diag
end
end

/- Junction -/
section
noncomputable section
namespace Diag

lemma junction_alg (m : ℕ) (x z : ℂ) (hx : x≠0) (hz : z≠0) :
    (Y m x - 2/z)*z^2*(q (m*x)/x^2) =
      z^2*((p (m*x)-d (m*x))/x + (cost (m*x)-(d (m*x)/x-z)) + residual m x/x^2)
      - z*(d (m*x)/x-z)^2 - 2*z*((q (m*x)-d (m*x)^2/2)/x^2) := by
  unfold residual
  field_simp
  ring

private lemma junction_bound {k L w z J A B E H : ℝ}
    (hk : 0<k) (hl : 1 ≤ L) (hw : k/4 ≤ w) (hz : z ≤ 2*w)
    (_hw0 : 0 ≤ w) (hz0 : 0 ≤ z) (hJ : w^2/50 ≤ J)
    (ha : A ≤ 10^45*L^2/k) (hb : B ≤ 6*L) (hb0 : 0 ≤ B)
    (he : z*E ≤ w^2/k)
    (hh : H*J ≤ z^2*A + z*B^2 + 2*z*E) :
    H ≤ 10^70*L^2/k := by
  have hw' : 0 < w := by linarith
  have hj : 0 < J := lt_of_lt_of_le (by positivity) hJ
  apply le_of_mul_le_mul_right _ hj
  have h1 : z^2*A ≤ (2*w)^2*(10^45*L^2/k) :=
    mul_le_mul_of_nonneg_left ha (sq_nonneg _) |>.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz0 hz 2) (by positivity))
  have h2 : z*B^2 ≤ (2*w)*(6*L)^2 :=
    mul_le_mul hz (pow_le_pow_left₀ hb0 hb 2) (sq_nonneg _) (by positivity)
  have h3 : 2*w*(6*L)^2 ≤ 288*w^2*L^2/k := by
    rw [le_div_iff₀ hk]
    nlinarith only [mul_le_mul_of_nonneg_right hw (show 0 ≤ w*L^2 by positivity)]
  refine le_trans hh ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hJ (show 0 ≤ 10^70*L^2/k by positivity))
  refine le_trans (add_le_add (add_le_add h1 (h2.trans h3))
    (show 2*z*E ≤ 2*(w^2/k) by linarith)) ?_
  field_simp
  have hh' : 1 ≤ L^2 := by nlinarith
  linarith only [hh']

namespace Join
variable {n k : ℕ} {x z : ℂ} (h : Join n k x z)
include h

lemma Jlow : ‖sep n k x‖^2/50 ≤ ‖q ((n-k:ℕ)*x)/x^2‖ := by
  have hp := norm_pos_iff.mpr h.xne
  rw [sep,norm_div,norm_div,norm_pow,div_pow]
  rw [div_right_comm]
  exact div_le_div_of_nonneg_right (qlower h.pre) (sq_nonneg _)

lemma ps : ‖(p ((n-k:ℕ)*x)-d ((n-k:ℕ)*x))/x‖ ≤ 1/(k:ℝ) := by
  let t := ((n-k:ℕ):ℂ)*x
  have hn := h.np
  have hk := h.kp
  have hp := norm_pos_iff.mpr h.xne
  rw [norm_div,p_eq]
  calc
    _ ≤ ‖d t‖^3/‖x‖ := div_le_div_of_nonneg_right
      ((sc_small h.done).1.trans (by linarith [pow_nonneg (norm_nonneg (d t)) 3])) hp.le
    _ = ‖sep n k x‖*‖d t‖^2 := by rw [sep,norm_div]; unfold t; ring
    _ ≤ 5*(k:ℝ)^2*(1/n) := mul_le_mul h.shi h.d2 (by positivity) (by positivity)
    _ ≤ _ := by field_simp; linarith [h.pow_le (show 3≤7 by norm_num),pow_nonneg hk.le 3]

lemma qs : ‖z‖*‖(q ((n-k:ℕ)*x)-d ((n-k:ℕ)*x)^2/2)/x^2‖ ≤ ‖sep n k x‖^2/k := by
  let t := ((n-k:ℕ):ℂ)*x
  have hn := h.np
  have hk := h.kp
  have hp := norm_pos_iff.mpr h.xne
  have ha : ‖q t-d t^2/2‖ ≤ ‖d t‖^4 := by
    rw [q_eq,show 1-Complex.cos (d t) - d t^2/2=-(Complex.cos (d t)-(1-d t^2/2)) by ring,
      norm_neg]
    have hh := Complex.cos_bound h.done
    change ‖Complex.cos (d t)-(1-d t^2/2)‖ ≤ _ at hh
    linarith [pow_nonneg (norm_nonneg (d t)) 4]
  rw [norm_div,norm_pow]
  calc
    _ ≤ ‖z‖*(‖d t‖^4/‖x‖^2) := by gcongr
    _ = ‖sep n k x‖^2*(‖z‖*‖d t‖^2) := by rw [sep,norm_div]; unfold t; ring
    _ ≤ ‖sep n k x‖^2*(4*(k:ℝ)^2*(1/n)) := mul_le_mul_of_nonneg_left
      (mul_le_mul h.zhi h.d2 (by positivity) (by positivity)) (sq_nonneg _)
    _ ≤ _ := by
      rw [← mul_one_div]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      field_simp
      linarith [h.pow_le (show 3≤7 by norm_num),pow_nonneg hk.le 3]

lemma es : ‖residual (n-k) x / x^2‖ ≤ 10^44*ℓ n^2/k := by
  have hh := h.E le_rfl
  rw [Nat.cast_sub h.kn,sub_sub_cancel] at hh
  rw [norm_div,norm_pow,div_le_iff₀ (by have := norm_pos_iff.mpr h.xne; positivity),mul_comm]
  exact hh

lemma asmall :
    ‖(p ((n-k:ℕ)*x)-d ((n-k:ℕ)*x))/x +
     (cost ((n-k:ℕ)*x) - (sep n k x-z)) + residual (n-k) x/x^2‖ ≤ 10^45*ℓ n^2/k := by
  have hk := h.kp
  have hh : ‖cost ((n-k:ℕ)*x)-(sep n k x-z)‖ ≤ 1000*ℓ n/k+100/k := by
    rw [show cost ((n-k:ℕ)*x)-(sep n k x-z) =
      cost ((n-k:ℕ)*x)-adjust n z - (sep n k x-z-adjust n z) by ring]
    exact (norm_sub_le _ _).trans (add_le_add h.cost_shift h.ds)
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add h.ps hh)) h.es).trans ?_
  field_simp
  linarith [h.ll,h.hL]

theorem connect : ‖Y (n-k) x-2/z‖ * ‖z‖^2 ≤ tol n k := by
  apply junction_bound h.kp h.hL h.slo h.sz (norm_nonneg _) (norm_nonneg _)
    h.Jlow h.asmall h.sd (norm_nonneg _) h.qs
  rw [← norm_pow,← norm_mul,← norm_mul,junction_alg _ _ _ h.xne h.zne]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add_left (norm_sub_le _ _) _).trans ?_
  simp only [norm_mul,norm_pow,Complex.norm_ofNat,sep]
  exact le_rfl
end Join
end Diag
end
end

/- Inside -/
section
open Complex
noncomputable section
namespace Diag

@[simp] lemma point_im (v : ℝ) : (point v).im = v := by simp [point]
lemma point_low (v : ℝ) : 37 ≤ ‖point v‖ := (point_re v).ge.trans (Complex.re_le_norm _)
lemma point_pos_norm (v : ℝ) : 0 < ‖point v‖ := by linarith [point_low v]

lemma curve_close (k : ℕ) (v : ℝ) : ‖curve k v-B (point v)‖ ≤ 1 := by
  exact (seq_tight (point_re v).ge k).trans (sub_le_self _ (by positivity))
lemma curve_re (k : ℕ) (v : ℝ) :
    36 ≤ (curve k v).re ∧ (curve k v).re ≤ 38+Real.log ‖point v‖/3 := by
  have h := (Complex.abs_re_le_norm _).trans (curve_close k v)
  rw [abs_le,Complex.sub_re,B,Complex.add_re,point_re,Complex.div_ofNat_re,Complex.log_re] at h
  have hl := Real.log_nonneg (show 1 ≤ ‖point v‖ by linarith [point_low v])
  constructor <;> linarith
lemma curve_im (k : ℕ) (v : ℝ) : |(curve k v).im-v| ≤ 3 := by
  have h := (Complex.abs_im_le_norm _).trans (curve_close k v)
  rw [abs_le,Complex.sub_im,B,Complex.add_im,point_im,Complex.div_ofNat_im,Complex.log_im] at h
  have ht := abs_le.mp (Complex.abs_arg_le_pi (point v))
  rw [abs_le]
  constructor <;> linarith [Real.pi_lt_d2]
lemma curve_exp (k : ℕ) (v : ℝ) :
    ‖Complex.exp (curve k v)‖ ≤ Real.exp 38 * ‖point v‖^(1/3:ℝ) := by
  rw [Complex.norm_exp,Real.rpow_def_of_pos (point_pos_norm v),← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith [(curve_re k v).2])

def cutoff (k : ℕ) : ℝ := (k:ℝ)^2
def edge (k : ℕ) : ℝ := (curve k (cutoff k)).im
def height (k : ℕ) : ℝ := (curve k (cutoff k)).re
def top (n : ℕ) : ℝ := Real.pi*n
def line (k : ℕ) (v : ℝ) : ℂ := (height k:ℂ)+I*v

lemma curve_right (k : ℕ) : curve k (cutoff k) = line k (edge k) := by
  unfold line height edge
  apply Complex.ext <;> simp
lemma curve_left (k : ℕ) : curve k (-cutoff k) = line k (-edge k) := by
  rw [curve_symm,curve_right]
  simp [line]
lemma line_re (k : ℕ) (v : ℝ) : (line k v).re = height k := by simp [line]
lemma line' (k : ℕ) (v : ℝ) : HasDerivAt (line k) I v := by
  have hh : HasDerivAt (fun w : ℂ => (height k:ℂ)+I*w) I (v:ℂ) := by
    simpa using (((hasDerivAt_id' (v:ℂ)).const_mul I).const_add (height k:ℂ))
  exact hh.comp_ofReal
lemma top_bound (n : ℕ) : top n ≤ 4*(n:ℝ) := by
  unfold top
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_d2]) (by positivity)

namespace Stage
variable {n k : ℕ} {v : ℝ} (h : Stage n k)
include h

lemma upper_point (hv : |v|≤cutoff k) : ‖point v‖ ≤ 2*(k:ℝ)^2 := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [point_re,point_im,abs_of_pos (by norm_num : (0:ℝ)<37)]
  unfold cutoff at hv
  nlinarith [h.big]
lemma upper_chain (hv : |v|≤cutoff k) : ‖chain k v‖ ≤ 4*(k:ℝ)^2 :=
  large_orbit h.kone (point_re v).ge (h.upper_point hv) le_rfl
lemma small_height (hv : |v|≤cutoff k) : |(curve k v).re| ≤ 40*ℓ n := by
  have hg : ‖point v‖ ≤ n := by
    linarith [h.pow_le (show 2≤7 by norm_num),h.upper_point hv,sq_nonneg (k:ℝ)]
  have hl : Real.log ‖point v‖ ≤ ℓ n := Real.log_le_log (point_pos_norm v) hg
  rw [abs_le]
  constructor <;> linarith [(curve_re k v).1,(curve_re k v).2,h.hL]
lemma window_curve (hv : |v|≤cutoff k) : Win n k (radiusMap n (curve k v)) :=
  h.win (h.small_height hv)
lemma window_line (v : ℝ) : Win n k (radiusMap n (line k v)) := by
  apply h.win
  rw [line_re]
  exact h.small_height (le_of_eq (abs_of_nonneg (show 0 ≤ cutoff k by unfold cutoff; positivity)))
lemma Ulo : (k:ℝ)^2/2 ≤ edge k := by
  have hh := (abs_le.mp (curve_im k (cutoff k))).1
  unfold edge cutoff at *
  nlinarith [h.big]
lemma Uhi : edge k ≤ top n := by
  have hh := (abs_le.mp (curve_im k (cutoff k))).2
  have hu : (k:ℝ)^2+3 ≤ n := by
    nlinarith [h.pow_le (show 2≤7 by norm_num),h.big]
  unfold edge top
  unfold cutoff at *
  nlinarith [Real.pi_gt_d2,h.np]
lemma Upos : 0 < edge k := by exact lt_of_lt_of_le (by have := h.kp; positivity) h.Ulo

lemma inner (hv : |v|≤cutoff k) :
    ‖Y n (radiusMap n (curve k v)) - 2/point v‖ * ‖point v‖^2 ≤ 10^72*ℓ n^2/k := by
  have hk := h.kp
  have hg := h.upper_chain hv
  have hz : ‖chain k v‖ ≤ n := by
    linarith [h.pow_le (show 2≤7 by norm_num),sq_nonneg (k:ℝ)]
  have he : (k:ℂ)+ω n (curve k v) = chain k v + adjust n (chain k v) := by
    unfold chain curve ω adjust seq B
    ring
  have ho : ‖ω n (curve k v)‖ ≤ 10*(k:ℝ)^2 := by
    rw [show ω n (curve k v) = chain k v + adjust n (chain k v) - (k:ℂ) by linear_combination he]
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add_left (norm_add_le _ _) _).trans ?_
    rw [Complex.norm_natCast]
    nlinarith [h.bound_shift (chain_re k v) hz,h.kl,h.lpos,h.kone]
  have hj : Join n k (radiusMap n (curve k v)) (chain k v) := by
    refine ⟨h.window_curve hv,chain_re k v,?_,hg,h.scale_diff ho,?_⟩
    · exact le_trans (by linarith) (orbit_norm (point_re v).ge k)
    · rw [sub_sub,← he]
      exact h.sep_diff ho
  exact (h.window_curve hv).stability (point_re v).ge (h.upper_point hv) hj.connect
end Stage
end Diag
end
end

/- Contour -/
section
open MeasureTheory Set OMA.S_oeis_a290354 Complex
noncomputable section
namespace Diag

def amp (n : ℕ) : ℝ := (a n:ℝ)*(T₀/n)^n * Real.exp (ℓ n/3-drift)
def normalized (n : ℕ) : ℝ := (n:ℝ)*amp n
def primitive (n : ℕ) (u : ℂ) :=
  Complex.exp u * prim n (radiusMap n u) + (amp n:ℂ)*u
def form (n : ℕ) (u du : ℝ → ℂ) (v : ℝ) :=
  Complex.exp (u v) * Y n (radiusMap n (u v)) * du v
def arc (n : ℕ) (u du : ℝ → ℂ) (a b : ℝ) := ∫ v in a..b, form n u du v

lemma scaled {n : ℕ} (hn : (n:ℂ) ≠ 0) (u : ℂ) :
    Complex.exp u*((T n n:ℂ)*(radiusMap n u)^n) = (amp n:ℂ) := by
  rw [radiusMap,mul_pow,← Complex.exp_nat_mul,mul_neg,mul_div_cancel₀ _ hn]
  rw [show Complex.exp u * ((T n n:ℂ)*(((T₀:ℂ)/n)^n*Complex.exp (-ω n u))) =
      (T n n:ℂ)*((T₀:ℂ)/n)^n*(Complex.exp u*Complex.exp (-ω n u)) by ring,
      ← Complex.exp_add,amp,a]
  unfold ω
  push_cast
  congr 2
  ring

lemma radiusMap' (n : ℕ) (u : ℂ) :
    HasDerivAt (radiusMap n) (-(radiusMap n u/n)) u := by
  have h := (((hasDerivAt_id' u).const_add (drift:ℂ)).sub_const ((ℓ n:ℂ)/3)).div_const (n:ℂ)
  convert! ((h.neg).cexp).const_mul ((T₀:ℂ)/n) using 1
  unfold radiusMap ω
  simp only [Pi.neg_apply]
  ring

lemma primitive' {n : ℕ} (hn : 0<n) {u : ℂ} (hu : ‖radiusMap n u‖<1) :
    HasDerivAt (primitive n) (Complex.exp u * Y n (radiusMap n u)) u := by
  have hn' : (n:ℂ)≠0 := by exact_mod_cast hn.ne'
  have hh := (prim' hn hu).comp u (radiusMap' n u)
  convert! ((Complex.hasDerivAt_exp u).mul hh).add ((hasDerivAt_id' u).const_mul (amp n:ℂ)) using 1
  simp only [Function.comp_apply]
  rw [← scaled hn' u]
  linear_combination -(Complex.exp u)*(prim_eq hn hu)

lemma form_cont {n : ℕ} (hn : 0<n) {u du : ℝ → ℂ} (hc : Continuous u) (hd : Continuous du)
    {v : ℝ} (hv : ‖radiusMap n (u v)‖<1) : ContinuousAt (form n u du) v :=
  ((hc.continuousAt.cexp.mul (((Y_cont hn hv).comp (radiusMap' n (u v)).continuousAt).comp hc.continuousAt)).mul hd.continuousAt)

lemma arc_eq {n : ℕ} (hn : 0<n) {u du : ℝ → ℂ}
    (hu : ∀ v, HasDerivAt u (du v) v) (hd : Continuous du) {a b : ℝ}
    (hx : ∀ v ∈ uIcc a b, ‖radiusMap n (u v)‖ < 1) :
    arc n u du a b = primitive n (u b) - primitive n (u a) := by
  have hc := continuous_iff_continuousAt.mpr (fun v => (hu v).continuousAt)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=primitive n ∘ u)
    (f':=form n u du) (fun v hv => (primitive' hn (hx v hv)).comp v (hu v))
    ((continuousOn_of_forall_continuousAt (fun v hv =>
      form_cont hn hc hd (hx v hv))).intervalIntegrable)

def outside (n k : ℕ) (a b : ℝ) := arc n (line k) (fun _ => I) a b
def center (n k : ℕ) := arc n (curve k) (dcurve k) (-cutoff k) (cutoff k)
def contour (n k : ℕ) :=
  outside n k (-top n) (-edge k) + center n k + outside n k (edge k) (top n)

lemma jump {n : ℕ} (hn : (n:ℂ)≠0) (k : ℕ) :
    primitive n (line k (top n))-primitive n (line k (-top n)) =
      2*Real.pi*I*(normalized n:ℂ) := by
  have hu : line k (top n) = line k (-top n)+n*(2*Real.pi*I) := by
    unfold line top
    push_cast
    ring
  have hx : radiusMap n (line k (top n))=radiusMap n (line k (-top n)) := by
    rw [radiusMap,radiusMap,hu,show -(ω n (line k (-top n)+n*(2*Real.pi*I))/n) =
        -(ω n (line k (-top n))/n) - 2*Real.pi*I by unfold ω; field_simp; ring,
      Complex.exp_sub,Complex.exp_two_pi_mul_I,div_one]
  rw [primitive,primitive,hx,hu,Complex.exp_add,Complex.exp_nat_mul_two_pi_mul_I,normalized]
  push_cast
  ring

namespace Stage
variable {n k : ℕ} (h : Stage n k)
include h
lemma npos : 0 < n := by exact_mod_cast h.np
lemma form_line : Continuous (form n (line k) (fun _ => I)) := by
  have hc := continuous_iff_continuousAt.mpr (fun v => (line' k v).continuousAt)
  exact continuous_iff_continuousAt.mpr (fun v =>
    form_cont h.npos hc continuous_const (by linarith [(h.window_line v).xsmall]))
lemma line_arc (a b : ℝ) :
    outside n k a b = primitive n (line k b)-primitive n (line k a) :=
  arc_eq h.npos (line' k) continuous_const (fun v _ => by linarith [(h.window_line v).xsmall])
lemma extract : contour n k = 2*Real.pi*I*(normalized n:ℂ) := by
  have hm : -cutoff k ≤ cutoff k := neg_le_self (by unfold cutoff; positivity)
  have h1 : center n k = primitive n (curve k (cutoff k))-primitive n (curve k (-cutoff k)) := by
    apply arc_eq h.npos (curve' k) (dcurve_cont k)
    rw [uIcc_of_le hm]
    intro v hv
    linarith [(h.window_curve (abs_le.mpr hv)).xsmall]
  rw [contour,h.line_arc,h.line_arc,h1,curve_right,curve_left,← jump h.nne k]
  ring
end Stage
end Diag
end
end

/- Outside -/
section
open Complex
noncomputable section
namespace Diag

lemma jordan {n : ℕ} {v : ℝ} (hn : 0<(n:ℝ)) (hv : |v| ≤ top n) :
    |v|/(2*n) ≤ ‖Complex.exp (I*((-(v/n):ℝ):ℂ))-1‖ := by
  rw [Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  have ht : |-(v/n)/2| ≤ Real.pi/2 := by
    rw [abs_div,abs_neg,abs_div,abs_of_pos hn,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ hn).mpr hv) (by norm_num)
  have hs := Real.mul_abs_le_abs_sin ht
  rw [abs_div,abs_neg,abs_div,abs_of_pos hn,abs_of_pos (by norm_num : (0:ℝ)<2)] at hs
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ)≤2))
  have hp := Real.pi_pos
  field_simp
  nlinarith [Real.pi_lt_d2,abs_nonneg v]

lemma angular {r : ℝ} {u : ℂ} (hr : 0 ≤ r) (hu : ‖u‖=1) :
    ‖u-1‖ ≤ 2*‖d (r*u)‖ := by
  have ht : ‖d ((r:ℂ)*u)‖ ≥ |T₀-r| := by
    have hh := abs_norm_sub_norm_le (T₀:ℂ) ((r:ℂ)*u)
    rwa [Tnorm,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr,hu,mul_one] at hh
  have hh : ‖(T₀:ℂ)*(u-1)‖ ≤ 2*‖d ((r:ℂ)*u)‖ := by
    rw [show (T₀:ℂ)*(u-1)=(T₀-(r:ℂ))*u-d ((r:ℂ)*u) by unfold d; ring]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,hu,mul_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    linarith
  rw [norm_mul,Tnorm] at hh
  exact (le_mul_of_one_le_left (norm_nonneg _) T₀_range.1.le).trans hh

def rim (n k : ℕ) (v : ℝ) : ℂ := radiusMap n (line k v)

lemma rim_turn (n k : ℕ) (v : ℝ) :
    rim n k v = ((T₀/n*Real.exp (-((drift+height k-ℓ n/3)/n)):ℝ):ℂ) *
      Complex.exp (I*((-(v/n):ℝ):ℂ)) := by
  unfold rim radiusMap ω line
  rw [Complex.ofReal_mul,Complex.ofReal_exp,mul_assoc,← Complex.exp_add]
  push_cast
  congr 2
  ring

structure Far (n k : ℕ) (v : ℝ) : Prop extends Stage n k where
  hi : |v| ≤ top n
  lo : edge k ≤ |v|

def headY (n k : ℕ) (x : ℂ) := x*(p ((n-k:ℕ)*x)/q ((n-k:ℕ)*x))

namespace Far
variable {n k : ℕ} {v : ℝ} (h : Far n k v)
include h
lemma w : Win n k (rim n k v) := h.window_line v
lemma pre : ‖((n-k:ℕ):ℂ)*rim n k v‖ < T₀ := h.w.inside le_rfl
lemma vpos : 0 < |v| := h.Upos.trans_le h.lo
lemma vbig : 10^90*(k:ℝ) ≤ |v| := by
  have hh : (k:ℝ)^2/2 ≤ |v| := h.Ulo.trans h.lo
  nlinarith [h.big]
lemma vs : |v| ≤ 4*(n:ℝ) := h.hi.trans (top_bound n)
lemma dlow : |v|/(4*n) ≤ ‖d ((n-k:ℕ)*rim n k v)‖ := by
  have ht : 0 < T₀ := by linarith [Tabs]
  let r := (n-k:ℕ)*(T₀/n*Real.exp (-((drift+height k-ℓ n/3)/n)))
  let f := Complex.exp (I*((-(v/n):ℝ):ℂ))
  have hr : 0 ≤ r := by unfold r; positivity
  have hf : ‖f‖=1 := by simp [f,Complex.norm_exp]
  have he : ((n-k:ℕ):ℂ)*rim n k v = (r:ℂ)*f := by
    rw [rim_turn]
    unfold r f
    push_cast
    ring
  rw [he]
  have hh := (jordan h.np h.hi).trans (angular hr hf)
  rw [show |v|/(4*n)=|v|/(2*n)/2 by ring]
  linarith
lemma dfrac : ‖rim n k v‖ / ‖d ((n-k:ℕ)*rim n k v)‖ ≤ 8/|v| := by
  have hn := h.np
  have hv := h.vpos
  exact (div_le_div₀ (by positivity) h.w.x2 (by positivity) h.dlow).trans (by field_simp; norm_num)
lemma qfrac : ‖rim n k v‖^2 / ‖q ((n-k:ℕ)*rim n k v)‖ ≤ 3200/|v|^2 := by
  have hp := norm_pos_iff.mpr (dnonzero h.pre)
  refine (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (qlower h.pre)).trans ?_
  have ht := pow_le_pow_left₀ (show 0 ≤ ‖rim n k v‖ / ‖d ((n-k:ℕ)*rim n k v)‖ by positivity)
    h.dfrac 2
  rw [div_pow,div_pow] at ht
  rw [div_div_eq_mul_div]
  simp only [div_eq_mul_inv] at ht ⊢
  linarith

lemma head : ‖headY n k (rim n k v)‖ ≤ 20000/|v| := by
  let x := rim n k v
  let t := ((n-k:ℕ):ℂ)*x
  have hn := norm_pos_iff.mpr (dnonzero h.pre)
  have hv := h.vpos
  rw [headY,norm_mul,norm_div]
  have hq : ‖p t‖/‖q t‖ ≤ 2000/‖d t‖ := by
    refine (div_le_div₀ (by positivity) (pupper h.pre) (by positivity) (qlower h.pre)).trans ?_
    change 40*‖d t‖/(‖d t‖^2/50) ≤ 2000/‖d t‖
    have hp : 0 < ‖d t‖ := hn
    field_simp
    norm_num
  refine (mul_le_mul_of_nonneg_left hq (norm_nonneg x)).trans ?_
  have hh : ‖x‖/‖d t‖ ≤ 8/|v| := h.dfrac
  simp only [div_eq_mul_inv] at hh ⊢
  linarith [show 0 ≤ |v|⁻¹ by positivity]

lemma start : ‖Y (n-k) (rim n k v)-headY n k (rim n k v)‖ ≤ 10^8*ℓ n/|v|^2 := by
  let x := rim n k v
  let t := ((n-k:ℕ):ℂ)*x
  have hp := norm_pos_iff.mpr (qnonzero h.pre)
  have hv := h.vpos
  have hl := h.lpos
  have hh : ‖residual (n-k) x‖ ≤ ‖x‖^2 :=
    (h.w.E le_rfl).trans (mul_le_of_le_one_right (sq_nonneg _) (h.w.small_E le_rfl))
  have hq : q t ≠ 0 := qnonzero h.pre
  have he : Y (n-k) x - headY n k x = (residual (n-k) x + x^2*cost t)/q t := by
    unfold headY residual
    change Y (n-k) x - x*(p t/q t) = (Y (n-k) x*q t-x*p t-x^2*cost t+x^2*cost t)/q t
    field_simp
    ring
  change ‖Y (n-k) x-headY n k x‖ ≤ _
  rw [he,norm_div]
  have hc : ‖cost t‖ ≤ 2000*ℓ n := h.w.cost le_rfl
  have hp' : 0 < ‖q t‖ := hp
  calc
    _ ≤ (‖x‖^2+‖x‖^2*(2000*ℓ n))/‖q t‖ := by
      apply div_le_div_of_nonneg_right _ hp'.le
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,norm_pow]
      exact add_le_add hh (mul_le_mul_of_nonneg_left hc (sq_nonneg _))
    _ = (‖x‖^2/‖q t‖)*(1+2000*ℓ n) := by ring
    _ ≤ 3200/|v|^2*(1+2000*ℓ n) :=
      mul_le_mul_of_nonneg_right h.qfrac (by positivity)
    _ ≤ _ := by field_simp; linarith [h.hL]
end Far
end Diag
end
end

/- FarTail -/
section
noncomputable section
namespace Diag

lemma increment {v : ℝ} {y u : ℂ} (hv : 10^12 ≤ v)
    (hy : ‖y‖ ≤ 30000/v) (hu : ‖u‖ ≤ 256/v^2) :
    ‖Complex.exp (y+u)-1-y‖ ≤ 10^10/v^2 := by
  have hp : 0<v := by linarith
  have hh : ‖y+u‖ ≤ 40000/v := by
    refine (norm_add_le _ _).trans ((add_le_add hy hu).trans ?_)
    field_simp
    linarith
  have h1 := hh.trans (show 40000/v ≤ 1 by rw [div_le_iff₀ hp]; linarith)
  rw [show Complex.exp (y+u)-1-y = Complex.exp (y+u)-1-(y+u)+u by ring]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((Complex.norm_exp_sub_one_sub_id_le h1).trans
    (pow_le_pow_left₀ (norm_nonneg _) hh 2)) hu).trans ?_
  field_simp
  norm_num

namespace Far
variable {n k : ℕ} {v : ℝ} (h : Far n k v)
include h

lemma small_extra {m : ℕ} (hm : m ≤ n) :
    ‖extra m (rim n k v)‖ ≤ 256/|v|^2 := by
  have hn := h.np
  have hv := h.vpos
  refine (extra_bound m (h.w.tiny hm) h.w.xsmall).trans ?_
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h.w.x2 2)
    (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  field_simp
  nlinarith [h.vs,abs_nonneg v]

lemma finish : ‖Y n (rim n k v) - headY n k (rim n k v)‖ ≤ 10^12*(k:ℝ)/|v|^2 := by
  have hv := h.vpos
  have hk := h.kn
  let x := rim n k v
  have he (i : ℕ) (hi : i ≤ k) :
      ‖Y (n-k+i) x - headY n k x‖ ≤ (10^8*ℓ n + 10^10*i)/|v|^2 := by
    induction i with
    | zero => simpa [x] using h.start
    | succ i ih =>
      have hi' : (i:ℝ) ≤ k := by exact_mod_cast (show i≤k by omega)
      have hh : ‖Y (n-k+i) x - headY n k x‖ ≤ 1000/|v| := by
        refine (ih (by omega)).trans ?_
        field_simp
        linarith [h.vbig,h.kl,h.kp,h.lpos]
      have hh' : ‖Y (n-k+i) x‖ ≤ 30000/|v| := by
        have ha : ‖headY n k x‖ ≤ 20000/|v| := h.head
        exact le_trans (sub_le_iff_le_add.mp ((norm_sub_norm_le _ _).trans hh))
          ((add_le_add le_rfl ha).trans (by field_simp; norm_num))
      have hb := increment (show 10^12 ≤ |v| by linarith [h.vbig,h.kone]) hh'
        (h.small_extra (show n-k+i ≤ n by omega))
      have hd : ‖Y (n-k+(i+1)) x-Y (n-k+i) x‖ ≤ 10^10/|v|^2 := by
        rw [← Nat.add_assoc,next _ (show ‖x‖<1 from lt_of_le_of_lt h.w.xsmall (by norm_num))]
        exact hb
      rw [show Y (n-k+(i+1)) x-headY n k x =
        Y (n-k+(i+1)) x-Y (n-k+i) x+(Y (n-k+i) x-headY n k x) by ring]
      refine (norm_add_le _ _).trans ((add_le_add hd (ih (by omega))).trans ?_)
      rw [Nat.cast_succ]
      exact le_of_eq (by ring)
  have hh := he k le_rfl
  rw [Nat.sub_add_cancel hk] at hh
  refine hh.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
  linarith [h.kl,h.kp,h.lpos]
end Far
end Diag
end
end

/- ArcTail -/
section
open Complex MeasureTheory Set
noncomputable section
namespace Diag

def smallD (n k : ℕ) (x : ℂ) :=
  (headY n k x + (n-k:ℕ)*(x^2/q ((n-k:ℕ)*x)))/n
def outerP (n k : ℕ) (v : ℝ) := Complex.exp (line k v)*headY n k (rim n k v)
def outerD (n k : ℕ) (v : ℝ) :=
  Complex.exp (line k v)*(headY n k (rim n k v)-smallD n k (rim n k v))*I
def outerC (_n k : ℕ) := Real.exp (height k)*(10^13*k)

lemma rim' (n k : ℕ) (v : ℝ) : HasDerivAt (rim n k) (-(rim n k v/n)*I) v :=
  (radiusMap' n (line k v)).comp v (line' k v)

namespace Stage
variable {n k : ℕ} (h : Stage n k)
include h
lemma rpre (v : ℝ) : ‖((n-k:ℕ):ℂ)*rim n k v‖ < T₀ := (h.window_line v).inside le_rfl
lemma outer' (v : ℝ) : HasDerivAt (outerP n k) (outerD n k v) v := by
  let t := ((n-k:ℕ):ℂ)*rim n k v
  have hn : q t ≠ 0 := qnonzero (h.rpre v)
  have hd : HasDerivAt (fun z => p z/q z) (1/q t) t := by
    convert! (p' t).div (q' t) hn using 1
    field_simp
    linear_combination -pq t
  have hx := rim' n k v
  have hy := hx.mul (hd.comp v (hx.const_mul ((n-k:ℕ):ℂ)))
  convert! ((line' k v).cexp.mul hy) using 1
  simp only [Function.comp_apply,Pi.mul_apply]
  unfold outerD smallD headY t
  ring
lemma outer_cont : Continuous (outerD n k) := by
  have hr := continuous_iff_continuousAt.mpr (fun v => (rim' n k v).continuousAt)
  have hm := continuous_iff_continuousAt.mpr (fun v => (line' k v).continuousAt)
  have hp : Continuous p := continuous_iff_continuousAt.mpr (fun t => (p' t).continuousAt)
  have hq : Continuous q := continuous_iff_continuousAt.mpr (fun t => (q' t).continuousAt)
  have hn : ∀ v, q (((n-k:ℕ):ℂ)*rim n k v) ≠ 0 := fun v => qnonzero (h.rpre v)
  have ht : Continuous (fun v => ((n-k:ℕ):ℂ)*rim n k v) := continuous_const.mul hr
  have hh : Continuous (fun v => headY n k (rim n k v)) :=
    hr.mul ((hp.comp ht).div (hq.comp ht) hn)
  have hs : Continuous (fun v => smallD n k (rim n k v)) :=
    (hh.add (continuous_const.mul ((hr.pow 2).div (hq.comp ht) hn))).div_const _
  exact (hm.cexp.mul (hh.sub hs)).mul continuous_const
lemma positiveC : 0 < outerC n k := by unfold outerC; have := h.kp; positivity
end Stage

namespace Far
variable {n k : ℕ} {v : ℝ} (h : Far n k v)
include h
lemma Dbound : ‖smallD n k (rim n k v)‖ ≤ 10^5/v^2 := by
  have hn := h.np
  have hv := h.vpos
  rw [smallD,norm_div,Complex.norm_natCast]
  refine (div_le_div_of_nonneg_right (norm_add_le _ _) hn.le).trans ?_
  rw [norm_mul,norm_div,norm_pow,Complex.norm_natCast,← sq_abs v]
  have hm : ((n-k:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n k
  refine (div_le_div_of_nonneg_right
    (add_le_add h.head (mul_le_mul hm h.qfrac (by positivity) (by positivity))) hn.le).trans ?_
  field_simp
  linarith [h.vs]
lemma error_bound : ‖form n (line k) (fun _=>I) v - outerD n k v‖ ≤ outerC n k/v^2 := by
  let x := rim n k v
  have hv := h.vpos
  have ht : ‖Y n x-headY n k x‖ ≤ 10^12*(k:ℝ)/v^2 := by simpa [x,sq_abs] using h.finish
  rw [show form n (line k) (fun _=>I) v - outerD n k v =
    Complex.exp (line k v)*(Y n x-headY n k x+smallD n k x)*I by
      unfold form outerD x rim; ring,norm_mul,norm_I,mul_one,norm_mul,Complex.norm_exp,line_re]
  refine (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add ht h.Dbound)) (Real.exp_pos _).le).trans ?_
  rw [outerC,mul_div_assoc (Real.exp (height k))]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith [h.kone]) (sq_nonneg _)
lemma Pbound : ‖outerP n k v‖ ≤ outerC n k/edge k := by
  rw [outerP,norm_mul,Complex.norm_exp,line_re,outerC,mul_div_assoc]
  refine mul_le_mul_of_nonneg_left (h.head.trans ?_) (Real.exp_pos _).le
  have hh : 20000 ≤ 10^13*(k:ℝ) := by linarith [h.kone]
  have hp := h.Upos
  have hl := h.lo
  gcongr
end Far

lemma interval_tail {a b t : ℝ} (hab : a ≤ b) (ht : 0<t)
    (h : ∀ v ∈ Icc a b, t ≤ |v|) :
    IntervalIntegrable (fun v : ℝ => 1/v^2) volume a b ∧
    (∫ v in a..b, 1/v^2) ≤ 2/t := by
  have hn (v) (hv : v ∈ uIcc a b) : v ≠ 0 :=
    abs_pos.mp (ht.trans_le (h v (by rwa [uIcc_of_le hab] at hv)))
  have hc : ContinuousOn (fun v : ℝ => 1/v^2) (uIcc a b) :=
    continuousOn_const.div (continuousOn_id.pow 2) (fun v hv => pow_ne_zero _ (hn v hv))
  have hd (v) (hv : v ∈ uIcc a b) :
      HasDerivAt (fun x : ℝ => -1/x) (1/v^2) v := by
    simpa using! (hasDerivAt_const v (-1:ℝ)).div (hasDerivAt_id' v) (hn v hv)
  have hh (v) (hv : v ∈ Icc a b) : |-1/v| ≤ 1/t := by
    rw [abs_div,abs_neg,abs_one]
    exact one_div_le_one_div_of_le ht (h v hv)
  refine ⟨hc.intervalIntegrable,?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  have ha := (abs_le.mp (hh a ⟨le_rfl,hab⟩)).1
  have hb := (abs_le.mp (hh b ⟨hab,le_rfl⟩)).2
  rw [show 2/t=2*(1/t) by ring]
  linarith

lemma far_integral {n k : ℕ} {a b : ℝ} (hab : a≤b) (hf : ∀ v ∈ Icc a b, Far n k v) :
    ‖outside n k a b‖ ≤ 4*outerC n k/edge k := by
  have ha := hf a ⟨le_rfl,hab⟩
  have hb := hf b ⟨hab,le_rfl⟩
  have he := ha.Upos
  have hc := ha.positiveC
  obtain ⟨hi,hj⟩ := interval_tail hab he (fun v hv => (hf v hv).lo)
  have hh : ‖∫ v in a..b, form n (line k) (fun _=>I) v - outerD n k v‖ ≤
      outerC n k * (2/edge k) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le (g:=fun v=> outerC n k*(1/v^2))
      hab (Filter.Eventually.of_forall (fun v hv => ?_)) (hi.const_mul _)).trans ?_
    · rw [← mul_div_assoc,mul_one]
      exact (hf v (Ioc_subset_Icc_self hv)).error_bound
    · rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left hj hc.le
  have hx := ha.outer_cont.intervalIntegrable a b (μ:=volume)
  rw [intervalIntegral.integral_sub (ha.form_line.intervalIntegrable _ _) hx,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => ha.outer' v) hx] at hh
  have h1 : ‖outside n k a b‖-‖outerP n k b-outerP n k a‖ ≤ outerC n k*(2/edge k) :=
    (norm_sub_norm_le _ _).trans hh
  have h2 := (norm_sub_le (outerP n k b) (outerP n k a)).trans (add_le_add hb.Pbound ha.Pbound)
  simp only [div_eq_mul_inv] at h1 h2 ⊢
  linarith

end Diag
end
end

/- Eventually -/
section
open Filter
open scoped Topology
noncomputable section
namespace Diag

lemma log_top : Tendsto ℓ atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
lemma K_top : Tendsto (fun n => (K n:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp K_lim

lemma cutoff_top : Tendsto (fun n => cutoff (K n)) atTop atTop :=
  (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp K_top

lemma stages : ∀ᶠ n in atTop, Stage n (K n) := by
  have hh := ((isLittleO_log_rpow_rpow_atTop ((4:ℕ):ℝ)
    (by norm_num : (0:ℝ)<1/8)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))).bound
      (show (0:ℝ)<1/10^151 by positivity)
  filter_upwards [hh,log_top.eventually_ge_atTop 1] with n hn hl
  simp only [Function.comp_apply,Real.rpow_natCast] at hn
  have hr := Nat.lt_floor_add_one ((n:ℝ)^(1/8:ℝ))
  have hp : 0 ≤ (n:ℝ)^(1/8:ℝ) := by positivity
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg hp] at hn
  refine ⟨hl,?_,?_⟩
  · have ht : 1 ≤ ℓ n^4 := one_le_pow₀ hl
    unfold K ℓ at *
    linarith
  · have ha := pow_le_pow_left₀ (by positivity) (Nat.floor_le hp) 8
    refine ha.trans ?_
    exact le_of_eq (by
      simpa only [Nat.cast_ofNat,one_div] using Real.rpow_inv_natCast_pow
        (show 0 ≤ (n:ℝ) by positivity) (by norm_num : (8:ℕ) ≠ 0))

def radiusErr (n k : ℕ) : ℝ := 10^72*ℓ n^2/k
lemma Stage.err1 {n k : ℕ} (h : Stage n k) : radiusErr n k ≤ 1 := by
  rw [radiusErr,div_le_iff₀ h.kp]
  linarith [h.kl2,sq_nonneg (ℓ n)]
lemma err_lim : Tendsto (fun n => radiusErr n (K n)) atTop (𝓝 0) := by
  have hh : Tendsto (fun n => 1/(ℓ n)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp log_top)
  refine squeeze_zero' (Eventually.of_forall fun n => by unfold radiusErr; positivity) ?_ hh
  filter_upwards [stages] with n hn
  have hp := hn.lpos
  rw [radiusErr,div_le_div_iff₀ hn.kp (by positivity)]
  linarith [hn.hK,pow_nonneg hp.le 4]

def tailErr (k : ℕ) := Real.exp (height k)/k

lemma Stage.upper_height {n k : ℕ} (h : Stage n k) :
    Real.exp (height k) ≤ Real.exp 38 * 2^(1/3:ℝ) * (k:ℝ)^(2/3:ℝ) := by
  have ht : 0 ≤ cutoff k := by unfold cutoff; positivity
  have he := curve_exp k (cutoff k)
  rw [Complex.norm_exp] at he
  refine he.trans ?_
  have hh := Real.rpow_le_rpow (norm_nonneg _)
    (h.upper_point (le_of_eq (abs_of_nonneg ht))) (by norm_num : (0:ℝ) ≤ 1/3)
  refine (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le).trans ?_
  rw [Real.mul_rpow (by norm_num) (by positivity),
    ← Real.rpow_natCast_mul (Nat.cast_nonneg k),
    show ((2:ℕ):ℝ)*(1/3)=2/3 by norm_num,mul_assoc]
lemma tail_lim : Tendsto (fun n => tailErr (K n)) atTop (𝓝 0) := by
  have hh := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/3)).comp K_top).const_mul
    (Real.exp 38*2^(1/3:ℝ))
  rw [mul_zero] at hh
  refine squeeze_zero' (Eventually.of_forall fun n => by unfold tailErr; positivity) ?_ hh
  filter_upwards [stages] with n hn
  refine (div_le_div_of_nonneg_right hn.upper_height hn.kp.le).trans ?_
  simp only [Function.comp_apply]
  rw [mul_div_assoc,show (K n:ℝ)^(2/3:ℝ)/K n = (K n:ℝ)^(-(1/3:ℝ)) by
    rw [show -(1/3:ℝ)=2/3-1 by norm_num,Real.rpow_sub hn.kp,Real.rpow_one]]

end Diag
end
end

/- Center -/
section
open Complex Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace Diag

def coreP (k : ℕ) (v : ℝ) := 2*Complex.exp (curve k v)/point v
def dominant (k : ℕ) (v : ℝ) := 2*I*(Complex.exp (curve k v)/point v^2)
def coreD (k : ℕ) (v : ℝ) :=
  Complex.exp (curve k v)*(2/point v)*dcurve k v - dominant k v
def cut (n k : ℕ) : ℝ → ℂ := (Ioc (-cutoff k) (cutoff k)).indicator
  (fun v => form n (curve k) (dcurve k) v - coreD k v)
def rayWeight (v : ℝ) := Real.exp 38 * ‖ray (5/3) v‖

lemma point_ne (v : ℝ) : point v ≠ 0 := norm_pos_iff.mp (point_pos_norm v)
lemma core' (k : ℕ) (v : ℝ) : HasDerivAt (coreP k) (coreD k v) v := by
  convert! ((curve' k v).cexp.const_mul 2).div (point' v) (point_ne v) using 1
  unfold coreD dominant
  have := point_ne v
  field_simp
lemma core_cont (k : ℕ) : Continuous (coreD k) := by
  have hp : Continuous point := continuous_iff_continuousAt.mpr (fun v => (point' v).continuousAt)
  have hd := (curve_cont k).cexp
  exact ((hd.mul (continuous_const.div hp point_ne)).mul (dcurve_cont k)).sub
    (continuous_const.mul (hd.div (hp.pow 2) (fun v => pow_ne_zero _ (point_ne v))))
lemma cutoff_pair (k : ℕ) : -cutoff k ≤ cutoff k := neg_le_self (by unfold cutoff; positivity)
lemma rayWeight_nn (v : ℝ) : 0 ≤ rayWeight v := by unfold rayWeight; positivity
lemma rayWeight_int : Integrable rayWeight :=
  (ray_int (by norm_num : (1:ℝ)<5/3)).norm.const_mul _
lemma curve_rayWeight (k : ℕ) (v : ℝ) :
    ‖Complex.exp (curve k v)‖ / ‖point v‖^2 ≤ rayWeight v := by
  refine (div_le_div_of_nonneg_right (curve_exp k v) (sq_nonneg _)).trans ?_
  unfold rayWeight
  rw [ray_norm,mul_div_assoc,← Real.rpow_natCast (‖point v‖) 2,← Real.rpow_sub (point_pos_norm v)]
  norm_num
lemma dominant_rayWeight (k : ℕ) (v : ℝ) : ‖dominant k v‖ ≤ 2*rayWeight v := by
  rw [dominant,norm_mul,norm_mul,Complex.norm_ofNat,norm_I,mul_one,norm_div,norm_pow]
  exact mul_le_mul_of_nonneg_left (curve_rayWeight k v) (by norm_num)

namespace Stage
variable {n k : ℕ} (h : Stage n k)
include h

lemma core_int : IntervalIntegrable (form n (curve k) (dcurve k)) volume (-cutoff k) (cutoff k) := by
  apply ContinuousOn.intervalIntegrable
  refine continuousOn_of_forall_continuousAt ?_
  rw [uIcc_of_le (cutoff_pair k)]
  intro v hv
  exact form_cont h.npos (curve_cont k) (dcurve_cont k)
    (by linarith [(h.window_curve (abs_le.mpr hv)).xsmall])
lemma cut_int : Integrable (cut n k) :=
  (h.core_int.sub ((core_cont k).intervalIntegrable _ _)).1.integrable_indicator measurableSet_Ioc
lemma cut_eq : (∫ v, cut n k v) = center n k - (coreP k (cutoff k)-coreP k (-cutoff k)) := by
  have hc := (core_cont k).intervalIntegrable (-cutoff k) (cutoff k) (μ:=volume)
  rw [cut,integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le (cutoff_pair k),
    intervalIntegral.integral_sub h.core_int hc,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => core' k v) hc]
  rfl

lemma core_bound {v : ℝ} (hv : v ∈ Ioc (-cutoff k) (cutoff k)) :
    ‖cut n k v - dominant k v‖ ≤ 6*radiusErr n k*rayWeight v := by
  have hp := point_pos_norm v
  let x := radiusMap n (curve k v)
  have hh : ‖Y n x-2/point v‖*‖point v‖^2 ≤ radiusErr n k :=
    h.inner (abs_le.mpr ⟨hv.1.le,hv.2⟩)
  rw [cut,indicator_of_mem hv,show form n (curve k) (dcurve k) v - coreD k v - dominant k v =
      Complex.exp (curve k v)*(Y n x-2/point v)*dcurve k v by unfold form coreD x; ring,
    norm_mul,norm_mul]
  have he : 0 ≤ radiusErr n k := (mul_nonneg (norm_nonneg _) (sq_nonneg _)).trans hh
  calc
    _ = ‖dcurve k v‖ * (‖Y n x-2/point v‖*‖point v‖^2) *
        (‖Complex.exp (curve k v)‖/‖point v‖^2) := by field_simp
    _ ≤ _ := mul_le_mul (mul_le_mul (dcurve_bound k v) hh (by positivity) (by norm_num))
      (curve_rayWeight k v) (by positivity) (by positivity)
lemma cut_bound (v : ℝ) : ‖(cut n k v).im‖ ≤ 8*rayWeight v := by
  rw [Real.norm_eq_abs]
  refine (Complex.abs_im_le_norm _).trans ?_
  by_cases hv : v ∈ Ioc (-cutoff k) (cutoff k)
  · linarith [norm_sub_norm_le (cut n k v) (dominant k v),h.core_bound hv,
      dominant_rayWeight k v,mul_le_mul_of_nonneg_right h.err1 (rayWeight_nn v)]
  · rw [cut,indicator_of_notMem hv,norm_zero]
    exact mul_nonneg (by norm_num) (rayWeight_nn _)

lemma endpoint {v : ℝ} (hv : |v| = cutoff k) : ‖coreP k v‖ ≤ 2*tailErr k := by
  have hk := h.kp
  have ht : (k:ℝ) ≤ ‖point v‖ := by
    have hh := Complex.abs_im_le_norm (point v)
    rw [point_im,hv] at hh
    exact (le_self_pow₀ h.kone (by norm_num : (2:ℕ)≠0)).trans hh
  have hr : (curve k v).re = height k := by
    rcases le_total 0 v with hl|hl
    · rw [abs_of_nonneg hl] at hv
      rw [hv]
      rfl
    · rw [abs_of_nonpos hl] at hv
      rw [show v= -cutoff k by linarith,curve_symm,Complex.conj_re]
      rfl
  rw [coreP,norm_div,norm_mul,Complex.norm_ofNat,Complex.norm_exp,hr,tailErr,← mul_div_assoc]
  exact div_le_div_of_nonneg_left (by positivity) hk ht

end Stage

lemma cut_limit (v : ℝ) :
    Tendsto (fun n => (cut n (K n) v).im) atTop (𝓝 (2*(result v).re)) := by
  have ht : ∀ᶠ n in atTop, v ∈ Ioc (-cutoff (K n)) (cutoff (K n)) := by
    filter_upwards [cutoff_top.eventually_gt_atTop |v|] with n hn
    exact ⟨(abs_lt.mp hn).1,(abs_lt.mp hn).2.le⟩
  have hd : Tendsto (fun n => dominant (K n) v) atTop (𝓝 (2*I*result v)) :=
    (((tpsi (point_re v).ge).comp K_lim).cexp.div_const (point v^2)).const_mul _
  have hg : Tendsto (fun n => cut n (K n) v - dominant (K n) v) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hh := (err_lim.const_mul 6).mul_const (rayWeight v)
    rw [mul_zero,zero_mul] at hh
    refine squeeze_zero' (Eventually.of_forall (fun n => norm_nonneg _)) ?_ hh
    filter_upwards [stages,ht] with n hn hv
    exact hn.core_bound hv
  have hh := hg.add hd
  simp only [sub_add_cancel,zero_add] at hh
  have he : (2*I*result v).im = 2*(result v).re := by simp [Complex.mul_im]
  rw [← he]
  exact Complex.continuous_im.continuousAt.tendsto.comp hh

lemma cut_integral_limit :
    Tendsto (fun n => ((∫ v, cut n (K n) v):ℂ).im) atTop
      (𝓝 (2*(∫ v, (result v).re))) := by
  have hh : Tendsto (fun n => ∫ v, (cut n (K n) v).im) atTop (𝓝 (∫ v, 2*(result v).re)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun v => 8*rayWeight v)
    · filter_upwards [stages] with n hn
      exact hn.cut_int.im.aestronglyMeasurable
    · filter_upwards [stages] with n hn
      exact Eventually.of_forall hn.cut_bound
    · exact rayWeight_int.const_mul _
    · exact Eventually.of_forall cut_limit
  rw [integral_const_mul] at hh
  apply hh.congr'
  filter_upwards [stages] with n hn
  exact integral_im hn.cut_int

end Diag
end
end

/- Finish -/
section
open OMA.S_oeis_a290354 OMA.R_oeis_a290354_R1
open Real MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Diag

namespace Stage
variable {n k : ℕ} (h : Stage n k)
include h

lemma bound_outer : 4*outerC n k/edge k ≤ 10^14*tailErr k := by
  have hk := h.kp
  have hp := h.Upos
  rw [outerC,tailErr]
  field_simp
  linarith [h.Ulo]

lemma outer_left : ‖outside n k (-top n) (-edge k)‖ ≤ 10^14*tailErr k := by
  refine (far_integral (neg_le_neg h.Uhi) (fun v hv => ?_)).trans h.bound_outer
  have hh : v ≤ 0 := hv.2.trans (neg_nonpos.mpr h.Upos.le)
  exact ⟨h,by rw [abs_of_nonpos hh]; linarith [hv.1],by rw [abs_of_nonpos hh]; linarith [hv.2]⟩
lemma outer_right : ‖outside n k (edge k) (top n)‖ ≤ 10^14*tailErr k := by
  refine (far_integral h.Uhi (fun v hv => ?_)).trans h.bound_outer
  have hh : 0 ≤ v := h.Upos.le.trans hv.1
  exact ⟨h,by rw [abs_of_nonneg hh]; exact hv.2,by rw [abs_of_nonneg hh]; exact hv.1⟩

lemma close : ‖contour n k - (∫ v, cut n k v)‖ ≤ 10^15*tailErr k := by
  have ht : 0 ≤ cutoff k := by unfold cutoff; positivity
  have ha := h.endpoint (abs_of_nonneg ht)
  have hb := h.endpoint (show |-cutoff k|=cutoff k by rw [abs_neg,abs_of_nonneg ht])
  rw [h.cut_eq,contour]
  rw [show outside n k (-top n) (-edge k) + center n k + outside n k (edge k) (top n) -
        (center n k-(coreP k (cutoff k)-coreP k (-cutoff k))) =
        (outside n k (-top n) (-edge k) + outside n k (edge k) (top n)) +
        (coreP k (cutoff k)-coreP k (-cutoff k)) by ring]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) (norm_sub_le _ _)).trans ?_
  linarith [h.outer_left,h.outer_right,show 0 ≤ tailErr k by unfold tailErr; positivity]
end Stage

lemma normalized_lim : Tendsto normalized atTop (𝓝 ((∫ v,(result v).re)/π)) := by
  have hd : Tendsto (fun n => (contour n (K n)-(∫ v, cut n (K n) v)).im) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hh := tail_lim.const_mul (10^15)
    rw [mul_zero] at hh
    refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hh
    filter_upwards [stages] with n hn
    rw [Real.norm_eq_abs]
    exact (Complex.abs_im_le_norm _).trans hn.close
  have ht := (hd.add cut_integral_limit).div_const (2*π)
  rw [zero_add,show 2*(∫ v,(result v).re)/(2*π)=(∫ v,(result v).re)/π by field_simp] at ht
  apply ht.congr'
  filter_upwards [stages] with n hn
  rw [Complex.sub_im,sub_add_cancel,hn.extract]
  simp [Complex.mul_im]

/-- Radius and coefficient extraction of the published reduction. -/
def circleR (n : ℕ) := π/(2*(n:ℝ)) * exp ((log ((n:ℝ)/K n)/3 - (drift+10))/n)
def circleF (n : ℕ) := (∫ t : ℝ in (0:ℝ)..2*π, ∑' k : ℕ,
    ((T n k:ℂ)*(circleR n:ℂ)^k) * Complex.exp (((k:ℂ)-n)*Complex.I*(t:ℂ))).re / (2*π)

lemma radius_eq : ∀ᶠ n in atTop, n*(K n:ℝ)^(1/3:ℝ)*circleF n = normalized n/exp 10 := by
  have hsum : ∀ᶠ n in atTop, Summable fun k : ℕ => ‖(T n k:ℂ)*(circleR n:ℂ)^k‖ :=
    absconv_at_radius (drift+10)
  filter_upwards [hsum,stages] with n hs hn
  have he : circleF n = (a n:ℝ)*(circleR n)^n := by
    unfold circleF
    rw [extract n (fun k => (T n k:ℂ)*(circleR n:ℂ)^k) hs]
    have eq : (T n n:ℂ)*(circleR n:ℂ)^n = (((a n:ℝ)*(circleR n)^n:ℝ):ℂ) := by
      simp [a]
    rw [eq,← Complex.ofReal_mul,Complex.ofReal_re]
    field_simp
  rw [he]
  have hA := normalize n (K n) hn.np hn.kp (drift+10) (a n)
  change exp (drift+10) * ((n:ℝ)*(K n:ℝ)^(1/3:ℝ)*((a n:ℝ)*(circleR n)^n)) = _ at hA
  have hB : exp drift * normalized n = (a n:ℝ) / (2^n * (n:ℝ)^((n:ℝ)-4/3)/π^n) := by
    have hh := normalize n 1 hn.np (by norm_num) drift (a n)
    simp only [Nat.cast_one,div_one,Real.one_rpow,mul_one] at hh
    rw [← hh,normalized,amp,T₀,ℓ,mul_pow,← Real.exp_nat_mul,mul_div_cancel₀ _ hn.np.ne']
    ring
  rw [exp_add,← hB] at hA
  exact (eq_div_iff (Real.exp_pos _).ne').mpr
    (mul_left_cancel₀ (Real.exp_pos drift).ne' (by rw [mul_comm _ (exp 10),← mul_assoc,hA]))

theorem first : OMA.R_oeis_a290354_R1.H1 := by
  have hh : Tendsto (fun n => ∫ v, G (K n) v) atTop (𝓝 (∫ v, (result v).re/exp 10)) := by
    obtain ⟨g,b,hb,hm,hw,hl⟩ := second
    exact tendsto_integral_of_dominated_convergence b hm hb hw (ae_of_all _ pointwise_limit)
  have he := ((normalized_lim.div_const (exp 10)).sub (hh.div_const π))
  rw [integral_div,div_right_comm (∫ v, (result v).re) π,sub_self] at he
  change Tendsto (fun n : ℕ => (n:ℝ)*(K n:ℝ)^(1/3:ℝ)*circleF n-(∫ v, G (K n) v)/π) atTop (𝓝 0)
  refine he.congr' ?_
  filter_upwards [radius_eq] with n hn
  rw [hn]
end Diag

theorem OMA.solution : type_of% @OMA.S_oeis_a290354.main := Diag.conditional Diag.first
end
end
