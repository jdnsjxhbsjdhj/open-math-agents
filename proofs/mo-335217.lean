import OMAStatements.S_mo_335217
import Mathlib

/-!
# The Hessian relative to a moving foot on the axis
Source: https://mathoverflow.net/questions/335217
Credit: @Cameron-Lyons

In parallel spectral frames the Fermi coframe is
  cosh(k) (s e) + sn(k,1) b,  b perpendicular to e.
Solve for b first. Its normality then determines s by one scalar
division, even if e has components in many distinct eigenspaces.
Differentiating the resulting Jacobi field gives the rank-one
correction to the fixed-foot Hessian. A second proof minimizes the
index form. Its sum-of-squares expression identifies the kernel.

For context on the fixed-point squared distance in locally symmetric
spaces see Ferreira and Xavier, CONTROLO 2006. Here the first endpoint
ranges over a geodesic, and the normal bundle may be twisted.
-/

noncomputable section

namespace OMA.S_mo_335217

open Real intervalIntegral

/-! ## Zero modes and hyperbolic identities -/

lemma ks (k t : ℝ) : k * sn k t = sinh (t * k) := by
  by_cases h : k = 0
  · simp [h]
  rw [sn, if_neg h]
  field_simp

lemma ks1 (k : ℝ) : k * sn k 1 = sinh k := by simpa using ks k 1

lemma sn_pos {k : ℝ} (hk : 0 ≤ k) : 0 < sn k 1 := by
  rcases hk.eq_or_lt with e | h
  · simp [sn, ← e]
  simp [sn, h.ne', h]

lemma posA {k : ℝ} (hk : 0 ≤ k) : 0 < A k := div_pos (cosh_pos _) (sn_pos hk)

lemma flat {k x : ℝ} (h : k * x = 0) : A k * x = B k * x := by
  rcases mul_eq_zero.1 h with rfl | rfl <;> simp [A, B, sn]

lemma scA {k : ℝ} (hk : 0 ≤ k) : sn k 1 * A k = cosh k :=
  mul_div_cancel₀ _ (sn_pos hk).ne'

lemma relation {k : ℝ} (hk : 0 ≤ k) : A k * cosh k - B k = k * sinh k := by
  rw [A, B, div_mul_eq_mul_div, ← sub_div, div_eq_iff (sn_pos hk).ne']
  linear_combination cosh_sq_sub_sinh_sq k - sinh k * ks1 k

lemma pythag {k : ℝ} (hk : 0 ≤ k) : A k ^ 2 - B k ^ 2 = k ^ 2 := by
  rw [A, B, div_pow, div_pow, ← sub_div, div_eq_iff (pow_ne_zero _ (sn_pos hk).ne')]
  linear_combination cosh_sq_sub_sinh_sq k - (k * sn k 1 + sinh k) * ks1 k

lemma d_sn (k t : ℝ) : HasDerivAt (sn k) (cosh (t * k)) t := by
  unfold sn
  by_cases h : k = 0 <;> simp only [h, ↓reduceIte]
  · simpa using hasDerivAt_id' t
  convert! ((hasDerivAt_id' t).mul_const k).sinh.div_const k using 1
  field_simp

/-! ## Parallel Jacobi fields -/

variable {n : ℕ} {k e l z b : V n} {s : ℝ} {i : Fin n} {T : Fin n → V n}

abbrev transverse (k e z : V n) (s : ℝ) : V n := fun i => B (k i) * z i - A (k i) * e i * s

def integrand (k : ℝ) (U W : ℝ → ℝ) (t : ℝ) := deriv U t * deriv W t + k * U t * (k * W t)

def mixed (k : V n) (J W : Fin n → ℝ → ℝ) := ∑ i, ∫ t in 0..1, integrand (k i) (J i) (W i) t

lemma jac_smooth : ContDiff ℝ 1 (field k e s b i) := by
  unfold field sn
  by_cases h : k i = 0 <;> simp only [h, ↓reduceIte] <;> fun_prop

lemma d_jac (t : ℝ) : deriv (field k e s b i) t =
    k i * sinh (t * k i) * (s * e i) + cosh (t * k i) * b i := by
  convert! (((hasDerivAt_id' t).mul_const (k i)).cosh.mul_const (s * e i) |>.add
    ((d_sn (k i) t).mul_const (b i))).deriv using 1
  ring

lemma hd (t : ℝ) : HasDerivAt (deriv (field k e s b i)) (k i ^ 2 * field k e s b i t) t := by
  have h := (hasDerivAt_id' t).mul_const (k i)
  rw [funext d_jac]
  convert! ((h.sinh.const_mul (k i)).mul_const (s * e i)).add (h.cosh.mul_const (b i)) using 1
  unfold field
  linear_combination b i * k i * ks (k i) t

lemma start_value : field k e s b i 0 = s * e i := by simp [field, sn]

lemma start_deriv : deriv (field k e s b i) 0 = b i := by simp [d_jac]

/-! ## Pairing a Jacobi field with an arbitrary variation -/

lemma regular {k : ℝ} {U W : ℝ → ℝ} (cu : ContDiff ℝ 1 U) (cw : ContDiff ℝ 1 W) :
    IntervalIntegrable (integrand k U W) MeasureTheory.volume 0 1 :=
  (((cu.continuous_deriv le_rfl).mul (cw.continuous_deriv le_rfl)).add
    ((continuous_const.mul cu.continuous).mul (continuous_const.mul cw.continuous))).intervalIntegrable _ _

lemma first_variation {W : ℝ → ℝ} (cw : ContDiff ℝ 1 W) :
    ∫ t in 0..1, integrand (k i) (field k e s b i) W t =
      deriv (field k e s b i) 1 * W 1 - deriv (field k e s b i) 0 * W 0 := by
  apply integral_eq_sub_of_hasDerivAt (f := fun t => deriv (field k e s b i) t * W t) _
    (regular jac_smooth cw)
  intro x _
  convert! (hd x).mul (cw.differentiable one_ne_zero x).hasDerivAt using 1
  rw [integrand]
  ring

lemma mixed_self {J : Fin n → ℝ → ℝ} : mixed k J J = indexForm k J := by
  simp only [mixed, indexForm, integrand, sq]

/-! ## The full minimum principle -/

lemma index_bound {J W : Fin n → ℝ → ℝ} (hj : admitted e z J) (hw : admitted e z W) :
    2 * mixed k J W ≤ indexForm k J + indexForm k W := by
  rw [← mixed_self, ← mixed_self, mixed, mixed, mixed, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have ij := regular (k := k i) (hj.1 i) (hj.1 i)
  have iw := regular (k := k i) (hw.1 i) (hw.1 i)
  rw [← integral_const_mul, ← integral_add ij iw]
  refine integral_mono_on zero_le_one ((regular (hj.1 i) (hw.1 i)).const_mul 2) (ij.add iw)
    fun t _ => ?_
  simp only [integrand]
  nlinarith [sq_nonneg (deriv (J i) t - deriv (W i) t), sq_nonneg (k i * J i t - k i * W i t)]

/-! ## Frame independence, including quotient holonomy -/

lemma rs (h : compatible k l T) (g : ℝ → ℝ) :
    rotate T (fun j => g (k j) * z j) i = g (l i) * rotate T z i := by
  rw [rotate, rotate, Finset.mul_sum]
  congr 1 with j
  by_cases u : T i j = 0
  · simp [u]
  rw [h.2 i j u]
  ring

lemma tsp (h : compatible k l T) : speed l (rotate T e) (rotate T z) = speed k e z := by
  have a := h.1 (fun j => A (k j) * e j) e
  have b := h.1 (fun j => B (k j) * e j) z
  simp only [pair, rs h A, rs h B] at a b
  simp only [speed, den, sq, ← mul_assoc, a, b]

end OMA.S_mo_335217

open OMA.S_mo_335217 in
theorem OMA.solution : type_of% @OMA.S_mo_335217.main := by
  intro n k e hk he
  have dp : 0 < den k e := by
    obtain ⟨i, hi⟩ : ∃ i, e i ≠ 0 := by
      by_contra! h
      simp [pair, h] at he
    exact Finset.sum_pos' (fun j _ => by have := posA (hk j); positivity)
      ⟨i, Finset.mem_univ _, by have := posA (hk i); positivity⟩
  have nf (z : V n) s : pair e (transverse k e z s) = 0 ↔ speed k e z = s := by
    rw [speed, div_eq_iff dp.ne', ← sub_eq_zero (b := s * _), den, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Eq.congr_left (Finset.sum_congr rfl fun i _ => by ring)
  have tc (s : ℝ) b z :
      transverse k e (coframe k e s b) s = b ∧ coframe k e s (transverse k e z s) = z := by
    constructor <;> ext i <;> simp only [transverse, coframe, field, one_mul, A, B] <;>
      field_simp [(sn_pos (hk i)).ne'] <;> ring
  have se (s : ℝ) b (h : pair e b = 0) : speed k e (coframe k e s b) = s :=
    (nf _ s).1 (by rwa [(tc s b b).1])
  have us (z : V n) : ∃! p : ℝ × V n, pair e p.2 = 0 ∧ coframe k e p.1 p.2 = z := by
    refine ⟨(speed k e z, transverse k e z (speed k e z)), ⟨(nf z _).2 rfl, (tc _ 0 z).2⟩, ?_⟩
    rintro ⟨s, b⟩ ⟨hn, rfl⟩
    simp only [se s b hn, (tc s b b).1]
  have ed (s : ℝ) b (hb : pair e b = 0) i :
      deriv (field k e s b i) 1 = H k e (coframe k e s b) i := by
    rw [d_jac, H, se s b hb]
    simp only [coframe, field, one_mul]
    linear_combination -s * e i * relation (hk i) - b i * scA (hk i)
  have sp (z : V n) : pair z (H k e z) =
      ∑ i, ((k i * z i) ^ 2 + transverse k e z (speed k e z) i ^ 2) / A (k i) := by
    rw [← sub_zero (pair z _), ← mul_zero (speed k e z), ← (nf z _).2 rfl, pair, pair,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1 with i
    rw [eq_div_iff (posA (hk i)).ne', H]
    linear_combination z i ^ 2 * pythag (hk i)
  have bil (z w : V n) :
      pair w (H k e z) = ∑ i, A (k i) * w i * z i - den k e * speed k e w * speed k e z := by
    rw [pair, speed, mul_div_cancel₀ _ dp.ne', Finset.sum_mul, ← Finset.sum_sub_distrib]
    congr 1 with i
    rw [H]
    ring
  refine ⟨dp, fun s b i => ⟨start_value, start_deriv, fun t => (hd t).deriv⟩, us,
    fun s b h => ⟨se s b h, ed s b h⟩, fun z => ⟨?_, ?_, ?_⟩,
    fun z w => by simp only [bil, mul_right_comm], fun l T h => ⟨fun s b => ?_, fun z => ?_⟩⟩
  · obtain ⟨⟨s, b⟩, ⟨hb, hz⟩, -⟩ := us z
    have me W (hw : admitted e z W) : mixed k (field k e s b) W = pair z (H k e z) := by
      obtain ⟨hw, ⟨a, ha⟩, h1⟩ := hw
      rw [← sub_zero (pair z _), ← mul_zero a, ← hb, mixed, pair, pair, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      congr 1 with i
      rw [first_variation (hw i), ed s b hb, hz, start_deriv, ha, h1]
      ring
    have j : admitted e z (field k e s b) :=
      ⟨fun i => jac_smooth, ⟨s, fun i => start_value⟩, fun i => congrFun hz i⟩
    have := me _ j
    rw [mixed_self] at this
    refine ⟨⟨_, j, this⟩, ?_⟩
    rintro _ ⟨W, hW, rfl⟩
    linarith [index_bound (k := k) j hW, me _ hW]
  · rw [sp]
    exact Finset.sum_nonneg fun i _ => div_nonneg (by positivity) (posA (hk i)).le
  · rw [sp, Finset.sum_eq_zero_iff_of_nonneg fun i _ => div_nonneg (by positivity) (posA (hk i)).le]
    constructor
    · intro h
      have a i : k i * z i = 0 ∧ transverse k e z (speed k e z) i = 0 := by
        have := h i (Finset.mem_univ i)
        rwa [div_eq_zero_iff, or_iff_left (posA (hk i)).ne', sq, sq,
          mul_self_add_mul_self_eq_zero] at this
      exact ⟨⟨speed k e z, fun i => mul_left_cancel₀ (posA (hk i)).ne'
        (by linear_combination flat (a i).1 + (a i).2)⟩, fun i => (a i).1⟩
    · rintro ⟨⟨s, hs⟩, hz⟩
      have t i : transverse k e z s i = 0 := by linear_combination A (k i) * hs i - flat (hz i)
      have := (nf z s).1 (by simp [pair, t])
      exact fun i _ => by simp [this, t, hz]
  all_goals
    ext i
    simp only [coframe, field, one_mul, H, tsp h, rotate, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    congr 1 with j
    by_cases u : T i j = 0
    simp [u]
    rw [h.2 i j u]
    ring

end
