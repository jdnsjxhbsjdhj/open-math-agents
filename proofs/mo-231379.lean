import OMAStatements.S_mo_231379
import Mathlib

-- Problem: A dimension condition on the cohomology of a homogeneous space
-- Source: https://mathoverflow.net/questions/231379

/-!
# Disproof of MO 231379

We construct the 15-dimensional compact connected homogeneous space
`G / K = SU(2)^6 / T^3` (of deficiency `df(G/K) = 3`), realized inside `U(12)` with:
* `G = SU(2)^6` (6 diagonal `2 × 2` special unitary blocks), maximal torus
  `T_G ≅ (S¹)^6` of rank `6`, Weyl group `(ℤ/2ℤ)^6`, and
  `H^*(BG; ℚ) ≅ ℚ[u_0², …, u_5²]` (six degree-4 polynomial generators `x_i = u_i²`);
* `K = T_K ≅ (S¹)^3` of rank `3`, embedded into `T_G` by
  `(z_0, z_1, z_2) ↦ (z_0, z_1, z_2, z_0 z_1, z_0 z_2, z_1 z_2)`, with
  `H^*(BK; ℚ) ≅ ℚ[y_0, y_1, y_2]` and restricted classes
  `f = (y_0², y_1², y_2², (y_0 + y_1)², (y_0 + y_2)², (y_1 + y_2)²)`,
  which span all homogeneous quadrics in `ℚ[y_0, y_1, y_2]`.

The image `A = im(H^*(BK; ℚ) → H^*(G/K; ℚ)) ≅ ℚ[y_0, y_1, y_2] / (y_0, y_1, y_2)²` has
dimension `dim_ℚ A = 4`, so `(dim_ℚ A) · 2^(rk G - rk K) = 4 · 2^(6 - 3) = 32`.
On the other hand, `H^*(G/K; ℚ)` is finite-dimensional over `ℚ` (by Koszul homotopy
annihilation and Noetherianity) and the Euler characteristics of the weight-`W` subcomplexes
(`W = d + 2k`) for `W ∈ {0, 1, 3, 4, 5, 6, 8, 9}` equal `1, 3, -8, -6, 6, 8, -3, -1`,
forcing `dim_ℚ H^*(G/K; ℚ) ≥ 1 + 3 + 8 + 6 + 6 + 8 + 3 + 1 = 36 > 32`
(in fact the Poincaré polynomial is `1 + 3t² + 8t⁵ + 6t⁷ + 6t⁸ + 8t¹⁰ + 3t¹³ + t¹⁵` of
total dimension `36`).
-/

namespace OMA.Mo231379Proof

open OMA.S_mo_231379
open scoped BigOperators TensorProduct

noncomputable section

/-! ## Section 1: Continuous characters of `Circle` and finite tori -/

/-- Power character `z ↦ z ^ k` on `Circle` as a continuous group homomorphism. -/
private def circleZpowHom (k : ℤ) : Circle →ₜ* Circle where
  toMonoidHom := zpowGroupHom k
  continuous_toFun := continuous_zpow k

/-- If `Circle.exp θ = 1`, then `θ` is an integer multiple of `2 * Real.pi`. -/
private lemma circle_exp_eq_one_iff (θ : ℝ) :
    Circle.exp θ = 1 ↔ ∃ k : ℤ, θ = (k : ℝ) * (2 * Real.pi) := by
  constructor
  · intro h
    have hc : Complex.exp ((θ : ℂ) * Complex.I) = 1 := by
      simpa [Circle.coe_exp] using congrArg (Subtype.val : Circle → ℂ) h
    rw [Complex.exp_eq_one_iff] at hc
    rcases hc with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hmul : ((θ : ℂ) * Complex.I) = (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      simpa [mul_assoc] using hk
    have hEqC : (θ : ℂ) = (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) :=
      mul_right_cancel₀ Complex.I_ne_zero hmul
    exact_mod_cast hEqC
  · rintro ⟨k, rfl⟩
    apply Subtype.ext
    rw [Circle.coe_exp, Circle.coe_one, Complex.exp_eq_one_iff]
    refine ⟨k, ?_⟩
    push_cast
    ring

private lemma circle_exp_nat_mul (n : ℕ) (r : ℝ) :
    Circle.exp ((n : ℝ) * r) = Circle.exp r ^ n := by
  induction n with
  | zero => simp
  | succ m ih => rw [Nat.cast_succ, add_mul, one_mul, Circle.exp_add, ih, pow_succ]

private lemma circle_exp_int_mul (q : ℤ) (r : ℝ) :
    Circle.exp ((q : ℝ) * r) = Circle.exp r ^ q := by
  cases q with
  | ofNat n => simp
  | negSucc n =>
    rw [Int.cast_negSucc, neg_mul, Circle.exp_neg, zpow_negSucc, circle_exp_nat_mul]

private lemma circle_exp_arg (z : Circle) : Circle.exp (Complex.arg (z : ℂ)) = z := by
  apply Subtype.ext
  rw [Circle.coe_exp]
  have hz : ‖(z : ℂ)‖ = 1 := Circle.norm_coe z
  simpa [hz] using Complex.norm_mul_exp_arg_mul_I (z : ℂ)

/-- Every continuous character `Circle →ₜ* Circle` is `z ↦ z ^ k` for some `k : ℤ`. -/
private lemma exists_zpow_of_circle_hom (χ : Circle →ₜ* Circle) :
    ∃ k : ℤ, χ = circleZpowHom k := by
  let ψ : ℝ → Circle := fun t => χ (Circle.exp t)
  have hψ_cont : Continuous ψ := χ.continuous.comp Circle.exp.continuous
  have hψ_zero : ψ 0 = 1 := by simp [ψ]
  have hψ_add : ∀ s t : ℝ, ψ (s + t) = ψ s * ψ t := fun s t => by
    simp [ψ, Circle.exp_add]
  have hψ_nat : ∀ (n : ℕ) (t : ℝ), ψ ((n : ℝ) * t) = ψ t ^ n := by
    intro n t
    simp only [ψ, circle_exp_nat_mul, map_pow]
  have hψ_int : ∀ (j : ℤ) (t : ℝ), ψ ((j : ℝ) * t) = ψ t ^ j := by
    intro j t
    simp only [ψ, circle_exp_int_mul, map_zpow]
  have hre_cont : Continuous (fun t : ℝ => ((ψ t : Circle) : ℂ).re) :=
    Complex.continuous_re.comp (continuous_subtype_val.comp hψ_cont)
  rcases Metric.continuousAt_iff.mp (hre_cont.continuousAt (x := 0)) (1 / 2) (by norm_num) with
    ⟨δ, hδ_pos, hδ⟩
  have hre_pos : ∀ t : ℝ, |t| < δ → 0 < ((ψ t : Circle) : ℂ).re := by
    intro t ht
    have ht0 : dist t 0 < δ := by simpa [Real.dist_eq] using ht
    have hd : |((ψ t : Circle) : ℂ).re - 1| < 1 / 2 := by
      simpa [Real.dist_eq, hψ_zero] using hδ ht0
    linarith [abs_lt.mp hd]
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (2 * Real.pi / δ)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hN_pos_real : (0 : ℝ) < (N : ℝ) := lt_trans (div_pos (by linarith) hδ_pos) hN_gt
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos_real
  let s₀ : ℝ := 2 * Real.pi / (N : ℝ)
  have hs₀_pos : 0 < s₀ := div_pos (by linarith) hN_pos_real
  have hs₀_lt : s₀ < δ := by
    rw [div_lt_iff₀ hN_pos_real]
    have := (div_lt_iff₀ hδ_pos).mp hN_gt
    linarith
  let a : ℝ := Complex.arg ((ψ s₀ : Circle) : ℂ)
  have harg_dyadic : ∀ m : ℕ,
      Complex.arg ((ψ (s₀ / (2 : ℝ) ^ m) : Circle) : ℂ) = a / (2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp [a]
    | succ m ih =>
      let u : ℝ := s₀ / (2 : ℝ) ^ (m + 1)
      have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
      have hu_pos : 0 < u := div_pos hs₀_pos (by positivity)
      have hu_lt : u < δ := lt_of_le_of_lt (div_le_self (le_of_lt hs₀_pos) hpow_ge) hs₀_lt
      have hre_u : 0 < ((ψ u : Circle) : ℂ).re := hre_pos u (by rwa [abs_of_pos hu_pos])
      have hlt_top : Complex.arg ((ψ u : Circle) : ℂ) < Real.pi / 2 :=
        Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hre_u)
      have hgt_bot : -(Real.pi / 2) < Complex.arg ((ψ u : Circle) : ℂ) :=
        Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hre_u)
      let θ : ℝ := 2 * Complex.arg ((ψ u : Circle) : ℂ)
      have htwo_u : u + u = s₀ / (2 : ℝ) ^ m := by
        simp only [u, pow_succ]; field_simp; ring
      have hexp : Circle.exp θ = ψ (s₀ / (2 : ℝ) ^ m) := by
        have h1 : Circle.exp θ =
            Circle.exp (Complex.arg ((ψ u : Circle) : ℂ)) *
              Circle.exp (Complex.arg ((ψ u : Circle) : ℂ)) := by
          rw [← Circle.exp_add]; congr 1; simp only [θ]; ring
        rw [h1, circle_exp_arg, ← hψ_add, htwo_u]
      let α : ℝ := Complex.arg ((ψ (s₀ / (2 : ℝ) ^ m) : Circle) : ℂ)
      have hdiff_exp : Circle.exp (α - θ) = 1 := by
        rw [sub_eq_add_neg, Circle.exp_add, Circle.exp_neg, circle_exp_arg, hexp, mul_inv_cancel]
      rcases (circle_exp_eq_one_iff (α - θ)).mp hdiff_exp with ⟨q, hq⟩
      have hα_le : α ≤ Real.pi := Complex.arg_le_pi _
      have hα_gt : -Real.pi < α := Complex.neg_pi_lt_arg _
      have hq_lt : (q : ℝ) < 1 := by nlinarith
      have hq_gt : (-1 : ℝ) < (q : ℝ) := by nlinarith
      have hq0 : q = 0 := by
        have h1 : q < 1 := by exact_mod_cast hq_lt
        have h2 : -1 < q := by exact_mod_cast hq_gt
        omega
      have hθeq : θ = a / (2 : ℝ) ^ m := by
        have hαθ : α = θ := by rw [hq0, Int.cast_zero, zero_mul] at hq; linarith
        exact hαθ.symm.trans ih
      have harg_u : Complex.arg ((ψ u : Circle) : ℂ) = (a / (2 : ℝ) ^ m) / 2 := by
        change 2 * Complex.arg ((ψ u : Circle) : ℂ) = a / (2 : ℝ) ^ m at hθeq
        linarith
      change Complex.arg ((ψ u : Circle) : ℂ) = a / (2 : ℝ) ^ (m + 1)
      rw [harg_u, pow_succ, div_div]
  have hNa_exp : Circle.exp ((N : ℝ) * a) = 1 := by
    rw [circle_exp_nat_mul, circle_exp_arg, ← hψ_nat]
    have hNs : (N : ℝ) * s₀ = 2 * Real.pi := mul_div_cancel₀ _ hN_ne
    rw [hNs]
    have h2pi : Circle.exp (2 * Real.pi) = 1 :=
      (circle_exp_eq_one_iff (2 * Real.pi)).mpr ⟨1, by ring⟩
    simp [ψ, h2pi]
  rcases (circle_exp_eq_one_iff ((N : ℝ) * a)).mp hNa_exp with ⟨k, hk⟩
  have ha_eq : a = (k : ℝ) * s₀ := by
    have : a * (N : ℝ) = (k : ℝ) * s₀ * (N : ℝ) := by
      calc
        a * (N : ℝ) = (N : ℝ) * a := mul_comm _ _
        _ = (k : ℝ) * (2 * Real.pi) := hk
        _ = (k : ℝ) * ((N : ℝ) * s₀) := by rw [mul_div_cancel₀ _ hN_ne]
        _ = (k : ℝ) * s₀ * (N : ℝ) := by ring
    exact mul_right_cancel₀ hN_ne this
  have hψ_dyadic : ∀ (m : ℕ) (j : ℤ),
      ψ ((j : ℝ) * (s₀ / (2 : ℝ) ^ m)) =
        Circle.exp ((k : ℝ) * ((j : ℝ) * (s₀ / (2 : ℝ) ^ m))) := by
    intro m j
    rw [hψ_int]
    have hstep : ψ (s₀ / (2 : ℝ) ^ m) = Circle.exp ((k : ℝ) * (s₀ / (2 : ℝ) ^ m)) := by
      rw [← circle_exp_arg (ψ (s₀ / (2 : ℝ) ^ m)), harg_dyadic, ha_eq, mul_div_assoc]
    rw [hstep, ← circle_exp_int_mul]
    congr 1; ring
  have hψ_all : ∀ t : ℝ, ψ t = Circle.exp ((k : ℝ) * t) := by
    intro t
    let φ : ℝ → Circle := fun r => Circle.exp ((k : ℝ) * r)
    have hφ_cont : Continuous φ :=
      Circle.exp.continuous.comp (continuous_const.mul continuous_id)
    apply eq_of_forall_dist_le
    intro ε hε
    rcases Metric.continuousAt_iff.mp (hψ_cont.continuousAt (x := t)) (ε / 2) (half_pos hε) with
      ⟨η₁, hη₁, h₁⟩
    rcases Metric.continuousAt_iff.mp (hφ_cont.continuousAt (x := t)) (ε / 2) (half_pos hε) with
      ⟨η₂, hη₂, h₂⟩
    let η : ℝ := min η₁ η₂
    have hη : 0 < η := lt_min hη₁ hη₂
    obtain ⟨m, hm⟩ := exists_nat_gt (s₀ / η)
    have hpow_gt : (m : ℝ) < (2 : ℝ) ^ m := by
      exact_mod_cast Nat.lt_two_pow_self (n := m)
    let step : ℝ := s₀ / (2 : ℝ) ^ m
    have hstep_pos : 0 < step := div_pos hs₀_pos (by positivity)
    have hstep_lt : step < η := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
      have h0 : s₀ < (m : ℝ) * η := (div_lt_iff₀ hη).mp hm
      nlinarith
    let j : ℤ := Int.floor (t / step)
    let r : ℝ := (j : ℝ) * step
    have hr_le : r ≤ t := by
      have := mul_le_mul_of_nonneg_right (Int.floor_le (t / step)) (le_of_lt hstep_pos)
      rwa [div_mul_cancel₀ t (ne_of_gt hstep_pos)] at this
    have ht_lt : t < r + step := by
      have := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (t / step)) hstep_pos
      rw [div_mul_cancel₀ t (ne_of_gt hstep_pos), add_mul, one_mul] at this
      exact this
    have hdr : dist r t < η := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    have hd1 : dist (ψ r) (ψ t) < ε / 2 := h₁ (lt_of_lt_of_le hdr (min_le_left _ _))
    have hd2 : dist (φ r) (φ t) < ε / 2 := h₂ (lt_of_lt_of_le hdr (min_le_right _ _))
    have heq : ψ r = φ r := hψ_dyadic m j
    calc
      dist (ψ t) (φ t) ≤ dist (ψ r) (ψ t) + dist (ψ r) (φ t) :=
        dist_triangle_left (ψ t) (φ t) (ψ r)
      _ = dist (ψ r) (ψ t) + dist (φ r) (φ t) := by rw [heq]
      _ ≤ ε / 2 + ε / 2 := add_le_add (le_of_lt hd1) (le_of_lt hd2)
      _ = ε := add_halves ε
  refine ⟨k, ContinuousMonoidHom.ext fun z => ?_⟩
  rw [← circle_exp_arg z]
  change ψ (Complex.arg (z : ℂ)) = Circle.exp (Complex.arg (z : ℂ)) ^ k
  rw [hψ_all, circle_exp_int_mul]

/-- Injective and surjective classification `ℤ ≃+ Additive (Circle →ₜ* Circle)`. -/
private def circleCharEquiv : ℤ ≃+ Additive (Circle →ₜ* Circle) where
  toFun k := Additive.ofMul (circleZpowHom k)
  invFun χ := Classical.choose (exists_zpow_of_circle_hom (Additive.toMul χ))
  map_add' k₁ k₂ := ContinuousMonoidHom.ext fun z => zpow_add z k₁ k₂
  left_inv k := by
    have hk := Classical.choose_spec (exists_zpow_of_circle_hom (circleZpowHom k))
    set l := Classical.choose (exists_zpow_of_circle_hom (circleZpowHom k))
    by_contra hne
    have hdiff_ne : l - k ≠ 0 := sub_ne_zero.mpr hne
    let d : ℝ := |((l - k : ℤ) : ℝ)| + 2
    have hd_pos : 0 < d := by positivity
    let θ : ℝ := 2 * Real.pi / d
    have hz : Circle.exp θ ^ l = Circle.exp θ ^ k :=
      (congrArg (fun f : Circle →ₜ* Circle => f (Circle.exp θ)) hk).symm
    have hmul : Circle.exp θ ^ (l - k) = 1 := by
      rw [zpow_sub, hz, mul_inv_cancel]
    rw [← circle_exp_int_mul, circle_exp_eq_one_iff] at hmul
    rcases hmul with ⟨m, hm⟩
    have hpi_ne : 2 * Real.pi ≠ 0 := ne_of_gt (by linarith [Real.pi_pos])
    have hratio : ((l - k : ℤ) : ℝ) / d = (m : ℝ) := by
      have h1 : (((l - k : ℤ) : ℝ) / d) * (2 * Real.pi) = (m : ℝ) * (2 * Real.pi) := by
        calc
          (((l - k : ℤ) : ℝ) / d) * (2 * Real.pi) = ((l - k : ℤ) : ℝ) * θ := by
            simp only [θ]; ring
          _ = (m : ℝ) * (2 * Real.pi) := hm
      exact mul_right_cancel₀ hpi_ne h1
    have habs_lt : |(m : ℝ)| < 1 := by
      rw [← hratio, abs_div, abs_of_pos hd_pos, div_lt_one hd_pos]
      simp only [d]; linarith
    have hm0 : m = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast habs_lt)
    rw [hm0, Int.cast_zero, div_eq_zero_iff] at hratio
    rcases hratio with h0 | h0
    · exact hdiff_ne (by exact_mod_cast h0)
    · exact ne_of_gt hd_pos h0
  right_inv χ :=
    (Classical.choose_spec (exists_zpow_of_circle_hom (Additive.toMul χ))).symm

/-- Continuous characters of `(Fin r → Circle)` are canonically `(Fin r → ℤ)` via
`w ↦ (z ↦ ∏ i, z i ^ w i)`. -/
private def piCircleCharHom (r : ℕ) (w : Fin r → ℤ) : (Fin r → Circle) →ₜ* Circle where
  toFun z := ∏ i : Fin r, z i ^ w i
  map_one' := by simp
  map_mul' x y := by
    simp only [Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib]
  continuous_toFun :=
    continuous_finsetProd Finset.univ fun i _ =>
      (continuous_zpow (w i)).comp (continuous_apply i)

private def piCircleInl (r : ℕ) (i : Fin r) : Circle →ₜ* (Fin r → Circle) where
  toFun z := Function.update (1 : Fin r → Circle) i z
  map_one' := funext fun j => by by_cases h : j = i <;> simp [h]
  map_mul' a b := funext fun j => by by_cases h : j = i <;> simp [h]
  continuous_toFun := continuous_pi fun j => by
    by_cases h : j = i
    · subst h
      refine continuous_id.congr fun z => ?_
      simp
    · refine (continuous_const (y := (1 : Circle))).congr fun z => ?_
      simp [Function.update_of_ne h]

private def piCircleCharEquiv (r : ℕ) :
    (Fin r → ℤ) ≃+ Additive ((Fin r → Circle) →ₜ* Circle) where
  toFun w := Additive.ofMul (piCircleCharHom r w)
  invFun χ i := circleCharEquiv.symm
    (Additive.ofMul ((Additive.toMul χ).comp (piCircleInl r i)))
  map_add' u v := ContinuousMonoidHom.ext fun z => by
    change (∏ i : Fin r, z i ^ (u i + v i)) =
      (∏ i : Fin r, z i ^ u i) * (∏ i : Fin r, z i ^ v i)
    simp [zpow_add, Finset.prod_mul_distrib]
  left_inv w := by
    ext i
    apply circleCharEquiv.injective
    rw [AddEquiv.apply_symm_apply]
    apply ContinuousMonoidHom.ext
    intro z
    change (∏ j : Fin r, (Function.update (1 : Fin r → Circle) i z) j ^ w j) = z ^ w i
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  right_inv χ := by
    apply ContinuousMonoidHom.ext
    intro z
    have hdecomp : z = ∏ i : Fin r, piCircleInl r i (z i) := funext fun j => by
      rw [Finset.prod_apply, Finset.prod_eq_single j]
      · change z j = Function.update (1 : Fin r → Circle) j (z j) j; simp
      · intro i _ hij
        change Function.update (1 : Fin r → Circle) i (z i) j = 1
        simp [Ne.symm hij]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hcoord : ∀ i : Fin r,
        (Additive.toMul χ) (piCircleInl r i (z i)) =
          z i ^ (circleCharEquiv.symm
            (Additive.ofMul ((Additive.toMul χ).comp (piCircleInl r i)))) := by
      intro i
      set k := circleCharEquiv.symm
        (Additive.ofMul ((Additive.toMul χ).comp (piCircleInl r i)))
      have hk : circleCharEquiv k =
          Additive.ofMul ((Additive.toMul χ).comp (piCircleInl r i)) :=
        circleCharEquiv.apply_symm_apply _
      exact (congrArg (fun f : Circle →ₜ* Circle => f (z i)) hk).symm
    change (∏ i : Fin r, z i ^ _) = (Additive.toMul χ) z
    conv_rhs => rw [hdecomp, map_prod]
    exact Finset.prod_congr rfl fun i _ => (hcoord i).symm

/-- Linear equivalence `ℚ ⊗_ℤ M ≃ₗ[ℚ] (Fin r → ℚ)` attached to `e : (Fin r → ℤ) ≃+ M`. -/
private def tensorCharEquiv {M : Type*} [AddCommGroup M]
    (r : ℕ) (e : (Fin r → ℤ) ≃+ M) :
    TensorProduct ℤ ℚ M ≃ₗ[ℚ] (Fin r → ℚ) :=
  let eL : M ≃ₗ[ℤ] (Fin r → ℤ) := e.symm.toIntLinearEquiv
  let e1 : TensorProduct ℤ ℚ M ≃ₗ[ℚ] TensorProduct ℤ ℚ (Fin r → ℤ) :=
    LinearEquiv.baseChange ℤ ℚ M (Fin r → ℤ) eL
  let bil : ℚ →ₗ[ℤ] (Fin r → ℤ) →ₗ[ℤ] (Fin r → ℚ) :=
    LinearMap.mk₂ ℤ (fun q w i => q * (w i : ℚ))
      (fun q₁ q₂ w => funext fun i => by simp [add_mul])
      (fun n q w => funext fun i => by simp [zsmul_eq_mul, mul_assoc])
      (fun q u v => funext fun i => by simp [mul_add])
      (fun q n u => funext fun i => by simp [zsmul_eq_mul]; ring)
  let toPi : TensorProduct ℤ ℚ (Fin r → ℤ) →ₗ[ℚ] (Fin r → ℚ) :=
    { toFun := TensorProduct.lift bil
      map_add' := map_add _
      map_smul' := fun q x => by
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul q' w =>
          funext i
          change q * q' * (w i : ℚ) = q * (q' * (w i : ℚ))
          ring
        | add x y ihx ihy => simp [map_add, ihx, ihy] }
  let fromPi : (Fin r → ℚ) →ₗ[ℚ] TensorProduct ℤ ℚ (Fin r → ℤ) :=
    { toFun := fun v => ∑ i : Fin r, (v i) ⊗ₜ[ℤ] Pi.single i (1 : ℤ)
      map_add' := fun u v => by simp [TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := fun q v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun _ _ => rfl }
  let e2 : TensorProduct ℤ ℚ (Fin r → ℤ) ≃ₗ[ℚ] (Fin r → ℚ) :=
    { toLinearMap := toPi
      invFun := fromPi
      left_inv := fun x => by
        induction x using TensorProduct.induction_on with
        | zero => simp [toPi, fromPi]
        | tmul q w =>
          change ∑ i : Fin r, (q * (w i : ℚ)) ⊗ₜ[ℤ] (Pi.single i (1 : ℤ) : Fin r → ℤ) =
            q ⊗ₜ[ℤ] w
          have hw : w = ∑ i : Fin r, w i • (Pi.single i (1 : ℤ) : Fin r → ℤ) :=
            funext fun j => by
              rw [Finset.sum_apply, Finset.sum_eq_single j]
              · simp
              · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
              · intro hj; exact absurd (Finset.mem_univ j) hj
          have hstep : ∀ i : Fin r,
              (q * (w i : ℚ)) ⊗ₜ[ℤ] (Pi.single i (1 : ℤ) : Fin r → ℤ) =
                q ⊗ₜ[ℤ] (w i • (Pi.single i (1 : ℤ) : Fin r → ℤ)) := by
            intro i
            rw [TensorProduct.tmul_smul]
            change (q * (w i : ℚ)) ⊗ₜ[ℤ] _ = (w i • q) ⊗ₜ[ℤ] _
            rw [zsmul_eq_mul, mul_comm]
          simp_rw [hstep, ← TensorProduct.tmul_sum, ← hw]
        | add x y ihx ihy =>
          have hx : fromPi (toPi x) = x := ihx
          have hy : fromPi (toPi y) = y := ihy
          change fromPi (toPi (x + y)) = x + y
          rw [map_add, map_add, hx, hy]
      right_inv := fun v => funext fun j => by
        change (toPi (∑ i : Fin r, v i ⊗ₜ[ℤ] (Pi.single i (1 : ℤ) : Fin r → ℤ))) j = v j
        rw [map_sum, Finset.sum_apply, Finset.sum_eq_single j]
        · change v j * (((Pi.single j (1 : ℤ) : Fin r → ℤ) j : ℤ) : ℚ) = v j; simp
        · intro i _ hij
          change v i * (((Pi.single i (1 : ℤ) : Fin r → ℤ) j : ℤ) : ℚ) = 0
          simp [Pi.single_eq_of_ne (Ne.symm hij)]
        · intro hj; exact absurd (Finset.mem_univ j) hj }
  e1.trans e2

private lemma tensorCharEquiv_tmul {M : Type*} [AddCommGroup M]
    (r : ℕ) (e : (Fin r → ℤ) ≃+ M) (q : ℚ) (w : Fin r → ℤ) :
    tensorCharEquiv r e (q ⊗ₜ[ℤ] e w) = fun i => q * (w i : ℚ) := by
  funext i
  change q * ((e.symm (e w) i : ℤ) : ℚ) = q * (w i : ℚ)
  rw [e.symm_apply_apply]

private lemma tensorCharEquiv_symm_single {M : Type*} [AddCommGroup M]
    (r : ℕ) (e : (Fin r → ℤ) ≃+ M) (i : Fin r) :
    (tensorCharEquiv r e).symm (Pi.single i (1 : ℚ)) =
      (1 : ℚ) ⊗ₜ[ℤ] e (Pi.single i (1 : ℤ)) := by
  apply (tensorCharEquiv r e).injective
  rw [LinearEquiv.apply_symm_apply, tensorCharEquiv_tmul]
  ext j; by_cases h : j = i <;> simp [h]

/-- Standard `ℚ`-algebra isomorphism `Sym_ℚ(ℚ ⊗_ℤ M) ≃ₐ[ℚ] MvPolynomial (Fin r) ℚ`. -/
private def symCharEquiv {M : Type*} [AddCommGroup M]
    (r : ℕ) (e : (Fin r → ℤ) ≃+ M) :
    SymmetricAlgebra ℚ (TensorProduct ℤ ℚ M) ≃ₐ[ℚ] MvPolynomial (Fin r) ℚ :=
  SymmetricAlgebra.equivMvPolynomial
    ((Pi.basisFun ℚ (Fin r)).map (tensorCharEquiv r e).symm)

private lemma symCharEquiv_ι_single {M : Type*} [AddCommGroup M]
    (r : ℕ) (e : (Fin r → ℤ) ≃+ M) (i : Fin r) :
    symCharEquiv r e (SymmetricAlgebra.ι ℚ _ ((1 : ℚ) ⊗ₜ[ℤ] e (Pi.single i (1 : ℤ)))) =
      MvPolynomial.X i := by
  rw [← tensorCharEquiv_symm_single r e i]
  simpa [symCharEquiv, Pi.basisFun_apply] using
    SymmetricAlgebra.equivMvPolynomial_ι_apply
      ((Pi.basisFun ℚ (Fin r)).map (tensorCharEquiv r e).symm) i

private lemma symCharEquiv_ι_linear {M : Type*} [AddCommGroup M]
    (r : ℕ) (e : (Fin r → ℤ) ≃+ M) (w : Fin r → ℤ) :
    symCharEquiv r e (SymmetricAlgebra.ι ℚ _ ((1 : ℚ) ⊗ₜ[ℤ] e w)) =
      ∑ i : Fin r, (w i : ℚ) • MvPolynomial.X i := by
  have hw : e w = ∑ i : Fin r, w i • e (Pi.single i (1 : ℤ)) := by
    have hw0 : w = ∑ i : Fin r, w i • (Pi.single i (1 : ℤ) : Fin r → ℤ) := funext fun j => by
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    conv_lhs => rw [hw0]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_zsmul e (w i) _
  rw [hw, TensorProduct.tmul_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsmul : (1 : ℚ) ⊗ₜ[ℤ] (w i • e (Pi.single i (1 : ℤ))) =
      (w i : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] e (Pi.single i (1 : ℤ))) := by
    rw [TensorProduct.tmul_smul]
    change (w i • (1 : ℚ)) ⊗ₜ[ℤ] _ = ((w i : ℚ) * 1) ⊗ₜ[ℤ] _
    rw [zsmul_eq_mul]
  rw [hsmul, map_smul, map_smul, symCharEquiv_ι_single]

/-! ## Section 2: Realization of `G = SU(2)^6`, `T_G = (S¹)^6`, and `K = T_K = (S¹)^3` in `U(12)` -/

/-- Parameter space `S³ ⊆ ℂ²` for a single `SU(2)` factor. -/
private def su2Sphere : Set (EuclideanSpace ℂ (Fin 2)) :=
  Metric.sphere 0 1

private lemma su2_norm_sq {v : EuclideanSpace ℂ (Fin 2)} (hv : v ∈ su2Sphere) :
    ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 = 1 := by
  have h1 : ‖v‖ = 1 := by simpa [su2Sphere] using hv
  have h2 : ‖v‖ ^ 2 = ∑ i : Fin 2, ‖v i‖ ^ 2 := EuclideanSpace.norm_sq_eq v
  rw [h1, one_pow, Fin.sum_univ_two] at h2
  exact h2.symm

private lemma complex_mul_star (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  simpa [Complex.ofReal_pow] using Complex.mul_conj' z

private lemma mul_conj_add_of_sphere {v : EuclideanSpace ℂ (Fin 2)} (hv : v ∈ su2Sphere) :
    v 0 * star (v 0) + v 1 * star (v 1) = 1 := by
  rw [complex_mul_star, complex_mul_star, ← Complex.ofReal_add, su2_norm_sq hv,
    Complex.ofReal_one]

/-- Block-diagonal `12 × 12` matrix with six `2 × 2` blocks of the form
`[[a_r, b_r], [-conj(b_r), conj(a_r)]]`. -/
private def su2SixMatrix (a b : Fin 6 → ℂ) : Matrix (Fin 12) (Fin 12) ℂ :=
  fun i j =>
    if i.1 / 2 = j.1 / 2 then
      let r : Fin 6 := ⟨i.1 / 2, by omega⟩
      match i.1 % 2, j.1 % 2 with
      | 0, 0 => a r
      | 0, _ => b r
      | _, 0 => -star (b r)
      | _, _ => star (a r)
    else 0

private lemma su2SixMatrix_one : su2SixMatrix (fun _ => 1) (fun _ => 0) = 1 := by
  ext i j
  simp only [su2SixMatrix, Matrix.one_apply]
  by_cases hdiv : i.1 / 2 = j.1 / 2
  · rw [if_pos hdiv]
    have hi : i.1 % 2 = 0 ∨ i.1 % 2 = 1 := by omega
    have hj : j.1 % 2 = 0 ∨ j.1 % 2 = 1 := by omega
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · have hij : i = j := Fin.ext (by omega)
      subst hij; simp [hi]
    · have hij : i ≠ j := fun h => by have := congrArg Fin.val h; omega
      simp [hi, hj, hij]
    · have hij : i ≠ j := fun h => by have := congrArg Fin.val h; omega
      simp [hi, hj, hij]
    · have hij : i = j := Fin.ext (by omega)
      subst hij; simp [hi]
  · rw [if_neg hdiv]
    have hij : i ≠ j := fun h => hdiv (by rw [h])
    simp [hij]

private lemma su2SixMatrix_star (a b : Fin 6 → ℂ) :
    star (su2SixMatrix a b) = su2SixMatrix (fun r => star (a r)) (fun r => -b r) := by
  ext i j
  change star (su2SixMatrix a b j i) = su2SixMatrix (fun r => star (a r)) (fun r => -b r) i j
  simp only [su2SixMatrix]
  by_cases hdiv : i.1 / 2 = j.1 / 2
  · rw [if_pos hdiv.symm, if_pos hdiv]
    have hr : (⟨j.1 / 2, by omega⟩ : Fin 6) = ⟨i.1 / 2, by omega⟩ := Fin.ext hdiv.symm
    rw [hr]
    have hi : i.1 % 2 = 0 ∨ i.1 % 2 = 1 := by omega
    have hj : j.1 % 2 = 0 ∨ j.1 % 2 = 1 := by omega
    rcases hi with hi | hi <;> rcases hj with hj | hj <;> simp [hi, hj]
  · have hdiv' : j.1 / 2 ≠ i.1 / 2 := fun h => hdiv h.symm
    simp [hdiv, hdiv']

private lemma su2SixMatrix_mul (a₁ b₁ a₂ b₂ : Fin 6 → ℂ) :
    su2SixMatrix a₁ b₁ * su2SixMatrix a₂ b₂ =
      su2SixMatrix
        (fun r => a₁ r * a₂ r - b₁ r * star (b₂ r))
        (fun r => a₁ r * b₂ r + b₁ r * star (a₂ r)) := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hdiv : i.1 / 2 = j.1 / 2
  · let k₀ : Fin 12 := ⟨2 * (i.1 / 2), by omega⟩
    let k₁ : Fin 12 := ⟨2 * (i.1 / 2) + 1, by omega⟩
    have hk_ne : k₀ ≠ k₁ := fun h => by
      have h01 : 2 * (i.1 / 2) = 2 * (i.1 / 2) + 1 := congrArg Fin.val h
      omega
    have hsum : (∑ k : Fin 12, su2SixMatrix a₁ b₁ i k * su2SixMatrix a₂ b₂ k j) =
        su2SixMatrix a₁ b₁ i k₀ * su2SixMatrix a₂ b₂ k₀ j +
          su2SixMatrix a₁ b₁ i k₁ * su2SixMatrix a₂ b₂ k₁ j := by
      rw [← Finset.sum_pair (f := fun k => su2SixMatrix a₁ b₁ i k * su2SixMatrix a₂ b₂ k j) hk_ne]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      push Not at hk
      have hkdiv : i.1 / 2 ≠ k.1 / 2 := by
        intro heq
        rcases (show k.1 % 2 = 0 ∨ k.1 % 2 = 1 by omega) with hm | hm
        · exact hk.1 (Fin.ext (by change k.1 = 2 * (i.1 / 2); omega))
        · exact hk.2 (Fin.ext (by change k.1 = 2 * (i.1 / 2) + 1; omega))
      simp [su2SixMatrix, hkdiv]
    rw [hsum]
    have hd0 : i.1 / 2 = k₀.1 / 2 := by change i.1 / 2 = (2 * (i.1 / 2)) / 2; omega
    have hd1 : i.1 / 2 = k₁.1 / 2 := by change i.1 / 2 = (2 * (i.1 / 2) + 1) / 2; omega
    have hm0 : k₀.1 % 2 = 0 := by change (2 * (i.1 / 2)) % 2 = 0; omega
    have hm1 : k₁.1 % 2 = 1 := by change (2 * (i.1 / 2) + 1) % 2 = 1; omega
    have hd0j : k₀.1 / 2 = j.1 / 2 := hd0.symm.trans hdiv
    have hd1j : k₁.1 / 2 = j.1 / 2 := hd1.symm.trans hdiv
    have hr0 : (⟨k₀.1 / 2, by omega⟩ : Fin 6) = ⟨i.1 / 2, by omega⟩ := Fin.ext hd0.symm
    have hr1 : (⟨k₁.1 / 2, by omega⟩ : Fin 6) = ⟨i.1 / 2, by omega⟩ := Fin.ext hd1.symm
    have hmk0 : su2SixMatrix a₁ b₁ i k₀ =
        if i.1 % 2 = 0 then a₁ ⟨i.1 / 2, by omega⟩ else -star (b₁ ⟨i.1 / 2, by omega⟩) := by
      rcases (show i.1 % 2 = 0 ∨ i.1 % 2 = 1 by omega) with hi | hi <;>
        simp [su2SixMatrix, hd0, hm0, hi]
    have hmk1 : su2SixMatrix a₁ b₁ i k₁ =
        if i.1 % 2 = 0 then b₁ ⟨i.1 / 2, by omega⟩ else star (a₁ ⟨i.1 / 2, by omega⟩) := by
      rcases (show i.1 % 2 = 0 ∨ i.1 % 2 = 1 by omega) with hi | hi <;>
        simp [su2SixMatrix, hd1, hm1, hi]
    have hnk0 : su2SixMatrix a₂ b₂ k₀ j =
        if j.1 % 2 = 0 then a₂ ⟨i.1 / 2, by omega⟩ else b₂ ⟨i.1 / 2, by omega⟩ := by
      unfold su2SixMatrix; rw [if_pos hd0j, hr0]
      rcases (show j.1 % 2 = 0 ∨ j.1 % 2 = 1 by omega) with hj | hj <;> simp [hm0, hj]
    have hnk1 : su2SixMatrix a₂ b₂ k₁ j =
        if j.1 % 2 = 0 then -star (b₂ ⟨i.1 / 2, by omega⟩) else star (a₂ ⟨i.1 / 2, by omega⟩) := by
      unfold su2SixMatrix; rw [if_pos hd1j, hr1]
      rcases (show j.1 % 2 = 0 ∨ j.1 % 2 = 1 by omega) with hj | hj <;> simp [hm1, hj]
    rw [hmk0, hmk1, hnk0, hnk1]
    have hi : i.1 % 2 = 0 ∨ i.1 % 2 = 1 := by omega
    have hj : j.1 % 2 = 0 ∨ j.1 % 2 = 1 := by omega
    rcases hi with hi | hi <;> rcases hj with hj | hj <;>
      simp [su2SixMatrix, hdiv, hi, hj] <;> ring
  · have hzero : ∀ k : Fin 12, su2SixMatrix a₁ b₁ i k * su2SixMatrix a₂ b₂ k j = 0 := by
      intro k
      by_cases hik : i.1 / 2 = k.1 / 2
      · have hkj : k.1 / 2 ≠ j.1 / 2 := fun h => hdiv (hik.trans h)
        simp [su2SixMatrix, hkj]
      · simp [su2SixMatrix, hik]
    rw [Finset.sum_eq_zero fun k _ => hzero k]
    simp [su2SixMatrix, hdiv]

private lemma su2SixMatrix_mem_unitary {a b : Fin 6 → ℂ}
    (h : ∀ r : Fin 6, a r * star (a r) + b r * star (b r) = 1) :
    su2SixMatrix a b ∈ Matrix.unitaryGroup (Fin 12) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  rw [su2SixMatrix_star, su2SixMatrix_mul, ← su2SixMatrix_one]
  congr 1
  · ext r; simpa [sub_neg_eq_add] using h r
  · ext r; simp only [star_star]; ring

/-- Unitary element corresponding to `(a, b)` with `|a r|² + |b r|² = 1`. -/
private def mkSU2Six (a b : Fin 6 → ℂ)
    (h : ∀ r : Fin 6, a r * star (a r) + b r * star (b r) = 1) :
    Matrix.unitaryGroup (Fin 12) ℂ :=
  ⟨su2SixMatrix a b, su2SixMatrix_mem_unitary h⟩

/-- The compact connected Lie group `G = SU(2)^6 ≤ U(12)`. -/
private def groupG : Subgroup (Matrix.unitaryGroup (Fin 12) ℂ) where
  carrier := {u | ∃ (a b : Fin 6 → ℂ)
    (h : ∀ r : Fin 6, a r * star (a r) + b r * star (b r) = 1),
    u = mkSU2Six a b h}
  one_mem' := ⟨fun _ => 1, fun _ => 0, fun _ => by simp,
    Subtype.ext su2SixMatrix_one.symm⟩
  mul_mem' := by
    rintro _ _ ⟨a₁, b₁, h₁, rfl⟩ ⟨a₂, b₂, h₂, rfl⟩
    refine ⟨fun r => a₁ r * a₂ r - b₁ r * star (b₂ r),
      fun r => a₁ r * b₂ r + b₁ r * star (a₂ r), fun r => ?_,
      Subtype.ext (su2SixMatrix_mul a₁ b₁ a₂ b₂)⟩
    calc
      (a₁ r * a₂ r - b₁ r * star (b₂ r)) * star (a₁ r * a₂ r - b₁ r * star (b₂ r)) +
          (a₁ r * b₂ r + b₁ r * star (a₂ r)) * star (a₁ r * b₂ r + b₁ r * star (a₂ r))
        = (a₁ r * star (a₁ r) + b₁ r * star (b₁ r)) *
            (a₂ r * star (a₂ r) + b₂ r * star (b₂ r)) := by simp [star_add, star_sub]; ring
      _ = 1 := by rw [h₁ r, h₂ r, mul_one]
  inv_mem' := by
    rintro _ ⟨a, b, h, rfl⟩
    refine ⟨fun r => star (a r), fun r => -b r, fun r => ?_,
      Subtype.ext (su2SixMatrix_star a b)⟩
    simpa [mul_comm] using h r

private lemma continuous_su2SixMap :
    Continuous (fun p : (Fin 6 → ℂ) × (Fin 6 → ℂ) => su2SixMatrix p.1 p.2) := by
  refine continuous_matrix fun i j => ?_
  simp only [su2SixMatrix]
  by_cases hdiv : i.1 / 2 = j.1 / 2
  · simp only [hdiv, ↓reduceIte]
    have hi : i.1 % 2 = 0 ∨ i.1 % 2 = 1 := by omega
    have hj : j.1 % 2 = 0 ∨ j.1 % 2 = 1 := by omega
    rcases hi with hi | hi <;> rcases hj with hj | hj <;> simp only [hi, hj]
    · exact (continuous_apply _).comp continuous_fst
    · exact (continuous_apply _).comp continuous_snd
    · exact ((continuous_apply _).comp continuous_snd).star.neg
    · exact ((continuous_apply _).comp continuous_fst).star
  · simp only [hdiv, ↓reduceIte]; exact continuous_const

private lemma isCompactConnected_G : IsCompactConnectedSubgroup groupG := by
  open scoped Classical in
  let S : Set (Fin 6 → EuclideanSpace ℂ (Fin 2)) := Set.univ.pi fun _ => su2Sphere
  let F : (Fin 6 → EuclideanSpace ℂ (Fin 2)) → Matrix.unitaryGroup (Fin 12) ℂ := fun v =>
    if hv : v ∈ S then
      mkSU2Six (fun r => v r 0) (fun r => v r 1)
        (fun r => mul_conj_add_of_sphere (hv r (Set.mem_univ r)))
    else 1
  have hF_cont : ContinuousOn F S := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hval_cont : Continuous (fun x : S => (F x.1 : Matrix (Fin 12) (Fin 12) ℂ)) := by
      have hval : (fun x : S => (F x.1 : Matrix (Fin 12) (Fin 12) ℂ)) =
          (fun p : (Fin 6 → ℂ) × (Fin 6 → ℂ) => su2SixMatrix p.1 p.2) ∘
            (fun x : S => (fun r => x.1 r 0, fun r => x.1 r 1)) := by
        ext x i j
        dsimp only [F]; rw [dif_pos x.2]; rfl
      rw [hval]
      refine continuous_su2SixMap.comp (Continuous.prodMk ?_ ?_)
      · exact continuous_pi fun r =>
          (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).continuous.comp
            ((continuous_apply r).comp continuous_subtype_val)
      · exact continuous_pi fun r =>
          (EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).continuous.comp
            ((continuous_apply r).comp continuous_subtype_val)
    exact Continuous.subtype_mk hval_cont fun x => (F x.1).2
  have hS_compact : IsCompact S := isCompact_univ_pi fun _ => isCompact_sphere 0 1
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℂ (Fin 2)) := by
    have hfr : Module.finrank ℝ (EuclideanSpace ℂ (Fin 2)) = 4 := by
      rw [(Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin 2))).symm,
        Complex.finrank_real_complex, finrank_euclideanSpace, Fintype.card_fin]
    rw [← Module.finrank_eq_rank, hfr]
    norm_num
  have hS_conn : IsConnected S :=
    isConnected_univ_pi.mpr fun _ => isConnected_sphere hrank 0 (by norm_num)
  have himg : F '' S = (groupG : Set (Matrix.unitaryGroup (Fin 12) ℂ)) := by
    ext u
    constructor
    · rintro ⟨v, hv, rfl⟩
      dsimp only [F]; rw [dif_pos hv]
      exact ⟨fun r => v r 0, fun r => v r 1, _, rfl⟩
    · rintro ⟨a, b, h, rfl⟩
      let v : Fin 6 → EuclideanSpace ℂ (Fin 2) := fun r =>
        (WithLp.equiv 2 (Fin 2 → ℂ)).symm ![a r, b r]
      have hv : v ∈ S := by
        intro r _
        simp only [su2Sphere, Metric.mem_sphere, dist_zero_right]
        have hsq : ‖v r‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          have hr := h r
          rw [complex_mul_star, complex_mul_star, ← Complex.ofReal_add] at hr
          have hr' : ‖a r‖ ^ 2 + ‖b r‖ ^ 2 = 1 := by exact_mod_cast hr
          simpa [v] using hr'
        nlinarith [norm_nonneg (v r)]
      refine ⟨v, hv, ?_⟩
      dsimp only [F]; rw [dif_pos hv]; rfl
  unfold IsCompactConnectedSubgroup
  rw [← himg]
  exact ⟨hS_compact.image_of_continuousOn hF_cont, hS_conn.image F hF_cont⟩

/-- Continuous group embedding `(Fin 6 → Circle) →ₜ* U(12)` onto the diagonal maximal torus
`T_G` of `G = SU(2)^6`. -/
private lemma circle_mul_star (z : Circle) :
    (z : ℂ) * star (z : ℂ) + (0 : ℂ) * star (0 : ℂ) = 1 := by
  rw [complex_mul_star, Circle.norm_coe]
  simp

private def torusGHom : (Fin 6 → Circle) →ₜ* Matrix.unitaryGroup (Fin 12) ℂ where
  toFun z := mkSU2Six (fun r => (z r : ℂ)) (fun _ => 0) (fun r => circle_mul_star (z r))
  map_one' := Subtype.ext su2SixMatrix_one
  map_mul' x y := Subtype.ext (by
    change su2SixMatrix (fun r => (x r : ℂ) * (y r : ℂ)) (fun _ => 0) =
      su2SixMatrix (fun r => (x r : ℂ)) (fun _ => 0) *
        su2SixMatrix (fun r => (y r : ℂ)) (fun _ => 0)
    rw [su2SixMatrix_mul]
    congr 1 <;> ext r <;> simp)
  continuous_toFun := by
    let g : (Fin 6 → Circle) → (Fin 6 → ℂ) × (Fin 6 → ℂ) :=
      fun z => (fun r => (z r : ℂ), fun _ => 0)
    have hg : Continuous g := Continuous.prodMk
      (continuous_pi fun r => continuous_subtype_val.comp (continuous_apply r))
      continuous_const
    exact Continuous.subtype_mk (continuous_su2SixMap.comp hg)
      (fun z => su2SixMatrix_mem_unitary fun r => circle_mul_star (z r))

private lemma torusGHom_injective : Function.Injective torusGHom := by
  intro x y hxy
  funext r
  apply Subtype.ext
  let idx : Fin 12 := ⟨2 * r.1, by omega⟩
  have hmat : su2SixMatrix (fun s => (x s : ℂ)) (fun _ => 0) idx idx =
      su2SixMatrix (fun s => (y s : ℂ)) (fun _ => 0) idx idx :=
    congrArg (fun u : Matrix.unitaryGroup (Fin 12) ℂ => u.1 idx idx) hxy
  have hmod : idx.1 % 2 = 0 := by change (2 * r.1) % 2 = 0; omega
  have hdiv : (⟨idx.1 / 2, by omega⟩ : Fin 6) = r :=
    Fin.ext (by change (2 * r.1) / 2 = r.1; omega)
  simpa [su2SixMatrix, hmod, hdiv] using hmat

/-- The diagonal maximal torus `T_G ≤ G`. -/
private def torusG : Subgroup (Matrix.unitaryGroup (Fin 12) ℂ) :=
  torusGHom.toMonoidHom.range

/-- Embedding `(Fin 3 → Circle) →ₜ* (Fin 6 → Circle)` given by
`(z_0, z_1, z_2) ↦ (z_0, z_1, z_2, z_0 z_1, z_0 z_2, z_1 z_2)`. -/
private def embedK : (Fin 3 → Circle) →ₜ* (Fin 6 → Circle) where
  toFun z := ![z 0, z 1, z 2, z 0 * z 1, z 0 * z 2, z 1 * z 2]
  map_one' := funext fun r => by fin_cases r <;> simp
  map_mul' x y := funext fun r => by fin_cases r <;> simp [mul_assoc, mul_left_comm, mul_comm]
  continuous_toFun := continuous_pi fun r => by
    fin_cases r
    · exact continuous_apply 0
    · exact continuous_apply 1
    · exact continuous_apply 2
    · exact (continuous_apply 0).mul (continuous_apply 1)
    · exact (continuous_apply 0).mul (continuous_apply 2)
    · exact (continuous_apply 1).mul (continuous_apply 2)

private lemma embedK_injective : Function.Injective embedK := by
  intro x y hxy
  funext j
  fin_cases j
  · exact congrFun hxy 0
  · exact congrFun hxy 1
  · exact congrFun hxy 2

private def torusKHom : (Fin 3 → Circle) →ₜ* Matrix.unitaryGroup (Fin 12) ℂ :=
  torusGHom.comp embedK

private lemma torusKHom_injective : Function.Injective torusKHom :=
  torusGHom_injective.comp embedK_injective

/-- The closed connected 3-torus subgroup `K = T_K ≤ T_G ≤ G`. -/
private def groupK : Subgroup (Matrix.unitaryGroup (Fin 12) ℂ) :=
  torusKHom.toMonoidHom.range

private lemma hTK_le : groupK ≤ torusG := by
  rintro _ ⟨z, rfl⟩
  exact ⟨embedK z, rfl⟩

private lemma hTG_le : torusG ≤ groupG := by
  rintro _ ⟨z, rfl⟩
  exact ⟨fun r => (z r : ℂ), fun _ => 0, fun r => circle_mul_star (z r), rfl⟩

private lemma hK_le_G : groupK ≤ groupG := hTK_le.trans hTG_le

private instance : ConnectedSpace Circle where
  toNonempty := ⟨1⟩
  isPreconnected_univ := by
    have huniv : (Set.univ : Set Circle) = Set.range Circle.exp :=
      (Set.eq_univ_iff_forall.mpr fun z : Circle =>
        Set.mem_range.mpr ⟨Complex.arg (z : ℂ), circle_exp_arg z⟩).symm
    rw [huniv]
    exact isPreconnected_range Circle.exp.continuous

private lemma isCompactConnected_TG : IsCompactConnectedSubgroup torusG := by
  unfold IsCompactConnectedSubgroup
  have hset : (torusG : Set (Matrix.unitaryGroup (Fin 12) ℂ)) = Set.range torusGHom := rfl
  rw [hset]
  exact ⟨isCompact_range torusGHom.continuous, isConnected_range torusGHom.continuous⟩

private lemma isCompactConnected_K : IsCompactConnectedSubgroup groupK := by
  unfold IsCompactConnectedSubgroup
  have hset : (groupK : Set (Matrix.unitaryGroup (Fin 12) ℂ)) = Set.range torusKHom := rfl
  rw [hset]
  exact ⟨isCompact_range torusKHom.continuous, isConnected_range torusKHom.continuous⟩

private lemma isComm_TG : IsCommutativeSubgroup torusG := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  change torusGHom x * torusGHom y = torusGHom y * torusGHom x
  rw [← map_mul, ← map_mul, mul_comm]

private lemma isComm_K : IsCommutativeSubgroup groupK :=
  fun x hx y hy => isComm_TG x (hTK_le hx) y (hTK_le hy)

private def circleI : Circle :=
  ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩

private lemma star_complex_I : star (Complex.I : ℂ) = -Complex.I := Complex.conj_I

private lemma isMaximalTorus_TG : IsMaximalTorus groupG torusG := by
  refine ⟨hTG_le, isCompactConnected_TG, isComm_TG, ?_⟩
  intro T' hle hleG _ hcomm
  refine le_antisymm ?_ hle
  intro u hu
  rcases hleG hu with ⟨a, b, hab, rfl⟩
  let t₀ : Matrix.unitaryGroup (Fin 12) ℂ := torusGHom (fun _ => circleI)
  have ht₀ : t₀ ∈ T' := hle ⟨fun _ => circleI, rfl⟩
  have hEq : mkSU2Six a b hab * t₀ = t₀ * mkSU2Six a b hab := hcomm _ hu _ ht₀
  have hb0 : ∀ r : Fin 6, b r = 0 := by
    intro r
    let i₀ : Fin 12 := ⟨2 * r.1, by omega⟩
    let i₁ : Fin 12 := ⟨2 * r.1 + 1, by omega⟩
    have hmat : su2SixMatrix a b * su2SixMatrix (fun _ => Complex.I) (fun _ => 0) =
        su2SixMatrix (fun _ => Complex.I) (fun _ => 0) * su2SixMatrix a b :=
      congrArg Subtype.val hEq
    rw [su2SixMatrix_mul, su2SixMatrix_mul] at hmat
    have hent := congrArg (fun M : Matrix (Fin 12) (Fin 12) ℂ => M i₀ i₁) hmat
    have hdiv : i₀.1 / 2 = i₁.1 / 2 := by change (2 * r.1) / 2 = (2 * r.1 + 1) / 2; omega
    have hm0 : i₀.1 % 2 = 0 := by change (2 * r.1) % 2 = 0; omega
    have hm1 : i₁.1 % 2 = 1 := by change (2 * r.1 + 1) % 2 = 1; omega
    have hr : (⟨i₀.1 / 2, by omega⟩ : Fin 6) = r :=
      Fin.ext (by change (2 * r.1) / 2 = r.1; omega)
    unfold su2SixMatrix at hent
    rw [if_pos hdiv, if_pos hdiv, hr] at hent
    simp only [hm0, hm1, mul_zero, zero_add, zero_mul, star_complex_I] at hent
    have h2 : (2 * Complex.I) * b r = 0 := by linear_combination -hent
    exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  have ha_norm : ∀ r : Fin 6, a r ∈ Metric.sphere (0 : ℂ) 1 := by
    intro r
    rw [mem_sphere_zero_iff_norm]
    have hr := hab r
    rw [hb0 r, zero_mul, add_zero, complex_mul_star] at hr
    have hsq : ‖a r‖ ^ 2 = 1 := by exact_mod_cast hr
    nlinarith [norm_nonneg (a r)]
  refine ⟨fun r => ⟨a r, ha_norm r⟩, ?_⟩
  apply Subtype.ext
  change su2SixMatrix a (fun _ => 0) = su2SixMatrix a b
  congr 1
  exact (funext hb0).symm

private lemma isMaximalTorus_K : IsMaximalTorus groupK groupK :=
  ⟨le_rfl, isCompactConnected_K, isComm_K, fun _ h1 h2 _ _ => le_antisymm h2 h1⟩

/-- Homeomorphic group isomorphisms `(Fin 6 → Circle) ≃ₜ* ↥torusG` and
`(Fin 3 → Circle) ≃ₜ* ↥groupK` (using compactness of the source and Hausdorff target). -/
private def torusGEquiv : (Fin 6 → Circle) ≃ₜ* ↥torusG :=
  let f : (Fin 6 → Circle) →* ↥torusG := torusGHom.toMonoidHom.rangeRestrict
  let e : (Fin 6 → Circle) ≃ ↥torusG := Equiv.ofBijective f
    ⟨fun _ _ h => torusGHom_injective (congrArg Subtype.val h),
      torusGHom.toMonoidHom.rangeRestrict_surjective⟩
  have he_cont : Continuous e := Continuous.subtype_mk torusGHom.continuous _
  ContinuousMulEquiv.mk' (Continuous.homeoOfEquivCompactToT2 he_cont)
    (fun x y => f.map_mul x y)

private lemma torusGEquiv_coe (z : Fin 6 → Circle) :
    ((torusGEquiv z : ↥torusG) : Matrix.unitaryGroup (Fin 12) ℂ) = torusGHom z := rfl

private def torusKEquiv : (Fin 3 → Circle) ≃ₜ* ↥groupK :=
  let f : (Fin 3 → Circle) →* ↥groupK := torusKHom.toMonoidHom.rangeRestrict
  let e : (Fin 3 → Circle) ≃ ↥groupK := Equiv.ofBijective f
    ⟨fun _ _ h => torusKHom_injective (congrArg Subtype.val h),
      torusKHom.toMonoidHom.rangeRestrict_surjective⟩
  have he_cont : Continuous e := Continuous.subtype_mk torusKHom.continuous _
  ContinuousMulEquiv.mk' (Continuous.homeoOfEquivCompactToT2 he_cont)
    (fun x y => f.map_mul x y)

private lemma torusKEquiv_coe (z : Fin 3 → Circle) :
    ((torusKEquiv z : ↥groupK) : Matrix.unitaryGroup (Fin 12) ℂ) = torusKHom z := rfl

private noncomputable def charEquivG : (Fin 6 → ℤ) ≃+ CharLattice torusG :=
  (piCircleCharEquiv 6).trans
    { toFun := precompCharLattice (torusGEquiv.symm : ↥torusG →ₜ* (Fin 6 → Circle))
      invFun := precompCharLattice (torusGEquiv : (Fin 6 → Circle) →ₜ* ↥torusG)
      left_inv := fun χ => ContinuousMonoidHom.ext fun z => by
        change (Additive.toMul χ) (torusGEquiv.symm (torusGEquiv z)) = (Additive.toMul χ) z
        simp
      right_inv := fun χ => ContinuousMonoidHom.ext fun t => by
        change (Additive.toMul χ) (torusGEquiv (torusGEquiv.symm t)) = (Additive.toMul χ) t
        simp
      map_add' := map_add _ }

private noncomputable def charEquivK : (Fin 3 → ℤ) ≃+ CharLattice groupK :=
  (piCircleCharEquiv 3).trans
    { toFun := precompCharLattice (torusKEquiv.symm : ↥groupK →ₜ* (Fin 3 → Circle))
      invFun := precompCharLattice (torusKEquiv : (Fin 3 → Circle) →ₜ* ↥groupK)
      left_inv := fun χ => ContinuousMonoidHom.ext fun z => by
        change (Additive.toMul χ) (torusKEquiv.symm (torusKEquiv z)) = (Additive.toMul χ) z
        simp
      right_inv := fun χ => ContinuousMonoidHom.ext fun t => by
        change (Additive.toMul χ) (torusKEquiv (torusKEquiv.symm t)) = (Additive.toMul χ) t
        simp
      map_add' := map_add _ }

private lemma charEquivG_apply (u : Fin 6 → ℤ) (z : Fin 6 → Circle) :
    (Additive.toMul (charEquivG u)) (torusGEquiv z) = ∏ s : Fin 6, z s ^ u s := by
  change piCircleCharHom 6 u (torusGEquiv.symm (torusGEquiv z)) = _
  rw [ContinuousMulEquiv.symm_apply_apply]
  rfl

private lemma charEquivK_apply (u : Fin 3 → ℤ) (z : Fin 3 → Circle) :
    (Additive.toMul (charEquivK u)) (torusKEquiv z) = ∏ j : Fin 3, z j ^ u j := by
  change piCircleCharHom 3 u (torusKEquiv.symm (torusKEquiv z)) = _
  rw [ContinuousMulEquiv.symm_apply_apply]
  rfl

private lemma torusRank_G : torusRank torusG = 6 := by
  unfold torusRank
  rw [LinearEquiv.finrank_eq (tensorCharEquiv 6 charEquivG), Module.finrank_fin_fun]

private lemma torusRank_K : torusRank groupK = 3 := by
  unfold torusRank
  rw [LinearEquiv.finrank_eq (tensorCharEquiv 3 charEquivK), Module.finrank_fin_fun]

/-! ## Section 3: Weyl invariants `H^*(BG; ℚ)`, `H^*(BK; ℚ)`, and pullback classes `f` -/

private noncomputable def symEquivG :
    SymmetricAlgebra ℚ (charSpace torusG) ≃ₐ[ℚ] MvPolynomial (Fin 6) ℚ :=
  symCharEquiv 6 charEquivG

private noncomputable def symEquivK :
    SymmetricAlgebra ℚ (charSpace groupK) ≃ₐ[ℚ] MvPolynomial (Fin 3) ℚ :=
  symCharEquiv 3 charEquivK

/-- Sign-flip action `X_s ↦ (ε s) · X_s` on `MvPolynomial (Fin 6) ℚ`. -/
private noncomputable def signFlipAlg (ε : Fin 6 → ℤ) :
    MvPolynomial (Fin 6) ℚ →ₐ[ℚ] MvPolynomial (Fin 6) ℚ :=
  MvPolynomial.aeval (fun r : Fin 6 => ((ε r : ℚ) • MvPolynomial.X r : MvPolynomial (Fin 6) ℚ))

/-- Every normalizer element `g ∈ N_G(T_G)` acts on `T_G` by coordinatewise `z_r ↦ z_r^(ε r)`
with `ε r ∈ {1, -1}`. -/
private lemma normalizer_G_action (g : Matrix.unitaryGroup (Fin 12) ℂ) (hgG : g ∈ groupG)
    (hg : ∀ t : Matrix.unitaryGroup (Fin 12) ℂ, t ∈ torusG → g * t * g⁻¹ ∈ torusG) :
    ∃ ε : Fin 6 → ℤ, (∀ r : Fin 6, ε r = 1 ∨ ε r = -1) ∧
      ∀ z : Fin 6 → Circle,
        conjTorus torusG g hg (torusGEquiv z) = torusGEquiv (fun r => z r ^ ε r) := by
  rcases hgG with ⟨a, b, hab, rfl⟩
  have hnorm_i := hg (torusGHom (fun _ => circleI)) ⟨fun _ => circleI, rfl⟩
  rcases hnorm_i with ⟨w, hw⟩
  have hab_zero : ∀ r : Fin 6, b r = 0 ∨ a r = 0 := by
    intro r
    let i₀ : Fin 12 := ⟨2 * r.1, by omega⟩
    let i₁ : Fin 12 := ⟨2 * r.1 + 1, by omega⟩
    have hmat : su2SixMatrix a b * su2SixMatrix (fun _ => Complex.I) (fun _ => 0) *
        su2SixMatrix (fun s => star (a s)) (fun s => -b s) =
        su2SixMatrix (fun s => (w s : ℂ)) (fun _ => 0) := by
      have h0 : (mkSU2Six a b hab).1 * (torusGHom (fun _ => circleI)).1 *
          ((mkSU2Six a b hab)⁻¹).1 = (torusGHom w).1 := (congrArg Subtype.val hw).symm
      have hinv : ((mkSU2Six a b hab)⁻¹).1 =
          su2SixMatrix (fun s => star (a s)) (fun s => -b s) := su2SixMatrix_star a b
      rw [hinv] at h0
      exact h0
    rw [su2SixMatrix_mul, su2SixMatrix_mul] at hmat
    have hent := congrArg (fun M : Matrix (Fin 12) (Fin 12) ℂ => M i₀ i₁) hmat
    have hdiv : i₀.1 / 2 = i₁.1 / 2 := by change (2 * r.1) / 2 = (2 * r.1 + 1) / 2; omega
    have hm0 : i₀.1 % 2 = 0 := by change (2 * r.1) % 2 = 0; omega
    have hm1 : i₁.1 % 2 = 1 := by change (2 * r.1 + 1) % 2 = 1; omega
    have hr : (⟨i₀.1 / 2, by omega⟩ : Fin 6) = r :=
      Fin.ext (by change (2 * r.1) / 2 = r.1; omega)
    unfold su2SixMatrix at hent
    rw [if_pos hdiv, if_pos hdiv, hr] at hent
    simp only [hm0, hm1, mul_zero, zero_add, sub_zero, star_zero, star_star,
      star_complex_I] at hent
    have hprod : (-2 * Complex.I) * (a r * b r) = 0 := by linear_combination hent
    have hab0 : a r * b r = 0 :=
      (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    exact (mul_eq_zero.mp hab0).symm
  let ε : Fin 6 → ℤ := fun r => if b r = 0 then 1 else -1
  refine ⟨ε, fun r => by by_cases h : b r = 0 <;> simp [ε, h], fun z => ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  have hlhs : (((conjTorus torusG (mkSU2Six a b hab) hg (torusGEquiv z) : ↥torusG) :
      Matrix.unitaryGroup (Fin 12) ℂ) : Matrix (Fin 12) (Fin 12) ℂ) =
      su2SixMatrix a b * su2SixMatrix (fun s => (z s : ℂ)) (fun _ => 0) *
        su2SixMatrix (fun s => star (a s)) (fun s => -b s) := by
    change (mkSU2Six a b hab).1 * (torusGEquiv z : Matrix.unitaryGroup (Fin 12) ℂ).1 *
      ((mkSU2Six a b hab)⁻¹).1 = _
    rw [torusGEquiv_coe]
    exact congrArg (fun M => su2SixMatrix a b * su2SixMatrix (fun s => (z s : ℂ)) (fun _ => 0) * M)
      (su2SixMatrix_star a b)
  rw [hlhs, torusGEquiv_coe]
  change su2SixMatrix a b * su2SixMatrix (fun s => (z s : ℂ)) (fun _ => 0) *
      su2SixMatrix (fun s => star (a s)) (fun s => -b s) =
    su2SixMatrix (fun s => ((z s ^ ε s : Circle) : ℂ)) (fun _ => 0)
  rw [su2SixMatrix_mul, su2SixMatrix_mul]
  congr 1
  · ext r
    by_cases hb : b r = 0
    · have hr := hab r
      simp only [hb, zero_mul, add_zero] at hr
      simp only [ε, hb, ↓reduceIte, zpow_one, mul_zero, sub_zero, neg_zero, star_zero]
      calc
        a r * (z r : ℂ) * star (a r) = (a r * star (a r)) * (z r : ℂ) := by ring
        _ = (z r : ℂ) := by rw [hr, one_mul]
    · have ha : a r = 0 := (hab_zero r).resolve_left hb
      have hr := hab r
      simp only [ha, zero_mul, zero_add] at hr
      simp only [ε, hb, ↓reduceIte, zpow_neg, zpow_one, ha, zero_mul, zero_add,
        star_zero, mul_zero, star_neg, Circle.coe_inv_eq_conj]
      change 0 - b r * star (z r : ℂ) * -star (b r) = star (z r : ℂ)
      calc
        0 - b r * star (z r : ℂ) * -star (b r)
          = (b r * star (b r)) * star (z r : ℂ) := by ring
        _ = star (z r : ℂ) := by rw [hr, one_mul]
  · ext r
    by_cases hb : b r = 0
    · simp [hb]
    · have ha : a r = 0 := (hab_zero r).resolve_left hb
      simp [ha]

/-- Weyl element in `G` flipping the `r`-th torus coordinate and fixing all others. -/
private def weylFlip (r : Fin 6) : Matrix.unitaryGroup (Fin 12) ℂ :=
  mkSU2Six (fun s => if s = r then 0 else 1) (fun s => if s = r then 1 else 0)
    (fun s => by by_cases h : s = r <;> simp [h])

private lemma weylFlip_mem_G (r : Fin 6) : weylFlip r ∈ groupG :=
  ⟨_, _, _, rfl⟩

private lemma weylFlip_conj (r : Fin 6) (z : Fin 6 → Circle) :
    weylFlip r * torusGHom z * (weylFlip r)⁻¹ =
      torusGHom (fun s => if s = r then (z s)⁻¹ else z s) := by
  apply Subtype.ext
  have hinv : ((weylFlip r)⁻¹ : Matrix.unitaryGroup (Fin 12) ℂ).1 =
      su2SixMatrix (fun s => if s = r then 0 else 1) (fun s => if s = r then -1 else 0) := by
    change star (su2SixMatrix (fun s => if s = r then (0 : ℂ) else 1)
      (fun s => if s = r then (1 : ℂ) else 0)) = _
    rw [su2SixMatrix_star]
    congr 1 <;> funext s <;> by_cases h : s = r <;> simp [h]
  change (weylFlip r).1 * (torusGHom z).1 * ((weylFlip r)⁻¹).1 =
    su2SixMatrix (fun s => (((if s = r then (z s)⁻¹ else z s) : Circle) : ℂ)) (fun _ => 0)
  rw [hinv]
  change su2SixMatrix (fun s => if s = r then 0 else 1) (fun s => if s = r then 1 else 0) *
      su2SixMatrix (fun s => (z s : ℂ)) (fun _ => 0) *
      su2SixMatrix (fun s => if s = r then 0 else 1) (fun s => if s = r then -1 else 0) = _
  rw [su2SixMatrix_mul, su2SixMatrix_mul]
  congr 1
  · funext s
    by_cases h : s = r
    · subst h; simp [← Circle.coe_inv_eq_conj]
    · simp [h]
  · funext s; by_cases h : s = r <;> simp [h]

private lemma weylFlip_norm (r : Fin 6) :
    ∀ t : Matrix.unitaryGroup (Fin 12) ℂ, t ∈ torusG →
      weylFlip r * t * (weylFlip r)⁻¹ ∈ torusG := by
  rintro _ ⟨z, rfl⟩
  change weylFlip r * torusGHom z * (weylFlip r)⁻¹ ∈ torusG
  rw [weylFlip_conj]
  exact ⟨_, rfl⟩

private lemma symEquivG_conj (g : Matrix.unitaryGroup (Fin 12) ℂ)
    (hg : ∀ t : Matrix.unitaryGroup (Fin 12) ℂ, t ∈ torusG → g * t * g⁻¹ ∈ torusG)
    (ε : Fin 6 → ℤ)
    (hact : ∀ z : Fin 6 → Circle,
      conjTorus torusG g hg (torusGEquiv z) = torusGEquiv (fun r => z r ^ ε r))
    (a : SymmetricAlgebra ℚ (charSpace torusG)) :
    symEquivG (conjTorusCohomology torusG g hg a) = signFlipAlg ε (symEquivG a) := by
  have hhom : symEquivG.toAlgHom.comp (conjTorusCohomology torusG g hg) =
      (signFlipAlg ε).comp symEquivG.toAlgHom := by
    apply SymmetricAlgebra.algHom_ext
    let hbasis := (Pi.basisFun ℚ (Fin 6)).map (tensorCharEquiv 6 charEquivG).symm
    refine hbasis.ext fun i => ?_
    have hbi : hbasis i = (1 : ℚ) ⊗ₜ[ℤ] charEquivG (Pi.single i (1 : ℤ)) := by
      simp only [hbasis, Module.Basis.map_apply, Pi.basisFun_apply]
      exact tensorCharEquiv_symm_single 6 charEquivG i
    change symEquivG (conjTorusCohomology torusG g hg
        (SymmetricAlgebra.ι ℚ (charSpace torusG) (hbasis i))) =
      signFlipAlg ε (symEquivG (SymmetricAlgebra.ι ℚ (charSpace torusG) (hbasis i)))
    rw [hbi]
    have hchar : precompCharLattice (conjTorus torusG g hg)
        (charEquivG (Pi.single i (1 : ℤ))) =
        charEquivG (Pi.single i (ε i)) := by
      apply ContinuousMonoidHom.ext
      intro t
      obtain ⟨z, rfl⟩ := torusGEquiv.surjective t
      have h1 : (Additive.toMul (charEquivG (Pi.single i (1 : ℤ))))
          (conjTorus torusG g hg (torusGEquiv z)) =
          (Additive.toMul (charEquivG (Pi.single i (1 : ℤ))))
            (torusGEquiv (fun r => z r ^ ε r)) :=
        congrArg _ (hact z)
      refine (h1.trans (charEquivG_apply (Pi.single i (1 : ℤ)) fun r => z r ^ ε r)).trans
        (Eq.trans ?_ (charEquivG_apply (Pi.single i (ε i)) z).symm)
      rw [Finset.prod_eq_single i, Finset.prod_eq_single i]
      · simp
      · intro s _ hsi; simp [Pi.single_eq_of_ne hsi]
      · intro hi; exact absurd (Finset.mem_univ i) hi
      · intro s _ hsi; simp [Pi.single_eq_of_ne hsi]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hconj_ι : conjTorusCohomology torusG g hg
        (SymmetricAlgebra.ι ℚ (charSpace torusG)
          ((1 : ℚ) ⊗ₜ[ℤ] charEquivG (Pi.single i (1 : ℤ)))) =
        SymmetricAlgebra.ι ℚ (charSpace torusG)
          ((1 : ℚ) ⊗ₜ[ℤ] charEquivG (Pi.single i (ε i))) := by
      have h1 : conjTorusCohomology torusG g hg
          (SymmetricAlgebra.ι ℚ (charSpace torusG)
            ((1 : ℚ) ⊗ₜ[ℤ] charEquivG (Pi.single i (1 : ℤ)))) =
          SymmetricAlgebra.ι ℚ (charSpace torusG)
            ((1 : ℚ) ⊗ₜ[ℤ] precompCharLattice (conjTorus torusG g hg)
              (charEquivG (Pi.single i (1 : ℤ)))) :=
        SymmetricAlgebra.lift_ι_apply _ _
      exact h1.trans (congrArg
        (fun χ => SymmetricAlgebra.ι ℚ (charSpace torusG) ((1 : ℚ) ⊗ₜ[ℤ] χ)) hchar)
    have hL := symCharEquiv_ι_linear 6 charEquivG (Pi.single i (ε i))
    have hR := symCharEquiv_ι_single 6 charEquivG i
    have hmid : (∑ s : Fin 6, (((Pi.single i (ε i) : Fin 6 → ℤ) s : ℤ) : ℚ) •
        (MvPolynomial.X s : MvPolynomial (Fin 6) ℚ)) =
        signFlipAlg ε (MvPolynomial.X i) := by
      rw [Finset.sum_eq_single i]
      · rw [Pi.single_eq_same]
        exact (MvPolynomial.aeval_X (R := ℚ)
          (fun r : Fin 6 => ((ε r : ℚ) • MvPolynomial.X r : MvPolynomial (Fin 6) ℚ)) i).symm
      · intro s _ hsi; rw [Pi.single_eq_of_ne hsi, Int.cast_zero, zero_smul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    exact ((congrArg (fun x => symEquivG x) hconj_ι).trans hL).trans
      (hmid.trans (congrArg (signFlipAlg ε) hR).symm)
  exact AlgHom.congr_fun hhom a

private lemma signFlipAlg_coeff (ε : Fin 6 → ℤ) (p : MvPolynomial (Fin 6) ℚ)
    (d : Fin 6 →₀ ℕ) :
    MvPolynomial.coeff d (signFlipAlg ε p) =
      (∏ r : Fin 6, (ε r : ℚ) ^ d r) * MvPolynomial.coeff d p := by
  induction p using MvPolynomial.induction_on' with
  | monomial e q =>
    have hmon : signFlipAlg ε (MvPolynomial.monomial e q) =
        (∏ r : Fin 6, (ε r : ℚ) ^ e r) • MvPolynomial.monomial e q := by
      rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
      unfold signFlipAlg
      rw [MvPolynomial.aeval_C]
      have hprod : (∏ x ∈ e.support,
            (MvPolynomial.aeval (R := ℚ) (fun r : Fin 6 =>
              ((ε r : ℚ) • MvPolynomial.X r : MvPolynomial (Fin 6) ℚ)))
              ((MvPolynomial.X x : MvPolynomial (Fin 6) ℚ) ^ e x)) =
          (∏ r : Fin 6, (ε r : ℚ) ^ e r) •
            (∏ x ∈ e.support, (MvPolynomial.X x : MvPolynomial (Fin 6) ℚ) ^ e x) := by
        let ev := MvPolynomial.aeval (R := ℚ) (fun r : Fin 6 =>
          ((ε r : ℚ) • MvPolynomial.X r : MvPolynomial (Fin 6) ℚ))
        have hstep : ∀ x : Fin 6,
            ev ((MvPolynomial.X x : MvPolynomial (Fin 6) ℚ) ^ e x) =
            MvPolynomial.C ((ε x : ℚ) ^ e x) *
              (MvPolynomial.X x : MvPolynomial (Fin 6) ℚ) ^ e x := fun x => by
          rw [map_pow ev, MvPolynomial.aeval_X, smul_pow, Algebra.smul_def]; rfl
        have hpm : (∏ x ∈ e.support,
            MvPolynomial.C ((ε x : ℚ) ^ e x) *
              (MvPolynomial.X x : MvPolynomial (Fin 6) ℚ) ^ e x) =
            (∏ x ∈ e.support, (MvPolynomial.C ((ε x : ℚ) ^ e x) : MvPolynomial (Fin 6) ℚ)) *
              (∏ x ∈ e.support, (MvPolynomial.X x : MvPolynomial (Fin 6) ℚ) ^ e x) :=
          Finset.prod_mul_distrib
        rw [Finset.prod_congr rfl fun x _ => hstep x, hpm,
          ← map_prod (MvPolynomial.C : ℚ →+* MvPolynomial (Fin 6) ℚ), Algebra.smul_def]
        congr 2
        refine Finset.prod_subset (Finset.subset_univ _) fun r _ hr => ?_
        rw [Finsupp.notMem_support_iff.mp hr, pow_zero]
      rw [hprod]
      simp only [Algebra.smul_def, MvPolynomial.C_eq_algebraMap, ← mul_assoc, ← map_mul,
        mul_comm q]
    rw [hmon, MvPolynomial.coeff_smul, smul_eq_mul]
    by_cases hde : e = d
    · subst hde; rfl
    · simp [MvPolynomial.coeff_monomial, hde]
  | add p₁ p₂ ih₁ ih₂ =>
    rw [map_add, MvPolynomial.coeff_add, ih₁, ih₂, MvPolynomial.coeff_add, mul_add]

/-- Exact characterization of `classifyingCohomology groupG torusG`: a polynomial lies in
`symEquivG '' H^*(BG; ℚ)` iff all exponents in its support are even. -/
private lemma mem_classifyingG_iff (a : SymmetricAlgebra ℚ (charSpace torusG)) :
    a ∈ classifyingCohomology groupG torusG ↔
      ∀ d ∈ (symEquivG a).support, ∀ r : Fin 6, Even (d r) := by
  constructor
  · intro ha d hd r
    let ε : Fin 6 → ℤ := fun s => if s = r then -1 else 1
    have hact : ∀ z : Fin 6 → Circle,
        conjTorus torusG (weylFlip r) (weylFlip_norm r) (torusGEquiv z) =
          torusGEquiv (fun s => z s ^ ε s) := by
      intro z
      apply Subtype.ext
      change weylFlip r * (torusGEquiv z : Matrix.unitaryGroup (Fin 12) ℂ) * (weylFlip r)⁻¹ =
        (torusGEquiv (fun s => z s ^ ε s) : Matrix.unitaryGroup (Fin 12) ℂ)
      rw [torusGEquiv_coe, torusGEquiv_coe, weylFlip_conj]
      congr 1; funext s; by_cases h : s = r <;> simp [ε, h]
    have hfix : signFlipAlg ε (symEquivG a) = symEquivG a := by
      rw [← symEquivG_conj (weylFlip r) (weylFlip_norm r) ε hact a,
        ha (weylFlip r) (weylFlip_mem_G r) (weylFlip_norm r)]
    have hcoeff := congrArg (MvPolynomial.coeff d) hfix
    rw [signFlipAlg_coeff] at hcoeff
    have hprod : (∏ s : Fin 6, (ε s : ℚ) ^ d s) = (-1 : ℚ) ^ d r := by
      rw [Finset.prod_eq_single r]
      · simp [ε]
      · intro s _ hsr; simp [ε, hsr]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    rw [hprod] at hcoeff
    have hne : MvPolynomial.coeff d (symEquivG a) ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    have hpow : (-1 : ℚ) ^ d r = 1 :=
      mul_right_cancel₀ hne (hcoeff.trans (one_mul _).symm)
    exact neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℚ) ≠ 1) |>.mp hpow
  · intro heven g hgG hg
    rcases normalizer_G_action g hgG hg with ⟨ε, hε, hact⟩
    apply symEquivG.injective
    rw [symEquivG_conj g hg ε hact a]
    ext d
    rw [signFlipAlg_coeff]
    by_cases hd : d ∈ (symEquivG a).support
    · have hprod : (∏ r : Fin 6, (ε r : ℚ) ^ d r) = 1 := by
        refine Finset.prod_eq_one fun r _ => ?_
        rcases heven d hd r with ⟨k, hk⟩
        rw [hk, pow_add, ← mul_pow]
        rcases hε r with h1 | h1 <;> simp [h1]
      rw [hprod, one_mul]
    · rw [MvPolynomial.notMem_support_iff.mp hd, mul_zero]

/-- The six degree-4 polynomial generators `x_r = u_r²` of `H^*(BG; ℚ)`. -/
private noncomputable def genG (r : Fin 6) : classifyingCohomology groupG torusG :=
  ⟨symEquivG.symm (MvPolynomial.X r ^ 2), by
    rw [mem_classifyingG_iff, AlgEquiv.apply_symm_apply]
    intro d hd s
    have hmon : (MvPolynomial.X r : MvPolynomial (Fin 6) ℚ) ^ 2 =
        MvPolynomial.monomial (Finsupp.single r 2) 1 := by
      rw [sq, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, ← Finsupp.single_add]
    rw [hmon] at hd
    have hde : d = Finsupp.single r 2 := by
      by_contra hne
      have hne' : Finsupp.single r 2 ≠ d := fun h => hne h.symm
      exact MvPolynomial.mem_support_iff.mp hd
        (by simp [MvPolynomial.coeff_monomial, hne'])
    subst hde
    by_cases h : s = r
    · subst h; exact ⟨1, by simp⟩
    · exact ⟨0, by rw [Finsupp.single_eq_of_ne h, add_zero]⟩⟩

private lemma isHomPolyBasis_genG :
    IsHomogeneousPolynomialBasis groupG torusG genG := by
  refine ⟨fun r => ⟨2, by norm_num, ?_⟩, ?_⟩
  · let u := SymmetricAlgebra.ι ℚ (charSpace torusG)
      ((1 : ℚ) ⊗ₜ[ℤ] charEquivG (Pi.single r (1 : ℤ)))
    have hu : u ∈ Submodule.map (SymmetricAlgebra.ι ℚ (charSpace torusG)) ⊤ :=
      ⟨_, Submodule.mem_top, rfl⟩
    have hu_eq : symEquivG.symm (MvPolynomial.X r ^ 2) = u * u := by
      have hx : symEquivG (u * u) = MvPolynomial.X r ^ 2 := by
        rw [map_mul, sq]
        have h1 : symEquivG u = MvPolynomial.X r := symCharEquiv_ι_single 6 charEquivG r
        rw [h1]
      rw [← hx, symEquivG.symm_apply_apply]
    change (genG r : SymmetricAlgebra ℚ (charSpace torusG)) ∈
      (Submodule.map (SymmetricAlgebra.ι ℚ (charSpace torusG)) ⊤) ^ 2
    change symEquivG.symm (MvPolynomial.X r ^ 2) ∈ _
    rw [hu_eq, sq]
    exact Submodule.mul_mem_mul hu hu
  · let sqAlg : MvPolynomial (Fin 6) ℚ →ₐ[ℚ] MvPolynomial (Fin 6) ℚ :=
      MvPolynomial.aeval (fun r : Fin 6 => (MvPolynomial.X r : MvPolynomial (Fin 6) ℚ) ^ 2)
    have hcomp : ∀ p : MvPolynomial (Fin 6) ℚ,
        symEquivG ((MvPolynomial.aeval (R := ℚ) genG p : classifyingCohomology groupG torusG) :
          SymmetricAlgebra ℚ (charSpace torusG)) = sqAlg p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C q => simp [sqAlg]
      | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
      | mul_X p r ih =>
        let ev := MvPolynomial.aeval (R := ℚ) genG
        have hev : ev (p * MvPolynomial.X r) = ev p * genG r :=
          (ev.map_mul p (MvPolynomial.X r)).trans
            (congrArg (ev p * ·) (MvPolynomial.aeval_X genG r))
        have h1 : symEquivG ((ev (p * MvPolynomial.X r)).1) =
            symEquivG (ev p).1 * symEquivG (genG r).1 :=
          (congrArg (fun u : classifyingCohomology groupG torusG => symEquivG u.1) hev).trans
            (symEquivG.map_mul (ev p).1 (genG r).1)
        have h2 : symEquivG (genG r).1 = MvPolynomial.X r ^ 2 :=
          symEquivG.apply_symm_apply (MvPolynomial.X r ^ 2)
        have h3 : sqAlg (p * MvPolynomial.X r) = sqAlg p * MvPolynomial.X r ^ 2 :=
          (sqAlg.map_mul p (MvPolynomial.X r)).trans
            (congrArg (sqAlg p * ·) (MvPolynomial.aeval_X _ r))
        exact h1.trans ((congrArg₂ (· * ·) ih h2).trans h3.symm)
    have hsq_mon : ∀ (e : Fin 6 →₀ ℕ) (q : ℚ),
        sqAlg (MvPolynomial.monomial e q) = MvPolynomial.monomial ((2 : ℕ) • e) q := by
      intro e q
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.monomial_eq]
      simp only [sqAlg, MvPolynomial.aeval_C]
      congr 1
      have hsupp : ((2 : ℕ) • e).support = e.support := by
        ext r; simp [Finsupp.mem_support_iff]
      rw [Finsupp.prod, Finsupp.prod, hsupp, map_prod]
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [map_pow, MvPolynomial.aeval_X, ← pow_mul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        mul_comm 2]
    have hsq_coeff : ∀ (p : MvPolynomial (Fin 6) ℚ) (e : Fin 6 →₀ ℕ),
        MvPolynomial.coeff ((2 : ℕ) • e) (sqAlg p) = MvPolynomial.coeff e p := by
      intro p e
      induction p using MvPolynomial.induction_on' with
      | monomial e' q =>
        rw [hsq_mon]
        by_cases h : e' = e
        · subst h; simp [MvPolynomial.coeff_monomial]
        · have h2 : (2 : ℕ) • e' ≠ (2 : ℕ) • e := fun heq => h <| Finsupp.ext fun r => by
            have := Finsupp.ext_iff.mp heq r
            simp at this
            omega
          simp [MvPolynomial.coeff_monomial, h, h2]
      | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    constructor
    · intro p₁ p₂ hp
      have hsq : sqAlg p₁ = sqAlg p₂ :=
        (hcomp p₁).symm.trans
          ((congrArg (fun u : classifyingCohomology groupG torusG => symEquivG u.1) hp).trans
            (hcomp p₂))
      ext e
      rw [← hsq_coeff p₁ e, ← hsq_coeff p₂ e, hsq]
    · intro y
      let g : MvPolynomial (Fin 6) ℚ := symEquivG y.1
      let halfExp : (Fin 6 →₀ ℕ) → (Fin 6 →₀ ℕ) :=
        fun d => d.mapRange (fun n => n / 2) (Nat.zero_div 2)
      let p : MvPolynomial (Fin 6) ℚ :=
        ∑ d ∈ g.support, MvPolynomial.monomial (halfExp d) (MvPolynomial.coeff d g)
      have hp_eq : sqAlg p = g := by
        have heven : ∀ d ∈ g.support, ∀ r : Fin 6, Even (d r) :=
          (mem_classifyingG_iff y.1).mp y.2
        rw [map_sum]
        have hsum : (∑ d ∈ g.support,
            sqAlg (MvPolynomial.monomial (halfExp d) (MvPolynomial.coeff d g))) =
            ∑ d ∈ g.support, MvPolynomial.monomial d (MvPolynomial.coeff d g) := by
          refine Finset.sum_congr rfl fun d hd => ?_
          rw [hsq_mon]
          have h2d : (2 : ℕ) • halfExp d = d := Finsupp.ext fun r => by
            rcases heven d hd r with ⟨k, hk⟩
            change 2 * (d r / 2) = d r
            omega
          rw [h2d]
        rw [hsum]
        exact MvPolynomial.support_sum_monomial_coeff g
      have hsub : ((MvPolynomial.aeval (R := ℚ) genG p : classifyingCohomology groupG torusG) :
          SymmetricAlgebra ℚ (charSpace torusG)) = y.1 :=
        symEquivG.injective ((hcomp p).trans hp_eq)
      exact ⟨p, Subtype.ext hsub⟩

/-- Since `K = T_K` is commutative, every element of `Sym_ℚ(charSpace K)` is Weyl-invariant. -/
private lemma classifyingK_eq_top : classifyingCohomology groupK groupK = ⊤ := by
  rw [eq_top_iff]
  intro a _ g hgK hg
  have hconj : conjTorus groupK g hg = ContinuousMonoidHom.id ↥groupK := by
    apply ContinuousMonoidHom.ext
    intro t
    apply Subtype.ext
    change g * t.1 * g⁻¹ = t.1
    rw [isComm_K g hgK t.1 t.2, mul_assoc, mul_inv_cancel, mul_one]
  have hpre : precompCharLattice (conjTorus groupK g hg) = AddMonoidHom.id _ := by
    rw [hconj]
    ext χ t
    rfl
  have hbc : (precompCharLattice (conjTorus groupK g hg)).toIntLinearMap.baseChange ℚ =
      LinearMap.id := by
    rw [hpre]
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul q χ => rfl
    | add x y ihx ihy => simp [map_add, ihx, ihy]
  have hhom : conjTorusCohomology groupK g hg = AlgHom.id ℚ _ := by
    apply SymmetricAlgebra.algHom_ext
    ext v
    simp [conjTorusCohomology, symMap, hbc]
  exact AlgHom.congr_fun hhom a

/-- The `ℚ`-algebra isomorphism `classifyingCohomology K K ≃ₐ[ℚ] MvPolynomial (Fin 3) ℚ`. -/
private def bkEquiv :
    classifyingCohomology groupK groupK ≃ₐ[ℚ] MvPolynomial (Fin 3) ℚ :=
  (Subalgebra.equivOfEq _ _ classifyingK_eq_top).trans
    (Subalgebra.topEquiv.trans symEquivK)

private lemma bkEquiv_apply (y : classifyingCohomology groupK groupK) :
    bkEquiv y = symEquivK y.1 := rfl

/-- The six restricted quadrics `f_0, …, f_5` in `ℚ[Y_0, Y_1, Y_2]`. -/
private noncomputable def quadF : Fin 6 → MvPolynomial (Fin 3) ℚ :=
  ![MvPolynomial.X 0 ^ 2,
    MvPolynomial.X 1 ^ 2,
    MvPolynomial.X 2 ^ 2,
    (MvPolynomial.X 0 + MvPolynomial.X 1) ^ 2,
    (MvPolynomial.X 0 + MvPolynomial.X 2) ^ 2,
    (MvPolynomial.X 1 + MvPolynomial.X 2) ^ 2]

/-- Linear forms `L_r ∈ ℚ[Y_0, Y_1, Y_2]` giving the restriction of `X_r ∈ H²(BT_G; ℚ)`. -/
private noncomputable def linF : Fin 6 → MvPolynomial (Fin 3) ℚ :=
  ![MvPolynomial.X 0,
    MvPolynomial.X 1,
    MvPolynomial.X 2,
    MvPolynomial.X 0 + MvPolynomial.X 1,
    MvPolynomial.X 0 + MvPolynomial.X 2,
    MvPolynomial.X 1 + MvPolynomial.X 2]

private lemma symEquivK_restrict (a : SymmetricAlgebra ℚ (charSpace torusG)) :
    symEquivK (restrictTorusCohomology hTK_le a) =
      MvPolynomial.aeval linF (symEquivG a) := by
  have hhom : symEquivK.toAlgHom.comp (restrictTorusCohomology hTK_le) =
      (MvPolynomial.aeval linF).comp symEquivG.toAlgHom := by
    apply SymmetricAlgebra.algHom_ext
    let hbasis := (Pi.basisFun ℚ (Fin 6)).map (tensorCharEquiv 6 charEquivG).symm
    refine hbasis.ext fun r => ?_
    have hbr : hbasis r = (1 : ℚ) ⊗ₜ[ℤ] charEquivG (Pi.single r (1 : ℤ)) := by
      simp only [hbasis, Module.Basis.map_apply, Pi.basisFun_apply]
      exact tensorCharEquiv_symm_single 6 charEquivG r
    change symEquivK (restrictTorusCohomology hTK_le
        (SymmetricAlgebra.ι ℚ (charSpace torusG) (hbasis r))) =
      MvPolynomial.aeval linF
        (symEquivG (SymmetricAlgebra.ι ℚ (charSpace torusG) (hbasis r)))
    rw [hbr]
    let w : Fin 6 → Fin 3 → ℤ :=
      ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 0], ![1, 0, 1], ![0, 1, 1]]
    have hchar : precompCharLattice ⟨Subgroup.inclusion hTK_le, continuous_inclusion hTK_le⟩
        (charEquivG (Pi.single r (1 : ℤ))) = charEquivK (w r) := by
      apply ContinuousMonoidHom.ext
      intro t
      obtain ⟨z, rfl⟩ := torusKEquiv.surjective t
      have hincl : Subgroup.inclusion hTK_le (torusKEquiv z) = torusGEquiv (embedK z) :=
        Subtype.ext rfl
      have h1 : (Additive.toMul (charEquivG (Pi.single r (1 : ℤ))))
          (Subgroup.inclusion hTK_le (torusKEquiv z)) =
          (Additive.toMul (charEquivG (Pi.single r (1 : ℤ))))
            (torusGEquiv (embedK z)) :=
        congrArg _ hincl
      refine (h1.trans (charEquivG_apply (Pi.single r (1 : ℤ)) (embedK z))).trans
        (Eq.trans ?_ (charEquivK_apply (w r) z).symm)
      rw [Finset.prod_eq_single r]
      · simp only [Pi.single_eq_same, zpow_one, Fin.prod_univ_three]
        change (![z 0, z 1, z 2, z 0 * z 1, z 0 * z 2, z 1 * z 2] : Fin 6 → Circle) r =
          z 0 ^ w r 0 * z 1 ^ w r 1 * z 2 ^ w r 2
        fin_cases r <;> simp [w]
      · intro s _ hsr; simp [Pi.single_eq_of_ne hsr]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    have hres_ι : restrictTorusCohomology hTK_le
        (SymmetricAlgebra.ι ℚ (charSpace torusG)
          ((1 : ℚ) ⊗ₜ[ℤ] charEquivG (Pi.single r (1 : ℤ)))) =
        SymmetricAlgebra.ι ℚ (charSpace groupK)
          ((1 : ℚ) ⊗ₜ[ℤ] charEquivK (w r)) := by
      have h1 : restrictTorusCohomology hTK_le
          (SymmetricAlgebra.ι ℚ (charSpace torusG)
            ((1 : ℚ) ⊗ₜ[ℤ] charEquivG (Pi.single r (1 : ℤ)))) =
          SymmetricAlgebra.ι ℚ (charSpace groupK)
            ((1 : ℚ) ⊗ₜ[ℤ]
              precompCharLattice ⟨Subgroup.inclusion hTK_le, continuous_inclusion hTK_le⟩
                (charEquivG (Pi.single r (1 : ℤ)))) :=
        SymmetricAlgebra.lift_ι_apply _ _
      exact h1.trans (by rw [hchar])
    have hL : symEquivK (SymmetricAlgebra.ι ℚ (charSpace groupK)
        ((1 : ℚ) ⊗ₜ[ℤ] charEquivK (w r))) =
        ∑ j : Fin 3, (w r j : ℚ) • MvPolynomial.X j :=
      symCharEquiv_ι_linear 3 charEquivK (w r)
    have hR : symEquivG (SymmetricAlgebra.ι ℚ (charSpace torusG)
        ((1 : ℚ) ⊗ₜ[ℤ] charEquivG (Pi.single r (1 : ℤ)))) = MvPolynomial.X r :=
      symCharEquiv_ι_single 6 charEquivG r
    refine ((congrArg symEquivK hres_ι).trans hL).trans ?_
    refine Eq.trans ?_ (congrArg (MvPolynomial.aeval (R := ℚ) linF) hR).symm
    rw [MvPolynomial.aeval_X, Fin.sum_univ_three]
    fin_cases r <;> simp [w, linF]
  exact AlgHom.congr_fun hhom a

private noncomputable def resF (r : Fin 6) : classifyingCohomology groupK groupK :=
  ⟨restrictTorusCohomology hTK_le (genG r).1, by rw [classifyingK_eq_top]; trivial⟩

private lemma bkEquiv_resF (r : Fin 6) : bkEquiv (resF r) = quadF r := by
  rw [bkEquiv_apply, resF, symEquivK_restrict]
  simp only [genG, AlgEquiv.apply_symm_apply, map_pow, MvPolynomial.aeval_X]
  fin_cases r <;> rfl

/-! ## Section 4: Cartan cohomology dimensions (`dim A = 4`, `dim H^* ≥ 36`, `Module.Finite`) -/

/-- Transport of `CartanCohomology` and `classifyingImage` along a `ℚ`-algebra isomorphism. -/
private noncomputable def cartanModelEquiv {R S : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing S] [Algebra ℚ S] (φ : R ≃ₐ[ℚ] S) (m : ℕ) :
    CartanModel R m ≃ₗ[ℚ] CartanModel S m where
  toFun c T := φ (c T)
  invFun c T := φ.symm (c T)
  map_add' c₁ c₂ := funext fun T => map_add φ (c₁ T) (c₂ T)
  map_smul' q c := funext fun T => φ.toLinearEquiv.map_smul q (c T)
  left_inv c := funext fun T => φ.symm_apply_apply (c T)
  right_inv c := funext fun T => φ.apply_symm_apply (c T)

private lemma cartanModelEquiv_comm_diff {R S : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing S] [Algebra ℚ S] (φ : R ≃ₐ[ℚ] S) {m : ℕ} (f : Fin m → R) (c : CartanModel R m) :
    cartanModelEquiv φ m (cartanDiff R f c) = cartanDiff S (fun i => φ (f i))
      (cartanModelEquiv φ m c) := by
  funext T
  simp [cartanModelEquiv, cartanDiff, map_sum, map_mul]

private noncomputable def cartanCohomologyEquiv {R S : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing S] [Algebra ℚ S] (φ : R ≃ₐ[ℚ] S) {m : ℕ} (f : Fin m → R) :
    CartanCohomology R f ≃ₗ[ℚ] CartanCohomology S (fun i => φ (f i)) := by
  let E := cartanModelEquiv φ m
  let f' : Fin m → S := fun i => φ (f i)
  have hker : ∀ c, c ∈ LinearMap.ker (cartanDiff R f) ↔
      E c ∈ LinearMap.ker (cartanDiff S f') := by
    intro c
    simp only [LinearMap.mem_ker]
    have hcomm := cartanModelEquiv_comm_diff φ f c
    exact ⟨fun h => by rw [← hcomm, h, map_zero],
      fun h => E.injective ((hcomm.trans h).trans (map_zero E).symm)⟩
  let kerE : ↥(LinearMap.ker (cartanDiff R f)) ≃ₗ[ℚ]
      ↥(LinearMap.ker (cartanDiff S f')) :=
    { toFun := fun x => ⟨E x.1, (hker x.1).mp x.2⟩
      invFun := fun y =>
        ⟨E.symm y.1, (hker (E.symm y.1)).mpr (by rw [E.apply_symm_apply]; exact y.2)⟩
      map_add' := fun x₁ x₂ => Subtype.ext (map_add E x₁.1 x₂.1)
      map_smul' := fun q x => Subtype.ext (map_smul E q x.1)
      left_inv := fun x => Subtype.ext (E.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (E.apply_symm_apply y.1) }
  refine Submodule.Quotient.equiv _ _ kerE ?_
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases (show x.1 ∈ LinearMap.range (cartanDiff R f) from hx) with ⟨c, hc⟩
    exact ⟨E c, (cartanModelEquiv_comm_diff φ f c).symm.trans (congrArg E hc)⟩
  · intro hy
    rcases (show y.1 ∈ LinearMap.range (cartanDiff S f') from hy) with ⟨c', hc'⟩
    have hy' : E.symm y.1 ∈ LinearMap.ker (cartanDiff R f) :=
      (hker (E.symm y.1)).mpr (by rw [E.apply_symm_apply]; exact y.2)
    refine ⟨⟨E.symm y.1, hy'⟩, ?_, Subtype.ext (E.apply_symm_apply y.1)⟩
    refine (show E.symm y.1 ∈ LinearMap.range (cartanDiff R f) from ⟨E.symm c', ?_⟩)
    apply E.injective
    rw [cartanModelEquiv_comm_diff, E.apply_symm_apply, E.apply_symm_apply]
    exact hc'

private lemma baseInclusion_mem_ker {A : Type*} [CommRing A] [Algebra ℚ A] {m : ℕ}
    (g : Fin m → A) (a : A) :
    baseInclusion A m a ∈ LinearMap.ker (cartanDiff A g) := by
  rw [LinearMap.mem_ker]
  funext T
  simp only [cartanDiff, baseInclusion, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.single_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Pi.single_eq_of_ne (Finset.insert_ne_empty i T), mul_zero]

private lemma finrank_classifyingImage_congr {R S : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing S] [Algebra ℚ S] (φ : R ≃ₐ[ℚ] S) {m : ℕ} (f : Fin m → R) :
    Module.finrank ℚ (classifyingImage R f) =
      Module.finrank ℚ (classifyingImage S (fun i => φ (f i))) := by
  let e := cartanCohomologyEquiv φ f
  let f' : Fin m → S := fun i => φ (f i)
  let qR := Submodule.mkQ
    ((LinearMap.range (cartanDiff R f)).submoduleOf (LinearMap.ker (cartanDiff R f)))
  let qS := Submodule.mkQ
    ((LinearMap.range (cartanDiff S f')).submoduleOf (LinearMap.ker (cartanDiff S f')))
  have hfwd : ∀ u ∈ classifyingImage R f, e u ∈ classifyingImage S f' := by
    rintro _ ⟨x, hx, rfl⟩
    rcases (show x.1 ∈ LinearMap.range (baseInclusion R m) from hx) with ⟨r, hr⟩
    let y0 : LinearMap.ker (cartanDiff S f') :=
      ⟨baseInclusion S m (φ r), baseInclusion_mem_ker f' (φ r)⟩
    refine ⟨y0, (show y0.1 ∈ LinearMap.range (baseInclusion S m) from ⟨φ r, rfl⟩), ?_⟩
    have hbase : cartanModelEquiv φ m x.1 = y0.1 := by
      rw [← hr]; funext T
      by_cases hT : T = ∅
      · subst hT; simp [y0, cartanModelEquiv, baseInclusion]
      · simp [y0, cartanModelEquiv, baseInclusion, Pi.single_eq_of_ne hT]
    have heu : e (qR x) = qS ⟨cartanModelEquiv φ m x.1,
        by rw [hbase]; exact y0.2⟩ := rfl
    exact (congrArg qS (Subtype.ext hbase.symm)).trans heu.symm
  let ψ : classifyingImage R f →ₗ[ℚ] classifyingImage S f' :=
    { toFun := fun u => ⟨e u.1, hfwd u.1 u.2⟩
      map_add' := fun a b => Subtype.ext (map_add e a.1 b.1)
      map_smul' := fun q a => Subtype.ext (map_smul e q a.1) }
  have hbij : Function.Bijective ψ := by
    refine ⟨fun a b h => Subtype.ext (e.injective (congrArg Subtype.val h)), ?_⟩
    rintro ⟨_, ⟨y, hy, rfl⟩⟩
    rcases (show y.1 ∈ LinearMap.range (baseInclusion S m) from hy) with ⟨s, hs⟩
    let x0 : LinearMap.ker (cartanDiff R f) :=
      ⟨baseInclusion R m (φ.symm s), baseInclusion_mem_ker f (φ.symm s)⟩
    have hx0 : qR x0 ∈ classifyingImage R f :=
      ⟨x0, (show x0.1 ∈ LinearMap.range (baseInclusion R m) from ⟨φ.symm s, rfl⟩), rfl⟩
    refine ⟨⟨qR x0, hx0⟩, Subtype.ext ?_⟩
    have hbase : cartanModelEquiv φ m x0.1 = y.1 := by
      rw [← hs]; funext T
      by_cases hT : T = ∅
      · subst hT; simp [x0, cartanModelEquiv, baseInclusion]
      · simp [x0, cartanModelEquiv, baseInclusion, Pi.single_eq_of_ne hT]
    have heu : e (qR x0) = qS ⟨cartanModelEquiv φ m x0.1,
        by rw [hbase]; exact y.2⟩ := rfl
    exact heu.trans (congrArg qS (Subtype.ext hbase))
  exact (LinearEquiv.ofBijective ψ hbij).finrank_eq

/-- Ideal `I = Ideal.span (Set.range quadF)` in `R₃ = MvPolynomial (Fin 3) ℚ` consists of
all polynomials with zero constant and linear terms. -/
private abbrev R3 : Type := MvPolynomial (Fin 3) ℚ

private def quadIdeal : Ideal R3 := Ideal.span (Set.range quadF)

private lemma quadF_isHomogeneous (i : Fin 6) : (quadF i).IsHomogeneous 2 := by
  have hX : ∀ j : Fin 3, (MvPolynomial.X j : R3).IsHomogeneous 1 := MvPolynomial.isHomogeneous_X ℚ
  fin_cases i
  · simpa [quadF, sq] using (hX 0).mul (hX 0)
  · simpa [quadF, sq] using (hX 1).mul (hX 1)
  · simpa [quadF, sq] using (hX 2).mul (hX 2)
  · simpa [quadF, sq] using ((hX 0).add (hX 1)).mul ((hX 0).add (hX 1))
  · simpa [quadF, sq] using ((hX 0).add (hX 2)).mul ((hX 0).add (hX 2))
  · simpa [quadF, sq] using ((hX 1).add (hX 2)).mul ((hX 1).add (hX 2))

private lemma mul_X_mem_quadIdeal (j₁ j₂ : Fin 3) :
    (MvPolynomial.X j₁ * MvPolynomial.X j₂ : R3) ∈ quadIdeal := by
  have hmem : ∀ i : Fin 6, quadF i ∈ quadIdeal := fun i => Ideal.subset_span ⟨i, rfl⟩
  have h00 : (MvPolynomial.X 0 ^ 2 : R3) ∈ quadIdeal := hmem 0
  have h11 : (MvPolynomial.X 1 ^ 2 : R3) ∈ quadIdeal := hmem 1
  have h22 : (MvPolynomial.X 2 ^ 2 : R3) ∈ quadIdeal := hmem 2
  have h01 : (MvPolynomial.X 0 * MvPolynomial.X 1 : R3) ∈ quadIdeal := by
    have hsub := quadIdeal.sub_mem (quadIdeal.sub_mem (hmem 3) h00) h11
    have h2 : (quadF 3 - MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 : R3) =
        2 * (MvPolynomial.X 0 * MvPolynomial.X 1) := by
      change ((MvPolynomial.X 0 + MvPolynomial.X 1) ^ 2 -
        MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 : R3) = _; ring
    have heq : (MvPolynomial.X 0 * MvPolynomial.X 1 : R3) =
        MvPolynomial.C (1 / 2 : ℚ) * (quadF 3 - MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2) := by
      rw [h2, ← mul_assoc]
      have hc : (MvPolynomial.C (1 / 2 : ℚ) * 2 : R3) = 1 := by
        rw [show (2 : R3) = MvPolynomial.C (2 : ℚ) from map_ofNat MvPolynomial.C 2,
          ← map_mul]; norm_num
      rw [hc, one_mul]
    rw [heq]; exact quadIdeal.mul_mem_left _ hsub
  have h02 : (MvPolynomial.X 0 * MvPolynomial.X 2 : R3) ∈ quadIdeal := by
    have hsub := quadIdeal.sub_mem (quadIdeal.sub_mem (hmem 4) h00) h22
    have h2 : (quadF 4 - MvPolynomial.X 0 ^ 2 - MvPolynomial.X 2 ^ 2 : R3) =
        2 * (MvPolynomial.X 0 * MvPolynomial.X 2) := by
      change ((MvPolynomial.X 0 + MvPolynomial.X 2) ^ 2 -
        MvPolynomial.X 0 ^ 2 - MvPolynomial.X 2 ^ 2 : R3) = _; ring
    have heq : (MvPolynomial.X 0 * MvPolynomial.X 2 : R3) =
        MvPolynomial.C (1 / 2 : ℚ) * (quadF 4 - MvPolynomial.X 0 ^ 2 - MvPolynomial.X 2 ^ 2) := by
      rw [h2, ← mul_assoc]
      have hc : (MvPolynomial.C (1 / 2 : ℚ) * 2 : R3) = 1 := by
        rw [show (2 : R3) = MvPolynomial.C (2 : ℚ) from map_ofNat MvPolynomial.C 2,
          ← map_mul]; norm_num
      rw [hc, one_mul]
    rw [heq]; exact quadIdeal.mul_mem_left _ hsub
  have h12 : (MvPolynomial.X 1 * MvPolynomial.X 2 : R3) ∈ quadIdeal := by
    have hsub := quadIdeal.sub_mem (quadIdeal.sub_mem (hmem 5) h11) h22
    have h2 : (quadF 5 - MvPolynomial.X 1 ^ 2 - MvPolynomial.X 2 ^ 2 : R3) =
        2 * (MvPolynomial.X 1 * MvPolynomial.X 2) := by
      change ((MvPolynomial.X 1 + MvPolynomial.X 2) ^ 2 -
        MvPolynomial.X 1 ^ 2 - MvPolynomial.X 2 ^ 2 : R3) = _; ring
    have heq : (MvPolynomial.X 1 * MvPolynomial.X 2 : R3) =
        MvPolynomial.C (1 / 2 : ℚ) * (quadF 5 - MvPolynomial.X 1 ^ 2 - MvPolynomial.X 2 ^ 2) := by
      rw [h2, ← mul_assoc]
      have hc : (MvPolynomial.C (1 / 2 : ℚ) * 2 : R3) = 1 := by
        rw [show (2 : R3) = MvPolynomial.C (2 : ℚ) from map_ofNat MvPolynomial.C 2,
          ← map_mul]; norm_num
      rw [hc, one_mul]
    rw [heq]; exact quadIdeal.mul_mem_left _ hsub
  fin_cases j₁ <;> fin_cases j₂
  · change (MvPolynomial.X 0 * MvPolynomial.X 0 : R3) ∈ quadIdeal; simpa [sq] using h00
  · exact h01
  · exact h02
  · change (MvPolynomial.X 1 * MvPolynomial.X 0 : R3) ∈ quadIdeal; rwa [mul_comm]
  · change (MvPolynomial.X 1 * MvPolynomial.X 1 : R3) ∈ quadIdeal; simpa [sq] using h11
  · exact h12
  · change (MvPolynomial.X 2 * MvPolynomial.X 0 : R3) ∈ quadIdeal; rwa [mul_comm]
  · change (MvPolynomial.X 2 * MvPolynomial.X 1 : R3) ∈ quadIdeal; rwa [mul_comm]
  · change (MvPolynomial.X 2 * MvPolynomial.X 2 : R3) ∈ quadIdeal; simpa [sq] using h22

private lemma monomial_mem_quadIdeal {d : Fin 3 →₀ ℕ} (hd : 2 ≤ d.sum (fun _ n => n)) (q : ℚ) :
    (MvPolynomial.monomial d q : R3) ∈ quadIdeal := by
  have hsum : d 0 + d 1 + d 2 = d.sum (fun _ n => n) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three]
  obtain ⟨j₁, j₂, hle⟩ : ∃ j₁ j₂ : Fin 3,
      Finsupp.single j₁ 1 + Finsupp.single j₂ 1 ≤ d := by
    by_cases h0 : 2 ≤ d 0
    · refine ⟨0, 0, fun k => ?_⟩; fin_cases k <;> (simp; try omega)
    · by_cases h1 : 2 ≤ d 1
      · refine ⟨1, 1, fun k => ?_⟩; fin_cases k <;> (simp; try omega)
      · by_cases h2 : 2 ≤ d 2
        · refine ⟨2, 2, fun k => ?_⟩; fin_cases k <;> (simp; try omega)
        · by_cases h01 : 1 ≤ d 0 ∧ 1 ≤ d 1
          · refine ⟨0, 1, fun k => ?_⟩; fin_cases k <;> (simp; try omega)
          · by_cases h02 : 1 ≤ d 0 ∧ 1 ≤ d 2
            · refine ⟨0, 2, fun k => ?_⟩; fin_cases k <;> (simp; try omega)
            · refine ⟨1, 2, fun k => ?_⟩; fin_cases k <;> (simp; try omega)
  let e : Fin 3 →₀ ℕ := d - (Finsupp.single j₁ 1 + Finsupp.single j₂ 1)
  have hde : d = e + (Finsupp.single j₁ 1 + Finsupp.single j₂ 1) :=
    (tsub_add_cancel_of_le hle).symm
  have hfact : (MvPolynomial.monomial d q : R3) =
      MvPolynomial.monomial e q * (MvPolynomial.X j₁ * MvPolynomial.X j₂) := by
    simp only [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one, hde]
  rw [hfact]
  exact quadIdeal.mul_mem_left _ (mul_X_mem_quadIdeal j₁ j₂)

/-- Every polynomial in `quadIdeal` has vanishing degree-`0` and degree-`1` coefficients. -/
private lemma coeff_eq_zero_of_mem_quadIdeal {p : R3} (hp : p ∈ quadIdeal) :
    ∀ {d : Fin 3 →₀ ℕ}, d.sum (fun _ n => n) < 2 → MvPolynomial.coeff d p = 0 := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩
    intro d hd
    by_contra hne
    have hdeg := quadF_isHomogeneous i hne
    have hsum : d.sum (fun _ n => n) = 2 := by
      simpa [Finsupp.weight_apply, Finsupp.sum] using hdeg
    omega
  | zero => intro _ _; simp
  | add a b _ _ ha hb => intro _ hd; simp [ha hd, hb hd]
  | smul r a _ ha =>
    intro d hd
    change MvPolynomial.coeff d (r * a) = 0
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun uv huv => ?_
    have huv' : uv.1 + uv.2 = d := by simpa using huv
    have h2 : uv.2.sum (fun _ n => n) < 2 := by
      have hadd : (uv.1 + uv.2).sum (fun _ n => n) =
          uv.1.sum (fun _ n => n) + uv.2.sum (fun _ n => n) :=
        Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
      rw [huv'] at hadd
      omega
    rw [ha h2, mul_zero]

/-- Decomposition of any `p ∈ R3` as `q_0 + q_1 Y_0 + q_2 Y_1 + q_3 Y_2 + m`
with `m ∈ quadIdeal`. -/
private def basisFour : Fin 4 → R3 :=
  ![1, MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2]

private lemma coeff_basisFour_sum (c : Fin 4 → ℚ) :
    MvPolynomial.coeff 0 (∑ j : Fin 4, c j • basisFour j) = c 0 ∧
      MvPolynomial.coeff (Finsupp.single 0 1) (∑ j : Fin 4, c j • basisFour j) = c 1 ∧
      MvPolynomial.coeff (Finsupp.single 1 1) (∑ j : Fin 4, c j • basisFour j) = c 2 ∧
      MvPolynomial.coeff (Finsupp.single 2 1) (∑ j : Fin 4, c j • basisFour j) = c 3 := by
  have h0ne : ∀ k : Fin 3, (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single k 1 := fun k h => by
    have := Finsupp.ext_iff.mp h k; simp at this
  have hsne : ∀ j k : Fin 3, j ≠ k →
      (Finsupp.single j 1 : Fin 3 →₀ ℕ) ≠ Finsupp.single k 1 := fun j k hjk h => by
    have h1 := Finsupp.ext_iff.mp h j
    rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hjk] at h1
    exact one_ne_zero h1
  have hcX : ∀ (j : Fin 3) (d : Fin 3 →₀ ℕ),
      MvPolynomial.coeff d (MvPolynomial.X j : R3) = if Finsupp.single j 1 = d then 1 else 0 :=
    fun j d => by rw [MvPolynomial.X, MvPolynomial.coeff_monomial]
  have h10 : (1 : Fin 3) ≠ 0 := fun h => by have := congrArg Fin.val h; omega
  have h20 : (2 : Fin 3) ≠ 0 := fun h => by have := congrArg Fin.val h; omega
  have h21 : (2 : Fin 3) ≠ 1 := fun h => by have := congrArg Fin.val h; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [basisFour, Fin.sum_univ_four, hcX, (h0ne 0).symm, (h0ne 1).symm, (h0ne 2).symm]
  · simp [basisFour, Fin.sum_univ_four, MvPolynomial.coeff_one, hcX, h0ne 0,
      hsne 1 0 h10, hsne 2 0 h20]
  · simp [basisFour, Fin.sum_univ_four, MvPolynomial.coeff_one, hcX, h0ne 1,
      hsne 0 1 h10.symm, hsne 2 1 h21]
  · simp [basisFour, Fin.sum_univ_four, MvPolynomial.coeff_one, hcX, h0ne 2,
      hsne 0 2 h20.symm, hsne 1 2 h21.symm]

private lemma decomp_mod_quadIdeal (p : R3) :
    ∃ (c : Fin 4 → ℚ) (m : R3), m ∈ quadIdeal ∧
      p = (∑ j : Fin 4, c j • basisFour j) + m := by
  let c : Fin 4 → ℚ :=
    ![MvPolynomial.coeff 0 p,
      MvPolynomial.coeff (Finsupp.single 0 1) p,
      MvPolynomial.coeff (Finsupp.single 1 1) p,
      MvPolynomial.coeff (Finsupp.single 2 1) p]
  refine ⟨c, p - ∑ j : Fin 4, c j • basisFour j, ?_, by abel⟩
  rcases coeff_basisFour_sum c with ⟨hb0, hb1, hb2, hb3⟩
  set q : R3 := p - ∑ j : Fin 4, c j • basisFour j
  have hq0 : MvPolynomial.coeff 0 q = 0 := by simp [q, hb0, c]
  have hq1 : ∀ k : Fin 3, MvPolynomial.coeff (Finsupp.single k 1) q = 0 := by
    intro k; fin_cases k <;> simp [q, hb1, hb2, hb3, c]
  rw [← MvPolynomial.support_sum_monomial_coeff q]
  refine quadIdeal.sum_mem fun d hd => ?_
  refine monomial_mem_quadIdeal ?_ _
  by_contra hlt
  have hsum : d 0 + d 1 + d 2 = d.sum (fun _ n => n) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three]
  have hne : MvPolynomial.coeff d q ≠ 0 := MvPolynomial.mem_support_iff.mp hd
  by_cases hd0 : d 0 + d 1 + d 2 = 0
  · have : d = 0 := Finsupp.ext fun k => by fin_cases k <;> simp <;> omega
    exact hne (this ▸ hq0)
  · by_cases hk0 : d 0 = 1
    · have : d = Finsupp.single 0 1 := Finsupp.ext fun k => by fin_cases k <;> simp <;> omega
      exact hne (this ▸ hq1 0)
    · by_cases hk1 : d 1 = 1
      · have : d = Finsupp.single 1 1 := Finsupp.ext fun k => by fin_cases k <;> simp <;> omega
        exact hne (this ▸ hq1 1)
      · have : d = Finsupp.single 2 1 := Finsupp.ext fun k => by fin_cases k <;> simp <;> omega
        exact hne (this ▸ hq1 2)

/-- Exact dimension `dim_ℚ (classifyingImage R3 quadF) = 4`. -/
private lemma finrank_classifyingImage_quadF :
    Module.finrank ℚ (classifyingImage R3 quadF) = 4 := by
  have hbase_ker : ∀ p : R3, baseInclusion R3 6 p ∈ LinearMap.ker (cartanDiff R3 quadF) := by
    intro p; rw [LinearMap.mem_ker]; funext T
    simp only [cartanDiff, baseInclusion, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.single_apply, Pi.zero_apply]
    exact Finset.sum_eq_zero fun i _ => by
      rw [Pi.single_eq_of_ne (Finset.insert_ne_empty i T), mul_zero]
  have hbase_range_iff : ∀ p : R3,
      baseInclusion R3 6 p ∈ LinearMap.range (cartanDiff R3 quadF) ↔ p ∈ quadIdeal := by
    intro p
    constructor
    · rintro ⟨c, hc⟩
      have h0 : (∑ i : Fin 6, quadF i * c {i}) = p := by
        simpa [cartanDiff, koszulSign, baseInclusion] using congrFun hc ∅
      rw [← h0]
      exact quadIdeal.sum_mem fun i _ =>
        quadIdeal.mul_mem_right (c {i}) (Ideal.subset_span ⟨i, rfl⟩)
    · intro hp
      have hex : ∃ g : Fin 6 → R3, p = ∑ i : Fin 6, g i * quadF i := by
        refine Submodule.span_induction (p := fun x _ => ∃ g : Fin 6 → R3,
          x = ∑ i : Fin 6, g i * quadF i) ?_ ⟨0, by simp⟩ ?_ ?_ hp
        · rintro _ ⟨i, rfl⟩
          refine ⟨Pi.single i 1, ?_⟩
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Pi.single_eq_of_ne hji]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · rintro _ _ _ _ ⟨g₁, rfl⟩ ⟨g₂, rfl⟩
          exact ⟨g₁ + g₂, by simp [add_mul, Finset.sum_add_distrib]⟩
        · rintro r _ _ ⟨g, rfl⟩
          exact ⟨fun i => r * g i, by simp [Finset.mul_sum, mul_assoc]⟩
      rcases hex with ⟨g, rfl⟩
      let c : CartanModel R3 6 := fun S =>
        ∑ i : Fin 6, if S = {i} then g i else 0
      refine ⟨c, ?_⟩
      funext T
      by_cases hT : T = ∅
      · subst hT
        change (∑ i ∈ Finset.univ.filter (· ∉ (∅ : Finset (Fin 6))),
          (koszulSign ∅ i : R3) * quadF i * c (insert i ∅)) = ∑ i : Fin 6, g i * quadF i
        simp only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true_of_mem,
          Finset.mem_univ, implies_true, insert_empty_eq, koszulSign, Finset.filter_empty,
          Finset.card_empty, pow_zero, Int.cast_one, one_mul, c]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i]
        · simp [mul_comm]
        · intro j _ hji
          have : ({i} : Finset (Fin 6)) ≠ {j} := by simp [hji.symm]
          simp [this]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · simp only [cartanDiff, LinearMap.coe_mk, AddHom.coe_mk, baseInclusion,
          LinearMap.single_apply, Pi.single_eq_of_ne hT, c]
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [Finset.mem_filter] at hi
        obtain ⟨t, ht⟩ := Finset.nonempty_iff_ne_empty.mpr hT
        have hcard : 2 ≤ (insert i T).card := by
          rw [Finset.card_insert_of_notMem hi.2]
          exact Nat.succ_le_succ (Finset.one_le_card.mpr ⟨t, ht⟩)
        have hsum0 : (∑ j : Fin 6, if insert i T = {j} then g j else 0) = 0 :=
          Finset.sum_eq_zero fun j _ => if_neg fun heq => by
            rw [heq, Finset.card_singleton] at hcard; omega
        rw [hsum0, mul_zero]
  let qK := Submodule.mkQ
    ((LinearMap.range (cartanDiff R3 quadF)).submoduleOf (LinearMap.ker (cartanDiff R3 quadF)))
  let mkA : R3 →ₗ[ℚ] classifyingImage R3 quadF :=
    { toFun := fun p =>
        ⟨qK ⟨baseInclusion R3 6 p, hbase_ker p⟩,
          ⟨⟨baseInclusion R3 6 p, hbase_ker p⟩, ⟨p, rfl⟩, rfl⟩⟩
      map_add' := fun p₁ p₂ => Subtype.ext (by
        change qK _ = qK _ + qK _
        rw [← map_add]; exact congrArg qK (Subtype.ext (map_add _ p₁ p₂)))
      map_smul' := fun q p => Subtype.ext (by
        change qK _ = q • qK _
        rw [← map_smul]; exact congrArg qK (Subtype.ext (map_smul _ q p))) }
  let v : Fin 4 → classifyingImage R3 quadF := fun j => mkA (basisFour j)
  have hli : LinearIndependent ℚ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum_zero : mkA (∑ j : Fin 4, c j • basisFour j) = 0 := by
      rw [map_sum]; simpa [v] using hc
    have hval0 : qK ⟨baseInclusion R3 6 (∑ j : Fin 4, c j • basisFour j), hbase_ker _⟩ = 0 :=
      congrArg Subtype.val hsum_zero
    have hmem : baseInclusion R3 6 (∑ j : Fin 4, c j • basisFour j) ∈
        LinearMap.range (cartanDiff R3 quadF) :=
      (Submodule.Quotient.mk_eq_zero
        ((LinearMap.range (cartanDiff R3 quadF)).submoduleOf
          (LinearMap.ker (cartanDiff R3 quadF)))).mp hval0
    have hval : (∑ j : Fin 4, c j • basisFour j) ∈ quadIdeal :=
      (hbase_range_iff _).mp hmem
    rcases coeff_basisFour_sum c with ⟨hb0, hb1, hb2, hb3⟩
    intro j
    fin_cases j
    · exact hb0.symm.trans (coeff_eq_zero_of_mem_quadIdeal hval (d := 0) (by simp))
    · exact hb1.symm.trans
        (coeff_eq_zero_of_mem_quadIdeal hval (d := Finsupp.single 0 1) (by simp))
    · exact hb2.symm.trans
        (coeff_eq_zero_of_mem_quadIdeal hval (d := Finsupp.single 1 1) (by simp))
    · exact hb3.symm.trans
        (coeff_eq_zero_of_mem_quadIdeal hval (d := Finsupp.single 2 1) (by simp))
  have hspan : Submodule.span ℚ (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨_, ⟨x, ⟨p, hx⟩, rfl⟩⟩ _
    rcases decomp_mod_quadIdeal p with ⟨c, m, hm, rfl⟩
    have hm0 : mkA m = 0 := Subtype.ext
      ((Submodule.Quotient.mk_eq_zero
        ((LinearMap.range (cartanDiff R3 quadF)).submoduleOf
          (LinearMap.ker (cartanDiff R3 quadF)))).mpr
        (show baseInclusion R3 6 m ∈ LinearMap.range (cartanDiff R3 quadF) from
          (hbase_range_iff m).mpr hm))
    have heq : (⟨Submodule.mkQ _ x, ⟨x, ⟨(∑ j, c j • basisFour j) + m, hx⟩, rfl⟩⟩ :
        classifyingImage R3 quadF) = ∑ j : Fin 4, c j • v j := by
      have hx' : x = ⟨baseInclusion R3 6 ((∑ j, c j • basisFour j) + m), hbase_ker _⟩ :=
        Subtype.ext hx.symm
      have h1 : (⟨Submodule.mkQ _ x, ⟨x, ⟨(∑ j, c j • basisFour j) + m, hx⟩, rfl⟩⟩ :
          classifyingImage R3 quadF) = mkA ((∑ j, c j • basisFour j) + m) :=
        Subtype.ext (congrArg qK hx')
      rw [h1, map_add, hm0, add_zero, map_sum]
      exact Finset.sum_congr rfl fun j _ => map_smul mkA (c j) (basisFour j)
    rw [heq]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  exact (Module.finrank_eq_card_basis (Module.Basis.mk hli hspan.ge)).trans (Fintype.card_fin 4)

/-- `cartanDiff R f` satisfies `δ ∘ δ = 0`. -/
private lemma cartanDiff_comp_self {m : ℕ} (f : Fin m → R3) (c : CartanModel R3 m) :
    cartanDiff R3 f (cartanDiff R3 f c) = 0 := by
  funext U
  simp only [cartanDiff, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, Finset.mul_sum]
  let pairs : Finset (Fin m × Fin m) :=
    (Finset.univ.filter (· ∉ U)).biUnion fun i =>
      (Finset.univ.filter (· ∉ insert i U)).image fun j => (i, j)
  have hsum : (∑ i ∈ Finset.univ.filter (· ∉ U),
      ∑ j ∈ Finset.univ.filter (· ∉ insert i U),
        (koszulSign U i : R3) * f i *
          ((koszulSign (insert i U) j : R3) * f j * c (insert j (insert i U)))) =
      ∑ p ∈ pairs,
        (koszulSign U p.1 : R3) * (koszulSign (insert p.1 U) p.2 : R3) *
          (f p.1 * f p.2) * c (insert p.2 (insert p.1 U)) := by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
      refine Finset.sum_congr rfl fun j _ => by ring
    · intro i₁ _ i₂ _ hne s hs₁ hs₂ p hp
      exfalso
      rcases Finset.mem_image.mp (hs₁ hp) with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp (hs₂ hp) with ⟨j₂, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  rw [hsum]
  refine Finset.sum_involution (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
  · intro ⟨i, j⟩ hp
    simp only [pairs, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_insert, not_or] at hp
    rcases hp with ⟨i', hi', j', ⟨hji, hjU⟩, heq⟩
    have hi_eq : i = i' := (Prod.mk.inj heq).1.symm
    have hj_eq : j = j' := (Prod.mk.inj heq).2.symm
    subst hi_eq; subst hj_eq
    have hins : insert j (insert i U) = insert i (insert j U) := Finset.insert_comm j i U
    have hsign : (koszulSign U i : R3) * (koszulSign (insert i U) j : R3) +
        (koszulSign U j : R3) * (koszulSign (insert j U) i : R3) = 0 := by
      rcases lt_or_gt_of_ne (Ne.symm hji) with hij | hji'
      · have hfilt1 : (insert i U).filter (· < j) = insert i (U.filter (· < j)) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hk, hkj⟩; exact Or.inl rfl; exact Or.inr ⟨hk, hkj⟩
          · rintro (rfl | ⟨hk, hkj⟩); exact ⟨Or.inl rfl, hij⟩; exact ⟨Or.inr hk, hkj⟩
        have hfilt2 : (insert j U).filter (· < i) = U.filter (· < i) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hk, hki⟩; exact absurd (lt_trans hij hki) (lt_irrefl i); exact ⟨hk, hki⟩
          · rintro ⟨hk, hki⟩; exact ⟨Or.inr hk, hki⟩
        have hcard1 : ((insert i U).filter (· < j)).card = (U.filter (· < j)).card + 1 := by
          rw [hfilt1, Finset.card_insert_of_notMem (fun h => hi' (Finset.mem_filter.mp h).1)]
        simp only [koszulSign, hcard1, hfilt2, pow_succ, Int.cast_mul, Int.cast_neg, Int.cast_one]
        ring
      · have hfilt1 : (insert j U).filter (· < i) = insert j (U.filter (· < i)) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hk, hki⟩; exact Or.inl rfl; exact Or.inr ⟨hk, hki⟩
          · rintro (rfl | ⟨hk, hki⟩); exact ⟨Or.inl rfl, hji'⟩; exact ⟨Or.inr hk, hki⟩
        have hfilt2 : (insert i U).filter (· < j) = U.filter (· < j) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hk, hkj⟩; exact absurd (lt_trans hji' hkj) (lt_irrefl j); exact ⟨hk, hkj⟩
          · rintro ⟨hk, hkj⟩; exact ⟨Or.inr hk, hkj⟩
        have hcard1 : ((insert j U).filter (· < i)).card = (U.filter (· < i)).card + 1 := by
          rw [hfilt1, Finset.card_insert_of_notMem (fun h => hjU (Finset.mem_filter.mp h).1)]
        simp only [koszulSign, hcard1, hfilt2, pow_succ, Int.cast_mul, Int.cast_neg, Int.cast_one]
        ring
    rw [hins]
    calc
      (koszulSign U i : R3) * (koszulSign (insert i U) j : R3) * (f i * f j) *
            c (insert i (insert j U)) +
          (koszulSign U j : R3) * (koszulSign (insert j U) i : R3) * (f j * f i) *
            c (insert i (insert j U))
        = ((koszulSign U i : R3) * (koszulSign (insert i U) j : R3) +
            (koszulSign U j : R3) * (koszulSign (insert j U) i : R3)) *
            (f i * f j) * c (insert i (insert j U)) := by ring
      _ = 0 := by rw [hsign, zero_mul, zero_mul]
  · intro ⟨i, j⟩ hp _
    simp only [pairs, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_insert, not_or] at hp
    rcases hp with ⟨i', _, j', ⟨hji, _⟩, heq⟩
    have hi_eq : i = i' := (Prod.mk.inj heq).1.symm
    have hj_eq : j = j' := (Prod.mk.inj heq).2.symm
    subst hi_eq; subst hj_eq
    exact fun h => hji (Prod.mk.inj h).1
  · intro ⟨i, j⟩ hp
    simp only [pairs, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_insert, not_or] at hp ⊢
    rcases hp with ⟨i', hiU, j', ⟨hji, hjU⟩, heq⟩
    have hi_eq : i = i' := (Prod.mk.inj heq).1.symm
    have hj_eq : j = j' := (Prod.mk.inj heq).2.symm
    subst hi_eq; subst hj_eq
    exact ⟨j, hjU, i, ⟨Ne.symm hji, hiU⟩, rfl⟩
  · intro ⟨_, _⟩ _; rfl

/-- Koszul contracting homotopy `h_i` showing `quadF i • z ∈ range δ` for every `z ∈ ker δ`. -/
private def koszulHomotopy (i : Fin 6) (c : CartanModel R3 6) : CartanModel R3 6 :=
  fun S => if i ∈ S then (koszulSign (S.erase i) i : R3) * c (S.erase i) else 0

private lemma cartanDiff_koszulHomotopy (i : Fin 6) (c : CartanModel R3 6) :
    cartanDiff R3 quadF (koszulHomotopy i c) + koszulHomotopy i (cartanDiff R3 quadF c) =
      quadF i • c := by
  funext T
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cartanDiff, LinearMap.coe_mk,
    AddHom.coe_mk, koszulHomotopy]
  have hsign_sq : ∀ S : Finset (Fin 6), (koszulSign S i : R3) * (koszulSign S i : R3) = 1 := by
    intro S
    simp only [koszulSign, ← Int.cast_mul, ← pow_add, ← two_mul, pow_mul]
    norm_num
  by_cases hiT : i ∈ T
  · rw [if_pos hiT]
    have hsplit : ∀ j ∈ Finset.univ.filter (· ∉ T), i ∈ insert j T :=
      fun j _ => Finset.mem_insert_of_mem hiT
    have h1 : (∑ j ∈ Finset.univ.filter (· ∉ T),
        (koszulSign T j : R3) * quadF j *
          (if i ∈ insert j T then
            (koszulSign ((insert j T).erase i) i : R3) * c ((insert j T).erase i) else 0)) =
        ∑ j ∈ Finset.univ.filter (· ∉ T),
          (koszulSign T j : R3) * (koszulSign ((insert j T).erase i) i : R3) *
            quadF j * c (insert j (T.erase i)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [if_pos (hsplit j hj)]
      have hji : j ≠ i := fun h => (Finset.mem_filter.mp hj).2 (h ▸ hiT)
      have her : (insert j T).erase i = insert j (T.erase i) := by
        ext k; simp only [Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hki, rfl | hkT⟩; exact Or.inl rfl; exact Or.inr ⟨hki, hkT⟩
        · rintro (rfl | ⟨hki, hkT⟩); exact ⟨hji, Or.inl rfl⟩; exact ⟨hki, Or.inr hkT⟩
      rw [her]; ring
    rw [h1]
    have hfilt : Finset.univ.filter (· ∉ T.erase i) =
        insert i (Finset.univ.filter (· ∉ T)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        Finset.mem_insert]
      tauto
    rw [hfilt, Finset.sum_insert (by simp [hiT]), Finset.insert_erase hiT, mul_add]
    have hlead : (koszulSign (T.erase i) i : R3) *
        ((koszulSign (T.erase i) i : R3) * quadF i * c T) = quadF i * c T := by
      calc
        _ = ((koszulSign (T.erase i) i : R3) * (koszulSign (T.erase i) i : R3)) *
            (quadF i * c T) := by ring
        _ = quadF i * c T := by rw [hsign_sq, one_mul]
    rw [hlead, Finset.mul_sum]
    have hcancel : (∑ j ∈ Finset.univ.filter (· ∉ T),
        (koszulSign T j : R3) * (koszulSign ((insert j T).erase i) i : R3) *
          quadF j * c (insert j (T.erase i))) +
        (∑ j ∈ Finset.univ.filter (· ∉ T),
          (koszulSign (T.erase i) i : R3) *
            ((koszulSign (T.erase i) j : R3) * quadF j * c (insert j (T.erase i)))) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjT : j ∉ T := (Finset.mem_filter.mp hj).2
      have hji : j ≠ i := fun h => hjT (h ▸ hiT)
      have her : (insert j T).erase i = insert j (T.erase i) := by
        ext k; simp only [Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hki, rfl | hkT⟩; exact Or.inl rfl; exact Or.inr ⟨hki, hkT⟩
        · rintro (rfl | ⟨hki, hkT⟩); exact ⟨hji, Or.inl rfl⟩; exact ⟨hki, Or.inr hkT⟩
      rw [her]
      have hs : (koszulSign T j : R3) * (koszulSign (insert j (T.erase i)) i : R3) +
          (koszulSign (T.erase i) i : R3) * (koszulSign (T.erase i) j : R3) = 0 := by
        rcases lt_or_gt_of_ne hji with hlt | hgt
        · have hf1 : T.filter (· < j) = (T.erase i).filter (· < j) := by
            ext k; simp only [Finset.mem_filter, Finset.mem_erase]
            exact ⟨fun ⟨hk, hkj⟩ => ⟨⟨fun hki => absurd (hki ▸ hkj) (not_lt.mpr hlt.le), hk⟩, hkj⟩,
              fun ⟨⟨_, hk⟩, hkj⟩ => ⟨hk, hkj⟩⟩
          have hf2 : (insert j (T.erase i)).filter (· < i) =
              insert j ((T.erase i).filter (· < i)) := by
            ext k; simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hk, hki⟩; exact Or.inl rfl; exact Or.inr ⟨hk, hki⟩
            · rintro (rfl | ⟨hk, hki⟩); exact ⟨Or.inl rfl, hlt⟩; exact ⟨Or.inr hk, hki⟩
          have hc2 : ((insert j (T.erase i)).filter (· < i)).card =
              ((T.erase i).filter (· < i)).card + 1 := by
            rw [hf2, Finset.card_insert_of_notMem (by simp [hjT])]
          simp only [koszulSign, hf1, hc2, pow_succ, Int.cast_mul, Int.cast_neg, Int.cast_one]
          ring
        · have hf1 : T.filter (· < j) = insert i ((T.erase i).filter (· < j)) := by
            ext k; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro ⟨hk, hkj⟩
              by_cases hki : k = i
              · exact Or.inl hki
              · exact Or.inr ⟨⟨hki, hk⟩, hkj⟩
            · rintro (rfl | ⟨⟨_, hk⟩, hkj⟩)
              · exact ⟨hiT, hgt⟩
              · exact ⟨hk, hkj⟩
          have hc1 : (T.filter (· < j)).card = ((T.erase i).filter (· < j)).card + 1 := by
            rw [hf1, Finset.card_insert_of_notMem (by simp)]
          have hf2 : (insert j (T.erase i)).filter (· < i) = (T.erase i).filter (· < i) := by
            ext k; simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hk, hki⟩; exact absurd (lt_trans hgt hki) (lt_irrefl i)
              exact ⟨hk, hki⟩
            · rintro ⟨hk, hki⟩; exact ⟨Or.inr hk, hki⟩
          simp only [koszulSign, hc1, hf2, pow_succ, Int.cast_mul, Int.cast_neg, Int.cast_one]
          ring
      calc
        _ = ((koszulSign T j : R3) * (koszulSign (insert j (T.erase i)) i : R3) +
            (koszulSign (T.erase i) i : R3) * (koszulSign (T.erase i) j : R3)) *
            quadF j * c (insert j (T.erase i)) := by ring
        _ = 0 := by rw [hs, zero_mul, zero_mul]
    linear_combination hcancel
  · rw [if_neg hiT, add_zero]
    rw [Finset.sum_eq_single i]
    · simp only [Finset.mem_insert_self, ↓reduceIte, Finset.erase_insert hiT]
      calc
        (koszulSign T i : R3) * quadF i * ((koszulSign T i : R3) * c T) =
            ((koszulSign T i : R3) * (koszulSign T i : R3)) * (quadF i * c T) := by ring
        _ = quadF i * c T := by rw [hsign_sq, one_mul]
    · intro j hj hji
      have hni : i ∉ insert j T := by simp [hiT, hji.symm]
      rw [if_neg hni, mul_zero]
    · intro hi; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiT⟩) hi

/-- `CartanCohomology R3 quadF` is finite-dimensional over `ℚ`. -/
private lemma finiteDimensional_cartan_quadF :
    Module.Finite ℚ (CartanCohomology R3 quadF) := by
  open scoped Classical in
  let dR : CartanModel R3 6 →ₗ[R3] CartanModel R3 6 :=
    { toFun := cartanDiff R3 quadF
      map_add' := map_add _
      map_smul' := fun r c => by
        funext T
        simp only [cartanDiff, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring }
  have hnoeth : IsNoetherian R3 (CartanModel R3 6) := inferInstance
  have hfg : (LinearMap.ker dR).FG := IsNoetherian.noetherian (LinearMap.ker dR)
  rcases hfg with ⟨gen, hgen⟩
  have hker_eq : ∀ c, c ∈ LinearMap.ker (cartanDiff R3 quadF) ↔ c ∈ LinearMap.ker dR :=
    fun _ => Iff.rfl
  have hquad_ann : ∀ m ∈ quadIdeal, ∀ z ∈ LinearMap.ker (cartanDiff R3 quadF),
      m • z ∈ LinearMap.range (cartanDiff R3 quadF) := by
    intro m hm z hz
    induction hm using Submodule.span_induction with
    | mem _ hx =>
      rcases hx with ⟨i, rfl⟩
      refine ⟨koszulHomotopy i z, ?_⟩
      have h := cartanDiff_koszulHomotopy i z
      rw [LinearMap.mem_ker.mp hz] at h
      have h0 : koszulHomotopy i 0 = 0 := funext fun S => by simp [koszulHomotopy]
      simpa [h0] using h
    | zero => simp
    | add a b _ _ ha hb => rw [add_smul]; exact Submodule.add_mem _ ha hb
    | smul r a _ ha =>
      rcases ha with ⟨c, hc⟩
      refine ⟨r • c, ?_⟩
      change dR (r • c) = (r * a) • z
      rw [dR.map_smul, mul_smul]
      exact congrArg (r • ·) hc
  let mkQ := Submodule.mkQ
    ((LinearMap.range (cartanDiff R3 quadF)).submoduleOf (LinearMap.ker (cartanDiff R3 quadF)))
  let S : Finset (CartanCohomology R3 quadF) :=
    gen.attach.biUnion fun g =>
      (Finset.univ : Finset (Fin 4)).image fun j =>
        mkQ ⟨basisFour j • g.1,
          (LinearMap.ker dR).smul_mem (basisFour j) (hgen ▸ Submodule.subset_span g.2)⟩
  refine ⟨(show (⊤ : Submodule ℚ (CartanCohomology R3 quadF)).FG from ⟨S, ?_⟩)⟩
  rw [eq_top_iff]
  intro u _
  obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  have hz_span : z ∈ Submodule.span R3 (gen : Set (CartanModel R3 6)) := by
    rw [hgen]; exact hz
  rw [Finsupp.mem_span_iff_linearCombination] at hz_span
  rcases hz_span with ⟨ℓ, rfl⟩
  have hsum_eq : Finsupp.linearCombination R3 ((↑) : gen → CartanModel R3 6) ℓ =
      ∑ g ∈ gen.attach, (ℓ ⟨g.1, g.2⟩) • g.1 := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    refine (Finset.sum_subset (Finset.subset_univ ℓ.support) fun x _ hx => by
      rw [Finsupp.notMem_support_iff.mp hx, zero_smul]).trans ?_
    exact Finset.sum_bij (fun (g : ↥(gen : Set (CartanModel R3 6))) _ =>
        (⟨g.1, g.2⟩ : {x // x ∈ gen}))
      (fun _ _ => Finset.mem_attach _ _)
      (fun _ _ _ _ h => Subtype.ext (congrArg Subtype.val h))
      (fun g _ => ⟨⟨g.1, g.2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  have hterm_ker : ∀ g : {x // x ∈ gen},
      (ℓ ⟨g.1, g.2⟩) • g.1 ∈ LinearMap.ker (cartanDiff R3 quadF) := fun g =>
    (LinearMap.ker dR).smul_mem _ (hgen ▸ Submodule.subset_span g.2)
  have hmk_sum : mkQ ⟨Finsupp.linearCombination R3 ((↑) : gen → CartanModel R3 6) ℓ, hz⟩ =
      ∑ g ∈ gen.attach, mkQ ⟨(ℓ ⟨g.1, g.2⟩) • g.1, hterm_ker g⟩ := by
    rw [← map_sum]
    refine congrArg mkQ (Subtype.ext ?_)
    rw [AddSubmonoidClass.coe_finsetSum]
    exact hsum_eq
  have hmem_sum : (∑ g ∈ gen.attach, mkQ ⟨(ℓ ⟨g.1, g.2⟩) • g.1, hterm_ker g⟩) ∈
      Submodule.span ℚ (S : Set (CartanCohomology R3 quadF)) := by
    refine Submodule.sum_mem _ fun g _ => ?_
    have hg_ker : g.1 ∈ LinearMap.ker dR := hgen ▸ Submodule.subset_span g.2
    rcases decomp_mod_quadIdeal (ℓ ⟨g.1, g.2⟩) with ⟨c, m, hm, hp⟩
    have hm_ker : m • g.1 ∈ LinearMap.ker (cartanDiff R3 quadF) :=
      (LinearMap.ker dR).smul_mem m hg_ker
    have hm_zero : mkQ ⟨m • g.1, hm_ker⟩ = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (hquad_ann m hm g.1 hg_ker)
    have hbj_ker : ∀ j : Fin 4, basisFour j • g.1 ∈ LinearMap.ker (cartanDiff R3 quadF) :=
      fun j => (LinearMap.ker dR).smul_mem (basisFour j) hg_ker
    have hsplit : mkQ ⟨(ℓ ⟨g.1, g.2⟩) • g.1, hterm_ker g⟩ =
        (∑ j : Fin 4, c j • mkQ ⟨basisFour j • g.1, hbj_ker j⟩) + mkQ ⟨m • g.1, hm_ker⟩ := by
      have hsm : (∑ j : Fin 4, c j • mkQ ⟨basisFour j • g.1, hbj_ker j⟩) =
          mkQ (∑ j : Fin 4, c j • (⟨basisFour j • g.1, hbj_ker j⟩ :
            LinearMap.ker (cartanDiff R3 quadF))) := by
        rw [map_sum]; exact Finset.sum_congr rfl fun j _ => (map_smul mkQ _ _).symm
      rw [hsm, ← map_add]
      refine congrArg mkQ (Subtype.ext ?_)
      simp only [hp, add_smul, Finset.sum_smul, Submodule.coe_add, AddSubmonoidClass.coe_finsetSum,
        SetLike.val_smul]
      congr 1
      refine Finset.sum_congr rfl fun j _ => funext fun T => ?_
      simp [Algebra.smul_def, mul_assoc]
    rw [hsplit, hm_zero, add_zero]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ (c j) (Submodule.subset_span ?_)
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
      ⟨g, Finset.mem_attach _ _, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩)
  change mkQ ⟨Finsupp.linearCombination R3 ((↑) : gen → CartanModel R3 6) ℓ, hz⟩ ∈ _
  rwa [hmk_sum]

/-! ### Bigraded weight decomposition and Euler characteristic lower bound `36 ≤ dim H^*` -/

/-- Projection of `p ∈ R3` onto its homogeneous component of total degree `d`. -/
private noncomputable def homProj (d : ℕ) : R3 →ₗ[ℚ] R3 :=
  MvPolynomial.homogeneousComponent d

/-- Weight-`W` projection on `CartanModel R3 6` (`W = deg + 2 * |S|`). -/
private noncomputable def weightProj (W : ℕ) : CartanModel R3 6 →ₗ[ℚ] CartanModel R3 6 where
  toFun c S := if 2 * S.card ≤ W then homProj (W - 2 * S.card) (c S) else 0
  map_add' c₁ c₂ := funext fun S => by
    by_cases h : 2 * S.card ≤ W <;> simp [h]
  map_smul' q c := funext fun S => by
    by_cases h : 2 * S.card ≤ W <;> simp [h]

private lemma degree_eq_sum (e : Fin 3 →₀ ℕ) :
    e.degree = e.sum (fun _ k => k) := rfl

private lemma weight_one_eq_sum (e : Fin 3 →₀ ℕ) :
    (Finsupp.weight 1 e : ℕ) = e.sum (fun _ k => k) := by
  simp [Finsupp.weight_apply, Finsupp.sum]

private lemma homProj_of_isHom {m n : ℕ} {p : R3} (hp : p.IsHomogeneous n) :
    homProj m p = if m = n then p else 0 := by
  ext e
  by_cases hmn : m = n
  · subst hmn
    rw [if_pos rfl]
    simp only [homProj, MvPolynomial.coeff_homogeneousComponent]
    by_cases he : e.degree = m
    · rw [if_pos he]
    · rw [if_neg he]
      symm
      by_contra hne
      exact he ((degree_eq_sum e).trans ((weight_one_eq_sum e).symm.trans (hp hne)))
  · rw [if_neg hmn, MvPolynomial.coeff_zero]
    simp only [homProj, MvPolynomial.coeff_homogeneousComponent]
    by_cases he : e.degree = m
    · rw [if_pos he]
      by_contra hne
      exact hmn (he.symm.trans ((degree_eq_sum e).trans
        ((weight_one_eq_sum e).symm.trans (hp hne))))
    · rw [if_neg he]

private lemma homProj_isHom (n : ℕ) (p : R3) : (homProj n p).IsHomogeneous n :=
  MvPolynomial.homogeneousComponent_isHomogeneous n p

private lemma homProj_mul_quadF (i : Fin 6) (d : ℕ) (p : R3) :
    homProj (d + 2) (quadF i * p) = quadF i * homProj d p := by
  have hdecomp : p = ∑ n ∈ (p.support.image fun e => e.sum fun _ k => k), homProj n p := by
    ext e
    rw [MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single (e.sum fun _ k => k)]
    · simp [homProj, MvPolynomial.coeff_homogeneousComponent, degree_eq_sum]
    · intro n _ hne
      simp [homProj, MvPolynomial.coeff_homogeneousComponent, degree_eq_sum, Ne.symm hne]
    · intro hnot
      have hc0 : MvPolynomial.coeff e p = 0 := by
        by_contra hne
        exact hnot (Finset.mem_image.mpr ⟨e, MvPolynomial.mem_support_iff.mpr hne, rfl⟩)
      simp [homProj, MvPolynomial.coeff_homogeneousComponent, hc0]
  conv_lhs => rw [hdecomp, Finset.mul_sum, map_sum]
  let degs := p.support.image fun e => e.sum fun _ k => k
  by_cases hd : d ∈ degs
  · rw [Finset.sum_eq_single d]
    · have hh : (quadF i * homProj d p).IsHomogeneous (2 + d) :=
        (quadF_isHomogeneous i).mul (homProj_isHom d p)
      rw [homProj_of_isHom hh, if_pos (by omega)]
    · intro n _ hnd
      have hh : (quadF i * homProj n p).IsHomogeneous (2 + n) :=
        (quadF_isHomogeneous i).mul (homProj_isHom n p)
      rw [homProj_of_isHom hh, if_neg (by omega)]
    · intro h; exact absurd hd h
  · have hzero_sum : (∑ x ∈ degs, homProj (d + 2) (quadF i * homProj x p)) = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      have hnd : n ≠ d := fun h => hd (h ▸ hn)
      have hh : (quadF i * homProj n p).IsHomogeneous (2 + n) :=
        (quadF_isHomogeneous i).mul (homProj_isHom n p)
      rw [homProj_of_isHom hh, if_neg (by omega)]
    have hd0 : homProj d p = 0 := by
      ext e
      simp only [homProj, MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero]
      by_cases he : e.degree = d
      · rw [if_pos he]
        by_contra hne
        exact hd (Finset.mem_image.mpr ⟨e, MvPolynomial.mem_support_iff.mpr hne, he⟩)
      · rw [if_neg he]
    rw [hzero_sum, hd0, mul_zero]

private lemma weightProj_comm_diff (W : ℕ) (c : CartanModel R3 6) :
    weightProj W (cartanDiff R3 quadF c) = cartanDiff R3 quadF (weightProj W c) := by
  funext T
  simp only [weightProj, cartanDiff, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hT : 2 * T.card ≤ W
  · rw [if_pos hT, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiT : i ∉ T := (Finset.mem_filter.mp hi).2
    have hcard : (insert i T).card = T.card + 1 := Finset.card_insert_of_notMem hiT
    by_cases hT2 : 2 * (T.card + 1) ≤ W
    · rw [if_pos (by omega : 2 * (insert i T).card ≤ W)]
      have hsub : W - 2 * T.card = (W - 2 * (insert i T).card) + 2 := by omega
      have hsmul : (koszulSign T i : R3) * quadF i * c (insert i T) =
          (koszulSign T i : ℚ) • (quadF i * c (insert i T)) := by
        simp [Algebra.smul_def, mul_assoc]
      rw [hsmul, map_smul, hsub, homProj_mul_quadF]
      simp [Algebra.smul_def, mul_assoc]
    · rw [if_neg (by omega : ¬ 2 * (insert i T).card ≤ W), mul_zero]
      have hlt : W - 2 * T.card < 2 := by omega
      ext e
      simp only [homProj, MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero]
      by_cases he : e.degree = W - 2 * T.card
      · rw [if_pos he]
        have hmem : (koszulSign T i : R3) * quadF i * c (insert i T) ∈ quadIdeal := by
          rw [mul_comm ((koszulSign T i : R3)) (quadF i), mul_assoc]
          exact quadIdeal.mul_mem_right _ (Ideal.subset_span ⟨i, rfl⟩)
        have hes : e.sum (fun _ k => k) = W - 2 * T.card := he
        exact coeff_eq_zero_of_mem_quadIdeal hmem (by omega)
      · rw [if_neg he]
  · rw [if_neg hT]
    symm
    refine Finset.sum_eq_zero fun i hi => ?_
    have hiT : i ∉ T := (Finset.mem_filter.mp hi).2
    have hcard : (insert i T).card = T.card + 1 := Finset.card_insert_of_notMem hiT
    rw [if_neg (by omega : ¬ 2 * (insert i T).card ≤ W), mul_zero]

private lemma weightProj_idem (W : ℕ) (c : CartanModel R3 6) :
    weightProj W (weightProj W c) = weightProj W c := by
  funext S
  simp only [weightProj, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h : 2 * S.card ≤ W
  · simp only [h, ↓reduceIte]
    rw [homProj_of_isHom (homProj_isHom (W - 2 * S.card) (c S)), if_pos rfl]
  · simp [h]

private lemma weightProj_orth {W₁ W₂ : ℕ} (hne : W₁ ≠ W₂) (c : CartanModel R3 6) :
    weightProj W₁ (weightProj W₂ c) = 0 := by
  funext S
  simp only [weightProj, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  by_cases h₁ : 2 * S.card ≤ W₁
  · rw [if_pos h₁]
    by_cases h₂ : 2 * S.card ≤ W₂
    · rw [if_pos h₂]
      rw [homProj_of_isHom (homProj_isHom (W₂ - 2 * S.card) (c S)), if_neg (by omega)]
    · simp [h₂]
  · simp [h₁]

/-- Bigraded piece `C_{k, W}`: exterior degree `k` and total weight `W = d + 2k`. -/
private def bigradedSub (k W : ℕ) : Submodule ℚ (CartanModel R3 6) where
  carrier := {c | ∀ S : Finset (Fin 6),
    (S.card = k ∧ 2 * k ≤ W →
      c S ∈ MvPolynomial.homogeneousSubmodule (Fin 3) ℚ (W - 2 * k)) ∧
    (¬ (S.card = k ∧ 2 * k ≤ W) → c S = 0)}
  zero_mem' _ := ⟨fun _ => Submodule.zero_mem _, fun _ => rfl⟩
  add_mem' ha hb S :=
    ⟨fun h => Submodule.add_mem _ ((ha S).1 h) ((hb S).1 h),
     fun h => by simp [(ha S).2 h, (hb S).2 h]⟩
  smul_mem' q _ hc S :=
    ⟨fun h => Submodule.smul_mem _ q ((hc S).1 h),
     fun h => by simp [(hc S).2 h]⟩

private lemma mem_bigradedSub {k W : ℕ} {c : CartanModel R3 6} :
    c ∈ bigradedSub k W ↔ ∀ S : Finset (Fin 6),
      (S.card = k ∧ 2 * k ≤ W →
        c S ∈ MvPolynomial.homogeneousSubmodule (Fin 3) ℚ (W - 2 * k)) ∧
      (¬ (S.card = k ∧ 2 * k ≤ W) → c S = 0) := Iff.rfl

private lemma sum_range_triangular (d : ℕ) :
    (∑ a ∈ Finset.range (d + 1), (d + 1 - a)) = (d + 1) * (d + 2) / 2 := by
  induction d with
  | zero => simp
  | succ n ih =>
    have hshift : (∑ a ∈ Finset.range (n + 2), (n + 2 - a)) =
        (n + 2) + ∑ a ∈ Finset.range (n + 1), (n + 1 - a) := by
      rw [Finset.sum_range_succ']
      simp only [tsub_zero, add_comm (n + 2)]
      congr 1
      exact Finset.sum_congr rfl fun a _ => by omega
    rw [hshift, ih]
    have heven : 2 ∣ (n + 1) * (n + 2) := by
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
      · exact ⟨(k + 1) * (2 * k + 3), by ring⟩
    rcases heven with ⟨m, hm⟩
    rw [hm, Nat.mul_div_cancel_left m (by norm_num)]
    have h2 : (n + 1 + 1) * (n + 1 + 2) = 2 * (n + 2 + m) := by linarith
    rw [h2, Nat.mul_div_cancel_left _ (by norm_num)]

private lemma finrank_homogeneous_R3 (d : ℕ) :
    Module.finrank ℚ (MvPolynomial.homogeneousSubmodule (Fin 3) ℚ d) =
      (d + 1) * (d + 2) / 2 := by
  let idx := {e : Fin 3 →₀ ℕ // e.sum (fun _ k => k) = d}
  have hfin_idx : Finite idx := by
    let toFn : idx → (Fin 3 → Fin (d + 1)) := fun e j =>
      ⟨e.1 j, by
        have hsum : e.1 0 + e.1 1 + e.1 2 = d := by
          have hs : e.1.sum (fun _ k => k) = e.1 0 + e.1 1 + e.1 2 := by
            rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three]
          omega
        fin_cases j
        · change e.1 0 < d + 1; omega
        · change e.1 1 < d + 1; omega
        · change e.1 2 < d + 1; omega⟩
    refine Finite.of_injective toFn fun a b h => Subtype.ext (Finsupp.ext fun j => ?_)
    exact congrArg Fin.val (congrFun h j)
  let _ : Fintype idx := Fintype.ofFinite idx
  let b : Module.Basis idx ℚ (MvPolynomial.homogeneousSubmodule (Fin 3) ℚ d) :=
    Module.Basis.mk
      (v := fun e => ⟨MvPolynomial.monomial e.1 1, by
        rw [MvPolynomial.mem_homogeneousSubmodule]
        refine MvPolynomial.isHomogeneous_monomial 1 e.2⟩)
      (by
        rw [Fintype.linearIndependent_iff]
        intro c hc e
        have hval := congrArg (fun x : MvPolynomial.homogeneousSubmodule (Fin 3) ℚ d =>
          MvPolynomial.coeff e.1 x.1) hc
        simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, ZeroMemClass.coe_zero,
          MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
          smul_eq_mul, mul_ite, mul_one, mul_zero, MvPolynomial.coeff_zero] at hval
        rw [Finset.sum_eq_single e] at hval
        · simpa using hval
        · intro e' _ hne
          have : e'.1 ≠ e.1 := fun h => hne (Subtype.ext h)
          simp [this]
        · intro he; exact absurd (Finset.mem_univ e) he)
      (by
        rintro ⟨p, hp⟩ _
        rw [MvPolynomial.mem_homogeneousSubmodule] at hp
        have hsum : p = ∑ e : idx, MvPolynomial.coeff e.1 p • MvPolynomial.monomial e.1 1 := by
          ext f
          simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
            smul_eq_mul, mul_ite, mul_one, mul_zero]
          by_cases hf : f.sum (fun _ k => k) = d
          · rw [Finset.sum_eq_single ⟨f, hf⟩]
            · simp
            · intro e _ hne
              have : e.1 ≠ f := fun h => hne (Subtype.ext h)
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [Finset.sum_eq_zero fun e _ => if_neg (fun h : e.1 = f => hf (h ▸ e.2))]
            by_contra hne
            exact hf ((weight_one_eq_sum f).symm.trans (hp hne))
        have hsub : (⟨p, hp⟩ : MvPolynomial.homogeneousSubmodule (Fin 3) ℚ d) =
            ∑ e : idx, MvPolynomial.coeff e.1 p • ⟨MvPolynomial.monomial e.1 1, by
              rw [MvPolynomial.mem_homogeneousSubmodule]
              exact MvPolynomial.isHomogeneous_monomial 1 e.2⟩ :=
          Subtype.ext (by simpa [AddSubmonoidClass.coe_finsetSum] using hsum)
        rw [hsub]
        exact Submodule.sum_mem _ fun e _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, rfl⟩))
  rw [Module.finrank_eq_card_basis b]
  let S : Finset (ℕ × ℕ) :=
    (Finset.range (d + 1)).biUnion fun a =>
      (Finset.range (d + 1 - a)).image fun b => (a, b)
  have hidx_sum : ∀ x : idx, x.1 0 + x.1 1 + x.1 2 = d := fun x => by
    have hs : x.1.sum (fun _ k => k) = x.1 0 + x.1 1 + x.1 2 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three]
    exact hs.symm.trans x.2
  have hcard_idx : Fintype.card idx = S.card := by
    refine (Fintype.card_of_bijective (f := fun (x : idx) =>
      (⟨(x.1 0, x.1 1), by
        have hsum := hidx_sum x
        simp only [S, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
        exact ⟨x.1 0, by omega, x.1 1, by omega, rfl⟩⟩ : ↥S)) ⟨?_, ?_⟩).trans
        (Fintype.card_coe S)
    · intro x y hxy
      have h0 : x.1 0 = y.1 0 := (Prod.mk.inj (congrArg Subtype.val hxy)).1
      have h1 : x.1 1 = y.1 1 := (Prod.mk.inj (congrArg Subtype.val hxy)).2
      have hx := hidx_sum x
      have hy := hidx_sum y
      apply Subtype.ext; ext j
      fin_cases j
      · exact h0
      · exact h1
      · change x.1 2 = y.1 2; omega
    · rintro ⟨⟨a₀, b₀⟩, hab⟩
      simp only [S, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hab
      rcases hab with ⟨a', ha', b', hb', heq⟩
      have ha_eq : a' = a₀ := (Prod.mk.inj heq).1
      have hb_eq : b' = b₀ := (Prod.mk.inj heq).2
      rw [ha_eq] at ha' hb'
      rw [hb_eq] at hb'
      let e : Fin 3 →₀ ℕ :=
        Finsupp.single 0 a₀ + Finsupp.single 1 b₀ + Finsupp.single 2 (d - a₀ - b₀)
      have he0 : e 0 = a₀ := by simp [e]
      have he1 : e 1 = b₀ := by simp [e]
      have he2 : e 2 = d - a₀ - b₀ := by simp [e]
      have hsum : e.sum (fun _ k => k) = d := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three, he0, he1, he2]; omega
      exact ⟨⟨e, hsum⟩, Subtype.ext (by simp [he0, he1])⟩
  rw [hcard_idx]
  have hScard : S.card = ∑ a ∈ Finset.range (d + 1), (d + 1 - a) := by
    simp only [S]
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Finset.card_range]
    · intro a₁ _ a₂ _ hne s hs₁ hs₂ p hp
      exfalso
      rcases Finset.mem_image.mp (hs₁ hp) with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp (hs₂ hp) with ⟨_, _, h⟩
      exact hne (Prod.mk.inj h).1.symm
  rw [hScard]
  exact sum_range_triangular d

private def bigradedDim (k W : ℕ) : ℕ :=
  if 2 * k ≤ W then Nat.choose 6 k * ((W - 2 * k + 1) * (W - 2 * k + 2) / 2) else 0

private lemma finiteDimensional_bigraded (k W : ℕ) :
    FiniteDimensional ℚ (bigradedSub k W) ∧
      Module.finrank ℚ (bigradedSub k W) = bigradedDim k W := by
  by_cases hle : 2 * k ≤ W
  · let Sk := Finset.powersetCard k (Finset.univ : Finset (Fin 6))
    let H := MvPolynomial.homogeneousSubmodule (Fin 3) ℚ (W - 2 * k)
    let e : bigradedSub k W ≃ₗ[ℚ] (↥Sk → H) :=
      { toFun := fun c S =>
          ⟨c.1 S.1, (mem_bigradedSub.mp c.2 S.1).1 ⟨(Finset.mem_powersetCard.mp S.2).2, hle⟩⟩
        invFun := fun g =>
          ⟨fun S => if hS : S ∈ Sk then (g ⟨S, hS⟩).1 else 0,
            mem_bigradedSub.mpr fun S => by
              constructor
              · rintro ⟨hk, _⟩
                have hS : S ∈ Sk := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hk⟩
                rw [dif_pos hS]; exact (g ⟨S, hS⟩).2
              · intro hn
                have hS : S ∉ Sk := fun hS =>
                  hn ⟨(Finset.mem_powersetCard.mp hS).2, hle⟩
                rw [dif_neg hS]⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun c => Subtype.ext (funext fun S => by
          by_cases hS : S ∈ Sk
          · simp [hS]
          · change (if h : S ∈ Sk then c.1 S else 0) = c.1 S
            rw [dif_neg hS]
            exact ((mem_bigradedSub.mp c.2 S).2 fun ⟨hk, _⟩ =>
              hS (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hk⟩)).symm)
        right_inv := fun g => funext fun S => Subtype.ext (by simp [S.2]) }
    have : FiniteDimensional ℚ H :=
      Module.finite_of_finrank_pos (by
        rw [finrank_homogeneous_R3]
        have : 2 ≤ (W - 2 * k + 1) * (W - 2 * k + 2) := by nlinarith
        exact Nat.div_pos this (by norm_num))
    refine ⟨Module.Finite.equiv e.symm, ?_⟩
    rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, smul_eq_mul,
      Finset.card_univ, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, finrank_homogeneous_R3]
    simp [bigradedDim, hle]
  · have hbot : bigradedSub k W = ⊥ := by
      rw [eq_bot_iff]
      intro c hc
      funext S
      exact (mem_bigradedSub.mp hc S).2 fun ⟨_, h⟩ => hle h
    rw [hbot]
    refine ⟨inferInstance, ?_⟩
    simp [bigradedDim, hle]

private lemma diff_maps_bigraded (k W : ℕ) {c : CartanModel R3 6}
    (hc : c ∈ bigradedSub (k + 1) W) :
    cartanDiff R3 quadF c ∈ bigradedSub k W := by
  rw [mem_bigradedSub] at hc ⊢
  intro T
  constructor
  · rintro ⟨hk, hle⟩
    simp only [cartanDiff, LinearMap.coe_mk, AddHom.coe_mk]
    refine Submodule.sum_mem _ fun i hi => ?_
    have hiT : i ∉ T := (Finset.mem_filter.mp hi).2
    have hcard : (insert i T).card = k + 1 := by
      rw [Finset.card_insert_of_notMem hiT, hk]
    by_cases hle' : 2 * (k + 1) ≤ W
    · have hci := (hc (insert i T)).1 ⟨hcard, hle'⟩
      rw [MvPolynomial.mem_homogeneousSubmodule] at hci ⊢
      have hprod : (quadF i * c (insert i T)).IsHomogeneous (W - 2 * k) := by
        have hadd : 2 + (W - 2 * (k + 1)) = W - 2 * k := by omega
        rw [← hadd]
        exact (quadF_isHomogeneous i).mul hci
      have hsmul : (koszulSign T i : R3) * quadF i * c (insert i T) =
          MvPolynomial.C (koszulSign T i : ℚ) * (quadF i * c (insert i T)) := by
        simp [mul_assoc]
      rw [hsmul]
      simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (koszulSign T i : ℚ)).mul hprod
    · rw [(hc (insert i T)).2 fun ⟨_, h⟩ => hle' h, mul_zero]
      exact Submodule.zero_mem _
  · intro hn
    simp only [cartanDiff, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hiT : i ∉ T := (Finset.mem_filter.mp hi).2
    have hcard : (insert i T).card = T.card + 1 := Finset.card_insert_of_notMem hiT
    have hn' : ¬ ((insert i T).card = k + 1 ∧ 2 * (k + 1) ≤ W) := by
      rintro ⟨h1, h2⟩; exact hn ⟨by omega, by omega⟩
    rw [(hc (insert i T)).2 hn', mul_zero]

private lemma diff_zero_on_bigraded_zero (W : ℕ) {c : CartanModel R3 6}
    (hc : c ∈ bigradedSub 0 W) :
    cartanDiff R3 quadF c = 0 := by
  funext T
  simp only [cartanDiff, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hne : (insert i T).card ≠ 0 :=
    Finset.card_ne_zero.mpr ⟨i, Finset.mem_insert_self i T⟩
  rw [(mem_bigradedSub.mp hc (insert i T)).2 fun ⟨h, _⟩ => hne h, mul_zero]

/-- Restricted differential `d_{k+1, W} : C_{k+1, W} → C_{k, W}`. -/
private noncomputable def bigradedDiff (k W : ℕ) :
    bigradedSub (k + 1) W →ₗ[ℚ] bigradedSub k W where
  toFun x := ⟨cartanDiff R3 quadF x.1, diff_maps_bigraded k W x.2⟩
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)
  map_smul' q x := Subtype.ext (map_smul _ q x.1)

/-- The cohomology subspace `H^{(W)} ⊆ CartanCohomology R3 quadF` supported in weight `W`. -/
private noncomputable def weightCohSub (W : ℕ) : Submodule ℚ (CartanCohomology R3 quadF) :=
  Submodule.map
    (Submodule.mkQ
      ((LinearMap.range (cartanDiff R3 quadF)).submoduleOf (LinearMap.ker (cartanDiff R3 quadF))))
    ((LinearMap.range (weightProj W)).submoduleOf (LinearMap.ker (cartanDiff R3 quadF)))

/-- Bigraded cohomology subspace `H_{k, W} ⊆ weightCohSub W`. -/
private noncomputable def bigradedCohSub (k W : ℕ) : Submodule ℚ (CartanCohomology R3 quadF) :=
  Submodule.map
    (Submodule.mkQ
      ((LinearMap.range (cartanDiff R3 quadF)).submoduleOf (LinearMap.ker (cartanDiff R3 quadF))))
    ((bigradedSub k W).submoduleOf (LinearMap.ker (cartanDiff R3 quadF)))

private lemma bigradedSub_le_weightRange (k W : ℕ) :
    bigradedSub k W ≤ LinearMap.range (weightProj W) := by
  intro c hc
  refine ⟨c, ?_⟩
  funext S
  simp only [weightProj, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h : S.card = k ∧ 2 * k ≤ W
  · rw [if_pos (by omega : 2 * S.card ≤ W)]
    have hh : (c S).IsHomogeneous (W - 2 * S.card) := by
      rw [h.1]; exact (mem_bigradedSub.mp hc S).1 h
    rw [homProj_of_isHom hh, if_pos rfl]
  · rw [(mem_bigradedSub.mp hc S).2 h]
    split_ifs <;> simp

/-- Projection onto exterior degree `k`. -/
private def extProj (k : ℕ) : CartanModel R3 6 →ₗ[ℚ] CartanModel R3 6 where
  toFun c S := if S.card = k then c S else 0
  map_add' c₁ c₂ := funext fun S => by by_cases h : S.card = k <;> simp [h]
  map_smul' q c := funext fun S => by by_cases h : S.card = k <;> simp [h]

private lemma extProj_diff (k : ℕ) (c : CartanModel R3 6) :
    extProj k (cartanDiff R3 quadF c) = cartanDiff R3 quadF (extProj (k + 1) c) := by
  funext T
  simp only [extProj, cartanDiff, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hT : T.card = k
  · rw [if_pos hT]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hcard : (insert i T).card = k + 1 := by
      rw [Finset.card_insert_of_notMem (Finset.mem_filter.mp hi).2, hT]
    rw [if_pos hcard]
  · rw [if_neg hT]
    symm
    refine Finset.sum_eq_zero fun i hi => ?_
    have hcard : (insert i T).card ≠ k + 1 := by
      rw [Finset.card_insert_of_notMem (Finset.mem_filter.mp hi).2]; omega
    rw [if_neg hcard, mul_zero]

private lemma extProj_weight_mem (k W : ℕ) (c : CartanModel R3 6) :
    extProj k (weightProj W c) ∈ bigradedSub k W := by
  rw [mem_bigradedSub]
  intro S
  simp only [extProj, weightProj, LinearMap.coe_mk, AddHom.coe_mk]
  constructor
  · rintro ⟨hk, hle⟩
    rw [if_pos hk, if_pos (by omega : 2 * S.card ≤ W), hk]
    exact MvPolynomial.homogeneousComponent_isHomogeneous (W - 2 * k) (c S)
  · intro hn
    by_cases hk : S.card = k
    · have hle : ¬ 2 * S.card ≤ W := fun h => hn ⟨hk, hk ▸ h⟩
      rw [if_pos hk, if_neg hle]
    · rw [if_neg hk]

/-- Elementary dimension inequality for an independent finite family of subspaces. -/
private lemma finrank_sum_le_of_indep {V : Type*} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] {n : ℕ} (M : Fin n → Submodule ℚ V)
    (hind : ∀ u : Fin n → V, (∀ i, u i ∈ M i) → ∑ i, u i = 0 → ∀ i, u i = 0) :
    (∑ i : Fin n, Module.finrank ℚ (M i)) ≤ Module.finrank ℚ V := by
  let Φ : (∀ i : Fin n, M i) →ₗ[ℚ] V :=
    { toFun := fun g => ∑ i : Fin n, (g i).1
      map_add' := fun g₁ g₂ => by simp [Finset.sum_add_distrib]
      map_smul' := fun q g => by simp [Finset.smul_sum] }
  have hinj : Function.Injective Φ := by
    intro g₁ g₂ h
    have h0 : ∑ i : Fin n, (g₁ i - g₂ i).1 = 0 := by
      have hsub : Φ (g₁ - g₂) = 0 := by rw [map_sub, h, sub_self]
      simpa [Φ] using hsub
    have hall := hind (fun i => (g₁ i - g₂ i).1) (fun i => (g₁ i - g₂ i).2) h0
    funext i
    exact sub_eq_zero.mp (Subtype.ext (hall i))
  rw [← Module.finrank_pi_fintype ℚ]
  exact LinearMap.finrank_le_finrank_of_injective hinj

/-- Euler characteristic lower bound on `Module.finrank ℚ (weightCohSub W)`. -/
private def eulerWeight (W : ℕ) : ℤ :=
  ∑ k ∈ Finset.range 7, (-1 : ℤ) ^ k * (bigradedDim k W : ℤ)

private lemma abs_eulerWeight_le_finrank (W : ℕ) :
    |eulerWeight W| ≤ (Module.finrank ℚ (weightCohSub W) : ℤ) := by
  have : FiniteDimensional ℚ (CartanCohomology R3 quadF) := finiteDimensional_cartan_quadF
  have : ∀ k W, FiniteDimensional ℚ (bigradedSub k W) :=
    fun k W => (finiteDimensional_bigraded k W).1
  let zDim : ℕ → ℕ := fun k =>
    if k = 0 then Module.finrank ℚ (bigradedSub 0 W)
    else Module.finrank ℚ (LinearMap.ker (bigradedDiff (k - 1) W))
  let bDim : ℕ → ℕ := fun k =>
    Module.finrank ℚ (LinearMap.range (bigradedDiff k W))
  have hrn : ∀ k : ℕ, bigradedDim (k + 1) W = zDim (k + 1) + bDim k := by
    intro k
    rw [← (finiteDimensional_bigraded (k + 1) W).2]
    have h := LinearMap.finrank_range_add_finrank_ker (bigradedDiff k W)
    simp only [zDim, bDim, Nat.add_one_sub_one, Nat.add_one_ne_zero, ↓reduceIte]
    omega
  have hb6 : bDim 6 = 0 := by
    have h7 : bigradedDim 7 W = 0 := by
      have h0 : Module.finrank ℚ (bigradedSub 7 W) = 0 := by
        have hbot : bigradedSub 7 W = ⊥ := by
          rw [eq_bot_iff]; intro c hc; funext S
          exact (mem_bigradedSub.mp hc S).2 fun ⟨hk, _⟩ => by
            have := Finset.card_le_univ S; rw [Fintype.card_fin] at this; omega
        rw [hbot, finrank_bot]
      rwa [(finiteDimensional_bigraded 7 W).2] at h0
    have h6 := hrn 6
    rw [h7] at h6
    omega
  have hle_zb : ∀ k : ℕ, bDim k ≤ zDim k := by
    intro k
    by_cases hk : k = 0
    · subst hk
      simp only [zDim, ↓reduceIte, bDim]
      exact Submodule.finrank_le _
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      simp only [zDim, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_one_sub_one, bDim]
      refine Submodule.finrank_mono ?_
      rintro _ ⟨x, rfl⟩
      exact Subtype.ext (cartanDiff_comp_self quadF x.1)
  have hcoh_dim : ∀ k : ℕ, Module.finrank ℚ (bigradedCohSub k W) = zDim k - bDim k := by
    intro k
    let Zk : Submodule ℚ (bigradedSub k W) :=
      LinearMap.ker ((cartanDiff R3 quadF).comp (bigradedSub k W).subtype)
    let Bk : Submodule ℚ (bigradedSub k W) := LinearMap.range (bigradedDiff k W)
    have hBk_le : Bk ≤ Zk := by
      rintro _ ⟨x, rfl⟩
      exact cartanDiff_comp_self quadF x.1
    have hZk_dim : Module.finrank ℚ Zk = zDim k := by
      by_cases hk : k = 0
      · subst hk
        have htop : Zk = ⊤ := eq_top_iff.mpr fun x _ => diff_zero_on_bigraded_zero W x.2
        simp only [zDim, ↓reduceIte]
        rw [htop]
        exact LinearEquiv.finrank_eq Submodule.topEquiv
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
        have heq : Zk = LinearMap.ker (bigradedDiff j W) := by
          ext x
          exact ⟨fun hx => Subtype.ext hx, fun hx => congrArg Subtype.val hx⟩
        simp only [zDim, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_one_sub_one]
        rw [heq]
    have hrange_iff : ∀ x ∈ Zk,
        x.1 ∈ LinearMap.range (cartanDiff R3 quadF) ↔ x ∈ Bk := by
      intro x _
      constructor
      · rintro ⟨c, hc⟩
        let y : bigradedSub (k + 1) W := ⟨extProj (k + 1) (weightProj W c),
          extProj_weight_mem (k + 1) W c⟩
        refine ⟨y, Subtype.ext ?_⟩
        change cartanDiff R3 quadF (extProj (k + 1) (weightProj W c)) = x.1
        rw [← extProj_diff, ← weightProj_comm_diff, hc]
        have hw : weightProj W x.1 = x.1 := by
          funext S
          simp only [weightProj, LinearMap.coe_mk, AddHom.coe_mk]
          by_cases h : S.card = k ∧ 2 * k ≤ W
          · rw [if_pos (by omega : 2 * S.card ≤ W)]
            have hh : (x.1 S).IsHomogeneous (W - 2 * S.card) := by
              rw [h.1]; exact (mem_bigradedSub.mp x.2 S).1 h
            rw [homProj_of_isHom hh, if_pos rfl]
          · rw [(mem_bigradedSub.mp x.2 S).2 h]; split_ifs <;> simp
        rw [hw]
        funext S
        simp only [extProj, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases hS : S.card = k
        · rw [if_pos hS]
        · rw [if_neg hS, (mem_bigradedSub.mp x.2 S).2 fun ⟨h, _⟩ => hS h]
      · rintro ⟨y, hy⟩
        exact ⟨y.1, congrArg Subtype.val hy⟩
    obtain ⟨C₀, hC₀⟩ := Submodule.exists_isCompl Bk
    let C : Submodule ℚ (bigradedSub k W) := C₀ ⊓ Zk
    have hsup_eq : Bk ⊔ C = Zk := by
      refine le_antisymm (sup_le hBk_le inf_le_right) fun x hx => ?_
      have htop : x ∈ Bk ⊔ C₀ := hC₀.codisjoint.eq_top.symm ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp htop with ⟨b, hb, c, hc, rfl⟩
      have hcZ : c ∈ Zk := by
        have := Zk.sub_mem hx (hBk_le hb)
        rwa [add_sub_cancel_left] at this
      exact Submodule.mem_sup.mpr ⟨b, hb, c, ⟨hc, hcZ⟩, rfl⟩
    have hinf_eq : Bk ⊓ C = ⊥ := by
      rw [eq_bot_iff]
      rintro x ⟨hb, hc, _⟩
      have hmem : x ∈ Bk ⊓ C₀ := ⟨hb, hc⟩
      rwa [hC₀.disjoint.eq_bot] at hmem
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq Bk C
    rw [hsup_eq, hinf_eq, finrank_bot, add_zero, hZk_dim] at hmod
    let qC := Submodule.mkQ
      ((LinearMap.range (cartanDiff R3 quadF)).submoduleOf (LinearMap.ker (cartanDiff R3 quadF)))
    let ψ : ↥C →ₗ[ℚ] ↥(bigradedCohSub k W) :=
      { toFun := fun c => ⟨qC ⟨c.1.1, c.2.2⟩, ⟨⟨c.1.1, c.2.2⟩, c.1.2, rfl⟩⟩
        map_add' := fun a b => Subtype.ext (by
          change qC ⟨a.1.1 + b.1.1, _⟩ = qC ⟨a.1.1, a.2.2⟩ + qC ⟨b.1.1, b.2.2⟩
          rw [← map_add]; rfl)
        map_smul' := fun q a => Subtype.ext (by
          change qC ⟨q • a.1.1, _⟩ = q • qC ⟨a.1.1, a.2.2⟩
          rw [← map_smul]; rfl) }
    have hψ_inj : Function.Injective ψ := by
      intro a b hab
      have hq : qC ⟨(a - b).1.1, (a - b).2.2⟩ = 0 := by
        have hsub : (ψ a).1 - (ψ b).1 = 0 := sub_eq_zero.mpr (congrArg Subtype.val hab)
        have hmap : qC ⟨(a - b).1.1, (a - b).2.2⟩ = (ψ a).1 - (ψ b).1 := by
          change qC _ = qC ⟨a.1.1, a.2.2⟩ - qC ⟨b.1.1, b.2.2⟩
          rw [← map_sub]; rfl
        exact hmap.trans hsub
      have hr : (a - b).1.1 ∈ LinearMap.range (cartanDiff R3 quadF) :=
        (Submodule.Quotient.mk_eq_zero
          ((LinearMap.range (cartanDiff R3 quadF)).submoduleOf
            (LinearMap.ker (cartanDiff R3 quadF)))).mp hq
      have hb : (a - b).1 ∈ Bk := (hrange_iff (a - b).1 (a - b).2.2).mp hr
      have h0 : (a - b).1 ∈ (⊥ : Submodule ℚ (bigradedSub k W)) :=
        hinf_eq ▸ ⟨hb, (a - b).2⟩
      exact sub_eq_zero.mp (Subtype.ext ((Submodule.mem_bot ℚ).mp h0))
    have hψ_surj : Function.Surjective ψ := by
      rintro ⟨_, ⟨z, hz, rfl⟩⟩
      have hxZ : (⟨z.1, hz⟩ : bigradedSub k W) ∈ Bk ⊔ C := hsup_eq.symm ▸ z.2
      rcases Submodule.mem_sup.mp hxZ with ⟨b, hb, c, hc, hbc⟩
      have hb0 : qC ⟨b.1, hBk_le hb⟩ = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr ((hrange_iff b (hBk_le hb)).mpr hb)
      refine ⟨⟨c, hc⟩, Subtype.ext ?_⟩
      change qC ⟨c.1, hc.2⟩ = qC z
      have hsum : qC z = qC ⟨b.1, hBk_le hb⟩ + qC ⟨c.1, hc.2⟩ := by
        rw [← map_add]
        exact congrArg qC (Subtype.ext (congrArg Subtype.val hbc).symm)
      rw [hsum, hb0, zero_add]
    have hCdim : Module.finrank ℚ C = Module.finrank ℚ (bigradedCohSub k W) :=
      (LinearEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩).finrank_eq
    have hBdim : Module.finrank ℚ Bk = bDim k := rfl
    omega
  have hle_W : ∀ k : Fin 7, bigradedCohSub k.1 W ≤ weightCohSub W := fun k => by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, bigradedSub_le_weightRange k.1 W hz, rfl⟩
  let M : Fin 7 → Submodule ℚ (weightCohSub W) :=
    fun k => (bigradedCohSub k.1 W).comap (weightCohSub W).subtype
  have hM_dim : ∀ k : Fin 7,
      Module.finrank ℚ (M k) = Module.finrank ℚ (bigradedCohSub k.1 W) := fun k => by
    let eM : M k ≃ₗ[ℚ] bigradedCohSub k.1 W :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun y => ⟨⟨y.1, hle_W k y.2⟩, y.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact eM.finrank_eq
  have hsum_le : (∑ k ∈ Finset.range 7, Module.finrank ℚ (bigradedCohSub k W)) ≤
      Module.finrank ℚ (weightCohSub W) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => Module.finrank ℚ (bigradedCohSub k W)) 7]
    simp_rw [← hM_dim]
    refine finrank_sum_le_of_indep M fun u hu hsum k => Subtype.ext ?_
    have hsum' : (∑ i : Fin 7, (u i).1) = 0 := by
      simpa [AddSubmonoidClass.coe_finsetSum] using congrArg Subtype.val hsum
    let Bsub := (LinearMap.range (cartanDiff R3 quadF)).submoduleOf
      (LinearMap.ker (cartanDiff R3 quadF))
    let qC := Submodule.mkQ Bsub
    have hmem : ∀ i : Fin 7, ∃ (z : CartanModel R3 6)
        (hz : z ∈ LinearMap.ker (cartanDiff R3 quadF)),
        z ∈ bigradedSub i.1 W ∧ (u i).1 = qC ⟨z, hz⟩ := by
      intro i
      rcases hu i with ⟨z, hz, hzu⟩
      exact ⟨z.1, z.2, hz, hzu.symm⟩
    choose z hz_ker hz_bi hzu using hmem
    have hsum_mk : (∑ i : Fin 7, (u i).1) =
        qC ⟨∑ i : Fin 7, z i, Submodule.sum_mem _ fun i _ => hz_ker i⟩ := by
      conv_lhs => arg 2; ext i; rw [hzu i]
      rw [← map_sum]
      exact congrArg qC (Subtype.ext (AddSubmonoidClass.coe_finsetSum _ _))
    rw [hsum_mk] at hsum'
    have hmem_range : (∑ i : Fin 7, z i) ∈ LinearMap.range (cartanDiff R3 quadF) :=
      (Submodule.Quotient.mk_eq_zero Bsub).mp hsum'
    rcases hmem_range with ⟨c, hc⟩
    have hproj := congrArg (extProj k.1) hc
    rw [extProj_diff, map_sum] at hproj
    have honly : (∑ i : Fin 7, extProj k.1 (z i)) = z k := by
      rw [Finset.sum_eq_single k]
      · funext S
        simp only [extProj, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases hS : S.card = k.1
        · rw [if_pos hS]
        · rw [if_neg hS, (mem_bigradedSub.mp (hz_bi k) S).2 fun ⟨h, _⟩ => hS h]
      · intro i _ hik
        funext S
        simp only [extProj, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
        by_cases hS : S.card = k.1
        · rw [if_pos hS,
            (mem_bigradedSub.mp (hz_bi i) S).2 fun ⟨h, _⟩ => hik (Fin.ext (h.symm.trans hS))]
        · rw [if_neg hS]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [honly] at hproj
    rw [hzu k]
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (show z k ∈ LinearMap.range (cartanDiff R3 quadF) from ⟨extProj (k.1 + 1) c, hproj⟩)
  have halt : eulerWeight W =
      ∑ k ∈ Finset.range 7, (-1 : ℤ) ^ k * (Module.finrank ℚ (bigradedCohSub k W) : ℤ) := by
    have hd0 : bigradedDim 0 W = zDim 0 := by
      simp [zDim, (finiteDimensional_bigraded 0 W).2]
    have hr0 : bigradedDim 1 W = zDim 1 + bDim 0 := hrn 0
    have hr1 : bigradedDim 2 W = zDim 2 + bDim 1 := hrn 1
    have hr2 : bigradedDim 3 W = zDim 3 + bDim 2 := hrn 2
    have hr3 : bigradedDim 4 W = zDim 4 + bDim 3 := hrn 3
    have hr4 : bigradedDim 5 W = zDim 5 + bDim 4 := hrn 4
    have hr5 : bigradedDim 6 W = zDim 6 + bDim 5 := hrn 5
    have hl0 := hle_zb 0; have hl1 := hle_zb 1; have hl2 := hle_zb 2
    have hl3 := hle_zb 3; have hl4 := hle_zb 4; have hl5 := hle_zb 5; have hl6 := hle_zb 6
    simp only [eulerWeight, Finset.sum_range_succ, Finset.sum_range_zero, hcoh_dim]
    omega
  have habs : |eulerWeight W| ≤
      (∑ k ∈ Finset.range 7, Module.finrank ℚ (bigradedCohSub k W) : ℕ) := by
    rw [halt, abs_le]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    omega
  exact habs.trans (by exact_mod_cast hsum_le)

/-- Main lower bound `36 ≤ Module.finrank ℚ (CartanCohomology R3 quadF)`. -/
private lemma thirty_six_le_finrank_cartan_quadF :
    36 ≤ Module.finrank ℚ (CartanCohomology R3 quadF) := by
  have : FiniteDimensional ℚ (CartanCohomology R3 quadF) := finiteDimensional_cartan_quadF
  let ws : Fin 8 → ℕ := ![0, 1, 3, 4, 5, 6, 8, 9]
  have hws_inj : Function.Injective ws := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [ws] at hij ⊢
  have hsup : (∑ i : Fin 8, Module.finrank ℚ (weightCohSub (ws i))) ≤
      Module.finrank ℚ (CartanCohomology R3 quadF) := by
    refine finrank_sum_le_of_indep (fun i => weightCohSub (ws i)) fun u hu hsum k => ?_
    let Bsub := (LinearMap.range (cartanDiff R3 quadF)).submoduleOf
      (LinearMap.ker (cartanDiff R3 quadF))
    let qC := Submodule.mkQ Bsub
    have hmem : ∀ i : Fin 8, ∃ (c : CartanModel R3 6)
        (hc : weightProj (ws i) c ∈ LinearMap.ker (cartanDiff R3 quadF)),
        u i = qC ⟨weightProj (ws i) c, hc⟩ := by
      intro i
      rcases hu i with ⟨z, ⟨c, hcz⟩, hzu⟩
      refine ⟨c, by rw [hcz]; exact z.2, ?_⟩
      rw [← hzu]; exact congrArg qC (Subtype.ext hcz.symm)
    choose c hc_ker hcu using hmem
    have hsum_mk : (∑ i : Fin 8, u i) =
        qC ⟨∑ i : Fin 8, weightProj (ws i) (c i),
          Submodule.sum_mem _ fun i _ => hc_ker i⟩ := by
      conv_lhs => arg 2; ext i; rw [hcu i]
      rw [← map_sum]
      exact congrArg qC (Subtype.ext (AddSubmonoidClass.coe_finsetSum _ _))
    rw [hsum_mk] at hsum
    have hmem_range : (∑ i : Fin 8, weightProj (ws i) (c i)) ∈
        LinearMap.range (cartanDiff R3 quadF) :=
      (Submodule.Quotient.mk_eq_zero Bsub).mp hsum
    rcases hmem_range with ⟨b, hb⟩
    have hproj := congrArg (weightProj (ws k)) hb
    rw [weightProj_comm_diff, map_sum] at hproj
    have honly : (∑ i : Fin 8, weightProj (ws k) (weightProj (ws i) (c i))) =
        weightProj (ws k) (c k) := by
      rw [Finset.sum_eq_single k]
      · exact weightProj_idem (ws k) (c k)
      · intro i _ hik
        exact weightProj_orth (fun h => hik (hws_inj h.symm)) (c i)
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [honly] at hproj
    rw [hcu k]
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (show weightProj (ws k) (c k) ∈ LinearMap.range (cartanDiff R3 quadF) from
        ⟨weightProj (ws k) b, hproj⟩)
  have heuler : ∀ i : Fin 8,
      (![1, 3, 8, 6, 6, 8, 3, 1] : Fin 8 → ℤ) i ≤
        (Module.finrank ℚ (weightCohSub (ws i)) : ℤ) := by
    intro i
    refine le_trans ?_ (abs_eulerWeight_le_finrank (ws i))
    fin_cases i <;>
      simp [ws, eulerWeight, bigradedDim, Finset.sum_range_succ, Nat.choose]
  have hsum36 : (36 : ℤ) ≤ ∑ i : Fin 8, (Module.finrank ℚ (weightCohSub (ws i)) : ℤ) := by
    have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 8)))
      (fun i _ => heuler i)
    have hlhs : (∑ i : Fin 8, (![1, 3, 8, 6, 6, 8, 3, 1] : Fin 8 → ℤ) i) = 36 := by
      simp [Fin.sum_univ_eight]
    linarith
  have hsum_nat : 36 ≤ ∑ i : Fin 8, Module.finrank ℚ (weightCohSub (ws i)) := by
    exact_mod_cast hsum36
  exact hsum_nat.trans hsup

end

end OMA.Mo231379Proof

/-- Disproof of the general rational cohomology dimension formula for compact connected
homogeneous spaces `G/K`, witnessed by `G/K = SU(2)^6 / T^3` in `U(12)` (`36 ≠ 4 · 2^3`). -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_231379.main) := by
  open OMA.S_mo_231379 OMA.Mo231379Proof in
  intro hmain
  have heq := hmain 12 groupG groupK torusG groupK
    isCompactConnected_G isCompactConnected_K hK_le_G
    isMaximalTorus_TG isMaximalTorus_K hTK_le
    6 genG isHomPolyBasis_genG resF (fun _ => rfl)
  have hfun : (fun i : Fin 6 => bkEquiv (resF i)) = quadF := funext bkEquiv_resF
  have hlhs : Module.finrank ℚ
      (CartanCohomology (classifyingCohomology groupK groupK) resF) =
      Module.finrank ℚ (CartanCohomology R3 quadF) :=
    (cartanCohomologyEquiv bkEquiv resF).finrank_eq.trans
      (congrArg (fun g : Fin 6 → R3 => Module.finrank ℚ (CartanCohomology R3 g)) hfun)
  have hrhsA : Module.finrank ℚ
      (classifyingImage (classifyingCohomology groupK groupK) resF) = 4 :=
    ((finrank_classifyingImage_congr bkEquiv resF).trans
      (congrArg (fun g : Fin 6 → R3 => Module.finrank ℚ (classifyingImage R3 g)) hfun)).trans
      finrank_classifyingImage_quadF
  have h32 : Module.finrank ℚ (CartanCohomology R3 quadF) = 32 := by
    rw [← hlhs, heq, hrhsA, torusRank_G, torusRank_K]
    norm_num
  have h36 := thirty_six_le_finrank_cartan_quadF
  omega
