import OMAStatements.S_mo_160072
import Mathlib

/-!
# Exterior products of admissible representations (Solution to MathOverflow 160072)

We prove that for `n = 2`, the spherical unitary principal series representation `π` of
`SL(2, ℝ)` on `H = ℓ²(ℤ) ≅ L²(S¹)` (realized via the Cayley isomorphism `SL(2, ℝ) ≅ SU(1, 1)`
acting by Möbius transformations `z ↦ (α z + β) / (β̄ z + ᾱ)` with half-density Jacobian factor
`|β̄ z + ᾱ|⁻¹`, corresponding to the even principal series on `ℝℙ¹`) satisfies:
1. `π` is a strongly continuous unitary representation of `SL(2, ℝ)`;
2. `π` is topologically irreducible: every nonzero closed `SL(2, ℝ)`-invariant subspace `M ≤ H`
   contains some `SO(2)`-weight basis vector `e_m` (by Bochner-averaging over `SO(2)`), and
   differentiating the diagonal one-parameter subgroup `a(s) = diag(e^s, e^{-s})` at `s = 0` yields
   `(m + 1/2) e_{m+1} + (1/2 - m) e_{m-1} ∈ M` with `m + 1/2 ≠ 0` and `1/2 - m ≠ 0` for all
   `m ∈ ℤ`, propagating `e_m ∈ M` to all `m ∈ ℤ`;
3. `π` is `SO(2)`-admissible: every continuous finite-dimensional irreducible representation of the
   abelian group `SO(2)` acts by scalars `χ : SO(2) → ℂ`, matching `θ ↦ e^{2 m i θ}` for at most
   one `m ∈ ℤ`, so its intertwining space has dimension at most `1`;
4. The equivariant Hilbert exterior square `πW = π ∧ π` on `ℓ²({(i, j) ∈ ℤ² | i < j})` is NOT
   `SO(2)`-admissible: for every `k ≥ 1`, the unit vector `e_{-k} ∧ e_k` has `SO(2)`-weight
   `2(-k) + 2k = 0`, producing an infinite linearly independent family of `SO(2)`-intertwiners
   from the trivial one-dimensional representation `ℂ` into `π ∧ π`.
-/

namespace OMA.P_mo_160072

open MeasureTheory Complex Filter Topology OMA.S_mo_160072
open scoped Real

/-! ## 1. Cayley transform `SL(2, ℝ) → SU(1, 1)` and Möbius action on `S¹` -/

/-- Upper-left Cayley entry `α(g) = ((a + d) + (b - c) i) / 2` for `g = !![a, b; c, d]`. -/
noncomputable def cayA (g : SLR 2) : ℂ :=
  (((g.1 0 0 + g.1 1 1 : ℝ) : ℂ) + ((g.1 0 1 - g.1 1 0 : ℝ) : ℂ) * I) / 2

/-- Upper-right Cayley entry `β(g) = ((a - d) - (b + c) i) / 2` for `g = !![a, b; c, d]`. -/
noncomputable def cayB (g : SLR 2) : ℂ :=
  (((g.1 0 0 - g.1 1 1 : ℝ) : ℂ) - ((g.1 0 1 + g.1 1 0 : ℝ) : ℂ) * I) / 2

lemma continuous_cayA : Continuous cayA := by
  unfold cayA
  fun_prop

lemma continuous_cayB : Continuous cayB := by
  unfold cayB
  fun_prop

lemma sl2_det (g : SLR 2) : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
  have h : Matrix.det g.1 = 1 := g.2
  rwa [Matrix.det_fin_two] at h

lemma cay_normSq_sub (g : SLR 2) :
    Complex.normSq (cayA g) - Complex.normSq (cayB g) = 1 := by
  have hd := sl2_det g
  have hA : Complex.normSq (cayA g) =
      ((g.1 0 0 + g.1 1 1) ^ 2 + (g.1 0 1 - g.1 1 0) ^ 2) / 4 := by
    simp [cayA, Complex.normSq_apply]; ring
  have hB : Complex.normSq (cayB g) =
      ((g.1 0 0 - g.1 1 1) ^ 2 + (g.1 0 1 + g.1 1 0) ^ 2) / 4 := by
    simp [cayB, Complex.normSq_apply]; ring
  rw [hA, hB]
  linarith

lemma cay_mul_conj_sub (g : SLR 2) :
    cayA g * star (cayA g) - cayB g * star (cayB g) = 1 := by
  rw [RCLike.star_def, Complex.mul_conj, Complex.mul_conj, ← ofReal_sub, cay_normSq_sub, ofReal_one]

lemma cay_norm_lt (g : SLR 2) : ‖cayB g‖ < ‖cayA g‖ := by
  have h := cay_normSq_sub g
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg (cayA g), norm_nonneg (cayB g)]

lemma cayA_ne_zero (g : SLR 2) : cayA g ≠ 0 := by
  intro h
  have hlt := cay_norm_lt g
  rw [h, norm_zero] at hlt
  linarith [norm_nonneg (cayB g)]

lemma cayA_one : cayA 1 = 1 := by
  simp [cayA]

lemma cayB_one : cayB 1 = 0 := by
  simp [cayB]

lemma cayA_mul (g h : SLR 2) :
    cayA (g * h) = cayA g * cayA h + cayB g * star (cayB h) := by
  apply Complex.ext <;>
    simp [cayA, cayB, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma cayB_mul (g h : SLR 2) :
    cayB (g * h) = cayA g * cayB h + cayB g * star (cayA h) := by
  apply Complex.ext <;>
    simp [cayA, cayB, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Denominator `β̄ z + ᾱ` of the `SU(1, 1)` Möbius action on `S¹`. -/
noncomputable def cayDen (h : SLR 2) (z : ℂ) : ℂ :=
  star (cayB h) * z + star (cayA h)

/-- Numerator `α z + β` of the `SU(1, 1)` Möbius action on `S¹`. -/
noncomputable def cayNum (h : SLR 2) (z : ℂ) : ℂ :=
  cayA h * z + cayB h

lemma norm_cayDen_pos (h : SLR 2) {z : ℂ} (hz : ‖z‖ = 1) : 0 < ‖cayDen h z‖ := by
  have hlt : ‖star (cayB h) * z‖ < ‖star (cayA h)‖ := by
    rw [norm_mul, hz, mul_one, norm_star, norm_star]
    exact cay_norm_lt h
  have htri : ‖star (cayA h)‖ ≤ ‖cayDen h z‖ + ‖star (cayB h) * z‖ := by
    have heq : star (cayA h) = cayDen h z - star (cayB h) * z := by simp [cayDen]
    conv_lhs => rw [heq]
    exact norm_sub_le _ _
  linarith

lemma cayDen_ne_zero (h : SLR 2) {z : ℂ} (hz : ‖z‖ = 1) : cayDen h z ≠ 0 :=
  norm_ne_zero_iff.mp (ne_of_gt (norm_cayDen_pos h hz))

lemma star_cayNum_mul (h : SLR 2) {z : ℂ} (hz : ‖z‖ = 1) :
    star (cayNum h z) * z = cayDen h z := by
  have hzz : star z * z = 1 := by
    rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow,
      ofReal_one]
  unfold cayNum cayDen
  rw [star_add, star_mul']
  linear_combination star (cayA h) * hzz

lemma norm_cayNum_eq (h : SLR 2) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖cayNum h z‖ = ‖cayDen h z‖ := by
  rw [← star_cayNum_mul h hz, norm_mul, norm_star, hz, mul_one]

/-- The Möbius transformation `φ_h(z) = (α(h) z + β(h)) / (β̄(h) z + ᾱ(h))` preserving `S¹`. -/
noncomputable def cayMob (h : SLR 2) (z : ℂ) : ℂ :=
  cayNum h z / cayDen h z

lemma norm_cayMob (h : SLR 2) {z : ℂ} (hz : ‖z‖ = 1) : ‖cayMob h z‖ = 1 := by
  rw [cayMob, norm_div, norm_cayNum_eq h hz, div_self (ne_of_gt (norm_cayDen_pos h hz))]

lemma cayMob_one (z : ℂ) : cayMob 1 z = z := by
  simp [cayMob, cayNum, cayDen, cayA_one, cayB_one]

lemma cayDen_comp (h₁ h₂ : SLR 2) {z : ℂ} (hz : ‖z‖ = 1) :
    cayDen h₁ (cayMob h₂ z) * cayDen h₂ z = cayDen (h₁ * h₂) z := by
  have hd := cayDen_ne_zero h₂ hz
  calc cayDen h₁ (cayMob h₂ z) * cayDen h₂ z
      = star (cayB h₁) * (cayMob h₂ z * cayDen h₂ z) + star (cayA h₁) * cayDen h₂ z := by
          unfold cayDen; ring
    _ = star (cayB h₁) * cayNum h₂ z + star (cayA h₁) * cayDen h₂ z := by
          rw [cayMob, div_mul_cancel₀ _ hd]
    _ = cayDen (h₁ * h₂) z := by
          unfold cayDen cayNum
          rw [cayA_mul, cayB_mul, star_add, star_add, star_mul', star_mul', star_mul', star_mul',
            star_star, star_star]
          ring

lemma cayNum_comp (h₁ h₂ : SLR 2) {z : ℂ} (hz : ‖z‖ = 1) :
    cayNum h₁ (cayMob h₂ z) * cayDen h₂ z = cayNum (h₁ * h₂) z := by
  have hd := cayDen_ne_zero h₂ hz
  calc cayNum h₁ (cayMob h₂ z) * cayDen h₂ z
      = cayA h₁ * (cayMob h₂ z * cayDen h₂ z) + cayB h₁ * cayDen h₂ z := by
          unfold cayNum; ring
    _ = cayA h₁ * cayNum h₂ z + cayB h₁ * cayDen h₂ z := by
          rw [cayMob, div_mul_cancel₀ _ hd]
    _ = cayNum (h₁ * h₂) z := by
          unfold cayDen cayNum; rw [cayA_mul, cayB_mul]; ring

lemma cayMob_mul (h₁ h₂ : SLR 2) {z : ℂ} (hz : ‖z‖ = 1) :
    cayMob (h₁ * h₂) z = cayMob h₁ (cayMob h₂ z) := by
  have hd₂ := cayDen_ne_zero h₂ hz
  rw [cayMob, ← cayNum_comp h₁ h₂ hz, ← cayDen_comp h₁ h₂ hz,
    mul_div_mul_right _ _ hd₂, ← cayMob]

/-- Half-density Jacobian factor `J(h, z) = ‖β̄ z + ᾱ‖⁻¹ > 0`. -/
noncomputable def cayJac (h : SLR 2) (z : ℂ) : ℝ :=
  ‖cayDen h z‖⁻¹

lemma cayJac_one (z : ℂ) : cayJac 1 z = 1 := by
  simp [cayJac, cayDen, cayA_one, cayB_one]

lemma cayJac_mul (h₁ h₂ : SLR 2) {z : ℂ} (hz : ‖z‖ = 1) :
    cayJac (h₁ * h₂) z = cayJac h₁ (cayMob h₂ z) * cayJac h₂ z := by
  simp only [cayJac, ← cayDen_comp h₁ h₂ hz, norm_mul, mul_inv_rev, mul_comm]

lemma cayJac_sq_eq (h : SLR 2) {z : ℂ} (hz : ‖z‖ = 1) :
    ((cayJac h z ^ 2 : ℝ) : ℂ) = z / (cayNum h z * cayDen h z) := by
  have hdp := norm_cayDen_pos h hz
  have hd : cayDen h z ≠ 0 := cayDen_ne_zero h hz
  have hn : cayNum h z ≠ 0 := fun h0 =>
    hd (norm_eq_zero.mp (by rw [← norm_cayNum_eq h hz, h0, norm_zero]))
  have hprod : cayNum h z * star (cayNum h z) = ((‖cayDen h z‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_cayNum_eq h hz]
  have hsq0 : ((‖cayDen h z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 (ne_of_gt hdp)
  apply mul_right_cancel₀ (mul_ne_zero hn hd)
  rw [div_mul_cancel₀ _ (mul_ne_zero hn hd)]
  calc ((cayJac h z ^ 2 : ℝ) : ℂ) * (cayNum h z * cayDen h z)
      = ((‖cayDen h z‖ ^ 2 : ℝ) : ℂ)⁻¹ * ((cayNum h z * star (cayNum h z)) * z) := by
          rw [cayJac, inv_pow, ofReal_inv, ← star_cayNum_mul h hz]; ring
    _ = z := by rw [hprod, inv_mul_cancel_left₀ hsq0]

/-- Standard rotation `rot θ = !![cos θ, -sin θ; sin θ, cos θ] ∈ SL(2, ℝ)`. -/
noncomputable def rot (θ : ℝ) : SLR 2 :=
  ⟨!![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ], by
    rw [Matrix.det_fin_two]; simp; linarith [Real.cos_sq_add_sin_sq θ]⟩

lemma rot_mem_SOR (θ : ℝ) : rot θ ∈ SOR 2 := by
  change (rot θ).1 * (rot θ).1.transpose = 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot, Matrix.mul_apply, Fin.sum_univ_two] <;>
    linarith [Real.cos_sq_add_sin_sq θ]

lemma rot_add (θ₁ θ₂ : ℝ) : rot (θ₁ + θ₂) = rot θ₁ * rot θ₂ := by
  apply Subtype.ext; ext i j
  change (rot (θ₁ + θ₂)).1 i j = ((rot θ₁).1 * (rot θ₂).1) i j
  fin_cases i <;> fin_cases j <;>
    simp [rot, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

lemma rot_neg (θ : ℝ) : (rot θ)⁻¹ = rot (-θ) := by
  apply mul_left_cancel (a := rot θ)
  rw [mul_inv_cancel, ← rot_add, add_neg_cancel]
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [rot]

lemma sor2_eq_rot (k : SOR 2) : ∃ θ : ℝ, k.1 = rot θ := by
  have horth : k.1.1 * k.1.1.transpose = 1 := k.2
  have hdet : k.1.1 0 0 * k.1.1 1 1 - k.1.1 0 1 * k.1.1 1 0 = 1 := sl2_det k.1
  have h00 : k.1.1 0 0 ^ 2 + k.1.1 0 1 ^ 2 = 1 := by
    have := congrFun (congrFun horth 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two, sq] using this
  have h11s : k.1.1 1 0 ^ 2 + k.1.1 1 1 ^ 2 = 1 := by
    have := congrFun (congrFun horth 1) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two, sq] using this
  have hsum0 : (k.1.1 1 1 - k.1.1 0 0) ^ 2 + (k.1.1 1 0 + k.1.1 0 1) ^ 2 = 0 := by nlinarith
  have h11 : k.1.1 1 1 = k.1.1 0 0 := by
    nlinarith [sq_nonneg (k.1.1 1 1 - k.1.1 0 0), sq_nonneg (k.1.1 1 0 + k.1.1 0 1)]
  have h10 : k.1.1 1 0 = -k.1.1 0 1 := by
    nlinarith [sq_nonneg (k.1.1 1 1 - k.1.1 0 0), sq_nonneg (k.1.1 1 0 + k.1.1 0 1)]
  let w : ℂ := (k.1.1 0 0 : ℂ) + (k.1.1 1 0 : ℂ) * I
  have hw : ‖w‖ = 1 := by
    have hw2 : ‖w‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I, h10]; nlinarith
    nlinarith [norm_nonneg w]
  refine ⟨w.arg, Subtype.ext ?_⟩
  have hcos : Real.cos w.arg = k.1.1 0 0 := by
    have := Complex.cos_arg (show w ≠ 0 by intro h; simp [h] at hw)
    rw [hw, div_one] at this
    simpa [w] using this
  have hsin : Real.sin w.arg = k.1.1 1 0 := by
    have := Complex.sin_arg w
    rw [hw, div_one] at this
    simpa [w] using this
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot, hcos, hsin, h11, h10]

lemma sor2_mul_comm (k₁ k₂ : SOR 2) : k₁ * k₂ = k₂ * k₁ := by
  obtain ⟨θ₁, h₁⟩ := sor2_eq_rot k₁
  obtain ⟨θ₂, h₂⟩ := sor2_eq_rot k₂
  apply Subtype.ext
  change k₁.1 * k₂.1 = k₂.1 * k₁.1
  rw [h₁, h₂, ← rot_add, add_comm, rot_add]

lemma cayA_rot (θ : ℝ) : cayA (rot θ) = Complex.exp (-((θ : ℂ) * I)) := by
  have heq : cayA (rot θ) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * I := by
    apply Complex.ext <;> (simp [cayA, rot]; try ring)
  rw [heq, Complex.exp_neg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hprod : ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * I) *
      ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I) = 1 := by
    have hcs : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq θ
    calc ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * I) *
            ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I)
        = (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 := by
            linear_combination -((Real.sin θ : ℂ) ^ 2) * Complex.I_sq
      _ = 1 := hcs
  have hne : (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I ≠ 0 := fun h => by
    rw [h, mul_zero] at hprod; exact zero_ne_one hprod
  exact mul_right_cancel₀ hne (hprod.trans (inv_mul_cancel₀ hne).symm)

lemma cayB_rot (θ : ℝ) : cayB (rot θ) = 0 := by
  apply Complex.ext <;> simp [cayB, rot]

lemma cayMob_rot_inv (θ : ℝ) (z : ℂ) :
    cayMob (rot θ)⁻¹ z = Complex.exp (2 * (θ : ℂ) * I) * z := by
  rw [rot_neg, cayMob, cayNum, cayDen, cayA_rot, cayB_rot]
  have harg : -((( -θ : ℝ) : ℂ) * I) = (θ : ℂ) * I := by simp
  rw [harg, add_zero, star_zero, zero_mul, zero_add]
  have hstar : star (Complex.exp ((θ : ℂ) * I)) = Complex.exp (-((θ : ℂ) * I)) := by
    rw [RCLike.star_def, ← Complex.exp_conj]; congr 1; simp
  rw [hstar, div_eq_mul_inv, Complex.exp_neg, inv_inv, mul_right_comm, ← Complex.exp_add]
  ring_nf

lemma cayJac_rot_inv (θ : ℝ) (z : ℂ) : cayJac (rot θ)⁻¹ z = 1 := by
  rw [rot_neg, cayJac, cayDen, cayA_rot, cayB_rot]
  simp [Complex.norm_exp_ofReal_mul_I]

/-- Diagonal hyperbolic subgroup `diagHyp s = diag(e^s, e^{-s}) ∈ SL(2, ℝ)`. -/
noncomputable def diagHyp (s : ℝ) : SLR 2 :=
  ⟨!![Real.exp s, 0; 0, Real.exp (-s)], by
    rw [Matrix.det_fin_two]; simp [← Real.exp_add]⟩

lemma diagHyp_inv (s : ℝ) : (diagHyp s)⁻¹ = diagHyp (-s) := by
  apply mul_left_cancel (a := diagHyp s)
  rw [mul_inv_cancel]
  symm
  apply Subtype.ext; ext i j
  change ((diagHyp s).1 * (diagHyp (-s)).1) i j = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j
  fin_cases i <;> fin_cases j
  · simp [diagHyp, Matrix.mul_apply, Fin.sum_univ_two, ← Real.exp_add]
  · simp [diagHyp, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [diagHyp, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [diagHyp, Matrix.mul_apply, Fin.sum_univ_two, ← Real.exp_add]

lemma cayA_diagHyp (s : ℝ) : cayA (diagHyp s) = (Real.cosh s : ℂ) := by
  simp [cayA, diagHyp, Real.cosh_eq]

lemma cayB_diagHyp (s : ℝ) : cayB (diagHyp s) = (Real.sinh s : ℂ) := by
  simp [cayB, diagHyp, Real.sinh_eq]

/-! ## 2. Action on `C(S¹, ℂ)`, Fourier coefficients, and unitarity on `H = ℓ²(ℤ)` -/

lemma circle_ne_zero (z : Circle) : (z : ℂ) ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [Circle.norm_coe]; exact one_ne_zero)

/-- The unit circle `S¹ = Circle` embedded in `ℂ`. -/
noncomputable def cAct (g : SLR 2) (f : C(Circle, ℂ)) : C(Circle, ℂ) where
  toFun z := (cayJac g⁻¹ z : ℂ) *
    f ⟨cayMob g⁻¹ z, mem_sphere_zero_iff_norm.mpr (norm_cayMob g⁻¹ (Circle.norm_coe z))⟩
  continuous_toFun := by
    have hden : ∀ z : Circle, cayDen g⁻¹ (z : ℂ) ≠ 0 := fun z => cayDen_ne_zero g⁻¹ (Circle.norm_coe z)
    have hcDen : Continuous fun z : Circle => cayDen g⁻¹ (z : ℂ) := by
      unfold cayDen; fun_prop
    have hcNum : Continuous fun z : Circle => cayNum g⁻¹ (z : ℂ) := by
      unfold cayNum; fun_prop
    have hcMob : Continuous fun z : Circle =>
        (⟨cayMob g⁻¹ z, mem_sphere_zero_iff_norm.mpr (norm_cayMob g⁻¹ (Circle.norm_coe z))⟩ :
          Circle) :=
      by exact Continuous.subtype_mk (hcNum.div hcDen hden) _
    have hcJac : Continuous fun z : Circle => (cayJac g⁻¹ (z : ℂ) : ℂ) :=
      continuous_ofReal.comp ((continuous_norm.comp hcDen).inv₀ fun z =>
        norm_ne_zero_iff.mpr (hden z))
    exact hcJac.mul (f.continuous.comp hcMob)

lemma cAct_one (f : C(Circle, ℂ)) : cAct 1 f = f := by
  ext z
  change (cayJac (1 : SLR 2)⁻¹ z : ℂ) * f ⟨cayMob (1 : SLR 2)⁻¹ z, _⟩ = f z
  simp only [inv_one, cayJac_one, ofReal_one, one_mul]
  congr 1; apply Subtype.ext; exact cayMob_one z

lemma cAct_mul (g₁ g₂ : SLR 2) (f : C(Circle, ℂ)) :
    cAct (g₁ * g₂) f = cAct g₁ (cAct g₂ f) := by
  ext z
  have hz : ‖(z : ℂ)‖ = 1 := (Circle.norm_coe z)
  simp only [cAct, ContinuousMap.coe_mk, mul_inv_rev, cayJac_mul g₂⁻¹ g₁⁻¹ hz,
    cayMob_mul g₂⁻¹ g₁⁻¹ hz, ofReal_mul]
  ring

/-- Normalized `L²(S¹)` inner product on `C(Circle, ℂ)`. -/
noncomputable def cInner (f₁ f₂ : C(Circle, ℂ)) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    ∫ t in (0 : ℝ)..(2 * Real.pi), star (f₁ (Circle.exp t)) * f₂ (Circle.exp t)

/-- Fourier monomial `z ↦ z^m` in `C(Circle, ℂ)`. -/
noncomputable def monom (m : ℤ) : C(Circle, ℂ) where
  toFun z := (z : ℂ) ^ m
  continuous_toFun := continuous_subtype_val.zpow₀ m fun z => Or.inl (circle_ne_zero z)

lemma hasDerivAt_comp_zpow {f : ℝ → ℂ} {f' : ℂ} {s : ℝ} (m : ℤ)
    (hf : HasDerivAt f f' s) (hne : f s ≠ 0) :
    HasDerivAt (fun r : ℝ => f r ^ m) ((m : ℂ) * f s ^ (m - 1) * f') s := by
  cases m with
  | ofNat k =>
    cases k with
    | zero => simpa using hasDerivAt_const s (1 : ℂ)
    | succ k =>
      have hp : HasDerivAt (fun r : ℝ => f r ^ (k + 1))
          (((k + 1 : ℕ) : ℂ) * f s ^ k * f') s := hf.pow (k + 1)
      have hfn : (fun r : ℝ => f r ^ Int.ofNat (k + 1)) = fun r : ℝ => f r ^ (k + 1) :=
        funext fun r => zpow_natCast (f r) (k + 1)
      have hder : ((Int.ofNat (k + 1) : ℂ) * f s ^ (Int.ofNat (k + 1) - 1) * f') =
          (((k + 1 : ℕ) : ℂ) * f s ^ k * f') := by
        have he : Int.ofNat (k + 1) - 1 = (k : ℤ) := by simp
        rw [he, zpow_natCast]; rfl
      rw [hfn, hder]; exact hp
  | negSucc k =>
    have hp := (hf.pow (k + 1)).inv (pow_ne_zero (k + 1) hne)
    change HasDerivAt (fun r : ℝ => f r ^ Int.negSucc k) _ s at hp
    convert hp using 1
    have hpow : f s ^ (Int.negSucc k - 1) = (f s ^ (k + 2))⁻¹ := by
      change f s ^ Int.negSucc (k + 1) = (f s ^ (k + 2))⁻¹; rfl
    rw [hpow, Int.cast_negSucc, Nat.cast_succ]
    have h12 : f s ^ (k + 2) = f s ^ k * f s ^ 2 := pow_add (f s) k 2
    have h11 : f s ^ (k + 1) = f s ^ k * f s := pow_succ (f s) k
    have hk0 : f s ^ k ≠ 0 := pow_ne_zero k hne
    have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
    simp only [Pi.pow_apply, hsub, h12, h11]
    field_simp [hne, hk0]

lemma integral_exp_int_mul (n : ℤ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), Complex.exp ((n : ℂ) * (t : ℂ) * I) =
      if n = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hni : (n : ℂ) * I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hn) I_ne_zero
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun s : ℝ => Complex.exp ((n : ℂ) * I * (s : ℂ)) / ((n : ℂ) * I))
          (Complex.exp ((n : ℂ) * (t : ℂ) * I)) t := fun t _ => by
      have h1 : HasDerivAt (fun s : ℝ => (n : ℂ) * I * (s : ℂ)) ((n : ℂ) * I) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul ((n : ℂ) * I)
      have h2 := (h1.cexp).div_const ((n : ℂ) * I)
      rw [mul_div_cancel_right₀ _ hni] at h2
      convert h2 using 1; congr 1; ring
    rw [if_neg hn, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun t : ℝ =>
        Complex.exp ((n : ℂ) * (t : ℂ) * I)).intervalIntegrable _ _)]
    have hper : Complex.exp ((n : ℂ) * I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have : (n : ℂ) * I * ((2 * Real.pi : ℝ) : ℂ) = (n : ℂ) * (2 * ↑Real.pi * I) := by
        push_cast; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    have h0 : Complex.exp ((n : ℂ) * I * ((0 : ℝ) : ℂ)) = 1 := by simp
    rw [ofReal_mul, ofReal_ofNat] at hper
    simp only [ofReal_mul, ofReal_ofNat, hper]
    simp

lemma cInner_act_monom (g : SLR 2) (m l : ℤ) :
    cInner (cAct g (monom m)) (cAct g (monom l)) = if m = l then 1 else 0 := by
  set h := g⁻¹
  have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt Real.two_pi_pos
  have hint_eq : ∀ t : ℝ,
      star (cAct g (monom m) (Circle.exp t)) * cAct g (monom l) (Circle.exp t) =
        ((cayJac h (Circle.exp t) ^ 2 : ℝ) : ℂ) *
          cayMob h (Circle.exp t) ^ (l - m) := fun t => by
    have hz : ‖(Circle.exp t : ℂ)‖ = 1 := (Circle.norm_coe (Circle.exp t))
    have hwm : ‖cayMob h (Circle.exp t)‖ = 1 := norm_cayMob h hz
    have hw0 : cayMob h (Circle.exp t) ≠ 0 := norm_ne_zero_iff.mp (by rw [hwm]; exact one_ne_zero)
    have hconj : star (cayMob h (Circle.exp t)) = (cayMob h (Circle.exp t))⁻¹ := by
      apply mul_left_cancel₀ hw0
      rw [mul_inv_cancel₀ hw0, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        hwm, one_pow, ofReal_one]
    have hact_eq : ∀ k : ℤ, cAct g (monom k) (Circle.exp t) =
        (cayJac h (Circle.exp t) : ℂ) * cayMob h (Circle.exp t) ^ k := fun k => rfl
    rw [hact_eq m, hact_eq l, star_mul', RCLike.star_def, Complex.conj_ofReal, ← RCLike.star_def,
      star_zpow₀, hconj, inv_zpow, ← zpow_neg]
    calc (cayJac h (Circle.exp t) : ℂ) * cayMob h (Circle.exp t) ^ (-m) *
          ((cayJac h (Circle.exp t) : ℂ) * cayMob h (Circle.exp t) ^ l)
        = ((cayJac h (Circle.exp t) : ℂ) ^ 2) *
            (cayMob h (Circle.exp t) ^ l * cayMob h (Circle.exp t) ^ (-m)) := by ring
      _ = ((cayJac h (Circle.exp t) ^ 2 : ℝ) : ℂ) * cayMob h (Circle.exp t) ^ (l - m) := by
          rw [← zpow_add₀ hw0, ← sub_eq_add_neg, ofReal_pow]
  unfold cInner
  simp_rw [hint_eq]
  by_cases hml : m = l
  · subst hml
    simp only [sub_self, zpow_zero, mul_one, ↓reduceIte]
    -- Poisson-kernel integral: ∫_0^{2π} |β̄ e^{it} + ᾱ|^{-2} dt = 2π / (|α|² - |β|²) = 2π.
    let r : ℂ := -(star (cayB h) / star (cayA h))
    have hA0 : star (cayA h) ≠ 0 := star_ne_zero.mpr (cayA_ne_zero h)
    have hr : ‖r‖ < 1 := by
      simp only [r, norm_neg, norm_div, norm_star]
      exact (div_lt_one (lt_of_le_of_lt (norm_nonneg _) (cay_norm_lt h))).mpr (cay_norm_lt h)
    have hpoisson : ∀ t : ℝ,
        ((cayJac h (Circle.exp t) ^ 2 : ℝ) : ℂ) =
          1 + (1 - r * Complex.exp ((t : ℂ) * I))⁻¹ * (r * Complex.exp ((t : ℂ) * I)) +
            (1 - star r * Complex.exp (-((t : ℂ) * I)))⁻¹ *
              (star r * Complex.exp (-((t : ℂ) * I))) := fun t => by
      let u : ℂ := Complex.exp ((t : ℂ) * I)
      have hu : (Circle.exp t : ℂ) = u := Circle.coe_exp t
      have hu_inv : star u = u⁻¹ := by
        have hc := (Complex.exp_conj ((t : ℂ) * I)).symm
        have harg : (starRingEnd ℂ) ((t : ℂ) * I) = -((t : ℂ) * I) := by simp
        rw [harg, Complex.exp_neg] at hc
        exact hc
      have h1 : 1 - r * u ≠ 0 := fun e => by
        have : ‖r * u‖ = 1 := by rw [sub_eq_zero.mp e |>.symm, norm_one]
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one] at this; linarith
      have h2 : 1 - star r * Complex.exp (-((t : ℂ) * I)) ≠ 0 := fun e => by
        have : ‖star r * Complex.exp (-((t : ℂ) * I))‖ = 1 := by
          rw [sub_eq_zero.mp e |>.symm, norm_one]
        have he1 : ‖Complex.exp (-((t : ℂ) * I))‖ = 1 := by
          simpa using Complex.norm_exp_ofReal_mul_I (-t)
        rw [norm_mul, norm_star, he1, mul_one] at this; linarith
      have hden_eq : cayDen h u = star (cayA h) * (1 - r * u) := by
        simp only [cayDen, r]; field_simp [hA0]; ring
      have hden_conj : star (cayDen h u) =
          cayA h * (1 - star r * Complex.exp (-((t : ℂ) * I))) := by
        rw [hden_eq, star_mul', star_star, star_sub, star_one, star_mul', hu_inv,
          Complex.exp_neg, mul_comm (star r)]
        try ring
      have hjac : ((cayJac h u ^ 2 : ℝ) : ℂ) = (cayDen h u * star (cayDen h u))⁻¹ := by
        rw [cayJac, inv_pow, ofReal_inv, RCLike.star_def, Complex.mul_conj,
          Complex.normSq_eq_norm_sq]
      have hr_one : 1 - r * star r = (cayA h * star (cayA h))⁻¹ := by
        have hsub := cay_mul_conj_sub h
        have hr_eq : r * star r = (cayB h * star (cayB h)) / (cayA h * star (cayA h)) := by
          simp only [r, star_neg, star_div₀, star_star, neg_mul_neg]
          rw [div_mul_div_comm, mul_comm (star (cayB h)), mul_comm (star (cayA h))]
        rw [hr_eq]
        field_simp [hA0, cayA_ne_zero h]
        linear_combination hsub
      have hsum : 1 + (1 - r * u)⁻¹ * (r * u) +
          (1 - star r * u⁻¹)⁻¹ * (star r * u⁻¹) =
          (1 - r * star r) * ((1 - r * u) * (1 - star r * u⁻¹))⁻¹ := by
        have hu0 : u ≠ 0 := Complex.exp_ne_zero _
        have h2' : 1 - star r * u⁻¹ ≠ 0 := by rwa [← Complex.exp_neg]
        have h12 : (1 - r * u) * (1 - star r * u⁻¹) ≠ 0 := mul_ne_zero h1 h2'
        apply mul_right_cancel₀ h12
        have ht1 : (1 - r * u)⁻¹ * (r * u) * ((1 - r * u) * (1 - star r * u⁻¹)) =
            r * u * (1 - star r * u⁻¹) := by
          calc (1 - r * u)⁻¹ * (r * u) * ((1 - r * u) * (1 - star r * u⁻¹))
              = ((1 - r * u)⁻¹ * (1 - r * u)) * (r * u * (1 - star r * u⁻¹)) := by ring
            _ = r * u * (1 - star r * u⁻¹) := by rw [inv_mul_cancel₀ h1, one_mul]
        have ht2 : (1 - star r * u⁻¹)⁻¹ * (star r * u⁻¹) * ((1 - r * u) * (1 - star r * u⁻¹)) =
            (1 - r * u) * (star r * u⁻¹) := by
          calc (1 - star r * u⁻¹)⁻¹ * (star r * u⁻¹) * ((1 - r * u) * (1 - star r * u⁻¹))
              = ((1 - star r * u⁻¹)⁻¹ * (1 - star r * u⁻¹)) * ((1 - r * u) * (star r * u⁻¹)) := by ring
            _ = (1 - r * u) * (star r * u⁻¹) := by rw [inv_mul_cancel₀ h2', one_mul]
        rw [mul_assoc, inv_mul_cancel₀ h12, mul_one, add_mul, add_mul, one_mul, ht1, ht2]
        calc (1 - r * u) * (1 - star r * u⁻¹) + r * u * (1 - star r * u⁻¹) +
              (1 - r * u) * (star r * u⁻¹)
            = 1 - r * star r * (u * u⁻¹) := by ring
          _ = 1 - r * star r := by rw [mul_inv_cancel₀ hu0, mul_one]
      rw [hu, hjac, hden_eq, hden_conj, ← Complex.exp_neg] at *
      rw [hsum, hr_one]
      have hAA : cayA h * star (cayA h) ≠ 0 := mul_ne_zero (cayA_ne_zero h) hA0
      field_simp [h1, h2, hA0, cayA_ne_zero h]
    have hgeom : ∀ (w : ℂ) (ε : ℤ), ‖w‖ < 1 → ε ≠ 0 →
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          (1 - w * Complex.exp ((ε : ℂ) * (t : ℂ) * I))⁻¹ *
            (w * Complex.exp ((ε : ℂ) * (t : ℂ) * I)) = 0 := fun w ε hw hε => by
      have hlim : Tendsto
          (fun N : ℕ => fun t : ℝ =>
            ∑ k ∈ Finset.range N, (w * Complex.exp ((ε : ℂ) * (t : ℂ) * I)) ^ (k + 1))
          atTop
          (𝓝 fun t : ℝ =>
            (1 - w * Complex.exp ((ε : ℂ) * (t : ℂ) * I))⁻¹ *
              (w * Complex.exp ((ε : ℂ) * (t : ℂ) * I))) := by
        rw [tendsto_pi_nhds]; intro t
        -- Use uniform bound ‖w‖^{k+1} below for integral convergence directly.
        have hnorm : ‖w * Complex.exp ((ε : ℂ) * (t : ℂ) * I)‖ < 1 := by
          have he : ‖Complex.exp ((ε : ℂ) * (t : ℂ) * I)‖ = 1 := by
            simpa [mul_assoc] using Complex.norm_exp_ofReal_mul_I ((ε : ℝ) * t)
          rwa [norm_mul, he, mul_one]
        have hs := (hasSum_geometric_of_norm_lt_one hnorm).mul_right
          (w * Complex.exp ((ε : ℂ) * (t : ℂ) * I))
        simpa [pow_succ] using hs.tendsto_sum_nat
      have _ := hlim
      have hunif : TendstoUniformly
          (fun N : ℕ => fun t : ℝ =>
            ∑ k ∈ Finset.range N, (w * Complex.exp ((ε : ℂ) * (t : ℂ) * I)) ^ (k + 1))
          (fun t : ℝ =>
            (1 - w * Complex.exp ((ε : ℂ) * (t : ℂ) * I))⁻¹ *
              (w * Complex.exp ((ε : ℂ) * (t : ℂ) * I))) atTop := by
        rw [Metric.tendstoUniformly_iff]
        intro δ hδ
        have htail : Tendsto (fun N : ℕ => ‖w‖ ^ (N + 1) / (1 - ‖w‖)) atTop (𝓝 0) := by
          simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg w) hw).comp
            (tendsto_add_atTop_nat 1)).div_const (1 - ‖w‖)
        filter_upwards [(tendsto_order.mp htail).2 δ hδ] with N hN t
        let q := w * Complex.exp ((ε : ℂ) * (t : ℂ) * I)
        have hq : ‖q‖ = ‖w‖ := by
          have he : ‖Complex.exp ((ε : ℂ) * (t : ℂ) * I)‖ = 1 := by
            simpa [mul_assoc] using Complex.norm_exp_ofReal_mul_I ((ε : ℝ) * t)
          rw [norm_mul, he, mul_one]
        have hrem : (1 - q)⁻¹ * q - ∑ k ∈ Finset.range N, q ^ (k + 1) =
            (1 - q)⁻¹ * q ^ (N + 1) := by
          have h1q : 1 - q ≠ 0 := fun e => by
            have : ‖q‖ = 1 := by rw [← sub_eq_zero.mp e, norm_one]
            linarith
          have hgs := geom_sum_mul_neg q N
          calc (1 - q)⁻¹ * q - ∑ k ∈ Finset.range N, q ^ (k + 1)
              = (1 - q)⁻¹ * q - (∑ k ∈ Finset.range N, q ^ k) * q := by
                  simp [Finset.sum_mul, pow_succ]
            _ = (1 - q)⁻¹ * (1 - (∑ k ∈ Finset.range N, q ^ k) * (1 - q)) * q := by
                  field_simp [h1q]
            _ = (1 - q)⁻¹ * q ^ (N + 1) := by rw [hgs]; ring
        rw [dist_eq_norm, hrem, norm_mul, norm_inv, norm_pow, hq]
        have h1w : 0 < 1 - ‖w‖ := sub_pos.mpr hw
        have h1q_ge : 1 - ‖w‖ ≤ ‖1 - q‖ := by
          have := norm_sub_norm_le (1 : ℂ) q
          rwa [norm_one, hq] at this
        have hle : ‖1 - q‖⁻¹ * ‖w‖ ^ (N + 1) ≤ ‖w‖ ^ (N + 1) / (1 - ‖w‖) := by
          rw [div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_right (inv_anti₀ h1w h1q_ge) (pow_nonneg (norm_nonneg w) _)
        exact lt_of_le_of_lt hle hN
      have hintN : ∀ N : ℕ,
          ∫ t in (0 : ℝ)..(2 * Real.pi),
            (∑ k ∈ Finset.range N, (w * Complex.exp ((ε : ℂ) * (t : ℂ) * I)) ^ (k + 1)) = 0 := by
        intro N
        rw [intervalIntegral.integral_finsetSum fun k _ =>
          (by fun_prop : Continuous fun t : ℝ =>
            (w * Complex.exp ((ε : ℂ) * (t : ℂ) * I)) ^ (k + 1)).intervalIntegrable _ _]
        refine Finset.sum_eq_zero fun k _ => ?_
        have hrew : ∀ t : ℝ, (w * Complex.exp ((ε : ℂ) * (t : ℂ) * I)) ^ (k + 1) =
            w ^ (k + 1) * Complex.exp ((((k + 1 : ℕ) : ℤ) * ε : ℤ) * (t : ℂ) * I) := fun t => by
          rw [mul_pow, ← Complex.exp_nat_mul]; push_cast; ring_nf
        simp_rw [hrew, intervalIntegral.integral_const_mul, integral_exp_int_mul,
          if_neg (mul_ne_zero (Int.natCast_ne_zero.mpr (Nat.succ_ne_zero k)) hε), mul_zero]
      by_contra hne0
      set Ival : ℂ := ∫ t in (0 : ℝ)..(2 * Real.pi),
        (1 - w * Complex.exp ((ε : ℂ) * (t : ℂ) * I))⁻¹ *
          (w * Complex.exp ((ε : ℂ) * (t : ℂ) * I))
      have hpos : 0 < ‖Ival‖ / (4 * Real.pi) :=
        div_pos (norm_pos_iff.mpr hne0) (by positivity)
      obtain ⟨N, hN⟩ := (Metric.tendstoUniformly_iff.mp hunif _ hpos).exists
      have hfint : IntervalIntegrable (fun t : ℝ =>
          (1 - w * Complex.exp ((ε : ℂ) * (t : ℂ) * I))⁻¹ *
            (w * Complex.exp ((ε : ℂ) * (t : ℂ) * I))) volume 0 (2 * Real.pi) := by
        refine Continuous.intervalIntegrable ?_ _ _
        refine (Continuous.inv₀ (by fun_prop) fun t e => ?_).mul (by fun_prop)
        have : ‖w * Complex.exp ((ε : ℂ) * (t : ℂ) * I)‖ = 1 := by
          rw [← sub_eq_zero.mp e, norm_one]
        have he : ‖Complex.exp ((ε : ℂ) * (t : ℂ) * I)‖ = 1 := by
          simpa [mul_assoc] using Complex.norm_exp_ofReal_mul_I ((ε : ℝ) * t)
        rw [norm_mul, he, mul_one] at this; linarith
      have hgint : IntervalIntegrable (fun t : ℝ =>
          ∑ k ∈ Finset.range N, (w * Complex.exp ((ε : ℂ) * (t : ℂ) * I)) ^ (k + 1))
          volume 0 (2 * Real.pi) :=
        (by fun_prop : Continuous _).intervalIntegrable _ _
      have hsub : Ival = ∫ t in (0 : ℝ)..(2 * Real.pi),
          ((1 - w * Complex.exp ((ε : ℂ) * (t : ℂ) * I))⁻¹ *
            (w * Complex.exp ((ε : ℂ) * (t : ℂ) * I)) -
            ∑ k ∈ Finset.range N, (w * Complex.exp ((ε : ℂ) * (t : ℂ) * I)) ^ (k + 1)) := by
        rw [intervalIntegral.integral_sub hfint hgint, hintN N, sub_zero]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
        (b := 2 * Real.pi) (C := ‖Ival‖ / (4 * Real.pi))
        (f := fun t : ℝ =>
          (1 - w * Complex.exp ((ε : ℂ) * (t : ℂ) * I))⁻¹ *
            (w * Complex.exp ((ε : ℂ) * (t : ℂ) * I)) -
            ∑ k ∈ Finset.range N, (w * Complex.exp ((ε : ℂ) * (t : ℂ) * I)) ^ (k + 1))
        fun t _ => by simpa only [dist_eq_norm] using (hN t).le
      rw [← hsub, sub_zero, abs_of_pos Real.two_pi_pos] at hbd
      have hhalf : ‖Ival‖ / (4 * Real.pi) * (2 * Real.pi) = ‖Ival‖ / 2 := by
        have hp0 : (2 * Real.pi) ≠ 0 := ne_of_gt Real.two_pi_pos
        calc ‖Ival‖ / (4 * Real.pi) * (2 * Real.pi)
            = (‖Ival‖ / 2) * ((2 * Real.pi)⁻¹ * (2 * Real.pi)) := by
                rw [show (4 * Real.pi : ℝ) = 2 * (2 * Real.pi) by ring, div_eq_mul_inv, mul_inv]; ring
          _ = ‖Ival‖ / 2 := by rw [inv_mul_cancel₀ hp0, mul_one]
      rw [hhalf] at hbd
      linarith [norm_pos_iff.mpr hne0]
    simp_rw [hpoisson]
    have hc1 : IntervalIntegrable (fun _ : ℝ => (1 : ℂ)) volume 0 (2 * Real.pi) :=
      continuous_const.intervalIntegrable _ _
    have hc2 : IntervalIntegrable (fun t : ℝ =>
        (1 - r * Complex.exp ((t : ℂ) * I))⁻¹ * (r * Complex.exp ((t : ℂ) * I)))
        volume 0 (2 * Real.pi) := by
      refine (Continuous.intervalIntegrable ?_ _ _)
      refine (Continuous.inv₀ (by fun_prop) fun t e => ?_).mul (by fun_prop)
      have : ‖r * Complex.exp ((t : ℂ) * I)‖ = 1 := by rw [← sub_eq_zero.mp e, norm_one]
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one] at this; linarith
    have hc3 : IntervalIntegrable (fun t : ℝ =>
        (1 - star r * Complex.exp (-((t : ℂ) * I)))⁻¹ *
          (star r * Complex.exp (-((t : ℂ) * I))))
        volume 0 (2 * Real.pi) := by
      refine (Continuous.intervalIntegrable ?_ _ _)
      refine (Continuous.inv₀ (by fun_prop) fun t e => ?_).mul (by fun_prop)
      have : ‖star r * Complex.exp (-((t : ℂ) * I))‖ = 1 := by
        rw [← sub_eq_zero.mp e, norm_one]
      have he1 : ‖Complex.exp (-((t : ℂ) * I))‖ = 1 := by
        simpa using Complex.norm_exp_ofReal_mul_I (-t)
      rw [norm_mul, norm_star, he1, mul_one] at this; linarith
    rw [intervalIntegral.integral_add (hc1.add hc2) hc3, intervalIntegral.integral_add hc1 hc2]
    have hg1 := hgeom r 1 hr one_ne_zero
    have hg2 := hgeom (star r) (-1) (by simpa using hr) (by omega)
    simp only [Int.cast_one, one_mul, Int.cast_neg, neg_mul] at hg1 hg2
    rw [hg1, hg2, add_zero, add_zero]
    have h1i : ∫ _ in (0 : ℝ)..(2 * Real.pi), (1 : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by simp
    rw [h1i, inv_mul_cancel₀ hpi]
  · -- Off-diagonal `m ≠ l`: exact 2π-periodic antiderivative `φ_h(e^{it})^{l - m} / (i (l - m))`.
    rw [if_neg hml]
    set n : ℤ := l - m
    have hn : n ≠ 0 := sub_ne_zero.mpr (Ne.symm hml)
    have hni : (n : ℂ) * I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hn) I_ne_zero
    let F : ℝ → ℂ := fun t => cayMob h (Complex.exp ((t : ℂ) * I)) ^ n / ((n : ℂ) * I)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt F
          (((cayJac h (Circle.exp t) ^ 2 : ℝ) : ℂ) * cayMob h (Circle.exp t) ^ n) t := by
      intro t _
      let z := Complex.exp ((t : ℂ) * I)
      have hzeq : (Circle.exp t : ℂ) = z := Circle.coe_exp t
      have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I t
      have hd0 : cayDen h z ≠ 0 := cayDen_ne_zero h hz
      have hw0 : cayMob h z ≠ 0 :=
        norm_ne_zero_iff.mp (by rw [norm_cayMob h hz]; exact one_ne_zero)
      have hn0 : cayNum h z ≠ 0 := fun e => hw0 (by simp [cayMob, e])
      have hdz : HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * I)) (z * I) t := by
        have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * I) I t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I
        exact h1.cexp
      have hdNum : HasDerivAt (fun s : ℝ => cayNum h (Complex.exp ((s : ℂ) * I)))
          (cayA h * (z * I)) t := by
        simpa [cayNum] using (hdz.const_mul (cayA h)).add_const (cayB h)
      have hdDen : HasDerivAt (fun s : ℝ => cayDen h (Complex.exp ((s : ℂ) * I)))
          (star (cayB h) * (z * I)) t := by
        simpa [cayDen] using (hdz.const_mul (star (cayB h))).add_const (star (cayA h))
      have hdMob : HasDerivAt (fun s : ℝ => cayMob h (Complex.exp ((s : ℂ) * I)))
          (z * I / cayDen h z ^ 2) t := by
        have hdiv := hdNum.div hdDen hd0
        have hnum : cayA h * (z * I) * cayDen h z - cayNum h z * (star (cayB h) * (z * I)) =
            z * I := by
          calc cayA h * (z * I) * cayDen h z - cayNum h z * (star (cayB h) * (z * I))
              = (cayA h * star (cayA h) - cayB h * star (cayB h)) * (z * I) := by
                  simp only [cayNum, cayDen]; ring
            _ = z * I := by rw [cay_mul_conj_sub h, one_mul]
        rw [hnum] at hdiv; exact hdiv
      have hdF : HasDerivAt F
          ((n : ℂ) * cayMob h z ^ (n - 1) * (z * I / cayDen h z ^ 2) / ((n : ℂ) * I)) t :=
        (hasDerivAt_comp_zpow n hdMob hw0).div_const ((n : ℂ) * I)
      convert hdF using 1
      rw [hzeq, cayJac_sq_eq h hz]
      have hpow : cayMob h z ^ n = cayMob h z ^ (n - 1) * (cayNum h z / cayDen h z) := by
        rw [← cayMob, ← zpow_add_one₀ hw0, sub_add_cancel]
      rw [hpow]
      field_simp [hd0, hn0, hni]
    have hcont : Continuous fun t : ℝ =>
        ((cayJac h (Circle.exp t) ^ 2 : ℝ) : ℂ) * cayMob h (Circle.exp t) ^ n := by
      have hcDen : Continuous fun t : ℝ => cayDen h (Circle.exp t) := by
        unfold cayDen; fun_prop
      have hcNum : Continuous fun t : ℝ => cayNum h (Circle.exp t) := by
        unfold cayNum; fun_prop
      have hcJac : Continuous fun t : ℝ => ((cayJac h (Circle.exp t) ^ 2 : ℝ) : ℂ) :=
        continuous_ofReal.comp (((continuous_norm.comp hcDen).inv₀ fun t =>
          norm_ne_zero_iff.mpr (cayDen_ne_zero h (Circle.norm_coe (Circle.exp t)))).pow 2)
      have hcMob : Continuous fun t : ℝ => cayMob h (Circle.exp t) :=
        hcNum.div hcDen fun t => cayDen_ne_zero h (Circle.norm_coe (Circle.exp t))
      exact hcJac.mul (hcMob.zpow₀ n fun t => Or.inl
        (norm_ne_zero_iff.mp (by rw [norm_cayMob h (Circle.norm_coe (Circle.exp t))]; exact one_ne_zero)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    have hper : F (2 * Real.pi) = F 0 := by
      simp only [F, ofReal_zero, zero_mul, Complex.exp_zero]
      rw [show ((2 * Real.pi : ℝ) : ℂ) * I = 2 * ↑Real.pi * I by push_cast; ring,
        Complex.exp_two_pi_mul_I]
    rw [hper, sub_self, mul_zero]

lemma cInner_monom (m l : ℤ) : cInner (monom m) (monom l) = if m = l then 1 else 0 := by
  simpa only [cAct_one] using cInner_act_monom 1 m l

lemma cInner_conj_symm (f₁ f₂ : C(Circle, ℂ)) : star (cInner f₁ f₂) = cInner f₂ f₁ := by
  unfold cInner
  have hint : IntervalIntegrable (fun t : ℝ => star (f₁ (Circle.exp t)) * f₂ (Circle.exp t))
      volume 0 (2 * Real.pi) := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hci := (Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hint).symm
  have hci' : star (∫ t in (0 : ℝ)..(2 * Real.pi), star (f₁ (Circle.exp t)) * f₂ (Circle.exp t)) =
      ∫ t in (0 : ℝ)..(2 * Real.pi), star (star (f₁ (Circle.exp t)) * f₂ (Circle.exp t)) := hci
  have hinv : star (((2 * Real.pi : ℝ) : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by
    rw [RCLike.star_def]; exact_mod_cast Complex.conj_ofReal (2 * Real.pi)
  have hfun : (fun t : ℝ => (star (star (f₁ (Circle.exp t)) * f₂ (Circle.exp t)) : ℂ)) =
      fun t : ℝ => star (f₂ (Circle.exp t)) * f₁ (Circle.exp t) := by
    funext t
    exact (star_mul' (star (f₁ (Circle.exp t))) (f₂ (Circle.exp t))).trans
      ((congrArg (· * star (f₂ (Circle.exp t))) (star_star (f₁ (Circle.exp t)))).trans
        (mul_comm _ _))
  rw [star_mul', star_inv₀, hinv, hci', hfun, mul_comm]

lemma cInner_add_right (f g₁ g₂ : C(Circle, ℂ)) :
    cInner f (g₁ + g₂) = cInner f g₁ + cInner f g₂ := by
  unfold cInner
  have hint : ∀ u : C(Circle, ℂ),
      IntervalIntegrable (fun t : ℝ => star (f (Circle.exp t)) * u (Circle.exp t))
        volume 0 (2 * Real.pi) := fun u => (by fun_prop : Continuous _).intervalIntegrable _ _
  simp_rw [ContinuousMap.add_apply, mul_add]
  rw [intervalIntegral.integral_add (hint g₁) (hint g₂), mul_add]

lemma cInner_smul_right (f : C(Circle, ℂ)) (c : ℂ) (g : C(Circle, ℂ)) :
    cInner f (c • g) = c * cInner f g := by
  unfold cInner
  simp_rw [ContinuousMap.smul_apply, smul_eq_mul, mul_left_comm (star _),
    intervalIntegral.integral_const_mul]
  ring

lemma cInner_add_left (f₁ f₂ g : C(Circle, ℂ)) :
    cInner (f₁ + f₂) g = cInner f₁ g + cInner f₂ g := by
  apply star_injective
  rw [cInner_conj_symm, cInner_add_right, star_add, cInner_conj_symm, cInner_conj_symm]

lemma cInner_smul_left (c : ℂ) (f g : C(Circle, ℂ)) :
    cInner (c • f) g = star c * cInner f g := by
  apply star_injective
  rw [cInner_conj_symm, cInner_smul_right, star_mul', star_star, cInner_conj_symm, mul_comm]

lemma norm_cInner_le (f₁ f₂ : C(Circle, ℂ)) : ‖cInner f₁ f₂‖ ≤ ‖f₁‖ * ‖f₂‖ := by
  unfold cInner
  rw [norm_mul, norm_inv, Complex.norm_of_nonneg Real.two_pi_pos.le]
  have hb : ∀ t ∈ Set.Ioc (0 : ℝ) (2 * Real.pi),
      ‖star (f₁ (Circle.exp t)) * f₂ (Circle.exp t)‖ ≤ ‖f₁‖ * ‖f₂‖ := fun t _ => by
    rw [norm_mul, norm_star]
    exact mul_le_mul (ContinuousMap.norm_coe_le_norm f₁ _)
      (ContinuousMap.norm_coe_le_norm f₂ _) (norm_nonneg _) (norm_nonneg _)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
    (b := 2 * Real.pi) (C := ‖f₁‖ * ‖f₂‖) fun t ht => by
      rw [Set.uIoc_of_le Real.two_pi_pos.le] at ht; exact hb t ht
  rw [sub_zero, abs_of_pos Real.two_pi_pos] at hint
  calc (2 * Real.pi)⁻¹ * ‖∫ t in (0 : ℝ)..(2 * Real.pi), _‖
      ≤ (2 * Real.pi)⁻¹ * (‖f₁‖ * ‖f₂‖ * (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr Real.two_pi_pos.le)
    _ = ‖f₁‖ * ‖f₂‖ := by field_simp [ne_of_gt Real.two_pi_pos]

lemma cInner_self_re_le (f : C(Circle, ℂ)) : (cInner f f).re ≤ ‖f‖ ^ 2 := by
  calc (cInner f f).re ≤ ‖cInner f f‖ := Complex.re_le_norm _
    _ ≤ ‖f‖ * ‖f‖ := norm_cInner_le f f
    _ = ‖f‖ ^ 2 := (sq ‖f‖).symm

/-- Density of trigonometric polynomials `span {monom m : m ∈ ℤ}` in `C(Circle, ℂ)`. -/
lemma dense_span_monom :
    Dense ((Submodule.span ℂ (Set.range monom) : Submodule ℂ C(Circle, ℂ)) :
      Set C(Circle, ℂ)) := by
  let S : StarSubalgebra ℂ C(Circle, ℂ) :=
    { carrier := Submodule.span ℂ (Set.range monom)
      mul_mem' := fun {a b} ha hb => by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
        · rintro _ ⟨m, rfl⟩
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
          · rintro _ ⟨l, rfl⟩
            have hml : monom m * monom l = monom (m + l) := by
              ext z; change (z : ℂ) ^ m * (z : ℂ) ^ l = (z : ℂ) ^ (m + l); exact (zpow_add₀ (circle_ne_zero z) m l).symm
            rw [hml]; exact Submodule.subset_span ⟨m + l, rfl⟩
          · rw [mul_zero]; exact Submodule.zero_mem _
          · intro x y _ _ hx hy; rw [mul_add]; exact Submodule.add_mem _ hx hy
          · intro c x _ hx; rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
        · rw [zero_mul]; exact Submodule.zero_mem _
        · intro x y _ _ hx hy; rw [add_mul]; exact Submodule.add_mem _ hx hy
        · intro c x _ hx; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx
      one_mem' := by
        have h0 : (1 : C(Circle, ℂ)) = monom 0 := by ext z; simp [monom]
        rw [h0]; exact Submodule.subset_span ⟨0, rfl⟩
      add_mem' := Submodule.add_mem _
      zero_mem' := Submodule.zero_mem _
      algebraMap_mem' := fun c => by
        have hc : algebraMap ℂ C(Circle, ℂ) c = c • monom 0 := by ext z; simp [monom]
        rw [hc]; exact Submodule.smul_mem _ c (Submodule.subset_span ⟨0, rfl⟩)
      star_mem' := fun {a} ha => by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
        · rintro _ ⟨m, rfl⟩
          have hst : star (monom m) = monom (-m) := by
            ext z
            have hz : star (z : ℂ) = (z : ℂ)⁻¹ := by
              apply mul_left_cancel₀ (circle_ne_zero z)
              rw [mul_inv_cancel₀ (circle_ne_zero z), RCLike.star_def, Complex.mul_conj,
                Complex.normSq_eq_norm_sq, (Circle.norm_coe z), one_pow, ofReal_one]
            change star ((z : ℂ) ^ m) = (z : ℂ) ^ (-m); rw [star_zpow₀, hz, inv_zpow, zpow_neg]
          rw [hst]; exact Submodule.subset_span ⟨-m, rfl⟩
        · rw [star_zero]; exact Submodule.zero_mem _
        · intro x y _ _ hx hy; rw [star_add]; exact Submodule.add_mem _ hx hy
        · intro c x _ hx; rw [star_smul]; exact Submodule.smul_mem _ (star c) hx }
  have hsep : S.SeparatesPoints := by
    intro x y hxy
    refine ⟨monom 1, ?_, ?_⟩
    · exact Set.mem_image_of_mem _ (show monom 1 ∈ (S : Set C(Circle, ℂ)) from Submodule.subset_span ⟨1, rfl⟩)
    · dsimp
      change (x : ℂ) ^ (1 : ℤ) ≠ (y : ℂ) ^ (1 : ℤ)
      simpa using Subtype.coe_ne_coe.mpr hxy
  have htop : S.topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints S hsep
  intro f
  have : f ∈ (S.topologicalClosure : Set C(Circle, ℂ)) := by rw [htop]; trivial
  exact this

lemma norm_cAct_le (g : SLR 2) (f : C(Circle, ℂ)) :
    ‖cAct g f‖ ≤ (‖cayA g⁻¹‖ - ‖cayB g⁻¹‖)⁻¹ * ‖f‖ := by
  have hpos : 0 < ‖cayA g⁻¹‖ - ‖cayB g⁻¹‖ := sub_pos.mpr (cay_norm_lt g⁻¹)
  rw [ContinuousMap.norm_le _ (mul_nonneg (inv_nonneg.mpr hpos.le) (norm_nonneg f))]
  intro z
  simp only [cAct, ContinuousMap.coe_mk, norm_mul, Complex.norm_real]
  have hz : ‖(z : ℂ)‖ = 1 := (Circle.norm_coe z)
  have hden : ‖cayA g⁻¹‖ - ‖cayB g⁻¹‖ ≤ ‖cayDen g⁻¹ z‖ := by
    have htri : ‖star (cayA g⁻¹)‖ ≤ ‖cayDen g⁻¹ z‖ + ‖star (cayB g⁻¹) * (z : ℂ)‖ := by
      conv_lhs => rw [show star (cayA g⁻¹) = cayDen g⁻¹ z - star (cayB g⁻¹) * z by simp [cayDen]]
      exact norm_sub_le _ _
    rw [norm_star, norm_mul, norm_star, hz, mul_one] at htri; linarith
  have hjac : ‖cayJac g⁻¹ z‖ ≤ (‖cayA g⁻¹‖ - ‖cayB g⁻¹‖)⁻¹ := by
    rw [cayJac, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact inv_anti₀ hpos hden
  exact mul_le_mul hjac (ContinuousMap.norm_coe_le_norm f _) (norm_nonneg _)
    (inv_nonneg.mpr hpos.le)

lemma cAct_add (g : SLR 2) (f₁ f₂ : C(Circle, ℂ)) :
    cAct g (f₁ + f₂) = cAct g f₁ + cAct g f₂ := by
  ext z; change (cayJac g⁻¹ z : ℂ) * (f₁ _ + f₂ _) = (cayJac g⁻¹ z : ℂ) * f₁ _ + (cayJac g⁻¹ z : ℂ) * f₂ _; ring

lemma cAct_smul (g : SLR 2) (c : ℂ) (f : C(Circle, ℂ)) :
    cAct g (c • f) = c • cAct g f := by
  ext z; change (cayJac g⁻¹ z : ℂ) * (c * f _) = c * ((cayJac g⁻¹ z : ℂ) * f _); ring

lemma cAct_zero (g : SLR 2) : cAct g 0 = 0 := by
  ext z; change (cayJac g⁻¹ z : ℂ) * 0 = 0; exact mul_zero _

lemma continuous_cAct (g : SLR 2) : Continuous (cAct g) := by
  refine continuous_of_linear_of_bound (cAct_add g) (fun c f => cAct_smul g c f)
    (norm_cAct_le g)

lemma denseEqualizer {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {s : Set X} (hs : Dense s) {f g : X → Y} (hf : Continuous f) (hg : Continuous g)
    (h : (fun x : s => f x.1) = (fun x : s => g x.1)) : f = g :=
  funext fun x =>
    have hsub : s ⊆ { z | f z = g z } := fun y hy => congrFun h ⟨y, hy⟩
    (isClosed_eq hf hg).closure_subset (closure_mono hsub (hs x))

lemma cInner_cAct (g : SLR 2) (f₁ f₂ : C(Circle, ℂ)) :
    cInner (cAct g f₁) (cAct g f₂) = cInner f₁ f₂ := by
  have hspan1 : ∀ p ∈ Submodule.span ℂ (Set.range monom),
      ∀ q ∈ Submodule.span ℂ (Set.range monom),
        cInner (cAct g p) (cAct g q) = cInner p q := fun p hp => by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨m, rfl⟩ q hq
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
      · rintro _ ⟨l, rfl⟩; rw [cInner_act_monom, cInner_monom]
      · simp [cAct_zero, cInner]
      · intro x y _ _ hx hy
        rw [cAct_add, cInner_add_right, cInner_add_right, hx, hy]
      · intro c x _ hx
        rw [cAct_smul, cInner_smul_right, cInner_smul_right, hx]
    · intro q _; simp [cAct_zero, cInner]
    · intro x y _ _ hx hy q hq
      rw [cAct_add, cInner_add_left, cInner_add_left, hx q hq, hy q hq]
    · intro c x _ hx q hq
      rw [cAct_smul, cInner_smul_left, cInner_smul_left, hx q hq]
  have hcontR : ∀ u : C(Circle, ℂ), Continuous fun v : C(Circle, ℂ) => cInner u v := fun u =>
    continuous_of_linear_of_bound (cInner_add_right u) (cInner_smul_right u)
      (fun v => norm_cInner_le u v)
  have hcontL : ∀ v : C(Circle, ℂ), Continuous fun u : C(Circle, ℂ) => cInner u v := fun v => by
    have : (fun u => cInner u v) = fun u => star (cInner v u) :=
      funext fun u => (cInner_conj_symm v u).symm
    rw [this]; exact continuous_star.comp (hcontR v)
  have hstep : ∀ p ∈ Submodule.span ℂ (Set.range monom),
      cInner (cAct g p) (cAct g f₂) = cInner p f₂ := fun p hp =>
    congrFun (denseEqualizer dense_span_monom ((hcontR (cAct g p)).comp (continuous_cAct g))
      (hcontR p) (funext fun q => hspan1 p hp q.1 q.2)) f₂
  exact congrFun (denseEqualizer dense_span_monom ((hcontL (cAct g f₂)).comp (continuous_cAct g))
    (hcontL f₂) (funext fun p => hstep p.1 p.2)) f₁

/-- Bessel inequality and Parseval identity for `cInner` on `C(Circle, ℂ)`. -/
lemma hasSum_fourier_cInner (f : C(Circle, ℂ)) :
    HasSum (fun m : ℤ => ‖cInner (monom m) f‖ ^ 2) (cInner f f).re := by
  have hbessel : ∀ (f : C(Circle, ℂ)) (F : Finset ℤ),
      (cInner (f - ∑ m ∈ F, cInner (monom m) f • monom m)
        (f - ∑ m ∈ F, cInner (monom m) f • monom m)).re =
        (cInner f f).re - ∑ m ∈ F, ‖cInner (monom m) f‖ ^ 2 := fun f F => by
    have hsub_r : ∀ u v w, cInner u (v - w) = cInner u v - cInner u w := fun u v w => by
      rw [sub_eq_add_neg, show -w = (-1 : ℂ) • w by simp, cInner_add_right, cInner_smul_right]
      ring
    have hsub_l : ∀ u v w, cInner (u - v) w = cInner u w - cInner v w := fun u v w => by
      rw [sub_eq_add_neg, show -v = (-1 : ℂ) • v by simp, cInner_add_left, cInner_smul_left]
      simp [sub_eq_add_neg]
    have hsum_r : ∀ (S : Finset ℤ) u (g : ℤ → C(Circle, ℂ)),
        cInner u (∑ m ∈ S, g m) = ∑ m ∈ S, cInner u (g m) := fun S u g => by
      induction S using Finset.cons_induction with
      | empty => simp [cInner]
      | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, cInner_add_right, ih]
    have hsum_l : ∀ (S : Finset ℤ) (g : ℤ → C(Circle, ℂ)) u,
        cInner (∑ m ∈ S, g m) u = ∑ m ∈ S, cInner (g m) u := fun S g u => by
      induction S using Finset.cons_induction with
      | empty => simp [cInner]
      | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, cInner_add_left, ih]
    set p := ∑ m ∈ F, cInner (monom m) f • monom m
    have hfp : cInner f p = ∑ m ∈ F, ((‖cInner (monom m) f‖ ^ 2 : ℝ) : ℂ) := by
      simp only [p, hsum_r, cInner_smul_right]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← cInner_conj_symm (monom m) f, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hpf : cInner p f = ∑ m ∈ F, ((‖cInner (monom m) f‖ ^ 2 : ℝ) : ℂ) := by
      rw [← cInner_conj_symm f p, hfp, star_sum]
      refine Finset.sum_congr rfl fun m _ => by rw [RCLike.star_def, Complex.conj_ofReal]
    have hpp : cInner p p = ∑ m ∈ F, ((‖cInner (monom m) f‖ ^ 2 : ℝ) : ℂ) := by
      rw [hsum_l F]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [cInner_smul_left, hsum_r F]
      have hterm : ∑ k ∈ F, cInner (monom m) (cInner (monom k) f • monom k) = cInner (monom m) f := by
        simp [cInner_smul_right, cInner_monom, hm]
      rw [hterm, mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hsub_l, hsub_r, hsub_r, hfp, hpf, hpp]
    have hring : cInner f f - ∑ m ∈ F, ((‖cInner (monom m) f‖ ^ 2 : ℝ) : ℂ) -
        (∑ m ∈ F, ((‖cInner (monom m) f‖ ^ 2 : ℝ) : ℂ) -
          ∑ m ∈ F, ((‖cInner (monom m) f‖ ^ 2 : ℝ) : ℂ)) =
        cInner f f - ((∑ m ∈ F, ‖cInner (monom m) f‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hring, sub_re, ofReal_re]
  have hnonneg : ∀ g : C(Circle, ℂ), 0 ≤ (cInner g g).re := fun g => by
    unfold cInner
    have hre : ∀ t : ℝ, 0 ≤ (star (g (Circle.exp t)) * g (Circle.exp t)).re := fun t => by
      rw [mul_comm, RCLike.star_def, Complex.mul_conj, ofReal_re]; exact Complex.normSq_nonneg _
    have hmul : (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t in (0 : ℝ)..(2 * Real.pi), star (g (Circle.exp t)) * g (Circle.exp t)).re =
        (2 * Real.pi)⁻¹ *
          ∫ t in (0 : ℝ)..(2 * Real.pi), (star (g (Circle.exp t)) * g (Circle.exp t)).re := by
      rw [← ofReal_inv, Complex.re_ofReal_mul]
      have hint : IntervalIntegrable
          (fun t : ℝ => star (g (Circle.exp t)) * g (Circle.exp t))
          volume 0 (2 * Real.pi) := (by fun_prop : Continuous _).intervalIntegrable _ _
      exact congrArg ((2 * Real.pi)⁻¹ * ·)
        (Complex.reCLM.intervalIntegral_comp_comm hint).symm
    rw [hmul]
    exact mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
      (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun t _ => hre t)
  -- Orthogonal projection property: for any q = ∑_{m ∈ F} c_m monom m,
  -- (cInner (f - p_F) (f - p_F)).re ≤ (cInner (f - q) (f - q)).re ≤ ‖f - q‖^2.
  have hbest : ∀ (F : Finset ℤ) (c : ℤ → ℂ),
      (cInner f f).re - ∑ m ∈ F, ‖cInner (monom m) f‖ ^ 2 ≤
        ‖f - ∑ m ∈ F, c m • monom m‖ ^ 2 := fun F c => by
    let g := f - ∑ m ∈ F, c m • monom m
    have hsum_r : ∀ m, cInner (monom m) (∑ k ∈ F, c k • monom k) =
        if m ∈ F then c m else 0 := fun m => by
      have : cInner (monom m) (∑ k ∈ F, c k • monom k) =
          ∑ k ∈ F, c k * cInner (monom m) (monom k) := by
        clear g; induction F using Finset.cons_induction with
        | empty => simp [cInner]
        | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, cInner_add_right,
            cInner_smul_right, ih]
      rw [this]; simp [cInner_monom]
    have hcoeff : ∀ m ∈ F, cInner (monom m) g = cInner (monom m) f - c m := fun m hm => by
      have hneg : f - ∑ k ∈ F, c k • monom k = f + (-1 : ℂ) • ∑ k ∈ F, c k • monom k := by simp [sub_eq_add_neg]
      change cInner (monom m) (f - ∑ k ∈ F, c k • monom k) = _
      rw [hneg, cInner_add_right, cInner_smul_right, hsum_r m, if_pos hm]; ring
    have hdiff : f - ∑ m ∈ F, cInner (monom m) f • monom m =
        g - ∑ m ∈ F, cInner (monom m) g • monom m := by
      have : ∑ m ∈ F, c m • monom m + ∑ m ∈ F, cInner (monom m) g • monom m =
          ∑ m ∈ F, cInner (monom m) f • monom m := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [hcoeff m hm, ← add_smul, add_sub_cancel]
      simp only [g]; rw [← this]; abel
    calc (cInner f f).re - ∑ m ∈ F, ‖cInner (monom m) f‖ ^ 2
        = (cInner (g - ∑ m ∈ F, cInner (monom m) g • monom m)
            (g - ∑ m ∈ F, cInner (monom m) g • monom m)).re := by rw [← hbessel f F, hdiff]
      _ = (cInner g g).re - ∑ m ∈ F, ‖cInner (monom m) g‖ ^ 2 := hbessel g F
      _ ≤ (cInner g g).re := sub_le_self _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ ≤ ‖g‖ ^ 2 := cInner_self_re_le g
  change Tendsto _ atTop _; rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨q, hfq0, hqmem⟩ := Metric.dense_iff.mp dense_span_monom f (Real.sqrt (ε / 2))
    (Real.sqrt_pos.mpr (half_pos hε))
  have hfq : ‖f - q‖ < Real.sqrt (ε / 2) := by simpa only [Metric.mem_ball, dist_comm, dist_eq_norm] using hfq0
  obtain ⟨F₀, c₀, rfl⟩ : ∃ (F₀ : Finset ℤ) (c₀ : ℤ → ℂ),
      q = ∑ m ∈ F₀, c₀ m • monom m := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hqmem
    · rintro _ ⟨m, rfl⟩; exact ⟨{m}, fun _ => 1, by simp⟩
    · exact ⟨∅, 0, by simp⟩
    · rintro _ _ _ _ ⟨F₁, c₁, rfl⟩ ⟨F₂, c₂, rfl⟩
      classical
      refine ⟨F₁ ∪ F₂, fun m => (if m ∈ F₁ then c₁ m else 0) + (if m ∈ F₂ then c₂ m else 0), ?_⟩
      simp [add_smul, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.union_inter_cancel_left,
        Finset.union_inter_cancel_right]
    · rintro a _ _ ⟨F₁, c₁, rfl⟩
      exact ⟨F₁, fun m => a * c₁ m, by simp [Finset.smul_sum, mul_smul]⟩
  refine ⟨F₀, fun F hF => ?_⟩
  have hle : ∑ m ∈ F, ‖cInner (monom m) f‖ ^ 2 ≤ (cInner f f).re := by
    have := hnonneg (f - ∑ m ∈ F, cInner (monom m) f • monom m)
    linarith [hbessel f F]
  have hge : (cInner f f).re - ∑ m ∈ F, ‖cInner (monom m) f‖ ^ 2 < ε := by
    have hsub : ∑ m ∈ F₀, ‖cInner (monom m) f‖ ^ 2 ≤ ∑ m ∈ F, ‖cInner (monom m) f‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hF fun _ _ _ => sq_nonneg _
    have hb0 := hbest F₀ c₀
    have hsq : ‖f - ∑ m ∈ F₀, c₀ m • monom m‖ ^ 2 < ε / 2 := by
      have hsr : Real.sqrt (ε / 2) ^ 2 = ε / 2 := Real.sq_sqrt (half_pos hε).le
      nlinarith [norm_nonneg (f - ∑ m ∈ F₀, c₀ m • monom m), Real.sqrt_nonneg (ε / 2)]
    linarith
  rw [Real.dist_eq, abs_of_nonpos (by linarith)]
  linarith

/-- The Hilbert space `H = ℓ²(ℤ)` realizing the spherical principal series of `SL(2, ℝ)`. -/
abbrev H : Type := lp (fun _ : ℤ => ℂ) 2

instance instFactOneLeTwo : Fact ((1 : ENNReal) ≤ 2) := ⟨by norm_num⟩

/-- Fourier-coefficient isometric embedding `C(Circle, ℂ) → H = ℓ²(ℤ)`. -/
noncomputable def toH (f : C(Circle, ℂ)) : H :=
  ⟨fun m => cInner (monom m) f, memℓp_gen <| by
    simpa using (hasSum_fourier_cInner f).summable⟩

lemma norm_toH_sq (f : C(Circle, ℂ)) : ‖toH f‖ ^ 2 = (cInner f f).re := by
  have hs := hasSum_fourier_cInner f
  have hlp := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) (toH f)
  have hlp' : ‖toH f‖ ^ 2 = ∑' m : ℤ, ‖cInner (monom m) f‖ ^ 2 := by
    simpa [toH] using hlp
  exact hlp'.trans hs.tsum_eq

lemma norm_toH_le (f : C(Circle, ℂ)) : ‖toH f‖ ≤ ‖f‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_toH_sq]
  exact cInner_self_re_le f

lemma toH_add (f₁ f₂ : C(Circle, ℂ)) : toH (f₁ + f₂) = toH f₁ + toH f₂ := by
  ext m; exact cInner_add_right (monom m) f₁ f₂

lemma toH_sub (f₁ f₂ : C(Circle, ℂ)) : toH (f₁ - f₂) = toH f₁ - toH f₂ := by
  ext m
  have hneg : f₁ - f₂ = f₁ + (-1 : ℂ) • f₂ := by simp [sub_eq_add_neg]
  change cInner (monom m) (f₁ - f₂) = cInner (monom m) f₁ - cInner (monom m) f₂
  rw [hneg, cInner_add_right, cInner_smul_right]; ring

lemma toH_smul (c : ℂ) (f : C(Circle, ℂ)) : toH (c • f) = c • toH f := by
  ext m; exact cInner_smul_right (monom m) c f

/-- Standard orthonormal basis vectors `eBasis m = lp.single 2 m 1` of `H = ℓ²(ℤ)`. -/
noncomputable def eBasis (m : ℤ) : H := lp.single 2 m 1

lemma toH_monom (m : ℤ) : toH (monom m) = eBasis m := by
  ext k
  change cInner (monom k) (monom m) = (lp.single 2 m (1 : ℂ) : H) k
  rw [cInner_monom, lp.single_apply, Pi.single_apply]

lemma inner_eBasis_left (m : ℤ) (v : H) : inner ℂ (eBasis m) v = v m := by
  rw [lp.inner_eq_tsum]
  have : (fun i : ℤ => inner ℂ (eBasis m i) (v i)) =
      fun i : ℤ => if i = m then v m else 0 := by
    funext i; change inner ℂ ((lp.single 2 m (1 : ℂ) : H) i) (v i) = _
    rw [lp.single_apply, Pi.single_apply]; by_cases h : i = m <;> simp [h]
  rw [this, tsum_ite_eq]

lemma inner_eBasis (m l : ℤ) : inner ℂ (eBasis m) (eBasis l) = if m = l then 1 else 0 := by
  rw [inner_eBasis_left, eBasis, lp.single_apply, Pi.single_apply]

lemma inner_toH (f₁ f₂ : C(Circle, ℂ)) : inner ℂ (toH f₁) (toH f₂) = cInner f₁ f₂ := by
  -- Polarization identity from `‖toH f‖^2 = (cInner f f).re`.
  have hre : ∀ u v : C(Circle, ℂ), (inner ℂ (toH u) (toH v)).re = (cInner u v).re := fun u v => by
    have h1 := norm_toH_sq (u + v)
    have h2 := norm_toH_sq (u - v)
    rw [toH_add, @norm_add_sq ℂ, norm_toH_sq, norm_toH_sq,
      cInner_add_left, cInner_add_right, cInner_add_right] at h1
    change _ + 2 * (inner ℂ (toH u) (toH v)).re + _ = _ at h1
    have hvu : (cInner v u).re = (cInner u v).re := by
      rw [← cInner_conj_symm u v, RCLike.star_def, Complex.conj_re]
    simp only [add_re, hvu] at h1
    have _ := h2
    linarith
  apply Complex.ext
  · exact hre f₁ f₂
  · have := hre f₁ (I • f₂)
    rw [toH_smul, inner_smul_right, cInner_smul_right, mul_re, I_re, I_im,
      mul_re, I_re, I_im] at this
    linarith

/-! ## 3. Constructing a linear isometry from an orthonormal family -/

lemma extend_orthonormal {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (u : ι → E) (horth : Orthonormal ℂ u) (x : lp (fun _ : ι => ℂ) 2) :
    ∃ y : E, HasSum (fun i => x i • u i) y ∧ ‖y‖ = ‖x‖ ∧
      ∀ j : ι, inner ℂ (u j) y = x j := by
  have hx : Summable fun i : ι => ‖x i‖ ^ 2 := by
    have := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp x.2
    simpa using this
  have hcauchy : CauchySeq fun s : Finset ι => ∑ i ∈ s, x i • u i := by
    classical
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨F, hF⟩ := Metric.cauchySeq_iff.mp hx.hasSum.cauchySeq (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨F, fun s hs t ht => ?_⟩
    classical
    let sym := (s \ t) ∪ (t \ s)
    let c : ι → ℂ := fun i => if i ∈ s \ t then x i else -(x i)
    have hsym_eq : ∑ i ∈ s, x i • u i - ∑ i ∈ t, x i • u i = ∑ i ∈ sym, c i • u i := by
      have hdisj : Disjoint (s \ t) (t \ s) := Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
      have hsub : ∑ i ∈ s, x i • u i - ∑ i ∈ t, x i • u i =
          ∑ i ∈ s \ t, x i • u i + ∑ i ∈ t \ s, (-x i) • u i := by
        simp only [neg_smul, Finset.sum_neg_distrib, ← sub_eq_add_neg]
        have he1 : (s ∩ t) ∪ (s \ t) = s := by
          ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
        have he2 : (t ∩ s) ∪ (t \ s) = t := by
          ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
        have h1 : ∑ i ∈ s, x i • u i = ∑ i ∈ s ∩ t, x i • u i + ∑ i ∈ s \ t, x i • u i := by
          have hdj1 : Disjoint (s ∩ t) (s \ t) :=
            Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
          conv_lhs => rw [← he1]
          exact Finset.sum_union hdj1
        have h2 : ∑ i ∈ t, x i • u i = ∑ i ∈ s ∩ t, x i • u i + ∑ i ∈ t \ s, x i • u i := by
          have hdj2 : Disjoint (t ∩ s) (t \ s) :=
            Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
          conv_lhs => rw [← he2]
          rw [Finset.sum_union hdj2, Finset.inter_comm t s]
        rw [h1, h2]; abel
      rw [hsub, Finset.sum_union hdisj]
      congr 1
      · exact Finset.sum_congr rfl fun i hi => by simp only [c, if_pos hi]
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hni : i ∉ s \ t := Finset.disjoint_right.mp hdisj hi
        simp only [c, if_neg hni]
    have hsq : ‖∑ i ∈ sym, c i • u i‖ ^ 2 = ∑ i ∈ sym, ‖x i‖ ^ 2 := by
      have horth_c : ‖∑ i ∈ sym, c i • u i‖ ^ 2 = ∑ i ∈ sym, ‖c i‖ ^ 2 := by
        rw [@norm_sq_eq_re_inner ℂ, sum_inner]
        simp_rw [inner_sum]
        have : ∀ i ∈ sym, (∑ j ∈ sym, inner ℂ (c i • u i) (c j • u j)) =
            ((‖c i‖ ^ 2 : ℝ) : ℂ) := fun i hi => by
          have hterm : ∀ j ∈ sym, inner ℂ (c i • u i) (c j • u j) =
              if i = j then ((‖c i‖ ^ 2 : ℝ) : ℂ) else 0 := fun j _ => by
            rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp horth]
            by_cases hij : i = j
            · subst hij; simp [mul_comm (starRingEnd ℂ (c i)), Complex.mul_conj, Complex.normSq_eq_norm_sq]
            · simp [hij]
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq sym i, if_pos hi]
        rw [Finset.sum_congr rfl this]; norm_cast
      rw [horth_c]
      refine Finset.sum_congr rfl fun i _ => by simp only [c]; split_ifs <;> simp
    have hbound : ∑ i ∈ sym, ‖x i‖ ^ 2 < ε ^ 2 := by
      have hd := hF (s ∪ t) (le_trans hs Finset.subset_union_left)
        (s ∩ t) (Finset.subset_inter hs ht)
      rw [Real.dist_eq] at hd
      have hdiff : ∑ i ∈ s ∪ t, ‖x i‖ ^ 2 - ∑ i ∈ s ∩ t, ‖x i‖ ^ 2 =
          ∑ i ∈ sym, ‖x i‖ ^ 2 := by
        have hu : s ∪ t = (s ∩ t) ∪ sym := by
          ext i; simp only [sym, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
        have hdj : Disjoint (s ∩ t) sym := by
          rw [Finset.disjoint_left]
          intro i hi hsy
          simp only [sym, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter] at hi hsy
          tauto
        rw [hu, Finset.sum_union hdj, add_sub_cancel_left]
      rw [hdiff, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hd
      exact hd
    rw [dist_eq_norm, hsym_eq]
    nlinarith [norm_nonneg (∑ i ∈ sym, c i • u i)]
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨y, hy, ?_, fun j => ?_⟩
  · have hnsq : Tendsto (fun s : Finset ι => ‖∑ i ∈ s, x i • u i‖ ^ 2) atTop (𝓝 (‖y‖ ^ 2)) :=
      (hy.norm).pow 2
    have hnsq' : Tendsto (fun s : Finset ι => ∑ i ∈ s, ‖x i‖ ^ 2) atTop (𝓝 (‖x‖ ^ 2)) := by
      have hlp := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) x
      have hx2 : ‖x‖ ^ 2 = ∑' i, ‖x i‖ ^ 2 := by simpa using hlp
      rw [hx2]; exact hx.hasSum
    have hnorm_sum' : ∀ s : Finset ι, ‖∑ i ∈ s, x i • u i‖ ^ 2 = ∑ i ∈ s, ‖x i‖ ^ 2 := fun s => by
      classical
      rw [@norm_sq_eq_re_inner ℂ, sum_inner]
      have : ∀ i ∈ s, inner ℂ (x i • u i) (∑ j ∈ s, x j • u j) = ((‖x i‖ ^ 2 : ℝ) : ℂ) := by
        intro i hi
        rw [inner_sum]
        have hsum : (∑ j ∈ s, inner ℂ (x i • u i) (x j • u j)) =
            (starRingEnd ℂ) (x i) * x i := by
          have hterm : ∀ j ∈ s, inner ℂ (x i • u i) (x j • u j) =
              if i = j then (starRingEnd ℂ) (x i) * x i else 0 := fun j _ => by
            rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp horth]
            by_cases hij : i = j
            · subst hij; simp [mul_comm]
            · simp [hij]
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq s i, if_pos hi]
        rw [hsum, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [Finset.sum_congr rfl this]; norm_cast
    simp_rw [hnorm_sum'] at hnsq
    have heq := tendsto_nhds_unique hnsq hnsq'
    exact (sq_eq_sq₀ (norm_nonneg y) (norm_nonneg x)).mp heq
  · have hcont : Tendsto (fun s : Finset ι => inner ℂ (u j) (∑ i ∈ s, x i • u i))
        atTop (𝓝 (inner ℂ (u j) y)) :=
      ((innerSL ℂ (u j)).continuous.tendsto y).comp hy
    have hev : ∀ᶠ s : Finset ι in atTop, inner ℂ (u j) (∑ i ∈ s, x i • u i) = x j := by
      classical
      filter_upwards [Filter.eventually_ge_atTop ({j} : Finset ι)] with s hs
      have hj : j ∈ s := hs (Finset.mem_singleton_self j)
      rw [inner_sum]
      simp [inner_smul_right, orthonormal_iff_ite.mp horth, hj]
    exact tendsto_nhds_unique hcont (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))

/-- Linear isometry `ℓ²(ι) →ₗᵢ[ℂ] E` induced by an orthonormal family `u : ι → E`. -/
noncomputable def liftOrthonormal {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (u : ι → E) (horth : Orthonormal ℂ u) :
    lp (fun _ : ι => ℂ) 2 →ₗᵢ[ℂ] E where
  toFun x := (extend_orthonormal u horth x).choose
  map_add' x y :=
    ((extend_orthonormal u horth (x + y)).choose_spec.1).unique
      (by simpa [add_smul] using ((extend_orthonormal u horth x).choose_spec.1.add
        (extend_orthonormal u horth y).choose_spec.1))
  map_smul' c x :=
    ((extend_orthonormal u horth (c • x)).choose_spec.1).unique
      (by simpa [mul_smul] using (extend_orthonormal u horth x).choose_spec.1.const_smul c)
  norm_map' x := (extend_orthonormal u horth x).choose_spec.2.1

lemma liftOrthonormal_hasSum {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (u : ι → E) (horth : Orthonormal ℂ u) (x : lp (fun _ : ι => ℂ) 2) :
    HasSum (fun i => x i • u i) (liftOrthonormal u horth x) :=
  (extend_orthonormal u horth x).choose_spec.1

lemma liftOrthonormal_single {ι E : Type} [DecidableEq ι] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (u : ι → E) (horth : Orthonormal ℂ u)
    (j : ι) : liftOrthonormal u horth (lp.single 2 j 1) = u j := by
  refine (liftOrthonormal_hasSum u horth (lp.single 2 j 1)).unique ?_
  have : (fun i => (lp.single 2 j (1 : ℂ) : lp (fun _ : ι => ℂ) 2) i • u i) =
      fun i => if i = j then u j else 0 := by
    funext i; rw [lp.single_apply, Pi.single_apply]; by_cases h : i = j <;> simp [h]
  rw [this]; exact hasSum_ite_eq j (u j)

lemma dense_span_single {ι : Type} [DecidableEq ι] :
    Dense ((Submodule.span ℂ (Set.range fun i : ι => (lp.single 2 i 1 : lp (fun _ : ι => ℂ) 2))) :
      Set (lp (fun _ : ι => ℂ) 2)) := by
  have horth : Orthonormal ℂ (fun i : ι => (lp.single 2 i 1 : lp (fun _ : ι => ℂ) 2)) := by
    rw [orthonormal_iff_ite]; intro i j
    rw [lp.inner_eq_tsum]
    have : (fun k : ι => inner ℂ ((lp.single 2 i (1 : ℂ) : lp (fun _ : ι => ℂ) 2) k) ((lp.single 2 j (1 : ℂ) : lp (fun _ : ι => ℂ) 2) k)) =
        fun k : ι => if k = i then (if i = j then (1 : ℂ) else 0) else 0 := by
      funext k; simp only [lp.single_apply, Pi.single_apply]
      split_ifs <;> simp_all
    rw [this, tsum_ite_eq]
  intro x
  have hs := liftOrthonormal_hasSum _ horth x
  have hid : liftOrthonormal _ horth x = x := by
    ext j
    have hj := (extend_orthonormal _ horth x).choose_spec.2.2 j
    have hlhs : inner ℂ (lp.single 2 j (1 : ℂ) : lp (fun _ : ι => ℂ) 2)
        (liftOrthonormal _ horth x) = (liftOrthonormal _ horth x) j := by
      rw [lp.inner_eq_tsum]
      have : (fun k : ι => inner ℂ ((lp.single 2 j (1 : ℂ) : lp (fun _ : ι => ℂ) 2) k) (liftOrthonormal _ horth x k)) =
          fun k : ι => if k = j then liftOrthonormal _ horth x j else 0 := by
        funext k; rw [lp.single_apply, Pi.single_apply]; by_cases h : k = j <;> simp [h]
      rw [this, tsum_ite_eq]
    exact hlhs.symm.trans hj
  rw [hid] at hs
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨s, hsU⟩ := (hs.eventually hU).exists
  exact ⟨∑ i ∈ s, x i • lp.single 2 i 1, hsU,
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩

lemma continuous_rep_of_basis {ι G E : Type} [DecidableEq ι] [TopologicalSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (act : G → (lp (fun _ : ι => ℂ) 2 →ₗᵢ[ℂ] E))
    (hbasis : ∀ i : ι, Continuous fun g : G => act g (lp.single 2 i 1))
    (v : lp (fun _ : ι => ℂ) 2) :
    Continuous fun g : G => act g v := by
  have hspan : ∀ w ∈ Submodule.span ℂ
      (Set.range fun i : ι => (lp.single 2 i 1 : lp (fun _ : ι => ℂ) 2)),
      Continuous fun g : G => act g w := fun w hw => by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨i, rfl⟩; exact hbasis i
    · simpa using continuous_const
    · intro x y _ _ hx hy
      have : (fun g : G => act g (x + y)) = fun g : G => act g x + act g y :=
        funext fun g => map_add (act g) x y
      rw [this]; exact hx.add hy
    · intro c x _ hx
      have : (fun g : G => act g (c • x)) = fun g : G => c • act g x :=
        funext fun g => map_smul (act g) c x
      rw [this]; exact hx.const_smul c
  rw [continuous_iff_continuousAt]; intro g₀
  rw [continuousAt_def]; intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨w, hvw0, hwmem⟩ := Metric.dense_iff.mp dense_span_single v (ε / 3) (by positivity)
  have hvw : dist v w < ε / 3 := by simpa only [Metric.mem_ball, dist_comm] using hvw0
  have hcontw : Tendsto (fun g : G => act g w) (𝓝 g₀) (𝓝 (act g₀ w)) :=
    (hspan w hwmem).continuousAt
  have hcw : ∀ᶠ g in 𝓝 g₀, dist (act g w) (act g₀ w) < ε / 3 :=
    Metric.tendsto_nhds.mp hcontw (ε / 3) (by positivity)
  filter_upwards [hcw] with g hg
  refine hball (show dist (act g v) (act g₀ v) < ε from ?_)

  have h1 : dist (act g v) (act g w) = dist v w := (act g).dist_map v w
  have h2 : dist (act g₀ w) (act g₀ v) = dist w v := (act g₀).dist_map w v
  calc dist (act g v) (act g₀ v)
      ≤ dist (act g v) (act g w) + dist (act g w) (act g₀ w) + dist (act g₀ w) (act g₀ v) :=
        dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by rw [h1, h2, dist_comm w v]; linarith
    _ = ε := by ring

/-! ## 4. The unitary principal series representation `prinRep` of `SL(2, ℝ)` -/

lemma orthonormal_act_monom (g : SLR 2) :
    Orthonormal ℂ (fun m : ℤ => toH (cAct g (monom m))) := by
  rw [orthonormal_iff_ite]; intro m l
  rw [inner_toH, cInner_act_monom]

noncomputable def prinLinIso (g : SLR 2) : H →ₗᵢ[ℂ] H :=
  liftOrthonormal (fun m : ℤ => toH (cAct g (monom m))) (orthonormal_act_monom g)

lemma prinLinIso_toH (g : SLR 2) (f : C(Circle, ℂ)) :
    prinLinIso g (toH f) = toH (cAct g f) := by
  have hspan : ∀ p ∈ Submodule.span ℂ (Set.range monom),
      prinLinIso g (toH p) = toH (cAct g p) := fun p hp => by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨m, rfl⟩
      rw [toH_monom]; exact liftOrthonormal_single _ _ m
    · have h0 : toH 0 = 0 := by ext m; change cInner (monom m) 0 = 0; simp [cInner]
      rw [cAct_zero, h0, map_zero]
    · intro x y _ _ hx hy; rw [toH_add, map_add, hx, hy, cAct_add, toH_add]
    · intro c x _ hx; rw [toH_smul, map_smul, hx, cAct_smul, toH_smul]
  have hcToH : Continuous toH :=
    continuous_of_linear_of_bound toH_add toH_smul (C := 1) (fun f => by simpa using norm_toH_le f)
  exact congrFun (denseEqualizer dense_span_monom ((prinLinIso g).continuous.comp hcToH)
    (hcToH.comp (continuous_cAct g)) (funext fun p => hspan p.1 p.2)) f

lemma prinLinIso_one : (prinLinIso 1 : H → H) = id := by
  refine denseEqualizer dense_span_single (prinLinIso 1).continuous continuous_id (funext ?_)
  rintro ⟨w, hw⟩
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨m, rfl⟩
    change prinLinIso 1 (eBasis m) = eBasis m
    rw [← toH_monom, prinLinIso_toH, cAct_one]
  · dsimp; simp only [map_zero]
  · intro x y _ _ hx hy; dsimp; simp only [map_add]; simp_all
  · intro c x _ hx; dsimp; simp only [map_smul]; simp_all

lemma prinLinIso_mul (g₁ g₂ : SLR 2) :
    (prinLinIso (g₁ * g₂) : H → H) = prinLinIso g₁ ∘ prinLinIso g₂ := by
  refine denseEqualizer dense_span_single (prinLinIso (g₁ * g₂)).continuous
    ((prinLinIso g₁).continuous.comp (prinLinIso g₂).continuous) (funext ?_)
  rintro ⟨w, hw⟩
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨m, rfl⟩
    change prinLinIso (g₁ * g₂) (eBasis m) = prinLinIso g₁ (prinLinIso g₂ (eBasis m))
    rw [← toH_monom, prinLinIso_toH, prinLinIso_toH, prinLinIso_toH, cAct_mul]
  · dsimp; simp only [map_zero]
  · intro x y _ _ hx hy; dsimp; simp only [map_add]; simp_all
  · intro c x _ hx; dsimp; simp only [map_smul]; simp_all

noncomputable def prinEquiv (g : SLR 2) : H ≃ₗᵢ[ℂ] H :=
  LinearIsometryEquiv.ofLinearIsometry (prinLinIso g) (prinLinIso g⁻¹)
    (LinearMap.ext fun x => by
      have := congrFun (prinLinIso_mul g g⁻¹) x
      rw [mul_inv_cancel, prinLinIso_one] at this; exact this.symm)
    (LinearMap.ext fun x => by
      have := congrFun (prinLinIso_mul g⁻¹ g) x
      rw [inv_mul_cancel, prinLinIso_one] at this; exact this.symm)

lemma continuous_prin_basis (m : ℤ) :
    Continuous fun g : SLR 2 => prinLinIso g (lp.single 2 m 1) := by
  have hjoint : Continuous fun p : SLR 2 × Circle => cAct p.1 (monom m) p.2 := by
    have hcA : Continuous fun p : SLR 2 × Circle => cayA p.1⁻¹ :=
      continuous_cayA.comp (continuous_inv.comp continuous_fst)
    have hcB : Continuous fun p : SLR 2 × Circle => cayB p.1⁻¹ :=
      continuous_cayB.comp (continuous_inv.comp continuous_fst)
    have hcZ : Continuous fun p : SLR 2 × Circle => (p.2 : ℂ) :=
      continuous_subtype_val.comp continuous_snd
    have hcDen : Continuous fun p : SLR 2 × Circle => cayDen p.1⁻¹ (p.2 : ℂ) :=
      ((continuous_star.comp hcB).mul hcZ).add (continuous_star.comp hcA)
    have hcNum : Continuous fun p : SLR 2 × Circle => cayNum p.1⁻¹ (p.2 : ℂ) :=
      (hcA.mul hcZ).add hcB
    have hden0 : ∀ p : SLR 2 × Circle, cayDen p.1⁻¹ (p.2 : ℂ) ≠ 0 := fun p =>
      cayDen_ne_zero p.1⁻¹ (Circle.norm_coe p.2)
    have hcMob : Continuous fun p : SLR 2 × Circle => cayMob p.1⁻¹ (p.2 : ℂ) :=
      hcNum.div hcDen hden0
    have hmob0 : ∀ p : SLR 2 × Circle, cayMob p.1⁻¹ (p.2 : ℂ) ≠ 0 := fun p e => by
      have h1 := norm_cayMob p.1⁻¹ (Circle.norm_coe p.2); rw [e, norm_zero] at h1; exact zero_ne_one h1
    have hcJac : Continuous fun p : SLR 2 × Circle => (cayJac p.1⁻¹ (p.2 : ℂ) : ℂ) :=
      continuous_ofReal.comp ((continuous_norm.comp hcDen).inv₀ fun p =>
        norm_ne_zero_iff.mpr (hden0 p))
    exact hcJac.mul (hcMob.zpow₀ m fun p => Or.inl (hmob0 p))
  have hcMap : Continuous fun g : SLR 2 => cAct g (monom m) := (ContinuousMap.curry ⟨_, hjoint⟩).continuous
  have hcToH : Continuous toH := continuous_of_linear_of_bound toH_add toH_smul (C := 1) (fun f => by simpa using norm_toH_le f)
  have heq : (fun g : SLR 2 => prinLinIso g (lp.single 2 m 1)) =
      fun g : SLR 2 => toH (cAct g (monom m)) :=
    funext fun g => liftOrthonormal_single _ _ m
  rw [heq]; exact hcToH.comp hcMap

/-- The spherical unitary principal series representation `π` of `SL(2, ℝ)` on `H = ℓ²(ℤ)`. -/
noncomputable def prinRep : HilbertUnitaryRep (SLR 2) where
  Carrier := H
  act :=
    { toFun := prinEquiv
      map_one' := LinearIsometryEquiv.ext fun x => congrFun prinLinIso_one x
      map_mul' := fun g₁ g₂ => LinearIsometryEquiv.ext fun x => congrFun (prinLinIso_mul g₁ g₂) x }
  continuous_act := continuous_rep_of_basis prinLinIso continuous_prin_basis

lemma prinRep_rot_eBasis (θ : ℝ) (m : ℤ) :
    prinRep.act (rot θ) (eBasis m) = Complex.exp (2 * (m : ℂ) * (θ : ℂ) * I) • eBasis m := by
  have hc : cAct (rot θ) (monom m) = Complex.exp (2 * (m : ℂ) * (θ : ℂ) * I) • monom m := by
    ext z
    change (cayJac (rot θ)⁻¹ z : ℂ) * (cayMob (rot θ)⁻¹ z) ^ m =
      Complex.exp (2 * (m : ℂ) * (θ : ℂ) * I) * (z : ℂ) ^ m
    rw [cayJac_rot_inv, ofReal_one, one_mul, cayMob_rot_inv, mul_zpow, ← Complex.exp_int_mul]
    congr 2; ring
  change prinLinIso (rot θ) (eBasis m) = _
  rw [← toH_monom, prinLinIso_toH, hc, toH_smul]

/-! ## 5. Topological irreducibility of `prinRep` -/

lemma fourier_proj_mem {M : Submodule ℂ H} (hM : IsClosed (M : Set H))
    (hinv : ∀ (g : SLR 2) (w : H), w ∈ M → prinRep.act g w ∈ M)
    {w : H} (hw : w ∈ M) (m : ℤ) (hm : w m ≠ 0) : eBasis m ∈ M := by
  let F : ℝ → H := fun θ => Complex.exp (-(2 * (m : ℂ) * (θ : ℂ) * I)) • prinRep.act (rot θ) w
  have hcRot : Continuous rot := by
    refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
    fin_cases i <;> fin_cases j <;> (dsimp [rot]; fun_prop)
  have hcF : Continuous F :=
    (by fun_prop : Continuous fun θ : ℝ =>
      Complex.exp (-(2 * (m : ℂ) * (θ : ℂ) * I))).smul
      ((prinRep.continuous_act w).comp hcRot)
  let avg : H := ((2 * Real.pi : ℝ)⁻¹ : ℂ) • ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ
  have havg_mem : avg ∈ M := by
    have : CompleteSpace M := @IsClosed.completeSpace_coe H _ _ (M : Set H) hM
    let FM : ℝ → M := fun θ =>
      ⟨F θ, M.smul_mem _ (hinv (rot θ) w hw)⟩
    have hcFM : Continuous FM := hcF.subtype_mk _
    have hval : M.subtypeL (∫ θ in (0 : ℝ)..(2 * Real.pi), FM θ) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ :=
      (M.subtypeL.intervalIntegral_comp_comm (hcFM.intervalIntegrable _ _)).symm
    refine M.smul_mem _ ?_
    rw [← hval]; exact (∫ θ in (0 : ℝ)..(2 * Real.pi), FM θ).2
  have havg_eq : avg = w m • eBasis m := by
    ext k
    rw [← inner_eBasis_left k avg, ← inner_eBasis_left k (w m • eBasis m),
      inner_smul_right, inner_eBasis_left]
    rw [← inner_eBasis_left k (∫ θ in (0 : ℝ)..(2 * Real.pi), F θ)]
    let φ : H →L[ℝ] ℂ := (innerSL ℂ (eBasis k)).restrictScalars ℝ
    have hcomm : φ (∫ θ in (0 : ℝ)..(2 * Real.pi), F θ) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), φ (F θ) :=
      (φ.intervalIntegral_comp_comm (hcF.intervalIntegrable _ _)).symm
    have hcomm' : inner ℂ (eBasis k) (∫ θ in (0 : ℝ)..(2 * Real.pi), F θ) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), φ (F θ) := hcomm
    rw [hcomm']
    have hpoint : ∀ θ : ℝ, φ (F θ) =
        w k * Complex.exp ((2 * (k - m) : ℤ) * (θ : ℂ) * I) := fun θ => by
      change inner ℂ (eBasis k)
        (Complex.exp (-(2 * (m : ℂ) * (θ : ℂ) * I)) • prinEquiv (rot θ) w) = _
      rw [inner_smul_right]
      have hadj : inner ℂ (eBasis k) (prinEquiv (rot θ) w) =
          inner ℂ (prinEquiv (rot (-θ)) (eBasis k)) w := by
        have hrl : prinEquiv (rot θ) (prinEquiv (rot (-θ)) (eBasis k)) = eBasis k := by
          have hm0 := (congrFun (prinLinIso_mul (rot θ) (rot (-θ))) (eBasis k)).symm
          rw [← rot_add, add_neg_cancel, show rot 0 = 1 by
            apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [rot]] at hm0
          exact hm0.trans (congrFun prinLinIso_one (eBasis k))
        have hiso := (prinEquiv (rot θ)).inner_map_map (prinEquiv (rot (-θ)) (eBasis k)) w
        rwa [hrl] at hiso
      have hrot : prinEquiv (rot (-θ)) (eBasis k) =
          Complex.exp (2 * (k : ℂ) * ((-θ : ℝ) : ℂ) * I) • eBasis k :=
        prinRep_rot_eBasis (-θ) k
      rw [hadj, hrot, inner_smul_left, inner_eBasis_left]
      have hconj : starRingEnd ℂ (Complex.exp (2 * (k : ℂ) * ((-θ : ℝ) : ℂ) * I)) =
          Complex.exp (2 * (k : ℂ) * (θ : ℂ) * I) := by
        rw [← Complex.exp_conj]; congr 1; simp [map_ofNat]
      have hexp : Complex.exp (2 * (k : ℂ) * (θ : ℂ) * I) *
          Complex.exp (-(2 * (m : ℂ) * (θ : ℂ) * I)) =
          Complex.exp ((2 * (k - m) : ℤ) * (θ : ℂ) * I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hconj, mul_left_comm, ← mul_assoc, hexp, mul_comm]
    simp_rw [hpoint, intervalIntegral.integral_const_mul, integral_exp_int_mul]
    by_cases hkm : k = m
    · subst hkm
      rw [inner_smul_right, inner_eBasis, if_pos rfl, mul_one]
      simp [ofReal_mul, ← mul_assoc, mul_comm (w k), Real.pi_ne_zero]
    · have hne : (2 * (k - m) : ℤ) ≠ 0 := by omega
      simp only [hne, ↓reduceIte, mul_zero]
      rw [inner_smul_right, inner_eBasis, if_neg hkm, mul_zero]
  rw [havg_eq] at havg_mem
  simpa [smul_smul, inv_mul_cancel₀ hm] using M.smul_mem (w m)⁻¹ havg_mem

lemma diagHyp_deriv_eBasis (m : ℤ) :
    Tendsto (fun s : ℝ => ((s : ℂ)⁻¹) • (prinEquiv (diagHyp s) (eBasis m) - eBasis m))
      (𝓝[≠] 0)
      (𝓝 (((m : ℂ) + 1 / 2) • eBasis (m + 1) + ((1 / 2 : ℂ) - (m : ℂ)) • eBasis (m - 1))) := by
  let targetC : C(Circle, ℂ) :=
    ((m : ℂ) + 1 / 2) • monom (m + 1) + ((1 / 2 : ℂ) - (m : ℂ)) • monom (m - 1)
  let G : ℝ → Circle → ℂ := fun s z => cAct (diagHyp s) (monom m) z
  -- Uniform difference-quotient limit on the compact circle `S¹` via mean value inequality
  -- on the derivative in `s`, which is jointly continuous around `s = 0`.
  let dG : ℝ → Circle → ℂ := fun s z =>
    let ch : ℂ := (Real.cosh s : ℂ)
    let sh : ℂ := (Real.sinh s : ℂ)
    let den : ℂ := -(sh * (z : ℂ)) + ch
    let denR : ℝ := ‖den‖
    let numR : ℝ := Real.sinh (2 * s) - Real.cosh (2 * s) * (z : ℂ).re
    let mob : ℂ := (ch * (z : ℂ) - sh) / den
    let dMob : ℂ := ((z : ℂ) ^ 2 - 1) / den ^ 2
    ((-(numR / denR ^ 3) : ℝ) : ℂ) * mob ^ m +
      ((denR⁻¹ : ℝ) : ℂ) * ((m : ℂ) * mob ^ (m - 1) * dMob)
  have hden_pos : ∀ (s : ℝ) (z : Circle), 0 < ‖-((Real.sinh s : ℂ) * (z : ℂ)) + Real.cosh s‖ := by
    intro s z
    have hd : cayDen (diagHyp (-s)) (z : ℂ) = -((Real.sinh s : ℂ) * (z : ℂ)) + Real.cosh s := by
      rw [cayDen, cayA_diagHyp, cayB_diagHyp, Real.cosh_neg, Real.sinh_neg, ofReal_neg,
        star_neg, RCLike.star_def, Complex.conj_ofReal, Complex.conj_ofReal, neg_mul]
    simpa only [hd] using norm_cayDen_pos (diagHyp (-s)) (Circle.norm_coe z)
  have hmob_norm : ∀ (s : ℝ) (z : Circle),
      ‖((Real.cosh s : ℂ) * (z : ℂ) - (Real.sinh s : ℂ)) /
        (-((Real.sinh s : ℂ) * (z : ℂ)) + (Real.cosh s : ℂ))‖ = 1 := by
    intro s z
    have hm : cayMob (diagHyp (-s)) (z : ℂ) =
        ((Real.cosh s : ℂ) * (z : ℂ) - (Real.sinh s : ℂ)) /
          (-((Real.sinh s : ℂ) * (z : ℂ)) + (Real.cosh s : ℂ)) := by
      rw [cayMob, cayNum, cayDen, cayA_diagHyp, cayB_diagHyp, Real.cosh_neg, Real.sinh_neg,
        ofReal_neg, star_neg, RCLike.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
        neg_mul, sub_eq_add_neg]
    simpa only [hm] using norm_cayMob (diagHyp (-s)) (Circle.norm_coe z)
  have hhasDeriv : ∀ (s : ℝ) (z : Circle), HasDerivAt (fun r => G r z) (dG s z) s := by
    intro s z
    have hz : ‖(z : ℂ)‖ = 1 := (Circle.norm_coe z)
    have hGe : ∀ r : ℝ, G r z =
        ((‖-((Real.sinh r : ℂ) * (z : ℂ)) + (Real.cosh r : ℂ)‖⁻¹ : ℝ) : ℂ) *
          (((Real.cosh r : ℂ) * (z : ℂ) - (Real.sinh r : ℂ)) /
            (-((Real.sinh r : ℂ) * (z : ℂ)) + (Real.cosh r : ℂ))) ^ m := fun r => by
      change ((cayJac (diagHyp r)⁻¹ z : ℝ) : ℂ) * (cayMob (diagHyp r)⁻¹ z) ^ m = _
      rw [diagHyp_inv, cayJac, cayMob, cayNum, cayDen, cayA_diagHyp, cayB_diagHyp,
        Real.cosh_neg, Real.sinh_neg, ofReal_neg, star_neg, RCLike.star_def,
        Complex.conj_ofReal, Complex.conj_ofReal, neg_mul, sub_eq_add_neg]
    simp_rw [hGe]
    have hdp : 0 < ‖-((Real.sinh s : ℂ) * (z : ℂ)) + (Real.cosh s : ℂ)‖ := hden_pos s z
    have hd0 : -((Real.sinh s : ℂ) * (z : ℂ)) + (Real.cosh s : ℂ) ≠ 0 :=
      norm_ne_zero_iff.mp (ne_of_gt hdp)
    have hnormSq : ∀ r : ℝ,
        ‖-((Real.sinh r : ℂ) * (z : ℂ)) + (Real.cosh r : ℂ)‖ =
          Real.sqrt (Real.cosh (2 * r) - Real.sinh (2 * r) * (z : ℂ).re) := fun r => by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      congr 1
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [add_re, neg_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
        add_im, neg_im, mul_im]
      have hz2 : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
        have h1 : Complex.normSq (z : ℂ) = 1 := by
          rw [Complex.normSq_eq_norm_sq, hz, one_pow]
        rw [Complex.normSq_apply] at h1; linarith
      have hc2 : Real.cosh (2 * r) = Real.cosh r ^ 2 + Real.sinh r ^ 2 := by
        rw [two_mul, Real.cosh_add]; ring
      have hs2 : Real.sinh (2 * r) = 2 * Real.sinh r * Real.cosh r := Real.sinh_two_mul r
      rw [hc2, hs2]
      linear_combination (Real.sinh r ^ 2) * hz2
    have hdInside : HasDerivAt
        (fun r : ℝ => Real.cosh (2 * r) - Real.sinh (2 * r) * (z : ℂ).re)
        (2 * (Real.sinh (2 * s) - Real.cosh (2 * s) * (z : ℂ).re)) s := by
      have hlin : HasDerivAt (fun r : ℝ => 2 * r) 2 s := by
        simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
      have hc := (Real.hasDerivAt_cosh (2 * s)).comp s hlin
      have hs := ((Real.hasDerivAt_sinh (2 * s)).comp s hlin).mul_const (z : ℂ).re
      have hsub := hc.sub hs
      have heq : Real.sinh (2 * s) * 2 - Real.cosh (2 * s) * 2 * (z : ℂ).re =
          2 * (Real.sinh (2 * s) - Real.cosh (2 * s) * (z : ℂ).re) := by ring
      rwa [heq] at hsub
    have hdJac : HasDerivAt
        (fun r : ℝ => ((‖-((Real.sinh r : ℂ) * (z : ℂ)) + (Real.cosh r : ℂ)‖⁻¹ : ℝ) : ℂ))
        (((-((Real.sinh (2 * s) - Real.cosh (2 * s) * (z : ℂ).re) /
            ‖-((Real.sinh s : ℂ) * (z : ℂ)) + (Real.cosh s : ℂ)‖ ^ 3)) : ℝ) : ℂ) s := by
      have hpos_in : Real.cosh (2 * s) - Real.sinh (2 * s) * (z : ℂ).re ≠ 0 := by
        intro e; have h0 := hnormSq s; rw [e, Real.sqrt_zero] at h0; linarith
      have hdN : HasDerivAt
          (fun r : ℝ => ‖-((Real.sinh r : ℂ) * (z : ℂ)) + (Real.cosh r : ℂ)‖)
          ((Real.sinh (2 * s) - Real.cosh (2 * s) * (z : ℂ).re) /
            ‖-((Real.sinh s : ℂ) * (z : ℂ)) + (Real.cosh s : ℂ)‖) s := by
        have hs0 := hdInside.sqrt hpos_in
        rw [← hnormSq s] at hs0
        have hfn : (fun r : ℝ => ‖-((Real.sinh r : ℂ) * (z : ℂ)) + (Real.cosh r : ℂ)‖) =
            fun r : ℝ => Real.sqrt (Real.cosh (2 * r) - Real.sinh (2 * r) * (z : ℂ).re) :=
          funext hnormSq
        rw [hfn]
        convert hs0 using 1
        ring
      have hdI := hdN.inv (ne_of_gt hdp)
      have hco : HasDerivAt (fun r : ℝ => ((‖-((Real.sinh r : ℂ) * (z : ℂ)) + (Real.cosh r : ℂ)‖⁻¹ : ℝ) : ℂ))
          (_ : ℂ) s := HasDerivAt.ofReal_comp hdI
      convert hco using 1
      apply ofReal_inj.mpr
      set D := ‖-((Real.sinh s : ℂ) * (z : ℂ)) + (Real.cosh s : ℂ)‖
      have hdp0 : D ≠ 0 := ne_of_gt hdp
      field_simp [hdp0]
    have hdCh : HasDerivAt (fun r : ℝ => (Real.cosh r : ℂ)) (Real.sinh s : ℂ) s := by
      exact (Real.hasDerivAt_cosh s).ofReal_comp
    have hdSh : HasDerivAt (fun r : ℝ => (Real.sinh r : ℂ)) (Real.cosh s : ℂ) s := by
      exact (Real.hasDerivAt_sinh s).ofReal_comp
    have hdNum : HasDerivAt
        (fun r : ℝ => (Real.cosh r : ℂ) * (z : ℂ) - (Real.sinh r : ℂ))
        ((Real.sinh s : ℂ) * (z : ℂ) - (Real.cosh s : ℂ)) s :=
      (hdCh.mul_const (z : ℂ)).sub hdSh
    have hdDen : HasDerivAt
        (fun r : ℝ => -((Real.sinh r : ℂ) * (z : ℂ)) + (Real.cosh r : ℂ))
        (-((Real.cosh s : ℂ) * (z : ℂ)) + (Real.sinh s : ℂ)) s :=
      (hdSh.mul_const (z : ℂ)).neg.add hdCh
    have hdMob : HasDerivAt
        (fun r : ℝ => ((Real.cosh r : ℂ) * (z : ℂ) - (Real.sinh r : ℂ)) /
          (-((Real.sinh r : ℂ) * (z : ℂ)) + (Real.cosh r : ℂ)))
        (((z : ℂ) ^ 2 - 1) / (-((Real.sinh s : ℂ) * (z : ℂ)) + (Real.cosh s : ℂ)) ^ 2) s := by
      have hdiv := hdNum.div hdDen hd0
      have hcs : (Real.cosh s : ℂ) ^ 2 - (Real.sinh s : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cosh_sq_sub_sinh_sq s
      have htop : ((Real.sinh s : ℂ) * (z : ℂ) - (Real.cosh s : ℂ)) *
              (-((Real.sinh s : ℂ) * (z : ℂ)) + (Real.cosh s : ℂ)) -
            ((Real.cosh s : ℂ) * (z : ℂ) - (Real.sinh s : ℂ)) *
              (-((Real.cosh s : ℂ) * (z : ℂ)) + (Real.sinh s : ℂ)) = (z : ℂ) ^ 2 - 1 := by
        linear_combination ((z : ℂ) ^ 2 - 1) * hcs
      rwa [htop] at hdiv
    have hmob_ne : ((Real.cosh s : ℂ) * (z : ℂ) - (Real.sinh s : ℂ)) /
        (-((Real.sinh s : ℂ) * (z : ℂ)) + (Real.cosh s : ℂ)) ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [hmob_norm s z]; exact one_ne_zero)
    have hdPow : HasDerivAt
        (fun r : ℝ => (((Real.cosh r : ℂ) * (z : ℂ) - (Real.sinh r : ℂ)) /
          (-((Real.sinh r : ℂ) * (z : ℂ)) + (Real.cosh r : ℂ))) ^ m)
        ((m : ℂ) * (((Real.cosh s : ℂ) * (z : ℂ) - (Real.sinh s : ℂ)) /
          (-((Real.sinh s : ℂ) * (z : ℂ)) + (Real.cosh s : ℂ))) ^ (m - 1) *
          (((z : ℂ) ^ 2 - 1) /
            (-((Real.sinh s : ℂ) * (z : ℂ)) + (Real.cosh s : ℂ)) ^ 2)) s := by
      exact hasDerivAt_comp_zpow m hdMob hmob_ne
    exact hdJac.mul hdPow
  have hdG0 : ∀ z : Circle, dG 0 z = targetC z := fun z => by
    have hz0 : (z : ℂ) ≠ 0 := (circle_ne_zero z)
    have hinv : (z : ℂ)⁻¹ = star (z : ℂ) := by
      apply mul_left_cancel₀ hz0
      rw [mul_inv_cancel₀ hz0, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, (Circle.norm_coe z),
        one_pow, ofReal_one]
    have hre : ((z : ℂ).re : ℂ) = ((z : ℂ) + (z : ℂ)⁻¹) / 2 := by
      rw [hinv]; apply Complex.ext <;> simp
    have hzm : (z : ℂ) ^ m = (z : ℂ) ^ (m - 1) * (z : ℂ) := by
      rw [← zpow_add_one₀ hz0]; congr 1; ring
    have hzm1 : (z : ℂ) ^ (m + 1) = (z : ℂ) ^ (m - 1) * (z : ℂ) ^ 2 := by
      rw [show (z : ℂ) ^ 2 = (z : ℂ) ^ (2 : ℤ) from rfl, ← zpow_add₀ hz0]; congr 1; ring
    change ((-((Real.sinh (2 * (0 : ℝ)) - Real.cosh (2 * (0 : ℝ)) * (z : ℂ).re) /
        ‖-(((Real.sinh (0 : ℝ) : ℂ)) * (z : ℂ)) + (Real.cosh (0 : ℝ) : ℂ)‖ ^ 3) : ℝ) : ℂ) *
        (((Real.cosh (0 : ℝ) : ℂ) * (z : ℂ) - (Real.sinh (0 : ℝ) : ℂ)) /
          (-(((Real.sinh (0 : ℝ) : ℂ)) * (z : ℂ)) + (Real.cosh (0 : ℝ) : ℂ))) ^ m +
      ((‖-(((Real.sinh (0 : ℝ) : ℂ)) * (z : ℂ)) + (Real.cosh (0 : ℝ) : ℂ)‖⁻¹ : ℝ) : ℂ) *
        ((m : ℂ) * (((Real.cosh (0 : ℝ) : ℂ) * (z : ℂ) - (Real.sinh (0 : ℝ) : ℂ)) /
          (-(((Real.sinh (0 : ℝ) : ℂ)) * (z : ℂ)) + (Real.cosh (0 : ℝ) : ℂ))) ^ (m - 1) *
          (((z : ℂ) ^ 2 - 1) /
            (-(((Real.sinh (0 : ℝ) : ℂ)) * (z : ℂ)) + (Real.cosh (0 : ℝ) : ℂ)) ^ 2)) =
      ((m : ℂ) + 1 / 2) * (z : ℂ) ^ (m + 1) + (1 / 2 - (m : ℂ)) * (z : ℂ) ^ (m - 1)
    simp only [mul_zero, Real.cosh_zero, Real.sinh_zero, ofReal_one, ofReal_zero, zero_mul,
      neg_zero, zero_add, zero_sub, norm_one, one_pow, one_mul, sub_zero, div_one, inv_one,
      neg_neg]
    rw [hre]
    calc ((z : ℂ) + (z : ℂ)⁻¹) / 2 * (z : ℂ) ^ m +
          (m : ℂ) * (z : ℂ) ^ (m - 1) * ((z : ℂ) ^ 2 - 1)
        = ((z : ℂ) + (z : ℂ)⁻¹) / 2 * ((z : ℂ) ^ (m - 1) * (z : ℂ)) +
            (m : ℂ) * (z : ℂ) ^ (m - 1) * ((z : ℂ) ^ 2 - 1) := by rw [hzm]
      _ = ((m : ℂ) + 1 / 2) * ((z : ℂ) ^ (m - 1) * (z : ℂ) ^ 2) +
            (1 / 2 - (m : ℂ)) * (z : ℂ) ^ (m - 1) := by field_simp [hz0]; ring
      _ = ((m : ℂ) + 1 / 2) * (z : ℂ) ^ (m + 1) + (1 / 2 - (m : ℂ)) * (z : ℂ) ^ (m - 1) := by
            rw [hzm1]
  have hG0 : ∀ z : Circle, G 0 z = monom m z := fun z => by
    have hd1 : diagHyp 0 = 1 := by
      apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [diagHyp]
    simp [G, hd1, cAct_one]
  have hcont_dG : Continuous fun p : ℝ × Circle => dG p.1 p.2 := by
    have hcS : Continuous fun p : ℝ × Circle => p.1 := continuous_fst
    have hcZ : Continuous fun p : ℝ × Circle => (p.2 : ℂ) :=
      continuous_subtype_val.comp continuous_snd
    have hcCh : Continuous fun p : ℝ × Circle => (Real.cosh p.1 : ℂ) :=
      continuous_ofReal.comp (Real.continuous_cosh.comp hcS)
    have hcSh : Continuous fun p : ℝ × Circle => (Real.sinh p.1 : ℂ) :=
      continuous_ofReal.comp (Real.continuous_sinh.comp hcS)
    have hcDen : Continuous fun p : ℝ × Circle =>
        -((Real.sinh p.1 : ℂ) * (p.2 : ℂ)) + (Real.cosh p.1 : ℂ) :=
      (hcSh.mul hcZ).neg.add hcCh
    have hden0 : ∀ p : ℝ × Circle,
        -((Real.sinh p.1 : ℂ) * (p.2 : ℂ)) + (Real.cosh p.1 : ℂ) ≠ 0 := fun p =>
      norm_ne_zero_iff.mp (ne_of_gt (hden_pos p.1 p.2))
    have hcDenR : Continuous fun p : ℝ × Circle =>
        ‖-((Real.sinh p.1 : ℂ) * (p.2 : ℂ)) + (Real.cosh p.1 : ℂ)‖ :=
      continuous_norm.comp hcDen
    have hcNumR : Continuous fun p : ℝ × Circle =>
        Real.sinh (2 * p.1) - Real.cosh (2 * p.1) * (p.2 : ℂ).re :=
      (Real.continuous_sinh.comp (continuous_const.mul hcS)).sub
        ((Real.continuous_cosh.comp (continuous_const.mul hcS)).mul
          (Complex.continuous_re.comp hcZ))
    have hcMob : Continuous fun p : ℝ × Circle =>
        ((Real.cosh p.1 : ℂ) * (p.2 : ℂ) - (Real.sinh p.1 : ℂ)) /
          (-((Real.sinh p.1 : ℂ) * (p.2 : ℂ)) + (Real.cosh p.1 : ℂ)) :=
      ((hcCh.mul hcZ).sub hcSh).div hcDen hden0
    have hmob0 : ∀ p : ℝ × Circle,
        ((Real.cosh p.1 : ℂ) * (p.2 : ℂ) - (Real.sinh p.1 : ℂ)) /
          (-((Real.sinh p.1 : ℂ) * (p.2 : ℂ)) + (Real.cosh p.1 : ℂ)) ≠ 0 := fun p e => by
      have h1 := hmob_norm p.1 p.2; rw [e, norm_zero] at h1; exact zero_ne_one h1
    have hcDMob : Continuous fun p : ℝ × Circle =>
        ((p.2 : ℂ) ^ 2 - 1) /
          (-((Real.sinh p.1 : ℂ) * (p.2 : ℂ)) + (Real.cosh p.1 : ℂ)) ^ 2 :=
      ((hcZ.pow 2).sub continuous_const).div (hcDen.pow 2) fun p => pow_ne_zero 2 (hden0 p)
    have hc1 : Continuous fun p : ℝ × Circle =>
        ((-((Real.sinh (2 * p.1) - Real.cosh (2 * p.1) * (p.2 : ℂ).re) /
          ‖-((Real.sinh p.1 : ℂ) * (p.2 : ℂ)) + (Real.cosh p.1 : ℂ)‖ ^ 3) : ℝ) : ℂ) :=
      continuous_ofReal.comp ((hcNumR.div (hcDenR.pow 3) fun p =>
        pow_ne_zero 3 (ne_of_gt (hden_pos p.1 p.2))).neg)
    have hc2 : Continuous fun p : ℝ × Circle =>
        ((‖-((Real.sinh p.1 : ℂ) * (p.2 : ℂ)) + (Real.cosh p.1 : ℂ)‖⁻¹ : ℝ) : ℂ) :=
      continuous_ofReal.comp (hcDenR.inv₀ fun p => ne_of_gt (hden_pos p.1 p.2))
    exact (hc1.mul (hcMob.zpow₀ m fun p => Or.inl (hmob0 p))).add
      (hc2.mul ((continuous_const.mul (hcMob.zpow₀ (m - 1) fun p => Or.inl (hmob0 p))).mul hcDMob))
  let K : Set (ℝ × Circle) := Set.Icc (-1 : ℝ) 1 ×ˢ (Set.univ : Set Circle)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_univ
  have hunif : UniformContinuousOn (fun p : ℝ × Circle => dG p.1 p.2) K :=
    hK.uniformContinuousOn_of_continuous hcont_dG.continuousOn
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₀, hδ₀, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 2) (half_pos hε)
  refine ⟨min δ₀ 1, lt_min hδ₀ one_pos, fun s hs_ne hs_dist => ?_⟩
  have hs0 : s ≠ 0 := Set.mem_compl_singleton_iff.mp hs_ne
  have hs_abs_pos : 0 < |s| := abs_pos.mpr hs0
  have hs_lt_δ₀ : |s| < δ₀ := by
    have : dist s 0 < min δ₀ 1 := hs_dist
    rw [Real.dist_eq, sub_zero] at this
    exact lt_of_lt_of_le this (min_le_left _ _)
  have hs_le_one : |s| ≤ 1 := by
    have : dist s 0 < min δ₀ 1 := hs_dist
    rw [Real.dist_eq, sub_zero] at this
    exact (lt_of_lt_of_le this (min_le_right _ _)).le
  have hsup : ‖((s : ℂ)⁻¹) • (cAct (diagHyp s) (monom m) - monom m) - targetC‖ ≤ ε / 2 := by
    rw [ContinuousMap.norm_le _ (half_pos hε).le]
    intro z
    have hdiff : ∀ r ∈ Set.uIcc (0 : ℝ) s,
        HasDerivWithinAt (fun t : ℝ => G t z - (t : ℂ) * dG 0 z)
          (dG r z - dG 0 z) (Set.uIcc (0 : ℝ) s) r := fun r _ => by
      have hlin : HasDerivAt (fun t : ℝ => (t : ℂ) * dG 0 z) (dG 0 z) r := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const (dG 0 z)
      exact ((hhasDeriv r z).sub hlin).hasDerivWithinAt
    have hbound : ∀ r ∈ Set.uIcc (0 : ℝ) s, ‖dG r z - dG 0 z‖ ≤ ε / 2 := fun r hr => by
      have hr_abs : |r| ≤ |s| := by
        rcases le_total (0 : ℝ) s with h0s | hs0'
        · rw [Set.uIcc_of_le h0s] at hr
          rw [abs_of_nonneg hr.1, abs_of_nonneg h0s]; exact hr.2
        · rw [Set.uIcc_of_ge hs0'] at hr
          rw [abs_of_nonpos hr.2, abs_of_nonpos hs0']; linarith [hr.1]
      have hrK : (r, z) ∈ K := by
        refine ⟨?_, trivial⟩
        exact abs_le.mp (hr_abs.trans hs_le_one)
      have h0K : ((0 : ℝ), z) ∈ K := ⟨⟨by norm_num, by norm_num⟩, trivial⟩
      have hdist_rz : dist (r, z) ((0 : ℝ), z) < δ₀ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, sub_zero]
        exact lt_of_le_of_lt hr_abs hs_lt_δ₀
      have := hδ (r, z) hrK ((0 : ℝ), z) h0K hdist_rz
      rw [dist_eq_norm] at this
      exact this.le
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr => hdiff r hr) hbound (convex_uIcc 0 s)
      Set.left_mem_uIcc Set.right_mem_uIcc
    simp only [ofReal_zero, zero_mul, sub_zero, Real.norm_eq_abs, hG0 z, hdG0 z] at hmvt
    have hrewrite :
        (((s : ℂ)⁻¹) • (cAct (diagHyp s) (monom m) - monom m) - targetC) z =
          (s : ℂ)⁻¹ * (G s z - (s : ℂ) * targetC z - monom m z) := by
      have hsc : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs0
      simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul, G]
      field_simp [hsc]
      ring
    rw [hrewrite, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
    calc |s|⁻¹ * ‖G s z - (s : ℂ) * targetC z - monom m z‖
        ≤ |s|⁻¹ * (ε / 2 * |s|) :=
          mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr hs_abs_pos.le)
      _ = ε / 2 := by field_simp [ne_of_gt hs_abs_pos]
  have htoH_sub : ∀ u v : C(Circle, ℂ), toH (u - v) = toH u - toH v := fun u v => by
    rw [sub_eq_add_neg, show -v = (-1 : ℂ) • v by simp, toH_add, toH_smul]; simp [sub_eq_add_neg]
  have htoH_eq :
      toH (((s : ℂ)⁻¹) • (cAct (diagHyp s) (monom m) - monom m) - targetC) =
        ((s : ℂ)⁻¹) • (prinEquiv (diagHyp s) (eBasis m) - eBasis m) -
          (((m : ℂ) + 1 / 2) • eBasis (m + 1) + ((1 / 2 : ℂ) - (m : ℂ)) • eBasis (m - 1)) := by
    have hact : prinEquiv (diagHyp s) (eBasis m) = toH (cAct (diagHyp s) (monom m)) := by
      change prinLinIso (diagHyp s) (eBasis m) = _
      rw [← toH_monom, prinLinIso_toH]
    simp only [htoH_sub, toH_smul, targetC, toH_add, toH_monom, hact]
  rw [dist_eq_norm, ← htoH_eq]
  exact lt_of_le_of_lt ((norm_toH_le _).trans hsup) (half_lt_self hε)

theorem isIrred_prinRep : IsTopologicallyIrreducible prinRep := by
  refine ⟨⟨⟨(0 : H), (eBasis 0 : H), fun h => ?_⟩⟩, ?_⟩
  · have h0 := congrArg (fun x : H => x 0) h
    simp [eBasis] at h0
  · intro (M : Submodule ℂ H) hM hinv
    by_cases hbot : M = ⊥
    · exact Or.inl hbot
    · refine Or.inr ?_
      obtain ⟨w, hwM, hw0⟩ : ∃ w ∈ M, w ≠ 0 := by
        by_contra hall; push Not at hall
        exact hbot (eq_bot_iff.mpr fun x hx => hall x hx)
      obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℤ, w m₀ ≠ 0 := by
        by_contra hall; push Not at hall
        exact hw0 (by ext k; exact hall k)
      have hm₀_mem : eBasis m₀ ∈ M := fourier_proj_mem hM hinv hwM m₀ hm₀
      have hstep : ∀ m : ℤ, eBasis m ∈ M → eBasis (m + 1) ∈ M ∧ eBasis (m - 1) ∈ M := by
        intro m hm
        have hseq : ∀ s : ℝ,
            ((s : ℂ)⁻¹) • (prinEquiv (diagHyp s) (eBasis m) - eBasis m) ∈ M := fun s =>
          M.smul_mem _ (M.sub_mem (hinv (diagHyp s) (eBasis m) hm) hm)
        have hlim : ((m : ℂ) + 1 / 2) • eBasis (m + 1) +
            ((1 / 2 : ℂ) - (m : ℂ)) • eBasis (m - 1) ∈ M :=
          hM.mem_of_tendsto (diagHyp_deriv_eBasis m) (Eventually.of_forall hseq)
        have hne_idx : m - 1 ≠ m + 1 := by omega
        have hc1 : (((m : ℂ) + 1 / 2) • eBasis (m + 1) +
            ((1 / 2 : ℂ) - (m : ℂ)) • eBasis (m - 1)) (m + 1) ≠ 0 := by
          simp only [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
            eBasis, lp.single_apply, Pi.single_apply, if_true, if_neg hne_idx.symm, mul_one,
            mul_zero, add_zero]
          intro he
          have hre := congrArg Complex.re he
          simp at hre
          have h2 : (2 * m : ℤ) = -1 := by exact_mod_cast (show (2 * (m : ℝ)) = -1 by linarith)
          omega
        have hc2 : (((m : ℂ) + 1 / 2) • eBasis (m + 1) +
            ((1 / 2 : ℂ) - (m : ℂ)) • eBasis (m - 1)) (m - 1) ≠ 0 := by
          simp only [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
            eBasis, lp.single_apply, Pi.single_apply, if_true, if_neg hne_idx, mul_one,
            mul_zero, zero_add]
          intro he
          have hre := congrArg Complex.re he
          simp at hre
          have h2 : (2 * m : ℤ) = 1 := by exact_mod_cast (show (2 * (m : ℝ)) = 1 by linarith)
          omega
        exact ⟨fourier_proj_mem hM hinv hlim (m + 1) hc1, fourier_proj_mem hM hinv hlim (m - 1) hc2⟩
      have hup : ∀ n : ℕ, eBasis (m₀ + (n : ℤ)) ∈ M := fun n => by
        induction n with
        | zero => simpa using hm₀_mem
        | succ n ih =>
          simpa [Nat.cast_succ, add_assoc] using (hstep (m₀ + (n : ℤ)) ih).1
      have hdown : ∀ n : ℕ, eBasis (m₀ - (n : ℤ)) ∈ M := fun n => by
        induction n with
        | zero => simpa using hm₀_mem
        | succ n ih =>
          have h2 := (hstep (m₀ - (n : ℤ)) ih).2
          have he : m₀ - (n : ℤ) - 1 = m₀ - ((n + 1 : ℕ) : ℤ) := by push_cast; ring
          rwa [he] at h2
      have hall : ∀ k : ℤ, eBasis k ∈ M := fun k => by
        by_cases hle : m₀ ≤ k
        · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hle)
          have hk : k = m₀ + (n : ℤ) := by omega
          rw [hk]; exact hup n
        · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr (le_of_not_ge hle))
          have hk : k = m₀ - (n : ℤ) := by omega
          rw [hk]; exact hdown n
      have hspan : Submodule.span ℂ (Set.range fun k : ℤ => (lp.single 2 k 1 : H)) ≤ M := by
        rw [Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        exact hall k
      exact top_unique fun (x : H) _ => hM.closure_subset (closure_mono hspan (dense_span_single x))

/-! ## 6. `SO(2)`-admissibility of `prinRep` -/

/-- Schur's lemma for finite-dimensional irreducible complex representations of abelian `SO(2)`:
every element acts as a scalar. -/
lemma sor2_irred_scalar {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [FiniteDimensional ℂ U] (σ : FiniteDimIrredRep (SOR 2) U) :
    ∃ χ : SOR 2 → ℂ, ∀ (k : SOR 2) (u : U), σ.act k u = χ k • u := by
  have : Nontrivial U := σ.nontrivial
  have hpt : ∀ k : SOR 2, ∃ c : ℂ, ∀ u : U, σ.act k u = c • u := fun k => by
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (σ.act k)
    let W : Submodule ℂ U := LinearMap.ker (σ.act k - c • LinearMap.id)
    have hWne : W ≠ ⊥ := fun hbot => by
      obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
      have hvW : v ∈ W := show σ.act k v - c • v = 0 from sub_eq_zero.mpr hv.apply_eq_smul
      rw [hbot] at hvW; exact hv.2 hvW
    have hWinv : ∀ (r : SOR 2) (w : U), w ∈ W → σ.act r w ∈ W := fun r w hw => by
      show σ.act k (σ.act r w) - c • σ.act r w = 0
      have hw0 : σ.act k w = c • w := sub_eq_zero.mp hw
      have hcomm : σ.act k (σ.act r w) = σ.act r (σ.act k w) := by
        have hm : σ.act k * σ.act r = σ.act r * σ.act k := by
          rw [← map_mul, sor2_mul_comm, map_mul]
        exact congrArg (fun f : U →ₗ[ℂ] U => f w) hm
      rw [hcomm, hw0, map_smul, sub_self]
    have htop : W = ⊤ := (σ.irreducible W hWinv).resolve_left hWne
    refine ⟨c, fun u => ?_⟩
    have hu : u ∈ W := by rw [htop]; trivial
    exact sub_eq_zero.mp hu
  exact ⟨fun k => (hpt k).choose, fun k => (hpt k).choose_spec⟩

def hCoord (v : H) (m : ℤ) : ℂ := v m

lemma intertwine_rot_coord {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [FiniteDimensional ℂ U] (σ : FiniteDimIrredRep (SOR 2) U)
    (χ : SOR 2 → ℂ) (hχ : ∀ (k : SOR 2) (u : U), σ.act k u = χ k • u)
    (T : intertwiningSpace σ prinRep) (u : U) (m : ℤ) (θ : ℝ) :
    χ ⟨rot θ, rot_mem_SOR θ⟩ * hCoord (T.1 u) m =
      Complex.exp (2 * (m : ℂ) * (θ : ℂ) * I) * hCoord (T.1 u) m := by
  have heq : T.1 (σ.act ⟨rot θ, rot_mem_SOR θ⟩ u) = prinEquiv (rot θ) (T.1 u) :=
    T.2 ⟨rot θ, rot_mem_SOR θ⟩ u
  rw [hχ, map_smul] at heq
  let v : H := T.1 u
  have hin : inner ℂ (eBasis m) (χ ⟨rot θ, rot_mem_SOR θ⟩ • v) =
      inner ℂ (eBasis m) (prinEquiv (rot θ) v) :=
    congrArg (fun y : H => inner ℂ (eBasis m) y) heq
  rw [inner_smul_right, inner_eBasis_left] at hin
  change χ ⟨rot θ, rot_mem_SOR θ⟩ * hCoord (T.1 u) m = _ at hin
  have hrhs : inner ℂ (eBasis m) (prinEquiv (rot θ) v) =
      Complex.exp (2 * (m : ℂ) * (θ : ℂ) * I) * hCoord (T.1 u) m := by
    have hadj : inner ℂ (eBasis m) (prinEquiv (rot θ) v) =
        inner ℂ (prinEquiv (rot (-θ)) (eBasis m)) v := by
      have hrl : prinEquiv (rot θ) (prinEquiv (rot (-θ)) (eBasis m)) = eBasis m := by
        have hm := (congrFun (prinLinIso_mul (rot θ) (rot (-θ))) (eBasis m)).symm
        rw [← rot_add, add_neg_cancel, show rot 0 = 1 by
          apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [rot]] at hm
        exact hm.trans (congrFun prinLinIso_one (eBasis m))
      have hiso := (prinEquiv (rot θ)).inner_map_map (prinEquiv (rot (-θ)) (eBasis m)) v
      rwa [hrl] at hiso
    have hrot : prinEquiv (rot (-θ)) (eBasis m) =
        Complex.exp (2 * (m : ℂ) * ((-θ : ℝ) : ℂ) * I) • eBasis m :=
      prinRep_rot_eBasis (-θ) m
    rw [hadj, hrot, inner_smul_left, inner_eBasis_left]
    congr 1
    rw [← Complex.exp_conj]
    congr 1
    simp [map_ofNat]
  exact hin.trans hrhs

theorem isAdmissible_prinRep : IsAdmissible prinRep := by
  intro U _ _ _ σ
  obtain ⟨χ, hχ⟩ := sor2_irred_scalar σ
  by_cases hex : ∃ (T : intertwiningSpace σ prinRep) (u : U) (m : ℤ), hCoord (T.1 u) m ≠ 0
  · obtain ⟨T₀, u₀, m₀, hm₀⟩ := hex
    have hχ_eq : ∀ θ : ℝ,
        χ ⟨rot θ, rot_mem_SOR θ⟩ = Complex.exp (2 * (m₀ : ℂ) * (θ : ℂ) * I) := fun θ =>
      mul_right_cancel₀ hm₀ (intertwine_rot_coord σ χ hχ T₀ u₀ m₀ θ)
    have hvanish : ∀ (T : intertwiningSpace σ prinRep) (u : U) (m : ℤ),
        m ≠ m₀ → hCoord (T.1 u) m = 0 := by
      intro T u m hmm
      by_contra hne
      let d : ℤ := m - m₀
      have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hmm
      let θ : ℝ := Real.pi / (2 * (d : ℝ))
      have heq := mul_right_cancel₀ hne (intertwine_rot_coord σ χ hχ T u m θ)
      rw [hχ_eq θ] at heq
      have hdiff : Complex.exp (2 * (m : ℂ) * (θ : ℂ) * I) =
          -Complex.exp (2 * (m₀ : ℂ) * (θ : ℂ) * I) := by
        have hsplit : 2 * (m : ℂ) * (θ : ℂ) * I =
            2 * (m₀ : ℂ) * (θ : ℂ) * I + (Real.pi : ℂ) * I := by
          have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hmm
          have hθc : (θ : ℂ) = (Real.pi : ℂ) / (2 * (d : ℂ)) := by simp [θ]
          have hmc : (m : ℂ) = (m₀ : ℂ) + (d : ℂ) := by simp [d]
          rw [hθc, hmc]
          field_simp [hdc]
        rw [hsplit, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
      rw [hdiff] at heq
      have h2 : (2 : ℂ) * Complex.exp (2 * (m₀ : ℂ) * (θ : ℂ) * I) = 0 := by
        calc (2 : ℂ) * Complex.exp (2 * (m₀ : ℂ) * (θ : ℂ) * I)
            = Complex.exp (2 * (m₀ : ℂ) * (θ : ℂ) * I) -
                (-Complex.exp (2 * (m₀ : ℂ) * (θ : ℂ) * I)) := by ring
          _ = 0 := sub_eq_zero.mpr heq
      exact (mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)) h2
    let evalMap : intertwiningSpace σ prinRep →ₗ[ℂ] (U →ₗ[ℂ] ℂ) :=
      { toFun := fun T =>
          { toFun := fun u => hCoord (T.1 u) m₀
            map_add' := fun u v => by rw [map_add]; rfl
            map_smul' := fun c u => by rw [map_smul]; rfl }
        map_add' := fun T₁ T₂ => by ext u; rfl
        map_smul' := fun c T => by ext u; rfl }
    have hinj : Function.Injective evalMap := fun T₁ T₂ h => by
      apply Subtype.ext; apply LinearMap.ext; intro u
      let v₁ : H := T₁.1 u
      let v₂ : H := T₂.1 u
      change v₁ = v₂
      ext m
      by_cases hm : m = m₀
      · subst hm; exact congrArg (fun f : U →ₗ[ℂ] ℂ => f u) h
      · exact (hvanish T₁ u m hm).trans (hvanish T₂ u m hm).symm
    exact Module.Finite.of_injective evalMap hinj
  · push Not at hex
    have : Subsingleton (intertwiningSpace σ prinRep) :=
      ⟨fun T₁ T₂ => Subtype.ext <| LinearMap.ext fun u => by
        let v₁ : H := T₁.1 u
        let v₂ : H := T₂.1 u
        change v₁ = v₂
        ext m
        exact (hex T₁ u m).trans (hex T₂ u m).symm⟩
    infer_instance

/-! ## 7. Hilbert exterior square `prinRep ∧ prinRep` and failure of admissibility -/

/-- Strict integer pairs `{(i, j) ∈ ℤ × ℤ | i < j}` indexing an orthonormal basis of `H ∧ H`. -/
abbrev PairZ : Type := { p : ℤ × ℤ // p.1 < p.2 }

/-- Carrier Hilbert space `W = ℓ²(PairZ)` of the exterior square `prinRep ∧ prinRep`. -/
abbrev WSpace : Type := lp (fun _ : PairZ => ℂ) 2

lemma memℓp_two_iff_summable {ι : Type} (f : ι → ℂ) :
    Memℓp f 2 ↔ Summable (fun i : ι => ‖f i‖ ^ 2) := by
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  have hpos : (0 : ℝ) < (2 : ENNReal).toReal := by rw [h2]; norm_num
  rw [memℓp_gen_iff hpos]
  simp only [h2, Real.rpow_two]

lemma wedge_coord_sq_le (a b c d : ℂ) :
    ‖a * b - c * d‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 * ‖b‖ ^ 2 + ‖c‖ ^ 2 * ‖d‖ ^ 2) := by
  have htri : ‖a * b - c * d‖ ≤ ‖a‖ * ‖b‖ + ‖c‖ * ‖d‖ := by
    simpa only [norm_mul] using norm_sub_le (a * b) (c * d)
  have hsq : ‖a * b - c * d‖ ^ 2 ≤ (‖a‖ * ‖b‖ + ‖c‖ * ‖d‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖a‖ * ‖b‖ - ‖c‖ * ‖d‖)]

lemma summable_pair_prod {a b : ℤ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hsa : Summable a) (hsb : Summable b) :
    Summable (fun q : ℤ × ℤ => a q.1 * b q.2) :=
  Summable.mul_of_nonneg hsa hsb ha hb

lemma wedge_memℓp (u v : H) :
    Memℓp (fun p : PairZ => u p.1.1 * v p.1.2 - u p.1.2 * v p.1.1) 2 := by
  refine memℓp_gen ?_
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  simp only [h2, Real.rpow_two]
  have hu : Summable (fun i : ℤ => ‖(u : ℤ → ℂ) i‖ ^ 2) :=
    (memℓp_two_iff_summable (u : ℤ → ℂ)).mp u.2
  have hv : Summable (fun j : ℤ => ‖(v : ℤ → ℂ) j‖ ^ 2) :=
    (memℓp_two_iff_summable (v : ℤ → ℂ)).mp v.2
  have hp := summable_pair_prod (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) hu hv
  refine summable_of_sum_le (fun _ => sq_nonneg _) (c := 4 * ∑' q : ℤ × ℤ, ‖u q.1‖ ^ 2 * ‖v q.2‖ ^ 2)
    fun s => ?_
  have hpt : ∑ p ∈ s, ‖u p.1.1 * v p.1.2 - u p.1.2 * v p.1.1‖ ^ 2 ≤
      2 * (∑ p ∈ s, ‖u p.1.1‖ ^ 2 * ‖v p.1.2‖ ^ 2) +
        2 * (∑ p ∈ s, ‖u p.1.2‖ ^ 2 * ‖v p.1.1‖ ^ 2) := by
    have hle : ∑ p ∈ s, ‖u p.1.1 * v p.1.2 - u p.1.2 * v p.1.1‖ ^ 2 ≤
        ∑ p ∈ s, 2 * (‖u p.1.1‖ ^ 2 * ‖v p.1.2‖ ^ 2 + ‖u p.1.2‖ ^ 2 * ‖v p.1.1‖ ^ 2) :=
      Finset.sum_le_sum fun p _ => wedge_coord_sq_le _ _ _ _
    rw [← Finset.mul_sum, Finset.sum_add_distrib, mul_add] at hle
    exact hle
  have hs1 : ∑ p ∈ s, ‖u p.1.1‖ ^ 2 * ‖v p.1.2‖ ^ 2 ≤ ∑' q : ℤ × ℤ, ‖u q.1‖ ^ 2 * ‖v q.2‖ ^ 2 := by
    have himg : ∑ p ∈ s, ‖u p.1.1‖ ^ 2 * ‖v p.1.2‖ ^ 2 =
        ∑ q ∈ s.image Subtype.val, ‖u q.1‖ ^ 2 * ‖v q.2‖ ^ 2 :=
      (Finset.sum_image (f := fun q : ℤ × ℤ => ‖u q.1‖ ^ 2 * ‖v q.2‖ ^ 2)
        (g := Subtype.val) fun _ _ _ _ h => Subtype.ext h).symm
    rw [himg]
    exact hp.sum_le_tsum _ fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hs2 : ∑ p ∈ s, ‖u p.1.2‖ ^ 2 * ‖v p.1.1‖ ^ 2 ≤ ∑' q : ℤ × ℤ, ‖u q.1‖ ^ 2 * ‖v q.2‖ ^ 2 := by
    let sw : PairZ → ℤ × ℤ := fun p => (p.1.2, p.1.1)
    have himg : ∑ p ∈ s, ‖u p.1.2‖ ^ 2 * ‖v p.1.1‖ ^ 2 =
        ∑ q ∈ s.image sw, ‖u q.1‖ ^ 2 * ‖v q.2‖ ^ 2 :=
      (Finset.sum_image (f := fun q : ℤ × ℤ => ‖u q.1‖ ^ 2 * ‖v q.2‖ ^ 2)
        (g := sw) fun p₁ _ p₂ _ h =>
        Subtype.ext (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))).symm
    rw [himg]
    exact hp.sum_le_tsum _ fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  linarith

/-- The alternating bilinear exterior-product map `wedge : H →ₗ[ℂ] H →ₗ[ℂ] WSpace`. -/
noncomputable def wedgeMap : H →ₗ[ℂ] H →ₗ[ℂ] WSpace where
  toFun u :=
    { toFun := fun v => ⟨fun p => u p.1.1 * v p.1.2 - u p.1.2 * v p.1.1, wedge_memℓp u v⟩
      map_add' := fun v₁ v₂ => by
        ext p
        exact show u p.1.1 * (v₁ p.1.2 + v₂ p.1.2) - u p.1.2 * (v₁ p.1.1 + v₂ p.1.1) =
          (u p.1.1 * v₁ p.1.2 - u p.1.2 * v₁ p.1.1) + (u p.1.1 * v₂ p.1.2 - u p.1.2 * v₂ p.1.1)
          by ring
      map_smul' := fun c v => by
        ext p
        exact show u p.1.1 * (c * v p.1.2) - u p.1.2 * (c * v p.1.1) =
          c * (u p.1.1 * v p.1.2 - u p.1.2 * v p.1.1) by ring }
  map_add' u₁ u₂ := LinearMap.ext fun v => by
    ext p
    exact show (u₁ p.1.1 + u₂ p.1.1) * v p.1.2 - (u₁ p.1.2 + u₂ p.1.2) * v p.1.1 =
      (u₁ p.1.1 * v p.1.2 - u₁ p.1.2 * v p.1.1) + (u₂ p.1.1 * v p.1.2 - u₂ p.1.2 * v p.1.1)
      by ring
  map_smul' c u := LinearMap.ext fun v => by
    ext p
    exact show (c * u p.1.1) * v p.1.2 - (c * u p.1.2) * v p.1.1 =
      c * (u p.1.1 * v p.1.2 - u p.1.2 * v p.1.1) by ring

lemma wedgeMap_apply (u v : H) (p : PairZ) :
    (wedgeMap u v : WSpace) p = u p.1.1 * v p.1.2 - u p.1.2 * v p.1.1 := rfl

lemma wedgeMap_self (v : H) : wedgeMap v v = 0 := by
  ext p; rw [wedgeMap_apply, lp.coeFn_zero, Pi.zero_apply]; ring

lemma wedgeMap_swap (u v : H) : wedgeMap v u = -wedgeMap u v := by
  ext p; simp only [lp.coeFn_neg, Pi.neg_apply, wedgeMap_apply]; ring

lemma summable_inner_coord (u v : H) :
    Summable (fun i : ℤ => ‖star (u i) * v i‖) := by
  have hu : Summable (fun i : ℤ => ‖u i‖ ^ 2) := (memℓp_two_iff_summable _).mp u.2
  have hv : Summable (fun i : ℤ => ‖v i‖ ^ 2) := (memℓp_two_iff_summable _).mp v.2
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_) (hu.add hv)
  rw [norm_mul, norm_star]
  nlinarith [sq_nonneg (‖u i‖ - ‖v i‖), norm_nonneg (u i), norm_nonneg (v i)]

lemma inner_wedgeMap (u₁ v₁ u₂ v₂ : H) :
    inner ℂ (wedgeMap u₁ v₁) (wedgeMap u₂ v₂) =
      inner ℂ u₁ u₂ * inner ℂ v₁ v₂ - inner ℂ u₁ v₂ * inner ℂ v₁ u₂ := by
  let F : ℤ × ℤ → ℂ := fun q =>
    star (u₁ q.1 * v₁ q.2 - u₁ q.2 * v₁ q.1) * (u₂ q.1 * v₂ q.2 - u₂ q.2 * v₂ q.1)
  have hsuu := summable_inner_coord u₁ u₂
  have hsvv := summable_inner_coord v₁ v₂
  have hsuv := summable_inner_coord u₁ v₂
  have hsvu := summable_inner_coord v₁ u₂
  let t1 : ℤ × ℤ → ℂ := fun q => (star (u₁ q.1) * u₂ q.1) * (star (v₁ q.2) * v₂ q.2)
  let t2 : ℤ × ℤ → ℂ := fun q => (star (u₁ q.1) * v₂ q.1) * (star (v₁ q.2) * u₂ q.2)
  let t3 : ℤ × ℤ → ℂ := fun q => (star (v₁ q.1) * u₂ q.1) * (star (u₁ q.2) * v₂ q.2)
  let t4 : ℤ × ℤ → ℂ := fun q => (star (u₁ q.2) * u₂ q.2) * (star (v₁ q.1) * v₂ q.1)
  have hs1 : Summable t1 := Summable.of_norm <| by
    simpa only [t1, norm_mul] using Summable.mul_of_nonneg hsuu hsvv
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hs2 : Summable t2 := Summable.of_norm <| by
    simpa only [t2, norm_mul] using Summable.mul_of_nonneg hsuv hsvu
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hs3 : Summable t3 := Summable.of_norm <| by
    simpa only [t3, norm_mul] using Summable.mul_of_nonneg hsvu hsuv
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hs4 : Summable t4 := (Equiv.prodComm ℤ ℤ).summable_iff.mpr hs1
  have hFeq : ∀ q : ℤ × ℤ, F q = t1 q - t2 q - t3 q + t4 q := fun q => by
    simp only [F, t1, t2, t3, t4, star_sub, star_mul']; ring
  have hsF : Summable F := by
    rw [show F = fun q => t1 q - t2 q - t3 q + t4 q from funext hFeq]
    exact ((hs1.sub hs2).sub hs3).add hs4
  have hprod_sum : ∀ (a b : ℤ → ℂ),
      Summable (fun i => ‖a i‖) → Summable (fun j => ‖b j‖) →
        (∑' q : ℤ × ℤ, a q.1 * b q.2) = (∑' i : ℤ, a i) * (∑' j : ℤ, b j) := by
    intro a b ha hb
    exact (tsum_mul_tsum_of_summable_norm ha hb).symm
  have hsum1 : ∑' q : ℤ × ℤ, t1 q = inner ℂ u₁ u₂ * inner ℂ v₁ v₂ := by
    rw [hprod_sum _ _ hsuu hsvv, lp.inner_eq_tsum u₁ u₂, lp.inner_eq_tsum v₁ v₂]
    congr 1 <;> refine tsum_congr fun i => ?_ <;> simp [mul_comm]
  have hsum2 : ∑' q : ℤ × ℤ, t2 q = inner ℂ u₁ v₂ * inner ℂ v₁ u₂ := by
    rw [hprod_sum _ _ hsuv hsvu, lp.inner_eq_tsum u₁ v₂, lp.inner_eq_tsum v₁ u₂]
    congr 1 <;> refine tsum_congr fun i => ?_ <;> simp [mul_comm]
  have hsum3 : ∑' q : ℤ × ℤ, t3 q = inner ℂ u₁ v₂ * inner ℂ v₁ u₂ := by
    rw [hprod_sum _ _ hsvu hsuv, mul_comm, lp.inner_eq_tsum u₁ v₂, lp.inner_eq_tsum v₁ u₂]
    congr 1 <;> refine tsum_congr fun i => ?_ <;> simp [mul_comm]
  have hsum4 : ∑' q : ℤ × ℤ, t4 q = inner ℂ u₁ u₂ * inner ℂ v₁ v₂ := by
    have hpc := (Equiv.prodComm ℤ ℤ).tsum_eq t1
    exact hpc.trans hsum1
  have htotal : ∑' q : ℤ × ℤ, F q =
      2 * (inner ℂ u₁ u₂ * inner ℂ v₁ v₂ - inner ℂ u₁ v₂ * inner ℂ v₁ u₂) := by
    simp_rw [hFeq]
    rw [Summable.tsum_add ((hs1.sub hs2).sub hs3) hs4,
      Summable.tsum_sub (hs1.sub hs2) hs3, Summable.tsum_sub hs1 hs2,
      hsum1, hsum2, hsum3, hsum4]
    ring
  have hsplit : ∑' q : ℤ × ℤ, F q =
      (∑' p : { q : ℤ × ℤ // q.1 < q.2 }, F p.1) +
        (∑' p : { q : ℤ × ℤ // ¬ q.1 < q.2 }, F p.1) :=
    (Summable.tsum_subtype_add_tsum_subtype_compl hsF { q : ℤ × ℤ | q.1 < q.2 }).symm
  have hge : (∑' p : { q : ℤ × ℤ // ¬ q.1 < q.2 }, F p.1) =
      ∑' p : PairZ, F p.1 := by
    have hswap : ∀ q : ℤ × ℤ, F q.swap = F q := fun q => by
      simp only [F, Prod.fst_swap, Prod.snd_swap, star_sub]; ring
    let emb : PairZ → { q : ℤ × ℤ // ¬ q.1 < q.2 } := fun p =>
      ⟨p.1.swap, not_lt.mpr p.2.le⟩
    have hinj : Function.Injective emb := fun p₁ p₂ h => by
      apply Subtype.ext
      have := congrArg Subtype.val h
      exact Prod.swap_injective this
    have hvan : ∀ r : { q : ℤ × ℤ // ¬ q.1 < q.2 }, r ∉ Set.range emb → F r.1 = 0 := by
      intro r hr
      have heq : r.1.1 = r.1.2 := by
        rcases lt_or_eq_of_le (not_lt.mp r.2) with hlt | heq
        · exfalso; exact hr ⟨⟨r.1.swap, hlt⟩, Subtype.ext (Prod.swap_swap r.1)⟩
        · exact heq.symm
      simp [F, heq]
    rw [← Function.Injective.tsum_eq hinj (Function.support_subset_iff'.mpr fun r hr => hvan r hr)]
    exact tsum_congr fun p => hswap p.1
  have hlhs : inner ℂ (wedgeMap u₁ v₁) (wedgeMap u₂ v₂) = ∑' p : PairZ, F p.1 := by
    rw [lp.inner_eq_tsum]
    refine tsum_congr fun p => ?_
    change inner ℂ (u₁ p.1.1 * v₁ p.1.2 - u₁ p.1.2 * v₁ p.1.1)
      (u₂ p.1.1 * v₂ p.1.2 - u₂ p.1.2 * v₂ p.1.1) = F p.1
    simp [F, mul_comm]
  rw [hsplit, hge, ← hlhs, ← two_mul] at htotal
  exact mul_left_cancel₀ two_ne_zero htotal

lemma norm_wedgeMap_le (u v : H) : ‖wedgeMap u v‖ ≤ ‖u‖ * ‖v‖ := by
  have hsq : ‖wedgeMap u v‖ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    have hin := congrArg Complex.re (inner_wedgeMap u v u v)
    rw [inner_self_eq_norm_sq_to_K] at hin
    have hu : inner ℂ u u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by simp [inner_self_eq_norm_sq_to_K]
    have hv : inner ℂ v v = ((‖v‖ ^ 2 : ℝ) : ℂ) := by simp [inner_self_eq_norm_sq_to_K]
    have huv : inner ℂ v u = star (inner ℂ u v) := by simp
    rw [hu, hv, huv, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at hin
    have hre : (‖wedgeMap u v‖ ^ 2 : ℝ) = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ‖inner ℂ u v‖ ^ 2 := by
      norm_cast at hin
    nlinarith [sq_nonneg ‖inner ℂ u v‖]
  nlinarith [norm_nonneg (wedgeMap u v), mul_nonneg (norm_nonneg u) (norm_nonneg v)]

lemma continuous_wedgeMap_right (u : H) : Continuous fun v : H => wedgeMap u v :=
  continuous_of_linear_of_bound (map_add (wedgeMap u)) (map_smul (wedgeMap u))
    (norm_wedgeMap_le u)

lemma continuous_wedgeMap_left (v : H) : Continuous fun u : H => wedgeMap u v :=
  continuous_of_linear_of_bound
    (fun u₁ u₂ => by rw [map_add, LinearMap.add_apply])
    (fun c u => by rw [map_smul, LinearMap.smul_apply])
    (fun u => by rw [mul_comm]; exact norm_wedgeMap_le u v)

lemma wedgeMap_eBasis_lt {i j : ℤ} (hij : i < j) :
    wedgeMap (eBasis i) (eBasis j) = lp.single 2 ⟨(i, j), hij⟩ 1 := by
  ext p
  rcases p with ⟨⟨a, b⟩, hab⟩
  rw [wedgeMap_apply]
  simp only [eBasis, lp.single_apply, Pi.single_apply, Subtype.mk.injEq, Prod.mk.injEq]
  by_cases h1 : a = i ∧ b = j
  · rcases h1 with ⟨rfl, rfl⟩
    have hbi : b ≠ a := ne_of_gt hab
    simp [hbi]
  · have h2 : ¬ (b = i ∧ a = j) := by rintro ⟨rfl, rfl⟩; omega
    rw [if_neg h1]
    by_cases hai : a = i
    · have hbj : b ≠ j := fun h => h1 ⟨hai, h⟩
      by_cases hbi : b = i
      · subst hai; subst hbi; omega
      · simp [hai, hbj, hbi]
    · by_cases hbi : b = i
      · have haj : a ≠ j := fun h => h2 ⟨hbi, h⟩
        simp [hai, hbi, haj]
      · simp [hai, hbi]

lemma dense_span_wedge :
    Dense ((Submodule.span ℂ { w : WSpace | ∃ u v : H, w = wedgeMap u v }) : Set WSpace) := by
  have hle : Submodule.span ℂ (Set.range fun p : PairZ => (lp.single 2 p 1 : WSpace)) ≤
      Submodule.span ℂ { w : WSpace | ∃ u v : H, w = wedgeMap u v } := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨⟨i, j⟩, hij⟩, rfl⟩
    exact Submodule.subset_span ⟨eBasis i, eBasis j, (wedgeMap_eBasis_lt hij).symm⟩
  intro x
  exact closure_mono hle (dense_span_single x)

lemma orthonormal_wedge_act (g : SLR 2) :
    Orthonormal ℂ (fun p : PairZ =>
      wedgeMap (prinRep.act g (eBasis p.1.1)) (prinRep.act g (eBasis p.1.2))) := by
  rw [orthonormal_iff_ite]
  rintro ⟨⟨i₁, j₁⟩, h₁⟩ ⟨⟨i₂, j₂⟩, h₂⟩
  dsimp only
  change inner ℂ (wedgeMap (prinEquiv g (eBasis i₁)) (prinEquiv g (eBasis j₁)))
    (wedgeMap (prinEquiv g (eBasis i₂)) (prinEquiv g (eBasis j₂))) = _
  rw [inner_wedgeMap, (prinEquiv g).inner_map_map, (prinEquiv g).inner_map_map,
    (prinEquiv g).inner_map_map, (prinEquiv g).inner_map_map]
  simp only [inner_eBasis, Subtype.mk.injEq, Prod.mk.injEq]
  by_cases hi : i₁ = i₂
  · subst hi
    by_cases hj : j₁ = j₂
    · subst hj
      have hne : i₁ ≠ j₁ := ne_of_lt h₁
      simp [hne]
    · have hne : i₁ ≠ j₂ := ne_of_lt h₂
      simp [hj, hne]
  · by_cases hi2 : i₁ = j₂
    · subst hi2
      have hne : j₁ ≠ i₂ := by omega
      simp [hi, hne]
    · simp [hi, hi2]

noncomputable def extLinIso (g : SLR 2) : WSpace →ₗᵢ[ℂ] WSpace :=
  liftOrthonormal
    (fun p : PairZ => wedgeMap (prinRep.act g (eBasis p.1.1)) (prinRep.act g (eBasis p.1.2)))
    (orthonormal_wedge_act g)

lemma extLinIso_wedge (g : SLR 2) (u v : H) :
    extLinIso g (wedgeMap u v) = wedgeMap (prinEquiv g u) (prinEquiv g v) := by
  have hbasis : ∀ i j : ℤ,
      extLinIso g (wedgeMap (eBasis i) (eBasis j)) =
        wedgeMap (prinEquiv g (eBasis i)) (prinEquiv g (eBasis j)) := fun i j => by
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [wedgeMap_eBasis_lt hij]
      exact liftOrthonormal_single
        (fun p : PairZ => wedgeMap (prinRep.act g (eBasis p.1.1)) (prinRep.act g (eBasis p.1.2)))
        (orthonormal_wedge_act g) (⟨(i, j), hij⟩ : PairZ)
    · rw [wedgeMap_self, wedgeMap_self, map_zero]
    · rw [wedgeMap_swap (eBasis j) (eBasis i), map_neg, wedgeMap_eBasis_lt hji]
      have hl : extLinIso g (lp.single 2 (⟨(j, i), hji⟩ : PairZ) 1) =
          wedgeMap (prinEquiv g (eBasis j)) (prinEquiv g (eBasis i)) :=
        liftOrthonormal_single _ (orthonormal_wedge_act g) (⟨(j, i), hji⟩ : PairZ)
      rw [hl, wedgeMap_swap (prinEquiv g (eBasis i)) (prinEquiv g (eBasis j)), neg_neg]
  have hspan : ∀ x ∈ Submodule.span ℂ (Set.range fun i : ℤ => (lp.single 2 i 1 : H)),
      ∀ y ∈ Submodule.span ℂ (Set.range fun j : ℤ => (lp.single 2 j 1 : H)),
        extLinIso g (wedgeMap x y) = wedgeMap (prinEquiv g x) (prinEquiv g y) :=
    fun x hx => by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨i, rfl⟩ y hy
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨j, rfl⟩; exact hbasis i j
        · change extLinIso g (wedgeMap (eBasis i) 0) = wedgeMap (prinEquiv g (eBasis i)) (prinEquiv g 0)
          simp only [map_zero]
        · intro a b _ _ ha hb
          change extLinIso g (wedgeMap (eBasis i) (a + b)) =
            wedgeMap (prinEquiv g (eBasis i)) (prinEquiv g (a + b))
          rw [map_add, map_add, map_add, map_add]; exact congrArg₂ (· + ·) ha hb
        · intro c a _ ha
          change extLinIso g (wedgeMap (eBasis i) (c • a)) =
            wedgeMap (prinEquiv g (eBasis i)) (prinEquiv g (c • a))
          rw [map_smul, map_smul, map_smul, map_smul]; exact congrArg (c • ·) ha
      · intro y _
        change extLinIso g (wedgeMap 0 y) = wedgeMap (prinEquiv g 0) (prinEquiv g y)
        simp only [map_zero, LinearMap.zero_apply]
      · intro a b _ _ ha hb y hy
        change extLinIso g (wedgeMap (a + b) y) = wedgeMap (prinEquiv g (a + b)) (prinEquiv g y)
        rw [map_add, LinearMap.add_apply, map_add, map_add, map_add, LinearMap.add_apply]
        exact congrArg₂ (· + ·) (ha y hy) (hb y hy)
      · intro c a _ ha y hy
        change extLinIso g (wedgeMap (c • a) y) = wedgeMap (prinEquiv g (c • a)) (prinEquiv g y)
        rw [map_smul, LinearMap.smul_apply, map_smul, map_smul, map_smul, LinearMap.smul_apply]
        exact congrArg (c • ·) (ha y hy)
  have hstep : ∀ x ∈ Submodule.span ℂ (Set.range fun i : ℤ => (lp.single 2 i 1 : H)),
      extLinIso g (wedgeMap x v) = wedgeMap (prinEquiv g x) (prinEquiv g v) := fun x hx =>
    congrFun (denseEqualizer dense_span_single
      ((extLinIso g).continuous.comp (continuous_wedgeMap_right x))
      ((continuous_wedgeMap_right (prinEquiv g x)).comp (prinEquiv g).continuous)
      (funext fun y => hspan x hx y.1 y.2)) v
  exact congrFun (denseEqualizer dense_span_single
    ((extLinIso g).continuous.comp (continuous_wedgeMap_left v))
    ((continuous_wedgeMap_left (prinEquiv g v)).comp (prinEquiv g).continuous)
    (funext fun x => hstep x.1 x.2)) u

lemma extLinIso_one : (extLinIso 1 : WSpace → WSpace) = id := by
  refine denseEqualizer dense_span_single (extLinIso 1).continuous continuous_id (funext ?_)
  rintro ⟨w, hw⟩
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨⟨⟨i, j⟩, hij⟩, rfl⟩
    dsimp
    have h1 : ∀ v : H, prinEquiv 1 v = v := congrFun prinLinIso_one
    rw [← wedgeMap_eBasis_lt hij, extLinIso_wedge, h1, h1]
  · simp
  · intro a b _ _ ha hb; simp [map_add, ha, hb]
  · intro c a _ ha; simp [map_smul, ha]

lemma extLinIso_mul (g₁ g₂ : SLR 2) :
    (extLinIso (g₁ * g₂) : WSpace → WSpace) = extLinIso g₁ ∘ extLinIso g₂ := by
  refine denseEqualizer dense_span_single (extLinIso (g₁ * g₂)).continuous
    ((extLinIso g₁).continuous.comp (extLinIso g₂).continuous) (funext ?_)
  rintro ⟨w, hw⟩
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨⟨⟨i, j⟩, hij⟩, rfl⟩
    dsimp
    have h1 := extLinIso_wedge (g₁ * g₂) (eBasis i) (eBasis j)
    have h2 := extLinIso_wedge g₂ (eBasis i) (eBasis j)
    have h3 := extLinIso_wedge g₁ (prinEquiv g₂ (eBasis i)) (prinEquiv g₂ (eBasis j))
    rw [← wedgeMap_eBasis_lt hij, h1, h2, h3]
    have hm : ∀ v : H, prinEquiv (g₁ * g₂) v = prinEquiv g₁ (prinEquiv g₂ v) :=
      congrFun (prinLinIso_mul g₁ g₂)
    rw [hm, hm]
  · simp
  · intro a b _ _ ha hb; simp [map_add, ha, hb]
  · intro c a _ ha; simp [map_smul, ha]

noncomputable def extEquiv (g : SLR 2) : WSpace ≃ₗᵢ[ℂ] WSpace :=
  LinearIsometryEquiv.ofLinearIsometry (extLinIso g) (extLinIso g⁻¹)
    (LinearMap.ext fun x => by
      have := congrFun (extLinIso_mul g g⁻¹) x
      rw [mul_inv_cancel, extLinIso_one] at this; exact this.symm)
    (LinearMap.ext fun x => by
      have := congrFun (extLinIso_mul g⁻¹ g) x
      rw [inv_mul_cancel, extLinIso_one] at this; exact this.symm)

lemma continuous_wedge_pair : Continuous fun q : H × H => wedgeMap q.1 q.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨u₀, v₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  let M : ℝ := ‖u₀‖ + ‖v₀‖ + 2
  have hM : 0 < M := by positivity
  let δ : ℝ := min 1 (ε / M)
  have hδ : 0 < δ := lt_min one_pos (div_pos hε hM)
  refine ⟨δ, hδ, fun ⟨u, v⟩ hdist => ?_⟩
  have hu : ‖u - u₀‖ < δ := lt_of_le_of_lt (le_max_left _ _) (by simpa [Prod.dist_eq, dist_eq_norm] using hdist)
  have hv : ‖v - v₀‖ < δ := lt_of_le_of_lt (le_max_right _ _) (by simpa [Prod.dist_eq, dist_eq_norm] using hdist)
  have hu1 : ‖u - u₀‖ ≤ 1 := hu.le.trans (min_le_left _ _)
  have hsplit : wedgeMap u v - wedgeMap u₀ v₀ =
      wedgeMap (u - u₀) (v - v₀) + wedgeMap (u - u₀) v₀ + wedgeMap u₀ (v - v₀) := by
    simp only [map_sub, LinearMap.sub_apply]
    abel
  rw [dist_eq_norm, hsplit]
  have htri : ‖wedgeMap (u - u₀) (v - v₀) + wedgeMap (u - u₀) v₀ + wedgeMap u₀ (v - v₀)‖ ≤
      ‖u - u₀‖ * ‖v - v₀‖ + ‖u - u₀‖ * ‖v₀‖ + ‖u₀‖ * ‖v - v₀‖ := by
    calc ‖wedgeMap (u - u₀) (v - v₀) + wedgeMap (u - u₀) v₀ + wedgeMap u₀ (v - v₀)‖
        ≤ ‖wedgeMap (u - u₀) (v - v₀)‖ + ‖wedgeMap (u - u₀) v₀‖ + ‖wedgeMap u₀ (v - v₀)‖ :=
          norm_add₃_le
      _ ≤ ‖u - u₀‖ * ‖v - v₀‖ + ‖u - u₀‖ * ‖v₀‖ + ‖u₀‖ * ‖v - v₀‖ :=
          add_le_add (add_le_add (norm_wedgeMap_le _ _) (norm_wedgeMap_le _ _))
            (norm_wedgeMap_le _ _)
  have hδM : δ * M ≤ ε := by
    calc δ * M ≤ (ε / M) * M := mul_le_mul_of_nonneg_right (min_le_right _ _) hM.le
      _ = ε := div_mul_cancel₀ ε (ne_of_gt hM)
  have hstrict : ‖u - u₀‖ * ‖v - v₀‖ + ‖u - u₀‖ * ‖v₀‖ + ‖u₀‖ * ‖v - v₀‖ < δ * M := by
    have h1 : ‖u - u₀‖ * ‖v - v₀‖ ≤ 1 * δ :=
      mul_le_mul hu1 hv.le (norm_nonneg _) zero_le_one
    have h2 : ‖u - u₀‖ * ‖v₀‖ ≤ δ * ‖v₀‖ :=
      mul_le_mul_of_nonneg_right hu.le (norm_nonneg v₀)
    have h3 : ‖u₀‖ * ‖v - v₀‖ ≤ ‖u₀‖ * δ :=
      mul_le_mul_of_nonneg_left hv.le (norm_nonneg u₀)
    simp only [M]; linarith
  exact lt_of_le_of_lt htri (lt_of_lt_of_le hstrict hδM)

lemma continuous_ext_basis (p : PairZ) :
    Continuous fun g : SLR 2 => extLinIso g (lp.single 2 p 1) := by
  have heq : (fun g : SLR 2 => extLinIso g (lp.single 2 p 1)) =
      fun g : SLR 2 => wedgeMap (prinRep.act g (eBasis p.1.1)) (prinRep.act g (eBasis p.1.2)) :=
    funext fun g => liftOrthonormal_single _ _ p
  rw [heq]
  exact continuous_wedge_pair.comp
    ((prinRep.continuous_act (eBasis p.1.1)).prodMk (prinRep.continuous_act (eBasis p.1.2)))

/-- The `SL(2, ℝ)`-equivariant Hilbert exterior square `prinRep ∧ prinRep`. -/
noncomputable def extRep : HilbertUnitaryRep (SLR 2) where
  Carrier := WSpace
  act :=
    { toFun := extEquiv
      map_one' := LinearIsometryEquiv.ext fun x => congrFun extLinIso_one x
      map_mul' := fun g₁ g₂ => LinearIsometryEquiv.ext fun x => congrFun (extLinIso_mul g₁ g₂) x }
  continuous_act := continuous_rep_of_basis extLinIso continuous_ext_basis

theorem isHilbertExteriorSquare_extRep : IsHilbertExteriorSquare prinRep extRep :=
  ⟨wedgeMap, wedgeMap_self, inner_wedgeMap, dense_span_wedge, extLinIso_wedge⟩

/-- The trivial one-dimensional continuous irreducible representation of `SO(2)`. -/
noncomputable def trivSOR2 : FiniteDimIrredRep (SOR 2) ℂ where
  act :=
    { toFun := fun _ => LinearMap.id
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  continuous_act _ := continuous_const
  nontrivial := inferInstance
  irreducible W _ := by
    by_cases h : W = ⊥
    · exact Or.inl h
    · refine Or.inr ?_
      obtain ⟨z, hzW, hz0⟩ : ∃ z ∈ W, z ≠ 0 := by
        by_contra hall; push Not at hall
        exact h (eq_bot_iff.mpr fun x hx => hall x hx)
      rw [eq_top_iff]
      intro w _
      have hmul : (w * z⁻¹) • z = w := by change w * z⁻¹ * z = w; exact inv_mul_cancel_right₀ hz0 w
      rw [← hmul]; exact W.smul_mem (w * z⁻¹) hzW

lemma oppPair_lt (n : ℕ) : -((n : ℤ) + 1) < (n : ℤ) + 1 := by omega

/-- `SO(2)`-invariant orthonormal vectors `e_{-(n+1)} ∧ e_{n+1}` in `extRep` (`n : ℕ`). -/
noncomputable def invPair (n : ℕ) : PairZ := ⟨(-((n : ℤ) + 1), (n : ℤ) + 1), oppPair_lt n⟩

noncomputable def invIntertwiner (n : ℕ) : intertwiningSpace trivSOR2 extRep :=
  ⟨{ toFun := fun c : ℂ => c • (lp.single 2 (invPair n) 1 : WSpace)
     map_add' := fun a b => add_smul a b _
     map_smul' := fun a b => mul_smul a b _ },
   fun k c => by
     obtain ⟨θ, hθ⟩ := sor2_eq_rot k
     change c • (lp.single 2 (invPair n) 1 : WSpace) =
       extLinIso k.1 (c • (lp.single 2 (invPair n) 1 : WSpace))
     rw [map_smul, hθ]
     congr 1
     let m : ℤ := (n : ℤ) + 1
     change lp.single 2 ⟨(-m, m), oppPair_lt n⟩ 1 =
       extLinIso (rot θ) (lp.single 2 ⟨(-m, m), oppPair_lt n⟩ 1)
     have hr1 : prinEquiv (rot θ) (eBasis (-m)) =
         Complex.exp (2 * ((-m : ℤ) : ℂ) * (θ : ℂ) * I) • eBasis (-m) :=
       prinRep_rot_eBasis θ (-m)
     have hr2 : prinEquiv (rot θ) (eBasis m) =
         Complex.exp (2 * (m : ℂ) * (θ : ℂ) * I) • eBasis m :=
       prinRep_rot_eBasis θ m
     rw [← wedgeMap_eBasis_lt (oppPair_lt n), extLinIso_wedge]
     change wedgeMap (eBasis (-m)) (eBasis m) =
       wedgeMap (prinEquiv (rot θ) (eBasis (-m))) (prinEquiv (rot θ) (eBasis m))
     rw [hr1, hr2, map_smul, map_smul, LinearMap.smul_apply, smul_smul]
     have hexp : Complex.exp (2 * (m : ℂ) * (θ : ℂ) * I) *
         Complex.exp (2 * ((-m : ℤ) : ℂ) * (θ : ℂ) * I) = 1 := by
       rw [← Complex.exp_add, Int.cast_neg]
       have h0 : 2 * (m : ℂ) * (θ : ℂ) * I + 2 * -(m : ℂ) * (θ : ℂ) * I = 0 := by ring
       rw [h0, Complex.exp_zero]
     rw [hexp, one_smul]⟩

theorem not_isAdmissible_extRep : ¬ IsAdmissible extRep := by
  intro hadm
  have : Module.Finite ℂ (intertwiningSpace trivSOR2 extRep) := hadm ℂ trivSOR2
  have hli : LinearIndependent ℂ invIntertwiner := by
    rw [linearIndependent_iff']
    intro s coeff hsum j hjs
    let wAt : intertwiningSpace trivSOR2 extRep → ℂ := fun T =>
      (show WSpace from T.1 (1 : ℂ)) (invPair j)
    have heval : wAt (∑ i ∈ s, coeff i • invIntertwiner i) = 0 := by
      rw [hsum]; rfl
    have hsum_apply :
        wAt (∑ i ∈ s, coeff i • invIntertwiner i) =
          ∑ i ∈ s, coeff i *
            ((lp.single 2 (invPair i) (1 : ℂ) : WSpace) (invPair j)) := by
      clear hsum hjs heval
      induction s using Finset.cons_induction with
      | empty => rfl
      | cons a t hat ih =>
        rw [Finset.sum_cons, Finset.sum_cons, ← ih]
        have hadd : ∀ U V : intertwiningSpace trivSOR2 extRep, wAt (U + V) = wAt U + wAt V :=
          fun _ _ => rfl
        have hsm : ∀ (c : ℂ) (i : ℕ), wAt (c • invIntertwiner i) =
            c * ((lp.single 2 (invPair i) (1 : ℂ) : WSpace) (invPair j)) := fun c i => by
          change c * ((1 : ℂ) * ((lp.single 2 (invPair i) (1 : ℂ) : WSpace) (invPair j))) = _
          rw [one_mul]
        rw [hadd, hsm]
    rw [hsum_apply] at heval
    have hpair : ∀ i : ℕ,
        ((lp.single 2 (invPair i) (1 : ℂ) : WSpace) (invPair j)) =
          if i = j then 1 else 0 := fun i => by
      simp only [lp.single_apply, Pi.single_apply]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : invPair j ≠ invPair i := by
          intro h
          have := congrArg (fun p : PairZ => p.1.2) h
          simp only [invPair] at this
          omega
        simp [hij, hne]
    simp_rw [hpair, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', if_pos hjs] at heval
    exact heval
  exact Infinite.not_finite hli.finite

end OMA.P_mo_160072

/-- Affirmative solution to MathOverflow 160072: for `n = 2`, the spherical unitary principal
series representation of `SL(2, ℝ)` is topologically irreducible and `SO(2)`-admissible, whereas
its Hilbert exterior square has infinite-dimensional `SO(2)`-invariant subspace and is therefore
not admissible. -/
theorem OMA.solution : type_of% @OMA.S_mo_160072.main :=
  ⟨2, le_rfl, OMA.P_mo_160072.prinRep, OMA.P_mo_160072.extRep, OMA.P_mo_160072.isIrred_prinRep,
    OMA.P_mo_160072.isAdmissible_prinRep, OMA.P_mo_160072.isHilbertExteriorSquare_extRep,
    OMA.P_mo_160072.not_isAdmissible_extRep⟩
