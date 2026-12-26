import OMAStatements.S_mo_211477

/-!
# Quarter pinching from constant holomorphic sectional curvature

Source: https://mathoverflow.net/questions/211477
Credit: @Kay0k1

Pointwise curvature algebra behind comparison theorems for complex space forms. On a
real inner product space with an orthogonal complex structure J, curv is the curvature
tensor of constant holomorphic sectional curvature c. Main states that for c nonnegative
every sectional curvature lies in the interval from c/4 to c and holomorphic planes attain
c. Scope: linear algebra of the model tensor at one point only; no Toponogov triangle
comparison on manifolds is formalized and the reference request itself is not answered.
-/

open OMA.S_mo_211477
open scoped RealInnerProductSpace InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_211477.main := by
  intro V _ _ J hJ hI c hc
  have hskew : ∀ x y, ⟪J x, y⟫_ℝ = -⟪x, J y⟫_ℝ := by
    intro x y
    have := hI (J x) y
    rw [hJ, inner_neg_left] at this
    linarith
  have hself : ∀ y, ⟪J y, y⟫_ℝ = 0 := by
    intro y
    have := hskew y y
    rw [real_inner_comm (J y) y] at this
    linarith
  have hn : ∀ x, ‖J x‖ = ‖x‖ := by
    intro x
    have := hI x x
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this
  have key : ∀ x y, ⟪curv J c x y y, x⟫_ℝ =
      c / 4 * (‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫_ℝ ^ 2 + 3 * ⟪J x, y⟫_ℝ ^ 2) := by
    intro x y
    have e1 : ⟪J y, x⟫_ℝ = -⟪J x, y⟫_ℝ := by rw [hskew y x, real_inner_comm (J x) y]
    have e2 : ⟪y, x⟫_ℝ = ⟪x, y⟫_ℝ := real_inner_comm _ _
    unfold curv
    simp only [inner_smul_left, inner_sub_left, inner_add_left, RCLike.conj_to_real]
    simp only [e1, e2, hself, real_inner_self_eq_norm_sq]
    ring
  constructor
  · intro x y hx hy hxy
    have ht : |⟪J x, y⟫_ℝ| ≤ 1 := by
      have := abs_real_inner_le_norm (J x) y
      rwa [hn, hx, hy, mul_one] at this
    have ht2 : ⟪J x, y⟫_ℝ ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr ht
    rw [key, hx, hy, hxy]
    constructor
    · nlinarith [mul_nonneg hc (sq_nonneg ⟪J x, y⟫_ℝ)]
    · nlinarith [mul_nonneg hc (sub_nonneg.mpr ht2)]
  · intro x hx
    rw [key, hn x, hx, hI, real_inner_comm (J x) x, hself, real_inner_self_eq_norm_sq, hx]
    ring
