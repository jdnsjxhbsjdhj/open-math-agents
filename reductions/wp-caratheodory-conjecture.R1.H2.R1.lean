import OMAReductions.R_wp_caratheodory_conjecture_R1

/-!
# Carathéodory conjecture, asymmetric case: rotational symmetry and the analytic split

This reduction of `R1.H2` (origin-asymmetric convex bodies) proves the rotationally
symmetric case and splits the rest into the real-analytic case and the general case.

1. **Chart compatibility (`compat`, `tangent`).** Two graph charts `(Φ₁, h₁)`, `(Φ₂, h₂)` of the
   same surface at the same point satisfy `h₁ (π (Φ₁⁻¹ Φ₂ (x, h₂ x))) = (Φ₁⁻¹ Φ₂ (x, h₂ x))₂`
   near `0`. Differentiating at `0` shows that `Φ₁⁻¹ Φ₂` preserves the horizontal plane, so the
   tangent plane does not depend on the chart.
2. **Chart transport (`transport`).** If an affine isometry `x ↦ c + R (x - c)` preserves the
   surface and fixes `p`, then `(R ∘ Φ, h)` is again a graph chart at `p`.
3. **Fixed points of rotations are umbilical (`umbilic_of_rot`).** With `M = Φ⁻¹ R Φ`,
   chart compatibility makes `M` block diagonal, `diag(A, ±1)`. A nonzero fixed vector together
   with `R ∘ R ≠ id` forces `M = diag(rot θ, 1)` with `sin θ ≠ 0` (`alg_rot`). Then
   `h ∘ A = h` near `0`, so the Hessian `B` satisfies `B (A u) (A v) = B u v`. Being symmetric, it
   must be a multiple of the inner product (`alg_hess`).
4. **Rotationally symmetric bodies (`rotational`).** If `K` is invariant under a rotation of
   order at least three (`R a = a`, `a ≠ 0`, `R ∘ R ≠ id`) about an axis through an interior
   point `c`, the two points where the axis meets `frontier K` are distinct umbilical points.
   This holds unconditionally.
5. **Split of the remaining asymmetric bodies:**
   - `H1`: the boundary is covered by real-analytic graph charts (Hamburger's theorem).
   - `H2`: the general `C²` case without such a symmetry or analytic charts.
-/

namespace OMA.R_wp_caratheodory_conjecture_R1_H2_R1

open OMA.S_wp_caratheodory_conjecture
open scoped InnerProductSpace

/-- The inclusion of the coordinate plane `ℝ² → ℝ³`, `x ↦ (x₀, x₁, 0)`. -/
private noncomputable def incl : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
    (EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))

/-- The projection `ℝ³ → ℝ²`, `w ↦ (w₀, w₁)`. -/
private noncomputable def prj : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj (0 : Fin 3)).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
    (EuclideanSpace.proj (1 : Fin 3)).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

private lemma incl_apply (x : EuclideanSpace ℝ (Fin 2)) :
    incl x = x 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      x 1 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
  simp [incl]

private lemma chartPoint_eq (p : EuclideanSpace ℝ (Fin 3))
    (Φ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    chartPoint p Φ h x = p + Φ (incl x + h x • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
  rw [chartPoint, incl_apply]

private lemma prj_incl_add (y : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    prj (incl y + z • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = y := by
  ext i
  fin_cases i <;> simp [prj, incl]

private lemma coord2_incl_add (y : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    (incl y + z • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2 = z := by
  simp [incl]

/-- Two graph charts of the same surface at the same point are related near `0`. -/
private lemma compat {S : Set (EuclideanSpace ℝ (Fin 3))} {p : EuclideanSpace ℝ (Fin 3)}
    {Φ₁ Φ₂ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)}
    {h₁ h₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (H₁ : GraphChart S p Φ₁ h₁) (H₂ : GraphChart S p Φ₂ h₂) :
    ∀ᶠ x in nhds (0 : EuclideanSpace ℝ (Fin 2)),
      h₁ (prj (Φ₁.symm (Φ₂ (incl x + h₂ x • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))))) =
        (Φ₁.symm (Φ₂ (incl x + h₂ x • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))) 2 := by
  obtain ⟨-, -, -, U₁, V₁, -, -, hV₁, hpV₁, hS₁⟩ := H₁
  obtain ⟨hc₂, h₂0, -, U₂, V₂, hU₂, h0U₂, -, -, hS₂⟩ := H₂
  have hh₂ : Continuous h₂ := hc₂.continuous
  have hcont : Continuous (chartPoint p Φ₂ h₂) := by
    unfold chartPoint
    fun_prop
  have h0 : chartPoint p Φ₂ h₂ 0 = p := by simp [chartPoint, h₂0]
  have hV : ∀ᶠ x in nhds (0 : EuclideanSpace ℝ (Fin 2)), chartPoint p Φ₂ h₂ x ∈ V₁ :=
    hcont.continuousAt.preimage_mem_nhds (by rw [h0]; exact hV₁.mem_nhds hpV₁)
  filter_upwards [hV, hU₂.mem_nhds h0U₂] with x hxV hxU
  have hxS : chartPoint p Φ₂ h₂ x ∈ S := by
    have hmem : chartPoint p Φ₂ h₂ x ∈ S ∩ V₂ := by rw [hS₂]; exact ⟨x, hxU, rfl⟩
    exact hmem.1
  have hmem : chartPoint p Φ₂ h₂ x ∈ S ∩ V₁ := ⟨hxS, hxV⟩
  rw [hS₁] at hmem
  obtain ⟨y, -, hy⟩ := hmem
  rw [chartPoint_eq, chartPoint_eq] at hy
  have hW : Φ₁.symm (Φ₂ (incl x + h₂ x • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) =
      incl y + h₁ y • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    rw [← add_left_cancel hy]
    simp
  rw [hW, prj_incl_add, coord2_incl_add]

/-- Two graph charts at the same point have the same tangent plane. -/
private lemma tangent {S : Set (EuclideanSpace ℝ (Fin 3))} {p : EuclideanSpace ℝ (Fin 3)}
    {Φ₁ Φ₂ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)}
    {h₁ h₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (H₁ : GraphChart S p Φ₁ h₁) (H₂ : GraphChart S p Φ₂ h₂) (u : EuclideanSpace ℝ (Fin 2)) :
    (Φ₁.symm (Φ₂ (incl u))) 2 = 0 := by
  have hc := compat H₁ H₂
  obtain ⟨hc₁, -, hd₁, -⟩ := H₁
  obtain ⟨hc₂, h₂0, hd₂, -⟩ := H₂
  let M : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (Φ₁.symm.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
      (Φ₂.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
  have hM : ∀ w, M w = Φ₁.symm (Φ₂ w) := fun w => rfl
  have h2d : HasFDerivAt h₂ (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
    rw [← hd₂]
    exact ((hc₂.differentiable (by norm_num)) 0).hasFDerivAt
  have hG : HasFDerivAt (fun x => incl x + h₂ x • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      incl 0 := by
    refine (incl.hasFDerivAt.add
      (h2d.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))).congr_fderiv ?_
    simp
  have hF : HasFDerivAt
      (fun x => Φ₁.symm (Φ₂ (incl x + h₂ x • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))))
      (M.comp incl) 0 := M.hasFDerivAt.comp 0 hG
  have hF0 : prj (Φ₁.symm (Φ₂ (incl 0 + h₂ 0 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))) = 0 := by
    simp [h₂0]
  have h1d : HasFDerivAt h₁ (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (prj (Φ₁.symm (Φ₂ (incl 0 + h₂ 0 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))))) := by
    rw [hF0, ← hd₁]
    exact ((hc₁.differentiable (by norm_num)) 0).hasFDerivAt
  have hL := h1d.comp (0 : EuclideanSpace ℝ (Fin 2)) (prj.hasFDerivAt.comp 0 hF)
  have hR : HasFDerivAt
      (fun x => (Φ₁.symm (Φ₂ (incl x + h₂ x • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))) 2)
      ((EuclideanSpace.proj (2 : Fin 3)).comp (M.comp incl)) 0 := by
    have := (EuclideanSpace.proj (2 : Fin 3)).hasFDerivAt.comp (0 : EuclideanSpace ℝ (Fin 2)) hF
    exact this
  have hL' : HasFDerivAt
      (fun x => (Φ₁.symm (Φ₂ (incl x + h₂ x • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))) 2)
      (((0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp prj).comp (M.comp incl)) 0 :=
    hL.congr_of_eventuallyEq (hc.mono fun x hx => hx.symm)
  have huniq := hR.unique hL'
  have := congrArg (fun L => L u) huniq
  simpa [hM] using this

private lemma apply_coord (M : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (w : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (M w) i = w 0 * (M (EuclideanSpace.single 0 1)) i + w 1 * (M (EuclideanSpace.single 1 1)) i
      + w 2 * (M (EuclideanSpace.single 2 1)) i := by
  have hw : w = w 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      w 1 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      w 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    ext j
    fin_cases j <;> simp
  conv_lhs => rw [hw]
  simp only [map_add, map_smul]
  simp

private lemma inner3 (v w : EuclideanSpace ℝ (Fin 3)) :
    ⟪v, w⟫_ℝ = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  ring

private lemma inner2 (v w : EuclideanSpace ℝ (Fin 2)) :
    ⟪v, w⟫_ℝ = v 0 * w 0 + v 1 * w 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  ring

private lemma coord_symm (M : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (i j : Fin 3) :
    (M (EuclideanSpace.single j 1)) i = (M.symm (EuclideanSpace.single i 1)) j := by
  have := M.inner_map_eq_flip (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
  simpa [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] using this

/-- An orthogonal `3 × 3` block matrix `diag(A, m₂₂)` with a nonzero fixed vector that is not
an involution is a rotation `diag(rot θ, 1)` with `sin θ ≠ 0`. -/
private lemma alg_rot (m00 m01 m10 m11 m22 b0 b1 b2 : ℝ)
    (o1 : m00 ^ 2 + m10 ^ 2 = 1) (o2 : m01 ^ 2 + m11 ^ 2 = 1) (o3 : m00 * m01 + m10 * m11 = 0)
    (o4 : m22 ^ 2 = 1)
    (f0 : b0 * m00 + b1 * m01 = b0) (f1 : b0 * m10 + b1 * m11 = b1) (f2 : b2 * m22 = b2)
    (hb : ¬ (b0 = 0 ∧ b1 = 0 ∧ b2 = 0))
    (hni : ¬ (m00 ^ 2 + m01 * m10 = 1 ∧ m00 * m01 + m01 * m11 = 0 ∧
      m10 * m00 + m11 * m10 = 0 ∧ m10 * m01 + m11 ^ 2 = 1)) :
    m22 = 1 ∧ m01 = -m10 ∧ m11 = m00 ∧ m10 ≠ 0 := by
  have hdd : (m00 * m11 - m01 * m10) ^ 2 = 1 := by
    linear_combination (m01 ^ 2 + m11 ^ 2) * o1 + o2 - (m00 * m01 + m10 * m11) * o3
  have h01 : m01 = -(m00 * m11 - m01 * m10) * m10 := by
    linear_combination (-m01) * o1 + m00 * o3
  have h11 : m11 = (m00 * m11 - m01 * m10) * m00 := by
    linear_combination (-m11) * o1 + m10 * o3
  have hd : m00 * m11 - m01 * m10 = 1 ∨ m00 * m11 - m01 * m10 = -1 := by
    have hz : (m00 * m11 - m01 * m10 - 1) * (m00 * m11 - m01 * m10 + 1) = 0 := by
      linear_combination hdd
    rcases mul_eq_zero.mp hz with h | h
    · left; linarith
    · right; linarith
  rcases hd with hd | hd
  · rw [hd] at h01 h11
    have e01 : m01 = -m10 := by linarith
    have e11 : m11 = m00 := by linarith
    have hm10 : m10 ≠ 0 := by
      intro h0
      have hm01 : m01 = 0 := by rw [e01, h0, neg_zero]
      apply hni
      refine ⟨?_, ?_, ?_, ?_⟩
      · linear_combination o1 + m10 * hm01 - m10 * h0
      · linear_combination (m00 + m11) * hm01
      · linear_combination (m00 + m11) * h0
      · linear_combination (m11 + m00) * e11 + o1 - m10 * h0 + m10 * hm01
    have hm22 : m22 = 1 ∨ m22 = -1 := by
      have hz : (m22 - 1) * (m22 + 1) = 0 := by linear_combination o4
      rcases mul_eq_zero.mp hz with h | h
      · left; linarith
      · right; linarith
    rcases hm22 with hm22 | hm22
    · exact ⟨hm22, e01, e11, hm10⟩
    · exfalso
      apply hb
      have hpos : 0 < (m00 - 1) ^ 2 + m10 ^ 2 := by positivity
      have k0 : ((m00 - 1) ^ 2 + m10 ^ 2) * b0 = 0 := by
        linear_combination (m00 - 1) * f0 + m10 * f1 - (m00 - 1) * b1 * e01 - m10 * b1 * e11
      have k1 : ((m00 - 1) ^ 2 + m10 ^ 2) * b1 = 0 := by
        linear_combination (-m10) * f0 + (m00 - 1) * f1 + m10 * b1 * e01 - (m00 - 1) * b1 * e11
      refine ⟨?_, ?_, ?_⟩
      · exact (mul_eq_zero.mp k0).resolve_left hpos.ne'
      · exact (mul_eq_zero.mp k1).resolve_left hpos.ne'
      · rw [hm22] at f2; linarith
  · rw [hd] at h01 h11
    have e01 : m01 = m10 := by linarith
    have e11 : m11 = -m00 := by linarith
    exact absurd ⟨by linear_combination o1 + m10 * e01, by linear_combination m01 * e11,
      by linear_combination m10 * e11,
      by linear_combination o1 + m10 * e01 + (m11 - m00) * e11⟩ hni

/-- A symmetric bilinear form on `ℝ²` invariant under a rotation by an angle `θ` with
`sin θ ≠ 0` is a multiple of the inner product. -/
private lemma alg_hess (α β B00 B01 B11 : ℝ) (hab : α ^ 2 + β ^ 2 = 1) (hβ : β ≠ 0)
    (e1 : α * (α * B00 + β * B01) + β * (α * B01 + β * B11) = B00)
    (e2 : α * (-β * B00 + α * B01) + β * (-β * B01 + α * B11) = B01) :
    B01 = 0 ∧ B11 = B00 := by
  have k1 : β * (β * (B11 - B00) + 2 * α * B01) = 0 := by linear_combination e1 - B00 * hab
  have k2 : β * (α * (B11 - B00) - 2 * β * B01) = 0 := by linear_combination e2 - B01 * hab
  have k1' := (mul_eq_zero.mp k1).resolve_left hβ
  have k2' := (mul_eq_zero.mp k2).resolve_left hβ
  constructor
  · linear_combination (α * k1' - β * k2') / 2 - B01 * hab
  · linear_combination β * k1' + α * k2' - (B11 - B00) * hab

/-- A point fixed by a rotation of order at least three that preserves the surface, together
with the rotated chart, is umbilical. -/
private theorem umbilic_of_rot {S : Set (EuclideanSpace ℝ (Fin 3))} {p : EuclideanSpace ℝ (Fin 3)}
    {Φ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)}
    {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) (a : EuclideanSpace ℝ (Fin 3))
    (ha : a ≠ 0) (hRa : R a = a) (hR2 : ∃ w, R (R w) ≠ w)
    (H : GraphChart S p Φ h) (H' : GraphChart S p (Φ.trans R) h) : IsUmbilic S p := by
  let M : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) := Φ.trans (R.trans Φ.symm)
  have hM : ∀ w, M w = Φ.symm (R (Φ w)) := fun w => rfl
  have hMs : ∀ w, M.symm w = Φ.symm (R.symm (Φ w)) := fun w => rfl
  have t1 : ∀ u, (M (incl u)) 2 = 0 := fun u => by
    rw [hM]; exact tangent H H' u
  have t2 : ∀ u, (M.symm (incl u)) 2 = 0 := fun u => by
    rw [hMs]; exact tangent H' H u
  have inc0 : incl (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
      EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
    ext j; fin_cases j <;> simp [incl]
  have inc1 : incl (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
      EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
    ext j; fin_cases j <;> simp [incl]
  have m20 : (M (EuclideanSpace.single 0 1)) 2 = 0 := by rw [← inc0]; exact t1 _
  have m21 : (M (EuclideanSpace.single 1 1)) 2 = 0 := by rw [← inc1]; exact t1 _
  have m02 : (M (EuclideanSpace.single 2 1)) 0 = 0 := by
    rw [coord_symm, ← inc0]; exact t2 _
  have m12 : (M (EuclideanSpace.single 2 1)) 1 = 0 := by
    rw [coord_symm, ← inc1]; exact t2 _
  have o1 : (M (EuclideanSpace.single 0 1)) 0 ^ 2 + (M (EuclideanSpace.single 0 1)) 1 ^ 2 = 1 := by
    have := M.inner_map_map (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)
    rw [inner3, inner3, m20] at this
    simp at this
    linear_combination this
  have o2 : (M (EuclideanSpace.single 1 1)) 0 ^ 2 + (M (EuclideanSpace.single 1 1)) 1 ^ 2 = 1 := by
    have := M.inner_map_map (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1)
    rw [inner3, inner3, m21] at this
    simp at this
    linear_combination this
  have o3 : (M (EuclideanSpace.single 0 1)) 0 * (M (EuclideanSpace.single 1 1)) 0 +
      (M (EuclideanSpace.single 0 1)) 1 * (M (EuclideanSpace.single 1 1)) 1 = 0 := by
    have := M.inner_map_map (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
    rw [inner3, inner3, m20, m21] at this
    simp at this
    linear_combination this
  have o4 : (M (EuclideanSpace.single 2 1)) 2 ^ 2 = 1 := by
    have := M.inner_map_map (EuclideanSpace.single 2 1) (EuclideanSpace.single 2 1)
    rw [inner3, inner3, m02, m12] at this
    simp at this
    linear_combination this
  set b : EuclideanSpace ℝ (Fin 3) := Φ.symm a with hbdef
  have hbne : b ≠ 0 := by
    intro hb0; apply ha
    have := congrArg Φ hb0
    simpa [hbdef] using this
  have hb : M b = b := by rw [hM, hbdef]; simp [hRa]
  have fc : ∀ i : Fin 3, b 0 * (M (EuclideanSpace.single 0 1)) i +
      b 1 * (M (EuclideanSpace.single 1 1)) i + b 2 * (M (EuclideanSpace.single 2 1)) i = b i := by
    intro i
    rw [← apply_coord M b i, hb]
  have f0 := fc 0
  have f1 := fc 1
  have f2 := fc 2
  rw [m02] at f0
  rw [m12] at f1
  rw [m20, m21] at f2
  have hb' : ¬ (b 0 = 0 ∧ b 1 = 0 ∧ b 2 = 0) := by
    rintro ⟨h0, h1, h2⟩
    apply hbne
    ext j; fin_cases j <;> simp [h0, h1, h2]
  have hni : ¬ ((M (EuclideanSpace.single 0 1)) 0 ^ 2 +
        (M (EuclideanSpace.single 1 1)) 0 * (M (EuclideanSpace.single 0 1)) 1 = 1 ∧
      (M (EuclideanSpace.single 0 1)) 0 * (M (EuclideanSpace.single 1 1)) 0 +
        (M (EuclideanSpace.single 1 1)) 0 * (M (EuclideanSpace.single 1 1)) 1 = 0 ∧
      (M (EuclideanSpace.single 0 1)) 1 * (M (EuclideanSpace.single 0 1)) 0 +
        (M (EuclideanSpace.single 1 1)) 1 * (M (EuclideanSpace.single 0 1)) 1 = 0 ∧
      (M (EuclideanSpace.single 0 1)) 1 * (M (EuclideanSpace.single 1 1)) 0 +
        (M (EuclideanSpace.single 1 1)) 1 ^ 2 = 1) := by
    rintro ⟨c1, c2, c3, c4⟩
    obtain ⟨w, hw⟩ := hR2
    apply hw
    have hMM : ∀ v, M (M v) = v := by
      intro v
      ext i
      rw [apply_coord M (M v) i, apply_coord M v 0, apply_coord M v 1, apply_coord M v 2]
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, m02, m12, m20, m21]
        linear_combination v 0 * c1 + v 1 * c2
      · simp only [Fin.mk_one, Fin.isValue, m02, m12, m20, m21]
        linear_combination v 0 * c3 + v 1 * c4
      · simp only [Fin.reduceFinMk, Fin.isValue, m02, m12, m20, m21]
        linear_combination v 2 * o4
    have := hMM (Φ.symm w)
    rw [hM, hM] at this
    simpa using this
  obtain ⟨hm22, e01, e11, hβ⟩ := alg_rot _ _ _ _ _ _ _ _ o1 o2 o3 o4
    (by linear_combination f0) (by linear_combination f1) (by linear_combination f2) hb' hni
  -- the Hessian is invariant under the rotation
  have hc2 : ContDiff ℝ 2 h := H.1
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    prj.comp ((M.toContinuousLinearEquiv :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp incl)
  have hA : ∀ x, A x = prj (M (incl x)) := fun x => rfl
  have hpe : prj (M (EuclideanSpace.single 2 1)) = 0 := by
    ext j; fin_cases j <;> simp [prj, m02, m12]
  have heq : (h ∘ A) =ᶠ[nhds 0] h := by
    filter_upwards [compat H H'] with x hx
    change h (prj (M (incl x + h x • EuclideanSpace.single 2 1))) =
      (M (incl x + h x • EuclideanSpace.single 2 1)) 2 at hx
    rw [map_add, map_smul, map_add, map_smul, hpe, smul_zero, add_zero] at hx
    rw [Function.comp_apply, hA, hx]
    simp [t1 x, hm22]
  let B := fderiv ℝ (fderiv ℝ h) 0
  have hinv : ∀ u v, B (A u) (A v) = B u v := by
    intro u v
    have h1 := ContinuousLinearMap.iteratedFDeriv_comp_right A hc2 0 (i := 2) (by norm_num)
    have h2 := congrArg (fun T => T ![u, v]) h1
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_two_apply,
      map_zero] at h2
    have h3 : fderiv ℝ (fderiv ℝ (h ∘ A)) 0 = B := heq.fderiv.fderiv_eq
    rw [h3] at h2
    simpa using h2.symm
  have hsym : ∀ u v, B u v = B v u :=
    (hc2.contDiffAt.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]))
  have hA0 : A (EuclideanSpace.single 0 1) =
      (M (EuclideanSpace.single 0 1)) 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (M (EuclideanSpace.single 0 1)) 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext j; fin_cases j <;> simp [hA, prj, inc0]
  have hA1 : A (EuclideanSpace.single 1 1) =
      (-(M (EuclideanSpace.single 0 1)) 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (M (EuclideanSpace.single 0 1)) 0 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext j; fin_cases j <;> simp [hA, prj, inc1, e01, e11]
  have q1 := hinv (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)
  have q2 := hinv (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
  rw [hA0] at q1
  rw [hA0, hA1] at q2
  simp only [map_add, map_smul, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at q1 q2
  rw [hsym (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1)] at q1 q2
  obtain ⟨hB01, hB11⟩ := alg_hess ((M (EuclideanSpace.single 0 1)) 0)
    ((M (EuclideanSpace.single 0 1)) 1)
    (B (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1))
    (B (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1))
    (B (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1)) o1 hβ
    (by linear_combination q1) (by linear_combination q2)
  refine ⟨Φ, h, H, B (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1), fun u v => ?_⟩
  rw [iteratedFDeriv_two_apply, inner2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hu : u = u 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      u 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext j; fin_cases j <;> simp
  have hv : v = v 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      v 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext j; fin_cases j <;> simp
  change B u v = _
  conv_lhs => rw [hu, hv]
  simp only [map_add, map_smul, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [hsym (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1), hB01, hB11]
  ring

/-- The affine isometry `x ↦ c + R (x - c)` as a homeomorphism. -/
private noncomputable def affHomeo (c : EuclideanSpace ℝ (Fin 3))
    (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun y := c + R (y - c)
  invFun y := c + R.symm (y - c)
  left_inv y := by simp
  right_inv y := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- A graph chart at a fixed point of a symmetry of the surface can be rotated. -/
private lemma transport {S : Set (EuclideanSpace ℝ (Fin 3))} {p c : EuclideanSpace ℝ (Fin 3)}
    {Φ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)}
    {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hS : ∀ y, y ∈ S ↔ c + R (y - c) ∈ S) (hp : c + R (p - c) = p)
    (H : GraphChart S p Φ h) : GraphChart S p (Φ.trans R) h := by
  obtain ⟨hc, h0, hd, U, V, hU, h0U, hV, hpV, hSV⟩ := H
  have hT : ∀ x, chartPoint p (Φ.trans R) h x = c + R (chartPoint p Φ h x - c) := by
    intro x
    rw [chartPoint, chartPoint]
    change p + R (Φ _) = _
    rw [show ∀ z : EuclideanSpace ℝ (Fin 3), p + z - c = (p - c) + z from
      fun z => by abel, map_add R, ← add_assoc, hp]
  have hinv : ∀ y, c + R (c + R.symm (y - c) - c) = y := by intro y; simp
  have hinv' : ∀ y, c + R.symm (c + R (y - c) - c) = y := by intro y; simp
  refine ⟨hc, h0, hd, U, (fun y => c + R.symm (y - c)) ⁻¹' V, hU, h0U,
    hV.preimage (by fun_prop), ?_, ?_⟩
  · show c + R.symm (p - c) ∈ V
    have hpc : c + R.symm (p - c) = p := by
      conv_lhs => rw [← hp]
      simp
    rw [hpc]; exact hpV
  · ext y
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨hyS, hyV⟩
      have hmem : c + R.symm (y - c) ∈ S ∩ V := ⟨(hS _).2 (by rw [hinv]; exact hyS), hyV⟩
      rw [hSV] at hmem
      obtain ⟨x, hx, hxy⟩ := hmem
      exact ⟨x, hx, by rw [hT, hxy, hinv]⟩
    · rintro ⟨x, hx, rfl⟩
      have hmem : chartPoint p Φ h x ∈ S ∩ V := by rw [hSV]; exact ⟨x, hx, rfl⟩
      rw [hT]
      exact ⟨(hS _).1 hmem.1, by rw [hinv']; exact hmem.2⟩

private lemma exists_ray_frontier_pos {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : IsCompact K) {x₀ v : EuclideanSpace ℝ (Fin 3)}
    (hx₀ : x₀ ∈ interior K) (hv : v ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ x₀ + t • v ∈ frontier K := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let T : ℝ := (|M| + ‖x₀‖ + 1) / ‖v‖
  have hT_pos : 0 < T := by positivity
  have hTV_notMem : x₀ + T • v ∉ K := by
    intro hmem
    have hle : ‖x₀ + T • v‖ ≤ M := hM (x₀ + T • v) hmem
    have hnorm_Tv : ‖T • v‖ = |M| + ‖x₀‖ + 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hT_pos]
      exact div_mul_cancel₀ (|M| + ‖x₀‖ + 1) (ne_of_gt hv_pos)
    have htri : ‖T • v‖ ≤ ‖x₀ + T • v‖ + ‖x₀‖ := by
      calc
        ‖T • v‖ = ‖(x₀ + T • v) + (-x₀)‖ := by abel_nf
        _ ≤ ‖x₀ + T • v‖ + ‖-x₀‖ := norm_add_le _ _
        _ = ‖x₀ + T • v‖ + ‖x₀‖ := by rw [norm_neg]
    have habs : M ≤ |M| := le_abs_self M
    linarith
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => x₀ + t • v
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  let A : Set ℝ := Set.Icc 0 T ∩ γ ⁻¹' K
  have hA_closed : IsClosed A := isClosed_Icc.inter (hK.isClosed.preimage hγ_cont)
  have h0_mem : (0 : ℝ) ∈ A := by
    refine ⟨⟨le_refl 0, le_of_lt hT_pos⟩, ?_⟩
    simpa [γ] using interior_subset hx₀
  have hA_bdd : BddAbove A := ⟨T, fun t ht => ht.1.2⟩
  let tstar : ℝ := sSup A
  have ht_mem : tstar ∈ A := hA_closed.csSup_mem ⟨0, h0_mem⟩ hA_bdd
  have ht_lt_T : tstar < T := by
    refine lt_of_le_of_ne ht_mem.1.2 fun heq => ?_
    apply hTV_notMem
    have hK_mem : γ tstar ∈ K := ht_mem.2
    rwa [heq] at hK_mem
  have h_not_int : γ tstar ∉ interior K := by
    intro hint
    have hopen : IsOpen (γ ⁻¹' interior K) := isOpen_interior.preimage hγ_cont
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hopen tstar hint
    let δ : ℝ := min (ε / 2) (T - tstar)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
    have hdist : tstar + δ ∈ Metric.ball tstar ε := by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
      have hle : δ ≤ ε / 2 := min_le_left _ _
      linarith
    have hnext_K : γ (tstar + δ) ∈ K := interior_subset (hball hdist)
    have hδ_le : δ ≤ T - tstar := min_le_right _ _
    have hnext_A : tstar + δ ∈ A := ⟨⟨by linarith [ht_mem.1.1], by linarith⟩, hnext_K⟩
    have hle_sup : tstar + δ ≤ tstar := le_csSup hA_bdd hnext_A
    linarith
  have ht_ne_zero : tstar ≠ 0 := by
    intro h0
    apply h_not_int
    simpa [γ, h0] using hx₀
  have ht_pos : 0 < tstar := lt_of_le_of_ne ht_mem.1.1 ht_ne_zero.symm
  exact ⟨tstar, ht_pos, subset_closure ht_mem.2, h_not_int⟩

/-- **Rotationally symmetric bodies.** If `K` is invariant under a rotation of order at least
three about an axis through an interior point, the two points where the axis leaves `K` are
distinct umbilical points. -/
theorem rotational (K : Set (EuclideanSpace ℝ (Fin 3))) (hK : IsCompact K)
    (hsmooth : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (hrot : ∃ c ∈ interior K, ∃ (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
        (a : EuclideanSpace ℝ (Fin 3)), a ≠ 0 ∧ R a = a ∧ (∃ w, R (R w) ≠ w) ∧
        ∀ x, x ∈ K ↔ c + R (x - c) ∈ K) :
    ∃ p ∈ frontier K, ∃ q ∈ frontier K, p ≠ q ∧
      IsUmbilic (frontier K) p ∧ IsUmbilic (frontier K) q := by
  obtain ⟨c, hc, R, a, ha, hRa, hR2, hKR⟩ := hrot
  have hF : ∀ y, y ∈ frontier K ↔ c + R (y - c) ∈ frontier K := by
    intro y
    have h1 := (affHomeo c R).preimage_frontier K
    have h2 : (affHomeo c R) ⁻¹' K = K := by
      ext x
      exact (hKR x).symm
    rw [h2] at h1
    have h3 : y ∈ (affHomeo c R) ⁻¹' frontier K ↔ y ∈ frontier K := by rw [h1]
    exact h3.symm
  have key : ∀ (t : ℝ) (v : EuclideanSpace ℝ (Fin 3)), R v = v → c + t • v ∈ frontier K →
      IsUmbilic (frontier K) (c + t • v) := by
    intro t v hv hp
    obtain ⟨Φ, h, H⟩ := hsmooth _ hp
    have hfix : c + R (c + t • v - c) = c + t • v := by simp [hv]
    exact umbilic_of_rot R a ha hRa hR2 H (transport R hF hfix H)
  obtain ⟨t₁, ht₁, hp⟩ := exists_ray_frontier_pos hK hc ha
  obtain ⟨t₂, ht₂, hq⟩ := exists_ray_frontier_pos hK hc (neg_ne_zero.mpr ha)
  refine ⟨_, hp, _, hq, ?_, key t₁ a hRa hp, key t₂ (-a) (by simp [hRa]) hq⟩
  intro heq
  have h' : t₁ • a = t₂ • (-a) := add_left_cancel heq
  have hz : (t₁ + t₂) • a = 0 := by rw [add_smul, h', smul_neg, neg_add_cancel]
  rcases smul_eq_zero.mp hz with h0 | h0
  · linarith
  · exact ha h0

/-- Real-analytic case (Hamburger's theorem), for asymmetric bodies without a rotational
symmetry of order at least three about an axis through an interior point. -/
def H1 : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin 3)),
    IsCompact K → Convex ℝ K → (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior K →
    (∃ x ∈ K, -x ∉ K) →
    (¬ ∃ c ∈ interior K, ∃ (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
        (a : EuclideanSpace ℝ (Fin 3)), a ≠ 0 ∧ R a = a ∧ (∃ w, R (R w) ≠ w) ∧
        ∀ x, x ∈ K ↔ c + R (x - c) ∈ K) →
    (∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h ∧ AnalyticAt ℝ h 0) →
    ∃ p ∈ frontier K, ∃ q ∈ frontier K, p ≠ q ∧
      IsUmbilic (frontier K) p ∧ IsUmbilic (frontier K) q

/-- Remaining `C²` case: asymmetric, no rotational symmetry of order at least three about an
axis through an interior point, and not covered by real-analytic graph charts. -/
def H2 : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin 3)),
    IsCompact K → Convex ℝ K → (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior K →
    (∃ x ∈ K, -x ∉ K) →
    (¬ ∃ c ∈ interior K, ∃ (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
        (a : EuclideanSpace ℝ (Fin 3)), a ≠ 0 ∧ R a = a ∧ (∃ w, R (R w) ≠ w) ∧
        ∀ x, x ∈ K ↔ c + R (x - c) ∈ K) →
    (∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h) →
    (¬ ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h ∧ AnalyticAt ℝ h 0) →
    ∃ p ∈ frontier K, ∃ q ∈ frontier K, p ≠ q ∧
      IsUmbilic (frontier K) p ∧ IsUmbilic (frontier K) q

theorem main : H1 → H2 → OMA.R_wp_caratheodory_conjecture_R1.H2 := by
  intro h1 h2
  unfold OMA.R_wp_caratheodory_conjecture_R1.H2
  intro K hK hconv h0 hasym hsmooth
  by_cases hrot : ∃ c ∈ interior K, ∃ (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin 3)) (a : EuclideanSpace ℝ (Fin 3)), a ≠ 0 ∧ R a = a ∧
      (∃ w, R (R w) ≠ w) ∧ ∀ x, x ∈ K ↔ c + R (x - c) ∈ K
  · exact rotational K hK hsmooth hrot
  · by_cases han : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h ∧ AnalyticAt ℝ h 0
    · exact h1 K hK hconv h0 hasym hrot han
    · exact h2 K hK hconv h0 hasym hrot hsmooth han

end OMA.R_wp_caratheodory_conjecture_R1_H2_R1
