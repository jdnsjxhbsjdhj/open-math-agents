import OMAStatements.S_mo_106389

/-!
# Disproof of MathOverflow 106389: Contracting Fano divisors

We construct two smooth, irreducible 3-dimensional complex algebraic varieties `X_false` and
`X_true` containing the same smooth, irreducible Fano variety `D` (the Fermat cubic surface
`{u₀³ + u₁³ + u₂³ + u₃³ = 0} ⊂ ℂℙ³`, with `ω_D ≅ 𝒪_D(-1)`) as a smooth prime divisor with
isomorphic anti-ample normal bundle `N_{D/X_b} ≅ 𝒪_D(-1)`, namely the blow-ups at the origin of
the two isolated complex hypersurface singularities

* `Z_false = {z₀³ + z₁³ + z₂³ + z₃³ = 0} ⊂ ℂ⁴`,
* `Z_true  = {z₀³ + z₁³ + z₂³ + z₃³ + z₀ z₁ z₂ z₃ = 0} ⊂ ℂ⁴`.

For both `b ∈ {false, true}`, the blow-down morphism `π_b : X_b^an → Z_b` is a genuine Grauert
complex-analytic contraction of `D` to `0 ∈ Z_b` (proper, surjective, with `π_b⁻¹({0}) = D`,
structure-sheaf isomorphism `π_{b*} 𝒪_{X_b^an} ≅ 𝒪_{Z_b}` proved via circle-integral Weierstrass
division, residue Lagrange interpolation, and Hartogs extension across `0`, and biholomorphic
restriction `X_b^an \ D ≅ Z_b \ {0}`). However, the two complex-analytic singularity germs
`(Z_false, 0)` and `(Z_true, 0)` are not analytically isomorphic: the Milnor/Tjurina algebra of
`(Z_false, 0)` has complex dimension `16` (the monomial `z₀ z₁ z₂ z₃` is nonzero modulo
`(z₀², z₁², z₂², z₃²)`), whereas the Tjurina algebra of `(Z_true, 0)` has complex dimension `15`
(since `∑_i z_i ∂_i f_true - 3 f_true = z₀ z₁ z₂ z₃` kills the top monomial), contradicting the
invariance of Tjurina dimension under local `ℂ`-algebra isomorphism of analytic stalks.
-/

namespace Mo106389Proof
open OMA.S_mo_106389
open scoped Topology

/-- The two complex hypersurface polynomials on `ℂ^4`:
`f_false(z) = z₀³ + z₁³ + z₂³ + z₃³` and `f_true(z) = z₀³ + z₁³ + z₂³ + z₃³ + z₀ z₁ z₂ z₃`. -/
noncomputable def singFun (b : Bool) (z : CAff 4) : ℂ :=
  (∑ i : Fin 4, z i ^ 3) + if b then ∏ i : Fin 4, z i else 0

lemma differentiable_singFun (b : Bool) : Differentiable ℂ (singFun b) := by
  intro z
  have h1 : DifferentiableAt ℂ (fun w : CAff 4 => ∑ i : Fin 4, w i ^ 3) z :=
    DifferentiableAt.fun_sum fun i _ => (differentiableAt_pi.mp differentiableAt_id i).pow 3
  cases b
  · have hfn : singFun false = fun w : CAff 4 => ∑ i : Fin 4, w i ^ 3 :=
      funext fun w => by simp [singFun]
    rw [hfn]; exact h1
  · have h2 : DifferentiableAt ℂ (fun w : CAff 4 => w 0 * w 1 * w 2 * w 3) z :=
      (((differentiableAt_pi.mp differentiableAt_id 0).fun_mul
        (differentiableAt_pi.mp differentiableAt_id 1)).fun_mul
        (differentiableAt_pi.mp differentiableAt_id 2)).fun_mul
        (differentiableAt_pi.mp differentiableAt_id 3)
    have hfn : singFun true = fun w : CAff 4 => (∑ i : Fin 4, w i ^ 3) + w 0 * w 1 * w 2 * w 3 :=
      funext fun w => by simp [singFun, Fin.prod_univ_four, mul_assoc]
    rw [hfn]; exact h1.fun_add h2

lemma differentiableOn_singFun (b : Bool) :
    ∀ _ : Fin 1, DifferentiableOn ℂ (singFun b) Set.univ :=
  fun _ => (differentiable_singFun b).differentiableOn

/-- Model `ℂ`-ringed space `V(f_b) ⊆ ℂ^4`. -/
noncomputable def singCSheaf (b : Bool) : CSheafSpace :=
  modelCSheafSpace (Set.univ : Set (CAff 4)) isOpen_univ
    (fun _ : Fin 1 => singFun b) (differentiableOn_singFun b)

/-- Origin `0 ∈ V(f_b)`. -/
def singOrigin (b : Bool) :
    ModelCarrier (Set.univ : Set (CAff 4)) (fun _ : Fin 1 => singFun b) :=
  ⟨0, Set.mem_univ 0, fun _ => by
    cases b <;> simp [singFun]⟩

/-- Canonical `CSheafIso` between `Y.restrict ⊤` and `Y` for any `CSheafSpace`. -/
def csheafRestrictTopIso (Y : CSheafSpace) : CSheafIso (Y.restrict ⊤) Y where
  hom :=
    { toFun := Subtype.val
      continuous_toFun := continuous_subtype_val
      app := fun W => Y.res (fun _ hx => by rcases hx with ⟨x, hxW, rfl⟩; exact hxW)
      naturality := fun h f =>
        (Y.res_comp _ h f).trans (Y.res_comp _ _ f).symm }
  inv :=
    { toFun := fun y => ⟨y, trivial⟩
      continuous_toFun := Continuous.subtype_mk continuous_id (fun _ => trivial)
      app := fun W => Y.res (fun y hy => ⟨⟨y, trivial⟩, hy, rfl⟩)
      naturality := fun h f =>
        (Y.res_comp _ (Set.image_mono h) f).trans (Y.res_comp _ _ f).symm }
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl
  app_left_inv U f := by
    let c : Continuous (fun y : Y.Carrier =>
        (⟨y, trivial⟩ : (⊤ : TopologicalSpace.Opens Y.Carrier))) :=
      Continuous.subtype_mk continuous_id (fun _ => trivial)
    let W₃ : TopologicalSpace.Opens Y.Carrier := opensMapSubtype ⊤ U
    let W₂ : TopologicalSpace.Opens Y.Carrier := U.comap ⟨_, c⟩
    let W₁ : TopologicalSpace.Opens Y.Carrier :=
      opensMapSubtype ⊤ (W₂.comap ⟨Subtype.val, continuous_subtype_val⟩)
    have hc : W₂ ≤ W₃ := fun y hy => ⟨⟨y, trivial⟩, hy, rfl⟩
    have hb : W₁ ≤ W₂ := fun _ hx => by rcases hx with ⟨x, hxW, rfl⟩; exact hxW
    have ha : W₃ ≤ W₁ := Set.image_mono (fun x (hx : x ∈ U) => hx)
    exact (Y.res_comp ha hb (Y.res hc f)).trans ((Y.res_comp (le_trans ha hb) hc f).trans (Y.res_id
        _ f))
  app_right_inv W g := by
    let c : Continuous (fun y : Y.Carrier =>
        (⟨y, trivial⟩ : (⊤ : TopologicalSpace.Opens Y.Carrier))) :=
      Continuous.subtype_mk continuous_id (fun _ => trivial)
    let U₂ : TopologicalSpace.Opens (⊤ : TopologicalSpace.Opens Y.Carrier) :=
      W.comap ⟨Subtype.val, continuous_subtype_val⟩
    let W₂ : TopologicalSpace.Opens Y.Carrier := opensMapSubtype ⊤ U₂
    let W₁ : TopologicalSpace.Opens Y.Carrier := U₂.comap ⟨_, c⟩
    have hc : W₂ ≤ W := fun _ hx => by rcases hx with ⟨x, hxW, rfl⟩; exact hxW
    have hb : W₁ ≤ W₂ := fun y hy => ⟨⟨y, trivial⟩, hy, rfl⟩
    have ha : W ≤ W₁ := fun y (hy : y ∈ W) => hy
    exact (Y.res_comp ha hb (Y.res hc g)).trans ((Y.res_comp (le_trans ha hb) hc g).trans (Y.res_id
        W g))

/-- The Grauert-Remmert complex analytic space `Z_b = V(f_b) ⊆ ℂ^4`. -/
noncomputable def singSpace (b : Bool) : ComplexAnalyticSpace where
  space := singCSheaf b
  locally_model _ :=
    ⟨⊤, trivial, 4, 1, Set.univ, isOpen_univ, fun _ => singFun b,
      differentiableOn_singFun b, ⟨csheafRestrictTopIso (singCSheaf b)⟩⟩

/-! ### 1. Convergent holomorphic germs at `0 ∈ ℂ^4` and Tjurina non-isomorphism -/

abbrev HGerm4 : Type := holGermSubalgebra 4 0

/-- Evaluation `γ ↦ γ(0)` on `𝒪_{ℂ^4, 0}`. -/
noncomputable def ev0 : HGerm4 →ₐ[ℂ] ℂ :=
  { toFun := fun γ => Filter.Germ.liftOn γ.1 (fun f => f 0)
      (fun _ _ h => Filter.EventuallyEq.eq_of_nhds h)
    map_one' := rfl
    map_mul' := fun a b => by
      rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
      change Filter.Germ.liftOn (a * b) (fun f => f 0) _ =
        Filter.Germ.liftOn a (fun f => f 0) _ * Filter.Germ.liftOn b (fun f => f 0) _
      exact Filter.Germ.inductionOn₂ a b fun _ _ => rfl
    map_zero' := rfl
    map_add' := fun a b => by
      rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
      change Filter.Germ.liftOn (a + b) (fun f => f 0) _ =
        Filter.Germ.liftOn a (fun f => f 0) _ + Filter.Germ.liftOn b (fun f => f 0) _
      exact Filter.Germ.inductionOn₂ a b fun _ _ => rfl
    commutes' := fun _ => rfl }

lemma mkHolGerm_eq_of_eventuallyEq {f g : CAff 4 → ℂ} {Ω₁ Ω₂ : Set (CAff 4)}
    (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂)
    (hf : DifferentiableOn ℂ f Ω₁) (hg : DifferentiableOn ℂ g Ω₂)
    (h₁ : (0 : CAff 4) ∈ Ω₁) (h₂ : (0 : CAff 4) ∈ Ω₂)
    (hfg : f =ᶠ[𝓝 (0 : CAff 4)] g) :
    mkHolGerm f hΩ₁ hf 0 h₁ = mkHolGerm g hΩ₂ hg 0 h₂ :=
  Subtype.ext (Filter.Germ.coe_eq.mpr hfg)

lemma ev0_mkHolGerm {f : CAff 4 → ℂ} {Ω : Set (CAff 4)} (hΩ : IsOpen Ω)
    (hf : DifferentiableOn ℂ f Ω) (h0 : (0 : CAff 4) ∈ Ω) :
    ev0 (mkHolGerm f hΩ hf 0 h0) = f 0 := rfl

lemma isUnit_hgerm_of_ev0_ne_zero {γ : HGerm4} (h : ev0 γ ≠ 0) : IsUnit γ := by
  rcases γ with ⟨_, Ω, f, hΩ, h0, hf, rfl⟩
  have hf0 : f 0 ≠ 0 := h
  have hcont : ContinuousAt f 0 :=
    (hf.differentiableAt (hΩ.mem_nhds h0)).continuousAt
  have hne : ∀ᶠ z in 𝓝 (0 : CAff 4), f z ≠ 0 := hcont.eventually_ne hf0
  obtain ⟨U, hUsub, hUopen, h0U⟩ := mem_nhds_iff.mp (Filter.inter_mem (hΩ.mem_nhds h0) hne)
  have hinv : DifferentiableOn ℂ (fun z => (f z)⁻¹) U :=
    (hf.mono (fun z hz => (hUsub hz).1)).inv (fun z hz => (hUsub hz).2)
  let γinv : HGerm4 := mkHolGerm (fun z => (f z)⁻¹) hUopen hinv 0 h0U
  refine isUnit_iff_exists_inv.mpr ⟨γinv, Subtype.ext (Filter.Germ.coe_eq.mpr ?_)⟩
  filter_upwards [hUopen.mem_nhds h0U] with z hz
  exact mul_inv_cancel₀ (hUsub hz).2

/-- Coordinate germ `z_i ∈ 𝒪_{ℂ^4, 0}`. -/
noncomputable def coordGerm (i : Fin 4) : HGerm4 :=
  mkHolGerm (fun z : CAff 4 => z i) isOpen_univ (fun _ _ =>
      (differentiableAt_pi.mp differentiableAt_id i).differentiableWithinAt)
    0 (Set.mem_univ 0)

/-- Maximal ideal `𝔪 = (z₀, z₁, z₂, z₃) ◁ 𝒪_{ℂ^4, 0}`. -/
noncomputable def maxIdeal4 : Ideal HGerm4 :=
  Ideal.span (Set.range coordGerm)

/-- Polynomial-to-germ `ℂ`-algebra homomorphism `ℂ[z₀, z₁, z₂, z₃] →ₐ[ℂ] 𝒪_{ℂ^4, 0}`. -/
noncomputable def polyToGerm : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] HGerm4 :=
  MvPolynomial.aeval coordGerm

lemma differentiable_mvPoly {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ (fun z : CAff n => MvPolynomial.eval z P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.eval_C] using differentiable_const c
  | add p q hp hq =>
    intro z
    have h : (fun w : CAff n => MvPolynomial.eval w (p + q)) =
        fun w => MvPolynomial.eval w p + MvPolynomial.eval w q := funext fun _ => map_add _ _ _
    rw [h]; exact (hp z).fun_add (hq z)
  | mul_X p i hp =>
    intro z
    have h : (fun w : CAff n => MvPolynomial.eval w (p * MvPolynomial.X i)) =
        fun w => MvPolynomial.eval w p * w i := funext fun _ => by simp
    rw [h]; exact (hp z).fun_mul (differentiableAt_pi.mp differentiableAt_id i)

lemma polyToGerm_eq (P : MvPolynomial (Fin 4) ℂ) :
    polyToGerm P = mkHolGerm (fun z => MvPolynomial.eval z P) isOpen_univ
      (differentiable_mvPoly P).differentiableOn 0 (Set.mem_univ 0) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    apply Subtype.ext; simp [polyToGerm, mkHolGerm]; rfl
  | add p q hp hq =>
    rw [map_add, hp, hq]; exact Subtype.ext (Filter.Germ.coe_eq.mpr (.of_forall fun _ => by simp))
  | mul_X p i hp =>
    rw [map_mul, hp]
    have hx : polyToGerm (MvPolynomial.X i) = coordGerm i := MvPolynomial.aeval_X _ i
    rw [hx]
    exact Subtype.ext (Filter.Germ.coe_eq.mpr (.of_forall fun _ => by simp))

lemma holo_second_rem {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : E → F} {y h : E} {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M)
    (hf : DifferentiableOn ℂ f (Metric.ball y δ))
    (hb : ∀ z ∈ Metric.ball y δ, ‖f z‖ ≤ M) (hh : ‖h‖ < δ / 4) :
    ‖f (y + h) - f y - fderiv ℂ f y h‖ ≤ 8 * M / δ ^ 2 * ‖h‖ ^ 2 := by
  by_cases hh0 : h = 0
  · simp [hh0]
  have hhp : 0 < ‖h‖ := norm_pos_iff.mpr hh0
  let R : ℝ := δ / (2 * ‖h‖)
  have hR2 : 2 < R := by
    rw [show R = δ / (2 * ‖h‖) from rfl, lt_div_iff₀ (by positivity)]; linarith
  have hRp : 0 < R := by linarith
  let c2pi : ℂ := (2 * (Real.pi : ℂ) * Complex.I)⁻¹
  have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hc2pi_norm : ‖c2pi‖ = (2 * Real.pi)⁻¹ := by simp [c2pi, Real.pi_pos.le]
  let g : ℂ → F := fun τ => f (y + τ • h)
  have hmem : ∀ τ : ℂ, ‖τ‖ < 3 * δ / (4 * ‖h‖) → y + τ • h ∈ Metric.ball y δ :=
    fun τ hτ => by
      rw [Metric.mem_ball, dist_self_add_left, norm_smul]
      exact lt_of_lt_of_le ((mul_lt_mul_iff_left₀ hhp).mpr hτ)
        (by field_simp [hhp.ne']; linarith)
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 (3 * δ / (4 * ‖h‖))) := fun τ hτ =>
    ((hf.differentiableAt (Metric.isOpen_ball.mem_nhds
      (hmem τ (by simpa using Metric.mem_ball.mp hτ)))).comp τ
      ((differentiableAt_id.smul_const h).const_add y)).differentiableWithinAt
  have hR_lt : R < 3 * δ / (4 * ‖h‖) := by
    change δ / (2 * ‖h‖) < 3 * δ / (4 * ‖h‖)
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hcb : Metric.closedBall (0 : ℂ) R ⊆ Metric.ball 0 (3 * δ / (4 * ‖h‖)) :=
    Metric.closedBall_subset_ball hR_lt
  have hdc : DiffContOnCl ℂ g (Metric.ball 0 R) :=
    (hg_diff.mono (by rwa [closure_ball 0 hRp.ne'])).diffContOnCl
  have hg1 : c2pi • circleIntegral (fun τ => (τ - 1)⁻¹ • g τ) 0 R = g 1 := by
    have h1 := hdc.circleIntegral_sub_inv_smul
      (show (1 : ℂ) ∈ Metric.ball 0 R by
        rw [Metric.mem_ball, dist_zero_right, norm_one]; linarith)
    rw [h1, smul_smul, inv_mul_cancel₀ h2pi_ne, one_smul]
  have hg0 : c2pi • circleIntegral (fun τ => (τ - 0)⁻¹ • g τ) 0 R = g 0 := by
    rw [hdc.circleIntegral_sub_inv_smul (Metric.mem_ball_self hRp),
      smul_smul, inv_mul_cancel₀ h2pi_ne, one_smul]
  have hg'0 : HasDerivAt g (fderiv ℂ f y h) 0 := by
    have h1 : HasDerivAt (fun τ : ℂ => y + τ • h) h 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const h).const_add y
    have h2 : HasFDerivAt f (fderiv ℂ f y) (y + (0 : ℂ) • h) := by
      simpa using (hf.differentiableAt (Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball_self hδ))).hasFDerivAt
    exact h2.comp_hasDerivAt 0 h1
  have hgd : c2pi • circleIntegral (fun τ => (τ ^ 2)⁻¹ • g τ) 0 R = fderiv ℂ f y h := by
    have hcau := Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable
      Metric.isOpen_ball hcb hg_diff (Metric.mem_ball_self hRp)
    simpa [c2pi, sub_zero, hg'0.deriv] using hcau
  have hcont_g : ContinuousOn g (Metric.sphere 0 R) :=
    (hg_diff.mono (Metric.sphere_subset_closedBall.trans hcb)).continuousOn
  have hi1 : CircleIntegrable (fun τ => (τ - 1)⁻¹ • g τ) 0 R :=
    (((continuousOn_id.sub continuousOn_const).inv₀ fun τ hτ h0 => by
      have hn : ‖τ‖ = R := by simpa using hτ
      have hτ1 : τ = 1 := sub_eq_zero.mp h0
      rw [hτ1, norm_one] at hn; linarith).smul hcont_g).circleIntegrable hRp.le
  have hi0 : CircleIntegrable (fun τ => (τ - 0)⁻¹ • g τ) 0 R :=
    (((continuousOn_id.sub continuousOn_const).inv₀ fun τ hτ h0 => by
      have hn : ‖τ‖ = R := by simpa using hτ
      have hτ0 : τ = 0 := sub_eq_zero.mp h0
      rw [hτ0, norm_zero] at hn; linarith).smul hcont_g).circleIntegrable hRp.le
  have hid : CircleIntegrable (fun τ => (τ ^ 2)⁻¹ • g τ) 0 R :=
    (((continuousOn_id.pow 2).inv₀ fun τ hτ h0 => by
      have hn : ‖τ‖ = R := by simpa using hτ
      have hτ0 : τ = 0 := sq_eq_zero_iff.mp h0
      rw [hτ0, norm_zero] at hn; linarith).smul hcont_g).circleIntegrable hRp.le
  have hcomb : f (y + h) - f y - fderiv ℂ f y h =
      c2pi • circleIntegral (fun τ => (τ ^ 2 * (τ - 1))⁻¹ • g τ) 0 R := by
    have hgy : g 1 = f (y + h) := by simp [g]
    have hg0' : g 0 = f y := by simp [g]
    rw [← hgy, ← hg0', ← hg1, ← hg0, ← hgd, ← smul_sub, ← smul_sub,
      ← circleIntegral.integral_sub hi1 hi0]
    have h10 : CircleIntegrable (fun τ => (τ - 1)⁻¹ • g τ - (τ - 0)⁻¹ • g τ) 0 R := hi1.sub hi0
    rw [← circleIntegral.integral_sub h10 hid]
    congr 1
    refine circleIntegral.integral_congr hRp.le fun τ hτ => ?_
    rw [mem_sphere_zero_iff_norm] at hτ
    have hτ0 : τ ≠ 0 := fun h0 => by rw [h0, norm_zero] at hτ; linarith
    have hτ1 : τ - 1 ≠ 0 := fun h0 => by rw [sub_eq_zero.mp h0, norm_one] at hτ; linarith
    change (τ - 1)⁻¹ • g τ - (τ - 0)⁻¹ • g τ - (τ ^ 2)⁻¹ • g τ = _
    rw [sub_zero, ← sub_smul, ← sub_smul]
    congr 1; field_simp [hτ0, hτ1]; ring
  rw [hcomb, norm_smul, hc2pi_norm]
  have hbd : ‖circleIntegral (fun τ => (τ ^ 2 * (τ - 1))⁻¹ • g τ) 0 R‖ ≤
      2 * Real.pi * R * (M / (R ^ 2 * (R / 2))) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const hRp.le fun τ hτ => ?_
    rw [mem_sphere_zero_iff_norm] at hτ
    have hτ1 : R / 2 ≤ ‖τ - 1‖ := by
      have := norm_sub_norm_le τ (1 : ℂ); rw [hτ, norm_one] at this; linarith
    rw [norm_smul, norm_inv, norm_mul, norm_pow, hτ, ← div_eq_inv_mul]
    have hgm : ‖g τ‖ ≤ M := hb _ (hmem τ (by rw [hτ]; exact hR_lt))
    exact (div_le_div_of_nonneg_right hgm (by positivity)).trans
      (div_le_div_of_nonneg_left hM (by positivity)
        (mul_le_mul_of_nonneg_left hτ1 (by positivity)))
  calc (2 * Real.pi)⁻¹ * ‖circleIntegral (fun τ => (τ ^ 2 * (τ - 1))⁻¹ • g τ) 0 R‖
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * R * (M / (R ^ 2 * (R / 2)))) :=
        mul_le_mul_of_nonneg_left hbd (by positivity)
    _ = 8 * M / δ ^ 2 * ‖h‖ ^ 2 := by
        have hpi0 : (2 * Real.pi) ≠ 0 := by positivity
        dsimp only [R]; field_simp [hpi0, hδ.ne', hhp.ne']; ring

lemma differentiableOn_fderiv_of_holomorphic {E F : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : E → F} {Ω : Set E} (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω) :
    DifferentiableOn ℂ (fderiv ℂ f) Ω := fun x₀ hx₀ => by
  have hcont : ContinuousAt f x₀ := (hf.differentiableAt (hΩ.mem_nhds hx₀)).continuousAt
  obtain ⟨r₀, hr₀, hsub₀⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
  obtain ⟨r₁, hr₁, hbd₁⟩ := Metric.eventually_nhds_iff.mp
    (hcont.tendsto.eventually (Metric.ball_mem_nhds (f x₀) zero_lt_one))
  let r : ℝ := min r₀ r₁ / 4
  have hr : 0 < r := by positivity
  let M : ℝ := ‖f x₀‖ + 1
  have hM : 0 ≤ M := by positivity
  have h4r0 : 4 * r ≤ r₀ := by
    have : min r₀ r₁ ≤ r₀ := min_le_left _ _; dsimp [r]; linarith
  have h4r1 : 4 * r ≤ r₁ := by
    have : min r₀ r₁ ≤ r₁ := min_le_right _ _; dsimp [r]; linarith
  have hsub : Metric.ball x₀ (4 * r) ⊆ Ω := fun z hz =>
    hsub₀ (lt_of_lt_of_le (Metric.mem_ball.mp hz) h4r0)
  have hMbd : ∀ z ∈ Metric.ball x₀ (4 * r), ‖f z‖ ≤ M := fun z hz => by
    have hd : dist (f z) (f x₀) < 1 := hbd₁ (lt_of_lt_of_le (Metric.mem_ball.mp hz) h4r1)
    have := norm_sub_norm_le (f z) (f x₀)
    rw [dist_eq_norm] at hd; linarith
  let c2pi : ℂ := (2 * (Real.pi : ℂ) * Complex.I)⁻¹
  have hc2pi : ‖c2pi‖ = (2 * Real.pi)⁻¹ := by simp [c2pi, Real.pi_pos.le]
  have hcau : ∀ x w : E, dist x x₀ < 2 * r → ‖w‖ ≤ r →
      fderiv ℂ f x w = c2pi • circleIntegral (fun ζ => (ζ ^ 2)⁻¹ • f (x + ζ • w)) 0 1 := by
    intro x w hx hw
    let g : ℂ → F := fun ζ => f (x + ζ • w)
    have hm : ∀ ζ : ℂ, ‖ζ‖ < 2 → x + ζ • w ∈ Metric.ball x₀ (4 * r) := fun ζ hζ => by
      rw [Metric.mem_ball, dist_eq_norm, show x + ζ • w - x₀ = (x - x₀) + ζ • w by abel]
      refine lt_of_le_of_lt (norm_add_le _ _) ?_
      rw [norm_smul, ← dist_eq_norm]; nlinarith [norm_nonneg ζ, norm_nonneg w]
    have hgd : DifferentiableOn ℂ g (Metric.ball 0 2) := fun ζ hζ =>
      ((hf.differentiableAt (hΩ.mem_nhds
        (hsub (hm ζ (by simpa using Metric.mem_ball.mp hζ))))).comp ζ
        ((differentiableAt_id.smul_const w).const_add x)).differentiableWithinAt
    have hder : HasDerivAt g (fderiv ℂ f x w) 0 := by
      have h1 : HasDerivAt (fun ζ : ℂ => x + ζ • w) w 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add x
      have h2 : HasFDerivAt f (fderiv ℂ f x) (x + (0 : ℂ) • w) := by
        simpa using (hf.differentiableAt (hΩ.mem_nhds (hsub (hm 0 (by norm_num))))).hasFDerivAt
      exact h2.comp_hasDerivAt 0 h1
    simpa [c2pi, sub_zero, hder.deriv] using
      (Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable
        Metric.isOpen_ball (Metric.closedBall_subset_ball (by norm_num : (1 : ℝ) < 2))
        hgd (Metric.mem_ball_self zero_lt_one)).symm
  have hcint_f : ∀ x w : E, dist x x₀ < 2 * r → ‖w‖ ≤ r →
      CircleIntegrable (fun ζ => (ζ ^ 2)⁻¹ • f (x + ζ • w)) 0 1 := fun x w hx hw => by
    have hcf : ContinuousOn (fun ζ : ℂ => f (x + ζ • w)) (Metric.sphere 0 1) :=
      hf.continuousOn.comp ((continuous_id.smul continuous_const).const_add x).continuousOn
        fun ζ hζ => hsub (by
          have hn : ‖ζ‖ = 1 := by simpa using hζ
          rw [Metric.mem_ball, dist_eq_norm, show x + ζ • w - x₀ = (x - x₀) + ζ • w by abel]
          refine lt_of_le_of_lt (norm_add_le _ _) ?_
          rw [norm_smul, hn, one_mul, ← dist_eq_norm]; linarith)
    exact (((continuousOn_id.pow 2).inv₀ fun ζ hζ h0 => by
      have hn : ‖ζ‖ = 1 := by simpa using hζ
      have hζ0 : ζ = 0 := sq_eq_zero_iff.mp h0
      rw [hζ0, norm_zero] at hn; norm_num at hn).smul hcf).circleIntegrable
      zero_le_one
  have hfd_bd : ∀ y h : E, dist y x₀ < 2 * r → ‖fderiv ℂ f y h‖ ≤ M / r * ‖h‖ := by
    intro y h hy
    by_cases hh0 : h = 0
    · simp [hh0]
    have hhp : 0 < ‖h‖ := norm_pos_iff.mpr hh0
    let s : ℝ := r / ‖h‖
    have hs : 0 < s := by positivity
    let w : E := (s : ℂ) • h
    have hw : ‖w‖ ≤ r := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
      exact (div_mul_cancel₀ r hhp.ne').le
    have hnb : ‖fderiv ℂ f y w‖ ≤ M := by
      rw [hcau y w hy hw, norm_smul, hc2pi]
      have hib := circleIntegral.norm_integral_le_of_norm_le_const (c := 0) (R := 1)
        (f := fun ζ => (ζ ^ 2)⁻¹ • f (y + ζ • w)) zero_le_one fun ζ hζ => by
          rw [mem_sphere_zero_iff_norm] at hζ
          rw [norm_smul, norm_inv, norm_pow, hζ, one_pow, inv_one, one_mul]
          refine hMbd _ ?_
          rw [Metric.mem_ball, dist_eq_norm, show y + ζ • w - x₀ = (y - x₀) + ζ • w by abel]
          refine lt_of_le_of_lt (norm_add_le _ _) ?_
          rw [norm_smul, hζ, one_mul, ← dist_eq_norm]; linarith
      calc (2 * Real.pi)⁻¹ * _ ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * 1 * M) :=
            mul_le_mul_of_nonneg_left hib (by positivity)
        _ = M := by field_simp [Real.pi_pos.ne']
    have hsw : ‖fderiv ℂ f y w‖ = s * ‖fderiv ℂ f y h‖ := by
      rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    rw [hsw] at hnb
    calc ‖fderiv ℂ f y h‖ = s⁻¹ * (s * ‖fderiv ℂ f y h‖) := by field_simp [hs.ne']
      _ ≤ s⁻¹ * M := mul_le_mul_of_nonneg_left hnb (by positivity)
      _ = M / r * ‖h‖ := by dsimp [s]; field_simp [hr.ne', hhp.ne']
  have hfd_lip : ∀ y₁ y₂ h : E, dist y₁ x₀ < 3 * r / 2 → dist y₁ y₂ < r / 8 →
      ‖(fderiv ℂ f y₂ - fderiv ℂ f y₁) h‖ ≤ 32 * M / r ^ 2 * dist y₁ y₂ * ‖h‖ := by
    intro y₁ y₂ h hy₁ hy12
    by_cases hh0 : h = 0
    · simp [hh0]
    have hhp : 0 < ‖h‖ := norm_pos_iff.mpr hh0
    let s : ℝ := r / (2 * ‖h‖)
    have hs : 0 < s := by positivity
    let w : E := (s : ℂ) • h
    have hw : ‖w‖ = r / 2 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
      dsimp [s]; field_simp [hhp.ne']
    have hy₂ : dist y₂ x₀ < 2 * r := by
      linarith [dist_triangle y₂ y₁ x₀, dist_comm y₁ y₂]
    have hdw : fderiv ℂ f y₂ w - fderiv ℂ f y₁ w = c2pi • circleIntegral
        (fun ζ => (ζ ^ 2)⁻¹ • (f (y₂ + ζ • w) - f (y₁ + ζ • w))) 0 1 := by
      rw [hcau y₂ w hy₂ (by linarith), hcau y₁ w (by linarith) (by linarith), ← smul_sub,
        ← circleIntegral.integral_sub (hcint_f y₂ w hy₂ (by linarith))
          (hcint_f y₁ w (by linarith) (by linarith))]
      simp only [smul_sub]
    have hlip_f : ∀ ζ : ℂ, ‖ζ‖ = 1 →
        ‖f (y₂ + ζ • w) - f (y₁ + ζ • w)‖ ≤ 16 * M / r * dist y₁ y₂ := fun ζ hζ => by
      have hz1 : dist (y₁ + ζ • w) x₀ < 2 * r := by
        rw [dist_eq_norm, show y₁ + ζ • w - x₀ = (y₁ - x₀) + ζ • w by abel]
        refine lt_of_le_of_lt (norm_add_le _ _) ?_
        rw [norm_smul, hζ, one_mul, hw, ← dist_eq_norm]; linarith
      have hr2 := holo_second_rem (y := y₁ + ζ • w) (h := y₂ - y₁) (δ := r) (M := M) hr hM
        (hf.mono fun z hz => hsub (by
          rw [Metric.mem_ball] at hz ⊢; linarith [dist_triangle z (y₁ + ζ • w) x₀]))
        (fun z hz => hMbd z (by
          rw [Metric.mem_ball] at hz ⊢; linarith [dist_triangle z (y₁ + ζ • w) x₀]))
        (by rw [← dist_eq_norm, dist_comm]; linarith)
      rw [show y₁ + ζ • w + (y₂ - y₁) = y₂ + ζ • w by abel] at hr2
      have h1b := hfd_bd (y₁ + ζ • w) (y₂ - y₁) hz1
      have htri : ‖f (y₂ + ζ • w) - f (y₁ + ζ • w)‖ ≤
          ‖f (y₂ + ζ • w) - f (y₁ + ζ • w) - fderiv ℂ f (y₁ + ζ • w) (y₂ - y₁)‖ +
          ‖fderiv ℂ f (y₁ + ζ • w) (y₂ - y₁)‖ := by
        simpa using norm_add_le
          (f (y₂ + ζ • w) - f (y₁ + ζ • w) - fderiv ℂ f (y₁ + ζ • w) (y₂ - y₁))
          (fderiv ℂ f (y₁ + ζ • w) (y₂ - y₁))
      have hd : ‖y₂ - y₁‖ = dist y₁ y₂ := by rw [← dist_eq_norm, dist_comm]
      rw [hd] at hr2 h1b
      have h1 : 8 * M / r ^ 2 * dist y₁ y₂ ≤ M / r := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (pow_pos hr 2) hr]
        nlinarith [mul_nonneg hM hr.le]
      have hsq : 8 * M / r ^ 2 * dist y₁ y₂ ^ 2 ≤ M / r * dist y₁ y₂ := by
        simpa [sq, mul_assoc] using mul_le_mul_of_nonneg_right h1 dist_nonneg
      have hnn : 0 ≤ M / r * dist y₁ y₂ := by positivity
      have h16 : 2 * (M / r * dist y₁ y₂) ≤ 16 * M / r * dist y₁ y₂ := by
        calc 2 * (M / r * dist y₁ y₂) ≤ 16 * (M / r * dist y₁ y₂) := by linarith
          _ = 16 * M / r * dist y₁ y₂ := by ring
      linarith
    have hnw : ‖fderiv ℂ f y₂ w - fderiv ℂ f y₁ w‖ ≤ 16 * M / r * dist y₁ y₂ := by
      rw [hdw, norm_smul, hc2pi]
      have hib := circleIntegral.norm_integral_le_of_norm_le_const (c := 0) (R := 1)
        (f := fun ζ => (ζ ^ 2)⁻¹ • (f (y₂ + ζ • w) - f (y₁ + ζ • w)))
        zero_le_one fun ζ hζ => by
          rw [mem_sphere_zero_iff_norm] at hζ
          rw [norm_smul, norm_inv, norm_pow, hζ, one_pow, inv_one, one_mul]
          exact hlip_f ζ hζ
      calc (2 * Real.pi)⁻¹ * _
          ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * 1 * (16 * M / r * dist y₁ y₂)) :=
            mul_le_mul_of_nonneg_left hib (by positivity)
        _ = 16 * M / r * dist y₁ y₂ := by field_simp [Real.pi_pos.ne']
    have hsw : ‖fderiv ℂ f y₂ w - fderiv ℂ f y₁ w‖ =
        s * ‖(fderiv ℂ f y₂ - fderiv ℂ f y₁) h‖ := by
      simp [w, ← smul_sub, norm_smul, abs_of_pos hs]
    rw [hsw] at hnw
    calc ‖(fderiv ℂ f y₂ - fderiv ℂ f y₁) h‖
        = s⁻¹ * (s * ‖(fderiv ℂ f y₂ - fderiv ℂ f y₁) h‖) := by field_simp [hs.ne']
      _ ≤ s⁻¹ * (16 * M / r * dist y₁ y₂) := mul_le_mul_of_nonneg_left hnw (by positivity)
      _ = 32 * M / r ^ 2 * dist y₁ y₂ * ‖h‖ := by dsimp [s]; field_simp [hr.ne', hhp.ne']; ring
  let Bfn (h v : E) : F := open Classical in
    if v = 0 then 0
    else
      let s : ℝ := r / ‖v‖
      ((s⁻¹ : ℝ) : ℂ) • c2pi •
        circleIntegral (fun ζ => (ζ ^ 2)⁻¹ • fderiv ℂ f (x₀ + ζ • ((s : ℂ) • v)) h) 0 1
  have hBint : ∀ w h : E, ‖w‖ ≤ r →
      CircleIntegrable (fun ζ => (ζ ^ 2)⁻¹ • fderiv ℂ f (x₀ + ζ • w) h) 0 1 := fun w h hw => by
    have hcf : ContinuousOn (fun ζ : ℂ => fderiv ℂ f (x₀ + ζ • w) h)
        (Metric.sphere 0 1) := fun ζ hζ => by
      have hn : ‖ζ‖ = 1 := by simpa using hζ
      refine Metric.continuousWithinAt_iff.mpr fun ε hε => ?_
      by_cases h0 : w = 0
      · exact ⟨1, zero_lt_one, fun _ _ _ => by simp [h0, hε]⟩
      have hwp : 0 < ‖w‖ := norm_pos_iff.mpr h0
      let C : ℝ := 32 * M / r ^ 2 * ‖w‖ * ‖h‖ + 1
      have hCp : 0 < C := by positivity
      refine ⟨min (r / 8 / ‖w‖) (ε / C), lt_min (by positivity) (by positivity),
        fun ζ' _ hd => ?_⟩
      have hd1 : dist ζ ζ' < r / 8 / ‖w‖ := by
        rw [dist_comm]; exact lt_of_lt_of_le hd (min_le_left _ _)
      have hd2 : dist ζ ζ' < ε / C := by
        rw [dist_comm]; exact lt_of_lt_of_le hd (min_le_right _ _)
      have hdy : dist (x₀ + ζ • w) (x₀ + ζ' • w) = dist ζ ζ' * ‖w‖ := by
        simp [dist_eq_norm, ← sub_smul, norm_smul]
      have hlip := hfd_lip (x₀ + ζ • w) (x₀ + ζ' • w) h
        (by rw [dist_self_add_left, norm_smul, hn, one_mul]; linarith)
        (by rw [hdy]; exact (lt_div_iff₀ hwp).mp hd1)
      rw [hdy] at hlip
      rw [dist_eq_norm]
      exact hlip.trans_lt (lt_of_le_of_lt
        (by dsimp [C]; nlinarith [dist_nonneg (x := ζ) (y := ζ')]) ((lt_div_iff₀ hCp).mp hd2))
    exact (((continuousOn_id.pow 2).inv₀ fun ζ hζ h0 => by
      have hn : ‖ζ‖ = 1 := by simpa using hζ
      have hζ0 : ζ = 0 := sq_eq_zero_iff.mp h0
      rw [hζ0, norm_zero] at hn; norm_num at hn).smul hcf).circleIntegrable
      zero_le_one
  have hB_bound : ∀ h v : E, ‖Bfn h v‖ ≤ M / r ^ 2 * ‖h‖ * ‖v‖ := fun h v => by
    by_cases hv : v = 0
    · simp [Bfn, hv]
    have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let s : ℝ := r / ‖v‖
    have hs : 0 < s := by positivity
    dsimp only [Bfn]; rw [if_neg hv, norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hs), hc2pi]
    have hib := circleIntegral.norm_integral_le_of_norm_le_const (c := 0) (R := 1)
      (f := fun ζ => (ζ ^ 2)⁻¹ • fderiv ℂ f (x₀ + ζ • ((s : ℂ) • v)) h)
      zero_le_one fun ζ hζ => by
        rw [mem_sphere_zero_iff_norm] at hζ
        rw [norm_smul, norm_inv, norm_pow, hζ, one_pow, inv_one, one_mul]
        refine hfd_bd _ h ?_
        rw [dist_self_add_left, norm_smul, hζ, one_mul, norm_smul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hs, div_mul_cancel₀ r hvp.ne']
        linarith
    calc s⁻¹ * ((2 * Real.pi)⁻¹ * _)
        ≤ s⁻¹ * ((2 * Real.pi)⁻¹ * (2 * Real.pi * 1 * (M / r * ‖h‖))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hib (by positivity)) (by positivity)
      _ = M / r ^ 2 * ‖h‖ * ‖v‖ := by
          dsimp [s]; field_simp [Real.pi_pos.ne', hr.ne', hvp.ne']
  have hB_rem : ∀ h v : E, ‖h‖ < r / 4 →
      ‖fderiv ℂ f (x₀ + h) v - fderiv ℂ f x₀ v - Bfn h v‖ ≤
        8 * M / r ^ 3 * ‖h‖ ^ 2 * ‖v‖ := fun h v hh => by
    by_cases hv : v = 0
    · simp [Bfn, hv]
    have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let s : ℝ := r / ‖v‖
    have hs : 0 < s := by positivity
    let w : E := (s : ℂ) • v
    have hw : ‖w‖ ≤ r := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
      exact (div_mul_cancel₀ r hvp.ne').le
    have hkh : dist (x₀ + h) x₀ < 2 * r := by rw [dist_self_add_left]; linarith
    have hx00 : dist x₀ x₀ < 2 * r := by simp [hr]
    have heq : fderiv ℂ f (x₀ + h) w - fderiv ℂ f x₀ w -
        c2pi • circleIntegral (fun ζ => (ζ ^ 2)⁻¹ • fderiv ℂ f (x₀ + ζ • w) h) 0 1 =
        c2pi • circleIntegral (fun ζ => (ζ ^ 2)⁻¹ •
          (f (x₀ + ζ • w + h) - f (x₀ + ζ • w) - fderiv ℂ f (x₀ + ζ • w) h)) 0 1 := by
      rw [hcau (x₀ + h) w hkh hw, hcau x₀ w hx00 hw, ← smul_sub, ← smul_sub,
        ← circleIntegral.integral_sub (hcint_f (x₀ + h) w hkh hw) (hcint_f x₀ w hx00 hw)]
      have h10 : CircleIntegrable
          (fun ζ => (ζ ^ 2)⁻¹ • f (x₀ + h + ζ • w) - (ζ ^ 2)⁻¹ • f (x₀ + ζ • w)) 0 1 :=
        (hcint_f (x₀ + h) w hkh hw).sub (hcint_f x₀ w hx00 hw)
      rw [← circleIntegral.integral_sub h10 (hBint w h hw)]
      exact congrArg (c2pi • circleIntegral · 0 1)
        (funext fun ζ => by simp [smul_sub, add_right_comm x₀ h])
    have hnb : ‖fderiv ℂ f (x₀ + h) w - fderiv ℂ f x₀ w -
        c2pi • circleIntegral (fun ζ => (ζ ^ 2)⁻¹ • fderiv ℂ f (x₀ + ζ • w) h) 0 1‖ ≤
        8 * M / r ^ 2 * ‖h‖ ^ 2 := by
      rw [heq, norm_smul, hc2pi]
      have hib := circleIntegral.norm_integral_le_of_norm_le_const (c := 0) (R := 1)
        (f := fun ζ => (ζ ^ 2)⁻¹ •
          (f (x₀ + ζ • w + h) - f (x₀ + ζ • w) - fderiv ℂ f (x₀ + ζ • w) h))
        zero_le_one fun ζ hζ => by
          rw [mem_sphere_zero_iff_norm] at hζ
          rw [norm_smul, norm_inv, norm_pow, hζ, one_pow, inv_one, one_mul]
          have hdz : dist (x₀ + ζ • w) x₀ ≤ r := by
            rw [dist_self_add_left, norm_smul, hζ, one_mul]; exact hw
          exact holo_second_rem hr hM
            (hf.mono fun z hz => hsub (by
              rw [Metric.mem_ball] at hz ⊢; linarith [dist_triangle z (x₀ + ζ • w) x₀]))
            (fun z hz => hMbd z (by
              rw [Metric.mem_ball] at hz ⊢; linarith [dist_triangle z (x₀ + ζ • w) x₀])) hh
      calc (2 * Real.pi)⁻¹ * _
          ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * 1 * (8 * M / r ^ 2 * ‖h‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hib (by positivity)
        _ = 8 * M / r ^ 2 * ‖h‖ ^ 2 := by field_simp [Real.pi_pos.ne']
    have hfac : fderiv ℂ f (x₀ + h) v - fderiv ℂ f x₀ v - Bfn h v =
        ((s⁻¹ : ℝ) : ℂ) • (fderiv ℂ f (x₀ + h) w - fderiv ℂ f x₀ w -
          c2pi • circleIntegral (fun ζ => (ζ ^ 2)⁻¹ • fderiv ℂ f (x₀ + ζ • w) h) 0 1) := by
      have hsi : ((s⁻¹ : ℝ) : ℂ) * (s : ℂ) = 1 := by
        rw [Complex.ofReal_inv]; exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hs.ne')
      have hw1 : ((s⁻¹ : ℝ) : ℂ) • fderiv ℂ f (x₀ + h) w = fderiv ℂ f (x₀ + h) v := by
        rw [map_smul, ← smul_assoc, smul_eq_mul, hsi, one_smul]
      have hw0 : ((s⁻¹ : ℝ) : ℂ) • fderiv ℂ f x₀ w = fderiv ℂ f x₀ v := by
        rw [map_smul, ← smul_assoc, smul_eq_mul, hsi, one_smul]
      rw [smul_sub, smul_sub, hw1, hw0]
      dsimp only [Bfn]; rw [if_neg hv]
    rw [hfac, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
    calc s⁻¹ * _ ≤ s⁻¹ * (8 * M / r ^ 2 * ‖h‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hnb (by positivity)
      _ = 8 * M / r ^ 3 * ‖h‖ ^ 2 * ‖v‖ := by dsimp [s]; field_simp [hr.ne', hvp.ne']
  have hB_smul_l : ∀ (c : ℂ) (h v : E), Bfn (c • h) v = c • Bfn h v := fun c h v => by
    by_cases hv : v = 0
    · simp [Bfn, hv]
    dsimp only [Bfn]; rw [if_neg hv, if_neg hv]
    simp_rw [map_smul, smul_comm _ c]
    rw [circleIntegral.integral_smul, smul_comm _ c, smul_comm _ c]
  have hB_add_l : ∀ h₁ h₂ v : E, Bfn (h₁ + h₂) v = Bfn h₁ v + Bfn h₂ v := fun h₁ h₂ v => by
    by_cases hv : v = 0
    · simp [Bfn, hv]
    let s : ℝ := r / ‖v‖
    have hs : 0 < s := div_pos hr (norm_pos_iff.mpr hv)
    have hw : ‖(s : ℂ) • v‖ ≤ r := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
      exact (div_mul_cancel₀ r (norm_pos_iff.mpr hv).ne').le
    dsimp only [Bfn]; rw [if_neg hv, if_neg hv, if_neg hv]
    simp_rw [map_add, smul_add]
    rw [circleIntegral.integral_add (hBint _ h₁ hw) (hBint _ h₂ hw), smul_add, smul_add]
  have hzero_of_sq : ∀ (D : F) (h : E) (S : ℝ), 0 ≤ S →
      (∀ η : ℝ, 0 < η → ‖(η : ℂ) • h‖ < r / 4 →
        η * ‖D‖ ≤ 8 * M / r ^ 3 * ‖(η : ℂ) • h‖ ^ 2 * S) → D = 0 := by
    intro D h S hS hle
    refine norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg D))
    rw [zero_add]
    let C : ℝ := 8 * M / r ^ 3 * ‖h‖ ^ 2 * S + 1
    let η : ℝ := min (r / (8 * (‖h‖ + 1))) (ε / C)
    have hη : 0 < η := lt_min (by positivity) (by positivity)
    have hk : ‖(η : ℂ) • h‖ < r / 4 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
      have h1 : η ≤ r / (8 * (‖h‖ + 1)) := min_le_left _ _
      calc η * ‖h‖ ≤ r / (8 * (‖h‖ + 1)) * (‖h‖ + 1) := by nlinarith [norm_nonneg h]
        _ = r / 8 := by field_simp [show ‖h‖ + 1 ≠ 0 by positivity]
        _ < r / 4 := by linarith
    have hb := hle η hη hk
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη, mul_pow] at hb
    have hnb : η * ‖D‖ ≤ η * (η * C) := by dsimp [C]; nlinarith
    have h2 : η ≤ ε / C := min_le_right _ _
    exact (le_of_mul_le_mul_left hnb hη).trans (by
      calc η * C ≤ ε / C * C := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = ε := div_mul_cancel₀ ε (by positivity))
  have hB_add_r : ∀ h v₁ v₂ : E, Bfn h (v₁ + v₂) = Bfn h v₁ + Bfn h v₂ := fun h v₁ v₂ => by
    suffices h0 : Bfn h (v₁ + v₂) - (Bfn h v₁ + Bfn h v₂) = 0 from sub_eq_zero.mp h0
    refine hzero_of_sq _ h (‖v₁ + v₂‖ + ‖v₁‖ + ‖v₂‖) (by positivity) fun η hη hk => ?_
    have heq : (η : ℂ) • (Bfn h (v₁ + v₂) - (Bfn h v₁ + Bfn h v₂)) =
        ((fderiv ℂ f (x₀ + (η : ℂ) • h) v₁ - fderiv ℂ f x₀ v₁ - Bfn ((η : ℂ) • h) v₁) +
         (fderiv ℂ f (x₀ + (η : ℂ) • h) v₂ - fderiv ℂ f x₀ v₂ - Bfn ((η : ℂ) • h) v₂)) -
        (fderiv ℂ f (x₀ + (η : ℂ) • h) (v₁ + v₂) - fderiv ℂ f x₀ (v₁ + v₂) -
          Bfn ((η : ℂ) • h) (v₁ + v₂)) := by
      simp only [hB_smul_l, map_add, smul_sub, smul_add]; abel
    have h0 := (congrArg norm heq).le.trans
      ((norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _))
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη] at h0
    linarith [hB_rem ((η : ℂ) • h) (v₁ + v₂) hk, hB_rem ((η : ℂ) • h) v₁ hk,
      hB_rem ((η : ℂ) • h) v₂ hk]
  have hB_smul_r : ∀ (h : E) (c : ℂ) (v : E), Bfn h (c • v) = c • Bfn h v := fun h c v => by
    suffices h0 : Bfn h (c • v) - c • Bfn h v = 0 from sub_eq_zero.mp h0
    refine hzero_of_sq _ h (‖c • v‖ + ‖c‖ * ‖v‖) (by positivity) fun η hη hk => ?_
    have heq : (η : ℂ) • (Bfn h (c • v) - c • Bfn h v) =
        c • (fderiv ℂ f (x₀ + (η : ℂ) • h) v - fderiv ℂ f x₀ v - Bfn ((η : ℂ) • h) v) -
        (fderiv ℂ f (x₀ + (η : ℂ) • h) (c • v) - fderiv ℂ f x₀ (c • v) -
          Bfn ((η : ℂ) • h) (c • v)) := by
      simp only [hB_smul_l, map_smul, smul_sub, smul_comm (η : ℂ) c]; abel
    have h0 := (congrArg norm heq).le.trans (norm_sub_le _ _)
    rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη] at h0
    have r1 := hB_rem ((η : ℂ) • h) (c • v) hk
    have r2 := mul_le_mul_of_nonneg_left (hB_rem ((η : ℂ) • h) v hk) (norm_nonneg c)
    nlinarith
  let Bclm1 (h : E) : E →L[ℂ] F := LinearMap.mkContinuous
    { toFun := Bfn h, map_add' := hB_add_r h, map_smul' := hB_smul_r h }
    (M / r ^ 2 * ‖h‖) (hB_bound h)
  let B : E →L[ℂ] E →L[ℂ] F := LinearMap.mkContinuous
    { toFun := Bclm1
      map_add' := fun h₁ h₂ => ContinuousLinearMap.ext fun v => hB_add_l h₁ h₂ v
      map_smul' := fun c h => ContinuousLinearMap.ext fun v => hB_smul_l c h v }
    (M / r ^ 2) fun h => ContinuousLinearMap.opNorm_le_bound _ (by positivity) (hB_bound h)
  have hfd : HasFDerivAt (fderiv ℂ f) B x₀ := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.IsBigO.trans_isLittleO (g := fun h : E => ‖h‖ ^ 2) ?_ ?_
    · refine Asymptotics.isBigO_iff.mpr ⟨8 * M / r ^ 3, ?_⟩
      filter_upwards [Metric.ball_mem_nhds (0 : E) (by positivity : 0 < r / 4)] with h hh
      rw [Metric.mem_ball, dist_zero_right] at hh
      rw [Real.norm_of_nonneg (sq_nonneg ‖h‖)]
      exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => hB_rem h v hh)
    · refine Asymptotics.isLittleO_iff.mpr fun c hc => ?_
      filter_upwards [Metric.ball_mem_nhds (0 : E) hc] with h hh
      rw [Metric.mem_ball, dist_zero_right] at hh
      rw [Real.norm_of_nonneg (sq_nonneg ‖h‖), sq]
      exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
  exact hfd.differentiableAt.differentiableWithinAt

lemma contDiffOn_nat_of_holomorphic : ∀ (m : ℕ) {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {f : E → F} {Ω : Set E},
    IsOpen Ω → DifferentiableOn ℂ f Ω → ContDiffOn ℂ (m : ℕ) f Ω
  | 0, _, _, _, _, _, _, _, _, _, _, hf => contDiffOn_zero.mpr hf.continuousOn
  | m + 1, _, _, _, _, _, _, _, _, _, hΩ, hf =>
    (contDiffOn_succ_iff_fderiv_of_isOpen hΩ).mpr
      ⟨hf, by simp,
       contDiffOn_nat_of_holomorphic m hΩ (differentiableOn_fderiv_of_holomorphic hΩ hf)⟩

lemma contDiffOn_of_holomorphic {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {n : ℕ∞} {f : E → F} {Ω : Set E} (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω) :
    ContDiffOn ℂ n f Ω :=
  (contDiffOn_infty.mpr fun m => contDiffOn_nat_of_holomorphic m hΩ hf).of_le
    (WithTop.coe_le_coe.mpr le_top)

/-- Hadamard's lemma for holomorphic germs on `ℂ^4`: if `f` is holomorphic near `0` and
`f 0 = 0`, then `f(z) = ∑ i, z_i h_i(z)` with each `h_i` holomorphic near `0`. -/
lemma mem_maxIdeal4_iff (γ : HGerm4) : γ ∈ maxIdeal4 ↔ ev0 γ = 0 := by
  constructor
  · intro hγ
    refine Submodule.span_induction (fun x hx => ?_) rfl
      (fun _ _ _ _ ha hb => by rw [map_add, ha, hb, add_zero])
      (fun a _ _ hb => by change ev0 (a * _) = 0; rw [map_mul, hb, mul_zero]) hγ
    rcases hx with ⟨i, rfl⟩
    rfl
  · intro h0ev
    rcases γ with ⟨_, Ω, f, hΩ, h0, hf, rfl⟩
    have hf0 : f 0 = 0 := h0ev
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ 0 h0
    let hc : ContDiffOn ℂ 2 f Ω := contDiffOn_of_holomorphic hΩ hf
    have hfd_diff : DifferentiableOn ℂ (fderiv ℂ f) Ω := fun z hz =>
      (((hc.contDiffAt (hΩ.mem_nhds hz)).fderiv_right (m := 1) (by norm_num)).differentiableAt
        one_ne_zero).differentiableWithinAt
    have hfd_cont : ContinuousOn (fderiv ℂ f) Ω := hfd_diff.continuousOn
    let hi_fn (i : Fin 4) (z : CAff 4) : ℂ :=
      ∫ t in Set.Ioc (0 : ℝ) 1, fderiv ℂ f ((t : ℂ) • z) (Pi.single i (1 : ℂ))
    have hseg : ∀ {ρ : ℝ}, ρ ≤ r → ∀ z ∈ Metric.ball (0 : CAff 4) ρ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (t : ℂ) • z ∈ Metric.ball (0 : CAff 4) ρ := by
      intro ρ _ z hz t ht
      rw [Metric.mem_ball, dist_zero_right] at hz ⊢
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg z) ht.2) hz
    have hhi_diff : ∀ i : Fin 4, DifferentiableOn ℂ (hi_fn i) (Metric.ball 0 (r / 2)) := by
      intro i z₀ hz₀
      refine DifferentiableAt.differentiableWithinAt ?_
      let d : ℝ := (r / 2 - ‖z₀‖) / 2
      have hz₀n : ‖z₀‖ < r / 2 := by simpa using Metric.mem_ball.mp hz₀
      have hd : 0 < d := by positivity
      let g (i : Fin 4) (w : CAff 4) : ℂ := fderiv ℂ f w (Pi.single i 1)
      let evi : (CAff 4 →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ (Pi.single i 1)
      have hg_diff : DifferentiableOn ℂ (g i) Ω := fun w hw =>
        (evi.differentiableAt.comp w (hfd_diff.differentiableAt (hΩ.mem_nhds
            hw))).differentiableWithinAt
      have hg_cd : ContDiffOn ℂ 2 (g i) Ω := contDiffOn_of_holomorphic hΩ hg_diff
      have hgd_cont : ContinuousOn (fderiv ℂ (g i)) Ω :=
        hg_cd.continuousOn_fderiv_of_isOpen hΩ (by norm_num)
      let K : Set (CAff 4) := Metric.closedBall 0 (r / 2)
      have hKsub : K ⊆ Ω := fun w hw =>
        hball (lt_of_le_of_lt (Metric.mem_closedBall.mp hw) (half_lt_self hr))
      obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ w ∈ K, ‖fderiv ℂ (g i) w‖ ≤ B := by
        obtain ⟨wm, hwm, hmax⟩ := (isCompact_closedBall (0 : CAff 4) (r / 2)).exists_isMaxOn
          ⟨0, Metric.mem_closedBall_self (le_of_lt (half_pos hr))⟩
          (continuous_norm.comp_continuousOn (hgd_cont.mono hKsub))
        exact ⟨‖fderiv ℂ (g i) wm‖, fun w hw => hmax hw⟩
      have hball_sub : ∀ z ∈ Metric.ball z₀ d, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
          (t : ℂ) • z ∈ K := by
        intro z hz t ht
        have hzn : ‖z‖ < r / 2 := by
          have h1 : ‖z - z₀‖ < (r / 2 - ‖z₀‖) / 2 := by
              simpa [d, dist_eq_norm] using Metric.mem_ball.mp hz
          have h2 : ‖z‖ ≤ ‖z₀‖ + ‖z - z₀‖ := by simpa using norm_add_le z₀ (z - z₀)
          linarith
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt ht.1)]
        exact le_of_lt (lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg z) ht.2) hzn)
      let F' (z : CAff 4) (t : ℝ) : CAff 4 →L[ℂ] ℂ :=
        (t : ℂ) • fderiv ℂ (g i) ((t : ℂ) • z)
      have hcont_t : ∀ z ∈ Metric.ball (0 : CAff 4) (r / 2),
          ContinuousOn (fun t : ℝ => g i ((t : ℂ) • z)) (Set.Icc 0 1) := fun z hz =>
        hg_diff.continuousOn.comp
          ((Complex.continuous_ofReal.smul continuous_const).continuousOn)
          fun t ht => hball (lt_trans (Metric.mem_ball.mp (hseg (half_le_self hr.le) z hz t ht))
            (half_lt_self hr))
      have hcont_F' : ContinuousOn (F' z₀) (Set.Icc 0 1) :=
        Complex.continuous_ofReal.continuousOn.smul
          (hgd_cont.comp ((Complex.continuous_ofReal.smul continuous_const).continuousOn)
            fun t ht =>
                hball (lt_trans (Metric.mem_ball.mp (hseg (half_le_self hr.le) z₀ hz₀ t ht))
              (half_lt_self hr)))
      let μ01 : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)
      have hhas : ∀ᵐ (t : ℝ) ∂μ01,
          ∀ z ∈ Metric.ball z₀ d, HasFDerivAt (fun x => g i ((t : ℂ) • x)) (F' z t) z := by
        filter_upwards [MeasureTheory.ae_restrict_mem (μ := MeasureTheory.volume) (s :=
            Set.Ioc (0 : ℝ) 1) measurableSet_Ioc] with t ht z hz
        have hw : (t : ℂ) • z ∈ Ω := hKsub (hball_sub z hz t ht)
        have h1 : HasFDerivAt (g i) (fderiv ℂ (g i) ((t : ℂ) • z)) ((t : ℂ) • z) :=
          (hg_diff.differentiableAt (hΩ.mem_nhds hw)).hasFDerivAt
        let lclm : CAff 4 →L[ℂ] CAff 4 := (t : ℂ) • ContinuousLinearMap.id ℂ (CAff 4)
        have h2 : HasFDerivAt (fun x : CAff 4 => (t : ℂ) • x) lclm z := lclm.hasFDerivAt
        have h3 := h1.comp z h2
        have heqL : (fderiv ℂ (g i) ((t : ℂ) • z)).comp lclm = F' z t := by
          ext v; simp [lclm, F']
        rwa [heqL] at h3
      have hbd : ∀ᵐ (t : ℝ) ∂μ01,
          ∀ z ∈ Metric.ball z₀ d, ‖F' z t‖ ≤ |B| := by
        filter_upwards [MeasureTheory.ae_restrict_mem (μ := MeasureTheory.volume) (s :=
            Set.Ioc (0 : ℝ) 1) measurableSet_Ioc] with t ht z hz
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht.1)]
        calc
          t * ‖fderiv ℂ (g i) ((t : ℂ) • z)‖ ≤ 1 * |B| :=
            mul_le_mul ht.2 (le_trans (hB _ (hball_sub z hz t ht)) (le_abs_self B))
              (norm_nonneg _) zero_le_one
          _ = |B| := one_mul _
      exact (hasFDerivAt_integral_of_dominated_of_fderiv_le
        (μ := μ01)
        (F := fun z (t : ℝ) => g i ((t : ℂ) • z)) (F' := F') (bound := fun _ : ℝ => |B|)
        (Metric.ball_mem_nhds z₀ hd)
        (Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ hd) fun z hz => by
          have hzb : z ∈ Metric.ball (0 : CAff 4) (r / 2) := by
            rw [Metric.mem_ball, dist_zero_right]
            have h1 : ‖z - z₀‖ < (r / 2 - ‖z₀‖) / 2 := by
                simpa [d, dist_eq_norm] using Metric.mem_ball.mp hz
            have h2 : ‖z‖ ≤ ‖z₀‖ + ‖z - z₀‖ := by simpa using norm_add_le z₀ (z - z₀)
            linarith
          exact ((hcont_t z hzb).integrableOn_Icc.mono_set
              Set.Ioc_subset_Icc_self).aestronglyMeasurable)
        ((hcont_t z₀ hz₀).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        ((hcont_F'.aestronglyMeasurable_of_isCompact isCompact_Icc measurableSet_Icc).mono_set
            Set.Ioc_subset_Icc_self)
        hbd (MeasureTheory.integrableOn_const (hs := by
            rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
        hhas).differentiableAt
    have hftc : ∀ z ∈ Metric.ball (0 : CAff 4) (r / 2),
        f z = ∑ i : Fin 4, z i * hi_fn i z := by
      intro z hz
      have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ => f ((s : ℂ) • z))
            (∑ i : Fin 4, z i * fderiv ℂ f ((t : ℂ) • z) (Pi.single i 1)) t := by
        intro t ht
        have hw : (t : ℂ) • z ∈ Ω :=
          hball (lt_trans (Metric.mem_ball.mp (hseg (half_le_self hr.le) z hz t ht))
            (half_lt_self hr))
        have h1 : HasFDerivAt f (fderiv ℂ f ((t : ℂ) • z)) ((t : ℂ) • z) :=
          (hf.differentiableAt (hΩ.mem_nhds hw)).hasFDerivAt
        have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) • z) z t := by
          rw [hasDerivAt_pi]; intro k
          have hof : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t :=
            Complex.ofRealCLM.hasDerivAt (x := t)
          have hm := hof.mul_const (z k)
          rw [one_mul] at hm; exact hm
        have hcomp : HasDerivAt (fun s : ℝ => f ((s : ℂ) • z))
            ((fderiv ℂ f ((t : ℂ) • z)).restrictScalars ℝ z) t :=
          HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) t (h1.restrictScalars ℝ) h2
        have hzeq : fderiv ℂ f ((t : ℂ) • z) z =
            ∑ i : Fin 4, z i * fderiv ℂ f ((t : ℂ) • z) (Pi.single i 1) := by
          have hz_sum : z = ∑ i : Fin 4, z i • Pi.single i (1 : ℂ) := by
            ext k; simp [Pi.single_apply]
          let Lz := fderiv ℂ f ((t : ℂ) • z)
          calc Lz z = Lz (∑ i : Fin 4, z i • Pi.single i (1 : ℂ)) := congrArg Lz hz_sum
            _ = ∑ i : Fin 4, Lz (z i • Pi.single i (1 : ℂ)) := map_sum Lz _ _
            _ = ∑ i : Fin 4, z i * Lz (Pi.single i 1) :=
              Finset.sum_congr rfl fun i _ => by rw [Lz.map_smul, smul_eq_mul]
        change HasDerivAt _ (fderiv ℂ f ((t : ℂ) • z) z) t at hcomp
        rwa [hzeq] at hcomp
      have hcont_i : ∀ i : Fin 4, ContinuousOn
          (fun t : ℝ => fderiv ℂ f ((t : ℂ) • z) (Pi.single i 1)) (Set.Icc 0 1) := fun i =>
        (((ContinuousLinearMap.apply ℂ ℂ (Pi.single i (1 : ℂ)) : (CAff 4 →L[ℂ] ℂ) →L[ℂ]
            ℂ)).continuous.comp_continuousOn
          (hfd_cont.comp ((Complex.continuous_ofReal.smul continuous_const).continuousOn)
            fun t ht => hball (lt_trans (Metric.mem_ball.mp (hseg (half_le_self hr.le) z hz t ht))
              (half_lt_self hr))))
      have hint_i : ∀ i : Fin 4, IntervalIntegrable
          (fun t : ℝ => fderiv ℂ f ((t : ℂ) • z) (Pi.single i 1)) MeasureTheory.volume 0 1 :=
        fun i => (hcont_i i).intervalIntegrable_of_Icc zero_le_one
      have hint_sum : IntervalIntegrable
          (fun t : ℝ => ∑ i : Fin 4, z i * fderiv ℂ f ((t : ℂ) • z) (Pi.single i 1))
          MeasureTheory.volume 0 1 :=
        IntervalIntegrable.sum Finset.univ fun i _ => (hint_i i).const_mul (z i)
      have heq_int := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
        (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
        (fun t ht => hderiv t ⟨le_of_lt ht.1, le_of_lt ht.2⟩) hint_sum
      simp only [Complex.ofReal_one, one_smul, Complex.ofReal_zero, zero_smul, hf0,
        sub_zero] at heq_int
      rw [← heq_int, intervalIntegral.integral_finsetSum fun i _ => (hint_i i).const_mul (z i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one]
    let γi (i : Fin 4) : HGerm4 :=
      mkHolGerm (hi_fn i) Metric.isOpen_ball (hhi_diff i) 0 (Metric.mem_ball_self (half_pos hr))
    have hgerm_eq : (⟨(f : Filter.Germ (𝓝 (0 : CAff 4)) ℂ), Ω, f, hΩ, h0, hf, rfl⟩ : HGerm4) =
        ∑ i : Fin 4, γi i * coordGerm i := by
      apply Subtype.ext
      change (f : Filter.Germ (𝓝 (0 : CAff 4)) ℂ) =
        ((Subalgebra.val _ : HGerm4 →ₐ[ℂ] _) (∑ i : Fin 4, γi i * coordGerm i))
      rw [map_sum]
      simp only [map_mul]
      change (f : Filter.Germ (𝓝 (0 : CAff 4)) ℂ) =
        ∑ i : Fin 4, ((hi_fn i : Filter.Germ (𝓝 (0 : CAff 4)) ℂ) * ((fun z : CAff 4 =>
            z i) : Filter.Germ (𝓝 (0 : CAff 4)) ℂ))
      simp only [Fin.sum_univ_four]
      refine Filter.Germ.coe_eq.mpr ?_
      filter_upwards [Metric.ball_mem_nhds (0 : CAff 4) (half_pos hr)] with z hz
      change f z = hi_fn 0 z * z 0 + hi_fn 1 z * z 1 + hi_fn 2 z * z 2 + hi_fn 3 z * z 3
      rw [hftc z hz, Fin.sum_univ_four]; ring
    rw [hgerm_eq]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

lemma taylor_mod_maxIdeal4_pow : ∀ (d : ℕ) (γ : HGerm4),
    ∃ P : MvPolynomial (Fin 4) ℂ, γ - polyToGerm P ∈ maxIdeal4 ^ (d + 1)
  | 0, γ => by
    refine ⟨MvPolynomial.C (ev0 γ), ?_⟩
    rw [pow_one, mem_maxIdeal4_iff, map_sub, polyToGerm, MvPolynomial.aeval_C]
    exact sub_self (ev0 γ)
  | d + 1, γ => by
    have h0 : γ - polyToGerm (MvPolynomial.C (ev0 γ)) ∈ maxIdeal4 := by
      rw [mem_maxIdeal4_iff, map_sub, polyToGerm, MvPolynomial.aeval_C]
      exact sub_self (ev0 γ)
    have hsub : ∀ x ∈ maxIdeal4, ∃ P : MvPolynomial (Fin 4) ℂ,
        x - polyToGerm P ∈ maxIdeal4 ^ (d + 2) := by
      intro x hx
      refine Submodule.span_induction (p := fun x _ => ∃ P : MvPolynomial (Fin 4) ℂ,
          x - polyToGerm P ∈ maxIdeal4 ^ (d + 2))
        (fun g hg => ?_) ⟨0, by simp⟩
        (fun a b _ _ ⟨Pa, ha⟩ ⟨Pb, hb⟩ => ⟨Pa + Pb, by
          have : a + b - polyToGerm (Pa + Pb) = (a - polyToGerm Pa) + (b - polyToGerm Pb) := by
            rw [map_add]; ring
          rw [this]; exact Ideal.add_mem _ ha hb⟩)
        (fun a x hxm hx' => ?_) hx
      · rcases hg with ⟨i, rfl⟩
        exact ⟨MvPolynomial.X i, by simp [polyToGerm]⟩
      · rcases hx' with ⟨Px, hPx⟩
        obtain ⟨Pa, hPa⟩ := taylor_mod_maxIdeal4_pow d a
        refine ⟨Pa * Px, ?_⟩
        have hpx_mem : polyToGerm Px ∈ maxIdeal4 := by
          have h1 : x ∈ maxIdeal4 := by
            have : x - polyToGerm Px ∈ maxIdeal4 :=
              Ideal.pow_le_self (by omega) hPx
            exact hxm
          have h2 : x - polyToGerm Px ∈ maxIdeal4 :=
            Ideal.pow_le_self (by omega) hPx
          have : polyToGerm Px = x - (x - polyToGerm Px) := by ring
          rw [this]; exact Ideal.sub_mem _ h1 h2
        have hdecomp : a * x - polyToGerm (Pa * Px) =
            a * (x - polyToGerm Px) + (a - polyToGerm Pa) * polyToGerm Px := by
          rw [map_mul]; ring
        change a * x - polyToGerm (Pa * Px) ∈ _
        rw [hdecomp]
        refine Ideal.add_mem _ (Ideal.mul_mem_left _ a hPx) ?_
        rw [show d + 2 = (d + 1) + 1 from rfl, pow_succ]
        exact Ideal.mul_mem_mul hPa hpx_mem
    obtain ⟨Q, hQ⟩ := hsub _ h0
    refine ⟨MvPolynomial.C (ev0 γ) + Q, ?_⟩
    have : γ - polyToGerm (MvPolynomial.C (ev0 γ) + Q) =
        γ - polyToGerm (MvPolynomial.C (ev0 γ)) - polyToGerm Q := by
      rw [map_add]; ring
    rw [this]; exact hQ

/-- Partial derivative `∂_i` as a `ℂ`-derivation on `𝒪_{ℂ^4, 0}`. -/
noncomputable def pderivFn (i : Fin 4) (f : CAff 4 → ℂ) (z : CAff 4) : ℂ :=
  fderiv ℂ f z (Pi.single i (1 : ℂ))

lemma differentiableOn_pderivFn (i : Fin 4) {f : CAff 4 → ℂ} {Ω : Set (CAff 4)}
    (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω) :
    DifferentiableOn ℂ (pderivFn i f) Ω := by
  have hc : ContDiffOn ℂ 2 f Ω := contDiffOn_of_holomorphic hΩ hf
  let evi : (CAff 4 →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ (Pi.single i 1)
  exact fun z hz =>
    (evi.differentiableAt.comp z
      (((hc.contDiffAt (hΩ.mem_nhds hz)).fderiv_right (m := 1) (by norm_num)).differentiableAt
        one_ne_zero)).differentiableWithinAt

noncomputable def pderivGerm (i : Fin 4) : HGerm4 →ₗ[ℂ] HGerm4 where
  toFun γ :=
    let Ω := Classical.choose γ.2
    let f := Classical.choose (Classical.choose_spec γ.2)
    have hspec := Classical.choose_spec (Classical.choose_spec γ.2)
    mkHolGerm (pderivFn i f) hspec.1 (differentiableOn_pderivFn i hspec.1 hspec.2.2.1)
      0 hspec.2.1
  map_add' γ₁ γ₂ := by
    apply Subtype.ext
    refine Filter.Germ.coe_eq.mpr ?_
    set h₁ := Classical.choose_spec (Classical.choose_spec γ₁.2)
    set h₂ := Classical.choose_spec (Classical.choose_spec γ₂.2)
    set h₁₂ := Classical.choose_spec (Classical.choose_spec (γ₁ + γ₂).2)
    set f₁ := Classical.choose (Classical.choose_spec γ₁.2)
    set f₂ := Classical.choose (Classical.choose_spec γ₂.2)
    set f₁₂ := Classical.choose (Classical.choose_spec (γ₁ + γ₂).2)
    have heq : f₁₂ =ᶠ[𝓝 (0 : CAff 4)] f₁ + f₂ :=
      Filter.Germ.coe_eq.mp (h₁₂.2.2.2.trans (congrArg₂ (· + ·) h₁.2.2.2.symm h₂.2.2.2.symm))
    filter_upwards [heq.eventuallyEq_nhds.mono fun _ h =>
        (h.fderiv_eq : fderiv ℂ _ _ = fderiv ℂ _ _), h₁.1.mem_nhds h₁.2.1,
            h₂.1.mem_nhds h₂.2.1] with z hz hz₁ hz₂
    simp only [pderivFn, hz]
    rw [fderiv_add (h₁.2.2.1.differentiableAt (h₁.1.mem_nhds hz₁))
      (h₂.2.2.1.differentiableAt (h₂.1.mem_nhds hz₂)), add_apply]
  map_smul' c γ := by
    apply Subtype.ext
    refine Filter.Germ.coe_eq.mpr ?_
    set h₁ := Classical.choose_spec (Classical.choose_spec γ.2)
    set hc := Classical.choose_spec (Classical.choose_spec (c • γ).2)
    set f₁ := Classical.choose (Classical.choose_spec γ.2)
    set fc := Classical.choose (Classical.choose_spec (c • γ).2)
    have heq : fc =ᶠ[𝓝 (0 : CAff 4)] c • f₁ :=
      Filter.Germ.coe_eq.mp (hc.2.2.2.trans (by
        change (algebraMap ℂ HGerm4 c).1 * γ.1 =
            ((c • f₁ : CAff 4 → ℂ) : Filter.Germ (𝓝 (0 : CAff 4)) ℂ)
        rw [← h₁.2.2.2]; rfl))
    filter_upwards [heq.eventuallyEq_nhds.mono fun _ h =>
        (h.fderiv_eq : fderiv ℂ _ _ = fderiv ℂ _ _), h₁.1.mem_nhds h₁.2.1] with z hz hz₁
    simp only [pderivFn, hz]
    rw [fderiv_const_smul (h₁.2.2.1.differentiableAt (h₁.1.mem_nhds hz₁)) c]
    rfl

lemma pderivGerm_mkHolGerm (i : Fin 4) {f : CAff 4 → ℂ} {Ω : Set (CAff 4)}
    (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω) (h0 : (0 : CAff 4) ∈ Ω) :
    pderivGerm i (mkHolGerm f hΩ hf 0 h0) =
      mkHolGerm (pderivFn i f) hΩ (differentiableOn_pderivFn i hΩ hf) 0 h0 := by
  apply Subtype.ext
  refine Filter.Germ.coe_eq.mpr ?_
  set hs := Classical.choose_spec (Classical.choose_spec (mkHolGerm f hΩ hf 0 h0).2)
  have heq : Classical.choose (Classical.choose_spec (mkHolGerm f hΩ hf 0 h0).2) =ᶠ[𝓝 (0 : CAff 4)]
      f :=
    Filter.Germ.coe_eq.mp hs.2.2.2
  filter_upwards [heq.eventuallyEq_nhds.mono fun _ h =>
      (h.fderiv_eq : fderiv ℂ _ _ = fderiv ℂ _ _)] with z hz
  simp only [pderivFn, hz]

lemma pderivGerm_mul (i : Fin 4) (γ₁ γ₂ : HGerm4) :
    pderivGerm i (γ₁ * γ₂) = γ₁ * pderivGerm i γ₂ + pderivGerm i γ₁ * γ₂ := by
  rcases γ₁ with ⟨_, Ω₁, f₁, hΩ₁, h0₁, hf₁, rfl⟩
  rcases γ₂ with ⟨_, Ω₂, f₂, hΩ₂, h0₂, hf₂, rfl⟩
  have hm : (⟨(f₁ : Filter.Germ (𝓝 (0 : CAff 4)) ℂ), Ω₁, f₁, hΩ₁, h0₁, hf₁, rfl⟩ : HGerm4) *
      ⟨(f₂ : Filter.Germ (𝓝 (0 : CAff 4)) ℂ), Ω₂, f₂, hΩ₂, h0₂, hf₂, rfl⟩ =
      mkHolGerm (f₁ * f₂) (hΩ₁.inter hΩ₂)
        ((hf₁.mono Set.inter_subset_left).mul (hf₂.mono Set.inter_subset_right))
        0 ⟨h0₁, h0₂⟩ := rfl
  rw [hm,
      pderivGerm_mkHolGerm i (hΩ₁.inter hΩ₂) ((hf₁.mono Set.inter_subset_left).mul (hf₂.mono
          Set.inter_subset_right)) ⟨h0₁, h0₂⟩]
  have h1 := pderivGerm_mkHolGerm i hΩ₁ hf₁ h0₁
  have h2 := pderivGerm_mkHolGerm i hΩ₂ hf₂ h0₂
  change _ = mkHolGerm f₁ hΩ₁ hf₁ 0 h0₁ * pderivGerm i (mkHolGerm f₂ hΩ₂ hf₂ 0 h0₂) +
    pderivGerm i (mkHolGerm f₁ hΩ₁ hf₁ 0 h0₁) * mkHolGerm f₂ hΩ₂ hf₂ 0 h0₂
  rw [h1, h2]
  apply Subtype.ext
  refine Filter.Germ.coe_eq.mpr ?_
  filter_upwards [hΩ₁.mem_nhds h0₁, hΩ₂.mem_nhds h0₂] with z hz₁ hz₂
  simp only [pderivFn]
  rw [fderiv_mul (hf₁.differentiableAt (hΩ₁.mem_nhds hz₁))
    (hf₂.differentiableAt (hΩ₂.mem_nhds hz₂))]
  simp [mul_comm (f₂ z)]

lemma pderivGerm_coord (i j : Fin 4) :
    pderivGerm i (coordGerm j) = if i = j then 1 else 0 := by
  refine (pderivGerm_mkHolGerm i isOpen_univ _ (Set.mem_univ 0)).trans ?_
  have hd : ∀ z : CAff 4, pderivFn i (fun w : CAff 4 => w j) z = if i = j then 1 else 0 :=
      fun z => by
    have h1 : HasFDerivAt (fun w : CAff 4 => w j)
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) j) z :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) j).hasFDerivAt
    unfold pderivFn; rw [h1.fderiv]; change (Pi.single i (1 : ℂ) : CAff 4) j = _
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg hij, Pi.single_eq_of_ne (Ne.symm hij)]
  by_cases h : i = j
  · rw [if_pos h]; apply Subtype.ext
    exact Filter.Germ.coe_eq.mpr (.of_forall fun z =>
        by change pderivFn _ _ z = 1; rw [hd z, if_pos h])
  · rw [if_neg h]; apply Subtype.ext
    exact Filter.Germ.coe_eq.mpr (.of_forall fun z =>
        by change pderivFn _ _ z = 0; rw [hd z, if_neg h])

lemma pderivGerm_const (i : Fin 4) (c : ℂ) :
    pderivGerm i (algebraMap ℂ HGerm4 c) = 0 := by
  have hc : algebraMap ℂ HGerm4 c =
      mkHolGerm (fun _ : CAff 4 => c) isOpen_univ (differentiableOn_const c) 0 (Set.mem_univ 0) :=
    rfl
  rw [hc, pderivGerm_mkHolGerm i isOpen_univ (differentiableOn_const c) (Set.mem_univ 0)]
  apply Subtype.ext
  refine Filter.Germ.coe_eq.mpr (.of_forall fun z => ?_)
  have hd : HasFDerivAt (fun _ : CAff 4 => c) (0 : CAff 4 →L[ℂ] ℂ) z :=
    hasFDerivAt_const (x := z) c
  change fderiv ℂ (fun _ : CAff 4 => c) z (Pi.single i 1) = 0; rw [hd.fderiv]; rfl

lemma pderivGerm_mem_maxIdeal4_pow (i : Fin 4) : ∀ (d : ℕ) {γ : HGerm4},
    γ ∈ maxIdeal4 ^ (d + 1) → pderivGerm i γ ∈ maxIdeal4 ^ d
  | 0, _, _ => by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | d + 1, γ, hγ => by
    rw [pow_succ] at hγ
    refine Submodule.mul_induction_on hγ (fun a ha b hb => ?_)
      (fun x y hx hy => by rw [map_add]; exact Ideal.add_mem _ hx hy)
    rw [pderivGerm_mul]
    refine Ideal.add_mem _ ?_ ?_
    · exact Ideal.mul_mem_right (pderivGerm i b) _ ha
    · have ha' : pderivGerm i a ∈ maxIdeal4 ^ d := pderivGerm_mem_maxIdeal4_pow i d ha
      rw [pow_succ]
      exact Ideal.mul_mem_mul ha' hb

lemma ev0_pderivGerm_eq_zero_of_mem_sq (i : Fin 4) {γ : HGerm4} (hγ : γ ∈ maxIdeal4 ^ 2) :
    ev0 (pderivGerm i γ) = 0 :=
  (mem_maxIdeal4_iff _).mp (by simpa using pderivGerm_mem_maxIdeal4_pow i 1 hγ)

/-- Pullback `γ ↦ γ ∘ ψ` on `𝒪_{ℂ^4, 0}` for a holomorphic map `ψ` with `ψ 0 = 0`. -/
noncomputable def compGermAlgHom (ψ : CAff 4 → CAff 4) {U : Set (CAff 4)}
    (hU : IsOpen U) (h0U : (0 : CAff 4) ∈ U) (hψ : DifferentiableOn ℂ ψ U)
    (hψ0 : ψ 0 = 0) : HGerm4 →ₐ[ℂ] HGerm4 where
  toFun γ :=
    let hcont : ContinuousAt ψ 0 := (hψ.differentiableAt (hU.mem_nhds h0U)).continuousAt
    let Ω := Classical.choose γ.2
    let f := Classical.choose (Classical.choose_spec γ.2)
    have hs := Classical.choose_spec (Classical.choose_spec γ.2)

    ⟨((f ∘ ψ : CAff 4 → ℂ) : Filter.Germ (𝓝 (0 : CAff 4)) ℂ), by
      obtain ⟨W', hW'sub, hW'open, h0W'⟩ :=
        mem_nhds_iff.mp (Filter.inter_mem (hU.mem_nhds h0U)
          (hcont.preimage_mem_nhds (by rw [hψ0]; exact hs.1.mem_nhds hs.2.1)))
      exact ⟨W', f ∘ ψ, hW'open, h0W',
        hs.2.2.1.comp (hψ.mono fun z hz => (hW'sub hz).1) (fun z hz => (hW'sub hz).2), rfl⟩⟩
  map_one' := by
    apply Subtype.ext
    have hcont : ContinuousAt ψ 0 := (hψ.differentiableAt (hU.mem_nhds h0U)).continuousAt
    set hs := Classical.choose_spec (Classical.choose_spec (1 : HGerm4).2)
    have heq : Classical.choose (Classical.choose_spec (1 : HGerm4).2) =ᶠ[𝓝 (0 : CAff 4)] (1 : CAff
        4 → ℂ) :=
      Filter.Germ.coe_eq.mp hs.2.2.2
    have ht : Filter.Tendsto ψ (𝓝 (0 : CAff 4)) (𝓝 (0 : CAff 4)) := by
      have t := hcont.tendsto; rwa [hψ0] at t
    exact Filter.Germ.coe_eq.mpr (ht.eventually heq)
  map_mul' γ₁ γ₂ := by
    apply Subtype.ext
    have hcont : ContinuousAt ψ 0 := (hψ.differentiableAt (hU.mem_nhds h0U)).continuousAt
    set h₁ := Classical.choose_spec (Classical.choose_spec γ₁.2)
    set h₂ := Classical.choose_spec (Classical.choose_spec γ₂.2)
    set h₁₂ := Classical.choose_spec (Classical.choose_spec (γ₁ * γ₂).2)
    have heq := Filter.Germ.coe_eq.mp
      (h₁₂.2.2.2.trans (congrArg₂ (· * ·) h₁.2.2.2.symm h₂.2.2.2.symm))
    have ht : Filter.Tendsto ψ (𝓝 (0 : CAff 4)) (𝓝 (0 : CAff 4)) := by
      have t := hcont.tendsto; rwa [hψ0] at t
    exact Filter.Germ.coe_eq.mpr (ht.eventually heq)
  map_zero' := by
    apply Subtype.ext
    have hcont : ContinuousAt ψ 0 := (hψ.differentiableAt (hU.mem_nhds h0U)).continuousAt
    set hs := Classical.choose_spec (Classical.choose_spec (0 : HGerm4).2)
    have heq : Classical.choose (Classical.choose_spec (0 : HGerm4).2) =ᶠ[𝓝 (0 : CAff 4)] (0 : CAff
        4 → ℂ) :=
      Filter.Germ.coe_eq.mp hs.2.2.2
    have ht : Filter.Tendsto ψ (𝓝 (0 : CAff 4)) (𝓝 (0 : CAff 4)) := by
      have t := hcont.tendsto; rwa [hψ0] at t
    exact Filter.Germ.coe_eq.mpr (ht.eventually heq)
  map_add' γ₁ γ₂ := by
    apply Subtype.ext
    have hcont : ContinuousAt ψ 0 := (hψ.differentiableAt (hU.mem_nhds h0U)).continuousAt
    set h₁ := Classical.choose_spec (Classical.choose_spec γ₁.2)
    set h₂ := Classical.choose_spec (Classical.choose_spec γ₂.2)
    set h₁₂ := Classical.choose_spec (Classical.choose_spec (γ₁ + γ₂).2)
    have heq := Filter.Germ.coe_eq.mp
      (h₁₂.2.2.2.trans (congrArg₂ (· + ·) h₁.2.2.2.symm h₂.2.2.2.symm))
    have ht : Filter.Tendsto ψ (𝓝 (0 : CAff 4)) (𝓝 (0 : CAff 4)) := by
      have t := hcont.tendsto; rwa [hψ0] at t
    exact Filter.Germ.coe_eq.mpr (ht.eventually heq)
  commutes' c := by
    apply Subtype.ext
    have hcont : ContinuousAt ψ 0 := (hψ.differentiableAt (hU.mem_nhds h0U)).continuousAt
    set hs := Classical.choose_spec (Classical.choose_spec (algebraMap ℂ HGerm4 c).2)
    have heq : Classical.choose (Classical.choose_spec (algebraMap ℂ HGerm4 c).2) =ᶠ[𝓝 (0 : CAff
        4)]
        (fun _ : CAff 4 => c) := Filter.Germ.coe_eq.mp hs.2.2.2
    have ht : Filter.Tendsto ψ (𝓝 (0 : CAff 4)) (𝓝 (0 : CAff 4)) := by
      have t := hcont.tendsto; rwa [hψ0] at t
    exact Filter.Germ.coe_eq.mpr (ht.eventually heq)

lemma compGermAlgHom_mk (ψ : CAff 4 → CAff 4) {U : Set (CAff 4)}
    (hU : IsOpen U) (h0U : (0 : CAff 4) ∈ U) (hψ : DifferentiableOn ℂ ψ U) (hψ0 : ψ 0 = 0)
    {f : CAff 4 → ℂ} {Ω : Set (CAff 4)} (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω)
    (h0Ω : (0 : CAff 4) ∈ Ω) :
    (compGermAlgHom ψ hU h0U hψ hψ0 (mkHolGerm f hΩ hf 0 h0Ω)).1 =
      ((f ∘ ψ : CAff 4 → ℂ) : Filter.Germ (𝓝 (0 : CAff 4)) ℂ) := by
  have hcont : ContinuousAt ψ 0 := (hψ.differentiableAt (hU.mem_nhds h0U)).continuousAt
  set hs := Classical.choose_spec (Classical.choose_spec (mkHolGerm f hΩ hf 0 h0Ω).2)
  have heq : Classical.choose (Classical.choose_spec (mkHolGerm f hΩ hf 0 h0Ω).2) =ᶠ[𝓝 (0 : CAff
      4)] f :=
    Filter.Germ.coe_eq.mp hs.2.2.2
  have ht : Filter.Tendsto ψ (𝓝 (0 : CAff 4)) (𝓝 (0 : CAff 4)) := by
    have t := hcont.tendsto; rwa [hψ0] at t
  exact Filter.Germ.coe_eq.mpr (ht.eventually heq)

lemma compGermAlgHom_mem_maxIdeal4_pow (ψ : CAff 4 → CAff 4) {U : Set (CAff 4)}
    (hU : IsOpen U) (h0U : (0 : CAff 4) ∈ U) (hψ : DifferentiableOn ℂ ψ U) (hψ0 : ψ 0 = 0)
    (d : ℕ) {γ : HGerm4} (hγ : γ ∈ maxIdeal4 ^ d) :
    compGermAlgHom ψ hU h0U hψ hψ0 γ ∈ maxIdeal4 ^ d := by
  have h1 : Ideal.map (compGermAlgHom ψ hU h0U hψ hψ0).toRingHom maxIdeal4 ≤ maxIdeal4 := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    change compGermAlgHom ψ hU h0U hψ hψ0 x ∈ maxIdeal4
    rw [mem_maxIdeal4_iff]
    rw [mem_maxIdeal4_iff] at hx
    rcases x with ⟨_, Ω, f, hΩ, h0Ω, hf, rfl⟩
    have hmk := compGermAlgHom_mk ψ hU h0U hψ hψ0 hΩ hf h0Ω
    let fn : (CAff 4 → ℂ) → ℂ := fun g => g 0
    have hfn : ∀ (a b : CAff 4 → ℂ), a =ᶠ[𝓝 (0 : CAff 4)] b → fn a = fn b :=
      fun _ _ h => Filter.EventuallyEq.eq_of_nhds h
    change Filter.Germ.liftOn (compGermAlgHom ψ hU h0U hψ hψ0 (mkHolGerm f hΩ hf 0 h0Ω)).1 fn hfn =
        0
    rw [hmk]; change f (ψ 0) = 0
    rw [hψ0]; exact hx
  have hpow : Ideal.map (compGermAlgHom ψ hU h0U hψ hψ0).toRingHom (maxIdeal4 ^ d) ≤
      maxIdeal4 ^ d := by
    rw [Ideal.map_pow]; exact Ideal.pow_right_mono h1 d
  exact hpow (Ideal.mem_map_of_mem _ hγ)

lemma compGermAlgHom_surj_mod_pow5 (ψ : CAff 4 → CAff 4) {U : Set (CAff 4)}
    (hU : IsOpen U) (h0U : (0 : CAff 4) ∈ U) (hψ : DifferentiableOn ℂ ψ U) (hψ0 : ψ 0 = 0)
    (B : Matrix (Fin 4) (Fin 4) ℂ)
    (hinv : ∀ j : Fin 4,
      coordGerm j - ∑ k : Fin 4, algebraMap ℂ HGerm4 (B j k) *
        compGermAlgHom ψ hU h0U hψ hψ0 (coordGerm k) ∈ maxIdeal4 ^ 2) :
    ∀ γ : HGerm4, ∃ η : HGerm4,
      γ - compGermAlgHom ψ hU h0U hψ hψ0 η ∈ maxIdeal4 ^ 5 := by
  set Φ := compGermAlgHom ψ hU h0U hψ hψ0
  let linLift : Fin 4 → HGerm4 := fun j =>
    ∑ k : Fin 4, algebraMap ℂ HGerm4 (B j k) * coordGerm k
  have hlin : ∀ j : Fin 4, coordGerm j - Φ (linLift j) ∈ maxIdeal4 ^ 2 := by
    intro j
    simpa only [linLift, map_sum, map_mul, AlgHom.commutes] using hinv j
  have hstep : ∀ d : ℕ, ∀ x ∈ maxIdeal4 ^ d, ∃ η ∈ maxIdeal4 ^ d,
      x - Φ η ∈ maxIdeal4 ^ (d + 1) := by
    intro d
    induction d with
    | zero =>
      intro x _
      refine ⟨algebraMap ℂ HGerm4 (ev0 x), by simp, ?_⟩
      rw [zero_add, pow_one, AlgHom.commutes, mem_maxIdeal4_iff, map_sub]
      exact sub_self (ev0 x)
    | succ d ih =>
      intro x hx
      rw [pow_succ] at hx
      refine Submodule.mul_induction_on hx (fun a ha b hb => ?_)
        (fun u v ⟨ηu, hmu, hu⟩ ⟨ηv, hmv, hv⟩ =>
          ⟨ηu + ηv, Ideal.add_mem _ hmu hmv, by
            have : u + v - Φ (ηu + ηv) = (u - Φ ηu) + (v - Φ ηv) := by rw [map_add]; ring
            rw [this]; exact Ideal.add_mem _ hu hv⟩)
      obtain ⟨ηa, hηa_m, hηa⟩ := ih a ha
      have hb_lift : ∃ ηb ∈ maxIdeal4, b - Φ ηb ∈ maxIdeal4 ^ 2 := by
        refine Submodule.span_induction
          (p := fun b _ => ∃ ηb ∈ maxIdeal4, b - Φ ηb ∈ maxIdeal4 ^ 2)
          (fun g hg => ?_) ⟨0, Ideal.zero_mem _, by simp⟩
          (fun u v _ _ ⟨ηu, hmu, hu⟩ ⟨ηv, hmv, hv⟩ =>
            ⟨ηu + ηv, Ideal.add_mem _ hmu hmv, by
              have : u + v - Φ (ηu + ηv) = (u - Φ ηu) + (v - Φ ηv) := by rw [map_add]; ring
              rw [this]; exact Ideal.add_mem _ hu hv⟩)
          (fun c u _ ⟨ηu, hmu, hu⟩ => by
            let c0 := algebraMap ℂ HGerm4 (ev0 c)
            have hc : c - c0 ∈ maxIdeal4 := by
              rw [mem_maxIdeal4_iff, map_sub]; exact sub_self (ev0 c)
            have hu1 : u ∈ maxIdeal4 := by
              have hΦ : Φ ηu ∈ maxIdeal4 := by
                simpa only [pow_one] using compGermAlgHom_mem_maxIdeal4_pow ψ hU h0U hψ hψ0 1 (by
                    simpa only [pow_one] using hmu)
              have hsub : u - Φ ηu ∈ maxIdeal4 := Ideal.pow_le_self (by omega) hu
              have : u = (u - Φ ηu) + Φ ηu := by ring
              rw [this]; exact Ideal.add_mem _ hsub hΦ
            refine ⟨c0 * ηu, Ideal.mul_mem_left _ c0 hmu, ?_⟩
            change c * u - Φ (c0 * ηu) ∈ _
            have : c * u - Φ (c0 * ηu) = (c - c0) * u + c0 * (u - Φ ηu) := by
              simp only [c0, map_mul, AlgHom.commutes]; ring
            rw [this]
            exact Ideal.add_mem _ (by rw [sq]; exact Ideal.mul_mem_mul hc hu1)
              (Ideal.mul_mem_left _ c0 hu)) hb
        rcases hg with ⟨j, rfl⟩
        exact ⟨linLift j,
          Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩),
          hlin j⟩
      obtain ⟨ηb, hηb_m, hηb⟩ := hb_lift
      refine ⟨ηa * ηb, by rw [pow_succ]; exact Ideal.mul_mem_mul hηa_m hηb_m, ?_⟩
      have hΦb : Φ ηb ∈ maxIdeal4 := by
        simpa only [pow_one] using compGermAlgHom_mem_maxIdeal4_pow ψ hU h0U hψ hψ0 1 (by simpa
            only [pow_one] using hηb_m)
      have : a * b - Φ (ηa * ηb) = a * (b - Φ ηb) + (a - Φ ηa) * Φ ηb := by
        rw [map_mul]; ring
      rw [this]
      refine Ideal.add_mem _ ?_ ?_
      · rw [show d + 1 + 1 = d + 2 from rfl, pow_add]
        exact Ideal.mul_mem_mul ha hηb
      · rw [pow_succ]
        exact Ideal.mul_mem_mul hηa hΦb
  intro γ
  have hrec : ∀ k : ℕ, ∃ η : HGerm4, γ - Φ η ∈ maxIdeal4 ^ k := by
    intro k
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ihk =>
      obtain ⟨η₀, hη₀⟩ := ihk
      obtain ⟨δ, _, hδ⟩ := hstep k (γ - Φ η₀) hη₀
      refine ⟨η₀ + δ, ?_⟩
      have : γ - Φ (η₀ + δ) = (γ - Φ η₀) - Φ δ := by rw [map_add]; ring
      rw [this]; exact hδ
  exact hrec 5

/-! ### 1b. Tjurina quotient dimension mismatch (`15 < 16`) -/

/-- Germ of `singFun b` in `𝒪_{ℂ^4, 0}`. -/
noncomputable def singGerm (b : Bool) : HGerm4 :=
  mkHolGerm (singFun b) isOpen_univ (differentiable_singFun b).differentiableOn
    0 (Set.mem_univ 0)

/-- Ideal `I₀ = (z₀², z₁², z₂², z₃²) ◁ 𝒪_{ℂ^4, 0}` (= Tjurina ideal of `f_false`). -/
noncomputable def sqIdeal4 : Ideal HGerm4 :=
  Ideal.span (Set.range fun i : Fin 4 => coordGerm i ^ 2)

/-- Tjurina-plus-`𝔪⁵` ideal `K₁ = (f_true, ∂₀ f_true, ..., ∂₃ f_true) + 𝔪⁵ ◁ 𝒪_{ℂ^4, 0}`. -/
noncomputable def tjurinaTrunc1 : Ideal HGerm4 :=
  Ideal.span (insert (singGerm true)
    (Set.range fun i : Fin 4 => pderivGerm i (singGerm true))) ⊔ maxIdeal4 ^ 5

lemma pderiv_singFun (b : Bool) (i : Fin 4) (z : CAff 4) :
    pderivFn i (singFun b) z =
      3 * z i ^ 2 + if b then ∏ j ∈ Finset.univ.erase i, z j else 0 := by
  have hd1 : HasFDerivAt (fun w : CAff 4 => ∑ k : Fin 4, w k ^ 3)
      (∑ k : Fin 4, (3 * z k ^ 2) • ContinuousLinearMap.proj (R := ℂ) (φ :=
          fun _ : Fin 4 => ℂ) k) z := by
    refine HasFDerivAt.fun_sum fun k _ => ?_
    simpa [Nat.add_sub_cancel] using ((ContinuousLinearMap.proj (R := ℂ) (φ :=
        fun _ : Fin 4 => ℂ) k).hasFDerivAt).pow 3
  cases b
  · have hfn : singFun false = fun w : CAff 4 => ∑ k : Fin 4, w k ^ 3 := by
      ext w; simp [singFun]
    simp only [pderivFn, hfn, hd1.fderiv, sum_apply,
      smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      Pi.single_apply, Bool.false_eq_true, ↓reduceIte, add_zero]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; rw [if_neg hki, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · have hpr : ∀ k : Fin 4,
        HasFDerivAt (fun w : CAff 4 => w k)
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) k) z :=
      fun k => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) k).hasFDerivAt
    have hd2 := (((hpr 0).fun_mul (hpr 1)).fun_mul (hpr 2)).fun_mul (hpr 3)
    have hfn : singFun true =
        fun w : CAff 4 => (∑ k : Fin 4, w k ^ 3) + ((w 0 * w 1) * w 2) * w 3 :=
      funext fun w => by simp [singFun, Fin.prod_univ_four, mul_assoc]
    have htot := hd1.fun_add hd2
    unfold pderivFn; rw [hfn, htot.fderiv]
    have he0 : (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} := by ext k; fin_cases k <;> simp
    have he1 : (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} := by ext k; fin_cases k <;> simp
    have he2 : (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} := by ext k; fin_cases k <;> simp
    have he3 : (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} := by ext k; fin_cases k <;> simp
    fin_cases i
    · simp [he0, Fin.sum_univ_four]; ring
    · simp [he1, Fin.sum_univ_four]; ring
    · simp [he2, Fin.sum_univ_four]; ring
    · simp [he3, Fin.sum_univ_four]; ring

lemma maxIdeal4_pow5_le_sqIdeal4 : maxIdeal4 ^ 5 ≤ sqIdeal4 := by
  have hgen : ∀ (s : List (Fin 4)), s.length = 5 →
      (s.map coordGerm).prod ∈ sqIdeal4 := by
    intro s hs
    have hnodup : ¬ s.Nodup := fun hnd => by
      have := hnd.length_le_card
      rw [hs, Fintype.card_fin] at this
      omega
    rw [List.nodup_iff_count_le_one] at hnodup
    push Not at hnodup
    obtain ⟨i, hi⟩ := hnodup
    have hcnt : 2 ≤ s.count i := hi
    have hprod_eq : ∀ l : List (Fin 4),
        (l.map coordGerm).prod = coordGerm i ^ l.count i *
          ((l.filter (· ≠ i)).map coordGerm).prod := by
      intro l
      induction l with
      | nil => simp
      | cons a t iht =>
        by_cases hai : a = i
        · subst hai
          simp [List.count_cons_self, pow_succ, iht]
          ring
        · simp [hai, iht]
          ring
    rw [hprod_eq s]
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hcnt
    rw [hm, pow_add, mul_assoc]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
  -- Inductively characterize maxIdeal4^n as generated by length-n products of coordGerm.
  have hpow : ∀ n : ℕ, maxIdeal4 ^ n ≤
      Ideal.span {g : HGerm4 | ∃ s : List (Fin 4), s.length = n ∧ (s.map coordGerm).prod = g} := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero]
      intro x _
      have : (1 : HGerm4) ∈ Ideal.span
          {g : HGerm4 | ∃ s : List (Fin 4), s.length = 0 ∧ (s.map coordGerm).prod = g} :=
        Ideal.subset_span ⟨[], rfl, rfl⟩
      have hx := Ideal.mul_mem_left _ x this; rwa [mul_one] at hx
    | succ n ihn =>
      rw [pow_succ]
      refine Ideal.mul_le.mpr fun a ha b hb => ?_
      refine Submodule.span_induction (fun x ⟨s, hs, hx⟩ => ?_) (by simp)
        (fun u v _ _ hu hv => by rw [add_mul]; exact Ideal.add_mem _ hu hv)
        (fun c u _ hu =>
            by change c * u * b ∈ _; rw [mul_assoc]; exact Ideal.mul_mem_left _ c hu) (ihn ha)
      refine Submodule.span_induction (fun y ⟨i, hy⟩ => ?_) (by simp)
        (fun u v _ _ hu hv => by rw [mul_add]; exact Ideal.add_mem _ hu hv)
        (fun c u _ hu => by
          change x * (c * u) ∈ _
          rw [show x * (c * u) = c * (x * u) by ring]
          exact Ideal.mul_mem_left _ c hu) hb
      rw [← hx, ← hy]
      refine Ideal.subset_span ⟨i :: s, by simp [hs], ?_⟩
      simp [mul_comm]
  refine le_trans (hpow 5) (Ideal.span_le.mpr fun g ⟨s, hs, hg⟩ => ?_)
  rw [← hg]; exact hgen s hs

lemma span15_tjurinaTrunc1 (γ : HGerm4) :
    ∃ c : {S : Finset (Fin 4) // S ≠ Finset.univ} → ℂ,
      γ - ∑ S : {S : Finset (Fin 4) // S ≠ Finset.univ},
        algebraMap ℂ HGerm4 (c S) * (∏ i ∈ S.1, coordGerm i) ∈ tjurinaTrunc1 := by
  have hmem_f : singGerm true ∈ tjurinaTrunc1 :=
    Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert _ _))
  have hmem_pd : ∀ i : Fin 4, pderivGerm i (singGerm true) ∈ tjurinaTrunc1 := fun i =>
    Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
  have hmem_m5 : maxIdeal4 ^ 5 ≤ tjurinaTrunc1 := le_sup_right
  have hpd_eq : ∀ i : Fin 4, pderivGerm i (singGerm true) =
      algebraMap ℂ HGerm4 3 * coordGerm i ^ 2 + ∏ j ∈ Finset.univ.erase i, coordGerm j := by
    intro i
    have h1 := pderivGerm_mkHolGerm i isOpen_univ (differentiable_singFun true).differentiableOn
      (Set.mem_univ 0)
    change pderivGerm i (mkHolGerm (singFun true) isOpen_univ _ 0 _) = _
    rw [h1]; apply Subtype.ext
    have hcoe_prod : ∀ s : Finset (Fin 4),
        (∏ j ∈ s, coordGerm j : HGerm4).1 =
          ((fun z : CAff 4 => ∏ j ∈ s, z j) : Filter.Germ (𝓝 (0 : CAff 4)) ℂ) := by
      intro s; refine Finset.induction_on s rfl fun a t hat ih => ?_
      rw [Finset.prod_insert hat]
      change (coordGerm a).1 * (∏ j ∈ t, coordGerm j).1 = _
      rw [ih]; exact Filter.Germ.coe_eq.mpr (.of_forall fun z => (Finset.prod_insert hat).symm)
    change _ = (algebraMap ℂ HGerm4 3).1 * ((coordGerm i).1 ^ 2) +
      (∏ j ∈ Finset.univ.erase i, coordGerm j).1
    rw [hcoe_prod]
    exact Filter.Germ.coe_eq.mpr (.of_forall fun z => pderiv_singFun true i z)
  have hf_eq : singGerm true = (∑ i : Fin 4, coordGerm i ^ 3) + ∏ i : Fin 4, coordGerm i := by
    apply Subtype.ext
    rw [Fin.sum_univ_four, Fin.prod_univ_four]
    exact Filter.Germ.coe_eq.mpr (.of_forall fun z => by
      simp [singFun, Fin.sum_univ_four, Fin.prod_univ_four])
  have hc_mem : ∀ i : Fin 4, coordGerm i ∈ maxIdeal4 := fun i => Ideal.subset_span ⟨i, rfl⟩
  have hprod_m : ∀ (s : Finset (Fin 4)), (∏ j ∈ s, coordGerm j) ∈ maxIdeal4 ^ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.prod_insert has, Finset.card_insert_of_notMem has, pow_succ']
      exact Ideal.mul_mem_mul (hc_mem a) ih
  have herase_m3 : ∀ i : Fin 4,
      (∏ j ∈ Finset.univ.erase i, coordGerm j) ∈ maxIdeal4 ^ 3 := by
    intro i
    have hcard : (Finset.univ.erase i : Finset (Fin 4)).card = 3 := by simp
    rw [← hcard]; exact hprod_m _
  -- Step 1: z_i^2 * m ∈ K₁ for every m ∈ 𝔪².
  have hsq_m2 : ∀ (i : Fin 4) {m : HGerm4}, m ∈ maxIdeal4 ^ 2 →
      coordGerm i ^ 2 * m ∈ tjurinaTrunc1 := by
    intro i m hm
    have h1 : m * pderivGerm i (singGerm true) ∈ tjurinaTrunc1 :=
      Ideal.mul_mem_left _ m (hmem_pd i)
    have h2 : m * (∏ j ∈ Finset.univ.erase i, coordGerm j) ∈ tjurinaTrunc1 :=
      hmem_m5 (by rw [show (5 : ℕ) = 2 + 3 from rfl,
          pow_add]; exact Ideal.mul_mem_mul hm (herase_m3 i))
    have h3 : algebraMap ℂ HGerm4 3 * (coordGerm i ^ 2 * m) =
        m * pderivGerm i (singGerm true) - m * (∏ j ∈ Finset.univ.erase i, coordGerm j) := by
      rw [hpd_eq i]; ring
    have h4 : coordGerm i ^ 2 * m =
        algebraMap ℂ HGerm4 (3 : ℂ)⁻¹ * (algebraMap ℂ HGerm4 3 * (coordGerm i ^ 2 * m)) := by
      rw [← mul_assoc, ← map_mul]; norm_num
    rw [h4, h3]
    exact Ideal.mul_mem_left _ _ (Ideal.sub_mem _ h1 h2)
  -- Step 2: Euler identity gives z₀ z₁ z₂ z₃ ∈ K₁.
  have hxyzw : (∏ i : Fin 4, coordGerm i) ∈ tjurinaTrunc1 := by
    have heuler : (∑ i : Fin 4, coordGerm i * pderivGerm i (singGerm true)) -
        algebraMap ℂ HGerm4 3 * singGerm true = ∏ i : Fin 4, coordGerm i := by
      have h4 : ∀ i : Fin 4,
          coordGerm i * (∏ j ∈ Finset.univ.erase i, coordGerm j) = ∏ j : Fin 4, coordGerm j :=
        fun i => Finset.mul_prod_erase Finset.univ coordGerm (Finset.mem_univ i)
      simp only [hpd_eq, mul_add, Finset.sum_add_distrib, h4, Finset.sum_const,
        Finset.card_fin]
      have h1 : (∑ x : Fin 4, coordGerm x * (algebraMap ℂ HGerm4 3 * coordGerm x ^ 2)) =
          algebraMap ℂ HGerm4 3 * ∑ x : Fin 4, coordGerm x ^ 3 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
      rw [h1]
      have h2 : (4 : ℕ) • (∏ j : Fin 4, coordGerm j) =
          algebraMap ℂ HGerm4 (4 : ℂ) * (∏ j : Fin 4, coordGerm j) := by
        simp only [nsmul_eq_mul, Nat.cast_ofNat, map_ofNat]
      have h3 : algebraMap ℂ HGerm4 (4 : ℂ) - algebraMap ℂ HGerm4 (3 : ℂ) = 1 := by
        rw [← map_sub]; norm_num
      rw [h2]
      calc
        algebraMap ℂ HGerm4 3 * ∑ x : Fin 4, coordGerm x ^ 3 +
            algebraMap ℂ HGerm4 4 * ∏ j : Fin 4, coordGerm j -
            algebraMap ℂ HGerm4 3 * ((∑ i : Fin 4, coordGerm i ^ 3) + ∏ i : Fin 4, coordGerm i)
            = (algebraMap ℂ HGerm4 (4 : ℂ) - algebraMap ℂ HGerm4 3) * ∏ j : Fin 4, coordGerm j :=
                by
              ring
        _ = ∏ j : Fin 4, coordGerm j := by rw [h3, one_mul]

    rw [← heuler]
    exact Ideal.sub_mem _
      (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hmem_pd i))
      (Ideal.mul_mem_left _ _ hmem_f)
  -- Step 3: Every monomial z^α lies in span15 + K₁.
  have hmon_deg4 : ∀ α : Fin 4 →₀ ℕ, 4 ≤ (α.sum fun _ e => e) →
      (α.prod fun i e => coordGerm i ^ e) ∈ tjurinaTrunc1 := by
    intro α hdeg
    by_cases hsq : ∃ i : Fin 4, 2 ≤ α i
    · obtain ⟨i, hi⟩ := hsq
      have hsplit : (α.prod fun k e => coordGerm k ^ e) =
          coordGerm i ^ 2 * (coordGerm i ^ (α i - 2) *
            ∏ k ∈ Finset.univ.erase i, coordGerm k ^ α k) := by
        rw [Finsupp.prod_of_support_subset α (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
          ← Finset.mul_prod_erase Finset.univ (fun k => coordGerm k ^ α k) (Finset.mem_univ i),
          ← mul_assoc, ← pow_add, Nat.add_sub_of_le hi]
      rw [hsplit]
      refine hsq_m2 i ?_
      have hsum_deg : (α i - 2) + ∑ k ∈ Finset.univ.erase i, α k ≥ 2 := by
        have htot : (α.sum fun _ e => e) = α i + ∑ k ∈ Finset.univ.erase i, α k := by
          rw [Finsupp.sum_of_support_subset α (Finset.subset_univ _) _ (fun _ _ => rfl),
            ← Finset.add_sum_erase Finset.univ (fun k => α k) (Finset.mem_univ i)]
        omega
      have hmem_pow : coordGerm i ^ (α i - 2) *
          (∏ k ∈ Finset.univ.erase i, coordGerm k ^ α k) ∈
          maxIdeal4 ^ ((α i - 2) + ∑ k ∈ Finset.univ.erase i, α k) := by
        rw [pow_add]
        refine Ideal.mul_mem_mul (Ideal.pow_mem_pow (hc_mem i) _) ?_
        have hpr : ∀ s : Finset (Fin 4),
            (∏ k ∈ s, coordGerm k ^ α k) ∈ maxIdeal4 ^ (∑ k ∈ s, α k) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert k s hks ih =>
            rw [Finset.prod_insert hks, Finset.sum_insert hks, pow_add]
            exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hc_mem k) _) ih
        exact hpr _
      exact Ideal.pow_le_pow_right hsum_deg hmem_pow
    · push Not at hsq
      have hall : ∀ i : Fin 4, α i = 1 := by
        have hle : ∀ i : Fin 4, α i ≤ 1 := fun i => Nat.lt_succ_iff.mp (hsq i)
        have htot : (α.sum fun _ e => e) = ∑ i : Fin 4, α i :=
          Finsupp.sum_of_support_subset α (Finset.subset_univ _) _ (fun _ _ => rfl)
        rw [htot, Fin.sum_univ_four] at hdeg
        have h0 := hle 0; have h1 := hle 1; have h2 := hle 2; have h3 := hle 3
        exact fun i => by fin_cases i <;> dsimp <;> omega
      have heq : (α.prod fun i e => coordGerm i ^ e) = ∏ i : Fin 4, coordGerm i := by
        rw [Finsupp.prod_of_support_subset α (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
        exact Finset.prod_congr rfl fun i _ => by rw [hall i, pow_one]
      rw [heq]; exact hxyzw
  -- Step 4: z_i^2 * z_l ∈ K₁ for all i, l.
  have hsq_m1 : ∀ i l : Fin 4, coordGerm i ^ 2 * coordGerm l ∈ tjurinaTrunc1 := by
    intro i l
    have h1 : coordGerm l * pderivGerm i (singGerm true) ∈ tjurinaTrunc1 :=
      Ideal.mul_mem_left _ _ (hmem_pd i)
    have h2 : coordGerm l * (∏ j ∈ Finset.univ.erase i, coordGerm j) ∈ tjurinaTrunc1 := by
      by_cases hli : l = i
      · subst hli
        rw [Finset.mul_prod_erase Finset.univ coordGerm (Finset.mem_univ l)]
        exact hxyzw
      · let α : Fin 4 →₀ ℕ :=
          Finsupp.equivFunOnFinite.symm (fun k => if k = i then 0 else if k = l then 2 else 1)
        have hdeg : 4 ≤ (α.sum fun _ e => e) := by
          rw [Finsupp.sum_of_support_subset α (Finset.subset_univ _) _ (fun _ _ => rfl)]
          change _ ≤ ∑ k : Fin 4, (if k = i then 0 else if k = l then 2 else 1)
          fin_cases i <;> fin_cases l <;>
            first | exact absurd rfl hli | (simp [Fin.sum_univ_four])
        have hpr : (α.prod fun k e => coordGerm k ^ e) =
            coordGerm l * ∏ j ∈ Finset.univ.erase i, coordGerm j := by
          rw [Finsupp.prod_of_support_subset α (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
          change (∏ k : Fin 4, coordGerm k ^ (if k = i then 0 else if k = l then 2 else 1)) = _
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), if_pos rfl, pow_zero,
            one_mul]
          have hmem_l : l ∈ (Finset.univ.erase i : Finset (Fin 4)) :=
            Finset.mem_erase.mpr ⟨hli, Finset.mem_univ l⟩
          rw [← Finset.mul_prod_erase _ _ hmem_l,
            ← Finset.mul_prod_erase (Finset.univ.erase i) coordGerm hmem_l]
          simp only [if_neg hli, ↓reduceIte, sq, mul_assoc]
          congr 2
          refine Finset.prod_congr rfl fun k hk => ?_
          have hkl : k ≠ l := (Finset.mem_erase.mp hk).1
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
          simp [hki, hkl]
        rw [← hpr]; exact hmon_deg4 α hdeg
    have h3 : coordGerm i ^ 2 * coordGerm l =
        algebraMap ℂ HGerm4 (3 : ℂ)⁻¹ *
          (coordGerm l * pderivGerm i (singGerm true) -
            coordGerm l * ∏ j ∈ Finset.univ.erase i, coordGerm j) := by
      rw [hpd_eq i]
      have : algebraMap ℂ HGerm4 (3 : ℂ)⁻¹ * algebraMap ℂ HGerm4 3 = 1 := by
        rw [← map_mul]; norm_num
      calc
        coordGerm i ^ 2 * coordGerm l =
            1 * (coordGerm i ^ 2 * coordGerm l) := (one_mul _).symm
        _ = (algebraMap ℂ HGerm4 (3 : ℂ)⁻¹ * algebraMap ℂ HGerm4 3) *
              (coordGerm i ^ 2 * coordGerm l) := by rw [this]
        _ = _ := by ring
    rw [h3]; exact Ideal.mul_mem_left _ _ (Ideal.sub_mem _ h1 h2)
  -- Step 5: Every monomial z^α lies in span15 + K₁.
  let inSpan15 : HGerm4 → Prop := fun x =>
    ∃ c : {S : Finset (Fin 4) // S ≠ Finset.univ} → ℂ,
      x - ∑ S : {S : Finset (Fin 4) // S ≠ Finset.univ},
        algebraMap ℂ HGerm4 (c S) * (∏ i ∈ S.1, coordGerm i) ∈ tjurinaTrunc1
  have hsingle : ∀ (S : Finset (Fin 4)) (hS : S ≠ Finset.univ) (a : ℂ),
      inSpan15 (algebraMap ℂ HGerm4 a * ∏ i ∈ S, coordGerm i) := by
    intro S hS a
    refine ⟨fun T => if T = ⟨S, hS⟩ then a else 0, ?_⟩
    rw [Finset.sum_eq_single ⟨S, hS⟩]
    · simp
    · intro T _ hT; simp [hT]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hmon : ∀ α : Fin 4 →₀ ℕ, inSpan15 (α.prod fun i e => coordGerm i ^ e) := by
    intro α
    by_cases hdeg4 : 4 ≤ (α.sum fun _ e => e)
    · exact ⟨0, by simpa using hmon_deg4 α hdeg4⟩
    · by_cases hsq : ∃ i : Fin 4, 2 ≤ α i
      · obtain ⟨i, hi⟩ := hsq
        have htot : (α.sum fun _ e => e) = α i + ∑ k ∈ Finset.univ.erase i, α k := by
          rw [Finsupp.sum_of_support_subset α (Finset.subset_univ _) _ (fun _ _ => rfl),
            ← Finset.add_sum_erase Finset.univ (fun k => α k) (Finset.mem_univ i)]
        by_cases hdeg3 : (α.sum fun _ e => e) = 3
        · -- Either α i = 3 (rest 0) or α i = 2 and some l ≠ i has α l = 1.
          by_cases hai3 : α i = 3
          · have hrest : ∀ k ∈ Finset.univ.erase i, α k = 0 :=
              (Finset.sum_eq_zero_iff.mp (by omega))
            have heq : (α.prod fun k e => coordGerm k ^ e) = coordGerm i ^ 2 * coordGerm i := by
              rw [Finsupp.prod_of_support_subset α (Finset.subset_univ _) _ (fun _ _ =>
                  pow_zero _),
                ← Finset.mul_prod_erase Finset.univ (fun k => coordGerm k ^ α k)
                  (Finset.mem_univ i),
                Finset.prod_eq_one fun k hk => by rw [hrest k hk, pow_zero],
                mul_one, hai3, pow_succ]
            exact ⟨0, by simpa [heq] using hsq_m1 i i⟩
          · have hai2 : α i = 2 := by omega
            have hsum1 : ∑ k ∈ Finset.univ.erase i, α k = 1 := by omega
            obtain ⟨l, hl_mem, hll⟩ : ∃ l ∈ Finset.univ.erase i, α l ≠ 0 := by
              by_contra hall; push Not at hall
              rw [Finset.sum_eq_zero hall] at hsum1; exact one_ne_zero hsum1.symm
            have hal1 : α l = 1 := by
              have := Finset.single_le_sum (f := fun k => α k) (fun _ _ => Nat.zero_le _) hl_mem
              omega
            have hrest : ∀ k ∈ (Finset.univ.erase i).erase l, α k = 0 := by
              rw [← Finset.add_sum_erase _ _ hl_mem, hal1] at hsum1
              exact Finset.sum_eq_zero_iff.mp (by omega)
            have heq : (α.prod fun k e => coordGerm k ^ e) = coordGerm i ^ 2 * coordGerm l := by
              rw [Finsupp.prod_of_support_subset α (Finset.subset_univ _) _ (fun _ _ =>
                  pow_zero _),
                ← Finset.mul_prod_erase Finset.univ (fun k => coordGerm k ^ α k)
                  (Finset.mem_univ i),
                ← Finset.mul_prod_erase _ _ hl_mem,
                Finset.prod_eq_one fun k hk => by rw [hrest k hk, pow_zero],
                mul_one, hai2, hal1, pow_one]
            exact ⟨0, by simpa [heq] using hsq_m1 i l⟩
        · -- Total degree = 2, α i = 2, all other 0: z_i² ≡ -(1/3) ∏_{j ≠ i} z_j.
          have hai2 : α i = 2 := by omega
          have hrest : ∀ k ∈ Finset.univ.erase i, α k = 0 :=
            Finset.sum_eq_zero_iff.mp (by omega)
          have heq : (α.prod fun k e => coordGerm k ^ e) = coordGerm i ^ 2 := by
            rw [Finsupp.prod_of_support_subset α (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
              ← Finset.mul_prod_erase Finset.univ (fun k => coordGerm k ^ α k) (Finset.mem_univ i),
              Finset.prod_eq_one fun k hk => by rw [hrest k hk, pow_zero], mul_one, hai2]
          have hne : (Finset.univ.erase i : Finset (Fin 4)) ≠ Finset.univ := fun h =>
            (Finset.notMem_erase i Finset.univ) (h.symm ▸ Finset.mem_univ i)
          obtain ⟨c, hc⟩ := hsingle (Finset.univ.erase i) hne (-(3 : ℂ)⁻¹)
          refine ⟨c, ?_⟩
          have hdiff : coordGerm i ^ 2 -
              algebraMap ℂ HGerm4 (-(3 : ℂ)⁻¹) * (∏ j ∈ Finset.univ.erase i, coordGerm j) =
              algebraMap ℂ HGerm4 (3 : ℂ)⁻¹ * pderivGerm i (singGerm true) := by
            rw [hpd_eq i, map_neg]
            have : algebraMap ℂ HGerm4 (3 : ℂ)⁻¹ * algebraMap ℂ HGerm4 3 = 1 := by
              rw [← map_mul]; norm_num
            calc
              coordGerm i ^ 2 - -algebraMap ℂ HGerm4 3⁻¹ * ∏ j ∈ Finset.univ.erase i, coordGerm j
                  = 1 * coordGerm i ^ 2 +
                      algebraMap ℂ HGerm4 3⁻¹ * ∏ j ∈ Finset.univ.erase i, coordGerm j := by ring
              _ = (algebraMap ℂ HGerm4 3⁻¹ * algebraMap ℂ HGerm4 3) * coordGerm i ^ 2 +
                    algebraMap ℂ HGerm4 3⁻¹ * ∏ j ∈ Finset.univ.erase i, coordGerm j := by
                    rw [this]
              _ = _ := by ring
          rw [heq]
          have : coordGerm i ^ 2 - (∑ S, algebraMap ℂ HGerm4 (c S) * ∏ j ∈ S.1, coordGerm j) =
              (coordGerm i ^ 2 -
                algebraMap ℂ HGerm4 (-(3 : ℂ)⁻¹) * ∏ j ∈ Finset.univ.erase i, coordGerm j) +
              (algebraMap ℂ HGerm4 (-(3 : ℂ)⁻¹) * (∏ j ∈ Finset.univ.erase i, coordGerm j) -
                ∑ S, algebraMap ℂ HGerm4 (c S) * ∏ j ∈ S.1, coordGerm j) := by ring
          rw [this, hdiff]
          exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (hmem_pd i)) hc
      · -- Squarefree with degree ≤ 3!
        push Not at hsq
        let S : Finset (Fin 4) := Finset.univ.filter (fun i => α i = 1)
        have hSne : S ≠ Finset.univ := by
          intro hS
          have hall : ∀ i : Fin 4, α i = 1 := fun i => by
            have hi : i ∈ S := hS.symm ▸ Finset.mem_univ i
            exact (Finset.mem_filter.mp hi).2
          have htot : (α.sum fun _ e => e) = 4 := by
            rw [Finsupp.sum_of_support_subset α (Finset.subset_univ _) _ (fun _ _ => rfl)]
            simp [hall]
          omega
        have heq : (α.prod fun i e => coordGerm i ^ e) =
            algebraMap ℂ HGerm4 1 * ∏ i ∈ S, coordGerm i := by
          rw [map_one, one_mul,
            Finsupp.prod_of_support_subset α (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => α i = 1)]
          have h1 : (∏ i ∈ S, coordGerm i ^ α i) = ∏ i ∈ S, coordGerm i :=
            Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2, pow_one]
          have h0 : (∏ i ∈ Finset.univ.filter (fun i => ¬ α i = 1), coordGerm i ^ α i) = 1 :=
            Finset.prod_eq_one fun i hi => by
              have hlt := hsq i; have hne := (Finset.mem_filter.mp hi).2
              rw [show α i = 0 by omega, pow_zero]
          change (∏ i ∈ S, coordGerm i ^ α i) * _ = _
          rw [h1, h0, mul_one]
        rw [heq]; exact hsingle S hSne 1
  -- Combine with degree-4 Taylor approximation.
  obtain ⟨P, hP⟩ := taylor_mod_maxIdeal4_pow 4 γ
  have hPspan : inSpan15 (polyToGerm P) := by
    rw [P.as_sum, map_sum]
    have hadd : ∀ {u v : HGerm4}, inSpan15 u → inSpan15 v → inSpan15 (u + v) := by
      rintro u v ⟨cu, hu⟩ ⟨cv, hv⟩
      refine ⟨cu + cv, ?_⟩
      have : u + v - (∑ S, algebraMap ℂ HGerm4 ((cu + cv) S) * ∏ i ∈ S.1, coordGerm i) =
          (u - ∑ S, algebraMap ℂ HGerm4 (cu S) * ∏ i ∈ S.1, coordGerm i) +
          (v - ∑ S, algebraMap ℂ HGerm4 (cv S) * ∏ i ∈ S.1, coordGerm i) := by
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]; ring
      rw [this]; exact Ideal.add_mem _ hu hv
    have hsmul : ∀ (a : ℂ) {u : HGerm4}, inSpan15 u → inSpan15 (algebraMap ℂ HGerm4 a * u) := by
      rintro a u ⟨cu, hu⟩
      refine ⟨fun S => a * cu S, ?_⟩
      have : algebraMap ℂ HGerm4 a * u -
          (∑ S, algebraMap ℂ HGerm4 (a * cu S) * ∏ i ∈ S.1, coordGerm i) =
          algebraMap ℂ HGerm4 a *
            (u - ∑ S, algebraMap ℂ HGerm4 (cu S) * ∏ i ∈ S.1, coordGerm i) := by
        simp only [map_mul, mul_assoc, ← Finset.mul_sum]; ring
      rw [this]; exact Ideal.mul_mem_left _ _ hu
    refine Finset.sum_induction _ inSpan15 (fun _ _ => hadd) ⟨0, by simp⟩ fun α _ => ?_
    rw [MvPolynomial.monomial_eq, map_mul, polyToGerm, MvPolynomial.aeval_C]
    have hpr : polyToGerm (α.prod fun i e => MvPolynomial.X i ^ e) =
        α.prod fun i e => coordGerm i ^ e := by
      simp only [Finsupp.prod, map_prod, map_pow, polyToGerm, MvPolynomial.aeval_X]
    exact hsmul (MvPolynomial.coeff α P) (hpr.symm ▸ hmon α)
  obtain ⟨c, hc⟩ := hPspan
  refine ⟨c, ?_⟩
  have : γ - (∑ S, algebraMap ℂ HGerm4 (c S) * ∏ i ∈ S.1, coordGerm i) =
      (γ - polyToGerm P) +
      (polyToGerm P - ∑ S, algebraMap ℂ HGerm4 (c S) * ∏ i ∈ S.1, coordGerm i) := by ring
  rw [this]
  exact Ideal.add_mem _ (hmem_m5 hP) hc

/-- Squarefree differential operator `∏_{i ∈ S} ∂_i` followed by evaluation at `0`. -/
noncomputable def sqfreeOp (l : List (Fin 4)) : HGerm4 →ₗ[ℂ] HGerm4 :=
  l.foldr (fun i acc => (pderivGerm i).comp acc) LinearMap.id

noncomputable def sqfreeEval (S : Finset (Fin 4)) : HGerm4 →ₗ[ℂ] ℂ :=
  ev0.toLinearMap.comp (sqfreeOp (Finset.univ.filter (· ∈ S)).toList)

lemma sqfreeEval_vanishes_on_sqIdeal4 (S : Finset (Fin 4)) {γ : HGerm4} (hγ : γ ∈ sqIdeal4) :
    sqfreeEval S γ = 0 := by
  have hlist : ∀ (i : Fin 4) (l : List (Fin 4)), i ∉ l → ∀ q : HGerm4,
      sqfreeOp l (q * coordGerm i) ∈ Ideal.span {coordGerm i} := by
    intro i l hil
    induction l with
    | nil => intro q; exact Ideal.mul_mem_left _ q (Ideal.subset_span rfl)
    | cons a t iht =>
      intro q
      have hai : a ≠ i := fun h => hil (h ▸ List.mem_cons_self)
      have hit : i ∉ t := fun h => hil (List.mem_cons_of_mem a h)
      obtain ⟨r, hr⟩ : ∃ r, sqfreeOp t (q * coordGerm i) = r * coordGerm i := by
        have hm := iht hit q
        rw [Ideal.mem_span_singleton] at hm
        rcases hm with ⟨r, hr⟩
        exact ⟨r, hr.trans (mul_comm _ _)⟩
      simp only [sqfreeOp, List.foldr_cons, LinearMap.comp_apply]
      change pderivGerm a (sqfreeOp t (q * coordGerm i)) ∈ _
      rw [hr, pderivGerm_mul, pderivGerm_coord a i, if_neg hai, mul_zero, zero_add]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  have hsq : ∀ (i : Fin 4) (l : List (Fin 4)), l.Nodup → ∀ q : HGerm4,
      sqfreeOp l (q * coordGerm i ^ 2) ∈ Ideal.span {coordGerm i} := by
    intro i l hnd
    induction l with
    | nil =>
      intro q; rw [sq, ← mul_assoc]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    | cons a t iht =>
      intro q
      rcases List.nodup_cons.mp hnd with ⟨hat, hndt⟩
      simp only [sqfreeOp, List.foldr_cons, LinearMap.comp_apply]
      change pderivGerm a (sqfreeOp t (q * coordGerm i ^ 2)) ∈ _
      by_cases hai : a = i
      · subst hai
        -- Here a ∉ t, so sqfreeOp t ((q * z_a) * z_a) = r * z_a; need r ∈ (z_a)!
        have hdouble : ∀ (m : List (Fin 4)), a ∉ m → ∀ q₀ : HGerm4,
            sqfreeOp m (q₀ * coordGerm a ^ 2) ∈ Ideal.span {coordGerm a ^ 2} := by
          intro m ham
          induction m with
          | nil => intro q₀; exact Ideal.mul_mem_left _ q₀ (Ideal.subset_span rfl)
          | cons b u ihu =>
            intro q₀
            have hba : b ≠ a := fun h => ham (h ▸ List.mem_cons_self)
            have hau : a ∉ u := fun h => ham (List.mem_cons_of_mem b h)
            have hm := ihu hau q₀
            rw [Ideal.mem_span_singleton] at hm
            rcases hm with ⟨r, hr⟩
            change pderivGerm b (sqfreeOp u (q₀ * coordGerm a ^ 2)) ∈ _
            rw [hr, pderivGerm_mul, sq (coordGerm a), pderivGerm_mul, pderivGerm_coord b a,
              if_neg hba]
            have hsimp : coordGerm a * coordGerm a * pderivGerm b r +
                (coordGerm a * 0 + 0 * coordGerm a) * r =
                pderivGerm b r * (coordGerm a * coordGerm a) := by ring
            rw [hsimp]
            exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
        have hm := hdouble t hat q
        rw [Ideal.mem_span_singleton] at hm
        rcases hm with ⟨r, hr⟩
        rw [hr, mul_comm, pderivGerm_mul, sq, pderivGerm_mul, pderivGerm_coord a a, if_pos rfl,
          mul_one, one_mul]
        have : r * (coordGerm a + coordGerm a) + pderivGerm a r * (coordGerm a * coordGerm a) =
            (r + r + pderivGerm a r * coordGerm a) * coordGerm a := by ring
        rw [this]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
      · have hm := iht hndt q
        rw [Ideal.mem_span_singleton] at hm
        rcases hm with ⟨r, hr⟩
        rw [hr, mul_comm, pderivGerm_mul, pderivGerm_coord a i, if_neg hai, mul_zero, zero_add]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  have hmul_zero : ∀ (i : Fin 4) (q : HGerm4), sqfreeEval S (q * coordGerm i ^ 2) = 0 := by
    intro i q
    let L := (Finset.univ.filter (· ∈ S)).toList
    have hm := hsq i L (Finset.nodup_toList _) q
    rw [Ideal.mem_span_singleton] at hm
    rcases hm with ⟨r, hr⟩
    change ev0 (sqfreeOp L (q * coordGerm i ^ 2)) = 0
    rw [hr, map_mul]
    have h0 : ev0 (coordGerm i) = 0 := rfl
    rw [h0, zero_mul]
  rw [sqIdeal4, Ideal.mem_span_range_iff_exists_fun] at hγ
  rcases hγ with ⟨q, rfl⟩
  rw [map_sum]
  exact Finset.sum_eq_zero fun i _ => hmul_zero i (q i)

lemma sqfreeEval_prod (S T : Finset (Fin 4)) :
    sqfreeEval S (∏ i ∈ T, coordGerm i) = if S = T then 1 else 0 := by
  have hop : ∀ (l : List (Fin 4)), l.Nodup → ∀ (U : Finset (Fin 4)),
      sqfreeOp l (∏ i ∈ U, coordGerm i) =
        if (∀ a ∈ l, a ∈ U) then ∏ i ∈ U \ l.toFinset, coordGerm i else 0 := by
    intro l hnd
    induction l with
    | nil => intro U; simp [sqfreeOp]
    | cons a t iht =>
      intro U
      rcases List.nodup_cons.mp hnd with ⟨hat, hndt⟩
      simp only [sqfreeOp, List.foldr_cons, LinearMap.comp_apply]
      change pderivGerm a (sqfreeOp t (∏ i ∈ U, coordGerm i)) = _
      rw [iht hndt U]
      by_cases ht : ∀ b ∈ t, b ∈ U
      · rw [if_pos ht]
        have hstep : ∀ V : Finset (Fin 4),
            pderivGerm a (∏ i ∈ V, coordGerm i) =
              if a ∈ V then ∏ i ∈ V.erase a, coordGerm i else 0 := by
          intro V
          induction V using Finset.induction_on with
          | empty => simp [pderivGerm_const a 1 |> fun h => by simpa using h]
          | @insert b V hbV ihV =>
            rw [Finset.prod_insert hbV, pderivGerm_mul, ihV, pderivGerm_coord a b]
            by_cases hab : a = b
            · subst hab
              simp [hbV]
            · rw [if_neg hab, zero_mul, add_zero]
              by_cases haV : a ∈ V
              · rw [if_pos haV, if_pos (Finset.mem_insert_of_mem haV),
                  Finset.erase_insert_of_ne (Ne.symm hab),
                  Finset.prod_insert (fun h => hbV (Finset.mem_of_mem_erase h))]
              · have hni : a ∉ insert b V := by simp [haV, hab]
                rw [if_neg haV, if_neg hni, mul_zero]
        rw [hstep]
        by_cases haU : a ∈ U
        · have ha_mem : a ∈ U \ t.toFinset :=
            Finset.mem_sdiff.mpr ⟨haU, by simpa using hat⟩
          have hall : ∀ x ∈ a :: t, x ∈ U := by
            intro x hx; rcases List.mem_cons.mp hx with rfl | hxt
            · exact haU
            · exact ht x hxt
          rw [if_pos ha_mem, if_pos hall]
          congr 1; ext x; simp [and_left_comm, eq_comm]
        · have hnmem : a ∉ U \ t.toFinset := fun h => haU (Finset.mem_sdiff.mp h).1
          have hnall : ¬ ∀ x ∈ a :: t, x ∈ U := fun h => haU (h a List.mem_cons_self)
          rw [if_neg hnmem, if_neg hnall]
      · have hnall : ¬ ∀ x ∈ a :: t, x ∈ U :=
          fun h => ht (fun b hb => h b (List.mem_cons_of_mem a hb))
        rw [if_neg ht, if_neg hnall, map_zero]
  set l := (Finset.univ.filter (· ∈ S)).toList
  have hmem_l : ∀ a : Fin 4, a ∈ l ↔ a ∈ S := by simp [l]
  have hfin_l : l.toFinset = S := by ext a; simp [l]
  change ev0 (sqfreeOp l (∏ i ∈ T, coordGerm i)) = _
  rw [hop l (Finset.nodup_toList _) T, hfin_l]
  by_cases hsub : S ⊆ T
  · have hall : ∀ a ∈ l, a ∈ T := fun a ha => hsub ((hmem_l a).mp ha)
    rw [if_pos hall]
    by_cases heq : S = T
    · subst heq; simp
    · rw [if_neg heq]
      obtain ⟨j, hjT, hjS⟩ : ∃ j ∈ T, j ∉ S := by
        by_contra hc; push Not at hc
        exact heq (Finset.Subset.antisymm hsub hc)
      have hj : j ∈ T \ S := Finset.mem_sdiff.mpr ⟨hjT, hjS⟩
      rw [← Finset.mul_prod_erase _ _ hj, map_mul]
      exact zero_mul _
  · have hnall : ¬ ∀ a ∈ l, a ∈ T := fun h => hsub (fun a ha => h a ((hmem_l a).mpr ha))
    have hne : S ≠ T := fun h => hsub (le_of_eq h)
    rw [if_neg hnall, if_neg hne, map_zero]

/-! ### 1c. Extracting the ambient holomorphic map and deriving `16 ≤ 15` -/

/-- Canonical stalk algebra `𝒪_{ℂ^4, 0} ⧸ (f_b)` of `singSpace b` at the origin. -/
abbrev SingStalk (b : Bool) : Type :=
  ModelStalk (isOpen_univ : IsOpen (Set.univ : Set (CAff 4)))
    (differentiableOn_singFun b) 0 (Set.mem_univ 0)

noncomputable def singQuot (b : Bool) : HGerm4 →ₐ[ℂ] SingStalk b :=
  Ideal.Quotient.mkₐ ℂ _

lemma mem_singIdeal_iff (b : Bool) (γ : HGerm4) :
    singQuot b γ = 0 ↔ ∃ u : HGerm4, γ = u * singGerm b := by
  change Ideal.Quotient.mk _ γ = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem]
  have hset : Set.range (fun _ : Fin 1 => mkHolGerm (singFun b) isOpen_univ
      (differentiable_singFun b).differentiableOn 0 (Set.mem_univ 0)) = {singGerm b} := by
    ext x; exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨0, h.symm⟩⟩
  have hspan : modelIdeal (isOpen_univ : IsOpen (Set.univ : Set (CAff 4)))
      (differentiableOn_singFun b) 0 (Set.mem_univ 0) = Ideal.span {singGerm b} :=
    congrArg Ideal.span hset
  rw [hspan, Ideal.mem_span_singleton]
  exact ⟨fun ⟨u, hu⟩ => ⟨u, hu.trans (mul_comm _ _)⟩,
    fun ⟨u, hu⟩ => ⟨u, hu.trans (mul_comm _ _)⟩⟩

noncomputable def evSing (b : Bool) : SingStalk b →ₐ[ℂ] ℂ where
  toFun := Quotient.lift (fun γ : HGerm4 => ev0 γ) (fun γ₁ γ₂ h => by
    have hmem : γ₁ - γ₂ ∈ modelIdeal (isOpen_univ : IsOpen (Set.univ : Set (CAff 4)))
        (differentiableOn_singFun b) 0 (Set.mem_univ 0) :=
      (Submodule.quotientRel_def _).mp h
    obtain ⟨u, hu⟩ := (mem_singIdeal_iff b (γ₁ - γ₂)).mp
      ((Ideal.Quotient.eq_zero_iff_mem).mpr hmem)
    have h0 : ev0 (γ₁ - γ₂) = 0 := by
      rw [hu, map_mul]
      have hs0 : ev0 (singGerm b) = 0 := (singOrigin b).2.2 0
      rw [hs0, mul_zero]
    exact sub_eq_zero.mp ((map_sub ev0 γ₁ γ₂).symm.trans h0))
  map_one' := rfl
  map_mul' q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun _ _ => map_mul ev0 _ _
  map_zero' := rfl
  map_add' q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun _ _ => map_add ev0 _ _
  commutes' _ := rfl

lemma stalkAlgEquiv_of_iso
    (h : AreAnalyticallyIsomorphicGerms (singSpace false) (singOrigin false)
      (singSpace true) (singOrigin true)) :
    Nonempty (SingStalk true ≃ₐ[ℂ] SingStalk false) := by
  obtain ⟨U₀, U₁, h0₀, h0₁, e, he0⟩ := h
  change TopologicalSpace.Opens (singCSheaf false).Carrier at U₀
  change TopologicalSpace.Opens (singCSheaf true).Carrier at U₁

  change CSheafIso (((singCSheaf false).restrict U₀)) (((singCSheaf true).restrict U₁)) at e
  change e.hom.toFun ⟨singOrigin false, h0₀⟩ = ⟨singOrigin true, h0₁⟩ at he0
  let openOf (b : Bool) (U : TopologicalSpace.Opens (singCSheaf b).Carrier)
      (Ω : Set (CAff 4)) (hΩ : IsOpen Ω) : TopologicalSpace.Opens U :=
    ⟨{w : U | w.1.1 ∈ Ω}, isOpen_induced_iff.mpr
      ⟨{z : (singSpace b).space.Carrier | z.1 ∈ Ω},
        hΩ.preimage (continuous_subtype_val : Continuous (Subtype.val :
          ModelCarrier (Set.univ : Set (CAff 4)) (fun _ : Fin 1 => singFun b) → CAff 4)), rfl⟩⟩
  let secOf (b : Bool) (U : TopologicalSpace.Opens (singCSheaf b).Carrier)
      (Ω : Set (CAff 4)) (hΩ : IsOpen Ω) (g : CAff 4 → ℂ) (hg : DifferentiableOn ℂ g Ω) :
      modelSecSubalgebra isOpen_univ (differentiableOn_singFun b)
        (opensMapSubtype U (openOf b U Ω hΩ)) :=
    ⟨fun w => mkModelStalk isOpen_univ (differentiableOn_singFun b) g hΩ hg w.1.1
        (Set.mem_univ _) (by obtain ⟨u, hu, hue⟩ := w.2; rw [← hue]; exact hu),
     fun w₀ => ⟨Ω, hΩ, g, hg,
        by obtain ⟨u, hu, hue⟩ := w₀.2; rw [← hue]; exact hu,
        fun _ _ => rfl⟩⟩
  let pullHom (γ : HGerm4) : SingStalk false :=
    let Ω := Classical.choose γ.2
    let g := Classical.choose (Classical.choose_spec γ.2)
    have hs := Classical.choose_spec (Classical.choose_spec γ.2)
    let W := openOf true U₁ Ω hs.1
    let σ := e.hom.app W (secOf true U₁ Ω hs.1 g hs.2.2.1)
    have hmem : (⟨singOrigin false, h0₀⟩ : U₀) ∈
        W.comap ⟨e.hom.toFun, e.hom.continuous_toFun⟩ := by
      change (e.hom.toFun ⟨singOrigin false, h0₀⟩).1.1 ∈ Ω
      rw [he0]; exact hs.2.1
    σ.1 ⟨singOrigin false, ⟨⟨singOrigin false, h0₀⟩, hmem, rfl⟩⟩
  have pullHom_spec : ∀ {Ω : Set (CAff 4)} (hΩ : IsOpen Ω) (h0 : (0 : CAff 4) ∈ Ω)
      (g : CAff 4 → ℂ) (hg : DifferentiableOn ℂ g Ω) (γ : HGerm4),
      γ.1 = (g : Filter.Germ (𝓝 (0 : CAff 4)) ℂ) →
      pullHom γ = (e.hom.app (openOf true U₁ Ω hΩ) (secOf true U₁ Ω hΩ g hg)).1
        ⟨singOrigin false, ⟨⟨singOrigin false, h0₀⟩,
          by change (e.hom.toFun ⟨singOrigin false, h0₀⟩).1.1 ∈ Ω; rw [he0]; exact h0, rfl⟩⟩ := by
    intro Ω hΩ h0 g hg γ hγ
    set hs := Classical.choose_spec (Classical.choose_spec γ.2)
    set Ω' := Classical.choose γ.2
    set g' := Classical.choose (Classical.choose_spec γ.2)
    have hev : g' =ᶠ[𝓝 (0 : CAff 4)] g := Filter.Germ.coe_eq.mp (hs.2.2.2.trans hγ)
    obtain ⟨Ω₀, hΩ₀sub, hΩ₀open, h0Ω₀⟩ :=
      mem_nhds_iff.mp (Filter.inter_mem (Filter.inter_mem (hs.1.mem_nhds hs.2.1) (hΩ.mem_nhds h0))
          hev)
    have hsub1 : openOf true U₁ Ω₀ hΩ₀open ≤ openOf true U₁ Ω' hs.1 :=
      fun _ hw => (hΩ₀sub hw).1.1
    have hsub2 : openOf true U₁ Ω₀ hΩ₀open ≤ openOf true U₁ Ω hΩ :=
      fun _ hw => (hΩ₀sub hw).1.2
    have hres_eq : (((singCSheaf true).restrict U₁)).res hsub1
        (secOf true U₁ Ω' hs.1 g' hs.2.2.1) =
        (((singCSheaf true).restrict U₁)).res hsub2 (secOf true U₁ Ω hΩ g hg) := by
      apply Subtype.ext; funext w
      obtain ⟨u, hu, hue⟩ := w.2
      have hwu : w.1.1 ∈ Ω₀ := hue ▸ hu
      change mkModelStalk _ _ g' hs.1 hs.2.2.1 w.1.1 _ _ =
        mkModelStalk _ _ g hΩ hg w.1.1 _ _
      refine congrArg (Ideal.Quotient.mk _) (Subtype.ext (Filter.Germ.coe_eq.mpr ?_))
      filter_upwards [hΩ₀open.mem_nhds hwu] with z hz
      exact (hΩ₀sub hz).2
    have hnat1 := e.hom.naturality hsub1 (secOf true U₁ Ω' hs.1 g' hs.2.2.1)
    have hnat2 := e.hom.naturality hsub2 (secOf true U₁ Ω hΩ g hg)
    have happ : e.hom.app (openOf true U₁ Ω₀ hΩ₀open)
        ((((singCSheaf true).restrict U₁)).res hsub1 (secOf true U₁ Ω' hs.1 g' hs.2.2.1)) =
        e.hom.app (openOf true U₁ Ω₀ hΩ₀open)
        ((((singCSheaf true).restrict U₁)).res hsub2 (secOf true U₁ Ω hΩ g hg)) :=
      congrArg _ hres_eq
    rw [hnat1, hnat2] at happ
    have hm0 : (⟨singOrigin false, h0₀⟩ : U₀) ∈
        (openOf true U₁ Ω₀ hΩ₀open).comap ⟨e.hom.toFun, e.hom.continuous_toFun⟩ := by
      change (e.hom.toFun ⟨singOrigin false, h0₀⟩).1.1 ∈ Ω₀; rw [he0]; exact h0Ω₀
    exact congrFun (congrArg Subtype.val happ)
      ⟨singOrigin false, ⟨⟨singOrigin false, h0₀⟩, hm0, rfl⟩⟩
  have pullHom_sing : pullHom (singGerm true) = 0 := by
    rw [pullHom_spec isOpen_univ (Set.mem_univ 0) (singFun true)
      (differentiable_singFun true).differentiableOn (singGerm true) rfl]
    have hsec0 : secOf true U₁ Set.univ isOpen_univ (singFun true)
        (differentiable_singFun true).differentiableOn = 0 := by
      apply Subtype.ext; funext w
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span ⟨(0 : Fin 1), rfl⟩)
    rw [hsec0]; exact congrFun (congrArg Subtype.val (e.hom.app _).map_zero) _
  have pullHom_alg : ∃ F : HGerm4 →ₐ[ℂ] SingStalk false, ∀ γ, F γ = pullHom γ := by
    refine ⟨{ toFun := pullHom
              map_one' := by
                rw [pullHom_spec isOpen_univ (Set.mem_univ 0) 1 (differentiableOn_const 1) 1 rfl]
                have : secOf true U₁ Set.univ isOpen_univ 1 (differentiableOn_const 1) = 1 :=
                  Subtype.ext (funext fun _ => rfl)
                rw [this]; exact congrFun (congrArg Subtype.val (e.hom.app _).map_one) _
              map_mul' := fun γ₁ γ₂ => by
                rcases γ₁ with ⟨_, Ω₁, g₁, hΩ₁, h0₁, hg₁, rfl⟩
                rcases γ₂ with ⟨_, Ω₂, g₂, hΩ₂, h0₂, hg₂, rfl⟩
                have h1 := pullHom_spec (hΩ₁.inter hΩ₂) ⟨h0₁, h0₂⟩ (g₁ * g₂)
                  ((hg₁.mono Set.inter_subset_left).mul (hg₂.mono Set.inter_subset_right))
                  (mkHolGerm g₁ hΩ₁ hg₁ 0 h0₁ * mkHolGerm g₂ hΩ₂ hg₂ 0 h0₂) rfl
                have h2 := pullHom_spec (hΩ₁.inter hΩ₂) ⟨h0₁, h0₂⟩ g₁
                  (hg₁.mono Set.inter_subset_left) (mkHolGerm g₁ hΩ₁ hg₁ 0 h0₁) rfl
                have h3 := pullHom_spec (hΩ₁.inter hΩ₂) ⟨h0₁, h0₂⟩ g₂
                  (hg₂.mono Set.inter_subset_right) (mkHolGerm g₂ hΩ₂ hg₂ 0 h0₂) rfl
                change pullHom (mkHolGerm g₁ hΩ₁ hg₁ 0 h0₁ * mkHolGerm g₂ hΩ₂ hg₂ 0 h0₂) =
                  pullHom (mkHolGerm g₁ hΩ₁ hg₁ 0 h0₁) * pullHom (mkHolGerm g₂ hΩ₂ hg₂ 0 h0₂)
                rw [h1, h2, h3]
                have hsm : secOf true U₁ (Ω₁ ∩ Ω₂) (hΩ₁.inter hΩ₂) (g₁ * g₂)
                    ((hg₁.mono Set.inter_subset_left).mul (hg₂.mono Set.inter_subset_right)) =
                    secOf true U₁ (Ω₁ ∩ Ω₂) (hΩ₁.inter hΩ₂) g₁ (hg₁.mono Set.inter_subset_left) *
                    secOf true U₁ (Ω₁ ∩ Ω₂) (hΩ₁.inter hΩ₂) g₂ (hg₂.mono Set.inter_subset_right) :=
                  Subtype.ext rfl
                rw [hsm]; exact congrFun (congrArg Subtype.val ((e.hom.app _).map_mul _ _)) _
              map_zero' := by
                rw [pullHom_spec isOpen_univ (Set.mem_univ 0) 0 (differentiableOn_const 0) 0 rfl]
                have : secOf true U₁ Set.univ isOpen_univ 0 (differentiableOn_const 0) = 0 :=
                  Subtype.ext (funext fun _ => rfl)
                rw [this]; exact congrFun (congrArg Subtype.val (e.hom.app _).map_zero) _
              map_add' := fun γ₁ γ₂ => by
                rcases γ₁ with ⟨_, Ω₁, g₁, hΩ₁, h0₁, hg₁, rfl⟩
                rcases γ₂ with ⟨_, Ω₂, g₂, hΩ₂, h0₂, hg₂, rfl⟩
                have h1 := pullHom_spec (hΩ₁.inter hΩ₂) ⟨h0₁, h0₂⟩ (g₁ + g₂)
                  ((hg₁.mono Set.inter_subset_left).add (hg₂.mono Set.inter_subset_right))
                  (mkHolGerm g₁ hΩ₁ hg₁ 0 h0₁ + mkHolGerm g₂ hΩ₂ hg₂ 0 h0₂) rfl
                have h2 := pullHom_spec (hΩ₁.inter hΩ₂) ⟨h0₁, h0₂⟩ g₁
                  (hg₁.mono Set.inter_subset_left) (mkHolGerm g₁ hΩ₁ hg₁ 0 h0₁) rfl
                have h3 := pullHom_spec (hΩ₁.inter hΩ₂) ⟨h0₁, h0₂⟩ g₂
                  (hg₂.mono Set.inter_subset_right) (mkHolGerm g₂ hΩ₂ hg₂ 0 h0₂) rfl
                change pullHom (mkHolGerm g₁ hΩ₁ hg₁ 0 h0₁ + mkHolGerm g₂ hΩ₂ hg₂ 0 h0₂) =
                  pullHom (mkHolGerm g₁ hΩ₁ hg₁ 0 h0₁) + pullHom (mkHolGerm g₂ hΩ₂ hg₂ 0 h0₂)
                rw [h1, h2, h3]
                have hsa : secOf true U₁ (Ω₁ ∩ Ω₂) (hΩ₁.inter hΩ₂) (g₁ + g₂)
                    ((hg₁.mono Set.inter_subset_left).add (hg₂.mono Set.inter_subset_right)) =
                    secOf true U₁ (Ω₁ ∩ Ω₂) (hΩ₁.inter hΩ₂) g₁ (hg₁.mono Set.inter_subset_left) +
                    secOf true U₁ (Ω₁ ∩ Ω₂) (hΩ₁.inter hΩ₂) g₂ (hg₂.mono Set.inter_subset_right) :=
                  Subtype.ext rfl
                rw [hsa]; exact congrFun (congrArg Subtype.val ((e.hom.app _).map_add _ _)) _
              commutes' := fun c => by
                rw [pullHom_spec isOpen_univ (Set.mem_univ 0) (fun _ => c)
                  (differentiableOn_const c) (algebraMap ℂ HGerm4 c) rfl]
                have : secOf true U₁ Set.univ isOpen_univ (fun _ => c)
                    (differentiableOn_const c) = algebraMap ℂ _ c :=
                        Subtype.ext (funext fun _ => rfl)
                rw [this]; exact congrFun (congrArg Subtype.val ((e.hom.app _).commutes c)) _ },
                    fun _ => rfl⟩
  obtain ⟨Fhom, hFhom⟩ := pullHom_alg
  have hker_hom : ∀ γ ∈ modelIdeal (isOpen_univ : IsOpen (Set.univ : Set (CAff 4)))
      (differentiableOn_singFun true) 0 (Set.mem_univ 0), Fhom γ = 0 := by
    intro γ hγ
    obtain ⟨u, rfl⟩ := (mem_singIdeal_iff true γ).mp ((Ideal.Quotient.eq_zero_iff_mem).mpr hγ)
    rw [map_mul, hFhom (singGerm true), pullHom_sing, mul_zero]
  let Φhom : SingStalk true →ₐ[ℂ] SingStalk false := Ideal.Quotient.liftₐ _ Fhom hker_hom
  -- Symmetrically define Φinv using e.inv.
  have he0' : e.inv.toFun ⟨singOrigin true, h0₁⟩ = ⟨singOrigin false, h0₀⟩ := by
    rw [← he0]; exact e.left_inv ⟨singOrigin false, h0₀⟩
  let pullInv (γ : HGerm4) : SingStalk true :=
    let Ω := Classical.choose γ.2
    let g := Classical.choose (Classical.choose_spec γ.2)
    have hs := Classical.choose_spec (Classical.choose_spec γ.2)
    let W := openOf false U₀ Ω hs.1
    let σ := e.inv.app W (secOf false U₀ Ω hs.1 g hs.2.2.1)
    have hmem : (⟨singOrigin true, h0₁⟩ : U₁) ∈
        W.comap ⟨e.inv.toFun, e.inv.continuous_toFun⟩ := by
      change (e.inv.toFun ⟨singOrigin true, h0₁⟩).1.1 ∈ Ω; rw [he0']; exact hs.2.1
    σ.1 ⟨singOrigin true, ⟨⟨singOrigin true, h0₁⟩, hmem, rfl⟩⟩
  have pullInv_spec : ∀ {Ω : Set (CAff 4)} (hΩ : IsOpen Ω) (h0 : (0 : CAff 4) ∈ Ω)
      (g : CAff 4 → ℂ) (hg : DifferentiableOn ℂ g Ω) (γ : HGerm4),
      γ.1 = (g : Filter.Germ (𝓝 (0 : CAff 4)) ℂ) →
      pullInv γ = (e.inv.app (openOf false U₀ Ω hΩ) (secOf false U₀ Ω hΩ g hg)).1
        ⟨singOrigin true, ⟨⟨singOrigin true, h0₁⟩,
          by change (e.inv.toFun ⟨singOrigin true, h0₁⟩).1.1 ∈ Ω; rw [he0']; exact h0, rfl⟩⟩ := by
    intro Ω hΩ h0 g hg γ hγ
    set hs := Classical.choose_spec (Classical.choose_spec γ.2)
    set Ω' := Classical.choose γ.2
    set g' := Classical.choose (Classical.choose_spec γ.2)
    have hev : g' =ᶠ[𝓝 (0 : CAff 4)] g := Filter.Germ.coe_eq.mp (hs.2.2.2.trans hγ)
    obtain ⟨Ω₀, hΩ₀sub, hΩ₀open, h0Ω₀⟩ :=
      mem_nhds_iff.mp (Filter.inter_mem (Filter.inter_mem (hs.1.mem_nhds hs.2.1) (hΩ.mem_nhds h0))
          hev)
    have hsub1 : openOf false U₀ Ω₀ hΩ₀open ≤ openOf false U₀ Ω' hs.1 :=
      fun _ hw => (hΩ₀sub hw).1.1
    have hsub2 : openOf false U₀ Ω₀ hΩ₀open ≤ openOf false U₀ Ω hΩ :=
      fun _ hw => (hΩ₀sub hw).1.2
    have hres_eq : (((singCSheaf false).restrict U₀)).res hsub1
        (secOf false U₀ Ω' hs.1 g' hs.2.2.1) =
        (((singCSheaf false).restrict U₀)).res hsub2 (secOf false U₀ Ω hΩ g hg) := by
      apply Subtype.ext; funext w
      obtain ⟨u, hu, hue⟩ := w.2
      have hwu : w.1.1 ∈ Ω₀ := hue ▸ hu
      refine congrArg (Ideal.Quotient.mk _) (Subtype.ext (Filter.Germ.coe_eq.mpr ?_))
      filter_upwards [hΩ₀open.mem_nhds hwu] with z hz
      exact (hΩ₀sub hz).2
    have hn1 := e.inv.naturality hsub1 (secOf false U₀ Ω' hs.1 g' hs.2.2.1)
    have hn2 := e.inv.naturality hsub2 (secOf false U₀ Ω hΩ g hg)
    have happ := (hn1.symm.trans
      (congrArg (e.inv.app (openOf false U₀ Ω₀ hΩ₀open)) hres_eq)).trans hn2
    have hm0 : (⟨singOrigin true, h0₁⟩ : U₁) ∈
        (openOf false U₀ Ω₀ hΩ₀open).comap ⟨e.inv.toFun, e.inv.continuous_toFun⟩ := by
      change (e.inv.toFun ⟨singOrigin true, h0₁⟩).1.1 ∈ Ω₀; rw [he0']; exact h0Ω₀
    exact congrFun (congrArg Subtype.val happ)
      ⟨singOrigin true, ⟨⟨singOrigin true, h0₁⟩, hm0, rfl⟩⟩
  let Finv : HGerm4 →ₐ[ℂ] SingStalk true :=
    { toFun := pullInv
      map_one' := by
        rw [pullInv_spec isOpen_univ (Set.mem_univ 0) 1 (differentiableOn_const 1) 1 rfl]
        have : secOf false U₀ Set.univ isOpen_univ 1 (differentiableOn_const 1) = 1 :=
          Subtype.ext rfl
        rw [this]; exact congrFun (congrArg Subtype.val (e.inv.app _).map_one) _
      map_mul' := fun γ₁ γ₂ => by
        rcases γ₁ with ⟨_, Ω₁, g₁, hΩ₁, h0₁', hg₁, rfl⟩
        rcases γ₂ with ⟨_, Ω₂, g₂, hΩ₂, h0₂', hg₂, rfl⟩
        rw [pullInv_spec (hΩ₁.inter hΩ₂) ⟨h0₁', h0₂'⟩ (g₁ * g₂)
              ((hg₁.mono Set.inter_subset_left).mul (hg₂.mono Set.inter_subset_right)) _ rfl,
            pullInv_spec (hΩ₁.inter hΩ₂) ⟨h0₁', h0₂'⟩ g₁ (hg₁.mono Set.inter_subset_left) _ rfl,
            pullInv_spec (hΩ₁.inter hΩ₂) ⟨h0₁', h0₂'⟩ g₂ (hg₂.mono Set.inter_subset_right) _ rfl]
        have hsm : secOf false U₀ (Ω₁ ∩ Ω₂) (hΩ₁.inter hΩ₂) (g₁ * g₂)
            ((hg₁.mono Set.inter_subset_left).mul (hg₂.mono Set.inter_subset_right)) =
            secOf false U₀ (Ω₁ ∩ Ω₂) (hΩ₁.inter hΩ₂) g₁ (hg₁.mono Set.inter_subset_left) *
            secOf false U₀ (Ω₁ ∩ Ω₂) (hΩ₁.inter hΩ₂) g₂ (hg₂.mono Set.inter_subset_right) :=
          Subtype.ext rfl
        rw [hsm]; exact congrFun (congrArg Subtype.val ((e.inv.app _).map_mul _ _)) _
      map_zero' := by
        rw [pullInv_spec isOpen_univ (Set.mem_univ 0) 0 (differentiableOn_const 0) 0 rfl]
        have : secOf false U₀ Set.univ isOpen_univ 0 (differentiableOn_const 0) = 0 :=
          Subtype.ext rfl
        rw [this]; exact congrFun (congrArg Subtype.val (e.inv.app _).map_zero) _
      map_add' := fun γ₁ γ₂ => by
        rcases γ₁ with ⟨_, Ω₁, g₁, hΩ₁, h0₁', hg₁, rfl⟩
        rcases γ₂ with ⟨_, Ω₂, g₂, hΩ₂, h0₂', hg₂, rfl⟩
        rw [pullInv_spec (hΩ₁.inter hΩ₂) ⟨h0₁', h0₂'⟩ (g₁ + g₂)
              ((hg₁.mono Set.inter_subset_left).add (hg₂.mono Set.inter_subset_right)) _ rfl,
            pullInv_spec (hΩ₁.inter hΩ₂) ⟨h0₁', h0₂'⟩ g₁ (hg₁.mono Set.inter_subset_left) _ rfl,
            pullInv_spec (hΩ₁.inter hΩ₂) ⟨h0₁', h0₂'⟩ g₂ (hg₂.mono Set.inter_subset_right) _ rfl]
        have hsa : secOf false U₀ (Ω₁ ∩ Ω₂) (hΩ₁.inter hΩ₂) (g₁ + g₂)
            ((hg₁.mono Set.inter_subset_left).add (hg₂.mono Set.inter_subset_right)) =
            secOf false U₀ (Ω₁ ∩ Ω₂) (hΩ₁.inter hΩ₂) g₁ (hg₁.mono Set.inter_subset_left) +
            secOf false U₀ (Ω₁ ∩ Ω₂) (hΩ₁.inter hΩ₂) g₂ (hg₂.mono Set.inter_subset_right) :=
          Subtype.ext rfl
        rw [hsa]; exact congrFun (congrArg Subtype.val ((e.inv.app _).map_add _ _)) _
      commutes' := fun c => by
        rw [pullInv_spec isOpen_univ (Set.mem_univ 0) (fun _ => c)
          (differentiableOn_const c) (algebraMap ℂ HGerm4 c) rfl]
        have : secOf false U₀ Set.univ isOpen_univ (fun _ => c)
            (differentiableOn_const c) = algebraMap ℂ _ c := Subtype.ext (funext fun _ => rfl)
        rw [this]; exact congrFun (congrArg Subtype.val ((e.inv.app _).commutes c)) _ }
  have hker_inv : ∀ γ ∈ modelIdeal (isOpen_univ : IsOpen (Set.univ : Set (CAff 4)))
      (differentiableOn_singFun false) 0 (Set.mem_univ 0), Finv γ = 0 := by
    intro γ hγ
    obtain ⟨u, rfl⟩ := (mem_singIdeal_iff false γ).mp ((Ideal.Quotient.eq_zero_iff_mem).mpr hγ)
    rw [map_mul]
    have h0s : Finv (singGerm false) = 0 := by
      change pullInv (singGerm false) = 0
      rw [pullInv_spec isOpen_univ (Set.mem_univ 0) (singFun false)
        (differentiable_singFun false).differentiableOn (singGerm false) rfl]
      have : secOf false U₀ Set.univ isOpen_univ (singFun false)
          (differentiable_singFun false).differentiableOn = 0 := by
        apply Subtype.ext; funext w
        change Ideal.Quotient.mk _ _ = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨(0 : Fin 1), rfl⟩)
      rw [this]; exact congrFun (congrArg Subtype.val (e.inv.app _).map_zero) _
    rw [h0s, mul_zero]
  let Φinv : SingStalk false →ₐ[ℂ] SingStalk true := Ideal.Quotient.liftₐ _ Finv hker_inv
  -- Check Φinv (Φhom q) = q and Φhom (Φinv p) = p via local representatives + app_right/left_inv.
  have hleft : ∀ q : SingStalk true, Φinv (Φhom q) = q := by
    refine Quotient.ind fun γ => ?_
    rcases γ with ⟨_, Ω, g, hΩ, h0, hg, rfl⟩
    let W := openOf true U₁ Ω hΩ
    let s := secOf true U₁ Ω hΩ g hg
    let σ := e.hom.app W s
    have hm0 : (⟨singOrigin false, h0₀⟩ : U₀) ∈ W.comap ⟨e.hom.toFun, e.hom.continuous_toFun⟩ := by
      change (e.hom.toFun ⟨singOrigin false, h0₀⟩).1.1 ∈ Ω; rw [he0]; exact h0
    obtain ⟨Ω₁, hΩ₁, g₁, hg₁, h0Ω₁, hloc⟩ :=
      σ.2 ⟨singOrigin false, ⟨⟨singOrigin false, h0₀⟩, hm0, rfl⟩⟩
    have hΦ1 : Φhom (singQuot true (mkHolGerm g hΩ hg 0 h0)) =
        singQuot false (mkHolGerm g₁ hΩ₁ hg₁ 0 h0Ω₁) := by
      change Fhom (mkHolGerm g hΩ hg 0 h0) = _
      rw [hFhom, pullHom_spec hΩ h0 g hg _ rfl]
      exact hloc _ h0Ω₁
    change Φinv (Φhom (singQuot true (mkHolGerm g hΩ hg 0 h0))) =
      singQuot true (mkHolGerm g hΩ hg 0 h0)
    rw [hΦ1]
    change pullInv (mkHolGerm g₁ hΩ₁ hg₁ 0 h0Ω₁) = _

    -- Shrink to W₀ ≤ (W.comap e.hom) ⊓ openOf false U₀ Ω₁ where σ = secOf g₁.
    let W₀ : TopologicalSpace.Opens U₀ :=
      W.comap ⟨e.hom.toFun, e.hom.continuous_toFun⟩ ⊓ openOf false U₀ Ω₁ hΩ₁
    have hsubA : W₀ ≤ W.comap ⟨e.hom.toFun, e.hom.continuous_toFun⟩ := inf_le_left
    have hsubB : W₀ ≤ openOf false U₀ Ω₁ hΩ₁ := inf_le_right
    have hmatch : (((singCSheaf false).restrict U₀)).res hsubA σ =
        (((singCSheaf false).restrict U₀)).res hsubB (secOf false U₀ Ω₁ hΩ₁ g₁ hg₁) := by
      apply Subtype.ext; funext w
      obtain ⟨u, ⟨huA, huB⟩, hue⟩ := w.2
      have hw1 : w.1.1 ∈ Ω₁ := hue ▸ huB
      exact hloc ⟨w.1, ⟨u, huA, hue⟩⟩ hw1
    have happ := congrArg (e.inv.app W₀) hmatch
    rw [e.inv.naturality hsubA σ,
      e.inv.naturality hsubB (secOf false U₀ Ω₁ hΩ₁ g₁ hg₁)] at happ
    have hri := e.app_right_inv W s
    have hm1 : (⟨singOrigin true, h0₁⟩ : U₁) ∈ W₀.comap ⟨e.inv.toFun, e.inv.continuous_toFun⟩ :=
      ⟨by
          change (e.hom.toFun (e.inv.toFun ⟨singOrigin true, h0₁⟩)).1.1 ∈ Ω
          rw [e.right_inv ⟨singOrigin true, h0₁⟩]; exact h0,
        by
          change (e.inv.toFun _).1.1 ∈ Ω₁
          rw [he0']; exact h0Ω₁⟩
    rw [pullInv_spec hΩ₁ h0Ω₁ g₁ hg₁ _ rfl]
    have hval1 := (congrFun (congrArg Subtype.val happ)
      ⟨singOrigin true, ⟨⟨singOrigin true, h0₁⟩, hm1, rfl⟩⟩).symm
    have hval2 := congrFun (congrArg Subtype.val hri)
      ⟨singOrigin true, ⟨⟨singOrigin true, h0₁⟩, h0, rfl⟩⟩
    exact hval1.trans hval2
  have hright : ∀ p : SingStalk false, Φhom (Φinv p) = p := by
    refine Quotient.ind fun γ => ?_
    rcases γ with ⟨_, Ω, g, hΩ, h0, hg, rfl⟩
    let W := openOf false U₀ Ω hΩ
    let s := secOf false U₀ Ω hΩ g hg
    let σ := e.inv.app W s
    have hm0 : (⟨singOrigin true, h0₁⟩ : U₁) ∈ W.comap ⟨e.inv.toFun, e.inv.continuous_toFun⟩ := by
      change (e.inv.toFun ⟨singOrigin true, h0₁⟩).1.1 ∈ Ω; rw [he0']; exact h0
    obtain ⟨Ω₁, hΩ₁, g₁, hg₁, h0Ω₁, hloc⟩ :=
      σ.2 ⟨singOrigin true, ⟨⟨singOrigin true, h0₁⟩, hm0, rfl⟩⟩
    have hΦ1 : Φinv (singQuot false (mkHolGerm g hΩ hg 0 h0)) =
        singQuot true (mkHolGerm g₁ hΩ₁ hg₁ 0 h0Ω₁) := by
      change pullInv (mkHolGerm g hΩ hg 0 h0) = _
      rw [pullInv_spec hΩ h0 g hg _ rfl]
      exact hloc _ h0Ω₁
    change Φhom (Φinv (singQuot false (mkHolGerm g hΩ hg 0 h0))) =
      singQuot false (mkHolGerm g hΩ hg 0 h0)
    rw [hΦ1]
    change Fhom (mkHolGerm g₁ hΩ₁ hg₁ 0 h0Ω₁) = _
    rw [hFhom]
    let W₀ : TopologicalSpace.Opens U₁ :=
      W.comap ⟨e.inv.toFun, e.inv.continuous_toFun⟩ ⊓ openOf true U₁ Ω₁ hΩ₁
    have hmatch : (((singCSheaf true).restrict U₁)).res inf_le_left σ =
        (((singCSheaf true).restrict U₁)).res inf_le_right (secOf true U₁ Ω₁ hΩ₁ g₁ hg₁) := by
      apply Subtype.ext; funext w
      obtain ⟨u, ⟨huA, huB⟩, hue⟩ := w.2
      exact hloc ⟨w.1, ⟨u, huA, hue⟩⟩ (hue ▸ huB)
    have hn1 := e.hom.naturality (W₁ := W₀) inf_le_left σ
    have hn2 := e.hom.naturality (W₁ := W₀) inf_le_right (secOf true U₁ Ω₁ hΩ₁ g₁ hg₁)
    have happ := (hn1.symm.trans (congrArg (e.hom.app W₀) hmatch)).trans hn2
    have hli := e.app_left_inv W s
    have hm1 : (⟨singOrigin false, h0₀⟩ : U₀) ∈ W₀.comap ⟨e.hom.toFun, e.hom.continuous_toFun⟩ :=
      ⟨by change (e.inv.toFun (e.hom.toFun ⟨singOrigin false, h0₀⟩)).1.1 ∈ Ω
          rw [e.left_inv ⟨singOrigin false, h0₀⟩]; exact h0,
       by change (e.hom.toFun _).1.1 ∈ Ω₁; rw [he0]; exact h0Ω₁⟩
    rw [pullHom_spec hΩ₁ h0Ω₁ g₁ hg₁ _ rfl]
    exact (congrFun (congrArg Subtype.val happ)
      ⟨singOrigin false, ⟨⟨singOrigin false, h0₀⟩, hm1, rfl⟩⟩).symm.trans
      (congrFun (congrArg Subtype.val hli)
        ⟨singOrigin false, ⟨⟨singOrigin false, h0₀⟩, h0, rfl⟩⟩)
  exact ⟨AlgEquiv.ofAlgHom Φhom Φinv (AlgHom.ext hright) (AlgHom.ext hleft)⟩

/-- Gelfand-Mazur locality: every `ℂ`-algebra hom `SingStalk b₁ →ₐ[ℂ] SingStalk b₂` preserves
evaluation at `0`. -/
lemma evSing_comp {b₁ b₂ : Bool} (Φ : SingStalk b₁ →ₐ[ℂ] SingStalk b₂) (q : SingStalk b₁) :
    evSing b₂ (Φ q) = evSing b₁ q := by
  by_contra hne
  let c : ℂ := evSing b₂ (Φ q)
  have hunit : IsUnit (q - algebraMap ℂ _ c) := by
    revert hne c
    refine Quotient.inductionOn q fun γ hne => ?_
    have hev : ev0 (γ - algebraMap ℂ HGerm4 (evSing b₂ (Φ ⟦γ⟧))) ≠ 0 := by
      rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
      exact sub_ne_zero.mpr fun h => hne (show evSing b₂ (Φ ⟦γ⟧) = ev0 γ from h.symm)
    exact (isUnit_hgerm_of_ev0_ne_zero hev).map (singQuot b₁).toRingHom
  have hmap : Φ (q - algebraMap ℂ (SingStalk b₁) c) =
      Φ q - algebraMap ℂ (SingStalk b₂) c := by rw [map_sub, AlgHom.commutes]
  have hunit2 : IsUnit (Φ q - algebraMap ℂ (SingStalk b₂) c) := hmap ▸ hunit.map Φ.toRingHom
  have hunit3 : IsUnit (evSing b₂ (Φ q - algebraMap ℂ (SingStalk b₂) c)) :=
    hunit2.map (evSing b₂).toRingHom
  have hval0 : evSing b₂ (Φ q - algebraMap ℂ (SingStalk b₂) c) = 0 := by
    rw [map_sub, AlgHom.commutes]; exact sub_self c
  rw [hval0] at hunit3
  exact not_isUnit_zero hunit3

/-- Main analytic non-isomorphism theorem: the singularity germs `(Z_false, 0)` and `(Z_true, 0)`
are NOT analytically isomorphic (Tjurina dimension `16` vs `15`). -/
theorem not_analyticallyIsomorphic_singSpace :
    ¬ AreAnalyticallyIsomorphicGerms (singSpace false) (singOrigin false)
      (singSpace true) (singOrigin true) := by
  intro hiso
  obtain ⟨Φ⟩ := stalkAlgEquiv_of_iso hiso
  -- Lift Φ(z̄_j) and Φ⁻¹(z̄_j) to holomorphic germs vanishing at 0.
  have hlift_ψ : ∀ j : Fin 4, ∃ (Ω : Set (CAff 4)) (ψj : CAff 4 → ℂ)
      (hΩ : IsOpen Ω) (h0 : (0 : CAff 4) ∈ Ω) (hd : DifferentiableOn ℂ ψj Ω),
      ψj 0 = 0 ∧ Φ (singQuot true (coordGerm j)) = singQuot false (mkHolGerm ψj hΩ hd 0 h0) := by
    intro j
    obtain ⟨γ, hγ⟩ : ∃ γ : HGerm4, singQuot false γ = Φ (singQuot true (coordGerm j)) :=
      Quotient.exists_rep _
    have h0 : ev0 γ = 0 := by
      change evSing false (singQuot false γ) = 0
      rw [hγ]; exact evSing_comp Φ.toAlgHom (singQuot true (coordGerm j))
    rcases γ with ⟨_, Ω, f, hΩ, h0Ω, hf, rfl⟩
    exact ⟨Ω, f, hΩ, h0Ω, hf, h0, hγ.symm⟩
  choose Ωψ ψfn hΩψ h0Ωψ hψdiff hψ0 hψeq using hlift_ψ
  let U : Set (CAff 4) := ⋂ j : Fin 4, Ωψ j
  have hU : IsOpen U := isOpen_iInter_of_finite hΩψ
  have h0U : (0 : CAff 4) ∈ U := Set.mem_iInter.mpr h0Ωψ
  let ψ : CAff 4 → CAff 4 := fun z j => ψfn j z
  have hψ : DifferentiableOn ℂ ψ U :=
    differentiableOn_pi.mpr fun j => (hψdiff j).mono (Set.iInter_subset Ωψ j)
  have hψ_zero : ψ 0 = 0 := funext hψ0
  let Ψ : HGerm4 →ₐ[ℂ] HGerm4 := compGermAlgHom ψ hU h0U hψ hψ_zero
  have hΨ_coord : ∀ j : Fin 4, Ψ (coordGerm j) =
      mkHolGerm (ψfn j) (hΩψ j) (hψdiff j) 0 (h0Ωψ j) := by
    intro j; apply Subtype.ext
    refine (compGermAlgHom_mk ψ hU h0U hψ hψ_zero isOpen_univ
      (fun z _ => ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ)
        j).differentiable z).differentiableWithinAt) (Set.mem_univ 0)).trans ?_
    exact Filter.Germ.coe_eq.mpr
      (Filter.eventually_of_mem (hU.mem_nhds h0U) fun _ _ => rfl)
  -- Lift Φ.symm(z̄_k) to χ_k ∈ maxIdeal4.
  have hlift_χ : ∀ k : Fin 4, ∃ χ : HGerm4,
      χ ∈ maxIdeal4 ∧ Φ.symm (singQuot false (coordGerm k)) = singQuot true χ := by
    intro k
    obtain ⟨χ, hχ⟩ := Quotient.exists_rep (Φ.symm (singQuot false (coordGerm k)))
    refine ⟨χ, (mem_maxIdeal4_iff χ).mpr ?_, hχ.symm⟩
    have hq : singQuot true χ = Φ.symm (singQuot false (coordGerm k)) := hχ
    change evSing true (singQuot true χ) = 0
    rw [hq]; exact evSing_comp Φ.symm.toAlgHom (singQuot false (coordGerm k))
  choose χ hχ_m hχeq using hlift_χ
  -- Show Φ.symm maps quot(maxIdeal4^2) into quot(maxIdeal4^2).
  have hsymm_m2 : ∀ r ∈ maxIdeal4 ^ 2, ∃ s ∈ maxIdeal4 ^ 2,
      Φ.symm (singQuot false r) = singQuot true s := by
    intro r hr
    rw [sq] at hr
    refine Submodule.mul_induction_on hr (fun a ha b hb => ?_)
      (fun u v ⟨su, hmu, hu⟩ ⟨sv, hmv, hv⟩ =>
        ⟨su + sv, Ideal.add_mem _ hmu hmv, by rw [map_add, map_add, hu, hv, ← map_add]⟩)
    obtain ⟨sa, hsa⟩ := Quotient.exists_rep (Φ.symm (singQuot false a))
    obtain ⟨sb, hsb⟩ := Quotient.exists_rep (Φ.symm (singQuot false b))
    have hqa : singQuot true sa = Φ.symm (singQuot false a) := hsa
    have hqb : singQuot true sb = Φ.symm (singQuot false b) := hsb
    have hma : sa ∈ maxIdeal4 := (mem_maxIdeal4_iff sa).mpr (by
      change evSing true (singQuot true sa) = 0
      rw [hqa]; exact (evSing_comp Φ.symm.toAlgHom (singQuot false a)).trans
        ((mem_maxIdeal4_iff a).mp ha))
    have hmb : sb ∈ maxIdeal4 := (mem_maxIdeal4_iff sb).mpr (by
      change evSing true (singQuot true sb) = 0
      rw [hqb]; exact (evSing_comp Φ.symm.toAlgHom (singQuot false b)).trans
        ((mem_maxIdeal4_iff b).mp hb))
    exact ⟨sa * sb, by rw [sq]; exact Ideal.mul_mem_mul hma hmb,
      by rw [map_mul, map_mul, ← hqa, ← hqb, map_mul]⟩
  -- Jacobian matrices A = Dψ(0) and B = Dχ(0) satisfy A * B = 1, hence B * A = 1!
  let A : Matrix (Fin 4) (Fin 4) ℂ := fun j k => ev0 (pderivGerm k (Ψ (coordGerm j)))
  let B : Matrix (Fin 4) (Fin 4) ℂ := fun k m => ev0 (pderivGerm m (χ k))
  have hlin_expand : ∀ γ ∈ maxIdeal4,
      γ - ∑ k : Fin 4, algebraMap ℂ HGerm4 (ev0 (pderivGerm k γ)) * coordGerm k ∈
        maxIdeal4 ^ 2 := by
    intro γ hγ
    obtain ⟨P, hP⟩ := taylor_mod_maxIdeal4_pow 1 γ
    let rem : HGerm4 :=
      γ - ∑ k : Fin 4, algebraMap ℂ HGerm4 (ev0 (pderivGerm k γ)) * coordGerm k
    -- Write P = c₀ + ∑ c_k X_k + higher (deg ≥ 2).
    let L : HGerm4 := polyToGerm (MvPolynomial.C (MvPolynomial.constantCoeff P) +
      ∑ k : Fin 4, MvPolynomial.C (MvPolynomial.coeff (Finsupp.single k 1) P) * MvPolynomial.X k)
    have hPL : polyToGerm P - L ∈ maxIdeal4 ^ 2 := by
      have hsum : P - (MvPolynomial.C (MvPolynomial.constantCoeff P) +
          ∑ k : Fin 4, MvPolynomial.C (MvPolynomial.coeff (Finsupp.single k 1) P) *
            MvPolynomial.X k) =
          ∑ α ∈ P.support.filter (fun α => 2 ≤ (α.sum fun _ e => e)),
            MvPolynomial.monomial α (MvPolynomial.coeff α P) := by
        ext α
        simp only [MvPolynomial.coeff_sub, MvPolynomial.coeff_add, MvPolynomial.coeff_C,
          MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
          MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        by_cases hα0 : α = 0
        · subst hα0
          have hs0 : (∑ x : Fin 4, MvPolynomial.coeff (Finsupp.single x 1) P *
              if Finsupp.single x 1 = 0 then (1 : ℂ) else 0) = 0 :=
            Finset.sum_eq_zero fun x _ => by simp [Finsupp.single_eq_zero]
          rw [hs0]; simp [MvPolynomial.constantCoeff_eq]
        · by_cases hdeg1 : (α.sum fun _ e => e) = 1
          · obtain ⟨k, hk⟩ : ∃ k : Fin 4, α = Finsupp.single k 1 := by
              have htot : ∑ i : Fin 4, α i = 1 := by
                rw [← hdeg1]
                exact (Finsupp.sum_of_support_subset α (Finset.subset_univ _) (fun _ e => e)
                  (fun _ _ => rfl)).symm
              obtain ⟨k, _, hkn⟩ : ∃ k ∈ (Finset.univ : Finset (Fin 4)), α k ≠ 0 := by
                by_contra hc; push Not at hc; rw [Finset.sum_eq_zero hc] at htot; omega
              refine ⟨k, Finsupp.ext fun i => ?_⟩
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)] at htot
              by_cases hik : i = k
              · subst hik; simp; omega
              · have := Finset.single_le_sum (f := fun j => α j) (fun _ _ => Nat.zero_le _)
                  (Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩)
                have hs : (Finsupp.single k (1 : ℕ)) i = 0 :=
                  Finsupp.single_eq_of_ne' (Ne.symm hik)
                rw [hs]; omega
            subst hk
            rw [if_neg (Ne.symm hα0), zero_add, Finset.sum_eq_single k
              (fun j _ hjk => if_neg (fun h =>
                  hjk (Finsupp.single_left_injective (one_ne_zero : (1 : ℕ) ≠ 0) h)) ▸
                mul_zero _) (fun hk => absurd (Finset.mem_univ k) hk),
              if_pos rfl, mul_one, sub_self]
            symm; refine Finset.sum_eq_zero fun β hβ => if_neg fun h => ?_
            subst h; have := (Finset.mem_filter.mp hβ).2; simp at this
          · have hdeg2 : 2 ≤ (α.sum fun _ e => e) := by
              have hne : (α.sum fun _ e => e) ≠ 0 := fun h0 =>
                hα0 (Finsupp.ext fun i => by
                  have htot : ∑ j : Fin 4, α j = 0 :=
                    (Finsupp.sum_of_support_subset α (Finset.subset_univ _) _
                      (fun _ _ => rfl)).symm.trans h0
                  exact Finset.sum_eq_zero_iff.mp htot i (Finset.mem_univ i))
              omega
            have hsum0 : (∑ k : Fin 4, MvPolynomial.coeff (Finsupp.single k 1) P *
                if Finsupp.single k 1 = α then (1 : ℂ) else 0) = 0 :=
              Finset.sum_eq_zero fun k _ => by
                rw [if_neg (fun h : Finsupp.single k 1 = α => by
                  rw [← h] at hdeg2; simp at hdeg2), mul_zero]
            rw [if_neg (Ne.symm hα0), zero_add, hsum0, sub_zero]
            by_cases hsupp : α ∈ P.support
            · symm
              refine (Finset.sum_eq_single α (fun β _ hβα => if_neg hβα)
                (fun h => absurd (Finset.mem_filter.mpr ⟨hsupp, hdeg2⟩) h)).trans (if_pos rfl)
            · rw [MvPolynomial.notMem_support_iff.mp hsupp]
              symm; exact Finset.sum_eq_zero fun β hβ =>
                if_neg fun h : β = α => hsupp (h ▸ (Finset.mem_filter.mp hβ).1)
      rw [← map_sub, hsum, map_sum]
      refine Ideal.sum_mem _ fun α hα => ?_
      have hdeg2 : 2 ≤ (α.sum fun _ e => e) := (Finset.mem_filter.mp hα).2
      rw [MvPolynomial.monomial_eq, map_mul]
      refine Ideal.mul_mem_left _ _ ?_
      have hpr : polyToGerm (α.prod fun i e => MvPolynomial.X i ^ e) ∈
          maxIdeal4 ^ (α.sum fun _ e => e) := by
        rw [Finsupp.prod_of_support_subset α (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
          Finsupp.sum_of_support_subset α (Finset.subset_univ _) _ (fun _ _ => rfl), map_prod]
        have : ∀ s : Finset (Fin 4),
            (∏ i ∈ s, polyToGerm (MvPolynomial.X i ^ α i)) ∈ maxIdeal4 ^ (∑ i ∈ s, α i) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert i s his ih =>
            rw [Finset.prod_insert his, Finset.sum_insert his, pow_add, map_pow]
            have hi_m : polyToGerm (MvPolynomial.X i) ∈ maxIdeal4 := by
              simp only [polyToGerm, MvPolynomial.aeval_X]
              exact Ideal.subset_span ⟨i, rfl⟩
            exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hi_m _) ih
        exact this _
      exact Ideal.pow_le_pow_right hdeg2 hpr
    have hγL : γ - L ∈ maxIdeal4 ^ 2 := by
      have : γ - L = (γ - polyToGerm P) + (polyToGerm P - L) := by ring
      rw [this]; exact Ideal.add_mem _ hP hPL
    have hc0 : MvPolynomial.constantCoeff P = 0 := by
      have h1 : ev0 (γ - L) = 0 := (mem_maxIdeal4_iff _).mp (Ideal.pow_le_self (by omega) hγL)
      rw [map_sub, (mem_maxIdeal4_iff γ).mp hγ, zero_sub, neg_eq_zero] at h1
      have hL0 : ev0 L = MvPolynomial.constantCoeff P := by
        simp only [L, map_add, map_sum, map_mul, polyToGerm, MvPolynomial.aeval_C,
          MvPolynomial.aeval_X, AlgHom.commutes]
        have : ∀ k : Fin 4, ev0 (coordGerm k) = 0 := fun _ => rfl
        simp [this]
      exact hL0.symm.trans h1
    have hck : ∀ k : Fin 4, MvPolynomial.coeff (Finsupp.single k 1) P =
        ev0 (pderivGerm k γ) := by
      intro k
      have h1 : ev0 (pderivGerm k γ) = ev0 (pderivGerm k L) := by
        have := ev0_pderivGerm_eq_zero_of_mem_sq k hγL
        rwa [map_sub, map_sub, sub_eq_zero] at this
      rw [h1]; symm
      simp only [L, hc0, map_zero, zero_add, map_sum, map_mul, polyToGerm,
        MvPolynomial.aeval_C, MvPolynomial.aeval_X]
      have hpd : ∀ j : Fin 4,
          ev0 (pderivGerm k (algebraMap ℂ HGerm4 (MvPolynomial.coeff (Finsupp.single j 1) P) *
            coordGerm j)) =
          if k = j then MvPolynomial.coeff (Finsupp.single j 1) P else 0 := by
        intro j
        rw [pderivGerm_mul, pderivGerm_coord, pderivGerm_const, zero_mul, add_zero, map_mul,
          AlgHom.commutes]
        split_ifs with h
        · simp
        · simp
      simp [hpd]
    have hLeq : L = ∑ k : Fin 4, algebraMap ℂ HGerm4 (ev0 (pderivGerm k γ)) * coordGerm k := by
      simp only [L, hc0, map_zero, zero_add, map_sum, map_mul, polyToGerm,
        MvPolynomial.aeval_C, MvPolynomial.aeval_X, hck]
    rwa [← hLeq]
  have hAB : A * B = 1 := by
    ext j m
    simp only [Matrix.mul_apply, Matrix.one_apply]
    have hmj : Ψ (coordGerm j) ∈ maxIdeal4 := by
      have := compGermAlgHom_mem_maxIdeal4_pow ψ hU h0U hψ hψ_zero 1
        (by rw [pow_one]; exact Ideal.subset_span ⟨j, rfl⟩)
      rwa [pow_one] at this
    set rj := Ψ (coordGerm j) - ∑ k : Fin 4, algebraMap ℂ HGerm4 (A j k) * coordGerm k
    have hrj : rj ∈ maxIdeal4 ^ 2 := hlin_expand (Ψ (coordGerm j)) hmj
    obtain ⟨sj, hsj_m2, hsj_eq⟩ := hsymm_m2 rj hrj
    have hq : singQuot true (coordGerm j) =
        singQuot true ((∑ k : Fin 4, algebraMap ℂ HGerm4 (A j k) * χ k) + sj) := by
      have h1 : Φ (singQuot true (coordGerm j)) = singQuot false (Ψ (coordGerm j)) := by
        rw [hΨ_coord j]; exact hψeq j
      have h2 : singQuot true (coordGerm j) = Φ.symm (singQuot false (Ψ (coordGerm j))) := by
        rw [← h1, Φ.symm_apply_apply]
      have h3 : Ψ (coordGerm j) =
          (∑ k : Fin 4, algebraMap ℂ HGerm4 (A j k) * coordGerm k) + rj := by simp [rj]
      have hsum_eq : Φ.symm (singQuot false
          (∑ k : Fin 4, algebraMap ℂ HGerm4 (A j k) * coordGerm k)) =
          singQuot true (∑ k : Fin 4, algebraMap ℂ HGerm4 (A j k) * χ k) := by
        rw [map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul, map_mul, map_mul, AlgHom.commutes, AlgEquiv.commutes,
          AlgHom.commutes, hχeq]
      rw [h2, h3, map_add, map_add, hsj_eq, hsum_eq, ← map_add]
    have hq0 : singQuot true
        (coordGerm j - ((∑ k : Fin 4, algebraMap ℂ HGerm4 (A j k) * χ k) + sj)) = 0 := by
      rw [map_sub, hq, sub_self]
    obtain ⟨v, hv⟩ := (mem_singIdeal_iff true _).mp hq0
    have hsing_m2 : singGerm true ∈ maxIdeal4 ^ 2 := by
      have hf_eq : singGerm true =
          (∑ i : Fin 4, coordGerm i ^ 3) + ∏ i : Fin 4, coordGerm i := by
        apply Subtype.ext; rw [Fin.sum_univ_four, Fin.prod_univ_four]
        exact Filter.Germ.coe_eq.mpr (.of_forall fun z => by
          simp [singFun, Fin.sum_univ_four, Fin.prod_univ_four])
      rw [hf_eq]
      refine Ideal.add_mem _ (Ideal.sum_mem _ fun i _ => ?_) ?_
      · have him : coordGerm i ∈ maxIdeal4 := Ideal.subset_span ⟨i, rfl⟩
        rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, mul_comm]
        exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow him 2)
      · rw [Fin.prod_univ_four, show coordGerm 0 * coordGerm 1 * coordGerm 2 * coordGerm 3 =
            (coordGerm 2 * coordGerm 3) * (coordGerm 0 * coordGerm 1) by ring]
        refine Ideal.mul_mem_left _ _ ?_
        rw [sq]; exact Ideal.mul_mem_mul (Ideal.subset_span ⟨0, rfl⟩) (Ideal.subset_span ⟨1, rfl⟩)
    have hdiff_m2 : coordGerm j - ((∑ k : Fin 4, algebraMap ℂ HGerm4 (A j k) * χ k) + sj) ∈
        maxIdeal4 ^ 2 := by
      rw [hv]; exact Ideal.mul_mem_left _ v hsing_m2
    have h0d := ev0_pderivGerm_eq_zero_of_mem_sq m hdiff_m2
    simp only [map_sub, map_add, ev0_pderivGerm_eq_zero_of_mem_sq m hsj_m2, add_zero,
      sub_eq_zero, map_sum] at h0d
    rw [pderivGerm_coord m j] at h0d
    have hrhs : (∑ k : Fin 4, ev0 (pderivGerm m (algebraMap ℂ HGerm4 (A j k) * χ k))) =
        ∑ k : Fin 4, A j k * B k m := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pderivGerm_mul, pderivGerm_const, zero_mul, add_zero, map_mul, AlgHom.commutes]; rfl
    rw [← hrhs, ← h0d]
    by_cases h : j = m
    · subst h; simp
    · simp [h, Ne.symm h]
  have hBA : B * A = 1 := mul_eq_one_comm.mp hAB
  have hdetA : A.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hAB
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact one_ne_zero this.symm
  -- Check B lifts Ψ modulo maxIdeal4^2.
  have hBinv : ∀ j : Fin 4,
      coordGerm j - ∑ k : Fin 4, algebraMap ℂ HGerm4 (B j k) * Ψ (coordGerm k) ∈
        maxIdeal4 ^ 2 := by
    intro j
    have hsub : coordGerm j - (∑ k : Fin 4, algebraMap ℂ HGerm4 (B j k) * Ψ (coordGerm k)) =
        - ∑ k : Fin 4, algebraMap ℂ HGerm4 (B j k) *
          (Ψ (coordGerm k) - ∑ m : Fin 4, algebraMap ℂ HGerm4 (A k m) * coordGerm m) := by
      have hba_j : ∀ m : Fin 4, (∑ k : Fin 4, B j k * A k m) = if j = m then 1 else 0 := by
        intro m
        have := congrFun (congrFun hBA j) m
        simpa [Matrix.mul_apply, Matrix.one_apply] using this
      have hsum_eq : (∑ k : Fin 4, algebraMap ℂ HGerm4 (B j k) *
          ∑ m : Fin 4, algebraMap ℂ HGerm4 (A k m) * coordGerm m) = coordGerm j := by
        simp_rw [Finset.mul_sum, ← mul_assoc, ← map_mul]
        rw [Finset.sum_comm]
        simp_rw [← Finset.sum_mul, ← map_sum, hba_j]
        rw [Finset.sum_eq_single j (fun m _ hmj => by simp [Ne.symm hmj])
          (fun hj => absurd (Finset.mem_univ j) hj)]
        simp
      simp_rw [mul_sub, Finset.sum_sub_distrib, hsum_eq]
      ring
    rw [hsub]
    refine Submodule.neg_mem _ (Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ ?_)
    exact hlin_expand (Ψ (coordGerm k)) (by
      have := compGermAlgHom_mem_maxIdeal4_pow ψ hU h0U hψ hψ_zero 1
        (by rw [pow_one]; exact Ideal.subset_span ⟨k, rfl⟩)
      rwa [pow_one] at this)
  -- Show singFun true ∘ ψ = u * singFun false on a neighborhood of 0!
  have hΨ_f1 : singQuot false (Ψ (singGerm true)) = 0 := by
    have hpoly : singGerm true =
        (∑ i : Fin 4, coordGerm i ^ 3) + ∏ i : Fin 4, coordGerm i := by
      apply Subtype.ext
      change (singGerm true).1 = (∑ i : Fin 4, coordGerm i ^ 3 : HGerm4).1 +
        (∏ i : Fin 4, coordGerm i : HGerm4).1
      have hcs : (∑ i : Fin 4, coordGerm i ^ 3 : HGerm4).1 =
          ∑ i : Fin 4, (coordGerm i).1 ^ 3 := by simp [Fin.sum_univ_four]
      have hcp : (∏ i : Fin 4, coordGerm i : HGerm4).1 =
          ∏ i : Fin 4, (coordGerm i).1 := by simp [Fin.prod_univ_four]
      rw [hcs, hcp]; simp only [Fin.sum_univ_four, Fin.prod_univ_four]
      exact Filter.Germ.coe_eq.mpr (.of_forall fun z => by
        simp [singFun, Fin.sum_univ_four, Fin.prod_univ_four])
    have h1 : singQuot false (Ψ (singGerm true)) = Φ (singQuot true (singGerm true)) := by
      rw [hpoly]
      simp only [map_add, map_sum, map_pow, map_prod, hΨ_coord, hψeq]
    have h2 : singQuot true (singGerm true) = 0 :=
        (mem_singIdeal_iff true _).mpr ⟨1, (one_mul _).symm⟩
    rw [h1, h2, map_zero]
  obtain ⟨uG, huG⟩ := (mem_singIdeal_iff false _).mp hΨ_f1
  -- Differentiate singFun true ∘ ψ = u * singFun false and invert M(z) = Dψ(z) near 0!
  have hΨ_pd : ∀ k : Fin 4, Ψ (pderivGerm k (singGerm true)) ∈ sqIdeal4 := by
    rcases uG with ⟨_, Ωu, ufn, hΩu, h0u, hufn, rfl⟩
    have hev : (singFun true ∘ ψ) =ᶠ[𝓝 (0 : CAff 4)] (ufn * singFun false) := by
      have hL := compGermAlgHom_mk ψ hU h0U hψ hψ_zero isOpen_univ
        (differentiable_singFun true).differentiableOn (Set.mem_univ 0)
      exact Filter.Germ.coe_eq.mp (hL.symm.trans (congrArg Subtype.val huG))
    let M : CAff 4 → Matrix (Fin 4) (Fin 4) ℂ := fun z k m => pderivFn m (ψfn k) z
    have hM_diff : ∀ k m : Fin 4, DifferentiableOn ℂ (fun z => M z k m) U := fun k m =>
      (differentiableOn_pderivFn m (hΩψ k) (hψdiff k)).mono (Set.iInter_subset Ωψ k)
    have hM0 : M 0 = A := by
      ext k m
      change pderivFn m (ψfn k) 0 = ev0 (pderivGerm m (Ψ (coordGerm k)))
      rw [hΨ_coord k, pderivGerm_mkHolGerm]; rfl
    have hdet_diff : DifferentiableOn ℂ (fun z => (M z).det) U := by
      intro z hz
      have hfn : (fun w => (M w).det) = fun w =>
          ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ k : Fin 4, M w (σ k) k :=
        funext fun w => by simp [Matrix.det_apply']
      rw [hfn]
      refine DifferentiableWithinAt.fun_sum fun σ _ => ?_
      have hp : DifferentiableWithinAt ℂ (fun w => ∏ k : Fin 4, M w (σ k) k) U z := by
        rw [show (fun w => ∏ k : Fin 4, M w (σ k) k) =
            fun w => M w (σ 0) 0 * M w (σ 1) 1 * M w (σ 2) 2 * M w (σ 3) 3 from
            funext fun _ => Fin.prod_univ_four _]
        exact (((hM_diff (σ 0) 0 z hz).mul (hM_diff (σ 1) 1 z hz)).mul
          (hM_diff (σ 2) 2 z hz)).mul (hM_diff (σ 3) 3 z hz)
      exact hp.const_mul _
    have hdet_ne : ∀ᶠ z in 𝓝 (0 : CAff 4), (M z).det ≠ 0 :=
      (hdet_diff.differentiableAt (hU.mem_nhds h0U)).continuousAt.eventually_ne
        (by rw [hM0]; exact hdetA)
    obtain ⟨W, hWsub, hWopen, h0W⟩ := mem_nhds_iff.mp
      (Filter.inter_mem (Filter.inter_mem (hU.mem_nhds h0U) (hΩu.mem_nhds h0u))
        (Filter.inter_mem (hev.eventuallyEq_nhds.mono fun _ h =>
            (h.fderiv_eq : fderiv ℂ _ _ = fderiv ℂ _ _)) hdet_ne))
    -- Chain rule on W: ∑ k, pderivFn k (singFun true) (ψ z) * M z k m = RHS_m z.
    have hchain : ∀ z ∈ W, ∀ m : Fin 4,
        (∑ k : Fin 4, pderivFn k (singFun true) (ψ z) * M z k m) =
          pderivFn m ufn z * singFun false z + ufn z * (3 * z m ^ 2) := by
      intro z hz m
      have hzU : z ∈ U := (hWsub hz).1.1
      have hzΩu : z ∈ Ωu := (hWsub hz).1.2
      have hfeq := (hWsub hz).2.1
      have hL : fderiv ℂ (singFun true ∘ ψ) z (Pi.single m 1) =
          ∑ k : Fin 4, pderivFn k (singFun true) (ψ z) * M z k m := by
        rw [fderiv_comp z (differentiable_singFun true (ψ z))
          (hψ.differentiableAt (hU.mem_nhds hzU)), ContinuousLinearMap.comp_apply]
        have hψd : fderiv ℂ ψ z (Pi.single m 1) =
            ∑ k : Fin 4, M z k m • Pi.single k (1 : ℂ) := by
          ext k
          have hk : HasFDerivAt (fun w : CAff 4 => ψ w k) (fderiv ℂ (ψfn k) z) z :=
            ((hψdiff k).differentiableAt ((hΩψ k).mem_nhds (Set.mem_iInter.mp hzU k))).hasFDerivAt
          have hpk : ((ContinuousLinearMap.proj k).comp (fderiv ℂ ψ z)) = fderiv ℂ (ψfn k) z :=
            ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) k).hasFDerivAt).comp z
              (hψ.differentiableAt (hU.mem_nhds hzU)).hasFDerivAt).unique hk)
          have hv := congrArg (fun L => L (Pi.single m (1 : ℂ))) hpk
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] at hv
          simp [hv, M, pderivFn, Finset.sum_apply, Pi.single_apply]
        rw [hψd, map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, smul_eq_mul, mul_comm]; rfl
      have hR : fderiv ℂ (ufn * singFun false) z (Pi.single m 1) =
          pderivFn m ufn z * singFun false z + ufn z * (3 * z m ^ 2) := by
        rw [fderiv_mul (hufn.differentiableAt (hΩu.mem_nhds hzΩu))
          (differentiable_singFun false z)]
        simp only [add_apply, smul_apply, smul_eq_mul]
        have hpd0 := pderiv_singFun false m z
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hpd0
        change ufn z * pderivFn m (singFun false) z + singFun false z * pderivFn m ufn z = _
        rw [hpd0]; ring
      rw [← hL, hfeq, hR]
    -- Invert M(z) on W via N(z) = (det M(z))⁻¹ • adjugate (M z).
    intro k
    let N : CAff 4 → Matrix (Fin 4) (Fin 4) ℂ := fun z => ((M z).det)⁻¹ • (M z).adjugate
    have hN_diff : ∀ m l : Fin 4, DifferentiableOn ℂ (fun z => N z m l) W := by
      intro m l
      have hadj : DifferentiableOn ℂ (fun z => (M z).adjugate m l) W := by
        intro z hz
        have hfn : (fun w => (M w).adjugate m l) = fun w =>
            ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
              ∏ a : Fin 4, (M w).updateRow l (Pi.single m 1) (σ a) a :=
          funext fun w => by simp [Matrix.adjugate_apply, Matrix.det_apply']
        rw [hfn]
        refine DifferentiableWithinAt.fun_sum fun σ _ =>
          DifferentiableWithinAt.const_mul ?_ _
        have hent : ∀ a : Fin 4, DifferentiableWithinAt ℂ
            (fun w => (M w).updateRow l (Pi.single m 1) (σ a) a) W z := fun a => by
          by_cases h1 : σ a = l
          · simp only [Matrix.updateRow_apply, h1, ↓reduceIte]
            exact differentiableWithinAt_const _
          · simp only [Matrix.updateRow_apply, h1, ↓reduceIte]
            exact (hM_diff _ _).mono (fun w hw => (hWsub hw).1.1) z hz
        rw [show (fun w => ∏ a : Fin 4, (M w).updateRow l (Pi.single m 1) (σ a) a) =
            fun w => (M w).updateRow l (Pi.single m 1) (σ 0) 0 *
              (M w).updateRow l (Pi.single m 1) (σ 1) 1 *
              (M w).updateRow l (Pi.single m 1) (σ 2) 2 *
              (M w).updateRow l (Pi.single m 1) (σ 3) 3 from
            funext fun _ => Fin.prod_univ_four _]
        exact (((hent 0).mul (hent 1)).mul (hent 2)).mul (hent 3)
      exact ((hdet_diff.mono fun w hw => (hWsub hw).1.1).inv
        (fun w hw => (hWsub hw).2.2)).mul hadj
    let coef : Fin 4 → CAff 4 → ℂ := fun m z =>
      (∑ r : Fin 4, pderivFn r ufn z * z m * N z r k) + 3 * ufn z * N z m k
    have hcoef_diff : ∀ m : Fin 4, DifferentiableOn ℂ (coef m) W := fun m => by
      refine DifferentiableOn.add (DifferentiableOn.fun_sum fun r _ => ?_) ?_
      · exact (((differentiableOn_pderivFn r hΩu hufn).mono fun w hw => (hWsub hw).1.2).mul
          (differentiable_apply m).differentiableOn).mul (hN_diff r k)
      · exact ((differentiableOn_const (3 : ℂ)).mul
          (hufn.mono fun w hw => (hWsub hw).1.2)).mul (hN_diff m k)
    have hsolve : ∀ z ∈ W, pderivFn k (singFun true) (ψ z) =
        ∑ m : Fin 4, coef m z * z m ^ 2 := by
      intro z hz
      have hMN : M z * N z = 1 := by
        simp only [N, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul,
          inv_mul_cancel₀ (hWsub hz).2.2, one_smul]
      have hlhs : (∑ m : Fin 4, (∑ l : Fin 4, pderivFn l (singFun true) (ψ z) * M z l m) *
          N z m k) = pderivFn k (singFun true) (ψ z) := by
        simp_rw [Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum]
        have hmk : ∀ l : Fin 4, (∑ m : Fin 4, M z l m * N z m k) = if l = k then 1 else 0 := by
          intro l; simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hMN l) k
        simp [hmk]
      rw [← hlhs]
      simp_rw [hchain z hz]
      have hf0 : singFun false z = ∑ m : Fin 4, z m * z m ^ 2 := by
        simp [singFun, pow_succ']
      simp only [hf0, coef, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      congr 1
      · refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ => by ring
      · refine Finset.sum_congr rfl fun m _ => by ring
    have heqG : Ψ (pderivGerm k (singGerm true)) =
        ∑ m : Fin 4, mkHolGerm (coef m) hWopen (hcoef_diff m) 0 h0W * coordGerm m ^ 2 := by
      apply Subtype.ext
      rw [singGerm, pderivGerm_mkHolGerm, compGermAlgHom_mk]
      change ((pderivFn k (singFun true) ∘ ψ : CAff 4 → ℂ) : Filter.Germ (𝓝 (0 : CAff 4)) ℂ) =
        ((fun z => ∑ m : Fin 4, coef m z * z m ^ 2) : Filter.Germ (𝓝 (0 : CAff 4)) ℂ)
      exact Filter.Germ.coe_eq.mpr (Filter.eventually_of_mem (hWopen.mem_nhds h0W) hsolve)
    rw [heqG]
    exact Ideal.sum_mem _ fun m _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨m, rfl⟩)
  -- Therefore Ψ maps tjurinaTrunc1 into sqIdeal4!
  have hΨ_K1 : ∀ γ ∈ tjurinaTrunc1, Ψ γ ∈ sqIdeal4 := by
    intro γ hγ
    rcases Submodule.mem_sup.mp hγ with ⟨a, ha, b, hb, rfl⟩
    rw [map_add]
    refine Ideal.add_mem _ ?_
      (maxIdeal4_pow5_le_sqIdeal4 (compGermAlgHom_mem_maxIdeal4_pow ψ hU h0U hψ hψ_zero 5 hb))
    have hmap : Ideal.map Ψ.toRingHom
        (Ideal.span (insert (singGerm true)
          (Set.range fun i : Fin 4 => pderivGerm i (singGerm true)))) ≤ sqIdeal4 := by
      rw [Ideal.map_span, Ideal.span_le]
      rintro _ ⟨x, hx, rfl⟩
      rcases Set.mem_insert_iff.mp hx with rfl | ⟨k, rfl⟩
      · change Ψ (singGerm true) ∈ sqIdeal4
        rw [huG]
        have hf0_sq : singGerm false ∈ sqIdeal4 := by
          have : singGerm false = ∑ i : Fin 4, coordGerm i * coordGerm i ^ 2 := by
            apply Subtype.ext
            change (singGerm false).1 = (∑ i : Fin 4, coordGerm i * coordGerm i ^ 2 : HGerm4).1
            simp only [Fin.sum_univ_four]
            exact Filter.Germ.coe_eq.mpr (.of_forall fun z => by
              simp [singFun, Fin.sum_univ_four, pow_succ'])
          rw [this]
          exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
        exact Ideal.mul_mem_left _ uG hf0_sq
      · exact hΨ_pd k
    exact hmap (Ideal.mem_map_of_mem _ ha)
  -- Build the surjective ℂ-linear map from ℂ^15 onto ℂ^16 and derive 16 ≤ 15!
  let E15 := {S : Finset (Fin 4) // S ≠ Finset.univ} → ℂ
  let E16 := Finset (Fin 4) → ℂ
  let evMap : HGerm4 →ₗ[ℂ] E16 := LinearMap.pi sqfreeEval
  have hevMap_ker : ∀ γ ∈ sqIdeal4, evMap γ = 0 := fun γ hγ =>
    funext fun S => sqfreeEval_vanishes_on_sqIdeal4 S hγ
  let T : E15 →ₗ[ℂ] E16 :=
    evMap.comp (Ψ.toLinearMap.comp
      { toFun := fun c => ∑ S : {S : Finset (Fin 4) // S ≠ Finset.univ},
          algebraMap ℂ HGerm4 (c S) * ∏ i ∈ S.1, coordGerm i
        map_add' := fun c₁ c₂ => by
          change (∑ S : {S : Finset (Fin 4) // S ≠ Finset.univ},
              algebraMap ℂ HGerm4 (c₁ S + c₂ S) * ∏ i ∈ S.1, coordGerm i) = _
          simp only [map_add, add_mul, Finset.sum_add_distrib]
        map_smul' := fun a c => by
          rw [RingHom.id_apply, Finset.smul_sum]
          refine Finset.sum_congr rfl fun S _ => ?_
          change algebraMap ℂ HGerm4 (a * c S) * ∏ i ∈ S.1, coordGerm i =
            a • (algebraMap ℂ HGerm4 (c S) * ∏ i ∈ S.1, coordGerm i)
          rw [Algebra.smul_def, map_mul, mul_assoc] })
  have hT_surj : Function.Surjective T := by
    intro v
    let target : HGerm4 := ∑ R : Finset (Fin 4),
      algebraMap ℂ HGerm4 (v R) * ∏ i ∈ R, coordGerm i
    obtain ⟨η, hη⟩ := compGermAlgHom_surj_mod_pow5 ψ hU h0U hψ hψ_zero B hBinv target
    obtain ⟨c, hc⟩ := span15_tjurinaTrunc1 η
    refine ⟨c, ?_⟩
    have hdiff : target - Ψ (∑ S, algebraMap ℂ HGerm4 (c S) * ∏ i ∈ S.1, coordGerm i) ∈
        sqIdeal4 := by
      have : target - Ψ (∑ S, algebraMap ℂ HGerm4 (c S) * ∏ i ∈ S.1, coordGerm i) =
          (target - Ψ η) + Ψ (η - ∑ S, algebraMap ℂ HGerm4 (c S) * ∏ i ∈ S.1, coordGerm i) := by
        rw [map_sub]; ring
      rw [this]
      exact Ideal.add_mem _ (maxIdeal4_pow5_le_sqIdeal4 hη) (hΨ_K1 _ hc)
    have hev_eq : evMap (Ψ (∑ S, algebraMap ℂ HGerm4 (c S) * ∏ i ∈ S.1, coordGerm i)) =
        evMap target :=
      (sub_eq_zero.mp ((map_sub evMap _ _).symm.trans (hevMap_ker _ hdiff))).symm
    change evMap (Ψ (∑ S, algebraMap ℂ HGerm4 (c S) * ∏ i ∈ S.1, coordGerm i)) = v
    rw [hev_eq]
    ext S
    change sqfreeEval S target = v S
    simp only [target, map_sum]
    have hterm : ∀ R : Finset (Fin 4),
        sqfreeEval S (algebraMap ℂ HGerm4 (v R) * ∏ i ∈ R, coordGerm i) =
        if S = R then v R else 0 := by
      intro R
      change sqfreeEval S (v R • ∏ i ∈ R, coordGerm i) = _
      rw [LinearMap.map_smul, sqfreeEval_prod S R, smul_eq_mul]
      split_ifs <;> simp
    rw [Finset.sum_eq_single S (fun R _ hRS => by rw [hterm R, if_neg hRS.symm])
      (fun h => absurd (Finset.mem_univ S) h), hterm S, if_pos rfl]
  have hle := LinearMap.finrank_le_finrank_of_surjective hT_surj
  have h15 : Module.finrank ℂ E15 = 15 := by
    rw [Module.finrank_pi, Fintype.card_subtype_compl, Fintype.card_finset, Fintype.card_fin,
      Fintype.card_unique]
    norm_num
  have h16 : Module.finrank ℂ E16 = 16 := by
    rw [Module.finrank_pi, Fintype.card_finset, Fintype.card_fin]
    norm_num
  omega

/-! ### 2. The smooth, irreducible, Fano Fermat cubic surface `D ⊂ ℂℙ³` and `𝒪_D(-1)` -/

/-- Homogeneous Fermat cubic `u₀³ + u₁³ + u₂³ + u₃³` on `ℂ⁴`. -/
def fermatHom (u : Fin 4 → ℂ) : ℂ := ∑ i : Fin 4, u i ^ 3

lemma fermatHom_smul (c : ℂ) (u : Fin 4 → ℂ) :
    fermatHom (c • u) = c ^ 3 * fermatHom u := by
  simp only [fermatHom, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

lemma cprojMk_eq_iff {N : ℕ} (u v : CProjCone N) :
    Quotient.mk (cprojSetoid N) u = Quotient.mk (cprojSetoid N) v ↔
      ∃ c : ℂ, c ≠ 0 ∧ u.1 = c • v.1 :=
  Quotient.eq

lemma mem_cprojChartOpen_mk {N : ℕ} (k : Fin (N + 1)) (u : CProjCone N) :
    Quotient.mk (cprojSetoid N) u ∈ cprojChartOpen N k ↔ u.1 k ≠ 0 := by
  constructor
  · intro h; exact h u rfl
  · rintro hk v hv
    obtain ⟨c, hc, hvu⟩ := (cprojMk_eq_iff v u).mp hv
    rw [hvu, Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero hc hk

lemma isOpen_cprojChartOpen (N : ℕ) (k : Fin (N + 1)) : IsOpen (cprojChartOpen N k) := by
  change IsOpen (Quotient.mk (cprojSetoid N) ⁻¹' _)
  have heq : Quotient.mk (cprojSetoid N) ⁻¹' cprojChartOpen N k = {u : CProjCone N | u.1 k ≠ 0} :=
    Set.ext fun u => mem_cprojChartOpen_mk k u
  rw [heq]
  exact isOpen_ne.preimage ((continuous_apply k).comp continuous_subtype_val)

lemma cprojRatio_mk {N : ℕ} (k m : Fin (N + 1)) (u : CProjCone N) (_ : u.1 k ≠ 0) :
    cprojRatio k m (Quotient.mk (cprojSetoid N) u) = u.1 m / u.1 k := by
  unfold cprojRatio
  have hout : Quotient.mk (cprojSetoid N) (Quotient.out (Quotient.mk (cprojSetoid N) u)) =
      Quotient.mk (cprojSetoid N) u := Quotient.out_eq _
  obtain ⟨c, hc, hcu⟩ := (cprojMk_eq_iff _ _).mp hout
  rw [hcu, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    mul_div_mul_left _ _ hc]

lemma cprojRatio_self {N : ℕ} (k : Fin (N + 1)) {p : CProj N} (hp : p ∈ cprojChartOpen N k) :
    cprojRatio k k p = 1 := by
  induction p using Quotient.inductionOn with
  | h u =>
    have hk := (mem_cprojChartOpen_mk k u).mp hp
    rw [cprojRatio_mk k k u hk, div_self hk]

lemma cprojRatio_mul {N : ℕ} (a b m : Fin (N + 1)) {p : CProj N}
    (ha : p ∈ cprojChartOpen N a) (hb : p ∈ cprojChartOpen N b) :
    cprojRatio a b p * cprojRatio b m p = cprojRatio a m p := by
  induction p using Quotient.inductionOn with
  | h u =>
    have hua := (mem_cprojChartOpen_mk a u).mp ha
    have hub := (mem_cprojChartOpen_mk b u).mp hb
    rw [cprojRatio_mk a b u hua, cprojRatio_mk b m u hub, cprojRatio_mk a m u hua]
    field_simp

lemma continuousOn_cprojRatio (N : ℕ) (k m : Fin (N + 1)) :
    ContinuousOn (cprojRatio k m) (cprojChartOpen N k) := by
  intro p hp
  refine ContinuousAt.continuousWithinAt ?_
  rw [continuousAt_def]
  intro V hV
  obtain ⟨W, hWsub, hWopen, hpW⟩ := mem_nhds_iff.mp hV
  have hUopen : IsOpen {q ∈ cprojChartOpen N k | cprojRatio k m q ∈ W} := by
    change IsOpen (Quotient.mk (cprojSetoid N) ⁻¹' {q ∈ cprojChartOpen N k | cprojRatio k m q ∈ W})
    have hpre : Quotient.mk (cprojSetoid N) ⁻¹' {q ∈ cprojChartOpen N k | cprojRatio k m q ∈ W} =
        Subtype.val '' ((fun u : {u : CProjCone N // u.1 k ≠ 0} => u.1.1 m / u.1.1 k) ⁻¹' W) := by
      ext u
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_image, Subtype.exists]
      constructor
      · rintro ⟨hqk, hqW⟩
        have huk := (mem_cprojChartOpen_mk k u).mp hqk
        rw [cprojRatio_mk k m u huk] at hqW
        exact ⟨u, huk, hqW, rfl⟩
      · rintro ⟨v, hvk, hvW, rfl⟩
        exact ⟨(mem_cprojChartOpen_mk k v).mpr hvk, by rwa [cprojRatio_mk k m v hvk]⟩
    rw [hpre]
    have huopen : IsOpen {u : CProjCone N | u.1 k ≠ 0} :=
        isOpen_ne.preimage ((continuous_apply k).comp continuous_subtype_val)
    have hcm : Continuous (fun v : {u : CProjCone N // u.1 k ≠ 0} => v.1.1 m) :=
      (continuous_apply m).comp (continuous_subtype_val.comp continuous_subtype_val)
    have hck : Continuous (fun v : {u : CProjCone N // u.1 k ≠ 0} => v.1.1 k) :=
      (continuous_apply k).comp (continuous_subtype_val.comp continuous_subtype_val)
    exact huopen.isOpenMap_subtype_val _ (hWopen.preimage (hcm.div hck fun v => v.2))
  exact Filter.mem_of_superset (hUopen.mem_nhds ⟨hp, hpW⟩) fun _ hq => hWsub hq.2

lemma t2Space_cproj (N : ℕ) : T2Space (CProj N) := by
  -- Inject CProj N continuously into Matrix (Fin (N+1)) (Fin (N+1)) ℂ via rank-1 Hermitian proj.
  let raw (u : CProjCone N) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
    fun a b => ((∑ i : Fin (N + 1), (‖u.1 i‖ ^ 2 : ℝ) : ℝ) : ℂ)⁻¹ * (u.1 a * star (u.1 b))
  have hnorm_pos : ∀ u : CProjCone N, 0 < ∑ i : Fin (N + 1), ‖u.1 i‖ ^ 2 := by
    intro u
    obtain ⟨i, hi⟩ : ∃ i, u.1 i ≠ 0 := Function.ne_iff.mp u.2
    exact Finset.sum_pos' (fun j _ =>
        sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩
  let proj : CProj N → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
    Quotient.lift raw fun u v ⟨c, hc, huv⟩ => by
      ext a b
      simp only [raw, huv, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum,
        star_mul', Complex.ofReal_mul, mul_inv_rev]
      have hcc : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hcn : ((‖c‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hc)))
      calc
        ((∑ i, ‖v.1 i‖ ^ 2 : ℝ) : ℂ)⁻¹ * ((‖c‖ ^ 2 : ℝ) : ℂ)⁻¹ *
            (c * v.1 a * (star c * star (v.1 b)))
            = ((∑ i, ‖v.1 i‖ ^ 2 : ℝ) : ℂ)⁻¹ *
                (((‖c‖ ^ 2 : ℝ) : ℂ)⁻¹ * (c * star c)) * (v.1 a * star (v.1 b)) := by ring
        _ = ((∑ i, ‖v.1 i‖ ^ 2 : ℝ) : ℂ)⁻¹ * (v.1 a * star (v.1 b)) := by
              rw [hcc, inv_mul_cancel₀ hcn, mul_one]
  have hcont : Continuous proj := by
    refine continuous_coinduced_dom.mpr (continuous_pi fun a => continuous_pi fun b => ?_)
    have hsum : Continuous (fun u : CProjCone N =>
        ((∑ i : Fin (N + 1), ‖u.1 i‖ ^ 2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_finsetSum _ fun i _ =>
        (((continuous_apply i).comp continuous_subtype_val).norm).pow 2)
    refine (hsum.inv₀ fun u => Complex.ofReal_ne_zero.mpr (ne_of_gt (hnorm_pos u))).mul ?_
    exact ((continuous_apply a).comp continuous_subtype_val).mul
      (((continuous_apply b).comp continuous_subtype_val).star)
  have hinj : Function.Injective proj := by
    intro p q hpq
    induction p using Quotient.inductionOn with
    | h u =>
      induction q using Quotient.inductionOn with
      | h v =>
        obtain ⟨k, hk⟩ : ∃ k, v.1 k ≠ 0 := Function.ne_iff.mp v.2
        have hdiag := congrFun (congrFun hpq k) k
        have huk : u.1 k ≠ 0 := by
          intro h0
          change raw u k k = raw v k k at hdiag
          simp only [raw, h0, zero_mul, mul_zero] at hdiag
          exact mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (hnorm_pos v))))
            (mul_ne_zero hk (star_ne_zero.mpr hk)) hdiag.symm
        let c : ℂ := ((∑ i, ‖u.1 i‖ ^ 2 : ℝ) : ℂ) *
          (((∑ i, ‖v.1 i‖ ^ 2 : ℝ) : ℂ)⁻¹ * star (v.1 k) * (star (u.1 k))⁻¹)
        have hc : c ≠ 0 := mul_ne_zero
          (Complex.ofReal_ne_zero.mpr (ne_of_gt (hnorm_pos u)))
          (mul_ne_zero (mul_ne_zero
            (inv_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (hnorm_pos v))))
            (star_ne_zero.mpr hk)) (inv_ne_zero (star_ne_zero.mpr huk)))
        refine (cprojMk_eq_iff u v).mpr ⟨c, hc, funext fun a => ?_⟩
        have hcol := congrFun (congrFun hpq a) k
        change raw u a k = raw v a k at hcol
        simp only [raw] at hcol
        have hsu : ((∑ i, ‖u.1 i‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (ne_of_gt (hnorm_pos u))
        have hsuk : star (u.1 k) ≠ 0 := star_ne_zero.mpr huk
        simp only [Pi.smul_apply, smul_eq_mul, c]
        have h1 : u.1 a * star (u.1 k) = ((∑ i, ‖u.1 i‖ ^ 2 : ℝ) : ℂ) *
            (((∑ i, ‖v.1 i‖ ^ 2 : ℝ) : ℂ)⁻¹ * (v.1 a * star (v.1 k))) := by
          rw [← hcol, ← mul_assoc, mul_inv_cancel₀ hsu, one_mul]
        calc
          u.1 a = (u.1 a * star (u.1 k)) * (star (u.1 k))⁻¹ := by
                rw [mul_assoc, mul_inv_cancel₀ hsuk, mul_one]
          _ = _ := by rw [h1]; ring
  exact T2Space.of_injective_continuous hinj hcont

instance instT2CProj (N : ℕ) : T2Space (CProj N) := t2Space_cproj N

lemma compactSpace_cproj (N : ℕ) : CompactSpace (CProj N) := by
  let S : Set (CAff (N + 1)) := Metric.sphere 0 1
  have hS : IsCompact S := isCompact_sphere (0 : CAff (N + 1)) 1
  have hne : ∀ v : S, v.1 ≠ 0 := fun v h0 => by
    have : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
    rw [h0, norm_zero] at this; exact zero_ne_one this
  let f : S → CProj N := fun v => Quotient.mk (cprojSetoid N) ⟨v.1, hne v⟩
  have hf : Continuous f :=
    continuous_quot_mk.comp (Continuous.subtype_mk continuous_subtype_val hne)
  have hsurj : Function.Surjective f := by
    intro p
    induction p using Quotient.inductionOn with
    | h u =>
      have hn : 0 < ‖u.1‖ := norm_pos_iff.mpr u.2
      let v : CAff (N + 1) := ((‖u.1‖ : ℂ))⁻¹ • u.1
      have hv : v ∈ S := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt hn), inv_mul_cancel₀ (ne_of_gt hn)]
      refine ⟨⟨v, hv⟩, (cprojMk_eq_iff _ _).mpr ⟨((‖u.1‖ : ℂ))⁻¹,
        inv_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hn)), rfl⟩⟩
  have hcomp : IsCompact (Set.univ : Set (CProj N)) := by
    have : CompactSpace S := isCompact_iff_compactSpace.mp hS
    rw [← Set.range_eq_univ.mpr hsurj]; exact isCompact_range hf
  exact ⟨hcomp⟩

lemma isOpenMap_cprojMk (N : ℕ) : IsOpenMap (Quotient.mk (cprojSetoid N)) := by
  intro U hU
  change IsOpen (Quotient.mk (cprojSetoid N) ⁻¹' _)
  have hsat : Quotient.mk (cprojSetoid N) ⁻¹' (Quotient.mk (cprojSetoid N) '' U) =
      ⋃ c : {c : ℂ // c ≠ 0}, (fun u : CProjCone N =>
        (⟨c.1 • u.1, smul_ne_zero c.2 u.2⟩ : CProjCone N)) ⁻¹' U := by
    ext u
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion, cprojMk_eq_iff]
    constructor
    · rintro ⟨w, hwU, c, hc, hwu⟩
      refine ⟨⟨c, hc⟩, ?_⟩
      change (⟨c • u.1, smul_ne_zero hc u.2⟩ : CProjCone N) ∈ U
      rwa [show (⟨c • u.1, smul_ne_zero hc u.2⟩ : CProjCone N) = w from Subtype.ext hwu.symm]
    · rintro ⟨⟨c, hc⟩, hcu⟩
      exact ⟨⟨c • u.1, smul_ne_zero hc u.2⟩, hcu, c, hc, rfl⟩
  rw [hsat]
  exact isOpen_iUnion fun c => hU.preimage
    (Continuous.subtype_mk (Continuous.const_smul continuous_subtype_val c.1) _)

/-- Underlying type of the smooth Fermat cubic surface `D = {∑ u_i³ = 0} ⊂ ℂℙ³`. -/
def FermatSet : Set (CProj 3) :=
  {p | ∀ u : CProjCone 3, Quotient.mk (cprojSetoid 3) u = p → fermatHom u.1 = 0}

abbrev FermatCarrier : Type := FermatSet

lemma mem_fermatSet_mk (u : CProjCone 3) :
    Quotient.mk (cprojSetoid 3) u ∈ FermatSet ↔ fermatHom u.1 = 0 := by
  constructor
  · intro h; exact h u rfl
  · intro hu v hv
    obtain ⟨c, _, hvu⟩ := (cprojMk_eq_iff v u).mp hv
    rw [hvu, fermatHom_smul, hu, mul_zero]

lemma isClosed_fermatSet : IsClosed FermatSet := by
  rw [← isOpen_compl_iff]
  change IsOpen (Quotient.mk (cprojSetoid 3) ⁻¹' FermatSetᶜ)
  have heq : Quotient.mk (cprojSetoid 3) ⁻¹' FermatSetᶜ =
      {u : CProjCone 3 | fermatHom u.1 ≠ 0} :=
    Set.ext fun u => (mem_fermatSet_mk u).not
  rw [heq]
  refine isOpen_ne.preimage ?_
  exact continuous_finsetSum _ fun i _ =>
    (((continuous_apply i).comp continuous_subtype_val).pow 3)

lemma compactSpace_fermat : CompactSpace FermatCarrier :=
  haveI := compactSpace_cproj 3
  isCompact_iff_compactSpace.mp isClosed_fermatSet.isCompact

/-- Affine Fermat cubic polynomial `1 + w₀³ + w₁³ + w₂³ ∈ ℂ[w₀, w₁, w₂]`. -/
noncomputable def fermatAffPoly : MvPolynomial (Fin 3) ℂ :=
  1 + ∑ a : Fin 3, MvPolynomial.X a ^ 3

lemma eval_fermatAffPoly (w : CAff 3) :
    MvPolynomial.eval w fermatAffPoly = 1 + ∑ a : Fin 3, w a ^ 3 := by
  simp [fermatAffPoly]

lemma fermatHom_insertNth (i : Fin 4) (w : CAff 3) :
    fermatHom (i.insertNth (1 : ℂ) w) = 1 + ∑ a : Fin 3, w a ^ 3 := by
  unfold fermatHom
  rw [Fin.sum_univ_succAbove _ i, i.insertNth_apply_same, one_pow]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by rw [i.insertNth_apply_succAbove]

lemma insertNth_one_ne_zero (i : Fin 4) (w : CAff 3) : (i.insertNth (1 : ℂ) w : Fin 4 → ℂ) ≠ 0 :=
    by
  intro h; have hi := congrFun h i
  rw [Fin.insertNth_apply_same] at hi; exact one_ne_zero hi

lemma pderiv_fermatAffPoly (a : Fin 3) :
    MvPolynomial.pderiv a fermatAffPoly = MvPolynomial.C 3 * MvPolynomial.X a ^ 2 := by
  have hp3 : ∀ x : MvPolynomial (Fin 3) ℂ,
      MvPolynomial.pderiv a (x ^ 3) = 3 * x ^ 2 * MvPolynomial.pderiv a x := fun x => by
    rw [show x ^ 3 = x * (x * x) by ring, Derivation.leibniz, Derivation.leibniz]
    simp only [smul_eq_mul]; ring
  simp only [fermatAffPoly, map_add, Derivation.map_one_eq_zero, zero_add, map_sum, hp3,
    MvPolynomial.pderiv_X, Pi.single_apply]
  rw [Finset.sum_eq_single a]
  · simp [map_ofNat]
  · intro b _ hba; rw [if_neg hba, mul_zero]
  · intro ha; exact absurd (Finset.mem_univ a) ha

lemma polyDiff_fermatAffPoly (w v : CAff 3) :
    polyDiff fermatAffPoly w v = ∑ a : Fin 3, 3 * w a ^ 2 * v a := by
  simp [polyDiff, pderiv_fermatAffPoly]

def fermatDom (i : Fin 4) : Set FermatCarrier :=
  {p | p.1 ∈ cprojChartOpen 3 i}

noncomputable def fermatToAff (i : Fin 4) (p : FermatCarrier) : CAff 3 :=
  fun a => cprojRatio i (i.succAbove a) p.1

noncomputable def fermatFromAff (i : Fin 4) (w : CAff 3)
    (hw : 1 + ∑ a : Fin 3, w a ^ 3 = 0) : FermatCarrier :=
  ⟨cprojMk (i.insertNth 1 w) (insertNth_one_ne_zero i w),
   (mem_fermatSet_mk _).mpr ((fermatHom_insertNth i w).trans hw)⟩

lemma fermatFromAff_mem (i : Fin 4) (w : CAff 3) (hw : 1 + ∑ a : Fin 3, w a ^ 3 = 0) :
    fermatFromAff i w hw ∈ fermatDom i :=
  (mem_cprojChartOpen_mk i _).mpr (by simp)

lemma fermatToAff_fromAff (i : Fin 4) (w : CAff 3) (hw : 1 + ∑ a : Fin 3, w a ^ 3 = 0) :
    fermatToAff i (fermatFromAff i w hw) = w := by
  ext a
  exact (cprojRatio_mk i (i.succAbove a)
    ⟨i.insertNth 1 w, insertNth_one_ne_zero i w⟩ (by simp)).trans (by simp)

lemma fermat_insertNth_toAff (i : Fin 4) {p : FermatCarrier} (hp : p ∈ fermatDom i) :
    cprojMk (i.insertNth 1 (fermatToAff i p)) (insertNth_one_ne_zero i _) = p.1 := by
  rcases p with ⟨q, hq⟩
  induction q using Quotient.inductionOn with
  | h u =>
    have hui : u.1 i ≠ 0 := (mem_cprojChartOpen_mk i u).mp hp
    refine (cprojMk_eq_iff _ _).mpr ⟨(u.1 i)⁻¹, inv_ne_zero hui, funext fun m => ?_⟩
    by_cases hmi : m = i
    · subst hmi; simp [inv_mul_cancel₀ hui]
    · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hmi
      simp only [Fin.insertNth_apply_succAbove, fermatToAff, cprojRatio_mk i _ u hui,
        Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- Helper for projective ratio transition polynomials on chart `i` of `ℂℙ³`. -/
noncomputable def ratioPoly (i m : Fin 4) : MvPolynomial (Fin 3) ℂ :=
  if h : m = i then 1 else MvPolynomial.X (Classical.choose (Fin.exists_succAbove_eq h))

lemma eval_ratioPoly (i m : Fin 4) {p : FermatCarrier} (hp : p ∈ fermatDom i) :
    MvPolynomial.eval (fermatToAff i p) (ratioPoly i m) = cprojRatio i m p.1 := by
  unfold ratioPoly
  split_ifs with h
  · rw [h, map_one, cprojRatio_self i hp]
  · set a := Classical.choose (Fin.exists_succAbove_eq h)
    have ha : i.succAbove a = m := Classical.choose_spec (Fin.exists_succAbove_eq h)
    rw [MvPolynomial.eval_X, fermatToAff, ha]

lemma cprojRatio_eq_eval_ratioPoly (i a b : Fin 4) {p : FermatCarrier}
    (hpi : p ∈ fermatDom i) (hpa : p ∈ fermatDom a) :
    cprojRatio a b p.1 * MvPolynomial.eval (fermatToAff i p) (ratioPoly i a) =
      MvPolynomial.eval (fermatToAff i p) (ratioPoly i b) := by
  rw [eval_ratioPoly i a hpi, eval_ratioPoly i b hpi, mul_comm]
  exact cprojRatio_mul i a b hpi hpa

/-- The smooth Fermat cubic surface `D ⊂ ℂℙ³` as a `SmoothComplexVariety` of dimension `2`. -/
noncomputable def fermatVariety : SmoothComplexVariety where
  Carrier := FermatCarrier
  dim := 2
  Idx := Fin 4
  amb _ := 3
  numEq _ := 1
  domain := fermatDom
  isOpen_domain i := (isOpen_cprojChartOpen 3 i).preimage continuous_subtype_val
  cover p := by
    rcases p with ⟨q, hq⟩
    induction q using Quotient.inductionOn with
    | h u =>
      obtain ⟨i, hi⟩ := Function.ne_iff.mp u.2
      exact ⟨i, (mem_cprojChartOpen_mk i u).mpr hi⟩
  eqs _ _ := fermatAffPoly
  loc _ := 1
  toAff := fermatToAff
  mapsTo i := fun p hp => by
    refine ⟨fun _ => ?_, by rw [map_one]; exact one_ne_zero⟩
    rw [eval_fermatAffPoly, ← fermatHom_insertNth i]
    exact p.2 ⟨i.insertNth 1 (fermatToAff i p), insertNth_one_ne_zero i _⟩
      (fermat_insertNth_toAff i hp)
  surjOn i w hw := by
    have hw0 : 1 + ∑ a : Fin 3, w a ^ 3 = 0 := by simpa [eval_fermatAffPoly] using hw.1 0
    exact ⟨fermatFromAff i w hw0, fermatFromAff_mem i w hw0, fermatToAff_fromAff i w hw0⟩
  injOn i p₁ hp₁ p₂ hp₂ heq := Subtype.ext (by
    rw [← fermat_insertNth_toAff i hp₁, ← fermat_insertNth_toAff i hp₂]
    exact congrArg (fun w => cprojMk (i.insertNth 1 w) (insertNth_one_ne_zero i w)) heq)
  continuousOn_toAff i := continuousOn_pi.mpr fun a =>
    (continuousOn_cprojRatio 3 i (i.succAbove a)).comp continuous_subtype_val.continuousOn
      (fun _ hp => hp)
  isOpenMap_toAff i U hU hUsub := by
    obtain ⟨U', hU', rfl⟩ := isOpen_induced_iff.mp hU
    let rawF : CAff 3 → CProj 3 := fun w =>
      Quotient.mk (cprojSetoid 3) ⟨i.insertNth 1 w, insertNth_one_ne_zero i w⟩
    have hraw_c : Continuous rawF := by
      refine continuous_quot_mk.comp (Continuous.subtype_mk (continuous_pi fun k => ?_) _)
      by_cases hki : k = i
      · subst hki; simpa using continuous_const
      · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hki
        simpa using continuous_apply a
    refine ⟨rawF ⁻¹' U', hU'.preimage hraw_c, ?_⟩
    ext w; constructor
    · rintro ⟨p, hpU', rfl⟩
      have hpi : p ∈ fermatDom i := hUsub hpU'
      have hraw_p : rawF (fermatToAff i p) = p.1 := by
        rcases p with ⟨q, hq⟩; dsimp only [fermatDom, fermatToAff, rawF] at hpi ⊢
        induction q using Quotient.inductionOn with
        | h u =>
          have hui := (mem_cprojChartOpen_mk i u).mp hpi
          refine (cprojMk_eq_iff _ _).mpr ⟨(u.1 i)⁻¹, inv_ne_zero hui, funext fun k => ?_⟩
          change (i.insertNth (1 : ℂ) _ : Fin 4 → ℂ) k = (u.1 i)⁻¹ * u.1 k
          by_cases hki : k = i
          · subst hki; rw [Fin.insertNth_apply_same, inv_mul_cancel₀ hui]
          · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hki
            rw [Fin.insertNth_apply_succAbove]
            exact (cprojRatio_mk i (i.succAbove a) u hui).trans (by
              rw [div_eq_mul_inv, mul_comm])
      have hmem : rawF (fermatToAff i p) ∈ FermatSet := by rw [hraw_p]; exact p.2
      have hweq : MvPolynomial.eval (fermatToAff i p) fermatAffPoly = 0 := by
        rw [eval_fermatAffPoly, ← fermatHom_insertNth]
        exact (mem_fermatSet_mk ⟨i.insertNth 1 (fermatToAff i p),
          insertNth_one_ne_zero i (fermatToAff i p)⟩).mp hmem
      have h1ne : MvPolynomial.eval (fermatToAff i p) (1 : MvPolynomial (Fin 3) ℂ) ≠ 0 := by
        rw [map_one]; exact one_ne_zero
      exact ⟨by change rawF _ ∈ U'; rwa [hraw_p], fun _ => hweq, h1ne⟩
    · rintro ⟨hwU', hweq, _⟩
      have hw0 : 1 + ∑ a : Fin 3, w a ^ 3 = 0 := by simpa [eval_fermatAffPoly] using hweq 0
      exact ⟨fermatFromAff i w hw0, hwU', fermatToAff_fromAff i w hw0⟩
  jacobian_smooth i w hw := by
    have hw0 : 1 + ∑ a : Fin 3, w a ^ 3 = 0 := by simpa [eval_fermatAffPoly] using hw.1 0
    have hex : ∃ a : Fin 3, w a ≠ 0 := by
      by_contra hall; push Not at hall
      simp [hall] at hw0
    obtain ⟨a, ha⟩ := hex
    refine ⟨Finset.univ, by simp, fun y => ?_, Set.univ, isOpen_univ, Set.mem_univ w,
      fun _ _ h k => h ⟨k, Finset.mem_univ k⟩⟩
    have hc : 3 * w a ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 ha)
    refine ⟨Pi.single a (y ⟨0, Finset.mem_univ 0⟩ * (3 * w a ^ 2)⁻¹), funext fun ⟨k, _⟩ => ?_⟩
    fin_cases k
    change polyDiff fermatAffPoly w _ = _
    rw [polyDiff_fermatAffPoly, Finset.sum_eq_single a
      (fun b _ hba => by simp [hba])
      (fun h => absurd (Finset.mem_univ a) h), Pi.single_eq_same]
    change 3 * w a ^ 2 * (y ⟨0, Finset.mem_univ 0⟩ * (3 * w a ^ 2)⁻¹) = y ⟨0, Finset.mem_univ 0⟩
    field_simp [hc]
  transition_reg i j x hx c := by
    have hxj_ne : MvPolynomial.eval (fermatToAff i x) (ratioPoly i j) ≠ 0 := by
      rw [eval_ratioPoly i j hx.1]
      intro h0
      have := cprojRatio_mul i j i hx.1 hx.2
      rw [h0, zero_mul, cprojRatio_self i hx.1] at this
      exact zero_ne_one this
    refine ⟨ratioPoly i (j.succAbove c), ratioPoly i j, hxj_ne, fun y hy _ => ?_⟩
    exact cprojRatio_eq_eval_ratioPoly i j (j.succAbove c) hy.1 hy.2

/-! ### 2b. Zariski irreducibility of `D` -/

/-- Nullstellensatz for `fermatAffPoly`: any `Q ∈ ℂ[w₀, w₁, w₂]` vanishing on `V(fermatAffPoly)`
is divisible by `fermatAffPoly`, and `fermatAffPoly` is irreducible (hence prime). -/
lemma finSuccEquiv2_fermat :
    MvPolynomial.finSuccEquiv ℂ 2 fermatAffPoly =
      Polynomial.X ^ 3 + Polynomial.C (1 + MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 3) := by
  have he1 : MvPolynomial.finSuccEquiv ℂ 2 (MvPolynomial.X (Fin.succ 0)) =
      Polynomial.C (MvPolynomial.X 0) := MvPolynomial.finSuccEquiv_X_succ
  have he2 : MvPolynomial.finSuccEquiv ℂ 2 (MvPolynomial.X (Fin.succ 1)) =
      Polynomial.C (MvPolynomial.X 1) := MvPolynomial.finSuccEquiv_X_succ
  unfold fermatAffPoly; rw [Fin.sum_univ_three]
  rw [show (1 : Fin 3) = Fin.succ 0 from rfl, show (2 : Fin 3) = Fin.succ 1 from rfl]
  simp only [map_add, map_one, map_pow, MvPolynomial.finSuccEquiv_X_zero, he1, he2]
  ext n; rcases n with _ | _ | _ | _ | n <;> simp [Polynomial.coeff_X_pow] <;> ring

lemma fermatAffPoly_dvd_of_vanish {Q : MvPolynomial (Fin 3) ℂ}
    (hvan : ∀ w : CAff 3, 1 + ∑ a : Fin 3, w a ^ 3 = 0 → MvPolynomial.eval w Q = 0) :
    fermatAffPoly ∣ Q := by
  let e := MvPolynomial.finSuccEquiv ℂ 2
  set F : Polynomial (MvPolynomial (Fin 2) ℂ) := e fermatAffPoly
  let cPoly : MvPolynomial (Fin 2) ℂ := 1 + MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 3
  have hF_eq : F = Polynomial.X ^ 3 + Polynomial.C cPoly := finSuccEquiv2_fermat
  have hF_monic : F.Monic := by rw [hF_eq]; exact Polynomial.monic_X_pow_add_C cPoly (by norm_num)
  have hF_deg : F.natDegree = 3 := by rw [hF_eq, Polynomial.natDegree_X_pow_add_C]
  let rem : Polynomial (MvPolynomial (Fin 2) ℂ) := (e Q) %ₘ F
  let quot : Polynomial (MvPolynomial (Fin 2) ℂ) := (e Q) /ₘ F
  have hdiv : rem + F * quot = e Q := Polynomial.modByMonic_add_div (e Q) F
  have hF_ne1 : F ≠ 1 := fun h1 => by
    have := congrArg Polynomial.natDegree h1; simp [hF_deg] at this
  have hrem_zero : ∀ k ∈ ({0, 1, 2} : Set ℕ), ∀ u : CAff 2,
      MvPolynomial.eval u (rem.coeff k) = 0 := by
    have hnz : ∀ u : CAff 2, 1 + u 0 ^ 3 + u 1 ^ 3 ≠ 0 →
        ∀ k ∈ ({0, 1, 2} : Set ℕ), MvPolynomial.eval u (rem.coeff k) = 0 := by
      intro u hcu
      let c : ℂ := 1 + u 0 ^ 3 + u 1 ^ 3
      let r0 := MvPolynomial.eval u (rem.coeff 0)
      let r1 := MvPolynomial.eval u (rem.coeff 1)
      let r2 := MvPolynomial.eval u (rem.coeff 2)
      have hrem_ev : ∀ s : ℂ, (Polynomial.map (MvPolynomial.eval u) rem).eval s =
          r0 + r1 * s + r2 * s ^ 2 := by
        intro s
        by_cases hr0 : rem = 0
        · simp [hr0, r0, r1, r2]
        · have hlt : rem.natDegree < 3 :=
            hF_deg ▸ Polynomial.natDegree_modByMonic_lt (e Q) hF_monic hF_ne1
          have hform : rem = Polynomial.C (rem.coeff 0) +
              Polynomial.C (rem.coeff 1) * Polynomial.X +
              Polynomial.C (rem.coeff 2) * Polynomial.X ^ 2 := by
            ext m; rcases m with _ | _ | _ | m
            · simp
            · simp
            · simp
            · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (show rem.natDegree < m + 3 by omega)]
          conv_lhs => rw [hform]; simp [r0, r1, r2]
      have hroot : ∀ s : ℂ, s ^ 3 + c = 0 → r0 + r1 * s + r2 * s ^ 2 = 0 := by
        intro s hs
        have hw : 1 + ∑ a : Fin 3, (Fin.cons s u : CAff 3) a ^ 3 = 0 := by
          rw [Fin.sum_univ_three]
          change 1 + (s ^ 3 + u 0 ^ 3 + u 1 ^ 3) = 0
          linear_combination hs
        have hQ0 := hvan (Fin.cons s u) hw
        rw [MvPolynomial.eval_eq_eval_mv_eval' u s Q] at hQ0
        have hm := congrArg (fun p => (Polynomial.map (MvPolynomial.eval u) p).eval s) hdiv
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add,
          Polynomial.eval_mul, hrem_ev s] at hm
        have hFs : (Polynomial.map (MvPolynomial.eval u) F).eval s = 0 := by
          rw [hF_eq]; simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
            Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_C, cPoly, map_add, map_pow, map_one, MvPolynomial.eval_X]
          simpa [c] using hs
        rw [hFs, zero_mul, add_zero] at hm
        exact hm.trans hQ0
      obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 3 + Polynomial.C c)
        (by rw [Polynomial.degree_X_pow_add_C (by norm_num)]; norm_num)
      have hα3 : α ^ 3 + c = 0 := by simpa [Polynomial.IsRoot] using hα
      have hα0 : α ≠ 0 := fun h0 => hcu (by simpa [h0, c] using hα3)
      let ω : ℂ := (-1 + Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)) / 2
      have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
        norm_cast; exact Real.sq_sqrt (by norm_num)
      have hω3 : ω ^ 3 = 1 := by
        have hω2 : ω ^ 2 = (-1 - Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)) / 2 := by
          calc ω ^ 2 = (1 - 2 * Complex.I * ((Real.sqrt 3 : ℝ) : ℂ) +
              Complex.I ^ 2 * ((Real.sqrt 3 : ℝ) : ℂ) ^ 2) / 4 := by dsimp only [ω]; ring
            _ = _ := by rw [Complex.I_sq, hsq3]; ring
        calc ω ^ 3 = ω ^ 2 * ω := by ring
          _ = (1 - Complex.I ^ 2 * ((Real.sqrt 3 : ℝ) : ℂ) ^ 2) / 4 := by
            rw [hω2]; dsimp only [ω]; ring
          _ = 1 := by rw [Complex.I_sq, hsq3]; ring
      have hω1 : ω ≠ 1 := fun h => by
        have him : ω.im = Real.sqrt 3 / 2 := by simp [ω, div_eq_mul_inv]
        rw [h, Complex.one_im] at him
        linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num)]
      have hω2 : ω ^ 2 ≠ 1 := fun h => hω1 (by
        have : ω * ω ^ 2 = ω * 1 := congrArg (ω * ·) h
        rw [← pow_succ', hω3, mul_one] at this; exact this.symm)
      have hω12 : ω ≠ ω ^ 2 := fun h => hω1 (mul_left_cancel₀
        (show ω ≠ 0 from fun h0 => by simp [h0] at hω3) (by simpa [sq] using h.symm))
      have he0 := hroot α hα3
      have he1 := hroot (ω * α) (by rw [mul_pow, hω3, one_mul]; exact hα3)
      have he2 := hroot (ω ^ 2 * α) (by
        rw [mul_pow, show (ω ^ 2) ^ 3 = (ω ^ 3) ^ 2 by ring, hω3, one_pow, one_mul]; exact hα3)
      have q1 : r1 + r2 * (α + ω * α) = 0 := mul_left_cancel₀
        (sub_ne_zero.mpr fun h => hω1 (mul_right_cancel₀ hα0 (by simpa using h.symm)))
        (by linear_combination he0 - he1)
      have q2 : r1 + r2 * (α + ω ^ 2 * α) = 0 := mul_left_cancel₀
        (sub_ne_zero.mpr fun h => hω2 (mul_right_cancel₀ hα0 (by simpa using h.symm)))
        (by linear_combination he0 - he2)
      have hr2 : r2 = 0 := mul_left_cancel₀
        (sub_ne_zero.mpr fun h => hω12 (mul_right_cancel₀ hα0 h))
        (by linear_combination q1 - q2)
      have hr1 : r1 = 0 := by simpa [hr2] using q1
      have hr0 : r0 = 0 := by simpa [hr1, hr2] using he0
      rintro k (rfl | rfl | rfl); exact hr0; exact hr1; exact hr2
    intro k hk u
    by_cases hcu : 1 + u 0 ^ 3 + u 1 ^ 3 ≠ 0
    · exact hnz u hcu k hk
    · by_contra hne
      let γ : ℝ → CAff 2 := fun t => ![u 0 + (t : ℂ), u 1]
      have hγc : Continuous γ := continuous_pi fun j => by
        fin_cases j
        · exact continuous_const.add Complex.continuous_ofReal
        · exact continuous_const
      have hγ0 : γ 0 = u := by ext j; fin_cases j <;> simp [γ]
      have hca : ContinuousAt (fun t : ℝ => MvPolynomial.eval (γ t) (rem.coeff k)) 0 :=
        ((MvPolynomial.continuous_eval _).comp hγc).continuousAt
      obtain ⟨δ, hδ, hbδ⟩ := Metric.eventually_nhds_iff.mp (hca.eventually_ne (by rwa [hγ0]))
      let P : Polynomial ℂ := (Polynomial.C (u 0) + Polynomial.X) ^ 3 +
        Polynomial.C (1 + u 1 ^ 3)
      have hPne : P ≠ 0 := fun h0 => by
        have hc3 : P.coeff 3 = 0 := by rw [h0]; simp
        have hexp : P = Polynomial.X ^ 3 + Polynomial.C (3 * u 0) * Polynomial.X ^ 2 +
            Polynomial.C (3 * u 0 ^ 2) * Polynomial.X +
            Polynomial.C (1 + u 0 ^ 3 + u 1 ^ 3) := by
          simp only [P, map_add, map_mul, map_pow, map_one, map_ofNat]; ring
        rw [hexp] at hc3
        simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
          Polynomial.coeff_X, Polynomial.coeff_C] at hc3
        norm_num at hc3
      have hfin : (P.roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
      let seq : ℕ → ℂ := fun m => ((δ / (2 * ((m : ℝ) + 1)) : ℝ) : ℂ)
      have hinj : Function.Injective seq := fun m₁ m₂ h => by
        have h1 := Complex.ofReal_injective h
        have p1 : (0 : ℝ) < 2 * ((m₁ : ℝ) + 1) := by positivity
        have p2 : (0 : ℝ) < 2 * ((m₂ : ℝ) + 1) := by positivity
        rw [div_eq_div_iff p1.ne' p2.ne'] at h1
        exact Nat.cast_injective (show (m₁ : ℝ) = m₂ by nlinarith)
      obtain ⟨m, hm⟩ : ∃ m : ℕ, seq m ∉ (P.roots.toFinset : Set ℂ) := by
        by_contra hall; push Not at hall
        have hfr : (Set.univ : Set ℕ).Finite := by
          have hs : seq ⁻¹' (P.roots.toFinset : Set ℂ) = Set.univ :=
            Set.eq_univ_of_forall hall
          rw [← hs]; exact hfin.preimage hinj.injOn
        exact Set.infinite_univ hfr
      let tm : ℝ := δ / (2 * ((m : ℝ) + 1))
      have htm_lt : dist tm 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity : 0 < tm),
          div_lt_iff₀ (by positivity)]
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; nlinarith
      have hcu' : 1 + (γ tm) 0 ^ 3 + (γ tm) 1 ^ 3 ≠ 0 := fun h0 => hm <|
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPne).mpr (by
          rw [Polynomial.IsRoot.def]
          simp only [P, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_C,
            Polynomial.eval_X]
          simp only [γ, Matrix.cons_val_zero, Matrix.cons_val_one] at h0
          change (u 0 + (tm : ℂ)) ^ 3 + (1 + u 1 ^ 3) = 0; linear_combination h0))
      exact hbδ htm_lt (hnz (γ tm) hcu' k hk)
  have hpoly_zero : ∀ R : MvPolynomial (Fin 2) ℂ,
      (∀ u : CAff 2, MvPolynomial.eval u R = 0) → R = 0 := by
    intro R hR
    let e1 := MvPolynomial.finSuccEquiv ℂ 1
    apply e1.injective; rw [map_zero]; refine Polynomial.ext fun d => ?_
    rw [Polynomial.coeff_zero]
    let e0 := MvPolynomial.finSuccEquiv ℂ 0
    apply e0.injective; rw [map_zero]
    have hpm : Polynomial.map (MvPolynomial.eval (0 : CAff 0)) (e0 ((e1 R).coeff d)) = 0 :=
      Polynomial.funext fun s => by
        have hp1 : Polynomial.map (MvPolynomial.eval (Fin.cons s (0 : CAff 0))) (e1 R) = 0 :=
          Polynomial.funext fun t => by
            have ht := hR (Fin.cons t (Fin.cons s (0 : CAff 0)))
            rw [MvPolynomial.eval_eq_eval_mv_eval' (Fin.cons s (0 : CAff 0)) t R] at ht
            simpa [e1] using ht
        have hcd := congrArg (fun q => q.coeff d) hp1
        simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hcd
        rw [MvPolynomial.eval_eq_eval_mv_eval' (0 : CAff 0) s ((e1 R).coeff d)] at hcd
        simpa [e0] using hcd
    refine Polynomial.ext fun m => ?_; rw [Polynomial.coeff_zero]
    have hcm := congrArg (fun q => q.coeff m) hpm
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hcm
    rw [MvPolynomial.eq_C_of_isEmpty ((e0 ((e1 R).coeff d)).coeff m)] at hcm ⊢
    rw [MvPolynomial.eval_C] at hcm; rw [hcm, map_zero]
  have hrem_eq0 : rem = 0 := by
    by_contra hne
    have hlt : rem.natDegree < 3 :=
      hF_deg ▸ Polynomial.natDegree_modByMonic_lt (e Q) hF_monic hF_ne1
    apply hne; refine Polynomial.ext fun k => ?_; rw [Polynomial.coeff_zero]
    rcases k with _ | _ | _ | k
    · exact hpoly_zero _ (hrem_zero 0 (by simp))
    · exact hpoly_zero _ (hrem_zero 1 (by simp))
    · exact hpoly_zero _ (hrem_zero 2 (by simp))
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (show rem.natDegree < k + 3 by omega)
  rw [hrem_eq0, zero_add] at hdiv
  refine ⟨e.symm quot, e.injective ?_⟩
  rw [map_mul, e.apply_symm_apply]; exact hdiv.symm

lemma irreducible_fermatAffPoly : Irreducible fermatAffPoly := by
  let e := MvPolynomial.finSuccEquiv ℂ 2
  let cPoly : MvPolynomial (Fin 2) ℂ := 1 + MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 3
  set F : Polynomial (MvPolynomial (Fin 2) ℂ) := e fermatAffPoly
  have hF_eq : F = Polynomial.X ^ 3 + Polynomial.C cPoly := finSuccEquiv2_fermat
  have hF_monic : F.Monic := by rw [hF_eq]; exact Polynomial.monic_X_pow_add_C cPoly (by norm_num)
  have hF_deg : F.natDegree = 3 := by rw [hF_eq, Polynomial.natDegree_X_pow_add_C]
  have hno_root : ∀ g : MvPolynomial (Fin 2) ℂ, g ^ 3 + cPoly ≠ 0 := by
    intro g hg
    -- Specialize X_1 = 0 via MvPolynomial.aeval ![Polynomial.X, 0] : ℂ[X_0, X_1] → ℂ[T].
    let sp : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] Polynomial ℂ :=
      MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℂ)]
    have hsp := congrArg sp hg
    have hsc : sp cPoly = 1 + Polynomial.X ^ 3 := by
      simp [sp, cPoly]
    rw [map_add, map_pow, hsc] at hsp
    set h : Polynomial ℂ := sp g
    have hh3 : h ^ 3 = -(1 + Polynomial.X ^ 3) := eq_neg_of_add_eq_zero_left (by simpa using hsp)
    have hh_ne : h ≠ 0 := fun h0 => by
      rw [h0, zero_pow (by norm_num)] at hh3
      have := congrArg (Polynomial.eval 0) hh3; simp at this
    have hdeg3 : (h ^ 3).natDegree = 3 := by
      rw [hh3, Polynomial.natDegree_neg, add_comm, ← Polynomial.C_1,
        Polynomial.natDegree_X_pow_add_C]
    rw [Polynomial.natDegree_pow] at hdeg3
    have hdeg1 : h.natDegree = 1 := by omega
    have hform : h = Polynomial.C (h.coeff 1) * Polynomial.X + Polynomial.C (h.coeff 0) := by
      ext n
      rcases n with _ | _ | n
      · simp
      · simp
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (show h.natDegree < n + 2 by omega)]
    have ha3 : h.coeff 1 ^ 3 = -1 := by
      have := congrArg (fun S => S.coeff 3) hh3
      rw [hform] at this
      have hexp : (Polynomial.C (h.coeff 1) * Polynomial.X + Polynomial.C (h.coeff 0)) ^ 3 =
          Polynomial.C (h.coeff 1 ^ 3) * Polynomial.X ^ 3 +
          Polynomial.C (3 * h.coeff 1 ^ 2 * h.coeff 0) * Polynomial.X ^ 2 +
          Polynomial.C (3 * h.coeff 1 * h.coeff 0 ^ 2) * Polynomial.X +
          Polynomial.C (h.coeff 0 ^ 3) := by simp only [map_pow, map_mul, map_ofNat]; ring
      rw [hexp] at this
      simp only [Polynomial.coeff_add, Polynomial.coeff_neg, Polynomial.coeff_one,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X,
        Polynomial.coeff_C] at this
      norm_num at this; exact this
    have hb3 : h.coeff 0 ^ 3 = -1 := by
      have := congrArg (Polynomial.eval 0) hh3
      rw [hform] at this; simpa using this
    have hab : h.coeff 1 = 0 ∨ h.coeff 0 = 0 := by
      have := congrArg (fun S => S.coeff 2) hh3
      rw [hform] at this
      have hexp : (Polynomial.C (h.coeff 1) * Polynomial.X + Polynomial.C (h.coeff 0)) ^ 3 =
          Polynomial.C (h.coeff 1 ^ 3) * Polynomial.X ^ 3 +
          Polynomial.C (3 * h.coeff 1 ^ 2 * h.coeff 0) * Polynomial.X ^ 2 +
          Polynomial.C (3 * h.coeff 1 * h.coeff 0 ^ 2) * Polynomial.X +
          Polynomial.C (h.coeff 0 ^ 3) := by simp only [map_pow, map_mul, map_ofNat]; ring
      rw [hexp] at this
      simp only [Polynomial.coeff_add, Polynomial.coeff_neg, Polynomial.coeff_one,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X,
        Polynomial.coeff_C] at this
      norm_num at this; exact this
    have ha0 : h.coeff 1 ≠ 0 := fun h0 => by rw [h0] at ha3; norm_num at ha3
    have hb0 : h.coeff 0 ≠ 0 := fun h0 => by rw [h0] at hb3; norm_num at hb3
    exact hab.elim ha0 hb0
  have hF_irr : Irreducible F := by
    refine ⟨fun hu => by
      have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
    intro A B hAB
    have hA0 : A ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hAB; have := congrArg Polynomial.natDegree hAB; simp [hF_deg] at this
    have hB0 : B ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hAB; have := congrArg Polynomial.natDegree hAB; simp [hF_deg] at this
    have hsum : A.natDegree + B.natDegree = 3 := by
      rw [← Polynomial.natDegree_mul hA0 hB0, ← hAB, hF_deg]
    have hlc : IsUnit (A.leadingCoeff * B.leadingCoeff) := by
      rw [← Polynomial.leadingCoeff_mul, ← hAB, hF_monic.leadingCoeff]; exact isUnit_one
    have hAu : IsUnit A.leadingCoeff := isUnit_of_mul_isUnit_left hlc
    have hBu : IsUnit B.leadingCoeff := isUnit_of_mul_isUnit_right hlc
    by_cases hA0d : A.natDegree = 0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero hA0d]
      rw [Polynomial.leadingCoeff, hA0d] at hAu
      exact hAu.map Polynomial.C
    · by_cases hB0d : B.natDegree = 0
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hB0d]
        rw [Polynomial.leadingCoeff, hB0d] at hBu
        exact hBu.map Polynomial.C
      · exfalso
        -- Either A.natDegree = 1 or B.natDegree = 1, giving a root of F in MvPolynomial (Fin 2) ℂ!
        have hex1 : ∃ L : Polynomial (MvPolynomial (Fin 2) ℂ),
            L.natDegree = 1 ∧ IsUnit L.leadingCoeff ∧ L ∣ F := by
          by_cases hA1 : A.natDegree = 1
          · exact ⟨A, hA1, hAu, hAB ▸ dvd_mul_right A B⟩
          · exact ⟨B, by omega, hBu, hAB ▸ dvd_mul_left B A⟩
        obtain ⟨L, hL1, hLu, K, hLK⟩ := hex1
        obtain ⟨u, hu⟩ := hLu
        let g : MvPolynomial (Fin 2) ℂ := -((↑u⁻¹ : MvPolynomial (Fin 2) ℂ) * L.coeff 0)
        have hLg : L.eval g = 0 := by
          have hLf : L = Polynomial.C (L.coeff 1) * Polynomial.X + Polynomial.C (L.coeff 0) := by
            ext n; rcases n with _ | _ | n
            · simp
            · simp
            · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (show L.natDegree < n + 2 by omega)]
          have hc1 : L.coeff 1 = ↑u := by rw [← hL1]; exact hu.symm
          rw [hLf, hc1, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X, Polynomial.eval_C]
          simp only [g, mul_neg, ← mul_assoc, Units.mul_inv, one_mul, neg_add_cancel]
        have hFg : F.eval g = 0 := by rw [hLK, Polynomial.eval_mul, hLg, zero_mul]
        rw [hF_eq, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C] at hFg
        exact hno_root g hFg
  exact (MulEquiv.irreducible_iff e.toRingEquiv.toMulEquiv).mp hF_irr

lemma fermat_chart_zariski_inter {Q₁ Q₂ : MvPolynomial (Fin 3) ℂ}
    (h₁ : ∃ w₁ : CAff 3, 1 + ∑ a : Fin 3, w₁ a ^ 3 = 0 ∧ MvPolynomial.eval w₁ Q₁ ≠ 0)
    (h₂ : ∃ w₂ : CAff 3, 1 + ∑ a : Fin 3, w₂ a ^ 3 = 0 ∧ MvPolynomial.eval w₂ Q₂ ≠ 0) :
    ∃ w : CAff 3, 1 + ∑ a : Fin 3, w a ^ 3 = 0 ∧
      MvPolynomial.eval w Q₁ ≠ 0 ∧ MvPolynomial.eval w Q₂ ≠ 0 := by
  by_contra hno; push Not at hno
  have hvan : ∀ w : CAff 3, 1 + ∑ a : Fin 3, w a ^ 3 = 0 →
      MvPolynomial.eval w (Q₁ * Q₂) = 0 := by
    intro w hw
    rw [map_mul]
    by_cases hq1 : MvPolynomial.eval w Q₁ = 0
    · rw [hq1, zero_mul]
    · rw [hno w hw hq1, mul_zero]
  have hdvd := fermatAffPoly_dvd_of_vanish hvan
  have hprime : Prime fermatAffPoly :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp irreducible_fermatAffPoly
  rcases hprime.dvd_or_dvd hdvd with ⟨R, rfl⟩ | ⟨R, rfl⟩
  · obtain ⟨w₁, hw₁, hne₁⟩ := h₁
    exact hne₁ (by rw [map_mul, eval_fermatAffPoly, hw₁, zero_mul])
  · obtain ⟨w₂, hw₂, hne₂⟩ := h₂
    exact hne₂ (by rw [map_mul, eval_fermatAffPoly, hw₂, zero_mul])

lemma fermatVariety_nonempty : Nonempty fermatVariety.Carrier :=
  ⟨fermatFromAff 0 ![-1, 0, 0] (by
    rw [Fin.sum_univ_three]; norm_num [show (![-1, 0, 0] : CAff 3) 2 = 0 from rfl])⟩

lemma fermatDom_inter_nonempty (i j : Fin 4) :
    (fermatDom i ∩ fermatDom j).Nonempty := by
  by_cases hij : i = j
  · subst hij
    exact ⟨fermatFromAff i ![-1, 0, 0] (by
        rw [Fin.sum_univ_three]; norm_num [show (![-1, 0, 0] : CAff 3) 2 = 0 from rfl]),
      fermatFromAff_mem i _ _, fermatFromAff_mem i _ _⟩
  · obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
    let w : CAff 3 := Pi.single b (-1 : ℂ)
    have hw : 1 + ∑ a : Fin 3, w a ^ 3 = 0 := by
      rw [Finset.sum_eq_single b
        (fun a _ hab => by simp [w, Pi.single_eq_of_ne hab])
        (fun h => absurd (Finset.mem_univ b) h)]
      simp only [w, Pi.single_eq_same]; norm_num
    refine ⟨fermatFromAff i w hw, fermatFromAff_mem i w hw, ?_⟩
    refine (mem_cprojChartOpen_mk (i.succAbove b) _).mpr ?_
    simp [w]

lemma isIrreducible_fermatVariety : IsIrreducibleVariety fermatVariety := by
  refine ⟨fermatVariety_nonempty, fun U V hU hV ⟨pU, hpU⟩ ⟨pV, hpV⟩ => ?_⟩
  have hmeet0 : ∀ W : Set FermatCarrier, IsZariskiOpen fermatVariety W → W.Nonempty →
      (W ∩ fermatDom 0).Nonempty := by
    rintro W hW ⟨p, hp⟩
    obtain ⟨i, hpi⟩ := fermatVariety.cover p
    obtain ⟨Q, hQ, hQW⟩ := hW i p ⟨hp, hpi⟩
    obtain ⟨p₀, hp₀i, hp₀0⟩ := fermatDom_inter_nonempty i 0
    have hR : MvPolynomial.eval (fermatToAff i p₀) (ratioPoly i 0) ≠ 0 := by
      rw [eval_ratioPoly i 0 hp₀i]
      intro h0
      have := cprojRatio_mul i 0 i hp₀i hp₀0
      rw [h0, zero_mul, cprojRatio_self i hp₀i] at this
      exact zero_ne_one this
    have hpi_eq : 1 + ∑ a : Fin 3, (fermatToAff i p) a ^ 3 = 0 := by
      have h0 : MvPolynomial.eval (fermatToAff i p) fermatAffPoly = 0 :=
          (fermatVariety.mapsTo i hpi).1 (0 : Fin 1); rwa [eval_fermatAffPoly] at h0
    have hp0_eq : 1 + ∑ a : Fin 3, (fermatToAff i p₀) a ^ 3 = 0 := by
      have h0 : MvPolynomial.eval (fermatToAff i p₀) fermatAffPoly = 0 :=
          (fermatVariety.mapsTo i hp₀i).1 (0 : Fin 1); rwa [eval_fermatAffPoly] at h0
    obtain ⟨w, hw, hwQ, hwR⟩ := fermat_chart_zariski_inter
      ⟨fermatToAff i p, hpi_eq, hQ⟩ ⟨fermatToAff i p₀, hp0_eq, hR⟩
    let q := fermatFromAff i w hw
    have hqi : q ∈ fermatDom i := fermatFromAff_mem i w hw
    have htw : fermatToAff i q = w := fermatToAff_fromAff i w hw
    refine ⟨q, hQW q hqi (by change MvPolynomial.eval (fermatToAff i q) Q ≠ 0; rwa [htw]), ?_⟩
    rw [← htw, eval_ratioPoly i 0 hqi] at hwR
    rcases q with ⟨qq, hqq⟩
    induction qq using Quotient.inductionOn with
    | h u =>
      have hui := (mem_cprojChartOpen_mk i u).mp hqi
      rw [cprojRatio_mk i 0 u hui] at hwR
      exact (mem_cprojChartOpen_mk 0 u).mpr (left_ne_zero_of_mul (div_ne_zero_iff.mp hwR |>
        fun h => mul_ne_zero h.1 h.2))
  obtain ⟨q₁, hq₁U, hq₁0⟩ := hmeet0 U hU ⟨pU, hpU⟩
  obtain ⟨q₂, hq₂V, hq₂0⟩ := hmeet0 V hV ⟨pV, hpV⟩
  obtain ⟨Q₁, hQ₁, hQ₁U⟩ := hU (0 : Fin 4) q₁ ⟨hq₁U, hq₁0⟩
  obtain ⟨Q₂, hQ₂, hQ₂V⟩ := hV (0 : Fin 4) q₂ ⟨hq₂V, hq₂0⟩
  have he1 : 1 + ∑ a : Fin 3, (fermatToAff 0 q₁) a ^ 3 = 0 := by
    have h0 : MvPolynomial.eval (fermatToAff 0 q₁) fermatAffPoly = 0 :=
        (fermatVariety.mapsTo (0 : Fin 4) hq₁0).1 (0 : Fin 1); rwa [eval_fermatAffPoly] at h0
  have he2 : 1 + ∑ a : Fin 3, (fermatToAff 0 q₂) a ^ 3 = 0 := by
    have h0 : MvPolynomial.eval (fermatToAff 0 q₂) fermatAffPoly = 0 :=
        (fermatVariety.mapsTo (0 : Fin 4) hq₂0).1 (0 : Fin 1); rwa [eval_fermatAffPoly] at h0
  obtain ⟨w, hw, hw1, hw2⟩ := fermat_chart_zariski_inter ⟨_, he1, hQ₁⟩ ⟨_, he2, hQ₂⟩
  let q := fermatFromAff 0 w hw
  have hq0 := fermatFromAff_mem 0 w hw
  have htw := fermatToAff_fromAff 0 w hw
  exact ⟨q, hQ₁U q hq0 (by change MvPolynomial.eval (fermatToAff 0 q) Q₁ ≠ 0; rwa [htw]),
    hQ₂V q hq0 (by change MvPolynomial.eval (fermatToAff 0 q) Q₂ ≠ 0; rwa [htw])⟩

/-! ### 2c. Tautological bundle `𝒪_D(-1)`, anti-ampleness, canonical bundle, and `IsFano D` -/

lemma isZariskiOpen_fermatDom (a : Fin 4) : IsZariskiOpen fermatVariety (fermatDom a) := by
  intro i x ⟨hxa, hxi⟩
  have hne : MvPolynomial.eval (fermatToAff i x) (ratioPoly i a) ≠ 0 := by
    rw [eval_ratioPoly i a hxi]
    intro h0
    have := cprojRatio_mul i a i hxi hxa
    rw [h0, zero_mul, cprojRatio_self i hxi] at this; exact zero_ne_one this
  refine ⟨ratioPoly i a, hne, fun y hyi hny => ?_⟩
  change MvPolynomial.eval (fermatToAff i y) (ratioPoly i a) ≠ 0 at hny
  rw [eval_ratioPoly i a hyi] at hny
  rcases y with ⟨q, hq⟩
  induction q using Quotient.inductionOn with
  | h u =>
    have hui := (mem_cprojChartOpen_mk i u).mp hyi
    rw [cprojRatio_mk i a u hui] at hny
    exact (mem_cprojChartOpen_mk a u).mpr (div_ne_zero_iff.mp hny).1

lemma isRegularOn_cprojRatio_fermat (a b : Fin 4) :
    IsRegularOn fermatVariety (fermatDom a) (fun p => cprojRatio a b p.1) := by
  intro x hxa
  refine ⟨a, hxa, ratioPoly a b, 1, by simp, fun y ⟨hya, _⟩ _ => ?_⟩
  change cprojRatio a b y.1 * MvPolynomial.eval (fermatToAff a y) 1 =
    MvPolynomial.eval (fermatToAff a y) (ratioPoly a b)
  rw [map_one, mul_one, eval_ratioPoly a b hya]

/-- The anti-ample line bundle `𝒪_D(-1)` on the Fermat cubic surface `D`
(frame cocycle `trans a b [u] = u_a / u_b = cprojRatio b a [u]`). -/
noncomputable def fermatOm1 : AlgLineBundle fermatVariety where
  Idx := Fin 4
  coverOpen := fermatDom
  isZariskiOpen_cover := isZariskiOpen_fermatDom
  covers := fermatVariety.cover
  trans a b p := cprojRatio b a p.1
  reg_trans a b x hx :=
    let ⟨i, hi, P, Q, hQ, hPQ⟩ := isRegularOn_cprojRatio_fermat b a x hx.2
    ⟨i, hi, P, Q, hQ, fun y hy => hPQ y ⟨hy.1.2, hy.2⟩⟩
  trans_ne_zero a b x hx := by
    intro h0
    have := cprojRatio_mul b a b hx.2 hx.1
    rw [h0, zero_mul, cprojRatio_self b hx.2] at this; exact zero_ne_one this
  trans_refl a x hx := cprojRatio_self a hx
  trans_cocycle a b c x hx := by
    rw [mul_comm]
    exact (cprojRatio_mul c b a hx.2 hx.1.2).symm

lemma isAntiAmple_fermatOm1 : IsAntiAmple fermatOm1 := by
  refine ⟨1, Nat.one_pos, 3, fun m =>
    { val := fun a p => cprojRatio a m p.1
      reg_val := fun a => isRegularOn_cprojRatio_fermat a m
      compat := fun a b x hx => by
        change cprojRatio a m x.1 = ((cprojRatio b a x.1)⁻¹ ^ 1) * cprojRatio b m x.1
        rw [pow_one]
        have hba : (cprojRatio b a x.1)⁻¹ = cprojRatio a b x.1 := by
          have h := cprojRatio_mul a b a hx.1 hx.2
          rw [cprojRatio_self a hx.1] at h
          exact inv_eq_of_mul_eq_one_left h
        rw [hba, cprojRatio_mul a b m hx.1 hx.2] },
    Subtype.val, ?_, ?_, ?_, ?_⟩
  · -- Basepoint-free Kodaira morphism equals Subtype.val : D ↪ ℂℙ³.
    intro a x hxa
    have hne : (fun m : Fin 4 => cprojRatio a m x.1) ≠ 0 := fun h0 =>
      one_ne_zero ((cprojRatio_self a hxa).symm.trans (congrFun h0 a))
    refine ⟨hne, ?_⟩
    rcases x with ⟨q, hq⟩
    induction q using Quotient.inductionOn with
    | h u =>
      have hua : u.1 a ≠ 0 := (mem_cprojChartOpen_mk a u).mp hxa
      symm
      refine (cprojMk_eq_iff _ _).mpr ⟨(u.1 a)⁻¹, inv_ne_zero hua, funext fun m => ?_⟩
      simp [cprojRatio_mk a m u hua, div_eq_mul_inv, mul_comm]
  · -- Closed topological embedding D ↪ ℂℙ³.
    have : CompactSpace FermatCarrier := compactSpace_fermat
    exact continuous_subtype_val.isClosedEmbedding Subtype.val_injective
  · -- Homogeneous defining equation ∑ X_i³ = 0 in ℂℙ³.
    refine ⟨{∑ k : Fin 4, (MvPolynomial.X k : MvPolynomial (Fin 4) ℂ) ^ 3}, ?_, ?_⟩
    · intro F hF
      rw [Set.mem_singleton_iff.mp hF]
      refine ⟨3, ?_⟩
      rw [Fin.sum_univ_four]
      exact ((((MvPolynomial.isHomogeneous_X ℂ (0 : Fin 4)).pow 3).add
        ((MvPolynomial.isHomogeneous_X ℂ (1 : Fin 4)).pow 3)).add
        ((MvPolynomial.isHomogeneous_X ℂ (2 : Fin 4)).pow 3)).add
        ((MvPolynomial.isHomogeneous_X ℂ (3 : Fin 4)).pow 3)
    · ext p
      change (∃ q : FermatCarrier, q.1 = p) ↔ _
      simp only [Subtype.exists, exists_prop, exists_eq_right, Set.mem_ofPred_eq,
        Set.mem_singleton_iff, forall_eq, map_sum, map_pow, MvPolynomial.eval_X]; rfl
  · -- Injective algebraic differential at every x ∈ U_i with φ x ∈ U_k.
    intro x i k hxi hxk
    have hQk : MvPolynomial.eval (fermatToAff i x) (ratioPoly i k) ≠ 0 := by
      rw [eval_ratioPoly i k hxi]
      intro h0
      have := cprojRatio_mul i k i hxi hxk
      rw [h0, zero_mul, cprojRatio_self i hxi] at this; exact zero_ne_one this
    let dφ : ChartTangent fermatVariety i x →ₗ[ℂ] (Fin 4 → ℂ) :=
      LinearMap.pi fun m =>
        (ratDiff (ratioPoly i m) (ratioPoly i k) (fermatToAff i x)).comp (Submodule.subtype _)
    refine ⟨dφ, ?_, fun m => ⟨ratioPoly i m, ratioPoly i k, hQk,
      fun y ⟨hyk, hyi⟩ _ => cprojRatio_eq_eval_ratioPoly i k m hyi hyk, fun _ => rfl⟩⟩
    intro v₁ v₂ heq
    apply Subtype.ext
    have hv : dφ (v₁ - v₂) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr heq
    set v : CAff 3 := (v₁ - v₂).1
    have hsub : v₁.1 - v₂.1 = 0 → v₁.1 = v₂.1 := sub_eq_zero.mp
    apply hsub
    have hm_zero : ∀ m : Fin 4,
        MvPolynomial.eval (fermatToAff i x) (ratioPoly i k) *
          polyDiff (ratioPoly i m) (fermatToAff i x) v -
        MvPolynomial.eval (fermatToAff i x) (ratioPoly i m) *
          polyDiff (ratioPoly i k) (fermatToAff i x) v = 0 := by
      intro m
      have hm := congrFun hv m
      change (MvPolynomial.eval (fermatToAff i x) (ratioPoly i k) ^ 2)⁻¹ * _ = 0 at hm
      exact (mul_eq_zero.mp hm).resolve_left (inv_ne_zero (pow_ne_zero 2 hQk))
    have hpd_one : polyDiff (ratioPoly i i) (fermatToAff i x) v = 0 := by
      have hri : ratioPoly i i = 1 := dif_pos rfl
      simp [hri, polyDiff]
    have hpd_k : polyDiff (ratioPoly i k) (fermatToAff i x) v = 0 := by
      have hi := hm_zero i
      rw [hpd_one, mul_zero, zero_sub, neg_eq_zero, eval_ratioPoly i i hxi,
        cprojRatio_self i hxi, one_mul] at hi
      exact hi
    ext (a : Fin 3)
    have ha := hm_zero (i.succAbove a)
    rw [hpd_k, mul_zero, sub_zero] at ha
    have hval := (mul_eq_zero.mp ha).resolve_left hQk
    have hra : ratioPoly i (i.succAbove a) = MvPolynomial.X a := by
      unfold ratioPoly
      have hne : i.succAbove a ≠ i := Fin.succAbove_ne i a
      rw [dif_neg hne]
      have hspec := Classical.choose_spec (Fin.exists_succAbove_eq hne)
      exact congrArg MvPolynomial.X (Fin.succAbove_right_injective hspec)
    rw [hra] at hval
    change (∑ c : Fin 3,
      MvPolynomial.eval (fermatToAff i x) (MvPolynomial.pderiv c (MvPolynomial.X a)) * v c) = 0
      at hval
    have hterm : ∀ c : Fin 3,
        MvPolynomial.eval (fermatToAff i x) (MvPolynomial.pderiv c (MvPolynomial.X a)) * v c =
        if a = c then v c else 0 := fun c => by
      rw [MvPolynomial.pderiv_X]; simp [Pi.single_apply]
    simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hval
    exact hval

/-- Denominator-free Poincaré residue 2-form `(-1)^{i+1} det ![w, v₀, v₁]` on chart `i` of `D`. -/
noncomputable def fermatChartForm (i : Fin 4) (w : CAff 3) :
    (CAff 3) [⋀^Fin 2]→ₗ[ℂ] ℂ :=
  ((-1 : ℂ) ^ (i.val + 1)) • (
    w 0 • coordAltForm ![1, 2] +
    w 1 • coordAltForm ![2, 0] +
    w 2 • coordAltForm ![0, 1])

lemma fermatChartForm_apply (i : Fin 4) (w v₀ v₁ : CAff 3) :
    fermatChartForm i w ![v₀, v₁] =
      (-1 : ℂ) ^ (i.val + 1) * (
        w 0 * (v₀ 1 * v₁ 2 - v₀ 2 * v₁ 1) +
        w 1 * (v₀ 2 * v₁ 0 - v₀ 0 * v₁ 2) +
        w 2 * (v₀ 0 * v₁ 1 - v₀ 1 * v₁ 0)) := by
  have hd : ∀ (a b : Fin 3),
      (coordAltForm ![a, b] : (CAff 3) [⋀^Fin 2]→ₗ[ℂ] ℂ) ![v₀, v₁] =
        v₀ a * v₁ b - v₀ b * v₁ a := fun a b => by
    let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun r c => (![v₀, v₁] r) (![a, b] c)
    change M.det = _
    rw [Matrix.det_fin_two]; rfl
  simp only [fermatChartForm, AlternatingMap.smul_apply, AlternatingMap.add_apply,
    smul_eq_mul, hd]

lemma det4_expand (M : Matrix (Fin 4) (Fin 4) ℂ) :
    M.det = ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin 4, M (σ i) i :=
  Matrix.det_apply M

lemma det4_explicit (r0 r1 r2 r3 : Fin 4 → ℂ) :
    Matrix.det ![r0, r1, r2, r3] =
      r0 0 * Matrix.det ![fun j : Fin 3 => r1 j.succ, fun j => r2 j.succ, fun j => r3 j.succ] -
      r0 1 * Matrix.det ![fun j : Fin 3 => r1 ((1 : Fin 4).succAbove j),
        fun j => r2 ((1 : Fin 4).succAbove j), fun j => r3 ((1 : Fin 4).succAbove j)] +
      r0 2 * Matrix.det ![fun j : Fin 3 => r1 ((2 : Fin 4).succAbove j),
        fun j => r2 ((2 : Fin 4).succAbove j), fun j => r3 ((2 : Fin 4).succAbove j)] -
      r0 3 * Matrix.det ![fun j : Fin 3 => r1 ((3 : Fin 4).succAbove j),
        fun j => r2 ((3 : Fin 4).succAbove j), fun j => r3 ((3 : Fin 4).succAbove j)] := by
  let M : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of ![r0, r1, r2, r3]
  change M.det = _
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have hsub : ∀ k : Fin 4,
      (M.submatrix Fin.succ k.succAbove).det =
        Matrix.det ![fun j : Fin 3 => r1 (k.succAbove j), fun j => r2 (k.succAbove j),
          fun j => r3 (k.succAbove j)] := fun k =>
    congrArg Matrix.det (by ext a b; fin_cases a <;> rfl)
  rw [hsub 0, hsub 1, hsub 2, hsub 3, Fin.succAbove_zero]
  have h0 : M 0 = r0 := rfl
  simp only [h0, Fin.val_zero, pow_zero, Fin.val_one, pow_one, Fin.val_two,
    show (3 : Fin 4).val = 3 from rfl]
  ring

lemma fermatChartForm_eq_det4 (i : Fin 4) (w v₀ v₁ : CAff 3) :
    fermatChartForm i w ![v₀, v₁] =
      - Matrix.det ![Pi.single i (1 : ℂ), i.insertNth 1 w, i.insertNth 0 v₀, i.insertNth 0 v₁] :=
          by
  rw [fermatChartForm_apply i w v₀ v₁]
  have hd3 : ∀ a b c : Fin 3 → ℂ, Matrix.det ![a, b, c] =
      a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) +
      a 2 * (b 0 * c 1 - b 1 * c 0) := fun a b c => by
    change (Matrix.of ![a, b, c]).det = _
    rw [Matrix.det_fin_three]; simp; ring
  have hins : ∀ (k : Fin 4) (c : ℂ) (u : CAff 3),
      (k.insertNth c u : Fin 4 → ℂ) =
        if k = 0 then ![c, u 0, u 1, u 2]
        else if k = 1 then ![u 0, c, u 1, u 2]
        else if k = 2 then ![u 0, u 1, c, u 2]
        else ![u 0, u 1, u 2, c] := fun k c u => by
    ext m; fin_cases k <;> fin_cases m <;> rfl
  have hps : ∀ (k m : Fin 4), (Pi.single k (1 : ℂ) : Fin 4 → ℂ) m = if m = k then 1 else 0 :=
    fun k m => Pi.single_apply k (1 : ℂ) m
  fin_cases i <;>
    (rw [det4_explicit]; simp only [hd3, hins, hps, Fin.succAbove];
     dsimp [Fin.lt_def]; ring)

lemma ratDiff_eval_eq {n : ℕ} (P Q : MvPolynomial (Fin n) ℂ) (z v : CAff n)
    (hQ : MvPolynomial.eval z Q ≠ 0) :
    ratDiff P Q z v =
      (fderiv ℂ (fun y => MvPolynomial.eval y P / MvPolynomial.eval y Q) z) v := by
  have hpoly : ∀ R : MvPolynomial (Fin n) ℂ,
      HasFDerivAt (fun y : CAff n => MvPolynomial.eval y R)
        (∑ a : Fin n, MvPolynomial.eval z (MvPolynomial.pderiv a R) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) a) z := by
    intro R
    induction R using MvPolynomial.induction_on with
    | C c =>
      have hc : HasFDerivAt (fun _ : CAff n => c) (0 : CAff n →L[ℂ] ℂ) z :=
        hasFDerivAt_const c z
      have hf : (fun y : CAff n => MvPolynomial.eval y (MvPolynomial.C c)) = fun _ => c :=
        funext fun _ => MvPolynomial.eval_C c
      have hl : (∑ a : Fin n, MvPolynomial.eval z (MvPolynomial.pderiv a (MvPolynomial.C c)) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) a) = 0 := by
        ext u; simp
      rw [hf, hl]; exact hc
    | add p q hp hq =>
      have h1 := hp.fun_add hq
      have hf : (fun y : CAff n => MvPolynomial.eval y (p + q)) =
          fun y => MvPolynomial.eval y p + MvPolynomial.eval y q :=
        funext fun _ => map_add _ _ _
      have hl : (∑ a : Fin n, MvPolynomial.eval z (MvPolynomial.pderiv a (p + q)) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) a) =
          (∑ a : Fin n, MvPolynomial.eval z (MvPolynomial.pderiv a p) •
            ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) a) +
          (∑ a : Fin n, MvPolynomial.eval z (MvPolynomial.pderiv a q) •
            ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) a) := by
        ext u; simp [add_mul, Finset.sum_add_distrib]
      rw [hf, hl]; exact h1
    | mul_X p b hp =>
      have hmul := hp.fun_mul
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) b).hasFDerivAt (x := z))
      have hf : (fun y : CAff n => MvPolynomial.eval y (p * MvPolynomial.X b)) =
          fun y => MvPolynomial.eval y p * y b :=
        funext fun y => by simp [map_mul]
      have hl : (∑ a : Fin n,
          MvPolynomial.eval z (MvPolynomial.pderiv a (p * MvPolynomial.X b)) •
            ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) a) =
          MvPolynomial.eval z p •
            ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) b +
          z b • (∑ a : Fin n, MvPolynomial.eval z (MvPolynomial.pderiv a p) •
            ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) a) := by
        ext u
        simp only [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, map_add, map_mul,
          MvPolynomial.eval_X, sum_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
          add_mul, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_eq_single b
            (fun a _ hab => by rw [Pi.single_eq_of_ne (Ne.symm hab)]; simp)
            (fun hb => absurd (Finset.mem_univ b) hb)]
          simp [mul_comm]
        · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
      rw [hf, hl]; exact hmul
  have hinv : HasFDerivAt (fun y : CAff n => (MvPolynomial.eval y Q)⁻¹)
      ((-(MvPolynomial.eval z Q ^ 2)⁻¹) •
        (∑ a : Fin n, MvPolynomial.eval z (MvPolynomial.pderiv a Q) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) a)) z := by
    exact (hasDerivAt_inv hQ).comp_hasFDerivAt z (hpoly Q)
  have hdiv := (hpoly P).fun_mul hinv
  have hfeq : (fun y : CAff n => MvPolynomial.eval y P / MvPolynomial.eval y Q) =
      fun y => MvPolynomial.eval y P * (MvPolynomial.eval y Q)⁻¹ :=
    funext fun _ => div_eq_mul_inv _ _
  rw [hfeq, hdiv.fderiv]
  simp only [ratDiff, polyDiff, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.sum_apply, LinearMap.proj_apply, add_apply, smul_apply, sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  field_simp [hQ]; ring

/-- Canonical bundle theorem for the Fermat cubic surface: `ω_D ≅ 𝒪_D(-1)`. -/
lemma det4_single_row0 (k : Fin 4) (r1 r2 r3 : Fin 4 → ℂ) :
    Matrix.det ![Pi.single k (1 : ℂ), r1, r2, r3] =
      (-1 : ℂ) ^ (k : ℕ) *
        (r1 (k.succAbove 0) * (r2 (k.succAbove 1) * r3 (k.succAbove 2) -
           r2 (k.succAbove 2) * r3 (k.succAbove 1)) -
         r1 (k.succAbove 1) * (r2 (k.succAbove 0) * r3 (k.succAbove 2) -
           r2 (k.succAbove 2) * r3 (k.succAbove 0)) +
         r1 (k.succAbove 2) * (r2 (k.succAbove 0) * r3 (k.succAbove 1) -
           r2 (k.succAbove 1) * r3 (k.succAbove 0))) := by
  have hp : ∀ m : Fin 4, (Pi.single k (1 : ℂ) : Fin 4 → ℂ) m = if m = k then 1 else 0 :=
    fun m => Pi.single_apply k 1 m
  have hd3 : ∀ a b c : Fin 3 → ℂ, Matrix.det ![a, b, c] =
      a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) +
      a 2 * (b 0 * c 1 - b 1 * c 0) := fun a b c => by
    refine (Matrix.det_fin_three (Matrix.of ![a, b, c])).trans ?_
    dsimp; ring
  rw [det4_explicit]
  rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
  · simp only [hp, ↓reduceIte, Fin.reduceEq, one_mul, zero_mul, sub_zero, add_zero, hd3]
    change r1 1 * (r2 2 * r3 3 - r2 3 * r3 2) - r1 2 * (r2 1 * r3 3 - r2 3 * r3 1) +
      r1 3 * (r2 1 * r3 2 - r2 2 * r3 1) = (-1 : ℂ) ^ 0 *
      (r1 1 * (r2 2 * r3 3 - r2 3 * r3 2) - r1 2 * (r2 1 * r3 3 - r2 3 * r3 1) +
       r1 3 * (r2 1 * r3 2 - r2 2 * r3 1)); ring
  · simp only [hp, ↓reduceIte, Fin.reduceEq, one_mul, zero_mul, sub_zero, zero_sub, add_zero, hd3]
    change -(r1 0 * (r2 2 * r3 3 - r2 3 * r3 2) - r1 2 * (r2 0 * r3 3 - r2 3 * r3 0) +
      r1 3 * (r2 0 * r3 2 - r2 2 * r3 0)) = (-1 : ℂ) ^ 1 *
      (r1 0 * (r2 2 * r3 3 - r2 3 * r3 2) - r1 2 * (r2 0 * r3 3 - r2 3 * r3 0) +
       r1 3 * (r2 0 * r3 2 - r2 2 * r3 0)); ring
  · simp only [hp, ↓reduceIte, Fin.reduceEq, one_mul, zero_mul, sub_zero, zero_add, hd3]
    change r1 0 * (r2 1 * r3 3 - r2 3 * r3 1) - r1 1 * (r2 0 * r3 3 - r2 3 * r3 0) +
      r1 3 * (r2 0 * r3 1 - r2 1 * r3 0) = (-1 : ℂ) ^ 2 *
      (r1 0 * (r2 1 * r3 3 - r2 3 * r3 1) - r1 1 * (r2 0 * r3 3 - r2 3 * r3 0) +
       r1 3 * (r2 0 * r3 1 - r2 1 * r3 0)); ring
  · simp only [hp, ↓reduceIte, Fin.reduceEq, one_mul, zero_mul, sub_zero, add_zero, zero_sub, hd3]
    change -(r1 0 * (r2 1 * r3 2 - r2 2 * r3 1) - r1 1 * (r2 0 * r3 2 - r2 2 * r3 0) +
      r1 2 * (r2 0 * r3 1 - r2 1 * r3 0)) = (-1 : ℂ) ^ 3 *
      (r1 0 * (r2 1 * r3 2 - r2 2 * r3 1) - r1 1 * (r2 0 * r3 2 - r2 2 * r3 0) +
       r1 2 * (r2 0 * r3 1 - r2 1 * r3 0)); ring

lemma det4_fermat_transition (i j : Fin 4) (b : Fin 3) (hjb : i.succAbove b = j)
    (w u0 u1 : CAff 3) (hwb : w b ≠ 0)
    (hfw : 1 + (w 0 ^ 3 + w 1 ^ 3 + w 2 ^ 3) = 0)
    (htu0 : w 0 ^ 2 * u0 0 + w 1 ^ 2 * u0 1 + w 2 ^ 2 * u0 2 = 0)
    (htu1 : w 0 ^ 2 * u1 0 + w 1 ^ 2 * u1 1 + w 2 ^ 2 * u1 2 = 0) :
    Matrix.det ![Pi.single j (1 : ℂ), (w b)⁻¹ • i.insertNth 1 w,
        (w b)⁻¹ • i.insertNth 0 u0 - (u0 b / w b ^ 2) • i.insertNth 1 w,
        (w b)⁻¹ • i.insertNth 0 u1 - (u1 b / w b ^ 2) • i.insertNth 1 w] =
      (w b)⁻¹ * Matrix.det ![Pi.single i (1 : ℂ), i.insertNth 1 w,
        i.insertNth 0 u0, i.insertNth 0 u1] := by
  subst hjb
  rw [det4_single_row0, det4_single_row0]
  have hw_s : ∀ c, i.insertNth (α := fun _ : Fin 4 => ℂ) 1 w (i.succAbove c) = w c :=
    Fin.insertNth_apply_succAbove (α := fun _ : Fin 4 => ℂ) i 1 w
  have hu0_s : ∀ c, i.insertNth (α := fun _ : Fin 4 => ℂ) 0 u0 (i.succAbove c) = u0 c :=
    Fin.insertNth_apply_succAbove (α := fun _ : Fin 4 => ℂ) i 0 u0
  have hu1_s : ∀ c, i.insertNth (α := fun _ : Fin 4 => ℂ) 0 u1 (i.succAbove c) = u1 c :=
    Fin.insertNth_apply_succAbove (α := fun _ : Fin 4 => ℂ) i 0 u1
  have hw_i : i.insertNth (α := fun _ : Fin 4 => ℂ) 1 w i = 1 :=
    Fin.insertNth_apply_same (α := fun _ : Fin 4 => ℂ) i 1 w
  have hu0_i : i.insertNth (α := fun _ : Fin 4 => ℂ) 0 u0 i = 0 :=
    Fin.insertNth_apply_same (α := fun _ : Fin 4 => ℂ) i 0 u0
  have hu1_i : i.insertNth (α := fun _ : Fin 4 => ℂ) 0 u1 i = 0 :=
    Fin.insertNth_apply_same (α := fun _ : Fin 4 => ℂ) i 0 u1
  simp only [hw_s, hu0_s, hu1_s, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  let lhs3 (c1 c2 : Fin 3) (sgn : ℂ) : Prop :=
    (-1 : ℂ) ^ ((i.succAbove b : Fin 4) : ℕ) *
      (((w b)⁻¹ * i.insertNth (α := fun _ : Fin 4 => ℂ) 1 w ((i.succAbove b).succAbove 0)) *
         (((w b)⁻¹ * i.insertNth (α := fun _ : Fin 4 => ℂ) 0 u0 ((i.succAbove b).succAbove 1) -
           u0 b / w b ^ 2 *
             i.insertNth (α := fun _ : Fin 4 => ℂ) 1 w ((i.succAbove b).succAbove 1)) *
          ((w b)⁻¹ * i.insertNth (α := fun _ : Fin 4 => ℂ) 0 u1 ((i.succAbove b).succAbove 2) -
           u1 b / w b ^ 2 *
             i.insertNth (α := fun _ : Fin 4 => ℂ) 1 w ((i.succAbove b).succAbove 2)) -
          ((w b)⁻¹ * i.insertNth (α := fun _ : Fin 4 => ℂ) 0 u0 ((i.succAbove b).succAbove 2) -
           u0 b / w b ^ 2 *
             i.insertNth (α := fun _ : Fin 4 => ℂ) 1 w ((i.succAbove b).succAbove 2)) *
          ((w b)⁻¹ * i.insertNth (α := fun _ : Fin 4 => ℂ) 0 u1 ((i.succAbove b).succAbove 1) -
           u1 b / w b ^ 2 *
             i.insertNth (α := fun _ : Fin 4 => ℂ) 1 w ((i.succAbove b).succAbove 1))) -
       ((w b)⁻¹ * i.insertNth (α := fun _ : Fin 4 => ℂ) 1 w ((i.succAbove b).succAbove 1)) *
         (((w b)⁻¹ * i.insertNth (α := fun _ : Fin 4 => ℂ) 0 u0 ((i.succAbove b).succAbove 0) -
           u0 b / w b ^ 2 *
             i.insertNth (α := fun _ : Fin 4 => ℂ) 1 w ((i.succAbove b).succAbove 0)) *
          ((w b)⁻¹ * i.insertNth (α := fun _ : Fin 4 => ℂ) 0 u1 ((i.succAbove b).succAbove 2) -
           u1 b / w b ^ 2 *
             i.insertNth (α := fun _ : Fin 4 => ℂ) 1 w ((i.succAbove b).succAbove 2)) -
          ((w b)⁻¹ * i.insertNth (α := fun _ : Fin 4 => ℂ) 0 u0 ((i.succAbove b).succAbove 2) -
           u0 b / w b ^ 2 *
             i.insertNth (α := fun _ : Fin 4 => ℂ) 1 w ((i.succAbove b).succAbove 2)) *
          ((w b)⁻¹ * i.insertNth (α := fun _ : Fin 4 => ℂ) 0 u1 ((i.succAbove b).succAbove 0) -
           u1 b / w b ^ 2 *
             i.insertNth (α := fun _ : Fin 4 => ℂ) 1 w ((i.succAbove b).succAbove 0))) +
       ((w b)⁻¹ * i.insertNth (α := fun _ : Fin 4 => ℂ) 1 w ((i.succAbove b).succAbove 2)) *
         (((w b)⁻¹ * i.insertNth (α := fun _ : Fin 4 => ℂ) 0 u0 ((i.succAbove b).succAbove 0) -
           u0 b / w b ^ 2 *
             i.insertNth (α := fun _ : Fin 4 => ℂ) 1 w ((i.succAbove b).succAbove 0)) *
          ((w b)⁻¹ * i.insertNth (α := fun _ : Fin 4 => ℂ) 0 u1 ((i.succAbove b).succAbove 1) -
           u1 b / w b ^ 2 *
             i.insertNth (α := fun _ : Fin 4 => ℂ) 1 w ((i.succAbove b).succAbove 1)) -
          ((w b)⁻¹ * i.insertNth (α := fun _ : Fin 4 => ℂ) 0 u0 ((i.succAbove b).succAbove 1) -
           u0 b / w b ^ 2 *
             i.insertNth (α := fun _ : Fin 4 => ℂ) 1 w ((i.succAbove b).succAbove 1)) *
          ((w b)⁻¹ * i.insertNth (α := fun _ : Fin 4 => ℂ) 0 u1 ((i.succAbove b).succAbove 0) -
           u1 b / w b ^ 2 *
             i.insertNth (α := fun _ : Fin 4 => ℂ) 1 w ((i.succAbove b).succAbove 0)))) =
    sgn * (-1 : ℂ) ^ (i : ℕ) * (w b ^ 3)⁻¹ * (u0 c1 * u1 c2 - u0 c2 * u1 c1)
  have hlhs : (b = 0 → lhs3 1 2 (-1)) ∧ (b = 1 → lhs3 0 2 1) ∧ (b = 2 → lhs3 0 1 (-1)) := by
    have step : ∀ (c1 c2 : Fin 3) (sgn : ℂ),
        (((i.succAbove b).succAbove 0 = i ∧ (i.succAbove b).succAbove 1 = i.succAbove c1 ∧
          (i.succAbove b).succAbove 2 = i.succAbove c2 ∧
          (-1 : ℂ) ^ ((i.succAbove b : Fin 4) : ℕ) = sgn * (-1 : ℂ) ^ (i : ℕ)) ∨
         ((i.succAbove b).succAbove 0 = i.succAbove c1 ∧ (i.succAbove b).succAbove 1 = i ∧
          (i.succAbove b).succAbove 2 = i.succAbove c2 ∧
          (-1 : ℂ) ^ ((i.succAbove b : Fin 4) : ℕ) = -sgn * (-1 : ℂ) ^ (i : ℕ)) ∨
         ((i.succAbove b).succAbove 0 = i.succAbove c1 ∧
          (i.succAbove b).succAbove 1 = i.succAbove c2 ∧ (i.succAbove b).succAbove 2 = i ∧
          (-1 : ℂ) ^ ((i.succAbove b : Fin 4) : ℕ) = sgn * (-1 : ℂ) ^ (i : ℕ))) →
        lhs3 c1 c2 sgn := by
      rintro c1 c2 sgn (⟨e0, e1, e2, es⟩ | ⟨e0, e1, e2, es⟩ | ⟨e0, e1, e2, es⟩) <;>
        (dsimp only [lhs3]; rw [e0, e1, e2, es, hw_i, hu0_i, hu1_i,
           hw_s c1, hu0_s c1, hu1_s c1, hw_s c2, hu0_s c2, hu1_s c2];
         field_simp [hwb]; ring)
    refine ⟨fun hb => step 1 2 (-1) ?_, fun hb => step 0 2 1 ?_, fun hb => step 0 1 (-1) ?_⟩
    · subst hb; rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with
        rfl | rfl | rfl | rfl
      · exact Or.inl ⟨rfl, rfl, rfl, by change (-1 : ℂ) ^ 1 = -1 * (-1) ^ 0; norm_num⟩
      · exact Or.inl ⟨rfl, rfl, rfl, by change (-1 : ℂ) ^ 0 = -1 * (-1) ^ 1; norm_num⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, by change (-1 : ℂ) ^ 0 = -(-1) * (-1) ^ 2; norm_num⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl, rfl, by change (-1 : ℂ) ^ 0 = -1 * (-1) ^ 3; norm_num⟩)
    · subst hb; rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with
        rfl | rfl | rfl | rfl
      · exact Or.inl ⟨rfl, rfl, rfl, by change (-1 : ℂ) ^ 2 = 1 * (-1) ^ 0; norm_num⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, by change (-1 : ℂ) ^ 2 = -1 * (-1) ^ 1; norm_num⟩)
      · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, by change (-1 : ℂ) ^ 1 = -1 * (-1) ^ 2; norm_num⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl, rfl, by change (-1 : ℂ) ^ 1 = 1 * (-1) ^ 3; norm_num⟩)
    · subst hb; rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with
        rfl | rfl | rfl | rfl
      · exact Or.inl ⟨rfl, rfl, rfl, by change (-1 : ℂ) ^ 3 = -1 * (-1) ^ 0; norm_num⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, by change (-1 : ℂ) ^ 3 = -(-1) * (-1) ^ 1; norm_num⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl, rfl, by change (-1 : ℂ) ^ 3 = -1 * (-1) ^ 2; norm_num⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl, rfl, by change (-1 : ℂ) ^ 2 = -1 * (-1) ^ 3; norm_num⟩)
  rcases hlhs with ⟨h0, h1, h2⟩
  rcases (by fin_cases b <;> simp : b = 0 ∨ b = 1 ∨ b = 2) with rfl | rfl | rfl
  · refine (h0 rfl).trans ?_
    have hw3 : w 0 ^ 3 * (w 0 ^ 3)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 3 hwb)
    have hw1 : w 0 * (w 0)⁻¹ = 1 := mul_inv_cancel₀ hwb
    apply mul_left_cancel₀ (pow_ne_zero 3 hwb)
    linear_combination (-1 : ℂ) ^ (i : ℕ) * (
      -(u0 1 * u1 2 - u0 2 * u1 1) * hw3 -
      w 0 ^ 2 * (w 0 * (u0 1 * u1 2 - u0 2 * u1 1) - w 1 * (u0 0 * u1 2 - u0 2 * u1 0) +
        w 2 * (u0 0 * u1 1 - u0 1 * u1 0)) * hw1 -
      (u0 1 * u1 2 - u0 2 * u1 1) * hfw +
      (w 1 * u1 2 - w 2 * u1 1) * htu0 - (w 1 * u0 2 - w 2 * u0 1) * htu1)
  · refine (h1 rfl).trans ?_
    have hw3 : w 1 ^ 3 * (w 1 ^ 3)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 3 hwb)
    have hw1 : w 1 * (w 1)⁻¹ = 1 := mul_inv_cancel₀ hwb
    apply mul_left_cancel₀ (pow_ne_zero 3 hwb)
    linear_combination (-1 : ℂ) ^ (i : ℕ) * (
      (u0 0 * u1 2 - u0 2 * u1 0) * hw3 -
      w 1 ^ 2 * (w 0 * (u0 1 * u1 2 - u0 2 * u1 1) - w 1 * (u0 0 * u1 2 - u0 2 * u1 0) +
        w 2 * (u0 0 * u1 1 - u0 1 * u1 0)) * hw1 +
      (u0 0 * u1 2 - u0 2 * u1 0) * hfw -
      (w 0 * u1 2 - w 2 * u1 0) * htu0 + (w 0 * u0 2 - w 2 * u0 0) * htu1)
  · refine (h2 rfl).trans ?_
    have hw3 : w 2 ^ 3 * (w 2 ^ 3)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 3 hwb)
    have hw1 : w 2 * (w 2)⁻¹ = 1 := mul_inv_cancel₀ hwb
    apply mul_left_cancel₀ (pow_ne_zero 3 hwb)
    linear_combination (-1 : ℂ) ^ (i : ℕ) * (
      -(u0 0 * u1 1 - u0 1 * u1 0) * hw3 -
      w 2 ^ 2 * (w 0 * (u0 1 * u1 2 - u0 2 * u1 1) - w 1 * (u0 0 * u1 2 - u0 2 * u1 0) +
        w 2 * (u0 0 * u1 1 - u0 1 * u1 0)) * hw1 -
      (u0 0 * u1 1 - u0 1 * u1 0) * hfw +
      (w 0 * u1 1 - w 1 * u1 0) * htu0 - (w 0 * u0 1 - w 1 * u0 0) * htu1)

lemma isCanonicalBundle_fermat : IsCanonicalBundle fermatVariety fermatOm1 := by
  let ω : ∀ (_ : Fin 4) (i : fermatVariety.Idx) (x : fermatVariety.Carrier),
      (ChartTangent fermatVariety i x) [⋀^Fin 2]→ₗ[ℂ] ℂ := fun a i x =>
    (cprojRatio a i x.1) •
      (fermatChartForm i (fermatToAff i x)).compLinearMap
        (ChartTangent fermatVariety i x).subtype
  refine ⟨ω, ?_, ?_, ?_, ?_⟩
  · -- (1) Nowhere vanishing on U_a ∩ U_i.
    intro a (i : Fin 4) x ⟨hxa, hxi⟩ h0
    have hrat_ne : cprojRatio a i x.1 ≠ 0 := by
      intro hr
      have := cprojRatio_mul a i a hxa hxi
      rw [hr, zero_mul, cprojRatio_self a hxa] at this; exact zero_ne_one this
    set w := fermatToAff i x
    have hw0 : 1 + w 0 ^ 3 + w 1 ^ 3 + w 2 ^ 3 = 0 := by
      have : MvPolynomial.eval w fermatAffPoly = 0 := (fermatVariety.mapsTo i hxi).1 (0 : Fin 1)
      rw [eval_fermatAffPoly, Fin.sum_univ_three] at this
      linear_combination this
    have hmemT : ∀ v : CAff 3, 3 * w 0 ^ 2 * v 0 + 3 * w 1 ^ 2 * v 1 + 3 * w 2 ^ 2 * v 2 = 0 →
        v ∈ ChartTangent fermatVariety i x := by
      intro v hv
      ext k; fin_cases k
      change polyDiff fermatAffPoly w v = 0
      rw [polyDiff_fermatAffPoly, Fin.sum_univ_three]; exact hv
    -- Check that at least one of w 0, w 1, w 2 is nonzero, giving a pair v₀, v₁ with ω ≠ 0.
    have hex_pair : ∃ v₀ v₁ : ChartTangent fermatVariety i x,
        fermatChartForm i w ![v₀.1, v₁.1] ≠ 0 := by
      have hsign : (-1 : ℂ) ^ (i.val + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      by_cases h0w : w 0 ≠ 0
      · let v₀ : ChartTangent fermatVariety i x :=
          ⟨![-(w 1 ^ 2 / w 0 ^ 2), 1, 0], hmemT _ (by simp; field_simp [h0w]; ring)⟩
        let v₁ : ChartTangent fermatVariety i x :=
          ⟨![-(w 2 ^ 2 / w 0 ^ 2), 0, 1], hmemT _ (by simp; field_simp [h0w]; ring)⟩
        refine ⟨v₀, v₁, ?_⟩
        rw [fermatChartForm_apply i w v₀.1 v₁.1]
        refine mul_ne_zero hsign ?_
        let u0 : CAff 3 := v₀.1; let u1 : CAff 3 := v₁.1
        have hval : w 0 * (u0 1 * u1 2 - u0 2 * u1 1) +
            w 1 * (u0 2 * u1 0 - u0 0 * u1 2) +
            w 2 * (u0 0 * u1 1 - u0 1 * u1 0) = -(w 0 ^ 2)⁻¹ := by
          change w 0 * (1 * 1 - 0 * 0) +
              w 1 * (0 * -(w 2 ^ 2 / w 0 ^ 2) - -(w 1 ^ 2 / w 0 ^ 2) * 1) +
            w 2 * (-(w 1 ^ 2 / w 0 ^ 2) * 0 - 1 * -(w 2 ^ 2 / w 0 ^ 2)) = -(w 0 ^ 2)⁻¹
          field_simp [h0w]; linear_combination hw0
        rw [hval]; exact neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 h0w))
      · push Not at h0w
        by_cases h1w : w 1 ≠ 0
        · let v₀ : ChartTangent fermatVariety i x :=
            ⟨![0, -(w 2 ^ 2 / w 1 ^ 2), 1], hmemT _ (by simp; field_simp [h1w]; ring)⟩
          let v₁ : ChartTangent fermatVariety i x :=
            ⟨![1, 0, 0], hmemT _ (by simp [h0w])⟩
          refine ⟨v₀, v₁, ?_⟩
          rw [fermatChartForm_apply i w v₀.1 v₁.1]
          refine mul_ne_zero hsign ?_
          let u0 : CAff 3 := v₀.1; let u1 : CAff 3 := v₁.1
          have hval : w 0 * (u0 1 * u1 2 - u0 2 * u1 1) +
              w 1 * (u0 2 * u1 0 - u0 0 * u1 2) +
              w 2 * (u0 0 * u1 1 - u0 1 * u1 0) = -(w 1 ^ 2)⁻¹ := by
            change w 0 * (-(w 2 ^ 2 / w 1 ^ 2) * 0 - 1 * 0) +
              w 1 * (1 * 1 - 0 * 0) + w 2 * (0 * 0 - -(w 2 ^ 2 / w 1 ^ 2) * 1) = -(w 1 ^ 2)⁻¹
            rw [h0w]; field_simp [h1w]
            linear_combination hw0 - (by rw [h0w]; ring : w 0 ^ 3 = 0)
          rw [hval]; exact neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 h1w))
        · push Not at h1w
          have h2w : w 2 ≠ 0 := fun h2 => by simp [h0w, h1w, h2] at hw0
          let v₀ : ChartTangent fermatVariety i x :=
            ⟨![1, 0, 0], hmemT _ (by simp [h0w])⟩
          let v₁ : ChartTangent fermatVariety i x :=
            ⟨![0, 1, 0], hmemT _ (by simp [h1w])⟩
          refine ⟨v₀, v₁, ?_⟩
          rw [fermatChartForm_apply i w v₀.1 v₁.1]
          refine mul_ne_zero hsign ?_
          simp [v₀, v₁, h0w, h1w, h2w]
    obtain ⟨v₀, v₁, hne⟩ := hex_pair
    have happ0 : cprojRatio a i x.1 * fermatChartForm i w (fun r => (![v₀, v₁] r).1) = 0 :=
      congrArg (fun η => η ![v₀, v₁]) h0
    have hfe : (fun r : Fin 2 => (![v₀, v₁] r).1) = ![v₀.1, v₁.1] := by ext r; fin_cases r <;> rfl
    rw [hfe] at happ0
    exact mul_ne_zero hrat_ne hne happ0
  · -- (2) Rational regularity on U_a ∩ U_i.
    intro a (i : Fin 4) x ⟨hxa, hxi⟩
    let Q : MvPolynomial (Fin 3) ℂ := ratioPoly i a
    have hQ : MvPolynomial.eval (fermatToAff i x) Q ≠ 0 := by
      rw [eval_ratioPoly i a hxi]
      intro hr
      have := cprojRatio_mul i a i hxi hxa
      rw [hr, zero_mul, cprojRatio_self i hxi] at this; exact zero_ne_one this
    let sgn : MvPolynomial (Fin 3) ℂ := MvPolynomial.C ((-1 : ℂ) ^ (i.val + 1))
    let P : (Fin 2 → Fin 3) → MvPolynomial (Fin 3) ℂ := fun I =>
      if I = ![1, 2] then sgn * MvPolynomial.X 0
      else if I = ![2, 0] then sgn * MvPolynomial.X 1
      else if I = ![0, 1] then sgn * MvPolynomial.X 2
      else 0
    refine ⟨Q, P, hQ, fun y ⟨hya, hyi⟩ _ v => ?_⟩
    have hmul : MvPolynomial.eval (fermatToAff i y) Q * cprojRatio a i y.1 = 1 := by
      rw [eval_ratioPoly i a hyi, cprojRatio_mul i a i hyi hya, cprojRatio_self i hyi]
    change MvPolynomial.eval (fermatToAff i y) Q *
        (cprojRatio a i y.1 * fermatChartForm i (fermatToAff i y) (fun r => (v r).1)) = _
    rw [← mul_assoc, hmul, one_mul]
    have h12_20 : (![1, 2] : Fin 2 → Fin 3) ≠ ![2, 0] := fun h => by
      have := congrArg Fin.val (congrFun h 0); norm_num at this
    have h12_01 : (![1, 2] : Fin 2 → Fin 3) ≠ ![0, 1] := fun h => by
      have := congrArg Fin.val (congrFun h 0); norm_num at this
    have h20_01 : (![2, 0] : Fin 2 → Fin 3) ≠ ![0, 1] := fun h => by
      have := congrArg Fin.val (congrFun h 0); norm_num at this
    have hsum : (∑ I : Fin 2 → Fin 3, MvPolynomial.eval (fermatToAff i y) (P I) *
        coordAltForm I (fun r => (v r).1)) =
        ∑ I ∈ ({![1, 2], ![2, 0], ![0, 1]} : Finset (Fin 2 → Fin 3)),
          MvPolynomial.eval (fermatToAff i y) (P I) * coordAltForm I (fun r => (v r).1) := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun I _ hI => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hI
      simp [P, hI.1, hI.2.1, hI.2.2]
    symm; refine hsum.trans ?_
    rw [Finset.sum_insert (by simp [h12_20, h12_01]),
      Finset.sum_insert (by simp [h20_01]), Finset.sum_singleton]
    simp only [P, sgn, ↓reduceIte, if_neg h12_20.symm, if_neg h12_01.symm, if_neg h20_01.symm,
      map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    let vr : Fin 2 → CAff 3 := fun r => (v r).1
    change _ = (-1 : ℂ) ^ (i.val + 1) *
      (fermatToAff i y 0 * (coordAltForm (![1, 2] : Fin 2 → Fin 3)) vr +
       fermatToAff i y 1 * (coordAltForm (![2, 0] : Fin 2 → Fin 3)) vr +
       fermatToAff i y 2 * (coordAltForm (![0, 1] : Fin 2 → Fin 3)) vr)
    ring
  · -- (3) Chart-independence across U_i ∩ U_j via 4×4 determinant identity!
    intro a (i : Fin 4) (j : Fin 4) x ⟨hxa, hxi, hxj⟩ dτ hdτ v
    by_cases hij : i = j
    · subst hij
      have hdτ_id : ∀ u : ChartTangent fermatVariety i x, dτ u = u := by
        intro u; apply Subtype.ext; ext c
        obtain ⟨P, Q, hQ, hPQ, hval⟩ := hdτ c
        change Fin 3 at c
        change MvPolynomial (Fin 3) ℂ at P Q
        change MvPolynomial.eval (fermatToAff i x) Q ≠ 0 at hQ
        refine (hval u).trans ?_
        -- On an open neighborhood along a smooth curve in V(fermatAffPoly), P/Q = z_c!
        have heq_on : ∀ w : CAff 3, 1 + ∑ b : Fin 3, w b ^ 3 = 0 →
            MvPolynomial.eval w Q ≠ 0 →
            MvPolynomial.eval w P / MvPolynomial.eval w Q = w c := by
          intro w hw hQw
          let q := fermatFromAff i w hw
          have hqi := fermatFromAff_mem i w hw
          have htw : fermatToAff i q = w := fermatToAff_fromAff i w hw
          have hQw' : MvPolynomial.eval (fermatVariety.toAff i q) Q ≠ 0 := by
            change MvPolynomial.eval (fermatToAff i q) Q ≠ 0; rwa [htw]
          have hrel : fermatToAff i q c * MvPolynomial.eval (fermatToAff i q) Q =
              MvPolynomial.eval (fermatToAff i q) P := hPQ q hqi hqi hQw'
          rw [htw] at hrel
          exact (div_eq_iff hQw).mpr hrel.symm
        -- P - X_c * Q vanishes on V(fermatAffPoly) (multiply by Q), so fermatAffPoly ∣ P - X_c *
        -- Q!
        have hdvd : fermatAffPoly ∣ P - MvPolynomial.X c * Q := by
          refine fermatAffPoly_dvd_of_vanish fun w hw => ?_
          have hmul : ∀ w' : CAff 3, 1 + ∑ b : Fin 3, w' b ^ 3 = 0 →
              MvPolynomial.eval w' ((P - MvPolynomial.X c * Q) * Q) = 0 := by
            intro w' hw'
            rw [MvPolynomial.eval_mul]
            by_cases hQw' : MvPolynomial.eval w' Q = 0
            · rw [hQw', mul_zero]
            · have h := (div_eq_iff hQw').mp (heq_on w' hw' hQw')
              rw [map_sub, MvPolynomial.eval_mul, MvPolynomial.eval_X, h, sub_self, zero_mul]
          have hprime := UniqueFactorizationMonoid.irreducible_iff_prime.mp
            irreducible_fermatAffPoly
          rcases hprime.dvd_or_dvd (fermatAffPoly_dvd_of_vanish hmul) with ⟨R, hR⟩ | ⟨R, hR⟩
          · have hRw := congrArg (MvPolynomial.eval w) hR
            rw [MvPolynomial.eval_mul, eval_fermatAffPoly, hw, zero_mul] at hRw
            exact hRw
          · exfalso; refine hQ ?_
            have hx0 : MvPolynomial.eval (fermatToAff i x) fermatAffPoly = 0 :=
              (fermatVariety.mapsTo i hxi).1 (0 : Fin 1)
            have hRx := congrArg (MvPolynomial.eval (fermatToAff i x)) hR
            rw [MvPolynomial.eval_mul, hx0, zero_mul] at hRx
            exact hRx
        rcases hdvd with ⟨R, hR⟩
        have hPeq : P = MvPolynomial.X c * Q + fermatAffPoly * R :=
          eq_add_of_sub_eq' hR

        have huT : polyDiff fermatAffPoly (fermatToAff i x) u.1 = 0 :=
          congrFun u.2 (0 : Fin 1)
        have hf0 : MvPolynomial.eval (fermatToAff i x) fermatAffPoly = 0 :=
          (fermatVariety.mapsTo i hxi).1 (0 : Fin 1)
        have hpd_app : ∀ A : MvPolynomial (Fin 3) ℂ,
            polyDiff A (fermatToAff i x) u.1 =
              ∑ b : Fin 3, MvPolynomial.eval (fermatToAff i x) (MvPolynomial.pderiv b A) *
                (u.1 : CAff 3) b := fun _ => rfl
        have hpd_mul : ∀ A B : MvPolynomial (Fin 3) ℂ,
            polyDiff (A * B) (fermatToAff i x) u.1 =
              MvPolynomial.eval (fermatToAff i x) A * polyDiff B (fermatToAff i x) u.1 +
              MvPolynomial.eval (fermatToAff i x) B * polyDiff A (fermatToAff i x) u.1 := by
          intro A B
          simp only [hpd_app, Derivation.leibniz, map_add, smul_eq_mul,
            MvPolynomial.eval_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          · exact Finset.sum_congr rfl fun _ _ => by ring
          · exact Finset.sum_congr rfl fun _ _ => by ring
        have hpd_X : polyDiff (MvPolynomial.X c) (fermatToAff i x) (u.1 : CAff 3) =
            (u.1 : CAff 3) c := by
          rw [hpd_app, Finset.sum_eq_single c
            (fun b _ hbc => by rw [MvPolynomial.pderiv_X, Pi.single_eq_of_ne (Ne.symm hbc)]; simp)
            (fun hc => absurd (Finset.mem_univ c) hc)]
          rw [MvPolynomial.pderiv_X, Pi.single_eq_same]; simp
        change (MvPolynomial.eval (fermatToAff i x) Q ^ 2)⁻¹ *
          (MvPolynomial.eval (fermatToAff i x) Q * polyDiff P (fermatToAff i x) u.1 -
           MvPolynomial.eval (fermatToAff i x) P * polyDiff Q (fermatToAff i x) u.1) = u.1 c
        rw [hPeq, map_add, MvPolynomial.eval_mul, MvPolynomial.eval_mul, hf0, zero_mul,
          add_zero, MvPolynomial.eval_X]
        have hpd_add : polyDiff (MvPolynomial.X c * Q + fermatAffPoly * R)
            (fermatToAff i x) u.1 =
            polyDiff (MvPolynomial.X c * Q) (fermatToAff i x) u.1 +
            polyDiff (fermatAffPoly * R) (fermatToAff i x) u.1 := by
          simp only [hpd_app, map_add, add_mul, Finset.sum_add_distrib]
        rw [hpd_add, hpd_mul (MvPolynomial.X c) Q, hpd_mul fermatAffPoly R, hf0, huT, hpd_X]
        have hq2 : MvPolynomial.eval (fermatToAff i x) Q ^ 2 ≠ 0 := pow_ne_zero 2 hQ
        rw [inv_mul_eq_iff_eq_mul₀ hq2, MvPolynomial.eval_X]; ring
      have hveq : dτ ∘ v = v := funext fun r => hdτ_id (v r)
      rw [hveq]
    · -- Case j ≠ i: j = i.succAbove b, exact algebraic formula for dτ u!
      obtain ⟨b, hjb⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
      set w := fermatToAff i x
      have hwb : w b ≠ 0 := by
        have : w b = cprojRatio i j x.1 := by simp [w, fermatToAff, hjb]
        rw [this]; intro hr
        have := cprojRatio_mul i j i hxi hxj
        rw [hr, zero_mul, cprojRatio_self i hxi] at this; exact zero_ne_one this
      have hpd_mul : ∀ (A B : MvPolynomial (Fin 3) ℂ) (u : CAff 3),
          polyDiff (A * B) w u =
            MvPolynomial.eval w A * polyDiff B w u +
            MvPolynomial.eval w B * polyDiff A w u := by
        intro A B u
        simp only [polyDiff, Derivation.leibniz, map_add, map_mul, smul_eq_mul,
          LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, add_mul,
          Finset.sum_add_distrib]
        simp only [Finset.mul_sum]; congr 1
        · exact Finset.sum_congr rfl fun _ _ => by ring
        · exact Finset.sum_congr rfl fun _ _ => by ring
      -- Prove dτ u agrees with ratDiff (ratioPoly i (j.succAbove c)) (X b) w u.1!
      have hdτ_eq : ∀ (u : ChartTangent fermatVariety i x),
          j.insertNth 0 (dτ u).1 =
            (w b)⁻¹ • i.insertNth 0 u.1 - (u.1 b / w b ^ 2) • i.insertNth 1 w := by
        intro u
        ext m
        by_cases hmj : m = j
        · subst hmj
          change (m.insertNth (0 : ℂ) (dτ u).1 : Fin 4 → ℂ) m =
            (w b)⁻¹ * (i.insertNth (0 : ℂ) u.1 : Fin 4 → ℂ) m -
            u.1 b / w b ^ 2 * (i.insertNth (1 : ℂ) w : Fin 4 → ℂ) m
          have hl0 : (m.insertNth (0 : ℂ) ((dτ u).1 : CAff 3) : Fin 4 → ℂ) m = 0 :=
            Fin.insertNth_apply_same (α := fun _ : Fin 4 => ℂ) m (0 : ℂ) (dτ u).1
          have hr1 : i.insertNth (α := fun _ : Fin 4 => ℂ) (0 : ℂ) u.1 (i.succAbove b) = u.1 b :=
            Fin.insertNth_apply_succAbove (α := fun _ : Fin 4 => ℂ) i (0 : ℂ) u.1 b
          have hr2 : i.insertNth (α := fun _ : Fin 4 => ℂ) (1 : ℂ) w (i.succAbove b) = w b :=
            Fin.insertNth_apply_succAbove (α := fun _ : Fin 4 => ℂ) i (1 : ℂ) w b
          rw [hl0, ← hjb, hr1, hr2]
          field_simp [hwb]; ring
        · obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq hmj
          have hlc : (j.insertNth (0 : ℂ) ((dτ u).1 : CAff 3) : Fin 4 → ℂ) (j.succAbove c) =
              (dτ u).1 c :=
            Fin.insertNth_apply_succAbove (α := fun _ : Fin 4 => ℂ) j (0 : ℂ) (dτ u).1 c
          change (j.insertNth (0 : ℂ) (dτ u).1 : Fin 4 → ℂ) (j.succAbove c) = _
          rw [hlc]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          obtain ⟨P, Q, hQ, hPQ, hval⟩ := hdτ c
          change MvPolynomial (Fin 3) ℂ at P Q
          change MvPolynomial.eval (fermatToAff i x) Q ≠ 0 at hQ
          refine (hval u).trans ?_
          -- On V(fermatAffPoly), P * X_b - ratioPoly i (j.succAbove c) * Q = 0!
          have hvan : ∀ w' : CAff 3, 1 + ∑ k : Fin 3, w' k ^ 3 = 0 →
              MvPolynomial.eval w'
                (P * MvPolynomial.X b - ratioPoly i (j.succAbove c) * Q) = 0 := by
            intro w' hw'
            have hvanQ : ∀ w'' : CAff 3, 1 + ∑ k : Fin 3, w'' k ^ 3 = 0 →
                MvPolynomial.eval w''
                  ((P * MvPolynomial.X b - ratioPoly i (j.succAbove c) * Q) *
                    (Q * MvPolynomial.X b)) = 0 := by
              intro w'' hw''
              rw [map_mul, map_mul, MvPolynomial.eval_X]
              by_cases hQw'' : MvPolynomial.eval w'' Q = 0
              · simp [hQw'']
              · by_cases hbw'' : w'' b = 0
                · simp [hbw'']
                · let q := fermatFromAff i w'' hw''
                  have hqi := fermatFromAff_mem i w'' hw''
                  have htw := fermatToAff_fromAff i w'' hw''
                  have hqj : q ∈ fermatDom j := by
                    rw [← hjb]; refine (mem_cprojChartOpen_mk _ _).mpr ?_
                    simpa using hbw''
                  have h1 := hPQ q hqi hqj (by
                    change MvPolynomial.eval (fermatToAff i q) Q ≠ 0; rwa [htw])
                  have h2 := cprojRatio_eq_eval_ratioPoly i j (j.succAbove c) hqi hqj
                  have hrj : MvPolynomial.eval (fermatToAff i q) (ratioPoly i j) = w'' b := by
                    rw [eval_ratioPoly i j hqi, ← hjb]; exact congrFun htw b
                  change fermatToAff j q c * MvPolynomial.eval (fermatToAff i q) Q =
                    MvPolynomial.eval (fermatToAff i q) P at h1
                  rw [htw] at h1
                  change fermatToAff j q c * _ = _ at h2
                  rw [hrj, htw] at h2
                  simp only [map_sub, map_mul, MvPolynomial.eval_X, ← h1, ← h2]
                  ring
            have hprime := UniqueFactorizationMonoid.irreducible_iff_prime.mp
              irreducible_fermatAffPoly
            have hx0 : 1 + ∑ k : Fin 3, w k ^ 3 = 0 := by
              rw [← eval_fermatAffPoly]; exact (fermatVariety.mapsTo i hxi).1 (0 : Fin 1)
            rcases hprime.dvd_or_dvd (fermatAffPoly_dvd_of_vanish hvanQ) with ⟨R, hR⟩ | hd2
            · rw [hR, map_mul, eval_fermatAffPoly, hw', zero_mul]
            · exfalso
              rcases hprime.dvd_or_dvd hd2 with ⟨R, hR⟩ | ⟨R, hR⟩
              · exact hQ (by rw [hR, map_mul, eval_fermatAffPoly, hx0, zero_mul])
              · exact hwb (by
                  have := congrArg (MvPolynomial.eval w) hR
                  rw [MvPolynomial.eval_X, map_mul, eval_fermatAffPoly, hx0, zero_mul] at this
                  exact this)
          obtain ⟨R, hR⟩ := fermatAffPoly_dvd_of_vanish hvan
          have huT : polyDiff fermatAffPoly w u.1 = 0 := congrFun u.2 (0 : Fin 1)
          have hf0 : MvPolynomial.eval w fermatAffPoly = 0 :=
              (fermatVariety.mapsTo i hxi).1 (0 : Fin 1)
          have hval0 := congrArg (MvPolynomial.eval w) hR
          rw [map_sub, MvPolynomial.eval_mul, MvPolynomial.eval_mul, MvPolynomial.eval_mul,
            MvPolynomial.eval_X, hf0, zero_mul, sub_eq_zero] at hval0
          have hdiff0 : polyDiff (P * MvPolynomial.X b) w (u.1 : CAff 3) -
              polyDiff (ratioPoly i (j.succAbove c) * Q) w (u.1 : CAff 3) =
              polyDiff (fermatAffPoly * R) w (u.1 : CAff 3) := by
            have hd := congrArg (fun S : MvPolynomial (Fin 3) ℂ =>
              ∑ m : Fin 3, MvPolynomial.eval w (MvPolynomial.pderiv m S) * (u.1 : CAff 3) m) hR
            simp only [map_sub, sub_mul, Finset.sum_sub_distrib] at hd
            exact hd
          change polyDiff (P * MvPolynomial.X b) w u.1 -
            polyDiff (ratioPoly i (j.succAbove c) * Q) w u.1 =
            polyDiff (fermatAffPoly * R) w u.1 at hdiff0
          rw [hpd_mul P (MvPolynomial.X b) (u.1 : CAff 3),
            hpd_mul (ratioPoly i (j.succAbove c)) Q (u.1 : CAff 3),
            hpd_mul fermatAffPoly R (u.1 : CAff 3), hf0, huT, zero_mul, mul_zero, add_zero,
            sub_eq_zero, MvPolynomial.eval_X] at hdiff0
          have hpd_Xall : ∀ (d : Fin 3),
              polyDiff (MvPolynomial.X d) w (u.1 : CAff 3) = (u.1 : CAff 3) d := fun d => by
            change (∑ m : Fin 3, MvPolynomial.eval w
              (MvPolynomial.pderiv m (MvPolynomial.X d)) * (u.1 : CAff 3) m) = _
            rw [Finset.sum_eq_single d
              (fun m _ hm => by rw [MvPolynomial.pderiv_X, Pi.single_eq_of_ne (Ne.symm hm)]; simp)
              (fun hd => absurd (Finset.mem_univ d) hd)]
            rw [MvPolynomial.pderiv_X, Pi.single_eq_same]; simp
          have hpd_Xb := hpd_Xall b
          rw [hpd_Xb] at hdiff0
          have hrat_eq : ratDiff P Q w (u.1 : CAff 3) =
              (w b * polyDiff (ratioPoly i (j.succAbove c)) w (u.1 : CAff 3) -
                MvPolynomial.eval w (ratioPoly i (j.succAbove c)) * (u.1 : CAff 3) b) /
                w b ^ 2 := by
            change (MvPolynomial.eval w Q ^ 2)⁻¹ *
              (MvPolynomial.eval w Q * polyDiff P w (u.1 : CAff 3) -
               MvPolynomial.eval w P * polyDiff Q w (u.1 : CAff 3)) = _
            have hnum : w b ^ 2 * (MvPolynomial.eval w Q * polyDiff P w (u.1 : CAff 3) -
                MvPolynomial.eval w P * polyDiff Q w (u.1 : CAff 3)) =
                MvPolynomial.eval w Q ^ 2 *
                  (w b * polyDiff (ratioPoly i (j.succAbove c)) w (u.1 : CAff 3) -
                    MvPolynomial.eval w (ratioPoly i (j.succAbove c)) * (u.1 : CAff 3) b) := by
              linear_combination
                w b * MvPolynomial.eval w Q * hdiff0 -
                (MvPolynomial.eval w Q * (u.1 : CAff 3) b +
                  w b * polyDiff Q w (u.1 : CAff 3)) * hval0
            have hq2 : MvPolynomial.eval w Q ^ 2 ≠ 0 := pow_ne_zero 2 hQ
            have hw2 : w b ^ 2 ≠ 0 := pow_ne_zero 2 hwb
            rw [inv_mul_eq_iff_eq_mul₀ hq2, mul_div_assoc', eq_div_iff hw2, mul_comm _ (w b ^ 2)]
            exact hnum
          change ratDiff P Q w (u.1 : CAff 3) = _
          rw [hrat_eq]
          by_cases hci : j.succAbove c = i
          · have hp1_0 : polyDiff (1 : MvPolynomial (Fin 3) ℂ) w (u.1 : CAff 3) = 0 := by
              change (∑ m : Fin 3, MvPolynomial.eval w
                (MvPolynomial.pderiv m (1 : MvPolynomial (Fin 3) ℂ)) * (u.1 : CAff 3) m) = 0
              simp [Derivation.map_one_eq_zero]
            have hs0 : i.insertNth (α := fun _ : Fin 4 => ℂ) 0 (u.1 : CAff 3) i = 0 :=
              Fin.insertNth_apply_same (α := fun _ : Fin 4 => ℂ) i 0 (u.1 : CAff 3)
            have hs1 : i.insertNth (α := fun _ : Fin 4 => ℂ) 1 w i = 1 :=
              Fin.insertNth_apply_same (α := fun _ : Fin 4 => ℂ) i 1 w
            rw [hci, show ratioPoly i i = 1 from dif_pos rfl, map_one, hp1_0, hs0, hs1]
            ring
          · obtain ⟨d, hd⟩ := Fin.exists_succAbove_eq hci
            have hrd : ratioPoly i (j.succAbove c) = MvPolynomial.X d := by
              unfold ratioPoly; rw [dif_neg hci]
              exact congrArg MvPolynomial.X
                (Fin.succAbove_right_injective
                  (Classical.choose_spec (Fin.exists_succAbove_eq hci) |>.trans hd.symm))
            have hs0 : i.insertNth (α := fun _ : Fin 4 => ℂ) 0 (u.1 : CAff 3) (i.succAbove d) =
                (u.1 : CAff 3) d :=
              Fin.insertNth_apply_succAbove (α := fun _ : Fin 4 => ℂ) i 0 (u.1 : CAff 3) d
            have hs1 : i.insertNth (α := fun _ : Fin 4 => ℂ) 1 w (i.succAbove d) = w d :=
              Fin.insertNth_apply_succAbove (α := fun _ : Fin 4 => ℂ) i 1 w d
            rw [hrd, MvPolynomial.eval_X, hpd_Xall d, ← hd, hs0, hs1]
            field_simp [hwb]
      have hwj : j.insertNth 1 (fermatToAff j x) = (w b)⁻¹ • i.insertNth 1 w := by
        ext m
        have hwb_eq : w b = cprojRatio i j x.1 := by simp [w, fermatToAff, hjb]
        by_cases hmj : m = j
        · subst hmj
          simp only [Fin.insertNth_apply_same, Pi.smul_apply, smul_eq_mul]
          rw [← hjb, Fin.insertNth_apply_succAbove, inv_mul_cancel₀ hwb]
        · obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq hmj
          simp only [Fin.insertNth_apply_succAbove, Pi.smul_apply, smul_eq_mul, fermatToAff]
          by_cases hci : j.succAbove c = i
          · rw [hci, Fin.insertNth_apply_same, mul_one, hwb_eq]
            have h := cprojRatio_mul j i j hxj hxi
            rw [cprojRatio_self j hxj] at h
            exact (inv_eq_of_mul_eq_one_left h).symm
          · obtain ⟨d, hd⟩ := Fin.exists_succAbove_eq hci
            rw [← hd, Fin.insertNth_apply_succAbove, hwb_eq]
            change cprojRatio j (i.succAbove d) x.1 = _
            have h := cprojRatio_mul i j (i.succAbove d) hxi hxj
            exact ((eq_inv_mul_iff_mul_eq₀ (hwb_eq ▸ hwb)).mpr h)
      -- Compare the two 4×4 determinants directly by ring!
      let v0 : ChartTangent fermatVariety i x := v (0 : Fin 2)
      let v1 : ChartTangent fermatVariety i x := v (1 : Fin 2)
      have hv_eq : (fun r : Fin 2 => (v r).1) = ![v0.1, v1.1] := by
        ext r; fin_cases r <;> rfl
      have hdv_eq : (fun r : Fin 2 => (dτ (v r)).1) = ![(dτ v0).1, (dτ v1).1] := by
        ext r; fin_cases r <;> rfl
      change cprojRatio a i x.1 * fermatChartForm i w (fun r => (v r).1) =
        cprojRatio a j x.1 * fermatChartForm j (fermatToAff j x) (fun r => (dτ (v r)).1)
      let u0 : CAff 3 := v0.1; let u1 : CAff 3 := v1.1
      let du0 : CAff 3 := (dτ v0).1; let du1 : CAff 3 := (dτ v1).1
      change cprojRatio a i x.1 * fermatChartForm i w (fun r => (v r).1) =
        cprojRatio a j x.1 * fermatChartForm j (fermatToAff j x) (fun r => (dτ (v r)).1)
      have hv_eq' : (fun r : Fin 2 => ((v r).1 : CAff 3)) = ![u0, u1] := hv_eq
      have hdv_eq' : (fun r : Fin 2 => ((dτ (v r)).1 : CAff 3)) = ![du0, du1] := hdv_eq
      rw [hv_eq', hdv_eq', fermatChartForm_eq_det4 i w u0 u1,
        fermatChartForm_eq_det4 j (fermatToAff j x) du0 du1, hwj,
        show j.insertNth (α := fun _ : Fin 4 => ℂ) 0 du0 = _ from hdτ_eq v0,
        show j.insertNth (α := fun _ : Fin 4 => ℂ) 0 du1 = _ from hdτ_eq v1]
      have hrat : cprojRatio a j x.1 = cprojRatio a i x.1 * w b := by
        have : w b = cprojRatio i j x.1 := by simp [w, fermatToAff, hjb]
        rw [this, cprojRatio_mul a i j hxa hxi]
      rw [hrat]
      have hdet_rel : Matrix.det ![Pi.single j (1 : ℂ), (w b)⁻¹ • i.insertNth 1 w,
            (w b)⁻¹ • i.insertNth 0 u0 - (u0 b / w b ^ 2) • i.insertNth 1 w,
            (w b)⁻¹ • i.insertNth 0 u1 - (u1 b / w b ^ 2) • i.insertNth 1 w] =
          (w b)⁻¹ * Matrix.det ![Pi.single i (1 : ℂ), i.insertNth 1 w,
            i.insertNth 0 u0, i.insertNth 0 u1] :=
        det4_fermat_transition i j b hjb w u0 u1 hwb
          (by
            have h0 : MvPolynomial.eval w fermatAffPoly = 0 :=
              (fermatVariety.mapsTo i hxi).1 (0 : Fin 1)
            rw [eval_fermatAffPoly, Fin.sum_univ_three] at h0
            linear_combination h0)
          (by
            have ht : polyDiff fermatAffPoly w u0 = 0 := congrFun v0.2 (0 : Fin 1)
            change (∑ m : Fin 3, MvPolynomial.eval w
              (MvPolynomial.pderiv m fermatAffPoly) * u0 m) = 0 at ht
            simp only [pderiv_fermatAffPoly, MvPolynomial.eval_mul, MvPolynomial.eval_C,
              MvPolynomial.eval_pow, MvPolynomial.eval_X, Fin.sum_univ_three] at ht
            linear_combination (1 / 3 : ℂ) * ht)
          (by
            have ht : polyDiff fermatAffPoly w u1 = 0 := congrFun v1.2 (0 : Fin 1)
            change (∑ m : Fin 3, MvPolynomial.eval w
              (MvPolynomial.pderiv m fermatAffPoly) * u1 m) = 0 at ht
            simp only [pderiv_fermatAffPoly, MvPolynomial.eval_mul, MvPolynomial.eval_C,
              MvPolynomial.eval_pow, MvPolynomial.eval_X, Fin.sum_univ_three] at ht
            linear_combination (1 / 3 : ℂ) * ht)
      rw [hdet_rel]; field_simp [hwb]
  · -- (4) Frame cocycle ω b i x = fermatOm1.trans a b x • ω a i x.
    intro a b i x ⟨⟨hxa, hxb⟩, hxi⟩
    ext v
    change cprojRatio b i x.1 * _ = cprojRatio b a x.1 * (cprojRatio a i x.1 * _)
    rw [← mul_assoc, cprojRatio_mul b a i hxb hxa]

/-- The Fermat cubic surface `D ⊂ ℂℙ³` is a smooth, irreducible Fano variety! -/
theorem isFano_fermatVariety : IsFano fermatVariety :=
  ⟨compactSpace_fermat, isIrreducible_fermatVariety,
    fermatOm1, isCanonicalBundle_fermat, isAntiAmple_fermatOm1⟩

/-! ### 3a. Smooth blow-up threefolds `X_b = Bl_0(Z_b)` (`b : Bool`), irreducibility, divisor,
and normal bundle `N_{D/X_b} ≅ 𝒪_D(-1)` -/

/-- Affine defining polynomial of `X_b` in each of its four charts `ℂ⁴` (`y 0 = s`,
`y a.succ = w a`): `1 + w₀³ + w₁³ + w₂³ + (if b then s w₀ w₁ w₂ else 0)`. -/
noncomputable def blowupAffPoly (b : Bool) : MvPolynomial (Fin 4) ℂ :=
  1 + (∑ a : Fin 3, MvPolynomial.X a.succ ^ 3) +
    if b then MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3 else 0

lemma eval_blowupAffPoly (b : Bool) (y : CAff 4) :
    MvPolynomial.eval y (blowupAffPoly b) =
      1 + (∑ a : Fin 3, y a.succ ^ 3) + if b then y 0 * y 1 * y 2 * y 3 else 0 := by
  cases b <;> simp [blowupAffPoly]

lemma prod_insertNth_one (i : Fin 4) (w : CAff 3) :
    ∏ k : Fin 4, (i.insertNth (1 : ℂ) w : Fin 4 → ℂ) k = w 0 * w 1 * w 2 := by
  fin_cases i <;> simp [Fin.prod_univ_three]

lemma singFun_smul_eq (b : Bool) (s : ℂ) (u : Fin 4 → ℂ) :
    singFun b (s • u) =
      s ^ 3 * (fermatHom u + if b then s * ∏ k : Fin 4, u k else 0) := by
  cases b
  · simpa [singFun, fermatHom] using fermatHom_smul s u
  · simp only [singFun, ↓reduceIte, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum,
      Fin.prod_univ_four]
    change s ^ 3 * fermatHom u + (s * u 0) * (s * u 1) * (s * u 2) * (s * u 3) =
      s ^ 3 * (fermatHom u + s * (u 0 * u 1 * u 2 * u 3))
    ring

/-- The strict transform `X_b = Bl_0(Z_b) ⊆ ℂ⁴ × ℂℙ³` of `Z_b = {singFun b = 0}`. -/
def BlowupSet (b : Bool) : Set (CAff 4 × CProj 3) :=
  {x | ∀ u : CProjCone 3, Quotient.mk (cprojSetoid 3) u = x.2 →
    ∃ s : ℂ, x.1 = s • u.1 ∧
      fermatHom u.1 + (if b then s * ∏ k : Fin 4, u.1 k else 0) = 0}

abbrev BlowupCarrier (b : Bool) : Type := BlowupSet b

lemma mem_blowupSet_mk (b : Bool) (z : CAff 4) (u : CProjCone 3) :
    (z, Quotient.mk (cprojSetoid 3) u) ∈ BlowupSet b ↔
      ∃ s : ℂ, z = s • u.1 ∧
        fermatHom u.1 + (if b then s * ∏ k : Fin 4, u.1 k else 0) = 0 := by
  constructor
  · intro h; exact h u rfl
  · rintro ⟨s, rfl, hfu⟩ v hv
    obtain ⟨c, hc, hvu⟩ := (cprojMk_eq_iff v u).mp hv
    refine ⟨s * c⁻¹, ?_, ?_⟩
    · ext k; simp [hvu, mul_assoc, inv_mul_cancel_left₀ hc]
    · have hprod : (∏ k : Fin 4, v.1 k) = c ^ 4 * ∏ k : Fin 4, u.1 k := by
        simp only [hvu, Pi.smul_apply, smul_eq_mul, Fin.prod_univ_four]; ring
      have hpv : (∏ k : Fin 4, (c • u.1) k) = c ^ 4 * ∏ k : Fin 4, u.1 k := by
          rw [← hvu]; exact hprod
      rw [hvu, fermatHom_smul, hpv]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hfu ⊢
        rw [hfu, mul_zero]
      · simp only [↓reduceIte] at hfu ⊢
        have h1 : c ^ 3 * fermatHom u.1 + s * c⁻¹ * (c ^ 4 * ∏ k, u.1 k) =
            c ^ 3 * (fermatHom u.1 + s * ∏ k, u.1 k) := by
          field_simp [hc]
        rw [h1, hfu, mul_zero]

lemma blowup_singFun_eq_zero {b : Bool} (x : BlowupCarrier b) : singFun b x.1.1 = 0 := by
  rcases x with ⟨⟨z, q⟩, hx⟩
  induction q using Quotient.inductionOn with
  | h u =>
    obtain ⟨s, rfl, hfu⟩ := (mem_blowupSet_mk b z u).mp hx
    rw [singFun_smul_eq, hfu, mul_zero]

lemma blowup_chart_iff (b : Bool) (i : Fin 4) {x : CAff 4 × CProj 3}
    (hxi : x.2 ∈ cprojChartOpen 3 i) :
    x ∈ BlowupSet b ↔
      (∀ a : Fin 3, x.1 (i.succAbove a) = x.1 i * cprojRatio i (i.succAbove a) x.2) ∧
      MvPolynomial.eval
        (Fin.cons (x.1 i) (fun a : Fin 3 => cprojRatio i (i.succAbove a) x.2))
        (blowupAffPoly b) = 0 := by
  rcases x with ⟨z, q⟩
  dsimp only at hxi ⊢
  let w : CAff 3 := fun a => cprojRatio i (i.succAbove a) q
  have hq : Quotient.mk (cprojSetoid 3) ⟨i.insertNth 1 w, insertNth_one_ne_zero i w⟩ = q := by
    induction q using Quotient.inductionOn with
    | h u =>
      have hui := (mem_cprojChartOpen_mk i u).mp hxi
      refine (cprojMk_eq_iff _ _).mpr ⟨(u.1 i)⁻¹, inv_ne_zero hui, ?_⟩
      ext k
      by_cases hki : k = i
      · subst hki; simp [inv_mul_cancel₀ hui]
      · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hki
        simp [w, cprojRatio_mk i (i.succAbove a) u hui, div_eq_inv_mul]
  rw [eval_blowupAffPoly]
  have hw_eq : ∀ a : Fin 3, cprojRatio i (i.succAbove a) q = w a := fun _ => rfl
  simp only [Fin.cons_zero, Fin.cons_succ, hw_eq]
  rw [← hq]
  refine (mem_blowupSet_mk b z ⟨i.insertNth 1 w, insertNth_one_ne_zero i w⟩).trans ?_
  simp only [fermatHom_insertNth, prod_insertNth_one]
  have hma : ∀ s : ℂ, s * (w 0 * w 1 * w 2) = s * w 0 * w 1 * w 2 := fun s => by ring
  constructor
  · rintro ⟨s, hzs, hfu⟩
    have hzi : z i = s := by
      have hi := congrFun hzs i
      change z i = s * (i.insertNth (1 : ℂ) w : Fin 4 → ℂ) i at hi
      simpa using hi
    refine ⟨fun a => ?_, ?_⟩
    · have ha := congrFun hzs (i.succAbove a)
      change z (i.succAbove a) = s * (i.insertNth (1 : ℂ) w : Fin 4 → ℂ) (i.succAbove a) at ha
      rw [Fin.insertNth_apply_succAbove, ← hzi] at ha; exact ha
    · change (1 + ∑ a : Fin 3, w a ^ 3) + (if b then z i * w 0 * w 1 * w 2 else 0) = 0
      rw [hzi, ← hma s]; exact hfu
  · rintro ⟨hza, hfu⟩
    refine ⟨z i, ?_, ?_⟩
    · ext k
      change z k = z i * (i.insertNth (1 : ℂ) w : Fin 4 → ℂ) k
      by_cases hki : k = i
      · subst hki; simp
      · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hki
        rw [Fin.insertNth_apply_succAbove]; exact hza a
    · change (1 + ∑ a : Fin 3, w a ^ 3) + (if b then z i * w 0 * w 1 * w 2 else 0) = 0 at hfu
      rwa [hma (z i)]

lemma isClosed_blowupSet (b : Bool) : IsClosed (BlowupSet b) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨u, hu⟩ := Quotient.exists_rep x.2
  obtain ⟨i, hui⟩ : ∃ i : Fin 4, u.1 i ≠ 0 := Function.ne_iff.mp u.2
  have hxi : x.2 ∈ cprojChartOpen 3 i := hu ▸ (mem_cprojChartOpen_mk i u).mpr hui
  let U : Set (CAff 4 × CProj 3) := {p | p.2 ∈ cprojChartOpen 3 i}
  have hU : IsOpen U := (isOpen_cprojChartOpen 3 i).preimage continuous_snd
  let g₁ (a : Fin 3) (p : CAff 4 × CProj 3) : ℂ :=
    p.1 (i.succAbove a) - p.1 i * cprojRatio i (i.succAbove a) p.2
  let g₂ (p : CAff 4 × CProj 3) : ℂ :=
    MvPolynomial.eval
      (Fin.cons (p.1 i) (fun a : Fin 3 => cprojRatio i (i.succAbove a) p.2))
      (blowupAffPoly b)
  have hcg₁ : ∀ a, ContinuousOn (g₁ a) U := fun a =>
    ((continuous_apply (i.succAbove a)).comp continuous_fst).continuousOn.sub
      (((continuous_apply i).comp continuous_fst).continuousOn.mul
        ((continuousOn_cprojRatio 3 i (i.succAbove a)).comp continuous_snd.continuousOn
          fun _ hp => hp))
  have hcg₂ : ContinuousOn g₂ U := by
    refine (MvPolynomial.continuous_eval (blowupAffPoly b)).comp_continuousOn ?_
    refine continuousOn_pi.mpr fun k => ?_
    refine Fin.cases ?_ (fun a => ?_) k
    · exact ((continuous_apply i).comp continuous_fst).continuousOn
    · exact (continuousOn_cprojRatio 3 i (i.succAbove a)).comp
        continuous_snd.continuousOn fun _ hp => hp
  let Z : Set (CAff 4 × CProj 3) :=
    {p ∈ U | (∃ a : Fin 3, g₁ a p ≠ 0) ∨ g₂ p ≠ 0}
  have hZopen : IsOpen Z := by
    have h1 : ∀ a, IsOpen {p ∈ U | g₁ a p ≠ 0} := fun a =>
      (hcg₁ a).isOpen_inter_preimage hU isOpen_ne
    have h2 : IsOpen {p ∈ U | g₂ p ≠ 0} :=
      hcg₂.isOpen_inter_preimage hU isOpen_ne
    have heq : Z = (⋃ a : Fin 3, {p ∈ U | g₁ a p ≠ 0}) ∪ {p ∈ U | g₂ p ≠ 0} := by
      ext p; constructor
      · rintro ⟨hpU, ⟨a, ha⟩ | h2⟩
        · exact Or.inl (Set.mem_iUnion.mpr ⟨a, hpU, ha⟩)
        · exact Or.inr ⟨hpU, h2⟩
      · rintro (h | ⟨hpU, h2⟩)
        · obtain ⟨a, hpU, ha⟩ := Set.mem_iUnion.mp h; exact ⟨hpU, Or.inl ⟨a, ha⟩⟩
        · exact ⟨hpU, Or.inr h2⟩
    rw [heq]; exact (isOpen_iUnion h1).union h2
  refine ⟨Z, fun p hp hpb => ?_, hZopen, ?_⟩
  · have hiff := ((blowup_chart_iff b i hp.1).mp hpb)
    rcases hp.2 with ⟨a, ha⟩ | h2
    · exact ha (sub_eq_zero.mpr (hiff.1 a))
    · exact h2 hiff.2
  · refine ⟨hxi, ?_⟩
    by_contra hnot; push Not at hnot
    exact hx ((blowup_chart_iff b i hxi).mpr
      ⟨fun a => sub_eq_zero.mp (hnot.1 a), hnot.2⟩)

def blowupDom (b : Bool) (i : Fin 4) : Set (BlowupCarrier b) :=
  {x | x.1.2 ∈ cprojChartOpen 3 i}

noncomputable def blowupToAff (b : Bool) (i : Fin 4) (x : BlowupCarrier b) : CAff 4 :=
  Fin.cons (x.1.1 i) (fun a : Fin 3 => cprojRatio i (i.succAbove a) x.1.2)

noncomputable def blowupRawFromAff (i : Fin 4) (y : CAff 4) : CAff 4 × CProj 3 :=
  (y 0 • i.insertNth 1 (Fin.tail y),
    Quotient.mk (cprojSetoid 3) ⟨i.insertNth 1 (Fin.tail y),
      insertNth_one_ne_zero i (Fin.tail y)⟩)

lemma continuous_blowupRawFromAff (i : Fin 4) : Continuous (blowupRawFromAff i) := by
  have htail : Continuous (fun y : CAff 4 => (i.insertNth (1 : ℂ) (Fin.tail y) : Fin 4 → ℂ)) := by
    refine continuous_pi fun k => ?_
    by_cases hki : k = i
    · subst hki; simpa using continuous_const
    · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hki
      simpa [Fin.tail] using continuous_apply a.succ
  refine Continuous.prodMk ((continuous_apply 0).smul htail) ?_
  exact continuous_quot_mk.comp (Continuous.subtype_mk htail _)

noncomputable def blowupFromAff (b : Bool) (i : Fin 4) (y : CAff 4)
    (hy : MvPolynomial.eval y (blowupAffPoly b) = 0) : BlowupCarrier b :=
  ⟨blowupRawFromAff i y, (mem_blowupSet_mk b _ _).mpr ⟨y 0, rfl, by
    rw [fermatHom_insertNth, prod_insertNth_one]
    rw [eval_blowupAffPoly] at hy
    rw [Fin.sum_univ_three] at hy ⊢
    have ht : ∀ a : Fin 3, Fin.tail y a = y a.succ := fun _ => rfl
    simp only [ht]
    have h1 : (Fin.succ 0 : Fin 4) = 1 := rfl
    have h2 : (Fin.succ 1 : Fin 4) = 2 := rfl
    have h3 : (Fin.succ 2 : Fin 4) = 3 := rfl
    rw [h1, h2, h3] at hy ⊢
    cases b <;> (simp only [↓reduceIte, Bool.false_eq_true] at hy ⊢; linear_combination hy)⟩⟩

lemma blowupFromAff_mem (b : Bool) (i : Fin 4) (y : CAff 4)
    (hy : MvPolynomial.eval y (blowupAffPoly b) = 0) :
    blowupFromAff b i y hy ∈ blowupDom b i :=
  (mem_cprojChartOpen_mk i _).mpr (by simp)

lemma blowupToAff_fromAff (b : Bool) (i : Fin 4) (y : CAff 4)
    (hy : MvPolynomial.eval y (blowupAffPoly b) = 0) :
    blowupToAff b i (blowupFromAff b i y hy) = y := by
  ext k
  refine Fin.cases ?_ (fun a => ?_) k
  · simp [blowupToAff, blowupFromAff, blowupRawFromAff]
  · simp only [blowupToAff, Fin.cons_succ, blowupFromAff, blowupRawFromAff]
    have hmk :=
        cprojRatio_mk i (i.succAbove a) ⟨i.insertNth 1 (Fin.tail y),
            insertNth_one_ne_zero i (Fin.tail y)⟩ (by simp)
    exact hmk.trans (by simp [Fin.tail])

lemma blowupRawFromAff_toAff (b : Bool) (i : Fin 4) {x : BlowupCarrier b}
    (hxi : x ∈ blowupDom b i) :
    blowupRawFromAff i (blowupToAff b i x) = x.1 := by
  have hiff := (blowup_chart_iff b i hxi).mp x.2
  have htail : Fin.tail (blowupToAff b i x) =
      fun a : Fin 3 => cprojRatio i (i.succAbove a) x.1.2 := rfl
  refine Prod.ext ?_ ?_
  · ext k
    simp only [blowupRawFromAff, blowupToAff, Fin.cons_zero, Pi.smul_apply, smul_eq_mul]
    by_cases hki : k = i
    · subst hki; simp
    · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hki
      simp [hiff.1 a]
  · simp only [blowupRawFromAff, htail]
    rcases x with ⟨⟨z, q⟩, hx⟩
    dsimp only at hxi ⊢
    induction q using Quotient.inductionOn with
    | h u =>
      have hui := (mem_cprojChartOpen_mk i u).mp hxi
      refine (cprojMk_eq_iff _ _).mpr ⟨(u.1 i)⁻¹, inv_ne_zero hui, ?_⟩
      ext k
      by_cases hki : k = i
      · subst hki; simp [inv_mul_cancel₀ hui]
      · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hki
        simp [cprojRatio_mk i (i.succAbove a) u hui, div_eq_inv_mul]

lemma pderiv_blowupAffPoly (b : Bool) (k : Fin 4) (y : CAff 4) :
    MvPolynomial.eval y (MvPolynomial.pderiv k (blowupAffPoly b)) =
      Fin.cases (if b then y 1 * y 2 * y 3 else 0)
        (fun a : Fin 3 => 3 * y a.succ ^ 2 +
          if b then y 0 * ∏ c ∈ Finset.univ.erase a, y c.succ else 0) k := by
  have hp3 : ∀ j : Fin 4,
      MvPolynomial.pderiv k (MvPolynomial.X j ^ 3 : MvPolynomial (Fin 4) ℂ) =
        3 * MvPolynomial.X j ^ 2 * MvPolynomial.pderiv k (MvPolynomial.X j) := fun j => by
    rw [show (MvPolynomial.X j : MvPolynomial (Fin 4) ℂ) ^ 3 =
      MvPolynomial.X j * (MvPolynomial.X j * MvPolynomial.X j) by ring,
      Derivation.leibniz, Derivation.leibniz]
    simp only [smul_eq_mul]; ring
  have hprod : MvPolynomial.pderiv k
      (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3 :
        MvPolynomial (Fin 4) ℂ) =
      MvPolynomial.pderiv k (MvPolynomial.X 0) * MvPolynomial.X 1 * MvPolynomial.X 2 *
        MvPolynomial.X 3 +
      MvPolynomial.X 0 * MvPolynomial.pderiv k (MvPolynomial.X 1) * MvPolynomial.X 2 *
        MvPolynomial.X 3 +
      MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.pderiv k (MvPolynomial.X 2) *
        MvPolynomial.X 3 +
      MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 *
        MvPolynomial.pderiv k (MvPolynomial.X 3) := by
    simp only [Derivation.leibniz, smul_eq_mul]; ring
  have he0 : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by ext c; fin_cases c <;> simp
  have he1 : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by ext c; fin_cases c <;> simp
  have he2 : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by ext c; fin_cases c <;> simp
  unfold blowupAffPoly
  rw [Fin.sum_univ_three]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, map_add, Derivation.map_one_eq_zero,
      zero_add, hp3, MvPolynomial.pderiv_X, Pi.single_apply, Fin.isValue]
    have h1 : (Fin.succ 0 : Fin 4) = 1 := rfl
    have h2 : (Fin.succ 1 : Fin 4) = 2 := rfl
    have h3 : (Fin.succ 2 : Fin 4) = 3 := rfl
    fin_cases k <;> simp [h1, h2, h3, map_ofNat] <;> rfl
  · have h1 : (Fin.succ 0 : Fin 4) = 1 := rfl
    have h2 : (Fin.succ 1 : Fin 4) = 2 := rfl
    have h3 : (Fin.succ 2 : Fin 4) = 3 := rfl
    simp only [↓reduceIte, map_add, Derivation.map_one_eq_zero, zero_add, hp3, hprod,
      MvPolynomial.pderiv_X, Pi.single_apply, h1, h2, h3, Fin.isValue]
    fin_cases k
    · simp
    · change _ = 3 * y 1 ^ 2 + y 0 * ∏ c ∈ Finset.univ.erase (0 : Fin 3), y c.succ
      rw [he0]; simp [map_ofNat]; ring
    · change _ = 3 * y 2 ^ 2 + y 0 * ∏ c ∈ Finset.univ.erase (1 : Fin 3), y c.succ
      rw [he1]; simp [map_ofNat]; ring
    · change _ = 3 * y 3 ^ 2 + y 0 * ∏ c ∈ Finset.univ.erase (2 : Fin 3), y c.succ
      rw [he2]; simp [map_ofNat]; ring

lemma exists_pderiv_blowupAffPoly_ne_zero (b : Bool) {y : CAff 4}
    (hy : MvPolynomial.eval y (blowupAffPoly b) = 0) :
    ∃ k : Fin 4, MvPolynomial.eval y (MvPolynomial.pderiv k (blowupAffPoly b)) ≠ 0 := by
  by_contra hall; push Not at hall
  have h0 := hall 0; have h1 := hall 1; have h2 := hall 2; have h3 := hall 3
  simp only [pderiv_blowupAffPoly, Fin.isValue] at h0 h1 h2 h3
  rw [eval_blowupAffPoly, Fin.sum_univ_three] at hy
  change 1 + (y 1 ^ 3 + y 2 ^ 3 + y 3 ^ 3) + _ = 0 at hy
  change (if b then y 1 * y 2 * y 3 else 0) = 0 at h0
  change 3 * y 1 ^ 2 + (if b then y 0 * ∏ c ∈ Finset.univ.erase (0 : Fin 3),
      y c.succ else 0) = 0 at h1
  change 3 * y 2 ^ 2 + (if b then y 0 * ∏ c ∈ Finset.univ.erase (1 : Fin 3),
      y c.succ else 0) = 0 at h2
  change 3 * y 3 ^ 2 + (if b then y 0 * ∏ c ∈ Finset.univ.erase (2 : Fin 3),
      y c.succ else 0) = 0 at h3
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h1 h2 h3 hy
    have : (3 : ℂ) = 0 := by
      linear_combination 3 * hy - y 1 * h1 - y 2 * h2 - y 3 * h3
    norm_num at this
  · simp only [↓reduceIte] at h0 h1 h2 h3 hy
    have he1 : (∏ c ∈ Finset.univ.erase (0 : Fin 3), y c.succ) = y 2 * y 3 := by
      rw [show (Finset.univ.erase (0 : Fin 3)) = {1, 2} by ext c; fin_cases c <;> simp]
      simp
    have he2 : (∏ c ∈ Finset.univ.erase (1 : Fin 3), y c.succ) = y 1 * y 3 := by
      rw [show (Finset.univ.erase (1 : Fin 3)) = {0, 2} by ext c; fin_cases c <;> simp]
      simp
    have he3 : (∏ c ∈ Finset.univ.erase (2 : Fin 3), y c.succ) = y 1 * y 2 := by
      rw [show (Finset.univ.erase (2 : Fin 3)) = {0, 1} by ext c; fin_cases c <;> simp]
      simp
    change y 1 * y 2 * y 3 = 0 at h0
    change 3 * y 1 ^ 2 + y 0 * ∏ c ∈ Finset.univ.erase (0 : Fin 3), y c.succ = 0 at h1
    change 3 * y 2 ^ 2 + y 0 * ∏ c ∈ Finset.univ.erase (1 : Fin 3), y c.succ = 0 at h2
    change 3 * y 3 ^ 2 + y 0 * ∏ c ∈ Finset.univ.erase (2 : Fin 3), y c.succ = 0 at h3
    rw [he1] at h1; rw [he2] at h2; rw [he3] at h3
    have : (3 : ℂ) = 0 := by
      linear_combination 3 * hy - y 1 * h1 - y 2 * h2 - y 3 * h3
    norm_num at this

/-- The smooth 3-dimensional complex algebraic variety `X_b = Bl_0(Z_b)` (`b : Bool`). -/
noncomputable def blowupVariety (b : Bool) : SmoothComplexVariety where
  Carrier := BlowupCarrier b
  top := inferInstance
  t2 := by have := t2Space_cproj 3; infer_instance
  dim := 3
  Idx := Fin 4
  finIdx := inferInstance
  amb _ := 4
  numEq _ := 1
  domain := blowupDom b
  isOpen_domain i :=
    (isOpen_cprojChartOpen 3 i).preimage (continuous_snd.comp continuous_subtype_val)
  cover x := by
    obtain ⟨u, hu⟩ := Quotient.exists_rep x.1.2
    obtain ⟨i, hui⟩ := Function.ne_iff.mp u.2
    exact ⟨i,
        show x.1.2 ∈ cprojChartOpen 3 i by rw [← hu]; exact (mem_cprojChartOpen_mk i u).mpr hui⟩
  eqs _ _ := blowupAffPoly b
  loc _ := 1
  toAff := blowupToAff b
  mapsTo i x hxi := ⟨fun _ => ((blowup_chart_iff b i hxi).mp x.2).2, by simp⟩
  surjOn i := fun y hy =>
    ⟨blowupFromAff b i y (hy.1 0), blowupFromAff_mem b i y (hy.1 0),
      blowupToAff_fromAff b i y (hy.1 0)⟩
  injOn i x₁ hx₁ x₂ hx₂ h12 := Subtype.ext <|
    (blowupRawFromAff_toAff b i hx₁).symm.trans
      ((congrArg (blowupRawFromAff i) h12).trans (blowupRawFromAff_toAff b i hx₂))
  continuousOn_toAff i := by
    refine continuousOn_pi.mpr fun k => Fin.cases ?_ (fun a => ?_) k
    · exact ((continuous_apply i).comp (continuous_fst.comp continuous_subtype_val)).continuousOn
    · exact (continuousOn_cprojRatio 3 i (i.succAbove a)).comp
          (continuous_snd.comp continuous_subtype_val).continuousOn fun _ hx => hx
  isOpenMap_toAff i U hU hUdom := by
    obtain ⟨U', hU', rfl⟩ := isOpen_induced_iff.mp hU
    refine ⟨blowupRawFromAff i ⁻¹' U', hU'.preimage (continuous_blowupRawFromAff i), ?_⟩
    ext y
    constructor
    · rintro ⟨x, hxU', rfl⟩
      have hxi : x ∈ blowupDom b i := hUdom hxU'
      refine ⟨?_, fun _ => ((blowup_chart_iff b i hxi).mp x.2).2, by simp⟩
      change blowupRawFromAff i (blowupToAff b i x) ∈ U'
      rwa [blowupRawFromAff_toAff b i hxi]
    · rintro ⟨hyU', hyeq, _⟩
      refine ⟨blowupFromAff b i y (hyeq 0), hyU', blowupToAff_fromAff b i y (hyeq 0)⟩
  jacobian_smooth i y hy := by
    obtain ⟨k, hk⟩ := exists_pderiv_blowupAffPoly_ne_zero b (hy.1 0)
    refine ⟨Finset.univ, by simp, fun c => ?_, Set.univ, isOpen_univ, Set.mem_univ y,
      fun _ _ hw j => hw ⟨j, Finset.mem_univ j⟩⟩
    refine ⟨Pi.single k (c ⟨0, Finset.mem_univ 0⟩ *
      (MvPolynomial.eval y (MvPolynomial.pderiv k (blowupAffPoly b)))⁻¹), ?_⟩
    ext ⟨j, _⟩
    fin_cases j
    simp only [polyDiff, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      smul_eq_mul, Pi.single_apply, Fin.isValue]
    rw [Finset.sum_eq_single k (fun m _ hmk => by rw [if_neg hmk, mul_zero])
      (fun h => absurd (Finset.mem_univ k) h), if_pos rfl]
    change MvPolynomial.eval y (MvPolynomial.pderiv k (blowupAffPoly b)) *
        (c ⟨0, Finset.mem_univ 0⟩ *
          (MvPolynomial.eval y (MvPolynomial.pderiv k (blowupAffPoly b)))⁻¹) =
      c ⟨0, Finset.mem_univ 0⟩
    field_simp [hk]
  transition_reg i j x hx c := by
    rcases hx with ⟨hxi, hxj⟩
    by_cases hij : j = i
    · subst hij
      exact ⟨MvPolynomial.X c, 1, by simp, fun y _ _ => by simp⟩
    · obtain ⟨a₀, rfl⟩ := Fin.exists_succAbove_eq hij
      have hwa₀ : blowupToAff b i x a₀.succ ≠ 0 := by
        intro h0
        have h := cprojRatio_mul i (i.succAbove a₀) i hxi hxj
        change blowupToAff b i x a₀.succ * _ = _ at h
        rw [h0, zero_mul, cprojRatio_self i hxi] at h
        exact zero_ne_one h
      refine Fin.cases ?_ (fun d => ?_) c
      · refine ⟨MvPolynomial.X 0 * MvPolynomial.X a₀.succ, 1, by simp,
          fun y ⟨hyi, _⟩ _ => ?_⟩
        simp only [map_one, mul_one, map_mul, MvPolynomial.eval_X, blowupToAff,
          Fin.cons_zero, Fin.cons_succ]
        exact ((blowup_chart_iff b i hyi).mp y.2).1 a₀
      · refine ⟨MvPolynomial.rename Fin.succ (ratioPoly i ((i.succAbove a₀).succAbove d)),
          MvPolynomial.X a₀.succ, by simpa using hwa₀, fun y ⟨hyi, hyj⟩ _ => ?_⟩
        simp only [MvPolynomial.eval_X, MvPolynomial.eval_rename, blowupToAff, Fin.cons_succ]
        have hmul := cprojRatio_mul i (i.succAbove a₀) ((i.succAbove a₀).succAbove d) hyi hyj
        rw [mul_comm] at hmul
        rw [hmul]
        have hev : MvPolynomial.eval
            (fun a : Fin 3 => cprojRatio i (i.succAbove a) y.1.2)
            (ratioPoly i ((i.succAbove a₀).succAbove d)) =
            cprojRatio i ((i.succAbove a₀).succAbove d) y.1.2 := by
          unfold ratioPoly
          split_ifs with h1
          · rw [h1, map_one, cprojRatio_self i hyi]
          · rw [MvPolynomial.eval_X]
            exact congrArg (fun m => cprojRatio i m y.1.2)
              (Classical.choose_spec (Fin.exists_succAbove_eq h1))
        exact hev.symm

/-! #### Irreducibility of `blowupVariety b` (`b = false` and `b = true`) -/

lemma exists_eval_ne_zero_mvPoly {n : ℕ} {P : MvPolynomial (Fin n) ℂ} (hP : P ≠ 0) :
    ∃ z : CAff n, MvPolynomial.eval z P ≠ 0 := by
  induction n with
  | zero =>
    refine ⟨0, ?_⟩
    intro h0
    apply hP
    rw [MvPolynomial.eq_C_of_isEmpty P] at h0 ⊢
    rw [MvPolynomial.eval_C] at h0
    rw [h0, map_zero]
  | succ m ih =>
    let e := MvPolynomial.finSuccEquiv ℂ m
    have heP : e P ≠ 0 := fun h => hP (e.injective (h.trans (map_zero e).symm))
    let k := (e P).natDegree
    have hck : (e P).coeff k ≠ 0 := by
      intro h0
      exact heP (Polynomial.leadingCoeff_eq_zero.mp h0)
    obtain ⟨w, hw⟩ := ih hck
    let q : Polynomial ℂ := Polynomial.map (MvPolynomial.eval w) (e P)
    have hq : q ≠ 0 := fun h0 => hw (by
      have := congrArg (fun r : Polynomial ℂ => r.coeff k) h0
      simpa [q] using this)
    have hfin : (q.roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
    obtain ⟨s, hs⟩ := hfin.exists_notMem
    refine ⟨Fin.cons s w, ?_⟩
    rw [MvPolynomial.eval_eq_eval_mv_eval']
    exact fun h0 => hs (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr h0))

lemma blowup_chart_zariski_inter_false {Q₁ Q₂ : MvPolynomial (Fin 4) ℂ}
    (h₁ : ∃ y₁ : CAff 4, MvPolynomial.eval y₁ (blowupAffPoly false) = 0 ∧
      MvPolynomial.eval y₁ Q₁ ≠ 0)
    (h₂ : ∃ y₂ : CAff 4, MvPolynomial.eval y₂ (blowupAffPoly false) = 0 ∧
      MvPolynomial.eval y₂ Q₂ ≠ 0) :
    ∃ y : CAff 4, MvPolynomial.eval y (blowupAffPoly false) = 0 ∧
      MvPolynomial.eval y Q₁ ≠ 0 ∧ MvPolynomial.eval y Q₂ ≠ 0 := by
  obtain ⟨y₁, hy₁, hQ₁⟩ := h₁
  obtain ⟨y₂, hy₂, hQ₂⟩ := h₂
  let e := MvPolynomial.finSuccEquiv ℂ 3
  have hex_coeff : ∀ (Q : MvPolynomial (Fin 4) ℂ) (y : CAff 4),
      MvPolynomial.eval y Q ≠ 0 →
      ∃ k : ℕ, MvPolynomial.eval (Fin.tail y) ((e Q).coeff k) ≠ 0 := by
    intro Q y hne
    by_contra hall; push Not at hall
    apply hne
    have hy_eq : y = Fin.cons (y 0) (Fin.tail y) := (Fin.cons_self_tail y).symm
    rw [hy_eq, MvPolynomial.eval_eq_eval_mv_eval']
    have hzero : Polynomial.map (MvPolynomial.eval (Fin.tail y)) (e Q) = 0 := by
      ext k; simp [e, hall k]
    rw [hzero, Polynomial.eval_zero]
  obtain ⟨k₁, hk₁⟩ := hex_coeff Q₁ y₁ hQ₁
  obtain ⟨k₂, hk₂⟩ := hex_coeff Q₂ y₂ hQ₂
  have hw₁ : 1 + ∑ a : Fin 3, Fin.tail y₁ a ^ 3 = 0 := by
    simpa [eval_blowupAffPoly, Fin.tail] using hy₁
  have hw₂ : 1 + ∑ a : Fin 3, Fin.tail y₂ a ^ 3 = 0 := by
    simpa [eval_blowupAffPoly, Fin.tail] using hy₂
  obtain ⟨w, hw, hc₁, hc₂⟩ :=
    fermat_chart_zariski_inter ⟨Fin.tail y₁, hw₁, hk₁⟩ ⟨Fin.tail y₂, hw₂, hk₂⟩
  let p₁ : Polynomial ℂ := Polynomial.map (MvPolynomial.eval w) (e Q₁)
  let p₂ : Polynomial ℂ := Polynomial.map (MvPolynomial.eval w) (e Q₂)
  have hp₁ : p₁ ≠ 0 := fun h0 => hc₁ (by simpa [p₁] using congrArg (fun r => r.coeff k₁) h0)
  have hp₂ : p₂ ≠ 0 := fun h0 => hc₂ (by simpa [p₂] using congrArg (fun r => r.coeff k₂) h0)
  have hp12 : p₁ * p₂ ≠ 0 := mul_ne_zero hp₁ hp₂
  obtain ⟨s, hs⟩ := ((p₁ * p₂).roots.toFinset : Set ℂ).toFinite.exists_notMem
  have hse : (p₁ * p₂).eval s ≠ 0 := fun h0 =>
    hs (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp12).mpr h0))
  rw [Polynomial.eval_mul] at hse
  refine ⟨Fin.cons s w, by simpa [eval_blowupAffPoly] using hw, ?_, ?_⟩
  · rw [MvPolynomial.eval_eq_eval_mv_eval']; exact left_ne_zero_of_mul hse
  · rw [MvPolynomial.eval_eq_eval_mv_eval']; exact right_ne_zero_of_mul hse

/-- Perturbation off `{y 1 * y 2 * y 3 = 0}` inside the smooth hypersurface
`V(blowupAffPoly true)`. -/
lemma blowup_true_perturb_torus {Q : MvPolynomial (Fin 4) ℂ} {y : CAff 4}
    (hy : MvPolynomial.eval y (blowupAffPoly true) = 0) (hQ : MvPolynomial.eval y Q ≠ 0) :
    ∃ w : CAff 3, w 0 * w 1 * w 2 ≠ 0 ∧
      MvPolynomial.eval
        (Fin.cons (-(1 + ∑ a : Fin 3, w a ^ 3) / (w 0 * w 1 * w 2)) w) Q ≠ 0 := by
  have hy_eq : 1 + (∑ a : Fin 3, y a.succ ^ 3) + y 0 * y 1 * y 2 * y 3 = 0 := by
    simpa [eval_blowupAffPoly] using hy
  suffices htor : ∃ z : CAff 4,
      1 + (∑ a : Fin 3, z a.succ ^ 3) + z 0 * z 1 * z 2 * z 3 = 0 ∧
      z 1 * z 2 * z 3 ≠ 0 ∧ MvPolynomial.eval z Q ≠ 0 by
    obtain ⟨z, hz, hprod, hzQ⟩ := htor
    refine ⟨Fin.tail z, hprod, ?_⟩
    have hz0 : z 0 = -(1 + ∑ a : Fin 3, Fin.tail z a ^ 3) / (z 1 * z 2 * z 3) := by
      rw [eq_div_iff hprod]
      have hft : ∑ a : Fin 3, Fin.tail z a ^ 3 = ∑ a : Fin 3, z a.succ ^ 3 := rfl
      rw [hft]; linear_combination hz
    have hcons : Fin.cons (-(1 + ∑ a : Fin 3, Fin.tail z a ^ 3) /
        (Fin.tail z 0 * Fin.tail z 1 * Fin.tail z 2)) (Fin.tail z) = z := by
      change Fin.cons (-(1 + ∑ a : Fin 3, Fin.tail z a ^ 3) / (z 1 * z 2 * z 3))
        (Fin.tail z) = z
      rw [← hz0, Fin.cons_self_tail]
    rwa [hcons]
  by_cases hprod : y 1 * y 2 * y 3 ≠ 0
  · exact ⟨y, hy_eq, hprod, hQ⟩
  · push Not at hprod
    have hsum0 : 1 + ∑ a : Fin 3, y a.succ ^ 3 = 0 := by
      have hmul : y 0 * y 1 * y 2 * y 3 = 0 := by
        calc y 0 * y 1 * y 2 * y 3 = y 0 * (y 1 * y 2 * y 3) := by ring
          _ = 0 := by rw [hprod, mul_zero]
      rw [hmul, add_zero] at hy_eq; exact hy_eq
    obtain ⟨a₀, ha₀⟩ : ∃ a : Fin 3, y a.succ ≠ 0 := by
      by_contra hall; push Not at hall
      simp [hall] at hsum0
    -- Use 1D holomorphic inverse function theorem on ζ ↦ F(t, ζ) around ζ₀ = y a₀.succ!
    let base (t : ℂ) (a : Fin 3) : ℂ := if y a.succ = 0 then t else y a.succ
    let vec (t ζ : ℂ) : CAff 4 :=
      Fin.cons (y 0) (Function.update (base t) a₀ ζ)
    have hvec0 : vec 0 (y a₀.succ) = y := by
      ext k; refine Fin.cases rfl (fun a => ?_) k
      simp only [vec, Fin.cons_succ, Function.update_apply, base]
      split_ifs with h1 h2
      · subst h1; rfl
      · exact h2.symm
      · rfl
    let Ψ : CAff 2 → CAff 2 := fun p =>
      ![p 0, MvPolynomial.eval (vec (p 0) (p 1)) (blowupAffPoly true)]
    let p₀ : CAff 2 := ![0, y a₀.succ]
    have hΨ0 : Ψ p₀ = 0 := by
      ext j; fin_cases j
      · simp [Ψ, p₀]
      · simp [Ψ, p₀, hvec0, hy]
    have hΨ_diff : Differentiable ℂ Ψ := by
      refine differentiable_pi.mpr fun j => ?_
      fin_cases j
      · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).differentiable
      · intro p
        have hv : Differentiable ℂ (fun q : CAff 2 => vec (q 0) (q 1)) := by
          refine differentiable_pi.mpr fun k => Fin.cases (differentiable_const _) (fun a => ?_) k
          simp only [vec, Fin.cons_succ, Function.update_apply, base]
          by_cases ha : a = a₀
          · simp only [ha, ↓reduceIte]
            exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).differentiable
          · simp only [ha, ↓reduceIte]
            split_ifs
            · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).differentiable
            · exact differentiable_const _
        exact (differentiable_mvPoly (blowupAffPoly true) _).comp p (hv p)
    have hΨ_cd : ContDiff ℂ 2 Ψ :=
      contDiffOn_univ.mp (contDiffOn_of_holomorphic isOpen_univ hΨ_diff.differentiableOn)
    -- Partial of Ψ 1 w.r.t. p 1 at p₀ is 3 * (y a₀.succ)^2 ≠ 0!
    have hd1 : HasDerivAt (fun ζ : ℂ => Ψ ![0, ζ] 1) (3 * y a₀.succ ^ 2) (y a₀.succ) := by
      have hfn : (fun ζ : ℂ => Ψ ![0, ζ] 1) =
          fun ζ => 1 + (ζ ^ 3 + ∑ a ∈ Finset.univ.erase a₀, base 0 a ^ 3) := by
        ext ζ
        simp only [Ψ, Matrix.cons_val_zero, Matrix.cons_val_one, eval_blowupAffPoly,
          vec, Fin.cons_zero, Fin.cons_succ]
        have hsum_split : (∑ a : Fin 3, Function.update (base 0) a₀ ζ a ^ 3) =
            ζ ^ 3 + ∑ a ∈ Finset.univ.erase a₀, base 0 a ^ 3 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀), Function.update_self]
          congr 1
          exact Finset.sum_congr rfl fun a ha => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase ha)]
        have hprod_zero : y 0 * Function.update (base 0) a₀ ζ 0 *
            Function.update (base 0) a₀ ζ 1 * Function.update (base 0) a₀ ζ 2 = 0 := by
          obtain ⟨c, hc0⟩ : ∃ c : Fin 3, y c.succ = 0 := by
            rcases mul_eq_zero.mp hprod with h12 | h3
            · rcases mul_eq_zero.mp h12 with h1 | h2
              · exact ⟨0, h1⟩
              · exact ⟨1, h2⟩
            · exact ⟨2, h3⟩
          have hca : c ≠ a₀ := fun h => ha₀ (h ▸ hc0)
          have hcz : Function.update (base 0) a₀ ζ c = 0 := by
            simp [Function.update_of_ne hca, base, hc0]
          fin_cases c
          · rw [show Function.update (base 0) a₀ ζ 0 = 0 from hcz]; ring
          · rw [show Function.update (base 0) a₀ ζ 1 = 0 from hcz]; ring
          · rw [show Function.update (base 0) a₀ ζ 2 = 0 from hcz]; ring
        change 1 + (∑ a : Fin 3, Function.update (base 0) a₀ ζ a ^ 3) +
          y 0 * Function.update (base 0) a₀ ζ 0 * Function.update (base 0) a₀ ζ 1 *
            Function.update (base 0) a₀ ζ 2 = _
        rw [hsum_split, hprod_zero, add_zero]
      rw [hfn]
      have hpow : HasDerivAt (fun ζ : ℂ => ζ ^ 3) (3 * y a₀.succ ^ 2) (y a₀.succ) := by
        simpa using (hasDerivAt_pow 3 (y a₀.succ))
      have h1 := hpow.add_const (∑ c ∈ Finset.univ.erase a₀, base 0 c ^ 3)
      simpa using h1.const_add (1 : ℂ)
    let L : CAff 2 →L[ℂ] CAff 2 := fderiv ℂ Ψ p₀
    have hL0 : ∀ v : CAff 2, L v 0 = v 0 := fun v => by
      have : HasFDerivAt (fun p : CAff 2 => Ψ p 0)
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0) p₀ :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).hasFDerivAt
      have hcomp := ((ContinuousLinearMap.proj (R := ℂ) (φ :=
          fun _ : Fin 2 => ℂ) 0).hasFDerivAt.comp
        p₀ (hΨ_diff p₀).hasFDerivAt)
      exact congrFun (congrArg DFunLike.coe (hcomp.unique this)) v
    have hL1 : L ![0, 1] 1 = 3 * y a₀.succ ^ 2 := by
      have hlin : HasDerivAt (fun ζ : ℂ => (![0, ζ] : CAff 2)) (![0, 1] : CAff 2) (y a₀.succ) := by
        rw [hasDerivAt_pi]
        intro j; fin_cases j
        · simpa using hasDerivAt_const (y a₀.succ) (0 : ℂ)
        · exact hasDerivAt_id (y a₀.succ)
      have hp1 : HasFDerivAt (fun p : CAff 2 => Ψ p 1)
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).comp L) p₀ :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).hasFDerivAt (x :=
            Ψ p₀)).comp
          p₀ (hΨ_diff p₀).hasFDerivAt
      have hp0_eq : (![0, y a₀.succ] : CAff 2) = p₀ := by ext j; fin_cases j <;> rfl
      have hcomp : HasDerivAt ((fun p : CAff 2 => Ψ p 1) ∘ fun ζ : ℂ => (![0, ζ] : CAff 2))
          (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).comp L) ![0, 1])
          (y a₀.succ) :=
        HasFDerivAt.comp_hasDerivAt (y a₀.succ) (hp0_eq.symm ▸ hp1) hlin
      exact hcomp.unique hd1
    let a10 : ℂ := L ![1, 0] 1
    let a11 : ℂ := 3 * y a₀.succ ^ 2
    have ha11 : a11 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 ha₀)
    have hL1_gen : ∀ v : CAff 2, L v 1 = a10 * v 0 + a11 * v 1 := fun v => by
      have hv : v = v 0 • (![1, 0] : CAff 2) + v 1 • (![0, 1] : CAff 2) := by
        ext j; fin_cases j <;> simp
      conv_lhs => rw [hv]
      rw [map_add, map_smul, map_smul]; change v 0 * L ![1, 0] 1 + v 1 * L ![0, 1] 1 = _
      rw [hL1]; dsimp [a10, a11]; ring
    let Linv : CAff 2 →L[ℂ] CAff 2 :=
      ContinuousLinearMap.pi fun j => Fin.cases
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0)
        (fun _ => a11⁻¹ • (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1 -
          a10 • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0)) j
    let Lequiv : CAff 2 ≃L[ℂ] CAff 2 := ContinuousLinearEquiv.equivOfInverse L Linv
      (fun v => by
        ext j; fin_cases j
        · exact hL0 v
        · change a11⁻¹ * (L v 1 - a10 * L v 0) = v 1
          rw [hL0, hL1_gen]; field_simp [ha11]; ring)
      (fun v => by
        ext j; fin_cases j
        · exact hL0 (Linv v)
        · change L (Linv v) 1 = v 1
          rw [hL1_gen]; change a10 * v 0 + a11 * (a11⁻¹ * (v 1 - a10 * v 0)) = v 1
          field_simp [ha11]; ring)
    have hstrict : HasStrictFDerivAt Ψ (Lequiv : CAff 2 →L[ℂ] CAff 2) p₀ :=
      hΨ_cd.contDiffAt.hasStrictFDerivAt' (hΨ_diff p₀).hasFDerivAt (by norm_num)
    let φ := hstrict.toOpenPartialHomeomorph Ψ
    have hp₀_src : p₀ ∈ φ.source := hstrict.mem_toOpenPartialHomeomorph_source
    have h0_tgt : (0 : CAff 2) ∈ φ.target := by
      rw [← hΨ0]; exact hstrict.image_mem_toOpenPartialHomeomorph_target
    have hcont_at : ContinuousAt (fun t : ℂ => vec (φ.symm ![t, 0] 0) (φ.symm ![t, 0] 1)) 0 := by
      have hc1 : ContinuousAt (fun t : ℂ => (![t, 0] : CAff 2)) 0 :=
        continuousAt_pi.mpr fun j => by
          fin_cases j
          · exact continuousAt_id
          · exact continuousAt_const
      have hc2 : ContinuousAt (fun t : ℂ => φ.symm ![t, 0]) 0 :=
        (φ.continuousAt_symm (by convert h0_tgt; ext j; fin_cases j <;> rfl)).comp hc1
      refine continuousAt_pi.mpr fun k => Fin.cases continuousAt_const (fun a => ?_) k
      simp only [vec, Fin.cons_succ, Function.update_apply, base]
      by_cases ha : a = a₀
      · simp only [ha, ↓reduceIte]; exact (continuousAt_apply 1 _).comp hc2
      · simp only [ha, ↓reduceIte]
        split_ifs
        · exact (continuousAt_apply 0 _).comp hc2
        · exact continuousAt_const
    have hval0 : vec (φ.symm ![0, 0] 0) (φ.symm ![0, 0] 1) = y := by
      have hsym0 : φ.symm 0 = p₀ := by
        rw [← hΨ0]; exact φ.left_inv hp₀_src
      have h00 : (![0, 0] : CAff 2) = 0 := by ext j; fin_cases j <;> rfl
      rw [h00, hsym0]; exact hvec0
    have hev_tgt : ∀ᶠ t : ℂ in 𝓝 0, (![t, 0] : CAff 2) ∈ φ.target := by
      have hc1 : ContinuousAt (fun t : ℂ => (![t, 0] : CAff 2)) 0 :=
        continuousAt_pi.mpr fun j =>
            by fin_cases j; exact continuousAt_id; exact continuousAt_const
      exact hc1.preimage_mem_nhds (φ.open_target.mem_nhds (by
        have h00 : (![0, 0] : CAff 2) = 0 := by ext j; fin_cases j <;> rfl
        rwa [h00]))
    have hev_Q : ∀ᶠ t : ℂ in 𝓝 0,
        MvPolynomial.eval (vec (φ.symm ![t, 0] 0) (φ.symm ![t, 0] 1)) Q ≠ 0 := by
      have hcq : ContinuousAt (fun t : ℂ =>
          MvPolynomial.eval (vec (φ.symm ![t, 0] 0) (φ.symm ![t, 0] 1)) Q) 0 :=
        (MvPolynomial.continuous_eval Q).continuousAt.comp hcont_at
      exact hcq.eventually_ne (by rwa [hval0])
    have hev_a₀ : ∀ᶠ t : ℂ in 𝓝 0,
        vec (φ.symm ![t, 0] 0) (φ.symm ![t, 0] 1) a₀.succ ≠ 0 :=
      ((continuousAt_apply a₀.succ _).comp hcont_at).eventually_ne (by change vec _ _ _ ≠ 0; rwa
          [hval0])
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
      (hev_tgt.and (hev_Q.and hev_a₀))
    let t : ℂ := ((δ / 2 : ℝ) : ℂ)
    have ht_ne : t ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (half_pos hδ))
    have ht_dist : dist t 0 < δ := by
      rw [dist_zero_right]; simp only [t, Complex.norm_real, Real.norm_of_nonneg (half_pos hδ).le]
      exact half_lt_self hδ
    obtain ⟨ht_tgt, ht_Q, ht_a₀⟩ := hball ht_dist
    have hΨ_eq : Ψ (φ.symm ![t, 0]) = ![t, 0] := φ.right_inv ht_tgt
    have ht0 : φ.symm ![t, 0] 0 = t := by simpa [Ψ] using congrFun hΨ_eq 0
    have ht1 : MvPolynomial.eval (vec (φ.symm ![t, 0] 0) (φ.symm ![t, 0] 1))
        (blowupAffPoly true) = 0 := by simpa [Ψ] using congrFun hΨ_eq 1
    refine ⟨vec (φ.symm ![t, 0] 0) (φ.symm ![t, 0] 1),
      by simpa [eval_blowupAffPoly] using ht1, ?_, ht_Q⟩
    have hnz : ∀ a : Fin 3, vec (φ.symm ![t, 0] 0) (φ.symm ![t, 0] 1) a.succ ≠ 0 := by
      intro a
      by_cases ha : a = a₀
      · exact ha ▸ ht_a₀
      · simp only [vec, Fin.cons_succ, Function.update_of_ne ha, base, ht0]
        split_ifs with h
        · exact ht_ne
        · exact h
    exact mul_ne_zero (mul_ne_zero (hnz 0) (hnz 1)) (hnz 2)

lemma blowup_chart_zariski_inter_true {Q₁ Q₂ : MvPolynomial (Fin 4) ℂ}
    (h₁ : ∃ y₁ : CAff 4, MvPolynomial.eval y₁ (blowupAffPoly true) = 0 ∧
      MvPolynomial.eval y₁ Q₁ ≠ 0)
    (h₂ : ∃ y₂ : CAff 4, MvPolynomial.eval y₂ (blowupAffPoly true) = 0 ∧
      MvPolynomial.eval y₂ Q₂ ≠ 0) :
    ∃ y : CAff 4, MvPolynomial.eval y (blowupAffPoly true) = 0 ∧
      MvPolynomial.eval y Q₁ ≠ 0 ∧ MvPolynomial.eval y Q₂ ≠ 0 := by
  let Pnum : MvPolynomial (Fin 3) ℂ := -(1 + ∑ a : Fin 3, MvPolynomial.X a ^ 3)
  let Pden : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2
  let e := MvPolynomial.finSuccEquiv ℂ 3
  let clear (Q : MvPolynomial (Fin 4) ℂ) : MvPolynomial (Fin 3) ℂ :=
    let p := e Q
    let d := p.natDegree
    ∑ k ∈ Finset.range (d + 1), p.coeff k * Pnum ^ k * Pden ^ (d - k)
  have hclear : ∀ (Q : MvPolynomial (Fin 4) ℂ) (w : CAff 3),
      w 0 * w 1 * w 2 ≠ 0 →
      MvPolynomial.eval w (clear Q) =
        (w 0 * w 1 * w 2) ^ (e Q).natDegree *
          MvPolynomial.eval
            (Fin.cons (-(1 + ∑ a : Fin 3, w a ^ 3) / (w 0 * w 1 * w 2)) w) Q := by
    intro Q w hw
    have hden : MvPolynomial.eval w Pden = w 0 * w 1 * w 2 := by simp [Pden]
    have hnum : MvPolynomial.eval w Pnum = -(1 + ∑ a : Fin 3, w a ^ 3) := by simp [Pnum]
    rw [MvPolynomial.eval_eq_eval_mv_eval', Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
    simp only [clear, e, map_sum, map_mul, map_pow, hden, hnum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hle : k ≤ (MvPolynomial.finSuccEquiv ℂ 3 Q).natDegree :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [div_pow, mul_comm ((w 0 * w 1 * w 2) ^ _), mul_assoc]
    have hpow : (-(1 + ∑ a, w a ^ 3)) ^ k / (w 0 * w 1 * w 2) ^ k *
        (w 0 * w 1 * w 2) ^ (MvPolynomial.finSuccEquiv ℂ 3 Q).natDegree =
        (-(1 + ∑ a, w a ^ 3)) ^ k *
          (w 0 * w 1 * w 2) ^ ((MvPolynomial.finSuccEquiv ℂ 3 Q).natDegree - k) := by
      have hsplit : (w 0 * w 1 * w 2) ^ (MvPolynomial.finSuccEquiv ℂ 3 Q).natDegree =
          (w 0 * w 1 * w 2) ^ k *
            (w 0 * w 1 * w 2) ^ ((MvPolynomial.finSuccEquiv ℂ 3 Q).natDegree - k) := by
        rw [← pow_add, Nat.add_sub_of_le hle]
      have hk0 := pow_ne_zero k hw
      rw [hsplit]; field_simp [hk0]
    rw [mul_assoc (MvPolynomial.eval w ((MvPolynomial.finSuccEquiv ℂ 3 Q).coeff k)), ← hpow]
  obtain ⟨y₁, hy₁, hQ₁⟩ := h₁
  obtain ⟨y₂, hy₂, hQ₂⟩ := h₂
  obtain ⟨w₁, hw₁, he₁⟩ := blowup_true_perturb_torus hy₁ hQ₁
  obtain ⟨w₂, hw₂, he₂⟩ := blowup_true_perturb_torus hy₂ hQ₂
  have hc₁ : clear Q₁ ≠ 0 := fun h0 => by
    have := hclear Q₁ w₁ hw₁; rw [h0, map_zero] at this
    exact mul_ne_zero (pow_ne_zero _ hw₁) he₁ this.symm
  have hc₂ : clear Q₂ ≠ 0 := fun h0 => by
    have := hclear Q₂ w₂ hw₂; rw [h0, map_zero] at this
    exact mul_ne_zero (pow_ne_zero _ hw₂) he₂ this.symm
  have hpd : Pden ≠ 0 := fun h0 => by
    have : MvPolynomial.eval (![1, 1, 1] : CAff 3) Pden = 0 := by rw [h0, map_zero]
    simp [Pden] at this
  obtain ⟨w, hwR⟩ := exists_eval_ne_zero_mvPoly (mul_ne_zero (mul_ne_zero hc₁ hc₂) hpd)
  simp only [map_mul] at hwR
  have hw : w 0 * w 1 * w 2 ≠ 0 := by simpa [Pden] using right_ne_zero_of_mul hwR
  have hw1 : MvPolynomial.eval w (clear Q₁) ≠ 0 :=
    left_ne_zero_of_mul (left_ne_zero_of_mul hwR)
  have hw2 : MvPolynomial.eval w (clear Q₂) ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul hwR)
  rw [hclear Q₁ w hw] at hw1
  rw [hclear Q₂ w hw] at hw2
  refine ⟨Fin.cons (-(1 + ∑ a : Fin 3, w a ^ 3) / (w 0 * w 1 * w 2)) w, ?_,
    right_ne_zero_of_mul hw1, right_ne_zero_of_mul hw2⟩
  rw [eval_blowupAffPoly]
  simp only [↓reduceIte, Fin.cons_zero,
    show (1 : Fin 4) = (0 : Fin 3).succ from rfl,
    show (2 : Fin 4) = (1 : Fin 3).succ from rfl,
    show (3 : Fin 4) = (2 : Fin 3).succ from rfl, Fin.cons_succ]
  have hw0 : w 0 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hw)
  have hw1' : w 1 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hw)
  have hw2' : w 2 ≠ 0 := right_ne_zero_of_mul hw
  field_simp [hw0, hw1', hw2']; ring

lemma blowup_chart_zariski_inter (b : Bool) {Q₁ Q₂ : MvPolynomial (Fin 4) ℂ}
    (h₁ : ∃ y₁ : CAff 4, MvPolynomial.eval y₁ (blowupAffPoly b) = 0 ∧
      MvPolynomial.eval y₁ Q₁ ≠ 0)
    (h₂ : ∃ y₂ : CAff 4, MvPolynomial.eval y₂ (blowupAffPoly b) = 0 ∧
      MvPolynomial.eval y₂ Q₂ ≠ 0) :
    ∃ y : CAff 4, MvPolynomial.eval y (blowupAffPoly b) = 0 ∧
      MvPolynomial.eval y Q₁ ≠ 0 ∧ MvPolynomial.eval y Q₂ ≠ 0 := by
  cases b
  · exact blowup_chart_zariski_inter_false h₁ h₂
  · exact blowup_chart_zariski_inter_true h₁ h₂

/-- Divisor embedding `ι_b : D ↪ X_b` sending `p ∈ D` to `(0, p.1) ∈ X_b`. -/
noncomputable def divInc (b : Bool) : VarietyHom fermatVariety (blowupVariety b) where
  toFun p := ⟨(0, p.1), fun u hu =>
    ⟨0, by simp, by simp [(mem_fermatSet_mk u).mp (hu.symm ▸ p.2)]⟩⟩
  continuous_toFun :=
    Continuous.subtype_mk (continuous_const.prodMk continuous_subtype_val) _
  regular_toFun p (i : Fin 4) (j : Fin 4) hpi hpj c := by
    obtain ⟨P, Q, hQ, hPQ⟩ :=
      (blowupVariety b).transition_reg i j
        ⟨(0, p.1), fun u hu =>
          ⟨0, by simp, by simp [(mem_fermatSet_mk u).mp (hu.symm ▸ p.2)]⟩⟩
        ⟨hpi, hpj⟩ c
    let liftMap : Fin 4 → MvPolynomial (Fin 3) ℂ :=
      Fin.cases 0 (fun a => MvPolynomial.X a)
    have hcomp : ∀ q : FermatCarrier,
        blowupToAff b i ⟨(0, q.1), fun u hu =>
          ⟨0, by simp, by simp [(mem_fermatSet_mk u).mp (hu.symm ▸ q.2)]⟩⟩ =
        fun k => MvPolynomial.eval (fermatToAff i q) (liftMap k) := fun q => by
      ext k; refine Fin.cases (by simp [blowupToAff, liftMap])
        (fun a => by simp [blowupToAff, fermatToAff, liftMap]) k
    have hev : ∀ (R : MvPolynomial (Fin 4) ℂ) (q : FermatCarrier),
        MvPolynomial.eval (fermatToAff i q) (MvPolynomial.eval₂ MvPolynomial.C liftMap R) =
        MvPolynomial.eval (blowupToAff b i ⟨(0, q.1), fun u hu =>
          ⟨0, by simp, by simp [(mem_fermatSet_mk u).mp (hu.symm ▸ q.2)]⟩⟩) R := by
      intro R q
      rw [hcomp q, MvPolynomial.eval_eval₂]
      congr 1; exact RingHom.ext fun c => MvPolynomial.eval_C c
    refine ⟨MvPolynomial.eval₂ MvPolynomial.C liftMap P,
      MvPolynomial.eval₂ MvPolynomial.C liftMap Q,
      by exact (hev Q p).symm ▸ hQ,
      fun q hqi hqj hQq => ?_⟩
    have hQq' : MvPolynomial.eval (blowupToAff b i ⟨(0, q.1), fun u hu =>
        ⟨0, by simp, by simp [(mem_fermatSet_mk u).mp (hu.symm ▸ q.2)]⟩⟩) Q ≠ 0 :=
      (hev Q q) ▸ hQq
    have hpq := hPQ ⟨(0, q.1), fun u hu =>
      ⟨0, by simp, by simp [(mem_fermatSet_mk u).mp (hu.symm ▸ q.2)]⟩⟩ ⟨hqi, hqj⟩ hQq'
    exact ((congrArg (_ * ·) (hev Q q)).trans hpq).trans (hev P q).symm

lemma isZariskiOpen_blowupDom (b : Bool) (a : Fin 4) :
    IsZariskiOpen (blowupVariety b) (blowupDom b a) := by
  intro i x ⟨hxa, hxi⟩
  let R : MvPolynomial (Fin 4) ℂ := MvPolynomial.rename Fin.succ (ratioPoly i a)
  have hev : ∀ y : BlowupCarrier b, y ∈ blowupDom b i →
      MvPolynomial.eval (blowupToAff b i y) R = cprojRatio i a y.1.2 := by
    intro y hyi
    have hfn : blowupToAff b i y ∘ Fin.succ = fun c => cprojRatio i (i.succAbove c) y.1.2 := rfl
    simp only [R, MvPolynomial.eval_rename, hfn]
    unfold ratioPoly
    split_ifs with h1
    · rw [h1, map_one, cprojRatio_self i hyi]
    · rw [MvPolynomial.eval_X]
      exact congrArg (fun m => cprojRatio i m y.1.2)
        (Classical.choose_spec (Fin.exists_succAbove_eq h1))
  have hne : MvPolynomial.eval (blowupToAff b i x) R ≠ 0 := by
    rw [hev x hxi]
    intro h0
    have h := cprojRatio_mul i a i hxi hxa
    rw [h0, zero_mul, cprojRatio_self i hxi] at h; exact zero_ne_one h
  refine ⟨R, hne, fun y hyi hny => ?_⟩
  change MvPolynomial.eval (blowupToAff b i y) R ≠ 0 at hny
  rw [hev y hyi] at hny
  rcases y with ⟨⟨z, q⟩, hy⟩
  dsimp only [blowupDom] at hyi hny ⊢
  induction q using Quotient.inductionOn with
  | h u =>
    have hui := (mem_cprojChartOpen_mk i u).mp hyi
    rw [cprojRatio_mk i a u hui] at hny
    exact (mem_cprojChartOpen_mk a u).mpr (div_ne_zero_iff.mp hny).1

lemma isIrreducible_blowupVariety (b : Bool) : IsIrreducibleVariety (blowupVariety b) := by
  obtain ⟨p₀⟩ := fermatVariety_nonempty
  refine ⟨⟨(divInc b).toFun p₀⟩, fun U V hU hV ⟨xU, hxU⟩ ⟨xV, hxV⟩ => ?_⟩
  have hmeet0 : ∀ W : Set (BlowupCarrier b), IsZariskiOpen (blowupVariety b) W →
      W.Nonempty → (W ∩ blowupDom b 0).Nonempty := by
    rintro W hW ⟨x, hx⟩
    obtain ⟨i, hxi⟩ := (blowupVariety b).cover x
    obtain ⟨Q, hQ, hQW⟩ := hW i x ⟨hx, hxi⟩
    obtain ⟨p, hpi, hp0⟩ := fermatDom_inter_nonempty i 0
    let x₀ := (divInc b).toFun p
    have hx₀i : x₀ ∈ blowupDom b i := hpi
    have hx₀0 : x₀ ∈ blowupDom b 0 := hp0
    let R : MvPolynomial (Fin 4) ℂ := MvPolynomial.rename Fin.succ (ratioPoly i 0)
    have hevR : ∀ y : BlowupCarrier b, y ∈ blowupDom b i →
        MvPolynomial.eval (blowupToAff b i y) R = cprojRatio i 0 y.1.2 := by
      intro y hyi
      have hfn : blowupToAff b i y ∘ Fin.succ = fun c => cprojRatio i (i.succAbove c) y.1.2 := rfl
      simp only [R, MvPolynomial.eval_rename, hfn]
      unfold ratioPoly
      split_ifs with h1
      · rw [h1, map_one, cprojRatio_self i hyi]
      · rw [MvPolynomial.eval_X]
        exact congrArg (fun m => cprojRatio i m y.1.2)
          (Classical.choose_spec (Fin.exists_succAbove_eq h1))
    have hR : MvPolynomial.eval (blowupToAff b i x₀) R ≠ 0 := by
      rw [hevR x₀ hx₀i]
      intro h0
      have h := cprojRatio_mul i 0 i hx₀i hx₀0
      rw [h0, zero_mul, cprojRatio_self i hx₀i] at h; exact zero_ne_one h
    obtain ⟨y, hy, hyQ, hyR⟩ := blowup_chart_zariski_inter b
      ⟨blowupToAff b i x, ((blowupVariety b).mapsTo i hxi).1 (0 : Fin 1), hQ⟩
      ⟨blowupToAff b i x₀, ((blowupVariety b).mapsTo i hx₀i).1 (0 : Fin 1), hR⟩
    let q := blowupFromAff b i y hy
    have hqi := blowupFromAff_mem b i y hy
    have hty := blowupToAff_fromAff b i y hy
    refine ⟨q, hQW q hqi (by change MvPolynomial.eval (blowupToAff b i q) Q ≠ 0; rwa [hty]), ?_⟩
    rw [← hty, hevR q hqi] at hyR
    have hqi' : q.1.2 ∈ cprojChartOpen 3 i := hqi
    have hyR' : cprojRatio i 0 q.1.2 ≠ 0 := hyR
    change q.1.2 ∈ cprojChartOpen 3 0
    generalize q.1.2 = qq at hqi' hyR' ⊢
    induction qq using Quotient.inductionOn with
    | h u =>
      have hui := (mem_cprojChartOpen_mk i u).mp hqi'
      rw [cprojRatio_mk i 0 u hui] at hyR'
      exact (mem_cprojChartOpen_mk 0 u).mpr (div_ne_zero_iff.mp hyR').1
  obtain ⟨q₁, hq₁U, hq₁0⟩ := hmeet0 U hU ⟨xU, hxU⟩
  obtain ⟨q₂, hq₂V, hq₂0⟩ := hmeet0 V hV ⟨xV, hxV⟩
  obtain ⟨Q₁, hQ₁, hQ₁U⟩ := hU (0 : Fin 4) q₁ ⟨hq₁U, hq₁0⟩
  obtain ⟨Q₂, hQ₂, hQ₂V⟩ := hV (0 : Fin 4) q₂ ⟨hq₂V, hq₂0⟩
  obtain ⟨y, hy, hy1, hy2⟩ := blowup_chart_zariski_inter b
    ⟨_, ((blowupVariety b).mapsTo (0 : Fin 4) hq₁0).1 (0 : Fin 1), hQ₁⟩
    ⟨_, ((blowupVariety b).mapsTo (0 : Fin 4) hq₂0).1 (0 : Fin 1), hQ₂⟩
  let q := blowupFromAff b 0 y hy
  have hq0 := blowupFromAff_mem b 0 y hy
  have hty := blowupToAff_fromAff b 0 y hy
  exact ⟨q, hQ₁U q hq0 (by change MvPolynomial.eval (blowupToAff b 0 q) Q₁ ≠ 0; rwa [hty]),
    hQ₂V q hq0 (by change MvPolynomial.eval (blowupToAff b 0 q) Q₂ ≠ 0; rwa [hty])⟩

/-! #### `IsSmoothDivisor (divInc b)` and `IsNormalBundle (divInc b) fermatOm1` -/

lemma range_divInc (b : Bool) :
    Set.range (divInc b).toFun = {x : BlowupCarrier b | x.1.1 = 0} := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩; rfl
  · intro hx0
    have hferm : x.1.2 ∈ FermatSet := by
      intro u hu
      obtain ⟨s, hs, hfu⟩ := x.2 u hu
      rw [hx0] at hs
      have hs0 : s = 0 := by
        obtain ⟨i, hui⟩ := Function.ne_iff.mp u.2
        exact (mul_eq_zero.mp (by simpa using (congrFun hs i).symm)).resolve_right hui
      simpa [hs0] using hfu
    exact ⟨⟨x.1.2, hferm⟩, Subtype.ext (Prod.ext hx0.symm rfl)⟩

lemma blowupDom_inter_range_divInc (b : Bool) (a : Fin 4) :
    blowupDom b a ∩ Set.range (divInc b).toFun =
      {x ∈ blowupDom b a | x.1.1 a = 0} := by
  ext x
  change (x ∈ blowupDom b a ∧ x ∈ Set.range (divInc b).toFun) ↔ _
  rw [range_divInc b]
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨hxa, hx0⟩ => ⟨hxa, by rw [hx0]; rfl⟩, fun ⟨hxa, hza⟩ => ⟨hxa, ?_⟩⟩
  have hza' := ((blowup_chart_iff b a hxa).mp x.2).1
  ext k
  by_cases hka : k = a
  · subst hka; exact hza
  · obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq hka
    change x.1.1 (a.succAbove c) = 0
    rw [hza' c, hza, zero_mul]

lemma isRegularOn_divEq (b : Bool) (a : Fin 4) :
    IsRegularOn (blowupVariety b) (blowupDom b a) (fun x => x.1.1 a) := by
  intro x hxa
  exact ⟨a, hxa, (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℂ), 1, by simp,
    fun y _ _ => by
      change y.1.1 a * MvPolynomial.eval (blowupToAff b a y) 1 =
        MvPolynomial.eval (blowupToAff b a y) (MvPolynomial.X 0)
      simp [blowupToAff]⟩

lemma isRegularOn_blowupRatio (b : Bool) (a c : Fin 4) :
    IsRegularOn (blowupVariety b) (blowupDom b a ∩ blowupDom b c)
      (fun x => cprojRatio c a x.1.2) := by
  intro x ⟨_, hxc⟩
  refine ⟨c, hxc, MvPolynomial.rename Fin.succ (ratioPoly c a), 1, by simp,
    fun y ⟨⟨_, hyc⟩, _⟩ _ => ?_⟩
  change cprojRatio c a y.1.2 * MvPolynomial.eval (blowupToAff b c y) 1 =
    MvPolynomial.eval (blowupToAff b c y) (MvPolynomial.rename Fin.succ (ratioPoly c a))
  have hfn : blowupToAff b c y ∘ Fin.succ = fun d => cprojRatio c (c.succAbove d) y.1.2 := rfl
  simp only [map_one, mul_one, MvPolynomial.eval_rename, hfn]
  unfold ratioPoly
  split_ifs with h1
  · rw [h1, map_one, cprojRatio_self c hyc]
  · rw [MvPolynomial.eval_X]
    exact (congrArg (fun m => cprojRatio c m y.1.2)
      (Classical.choose_spec (Fin.exists_succAbove_eq h1))).symm

lemma divEq_transverse (b : Bool) (a : Fin 4) (p : FermatCarrier) (j : Fin 4)
    (hmem : (divInc b).toFun p ∈ blowupDom b a ∩ blowupDom b j) :
    ∃ ds : ChartTangent (blowupVariety b) j ((divInc b).toFun p) →ₗ[ℂ] ℂ,
      IsRegDiffAt (blowupVariety b) (fun x => x.1.1 a) (blowupDom b a) j
        ((divInc b).toFun p) ds ∧ ds ≠ 0 := by
  obtain ⟨hxa, hxj⟩ := hmem
  let x₀ := (divInc b).toFun p
  let y₀ := blowupToAff b j x₀
  have hy₀0 : y₀ 0 = 0 := rfl
  -- Construct polynomial P on chart j with x.1.1 a = eval (blowupToAff b j x) P on blowupDom j!
  let P : MvPolynomial (Fin 4) ℂ :=
    MvPolynomial.X 0 * MvPolynomial.rename Fin.succ (ratioPoly j a)
  have hP_eq : ∀ y ∈ blowupDom b a ∩ blowupDom b j,
      y.1.1 a * MvPolynomial.eval (blowupToAff b j y) (1 : MvPolynomial (Fin 4) ℂ) =
      MvPolynomial.eval (blowupToAff b j y) P := by
    intro y ⟨_, hyj⟩
    simp only [P, map_one, mul_one, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_rename,
      blowupToAff, Fin.cons_zero]
    unfold ratioPoly
    split_ifs with h1
    · rw [h1, map_one, mul_one]
    · rw [MvPolynomial.eval_X]
      have hc := Classical.choose_spec (Fin.exists_succAbove_eq h1)
      have hch := ((blowup_chart_iff b j hyj).mp y.2).1
        (Classical.choose (Fin.exists_succAbove_eq h1))
      conv_lhs => rw [← hc]
      exact hch
  let ds : ChartTangent (blowupVariety b) j x₀ →ₗ[ℂ] ℂ :=
    (ratDiff P 1 y₀).comp (ChartTangent (blowupVariety b) j x₀).subtype
  refine ⟨ds, ⟨P, 1, by simp, fun y hy _ => hP_eq y hy, fun _ => rfl⟩, ?_⟩
  -- Exhibit a tangent vector v ∈ ChartTangent with v 0 = 1!
  have hsum : 1 + ∑ c : Fin 3, y₀ c.succ ^ 3 = 0 := by
    have : MvPolynomial.eval y₀ (blowupAffPoly b) = 0 :=
      ((blowupVariety b).mapsTo j hxj).1 (0 : Fin 1)
    rw [eval_blowupAffPoly] at this
    simpa [y₀, hy₀0] using this
  obtain ⟨c₀, hc₀⟩ : ∃ c : Fin 3, y₀ c.succ ≠ 0 := by
    by_contra hall; push Not at hall
    simp [hall] at hsum
  let d0 : ℂ := MvPolynomial.eval y₀ (MvPolynomial.pderiv 0 (blowupAffPoly b))
  let dc : ℂ := 3 * y₀ c₀.succ ^ 2
  have hdc : dc ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hc₀)
  let vraw : CAff 4 := Fin.cons 1 (Pi.single c₀ (-d0 / dc))
  have hv_tan : vraw ∈ ChartTangent (blowupVariety b) j x₀ := by
    ext r; fin_cases r
    change ∑ k : Fin 4, MvPolynomial.eval y₀ (MvPolynomial.pderiv k (blowupAffPoly b)) *
      vraw k = 0
    rw [Fin.sum_univ_succ]
    simp only [vraw, Fin.cons_zero, Fin.cons_succ, mul_one, Pi.single_apply]
    rw [Finset.sum_eq_single c₀ (fun c _ hcc => by simp [hcc])
      (fun h => absurd (Finset.mem_univ c₀) h)]
    have hpdc : MvPolynomial.eval y₀ (MvPolynomial.pderiv c₀.succ (blowupAffPoly b)) = dc := by
      rw [pderiv_blowupAffPoly]; simp [hy₀0, dc]
    rw [hpdc, if_pos rfl]
    change d0 + dc * (-d0 / dc) = 0
    field_simp [hdc]; ring
  intro hds0
  have hval : ds ⟨vraw, hv_tan⟩ = 0 := by rw [hds0]; rfl
  change ratDiff P 1 y₀ vraw = 0 at hval
  have hrat : ratDiff P 1 y₀ vraw = polyDiff P y₀ vraw := by
    simp [ratDiff, polyDiff]
  rw [hrat] at hval
  have hpdP : polyDiff P y₀ vraw = cprojRatio j a x₀.1.2 := by
    have hleib : ∀ k : Fin 4, MvPolynomial.pderiv k P =
        MvPolynomial.pderiv k (MvPolynomial.X 0) *
          MvPolynomial.rename Fin.succ (ratioPoly j a) +
        MvPolynomial.X 0 *
          MvPolynomial.pderiv k (MvPolynomial.rename Fin.succ (ratioPoly j a)) := fun k => by
      simp only [P, Derivation.leibniz, smul_eq_mul]; ring
    simp only [polyDiff, hleib, map_add, map_mul, MvPolynomial.eval_X, hy₀0, zero_mul,
      add_zero, MvPolynomial.pderiv_X, Pi.single_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
    rw [Fin.sum_univ_succ]
    have hfn : y₀ ∘ Fin.succ = fun c => cprojRatio j (j.succAbove c) x₀.1.2 := rfl
    have hrest : (∑ c : Fin 3,
        MvPolynomial.eval y₀ (if (0 : Fin 4) = c.succ then 1 else 0) *
          MvPolynomial.eval y₀ (MvPolynomial.rename Fin.succ (ratioPoly j a)) * vraw c.succ) = 0 :=
      Finset.sum_eq_zero fun c _ =>
          by rw [if_neg (Fin.succ_ne_zero c).symm, map_zero, zero_mul, zero_mul]
    rw [hrest, add_zero]
    simp only [↓reduceIte, map_one, one_mul, vraw, Fin.cons_zero, mul_one,
      MvPolynomial.eval_rename, hfn]
    unfold ratioPoly
    split_ifs with h1
    · rw [h1, map_one, cprojRatio_self j hxj]
    · rw [MvPolynomial.eval_X]
      exact congrArg (fun m => cprojRatio j m x₀.1.2)
        (Classical.choose_spec (Fin.exists_succAbove_eq h1))
  rw [hpdP] at hval
  have hmul := cprojRatio_mul j a j hxj hxa
  rw [hval, zero_mul, cprojRatio_self j hxj] at hmul
  exact zero_ne_one hmul

lemma isSmoothDivisor_divInc (b : Bool) : IsSmoothDivisor (divInc b) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · -- Closed embedding since fermatVariety is compact and (blowupVariety b) is T2!
    have : CompactSpace fermatVariety.Carrier := compactSpace_fermat
    have hinj : Function.Injective (divInc b).toFun := fun p₁ p₂ h =>
      Subtype.ext (congrArg (fun x : BlowupCarrier b => x.1.2) h)
    exact (divInc b).continuous_toFun.isClosedEmbedding hinj
  · -- Complement `(range (divInc b))ᶜ` is Zariski-open (`X 0 ≠ 0` on each chart `i`)!
    intro (i : Fin 4) x ⟨hxc, hxi⟩
    have hx0 : blowupToAff b i x 0 ≠ 0 := fun h0 =>
      hxc ((blowupDom_inter_range_divInc b i ▸ ⟨hxi, h0⟩ :
        x ∈ blowupDom b i ∩ Set.range (divInc b).toFun).2)
    refine ⟨(MvPolynomial.X 0 : MvPolynomial (Fin 4) ℂ),
      by change MvPolynomial.eval (blowupToAff b i x) (MvPolynomial.X 0) ≠ 0; simpa using hx0,
      fun y hyi hny hyr => hny ?_⟩
    change MvPolynomial.eval (blowupToAff b i y) (MvPolynomial.X 0) = 0
    rw [MvPolynomial.eval_X]
    exact ((Set.ext_iff.mp (blowupDom_inter_range_divInc b i) y).mp ⟨hyi, hyr⟩).2
  · -- Injective differential `d(divInc b)_p` in every pair of charts `i, j`!
    intro p (i : Fin 4) (j : Fin 4) hpi hpj
    let x₀ := (divInc b).toFun p
    let w₀ := fermatToAff i p
    let y₀ := blowupToAff b j x₀
    have hpd_mul : ∀ (A B : MvPolynomial (Fin 3) ℂ) (u : CAff 3),
        polyDiff (A * B) w₀ u =
          MvPolynomial.eval w₀ A * polyDiff B w₀ u +
          MvPolynomial.eval w₀ B * polyDiff A w₀ u := fun A B u => by
      simp only [polyDiff, Derivation.leibniz, map_add, smul_eq_mul, map_mul,
        LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, add_mul,
        Finset.sum_add_distrib]
      simp only [Finset.mul_sum]; congr 1
      · exact Finset.sum_congr rfl fun _ _ => by ring
      · exact Finset.sum_congr rfl fun _ _ => by ring
    by_cases hij : i = j
    · subst hij
      let dι : ChartTangent fermatVariety i p →ₗ[ℂ] ChartTangent (blowupVariety b) i x₀ :=
        { toFun := fun v => ⟨Fin.cons 0 v.1, by
            ext r; fin_cases r
            have hv : polyDiff fermatAffPoly w₀ v.1 = 0 := congrFun v.2 (0 : Fin 1)
            change ∑ k : Fin 4, MvPolynomial.eval y₀
              (MvPolynomial.pderiv k (blowupAffPoly b)) *
                (Fin.cons (0 : ℂ) v.1 : CAff 4) k = 0
            rw [Fin.sum_univ_succ]
            have hc0 : (Fin.cons (0 : ℂ) v.1 : CAff 4) 0 = 0 := rfl
            have hcs : ∀ a : Fin 3, (Fin.cons (0 : ℂ) v.1 : CAff 4) a.succ = v.1 a := fun _ => rfl
            have hy0 : y₀ 0 = 0 := rfl
            have hya : ∀ a : Fin 3, y₀ a.succ = w₀ a := fun _ => rfl
            simp only [hc0, mul_zero, zero_add, hcs, pderiv_blowupAffPoly, hy0, zero_mul,
              ite_self, add_zero, hya]
            exact (polyDiff_fermatAffPoly w₀ v.1).symm.trans hv⟩
          map_add' := fun u v => Subtype.ext (funext fun k => by
            refine Fin.cases ?_ (fun _ => rfl) k; change (0 : ℂ) = 0 + 0; simp)
          map_smul' := fun c v => Subtype.ext (funext fun k => by
            refine Fin.cases ?_ (fun _ => rfl) k; change (0 : ℂ) = c * 0; simp) }
      refine ⟨dι, fun c => ?_, fun u v huv => Subtype.ext (funext fun a =>
        congrFun (congrArg Subtype.val huv) a.succ)⟩
      refine Fin.cases ?_ (fun a => ?_) (c : Fin 4)
      · exact ⟨0, 1, by simp,
          fun q _ _ _ => by
            change blowupToAff b i ((divInc b).toFun q) 0 *
              MvPolynomial.eval (fermatToAff i q) 1 = MvPolynomial.eval (fermatToAff i q) 0
            simp [blowupToAff, divInc],
          fun v => by
            have h0 : polyDiff (0 : MvPolynomial (Fin 3) ℂ) w₀ v.1 = 0 := by
              change (∑ c : Fin 3, MvPolynomial.eval w₀
                (MvPolynomial.pderiv c (0 : MvPolynomial (Fin 3) ℂ)) * (v.1 : CAff 3) c) = 0
              simp
            have h1 : polyDiff (1 : MvPolynomial (Fin 3) ℂ) w₀ v.1 = 0 := by
              change (∑ c : Fin 3, MvPolynomial.eval w₀
                (MvPolynomial.pderiv c (1 : MvPolynomial (Fin 3) ℂ)) * (v.1 : CAff 3) c) = 0
              simp [Derivation.map_one_eq_zero]
            change (0 : ℂ) = (MvPolynomial.eval w₀ (1 : MvPolynomial (Fin 3) ℂ) ^ 2)⁻¹ *
              (MvPolynomial.eval w₀ (1 : MvPolynomial (Fin 3) ℂ) *
                polyDiff (0 : MvPolynomial (Fin 3) ℂ) w₀ v.1 -
               MvPolynomial.eval w₀ (0 : MvPolynomial (Fin 3) ℂ) *
                polyDiff (1 : MvPolynomial (Fin 3) ℂ) w₀ v.1)
            rw [h0, h1, map_one, map_zero]; ring⟩
      · refine ⟨MvPolynomial.X a, 1, by simp,
          fun q _ _ _ => by
            change blowupToAff b i ((divInc b).toFun q) a.succ *
                MvPolynomial.eval (fermatToAff i q) 1 =
              MvPolynomial.eval (fermatToAff i q) (MvPolynomial.X a)
            simp [blowupToAff, fermatToAff, divInc],
          fun v => ?_⟩
        have hpd : polyDiff (MvPolynomial.X a) w₀ v.1 = (v.1 : CAff 3) a := by
          change (∑ c : Fin 3, MvPolynomial.eval w₀
            (MvPolynomial.pderiv c (MvPolynomial.X a)) * (v.1 : CAff 3) c) = _
          rw [Finset.sum_eq_single a
            (fun c _ hca => by rw [MvPolynomial.pderiv_X, Pi.single_eq_of_ne (Ne.symm hca)]; simp)
            (fun ha => absurd (Finset.mem_univ a) ha)]
          rw [MvPolynomial.pderiv_X, Pi.single_eq_same]; simp
        change (v.1 : CAff 3) a = (MvPolynomial.eval w₀ 1 ^ 2)⁻¹ *
          (MvPolynomial.eval w₀ 1 * polyDiff (MvPolynomial.X a) w₀ v.1 -
           MvPolynomial.eval w₀ (MvPolynomial.X a) * polyDiff 1 w₀ v.1)
        have hp1 : polyDiff (1 : MvPolynomial (Fin 3) ℂ) w₀ v.1 = 0 := by
          change (∑ c : Fin 3, MvPolynomial.eval w₀ (MvPolynomial.pderiv c 1) * v.1 c) = 0
          simp
        rw [hpd, hp1, map_one]; ring

    · obtain ⟨a₀, ha₀⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
      have hwa₀ : w₀ a₀ ≠ 0 := by
        intro h0
        have h := cprojRatio_mul i j i hpi hpj
        rw [← ha₀] at h
        change w₀ a₀ * _ = _ at h
        rw [h0, zero_mul, cprojRatio_self i hpi] at h; exact zero_ne_one h
      -- Explicit polynomial ratios for `fermatToAff j q d = ratioPoly i (j.succAbove d) / X a₀`.
      let rawL : CAff 3 →ₗ[ℂ] CAff 4 :=
        LinearMap.pi fun c => Fin.cases (0 : CAff 3 →ₗ[ℂ] ℂ)
          (fun d => ratDiff (ratioPoly i (j.succAbove d)) (MvPolynomial.X a₀) w₀) c
      have hraw_tan : ∀ v : ChartTangent fermatVariety i p,
          rawL v.1 ∈ ChartTangent (blowupVariety b) j x₀ := by
        intro v
        ext r; fin_cases r
        have hv : polyDiff fermatAffPoly w₀ v.1 = 0 := congrFun v.2 (0 : Fin 1)
        -- Note `(w₀ a₀)^3 * (1 + ∑ d, (ratioPoly i (j.succAbove d) / X a₀)^3) = fermatAffPoly`!
        let Pj (d : Fin 3) : MvPolynomial (Fin 3) ℂ := ratioPoly i (j.succAbove d)
        have hid : MvPolynomial.X a₀ ^ 3 + ∑ d : Fin 3, Pj d ^ 3 = fermatAffPoly := by
          unfold fermatAffPoly
          have hsum4 : (∑ m : Fin 4, ratioPoly i m ^ 3) =
              1 + ∑ a : Fin 3, MvPolynomial.X a ^ 3 := by
            rw [Fin.sum_univ_succAbove _ i]
            have h0 : ratioPoly i i = 1 := dif_pos rfl
            have hs : ∀ a : Fin 3, ratioPoly i (i.succAbove a) = MvPolynomial.X a := fun a => by
              unfold ratioPoly
              rw [dif_neg (Fin.succAbove_ne i a)]
              exact congrArg MvPolynomial.X (Fin.succAbove_right_injective
                (Classical.choose_spec (Fin.exists_succAbove_eq (Fin.succAbove_ne i a))))
            simp [h0, hs]
          rw [← hsum4, Fin.sum_univ_succAbove _ j]
          have hj : ratioPoly i j = MvPolynomial.X a₀ := by
            rw [← ha₀]; unfold ratioPoly
            rw [dif_neg (Fin.succAbove_ne i a₀)]
            exact congrArg MvPolynomial.X (Fin.succAbove_right_injective
              (Classical.choose_spec (Fin.exists_succAbove_eq (Fin.succAbove_ne i a₀))))
          rw [hj]
        have hf0 : MvPolynomial.eval w₀ fermatAffPoly = 0 :=
          (fermatVariety.mapsTo i hpi).1 (0 : Fin 1)
        have hdiff_id : polyDiff (MvPolynomial.X a₀ ^ 3 + ∑ d : Fin 3, Pj d ^ 3) w₀ v.1 = 0 := by
          rw [hid]; exact hv
        have hp3d : ∀ R : MvPolynomial (Fin 3) ℂ,
            polyDiff (R ^ 3) w₀ v.1 = 3 * MvPolynomial.eval w₀ R ^ 2 * polyDiff R w₀ v.1 := by
          intro R
          calc polyDiff (R ^ 3) w₀ v.1
              = polyDiff (R * (R * R)) w₀ v.1 := by rw [show R ^ 3 = R * (R * R) by ring]
            _ = _ := by rw [hpd_mul R (R * R) v.1, hpd_mul R R v.1, map_mul]; ring
        have hadd_pd : polyDiff (MvPolynomial.X a₀ ^ 3 + ∑ d : Fin 3, Pj d ^ 3) w₀ v.1 =
            3 * w₀ a₀ ^ 2 * v.1 a₀ +
              ∑ d : Fin 3, 3 * MvPolynomial.eval w₀ (Pj d) ^ 2 * polyDiff (Pj d) w₀ v.1 := by
          have hlin : polyDiff (MvPolynomial.X a₀ ^ 3 + ∑ d : Fin 3, Pj d ^ 3) w₀ v.1 =
              polyDiff (MvPolynomial.X a₀ ^ 3) w₀ v.1 +
                ∑ d : Fin 3, polyDiff (Pj d ^ 3) w₀ v.1 := by
            change (∑ c : Fin 3, MvPolynomial.eval w₀
                (MvPolynomial.pderiv c (MvPolynomial.X a₀ ^ 3 + ∑ d : Fin 3, Pj d ^ 3)) *
                (v.1 : CAff 3) c) =
              (∑ c : Fin 3, MvPolynomial.eval w₀
                (MvPolynomial.pderiv c (MvPolynomial.X a₀ ^ 3)) * (v.1 : CAff 3) c) +
              ∑ d : Fin 3, ∑ c : Fin 3, MvPolynomial.eval w₀
                (MvPolynomial.pderiv c (Pj d ^ 3)) * (v.1 : CAff 3) c
            simp only [Fin.sum_univ_three, map_add, add_mul]; ring
          have hx0_pd : polyDiff (MvPolynomial.X a₀) w₀ v.1 = (v.1 : CAff 3) a₀ := by
            change (∑ c : Fin 3, MvPolynomial.eval w₀
              (MvPolynomial.pderiv c (MvPolynomial.X a₀)) * (v.1 : CAff 3) c) = _
            rw [Finset.sum_eq_single a₀
              (fun c _ hc => by rw [MvPolynomial.pderiv_X, Pi.single_eq_of_ne (Ne.symm hc)]; simp)
              (fun h => absurd (Finset.mem_univ a₀) h)]
            rw [MvPolynomial.pderiv_X, Pi.single_eq_same]; simp
          rw [hlin, hp3d (MvPolynomial.X a₀), MvPolynomial.eval_X, hx0_pd]
          congr 1; exact Finset.sum_congr rfl fun d _ => hp3d (Pj d)
        rw [hadd_pd] at hdiff_id
        have hsum_val : w₀ a₀ ^ 3 + ∑ d : Fin 3, MvPolynomial.eval w₀ (Pj d) ^ 3 = 0 := by
          have := congrArg (MvPolynomial.eval w₀) hid
          simpa [hf0] using this
        have hyd : ∀ d : Fin 3, y₀ d.succ = MvPolynomial.eval w₀ (Pj d) / w₀ a₀ := fun d => by
          change cprojRatio j (j.succAbove d) p.1 = _
          rw [eval_ratioPoly i (j.succAbove d) hpi, eq_div_iff hwa₀]
          have h := cprojRatio_mul i j (j.succAbove d) hpi hpj
          rw [mul_comm]; convert h using 2
          simp [w₀, fermatToAff, ha₀]
        change ∑ k : Fin 4, MvPolynomial.eval y₀
          (MvPolynomial.pderiv k (blowupAffPoly b)) * rawL v.1 k = 0
        rw [Fin.sum_univ_succ]
        have hy0 : y₀ 0 = 0 := rfl
        have hr0 : rawL v.1 0 = 0 := rfl
        have hXpd : polyDiff (MvPolynomial.X a₀) w₀ v.1 = (v.1 : CAff 3) a₀ := by
          change (∑ c : Fin 3, MvPolynomial.eval w₀
            (MvPolynomial.pderiv c (MvPolynomial.X a₀)) * (v.1 : CAff 3) c) = _
          rw [Finset.sum_eq_single a₀
            (fun c _ hc => by rw [MvPolynomial.pderiv_X, Pi.single_eq_of_ne (Ne.symm hc)]; simp)
            (fun h => absurd (Finset.mem_univ a₀) h)]
          rw [MvPolynomial.pderiv_X, Pi.single_eq_same]; simp
        have hrs : ∀ d : Fin 3, rawL v.1 d.succ =
            (w₀ a₀ ^ 2)⁻¹ * (w₀ a₀ * polyDiff (Pj d) w₀ v.1 -
              MvPolynomial.eval w₀ (Pj d) * v.1 a₀) := fun d => by
          change (MvPolynomial.eval w₀ (MvPolynomial.X a₀) ^ 2)⁻¹ *
            (MvPolynomial.eval w₀ (MvPolynomial.X a₀) * polyDiff (Pj d) w₀ v.1 -
             MvPolynomial.eval w₀ (Pj d) * polyDiff (MvPolynomial.X a₀) w₀ v.1) = _
          rw [MvPolynomial.eval_X, hXpd]
        rw [hr0, mul_zero, zero_add]
        simp only [pderiv_blowupAffPoly, hy0, zero_mul, ite_self, add_zero, hyd, hrs]
        have hclear : w₀ a₀ ^ 4 * (∑ d : Fin 3,
            3 * (MvPolynomial.eval w₀ (Pj d) / w₀ a₀) ^ 2 *
              ((w₀ a₀ ^ 2)⁻¹ * (w₀ a₀ * polyDiff (Pj d) w₀ v.1 -
                MvPolynomial.eval w₀ (Pj d) * v.1 a₀))) = 0 := by
          rw [Finset.mul_sum]
          have hsimp : (∑ d : Fin 3, w₀ a₀ ^ 4 *
              (3 * (MvPolynomial.eval w₀ (Pj d) / w₀ a₀) ^ 2 *
                ((w₀ a₀ ^ 2)⁻¹ * (w₀ a₀ * polyDiff (Pj d) w₀ v.1 -
                  MvPolynomial.eval w₀ (Pj d) * v.1 a₀)))) =
              w₀ a₀ * (∑ d : Fin 3, 3 * MvPolynomial.eval w₀ (Pj d) ^ 2 *
                polyDiff (Pj d) w₀ v.1) -
              3 * v.1 a₀ * (∑ d : Fin 3, MvPolynomial.eval w₀ (Pj d) ^ 3) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun d _ => ?_
            field_simp [hwa₀]
          rw [hsimp]
          linear_combination w₀ a₀ * hdiff_id - 3 * v.1 a₀ * hsum_val
        exact (mul_eq_zero.mp hclear).resolve_left (pow_ne_zero 4 hwa₀)
      let dι : ChartTangent fermatVariety i p →ₗ[ℂ] ChartTangent (blowupVariety b) j x₀ :=
        { toFun := fun v => ⟨rawL v.1, hraw_tan v⟩
          map_add' := fun u v => Subtype.ext (map_add rawL u.1 v.1)
          map_smul' := fun c v => Subtype.ext (map_smul rawL c v.1) }
      refine ⟨dι, ?_, ?_⟩
      · intro c; refine Fin.cases ?_ (fun d => ?_) (c : Fin 4)
        · exact ⟨0, 1, by simp,
            fun q _ _ _ => by
              change blowupToAff b j ((divInc b).toFun q) 0 *
                MvPolynomial.eval (fermatToAff i q) 1 = MvPolynomial.eval (fermatToAff i q) 0
              simp [blowupToAff, divInc],
            fun v => by
              have h0 : polyDiff (0 : MvPolynomial (Fin 3) ℂ) w₀ v.1 = 0 := by
                change (∑ c : Fin 3, MvPolynomial.eval w₀
                  (MvPolynomial.pderiv c (0 : MvPolynomial (Fin 3) ℂ)) * (v.1 : CAff 3) c) = 0
                simp
              have h1 : polyDiff (1 : MvPolynomial (Fin 3) ℂ) w₀ v.1 = 0 := by
                change (∑ c : Fin 3, MvPolynomial.eval w₀
                  (MvPolynomial.pderiv c (1 : MvPolynomial (Fin 3) ℂ)) * (v.1 : CAff 3) c) = 0
                simp [Derivation.map_one_eq_zero]
              change (0 : ℂ) = (MvPolynomial.eval w₀ (1 : MvPolynomial (Fin 3) ℂ) ^ 2)⁻¹ *
                (MvPolynomial.eval w₀ (1 : MvPolynomial (Fin 3) ℂ) *
                  polyDiff (0 : MvPolynomial (Fin 3) ℂ) w₀ v.1 -
                 MvPolynomial.eval w₀ (0 : MvPolynomial (Fin 3) ℂ) *
                  polyDiff (1 : MvPolynomial (Fin 3) ℂ) w₀ v.1)
              rw [h0, h1, map_one, map_zero]; ring⟩
        · refine ⟨ratioPoly i (j.succAbove d), MvPolynomial.X a₀,
            by change MvPolynomial.eval w₀ (MvPolynomial.X a₀) ≠ 0; simpa using hwa₀,
            fun q hqi hqj _ => ?_, fun _ => rfl⟩
          change cprojRatio j (j.succAbove d) q.1 *
              MvPolynomial.eval (fermatToAff i q) (MvPolynomial.X a₀) =
            MvPolynomial.eval (fermatToAff i q) (ratioPoly i (j.succAbove d))
          rw [MvPolynomial.eval_X, eval_ratioPoly i (j.succAbove d) hqi]
          change cprojRatio j (j.succAbove d) q.1 * cprojRatio i (i.succAbove a₀) q.1 = _
          rw [ha₀, mul_comm]
          exact cprojRatio_mul i j (j.succAbove d) hqi hqj
      · intro u v huv
        apply Subtype.ext
        have hzero : ∀ d : Fin 3,
            ratDiff (ratioPoly i (j.succAbove d)) (MvPolynomial.X a₀) w₀ (u.1 - v.1) = 0 := by
          intro d
          have hd := congrFun (congrArg Subtype.val huv) d.succ
          have hsub := LinearMap.map_sub
            (ratDiff (ratioPoly i (j.succAbove d)) (MvPolynomial.X a₀) w₀)
            (u.1 : CAff 3) (v.1 : CAff 3)
          change ratDiff (ratioPoly i (j.succAbove d)) (MvPolynomial.X a₀) w₀
            ((u.1 : CAff 3) - (v.1 : CAff 3)) = 0
          exact hsub.trans (sub_eq_zero.mpr hd)
        let duv : CAff 3 := (u.1 : CAff 3) - (v.1 : CAff 3)
        have hpX_eval : ∀ (c : Fin 3),
            polyDiff (MvPolynomial.X c) w₀ duv = duv c := fun c => by
          change (∑ m : Fin 3, MvPolynomial.eval w₀
            (MvPolynomial.pderiv m (MvPolynomial.X c)) * duv m) = _
          rw [Finset.sum_eq_single c
            (fun m _ hmc => by rw [MvPolynomial.pderiv_X, Pi.single_eq_of_ne (Ne.symm hmc)]; simp)
            (fun hc => absurd (Finset.mem_univ c) hc)]
          rw [MvPolynomial.pderiv_X, Pi.single_eq_same]; simp
        -- First pick `d₀` with `j.succAbove d₀ = i`, giving `(u - v) a₀ = 0`!
        obtain ⟨d₀, hd₀⟩ := Fin.exists_succAbove_eq hij
        have h0a₀ : duv a₀ = 0 := by
          have h := hzero d₀
          rw [hd₀, show ratioPoly i i = 1 from dif_pos rfl] at h
          change (MvPolynomial.eval w₀ (MvPolynomial.X a₀) ^ 2)⁻¹ *
            (MvPolynomial.eval w₀ (MvPolynomial.X a₀) *
              polyDiff (1 : MvPolynomial (Fin 3) ℂ) w₀ duv -
             MvPolynomial.eval w₀ (1 : MvPolynomial (Fin 3) ℂ) *
              polyDiff (MvPolynomial.X a₀) w₀ duv) = 0 at h
          have hp1 : polyDiff (1 : MvPolynomial (Fin 3) ℂ) w₀ duv = 0 := by
            change (∑ m : Fin 3, MvPolynomial.eval w₀
              (MvPolynomial.pderiv m (1 : MvPolynomial (Fin 3) ℂ)) * duv m) = 0
            simp [Derivation.map_one_eq_zero]
          simp only [MvPolynomial.eval_X, map_one, one_mul] at h
          have hpX : polyDiff (MvPolynomial.X a₀) w₀ duv = duv a₀ := hpX_eval a₀
          rw [hp1, hpX, mul_zero, zero_sub, mul_neg, neg_eq_zero] at h
          exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero (pow_ne_zero 2 hwa₀))
        ext a
        rw [← sub_eq_zero]
        change (u.1 - v.1) a = 0
        by_cases ha : a = a₀
        · exact ha ▸ h0a₀
        · have hne_j : i.succAbove a ≠ j := fun h => ha (Fin.succAbove_right_injective
            (h.trans ha₀.symm))
          obtain ⟨d, hd⟩ := Fin.exists_succAbove_eq hne_j
          have h := hzero d
          have hrd : ratioPoly i (j.succAbove d) = MvPolynomial.X a := by
            rw [hd]; unfold ratioPoly
            rw [dif_neg (Fin.succAbove_ne i a)]
            exact congrArg MvPolynomial.X (Fin.succAbove_right_injective
              (Classical.choose_spec (Fin.exists_succAbove_eq (Fin.succAbove_ne i a))))
          rw [hrd] at h
          change (MvPolynomial.eval w₀ (MvPolynomial.X a₀) ^ 2)⁻¹ *
            (MvPolynomial.eval w₀ (MvPolynomial.X a₀) *
              polyDiff (MvPolynomial.X a) w₀ duv -
             MvPolynomial.eval w₀ (MvPolynomial.X a) *
              polyDiff (MvPolynomial.X a₀) w₀ duv) = 0 at h
          have hpa : polyDiff (MvPolynomial.X a) w₀ duv = duv a := hpX_eval a
          have hp0 : polyDiff (MvPolynomial.X a₀) w₀ duv = duv a₀ := hpX_eval a₀
          have heva : MvPolynomial.eval w₀ (MvPolynomial.X a) = w₀ a := MvPolynomial.eval_X a
          have hev0 : MvPolynomial.eval w₀ (MvPolynomial.X a₀) = w₀ a₀ := MvPolynomial.eval_X a₀
          rw [hev0, heva, hpa, hp0, h0a₀, mul_zero, sub_zero] at h
          exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left
            (inv_ne_zero (pow_ne_zero 2 hwa₀)))).resolve_left hwa₀
  · -- Local transverse defining equation at every `p ∈ D`.
    intro p
    obtain ⟨a, hpa⟩ := fermatVariety.cover p
    exact ⟨blowupDom b a, fun x => x.1.1 a, isZariskiOpen_blowupDom b a, hpa,
      isRegularOn_divEq b a, blowupDom_inter_range_divInc b a,
      fun j hpj => divEq_transverse b a p j ⟨hpa, hpj⟩⟩

lemma isNormalBundle_divInc (b : Bool) : IsNormalBundle (divInc b) fermatOm1 := by
  refine ⟨Fin 4, blowupDom b, fun a x => x.1.1 a,
    fun a c x => cprojRatio c a x.1.2, fermatOm1,
    isZariskiOpen_blowupDom b, fermatVariety.cover, isRegularOn_divEq b,
    blowupDom_inter_range_divInc b, divEq_transverse b, isRegularOn_blowupRatio b,
    ?_, rfl, ⟨Equiv.refl (Fin 4), fun _ => rfl, fun _ _ _ _ => rfl⟩,
    ⟨{ gauge := fun a c x => fermatOm1.trans c a x
       reg_gauge := fun a c x hx =>
         let ⟨k, hk, P, Q, hQ, hPQ⟩ := fermatOm1.reg_trans c a x ⟨hx.2, hx.1⟩
         ⟨k, hk, P, Q, hQ, fun y hy => hPQ y ⟨⟨hy.1.2, hy.1.1⟩, hy.2⟩⟩
       gauge_ne_zero := fun a c x hx => fermatOm1.trans_ne_zero c a x ⟨hx.2, hx.1⟩
       gauge_left := fun a₁ a₂ c x ⟨⟨ha₁, ha₂⟩, hc⟩ =>
         (fermatOm1.trans_cocycle c a₁ a₂ x ⟨⟨hc, ha₁⟩, ha₂⟩).trans (mul_comm _ _)
       gauge_right := fun a c₁ c₂ x ⟨ha, hc₁, hc₂⟩ =>
         (fermatOm1.trans_cocycle c₁ c₂ a x ⟨⟨hc₁, hc₂⟩, ha⟩).trans (mul_comm _ _) }⟩⟩
  intro a c x ⟨hxa, hxc⟩
  change cprojRatio c a x.1.2 ≠ 0 ∧ x.1.1 a = cprojRatio c a x.1.2 * x.1.1 c
  refine ⟨?_, ?_⟩
  · intro h0
    have h := cprojRatio_mul c a c hxc hxa
    rw [h0, zero_mul, cprojRatio_self c hxc] at h; exact zero_ne_one h
  · by_cases hac : a = c
    · subst hac; rw [cprojRatio_self a hxa, one_mul]
    · obtain ⟨d, rfl⟩ := Fin.exists_succAbove_eq hac
      rw [mul_comm]
      exact ((blowup_chart_iff b c hxc).mp x.2).1 d

lemma isPullback_fermatOm1_id :
    IsPullbackLineBundle (VarietyHom.id fermatVariety) fermatOm1 fermatOm1 :=
  ⟨fun a c x => fermatOm1.trans c a x,
    fun a c x hx =>
      let ⟨k, hk, P, Q, hQ, hPQ⟩ := fermatOm1.reg_trans c a x ⟨hx.2, hx.1⟩
      ⟨k, hk, P, Q, hQ, fun y hy => hPQ y ⟨⟨hy.1.2, hy.1.1⟩, hy.2⟩⟩,
    fun a c x hx => fermatOm1.trans_ne_zero c a x ⟨hx.2, hx.1⟩,
    fun a₁ a₂ c x ⟨⟨ha₁, ha₂⟩, hc⟩ =>
      (fermatOm1.trans_cocycle c a₁ a₂ x ⟨⟨hc, ha₁⟩, ha₂⟩).trans (mul_comm _ _),
    fun a c₁ c₂ x ⟨ha, hc₁, hc₂⟩ =>
      (fermatOm1.trans_cocycle c₁ c₂ a x ⟨⟨hc₁, hc₂⟩, ha⟩).trans (mul_comm _ _)⟩

lemma diffOn_div {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E → ℂ} {s : Set E} (hf : DifferentiableOn ℂ f s) (hg : DifferentiableOn ℂ g s)
    (h0 : ∀ x ∈ s, g x ≠ 0) : DifferentiableOn ℂ (fun x => f x / g x) s := fun x hx =>
  by
    have h : (fun y => f y / g y) = fun y => f y * (g y)⁻¹ := funext fun y => div_eq_mul_inv _ _
    rw [h]
    exact (hf x hx).mul ((hg x hx).inv (h0 x hx))

lemma diff_cons_left (u : CAff 3) : Differentiable ℂ (fun ζ : ℂ => (Fin.cons ζ u : CAff 4)) :=
  differentiable_pi.mpr fun k => by
    fin_cases k
    · exact differentiable_id
    · exact differentiable_const (u 0)
    · exact differentiable_const (u 1)
    · exact differentiable_const (u 2)

lemma diff_cons_pair : Differentiable ℂ (fun p : CAff 3 × ℂ => (Fin.cons p.2 p.1 : CAff 4)) :=
  differentiable_pi.mpr fun k => by
    fin_cases k
    · exact differentiable_snd
    · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 0).differentiable).comp
        differentiable_fst
    · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 1).differentiable).comp
        differentiable_fst
    · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 2).differentiable).comp
        differentiable_fst

/-! ### 3b. The Grauert contractions `π_b : X_b^an → Z_b` (`π_{b*} 𝒪_{X_b^an} ≅ 𝒪_{Z_b}`)
via circle-integral Weierstrass division, residue Lagrange interpolation, and Hartogs extension -/

/-- General parametric holomorphicity of a 1D complex circle integral `u ↦ ∮_{|ζ - c| = R} F u ζ
dζ`
when `(u, ζ) ↦ F u ζ` is jointly holomorphic on `U ×ˢ V` around `sphere c |R|`. -/
lemma differentiableOn_circleIntegral_param {n : ℕ} {U : Set (CAff n)} (hU : IsOpen U)
    {V : Set ℂ} (hV : IsOpen V) (c : ℂ) (R : ℝ) (hsph : Metric.sphere c |R| ⊆ V)
    (F : CAff n → ℂ → ℂ) (hF : DifferentiableOn ℂ (fun p : CAff n × ℂ => F p.1 p.2) (U ×ˢ V)) :
    DifferentiableOn ℂ (fun u : CAff n => circleIntegral (F u) c R) U := by
  intro u₀ hu₀
  refine DifferentiableAt.differentiableWithinAt ?_
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU u₀ hu₀
  let r : ℝ := δ / 2
  have hr : 0 < r := half_pos hδ
  have hcb_sub : Metric.closedBall u₀ r ⊆ U := fun u hu =>
    hball (lt_of_le_of_lt (Metric.mem_closedBall.mp hu) (half_lt_self hδ))
  let G : CAff n × ℂ → ℂ := fun p => F p.1 p.2
  have hGopen : IsOpen (U ×ˢ V) := hU.prod hV
  have hGcd : ContDiffOn ℂ 2 G (U ×ˢ V) := contDiffOn_of_holomorphic hGopen hF
  have hcont_fd : ContinuousOn (fderiv ℂ G) (U ×ˢ V) :=
    hGcd.continuousOn_fderiv_of_isOpen hGopen (by norm_num)
  let K : Set (CAff n × ℂ) := Metric.closedBall u₀ r ×ˢ Metric.sphere c |R|
  have hKcomp : IsCompact K := (isCompact_closedBall u₀ r).prod (isCompact_sphere c |R|)
  have hKsub : K ⊆ U ×ˢ V := Set.prod_mono hcb_sub hsph
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ p ∈ K, ‖fderiv ℂ G p‖ ≤ B := by
    rcases K.eq_empty_or_nonempty with he | hne
    · exact ⟨0, fun p hp => absurd (he ▸ hp) (Set.notMem_empty p)⟩
    · obtain ⟨pmax, hpmax, hmax⟩ := hKcomp.exists_isMaxOn hne
        (continuous_norm.comp_continuousOn (hcont_fd.mono hKsub))
      exact ⟨‖fderiv ℂ G pmax‖, fun p hp => hmax hp⟩
  let inlCLM : CAff n →L[ℂ] CAff n × ℂ := ContinuousLinearMap.inl ℂ (CAff n) ℂ
  let H : CAff n → ℝ → ℂ := fun u θ => deriv (circleMap c R) θ • F u (circleMap c R θ)
  let H' : CAff n → ℝ → (CAff n →L[ℂ] ℂ) := fun u θ =>
    deriv (circleMap c R) θ • (fderiv ℂ G (u, circleMap c R θ)).comp inlCLM
  have hcmap_mem : ∀ θ : ℝ, circleMap c R θ ∈ Metric.sphere c |R| :=
    fun θ => circleMap_mem_sphere' c R θ
  have hderiv_norm : ∀ θ : ℝ, ‖deriv (circleMap c R) θ‖ = |R| := fun θ => by
    rw [deriv_circleMap, norm_mul, norm_circleMap_zero, Complex.norm_I, mul_one]
  have hH_cont : ∀ u ∈ U, Continuous (H u) := fun u hu => by
    refine Continuous.mul ?_ ?_
    · rw [show deriv (circleMap c R) =
          fun θ => circleMap 0 R θ * Complex.I from funext (deriv_circleMap c R)]
      exact (continuous_circleMap 0 R).mul continuous_const
    · have hcontG : ContinuousOn G (U ×ˢ V) := hGcd.continuousOn
      exact hcontG.comp_continuous
        (continuous_const.prodMk (continuous_circleMap c R))
        fun θ => ⟨hu, hsph (hcmap_mem θ)⟩
  have hH'_cont : Continuous (H' u₀) := by
    refine Continuous.smul (f := fun θ : ℝ => deriv (circleMap c R) θ)
      (g := fun θ : ℝ => (fderiv ℂ G (u₀, circleMap c R θ)).comp inlCLM) ?_ ?_
    · rw [show deriv (circleMap c R) =
          fun θ => circleMap 0 R θ * Complex.I from funext (deriv_circleMap c R)]
      exact (continuous_circleMap 0 R).mul continuous_const
    · have hcomp : Continuous (fun θ : ℝ => fderiv ℂ G (u₀, circleMap c R θ)) :=
        hcont_fd.comp_continuous
          (continuous_const.prodMk (continuous_circleMap c R))
          fun θ => ⟨hu₀, hsph (hcmap_mem θ)⟩
      exact (ContinuousLinearMap.compL ℂ (CAff n) (CAff n × ℂ) ℂ).flip inlCLM |>.continuous.comp
        hcomp
  have hhas : ∀ u ∈ Metric.ball u₀ r, ∀ θ : ℝ, HasFDerivAt (fun x => H x θ) (H' u θ) u := by
    intro u hu θ
    have hp : (u, circleMap c R θ) ∈ U ×ˢ V :=
      ⟨hcb_sub (Metric.ball_subset_closedBall hu), hsph (hcmap_mem θ)⟩
    have hGd : HasFDerivAt G (fderiv ℂ G (u, circleMap c R θ)) (u, circleMap c R θ) :=
      (hF.differentiableAt (hGopen.mem_nhds hp)).hasFDerivAt
    have hinl : HasFDerivAt (fun x : CAff n => (x, circleMap c R θ)) inlCLM u :=
      (hasFDerivAt_id u).prodMk (hasFDerivAt_const (circleMap c R θ) u)
    exact (hGd.comp u hinl).const_smul (deriv (circleMap c R) θ)
  have hbound : ∀ u ∈ Metric.ball u₀ r, ∀ θ : ℝ, ‖H' u θ‖ ≤ |R| * B * ‖inlCLM‖ := by
    intro u hu θ
    have hpK : (u, circleMap c R θ) ∈ K := ⟨Metric.ball_subset_closedBall hu, hcmap_mem θ⟩
    calc
      ‖H' u θ‖ = ‖deriv (circleMap c R) θ‖ *
          ‖(fderiv ℂ G (u, circleMap c R θ)).comp inlCLM‖ := norm_smul _ _
      _ ≤ |R| * (‖fderiv ℂ G (u, circleMap c R θ)‖ * ‖inlCLM‖) := by
          rw [hderiv_norm]
          exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (abs_nonneg R)
      _ ≤ |R| * (B * ‖inlCLM‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hB _ hpK) (ContinuousLinearMap.opNorm_nonneg _))
            (abs_nonneg R)
      _ = |R| * B * ‖inlCLM‖ := (mul_assoc _ _ _).symm
  have hres' : HasFDerivAt (fun u : CAff n => ∫ θ in Set.Ioc 0 (2 * Real.pi), H u θ)
      (∫ θ in Set.Ioc 0 (2 * Real.pi), H' u₀ θ) u₀ :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le
      (μ := MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi)))
      (Metric.ball_mem_nhds u₀ hr)
      (Filter.eventually_of_mem (Metric.ball_mem_nhds u₀ hr) fun u hu =>
        (hH_cont u (hcb_sub (Metric.ball_subset_closedBall hu))).aestronglyMeasurable)
      ((hH_cont u₀ hu₀).integrableOn_Ioc)
      hH'_cont.aestronglyMeasurable
      (MeasureTheory.ae_of_all _ fun θ u hu => hbound u hu θ)
      (MeasureTheory.integrableOn_const (hs := by
          rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
      (MeasureTheory.ae_of_all _ fun θ u hu => hhas u hu θ)
  have heq : (fun u : CAff n => circleIntegral (F u) c R) =
      fun u => ∫ θ in Set.Ioc 0 (2 * Real.pi), H u θ := by
    ext u
    simp only [circleIntegral, H, intervalIntegral.integral_of_le Real.two_pi_pos.le]
  rw [heq]
  exact hres'.differentiableAt

/-! #### Stalk evaluation and the contraction morphism `blowdownHom b : X_b^an → Z_b` -/

noncomputable def evalHolGermAt (z : CAff 4) : holGermSubalgebra 4 z →ₐ[ℂ] ℂ where
  toFun γ := Filter.Germ.liftOn γ.1 (fun f => f z) (fun _ _ h => h.eq_of_nhds)
  map_one' := rfl
  map_mul' a b := by
    rcases a with ⟨a, _⟩; rcases b with ⟨b, _⟩
    change Filter.Germ.liftOn (a * b) (fun f => f z) _ =
      Filter.Germ.liftOn a (fun f => f z) _ * Filter.Germ.liftOn b (fun f => f z) _
    exact Filter.Germ.inductionOn₂ a b fun _ _ => rfl
  map_zero' := rfl
  map_add' a b := by
    rcases a with ⟨a, _⟩; rcases b with ⟨b, _⟩
    change Filter.Germ.liftOn (a + b) (fun f => f z) _ =
      Filter.Germ.liftOn a (fun f => f z) _ + Filter.Germ.liftOn b (fun f => f z) _
    exact Filter.Germ.inductionOn₂ a b fun _ _ => rfl
  commutes' _ := rfl

noncomputable def evalModelStalk (b : Bool) (z : CAff 4) (hz : singFun b z = 0) :
    ModelStalk isOpen_univ (differentiableOn_singFun b) z (Set.mem_univ z) →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ
    (modelIdeal isOpen_univ (differentiableOn_singFun b) z (Set.mem_univ z))
    (evalHolGermAt z) fun γ hγ => by
      refine Submodule.span_induction (fun x hx => ?_) rfl
        (fun _ _ _ _ h1 h2 => by rw [map_add, h1, h2, add_zero])
        (fun a _ _ h1 => by change evalHolGermAt z (a * _) = 0; rw [map_mul, h1, mul_zero]) hγ
      rcases hx with ⟨_, rfl⟩
      exact hz

lemma evalModelStalk_mk (b : Bool) (z : CAff 4) (hz : singFun b z = 0)
    (g : CAff 4 → ℂ) {Ω : Set (CAff 4)} (hΩ : IsOpen Ω) (hg : DifferentiableOn ℂ g Ω)
    (hzΩ : z ∈ Ω) :
    evalModelStalk b z hz
      (mkModelStalk isOpen_univ (differentiableOn_singFun b) g hΩ hg z (Set.mem_univ z) hzΩ) =
      g z := rfl

abbrev SingCarrier (b : Bool) : Type :=
  ModelCarrier (Set.univ : Set (CAff 4)) (fun _ : Fin 1 => singFun b)

def blowdownBase (b : Bool) (x : BlowupCarrier b) : SingCarrier b :=
  ⟨x.1.1, Set.mem_univ x.1.1, fun _ => blowup_singFun_eq_zero x⟩

lemma continuous_blowdownBase (b : Bool) : Continuous (blowdownBase b) :=
  Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _

lemma differentiable_blowupRawFst (i : Fin 4) :
    Differentiable ℂ (fun y : CAff 4 => (blowupRawFromAff i y).1) := by
  refine differentiable_pi.mpr fun k => ?_
  by_cases hki : k = i
  · subst hki
    have hfn : (fun y : CAff 4 => (blowupRawFromAff k y).1 k) = fun y => y 0 := by
      ext y; simp [blowupRawFromAff]
    rw [hfn]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) 0).differentiable
  · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hki
    have hfn : (fun y : CAff 4 => (blowupRawFromAff i y).1 (i.succAbove a)) =
        fun y => y 0 * y a.succ := by
      ext y; simp [blowupRawFromAff, Fin.tail]
    rw [hfn]
    exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) 0).differentiable).mul
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) a.succ).differentiable)

/-- The holomorphic contraction morphism `π_b : X_b^an → Z_b` (`(z, [u]) ↦ z`). -/
noncomputable def blowdownHom (b : Bool) :
    CSheafHom (blowupVariety b).analytify (singSpace b).space where
  toFun := blowdownBase b
  continuous_toFun := continuous_blowdownBase b
  app W :=
    { toFun := fun σ =>
        ⟨fun x => evalModelStalk b x.1.1.1 (blowup_singFun_eq_zero x.1)
          (σ.1 ⟨blowdownBase b x.1, x.2⟩),
         fun x₀ i hxi => by
           obtain ⟨Ω, hΩ, g, hg, hz₀, hgs⟩ := σ.2 ⟨blowdownBase b x₀.1, x₀.2⟩
           let rawF : CAff 4 → CAff 4 := fun y => (blowupRawFromAff i y).1
           have hraw_eq : ∀ x : BlowupCarrier b, x ∈ blowupDom b i →
               rawF (blowupToAff b i x) = x.1.1 := fun x hx =>
             congrArg Prod.fst (blowupRawFromAff_toAff b i hx)
           refine ⟨rawF ⁻¹' Ω, g ∘ rawF,
             hΩ.preimage (differentiable_blowupRawFst i).continuous,
             by change rawF (blowupToAff b i x₀.1) ∈ Ω; rwa [hraw_eq x₀.1 hxi],
             hg.comp (differentiable_blowupRawFst i).differentiableOn (fun _ hy => hy),
             fun x hx hy => ?_⟩
           have hxΩ : x.1.1.1 ∈ Ω := by rwa [← hraw_eq x.1 hx]
           have hgsx := hgs ⟨blowdownBase b x.1, x.2⟩ hxΩ
           change evalModelStalk b x.1.1.1 _ (σ.1 ⟨blowdownBase b x.1, x.2⟩) = _
           rw [hgsx]; change g x.1.1.1 = g (rawF (blowupToAff b i x.1))
           rw [hraw_eq x.1 hx]⟩

      map_one' := Subtype.ext rfl
      map_mul' := fun σ₁ σ₂ => Subtype.ext (funext fun x => map_mul _ _ _)
      map_zero' := Subtype.ext rfl
      map_add' := fun σ₁ σ₂ => Subtype.ext (funext fun x => map_add _ _ _)
      commutes' := fun _ => Subtype.ext rfl }
  naturality _ _ := Subtype.ext rfl

lemma isProperMap_blowdown (b : Bool) : IsProperMap (blowdownHom b).toFun := by
  have : T2Space (CProj 3) := t2Space_cproj 3
  have : CompactSpace (CProj 3) := compactSpace_cproj 3
  let emb : BlowupCarrier b → SingCarrier b × CProj 3 := fun x => (blowdownBase b x, x.1.2)
  have htop_emb : Topology.IsInducing emb := by
    have h1 : Topology.IsInducing
        ((fun p : SingCarrier b × CProj 3 => (p.1.1, p.2)) ∘ emb) :=
      Topology.IsInducing.subtypeVal
    have h2 : Topology.IsInducing (fun p : SingCarrier b × CProj 3 => (p.1.1, p.2)) :=
      Topology.IsInducing.subtypeVal.prodMap Topology.IsInducing.id
    exact Topology.IsInducing.of_comp (Continuous.subtype_mk (continuous_fst.comp
        continuous_subtype_val) _ |>.prodMk (continuous_snd.comp continuous_subtype_val))
            ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd) h1
  have hinj : Function.Injective emb := fun x₁ x₂ h =>
    Subtype.ext (Prod.ext (congrArg (fun p : SingCarrier b × CProj 3 => p.1.1) h)
      (congrArg (fun p : SingCarrier b × CProj 3 => p.2) h))
  have hrange : Set.range emb =
      (fun p : SingCarrier b × CProj 3 => (p.1.1, p.2)) ⁻¹' BlowupSet b := by
    ext ⟨w, q⟩
    constructor
    · rintro ⟨x, hx⟩; rw [← hx]; exact x.2
    · intro hmem; exact ⟨⟨(w.1, q), hmem⟩, rfl⟩
  have hcl : IsClosed (Set.range emb) := by
    rw [hrange]
    exact (isClosed_blowupSet b).preimage
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hce : Topology.IsClosedEmbedding emb := ⟨⟨htop_emb, hinj⟩, hcl⟩
  have hfst : IsProperMap (Prod.fst : SingCarrier b × CProj 3 → SingCarrier b) :=
    isProperMap_fst_of_compactSpace
  exact hfst.comp hce.isProperMap

noncomputable def blowupInvFun (b : Bool) (z : CAff 4) (hz0 : z ≠ 0) (hz : singFun b z = 0) :
    BlowupCarrier b :=
  ⟨(z, Quotient.mk (cprojSetoid 3) ⟨z, hz0⟩),
   (mem_blowupSet_mk b z ⟨z, hz0⟩).mpr ⟨1, (one_smul ℂ z).symm, by
     have h := hz
     rw [← one_smul ℂ z, singFun_smul_eq, one_pow, one_mul] at h
     exact h⟩⟩

lemma surjective_blowdown (b : Bool) : Function.Surjective (blowdownHom b).toFun := by
  intro w
  by_cases hw0 : w.1 = 0
  · obtain ⟨p₀⟩ := fermatVariety_nonempty
    exact ⟨(divInc b).toFun p₀, Subtype.ext hw0.symm⟩
  · exact ⟨blowupInvFun b w.1 hw0 (w.2.2 0), Subtype.ext rfl⟩

lemma preimage_origin_blowdown (b : Bool) :
    (blowdownHom b).toFun ⁻¹' {singOrigin b} = Set.range (divInc b).toFun := by
  rw [range_divInc]
  ext x
  exact ⟨fun hx => congrArg Subtype.val hx, fun hx => Subtype.ext hx⟩

lemma blowupInvFun_left_inv (b : Bool) {x : BlowupCarrier b} (hx0 : x.1.1 ≠ 0) :
    blowupInvFun b x.1.1 hx0 (blowup_singFun_eq_zero x) = x := by
  apply Subtype.ext
  refine Prod.ext rfl ?_
  rcases x with ⟨⟨z, q⟩, hx⟩
  dsimp only [blowupInvFun] at hx0 ⊢
  induction q using Quotient.inductionOn with
  | h u =>
    obtain ⟨s, hzs, _⟩ := (mem_blowupSet_mk b z u).mp hx
    have hs : s ≠ 0 := fun h0 => hx0 (by simp [hzs, h0])
    exact (cprojMk_eq_iff ⟨z, hx0⟩ u).mpr ⟨s, hs, hzs⟩

/-! #### Smoothness of `Z_b \ {0}` and local divisibility / ambient extension away from `0` -/

lemma exists_pderiv_singFun_ne_zero (b : Bool) {z : CAff 4} (hz0 : z ≠ 0)
    (hz : singFun b z = 0) :
    ∃ k : Fin 4, pderivFn k (singFun b) z ≠ 0 := by
  by_contra hall; push Not at hall
  have h : ∀ k : Fin 4, z k * pderivFn k (singFun b) z = 0 := fun k => by rw [hall k, mul_zero]
  have hprod : ∀ k : Fin 4, z k * (∏ j ∈ Finset.univ.erase k, z j) = ∏ j : Fin 4, z j :=
    fun k => Finset.mul_prod_erase Finset.univ z (Finset.mem_univ k)
  cases b
  · obtain ⟨k, hzk⟩ := Function.ne_iff.mp hz0
    have hk := hall k
    rw [pderiv_singFun] at hk
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hk
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hzk) hk
  · have hk3 : ∀ k : Fin 4, 3 * z k ^ 3 + ∏ j : Fin 4, z j = 0 := fun k => by
      have hk := h k
      rw [pderiv_singFun] at hk
      simp only [↓reduceIte, mul_add, hprod k] at hk
      linear_combination hk
    have hsum : 3 * (∑ k : Fin 4, z k ^ 3) + 4 * ∏ j : Fin 4, z j = 0 := by
      have := hk3 0; have := hk3 1; have := hk3 2; have := hk3 3
      rw [Fin.sum_univ_four]; linear_combination hk3 0 + hk3 1 + hk3 2 + hk3 3
    have hzf : (∑ k : Fin 4, z k ^ 3) + ∏ j : Fin 4, z j = 0 := by
      simpa [singFun] using hz
    have hp0 : (∏ j : Fin 4, z j) = 0 := by linear_combination hsum - 3 * hzf
    obtain ⟨k, hzk⟩ := Function.ne_iff.mp hz0
    have hzk3 := hk3 k
    rw [hp0, add_zero] at hzk3
    exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hzk) hzk3

/-- Smooth-locus divisibility: if `g` is holomorphic near `z₀ ∈ Z_b \ {0}` and vanishes on
`Z_b` near `z₀`, then `g` is divisible by `singFun b` in `𝒪_{ℂ^4, z₀}`. -/
lemma sing_smooth_dvd (b : Bool) {z₀ : CAff 4} (hz₀0 : z₀ ≠ 0) (hz₀ : singFun b z₀ = 0)
    {Ω : Set (CAff 4)} (hΩ : IsOpen Ω) (hz₀Ω : z₀ ∈ Ω) {g : CAff 4 → ℂ}
    (hg : DifferentiableOn ℂ g Ω) (hvan : ∀ z ∈ Ω, singFun b z = 0 → g z = 0) :
    mkModelStalk isOpen_univ (differentiableOn_singFun b) g hΩ hg z₀ (Set.mem_univ z₀) hz₀Ω =
      0 := by
  obtain ⟨k, hk⟩ := exists_pderiv_singFun_ne_zero b hz₀0 hz₀
  let Φ : CAff 4 → CAff 4 := fun y => Function.update y k (singFun b y)
  have hΦ_diff : Differentiable ℂ Φ := by
    refine differentiable_pi.mpr fun j => ?_
    by_cases hjk : j = k
    · subst hjk
      have : (fun y : CAff 4 => Φ y j) = singFun b := funext fun y => Function.update_self j _ y
      rw [this]; exact differentiable_singFun b
    · have : (fun y : CAff 4 => Φ y j) = fun y => y j :=
        funext fun y => Function.update_of_ne hjk _ y
      rw [this]
      exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) j).differentiable
  have hΦ_cd : ContDiff ℂ (⊤ : ℕ∞) Φ :=
    contDiffOn_univ.mp (contDiffOn_of_holomorphic isOpen_univ hΦ_diff.differentiableOn)
  let df : CAff 4 →L[ℂ] ℂ := fderiv ℂ (singFun b) z₀
  have hdf_k : df (Pi.single k 1) = pderivFn k (singFun b) z₀ := rfl
  let L : CAff 4 →L[ℂ] CAff 4 := ContinuousLinearMap.pi fun j =>
    if j = k then df else ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) j
  have hΦ_fd : HasFDerivAt Φ L z₀ := by
    refine hasFDerivAt_pi.mpr fun j => ?_
    by_cases hjk : j = k
    · subst hjk
      change HasFDerivAt _ (if j = j then df else _) z₀; rw [if_pos rfl]
      have : (fun y : CAff 4 => Φ y j) = singFun b := funext fun y => Function.update_self j _ y
      rw [this]; exact (differentiable_singFun b z₀).hasFDerivAt
    · change HasFDerivAt _ (if j = k then df else _) z₀; rw [if_neg hjk]
      have : (fun y : CAff 4 => Φ y j) = fun y => y j :=
        funext fun y => Function.update_of_ne hjk _ y
      rw [this]
      exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) j).hasFDerivAt
  have hdf_decomp : ∀ v : CAff 4,
      df v = pderivFn k (singFun b) z₀ * v k +
        ∑ j ∈ Finset.univ.erase k, df (Pi.single j 1) * v j := fun v => by
    have hv : v = ∑ j : Fin 4, v j • Pi.single j (1 : ℂ) := by
      ext m; simp [Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    simp [map_smul, smul_eq_mul, hdf_k, mul_comm]
  let restCLM : CAff 4 →L[ℂ] ℂ :=
    ∑ j ∈ Finset.univ.erase k,
      df (Pi.single j 1) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) j
  let Linv : CAff 4 →L[ℂ] CAff 4 := ContinuousLinearMap.pi fun j =>
    if j = k then
      (pderivFn k (singFun b) z₀)⁻¹ •
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) k - restCLM)
    else ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) j
  let Lequiv : CAff 4 ≃L[ℂ] CAff 4 := ContinuousLinearEquiv.equivOfInverse L Linv
    (fun v => by
      ext j
      by_cases hjk : j = k
      · subst hjk
        have hLi : Linv (L v) j = (pderivFn j (singFun b) z₀)⁻¹ *
            (L v j - ∑ m ∈ Finset.univ.erase j, df (Pi.single m 1) * L v m) := by
          simp [Linv, restCLM]
        rw [hLi]
        have hLj : L v j = df v := by simp [L]
        have hsum : (∑ m ∈ Finset.univ.erase j, df (Pi.single m 1) * L v m) =
            ∑ m ∈ Finset.univ.erase j, df (Pi.single m 1) * v m :=
          Finset.sum_congr rfl fun m hm => by simp [L, Finset.ne_of_mem_erase hm]
        rw [hLj, hsum, hdf_decomp v, add_sub_cancel_right, inv_mul_cancel_left₀ hk]
      · simp [Linv, L, hjk])
    (fun w => by
      ext j
      by_cases hjk : j = k
      · subst hjk
        simp only [L, Linv, ContinuousLinearMap.pi_apply, ↓reduceIte]
        rw [hdf_decomp]
        have hsum : (∑ m ∈ Finset.univ.erase j, df (Pi.single m 1) * (Linv w m)) =
            restCLM w := by
          simp only [restCLM, sum_apply, smul_apply,
            ContinuousLinearMap.proj_apply, smul_eq_mul]
          exact Finset.sum_congr rfl fun m hm => by
            simp [Linv, Finset.ne_of_mem_erase hm]
        rw [hsum]
        simp only [ContinuousLinearMap.pi_apply, ↓reduceIte,
          smul_apply, sub_apply,
          ContinuousLinearMap.proj_apply, smul_eq_mul]
        rw [mul_inv_cancel_left₀ hk, sub_add_cancel]
      · simp [L, Linv, hjk])
  have hstrict : HasStrictFDerivAt Φ (Lequiv : CAff 4 →L[ℂ] CAff 4) z₀ :=
    hΦ_cd.contDiffAt.hasStrictFDerivAt' hΦ_fd (by norm_num)
  let φ := hstrict.toOpenPartialHomeomorph Φ
  have hz₀_src : z₀ ∈ φ.source := hstrict.mem_toOpenPartialHomeomorph_source
  let t₀ : CAff 4 := Φ z₀
  have ht₀k : t₀ k = 0 := by simp [t₀, Φ, hz₀]
  have ht₀_tgt : t₀ ∈ φ.target := hstrict.image_mem_toOpenPartialHomeomorph_target
  -- Shrink to an open sub-neighborhood `tg` where `fderiv ℂ Φ (φ.symm t)` is invertible!
  have hsymm_diff : DifferentiableOn ℂ φ.symm
      {t ∈ φ.target | pderivFn k (singFun b) (φ.symm t) ≠ 0} := by
    intro t ⟨ht, hkt⟩
    let y := φ.symm t
    let dfy : CAff 4 →L[ℂ] ℂ := fderiv ℂ (singFun b) y
    let Ly : CAff 4 →L[ℂ] CAff 4 := ContinuousLinearMap.pi fun j =>
      if j = k then dfy else ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) j
    have hy_fd : HasFDerivAt Φ Ly y := by
      refine hasFDerivAt_pi.mpr fun j => ?_
      by_cases hjk : j = k
      · subst hjk; change HasFDerivAt _ (if j = j then dfy else _) y; rw [if_pos rfl]
        have : (fun x : CAff 4 => Φ x j) = singFun b := funext fun x => Function.update_self j _ x
        rw [this]; exact (differentiable_singFun b y).hasFDerivAt
      · change HasFDerivAt _ (if j = k then dfy else _) y; rw [if_neg hjk]
        have : (fun x : CAff 4 => Φ x j) = fun x => x j :=
            funext fun x => Function.update_of_ne hjk _ x
        rw [this]; exact (ContinuousLinearMap.proj (R := ℂ) (φ :=
            fun _ : Fin 4 => ℂ) j).hasFDerivAt
    have hdec : ∀ v : CAff 4, dfy v = pderivFn k (singFun b) y * v k +
        ∑ m ∈ Finset.univ.erase k, dfy (Pi.single m 1) * v m := fun v => by
      have hv : v = ∑ m : Fin 4, v m • Pi.single m (1 : ℂ) := by ext m; simp [Pi.single_apply]
      conv_lhs => rw [hv]; rw [map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      simp [map_smul, smul_eq_mul, pderivFn, dfy, mul_comm]
    let rC : CAff 4 →L[ℂ] ℂ := ∑ m ∈ Finset.univ.erase k,
      dfy (Pi.single m 1) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) m
    let Lyi : CAff 4 →L[ℂ] CAff 4 := ContinuousLinearMap.pi fun j =>
      if j = k then (pderivFn k (singFun b) y)⁻¹ •
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) k - rC)
      else ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) j
    let Lye : CAff 4 ≃L[ℂ] CAff 4 := ContinuousLinearEquiv.equivOfInverse Ly Lyi
      (fun v => by
        ext j; by_cases hjk : j = k
        · subst hjk
          have hLyi : Lyi (Ly v) j = (pderivFn j (singFun b) (φ.symm t))⁻¹ *
              (Ly v j - ∑ m ∈ Finset.univ.erase j, dfy (Pi.single m 1) * Ly v m) := by
            simp only [Lyi, rC, ContinuousLinearMap.pi_apply, ↓reduceIte, smul_apply, sub_apply,
              sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]; rfl
          have hLyj : Ly v j = dfy v := by simp [Ly]
          have hs : (∑ m ∈ Finset.univ.erase j, dfy (Pi.single m 1) * Ly v m) =
              ∑ m ∈ Finset.univ.erase j, dfy (Pi.single m 1) * v m :=
            Finset.sum_congr rfl fun m hm => by simp [Ly, Finset.ne_of_mem_erase hm]
          have hdp : pderivFn j (singFun b) y = pderivFn j (singFun b) (φ.symm t) := rfl
          rw [hLyi, hLyj, hs, hdec v, add_sub_cancel_right, hdp, inv_mul_cancel_left₀ hkt]
        · simp [Lyi, Ly, hjk])
      (fun w => by
        ext j; by_cases hjk : j = k
        · subst hjk
          have hLyj : Ly (Lyi w) j = dfy (Lyi w) := by simp [Ly]
          rw [hLyj, hdec]
          have hs : (∑ m ∈ Finset.univ.erase j, dfy (Pi.single m 1) * Lyi w m) = rC w := by
            simp only [rC, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
            exact Finset.sum_congr rfl fun m hm => by simp [Lyi, Finset.ne_of_mem_erase hm]
          have hLyij : Lyi w j = (pderivFn j (singFun b) (φ.symm t))⁻¹ * (w j - rC w) := by
            simp only [Lyi, ContinuousLinearMap.pi_apply, ↓reduceIte, smul_apply, sub_apply,
              ContinuousLinearMap.proj_apply, smul_eq_mul]; rfl
          change pderivFn j (singFun b) (φ.symm t) * Lyi w j + _ = w j
          rw [hs, hLyij, mul_inv_cancel_left₀ hkt, sub_add_cancel]
        · simp [Ly, Lyi, hjk])
    have hsty : HasStrictFDerivAt φ (Lye : CAff 4 →L[ℂ] CAff 4) (φ.symm t) :=
      hΦ_cd.contDiffAt.hasStrictFDerivAt' hy_fd (by norm_num)
    exact (φ.hasStrictFDerivAt_symm ht hsty).differentiableAt.differentiableWithinAt
  have hpd_open : IsOpen (Ω ∩ {y : CAff 4 | pderivFn k (singFun b) y ≠ 0}) := by
    have hcd : Continuous (pderivFn k (singFun b)) := by
      have hc := hΦ_cd; have := differentiable_singFun b
      exact (contDiffOn_of_holomorphic (n := 2) isOpen_univ
        (differentiable_singFun b).differentiableOn |> fun h =>
        ((ContinuousLinearMap.apply ℂ ℂ (Pi.single k (1 : ℂ)) :
          (CAff 4 →L[ℂ] ℂ) →L[ℂ] ℂ).continuous.comp
          (h.continuousOn_fderiv_of_isOpen isOpen_univ (by norm_num) |> continuousOn_univ.mp)))
    exact hΩ.inter (isOpen_ne.preimage hcd)
  have hVopen : IsOpen (φ.target ∩ φ.symm ⁻¹' (Ω ∩ {y | pderivFn k (singFun b) y ≠ 0})) :=
    φ.continuousOn_invFun.isOpen_inter_preimage φ.open_target hpd_open
  have ht₀V : t₀ ∈ φ.target ∩ φ.symm ⁻¹' (Ω ∩ {y | pderivFn k (singFun b) y ≠ 0}) := by
    refine ⟨ht₀_tgt, ?_⟩
    have hli : φ.symm t₀ = z₀ := φ.left_inv hz₀_src
    show φ.symm t₀ ∈ Ω ∩ {y | pderivFn k (singFun b) y ≠ 0}
    rw [hli]; exact ⟨hz₀Ω, hk⟩
  obtain ⟨r, hr, hballV⟩ := Metric.isOpen_iff.mp hVopen t₀ ht₀V
  let G : CAff 4 → ℂ := g ∘ φ.symm
  have hG_diff : DifferentiableOn ℂ G (Metric.ball t₀ r) :=
    hg.comp (hsymm_diff.mono fun t ht => ⟨(hballV ht).1, (hballV ht).2.2⟩)
      fun t ht => (hballV ht).2.1
  have hG_van : ∀ t ∈ Metric.ball t₀ r, t k = 0 → G t = 0 := by
    intro t ht htk
    refine hvan (φ.symm t) (hballV ht).2.1 ?_
    have hmap : Φ (φ.symm t) = t := φ.right_inv (hballV ht).1
    have := congrFun hmap k
    simpa [Φ, htk] using this
  -- 1D Cauchy quotient on `Metric.ball t₀ (r / 2)` with circle `|ζ| = 3 * r / 4`!
  let R : ℝ := 3 * r / 4
  have hR_pos : 0 < R := by simp only [R]; linarith
  have hR_lt : R < r := by simp only [R]; linarith
  let Q : CAff 4 → ℂ := fun t =>
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      circleIntegral (fun ζ => G (Function.update t k ζ) / (ζ * (ζ - t k))) 0 R
  have hupd_mem : ∀ t ∈ Metric.ball t₀ (r / 2), ∀ ζ : ℂ, ‖ζ‖ < r →
      Function.update t k ζ ∈ Metric.ball t₀ r := by
    intro t ht ζ hζ
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    intro j
    by_cases hjk : j = k
    · subst hjk; simpa [ht₀k] using hζ
    · rw [Function.update_of_ne hjk]
      exact lt_trans ((dist_pi_lt_iff (half_pos hr)).mp (Metric.mem_ball.mp ht) j)
        (half_lt_self hr)
  have hQ_diff : DifferentiableOn ℂ Q (Metric.ball t₀ (r / 2)) := by
    refine DifferentiableOn.const_mul ?_ _
    let Vζ : Set ℂ := {ζ : ℂ | r / 2 < ‖ζ‖ ∧ ‖ζ‖ < r}
    have hVζ : IsOpen Vζ :=
      (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
    have hsph : Metric.sphere (0 : ℂ) |R| ⊆ Vζ := fun ζ hζ => by
      rw [mem_sphere_zero_iff_norm, abs_of_pos hR_pos] at hζ
      exact ⟨by simp only [R] at *; linarith, by simp only [R] at *; linarith⟩
    refine differentiableOn_circleIntegral_param Metric.isOpen_ball hVζ 0 R hsph _ ?_
    have hupd_d : Differentiable ℂ (fun p : CAff 4 × ℂ => Function.update p.1 k p.2) := by
      refine differentiable_pi.mpr fun j => ?_
      by_cases hjk : j = k
      · subst hjk
        have : (fun p : CAff 4 × ℂ => Function.update p.1 j p.2 j) = Prod.snd :=
          funext fun p => Function.update_self j p.2 p.1
        rw [this]; exact differentiable_snd
      · have : (fun p : CAff 4 × ℂ => Function.update p.1 k p.2 j) = fun p => p.1 j :=
          funext fun p => Function.update_of_ne hjk p.2 p.1
        rw [this]
        exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) j).differentiable).comp
          differentiable_fst
    have hnum : DifferentiableOn ℂ (fun p : CAff 4 × ℂ => G (Function.update p.1 k p.2))
        (Metric.ball t₀ (r / 2) ×ˢ Vζ) :=
      hG_diff.comp hupd_d.differentiableOn fun p hp => hupd_mem p.1 hp.1 p.2 hp.2.2
    have htk_d : Differentiable ℂ (fun p : CAff 4 × ℂ => p.1 k) :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) k).differentiable).comp
        differentiable_fst
    have hden : DifferentiableOn ℂ (fun p : CAff 4 × ℂ => p.2 * (p.2 - p.1 k))
        (Metric.ball t₀ (r / 2) ×ˢ Vζ) :=
      (differentiable_snd.mul (differentiable_snd.sub htk_d)).differentiableOn
    refine diffOn_div hnum hden fun p hp => mul_ne_zero ?_ ?_
    · exact norm_pos_iff.mp (by linarith [hp.2.1])
    · show p.2 - p.1 k ≠ 0
      refine sub_ne_zero.mpr fun heq => ?_
      have htk_lt : ‖p.1 k‖ < r / 2 := by
        simpa [ht₀k] using (dist_pi_lt_iff (half_pos hr)).mp (Metric.mem_ball.mp hp.1) k
      have h21 : r / 2 < ‖p.2‖ := hp.2.1; rw [heq] at h21; linarith

  have hG_eq : ∀ t ∈ Metric.ball t₀ (r / 2), G t = t k * Q t := by
    intro t ht
    have hslice : DifferentiableOn ℂ (fun ζ : ℂ => G (Function.update t k ζ))
        (Metric.ball 0 r) := by
      have hupd1 : Differentiable ℂ (fun ζ : ℂ => Function.update t k ζ) := by
        refine differentiable_pi.mpr fun j => ?_
        by_cases hjk : j = k
        · subst hjk
          have : (fun ζ : ℂ => Function.update t j ζ j) = id :=
            funext fun ζ => Function.update_self j ζ t
          rw [this]; exact differentiable_id
        · have : (fun ζ : ℂ => Function.update t k ζ j) = fun _ => t j :=
            funext fun ζ => Function.update_of_ne hjk ζ t
          rw [this]; exact differentiable_const _
      exact hG_diff.comp hupd1.differentiableOn fun ζ hζ =>
        hupd_mem t ht ζ (by simpa using Metric.mem_ball.mp hζ)
    have hdc : DiffContOnCl ℂ (fun ζ : ℂ => G (Function.update t k ζ)) (Metric.ball 0 R) :=
      (hslice.mono (by
        rw [closure_ball 0 (ne_of_gt hR_pos)]
        exact Metric.closedBall_subset_ball hR_lt)).diffContOnCl
    have htk_in : t k ∈ Metric.ball (0 : ℂ) R := by
      have h1 : ‖t k‖ < r / 2 := by
        simpa [ht₀k] using (dist_pi_lt_iff (half_pos hr)).mp (Metric.mem_ball.mp ht) k
      rw [Metric.mem_ball, dist_zero_right]; linarith [show R = 3 * r / 4 from rfl]
    have h0_in : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R := Metric.mem_ball_self hR_pos
    have hc1 := hdc.circleIntegral_sub_inv_smul htk_in
    have hc0 := hdc.circleIntegral_sub_inv_smul h0_in
    have hG0 : G (Function.update t k 0) = 0 :=
      hG_van _ (hupd_mem t ht 0 (by simpa using hr)) (Function.update_self k 0 t)
    have htu : G (Function.update t k (t k)) = G t := by rw [Function.update_eq_self]
    rw [htu] at hc1
    rw [hG0] at hc0
    have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hdiff : circleIntegral (fun ζ => (ζ - t k)⁻¹ • G (Function.update t k ζ)) 0 R -
        circleIntegral (fun ζ => (ζ - 0)⁻¹ • G (Function.update t k ζ)) 0 R =
        (2 * (Real.pi : ℂ) * Complex.I) * G t := by
      rw [hc1, hc0, smul_zero, sub_zero, smul_eq_mul]
    have hint1 : CircleIntegrable (fun ζ => (ζ - t k)⁻¹ • G (Function.update t k ζ)) 0 R := by
      refine ContinuousOn.circleIntegrable (le_of_lt hR_pos) ?_
      refine ContinuousOn.mul ?_ ?_
      · exact (continuousOn_id.sub continuousOn_const).inv₀ fun ζ hζ (h0 : ζ - _ = 0) => by
          rw [sub_eq_zero] at h0
          rw [mem_sphere_zero_iff_norm, h0] at hζ
          exact ne_of_lt (by simpa using Metric.mem_ball.mp htk_in) hζ
      · exact hslice.continuousOn.mono fun ζ hζ => by
          rw [mem_sphere_zero_iff_norm] at hζ
          rw [Metric.mem_ball, dist_zero_right, hζ]; exact hR_lt
    have hint0 : CircleIntegrable (fun ζ => (ζ - 0)⁻¹ • G (Function.update t k ζ)) 0 R := by
      refine ContinuousOn.circleIntegrable (le_of_lt hR_pos) ?_
      refine ContinuousOn.mul ?_ ?_
      · exact (continuousOn_id.sub continuousOn_const).inv₀ fun ζ hζ (h0 : ζ - _ = 0) => by
          rw [sub_zero] at h0
          rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hζ
          linarith
      · exact hslice.continuousOn.mono fun ζ hζ => by
          rw [mem_sphere_zero_iff_norm] at hζ
          rw [Metric.mem_ball, dist_zero_right, hζ]; exact hR_lt
    rw [← circleIntegral.integral_sub hint1 hint0] at hdiff
    have hcongr : circleIntegral
        ((fun ζ => (ζ - t k)⁻¹ • G (Function.update t k ζ)) -
          (fun ζ => (ζ - 0)⁻¹ • G (Function.update t k ζ))) 0 R =
        t k * circleIntegral (fun ζ => G (Function.update t k ζ) / (ζ * (ζ - t k))) 0 R := by
      rw [← circleIntegral.integral_const_mul]
      refine circleIntegral.integral_congr (le_of_lt hR_pos) fun ζ hζ => ?_
      have hζ0 : ζ ≠ 0 := fun h0 => by
        rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hζ; linarith
      have hζt : ζ - t k ≠ 0 := fun h0 => by
        rw [sub_eq_zero] at h0
        rw [mem_sphere_zero_iff_norm, h0] at hζ
        exact ne_of_lt (by simpa using Metric.mem_ball.mp htk_in) hζ
      simp only [Pi.sub_apply, smul_eq_mul, sub_zero]
      field_simp [hζ0, hζt]; ring
    have hdiff' := hcongr.symm.trans hdiff
    simp only [Q]
    rw [← mul_assoc, mul_comm (t k), mul_assoc, hdiff', inv_mul_cancel_left₀ hpi]
  -- Pull back `G t = t k * Q t` along `Φ`!
  let Ω' : Set (CAff 4) := φ.source ∩ Ω ∩ Φ ⁻¹' Metric.ball t₀ (r / 2)
  have hΩ' : IsOpen Ω' :=
    (φ.open_source.inter hΩ).inter (Metric.isOpen_ball.preimage hΦ_diff.continuous)
  have hz₀Ω' : z₀ ∈ Ω' := ⟨⟨hz₀_src, hz₀Ω⟩, Metric.mem_ball_self (half_pos hr)⟩
  have hq_diff : DifferentiableOn ℂ (Q ∘ Φ) Ω' :=
    hQ_diff.comp hΦ_diff.differentiableOn fun y hy => hy.2
  have hfact : mkHolGerm g hΩ hg z₀ hz₀Ω =
      mkHolGerm (Q ∘ Φ) hΩ' hq_diff z₀ hz₀Ω' *
        mkHolGerm (singFun b) isOpen_univ (differentiable_singFun b).differentiableOn
          z₀ (Set.mem_univ z₀) := by
    apply Subtype.ext
    refine Filter.Germ.coe_eq.mpr ?_
    filter_upwards [hΩ'.mem_nhds hz₀Ω'] with y hy
    have hsym : φ.symm (Φ y) = y := φ.left_inv hy.1.1
    have hgy : g y = G (Φ y) := by simp [G, hsym]
    rw [hgy, hG_eq (Φ y) hy.2]
    change Φ y k * Q (Φ y) = Q (Φ y) * singFun b y
    simp [Φ, mul_comm]
  change Ideal.Quotient.mk _ (mkHolGerm g hΩ hg z₀ hz₀Ω) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, hfact]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)

/-- Smooth-locus ambient holomorphic extension: for any holomorphic function `h` on
`π_b⁻¹(W)` and any `w₀ ∈ W` with `w₀.1 ≠ 0`, `h` is locally the pullback of an ambient
holomorphic function `H` on an open neighborhood `Ω ⊆ ℂ^4` of `w₀.1`. -/
lemma sing_smooth_ext (b : Bool) (W : TopologicalSpace.Opens (singSpace b).space.Carrier)
    (h : (blowupVariety b).analytify.Sec
      (W.comap ⟨blowdownBase b, continuous_blowdownBase b⟩))
    (w₀ : W) (hw₀ : w₀.1.1 ≠ 0) :
    ∃ (Ω : Set (CAff 4)) (_ : IsOpen Ω) (H : CAff 4 → ℂ),
      w₀.1.1 ∈ Ω ∧ DifferentiableOn ℂ H Ω ∧
      ∀ x : W.comap ⟨blowdownBase b, continuous_blowdownBase b⟩,
        x.1.1.1 ∈ Ω → h.1 x = H x.1.1.1 := by
  obtain ⟨i, hwi⟩ : ∃ i : Fin 4, w₀.1.1 i ≠ 0 := Function.ne_iff.mp hw₀
  let x₀ : W.comap ⟨blowdownBase b, continuous_blowdownBase b⟩ :=
    ⟨blowupInvFun b w₀.1.1 hw₀ (w₀.1.2.2 0), by
      exact w₀.2⟩
  have hx₀i : x₀.1 ∈ blowupDom b i := (mem_cprojChartOpen_mk i _).mpr hwi
  obtain ⟨Ωc, gc, hΩc, hzc, hgc, hge⟩ := h.2 x₀ i hx₀i
  let ψ : CAff 4 → CAff 4 := fun z => Fin.cons (z i) (fun a : Fin 3 => z (i.succAbove a) / z i)
  have hψ_diff : DifferentiableOn ℂ ψ {z : CAff 4 | z i ≠ 0} := by
    refine differentiableOn_pi.mpr fun k => Fin.cases ?_ (fun a => ?_) k
    · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ)
        i).differentiable.differentiableOn
    · exact diffOn_div
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ)
          (i.succAbove a)).differentiable.differentiableOn)
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ)
          i).differentiable.differentiableOn) fun _ hz => hz
  have hψ_open : IsOpen {z : CAff 4 | z i ≠ 0} := isOpen_ne.preimage (continuous_apply i)
  let Ω : Set (CAff 4) := {z : CAff 4 | z i ≠ 0} ∩ ψ ⁻¹' Ωc
  have hΩ : IsOpen Ω := hψ_diff.continuousOn.isOpen_inter_preimage hψ_open hΩc
  have hψ_toAff : ∀ x : BlowupCarrier b, x.1.1 i ≠ 0 →
      x ∈ blowupDom b i ∧ blowupToAff b i x = ψ x.1.1 := by
    intro x hzi
    have hx0 : x.1.1 ≠ 0 := fun h0 => hzi (by rw [h0]; rfl)
    have hinv := (blowupInvFun_left_inv b hx0).symm
    have hxi : x ∈ blowupDom b i := by
      rw [hinv]; exact (mem_cprojChartOpen_mk i _).mpr hzi
    refine ⟨hxi, ?_⟩
    ext k; refine Fin.cases rfl (fun a => ?_) k
    simp only [blowupToAff, ψ, Fin.cons_succ]
    conv_lhs => rw [hinv]
    exact cprojRatio_mk i (i.succAbove a) ⟨x.1.1, hx0⟩ hzi
  have hzc' : blowupToAff b i x₀.1 ∈ Ωc := hzc
  have hx₀ψ : ψ w₀.1.1 ∈ Ωc := by
    have heq : blowupToAff b i x₀.1 = ψ w₀.1.1 := (hψ_toAff x₀.1 hwi).2
    rwa [← heq]
  refine ⟨Ω, hΩ, gc ∘ ψ, ⟨hwi, hx₀ψ⟩,
    hgc.comp (hψ_diff.mono Set.inter_subset_left) (fun _ hz => hz.2),
    fun x hxΩ => ?_⟩
  obtain ⟨hxi, htx⟩ := hψ_toAff x.1 hxΩ.1
  have htxΩ : blowupToAff b i x.1 ∈ Ωc := by rw [htx]; exact hxΩ.2
  exact (hge x hxi htxΩ).trans (congrArg gc htx)

/-! #### Monic depressed cubic geometry of `singFun b (Fin.cons w u) = w³ + p_b(u) w + c(u)` -/

def singLin (b : Bool) (u : CAff 3) : ℂ := if b then u 0 * u 1 * u 2 else 0
def singCst (u : CAff 3) : ℂ := u 0 ^ 3 + u 1 ^ 3 + u 2 ^ 3
def singDisc (b : Bool) (u : CAff 3) : ℂ := -4 * singLin b u ^ 3 - 27 * singCst u ^ 2

lemma singFun_cons (b : Bool) (w : ℂ) (u : CAff 3) :
    singFun b (Fin.cons w u) = w ^ 3 + singLin b u * w + singCst u := by
  have h2 : (2 : Fin 4) = Fin.succ 1 := rfl
  have h3 : (3 : Fin 4) = Fin.succ 2 := rfl
  cases b <;> simp only [singFun, singLin, singCst, Fin.sum_univ_four, Fin.prod_univ_four,
    ↓reduceIte, Bool.false_eq_true, Fin.cons_zero, h2, h3, Fin.cons_succ,
    show (1 : Fin 4) = Fin.succ 0 from rfl] <;> ring

lemma singFun_cons_diff (b : Bool) (ζ w : ℂ) (u : CAff 3) :
    singFun b (Fin.cons ζ u) - singFun b (Fin.cons w u) =
      (ζ - w) * ((ζ ^ 2 + singLin b u) + ζ * w + w ^ 2) := by
  rw [singFun_cons, singFun_cons]; ring

def singPsi (b : Bool) (k : Fin 3) (ζ : ℂ) (u : CAff 3) : ℂ :=
  match k with
  | 0 => ζ ^ 2 + singLin b u
  | 1 => ζ
  | 2 => 1

/-- Any monic depressed cubic `w³ + p w + c` splits over `ℂ` as `(w - r₀)(w - r₁)(w - r₂)`,
and when `-4 p³ - 27 c² ≠ 0` the three roots are pairwise distinct! -/
lemma depressed_cubic_roots (p c : ℂ) :
    ∃ r₀ r₁ r₂ : ℂ,
      (∀ w : ℂ, w ^ 3 + p * w + c = (w - r₀) * (w - r₁) * (w - r₂)) ∧
      (-4 * p ^ 3 - 27 * c ^ 2 ≠ 0 → r₀ ≠ r₁ ∧ r₀ ≠ r₂ ∧ r₁ ≠ r₂) := by
  let P : Polynomial ℂ := Polynomial.X ^ 3 + Polynomial.C p * Polynomial.X + Polynomial.C c
  have hdeg3 : P.natDegree = 3 := by
    have h1 : (Polynomial.C p * Polynomial.X + Polynomial.C c).natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · exact le_trans ((Polynomial.natDegree_C_mul_le _ Polynomial.X).trans_eq
          Polynomial.natDegree_X) (le_refl 1)
      · simp
    have h2 : (Polynomial.X ^ 3 : Polynomial ℂ).natDegree = 3 := by simp
    rw [show P = Polynomial.X ^ 3 + (Polynomial.C p * Polynomial.X + Polynomial.C c) by
      simp [P, add_assoc]]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), h2]
  have hmon : P.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg3]
    simp [P, Polynomial.coeff_X_pow]
  have hsp : P.Splits := IsAlgClosed.splits P
  have hcard : P.roots.card = 3 := (Polynomial.Splits.natDegree_eq_card_roots hsp).symm.trans hdeg3
  obtain ⟨r₀, hr₀⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < P.roots.card by omega)
  set m₁ := P.roots.erase r₀
  have hm₁ : P.roots = r₀ ::ₘ m₁ := (Multiset.cons_erase hr₀).symm
  have hc1 : m₁.card = 2 := by have := congrArg Multiset.card hm₁; simp at this; omega
  obtain ⟨r₁, hr₁⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < m₁.card by omega)
  set m₂ := m₁.erase r₁
  have hm₂ : m₁ = r₁ ::ₘ m₂ := (Multiset.cons_erase hr₁).symm
  have hc2 : m₂.card = 1 := by have := congrArg Multiset.card hm₂; simp at this; omega
  obtain ⟨r₂, hm₃⟩ := Multiset.card_eq_one.mp hc2
  have hfac : P = (Polynomial.X - Polynomial.C r₀) * (Polynomial.X - Polynomial.C r₁) *
      (Polynomial.X - Polynomial.C r₂) := by
    have h1 := hsp.eq_prod_roots_of_monic hmon
    rw [hm₁, hm₂, hm₃] at h1
    simpa [mul_assoc] using h1
  have hev : ∀ w : ℂ, w ^ 3 + p * w + c = (w - r₀) * (w - r₁) * (w - r₂) := fun w => by
    have := congrArg (Polynomial.eval w) hfac
    simpa [P] using this
  -- Vieta identities from comparing at `w = 0, 1, -1, 2`!
  have hv0 := hev 0; have hv1 := hev 1; have hvm1 := hev (-1)
  have hsum0 : r₀ + r₁ + r₂ = 0 := by linear_combination (hv1 + hvm1 - 2 * hv0) / 2
  have hp_eq : p = r₀ * r₁ + r₀ * r₂ + r₁ * r₂ := by
    linear_combination (hv1 - hvm1) / 2
  have hc_eq : c = -(r₀ * r₁ * r₂) := by linear_combination hv0
  have hdisc : -4 * p ^ 3 - 27 * c ^ 2 =
      (r₀ - r₁) ^ 2 * (r₀ - r₂) ^ 2 * (r₁ - r₂) ^ 2 := by
    have hr2 : r₂ = -(r₀ + r₁) := by linear_combination hsum0
    rw [hp_eq, hc_eq, hr2]; ring
  refine ⟨r₀, r₁, r₂, hev, fun hne => ?_⟩
  rw [hdisc] at hne
  refine ⟨fun h => hne (by simp [h]), fun h => hne (by simp [h]), fun h => hne (by simp [h])⟩

/-- Density of `{u | u 1 ≠ 0 ∧ singDisc b u ≠ 0}` around every `u : CAff 3`. -/
lemma exists_nearby_singDisc_ne_zero (b : Bool) (u : CAff 3) {ε : ℝ} (hε : 0 < ε) :
    ∃ u' : CAff 3, dist u' u < ε ∧ u' 1 ≠ 0 ∧ singDisc b u' ≠ 0 := by
  -- Step 1: ensure coordinate 1 is nonzero within distance `ε / 2`.
  let u₁ : CAff 3 := if u 1 = 0 then Function.update u 1 ((ε / 3 : ℝ) : ℂ) else u
  have hu₁_dist : dist u₁ u < ε / 2 := by
    by_cases h1 : u 1 = 0
    · simp only [u₁, h1, ↓reduceIte]
      rw [dist_pi_lt_iff (half_pos hε)]
      intro j
      by_cases hj : j = 1
      · subst hj; rw [Function.update_self, h1, dist_zero_right, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]; linarith
      · simp [hj, half_pos hε]
    · simp [u₁, h1, half_pos hε]
  have hu₁_1 : u₁ 1 ≠ 0 := by
    by_cases h1 : u 1 = 0
    · simp [u₁, h1, ne_of_gt hε]
    · simp [u₁, h1]
  -- Step 2: univariate polynomial `P(τ) = singDisc b (Function.update u₁ 0 τ)` has coeff 6 = -27!
  let Qlin : Polynomial ℂ :=
    if b then Polynomial.C (u₁ 1 * u₁ 2) * Polynomial.X else 0
  let Qcst : Polynomial ℂ :=
    Polynomial.X ^ 3 + Polynomial.C (u₁ 1 ^ 3 + u₁ 2 ^ 3)
  let P : Polynomial ℂ := -4 * Qlin ^ 3 - 27 * Qcst ^ 2
  have hP_eval : ∀ τ : ℂ, P.eval τ = singDisc b (Function.update u₁ 0 τ) := fun τ => by
    cases b <;> simp [P, Qlin, Qcst, singDisc, singLin, singCst,
      show (1 : Fin 3) ≠ 0 by omega, show (2 : Fin 3) ≠ 0 by omega] <;> ring
  have hP_ne : P ≠ 0 := by
    intro h0
    have hc6 : P.coeff 6 = 0 := by rw [h0]; simp
    have hdeg1 : (-4 * Qlin ^ 3).natDegree ≤ 3 := by
      cases b
      · simp [Qlin]
      · simp only [Qlin, ↓reduceIte]
        have hq : (Polynomial.C (u₁ 1 * u₁ 2) * Polynomial.X).natDegree ≤ 1 :=
          ((Polynomial.natDegree_C_mul_le _ Polynomial.X).trans_eq Polynomial.natDegree_X)
        have h4 : (-4 : Polynomial ℂ) = Polynomial.C (-4 : ℂ) := by
          simp only [map_neg, map_ofNat]
        rw [h4]
        exact (Polynomial.natDegree_C_mul_le (-4 : ℂ) _).trans
          (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left 3 hq))
    have hc6_1 : (-4 * Qlin ^ 3).coeff 6 = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hc6_2 : (Qcst ^ 2).coeff 6 = 1 := by
      let c0 : ℂ := u₁ 1 ^ 3 + u₁ 2 ^ 3
      have hexp : Qcst ^ 2 = Polynomial.X ^ 6 +
          Polynomial.C (2 * c0) * Polynomial.X ^ 3 + Polynomial.C (c0 ^ 2) := by
        change (Polynomial.X ^ 3 + Polynomial.C c0) ^ 2 = _
        simp only [map_mul, map_pow, map_ofNat]; ring
      rw [hexp]
      simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
        Polynomial.coeff_C]
      norm_num
    have : P.coeff 6 = -27 := by
      change (-4 * Qlin ^ 3 - Polynomial.C 27 * Qcst ^ 2).coeff 6 = -27
      rw [Polynomial.coeff_sub, hc6_1, Polynomial.coeff_C_mul, hc6_2]; norm_num
    rw [this] at hc6; norm_num at hc6
  -- Since `P.roots` is finite, pick `n : ℕ` large so `u₁ 0 + ε / (4 * (n + 1))` is not a root!
  have hfin : (P.roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
  let seq : ℕ → ℂ := fun m => u₁ 0 + ((ε / (4 * ((m : ℝ) + 1)) : ℝ) : ℂ)
  have hinj : Function.Injective seq := fun m₁ m₂ h => by
    have h1 : ε / (4 * ((m₁ : ℝ) + 1)) = ε / (4 * ((m₂ : ℝ) + 1)) :=
      Complex.ofReal_injective (add_left_cancel h)
    have hp1 : (0 : ℝ) < 4 * ((m₁ : ℝ) + 1) := by positivity
    have hp2 : (0 : ℝ) < 4 * ((m₂ : ℝ) + 1) := by positivity
    rw [div_eq_div_iff (ne_of_gt hp1) (ne_of_gt hp2)] at h1
    have h2 : (m₁ : ℝ) = (m₂ : ℝ) := by nlinarith
    exact Nat.cast_injective h2
  obtain ⟨m, hm⟩ : ∃ m : ℕ, seq m ∉ (P.roots.toFinset : Set ℂ) := by
    by_contra hall; push Not at hall
    have hfr : (Set.univ : Set ℕ).Finite := by
      have hs : seq ⁻¹' (P.roots.toFinset : Set ℂ) = Set.univ := Set.eq_univ_of_forall hall
      rw [← hs]; exact hfin.preimage hinj.injOn
    exact Set.infinite_univ hfr
  let u' : CAff 3 := Function.update u₁ 0 (seq m)
  refine ⟨u', ?_, by simpa [u'] using hu₁_1, ?_⟩
  · refine lt_of_lt_of_le (dist_triangle u' u₁ u |> lt_of_le_of_lt <| ?_) (le_refl ε)
    have hdu : dist u' u₁ < ε / 2 := by
      rw [dist_pi_lt_iff (half_pos hε)]
      intro j
      by_cases hj : j = 0
      · subst hj
        have hpos : (0 : ℝ) < ε / (4 * ((m : ℝ) + 1)) := by positivity
        have hlt : ε / (4 * ((m : ℝ) + 1)) < ε / 2 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          nlinarith
        dsimp only [u']; rw [Function.update_self, dist_eq_norm]
        have hsub : seq m - u₁ 0 = ((ε / (4 * ((m : ℝ) + 1)) : ℝ) : ℂ) := add_sub_cancel_left _ _
        rw [hsub, Complex.norm_real, Real.norm_of_nonneg hpos.le]; exact hlt
      · simp [u', hj, half_pos hε]
    linarith
  · rw [← hP_eval (seq m)]
    intro h0
    exact hm (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr h0))

/-- Bound on all roots of `singFun b (Fin.cons w u) = 0` for small `u` (`δ ≤ 1`, `ε = δ / 8`). -/
lemma singFun_root_bound (b : Bool) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {u : CAff 3} (hu : ‖u‖ < δ / 4) {w : ℂ} (hw : singFun b (Fin.cons w u) = 0) :
    ‖w‖ < δ / 2 := by
  by_contra hge; push Not at hge
  rw [singFun_cons] at hw
  have hw3 : w ^ 3 = -(singLin b u * w + singCst u) := eq_neg_of_add_eq_zero_left
    (by linear_combination hw)
  have hu_c : ∀ a : Fin 3, ‖u a‖ ≤ δ / 4 :=
    fun a => le_trans (norm_le_pi_norm u a) (le_of_lt hu)
  have hlin : ‖singLin b u‖ ≤ (δ / 4) ^ 3 := by
    cases b
    · simp [singLin]; positivity
    · simp only [singLin, ↓reduceIte, norm_mul]
      calc
        ‖u 0‖ * ‖u 1‖ * ‖u 2‖ ≤ (δ / 4) * (δ / 4) * (δ / 4) :=
          mul_le_mul (mul_le_mul (hu_c 0) (hu_c 1) (norm_nonneg _) (by positivity))
            (hu_c 2) (norm_nonneg _) (by positivity)
        _ = (δ / 4) ^ 3 := by ring
  have hcst : ‖singCst u‖ ≤ 3 * (δ / 4) ^ 3 := by
    have h1 : ‖singCst u‖ ≤ ‖u 0‖ ^ 3 + ‖u 1‖ ^ 3 + ‖u 2‖ ^ 3 := by
      calc
        ‖u 0 ^ 3 + u 1 ^ 3 + u 2 ^ 3‖ ≤ ‖u 0 ^ 3 + u 1 ^ 3‖ + ‖u 2 ^ 3‖ := norm_add_le _ _
        _ ≤ ‖u 0 ^ 3‖ + ‖u 1 ^ 3‖ + ‖u 2 ^ 3‖ := by gcongr; exact norm_add_le _ _
        _ = ‖u 0‖ ^ 3 + ‖u 1‖ ^ 3 + ‖u 2‖ ^ 3 := by simp [norm_pow]
    have hp : ∀ a : Fin 3, ‖u a‖ ^ 3 ≤ (δ / 4) ^ 3 :=
      fun a => pow_le_pow_left₀ (norm_nonneg _) (hu_c a) 3
    linarith [hp 0, hp 1, hp 2]
  have hlhs : ‖w‖ ^ 3 ≤ (δ / 4) ^ 3 * ‖w‖ + 3 * (δ / 4) ^ 3 := by
    have h1 := congrArg norm hw3
    rw [norm_pow, norm_neg] at h1
    calc
      ‖w‖ ^ 3 ≤ ‖singLin b u * w‖ + ‖singCst u‖ := h1.le.trans (norm_add_le _ _)
      _ = ‖singLin b u‖ * ‖w‖ + ‖singCst u‖ := by rw [norm_mul]
      _ ≤ (δ / 4) ^ 3 * ‖w‖ + 3 * (δ / 4) ^ 3 :=
          add_le_add (mul_le_mul_of_nonneg_right hlin (norm_nonneg w)) hcst
  have hδ2 : δ ^ 2 ≤ 1 := by nlinarith
  have hw2 : (δ / 2) ^ 2 ≤ ‖w‖ ^ 2 := by nlinarith
  have h1 : (δ / 4) ^ 3 * ‖w‖ ≤ (1 / 16) * ‖w‖ ^ 3 := by
    have : (δ / 4) ^ 3 ≤ (1 / 16) * ‖w‖ ^ 2 := by
      calc
        (δ / 4) ^ 3 = (δ / 16) * (δ / 2) ^ 2 := by ring
        _ ≤ (1 / 16) * (δ / 2) ^ 2 := by gcongr
        _ ≤ (1 / 16) * ‖w‖ ^ 2 := by gcongr
    nlinarith [norm_nonneg w]
  have h2 : 3 * (δ / 4) ^ 3 ≤ (3 / 8) * ‖w‖ ^ 3 := by
    have : (δ / 2) ^ 3 ≤ ‖w‖ ^ 3 := pow_le_pow_left₀ (by positivity) hge 3
    nlinarith
  have hwpos : 0 < ‖w‖ ^ 3 := pow_pos (by linarith) 3
  linarith

/-- Weierstrass division at `0 ∈ Z_b`: if `g` is holomorphic near `0` and vanishes on `Z_b`
near `0`, then `g` is divisible by `singFun b` in `𝒪_{ℂ^4, 0}`. -/
lemma sing_origin_dvd (b : Bool) {Ω : Set (CAff 4)} (hΩ : IsOpen Ω) (h0Ω : (0 : CAff 4) ∈ Ω)
    {g : CAff 4 → ℂ} (hg : DifferentiableOn ℂ g Ω)
    (hvan : ∀ z ∈ Ω, singFun b z = 0 → g z = 0) :
    mkModelStalk isOpen_univ (differentiableOn_singFun b) g hΩ hg 0 (Set.mem_univ 0) h0Ω = 0 := by
  obtain ⟨ρ, hρ, hballΩ⟩ := Metric.isOpen_iff.mp hΩ 0 h0Ω
  let δ : ℝ := min (ρ / 2) 1
  have hδ0 : 0 < δ := lt_min (half_pos hρ) zero_lt_one
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδ_lt_ρ : δ < ρ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ)
  have hcons_mem : ∀ (ζ : ℂ) (u : CAff 3), ‖ζ‖ < ρ → ‖u‖ < δ / 4 → Fin.cons ζ u ∈ Ω := by
    intro ζ u hζ hu
    refine hballΩ ?_
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hρ]
    intro k; refine Fin.cases hζ (fun a => ?_) k
    simp only [Fin.cons_succ]
    exact lt_of_le_of_lt (norm_le_pi_norm u a) (by linarith)
  have hfb_ne : ∀ (ζ : ℂ) (u : CAff 3), ‖ζ‖ = δ → ‖u‖ < δ / 4 →
      singFun b (Fin.cons ζ u) ≠ 0 := fun ζ u hζ hu h0 =>
    not_lt_of_ge (by linarith : δ / 2 ≤ ‖ζ‖) (singFun_root_bound b hδ0 hδ1 hu h0)
  let U0 : Set (CAff 4) := {z : CAff 4 | ‖z 0‖ < δ / 2 ∧ ‖Fin.tail z‖ < δ / 4}
  have hU0 : IsOpen U0 :=
    (isOpen_lt (continuous_norm.comp (continuous_apply 0)) continuous_const).inter
      (isOpen_lt (continuous_norm.comp (continuous_pi fun a => continuous_apply a.succ))
        continuous_const)
  have h0U0 : (0 : CAff 4) ∈ U0 := by
    refine ⟨by simp [half_pos hδ0], ?_⟩
    change ‖(0 : CAff 3)‖ < δ / 4; rw [norm_zero]; positivity
  let c2pi : ℂ := (2 * (Real.pi : ℂ) * Complex.I)⁻¹
  have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  let q : CAff 4 → ℂ := fun z =>
    c2pi * circleIntegral
      (fun ζ => g (Fin.cons ζ (Fin.tail z)) /
        (singFun b (Fin.cons ζ (Fin.tail z)) * (ζ - z 0))) 0 δ
  have hq_diff : DifferentiableOn ℂ q U0 := by
    refine DifferentiableOn.const_mul ?_ _
    -- Pick a thin open annulus around `|ζ| = δ` on which `singFun b (Fin.cons ζ u) ≠ 0`!
    let Vζ : Set ℂ := {ζ : ℂ | 3 * δ / 4 < ‖ζ‖ ∧ ‖ζ‖ < (δ + ρ) / 2}
    have hVζ : IsOpen Vζ :=
      (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
    have hsph : Metric.sphere (0 : ℂ) |δ| ⊆ Vζ := fun ζ hζ => by
      rw [mem_sphere_zero_iff_norm, abs_of_pos hδ0] at hζ
      exact ⟨by linarith, by linarith⟩
    refine differentiableOn_circleIntegral_param hU0 hVζ 0 δ hsph _ ?_
    have hcons_d : Differentiable ℂ (fun p : CAff 4 × ℂ => Fin.cons p.2 (Fin.tail p.1)) := by
      refine differentiable_pi.mpr fun k => Fin.cases differentiable_snd (fun a => ?_) k
      exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ)
        a.succ).differentiable).comp differentiable_fst
    have hnum : DifferentiableOn ℂ (fun p : CAff 4 × ℂ => g (Fin.cons p.2 (Fin.tail p.1)))
        (U0 ×ˢ Vζ) :=
      hg.comp hcons_d.differentiableOn fun p ⟨hp1, hp2⟩ =>
        hcons_mem p.2 (Fin.tail p.1) (by linarith [hp2.2]) hp1.2
    have hden : DifferentiableOn ℂ
        (fun p : CAff 4 × ℂ =>
          singFun b (Fin.cons p.2 (Fin.tail p.1)) * (p.2 - p.1 0)) (U0 ×ˢ Vζ) :=
      (((differentiable_singFun b).comp hcons_d).mul
        (differentiable_snd.sub
          (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) 0).differentiable).comp
            differentiable_fst))).differentiableOn
    refine diffOn_div hnum hden fun p ⟨hp1, hp2⟩ => mul_ne_zero ?_ ?_
    · intro h0
      have hlt := singFun_root_bound b hδ0 hδ1 hp1.2 h0
      linarith [hp2.1]
    · show p.2 - p.1 0 ≠ 0
      refine sub_ne_zero.mpr fun heq => ?_
      have h21 : 3 * δ / 4 < ‖p.2‖ := hp2.1
      rw [heq] at h21; linarith [hp1.1]
  -- Remainder coefficients `r k u` for `‖u‖ < δ / 4`.
  let rfn (k : Fin 3) (u : CAff 3) : ℂ :=
    c2pi * circleIntegral
      (fun ζ => g (Fin.cons ζ u) / singFun b (Fin.cons ζ u) * singPsi b k ζ u) 0 δ
  have hdiv : ∀ z ∈ U0, g z - singFun b z * q z =
      rfn 0 (Fin.tail z) + rfn 1 (Fin.tail z) * z 0 + rfn 2 (Fin.tail z) * z 0 ^ 2 := by
    intro z ⟨hz0, hzu⟩
    set w := z 0; set u := Fin.tail z
    have hzeq : z = Fin.cons w u := (Fin.cons_self_tail z).symm
    have hslice : DifferentiableOn ℂ (fun ζ : ℂ => g (Fin.cons ζ u)) (Metric.ball 0 ρ) := by
      have hc : Differentiable ℂ (fun ζ : ℂ => (Fin.cons ζ u : CAff 4)) :=
        diff_cons_left u
      exact hg.comp hc.differentiableOn fun ζ hζ =>
        hcons_mem ζ u (by simpa using Metric.mem_ball.mp hζ) hzu
    have hdc : DiffContOnCl ℂ (fun ζ : ℂ => g (Fin.cons ζ u)) (Metric.ball 0 δ) :=
      (hslice.mono (by
        rw [closure_ball 0 (ne_of_gt hδ0)]
        exact Metric.closedBall_subset_ball hδ_lt_ρ)).diffContOnCl
    have hw_in : w ∈ Metric.ball (0 : ℂ) δ := by
      rw [Metric.mem_ball, dist_zero_right]; linarith
    have hcauchy := hdc.circleIntegral_sub_inv_smul hw_in
    have hgw : g (Fin.cons w u) =
        c2pi * circleIntegral (fun ζ => (ζ - w)⁻¹ • g (Fin.cons ζ u)) 0 δ := by
      rw [hcauchy, smul_eq_mul]; exact (inv_mul_cancel_left₀ h2pi_ne _).symm
    have hcont_g : ContinuousOn (fun ζ : ℂ => g (Fin.cons ζ u)) (Metric.sphere 0 δ) :=
      hslice.continuousOn.mono fun ζ hζ => by
        rw [mem_sphere_zero_iff_norm] at hζ
        rw [Metric.mem_ball, dist_zero_right, hζ]; exact hδ_lt_ρ
    have hcont_f : ContinuousOn (fun ζ : ℂ => singFun b (Fin.cons ζ u)) (Metric.sphere 0 δ) :=
      ((differentiable_singFun b).continuous.comp
        (continuous_pi fun k => Fin.cases continuous_id (fun _ =>
            continuous_const) k)).continuousOn
    have hcont_gf : ContinuousOn (fun ζ : ℂ => g (Fin.cons ζ u) / singFun b (Fin.cons ζ u))
        (Metric.sphere 0 δ) :=
      hcont_g.div hcont_f fun ζ hζ => hfb_ne ζ u (by simpa using hζ) hzu
    have hcont_inv : ContinuousOn (fun ζ : ℂ => (ζ - w)⁻¹) (Metric.sphere 0 δ) :=
      (continuousOn_id.sub continuousOn_const).inv₀ fun ζ hζ (h0 : ζ - _ = 0) => by
        rw [sub_eq_zero] at h0; rw [mem_sphere_zero_iff_norm, h0] at hζ; linarith
    have hi1 : CircleIntegrable (fun ζ => (ζ - w)⁻¹ • g (Fin.cons ζ u)) 0 δ :=
      (hcont_inv.smul hcont_g).circleIntegrable (le_of_lt hδ0)
    have hi2 : CircleIntegrable
        (fun ζ => singFun b (Fin.cons w u) *
          (g (Fin.cons ζ u) / (singFun b (Fin.cons ζ u) * (ζ - w)))) 0 δ :=
      (continuousOn_const.mul (hcont_g.div
        (hcont_f.mul (continuousOn_id.sub continuousOn_const))
        fun ζ hζ => mul_ne_zero (hfb_ne ζ u (by simpa using hζ) hzu)
          (sub_ne_zero.mpr fun h0 : ζ = w => by
            rw [mem_sphere_zero_iff_norm, h0] at hζ
            have hwl : ‖w‖ < δ := by simpa using Metric.mem_ball.mp hw_in
            linarith)))
        |>.circleIntegrable (le_of_lt hδ0)
    have hir : ∀ k : Fin 3, CircleIntegrable
        (fun ζ => g (Fin.cons ζ u) / singFun b (Fin.cons ζ u) * singPsi b k ζ u) 0 δ := by
      intro k
      have hcpsi : Continuous (fun ζ : ℂ => singPsi b k ζ u) := by
        fin_cases k <;> simp only [singPsi]
        · exact (continuous_id.pow 2).add continuous_const
        · exact continuous_id
        · exact continuous_const
      exact (hcont_gf.mul hcpsi.continuousOn).circleIntegrable (le_of_lt hδ0)
    conv_lhs => rw [hzeq]
    rw [hgw]
    simp only [q, rfn]
    have hsub : c2pi * circleIntegral (fun ζ => (ζ - w)⁻¹ • g (Fin.cons ζ u)) 0 δ -
        singFun b (Fin.cons w u) * (c2pi * circleIntegral
          (fun ζ => g (Fin.cons ζ u) / (singFun b (Fin.cons ζ u) * (ζ - w))) 0 δ) =
        c2pi * (circleIntegral (fun ζ => (ζ - w)⁻¹ • g (Fin.cons ζ u)) 0 δ -
          circleIntegral (fun ζ => singFun b (Fin.cons w u) *
            (g (Fin.cons ζ u) / (singFun b (Fin.cons ζ u) * (ζ - w)))) 0 δ) := by
      have hcm := circleIntegral.integral_const_mul (singFun b (Fin.cons w u))
        (fun ζ => g (Fin.cons ζ u) / (singFun b (Fin.cons ζ u) * (ζ - w))) 0 δ
      rw [hcm]; ring
    change c2pi * circleIntegral (fun ζ => (ζ - w)⁻¹ • g (Fin.cons ζ u)) 0 δ -
        singFun b (Fin.cons w u) * (c2pi * circleIntegral
          (fun ζ => g (Fin.cons ζ u) / (singFun b (Fin.cons ζ u) * (ζ - w))) 0 δ) = _
    rw [hsub, ← circleIntegral.integral_sub hi1 hi2]
    have hrhs : c2pi * circleIntegral (fun ζ => g (Fin.cons ζ u) / singFun b (Fin.cons ζ u) *
          singPsi b 0 ζ u) 0 δ +
        c2pi * circleIntegral (fun ζ => g (Fin.cons ζ u) / singFun b (Fin.cons ζ u) *
          singPsi b 1 ζ u) 0 δ * w +
        c2pi * circleIntegral (fun ζ => g (Fin.cons ζ u) / singFun b (Fin.cons ζ u) *
          singPsi b 2 ζ u) 0 δ * w ^ 2 =
        c2pi * circleIntegral (fun ζ =>
          g (Fin.cons ζ u) / singFun b (Fin.cons ζ u) * singPsi b 0 ζ u +
          (g (Fin.cons ζ u) / singFun b (Fin.cons ζ u) * singPsi b 1 ζ u * w +
            g (Fin.cons ζ u) / singFun b (Fin.cons ζ u) * singPsi b 2 ζ u * w ^ 2)) 0 δ := by
      have hir1 : CircleIntegrable
          (fun ζ => g (Fin.cons ζ u) / singFun b (Fin.cons ζ u) * singPsi b 1 ζ u * w) 0 δ :=
        (hir 1).mul_const w
      have hir2 : CircleIntegrable
          (fun ζ => g (Fin.cons ζ u) / singFun b (Fin.cons ζ u) * singPsi b 2 ζ u * w ^ 2) 0 δ :=
        (hir 2).mul_const (w ^ 2)
      have ha12 : circleIntegral (fun ζ =>
            g (Fin.cons ζ u) / singFun b (Fin.cons ζ u) * singPsi b 1 ζ u * w +
            g (Fin.cons ζ u) / singFun b (Fin.cons ζ u) * singPsi b 2 ζ u * w ^ 2) 0 δ =
          circleIntegral (fun ζ => g (Fin.cons ζ u) / singFun b (Fin.cons ζ u) *
            singPsi b 1 ζ u) 0 δ * w +
          circleIntegral (fun ζ => g (Fin.cons ζ u) / singFun b (Fin.cons ζ u) *
            singPsi b 2 ζ u) 0 δ * w ^ 2 :=
        (circleIntegral.integral_add hir1 hir2).trans (by
          have hm1 : circleIntegral (fun ζ => g (Fin.cons ζ u) / singFun b (Fin.cons ζ u) *
              singPsi b 1 ζ u * w) 0 δ =
              circleIntegral (fun ζ => g (Fin.cons ζ u) / singFun b (Fin.cons ζ u) *
              singPsi b 1 ζ u) 0 δ * w := by
            refine (circleIntegral.integral_congr (le_of_lt hδ0) fun ζ _ => mul_comm _ w).trans ?_
            rw [circleIntegral.integral_const_mul, mul_comm]
          have hm2 : circleIntegral (fun ζ => g (Fin.cons ζ u) / singFun b (Fin.cons ζ u) *
              singPsi b 2 ζ u * w ^ 2) 0 δ =
              circleIntegral (fun ζ => g (Fin.cons ζ u) / singFun b (Fin.cons ζ u) *
              singPsi b 2 ζ u) 0 δ * w ^ 2 := by
            refine (circleIntegral.integral_congr (le_of_lt hδ0) fun ζ _ =>
                mul_comm _ (w ^ 2)).trans ?_
            rw [circleIntegral.integral_const_mul, mul_comm]
          rw [hm1, hm2])
      have ha0 : circleIntegral (fun ζ =>
            g (Fin.cons ζ u) / singFun b (Fin.cons ζ u) * singPsi b 0 ζ u +
            (g (Fin.cons ζ u) / singFun b (Fin.cons ζ u) * singPsi b 1 ζ u * w +
              g (Fin.cons ζ u) / singFun b (Fin.cons ζ u) * singPsi b 2 ζ u * w ^ 2)) 0 δ =
          circleIntegral (fun ζ => g (Fin.cons ζ u) / singFun b (Fin.cons ζ u) *
            singPsi b 0 ζ u) 0 δ +
          (circleIntegral (fun ζ => g (Fin.cons ζ u) / singFun b (Fin.cons ζ u) *
            singPsi b 1 ζ u) 0 δ * w +
          circleIntegral (fun ζ => g (Fin.cons ζ u) / singFun b (Fin.cons ζ u) *
            singPsi b 2 ζ u) 0 δ * w ^ 2) :=
        (circleIntegral.integral_add (hir 0) (hir1.add hir2)).trans (congrArg (_ + ·) ha12)
      rw [ha0]; ring
    rw [hrhs]
    congr 1
    refine circleIntegral.integral_congr (le_of_lt hδ0) fun ζ hζ => ?_
    have hfne := hfb_ne ζ u (by simpa using hζ) hzu
    have hζw : ζ - w ≠ 0 := fun h0 => by
      rw [sub_eq_zero] at h0; rw [mem_sphere_zero_iff_norm, h0] at hζ; linarith
    have hfd := singFun_cons_diff b ζ w u
    simp only [smul_eq_mul, singPsi]
    have hkey : (ζ - w)⁻¹ * g (Fin.cons ζ u) -
        singFun b (Fin.cons w u) * (g (Fin.cons ζ u) / (singFun b (Fin.cons ζ u) * (ζ - w))) =
        g (Fin.cons ζ u) * (singFun b (Fin.cons ζ u) - singFun b (Fin.cons w u)) /
          (singFun b (Fin.cons ζ u) * (ζ - w)) := by
      field_simp [hfne, hζw]
    rw [hkey, hfd]
    field_simp [hfne, hζw]; ring
  -- `rfn k` is holomorphic (hence continuous) on `Metric.ball 0 (δ / 4)` and vanishes on
  -- `{singDisc b ≠ 0}` (3 distinct roots of degree-2 remainder!), hence vanishes identically!
  have hr_cont : ∀ k : Fin 3, ContinuousOn (rfn k) (Metric.ball 0 (δ / 4)) := by
    intro k
    refine DifferentiableOn.continuousOn ((?_ : DifferentiableOn ℂ _ _).const_mul c2pi)
    let Vζ : Set ℂ := {ζ : ℂ | 3 * δ / 4 < ‖ζ‖ ∧ ‖ζ‖ < (δ + ρ) / 2}
    have hVζ : IsOpen Vζ :=
      (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
    have hsph : Metric.sphere (0 : ℂ) |δ| ⊆ Vζ := fun ζ hζ => by
      rw [mem_sphere_zero_iff_norm, abs_of_pos hδ0] at hζ
      exact ⟨by linarith, by linarith⟩
    refine differentiableOn_circleIntegral_param Metric.isOpen_ball hVζ 0 δ hsph _ ?_
    have hcons_d : Differentiable ℂ (fun p : CAff 3 × ℂ => (Fin.cons p.2 p.1 : CAff 4)) :=
      diff_cons_pair
    have hg_d : DifferentiableOn ℂ (fun p : CAff 3 × ℂ => g (Fin.cons p.2 p.1))
        (Metric.ball 0 (δ / 4) ×ˢ Vζ) :=
      hg.comp hcons_d.differentiableOn fun p ⟨hp1, hp2⟩ =>
        hcons_mem p.2 p.1 (by linarith [hp2.2]) (by simpa using Metric.mem_ball.mp hp1)
    have hf_d : DifferentiableOn ℂ (fun p : CAff 3 × ℂ => singFun b (Fin.cons p.2 p.1))
        (Metric.ball 0 (δ / 4) ×ˢ Vζ) :=
      ((differentiable_singFun b).comp hcons_d).differentiableOn
    have hpsi_d : Differentiable ℂ (fun p : CAff 3 × ℂ => singPsi b k p.2 p.1) := by
      have hlin_d : Differentiable ℂ (fun p : CAff 3 × ℂ => singLin b p.1) := by
        cases b
        · exact differentiable_const 0
        · simp only [singLin, ↓reduceIte]
          have pr : ∀ a : Fin 3, Differentiable ℂ (fun p : CAff 3 × ℂ => p.1 a) := fun a =>
            ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) a).differentiable).comp
              differentiable_fst
          exact ((pr 0).mul (pr 1)).mul (pr 2)
      fin_cases k <;> simp only [singPsi]
      · exact (differentiable_snd.pow 2).add hlin_d
      · exact differentiable_snd
      · exact differentiable_const 1
    refine (diffOn_div hg_d hf_d fun p ⟨hp1, hp2⟩ h0 => ?_).mul hpsi_d.differentiableOn
    have hlt := singFun_root_bound b hδ0 hδ1 (by simpa using Metric.mem_ball.mp hp1) h0
    linarith [hp2.1]
  have hr_disc : ∀ u : CAff 3, ‖u‖ < δ / 4 → singDisc b u ≠ 0 →
      ∀ k : Fin 3, rfn k u = 0 := by
    intro u hu hdisc
    obtain ⟨w₀, w₁, w₂, hfac, hdist⟩ :=
      depressed_cubic_roots (singLin b u) (singCst u)
    have hne3 : w₀ ≠ w₁ ∧ w₀ ≠ w₂ ∧ w₁ ≠ w₂ := hdist hdisc
    have hroot : ∀ w ∈ ({w₀, w₁, w₂} : Set ℂ),
        rfn 0 u + rfn 1 u * w + rfn 2 u * w ^ 2 = 0 := by
      intro w hw
      have hfw : singFun b (Fin.cons w u) = 0 := by
        rw [singFun_cons, hfac w]
        rcases hw with rfl | rfl | rfl <;> ring
      have hwb : ‖w‖ < δ / 2 := singFun_root_bound b hδ0 hδ1 hu hfw
      have hmem : Fin.cons w u ∈ U0 := ⟨hwb, hu⟩
      have hgw : g (Fin.cons w u) = 0 :=
        hvan _ (hcons_mem w u (by linarith) hu) hfw
      have hd := hdiv (Fin.cons w u) hmem
      simp only [Fin.cons_zero, Fin.tail_cons, hgw, hfw, zero_mul, sub_zero] at hd
      exact hd.symm
    have he0 := hroot w₀ (by simp)
    have he1 := hroot w₁ (by simp)
    have he2 := hroot w₂ (by simp)
    have hd01 : rfn 1 u + rfn 2 u * (w₀ + w₁) = 0 :=
      mul_left_cancel₀ (sub_ne_zero.mpr hne3.1) (by linear_combination he0 - he1)
    have hd02 : rfn 1 u + rfn 2 u * (w₀ + w₂) = 0 :=
      mul_left_cancel₀ (sub_ne_zero.mpr hne3.2.1) (by linear_combination he0 - he2)
    have hr2 : rfn 2 u = 0 :=
      mul_left_cancel₀ (sub_ne_zero.mpr hne3.2.2) (by linear_combination hd01 - hd02)
    have hr1 : rfn 1 u = 0 := by rw [hr2, zero_mul, add_zero] at hd01; exact hd01
    have hr0 : rfn 0 u = 0 := by rw [hr1, hr2] at he0; simpa using he0
    intro k; fin_cases k; exact hr0; exact hr1; exact hr2
  have hr_zero : ∀ u : CAff 3, ‖u‖ < δ / 4 → ∀ k : Fin 3, rfn k u = 0 := by
    intro u hu k
    by_contra hne
    have hca : ContinuousAt (rfn k) u :=
      (hr_cont k).continuousAt (Metric.isOpen_ball.mem_nhds (by simpa using hu))
    obtain ⟨η, hη, hballη⟩ := Metric.eventually_nhds_iff.mp (hca.eventually_ne hne)
    let η' : ℝ := min η (δ / 4 - ‖u‖)
    have hη' : 0 < η' := lt_min hη (sub_pos.mpr hu)
    obtain ⟨u', hu'd, _, hu'disc⟩ := exists_nearby_singDisc_ne_zero b u hη'
    have hu'n : ‖u'‖ < δ / 4 := by
      have := norm_sub_norm_le u' u
      have hd1 : ‖u' - u‖ < δ / 4 - ‖u‖ :=
        lt_of_lt_of_le (by rw [← dist_eq_norm]; exact hu'd) (min_le_right _ _)
      linarith
    exact hballη (lt_of_lt_of_le hu'd (min_le_left _ _)) (hr_disc u' hu'n hu'disc k)
  have hfact : mkHolGerm g hΩ hg 0 h0Ω =
      mkHolGerm q hU0 hq_diff 0 h0U0 *
        mkHolGerm (singFun b) isOpen_univ (differentiable_singFun b).differentiableOn
          0 (Set.mem_univ 0) := by
    apply Subtype.ext
    refine Filter.Germ.coe_eq.mpr ?_
    filter_upwards [hU0.mem_nhds h0U0] with z hz
    have hd := hdiv z hz
    rw [hr_zero _ hz.2 0, hr_zero _ hz.2 1, hr_zero _ hz.2 2] at hd
    simp only [zero_mul, add_zero, sub_eq_zero] at hd
    rw [hd, mul_comm]
  change Ideal.Quotient.mk _ (mkHolGerm g hΩ hg 0 h0Ω) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, hfact]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)

/-- Unified divisibility on ALL of `Z_b` (both `z₀ = 0` and `z₀ ≠ 0`)! -/
lemma sing_dvd_of_vanish (b : Bool) {z₀ : CAff 4} (hz₀ : singFun b z₀ = 0)
    {Ω : Set (CAff 4)} (hΩ : IsOpen Ω) (hz₀Ω : z₀ ∈ Ω) {g : CAff 4 → ℂ}
    (hg : DifferentiableOn ℂ g Ω) (hvan : ∀ z ∈ Ω, singFun b z = 0 → g z = 0) :
    mkModelStalk isOpen_univ (differentiableOn_singFun b) g hΩ hg z₀ (Set.mem_univ z₀) hz₀Ω =
      0 := by
  by_cases hz0 : z₀ = 0
  · subst hz0; exact sing_origin_dvd b hΩ hz₀Ω hg hvan
  · exact sing_smooth_dvd b hz0 hz₀ hΩ hz₀Ω hg hvan

lemma injective_blowdown_app (b : Bool) (W : TopologicalSpace.Opens (singSpace b).space.Carrier) :
    Function.Injective ((blowdownHom b).app W) := by
  intro σ₁ σ₂ h12
  have h0 : (blowdownHom b).app W (σ₁ - σ₂) = 0 := by rw [map_sub, h12, sub_self]
  rw [← sub_eq_zero]
  set σ := σ₁ - σ₂
  apply Subtype.ext; funext w₀
  obtain ⟨Ω, hΩ, g, hg, hz₀, hgs⟩ := σ.2 w₀
  obtain ⟨W', hW', hWeq⟩ := isOpen_induced_iff.mp W.isOpen
  have hz₀W' : w₀.1.1 ∈ W' := (Set.ext_iff.mp hWeq w₀.1).mpr w₀.2
  rw [hgs w₀ hz₀]
  have hsame : mkModelStalk isOpen_univ (differentiableOn_singFun b) g hΩ hg w₀.1.1
      (Set.mem_univ _) hz₀ =
      mkModelStalk isOpen_univ (differentiableOn_singFun b) g (hΩ.inter hW')
        (hg.mono Set.inter_subset_left) w₀.1.1 (Set.mem_univ _) ⟨hz₀, hz₀W'⟩ := rfl
  rw [hsame]
  refine sing_dvd_of_vanish b (w₀.1.2.2 0) (hΩ.inter hW') ⟨hz₀, hz₀W'⟩
    (hg.mono Set.inter_subset_left) fun z ⟨hzΩ, hzW'⟩ hfz => ?_
  let wz : SingCarrier b := ⟨z, Set.mem_univ z, fun _ => hfz⟩
  have hwzW : wz ∈ W := (Set.ext_iff.mp hWeq wz).mp hzW'
  obtain ⟨x, hx⟩ := surjective_blowdown b wz
  have hxW : x ∈ W.comap ⟨blowdownBase b, continuous_blowdownBase b⟩ := by
    change blowdownBase b x ∈ W; rwa [show blowdownBase b x = wz from hx]
  have hval : ((blowdownHom b).app W σ).1 ⟨x, hxW⟩ = 0 :=
    congrFun (congrArg Subtype.val h0) ⟨x, hxW⟩
  have heq : (⟨blowdownBase b x, hxW⟩ : W) = ⟨wz, hwzW⟩ := Subtype.ext hx
  let evW (p : W) : ℂ := evalModelStalk b p.1.1 (p.1.2.2 0) (σ.1 p)
  have hval' : evW ⟨wz, hwzW⟩ = 0 := heq ▸ (hval : evW ⟨blowdownBase b x, hxW⟩ = 0)
  have hgs' : evalModelStalk b z (wz.2.2 0) (σ.1 ⟨wz, hwzW⟩) = g z := by
    have := hgs ⟨wz, hwzW⟩ hzΩ; exact congrArg (evalModelStalk b z (wz.2.2 0)) this
  exact hgs'.symm.trans hval'

/-! #### Residue Lagrange interpolation on `B(0, ε) \ {0}` + Hartogs extension at `0 ∈ Z_b` -/

/-- Partial-fraction + Cauchy residue evaluation for three distinct simple roots `w₀, w₁, w₂`. -/
lemma cubic_partial_fraction {ζ w₀ w₁ w₂ : ℂ}
    (h01 : w₀ ≠ w₁) (h02 : w₀ ≠ w₂) (h12 : w₁ ≠ w₂)
    (hζ0 : ζ ≠ w₀) (hζ1 : ζ ≠ w₁) (hζ2 : ζ ≠ w₂) :
    ((ζ - w₀) * (ζ - w₁) * (ζ - w₂))⁻¹ =
      ((w₀ - w₁) * (w₀ - w₂))⁻¹ * (ζ - w₀)⁻¹ +
      ((w₁ - w₀) * (w₁ - w₂))⁻¹ * (ζ - w₁)⁻¹ +
      ((w₂ - w₀) * (w₂ - w₁))⁻¹ * (ζ - w₂)⁻¹ := by
  have d01 := sub_ne_zero.mpr h01
  have d02 := sub_ne_zero.mpr h02
  have d12 := sub_ne_zero.mpr h12
  have d10 := sub_ne_zero.mpr h01.symm
  have d20 := sub_ne_zero.mpr h02.symm
  have d21 := sub_ne_zero.mpr h12.symm
  have z0 := sub_ne_zero.mpr hζ0
  have z1 := sub_ne_zero.mpr hζ1
  have z2 := sub_ne_zero.mpr hζ2
  field_simp [d01, d02, d12, d10, d20, d21, z0, z1, z2]; ring

/-- Canonical residue value at any `u` with `singDisc b u ≠ 0` and `u ≠ 0` (independent of
ordering of the three distinct roots `w₀, w₁, w₂` of `singFun b (Fin.cons · u) = 0`). -/
lemma residue_eval_canonical (b : Bool) (k : Fin 3) {u : CAff 3} {w₀ w₁ w₂ : ℂ}
    (hfac : ∀ ζ : ℂ, singFun b (Fin.cons ζ u) = (ζ - w₀) * (ζ - w₁) * (ζ - w₂))
    (h01 : w₀ ≠ w₁) (h02 : w₀ ≠ w₂) (h12 : w₁ ≠ w₂)
    (val : ℂ → ℂ) {S : Finset ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hdisj : ∀ α ∈ S, ∀ β ∈ S, α ≠ β → Disjoint (Metric.closedBall α ρ) (Metric.closedBall β ρ))
    (hcov : ∀ w ∈ ({w₀, w₁, w₂} : Set ℂ), ∃ α ∈ S, w ∈ Metric.ball α ρ)
    (H : ℂ → ℂ → ℂ)
    (hH_diff : ∀ α ∈ S, ∃ ρ' > ρ, DifferentiableOn ℂ (H α) (Metric.ball α ρ'))
    (hH_val : ∀ α ∈ S, ∀ w ∈ ({w₀, w₁, w₂} : Set ℂ), w ∈ Metric.ball α ρ → H α w = val w) :
    (∑ α ∈ S, (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        circleIntegral (fun ζ => H α ζ * singPsi b k ζ u / singFun b (Fin.cons ζ u)) α ρ) =
      val w₀ * singPsi b k w₀ u / ((w₀ - w₁) * (w₀ - w₂)) +
      val w₁ * singPsi b k w₁ u / ((w₁ - w₀) * (w₁ - w₂)) +
      val w₂ * singPsi b k w₂ u / ((w₂ - w₀) * (w₂ - w₁)) := by
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  -- Single-root integral over each `α ∈ S`: `2πi * H α w * singPsi b k w u` if `w ∈ ball α ρ`,
  -- and `0` if `w ∉ closedBall α ρ`!
  have hterm : ∀ (w : ℂ) (hw : w ∈ ({w₀, w₁, w₂} : Set ℂ)),
      (∑ α ∈ S, (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        circleIntegral (fun ζ => (ζ - w)⁻¹ • (H α ζ * singPsi b k ζ u)) α ρ) =
      val w * singPsi b k w u := by
    intro w hw
    obtain ⟨α₀, hα₀S, hwα₀⟩ := hcov w hw
    rw [Finset.sum_eq_single α₀]
    · obtain ⟨ρ', hρ', hHd⟩ := hH_diff α₀ hα₀S
      have hpsi_d : Differentiable ℂ (fun ζ : ℂ => singPsi b k ζ u) := by
        fin_cases k <;> simp only [singPsi]
        · exact (differentiable_id.pow 2).add (differentiable_const _)
        · exact differentiable_id
        · exact differentiable_const 1
      have hdc : DiffContOnCl ℂ (fun ζ => H α₀ ζ * singPsi b k ζ u) (Metric.ball α₀ ρ) :=
        ((hHd.mul hpsi_d.differentiableOn).mono (by
          rw [closure_ball α₀ (ne_of_gt hρ)]
          exact Metric.closedBall_subset_ball hρ')).diffContOnCl
      rw [hdc.circleIntegral_sub_inv_smul hwα₀, smul_eq_mul, inv_mul_cancel_left₀ h2pi,
        hH_val α₀ hα₀S w hw hwα₀]
    · intro α hαS hne
      obtain ⟨ρ', hρ', hHd⟩ := hH_diff α hαS
      have hwnot : w ∉ Metric.closedBall α ρ := fun hmem =>
        Set.disjoint_left.mp (hdisj α hαS α₀ hα₀S hne) hmem (Metric.ball_subset_closedBall hwα₀)
      have hpsi_d : Differentiable ℂ (fun ζ : ℂ => singPsi b k ζ u) := by
        fin_cases k <;> simp only [singPsi]
        · exact (differentiable_id.pow 2).add (differentiable_const _)
        · exact differentiable_id
        · exact differentiable_const 1
      have hfn_d : DifferentiableOn ℂ (fun ζ => (ζ - w)⁻¹ • (H α ζ * singPsi b k ζ u))
          (Metric.closedBall α ρ) := by
        refine DifferentiableOn.smul
          ((differentiableOn_id.sub (differentiableOn_const w)).inv
            fun ζ hζ h0 => hwnot ((sub_eq_zero.mp h0 : ζ = w) ▸ hζ))
          ((hHd.mul hpsi_d.differentiableOn).mono (Metric.closedBall_subset_ball hρ'))
      have hz0 : circleIntegral (fun ζ => (ζ - w)⁻¹ • (H α ζ * singPsi b k ζ u)) α ρ = 0 :=
        Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable (le_of_lt hρ)
          Set.countable_empty hfn_d.continuousOn fun ζ ⟨hζ, _⟩ =>
            let h1 : DifferentiableAt ℂ (H α) ζ :=
              hHd.differentiableAt (Metric.isOpen_ball.mem_nhds
                (lt_trans (Metric.mem_ball.mp hζ) hρ'))
            let h2 : DifferentiableAt ℂ (fun z => (z - w)⁻¹) ζ :=
              (differentiableAt_id.sub (differentiableAt_const w)).inv
                (sub_ne_zero.mpr fun heq : ζ = w =>
                  hwnot (heq ▸ Metric.ball_subset_closedBall hζ))
            h2.smul (h1.mul (hpsi_d ζ))
      rw [hz0, mul_zero]
    · intro h; exact absurd hα₀S h
  have hnot_sph : ∀ α ∈ S, ∀ w ∈ ({w₀, w₁, w₂} : Set ℂ), ∀ ζ ∈ Metric.sphere α ρ, ζ ≠ w := by
    intro α hαS w hw ζ hζ rfl
    obtain ⟨α₀, hα₀S, hwα₀⟩ := hcov ζ hw
    by_cases heq : α = α₀
    · subst heq
      have h1 := Metric.mem_sphere.mp hζ
      have h2 := Metric.mem_ball.mp hwα₀
      linarith
    · exact Set.disjoint_left.mp (hdisj α hαS α₀ hα₀S heq)
        (Metric.sphere_subset_closedBall hζ) (Metric.ball_subset_closedBall hwα₀)
  have hsplit : ∀ α ∈ S,
      circleIntegral (fun ζ => H α ζ * singPsi b k ζ u / singFun b (Fin.cons ζ u)) α ρ =
        ((w₀ - w₁) * (w₀ - w₂))⁻¹ *
          circleIntegral (fun ζ => (ζ - w₀)⁻¹ • (H α ζ * singPsi b k ζ u)) α ρ +
        ((w₁ - w₀) * (w₁ - w₂))⁻¹ *
          circleIntegral (fun ζ => (ζ - w₁)⁻¹ • (H α ζ * singPsi b k ζ u)) α ρ +
        ((w₂ - w₀) * (w₂ - w₁))⁻¹ *
          circleIntegral (fun ζ => (ζ - w₂)⁻¹ • (H α ζ * singPsi b k ζ u)) α ρ := by
    intro α hαS
    obtain ⟨ρ', hρ', hHd⟩ := hH_diff α hαS
    have hcont_num : ContinuousOn (fun ζ => H α ζ * singPsi b k ζ u) (Metric.sphere α ρ) := by
      have hcpsi : Continuous (fun ζ : ℂ => singPsi b k ζ u) := by
        fin_cases k <;> simp only [singPsi]
        · exact (continuous_id.pow 2).add continuous_const
        · exact continuous_id
        · exact continuous_const
      exact (hHd.continuousOn.mono
        (Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_ball hρ'))).mul
        hcpsi.continuousOn
    have hint : ∀ w ∈ ({w₀, w₁, w₂} : Set ℂ),
        CircleIntegrable (fun ζ => (ζ - w)⁻¹ • (H α ζ * singPsi b k ζ u)) α ρ := fun w hw =>
      (((continuousOn_id.sub continuousOn_const).inv₀
        fun ζ hζ h0 => hnot_sph α hαS w hw ζ hζ (sub_eq_zero.mp h0)).smul
        hcont_num).circleIntegrable (le_of_lt hρ)
    have hi0 : CircleIntegrable (fun ζ => ((w₀ - w₁) * (w₀ - w₂))⁻¹ *
        ((ζ - w₀)⁻¹ • (H α ζ * singPsi b k ζ u))) α ρ :=
      (hint w₀ (by simp)).const_mul _
    have hi1 : CircleIntegrable (fun ζ => ((w₁ - w₀) * (w₁ - w₂))⁻¹ *
        ((ζ - w₁)⁻¹ • (H α ζ * singPsi b k ζ u))) α ρ :=
      (hint w₁ (by simp)).const_mul _
    have hi2 : CircleIntegrable (fun ζ => ((w₂ - w₀) * (w₂ - w₁))⁻¹ *
        ((ζ - w₂)⁻¹ • (H α ζ * singPsi b k ζ u))) α ρ :=
      (hint w₂ (by simp)).const_mul _
    have hi01 : CircleIntegrable (fun ζ =>
        ((w₀ - w₁) * (w₀ - w₂))⁻¹ * ((ζ - w₀)⁻¹ • (H α ζ * singPsi b k ζ u)) +
        ((w₁ - w₀) * (w₁ - w₂))⁻¹ * ((ζ - w₁)⁻¹ • (H α ζ * singPsi b k ζ u))) α ρ :=
      hi0.add hi1
    rw [← circleIntegral.integral_const_mul, ← circleIntegral.integral_const_mul,
      ← circleIntegral.integral_const_mul]
    have ha1 := (circleIntegral.integral_add hi0 hi1).symm
    have ha2 := (circleIntegral.integral_add hi01 hi2).symm
    refine (circleIntegral.integral_congr (le_of_lt hρ) fun ζ hζ => ?_).trans
      (ha2.symm.trans (congrArg (· + _) ha1.symm))
    have hcpf := cubic_partial_fraction h01 h02 h12
      (hnot_sph α hαS w₀ (by simp) ζ hζ)
      (hnot_sph α hαS w₁ (by simp) ζ hζ)
      (hnot_sph α hαS w₂ (by simp) ζ hζ)
    change H α ζ * singPsi b k ζ u / singFun b (Fin.cons ζ u) =
      ((w₀ - w₁) * (w₀ - w₂))⁻¹ * ((ζ - w₀)⁻¹ * (H α ζ * singPsi b k ζ u)) +
        ((w₁ - w₀) * (w₁ - w₂))⁻¹ * ((ζ - w₁)⁻¹ * (H α ζ * singPsi b k ζ u)) +
        ((w₂ - w₀) * (w₂ - w₁))⁻¹ * ((ζ - w₂)⁻¹ * (H α ζ * singPsi b k ζ u))
    rw [div_eq_mul_inv, hfac ζ, hcpf]; ring
  have hsum_eq : (∑ α ∈ S, (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      circleIntegral (fun ζ => H α ζ * singPsi b k ζ u / singFun b (Fin.cons ζ u)) α ρ) =
      ((w₀ - w₁) * (w₀ - w₂))⁻¹ *
        (∑ α ∈ S, (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          circleIntegral (fun ζ => (ζ - w₀)⁻¹ • (H α ζ * singPsi b k ζ u)) α ρ) +
      ((w₁ - w₀) * (w₁ - w₂))⁻¹ *
        (∑ α ∈ S, (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          circleIntegral (fun ζ => (ζ - w₁)⁻¹ • (H α ζ * singPsi b k ζ u)) α ρ) +
      ((w₂ - w₀) * (w₂ - w₁))⁻¹ *
        (∑ α ∈ S, (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          circleIntegral (fun ζ => (ζ - w₂)⁻¹ • (H α ζ * singPsi b k ζ u)) α ρ) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [hsplit α hα]; ring
  rw [hsum_eq, hterm w₀ (by simp), hterm w₁ (by simp), hterm w₂ (by simp)]
  simp only [div_eq_mul_inv]; ring

/-- Three-point Lagrange interpolation identity for the residue coefficients! -/
lemma residue_lagrange_sum (b : Bool) {u : CAff 3} {w₀ w₁ w₂ : ℂ}
    (hfac : ∀ ζ : ℂ, singFun b (Fin.cons ζ u) = (ζ - w₀) * (ζ - w₁) * (ζ - w₂))
    (h01 : w₀ ≠ w₁) (h02 : w₀ ≠ w₂) (h12 : w₁ ≠ w₂) (val : ℂ → ℂ) :
    let rk (k : Fin 3) : ℂ :=
      val w₀ * singPsi b k w₀ u / ((w₀ - w₁) * (w₀ - w₂)) +
      val w₁ * singPsi b k w₁ u / ((w₁ - w₀) * (w₁ - w₂)) +
      val w₂ * singPsi b k w₂ u / ((w₂ - w₀) * (w₂ - w₁))
    ∀ w ∈ ({w₀, w₁, w₂} : Set ℂ), rk 0 + rk 1 * w + rk 2 * w ^ 2 = val w := by
  intro rk
  -- Extract Vieta formulas `w₀ + w₁ + w₂ = 0` and `singLin b u = w₀ w₁ + w₀ w₂ + w₁ w₂`!
  have he : ∀ ζ : ℂ, ζ ^ 3 + singLin b u * ζ + singCst u =
      (ζ - w₀) * (ζ - w₁) * (ζ - w₂) := fun ζ => (singFun_cons b ζ u).symm.trans (hfac ζ)
  have he0 := he 0; have he1 := he 1; have hem1 := he (-1)
  have hsum : w₀ + w₁ + w₂ = 0 := by linear_combination (he1 + hem1 - 2 * he0) / 2
  have hlin : singLin b u = w₀ * w₁ + w₀ * w₂ + w₁ * w₂ := by
    linear_combination (he1 - hem1) / 2
  have d01 := sub_ne_zero.mpr h01; have d02 := sub_ne_zero.mpr h02
  have d12 := sub_ne_zero.mpr h12; have d10 := sub_ne_zero.mpr h01.symm
  have d20 := sub_ne_zero.mpr h02.symm; have d21 := sub_ne_zero.mpr h12.symm
  have hw2 : w₂ = -(w₀ + w₁) := by linear_combination hsum
  intro w hw
  simp only [rk, singPsi, hlin]
  rcases hw with rfl | rfl | rfl
  · field_simp [d01, d02, d12, d10, d20, d21]; subst hw2; ring
  · field_simp [d01, d02, d12, d10, d20, d21]; subst hw2; ring
  · field_simp [d01, d02, d12, d10, d20, d21]; subst hw2; ring

/-- Local residue construction around any `u₀ ∈ B(0, δ / 4) \ {0}` giving holomorphic
`rk : Fin 3 → CAff 3 → ℂ` on an open ball around `u₀` that evaluates to the canonical
residue sum whenever `singDisc b u ≠ 0`. -/
lemma local_residue_coeff (b : Bool) (W : TopologicalSpace.Opens (singSpace b).space.Carrier)
    (h : (blowupVariety b).analytify.Sec
      (W.comap ⟨blowdownBase b, continuous_blowdownBase b⟩))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsubW : ∀ (w : ℂ) (u : CAff 3), ‖w‖ < δ → ‖u‖ < δ / 4 →
      ∀ hfz : singFun b (Fin.cons w u) = 0,
        (⟨Fin.cons w u, Set.mem_univ _, fun _ => hfz⟩ : SingCarrier b) ∈ W)
    {u₀ : CAff 3} (hu₀ : ‖u₀‖ < δ / 4) (hu₀0 : u₀ ≠ 0) :
    ∃ (η : ℝ) (rk : Fin 3 → CAff 3 → ℂ),
      0 < η ∧ Metric.ball u₀ η ⊆ Metric.ball 0 (δ / 4) \ {0} ∧
      (∀ k, DifferentiableOn ℂ (rk k) (Metric.ball u₀ η)) ∧
      (∀ u ∈ Metric.ball u₀ η, ∀ (hun : ‖u‖ < δ / 4) (hu0 : u ≠ 0) (w₀ w₁ w₂ : ℂ),
        (∀ ζ, singFun b (Fin.cons ζ u) = (ζ - w₀) * (ζ - w₁) * (ζ - w₂)) →
        w₀ ≠ w₁ → w₀ ≠ w₂ → w₁ ≠ w₂ →
        ∀ k, rk k u =
          let val (w : ℂ) : ℂ :=
            if hfw : singFun b (Fin.cons w u) = 0 then
              have hne : (Fin.cons w u : CAff 4) ≠ 0 := fun h0 =>
                hu0 (funext fun a => by simpa using congrFun h0 a.succ)
              have hwb : ‖w‖ < δ / 2 := singFun_root_bound b hδ0 hδ1 hun hfw
              h.1 ⟨blowupInvFun b (Fin.cons w u) hne hfw,
                hsubW w u (by linarith) hun hfw⟩
            else 0
          val w₀ * singPsi b k w₀ u / ((w₀ - w₁) * (w₀ - w₂)) +
          val w₁ * singPsi b k w₁ u / ((w₁ - w₀) * (w₁ - w₂)) +
          val w₂ * singPsi b k w₂ u / ((w₂ - w₀) * (w₂ - w₁))) := by
  obtain ⟨β₀, β₁, β₂, hfac₀, _⟩ := depressed_cubic_roots (singLin b u₀) (singCst u₀)
  let S : Finset ℂ := {β₀, β₁, β₂}
  have hS_zero : ∀ α ∈ S, singFun b (Fin.cons α u₀) = 0 := by
    intro α hα
    rw [singFun_cons, hfac₀ α]
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hα
    rcases hα with rfl | rfl | rfl <;> ring
  have hS_lt : ∀ α ∈ S, ‖α‖ < δ / 2 :=
    fun α hα => singFun_root_bound b hδ0 hδ1 hu₀ (hS_zero α hα)
  -- At each `α ∈ S`, get an ambient holomorphic extension `H_α` on `B(α, r_α) × B(u₀, r_α)`!
  have hexH : ∀ α : ℂ, ∃ (rα : ℝ) (Hα : CAff 4 → ℂ), 0 < rα ∧
      (α ∈ S → DifferentiableOn ℂ Hα
        {z : CAff 4 | dist (z 0) α < rα ∧ dist (Fin.tail z) u₀ < rα} ∧
        ∀ x : W.comap ⟨blowdownBase b, continuous_blowdownBase b⟩,
          dist (x.1.1.1 0) α < rα → dist (Fin.tail x.1.1.1) u₀ < rα →
          h.1 x = Hα x.1.1.1) := by
    intro α
    by_cases hα : α ∈ S
    · have hne : (Fin.cons α u₀ : CAff 4) ≠ 0 := fun h0 =>
        hu₀0 (funext fun a => by simpa using congrFun h0 a.succ)
      have hwW := hsubW α u₀ (by linarith [hS_lt α hα]) hu₀ (hS_zero α hα)
      obtain ⟨Ω, hΩ, Hα, hzΩ, hHd, hHe⟩ := sing_smooth_ext b W h ⟨_, hwW⟩ hne
      obtain ⟨rα, hrα, hball⟩ := Metric.isOpen_iff.mp hΩ (Fin.cons α u₀) hzΩ
      have hsub : {z : CAff 4 | dist (z 0) α < rα ∧ dist (Fin.tail z) u₀ < rα} ⊆ Ω := by
        intro z ⟨h1, h2⟩
        refine hball (dist_pi_lt_iff hrα |>.mpr fun k => Fin.cases h1 (fun a => ?_) k)
        exact lt_of_le_of_lt (dist_le_pi_dist (Fin.tail z) u₀ a) h2
      exact ⟨rα, Hα, hrα, fun _ => ⟨hHd.mono hsub, fun x h1 h2 => hHe x (hsub ⟨h1, h2⟩)⟩⟩
    · exact ⟨1, 0, zero_lt_one, fun h' => absurd h' hα⟩
  choose rα Hα hrα hHspec using hexH
  -- Choose `ρ > 0` small so `2 * ρ < rα α` for all `α ∈ S`, `ρ < δ / 4`, and `closedBall α ρ`
  -- are pairwise disjoint for distinct `α, β ∈ S`!
  have hS_ne : S.Nonempty := ⟨β₀, by simp [S]⟩
  let rmin : ℝ := S.inf' hS_ne rα
  have hrmin : 0 < rmin := (Finset.lt_inf'_iff hS_ne).mpr fun α _ => hrα α
  let pairs : Finset (ℂ × ℂ) := (S ×ˢ S).filter fun p => p.1 ≠ p.2
  let sep : ℝ := if hp : pairs.Nonempty then
      pairs.inf' hp (fun p => dist p.1 p.2 / 3) else 1
  have hsep : 0 < sep := by
    dsimp only [sep]
    split_ifs with hp
    · refine (Finset.lt_inf'_iff hp).mpr fun p hpm => ?_
      have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hpm).2
      exact div_pos (dist_pos.mpr hne) (by norm_num)
    · exact zero_lt_one
  let ρ : ℝ := min (rmin / 3) (min (δ / 8) sep)
  have hρ : 0 < ρ := lt_min (by positivity) (lt_min (by positivity) hsep)
  have hρ_lt_rα : ∀ α ∈ S, 2 * ρ < rα α := fun α hα => by
    have h1 : ρ ≤ rmin / 3 := min_le_left _ _
    have h2 : rmin ≤ rα α := Finset.inf'_le rα hα
    linarith
  have hdisj : ∀ α ∈ S, ∀ β ∈ S, α ≠ β →
      Disjoint (Metric.closedBall α ρ) (Metric.closedBall β ρ) := by
    intro α hα β hβ hne
    have hpm : (α, β) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hα, hβ⟩, hne⟩
    have hρ_sep : ρ ≤ dist α β / 3 := by
      refine le_trans (le_trans (min_le_right _ _) (min_le_right _ _)) ?_
      dsimp only [sep]; rw [dif_pos ⟨(α, β), hpm⟩]
      exact Finset.inf'_le (fun p : ℂ × ℂ => dist p.1 p.2 / 3) hpm
    refine Set.disjoint_left.mpr fun z hz1 hz2 => ?_
    have hd := dist_triangle_right α β z
    have h1 := Metric.mem_closedBall.mp hz1
    have h2 := Metric.mem_closedBall.mp hz2
    have htri := dist_triangle_left α β z
    have hpos : 0 < dist α β := dist_pos.mpr hne
    linarith
  -- Compact set `K = closedBall 0 δ \ ⋃ α ∈ S, ball α (ρ / 2)` avoids all roots of `f_b(·, u₀)`!
  let Uballs : Set ℂ := ⋃ α ∈ (S : Set ℂ), Metric.ball α (ρ / 2)
  have hUballs : IsOpen Uballs := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  let K : Set ℂ := Metric.closedBall 0 δ \ Uballs
  have hKcomp : IsCompact K := (isCompact_closedBall 0 δ).diff hUballs
  have hK_ne : ∀ ζ ∈ K, singFun b (Fin.cons ζ u₀) ≠ 0 := by
    intro ζ ⟨_, hnot⟩ h0
    rw [singFun_cons, hfac₀ ζ, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero,
      sub_eq_zero] at h0
    have hmemS : ζ ∈ S := by rcases h0 with (rfl | rfl) | rfl <;> simp [S]
    exact hnot (Set.mem_biUnion hmemS (Metric.mem_ball_self (half_pos hρ)))
  -- Uniform lower bound `m > 0` on `‖singFun b (Fin.cons ζ u₀)‖` for `ζ ∈ K`!
  obtain ⟨m, hm, hm_le⟩ : ∃ m : ℝ, 0 < m ∧ ∀ ζ ∈ K, m ≤ ‖singFun b (Fin.cons ζ u₀)‖ := by
    rcases K.eq_empty_or_nonempty with he | hne
    · exact ⟨1, zero_lt_one, fun ζ hζ => absurd (he ▸ hζ) (Set.notMem_empty ζ)⟩
    · have hcont : Continuous (fun ζ : ℂ => ‖singFun b (Fin.cons ζ u₀)‖) :=
        continuous_norm.comp ((differentiable_singFun b).continuous.comp
          (continuous_pi fun k => Fin.cases continuous_id (fun _ => continuous_const) k))
      obtain ⟨ζ₀, hζ₀, hmin⟩ := hKcomp.exists_isMinOn hne hcont.continuousOn
      exact ⟨‖singFun b (Fin.cons ζ₀ u₀)‖, norm_pos_iff.mpr (hK_ne ζ₀ hζ₀),
        fun ζ hζ => hmin hζ⟩
  -- Shrink `η > 0` so for `dist u u₀ < η` and `‖ζ‖ ≤ δ`, `‖f_b(ζ, u) - f_b(ζ, u₀)‖ < m / 2`!
  have hdiff_cont : ContinuousAt
      (fun u : CAff 3 => (‖singLin b u - singLin b u₀‖ * δ + ‖singCst u - singCst u₀‖ : ℝ)) u₀ :=
          by
    have hcl : Continuous (singLin b) := by
      cases b
      · exact continuous_const
      · exact ((continuous_apply 0).mul (continuous_apply 1)).mul (continuous_apply 2)
    have hcc : Continuous singCst :=
      (((continuous_apply 0).pow 3).add ((continuous_apply 1).pow 3)).add
        ((continuous_apply 2).pow 3)
    exact (((continuous_norm.comp (hcl.sub continuous_const)).mul continuous_const).add
      (continuous_norm.comp (hcc.sub continuous_const))).continuousAt
  have hev_m : ∀ᶠ u : CAff 3 in 𝓝 u₀,
      ‖singLin b u - singLin b u₀‖ * δ + ‖singCst u - singCst u₀‖ < m / 2 :=
    hdiff_cont.tendsto.eventually (gt_mem_nhds (by simp [half_pos hm]))
  obtain ⟨η₀, hη₀, hη₀_spec⟩ := Metric.eventually_nhds_iff.mp hev_m
  let η : ℝ := min η₀ (min (rmin / 2) (min (δ / 4 - ‖u₀‖) (‖u₀‖ / 2)))
  have hη : 0 < η := lt_min hη₀ (lt_min (half_pos hrmin)
    (lt_min (sub_pos.mpr hu₀) (half_pos (norm_pos_iff.mpr hu₀0))))
  have hball_sub : Metric.ball u₀ η ⊆ Metric.ball 0 (δ / 4) \ {0} := by
    intro u hu
    have hd : ‖u - u₀‖ < η := by simpa [dist_eq_norm] using Metric.mem_ball.mp hu
    have hd1 : ‖u - u₀‖ < δ / 4 - ‖u₀‖ :=
      lt_of_lt_of_le hd ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hd2 : ‖u - u₀‖ < ‖u₀‖ / 2 :=
      lt_of_lt_of_le hd ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have htri1 : ‖u‖ ≤ ‖u₀‖ + ‖u - u₀‖ := by
      simpa using norm_add_le u₀ (u - u₀)
    have htri2 : ‖u₀‖ ≤ ‖u‖ + ‖u - u₀‖ := by
      have := norm_add_le u (u₀ - u); rwa [add_sub_cancel, norm_sub_rev] at this
    refine ⟨by rw [Metric.mem_ball, dist_zero_right]; linarith, fun h0 => ?_⟩
    have hu₀p : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀0
    rw [h0] at htri2 hd2; simp only [norm_zero, zero_add, zero_sub, norm_neg] at htri2 hd2
    linarith
  have hfb_K : ∀ u ∈ Metric.ball u₀ η, ∀ ζ ∈ K, singFun b (Fin.cons ζ u) ≠ 0 := by
    intro u hu ζ hζ h0
    have hpert : ‖singFun b (Fin.cons ζ u) - singFun b (Fin.cons ζ u₀)‖ < m / 2 := by
      have heq : singFun b (Fin.cons ζ u) - singFun b (Fin.cons ζ u₀) =
          (singLin b u - singLin b u₀) * ζ + (singCst u - singCst u₀) := by
        rw [singFun_cons, singFun_cons]; ring
      rw [heq]
      have hζd : ‖ζ‖ ≤ δ := by simpa using Metric.mem_closedBall.mp hζ.1
      have hbd := hη₀_spec (lt_of_lt_of_le (Metric.mem_ball.mp hu) (min_le_left _ _))
      calc
        ‖(singLin b u - singLin b u₀) * ζ + (singCst u - singCst u₀)‖
            ≤ ‖singLin b u - singLin b u₀‖ * ‖ζ‖ + ‖singCst u - singCst u₀‖ := by
              rw [← norm_mul]; exact norm_add_le _ _
        _ ≤ ‖singLin b u - singLin b u₀‖ * δ + ‖singCst u - singCst u₀‖ := by gcongr
        _ < m / 2 := hbd
    rw [h0, zero_sub, norm_neg] at hpert
    linarith [hm_le ζ hζ]
  let c2pi : ℂ := (2 * (Real.pi : ℂ) * Complex.I)⁻¹
  let rk (k : Fin 3) (u : CAff 3) : ℂ :=
    ∑ α ∈ S, c2pi * circleIntegral
      (fun ζ => Hα α (Fin.cons ζ u) * singPsi b k ζ u / singFun b (Fin.cons ζ u)) α ρ
  refine ⟨η, rk, hη, hball_sub, fun k => ?_, ?_⟩
  · -- Holomorphicity of `rk k` on `Metric.ball u₀ η`!
    refine DifferentiableOn.fun_sum fun α hα => DifferentiableOn.const_mul ?_ _
    let Vα : Set ℂ := {ζ : ℂ | ρ / 2 < dist ζ α ∧ dist ζ α < 3 * ρ / 2}
    have hVα : IsOpen Vα :=
      (isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
        (isOpen_lt (continuous_id.dist continuous_const) continuous_const)
    have hsph : Metric.sphere α |ρ| ⊆ Vα := fun ζ hζ => by
      rw [Metric.mem_sphere, abs_of_pos hρ] at hζ
      exact ⟨by linarith, by linarith⟩
    have hVα_K : Vα ⊆ K := by
      intro ζ ⟨h1, h2⟩
      have hρ8 : ρ ≤ δ / 8 := (min_le_right _ _).trans (min_le_left _ _)
      have hζnorm : ‖ζ‖ ≤ δ := by
        have htri : ‖ζ‖ ≤ ‖α‖ + dist ζ α := by
          simpa [dist_eq_norm] using norm_add_le α (ζ - α)
        linarith [hS_lt α hα]
      refine ⟨by rwa [Metric.mem_closedBall, dist_zero_right], fun hmem => ?_⟩
      rcases Set.mem_iUnion₂.mp hmem with ⟨β, hβ, hζβ⟩
      by_cases hαβ : α = β
      · subst hαβ; linarith [Metric.mem_ball.mp hζβ]
      · have hpm : (α, β) ∈ pairs :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hα, hβ⟩, hαβ⟩
        have hρs : ρ ≤ dist α β / 3 := by
          refine le_trans ((min_le_right _ _).trans (min_le_right _ _)) ?_
          dsimp only [sep]; rw [dif_pos ⟨(α, β), hpm⟩]
          exact Finset.inf'_le (fun p : ℂ × ℂ => dist p.1 p.2 / 3) hpm
        have htri := dist_triangle_left α β ζ
        have h3 := Metric.mem_ball.mp hζβ
        linarith
    refine differentiableOn_circleIntegral_param Metric.isOpen_ball hVα α ρ hsph _ ?_
    have hcons_d : Differentiable ℂ (fun p : CAff 3 × ℂ => (Fin.cons p.2 p.1 : CAff 4)) :=
      diff_cons_pair
    have hHd : DifferentiableOn ℂ (fun p : CAff 3 × ℂ => Hα α (Fin.cons p.2 p.1))
        (Metric.ball u₀ η ×ˢ Vα) := by
      refine (hHspec α hα).1.comp hcons_d.differentiableOn fun p ⟨hp1, hp2⟩ => ⟨?_, ?_⟩
      · simp only [Fin.cons_zero]; linarith [hp2.2, hρ_lt_rα α hα]
      · simp only [Fin.tail_cons]
        have h1 : η ≤ rmin / 2 := (min_le_right _ _).trans (min_le_left _ _)
        have h2 : rmin ≤ rα α := Finset.inf'_le rα hα
        linarith [Metric.mem_ball.mp hp1, hrmin]
    have hpsi_d : Differentiable ℂ (fun p : CAff 3 × ℂ => singPsi b k p.2 p.1) := by
      have hlin_d : Differentiable ℂ (fun p : CAff 3 × ℂ => singLin b p.1) := by
        cases b
        · exact differentiable_const 0
        · simp only [singLin, ↓reduceIte]
          have pr : ∀ a : Fin 3, Differentiable ℂ (fun p : CAff 3 × ℂ => p.1 a) := fun a =>
            ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) a).differentiable).comp
              differentiable_fst
          exact ((pr 0).mul (pr 1)).mul (pr 2)
      fin_cases k <;> simp only [singPsi]
      · exact (differentiable_snd.pow 2).add hlin_d
      · exact differentiable_snd
      · exact differentiable_const 1
    exact diffOn_div (hHd.mul hpsi_d.differentiableOn)
      ((differentiable_singFun b).comp hcons_d).differentiableOn
      fun p ⟨hp1, hp2⟩ => hfb_K p.1 hp1 p.2 (hVα_K hp2)
  · -- Canonical residue evaluation when `singFun b (Fin.cons · u)` has 3 distinct roots!
    intro u hu hun hu0 w₀ w₁ w₂ hfac h01 h02 h12 k
    have hu_in := hball_sub hu
    have hu_norm : ‖u‖ < δ / 4 := by simpa using Metric.mem_ball.mp hu_in.1
    have hu_ne : u ≠ 0 := hu_in.2
    have hcov : ∀ w ∈ ({w₀, w₁, w₂} : Set ℂ), ∃ α ∈ S, w ∈ Metric.ball α ρ := by
      intro w hw
      have hfw : singFun b (Fin.cons w u) = 0 := by
        rw [hfac w]; rcases hw with rfl | rfl | rfl <;> ring
      have hwb : ‖w‖ < δ / 2 := singFun_root_bound b hδ0 hδ1 hu_norm hfw
      have hnotK : w ∉ K := fun hwK => hfb_K u hu w hwK hfw
      have hwcb : w ∈ Metric.closedBall (0 : ℂ) δ := by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith
      have hwU : w ∈ Uballs := by_contra fun hn => hnotK ⟨hwcb, hn⟩
      rcases Set.mem_iUnion₂.mp hwU with ⟨α, hα, hwα⟩
      exact ⟨α, hα, Metric.ball_subset_ball (by linarith) hwα⟩
    let valFn (w : ℂ) : ℂ :=
      if hfw : singFun b (Fin.cons w u) = 0 then
        h.1 ⟨blowupInvFun b (Fin.cons w u)
          (fun h0 => hu0 (funext fun a => by simpa using congrFun h0 a.succ)) hfw,
          hsubW w u (by linarith [singFun_root_bound b hδ0 hδ1 hun hfw]) hun hfw⟩
      else 0
    refine residue_eval_canonical b k hfac h01 h02 h12 valFn hρ hdisj hcov
      (fun α ζ => Hα α (Fin.cons ζ u)) (fun α hα => ⟨2 * ρ, by linarith, ?_⟩)
      (fun α hα w hw hwα => ?_)
    · have hc : Differentiable ℂ (fun ζ : ℂ => (Fin.cons ζ u : CAff 4)) :=
        diff_cons_left u
      refine (hHspec α hα).1.comp hc.differentiableOn fun ζ hζ => ⟨?_, ?_⟩
      · exact lt_trans (Metric.mem_ball.mp hζ) (hρ_lt_rα α hα)
      · have h1 : η ≤ rmin / 2 := (min_le_right _ _).trans (min_le_left _ _)
        have h2 : rmin ≤ rα α := Finset.inf'_le rα hα
        exact lt_of_lt_of_le (Metric.mem_ball.mp hu) (by linarith)
    · have hfw : singFun b (Fin.cons w u) = 0 := by
        rw [hfac w]; rcases hw with rfl | rfl | rfl <;> ring
      dsimp only [valFn]; rw [dif_pos hfw]
      have hne : (Fin.cons w u : CAff 4) ≠ 0 :=
        fun h0 => hu_ne (by ext a; exact congrFun h0 a.succ)
      have hwb : ‖w‖ < δ / 2 := singFun_root_bound b hδ0 hδ1 hu_norm hfw
      refine ((hHspec α hα).2 ⟨blowupInvFun b (Fin.cons w u) hne hfw,
        hsubW w u (by linarith) hu_norm hfw⟩ ?_ ?_).symm
      · exact lt_trans (Metric.mem_ball.mp hwα) (by linarith [hρ_lt_rα α hα])
      · have h1 : η ≤ rmin / 2 := (min_le_right _ _).trans (min_le_left _ _)
        have h2 : rmin ≤ rα α := Finset.inf'_le rα hα
        exact lt_of_lt_of_le (Metric.mem_ball.mp hu) (by linarith)

/-- Continuity of roots: any root `(w₁, u₁)` of `singFun b (Fin.cons w₁ u₁) = 0` is in the
closure of `{(w, u) | singFun b (Fin.cons w u) = 0 ∧ u 1 ≠ 0 ∧ singDisc b u ≠ 0}`! -/
lemma exists_nearby_simple_root (b : Bool) (w₁ : ℂ) (u₁ : CAff 3)
    (hfw₁ : singFun b (Fin.cons w₁ u₁) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (w : ℂ) (u : CAff 3), dist w w₁ < ε ∧ dist u u₁ < ε ∧
      singFun b (Fin.cons w u) = 0 ∧ u 1 ≠ 0 ∧ singDisc b u ≠ 0 := by
  obtain ⟨r₀, r₁, r₂, hfac₁, _⟩ := depressed_cubic_roots (singLin b u₁) (singCst u₁)
  -- Pick small radius `0 < ρ < ε` so `f_b(ζ, u₁) ≠ 0` for `0 < dist ζ w₁ ≤ ρ`!
  let droot (r : ℂ) : ℝ := if r = w₁ then ε else dist r w₁
  have hdpos : ∀ r, 0 < droot r := fun r => by
    dsimp only [droot]; split_ifs with h; exact hε; exact dist_pos.mpr h
  let ρ : ℝ := min (ε / 2) (min (droot r₀ / 2) (min (droot r₁ / 2) (droot r₂ / 2)))
  have hρ : 0 < ρ := lt_min (half_pos hε) (lt_min (half_pos (hdpos r₀))
    (lt_min (half_pos (hdpos r₁)) (half_pos (hdpos r₂))))
  have hρ_lt_ε : ρ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  -- Lower bound `(ρ)^3 ≤ ‖singFun b (Fin.cons ζ u₁)‖` on `Metric.sphere w₁ ρ`!
  have hsph_lb : ∀ ζ ∈ Metric.sphere w₁ ρ, ρ ^ 3 ≤ ‖singFun b (Fin.cons ζ u₁)‖ := by
    intro ζ hζ
    have hdζ : dist ζ w₁ = ρ := Metric.mem_sphere.mp hζ
    have hfac_lb : ∀ r ∈ ({r₀, r₁, r₂} : Set ℂ), ρ ≤ ‖ζ - r‖ := by
      intro r hr
      by_cases hrw : r = w₁
      · subst hrw; rw [← dist_eq_norm, hdζ]
      · have hρd : ρ ≤ droot r / 2 := by
          rcases hr with rfl | rfl | rfl
          · exact (min_le_right _ _).trans (min_le_left _ _)
          · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
          · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
        simp only [droot, if_neg hrw] at hρd
        have htri := dist_triangle r ζ w₁
        have hdζ : dist ζ w₁ = ρ := by rwa [Metric.mem_sphere] at hζ
        rw [← dist_eq_norm, dist_comm ζ r]
        linarith [show 2 * ρ ≤ dist r w₁ by linarith]
    rw [singFun_cons, hfac₁ ζ, norm_mul, norm_mul]
    calc
      ρ ^ 3 = ρ * ρ * ρ := by ring
      _ ≤ ‖ζ - r₀‖ * ‖ζ - r₁‖ * ‖ζ - r₂‖ :=
        mul_le_mul (mul_le_mul (hfac_lb r₀ (by simp)) (hfac_lb r₁ (by simp))
          (le_of_lt hρ) (norm_nonneg _)) (hfac_lb r₂ (by simp)) (le_of_lt hρ)
          (by positivity)
  -- Pick `u` close to `u₁` with `u 1 ≠ 0`, `singDisc b u ≠ 0`, and
  -- `‖singFun b (Fin.cons w₁ u)‖ < ρ ^ 3`!
  have hcont_u : ContinuousAt (fun u : CAff 3 => singFun b (Fin.cons w₁ u)) u₁ :=
    ((differentiable_singFun b).continuous.comp
      (continuous_pi fun k => Fin.cases continuous_const (fun a =>
          continuous_apply a) k)).continuousAt
  have hev : ∀ᶠ u : CAff 3 in 𝓝 u₁, ‖singFun b (Fin.cons w₁ u)‖ < (ρ / 2) ^ 3 := by
    have : Filter.Tendsto (fun u : CAff 3 => ‖singFun b (Fin.cons w₁ u)‖) (𝓝 u₁) (𝓝 0) := by
      simpa [hfw₁] using hcont_u.norm.tendsto
    exact this.eventually (gt_mem_nhds (pow_pos (half_pos hρ) 3))
  obtain ⟨η, hη, hη_spec⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨u, hud, hu1, hudisc⟩ := exists_nearby_singDisc_ne_zero b u₁ (lt_min hη hε)
  obtain ⟨s₀, s₁, s₂, hfac_u, _⟩ := depressed_cubic_roots (singLin b u) (singCst u)
  -- Since `‖(w₁ - s₀)(w₁ - s₁)(w₁ - s₂)‖ < (ρ / 2)^3`, at least one `s_j` has `dist s_j w₁ < ρ`!
  have hprod_lt : ‖w₁ - s₀‖ * ‖w₁ - s₁‖ * ‖w₁ - s₂‖ < (ρ / 2) ^ 3 := by
    have := hη_spec (lt_of_lt_of_le hud (min_le_left _ _))
    rwa [singFun_cons, hfac_u w₁, norm_mul, norm_mul] at this
  have hex_s : ∃ w ∈ ({s₀, s₁, s₂} : Set ℂ), dist w w₁ < ρ := by
    by_contra hall; push Not at hall
    have h0 : ρ / 2 ≤ ‖w₁ - s₀‖ := by
      have := hall s₀ (by simp); rw [dist_comm, dist_eq_norm] at this; linarith
    have h1 : ρ / 2 ≤ ‖w₁ - s₁‖ := by
      have := hall s₁ (by simp); rw [dist_comm, dist_eq_norm] at this; linarith
    have h2 : ρ / 2 ≤ ‖w₁ - s₂‖ := by
      have := hall s₂ (by simp); rw [dist_comm, dist_eq_norm] at this; linarith
    have hge : (ρ / 2) ^ 3 ≤ ‖w₁ - s₀‖ * ‖w₁ - s₁‖ * ‖w₁ - s₂‖ := by
      calc
        (ρ / 2) ^ 3 = (ρ / 2) * (ρ / 2) * (ρ / 2) := by ring
        _ ≤ ‖w₁ - s₀‖ * ‖w₁ - s₁‖ * ‖w₁ - s₂‖ :=
          mul_le_mul (mul_le_mul h0 h1 (by positivity) (norm_nonneg _)) h2
            (by positivity) (by positivity)
    linarith [hsph_lb]
  obtain ⟨w, hws, hwd⟩ := hex_s
  refine ⟨w, u, lt_trans hwd hρ_lt_ε, lt_of_lt_of_le hud (min_le_right _ _), ?_, hu1, hudisc⟩
  rw [singFun_cons, hfac_u w]
  rcases hws with rfl | rfl | rfl <;> ring

/-- Origin ambient holomorphic extension (`0 ∈ W`): via glued residue coefficients on
`B(0, δ / 4) \ {0}` and 1D Cauchy-integral Hartogs extension across `0 ∈ ℂ^3`! -/
lemma sing_origin_ext (b : Bool) (W : TopologicalSpace.Opens (singSpace b).space.Carrier)
    (h : (blowupVariety b).analytify.Sec
      (W.comap ⟨blowdownBase b, continuous_blowdownBase b⟩))
    (h0W : singOrigin b ∈ W) :
    ∃ (Ω : Set (CAff 4)) (_ : IsOpen Ω) (H : CAff 4 → ℂ),
      (0 : CAff 4) ∈ Ω ∧ DifferentiableOn ℂ H Ω ∧
      ∀ x : W.comap ⟨blowdownBase b, continuous_blowdownBase b⟩,
        x.1.1.1 ∈ Ω → h.1 x = H x.1.1.1 := by
  obtain ⟨W', hW', hWeq⟩ := isOpen_induced_iff.mp W.isOpen
  have h0W' : (0 : CAff 4) ∈ W' := (Set.ext_iff.mp hWeq (singOrigin b)).mpr h0W
  obtain ⟨ρ, hρ, hballW'⟩ := Metric.isOpen_iff.mp hW' 0 h0W'
  let δ : ℝ := min (ρ / 2) 1
  have hδ0 : 0 < δ := lt_min (half_pos hρ) zero_lt_one
  have hδ1 : δ ≤ 1 := min_le_right _ _
  let ε : ℝ := δ / 4
  have hε : 0 < ε := by positivity
  have hsubW : ∀ (w : ℂ) (u : CAff 3), ‖w‖ < δ → ‖u‖ < δ / 4 →
      ∀ hfz : singFun b (Fin.cons w u) = 0,
        (⟨Fin.cons w u, Set.mem_univ _, fun _ => hfz⟩ : SingCarrier b) ∈ W := by
    intro w u hw hu hfz
    refine (Set.ext_iff.mp hWeq _).mp (hballW' ?_)
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hρ]
    have hδρ : δ < ρ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ)
    intro k; refine Fin.cases (lt_trans hw hδρ) (fun a => ?_) k
    exact lt_of_le_of_lt (norm_le_pi_norm u a) (by linarith)
  -- Glue the local residue coefficients `rk` over `U' = Metric.ball 0 ε \ {0}`!
  let U' : Set (CAff 3) := Metric.ball 0 ε \ {0}
  have hU' : IsOpen U' := Metric.isOpen_ball.sdiff isClosed_singleton
  have hloc := fun (p : U') => local_residue_coeff b W h hδ0 hδ1 hsubW
    (by simpa [ε] using Metric.mem_ball.mp p.2.1) p.2.2
  choose η locR hη hηsub hloc_diff hloc_eval using hloc
  let globR (k : Fin 3) (u : CAff 3) : ℂ :=
    open Classical in if hu : u ∈ U' then locR ⟨u, hu⟩ k u else 0
  -- Canonical value on `{u ∈ U' | singDisc b u ≠ 0}` implies any two `locR p₁, locR p₂` agree
  -- on `ball p₁ (η p₁) ∩ ball p₂ (η p₂)`!
  have hloc_agree : ∀ (p₁ p₂ : U') (k : Fin 3) (u : CAff 3),
      u ∈ Metric.ball p₁.1 (η p₁) → u ∈ Metric.ball p₂.1 (η p₂) →
      locR p₁ k u = locR p₂ k u := by
    intro p₁ p₂ k u hu1 hu2
    by_contra hne
    have hca1 : ContinuousAt (locR p₁ k) u :=
      (hloc_diff p₁ k).continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hu1)
    have hca2 : ContinuousAt (locR p₂ k) u :=
      (hloc_diff p₂ k).continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hu2)
    have hev_ne := (hca1.sub hca2).eventually_ne (sub_ne_zero.mpr hne)
    have hopen12 : IsOpen (Metric.ball p₁.1 (η p₁) ∩ Metric.ball p₂.1 (η p₂)) :=
      Metric.isOpen_ball.inter Metric.isOpen_ball
    obtain ⟨r, hr, hbr⟩ := Metric.eventually_nhds_iff.mp
      (hev_ne.and (hopen12.mem_nhds ⟨hu1, hu2⟩))
    obtain ⟨u', hu'd, _, hu'disc⟩ := exists_nearby_singDisc_ne_zero b u hr
    obtain ⟨hdiff_ne, hu'1, hu'2⟩ := hbr hu'd
    obtain ⟨w₀, w₁, w₂, hfac, hdist⟩ := depressed_cubic_roots (singLin b u') (singCst u')
    obtain ⟨h01, h02, h12⟩ := hdist hu'disc
    have hfac' : ∀ ζ, singFun b (Fin.cons ζ u') = (ζ - w₀) * (ζ - w₁) * (ζ - w₂) :=
      fun ζ => (singFun_cons b ζ u').trans (hfac ζ)
    have heq1 :=
        hloc_eval p₁ u' hu'1 (by simpa using Metric.mem_ball.mp (hηsub p₁ hu'1).1) (hηsub p₁
            hu'1).2 w₀ w₁ w₂ hfac' h01 h02 h12 k
    have heq2 :=
        hloc_eval p₂ u' hu'2 (by simpa using Metric.mem_ball.mp (hηsub p₂ hu'2).1) (hηsub p₂
            hu'2).2 w₀ w₁ w₂ hfac' h01 h02 h12 k
    exact hdiff_ne (sub_eq_zero.mpr (heq1.trans heq2.symm))
  have hglob_diff : ∀ k : Fin 3, DifferentiableOn ℂ (globR k) U' := by
    intro k u₀ hu₀
    let p₀ : U' := ⟨u₀, hu₀⟩
    have heq : ∀ u ∈ Metric.ball u₀ (η p₀), globR k u = locR p₀ k u := by
      intro u hu
      have huU : u ∈ U' := hηsub p₀ hu
      dsimp only [globR]; rw [dif_pos huU]
      exact hloc_agree ⟨u, huU⟩ p₀ k u (Metric.mem_ball_self (hη ⟨u, huU⟩)) hu
    exact (((hloc_diff p₀ k).congr heq).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hη p₀)))).differentiableWithinAt
  -- 3-line Hartogs extension of `globR k` from `ball 0 ε \ {0}` to `ball 0 (ε / 3)`!
  let c2pi : ℂ := (2 * (Real.pi : ℂ) * Complex.I)⁻¹
  have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  let extR (k : Fin 3) (u : CAff 3) : ℂ :=
    c2pi * circleIntegral (fun τ => globR k (Function.update u 0 τ) / (τ - u 0)) 0 (ε / 2)
  have hext_diff : ∀ k : Fin 3, DifferentiableOn ℂ (extR k) (Metric.ball 0 (ε / 3)) := by
    intro k
    refine DifferentiableOn.const_mul ?_ _
    let Vτ : Set ℂ := {τ : ℂ | 5 * ε / 12 < ‖τ‖ ∧ ‖τ‖ < 3 * ε / 4}
    have hVτ : IsOpen Vτ :=
      (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
    have hsph : Metric.sphere (0 : ℂ) |ε / 2| ⊆ Vτ := fun τ hτ => by
      rw [mem_sphere_zero_iff_norm, abs_of_pos (half_pos hε)] at hτ
      exact ⟨by linarith, by linarith⟩
    refine differentiableOn_circleIntegral_param Metric.isOpen_ball hVτ 0 (ε / 2) hsph _ ?_
    have hupd_d : Differentiable ℂ (fun p : CAff 3 × ℂ => Function.update p.1 0 p.2) := by
      refine differentiable_pi.mpr fun a => ?_
      fin_cases a
      · exact differentiable_snd
      · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ)
          1).differentiable).comp differentiable_fst
      · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ)
          2).differentiable).comp differentiable_fst
    have hupd_U' : ∀ p : CAff 3 × ℂ, p ∈ Metric.ball (0 : CAff 3) (ε / 3) ×ˢ Vτ →
        Function.update p.1 0 p.2 ∈ U' := by
      intro p ⟨hp1, hp2⟩
      have hp1n : ‖p.1‖ < ε / 3 := by simpa using Metric.mem_ball.mp hp1
      refine ⟨?_, fun h0 => ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε]
        intro a; fin_cases a
        · simpa using by linarith [hp2.2]
        · exact lt_of_le_of_lt (by simpa using norm_le_pi_norm p.1 1) (by linarith)
        · exact lt_of_le_of_lt (by simpa using norm_le_pi_norm p.1 2) (by linarith)
      · have : p.2 = 0 := by simpa using congrFun h0 0
        have h21 : 5 * ε / 12 < ‖p.2‖ := hp2.1; rw [this, norm_zero] at h21; linarith
    have hnum := (hglob_diff k).comp hupd_d.differentiableOn hupd_U'
    have hden : DifferentiableOn ℂ (fun p : CAff 3 × ℂ => p.2 - p.1 0)
        (Metric.ball 0 (ε / 3) ×ˢ Vτ) :=
      (differentiable_snd.sub
        (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 0).differentiable).comp
          differentiable_fst)).differentiableOn
    refine diffOn_div hnum hden fun p ⟨hp1, hp2⟩ h0 => ?_
    rw [sub_eq_zero] at h0
    have hu0_lt : ‖p.1 0‖ < ε / 3 :=
      lt_of_le_of_lt (norm_le_pi_norm p.1 0) (by simpa using Metric.mem_ball.mp hp1)
    rw [h0] at hp2; linarith [hp2.1]
  have hext_eq : ∀ k : Fin 3, ∀ u ∈ Metric.ball (0 : CAff 3) (ε / 3), u 1 ≠ 0 →
      extR k u = globR k u := by
    intro k u hu hu1
    have hun : ‖u‖ < ε / 3 := by simpa using Metric.mem_ball.mp hu
    have hslice : DifferentiableOn ℂ (fun τ : ℂ => globR k (Function.update u 0 τ))
        (Metric.ball 0 (3 * ε / 4)) := by
      have hd : Differentiable ℂ (fun τ : ℂ => Function.update u 0 τ) := by
        refine differentiable_pi.mpr fun a => ?_
        fin_cases a
        · exact differentiable_id
        · exact differentiable_const (u 1)
        · exact differentiable_const (u 2)
      refine (hglob_diff k).comp hd.differentiableOn fun τ hτ => ⟨?_, fun h0 => ?_⟩
      · have hτn : ‖τ‖ < 3 * ε / 4 := by simpa using Metric.mem_ball.mp hτ
        rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε]
        intro a; fin_cases a
        · simpa using by linarith
        · exact lt_of_le_of_lt (by simpa using norm_le_pi_norm u 1) (by linarith)
        · exact lt_of_le_of_lt (by simpa using norm_le_pi_norm u 2) (by linarith)
      · exact hu1 (by simpa using congrFun h0 1)
    have hdc : DiffContOnCl ℂ (fun τ : ℂ => globR k (Function.update u 0 τ))
        (Metric.ball 0 (ε / 2)) :=
      (hslice.mono (by
        rw [closure_ball 0 (ne_of_gt (half_pos hε))]
        exact Metric.closedBall_subset_ball (by linarith))).diffContOnCl
    have hu0_in : u 0 ∈ Metric.ball (0 : ℂ) (ε / 2) := by
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_le_of_lt (norm_le_pi_norm u 0) (by linarith)
    have hc := hdc.circleIntegral_sub_inv_smul hu0_in
    rw [Function.update_eq_self] at hc
    have hex : extR k u =
        c2pi * circleIntegral (fun τ => (τ - u 0)⁻¹ • globR k (Function.update u 0 τ))
          0 (ε / 2) := by
      simp only [extR]
      congr 1; refine circleIntegral.integral_congr (half_pos hε).le fun τ _ => ?_
      simp [smul_eq_mul, div_eq_inv_mul]
    rw [hex, hc, smul_eq_mul, inv_mul_cancel_left₀ h2pi_ne]
  -- Assemble the ambient holomorphic extension `H(z) = extR 0 u + extR 1 u * w + extR 2 u * w²`!
  let Ω : Set (CAff 4) := {z : CAff 4 | ‖z 0‖ < δ / 2 ∧ ‖Fin.tail z‖ < ε / 3}
  have hΩ : IsOpen Ω :=
    (isOpen_lt (continuous_norm.comp (continuous_apply 0)) continuous_const).inter
      (isOpen_lt (continuous_norm.comp (continuous_pi fun a => continuous_apply a.succ))
        continuous_const)
  have h0Ω : (0 : CAff 4) ∈ Ω := by
    refine ⟨by simp [half_pos hδ0], ?_⟩
    change ‖(0 : CAff 3)‖ < ε / 3; rw [norm_zero]; positivity
  let H : CAff 4 → ℂ := fun z =>
    extR 0 (Fin.tail z) + extR 1 (Fin.tail z) * z 0 + extR 2 (Fin.tail z) * z 0 ^ 2
  have htail_d : Differentiable ℂ (Fin.tail : CAff 4 → CAff 3) :=
    differentiable_pi.mpr fun a =>
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) a.succ).differentiable
  have hw_d : DifferentiableOn ℂ (fun z : CAff 4 => z 0) Ω :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) 0).differentiable.differentiableOn
  have hext_comp : ∀ k : Fin 3, DifferentiableOn ℂ (fun z : CAff 4 => extR k (Fin.tail z)) Ω :=
    fun k => (hext_diff k).comp htail_d.differentiableOn fun _ hz =>
      by rw [Metric.mem_ball, dist_zero_right]; exact hz.2
  have hH_diff : DifferentiableOn ℂ H Ω :=
    ((hext_comp 0).add ((hext_comp 1).mul hw_d)).add ((hext_comp 2).mul (hw_d.pow 2))
  -- Verify `h.1 x = H x.1.1.1`: first on `u 1 ≠ 0 ∧ singDisc b u ≠ 0`, then on `x.1.1.1 ≠ 0` by
  -- continuity + `exists_nearby_simple_root`, then on `x.1.1.1 = 0` by density of `X_b \ D_b`!
  have hagree_gen : ∀ (w : ℂ) (u : CAff 3) (hun : ‖u‖ < ε / 3) (hu1 : u 1 ≠ 0),
      singDisc b u ≠ 0 → ∀ hfw : singFun b (Fin.cons w u) = 0,
      have hne : (Fin.cons w u : CAff 4) ≠ 0 := fun h0 =>
        hu1 (show u 1 = 0 from congrFun h0 2)
      have huδ : ‖u‖ < δ / 4 := by linarith [show ε = δ / 4 from rfl]
      have hwb : ‖w‖ < δ / 2 := singFun_root_bound b hδ0 hδ1 huδ hfw
      h.1 ⟨blowupInvFun b (Fin.cons w u) hne hfw,
        hsubW w u (by linarith) huδ hfw⟩ = H (Fin.cons w u) := by
    intro w u hun hu1 hdisc hfw
    have hu_mem3 : u ∈ Metric.ball (0 : CAff 3) (ε / 3) := by
      rwa [Metric.mem_ball, dist_zero_right]
    have huU : u ∈ U' :=
      ⟨by rw [Metric.mem_ball, dist_zero_right]; linarith, fun h0 => hu1 (by rw [h0]; rfl)⟩
    simp only [H, Fin.cons_zero, Fin.tail_cons, hext_eq 0 u hu_mem3 hu1,
      hext_eq 1 u hu_mem3 hu1, hext_eq 2 u hu_mem3 hu1, globR, dif_pos huU]
    obtain ⟨w₀, w₁, w₂, hfac, hdist⟩ := depressed_cubic_roots (singLin b u) (singCst u)
    obtain ⟨h01, h02, h12⟩ := hdist hdisc
    have hfac' : ∀ ζ, singFun b (Fin.cons ζ u) = (ζ - w₀) * (ζ - w₁) * (ζ - w₂) :=
      fun ζ => (singFun_cons b ζ u).trans (hfac ζ)
    have hp_mem : u ∈ Metric.ball (⟨u, huU⟩ : U').1 (η ⟨u, huU⟩) :=
      Metric.mem_ball_self (hη ⟨u, huU⟩)
    rw [hloc_eval ⟨u,
        huU⟩ u hp_mem (by linarith [show ε = δ / 4 from rfl]) huU.2 w₀ w₁ w₂ hfac' h01 h02 h12 0,
      hloc_eval ⟨u,
          huU⟩ u hp_mem (by linarith [show ε = δ / 4 from rfl]) huU.2 w₀ w₁ w₂ hfac' h01 h02 h12 1,
      hloc_eval ⟨u,
          huU⟩ u hp_mem (by linarith [show ε = δ / 4 from rfl]) huU.2 w₀ w₁ w₂ hfac' h01 h02 h12 2]
    have hw_in : w ∈ ({w₀, w₁, w₂} : Set ℂ) := by
      have h0 := hfw; rw [hfac' w, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero,
        sub_eq_zero] at h0
      rcases h0 with (rfl | rfl) | rfl <;> simp
    have hrl := residue_lagrange_sum b hfac' h01 h02 h12
      (fun ζ : ℂ => if hfz : singFun b (Fin.cons ζ u) = 0 then
        have hne : (Fin.cons ζ u : CAff 4) ≠ 0 :=
          fun h0 => huU.2 (by ext a; exact congrFun h0 a.succ)
        have hwb : ‖ζ‖ < δ / 2 :=
          singFun_root_bound b hδ0 hδ1 (by linarith [show ε = δ / 4 from rfl]) hfz
        h.1 ⟨blowupInvFun b (Fin.cons ζ u) hne hfz,
          hsubW ζ u (by linarith) (by linarith [show ε = δ / 4 from rfl]) hfz⟩
      else 0) w hw_in
    dsimp only at hrl
    rw [hrl, dif_pos hfw]
  have hh_cont : Continuous h.1 := by
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨i, hxi⟩ := (blowupVariety b).cover x.1
    obtain ⟨Ωc, gc, hΩc, hzc, hgc, hge⟩ := h.2 x i hxi
    have htc : ContinuousAt (fun y : W.comap ⟨blowdownBase b, continuous_blowdownBase b⟩ =>
        blowupToAff b i y.1) x :=
      (((blowupVariety b).continuousOn_toAff i).continuousAt
        (((blowupVariety b).isOpen_domain i).mem_nhds hxi)).comp
        continuous_subtype_val.continuousAt
    have hgc_at : ContinuousAt (fun y : W.comap ⟨blowdownBase b, continuous_blowdownBase b⟩ =>
        gc (blowupToAff b i y.1)) x :=
      ContinuousAt.comp (f := fun y : W.comap ⟨blowdownBase b, continuous_blowdownBase b⟩ =>
        blowupToAff b i y.1) (g := gc) (hgc.continuousOn.continuousAt (hΩc.mem_nhds hzc)) htc
    have hev_eq : h.1 =ᶠ[𝓝 x] fun y => gc (blowupToAff b i y.1) := by
      filter_upwards [(((blowupVariety b).isOpen_domain i).preimage
          continuous_subtype_val).mem_nhds
        hxi, htc.preimage_mem_nhds (hΩc.mem_nhds hzc)] with y hyi hyc
      exact hge y hyi hyc
    exact hgc_at.congr hev_eq.symm
  have hagree_nz : ∀ x : W.comap ⟨blowdownBase b, continuous_blowdownBase b⟩,
      x.1.1.1 ∈ Ω → x.1.1.1 ≠ 0 → h.1 x = H x.1.1.1 := by
    intro x hxΩ hx0
    by_contra hne
    have hdiff_at : ContinuousAt
        (fun y : W.comap ⟨blowdownBase b, continuous_blowdownBase b⟩ => h.1 y - H y.1.1.1) x :=
      hh_cont.continuousAt.sub
        (ContinuousAt.comp (g := H)
          (f := fun y : W.comap ⟨blowdownBase b, continuous_blowdownBase b⟩ => y.1.1.1)
          (hH_diff.continuousOn.continuousAt (hΩ.mem_nhds hxΩ))
          ((continuous_fst.comp (continuous_subtype_val.comp
            continuous_subtype_val)).continuousAt))
    -- Map `z ↦ blowupInvFun b z` is continuous at `x.1.1.1 ≠ 0`!
    have hev_x := hdiff_at.eventually_ne (sub_ne_zero.mpr hne)
    obtain ⟨U1, hU1sub, hU1, hxU1⟩ := mem_nhds_iff.mp hev_x
    obtain ⟨U2, hU2, rfl⟩ := isOpen_induced_iff.mp hU1
    obtain ⟨U3, hU3, rfl⟩ := isOpen_induced_iff.mp hU2
    -- `z ↦ (z, [z])` is continuous at `x.1.1.1 ≠ 0` and sends `x.1.1.1` to `x.1.1`!
    have hinv_x : blowupInvFun b x.1.1.1 hx0 (blowup_singFun_eq_zero x.1) = x.1 :=
      blowupInvFun_left_inv b hx0
    have hmap_at : ContinuousAt
        (fun z : {z : CAff 4 // z ≠ 0} => (z.1, Quotient.mk (cprojSetoid 3) z))
        ⟨x.1.1.1, hx0⟩ :=
      continuous_subtype_val.continuousAt.prodMk
        ((continuous_quot_mk : Continuous (Quotient.mk (cprojSetoid 3))).continuousAt)
    have hxU3 : (x.1.1.1, Quotient.mk (cprojSetoid 3) ⟨x.1.1.1, hx0⟩) ∈ U3 := by
      change (blowupInvFun b x.1.1.1 hx0 (blowup_singFun_eq_zero x.1)).1 ∈ U3
      rw [hinv_x]; exact hxU1
    obtain ⟨r, hr, hbr⟩ := Metric.eventually_nhds_iff.mp
      (hmap_at.preimage_mem_nhds (hU3.mem_nhds hxU3))
    let w₁ := x.1.1.1 0; let u₁ := Fin.tail x.1.1.1
    have hxeq : Fin.cons w₁ u₁ = x.1.1.1 := Fin.cons_self_tail x.1.1.1
    let r' : ℝ := min (r / 2) (min (‖x.1.1.1‖ / 2) (min (δ / 2 - ‖w₁‖) (ε / 3 - ‖u₁‖)))
    have hr' : 0 < r' := lt_min (half_pos hr)
      (lt_min (half_pos (norm_pos_iff.mpr hx0))
        (lt_min (sub_pos.mpr hxΩ.1) (sub_pos.mpr hxΩ.2)))
    obtain ⟨w, u, hwd, hud, hfw, hu1, hdisc⟩ :=
      exists_nearby_simple_root b w₁ u₁ (by rw [hxeq]; exact blowup_singFun_eq_zero x.1) hr'
    have hzd : dist (Fin.cons w u) x.1.1.1 < r' := by
      rw [← hxeq, dist_pi_lt_iff hr']
      intro k; refine Fin.cases hwd (fun a => lt_of_le_of_lt (dist_le_pi_dist u u₁ a) hud) k
    have hzne : (Fin.cons w u : CAff 4) ≠ 0 := fun h0 => hu1 (show u 1 = 0 from congrFun h0 2)
    have hun : ‖u‖ < ε / 3 := by
      have hud' : ‖u - u₁‖ < r' := by rwa [dist_eq_norm] at hud
      have hr'_le : r' ≤ ε / 3 - ‖u₁‖ :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      have htri : ‖u‖ ≤ ‖u₁‖ + ‖u - u₁‖ := by simpa using norm_add_le u₁ (u - u₁)
      linarith
    have hεeq : ε = δ / 4 := rfl
    have hwb : ‖w‖ < δ / 2 := singFun_root_bound b hδ0 hδ1 (by linarith) hfw
    let y : W.comap ⟨blowdownBase b, continuous_blowdownBase b⟩ :=
      ⟨blowupInvFun b (Fin.cons w u) hzne hfw,
        hsubW w u (by linarith) (by linarith) hfw⟩
    have hyU3 : y.1 ∈ Subtype.val ⁻¹' U3 :=
      hbr (show dist (⟨Fin.cons w u, hzne⟩ : {z : CAff 4 // z ≠ 0}) ⟨x.1.1.1, hx0⟩ < r from
        lt_of_lt_of_le hzd ((min_le_left _ _).trans (half_le_self (le_of_lt hr))))
    exact hU1sub hyU3 (sub_eq_zero.mpr (hagree_gen w u hun hu1 hdisc hfw))
  refine ⟨Ω, hΩ, H, h0Ω, hH_diff, fun x hxΩ => ?_⟩
  by_cases hx0 : x.1.1.1 ≠ 0
  · exact hagree_nz x hxΩ hx0
  · push Not at hx0
    -- Density of `X_b \ D_b` around `x.1 ∈ D_b` in a chart `i`!
    obtain ⟨i, hxi⟩ := (blowupVariety b).cover x.1
    let y₀ := blowupToAff b i x.1
    have hy₀0 : y₀ 0 = 0 := by change x.1.1.1 i = 0; rw [hx0]; rfl
    have hsum0 : 1 + ∑ a : Fin 3, y₀ a.succ ^ 3 = 0 := by
      have : MvPolynomial.eval y₀ (blowupAffPoly b) = 0 :=
        ((blowupVariety b).mapsTo i hxi).1 (0 : Fin 1)
      rw [eval_blowupAffPoly] at this; simpa [y₀, hy₀0] using this
    obtain ⟨a₀, ha₀⟩ : ∃ a : Fin 3, y₀ a.succ ≠ 0 := by
      by_contra hall; push Not at hall; simp [hall] at hsum0
    -- For every small `s ≠ 0`, solve `blowupAffPoly b (Fin.cons s (update (tail y₀) a₀ ζ)) = 0`!
    let vec (s ζ : ℂ) : CAff 4 := Fin.cons s (Function.update (Fin.tail y₀) a₀ ζ)
    have hvec0 : vec 0 (y₀ a₀.succ) = y₀ := by
      ext k; refine Fin.cases hy₀0.symm (fun a => ?_) k
      simp only [vec, Fin.cons_succ, Function.update_apply, Fin.tail]
      split_ifs with h1; subst h1; rfl; rfl
    let F : CAff 2 → CAff 2 := fun p =>
      ![p 0, MvPolynomial.eval (vec (p 0) (p 1)) (blowupAffPoly b)]
    let p₀ : CAff 2 := ![0, y₀ a₀.succ]
    have hF0 : F p₀ = 0 := by
      ext j; fin_cases j
      · simp [F, p₀]
      · simp [F, p₀, hvec0,
          (show MvPolynomial.eval y₀ (blowupAffPoly b) =
              0 from ((blowupVariety b).mapsTo i hxi).1 (0 : Fin 1))]
    have hF_diff : Differentiable ℂ F := by
      refine differentiable_pi.mpr fun j => ?_
      fin_cases j
      · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).differentiable
      · have hv : Differentiable ℂ (fun p : CAff 2 => vec (p 0) (p 1)) := by
          refine differentiable_pi.mpr fun k => Fin.cases
            ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).differentiable)
            (fun a => ?_) k
          simp only [vec, Fin.cons_succ, Function.update_apply]
          split_ifs
          · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).differentiable
          · exact differentiable_const _
        exact (differentiable_mvPoly (blowupAffPoly b)).comp hv
    have hF_cd : ContDiff ℂ (⊤ : ℕ∞) F :=
      contDiffOn_univ.mp (contDiffOn_of_holomorphic isOpen_univ hF_diff.differentiableOn)
    have hF_slice : ∀ ζ : ℂ, F ![0, ζ] 1 =
        1 + (ζ ^ 3 + ∑ a ∈ Finset.univ.erase a₀, y₀ a.succ ^ 3) := by
      intro ζ
      change MvPolynomial.eval (vec 0 ζ) (blowupAffPoly b) = _
      rw [eval_blowupAffPoly]
      have h0v : vec 0 ζ 0 = 0 := rfl
      have hsv : ∀ a : Fin 3, vec 0 ζ a.succ = Function.update (Fin.tail y₀) a₀ ζ a := fun _ => rfl
      simp only [h0v, zero_mul, ite_self, add_zero, hsv]
      congr 1
      rw [← Finset.add_sum_erase Finset.univ (fun a => Function.update (Fin.tail y₀) a₀ ζ a ^ 3)
        (Finset.mem_univ a₀), Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun a ha => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase ha)]; rfl
    have hd1 : HasDerivAt (fun ζ : ℂ => F ![0, ζ] 1) (3 * y₀ a₀.succ ^ 2) (y₀ a₀.succ) := by
      simp only [hF_slice]
      have hp : HasDerivAt (fun ζ : ℂ => ζ ^ 3) (3 * y₀ a₀.succ ^ 2) (y₀ a₀.succ) := by
        simpa using hasDerivAt_pow 3 (y₀ a₀.succ)
      have h1 := hp.add_const (∑ a ∈ Finset.univ.erase a₀, y₀ a.succ ^ 3)
      simpa using h1.const_add (1 : ℂ)
    let L : CAff 2 →L[ℂ] CAff 2 := fderiv ℂ F p₀
    have hL0 : ∀ v : CAff 2, L v 0 = v 0 := fun v => by
      have h1 := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).hasFDerivAt.comp
        p₀ (hF_diff p₀).hasFDerivAt)
      exact congrFun (congrArg DFunLike.coe (h1.unique
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).hasFDerivAt)) v
    have hL1 : L ![0, 1] 1 = 3 * y₀ a₀.succ ^ 2 := by
      have hlin : HasDerivAt (fun ζ : ℂ => (![0, ζ] : CAff 2)) (![0, 1] : CAff 2) (y₀ a₀.succ) :=
        hasDerivAt_pi.mpr fun j => by
          fin_cases j
          · simpa using hasDerivAt_const (y₀ a₀.succ) (0 : ℂ)
          · exact hasDerivAt_id (y₀ a₀.succ)
      have hp0e : (![0, y₀ a₀.succ] : CAff 2) = p₀ := by ext j; fin_cases j <;> rfl
      have hpf : HasFDerivAt (fun p : CAff 2 => F p 1)
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).comp L) p₀ :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).hasFDerivAt
          (x := F p₀)).comp p₀ (hF_diff p₀).hasFDerivAt
      have hc : HasDerivAt ((fun p : CAff 2 => F p 1) ∘ fun ζ : ℂ => (![0, ζ] : CAff 2))
          (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).comp L) ![0, 1])
          (y₀ a₀.succ) :=
        HasFDerivAt.comp_hasDerivAt (y₀ a₀.succ) (hp0e.symm ▸ hpf) hlin
      exact hc.unique hd1
    let a11 : ℂ := 3 * y₀ a₀.succ ^ 2
    have ha11 : a11 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 ha₀)
    have hL1g : ∀ v : CAff 2, L v 1 = L ![1, 0] 1 * v 0 + a11 * v 1 := fun v => by
      have hv : v = v 0 • (![1, 0] : CAff 2) + v 1 • (![0, 1] : CAff 2) := by
        ext j; fin_cases j <;> simp
      have hmap : L v = v 0 • L ![1, 0] + v 1 • L ![0, 1] := by
        conv_lhs => rw [hv]
        rw [map_add, L.map_smul, L.map_smul]
      have h1 := congrFun hmap 1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hL1] at h1
      rw [h1]; dsimp only [a11]; ring
    let Linv : CAff 2 →L[ℂ] CAff 2 := ContinuousLinearMap.pi fun j => Fin.cases
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0)
      (fun _ => a11⁻¹ • (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1 -
        (L ![1, 0] 1) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0)) j
    let Leq : CAff 2 ≃L[ℂ] CAff 2 := ContinuousLinearEquiv.equivOfInverse L Linv
      (fun v => by
        ext j; fin_cases j
        · exact hL0 v
        · change a11⁻¹ * (L v 1 - L ![1, 0] 1 * L v 0) = v 1
          rw [hL0, hL1g]; field_simp [ha11]; ring)
      (fun v => by
        ext j; fin_cases j
        · exact hL0 (Linv v)
        · change L (Linv v) 1 = v 1
          rw [hL1g]
          change L ![1, 0] 1 * v 0 + a11 * (a11⁻¹ * (v 1 - L ![1, 0] 1 * v 0)) = v 1
          field_simp [ha11]; ring)
    have hst : HasStrictFDerivAt F (Leq : CAff 2 →L[ℂ] CAff 2) p₀ :=
      hF_cd.contDiffAt.hasStrictFDerivAt' (hF_diff p₀).hasFDerivAt (by norm_num)
    let φ := hst.toOpenPartialHomeomorph F
    have h00 : (![0, 0] : CAff 2) = 0 := by ext j; fin_cases j <;> rfl
    have h0_tgt : (![0, 0] : CAff 2) ∈ φ.target := by
      rw [h00, ← hF0]; exact hst.image_mem_toOpenPartialHomeomorph_target
    have hsym0 : φ.symm ![0, 0] = p₀ := by
      rw [h00, ← hF0]
      exact φ.left_inv hst.mem_toOpenPartialHomeomorph_source
    let γraw : ℂ → CAff 4 × CProj 3 := fun s =>
      blowupRawFromAff i (vec (φ.symm ![s, 0] 0) (φ.symm ![s, 0] 1))
    have hγ0 : γraw 0 = x.1.1 := by
      simp only [γraw, hsym0, p₀, Matrix.cons_val_zero, Matrix.cons_val_one, hvec0]
      exact blowupRawFromAff_toAff b i hxi
    have hγ_cont : ContinuousAt γraw 0 := by
      have hc1 : ContinuousAt (fun s : ℂ => (![s, 0] : CAff 2)) 0 :=
        continuousAt_pi.mpr fun j =>
            by fin_cases j; exact continuousAt_id; exact continuousAt_const
      have hc2 : ContinuousAt (fun s : ℂ => φ.symm ![s, 0]) 0 :=
        ContinuousAt.comp (g := φ.symm) (f := fun s : ℂ => (![s, 0] : CAff 2))
          (φ.continuousAt_symm h0_tgt) hc1
      have hc3 : ContinuousAt (fun s : ℂ => vec (φ.symm ![s, 0] 0) (φ.symm ![s, 0] 1)) 0 := by
        refine continuousAt_pi.mpr fun k => ?_
        refine Fin.cases ?_ (fun a => ?_) k
        · exact ContinuousAt.comp (g := fun p : CAff 2 => p 0) (continuousAt_apply 0 _) hc2
        · simp only [vec, Fin.cons_succ]
          by_cases ha : a = a₀
          · subst ha; simp only [Function.update_self]
            exact ContinuousAt.comp (g := fun p : CAff 2 => p 1) (continuousAt_apply 1 _) hc2
          · simp only [Function.update_of_ne ha]; exact continuousAt_const
      exact (continuous_blowupRawFromAff i).continuousAt.comp hc3
    by_contra hne
    have hdiff_at : ContinuousAt
        (fun y : W.comap ⟨blowdownBase b, continuous_blowdownBase b⟩ => h.1 y - H y.1.1.1) x :=
      hh_cont.continuousAt.sub
        (ContinuousAt.comp (g := H)
          (f := fun y : W.comap ⟨blowdownBase b, continuous_blowdownBase b⟩ => y.1.1.1)
          (hH_diff.continuousOn.continuousAt (hΩ.mem_nhds hxΩ))
          ((continuous_fst.comp (continuous_subtype_val.comp
            continuous_subtype_val)).continuousAt))
    obtain ⟨U1, hU1sub, hU1, hxU1⟩ :=
        mem_nhds_iff.mp (hdiff_at.eventually_ne (sub_ne_zero.mpr hne))
    obtain ⟨U2, hU2, rfl⟩ := isOpen_induced_iff.mp hU1
    obtain ⟨U3, hU3, rfl⟩ := isOpen_induced_iff.mp hU2
    have hUall : IsOpen (U3 ∩ Prod.fst ⁻¹' (Ω ∩ W')) :=
      hU3.inter ((hΩ.inter hW').preimage continuous_fst)
    have hxUall : γraw 0 ∈ U3 ∩ Prod.fst ⁻¹' (Ω ∩ W') := by
      rw [hγ0]; exact ⟨hxU1, hxΩ, by rw [hx0]; exact h0W'⟩
    have hc1 : ContinuousAt (fun s : ℂ => (![s, 0] : CAff 2)) 0 :=
      continuousAt_pi.mpr fun j => by fin_cases j; exact continuousAt_id; exact continuousAt_const
    obtain ⟨κ, hκ, hbκ⟩ := Metric.eventually_nhds_iff.mp
      (Filter.inter_mem (hc1.preimage_mem_nhds (φ.open_target.mem_nhds h0_tgt))
        (hγ_cont.preimage_mem_nhds (hUall.mem_nhds hxUall)))
    let s : ℂ := ((κ / 2 : ℝ) : ℂ)
    have hs_ne : s ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (half_pos hκ))
    obtain ⟨hs_tgt, hs_U3, hs_Ω, hs_W'⟩ := hbκ (show dist s 0 < κ by
      rw [dist_zero_right, show ‖s‖ = κ / 2 by
        simp only [s, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hκ)]]
      exact half_lt_self hκ)
    have hFs : F (φ.symm ![s, 0]) = ![s, 0] := φ.right_inv hs_tgt
    have hs0 : φ.symm ![s, 0] 0 = s := by simpa [F] using congrFun hFs 0
    have hs1 : MvPolynomial.eval (vec (φ.symm ![s, 0] 0) (φ.symm ![s, 0] 1))
        (blowupAffPoly b) = 0 := by simpa [F] using congrFun hFs 1
    let xs : BlowupCarrier b := blowupFromAff b i _ hs1
    have hxs_W : xs ∈ W.comap ⟨blowdownBase b, continuous_blowdownBase b⟩ :=
      (Set.ext_iff.mp hWeq (blowdownBase b xs)).mp hs_W'
    have hxs_nz : xs.1.1 ≠ 0 := fun h0 => hs_ne (by
      have hi : xs.1.1 i = 0 := congrFun h0 i
      have hins1 : i.insertNth (α := fun _ : Fin 4 => ℂ) (1 : ℂ)
          (Fin.tail (vec (φ.symm ![s, 0] 0) (φ.symm ![s, 0] 1))) i = 1 :=
        Fin.insertNth_apply_same (α := fun _ : Fin 4 => ℂ) i 1 _
      change φ.symm ![s, 0] 0 *
        i.insertNth (α := fun _ : Fin 4 => ℂ) (1 : ℂ)
          (Fin.tail (vec (φ.symm ![s, 0] 0) (φ.symm ![s, 0] 1))) i = 0 at hi
      rw [hins1, mul_one, hs0] at hi
      exact hi)
    exact hU1sub hs_U3 (sub_eq_zero.mpr (hagree_nz ⟨xs, hxs_W⟩ hs_Ω hxs_nz))

/-- Surjectivity of `(blowdownHom b).app W` for every open `W ⊆ Z_b`! -/
lemma surjective_blowdown_app (b : Bool) (W : TopologicalSpace.Opens (singSpace b).space.Carrier) :
    Function.Surjective ((blowdownHom b).app W) := by
  intro h
  have hloc : ∀ w₀ : W, ∃ (Ω : Set (CAff 4)) (hΩ : IsOpen Ω) (H : CAff 4 → ℂ),
      w₀.1.1 ∈ Ω ∧ DifferentiableOn ℂ H Ω ∧
      ∀ x : W.comap ⟨blowdownBase b, continuous_blowdownBase b⟩,
        x.1.1.1 ∈ Ω → h.1 x = H x.1.1.1 := by
    intro w₀
    by_cases hw0 : w₀.1.1 = 0
    · have heq : w₀.1 = singOrigin b := Subtype.ext hw0
      exact hw0.symm ▸ sing_origin_ext b W h (heq ▸ w₀.2)
    · exact sing_smooth_ext b W h w₀ hw0
  choose Ω hΩ H hzΩ hHd hHe using hloc
  obtain ⟨W', hW', hWeq⟩ := isOpen_induced_iff.mp W.isOpen
  -- Any two local ambient extensions agree in `ModelStalk` at every `w ∈ W` by
  -- `sing_dvd_of_vanish`!
  have hstalk_eq : ∀ (w w₁ w₂ : W) (h₁ : w.1.1 ∈ Ω w₁) (h₂ : w.1.1 ∈ Ω w₂),
      mkModelStalk isOpen_univ (differentiableOn_singFun b) (H w₁) (hΩ w₁) (hHd w₁)
        w.1.1 (Set.mem_univ _) h₁ =
      mkModelStalk isOpen_univ (differentiableOn_singFun b) (H w₂) (hΩ w₂) (hHd w₂)
        w.1.1 (Set.mem_univ _) h₂ := by
    intro w w₁ w₂ h₁ h₂
    rw [← sub_eq_zero]
    let Ωi : Set (CAff 4) := Ω w₁ ∩ Ω w₂ ∩ W'
    have hΩi : IsOpen Ωi := ((hΩ w₁).inter (hΩ w₂)).inter hW'
    have hwi : w.1.1 ∈ Ωi := ⟨⟨h₁, h₂⟩, (Set.ext_iff.mp hWeq w.1).mpr w.2⟩
    have hsub_eq : mkModelStalk isOpen_univ (differentiableOn_singFun b) (H w₁) (hΩ w₁) (hHd w₁)
          w.1.1 (Set.mem_univ _) h₁ -
        mkModelStalk isOpen_univ (differentiableOn_singFun b) (H w₂) (hΩ w₂) (hHd w₂)
          w.1.1 (Set.mem_univ _) h₂ =
        mkModelStalk isOpen_univ (differentiableOn_singFun b) (H w₁ - H w₂) hΩi
          (((hHd w₁).mono fun _ hz => hz.1.1).sub ((hHd w₂).mono fun _ hz => hz.1.2))
          w.1.1 (Set.mem_univ _) hwi := by
      exact (map_sub (Ideal.Quotient.mk
        (modelIdeal isOpen_univ (differentiableOn_singFun b) w.1.1 (Set.mem_univ _))) _ _).symm
    rw [hsub_eq]
    refine sing_dvd_of_vanish b (w.1.2.2 0) hΩi hwi _ fun z ⟨⟨hz1, hz2⟩, hzW'⟩ hfz => ?_
    let wz : SingCarrier b := ⟨z, Set.mem_univ z, fun _ => hfz⟩
    have hwzW : wz ∈ W := (Set.ext_iff.mp hWeq wz).mp hzW'
    obtain ⟨x, hx⟩ := surjective_blowdown b wz
    have hxW : x ∈ W.comap ⟨blowdownBase b, continuous_blowdownBase b⟩ := by
      have hbx : blowdownBase b x = wz := hx
      change blowdownBase b x ∈ W; rwa [hbx]
    have hxz : x.1.1 = z := congrArg Subtype.val hx
    have he1 := hHe w₁ ⟨x, hxW⟩ (hxz ▸ hz1)
    have he2 := hHe w₂ ⟨x, hxW⟩ (hxz ▸ hz2)
    rw [hxz] at he1 he2
    exact sub_eq_zero.mpr (he1.symm.trans he2)
  let σ : (singSpace b).space.Sec W :=
    ⟨fun w => mkModelStalk isOpen_univ (differentiableOn_singFun b) (H w) (hΩ w) (hHd w)
        w.1.1 (Set.mem_univ _) (hzΩ w),
     fun w₀ => ⟨Ω w₀, hΩ w₀, H w₀, hHd w₀, hzΩ w₀,
        fun w hw => hstalk_eq w w w₀ (hzΩ w) hw⟩⟩
  refine ⟨σ, Subtype.ext (funext fun x => ?_)⟩
  let wx : W := ⟨blowdownBase b x.1, x.2⟩
  change evalModelStalk b x.1.1.1 (blowup_singFun_eq_zero x.1)
    (mkModelStalk isOpen_univ (differentiableOn_singFun b) (H wx) (hΩ wx) (hHd wx)
      x.1.1.1 (Set.mem_univ _) (hzΩ wx)) = h.1 x
  exact (hHe wx x (hzΩ wx)).symm

/-! #### Full Grauert contraction `IsAnalyticContraction` and `theorem OMA.disproof` -/

lemma isAnalyticContraction_blowdown (b : Bool) :
    IsAnalyticContraction (divInc b) (singSpace b) (singOrigin b) (blowdownHom b) := by
  have hbij : ∀ W, Function.Bijective ((blowdownHom b).app W) :=
    fun W => ⟨injective_blowdown_app b W, surjective_blowdown_app b W⟩
  refine ⟨isProperMap_blowdown b, surjective_blowdown b, preimage_origin_blowdown b, hbij, ?_⟩
  have hU : IsOpen (Set.range (divInc b).toFun)ᶜ := by
    rw [range_divInc]
    exact isOpen_ne.preimage (continuous_fst.comp continuous_subtype_val)
  have hV : IsOpen ({singOrigin b}ᶜ : Set (SingCarrier b)) := isClosed_singleton.isOpen_compl
  let Uop : TopologicalSpace.Opens (BlowupCarrier b) := ⟨(Set.range (divInc b).toFun)ᶜ, hU⟩
  let Vop : TopologicalSpace.Opens (SingCarrier b) := ⟨{singOrigin b}ᶜ, hV⟩
  have htoV : ∀ x : Uop, blowdownBase b x.1 ∈ Vop := by
    intro x h0
    exact x.2 ((Set.ext_iff.mp (preimage_origin_blowdown b) x.1).mp h0)
  let fto : Uop → Vop := fun x => ⟨blowdownBase b x.1, htoV x⟩
  have hfto_cont : Continuous fto :=
    Continuous.subtype_mk ((continuous_blowdownBase b).comp continuous_subtype_val) _
  have hgto_nz : ∀ y : Vop, y.1.1 ≠ 0 := fun y h0 => y.2 (Subtype.ext h0)
  let gto : Vop → Uop := fun y =>
    ⟨blowupInvFun b y.1.1 (hgto_nz y) (y.1.2.2 0), fun hr =>
      hgto_nz y ((Set.ext_iff.mp (range_divInc b) _).mp hr)⟩
  have hvalV : Continuous (fun y : Vop => (y.1.1 : CAff 4)) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hprojV : Continuous (fun y : Vop =>
      (cprojMk y.1.1 (hgto_nz y) : CProj 3)) :=
    continuous_quot_mk.comp (Continuous.subtype_mk hvalV _)
  have hrawV : Continuous (fun y : Vop =>
      (blowupInvFun b y.1.1 (hgto_nz y) (y.1.2.2 0) : BlowupCarrier b)) :=
    Continuous.subtype_mk (hvalV.prodMk hprojV) _
  have hgto_cont : Continuous gto := Continuous.subtype_mk hrawV _
  have hleft : ∀ x : Uop, gto (fto x) = x := fun x =>
    Subtype.ext (blowupInvFun_left_inv b fun h0 =>
      x.2 ((Set.ext_iff.mp (range_divInc b) x.1).mpr h0))
  have hright : ∀ y : Vop, fto (gto y) = y := fun _ => Subtype.ext (Subtype.ext rfl)
  have hinc_hom : ∀ W : TopologicalSpace.Opens Vop,
      opensMapSubtype Uop (W.comap ⟨fto, hfto_cont⟩) ≤
        (opensMapSubtype Vop W).comap ⟨blowdownBase b, continuous_blowdownBase b⟩ := by
    rintro W _ ⟨x, hxW, rfl⟩
    exact ⟨fto x, hxW, rfl⟩
  have hinc_inv : ∀ U : TopologicalSpace.Opens Uop,
      ((opensMapSubtype Vop (U.comap ⟨gto, hgto_cont⟩)).comap
        ⟨blowdownBase b, continuous_blowdownBase b⟩) ≤ opensMapSubtype Uop U := by
    rintro U x ⟨y, hyU, hyx⟩
    have hxnz : x.1.1 ≠ 0 := fun h0 => hgto_nz y (by
      have := congrArg Subtype.val hyx; exact this.trans h0)
    have hgx : (gto y).1 = x := by
      have hy1 : y.1.1 = x.1.1 := congrArg Subtype.val hyx
      have : blowupInvFun b y.1.1 (hgto_nz y) (y.1.2.2 0) =
          blowupInvFun b x.1.1 hxnz (blowup_singFun_eq_zero x) := by
        apply Subtype.ext; refine Prod.ext hy1 ?_
        exact (cprojMk_eq_iff _ _).mpr ⟨1, one_ne_zero, by simp [hy1]⟩
      exact this.trans (blowupInvFun_left_inv b hxnz)
    exact ⟨gto y, hyU, hgx⟩
  let πm : CSheafHom (blowupVariety b).analytify (singSpace b).space := blowdownHom b
  let homMor : CSheafHom ((blowupVariety b).analytify.restrict Uop) ((singSpace b).space.restrict
      Vop) :=
    { toFun := fto
      continuous_toFun := hfto_cont
      app := fun W =>
        @AlgHom.comp ℂ ((singSpace b).space.Sec (opensMapSubtype Vop W))
          ((blowupVariety b).analytify.Sec
            ((opensMapSubtype Vop W).comap ⟨blowdownBase b, continuous_blowdownBase b⟩))
          ((blowupVariety b).analytify.Sec (opensMapSubtype Uop (W.comap ⟨fto, hfto_cont⟩)))
          _ ((singSpace b).space.commRing _).toSemiring
          ((blowupVariety b).analytify.commRing _).toSemiring
          ((blowupVariety b).analytify.commRing _).toSemiring
          ((singSpace b).space.algebra _) ((blowupVariety b).analytify.algebra _)
          ((blowupVariety b).analytify.algebra _)
          ((blowupVariety b).analytify.res (hinc_hom W)) (πm.app (opensMapSubtype Vop W))
      naturality := fun {W₁ W₂} h σ => by
        have hW : opensMapSubtype Vop W₁ ≤ opensMapSubtype Vop W₂ := Set.image_mono h
        have hnat := πm.naturality hW σ
        exact (congrArg ((blowupVariety b).analytify.res (hinc_hom W₁)) hnat).trans
          (Subtype.ext (funext fun _ => rfl)) }
  let appEquiv (W : TopologicalSpace.Opens (singSpace b).space.Carrier) :
      @AlgEquiv ℂ ((singSpace b).space.Sec W)
        ((blowupVariety b).analytify.Sec (W.comap ⟨πm.toFun, πm.continuous_toFun⟩))
        _ ((singSpace b).space.commRing _).toSemiring
        ((blowupVariety b).analytify.commRing _).toSemiring
        ((singSpace b).space.algebra _) ((blowupVariety b).analytify.algebra _) :=
    @AlgEquiv.ofBijective ℂ ((singSpace b).space.Sec W)
      ((blowupVariety b).analytify.Sec (W.comap ⟨πm.toFun, πm.continuous_toFun⟩))
      _ ((singSpace b).space.commRing _).toSemiring
      ((blowupVariety b).analytify.commRing _).toSemiring
      ((singSpace b).space.algebra _) ((blowupVariety b).analytify.algebra _)
      (πm.app W) (hbij W)
  let appInv (W : TopologicalSpace.Opens (singSpace b).space.Carrier) :
      @AlgHom ℂ ((blowupVariety b).analytify.Sec (W.comap ⟨πm.toFun, πm.continuous_toFun⟩))
        ((singSpace b).space.Sec W)
        _ ((blowupVariety b).analytify.commRing _).toSemiring
        ((singSpace b).space.commRing _).toSemiring
        ((blowupVariety b).analytify.algebra _) ((singSpace b).space.algebra _) :=
    @AlgEquiv.toAlgHom ℂ
      ((blowupVariety b).analytify.Sec (W.comap ⟨πm.toFun, πm.continuous_toFun⟩))
      ((singSpace b).space.Sec W)
      _ ((blowupVariety b).analytify.commRing _).toSemiring
      ((singSpace b).space.commRing _).toSemiring
      ((blowupVariety b).analytify.algebra _) ((singSpace b).space.algebra _)
      (@AlgEquiv.symm ℂ ((singSpace b).space.Sec W)
        ((blowupVariety b).analytify.Sec (W.comap ⟨πm.toFun, πm.continuous_toFun⟩))
        _ ((singSpace b).space.commRing _).toSemiring
        ((blowupVariety b).analytify.commRing _).toSemiring
        ((singSpace b).space.algebra _) ((blowupVariety b).analytify.algebra _)
        (appEquiv W))
  have happ_symm : ∀ (W : TopologicalSpace.Opens (singSpace b).space.Carrier)
      (f : (blowupVariety b).analytify.Sec (W.comap ⟨πm.toFun, πm.continuous_toFun⟩)),
      πm.app W (appInv W f) = f := fun W f => (appEquiv W).apply_symm_apply f
  let invMor : CSheafHom ((singSpace b).space.restrict Vop)
      ((blowupVariety b).analytify.restrict Uop) :=
    { toFun := gto
      continuous_toFun := hgto_cont
      app := fun U =>
        @AlgHom.comp ℂ ((blowupVariety b).analytify.Sec (opensMapSubtype Uop U))
          ((blowupVariety b).analytify.Sec
            ((opensMapSubtype Vop (U.comap ⟨gto, hgto_cont⟩)).comap
              ⟨blowdownBase b, continuous_blowdownBase b⟩))
          ((singSpace b).space.Sec (opensMapSubtype Vop (U.comap ⟨gto, hgto_cont⟩)))
          _ ((blowupVariety b).analytify.commRing _).toSemiring
          ((blowupVariety b).analytify.commRing _).toSemiring
          ((singSpace b).space.commRing _).toSemiring
          ((blowupVariety b).analytify.algebra _) ((blowupVariety b).analytify.algebra _)
          ((singSpace b).space.algebra _)
          (appInv (opensMapSubtype Vop (U.comap ⟨gto, hgto_cont⟩)))
          ((blowupVariety b).analytify.res (hinc_inv U))
      naturality := fun {U₁ U₂} h f => by
        apply injective_blowdown_app b
        let W₁ := opensMapSubtype Vop (U₁.comap ⟨gto, hgto_cont⟩)
        let W₂ := opensMapSubtype Vop (U₂.comap ⟨gto, hgto_cont⟩)
        have hW : W₁ ≤ W₂ := Set.image_mono (fun _ hy => h hy)
        have h1 := happ_symm W₁
          ((blowupVariety b).analytify.res (hinc_inv U₁)
            ((blowupVariety b).analytify.res (Set.image_mono h) f))
        have h2 := πm.naturality hW
          (appInv W₂ ((blowupVariety b).analytify.res (hinc_inv U₂) f))
        have h3 := happ_symm W₂ ((blowupVariety b).analytify.res (hinc_inv U₂) f)
        refine h1.trans ((Subtype.ext (funext fun _ => rfl)).trans ?_)
        rw [h3] at h2; exact h2.symm }
  refine ⟨hU, hV,
    { hom := homMor
      inv := invMor
      left_inv := hleft
      right_inv := hright
      app_left_inv := fun U f => by
        let W' := opensMapSubtype Vop (U.comap ⟨gto, hgto_cont⟩)
        have hres := happ_symm W' ((blowupVariety b).analytify.res (hinc_inv U) f)
        have heq : homMor.app (U.comap ⟨gto, hgto_cont⟩) (invMor.app U f) =
            (blowupVariety b).analytify.res (hinc_hom (U.comap ⟨gto, hgto_cont⟩))
              (πm.app W' (appInv W' ((blowupVariety b).analytify.res (hinc_inv U) f))) := rfl
        have hsub : opensMapSubtype Uop U ≤
            opensMapSubtype Uop ((U.comap ⟨gto, hgto_cont⟩).comap ⟨fto, hfto_cont⟩) := by
          rintro _ ⟨x, hx, rfl⟩
          refine ⟨x, ?_, rfl⟩
          change gto (fto x) ∈ U; rwa [hleft x]
        apply Subtype.ext; funext z
        exact congrFun (congrArg Subtype.val
          (heq.trans (congrArg ((blowupVariety b).analytify.res _) hres)))
          ⟨z.1, hsub z.2⟩
      app_right_inv := fun W σ => by
        apply injective_blowdown_app b
        let U := W.comap ⟨fto, hfto_cont⟩
        let W₁ := opensMapSubtype Vop (U.comap ⟨gto, hgto_cont⟩)
        have hW : opensMapSubtype Vop
            ((W.comap ⟨fto, hfto_cont⟩).comap ⟨gto, hgto_cont⟩) ≤
            opensMapSubtype Vop W := by
          rintro _ ⟨y, hy, rfl⟩
          have hy' : fto (gto y) ∈ W := hy
          rw [hright y] at hy'; exact ⟨y, hy', rfl⟩
        have hnat := πm.naturality hW (invMor.app U (homMor.app W σ))
        have hres := happ_symm W₁ ((blowupVariety b).analytify.res (hinc_inv U)
          ((blowupVariety b).analytify.res (hinc_hom W) (πm.app (opensMapSubtype Vop W) σ)))
        exact hnat.trans ((congrArg ((blowupVariety b).analytify.res _) hres).trans
          (Subtype.ext (funext fun _ => rfl))) },
    fun _ => rfl, fun _ _ => rfl⟩

end Mo106389Proof

/-- Disproof of MO 106389: the smooth, irreducible Fano Fermat cubic surface
`D = {u₀³ + u₁³ + u₂³ + u₃³ = 0} ⊂ ℂℙ³` embeds as a smooth prime divisor with anti-ample normal
bundle `N_{D/X_b} ≅ 𝒪_D(-1)` in both smooth blow-up threefolds `X_false = Bl_0(Z_false)` and
`X_true = Bl_0(Z_true)` (`Z_false = {∑ z_i³ = 0}`, `Z_true = {∑ z_i³ + ∏ z_i = 0} ⊂ ℂ⁴`),
contracting to `(Z_false, 0)` and `(Z_true, 0)`, which are not analytically isomorphic since
their Tjurina algebras have distinct dimensions (`16` vs `15`). -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_106389.main) := by
  intro hmain
  open Mo106389Proof OMA.S_mo_106389 in
  exact not_analyticallyIsomorphic_singSpace
    (hmain
      (blowupVariety false) (blowupVariety true)
      fermatVariety fermatVariety
      (divInc false) (divInc true)
      fermatOm1 fermatOm1
      (singSpace false) (singSpace true)
      (singOrigin false) (singOrigin true)
      (blowdownHom false) (blowdownHom true)
      { hom := VarietyHom.id fermatVariety
        inv := VarietyHom.id fermatVariety
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
      (isIrreducible_blowupVariety false) (isIrreducible_blowupVariety true)
      isIrreducible_fermatVariety isIrreducible_fermatVariety
      (isSmoothDivisor_divInc false) (isSmoothDivisor_divInc true)
      isFano_fermatVariety isFano_fermatVariety
      (isNormalBundle_divInc false) (isNormalBundle_divInc true)
      isAntiAmple_fermatOm1 isAntiAmple_fermatOm1
      isPullback_fermatOm1_id
      (isAnalyticContraction_blowdown false) (isAnalyticContraction_blowdown true))
