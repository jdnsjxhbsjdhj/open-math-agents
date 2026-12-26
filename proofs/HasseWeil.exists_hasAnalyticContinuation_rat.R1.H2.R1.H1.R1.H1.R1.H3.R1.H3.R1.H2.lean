import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @drdedge

/-!
# Finite dimension in weight two at positive level

A primitive of a weight-two cusp form determines a period on each
element of the level group. A form with all periods zero has an
invariant primitive. The injective pairing on a finite set of generators
embeds the cusp forms in a finite-dimensional vector space.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/243f7dfc15396c11ec1b62155cc5ee659248c8c2/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H2.R1.H1.R1.H3.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/508c14b7f89653ab4bb26d9f68e491d65cdf8afe/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R1.H1.R2.H2.R1.H3.R1.H2.R1.H2.R1.H3.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fad94074d53f32159e6d661f9bd87fd9c3d882d2/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R1.H1.R2.H2.R1.H3.R1.H2.R1.H2.R1.H4.R1.H3.lean

namespace WeightTwoPeriods

section
open scoped MatrixGroups UpperHalfPlane ModularForm Topology Pointwise
open Matrix UpperHalfPlane CongruenceSubgroup Filter Function SpecialLinearGroup
open ConjAct Metric

namespace HassePrimitive

noncomputable abbrev G (N : ℕ) := (Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)

private theorem discPrimitive {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (f : CuspForm Γ 2) :
    ∃ F : ℍ → ℂ, (∀ z : ℍ, HasDerivAt (F ∘ ofComplex) (f z) (z : ℂ)) ∧
      IsZeroAtImInfty F := by
  let h := Γ.strictWidthInfty
  have hh : 0 < h := Γ.strictWidthInfty_pos
  have hp : h ∈ Γ.strictPeriods := Γ.strictWidthInfty_mem_strictPeriods
  let g := cuspFunction h f
  have hg : DifferentiableOn ℂ g (Metric.ball 0 1) := fun _ hz =>
    (ModularFormClass.differentiableAt_cuspFunction f hh hp (mem_ball_zero_iff.mp hz)).differentiableWithinAt
  let c : ℂ := 2 * Real.pi * Complex.I / h
  have hc : c ≠ 0 := by
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hh.ne')
  have hdiff : DifferentiableOn ℂ (fun q => dslope g 0 q / c) (Metric.ball 0 1) :=
    ((Complex.differentiableOn_dslope (Metric.ball_mem_nhds _ one_pos)).mpr hg).div_const _
  obtain ⟨P, hP, hP'⟩ := hdiff.isExactOn_ball.with_val_at 0 0
  let F := fun z : ℍ => P (Periodic.qParam h z)
  refine ⟨F, ?_, ?_⟩
  · intro z
    have hq : HasDerivAt (Periodic.qParam h) (Periodic.qParam h z * c) z := by
      simpa [Periodic.qParam, c] using! (((hasDerivAt_id' (z : ℂ)).const_mul
        (2 * Real.pi * Complex.I)).div_const (h : ℂ)).cexp
    have hm : Periodic.qParam h z ∈ Metric.ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.mpr (Periodic.norm_qParam_lt_one hh z.im_pos)
    have hd := (hP' _ hm).comp (z : ℂ) hq
    have ha : Periodic.qParam h z * dslope g 0 (Periodic.qParam h z) = f z := by
      have h0 : g 0 = 0 := CuspFormClass.cuspFunction_apply_zero f hh hp
      simpa only [sub_zero, smul_eq_mul, h0,
        show g (Periodic.qParam h z) = f z from SlashInvariantFormClass.eq_cuspFunction f z hp hh.ne']
        using sub_smul_dslope g 0 (Periodic.qParam h z)
    rw [show dslope g 0 (Periodic.qParam h z) / c * (Periodic.qParam h z * c) =
      f z by field_simp; rwa [mul_comm]] at hd
    apply hd.congr_of_eventuallyEq
    filter_upwards [eventuallyEq_coe_comp_ofComplex z.im_pos] with w hw
    exact congrArg (P ∘ Periodic.qParam h) hw
  · have hct := (hP' 0 (Metric.mem_ball_self one_pos)).continuousAt
    have ht := hct.tendsto.comp (qParam_tendsto_atImInfty hh)
    rw [hP] at ht
    exact ht

private theorem boundedOfPrimitive {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (f : CuspForm Γ 2) (F : ℍ → ℂ)
    (dF : ∀ z : ℍ, HasDerivAt (F ∘ ofComplex) (f z) (z : ℂ)) :
    IsBoundedAtImInfty F := by
  obtain ⟨P, dP, hP⟩ := discPrimitive f
  have hp := (UpperHalfPlane.mdifferentiable_iff (f := P)).mp (fun z => mdifferentiableAt_iff.mpr (dP z).differentiableAt)
  have hf := (UpperHalfPlane.mdifferentiable_iff (f := F)).mp (fun z => mdifferentiableAt_iff.mpr (dF z).differentiableAt)
  obtain ⟨a, ha⟩ := isOpen_upperHalfPlaneSet.exists_eq_add_of_deriv_eq
    (convex_halfSpace_im_gt 0).isPreconnected hf hp
    (fun _ hz => (dF ⟨_, hz⟩).deriv.trans (dP ⟨_, hz⟩).deriv.symm)
  have heq : F = P + Function.const ℍ a := by
    funext z
    simpa using ha (show 0 < (z : ℂ).im from z.im_pos)
  rw [heq]
  exact BoundedAtFilter.add hP.isBoundedAtImInfty (const_boundedAtFilter _ _)

private theorem boundedSlash {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (f : CuspForm Γ 2) (F : ℍ → ℂ)
    (dF : ∀ z : ℍ, HasDerivAt (F ∘ ofComplex) (f z) (z : ℂ)) (g : SL(2, ℤ)) :
    IsBoundedAtImInfty (F ∣[(0 : ℤ)] g) := by
  have : ((toConjAct (g : GL (Fin 2) ℝ)⁻¹) • Γ).IsArithmetic := by
    simpa [(show Rat.castHom ℝ = algebraMap ℚ ℝ by rfl), map_inv, map_mapGL]
      using! Subgroup.IsArithmetic.conj Γ (mapGL ℚ g)⁻¹
  refine boundedOfPrimitive (CuspForm.translate f g) _ fun z => ?_
  let B : GL (Fin 2) ℝ := g
  have hdet : B.val.det = 1 := by exact (g.map (Int.castRingHom ℝ)).property
  have hd := (hasStrictDerivAt_smul (g := B) (by rw [hdet]; norm_num) z).hasDerivAt
  have aux : HasDerivAt (F ∘ ofComplex) (f (B • z)) (↑(B • ofComplex (z : ℂ)) : ℂ) := by
    simpa using dF (B • z)
  have hs := aux.comp (z : ℂ) hd
  simp only [CuspForm.coe_translate, ModularForm.SL_slash_def]
  rw [hdet] at hs
  simpa [Function.comp_def, B, div_eq_mul_inv] using! hs

theorem primitive {N : ℕ} [NeZero N] (f : CuspForm (G N) 2) (hf : (f : ℍ → ℂ) ≠ 0) :
    ∃ F : ℍ → ℂ, (∀ z : ℍ, HasDerivAt (F ∘ ofComplex) (f z) (z : ℂ)) ∧
      ¬ (∀ B ∈ G N, ∀ z : ℍ, F (B • z) = F z) := by
  obtain ⟨F, dF, _⟩ := discPrimitive f
  refine ⟨F, dF, fun hinv => hf ?_⟩
  let m : ModularForm (G N) 0 := {
    toFun := F
    holo' := fun z => mdifferentiableAt_iff.mpr (dF z).differentiableAt
    slash_action_eq' := by
      intro B hB
      obtain ⟨g, hg, rfl⟩ := hB
      change F ∣[(0 : ℤ)] g = F
      funext z
      simpa [ModularForm.SL_slash_apply] using! hinv (mapGL ℝ g) ⟨g, hg, rfl⟩ z
    bdd_at_cusps' := by
      intro c hc
      rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
      exact (OnePoint.isBoundedAt_iff_forall_SL2Z hc).mpr fun g _ => boundedSlash f F dF g }
  obtain ⟨a, ha⟩ := ModularForm.eq_const_of_weight_zero m
  change F = Function.const ℍ a at ha
  funext z
  have h := dF z
  rw [ha] at h
  exact h.unique (hasDerivAt_const (z : ℂ) a)

end HassePrimitive
end

section
open scoped MatrixGroups UpperHalfPlane ModularForm
open Matrix UpperHalfPlane CongruenceSubgroup
open HassePrimitive (G)
noncomputable section
namespace PeriodLattice

variable {N : ℕ}

def A (B : Gamma0 N) : GL (Fin 2) ℝ :=
  Matrix.SpecialLinearGroup.mapGL ℝ B.val

lemma A_mem (B : Gamma0 N) : A B ∈ G N := ⟨B, B.property, rfl⟩

lemma diff_eq (u : ℍ → ℂ) (hu : ∀ z : ℍ, HasDerivAt (u ∘ ofComplex) 0 (z : ℂ))
    (z w : ℍ) : u z = u w := by
  have h := isOpen_upperHalfPlaneSet.is_const_of_deriv_eq_zero
    (convex_halfSpace_im_gt 0).isPreconnected
    (f := u ∘ ofComplex)
    (fun x hx => (hu ⟨x,hx⟩).differentiableAt.differentiableWithinAt)
    (fun x hx => (hu ⟨x,hx⟩).deriv) z.im_pos w.im_pos
  simpa using h

lemma translate_deriv {f F : ℍ → ℂ}
    (hF : ∀ z : ℍ, HasDerivAt (F ∘ ofComplex) (f z) (z : ℂ))
    (B : GL (Fin 2) ℝ) (hB : 0 < B.det.val) (z : ℍ) :
    HasDerivAt (fun x : ℂ => F (B • ofComplex x)) ((f ∣[(2 : ℤ)] B) z) (z : ℂ) := by
  have h : HasDerivAt (F ∘ ofComplex) (f (B • z))
      ((B • ofComplex z : ℍ) : ℂ) := by simpa using hF (B • z)
  have ht := h.comp (z : ℂ) (hasStrictDerivAt_smul (g := B) hB z).hasDerivAt
  have eq : (f ∣[(2 : ℤ)] B) z = f (B • z) * (B.val.det / denom B z ^ 2) := by
    have de : B.val.det = B.det.val := rfl
    rw [ModularForm.slash_def, de, abs_of_pos hB]; simp [UpperHalfPlane.σ, show 0 < B.val.det from hB, div_eq_mul_inv, mul_assoc]
  rw [eq]
  simpa only [Function.comp_def, ofComplex_apply] using ht

def v {N : ℕ} (F : ℍ → ℂ) (z₀ : ℍ) (B : Gamma0 N) : ℂ :=
  F (A B • z₀) - F z₀

lemma v_eq {F : ℍ → ℂ} {f : CuspForm (G N) 2}
    (hF : ∀ z : ℍ, HasDerivAt (F ∘ ofComplex) (f z) (z : ℂ))
    (z₀ : ℍ) (B : Gamma0 N) (z : ℍ) :
    F (A B • z) - F z = v F z₀ B := by
  apply diff_eq (fun w => F (A B • w) - F w) _ z z₀
  intro w
  have hd : 0 < (A B).det.val := by
    change 0 < (Matrix.SpecialLinearGroup.mapGL ℝ B.val).det.val
    simp
  have h := (translate_deriv (f := ⇑f) hF (A B) hd w).sub (hF w)
  rw [SlashInvariantFormClass.slash_action_eq f _ (A_mem B), sub_self] at h
  exact h


/-- Taking a primitive is unique up to a constant, so the period depends linearly on
the form even though the choice of primitive need not be linear. -/
lemma pick {N : ℕ} [NeZero N] (f : CuspForm (G N) 2) :
    ∃ F : ℍ → ℂ, (∀ z : ℍ, HasDerivAt (F ∘ ofComplex) (f z) (z : ℂ)) ∧
      ((∀ B ∈ G N, ∀ z : ℍ, F (B • z) = F z) → f = 0) := by
  by_cases h : (f : ℍ → ℂ) = 0
  · have hf : f = 0 := by ext z; exact congrFun h z
    refine ⟨fun _ => 0, ?_, fun _ => hf⟩
    intro z
    rw [hf]
    exact hasDerivAt_const (z : ℂ) (0 : ℂ)
  obtain ⟨F, hF, hne⟩ := HassePrimitive.primitive f h
  exact ⟨F, hF, fun hi => (hne hi).elim⟩

variable [NeZero N]

def integrate (f : CuspForm (G N) 2) : ℍ → ℂ := (pick f).choose

lemma d_int (f : CuspForm (G N) 2) (z : ℍ) :
    HasDerivAt (integrate f ∘ ofComplex) (f z) (z : ℂ) :=
  (pick f).choose_spec.1 z

def pairing (z₀ : ℍ) (S : Finset (Gamma0 N)) :
    CuspForm (G N) 2 →ₗ[ℂ] (↥S → ℂ) where
  toFun f B := v (integrate f) z₀ B.val
  map_add' f g := by
    funext B
    have h := diff_eq (fun w => integrate (f+g) w - (integrate f w + integrate g w))
      (fun z => by
        have e := (d_int (f+g) z).sub ((d_int f z).add (d_int g z))
        rw [show (f+g) z = f z + g z by rfl, sub_self] at e
        exact e) (A B.val • z₀) z₀
    change v (integrate (f+g)) z₀ B.val = v (integrate f) z₀ B.val + v (integrate g) z₀ B.val
    unfold v
    linear_combination h
  map_smul' c f := by
    funext B
    have h := diff_eq (fun w => integrate (c • f) w - c * integrate f w)
      (fun z => by
        have e := (d_int (c • f) z).sub ((d_int f z).const_mul c)
        rw [show (c • f) z = c * f z by rfl, sub_self] at e
        exact e) (A B.val • z₀) z₀
    change v (integrate (c • f)) z₀ B.val = c * v (integrate f) z₀ B.val
    unfold v
    linear_combination h

lemma generators (z₀ : ℍ) (S : Finset (Gamma0 N))
    (hS : Subgroup.closure (S : Set (Gamma0 N)) = ⊤)
    (f : CuspForm (G N) 2) (B : Gamma0 N) :
    v (integrate f) z₀ B ∈ Submodule.span ℤ (Set.range (pairing z₀ S f)) := by
  let F := integrate f
  have mul (B C : Gamma0 N) : v F z₀ (B*C) = v F z₀ B + v F z₀ C := by
    rw [← v_eq (d_int f) z₀ B (A C • z₀)]
    have h : A (B*C) = A B * A C := by simp [A]
    unfold v
    rw [h, mul_smul]
    abel
  have one : v F z₀ (1 : Gamma0 N) = 0 := by simp [v,A]
  let U := Submodule.span ℤ (Set.range (pairing z₀ S f))
  have hb : B ∈ Subgroup.closure (S : Set (Gamma0 N)) := by rw [hS]; exact Subgroup.mem_top _
  change v F z₀ B ∈ U
  induction hb using Subgroup.closure_induction with
  | mem x hx => exact Submodule.subset_span ⟨⟨x,hx⟩,rfl⟩
  | one => rw [one]; exact U.zero_mem
  | mul x y _ _ hx hy => rw [mul]; exact U.add_mem hx hy
  | inv x _ hx =>
    have h := mul x⁻¹ x
    rw [inv_mul_cancel, one] at h
    rw [eq_neg_of_add_eq_zero_left h.symm]
    exact U.neg_mem hx

lemma pairing_injective (z₀ : ℍ) (S : Finset (Gamma0 N))
    (hS : Subgroup.closure (S : Set (Gamma0 N)) = ⊤) :
    Function.Injective (pairing z₀ S) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro f h
  apply (pick f).choose_spec.2
  rintro _ ⟨B, hB, rfl⟩ z
  apply sub_eq_zero.mp
  change integrate f (A (⟨B,hB⟩ : Gamma0 N) • z) - integrate f z = 0
  rw [v_eq (d_int f) z₀]
  have hsub : Submodule.span ℤ (Set.range (pairing z₀ S f)) ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rw [h]
    exact Submodule.zero_mem _
  exact (Submodule.mem_bot (R := ℤ)).mp (hsub (generators z₀ S hS f ⟨B,hB⟩))

end PeriodLattice
end
end

end WeightTwoPeriods

open scoped MatrixGroups UpperHalfPlane in
open CongruenceSubgroup WeightTwoPeriods.PeriodLattice in
theorem ap_dim : ∀ N : ℕ, 0 < N → FiniteDimensional ℂ
    (CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) := by
  intro N hN
  classical
  letI : NeZero N := ⟨hN.ne'⟩
  letI : Group.FG SL(2, ℤ) :=
    ⟨⟨{ModularGroup.S, ModularGroup.T}, by
      simpa using _root_.SpecialLinearGroup.SL2Z_generators⟩⟩
  obtain ⟨S, hS⟩ := (inferInstance : Group.FG (Gamma0 N)).1
  let z₀ : ℍ := UpperHalfPlane.I
  exact FiniteDimensional.of_injective (pairing z₀ S) (pairing_injective z₀ S hS)

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := ap_dim
