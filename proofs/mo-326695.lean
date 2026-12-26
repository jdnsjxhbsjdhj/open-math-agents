import OMAStatements.S_mo_326695
import Mathlib

open CategoryTheory

namespace OMA_Helpers

theorem core (V : Type) [AddCommGroup V] [Module ℚ V] (h2 : Module.finrank ℚ V = 2)
    (A B : V →ₗ[ℚ] V) (hA : ∀ v, A (A v) = -v) (hB : ∀ v, B (B v) = -v)
    (hAB : ∀ v, B (A v) = - A (B v)) : False := by
  have : Module.Finite ℚ V := Module.finite_of_finrank_pos (by omega)
  obtain ⟨v, hv⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℚ) (M := V)).1 (by omega)
  have hli : LinearIndependent ℚ ![v, A v] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h1 : A (s • v + t • A v) = 0 := by rw [hst, map_zero]
    simp only [map_add, map_smul, hA, smul_neg] at h1
    have h3 : (s * s + t * t) • v = 0 := by
      have h4 : s • (s • v + t • A v) - t • (s • A v + -(t • v)) = 0 := by
        rw [hst, h1]; simp
      rw [← h4, add_smul, mul_smul, mul_smul]
      simp only [smul_add, smul_neg]
      rw [smul_comm s t]
      abel
    rcases smul_eq_zero.1 h3 with h | h
    · constructor <;> nlinarith
    · exact absurd h hv
  have hspan := hli.span_eq_top_of_card_eq_finrank (by simp [h2])
  have hmem : B v ∈ Submodule.span ℚ (Set.range ![v, A v]) := by rw [hspan]; trivial
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union, Submodule.mem_span_pair] at hmem
  obtain ⟨a, b, hab⟩ := hmem
  have := hB v
  rw [← hab] at this
  simp only [map_add, map_smul, hAB] at this
  rw [← hab] at this
  simp only [map_add, map_smul, hA] at this
  have h5 : (a * a + b * b + 1) • v = 0 := by
    rw [add_smul, add_smul, mul_smul, mul_smul, one_smul]
    have h6 := congrArg (fun x => x + v) this
    simp only [neg_add_cancel] at h6
    rw [← h6]
    simp only [smul_add, smul_neg, smul_comm a b]
    abel
  rcases smul_eq_zero.1 h5 with h | h
  · nlinarith
  · exact hv h

theorem inj_one_tmul (K V : Type) [Field K] [CharZero K] [AddCommGroup V] [Module ℚ V] :
    Function.Injective (fun x : V => (1 : K) ⊗ₜ[ℚ] x) := by
  have h1 : Function.Injective ((Algebra.linearMap ℚ K).rTensor V) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ (algebraMap ℚ K).injective
  have h2 : (fun x : V => (1 : K) ⊗ₜ[ℚ] x) =
      ((Algebra.linearMap ℚ K).rTensor V) ∘ (TensorProduct.lid ℚ V).symm := by
    funext x; simp
  rw [h2]
  exact h1.comp (TensorProduct.lid ℚ V).symm.injective

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_326695.main := by
  intro k _ _ w hw
  have h2 : (2 : k) = 0 := CharTwo.two_eq_zero
  have hneg : (⟨1, 0, 0, 1⟩ : WeierstrassCurve.VariableChange k) ∈
      MulAction.stabilizer (WeierstrassCurve.VariableChange k) (OMA.S_mo_326695.curve k) := by
    rw [MulAction.mem_stabilizer_iff, WeierstrassCurve.variableChange_def]
    ext <;> simp [OMA.S_mo_326695.curve]
    all_goals grind
  have hi : (⟨1, 1, 1, w⟩ : WeierstrassCurve.VariableChange k) ∈
      MulAction.stabilizer (WeierstrassCurve.VariableChange k) (OMA.S_mo_326695.curve k) := by
    rw [MulAction.mem_stabilizer_iff, WeierstrassCurve.variableChange_def]
    ext <;> simp [OMA.S_mo_326695.curve]
    all_goals grind
  have hj : (⟨1, w + 1, w, w⟩ : WeierstrassCurve.VariableChange k) ∈
      MulAction.stabilizer (WeierstrassCurve.VariableChange k) (OMA.S_mo_326695.curve k) := by
    rw [MulAction.mem_stabilizer_iff, WeierstrassCurve.variableChange_def]
    ext <;> simp [OMA.S_mo_326695.curve]
    all_goals grind
  have he : (OMA.S_mo_326695.curve k).Δ = 1 := by
    simp [OMA.S_mo_326695.curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    grind
  have hE : (OMA.S_mo_326695.curve k).IsElliptic := ⟨by rw [he]; exact isUnit_one⟩
  refine ⟨⟨hE, ?_⟩, ⟨_, hneg⟩, ?_, ?_⟩
  · simp [WeierstrassCurve.j, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      OMA.S_mo_326695.curve]
  · intro x y
    simp [WeierstrassCurve.Affine.negY, OMA.S_mo_326695.curve]
    grind
  · intro K _ _ n Y ⟨hdim, hN⟩
    let F : OMA.S_mo_326695.AutE k → _ := fun g =>
      ((OMA.S_mo_326695.HQ n).map (Y.map
        (show SingleObj.star (OMA.S_mo_326695.AutE k) ⟶ SingleObj.star _ from g))).hom
    have hF : ∀ f g, F (g * f) = (F g).comp (F f) := by
      intro f g
      simp only [F]
      rw [← SingleObj.comp_as_mul, Functor.map_comp, Functor.map_comp, ModuleCat.hom_comp]
    rw [Module.finrank_baseChange] at hdim
    have hN' : ∀ v, F ⟨_, hneg⟩ v = -v := by
      intro v
      apply OMA_Helpers.inj_one_tmul K
      have := LinearMap.congr_fun hN ((1 : K) ⊗ₜ v)
      show (1 : K) ⊗ₜ[ℚ] _ = (1 : K) ⊗ₜ[ℚ] (-v)
      rw [TensorProduct.tmul_neg]
      simpa [F] using this
    let i : OMA.S_mo_326695.AutE k := ⟨_, hi⟩
    let j : OMA.S_mo_326695.AutE k := ⟨_, hj⟩
    have hii : i * i = ⟨_, hneg⟩ := by
      apply Subtype.ext
      simp only [i, Subgroup.coe_mul]
      rw [WeierstrassCurve.VariableChange.mul_def]
      ext <;> simp <;> grind
    have hjj : j * j = ⟨_, hneg⟩ := by
      apply Subtype.ext
      simp only [j, Subgroup.coe_mul]
      rw [WeierstrassCurve.VariableChange.mul_def]
      ext <;> simp <;> grind
    have hji : j * i = ⟨_, hneg⟩ * (i * j) := by
      apply Subtype.ext
      simp only [i, j, Subgroup.coe_mul]
      rw [WeierstrassCurve.VariableChange.mul_def, WeierstrassCurve.VariableChange.mul_def,
        WeierstrassCurve.VariableChange.mul_def]
      ext <;> simp <;> grind
    refine OMA_Helpers.core _ hdim (F i) (F j) ?_ ?_ ?_
    · intro v
      rw [← LinearMap.comp_apply, ← hF, hii, hN']
    · intro v
      rw [← LinearMap.comp_apply, ← hF, hjj, hN']
    · intro v
      rw [← LinearMap.comp_apply, ← hF, hji, hF, LinearMap.comp_apply, hN', hF,
        LinearMap.comp_apply]
