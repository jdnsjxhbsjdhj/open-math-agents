import OMAStatements.S_mo_249513
import Mathlib

namespace OMA_Helpers
open Real

def P (f : C(Circle, Circle)) (n : ℤ) : Prop :=
  ∃ g : C(ℝ, ℝ), (∀ t, Circle.exp (g t) = f (Circle.exp t)) ∧ g (2 * π) = g 0 + n * (2 * π)

lemma P_exists (f : C(Circle, Circle)) : ∃ n, P f n := by
  obtain ⟨e, he⟩ : ∃ e : ℝ, Circle.exp e = f (Circle.exp 0) := ⟨_, Circle.exp_arg _⟩
  obtain ⟨g, ⟨-, hg⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (f.comp ⟨Circle.exp, Circle.exp.continuous⟩) (0 : ℝ) e he
  have hg' : ∀ t, Circle.exp (g t) = f (Circle.exp t) := fun t => congrFun hg t
  have h : Circle.exp (g (2 * π)) = Circle.exp (g 0) := by
    rw [hg', hg', Circle.exp_two_pi, Circle.exp_zero]
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h
  exact ⟨m, g, hg', hm⟩

lemma P_unique {f : C(Circle, Circle)} {m n : ℤ} (hm : P f m) (hn : P f n) : m = n := by
  obtain ⟨g, hg, h1⟩ := hm
  obtain ⟨k, hk, h2⟩ := hn
  obtain ⟨j, hj⟩ := Circle.exp_eq_exp.mp ((hg 0).trans (hk 0).symm)
  have key : g = k + ContinuousMap.const ℝ (j * (2 * π)) := by
    refine (Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
      (f.comp ⟨Circle.exp, Circle.exp.continuous⟩) (0 : ℝ) (g 0) (hg 0)).unique
      ⟨rfl, funext hg⟩ ⟨by simp [hj], funext fun t => ?_⟩
    have : Circle.exp (k t + j * (2 * π)) = Circle.exp (k t) := Circle.exp_eq_exp.mpr ⟨j, rfl⟩
    exact this.trans (hk t)
  have h3 : g (2 * π) = k (2 * π) + j * (2 * π) := by rw [key]; rfl
  have h4 : (m : ℝ) * (2 * π) = n * (2 * π) := by linarith
  exact_mod_cast mul_right_cancel₀ (by positivity) h4

lemma P_near (f : C(Circle, Circle)) (n : ℤ) (hn : P f n) : ∀ᶠ f' in nhds f, P f' n := by
  have hU : IsOpen {z : Circle | (z : ℂ) ∈ Complex.slitPlane} :=
    Complex.isOpen_slitPlane.preimage continuous_subtype_val
  have hO := ContinuousMap.isOpen_setOf_mapsTo (isCompact_univ (X := Circle)) hU
  have hc : Continuous fun f' : C(Circle, Circle) => f' / f := continuous_id.div' continuous_const
  have h1 := (hO.preimage hc).mem_nhds (x := f) (by
    intro z _
    simp [Complex.one_mem_slitPlane])
  filter_upwards [h1] with f' hf'
  obtain ⟨g, hg, h2⟩ := hn
  have hs : ∀ z : Circle, ((f' z / f z : Circle) : ℂ) ∈ Complex.slitPlane :=
    fun z => hf' (Set.mem_univ z)
  have hcont : Continuous fun t : ℝ =>
      Complex.arg ((f' (Circle.exp t) / f (Circle.exp t) : Circle) : ℂ) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    refine ContinuousAt.comp (f := fun t : ℝ =>
      ((f' (Circle.exp t) / f (Circle.exp t) : Circle) : ℂ))
      (Complex.continuousAt_arg (hs _)) (Continuous.continuousAt ?_)
    exact continuous_subtype_val.comp
      ((f'.continuous.comp Circle.exp.continuous).div'
        (f.continuous.comp Circle.exp.continuous))
  refine ⟨g + ⟨_, hcont⟩, fun t => ?_, ?_⟩
  · simp only [ContinuousMap.add_apply, ContinuousMap.coe_mk]
    rw [Circle.exp_add, hg, Circle.exp_arg, mul_div_cancel]
  · simp only [ContinuousMap.add_apply, ContinuousMap.coe_mk, h2, Circle.exp_two_pi,
      Circle.exp_zero]
    ring

lemma deg_exists : ∃ deg : LocallyConstant C(Circle, Circle) ℤ, Function.Surjective deg := by
  choose d hd using P_exists
  refine ⟨⟨d, (IsLocallyConstant.iff_eventually_eq _).mpr fun f => ?_⟩, fun n => ?_⟩
  · filter_upwards [P_near f _ (hd f)] with f' h
    exact P_unique (hd f') h
  · refine ⟨⟨fun z => z ^ n, continuous_zpow n⟩, P_unique (hd _) ?_⟩
    refine ⟨⟨fun t => n * t, by fun_prop⟩, fun t => ?_, ?_⟩
    · simpa using Circle.exp_int_mul n t
    · simp

lemma not_fin {X : Type} [TopologicalSpace X] (deg : LocallyConstant X ℤ)
    (h : Function.Surjective deg) : ¬ Module.Finite ℝ (LocallyConstant X ℝ) := by
  intro hf
  let L : (ℤ →₀ ℝ) →ₗ[ℝ] LocallyConstant X ℝ :=
    { toFun := fun a => deg.map a
      map_add' := fun a b => by ext; simp
      map_smul' := fun a b => by ext; simp }
  have hL : Function.Injective L := by
    intro a b hab
    ext n
    obtain ⟨x, rfl⟩ := h n
    exact congrArg (fun F : LocallyConstant X ℝ => F x) hab
  have := Module.Finite.of_injective L hL
  have := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℝ) (ι := ℤ))
  exact not_finite ℤ

lemma rank_one : Module.finrank ℝ (LocallyConstant Circle ℝ) = 1 := by
  refine finrank_eq_one (LocallyConstant.const Circle (1 : ℝ)) (fun h => ?_) fun w => ⟨w 1, ?_⟩
  · have := congrArg (fun F : LocallyConstant Circle ℝ => F 1) h
    simp at this
  · ext z
    simpa using w.apply_eq_of_preconnectedSpace 1 z

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_249513.main := by
  obtain ⟨deg, h⟩ := OMA_Helpers.deg_exists
  exact ⟨OMA_Helpers.rank_one, ⟨deg, h⟩, OMA_Helpers.not_fin deg h,
    fun n M _ => ⟨ContinuousMap.homeoFnOfDiscrete⟩⟩
