import OMAStatements.S_mo_283629
import Mathlib.Analysis.LocallyConvex.SeparatingDual

-- Credit: @pankajarm

open OMA.S_mo_283629
open Filter Topology
open scoped ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_283629.main := by
  constructor
  · intro M E V W ι _ _ _ _ _ F H e a b L cover smooth localL
    constructor
    · rintro ⟨D, hD⟩ i j x hi hj f hf
      let s := writeIn (e j) (a j) f
      have hread : readIn (e j) (a j) s =ᶠ[𝓝 (e j x)] f :=
        ((e j).eventually_right_inverse' hj).mono fun u hu => by
          simp [s, readIn, writeIn, hu]
      have hchange : readIn (e i) (a i) s = modelChange (e i) (e j) (a i) (a j) f := rfl
      have hdi := hD s i x hi (hchange.symm ▸ smooth i j x hi hj f hf)
      have hdj := hD s j x hj (hf.congr_of_eventuallyEq hread)
      rw [localL _ _ _ hread] at hdj
      rw [← hchange, ← hdi, ← hdj, Equiv.symm_apply_apply]
    · intro hcov
      classical
      let good (s : ∀ x, F x) (x : M) (i : ι) :=
        x ∈ (e i).source ∧ ContDiffAt ℝ ∞ (readIn (e i) (a i) s) (e i x)
      refine ⟨fun s x => if h : ∃ i, good s x i then
        (b h.choose x).symm (L (readIn (e h.choose) (a h.choose) s) (e h.choose x))
        else (b (cover x).choose x).symm (L (fun _ => 0) (e (cover x).choose x)), ?_⟩
      intro s i x hi hsi
      have hex : ∃ i, good s x i := ⟨i, hi, hsi⟩
      simp only [dif_pos hex]
      let j := hex.choose
      have hj : good s x j := hex.choose_spec
      have hgerm :
          modelChange (e i) (e j) (a i) (a j) (readIn (e j) (a j) s)
            =ᶠ[𝓝 (e i x)] readIn (e i) (a i) s :=
        (((e i).tendsto_symm hi).eventually ((e j).eventually_left_inverse hj.1)).mono
          fun u hu => by
            change (e j).symm (e j ((e i).symm u)) = (e i).symm u at hu
            simpa only [modelChange, readIn, Equiv.symm_apply_apply] using
              congrArg (fun z => a i ((e i).symm u)
                ((a j ((e i).symm u)).symm (a j z (s z)))) hu
      have h := hcov i j x hi hj.1 _ hj.2
      rw [localL _ _ _ hgerm] at h
      exact h.symm
  · constructor
    · intro E _ _ φ x v w hφ
      constructor
      · intro h
        apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2
        intro g
        have hg := h g g.contDiff.contDiffAt
        simpa only [fderiv_comp x g.differentiableAt hφ, g.fderiv,
          ContinuousLinearMap.comp_apply] using hg
      · intro h f hf
        rw [fderiv_comp x (hf.differentiableAt (by simp)) hφ,
          ContinuousLinearMap.comp_apply, h]
    · intro E _ _ v h
      apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2
      intro g
      have hg := h g g.contDiff.contDiffAt
      have hcomp : (⇑g ∘ (Neg.neg : E → E)) = fun y => -g y :=
        funext fun y => g.map_neg y
      rw [hcomp, fderiv_fun_neg, g.fderiv, ContinuousLinearMap.neg_apply] at hg
      rw [g.map_zero]
      exact CharZero.neg_eq_self_iff.mp hg
