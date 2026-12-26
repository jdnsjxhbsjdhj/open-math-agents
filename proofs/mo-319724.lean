import OMAStatements.S_mo_319724
import Mathlib

section

open OMA.S_mo_319724 MvPolynomial

private lemma eval_lift3 {K : Type*} [Field K] (r : Fin 4 → K) (G : MvPolynomial (Fin 3) K) :
    eval r (lift3 G) = eval (forgetW r) G :=
  eval_rename _ _ _

private lemma homog_eval_smul {K : Type*} [Field K] {n d : ℕ}
    {G : MvPolynomial (Fin n) K} (hG : G.IsHomogeneous d) (c : K) (p : Fin n → K) :
    eval (c • p) G = c ^ d * eval p G := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [← hG (mem_support_iff.1 hs)]
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  ring

private lemma ez {K : Type*} [Field K] {G : MvPolynomial (Fin 3) K} {d : ℕ}
    (h : G.IsHomogeneous (d + 1)) : eval (qPt K) (lift3 G) = 0 := by
  simpa [eval_lift3, show forgetW (qPt K) = 0 by funext i; fin_cases i <;> rfl] using
    homog_eval_smul h 0 0

theorem OMA.solution : type_of% @OMA.S_mo_319724.main := by
  intro K _ F3 F4 hF3 hF4
  have pl (G : MvPolynomial (Fin 3) K) : pderiv 3 (lift3 G) = 0 :=
    pderiv_eq_zero_of_notMem_vars fun h =>
      let ⟨j, _, hj⟩ := Finset.mem_image.1 (vars_rename _ G h); Fin.castSucc_ne_last j hj
  have pc (i : Fin 3) (G : MvPolynomial (Fin 3) K) :
      pderiv i.castSucc (lift3 G) = lift3 (pderiv i G) :=
    pderiv_rename (Fin.castSucc_injective _) i G
  refine ⟨((isHomogeneous_X K 3).mul hF3.rename_isHomogeneous).add hF4.rename_isHomogeneous,
    ?_, ?_, ?_, fun p hp => ?_, fun r hr _ => ?_, fun r t hr => ?_,
    fun F2 p hF2 w1 w2 w3 h1 h2 h3 => ?_⟩
  iterate 3 simp [Fin.forall_fin_succ', tripleQuartic, pc, pl, ez hF3, ez hF4, ez hF3.pderiv,
    ez hF4.pderiv, ez hF3.pderiv.pderiv, ez hF4.pderiv.pderiv]
  · have hfw : forgetW (projInv F3 F4 p) = eval p F3 • p := by
      funext i; fin_cases i <;> simp [forgetW, projInv, mul_comm]
    have h3 : eval (forgetW (projInv F3 F4 p)) F3 = eval p F3 ^ 4 := by
      rw [hfw, homog_eval_smul hF3]; ring
    refine ⟨?_, h3, by simp [h3, hp], hfw⟩
    simp [tripleQuartic, eval_lift3, hfw, homog_eval_smul hF3, homog_eval_smul hF4]
    simp [projInv]; ring
  · simp [tripleQuartic, eval_lift3] at hr
    funext i; fin_cases i <;> simp [projInv, forgetW, mul_comm]; linear_combination -hr
  · rwa [eval_lift3, show forgetW ![r 0, r 1, r 2, t] = forgetW r by funext i; fin_cases i <;> rfl,
      ← eval_lift3]
  · have hfw (w : K) : forgetW ![p 0, p 1, p 2, w] = p := by funext i; fin_cases i <;> rfl
    simp [eval_lift3, hfw] at h1 h2 h3
    have : eval p F2 * ((w1 - w2) * ((w1 - w3) * (w2 - w3))) = 0 := by
      linear_combination (w2 - w3) * h1 - (w1 - w3) * h2 + (w1 - w2) * h3
    simpa [hF2, sub_eq_zero] using this

end
