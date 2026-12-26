import OMAReductions.R_arxiv_2411_07234_R1_H2_R2

-- Step arxiv-2411.07234.R1.H2.R2.H1: hypothesis H1 of reduction arxiv-2411.07234.R1.H2.R2
-- Credit: @leonardofz

namespace Arxiv241107234R1H2R2H1

private def zpowEquiv {X : Type} [MeasurableSpace X] (T : X ≃ᵐ X) : ℤ → (X ≃ᵐ X)
  | (n : ℕ) =>
    { toEquiv := T.toEquiv ^ n
      measurable_toFun := by
        induction n with
        | zero => exact measurable_id
        | succ m ih =>
          rw [pow_succ]
          exact ih.comp T.measurable
      measurable_invFun := by
        induction n with
        | zero => exact measurable_id
        | succ m ih =>
          show Measurable (fun x => ((T.toEquiv ^ m).symm (T.symm x)))
          exact ih.comp T.symm.measurable }
  | Int.negSucc n =>
    { toEquiv := (T.toEquiv ^ (n + 1)).symm
      measurable_toFun := by
        induction n with
        | zero => exact T.symm.measurable
        | succ m ih =>
          show Measurable (fun x => (T.toEquiv ^ (m + 1)).symm (T.symm x))
          exact ih.comp T.symm.measurable
      measurable_invFun := by
        induction n with
        | zero => exact T.measurable
        | succ m ih =>
          simp only [Equiv.symm_symm] at ih ⊢
          rw [pow_succ]
          exact ih.comp T.measurable }

private lemma zpowEquiv_apply_T {X : Type} [MeasurableSpace X] (T : X ≃ᵐ X) (x : X) (n : ℤ) :
    zpowEquiv T n (T x) = zpowEquiv T (n + 1) x := by
  cases n with
  | ofNat k =>
    change (T.toEquiv ^ k) (T.toEquiv x) = (T.toEquiv ^ (k + 1)) x
    rw [pow_succ]
    rfl
  | negSucc k =>
    cases k with
    | zero =>
      change T.toEquiv.symm (T.toEquiv x) = x
      simp
    | succ m =>
      have h1 : Int.negSucc (m + 1) + 1 = Int.negSucc m := by omega
      rw [h1]
      change (T.toEquiv ^ (m + 2)).symm (T.toEquiv x) = (T.toEquiv ^ (m + 1)).symm x
      apply (T.toEquiv ^ (m + 2)).injective
      rw [Equiv.apply_symm_apply]
      change T.toEquiv x = (T.toEquiv ^ (m + 2)) ((T.toEquiv ^ (m + 1)).symm x)
      rw [show m + 2 = 1 + (m + 1) by omega, pow_add, pow_one]
      simp

private lemma zpowEquiv_zero {X : Type} [MeasurableSpace X] (T : X ≃ᵐ X) (x : X) :
    zpowEquiv T 0 x = x := rfl

end Arxiv241107234R1H2R2H1

theorem OMA.solution : OMA.R_arxiv_2411_07234_R1_H2_R2.H1 := by
  intro X _ T k A hA
  classical
  let F : X → (ℤ → Fin k → Bool) := fun x n i => decide (Arxiv241107234R1H2R2H1.zpowEquiv T n x ∈ A i)
  refine ⟨F, ?_, ?_, ?_⟩
  · refine measurable_pi_lambda _ fun n => measurable_pi_lambda _ fun i => ?_
    have hpre : MeasurableSet ((Arxiv241107234R1H2R2H1.zpowEquiv T n) ⁻¹' A i) :=
      (Arxiv241107234R1H2R2H1.zpowEquiv T n).measurable (hA i)
    have hfun : (fun x : X => decide (Arxiv241107234R1H2R2H1.zpowEquiv T n x ∈ A i)) =
        fun x : X => if x ∈ (Arxiv241107234R1H2R2H1.zpowEquiv T n) ⁻¹' A i then true else false := by
      funext x
      by_cases hx : Arxiv241107234R1H2R2H1.zpowEquiv T n x ∈ A i <;> simp [hx]
    rw [hfun]
    exact measurable_const.ite hpre measurable_const
  · intro x n
    funext i
    dsimp only [F]
    rw [Arxiv241107234R1H2R2H1.zpowEquiv_apply_T]
  · intro i
    ext x
    simp only [Set.mem_preimage, Set.mem_setOf_eq, F, Arxiv241107234R1H2R2H1.zpowEquiv_zero]
    exact decide_eq_true_iff
