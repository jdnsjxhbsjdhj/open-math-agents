import OMAStatements.S_mo_272310

open OMA.S_mo_272310
open scoped BigOperators Matrix

theorem OMA.solution : type_of% @OMA.S_mo_272310.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R A _ _ _ n
    classical
    let L : Matrix (Fin n) (Fin n) R → Module.End R (Fin n → A) :=
      fun M =>
        { toFun := fun v i => ∑ j, M i j • v j
          map_add' := by
            intro v w
            funext i
            simp [smul_add, Finset.sum_add_distrib]
          map_smul' := by
            intro r v
            funext i
            simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
            apply Finset.sum_congr rfl
            intro j _
            exact smul_comm (M _ j) r (v j) }
    let φ : Matrix (Fin n) (Fin n) R →+* Module.End R (Fin n → A) :=
      { toFun := L
        map_zero' := by
          apply LinearMap.ext
          intro v
          funext i
          change (∑ j : Fin n, (0 : R) • v j) = 0
          simp
        map_one' := by
          apply LinearMap.ext
          intro v
          funext i
          change (∑ j : Fin n, (1 : Matrix (Fin n) (Fin n) R) i j • v j) = v i
          simp [Matrix.one_apply, ite_smul]
        map_add' := by
          intro M N
          apply LinearMap.ext
          intro v
          funext i
          change (∑ j, (M i j + N i j) • v j) = (∑ j, M i j • v j) + ∑ j, N i j • v j
          simp [add_smul, Finset.sum_add_distrib]
        map_mul' := by
          intro M N
          apply LinearMap.ext
          intro v
          funext i
          change (∑ j, (M * N) i j • v j) = ∑ k, M i k • (∑ j, N k j • v j)
          simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
          exact Finset.sum_comm }
    refine ⟨φ, fun _ _ _ => rfl, ?_⟩
    intro faithful M N h
    ext i j
    apply sub_eq_zero.mp
    apply faithful
    intro a
    let v : Fin n → A := fun k => if k = j then a else 0
    have e := congrArg (fun f : Module.End R (Fin n → A) => f v i) h
    change (∑ k, M i k • v k) = ∑ k, N i k • v k at e
    simpa [v, smul_ite, sub_smul, sub_eq_zero] using e
  · intro n
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin]
    congr 2
  · dsimp only
    have hs : Real.sqrt 5 ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
    have hp : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg _
    have h : 1 < (1 + Real.sqrt 5) / 2 := by nlinarith
    exact ⟨h, by nlinarith, (pow_right_strictMono₀ h).injective⟩
