import OMAStatements.S_mo_105044

open OMA.S_mo_105044 MeasureTheory

theorem Yanti {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} (v : E)
    (η : Form (E × ℝ) (n + 2)) :
    contract v (timePart η) = -timePart (contract (v, 0) η) := by
  ext m
  simp [contract, timePart]
  have hs : ∀ w : Fin (n + 2) → E × ℝ, η (w ∘ Equiv.swap 0 1) = -η w :=
    fun w => η.toAlternatingMap.map_swap w Fin.zero_ne_one
  rw [← hs]
  congr 1
  funext k
  refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun k => ?_) k) k
  · simp
  · simp
  · simp [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (Fin.succ_succ_ne_one k)]

theorem OMA.solution : type_of% @OMA.S_mo_105044.main := by
  intro E _ _ _ M _ _ _ n ω X hω x
  unfold homotopy
  have hi : IntervalIntegrable (fun t => timePart (ω x t)) volume 0 1 :=
    (timePart.continuous.comp (hω x)).intervalIntegrable 0 1
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ hi, ← intervalIntegral.integral_neg]
  congr 1
  funext t
  exact Yanti _ _
