import OMAStatements.S_mo_313778
import Mathlib

open OMA.S_mo_313778

theorem OMA.solution : type_of% @OMA.S_mo_313778.main := by
  have hnorm_nn : ∀ G : Fin 6 → ℝ, 0 ≤ normSq G := fun G =>
    Finset.sum_nonneg fun i _ => sq_nonneg (G i)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro F
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · funext i; fin_cases i <;> simp [hodge2]
    · funext i; change F i = (F i + hodge2 F i) / 2 + (F i - hodge2 F i) / 2; ring
    · funext i; fin_cases i <;> simp [hodge2, sdPart] <;> ring
    · funext i; fin_cases i <;> simp [hodge2, asdPart] <;> ring
    · constructor
      · rintro rfl
        exact ⟨funext fun i => by fin_cases i <;> simp [sdPart, hodge2],
          funext fun i => by fin_cases i <;> simp [asdPart, hodge2]⟩
      · rintro ⟨hp, hm⟩
        funext i
        have h1 : (F i + hodge2 F i) / 2 = 0 := congrFun hp i
        have h2 : (F i - hodge2 F i) / 2 = 0 := congrFun hm i
        change F i = 0
        linarith
  · refine ⟨![1, 0, 0, -1, 0, 0], ?_, ?_⟩
    · intro h0
      have := congrFun h0 0
      norm_num at this
    · funext i
      fin_cases i <;> simp [sdPart, hodge2]
  · intro F
    have hsum : normSq F = normSq (sdPart F) + normSq (asdPart F) := by
      simp only [normSq, sdPart, asdPart, Fin.sum_univ_six, hodge2,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have hchg : topCharge F = normSq (sdPart F) - normSq (asdPart F) := by
      simp only [topCharge, normSq, sdPart, asdPart, Fin.sum_univ_six, hodge2,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have hp := hnorm_nn (sdPart F)
    have hm := hnorm_nn (asdPart F)
    refine ⟨hsum, hchg, abs_le.mpr ⟨by linarith, by linarith⟩, fun hsd => ?_⟩
    have hz : normSq (sdPart F) = 0 := by rw [hsd]; simp [normSq]
    linarith
  · intro n σ x hx
    rw [Equiv.sum_comp σ x]
    exact hx
  · intro t
    dsimp only
    constructor
    · funext i
      fin_cases i <;> simp
    · simp
