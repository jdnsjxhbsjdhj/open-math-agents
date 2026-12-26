import OMAStatements.S_mo_135339
import Mathlib

open OMA.S_mo_135339

theorem OMA.solution : type_of% @OMA.S_mo_135339.main := by
  have hinv : ∀ F : Fin 6 → ℝ, hodgeStar4 (hodgeStar4 F) = F := fun F => by
    ext i; fin_cases i <;> rfl
  have hisom : ∀ F : Fin 6 → ℝ, normSq6 (hodgeStar4 F) = normSq6 F := fun F => by
    unfold normSq6 dot6
    simp [Fin.sum_univ_six, hodgeStar4]; ring
  have hnn : ∀ F : Fin 6 → ℝ, 0 ≤ normSq6 F := fun F => by
    unfold normSq6 dot6
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (F i)
  have h0eq : ∀ F : Fin 6 → ℝ, normSq6 F = 0 ↔ F = 0 := fun F => by
    unfold normSq6 dot6
    constructor
    · intro h
      ext i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (F j))).mp h i (Finset.mem_univ i)
      exact mul_self_eq_zero.mp hi
    · intro h; simp [h]
  refine ⟨fun F => ⟨hinv F, hisom F⟩, ?_, ?_, ?_⟩
  · intro F
    refine ⟨?_, ?_, ?_, ?_, ?_, hnn _, hnn _⟩
    · ext i; simp [sdPart, asdPart]; ring
    · ext i; fin_cases i <;> simp [hodgeStar4, sdPart] <;> ring
    · ext i; fin_cases i <;> simp [hodgeStar4, asdPart] <;> ring
    · unfold dot6; simp [Fin.sum_univ_six, sdPart, asdPart, hodgeStar4]; ring
    · unfold normSq6 dot6; simp [Fin.sum_univ_six, sdPart, asdPart, hodgeStar4]; ring
  · intro F
    have henergy : normSq6 F = normSq6 (sdPart F) + normSq6 (asdPart F) := by
      unfold normSq6 dot6; simp [Fin.sum_univ_six, sdPart, asdPart, hodgeStar4]; ring
    have hsd_nn := hnn (sdPart F)
    have hasd_nn := hnn (asdPart F)
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_le]; constructor <;> linarith
    · constructor
      · intro h
        have hsd0 : normSq6 (sdPart F) = 0 := by linarith
        have hsdz : sdPart F = 0 := (h0eq _).mp hsd0
        ext i
        have hi := congrFun hsdz i
        simp only [sdPart, Pi.zero_apply] at hi
        have := congrFun (hinv F) i
        fin_cases i <;> simp [hodgeStar4] at hi ⊢ <;> linarith
      · intro h
        have hsdz : sdPart F = 0 := by
          ext i; simp [sdPart, h]
        rw [henergy, hsdz, (h0eq 0).mpr rfl]; ring
    · constructor
      · intro h
        have hasd0 : normSq6 (asdPart F) = 0 := by linarith
        have hasdz : asdPart F = 0 := (h0eq _).mp hasd0
        ext i
        have hi := congrFun hasdz i
        simp only [asdPart, Pi.zero_apply] at hi
        fin_cases i <;> simp [hodgeStar4] at hi ⊢ <;> linarith
      · intro h
        have hasdz : asdPart F = 0 := by
          ext i; simp [asdPart, h]
        rw [henergy, hasdz, (h0eq 0).mpr rfl]; ring
  · refine ⟨by simp [dkDim], by simp [dkDim], by simp [dkDim], by simp [dkDim], fun k => ?_⟩
    unfold dkDim; omega
