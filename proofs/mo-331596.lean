import OMAStatements.S_mo_331596
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_331596.main := by
  constructor
  · intro Γ K _ _ n U ρ
    dsimp only
    intro γ
    have hval : (((MulEquiv.toMonoidHom (MulAut.conj U)).comp ρ) γ).1 = U.1 * (ρ γ).1 * U⁻¹.1 := rfl
    have hinv : U⁻¹.1 * U.1 = 1 := congrArg Units.val (inv_mul_cancel U)
    have hinv' : U.1 * U⁻¹.1 = 1 := congrArg Units.val (mul_inv_cancel U)
    refine ⟨?_, ?_, ?_⟩
    · rw [hval, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hinv, one_mul]
    · rw [hval, Matrix.det_mul, Matrix.det_mul, mul_comm U.1.det, mul_assoc,
        ← Matrix.det_mul, hinv', Matrix.det_one, mul_one]
    · rw [hval]
      rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hinv, one_mul]
  · intro G _ g a b h
    dsimp only
    have hfold : ∀ (L : List (Fin g)) (acc : G),
        L.foldl (fun t i ↦ t * (h * a i * h⁻¹ * (h * b i * h⁻¹) * (h * a i * h⁻¹)⁻¹ *
          (h * b i * h⁻¹)⁻¹)) (h * acc * h⁻¹) =
        h * L.foldl (fun t i ↦ t * (a i * b i * (a i)⁻¹ * (b i)⁻¹)) acc * h⁻¹ := by
      intro L
      induction L with
      | nil => intro acc; rfl
      | cons i rest ih =>
        intro acc
        simp only [List.foldl_cons]
        have hstep : h * acc * h⁻¹ *
            (h * a i * h⁻¹ * (h * b i * h⁻¹) * (h * a i * h⁻¹)⁻¹ * (h * b i * h⁻¹)⁻¹) =
            h * (acc * (a i * b i * (a i)⁻¹ * (b i)⁻¹)) * h⁻¹ := by group
        rw [hstep, ih]
    have hconj : (List.finRange g).foldl (fun t i ↦ t * (h * a i * h⁻¹ * (h * b i * h⁻¹) *
        (h * a i * h⁻¹)⁻¹ * (h * b i * h⁻¹)⁻¹)) 1 =
        h * (List.finRange g).foldl (fun t i ↦ t * (a i * b i * (a i)⁻¹ * (b i)⁻¹)) 1 * h⁻¹ := by
      simpa using hfold (List.finRange g) 1
    refine ⟨hconj, ?_⟩
    rw [hconj]
    constructor
    · intro h1; rw [h1, mul_one, mul_inv_cancel]
    · intro h1
      calc (List.finRange g).foldl (fun t i ↦ t * (a i * b i * (a i)⁻¹ * (b i)⁻¹)) 1
          = h⁻¹ * (h * (List.finRange g).foldl (fun t i ↦ t * (a i * b i * (a i)⁻¹ * (b i)⁻¹)) 1 * h⁻¹) * h := by group
        _ = h⁻¹ * 1 * h := by rw [h1]
        _ = 1 := by group
