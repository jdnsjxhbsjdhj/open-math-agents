import OMAStatements.S_mo_237904

open OMA.S_mo_237904
open Matrix
open scoped Kronecker

theorem OMA.solution : type_of% @OMA.S_mo_237904.main := by
  have tensor : ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
      (A : Fin 3 → Matrix ι ι ℂ) (DA : Fin 3 → Fin 3 → Matrix ι ι ℂ)
      (B : Fin 3 → Matrix κ κ ℂ) (DB : Fin 3 → Fin 3 → Matrix κ κ ℂ),
      (∀ i, (A i).trace = 0) → (∀ i j, (DA i j).trace = 0) →
      (∀ i, (B i).trace = 0) → (∀ i j, (DB i j).trace = 0) →
      cs (fun i => A i ⊗ₖ (1 : Matrix κ κ ℂ) + (1 : Matrix ι ι ℂ) ⊗ₖ B i)
          (fun i j => DA i j ⊗ₖ (1 : Matrix κ κ ℂ) + (1 : Matrix ι ι ℂ) ⊗ₖ DB i j)
        = (Fintype.card κ : ℂ) * cs A DA + (Fintype.card ι : ℂ) * cs B DB := by
    intro ι κ _ _ _ _ A DA B DB hA hDA hB hDB
    simp only [cs, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    simp only [add_mul, mul_add, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.trace_add, Matrix.trace_kronecker, Matrix.trace_one, hA, hB, hDA, hDB,
      mul_zero, zero_mul, add_zero, zero_add]
    ring
  have vec : ∀ (w : Fin 3 → Fin 3 → ℂ) (dw : Fin 3 → Fin 3 → Fin 3 → ℂ),
      cs (fun i => conn vecGen (w i)) (fun i j => conn vecGen (dw i j))
        = 4 * cs (fun i => conn spinGen (w i)) (fun i j => conn spinGen (dw i j)) := by
    intro w dw
    have I2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have I3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, I2]; ring
    have I4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
    simp [cs, eps, conn, vecGen, spinGen, Fin.sum_univ_three, Fin.sum_univ_two,
      Matrix.trace_fin_three, Matrix.trace_fin_two, Matrix.mul_apply]
    ring_nf
    simp only [I2, I3, I4]
    ring
  have trS : ∀ w : Fin 3 → ℂ, (conn spinGen w).trace = 0 := by
    intro w
    simp [conn, spinGen, Matrix.trace_fin_two]
    ring
  have trV : ∀ w : Fin 3 → ℂ, (conn vecGen w).trace = 0 := by
    intro w
    simp [conn, vecGen, Matrix.trace_fin_three]
  refine ⟨tensor, fun w dw => ⟨vec w dw, ?_⟩, fun p k => by ring⟩
  rw [tensor (Fin 2) (Fin 3) _ _ _ _ (fun i => trS _) (fun i j => trS _) (fun i => trV _)
    (fun i j => trV _), vec w dw]
  simp only [Fintype.card_fin]
  push_cast
  ring
