import OMAStatements.S_mo_417294
import Mathlib
-- ID: mo-417294
-- UTC: 2026-12-25T08:14:31Z
-- SHA: 59de8c82e532adc4cfc630b700092e43a561eaf2
-- Model: GPT-6

open OMA.S_mo_417294

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_417294.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro R _ n a
    have ev (u v : FreeWord n) : evalWord a (u ++ v) = evalWord a u * evalWord a v := by
      induction u with
      | nil => simp [evalWord]
      | cons p w ih =>
        obtain ⟨i,b⟩ := p
        cases b <;> simp [evalWord, ih, mul_assoc]
    have prod (j : Fin n) (u v : FreeWord n) :
        foxDeriv a j (u ++ v) = foxDeriv a j u + (evalWord a u : R) * foxDeriv a j v := by
      induction u with
      | nil => simp [foxDeriv, evalWord]
      | cons p w ih =>
        obtain ⟨i,b⟩ := p
        cases b <;> simp [foxDeriv, evalWord, ih, mul_add, add_assoc, mul_assoc]
    have ei (w : FreeWord n) : evalWord a (invWord w) = (evalWord a w)⁻¹ := by
      induction w with
      | nil => simp [invWord, evalWord]
      | cons p w ih =>
        obtain ⟨i,b⟩ := p
        rw [show invWord ((i,b)::w) = invWord w ++ [(i,!b)] by simp [invWord], ev, ih]
        cases b <;> simp [evalWord]
    have di (j : Fin n) (w : FreeWord n) :
        foxDeriv a j (invWord w) = -(((evalWord a w)⁻¹ : Rˣ) : R) * foxDeriv a j w := by
      induction w with
      | nil => simp [invWord, foxDeriv]
      | cons p w ih =>
        obtain ⟨i,b⟩ := p
        rw [show invWord ((i,b)::w) = invWord w ++ [(i,!b)] by simp [invWord]]
        rw [prod, ei, ih]
        cases b <;> by_cases h : i = j <;>
          simp [foxDeriv, evalWord, h, mul_add, mul_assoc] <;> abel
    refine ⟨prod, di, ?_, ?_, ?_⟩
    · intro j i u v
      by_cases h : i = j <;>
        simp [List.append_assoc, prod, foxDeriv, h, mul_add, ← mul_assoc]
    · intro w
      induction w with
      | nil => simp [foxDeriv, evalWord]
      | cons p w ih =>
        obtain ⟨i,b⟩ := p
        cases b <;>
          simp only [foxDeriv, evalWord, Units.val_mul, add_mul, Finset.sum_add_distrib,
            ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
            mul_assoc, ← Finset.mul_sum, ih] <;>
          simp [mul_sub] <;> noncomm_ring
    · intro j u v
      simp only [commWord, prod, ev, di, ei, Units.val_mul]
      noncomm_ring
  · intro R _ A B h
    have e : (A : R) * B * A = (B : R) * A * B := congrArg Units.val h
    have f : (Fin.cases A (fun _ => B) : Fin 2 → Rˣ) 1 = B := rfl
    have c (x : R) (u : Rˣ) : x * (u : R) * ↑u⁻¹ = x := by rw [mul_assoc, Units.mul_inv, mul_one]
    norm_num [trefoilRelator, foxDeriv, f, mul_add, ← mul_assoc, e, c]
    refine ⟨?_, ?_, ?_⟩ <;> noncomm_ring [e]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [trefoilMatA, trefoilMatB, Matrix.mul_apply, Fin.sum_univ_two]
    · intro h
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) h
      norm_num [trefoilMatA, trefoilMatB, Matrix.mul_apply, Fin.sum_univ_two] at this
    · norm_num [trefoilMatA, Matrix.det_fin_two]
    · norm_num [trefoilMatB, Matrix.det_fin_two]
    · intro R _ t
      norm_num [trefoilMatA, trefoilMatB, Matrix.det_fin_two, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.one_apply] <;> constructor <;> ring
  · intro g V h R _
    let W := V.map (Int.castRingHom R)
    change Matrix.det ((1 : R) • W - W.transpose) = 1 ∧ _
    constructor
    · rw [one_smul]
      have e := congrArg (Int.castRingHom R) h
      rw [RingHom.map_det, map_one] at e
      convert e using 2
      ext i j
      simp [W]
    · intro u
      change (u : R) ^ (2*g) * Matrix.det ((↑u⁻¹ : R) • W - W.transpose) =
        Matrix.det ((u : R) • W - W.transpose)
      rw [show (u : R) ^ (2*g) = (u : R) ^ Fintype.card (Fin (2*g)) by simp, ← Matrix.det_smul, smul_sub, smul_smul, Units.mul_inv, one_smul]
      rw [← Matrix.det_transpose ((u : R) • W - W.transpose), Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_transpose, ← neg_sub W, Matrix.det_neg]
      simp [pow_mul]
  · refine ⟨?_, ?_, ?_⟩
    · norm_num [trefoilSeifert, Matrix.det_fin_two]
    · norm_num [figureEightSeifert, Matrix.det_fin_two]
    · intro R _ t
      norm_num [seifertAlexander, trefoilSeifert, figureEightSeifert, Matrix.det_fin_two]
      constructor <;> ring
