import OMAStatements.S_mo_211381
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_211381.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro m lam σ hσ s
    let f : Fin m → ℝ := fun i ↦
      (if 0 < lam i then (1 : ℝ) else if lam i < 0 then -1 else 0) * |lam i| ^ (-s)
    have hneg : ∀ i : Fin m, f (σ i) = -f i := fun i ↦ by
      simp only [f, hσ i, abs_neg]
      by_cases hpos : 0 < lam i
      · rw [if_neg (by linarith), if_pos (by linarith), if_pos hpos]; ring
      · by_cases hlt : lam i < 0
        · rw [if_pos (by linarith), if_neg hpos, if_pos hlt]; ring
        · rw [if_neg (by linarith), if_neg (by linarith), if_neg hpos, if_neg hlt]; ring
    have hsum : ∑ i : Fin m, f i = -(∑ i : Fin m, f i) := by
      calc ∑ i : Fin m, f i = ∑ i : Fin m, f (σ i) := (Equiv.sum_comp σ f).symm
        _ = ∑ i : Fin m, -f i := Finset.sum_congr rfl fun i _ ↦ hneg i
        _ = -(∑ i : Fin m, f i) := Finset.sum_neg_distrib f
    linarith
  · intro V _ b q h2 hb0 hq
    have hq0 : q 0 = 0 := by
      have h := hq 0 0
      simp only [add_zero, hb0, ZMod.val_zero, mul_zero, Nat.cast_zero] at h
      exact add_left_cancel (h.symm.trans (add_zero (q 0)).symm)
    have hneg_eq : ∀ x : V, -x = x := fun x ↦ by
      have h := h2 x
      exact neg_eq_iff_add_eq_zero.mpr (by rw [add_comm]; exact h)
    refine ⟨hq0, fun x ↦ by rw [hneg_eq x], fun x ↦ ?_⟩
    have h := hq x x
    rw [h2 x, hq0] at h
    have hadd : q x + q x + (2 * (b x x).val : ZMod 4) = 0 := h.symm
    have h4 : (2 * (b x x).val : ZMod 4) + (2 * (b x x).val : ZMod 4) = 0 := by
      generalize b x x = u
      fin_cases u <;> decide
    rw [← two_mul] at hadd
    have : 2 * q x = -(2 * (b x x).val : ZMod 4) := eq_neg_of_add_eq_zero_left hadd
    rw [this]
    generalize b x x = u; fin_cases u <;> decide
  · dsimp only
    constructor
    · rw [Fintype.sum_prod_type]
      have hev : ∀ a b : ZMod 2, (2 * (a.val * b.val) : ZMod 4).val =
          if a = 1 ∧ b = 1 then 2 else 0 := fun a b ↦ by
        fin_cases a <;> fin_cases b <;> decide
      calc (∑ a : ZMod 2, ∑ b : ZMod 2, Complex.I ^ (2 * (a.val * b.val) : ZMod 4).val)
          = ∑ a : ZMod 2, ∑ b : ZMod 2, Complex.I ^ (if a = 1 ∧ b = 1 then 2 else 0) :=
            Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by rw [hev]
        _ = ∑ a : Fin 2, ∑ b : Fin 2,
              Complex.I ^ (if (a : ZMod 2) = 1 ∧ (b : ZMod 2) = 1 then 2 else 0) := rfl
        _ = 2 := by
            rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
            norm_num [Complex.I_sq]
    · rw [Fintype.sum_prod_type]
      have heval : ∀ (a b : ZMod 2), (2 * (a.val + b.val + a.val * b.val) : ZMod 4).val =
          if a = 0 ∧ b = 0 then 0 else 2 := fun a b ↦ by
        fin_cases a <;> fin_cases b <;> decide
      calc (∑ a : ZMod 2, ∑ b : ZMod 2,
            Complex.I ^ ((2 * (a.val + b.val + a.val * b.val) : ZMod 4)).val)
          = ∑ a : ZMod 2, ∑ b : ZMod 2, Complex.I ^ (if a = 0 ∧ b = 0 then 0 else 2) :=
            Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by rw [heval]
        _ = ∑ a : Fin 2, ∑ b : Fin 2,
              Complex.I ^ (if (a : ZMod 2) = 0 ∧ (b : ZMod 2) = 0 then 0 else 2) := rfl
        _ = -2 := by
            rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
            norm_num [Complex.I_sq]
