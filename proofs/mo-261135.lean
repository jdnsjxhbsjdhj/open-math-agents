import OMAStatements.S_mo_261135
import Mathlib

section
open OMA.S_mo_261135 Complex

theorem OMA.solution : type_of% @OMA.S_mo_261135.main := by
  have nz : ∀ w : ℂ, 1 < w.re → completedRiemannZeta w ≠ 0 := fun w h h0 =>
    riemannZeta_ne_zero_of_one_lt_re h (by simp [riemannZeta_def_of_ne_zero (ne_zero_of_one_lt_re h), h0])
  have fe : ∀ a b c d : ℂ, completedRiemannZeta a ≠ 0 ∧ completedRiemannZeta b ≠ 0 → c = 1 - b →
      d = 1 - a → completedRiemannZeta a / completedRiemannZeta b *
        (completedRiemannZeta c / completedRiemannZeta d) = 1 := by
    rintro a b _ _ h rfl rfl
    rw [completedRiemannZeta_one_sub, completedRiemannZeta_one_sub, div_mul_div_cancel₀' h.1,
      div_self h.2]
  refine ⟨fun n w₁ w₂ s H => ?_, fun n s H => ?_,
    (and_iff_left_of_imp fun T => ?_).2 fun p q hp z H => ?_⟩
  · have hm : ∀ w : Equiv.Perm (Fin n), ∀ a, a ∈ invSet w ↔ a.1 < a.2 ∧ w a.2 < w a.1 := by
      simp [invSet]
    unfold glnC
    rw [← Finset.prod_sdiff (s₁ := invSet w₁) fun a h => by
      exact (hm _ _).2 ⟨((hm _ _).1 h).1, H a h⟩, mul_comm]
    congr 1
    exact Finset.prod_equiv (w₁.prodCongr w₁) (fun ⟨i, j⟩ => by
      have := H (j, i)
      simp [hm] at this ⊢
      have := w₁.apply_eq_iff_eq (x := i) (y := j)
      omega) (by simp)
  · unfold glnC
    rw [← Finset.prod_equiv ((Equiv.prodComm _ _).trans (Fin.revPerm.prodCongr Fin.revPerm))
      (s := invSet Fin.revPerm) ?_ fun _ _ => rfl, ← Finset.prod_mul_distrib]
    · exact Finset.prod_eq_one fun a h =>
        fe _ _ _ _ (H _ _ (Finset.mem_filter.1 h).2.2) (by ring!) (by ring!)
    · simp [invSet]
  · refine ⟨fun n hn z H => ?_, fun n _ z h1 h2 => fe _ _ _ _ ⟨h1, h2⟩ (by ring) (by ring),
      fun p q hp _ => ?_, fun p q hp z hz j => ?_⟩
    · rw [T _ 1 (by omega) z fun k hk => H k (by omega)]
      simp [Nat.sub_sub]
    · refine ⟨by simp [Nat.cast_pred hp], fun j hj => ⟨by omega, nz _ (by simp [Nat.cast_pred hp]; omega)⟩,
        fun j => ⟨by omega, nz _ (by norm_cast; omega)⟩, fun k hk => ?_⟩
      dsimp only
      split_ifs <;> (try rw [Nat.cast_sub (by omega)]) <;> (try rw [Nat.cast_sub (by omega)]) <;>
        push_cast <;> first | omega | ring
    · have := Nat.cast_nonneg (α := ℝ) j.1
      have := Nat.cast_nonneg (α := ℝ) p
      exact ⟨nz _ (by simp [Nat.cast_pred hp]; linarith), nz _ (by simp; linarith)⟩
  · rw [maxParC, Finset.prod_comm]
    refine Finset.prod_congr rfl fun j _ => ?_
    have h : ∀ i ≤ p, completedRiemannZeta (z - i + 1 + j) ≠ 0 := fun i hi => by
      convert H (p - i + j) (by omega) using 2
      push_cast [Nat.cast_sub hi]
      ring
    have key : ∀ m ≤ p, ∏ i : Fin m, completedRiemannZeta (z - i + j) /
        completedRiemannZeta (z - i + j + 1) =
        completedRiemannZeta (z - m + 1 + j) / completedRiemannZeta (z + 1 + j) := by
      intro m hm
      induction m with
      | zero => simpa using (div_self (h 0 hm)).symm
      | succ m ih =>
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (by omega), add_right_comm _ _ (1:ℂ), div_mul_div_cancel₀' (h m (by omega))]
        push_cast
        ring_nf
    rw [key p le_rfl, Nat.cast_pred hp]
    ring_nf

end
