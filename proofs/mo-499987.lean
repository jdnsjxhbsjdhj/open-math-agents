import OMAStatements.S_mo_499987
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_499987

theorem blowB_apply {L : Type} [AddCommGroup L] (B : L →+ L →+ ℤ) (x y : L × ℤ) :
    blowB B x y = B x.1 y.1 - x.2 * y.2 := rfl

theorem part1 {L : Type} [AddCommGroup L] (B : L →+ L →+ ℤ) (K : L) (z : ℤ) (n : ℕ)
    (D : Fin n → L) (S : Finset (Fin n)) :
    chiRen (blowB B) (K, 1) z 2 0 0 (blowD D S) = chiRen B K z 2 0 0 D := by
  have h : ∀ i : Fin n, (-(((blowB B (blowD D S i.castSucc) (blowD D S i.castSucc) : ℤ) : ℚ)
      + ((blowB B (K, 1) (blowD D S i.castSucc) : ℤ) : ℚ)) / 2)
      = (-((B (D i) (D i) : ℚ) + B K (D i)) / 2) := by
    intro i
    simp only [blowB_apply, blowD, Fin.snoc_castSucc]
    split_ifs <;> push_cast <;> ring
  unfold chiRen
  rw [Fin.sum_univ_castSucc, Finset.sum_congr rfl (fun i _ => h i)]
  simp only [blowB_apply, blowD, Fin.snoc_last, map_zero]
  push_cast
  ring

end OMA_Helpers

open OMA.S_mo_499987 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_499987.main := by
  refine ⟨?_, ?_⟩
  · intro L _ B _ K z n D S _
    refine ⟨part1 B K z n D S, ?_⟩
    simp [Fin.sum_univ_castSucc, blowD, Prod.fst_sum]
  · intro a b c h
    have h1 := h ℤ 0 (fun _ _ => rfl) 0 0 2 (fun _ => 0) {0} (Or.inl rfl)
    have h2 := h ℤ 0 (fun _ _ => rfl) 0 0 2 (fun _ => 0) {0, 1} (Or.inr rfl)
    simp [chiRen, blowB_apply, blowD, Fin.sum_univ_succ, Fin.snoc] at h1 h2
    have e1 : (b : ℚ) = 0 := by linarith
    have e2 : (a : ℚ) + c = 2 := by linarith
    exact ⟨by exact_mod_cast e1, by exact_mod_cast e2⟩
