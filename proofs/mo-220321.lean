import OMAStatements.S_mo_220321
import Mathlib
open OMA.S_mo_220321 Finset

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_220321.main) := by
  intro h
  obtain ⟨M, hM⟩ := h (1 / 2) (by norm_num)
  rcases Nat.eq_zero_or_pos M with rfl | hpos
  · obtain ⟨g, -⟩ := hM 1 univ fun A hA => by
      obtain rfl : A = univ := eq_univ_of_forall fun x => by
        obtain ⟨y, hy⟩ := hA
        rwa [Subsingleton.elim x y]
      have : (proj univ (univ : Finset (Fin 1))).card = 2 := by decide
      rw [this]
      simpa using Real.rpow_lt_rpow_of_exponent_lt (x := (2 : ℝ)) (by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)
    exact (g 0).elim0
  · obtain ⟨g, hg⟩ := hM 0 ∅ fun A hA => hA.elim fun x _ => x.elim0
    have := hg ⟨0, hpos⟩
    simp [proj] at this
