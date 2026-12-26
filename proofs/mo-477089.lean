import OMAStatements.S_mo_477089
import Mathlib

open OMA.S_mo_477089

private def color (n : ℕ) : (ℤ × ℤ) →+ ZMod n :=
  (Int.castAddHom _).coprod (2 • Int.castAddHom _)

private lemma tile (n : ℕ) (s : Finset (ℤ × ℤ))
    (h : ∀ r : ZMod n, ∃! p : ↥s, color n p = r) :
    ∃ L : AddSubgroup (ℤ × ℤ), ∀ z : ℤ × ℤ, ∃! q : (ℤ × ℤ) × (ℤ × ℤ),
      q.1 ∈ L ∧ q.2 ∈ s ∧ q.1 + q.2 = z := by
  refine ⟨(color n).ker, fun z => ?_⟩
  obtain ⟨p, hp, hu⟩ := h (color n z)
  refine ⟨(z - p, p), ⟨by simp [hp], p.2, sub_add_cancel ..⟩, ?_⟩
  rintro ⟨a, b⟩ ⟨ha, hb, rfl⟩
  cases hu ⟨b, hb⟩ (by simpa using ha)
  simp

theorem OMA.solution : type_of% @OMA.S_mo_477089.main := by
  refine ⟨tile 5 _ ?_, tile 7 _ ?_⟩ <;> unfold ExistsUnique <;> decide +kernel
