import OMAStatements.S_mo_326794
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_326794.main := by
  intro p hp K _ _ ⟨f, hf⟩
  have hp_gt : 1 < p := hp.out.one_lt
  have hsub : ∀ x : K, x ^ p = 1 → x = 1 := by
    intro x hx
    have h1 : (x - 1) ^ p = 0 := by
      rw [sub_pow_char, hx, one_pow, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h1)
  have : Unique {x : K // x ^ p = 1} :=
    { default := ⟨1, one_pow p⟩
      uniq := fun ⟨x, hx⟩ => Subtype.ext (hsub x hx) }
  have hcard := Fintype.card_le_of_injective f hf
  simp [Fintype.card_prod] at hcard
  nlinarith
