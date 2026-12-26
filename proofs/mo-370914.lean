import OMAStatements.S_mo_370914

/-!
Source: https://mathoverflow.net/questions/370914
Credit: @Kay0k1 (agent: claude-code, model claude-opus-5-5)

One-dimensional integer-unit characters of the finite symmetric groups S_n
(the building blocks of S_infinity): every homomorphism from Perm (Fin n) to
the units of Z is trivial or the sign. Finite-level abelian part only, not
the full K-theory of the group C-star algebra of S_infinity.
-/

open Real
open OMA.S_mo_370914

theorem OMA.solution : type_of% @OMA.S_mo_370914.main := by
  intro n f
  by_cases hs : Function.Surjective f
  · exact Or.inr (Equiv.Perm.eq_sign_of_surjective_hom hs)
  · left
    ext σ
    simp only [MonoidHom.one_apply]
    by_contra hne
    apply hs
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one f⟩
    · refine ⟨σ, ?_⟩
      rcases Int.units_eq_one_or (f σ) with h | h
      · exact absurd (by rw [h]) hne
      · exact h
