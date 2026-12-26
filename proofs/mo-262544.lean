import OMAStatements.S_mo_262544

/-!
Source: https://mathoverflow.net/questions/262544
Credit: @Kay0k1

Exactness of the compact-support construction at the middle term of
a natural sequence of equivariant KK groups. The ordered indices model
G-compact supports under inclusion. We use the filtered colimit description
by representatives: equality means agreement on some larger support.
The theorem identifies eventual vanishing with coming from an arbitrary
support, assuming stagewise exactness. It does not construct KK groups
or establish the other equivariant homology axioms.
-/

open OMA.S_mo_262544

theorem OMA.solution : type_of% @OMA.S_mo_262544.main := by
  intro I _ _ X Y Z _ _ _ A B C f g nf ng ex i y
  constructor
  · rintro ⟨j, h, he⟩
    rw [ng] at he
    obtain ⟨x, hx⟩ := (ex j _).mp he
    exact ⟨j, x, j, h, le_rfl, (B.ident j _).trans hx⟩
  · rintro ⟨k, x, j, h, l, he⟩
    refine ⟨j, h, ?_⟩
    rw [ng, ← he, nf]
    exact (ex j _).mpr ⟨_, rfl⟩
