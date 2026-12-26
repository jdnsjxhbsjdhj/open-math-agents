import OMAStatements.S_mo_208527

/-!
# Natural-Number `natAbs` Discriminant Reduction and Positivity for Scholz's Conjecture (mo-208527)

For every number field `K`, `NumberField.discr K ≠ 0`, so `0 < (NumberField.discr K).natAbs`, and
`(NumberField.discr K).natAbs < (NumberField.discr L).natAbs` implies `|NumberField.discr K| < |NumberField.discr L|`.
-/

namespace OMA.R_mo_208527_R1

/-- Strict positivity of `(NumberField.discr K).natAbs` and transfer of `<` from `natAbs` to `|·|`. -/
def H1 : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L],
    0 < (NumberField.discr K).natAbs ∧
    ((NumberField.discr K).natAbs < (NumberField.discr L).natAbs →
      |NumberField.discr K| < |NumberField.discr L|)

/-- Scholz's minimal discriminant comparison `D_400 < D_397` formulated on `natAbs`. -/
def H2 : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K), Module.finrank ℚ K = 400 ∧
    ∀ (L : Type) [Field L] [NumberField L], Module.finrank ℚ L = 397 →
      (NumberField.discr K).natAbs < (NumberField.discr L).natAbs

theorem main : H1 → H2 → type_of% @OMA.S_mo_208527.main := by
  rintro h1 ⟨K, fK, nfK, hdegK, hlt⟩
  let _ : Field K := fK
  let _ : NumberField K := nfK
  exact ⟨K, fK, nfK, hdegK, fun L _ _ hdegL => (h1 K L).2 (hlt L hdegL)⟩

end OMA.R_mo_208527_R1
