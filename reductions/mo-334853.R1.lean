import OMAStatements.S_mo_334853

/-!
# Explicit Finite `Fin n`-Basis Reduction of Cardinal Mordell–Weil Rank in mo-334853

For any `ℚ`-vector space `V : Type` and `n : ℕ`, existence of a linearly independent spanning family
`v : Fin n → V` implies `Module.rank ℚ V = (n : Cardinal)`, reducing `mo-334853` from cardinal rank
equality to concrete `Fin n`-basis existence on `ℚ ⊗[ℤ] E.toAffine.Point`.
-/

namespace OMA.R_mo_334853_R1

open scoped TensorProduct

/-- Any `Fin n`-indexed linearly independent spanning family in `V : Type` yields `Module.rank ℚ V = n`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module ℚ V] (v : Fin n → V),
    LinearIndependent ℚ v → ⊤ ≤ Submodule.span ℚ (Set.range v) →
    Module.rank ℚ V = (n : Cardinal)

/-- Existence of a number field and elliptic curve with an explicit `Fin n`-basis of `ℚ ⊗[ℤ] E(K)`. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n →
    ∃ (K : Type) (fieldK : Field K),
      letI : Field K := fieldK
      letI : DecidableEq K := Classical.decEq K
      NumberField K ∧
        ∃ E : WeierstrassCurve K, E.IsElliptic ∧
          ∃ v : Fin n → (ℚ ⊗[ℤ] E.toAffine.Point),
            LinearIndependent ℚ v ∧ ⊤ ≤ Submodule.span ℚ (Set.range v)

theorem main : H1 → H2 → type_of% @OMA.S_mo_334853.main := by
  intro h1 h2 n hn
  obtain ⟨K, fieldK, hnf, E, hell, v, hli, hspan⟩ := h2 n hn
  letI : Field K := fieldK
  letI : DecidableEq K := Classical.decEq K
  exact ⟨K, fieldK, hnf, E, hell, h1 n (ℚ ⊗[ℤ] E.toAffine.Point) v hli hspan⟩

end OMA.R_mo_334853_R1
