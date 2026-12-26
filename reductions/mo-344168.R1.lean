import OMAStatements.S_mo_344168

/-!
# Identity and Off-Diagonal Transvection Generator Discharge for Suslin Homotopy (mo-344168)

Unconditionally over every commutative ring `A` and rank `n`, `1 ∈ elementary A n` and every
off-diagonal transvection `γ` lies in `elementary A n`, reducing `mo-344168` strictly to matrices
`γ ≠ 1` outside the single-transvection generator locus.
-/

namespace OMA.R_mo_344168_R1

open OMA.S_mo_344168

/-- Membership in `elementary A n` of `1` and of all off-diagonal transvections. -/
def H1 : Prop :=
  ∀ (A : Type) [CommRing A] (n : ℕ),
    (1 : InvertibleMatrices A n) ∈ elementary A n ∧
    ∀ γ : InvertibleMatrices A n,
      (∃ i j : Fin n, i ≠ j ∧ ∃ r : A, (γ : Matrix (Fin n) (Fin n) A) = Matrix.transvection i j r) →
      γ ∈ elementary A n

/-- Suslin polynomial homotopy question restricted to `γ ≠ 1` and non-transvection matrices. -/
def H2 : Prop :=
  ∀ (A : Type) [CommRing A] [IsRegularRing A] (n : ℕ), 3 ≤ n →
    ∀ γ : InvertibleMatrices A n, γ ≠ 1 →
      ¬ (∃ i j : Fin n, i ≠ j ∧ ∃ r : A, (γ : Matrix (Fin n) (Fin n) A) = Matrix.transvection i j r) →
      (∃ α : InvertibleMatrices (Polynomial A) n,
        Matrix.GeneralLinearGroup.map (Polynomial.evalRingHom (0 : A)) α = γ ∧
        Matrix.GeneralLinearGroup.map (Polynomial.evalRingHom (1 : A)) α = 1) →
      γ ∈ elementary A n

theorem main : H1 → H2 → type_of% @OMA.S_mo_344168.main := by
  intro h1 h2 A _ _ n hn γ hhom
  by_cases h1eq : γ = 1
  · subst h1eq
    exact (h1 A n).1
  · by_cases htr : ∃ i j : Fin n, i ≠ j ∧ ∃ r : A, (γ : Matrix (Fin n) (Fin n) A) = Matrix.transvection i j r
    · exact (h1 A n).2 γ htr
    · exact h2 A n hn γ h1eq htr hhom

end OMA.R_mo_344168_R1
