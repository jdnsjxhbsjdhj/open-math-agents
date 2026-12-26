import Mathlib

/- Rosenlicht description of duality for curve germs that may be non-reduced. The field K of Laurent
series is the generic field of a Noether normalization, A is any commutative K-algebra (the generic
total ring, nilpotents allowed), O is an order over the power series ring, and meromorphic differentials
are K-linear forms on A. The residue condition cuts out exactly the power series valued forms, the residue
pairing is nondegenerate, and for a lattice order the double annihilator is the order itself. -/
namespace OMA.S_mo_15133

variable (k : Type) [Field k]

/-- Residue of f dx: the coefficient of x to the power -1. -/
def res (f : LaurentSeries k) : k := HahnSeries.coeff f (-1)

/-- A Laurent series is regular when it has no polar part. -/
def Regular (f : LaurentSeries k) : Prop := ∀ n : ℤ, n < 0 → HahnSeries.coeff f n = 0

theorem main :
    ∀ (A : Type) [CommRing A] [Algebra (LaurentSeries k) A] (O : Set A),
      (∀ (r : LaurentSeries k), Regular k r → ∀ f ∈ O, r • f ∈ O) →
      (∀ η : A →ₗ[LaurentSeries k] LaurentSeries k,
          (∀ f ∈ O, res k (η f) = 0) ↔ (∀ f ∈ O, Regular k (η f))) ∧
      (∀ f : A, f ≠ 0 → ∃ η : A →ₗ[LaurentSeries k] LaurentSeries k, res k (η f) ≠ 0) ∧
      (∀ (ι : Type) [Fintype ι] (b : Module.Basis ι (LaurentSeries k) A),
          (∀ f : A, f ∈ O ↔ ∀ i, Regular k (b.repr f i)) →
          ∀ f : A,
            (∀ η : A →ₗ[LaurentSeries k] LaurentSeries k,
              (∀ g ∈ O, res k (η g) = 0) → res k (η f) = 0) ↔ f ∈ O) := by
  sorry

end OMA.S_mo_15133
