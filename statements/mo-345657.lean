import Mathlib

/-!
# The Galois side of the generalized Tate conjecture over finitely generated fields

Source: https://mathoverflow.net/questions/345657

Over a finite field the generalized Tate conjecture says that the r-th step of the coniveau filtration on
the l-adic cohomology of X is the largest Galois-stable subspace on which the eigenvalues of the geometric
Frobenius are divisible by q^r. The question asks for the formulation over an arbitrary finitely generated
field K.

The formulation: spread out over a finitely generated subring R of K with fraction field K, and replace the
one Frobenius by the geometric Frobenius elements at all closed points of Spec R. A stable subspace W is
effective of level r if, for some model R, at every closed point with residue field of size q every
eigenvalue of every geometric Frobenius on W is q^r times an algebraic integer. The conjecture for X, i, r
then reads: the r-th coniveau step of V = H^i(X_Ks, Q_l) is the largest effective subspace of level r.

Main proves that this right-hand side is well defined and has the properties one needs, for every
finite-dimensional l-adic representation V of the absolute Galois group of K, l different from char K:
a largest effective subrepresentation N r exists; N is decreasing in r, as the coniveau filtration is; N r
contains every Tate class of V(r), that is every vector on which an open subgroup acts by the (-r)-th power
of the cyclotomic character; and if K is finite, being effective is exactly the divisibility condition on
the single geometric Frobenius of K.

Etale cohomology and the coniveau filtration are not in Mathlib, so the conjecture itself is not stated.
-/

namespace OMA.S_mo_345657

/-- The absolute Galois group of `K`. -/
abbrev GalK (K : Type) [Field K] : Type := Gal(SeparableClosure K/K)

/-- `K` is finitely generated as a field. -/
def IsFinitelyGeneratedField (K : Type) [Field K] : Prop :=
  ∃ s : Finset K, Subfield.closure (s : Set K) = ⊤

/-- A model of `K`: a finitely generated subring whose field of fractions is `K`. -/
def IsModel {K : Type} [Field K] (R : Subring K) : Prop :=
  (∃ s : Finset K, Subring.closure (s : Set K) = R) ∧
    ∀ x : K, ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ x = a / b

/-- The integral closure of `R` in the separable closure of `K`. Its maximal ideals are the geometric
points over the closed points of `Spec R`. -/
noncomputable abbrev IntCl {K : Type} [Field K] (R : Subring K) : Subalgebra R (SeparableClosure K) :=
  integralClosure R (SeparableClosure K)

/-- The size of the residue field of `R` at the closed point below `Q`. -/
noncomputable def resCard {K : Type} [Field K] (R : Subring K) (Q : Ideal (IntCl R)) : ℕ :=
  Nat.card (R ⧸ Q.comap (algebraMap R (IntCl R)))

/-- `g` is a geometric Frobenius element at `Q`: its inverse induces `x ↦ x ^ q` modulo `Q`, where `q` is the
size of the residue field of `R` below `Q`. -/
def IsGeomFrob {K : Type} [Field K] (R : Subring K) (Q : Ideal (IntCl R)) (g : GalK K) : Prop :=
  ∀ x : IntCl R, ∃ y ∈ Q, (y : SeparableClosure K) = g⁻¹ (x : SeparableClosure K) - (x : SeparableClosure K) ^ resCard R Q

/-- Every eigenvalue of `f`, in an algebraic closure of `ℚ_ℓ`, is `c` times an algebraic integer. -/
def EigenvaluesDivisible {ℓ : ℕ} [Fact ℓ.Prime] {W : Type} [AddCommGroup W] [Module ℚ_[ℓ] W]
    (f : Module.End ℚ_[ℓ] W) (c : ℕ) : Prop :=
  ∀ α : AlgebraicClosure ℚ_[ℓ], Polynomial.aeval α (minpoly ℚ_[ℓ] f) = 0 →
    IsIntegral ℤ (α / (c : AlgebraicClosure ℚ_[ℓ]))

/-- The subrepresentation `W` is effective of level `r`: over some model of `K`, at every closed point, the
eigenvalues of geometric Frobenius on `W` are divisible by the `r`-th power of the size of the residue field. -/
def IsEffective {K : Type} [Field K] {ℓ : ℕ} [Fact ℓ.Prime] {V : Type} [AddCommGroup V]
    [Module ℚ_[ℓ] V] (ρ : Representation ℚ_[ℓ] (GalK K) V) (r : ℕ) (W : Subrepresentation ρ) : Prop :=
  ∃ R : Subring K, IsModel R ∧ ∀ Q : Ideal (IntCl R), Q.IsMaximal → ∀ g : GalK K, IsGeomFrob R Q g →
    EigenvaluesDivisible (W.toRepresentation g) (resCard R Q ^ r)

/-- `v` is a Tate class of the twist `V(r)`: some open subgroup of the Galois group acts on `v` by the
`(-r)`-th power of the `ℓ`-adic cyclotomic character. -/
def IsTateClass {K : Type} [Field K] {ℓ : ℕ} [Fact ℓ.Prime] {V : Type} [AddCommGroup V]
    [Module ℚ_[ℓ] V] (ρ : Representation ℚ_[ℓ] (GalK K) V) (r : ℕ) (v : V) : Prop :=
  ∃ U : Subgroup (GalK K), IsOpen (U : Set (GalK K)) ∧ ∀ g ∈ U,
    (((cyclotomicCharacter (SeparableClosure K) ℓ g.toRingEquiv : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) : ℚ_[ℓ]) ^ r • ρ g v = v

theorem main :
    ∀ (K : Type) [Field K], IsFinitelyGeneratedField K →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : K) ≠ 0 →
    ∀ (V : Type) [AddCommGroup V] [Module ℚ_[ℓ] V] [FiniteDimensional ℚ_[ℓ] V]
      (ρ : Representation ℚ_[ℓ] (GalK K) V),
    (∃ N : ℕ → Subrepresentation ρ,
      (∀ r, IsGreatest {W | IsEffective ρ r W} (N r)) ∧ Antitone N ∧
      ∀ r v, IsTateClass ρ r v → v ∈ N r) ∧
    (Finite K → ∀ F : GalK K, (∀ x : SeparableClosure K, F⁻¹ x = x ^ Nat.card K) →
      ∀ (r : ℕ) (W : Subrepresentation ρ),
        IsEffective ρ r W ↔ EigenvaluesDivisible (W.toRepresentation F) (Nat.card K ^ r)) := by
  sorry

end OMA.S_mo_345657
