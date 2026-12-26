import Mathlib

/-!
# On standard form of corners of a II₁ factor

Source: https://mathoverflow.net/questions/338185
Author: user136400 (2019-08-12)

Let `(M, τ)` be a `II₁` factor equipped with its faithful normal tracial state `τ`, acting on
`H = L²(M, τ)` in standard form. Given a nonzero orthogonal projection `P ∈ M` and a nonzero
orthogonal projection `Q ∈ M'`, are the von Neumann algebras `P M P` acting on `P L²(M, τ)` and
`Q M` acting on `Q L²(M, τ)` in standard form?

We formalize concrete von Neumann algebras using Mathlib's `VonNeumannAlgebra H`, Haagerup's
definition of standard form `(N, K, J, 𝒫)` (antiunitary involution `J` with `J N J = N'`,
`J c J = c*` on the center `N ∩ N'`, and self-dual cone `𝒫` pointwise fixed by `J` and invariant
under `a J a J` for `a ∈ N`), type `II₁` factors equipped with a faithful ultraweakly continuous
tracial state `τ` in their GNS standard representation `H ≅ L²(M, τ)`, and the corner and reduced
von Neumann algebras `P M P` on `P(H)` and `Q M` on `Q(H)` for nonzero self-adjoint projections
`P ∈ M` and `Q ∈ M'`.
-/

namespace OMA.S_mo_338185

/-- A von Neumann algebra `M` on `H` is a factor if its center `M ∩ M'` consists solely of scalar
multiples of the identity operator. -/
def IsFactor {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) : Prop :=
  ∀ c : H →L[ℂ] H, c ∈ M → c ∈ M.commutant → ∃ z : ℂ, c = z • (1 : H →L[ℂ] H)

/-- A nonzero orthogonal projection `p ∈ M` is minimal in `M` if every orthogonal projection
`q ∈ M` with range contained in that of `p` (i.e. `q * p = q`) is either `0` or `p`. -/
def IsMinimalProjection {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) (p : H →L[ℂ] H) : Prop :=
  p ∈ M ∧ IsStarProjection p ∧ p ≠ 0 ∧
    ∀ q : H →L[ℂ] H, q ∈ M → IsStarProjection q → q * p = q → q = 0 ∨ q = p

/-- `τ : M → ℂ` is a faithful normal (ultraweakly continuous) tracial state on `M`. -/
def IsFaithfulNormalTracialState {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) (τ : M → ℂ) : Prop :=
  (∀ a b : M, τ (a + b) = τ a + τ b) ∧
  (∀ (z : ℂ) (a : M) (ha : z • (a : H →L[ℂ] H) ∈ M), τ ⟨z • (a : H →L[ℂ] H), ha⟩ = z * τ a) ∧
  τ 1 = 1 ∧
  (∀ a : M, 0 ≤ (τ (star a * a)).re ∧ (τ (star a * a)).im = 0) ∧
  (∀ a : M, τ (star a * a) = 0 → a = 0) ∧
  (∀ a b : M, τ (a * b) = τ (b * a)) ∧
  (∃ ξ η : ℕ → H, Summable (fun n => ‖ξ n‖ ^ 2) ∧ Summable (fun n => ‖η n‖ ^ 2) ∧
    ∀ a : M, τ a = ∑' n, inner ℂ (ξ n) ((a : H →L[ℂ] H) (η n)))

/-- `(M, τ)` is a type `II₁` factor: a factor on a nontrivial Hilbert space with no minimal
projections and equipped with a faithful normal tracial state `τ`. -/
def IsTypeII1Factor {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (τ : M → ℂ) : Prop :=
  Nontrivial H ∧
  IsFactor M ∧
  (¬ ∃ p : H →L[ℂ] H, IsMinimalProjection M p) ∧
  IsFaithfulNormalTracialState M τ

/-- A von Neumann algebra `N` on a complex Hilbert space `K` is in Haagerup standard form if there
exist a conjugate-linear isometric involution `J : K ≃ₗᵢ⋆[ℂ] K` and a self-dual cone `cone ⊆ K`
such that `J N J = N'`, `J c J = c*` for all `c ∈ N ∩ N'`, `J ξ = ξ` for all `ξ ∈ cone`, and
`a J a J (cone) ⊆ cone` for all `a ∈ N`. -/
def IsInStandardForm {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (N : VonNeumannAlgebra K) : Prop :=
  ∃ (J : K ≃ₗᵢ⋆[ℂ] K) (cone : Set K),
    (∀ ξ : K, J (J ξ) = ξ) ∧
    (cone = {η : K | ∀ ξ ∈ cone, 0 ≤ (inner ℂ ξ η).re ∧ (inner ℂ ξ η).im = 0}) ∧
    (∀ a : K →L[ℂ] K, a ∈ N.commutant ↔ ∃ b ∈ N, ∀ ξ : K, a ξ = J (b (J ξ))) ∧
    (∀ c : K →L[ℂ] K, c ∈ N → c ∈ N.commutant → ∀ ξ : K, J (c (J ξ)) = star c ξ) ∧
    (∀ ξ ∈ cone, J ξ = ξ) ∧
    (∀ a ∈ N, ∀ ξ ∈ cone, a (J (a (J ξ))) ∈ cone)

/-- `M` acts on `H = L²(M, τ)` in standard form via the GNS cyclic tracial vector `Ω`. -/
def IsStandardL2Representation {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) (τ : M → ℂ) : Prop :=
  IsInStandardForm M ∧
    ∃ Ω : H, (∀ a : M, τ a = inner ℂ Ω ((a : H →L[ℂ] H) Ω)) ∧
      DenseRange (fun a : M => (a : H →L[ℂ] H) Ω)

/-- The Hilbert subspace `P(H) = P L²(M, τ)` given by the range of an orthogonal projection `P`. -/
def projSubspace {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P : H →L[ℂ] H) : Submodule ℂ H :=
  LinearMap.range P.toLinearMap

/-- `b` is the operator induced on `P(H)` by restricting `a : H →L[ℂ] H`. -/
def RestrictsTo {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P a : H →L[ℂ] H) (b : projSubspace P →L[ℂ] projSubspace P) : Prop :=
  ∀ ξ : projSubspace P, (b ξ : H) = a (ξ : H)

/-- `N` is the corner von Neumann algebra `P M P` acting on `P(H)`. -/
def IsCornerVN {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (P : H →L[ℂ] H) [CompleteSpace (projSubspace P)]
    (N : VonNeumannAlgebra (projSubspace P)) : Prop :=
  ∀ b : projSubspace P →L[ℂ] projSubspace P,
    b ∈ N ↔ ∃ a ∈ M, RestrictsTo P (P * a * P) b

/-- `N` is the reduced von Neumann algebra `Q M` acting on `Q(H)` for a projection `Q ∈ M'`. -/
def IsReducedVN {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (Q : H →L[ℂ] H) [CompleteSpace (projSubspace Q)]
    (N : VonNeumannAlgebra (projSubspace Q)) : Prop :=
  ∀ b : projSubspace Q →L[ℂ] projSubspace Q,
    b ∈ N ↔ ∃ a ∈ M, RestrictsTo Q (Q * a) b

theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (M : VonNeumannAlgebra H) (τ : M → ℂ),
      IsTypeII1Factor M τ →
      IsStandardL2Representation M τ →
      (∀ (P : H →L[ℂ] H) [CompleteSpace (projSubspace P)]
        (N : VonNeumannAlgebra (projSubspace P)),
        P ∈ M → IsStarProjection P → P ≠ 0 → IsCornerVN M P N →
        IsInStandardForm N) ∧
      (∀ (Q : H →L[ℂ] H) [CompleteSpace (projSubspace Q)]
        (N : VonNeumannAlgebra (projSubspace Q)),
        Q ∈ M.commutant → IsStarProjection Q → Q ≠ 0 → IsReducedVN M Q N →
        IsInStandardForm N) := by
  sorry

end OMA.S_mo_338185
