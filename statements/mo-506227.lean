import Mathlib

/- Algebraic reduction via additive Jordan–Chevalley decomposition referenced in MathOverflow
506227 (reducing affine Springer fiber questions for a general regular-semisimple element γ
to the topologically nilpotent case via γ = γ_s + γ_n).
For any field K and K-algebra A (in particular End_K(V) or Matrix n n K), if γ = γ_s + γ_n
with γ_s = p(γ) and γ_n = q(γ) for polynomials p, q ∈ K[X] (commuting parts, e.g. from the
Jordan–Chevalley or topological Jordan decomposition):
(1) centralizer(γ) = centralizer(γ_s) ∩ centralizer(γ_n), so the centralizer of γ is the
    centralizer of γ_n inside centralizer(γ_s).
(2) Conjugation by any unit g ∈ Aˣ preserves the decomposition: g⁻¹ γ g = g⁻¹ γ_s g + g⁻¹ γ_n g,
    preserves nilpotency of the nilpotent part, and preserves commutativity.
(3) Lattice-stabilizer reduction: for any R-submodule (lattice) Λ ≤ V and endomorphisms
    γ = γ_s + γ_n with γ_s(Λ) ⊆ Λ, we have γ(Λ) ⊆ Λ ↔ γ_n(Λ) ⊆ Λ.
Caveat: formalizes the algebraic Jordan-decomposition centralizer and lattice-stabilizer
reduction, not the loop-group/affine-Grassmannian geometry or equidimensionality theorem of
Kazhdan–Lusztig. -/
namespace OMA.S_mo_506227

theorem main :
    (∀ (K A : Type) [Field K] [Ring A] [Algebra K A]
        (γ γ_s γ_n : A) (p q : Polynomial K),
      γ = γ_s + γ_n →
      γ_s = Polynomial.aeval γ p →
      γ_n = Polynomial.aeval γ q →
      (∀ x : A, Commute x γ ↔ Commute x γ_s ∧ Commute x γ_n) ∧
      (∀ g : Aˣ,
        (↑g⁻¹ * γ * ↑g : A) = ↑g⁻¹ * γ_s * ↑g + ↑g⁻¹ * γ_n * ↑g ∧
        (IsNilpotent γ_n → IsNilpotent (↑g⁻¹ * γ_n * ↑g : A)) ∧
        (Commute γ_s γ_n → Commute (↑g⁻¹ * γ_s * ↑g : A) (↑g⁻¹ * γ_n * ↑g : A)))) ∧
    (∀ (R V : Type) [CommRing R] [AddCommGroup V] [Module R V]
        (Λ : Submodule R V) (γ_s γ_n : Module.End R V),
      (∀ v ∈ Λ, γ_s v ∈ Λ) →
      ((∀ v ∈ Λ, (γ_s + γ_n) v ∈ Λ) ↔ (∀ v ∈ Λ, γ_n v ∈ Λ))) := by
  sorry

end OMA.S_mo_506227
