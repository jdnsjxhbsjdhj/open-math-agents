import Mathlib

/-!
# Sullivan's Galois symmetry versus the profinite unit symmetry, for the multiplicative group

Source: https://mathoverflow.net/questions/378153

Sullivan proposes to replace a variety by the inverse system of its finite covers and expects the
Galois symmetry of varieties over Qbar to match the Zhat-star symmetry of the topological side.
This file treats the simplest variety where both sides can be written down completely: the
multiplicative group G_m over Qbar, whose complex points have the homotopy type of the circle.
Its connected finite etale covers are z -> z^n, and the points of the inverse limit over the base
point 1 that generate it are the compatible systems of primitive roots of unity (RootSystem):
zeta n primitive of order n with zeta (m n) ^ m = zeta n (the algebraic solenoid / Tate module).
ProfUnit is Zhat-star, written as compatible systems of residues u n prime to n, acting by
rearranging the covers: act u zeta n = zeta n ^ (u n).

main proves:
1. ProfUnit acts on RootSystem K for every field K, and the action is simply transitive
   (a torsor; two units act equally iff they agree modulo every n).
2. Every field automorphism sigma of K acts on all root systems at once through one profinite
   unit (the cyclotomic character): sigma o zeta = act u zeta.
3. For K = Qbar root systems exist, and the Galois image is dense in Zhat-star: for every
   profinite unit u and level N there is sigma in Gal(Qbar/Q) agreeing with u on all levels n
   dividing N (a ring automorphism of Qbar is automatically Q-linear, so these are the elements
   of Gal(Qbar/Q)).
So for G_m the Galois symmetry of the inverse system of finite covers is exactly the Zhat-star
rearrangement symmetry, with dense image.
-/

namespace OMA.S_mo_378153

/-- Compatible systems of primitive roots of unity: generators of the inverse limit of the finite
covers z -> z^n of the multiplicative group over the base point 1. -/
def RootSystem (K : Type) [Field K] : Set (ℕ+ → K) :=
  {ζ | (∀ n : ℕ+, IsPrimitiveRoot (ζ n) n) ∧ ∀ m n : ℕ+, ζ (m * n) ^ (m : ℕ) = ζ n}

/-- Profinite units Zhat-star, as compatible systems of residues prime to the level. -/
def ProfUnit : Set (ℕ+ → ℕ) :=
  {u | (∀ n : ℕ+, Nat.Coprime (u n) n) ∧ ∀ m n : ℕ+, u (m * n) ≡ u n [MOD n]}

/-- A profinite unit acts on a compatible system by rearranging the covers. -/
def act {K : Type} [Field K] (u : ℕ+ → ℕ) (ζ : ℕ+ → K) : ℕ+ → K :=
  fun n => ζ n ^ u n

theorem main :
    (∀ (K : Type) [Field K], ∀ u ∈ ProfUnit, ∀ ζ ∈ RootSystem K, act u ζ ∈ RootSystem K) ∧
    (∀ (K : Type) [Field K], ∀ ζ ∈ RootSystem K, ∀ ξ ∈ RootSystem K,
      ∃ u ∈ ProfUnit, ξ = act u ζ) ∧
    (∀ (K : Type) [Field K], ∀ ζ ∈ RootSystem K, ∀ u ∈ ProfUnit, ∀ v ∈ ProfUnit,
      act u ζ = act v ζ ↔ ∀ n : ℕ+, u n ≡ v n [MOD n]) ∧
    (∀ (K : Type) [Field K] (σ : K ≃+* K), ∃ u ∈ ProfUnit,
      ∀ ζ ∈ RootSystem K, (fun n => σ (ζ n)) = act u ζ) ∧
    (RootSystem (AlgebraicClosure ℚ)).Nonempty ∧
    (∀ ζ ∈ RootSystem (AlgebraicClosure ℚ), ∀ u ∈ ProfUnit, ∀ N : ℕ+,
      ∃ σ : AlgebraicClosure ℚ ≃+* AlgebraicClosure ℚ,
        ∀ m n : ℕ+, m * n = N → σ (ζ n) = ζ n ^ u n) := by
  sorry

end OMA.S_mo_378153
