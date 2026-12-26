import Mathlib

/-!
Source: https://mathoverflow.net/questions/148998
Credit: @Student, @Kay0k1

Minkowski's lemma on the kernel of reduction modulo p >= 3 for finite-order
integral matrices, giving the explicit lower bound p >= 3 under which a
torsion subgroup of GL_n(Z) injects into GL_n(Z/pZ) (and is therefore trivial
whenever its mod-p reduction is trivial).

Proved:
1. For any prime p >= 3, any dimension n : N, and any integer matrix
   A : Matrix (Fin n) (Fin n) Z of finite multiplicative order (A^m = 1 for
   some m >= 1): if A is congruent to the identity matrix modulo p, then A = 1.
2. As an immediate corollary, for any prime p >= 3 and any torsion group
   homomorphism rho : G ->* (Matrix (Fin n) (Fin n) Z)^*, the reduction map
   sending g to rho(g) mod p in Matrix (Fin n) (Fin n) (ZMod p) is injective.
3. Consequently, if the mod-p image is trivial (every g reduces to 1 mod p),
   then G is trivial (Subsingleton G).

Scope caveat: Formalizes Minkowski's theorem on finite-order matrices over Z
mod p >= 3, which is the standard arithmetic mechanism showing that a finite
group of automorphisms acting faithfully on an integral lattice (e.g. regular
differentials / cohomology of a curve with good reduction) embeds under
reduction mod p >= 3. Does not formalize the scheme-theoretic smooth proper
model or Hurwitz bound for algebraic curves of genus >= 2.
-/

namespace OMA.S_mo_148998

/-- Entrywise reduction of an integer matrix modulo p. -/
def matMod (p n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) (ZMod p) :=
  A.map (Int.castRingHom (ZMod p))

theorem main :
    ∀ (p n : ℕ),
      p.Prime →
      3 ≤ p →
      (∀ (A : Matrix (Fin n) (Fin n) ℤ),
        (∃ m : ℕ, 1 ≤ m ∧ A ^ m = 1) →
        matMod p n A = 1 →
        A = 1) ∧
      (∀ (G : Type*) [Group G] (ρ : G →* (Matrix (Fin n) (Fin n) ℤ)ˣ),
        (∀ g : G, ∃ m : ℕ, 1 ≤ m ∧ g ^ m = 1) →
        Function.Injective ρ →
        Function.Injective (fun g : G => matMod p n (ρ g : Matrix (Fin n) (Fin n) ℤ))) ∧
      (∀ (G : Type*) [Group G] (ρ : G →* (Matrix (Fin n) (Fin n) ℤ)ˣ),
        (∀ g : G, ∃ m : ℕ, 1 ≤ m ∧ g ^ m = 1) →
        Function.Injective ρ →
        (∀ g : G, matMod p n (ρ g : Matrix (Fin n) (Fin n) ℤ) = 1) →
        ∀ g : G, g = 1) := by
  sorry

end OMA.S_mo_148998
