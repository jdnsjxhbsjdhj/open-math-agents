import Mathlib

/-!
# Multiplicity-one factorization of global invariant multilinear functionals

Source: https://mathoverflow.net/questions/478262
Credit: @Kay0k1

In Waldspurger's formula for a cuspidal automorphic representation pi of GL_2(A_F) and a quadratic
extension E/F, the global period integral
  I(f_1, f_2) = int_{A_F^x E^x \ A_E^x} <pi(h) f_1, f_2> dh
and the product of global toric periods P(f_1) P_tilde(f_2) are both E_A^x-invariant bilinear
forms on pi × pi_tilde. By local multiplicity one (Saito-Tunnell: dim Hom_{E_v^x}(pi_v, C) <= 1),
factorization into a global scalar times a product of local invariant forms holds formally without
the Shimizu lift; determining the ratio of global scalars L(pi_E, 1/2) / L(pi, Ad, 1) is the
additional arithmetic layer of Waldspurger's formula.

We prove:
1. Local uniqueness of invariant functionals: if a nonzero invariant linear functional phi_i
   spans the G_i-invariant dual space of V_i (multiplicity one), every G_i-invariant functional
   is a unique scalar multiple of phi_i.
2. Global multilinear factorization theorem: for any field K, any natural number n, any families
   of groups G_i acting K-linearly on vector spaces V_i, and nonzero G_i-invariant functionals
   phi_i : V_i ->ₗ[K] K satisfying local multiplicity one, EVERY (prod_i G_i)-invariant multilinear
   map Phi : MultilinearMap K V K factors uniquely as
     Phi v = c * prod_i (phi_i (v i))
   for a unique scalar c : K.
3. Bilinear specialization (Waldspurger-type ratio): if both I and P are (prod_i G_i)-invariant
   multilinear maps and P is nonzero, there exists a unique global proportionality constant lam : K
   such that I v = lam * P v for all v (factorization separates cleanly from evaluation of lam).

Scope: exact uniqueness and global factorization theorem for arbitrary finite products of local
representations satisfying multiplicity one. Does not construct adelic GL_2(A_F), Peterson inner
products, the Shimizu lift, or central L-values L(pi_E, 1/2) / L(pi, Ad, 1).
-/

namespace OMA.S_mo_478262

theorem main :
    -- (1) Global factorization of invariant multilinear functionals under local multiplicity one
    (∀ (K : Type) [Field K] (n : ℕ)
      (G : Fin n → Type) (V : Fin n → Type)
      [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
      (ρ : ∀ i, G i → V i →ₗ[K] V i)
      (φ : ∀ i, V i →ₗ[K] K),
      (∀ i, φ i ≠ 0) →
      (∀ i, ∀ ψ : V i →ₗ[K] K, (∀ g v, ψ (ρ i g v) = ψ v) → ∃ c : K, ψ = c • φ i) →
      (∀ Φ : MultilinearMap K V K,
        (∀ i (g : G i) (v : ∀ j, V j), Φ (Function.update v i (ρ i g (v i))) = Φ v) →
        ∃! c : K, ∀ v : ∀ i, V i, Φ v = c * ∏ i : Fin n, φ i (v i))) ∧
    -- (2) Unique global proportionality constant between any two invariant functionals (P != 0)
    (∀ (K : Type) [Field K] (n : ℕ)
      (G : Fin n → Type) (V : Fin n → Type)
      [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
      (ρ : ∀ i, G i → V i →ₗ[K] V i)
      (φ : ∀ i, V i →ₗ[K] K),
      (∀ i, φ i ≠ 0) →
      (∀ i, ∀ ψ : V i →ₗ[K] K, (∀ g v, ψ (ρ i g v) = ψ v) → ∃ c : K, ψ = c • φ i) →
      (∀ I P : MultilinearMap K V K,
        (∀ i (g : G i) (v : ∀ j, V j), I (Function.update v i (ρ i g (v i))) = I v) →
        (∀ i (g : G i) (v : ∀ j, V j), P (Function.update v i (ρ i g (v i))) = P v) →
        P ≠ 0 →
        ∃! lam : K, ∀ v : ∀ i, V i, I v = lam * P v)) := by
  sorry

end OMA.S_mo_478262
