import Mathlib

namespace OMA.S_mo_511359

/-!
# Complex symplectic deformation quantization: inner-automorphism gerbe cocycle and Sp(2n)

Source: https://mathoverflow.net/q/511359 (question body considers gluing local deformation
quantization algebras A_i on an open cover {U_i} of a complex symplectic manifold (X, omega)
via isomorphisms phi_{ij} : A_j -> A_i, noting that the triple-overlap cocycle
phi_{ij} o phi_{jk} o phi_{ki} = id fails up to inner automorphisms).

Formalized here are the exact algebraic gerbe-cocycle and linear-symplectic identities:
(1) exact inner-automorphism obstruction: for any group G (modeling units A^*) and conjugation
    Ad(u)(x) = u * x * u^{-1}, Ad is a group homomorphism G ->* MulAut G, and Ad(u) = 1 iff
    u lies in the center of G (so phi_{ij} o phi_{jk} o phi_{ki} = Ad(u_{ijk}) equals id iff
    u_{ijk} is central!);
(2) exact abelian Cech 2-cocycle coboundary vanishing: for any 2-cochain c : I -> I -> Z into an
    additive abelian group Z, the Cech coboundary
    (dc)(i, j, k) = c(j, k) - c(i, k) + c(i, j) satisfies the exact 3-cocycle identity
    (d(dc))(i, j, k, l) = (dc)(j, k, l) - (dc)(i, k, l) + (dc)(i, j, l) - (dc)(i, j, k) = 0;
(3) exact standard complex symplectic matrix J_{2n} = [[0, I_n], [-I_n, 0]] on C^{2n}:
    skew-symmetry J^T = -J, almost-complex identity J^2 = -I, and for every symplectic matrix
    S (S^T * J * S = J), explicit inverse S^{-1} = -J * S^T * J and (det S)^2 = 1!

Not formalized: Fedosov connections on real symplectic manifolds, algebroid stacks on complex
symplectic manifolds (Kashiwara), or period-map classification of quantizations.

Credit: @yhay81
-/

universe u v

def cδ1 {I : Type u} {Z : Type v} [AddCommGroup Z] (c : I → I → Z) (i j k : I) : Z :=
  c j k - c i k + c i j

def cδ2 {I : Type u} {Z : Type v} [AddCommGroup Z] (u : I → I → I → Z) (i j k l : I) : Z :=
  u j k l - u i k l + u i j l - u i j k

def stdJ (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.fromBlocks 0 (1 : Matrix (Fin n) (Fin n) ℂ) (-(1 : Matrix (Fin n) (Fin n) ℂ)) 0

theorem main : (∀ (G : Type u) [Group G] (u v x : G), (u * v) * x * (u * v)⁻¹ = u * (v * x * v⁻¹) * u⁻¹ ∧ ((∀ y : G, u * y * u⁻¹ = y) ↔ ∀ y : G, u * y = y * u)) ∧ (∀ (I : Type u) (Z : Type v) [AddCommGroup Z] (c : I → I → Z) (i j k l : I), cδ2 (cδ1 c) i j k l = 0) ∧ (∀ (n : ℕ), (stdJ n).transpose = -stdJ n ∧ stdJ n * stdJ n = -1) ∧ (∀ (n : ℕ) (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ), S.transpose * stdJ n * S = stdJ n → (-(stdJ n * S.transpose * stdJ n)) * S = 1 ∧ S * (-(stdJ n * S.transpose * stdJ n)) = 1 ∧ S.det ^ 2 = 1) := by sorry

end OMA.S_mo_511359
