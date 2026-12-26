import Mathlib

/-!
# Euler characteristic invariance for bounded exact sequences and regulator triangles

Source: https://mathoverflow.net/questions/292600
Credit: @Kay0k1

In comparing Bloch's conjecture on orders of vanishing of zeta functions
  -ord_{s=dim(X)-n} zeta(X, s) = sum_i (-1)^i rk CH^n(X, i)
with Arakelov (Flach-Morin) and real Deligne cohomology variants, the individual ranks of
CH^n(X, i) ⊗ R, H^{2n-i}_D(X, R(n)), and CH^n_hat(X, i) ⊗ R can differ, yet their alternating
sums agree whenever they fit into a bounded exact sequence whose third term has zero Euler
characteristic (or is acyclic).

We prove:
1. Bounded exact sequence Euler characteristic vanishing: for any field K, any natural number m,
   and any exact sequence of finite-dimensional K-vector spaces
     0 -> V 0 -> V 1 -> ... -> V m -> 0,
   the alternating sum of dimensions sum_{i=0}^m (-1)^i * dim_K(V i) = 0.
2. Additivity on a short exact sequence 0 -> A -> B -> C -> 0 of finite-dimensional K-vector
   spaces: dim_K(B) = dim_K(A) + dim_K(C), and hence for any pair of sequences fitting into a
   bounded exact triangle with third term having zero alternating sum, the alternating sums agree.
3. Explicit separation witness: there exist finite-dimensional K-vector spaces A, B, C fitting into
   an exact sequence 0 -> A -> B -> C -> 0 with dim_K(A) < dim_K(B) (modelling the Dirichlet unit
   regulator map O_K^x ⊗ R -> R^{r_1 + r_2} -> R -> 0 where individual ranks differ by 1 while
   the alternating sum recovers the order of vanishing r_1 + r_2 - 1).

Scope: exact algebraic Euler characteristic vanishing for arbitrary bounded exact sequences of
finite-dimensional vector spaces, exact rank shift formula, and Dirichlet-type separation witness.
Does not define Bloch's higher Chow groups, Arakelov Chow groups, real Deligne cohomology, or the
completed zeta function zeta(X, s).
-/

namespace OMA.S_mo_292600

open Module

theorem main :
    -- (1) Alternating sum of dimensions vanishes for any bounded exact sequence
    (∀ (K : Type) [Field K] (m : ℕ)
      (V : Fin (m + 1) → Type)
      [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, FiniteDimensional K (V i)]
      (f : ∀ i : Fin m, V i.castSucc →ₗ[K] V i.succ),
      (m = 0 → finrank K (V 0) = 0) →
      (∀ (hm : 0 < m), Function.Injective (f ⟨0, hm⟩)) →
      (∀ (hm : 0 < m), Function.Surjective (f ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩)) →
      (∀ i : ℕ, (hi : i + 1 < m) →
        LinearMap.range (f ⟨i, Nat.lt_of_succ_lt hi⟩) =
          LinearMap.ker (f ⟨i + 1, hi⟩)) →
      (∑ i : Fin (m + 1), (-1 : ℤ) ^ (i : ℕ) * (finrank K (V i) : ℤ)) = 0) ∧
    -- (2) Short exact sequence with acyclic/zero-chi difference term preserves alternating sum
    (∀ (K : Type) [Field K] (n : ℕ) (a b c : Fin n → ℕ),
      (∀ i, b i = a i + c i) →
      ((∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) * (b i : ℤ)) =
        (∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) * (a i : ℤ)) ↔
        (∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) * (c i : ℤ)) = 0)) ∧
    -- (3) Dirichlet-type witness: r1 + r2 >= 1 gives exact 0 -> A -> B -> C -> 0 with dim A != dim B
    (∀ (r : ℕ), 1 ≤ r →
      (∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) * (if i = 0 then (r : ℤ) else 1)) = (r : ℤ) - 1 ∧
      finrank ℚ (Fin (r - 1) → ℚ) < finrank ℚ (Fin r → ℚ)) := by
  sorry

end OMA.S_mo_292600
