import Mathlib

/-!
# Chains and inverse limits of towers: the case of discrete spaces

Source: https://mathoverflow.net/questions/392315

The post asks whether chains with coefficients in a field send the homotopy limit of a tower of spaces to the homotopy limit
of coalgebras, and recalls that on homology the limit has to be taken in coalgebras and not in vector spaces. This file
settles the analogous statement for a tower of discrete spaces, that is a tower of sets
  ... → S 2 → S 1 → S 0.
The chains of a set S are the coalgebra `S →₀ k` with basis S, in which each basis vector s is group-like, that is the
comultiplication sends s to s ⊗ s and the counit sends s to 1. The homotopy limit of the tower is the set `Lim p` of threads.

`main` states, for every field k and every tower of sets with maps p n : S (n+1) → S n:
1. the coalgebra of `Lim p`, with the maps induced by the projections, is the limit of the coalgebras of the S n in the
   category of all coalgebras over k;
2. the linear map from the chains of `Lim p` to the limit of the chains of the S n in vector spaces is injective;
3. an element (x n) of the limit in vector spaces comes from a chain of `Lim p` if and only if the sizes of the supports of
   the x n are bounded;
4. the map of part 2 is not surjective in general.
-/

namespace OMA.S_mo_392315

universe u v

/-- The inverse limit of a tower of sets. -/
def Lim {S : ℕ → Type u} (p : ∀ n, S (n + 1) → S n) : Type u := {s : ∀ n, S n // ∀ n, p n (s (n + 1)) = s n}

/-- The projection of the inverse limit to the `n`-th set. -/
def Lim.pr {S : ℕ → Type u} {p : ∀ n, S (n + 1) → S n} (n : ℕ) (s : Lim p) : S n := s.1 n

theorem main :
    (∀ (k : Type v) [Field k] (S : ℕ → Type u) (p : ∀ n, S (n + 1) → S n),
      -- 1. the limit in coalgebras
      ((∀ n, ∃ q : (Lim p →₀ k) →ₗc[k] (S n →₀ k), ∀ y, q y = Finsupp.mapDomain (Lim.pr n) y) ∧
        ∀ (C : Type v) [AddCommGroup C] [Module k C] [Coalgebra k C] (f : ∀ n, C →ₗc[k] (S n →₀ k)),
          (∀ n c, Finsupp.mapDomain (p n) (f (n + 1) c) = f n c) →
          ∃! g : C →ₗc[k] (Lim p →₀ k), ∀ n c, Finsupp.mapDomain (Lim.pr n) (g c) = f n c) ∧
      -- 2. the comparison with the limit in vector spaces is injective
      (∀ y y' : Lim p →₀ k, (∀ n, Finsupp.mapDomain (Lim.pr n) y = Finsupp.mapDomain (Lim.pr n) y') → y = y') ∧
      -- 3. its image
      (∀ x : ∀ n, S n →₀ k, (∀ n, Finsupp.mapDomain (p n) (x (n + 1)) = x n) →
        ((∃ y : Lim p →₀ k, ∀ n, Finsupp.mapDomain (Lim.pr n) y = x n) ↔ ∃ m : ℕ, ∀ n, (x n).support.card ≤ m))) ∧
    -- 4. it is not surjective in general
    (∀ (k : Type v) [Field k], ∃ (S : ℕ → Type) (p : ∀ n, S (n + 1) → S n) (x : ∀ n, S n →₀ k),
      (∀ n, Finsupp.mapDomain (p n) (x (n + 1)) = x n) ∧
        ¬ ∃ y : Lim p →₀ k, ∀ n, Finsupp.mapDomain (Lim.pr n) y = x n) := by
  sorry

end OMA.S_mo_392315
