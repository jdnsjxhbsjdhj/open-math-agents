import Mathlib

/-!
# Hypercohomology obstruction for a two-term logarithmic de Rham complex

Source: https://mathoverflow.net/questions/191564
Credit: @Kay0k1

In a logarithmic reformulation of the Eichler-Shimura isomorphism, one forms the two-term
complex K = [A -> B] (with A = Sym^k H_dR and B = Sym^k H_dR tensor Omega^1_{X,log},
differential nabla). Applying the stupid (bete) filtration yields a five-term exact sequence
  H^0(A) --f0--> H^0(B) --i--> H1 --p--> H^1(A) --f1--> H^1(B),
rather than a naive short exact sequence 0 -> H^0(B) -> H1 -> H^1(A) -> 0.

We prove for any exact sequence of linear maps over a field k
  A0 --f0--> B0 --i--> H1 --p--> A1 --f1--> B1:
1. Induced short exact sequence: i descends to an injective k-linear map
   coker(f0) ->ₗ[k] H1, p corestricts to a surjective k-linear map H1 ->ₗ[k] ker(f1),
   and range(i) = ker(p), giving the exact sequence
   0 -> coker(f0) -> H1 -> ker(f1) -> 0.
2. Exactness criterion for the naive sequence: i is injective and p is surjective
   if and only if f0 = 0 and f1 = 0.
3. Finite-dimensional rank-deficit formula: when B0 and A1 are finite-dimensional over k,
   finrank_k H1 + finrank_k (range f0) + finrank_k (range f1) = finrank_k B0 + finrank_k A1.
   In particular, if f0 != 0 or f1 != 0, then finrank_k H1 < finrank_k B0 + finrank_k A1.

Scope: exact homological-algebra obstruction separating the true hypercohomology sequence of a
two-term complex from the naive short exact sequence. Does not construct the modular curve X,
the log-smooth compactification E_bar -> X, or the Gauss-Manin connection nabla, nor compute
the specific Hodge filtration quotients giving Eichler-Shimura.
-/

namespace OMA.S_mo_191564

theorem main :
    ∀ (k : Type) [Field k]
      (A0 B0 H1 A1 B1 : Type)
      [AddCommGroup A0] [Module k A0]
      [AddCommGroup B0] [Module k B0]
      [AddCommGroup H1] [Module k H1]
      [AddCommGroup A1] [Module k A1]
      [AddCommGroup B1] [Module k B1]
      (f0 : A0 →ₗ[k] B0) (i : B0 →ₗ[k] H1)
      (p : H1 →ₗ[k] A1) (f1 : A1 →ₗ[k] B1),
      Function.Exact f0 i →
      Function.Exact i p →
      Function.Exact p f1 →
      -- (1) Exact sequence 0 -> coker(f0) -> H1 -> ker(f1) -> 0
      (∃ (i_bar : (B0 ⧸ LinearMap.range f0) →ₗ[k] H1)
         (p_bar : H1 →ₗ[k] LinearMap.ker f1),
        Function.Injective i_bar ∧
        Function.Surjective p_bar ∧
        (∀ x : H1, x ∈ LinearMap.range i_bar ↔ p_bar x = 0)) ∧
      -- (2) Naive sequence 0 -> B0 -> H1 -> A1 -> 0 is exact iff f0 = 0 and f1 = 0
      ((Function.Injective i ∧ Function.Surjective p) ↔ (f0 = 0 ∧ f1 = 0)) ∧
      -- (3) Exact finite-dimensional dimension deficit formula
      (Module.Finite k B0 → Module.Finite k A1 →
        Module.finrank k H1 + Module.finrank k (LinearMap.range f0) +
          Module.finrank k (LinearMap.range f1) =
        Module.finrank k B0 + Module.finrank k A1 ∧
        ((f0 ≠ 0 ∨ f1 ≠ 0) →
          Module.finrank k H1 < Module.finrank k B0 + Module.finrank k A1)) := by
  sorry

end OMA.S_mo_191564
