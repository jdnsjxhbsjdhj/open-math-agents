import Mathlib

/- Etale cohomology of nodal and cuspidal curves from the normalization exact
   sequence (mo-394605).
   The post considers a curve X over a separably closed field k with a simple
   node x, normalization pi : Xtilde -> X, and the exact sequence of etale
   sheaves 0 -> Z/l^n Z -> pi_*(Z/l^n Z) -> F -> 0 where F is a skyscraper
   sheaf supported at the node with stalk Z/l^n Z and vanishing higher
   cohomology, and asks how to compute the l-adic / etale cohomology of X
   (and mentions the cuspidal case in the title).
   We formalize the exact homological computation from the induced long exact
   sequence
     0 -> H0 -> H0t -> F0 -> H1 -> H1t -> 0
   and exactness of 0 -> Hi -> Hit -> 0 for i >= 2:
   1. (Single node, connected complete curve) If H0 -> H0t is surjective
      (hence bijective), then there is a short exact sequence
        0 -> F0 -> H1 -> H1t -> 0.
      In particular, when F0 is linearly equivalent to R and R is finite,
      Nat.card H1 = Nat.card R * Nat.card H1t; when R is a field,
      finrank H1 = finrank H1t + 1.
   2. (General r nodes and c components) For any finite ring R and finite
      modules in the exact sequence 0 -> H0 -> H0t -> F0 -> H1 -> H1t -> 0,
        Nat.card H0 * Nat.card F0 * Nat.card H1t = Nat.card H0t * Nat.card H1.
      For a field k, the alternating sum satisfies
        finrank H0 - finrank H1 = (finrank H0t - finrank H1t) - finrank F0.
   3. (Higher degrees and cuspidal case) Any exact map 0 -> Hi -> Hit -> 0
      induces an R-linear equivalence Hi ≃ₗ[R] Hit. In the cuspidal case
      F0 = 0, both H0 ≃ₗ[R] H0t and H1 ≃ₗ[R] H1t hold as well.
   Does not construct the etale site or prove Proposition 5.3.7 of Lei Fu
   from scratch. -/
namespace OMA.S_mo_394605

theorem main :
    (∀ {R : Type*} [CommRing R]
      {H0 H0t F0 H1 H1t : Type*}
      [AddCommGroup H0] [Module R H0]
      [AddCommGroup H0t] [Module R H0t]
      [AddCommGroup F0] [Module R F0]
      [AddCommGroup H1] [Module R H1]
      [AddCommGroup H1t] [Module R H1t]
      (i0 : H0 →ₗ[R] H0t) (q0 : H0t →ₗ[R] F0)
      (δ0 : F0 →ₗ[R] H1) (i1 : H1 →ₗ[R] H1t),
      Function.Injective i0 →
      Function.Exact i0 q0 →
      Function.Exact q0 δ0 →
      Function.Exact δ0 i1 →
      Function.Surjective i1 →
      (Function.Surjective i0 →
        Function.Injective δ0 ∧
        Function.Exact δ0 i1 ∧
        Function.Surjective i1 ∧
        (∀ [Finite F0] [Finite H1] [Finite H1t],
          Nat.card H1 = Nat.card F0 * Nat.card H1t)) ∧
      (∀ [Finite H0] [Finite H0t] [Finite F0] [Finite H1] [Finite H1t],
        Nat.card H0 * Nat.card F0 * Nat.card H1t = Nat.card H0t * Nat.card H1) ∧
      (Subsingleton F0 →
        Nonempty (H0 ≃ₗ[R] H0t) ∧ Nonempty (H1 ≃ₗ[R] H1t))) ∧
    (∀ {k : Type*} [Field k]
      {H0 H0t F0 H1 H1t : Type*}
      [AddCommGroup H0] [Module k H0] [FiniteDimensional k H0]
      [AddCommGroup H0t] [Module k H0t] [FiniteDimensional k H0t]
      [AddCommGroup F0] [Module k F0] [FiniteDimensional k F0]
      [AddCommGroup H1] [Module k H1] [FiniteDimensional k H1]
      [AddCommGroup H1t] [Module k H1t] [FiniteDimensional k H1t]
      (i0 : H0 →ₗ[k] H0t) (q0 : H0t →ₗ[k] F0)
      (δ0 : F0 →ₗ[k] H1) (i1 : H1 →ₗ[k] H1t),
      Function.Injective i0 →
      Function.Exact i0 q0 →
      Function.Exact q0 δ0 →
      Function.Exact δ0 i1 →
      Function.Surjective i1 →
      (Module.finrank k H0 : ℤ) - (Module.finrank k H1 : ℤ) =
        ((Module.finrank k H0t : ℤ) - (Module.finrank k H1t : ℤ)) -
          (Module.finrank k F0 : ℤ)) ∧
    (∀ {R : Type*} [CommRing R] {A B : Type*}
      [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
      (f : A →ₗ[R] B),
      Function.Injective f → Function.Surjective f → Nonempty (A ≃ₗ[R] B)) := by
  sorry

end OMA.S_mo_394605
