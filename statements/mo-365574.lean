import Mathlib

/- Equivariant additive comparison for inverse sequences. Compatible equivariant finite-level isomorphisms induce a bijective additive map on coherent families commuting with the action. Geometric comparison and identification with limits are inputs, and cohomological degrees must match. -/
namespace OMA.S_mo_365574


theorem main : ∀ (G A B : Type) [Group G] [AddCommGroup A] [AddCommGroup B]
    [DistribMulAction G A] [DistribMulAction G B]
    (s : ℕ → A →+ A) (t : ℕ → B →+ B) (e : ℕ → A ≃+ B),
    (∀ n a, t n (e (n+1) a) = e n (s n a)) →
    (∀ n (g : G) a, e n (g • a) = g • e n a) →
    ∃ E : (ℕ → A) ≃+ (ℕ → B),
      (∀ x, (∀ n, s n (x (n+1)) = x n) ↔
        (∀ n, t n (E x (n+1)) = E x n)) ∧
      (∀ (g : G) x, E (g • x) = g • E x) ∧
      (∀ n x, E x n = e n (x n)) := by
  sorry

end OMA.S_mo_365574
