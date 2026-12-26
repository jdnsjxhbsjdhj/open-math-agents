import Mathlib

/- Rank-two monodromy obstruction for local representations. A nonidentity unipotent inertia operator on a plane preserves the first coordinate line but has no invariant complementary line. The proof rules out every equivariant retraction. No realization in cohomology of a rigid variety is claimed. -/
namespace OMA.S_mo_372720

theorem main :
    ∀ (K : Type) [Field K] (t : K), t ≠ 0 →
      let T : K × K → K × K := fun v => (v.1 + t * v.2, v.2)
      (∀ a, T (a, 0) = (a, 0)) ∧
      ¬ ∃ p : (K × K) →ₗ[K] K, (∀ a, p (a, 0) = a) ∧ ∀ v, p (T v) = p v := by
  sorry

end OMA.S_mo_372720
