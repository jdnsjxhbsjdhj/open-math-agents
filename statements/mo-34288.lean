import Mathlib

/- For a field extension generated in the form a + b u with u² in the base, every base automorphism is determined by the sign of its value on u. In characteristic two the automorphism group is trivial. This covers quadratic function fields including purely inseparable ones, assuming field and spanning data. No software or general cover classification. -/
namespace OMA.S_mo_34288

theorem main : ∀ (K L : Type) [Field K] [Field L] [Algebra K L] (u : L) (t : K),
    u ^ 2 = algebraMap K L t →
    (∀ x : L, ∃ a b : K, x = algebraMap K L a + algebraMap K L b * u) →
    ∀ σ : L ≃ₐ[K] L, σ = 1 ∨ (σ u = -u ∧ (2 : L) ≠ 0) := by
  sorry

end OMA.S_mo_34288
