import Mathlib

/- Criterion on a finite family of product cycles modulo rational equivalence. Dual intersection tests factoring through realization force injectivity on their span, even without generation of the full Chow group. Existence of dual tests for all cycles remains open here. -/
namespace OMA.S_mo_384345

theorem main :
    ∀ (ι A H : Type) [Fintype ι] [DecidableEq ι]
      [AddCommGroup A] [Module ℚ A] [AddCommGroup H] [Module ℚ H]
      (cl : A →ₗ[ℚ] H) (z : ι → A) (test : ι → H →ₗ[ℚ] ℚ),
      (∀ i j, test i (cl (z j)) = if i = j then 1 else 0) →
      ∀ a b : ι → ℚ, cl (∑ i, a i • z i) = cl (∑ i, b i • z i) →
      a = b ∧ (∑ i, a i • z i) = ∑ i, b i • z i := by
  sorry

end OMA.S_mo_384345
