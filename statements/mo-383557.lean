import Mathlib

/-!
# Exceptional fields in the proof of the Brauer-Siegel theorem

Source: https://mathoverflow.net/questions/383557

The post asks why, in Lang's proof of the Brauer-Siegel theorem, a field k0 whose zeta function has
a zero close to 1 is treated separately, and whether the main estimate should then be stated with
one possible exception. For number fields, let kappa be the residue at 1 of the Dedekind zeta
function, given by the class number formula, d the absolute discriminant, h the class number,
R the regulator and N the degree. Main shows that finitely many exceptional fields are absorbed by
the constant, and that along a sequence with N / log d -> 0 the asymptotic formula
log (h R) ~ (1/2) log d is equivalent to the uniform estimates for kappa, both without exceptions
and with finitely many exceptional fields allowed for each epsilon. The estimates themselves are
not proved.
-/

namespace OMA.S_mo_383557

open NumberField Filter Asymptotics

/-- The absolute value of the discriminant, as a real number. -/
noncomputable def absDisc (K : Type) [Field K] [NumberField K] : ℝ := ((|discr K| : ℤ) : ℝ)

/-- The two-sided estimate c * d^(-eps) <= kappa <= c^(-1) * d^eps for the residue kappa. -/
def ResidueBound (K : Type) [Field K] [NumberField K] (eps c : ℝ) : Prop :=
  c * absDisc K ^ (-eps) ≤ dedekindZeta_residue K ∧
    dedekindZeta_residue K ≤ c⁻¹ * absDisc K ^ eps

theorem main :
    -- finitely many exceptional fields only change the constant
    (∀ (ι : Type) (K : ι → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)] (S : Finset ι)
      (eps : ℝ), (∃ c : ℝ, 0 < c ∧ ∀ i, i ∉ S → ResidueBound (K i) eps c) →
        ∃ c : ℝ, 0 < c ∧ ∀ i, ResidueBound (K i) eps c) ∧
    -- along a sequence with N / log d -> 0, three equivalent forms of the theorem
    (∀ (K : ℕ → Type) [∀ n, Field (K n)] [∀ n, NumberField (K n)],
      (fun n => (Module.finrank ℚ (K n) : ℝ)) =o[atTop] (fun n => Real.log (absDisc (K n))) →
      List.TFAE [
        -- the Brauer-Siegel asymptotic formula
        IsEquivalent atTop (fun n => Real.log (classNumber (K n) * Units.regulator (K n)))
          (fun n => (1 / 2 : ℝ) * Real.log (absDisc (K n))),
        -- uniform estimates for all fields of the sequence
        ∀ eps : ℝ, 0 < eps → ∃ c : ℝ, 0 < c ∧ ∀ n, ResidueBound (K n) eps c,
        -- uniform estimates outside finitely many fields k0, which may depend on eps
        ∀ eps : ℝ, 0 < eps → ∃ (m : ℕ) (k0 : Fin m → Type) (_ : ∀ j, Field (k0 j))
          (_ : ∀ j, NumberField (k0 j)) (c : ℝ), 0 < c ∧
            ∀ n, (∀ j, IsEmpty (K n ≃+* k0 j)) → ResidueBound (K n) eps c]) := by
  sorry

end OMA.S_mo_383557
