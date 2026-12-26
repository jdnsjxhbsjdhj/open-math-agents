import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecificLimits.Basic

/-!
Source: https://mathoverflow.net/questions/69276
Credit: @Kay0k1

Local spectral-cut explanation of the determinant correction. Use the line
dual det source times det target and squared metrics in the fixed unit frame.
Along a real parameter t the small complex is one arrow multiplication by
t^m, m positive. Away from zero the canonical determinant section has
coordinate t^m and cohomological norm one; at zero both kernel and cokernel
have unit bases. Thus the induced squared frame metric is raw below.
The positive small spectrum of D*D contributes t^(2m) off zero and the
empty product at zero. The remaining regularized determinant is represented
by an arbitrary smooth positive factor b.

We prove discontinuity of the uncorrected metric, smoothness of the
corrected one and uniqueness of the correcting exponent among all natural
powers of the small determinant. This is the local jumping block, not
construction of the spectral cut or zeta continuation for the whole family.
-/

namespace OMA.S_mo_69276

noncomputable def small (m : ℕ) (t : ℝ) := if t = 0 then 1 else (t ^ m) ^ 2
noncomputable def raw (m : ℕ) (t : ℝ) := if t = 0 then 1 else ((t ^ m) ^ 2)⁻¹
noncomputable def metric (m k : ℕ) (b : ℝ → ℝ) (t : ℝ) :=
  raw m t * small m t ^ k * b t

theorem main :
    ∀ m : ℕ, 0 < m → ¬ ContinuousAt (raw m) 0 ∧
      ∀ b : ℝ → ℝ, ContDiff ℝ ⊤ b → (∀ t, 0 < b t) →
        metric m 1 b = b ∧ ContDiff ℝ ⊤ (metric m 1 b) ∧
        ∀ k, ContinuousAt (metric m k b) 0 ↔ k = 1 := by
  sorry

end OMA.S_mo_69276
