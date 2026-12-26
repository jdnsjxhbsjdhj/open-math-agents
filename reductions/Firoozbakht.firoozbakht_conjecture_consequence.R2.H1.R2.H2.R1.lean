import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2
import Mathlib

-- Reduction Firoozbakht.firoozbakht_conjecture_consequence.R2.H1.R2.H2.R1
-- Credit: @bigdegenenergy

/-!
Splits `OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2.H2`
(`∀ t ∈ [10000000, exp 20], t - 7 * t / (Real.log t) ^ 3 ≤ Chebyshev.psi t`)
via `Chebyshev.theta_le_psi` into four balanced finite verification intervals covering
`[10000000, 159383552]`, `[159383552, 285212672]`, `[285212672, 390070272]`, and
`[390070272, Real.exp 20]`, passing certified lower bounds on `Chebyshev.theta` across
the three internal split points.
-/

namespace OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H2_R1

open Real

/-- Verified lower bound on `Chebyshev.theta` on `[10000000, 159383552]` and certified value at `159383552`. -/
def H1 : Prop :=
  (159359349412495251 : ℝ) / 1000000000 ≤ Chebyshev.theta 159383552 ∧
  ∀ t : ℝ, 10000000 ≤ t → t ≤ 159383552 →
    t - 7 * t / (Real.log t) ^ 3 ≤ Chebyshev.theta t

/-- Verified lower bound on `Chebyshev.theta` on `[159383552, 285212672]` from the left endpoint bound. -/
def H2 : Prop :=
  (159359349412495251 : ℝ) / 1000000000 ≤ Chebyshev.theta 159383552 →
  (285181170103017769 : ℝ) / 1000000000 ≤ Chebyshev.theta 285212672 ∧
  ∀ t : ℝ, 159383552 ≤ t → t ≤ 285212672 →
    t - 7 * t / (Real.log t) ^ 3 ≤ Chebyshev.theta t

/-- Verified lower bound on `Chebyshev.theta` on `[285212672, 390070272]` from the left endpoint bound. -/
def H3 : Prop :=
  (285181170103017769 : ℝ) / 1000000000 ≤ Chebyshev.theta 285212672 →
  (390041968988771238 : ℝ) / 1000000000 ≤ Chebyshev.theta 390070272 ∧
  ∀ t : ℝ, 285212672 ≤ t → t ≤ 390070272 →
    t - 7 * t / (Real.log t) ^ 3 ≤ Chebyshev.theta t

/-- Verified lower bound on `Chebyshev.theta` on `[390070272, Real.exp 20]` from the left endpoint bound. -/
def H4 : Prop :=
  (390041968988771238 : ℝ) / 1000000000 ≤ Chebyshev.theta 390070272 →
  ∀ t : ℝ, 390070272 ≤ t → t ≤ Real.exp 20 →
    t - 7 * t / (Real.log t) ^ 3 ≤ Chebyshev.theta t

theorem main : H1 → H2 → H3 → H4 → OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2.H2 := by
  intro h1 h2 h3 h4 t htlo hthi
  have htheta_le : t - 7 * t / (Real.log t) ^ 3 ≤ Chebyshev.theta t := by
    rcases le_total t 159383552 with hle1 | hge1
    · exact h1.2 t htlo hle1
    · have h2' := h2 h1.1
      rcases le_total t 285212672 with hle2 | hge2
      · exact h2'.2 t hge1 hle2
      · have h3' := h3 h2'.1
        rcases le_total t 390070272 with hle3 | hge3
        · exact h3'.2 t hge2 hle3
        · exact h4 h3'.1 t hge3 hthi
  exact htheta_le.trans (Chebyshev.theta_le_psi t)

end OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H2_R1
