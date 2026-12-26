import OMAReductions.R_mo_404618_R2

-- Reduction mo-404618.R2.H1.R1 of step mo-404618.R2.H1
-- Credit: @jeremymccartycollective-ai

/-!
Split the finite box of H1 by the horizontal separation `x`. H1 is the half
`x ≤ 23`. H2 is the half `23 < x` (so `25 ≤ x ≤ 47`, since `x` is odd).
Every `x` with `0 < x ≤ 47` falls in exactly one half, so together they give the step.
-/

namespace OMA.R_mo_404618_R2_H1_R1

open OMA.S_mo_404618

/-- The lower half of the box: `0 < x ≤ 23`. -/
def H1 : Prop :=
  ∀ x y : ℤ, 0 < x → x ≤ 23 → -44 ≤ y → y ≤ 44 →
    -81 ≤ x-y → x-y ≤ 81 → Odd x.natAbs → Even y.natAbs →
    ∀ T : ℕ, IsLeast {t | 0 < t ∧ Returns 0 (x,y) t} T → ∃ k : ℕ, T=4*(2*k+1)

/-- The upper half of the box: `23 < x ≤ 47`. -/
def H2 : Prop :=
  ∀ x y : ℤ, 23 < x → x ≤ 47 → -44 ≤ y → y ≤ 44 →
    -81 ≤ x-y → x-y ≤ 81 → Odd x.natAbs → Even y.natAbs →
    ∀ T : ℕ, IsLeast {t | 0 < t ∧ Returns 0 (x,y) t} T → ∃ k : ℕ, T=4*(2*k+1)

theorem main : H1 → H2 → OMA.R_mo_404618_R2.H1 := by
  intro h1 h2 x y hx hx47 hy1 hy2 hd1 hd2 ho he T hT
  by_cases hle : x ≤ 23
  · exact h1 x y hx hle hy1 hy2 hd1 hd2 ho he T hT
  · exact h2 x y (by omega) hx47 hy1 hy2 hd1 hd2 ho he T hT

end OMA.R_mo_404618_R2_H1_R1
