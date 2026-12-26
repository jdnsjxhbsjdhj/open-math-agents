import Mathlib

/-!
# Leading terms of Ramanujan type series for 1/pi at n = 190, 253 and 58

Source: https://mathoverflow.net/questions/280175

The post finds by PSLQ closed forms for the constant term G_0 of a Ramanujan type series for 1/pi
attached to the idoneal numbers n = 190 and n = 253 (class number 4), and reports that they agree
with 1/pi to about 10^(-19). Since G_0 is the term m = 0 of the series, the difference between
1/pi and G_0 is the rest of the series. main certifies the two closed forms against 1/pi with
two sided bounds: 1/pi - G_0 lies between 5.28 * 10^(-17) and 5.29 * 10^(-17) for n = 190,
and G_0 - 1/pi lies between 7.5 * 10^(-20) and 8 * 10^(-20) for n = 253. The same is done for
the classical case n = 58 of Ramanujan, where G_0 = 2 sqrt 2 * 1103 / 9801 and the difference
lies between 7.74 * 10^(-9) and 7.75 * 10^(-9).
-/

namespace OMA.S_mo_280175

/-- The constant term found in the post for n = 190. -/
noncomputable def G190 : ℝ := (1877581 - 869892 * Real.sqrt 2) / (466578 * Real.sqrt 19)

/-- The constant term found in the post for n = 253. -/
noncomputable def G253 : ℝ := (-37515813 + 11937508 * Real.sqrt 11) / 6523272

/-- The constant term of the series of Ramanujan for n = 58. -/
noncomputable def G58 : ℝ := 2 * Real.sqrt 2 * 1103 / 9801

theorem main :
    (528 / 10 ^ 19 < 1 / Real.pi - G190 ∧ 1 / Real.pi - G190 < 529 / 10 ^ 19) ∧
    (75 / 10 ^ 21 < G253 - 1 / Real.pi ∧ G253 - 1 / Real.pi < 80 / 10 ^ 21) ∧
    (774 / 10 ^ 11 < 1 / Real.pi - G58 ∧ 1 / Real.pi - G58 < 775 / 10 ^ 11) := by
  sorry

end OMA.S_mo_280175
