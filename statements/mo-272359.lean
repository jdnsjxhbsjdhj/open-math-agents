import Mathlib

/-!
# Isometric Circles and Balls of Möbius Transformations in `SL₂(ℂ)`

Source: https://mathoverflow.net/questions/272359 (question body defining
iso-classical Schottky groups via isometric balls of `g_i` and `g_i⁻¹`).

For complex numbers `a, b, c, d : ℂ` with `a * d - b * c = 1` and `c ≠ 0`,
define `g z := (a * z + b) / (c * z + d)` and the inverse transformation
`ginv w := (d * w - b) / (-c * w + a)`:
1. Key product identity: for every `z : ℂ` with `c * z + d ≠ 0`,
   `(-c * g z + a) * (c * z + d) = 1` and `ginv (g z) = z`.
2. Isometric circle bijection: `‖c * z + d‖ = 1 ↔ ‖-c * g z + a‖ = 1` (with
   center `-d / c`, radius `1 / ‖c‖` for `g`, and center `a / c`, radius `1 / ‖c‖`
   for `g⁻¹`).
3. Exterior-to-interior mapping: `1 < ‖c * z + d‖ ↔ ‖-c * g z + a‖ < 1` (so
   `g` maps the exterior of the closed isometric ball of `g` onto the open
   isometric ball of `g⁻¹`, matching the iso-classical Schottky condition!).

What is not formalized: uniformization of compact Riemann surfaces by Schottky
groups or Hou's claim for classical Schottky groups.

Credit: @yhay81
-/

namespace OMA.S_mo_272359

theorem main : ∀ (a b c d : ℂ), a * d - b * c = 1 → c ≠ 0 → let g := fun z : ℂ ↦ (a * z + b) / (c * z + d); let ginv := fun w : ℂ ↦ (d * w - b) / (-c * w + a); ∀ z : ℂ, c * z + d ≠ 0 → ((-c * g z + a) * (c * z + d) = 1) ∧ ginv (g z) = z ∧ (‖c * z + d‖ = 1 ↔ ‖-c * g z + a‖ = 1) ∧ (1 < ‖c * z + d‖ ↔ ‖-c * g z + a‖ < 1) ∧ (‖c * z + d‖ = ‖c‖ * ‖z - (-d / c)‖) ∧ (‖-c * g z + a‖ = ‖c‖ * ‖g z - a / c‖) := by sorry

end OMA.S_mo_272359
