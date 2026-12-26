import Mathlib

/-!
# Surface Riemann-Roch, Noether Formula, Blow-Up Invariance, and Plurigenera

Source: https://mathoverflow.net/q/110570 (question body).

The question recalls that on a smooth complex surface `X` of general type,
for `m > 1` and `η ∈ Pic^0(X)`, Kawamata-Viehweg vanishing gives
`h^0(m K_X + η) = χ(m K_X)` independent of `η`, and asks whether this holds in
dimension `> 2` when the Albanese map is generically finite.

We formalize the exact surface Riemann-Roch, numerical-triviality invariance,
Noether-formula blow-up invariance, and plurigenus-polynomial theorems:
1. Surface Riemann-Roch `surfChi chiO DD DK = chiO + (DD - DK) / 2` (in `ℚ`,
   where `DD = D^2` and `DK = D · K_X`):
   - Invariance under twisting by any numerically trivial class `η ∈ Pic^0(X)`
     (where `(D + η)^2 = D^2` and `(D + η) · K_X = D · K_X`).
   - Exact plurigenus polynomial: for every integer `m : ℤ`,
     `χ(m K_X) = χ(O_X) + m * (m - 1) * K_X^2 / 2`, which evaluates to `χ(O_X)`
     at `m = 0` and `m = 1`, and is strictly increasing for `m ≥ 1` whenever
     `K_X^2 > 0` (surfaces of general type!).
   - Serre duality symmetry: `χ(K_X - D) = χ(D)`.
2. Noether's formula and blow-up invariance: `12 * χ(O_X) = K_X^2 + c₂(X)`.
   Blowing up a point replaces `(K^2, c₂) ↦ (K^2 - 1, c₂ + 1)`, preserving
   `K^2 + c₂` (hence `χ(O_X)`!) and after `r` blow-ups giving `(K^2 - r, c₂ + r)`.
3. Castelnuevo / parity consequence: for every surface with `K_X^2, D^2, D · K_X ∈ ℤ`,
   if `χ(D) ∈ ℤ` then `2 ∣ (D^2 - D · K_X)` (the Wu/adjunction parity law).

Not stated: higher-dimensional minimal models, Kawamata-Viehweg vanishing,
Albanese maps, and paracanonical systems on varieties of dimension `> 2`.

Credit: @yhay81
-/

namespace OMA.S_mo_110570

/-- Surface Riemann-Roch formula `χ(D) = χ(O_X) + (D^2 - D · K_X) / 2` over `ℚ`. -/
def surfChi (chiO DD DK : ℚ) : ℚ :=
  chiO + (DD - DK) / 2

theorem main : (∀ (chiO K2 : ℚ) (m : ℤ), surfChi chiO ((m : ℚ) ^ 2 * K2) ((m : ℚ) * K2) = chiO + (m : ℚ) * ((m : ℚ) - 1) * K2 / 2) ∧ (∀ (chiO K2 : ℚ), surfChi chiO 0 0 = chiO ∧ surfChi chiO K2 K2 = chiO ∧ (0 < K2 → ∀ m₁ m₂ : ℤ, 1 ≤ m₁ → m₁ < m₂ → surfChi chiO ((m₁ : ℚ) ^ 2 * K2) ((m₁ : ℚ) * K2) < surfChi chiO ((m₂ : ℚ) ^ 2 * K2) ((m₂ : ℚ) * K2))) ∧ (∀ (chiO DD DK K2 : ℚ), surfChi chiO (K2 - 2 * DK + DD) (K2 - DK) = surfChi chiO DD DK) ∧ (∀ (K2 c2 r : ℤ), (K2 - r) + (c2 + r) = K2 + c2 ∧ (∀ chiO : ℤ, 12 * chiO = K2 + c2 → 12 * chiO = (K2 - r) + (c2 + r))) ∧ (∀ (chiO DD DK : ℤ), (∃ c : ℤ, (c : ℚ) = surfChi (chiO : ℚ) (DD : ℚ) (DK : ℚ)) → (2 : ℤ) ∣ (DD - DK)) := by sorry

end OMA.S_mo_110570
