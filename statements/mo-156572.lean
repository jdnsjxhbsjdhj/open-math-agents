import Mathlib

/-!
# Hirzebruch Todd Polynomials, CP^n Normalization, and Â(HP^2) Vanishing

Source: https://mathoverflow.net/q/156572 (question body and comments).

The question recalls Stolz / Kreck-Stolz's construction of connective real
`K`-homology `ko` from spin cobordism by killing `HP^2`-bundle classes, and
asks about the complex analogue (`MU → KU`, Conner-Floyd isomorphism, noted in
the comments).

We formalize the exact characteristic-class polynomial theory governing the
complex orientation (`Td` for `MU → KU`) and the real `HP^2`-obstruction (`Â`
for `MSpin → KO`):
1. The first three Hirzebruch Todd polynomials in Chern classes `(c₁, c₂, c₃)`:
   `td1 c₁ = c₁ / 2`, `td2 c₁ c₂ = (c₁^2 + c₂) / 12`,
   `td3 c₁ c₂ c₃ = c₁ * c₂ / 24`.
2. Exact Whitney-sum multiplicativity up to complex dimension `3`:
   for `(e₁, e₂, e₃)` and `(f₁, f₂, f₃)` with total Chern classes
   `c₁ = e₁ + f₁`, `c₂ = e₂ + e₁ f₁ + f₂`, `c₃ = e₃ + e₂ f₁ + e₁ f₂ + f₃`,
   `td1 c₁ = td1 e₁ + td1 f₁`,
   `td2 c₁ c₂ = td2 e₁ e₂ + td1 e₁ * td1 f₁ + td2 f₁ f₂`, and
   `td3 c₁ c₂ c₃ = td3 e₁ e₂ e₃ + td2 e₁ e₂ * td1 f₁ + td1 e₁ * td2 f₁ f₂ + td3 f₁ f₂ f₃`.
3. Normalization on complex projective spaces `CP^1, CP^2, CP^3`
   (using `c(CP^n) = (1 + h)^{n+1}`): `td1 2 = 1`, `td2 3 3 = 1`, and
   `td3 4 6 4 = 1`.
4. Exact vanishing of the `Â`-genus on `HP^2` (`p₁ = 2u, p₂ = 7u²`):
   `ahat2 p₁ p₂ = (7 * p₁^2 - 4 * p₂) / 5760` satisfies `ahat2 2 7 = 0`
   (while its signature `L_2(2, 7) = (7 * 7 - 2^2) / 45 = 1`, matching the
   Kreck-Stolz killing of `HP^2` fibers!).

Not stated: spectrum-level Conner-Floyd isomorphism `MU_*(X) ⊗_{MU_*} KU_* ≅ KU_*(X)`
and Hopkins-Hovey's theorem `MSpin^c_*(X) ⊗_{MSpin^c_*} KU_* ≅ KU_*(X)`.

Credit: @yhay81
-/

namespace OMA.S_mo_156572

/-- First Todd polynomial `Td₁(c₁) = c₁ / 2`. -/
def td1 (c1 : ℚ) : ℚ := c1 / 2

/-- Second Todd polynomial `Td₂(c₁, c₂) = (c₁^2 + c₂) / 12`. -/
def td2 (c1 c2 : ℚ) : ℚ := (c1 ^ 2 + c2) / 12

/-- Third Todd polynomial `Td₃(c₁, c₂, c₃) = c₁ c₂ / 24`. -/
def td3 (c1 c2 _c3 : ℚ) : ℚ := c1 * c2 / 24

/-- Second `Â`-polynomial `Â₂(p₁, p₂) = (7 p₁^2 - 4 p₂) / 5760`. -/
def ahat2 (p1 p2 : ℚ) : ℚ := (7 * p1 ^ 2 - 4 * p2) / 5760

/-- Second Hirzebruch `L`-polynomial `L₂(p₁, p₂) = (7 p₂ - p₁^2) / 45`. -/
def l2 (p1 p2 : ℚ) : ℚ := (7 * p2 - p1 ^ 2) / 45

theorem main : (∀ e1 e2 e3 f1 f2 f3 : ℚ, td1 (e1 + f1) = td1 e1 + td1 f1 ∧ td2 (e1 + f1) (e2 + e1 * f1 + f2) = td2 e1 e2 + td1 e1 * td1 f1 + td2 f1 f2 ∧ td3 (e1 + f1) (e2 + e1 * f1 + f2) (e3 + e2 * f1 + e1 * f2 + f3) = td3 e1 e2 e3 + td2 e1 e2 * td1 f1 + td1 e1 * td2 f1 f2 + td3 f1 f2 f3) ∧ (td1 2 = 1 ∧ td2 3 3 = 1 ∧ td3 4 6 4 = 1) ∧ (ahat2 2 7 = 0 ∧ l2 2 7 = 1) ∧ (∀ c1 : ℚ, td1 c1 = 1 ↔ c1 = 2) := by sorry

end OMA.S_mo_156572
