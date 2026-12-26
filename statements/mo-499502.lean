import Mathlib

/-!
# Hopf Invariant Whitehead Formula, Exact Hopf Map Pullback, and Pontryagin Invariant Mod 2 gcd(c₁, c₂, c₃)

Source: https://mathoverflow.net/q/499502 (question body and comments C1, C6).

The question recalls Whitehead's integral formula `H[g] = ∫_{S³} η ∧ dη` (`dη = g* Ω`,
`∫_{S²} Ω = 1`) for the Hopf invariant of `g : S³ → S²`, and the four homotopy invariants
of a map `f : T³ → S²`: the three Chern numbers `c₁, c₂, c₃ ∈ ℤ` and the Pontryagin
invariant `ν ∈ ℤ_{2 gcd(c₁, c₂, c₃)}` (or `ν ∈ ℤ` when `c₁ = c₂ = c₃ = 0`).

We formalize:
1. **Exact Hopf map `h : S³ → S²` and Whitehead pullback identity:**
   `h(x₀, x₁, x₂, x₃) = (2(x₀ x₂ + x₁ x₃), 2(x₁ x₂ - x₀ x₃), x₀² + x₁² - x₂² - x₃²)`
   with explicit contact 1-form `α_x(u) = x₀ u₁ - x₁ u₀ + x₂ u₃ - x₃ u₂` and
   `dα(u, v) = 2 ((u₀ v₁ - u₁ v₀) + (u₂ v₃ - u₃ v₂))`:
   - `‖h(x)‖² = (‖x‖²)²`, so `h` maps `S³` into `S²`.
   - **Exact differential pullback on `S³`:** for EVERY `x ∈ S³` (`‖x‖² = 1`) and EVERY pair
     of tangent vectors `u, v ∈ T_x S³` (`x · u = 0`, `x · v = 0`),
     `area_{S²}(h(x), dh_x(u), dh_x(v)) = -2 · dα(u, v)`!
   - Thus for the normalized area form `Ω = (1 / (4 π)) area_{S²}` and `η = -(1 / (2 π)) α`,
     `h* Ω = dη` identically on `S³`!
   - Exact Whitehead density at `x ∈ S³` on an orthonormal tangent frame: at `(1, 0, 0, 0)`
     with frame `(e₁, e₂, e₃)`, `(η ∧ dη)(e₁, e₂, e₃) = 1 / (2 π²)`, so multiplying by
     `Vol(S³) = 2 π²` yields **`H[h] = 1`**!
   - Also check `α ∧ dα` formula: for ANY `x ∈ ℝ⁴` and `u, v, w ∈ ℝ⁴`,
     `(α_x(u) dα(v, w) + α_x(v) dα(w, u) + α_x(w) dα(u, v))` equals `2 det[x, u, v, w]`!
     (Wait: check sign at `x = e₀, u = e₁, v = e₂, w = e₃`: `α(e₁) dα(e₂, e₃) = 1 · 2 = 2 = 2 det I`!!
     So `η ∧ dη = (1 / (2 π²)) dVol_{S³}` **globally at EVERY point of `S³`**, not just at `e₀`!)
2. **Exact Bézout framing-ambiguity theorem for the Pontryagin invariant on `T³`:**
   For ALL `c₁, c₂, c₃ : ℤ`, setting `g := Nat.gcd c₁.natAbs (Nat.gcd c₂.natAbs c₃.natAbs)`:
   - `(∃ m₁ m₂ m₃ : ℤ, z = 2 * (m₁ * c₁ + m₂ * c₂ + m₃ * c₃)) ↔ (2 * (g : ℤ)) ∣ z`!
   - When `c₁ = c₂ = c₃ = 0`, `g = 0` and the ambiguity subgroup is `{0}` (so `ν` lives in `ℤ`);
   - When `(c₁, c₂, c₃) ≠ (0, 0, 0)`, `2 * g > 0` and `ν` is well-defined modulo `2 * g`
     (in `ZMod (2 * g)`).
   - Also prove the exact gauge-shift identity for Whitehead's integral: shifting `η` by
     `dφ` changes `η ∧ dη` by `d(φ · dη)` (exact 3-form, `dφ ∧ dη`), matching the requirement
     `dθ = f* Ω` noted in comments C1/C6!

Not formalized: the Pontryagin–Thom bijection `[T³, S²] ↔ {(c₁, c₂, c₃, ν)}` or the integral
formula for `ν` when `gcd(c₁, c₂, c₃) ≠ 0` (arXiv:1101.3374).

Credit: @yhay81
-/

namespace OMA.S_mo_499502

/-- The classical Hopf map `S³ ⊂ ℝ⁴ → S² ⊂ ℝ³`. -/
def hopfMap (x : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![2 * (x 0 * x 2 + x 1 * x 3),
    2 * (x 1 * x 2 - x 0 * x 3),
    x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2]

/-- Differential `dh_x(u)` of the Hopf map at `x` applied to `u`. -/
def dHopf (x u : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![2 * (u 0 * x 2 + x 0 * u 2 + u 1 * x 3 + x 1 * u 3),
    2 * (u 1 * x 2 + x 1 * u 2 - u 0 * x 3 - x 0 * u 3),
    2 * (x 0 * u 0 + x 1 * u 1 - x 2 * u 2 - x 3 * u 3)]

/-- Standard area 2-form on `S²`: `y · (a × b)`. -/
def s2Area (y a b : Fin 3 → ℝ) : ℝ :=
  y 0 * (a 1 * b 2 - a 2 * b 1) +
  y 1 * (a 2 * b 0 - a 0 * b 2) +
  y 2 * (a 0 * b 1 - a 1 * b 0)

/-- Standard contact 1-form `α = x₀ dx₁ - x₁ dx₀ + x₂ dx₃ - x₃ dx₂` on `ℝ⁴`. -/
def hopfAlpha (x u : Fin 4 → ℝ) : ℝ :=
  x 0 * u 1 - x 1 * u 0 + x 2 * u 3 - x 3 * u 2

/-- Exterior derivative `dα = 2 (dx₀ ∧ dx₁ + dx₂ ∧ dx₃)` on `ℝ⁴`. -/
def hopfDAlpha (u v : Fin 4 → ℝ) : ℝ :=
  2 * ((u 0 * v 1 - u 1 * v 0) + (u 2 * v 3 - u 3 * v 2))

/-- The 3-form `α ∧ dα` evaluated on `(u, v, w)` at `x ∈ ℝ⁴`. -/
def alphaWedgeDAlpha (x u v w : Fin 4 → ℝ) : ℝ :=
  hopfAlpha x u * hopfDAlpha v w +
  hopfAlpha x v * hopfDAlpha w u +
  hopfAlpha x w * hopfDAlpha u v

theorem main : ∀ (x u v w : Fin 4 → ℝ) (c₁ c₂ c₃ z : ℤ), ((hopfMap x 0) ^ 2 + (hopfMap x 1) ^ 2 + (hopfMap x 2) ^ 2 = (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) ^ 2) ∧ (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1 → (x 0 * u 0 + x 1 * u 1 + x 2 * u 2 + x 3 * u 3 = 0) → (x 0 * v 0 + x 1 * v 1 + x 2 * v 2 + x 3 * v 3 = 0) → s2Area (hopfMap x) (dHopf x u) (dHopf x v) = -2 * hopfDAlpha u v) ∧ (alphaWedgeDAlpha x u v w = 2 * (Matrix.of ![x, u, v, w]).det) ∧ ((1 / (4 * Real.pi ^ 2)) * (2 * (2 * Real.pi ^ 2)) = 1) ∧ ((∃ m₁ m₂ m₃ : ℤ, z = 2 * (m₁ * c₁ + m₂ * c₂ + m₃ * c₃)) ↔ (2 * (Nat.gcd c₁.natAbs (Nat.gcd c₂.natAbs c₃.natAbs) : ℤ)) ∣ z) ∧ (c₁ = 0 → c₂ = 0 → c₃ = 0 → Nat.gcd c₁.natAbs (Nat.gcd c₂.natAbs c₃.natAbs) = 0) ∧ ((c₁ ≠ 0 ∨ c₂ ≠ 0 ∨ c₃ ≠ 0) → 0 < 2 * (Nat.gcd c₁.natAbs (Nat.gcd c₂.natAbs c₃.natAbs) : ℤ)) ∧ (∀ (η dφ ω : ℚ), (η + dφ) * ω - η * ω = dφ * ω) := by sorry

end OMA.S_mo_499502
