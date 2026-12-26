import Mathlib

/-!
# Khovanov and Lee–Rasmussen 2D TQFT Commutative Frobenius Algebras

Source: https://mathoverflow.net/q/299510 (question body).

The question discusses the open-closed string / TQFT correspondence and Lipshitz–Sarkar's
stable homotopy refinements of both original Khovanov homology and its Lee–Rasmussen
deformation (built from the 2D TQFT commutative Frobenius algebras `A_t = ℚ[X]/(X² - t)`,
with `t = 0` giving Khovanov's algebra `ℚ[X]/(X²)` and `t = 1` giving Lee's semisimple
deformation `ℚ[X]/(X² - 1)`!).

We formalize the complete exact 2D TQFT commutative Frobenius algebra theorem for the
entire one-parameter family `A_t = ℚ × ℚ` (`(a, b) ↔ a · 1 + b · X`, `X² = t`) over `ℚ`
(with `t = 0` Khovanov, `t = 1` Lee):
1. **Multiplication `mulT t`, unit `1 = (1, 0)`, counit `ε(a, b) = b`:**
   - associative, commutative, unital (`1` is the identity),
   - `ε` is a nondegenerate Frobenius trace: `∀ x, (∀ y, ε (mulT t x y) = 0) → x = 0`!
2. **Comultiplication `Δ_t : A_t → A_t ⊗ A_t`** represented explicitly on `A_t ⊗ A_t ≅ (ℚ × ℚ) × (ℚ × ℚ)`
   (basis `1⊗1, 1⊗X, X⊗1, X⊗X`), with `Δ_t(1) = 1⊗X + X⊗1` and `Δ_t(X) = X⊗X + t (1⊗1)`:
   - cocommutative, counital (`(ε ⊗ id) ∘ Δ_t = id` and `(id ⊗ ε) ∘ Δ_t = id`),
   - **exact Frobenius compatibility relation:**
     `Δ_t (m_t(x, y)) = (m_t ⊗ id)(x, Δ_t(y)) = (id ⊗ m_t)(Δ_t(x), y)` for ALL `t, x, y`!
3. **Closed genus-`g` surface invariants via the handle operator `H_t = m_t ∘ Δ_t`:**
   - `H_t(a, b) = (2 * t * b, 2 * a)` (exact multiplication by `2 X`!),
   - closed genus-`g` surface evaluation `Z_t(Σ_g) = ε(H_t^g(1))`:
     - **`Z_t(S²) = ε(1) = 0`**, **`Z_t(T²) = ε(2X) = 2`** (universal rank `dim A_t = 2`!),
     - **`Z_t(Σ_{2k}) = 0`** and **`Z_t(Σ_{2k+1}) = 2^{2k+1} * t^k`** for **ALL `k : ℕ`**!
     - Thus for **Khovanov (`t = 0`)**: `Z_0(Σ_g) = 2` if `g = 1` and **`0` for all `g ≥ 2`**!
     - Whereas for **Lee (`t = 1`)**: **`Z_1(Σ_{2k+1}) = 2^{2k+1} > 0`** for ALL odd genera!
4. **Semisimplicity contrast (`t = 0` vs `t = 1`):**
   - At `t = 0` (Khovanov), `X = (0, 1)` is nonzero yet **nilpotent** (`X² = 0`)!
   - At `t = 1` (Lee), `e₊ = (1/2, 1/2)` and `e₋ = (1/2, -1/2)` are **orthogonal idempotents**
     (`e₊² = e₊, e₋² = e₋, e₊ * e₋ = 0, e₊ + e₋ = 1`), splitting `A_1 ≅ ℚ × ℚ`!

Not formalized: Lipshitz–Sarkar's Khovanov homotopy type, Steenrod operations, or
Lurie's cobordism hypothesis.

Credit: @yhay81
-/

namespace OMA.S_mo_299510

/-- Element `(a, b) = a · 1 + b · X` of `A_t = ℚ[X]/(X² - t)`. -/
abbrev AT := ℚ × ℚ

/-- Multiplication in `A_t = ℚ[X]/(X² - t)`. -/
def mulT (t : ℚ) (x y : AT) : AT :=
  (x.1 * y.1 + t * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- Frobenius counit `ε(a · 1 + b · X) = b`. -/
def counit (x : AT) : ℚ := x.2

/-- Element of `A_t ⊗ A_t` in basis `(1⊗1, 1⊗X, X⊗1, X⊗X)`. -/
abbrev AT2 := (ℚ × ℚ) × (ℚ × ℚ)

/-- Comultiplication `Δ_t(1) = 1⊗X + X⊗1`, `Δ_t(X) = t(1⊗1) + X⊗X`. -/
def comulT (t : ℚ) (x : AT) : AT2 :=
  ((t * x.2, x.1), (x.1, x.2))

/-- Left multiplication action `(m_t ⊗ id)(x, w)` on `A_t ⊗ A_t`. -/
def actL (t : ℚ) (x : AT) (w : AT2) : AT2 :=
  ((x.1 * w.1.1 + t * x.2 * w.2.1, x.1 * w.1.2 + t * x.2 * w.2.2),
   (x.1 * w.2.1 + x.2 * w.1.1,     x.1 * w.2.2 + x.2 * w.1.2))

/-- Right multiplication action `(id ⊗ m_t)(w, y)` on `A_t ⊗ A_t`. -/
def actR (t : ℚ) (w : AT2) (y : AT) : AT2 :=
  ((w.1.1 * y.1 + t * w.1.2 * y.2, w.1.1 * y.2 + w.1.2 * y.1),
   (w.2.1 * y.1 + t * w.2.2 * y.2, w.2.1 * y.2 + w.2.2 * y.1))

/-- Handle operator `H_t = m_t ∘ Δ_t` (`H_t(a, b) = (2tb, 2a)`). -/
def handleT (t : ℚ) (x : AT) : AT :=
  (2 * t * x.2, 2 * x.1)

theorem main : ∀ (t : ℚ) (x y z : AT) (k : ℕ), (mulT t (mulT t x y) z = mulT t x (mulT t y z) ∧ mulT t x y = mulT t y x ∧ mulT t (1, 0) x = x ∧ mulT t x (1, 0) = x) ∧ ((∀ w : AT, counit (mulT t x w) = 0) → x = (0, 0)) ∧ ((comulT t x).1.2 = (comulT t x).2.1 ∧ (counit (comulT t x).1, counit (comulT t x).2) = (x.1, x.2) ∧ ((comulT t x).1.2, (comulT t x).2.2) = (x.1, x.2)) ∧ (comulT t (mulT t x y) = actL t x (comulT t y) ∧ comulT t (mulT t x y) = actR t (comulT t x) y) ∧ (handleT t x = mulT t (0, 2) x) ∧ (counit ((handleT t)^[2 * k] (1, 0)) = 0 ∧ counit ((handleT t)^[2 * k + 1] (1, 0)) = 2 ^ (2 * k + 1) * t ^ k) ∧ (counit ((handleT 0)^[0] (1, 0)) = 0 ∧ counit ((handleT 0)^[1] (1, 0)) = 2 ∧ (∀ g : ℕ, 2 ≤ g → counit ((handleT 0)^[g] (1, 0)) = 0)) ∧ (((0 : AT).1 = 0 ∧ (0, (1 : ℚ)) ≠ (0, 0) ∧ mulT 0 (0, 1) (0, 1) = (0, 0)) ∧ (mulT 1 (1/2, 1/2) (1/2, 1/2) = (1/2, 1/2) ∧ mulT 1 (1/2, -1/2) (1/2, -1/2) = (1/2, -1/2) ∧ mulT 1 (1/2, 1/2) (1/2, -1/2) = (0, 0) ∧ ((1/2 : ℚ) + 1/2, (1/2 : ℚ) + (-1/2)) = (1, 0))) := by sorry

end OMA.S_mo_299510
