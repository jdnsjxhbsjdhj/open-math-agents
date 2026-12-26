import Mathlib

/-!
# Length-2 Witt Vectors W₂(𝔽_p) ≃ ℤ/p²ℤ, Non-Splitting, and Non-Projectivity Obstruction

Source: https://mathoverflow.net/q/332863 (question body and comment C1).

The question asks whether every smooth proper variety `X` over a finite field `F` embeds
into a smooth proper `F`-scheme `X'` that lifts to the Witt vectors `W(F)` (with comment
C1 proposing a char-`p` Hironaka-style non-projective line blow-up).

We formalize the exact algebraic foundations of BOTH parts:
1. **Length-2 Witt vectors `W₂(𝔽_p)` and the exact ring structure for `p = 2, 3`:**
   - Explicit Witt addition & multiplication polynomials `w2Add2, w2Mul2` (`p = 2`:
     `(a₀ + b₀, a₁ + b₁ + a₀ b₀)`, `(a₀ b₀, a₀² b₁ + a₁ b₀² + 2 a₁ b₁)`) and
     `w2Add3, w2Mul3` (`p = 3`: `(a₀ + b₀, a₁ + b₁ - a₀² b₀ - a₀ b₀²)`),
   - exact **ghost-map homomorphism** `w2Ghost p (a₀, a₁) = a₀^p + p * a₁` into `ZMod (p^2)`:
     `w2Ghost 2` intertwines `(w2Add2, w2Mul2)` with `(+, *)` in `ZMod 4`, and
     `w2Ghost 3` intertwines `(w2Add3, w2Mul3)` with `(+, *)` in `ZMod 9`!
2. **Exact non-splitting of the Witt lifting extension `0 → 𝔽_p → ℤ/p²ℤ → 𝔽_p → 0`:**
   for **EVERY** prime `p`, there is **NO ring homomorphism** `s : ZMod p →+* ZMod (p ^ 2)`
   (in particular no lifting section of the reduction `ZMod (p^2) →+* ZMod p`!) —
   proving `ℤ/p²ℤ` is a strictly non-split thickening of `𝔽_p`!
3. **Teichmüller multiplicative lift:** for every prime `p` and `a, b : ZMod (p^2)`,
   `(a * b)^p = a^p * b^p`, and if `a ≡ b (mod p)` then `a^p = b^p` in `ZMod (p^2)`
   (the exact canonical multiplicative lift `𝔽_p → W₂(𝔽_p)`!).
4. **Hironaka non-projectivity obstruction (comment C1):** in any real vector space `V`,
   if two nonzero curve classes `C₁, C₂` satisfy `C₁ + C₂ = 0` (the classical Hironaka
   relation from blowing up two curves in opposite orders on overlapping charts!), then
   NO linear functional `H : V →ₗ[ℝ] ℝ` (ample divisor class!) can be strictly positive
   on both `C₁` and `C₂` (nor more generally on any finite nonempty set with `∑ C_i = 0`!).

Not formalized: Hironaka's non-projective 3-fold construction over `𝔽_p` or formal
deformation theory of smooth schemes over `W(F)`.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_332863

/-- Ghost map `w₁(a₀, a₁) = a₀^p + p * a₁` into `ZMod (p²)`. -/
def w2Ghost (p : ℕ) (x : ZMod (p ^ 2) × ZMod (p ^ 2)) : ZMod (p ^ 2) :=
  x.1 ^ p + (p : ZMod (p ^ 2)) * x.2

/-- Length-2 Witt addition for `p = 2`. -/
def w2Add2 (x y : ZMod 4 × ZMod 4) : ZMod 4 × ZMod 4 :=
  (x.1 + y.1, x.2 + y.2 + x.1 * y.1)

/-- Length-2 Witt multiplication for `p = 2`. -/
def w2Mul2 (x y : ZMod 4 × ZMod 4) : ZMod 4 × ZMod 4 :=
  (x.1 * y.1, x.1 ^ 2 * y.2 + x.2 * y.1 ^ 2 + 2 * x.2 * y.2)

/-- Length-2 Witt addition for `p = 3`. -/
def w2Add3 (x y : ZMod 9 × ZMod 9) : ZMod 9 × ZMod 9 :=
  (x.1 + y.1, x.2 + y.2 - x.1 ^ 2 * y.1 - x.1 * y.1 ^ 2)

/-- Length-2 Witt multiplication for `p = 3`. -/
def w2Mul3 (x y : ZMod 9 × ZMod 9) : ZMod 9 × ZMod 9 :=
  (x.1 * y.1, x.1 ^ 3 * y.2 + x.2 * y.1 ^ 3 + 3 * x.2 * y.2)

theorem main : ∀ (p : ℕ) [Fact p.Prime] (a b : ZMod (p ^ 2)) (x₂ y₂ : ZMod 4 × ZMod 4) (x₃ y₃ : ZMod 9 × ZMod 9) (V : Type u) [AddCommGroup V] [Module ℝ V] (H : V →ₗ[ℝ] ℝ) (k : ℕ) (C : Fin (k + 1) → V), (w2Ghost 2 (w2Add2 x₂ y₂) = w2Ghost 2 x₂ + w2Ghost 2 y₂ ∧ w2Ghost 2 (w2Mul2 x₂ y₂) = w2Ghost 2 x₂ * w2Ghost 2 y₂) ∧ (w2Ghost 3 (w2Add3 x₃ y₃) = w2Ghost 3 x₃ + w2Ghost 3 y₃ ∧ w2Ghost 3 (w2Mul3 x₃ y₃) = w2Ghost 3 x₃ * w2Ghost 3 y₃) ∧ (IsEmpty (ZMod p →+* ZMod (p ^ 2))) ∧ ((a * b) ^ p = a ^ p * b ^ p ∧ (∀ t : ZMod (p ^ 2), (a + (p : ZMod (p ^ 2)) * t) ^ p = a ^ p)) ∧ (∑ i : Fin (k + 1), C i = 0 → ¬ ∀ i : Fin (k + 1), 0 < H (C i)) := by sorry

end OMA.S_mo_332863
