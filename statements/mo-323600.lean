import Mathlib

/-!
# Connected Sums of Complex Manifolds, CP² # CP² Almost-Complex Obstruction, and Todd Parity

Source: https://mathoverflow.net/q/323600 (question body and comments C1–C2).

The question notes that unlike smooth manifolds, the connected sum `M # N` of two
complex manifolds frequently fails to admit even an almost-complex structure, citing
`ℂℙ² # ℂℙ²` (and more generally `ℂℙ^{2n} # ℂℙ^{2n}`), while comment C2 highlights the
almost-complex connected sum using a putative complex structure on `S⁶` (`χ = 2, σ = 0`).

For any closed oriented 4-manifold `M` with first Betti number `b₁` and intersection-form
multiplicities `(b₂⁺, b₂⁻)`, we have `χ(M) = 2 - 2 b₁ + b₂⁺ + b₂⁻` and `σ(M) = b₂⁺ - b₂⁻`,
so `χ(M) + σ(M) = 2 (1 - b₁ + b₂⁺)`. By the Wu / Hirzebruch–Noether theorem, any closed
almost-complex 4-manifold satisfies **`4 ∣ (χ(M) + σ(M))`** (equivalently `1 - b₁ + b₂⁺`
is even, since `c₁² + c₂ = 12 χ(O_M)` and `c₁² = 2χ + 3σ`, `c₂ = χ`, hence `χ + σ = 4 χ(O_M)`!).

We formalize:
1. **Exact connected-sum formulas for `(χ, σ, b₁, b₂⁺, b₂⁻)`:**
   - `χ(M # N) = χ(M) + χ(N) - 2`,
   - `σ(M # N) = σ(M) + σ(N)`,
   - exact identity `χ(M) + σ(M) = 2 (1 - b₁ + b₂⁺)`,
   - **exact mod-4 obstruction identity:** `4 ∣ (χ(M # N) + σ(M # N)) ↔
     (χ(M) + σ(M) + χ(N) + σ(N)) % 4 = 2`.
2. **Exact classification of connected sums of `ℂℙ²` and `ℂℙ²̄`:**
   - `ℂℙ²` (`(0, 1, 0)`): `χ = 3, σ = 1`, **`χ + σ = 4`** (passes! `χ(O) = 1`),
   - `ℂℙ²̄` (`(0, 0, 1)`): `χ = 3, σ = -1`, `χ + σ = 2` (fails!),
   - **`ℂℙ² # ℂℙ²` (`(0, 2, 0)`): `χ = 4, σ = 2, χ + σ = 6 ≡ 2 (mod 4)` (NO almost-complex structure!)**,
   - **`ℂℙ² # ℂℙ²̄` (`(0, 1, 1)`): `χ = 4, σ = 0, χ + σ = 4 ≡ 0 (mod 4)` (passes!)**,
   - **`k`-fold connected sum `#_k ℂℙ²` (`(0, k, 0)`): passes `4 ∣ (χ + σ)` iff `Odd k`!**
   - **`k`-fold connected sum `(#_k ℂℙ²) # (#_ℓ ℂℙ²̄)`: passes iff `Odd k`!** (independent of `ℓ`!)
3. **Exact `2n`-dimensional connected sum `ℂℙ^{2n} # ℂℙ^{2n}`:**
   - `χ(ℂℙ^{2n}) = 2n + 1`, `σ(ℂℙ^{2n}) = 1`,
   - `χ(ℂℙ^{2n} # ℂℙ^{2n}) = 4n`, `σ(ℂℙ^{2n} # ℂℙ^{2n}) = 2`,
   - **Kahn / Hirzebruch–Noether check:** `χ + σ = 4n + 2 ≡ 2 (mod 4)` for EVERY `n : ℕ`!
4. **Almost-complex connected-sum invariance with `S⁶` (`χ = 2, σ = 0`):**
   adding `(2, 0)` preserves BOTH `χ` and `σ` identically (`χ(M # S⁶) = χ(M)`,
   `σ(M # S⁶) = σ(M)`)!
5. **Exact surface classification (`dim_ℝ = 2`, comment C1):** for the 3 building blocks
   `S²` (`χ = 2`), `T²` (`χ = 0`), `ℝℙ²` (`χ = 1`), connected sum adds `χ - 2`, giving
   `χ(#_g T²) = 2 - 2g` and `χ(#_k ℝℙ²) = 2 - k`.

Not formalized: Wu's theorem / Hirzebruch–Riemann–Roch proving `χ + σ = 4 χ(O_M)` for
every almost-complex 4-manifold, or the existence/non-existence of a complex structure on `S⁶`.

Credit: @yhay81
-/

namespace OMA.S_mo_323600

/-- Topological invariant tuple `(b₁, b₂⁺, b₂⁻)` of a closed oriented 4-manifold. -/
structure FourManifold where
  b1 : ℕ
  b2pos : ℕ
  b2neg : ℕ

/-- Euler characteristic `χ = 2 - 2 b₁ + b₂⁺ + b₂⁻`. -/
def chi4 (M : FourManifold) : ℤ :=
  2 - 2 * (M.b1 : ℤ) + (M.b2pos : ℤ) + (M.b2neg : ℤ)

/-- Signature `σ = b₂⁺ - b₂⁻`. -/
def sig4 (M : FourManifold) : ℤ :=
  (M.b2pos : ℤ) - (M.b2neg : ℤ)

/-- Connected sum adds `b₁, b₂⁺, b₂⁻`. -/
def connSum4 (M N : FourManifold) : FourManifold :=
  ⟨M.b1 + N.b1, M.b2pos + N.b2pos, M.b2neg + N.b2neg⟩

/-- Noether / Wu almost-complex necessary condition `4 ∣ (χ + σ)`. -/
def passesNoether (M : FourManifold) : Prop :=
  (4 : ℤ) ∣ (chi4 M + sig4 M)

/-- `ℂℙ²` with `(b₁, b₂⁺, b₂⁻) = (0, 1, 0)`. -/
def CP2 : FourManifold := ⟨0, 1, 0⟩

/-- Reversed `ℂℙ²̄` with `(b₁, b₂⁺, b₂⁻) = (0, 0, 1)`. -/
def CP2bar : FourManifold := ⟨0, 0, 1⟩

/-- `(#_k ℂℙ²) # (#_ℓ ℂℙ²̄)`. -/
def blowupSum (k ℓ : ℕ) : FourManifold := ⟨0, k, ℓ⟩

theorem main : ∀ (M N : FourManifold) (k ℓ n : ℕ), (chi4 (connSum4 M N) = chi4 M + chi4 N - 2 ∧ sig4 (connSum4 M N) = sig4 M + sig4 N) ∧ (chi4 M + sig4 M = 2 * (1 - (M.b1 : ℤ) + (M.b2pos : ℤ))) ∧ (passesNoether (connSum4 M N) ↔ (chi4 M + sig4 M + chi4 N + sig4 N) % 4 = 2) ∧ (chi4 CP2 = 3 ∧ sig4 CP2 = 1 ∧ passesNoether CP2) ∧ (chi4 CP2bar = 3 ∧ sig4 CP2bar = -1 ∧ ¬ passesNoether CP2bar) ∧ (chi4 (connSum4 CP2 CP2) = 4 ∧ sig4 (connSum4 CP2 CP2) = 2 ∧ ¬ passesNoether (connSum4 CP2 CP2)) ∧ (chi4 (connSum4 CP2 CP2bar) = 4 ∧ sig4 (connSum4 CP2 CP2bar) = 0 ∧ passesNoether (connSum4 CP2 CP2bar)) ∧ (passesNoether (blowupSum k ℓ) ↔ Odd k) ∧ ((2 * (n : ℤ) + 1) + (2 * (n : ℤ) + 1) - 2 = 4 * (n : ℤ) ∧ ¬ ((4 : ℤ) ∣ (4 * (n : ℤ) + 2))) ∧ ((chi4 M + 2 - 2 = chi4 M ∧ sig4 M + 0 = sig4 M) ∧ (2 - 2 * (n : ℤ) = 2 + (n : ℤ) * (0 - 2) ∧ 2 - (n : ℤ) = 2 + (n : ℤ) * (1 - 2))) := by sorry

end OMA.S_mo_323600
