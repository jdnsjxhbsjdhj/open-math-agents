import Mathlib

/-!
# Schechtman–Varchenko Hypergeometric Flat Connection 1-Form (KZ Equations)

Source: https://mathoverflow.net/q/416486 (question body).

In the Schechtman–Varchenko hypergeometric solution of the `sl₂` Knizhnik–Zamolodchikov
equations at level `k ≥ 0` (`κ = k + 2`) with integral weights `m₁, ..., m_r ∈ ℤ`:
- the logarithmic 1-form `ω(z) = -∑_i (m_i / κ) d log(z - z_i)` gives a flat holomorphic
  connection with monodromy `exp(2πi m_i / κ)` around each puncture `z_i`;
- the multi-variable KZ master-function connection uses `ω_{ij} = d log(z_i - z_j)`, which
  satisfies the Arnold 3-term relation on configuration space `Conf_r(ℂ)`.

We formalize:
1. **Exact Arnold 3-term relation:** for pairwise distinct `z₁, z₂, z₃ ∈ ℂ`,
   `1/((z₁ - z₂)(z₂ - z₃)) + 1/((z₂ - z₃)(z₃ - z₁)) + 1/((z₃ - z₁)(z₁ - z₂)) = 0`.
2. **Exact mixed-partial closedness `∂_a A_b = ∂_b A_a` (`HasDerivAt`)** for
   `A_{ij}(x, y) = c / (x - y)` (both equal `c / (x - y)²` for `x ≠ y`), and the exact
   holomorphic derivative of the 1-variable hypergeometric form `hypConn`:
   `d/dz (-∑_i (m_i / κ) (z - p_i)⁻¹) = ∑_i (m_i / κ) (z - p_i)⁻²` for `z ≠ p_i`.
3. **Exact monodromy root-of-unity & conformal-block neutrality identities (`κ = k + 2`):**
   - `(kzMonodromy κ m_i)^κ = 1`,
   - `∏_{i=1}^r kzMonodromy κ m_i = 1` whenever `∑_{i=1}^r m_i = 0` (trivial monodromy at `∞`),
   - `kzMonodromy κ (m_i + κ) = kzMonodromy κ m_i`.
4. **Exact `sl₂` Casimir conformal weight `Δ_k(w) = w(w + 2) / (4(k + 2))`:**
   shift identity `Δ_k(w + 2) - Δ_k(w) = (w + 2) / (k + 2)` and critical-level denominator
   `κ = k + 2 ≥ 2`.

Not formalized: the Feigin–Schechtman–Varchenko Theorem 3.4.1 embedding of conformal blocks
into twisted Dolbeault cohomology of configuration spaces.

Credit: @yhay81
-/

namespace OMA.S_mo_416486

/-- Conformal weight (scaled `sl₂` Casimir) `Δ_k(w) = w(w + 2) / (4(k + 2))`. -/
def kzWeight (k w : ℚ) : ℚ :=
  w * (w + 2) / (4 * (k + 2))

/-- Monodromy phase `exp(2πi m / κ)` around a puncture of weight `m`. -/
noncomputable def kzMonodromy (κ : ℕ) (m : ℤ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) / (κ : ℂ)))

/-- 1-variable hypergeometric connection coefficient `-∑_i (m_i / κ) / (z - p_i)`. -/
noncomputable def hypConn {r : ℕ} (κ : ℕ) (m : Fin r → ℤ) (p : Fin r → ℂ) (z : ℂ) : ℂ :=
  -∑ i : Fin r, ((m i : ℂ) / (κ : ℂ)) * (z - p i)⁻¹

theorem main : ∀ (r k : ℕ) (m : Fin r → ℤ) (p : Fin r → ℂ) (z z₁ z₂ z₃ c : ℂ) (w : ℚ) (i : Fin r), (z₁ ≠ z₂ → z₂ ≠ z₃ → z₃ ≠ z₁ → ((z₁ - z₂) * (z₂ - z₃))⁻¹ + ((z₂ - z₃) * (z₃ - z₁))⁻¹ + ((z₃ - z₁) * (z₁ - z₂))⁻¹ = 0) ∧ (z₁ ≠ z₂ → HasDerivAt (fun x : ℂ => c * (x - z₂)⁻¹) (-(c / (z₁ - z₂) ^ 2)) z₁ ∧ HasDerivAt (fun y : ℂ => c * (y - z₁)⁻¹) (-(c / (z₁ - z₂) ^ 2)) z₂) ∧ ((∀ j : Fin r, z ≠ p j) → HasDerivAt (hypConn (k + 2) m p) (∑ j : Fin r, ((m j : ℂ) / ((k + 2 : ℕ) : ℂ)) * ((z - p j) ^ 2)⁻¹) z) ∧ (kzMonodromy (k + 2) (m i) ^ (k + 2) = 1) ∧ (kzMonodromy (k + 2) (m i + (k + 2 : ℕ)) = kzMonodromy (k + 2) (m i)) ∧ ((∑ j : Fin r, m j) = 0 → (∏ j : Fin r, kzMonodromy (k + 2) (m j)) = 1) ∧ (kzWeight (k : ℚ) (w + 2) - kzWeight (k : ℚ) w = (w + 2) / ((k : ℚ) + 2)) := by sorry

end OMA.S_mo_416486
