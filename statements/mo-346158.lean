import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# On the meromorphic continuation of a multiple Dirichlet series

Source: https://mathoverflow.net/questions/346158

Let `D(s, z) = ∑_{c ≥ 1} c⁻ˢ ∑_{n ≥ 1} n⁻ᶻ e(n / c)` (with `e(x) = exp(2πix)`) for `Re s > 1` and
`Re z > 1`. The question asks for an explicit expression of the meromorphic continuation of
`D(s, z)` at `z = 1/2` and `Re s < 0`.

Using the functional equation and binomial expansion of the periodic/Hurwitz zeta functions, for
`z ∉ ℤ≥1` the meromorphic continuation is given by
  `D_cont(s, z) = ζ(z) + Γ(1 - z) (2π)^(z - 1) exp(iπ(1 - z)/2) (ζ(s + z - 1) - 1)`
  `                    + ∑_{k ≥ 0} (ζ(z - k) / k!) (2πi)^k (ζ(s + k) - 1)`.

At `z = 1/2`, the prefactor simplifies to `Γ(1/2) (2π)^(-1/2) exp(iπ/4) = (1 + i)/2`, yielding
  `D_half(s) = ζ(1/2) + ((1 + i)/2) (ζ(s - 1/2) - 1)`
  `                   + ∑_{k ≥ 0} (ζ(1/2 - k) / k!) (2πi)^k (ζ(s + k) - 1)`,
which converges absolutely and defines a holomorphic function on `ℂ \ ({3/2} ∪ {1 - k | k ∈ ℕ})`
(in particular on `{Re s < 0} \ {-1, -2, ...}`), with simple poles at `s = 3/2` and `s = 1 - k`
(`k ∈ ℕ`) of explicit residues `(1 + i)/2` and `(ζ(1/2 - k) / k!) (2πi)^k` (nonzero for all
`k ≥ 1`, hence at every negative integer in `Re s < 0`).
-/

namespace OMA.S_mo_346158

/-- The standard additive character `e(x) = exp(2πix)`. -/
noncomputable def e (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

/-- The multiple Dirichlet series `D(s, z) = ∑_{c ≥ 1} c⁻ˢ ∑_{n ≥ 1} n⁻ᶻ e(n / c)`
defined for `Re s > 1` and `Re z > 1`. -/
noncomputable def D_series (s z : ℂ) : ℂ :=
  ∑' c : ℕ, (1 / ((c + 1 : ℕ) : ℂ) ^ s) *
    ∑' n : ℕ, e (((n + 1 : ℕ) : ℝ) / ((c + 1 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℂ) ^ z

/-- The explicit meromorphic continuation of `D(s, z)` for `z ∉ ℤ≥1`. -/
noncomputable def D_cont (s z : ℂ) : ℂ :=
  riemannZeta z +
    Complex.Gamma (1 - z) * ((2 * Real.pi : ℂ) ^ (z - 1)) *
      Complex.exp (Complex.I * Real.pi * (1 - z) / 2) * (riemannZeta (s + z - 1) - 1) +
    ∑' k : ℕ, (riemannZeta (z - (k : ℂ)) / (Nat.factorial k : ℂ)) *
      (2 * Real.pi * Complex.I) ^ k * (riemannZeta (s + (k : ℂ)) - 1)

/-- The explicit expression of the meromorphic continuation at `z = 1/2`. -/
noncomputable def D_half (s : ℂ) : ℂ :=
  riemannZeta (1 / 2) +
    ((1 + Complex.I) / 2) * (riemannZeta (s - 1 / 2) - 1) +
    ∑' k : ℕ, (riemannZeta ((1 / 2 : ℂ) - (k : ℂ)) / (Nat.factorial k : ℂ)) *
      (2 * Real.pi * Complex.I) ^ k * (riemannZeta (s + (k : ℂ)) - 1)

/-- Domain of holomorphy in `z` for fixed `s` (avoiding `z ∈ ℤ≥1` and `s + z = 2`). -/
def z_domain (s : ℂ) : Set ℂ :=
  {z : ℂ | (∀ m : ℕ, z ≠ ((m + 1 : ℕ) : ℂ)) ∧ s + z ≠ 2}

/-- Domain of holomorphy of `D_half` in `s`, containing `{Re s < 0} \ {-1, -2, ...}`. -/
def D_half_domain : Set ℂ :=
  {s : ℂ | s ≠ 3 / 2 ∧ ∀ k : ℕ, s ≠ 1 - (k : ℂ)}

/-- Complete meromorphic continuation and explicit convergent expression of `D(s, z)` at `z = 1/2`
and throughout `ℂ \ ({3/2} ∪ {1 - k | k ∈ ℕ})`, in particular for `Re s < 0`. -/
theorem main :
    (∀ s z : ℂ, 1 < s.re → 1 < z.re → (∀ m : ℕ, z ≠ ((m + 1 : ℕ) : ℂ)) →
      D_cont s z = D_series s z) ∧
    (∀ s : ℂ, 1 < s.re → DifferentiableOn ℂ (fun z => D_cont s z) (z_domain s)) ∧
    (∀ s : ℂ, D_cont s (1 / 2) = D_half s) ∧
    (∀ s : ℂ, s ∈ D_half_domain →
      Summable (fun k : ℕ =>
        ‖(riemannZeta ((1 / 2 : ℂ) - (k : ℂ)) / (Nat.factorial k : ℂ)) *
          (2 * Real.pi * Complex.I) ^ k * (riemannZeta (s + (k : ℂ)) - 1)‖) ∧
      DifferentiableAt ℂ D_half s) ∧
    Filter.Tendsto (fun s : ℂ => (s - 3 / 2) * D_half s)
      (nhdsWithin (3 / 2) {3 / 2}ᶜ) (nhds ((1 + Complex.I) / 2)) ∧
    (∀ k : ℕ,
      Filter.Tendsto (fun s : ℂ => (s - (1 - (k : ℂ))) * D_half s)
        (nhdsWithin (1 - (k : ℂ)) {1 - (k : ℂ)}ᶜ)
        (nhds ((riemannZeta ((1 / 2 : ℂ) - (k : ℂ)) / (Nat.factorial k : ℂ)) *
          (2 * Real.pi * Complex.I) ^ k))) ∧
    (∀ k : ℕ, 1 ≤ k →
      (riemannZeta ((1 / 2 : ℂ) - (k : ℂ)) / (Nat.factorial k : ℂ)) *
        (2 * Real.pi * Complex.I) ^ k ≠ 0) ∧
    (∀ F : ℂ → ℂ, DifferentiableOn ℂ F D_half_domain →
      (∀ s : ℂ, 3 / 2 < s.re →
        ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (z_domain s) ∧
          (∀ z : ℂ, 1 < z.re → z ∈ z_domain s → g z = D_series s z) ∧
          g (1 / 2) = F s) →
      ∀ s : ℂ, s ∈ D_half_domain → F s = D_half s) := by
  sorry

end OMA.S_mo_346158
