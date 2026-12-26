import Mathlib

namespace OMA.S_mo_333000

/-- Scaling a point in the upper half-plane by a positive integer `d`. -/
def scaleUpper (d : ℕ) (hd : 0 < d) (τ : UpperHalfPlane) : UpperHalfPlane :=
  ⟨(d : ℂ) * (τ : ℂ), by
    have hd' : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    simpa [Complex.mul_im] using mul_pos hd' τ.im_pos⟩

/-- Weight-`k` modular transformation law on the upper half-plane for a subgroup `Γ ≤ SL₂(ℤ)`. -/
def IsWeightKMod (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) (k : ℤ)
    (f : UpperHalfPlane → ℂ) : Prop :=
  ∀ γ ∈ Γ, ∀ τ : UpperHalfPlane,
    f (γ • τ) = ((γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ)) ^ k * f τ

/-- The level-raising (degeneracy / oldform) operator `(B_d f)(τ) = f(dτ)`. -/
def levelRaise (d : ℕ) (hd : 0 < d) (f : UpperHalfPlane → ℂ) (τ : UpperHalfPlane) : ℂ :=
  f (scaleUpper d hd τ)

/-- The Fourier coefficients of the level-raised oldform `B_d f`: `a(n/d)` if `d ∣ n`, else `0`. -/
def oldformCoeff (d : ℕ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  if d ∣ n then a (n / d) else 0

/-- Weight and level theorems for modular forms associated with elliptic curves over `ℚ`:
    1. (Differential 1-form & weight-2 uniqueness) For every `γ ∈ SL₂(ℤ)` and `τ ∈ ℍ`, the Möbius
       transformation has derivative `(cτ + d)⁻²`; consequently, any nonzero weight-`k`
       transformation law at a point `τ` with `Im(τ) > 1` and `c ≠ 0` that also preserves the
       holomorphic 1-form `f(τ) dτ` forces `k = 2`.
    2. (Hecke / Hasse-Weil Euler factor weight-2 uniqueness) For any prime `p`, integer traces
       `a, b`, and weight `k ≥ 1`, the Hecke polynomial `X² - a X + p^(k-1)` agrees with the
       elliptic-curve Frobenius polynomial `X² - b X + p` iff `a = b` and `k = 2`.
    3. (Oldform level-raising for `Γ₀` and `Γ₁` & Dirichlet series scaling) If `d > 0` and
       `M * d ∣ N`, then `B_d` maps weight-`k` forms of level `Γ₀(M)` (resp. `Γ₁(M)`) to level
       `Γ₀(N)` (resp. `Γ₁(N)`), scaling the associated Dirichlet series by `d^(-s)`.
    4. (Weight-parity obstruction on `Γ₀` vs `Γ₁`) Every odd-weight `Γ₀(N)`-invariant function
       vanishes identically, since `-I ∈ Γ₀(N)` for all `N`, whereas `-I ∈ Γ₁(N) ↔ N = 1 ∨ N = 2`. -/
theorem main :
    (∀ (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (τ : UpperHalfPlane),
      HasDerivAt
        (fun z : ℂ => ((γ.1 0 0 : ℂ) * z + (γ.1 0 1 : ℂ)) / ((γ.1 1 0 : ℂ) * z + (γ.1 1 1 : ℂ)))
        (((γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ)) ^ 2)⁻¹ (τ : ℂ)) ∧
    (∀ (k : ℤ) (f : UpperHalfPlane → ℂ) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
        (τ : UpperHalfPlane),
      γ.1 1 0 ≠ 0 → 1 < τ.im → f τ ≠ 0 →
      f (γ • τ) = ((γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ)) ^ k * f τ →
      f (γ • τ) * (((γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ)) ^ 2)⁻¹ = f τ →
      k = 2) ∧
    (∀ (p : ℕ), Nat.Prime p → ∀ (a b : ℤ) (k : ℕ), 1 ≤ k →
      (Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + Polynomial.C ((p : ℤ) ^ (k - 1)) =
        Polynomial.X ^ 2 - Polynomial.C b * Polynomial.X + Polynomial.C (p : ℤ) ↔
        a = b ∧ k = 2)) ∧
    (∀ (M d N : ℕ) (hd : 0 < d), M * d ∣ N → ∀ (k : ℤ) (f : UpperHalfPlane → ℂ),
      (IsWeightKMod (CongruenceSubgroup.Gamma0 M) k f →
        IsWeightKMod (CongruenceSubgroup.Gamma0 N) k (levelRaise d hd f)) ∧
      (IsWeightKMod (CongruenceSubgroup.Gamma1 M) k f →
        IsWeightKMod (CongruenceSubgroup.Gamma1 N) k (levelRaise d hd f))) ∧
    (∀ (d : ℕ), 0 < d → ∀ (a : ℕ → ℂ) (s : ℂ), a 0 = 0 →
      (∑' n : ℕ, oldformCoeff d a n / (n : ℂ) ^ s) =
        (d : ℂ) ^ (-s) * (∑' n : ℕ, a n / (n : ℂ) ^ s)) ∧
    (∀ (N : ℕ) (k : ℤ), Odd k → ∀ (f : UpperHalfPlane → ℂ),
      IsWeightKMod (CongruenceSubgroup.Gamma0 N) k f → ∀ τ : UpperHalfPlane, f τ = 0) ∧
    (∀ N : ℕ,
      (-1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) ∈ CongruenceSubgroup.Gamma0 N ∧
      ((-1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) ∈ CongruenceSubgroup.Gamma1 N ↔ N = 1 ∨ N = 2)) := by
  sorry

end OMA.S_mo_333000
