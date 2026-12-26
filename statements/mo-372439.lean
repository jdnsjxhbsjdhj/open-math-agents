import Mathlib

/-!
# Hirzebruch-Zagier divisors `T_N` on Hilbert modular surfaces for `F = ℚ(√p)` (`p ≡ 1 mod 4`)

Source: https://mathoverflow.net/questions/372439
- Question body: Recalls Hirzebruch and Zagier's 1976 analytic definition of the divisors
  `T_N` on the Hilbert modular surface `SL_2(O_F) \ ℍ²` for `F = ℚ(√p)` (a prime
  `p ≡ 1 mod 4`) as the image of the locus
  `a √p z_1 z_2 + λ z_2 - λ' z_1 + b √p = 0`
  with `a, b ∈ ℤ`, `λ ∈ O_F`, Galois conjugate `λ'`, satisfying `N(λ) + a b p = N`.

Formalized as exact self-contained theorems for every prime `p ≡ 1 (mod 4)`:
1. The ring of integers `O_F = ℤ[(1 + √p)/2]` realized as `QuadraticAlgebra ℤ ((p - 1)/4) 1`
   with explicit Galois involution `galConj`, algebraic norm `normOF`, and two real
   embeddings `emb1`, `emb2 : O_F →+* ℝ` satisfying `emb1 (galConj x) = emb2 x`,
   `emb1 x * emb2 x = normOF x`, and `emb1 (x - galConj x) = x.im * √p`.
2. Equivalence of the Hirzebruch-Zagier equation with the skew-Hermitian bilinear form
   `hzForm p a b λ z₁ z₂ = ![z₂, 1]ᵀ * hzMat p a b λ * ![z₁, 1] = 0`, where
   `hzMat = [[a √p, emb1 λ], [-emb2 λ, b √p]]`, and exact `SL_2(O_F)` action:
   for every `M ∈ SL_2(O_F)`, `M₂ᵀ * hzMat p a b λ * M₁ = hzMat p a' b' λ'` for explicit
   `a', b' ∈ ℤ` and `λ' ∈ O_F` preserving the invariant `normOF λ' + a' b' p = normOF λ + a b p`
   and pulling back the zero locus under the Hilbert modular action `(z₁, z₂) ↦ (M₁ · z₁, M₂ · z₂)`.
3. Upper-half-plane characterization: for any `(a, b, λ)` with `a ≠ 0 ∨ λ ≠ 0` and any
   `z₁ ∈ ℍ` (`z₁.im > 0`), the denominator `a √p z₁ + emb1 λ` is nonzero, the unique
   solution `z₂ = (emb2 λ * z₁ - b √p) / (a √p z₁ + emb1 λ)` satisfies
   `z₂.im = (normOF λ + a b p) * z₁.im / ‖a √p z₁ + emb1 λ‖²`, and hence
   `z₂.im > 0 ↔ normOF λ + a b p > 0`.
4. The diagonal locus `a = 0, b = 0, λ = 1` has `N = 1` and equals `{z₁ = z₂}` in `ℍ²`;
   and for `p = 5`, the exact congruence obstruction `4 (normOF λ + 5 a b) ≡ (2 λ.re + λ.im)² (mod 5)`
   holds for all `a, b, λ`, forcing `T_N = ∅` whenever `N ≡ 2, 3 (mod 5)` (in particular `T_2 = ∅`,
   `T_3 = ∅`), while `T_1`, `T_4`, and `T_5` are nonempty with explicit representatives.

Not formalized: modular-curve moduli interpretation, compactification/intersection numbers,
or Zagier's proof of modularity of the generating `q`-series.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_372439

/-- Ring of integers `O_F = ℤ[(1 + √p)/2]` for `p ≡ 1 (mod 4)` with `d = (p - 1)/4`. -/
abbrev OF (p : ℕ) := QuadraticAlgebra ℤ (((p : ℤ) - 1) / 4) 1

/-- Galois conjugation `(r + s ω)' = (r + s) - s ω` on `OF p`. -/
def galConj {p : ℕ} (x : OF p) : OF p :=
  ⟨x.re + x.im, -x.im⟩

/-- Algebraic norm `N(r + s ω) = r² + r s - d s²` on `OF p`. -/
def normOF {p : ℕ} (x : OF p) : ℤ :=
  x.re ^ 2 + x.re * x.im - (((p : ℤ) - 1) / 4) * x.im ^ 2

/-- First real embedding `σ₁ : r + s ω ↦ r + s (1 + √p) / 2`. -/
noncomputable def emb1 (p : ℕ) (x : OF p) : ℝ :=
  (x.re : ℝ) + (x.im : ℝ) * ((1 + Real.sqrt p) / 2)

/-- Second real embedding `σ₂ : r + s ω ↦ r + s (1 - √p) / 2`. -/
noncomputable def emb2 (p : ℕ) (x : OF p) : ℝ :=
  (x.re : ℝ) + (x.im : ℝ) * ((1 - Real.sqrt p) / 2)

/-- Skew-Hermitian Hirzebruch-Zagier matrix `[[a √p, σ₁(λ)], [-σ₂(λ), b √p]]`. -/
noncomputable def hzMat (p : ℕ) (a b : ℤ) (lam : OF p) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(a : ℝ) * Real.sqrt p, emb1 p lam],
              ![-emb2 p lam, (b : ℝ) * Real.sqrt p]]

/-- Hirzebruch-Zagier divisor equation `a √p z₁ z₂ + σ₁(λ) z₂ - σ₂(λ) z₁ + b √p = 0`. -/
def hzEq (p : ℕ) (a b : ℤ) (lam : OF p) (z₁ z₂ : ℂ) : Prop :=
  (a : ℂ) * (Real.sqrt p : ℂ) * z₁ * z₂ + (emb1 p lam : ℂ) * z₂ -
    (emb2 p lam : ℂ) * z₁ + (b : ℂ) * (Real.sqrt p : ℂ) = 0

/-- Möbius action `(M₀₀ z + M₀₁) / (M₁₀ z + M₁₁)` of a real `2 × 2` matrix on `ℂ`. -/
noncomputable def mob (M : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) : ℂ :=
  ((M 0 0 : ℂ) * z + (M 0 1 : ℂ)) / ((M 1 0 : ℂ) * z + (M 1 1 : ℂ))

theorem main : ∀ (p : ℕ), Nat.Prime p → p % 4 = 1 → (∀ x y : OF p, galConj (galConj x) = x ∧ galConj (x + y) = galConj x + galConj y ∧ galConj (x * y) = galConj x * galConj y ∧ x * galConj x = ⟨normOF x, 0⟩ ∧ normOF (x * y) = normOF x * normOF y ∧ emb1 p (x * y) = emb1 p x * emb1 p y ∧ emb2 p (x * y) = emb2 p x * emb2 p y ∧ emb1 p (galConj x) = emb2 p x ∧ emb1 p x * emb2 p x = (normOF x : ℝ) ∧ emb1 p (x - galConj x) = (x.im : ℝ) * Real.sqrt p) ∧ (∀ (a b : ℤ) (lam : OF p), (hzMat p a b lam).det = ((normOF lam + a * b * (p : ℤ) : ℤ) : ℝ) ∧ ∀ (M : Matrix (Fin 2) (Fin 2) (OF p)), M.det = 1 → ∃ (a' b' : ℤ) (lam' : OF p), (M.map (emb2 p)).transpose * hzMat p a b lam * (M.map (emb1 p)) = hzMat p a' b' lam' ∧ normOF lam' + a' * b' * (p : ℤ) = normOF lam + a * b * (p : ℤ) ∧ ∀ z₁ z₂ : ℂ, ((M.map (emb1 p)) 1 0 : ℂ) * z₁ + ((M.map (emb1 p)) 1 1 : ℂ) ≠ 0 → ((M.map (emb2 p)) 1 0 : ℂ) * z₂ + ((M.map (emb2 p)) 1 1 : ℂ) ≠ 0 → (hzEq p a b lam (mob (M.map (emb1 p)) z₁) (mob (M.map (emb2 p)) z₂) ↔ hzEq p a' b' lam' z₁ z₂)) ∧ (∀ (a b : ℤ) (lam : OF p) (z₁ : ℂ), 0 < z₁.im → (a ≠ 0 ∨ lam ≠ 0) → let denom : ℂ := (a : ℂ) * (Real.sqrt p : ℂ) * z₁ + (emb1 p lam : ℂ); let z₂ : ℂ := ((emb2 p lam : ℂ) * z₁ - (b : ℂ) * (Real.sqrt p : ℂ)) / denom; denom ≠ 0 ∧ hzEq p a b lam z₁ z₂ ∧ z₂.im = ((normOF lam + a * b * (p : ℤ) : ℤ) : ℝ) * z₁.im / ‖denom‖ ^ 2 ∧ (0 < z₂.im ↔ 0 < normOF lam + a * b * (p : ℤ))) ∧ (normOF (1 : OF p) + 0 * 0 * (p : ℤ) = 1 ∧ ∀ z₁ z₂ : ℂ, hzEq p 0 0 1 z₁ z₂ ↔ z₁ = z₂) ∧ (∀ (a b : ℤ) (lam : OF 5), (normOF lam + a * b * 5) % 5 ≠ 2 ∧ (normOF lam + a * b * 5) % 5 ≠ 3) ∧ ((∃ a b : ℤ, ∃ lam : OF 5, normOF lam + a * b * 5 = 1) ∧ (∃ a b : ℤ, ∃ lam : OF 5, normOF lam + a * b * 5 = 4) ∧ (∃ a b : ℤ, ∃ lam : OF 5, normOF lam + a * b * 5 = 5)) := by sorry

end OMA.S_mo_372439
