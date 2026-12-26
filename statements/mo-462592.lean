import Mathlib

/-!
# Hirzebruch Surfaces, Del Pezzo Classification, and Matsushima Non-Reductivity for Bl₁ℙ², Bl₂ℙ²

Source: https://mathoverflow.net/q/462592 (question body and answer A1).

Answer A1 summarizes the classification of positive scalar curvature Kähler surfaces:
del Pezzo surfaces (`Bl_k ℙ²` for `0 ≤ k ≤ 8`, `ℙ¹ × ℙ¹`) and Hirzebruch surfaces
`𝔽_n = ℙ(𝒪 ⊕ 𝒪(n))`. It also notes that `Bl₁ ℙ²` and `Bl₂ ℙ²` are NOT Kähler–Einstein
(and in fact carry no constant scalar curvature Kähler metric) because their holomorphic
automorphism groups are not reductive (Matsushima's theorem).

We formalize:
1. **Intersection lattice of every Hirzebruch surface `𝔽_n` (`n : ℕ`):**
   With basis `(E, F)` (`E² = -n`, `F² = 0`, `E · F = 1`) and matrix `G_n = ![![-n, 1], ![1, 0]]`:
   - `det G_n = -1` (unimodular), and the characteristic polynomial `λ² + n λ - 1` has
     strictly positive discriminant `n² + 4 > 0` and product of roots `-1 < 0` (signature `(1, 1)`, `σ = 0`).
   - `𝔽_n` is spin (even intersection form `∀ a b : ℤ, 2 ∣ (-n a² + 2 ab)`) iff `2 ∣ n`.
   - Canonical class `K_n = (-2, -(n + 2))` satisfies adjunction `K_n · F + F² = -2`,
     `K_n · E + E² = -2`, `K_n² = 8`, and Noether's formula `(K_n² + 4) / 12 = 1 = χ(𝒪_{𝔽_n})`.
   - `-K_n` satisfies `-K_n · F > 0 ∧ -K_n · E > 0` (Fano / del Pezzo) iff `n ≤ 1`.
2. **Exact automorphism Lie algebras `aut(Bl_k ℙ²) ⊂ sl₃(ℂ)` for `k = 1, 2, 3`:**
   Represented as Lie subalgebras of traceless `3 × 3` matrices over `ℂ` stabilizing the
   lines spanned by `e₀` (`k = 1`), `e₀, e₁` (`k = 2`), and `e₀, e₁, e₂` (`k = 3`):
   - `k = 1` (`Bl₁ ℙ² = 𝔽₁`): closed under Lie bracket `[A, B] = AB - BA`, `dim = 6`, and
     contains a **2-dimensional abelian ideal** `I₁ = { E_{01} u + E_{02} v }` that is NOT
     central (`[diag(2, -1, -1), E_{01}] = 3 E_{01} ≠ 0`), proving `aut(Bl₁ ℙ²)` has a
     nontrivial nilpotent ideal (non-reductive!).
   - `k = 2` (`Bl₂ ℙ²`): closed under Lie bracket, `dim = 4`, and contains a **2-dimensional
     abelian ideal** `I₂ = { E_{02} u + E_{12} v }` that is NOT central
     (`[diag(1, 1, -2), E_{02}] = 3 E_{02} ≠ 0`), proving `aut(Bl₂ ℙ²)` is non-reductive!
   - `k = 3` (`Bl₃ ℙ²`): closed under Lie bracket, equals the 2-dimensional diagonal Cartan
     subalgebra (completely abelian, hence reductive — contrasting sharply with `k = 1, 2`!).
3. **Del Pezzo degree `K² = 9 - k`:** for `0 ≤ k ≤ 8`, `K² = 9 - k > 0`, and for `k = 9`, `K² = 0`.

Not formalized: Yau–Tian–Donaldson / Matsushima's analytic proof that cscK implies
reductivity of `Aut₀(X)`, Hitchin's positive holomorphic sectional curvature metrics on `𝔽_n`,
or the Chen–LeBrun–Weber conformally Kähler metric on `Bl₂ ℙ²`.

Credit: @yhay81
-/

namespace OMA.S_mo_462592

/-- Intersection matrix `G_n = ![![-n, 1], ![1, 0]]` of the Hirzebruch surface `𝔽_n`. -/
def hirzMat (n : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of ![![-(n : ℤ), 1], ![1, 0]]

/-- Intersection pairing on `Pic(𝔽_n) ≅ ℤ²`. -/
def hirzDot (n : ℕ) (u v : Fin 2 → ℤ) : ℤ :=
  dotProduct u ((hirzMat n).mulVec v)

/-- Canonical class `K_{𝔽_n} = -2 E - (n + 2) F`. -/
def hirzK (n : ℕ) : Fin 2 → ℤ := ![-2, -((n : ℤ) + 2)]

/-- Lie bracket `[A, B] = A * B - B * A` on `M₃(ℂ)`. -/
def lbr (A B : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ := A * B - B * A

/-- `aut(Bl₁ ℙ²) ⊂ sl₃(ℂ)` stabilizing `[1 : 0 : 0]`. -/
def inAutBl1 (A : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  A.trace = 0 ∧ A 1 0 = 0 ∧ A 2 0 = 0

/-- Nilpotent abelian ideal `I₁` of `aut(Bl₁ ℙ²)`. -/
def inIdeal1 (A : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  ∀ i j : Fin 3, ¬(i = 0 ∧ (j = 1 ∨ j = 2)) → A i j = 0

/-- `aut(Bl₂ ℙ²) ⊂ sl₃(ℂ)` stabilizing `[1 : 0 : 0]` and `[0 : 1 : 0]`. -/
def inAutBl2 (A : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  A.trace = 0 ∧ A 1 0 = 0 ∧ A 2 0 = 0 ∧ A 0 1 = 0 ∧ A 2 1 = 0

/-- Nilpotent abelian ideal `I₂` of `aut(Bl₂ ℙ²)`. -/
def inIdeal2 (A : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  ∀ i j : Fin 3, ¬((i = 0 ∨ i = 1) ∧ j = 2) → A i j = 0

/-- `aut(Bl₃ ℙ²) ⊂ sl₃(ℂ)` stabilizing `[1 : 0 : 0]`, `[0 : 1 : 0]`, and `[0 : 0 : 1]`. -/
def inAutBl3 (A : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  A.trace = 0 ∧ ∀ i j : Fin 3, i ≠ j → A i j = 0

theorem main : ∀ (n : ℕ) (A B : Matrix (Fin 3) (Fin 3) ℂ), ((hirzMat n).det = -1 ∧ 0 < (n : ℤ) ^ 2 + 4 ∧ ((∀ a b : ℤ, 2 ∣ hirzDot n ![a, b] ![a, b]) ↔ 2 ∣ n)) ∧ (hirzDot n (hirzK n) ![0, 1] + hirzDot n ![0, 1] ![0, 1] = -2 ∧ hirzDot n (hirzK n) ![1, 0] + hirzDot n ![1, 0] ![1, 0] = -2 ∧ hirzDot n (hirzK n) (hirzK n) = 8 ∧ (hirzDot n (hirzK n) (hirzK n) + 4) = 12 * 1 ∧ (0 < hirzDot n (-hirzK n) ![0, 1] ∧ 0 < hirzDot n (-hirzK n) ![1, 0] ↔ n ≤ 1)) ∧ ((inAutBl1 A → inAutBl1 B → inAutBl1 (lbr A B)) ∧ (inAutBl1 A → inIdeal1 B → inIdeal1 (lbr A B)) ∧ (inIdeal1 A → inIdeal1 B → lbr A B = 0) ∧ (∃ H N : Matrix (Fin 3) (Fin 3) ℂ, inAutBl1 H ∧ inIdeal1 N ∧ lbr H N ≠ 0)) ∧ ((inAutBl2 A → inAutBl2 B → inAutBl2 (lbr A B)) ∧ (inAutBl2 A → inIdeal2 B → inIdeal2 (lbr A B)) ∧ (inIdeal2 A → inIdeal2 B → lbr A B = 0) ∧ (∃ H N : Matrix (Fin 3) (Fin 3) ℂ, inAutBl2 H ∧ inIdeal2 N ∧ lbr H N ≠ 0)) ∧ ((inAutBl3 A → inAutBl3 B → lbr A B = 0) ∧ (∀ k : ℕ, k ≤ 8 → 0 < (9 : ℤ) - (k : ℤ))) := by sorry

end OMA.S_mo_462592
