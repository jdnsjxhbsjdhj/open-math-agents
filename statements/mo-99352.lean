import Mathlib

/-!
# Important open questions in the field of Tropical geometry (Question 7: When does tropicalization commute with intersection?)

Source: https://mathoverflow.net/questions/99352/important-open-questions-in-the-field-of-tropical-geometry
Reference: Question 7 in "Ten Questions in Tropical Geometry" (cited in the accepted answer):
"When does tropicalization commute with intersection?"

We formalize four fundamental structural results on when tropicalization commutes with
intersection for varieties in the algebraic torus `(Kˣ)ⁿ` over a non-Archimedean valued field `(K, v)`:
1. Universal inclusion: `trop(V ∩ W) ⊆ trop(V) ∩ trop(W)`.
2. Fundamental tropical hypersurface inclusion: `trop(Vˣ(f)) ⊆ Trop(f)`.
3. General failure of commutation: there exist a non-Archimedean valuation on `ℚ` (the 2-adic
   valuation) and two linear polynomials `f, g ∈ ℚ[X₀, X₁]` such that
   `trop(Vˣ(f) ∩ Vˣ(g)) ≠ trop(Vˣ(f)) ∩ trop(Vˣ(g))`.
4. Sufficient tropical transversality criterion (2D Tropical Bézout / Cramer theorem): for any
   two linear forms `a₁ X₀ + b₁ X₁ - c₁` and `a₂ X₀ + b₂ X₁ - c₂` with nonzero coefficients
   whose three `2 × 2` minors have no valuation cancellation, tropicalization commutes with
   intersection, equals `Trop(f) ∩ Trop(g)`, and is a singleton.
-/

namespace OMA.S_mo_99352

/-- An additive integer-valued non-Archimedean valuation on a field `K`. -/
structure AdditiveValuation (K : Type*) [Field K] where
  val : K → WithTop ℤ
  val_zero : val 0 = ⊤
  val_eq_top_iff : ∀ x, val x = ⊤ ↔ x = 0
  val_mul : ∀ x y, val (x * y) = val x + val y
  val_add : ∀ x y, min (val x) (val y) ≤ val (x + y)

/-- The vanishing locus of a polynomial `f` inside the algebraic torus `(Kˣ)ⁿ`. -/
def torusZeroSet {K : Type*} [Field K] {n : ℕ} (f : MvPolynomial (Fin n) K) :
    Set (Fin n → K) :=
  {x | (∀ i, x i ≠ 0) ∧ MvPolynomial.eval x f = 0}

/-- The tropicalization of a subset `V ⊆ (Kˣ)ⁿ` under coordinatewise valuation `v`. -/
def tropicalize {K : Type*} [Field K] {n : ℕ} (v : AdditiveValuation K)
    (V : Set (Fin n → K)) : Set (Fin n → ℤ) :=
  {w | ∃ x ∈ V, ∀ i, v.val (x i) = (w i : WithTop ℤ)}

/-- The valuation of the `α`-term of `f` evaluated at tropical coordinates `w : Fin n → ℤ`. -/
def tropTerm {K : Type*} [Field K] {n : ℕ} (v : AdditiveValuation K)
    (f : MvPolynomial (Fin n) K) (w : Fin n → ℤ) (α : Fin n →₀ ℕ) : WithTop ℤ :=
  v.val (f.coeff α) + ((∑ i : Fin n, (α i : ℤ) * w i : ℤ) : WithTop ℤ)

/-- The tropical hypersurface `Trop(f)`: points `w ∈ ℤⁿ` where the minimum of
`v(c_α) + ⟨α, w⟩` over `α ∈ supp(f)` is attained at least twice (or `Set.univ` if `f = 0`). -/
def tropHyp {K : Type*} [Field K] {n : ℕ} (v : AdditiveValuation K)
    (f : MvPolynomial (Fin n) K) : Set (Fin n → ℤ) :=
  {w | f = 0 ∨ ∃ α ∈ f.support, ∃ β ∈ f.support, α ≠ β ∧
    tropTerm v f w α = tropTerm v f w β ∧
    ∀ γ ∈ f.support, tropTerm v f w α ≤ tropTerm v f w γ}

/-- The bivariate linear polynomial `a X₀ + b X₁ - c ∈ K[X₀, X₁]`. -/
noncomputable def linearPoly2 {K : Type*} [Field K] (a b c : K) : MvPolynomial (Fin 2) K :=
  MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1 - MvPolynomial.C c

theorem main :
    (∀ (K : Type) [Field K] (v : AdditiveValuation K) (n : ℕ) (V W : Set (Fin n → K)),
      tropicalize v (V ∩ W) ⊆ tropicalize v V ∩ tropicalize v W) ∧
    (∀ (K : Type) [Field K] (v : AdditiveValuation K) (n : ℕ) (f : MvPolynomial (Fin n) K),
      tropicalize v (torusZeroSet f) ⊆ tropHyp v f) ∧
    (∃ (v : AdditiveValuation ℚ) (f g : MvPolynomial (Fin 2) ℚ),
      tropicalize v (torusZeroSet f ∩ torusZeroSet g) ≠
        tropicalize v (torusZeroSet f) ∩ tropicalize v (torusZeroSet g)) ∧
    (∀ (K : Type) [Field K] (v : AdditiveValuation K)
      (a₁ b₁ c₁ a₂ b₂ c₂ : K),
      a₁ ≠ 0 → b₁ ≠ 0 → c₁ ≠ 0 → a₂ ≠ 0 → b₂ ≠ 0 → c₂ ≠ 0 →
      v.val (a₁ * b₂) ≠ v.val (a₂ * b₁) →
      v.val (c₁ * b₂) ≠ v.val (c₂ * b₁) →
      v.val (a₁ * c₂) ≠ v.val (a₂ * c₁) →
      let f := linearPoly2 a₁ b₁ c₁
      let g := linearPoly2 a₂ b₂ c₂
      tropicalize v (torusZeroSet f ∩ torusZeroSet g) =
        tropicalize v (torusZeroSet f) ∩ tropicalize v (torusZeroSet g) ∧
      tropicalize v (torusZeroSet f ∩ torusZeroSet g) =
        tropHyp v f ∩ tropHyp v g ∧
      ∃! w : Fin 2 → ℤ, w ∈ tropHyp v f ∩ tropHyp v g) := by
  sorry

end OMA.S_mo_99352
