import Mathlib

/-!
# Bound for the height of equations defining the singular locus of a variety

Source: https://mathoverflow.net/questions/178860

Fix positive integers `m, n, d`, and let the height of an algebraic number in `ℚ̄` mean its
absolute multiplicative height. For any affine algebraic variety
`V = {x ∈ ℚ̄^n | f_1(x) = ⋯ = f_m(x) = 0}` defined by polynomials `f_1, ..., f_m` of total degree
at most `d` whose coefficients have height at most `H` (without requiring `(f_1, ..., f_m)` to be
radical), do there exist constants `m', d', a, b` depending only on `m, n, d` such that the
singular locus `Sing V` is cut out by polynomials `g_1, ..., g_{m'}` of total degree at most `d'`
whose coefficients have height at most `a * H ^ b`?
-/

namespace OMA.S_mo_178860

/-- The unique primitive integer minimal polynomial of `α ∈ ℚ̄` with positive leading
coefficient. -/
def IsPrimitiveMinPoly (α : AlgebraicClosure ℚ) (P : Polynomial ℤ) : Prop :=
  Polynomial.eval₂ (algebraMap ℤ (AlgebraicClosure ℚ)) α P = 0 ∧
  0 < P.leadingCoeff ∧
  Irreducible P

/-- The absolute multiplicative Weil height `H(α) = M(P_α)^(1 / deg P_α)` of an algebraic number
`α ∈ ℚ̄`, expressed via the Mahler measure of its primitive integer minimal polynomial `P_α`. -/
noncomputable def absMultHeight (α : AlgebraicClosure ℚ) : ℝ :=
  sInf {h : ℝ | ∃ P : Polynomial ℤ,
    IsPrimitiveMinPoly α P ∧
    h = ((P.leadingCoeff : ℝ) *
      (((P.map (algebraMap ℤ ℂ)).roots.map (fun z : ℂ => max 1 ‖z‖)).prod)) ^
        ((1 : ℝ) / (P.natDegree : ℝ))}

/-- The affine algebraic set `{x ∈ ℚ̄^n | f_1(x) = ⋯ = f_m(x) = 0}` cut out by an `m`-tuple of
polynomials in `n` variables over `ℚ̄`. -/
def commonZeroSet {m n : ℕ}
    (f : Fin m → MvPolynomial (Fin n) (AlgebraicClosure ℚ)) :
    Set (Fin n → AlgebraicClosure ℚ) :=
  {x | ∀ i : Fin m, MvPolynomial.eval x (f i) = 0}

/-- The radical vanishing ideal `I(V) ⊆ ℚ̄[x_1, ..., x_n]` of a subset `V ⊆ ℚ̄^n`. -/
noncomputable def vanishingIdeal {n : ℕ} (V : Set (Fin n → AlgebraicClosure ℚ)) :
    Ideal (MvPolynomial (Fin n) (AlgebraicClosure ℚ)) :=
  Ideal.span {h | ∀ x ∈ V, MvPolynomial.eval x h = 0}

/-- The reduced coordinate ring `ℚ̄[V] = ℚ̄[x_1, ..., x_n] ⧸ I(V)`. -/
abbrev CoordRing {n : ℕ} (V : Set (Fin n → AlgebraicClosure ℚ)) : Type :=
  MvPolynomial (Fin n) (AlgebraicClosure ℚ) ⧸ vanishingIdeal V

/-- The maximal ideal of `ℚ̄[V]` corresponding to a point `x ∈ V`. -/
noncomputable def pointIdeal {n : ℕ} (V : Set (Fin n → AlgebraicClosure ℚ))
    (x : Fin n → AlgebraicClosure ℚ) : Ideal (CoordRing V) :=
  Ideal.map (Ideal.Quotient.mk (vanishingIdeal V)) (RingHom.ker (MvPolynomial.eval x))

/-- A local ring `(R, 𝔪, κ)` is regular if it is Noetherian and its Zariski cotangent dimension
`dim_κ (𝔪 / 𝔪²)` equals its Krull dimension. -/
def IsRegularLocalRing (R : Type*) [CommRing R] [IsLocalRing R] : Prop :=
  IsNoetherianRing R ∧
  ((Module.finrank (IsLocalRing.ResidueField R)
    (IsLocalRing.CotangentSpace R) : ℕ) : WithBot ℕ∞) = ringKrullDim R

/-- The singular locus `Sing V` of an affine algebraic variety `V ⊆ ℚ̄^n`: the set of points
`x ∈ V` at which the reduced local ring `𝒪_{V, x}` is not regular. -/
def singularLocus {n : ℕ} (V : Set (Fin n → AlgebraicClosure ℚ)) :
    Set (Fin n → AlgebraicClosure ℚ) :=
  {x | x ∈ V ∧ ∀ (_ : (pointIdeal V x).IsPrime),
    ¬ IsRegularLocalRing (Localization.AtPrime (pointIdeal V x))}

/-- For every triple of positive integers `m, n, d`, there exist constants `m', d', a, b`
depending only on `m, n, d` such that for any `H` and any polynomials `f_1, ..., f_m` in
`ℚ̄[x_1, ..., x_n]` of total degree at most `d` and coefficient height at most `H`, the singular
locus `Sing V` of `V = {x ∈ ℚ̄^n | f_1(x) = ⋯ = f_m(x) = 0}` is defined by polynomials
`g_1, ..., g_{m'}` of total degree at most `d'` and coefficient height at most `a * H ^ b`. -/
theorem main :
    ∀ (m n d : ℕ), 0 < m → 0 < n → 0 < d →
      ∃ (m' d' : ℕ) (a b : ℝ), 0 < m' ∧ 0 < a ∧ 0 ≤ b ∧
        ∀ (H : ℝ) (f : Fin m → MvPolynomial (Fin n) (AlgebraicClosure ℚ)),
          (∀ i : Fin m, (f i).totalDegree ≤ d ∧
            ∀ s : Fin n →₀ ℕ, absMultHeight (MvPolynomial.coeff s (f i)) ≤ H) →
          ∃ g : Fin m' → MvPolynomial (Fin n) (AlgebraicClosure ℚ),
            (∀ j : Fin m', (g j).totalDegree ≤ d' ∧
              ∀ s : Fin n →₀ ℕ, absMultHeight (MvPolynomial.coeff s (g j)) ≤ a * H ^ b) ∧
            singularLocus (commonZeroSet f) = commonZeroSet g := by
  sorry

end OMA.S_mo_178860
