import Mathlib

/-!
# Strong Tate conjecture over finite fields

Source: https://arxiv.org/abs/math/9801017 (B. Kahn, A sheaf-theoretic reformulation of the Tate
conjecture), as posed at https://lefttosolve.com/p/strong-tate-conjecture-over-finite-fields.
The prediction goes back to J. Tate, Algebraic cycles and poles of zeta functions (1965).
Credit: @Pampasgras

Let `X` be a smooth projective geometrically integral variety of dimension `d` over a finite field
`k = 𝔽_q`, and `0 ≤ r ≤ d`. The conjecture says that the order of the pole of

  `Z(X, t) = exp (∑_{m ≥ 1} #X(𝔽_{q^m}) t^m / m)`

at `t = q^{-r}` (zero if `Z(X, t)` is regular there) is the dimension of `N^r(X)_ℚ`, the space of
cycles of codimension `r` with rational coefficients modulo numerical equivalence. The source asks to
prove or disprove this; `main` states it, for all `k`, `X` and `r`. Kahn's introduction has it over the
prime field, with `ζ(X, s) = Z(X, p^{-s})` and the pole at `s = r`.

## Conventions

* Varieties are Mathlib schemes. `X` comes with `f : X ⟶ Spec k`. Smooth of relative dimension `d` and
  geometrically integral are the Mathlib classes. Projective means that `X` is a closed subscheme
  of some `ℙ^N_k = Proj k[x_0, …, x_N]`, over `Spec k`. `d` is the dimension of `X`, because `X` is
  not empty. The universe is `Type`: every such `k` and `X` has an isomorphic copy there.
* Point counts. `#X(K)` is the number of morphisms `Spec K ⟶ X` over `Spec k`, where `K` is the
  extension of `k` of degree `m`.
* The zeta function is a power series over `ℚ`, and a pole cannot be read off from a power series.
  So `main` says that `Z(X, t) = P / Q` for coprime polynomials `P`, `Q` over `ℚ`, and that `q^{-r}`
  is a root of `Q` of the right multiplicity. Since `P` and `Q` are coprime, this multiplicity is
  the order of the pole, and it is zero when `Z(X, t)` is regular at `q^{-r}`. So the rationality of
  `Z(X, t)` is part of the conclusion. This adds nothing to the conjecture, because it is a theorem
  (Dwork, for every variety over a finite field), and `P` and `Q` are unique up to a constant.
* Cycles. An integral closed subscheme of codimension `r` is given by its generic point `x`, a point
  with `dim 𝒪_{X,x} = r`. Cycles are finite formal sums of these with coefficients in `ℚ`.
* Intersection numbers. If `V` and `W` have codimensions `r` and `s = d - r` and meet in closed
  points only, then the degree of `V · W` is the sum over `z ∈ V ∩ W` of `[κ(z) : k]` times Serre's
  multiplicity `∑_i (-1)^i length Tor_i(𝒪_z / p_V, 𝒪_z / p_W)` over `𝒪_z = 𝒪_{X,z}` (Serre, Local
  Algebra, Chapter V; Fulton, Intersection Theory, Section 20.4; Stacks project, Tag 0AZR). The
  sum stops at `i = d`, because `𝒪_z` is a regular local ring of dimension `d`.
* Numerical equivalence. A cycle `Z` of codimension `r` is numerically equivalent to zero if `Z · W`
  has degree `0` for every cycle `W` of codimension `s`. Here this is required only for the integral
  `W` that meet every component of `Z` in closed points only, where the formula above gives
  `Z · W`. This is the same condition, also over a finite field, because the coefficients are
  rational. Proof: let `W` be any integral closed subscheme of codimension `s`. By the moving lemma
  over the algebraic closure of `k` (Stacks project, Lemma 43.24.3, Tag 0B1U, for nonsingular
  projective varieties over an algebraically closed field of any characteristic), the base change of
  `W` is rationally equivalent to a cycle that meets the base change of every component of `Z`
  properly. This cycle and the equivalence are defined over a finite extension `K / k`, of degree
  `m` say. So there is a cycle `W'` on `X_K` with these two properties. Push it forward along the
  finite morphism `π : X_K ⟶ X`. Since `π_* π^* W = m W`, the cycle `π_* W'` is rationally
  equivalent to `m W`. Its components meet every component `V` of `Z` in closed points only, because
  `π(T) ∩ V = π(T ∩ π⁻¹ V)`. So `m deg (Z · W) = deg (Z · π_* W') = 0`, and `m` can be divided out.
* The cycles that are numerically equivalent to zero form a subspace, by the previous point. That is
  not visible from the definition, so the quotient is taken by the subspace they span, which is the
  same. `N^r(X)_ℚ` has finite dimension, so `finrank` is its dimension: `deg (Z · W)` depends only on
  the class of `W` in the `ℓ`-adic cohomology of `X`, a finite-dimensional space, so finitely many
  `W` decide whether `Z` is numerically equivalent to zero.
* `r` and `s` are natural numbers with `r + s = d`. This is the range `0 ≤ r ≤ d` without
  truncated subtraction.
-/

namespace OMA.S_strong_tate_conjecture_over_finite_fields

open CategoryTheory AlgebraicGeometry

/-! ### Projective varieties over a field -/

/-- The standard grading of `k[x_0, …, x_N]`. -/
abbrev Grading (k : Type) [Field k] (N : ℕ) : ℕ → Submodule k (MvPolynomial (Fin (N + 1)) k) :=
  MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k

noncomputable local instance grading (k : Type) [Field k] (N : ℕ) : GradedAlgebra (Grading k N) :=
  MvPolynomial.gradedAlgebra

/-- Projective space `ℙ^N_k = Proj k[x_0, …, x_N]`. -/
noncomputable def projectiveSpace (k : Type) [Field k] (N : ℕ) : Scheme :=
  Proj (Grading k N)

/-- The structure morphism `ℙ^N_k ⟶ Spec k`. -/
noncomputable def projectiveSpaceStructure (k : Type) [Field k] (N : ℕ) :
    projectiveSpace k N ⟶ Spec (CommRingCat.of k) :=
  Proj.toSpecZero (Grading k N) ≫
    Spec.map (CommRingCat.ofHom (algebraMap k (Grading k N 0)))

/-- `X` is projective over `k`: it is a closed subscheme of some `ℙ^N_k`, over `Spec k`. -/
def IsProjective {k : Type} [Field k] {X : Scheme} (f : X ⟶ Spec (CommRingCat.of k)) : Prop :=
  ∃ (N : ℕ) (i : X ⟶ projectiveSpace k N),
    IsClosedImmersion i ∧ i ≫ projectiveSpaceStructure k N = f

/-! ### The zeta function -/

/-- `#X(K)` for the extension `K` of degree `m ≥ 1` of the finite field `k`: the number of morphisms
`Spec K ⟶ X` over `Spec k`. -/
noncomputable def pointCount {k : Type} [Field k] [Finite k] {X : Scheme}
    (f : X ⟶ Spec (CommRingCat.of k)) (m : ℕ) [NeZero m] : ℕ :=
  haveI : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k (ringChar k)⟩
  Nat.card {g : Spec (CommRingCat.of (FiniteField.Extension k (ringChar k) m)) ⟶ X //
    g ≫ f = Spec.map (CommRingCat.ofHom
      (algebraMap k (FiniteField.Extension k (ringChar k) m)))}

/-- The zeta function `Z(X, t) = exp (∑_{m ≥ 1} #X(𝔽_{q^m}) t^m / m)` as a power series. -/
noncomputable def zeta {k : Type} [Field k] [Finite k] {X : Scheme}
    (f : X ⟶ Spec (CommRingCat.of k)) : PowerSeries ℚ :=
  (PowerSeries.exp ℚ).subst (PowerSeries.mk fun m =>
    if hm : m = 0 then (0 : ℚ) else
      haveI : NeZero m := ⟨hm⟩
      (pointCount f m : ℚ) / (m : ℚ))

/-! ### Cycles and numerical equivalence -/

/-- The integral closed subschemes of codimension `r` of `X`, given by their generic points: the
points whose local ring has dimension `r`. -/
def CodimPoint (X : Scheme) (r : ℕ) : Type :=
  {x : X // ringKrullDim (X.presheaf.stalk x) = r}

/-- Cycles of codimension `r` with rational coefficients. -/
abbrev Cycle (X : Scheme) (r : ℕ) : Type := CodimPoint X r →₀ ℚ

/-- If `x` specializes to `z`, the prime ideal of the local ring `𝒪_{X,z}` that defines the
closure of `x` near `z`. -/
noncomputable def primeAt (X : Scheme) {x z : X} (h : x ⤳ z) : Ideal (X.presheaf.stalk z) :=
  (IsLocalRing.maximalIdeal (X.presheaf.stalk x)).comap (X.presheaf.stalkSpecializes h).hom

/-- Serre's intersection multiplicity `∑_{i = 0}^d (-1)^i length_A Tor_i^A(A / p, A / q)`. -/
noncomputable def serreMultiplicity (A : Type) [CommRing A] (p q : Ideal A) (d : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (d + 1), (-1) ^ i *
    ((Module.length A (((Tor (ModuleCat A) i).obj (ModuleCat.of A (A ⧸ p))).obj
      (ModuleCat.of A (A ⧸ q)))).toNat : ℤ)

/-- The closures of `x` and `y` meet in closed points only. -/
def MeetProperly {X : Scheme} (x y : X) : Prop :=
  ∀ z : X, x ⤳ z → y ⤳ z → IsClosed ({z} : Set X)

/-- The degree of the intersection of the closures `V` of `x` and `W` of `y`, when these meet in
closed points only: the sum over `z ∈ V ∩ W` of the multiplicity at `z` times `[κ(z) : k]`. -/
noncomputable def intersectionNumber {k : Type} [Field k] {X : Scheme}
    (f : X ⟶ Spec (CommRingCat.of k)) (d : ℕ) (x y : X) : ℤ :=
  ∑ᶠ z : {z : X // x ⤳ z ∧ y ⤳ z},
    serreMultiplicity (X.presheaf.stalk z.1) (primeAt X z.2.1) (primeAt X z.2.2) d *
      (f.residueDegree z.1 : ℤ)

/-- `Z`, of codimension `r` in `X` of dimension `d = r + s`, is numerically equivalent to zero:
it has intersection number `0` with every integral `W` of codimension `s` that meets every
component of `Z` properly. -/
def IsNumericallyTrivial {k : Type} [Field k] {X : Scheme} (f : X ⟶ Spec (CommRingCat.of k))
    (r s : ℕ) (Z : Cycle X r) : Prop :=
  ∀ y : CodimPoint X s, (∀ x ∈ Z.support, MeetProperly x.1 y.1) →
    Z.sum (fun x a => a * (intersectionNumber f (r + s) x.1 y.1 : ℚ)) = 0

/-- `N^r(X)_ℚ`: cycles of codimension `r` modulo numerical equivalence, `dim X = r + s`. -/
abbrev NumericalGroup {k : Type} [Field k] {X : Scheme} (f : X ⟶ Spec (CommRingCat.of k))
    (r s : ℕ) : Type :=
  Cycle X r ⧸ Submodule.span ℚ {Z : Cycle X r | IsNumericallyTrivial f r s Z}

/-- **Strong Tate conjecture.** For every finite field `k` with `q` elements, every smooth projective
geometrically integral `X` of dimension `d` over `k`, and all `r + s = d`: `Z(X, t)` is a rational
function `P / Q` in lowest terms, and the multiplicity of `q^{-r}` as a root of `Q`, which is the order
of the pole of `Z(X, t)` there, equals `dim_ℚ N^r(X)_ℚ`. -/
theorem main :
    ∀ (k : Type) [Field k] [Finite k] (X : Scheme) (f : X ⟶ Spec (CommRingCat.of k)) (d : ℕ),
      SmoothOfRelativeDimension d f → GeometricallyIntegral f → IsProjective f →
      ∀ r s : ℕ, r + s = d →
        ∃ P Q : Polynomial ℚ, IsCoprime P Q ∧ Q ≠ 0 ∧
          (Q : PowerSeries ℚ) * zeta f = (P : PowerSeries ℚ) ∧
          Q.rootMultiplicity (((Nat.card k : ℚ) ^ r)⁻¹) =
            Module.finrank ℚ (NumericalGroup f r s) := by
  sorry

end OMA.S_strong_tate_conjecture_over_finite_fields
