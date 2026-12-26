import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.OrderOfVanishing
import Mathlib.Data.Complex.Basic
import Mathlib.Topology.KrullDimension

/-!
# Self intersection number for special fibers

Source: https://mathoverflow.net/questions/344026

Let `π : X → Y` be a proper morphism of smooth complex algebraic varieties with `dim X = 2n`
and general fibers of dimension `< n`. Assuming `X` (and `Y`) are complete (proper over `ℂ`)
and `F := π⁻¹(p)` is an irreducible and reduced `n`-dimensional scheme-theoretic fiber over a
closed point `p ∈ Y`, is it necessarily true that `F² < 0`?

The self-intersection number `F²` is formalized via Chow's intersection theory (Fulton,
*Intersection Theory*, §§1.3–1.4, Ch. 8): given an `n`-cycle `α = ∑ mᵢ [Vᵢ]` rationally
equivalent to `[F]` (so `[F] - α = ∑ div_{Wⱼ}(rⱼ)` for integral `(n+1)`-dimensional closed
subschemes `Wⱼ ⊆ X` and nonzero `rⱼ ∈ K(Wⱼ)`) such that each integral `n`-dimensional closed
subscheme `Vᵢ` meets `F` properly and transversely (`F ×_X Vᵢ` is finite and smooth of
relative dimension `0` over `Spec ℂ`), the self-intersection number is
`F² = ∑ mᵢ · #(F ×_X Vᵢ)`. By the cycle class map `Aⁿ(X) → H²ⁿ(X, ℤ)` (Fulton, Cor. 19.2),
this coincides with the cup-product pairing `H²ⁿ(X, ℤ) × H²ⁿ(X, ℤ) → H⁴ⁿ(X, ℤ) ≅ ℤ`.
-/

namespace OMA.S_mo_344026

open AlgebraicGeometry CategoryTheory

/-- The base scheme `Spec ℂ`. -/
noncomputable abbrev specC : Scheme.{0} := Spec (CommRingCat.of ℂ)

/-- An integral closed subscheme of dimension `n + 1` together with a nonzero rational function,
defining a principal `n`-cycle `div_W(r)` on `X`. -/
structure PrincipalDatum (X : Scheme.{0}) (n : ℕ) where
  W : Scheme.{0}
  [integral : IsIntegral W]
  [locallyNoetherian : IsLocallyNoetherian W]
  ι : W ⟶ X
  [closedImmersion : IsClosedImmersion ι]
  hdim : topologicalKrullDim W = ((n + 1 : ℕ) : WithBot ℕ∞)
  r : W.functionField
  hr : r ≠ 0

/-- A weighted integral closed subscheme of dimension `n` representing a term `m [V]` of an
`n`-cycle on `X`. -/
structure CycleTerm (X : Scheme.{0}) (n : ℕ) where
  coeff : ℤ
  V : Scheme.{0}
  [integral : IsIntegral V]
  [locallyNoetherian : IsLocallyNoetherian V]
  ι : V ⟶ X
  [closedImmersion : IsClosedImmersion ι]
  hdim : topologicalKrullDim V = (n : WithBot ℕ∞)

/-- Pushforward of the principal divisor `div_W(r)` to `X` along a closed immersion `ι : W ⟶ X`,
evaluated at `x : X` using Mathlib's `Scheme.ord`. -/
noncomputable def pushOrd (X W : Scheme.{0}) [IsIntegral W] [IsLocallyNoetherian W]
    (ι : W ⟶ X) (r : W.functionField) (x : X) : ℤ :=
  open Classical in
  if h : ∃ z : W, ι.base z = x then W.ord r (Classical.choose h) else 0

/-- Coefficient at `x : X` of the fundamental cycle `m [V]` of a `CycleTerm`. -/
noncomputable def termCycle {X : Scheme.{0}} {n : ℕ} (t : CycleTerm X n) (x : X) : ℤ :=
  open Classical in
  if ∃ z : t.V, t.ι.base z = x ∧ IsGenericPoint z Set.univ then t.coeff else 0

/-- Rational equivalence `[F] ~ ∑ mᵢ [Vᵢ]` in `Zₙ(X)` (Fulton, Def. 1.3): the difference
`[F] - ∑ mᵢ [Vᵢ]` equals a finite sum of pushed-forward principal divisors `div_{Wⱼ}(rⱼ)`. -/
def RatEquivToFiber (X : Scheme.{0}) (n : ℕ) (F : Scheme.{0}) (ιF : F ⟶ X)
    (terms : List (CycleTerm X n)) : Prop :=
  open Classical in
  ∃ ps : List (PrincipalDatum X n), ∀ x : X,
    (if ∃ z : F, ιF.base z = x ∧ IsGenericPoint z Set.univ then (1 : ℤ) else 0) -
      (terms.map (fun t => termCycle t x)).sum =
    (ps.map (fun d => @pushOrd X d.W d.integral d.locallyNoetherian d.ι d.r x)).sum

/-- MO 344026: For every proper morphism `π : X → Y` of smooth complete complex algebraic
varieties with `dim X = 2n` (`n ≥ 1`), general fibers of dimension `< n`, and an irreducible
and reduced `n`-dimensional fiber `F = π⁻¹(p)` over a closed point `p ∈ Y`, is `F² < 0`? -/
theorem main :
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (X Y : Scheme.{0}) [IsIntegral X] [IsLocallyNoetherian X]
      [IsIntegral Y] [IsLocallyNoetherian Y]
      (sX : X ⟶ specC) (sY : Y ⟶ specC)
      [IsProper sX] [SmoothOfRelativeDimension (2 * n) sX]
      [IsProper sY] [Smooth sY]
      (π : X ⟶ Y) [IsProper π],
      π ≫ sY = sX →
      topologicalKrullDim X = ((2 * n : ℕ) : WithBot ℕ∞) →
      (∃ U : Y.Opens, Dense (U : Set Y) ∧
        ∀ q : Y, q ∈ U → topologicalKrullDim (π.fiber q) < (n : WithBot ℕ∞)) →
      ∀ (p : Y), IsClosed ({p} : Set Y) →
      ∀ [IsIntegral (π.fiber p)] [IsLocallyNoetherian (π.fiber p)],
        topologicalKrullDim (π.fiber p) = (n : WithBot ℕ∞) →
      ∀ (terms : List (CycleTerm X n)),
        RatEquivToFiber X n (π.fiber p) (π.fiberι p) terms →
        (∀ t ∈ terms,
          SmoothOfRelativeDimension 0
            (Limits.pullback.fst (π.fiberι p) t.ι ≫ π.fiberι p ≫ sX) ∧
          Finite (Limits.pullback (π.fiberι p) t.ι : Scheme.{0})) →
        (terms.map (fun t => t.coeff *
          (Nat.card (Limits.pullback (π.fiberι p) t.ι : Scheme.{0}).carrier : ℤ))).sum < 0 := by
  sorry

end OMA.S_mo_344026
