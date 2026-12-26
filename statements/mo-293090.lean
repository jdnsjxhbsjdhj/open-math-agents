import Mathlib

/-!
# Failure of periodic cyclic homology to commute with filtered colimits

Source: https://mathoverflow.net/questions/293090

Formalizes the main concrete question of MathOverflow 293090: exhibit an explicit
(non-pathological) filtered colimit `A_inf = colim_n A_n` of finitely presented
commutative `ℂ`-algebras (each a 1-object dg-category concentrated in degree 0)
for which periodic cyclic homology `HP` (and negative cyclic homology `HC⁻`, which
agrees with `HP` in degree 0 for algebras in degree 0) fails to commute with
filtered colimits (`HP ≄ HP^{flt}`), and for which the canonical map from the
polynomial (direct-sum) `S¹`-invariants `(V[u], b + uB)` to the power-series
(product) `S¹`-invariants `(V[[u]], b + uB)` fails to be surjective in degree 0.
-/

namespace OMA.S_mo_293090

open scoped TensorProduct

/-- The `(n + 1)`-fold tensor power `R ⊗[ℂ] ⋯ ⊗[ℂ] R` bundled as a `ℂ`-module. -/
noncomputable def TensorPowMod (R : Type) [CommRing R] [Algebra ℂ R] : ℕ → ModuleCat.{0} ℂ
  | 0 => ModuleCat.of ℂ R
  | n + 1 => ModuleCat.of ℂ ((TensorPowMod R n : Type) ⊗[ℂ] R)

/-- Underlying type of the `(n + 1)`-fold tensor power `R ⊗[ℂ] ⋯ ⊗[ℂ] R` in degree `n`. -/
abbrev TensorPow (R : Type) [CommRing R] [Algebra ℂ R] (n : ℕ) : Type :=
  (TensorPowMod R n : Type)

/-- Multiply a scalar element of `R` onto the 0-th tensor factor of `TensorPow R n`. -/
noncomputable def mulFront (R : Type) [CommRing R] [Algebra ℂ R] :
    (n : ℕ) → R ⊗[ℂ] TensorPow R n →ₗ[ℂ] TensorPow R n
  | 0 => LinearMap.mul' ℂ R
  | n + 1 =>
      ((mulFront R n).rTensor R).comp
        (TensorProduct.assoc ℂ R (TensorPow R n) R).symm.toLinearMap

/-- Prepend a factor of `R` at the 0-th position of `TensorPow R n`. -/
noncomputable def pushFront (R : Type) [CommRing R] [Algebra ℂ R] :
    (n : ℕ) → R ⊗[ℂ] TensorPow R n →ₗ[ℂ] TensorPow R (n + 1)
  | 0 => LinearMap.id
  | n + 1 =>
      ((pushFront R n).rTensor R).comp
        (TensorProduct.assoc ℂ R (TensorPow R n) R).symm.toLinearMap

/-- Inner Hochschild face map `d_i` (`0 ≤ i ≤ n`) multiplying factors `i` and `i + 1`. -/
noncomputable def innerFace (R : Type) [CommRing R] [Algebra ℂ R] :
    (n : ℕ) → Fin (n + 1) → TensorPow R (n + 1) →ₗ[ℂ] TensorPow R n
  | 0, _ => LinearMap.mul' ℂ R
  | n + 1, i =>
      if h : i.val = n + 1 then
        (LinearMap.mul' ℂ R).lTensor (TensorPow R n) ∘ₗ
          (TensorProduct.assoc ℂ (TensorPow R n) R R).toLinearMap
      else
        (innerFace R n ⟨i.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) h⟩).rTensor R

/-- Final Hochschild face map `d_{n+1}` multiplying the last factor onto the 0-th factor. -/
noncomputable def lastFace (R : Type) [CommRing R] [Algebra ℂ R] (n : ℕ) :
    TensorPow R (n + 1) →ₗ[ℂ] TensorPow R n :=
  (mulFront R n).comp (TensorProduct.comm ℂ (TensorPow R n) R).toLinearMap

/-- Hochschild boundary `b : C_{n+1}(R) → C_n(R)`. -/
noncomputable def hochschildB (R : Type) [CommRing R] [Algebra ℂ R] (n : ℕ) :
    TensorPow R (n + 1) →ₗ[ℂ] TensorPow R n :=
  (∑ i : Fin (n + 1), (-1 : ℂ) ^ i.val • innerFace R n i) +
    (-1 : ℂ) ^ (n + 1) • lastFace R n

/-- Cyclic shift `a₀ ⊗ ⋯ ⊗ a_n ↦ a_n ⊗ a₀ ⊗ ⋯ ⊗ a_{n-1}` on `TensorPow R n`. -/
noncomputable def cyclicShift (R : Type) [CommRing R] [Algebra ℂ R] :
    (n : ℕ) → TensorPow R n →ₗ[ℂ] TensorPow R n
  | 0 => LinearMap.id
  | n + 1 => (pushFront R n).comp (TensorProduct.comm ℂ (TensorPow R n) R).toLinearMap

/-- Prepend `1 ∈ R` at the 0-th tensor slot: `x ↦ 1 ⊗ x`. -/
noncomputable def insertOne (R : Type) [CommRing R] [Algebra ℂ R] (n : ℕ) :
    TensorPow R n →ₗ[ℂ] TensorPow R (n + 1) :=
  (pushFront R n).comp (TensorProduct.mk ℂ R (TensorPow R n) 1)

/-- Normalized Connes boundary `B : C_n(R) → C_{n+1}(R)` (lifted to `TensorPow`). -/
noncomputable def connesB (R : Type) [CommRing R] [Algebra ℂ R] (n : ℕ) :
    TensorPow R n →ₗ[ℂ] TensorPow R (n + 1) :=
  ∑ i : Fin (n + 1), (-1 : ℂ) ^ (n * i.val) • (insertOne R n).comp ((cyclicShift R n) ^ i.val)

/-- Degenerate submodule of `TensorPow R n`: spanned by pure tensors with `1` in some
slot `1 ≤ i ≤ n`, whose quotient is the normalized Hochschild chain space `C̄_n(R)`. -/
noncomputable def degenSubmodule (R : Type) [CommRing R] [Algebra ℂ R] :
    (n : ℕ) → Submodule ℂ (TensorPow R n)
  | 0 => ⊥
  | n + 1 =>
      LinearMap.range ((degenSubmodule R n).subtype.rTensor R) ⊔
        LinearMap.range ((TensorProduct.mk ℂ (TensorPow R n) R).flip 1)

/-- Functorial map on `TensorPow` induced by a `ℂ`-algebra homomorphism. -/
noncomputable def algMapTensor {R S : Type} [CommRing R] [Algebra ℂ R]
    [CommRing S] [Algebra ℂ S] (f : R →ₐ[ℂ] S) :
    (n : ℕ) → TensorPow R n →ₗ[ℂ] TensorPow S n
  | 0 => f.toLinearMap
  | n + 1 => TensorProduct.map (algMapTensor f n) f.toLinearMap

/-- Even-degree periodic (and negative) cyclic cochains `∏_{r ≥ 0} C_{2r}(R)`. -/
abbrev CP0 (R : Type) [CommRing R] [Algebra ℂ R] : Type :=
  ∀ r : ℕ, TensorPow R (2 * r)

/-- Odd-degree periodic (and negative) cyclic cochains `∏_{r ≥ 0} C_{2r+1}(R)`. -/
abbrev CP1 (R : Type) [CommRing R] [Algebra ℂ R] : Type :=
  ∀ r : ℕ, TensorPow R (2 * r + 1)

/-- Even-to-odd periodic cyclic differential `(d₀ x)_r = b(x_{r+1}) + B(x_r)`. -/
noncomputable def cpD0 (R : Type) [CommRing R] [Algebra ℂ R] :
    CP0 R →ₗ[ℂ] CP1 R :=
  LinearMap.pi fun r =>
    (hochschildB R (2 * r + 1)).comp (LinearMap.proj (r + 1)) +
      (connesB R (2 * r)).comp (LinearMap.proj r)

/-- Odd-to-even periodic cyclic differential `(d₁ y)_0 = b(y_0)`,
`(d₁ y)_{r+1} = b(y_{r+1}) + B(y_r)`. -/
noncomputable def cpD1 (R : Type) [CommRing R] [Algebra ℂ R] :
    CP1 R →ₗ[ℂ] CP0 R :=
  LinearMap.pi fun r =>
    match r with
    | 0 => (hochschildB R 0).comp (LinearMap.proj 0)
    | r + 1 =>
        (hochschildB R (2 * r + 2)).comp (LinearMap.proj (r + 1)) +
          (connesB R (2 * r + 1)).comp (LinearMap.proj r)

/-- Coordinatewise degenerate submodule of `CP0 R`. -/
noncomputable def cpDegen0 (R : Type) [CommRing R] [Algebra ℂ R] : Submodule ℂ (CP0 R) :=
  Submodule.pi Set.univ fun r => degenSubmodule R (2 * r)

/-- Coordinatewise degenerate submodule of `CP1 R`. -/
noncomputable def cpDegen1 (R : Type) [CommRing R] [Algebra ℂ R] : Submodule ℂ (CP1 R) :=
  Submodule.pi Set.univ fun r => degenSubmodule R (2 * r + 1)

/-- Cycles in the normalized degree-0 periodic cyclic complex `C̄P_0(R)`. -/
noncomputable def cp0Cycles (R : Type) [CommRing R] [Algebra ℂ R] : Submodule ℂ (CP0 R) :=
  (cpDegen1 R).comap (cpD0 R)

/-- Boundaries (modulo degeneracies) in the normalized degree-0 periodic cyclic complex. -/
noncomputable def cp0Boundaries (R : Type) [CommRing R] [Algebra ℂ R] : Submodule ℂ (CP0 R) :=
  LinearMap.range (cpD1 R) ⊔ cpDegen0 R

/-- Induced map `CP0 R → CP0 S` from a `ℂ`-algebra homomorphism `f : R →ₐ[ℂ] S`. -/
noncomputable def cp0Map {R S : Type} [CommRing R] [Algebra ℂ R]
    [CommRing S] [Algebra ℂ S] (f : R →ₐ[ℂ] S) : CP0 R →ₗ[ℂ] CP0 S :=
  LinearMap.pi fun r => (algMapTensor f (2 * r)).comp (LinearMap.proj r)

/-- Universal property of a sequential directed (filtered) colimit of `ℂ`-algebras. -/
def IsDirectedColimitAlg (A : ℕ → Type) [∀ n, CommRing (A n)] [∀ n, Algebra ℂ (A n)]
    (f : ∀ n, A n →ₐ[ℂ] A (n + 1))
    (A_inf : Type) [CommRing A_inf] [Algebra ℂ A_inf]
    (ι : ∀ n, A n →ₐ[ℂ] A_inf) : Prop :=
  (∀ n, (ι (n + 1)).comp (f n) = ι n) ∧
    ∀ (B : Type) [CommRing B] [Algebra ℂ B] (g : ∀ n, A n →ₐ[ℂ] B),
      (∀ n, (g (n + 1)).comp (f n) = g n) →
        ∃! h : A_inf →ₐ[ℂ] B, ∀ n, h.comp (ι n) = g n

/-- Main theorem (MathOverflow 293090): there exists a directed system of finitely presented
commutative `ℂ`-algebra integral domains `A_n` with filtered colimit `A_inf = colim_n A_n`
and a periodic cyclic homology class `[x] ∈ HP_0(A_inf) = HC⁻_0(A_inf)` that:
(1) lies outside the image of `HP_0(A_n) → HP_0(A_inf)` for every `n` (so the canonical map
    `HP_0^{flt}(A_inf) = colim_n HP_0(A_n) → HP_0(A_inf)` is not surjective); and
(2) lies outside the image of the polynomial (direct-sum) `S¹`-invariants
    `H_0(V[u], b + uB) → H_0(V[[u]], b + uB)`. -/
theorem main :
    ∃ (A : ℕ → Type) (_ : ∀ n, CommRing (A n)) (_ : ∀ n, Algebra ℂ (A n))
      (f : ∀ n, A n →ₐ[ℂ] A (n + 1))
      (A_inf : Type) (_ : CommRing A_inf) (_ : Algebra ℂ A_inf)
      (ι : ∀ n, A n →ₐ[ℂ] A_inf),
      (∀ n, Algebra.FinitePresentation ℂ (A n)) ∧
      (∀ n, IsDomain (A n)) ∧
      IsDirectedColimitAlg A f A_inf ι ∧
      ∃ x : CP0 A_inf, x ∈ cp0Cycles A_inf ∧
        (∀ (n : ℕ) (y : CP0 (A n)), y ∈ cp0Cycles (A n) →
          cp0Map (ι n) y - x ∉ cp0Boundaries A_inf) ∧
        (∀ z : CP0 A_inf, (∃ N : ℕ, ∀ r ≥ N, z r ∈ degenSubmodule A_inf (2 * r)) →
          z ∈ cp0Cycles A_inf → z - x ∉ cp0Boundaries A_inf) := by
  sorry

end OMA.S_mo_293090
