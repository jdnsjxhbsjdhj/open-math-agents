import Mathlib

/-!
# Deformations of `QCoh(X)` with its `E_n` tensor product, for `X = Spec A` and `n = 3`

Convention: the `E_n` deformations are governed by polyvector fields on `T_X[-n]`, that is by
`Λ^j T_X` in cohomological degree `n j`, shifted by `n`; for `n = 1` these are the usual
noncommutative deformations. In terms of modules, an `E_3` deformation `B` of `A` is a deformation
of the module category as a braided monoidal (`E_2` monoidal) category with unit `B`.

The theorem has four parts.

* Degrees: for odd `n ≠ m`, a map from `E_n` deformation classes to `E_m` deformation classes which
  preserves the degree and commutes with rescaling of the tangent vectors kills every polyvector
  except the vector fields (the commutative direction).
* For parameters of degree zero, a monoidal structure on `B`-modules with unit `B` exists only if
  `B` is commutative, so the noncommutative `E_1` directions do not lift.
* For commutative `B`, an associator and a braiding on the tensor product of `B`-modules are the
  standard ones, so there are no other `E_3` directions with parameters of degree zero.
* For a parameter `ħ` of degree two, the `P_3` structures on `A[ħ]` (a commutative product and a
  Poisson bracket of degree two) are exactly the brackets `{a, b} = ħ β(a, b)` for the Poisson
  brackets `β` on `A`; the associative product is not deformed.
-/

namespace OMA.S_mo_45143

open CategoryTheory MonoidalCategory

universe u

/-- A Poisson bracket on a commutative `k`-algebra. -/
structure PoissonBracket (k P : Type u) [CommRing k] [CommRing P] [Algebra k P] where
  br : P →ₗ[k] P →ₗ[k] P
  alt : ∀ x, br x x = 0
  leibniz : ∀ x y z, br x (y * z) = br x y * z + y * br x z
  jacobi : ∀ x y z, br x (br y z) = br (br x y) z + br y (br x z)

/-- A `P_3` structure on `A[ħ]` with `ħ` in degree two: a Poisson bracket on the commutative ring
`A[ħ]` that is linear in `ħ` and raises the degree by two. As `A[ħ]` lives in even degrees and the
bracket has even degree, there are no signs. -/
structure P3Structure (k A : Type u) [CommRing k] [CommRing A] [Algebra k A] extends
    PoissonBracket k (Polynomial A) where
  linear : ∀ x y, br (Polynomial.X * x) y = Polynomial.X * br x y
  degree : ∀ (i j : ℕ) (a b : A), ∃ c : A,
    br (Polynomial.monomial i a) (Polynomial.monomial j b) = Polynomial.monomial (i + j + 1) c

/-- Natural isomorphisms `(M ⊗ N) ⊗ P ≅ M ⊗ (N ⊗ P)` satisfying the pentagon identity. -/
structure Associator (B : Type u) [CommRing B] where
  iso : ∀ M N P : ModuleCat.{u} B, (M ⊗ N) ⊗ P ≅ M ⊗ (N ⊗ P)
  natural : ∀ {M N P M' N' P' : ModuleCat.{u} B} (f : M ⟶ M') (g : N ⟶ N') (h : P ⟶ P'),
    ((f ⊗ₘ g) ⊗ₘ h) ≫ (iso M' N' P').hom = (iso M N P).hom ≫ (f ⊗ₘ (g ⊗ₘ h))
  pentagon : ∀ W X Y Z : ModuleCat.{u} B,
    (iso W X Y).hom ▷ Z ≫ (iso W (X ⊗ Y) Z).hom ≫ W ◁ (iso X Y Z).hom =
      (iso (W ⊗ X) Y Z).hom ≫ (iso W X (Y ⊗ Z)).hom

/-- Natural isomorphisms `M ⊗ N ≅ N ⊗ M` satisfying the hexagon identity for the associator `a`. -/
structure Braiding (B : Type u) [CommRing B] (a : Associator B) where
  iso : ∀ M N : ModuleCat.{u} B, M ⊗ N ≅ N ⊗ M
  natural : ∀ {M N M' N' : ModuleCat.{u} B} (f : M ⟶ M') (g : N ⟶ N'),
    (f ⊗ₘ g) ≫ (iso M' N').hom = (iso M N).hom ≫ (g ⊗ₘ f)
  hexagon : ∀ X Y Z : ModuleCat.{u} B,
    (a.iso X Y Z).hom ≫ (iso X (Y ⊗ Z)).hom ≫ (a.iso Y Z X).hom =
      (iso X Y).hom ▷ Z ≫ (a.iso Y X Z).hom ≫ Y ◁ (iso X Z).hom

/-- See the header of the file. -/
theorem main :
    (∀ (k V : Type u) [Field k] [Infinite k] [AddCommGroup V] [Module k V] (n m : ℕ),
      Odd n → Odd m → n ≠ m → ∀ (j i : ℕ) (Φ : ⋀[k]^j V →ₗ[k] ⋀[k]^i V),
      (n : ℤ) * j - n = m * i - m →
      (∀ t : k, t ≠ 0 → Φ ∘ₗ exteriorPower.map j (t • LinearMap.id) =
        exteriorPower.map i (t • LinearMap.id) ∘ₗ Φ) →
      j ≠ 1 → Φ = 0) ∧
    (∀ (B : Type u) [Ring B] (_ : MonoidalCategory (ModuleCat.{u} B)),
      Nonempty (𝟙_ (ModuleCat.{u} B) ≅ ModuleCat.of B B) → ∀ x y : B, x * y = y * x) ∧
    (∀ (B : Type u) [CommRing B] (a : Associator B),
      (∀ M N P : ModuleCat.{u} B, a.iso M N P = α_ M N P) ∧
      ∀ c : Braiding B a, ∀ M N : ModuleCat.{u} B, c.iso M N = β_ M N) ∧
    (∀ (k A : Type u) [CommRing k] [CommRing A] [Algebra k A],
      (∀ β : PoissonBracket k A, ∃! S : P3Structure k A, ∀ a b : A,
        S.br (Polynomial.C a) (Polynomial.C b) = Polynomial.X * Polynomial.C (β.br a b)) ∧
      (∀ S : P3Structure k A, ∃! β : PoissonBracket k A, ∀ a b : A,
        S.br (Polynomial.C a) (Polynomial.C b) = Polynomial.X * Polynomial.C (β.br a b))) := by
  sorry

end OMA.S_mo_45143
