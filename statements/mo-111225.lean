import Mathlib

/-!
# Two dimensional field theories without discs: how far is the coproduct from being unique

Source: https://mathoverflow.net/questions/111225

The post considers two dimensional field theories on bordisms for which each component has nonempty incoming and nonempty
outgoing boundary, and asks in particular whether the data for the saddles are uniquely determined by the rest. This file
answers the analogous question for the closed sector, in the oriented case. There the value on the circle is a
vector space A with a commutative product (a pair of pants), a cocommutative coproduct (the other pair of pants), and the
Frobenius relation of the post, but discs are not allowed, so that a unit and a counit are not part of the data.

Let A be a finite dimensional commutative algebra with unit over a field K. `Pants Δ` says that Δ : A → A ⊗ A is a
cocommutative and coassociative coproduct that satisfies the Frobenius relation. `IsCounit ε Δ` says that ε is a counit for
Δ, which is the value on the disc with empty outgoing boundary.

`main` states, for A with a nondegenerate linear form ε (a Frobenius algebra):
1. there is a coproduct Δ₀ with counit ε, and the coproducts Δ with `Pants Δ` are exactly the maps a ↦ Δ₀ (c a), for a unique
   c in A. So for a given product the coproducts are parametrized by A;
2. the coproduct of parameter c has a counit if and only if c is invertible;
3. the handle operator (the surface of genus one with one incoming and one outgoing circle) of parameter c is the
   multiplication by c ω, for a fixed ω in A;
4. the Frobenius relation alone implies that Δ is cocommutative and coassociative;
5. the data are not unique up to isomorphism: for A = K the coproducts a ↦ c a (1 ⊗ 1) satisfy `Pants`, and those of c and c'
   are isomorphic if and only if c = c'.
-/

namespace OMA.S_mo_111225

open TensorProduct

universe u v

variable {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]

/-- The Frobenius relation between the product and the coproduct. -/
def FrobRel (Δ : A →ₗ[K] A ⊗[K] A) : Prop :=
  ∀ a b, Δ (a * b) = (a ⊗ₜ[K] 1) * Δ b ∧ Δ (a * b) = Δ a * (1 ⊗ₜ[K] b)

/-- The data of the coproduct: Frobenius relation, cocommutativity and coassociativity. -/
def Pants (Δ : A →ₗ[K] A ⊗[K] A) : Prop :=
  FrobRel Δ ∧ (∀ a, TensorProduct.comm K A A (Δ a) = Δ a) ∧
    ∀ a, TensorProduct.assoc K A A A (LinearMap.rTensor A Δ (Δ a)) = LinearMap.lTensor A Δ (Δ a)

/-- `ε` is a counit of `Δ`. -/
def IsCounit (ε : A →ₗ[K] K) (Δ : A →ₗ[K] A ⊗[K] A) : Prop :=
  ∀ a, TensorProduct.lid K A (LinearMap.rTensor A ε (Δ a)) = a

theorem main :
    (∀ (K : Type u) [Field K] (A : Type v) [CommRing A] [Algebra K A] [FiniteDimensional K A] (ε : A →ₗ[K] K),
      (∀ a, (∀ b, ε (a * b) = 0) → a = 0) →
      ∃ (Δ₀ : A →ₗ[K] A ⊗[K] A) (ω : A), IsCounit ε Δ₀ ∧
        -- 1. all coproducts
        (∀ Δ : A →ₗ[K] A ⊗[K] A, Pants Δ ↔ ∃! c : A, ∀ a, Δ a = Δ₀ (c * a)) ∧
        -- 2. counits
        (∀ c : A, (∃ ε' : A →ₗ[K] K, IsCounit ε' (Δ₀ ∘ₗ LinearMap.mulLeft K c)) ↔ IsUnit c) ∧
        -- 3. the handle operator
        (∀ c a : A, LinearMap.mul' K A (Δ₀ (c * a)) = c * ω * a) ∧
        -- 4. the Frobenius relation is enough
        (∀ Δ : A →ₗ[K] A ⊗[K] A, FrobRel Δ → Pants Δ)) ∧
    -- 5. many isomorphism classes
    (∀ (K : Type u) [Field K], ∃ Δ : K → (K →ₗ[K] K ⊗[K] K), (∀ c a, Δ c a = (c * a) ⊗ₜ[K] 1) ∧ (∀ c, Pants (Δ c)) ∧
      ∀ c c' : K, (∃ g : K ≃ₐ[K] K, ∀ a, TensorProduct.map (g : K →ₗ[K] K) (g : K →ₗ[K] K) (Δ c a) = Δ c' (g a)) ↔ c = c') := by
  sorry

end OMA.S_mo_111225
