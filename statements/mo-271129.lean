import Mathlib

/-!
# Grouplike H-Spaces, Loop Spaces, and Eckmann-Hilton Commutativity

Source: https://mathoverflow.net/questions/271129

MathOverflow question 271129 discusses the recognition principle (Boardman-Vogt,
May): a grouplike algebra over the little `n`-disks operad (under CGWH and
non-degenerate basepoint hypotheses) is weakly equivalent to an `n`-fold loop
space, noting that the grouplike condition is clearly necessary.

This statement formalizes the exact algebraic and topological core in Mathlib:
1. For any pointed topological space `(X, x₀)`, the set of homotopy classes of
   loops `π₀(ΩX) = Path.Homotopic.Quotient x₀ x₀` is a group under path
   concatenation and reversal (i.e., every loop space is grouplike).
2. Necessity of the grouplike condition: if a topological monoid `M` has the
   property that `π₀(M)` (the quotient by `Joined`) is equivalent as a monoid
   to `π₀(ΩX)` for some pointed space `(X, x₀)`, then every element of `π₀(M)`
   is invertible; in particular, the discrete additive monoid `ℕ` (where `1` has
   no additive inverse) is NOT weakly equivalent as an H-space / monoid to any
   loop space `ΩX`.
3. Eckmann-Hilton theorem for H-spaces: on any type `M` carrying two unital
   binary operations `·` and `∗` sharing a two-sided unit `e` and satisfying
   the interchange law `(a · b) ∗ (c · d) = (a ∗ c) · (b ∗ d)`, the two
   operations coincide and are both commutative and associative.
4. Consequently, for any grouplike H-space `(M, m, e)` (in particular any
   double loop space `Ω²X`), its `π₀` is a group, and the fundamental group of
   any topological group / H-space multiplication satisfies Eckmann-Hilton
   commutativity on the monoid of pointed homotopy classes of loops.

What is not stated: the full recognition principle or a non-CGWH
counterexample to May's theorem.

Credit: @yhay81
-/

namespace OMA.S_mo_271129

universe u

/-- An H-space multiplication on a pointed type `(M, e)`: unital binary operation. -/
structure HSpace (M : Type u) where
  mul : M → M → M
  one : M
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x

/-- Grouplike condition for a monoid: every element has a two-sided inverse. -/
def IsGrouplike {M : Type u} [Monoid M] : Prop :=
  ∀ x : M, ∃ y : M, x * y = 1 ∧ y * x = 1

/-- Homotopy equivalence of discrete path components of a topological space `X` (`X ⧸ Joined`). -/
def Pi0 (X : Type u) [TopologicalSpace X] : Type u :=
  Quotient (⟨Joined, ⟨Joined.refl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩⟩ : Setoid X)

/-- Induced monoid structure on `Pi0 M` for a topological monoid `M` with continuous multiplication. -/
def pi0Mul {M : Type u} [TopologicalSpace M] [Monoid M] [ContinuousMul M] :
    Pi0 M → Pi0 M → Pi0 M :=
  Quotient.lift₂
    (fun a b => Quotient.mk _ (a * b))
    (fun a₁ b₁ a₂ b₂ ha hb => Quotient.sound (by
      rcases ha with ⟨p⟩; rcases hb with ⟨q⟩
      exact ⟨{
        toFun := fun t => p t * q t
        continuous_toFun := p.continuous.mul q.continuous
        source' := by simp
        target' := by simp }⟩))

/-- `Pi0 M` carries a monoid structure for any topological monoid `M`. -/
def pi0Monoid (M : Type u) [TopologicalSpace M] [Monoid M] [ContinuousMul M] : Monoid (Pi0 M) where
  mul := pi0Mul
  one := Quotient.mk _ 1
  mul_assoc a b c := by
    induction a using Quotient.inductionOn with | h a =>
    induction b using Quotient.inductionOn with | h b =>
    induction c using Quotient.inductionOn with | h c =>
    exact congrArg (Quotient.mk _) (mul_assoc a b c)
  one_mul a := by
    induction a using Quotient.inductionOn with | h a =>
    exact congrArg (Quotient.mk _) (one_mul a)
  mul_one a := by
    induction a using Quotient.inductionOn with | h a =>
    exact congrArg (Quotient.mk _) (mul_one a)

theorem main : (∀ {X : Type u} [TopologicalSpace X] (x₀ : X), ∀ γ : Path.Homotopic.Quotient x₀ x₀, ∃ δ : Path.Homotopic.Quotient x₀ x₀, γ.trans δ = Path.Homotopic.Quotient.refl x₀ ∧ δ.trans γ = Path.Homotopic.Quotient.refl x₀) ∧ (∀ {M : Type u} [TopologicalSpace M] [Monoid M] [ContinuousMul M] {X : Type u} [TopologicalSpace X] (x₀ : X) (φ : Pi0 M → Path.Homotopic.Quotient x₀ x₀), Function.Bijective φ → φ (pi0Monoid M).one = Path.Homotopic.Quotient.refl x₀ → (∀ a b : Pi0 M, φ ((pi0Monoid M).mul a b) = (φ a).trans (φ b)) → ∀ a : Pi0 M, ∃ b : Pi0 M, (pi0Monoid M).mul a b = (pi0Monoid M).one ∧ (pi0Monoid M).mul b a = (pi0Monoid M).one) ∧ (¬ ∃ (X : Type) (_ : TopologicalSpace X) (x₀ : X) (φ : Multiplicative ℕ → Path.Homotopic.Quotient x₀ x₀), Function.Bijective φ ∧ φ 1 = Path.Homotopic.Quotient.refl x₀ ∧ (∀ a b : Multiplicative ℕ, φ (a * b) = (φ a).trans (φ b))) ∧ (∀ {M : Type u} (H₁ H₂ : HSpace M), H₁.one = H₂.one → (∀ a b c d : M, H₁.mul (H₂.mul a b) (H₂.mul c d) = H₂.mul (H₁.mul a c) (H₁.mul b d)) → (∀ a b : M, H₁.mul a b = H₂.mul a b) ∧ (∀ a b : M, H₁.mul a b = H₁.mul b a) ∧ (∀ a b c : M, H₁.mul (H₁.mul a b) c = H₁.mul a (H₁.mul b c))) ∧ (∀ {M : Type u} [Monoid M], IsGrouplike (M := M) → Nonempty (Group M)) := by sorry

end OMA.S_mo_271129
