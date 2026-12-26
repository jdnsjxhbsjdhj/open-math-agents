import Mathlib

/-!
# Drinfeld doubles and mirror symmetry of the data of a 3D TQFT

Source: https://mathoverflow.net/questions/295744
Credit: @Kay0k1

The post asks whether the TQFT of a Drinfeld double (the Turaev-Viro theory of a fusion category) always extends to non-orientable
manifolds, and whether the theories of the other modular categories never do.  An extension identifies the theory with its mirror image.
For a unitary theory this gives a permutation σ of the simple objects which keeps the dimensions and changes the twists θ to their complex
conjugates, and it makes the invariants of closed manifolds real.  main tests these necessary conditions.

1. If there is such a σ, then the Gauss sum of the squares of the dimensions and the twists is real.  So if this sum is
   D exp(2πi c/8) with D > 0 and an integer c, then 4 divides c.
2. Not each double passes the test.  Take the group Z_3 with the 3-cocycle omega below.
   a. omega is a normalized 3-cocycle, and it is not equivalent to its complex conjugate, also after an automorphism of Z_3.
   b. The state sum of the lens space L(3,1) has the square -1/3, so it is not real.
   c. The function theta9 on Z_9 is a non-degenerate quadratic function with a Lagrangian subgroup of order 3 and Gauss sum 3, so it has
      the form of a double with c = 0, and there is no σ.
3. A theory which is not a double can pass the test.  The function theta4 on Z_2 × Z_2, equal to -1 at the three non-zero elements, is a
   non-degenerate quadratic function, σ = id works, the Gauss sum is -2 (that is c = 4), and there is no Lagrangian subgroup.
-/

namespace OMA.S_mo_295744

open ComplexConjugate

/-- A permutation of the simple objects which keeps the dimensions d and conjugates the twists θ. -/
def MirrorSymmetric {A : Type} (d : A → ℝ) (θ : A → ℂ) : Prop :=
  ∃ σ : Equiv.Perm A, ∀ a, d (σ a) = d a ∧ θ (σ a) = conj (θ a)

/-- The Gauss sum of the dimensions and the twists. -/
noncomputable def gauss {A : Type} [Fintype A] (d : A → ℝ) (θ : A → ℂ) : ℂ := ∑ a, (d a : ℂ) ^ 2 * θ a

/-- The braiding of a pointed theory with twists θ. -/
noncomputable def braiding {A : Type} [AddCommGroup A] (θ : A → ℂ) (a b : A) : ℂ := θ (a + b) * conj (θ a) * conj (θ b)

/-- θ is a non-degenerate quadratic function on A with values of absolute value 1: the data of a pointed modular category. -/
def IsMetric {A : Type} [AddCommGroup A] (θ : A → ℂ) : Prop :=
  (∀ a, ‖θ a‖ = 1) ∧ (∀ a, θ (-a) = θ a) ∧ (∀ a b c, braiding θ a (b + c) = braiding θ a b * braiding θ a c) ∧
    ∀ a, (∀ b, braiding θ a b = 1) → a = 0

/-- A Lagrangian subgroup.  A pointed modular category is a Drinfeld double if and only if it has one. -/
def HasLagrangian {A : Type} [AddCommGroup A] (θ : A → ℂ) : Prop :=
  ∃ L : AddSubgroup A, (∀ a ∈ L, θ a = 1) ∧ Nat.card L ^ 2 = Nat.card A

/-- The 3-cocycle exp(2πi a (b + c - [b + c]) / 9) on Z_3. -/
noncomputable def omega (a b c : ZMod 3) : ℂ := ZMod.stdAddChar ((a.val * (b.val + c.val - (b + c).val) : ℤ) : ZMod 9)

/-- The state sum of the lens space L(3,1) for the group Z_3 with a 3-cocycle w. -/
noncomputable def lens (w : ZMod 3 → ZMod 3 → ZMod 3 → ℂ) : ℂ := (1 / 3) * ∑ g : ZMod 3, ∏ j : ZMod 3, w g (j * g) g

/-- The twists x ↦ exp(2πi x^2 / 9) on Z_9. -/
noncomputable def theta9 (x : ZMod 9) : ℂ := ZMod.stdAddChar (x ^ 2)

/-- The twists of the three-fermion theory. -/
noncomputable def theta4 (x : ZMod 2 × ZMod 2) : ℂ := ((if x = 0 then 1 else -1 : ℤ) : ℂ)

theorem main :
    (∀ (A : Type) [Fintype A] (d : A → ℝ) (θ : A → ℂ), MirrorSymmetric d θ → conj (gauss d θ) = gauss d θ ∧
      ∀ (D : ℝ) (c : ℤ), 0 < D → gauss d θ = D * Complex.exp (2 * Real.pi * Complex.I * c / 8) → 4 ∣ c) ∧
    ((∀ a b c d : ZMod 3, omega b c d * omega a (b + c) d * omega a b c = omega (a + b) c d * omega a b (c + d)) ∧
      (∀ a b : ZMod 3, omega 0 a b = 1 ∧ omega a 0 b = 1 ∧ omega a b 0 = 1) ∧
      ¬ ∃ (u : ZMod 3 ≃+ ZMod 3) (β : ZMod 3 → ZMod 3 → ℂ), (∀ a b, β a b ≠ 0) ∧
        ∀ a b c, omega (u a) (u b) (u c) = conj (omega a b c) * (β b c * β a (b + c)) / (β (a + b) c * β a b)) ∧
    (lens omega ^ 2 = -1 / 3 ∧ conj (lens omega) ≠ lens omega) ∧
    (IsMetric theta9 ∧ HasLagrangian theta9 ∧ gauss (fun _ => 1) theta9 = 3 ∧ ¬ MirrorSymmetric (fun _ => 1) theta9) ∧
    (IsMetric theta4 ∧ ¬ HasLagrangian theta4 ∧ gauss (fun _ => 1) theta4 = -2 ∧ MirrorSymmetric (fun _ => 1) theta4) := by
  sorry

end OMA.S_mo_295744
