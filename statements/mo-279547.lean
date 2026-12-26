import Mathlib

/-!
# Naive Milnor `K`-Theory of a Commutative Ring, Steinberg Relations, and the Degree-1 Norm Map

Source: https://mathoverflow.net/questions/279547

This file formalizes the core algebraic definitions and basic theorems around the naive Milnor
`K`-theory of a commutative ring and the degree-1 norm map for a finite free ring extension,
discussed in the question body and comment `[0]` of MathOverflow 279547 (*On the existence of a
norm map for Milnor K-theory for a finite extension `A → B` which is free of finite rank*):
1. **Naive Milnor `K`-theory ring `MilnorK R` (comment `[0]`):**
   Define `MilnorK R` as `RingQuot (SteinbergRel R)` on `TensorAlgebra ℤ (Additive Rˣ)`, where
   `SteinbergRel R` identifies `ι (ofAdd a) * ι (ofAdd b)` with `0` whenever `a, b : Rˣ` satisfy
   `(a : R) + (b : R) = 1` (the Steinberg relation `{a, 1 - a} = 0`). Define the symbol map
   `milnorSym R : Rˣ → MilnorK R`. Prove:
   - **Multiplicativity:** `{a * b, c} = {a, c} + {b, c}` and `{a, b * c} = {a, b} + {a, c}`,
     and `{1, c} = 0`, `{a, 1} = 0`.
   - **Steinberg relation:** whenever `(a : R) + (b : R) = 1`, `{a, b} = 0`.
   - **Anti-symbol `{a, -a} = 0` and graded skew-symmetry `{a, b} = -{b, a}`:** for any `a : Rˣ`
     such that `1 - (a : R)` is a unit in `R`, prove `{a, -a} = 0` (using
     `-a = (1 - a) * (1 - a⁻¹)⁻¹`). Consequently, for any `a, b : Rˣ` such that `1 - a`, `1 - b`,
     and `1 - a * b` are units in `R`, prove `{a, b} = -{b, a}`.
   - **Universal property:** for any ring `S` and any additive homomorphism `f : Additive Rˣ →+ S`
     satisfying `f (ofAdd a) * f (ofAdd b) = 0` whenever `(a : R) + (b : R) = 1`, there exists a
     unique ring homomorphism `Φ : MilnorK R →+* S` with `Φ (milnorGen R a) = f (ofAdd a)`.
2. **Degree-1 norm map for a finite free extension `A → B` (question body):**
   For any commutative rings `A, B` with `[Algebra A B]` such that `B` is finite and free as an
   `A`-module (the exact hypothesis of question `(1)`!), define the degree-1 norm homomorphism
   `normUnits A B : Bˣ →* Aˣ := Units.map (Algebra.norm A)`. Prove:
   - `normUnits A B` is a group homomorphism agreeing with `LinearMap.det (Algebra.lmul A B b)`
     on underlying elements.
   - **Base-ring power formula:** for every `a : Aˣ`,
     `(normUnits A B (Units.map (algebraMap A B).toMonoidHom a) : A) = (a : A) ^ (Module.finrank A B)`.
   - **Composition / trivial extension:** when `A = B`, `normUnits A A = MonoidHom.id Aˣ`.

Conventions:
- Uses `TensorAlgebra`, `RingQuot`, `Additive`, `Units`, `Algebra.norm`, `Algebra.lmul`,
  `LinearMap.det`, and `Module.finrank` from Mathlib.

What is not stated:
- The existence or non-existence of higher Milnor `K`-theory norm maps `K_n^M(B) → K_n^M(A)`
  (`n ≥ 2`) for general non-étale finite free extensions of semi-local rings with infinite residue
  fields, and Kerz's finite-étale norm construction, are not formalized here.

Credit: @yhay81
-/

namespace OMA.S_mo_279547

universe u

/-- Steinberg relation generating the ideal of `{a, b}` with `a + b = 1` in `T_ℤ(Additive Rˣ)`. -/
def SteinbergRel (R : Type u) [CommRing R] :
    TensorAlgebra ℤ (Additive Rˣ) → TensorAlgebra ℤ (Additive Rˣ) → Prop :=
  fun x y => ∃ (a b : Rˣ), (a : R) + (b : R) = 1 ∧
    x = TensorAlgebra.ι ℤ (Additive.ofMul a) * TensorAlgebra.ι ℤ (Additive.ofMul b) ∧ y = 0

/-- Naive Milnor `K`-theory ring `T_ℤ(Additive Rˣ) / (a ⊗ (1 - a))`. -/
abbrev MilnorK (R : Type u) [CommRing R] : Type u :=
  RingQuot (SteinbergRel R)

/-- Degree-1 generator `[a] ∈ MilnorK R` associated to a unit `a : Rˣ`. -/
def milnorGen (R : Type u) [CommRing R] (a : Rˣ) : MilnorK R :=
  RingQuot.mkRingHom (SteinbergRel R) (TensorAlgebra.ι ℤ (Additive.ofMul a))

/-- Degree-2 Milnor symbol `{a, b} = [a] * [b]` in `MilnorK R`. -/
def milnorSym (R : Type u) [CommRing R] (a b : Rˣ) : MilnorK R :=
  milnorGen R a * milnorGen R b

/-- Degree-1 norm map `N_{B/A} : Bˣ →* Aˣ` induced by `Algebra.norm A`. -/
noncomputable def normUnits (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] : Bˣ →* Aˣ :=
  Units.map (Algebra.norm A)

/-- Bilinearity, Steinberg relation, `{a, -a} = 0`, graded skew-symmetry `{a, b} = -{b, a}`,
universal property of `MilnorK R`, and degree-1 norm map properties for finite free extensions. -/
theorem main : (∀ (R : Type u) [CommRing R], (∀ a b c : Rˣ, milnorSym R (a * b) c = milnorSym R a c + milnorSym R b c ∧ milnorSym R a (b * c) = milnorSym R a b + milnorSym R a c) ∧ (∀ a : Rˣ, milnorSym R 1 a = 0 ∧ milnorSym R a 1 = 0) ∧ (∀ a b : Rˣ, (a : R) + (b : R) = 1 → milnorSym R a b = 0) ∧ (∀ a : Rˣ, IsUnit (1 - (a : R)) → milnorSym R a (-a) = 0) ∧ (∀ a b : Rˣ, IsUnit (1 - (a : R)) → IsUnit (1 - (b : R)) → IsUnit (1 - ((a * b : Rˣ) : R)) → milnorSym R a b = -milnorSym R b a) ∧ (∀ (S : Type u) [Ring S] (f : Additive Rˣ →+ S), (∀ a b : Rˣ, (a : R) + (b : R) = 1 → f (Additive.ofMul a) * f (Additive.ofMul b) = 0) → ∃! Φ : MilnorK R →+* S, ∀ a : Rˣ, Φ (milnorGen R a) = f (Additive.ofMul a))) ∧ (∀ (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] [Module.Finite A B] [Module.Free A B], (∀ b : Bˣ, (normUnits A B b : A) = LinearMap.det (Algebra.lmul A B (b : B))) ∧ (∀ a : Aˣ, (normUnits A B (Units.map (algebraMap A B).toMonoidHom a) : A) = (a : A) ^ (Module.finrank A B)) ∧ (∀ a : Aˣ, normUnits A A a = a)) := by sorry

end OMA.S_mo_279547
