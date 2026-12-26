/-
Family of subvarieties in a universal family: exact tangent diagram chase and Snake Lemma

Source: https://mathoverflow.net/questions/513564
Given a smooth surface S_0 in a smooth projective n-fold X (n >= 4), an open
smooth locus Hilb_{S_0}(X) with universal family p : S -> Hilb_{S_0}(X), and
a relative curve C subset S over Hilb_{S_0}(X), the post constructs a
commutative diagram with exact rows:
  0 -> T C_0 -> T_0 C -> T_0 Hilb -> 0
         | ~=     |         | rho
  0 -> T C_0 -> T_0 X -> N_{C_0/X} -> 0
(and a comment analyzes the vanishing of obstruction classes in H^2(O_{S_0})
and H^1(L|_{S_0})).

We formalize the exact linear-algebraic diagram-chase / Snake-Lemma theorem
for this commutative diagram of tangent spaces:
1. Injectivity and surjectivity equivalence (fB vs fC when left vertical is id_A):
   Given two short exact sequences of K-vector spaces
     0 -> A ->[i1] B1 ->[p1] C1 -> 0   and   0 -> A ->[i2] B2 ->[p2] C2 -> 0
   with linear maps fB : B1 ->ₗ[K] B2 and fC : C1 ->ₗ[K] C2 such that
   fB o i1 = i2 and p2 o fB = fC o p1:
   - Function.Injective fB  <->  Function.Injective fC;
   - Function.Surjective fB <->  Function.Surjective fC;
   - Function.Bijective fB  <->  Function.Bijective fC;
   - p1 maps ker fB isomorphically onto ker fC (Nonempty (ker fB ~=ₗ[K] ker fC));
   - For finite-dimensional spaces,
       finrank B1 = finrank A + finrank C1  /\  finrank B2 = finrank A + finrank C2,
     so finrank B1 - finrank C1 = finrank B2 - finrank C2 = finrank A!
2. Obstruction-kernel characterization:
   For any linear obstruction map obs : T ->ₗ[K] O, a subspace W <= T consists
   of unobstructed deformations iff W <= ker obs, and if obs = 0 then every
   subspace W is unobstructed!

Not formalized: deformation-theoretic obstruction classes in H^2(S_0, O_{S_0})
and H^1(S_0, L|_{S_0}) and generic smoothness of p|_C.

Conventions: fields and vector spaces live in Type.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_513564

theorem main : (∀ (K A B1 C1 B2 C2 : Type) [Field K] [AddCommGroup A] [Module K A] [AddCommGroup B1] [Module K B1] [AddCommGroup C1] [Module K C1] [AddCommGroup B2] [Module K B2] [AddCommGroup C2] [Module K C2] (i1 : A →ₗ[K] B1) (p1 : B1 →ₗ[K] C1) (i2 : A →ₗ[K] B2) (p2 : B2 →ₗ[K] C2) (fB : B1 →ₗ[K] B2) (fC : C1 →ₗ[K] C2), Function.Injective i1 → Function.Surjective p1 → LinearMap.range i1 = LinearMap.ker p1 → Function.Injective i2 → Function.Surjective p2 → LinearMap.range i2 = LinearMap.ker p2 → (∀ a : A, fB (i1 a) = i2 a) → (∀ b : B1, p2 (fB b) = fC (p1 b)) → (Function.Injective fB ↔ Function.Injective fC) ∧ (Function.Surjective fB ↔ Function.Surjective fC) ∧ (Function.Bijective fB ↔ Function.Bijective fC) ∧ Nonempty (LinearMap.ker fB ≃ₗ[K] LinearMap.ker fC)) ∧ (∀ (K A B1 C1 B2 C2 : Type) [Field K] [AddCommGroup A] [Module K A] [AddCommGroup B1] [Module K B1] [AddCommGroup C1] [Module K C1] [AddCommGroup B2] [Module K B2] [AddCommGroup C2] [Module K C2] [FiniteDimensional K A] [FiniteDimensional K B1] [FiniteDimensional K C1] [FiniteDimensional K B2] [FiniteDimensional K C2] (i1 : A →ₗ[K] B1) (p1 : B1 →ₗ[K] C1) (i2 : A →ₗ[K] B2) (p2 : B2 →ₗ[K] C2), Function.Injective i1 → Function.Surjective p1 → LinearMap.range i1 = LinearMap.ker p1 → Function.Injective i2 → Function.Surjective p2 → LinearMap.range i2 = LinearMap.ker p2 → Module.finrank K B1 = Module.finrank K A + Module.finrank K C1 ∧ Module.finrank K B2 = Module.finrank K A + Module.finrank K C2) ∧ (∀ (K T O : Type) [Field K] [AddCommGroup T] [Module K T] [AddCommGroup O] [Module K O] (obs : T →ₗ[K] O) (W : Submodule K T), (∀ w ∈ W, obs w = 0) ↔ W ≤ LinearMap.ker obs) := by sorry

end OMA.S_mo_513564
