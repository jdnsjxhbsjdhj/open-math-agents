import Mathlib

/-!
# Genus-two curves over a prime field with prescribed trace

In odd characteristic, every smooth genus-two curve over a finite field has a
squarefree binary sextic model. Two such models are isomorphic over that field
exactly when one binary form is obtained from the other by a linear change of
the two base coordinates and multiplication by a nonzero square. In particular
a quadratic twist must not be discarded in counting isomorphism classes.

The formula below counts unweighted classes by fixed binary forms. Its inputs
are field operations, degree, polynomial coprimality and finite sums. Counting
the fiber at infinity separately permits both quintic and sextic affine models.
Binary forms are compared as polynomials, including in characteristic five.

Source: https://mathoverflow.net/questions/512600
Formalization: @manolosake
-/

noncomputable section

namespace OMA.S_mo_512600

open Polynomial

abbrev Vec (k : Type) := Fin 2 → k
abbrev Coeff (k : Type) := Fin 7 → k
abbrev Change (k : Type) [Field k] := (Vec k ≃ₗ[k] Vec k) × kˣ

/-- Evaluate the coordinates on v X + w. Taking v=(1,0), w=(0,1)
recovers the full dehomogenized polynomial, even over F_5. -/
structure Binary (k : Type) [Field k] where
  run : Vec k → Vec k → k[X]

variable {k : Type} [Field k]

def form (c : Coeff k) : Binary k where
  run v w := ∑ i : Fin 7, C (c i) *
    (C (v 0) * X + C (w 0)) ^ i.val * (C (v 1) * X + C (w 1)) ^ (6 - i.val)

instance : MulAction (Change k) (Binary k) where
  smul g F := ⟨fun v w => C ((g.2 : k) ^ 2) *
    F.run (g.1.symm v) (g.1.symm w)⟩
  one_smul F := by
    apply congrArg Binary.mk
    funext v w
    change C ((1 : k) ^ 2) * F.run v w = F.run v w
    simp
  mul_smul g h F := by
    apply congrArg Binary.mk
    funext v w
    change C (((g.2 : k) * (h.2 : k)) ^ 2) * _ =
      C ((g.2 : k) ^ 2) * (C ((h.2 : k) ^ 2) * _)
    rw [mul_pow, map_mul, mul_assoc]
    rfl

def affinePoly (c : Coeff k) : k[X] := ∑ i : Fin 7, monomial i.val (c i)

def smooth (c : Coeff k) : Prop :=
  ((affinePoly c).natDegree = 5 ∨ (affinePoly c).natDegree = 6) ∧
  IsCoprime (affinePoly c) (affinePoly c).derivative

def points (c : Coeff k) : ℕ :=
  Nat.card {v : k × k // v.2 ^ 2 = (affinePoly c).eval v.1} +
  Nat.card {u : k // u ^ 2 = c 6}

variable [Fintype k]

noncomputable instance : Fintype (Change k) := by
  classical
  letI : Finite (Vec k ≃ₗ[k] Vec k) := Finite.of_injective
    (fun e : Vec k ≃ₗ[k] Vec k => (e : Vec k → Vec k)) DFunLike.coe_injective
  exact Fintype.ofFinite _

def atTrace (a : ℤ) (c : Coeff k) : Prop :=
  smooth c ∧ (points c : ℤ) = (Fintype.card k : ℤ) + 1 - a

abbrev Presentation (k : Type) [Field k] [Fintype k] (a : ℤ) :=
  {c : Coeff k // atTrace a c}

/-- Isomorphism of binary models by rational changes of variables. -/
def modelIso (a : ℤ) : Setoid (Presentation k a) :=
  (MulAction.orbitRel (Change k) (Binary k)).comap (fun c => form c.val)

/-- Explicit finite list of changed polynomials obtained from smooth input
forms at the desired trace. Finset union removes repetitions. -/
noncomputable def formsAt (k : Type) [Field k] [Fintype k] (a : ℤ) : Finset (Binary k) := by
  classical
  exact (Finset.univ.filter (atTrace (k := k) a)).biUnion fun c =>
    (Finset.univ : Finset (Change k)).image (fun g => g • form c)

/-- Number of forms in the explicit list fixed by a specified substitution. -/
noncomputable def fixedCount (a : ℤ) (g : Change k) : ℕ := by
  classical
  exact ((formsAt k a).filter (fun F => g • F = F)).card

/-- Exact genus-two point-count formula, for every integral trace.
All terms on the right are enumerated from binary sextic coefficients. -/
theorem main : ∀ (p : ℕ) [Fact p.Prime], 3 < p → ∀ a : ℤ,
    Nat.card (Quotient (modelIso (k := ZMod p) a)) =
    (∑ g : Change (ZMod p), fixedCount a g) / Nat.card (Change (ZMod p)) := by
  sorry

end OMA.S_mo_512600
