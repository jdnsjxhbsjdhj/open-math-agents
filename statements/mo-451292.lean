import Mathlib

/-!
# Twisted differential operators: gluing by closed 1-forms, and the action on a line bundle

Source: https://mathoverflow.net/questions/451292
Credit: @Kay0k1

The post asks what a twisted relative D-module is, and in which sense the Poincaré bundle P on X × Y is a module over a sheaf of twisted
differential operators relative to X.  main proves the facts which make the standard definition work.

The definition.  Let A be the ring of functions on an open set and k the ring of functions on the base, so that derivations of A over k are
the relative vector fields.  Dop k A is the ring of relative differential operators, given by generators and relations: functions a, vector
fields v, with v a = a v + v(a), and [v, w] = v w - w v.  A closed relative 1-form α defines the twist τ_α, the automorphism of
Dop which fixes functions and maps v to v + α(v).  If α_ij is a cocycle of closed 1-forms on the overlaps of an open cover,
the rings Dop on the open sets are glued by the twists of the α_ij.  The result is a sheaf of twisted differential operators, and a twisted
D-module is a module over it.
1. The twist of a closed form exists and is unique.
2. The twist of 0 is the identity and the twist of α + β is the composition of the twists.  So a cocycle gives gluing data.
3. Dop acts on functions in a unique way such that a acts by multiplication and v by derivation.
4. For an invertible function g, the form dlog g is closed, and multiplication by g intertwines the action and the action twisted by dlog g.
   So a line bundle with transition functions g_ij is a module over the ring glued by dlog g_ij.  For the Poincaré bundle and
   relative vector fields over X this is its natural structure of a twisted D-module.
5. An untwisted action of Dop on the trivial line bundle which extends multiplication by functions is the same as a closed 1-form ω.
   It is the standard action, twisted by ω.  By 4 such actions on the charts of a line bundle agree on overlaps only if the forms
   differ by dlog g_ij.  So an untwisted structure needs the class of the cocycle dlog g_ij to be trivial.
-/

namespace OMA.S_mo_451292

variable (k A : Type) [CommRing k] [CommRing A] [Algebra k A]

/-- Functions and vector fields as generators. -/
abbrev Gen : Type := FreeAlgebra k (A ⊕ Derivation k A A)

variable {k A} in
/-- A function as a generator. -/
def gf (a : A) : Gen k A := FreeAlgebra.ι k (Sum.inl a)

variable {k A} in
/-- A vector field as a generator. -/
def gv (v : Derivation k A A) : Gen k A := FreeAlgebra.ι k (Sum.inr v)

/-- The relations between functions and vector fields. -/
inductive Rel : Gen k A → Gen k A → Prop
  | const (c : k) : Rel (gf (algebraMap k A c)) (algebraMap k (Gen k A) c)
  | add (a b : A) : Rel (gf (a + b)) (gf a + gf b)
  | mul (a b : A) : Rel (gf (a * b)) (gf a * gf b)
  | vadd (v w : Derivation k A A) : Rel (gv (v + w)) (gv v + gv w)
  | smul (a : A) (v : Derivation k A A) : Rel (gv (a • v)) (gf a * gv v)
  | leibniz (v : Derivation k A A) (a : A) : Rel (gv v * gf a) (gf a * gv v + gf (v a))
  | bracket (v w : Derivation k A A) : Rel (gv v * gv w) (gv w * gv v + gv ⁅v, w⁆)

/-- The ring of relative differential operators. -/
abbrev Dop : Type := RingQuot (Rel k A)

variable {k A}

/-- A function as a differential operator. -/
def fn (a : A) : Dop k A := RingQuot.mkAlgHom k (Rel k A) (gf a)

/-- A vector field as a differential operator. -/
def vf (v : Derivation k A A) : Dop k A := RingQuot.mkAlgHom k (Rel k A) (gv v)

/-- Closed 1-forms. -/
def Closed (α : Derivation k A A →ₗ[A] A) : Prop := ∀ v w, α ⁅v, w⁆ = v (α w) - w (α v)

/-- τ is the twist of the 1-form α. -/
def IsTwist (α : Derivation k A A →ₗ[A] A) (τ : Dop k A ≃ₐ[k] Dop k A) : Prop :=
  (∀ a, τ (fn a) = fn a) ∧ ∀ v, τ (vf v) = vf v + fn (α v)

/-- The standard action on functions. -/
def IsStandard (ρ : Dop k A →ₐ[k] Module.End k A) : Prop :=
  (∀ a s, ρ (fn a) s = a * s) ∧ ∀ v s, ρ (vf v) s = v s

/-- The logarithmic differential of an invertible function. -/
def dlog (g : Aˣ) : Derivation k A A →ₗ[A] A where
  toFun v := ((g⁻¹ : Aˣ) : A) * v g
  map_add' v w := by rw [Derivation.add_apply, mul_add]
  map_smul' a v := by rw [Derivation.smul_apply, smul_eq_mul, smul_eq_mul, RingHom.id_apply]; ring

theorem main :
    ∀ (k A : Type) [CommRing k] [CommRing A] [Algebra k A],
      (∀ α : Derivation k A A →ₗ[A] A, Closed α → ∃! τ : Dop k A ≃ₐ[k] Dop k A, IsTwist α τ) ∧
      (IsTwist (0 : Derivation k A A →ₗ[A] A) (AlgEquiv.refl : Dop k A ≃ₐ[k] Dop k A) ∧
        ∀ (α β : Derivation k A A →ₗ[A] A) (σ τ : Dop k A ≃ₐ[k] Dop k A), IsTwist α σ → IsTwist β τ →
          IsTwist (α + β) (σ.trans τ)) ∧
      (∃! ρ : Dop k A →ₐ[k] Module.End k A, IsStandard ρ) ∧
      (∀ ρ : Dop k A →ₐ[k] Module.End k A, IsStandard ρ →
        (∀ g : Aˣ, Closed (dlog (k := k) g) ∧ ∀ τ : Dop k A ≃ₐ[k] Dop k A, IsTwist (dlog g) τ →
          ∀ (P : Dop k A) (s : A), ρ P (g * s) = g * ρ (τ P) s) ∧
        (∀ ρ' : Dop k A →ₐ[k] Module.End k A, (∀ a s, ρ' (fn a) s = a * s) →
          ∃! ω : Derivation k A A →ₗ[A] A, Closed ω ∧ ∀ τ : Dop k A ≃ₐ[k] Dop k A, IsTwist ω τ →
            ∀ P, ρ' P = ρ (τ P))) := by
  sorry

end OMA.S_mo_451292
