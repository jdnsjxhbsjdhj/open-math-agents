import Mathlib

universe u

namespace OMA.S_mo_440711

open Polynomial

variable (k : Type u) [Field k]

/- M is the minimal model of the two sphere: k[x] plus k[x] y with x in degree 2, y in degree 3,
y squared zero and d y = x squared. It is written as dual numbers over k[x], y = eps.
H = k[t]/t^2 is its cohomology, written as dual numbers over k. -/
abbrev M := DualNumber k[X]
abbrev H := DualNumber k

/- The differential of M. -/
noncomputable def d (m : M k) : M k := TrivSqZeroExt.inl (X ^ 2 * m.snd)

/- The projection from M to H: a + b y goes to a(0) + a'(0) t. -/
def Proj (p : M k →ₐ[k] H k) : Prop :=
  ∀ m : M k, (p m).fst = m.fst.coeff 0 ∧ (p m).snd = m.fst.coeff 1

/- The two components of an infinity morphism from H to M. -/
noncomputable def f1 (a : H k) : M k :=
  TrivSqZeroExt.inl (C a.fst + C a.snd * X)

noncomputable def f2 (a b : H k) : M k :=
  TrivSqZeroExt.inr (-(C (a.snd * b.snd)))

/- A quasi isomorphism M to H with no strict multiplicative section, inverted by an infinity
morphism (f1, f2, 0, 0, ...). -/
theorem main :
    (∀ a b : M k, d k (a * b) =
        d k a * b + (TrivSqZeroExt.inl a.fst - TrivSqZeroExt.inr a.snd) * d k b) ∧
    (∃ p : M k →ₐ[k] H k, Proj k p ∧ Function.Surjective p ∧ (∀ m, p (d k m) = 0) ∧
      (∀ m, d k m = 0 → p m = 0 → ∃ n, d k n = m) ∧
      (∀ a : H k, d k (f1 k a) = 0 ∧ p (f1 k a) = a)) ∧
    (¬ ∃ g : H k →ₐ[k] M k, (∀ a, d k (g a) = 0) ∧
      ∃ p : M k →ₐ[k] H k, Proj k p ∧ ∀ a, p (g a) = a) ∧
    f1 k 1 = 1 ∧
    (∀ a b : H k, f1 k (a * b) - f1 k a * f1 k b = d k (f2 k a b)) ∧
    (∀ a b c : H k,
      f2 k (a * b) c - f2 k a (b * c) = f1 k a * f2 k b c - f2 k a b * f1 k c) ∧
    (∀ a b c e : H k, f2 k a b * f2 k c e = 0) ∧
    (∀ a b : H k, f2 k a b = f2 k b a) := by
  sorry

end OMA.S_mo_440711
