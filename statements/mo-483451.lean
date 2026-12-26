import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.FieldTheory.Finite.Basic

/-!
Source: https://mathoverflow.net/questions/483451
Credit: @Kay0k1

Single vanishing cycle criterion for projective ramification. Work on
J[n] as an F_n vector space, with tame parameter t ranging over F_n.
Assume the Picard-Lefschetz description of the entire inertia image:
the pairing f with a nonzero vanishing cycle v is onto, f(v)=0,
and the thickness is the discriminant exponent e. Ramification in
the fixed field modulo signs means some inertia operator is neither
identity nor negative identity. We determine the whole kernel modulo
signs and give the sharp threshold in this case, including e=1.
No assertion that the discriminant alone implies this geometric
description for arbitrary bad models is made.
-/

namespace OMA.S_mo_483451

def trivialSign {V : Type} [AddCommGroup V] (T : V → V) : Prop :=
  (∀ x, T x = x) ∨ (∀ x, T x = -x)

theorem main :
    ∀ (n : ℕ) [Fact n.Prime] (V : Type) [AddCommGroup V] [Module (ZMod n) V]
      (v : V) (f : V →ₗ[ZMod n] ZMod n) (e : ℕ) (T : ZMod n → V → V),
      2 < n → v ≠ 0 → f v = 0 → Function.Surjective f →
      (∀ t x, T t x = x + ((e : ZMod n) * t * f x) • v) →
      (∀ t, trivialSign (T t) ↔ n ∣ e ∨ t = 0) ∧
      ((∃ t, ¬ trivialSign (T t)) ↔ ¬ n ∣ e) ∧
      (0 < e → e < n → ∀ t, t ≠ 0 → ¬ trivialSign (T t)) := by
  sorry

end OMA.S_mo_483451
