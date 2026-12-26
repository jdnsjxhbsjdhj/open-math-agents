import Mathlib

/-!
# Kruskal's view of surreal numbers: germs of real functions at infinity

Source: https://mathoverflow.net/questions/164989
Credit: @Kay0k1

The post asks about Kruskal's point of view, in which surreal numbers are modelled by the
asymptotic behaviour of real functions as x tends to infinity. Comparing two functions
eventually is the natural order on such germs. The statement records why the germs must be
restricted (to a Hardy field) and what the restricted structure looks like.

1. On all germs the eventual order is not total: sin is neither eventually nonpositive nor
   eventually nonnegative.
2. All germs do not form a field: there are two germs, neither eventually zero, whose product is
   zero.
3. A nonzero real polynomial is eventually positive or eventually negative.
4. On germs of rational functions the eventual order is total, so they form an ordered field.
5. The germ of x is larger than every real number (an infinite element, like omega), and the germ
   of 1 / x is positive and smaller than every positive real (an infinitesimal, like 1 / omega),
   so the ordered field is non-archimedean.
6. exp is eventually larger than every polynomial (a new infinite level above all powers of x).
7. log is infinite but eventually smaller than every positive real power of x.

Scope: these are germ-level facts. No surreal number, no isomorphism with surreal numbers, and no
Hardy field beyond rational functions are formalized.
-/

namespace OMA.S_mo_164989

open Filter

/-- The germ of `f` at `+∞` is at most that of `g`. -/
def EvLe (f g : ℝ → ℝ) : Prop := ∀ᶠ x in atTop, f x ≤ g x

/-- The germs of `f` and `g` at `+∞` coincide. -/
def EvEq (f g : ℝ → ℝ) : Prop := ∀ᶠ x in atTop, f x = g x

/-- The rational function `p / q`, as a real function. -/
noncomputable def ratFun (p q : Polynomial ℝ) : ℝ → ℝ := fun x => p.eval x / q.eval x

theorem main :
    (¬ EvLe Real.sin 0 ∧ ¬ EvLe 0 Real.sin) ∧
    (∃ f g : ℝ → ℝ, ¬ EvEq f 0 ∧ ¬ EvEq g 0 ∧ EvEq (f * g) 0) ∧
    (∀ p : Polynomial ℝ, p ≠ 0 →
      (∀ᶠ x in atTop, 0 < p.eval x) ∨ (∀ᶠ x in atTop, p.eval x < 0)) ∧
    (∀ p q r s : Polynomial ℝ, q ≠ 0 → s ≠ 0 →
      EvLe (ratFun p q) (ratFun r s) ∨ EvLe (ratFun r s) (ratFun p q)) ∧
    ((∀ c : ℝ, ∀ᶠ x in atTop, c < x) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop, 0 < 1 / x ∧ 1 / x < ε)) ∧
    (∀ p : Polynomial ℝ, ∀ᶠ x in atTop, p.eval x < Real.exp x) ∧
    ((∀ c : ℝ, ∀ᶠ x in atTop, c < Real.log x) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop, Real.log x < x ^ ε)) := by
  sorry

end OMA.S_mo_164989
