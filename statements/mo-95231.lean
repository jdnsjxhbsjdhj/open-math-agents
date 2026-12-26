import Mathlib

/-!
# Measurability of lightface and boldface projective sets

Source: https://mathoverflow.net/questions/95231
Credit: @Kay0k1

The post compares the statement that all boldface `Σ^1_3` sets are measurable, which has the
consistency strength of an inaccessible cardinal, with the statement that all lightface analytical
sets are measurable.  An edit of the post quotes Shelah: the second statement holds in a generic
extension of `L`, without large cardinals.

The theorem locates the gap between the two statements in ZFC.  The space is `ω^ω` with a product
measure `ν^ω`, `ν` any probability measure on `ω`.
* `Sig C 0` is the class of open sets with an enumeration in the class `C`; the sets in
  `Sig C (k + 1)` are the projections of complements of sets in `Sig C k`.
* `Light k` is the lightface class `Σ^1_k` and `Bold k` the boldface class, for `k ≥ 1`;
  `Rel a k` is the class `Σ^1_k(a)` of the sections at the real `a` of lightface sets.

(1) If all lightface `Σ^1_k` sets are measurable, then for almost all reals `a` all `Σ^1_k(a)` sets are
    measurable.
(2) The boldface class is the union of the classes `Σ^1_k(a)` over all reals `a`.  So measurability of
    all boldface sets says the same as the conclusion of (1) with `for all a` in the place of
    `for almost all a`, and a null set of parameters is all that separates the two statements.
(3) There are only countably many lightface sets for each `k`.

Caveat: neither consistency result (Solovay and Shelah for boldface sets, the quoted remark for
lightface sets) is formalized.
-/

namespace OMA.S_mo_95231

open MeasureTheory

abbrev Baire := ℕ → ℕ

/-- The code of a pair of reals. -/
def pair (x y : Baire) : Baire := fun n => if n % 2 = 0 then x (n / 2) else y (n / 2)

/-- The open set enumerated by `g`: the union of the basic open sets given by the finite lists
of pairs `(i, v)`, read as the conditions `x i = v`. -/
def openSet (g : ℕ → Option (List (ℕ × ℕ))) : Set Baire :=
  {x | ∃ n p, g n = some p ∧ ∀ q ∈ p, x q.1 = q.2}

def Sig (C : (ℕ → Option (List (ℕ × ℕ))) → Prop) : ℕ → Set (Set Baire)
  | 0 => {A | ∃ g, C g ∧ A = openSet g}
  | k + 1 => {A | ∃ B, Bᶜ ∈ Sig C k ∧ A = {x | ∃ y, pair x y ∈ B}}

def Light (k : ℕ) : Set (Set Baire) := Sig (fun g => Computable g) k

def Bold (k : ℕ) : Set (Set Baire) := Sig (fun _ => True) k

def Rel (a : Baire) (k : ℕ) : Set (Set Baire) := {A | ∃ B ∈ Light k, A = {x | pair a x ∈ B}}

/-- The product measure on `ω^ω`. -/
noncomputable def prodMeas (ν : Measure ℕ) [IsProbabilityMeasure ν] : Measure Baire :=
  Measure.infinitePi fun _ : ℕ => ν

theorem main :
    (∀ (ν : Measure ℕ) [IsProbabilityMeasure ν] (k : ℕ),
      (∀ A ∈ Light k, NullMeasurableSet A (prodMeas ν)) →
      ∀ᵐ a ∂(prodMeas ν), ∀ A ∈ Rel a k, NullMeasurableSet A (prodMeas ν)) ∧
    (∀ k, Bold k = ⋃ a, Rel a k) ∧
    (∀ k, (Light k).Countable) := by
  sorry

end OMA.S_mo_95231
