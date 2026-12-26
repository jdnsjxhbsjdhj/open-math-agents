import Mathlib

/-!
# Grade restriction windows for the standard flop

Source: https://mathoverflow.net/questions/426011

The post asks how GIT wall-crossing and grade restriction windows lead to the derived
equivalences predicted by Bondal and Orlov. This file proves the cohomology computation behind
the basic example.

G_m acts on V = A^p x A^q with weight 1 on x_1, ..., x_p and weight -1 on y_1, ..., y_q. The two
GIT quotients are X_plus (some x_i nonzero) and X_minus (some y_j nonzero); for p = q this is the
standard flop, and for p = q = 2 the Atiyah flop. The character of weight d gives line bundles
O(d) on both sides, and H^*(X_plus, O(d)) is the weight d part of the Cech cohomology of the
cover by the charts x_i nonzero; similarly for X_minus with y_j.

Everything is torus graded, so it is written with monomials. E p q is the set of exponent vectors.
* sec D: functions with monomials that may have negative exponents only at variables in D. This is
  the ring of functions on the locus where all variables in D are invertible.
* wt d: the functions of weight d.
* H0 T d: the weight d functions regular on each chart of T, that is global sections of O(d).
* Htop T d: weight d functions on the intersection of all charts of T, modulo sums of functions
  that extend over the intersection of all charts but one. This is the last Cech group.

main states, for p, q >= 2:
1. on both sides the global sections of O(d) are the weight d polynomials on V;
2. the top cohomology of O(d) vanishes on X_plus iff d > -p, and on X_minus iff d < q;
3. (windows) for a set I of characters, the top cohomology of all O(b - a) with a, b in I vanishes
   on both sides if and only if I lies in an interval of min(p, q) consecutive integers.

So for p = q = n the line bundles O(c), ..., O(c + n - 1) have on X_plus and X_minus the same
morphism spaces, computed by the same polynomials on V, and no top Ext groups, and windows cannot
be larger.

Scope: for p = q = 2 the two groups are all the Cech cohomology, in general the intermediate
groups (which vanish) are not treated. That these bundles generate the derived category, and hence
the derived equivalence itself, is not formalized. Only this toric local model is covered.
-/

namespace OMA.S_mo_426011

/-- Exponent vectors of Laurent monomials in x_1, ..., x_p, y_1, ..., y_q. -/
abbrev E (p q : ℕ) : Type := Fin p ⊕ Fin q → ℤ

/-- The weight of a monomial: 1 for each x and -1 for each y. -/
def weight {p q : ℕ} (e : E p q) : ℤ := ∑ i, e (Sum.inl i) - ∑ j, e (Sum.inr j)

/-- The quotient of A by its intersection with N. -/
abbrev ModOut (k : Type) {M : Type} [Ring k] [AddCommGroup M] [Module k M] (A N : Submodule k M) :
    Type := A ⧸ N.submoduleOf A

section
variable (k : Type) [Field k] {p q : ℕ}

/-- Functions on the locus where the variables in D are invertible. -/
noncomputable def sec (D : Finset (Fin p ⊕ Fin q)) : Submodule k (E p q →₀ k) :=
  Finsupp.supported k k {e | ∀ i, i ∉ D → 0 ≤ e i}

/-- Functions of weight d. -/
noncomputable def wt (d : ℤ) : Submodule k (E p q →₀ k) := Finsupp.supported k k {e | weight e = d}

/-- Global sections of O(d) on the union of the charts indexed by T. -/
noncomputable def H0 (T : Finset (Fin p ⊕ Fin q)) (d : ℤ) : Submodule k (E p q →₀ k) :=
  (⨅ i ∈ T, sec k {i}) ⊓ wt k d

/-- The last Cech cohomology group of O(d) for the charts indexed by T. -/
abbrev Htop (T : Finset (Fin p ⊕ Fin q)) (d : ℤ) : Type :=
  ModOut k (sec k T ⊓ wt k d) (⨆ i ∈ T, sec k (T.erase i) ⊓ wt k d)
end

/-- The charts x_i nonzero of X_plus. -/
def plus (p q : ℕ) : Finset (Fin p ⊕ Fin q) := Finset.univ.map Function.Embedding.inl

/-- The charts y_j nonzero of X_minus. -/
def minus (p q : ℕ) : Finset (Fin p ⊕ Fin q) := Finset.univ.map Function.Embedding.inr

theorem main : ∀ (k : Type) [Field k] (p q : ℕ), 2 ≤ p → 2 ≤ q →
    (∀ d : ℤ, H0 k (plus p q) d = sec k ∅ ⊓ wt k d ∧ H0 k (minus p q) d = sec k ∅ ⊓ wt k d) ∧
    (∀ d : ℤ, (Subsingleton (Htop k (plus p q) d) ↔ -(p : ℤ) < d) ∧
      (Subsingleton (Htop k (minus p q) d) ↔ d < q)) ∧
    (∀ I : Set ℤ, (∀ a ∈ I, ∀ b ∈ I, Subsingleton (Htop k (plus p q) (b - a)) ∧
        Subsingleton (Htop k (minus p q) (b - a))) ↔
      ∃ c : ℤ, I ⊆ Set.Ico c (c + min p q)) := by
  sorry

end OMA.S_mo_426011
