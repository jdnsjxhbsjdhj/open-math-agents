/-
Grothendieck ring scissor relations: [∅] = 0, [X] = [X_red], inclusion-exclusion, and realizations

Source: https://mathoverflow.net/questions/121984
Recalling the Grothendieck ring of varieties K₀(Var_k) defined by cut-and-paste
scissor relations [X] = [U] + [Y] (noting that [X] = [X_red] because [∅] = 0,
so varieties, schemes, and algebraic spaces yield isomorphic K₀), the question
asks what happens for higher underived stacks.

We formalize the exact universal algebraic properties of ANY scissor invariant
(modeling the universal ring map from K₀(Var_k) and realizations like χ_c or #𝔽_q):
Given ANY commutative ring R and ANY class assignment cls : Finset α → R
(on a finite stratification/algebra of locally closed pieces!) satisfying the
scissor relation (Disjoint A B → cls (A ∪ B) = cls A + cls B):
1. Empty vanishing: cls ∅ = 0 (hence nilpotent thickening [X] = [X_red] + [∅] = [X_red]!);
2. Inclusion–exclusion: cls (A ∪ B) + cls (A ∩ B) = cls A + cls B for ALL A, B;
3. Finite stratification additivity: for ANY finite pairwise-disjoint family
   S : Fin m → Finset α, cls (univ.biUnion S) = ∑ i, cls (S i)!
4. Cardinality & Euler realization: cls S = (S.card : R) satisfies ALL scissor
   relations AND is multiplicative on products (Finset.product):
   ((S ×ˢ T).card : R) = (S.card : R) * (T.card : R)!
5. Quotient-stack localization formula (analog of [BG] = 1/[G] in K₀(Stacks)):
   For ANY commutative ring R and ANY unit g : Rˣ, if cls(X) = g * cls(X / G),
   then cls(X / G) = g⁻¹ * cls(X)!

Not formalized: constructing K₀ of higher underived Artin stacks or comparing
it with Toën's Grothendieck ring of derived stacks.

Conventions: Explicit universes u, v; scissor relations over Finset α into
any commutative ring R.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_121984

universe u v

theorem main : (∀ (α : Type u) [DecidableEq α] (R : Type v) [CommRing R] (cls : Finset α → R), (∀ A B : Finset α, Disjoint A B → cls (A ∪ B) = cls A + cls B) → cls ∅ = 0 ∧ (∀ A B : Finset α, cls (A ∪ B) + cls (A ∩ B) = cls A + cls B) ∧ (∀ (m : ℕ) (S : Fin m → Finset α), (∀ i j : Fin m, i ≠ j → Disjoint (S i) (S j)) → cls (Finset.univ.biUnion S) = ∑ i : Fin m, cls (S i))) ∧ (∀ (α β : Type u) [DecidableEq α] [DecidableEq β] (R : Type v) [CommRing R], (∀ A B : Finset α, Disjoint A B → ((A ∪ B).card : R) = (A.card : R) + (B.card : R)) ∧ (∀ (A : Finset α) (B : Finset β), ((A ×ˢ B).card : R) = (A.card : R) * (B.card : R))) ∧ (∀ (R : Type v) [CommRing R] (g : Rˣ) (x q : R), x = g.val * q → q = g.inv * x) := by sorry

end OMA.S_mo_121984
