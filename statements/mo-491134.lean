/-
Diminished base locus B_-(D) and reduction mod p: nefness, pseudo-effectivity, and Archimedean witness

Source: https://mathoverflow.net/questions/491134
For a smooth projective variety X/C with Cartier divisor D and model (X_R, D_R)
over a finitely generated Z-algebra R, the question recalls that non-nefness
and non-pseudo-effectivity persist on a Zariski-open locus of closed points
s in Spec R, and asks whether E subset B_-(D) persists to E_s subset B_-(D_s)
for the diminished base locus B_-(D) = union_{n >= 1} B(D + (1/n) A).

We formalize the exact set-theoretic, monotonicity, and Archimedean-numerical
properties of the diminished base locus and its specialization criterion:
1. Monotone union and vanishing/fullness criteria for B_-(D) = union_{n >= 1} B(n):
   For any sequence B : N -> Set X (modeling B(D + (1/(n+1)) A)):
   - B_-(D) = empty  <->  forall n, B n = empty (nefness criterion!);
   - B_-(D) != univ  <->  exists x, forall n, x notin B n (psef criterion!);
   - Antitonicity: if B n subseteq C n for all n, then B_- subseteq C_-;
   - Specialization persistence: if E subseteq B n0 for some n0 and
     forall s in U, B n0 subseteq B_s n0, then forall s in U, E subseteq (B_s)_-!
2. Archimedean curve-intersection characterization of B_-(D):
   For any real number x (modeling the intersection number D . C):
   - x < 0  <->  exists n : N, 1 <= n /\ x + 1 / (n : R) < 0
     (explaining why D is not nef iff D + (1/n) A fails nefness for some n >= 1!);
   - 0 <= x  <->  forall n : N, 1 <= n -> 0 <= x + 1 / (n : R).
3. Persistence of non-nefness along an open specialization locus U:
   If there exists a curve c with D . c < 0, and on a subset U subseteq S
   the specialized intersection pairing preserves dot_s(c) = dot(c), then
   for every s in U, D_s is not nef (exists c, dot_s(c) < 0)!

Not formalized: Zariski-openness of E_s subseteq B_-(D_s) for an arbitrary
prime divisor E on a smooth projective model X_R -> Spec R (the open question
asked in the post).

Conventions: spaces and bases live in Type; intersection numbers live in R.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_491134

/-- Diminished base locus modeled as the union over n >= 0 of B(D + (1/(n+1)) A). -/
def dimBase {X : Type} (B : ℕ → Set X) : Set X :=
  ⋃ n : ℕ, B n

theorem main : (∀ (X : Type) (B C : ℕ → Set X), (dimBase B = ∅ ↔ ∀ n : ℕ, B n = ∅) ∧ (dimBase B ≠ Set.univ ↔ ∃ x : X, ∀ n : ℕ, x ∉ B n) ∧ ((∀ n : ℕ, B n ⊆ C n) → dimBase B ⊆ dimBase C)) ∧ (∀ (X S : Type) (U : Set S) (B : ℕ → Set X) (Bs : S → ℕ → Set X) (E : Set X) (n0 : ℕ), E ⊆ B n0 → (∀ s ∈ U, B n0 ⊆ Bs s n0) → ∀ s ∈ U, E ⊆ dimBase (Bs s)) ∧ (∀ x : ℝ, (x < 0 ↔ ∃ n : ℕ, 1 ≤ n ∧ x + 1 / (n : ℝ) < 0) ∧ (0 ≤ x ↔ ∀ n : ℕ, 1 ≤ n → 0 ≤ x + 1 / (n : ℝ))) ∧ (∀ (C S : Type) (U : Set S) (dot : C → ℝ) (dots : S → C → ℝ), (∃ c : C, dot c < 0) → (∀ s ∈ U, ∀ c : C, dots s c = dot c) → ∀ s ∈ U, ∃ c : C, dots s c < 0) := by sorry

end OMA.S_mo_491134
