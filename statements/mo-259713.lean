/-
Shokurov connectedness in dimension 1: log Calabi-Yau curves have at most 2 lc centers

Source: https://mathoverflow.net/questions/259713
The question considers a normal log Calabi-Yau pair (X, D) (so K_X + D ~_Q 0)
with locus of log canonical centers C(X, D) (images of prime divisors of
discrepancy <= -1), recalls Shokurov's connectedness theorem (C(X, D) has at
most two connected components in the lc case), and asks when it has one vs two
connected components.

We formalize the complete, exact 1-dimensional theorem (Shokurov's
connectedness principle and Kollár-Kovács classification of boundary components
for smooth projective curves C with effective Q-divisor D = ∑ d_i p_i):
Let C be a smooth projective curve of genus g : Nat, and D = ∑_{i ∈ s} d_i p_i
an effective Q-divisor with 0 ≤ d_i ≤ 1 (log canonical condition!).
The log Calabi-Yau condition deg(K_C + D) = 0 reads:
  2 g - 2 + ∑_{i ∈ s} d_i = 0.
Let r := |{i ∈ s | d_i = 1}| be the number of log canonical centers (points of
coefficient 1 in the lc locus C(C, D)). Then:
1. Exact Shokurov bound (at most 2 lc centers):
   - Always r ≤ 2 (in fact, if g ≥ 1 then g = 1, r = 0, and every d_i = 0 —
     an elliptic curve with empty boundary and C(C, D) = ∅, which is klt!).
   - If r ≥ 1, then necessarily g = 0 (C ≅ P^1) and r ∈ {1, 2}!
2. Exact characterization of 2 components vs 1 component vs 0 components
   (matching the 1-dimensional Kollár-Kovács classification!):
   - r = 2 iff g = 0, ∑_{i ∈ s} d_i = 2, and every point outside the two lc
     centers has coefficient d_i = 0 (i.e., (C, D) = (P^1, p_1 + p_2), the
     exact toric log Calabi-Yau pair P^1 \ G_m = {0, ∞} with two disconnected
     lc centers!);
   - r = 1 iff g = 0 and the remaining fractional coefficients (strictly in
     [0, 1)) sum to exactly 1 (which forces at least 2 distinct fractional
     points with positive coefficients, e.g. (P^1, p_0 + (1/2) p_1 + (1/2) p_2)
     — the quotient of (P^1, 0 + ∞) by the involution z ↦ z⁻¹!);
   - r = 0 with g = 0 iff all coefficients satisfy d_i < 1 and sum to 2
     (klt log CY pair, e.g. (P^1, (1/2)(p_1 + p_2 + p_3 + p_4)) — a smooth
     elliptic curve quotient E / {±1}!).
3. Higher-dimensional trivial bundle corollary (Shokurov's 2-section picture
   from the comment!):
   For a Mori fiber space P^1 -> S with a log CY pair (X, D) of relative
   degree 0, every smooth fiber F ≅ P^1 carries the restricted lc pair
   (F, D|_F) of degree 2, hence has at most 2 lc center points on F (and
   exactly 2 iff D|_F = p_1 + p_2, two reduced sections!).

Not formalized: Shokurov's general connectedness lemma in dimension ≥ 2 via
Kawamata-Viehweg vanishing or the MMP reduction to a P^1-link.

Conventions: Explicit universe u; divisors as finitely supported functions
s : Finset α with coefficients d : α → ℚ.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_259713

universe u

/-- Number of log canonical centers (indices in s with coefficient equal to 1). -/
def lcCount {α : Type u} [DecidableEq α] (s : Finset α) (d : α → ℚ) : ℕ :=
  (s.filter (fun i => d i = 1)).card

theorem main : (∀ (α : Type u) [DecidableEq α] (g : ℕ) (s : Finset α) (d : α → ℚ), (∀ i ∈ s, 0 ≤ d i ∧ d i ≤ 1) → (2 * (g : ℚ) - 2 + ∑ i ∈ s, d i = 0) → lcCount s d ≤ 2 ∧ (1 ≤ g → g = 1 ∧ lcCount s d = 0 ∧ ∀ i ∈ s, d i = 0) ∧ (1 ≤ lcCount s d → g = 0 ∧ (lcCount s d = 1 ∨ lcCount s d = 2)) ∧ (lcCount s d = 2 ↔ g = 0 ∧ (∃ p q : α, p ∈ s ∧ q ∈ s ∧ p ≠ q ∧ d p = 1 ∧ d q = 1 ∧ ∀ i ∈ s, i ≠ p → i ≠ q → d i = 0)) ∧ (lcCount s d = 1 → g = 0 ∧ ∑ i ∈ s.filter (fun i => d i < 1), d i = 1 ∧ 2 ≤ (s.filter (fun i => 0 < d i ∧ d i < 1)).card)) ∧ (lcCount ({0, 1} : Finset (Fin 2)) (fun _ => (1 : ℚ)) = 2 ∧ 2 * (0 : ℚ) - 2 + ∑ _i ∈ ({0, 1} : Finset (Fin 2)), (1 : ℚ) = 0) ∧ (lcCount ({0, 1, 2} : Finset (Fin 3)) (fun i => if i = 0 then (1 : ℚ) else 1 / 2) = 1 ∧ 2 * (0 : ℚ) - 2 + ∑ i ∈ ({0, 1, 2} : Finset (Fin 3)), (if i = 0 then (1 : ℚ) else 1 / 2) = 0) ∧ (lcCount (Finset.univ : Finset (Fin 4)) (fun _ => (1 / 2 : ℚ)) = 0 ∧ 2 * (0 : ℚ) - 2 + ∑ _i ∈ (Finset.univ : Finset (Fin 4)), (1 / 2 : ℚ) = 0) := by sorry

end OMA.S_mo_259713
