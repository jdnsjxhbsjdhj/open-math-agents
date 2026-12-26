/-
Uniquely projective schemes: Picard rank 1 criterion and P^1 x P^1 contrast

Source: https://mathoverflow.net/questions/326772
A connected proper scheme X over a field is called uniquely projective if at
least one smooth very ample divisor exists and all smooth very ample divisors
of minimum H^0 are rationally equivalent. A comment notes that all smooth
complete intersections of dimension >= 3 in projective space have this property.

We formalize the exact divisor-class criterion (from Pic(X) ~= Z), the
well-ordering existence of minimal h^0, and the Picard-rank-2 contrast on
P^1 x P^1:
1. Rank-1 Picard uniqueness criterion: given a divisor-class group Cl equipped
   with an injective degree homomorphism deg : Cl ->+ Z (e.g. deg : Pic(X) ~= Z
   via Grothendieck-Lefschetz for complete intersections of dim >= 3) and a
   section-count function h0 : Cl -> Nat that factors strictly monotonically
   through deg on a nonempty set V subset Cl of very ample classes
   (exists f : Z -> Nat, StrictMonoOn f (deg '' V) /\ forall D in V, h0 D = f (deg D)),
   then:
   - there exists a class D0 in V minimizing h0 over V;
   - ANY two classes D1, D2 in V attaining this minimum h0 satisfy D1 = D2
     (hence are rationally/linearly equivalent — X is uniquely projective!).
2. Trivial Picard group (Spec k, Subsingleton Cl): any two classes D1, D2 in Cl
   are equal.
3. Picard-rank-2 contrast on P^1 x P^1 (Cl = Z x Z, bidegree (a, b) with
   h^0(O(a, b)) = (a + 1) * (b + 1) for a, b >= 0): the very ample bidegrees
   (2, 1) and (1, 2) are distinct in Z x Z yet have identical h^0 = 6 (showing
   that equal h^0 fails to force linear equivalence once rank Pic >= 2), while
   the unique minimum among very ample bidegrees (a >= 1, b >= 1) is (1, 1)
   with h^0 = 4.

Not formalized: Grothendieck-Lefschetz theorem Pic(X) ~= Z for smooth complete
intersections of dimension >= 3 in P^N.

Conventions: Picard groups Cl live in universe u.
Credit: @yhay81
-/
import Mathlib

universe u

namespace OMA.S_mo_326772

/-- Section count h^0(P^1 x P^1, O(a, b)) = (a + 1)(b + 1) for a, b : Nat. -/
def h0P1P1 (p : ℕ × ℕ) : ℕ := (p.1 + 1) * (p.2 + 1)

theorem main : (∀ (Cl : Type u) [AddCommGroup Cl] (deg : Cl →+ ℤ) (V : Set Cl) (h0 : Cl → ℕ) (f : ℤ → ℕ), Function.Injective deg → V.Nonempty → StrictMonoOn f (deg '' V) → (∀ D ∈ V, h0 D = f (deg D)) → ∃ D0 ∈ V, (∀ D ∈ V, h0 D0 ≤ h0 D) ∧ (∀ D1 ∈ V, ∀ D2 ∈ V, h0 D1 = h0 D0 → h0 D2 = h0 D0 → D1 = D2)) ∧ (∀ (Cl : Type u) [AddCommGroup Cl] [Subsingleton Cl] (D1 D2 : Cl), D1 = D2) ∧ (((2 : ℕ), (1 : ℕ)) ≠ ((1 : ℕ), (2 : ℕ)) ∧ h0P1P1 (2, 1) = 6 ∧ h0P1P1 (1, 2) = 6 ∧ h0P1P1 (2, 1) = h0P1P1 (1, 2) ∧ (∀ p : ℕ × ℕ, 1 ≤ p.1 → 1 ≤ p.2 → 4 ≤ h0P1P1 p ∧ (h0P1P1 p = 4 ↔ p = (1, 1)))) := by sorry

end OMA.S_mo_326772
