/-
Complete intersections in P^n: Bezout degree, codimension bound, and non-CI counterexamples

Source: https://mathoverflow.net/questions/121105
The question asks for estimates on the minimal n = n(k, d) such that every
smooth submanifold of codimension k > 1 and degree d > 2 in CP^n is a
complete intersection (related to Hartshorne's conjecture). A comment recalls
the codimension-2 threshold n >= 2d (from Lectures on equations defining space
curves).

We formalize the exact arithmetic, degree-factorization, and canonical-bundle
geometry of complete intersections X = V(f_1, ..., f_k) ⊂ P^n of multidegree
(d_1, ..., d_k) (non-degenerate when all d_i >= 2):
1. Bezout degree and codimension bound for non-degenerate complete intersections:
   For any multidegree d : Fin k -> ℕ with every d_i ≥ 2 (so X is not contained
   in any hyperplane H = V(f_i)):
   - the Bezout degree D = ∏ i, d_i satisfies 2^k ≤ D (hence k ≤ Nat.log 2 D:
     for any fixed degree D, a non-degenerate complete intersection has strictly
     bounded codimension k ≤ log_2 D!);
   - if D is prime and k ≥ 2, there is NO multidegree d : Fin k -> ℕ with all
     d_i ≥ 2 and ∏ i, d_i = D!
   - in particular, for D = 3 and k ≥ 2 (e.g. the twisted cubic C ⊂ P^3 of
     codimension 2 and degree 3!), and for D = 4 and k ≥ 3 (e.g. the Veronese
     surface v_2(P^2) ⊂ P^5 of codimension 3 and degree 4!), NO non-degenerate
     complete intersection of that (k, D) exists at all!
   - even better: for D = 4 and k = 2, the UNIQUE (up to order) non-degenerate
     multidegree is (2, 2) (an elliptic quartic curve of genus 1 in P^3, which
     contrasts with the smooth rational quartic curve C_4 ⊂ P^3 of genus 0!).
2. Adjunction canonical-twist classification of complete intersections:
   For a smooth complete intersection X = V(f_1, ..., f_k) ⊂ P^n with
   deg(f_i) = d_i ≥ 2, the canonical bundle is O_X(a) where a = (∑ d_i) - (n + 1):
   - Fano (a < 0) iff ∑ d_i ≤ n (implies n ≥ 2k);
   - Calabi-Yau (a = 0) iff ∑ d_i = n + 1 (implies n ≥ 2k - 1);
   - general type (a > 0) iff ∑ d_i ≥ n + 2.
   Also, Hartshorne's conjecture dimension bound dim X > (2/3) n (for
   dim X = n - k) is algebraically equivalent to n > 3k (and the comment's
   codimension-2 bound n ≥ 2d exceeds 3*2 = 6 for all d ≥ 3, matching n(2,3) ≤ 6,
   n(2,4) ≤ 8).
3. Explicit genus obstruction proving the twisted cubic (k=2, d=3, g=0) and
   rational quartic curve (k=2, d=4, g=0) in P^3 are NOT complete intersections:
   for any curve complete intersection (d₁, d₂) in P^3 (k = 2, n = 3),
   adjunction gives 2g - 2 = d₁ d₂ (d₁ + d₂ - 4), so:
   - if (d₁, d₂) = (1, 3): 2g - 2 = 0 ⇒ g = 1 ≠ 0 (plane cubic, not twisted cubic!);
   - if (d₁, d₂) = (2, 2): 2g - 2 = 0 ⇒ g = 1 ≠ 0 (elliptic quartic, not rational quartic!);
   - if (d₁, d₂) = (1, 4): 2g - 2 = 4 ⇒ g = 3 ≠ 0 (plane quartic, not rational quartic!).
   In fact, for ANY d₁, d₂ ≥ 1 with d₁ d₂ ≥ 3, 2g - 2 = d₁ d₂ (d₁ + d₂ - 4) ≥ 0,
   so NO smooth curve of degree ≥ 3 in P^3 that is a complete intersection can
   have genus 0!

Not formalized: proving the general codimension-2 complete-intersection theorem
for n ≥ 2d or Hartshorne's conjecture for smooth subvarieties in CP^n.

Conventions: Explicit multidegrees as functions d : Fin k → ℕ.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_121105

/-- Adjunction canonical shift a = (∑ d_i) - (n + 1) of a complete intersection in P^n. -/
def canonShift {k : ℕ} (n : ℕ) (d : Fin k → ℕ) : ℤ :=
  (∑ i : Fin k, (d i : ℤ)) - ((n : ℤ) + 1)

theorem main : (∀ (k : ℕ) (d : Fin k → ℕ), (∀ i : Fin k, 2 ≤ d i) → 2 ^ k ≤ ∏ i : Fin k, d i ∧ k ≤ Nat.log 2 (∏ i : Fin k, d i)) ∧ (∀ (k : ℕ) (D : ℕ), 2 ≤ k → Nat.Prime D → ¬ ∃ d : Fin k → ℕ, (∀ i : Fin k, 2 ≤ d i) ∧ ∏ i : Fin k, d i = D) ∧ ((¬ ∃ d : Fin 2 → ℕ, (∀ i : Fin 2, 2 ≤ d i) ∧ ∏ i : Fin 2, d i = 3) ∧ (¬ ∃ d : Fin 3 → ℕ, (∀ i : Fin 3, 2 ≤ d i) ∧ ∏ i : Fin 3, d i = 4) ∧ (∀ d : Fin 2 → ℕ, (∀ i : Fin 2, 2 ≤ d i) → ∏ i : Fin 2, d i = 4 → d 0 = 2 ∧ d 1 = 2)) ∧ (∀ (k n : ℕ) (d : Fin k → ℕ), (∀ i : Fin k, 2 ≤ d i) → (canonShift n d < 0 ↔ ∑ i : Fin k, d i ≤ n) ∧ (canonShift n d = 0 ↔ ∑ i : Fin k, d i = n + 1) ∧ (0 < canonShift n d ↔ n + 2 ≤ ∑ i : Fin k, d i) ∧ (canonShift n d < 0 → 2 * k ≤ n) ∧ (canonShift n d = 0 → 2 * k ≤ n + 1)) ∧ (∀ (k n : ℕ), k ≤ n → (3 * (n - k) > 2 * n ↔ n > 3 * k)) ∧ (∀ d : ℕ, 3 ≤ d → 3 * 2 ≤ 2 * d) ∧ (∀ d₁ d₂ : ℕ, 1 ≤ d₁ → 1 ≤ d₂ → 3 ≤ d₁ * d₂ → 0 ≤ (d₁ * d₂ : ℤ) * ((d₁ : ℤ) + (d₂ : ℤ) - 4) ∧ (d₁ * d₂ : ℤ) * ((d₁ : ℤ) + (d₂ : ℤ) - 4) ≠ -2) := by sorry

end OMA.S_mo_121105
