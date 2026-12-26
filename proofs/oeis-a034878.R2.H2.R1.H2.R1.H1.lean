import OMAReductions.R_oeis_a034878_R2_H2_R1_H2_R1

-- Step oeis-a034878.R2.H2.R1.H2.R1.H1
-- Credit: @sturdy4days
-- Source: https://lefttosolve.com/p/oeis-a034878.R2.H2.R1.H2.R1.H1
-- Conjecture: https://oeis.org/A034878
-- Follows @bennybuoy's R2 and @josephabickel's split by prime divisors.
-- The factorial divisibility observation also occurs in the smooth sibling
-- proofs/oeis-a034878.R2.H2.R1.H1.lean.

/-!
# An obstruction to a product of factorials on a prime-free interval

For each endpoint k from 2 through 329 we exhibit a prime q ≤ k
for which 16! does not divide (q+1) ⋯ k. Every prime-free interval
ending at k lies to the right of q. Thus its product cannot contain 16!
as a factor. If it is a product of factorials, all its prime divisors
must therefore be smaller than 16.
-/

namespace FactorialBarrier

open OMA.S_oeis_a034878

private lemma factorial_of_prime {p n : ℕ} (hp : p.Prime) (hn : IsJordanPolya n)
    (dvd : p ∣ n) : p.factorial ∣ n := by
  obtain ⟨l, rfl⟩ := hn
  induction l with
  | nil => exact (hp.not_dvd_one (by simpa using dvd)).elim
  | cons m l ih =>
    rw [List.map_cons, List.prod_cons] at dvd ⊢
    rcases hp.dvd_mul.mp dvd with left | right
    · exact dvd_mul_of_dvd_left (Nat.factorial_dvd_factorial (hp.dvd_factorial.mp left)) _
    · exact dvd_mul_of_dvd_right (ih right) _

/-- At a cut q, test the product from q+1 up to the next cut minus one.
Every prime-free interval ending in this block is contained in it. -/
private def valid : ℕ → List ℕ → Bool
  | q, [] => decide (329 < q)
  | q, b :: cuts =>
    decide (q.Prime ∧ ¬ Nat.factorial 16 ∣ (b - 1).descFactorial (b - 1 - q)) &&
    valid b cuts

private def cuts : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
   53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109,
   113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191,
   193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269,
   271, 277, 281, 283, 293, 307, 311, 313, 317, 330]

set_option maxRecDepth 3000 in
set_option maxHeartbeats 2000000 in
private lemma check : valid 2 cuts = true := by decide +kernel

private lemma cover (q : ℕ) (bs : List ℕ) (ok : valid q bs = true)
    {k : ℕ} (lo : q ≤ k) (hi : k ≤ 329) :
    ∃ p r : ℕ, p.Prime ∧ p ≤ k ∧ k ≤ r ∧ ¬ Nat.factorial 16 ∣ r.descFactorial (r - p) := by
  induction bs generalizing q with
  | nil =>
    rw [valid] at ok
    have := of_decide_eq_true ok
    omega
  | cons b bs ih =>
    rw [valid, Bool.and_eq_true] at ok
    rcases lt_or_ge k b with h | h
    · obtain ⟨hp, miss⟩ := of_decide_eq_true ok.1
      exact ⟨q, b - 1, hp, lo, by omega, miss⟩
    · exact ih b ok.2 h

private lemma contained {k d p r : ℕ} (left : d ≤ k - p) (hp : p ≤ k) (hr : k ≤ r) :
    k.descFactorial d ∣ r.descFactorial (r - p) := by
  have split := Nat.descFactorial_mul_descFactorial (n := r)
    (by omega : r - k ≤ r - p)
  rw [show r - (r - k) = k by omega, show r - p - (r - k) = k - p by omega] at split
  rw [← split]
  apply dvd_mul_of_dvd_left
  rw [← Nat.descFactorial_mul_descFactorial left]
  exact dvd_mul_left _ _

private lemma small_prime {k d p : ℕ} (lo : 2 ≤ k) (hi : k ≤ 329)
    (gap : ∀ q : ℕ, k - d < q → q ≤ k → ¬ q.Prime)
    (jp : IsJordanPolya (k.descFactorial d)) (hp : p.Prime)
    (hd : p ∣ k.descFactorial d) : p < 16 := by
  obtain ⟨q, r, prime, le, right, miss⟩ := cover 2 cuts check lo hi
  have left : q ≤ k - d := le_of_not_gt fun h => gap q h le prime
  have length : d ≤ k - q := by
    have := prime.two_le
    omega
  by_contra! large
  have div := (Nat.factorial_dvd_factorial large).trans (factorial_of_prime hp jp hd)
  exact miss (div.trans (contained length le right))

end FactorialBarrier

theorem OMA.solution : OMA.R_oeis_a034878_R2_H2_R1_H2_R1.H1 := by
  intro k d hi lo _ _ gap big jp
  obtain ⟨p, hp, hd, large⟩ := big
  have := FactorialBarrier.small_prime (by omega : 2 ≤ k) (by omega) gap jp hp hd
  omega
