import OMAReductions.R_oeis_a374379_R1
import Mathlib

/-!
# A374379: force prime order by an envelope on earlier adjacent products

Credit: @Zihanbubu. Source: David James Sycamore, https://oeis.org/A374379.
See also the prime support approach of #254959. Instead of tracking earlier
prime powers, we bound a numerical statistic of an entire prefix. For
every prime term p, every pair strictly before it should have product
less than the primorial through p. H2 is a sufficient conjecture.
The prime term need not be the first occurrence of its prime as a factor.
-/

namespace OMA.R_oeis_a374379_R1_H3_R1
open OMA.S_oeis_a374379

/-- All the primes below q can be stripped off the preceding product at once. -/
def H1 : Prop :=
  ∀ x q t : ℕ, 0 < x → q.Prime → rad (x * q) = primorial t →
    ∀ m < q, primorial m ∣ x

/-- Upper envelope without any primality restriction on the adjacent pair. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsA374379 a → ∀ j : ℕ, 1 ≤ j → (a j).Prime →
    ∀ k : ℕ, 1 ≤ k → k + 1 < j → a k * a (k+1) < primorial (a j)

theorem strip_pair : H1 := by
  intro x q t hx hq eq m hm
  have hmem : q ∈ (x*q).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq, dvd_mul_left q x, (Nat.mul_pos hx hq.pos).ne'⟩
  have qt : q ≤ t := by
    apply hq.dvd_primorial_iff.mp
    rw [← eq]
    exact Finset.dvd_prod_of_mem (fun z : ℕ => z) hmem
  have dv : primorial m ∣ x*q := by
    refine (primorial_dvd_primorial (hm.le.trans qt)).trans ?_
    rw [← eq]
    exact Nat.prod_primeFactors_dvd _
  have cp : Nat.Coprime q (primorial m) :=
    hq.coprime_iff_not_dvd.mpr (fun a => (not_le_of_gt hm) (hq.dvd_primorial_iff.mp a))
  exact cp.symm.dvd_of_dvd_mul_right dv

theorem main : H1 → H2 → OMA.R_oeis_a374379_R1.H3 := by
  intro strip bound a ha i j hi hij pi pj
  have hj : 3 ≤ j := by
    by_contra hn
    have h : i = 1 := by omega
    rw [h, ha.1] at pi
    exact Nat.not_prime_one pi
  have ne : a i ≠ a j := (ha.2.2 j hj).1.2.1 i hi hij
  by_contra h
  have lt : a j < a i := by omega
  have i3 : 3 ≤ i := by
    have two := pj.two_le
    by_contra hn
    rcases (show i = 1 ∨ i = 2 by omega) with h1|h2
    · rw [h1, ha.1] at lt
      omega
    · rw [h2, ha.2.1] at lt
      omega
  have pos (n : ℕ) (hn : 1 ≤ n) : 0 < a n := by
    by_cases h3 : 3 ≤ n
    · exact (ha.2.2 n h3).1.1
    rcases (show n = 1 ∨ n = 2 by omega) with h1|h2
    · simp [h1, ha.1]
    · simp [h2, ha.2.1]
  have hp := Nat.mul_pos (pos (i-2) (by omega)) (pos (i-1) (by omega))
  obtain ⟨t,eq⟩ := (ha.2.2 i i3).1.2.2.2
  have lower := Nat.le_of_dvd hp (strip _ _ t hp pi eq _ lt)
  have upper := bound a ha j (by omega) pj (i-2) (by omega) (by omega)
  rw [show i-2+1 = i-1 by omega] at upper
  exact (not_le_of_gt upper) lower

end OMA.R_oeis_a374379_R1_H3_R1
