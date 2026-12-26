import OMAReductions.R_Erdos932_erdos_932_R1

/-!
Count starts of length-y windows containing two divisors of a factorial power.
A first-moment sieve charges each such start once for every prime in its window.
A strict surplus leaves a window with no primes. The exponent can be arbitrarily
large, so the factorial power imposes no fixed bound on prime multiplicities.
-/

namespace OMA.R_Erdos932_erdos_932_R1_H2_R1

open scoped Classical

/-- A block of composite numbers above the Nth prime lies in a single later gap. -/
def H1 : Prop :=
  ∀ N x y : ℕ, Nat.nth Nat.Prime N ≤ x →
    (∀ p : ℕ, x < p → p ≤ x + y → ¬ p.Prime) →
    ∃ r : ℕ, N ≤ r ∧ Nat.nth Nat.Prime r ≤ x ∧ x + y < Nat.nth Nat.Prime r.succ

theorem enclosure : H1 := by
  intro N x y hN hfree
  have hi := Nat.infinite_setOfPred_prime
  let k := Nat.count Nat.Prime (x + 1)
  have hk : N < k := (Nat.lt_nth_iff_count_lt hi).mpr (Nat.lt_succ_of_le hN)
  have hu : x + 1 ≤ Nat.nth Nat.Prime k := Nat.le_nth_count hi _
  refine ⟨k - 1, by omega, ?_, ?_⟩
  · have h : k - 1 < k := by omega
    exact Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count (p := Nat.Prime) (n := x + 1) h)
  · rw [show (k - 1).succ = k by omega]
    exact lt_of_not_ge fun h => hfree _ hu h (Nat.prime_nth_prime k)

/-- First-moment estimate on arbitrarily far out blocks. The right side
counts incidences with primes, including repeats across overlapping windows. -/
def H2 : Prop :=
  let starts := fun A B y e : ℕ =>
    (Finset.Icc A B).filter fun x =>
      1 < ((Finset.Ioc x (x + y)).filter fun m => m ∣ (Nat.factorial y) ^ e).card
  ∀ L : ℕ, ∃ A B y e : ℕ, L ≤ A ∧
    (∑ x ∈ starts A B y e, ((Finset.Ioc x (x + y)).filter Nat.Prime).card) <
      (starts A B y e).card

theorem main : H1 → H2 → OMA.R_Erdos932_erdos_932_R1.H2 := by
  intro hgap hsieve N
  obtain ⟨A, B, y, e, hA, hlt⟩ := hsieve (Nat.nth Nat.Prime N)
  let starts := fun A B y e : ℕ =>
    (Finset.Icc A B).filter fun x =>
      1 < ((Finset.Ioc x (x + y)).filter fun m => m ∣ (Nat.factorial y) ^ e).card
  have hex : ∃ x ∈ starts A B y e, ∀ p : ℕ, x < p → p ≤ x + y → ¬ p.Prime := by
    by_contra! h
    apply hlt.not_ge
    calc
      _ = ∑ _x ∈ starts A B y e, (1 : ℕ) := by simp [starts]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro x hx
        obtain ⟨p, hp, hpy, hprime⟩ := h x hx
        exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr
          ⟨Finset.mem_Ioc.mpr ⟨hp, hpy⟩, hprime⟩⟩
  obtain ⟨x, hx, hfree⟩ := hex
  obtain ⟨hxAB, hc⟩ := Finset.mem_filter.mp hx
  obtain ⟨r, hr, hlo, hhi⟩ := hgap N x y (hA.trans (Finset.mem_Icc.mp hxAB).1) hfree
  refine ⟨r, hr, ?_⟩
  let D := (Finset.Ioc x (x + y)).filter fun m => m ∣ (Nat.factorial y) ^ e
  have good : ∀ m ∈ D, Nat.nth Nat.Prime r < m ∧ m < Nat.nth Nat.Prime r.succ ∧
      ∀ q : ℕ, q.Prime → q ∣ m → q < Nat.nth Nat.Prime r.succ - Nat.nth Nat.Prime r := by
    intro m hm
    obtain ⟨hi, hd⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm1, hm2⟩ := Finset.mem_Ioc.mp hi
    refine ⟨by omega, by omega, ?_⟩
    intro q hq hqm
    have hqy : q ≤ y := hq.dvd_factorial.mp (hq.dvd_of_dvd_pow (hqm.trans hd))
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (show 1 < D.card from hc)
  obtain ⟨al, au, ad⟩ := good a ha
  obtain ⟨bl, bu, bd⟩ := good b hb
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨a, b, al, h, bu, ad, bd⟩
  · exact ⟨b, a, bl, h, au, bd, ad⟩

end OMA.R_Erdos932_erdos_932_R1_H2_R1
