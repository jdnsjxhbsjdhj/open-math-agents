import OMAReductions.R_mse_4977548_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mse_4977548_R1_H2_R1_H2_R1

private def Target (m : ℕ) : Prop :=
  ∃ r s p : ℕ, r.Prime ∧ s.Prime ∧ p.Prime ∧ p = r * s + m

private theorem odd_iff {m : ℕ} (hm : 2 < m) (ho : Odd m) :
    Target m ↔ ∃ q : ℕ, q.Prime ∧ (2 * q + m).Prime := by
  constructor
  · rintro ⟨r, s, p, hr, hs, hp, he⟩
    have hp2 : p ≠ 2 := by omega
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two hp2
    obtain ⟨b, hb⟩ := ho
    have hd : 2 ∣ r * s := ⟨a - b, by omega⟩
    rcases Nat.prime_two.dvd_mul.mp hd with h | h
    · have h2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp h
      exact ⟨s, hs, by rw [← h2] at he; rwa [← he]⟩
    · have h2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hs).mp h
      exact ⟨r, hr, by rw [← h2, mul_comm r 2] at he; rwa [← he]⟩
  · rintro ⟨q, hq, hp⟩
    exact ⟨2, q, 2 * q + m, Nat.prime_two, hq, hp, rfl⟩

private theorem prime_sub_iff {m : ℕ} :
    Target m ↔ ∃ p : ℕ, p.Prime ∧ (p - m).IsSemiprime := by
  constructor
  · rintro ⟨r, s, p, hr, hs, hp, rfl⟩
    exact ⟨r * s + m, hp, by simpa using hr.mul_isAlmostPrime_two hs⟩
  · rintro ⟨p, hp, hn, hlen⟩
    rw [ArithmeticFunction.cardFactors_apply] at hlen
    have hprod := Nat.prod_primeFactorsList hn
    cases hl : (p - m).primeFactorsList with
    | nil => simp [hl] at hlen
    | cons r tail =>
      cases tail with
      | nil => simp [hl] at hlen
      | cons s tail =>
        have ht : tail = [] := List.length_eq_zero_iff.mp (by simpa [hl] using hlen)
        subst tail
        have hr : r.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hl]; simp)
        have hs : s.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hl]; simp)
        simp [hl] at hprod
        exact ⟨r, s, p, hr, hs, hp, by omega⟩

/-- The finite range above the previous cutoff. -/
def H1 : Prop := ∀ m : ℕ, 300 < m → m ≤ 4396 →
  ∃ r s p : ℕ, r.Prime ∧ s.Prime ∧ p.Prime ∧ p = r * s + m

/-- For odd m the semiprime is twice a prime. -/
def H2 : Prop := ∀ m : ℕ, 4396 < m → Odd m →
  ∃ q : ℕ, q.Prime ∧ (2 * q + m).Prime

/-- For even m a prime above m must have a semiprime difference from m. -/
def H3 : Prop := ∀ m : ℕ, 4396 < m → Even m →
  ∃ p : ℕ, p.Prime ∧ (p - m).IsSemiprime

theorem main : H1 → H2 → H3 → OMA.R_mse_4977548_R1_H2_R1.H2 := by
  intro h1 h2 h3 m hm
  by_cases hfinite : m ≤ 4396
  · exact h1 m hm hfinite
  · have hlarge : 4396 < m := Nat.lt_of_not_ge hfinite
    rcases Nat.even_or_odd m with he | ho
    · exact prime_sub_iff.mpr (h3 m hlarge he)
    · exact (odd_iff (by omega) ho).mpr (h2 m hlarge ho)

/-- Each hypothesis follows from the original negative-input statement. -/
theorem lossless (h : OMA.R_mse_4977548_R1_H2_R1.H2) : H1 ∧ H2 ∧ H3 := by
  refine ⟨fun m hm _ => h m hm, ?_, ?_⟩
  · intro m hm ho
    exact (odd_iff (by omega) ho).mp (h m (by omega))
  · intro m hm _
    exact prime_sub_iff.mp (h m (by omega))

end OMA.R_mse_4977548_R1_H2_R1_H2_R1
