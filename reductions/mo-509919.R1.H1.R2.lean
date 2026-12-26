import OMAReductions.R_mo_509919_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_509919_R1_H1_R2

open OMA.S_mo_509919

/-- Complete classification of solutions with total prime multiplicity at most four:
every solution is either 0, 1, 130, or a product of four odd primes solving one explicit quartic. -/
def H1 : Prop := ∀ n k : ℕ, n.primeFactorsList.length ≤ 4 →
    k ≤ n.divisors.card → n = sumSqSmallestDivisors k n →
    n = 0 ∨ n = 1 ∨ n = 130 ∨
      ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
        3 ≤ p ∧ p < q ∧ q < r ∧ r < s ∧ s < p * r ∧
        n = p * q * r * s ∧ p * q * r * s = (1 + p^2) * (1 + q^2 + r^2) + s^2

/-- Boundedness of the third prime in the unique surviving four-prime quartic equation. -/
def H2 : Prop := ∃ B : ℕ, ∀ p q r s : ℕ, p.Prime → q.Prime → r.Prime → s.Prime →
    3 ≤ p → p < q → q < r → r < s → s < p * r →
    p * q * r * s = (1 + p^2) * (1 + q^2 + r^2) + s^2 → r ≤ B

/-- The second-largest prime bound for solutions with total prime multiplicity at least five. -/
def H3 : Prop := ∀ R : ℕ, ∃ P : ℕ, ∀ n k : ℕ, 4 < n.primeFactorsList.length →
    n.primeFactorsList.length ≤ R → k ≤ n.divisors.card →
    n = sumSqSmallestDivisors k n → ∃ p : ℕ, ∀ q ∈ n.primeFactorsList, q ≠ p → q ≤ P

theorem main : H1 → H2 → H3 → OMA.R_mo_509919_R1.H1 := by
  intro hsmall hquartic hlarge R
  obtain ⟨B, hB⟩ := hquartic
  obtain ⟨P, hP⟩ := hlarge R
  refine ⟨max (max P B) 130, ?_⟩
  intro n k hR hk hw
  rcases le_or_gt n.primeFactorsList.length 4 with hle | hgt
  · rcases hsmall n k hle hk hw with rfl | rfl | rfl | ⟨p, q, r, s, hp, hq, hr, hs, hp3, hpq, hqr, hrs, hspr, rfl, heq⟩
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
    · refine ⟨0, fun x hx _ => ?_⟩
      exact (Nat.le_of_dvd (by decide) (Nat.dvd_of_mem_primeFactorsList hx)).trans (le_max_right _ _)
    · have hrB : r ≤ B := hB p q r s hp hq hr hs hp3 hpq hqr hrs hspr heq
      refine ⟨s, fun x hx hxs => ?_⟩
      have hxp : x.Prime := Nat.prime_of_mem_primeFactorsList hx
      have hxd : x ∣ p * q * r * s := Nat.dvd_of_mem_primeFactorsList hx
      have hxle : x ≤ r := by
        rcases hxp.dvd_mul.mp hxd with h123 | h4
        · rcases hxp.dvd_mul.mp h123 with h12 | h3
          · rcases hxp.dvd_mul.mp h12 with h1 | h2
            · have := (Nat.prime_dvd_prime_iff_eq hxp hp).mp h1; omega
            · have := (Nat.prime_dvd_prime_iff_eq hxp hq).mp h2; omega
          · have := (Nat.prime_dvd_prime_iff_eq hxp hr).mp h3; omega
        · exact False.elim (hxs ((Nat.prime_dvd_prime_iff_eq hxp hs).mp h4))
      exact (hxle.trans hrB).trans ((le_max_right P B).trans (le_max_left _ 130))
  · obtain ⟨p, hp⟩ := hP n k hgt hR hk hw
    exact ⟨p, fun x hx hne => (hp x hx hne).trans ((le_max_left P B).trans (le_max_left _ 130))⟩

end OMA.R_mo_509919_R1_H1_R2
