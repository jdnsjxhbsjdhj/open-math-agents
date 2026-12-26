import OMAReductions.R_mo_239499_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! A complete factor table handles the bounded cofactor. The other prime
can be arbitrarily large before the divisibility condition is applied. -/

namespace OMA.P_mo_239499_R1_H2_R1_H1_R1_H1

open OMA.R_mo_239499_R1_H2_R1_H1_R1

private def factorBound (p : ℕ) : ℕ :=
  if p % 8 = 5 then 2 ^ ((p - 1) / 2) + 1 else 2 ^ ((p - 1) / 2) - 1

private def smallFactors : ℕ → List ℕ
  | 5 => [5]
  | 13 => [5, 13]
  | 17 => [3, 5, 17]
  | 29 => [5, 29, 113]
  | 37 => [5, 13, 37, 109]
  | 41 => [3, 5, 5, 11, 31, 41]
  | 53 => [5, 53, 157, 1613]
  | 61 => [5, 5, 13, 41, 61, 1321]
  | 65 => [3, 5, 17, 257, 65537]
  | 73 => [3, 3, 3, 5, 7, 13, 19, 37, 73, 109]
  | 89 => [3, 5, 23, 89, 397, 683, 2113]
  | 97 => [3, 3, 5, 7, 13, 17, 97, 241, 257, 673]
  | _ => []

private theorem checked_prime_factors (p : Fin 101) (hp : (p : ℕ).Prime)
    (hp4 : (p : ℕ) % 4 = 1) :
    (smallFactors p).prod = factorBound p ∧
      ∀ q ∈ (smallFactors p).toFinset, q.Prime ∧
        ((((p : ℕ).Prime ∧ (p : ℕ) < q) ∨ ((p : ℕ) = 65 ∧ q ≠ 5)) → ((p : ℕ) * q) % 8 = 5 →
          (Nat.sqrt ((p : ℕ) * q - 4)) ^ 2 ≠ (p : ℕ) * q - 4) := by
  revert p
  decide +kernel

private theorem checked_composite_factors :
    (smallFactors 65).prod = factorBound 65 ∧
      ∀ q ∈ (smallFactors 65).toFinset, q.Prime ∧ (q ≠ 5 → (65 * q) % 8 ≠ 5) := by
  constructor
  · norm_num [smallFactors, factorBound]
  · intro q hq
    simp only [smallFactors, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem candidate_mod_eight {n : ℕ} (hn : n % 2 = 1) :
    (4 + n ^ 2) % 8 = 5 := by
  have h : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
  have hs : n ^ 2 % 8 = 1 := by
    rw [Nat.pow_mod]
    rcases h with h | h | h | h <;> norm_num [h]
  rw [Nat.add_mod]
  norm_num [hs]

private theorem cofactor_dvd_bound {p q : ℕ} (hp4 : p % 4 = 1) (hq4 : q % 4 = 1)
    (hmod : (p * q) % 8 = 5) (hpass : (2 : ZMod q) ^ ((p - 1) / 2) = if q % 8 = 1 then -1 else 1) : q ∣ factorBound p := by
  rw [Nat.mul_mod] at hmod
  by_cases hp8 : p % 8 = 5
  · have hq8 : q % 8 = 1 := by
      rw [hp8] at hmod
      rcases (show q % 8 = 1 ∨ q % 8 = 5 by omega) with h | h
      · exact h
      · norm_num [h] at hmod
    rw [if_pos hq8] at hpass
    rw [factorBound, if_pos hp8]
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [hpass, neg_add_cancel]
  · have hq8 : q % 8 ≠ 1 := by
      rw [show p % 8 = 1 by omega] at hmod
      omega
    rw [if_neg hq8] at hpass
    rw [factorBound, if_neg hp8]
    have hc : (((2 ^ ((p - 1) / 2) : ℕ) : ZMod q)) = ((1 : ℕ) : ZMod q) := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using hpass
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp hc).symm.dvd'

private theorem prime_has_certified_factor {p q : ℕ} (hq : q.Prime)
    (hprod : (smallFactors p).prod = factorBound p)
    (hcert : ∀ r ∈ (smallFactors p).toFinset, r.Prime)
    (hd : q ∣ factorBound p) : q ∈ (smallFactors p).toFinset := by
  apply List.mem_toFinset.mpr
  exact mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
    (fun r hr => Nat.prime_iff.mp (hcert r (List.mem_toFinset.mpr hr))) (hprod ▸ hd)

theorem checked_small : H1 := by
  intro n p q hn hcase hq hp4 hq4 hsmall hnprod hpass
  have hmod : (p * q) % 8 = 5 := hnprod ▸ candidate_mod_eight hn
  have hd := cofactor_dvd_bound hp4 hq4 hmod hpass
  have hs : p * q - 4 = n ^ 2 := by omega
  have hsq : (Nat.sqrt (p * q - 4)) ^ 2 = p * q - 4 := by rw [hs, Nat.sqrt_eq']
  rcases hcase with hprime | ⟨rfl, hq5⟩
  · obtain ⟨hproduct, hcert⟩ := checked_prime_factors ⟨p, by omega⟩ hprime.1 hp4
    have hm := prime_has_certified_factor hq hproduct (fun r hr => (hcert r hr).1) hd
    exact (hcert q hm).2 (Or.inl hprime) hmod hsq
  · obtain ⟨hproduct, hcert⟩ := checked_composite_factors
    have hm := prime_has_certified_factor hq hproduct (fun r hr => (hcert r hr).1) hd
    exact (hcert q hm).2 hq5 hmod

end OMA.P_mo_239499_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mo_239499_R1_H2_R1_H1_R1.H1 :=
  OMA.P_mo_239499_R1_H2_R1_H1_R1_H1.checked_small
