import OMAReductions.R_mo_342609_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Reduction mo-342609.R1.H1.R1.H1.R2.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1 of step
-- mo-342609.R1.H1.R1.H1.R2.H2.R1.H1.R1.H1.R1.H1.R1.H2
-- Credit: @bigdegenenergy
-- Proved here.
-- (1) Prime gap: the lower window bound is monotone in the support. For every p < 60 other
--     than 5, 7, 11 the set {5, 7, 11, p} already breaks it (one kernel table), and 60 is not
--     prime. So every prime factor of u other than 5, 7, 11 is at least 61.
-- (2) The 5-witness q (q = 1 mod 5, e_q = 4 mod 5) is then 11 or a prime q >= 61.
-- (3) 5 divides e_q + 1, so 1 + q + q^2 + q^3 + q^4 divides sigma(q^e_q), which divides
--     sigma(u) = u + phi(u). For q = 11 this sum is 16105 = 5 * 3221.
-- Left: H1 (the 5-witness is 11) and H2 (the 5-witness is a prime q >= 61).

namespace OMA.R_mo_342609_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

open ArithmeticFunction Finset

/-- The 5-witness is 11: e_11 = 4 mod 5, and 16105 divides u + phi(u). -/
def H1 : Prop := ∀ u : ℕ, Odd u → IsSquare u → ¬ 3 ∣ u → 5 ≤ u.primeFactors.card →
  (∃ p ∈ u.primeFactors, p % 3 = 1) → 5 ∣ u →
  (∃ q ∈ u.primeFactors, q % 5 = 1 ∧ u.factorization q % 5 = 4) → 7 ∣ u →
  (∃ q ∈ u.primeFactors, (q % 7 = 1 ∧ u.factorization q % 7 = 6) ∨
    ((q % 7 = 2 ∨ q % 7 = 4) ∧ u.factorization q % 3 = 2)) → 11 ∣ u →
  (∃ q ∈ u.primeFactors, (q % 11 = 1 ∧ u.factorization q % 11 = 10) ∨
    ((q % 11 = 3 ∨ q % 11 = 4 ∨ q % 11 = 5 ∨ q % 11 = 9) ∧ u.factorization q % 5 = 4)) →
  ¬ 13 ∣ u →
  (∏ p ∈ u.primeFactors, (p - 1)) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) <
    (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p) →
  ∏ p ∈ u.primeFactors, (p * p + p + 1) ≤
    (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) →
  (∀ p ∈ u.primeFactors, p = 5 ∨ p = 7 ∨ p = 11 ∨ 61 ≤ p) →
  u.factorization 11 % 5 = 4 →
  16105 ∣ u + u.totient →
  sigma 1 u ≠ u + u.totient

/-- The 5-witness is a prime q >= 61, and 1 + q + q^2 + q^3 + q^4 divides u + phi(u). -/
def H2 : Prop := ∀ u : ℕ, Odd u → IsSquare u → ¬ 3 ∣ u → 5 ≤ u.primeFactors.card →
  (∃ p ∈ u.primeFactors, p % 3 = 1) → 5 ∣ u →
  (∃ q ∈ u.primeFactors, q % 5 = 1 ∧ u.factorization q % 5 = 4) → 7 ∣ u →
  (∃ q ∈ u.primeFactors, (q % 7 = 1 ∧ u.factorization q % 7 = 6) ∨
    ((q % 7 = 2 ∨ q % 7 = 4) ∧ u.factorization q % 3 = 2)) → 11 ∣ u →
  (∃ q ∈ u.primeFactors, (q % 11 = 1 ∧ u.factorization q % 11 = 10) ∨
    ((q % 11 = 3 ∨ q % 11 = 4 ∨ q % 11 = 5 ∨ q % 11 = 9) ∧ u.factorization q % 5 = 4)) →
  ¬ 13 ∣ u →
  (∏ p ∈ u.primeFactors, (p - 1)) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) <
    (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p) →
  ∏ p ∈ u.primeFactors, (p * p + p + 1) ≤
    (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) →
  (∀ p ∈ u.primeFactors, p = 5 ∨ p = 7 ∨ p = 11 ∨ 61 ≤ p) →
  (∃ q ∈ u.primeFactors, 61 ≤ q ∧ q % 5 = 1 ∧ u.factorization q % 5 = 4 ∧
    (∑ j ∈ range 5, q ^ j) ∣ u + u.totient) →
  sigma 1 u ≠ u + u.totient

/-- If a subset T of the support breaks the lower window bound, so does the whole support. -/
lemma window_fails (S T : Finset ℕ) (hpos : ∀ p ∈ S, 0 < p) (hT : T ⊆ S)
    (hc : (∏ p ∈ T, p) * (∏ p ∈ T, p + ∏ p ∈ T, (p - 1)) < ∏ p ∈ T, (p * p + p + 1))
    (hlow : ∏ p ∈ S, (p * p + p + 1) ≤
      (∏ p ∈ S, p) * (∏ p ∈ S, p + ∏ p ∈ S, (p - 1))) : False := by
  have e1 := Finset.prod_sdiff (f := fun p : ℕ => p * p + p + 1) hT
  have e2 := Finset.prod_sdiff (f := fun p : ℕ => p) hT
  have e3 := Finset.prod_sdiff (f := fun p : ℕ => p - 1) hT
  have hR : 0 < ∏ p ∈ S \ T, p :=
    Finset.prod_pos fun p hp => hpos p (Finset.mem_sdiff.mp hp).1
  have h3 : ∏ p ∈ S \ T, (p - 1) ≤ ∏ p ∈ S \ T, p :=
    Finset.prod_le_prod' fun p _ => Nat.sub_le p 1
  have h1 : (∏ p ∈ S \ T, p) * (∏ p ∈ S \ T, p) ≤ ∏ p ∈ S \ T, (p * p + p + 1) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod' fun p _ => by omega
  rw [← e1, ← e2, ← e3] at hlow
  generalize ∏ p ∈ S \ T, (p * p + p + 1) = R at *
  generalize ∏ p ∈ S \ T, (p - 1) = C at *
  generalize ∏ p ∈ S \ T, p = Q at *
  generalize ∏ p ∈ T, (p * p + p + 1) = L at *
  generalize ∏ p ∈ T, (p - 1) = B at *
  generalize ∏ p ∈ T, p = A at *
  have hRpos : 0 < R := lt_of_lt_of_le (Nat.mul_pos hR hR) h1
  have k1 : Q * A * (Q * A + C * B) ≤ Q * Q * (A * (A + B)) := by
    have : C * B ≤ Q * B := Nat.mul_le_mul_right B h3
    calc Q * A * (Q * A + C * B) ≤ Q * A * (Q * A + Q * B) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_left this _)
      _ = Q * Q * (A * (A + B)) := by ring
  have k2 : Q * Q * (A * (A + B)) ≤ R * (A * (A + B)) := Nat.mul_le_mul_right _ h1
  have k3 : R * (A * (A + B)) < R * L := mul_lt_mul_of_pos_left hc hRpos
  exact absurd (lt_of_le_of_lt (hlow.trans (k1.trans k2)) k3) (lt_irrefl _)

lemma kill4 {u p : ℕ} (hu0 : u ≠ 0) (h5 : 5 ∣ u) (h7 : 7 ∣ u) (h11 : 11 ∣ u)
    (hp : p ∈ u.primeFactors)
    (hc : (∏ q ∈ ({5, 7, 11, p} : Finset ℕ), q) *
        (∏ q ∈ ({5, 7, 11, p} : Finset ℕ), q + ∏ q ∈ ({5, 7, 11, p} : Finset ℕ), (q - 1)) <
      ∏ q ∈ ({5, 7, 11, p} : Finset ℕ), (q * q + q + 1))
    (hlow : ∏ q ∈ u.primeFactors, (q * q + q + 1) ≤
      (∏ q ∈ u.primeFactors, q) * (∏ q ∈ u.primeFactors, q + ∏ q ∈ u.primeFactors, (q - 1))) :
    False := by
  refine window_fails u.primeFactors {5, 7, 11, p}
    (fun q hq => (Nat.prime_of_mem_primeFactors hq).pos) ?_ hc hlow
  intro q hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact Nat.mem_primeFactors.mpr ⟨by norm_num, h5, hu0⟩
  · exact Nat.mem_primeFactors.mpr ⟨by norm_num, h7, hu0⟩
  · exact Nat.mem_primeFactors.mpr ⟨by norm_num, h11, hu0⟩
  · exact hp

/-- Every p < 60 other than 5, 7, 11 makes {5, 7, 11, p} break the lower window bound. -/
lemma tab : ∀ p, p < 60 → p ≠ 5 → p ≠ 7 → p ≠ 11 →
    (∏ q ∈ ({5, 7, 11, p} : Finset ℕ), q) *
        (∏ q ∈ ({5, 7, 11, p} : Finset ℕ), q + ∏ q ∈ ({5, 7, 11, p} : Finset ℕ), (q - 1)) <
      ∏ q ∈ ({5, 7, 11, p} : Finset ℕ), (q * q + q + 1) := by
  decide +kernel

lemma big {u : ℕ} (hu0 : u ≠ 0) (h5 : 5 ∣ u) (h7 : 7 ∣ u) (h11 : 11 ∣ u)
    (hlow : ∏ q ∈ u.primeFactors, (q * q + q + 1) ≤
      (∏ q ∈ u.primeFactors, q) * (∏ q ∈ u.primeFactors, q + ∏ q ∈ u.primeFactors, (q - 1))) :
    ∀ p ∈ u.primeFactors, p = 5 ∨ p = 7 ∨ p = 11 ∨ 61 ≤ p := by
  intro p hp
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hp60 : p ≠ 60 := by
    rintro rfl
    norm_num at hpr
  by_contra hne
  have a5 : p ≠ 5 := fun h => hne (Or.inl h)
  have a7 : p ≠ 7 := fun h => hne (Or.inr (Or.inl h))
  have a11 : p ≠ 11 := fun h => hne (Or.inr (Or.inr (Or.inl h)))
  have a60 : p < 60 := by
    by_contra h
    exact hne (Or.inr (Or.inr (Or.inr (by omega))))
  exact kill4 hu0 h5 h7 h11 hp (tab p a60 a5 a7 a11) hlow

lemma pp_dvd {u p : ℕ} (hp : p.Prime) (hu : u ≠ 0) :
    sigma 1 (p ^ u.factorization p) ∣ sigma 1 u := by
  have hcop : Nat.Coprime (p ^ u.factorization p) (u / p ^ u.factorization p) :=
    (Nat.coprime_ordCompl hp hu).pow_left _
  have e : sigma 1 (p ^ u.factorization p * (u / p ^ u.factorization p)) =
      sigma 1 (p ^ u.factorization p) * sigma 1 (u / p ^ u.factorization p) :=
    isMultiplicative_sigma.map_mul_of_coprime hcop
  rw [Nat.ordProj_mul_ordCompl_eq_self] at e
  rw [e]
  exact dvd_mul_right _ _

lemma sum_dvd (p : ℕ) : ∀ m : ℕ, (∑ j ∈ range 5, p ^ j) ∣ ∑ j ∈ range (5 * m), p ^ j
  | 0 => by simp
  | m + 1 => by
    rw [show 5 * (m + 1) = 5 * m + 5 by ring, Finset.sum_range_add]
    simp only [pow_add, ← Finset.mul_sum]
    exact dvd_add (sum_dvd p m) (dvd_mul_left _ _)

lemma sig5_dvd {u p : ℕ} (hp : p.Prime) (hu : u ≠ 0) (he : u.factorization p % 5 = 4)
    (h : sigma 1 u = u + u.totient) : (∑ j ∈ range 5, p ^ j) ∣ u + u.totient := by
  rw [← h]
  refine dvd_trans ?_ (pp_dvd hp hu)
  rw [sigma_one_apply_prime_pow hp]
  obtain ⟨t, ht⟩ : 5 ∣ u.factorization p + 1 := by omega
  rw [ht]
  exact sum_dvd p t

lemma s11 : (∑ j ∈ range 5, (11 : ℕ) ^ j) = 16105 := by decide +kernel

theorem main : H1 → H2 → OMA.R_mo_342609_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 u hodd hsq h3 hc hex h5 hw h7 hw7 h11 hw11 h13 hup hlow h
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact absurd hodd (by decide)
  have hb := big hu0 h5 h7 h11 hlow
  obtain ⟨q, hq, hq5, hqe⟩ := hw
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hd := sig5_dvd hqp hu0 hqe h
  rcases hb q hq with rfl | rfl | rfl | h61
  · norm_num at hq5
  · norm_num at hq5
  · rw [s11] at hd
    exact h1 u hodd hsq h3 hc hex h5 ⟨11, hq, hq5, hqe⟩ h7 hw7 h11 hw11 h13 hup hlow hb hqe hd h
  · exact h2 u hodd hsq h3 hc hex h5 ⟨q, hq, hq5, hqe⟩ h7 hw7 h11 hw11 h13 hup hlow hb
      ⟨q, hq, h61, hq5, hqe, hd⟩ h

end OMA.R_mo_342609_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
