import OMAReductions.R_GoldbachConjecture_goldbach_R5_H2_R1

-- Credit: @ledester
namespace OMA.R_GoldbachConjecture_goldbach_R5_H2_R1_H2_R1

open Finset

/-- Bound representations by a balanced semiprime and a prime. -/
def H1 : Prop := ∀ N : ℕ, 114 ≤ N → N % 4 = 2 →
  let B := ((Nat.primesLE N) ×ˢ (Nat.primesLE N)).filter fun z =>
    z.1 ≤ z.2 ∧ z.2^5 < z.1^6 ∧ N^5 ≤ z.1^11 ∧ z.1*z.2 ≤ N-2
  5 * (N.totient * (Nat.log 2 N)^2 *
    (2 * (B.filter fun z => (N-z.1*z.2).Prime ∧ N^5 ≤ (N-z.1*z.2)^11).card)) ≤ 4*N^2

/-- Bound representations by a balanced semiprime and another balanced semiprime. -/
def H2 : Prop := ∀ N : ℕ, 114 ≤ N → N % 4 = 2 →
  let B := ((Nat.primesLE N) ×ˢ (Nat.primesLE N)).filter fun z =>
    z.1 ≤ z.2 ∧ z.2^5 < z.1^6 ∧ N^5 ≤ z.1^11 ∧ z.1*z.2 ≤ N-2
  5 * (N.totient * (Nat.log 2 N)^2 *
    (2 * (B.filter fun z => N-z.1*z.2 ∈ B.image (fun w => w.1*w.2)).card)) ≤ N^2

section Proof

private theorem split_composite {m N : ℕ} (hm : 2 ≤ m) (lt : m < N)
    (cut : N^5 ≤ m.minFac^11) (hc : ¬ m.Prime) :
    ∃ q : ℕ, q.Prime ∧ m.minFac ≤ q ∧ q ≤ m ∧ m = m.minFac*q := by
  obtain ⟨q,hq⟩ := Nat.minFac_dvd m
  have hlt := (Nat.not_prime_iff_minFac_lt hm).mp hc
  have hq2 : 2 ≤ q := by
    by_contra! small
    have := Nat.mul_le_mul_left m.minFac (show q ≤ 1 by omega)
    omega
  have hd : q ∣ m := ⟨m.minFac, hq.trans (Nat.mul_comm _ _)⟩
  refine ⟨q, ?_, Nat.minFac_le_of_dvd hq2 hd, Nat.le_of_dvd (by omega) hd, hq⟩
  by_contra h
  have hmin := Nat.minFac_le_of_dvd (Nat.minFac_prime (show q ≠ 1 by omega)).two_le
    (dvd_trans (Nat.minFac_dvd q) hd)
  have cube : m.minFac^3 ≤ m := by
    calc
      m.minFac^3 = m.minFac * m.minFac^2 := by ring
      _ ≤ m.minFac*q := Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_left hmin 2).trans (Nat.minFac_sq_le_self (by omega) h))
      _ = m := hq.symm
  have bound : N^5 ≤ m^5 := by
    calc
      _ ≤ m.minFac^11 := cut
      _ ≤ m.minFac^15 := Nat.pow_le_pow_right (Nat.minFac_pos m) (by decide)
      _ = (m.minFac^3)^5 := by ring
      _ ≤ m^5 := Nat.pow_le_pow_left cube 5
  exact (Nat.pow_lt_pow_left lt (by decide : 5 ≠ 0)).not_ge bound

private theorem pack {m N : ℕ} (lo : 2 ≤ m) (hi : m ≤ N-2)
    (cut : N^5 ≤ m.minFac^11) (comp : ¬ m.Prime) :
    m ∈ (((Nat.primesLE N) ×ˢ (Nat.primesLE N)).filter fun z =>
    z.1 ≤ z.2 ∧ z.2^5 < z.1^6 ∧ N^5 ≤ z.1^11 ∧ z.1*z.2 ≤ N-2).image (fun w => w.1*w.2) := by
    have lt : m < N := by omega
    apply mem_image.mpr
    obtain ⟨q,hq,h,hqm,eq⟩ := split_composite lo lt cut comp
    have narrow : q^5 < m.minFac^6 := by
      apply Nat.lt_of_mul_lt_mul_left (a := m.minFac^5)
      rw [← mul_pow, ← eq, ← pow_add]
      exact (Nat.pow_lt_pow_left lt (by decide : 5 ≠ 0)).trans_le cut
    refine ⟨(m.minFac,q), mem_filter.mpr ⟨mem_product.mpr
      ⟨Nat.mem_primesLE.mpr ⟨by omega, Nat.minFac_prime (by omega)⟩,
       Nat.mem_primesLE.mpr ⟨by omega,hq⟩⟩, h,narrow,cut,?_⟩,eq.symm⟩
    · change m.minFac*q ≤ N-2
      rwa [← eq]

theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R5_H2_R1.H2 := by
  intro lower upper N hn hd
  let B := ((Nat.primesLE N) ×ˢ (Nat.primesLE N)).filter fun z =>
    z.1 ≤ z.2 ∧ z.2^5 < z.1^6 ∧ N^5 ≤ z.1^11 ∧ z.1*z.2 ≤ N-2
  let A := B.filter fun z => (N-z.1*z.2).Prime ∧ N^5 ≤ (N-z.1*z.2)^11
  let D := B.filter fun z => N-z.1*z.2 ∈ B.image (fun w => w.1*w.2)
  let L := ((Icc 2 (N-2)).filter fun m =>
    N^5 ≤ m.minFac^11 ∧ N^5 ≤ (N-m).minFac^11).filter fun m => m.minFac^2 ≤ m
  have cover : L ⊆ (A ∪ D).image (fun z => z.1*z.2) := by
    intro m hm
    obtain ⟨h,sq⟩ := mem_filter.mp hm
    obtain ⟨hi,cut,hc⟩ := mem_filter.mp h
    obtain ⟨lo,hu⟩ := mem_Icc.mp hi
    have comp : ¬ m.Prime := by
      intro hp
      rw [hp.minFac_eq] at sq
      nlinarith
    obtain ⟨z,hz,he⟩ := mem_image.mp (pack lo hu cut comp)
    refine mem_image.mpr ⟨z,?_,he⟩
    by_cases hp : (N-m).Prime
    · apply mem_union_left
      refine mem_filter.mpr ⟨hz,?_⟩
      rw [he]
      rw [hp.minFac_eq] at hc
      exact ⟨hp,hc⟩
    · apply mem_union_right
      refine mem_filter.mpr ⟨hz,?_⟩
      rw [he]
      exact pack (by omega) (by omega) hc hp
  have size : L.card ≤ A.card + D.card :=
    (card_le_card cover).trans (card_image_le.trans (card_union_le _ _))
  let W := N.totient * (Nat.log 2 N)^2
  have a : 5*(W*(2*A.card)) ≤ 4*N^2 := lower N hn hd
  have b : 5*(W*(2*D.card)) ≤ N^2 := upper N hn hd
  change W*(2*L.card) ≤ N^2
  have total := Nat.mul_le_mul_left W (Nat.mul_le_mul_left 2 size)
  rw [mul_add,mul_add] at total
  omega

end Proof
end OMA.R_GoldbachConjecture_goldbach_R5_H2_R1_H2_R1
