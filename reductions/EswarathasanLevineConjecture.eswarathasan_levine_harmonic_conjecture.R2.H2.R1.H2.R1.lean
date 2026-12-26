import OMAReductions.R_EswarathasanLevineConjecture_eswarathasan_levine_harmonic_conjecture_R2_H2_R1
import Mathlib

/-!
# A mean width criterion for the harmonic numerator tree

Reflection of the last digit pairs solutions in each block of length p.
Only indices with p dividing 2n+1 can be unpaired. Thus persistence to
every depth costs two nodes per level, up to the number of central hits.

The two open estimates ask for a strict deficit from mean width two
along a subsequence, and zero mean for the central hits. We start at
level two so reflection always stays inside the same positive level.
-/

open Finset
open OMA.R_EswarathasanLevineConjecture_eswarathasan_levine_harmonic_conjecture_R2

namespace OMA.R_EswarathasanLevineConjecture_eswarathasan_levine_harmonic_conjecture_R2_H2_R1_H2_R1
private lemma regularFraction {p d : ℕ} (a : ℤ) (hd : ¬ p ∣ d) :
    ¬ p ∣ (Rat.divInt a d).den := by
  intro h
  exact hd (Int.natCast_dvd_natCast.mp
    (dvd_trans (Int.natCast_dvd_natCast.mpr h) (Rat.den_dvd a d)))

private lemma regularWitness {p : ℕ} (hp : p.Prime) {v : ℚ} (hv : (p : ℤ) ∣ v.num) :
    ∃ r : ℚ, ¬ p ∣ r.den ∧ v = p * r := by
  have hd : ¬ p ∣ v.den := fun h =>
    Nat.not_coprime_of_dvd_of_dvd hp.one_lt (Int.natCast_dvd.mp hv) h v.reduced
  obtain ⟨a, ha⟩ := hv
  refine ⟨Rat.divInt a v.den, regularFraction a hd, ?_⟩
  rw [Rat.divInt_eq_div, Int.cast_natCast, ← mul_div_assoc]
  conv => lhs; rw [← Rat.num_div_den v]
  rw [ha, Int.cast_mul, Int.cast_natCast]

private lemma pairGap {p : ℕ} (hp : p.Prime) (ho : Odd p) (m a b : ℕ)
    (hab : a + b + 1 = p) (hle : a ≤ b) :
    ∃ r : ℚ, ¬ p ∣ r.den ∧ harmonic (m*p+b) = harmonic (m*p+a) + p*r := by
  by_cases he : a = b
  · exact ⟨0, by simpa using hp.not_dvd_one, by simp [he]⟩
  obtain ⟨c, hc⟩ := ho
  have hb : b - 1 + 1 = b := by omega
  obtain ⟨r, hr, eq⟩ := pairGap hp ⟨c, hc⟩ m (a+1) (b-1) (by omega) (by omega)
  have avoid : ∀ t : ℕ, 0 < t → t < p → ¬ p ∣ m*p+t := by
    intro t ht hlt hd
    exact Nat.not_le_of_gt hlt (Nat.le_of_dvd ht
      ((Nat.dvd_add_iff_right (dvd_mul_left p m)).mpr hd))
  have hA : ¬ p ∣ m*p+(a+1) := avoid _ (by omega) (by omega)
  have hB : ¬ p ∣ m*p+b := avoid _ (by omega) (by omega)
  let s := Rat.divInt (2*(m : ℤ)+1) ((↑((m*p+(a+1))*(m*p+b))) : ℤ)
  have hs : ¬ p ∣ s.den :=
    regularFraction _ (fun h => (hp.dvd_mul.mp h).elim hA hB)
  have pair : ((↑(m*p+(a+1)) : ℚ))⁻¹ + ((↑(m*p+b) : ℚ))⁻¹ = p*s := by
    have hsum : (↑(m*p+(a+1)) : ℚ) + ↑(m*p+b) = (p : ℚ)*(2*m+1) := by
      exact_mod_cast (show m*p+(a+1)+(m*p+b) = p*(2*m+1) by nlinarith)
    have hpos : (0 : ℚ) < ↑(m*p+b) := by exact_mod_cast (show 0 < m*p+b by omega)
    have hpos' : (0 : ℚ) < ↑(m*p+(a+1)) := by positivity
    dsimp only [s]
    rw [Rat.divInt_eq_div, Int.cast_natCast, Nat.cast_mul, Int.cast_add, Int.cast_mul,
      Int.cast_natCast, Int.cast_ofNat, Int.cast_one]
    field_simp
    linarith
  refine ⟨r+s, den_add hp hr hs, ?_⟩
  rw [← Nat.add_assoc, harmonic_succ] at eq
  have hstep := harmonic_succ (m*p+(b-1))
  rw [Nat.add_assoc, hb] at hstep
  rw [hstep, eq, mul_add, ← pair, Nat.add_assoc (m*p) a 1]
  ring
termination_by b
decreasing_by omega

private lemma reflectDigit {p : ℕ} (hp : p.Prime) (ho : Odd p) (m a b : ℕ)
    (hab : a + b + 1 = p) (ha : (p : ℤ) ∣ (harmonic (m*p+a)).num) :
    (p : ℤ) ∣ (harmonic (m*p+b)).num := by
  obtain ⟨s, hs, es⟩ := regularWitness hp ha
  rcases le_total a b with h | h
  · obtain ⟨r, hr, er⟩ := pairGap hp ho m a b hab h
    rw [er, es, ← mul_add]
    exact dvd_num_of_eq_mul hp _ (den_add hp hs hr)
  · obtain ⟨r, hr, er⟩ := pairGap hp ho m b a (by omega) h
    have eq : harmonic (m*p+b) = p*(s + -r) := by
      rw [mul_add, ← es, er, mul_neg]
      ring
    rw [eq]
    exact dvd_num_of_eq_mul hp _ (den_add hp hs (by rwa [Rat.neg_den]))

private def nodes (p k : ℕ) : Finset ℕ :=
  (Ico (p^(k+2)) (p^(k+3))).filter (fun n => (p : ℤ) ∣ (harmonic n).num)

private lemma width {p k : ℕ} (hp : p.Prime) (ho : Odd p) (hn : (nodes p k).Nonempty) :
    2 ≤ (nodes p k).card + ((nodes p k).filter (fun n => p ∣ 2*n+1)).card := by
  obtain ⟨n, h⟩ := hn
  by_cases hc : p ∣ 2*n+1
  · have h1 := Finset.card_pos.mpr (show (nodes p k).Nonempty from ⟨n, h⟩)
    have h2 := Finset.card_pos.mpr (show ((nodes p k).filter (fun x => p ∣ 2*x+1)).Nonempty
      from ⟨n, mem_filter.mpr ⟨h, hc⟩⟩)
    omega
  have hbig : 1 < (nodes p k).card := by
    obtain ⟨hi, hd⟩ := mem_filter.mp h
    obtain ⟨hl, hu⟩ := mem_Ico.mp hi
    let m := n / p
    let a := n % p
    let b := p - 1 - a
    have ha : a < p := Nat.mod_lt _ hp.pos
    have hab : a + b + 1 = p := by dsimp [b]; omega
    have eq : m*p+a = n := by
      rw [mul_comm]
      exact Nat.div_add_mod n p
    have hml : p^(k+1) ≤ m := (Nat.le_div_iff_mul_le hp.pos).mpr (by
      rw [← pow_succ]
      exact hl)
    have hmu : m < p^(k+2) := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by
      rw [← pow_succ]
      exact hu)
    refine Finset.one_lt_card.mpr ⟨n, h, m*p+b, mem_filter.mpr ⟨mem_Ico.mpr ⟨?_, ?_⟩,
      reflectDigit hp ho m a b hab (by rwa [eq])⟩, ?_⟩
    · rw [pow_succ]
      exact le_trans (Nat.mul_le_mul_right p hml) (Nat.le_add_right _ _)
    · have hm := Nat.mul_le_mul_right p (Nat.succ_le_of_lt hmu)
      rw [Nat.succ_mul] at hm
      rw [pow_succ]
      omega
    · intro he
      apply hc
      refine ⟨2*m+1, ?_⟩
      rw [mul_add, mul_one]
      nlinarith
  omega

/-- Along arbitrarily long initial segments the average number of hits
per level falls below two by at least a fixed reciprocal integer. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → (p % 6 = 1 ∨ p % 6 = 5) → (547 < p ∨ p = 83 ∨ p = 127 ∨ p = 397) →
    ∃ d : ℕ, 0 < d ∧ ∀ M : ℕ, ∃ K : ℕ, M ≤ K ∧
      d * (∑ k ∈ range K, ((Ico (p^(k+2)) (p^(k+3))).filter
        (fun n => (p : ℤ) ∣ (harmonic n).num)).card) + K ≤ d * (K * 2)

/-- The mean number of hits with middle last digit tends to zero. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → (p % 6 = 1 ∨ p % 6 = 5) → (547 < p ∨ p = 83 ∨ p = 127 ∨ p = 397) →
    ∀ d : ℕ, 0 < d → ∃ M : ℕ, ∀ K : ℕ, M ≤ K →
      d * (∑ k ∈ range K, (((Ico (p^(k+2)) (p^(k+3))).filter
        (fun n => (p : ℤ) ∣ (harmonic n).num)).filter (fun n => p ∣ 2*n+1)).card) < K

theorem main : H1 → H2 → OMA.R_EswarathasanLevineConjecture_eswarathasan_levine_harmonic_conjecture_R2_H2_R1.H2 := by
  intro hmean hmid p hp hmod hlarge
  obtain ⟨d, hd, hseq⟩ := hmean p hp hmod hlarge
  obtain ⟨M, hsmall⟩ := hmid p hp hmod hlarge d hd
  obtain ⟨K, hK, hlow⟩ := hseq M
  have hhigh := hsmall K hK
  have ho := hp.odd_of_ne_two (by omega)
  by_contra h
  have persist : ∀ k, (nodes p k).Nonempty := by
    intro k
    by_contra hempty
    apply h
    refine ⟨k+2, by omega, ?_⟩
    intro n hn hdvd
    exact hempty ⟨n, mem_filter.mpr ⟨hn, hdvd⟩⟩
  have htotal : (∑ _k ∈ range K, 2 : ℕ) ≤
      ∑ k ∈ range K, ((nodes p k).card +
        ((nodes p k).filter (fun n => p ∣ 2*n+1)).card) :=
    Finset.sum_le_sum fun k _ => width hp ho (persist k)
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul, Finset.sum_add_distrib] at htotal
  have hscaled := Nat.mul_le_mul_left d htotal
  rw [mul_add] at hscaled
  unfold nodes at hscaled
  omega

end OMA.R_EswarathasanLevineConjecture_eswarathasan_levine_harmonic_conjecture_R2_H2_R1_H2_R1
