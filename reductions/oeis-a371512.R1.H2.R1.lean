import OMAReductions.R_oeis_a371512_R1
import Mathlib

namespace OMA.R_oeis_a371512_R1_H2_R1

open OMA.S_oeis_a371512

/-!
The two bounds select a region in numerical order, so the least admissible
prime inherits the bound from any witness. The digit multiset and the prime's
congruences then determine the digit sum throughout that region.
-/

private def baseSum (n : ℕ) : ℕ := (n - 2) * (n - 1) / 2

private def required (n : ℕ) : Finset ℕ := Finset.Icc 1 (n - 2)

private theorem sum_required_eq (n : ℕ) (hn : 40 < n) :
    (required n).val.sum = ∑ d ∈ Finset.range (n - 1), d := by
  rw [Finset.sum_val]
  apply Finset.sum_subset
  · intro d hd
    simp only [required, Finset.mem_Icc] at hd
    exact Finset.mem_range.mpr (by omega)
  · intro d hd hnot
    change d = 0
    simp only [Finset.mem_range] at hd
    simp only [required, Finset.mem_Icc, not_and] at hnot
    omega

private theorem sum_required (n : ℕ) (hn : 40 < n) : (required n).val.sum = baseSum n := by
  rw [sum_required_eq n hn, Finset.sum_range_id]
  simp only [baseSum]
  rw [show n - 1 - 1 = n - 2 by omega, Nat.mul_comm]

private theorem twice_baseSum (n : ℕ) (hn : 40 < n) :
    2 * baseSum n = (n - 2) * (n - 1) := by
  rw [← sum_required n hn, sum_required_eq n hn, Nat.mul_comm 2, Finset.sum_range_id_mul_two]
  rw [show n - 1 - 1 = n - 2 by omega, Nat.mul_comm]

private theorem left_half {n : ℕ} (hn : 40 < n) (he : n % 2 = 0) :
    baseSum n = ((n - 2) / 2) * (n - 1) := by
  have h := twice_baseSum n hn
  have h' : 2 * (((n - 2) / 2) * (n - 1)) = (n - 2) * (n - 1) := by
    rw [← Nat.mul_assoc, show 2 * ((n - 2) / 2) = n - 2 by omega]
  omega

private theorem right_half {n : ℕ} (hn : 40 < n) (ho : n % 2 = 1) :
    baseSum n = (n - 2) * ((n - 1) / 2) := by
  have h := twice_baseSum n hn
  have h' : 2 * ((n - 2) * ((n - 1) / 2)) = (n - 2) * (n - 1) := calc
    _ = (n - 2) * (2 * ((n - 1) / 2)) := by ac_rfl
    _ = _ := by rw [show 2 * ((n - 1) / 2) = n - 1 by omega]
  omega

private theorem digits_decomp {n p : ℕ} (hp : Good n p) :
    ∃ r : Multiset ℕ, (Nat.digits n p : Multiset ℕ) = (required n).val + r := by
  have h : (required n).val ≤ (Nat.digits n p : Multiset ℕ) := by
    apply (Multiset.le_iff_subset (required n).nodup).mpr
    intro d hd
    exact hp.2.1 d hd
  exact exists_add_of_le h

private theorem digits_sum_decomp {n p : ℕ} (hn : 40 < n) {r : Multiset ℕ}
    (hr : (Nat.digits n p : Multiset ℕ) = (required n).val + r) :
    (Nat.digits n p).sum = baseSum n + r.sum := by
  change ((Nat.digits n p : Multiset ℕ)).sum = _
  rw [hr, Multiset.sum_add, sum_required n hn]

private theorem digits_length_decomp {n p : ℕ} {r : Multiset ℕ}
    (hr : (Nat.digits n p : Multiset ℕ) = (required n).val + r) :
    (Nat.digits n p).length = n - 2 + r.card := by
  change ((Nat.digits n p : Multiset ℕ)).card = _
  rw [hr, Multiset.card_add]
  change (required n).card + r.card = _
  simp [required, Nat.card_Icc]

private theorem sum_le_number {n p : ℕ} (hn : 40 < n) : (Nat.digits n p).sum ≤ p := by
  have h := Nat.sum_le_ofDigits (Nat.digits n p) (by omega : 1 ≤ n)
  simpa only [Nat.ofDigits_digits] using h

private theorem baseSum_large {n : ℕ} (hn : 40 < n) : n ≤ baseSum n := by
  have h := twice_baseSum n hn
  have h' := Nat.mul_le_mul_right (n - 1) (show 4 ≤ n - 2 by omega)
  omega

private theorem sum_ne_baseSum {n p : ℕ} (hn : 40 < n) (hp : Good n p) :
    (Nat.digits n p).sum ≠ baseSum n := by
  intro hs
  have hbase : n % (n - 1) = 1 := calc
    n % (n - 1) = (1 + (n - 1)) % (n - 1) := congrArg (· % (n - 1)) (by omega)
    _ = 1 % (n - 1) := by simp
    _ = 1 := Nat.mod_eq_of_lt (by omega)
  have hm := Nat.modEq_digits_sum (n - 1) n hbase p
  rw [hs] at hm
  have hdiv : ∃ d : ℕ, 1 < d ∧ d ≤ n - 1 ∧ d ∣ n - 1 ∧ d ∣ baseSum n := by
    rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with he | ho
    · refine ⟨n - 1, by omega, le_rfl, dvd_rfl, ?_⟩
      rw [left_half hn he, Nat.mul_comm]
      exact dvd_mul_right _ _
    · refine ⟨(n - 1) / 2, by omega, by omega, ?_, ?_⟩
      · exact ⟨2, by omega⟩
      · rw [right_half hn ho, Nat.mul_comm]
        exact dvd_mul_right _ _
  obtain ⟨d, hd₁, hd₂, hd₃, hd₄⟩ := hdiv
  have hdp : d ∣ p := (hm.dvd_iff hd₃).mpr hd₄
  have hpbig := sum_le_number (p := p) hn
  have hsbig := baseSum_large hn
  have hdprime := Nat.Prime.eq_one_or_self_of_dvd hp.1 d hdp
  omega

private theorem sum_ne_baseSum_add_one {n p : ℕ} (hn : 40 < n) (hp : Good n p)
    (hmod : n % 4 = 3) : (Nat.digits n p).sum ≠ baseSum n + 1 := by
  intro hs
  have hodd : Odd (baseSum n) := by
    rw [right_half hn (by omega)]
    exact (Nat.odd_iff.mpr (by omega : (n - 2) % 2 = 1)).mul
      (Nat.odd_iff.mpr (by omega : ((n - 1) / 2) % 2 = 1))
  have hd : 2 ∣ baseSum n + 1 := by
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k + 1, by omega⟩
  have hm := Nat.modEq_digits_sum 2 n (by omega) p
  rw [hs] at hm
  have hdp : 2 ∣ p := (hm.dvd_iff dvd_rfl).mpr hd
  have hpbig := sum_le_number (p := p) hn
  have hsbig := baseSum_large hn
  have hdprime := Nat.Prime.eq_one_or_self_of_dvd hp.1 2 hdp
  omega

private theorem lower_bound {n p : ℕ} (hn : 40 < n) (hp : Good n p) :
    (if n % 4 = 3 then 2 else 1) + baseSum n ≤ (Nat.digits n p).sum := by
  obtain ⟨r, hr⟩ := digits_decomp hp
  have hs := digits_sum_decomp hn hr
  have hn₀ := sum_ne_baseSum hn hp
  split
  · have hn₁ := sum_ne_baseSum_add_one hn hp (by assumption)
    omega
  · omega

private theorem min_length {n p : ℕ} (hn : 40 < n) (hp : Good n p) :
    n - 1 ≤ (Nat.digits n p).length := by
  obtain ⟨r, hr⟩ := digits_decomp hp
  have hs := digits_length_decomp hr
  by_contra! hshort
  have he : r.card = 0 := by omega
  have hempty := Multiset.card_eq_zero.mp he
  have hsum := digits_sum_decomp hn hr
  rw [hempty, Multiset.sum_zero, add_zero] at hsum
  have hlo := lower_bound hn hp
  rw [hsum] at hlo
  split at hlo <;> omega

private theorem sum_of_repetition {n p d : ℕ} (hn : 40 < n) (hp : Good n p)
    (hlen : (Nat.digits n p).length ≤ n - 1) (hrep : 2 ≤ (Nat.digits n p).count d) :
    (Nat.digits n p).sum = baseSum n + d := by
  obtain ⟨r, hr⟩ := digits_decomp hp
  have hl := digits_length_decomp hr
  have hmin := min_length hn hp
  have hcard : r.card = 1 := by omega
  obtain ⟨x, rfl⟩ := Multiset.card_eq_one.mp hcard
  have hc : 2 ≤ ((Nat.digits n p : Multiset ℕ)).count d := by simpa using hrep
  rw [hr, Multiset.count_add] at hc
  have hbase := (Multiset.nodup_iff_count_le_one.mp (required n).nodup) d
  have heq : x = d := by
    by_contra hnex
    simp [Ne.symm hnex] at hc
    omega
  rw [digits_sum_decomp hn hr, heq, Multiset.sum_singleton]

private theorem length_from_quotient {n p i k : ℕ} (hn : 40 < n)
    (h : p / n ^ i < n ^ k) : (Nat.digits n p).length ≤ i + k := by
  apply (Nat.digits_length_le_iff (by omega : 1 < n) p).mpr
  have hp := (Nat.div_lt_iff_lt_mul (pow_pos (by omega : 0 < n) i)).mp h
  simpa only [← pow_add, Nat.add_comm] using hp

private theorem digit_pos {n p d : ℕ} (hp : Good n p) (hd : d ∈ Nat.digits n p) : 1 ≤ d := by
  by_contra! h
  have hz : d = 0 := by omega
  exact hp.2.2.1 (hz ▸ hd)

private theorem n_sq_large {n : ℕ} (hn : 40 < n) : 2 * n + 3 ≤ n ^ 2 := by
  have h : 3 * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
  rw [pow_two]
  omega

private theorem prefix_two_sum {n p : ℕ} (hn : 40 < n) (hp : Good n p)
    (hq : p / n ^ (n - 3) < n + 2) : (Nat.digits n p).sum = baseSum n + 1 := by
  have hq' := hq.trans_le (show n + 2 ≤ n ^ 2 from (by omega : n + 2 ≤ 2*n+3).trans (n_sq_large hn))
  have hlen₀ := length_from_quotient hn hq'
  have hlen : (Nat.digits n p).length ≤ n - 1 := by omega
  have hmin := min_length hn hp
  have hl : ((Nat.digits n p).drop (n - 3)).length = 2 := by rw [List.length_drop]; omega
  obtain ⟨x, y, hxy⟩ := List.length_eq_two.mp hl
  have hsub := List.drop_sublist (n - 3) (Nat.digits n p)
  rw [hxy] at hsub
  have hx := digit_pos hp (hsub.subset (by simp : x ∈ [x,y]))
  have hy := digit_pos hp (hsub.subset (by simp : y ∈ [x,y]))
  have hq₂ : x + n * y < n + 2 := by
    rw [Nat.self_div_pow_eq_ofDigits_drop _ _ (by omega), hxy,
      Nat.ofDigits_cons, Nat.ofDigits_singleton] at hq
    exact hq
  have hy₁ : y = 1 := by
    by_contra he
    have hny := Nat.mul_le_mul_left n (show 2 ≤ y by omega)
    omega
  have hx₁ : x = 1 := by rw [hy₁, Nat.mul_one] at hq₂; omega
  rw [hx₁, hy₁] at hsub
  exact sum_of_repetition hn hp hlen (by simpa using hsub.count_le 1)

private theorem prefix_three_sum {n p : ℕ} (hn : 40 < n) (hp : Good n p)
    (hmod : n % 4 = 3) (hq : p / n ^ (n - 4) < n ^ 2 + 2*n + 3) :
    (Nat.digits n p).sum = baseSum n + 2 := by
  have hqpow : n ^ 2 + 2*n+3 ≤ n^3 := calc
    _ ≤ 2 * n^2 := by have h := n_sq_large hn; omega
    _ ≤ n * n^2 := Nat.mul_le_mul_right (n^2) (by omega)
    _ = n^2 * n := Nat.mul_comm _ _
    _ = _ := rfl
  have hlen₀ := length_from_quotient hn (hq.trans_le hqpow)
  have hlen : (Nat.digits n p).length ≤ n - 1 := by omega
  have hmin := min_length hn hp
  have hl : ((Nat.digits n p).drop (n - 4)).length = 3 := by rw [List.length_drop]; omega
  obtain ⟨x, y, z, hxyz⟩ := List.length_eq_three.mp hl
  have hsub := List.drop_sublist (n - 4) (Nat.digits n p)
  rw [hxyz] at hsub
  have hx := digit_pos hp (hsub.subset (by simp : x ∈ [x,y,z]))
  have hy := digit_pos hp (hsub.subset (by simp : y ∈ [x,y,z]))
  have hz := digit_pos hp (hsub.subset (by simp : z ∈ [x,y,z]))
  rw [Nat.self_div_pow_eq_ofDigits_drop _ _ (by omega), hxyz,
    Nat.ofDigits_cons, Nat.ofDigits_cons, Nat.ofDigits_singleton] at hq
  have hq₃ : x + n*y + (n*n)*z < n*n + 2*n + 3 := by
    simpa only [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc, pow_two] using hq
  have hz₁ : z = 1 := by
    by_contra he
    have hm := Nat.mul_le_mul_left (n*n) (show 2 ≤ z by omega)
    have hy' := Nat.mul_le_mul_left n hy
    have hs := n_sq_large hn
    rw [pow_two] at hs
    omega
  rw [hz₁, Nat.mul_one] at hq₃
  have hy₂ : y ≤ 2 := by
    by_contra! h
    have hm := Nat.mul_le_mul_left n (show 3 ≤ y by omega)
    omega
  have not_two_ones : ¬ 2 ≤ (Nat.digits n p).count 1 := by
    intro h
    have hlo := lower_bound hn hp
    have hs := sum_of_repetition hn hp hlen h
    rw [if_pos hmod, hs] at hlo
    omega
  have hy_eq : y = 2 := by
    by_contra he
    have hy₁ : y = 1 := by omega
    rw [hy₁, hz₁] at hsub
    have hs := (List.sublist_cons_self x [1,1]).trans hsub
    exact not_two_ones (by simpa using hs.count_le 1)
  rw [hy_eq] at hq₃
  have hx₂ : x ≤ 2 := by omega
  have hx_eq : x = 2 := by
    by_contra he
    have hx₁ : x = 1 := by omega
    rw [hx₁, hy_eq, hz₁] at hsub
    exact not_two_ones (by simpa using hsub.count_le 1)
  rw [hx_eq, hy_eq, hz₁] at hsub
  exact sum_of_repetition hn hp hlen (by simpa using hsub.count_le 2)

private theorem least_good {n p : ℕ} (hp : Good n p) : Good n (a n) ∧ a n ≤ p := by
  have hne : {q : ℕ | Good n q}.Nonempty := ⟨p, hp⟩
  exact ⟨Nat.sInf_mem hne, Nat.sInf_le hp⟩

private theorem witness_sum {n : ℕ} (hn : 40 < n)
    (hw : ∃ p : ℕ, Good n p ∧ (if n % 4 = 3 then
      p / n ^ (n - 4) < n ^ 2 + 2*n + 3 else p / n ^ (n - 3) < n + 2)) :
    (Nat.digits n (a n)).sum = (if n % 4 = 3 then 2 else 1) + baseSum n := by
  obtain ⟨p, hp, hq⟩ := hw
  obtain ⟨ha, hap⟩ := least_good hp
  by_cases hc : n % 4 = 3
  · rw [if_pos hc] at hq
    have hs := prefix_three_sum hn ha hc (lt_of_le_of_lt (Nat.div_le_div_right hap) hq)
    simpa [hc, Nat.add_comm] using hs
  · rw [if_neg hc] at hq
    have hs := prefix_two_sum hn ha (lt_of_le_of_lt (Nat.div_le_div_right hap) hq)
    simpa [hc, Nat.add_comm] using hs
/-- The ordered prime witnesses on a finite parameter interval. -/
def H1 : Prop := ∀ n : ℕ, 40 < n → n ≤ 44 →
  ∃ p : ℕ, Good n p ∧ (if n % 4 = 3 then p / n ^ (n - 4) < n ^ 2 + 2*n + 3
    else p / n ^ (n - 3) < n + 2)
/-- The ordered prime witnesses on a finite parameter interval. -/
def H2 : Prop := ∀ n : ℕ, 44 < n → n ≤ 48 →
  ∃ p : ℕ, Good n p ∧ (if n % 4 = 3 then p / n ^ (n - 4) < n ^ 2 + 2*n + 3
    else p / n ^ (n - 3) < n + 2)
/-- Prime witnesses in the first ordered region beyond the finite box. -/
def H3 : Prop := ∀ n : ℕ, 48 < n → n % 4 ≠ 3 →
  ∃ p : ℕ, Good n p ∧ p / n ^ (n - 3) < n + 2

/-- Prime witnesses in the second ordered region beyond the finite box. -/
def H4 : Prop := ∀ n : ℕ, 48 < n → n % 4 = 3 →
  ∃ p : ℕ, Good n p ∧ p / n ^ (n - 4) < n ^ 2 + 2*n + 3
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a371512_R1.H2 := by
  intro h1 h2 h3 h4 n hn
  apply witness_sum hn
  by_cases hfirst : n ≤ 44
  · exact h1 n hn hfirst
  · by_cases hlast : n ≤ 48
    · exact h2 n (by omega) hlast
    · by_cases hc : n % 4 = 3
      · obtain ⟨p, hp, hq⟩ := h4 n (by omega) hc
        exact ⟨p, hp, by simpa [hc] using hq⟩
      · obtain ⟨p, hp, hq⟩ := h3 n (by omega) hc
        exact ⟨p, hp, by simpa [hc] using hq⟩

end OMA.R_oeis_a371512_R1_H2_R1
