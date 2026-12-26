import OMAReductions.R_mo_144208_R1_H4_R2
import Mathlib

-- Credit: @ArcaneSgtPepper

-- Credit: @bigdegenenergy

/-! The outer exponent three forces a short list of cases by shifted valuations. -/

open Finset

open OMA.R_mo_144208_R1_H4_R2

namespace OMA.P_mo_144208_R1_H4_R2_H2

private abbrev P (e n : ℕ) : ℕ := ∑ k ∈ range (n + 1), k ^ e
private abbrev F (e N : ℕ) : ℤ := ∑ k ∈ range N, (k : ℤ) ^ e

private lemma even_term_mod_eight (j e : ℕ) (he : 3 ≤ e) :
    ((2 * j : ℕ) : ZMod 8) ^ e = 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 3 := ⟨e - 3, by omega⟩
  push_cast
  rw [pow_add, mul_pow (2 : ZMod 8) (j : ZMod 8) 3, show (2 : ZMod 8) ^ 3 = 0 by decide, zero_mul, mul_zero]

private lemma odd_term_square (j : ℕ) : (2 * (j : ZMod 8) + 1) ^ 2 = 1 := by
  have h : ∀ z : ZMod 8, (2 * z + 1) ^ 2 = 1 := by decide +kernel
  exact h j

private lemma odd_term_mod_eight (j e : ℕ) :
    ((2 * j + 1 : ℕ) : ZMod 8) ^ e = if Even e then 1 else 2 * (j : ZMod 8) + 1 := by
  push_cast
  split_ifs with h
  · obtain ⟨d, rfl⟩ := h
    rw [← two_mul, pow_mul, odd_term_square, one_pow]
  · obtain ⟨d, rfl⟩ := Nat.not_even_iff_odd.mp h
    rw [pow_succ, pow_mul, odd_term_square, one_pow, one_mul]

private lemma paired_sum_eight (e m : ℕ) (he : 3 ≤ e) :
    (∑ k ∈ range (2 * m), (k : ZMod 8) ^ e) =
      if Even e then (m : ZMod 8) else (m : ZMod 8) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, sum_range_succ, sum_range_succ,
      ih, even_term_mod_eight m e he, add_zero, odd_term_mod_eight]
    push_cast
    split_ifs <;> ring

private lemma P_mod_eight (e n : ℕ) (he : 3 ≤ e) (hr : n % 4 = 1 ∨ n % 4 = 2) :
    (P e n : ZMod 8) = if Even e then (((n + 1) / 2 : ℕ) : ZMod 8) else 1 := by
  let m := (n + 1) / 2
  have hmo : Odd m := Nat.odd_iff.mpr (by dsimp [m]; omega)
  have hsq : (m : ZMod 8) ^ 2 = 1 := by
    obtain ⟨k, hk⟩ := hmo
    rw [hk]
    push_cast
    exact odd_term_square k
  have hcases : n + 1 = 2 * m ∨ n + 1 = 2 * m + 1 := by dsimp [m]; omega
  have h' : (P e n : ZMod 8) = if Even e then (m : ZMod 8) else 1 := by
    simp only [P, Nat.cast_sum, Nat.cast_pow]
    rcases hcases with hc | hc
    · rw [hc, paired_sum_eight e m he, hsq]
    · rw [hc, sum_range_succ, paired_sum_eight e m he, hsq, even_term_mod_eight m e he, add_zero]
  exact h'

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private lemma cube_residue {a n : ℕ} (ha : 3 ≤ a) (hr : n % 4 = 1 ∨ n % 4 = 2)
    (h : P a n ^ 3 = P (3 * a + 1) n) : n % 16 = 1 ∨ n % 16 = 2 := by
  let m := (n + 1) / 2
  have hm : Odd m := Nat.odd_iff.mpr (by dsimp [m]; omega)
  have hsq : (m : ZMod 8) ^ 2 = 1 := by
    obtain ⟨k, hk⟩ := hm
    rw [hk]
    push_cast
    exact odd_term_square k
  have hz := congrArg (fun x : ℕ => (x : ZMod 8)) h
  rw [Nat.cast_pow, P_mod_eight a n ha hr, P_mod_eight (3 * a + 1) n (by omega) hr] at hz
  change (if Even a then (m : ZMod 8) else 1) ^ 3 =
    (if Even (3 * a + 1) then (m : ZMod 8) else 1) at hz
  have hpar : Even (3 * a + 1) ↔ ¬ Even a := by simp only [Nat.even_iff]; omega
  have hm1 : (m : ZMod 8) = 1 := by
    by_cases hea : Even a
    · rw [if_pos hea, if_neg (by simp [hpar, hea]), pow_succ, hsq, one_mul] at hz
      exact hz
    · simpa [hpar, hea] using hz.symm
  have hm8 : m % 8 = 1 := (ZMod.natCast_eq_natCast_iff' m 1 8).mp hm1
  dsimp [m] at hm8
  omega

private lemma factor_offset (N : ℕ) (hN : N ≠ 0) (h16 : 16 ∣ N) :
    ∃ t m : ℕ, 3 ≤ t ∧ Odd m ∧ N = 2 ^ (t + 1) * m := by
  let v := padicValNat 2 N
  have hv : 4 ≤ v := (padicValNat_dvd_iff_le hN).mp h16
  obtain ⟨m, hm⟩ := pow_padicValNat_dvd (p := 2) (n := N)
  have hnot : ¬ 2 ∣ m := by
    rintro ⟨r, hr⟩
    apply pow_succ_padicValNat_not_dvd (p := 2) hN
    exact ⟨r, calc
      N = 2 ^ padicValNat 2 N * m := hm
      _ = 2 ^ (padicValNat 2 N + 1) * r := by rw [hr, pow_succ, mul_assoc]⟩
  exact ⟨v - 1, m, by omega, Nat.odd_iff.mpr (by omega), by rwa [show v - 1 + 1 = v by omega]⟩

private lemma base_terms (d s : ℕ) (hd : 0 < d) (hs : s = 1 ∨ s = 2) :
    P d s = 1 + (if s = 2 then 2 ^ d else 0) := by
  rcases hs with rfl | rfl <;> simp [P, sum_range_succ, zero_pow hd.ne']

private lemma offset_congr {e s t m N : ℕ} (he : 3 ≤ e) (hs : s = 1 ∨ s = 2)
    (ht : 3 ≤ t) (hm : Odd m) (hN : N = 2 ^ (t + 1) * m) :
    ∃ r : ℕ, Odd r ∧
      let u := if Even e then t else t + 1
      (P e (N + s) : ℤ) ≡ (P e s : ℤ) + (2 : ℤ) ^ u * (r : ℤ) [ZMOD 2 ^ (u + 1)] := by
  have hcast : (N : ℤ) = (2 : ℤ) ^ (t + 1) * m := by exact_mod_cast hN
  have hsums : (P e (N + s) : ℤ) = F e N + ∑ k ∈ range (s + 1), ((N + k : ℕ) : ℤ) ^ e := by
    simp only [P, F, Nat.cast_sum, Nat.cast_pow]
    rw [Nat.add_assoc, sum_range_add]
  by_cases heven : Even e
  · refine ⟨m, hm, ?_⟩
    simp only [heven, if_true]
    rw [hsums, cast_P, add_comm (F e (s + 1))]
    have hblock := even_sum_mod e (by omega) heven m t
    rw [← hN] at hblock
    apply hblock.add
    apply sum_mod
    intro k hk
    push_cast
    have hdvd : (2 : ℤ) ^ (t + 1) ∣ (N : ℤ) := by rw [hcast]; exact dvd_mul_right _ _
    simpa using (hdvd.modEq_zero_int.add_right (k : ℤ)).pow e
  · obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by omega⟩
    have hd : 0 < d := by omega
    have hdo : Odd (d + 1) := Nat.not_even_iff_odd.mp heven
    have hde : Even d := by obtain ⟨k, hk⟩ := hdo; exact ⟨k, by omega⟩
    have hdp : Odd (P d s) := by
      rw [base_terms d s hd hs]
      have h2 : 2 ∣ 2 ^ d := dvd_pow_self _ hd.ne'
      apply Nat.odd_iff.mpr
      split <;> omega
    let r := (d + 1) * m * P d s
    refine ⟨r, (hdo.mul hm).mul hdp, ?_⟩
    simp only [heven, if_false]
    rw [hsums, cast_P]
    have hmod : (2 : ℤ) ^ (t + 1 + 1) ∣ (N : ℤ) ^ 2 := by
      rw [hcast, mul_pow, ← pow_mul]
      exact (pow_dvd_pow _ (by omega)).trans (dvd_mul_right _ _)
    have hblock := odd_sum_mod d hd hde m t
    rw [← hN] at hblock
    have hbig : (2 : ℤ) ^ (t + 1 + 1) ∣ 2 ^ (2 * t) := pow_dvd_pow _ (by omega)
    have hzero : F (d + 1) N ≡ 0 [ZMOD 2 ^ (t + 1 + 1)] := by
      have hpow : (2 : ℤ) ^ (t + 1 + 1) ∣ (N : ℤ) ^ (d + 1) :=
        hmod.trans (pow_dvd_pow _ (by omega))
      exact (endpoint _ _ _ hpow).symm.trans
        ((hblock.of_dvd (pow_dvd_pow _ (by omega))).trans
          ((hbig.trans (dvd_mul_right _ _)).modEq_zero_int))
    have hshift :
        (∑ k ∈ range (s + 1), ((N + k : ℕ) : ℤ) ^ (d + 1)) ≡
          F (d + 1) (s + 1) + (2 : ℤ) ^ (t + 1) * (r : ℤ)
          [ZMOD 2 ^ (t + 1 + 1)] := by
      have hr : (2 : ℤ) ^ (t + 1) * (r : ℤ) = (F d (s + 1)) * (((d + 1 : ℕ) : ℤ) * N) := by
        rw [hcast]
        simp only [r, Nat.cast_mul, P, F, Nat.cast_sum, Nat.cast_pow]
        ring
      rw [hr, F, F, sum_mul, ← sum_add_distrib]
      apply sum_mod
      intro k hk
      push_cast
      simpa only [Nat.cast_add, Nat.cast_one, add_comm (N : ℤ) (k : ℤ), mul_left_comm, mul_assoc, mul_comm] using
        (pow_linear (k : ℤ) N d).of_dvd hmod
    simpa only [zero_add] using hzero.add hshift

private lemma compare_offset {x e u r : ℕ} (hx : x ≠ 0) (hr : Odd r)
    (h : (x : ℤ) ≡ (2 : ℤ) ^ e + (2 : ℤ) ^ u * (r : ℤ) [ZMOD 2 ^ (u + 1)]) :
    (e < u → padicValNat 2 x = e) ∧ (u < e → padicValNat 2 x = u) ∧
      min e u ≤ padicValNat 2 x := by
  have hdrop {t p : ℕ} (hlt : t < p) (z : ℤ) :
      (2 : ℤ) ^ p * z ≡ 0 [ZMOD 2 ^ (t + 1)] :=
    ((pow_dvd_pow _ (by omega : t + 1 ≤ p)).trans (dvd_mul_right _ _)).modEq_zero_int
  have hsmall (hle : e < u) : padicValNat 2 x = e := by
    apply val_two_of_congr hx (show Odd (1 : ℕ) by decide)
    have h' := (h.of_dvd (pow_dvd_pow _ (by omega : e + 1 ≤ u + 1))).trans
      ((hdrop hle (r : ℤ)).add_left ((2 : ℤ) ^ e))
    simpa using h'
  have hlarge (hle : u < e) : padicValNat 2 x = u := by
    apply val_two_of_congr hx hr
    have h' : (2 : ℤ) ^ e + 2 ^ u * (r : ℤ) ≡ 2 ^ u * (r : ℤ) [ZMOD 2 ^ (u + 1)] := by
      simpa using (hdrop hle 1).add_right ((2 : ℤ) ^ u * (r : ℤ))
    exact h.trans h'
  refine ⟨hsmall, hlarge, ?_⟩
  rcases lt_trichotomy e u with hz | rfl | hz
  · rw [hsmall hz, min_eq_left hz.le]
  · rw [min_self]
    have hp := h.of_dvd (pow_dvd_pow (2 : ℤ) (Nat.le_succ e))
    have hdiv : (2 : ℤ) ^ e ∣ (x : ℤ) :=
      hp.dvd_iff.mpr (dvd_add (dvd_refl _) (dvd_mul_right _ _))
    exact (padicValNat_dvd_iff_le hx).mp (by exact_mod_cast hdiv)
  · rw [hlarge hz, min_eq_right hz.le]

private lemma shifted_val {e s t m N : ℕ} (he : 3 ≤ e) (hs : s = 1 ∨ s = 2)
    (ht : 3 ≤ t) (hm : Odd m) (hN : N = 2 ^ (t + 1) * m) (hn : 5 ≤ N + s) :
    let u := if Even e then t else t + 1
    let z := padicValNat 2 (P e (N + s) - 1)
    (s = 1 → z = u) ∧ (s = 2 → (e < u → z = e) ∧ (u < e → z = u) ∧ min e u ≤ z) := by
  obtain ⟨r, hro, h⟩ := offset_congr he hs ht hm hN
  dsimp only at h ⊢
  have hx : P e (N + s) - 1 ≠ 0 := by
    have hl : 1 + 2 ^ e ≤ P e (N + s) := by
      unfold P
      have hsub : ({1, 2} : Finset ℕ) ⊆ range (N + s + 1) := by
        intro j hj
        simp only [mem_insert, mem_singleton] at hj
        rcases hj with rfl | rfl <;> exact mem_range.mpr (by omega)
      simpa using sum_le_sum_of_subset (f := fun k : ℕ => k ^ e) hsub
    have hpos : 0 < (2 : ℕ) ^ e := by positivity
    omega
  have hp : 1 ≤ P e (N + s) := by omega
  have hh := h.sub_right 1
  have hcast : ((P e (N + s) - 1 : ℕ) : ℤ) = (P e (N + s) : ℤ) - 1 := by
    rw [Nat.cast_sub hp, Nat.cast_one]
  rw [← hcast, base_terms e s (by omega) hs] at hh
  push_cast at hh
  constructor
  · intro hs1
    have h' : ((P e (N + s) - 1 : ℕ) : ℤ) ≡
        (2 : ℤ) ^ (if Even e then t else t + 1) * (r : ℤ)
        [ZMOD 2 ^ ((if Even e then t else t + 1) + 1)] := by
      simpa [hs1, add_comm] using hh
    exact val_two_of_congr hx hro h'
  · intro hs2
    have h' : ((P e (N + s) - 1 : ℕ) : ℤ) ≡
        (2 : ℤ) ^ e + (2 : ℤ) ^ (if Even e then t else t + 1) * (r : ℤ)
        [ZMOD 2 ^ ((if Even e then t else t + 1) + 1)] := by
      simpa [hs2, add_comm, add_left_comm, add_assoc] using hh
    exact compare_offset hx hro h'

private lemma cube_minus_val (x : ℕ) (hx : 1 < x) :
    padicValNat 2 (x ^ 3 - 1) = padicValNat 2 (x - 1) := by
  have hfac : x ^ 3 - 1 = (x - 1) * (x ^ 2 + x + 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, x = k + 1 := ⟨x - 1, by omega⟩
    have hk : 1 ≤ (k + 1) ^ 3 := Nat.succ_le_of_lt (pow_pos (Nat.succ_pos k) 3)
    rw [Nat.add_sub_cancel, Nat.sub_eq_iff_eq_add hk]
    ring
  have hodd : ¬ 2 ∣ x ^ 2 + x + 1 := by
    have even_prod : 2 ∣ x * (x + 1) := by
      rcases (show 2 ∣ x ∨ 2 ∣ x + 1 by omega) with h | h
      · exact h.trans (dvd_mul_right _ _)
      · exact h.trans (dvd_mul_left _ _)
    rw [show x ^ 2 + x + 1 = x * (x + 1) + 1 by ring]
    omega
  rw [hfac, padicValNat.mul (by omega) (by positivity), padicValNat.eq_zero_of_not_dvd hodd,
    add_zero]

private lemma cube_exponential_bound (a : ℕ) (ha : 9 ≤ a) :
    (a + 1) ^ 3 ≤ 2 ^ (a + 1) := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ a ha ih =>
    have hstep : (a + 2) ^ 3 ≤ 2 * (a + 1) ^ 3 := by
      obtain ⟨k, rfl⟩ : ∃ k, a = k + 9 := ⟨a - 9, by omega⟩
      calc
        _ ≤ (k + 9 + 2) ^ 3 + (k ^ 3 + 27 * k ^ 2 + 237 * k + 669) := Nat.le_add_right _ _
        _ = _ := by ring
    rw [show (2 : ℕ) ^ (a + 1 + 1) = 2 * 2 ^ (a + 1) by rw [pow_succ']]
    exact hstep.trans (Nat.mul_le_mul_left 2 ih)

private lemma cube_exclusion {a n : ℕ} (ha : 0 < a) (hn : 5 ≤ n)
    (hsize : n < (a + 1) ^ 3) (hr : n % 4 = 1 ∨ n % 4 = 2)
    (heq : P a n ^ 3 = P (3 * a + 1) n) : False := by
  by_cases ha3 : 3 ≤ a
  swap
  · have hn' : n < 27 := hsize.trans_le (Nat.pow_le_pow_left (by omega : a + 1 ≤ 3) 3)
    have ha2 : a ≤ 2 := by omega
    interval_cases a <;> interval_cases n <;> norm_num at hsize <;> revert heq <;> decide +kernel
  have hs := cube_residue ha3 hr heq
  let s := n % 16
  let N := n - s
  have hNs : n = N + s := by dsimp [N, s]; omega
  have hs12 : s = 1 ∨ s = 2 := hs
  have hN0 : N ≠ 0 := by omega
  have h16 : 16 ∣ N := by dsimp [N, s]; omega
  obtain ⟨t, m, ht, hm, hN⟩ := factor_offset N hN0 h16
  have hva := shifted_val ha3 hs12 ht hm hN (by omega)
  have hvc := shifted_val (e := 3 * a + 1) (by omega) hs12 ht hm hN (by omega)
  have hval := congrArg (fun x : ℕ => padicValNat 2 (x - 1)) heq
  have hp : 1 < P a n := by
    have hsub : ({1, 2} : Finset ℕ) ⊆ range (n + 1) := by
      intro j hj
      simp only [mem_insert, mem_singleton] at hj
      rcases hj with rfl | rfl <;> exact mem_range.mpr (by omega)
    have hlow : 1 + 2 ^ a ≤ P a n := by
      simpa [P] using sum_le_sum_of_subset (f := fun k : ℕ => k ^ a) hsub
    have hpos : 0 < (2 : ℕ) ^ a := by positivity
    omega
  rw [cube_minus_val (P a n) hp, hNs] at hval
  have hpar : Even (3 * a + 1) ↔ ¬ Even a := by simp only [Nat.even_iff]; omega
  have hs2 : s = 2 := by
    rcases hs12 with hs1 | hs2
    · have hza := hva.1 hs1
      have hzc := hvc.1 hs1
      rw [hza, hzc] at hval
      by_cases hpa : Even a <;> simp [hpar, hpa] at hval
    · exact hs2
  have ht_eq : t = a := by
    have hza := hva.2 hs2
    have hzc := hvc.2 hs2
    by_cases hpa : Even a
    · simp [hpar, hpa] at hza hzc
      rcases lt_trichotomy t a with hlt | he | hgt
      · rw [hza.2.1 hlt, hzc.2.1 (by omega)] at hval
        omega
      · exact he
      · have hh := hzc.2.2
        rw [hza.1 hgt] at hval
        omega
    · simp [hpar, hpa] at hza hzc
      rcases lt_trichotomy t a with hlt | he | hgt
      · have hh := hza.2.2
        rw [hzc.2.1 (by omega)] at hval
        omega
      · exact he
      · have hh := hzc.2.2
        rw [hza.1 (by omega)] at hval
        omega
  have hmpos : 1 ≤ m := by have := Nat.odd_iff.mp hm; omega
  have hn_form : n = 2 ^ (a + 1) * m + 2 := by
    rw [hNs, hN, ht_eq, hs2]
  have ha8 : a ≤ 8 := by
    by_contra hlarge
    have hle := cube_exponential_bound a (by omega)
    have hpow := Nat.mul_le_mul_left (2 ^ (a + 1)) hmpos
    rw [mul_one] at hpow
    omega
  rw [hn_form] at heq hsize
  interval_cases a <;> norm_num at hsize
  all_goals
    have hm_lt : m < 5 := by omega
    interval_cases m <;> norm_num at hsize <;> revert heq <;> decide +kernel

end OMA.P_mo_144208_R1_H4_R2_H2

theorem OMA.solution : OMA.R_mo_144208_R1_H4_R2.H2 := by
  intro a n ha hn hsize hr heq
  rw [target_sum ha n, target_sum (by omega : 0 < 3 * a + 1) n] at heq
  exact OMA.P_mo_144208_R1_H4_R2_H2.cube_exclusion ha hn hsize hr heq
