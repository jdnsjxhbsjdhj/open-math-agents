import OMAReductions.R_oeis_a060318_R2_H2_R1

-- Reduction oeis-a060318.R2.H2.R1.H2.R1 of step oeis-a060318.R2.H2.R1.H2
-- Credit: @erubboli

/-!
A two-frequency criterion for the odd tail of OEIS A060318. The frequencies
are applied to **unshifted** powers of two. A distinct-power sum forces
2^n−1 into the bottom half of every residue interval modulo 3^k. Adding one
can cross the halfway point only at a string of ternary ones. LTE at 3
rules this out whenever 2·3^(k−1) > n+1.

On that semicircle 2 sin t + cos(2t) ≥ 1. Thus two one-sided estimates
in the same middle window suffice. They are open inputs, not assertions
of digit normality. Neither requires controlling all frequencies.
-/

namespace OMA.R_oeis_a060318_R2_H2_R1_H2_R1

open Finset Real

/-- First harmonic, imaginary part only. -/
def H1 : Prop := ∀ n : ℕ, 8192 ≤ n → n % 2 = 1 →
    let I := Icc (n/3+1) (n/2)
    3 * ∑ k ∈ I, sin (2*π * 2^n / 3^k) ≤ (I.card : ℝ)

/-- Second harmonic, real part only. -/
def H2 : Prop := ∀ n : ℕ, 8192 ≤ n → n % 2 = 1 →
    let I := Icc (n/3+1) (n/2)
    3 * ∑ k ∈ I, cos (2 * (2*π * 2^n / 3^k)) < (I.card : ℝ)

lemma lower_half (s : Finset ℕ) (k : ℕ) : 2*((∑ i ∈ s, 3^i) % 3^k) < 3^k := by
  have geom (j : ℕ) : 2*(∑ i ∈ range j, 3^i) + 1 = 3^j := by
    induction j with
    | zero => simp
    | succ j ih => rw [sum_range_succ,pow_succ]; omega
  have small : (∑ i ∈ s with i < k, 3^i) ≤ ∑ i ∈ range k, 3^i :=
    sum_le_sum_of_subset (fun i hi => mem_range.mpr (mem_filter.mp hi).2)
  have big : 3^k ∣ (∑ i ∈ s with ¬i < k, 3^i) := by
    exact dvd_sum fun i hi => pow_dvd_pow 3 (le_of_not_gt (mem_filter.mp hi).2)
  rw [← sum_filter_add_sum_filter_not s (fun i => i < k),Nat.add_mod,
    Nat.mod_eq_zero_of_dvd big,add_zero,Nat.mod_mod]
  have := geom k
  rw [Nat.mod_eq_of_lt (by omega : (∑ i ∈ s with i < k, 3^i) < 3^k)]
  omega

/-- The unique residue that can cross the midpoint would force a
large power of three to divide half of n+1. -/
lemma no_crossing {n k : ℕ} (ho : n % 2 = 1) (hk : n+1 < 2*3^(k-1)) :
    2*(2^n % 3^k) ≠ 3^k+1 := by
  intro he
  obtain ⟨m,hm⟩ : ∃ m : ℕ, n+1 = 2*m := ⟨(n+1)/2,by omega⟩
  have hm0 : 0 < m := by omega
  have hcon : 1 ≡ 4^m [MOD 3^k] := by
    have h : 2*(2^n % 3^k) ≡ 2*2^n [MOD 3^k] := (Nat.mod_modEq _ _).mul_left _
    rw [he, ← pow_succ', hm, pow_mul] at h
    exact (show 1 ≡ 3^k+1 [MOD 3^k] by simp [Nat.ModEq]).trans h
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hpos : 1 < 4^m := one_lt_pow₀ (by decide) hm0.ne'
  have hval := padicValNat.pow_sub_pow (by decide : Odd 3) (by decide : 1 < 4)
    (by decide) (by decide) hm0.ne'
  rw [one_pow,show 4-1=3 by decide,padicValNat.self (by decide : 1 < 3)] at hval
  have heval := (padicValNat_dvd_iff_le (by omega : 4^m-1 ≠ 0)).mp hcon.dvd'
  have hd : 3^(k-1) ∣ m := (padicValNat_dvd_iff_le hm0.ne').mpr (by omega)
  have := Nat.le_of_dvd hm0 hd
  omega

lemma unshifted_half (s : Finset ℕ) {n k : ℕ} (ho : n % 2 = 1)
    (he : 2^n = 1 + ∑ i ∈ s, 3^i) (hk : n+1 < 2*3^(k-1)) :
    2*(2^n % 3^k) ≤ 3^k := by
  have hl := lower_half s k
  have hle : 2^n % 3^k ≤ 1 + (∑ i ∈ s, 3^i) % 3^k := by
    rw [he, ← Nat.add_mod_mod]
    exact Nat.mod_le _ _
  have := no_crossing ho hk
  omega

lemma sine_lower {a b : ℕ} (hb : 0 < b) (hr : 2*(a%b) ≤ b) :
    0 ≤ sin (2*π*a/b) := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have e : (2*π*a/b : ℝ) = 2*π*(a%b:ℕ)/b + (a/b:ℕ)*(2*π) := by
    have hx : ((a%b:ℕ):ℝ) + b * ((a/b:ℕ):ℝ) = a := by exact_mod_cast Nat.mod_add_div a b
    field_simp
    linear_combination -hx
  rw [e,Real.sin_add_nat_mul_two_pi]
  apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
  apply (div_le_iff₀ hb').mpr
  have hr' : (2:ℝ)*(a%b:ℕ) ≤ b := by exact_mod_cast hr
  linarith only [mul_le_mul_of_nonneg_left hr' Real.pi_pos.le]

lemma harmonic_lower (t : ℝ) (hs : 0 ≤ sin t) : 1 ≤ 2*sin t + cos (2*t) := by
  rw [Real.cos_two_mul]
  nlinarith [Real.sin_sq_add_cos_sq t, Real.sin_le_one t]

lemma window_gap {n k : ℕ} (hn : 8192 ≤ n) (h : n/3+1 ≤ k) : n+1 < 2*3^(k-1) := by
  have bound (m : ℕ) : 2*m+1 ≤ 3^m := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ]; omega
  have := bound (k-1)
  omega

theorem main : H1 → H2 → OMA.R_oeis_a060318_R2_H2_R1.H2 := by
  intro h₁ h₂ s n _ _ hn ho _ he
  let I := Icc (n/3+1) (n/2)
  let t (k : ℕ) := 2*π * 2^n / 3^k
  have hsin : 3 * ∑ k ∈ I, sin (t k) ≤ (I.card:ℝ) := h₁ n hn ho
  have hcos : 3 * ∑ k ∈ I, cos (2*t k) < (I.card:ℝ) := h₂ n hn ho
  have hsum : ∑ _k ∈ I, (1:ℝ) ≤ ∑ k ∈ I, (2*sin (t k) + cos (2*t k)) := by
    refine sum_le_sum fun k hk => harmonic_lower _ ?_
    have hh := unshifted_half s ho he (window_gap hn (mem_Icc.mp hk).1)
    simpa only [Nat.cast_pow,Nat.cast_ofNat,t] using sine_lower (by positivity) hh
  rw [sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,← mul_sum] at hsum
  linarith only [hsin,hcos,hsum]

end OMA.R_oeis_a060318_R2_H2_R1_H2_R1
