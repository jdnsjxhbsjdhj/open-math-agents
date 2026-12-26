import OMAReductions.R_Erdos1093_erdos_1093_parts_ii_R2

/-!
# Height forcing from sums over reciprocal primes

For a prime p just above k/2 the units digit in Lucas' theorem forces
k - p ≤ n % p. Thus n lies strictly below a multiple of p, at distance at
most 2p - k. We use this in two ways.

* When n ≤ Bk, two suitably spaced primes near k/2 suffice. Their next
  multiples above n have the same multiplier, and the two allowed intervals
  for n are disjoint. The prime supply needed here follows from the prime
  number theorem.
* For a smooth term x = n - i and k/2 < p ≤ 6k/11, the phase x/p + 2i/k
  differs from an integer by at most 1/6. The shift 2i/k is independent of p.
  This makes a large first Fourier coefficient necessary. The remaining
  analytic conjecture only concerns frequencies x that are smooth and have
  a nearby smooth predecessor. Neither the offset i nor the binomial
  coefficient occurs in it.
-/

namespace OMA.R_Erdos1093_erdos_1093_parts_ii_R2_H2_R1

open Finset

/-- Primes in fixed relative intervals immediately to the right of k/2.
For positive A this is the interval (k/2, (1 + 1/A)k/2]. -/
def H1 : Prop :=
  ∀ A : ℕ, 0 < A → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    ∃ p : ℕ, p.Prime ∧ k < 2 * p ∧ A * (2 * p - k) ≤ k

/-- A uniform bound for the first harmonic of x/p over a fixed band of primes.
Only the range above a sufficiently large constant multiple of k and below
the height cutoff is needed. The quantifier over t allows any common rotation. -/
def H2 : Prop :=
  ∃ A K : ℕ, ∀ k x y : ℕ, K ≤ k → A * k < x → Nat.log 2 x ^ 5 < k ^ 4 →
    y < x → x - y < k → x ∈ Nat.smoothNumbers (k + 1) → y ∈ Nat.smoothNumbers (k + 1) →
    let S := (Finset.range (k + 1)).filter (fun p : ℕ => p.Prime ∧ k < 2 * p ∧ 11 * p ≤ 6 * k)
    ∀ t : ℝ, (∑ p ∈ S, Real.cos (((x : ℝ) / p + t) * (2 * Real.pi))) < (S.card : ℝ) / 2

/-- The units digit obstruction from Lucas' theorem. -/
lemma residue {n k p : ℕ} (hp : p.Prime) (hpk : p ≤ k) (hkp : k < 2 * p)
    (hC : ∀ r : ℕ, r.Prime → r ∣ n.choose k → k < r) :
    k - p ≤ n % p := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hmod : k % p = k - p := by
    rw [Nat.mod_eq_sub_mod hpk, Nat.mod_eq_of_lt (by omega)]
  by_contra! h
  have hc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := n) (k := k)
  rw [hmod, Nat.choose_eq_zero_of_lt h, zero_mul, Nat.modEq_zero_iff_dvd] at hc
  exact (hC p hp hc).not_ge hpk

/-- Apply the prime supply twice, moving the left endpoint by three times
the first prime's excess over k/2. -/
lemma prime_pair (h : H1) (B : ℕ) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      k < 2 * p ∧ 3 * p ≤ k + q ∧ (2 * B + 2) * (2 * q - k) ≤ k := by
  let D := 2 * B + 2
  obtain ⟨K, hK⟩ := h (8 * D) (by unfold D; omega)
  refine ⟨K, ?_⟩
  intro k hk
  obtain ⟨p, hp, hkp, hsmall⟩ := hK k hk
  let u := 2 * p - k
  change 8 * D * u ≤ k at hsmall
  have hu : u ≤ D * u := Nat.le_mul_of_pos_left _ (by unfold D; omega)
  rw [mul_assoc] at hsmall
  obtain ⟨q, hq, hkq, hnext⟩ := hK (k + 3 * u) (by omega)
  rw [mul_assoc] at hnext
  have he : 2 * q - k = (2 * q - (k + 3 * u)) + 3 * u := by omega
  refine ⟨p, q, hp, hq, hkp, by unfold u at hkq; omega, ?_⟩
  change D * (2 * q - k) ≤ k
  rw [he, mul_add, mul_left_comm D 3 u]
  omega

/-- If both primes satisfy the Lucas constraint and n ≤ Bk, even the
quotient n / p is too small to allow the next multiple to change index. -/
lemma large_ratio {n k B p q : ℕ} (hn : 2 * k ≤ n) (hp : p.Prime) (hq : q.Prime)
    (hkp : k < 2 * p) (hsep : 3 * p ≤ k + q) (hclose : (2 * B + 2) * (2 * q - k) ≤ k)
    (hC : ∀ r : ℕ, r.Prime → r ∣ n.choose k → k < r) :
    B * k < n := by
  by_contra! hsmall
  have hpq : p < q := by omega
  have hwidth : 2 * (2 * q - k) ≤ k :=
    (Nat.mul_le_mul_right _ (show 2 ≤ 2 * B + 2 by omega)).trans hclose
  have hrp := residue hp (by omega) hkp hC
  have hrq := residue hq (by omega) (by omega) hC
  have hb : n / p ≤ 2 * B := by
    apply Nat.div_le_of_le_mul
    calc n ≤ B * k := hsmall
      _ ≤ B * (2 * p) := Nat.mul_le_mul_left B hkp.le
      _ = p * (2 * B) := by ring
  have hmove : n / p * (q - p) ≤ n % p := by
    have h₁ := Nat.mul_le_mul_right (q - p) hb
    have h₂ := Nat.mul_le_mul_left (2 * B) (show 2 * (q - p) ≤ 2 * q - k by omega)
    rw [add_mul] at hclose
    rw [mul_left_comm] at h₂
    omega
  have hs : n / p * q ≤ n := by
    rw [Nat.mul_sub, Nat.sub_le_iff_le_add] at hmove
    exact hmove.trans (Nat.mod_add_div' n p).le
  have hd : n / p = n / q := by
    apply le_antisymm ((Nat.le_div_iff_mul_le hq.pos).2 hs)
    exact Nat.div_le_div_left hpq.le hp.pos
  have hlo : 2 ≤ n / p := (Nat.le_div_iff_mul_le hp.pos).2 (by omega)
  have hdiff := Nat.mul_le_mul_right (q - p) hlo
  rw [Nat.mul_sub (n / p)] at hdiff
  have h₁ := Nat.mod_add_div' n p
  have h₂ := Nat.mod_add_div' n q
  rw [← hd] at h₂
  have := Nat.mod_lt n hp.pos
  omega

/-- Project a phase within one sixth of an integer onto the real axis. -/
lemma cos_lower {z : ℝ} {d : ℕ} (hz : |z - d| ≤ 1 / 6) :
    1 / 2 ≤ Real.cos (z * (2 * Real.pi)) := by
  have hpi := Real.pi_pos
  have ha : |(z - d) * (2 * Real.pi)| ≤ Real.pi / 3 := by
    rw [abs_mul, abs_of_pos (show 0 < 2 * Real.pi by positivity)]
    calc |z - d| * (2 * Real.pi) ≤ 1 / 6 * (2 * Real.pi) :=
          mul_le_mul_of_nonneg_right hz (by positivity)
      _ = Real.pi / 3 := by ring
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith : Real.pi / 3 ≤ Real.pi) ha
  rw [Real.cos_pi_div_three, Real.cos_abs, sub_mul, Real.cos_sub_nat_mul_two_pi] at hc
  exact hc

/-- The rotation 2i/k compensates for shifting the frequency from n to x.
Both the error in n/p and the correction 2i/k - i/p lie in intervals of
length 1/6, with opposite signs. -/
lemma phase {n k i p : ℕ} (hi : i < k) (hin : i ≤ n)
    (hp : p.Prime) (hkp : k < 2 * p) (hband : 11 * p ≤ 6 * k)
    (hC : ∀ r : ℕ, r.Prime → r ∣ n.choose k → k < r) :
    1 / 2 ≤ Real.cos ((((n - i : ℕ) : ℝ) / p + 2 * (i : ℝ) / k) * (2 * Real.pi)) := by
  have hr := residue hp (by omega) hkp hC
  have hpos : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hk : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hrlo : 5 * (p : ℝ) ≤ 6 * (↑(n % p) : ℝ) := by
    exact_mod_cast (show 5 * p ≤ 6 * (n % p) by omega)
  have hrhi : (↑(n % p) : ℝ) ≤ p := by exact_mod_cast (Nat.mod_lt n hp.pos).le
  have hrem : 5 / 6 ≤ (↑(n % p) : ℝ) / p ∧ (↑(n % p) : ℝ) / p ≤ 1 := by
    rw [le_div_iff₀ hpos, div_le_iff₀ hpos]
    constructor <;> linarith
  have hi' : (i : ℝ) ≤ k := by exact_mod_cast hi.le
  have h₁ : (k : ℝ) ≤ 2 * p := by exact_mod_cast hkp.le
  have h₂ : 11 * (p : ℝ) ≤ 6 * k := by exact_mod_cast hband
  have hcorr : 0 ≤ 2 * (i : ℝ) / k - (i : ℝ) / p ∧
      2 * (i : ℝ) / k - (i : ℝ) / p ≤ 1 / 6 := by
    have hnon := mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (sub_nonneg.mpr h₁)
    have hle := mul_le_mul_of_nonneg_right hi' (sub_nonneg.mpr h₁)
    have hbound := mul_le_mul_of_nonneg_left h₂ hk.le
    constructor <;> field_simp <;> linarith
  have hn : (n : ℝ) = ↑(n % p) + ↑(n / p) * (p : ℝ) := by
    exact_mod_cast (Nat.mod_add_div' n p).symm
  apply cos_lower (d := n / p + 1)
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hin, hn, sub_div, add_div,
    mul_div_cancel_right₀ _ hpos.ne', abs_le]
  constructor <;> linarith

theorem main : H1 → H2 → OMA.R_Erdos1093_erdos_1093_parts_ii_R2.H2 := by
  intro h1 h2
  obtain ⟨A, L, hsum⟩ := h2
  obtain ⟨K, hpair⟩ := prime_pair h1 (A + 1)
  refine ⟨(K + L + 1) ^ 4, ?_⟩
  intro k n hn hd hC
  obtain ⟨i, j, hij, hjk, hx, hy⟩ :=
    OMA.R_Erdos1093_erdos_1093_parts_ii_R2.two_smooth_terms hd
  have hlog : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by simp; omega)
  by_cases hsmall : k < K + L
  · exact (Nat.pow_le_pow_left (by omega : k ≤ K + L + 1) 4).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  have hheight : k ^ 4 ≤ Nat.log 2 n ^ 5 := by
    by_contra! hlow
    obtain ⟨p, q, hp, hq, hkp, hsep, hclose⟩ := hpair k (by omega)
    have hlarge := large_ratio hn hp hq hkp hsep hclose hC
    rw [add_mul, one_mul] at hlarge
    have hxl : Nat.log 2 (n - i) ^ 5 < k ^ 4 :=
      lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.log_mono_right (Nat.sub_le n i)) 5) hlow
    let S := (Finset.range (k + 1)).filter (fun r : ℕ => r.Prime ∧ k < 2 * r ∧ 11 * r ≤ 6 * k)
    have hupper := hsum k (n - i) (n - j) (by omega) (by omega) hxl
      (by omega) (by omega) hx hy (2 * (i : ℝ) / k)
    apply (not_le_of_gt hupper)
    calc (S.card : ℝ) / 2 = ∑ _r ∈ S, (1 / 2 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ r ∈ S, Real.cos ((((n - i : ℕ) : ℝ) / r + 2 * (i : ℝ) / k) * (2 * Real.pi)) := by
            apply Finset.sum_le_sum
            intro r hr
            obtain ⟨hrp, hkr, hrk⟩ := (Finset.mem_filter.mp hr).2
            exact phase (by omega) (by omega) hrp hkr hrk hC
  exact hheight.trans (Nat.le_mul_of_pos_left _ (by positivity))

end OMA.R_Erdos1093_erdos_1093_parts_ii_R2_H2_R1
