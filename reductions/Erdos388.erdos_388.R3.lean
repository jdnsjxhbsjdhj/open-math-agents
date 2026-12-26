import FormalConjectures.ErdosProblems.«388»

-- Reduction Erdos388.erdos_388.R3 of Erdős Problem 388
-- Credit: @Ethant35

/-!
# A cubic size restriction for equal products of consecutive integers
Author: Ethan

Write m+1 through m+k and b+1 through b+l for the two blocks, with
k>l>3 and m+k≤b. Set d=b-m. The common product divided by k! divides
the LCM of the differences between the two blocks. Comparing this LCM
with a binomial coefficient gives k(b+1) ≪ d². The logarithmic gap between
the geometric means gives kd ≤ 2(b+1)(k-l)log(b+1).
A two-adic estimate gives k-l ≪ log(b+1), hence k³ ≪ (b+1)log⁴(b+1).

H1 concerns only lengths on the scale of the squared logarithm. Outside
this range the two starts are within a factor two. H2 asks for bounded
height there, with the extra bound k ≤ (b+1)^((1+ε)/3) for any one
positive ε and with the difference divisibility condition imposed. Neither
boundedness claim is proved here.
-/

namespace OMA.R_Erdos388_erdos_388_R3

open Finset Filter

lemma prod_block (m k : ℕ) :
    ∏ i ∈ Icc 1 k, (m+i) = k.factorial * (m+k).choose k := by
  rw [← Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_prod_range]
  have h : Icc 1 k = Ico 1 (k+1) := by ext; simp
  rw [h, prod_Ico_eq_prod_range, Nat.add_sub_cancel]
  simp [add_assoc]

/-- The common multiple of a consecutive block is a multiple of k times
the binomial coefficient. Compare the two overlapping shorter blocks. -/
lemma block_dvd {k : ℕ} (hk : 0 < k) (m L : ℕ)
    (hL : ∀ i ∈ Icc 1 k, m+i ∣ L) :
    (m+k).choose k * k ∣ L := by
  induction k, hk using Nat.le_induction generalizing m with
  | base => simpa using hL 1 (by simp)
  | succ k hk ih =>
    have ha := ih m (fun i hi => hL i (by simp at hi ⊢; omega))
    have hb := ih (m+1) (fun i hi => by
      rw [add_assoc, add_comm 1 i]
      exact hL (i+1) (by simp at hi ⊢; omega))
    let D := (m+(k+1)).choose (k+1) * (k+1)
    have h1 : D * k ∣ (m+k+1) * L := by
      have eq : D = (m+k+1) * (m+k).choose k := by
        unfold D
        rw [← add_assoc, Nat.add_one_mul_choose_eq]
      rw [eq, mul_assoc]
      exact Nat.mul_dvd_mul_left _ ha
    have h2 : D * k ∣ (m+1) * L := by
      have eq : D = (m+1) * (m+1+k).choose k := by
        unfold D
        rw [Nat.choose_succ_right_eq, show m+(k+1)-k = m+1 by omega,
          show m+(k+1) = m+1+k by omega, mul_comm]
      rw [eq, mul_assoc]
      exact Nat.mul_dvd_mul_left _ hb
    have hsub := Nat.dvd_sub h1 h2
    rw [← Nat.sub_mul, show m+k+1-(m+1) = k by omega, mul_comm k L] at hsub
    exact (Nat.mul_dvd_mul_iff_right hk).mp hsub

lemma power_in_block {m k p a : ℕ} (hk : 0 < k) (hp : p.Prime)
    (h : p^a ∣ (m+k).choose k) : ∃ i ∈ Icc 1 k, p^a ∣ m+i := by
  let S := Icc 1 k
  let f := fun i : ℕ => m+i
  have hs : S.Nonempty := ⟨1, mem_Icc.mpr ⟨le_rfl, hk⟩⟩
  have hf : ∀ i ∈ S, f i ≠ 0 := by
    intro i hi
    have := (mem_Icc.mp hi).1
    unfold f
    omega
  have hL : p^a ∣ S.lcm f := h.trans ((dvd_mul_right _ k).trans
    (block_dvd hk m _ (fun i hi => dvd_lcm (f := f) hi)))
  rw [hp.pow_dvd_iff_le_factorization (lcm_ne_zero_iff.mpr hf), Finset.factorization_lcm hf] at hL
  obtain ⟨i, hi, he⟩ := S.exists_mem_eq_sup hs (fun i => (f i).factorization p)
  refine ⟨i, hi, (hp.pow_dvd_iff_le_factorization (hf i hi)).mpr ?_⟩
  rw [← he]
  exact hL

lemma choose_divisibility {m k b l : ℕ} (hlk : l ≤ k)
    (he : ∏ i ∈ Icc 1 k, (m+i) = ∏ j ∈ Icc 1 l, (b+j)) :
    (m+k).choose k ∣ (b+l).choose l := by
  rw [prod_block, prod_block] at he
  apply (Nat.mul_dvd_mul_iff_left l.factorial_pos).mp
  rw [← he]
  exact Nat.mul_dvd_mul_right (Nat.factorial_dvd_factorial hlk) _

lemma difference_dvd {m k b l : ℕ} (hl : 0 < l) (hlk : l ≤ k) (hmb : m+k ≤ b)
    (he : ∏ i ∈ Icc 1 k, (m+i) = ∏ j ∈ Icc 1 l, (b+j)) :
    (m+k).choose k ∣ (Icc (b-m-k+1) (b-m+l-1)).lcm id := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd ..).mpr
  intro p a hp h
  obtain ⟨i, hi, hpi⟩ := power_in_block (hl.trans_le hlk) hp h
  obtain ⟨j, hj, hpj⟩ := power_in_block hl hp (h.trans (choose_divisibility hlk he))
  apply (Nat.dvd_sub hpj hpi).trans
  apply dvd_lcm (f := id) (b := b+j-(m+i))
  simp only [mem_Icc] at hi hj ⊢
  omega

lemma member_dvd {N r z : ℕ} (hr : 1 ≤ r) (hrN : r ≤ N)
    (hz : N - r < z) (hzN : z ≤ N) :
    z ∣ N.choose r * r * (r-1).lcmUpto := by
  let i := N-z
  have hi : i < r := by unfold i; omega
  have hi' : N-i = z := by unfold i; omega
  have h1 : r * (r-1).choose i = r.choose i * (r-i) := by
    have h := Nat.choose_mul_succ_eq (r-1) i
    rw [Nat.sub_add_cancel hr] at h
    rwa [mul_comm] at h
  have h2 : (N-i).choose (r-i) * (r-i) = z * (z-1).choose (r-i-1) := by
    have h := Nat.add_one_mul_choose_eq (z-1) (r-i-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ z),
      Nat.sub_add_cancel (by omega : 1 ≤ r-i)] at h
    rw [hi']
    exact h.symm
  refine dvd_trans (b := N.choose r * r * (r-1).choose i) ?_
    (Nat.mul_dvd_mul_left _ (Chebyshev.choose_dvd_lcmUpto (by omega)))
  rw [mul_assoc, h1, ← mul_assoc, Nat.choose_mul hi.le, mul_assoc, h2]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

lemma difference_size {m k b l : ℕ} (hl : 0 < l) (hlk : l ≤ k) (hmb : m+k ≤ b)
    (he : ∏ i ∈ Icc 1 k, (m+i) = ∏ j ∈ Icc 1 l, (b+j)) :
    (m+k).choose k ≤ (b-m+k).choose (2*k) * (2*k) * (2*k-1).lcmUpto := by
  apply Nat.le_of_dvd
  · exact Nat.mul_pos (Nat.mul_pos (Nat.choose_pos (by omega)) (by omega)) (Nat.lcmUpto_pos _)
  apply (difference_dvd hl hlk hmb he).trans
  apply Finset.lcm_dvd
  intro z hz
  rw [mem_Icc] at hz
  exact member_dvd (by omega) (by omega) (by unfold id; omega) (by unfold id; omega)

lemma lcm_exp (r : ℕ) :
    ((r-1).lcmUpto : ℝ) ≤ Real.exp (Real.log 4 + 4)^r := by
  have h := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg (α := ℝ) (r-1))
  rw [Chebyshev.psi_eq_log_lcmUpto] at h
  have hp : (0 : ℝ) < (r-1).lcmUpto := by exact_mod_cast Nat.lcmUpto_pos _
  rw [← Real.log_le_log_iff hp (by positivity), Real.log_pow, Real.log_exp]
  calc
    _ ≤ _ := h
    _ ≤ (Real.log 4 + 4) * (r : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le _ _))
        (add_nonneg (Real.log_nonneg (by norm_num)) (by norm_num))
    _ = _ := mul_comm _ _

lemma choose_exp (N r : ℕ) (hr : 0 < r) :
    (N.choose r : ℝ) ≤ (Real.exp 1 * (N : ℝ) / r)^r := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hf : (0 : ℝ) < r.factorial := by exact_mod_cast r.factorial_pos
  have he := Real.pow_div_factorial_le_exp (r : ℝ) hr'.le r
  rw [show Real.exp (r : ℝ) = Real.exp 1 ^ r by simp [← Real.exp_nat_mul]] at he
  refine (Nat.choose_le_pow_div (α := ℝ) r N).trans ?_
  rw [div_pow, mul_pow, div_le_div_iff₀ hf (by positivity)]
  have h := (div_le_iff₀ hf).mp he
  nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ (N : ℝ)^r by positivity)]

lemma choose_lower (m k : ℕ) :
    (((m : ℝ)+1) / k)^k ≤ ((m+k).choose k : ℝ) := by
  have h := Nat.pow_le_choose (α := ℝ) k (m+k)
  rw [show m+k+1-k = m+1 by omega, Nat.cast_add, Nat.cast_one] at h
  rw [div_pow]
  refine le_trans ?_ h
  exact div_le_div_of_nonneg_left (by positivity)
    (by exact_mod_cast Nat.factorial_pos _) (by exact_mod_cast Nat.factorial_le_pow _)

/-- The small-prime correction for an interval of length 2k costs only
a fixed exponential in k, regardless of the location of the interval. -/
lemma normalized_bound {m k b l : ℕ} (hl : 0 < l) (hlk : l ≤ k) (hmb : m+k ≤ b)
    (he : ∏ i ∈ Icc 1 k, (m+i) = ∏ j ∈ Icc 1 l, (b+j)) :
    ((m+k).choose k : ℝ) ≤
      (Real.exp (Real.log 4 + 6) * ((b:ℝ) - m) / k)^(2*k) := by
  have hk := hl.trans_le hlk
  have hr : 0 < 2*k := by omega
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hbm : (m : ℝ) + k ≤ b := by exact_mod_cast hmb
  have hsub : (m : ℝ) ≤ b := by linarith
  have h1 : ((b-m+k).choose (2*k) : ℝ) ≤
      (Real.exp 1 * ((b:ℝ)-m) / k)^(2*k) := by
    refine (choose_exp _ _ hr).trans (pow_le_pow_left₀ (by positivity) ?_ _)
    push_cast [Nat.cast_sub (show m ≤ b by omega)]
    rw [div_le_div_iff₀ (by positivity) hk']
    have hl' : (b:ℝ) - m + k ≤ 2 * ((b:ℝ) - m) := by linarith
    linarith only [mul_le_mul_of_nonneg_left hl' (show 0 ≤ Real.exp 1 * (k:ℝ) by positivity)]
  have h2 : (↑(2*k : ℕ) : ℝ) ≤ Real.exp 1 ^ (2*k) := by
    rw [← Real.exp_nat_mul, mul_one]
    exact le_trans (by linarith : (↑(2*k : ℕ) : ℝ) ≤ ↑(2*k : ℕ) + 1)
      (Real.add_one_le_exp _)
  have hd := difference_size hl hlk hmb he
  calc
    _ ≤ ((b-m+k).choose (2*k) : ℝ) * (↑(2*k : ℕ) : ℝ) * (↑(2*k-1).lcmUpto : ℝ) := by
      exact_mod_cast hd
    _ ≤ (Real.exp 1 * ((b:ℝ)-m) / k)^(2*k) * (Real.exp 1)^(2*k) *
        (Real.exp (Real.log 4 + 4))^(2*k) := by
      exact mul_le_mul (mul_le_mul h1 h2 (by positivity)
        (by exact le_trans (Nat.cast_nonneg _) h1)) (lcm_exp _) (by positivity)
        (mul_nonneg (le_trans (Nat.cast_nonneg _) h1) (by positivity))
    _ = _ := by
      rw [← mul_pow, ← mul_pow, show Real.log 4 + 6 = 1 + 1 + (Real.log 4 + 4) by ring,
        Real.exp_add (1 + 1) (Real.log 4 + 4), Real.exp_add 1 1]
      ring

lemma gap_lower {m k b l : ℕ} (hl : 0 < l) (hlk : l ≤ k) (hmb : m+k ≤ b)
    (he : ∏ i ∈ Icc 1 k, (m+i) = ∏ j ∈ Icc 1 l, (b+j)) :
    (k : ℝ) * ((b : ℝ) + 1) ≤
      (Real.exp (Real.log 4 + 6)^2 + 1) * ((b:ℝ)-m)^2 := by
  have hk := hl.trans_le hlk
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hbm : (m : ℝ) + k ≤ b := by exact_mod_cast hmb
  have h := (choose_lower m k).trans (normalized_bound hl hlk hmb he)
  rw [pow_mul] at h
  have hle := le_of_pow_le_pow_left₀ hk.ne' (by positivity) h
  field_simp at hle
  nlinarith only [hle, mul_le_mul_of_nonneg_right
    (show (k:ℝ) ≤ (b:ℝ)-m by linarith) (show 0 ≤ (b:ℝ)-m by linarith)]

lemma sum_indices (k : ℕ) : 2 * (∑ i ∈ range k, (i : ℝ)) + k = (k:ℝ)^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, Nat.cast_succ]
    linarith

lemma log_block (m k : ℕ) :
    Real.log (↑(∏ i ∈ Icc 1 k, (m+i) : ℕ) : ℝ) =
      ∑ i ∈ range k, Real.log ((m : ℝ)+1+i) := by
  rw [prod_block, ← Nat.ascFactorial_eq_factorial_mul_choose,
    Nat.ascFactorial_eq_prod_range, Nat.cast_prod, Real.log_prod (by intros; positivity)]
  push_cast
  rfl

lemma log_term {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    y - x ≤ y * (Real.log y - Real.log x) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  field_simp at h
  linarith

lemma gap_upper {m k b l : ℕ} (hmb : m+k ≤ b)
    (he : ∏ i ∈ Icc 1 k, (m+i) = ∏ j ∈ Icc 1 l, (b+j)) :
    (k : ℝ) * ((b:ℝ)-m) ≤
      2 * ((b:ℝ)+1) * ((k:ℝ)-l) * Real.log ((b:ℝ)+1) := by
  let y := (b : ℝ)+1
  have hy : 0 < y := by unfold y; positivity
  have hbm : (m : ℝ) + k ≤ b := by exact_mod_cast hmb
  have hh : (∑ i ∈ range k, Real.log ((m:ℝ)+1+i)) =
      ∑ i ∈ range l, Real.log (y+i) := by
    unfold y
    rw [← log_block, he, log_block]
  have hr : (l : ℝ) * Real.log y ≤ ∑ i ∈ range l, Real.log (y+i) := by
    simpa only [sum_const, card_range, nsmul_eq_mul] using
      sum_le_sum (s := range l) (f := fun _ => Real.log y) (g := fun i : ℕ => Real.log (y+i))
        (fun i _ => Real.log_le_log hy (le_add_of_nonneg_right (by positivity)))
  have hleft := sum_le_sum (s := range k)
    (fun i _ => log_term (show 0 < (m:ℝ)+1+i by positivity) hy)
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sum_add_distrib, sum_const,
    card_range, nsmul_eq_mul, ← mul_sum, sum_sub_distrib, sum_const, card_range,
    nsmul_eq_mul, hh] at hleft
  have hm' := mul_le_mul_of_nonneg_left hr hy.le
  unfold y at hleft hm'
  linarith only [hm', hleft, sum_indices k, Nat.cast_nonneg (α := ℝ) k,
    mul_le_mul_of_nonneg_left hbm (Nat.cast_nonneg (α := ℝ) k)]

/-- Eliminate the offset between the two blocks. The exponent on k is
three even though the two products can have very different lengths. -/
lemma cubic_gap {m k b l : ℕ} (hl : 0 < l) (hlk : l ≤ k) (hmb : m+k ≤ b)
    (he : ∏ i ∈ Icc 1 k, (m+i) = ∏ j ∈ Icc 1 l, (b+j)) :
    (k : ℝ)^3 ≤ 4 * (Real.exp (Real.log 4 + 6)^2 + 1) *
      ((b:ℝ)+1) * ((k:ℝ)-l)^2 * Real.log ((b:ℝ)+1)^2 := by
  let C := Real.exp (Real.log 4 + 6)^2 + 1
  have hC : 0 ≤ C := by unfold C; positivity
  have hd : 0 ≤ (b:ℝ)-m := sub_nonneg.mpr (by exact_mod_cast (show m ≤ b by omega))
  have h1 := gap_lower hl hlk hmb he
  have h2 := gap_upper hmb he
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < b+1 by positivity)
  calc
    ((b:ℝ)+1) * (k:ℝ)^3 = (k:ℝ)^2 * (k * ((b:ℝ)+1)) := by ring
    _ ≤ (k:ℝ)^2 * (C * ((b:ℝ)-m)^2) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = C * ((k:ℝ)*((b:ℝ)-m))^2 := by ring
    _ ≤ C * (2 * ((b:ℝ)+1) * ((k:ℝ)-l) * Real.log ((b:ℝ)+1))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 _) hC
    _ = _ := by unfold C; ring

lemma factorial_dvd_choose {m k b l : ℕ} (hlk : l ≤ k)
    (he : ∏ i ∈ Icc 1 k, (m+i) = ∏ j ∈ Icc 1 l, (b+j)) :
    (k-l).factorial ∣ (b+l).choose l := by
  rw [prod_block, prod_block] at he
  apply (Nat.mul_dvd_mul_iff_left l.factorial_pos).mp
  rw [← he]
  refine dvd_mul_of_dvd_left ?_ _
  rw [← Nat.choose_mul_factorial_mul_factorial hlk, mul_assoc]
  exact dvd_mul_left _ _

lemma two_power_factorial (r : ℕ) : 2^(r/2) ∣ r.factorial := by
  rw [Nat.prime_two.pow_dvd_iff_le_factorization r.factorial_ne_zero,
    Nat.factorization_factorial Nat.prime_two (show Nat.log 2 r < Nat.log 2 r + 2 by omega)]
  have h := Finset.single_le_sum (s := Ico 1 (Nat.log 2 r + 2)) (f := fun i => r / 2^i)
    (fun _ _ => Nat.zero_le _) (show 1 ∈ Ico 1 (Nat.log 2 r + 2) from
      mem_Ico.mpr ⟨le_rfl, by omega⟩)
  simpa only [pow_one] using h

lemma length_gap {m k b l : ℕ} (hl : 0 < l) (hlk : l ≤ k) (hmb : m+k ≤ b)
    (he : ∏ i ∈ Icc 1 k, (m+i) = ∏ j ∈ Icc 1 l, (b+j)) :
    (k:ℝ) - l ≤ (5 / Real.log 2) * Real.log ((b:ℝ)+1) := by
  have hdiv := (two_power_factorial _).trans (factorial_dvd_choose hlk he)
  have hfac := (Nat.prime_two.pow_dvd_iff_le_factorization
    (Nat.choose_ne_zero (by omega : l ≤ b+l))).mp hdiv
  have hpow : 2^((k-l)/2) ≤ b+l :=
    (Nat.pow_le_pow_right (by decide) hfac).trans (Nat.pow_factorization_choose_le (by omega))
  have hb : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hz : (l:ℝ) ≤ b := by exact_mod_cast (show l ≤ b by omega)
  have h2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hpy : (2:ℝ)^((k-l)/2) ≤ ((b:ℝ)+1)^2 := by
    have h : (2:ℝ)^((k-l)/2) ≤ (b:ℝ)+l := by exact_mod_cast hpow
    nlinarith
  have hp := Real.log_le_log (by positivity) hpy
  rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat] at hp
  have hgap : (k:ℝ) ≤ l + 2 * (↑((k-l)/2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show k ≤ l + 2 * ((k-l)/2) + 1 by omega)
  have h2b := Real.log_le_log (by norm_num : (0:ℝ) < 2)
    (show (2:ℝ) ≤ b+1 by linarith)
  rw [div_mul_eq_mul_div, le_div_iff₀ h2]
  linarith only [hp, mul_le_mul_of_nonneg_right hgap h2.le, h2b]

theorem cubic_height {m k b l : ℕ} (hl : 0 < l) (hlk : l ≤ k) (hmb : m+k ≤ b)
    (he : ∏ i ∈ Icc 1 k, (m+i) = ∏ j ∈ Icc 1 l, (b+j)) :
    (k:ℝ)^3 ≤ 4 * (Real.exp (Real.log 4 + 6)^2 + 1) * (5 / Real.log 2)^2 *
      ((b:ℝ) + 1) * Real.log ((b:ℝ) + 1)^4 := by
  have hnon : 0 ≤ (k:ℝ)-l := sub_nonneg.mpr (Nat.cast_le.mpr hlk)
  refine (cubic_gap hl hlk hmb he).trans ?_
  calc
    _ ≤ 4 * (Real.exp (Real.log 4 + 6)^2 + 1) * ((b:ℝ)+1) *
        ((5 / Real.log 2) * Real.log ((b:ℝ)+1))^2 * Real.log ((b:ℝ)+1)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hnon (length_gap hl hlk hmb he) _) (by positivity)) (by positivity)
    _ = _ := by ring

/-- The lower block has more terms than the upper block. -/
lemma more_terms {m k b l : ℕ} (hk : 0 < k) (hmb : m+k ≤ b)
    (he : ∏ i ∈ Icc 1 k, (m+i) = ∏ j ∈ Icc 1 l, (b+j)) : l < k := by
  by_contra! hkl
  apply (ne_of_lt _) he
  calc
    ∏ i ∈ Icc 1 k, (m+i) < ∏ i ∈ Icc 1 k, (b+i) :=
      prod_lt_prod_of_nonempty (fun i hi => by simp at hi; omega)
        (fun i _ => by omega) ⟨1, mem_Icc.mpr ⟨le_rfl, hk⟩⟩
    _ ≤ ∏ i ∈ Icc 1 l, (b+i) :=
      prod_le_prod_of_subset_of_one_le' (Icc_subset_Icc_right hkl)
        (fun i hi _ => by simp at hi; omega)

/-- A large relative gap forces lengths on the scale of log². -/
theorem far_length {m k b l : ℕ} (hl : 0 < l) (hlk : l ≤ k) (hmb : m+k ≤ b)
    (he : ∏ i ∈ Icc 1 k, (m+i) = ∏ j ∈ Icc 1 l, (b+j))
    (hfar : 2*(m+1) ≤ b+1) :
    (k:ℝ) ≤ 20 / Real.log 2 * Real.log ((b:ℝ)+1)^2 := by
  have h : 2*((m:ℝ)+1) ≤ (b:ℝ)+1 := by exact_mod_cast hfar
  have hy : (0:ℝ) < b+1 := by positivity
  have hlog : 0 ≤ Real.log ((b:ℝ)+1) := Real.log_nonneg (by simp)
  apply le_of_mul_le_mul_left _ hy
  calc
    ((b:ℝ)+1) * k ≤ 2 * (k * ((b:ℝ)-m)) := by
      linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) k),
        Nat.cast_nonneg (α := ℝ) k]
    _ ≤ 2 * (2 * ((b:ℝ)+1) * ((k:ℝ)-l) * Real.log ((b:ℝ)+1)) :=
      mul_le_mul_of_nonneg_left (gap_upper hmb he) (by norm_num)
    _ ≤ 2 * (2 * ((b:ℝ)+1) * (5 / Real.log 2 * Real.log ((b:ℝ)+1)) *
        Real.log ((b:ℝ)+1)) := by
      gcongr
      exact length_gap hl hlk hmb he
    _ = _ := by ring

lemma absorb_log {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
    ∃ N : ℕ, ∀ y : ℝ, N ≤ y → 0 < y → C * y * Real.log y ^ 4 ≤ y ^ (1+ε) := by
  have h := ((isLittleO_log_rpow_rpow_atTop (4 : ℝ) hε).const_mul_left C).bound
    (show (0:ℝ) < 1 by norm_num)
  obtain ⟨a, ha⟩ := eventually_atTop.mp h
  obtain ⟨N, hN⟩ := exists_nat_gt a
  refine ⟨N, fun y hy hy0 => ?_⟩
  have ht := ha y (hN.le.trans hy)
  rw [Real.rpow_add hy0, Real.rpow_one, mul_comm C y, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hy0.le
  simp only [Real.norm_eq_abs, one_mul, abs_of_pos (Real.rpow_pos_of_pos hy0 ε)] at ht
  rw [show (4 : ℝ) = ↑(4:ℕ) by norm_num, Real.rpow_natCast] at ht
  exact (le_abs_self _).trans ht

/-- The short-length problem. Here k can grow up to a fixed multiple
of the squared logarithm of the larger starting point. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ m k b l : ℕ, 3 < l → l < k → m+k ≤ b →
    (k:ℝ) ≤ 20 / Real.log 2 * Real.log ((b:ℝ)+1)^2 →
    ∏ i ∈ Icc 1 k, (m+i) = ∏ j ∈ Icc 1 l, (b+j) → b ≤ B

/-- The remaining short relative gap problem. It suffices to treat any
one positive ε, however small, in the upper bound for k³. -/
def H2 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ B : ℕ, ∀ m k b l : ℕ, 3 < l → l < k → m+k ≤ b →
    b+1 < 2*(m+1) →
    20 / Real.log 2 * Real.log ((b:ℝ)+1)^2 < (k:ℝ) →
    (k:ℝ)^3 ≤ ((b:ℝ)+1) ^ (1+ε) →
    (m+k).choose k ∣ (Icc (b-m-k+1) (b-m+l-1)).lcm id →
    ∏ i ∈ Icc 1 k, (m+i) = ∏ j ∈ Icc 1 l, (b+j) → b ≤ B

theorem main : H1 → H2 → type_of% @Erdos388.erdos_388 := by
  rintro ⟨A, hA⟩ ⟨ε, hε, B, hB⟩
  obtain ⟨N, hN⟩ := absorb_log hε (4 * (Real.exp (Real.log 4 + 6)^2 + 1) *
    (5 / Real.log 2)^2)
  let M := max A (max B N)
  apply (Set.finite_Iic (M,M,M,M)).subset
  rintro ⟨m,k,b,l⟩ ⟨hk,hl,hmb,he⟩
  have hlk := more_terms (by omega : 0 < k) hmb he
  have hl0 : 0 < l := by omega
  have hb : b ≤ M := by
    by_cases hshort : (k:ℝ) ≤ 20 / Real.log 2 * Real.log ((b:ℝ)+1)^2
    · exact le_trans (hA m k b l hl hlk hmb hshort he) (le_max_left _ _)
    by_cases hsmall : b ≤ N
    · exact hsmall.trans ((le_max_right B N).trans (le_max_right _ _))
    have hnear : b+1 < 2*(m+1) :=
      lt_of_not_ge (fun h => hshort (far_length hl0 hlk.le hmb he h))
    have hheight := (cubic_height hl0 hlk.le hmb he).trans
      (hN ((b:ℝ)+1) (by exact_mod_cast (show N ≤ b+1 by omega)) (by positivity))
    exact (hB m k b l hl hlk hmb hnear (lt_of_not_ge hshort) hheight
      (difference_dvd hl0 hlk.le hmb he) he).trans
        ((le_max_left B N).trans (le_max_right _ _))
  exact ⟨show m ≤ M by omega, show k ≤ M by omega, hb, show l ≤ M by omega⟩

end OMA.R_Erdos388_erdos_388_R3

