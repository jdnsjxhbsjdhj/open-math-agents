import OMAReductions.R_OeisA228828_conjecture_R1_H2_R2
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds

-- Reduction OeisA228828.conjecture.R1.H2.R2.H1.R1 of step OeisA228828.conjecture.R1.H2.R2.H1
-- Credit: @Handfulhappiness
-- Source: https://oeis.org/A228828

/-!
Square intervals and Vaughan's identity for the sampled Mangoldt sum.

Write J = k^6. Each n in [J,8J) contributes the sample n² + π(n) from
the cell (n²,(n+1)²]. Compare each Vaughan term at that sample with its
mean over all 2n+1 integers in the cell. H1 concerns short divisors and
H2 concerns proper factor pairs with both coordinates above k².

The cell means for Λ sum to at least 5J/2 by Chebyshev estimates at
the two outer endpoints alone. Each of the two one-sided discrepancies
may cost J. The resulting J/2 is enough at the original scale X = 2k².
Both discrepancy estimates remain open.
-/

namespace OMA.R_OeisA228828_conjecture_R1_H2_R2_H1_R1

open Finset ArithmeticFunction
open scoped ArithmeticFunction

private lemma cell_total (w : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    (∑ n ∈ Ico a b, ∑ m ∈ Ioc (n^2) ((n+1)^2), w m) =
      ∑ m ∈ Ioc (a^2) (b^2), w m := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_Ico_succ_top hn, ih]
    exact sum_Ioc_consecutive _ (Nat.pow_le_pow_left hn 2)
      (Nat.pow_le_pow_left (Nat.le_succ n) 2)

private lemma chebyshev_gap (J : ℕ) (hJ : 145 ≤ J) :
    40 * (J:ℝ)^2 ≤ ∑ m ∈ Ioc (J^2) ((8*J)^2), Λ m := by
  have ht : (145:ℝ) ≤ J := by exact_mod_cast hJ
  have hj : (0:ℝ) < J := by positivity
  have h1 := Chebyshev.psi_ge ((8*J)^2)
  have hx : (1:ℝ) ≤ (J:ℝ)^2 := by nlinarith
  have h2 := Chebyshev.psi_le hx
  rw [Real.sqrt_sq hj.le,Real.log_pow,← Nat.cast_pow] at h2
  rw [Chebyshev.psi, Nat.floor_natCast] at h1 h2
  rw [← sum_Ioc_consecutive (fun m => Λ m) (Nat.zero_le (J^2))
    (Nat.pow_le_pow_left (show J ≤ 8*J by omega) 2)] at h1
  have h3 : (69:ℝ)/100 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have h4 : Real.log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
    linarith only [Real.log_two_lt_d9]
  have h5 : Real.log ((8*(J:ℝ))^2 + 1) ≤ (J:ℝ)^2 := by
    have hle : (8*(J:ℝ))^2+1 ≤ (9*(J:ℝ))^2 := by nlinarith
    have h := Real.log_le_log (by positivity : (0:ℝ) < (8*(J:ℝ))^2+1) hle
    rw [Real.log_pow] at h
    norm_num at h
    nlinarith only [h,ht,Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < 9*J)]
  have h6 : 4 * Real.log J ≤ (J:ℝ) := by
    have h := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < (J:ℝ)/8)
    rw [Real.log_div hj.ne' (by norm_num)] at h
    linarith only [h,ht,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8)]
  push_cast at h1 h2
  linarith only [h1,h2,h5,sq_nonneg (J:ℝ),mul_le_mul_of_nonneg_right h3 (sq_nonneg (J:ℝ)),
    mul_le_mul_of_nonneg_right h4 (sq_nonneg (J:ℝ)), mul_le_mul_of_nonneg_right h6 hj.le]

/-- Average within each cell, then sum over all cells. -/
private lemma dense_lower (J : ℕ) (hJ : 145 ≤ J) :
    5*(J:ℝ)/2 ≤ ∑ n ∈ Ico J (8*J),
      (∑ m ∈ Ioc (n^2) ((n+1)^2), Λ m) / (2*(n:ℝ)+1) := by
  have ht := chebyshev_gap J hJ
  rw [← cell_total (fun m => Λ m) J (8*J) (by omega)] at ht
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 16*(J:ℝ))
  rw [mul_sum,show 16*(J:ℝ)*(5*(J:ℝ)/2) = 40*(J:ℝ)^2 by ring]
  apply le_trans ht
  apply sum_le_sum
  intro n hn
  have hu := (mem_Ico.mp hn).2
  have hlen : 2*(n:ℝ)+1 ≤ 16*J := by exact_mod_cast (show 2*n+1 ≤ 16*J by omega)
  let S := ∑ m ∈ Ioc (n^2) ((n+1)^2), Λ m
  have hs : 0 ≤ S := sum_nonneg fun _ _ => vonMangoldt_nonneg
  have hpos : (0:ℝ) < 2*(n:ℝ)+1 := by positivity
  calc
    S = (2*(n:ℝ)+1) * (S / (2*(n:ℝ)+1)) := (mul_div_cancel₀ S hpos.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hlen (div_nonneg hs hpos.le)

/-- Vaughan's identity, written with a proper factor pair in the bilinear term. -/
private lemma split_weights (U : ℕ) :
  let f : ArithmeticFunction ℝ :=
    ⟨fun d => if d ≤ U then (moebius d : ℝ) else 0, by simp⟩
  let g : ArithmeticFunction ℝ :=
    ⟨fun d => if d ≤ U then Λ d else 0, by simp⟩
  let I : ℕ → ℝ := fun m => (f * ArithmeticFunction.log - f * g * zeta) m
  let β : ℕ → ℝ := fun d => ∑ r ∈ d.divisors with U < r, (moebius r : ℝ)
  let II : ℕ → ℝ := fun m =>
    ∑ a ∈ m.divisorsAntidiagonal with U < a.1 ∧ U < a.2, β a.1 * Λ a.2
  ∀ m : ℕ, U < m → Λ m = I m + II m := by
  intro f g I β II m hm
  let b : ArithmeticFunction ℝ := ((moebius : ArithmeticFunction ℝ) - f) * zeta
  have hf (n : ℕ) : f n = if n ≤ U then (moebius n : ℝ) else 0 := rfl
  have hg (n : ℕ) : g n = if n ≤ U then Λ n else 0 := rfl
  have hb (d : ℕ) : b d = β d := by
    unfold b β
    rw [coe_mul_zeta_apply, sum_filter]
    apply sum_congr rfl
    intro r _
    by_cases hr : U < r
    · simp [hr,hf,hr.not_ge,sub_eq_add_neg]
    · simp [hr,hf,le_of_not_gt hr,sub_eq_add_neg]
  have hb0 (d : ℕ) (hd : d ≤ U) : b d = 0 := by
    rw [hb]
    unfold β
    apply sum_eq_zero
    intro r hr
    obtain ⟨hr,hgt⟩ := mem_filter.mp hr
    exact False.elim (hgt.not_ge ((Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hr).2)
      (Nat.mem_divisors.mp hr).1).trans hd))
  have hv : Λ = g + (f * ArithmeticFunction.log - f * g * zeta) + b * (Λ - g) := by
    unfold b
    rw [sub_mul,coe_moebius_mul_coe_zeta,← vonMangoldt_mul_zeta]
    ring
  have h := congrArg (fun w : ArithmeticFunction ℝ => w m) hv
  change Λ m = g m + I m + (b * (Λ - g)) m at h
  rw [hg,if_neg hm.not_ge,zero_add] at h
  rw [h]
  congr 1
  unfold II
  rw [ArithmeticFunction.mul_apply,sum_filter]
  apply sum_congr rfl
  rintro ⟨d,e⟩ _
  by_cases hd : U < d
  · by_cases he : U < e
    · simp [hd,he,hb,hg,he.not_ge,sub_eq_add_neg]
    · simp [hd,he,hg,le_of_not_gt he,sub_eq_add_neg]
  · simp [hd,hb0 d (le_of_not_gt hd)]

private lemma pi_le (n : ℕ) : Nat.primeCounting n ≤ n := by
  have step (m d : ℕ) : Nat.primeCounting (m+d) ≤ Nat.primeCounting m + d := by
    change Nat.count Nat.Prime (m+d+1) ≤ Nat.count Nat.Prime (m+1) + d
    rw [show m+d+1 = m+1+d by omega, Nat.count_add]
    exact Nat.add_le_add_left (Nat.count_le _) _
  simpa using step 0 n

private lemma cheap_threshold (k : ℕ) (hk : 144 < k) :
    (Nat.primeCounting ((2*k^2)^2) : ℝ) * Real.log (↑(((2*k^2)^2)^3 : ℕ) : ℝ)
      < (k : ℝ)^6/2 := by
  have hk' : (144 : ℝ) < k := by exact_mod_cast hk
  have hl : Real.log (↑(((2*k^2)^2)^3 : ℕ) : ℝ) ≤ 18 * (k : ℝ) := by
    push_cast
    rw [Real.log_pow, Real.log_pow, Real.log_mul (by norm_num) (by positivity),
      Real.log_pow]
    norm_num
    linarith only [hk', Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
      Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < k)]
  have hp : (Nat.primeCounting ((2*k^2)^2) : ℝ) ≤ (2*(k:ℝ)^2)^2 := by
    exact_mod_cast pi_le ((2*k^2)^2)
  calc
    _ ≤ ((2*(k:ℝ)^2)^2) * (18*k) :=
      mul_le_mul hp hl (Real.log_nonneg (by exact_mod_cast
        (show 1 ≤ ((2*k^2)^2)^3 by exact Nat.succ_le_of_lt (by positivity)))) (by positivity)
    _ < _ := by linarith only [mul_lt_mul_of_pos_right hk' (by positivity : (0:ℝ) < (k:ℝ)^5)]

private lemma compare_sums (k : ℕ) (hk : 144 < k) (I II : ℕ → ℝ)
    (hs : ∀ m : ℕ, k^2 < m → Λ m = I m + II m)
    (hi : -(k:ℝ)^6 ≤ ∑ n ∈ Ico (k^6) (8*k^6),
      (I (n^2 + Nat.primeCounting n) -
        (∑ m ∈ Ioc (n^2) ((n+1)^2), I m) / (2*(n:ℝ)+1)))
    (hii : -(k:ℝ)^6 ≤ ∑ n ∈ Ico (k^6) (8*k^6),
      (II (n^2 + Nat.primeCounting n) -
        (∑ m ∈ Ioc (n^2) ((n+1)^2), II m) / (2*(n:ℝ)+1))) :
    (k:ℝ)^6/2 ≤ ∑ n ∈ Ico (2*k^2) ((2*k^2)^3), Λ (n^2 + Nat.primeCounting n) := by
  have hle : k ≤ k^6 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 1 ≤ k by omega)
      (show 1 ≤ 6 by decide)
  have hbound : 2*k^2 ≤ k^6 := by
    have h4 : 2 ≤ k^4 := le_trans (by decide : 2 ≤ 2^4)
      (Nat.pow_le_pow_left (by omega) 4)
    rw [show k^6 = k^4*k^2 by ring]
    exact Nat.mul_le_mul_right _ h4
  have sub : Ico (k^6) (8*k^6) ⊆ Ico (2*k^2) ((2*k^2)^3) := by
    rw [show (2*k^2)^3 = 8*k^6 by ring]
    intro n hn
    obtain ⟨hl,hu⟩ := mem_Ico.mp hn
    exact mem_Ico.mpr (by omega)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (f := fun n => Λ (n^2 + Nat.primeCounting n)) sub (fun _ _ _ => vonMangoldt_nonneg))
  have hd := dense_lower (k^6) (by omega)
  rw [Nat.cast_pow] at hd
  have sumineq := add_le_add hi hii
  rw [← sum_add_distrib] at sumineq
  have he :
      (∑ n ∈ Ico (k^6) (8*k^6),
        ((I (n^2 + Nat.primeCounting n) -
          (∑ m ∈ Ioc (n^2) ((n+1)^2), I m) / (2*(n:ℝ)+1)) +
        (II (n^2 + Nat.primeCounting n) -
          (∑ m ∈ Ioc (n^2) ((n+1)^2), II m) / (2*(n:ℝ)+1)))) =
      (∑ n ∈ Ico (k^6) (8*k^6), Λ (n^2 + Nat.primeCounting n)) -
        ∑ n ∈ Ico (k^6) (8*k^6),
          (∑ m ∈ Ioc (n^2) ((n+1)^2), Λ m) / (2*(n:ℝ)+1) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl ?_
    intro n hn
    have hnl := (mem_Ico.mp hn).1
    have hn' : k^2 < n^2 := by nlinarith
    have hm : (∑ m ∈ Ioc (n^2) ((n+1)^2), Λ m) =
        (∑ m ∈ Ioc (n^2) ((n+1)^2), I m) + ∑ m ∈ Ioc (n^2) ((n+1)^2), II m := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun m h => hs m (hn'.trans (mem_Ioc.mp h).1)
    rw [hm,hs _ (by omega : k^2 < n^2 + Nat.primeCounting n),add_div]
    ring
  rw [he] at sumineq
  linarith only [hd,sumineq]

/-- The short-divisor sum at the sampled points, compared with its average
in the very same square intervals. This estimate is open. -/
def H1 : Prop := ∀ B : ℕ, ∃ k : ℕ, B < k ∧
  let U := k^2
  let f : ArithmeticFunction ℝ :=
    ⟨fun d => if d ≤ U then (moebius d : ℝ) else 0, by simp⟩
  let g : ArithmeticFunction ℝ :=
    ⟨fun d => if d ≤ U then Λ d else 0, by simp⟩
  let I : ℕ → ℝ := fun m => (f * ArithmeticFunction.log - f * g * zeta) m
  (-(k:ℝ)^6) ≤ ∑ n ∈ Ico (k^6) (8*k^6),
    (I (n^2 + Nat.primeCounting n) -
      (∑ m ∈ Ioc (n^2) ((n+1)^2), I m) / (2*(n:ℝ)+1))

/-- The analogous lower bound for proper factor pairs, eventually.
Both coordinates exceed k². This estimate is open. -/
def H2 : Prop := ∃ B : ℕ, ∀ k : ℕ, B < k →
  let U := k^2
  let β : ℕ → ℝ := fun d => ∑ r ∈ d.divisors with U < r, (moebius r : ℝ)
  let II : ℕ → ℝ := fun m =>
    ∑ a ∈ m.divisorsAntidiagonal with U < a.1 ∧ U < a.2, β a.1 * Λ a.2
  (-(k:ℝ)^6) ≤ ∑ n ∈ Ico (k^6) (8*k^6),
    (II (n^2 + Nat.primeCounting n) -
      (∑ m ∈ Ioc (n^2) ((n+1)^2), II m) / (2*(n:ℝ)+1))

theorem main : H1 → H2 → OMA.R_OeisA228828_conjecture_R1_H2_R2.H1 := by
  intro hi hii
  obtain ⟨C,hC⟩ := hii
  intro B
  obtain ⟨k,hk,hi'⟩ := hi (B+C+144)
  have hkl : 144 < k := by omega
  refine ⟨2*k^2,by nlinarith,?_⟩
  apply (cheap_threshold k hkl).trans_le
  let U := k^2
  let f : ArithmeticFunction ℝ :=
    ⟨fun d => if d ≤ U then (moebius d : ℝ) else 0, by simp⟩
  let g : ArithmeticFunction ℝ :=
    ⟨fun d => if d ≤ U then Λ d else 0, by simp⟩
  let I : ℕ → ℝ := fun m => (f * ArithmeticFunction.log - f * g * zeta) m
  let β : ℕ → ℝ := fun d => ∑ r ∈ d.divisors with U < r, (moebius r : ℝ)
  let II : ℕ → ℝ := fun m =>
    ∑ a ∈ m.divisorsAntidiagonal with U < a.1 ∧ U < a.2, β a.1 * Λ a.2
  exact compare_sums k hkl I II (split_weights U) hi' (hC k (by omega))

end OMA.R_OeisA228828_conjecture_R1_H2_R2_H1_R1
