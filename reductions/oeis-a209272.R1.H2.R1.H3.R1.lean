import OMAReductions.R_oeis_a209272_R1_H2_R1
import Mathlib

/-!
# From empty extension intervals to the second log moment

Credit: @Zihanbubu. B. Cloitre, https://oeis.org/A209272.
The extension predicate is from Sudharsan Rajendiran's formalization.
At each scale test all simultaneous squarefree extensions up to 4^j.
A uniform inverse-length bound on the number of empty intervals
suffices. The test never needs to locate the least extension or to
postulate that every state has one. The sieve estimate remains open.
-/

namespace OMA.R_oeis_a209272_R1_H2_R1_H3_R1
open Finset Filter OMA.S_oeis_a209272
open scoped Classical Topology

def H1 : Prop :=
  ∀ (f : ℕ → ℕ) (n : ℕ) (D : ℝ), 0 ≤ D →
    (∀ j : ℕ, (4:ℝ)^j * (((Icc 1 n).filter fun i => 4^j < f i).card : ℝ) ≤ D) →
    (∑ i ∈ Icc 1 n, (Real.log (f i : ℝ))^2) ≤ 4 * (Real.log 4)^2 * D

def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ j : ℕ,
    (4:ℝ)^j * (((Icc 1 n).filter fun i =>
      2 ≤ i ∧ ∀ k ∈ Icc 1 (4^j : ℕ),
        let s := st (i-2)
        ¬ (Squarefree (k * s.1 + s.2.1) ∧
           Squarefree (k * s.2.2.1 + s.2.2.2))).card : ℝ) ≤ C*n

set_option maxHeartbeats 1500000 in
theorem layers : H1 := by
  intro f n D hd h
  let W (k : ℕ) := 2*(k:ℝ)+1
  have ws (k : ℕ) : ∑ j ∈ range k, W j = (k:ℝ)^2 := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,ih,Nat.cast_succ]; unfold W; ring
  have point (m x : ℕ) (hm : x ≤ 4^m) :
      (Real.log (x:ℝ))^2 ≤ (Real.log 4)^2 *
        ∑ j ∈ range m, if 4^j < x then W j else 0 := by
    induction m with
    | zero =>
      simp only [pow_zero] at hm
      interval_cases x <;> simp
    | succ m ih =>
      by_cases le : x ≤ 4^m
      · rw [sum_range_succ,if_neg (not_lt.mpr le),add_zero]
        exact ih le
      have xp : (1:ℝ) ≤ x := by
        exact_mod_cast (show 1 ≤ x by omega)
      have logle : Real.log x ≤ ((m+1:ℕ):ℝ) * Real.log 4 := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by linarith) (by exact_mod_cast hm)
      have all : ∑ j ∈ range (m+1), (if 4^j < x then W j else 0) = ((m+1:ℕ):ℝ)^2 := by
        rw [← ws]
        exact sum_congr rfl fun j hj => if_pos (lt_of_le_of_lt
          (Nat.pow_le_pow_right (by decide : 0 < 4) (Nat.le_of_lt_succ (mem_range.mp hj)))
          (lt_of_not_ge le))
      rw [all,mul_comm,← mul_pow]
      exact pow_le_pow_left₀ (Real.log_nonneg xp) logle _
  let V (j : ℕ) := (4*(j:ℝ)+4)/(4:ℝ)^j
  have weight (j : ℕ) : W j / (4:ℝ)^j ≤ V j - V (j+1) := by
    unfold V W
    rw [Nat.cast_succ,pow_succ]
    field_simp
    linarith [Nat.cast_nonneg (α:=ℝ) j]
  have level (j : ℕ) :
      (∑ i ∈ Icc 1 n, if 4^j < f i then W j else 0) ≤ (V j - V (j+1))*D := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    calc
      _ = W j / (4:ℝ)^j * ((4:ℝ)^j *
          (((Icc 1 n).filter fun i => 4^j < f i).card : ℝ)) := by field_simp
      _ ≤ _ := mul_le_mul (weight j) (h j) (by positivity)
        (le_trans (by unfold W; positivity) (weight j))
  let M := ∑ i ∈ Icc 1 n, f i
  have big : M ≤ 4^M := by
    have v (k : ℕ) : k+1 ≤ 4^k := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ]; omega
    exact le_trans (Nat.le_succ _) (v M)
  refine (sum_le_sum (s := Icc 1 n) (fun i hi => point M (f i)
    ((single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) hi).trans big))).trans ?_
  rw [← mul_sum,sum_comm]
  calc
    _ ≤ (Real.log 4)^2 * ∑ j ∈ range M, (V j - V (j+1))*D :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => level j) (sq_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul,sum_range_sub']
      have a : V 0 = 4 := by norm_num [V]
      rw [a]
      have vp : 0 ≤ V M := by unfold V; positivity
      linarith only [mul_nonneg (sq_nonneg (Real.log 4)) (mul_nonneg vp hd)]

theorem main : H1 → H2 → OMA.R_oeis_a209272_R1_H2_R1.H3 := by
  rintro transfer ⟨C,hC,h⟩
  refine ⟨4 * (Real.log 4)^2 * C, by
    have := Real.log_pos (by norm_num : (1:ℝ) < 4)
    positivity, ?_⟩
  filter_upwards [h] with n hn
  rw [mul_assoc (4 * (Real.log 4)^2)]
  apply transfer a n (C*n) (by positivity)
  intro j
  refine le_trans ?_ (hn j)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  obtain ⟨hi,lt⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hi,?_⟩
  have hi2 : 2 ≤ i := by
    by_contra! l
    have t : i = 1 := by have := (mem_Icc.mp hi).1; omega
    rw [t] at lt
    exact (not_lt.mpr (Nat.one_le_pow j 4 (by decide))) lt
  refine ⟨hi2,?_⟩
  intro k hk s ok
  obtain ⟨hk1,hkj⟩ := mem_Icc.mp hk
  have ak : choice (st (i-2)) ≤ k := Nat.sInf_le ⟨hk1,ok⟩
  have e : a i = choice (st (i-2)) := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hi2
    rw [add_comm 2 r,Nat.add_sub_cancel]
    rfl
  rw [e] at lt
  exact (not_lt.mpr (ak.trans hkj)) lt

end OMA.R_oeis_a209272_R1_H2_R1_H3_R1
