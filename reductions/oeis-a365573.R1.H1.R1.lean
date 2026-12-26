import OMAReductions.R_oeis_a365573_R1
import Mathlib

/-!
# A geometric test for the Poisson balance equations

Credit: @Zihanbubu. OEIS A365573, statement by @max-otc.
Test the empirical generating polynomial G by G'(t)-G(t) at fixed
positive t at most 1/2. We recover each coefficient without passing
a derivative through a limit. After peeling off k coefficients and
dividing by t^k, geometric damping bounds the remainder uniformly,
even if no bound on the empirical first moment is given.
The geometric test for prime windows remains a hypothesis.
-/

namespace OMA.R_oeis_a365573_R1_H1_R1
open Filter Finset OMA.S_oeis_a365573
open scoped Topology

def H1 : Prop :=
  ∀ u : ℕ → ℕ,
    (∀ t : ℝ, 0 < t → t ≤ 1/2 → Tendsto (fun N : ℕ =>
      (∑ i ∈ Icc 1 N, ((u i:ℝ)*t^(u i-1)-t^(u i))) / N) atTop (𝓝 0)) →
    let p (k N : ℕ) := (((Icc 1 N).filter fun i => u i = k).card : ℝ) / N
    ∀ k : ℕ, Tendsto (fun N => ((k:ℝ)+1)*p (k+1) N - p k N) atTop (𝓝 0)

def H2 : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ 1/2 → Tendsto (fun N : ℕ =>
    (∑ i ∈ Icc 1 N, ((a i:ℝ)*t^(a i-1)-t^(a i))) / N) atTop (𝓝 0)

set_option maxHeartbeats 1000000 in
theorem peel : H1 := by
  intro u test p
  let W (t : ℝ) (k m : ℕ) := if k ≤ m then t^(m-k) else 0
  let R (k : ℕ) (t : ℝ) (N : ℕ) :=
    (∑ i ∈ Icc 1 N, ((u i:ℝ)*W t (k+1) (u i)-W t k (u i))) / N
  let Q (k N : ℕ) := ((k:ℝ)+1)*p (k+1) N-p k N
  have recW (t : ℝ) (k m : ℕ) :
      W t k m = (if m = k then 1 else 0) + t * W t (k+1) m := by
    rcases lt_trichotomy m k with h|rfl|h
    · simp [W, h.ne, not_le.mpr h,show ¬k+1 ≤ m by omega]
    · simp [W]
    · simp only [W, if_pos h.le, if_neg h.ne', if_pos (show k+1 ≤ m by omega)]
      rw [show m-k=m-(k+1)+1 by omega,pow_succ]; ring
  have recR (k : ℕ) (t : ℝ) (N : ℕ) :
      R k t N = Q k N + t * R (k+1) t N := by
    have eq (j : ℕ) : p j N = (∑ i ∈ Icc 1 N, if u i = j then (1:ℝ) else 0) / N := by
      simp [p,← sum_filter]
    unfold Q R
    rw [eq,eq,← mul_div_assoc,← mul_div_assoc,← sub_div,← add_div,
      mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro i _
    have id : (u i:ℝ)*(if u i = k+1 then 1 else 0) =
        ((k:ℝ)+1)*(if u i = k+1 then 1 else 0) := by
      split
      · rename_i he; rw [he,Nat.cast_succ]
      · simp
    have wk := recW t k (u i)
    have wk' := recW t (k+1) (u i)
    change _ = _ + t * ((u i:ℝ)*W t (k+1+1) (u i)-W t (k+1) (u i))
    rw [wk,← id]
    linear_combination (u i:ℝ) * wk'
  have bd (k : ℕ) (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1/2)
      (N : ℕ) (hn : 0 < N) : |R k t N| ≤ (k:ℝ)+2 := by
    have geom (j : ℕ) : ((j:ℝ)+1)*t^j ≤ 1 := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Nat.cast_succ,pow_succ]
        have le : ((j:ℝ)+1+1)*t ≤ (j:ℝ)+1 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right le (pow_nonneg ht.le j)]
    have one (j m : ℕ) : 0 ≤ W t j m ∧ W t j m ≤ 1 := by
      unfold W
      split
      · exact ⟨by positivity,pow_le_one₀ ht.le (by linarith)⟩
      · simp
    have point (m : ℕ) : |(m:ℝ)*W t (k+1) m - W t k m| ≤ (k:ℝ)+2 := by
      have b : (m:ℝ)*W t (k+1) m ≤ (k:ℝ)+2 := by
        by_cases e : k+1 ≤ m
        · let j := m-(k+1)
          have eq : (m:ℝ) = (k:ℝ)+1+j := by
            exact_mod_cast (show m=k+1+j by unfold j; omega)
          have hw : W t (k+1) m = t^j := if_pos e
          have le : t^j ≤ 1 := pow_le_one₀ ht.le (by linarith)
          rw [eq,hw]
          nlinarith [geom j, mul_le_mul_of_nonneg_left le (show 0 ≤ (k:ℝ) by positivity)]
        · simp [W,e]; positivity
      rw [abs_le]
      constructor
      · linarith [(one k m).2, mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (one (k+1) m).1,
          Nat.cast_nonneg (α:=ℝ) k]
      · linarith [(one k m).1]
    unfold R
    rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<N)]
    apply (div_le_iff₀ (by positivity : (0:ℝ)<N)).mpr
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _i ∈ Icc 1 N, ((k:ℝ)+2) := sum_le_sum fun i _ => point (u i)
      _ = _ := by simp [mul_comm]; ring
  let ok (k : ℕ) := ∀ t : ℝ, 0 < t → t ≤ 1/2 → Tendsto (R k t) atTop (𝓝 0)
  have coeff (k : ℕ) (h : ok k) : Tendsto (Q k) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    let t := min (1/2:ℝ) (ε/2 / (((k+1:ℕ):ℝ)+2))
    have ht : 0 < t := by unfold t; positivity
    have lt : t ≤ 1/2 := min_le_left _ _
    have small : t * (((k+1:ℕ):ℝ)+2) ≤ ε/2 :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    filter_upwards [eventually_gt_atTop 0,
      Metric.tendsto_nhds.mp (h t ht lt) (ε/2) (by positivity)] with N hn hr
    rw [Real.dist_eq, sub_zero,recR k] at hr
    rw [Real.dist_eq,sub_zero]
    have u' := mul_le_mul_of_nonneg_left (bd (k+1) t ht lt N hn) ht.le
    have z := abs_mul t (R (k+1) t N)
    rw [abs_of_pos ht] at z
    rw [← z] at u'
    exact (abs_lt.mpr (by
      have h₁ := abs_lt.mp hr
      have h₂ := abs_le.mp (u'.trans small)
      constructor <;> linarith))
  have every (k : ℕ) : ok k := by
    induction k with
    | zero =>
      intro t ht lt
      apply (test t ht lt).congr'
      filter_upwards with N
      unfold R
      congr 1
      apply sum_congr rfl
      intro i _
      by_cases hi : 1 ≤ u i
      · simp [W,hi]
      · simp [W,show u i = 0 by omega]
    | succ k ih =>
      intro t ht lt
      have l := ((ih t ht lt).sub (coeff k ih)).div_const t
      rw [sub_zero,zero_div] at l
      apply l.congr'
      filter_upwards with N
      rw [recR,add_sub_cancel_left,mul_div_cancel_left₀ _ ht.ne']
  exact fun k => coeff k (every k)

theorem main : H1 → H2 → OMA.R_oeis_a365573_R1.H1 := by
  intro inversion h
  exact inversion a h

end OMA.R_oeis_a365573_R1_H1_R1
