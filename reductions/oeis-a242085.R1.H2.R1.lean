import OMAReductions.R_oeis_a242085_R1
import Mathlib

/-!
# Vacant prefixes and triangular area

Credit: @Zihanbubu. P. Cami, https://oeis.org/A242085.
Count lattice sites (n,t), 0 <= t < 10n, for which every admissible
candidate through t fails. This statistic uses only a finite triangle
of primality tests, without minima or harmonic weights. When each row
has a hit the row count equals the first hit, including t = 0.
A discrete partial summation argument recovers the requested mean.
Neither the arithmetic coverage nor the area limit is proved here.
-/

namespace OMA.R_oeis_a242085_R1_H2_R1
open Filter Finset OMA.S_oeis_a242085
open scoped Topology Classical

def H1 : Prop :=
  ∀ f : ℕ → ℝ, Tendsto (fun n : ℕ =>
      (∑ i ∈ range n, f (i+1)) / (n:ℝ)^2) atTop (𝓝 (1/2)) →
    Tendsto (fun n : ℕ =>
      (∑ j ∈ Icc 1 n, f j / j) / n) atTop (𝓝 1)

def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, k < 10*n ∧ 0 < k ∧ ¬3 ∣ k ∧
    ((2*k*3^n - 1)*(2*k*3^n)-1).Prime

def H3 : Prop :=
  let empty (n t : ℕ) := ∀ k ∈ Icc 1 t, ¬3 ∣ k →
    ¬((2*k*3^n - 1)*(2*k*3^n)-1).Prime
  Tendsto (fun N : ℕ =>
    (∑ i ∈ range N, (((range (10*(i+1))).filter (empty (i+1))).card : ℝ)) /
      (N:ℝ)^2) atTop (𝓝 (1/2))

theorem area : H1 := by
  intro f ha
  let A (n : ℕ) := ∑ i ∈ range n, f (i+1)
  let D (n : ℕ) := A n / ((n:ℝ) * (n+1))
  have step (n : ℕ) :
      (∑ i ∈ range n, f (i+1) / ((i:ℝ)+1)) =
      A n / ((n:ℝ)+1) + ∑ i ∈ range n, D (i+1) := by
    induction n with
    | zero => simp [A]
    | succ n ih =>
      rw [sum_range_succ, ih, sum_range_succ]
      have recA : A (n+1) = A n + f (n+1) := sum_range_succ _ _
      unfold D
      rw [recA, Nat.cast_succ]
      field_simp
      <;> ring
  have lim : Tendsto D atTop (𝓝 (1/2)) := by
    have h : Tendsto (fun n : ℕ => 1 / ((n:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_mono
        (fun n : ℕ => (show (n:ℝ) ≤ (n:ℝ)+1 by linarith)) tendsto_natCast_atTop_atTop)
    have l := ha.mul ((tendsto_const_nhds (x := (1:ℝ))).sub h)
    rw [sub_zero,mul_one] at l
    apply l.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    unfold D A
    field_simp
    <;> ring
  have l := lim.add (lim.comp (tendsto_add_atTop_nat 1)).cesaro
  rw [show (1/2:ℝ)+1/2=1 by norm_num] at l
  apply l.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have eq : (∑ j ∈ Icc 1 n, f j / j) = A n / ((n:ℝ)+1) + ∑ i ∈ range n, D (i+1) := by
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    simpa only [add_comm (1:ℕ), Nat.cast_add, Nat.cast_one] using step n
  rw [eq]
  simp only [Function.comp_apply, D]
  field_simp
  <;> ring

theorem main : H1 → H2 → H3 → OMA.R_oeis_a242085_R1.H2 := by
  intro abel rows vacant
  let ok (n k : ℕ) := 0 < k ∧ ¬3 ∣ k ∧ ((2*k*3^n-1)*(2*k*3^n)-1).Prime
  let empty (n t : ℕ) := ∀ k ∈ Icc 1 t, ¬3 ∣ k → ¬((2*k*3^n-1)*(2*k*3^n)-1).Prime
  have small (n : ℕ) (hn : 1 ≤ n) : a n < 10*n ∧ ok n (a n) := by
    obtain ⟨k,hk,h⟩ := rows n hn
    let S := {k | ok n k}
    have mem : k ∈ S := h
    exact ⟨lt_of_le_of_lt (Nat.sInf_le mem) hk,Nat.sInf_mem (s := S) ⟨k,mem⟩⟩
  have count (n : ℕ) (hn : 1 ≤ n) :
      ((range (10*n)).filter (empty n)).card = a n := by
    obtain ⟨lt,ha,hb,hc⟩ := small n hn
    have e : (range (10*n)).filter (empty n) = range (a n) := by
      ext t
      rw [mem_filter,mem_range,mem_range]
      constructor
      · intro h
        exact lt_of_not_ge (fun le => h.2 _ (mem_Icc.mpr ⟨ha,le⟩) hb hc)
      · intro ht
        refine ⟨ht.trans lt,?_⟩
        intro k hk h3 hp
        have h : a n ≤ k := Nat.sInf_le (s := {j | ok n j}) ⟨(mem_Icc.mp hk).1,h3,hp⟩
        exact (not_lt_of_ge h) ((mem_Icc.mp hk).2.trans_lt ht)
    rw [e,card_range]
  refine ⟨fun n hn => (small n (by omega)).1, abel (fun i => (a i : ℝ)) ?_⟩
  apply Filter.Tendsto.congr' _ vacant
  filter_upwards with N
  change (∑ i ∈ range N, (((range (10*(i+1))).filter (empty (i+1))).card : ℝ)) / _ = _
  congr 1
  apply sum_congr rfl
  intro i _
  rw [count (i+1) (by omega)]

end OMA.R_oeis_a242085_R1_H2_R1
