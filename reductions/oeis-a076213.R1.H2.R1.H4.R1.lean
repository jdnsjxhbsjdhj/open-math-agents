import OMAReductions.R_oeis_a076213_R1_H2_R1
import Mathlib

/-!
# Recaman: pair off the forced half-logarithm

Credit: @Zihanbubu. B. Cloitre, https://oeis.org/A076213.
The weighted-height idea is in the parent reduction (see also
@para1lel, note #1035276). We derive the single-step identity directly
and pair the heights at 2i+1 and 2i+2. The step size is known, so after
extracting half a logarithm only the lower endpoint of each pair remains.
The accumulated comparison error is bounded independently of the cutoff.
The remaining conjecture H2 is necessary as well as sufficient. It could
fail: through 2^24 the normalized lower-height sum reaches about 1.121.
Finite data outside the proposed limiting interval are not a refutation.
-/

namespace OMA.R_oeis_a076213_R1_H2_R1_H4_R1
open OMA.S_oeis_a076213 Finset Filter Topology

def H1 : Prop :=
  let R (i : ℕ) := ((history i).headD 0 : ℝ)
  let W (n : ℕ) := (v n : ℝ) + 1 - R (n+1) / ((n:ℝ)+1)
  ∀ j : ℕ,
    let B := ∑ i ∈ range (2^j),
      2 * min (R (2*i+1)) (R (2*i+2)) / ((2*(i:ℝ)+1)*(2*i+3))
    |W (2^(j+1)) - B - ((j:ℝ)+1)*Real.log 2 / 2| ≤ 2

def H2 : Prop :=
  let R (i : ℕ) := ((history i).headD 0 : ℝ)
  ∃ d : ℝ, 1/2 < d ∧ d < 1 ∧ Tendsto
    (fun j : ℕ => (∑ i ∈ range (2^j),
      2 * min (R (2*i+1)) (R (2*i+2)) / ((2*(i:ℝ)+1)*(2*i+3))) /
        (((j:ℝ)+1)*Real.log 2)) atTop (𝓝 d)

private theorem bounds (x : ℝ) (hx : 0 < x) :
    1/(x+2) ≤ (Real.log (x+2) - Real.log x)/2 ∧
    (Real.log (x+2) - Real.log x)/2 ≤ 1/x := by
  have a := Real.log_le_sub_one_of_pos (show 0 < x/(x+2) by positivity)
  have b := Real.log_le_sub_one_of_pos (show 0 < (x+2)/x by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at a b
  rw [show x/(x+2)-1 = -2 * (1/(x+2)) by field_simp; ring] at a
  rw [show (x+2)/x-1 = 2 * (1/x) by field_simp; ring] at b
  constructor <;> linarith

private theorem pair (x u w : ℝ) (hx : 0 < x)
    (step : w = u + (x+1) ∨ u = w + (x+1)) :
    |(u/(x*(x+1)) + w/((x+1)*(x+2))) - 2 * min u w / (x*(x+2)) -
      (Real.log (x+2) - Real.log x)/2| ≤ 1/x - 1/(x+2) := by
  have r := bounds x hx
  rcases step with h|h
  · rw [min_eq_left (show u ≤ w by linarith), h]
    rw [show u/(x*(x+1)) + (u+(x+1))/((x+1)*(x+2)) - 2*u/(x*(x+2)) =
        1/(x+2) by field_simp; ring]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [min_eq_right (show w ≤ u by linarith), h]
    rw [show (w+(x+1))/(x*(x+1)) + w/((x+1)*(x+2)) - 2*w/(x*(x+2)) =
        1/x by field_simp; ring]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem half_log : H1 := by
  let R (i : ℕ) := ((history i).headD 0 : ℝ)
  let W (n : ℕ) := (v n : ℝ) + 1 - R (n+1) / ((n:ℝ)+1)
  let B (n : ℕ) := ∑ i ∈ range n,
    2 * min (R (2*i+1)) (R (2*i+2)) / ((2*(i:ℝ)+1)*(2*i+3))
  have step (n : ℕ) :
      (R (n+1) = R n + ((n:ℝ)+1) ∧ a n = 1) ∨
      (R n = R (n+1) + ((n:ℝ)+1) ∧ a n = 0) := by
    let r (k : ℕ) := (history k).headD 0
    have eq : r (n+1) = (if n+1 ≤ r n ∧ r n - (n+1) ∉ history n
        then r n - (n+1) else r n + (n+1)) := rfl
    have an : a n = if r n < r (n+1) then 1 else 0 := rfl
    split_ifs at eq with h
    · right
      refine ⟨?_, by rw [an, if_neg (by omega)]⟩
      have : r n = r (n+1) + (n+1) := by omega
      simpa only [Nat.cast_add, Nat.cast_one] using congrArg (fun z : ℕ => (z:ℝ)) this
    · left
      refine ⟨?_, by rw [an, if_pos (by omega)]⟩
      simpa only [Nat.cast_add, Nat.cast_one] using congrArg (fun z : ℕ => (z:ℝ)) eq
  have diff (n : ℕ) :
      W (n+1) - W n = R (n+1) / (((n:ℝ)+1)*(n+2)) := by
    have vs : (v (n+1) : ℝ) = v n + 2*(a (n+1) : ℝ) - 1 := by
      have ss : s (n+1) = s n + a (n+1) := by
        unfold s
        rw [sum_Icc_succ_top (by omega : 1 ≤ n+1)]
      unfold v
      rw [ss]
      push_cast
      ring
    dsimp only [W]
    rw [vs]
    rcases step (n+1) with ⟨up, one⟩|⟨down, zero⟩
    · rw [one, up]
      push_cast
      rw [show (n:ℝ)+1+1 = n+2 by ring]
      field_simp
      ring
    · rw [zero, down]
      push_cast
      rw [show (n:ℝ)+1+1 = n+2 by ring]
      field_simp
      ring
  have est (n : ℕ) :
      |W (2*n) - B n - Real.log (2*(n:ℝ)+1)/2| ≤ 1 - 1/(2*n+1) := by
    induction n with
    | zero =>
      have z : R 1 = 1 := by norm_num [R, history]
      norm_num [B, W, v, s, z]
    | succ n ih =>
      let x := 2*(n:ℝ)+1
      have h := pair x (R (2*n+1)) (R (2*n+2)) (by unfold x; positivity) (by
        have d := step (2*n+1)
        push_cast at d
        exact d.imp And.left And.left)
      have d := diff (2*n)
      have e := diff (2*n+1)
      push_cast at d e
      have b : B (n+1) = B n + 2*min (R (2*n+1)) (R (2*n+2)) / (x*(x+2)) := by
        unfold B x
        rw [sum_range_succ, show 2*(n:ℝ)+1+2 = 2*n+3 by ring]
      rw [b, Nat.mul_succ]
      push_cast
      rw [show 2*((n:ℝ)+1)+1 = x+2 by unfold x; ring]
      rw [show 2*(n:ℝ)+2 = x+1 by unfold x; ring] at d
      change W (2*n+1) - W (2*n) = R (2*n+1)/(x*(x+1)) at d
      change W (2*n+2) - W (2*n+1) = R (2*n+2)/((x+1)*(x+2)) at e
      change |W (2*n) - B n - Real.log x/2| ≤ 1-1/x at ih
      obtain ⟨a1,a2⟩ := abs_le.mp ih
      obtain ⟨b1,b2⟩ := abs_le.mp h
      exact abs_le.mpr ⟨by linarith, by linarith⟩

  intro j
  change |W (2^(j+1)) - B (2^j) - ((j:ℝ)+1)*Real.log 2 / 2| ≤ 2
  rw [pow_succ', show ((j:ℝ)+1)*Real.log 2 = Real.log ((2:ℝ)^(j+1)) by
    rw [Real.log_pow]; push_cast <;> rfl, pow_succ']
  have h := est (2^j)
  push_cast at h
  let u := 2*(2:ℝ)^j
  have hu : 1 ≤ u := by
    have := one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := j)
    unfold u
    linarith
  have hu0 : 0 < u := by linarith
  have g := Real.log_le_sub_one_of_pos (show 0 < (u+1)/u by positivity)
  rw [Real.log_div (by positivity) hu0.ne'] at g
  have upper : (u+1)/u ≤ 2 := (div_le_iff₀ hu0).mpr (by linarith)
  have lower := Real.log_le_log hu0 (show u ≤ u+1 by linarith)
  change |W (2*2^j) - B (2^j) - Real.log (u+1)/2| ≤ 1-1/(u+1) at h
  have nn : 0 ≤ 1/(u+1) := by positivity
  obtain ⟨h1,h2⟩ := abs_le.mp h
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem correction :
    let R (i : ℕ) := ((history i).headD 0 : ℝ)
    let W (n : ℕ) := (v n : ℝ) + 1 - R (n+1) / ((n:ℝ)+1)
    let B (n : ℕ) := ∑ i ∈ range n,
      2 * min (R (2*i+1)) (R (2*i+2)) / ((2*(i:ℝ)+1)*(2*i+3))
    Tendsto (fun j : ℕ => (W (2^(j+1)) - B (2^j)) / (((j:ℝ)+1)*Real.log 2))
      atTop (𝓝 (1/2)) := by
  intro R W B
  let D (j : ℕ) := ((j:ℝ)+1)*Real.log 2
  have logpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have top : Tendsto D atTop atTop :=
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).atTop_mul_const logpos
  have err : Tendsto (fun j : ℕ => 2 / D j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop top
  have a := (tendsto_const_nhds (x := (1/2:ℝ))).sub err
  have b := (tendsto_const_nhds (x := (1/2:ℝ))).add err
  rw [sub_zero] at a
  rw [add_zero] at b
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' a b ?_ ?_ <;>
    filter_upwards with j
  all_goals
    have hj : |W (2^(j+1)) - B (2^j) - D j / 2| ≤ 2 := half_log j
    have pos : 0 < D j := by unfold D; positivity
    obtain ⟨aa,bb⟩ := abs_le.mp hj
  · change 1/2 - 2/D j ≤ (W (2^(j+1)) - B (2^j)) / D j
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ pos]
    linarith
  · change (W (2^(j+1)) - B (2^j)) / D j ≤ 1/2 + 2/D j
    rw [← sub_le_iff_le_add, ← sub_div, div_le_iff₀ pos]
    linarith

/-- The original limit, if true, also forces the lower-height limit. -/
theorem necessary (h : OMA.R_oeis_a076213_R1_H2_R1.H4) : H2 := by
  obtain ⟨c,hc,cc,lim⟩ := h
  refine ⟨c - 1/2, by linarith, by linarith, ?_⟩
  apply (((tendsto_add_atTop_iff_nat 1).mpr lim).sub correction).congr'
  filter_upwards with j
  simp only [Pi.sub_apply, Nat.cast_add, Nat.cast_one, sub_div]
  ring

theorem main : H1 → H2 → OMA.R_oeis_a076213_R1_H2_R1.H4 := by
  intro pairwise lim
  obtain ⟨d,lo,hi,hd⟩ := lim
  refine ⟨d + 1/2, by linarith, by linarith, ?_⟩
  let R (i : ℕ) := ((history i).headD 0 : ℝ)
  let W (n : ℕ) := (v n : ℝ) + 1 - R (n+1) / ((n:ℝ)+1)
  let B (n : ℕ) := ∑ i ∈ range n,
    2 * min (R (2*i+1)) (R (2*i+2)) / ((2*(i:ℝ)+1)*(2*i+3))
  let D (j : ℕ) := ((j:ℝ)+1)*Real.log 2
  have logpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have top : Tendsto D atTop atTop :=
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).atTop_mul_const logpos
  have err : Tendsto (fun j : ℕ => 2 / D j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop top
  have center : Tendsto (fun j => B (2^j) / D j + 1/2) atTop (𝓝 (d+1/2)) :=
    hd.add tendsto_const_nhds
  have a := center.sub err
  have b := center.add err
  rw [sub_zero] at a
  rw [add_zero] at b
  apply (tendsto_add_atTop_iff_nat 1).mp
  change Tendsto (fun j => W (2^(j+1)) / (((j+1:ℕ):ℝ)*Real.log 2)) atTop _
  simp only [Nat.cast_add, Nat.cast_one]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' a b ?_ ?_ <;>
    filter_upwards with j
  all_goals
    have hj : |W (2^(j+1)) - B (2^j) - D j / 2| ≤ 2 := pairwise j
    have pos : 0 < D j := by unfold D; positivity
    obtain ⟨aa,bb⟩ := abs_le.mp hj
    unfold D at *
    field_simp
    linarith

end OMA.R_oeis_a076213_R1_H2_R1_H4_R1
