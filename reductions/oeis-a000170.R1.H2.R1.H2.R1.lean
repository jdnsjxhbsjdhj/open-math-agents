import OMAReductions.R_oeis_a000170_R1_H2_R1
import Mathlib

/-!
# From entropy and short windows to stability at doubling

Credit: @Zihanbubu. See A000170 and Simkin, arXiv:2107.13460,
for the background of the first-order rate. We do not assume that
the increments converge or that the error in the entropy is bounded.
A window of length floor(n/k)+1 is long enough for its secant slope
to be controlled by the rate alone. Short-window oscillation is the
missing local input. Neither input about queens is proved here.
-/

namespace OMA.R_oeis_a000170_R1_H2_R1_H2_R1
open Filter Finset Real OMA.S_oeis_a000170
open scoped Topology

def H1 : Prop :=
  ∀ (F : ℕ → ℝ) (L : ℝ),
    Tendsto (fun n : ℕ => F n / n) atTop (𝓝 L) →
    (∀ ε : ℝ, 0 < ε → ∃ k : ℕ, 0 < k ∧ ∀ᶠ n : ℕ in atTop,
      ∀ j ≤ n / k, |F (n+j+1) - F (n+j) - (F (n+1) - F n)| ≤ ε) →
    Tendsto (fun n => F (n+1) - F n) atTop (𝓝 L)

def H2 : Prop :=
  let F := fun n : ℕ => log ((a n : ℝ) / (n.factorial : ℝ))
  ∃ L : ℝ, Tendsto (fun n : ℕ => F n / n) atTop (𝓝 L)

def H3 : Prop :=
  let F := fun n : ℕ => log ((a n : ℝ) / (n.factorial : ℝ))
  ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, 0 < k ∧ ∀ᶠ n : ℕ in atTop,
    ∀ j ≤ n / k, |F (n+j+1) - F (n+j) - (F (n+1) - F n)| ≤ ε

theorem window : H1 := by
  intro F L rate osc
  apply Metric.tendsto_nhds.mpr
  intro ε hp
  obtain ⟨k,hk,h⟩ := osc (ε/3) (by positivity)
  let δ := ε / (3*(2*(k:ℝ)+1))
  have hd : 0 < δ := by unfold δ; positivity
  have ed : δ*(2*(k:ℝ)+1) = ε/3 := by unfold δ; field_simp
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp rate δ hd).and
    (eventually_gt_atTop (0:ℕ)))
  have close (n : ℕ) (hn : N ≤ n) :
      |F n - L*n| ≤ δ * n := by
    obtain ⟨e,hn'⟩ := hN n hn
    rw [Real.dist_eq] at e
    have en : 0 < (n:ℝ) := by positivity
    have ne := en.ne'
    rw [← div_mul_cancel₀ (F n) ne, ← sub_mul, abs_mul, abs_of_pos en]
    exact mul_le_mul_of_nonneg_right e.le en.le
  filter_upwards [h,eventually_ge_atTop N] with n hn hn'
  let m := n/k+1
  have mp : 0 < (m:ℝ) := by unfold m; positivity
  have scale : (n:ℝ) ≤ (k:ℝ)*m := by
    exact_mod_cast (Nat.lt_mul_div_succ n hk).le
  have e : |F (n+m) - F n - (m:ℝ)*(F (n+1)-F n)| ≤ (m:ℝ)*(ε/3) := by
    let g (i : ℕ) := F (n+i)
    calc
      _ = |∑ i ∈ range m, (g (i+1)-g i-(F (n+1)-F n))| := by
        rw [sum_sub_distrib, sum_range_sub, sum_const, card_range, nsmul_eq_mul]
        simp [g]
      _ ≤ ∑ i ∈ range m, |g (i+1)-g i-(F (n+1)-F n)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ range m, ε/3 := by
        apply sum_le_sum
        intro i hi
        simpa [g, Nat.add_assoc] using hn i (Nat.le_of_lt_succ (mem_range.mp hi))
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  have b := abs_le.mp (close n hn')
  have c := abs_le.mp (close (n+m) (hn'.trans (Nat.le_add_right n m)))
  rw [Nat.cast_add] at c
  have a' := abs_le.mp e
  have small : δ*(2*(n:ℝ)+m) ≤ ε/3*m := by
    rw [← ed, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hd.le
  rw [Real.dist_eq,abs_lt]
  constructor
  · apply lt_of_mul_lt_mul_left _ mp.le
    linarith [mul_pos hp mp]
  · apply lt_of_mul_lt_mul_left _ mp.le
    linarith [mul_pos hp mp]

theorem main : H1 → H2 → H3 → OMA.R_oeis_a000170_R1_H2_R1.H2 := by
  intro test ent regular
  let F := fun n : ℕ => log ((a n : ℝ) / (n.factorial : ℝ))
  obtain ⟨L,hl⟩ := ent
  have t := test F L hl regular
  have d : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ => show n ≤ 2*n by omega) tendsto_id
  have q := (t.comp d).sub t
  rw [sub_self] at q
  exact q

end OMA.R_oeis_a000170_R1_H2_R1_H2_R1
