import OMAReductions.R_oeis_a175527_R1
import Mathlib

/-!
# Position classes at a growing spacing

Credit: @Zihanbubu. M. F. Hasler's question, https://oeis.org/A175527,
formalized by @Interne52105110. Group digit positions by their residue
modulo floor(sqrt n)+1. Only one aggregate second moment of the
imbalances inside the classes is required at each exponent.
This is distinct from the fixed shift test for parity in #351672.
The arithmetic estimate for powers of 13 remains open.
-/

namespace OMA.R_oeis_a175527_R1_H2_R1
open Finset Filter
open scoped Topology

def H1 : Prop :=
  ∀ w : ℕ → List ℝ, (∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    let b := n.sqrt + 1
    (∑ r ∈ range b, (∑ j : Fin (w n).length,
      if j.val % b = r then (w n).get j else 0)^2) ≤ C*n) →
    Tendsto (fun n => (w n).sum / (n:ℝ)) atTop (𝓝 0)

def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    let b := n.sqrt + 1
    let w := (Nat.digits 10 (13^n)).map (fun d =>
      if 8 ≤ d then (1:ℝ) else if d < 2 then -1 else 0)
    (∑ r ∈ range b, (∑ j : Fin w.length,
      if j.val % b = r then w.get j else 0)^2) ≤ C*n

set_option maxHeartbeats 900000 in
theorem classes : H1 := by
  rintro w ⟨C,hC,h⟩
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨M,hM⟩ := exists_nat_gt (2*C/ε^2)
  filter_upwards [h,eventually_gt_atTop (M*M)] with n hn hN
  let s := Nat.sqrt n
  let b := s+1
  have lower : M ≤ s := by
    by_contra! q
    have x := Nat.mul_le_mul (show s+1 ≤ M by omega) (show s+1 ≤ M by omega)
    exact (Nat.lt_succ_sqrt n).not_ge (x.trans hN.le)
  have cn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have cs : 2*C < (s:ℝ)*ε^2 :=
    ((div_lt_iff₀ (by positivity)).mp hM).trans_le
      (mul_le_mul_of_nonneg_right (by exact_mod_cast lower) (sq_nonneg _))
  have sp : 0 < s := by
    by_contra! q
    rw [show s = 0 by omega,Nat.cast_zero,zero_mul] at cs
    linarith
  have sb : (s:ℝ)*s ≤ n := by exact_mod_cast (Nat.sqrt_le n)
  have bb : (b:ℝ) ≤ 2*s := by
    exact_mod_cast (show b ≤ 2*s by unfold b; omega)
  let F (r : ℕ) := ∑ j : Fin (w n).length,
    if j.val % b = r then (w n).get j else 0
  have row : ∑ r ∈ range b, F r = (w n).sum := by
    unfold F
    rw [sum_comm]
    calc
      _ = ∑ j : Fin (w n).length, (w n).get j := by
        apply sum_congr rfl
        intro j _
        have mem : j.val % b ∈ range b := mem_range.mpr (Nat.mod_lt _ (by unfold b; omega))
        simp [mem]
      _ = _ := by rw [← List.sum_ofFn,List.ofFn_get]
  have c := sq_sum_le_card_mul_sum_sq (s := range b) (f := F)
  rw [row,card_range] at c
  have small : (b:ℝ)*C < ε^2*n :=
    calc
      _ ≤ 2*(s:ℝ)*C := mul_le_mul_of_nonneg_right bb hC.le
      _ < (s:ℝ)*s*ε^2 := by
        linarith only [mul_lt_mul_of_pos_left cs (by positivity : (0:ℝ)<s)]
      _ ≤ _ := by rw [mul_comm (ε^2)]; exact mul_le_mul_of_nonneg_right sb (sq_nonneg _)
  have m : ((w n).sum)^2 < (ε*n)^2 := by
    calc
      _ ≤ (b:ℝ)*(C*n) := c.trans (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg b))
      _ < _ := by linarith only [mul_lt_mul_of_pos_right small cn]
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos cn,div_lt_iff₀ cn]
  nlinarith only [m,sq_abs (w n).sum,abs_nonneg (w n).sum,mul_pos he cn]

theorem main : H1 → H2 → OMA.R_oeis_a175527_R1.H2 := by
  intro h t
  exact h (fun n => (Nat.digits 10 (13^n)).map (fun d =>
    if 8 ≤ d then (1:ℝ) else if d < 2 then -1 else 0)) t

end OMA.R_oeis_a175527_R1_H2_R1
