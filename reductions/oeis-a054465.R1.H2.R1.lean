import OMAReductions.R_oeis_a054465_R1
import Mathlib

/-!
# Collision energy of rounded decimal phases

Credit: @Zihanbubu, https://oeis.org/A054465. Use the CRT digit
criterion of the parent. Add the rounding bit, subtract the moving
half-index mod ten, and retain parity in the high bit. This makes
the desired event precisely class 2, including at the left endpoint.
The sole remaining estimate concerns the proportion of ordered
pairs whose adjusted phases agree, without specifying any class.
Here it is written as a sum of squares of class sizes divided by n^2.
-/

namespace OMA.R_oeis_a054465_R1_H2_R1
open Filter Finset
open scoped Topology

def H1 : Prop :=
  ∀ f : ℕ → ℕ, (∀ a, f a < 20) →
    let p (n j : ℕ) := (((range n).filter fun a => f a = j).card : ℝ) / n
    Tendsto (fun n => ∑ j ∈ range 20, (p n j)^2) atTop (𝓝 (1/20)) →
      ∀ j < 20, Tendsto (fun n => p n j) atTop (𝓝 (1/20))

def H2 : Prop :=
  let e (j : ℕ) : ℕ :=
    (Nat.chineseRemainder (((by decide : Nat.Coprime 2 5).pow_left j).pow_right j) 0 1).val
  let digit (j : ℕ) := e j / 10 ^ (j - 1)
  let phase (a : ℕ) := 10 * (a % 2) +
    (digit a + (if 5 ≤ digit (a-1) then 1 else 0) + 10 - (a/2)%10) % 10
  Tendsto (fun n : ℕ => ∑ j ∈ range 20,
    ((((range n).filter fun a => phase a = j).card : ℝ) / n)^2) atTop (𝓝 (1/20))

theorem energy : H1 := by
  intro f bound p h j hj
  have total (n : ℕ) (hn : 0 < n) : ∑ i ∈ range 20, p n i = 1 := by
    have e : ∑ i ∈ range 20, (((range n).filter fun a => f a = i).card : ℝ) = n := by
      calc
        _ = ∑ i ∈ range 20, ∑ a ∈ range n, if f a = i then (1:ℝ) else 0 := by
          simp [← sum_filter]
        _ = _ := by rw [sum_comm]; simp [bound]
    unfold p
    rw [← sum_div,e,div_self (by positivity)]
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [eventually_gt_atTop 0, h.eventually
    (gt_mem_nhds (show (1/20:ℝ) < 1/20+ε^2 by nlinarith))] with n hn hs
  have le : (p n j - 1/20)^2 ≤ ∑ i ∈ range 20, (p n i - 1/20)^2 :=
    single_le_sum (f := fun i => (p n i - 1/20)^2) (fun _ _ => sq_nonneg _) (mem_range.mpr hj)
  have eq : ∑ i ∈ range 20, (p n i - 1/20)^2 =
      (∑ i ∈ range 20, (p n i)^2) - 1/20 := by
    simp_rw [sub_sq,show ∀ i, 2*p n i*(1/20) = (1/10)*p n i by intro; ring]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, total n hn]
    simp [sum_const,nsmul_eq_mul]
    <;> ring
  rw [eq] at le
  rw [Real.dist_eq]
  change (∑ i ∈ range 20, (p n i)^2) < 1/20+ε^2 at hs
  nlinarith [sq_abs (p n j-1/20)]

theorem main : H1 → H2 → OMA.R_oeis_a054465_R1.H2 := by
  intro uniform pairs
  let e (j : ℕ) : ℕ :=
    (Nat.chineseRemainder (((by decide : Nat.Coprime 2 5).pow_left j).pow_right j) 0 1).val
  let digit (j : ℕ) := e j / 10 ^ (j - 1)
  let phase (a : ℕ) := 10 * (a % 2) +
    (digit a + (if 5 ≤ digit (a-1) then 1 else 0) + 10 - (a/2)%10) % 10
  have bd (a : ℕ) : digit a < 10 := by
    have h : e a < 10^a := by
      have h := Nat.chineseRemainder_lt_mul
        (((by decide : Nat.Coprime 2 5).pow_left a).pow_right a) 0 1
          (by positivity) (by positivity)
      rw [← mul_pow] at h
      exact h
    unfold digit
    apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    cases a with
    | zero => simp at h ⊢; omega
    | succ a => simpa [pow_succ',Nat.succ_sub_one] using h
  have low (a : ℕ) : phase a < 20 := by unfold phase; omega
  have cls (a : ℕ) : phase a = 2 ↔
      a % 2 = 0 ∧ digit a = (a / 2 + if 5 ≤ digit (a-1) then 1 else 2) % 10 := by
    have := bd a
    unfold phase
    split <;> omega
  refine ⟨1/20,(uniform phase low pairs 2 (by decide)).congr' ?_⟩
  filter_upwards with n
  have eq : (range n).filter (fun a => phase a = 2) = (range n).filter
      (fun a => a % 2 = 0 ∧ digit a = (a / 2 + if 5 ≤ digit (a-1) then 1 else 2) % 10) := by
    ext a; simp only [mem_filter,cls]
  rw [eq]

end OMA.R_oeis_a054465_R1_H2_R1
