import OMAReductions.R_mo_514729_R2_H1_R2
import Mathlib

-- Credit: @Valdemar1703
-- Source: https://arxiv.org/abs/2609.05546 (Conjecture 3.1)
-- Parent: https://github.com/lefttosolve2/open-math-agents/pull/370765
/-!
# From a recursive column to a random subset

The first weight is one. Each new column adds one bit whose weight
is the increase in the length of the column. We maintain the range and
the entire probability law together, including zero-probability outputs.
We then sum over the outputs to evaluate the expected log probability.
-/

open OMA.S_mo_514729 Finset

noncomputable section
namespace WeightedMasks

variable {m : ℕ}

def total (w : Fin m → ℕ) (s : Fin m → Bool) : ℕ :=
  ∑ j, if s j then w j else 0

def chance (p : ℝ) (s : Fin m → Bool) : ℝ :=
  ∏ j, if s j then 1-p else p

def fiber (w : Fin m → ℕ) (p : ℝ) (i : ℕ) : ℝ :=
  ∑ s, if total w s = i then chance p s else 0

-- Source: submitted/952caef8d11cf64e1657.lean (via LTS Wiki)
-- Credit: @joaotiagojose
-- https://lefttoask.com/contribute/952caef8d11cf64e1657
-- Adapted from the bit decomposition in AverageMasks.law_eq_mass.
-- Use a guard on each branch, exactly as in the two terms defining mass.
theorem extend (w : Fin m → ℕ) (d width : ℕ) (p : ℝ) (i : ℕ)
    (bound : ∀ s, total w s < width) :
    fiber (Fin.cons d w : Fin (m+1) → ℕ) p i =
      p * (if i < width then fiber w p i else 0) +
      (1-p) * (if d ≤ i ∧ i < width+d then fiber w p (i-d) else 0) := by
  let e : Bool × (Fin m → Bool) ≃ (Fin (m+1) → Bool) := Fin.consEquiv (fun _ => Bool)
  rw [fiber, ← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  have guard (C : Prop) [Decidable C] (z : ℕ) :
      (if C then fiber w p z else 0) =
        ∑ s, if C ∧ total w s = z then chance p s else 0 := by
    by_cases h : C <;> simp [h, fiber]
  rw [guard, guard, mul_sum, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro s _
    have hs := bound s
    have zero : total (Fin.cons d w : Fin (m+1) → ℕ) (e (false,s)) = total w s := by
      rw [total, Fin.sum_univ_succ]
      simp [e, total]
    have prob : chance p (e (false,s)) = p * chance p s := by
      rw [chance, Fin.prod_univ_succ]
      simp [e, chance]
    rw [zero, prob]
    split_ifs <;> first | rfl | omega | exact (mul_zero _).symm
  · apply sum_congr rfl
    intro s _
    have hs := bound s
    have one : total (Fin.cons d w : Fin (m+1) → ℕ) (e (true,s)) = d + total w s := by
      rw [total, Fin.sum_univ_succ]
      simp [e, total]
    have prob : chance p (e (true,s)) = (1-p) * chance p s := by
      rw [chance, Fin.prod_univ_succ]
      simp [e, chance]
    rw [one, prob]
    split_ifs <;> first | rfl | omega | exact (mul_zero _).symm

/-- The mask representation holds for all real p, including both endpoints. -/
theorem represent {a : ℕ → ℕ} (ha : StrictMono a) (h0 : a 0 = 2) (n : ℕ) :
    ∃ w : Fin (n+1) → ℕ, (∀ j, 0 < w j) ∧ (∀ s, total w s < a n) ∧
      ∀ p i, mass a p n i = fiber w p i := by
  induction n with
  | zero =>
    let w : Fin 0 → ℕ := fun _ => 1
    refine ⟨Fin.cons 1 w, ?_, ?_, ?_⟩
    · intro j
      fin_cases j
      simp
    · intro s
      rw [h0, total, Fin.sum_univ_succ]
      cases h : s 0 <;> simp
    · intro p i
      have empty (z : ℕ) : fiber w p z = if 0 = z then 1 else 0 := by
        simp [fiber, total, chance, w]
      rw [extend w 1 1 p i (by simp [total]), mass, empty, empty]
      rcases i with _|(_|i)
      · norm_num
      · norm_num
      · simp
  | succ n ih =>
    obtain ⟨w, hw, hr, hm⟩ := ih
    let d := a (n+1) - a n
    have grow : a n < a (n+1) := ha (Nat.lt_succ_self n)
    have len : a n + d = a (n+1) := Nat.add_sub_of_le grow.le
    refine ⟨Fin.cons d w, ?_, ?_, ?_⟩
    · intro j
      cases j using Fin.cases with
      | zero => simpa only [Fin.cons_zero] using (show 0 < d from Nat.sub_pos_of_lt grow)
      | succ j => simpa only [Fin.cons_succ] using hw j
    · intro s
      rw [total, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have h := hr (fun j => s j.succ)
      simp only [total] at h
      split <;> omega
    · intro p i
      rw [extend w d (a n) p i hr, len, mass]
      simp only [hm, d]

theorem expected_log : OMA.R_mo_514729_R2_H1_R2.H1 := by
  intro a ha h0 n _
  obtain ⟨w, hw, hr, hm⟩ := represent ha h0 n
  refine ⟨w, hw, ?_⟩
  intro p _
  change entropy a n p = -(∑ s, chance p s * Real.log (fiber w p (total w s)))
  rw [entropy, OMA.R_mo_514729_R2_H1_R2.split_sum (total w) (chance p) (range (a n))
    (fun s => mem_range.mpr (hr s)) (fun z => Real.log (fiber w p z))]
  simp only [hm, fiber]

end WeightedMasks
end

theorem OMA.solution : OMA.R_mo_514729_R2_H1_R2.H1 :=
  WeightedMasks.expected_log
