import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/-! Extend both sides of the rectangle using the nonnegative padding. -/
open Filter Finset Real
open scoped ArithmeticFunction.zeta BigOperators Classical Topology FourierTransform ComplexConjugate
open scoped ContDiff
theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro C W Q₀ F₀ V hc _hW hQ hF hV P F Q g
  have hf : F₀ ⊆ F := by
    intro f hf
    have h := hF f hf
    have hz : f.natAbs ≤ P := Nat.le_floor h.2
    refine mem_filter.mpr ⟨mem_Icc.mpr ?_,h.1⟩
    exact ⟨by omega,by omega⟩
  have hq : Q₀ ⊆ Q := by
    intro c hc₀
    have h := hQ c hc₀
    refine mem_Icc.mpr ⟨Nat.ceil_le.mpr ?_,Nat.le_floor ?_⟩
    · linarith only [(le_div_iff₀ hc).mp h.1,hc]
    · linarith only [(div_le_iff₀ hc).mp h.2,hc]
  have hg (c : ℕ) : 0 ≤ g ((c:ℝ)/C) := by
    unfold g
    exact div_nonneg (mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)) (by norm_num)
  have hpad (c : ℕ) (hh : c ∈ Q₀) : (4:ℝ)*g ((c:ℝ)/C) = 1 := by
    have h₁ : 1≤2*((c:ℝ)/C)-1 := by linarith only [(hQ c hh).1]
    have h₂ : 1≤(4-(c:ℝ)/C)/2 := by linarith only [(hQ c hh).2]
    dsimp only [g]
    rw [smoothTransition.one_of_one_le h₁,smoothTransition.one_of_one_le h₂]
    norm_num
  rw [sum_comm (s := Q₀),mul_sum]
  refine (sum_le_sum fun f _ => ?_).trans (sum_le_sum_of_subset_of_nonneg hf (fun f _ _ =>
    mul_nonneg (by norm_num) (sum_nonneg fun c _ => mul_nonneg (hg c) (hV f c))))
  rw [mul_sum]
  exact (sum_le_sum fun c h => (show V f c ≤ 4*(g ((c:ℝ)/C)*V f c) by rw [← mul_assoc,hpad c h,one_mul])).trans
    (sum_le_sum_of_subset_of_nonneg hq (fun c _ _ => mul_nonneg (by norm_num) (mul_nonneg (hg c) (hV f c))))
