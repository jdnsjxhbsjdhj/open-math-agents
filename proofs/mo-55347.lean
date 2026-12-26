import OMAStatements.S_mo_55347
import Mathlib

-- ID: mo-55347
-- UTC: 2026-12-25T16:33:36Z
-- SHA: b05838bc158c5b6d442c66d5dc165b9769bd2f4e
-- Model: GPT-6

open OMA.S_mo_55347 Matrix

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_55347.main := by
  have rat (p q : ℤ) (hq : q ≠ 0) : RationallyCyclic !![1, p; q, 0] := by
    let B : Matrix (Fin 2) (Fin 2) ℤ := !![1, p; q, 0]
    let T := Subring.closure ({B} : Set (Matrix (Fin 2) (Fin 2) ℤ))
    have hb : B ∈ T := Subring.subset_closure (Set.mem_singleton B)
    refine ⟨![1, 0], fun w => ⟨q, hq, (q * w 0 - w 1) • (1 : Matrix (Fin 2) (Fin 2) ℤ) +
      w 1 • B, T.add_mem (T.zsmul_mem T.one_mem _) (T.zsmul_mem hb _), ?_⟩⟩
    rw [add_mulVec, smul_mulVec, smul_mulVec, one_mulVec]
    ext i
    fin_cases i <;> simp [B] <;> ring
  have never (p q : ℤ)
      (bad : ∀ x y : ℤ, ¬ IsUnit (x * (q * x) - y * (x + p * y))) :
      NeverCyclic !![1, p; q, 0] := by
    rintro T hb hc ⟨v, hv⟩
    have span (w : Fin 2 → ℤ) : ∃ a b : ℤ,
        a * v 0 + b * (v 0 + p * v 1) = w 0 ∧ a * v 1 + b * (q * v 0) = w 1 := by
      obtain ⟨C, hC, e⟩ := hv w
      have h := hc _ hb C hC
      have f := congrArg (fun M => M 0 1) h
      have g := congrArg (fun M => M 1 0) h
      simp [Matrix.mul_apply, Fin.sum_univ_two] at f g
      have f' : C 0 1 = p * (C 0 0 - C 1 1) := by linarith
      have g' : C 1 0 = q * (C 0 0 - C 1 1) := by linarith
      refine ⟨C 1 1, C 0 0 - C 1 1, ?_⟩
      rw [← e]
      constructor <;> simp [mulVec, dotProduct, Fin.sum_univ_two, f', g'] <;> ring
    obtain ⟨a,b,h₁,h₂⟩ := span ![1,0]
    obtain ⟨c,d,h₃,h₄⟩ := span ![0,1]
    simp at h₁ h₂ h₃ h₄
    apply bad (v 0) (v 1)
    refine isUnit_iff_exists_inv.mpr ⟨a*d-b*c, ?_⟩
    calc
      _ = (a*v 0+b*(v 0+p*v 1))*(c*v 1+d*(q*v 0)) -
          (a*v 1+b*(q*v 0))*(c*v 0+d*(v 0+p*v 1)) := by ring
      _ = 1 := by rw [h₁,h₂,h₃,h₄]; norm_num
  have ht : brandt2.transpose = !![(1 : ℤ), 3; 2, 0] := by decide
  rw [ht]
  refine ⟨rat 2 3 (by decide), never 2 3 ?_, rat 3 2 (by decide), never 3 2 ?_⟩
  · intro x y h
    rw [show x * (3*x) - y*(x+2*y) = (x-y)*(3*x+2*y) by ring,
      IsUnit.mul_iff, Int.isUnit_iff, Int.isUnit_iff] at h
    omega
  · intro x y h
    rw [show x * (2*x) - y*(x+3*y) = (x+y)*(2*x-3*y) by ring,
      IsUnit.mul_iff, Int.isUnit_iff, Int.isUnit_iff] at h
    omega
