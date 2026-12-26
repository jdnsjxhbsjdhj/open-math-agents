import OMAStatements.S_mo_208205
import Mathlib
-- Credit: @pankajarm

namespace OMA.X200w1F

def actI (G : Type) [Group G] (r : ℕ) : MulAction G (G × Fin r) where
  smul g p := (g * p.1, p.2)
  one_smul p := by
    show ((1 : G) * p.1, p.2) = p
    rw [one_mul]
  mul_smul g h p := by
    show (g * h * p.1, p.2) = (g * (h * p.1), p.2)
    rw [mul_assoc]

theorem sol : type_of% @OMA.S_mo_208205.main := by
  intro G L _ _ _ _ r b
  letI iA : MulAction G (G × Fin r) := actI G r
  letI iS : SMul G ((G × Fin r) →₀ ℤ) := Finsupp.comapSMul
  letI iM : MulAction G ((G × Fin r) →₀ ℤ) := Finsupp.comapMulAction
  letI iD : DistribMulAction G ((G × Fin r) →₀ ℤ) := Finsupp.comapDistribMulAction
  let v : G × Fin r → L := fun p => p.1 • b p.2
  refine ⟨(G × Fin r) →₀ ℤ, inferInstance, iD, Finsupp.basisSingleOne,
    Finsupp.linearCombination ℤ v, ?_, ?_, ?_⟩
  · intro g p
    simp only [Finsupp.coe_basisSingleOne]
    exact Finsupp.comapSMul_single g p 1
  · intro g x
    induction x using Finsupp.induction_linear with
    | zero => rw [smul_zero, map_zero, smul_zero]
    | add f f' hf hf' => rw [smul_add, map_add, map_add, hf, hf', smul_add]
    | single p n =>
      rw [Finsupp.comapSMul_single, Finsupp.linearCombination_single,
        Finsupp.linearCombination_single]
      show n • ((g * p.1) • b p.2) = g • (n • (p.1 • b p.2))
      rw [smul_comm g n, mul_smul]
  · rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, eq_top_iff, ← b.span_eq]
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨((1 : G), i), by simp [v]⟩

end OMA.X200w1F

theorem OMA.solution : type_of% @OMA.S_mo_208205.main := OMA.X200w1F.sol
