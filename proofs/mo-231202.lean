import OMAStatements.S_mo_231202
import Mathlib

open OMA.S_mo_231202

theorem OMA.solution : type_of% @OMA.S_mo_231202.main := by
  have hJt : ∀ n : ℕ, (stdJ n).transpose = -stdJ n := fun n => by
    unfold stdJ
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]
    simp
  have hJ2 : ∀ n : ℕ, stdJ n * stdJ n = -1 := fun n => by
    unfold stdJ
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_neg]
    simp
  have hskew : ∀ (n : ℕ) (u v : Fin n ⊕ Fin n → ℝ),
      v ⬝ᵥ (stdJ n).mulVec u = -(u ⬝ᵥ (stdJ n).mulVec v) := fun n u v => by
    have h1 : v ⬝ᵥ (stdJ n).mulVec u = ((stdJ n).transpose.mulVec v) ⬝ᵥ u := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [h1, hJt n]
    have hneg : (-(stdJ n)).mulVec v = -((stdJ n).mulVec v) := funext fun i => by
      simp [Matrix.mulVec, dotProduct]
    rw [hneg, neg_dotProduct, dotProduct_comm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨hJt n, hJ2 n, fun u => ?_, hskew n⟩
    have := hskew n u u; linarith
  · -- (2) Isotropic subspace dim <= n
    intro n W hiso
    let φ : (Fin n ⊕ Fin n → ℝ) →ₗ[ℝ] (W →ₗ[ℝ] ℝ) := {
      toFun := fun x => {
        toFun := fun w => x ⬝ᵥ (stdJ n).mulVec w.1
        map_add' := fun w1 w2 => by
          change x ⬝ᵥ (stdJ n).mulVec (w1.1 + w2.1) = _
          rw [Matrix.mulVec_add, dotProduct_add]
        map_smul' := fun r w => by
          change x ⬝ᵥ (stdJ n).mulVec (r • w.1) = r * _
          rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
      }
      map_add' := fun x y => LinearMap.ext fun w => add_dotProduct x y _
      map_smul' := fun r x => LinearMap.ext fun w => by
        change (r • x) ⬝ᵥ (stdJ n).mulVec w.1 = r * (x ⬝ᵥ (stdJ n).mulVec w.1)
        rw [smul_dotProduct, smul_eq_mul]
    }
    have hWle : W ≤ LinearMap.ker φ := fun u hu => by
      rw [LinearMap.mem_ker]; apply LinearMap.ext; intro ⟨w, hw⟩
      exact hiso u hu w hw
    have hker_le : Module.finrank ℝ W ≤ Module.finrank ℝ (LinearMap.ker φ) :=
      Submodule.finrank_mono hWle
    have hsurj : Function.Surjective φ := by
      intro α
      obtain ⟨α', hα'⟩ := α.exists_extend
      let y : Fin n ⊕ Fin n → ℝ := fun i => α' (Pi.single i 1)
      have hy : ∀ z : Fin n ⊕ Fin n → ℝ, y ⬝ᵥ z = α' z := fun z => by
        have hz : z = ∑ i : Fin n ⊕ Fin n, z i • Pi.single i (1 : ℝ) := funext fun j => by
          simp [Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [hz]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_eq_mul, mul_comm]
      refine ⟨(stdJ n).mulVec y, LinearMap.ext fun w => ?_⟩
      change ((stdJ n).mulVec y) ⬝ᵥ (stdJ n).mulVec w.1 = α w
      have hT : ((stdJ n).mulVec y) ⬝ᵥ (stdJ n).mulVec w.1 =
          y ⬝ᵥ ((stdJ n).transpose * stdJ n).mulVec w.1 := by
        calc (stdJ n).mulVec y ⬝ᵥ (stdJ n).mulVec w.1
            = (stdJ n).mulVec w.1 ⬝ᵥ (stdJ n).mulVec y := dotProduct_comm _ _
          _ = ((stdJ n).transpose.mulVec ((stdJ n).mulVec w.1)) ⬝ᵥ y := by
                rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
          _ = y ⬝ᵥ ((stdJ n).transpose * stdJ n).mulVec w.1 := by
                rw [dotProduct_comm, Matrix.mulVec_mulVec]
      have hTJ : (stdJ n).transpose * stdJ n = 1 := by
        rw [hJt n, Matrix.neg_mul, hJ2 n, neg_neg]
      rw [hT, hTJ, Matrix.one_mulVec, hy w.1]
      exact congr_arg (fun f : W →ₗ[ℝ] ℝ => f w) hα'
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    have hr_eq : Module.finrank ℝ (LinearMap.range φ) = Module.finrank ℝ W := by
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq]
    have hdim : Module.finrank ℝ (Fin n ⊕ Fin n → ℝ) = 2 * n := by
      simp [Fintype.card_sum]; ring
    omega
  · -- (3) Skew-symmetric odd-dim matrix has det = 0
    intro k A hA
    have h1 : A.det = (-A).det := by rw [← hA, Matrix.det_transpose]
    rw [Matrix.det_neg, Fintype.card_fin, Odd.neg_one_pow ⟨k, rfl⟩] at h1
    linarith
  · -- (4) Collective integrability count
    intro d k hk; omega
