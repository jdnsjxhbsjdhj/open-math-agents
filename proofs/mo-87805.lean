import OMAStatements.S_mo_87805
import Mathlib

namespace OMA_H_S
open OMA.S_mo_87805

lemma s2 : √5 ^ 2 = 5 := by simp
lemma inv_phi : goldenPhi⁻¹ = (√5 - 1) / 2 := by
  apply inv_eq_of_mul_eq_one_right
  unfold goldenPhi
  linarith [s2]
lemma mv (v : Fin 2 → ℝ) : catMatR.mulVec v = ![2 * v 0 + v 1, v 0 + v 1] := by
  ext i; fin_cases i <;> simp [catMatR, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
lemma ep : catMatR.mulVec vecPlus = lamPlus • vecPlus := by
  rw [mv]; ext i; fin_cases i <;> simp [vecPlus, goldenPhi, lamPlus] <;> linarith [s2]
lemma emn : catMatR.mulVec vecMinus = lamMinus • vecMinus := by
  rw [mv]; ext i; fin_cases i <;> simp [vecMinus, inv_phi, lamMinus] <;> linarith [s2]
lemma inj (p : Fin 2 → ℝ) {x : ℝ} (h : Irrational x) :
    Function.Injective (fun s : ℝ => toTorus2 (p + s • ![x, 1])) := by
  intro a b e
  simp only [toTorus2, Prod.mk.injEq, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at e
  obtain ⟨⟨m, hm⟩, n, hn⟩ := e
  simp at hm hn
  by_cases hz : n = 0
  · subst hz; simp at hn; linarith
  · exact ((h.intCast_mul hz).ne_int m (by rw [hn, hm]; ring)).elim
end OMA_H_S

open OMA.S_mo_87805 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_87805.main := by
  have hs := OMA_H_S.s2
  have h0 := Real.sqrt_nonneg 5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, by decide, by decide⟩ <;> simp [catMat]
  · intro t
    simp [catMatR, Matrix.det_fin_two]; ring
  · rw [Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (Eq.ge (by compute_degree!))
      (by compute_degree!)]
    refine Multiset.eq_zero_of_forall_notMem fun x hx => ?_
    simp at hx
    exact (by norm_num : ¬IsSquare (5 : ℚ)) ⟨2 * x - 3, by linear_combination -4 * hx.2⟩
  · refine ⟨by simp [catMat, Matrix.det_fin_two], fun v => ⟨![v 1, v 0 - v 1], ?_⟩⟩
    ext i; fin_cases i <;> simp [catMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · refine ⟨?_, ep, emn, Matrix.linearIndependent_rows_of_det_ne_zero
      (A := !![goldenPhi, 1; -goldenPhi⁻¹, 1]) (ne_of_gt ?_)⟩
    · rw [inv_phi]; unfold lamPlus lamMinus goldenPhi; and_intros <;> nlinarith
    · simp; unfold goldenPhi; positivity
  · refine ⟨?_, ?_, fun p => ?_, fun p => ?_, map_zero _, fun v => ?_⟩
    iterate 2 (dsimp [catTorus, catTorusInv]; fun_prop)
    all_goals ext <;> simp [catTorus, catTorusInv, toTorus2, catMatR, two_mul] <;> abel
  · refine fun p t => ⟨?_, ?_, inj p Real.goldenRatio_irrational.inv.neg,
      inj p Real.goldenRatio_irrational⟩ <;>
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, ep, emn, smul_smul, mul_comm]
  · intro v hv
    constructor
    · rintro ⟨c, -, h⟩
      rw [mv] at h; simp [funext_iff] at h hv
      have : (v 0 - goldenPhi * v 1) * (v 0 + goldenPhi⁻¹ * v 1) = 0 := by
        rw [inv_phi]; unfold goldenPhi
        linear_combination v 0 * h.2 - v 1 * h.1 - v 1 ^ 2 / 4 * hs
      refine ⟨v 1, fun h1 => hv (by simpa [h1] using h.2) h1, ?_⟩
      rcases mul_eq_zero.1 this with e | e <;> [left; right] <;> ext i <;> fin_cases i <;>
        simp [vecPlus, vecMinus] <;> linarith
    · rintro ⟨a, -, rfl | rfl⟩ <;> simp only [Matrix.mulVec_smul, ep, emn] <;>
        exact ⟨_, by simp only [lamPlus, lamMinus]; nlinarith, smul_comm _ _ _⟩
  · intro v h
    rw [mv] at h; simp [funext_iff] at h ⊢
    obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := h <;> constructor <;> linarith
  · simp [catMat, Matrix.det_fin_two]
