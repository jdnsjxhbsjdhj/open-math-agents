import OMAStatements.S_mo_292288
import Mathlib

open OMA.S_mo_292288

theorem OMA.solution : type_of% @OMA.S_mo_292288.main := by
  have hinv : ∀ a : Fin 6 → ℝ, hodge2 (hodge2 a) = a := fun a => by
    funext i; fin_cases i <;> simp [hodge2]
  have hsa : ∀ a b : Fin 6 → ℝ, dot6 (hodge2 a) b = dot6 a (hodge2 b) := fun a b => by
    simp only [dot6, Fin.sum_univ_six, hodge2, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hsd_iff : ∀ a : Fin 6 → ℝ, a ∈ sdSub ↔ hodge2 a = a := fun a => by
    simp [sdSub, LinearMap.mem_ker, sub_eq_zero]
  have hasd_iff : ∀ a : Fin 6 → ℝ, a ∈ asdSub ↔ hodge2 a = -a := fun a => by
    simp [asdSub, LinearMap.mem_ker, add_eq_zero_iff_eq_neg]
  have hdisj : Disjoint sdSub asdSub := by
    rw [Submodule.disjoint_def]
    intro a ha hb
    rw [hsd_iff] at ha; rw [hasd_iff] at hb
    funext i
    have hi := congrFun (ha.symm.trans hb) i
    simp only [Pi.neg_apply] at hi
    change a i = 0
    linarith
  have hsup : sdSub ⊔ asdSub = ⊤ := by
    rw [eq_top_iff]
    intro F _
    let Fp := (1 / 2 : ℝ) • (F + hodge2 F)
    let Fm := (1 / 2 : ℝ) • (F - hodge2 F)
    have hFp : Fp ∈ sdSub := by
      rw [hsd_iff]; simp only [Fp, map_smul, map_add, hinv, add_comm]
    have hFm : Fm ∈ asdSub := by
      rw [hasd_iff]; simp only [Fm, map_smul, map_sub, hinv]; rw [← smul_neg, neg_sub]
    have hsum : F = Fp + Fm := by
      funext i; simp only [Fp, Fm, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    rw [hsum]
    exact Submodule.add_mem_sup hFp hFm
  have hdim_ge : ∀ (S : Submodule ℝ (Fin 6 → ℝ)) (v0 v1 v2 : Fin 6 → ℝ),
      v0 ∈ S → v1 ∈ S → v2 ∈ S →
      LinearIndependent ℝ ![v0, v1, v2] → 3 ≤ Module.finrank ℝ S := by
    intro S v0 v1 v2 h0 h1 h2 hli
    let w : Fin 3 → S := ![⟨v0, h0⟩, ⟨v1, h1⟩, ⟨v2, h2⟩]
    have hwli : LinearIndependent ℝ w := by
      refine LinearIndependent.of_comp S.subtype ?_
      have heq : S.subtype ∘ w = ![v0, v1, v2] := by funext i; fin_cases i <;> rfl
      rw [heq]; exact hli
    have hc := hwli.fintype_card_le_finrank
    simpa using hc
  have hdim_sd_ge : 3 ≤ Module.finrank ℝ sdSub := by
    refine hdim_ge sdSub ![1, 0, 0, 0, 0, 1] ![0, 1, 0, 0, -1, 0] ![0, 0, 1, 1, 0, 0]
      (by rw [hsd_iff]; funext i; fin_cases i <;> simp [hodge2])
      (by rw [hsd_iff]; funext i; fin_cases i <;> simp [hodge2])
      (by rw [hsd_iff]; funext i; fin_cases i <;> simp [hodge2]) ?_
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    have h2 := congrFun hc 2
    simp only [Fin.sum_univ_three, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
    intro i; fin_cases i
    · simpa using h0
    · simpa using h1
    · simpa using h2
  have hdim_asd_ge : 3 ≤ Module.finrank ℝ asdSub := by
    refine hdim_ge asdSub ![1, 0, 0, 0, 0, -1] ![0, 1, 0, 0, 1, 0] ![0, 0, 1, -1, 0, 0]
      (by rw [hasd_iff]; funext i; fin_cases i <;> simp [hodge2])
      (by rw [hasd_iff]; funext i; fin_cases i <;> simp [hodge2])
      (by rw [hasd_iff]; funext i; fin_cases i <;> simp [hodge2]) ?_
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    have h2 := congrFun hc 2
    simp only [Fin.sum_univ_three, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
    intro i; fin_cases i
    · simpa using h0
    · simpa using h1
    · simpa using h2
  have hdim_sum : Module.finrank ℝ sdSub + Module.finrank ℝ asdSub = 6 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq sdSub asdSub
    rw [hsup, hdisj.eq_bot, finrank_top, finrank_bot, add_zero, Module.finrank_fin_fun] at h
    exact h.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b
    exact ⟨hinv a, hsa a b, by rw [hsa, hinv]⟩
  · refine ⟨hsup, hdisj, ?_, by omega, by omega⟩
    intro a ha b hb
    rw [hsd_iff] at ha; rw [hasd_iff] at hb
    have h1 : dot6 a b = -dot6 a b := by
      calc dot6 a b = dot6 (hodge2 a) b := by rw [ha]
        _ = dot6 a (hodge2 b) := hsa a b
        _ = dot6 a (-b) := by rw [hb]
        _ = -dot6 a b := by simp [dot6, Finset.sum_neg_distrib]
    linarith
  · intro F
    dsimp only
    let Fp := (1 / 2 : ℝ) • (F + hodge2 F)
    let Fm := (1 / 2 : ℝ) • (F - hodge2 F)
    have hFp : Fp ∈ sdSub := by
      rw [hsd_iff]; simp only [Fp, map_smul, map_add, hinv, add_comm]
    have hFm : Fm ∈ asdSub := by
      rw [hasd_iff]; simp only [Fm, map_smul, map_sub, hinv]; rw [← smul_neg, neg_sub]
    have hsum : F = Fp + Fm := by
      funext i; simp only [Fp, Fm, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    have hnn : ∀ a : Fin 6 → ℝ, 0 ≤ dot6 a a := fun a =>
      Finset.sum_nonneg fun i _ => mul_self_nonneg (a i)
    have henergy : dot6 F F = dot6 Fp Fp + dot6 Fm Fm := by
      simp only [dot6, Fin.sum_univ_six, Fp, Fm, hodge2, LinearMap.coe_mk, AddHom.coe_mk,
        Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have htopo : dot6 F (hodge2 F) = dot6 Fp Fp - dot6 Fm Fm := by
      simp only [dot6, Fin.sum_univ_six, Fp, Fm, hodge2, LinearMap.coe_mk, AddHom.coe_mk,
        Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have hsd_eq_zero : ∀ a : Fin 6 → ℝ, dot6 a a = 0 → a = 0 := fun a ha => by
      funext i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (a j)).mp ha i (Finset.mem_univ i)
      exact mul_self_eq_zero.mp hi
    refine ⟨hsum, hFp, hFm, henergy, htopo, ?_, ?_⟩
    · rw [henergy, htopo, abs_le]
      constructor <;> linarith [hnn Fp, hnn Fm]
    · constructor
      · intro heq
        have hFp0 : dot6 Fp Fp = 0 := by linarith
        have hzero : Fp = 0 := hsd_eq_zero Fp hFp0
        funext i
        have hi := congrFun hzero i
        simp only [Fp, Pi.smul_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul] at hi
        change hodge2 F i = -F i
        linarith
      · intro hasd
        rw [hasd]
        simp [dot6, Finset.sum_neg_distrib]
  · intro k l b1 b2p gS
    unfold kmVdim
    exact ⟨by ring, by ring, by ring⟩
