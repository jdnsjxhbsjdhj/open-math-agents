import OMAStatements.S_mo_484773
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_484773

lemma H_apply (v : ℤ →₀ ℂ) (n : ℤ) : opH v n = 2 * (n : ℂ) * v n := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, Finsupp.add_apply, hf, hg, Finsupp.add_apply]; ring
  | single m c =>
    simp only [opH, Finsupp.linearCombination_single, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    split_ifs with h
    · subst h; ring
    · simp

lemma E_apply (s : ℂ) (v : ℤ →₀ ℂ) (n : ℤ) :
    opE s v n = ((s + 1) / 2 + (n - 1)) * v (n - 1) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, Finsupp.add_apply, hf, hg, Finsupp.add_apply]; ring
  | single m c =>
    simp only [opE, Finsupp.linearCombination_single, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    by_cases h : m = n - 1
    · subst h; simp; ring
    · rw [if_neg h, if_neg (by omega)]; simp

lemma F_apply (s : ℂ) (v : ℤ →₀ ℂ) (n : ℤ) :
    opF s v n = ((s + 1) / 2 - (n + 1)) * v (n + 1) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, Finsupp.add_apply, hf, hg, Finsupp.add_apply]; ring
  | single m c =>
    simp only [opF, Finsupp.linearCombination_single, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    by_cases h : m = n + 1
    · subst h; simp; ring
    · rw [if_neg h, if_neg (by omega)]; simp

lemma mem_N (v : ℤ →₀ ℂ) : v ∈ Ndisc ↔ v 0 = 0 := by
  simp [Ndisc]

lemma rels (s : ℂ) :
      opH ∘ₗ opE s - opE s ∘ₗ opH = (2 : ℂ) • opE s ∧
      opH ∘ₗ opF s - opF s ∘ₗ opH = (-2 : ℂ) • opF s ∧
      opE s ∘ₗ opF s - opF s ∘ₗ opE s = opH ∧
      opH ∘ₗ opH + (2 : ℂ) • (opE s ∘ₗ opF s + opF s ∘ₗ opE s) = (s ^ 2 - 1) • LinearMap.id := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · refine LinearMap.ext fun v => Finsupp.ext fun n => ?_
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.id_apply, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      H_apply, E_apply, F_apply, sub_add_cancel, add_sub_cancel_right]
    push_cast
    ring

lemma allN (v : ℤ →₀ ℂ) : opH v ∈ Ndisc ∧ opE 1 v ∈ Ndisc ∧ opF 1 v ∈ Ndisc := by
  simp only [mem_N, H_apply, E_apply, F_apply]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

lemma kills : opH (Finsupp.single 0 1) = 0 ∧ opE (-1) (Finsupp.single 0 1) = 0 ∧
    opF (-1) (Finsupp.single 0 1) = 0 := by
  simp [opH, opE, opF]

end OMA_Helpers

open OMA.S_mo_484773 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_484773.main := by
  refine ⟨rels, ⟨fun v _ => allN v, allN, ?_⟩, ⟨?_, kills, ?_⟩⟩
  · rintro ⟨W, hW, hc⟩
    have hd := Submodule.disjoint_def.1 hc.disjoint
    obtain ⟨x, hx, w, hw, hxw⟩ := Submodule.mem_sup.1
      (hc.sup_eq_top ▸ Submodule.mem_top : (Finsupp.single (0 : ℤ) (1 : ℂ)) ∈ Ndisc ⊔ W)
    have h0 : w 0 = 1 := by
      have := DFunLike.congr_fun hxw 0
      rw [Finsupp.add_apply, (mem_N x).1 hx] at this
      simpa using this
    have hE := hd _ (allN w).2.1 (hW w hw).2.1
    have := DFunLike.congr_fun hE 1
    rw [E_apply] at this
    norm_num [h0] at this
  · intro v hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
    simp only [map_smul, kills.1, kills.2.1, kills.2.2, smul_zero, Submodule.zero_mem, and_self]
  · rintro ⟨W, hW, hc⟩
    have hd := Submodule.disjoint_def.1 hc.disjoint
    obtain ⟨x, hx, w, hw, hxw⟩ := Submodule.mem_sup.1
      (hc.sup_eq_top ▸ Submodule.mem_top : (Finsupp.single (1 : ℤ) (1 : ℂ)) ∈ Ntriv ⊔ W)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    have h1 : opF (-1) w = - Finsupp.single 0 1 := by
      have h2 := congrArg (opF (-1)) hxw
      rw [map_add, map_smul, kills.2.2, smul_zero, zero_add] at h2
      rw [h2]
      simp [opF]
    have h3 := (hW w hw).2.2
    rw [h1] at h3
    have h4 := hd _ (Submodule.mem_span_singleton_self _) (by simpa using W.neg_mem h3)
    simp at h4
