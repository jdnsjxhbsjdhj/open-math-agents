import OMAStatements.S_mo_232763
import Mathlib

namespace OMA_Helpers
open Filter Topology OMA.S_mo_232763

noncomputable def val (n : ℕ) : analyticGerms n →+* ℂ where
  toFun g := Germ.value g.1
  map_zero' := rfl
  map_one' := rfl
  map_add' := by
    rintro ⟨_, f, hf, rfl⟩ ⟨_, g, hg, rfl⟩
    rfl
  map_mul' := by
    rintro ⟨_, f, hf, rfl⟩ ⟨_, g, hg, rfl⟩
    rfl

lemma val_const (n : ℕ) (c : ℂ) : val n (constGerm n c) = c := rfl

lemma unit_iff (n : ℕ) (g : analyticGerms n) : IsUnit g ↔ val n g ≠ 0 := by
  constructor
  · intro h
    exact (h.map (val n)).ne_zero
  · obtain ⟨_, f, hf, rfl⟩ := g
    intro h
    have h0 : f 0 ≠ 0 := h
    refine IsUnit.of_mul_eq_one ⟨((f⁻¹ : (Fin n → ℂ) → ℂ) : Germ (𝓝 (0 : Fin n → ℂ)) ℂ),
      f⁻¹, hf.inv h0, rfl⟩ ?_
    apply Subtype.ext
    refine Germ.coe_eq.mpr ?_
    filter_upwards [hf.continuousAt.eventually_ne h0] with x hx
    exact mul_inv_cancel₀ hx

lemma isLocal (n : ℕ) : IsLocalRing (analyticGerms n) := by
  haveI : Nontrivial (analyticGerms n) := (val n).domain_nontrivial
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  rw [unit_iff, unit_iff, map_sub, map_one]
  by_cases h : val n a = 0
  · right; simp [h]
  · exact Or.inl h

end OMA_Helpers

open OMA_Helpers OMA.S_mo_232763 in
theorem OMA.solution : type_of% @OMA.S_mo_232763.main := by
  intro n
  haveI := isLocal n
  refine ⟨isLocal n, unit_iff n, fun I hI => ?_⟩
  haveI : Nontrivial (analyticGerms n ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  refine ⟨IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective, ?_⟩
  intro a
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective a
  refine ⟨val n g, ?_, ?_⟩
  · intro hu
    rw [← map_sub] at hu
    obtain ⟨b, hb⟩ := hu.exists_right_inv
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_mul, ← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq] at hb
    refine hI (Ideal.eq_top_of_isUnit_mem I hb ?_)
    rw [unit_iff]
    simp [val_const]
  · intro c hc
    by_contra hne
    apply hc
    rw [← map_sub]
    refine IsUnit.map _ ?_
    rw [unit_iff, map_sub, val_const]
    exact sub_ne_zero.mpr (Ne.symm hne)
