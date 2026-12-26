import OMAStatements.S_mo_402858
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_402858

theorem russell_not : ¬ IsSetClass russell := by
  rintro ⟨x, hx⟩
  have h : x ∈ toClass x ↔ x ∈ russell := by rw [hx]
  have h' : x ∈ x ↔ x ∉ x := h
  tauto

theorem russell_univ : russell = Set.univ := by
  ext x
  exact ⟨fun _ => trivial, fun _ => ZFSet.mem_irrefl x⟩

theorem empty_iff (A : Set ZFSet.{0}) : ¬ IsSetClass A ↔ singletonClass A = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  exact ⟨fun h x hx => h ⟨x, hx⟩, fun h ⟨x, hx⟩ => h x hx⟩

end OMA_Helpers

open OMA.S_mo_402858 in
theorem OMA.solution : type_of% @OMA.S_mo_402858.main := by
  refine ⟨fun A => ⟨fun ⟨_, x, hx, _⟩ => ⟨x, hx⟩, fun ⟨x, hx⟩ => ⟨Set.univ, x, hx, trivial⟩⟩,
    OMA_Helpers.russell_not, fun B ⟨x, hx, _⟩ => OMA_Helpers.russell_not ⟨x, hx⟩,
    ⟨_, rfl⟩, (OMA_Helpers.empty_iff _).1 OMA_Helpers.russell_not,
    OMA_Helpers.empty_iff, fun x => ?_, OMA_Helpers.russell_univ,
    OMA_Helpers.russell_univ ▸ OMA_Helpers.russell_not⟩
  ext y
  constructor
  · intro h
    have h' : toClass y = toClass x := h
    exact ZFSet.ext fun z => Set.ext_iff.1 h' z
  · intro h
    have h' : y = x := h
    subst h'
    exact rfl
