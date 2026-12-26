import OMAStatements.S_mo_278984
import Mathlib

section

open OMA.S_mo_278984

variable {X : Type} [TopologicalSpace X]

lemma lc_con {A : Set X} (h : IsLocallyClosed A) : isConstructible A := ⟨{A}, by simpa, by simp⟩

lemma con_ui {A B : Set X} :
    isConstructible A → isConstructible B → isConstructible (A ∪ B) ∧ isConstructible (A ∩ B) := by
  rintro ⟨S, hS, rfl⟩ ⟨T, hT, rfl⟩
  classical
  exact ⟨⟨S ∪ T, by simp_all [or_imp], (Finset.set_biUnion_union ..).symm⟩, Finset.image₂ (· ∩ ·) S T,
    Finset.forall_mem_image₂.2 fun a ha b hb => (hS a ha).inter (hT b hb), by ext; aesop⟩

lemma con_compl {Z : Set X} : isConstructible Z → isConstructible Zᶜ := by
  rintro ⟨S, hS, rfl⟩
  classical
  induction S using Finset.induction_on with
  | empty => simpa using lc_con (isOpen_univ (X := X)).isLocallyClosed
  | @insert a S _ ih =>
    obtain ⟨U, F, hU, hF, rfl⟩ := hS a (by simp)
    simpa [Set.compl_inter] using (con_ui (con_ui (lc_con hU.isClosed_compl.isLocallyClosed)
      (lc_con hF.isOpen_compl.isLocallyClosed)).1 (ih (by simp_all))).2

theorem OMA.solution : type_of% @OMA.S_mo_278984.main := by
  refine ⟨?_, fun X _ _ _ => con_ui, fun X _ _ => con_compl, fun _ _ _ _ _ hneg hadd _ _ =>
    ⟨fun h m hm => hm.trans h, by ext; exact Set.subset_inter_iff, fun m1 m2 h1 h2 =>
      ⟨(hadd ..).trans (Set.union_subset_union h1 h2), add_eq_zero_iff_eq_neg'.trans
        (iff_self_and.2 fun h => Set.subset_inter h1 (hneg m1 ▸ h ▸ h2))⟩⟩, ?_⟩
  · rintro X _ _ ⟨U, F, hU, hF, rfl⟩
    exact ⟨lc_con ⟨U, F, hU, hF, rfl⟩, U, F, hU, hF, rfl, by simpa [Set.preimage] using hF.preimage_val (s := U)⟩
  · let _ := chainTop3
    constructor
    · rw [Set.insert_eq]
      refine (con_ui (lc_con (IsOpen.isLocallyClosed ?_)) (lc_con (IsClosed.isLocallyClosed ⟨?_⟩))).1
      exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl (Set.ext (by decide))))]
    · rintro ⟨U, F, hU, ⟨hF⟩, h⟩
      rcases hU with rfl|rfl|rfl|rfl <;> rcases hF with e|e|e|e <;> rw [compl_eq_comm] at e <;>
        subst e <;> simp [Set.ext_iff, Fin.forall_fin_succ] at h

end
