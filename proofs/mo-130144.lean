import OMAStatements.S_mo_130144

namespace OMA.P_mo_130144

open OMA.S_mo_130144

universe u

variable {k K L ι : Type u} [Field k] [Field K] [Field L] [Algebra k K] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
  (v : ι → Valuation L (WithZero (Multiplicative ℤ))) (D : ι → ℤ)

include K in
lemma sec_le (m : ℕ) {f : L} (hf : f ∈ sections k v D m) : f ∈ sections K v D m := by
  intro i hi
  refine hf i fun a => ?_
  rw [IsScalarTower.algebraMap_apply k K L]
  exact hi _

lemma field_le (m : ℕ) :
    imageField k (sections k v D m) ≤ (imageField K (sections K v D m)).restrictScalars k := by
  refine IntermediateField.adjoin_le_iff.2 ?_
  rintro x ⟨s, hs, t, ht, h0, rfl⟩
  exact IntermediateField.subset_adjoin K _ ⟨s, sec_le (K := K) v D m hs, t, sec_le (K := K) v D m ht, h0, rfl⟩

lemma easy (m : ℕ) :
    imageDim k (sections k v D m) ≤ Algebra.trdeg k K + imageDim K (sections K v D m) := by
  have h1 : Algebra.trdeg k K + Algebra.trdeg K (imageField K (sections K v D m)) =
      Algebra.trdeg k (imageField K (sections K v D m)) := trdeg_add_eq k K
  rw [imageDim, imageDim, h1]
  exact trdeg_le_of_injective (IntermediateField.inclusion (field_le (K := K) v D m))
    (IntermediateField.inclusion_injective _)

theorem main : type_of% @OMA.S_mo_130144.main := by
  intro k K L ι _ _ _ _ _ _ _ v D hfin
  refine ⟨fun m => easy (K := K) v D m, ?_, ?_⟩
  · rintro ⟨m, hm, hne, hd⟩
    refine ⟨m, hm, ?_, ?_⟩
    · obtain ⟨f, hf, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      exact (Submodule.ne_bot_iff _).2 ⟨f, sec_le (K := K) v D m hf, h0⟩
    · have h1 := easy (k := k) (K := K) v D m
      have h2 : Algebra.trdeg k K + Algebra.trdeg K L = Algebra.trdeg k L := trdeg_add_eq k K
      have h3 : Algebra.trdeg k K < Cardinal.aleph0 := lt_of_le_of_lt (by rw [← h2]; exact le_self_add) hfin
      rw [hd, ← h2, add_comm, add_comm (Algebra.trdeg k K), Cardinal.add_le_add_iff_of_lt_aleph0 h3] at h1
      refine le_antisymm ?_ h1
      exact trdeg_le_of_injective (imageField K (sections K v D m)).val Subtype.val_injective
  · intro m h
    have h1 := field_le (k := k) (K := K) v D m
    rw [h] at h1
    exact top_unique fun x _ => h1 (show x ∈ (⊤ : IntermediateField k L) from trivial)

end OMA.P_mo_130144

theorem OMA.solution : type_of% @OMA.S_mo_130144.main := by
  exact OMA.P_mo_130144.main
