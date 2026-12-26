import OMAStatements.S_mo_167408
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_167408 Configuration

variable {F : Type} [Field F]

lemma inc_iff (P L : Pt F) : Inc P L ↔ P ∈ L := by
  have h := Projectivization.orthogonal_mk P.rep_nonzero L.rep_nonzero
  rw [P.mk_rep, L.mk_rep] at h
  exact h.symm

lemma card_pt [Fintype F] : Nat.card (Pt F) = Fintype.card F ^ 2 + Fintype.card F + 1 := by
  rw [Projectivization.card_of_finrank F (Fin 3 → F) (n := 3) (by simp)]
  simp [Finset.sum_range_succ]
  ring

lemma count [Fintype F] (P : Pt F) :
    Nat.card {L : Pt F // P ∈ L} = Fintype.card F + 1 := by
  classical
  haveI : Fintype (Pt F) := Fintype.ofFinite _
  have h1 := ProjectivePlane.card_points (Pt F) (Pt F)
  have h2 := ProjectivePlane.lineCount_eq (Pt F) P
  have h3 := card_pt (F := F)
  rw [Nat.card_eq_fintype_card, h1] at h3
  have h4 : ProjectivePlane.order (Pt F) (Pt F) = Fintype.card F := by
    rcases lt_trichotomy (ProjectivePlane.order (Pt F) (Pt F)) (Fintype.card F) with h | h | h
    · nlinarith
    · exact h
    · nlinarith
  rw [h4] at h2
  exact h2

lemma card_flag [Fintype F] : Nat.card (Flag F) =
    (Fintype.card F ^ 2 + Fintype.card F + 1) * (Fintype.card F + 1) := by
  haveI : Fintype (Pt F) := Fintype.ofFinite _
  have e1 : Flag F ≃ {e : Pt F × Pt F // e.1 ∈ e.2} :=
    Equiv.subtypeEquivRight (fun e : Pt F × Pt F => inc_iff e.1 e.2)
  have e2 : {e : Pt F × Pt F // e.1 ∈ e.2} ≃ Σ P : Pt F, {L : Pt F // P ∈ L} :=
    Equiv.subtypeProdEquivSigmaSubtype (fun P L : Pt F => P ∈ L)
  rw [Nat.card_congr (e1.trans e2), Nat.card_sigma]
  simp only [count, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [← Nat.card_eq_fintype_card, card_pt]

lemma edge_mem {P L : Pt F} (h : P ∈ L) :
    Finsupp.single (Sum.inr L) (1 : ℚ) - Finsupp.single (Sum.inl P) 1 ∈
      LinearMap.range (bd F) :=
  ⟨Finsupp.single ⟨(P, L), (inc_iff P L).2 h⟩ 1, by simp [bd]⟩

lemma pt_mem (P Q : Pt F) :
    Finsupp.single (Sum.inl P) (1 : ℚ) - Finsupp.single (Sum.inl Q) 1 ∈
      LinearMap.range (bd F) := by
  classical
  by_cases h : P = Q
  · simp [h]
  · have h1 := edge_mem (F := F) (Projectivization.orthogonal_cross_left h)
    have h2 := edge_mem (F := F) (Projectivization.orthogonal_cross_right h)
    have := sub_mem h2 h1
    rwa [sub_sub_sub_cancel_left] at this

lemma vert_mem [Fintype F] (Q : Pt F) (x : Pt F ⊕ Pt F) :
    Finsupp.single x (1 : ℚ) - Finsupp.single (Sum.inl Q) 1 ∈ LinearMap.range (bd F) := by
  rcases x with P | L
  · exact pt_mem P Q
  · have h := count L
    obtain ⟨P, hP⟩ : Nonempty {P : Pt F // L ∈ P} := by
      by_contra hn
      rw [not_nonempty_iff] at hn
      simp at h
    have := add_mem (edge_mem (F := F) (Projectivization.orthogonal_comm.1 hP)) (pt_mem P Q)
    rwa [sub_add_sub_cancel] at this

lemma range_eq [Fintype F] (Q : Pt F) : LinearMap.range (bd F) = LinearMap.ker (aug F) := by
  apply le_antisymm
  · rw [LinearMap.range_le_ker_iff]
    ext e
    simp [bd, aug]
  · intro v hv
    have key : ∀ v : Pt F ⊕ Pt F →₀ ℚ,
        v - aug F v • Finsupp.single (Sum.inl Q) (1 : ℚ) ∈ LinearMap.range (bd F) := by
      intro v
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add f g hf hg =>
        have := add_mem hf hg
        rwa [← add_sub_add_comm, ← add_smul, ← map_add] at this
      | single x c =>
        have := Submodule.smul_mem _ c (vert_mem Q x)
        rw [smul_sub] at this
        simpa [aug] using this
    have := key v
    rwa [LinearMap.mem_ker.1 hv, zero_smul, sub_zero] at this

end OMA_Helpers

open OMA.S_mo_167408 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_167408.main := by
  intro F _ _
  have hp : 0 < Nat.card (Pt F) := by rw [card_pt]; omega
  obtain ⟨Q⟩ := (Nat.card_pos_iff.1 hp).1
  have hr := range_eq Q
  refine ⟨card_pt, card_flag, hr, ?_⟩
  haveI : Fintype (Pt F) := Fintype.ofFinite _
  haveI : Fintype (Flag F) := Fintype.ofFinite _
  have h1 := LinearMap.finrank_range_add_finrank_ker (bd F)
  have h2 := LinearMap.finrank_range_add_finrank_ker (aug F)
  have hs : LinearMap.range (aug F) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro c
    exact ⟨Finsupp.single (Sum.inl Q) c, by simp [aug]⟩
  rw [hr, Module.finrank_finsupp_self, ← Nat.card_eq_fintype_card, card_flag] at h1
  rw [hs, finrank_top, Module.finrank_self, Module.finrank_finsupp_self, Fintype.card_sum,
    ← Nat.card_eq_fintype_card, card_pt] at h2
  nlinarith
