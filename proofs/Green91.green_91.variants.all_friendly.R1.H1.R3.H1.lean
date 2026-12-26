import OMAReductions.R_Green91_green_91_variants_all_friendly_R1_H1_R3
import Mathlib

-- Credit: @bigdegenenergy

section

open scoped Classical symmDiff
open Finset Green91

private def g91sw {n : ℕ} (s : Finset (Fin n)) :=
  (symmDiff_left_involutive ((⊤ : SimpleGraph Prop).comap (· ∈ s))).toPerm _

private lemma g91fr0 {n : ℕ} (K : SimpleGraph (Fin n)) (v) :
    friendliness K ∅ v = K.degree v := by
  simp [friendliness, ← SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.neighborFinset_eq_filter]

private lemma g91frp {n : ℕ} (e : Equiv.Perm (Fin n)) (K A v) :
    friendliness K A v = friendliness (K.comap e.symm) (A.map e.toEmbedding) (e v) := by
  unfold friendliness
  congr 2 <;> exact card_bijective e e.bijective fun w => by simp

private lemma g91C {n : ℕ} {P : Fin n → Prop} [DecidablePred P] {X : Finset (Fin n)}
    (h : ∀ w, P w ↔ w ∈ X) : #{w | P w} = #X := by
  congr 1; ext; simp [h]

private lemma g91key {m : ℕ} (s t : Finset (Fin (2 * m))) (hs : #s = m) (ht : #t = m) (G v) :
    friendliness G t v = friendliness (g91sw s G) (s ∆ t) v +
      if v ∈ s ∆ t then 2 * (#(t ∩ s) : ℤ) - m else m - 2 * (#(t ∩ s) : ℤ) := by
  have h : friendliness G t v - friendliness (g91sw s G) (s ∆ t) v =
      (#{w | ¬(w ∈ s ↔ v ∈ s) ∧ (w ∈ t ↔ v ∈ t)} : ℤ) - #{w | ¬(w ∈ s ↔ v ∈ s) ∧ ¬(w ∈ t ↔ v ∈ t)} := by
    simp only [friendliness, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, ← sum_sub_distrib]
    refine sum_congr rfl fun w _ => ?_
    by_cases G.Adj v w <;> by_cases v ∈ s <;> by_cases w ∈ s <;> by_cases v ∈ t <;>
      by_cases w ∈ t <;> simp [g91sw, symmDiff_def, *]
  have := card_sdiff_add_card_inter s t
  have := card_sdiff_add_card_inter t s
  have := card_union_add_card_inter s t
  have := card_compl (s ∪ t)
  have := Fintype.card_fin (2 * m)
  have := congrArg card (inter_comm s t)
  (by_cases hvs : v ∈ s <;> by_cases hvt : v ∈ t) <;>
    [rw [g91C (X := t \ s), g91C (X := (s ∪ t)ᶜ)] at h;
      rw [g91C (X := (s ∪ t)ᶜ), g91C (X := t \ s)] at h;
      rw [g91C (X := t ∩ s), g91C (X := s \ t)] at h;
      rw [g91C (X := s \ t), g91C (X := t ∩ s)] at h]
  all_goals first
    | (intro w; simp [hvs, hvt] <;> tauto)
    | (simp [hvs, hvt, mem_symmDiff]; omega)

theorem OMA.solution : OMA.R_Green91_green_91_variants_all_friendly_R1_H1_R3.H1 := by
  intro m r s t hs ht
  obtain ⟨e, he⟩ := Equiv.Perm.exists_map_finset_eq (s ∆ t) {u | u.1 < 2 * (m - #(t ∩ s))} (by
    rw [Fin.card_filter_val_lt, Finset.symmDiff_def, card_union_of_disjoint disjoint_sdiff_sdiff,
      card_sdiff, card_sdiff, inter_comm]
    omega)
  refine card_bijective _ ((g91sw s).trans e.simpleGraph).bijective fun G => ?_
  simp only [mem_filter_univ, Equiv.trans_apply, Equiv.simpleGraph_apply]
  refine and_congr (e.forall_congr fun v => ?_) (e.forall_congr fun v => ?_)
  · rw [← g91fr0, g91key s s hs hs, g91frp e (g91sw s G)]
    simp [hs]
    omega
  · have := Finset.ext_iff.mp he (e v)
    simp at this
    rw [g91key s t hs ht, g91frp e (g91sw s G), he]
    simp [this]

end
