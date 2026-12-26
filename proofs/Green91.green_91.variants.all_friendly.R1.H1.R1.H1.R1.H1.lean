import OMAReductions.R_Green91_green_91_variants_all_friendly_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

section

open Finset Green91 symmDiff Classical

theorem fr_empty {n} (K : SimpleGraph (Fin n)) (v) : friendliness K ∅ v = K.degree v := by
  simp [friendliness, ← SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.neighborFinset_eq_filter]

theorem fr_side {n} (X : Finset (Fin n)) (v) :
    #{w | w ∈ X ↔ v ∈ X} = if v ∈ X then #X else n - #X := by
  split_ifs with h <;> simp [h, filter_not, card_univ_sdiff]

theorem fr_key {n} (G : SimpleGraph (Fin n)) (s t : Finset (Fin n)) (v) :
    friendliness G t v - friendliness (G ∆ .comap (· ∈ s) ⊤) (s ∆ t) v =
      #{w | w ∈ t ↔ v ∈ t} - #{w | w ∈ s ∆ t ↔ v ∈ s ∆ t} := by
  unfold friendliness
  push_cast [card_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun w _ => ?_
  by_cases G.Adj v w <;> by_cases v ∈ s <;> by_cases w ∈ s <;> by_cases v ∈ t <;>
    by_cases w ∈ t <;> simp [*, symmDiff_def]

theorem fr_tr {n} (e : Equiv.Perm (Fin n)) (K : SimpleGraph (Fin n)) (A v) :
    friendliness K A v = friendliness (e.simpleGraph K) (A.map e.toEmbedding) (e v) := by
  unfold friendliness
  congr 2 <;> apply card_bijective e e.bijective <;> simp

theorem OMA.solution : OMA.R_Green91_green_91_variants_all_friendly_R1_H1_R1_H1_R1.H1 := by
  intro m r s t hs ht
  have hD : #(s ∆ t) + 2 * #(t ∩ s) = 2 * m := by
    have := card_sdiff_add_card_inter t s
    have := card_sdiff_add_card_inter s t
    rw [inter_comm] at this
    rw [Finset.symmDiff_def, card_union_of_disjoint disjoint_sdiff_sdiff]
    omega
  obtain ⟨e, he⟩ := Equiv.Perm.exists_map_finset_eq (s ∆ t)
    {u : Fin (2 * m) | u.1 < 2 * (m - #(t ∩ s))} (by rw [Fin.card_filter_val_lt]; omega)
  refine card_bijective (fun G => e.simpleGraph (G ∆ .comap (· ∈ s) ⊤))
    (e.simpleGraph.bijective.comp (symmDiff_left_involutive _).bijective) fun G => ?_
  simp only [mem_filter, mem_univ, true_and]
  refine and_congr (e.forall_congr fun v => ?_) (e.forall_congr fun v => ?_)
  · have := fr_key G s s v
    simp [fr_side, hs] at this
    rw [← fr_empty, ← map_empty e.toEmbedding, ← fr_tr]
    split_ifs at this <;> omega
  · have := fr_key G s t v
    have hv : v ∈ s ∆ t ↔ (e v).1 < 2 * (m - #(t ∩ s)) := by
      rw [← mem_map' e.toEmbedding, he]; simp
    rw [fr_side, fr_side, ht] at this
    simp only [hv] at this
    rw [← he, ← fr_tr]
    split_ifs at * <;> omega

end
