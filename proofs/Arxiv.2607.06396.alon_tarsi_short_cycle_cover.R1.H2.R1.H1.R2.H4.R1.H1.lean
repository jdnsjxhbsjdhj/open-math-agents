import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1
import Mathlib

/-!
A balanced family of Petersen covers pulls back to even edge sets under the colouring.
Averaging gives a row of cost at most seven fifths of the edge count.
-/

-- Credit: @bigdegenenergy

open Finset SimpleGraph
open Arxiv.«2607.06396»

namespace OMA.P_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H1

open OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1

private def petersenEdges : Finset (Sym2 (Fin 10)) :=
  {s(0,1), s(1,2), s(2,3), s(3,4), s(0,4), s(0,5), s(1,6), s(2,7), s(3,8), s(4,9),
   s(5,7), s(7,9), s(6,9), s(6,8), s(5,8)}

-- Each row covers the Petersen graph by four even edge sets.
private def certificate : Fin 10 → Fin 4 → Finset (Sym2 (Fin 10)) :=
  ![
    ![{s(0,1), s(1,2), s(2,3), s(3,4), s(4,0)},
      {s(0,4), s(4,9), s(9,7), s(7,5), s(5,0)},
      {s(1,2), s(2,7), s(7,5), s(5,8), s(8,6), s(6,1)},
      {s(3,4), s(4,9), s(9,6), s(6,8), s(8,3)}],
    ![{s(0,1), s(1,2), s(2,3), s(3,4), s(4,0)},
      {s(0,4), s(4,9), s(9,6), s(6,8), s(8,5), s(5,0)},
      {s(1,2), s(2,7), s(7,9), s(9,6), s(6,1)},
      {s(2,3), s(3,8), s(8,5), s(5,7), s(7,2)}],
    ![{s(0,1), s(1,2), s(2,3), s(3,8), s(8,5), s(5,0)},
      {s(0,1), s(1,6), s(6,9), s(9,4), s(4,0)},
      {s(2,3), s(3,4), s(4,9), s(9,7), s(7,2)},
      {s(5,7), s(7,9), s(9,6), s(6,8), s(8,5)}],
    ![{s(0,1), s(1,2), s(2,7), s(7,5), s(5,0)},
      {s(0,1), s(1,6), s(6,9), s(9,4), s(4,0)},
      {s(0,4), s(4,3), s(3,8), s(8,5), s(5,0)},
      {s(2,3), s(3,8), s(8,6), s(6,9), s(9,7), s(7,2)}],
    ![{s(0,1), s(1,2), s(2,7), s(7,5), s(5,0)},
      {s(0,1), s(1,6), s(6,9), s(9,4), s(4,0)},
      {s(1,2), s(2,3), s(3,8), s(8,6), s(6,1)},
      {s(3,4), s(4,9), s(9,7), s(7,5), s(5,8), s(8,3)}],
    ![{s(0,1), s(1,2), s(2,7), s(7,5), s(5,0)},
      {s(0,1), s(1,6), s(6,8), s(8,3), s(3,4), s(4,0)},
      {s(2,3), s(3,4), s(4,9), s(9,7), s(7,2)},
      {s(5,7), s(7,9), s(9,6), s(6,8), s(8,5)}],
    ![{s(0,1), s(1,2), s(2,7), s(7,9), s(9,4), s(4,0)},
      {s(0,4), s(4,3), s(3,8), s(8,5), s(5,0)},
      {s(1,2), s(2,3), s(3,8), s(8,6), s(6,1)},
      {s(5,7), s(7,9), s(9,6), s(6,8), s(8,5)}],
    ![{s(0,1), s(1,6), s(6,9), s(9,7), s(7,5), s(5,0)},
      {s(0,4), s(4,3), s(3,8), s(8,5), s(5,0)},
      {s(1,2), s(2,3), s(3,8), s(8,6), s(6,1)},
      {s(2,3), s(3,4), s(4,9), s(9,7), s(7,2)}],
    ![{s(0,1), s(1,6), s(6,8), s(8,5), s(5,0)},
      {s(0,4), s(4,3), s(3,2), s(2,7), s(7,5), s(5,0)},
      {s(1,2), s(2,7), s(7,9), s(9,6), s(6,1)},
      {s(3,4), s(4,9), s(9,6), s(6,8), s(8,3)}],
    ![{s(0,1), s(1,6), s(6,8), s(8,5), s(5,0)},
      {s(0,4), s(4,9), s(9,7), s(7,5), s(5,0)},
      {s(1,2), s(2,3), s(3,4), s(4,9), s(9,6), s(6,1)},
      {s(2,3), s(3,8), s(8,5), s(5,7), s(7,2)}]
  ]

private theorem certificate_subset (i : Fin 10) :
    ∀ j : Fin 4, certificate i j ⊆ petersenEdges := by
  fin_cases i <;> decide +kernel

private theorem star_card (w : Fin 10) :
    (petersenEdges.filter (w ∈ ·)).card = 3 := by
  fin_cases w <;> decide +kernel

private theorem certificate_even (i : Fin 10) :
    ∀ (j : Fin 4) (w : Fin 10), ((certificate i j).filter (w ∈ ·)).card % 2 = 0 := by
  fin_cases i <;> decide +kernel

private theorem certificate_covers (i : Fin 10) :
    ∀ e : ↥petersenEdges, ∃ j : Fin 4, e.val ∈ certificate i j := by
  fin_cases i <;> decide +kernel

-- Across all ten rows, every Petersen edge occurs fourteen times.
private theorem certificate_balanced :
    ∀ e : ↥petersenEdges,
      (∑ i : Fin 10, ∑ j : Fin 4, if e.val ∈ certificate i j then 1 else 0) = 14 := by
  decide +kernel

private theorem even_pullback {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (φ : Sym2 V → Sym2 (Fin 10))
    (hdeg : ∀ v, G.degree v = 2 ∨ G.degree v = 3)
    (h₂ : ∀ v, G.degree v = 2 →
      ∀ e₁ ∈ G.incidenceFinset v, ∀ e₂ ∈ G.incidenceFinset v, φ e₁ = φ e₂)
    (h₃ : ∀ v, G.degree v = 3 →
      ∃ w : Fin 10, (G.incidenceFinset v).image φ = petersenEdges.filter (w ∈ ·))
    (i : Fin 10) (j : Fin 4) (v : V) :
    Even (((G.edgeFinset.filter (fun e => φ e ∈ certificate i j)).filter (v ∈ ·)).card) := by
  let P := fun e => φ e ∈ certificate i j
  have hf : (G.edgeFinset.filter P).filter (v ∈ ·) =
      (G.incidenceFinset v).filter P := by
    rw [G.incidenceFinset_eq_filter v]
    ext e
    simp only [Finset.mem_filter]
    tauto
  change Even ((G.edgeFinset.filter P).filter (v ∈ ·)).card
  rw [hf]
  rcases hdeg v with hv | hv
  · by_cases h : ∃ e ∈ G.incidenceFinset v, P e
    · obtain ⟨e, he, hp⟩ := h
      have hall : (G.incidenceFinset v).filter P = G.incidenceFinset v := by
        apply Finset.filter_true_of_mem
        intro f hf'
        change φ f ∈ certificate i j
        rw [h₂ v hv f hf' e he]
        exact hp
      rw [hall, G.card_incidenceFinset_eq_degree, hv]
      decide
    · have hempty : (G.incidenceFinset v).filter P = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e he
        exact h ⟨e, (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩
      rw [hempty, Finset.card_empty]
      decide
  · obtain ⟨w, hw⟩ := h₃ v hv
    have hinj : Set.InjOn φ (G.incidenceFinset v : Set (Sym2 V)) := by
      apply Finset.injOn_of_card_image_eq
      rw [hw, star_card, G.card_incidenceFinset_eq_degree, hv]
    have heq : ((G.incidenceFinset v).filter P).image φ =
        ((G.incidenceFinset v).image φ).filter (· ∈ certificate i j) := by
      ext e
      simp only [Finset.mem_image, Finset.mem_filter, P]
      constructor
      · rintro ⟨f, ⟨hf', hmem⟩, rfl⟩
        exact ⟨⟨f, hf', rfl⟩, hmem⟩
      · rintro ⟨⟨f, hf', rfl⟩, hmem⟩
        exact ⟨f, ⟨hf', hmem⟩, rfl⟩
    rw [← Finset.card_image_of_injOn (hinj.mono (by
      intro e he
      exact (Finset.mem_filter.mp he).1)), heq, hw]
    have hcomm : (petersenEdges.filter (w ∈ ·)).filter (· ∈ certificate i j) =
        ((certificate i j).filter (w ∈ ·)).filter (· ∈ petersenEdges) := by
      ext e
      simp only [Finset.mem_filter]
      tauto
    rw [hcomm, Finset.filter_true_of_mem]
    · exact Nat.even_iff.mpr (certificate_even i j w)
    · intro e he
      exact certificate_subset i j (Finset.mem_filter.mp he).1

private theorem cycles_of_even_sets {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Fin 4 → Finset (Sym2 V))
    (hS : ∀ j, S j ⊆ G.edgeFinset)
    (hev : ∀ j v, Even ((S j).filter (v ∈ ·)).card)
    (hs : ∀ e ∈ G.edgeFinset, ∃ j, e ∈ S j) :
    ∃ C : Multiset (Cycle G), IsCycleCover G C ∧ totalLength C ≤ ∑ j, (S j).card := by
  classical
  have combine (J : Finset (Fin 4)) :
      ∃ C : Multiset (Cycle G),
        (∀ j ∈ J, ∀ e ∈ S j, ∃ c ∈ C, e ∈ c.edges) ∧
        totalLength C ≤ ∑ j ∈ J, (S j).card := by
    induction J using Finset.induction_on with
    | empty => exact ⟨0, by simp, by simp⟩
    | @insert j J hj ih =>
      obtain ⟨D, hD, hlenD⟩ := ih
      obtain ⟨B, hB, hlenB⟩ := even_set_cover G (S j) (hS j) (hev j)
      refine ⟨B + D, ?_, ?_⟩
      · intro k hk e he
        rcases Finset.mem_insert.mp hk with rfl | hk
        · obtain ⟨c, hc, hce⟩ := hB e he
          exact ⟨c, Multiset.mem_add.mpr (Or.inl hc), hce⟩
        · obtain ⟨c, hc, hce⟩ := hD k hk e he
          exact ⟨c, Multiset.mem_add.mpr (Or.inr hc), hce⟩
      · rw [totalLength_add, Finset.sum_insert hj]
        exact Nat.add_le_add hlenB hlenD
  obtain ⟨C, hC, hlen⟩ := combine Finset.univ
  refine ⟨C, ?_, hlen⟩
  intro e he
  obtain ⟨j, hj⟩ := hs e he
  exact hC j (Finset.mem_univ _) e hj

private theorem short_cover_of_colouring {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (φ : Sym2 V → Sym2 (Fin 10))
    (hdeg : ∀ v, G.degree v = 2 ∨ G.degree v = 3)
    (hφ : ∀ e ∈ G.edgeFinset, φ e ∈ petersenEdges)
    (h₂ : ∀ v, G.degree v = 2 →
      ∀ e₁ ∈ G.incidenceFinset v, ∀ e₂ ∈ G.incidenceFinset v, φ e₁ = φ e₂)
    (h₃ : ∀ v, G.degree v = 3 →
      ∃ w : Fin 10, (G.incidenceFinset v).image φ = petersenEdges.filter (w ∈ ·)) :
    ∃ C : Multiset (Cycle G), IsCycleCover G C ∧ (totalLength C : ℚ) ≤ 7 / 5 * G.edgeFinset.card := by
  let pull (i : Fin 10) (j : Fin 4) := G.edgeFinset.filter (fun e => φ e ∈ certificate i j)
  let cost (i : Fin 10) := ∑ j, (pull i j).card
  have count (i : Fin 10) (j : Fin 4) : (pull i j).card =
      ∑ e ∈ G.edgeFinset, if φ e ∈ certificate i j then 1 else 0 :=
    (Finset.sum_boole (R := ℕ) (fun e => φ e ∈ certificate i j) G.edgeFinset).symm
  have hsum : (∑ i, cost i) = G.edgeFinset.card * 14 := by
    simp only [cost, count]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 4))) (t := G.edgeFinset)]
    rw [Finset.sum_comm]
    calc
      _ = ∑ _e ∈ G.edgeFinset, 14 := by
        apply Finset.sum_congr rfl
        intro e he
        exact certificate_balanced ⟨φ e, hφ e he⟩
      _ = _ := by simp
  have hex : ∃ i, 5 * cost i ≤ 7 * G.edgeFinset.card := by
    by_contra! h
    have hlt : (∑ _i : Fin 10, 7 * G.edgeFinset.card) < ∑ i, 5 * cost i :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => h i
    rw [← Finset.mul_sum Finset.univ cost 5, hsum] at hlt
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
    omega
  obtain ⟨i, hi⟩ := hex
  obtain ⟨C, hC, hlen⟩ := cycles_of_even_sets G (pull i)
    (fun _ => Finset.filter_subset _ _)
    (even_pullback G φ hdeg h₂ h₃ i)
    (by
      intro e he
      obtain ⟨j, hj⟩ := certificate_covers i ⟨φ e, hφ e he⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨he, hj⟩⟩)
  refine ⟨C, hC, (totalLength_le_seven_fifths_iff G C).mpr ?_⟩
  change totalLength C ≤ cost i at hlen
  omega

end OMA.P_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H1

theorem OMA.solution : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1.H1 := by
  intro V _ _ G _ hdeg hcolour
  obtain ⟨φ, hφ, h₂, h₃⟩ := hcolour
  exact OMA.P_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H1.short_cover_of_colouring
    G φ hdeg hφ h₂ h₃
