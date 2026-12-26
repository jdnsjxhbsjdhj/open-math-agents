import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2
import Mathlib
-- Credit: @MonMothma1ABY

/-!
# From four joins to a short cycle cover

Inspired by Steffen's four-matching case and @sovrana's formalization.
An edge belongs to one, two or three joins. Toggle membership in all four
precisely in the middle case. The multiplicities are preserved. At each
vertex the four incidence counts originally have a common parity, so the
number of incident edges of odd multiplicity is even. The toggle thus
changes all four incidence counts to even numbers.
-/

namespace JoinFlip

open Finset

/-- Flipping the membership of each twice-covered edge in all four sets
preserves each edge's multiplicity, hence the sum of cardinalities. -/
lemma flip_counts {α : Type} [DecidableEq α] (E : Finset α) (M : Fin 4 → Finset α)
    (hsub : ∀ i, M i ⊆ E) (hyes : ∀ e ∈ E, ∃ i, e ∈ M i)
    (hno : ∀ e ∈ E, ∃ i, e ∉ M i) :
    let U := E.filter fun e => Even ((univ : Finset (Fin 4)).filter (fun i => e ∈ M i)).card
    let S := fun i => (M i \ U) ∪ (U \ M i)
    (∀ i, S i ⊆ E) ∧ (∀ e ∈ E, ∃ i, e ∈ S i) ∧ (∑ i, #(S i)) = ∑ i, #(M i) := by
  intro U S
  have sub (i : Fin 4) : S i ⊆ E := by
    intro e he
    rcases mem_union.mp he with h | h
    · exact hsub i (mem_sdiff.mp h).1
    · exact (mem_filter.mp (mem_sdiff.mp h).1).1
  refine ⟨sub, ?_, ?_⟩
  · intro e he
    by_cases hu : e ∈ U
    · obtain ⟨i, hi⟩ := hno e he
      exact ⟨i, mem_union_right _ (mem_sdiff.mpr ⟨hu, hi⟩)⟩
    · obtain ⟨i, hi⟩ := hyes e he
      exact ⟨i, mem_union_left _ (mem_sdiff.mpr ⟨hi, hu⟩)⟩
  · have count (F : Fin 4 → Finset α) (hs : ∀ i, F i ⊆ E) :
        (∑ i, #(F i)) = ∑ e ∈ E, #(univ.filter fun i => e ∈ F i) := by
      simp_rw [fun i => card_eq_sum_ite (hs i), card_filter]
      rw [sum_comm]
    rw [count S sub, count M hsub]
    refine sum_congr rfl ?_
    intro e he
    by_cases hu : e ∈ U
    · obtain ⟨i, hi⟩ := hyes e he
      obtain ⟨j, hj⟩ := hno e he
      have pos : 0 < #(univ.filter fun i => e ∈ M i) :=
        card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
      have neg : 0 < #(univ.filter fun i => e ∉ M i) :=
        card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
      have part := card_filter_add_card_filter_not (s := univ) (fun i => e ∈ M i)
      rw [card_univ, Fintype.card_fin] at part
      obtain ⟨k, hk⟩ := (mem_filter.mp hu).2
      simp only [S, mem_union, mem_sdiff, hu, not_true_eq_false, and_false, false_or, true_and]
      omega
    · simp [S, hu]

end JoinFlip
namespace JoinFlip
open Finset

lemma flip_even {α : Type} [DecidableEq α] (E : Finset α) (M : Fin 4 → Finset α)
    (hsub : ∀ i, M i ⊆ E) (P : α → Prop) [DecidablePred P]
    (hpar : ∀ i, Even ((M i).filter P).card ↔ Even (E.filter P).card) :
    let U := E.filter fun e => Even ((univ : Finset (Fin 4)).filter (fun i => e ∈ M i)).card
    ∀ i, Even (((M i \ U) ∪ (U \ M i)).filter P).card := by
  intro U i
  let d (e : α) := ((univ : Finset (Fin 4)).filter (fun j => e ∈ M j)).card
  have count : ∑ e ∈ E.filter P, d e = ∑ j : Fin 4, ((M j).filter P).card := by
    calc
      _ = ∑ e ∈ E.filter P, ∑ j : Fin 4, if e ∈ M j then 1 else 0 := by
        simp only [sum_boole, Nat.cast_id, d]
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun j _ => ?_
        rw [sum_boole, Nat.cast_id]
        congr 1
        ext e
        simp only [mem_filter]
        exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hsub j h.1, h.2⟩, h.1⟩⟩
  have hodd : Even ((E.filter P).filter fun e => ¬ Even (d e)).card := by
    simp only [Nat.not_even_iff_odd, ← even_sum_iff_even_card_odd, count]
    simp [Fin.sum_univ_four, Nat.even_add, hpar]
  have hU : U.filter P = (E.filter P).filter (fun e => Even (d e)) := by
    ext e
    simp only [U, d, mem_filter, and_assoc, and_comm]
  have part := card_filter_add_card_filter_not (s := E.filter P) (fun e => Even (d e))
  rw [← hU] at part
  let A := (M i).filter P
  let B := U.filter P
  have eq : ((M i \ U) ∪ (U \ M i)).filter P = (A \ B) ∪ (B \ A) := by
    ext e
    simp only [A, B, mem_filter, mem_union, mem_sdiff]
    tauto
  have disj : Disjoint (A \ B) (B \ A) := by
    exact disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).1
  rw [eq, card_union_of_disjoint disj, Nat.even_iff]
  have pa : Even A.card ↔ Even (E.filter P).card := hpar i
  have ca := card_sdiff_add_card_inter A B
  have cb := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at cb
  rw [Nat.even_iff] at hodd
  simp only [Nat.even_iff] at pa
  change B.card + _ = _ at part
  omega

end JoinFlip

open SimpleGraph Finset JoinFlip Arxiv.«2607.06396»
open OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1

theorem OMA.solution : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2.H2 := by
  rintro V _ _ G _ _ _ _ _ _ ⟨M, hsub, hpar, hyes, hno, hsize⟩
  let U := G.edgeFinset.filter fun e => Even ((univ : Finset (Fin 4)).filter (fun i => e ∈ M i)).card
  let S := fun i => (M i \ U) ∪ (U \ M i)
  obtain ⟨hs, hall, hsum⟩ : (∀ i, S i ⊆ G.edgeFinset) ∧
      (∀ e ∈ G.edgeFinset, ∃ i, e ∈ S i) ∧ (∑ i, #(S i)) = ∑ i, #(M i) :=
    flip_counts _ M hsub hyes hno
  have hev (i : Fin 4) (v : V) : Even ((S i).filter (v ∈ ·)).card := by
    refine flip_even G.edgeFinset M hsub (v ∈ ·) ?_ i
    intro j
    rw [← incidenceFinset_eq_filter, card_incidenceFinset_eq_degree]
    exact hpar j v
  choose C hcov hlen using fun i => even_set_cover G (S i) (hs i) (hev i)
  refine ⟨∑ i, C i, ?_, ?_⟩
  · intro e he
    obtain ⟨i, hi⟩ := hall e he
    obtain ⟨d, hd, hed⟩ := hcov i e hi
    exact ⟨d, Multiset.mem_sum.mpr ⟨i, mem_univ _, hd⟩, hed⟩
  · let L : Multiset (Cycle G) →+ ℕ :=
      { toFun := totalLength
        map_zero' := by simp
        map_add' := fun A B => totalLength_add A B }
    have hbound : 5 * L (∑ i, C i) ≤ 7 * #G.edgeFinset := by
      rw [map_sum]
      rw [← hsum] at hsize
      exact (Nat.mul_le_mul_left 5 (sum_le_sum fun i _ => hlen i)).trans hsize
    have hq : 5 * (totalLength (∑ i, C i) : ℚ) ≤ 7 * (#G.edgeFinset : ℚ) := by
      change 5 * (L (∑ i, C i) : ℚ) ≤ _
      exact_mod_cast hbound
    linarith

