import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2
import Mathlib
-- Credit: @MonMothma1ABY

/-!
# Averaging covers pulled back from Petersen edge colours

Following the cubic case of Hägglund and Markström and @sovrana's pullback argument,
count appearances edge by edge. The local argument includes vertices of degree two,
where both incident edges have the same colour.
-/

open Finset SimpleGraph

namespace StarCover

def P : Finset (Sym2 (Fin 10)) :=
  {s(0,1), s(1,2), s(2,3), s(3,4), s(0,4), s(0,5), s(1,6), s(2,7), s(3,8), s(4,9),
   s(5,7), s(7,9), s(6,9), s(6,8), s(5,8)}

/-- As suggested by @sovrana's pullback_cover, use ten covers of three
pentagons and a hexagon. This table was obtained by enumerating even
subsets of P of sizes 5 and 6, keeping quadruples covering P, and
selecting ten whose aggregate edge multiplicities are all 14. -/
def D : Fin 10 → Fin 4 → Finset (Sym2 (Fin 10)) :=
  ![![{s(0,1), s(1,2), s(2,3), s(3,4), s(0,4)},
      {s(0,4), s(0,5), s(4,9), s(5,7), s(7,9)},
      {s(3,4), s(3,8), s(4,9), s(6,9), s(6,8)},
      {s(1,2), s(1,6), s(2,7), s(5,7), s(6,8), s(5,8)}],
    ![{s(0,1), s(1,2), s(2,3), s(3,4), s(0,4)},
      {s(0,4), s(0,5), s(4,9), s(5,7), s(7,9)},
      {s(0,1), s(0,5), s(1,6), s(6,8), s(5,8)},
      {s(2,3), s(2,7), s(3,8), s(7,9), s(6,9), s(6,8)}],
    ![{s(0,1), s(1,2), s(2,3), s(3,4), s(0,4)},
      {s(1,2), s(1,6), s(2,7), s(7,9), s(6,9)},
      {s(2,3), s(2,7), s(3,8), s(5,7), s(5,8)},
      {s(0,4), s(0,5), s(4,9), s(6,9), s(6,8), s(5,8)}],
    ![{s(0,1), s(1,2), s(2,3), s(3,4), s(0,4)},
      {s(1,2), s(1,6), s(2,7), s(7,9), s(6,9)},
      {s(0,1), s(0,5), s(1,6), s(6,8), s(5,8)},
      {s(3,4), s(3,8), s(4,9), s(5,7), s(7,9), s(5,8)}],
    ![{s(0,1), s(1,2), s(2,3), s(3,4), s(0,4)},
      {s(3,4), s(3,8), s(4,9), s(6,9), s(6,8)},
      {s(2,3), s(2,7), s(3,8), s(5,7), s(5,8)},
      {s(0,1), s(0,5), s(1,6), s(5,7), s(7,9), s(6,9)}],
    ![{s(0,4), s(0,5), s(4,9), s(5,7), s(7,9)},
      {s(1,2), s(1,6), s(2,7), s(7,9), s(6,9)},
      {s(3,4), s(3,8), s(4,9), s(6,9), s(6,8)},
      {s(0,1), s(1,2), s(2,3), s(0,5), s(3,8), s(5,8)}],
    ![{s(0,4), s(0,5), s(4,9), s(5,7), s(7,9)},
      {s(1,2), s(1,6), s(2,7), s(7,9), s(6,9)},
      {s(2,3), s(2,7), s(3,8), s(5,7), s(5,8)},
      {s(0,1), s(3,4), s(0,4), s(1,6), s(3,8), s(6,8)}],
    ![{s(0,4), s(0,5), s(4,9), s(5,7), s(7,9)},
      {s(2,3), s(2,7), s(3,8), s(5,7), s(5,8)},
      {s(0,1), s(0,5), s(1,6), s(6,8), s(5,8)},
      {s(1,2), s(2,3), s(3,4), s(1,6), s(4,9), s(6,9)}],
    ![{s(1,2), s(1,6), s(2,7), s(7,9), s(6,9)},
      {s(3,4), s(3,8), s(4,9), s(6,9), s(6,8)},
      {s(0,1), s(0,5), s(1,6), s(6,8), s(5,8)},
      {s(2,3), s(3,4), s(0,4), s(0,5), s(2,7), s(5,7)}],
    ![{s(3,4), s(3,8), s(4,9), s(6,9), s(6,8)},
      {s(2,3), s(2,7), s(3,8), s(5,7), s(5,8)},
      {s(0,1), s(0,5), s(1,6), s(6,8), s(5,8)},
      {s(0,1), s(1,2), s(0,4), s(2,7), s(4,9), s(7,9)}]]

lemma degP : ∀ w : Fin 10, (P.filter (w ∈ ·)).card = 3 := by
  decide +kernel

lemma evenD : ∀ j i (w : Fin 10), Even (((P.filter (w ∈ ·)).filter (· ∈ D j i)).card) := by
  decide +kernel

lemma covD : ∀ j (x : Sym2 (Fin 10)), x ∈ P → ∃ i, x ∈ D j i := by
  decide +kernel

lemma loadD : ∀ x ∈ P, ∑ j, (univ.filter fun i => x ∈ D j i).card = 14 := by
  decide +kernel

end StarCover
namespace StarCover

open Finset SimpleGraph

lemma even_pull {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset (Sym2 (Fin 10)))
    (φ : Sym2 V → Sym2 (Fin 10)) (hdeg : ∀ v, G.degree v = 2 ∨ G.degree v = 3)
    (h2 : ∀ v, G.degree v = 2 → ∀ e₁ ∈ G.incidenceFinset v,
      ∀ e₂ ∈ G.incidenceFinset v, φ e₁ = φ e₂)
    (h3 : ∀ v, G.degree v = 3 → ∃ w : Fin 10, (G.incidenceFinset v).image φ = P.filter (w ∈ ·))
    (hP : ∀ w : Fin 10, (P.filter (w ∈ ·)).card = 3) (A : Finset (Sym2 (Fin 10)))
    (hA : ∀ w : Fin 10, Even ((P.filter (w ∈ ·)).filter (· ∈ A)).card) (v : V) :
    Even (((G.edgeFinset.filter (fun e => φ e ∈ A)).filter (v ∈ ·)).card) := by
  rw [Finset.filter_comm, ← G.incidenceFinset_eq_filter]
  rcases hdeg v with hv | hv
  · by_cases h : ∃ e ∈ G.incidenceFinset v, φ e ∈ A
    · obtain ⟨e, he, ha⟩ := h
      rw [Finset.filter_true_of_mem (fun f hf => (h2 v hv e he f hf) ▸ ha),
        G.card_incidenceFinset_eq_degree, hv]
      exact even_two
    · push Not at h
      rw [Finset.filter_false_of_mem h, card_empty]
      exact Even.zero
  · obtain ⟨w, hw⟩ := h3 v hv
    have inj : Set.InjOn φ (G.incidenceFinset v) := by
      apply Finset.card_image_iff.mp
      rw [hw, hP, G.card_incidenceFinset_eq_degree, hv]
    have ha := hA w
    rw [← hw, Finset.filter_image, Finset.card_image_of_injOn
      (inj.mono (Finset.filter_subset _ _))] at ha
    exact ha

end StarCover

namespace StarCover
open Finset

/-- Each source edge contributes 14 appearances across the ten covers.
This counts original edges separately even when they share a colour. -/
lemma average {α β : Type} [DecidableEq β] (E : Finset α) (f : α → β)
    (A : Fin 10 → Fin 4 → Finset β)
    (load : ∀ e ∈ E, ∑ j, (univ.filter fun i => f e ∈ A j i).card = 14) :
    ∃ j, 5 * (∑ i, (E.filter fun e => f e ∈ A j i).card) ≤ 7 * E.card := by
  let cost := fun j => ∑ i, (E.filter fun e => f e ∈ A j i).card
  have sum_cost : ∑ j, cost j = 14 * E.card := by
    have h (j : Fin 10) : cost j = ∑ e ∈ E, (univ.filter fun i => f e ∈ A j i).card := by
      simp only [cost, card_filter]
      rw [sum_comm]
    simp_rw [h]
    rw [sum_comm]
    calc
      _ = ∑ _e ∈ E, 14 := sum_congr rfl load
      _ = _ := by simp [Nat.mul_comm]
  by_contra! h
  have hlt : ∑ _j : Fin 10, 7 * E.card < ∑ j, 5 * cost j :=
    sum_lt_sum_of_nonempty univ_nonempty fun j _ => h j
  rw [sum_const, ← mul_sum, sum_cost] at hlt
  simp only [card_univ, Fintype.card_fin, smul_eq_mul] at hlt
  omega

open SimpleGraph Arxiv.«2607.06396»
open OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1

lemma decompose {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Fin 4 → Finset (Sym2 V))
    (hs : ∀ i, S i ⊆ G.edgeFinset) (hall : ∀ e ∈ G.edgeFinset, ∃ i, e ∈ S i)
    (hev : ∀ i v, Even ((S i).filter (v ∈ ·)).card)
    (hsize : 5 * (∑ i, #(S i)) ≤ 7 * #G.edgeFinset) :
    ∃ C : Multiset (Cycle G), IsCycleCover G C ∧
        (totalLength C : ℚ) ≤ 7 / 5 * #G.edgeFinset := by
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
    apply (totalLength_le_seven_fifths_iff G _).mpr
    change 5 * L (∑ i, C i) ≤ _
    rw [map_sum]
    exact (Nat.mul_le_mul_left 5 (sum_le_sum fun i _ => hlen i)).trans hsize

end StarCover


open SimpleGraph Finset StarCover

theorem OMA.solution : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2.H1 := by
  rintro V _ _ G _ _ _ hdeg _ _ ⟨φ, hφ, h2, h3⟩
  obtain ⟨j, hj⟩ := average G.edgeFinset φ D (fun e he => loadD _ (hφ e he))
  refine decompose G (fun i => G.edgeFinset.filter fun e => φ e ∈ D j i)
    (fun i => filter_subset _ _) ?_ ?_ hj
  · intro e he
    obtain ⟨i, hi⟩ := covD j _ (hφ e he)
    exact ⟨i, mem_filter.mpr ⟨he, hi⟩⟩
  · exact fun i => even_pull G P φ hdeg h2 h3 degP (D j i) (evenD j i)

