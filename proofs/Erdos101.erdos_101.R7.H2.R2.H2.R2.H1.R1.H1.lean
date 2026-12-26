import OMAReductions.R_Erdos101_erdos_101_R7_H2_R2_H2_R2_H1_R1
import Mathlib

open Finset Function Fintype
namespace Erdos101R7H2R2H2R2H1R1H1

open EuclideanGeometry Finset
open scoped Classical

private theorem solve_H1 : OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R2_H1_R1.H1 := by
  intro F q hq_inj
  let S : Finset ℝ² := F.biUnion (fun L => univ.image (q L))
  let C := S → Fin 4
  let good : C → Finset (AffineSubspace ℝ ℝ²) := fun c =>
    F.filter (fun L => ∀ i : Fin 4, ∀ h : q L i ∈ S, c ⟨q L i, h⟩ = i)
  have hmemS : ∀ L ∈ F, ∀ i : Fin 4, q L i ∈ S := fun L hL i =>
    mem_biUnion.mpr ⟨L, hL, mem_image.mpr ⟨i, mem_univ i, rfl⟩⟩
  have hcount : ∀ L (hL : L ∈ F),
      256 * (univ.filter (fun c : C => ∀ i : Fin 4, c ⟨q L i, hmemS L hL i⟩ = i)).card =
      Fintype.card C := by
    intro L hL
    let T : Finset S := univ.image (fun i : Fin 4 => (⟨q L i, hmemS L hL i⟩ : S))
    have hT_card : T.card = 4 := by
      have hinj : Injective (fun i : Fin 4 => (⟨q L i, hmemS L hL i⟩ : S)) := by
        intro i j hij
        exact hq_inj L hL (congrArg Subtype.val hij)
      rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
    let e : {c : C // ∀ i : Fin 4, c ⟨q L i, hmemS L hL i⟩ = i} ≃ ({x : S // x ∉ T} → Fin 4) :=
      { toFun := fun c x => c.1 x.1
        invFun := fun f =>
          ⟨fun s =>
            if h : ∃ i : Fin 4, (⟨q L i, hmemS L hL i⟩ : S) = s then Classical.choose h
            else f ⟨s, by
              intro hs
              obtain ⟨i, _, hi⟩ := mem_image.mp hs
              exact h ⟨i, hi⟩⟩,
            by
              intro i
              have hex : ∃ j : Fin 4, (⟨q L j, hmemS L hL j⟩ : S) = ⟨q L i, hmemS L hL i⟩ := ⟨i, rfl⟩
              dsimp only
              rw [dif_pos hex]
              have hspec := Classical.choose_spec hex
              exact hq_inj L hL (congrArg Subtype.val hspec)⟩
        left_inv := by
          rintro ⟨c, hc⟩
          apply Subtype.ext
          funext s
          dsimp only
          by_cases hex : ∃ i : Fin 4, (⟨q L i, hmemS L hL i⟩ : S) = s
          · rw [dif_pos hex]
            have hspec := Classical.choose_spec hex
            generalize Classical.choose hex = i at hspec ⊢
            rw [← hspec]
            exact (hc i).symm
          · rw [dif_neg hex]
        right_inv := by
          intro f
          funext ⟨s, hs⟩
          dsimp only
          have hex : ¬ ∃ i : Fin 4, (⟨q L i, hmemS L hL i⟩ : S) = s := by
            rintro ⟨i, hi⟩
            exact hs (mem_image.mpr ⟨i, mem_univ i, hi⟩)
          rw [dif_neg hex] }
    have hcard_eq : (univ.filter (fun c : C => ∀ i : Fin 4, c ⟨q L i, hmemS L hL i⟩ = i)).card =
        Fintype.card ({x : S // x ∉ T} → Fin 4) := by
      rw [← Fintype.card_subtype]
      exact card_congr e
    rw [hcard_eq, card_fun, Fintype.card_fin, card_fun, Fintype.card_fin]
    have hcompl_card : Fintype.card {x : S // x ∉ T} + T.card = Fintype.card S := by
      rw [card_subtype_compl]
      have hle : T.card ≤ Fintype.card S := by
        rw [← card_univ]
        exact card_le_card (subset_univ T)
      have : Fintype.card {x : S // x ∈ T} = T.card := card_coe T
      omega
    have h4 : 256 = 4 ^ 4 := by norm_num
    rw [h4, ← pow_add, ← hT_card, add_comm, hcompl_card]
  have hsum_eq : ∑ c : C, 256 * (good c).card = F.card * Fintype.card C := by
    calc ∑ c : C, 256 * (good c).card
        = 256 * ∑ c : C, ∑ L ∈ F, if (∀ i : Fin 4, ∀ h : q L i ∈ S, c ⟨q L i, h⟩ = i) then 1 else 0 := by
            rw [mul_sum]
            refine sum_congr rfl (fun c _ => ?_)
            rw [card_filter]
      _ = ∑ L ∈ F, 256 * ∑ c : C, if (∀ i : Fin 4, ∀ h : q L i ∈ S, c ⟨q L i, h⟩ = i) then 1 else 0 := by
            rw [sum_comm, mul_sum]
      _ = ∑ L ∈ F, Fintype.card C := by
            refine sum_congr rfl (fun L hL => ?_)
            rw [← card_filter]
            convert hcount L hL using 3
            ext c
            simp only [mem_filter, mem_univ, true_and]
            exact ⟨fun h i => h i (hmemS L hL i), fun h i _ => h i⟩
      _ = F.card * Fintype.card C := by simp
  have hC_pos : 0 < Fintype.card C := card_pos_iff.mpr ⟨fun _ => 0⟩
  have hex : ∃ c : C, F.card ≤ 256 * (good c).card := by
    by_contra hall
    push Not at hall
    have hlt : ∑ c : C, 256 * (good c).card < ∑ _c : C, F.card :=
      sum_lt_sum_of_nonempty univ_nonempty (fun c _ => hall c)
    simp only [sum_const, card_univ, smul_eq_mul] at hlt
    rw [hsum_eq, mul_comm] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨c0, hc0⟩ := hex
  refine ⟨fun x => if h : x ∈ S then c0 ⟨x, h⟩ else 0, good c0, filter_subset _ _, hc0, ?_⟩
  intro L hL i
  have hmem := hmemS L (mem_filter.mp hL).1 i
  dsimp only
  rw [dif_pos hmem]
  exact (mem_filter.mp hL).2 i hmem

end Erdos101R7H2R2H2R2H1R1H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R2_H1_R1.H1 :=
  Erdos101R7H2R2H2R2H1R1H1.solve_H1
