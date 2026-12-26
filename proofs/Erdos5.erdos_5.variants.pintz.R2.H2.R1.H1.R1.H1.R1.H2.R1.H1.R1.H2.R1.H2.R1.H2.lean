import OMAReductions.R_Erdos5_erdos_5_variants_pintz_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.P_erdos5_conductor_count

open Finset

lemma card_chars_le (d : ℕ) [NeZero d] : Fintype.card (DirichletCharacter ℂ d) ≤ d := by
  rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  exact Nat.totient_le d

open scoped Classical in
theorem count (q : ℕ) (hq : 0 < q) (T : ℝ) (hT : 1 ≤ T) :
    (((Finset.univ.filter fun χ : DirichletCharacter ℂ q => ¬ T < (χ.conductor : ℝ)).card : ℕ) :
      ℝ) ≤ T ^ 2 := by
  haveI : NeZero q := ⟨hq.ne'⟩
  set K : ℕ := ⌊T⌋₊ with hK
  have hKT : (K : ℝ) ≤ T := Nat.floor_le (by linarith)
  have hsub : (Finset.univ.filter fun χ : DirichletCharacter ℂ q => ¬ T < (χ.conductor : ℝ)) ⊆
      (Icc 1 K).biUnion (fun d => if h : d ∣ q then univ.image (DirichletCharacter.changeLevel (R := ℂ) h) else ∅) := by
    intro χ hχ
    simp only [mem_filter, mem_univ, true_and, not_lt] at hχ
    rw [mem_biUnion]
    refine ⟨χ.conductor, ?_, ?_⟩
    · rw [mem_Icc]
      refine ⟨Nat.pos_of_ne_zero (DirichletCharacter.conductor_ne_zero χ), ?_⟩
      exact Nat.le_floor hχ
    · rw [dif_pos χ.conductor_dvd_level, mem_image]
      exact ⟨χ.primitiveCharacter, mem_univ _, χ.changeLevel_primitiveCharacter⟩
  have hcard : (Finset.univ.filter fun χ : DirichletCharacter ℂ q => ¬ T < (χ.conductor : ℝ)).card ≤ K * K := by
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    calc ∑ d ∈ Icc 1 K, (if h : d ∣ q then univ.image (DirichletCharacter.changeLevel (R := ℂ) h) else ∅).card
        ≤ ∑ _d ∈ Icc 1 K, K := by
          apply sum_le_sum
          intro d hd
          rw [mem_Icc] at hd
          haveI : NeZero d := ⟨by omega⟩
          split_ifs with h
          · exact card_image_le.trans ((card_chars_le d).trans hd.2)
          · simp
      _ = K * K := by simp
  have h1 : ((((Finset.univ.filter fun χ : DirichletCharacter ℂ q => ¬ T < (χ.conductor : ℝ)).card : ℕ) : ℝ)) ≤ (K : ℝ) * K := by
    exact_mod_cast hcard
  have h0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  nlinarith

end OMA.P_erdos5_conductor_count

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_pintz_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 :=
  OMA.P_erdos5_conductor_count.count
