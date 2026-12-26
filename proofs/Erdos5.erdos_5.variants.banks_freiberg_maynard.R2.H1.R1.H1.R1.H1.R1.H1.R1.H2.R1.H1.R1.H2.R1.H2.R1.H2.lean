import OMAReductions.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Leaf H2 of Erdos5.erdos_5.variants.banks_freiberg_maynard.R2.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1:
-- at most T ^ 2 Dirichlet characters mod q have conductor at most T.

/-!
Split the characters by their conductor `d ≤ ⌊T⌋`. A character of conductor `d` factors
through level `d`, so it is `changeLevel` of a character mod `d`. There are `φ(d) ≤ d`
characters mod `d` (`MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity`). The total is at
most `0 + 1 + ... + ⌊T⌋ ≤ ⌊T⌋ ^ 2 ≤ T ^ 2`.
-/

namespace OMA.P_Erdos5_erdos_5_variants_banks_freiberg_maynard_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2

lemma card_chars_le (d : ℕ) [NeZero d] [Fintype (DirichletCharacter ℂ d)] :
    Fintype.card (DirichletCharacter ℂ d) ≤ d := by
  rw [Fintype.card_eq_nat_card, MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity,
    Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  exact Nat.totient_le d

end OMA.P_Erdos5_erdos_5_variants_banks_freiberg_maynard_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2

open OMA.P_Erdos5_erdos_5_variants_banks_freiberg_maynard_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2 in
open scoped Classical in
theorem OMA.solution :
    OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro q hq T hT
  haveI : NeZero q := ⟨hq.ne'⟩
  have hF1 : 1 ≤ ⌊T⌋₊ := Nat.le_floor (by exact_mod_cast hT)
  have hFT : (⌊T⌋₊ : ℝ) ≤ T := Nat.floor_le (by linarith)
  have hmaps : ∀ χ ∈ (Finset.univ.filter fun χ : DirichletCharacter ℂ q =>
      ¬ T < (χ.conductor : ℝ)), χ.conductor ∈ Finset.range (⌊T⌋₊ + 1) := by
    intro χ hχ
    rw [Finset.mem_filter] at hχ
    rw [Finset.mem_range]
    have := Nat.le_floor (not_lt.mp hχ.2)
    omega
  have hfib : ∀ d ∈ Finset.range (⌊T⌋₊ + 1),
      ((Finset.univ.filter fun χ : DirichletCharacter ℂ q => ¬ T < (χ.conductor : ℝ)).filter
        fun χ => χ.conductor = d).card ≤ d := by
    intro d _
    by_cases hdq : d ∣ q
    · haveI : NeZero d := ⟨fun h => by subst h; rw [zero_dvd_iff] at hdq; omega⟩
      have hsub : ((Finset.univ.filter fun χ : DirichletCharacter ℂ q =>
          ¬ T < (χ.conductor : ℝ)).filter fun χ => χ.conductor = d) ⊆
          Finset.univ.image (DirichletCharacter.changeLevel (R := ℂ) hdq) := by
        intro χ hχ
        rw [Finset.mem_filter] at hχ
        have h : χ.FactorsThrough d := by
          rw [← hχ.2]
          exact DirichletCharacter.factorsThrough_conductor χ
        exact Finset.mem_image.mpr ⟨h.χ₀, Finset.mem_univ _, h.eq_changeLevel.symm⟩
      calc _ ≤ (Finset.univ.image (DirichletCharacter.changeLevel (R := ℂ) hdq)).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (DirichletCharacter ℂ d)).card := Finset.card_image_le
        _ ≤ d := by
            rw [Finset.card_univ]
            exact card_chars_le d
    · have hE : ((Finset.univ.filter fun χ : DirichletCharacter ℂ q =>
          ¬ T < (χ.conductor : ℝ)).filter fun χ => χ.conductor = d) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro χ _ h
        exact hdq (h ▸ DirichletCharacter.conductor_dvd_level χ)
      rw [hE, Finset.card_empty]
      exact Nat.zero_le _
  have hcard : (Finset.univ.filter fun χ : DirichletCharacter ℂ q =>
      ¬ T < (χ.conductor : ℝ)).card ≤ ⌊T⌋₊ * ⌊T⌋₊ := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc _ ≤ ∑ d ∈ Finset.range (⌊T⌋₊ + 1), d := Finset.sum_le_sum hfib
      _ ≤ ⌊T⌋₊ * ⌊T⌋₊ := by
        have h := Finset.sum_range_id_mul_two (⌊T⌋₊ + 1)
        rw [Nat.add_sub_cancel] at h
        nlinarith
  have hc : (((Finset.univ.filter fun χ : DirichletCharacter ℂ q =>
      ¬ T < (χ.conductor : ℝ)).card : ℕ) : ℝ) ≤ (⌊T⌋₊ : ℝ) * (⌊T⌋₊ : ℝ) := by
    exact_mod_cast hcard
  have h0 : (0 : ℝ) ≤ (⌊T⌋₊ : ℝ) := Nat.cast_nonneg _
  nlinarith
