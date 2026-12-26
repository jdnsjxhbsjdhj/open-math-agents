import OMAStatements.S_mo_122655
import Mathlib

open OMA.S_mo_122655

private lemma hilbLineP1_natDeg (a : ℤ) : (hilbLineP1 a).natDegree = 1 := by
  unfold hilbLineP1
  exact Polynomial.natDegree_X_add_C ((a : ℚ) + 1)

private lemma hilb_add_pos (P Q : Polynomial ℚ) (hP : 0 < P.leadingCoeff) (hQ : 0 < Q.leadingCoeff) :
    P + Q ≠ 0 ∧ (P + Q).natDegree = max P.natDegree Q.natDegree ∧ 0 < (P + Q).leadingCoeff := by
  rcases lt_trichotomy P.natDegree Q.natDegree with hlt | heq | hgt
  · have hd : (P + Q).natDegree = Q.natDegree := Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt
    have hl : (P + Q).leadingCoeff = Q.leadingCoeff := by
      rw [Polynomial.leadingCoeff, hd, Polynomial.coeff_add,
        Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_add, ← Polynomial.leadingCoeff]
    have hne : P + Q ≠ 0 := by intro h0; rw [h0, Polynomial.leadingCoeff_zero] at hl; linarith
    exact ⟨hne, by rw [hd, max_eq_right hlt.le], by rw [hl]; exact hQ⟩
  · have hc : (P + Q).coeff P.natDegree = P.leadingCoeff + Q.leadingCoeff := by
      rw [Polynomial.coeff_add, Polynomial.leadingCoeff, Polynomial.leadingCoeff, heq]
    have hcpos : 0 < (P + Q).coeff P.natDegree := by rw [hc]; linarith
    have hcne : (P + Q).coeff P.natDegree ≠ 0 := hcpos.ne'
    have hle : (P + Q).natDegree ≤ P.natDegree := by
      calc (P + Q).natDegree ≤ max P.natDegree Q.natDegree := Polynomial.natDegree_add_le P Q
        _ = P.natDegree := by rw [heq, max_self]
    have hge : P.natDegree ≤ (P + Q).natDegree := Polynomial.le_natDegree_of_ne_zero hcne
    have hd : (P + Q).natDegree = P.natDegree := le_antisymm hle hge
    have hl : (P + Q).leadingCoeff = P.leadingCoeff + Q.leadingCoeff := by
      rw [Polynomial.leadingCoeff, hd, hc]
    have hne : P + Q ≠ 0 := by intro h0; rw [h0, Polynomial.leadingCoeff_zero] at hl; linarith
    exact ⟨hne, by rw [hd, heq, max_self], by rw [hl]; linarith⟩
  · have hd : (P + Q).natDegree = P.natDegree := Polynomial.natDegree_add_eq_left_of_natDegree_lt hgt
    have hl : (P + Q).leadingCoeff = P.leadingCoeff := by
      rw [Polynomial.leadingCoeff, hd, Polynomial.coeff_add,
        Polynomial.coeff_eq_zero_of_natDegree_lt hgt, add_zero, ← Polynomial.leadingCoeff]
    have hne : P + Q ≠ 0 := by intro h0; rw [h0, Polynomial.leadingCoeff_zero] at hl; linarith
    exact ⟨hne, by rw [hd, max_eq_left hgt.le], by rw [hl]; exact hP⟩

theorem OMA.solution : type_of% @OMA.S_mo_122655.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro P Q r hP hQ
    exact (Polynomial.natDegree_add_le P Q).trans (max_le hP hQ)
  · intro P Q hP hQ hPne hQne
    have hPp : 0 < P.leadingCoeff := hP.resolve_left hPne
    have hQp : 0 < Q.leadingCoeff := hQ.resolve_left hQne
    obtain ⟨hne, hdeg, hpos⟩ := hilb_add_pos P Q hPp hQp
    exact ⟨hne, hdeg, Or.inr hpos⟩
  · intro P Q r hP hQ hPne hQne
    have hPp : 0 < P.leadingCoeff := hP.resolve_left hPne
    have hQp : 0 < Q.leadingCoeff := hQ.resolve_left hQne
    obtain ⟨_, hdeg, _⟩ := hilb_add_pos P Q hPp hQp
    rw [hdeg, max_le_iff]
  · have hch : chLineP1 0 - chLineP1 (-1) = (0, 1) := by decide
    have hsub : hilbLineP1 0 - hilbLineP1 (-1) = Polynomial.C 1 := by
      unfold hilbLineP1
      simp only [Int.cast_zero, Int.cast_neg, Int.cast_one, neg_add_cancel,
        zero_add, map_zero, add_zero, map_one]
      ring
    have hd0 : (hilbLineP1 0 - hilbLineP1 (-1)).natDegree = 0 := by
      rw [hsub]; exact Polynomial.natDegree_C 1
    exact ⟨hch, hsub, hd0, hilbLineP1_natDeg 0, hilbLineP1_natDeg (-1),
      by rw [hilbLineP1_natDeg, hilbLineP1_natDeg, hd0]; decide⟩
  · intro k n hn
    have hch : chLineP1 k - chLineP1 (k - (n : ℤ)) = (0, (n : ℤ)) := by
      unfold chLineP1; apply Prod.ext <;> dsimp <;> ring
    have hsub : hilbLineP1 k - hilbLineP1 (k - (n : ℤ)) = Polynomial.C (n : ℚ) := by
      unfold hilbLineP1; push_cast; simp only [map_sub, map_add, map_one]; ring
    have hd0 : (hilbLineP1 k - hilbLineP1 (k - (n : ℤ))).natDegree = 0 := by
      rw [hsub]; exact Polynomial.natDegree_C (n : ℚ)
    exact ⟨hch, hsub, hd0, hilbLineP1_natDeg k, hilbLineP1_natDeg (k - (n : ℤ))⟩
