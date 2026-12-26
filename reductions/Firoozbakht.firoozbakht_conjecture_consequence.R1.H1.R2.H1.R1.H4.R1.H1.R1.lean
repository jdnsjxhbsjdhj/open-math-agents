import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R2_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R2_H1_R1_H4_R1_H1_R1

-- The height and zero count are from Platt and Trudgian, Theorem 1 (arXiv:2004.09765).
-- Match a total count upper bound with the count of distinct zeros on the critical line.
def H1 : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → |s.im| ≤ 4 → riemannZeta s ≠ 0

def H2 : Prop :=
  ∃ zeros : Finset ℂ, (∀ s : ℂ, riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1 ∧
      4 < s.im ∧ s.im ≤ 3000175332800 → s ∈ zeros) ∧ zeros.card ≤ 12363153437138

def H3 : Prop :=
  ∃ critical : Finset ℂ,
    (∀ s ∈ critical,
      (riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1 ∧ 4 < s.im ∧ s.im ≤ 3000175332800) ∧
      s.re = 1 / 2) ∧ 12363153437138 ≤ critical.card

theorem main : H1 → H2 → H3 →
    OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R2_H1_R1_H4_R1.H1 := by
  classical
  intro low upper lower
  obtain ⟨zeros, hcover, hcard⟩ := upper
  obtain ⟨critical, hcritical, hcount⟩ := lower
  have hsubset : critical ⊆ zeros := fun s hs => hcover s (hcritical s hs).1
  have hsame := Finset.eq_of_subset_of_card_le hsubset (hcard.trans hcount)
  have positive : ∀ s : ℂ, riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1 ∧
      4 < s.im ∧ s.im ≤ 3000175332800 → s.re = 1 / 2 := by
    intro s hs
    have hmem := hcover s hs
    rw [← hsame] at hmem
    exact (hcritical s hmem).2
  intro s hz hr₀ hr₁ ht
  have hlo : 4 < |s.im| := lt_of_not_ge (fun h => low s hr₀ hr₁ h hz)
  have hcap : |s.im| ≤ (3000175332800 : ℝ) :=
    ht.trans (by norm_num)
  by_cases hpos : 0 ≤ s.im
  · rw [abs_of_nonneg hpos] at hlo hcap
    exact positive s ⟨hz, hr₀, hr₁, hlo, hcap⟩
  · rw [abs_of_neg (lt_of_not_ge hpos)] at hlo hcap
    have hconj : riemannZeta (starRingEnd ℂ s) = 0 := by
      rw [riemannZeta_conj, hz, map_zero]
    apply positive (starRingEnd ℂ s)
    simpa only [Complex.conj_re, Complex.conj_im] using
      (show riemannZeta (starRingEnd ℂ s) = 0 ∧ 0 < s.re ∧ s.re < 1 ∧
          4 < -s.im ∧ -s.im ≤ 3000175332800 from ⟨hconj, hr₀, hr₁, hlo, hcap⟩)

end OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R2_H1_R1_H4_R1_H1_R1
