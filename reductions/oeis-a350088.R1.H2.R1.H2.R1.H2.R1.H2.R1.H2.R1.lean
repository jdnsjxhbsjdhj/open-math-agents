import OMAReductions.R_oeis_a350088_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a350088.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 900 (cases in [751, 900]). -/

namespace OMA.R_oeis_a350088_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_751 (hc : 751 % 16 ≠ 0) (hs : ¬ IsSquare 751) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 751 % 2 ∧
      751 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 4, 0, 0, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 3, 3, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_752 (hc : 752 % 16 ≠ 0) (hs : ¬ IsSquare 752) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 752 % 2 ∧
      752 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd (by decide) hc
private theorem exists_753 (hc : 753 % 16 ≠ 0) (hs : ¬ IsSquare 753) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 753 % 2 ∧
      753 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 4, 1, 0, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 0, 2, 2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_754 (hc : 754 % 16 ≠ 0) (hs : ¬ IsSquare 754) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 754 % 2 ∧
      754 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 3, 4, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 0, 0, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_755 (hc : 755 % 16 ≠ 0) (hs : ¬ IsSquare 755) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 755 % 2 ∧
      755 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 4, 0, 1, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2, 1, 2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_756 (hc : 756 % 16 ≠ 0) (hs : ¬ IsSquare 756) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 756 % 2 ∧
      756 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨11, 5, 0, 1, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 1, 0, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_757 (hc : 757 % 16 ≠ 0) (hs : ¬ IsSquare 757) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 757 % 2 ∧
      757 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 3, 4, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5, 0, 0, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_758 (hc : 758 % 16 ≠ 0) (hs : ¬ IsSquare 758) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 758 % 2 ∧
      758 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 5, 2, 1, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 0, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_759 (hc : 759 % 16 ≠ 0) (hs : ¬ IsSquare 759) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 759 % 2 ∧
      759 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨6, 5, 1, 0, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5, 1, 0, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_760 (hc : 760 % 16 ≠ 0) (hs : ¬ IsSquare 760) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 760 % 2 ∧
      760 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨4, 4, 1, 0, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 1, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_761 (hc : 761 % 16 ≠ 0) (hs : ¬ IsSquare 761) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 761 % 2 ∧
      761 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 5, 2, 1, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 2, 2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_762 (hc : 762 % 16 ≠ 0) (hs : ¬ IsSquare 762) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 762 % 2 ∧
      762 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 3, 4, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 2, 0, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_763 (hc : 763 % 16 ≠ 0) (hs : ¬ IsSquare 763) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 763 % 2 ∧
      763 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨6, 5, 1, 1, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5, 1, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_764 (hc : 764 % 16 ≠ 0) (hs : ¬ IsSquare 764) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 764 % 2 ∧
      764 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨4, 4, 1, 1, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 2, 2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_765 (hc : 765 % 16 ≠ 0) (hs : ¬ IsSquare 765) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 765 % 2 ∧
      765 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨6, 3, 3, 0, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 2, 0, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_766 (hc : 766 % 16 ≠ 0) (hs : ¬ IsSquare 766) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 766 % 2 ∧
      766 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 5, 2, 1, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 2, 1, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_767 (hc : 767 % 16 ≠ 0) (hs : ¬ IsSquare 767) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 767 % 2 ∧
      767 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨5, 4, 0, 0, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4, 3, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_768 (hc : 768 % 16 ≠ 0) (hs : ¬ IsSquare 768) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 768 % 2 ∧
      768 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd (by decide) hc
private theorem exists_769 (hc : 769 % 16 ≠ 0) (hs : ¬ IsSquare 769) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 769 % 2 ∧
      769 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 4, 4, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 4, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_770 (hc : 770 % 16 ≠ 0) (hs : ¬ IsSquare 770) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 770 % 2 ∧
      770 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨7, 5, 0, 0, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 2, 0, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_771 (hc : 771 % 16 ≠ 0) (hs : ¬ IsSquare 771) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 771 % 2 ∧
      771 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨5, 4, 0, 1, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 5, 1, 0, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_772 (hc : 772 % 16 ≠ 0) (hs : ¬ IsSquare 772) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 772 % 2 ∧
      772 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 4, 4, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 4, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_773 (hc : 773 % 16 ≠ 0) (hs : ¬ IsSquare 773) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 773 % 2 ∧
      773 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 4, 4, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 4, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_774 (hc : 774 % 16 ≠ 0) (hs : ¬ IsSquare 774) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 774 % 2 ∧
      774 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨7, 5, 0, 1, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 2, 1, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_775 (hc : 775 % 16 ≠ 0) (hs : ¬ IsSquare 775) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 775 % 2 ∧
      775 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 4, 2, 0, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 5, 1, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_776 (hc : 776 % 16 ≠ 0) (hs : ¬ IsSquare 776) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 776 % 2 ∧
      776 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 4, 4, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 4, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_777 (hc : 777 % 16 ≠ 0) (hs : ¬ IsSquare 777) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 777 % 2 ∧
      777 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 4, 4, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 4, 0, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_778 (hc : 778 % 16 ≠ 0) (hs : ¬ IsSquare 778) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 778 % 2 ∧
      778 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 4, 2, 0, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5, 0, 0, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_779 (hc : 779 % 16 ≠ 0) (hs : ¬ IsSquare 779) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 779 % 2 ∧
      779 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 4, 2, 1, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2, 1, 2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_780 (hc : 780 % 16 ≠ 0) (hs : ¬ IsSquare 780) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 780 % 2 ∧
      780 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨6, 4, 1, 0, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 4, 0, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_781 (hc : 781 % 16 ≠ 0) (hs : ¬ IsSquare 781) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 781 % 2 ∧
      781 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 4, 4, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 4, 1, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_782 (hc : 782 % 16 ≠ 0) (hs : ¬ IsSquare 782) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 782 % 2 ∧
      782 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 4, 2, 1, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5, 0, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_783 (hc : 783 % 16 ≠ 0) (hs : ¬ IsSquare 783) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 783 % 2 ∧
      783 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 4, 2, 0, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 5, 1, 1, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_784 (hc : 784 % 16 ≠ 0) (hs : ¬ IsSquare 784) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 784 % 2 ∧
      784 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd (by decide) hc
private theorem exists_785 (hc : 785 % 16 ≠ 0) (hs : ¬ IsSquare 785) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 785 % 2 ∧
      785 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨8, 5, 0, 0, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 4, 0, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_786 (hc : 786 % 16 ≠ 0) (hs : ¬ IsSquare 786) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 786 % 2 ∧
      786 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 5, 0, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 4, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_787 (hc : 787 % 16 ≠ 0) (hs : ¬ IsSquare 787) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 787 % 2 ∧
      787 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 4, 2, 1, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2, 1, 0, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_788 (hc : 788 % 16 ≠ 0) (hs : ¬ IsSquare 788) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 788 % 2 ∧
      788 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 5, 1, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 3, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_789 (hc : 789 % 16 ≠ 0) (hs : ¬ IsSquare 789) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 789 % 2 ∧
      789 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 5, 0, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 4, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_790 (hc : 790 % 16 ≠ 0) (hs : ¬ IsSquare 790) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 790 % 2 ∧
      790 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨4, 4, 2, 0, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 2, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_791 (hc : 791 % 16 ≠ 0) (hs : ¬ IsSquare 791) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 791 % 2 ∧
      791 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 5, 1, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5, 3, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_792 (hc : 792 % 16 ≠ 0) (hs : ¬ IsSquare 792) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 792 % 2 ∧
      792 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 5, 3, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 3, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_793 (hc : 793 % 16 ≠ 0) (hs : ¬ IsSquare 793) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 793 % 2 ∧
      793 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨5, 4, 4, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5, 2, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_794 (hc : 794 % 16 ≠ 0) (hs : ¬ IsSquare 794) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 794 % 2 ∧
      794 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 3, 3, 2, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 0, 2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_795 (hc : 795 % 16 ≠ 0) (hs : ¬ IsSquare 795) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 795 % 2 ∧
      795 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 5, 3, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5, 3, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_796 (hc : 796 % 16 ≠ 0) (hs : ¬ IsSquare 796) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 796 % 2 ∧
      796 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 5, 1, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 1, 2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_797 (hc : 797 % 16 ≠ 0) (hs : ¬ IsSquare 797) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 797 % 2 ∧
      797 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 3, 3, 2, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 0, 2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_798 (hc : 798 % 16 ≠ 0) (hs : ¬ IsSquare 798) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 798 % 2 ∧
      798 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 5, 3, 1, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 2, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_799 (hc : 799 % 16 ≠ 0) (hs : ¬ IsSquare 799) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 799 % 2 ∧
      799 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨5, 4, 2, 0, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 1, 2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_800 (hc : 800 % 16 ≠ 0) (hs : ¬ IsSquare 800) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 800 % 2 ∧
      800 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd (by decide) hc
private theorem exists_801 (hc : 801 % 16 ≠ 0) (hs : ¬ IsSquare 801) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 801 % 2 ∧
      801 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 5, 3, 1, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 3, 4, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_802 (hc : 802 % 16 ≠ 0) (hs : ¬ IsSquare 802) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 802 % 2 ∧
      802 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 3, 3, 2, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 0, 2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_803 (hc : 803 % 16 ≠ 0) (hs : ¬ IsSquare 803) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 803 % 2 ∧
      803 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨4, 5, 1, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5, 3, 1, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_804 (hc : 804 % 16 ≠ 0) (hs : ¬ IsSquare 804) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 804 % 2 ∧
      804 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨6, 4, 4, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 1, 2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_805 (hc : 805 % 16 ≠ 0) (hs : ¬ IsSquare 805) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 805 % 2 ∧
      805 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨12, 5, 2, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 5, 2, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_806 (hc : 806 % 16 ≠ 0) (hs : ¬ IsSquare 806) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 806 % 2 ∧
      806 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 5, 3, 1, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 5, 0, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_807 (hc : 807 % 16 ≠ 0) (hs : ¬ IsSquare 807) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 807 % 2 ∧
      807 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 4, 0, 2, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 5, 3, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_808 (hc : 808 % 16 ≠ 0) (hs : ¬ IsSquare 808) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 808 % 2 ∧
      808 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨6, 4, 4, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 3, 1, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_809 (hc : 809 % 16 ≠ 0) (hs : ¬ IsSquare 809) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 809 % 2 ∧
      809 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 4, 1, 2, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 3, 0, 2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_810 (hc : 810 % 16 ≠ 0) (hs : ¬ IsSquare 810) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 810 % 2 ∧
      810 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 4, 0, 2, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3, 4, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_811 (hc : 811 % 16 ≠ 0) (hs : ¬ IsSquare 811) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 811 % 2 ∧
      811 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 0, 0, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 3, 0, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_812 (hc : 812 % 16 ≠ 0) (hs : ¬ IsSquare 812) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 812 % 2 ∧
      812 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 1, 0, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 3, 0, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_813 (hc : 813 % 16 ≠ 0) (hs : ¬ IsSquare 813) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 813 % 2 ∧
      813 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 0, 1, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 1, 0, 2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_814 (hc : 814 % 16 ≠ 0) (hs : ¬ IsSquare 814) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 814 % 2 ∧
      814 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 1, 1, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 3, 0, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_815 (hc : 815 % 16 ≠ 0) (hs : ¬ IsSquare 815) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 815 % 2 ∧
      815 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 1, 0, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 3, 1, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_816 (hc : 816 % 16 ≠ 0) (hs : ¬ IsSquare 816) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 816 % 2 ∧
      816 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd (by decide) hc
private theorem exists_817 (hc : 817 % 16 ≠ 0) (hs : ¬ IsSquare 817) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 817 % 2 ∧
      817 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 1, 1, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4, 4, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_818 (hc : 818 % 16 ≠ 0) (hs : ¬ IsSquare 818) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 818 % 2 ∧
      818 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 5, 2, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 0, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_819 (hc : 819 % 16 ≠ 0) (hs : ¬ IsSquare 819) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 819 % 2 ∧
      819 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 0, 0, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3, 1, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_820 (hc : 820 % 16 ≠ 0) (hs : ¬ IsSquare 820) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 820 % 2 ∧
      820 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 1, 0, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 1, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_821 (hc : 821 % 16 ≠ 0) (hs : ¬ IsSquare 821) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 821 % 2 ∧
      821 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 5, 2, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5, 0, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_822 (hc : 822 % 16 ≠ 0) (hs : ¬ IsSquare 822) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 822 % 2 ∧
      822 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 1, 1, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1, 0, 1, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_823 (hc : 823 % 16 ≠ 0) (hs : ¬ IsSquare 823) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 823 % 2 ∧
      823 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨6, 5, 1, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5, 1, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_824 (hc : 824 % 16 ≠ 0) (hs : ¬ IsSquare 824) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 824 % 2 ∧
      824 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨4, 4, 1, 2, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 3, 1, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_825 (hc : 825 % 16 ≠ 0) (hs : ¬ IsSquare 825) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 825 % 2 ∧
      825 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨9, 4, 1, 0, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 5, 2, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_826 (hc : 826 % 16 ≠ 0) (hs : ¬ IsSquare 826) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 826 % 2 ∧
      826 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 5, 2, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 2, 2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_827 (hc : 827 % 16 ≠ 0) (hs : ¬ IsSquare 827) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 827 % 2 ∧
      827 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 2, 0, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 3, 0, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_828 (hc : 828 % 16 ≠ 0) (hs : ¬ IsSquare 828) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 828 % 2 ∧
      828 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨4, 0, 1, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 1, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_829 (hc : 829 % 16 ≠ 0) (hs : ¬ IsSquare 829) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 829 % 2 ∧
      829 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 2, 1, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 2, 2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_830 (hc : 830 % 16 ≠ 0) (hs : ¬ IsSquare 830) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 830 % 2 ∧
      830 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 2, 0, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 3, 0, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_831 (hc : 831 % 16 ≠ 0) (hs : ¬ IsSquare 831) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 831 % 2 ∧
      831 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨5, 4, 0, 2, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 3, 1, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_832 (hc : 832 % 16 ≠ 0) (hs : ¬ IsSquare 832) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 832 % 2 ∧
      832 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd (by decide) hc
private theorem exists_833 (hc : 833 % 16 ≠ 0) (hs : ¬ IsSquare 833) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 833 % 2 ∧
      833 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 4, 4, 2, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 4, 2, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_834 (hc : 834 % 16 ≠ 0) (hs : ¬ IsSquare 834) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 834 % 2 ∧
      834 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨7, 5, 0, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 3, 1, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_835 (hc : 835 % 16 ≠ 0) (hs : ¬ IsSquare 835) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 835 % 2 ∧
      835 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 2, 0, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 3, 0, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_836 (hc : 836 % 16 ≠ 0) (hs : ¬ IsSquare 836) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 836 % 2 ∧
      836 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 4, 4, 2, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 4, 2, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_837 (hc : 837 % 16 ≠ 0) (hs : ¬ IsSquare 837) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 837 % 2 ∧
      837 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 0, 4, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 4, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_838 (hc : 838 % 16 ≠ 0) (hs : ¬ IsSquare 838) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 838 % 2 ∧
      838 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 1, 4, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 4, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_839 (hc : 839 % 16 ≠ 0) (hs : ¬ IsSquare 839) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 839 % 2 ∧
      839 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 4, 2, 2, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 3, 1, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_840 (hc : 840 % 16 ≠ 0) (hs : ¬ IsSquare 840) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 840 % 2 ∧
      840 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 0, 4, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 4, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_841 (hc : 841 % 16 ≠ 0) (hs : ¬ IsSquare 841) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 841 % 2 ∧
      841 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd ⟨29, by norm_num⟩ hs
private theorem exists_842 (hc : 842 % 16 ≠ 0) (hs : ¬ IsSquare 842) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 842 % 2 ∧
      842 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 4, 2, 2, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2, 3, 0, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_843 (hc : 843 % 16 ≠ 0) (hs : ¬ IsSquare 843) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 843 % 2 ∧
      843 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 0, 2, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 5, 1, 2, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_844 (hc : 844 % 16 ≠ 0) (hs : ¬ IsSquare 844) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 844 % 2 ∧
      844 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 1, 2, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 4, 2, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_845 (hc : 845 % 16 ≠ 0) (hs : ¬ IsSquare 845) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 845 % 2 ∧
      845 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 0, 4, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 4, 3, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_846 (hc : 846 % 16 ≠ 0) (hs : ¬ IsSquare 846) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 846 % 2 ∧
      846 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 0, 2, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 4, 3, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_847 (hc : 847 % 16 ≠ 0) (hs : ¬ IsSquare 847) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 847 % 2 ∧
      847 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 1, 2, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 3, 0, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_848 (hc : 848 % 16 ≠ 0) (hs : ¬ IsSquare 848) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 848 % 2 ∧
      848 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd (by decide) hc
private theorem exists_849 (hc : 849 % 16 ≠ 0) (hs : ¬ IsSquare 849) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 849 % 2 ∧
      849 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨6, 1, 1, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 4, 3, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_850 (hc : 850 % 16 ≠ 0) (hs : ¬ IsSquare 850) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 850 % 2 ∧
      850 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨11, 3, 3, 0, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 2, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_851 (hc : 851 % 16 ≠ 0) (hs : ¬ IsSquare 851) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 851 % 2 ∧
      851 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 0, 2, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2, 3, 0, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_852 (hc : 852 % 16 ≠ 0) (hs : ¬ IsSquare 852) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 852 % 2 ∧
      852 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 5, 3, 2, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 3, 2, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_853 (hc : 853 % 16 ≠ 0) (hs : ¬ IsSquare 853) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 853 % 2 ∧
      853 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 2, 4, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 4, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_854 (hc : 854 % 16 ≠ 0) (hs : ¬ IsSquare 854) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 854 % 2 ∧
      854 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨4, 4, 2, 2, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 4, 3, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_855 (hc : 855 % 16 ≠ 0) (hs : ¬ IsSquare 855) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 855 % 2 ∧
      855 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 5, 3, 2, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5, 3, 2, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_856 (hc : 856 % 16 ≠ 0) (hs : ¬ IsSquare 856) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 856 % 2 ∧
      856 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 2, 4, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 4, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_857 (hc : 857 % 16 ≠ 0) (hs : ¬ IsSquare 857) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 857 % 2 ∧
      857 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨5, 4, 4, 2, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4, 4, 2, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_858 (hc : 858 % 16 ≠ 0) (hs : ¬ IsSquare 858) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 858 % 2 ∧
      858 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 5, 3, 2, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 2, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_859 (hc : 859 % 16 ≠ 0) (hs : ¬ IsSquare 859) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 859 % 2 ∧
      859 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 2, 2, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 0, 3, 0, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_860 (hc : 860 % 16 ≠ 0) (hs : ¬ IsSquare 860) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 860 % 2 ∧
      860 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 5, 3, 2, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 3, 2, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_861 (hc : 861 % 16 ≠ 0) (hs : ¬ IsSquare 861) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 861 % 2 ∧
      861 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 5, 3, 2, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 4, 3, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_862 (hc : 862 % 16 ≠ 0) (hs : ¬ IsSquare 862) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 862 % 2 ∧
      862 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 2, 2, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1, 4, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_863 (hc : 863 % 16 ≠ 0) (hs : ¬ IsSquare 863) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 863 % 2 ∧
      863 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨5, 4, 2, 2, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5, 3, 2, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_864 (hc : 864 % 16 ≠ 0) (hs : ¬ IsSquare 864) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 864 % 2 ∧
      864 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd (by decide) hc
private theorem exists_865 (hc : 865 % 16 ≠ 0) (hs : ¬ IsSquare 865) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 865 % 2 ∧
      865 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 4, 4, 0, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 5, 2, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_866 (hc : 866 % 16 ≠ 0) (hs : ¬ IsSquare 866) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 866 % 2 ∧
      866 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 5, 3, 2, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 2, 3, 1, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_867 (hc : 867 % 16 ≠ 0) (hs : ¬ IsSquare 867) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 867 % 2 ∧
      867 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 2, 2, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 5, 3, 2, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_868 (hc : 868 % 16 ≠ 0) (hs : ¬ IsSquare 868) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 868 % 2 ∧
      868 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 4, 4, 0, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 3, 2, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_869 (hc : 869 % 16 ≠ 0) (hs : ¬ IsSquare 869) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 869 % 2 ∧
      869 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 4, 4, 1, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 4, 3, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_870 (hc : 870 % 16 ≠ 0) (hs : ¬ IsSquare 870) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 870 % 2 ∧
      870 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨8, 4, 0, 2, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1, 4, 3, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_871 (hc : 871 % 16 ≠ 0) (hs : ¬ IsSquare 871) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 871 % 2 ∧
      871 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨12, 5, 1, 1, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 3, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_872 (hc : 872 % 16 ≠ 0) (hs : ¬ IsSquare 872) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 872 % 2 ∧
      872 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 4, 4, 1, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 0, 4, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_873 (hc : 873 % 16 ≠ 0) (hs : ¬ IsSquare 873) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 873 % 2 ∧
      873 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 4, 4, 0, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 4, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_874 (hc : 874 % 16 ≠ 0) (hs : ¬ IsSquare 874) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 874 % 2 ∧
      874 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨4, 2, 2, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 3, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_875 (hc : 875 % 16 ≠ 0) (hs : ¬ IsSquare 875) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 875 % 2 ∧
      875 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨7, 2, 0, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 3, 2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_876 (hc : 876 % 16 ≠ 0) (hs : ¬ IsSquare 876) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 876 % 2 ∧
      876 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨5, 5, 3, 2, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 3, 2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_877 (hc : 877 % 16 ≠ 0) (hs : ¬ IsSquare 877) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 877 % 2 ∧
      877 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 4, 4, 1, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2, 4, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_878 (hc : 878 % 16 ≠ 0) (hs : ¬ IsSquare 878) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 878 % 2 ∧
      878 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨6, 0, 2, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 3, 2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_879 (hc : 879 % 16 ≠ 0) (hs : ¬ IsSquare 879) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 879 % 2 ∧
      879 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨6, 1, 2, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3, 2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_880 (hc : 880 % 16 ≠ 0) (hs : ¬ IsSquare 880) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 880 % 2 ∧
      880 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd (by decide) hc
private theorem exists_881 (hc : 881 % 16 ≠ 0) (hs : ¬ IsSquare 881) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 881 % 2 ∧
      881 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨7, 4, 4, 2, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 4, 3, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_882 (hc : 882 % 16 ≠ 0) (hs : ¬ IsSquare 882) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 882 % 2 ∧
      882 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨5, 5, 3, 2, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 3, 2, 0, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_883 (hc : 883 % 16 ≠ 0) (hs : ¬ IsSquare 883) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 883 % 2 ∧
      883 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨5, 2, 2, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 0, 3, 2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_884 (hc : 884 % 16 ≠ 0) (hs : ¬ IsSquare 884) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 884 % 2 ∧
      884 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 5, 3, 0, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 3, 2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_885 (hc : 885 % 16 ≠ 0) (hs : ¬ IsSquare 885) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 885 % 2 ∧
      885 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨7, 0, 4, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2, 4, 3, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_886 (hc : 886 % 16 ≠ 0) (hs : ¬ IsSquare 886) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 886 % 2 ∧
      886 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨7, 1, 4, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 3, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_887 (hc : 887 % 16 ≠ 0) (hs : ¬ IsSquare 887) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 887 % 2 ∧
      887 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 5, 3, 0, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 5, 3, 2, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_888 (hc : 888 % 16 ≠ 0) (hs : ¬ IsSquare 888) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 888 % 2 ∧
      888 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 5, 3, 1, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 2, 4, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_889 (hc : 889 % 16 ≠ 0) (hs : ¬ IsSquare 889) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 889 % 2 ∧
      889 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨5, 4, 4, 0, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4, 4, 2, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_890 (hc : 890 % 16 ≠ 0) (hs : ¬ IsSquare 890) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 890 % 2 ∧
      890 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨8, 2, 0, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 0, 3, 2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_891 (hc : 891 % 16 ≠ 0) (hs : ¬ IsSquare 891) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 891 % 2 ∧
      891 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 5, 3, 1, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 3, 2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_892 (hc : 892 % 16 ≠ 0) (hs : ¬ IsSquare 892) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 892 % 2 ∧
      892 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 3, 0, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 3, 0, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_893 (hc : 893 % 16 ≠ 0) (hs : ¬ IsSquare 893) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 893 % 2 ∧
      893 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨5, 4, 4, 1, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 0, 4, 3, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_894 (hc : 894 % 16 ≠ 0) (hs : ¬ IsSquare 894) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 894 % 2 ∧
      894 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 3, 1, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 3, 2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_895 (hc : 895 % 16 ≠ 0) (hs : ¬ IsSquare 895) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 895 % 2 ∧
      895 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 3, 0, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 3, 0, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_896 (hc : 896 % 16 ≠ 0) (hs : ¬ IsSquare 896) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 896 % 2 ∧
      896 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd (by decide) hc
private theorem exists_897 (hc : 897 % 16 ≠ 0) (hs : ¬ IsSquare 897) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 897 % 2 ∧
      897 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 3, 1, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 4, 0, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_898 (hc : 898 % 16 ≠ 0) (hs : ¬ IsSquare 898) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 898 % 2 ∧
      898 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨9, 5, 2, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 5, 2, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_899 (hc : 899 % 16 ≠ 0) (hs : ¬ IsSquare 899) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 899 % 2 ∧
      899 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨4, 5, 3, 0, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 3, 1, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_900 (hc : 900 % 16 ≠ 0) (hs : ¬ IsSquare 900) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 900 % 2 ∧
      900 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd ⟨30, by norm_num⟩ hs

private theorem block_751_775 (n : ℕ) (hlo : 751 ≤ n) (hhi : n ≤ 775) (h0 : n % 16 ≠ 0) (h1 : ¬ IsSquare n) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = n % 2 ∧
      n = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  interval_cases n
  · exact exists_751 h0 h1
  · exact exists_752 h0 h1
  · exact exists_753 h0 h1
  · exact exists_754 h0 h1
  · exact exists_755 h0 h1
  · exact exists_756 h0 h1
  · exact exists_757 h0 h1
  · exact exists_758 h0 h1
  · exact exists_759 h0 h1
  · exact exists_760 h0 h1
  · exact exists_761 h0 h1
  · exact exists_762 h0 h1
  · exact exists_763 h0 h1
  · exact exists_764 h0 h1
  · exact exists_765 h0 h1
  · exact exists_766 h0 h1
  · exact exists_767 h0 h1
  · exact exists_768 h0 h1
  · exact exists_769 h0 h1
  · exact exists_770 h0 h1
  · exact exists_771 h0 h1
  · exact exists_772 h0 h1
  · exact exists_773 h0 h1
  · exact exists_774 h0 h1
  · exact exists_775 h0 h1
private theorem block_776_800 (n : ℕ) (hlo : 776 ≤ n) (hhi : n ≤ 800) (h0 : n % 16 ≠ 0) (h1 : ¬ IsSquare n) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = n % 2 ∧
      n = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  interval_cases n
  · exact exists_776 h0 h1
  · exact exists_777 h0 h1
  · exact exists_778 h0 h1
  · exact exists_779 h0 h1
  · exact exists_780 h0 h1
  · exact exists_781 h0 h1
  · exact exists_782 h0 h1
  · exact exists_783 h0 h1
  · exact exists_784 h0 h1
  · exact exists_785 h0 h1
  · exact exists_786 h0 h1
  · exact exists_787 h0 h1
  · exact exists_788 h0 h1
  · exact exists_789 h0 h1
  · exact exists_790 h0 h1
  · exact exists_791 h0 h1
  · exact exists_792 h0 h1
  · exact exists_793 h0 h1
  · exact exists_794 h0 h1
  · exact exists_795 h0 h1
  · exact exists_796 h0 h1
  · exact exists_797 h0 h1
  · exact exists_798 h0 h1
  · exact exists_799 h0 h1
  · exact exists_800 h0 h1
private theorem block_801_825 (n : ℕ) (hlo : 801 ≤ n) (hhi : n ≤ 825) (h0 : n % 16 ≠ 0) (h1 : ¬ IsSquare n) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = n % 2 ∧
      n = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  interval_cases n
  · exact exists_801 h0 h1
  · exact exists_802 h0 h1
  · exact exists_803 h0 h1
  · exact exists_804 h0 h1
  · exact exists_805 h0 h1
  · exact exists_806 h0 h1
  · exact exists_807 h0 h1
  · exact exists_808 h0 h1
  · exact exists_809 h0 h1
  · exact exists_810 h0 h1
  · exact exists_811 h0 h1
  · exact exists_812 h0 h1
  · exact exists_813 h0 h1
  · exact exists_814 h0 h1
  · exact exists_815 h0 h1
  · exact exists_816 h0 h1
  · exact exists_817 h0 h1
  · exact exists_818 h0 h1
  · exact exists_819 h0 h1
  · exact exists_820 h0 h1
  · exact exists_821 h0 h1
  · exact exists_822 h0 h1
  · exact exists_823 h0 h1
  · exact exists_824 h0 h1
  · exact exists_825 h0 h1
private theorem block_826_850 (n : ℕ) (hlo : 826 ≤ n) (hhi : n ≤ 850) (h0 : n % 16 ≠ 0) (h1 : ¬ IsSquare n) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = n % 2 ∧
      n = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  interval_cases n
  · exact exists_826 h0 h1
  · exact exists_827 h0 h1
  · exact exists_828 h0 h1
  · exact exists_829 h0 h1
  · exact exists_830 h0 h1
  · exact exists_831 h0 h1
  · exact exists_832 h0 h1
  · exact exists_833 h0 h1
  · exact exists_834 h0 h1
  · exact exists_835 h0 h1
  · exact exists_836 h0 h1
  · exact exists_837 h0 h1
  · exact exists_838 h0 h1
  · exact exists_839 h0 h1
  · exact exists_840 h0 h1
  · exact exists_841 h0 h1
  · exact exists_842 h0 h1
  · exact exists_843 h0 h1
  · exact exists_844 h0 h1
  · exact exists_845 h0 h1
  · exact exists_846 h0 h1
  · exact exists_847 h0 h1
  · exact exists_848 h0 h1
  · exact exists_849 h0 h1
  · exact exists_850 h0 h1
private theorem block_851_875 (n : ℕ) (hlo : 851 ≤ n) (hhi : n ≤ 875) (h0 : n % 16 ≠ 0) (h1 : ¬ IsSquare n) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = n % 2 ∧
      n = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  interval_cases n
  · exact exists_851 h0 h1
  · exact exists_852 h0 h1
  · exact exists_853 h0 h1
  · exact exists_854 h0 h1
  · exact exists_855 h0 h1
  · exact exists_856 h0 h1
  · exact exists_857 h0 h1
  · exact exists_858 h0 h1
  · exact exists_859 h0 h1
  · exact exists_860 h0 h1
  · exact exists_861 h0 h1
  · exact exists_862 h0 h1
  · exact exists_863 h0 h1
  · exact exists_864 h0 h1
  · exact exists_865 h0 h1
  · exact exists_866 h0 h1
  · exact exists_867 h0 h1
  · exact exists_868 h0 h1
  · exact exists_869 h0 h1
  · exact exists_870 h0 h1
  · exact exists_871 h0 h1
  · exact exists_872 h0 h1
  · exact exists_873 h0 h1
  · exact exists_874 h0 h1
  · exact exists_875 h0 h1
private theorem block_876_900 (n : ℕ) (hlo : 876 ≤ n) (hhi : n ≤ 900) (h0 : n % 16 ≠ 0) (h1 : ¬ IsSquare n) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = n % 2 ∧
      n = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  interval_cases n
  · exact exists_876 h0 h1
  · exact exists_877 h0 h1
  · exact exists_878 h0 h1
  · exact exists_879 h0 h1
  · exact exists_880 h0 h1
  · exact exists_881 h0 h1
  · exact exists_882 h0 h1
  · exact exists_883 h0 h1
  · exact exists_884 h0 h1
  · exact exists_885 h0 h1
  · exact exists_886 h0 h1
  · exact exists_887 h0 h1
  · exact exists_888 h0 h1
  · exact exists_889 h0 h1
  · exact exists_890 h0 h1
  · exact exists_891 h0 h1
  · exact exists_892 h0 h1
  · exact exists_893 h0 h1
  · exact exists_894 h0 h1
  · exact exists_895 h0 h1
  · exact exists_896 h0 h1
  · exact exists_897 h0 h1
  · exact exists_898 h0 h1
  · exact exists_899 h0 h1
  · exact exists_900 h0 h1

private theorem of_range (n : ℕ) (hlo : 751 ≤ n) (hN : n ≤ 900) (h0 : n % 16 ≠ 0) (h1 : ¬ IsSquare n) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = n % 2 ∧
      n = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  rcases Nat.lt_or_ge n 776 with h776 | h776
  · exact block_751_775 n hlo (Nat.lt_succ_iff.mp h776) h0 h1
  rcases Nat.lt_or_ge n 801 with h801 | h801
  · exact block_776_800 n h776 (Nat.lt_succ_iff.mp h801) h0 h1
  rcases Nat.lt_or_ge n 826 with h826 | h826
  · exact block_801_825 n h801 (Nat.lt_succ_iff.mp h826) h0 h1
  rcases Nat.lt_or_ge n 851 with h851 | h851
  · exact block_826_850 n h826 (Nat.lt_succ_iff.mp h851) h0 h1
  rcases Nat.lt_or_ge n 876 with h876 | h876
  · exact block_851_875 n h851 (Nat.lt_succ_iff.mp h876) h0 h1
  exact block_876_900 n h876 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 750 < n → n ≤ 900 → n % 16 ≠ 0 → ¬ IsSquare n → ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = n % 2 ∧
      n = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4

def H2 : Prop := ∀ n : ℕ, 900 < n → n % 16 ≠ 0 → ¬ IsSquare n → ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = n % 2 ∧
      n = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 751 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a350088_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 900
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a350088_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
