import OMAReductions.R_oeis_a350088_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a350088.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1050 (cases in [901, 1050]). -/

namespace OMA.R_oeis_a350088_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_901 (hc : 901 % 16 ≠ 0) (hs : ¬ IsSquare 901) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 901 % 2 ∧
      901 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨7, 2, 4, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 4, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_902 (hc : 902 % 16 ≠ 0) (hs : ¬ IsSquare 902) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 902 % 2 ∧
      902 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 3, 1, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 3, 0, 1, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_903 (hc : 903 % 16 ≠ 0) (hs : ¬ IsSquare 903) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 903 % 2 ∧
      903 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨4, 5, 3, 1, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 5, 1, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_904 (hc : 904 % 16 ≠ 0) (hs : ¬ IsSquare 904) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 904 % 2 ∧
      904 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨6, 4, 4, 1, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 4, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_905 (hc : 905 % 16 ≠ 0) (hs : ¬ IsSquare 905) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 905 % 2 ∧
      905 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 4, 3, 0, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 0, 0, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_906 (hc : 906 % 16 ≠ 0) (hs : ¬ IsSquare 906) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 906 % 2 ∧
      906 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨7, 5, 3, 2, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2, 3, 2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_907 (hc : 907 % 16 ≠ 0) (hs : ¬ IsSquare 907) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 907 % 2 ∧
      907 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨4, 3, 0, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 1, 0, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_908 (hc : 908 % 16 ≠ 0) (hs : ¬ IsSquare 908) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 908 % 2 ∧
      908 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 4, 3, 0, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 0, 0, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_909 (hc : 909 % 16 ≠ 0) (hs : ¬ IsSquare 909) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 909 % 2 ∧
      909 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 4, 3, 1, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 0, 1, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_910 (hc : 910 % 16 ≠ 0) (hs : ¬ IsSquare 910) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 910 % 2 ∧
      910 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨10, 0, 0, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 1, 0, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_911 (hc : 911 % 16 ≠ 0) (hs : ¬ IsSquare 911) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 911 % 2 ∧
      911 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨10, 1, 0, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 1, 1, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_912 (hc : 912 % 16 ≠ 0) (hs : ¬ IsSquare 912) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 912 % 2 ∧
      912 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd (by decide) hc
private theorem exists_913 (hc : 913 % 16 ≠ 0) (hs : ¬ IsSquare 913) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 913 % 2 ∧
      913 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 4, 3, 0, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 0, 0, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_914 (hc : 914 % 16 ≠ 0) (hs : ¬ IsSquare 914) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 914 % 2 ∧
      914 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨11, 3, 3, 2, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 1, 1, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_915 (hc : 915 % 16 ≠ 0) (hs : ¬ IsSquare 915) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 915 % 2 ∧
      915 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨8, 5, 3, 2, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 1, 0, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_916 (hc : 916 % 16 ≠ 0) (hs : ¬ IsSquare 916) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 916 % 2 ∧
      916 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨5, 3, 0, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 3, 0, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_917 (hc : 917 % 16 ≠ 0) (hs : ¬ IsSquare 917) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 917 % 2 ∧
      917 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 4, 3, 1, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 0, 1, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_918 (hc : 918 % 16 ≠ 0) (hs : ¬ IsSquare 918) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 918 % 2 ∧
      918 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 3, 4, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 4, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_919 (hc : 919 % 16 ≠ 0) (hs : ¬ IsSquare 919) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 919 % 2 ∧
      919 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨6, 5, 3, 0, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5, 3, 0, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_920 (hc : 920 % 16 ≠ 0) (hs : ¬ IsSquare 920) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 920 % 2 ∧
      920 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨4, 4, 3, 0, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 3, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_921 (hc : 921 % 16 ≠ 0) (hs : ¬ IsSquare 921) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 921 % 2 ∧
      921 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 3, 4, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 4, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_922 (hc : 922 % 16 ≠ 0) (hs : ¬ IsSquare 922) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 922 % 2 ∧
      922 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨8, 2, 2, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 1, 0, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_923 (hc : 923 % 16 ≠ 0) (hs : ¬ IsSquare 923) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 923 % 2 ∧
      923 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨6, 5, 3, 1, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5, 3, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_924 (hc : 924 % 16 ≠ 0) (hs : ¬ IsSquare 924) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 924 % 2 ∧
      924 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 3, 2, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 3, 0, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_925 (hc : 925 % 16 ≠ 0) (hs : ¬ IsSquare 925) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 925 % 2 ∧
      925 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨14, 3, 3, 0, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4, 4, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_926 (hc : 926 % 16 ≠ 0) (hs : ¬ IsSquare 926) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 926 % 2 ∧
      926 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 3, 4, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 4, 3, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_927 (hc : 927 % 16 ≠ 0) (hs : ¬ IsSquare 927) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 927 % 2 ∧
      927 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 3, 2, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 3, 3, 0, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_928 (hc : 928 % 16 ≠ 0) (hs : ¬ IsSquare 928) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 928 % 2 ∧
      928 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd (by decide) hc
private theorem exists_929 (hc : 929 % 16 ≠ 0) (hs : ¬ IsSquare 929) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 929 % 2 ∧
      929 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 4, 4, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 4, 3, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_930 (hc : 930 % 16 ≠ 0) (hs : ¬ IsSquare 930) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 930 % 2 ∧
      930 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨19, 3, 1, 0, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 5, 2, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_931 (hc : 931 % 16 ≠ 0) (hs : ¬ IsSquare 931) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 931 % 2 ∧
      931 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨11, 0, 0, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 5, 3, 0, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_932 (hc : 932 % 16 ≠ 0) (hs : ¬ IsSquare 932) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 932 % 2 ∧
      932 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 4, 4, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 4, 4, 0, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_933 (hc : 933 % 16 ≠ 0) (hs : ¬ IsSquare 933) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 933 % 2 ∧
      933 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 0, 4, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 3, 4, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_934 (hc : 934 % 16 ≠ 0) (hs : ¬ IsSquare 934) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 934 % 2 ∧
      934 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 1, 4, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 4, 3, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_935 (hc : 935 % 16 ≠ 0) (hs : ¬ IsSquare 935) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 935 % 2 ∧
      935 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨12, 5, 3, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 5, 3, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_936 (hc : 936 % 16 ≠ 0) (hs : ¬ IsSquare 936) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 936 % 2 ∧
      936 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 0, 4, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 4, 4, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_937 (hc : 937 % 16 ≠ 0) (hs : ¬ IsSquare 937) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 937 % 2 ∧
      937 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 1, 4, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 2, 0, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_938 (hc : 938 % 16 ≠ 0) (hs : ¬ IsSquare 938) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 938 % 2 ∧
      938 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨9, 5, 3, 2, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 0, 3, 2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_939 (hc : 939 % 16 ≠ 0) (hs : ¬ IsSquare 939) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 939 % 2 ∧
      939 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨4, 3, 2, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2, 3, 2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_940 (hc : 940 % 16 ≠ 0) (hs : ¬ IsSquare 940) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 940 % 2 ∧
      940 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨6, 4, 3, 0, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 2, 0, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_941 (hc : 941 % 16 ≠ 0) (hs : ¬ IsSquare 941) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 941 % 2 ∧
      941 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 0, 4, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 2, 1, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_942 (hc : 942 % 16 ≠ 0) (hs : ¬ IsSquare 942) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 942 % 2 ∧
      942 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 1, 4, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3, 4, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_943 (hc : 943 % 16 ≠ 0) (hs : ¬ IsSquare 943) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 943 % 2 ∧
      943 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨10, 1, 2, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 5, 3, 1, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_944 (hc : 944 % 16 ≠ 0) (hs : ¬ IsSquare 944) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 944 % 2 ∧
      944 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd (by decide) hc
private theorem exists_945 (hc : 945 % 16 ≠ 0) (hs : ¬ IsSquare 945) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 945 % 2 ∧
      945 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨9, 4, 4, 0, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 2, 0, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_946 (hc : 946 % 16 ≠ 0) (hs : ¬ IsSquare 946) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 946 % 2 ∧
      946 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨15, 5, 0, 0, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 4, 1, 1, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_947 (hc : 947 % 16 ≠ 0) (hs : ¬ IsSquare 947) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 947 % 2 ∧
      947 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨8, 5, 3, 0, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2, 3, 0, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_948 (hc : 948 % 16 ≠ 0) (hs : ¬ IsSquare 948) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 948 % 2 ∧
      948 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 5, 3, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨24, 2, 2, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_949 (hc : 949 % 16 ≠ 0) (hs : ¬ IsSquare 949) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 949 % 2 ∧
      949 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 2, 4, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 2, 1, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_950 (hc : 950 % 16 ≠ 0) (hs : ¬ IsSquare 950) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 950 % 2 ∧
      950 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 5, 0, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 0, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_951 (hc : 951 % 16 ≠ 0) (hs : ¬ IsSquare 951) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 951 % 2 ∧
      951 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 5, 3, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 5, 3, 0, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_952 (hc : 952 % 16 ≠ 0) (hs : ¬ IsSquare 952) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 952 % 2 ∧
      952 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 5, 1, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 1, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_953 (hc : 953 % 16 ≠ 0) (hs : ¬ IsSquare 953) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 953 % 2 ∧
      953 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 5, 0, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5, 0, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_954 (hc : 954 % 16 ≠ 0) (hs : ¬ IsSquare 954) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 954 % 2 ∧
      954 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨12, 0, 0, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 2, 3, 2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_955 (hc : 955 % 16 ≠ 0) (hs : ¬ IsSquare 955) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 955 % 2 ∧
      955 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 5, 1, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5, 1, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_956 (hc : 956 % 16 ≠ 0) (hs : ¬ IsSquare 956) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 956 % 2 ∧
      956 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 5, 0, 3, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 3, 2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_957 (hc : 957 % 16 ≠ 0) (hs : ¬ IsSquare 957) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 957 % 2 ∧
      957 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 2, 4, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4, 0, 1, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_958 (hc : 958 % 16 ≠ 0) (hs : ¬ IsSquare 958) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 958 % 2 ∧
      958 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 5, 1, 3, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 0, 3, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_959 (hc : 959 % 16 ≠ 0) (hs : ¬ IsSquare 959) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 959 % 2 ∧
      959 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 5, 0, 3, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 3, 2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_960 (hc : 960 % 16 ≠ 0) (hs : ¬ IsSquare 960) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 960 % 2 ∧
      960 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd (by decide) hc
private theorem exists_961 (hc : 961 % 16 ≠ 0) (hs : ¬ IsSquare 961) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 961 % 2 ∧
      961 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd ⟨31, by norm_num⟩ hs
private theorem exists_962 (hc : 962 % 16 ≠ 0) (hs : ¬ IsSquare 962) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 962 % 2 ∧
      962 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨13, 3, 3, 2, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 3, 0, 2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_963 (hc : 963 % 16 ≠ 0) (hs : ¬ IsSquare 963) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 963 % 2 ∧
      963 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨4, 5, 3, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5, 1, 3, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_964 (hc : 964 % 16 ≠ 0) (hs : ¬ IsSquare 964) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 964 % 2 ∧
      964 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 5, 0, 3, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 4, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_965 (hc : 965 % 16 ≠ 0) (hs : ¬ IsSquare 965) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 965 % 2 ∧
      965 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨4, 5, 0, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 4, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_966 (hc : 966 % 16 ≠ 0) (hs : ¬ IsSquare 966) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 966 % 2 ∧
      966 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 5, 1, 3, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 4, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_967 (hc : 967 % 16 ≠ 0) (hs : ¬ IsSquare 967) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 967 % 2 ∧
      967 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨4, 5, 1, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 5, 1, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_968 (hc : 968 % 16 ≠ 0) (hs : ¬ IsSquare 968) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 968 % 2 ∧
      968 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨6, 0, 4, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 4, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_969 (hc : 969 % 16 ≠ 0) (hs : ¬ IsSquare 969) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 969 % 2 ∧
      969 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 4, 3, 2, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 0, 2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_970 (hc : 970 % 16 ≠ 0) (hs : ¬ IsSquare 970) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 970 % 2 ∧
      970 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨12, 2, 0, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 4, 1, 0, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_971 (hc : 971 % 16 ≠ 0) (hs : ¬ IsSquare 971) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 971 % 2 ∧
      971 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨4, 5, 0, 3, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 1, 2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_972 (hc : 972 % 16 ≠ 0) (hs : ¬ IsSquare 972) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 972 % 2 ∧
      972 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 4, 3, 2, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 0, 2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_973 (hc : 973 % 16 ≠ 0) (hs : ¬ IsSquare 973) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 973 % 2 ∧
      973 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 0, 3, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 0, 3, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_974 (hc : 974 % 16 ≠ 0) (hs : ¬ IsSquare 974) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 974 % 2 ∧
      974 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 1, 3, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 0, 3, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_975 (hc : 975 % 16 ≠ 0) (hs : ¬ IsSquare 975) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 975 % 2 ∧
      975 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨13, 4, 0, 2, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 1, 3, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_976 (hc : 976 % 16 ≠ 0) (hs : ¬ IsSquare 976) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 976 % 2 ∧
      976 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd (by decide) hc
private theorem exists_977 (hc : 977 % 16 ≠ 0) (hs : ¬ IsSquare 977) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 977 % 2 ∧
      977 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 1, 3, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 0, 3, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_978 (hc : 978 % 16 ≠ 0) (hs : ¬ IsSquare 978) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 978 % 2 ∧
      978 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨11, 5, 3, 2, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 1, 3, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_979 (hc : 979 % 16 ≠ 0) (hs : ¬ IsSquare 979) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 979 % 2 ∧
      979 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨11, 2, 2, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1, 3, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_980 (hc : 980 % 16 ≠ 0) (hs : ¬ IsSquare 980) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 980 % 2 ∧
      980 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨5, 5, 0, 3, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 3, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_981 (hc : 981 % 16 ≠ 0) (hs : ¬ IsSquare 981) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 981 % 2 ∧
      981 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 0, 3, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 4, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_982 (hc : 982 % 16 ≠ 0) (hs : ¬ IsSquare 982) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 982 % 2 ∧
      982 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 5, 2, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 2, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_983 (hc : 983 % 16 ≠ 0) (hs : ¬ IsSquare 983) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 983 % 2 ∧
      983 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨6, 5, 3, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5, 3, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_984 (hc : 984 % 16 ≠ 0) (hs : ¬ IsSquare 984) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 984 % 2 ∧
      984 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨4, 4, 3, 2, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 4, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_985 (hc : 985 % 16 ≠ 0) (hs : ¬ IsSquare 985) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 985 % 2 ∧
      985 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 5, 2, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5, 2, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_986 (hc : 986 % 16 ≠ 0) (hs : ¬ IsSquare 986) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 986 % 2 ∧
      986 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨12, 0, 2, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 1, 2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_987 (hc : 987 % 16 ≠ 0) (hs : ¬ IsSquare 987) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 987 % 2 ∧
      987 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨6, 5, 1, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 5, 1, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_988 (hc : 988 % 16 ≠ 0) (hs : ¬ IsSquare 988) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 988 % 2 ∧
      988 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 5, 2, 3, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 3, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_989 (hc : 989 % 16 ≠ 0) (hs : ¬ IsSquare 989) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 989 % 2 ∧
      989 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 2, 3, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 0, 3, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_990 (hc : 990 % 16 ≠ 0) (hs : ¬ IsSquare 990) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 990 % 2 ∧
      990 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 5, 2, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 2, 3, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_991 (hc : 991 % 16 ≠ 0) (hs : ¬ IsSquare 991) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 991 % 2 ∧
      991 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 5, 2, 3, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 1, 3, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_992 (hc : 992 % 16 ≠ 0) (hs : ¬ IsSquare 992) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 992 % 2 ∧
      992 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd (by decide) hc
private theorem exists_993 (hc : 993 % 16 ≠ 0) (hs : ¬ IsSquare 993) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 993 % 2 ∧
      993 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨5, 4, 3, 2, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5, 2, 3, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_994 (hc : 994 % 16 ≠ 0) (hs : ¬ IsSquare 994) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 994 % 2 ∧
      994 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨19, 3, 1, 2, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 1, 3, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_995 (hc : 995 % 16 ≠ 0) (hs : ¬ IsSquare 995) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 995 % 2 ∧
      995 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨12, 5, 3, 2, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 5, 3, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_996 (hc : 996 % 16 ≠ 0) (hs : ¬ IsSquare 996) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 996 % 2 ∧
      996 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 5, 2, 3, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2, 4, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_997 (hc : 997 % 16 ≠ 0) (hs : ¬ IsSquare 997) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 997 % 2 ∧
      997 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 2, 3, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 0, 3, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_998 (hc : 998 % 16 ≠ 0) (hs : ¬ IsSquare 998) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 998 % 2 ∧
      998 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨5, 1, 3, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 2, 3, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_999 (hc : 999 % 16 ≠ 0) (hs : ¬ IsSquare 999) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 999 % 2 ∧
      999 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 0, 4, 0, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 1, 3, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000 (hc : 1000 % 16 ≠ 0) (hs : ¬ IsSquare 1000) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 1000 % 2 ∧
      1000 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 1, 4, 0, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1, 1, 3, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001 (hc : 1001 % 16 ≠ 0) (hs : ¬ IsSquare 1001) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 1001 % 2 ∧
      1001 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨12, 5, 3, 2, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 2, 2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1002 (hc : 1002 % 16 ≠ 0) (hs : ¬ IsSquare 1002) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 1002 % 2 ∧
      1002 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 0, 4, 0, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1, 0, 2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1003 (hc : 1003 % 16 ≠ 0) (hs : ¬ IsSquare 1003) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 1003 % 2 ∧
      1003 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 0, 4, 1, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 5, 3, 2, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1004 (hc : 1004 % 16 ≠ 0) (hs : ¬ IsSquare 1004) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 1004 % 2 ∧
      1004 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 1, 4, 1, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 2, 2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1005 (hc : 1005 % 16 ≠ 0) (hs : ¬ IsSquare 1005) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 1005 % 2 ∧
      1005 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨13, 0, 4, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 2, 3, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1006 (hc : 1006 % 16 ≠ 0) (hs : ¬ IsSquare 1006) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 1006 % 2 ∧
      1006 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 0, 4, 1, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 2, 3, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1007 (hc : 1007 % 16 ≠ 0) (hs : ¬ IsSquare 1007) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 1007 % 2 ∧
      1007 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 1, 4, 1, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 1, 3, 0, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1008 (hc : 1008 % 16 ≠ 0) (hs : ¬ IsSquare 1008) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 1008 % 2 ∧
      1008 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd (by decide) hc
private theorem exists_1009 (hc : 1009 % 16 ≠ 0) (hs : ¬ IsSquare 1009) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 1009 % 2 ∧
      1009 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨6, 1, 3, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 2, 3, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1010 (hc : 1010 % 16 ≠ 0) (hs : ¬ IsSquare 1010) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 1010 % 2 ∧
      1010 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨15, 5, 0, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 0, 1, 3, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1011 (hc : 1011 % 16 ≠ 0) (hs : ¬ IsSquare 1011) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 1011 % 2 ∧
      1011 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 0, 4, 1, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 1, 3, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1012 (hc : 1012 % 16 ≠ 0) (hs : ¬ IsSquare 1012) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 1012 % 2 ∧
      1012 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 1, 4, 1, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 3, 3, 0, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1013 (hc : 1013 % 16 ≠ 0) (hs : ¬ IsSquare 1013) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 1013 % 2 ∧
      1013 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨5, 2, 3, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 0, 2, 3, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1014 (hc : 1014 % 16 ≠ 0) (hs : ¬ IsSquare 1014) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 1014 % 2 ∧
      1014 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 3, 4, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 2, 3, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1015 (hc : 1015 % 16 ≠ 0) (hs : ¬ IsSquare 1015) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 1015 % 2 ∧
      1015 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 2, 4, 0, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2, 1, 3, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1016 (hc : 1016 % 16 ≠ 0) (hs : ¬ IsSquare 1016) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 1016 % 2 ∧
      1016 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨15, 5, 3, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 2, 2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1017 (hc : 1017 % 16 ≠ 0) (hs : ¬ IsSquare 1017) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 1017 % 2 ∧
      1017 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 3, 4, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 5, 2, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1018 (hc : 1018 % 16 ≠ 0) (hs : ¬ IsSquare 1018) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 1018 % 2 ∧
      1018 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 2, 4, 0, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 0, 3, 2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1019 (hc : 1019 % 16 ≠ 0) (hs : ¬ IsSquare 1019) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 1019 % 2 ∧
      1019 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 2, 4, 1, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4, 1, 2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1020 (hc : 1020 % 16 ≠ 0) (hs : ¬ IsSquare 1020) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 1020 % 2 ∧
      1020 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨13, 5, 3, 2, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 0, 2, 3, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1021 (hc : 1021 % 16 ≠ 0) (hs : ¬ IsSquare 1021) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 1021 % 2 ∧
      1021 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨7, 0, 3, 3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 2, 3, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1022 (hc : 1022 % 16 ≠ 0) (hs : ¬ IsSquare 1022) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 1022 % 2 ∧
      1022 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 2, 4, 1, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1, 0, 3, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1023 (hc : 1023 % 16 ≠ 0) (hs : ¬ IsSquare 1023) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 1023 % 2 ∧
      1023 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 2, 4, 0, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 0, 1, 3, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1024 (hc : 1024 % 16 ≠ 0) (hs : ¬ IsSquare 1024) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 1024 % 2 ∧
      1024 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd (by decide) hc
private theorem exists_1025 (hc : 1025 % 16 ≠ 0) (hs : ¬ IsSquare 1025) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 1025 % 2 ∧
      1025 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 0, 0, 4, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 0, 4, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1026 (hc : 1026 % 16 ≠ 0) (hs : ¬ IsSquare 1026) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 1026 % 2 ∧
      1026 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 1, 0, 4, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 0, 4, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1027 (hc : 1027 % 16 ≠ 0) (hs : ¬ IsSquare 1027) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 1027 % 2 ∧
      1027 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 0, 1, 4, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 1, 4, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1028 (hc : 1028 % 16 ≠ 0) (hs : ¬ IsSquare 1028) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 1028 % 2 ∧
      1028 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 1, 1, 4, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 1, 4, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1029 (hc : 1029 % 16 ≠ 0) (hs : ¬ IsSquare 1029) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 1029 % 2 ∧
      1029 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 1, 0, 4, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 0, 4, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1030 (hc : 1030 % 16 ≠ 0) (hs : ¬ IsSquare 1030) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 1030 % 2 ∧
      1030 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 0, 1, 4, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 1, 4, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1031 (hc : 1031 % 16 ≠ 0) (hs : ¬ IsSquare 1031) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 1031 % 2 ∧
      1031 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 0, 0, 4, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1, 4, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1032 (hc : 1032 % 16 ≠ 0) (hs : ¬ IsSquare 1032) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 1032 % 2 ∧
      1032 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 1, 0, 4, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 4, 0, 2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1033 (hc : 1033 % 16 ≠ 0) (hs : ¬ IsSquare 1033) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 1033 % 2 ∧
      1033 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 0, 1, 4, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 0, 4, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1034 (hc : 1034 % 16 ≠ 0) (hs : ¬ IsSquare 1034) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 1034 % 2 ∧
      1034 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 1, 1, 4, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 0, 4, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1035 (hc : 1035 % 16 ≠ 0) (hs : ¬ IsSquare 1035) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 1035 % 2 ∧
      1035 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 1, 0, 4, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 1, 4, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1036 (hc : 1036 % 16 ≠ 0) (hs : ¬ IsSquare 1036) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 1036 % 2 ∧
      1036 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 0, 1, 4, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 1, 4, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1037 (hc : 1037 % 16 ≠ 0) (hs : ¬ IsSquare 1037) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 1037 % 2 ∧
      1037 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 1, 1, 4, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 0, 4, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1038 (hc : 1038 % 16 ≠ 0) (hs : ¬ IsSquare 1038) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 1038 % 2 ∧
      1038 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨5, 3, 4, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 1, 4, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1039 (hc : 1039 % 16 ≠ 0) (hs : ¬ IsSquare 1039) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 1039 % 2 ∧
      1039 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 0, 0, 4, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1, 4, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1040 (hc : 1040 % 16 ≠ 0) (hs : ¬ IsSquare 1040) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 1040 % 2 ∧
      1040 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd (by decide) hc
private theorem exists_1041 (hc : 1041 % 16 ≠ 0) (hs : ¬ IsSquare 1041) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 1041 % 2 ∧
      1041 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 2, 0, 4, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 0, 4, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1042 (hc : 1042 % 16 ≠ 0) (hs : ¬ IsSquare 1042) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 1042 % 2 ∧
      1042 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 1, 1, 4, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 0, 4, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1043 (hc : 1043 % 16 ≠ 0) (hs : ¬ IsSquare 1043) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 1043 % 2 ∧
      1043 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 2, 1, 4, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 1, 4, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1044 (hc : 1044 % 16 ≠ 0) (hs : ¬ IsSquare 1044) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 1044 % 2 ∧
      1044 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 2, 0, 4, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 0, 4, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1045 (hc : 1045 % 16 ≠ 0) (hs : ¬ IsSquare 1045) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 1045 % 2 ∧
      1045 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨8, 5, 2, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2, 2, 3, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1046 (hc : 1046 % 16 ≠ 0) (hs : ¬ IsSquare 1046) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 1046 % 2 ∧
      1046 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 5, 0, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 4, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1047 (hc : 1047 % 16 ≠ 0) (hs : ¬ IsSquare 1047) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 1047 % 2 ∧
      1047 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 2, 0, 4, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 5, 3, 2, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1048 (hc : 1048 % 16 ≠ 0) (hs : ¬ IsSquare 1048) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 1048 % 2 ∧
      1048 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 5, 1, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 0, 0, 4, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1049 (hc : 1049 % 16 ≠ 0) (hs : ¬ IsSquare 1049) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 1049 % 2 ∧
      1049 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 2, 1, 4, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 0, 4, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1050 (hc : 1050 % 16 ≠ 0) (hs : ¬ IsSquare 1050) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = 1050 % 2 ∧
      1050 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 2, 0, 4, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 0, 1, 4, 1, by norm_num, by norm_num, by norm_num⟩

private theorem block_901_925 (n : ℕ) (hlo : 901 ≤ n) (hhi : n ≤ 925) (h0 : n % 16 ≠ 0) (h1 : ¬ IsSquare n) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = n % 2 ∧
      n = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  interval_cases n
  · exact exists_901 h0 h1
  · exact exists_902 h0 h1
  · exact exists_903 h0 h1
  · exact exists_904 h0 h1
  · exact exists_905 h0 h1
  · exact exists_906 h0 h1
  · exact exists_907 h0 h1
  · exact exists_908 h0 h1
  · exact exists_909 h0 h1
  · exact exists_910 h0 h1
  · exact exists_911 h0 h1
  · exact exists_912 h0 h1
  · exact exists_913 h0 h1
  · exact exists_914 h0 h1
  · exact exists_915 h0 h1
  · exact exists_916 h0 h1
  · exact exists_917 h0 h1
  · exact exists_918 h0 h1
  · exact exists_919 h0 h1
  · exact exists_920 h0 h1
  · exact exists_921 h0 h1
  · exact exists_922 h0 h1
  · exact exists_923 h0 h1
  · exact exists_924 h0 h1
  · exact exists_925 h0 h1
private theorem block_926_950 (n : ℕ) (hlo : 926 ≤ n) (hhi : n ≤ 950) (h0 : n % 16 ≠ 0) (h1 : ¬ IsSquare n) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = n % 2 ∧
      n = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  interval_cases n
  · exact exists_926 h0 h1
  · exact exists_927 h0 h1
  · exact exists_928 h0 h1
  · exact exists_929 h0 h1
  · exact exists_930 h0 h1
  · exact exists_931 h0 h1
  · exact exists_932 h0 h1
  · exact exists_933 h0 h1
  · exact exists_934 h0 h1
  · exact exists_935 h0 h1
  · exact exists_936 h0 h1
  · exact exists_937 h0 h1
  · exact exists_938 h0 h1
  · exact exists_939 h0 h1
  · exact exists_940 h0 h1
  · exact exists_941 h0 h1
  · exact exists_942 h0 h1
  · exact exists_943 h0 h1
  · exact exists_944 h0 h1
  · exact exists_945 h0 h1
  · exact exists_946 h0 h1
  · exact exists_947 h0 h1
  · exact exists_948 h0 h1
  · exact exists_949 h0 h1
  · exact exists_950 h0 h1
private theorem block_951_975 (n : ℕ) (hlo : 951 ≤ n) (hhi : n ≤ 975) (h0 : n % 16 ≠ 0) (h1 : ¬ IsSquare n) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = n % 2 ∧
      n = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  interval_cases n
  · exact exists_951 h0 h1
  · exact exists_952 h0 h1
  · exact exists_953 h0 h1
  · exact exists_954 h0 h1
  · exact exists_955 h0 h1
  · exact exists_956 h0 h1
  · exact exists_957 h0 h1
  · exact exists_958 h0 h1
  · exact exists_959 h0 h1
  · exact exists_960 h0 h1
  · exact exists_961 h0 h1
  · exact exists_962 h0 h1
  · exact exists_963 h0 h1
  · exact exists_964 h0 h1
  · exact exists_965 h0 h1
  · exact exists_966 h0 h1
  · exact exists_967 h0 h1
  · exact exists_968 h0 h1
  · exact exists_969 h0 h1
  · exact exists_970 h0 h1
  · exact exists_971 h0 h1
  · exact exists_972 h0 h1
  · exact exists_973 h0 h1
  · exact exists_974 h0 h1
  · exact exists_975 h0 h1
private theorem block_976_1000 (n : ℕ) (hlo : 976 ≤ n) (hhi : n ≤ 1000) (h0 : n % 16 ≠ 0) (h1 : ¬ IsSquare n) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = n % 2 ∧
      n = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  interval_cases n
  · exact exists_976 h0 h1
  · exact exists_977 h0 h1
  · exact exists_978 h0 h1
  · exact exists_979 h0 h1
  · exact exists_980 h0 h1
  · exact exists_981 h0 h1
  · exact exists_982 h0 h1
  · exact exists_983 h0 h1
  · exact exists_984 h0 h1
  · exact exists_985 h0 h1
  · exact exists_986 h0 h1
  · exact exists_987 h0 h1
  · exact exists_988 h0 h1
  · exact exists_989 h0 h1
  · exact exists_990 h0 h1
  · exact exists_991 h0 h1
  · exact exists_992 h0 h1
  · exact exists_993 h0 h1
  · exact exists_994 h0 h1
  · exact exists_995 h0 h1
  · exact exists_996 h0 h1
  · exact exists_997 h0 h1
  · exact exists_998 h0 h1
  · exact exists_999 h0 h1
  · exact exists_1000 h0 h1
private theorem block_1001_1025 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 1025) (h0 : n % 16 ≠ 0) (h1 : ¬ IsSquare n) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = n % 2 ∧
      n = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  interval_cases n
  · exact exists_1001 h0 h1
  · exact exists_1002 h0 h1
  · exact exists_1003 h0 h1
  · exact exists_1004 h0 h1
  · exact exists_1005 h0 h1
  · exact exists_1006 h0 h1
  · exact exists_1007 h0 h1
  · exact exists_1008 h0 h1
  · exact exists_1009 h0 h1
  · exact exists_1010 h0 h1
  · exact exists_1011 h0 h1
  · exact exists_1012 h0 h1
  · exact exists_1013 h0 h1
  · exact exists_1014 h0 h1
  · exact exists_1015 h0 h1
  · exact exists_1016 h0 h1
  · exact exists_1017 h0 h1
  · exact exists_1018 h0 h1
  · exact exists_1019 h0 h1
  · exact exists_1020 h0 h1
  · exact exists_1021 h0 h1
  · exact exists_1022 h0 h1
  · exact exists_1023 h0 h1
  · exact exists_1024 h0 h1
  · exact exists_1025 h0 h1
private theorem block_1026_1050 (n : ℕ) (hlo : 1026 ≤ n) (hhi : n ≤ 1050) (h0 : n % 16 ≠ 0) (h1 : ¬ IsSquare n) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = n % 2 ∧
      n = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  interval_cases n
  · exact exists_1026 h0 h1
  · exact exists_1027 h0 h1
  · exact exists_1028 h0 h1
  · exact exists_1029 h0 h1
  · exact exists_1030 h0 h1
  · exact exists_1031 h0 h1
  · exact exists_1032 h0 h1
  · exact exists_1033 h0 h1
  · exact exists_1034 h0 h1
  · exact exists_1035 h0 h1
  · exact exists_1036 h0 h1
  · exact exists_1037 h0 h1
  · exact exists_1038 h0 h1
  · exact exists_1039 h0 h1
  · exact exists_1040 h0 h1
  · exact exists_1041 h0 h1
  · exact exists_1042 h0 h1
  · exact exists_1043 h0 h1
  · exact exists_1044 h0 h1
  · exact exists_1045 h0 h1
  · exact exists_1046 h0 h1
  · exact exists_1047 h0 h1
  · exact exists_1048 h0 h1
  · exact exists_1049 h0 h1
  · exact exists_1050 h0 h1

private theorem of_range (n : ℕ) (hlo : 901 ≤ n) (hN : n ≤ 1050) (h0 : n % 16 ≠ 0) (h1 : ¬ IsSquare n) :
    ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = n % 2 ∧
      n = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  rcases Nat.lt_or_ge n 926 with h926 | h926
  · exact block_901_925 n hlo (Nat.lt_succ_iff.mp h926) h0 h1
  rcases Nat.lt_or_ge n 951 with h951 | h951
  · exact block_926_950 n h926 (Nat.lt_succ_iff.mp h951) h0 h1
  rcases Nat.lt_or_ge n 976 with h976 | h976
  · exact block_951_975 n h951 (Nat.lt_succ_iff.mp h976) h0 h1
  rcases Nat.lt_or_ge n 1001 with h1001 | h1001
  · exact block_976_1000 n h976 (Nat.lt_succ_iff.mp h1001) h0 h1
  rcases Nat.lt_or_ge n 1026 with h1026 | h1026
  · exact block_1001_1025 n h1001 (Nat.lt_succ_iff.mp h1026) h0 h1
  exact block_1026_1050 n h1026 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 900 < n → n ≤ 1050 → n % 16 ≠ 0 → ¬ IsSquare n → ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = n % 2 ∧
      n = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4

def H2 : Prop := ∀ n : ℕ, 1050 < n → n % 16 ≠ 0 → ¬ IsSquare n → ∀ c : ℕ, (c = 6 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w) % 2 = n % 2 ∧
      n = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 901 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a350088_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 1050
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a350088_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
