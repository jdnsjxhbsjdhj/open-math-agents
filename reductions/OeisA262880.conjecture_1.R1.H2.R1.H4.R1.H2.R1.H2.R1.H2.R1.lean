import OMAReductions.R_OeisA262880_conjecture_1_R1_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of OeisA262880.conjecture_1.R1.H2.R1.H4.R1.H2.R1.H2.R1 at n = 1050 (cases in [901, 1050]). -/

namespace OMA.R_OeisA262880_conjecture_1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1

private theorem exists_901 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 901 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 901 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 901 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 5, 5, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_902 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 902 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 902 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 902 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 3, 6, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_903 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 903 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 903 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 903 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 42 0 (by decide))
private theorem exists_904 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 904 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 904 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 904 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 33 7 (by decide))
private theorem exists_905 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 905 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 905 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 905 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 39 5 (by decide))
private theorem exists_906 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 906 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 906 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 906 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨4, 0, 4, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_907 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 907 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 907 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 907 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 2, 4, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_908 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 908 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 908 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 908 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨8, 2, 6, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_909 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 909 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 909 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 909 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨6, 6, 2, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_910 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 910 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 910 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 910 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 2, 4, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_911 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 911 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 911 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 911 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 42 2 (by decide))
private theorem exists_912 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 912 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 912 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 912 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨5, 1, 4, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_913 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 913 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 913 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 913 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨11, 9, 3, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_914 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 914 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 914 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 914 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨4, 2, 4, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_915 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 915 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 915 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 915 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨10, 6, 1, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_916 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 916 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 916 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 916 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨5, 3, 6, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_917 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 917 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 917 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 917 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨6, 0, 4, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_918 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 918 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 918 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 918 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 28 8 (by decide))
private theorem exists_919 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 919 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 919 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 919 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 19 9 (by decide))
private theorem exists_920 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 920 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 920 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 920 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 9, 3, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_921 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 921 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 921 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 921 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨12, 7, 5, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_922 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 922 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 922 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 922 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨6, 3, 6, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_923 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 923 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 923 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 923 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 9, 3, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_924 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 924 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 924 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 924 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 3, 4, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_925 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 925 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 925 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 925 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 41 4 (by decide))
private theorem exists_926 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 926 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 926 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 926 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 3, 4, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_927 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 927 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 927 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 927 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨4, 9, 3, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_928 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 928 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 928 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 928 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨10, 5, 3, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_929 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 929 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 929 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 929 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 4, 6, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_930 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 930 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 930 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 930 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 42 3 (by decide))
private theorem exists_931 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 931 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 931 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 931 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 4, 6, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_932 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 932 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 932 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 932 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨5, 9, 3, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_933 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 933 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 933 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 933 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨4, 3, 4, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_934 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 934 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 934 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 934 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 4, 6, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_935 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 935 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 935 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 935 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨9, 8, 3, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_936 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 936 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 936 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 936 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨9, 3, 6, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_937 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 937 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 937 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 937 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨8, 3, 6, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_938 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 938 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 938 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 938 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 34 7 (by decide))
private theorem exists_939 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 939 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 939 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 939 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 20 9 (by decide))
private theorem exists_940 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 940 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 940 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 940 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨8, 2, 4, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_941 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 941 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 941 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 941 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 4, 6, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_942 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 942 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 942 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 942 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨9, 1, 4, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_943 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 943 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 943 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 943 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨5, 4, 6, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_944 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 944 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 944 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 944 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 4, 6, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_945 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 945 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 945 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 945 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 40 5 (by decide))
private theorem exists_946 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 946 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 946 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 946 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 43 0 (by decide))
private theorem exists_947 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 947 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 947 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 947 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 29 8 (by decide))
private theorem exists_948 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 948 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 948 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 948 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 1, 6, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_949 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 949 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 949 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 949 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨6, 4, 6, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_950 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 950 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 950 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 950 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 0, 6, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_951 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 951 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 951 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 951 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 1, 6, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_952 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 952 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 952 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 952 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨10, 1, 4, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_953 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 953 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 953 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 953 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 2, 6, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_954 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 954 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 954 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 954 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 43 2 (by decide))
private theorem exists_955 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 955 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 955 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 955 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 2, 6, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_956 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 956 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 956 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 956 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨7, 4, 6, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_957 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 957 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 957 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 957 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 38 6 (by decide))
private theorem exists_958 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 958 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 958 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 958 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 2, 6, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_959 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 959 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 959 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 959 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨5, 0, 6, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_960 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 960 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 960 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 960 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 21 9 (by decide))
private theorem exists_961 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 961 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 961 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 961 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 4, 4, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_962 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 962 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 962 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 962 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨4, 2, 6, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_963 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 963 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 963 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 963 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 4, 4, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_964 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 964 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 964 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 964 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨8, 4, 6, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_965 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 965 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 965 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 965 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 6, 3, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_966 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 966 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 966 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 966 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 4, 4, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_967 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 967 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 967 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 967 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 42 4 (by decide))
private theorem exists_968 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 968 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 968 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 968 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨9, 3, 4, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_969 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 969 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 969 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 969 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨12, 3, 6, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_970 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 970 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 970 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 970 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 6, 3, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_971 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 971 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 971 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 971 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨20, 9, 2, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_972 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 972 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 972 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 972 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 3, 6, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_973 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 973 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 973 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 973 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 35 7 (by decide))
private theorem exists_974 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 974 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 974 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 974 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 3, 6, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_975 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 975 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 975 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 975 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨5, 4, 4, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_976 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 976 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 976 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 976 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨15, 6, 0, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_977 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 977 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 977 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 977 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 30 8 (by decide))
private theorem exists_978 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 978 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 978 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 978 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨10, 3, 4, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_979 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 979 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 979 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 979 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨5, 6, 3, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_980 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 980 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 980 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 980 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨7, 2, 6, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_981 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 981 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 981 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 981 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨4, 3, 6, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_982 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 982 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 982 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 982 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 22 9 (by decide))
private theorem exists_983 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 983 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 983 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 983 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨9, 4, 6, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_984 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 984 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 984 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 984 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 7, 0, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_985 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 985 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 985 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 985 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨6, 6, 3, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_986 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 986 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 986 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 986 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 41 5 (by decide))
private theorem exists_987 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 987 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 987 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 987 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 6, 5, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_988 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 988 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 988 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 988 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 7, 1, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_989 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 989 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 989 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 989 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 6, 5, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_990 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 990 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 990 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 990 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 44 0 (by decide))
private theorem exists_991 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 991 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 991 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 991 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 44 1 (by decide))
private theorem exists_992 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 992 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 992 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 992 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 5, 6, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_993 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 993 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 993 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 993 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 7, 1, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_994 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 994 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 994 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 994 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨11, 4, 6, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_995 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 995 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 995 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 995 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 5, 6, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_996 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 996 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 996 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 996 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 39 6 (by decide))
private theorem exists_997 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 997 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 997 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 997 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨4, 7, 1, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_998 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 998 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 998 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 998 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 44 2 (by decide))
private theorem exists_999 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 999 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 999 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 999 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨4, 5, 6, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_1000 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 1000 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 1000 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 1000 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 5, 6, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_1001 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 1001 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 1001 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 1001 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 1 10 (by decide))
private theorem exists_1002 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 1002 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 1002 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 1002 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 5, 6, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_1003 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 1003 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 1003 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 1003 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 2 10 (by decide))
private theorem exists_1004 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 1004 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 1004 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 1004 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 9, 1, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_1005 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 1005 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 1005 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 1005 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 23 9 (by decide))
private theorem exists_1006 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 1006 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 1006 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 1006 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 3 10 (by decide))
private theorem exists_1007 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 1007 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 1007 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 1007 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 10, 1, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_1008 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 1008 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 1008 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 1008 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 31 8 (by decide))
private theorem exists_1009 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 1009 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 1009 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 1009 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 36 7 (by decide))
private theorem exists_1010 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 1010 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 1010 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 1010 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 4 10 (by decide))
private theorem exists_1011 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 1011 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 1011 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 1011 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 10, 0, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_1012 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 1012 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 1012 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 1012 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨18, 9, 2, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_1013 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 1013 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 1013 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 1013 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 8, 5, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_1014 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 1014 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 1014 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 1014 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 4, 6, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_1015 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 1015 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 1015 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 1015 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 5 10 (by decide))
private theorem exists_1016 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 1016 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 1016 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 1016 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 7, 2, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_1017 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 1017 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 1017 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 1017 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 44 3 (by decide))
private theorem exists_1018 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 1018 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 1018 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 1018 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 7, 2, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_1019 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 1019 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 1019 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 1019 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨5, 10, 1, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_1020 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 1020 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 1020 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 1020 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 10, 1, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_1021 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 1021 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 1021 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 1021 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 6 10 (by decide))
private theorem exists_1022 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 1022 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 1022 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 1022 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 5, 4, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_1023 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 1023 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 1023 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 1023 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 8, 5, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_1024 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 1024 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 1024 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 1024 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 5, 4, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_1025 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 1025 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 1025 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 1025 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 8, 5, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_1026 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 1026 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 1026 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 1026 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨10, 3, 6, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_1027 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 1027 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 1027 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 1027 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 5, 4, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_1028 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 1028 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 1028 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 1028 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 7 10 (by decide))
private theorem exists_1029 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 1029 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 1029 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 1029 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 24 9 (by decide))
private theorem exists_1030 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 1030 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 1030 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 1030 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨5, 7, 2, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_1031 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 1031 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 1031 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 1031 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨4, 5, 4, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_1032 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 1032 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 1032 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 1032 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 9, 2, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_1033 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 1033 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 1033 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 1033 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 10, 2, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_1034 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 1034 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 1034 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 1034 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 9, 2, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_1035 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 1035 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 1035 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 1035 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 45 0 (by decide))
private theorem exists_1036 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 1036 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 1036 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 1036 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 8 10 (by decide))
private theorem exists_1037 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 1037 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 1037 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 1037 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 9, 2, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_1038 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 1038 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 1038 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 1038 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 10, 2, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_1039 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 1039 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 1039 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 1039 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 8, 4, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_1040 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 1040 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 1040 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 1040 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 32 8 (by decide))
private theorem exists_1041 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 1041 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 1041 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 1041 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 8, 4, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_1042 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 1042 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 1042 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 1042 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨4, 10, 2, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_1043 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 1043 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 1043 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 1043 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 45 2 (by decide))
private theorem exists_1044 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 1044 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 1044 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 1044 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 8, 4, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_1045 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 1045 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 1045 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 1045 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 9 10 (by decide))
private theorem exists_1046 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 1046 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 1046 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 1046 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 37 7 (by decide))
private theorem exists_1047 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 1047 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 1047 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 1047 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨5, 10, 2, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_1048 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 1048 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 1048 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 1048 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 10, 2, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_1049 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 1049 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 1049 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 1049 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨7, 5, 4, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_1050 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 1050 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 1050 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 1050 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨7, 8, 5, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num

private theorem block_901_925 (n : ℕ) (hlo : 901 ≤ n) (hhi : n ≤ 925) (h0 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * n + 1)) (h1 : (∀ w x : ℕ, 0 < w → n ≠ Nat.triangular w + x ^ 3)) :
    ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 := by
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
private theorem block_926_950 (n : ℕ) (hlo : 926 ≤ n) (hhi : n ≤ 950) (h0 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * n + 1)) (h1 : (∀ w x : ℕ, 0 < w → n ≠ Nat.triangular w + x ^ 3)) :
    ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 := by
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
private theorem block_951_975 (n : ℕ) (hlo : 951 ≤ n) (hhi : n ≤ 975) (h0 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * n + 1)) (h1 : (∀ w x : ℕ, 0 < w → n ≠ Nat.triangular w + x ^ 3)) :
    ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 := by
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
private theorem block_976_1000 (n : ℕ) (hlo : 976 ≤ n) (hhi : n ≤ 1000) (h0 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * n + 1)) (h1 : (∀ w x : ℕ, 0 < w → n ≠ Nat.triangular w + x ^ 3)) :
    ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 := by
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
private theorem block_1001_1025 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 1025) (h0 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * n + 1)) (h1 : (∀ w x : ℕ, 0 < w → n ≠ Nat.triangular w + x ^ 3)) :
    ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 := by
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
private theorem block_1026_1050 (n : ℕ) (hlo : 1026 ≤ n) (hhi : n ≤ 1050) (h0 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * n + 1)) (h1 : (∀ w x : ℕ, 0 < w → n ≠ Nat.triangular w + x ^ 3)) :
    ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 := by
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

private theorem of_range (n : ℕ) (hlo : 901 ≤ n) (hN : n ≤ 1050) (h0 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * n + 1)) (h1 : (∀ w x : ℕ, 0 < w → n ≠ Nat.triangular w + x ^ 3)) :
    ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 := by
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

def H1 : Prop := ∀ n : ℕ, 900 < n → n ≤ 1050 → (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * n + 1) → (∀ w x : ℕ, 0 < w → n ≠ Nat.triangular w + x ^ 3) → ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3

def H2 : Prop := ∀ n : ℕ, 1050 < n → (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * n + 1) → (∀ w x : ℕ, 0 < w → n ≠ Nat.triangular w + x ^ 3) → ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 901 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_OeisA262880_conjecture_1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 1050
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_OeisA262880_conjecture_1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
