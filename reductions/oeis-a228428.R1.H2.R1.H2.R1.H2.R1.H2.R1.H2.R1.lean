import OMAReductions.R_oeis_a228428_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a228428.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1050 (cases in [901, 1050]). -/

namespace OMA.R_oeis_a228428_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a228428

private theorem exists_901 (h1 : 1 < 901) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 901 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 900, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 900 = 39646801 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_902 (h1 : 1 < 902) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 902 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 895, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 895 = 39209309 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_903 (h1 : 1 < 903) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 903 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨16, 887, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 16 + polygonal 100 887 = 38520761 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_904 (h1 : 1 < 904) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 904 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨10, 894, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 10 + polygonal 100 894 = 39124027 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_905 (h1 : 1 < 905) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 905 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨12, 893, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 12 + polygonal 100 893 = 39038551 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_906 (h1 : 1 < 906) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 906 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 904, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 904 = 40000291 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_907 (h1 : 1 < 907) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 907 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨8, 899, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 8 + polygonal 100 899 = 39561421 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_908 (h1 : 1 < 908) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 908 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 905, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 905 = 40089079 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_909 (h1 : 1 < 909) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 909 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨37, 872, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 37 + polygonal 100 872 = 37281599 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_910 (h1 : 1 < 910) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 910 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨18, 892, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 18 + polygonal 100 892 = 38959579 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_911 (h1 : 1 < 911) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 911 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨12, 899, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 12 + polygonal 100 899 = 39565111 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_912 (h1 : 1 < 912) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 912 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 910, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 910 = 40533319 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_913 (h1 : 1 < 913) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 913 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨21, 892, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 21 + polygonal 100 892 = 38965111 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_914 (h1 : 1 < 914) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 914 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨19, 895, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 19 + polygonal 100 895 = 39223871 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_915 (h1 : 1 < 915) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 915 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 911, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 911 = 40622987 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_916 (h1 : 1 < 916) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 916 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨27, 889, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 27 + polygonal 100 889 = 38717131 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_917 (h1 : 1 < 917) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 917 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨16, 901, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 16 + polygonal 100 901 = 39746657 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_918 (h1 : 1 < 918) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 918 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨11, 907, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 11 + polygonal 100 907 = 40271611 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_919 (h1 : 1 < 919) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 919 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨17, 902, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 17 + polygonal 100 902 = 39836509 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_920 (h1 : 1 < 920) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 920 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 913, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 913 = 40803101 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_921 (h1 : 1 < 921) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 921 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 917, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 917 = 41160131 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_922 (h1 : 1 < 922) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 922 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨19, 903, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 19 + polygonal 100 903 = 39928303 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_923 (h1 : 1 < 923) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 923 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 922, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 922 = 41609861 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_924 (h1 : 1 < 924) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 924 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 922, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 922 = 41609959 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_925 (h1 : 1 < 925) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 925 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨8, 917, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 8 + polygonal 100 917 = 41162269 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_926 (h1 : 1 < 926) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 926 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 923, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 923 = 41700511 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_927 (h1 : 1 < 927) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 927 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 926, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 926 = 41971877 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_928 (h1 : 1 < 928) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 928 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 925, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 925 = 41881519 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_929 (h1 : 1 < 929) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 929 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨36, 893, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 36 + polygonal 100 893 = 39093283 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_930 (h1 : 1 < 930) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 930 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨19, 911, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 19 + polygonal 100 911 = 40639007 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_931 (h1 : 1 < 931) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 931 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 927, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 927 = 42063211 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_932 (h1 : 1 < 932) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 932 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 925, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 925 = 41883269 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_933 (h1 : 1 < 933) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 933 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨8, 925, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 8 + polygonal 100 925 = 41883949 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_934 (h1 : 1 < 934) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 934 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨6, 928, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 6 + polygonal 100 928 = 42154933 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_935 (h1 : 1 < 935) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 935 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨12, 923, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 12 + polygonal 100 923 = 41706631 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_936 (h1 : 1 < 936) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 936 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 934, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 934 = 42700711 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_937 (h1 : 1 < 937) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 937 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨12, 925, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 12 + polygonal 100 925 = 41887639 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_938 (h1 : 1 < 938) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 938 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨51, 887, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 51 + polygonal 100 887 = 38632831 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_939 (h1 : 1 < 939) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 939 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨17, 922, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 17 + polygonal 100 922 = 41623069 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_940 (h1 : 1 < 940) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 940 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨6, 934, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 6 + polygonal 100 934 = 42702073 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_941 (h1 : 1 < 941) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 941 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨9, 932, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 9 + polygonal 100 932 = 42521341 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_942 (h1 : 1 < 942) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 942 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 935, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 935 = 42794189 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_943 (h1 : 1 < 943) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 943 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨20, 923, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 20 + polygonal 100 923 = 41718667 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_944 (h1 : 1 < 944) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 944 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨34, 910, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 34 + polygonal 100 910 = 40587671 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_945 (h1 : 1 < 945) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 945 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨13, 932, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 13 + polygonal 100 932 = 42525419 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_946 (h1 : 1 < 946) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 946 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 939, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 939 = 43161301 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_947 (h1 : 1 < 947) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 947 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 943, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 943 = 43528523 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_948 (h1 : 1 < 948) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 948 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨50, 898, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 50 + polygonal 100 898 = 39589567 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_949 (h1 : 1 < 949) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 949 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 945, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 945 = 43713451 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_950 (h1 : 1 < 950) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 950 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨22, 928, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 22 + polygonal 100 928 = 42175901 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_951 (h1 : 1 < 951) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 951 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 950, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 950 = 44176901 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_952 (h1 : 1 < 952) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 952 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨31, 921, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 31 + polygonal 100 921 = 41564737 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_953 (h1 : 1 < 953) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 953 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 949, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 949 = 44084483 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_954 (h1 : 1 < 954) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 954 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨11, 943, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 11 + polygonal 100 943 = 43533283 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_955 (h1 : 1 < 955) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 955 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 954, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 954 = 44549893 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_956 (h1 : 1 < 956) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 956 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 953, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 953 = 44456791 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_957 (h1 : 1 < 957) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 957 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 956, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 956 = 44736977 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_958 (h1 : 1 < 958) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 958 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 955, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 955 = 44643679 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_959 (h1 : 1 < 959) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 959 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨25, 934, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 25 + polygonal 100 934 = 42729737 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_960 (h1 : 1 < 960) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 960 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨14, 946, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 14 + polygonal 100 946 = 43814317 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_961 (h1 : 1 < 961) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 961 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨12, 949, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 12 + polygonal 100 949 = 44090311 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_962 (h1 : 1 < 962) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 962 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨22, 940, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 22 + polygonal 100 940 = 43273709 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_963 (h1 : 1 < 963) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 963 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨5, 958, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 5 + polygonal 100 958 = 44925427 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_964 (h1 : 1 < 964) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 964 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 962, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 962 = 45300679 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_965 (h1 : 1 < 965) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 965 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 964, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 964 = 45489233 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_966 (h1 : 1 < 966) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 966 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨10, 956, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 10 + polygonal 100 956 = 44741351 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_967 (h1 : 1 < 967) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 967 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨12, 955, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 12 + polygonal 100 955 = 44649799 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_968 (h1 : 1 < 968) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 968 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨6, 962, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 6 + polygonal 100 962 = 45302041 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_969 (h1 : 1 < 969) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 969 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨29, 940, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 29 + polygonal 100 940 = 43290691 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_970 (h1 : 1 < 970) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 970 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨11, 959, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 11 + polygonal 100 959 = 45023683 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_971 (h1 : 1 < 971) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 971 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 970, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 970 = 46057541 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_972 (h1 : 1 < 972) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 972 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 970, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 970 = 46057639 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_973 (h1 : 1 < 973) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 973 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨5, 968, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 5 + polygonal 100 968 = 45868687 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_974 (h1 : 1 < 974) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 974 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨22, 952, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 22 + polygonal 100 952 = 44385629 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_975 (h1 : 1 < 975) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 975 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨16, 959, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 16 + polygonal 100 959 = 45029993 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_976 (h1 : 1 < 976) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 976 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 974, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 974 = 46438471 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_977 (h1 : 1 < 977) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 977 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨9, 968, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 9 + polygonal 100 968 = 45871213 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_978 (h1 : 1 < 978) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 978 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨23, 955, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 23 + polygonal 100 955 = 44667949 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_979 (h1 : 1 < 979) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 979 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 978, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 978 = 46820773 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_980 (h1 : 1 < 980) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 980 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨34, 946, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 34 + polygonal 100 946 = 43859927 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_981 (h1 : 1 < 981) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 981 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 980, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 980 = 47012561 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_982 (h1 : 1 < 982) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 982 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 980, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 980 = 47012659 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_983 (h1 : 1 < 983) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 983 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 982, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 982 = 47204741 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_984 (h1 : 1 < 984) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 984 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨11, 973, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 11 + polygonal 100 973 = 46348363 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_985 (h1 : 1 < 985) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 985 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 984, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 984 = 47397313 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_986 (h1 : 1 < 986) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 986 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 979, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 979 = 46918661 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_987 (h1 : 1 < 987) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 987 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨13, 974, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 13 + polygonal 100 974 = 46445951 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_988 (h1 : 1 < 988) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 988 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨46, 942, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 46 + polygonal 100 942 = 43536061 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_989 (h1 : 1 < 989) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 989 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 985, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 985 = 47494331 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_990 (h1 : 1 < 990) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 990 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 988, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 988 = 47783731 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_991 (h1 : 1 < 991) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 991 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 987, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 987 = 47687491 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_992 (h1 : 1 < 992) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 992 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨6, 986, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 6 + polygonal 100 986 = 47591737 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_993 (h1 : 1 < 993) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 993 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨8, 985, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 8 + polygonal 100 985 = 47496469 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_994 (h1 : 1 < 994) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 994 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 992, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 992 = 48171619 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_995 (h1 : 1 < 995) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 995 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 991, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 991 = 48074987 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_996 (h1 : 1 < 996) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 996 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 994, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 994 = 48366151 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_997 (h1 : 1 < 997) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 997 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨16, 981, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 16 + polygonal 100 981 = 47120257 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_998 (h1 : 1 < 998) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 998 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 995, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 995 = 48463759 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_999 (h1 : 1 < 999) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 999 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨17, 982, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 17 + polygonal 100 982 = 47217949 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1000 (h1 : 1 < 1000) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1000 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨38, 962, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 38 + polygonal 100 962 = 45368809 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1001 (h1 : 1 < 1001) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1001 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨9, 992, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 9 + polygonal 100 992 = 48175021 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1002 (h1 : 1 < 1002) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1002 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨22, 980, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 22 + polygonal 100 980 = 47034989 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1003 (h1 : 1 < 1003) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1003 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1002, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1002 = 49148101 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1004 (h1 : 1 < 1004) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1004 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 997, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 997 = 48660629 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1005 (h1 : 1 < 1005) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1005 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1004, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1004 = 49344593 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1006 (h1 : 1 < 1006) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1006 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨14, 992, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 14 + polygonal 100 992 = 48180361 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1007 (h1 : 1 < 1007) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1007 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1006, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1006 = 49541477 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1008 (h1 : 1 < 1008) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1008 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨11, 997, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 11 + polygonal 100 997 = 48663931 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1009 (h1 : 1 < 1009) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1009 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨21, 988, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 21 + polygonal 100 988 = 47804023 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1010 (h1 : 1 < 1010) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1010 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨19, 991, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 19 + polygonal 100 991 = 48091007 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1011 (h1 : 1 < 1011) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1011 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨25, 986, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 25 + polygonal 100 986 = 47619401 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1012 (h1 : 1 < 1012) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1012 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨14, 998, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 14 + polygonal 100 998 = 48765133 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1013 (h1 : 1 < 1013) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1013 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨13, 1000, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 13 + polygonal 100 1000 = 48959579 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1014 (h1 : 1 < 1014) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1014 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨10, 1004, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 10 + polygonal 100 1004 = 49348967 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1015 (h1 : 1 < 1015) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1015 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨41, 974, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 41 + polygonal 100 974 = 46517953 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1016 (h1 : 1 < 1016) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1016 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨15, 1001, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 15 + polygonal 100 1001 = 49060201 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1017 (h1 : 1 < 1017) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1017 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1013, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1013 = 50234243 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1018 (h1 : 1 < 1018) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1018 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨11, 1007, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 11 + polygonal 100 1007 = 49645411 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1019 (h1 : 1 < 1019) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1019 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1015, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1015 = 50432891 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1020 (h1 : 1 < 1020) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1020 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨22, 998, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 22 + polygonal 100 998 = 48778721 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1021 (h1 : 1 < 1021) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1021 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨5, 1016, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 5 + polygonal 100 1016 = 50532751 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1022 (h1 : 1 < 1022) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1022 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨6, 1016, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 6 + polygonal 100 1016 = 50533237 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1023 (h1 : 1 < 1023) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1023 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨25, 998, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 25 + polygonal 100 998 = 48785417 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1024 (h1 : 1 < 1024) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1024 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨14, 1010, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 14 + polygonal 100 1010 = 49945261 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1025 (h1 : 1 < 1025) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1025 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1021, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1021 = 51031187 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1026 (h1 : 1 < 1026) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1026 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨14, 1012, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 14 + polygonal 100 1012 = 50143321 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1027 (h1 : 1 < 1027) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1027 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨8, 1019, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 8 + polygonal 100 1019 = 50833501 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1028 (h1 : 1 < 1028) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1028 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 1025, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 1025 = 51431719 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1029 (h1 : 1 < 1029) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1029 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨17, 1012, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 17 + polygonal 100 1012 = 50147689 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1030 (h1 : 1 < 1030) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1030 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 1023, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 1023 = 51232861 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1031 (h1 : 1 < 1031) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1031 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨16, 1015, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 16 + polygonal 100 1015 = 50443961 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1032 (h1 : 1 < 1032) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1032 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨14, 1018, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 14 + polygonal 100 1018 = 50739853 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1033 (h1 : 1 < 1033) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1033 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨9, 1024, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 9 + polygonal 100 1024 = 51334573 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1034 (h1 : 1 < 1034) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1034 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨6, 1028, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 6 + polygonal 100 1028 = 51734533 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1035 (h1 : 1 < 1035) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1035 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1034, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1034 = 52339013 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1036 (h1 : 1 < 1036) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1036 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 1033, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 1033 = 52238071 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1037 (h1 : 1 < 1037) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1037 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨57, 980, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 57 + polygonal 100 980 = 47167429 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1038 (h1 : 1 < 1038) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1038 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨10, 1028, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 10 + polygonal 100 1028 = 51737447 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1039 (h1 : 1 < 1039) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1039 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨21, 1018, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 21 + polygonal 100 1018 = 50751403 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1040 (h1 : 1 < 1040) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1040 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 1037, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 1037 = 52643599 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1041 (h1 : 1 < 1041) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1041 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨13, 1028, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 13 + polygonal 100 1028 = 51740651 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1042 (h1 : 1 < 1042) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1042 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨6, 1036, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 6 + polygonal 100 1036 = 52543237 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1043 (h1 : 1 < 1043) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1043 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨9, 1034, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 9 + polygonal 100 1034 = 52342513 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1044 (h1 : 1 < 1044) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1044 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 1037, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 1037 = 52645349 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1045 (h1 : 1 < 1045) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1045 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1044, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1044 = 53356753 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1046 (h1 : 1 < 1046) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1046 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨27, 1019, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 27 + polygonal 100 1019 = 50864851 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1047 (h1 : 1 < 1047) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1047 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1043, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1043 = 53255123 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1048 (h1 : 1 < 1048) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1048 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 1045, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 1045 = 53459359 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1049 (h1 : 1 < 1049) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1049 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨9, 1040, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 9 + polygonal 100 1040 = 52951981 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1050 (h1 : 1 < 1050) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1050 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨11, 1039, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 11 + polygonal 100 1039 = 52852003 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num

private theorem block_901_925 (n : ℕ) (hlo : 901 ≤ n) (hhi : n ≤ 925) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  interval_cases n
  · exact exists_901 h0
  · exact exists_902 h0
  · exact exists_903 h0
  · exact exists_904 h0
  · exact exists_905 h0
  · exact exists_906 h0
  · exact exists_907 h0
  · exact exists_908 h0
  · exact exists_909 h0
  · exact exists_910 h0
  · exact exists_911 h0
  · exact exists_912 h0
  · exact exists_913 h0
  · exact exists_914 h0
  · exact exists_915 h0
  · exact exists_916 h0
  · exact exists_917 h0
  · exact exists_918 h0
  · exact exists_919 h0
  · exact exists_920 h0
  · exact exists_921 h0
  · exact exists_922 h0
  · exact exists_923 h0
  · exact exists_924 h0
  · exact exists_925 h0
private theorem block_926_950 (n : ℕ) (hlo : 926 ≤ n) (hhi : n ≤ 950) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  interval_cases n
  · exact exists_926 h0
  · exact exists_927 h0
  · exact exists_928 h0
  · exact exists_929 h0
  · exact exists_930 h0
  · exact exists_931 h0
  · exact exists_932 h0
  · exact exists_933 h0
  · exact exists_934 h0
  · exact exists_935 h0
  · exact exists_936 h0
  · exact exists_937 h0
  · exact exists_938 h0
  · exact exists_939 h0
  · exact exists_940 h0
  · exact exists_941 h0
  · exact exists_942 h0
  · exact exists_943 h0
  · exact exists_944 h0
  · exact exists_945 h0
  · exact exists_946 h0
  · exact exists_947 h0
  · exact exists_948 h0
  · exact exists_949 h0
  · exact exists_950 h0
private theorem block_951_975 (n : ℕ) (hlo : 951 ≤ n) (hhi : n ≤ 975) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  interval_cases n
  · exact exists_951 h0
  · exact exists_952 h0
  · exact exists_953 h0
  · exact exists_954 h0
  · exact exists_955 h0
  · exact exists_956 h0
  · exact exists_957 h0
  · exact exists_958 h0
  · exact exists_959 h0
  · exact exists_960 h0
  · exact exists_961 h0
  · exact exists_962 h0
  · exact exists_963 h0
  · exact exists_964 h0
  · exact exists_965 h0
  · exact exists_966 h0
  · exact exists_967 h0
  · exact exists_968 h0
  · exact exists_969 h0
  · exact exists_970 h0
  · exact exists_971 h0
  · exact exists_972 h0
  · exact exists_973 h0
  · exact exists_974 h0
  · exact exists_975 h0
private theorem block_976_1000 (n : ℕ) (hlo : 976 ≤ n) (hhi : n ≤ 1000) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  interval_cases n
  · exact exists_976 h0
  · exact exists_977 h0
  · exact exists_978 h0
  · exact exists_979 h0
  · exact exists_980 h0
  · exact exists_981 h0
  · exact exists_982 h0
  · exact exists_983 h0
  · exact exists_984 h0
  · exact exists_985 h0
  · exact exists_986 h0
  · exact exists_987 h0
  · exact exists_988 h0
  · exact exists_989 h0
  · exact exists_990 h0
  · exact exists_991 h0
  · exact exists_992 h0
  · exact exists_993 h0
  · exact exists_994 h0
  · exact exists_995 h0
  · exact exists_996 h0
  · exact exists_997 h0
  · exact exists_998 h0
  · exact exists_999 h0
  · exact exists_1000 h0
private theorem block_1001_1025 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 1025) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  interval_cases n
  · exact exists_1001 h0
  · exact exists_1002 h0
  · exact exists_1003 h0
  · exact exists_1004 h0
  · exact exists_1005 h0
  · exact exists_1006 h0
  · exact exists_1007 h0
  · exact exists_1008 h0
  · exact exists_1009 h0
  · exact exists_1010 h0
  · exact exists_1011 h0
  · exact exists_1012 h0
  · exact exists_1013 h0
  · exact exists_1014 h0
  · exact exists_1015 h0
  · exact exists_1016 h0
  · exact exists_1017 h0
  · exact exists_1018 h0
  · exact exists_1019 h0
  · exact exists_1020 h0
  · exact exists_1021 h0
  · exact exists_1022 h0
  · exact exists_1023 h0
  · exact exists_1024 h0
  · exact exists_1025 h0
private theorem block_1026_1050 (n : ℕ) (hlo : 1026 ≤ n) (hhi : n ≤ 1050) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  interval_cases n
  · exact exists_1026 h0
  · exact exists_1027 h0
  · exact exists_1028 h0
  · exact exists_1029 h0
  · exact exists_1030 h0
  · exact exists_1031 h0
  · exact exists_1032 h0
  · exact exists_1033 h0
  · exact exists_1034 h0
  · exact exists_1035 h0
  · exact exists_1036 h0
  · exact exists_1037 h0
  · exact exists_1038 h0
  · exact exists_1039 h0
  · exact exists_1040 h0
  · exact exists_1041 h0
  · exact exists_1042 h0
  · exact exists_1043 h0
  · exact exists_1044 h0
  · exact exists_1045 h0
  · exact exists_1046 h0
  · exact exists_1047 h0
  · exact exists_1048 h0
  · exact exists_1049 h0
  · exact exists_1050 h0

private theorem of_range (n : ℕ) (hlo : 901 ≤ n) (hN : n ≤ 1050) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  rcases Nat.lt_or_ge n 926 with h926 | h926
  · exact block_901_925 n hlo (Nat.lt_succ_iff.mp h926) h0
  rcases Nat.lt_or_ge n 951 with h951 | h951
  · exact block_926_950 n h926 (Nat.lt_succ_iff.mp h951) h0
  rcases Nat.lt_or_ge n 976 with h976 | h976
  · exact block_951_975 n h951 (Nat.lt_succ_iff.mp h976) h0
  rcases Nat.lt_or_ge n 1001 with h1001 | h1001
  · exact block_976_1000 n h976 (Nat.lt_succ_iff.mp h1001) h0
  rcases Nat.lt_or_ge n 1026 with h1026 | h1026
  · exact block_1001_1025 n h1001 (Nat.lt_succ_iff.mp h1026) h0
  exact block_1026_1050 n h1026 hN h0

def H1 : Prop := ∀ n : ℕ, 900 < n → n ≤ 1050 → 1 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime

def H2 : Prop := ∀ n : ℕ, 1050 < n → 1 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 901 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a228428_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1050
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a228428_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
