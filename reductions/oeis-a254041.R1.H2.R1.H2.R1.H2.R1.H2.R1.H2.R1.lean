import OMAReductions.R_oeis_a254041_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a254041.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1050 (cases in [901, 1050]). -/

namespace OMA.R_oeis_a254041_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a254041

private theorem exists_901 (h4 : 4 < 901) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 901 :=
  ⟨13, 1789, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_902 (h4 : 4 < 902) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 902 :=
  ⟨191, 1613, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_903 (h4 : 4 < 903) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 903 :=
  ⟨17, 1789, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_904 (h4 : 4 < 904) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 904 :=
  ⟨19, 1789, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_905 (h4 : 4 < 905) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 905 :=
  ⟨191, 1619, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_906 (h4 : 4 < 906) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 906 :=
  ⟨23, 1789, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_907 (h4 : 4 < 907) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 907 :=
  ⟨31, 1783, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_908 (h4 : 4 < 908) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 908 :=
  ⟨197, 1619, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_909 (h4 : 4 < 909) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 909 :=
  ⟨29, 1789, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_910 (h4 : 4 < 910) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 910 :=
  ⟨31, 1789, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_911 (h4 : 4 < 911) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 911 :=
  ⟨263, 1559, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_912 (h4 : 4 < 912) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 912 :=
  ⟨41, 1783, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_913 (h4 : 4 < 913) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 913 :=
  ⟨37, 1789, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_914 (h4 : 4 < 914) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 914 :=
  ⟨227, 1601, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_915 (h4 : 4 < 915) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 915 :=
  ⟨41, 1789, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_916 (h4 : 4 < 916) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 916 :=
  ⟨43, 1789, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_917 (h4 : 4 < 917) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 917 :=
  ⟨227, 1607, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_918 (h4 : 4 < 918) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 918 :=
  ⟨47, 1789, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_919 (h4 : 4 < 919) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 919 :=
  ⟨61, 1777, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_920 (h4 : 4 < 920) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 920 :=
  ⟨227, 1613, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_921 (h4 : 4 < 921) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 921 :=
  ⟨53, 1789, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_922 (h4 : 4 < 922) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 922 :=
  ⟨61, 1783, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_923 (h4 : 4 < 923) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 923 :=
  ⟨227, 1619, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_924 (h4 : 4 < 924) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 924 :=
  ⟨59, 1789, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_925 (h4 : 4 < 925) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 925 :=
  ⟨61, 1789, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_926 (h4 : 4 < 926) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 926 :=
  ⟨233, 1619, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_927 (h4 : 4 < 927) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 927 :=
  ⟨101, 1753, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_928 (h4 : 4 < 928) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 928 :=
  ⟨67, 1789, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_929 (h4 : 4 < 929) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 929 :=
  ⟨239, 1619, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_930 (h4 : 4 < 930) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 930 :=
  ⟨83, 1777, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_931 (h4 : 4 < 931) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 931 :=
  ⟨73, 1789, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_932 (h4 : 4 < 932) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 932 :=
  ⟨251, 1613, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_933 (h4 : 4 < 933) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 933 :=
  ⟨5, 1861, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_934 (h4 : 4 < 934) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 934 :=
  ⟨7, 1861, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_935 (h4 : 4 < 935) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 935 :=
  ⟨251, 1619, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_936 (h4 : 4 < 936) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 936 :=
  ⟨5, 1867, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_937 (h4 : 4 < 937) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 937 :=
  ⟨7, 1867, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_938 (h4 : 4 < 938) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 938 :=
  ⟨5, 1871, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_939 (h4 : 4 < 939) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 939 :=
  ⟨5, 1873, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_940 (h4 : 4 < 940) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 940 :=
  ⟨7, 1873, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_941 (h4 : 4 < 941) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 941 :=
  ⟨5, 1877, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_942 (h4 : 4 < 942) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 942 :=
  ⟨5, 1879, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_943 (h4 : 4 < 943) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 943 :=
  ⟨7, 1879, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_944 (h4 : 4 < 944) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 944 :=
  ⟨11, 1877, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_945 (h4 : 4 < 945) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 945 :=
  ⟨11, 1879, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_946 (h4 : 4 < 946) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 946 :=
  ⟨13, 1879, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_947 (h4 : 4 < 947) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 947 :=
  ⟨17, 1877, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_948 (h4 : 4 < 948) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 948 :=
  ⟨17, 1879, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_949 (h4 : 4 < 949) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 949 :=
  ⟨19, 1879, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_950 (h4 : 4 < 950) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 950 :=
  ⟨23, 1877, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_951 (h4 : 4 < 951) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 951 :=
  ⟨23, 1879, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_952 (h4 : 4 < 952) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 952 :=
  ⟨31, 1873, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_953 (h4 : 4 < 953) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 953 :=
  ⟨5, 1901, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_954 (h4 : 4 < 954) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 954 :=
  ⟨7, 1901, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_955 (h4 : 4 < 955) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 955 :=
  ⟨31, 1879, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_956 (h4 : 4 < 956) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 956 :=
  ⟨5, 1907, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_957 (h4 : 4 < 957) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 957 :=
  ⟨7, 1907, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_958 (h4 : 4 < 958) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 958 :=
  ⟨37, 1879, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_959 (h4 : 4 < 959) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 959 :=
  ⟨5, 1913, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_960 (h4 : 4 < 960) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 960 :=
  ⟨7, 1913, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_961 (h4 : 4 < 961) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 961 :=
  ⟨43, 1879, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_962 (h4 : 4 < 962) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 962 :=
  ⟨11, 1913, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_963 (h4 : 4 < 963) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 963 :=
  ⟨13, 1913, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_964 (h4 : 4 < 964) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 964 :=
  ⟨61, 1867, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_965 (h4 : 4 < 965) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 965 :=
  ⟨17, 1913, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_966 (h4 : 4 < 966) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 966 :=
  ⟨19, 1913, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_967 (h4 : 4 < 967) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 967 :=
  ⟨61, 1873, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_968 (h4 : 4 < 968) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 968 :=
  ⟨23, 1913, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_969 (h4 : 4 < 969) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 969 :=
  ⟨31, 1907, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_970 (h4 : 4 < 970) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 970 :=
  ⟨61, 1879, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_971 (h4 : 4 < 971) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 971 :=
  ⟨29, 1913, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_972 (h4 : 4 < 972) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 972 :=
  ⟨31, 1913, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_973 (h4 : 4 < 973) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 973 :=
  ⟨67, 1879, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_974 (h4 : 4 < 974) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 974 :=
  ⟨41, 1907, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_975 (h4 : 4 < 975) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 975 :=
  ⟨37, 1913, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_976 (h4 : 4 < 976) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 976 :=
  ⟨73, 1879, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_977 (h4 : 4 < 977) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 977 :=
  ⟨41, 1913, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_978 (h4 : 4 < 978) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 978 :=
  ⟨43, 1913, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_979 (h4 : 4 < 979) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 979 :=
  ⟨79, 1879, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_980 (h4 : 4 < 980) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 980 :=
  ⟨47, 1913, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_981 (h4 : 4 < 981) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 981 :=
  ⟨61, 1901, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_982 (h4 : 4 < 982) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 982 :=
  ⟨97, 1867, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_983 (h4 : 4 < 983) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 983 :=
  ⟨53, 1913, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_984 (h4 : 4 < 984) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 984 :=
  ⟨61, 1907, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_985 (h4 : 4 < 985) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 985 :=
  ⟨97, 1873, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_986 (h4 : 4 < 986) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 986 :=
  ⟨59, 1913, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_987 (h4 : 4 < 987) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 987 :=
  ⟨61, 1913, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_988 (h4 : 4 < 988) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 988 :=
  ⟨97, 1879, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_989 (h4 : 4 < 989) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 989 :=
  ⟨5, 1973, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_990 (h4 : 4 < 990) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 990 :=
  ⟨7, 1973, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_991 (h4 : 4 < 991) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 991 :=
  ⟨103, 1879, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_992 (h4 : 4 < 992) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 992 :=
  ⟨5, 1979, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_993 (h4 : 4 < 993) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 993 :=
  ⟨7, 1979, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_994 (h4 : 4 < 994) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 994 :=
  ⟨109, 1879, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_995 (h4 : 4 < 995) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 995 :=
  ⟨11, 1979, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_996 (h4 : 4 < 996) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 996 :=
  ⟨5, 1987, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_997 (h4 : 4 < 997) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 997 :=
  ⟨7, 1987, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_998 (h4 : 4 < 998) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 998 :=
  ⟨17, 1979, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_999 (h4 : 4 < 999) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 999 :=
  ⟨5, 1993, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1000 (h4 : 4 < 1000) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1000 :=
  ⟨7, 1993, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1001 (h4 : 4 < 1001) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1001 :=
  ⟨5, 1997, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1002 (h4 : 4 < 1002) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1002 :=
  ⟨5, 1999, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1003 (h4 : 4 < 1003) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1003 :=
  ⟨7, 1999, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1004 (h4 : 4 < 1004) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1004 :=
  ⟨5, 2003, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1005 (h4 : 4 < 1005) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1005 :=
  ⟨7, 2003, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1006 (h4 : 4 < 1006) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1006 :=
  ⟨13, 1999, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1007 (h4 : 4 < 1007) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1007 :=
  ⟨11, 2003, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1008 (h4 : 4 < 1008) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1008 :=
  ⟨5, 2011, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1009 (h4 : 4 < 1009) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1009 :=
  ⟨7, 2011, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1010 (h4 : 4 < 1010) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1010 :=
  ⟨17, 2003, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1011 (h4 : 4 < 1011) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1011 :=
  ⟨5, 2017, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1012 (h4 : 4 < 1012) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1012 :=
  ⟨7, 2017, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1013 (h4 : 4 < 1013) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1013 :=
  ⟨23, 2003, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1014 (h4 : 4 < 1014) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1014 :=
  ⟨11, 2017, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1015 (h4 : 4 < 1015) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1015 :=
  ⟨13, 2017, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1016 (h4 : 4 < 1016) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1016 :=
  ⟨29, 2003, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1017 (h4 : 4 < 1017) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1017 :=
  ⟨17, 2017, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1018 (h4 : 4 < 1018) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1018 :=
  ⟨19, 2017, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1019 (h4 : 4 < 1019) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1019 :=
  ⟨41, 1997, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1020 (h4 : 4 < 1020) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1020 :=
  ⟨23, 2017, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1021 (h4 : 4 < 1021) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1021 :=
  ⟨31, 2011, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1022 (h4 : 4 < 1022) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1022 :=
  ⟨41, 2003, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1023 (h4 : 4 < 1023) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1023 :=
  ⟨29, 2017, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1024 (h4 : 4 < 1024) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1024 :=
  ⟨31, 2017, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1025 (h4 : 4 < 1025) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1025 :=
  ⟨47, 2003, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1026 (h4 : 4 < 1026) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1026 :=
  ⟨41, 2011, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1027 (h4 : 4 < 1027) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1027 :=
  ⟨37, 2017, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1028 (h4 : 4 < 1028) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1028 :=
  ⟨53, 2003, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1029 (h4 : 4 < 1029) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1029 :=
  ⟨41, 2017, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1030 (h4 : 4 < 1030) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1030 :=
  ⟨43, 2017, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1031 (h4 : 4 < 1031) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1031 :=
  ⟨59, 2003, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1032 (h4 : 4 < 1032) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1032 :=
  ⟨47, 2017, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1033 (h4 : 4 < 1033) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1033 :=
  ⟨67, 1999, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1034 (h4 : 4 < 1034) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1034 :=
  ⟨5, 2063, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1035 (h4 : 4 < 1035) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1035 :=
  ⟨7, 2063, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1036 (h4 : 4 < 1036) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1036 :=
  ⟨61, 2011, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1037 (h4 : 4 < 1037) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1037 :=
  ⟨5, 2069, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1038 (h4 : 4 < 1038) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1038 :=
  ⟨7, 2069, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1039 (h4 : 4 < 1039) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1039 :=
  ⟨61, 2017, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1040 (h4 : 4 < 1040) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1040 :=
  ⟨11, 2069, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1041 (h4 : 4 < 1041) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1041 :=
  ⟨13, 2069, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1042 (h4 : 4 < 1042) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1042 :=
  ⟨67, 2017, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1043 (h4 : 4 < 1043) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1043 :=
  ⟨5, 2081, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1044 (h4 : 4 < 1044) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1044 :=
  ⟨5, 2083, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1045 (h4 : 4 < 1045) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1045 :=
  ⟨7, 2083, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by decide⟩
private theorem exists_1046 (h4 : 4 < 1046) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1046 :=
  ⟨5, 2087, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1047 (h4 : 4 < 1047) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1047 :=
  ⟨5, 2089, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1048 (h4 : 4 < 1048) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1048 :=
  ⟨7, 2089, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1049 (h4 : 4 < 1049) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1049 :=
  ⟨11, 2087, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩
private theorem exists_1050 (h4 : 4 < 1050) : ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * 1050 :=
  ⟨11, 2089, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by decide⟩

private theorem block_901_925 (n : ℕ) (hlo : 901 ≤ n) (hhi : n ≤ 925) (h0 : 4 < n) :
    ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * n := by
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
private theorem block_926_950 (n : ℕ) (hlo : 926 ≤ n) (hhi : n ≤ 950) (h0 : 4 < n) :
    ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * n := by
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
private theorem block_951_975 (n : ℕ) (hlo : 951 ≤ n) (hhi : n ≤ 975) (h0 : 4 < n) :
    ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * n := by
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
private theorem block_976_1000 (n : ℕ) (hlo : 976 ≤ n) (hhi : n ≤ 1000) (h0 : 4 < n) :
    ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * n := by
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
private theorem block_1001_1025 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 1025) (h0 : 4 < n) :
    ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * n := by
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
private theorem block_1026_1050 (n : ℕ) (hlo : 1026 ≤ n) (hhi : n ≤ 1050) (h0 : 4 < n) :
    ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * n := by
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

private theorem of_range (n : ℕ) (hlo : 901 ≤ n) (hN : n ≤ 1050) (h0 : 4 < n) :
    ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * n := by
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

def H1 : Prop := ∀ n : ℕ, 900 < n → n ≤ 1050 → 4 < n → ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * n

def H2 : Prop := ∀ n : ℕ, 1050 < n → 4 < n → ∃ p q : ℕ, IsA136207 p ∧ IsA136207 q ∧ p + q = 2 * n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 901 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a254041_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1050
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a254041_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
