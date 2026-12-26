import OMAReductions.R_oeis_a185091_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a185091.R1.H2.R1.H2.R1.H2.R1 at n = 1050 (cases in [901, 1050]). -/

namespace OMA.R_oeis_a185091_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a185091

private theorem exists_901 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 901 - 1 = 2 * p + q :=
  ⟨7, 1787, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_902 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 902 - 1 = 2 * p + q :=
  ⟨1, 1801, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_903 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 903 - 1 = 2 * p + q :=
  ⟨2, 1801, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_904 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 904 - 1 = 2 * p + q :=
  ⟨3, 1801, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_905 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 905 - 1 = 2 * p + q :=
  ⟨11, 1787, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_906 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 906 - 1 = 2 * p + q :=
  ⟨5, 1801, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_907 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 907 - 1 = 2 * p + q :=
  ⟨1, 1811, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_908 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 908 - 1 = 2 * p + q :=
  ⟨2, 1811, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_909 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 909 - 1 = 2 * p + q :=
  ⟨3, 1811, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_910 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 910 - 1 = 2 * p + q :=
  ⟨43, 1733, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_911 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 911 - 1 = 2 * p + q :=
  ⟨5, 1811, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_912 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 912 - 1 = 2 * p + q :=
  ⟨11, 1801, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_913 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 913 - 1 = 2 * p + q :=
  ⟨1, 1823, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_914 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 914 - 1 = 2 * p + q :=
  ⟨2, 1823, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_915 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 915 - 1 = 2 * p + q :=
  ⟨3, 1823, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_916 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 916 - 1 = 2 * p + q :=
  ⟨61, 1709, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_917 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 917 - 1 = 2 * p + q :=
  ⟨1, 1831, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_918 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 918 - 1 = 2 * p + q :=
  ⟨2, 1831, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_919 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 919 - 1 = 2 * p + q :=
  ⟨3, 1831, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_920 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 920 - 1 = 2 * p + q :=
  ⟨19, 1801, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_921 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 921 - 1 = 2 * p + q :=
  ⟨5, 1831, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_922 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 922 - 1 = 2 * p + q :=
  ⟨61, 1721, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_923 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 923 - 1 = 2 * p + q :=
  ⟨7, 1831, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_924 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 924 - 1 = 2 * p + q :=
  ⟨23, 1801, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_925 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 925 - 1 = 2 * p + q :=
  ⟨1, 1847, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_926 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 926 - 1 = 2 * p + q :=
  ⟨2, 1847, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_927 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 927 - 1 = 2 * p + q :=
  ⟨3, 1847, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_928 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 928 - 1 = 2 * p + q :=
  ⟨61, 1733, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_929 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 929 - 1 = 2 * p + q :=
  ⟨5, 1847, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_930 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 930 - 1 = 2 * p + q :=
  ⟨29, 1801, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_931 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 931 - 1 = 2 * p + q :=
  ⟨7, 1847, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_932 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 932 - 1 = 2 * p + q :=
  ⟨1, 1861, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_933 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 933 - 1 = 2 * p + q :=
  ⟨2, 1861, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_934 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 934 - 1 = 2 * p + q :=
  ⟨3, 1861, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_935 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 935 - 1 = 2 * p + q :=
  ⟨1, 1867, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_936 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 936 - 1 = 2 * p + q :=
  ⟨2, 1867, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_937 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 937 - 1 = 2 * p + q :=
  ⟨1, 1871, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_938 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 938 - 1 = 2 * p + q :=
  ⟨1, 1873, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_939 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 939 - 1 = 2 * p + q :=
  ⟨2, 1873, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_940 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 940 - 1 = 2 * p + q :=
  ⟨1, 1877, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_941 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 941 - 1 = 2 * p + q :=
  ⟨1, 1879, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_942 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 942 - 1 = 2 * p + q :=
  ⟨2, 1879, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_943 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 943 - 1 = 2 * p + q :=
  ⟨3, 1879, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_944 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 944 - 1 = 2 * p + q :=
  ⟨5, 1877, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_945 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 945 - 1 = 2 * p + q :=
  ⟨5, 1879, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_946 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 946 - 1 = 2 * p + q :=
  ⟨1, 1889, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_947 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 947 - 1 = 2 * p + q :=
  ⟨2, 1889, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_948 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 948 - 1 = 2 * p + q :=
  ⟨3, 1889, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_949 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 949 - 1 = 2 * p + q :=
  ⟨13, 1871, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_950 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 950 - 1 = 2 * p + q :=
  ⟨5, 1889, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_951 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 951 - 1 = 2 * p + q :=
  ⟨11, 1879, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_952 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 952 - 1 = 2 * p + q :=
  ⟨1, 1901, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_953 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 953 - 1 = 2 * p + q :=
  ⟨2, 1901, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_954 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 954 - 1 = 2 * p + q :=
  ⟨3, 1901, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_955 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 955 - 1 = 2 * p + q :=
  ⟨1, 1907, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_956 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 956 - 1 = 2 * p + q :=
  ⟨2, 1907, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_957 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 957 - 1 = 2 * p + q :=
  ⟨3, 1907, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_958 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 958 - 1 = 2 * p + q :=
  ⟨1, 1913, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_959 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 959 - 1 = 2 * p + q :=
  ⟨2, 1913, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_960 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 960 - 1 = 2 * p + q :=
  ⟨3, 1913, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_961 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 961 - 1 = 2 * p + q :=
  ⟨7, 1907, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_962 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 962 - 1 = 2 * p + q :=
  ⟨5, 1913, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_963 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 963 - 1 = 2 * p + q :=
  ⟨23, 1879, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_964 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 964 - 1 = 2 * p + q :=
  ⟨7, 1913, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_965 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 965 - 1 = 2 * p + q :=
  ⟨11, 1907, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_966 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 966 - 1 = 2 * p + q :=
  ⟨29, 1873, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_967 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 967 - 1 = 2 * p + q :=
  ⟨1, 1931, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_968 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 968 - 1 = 2 * p + q :=
  ⟨1, 1933, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_969 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 969 - 1 = 2 * p + q :=
  ⟨2, 1933, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_970 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 970 - 1 = 2 * p + q :=
  ⟨3, 1933, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_971 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 971 - 1 = 2 * p + q :=
  ⟨5, 1931, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_972 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 972 - 1 = 2 * p + q :=
  ⟨5, 1933, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_973 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 973 - 1 = 2 * p + q :=
  ⟨7, 1931, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_974 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 974 - 1 = 2 * p + q :=
  ⟨7, 1933, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_975 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 975 - 1 = 2 * p + q :=
  ⟨41, 1867, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_976 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 976 - 1 = 2 * p + q :=
  ⟨1, 1949, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_977 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 977 - 1 = 2 * p + q :=
  ⟨1, 1951, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_978 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 978 - 1 = 2 * p + q :=
  ⟨2, 1951, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_979 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 979 - 1 = 2 * p + q :=
  ⟨3, 1951, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_980 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 980 - 1 = 2 * p + q :=
  ⟨5, 1949, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_981 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 981 - 1 = 2 * p + q :=
  ⟨5, 1951, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_982 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 982 - 1 = 2 * p + q :=
  ⟨7, 1949, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_983 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 983 - 1 = 2 * p + q :=
  ⟨7, 1951, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_984 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 984 - 1 = 2 * p + q :=
  ⟨17, 1933, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_985 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 985 - 1 = 2 * p + q :=
  ⟨19, 1931, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_986 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 986 - 1 = 2 * p + q :=
  ⟨11, 1949, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_987 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 987 - 1 = 2 * p + q :=
  ⟨11, 1951, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_988 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 988 - 1 = 2 * p + q :=
  ⟨1, 1973, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_989 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 989 - 1 = 2 * p + q :=
  ⟨2, 1973, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_990 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 990 - 1 = 2 * p + q :=
  ⟨3, 1973, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_991 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 991 - 1 = 2 * p + q :=
  ⟨1, 1979, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_992 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 992 - 1 = 2 * p + q :=
  ⟨2, 1979, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_993 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 993 - 1 = 2 * p + q :=
  ⟨3, 1979, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_994 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 994 - 1 = 2 * p + q :=
  ⟨7, 1973, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_995 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 995 - 1 = 2 * p + q :=
  ⟨1, 1987, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_996 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 996 - 1 = 2 * p + q :=
  ⟨2, 1987, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_997 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 997 - 1 = 2 * p + q :=
  ⟨3, 1987, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_998 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 998 - 1 = 2 * p + q :=
  ⟨1, 1993, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_999 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 999 - 1 = 2 * p + q :=
  ⟨2, 1993, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_1000 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 1000 - 1 = 2 * p + q :=
  ⟨1, 1997, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_1001 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 1001 - 1 = 2 * p + q :=
  ⟨1, 1999, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_1002 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 1002 - 1 = 2 * p + q :=
  ⟨2, 1999, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_1003 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 1003 - 1 = 2 * p + q :=
  ⟨1, 2003, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_1004 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 1004 - 1 = 2 * p + q :=
  ⟨2, 2003, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_1005 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 1005 - 1 = 2 * p + q :=
  ⟨3, 2003, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_1006 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 1006 - 1 = 2 * p + q :=
  ⟨7, 1997, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_1007 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 1007 - 1 = 2 * p + q :=
  ⟨1, 2011, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_1008 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 1008 - 1 = 2 * p + q :=
  ⟨2, 2011, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_1009 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 1009 - 1 = 2 * p + q :=
  ⟨3, 2011, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_1010 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 1010 - 1 = 2 * p + q :=
  ⟨1, 2017, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_1011 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 1011 - 1 = 2 * p + q :=
  ⟨2, 2017, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_1012 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 1012 - 1 = 2 * p + q :=
  ⟨3, 2017, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_1013 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 1013 - 1 = 2 * p + q :=
  ⟨7, 2011, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_1014 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 1014 - 1 = 2 * p + q :=
  ⟨5, 2017, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_1015 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 1015 - 1 = 2 * p + q :=
  ⟨1, 2027, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_1016 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 1016 - 1 = 2 * p + q :=
  ⟨1, 2029, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_1017 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 1017 - 1 = 2 * p + q :=
  ⟨2, 2029, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_1018 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 1018 - 1 = 2 * p + q :=
  ⟨3, 2029, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_1019 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 1019 - 1 = 2 * p + q :=
  ⟨5, 2027, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_1020 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 1020 - 1 = 2 * p + q :=
  ⟨5, 2029, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_1021 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 1021 - 1 = 2 * p + q :=
  ⟨1, 2039, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_1022 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 1022 - 1 = 2 * p + q :=
  ⟨2, 2039, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_1023 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 1023 - 1 = 2 * p + q :=
  ⟨3, 2039, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_1024 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 1024 - 1 = 2 * p + q :=
  ⟨37, 1973, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_1025 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 1025 - 1 = 2 * p + q :=
  ⟨5, 2039, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_1026 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 1026 - 1 = 2 * p + q :=
  ⟨11, 2029, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_1027 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 1027 - 1 = 2 * p + q :=
  ⟨7, 2039, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_1028 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 1028 - 1 = 2 * p + q :=
  ⟨1, 2053, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_1029 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 1029 - 1 = 2 * p + q :=
  ⟨2, 2053, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_1030 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 1030 - 1 = 2 * p + q :=
  ⟨3, 2053, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_1031 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 1031 - 1 = 2 * p + q :=
  ⟨11, 2039, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_1032 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 1032 - 1 = 2 * p + q :=
  ⟨5, 2053, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_1033 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 1033 - 1 = 2 * p + q :=
  ⟨1, 2063, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_1034 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 1034 - 1 = 2 * p + q :=
  ⟨2, 2063, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_1035 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 1035 - 1 = 2 * p + q :=
  ⟨3, 2063, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_1036 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 1036 - 1 = 2 * p + q :=
  ⟨1, 2069, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_1037 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 1037 - 1 = 2 * p + q :=
  ⟨2, 2069, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_1038 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 1038 - 1 = 2 * p + q :=
  ⟨3, 2069, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_1039 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 1039 - 1 = 2 * p + q :=
  ⟨7, 2063, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_1040 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 1040 - 1 = 2 * p + q :=
  ⟨5, 2069, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_1041 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 1041 - 1 = 2 * p + q :=
  ⟨41, 1999, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_1042 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 1042 - 1 = 2 * p + q :=
  ⟨1, 2081, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_1043 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 1043 - 1 = 2 * p + q :=
  ⟨1, 2083, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_1044 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 1044 - 1 = 2 * p + q :=
  ⟨2, 2083, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_1045 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 1045 - 1 = 2 * p + q :=
  ⟨1, 2087, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_1046 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 1046 - 1 = 2 * p + q :=
  ⟨1, 2089, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_1047 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 1047 - 1 = 2 * p + q :=
  ⟨2, 2089, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_1048 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 1048 - 1 = 2 * p + q :=
  ⟨3, 2089, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_1049 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 1049 - 1 = 2 * p + q :=
  ⟨5, 2087, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_1050 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 1050 - 1 = 2 * p + q :=
  ⟨5, 2089, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩

private theorem block_901_925 (n : ℕ) (hlo : 901 ≤ n) (hhi : n ≤ 925) :
    ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * n - 1 = 2 * p + q := by
  interval_cases n
  · exact exists_901
  · exact exists_902
  · exact exists_903
  · exact exists_904
  · exact exists_905
  · exact exists_906
  · exact exists_907
  · exact exists_908
  · exact exists_909
  · exact exists_910
  · exact exists_911
  · exact exists_912
  · exact exists_913
  · exact exists_914
  · exact exists_915
  · exact exists_916
  · exact exists_917
  · exact exists_918
  · exact exists_919
  · exact exists_920
  · exact exists_921
  · exact exists_922
  · exact exists_923
  · exact exists_924
  · exact exists_925
private theorem block_926_950 (n : ℕ) (hlo : 926 ≤ n) (hhi : n ≤ 950) :
    ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * n - 1 = 2 * p + q := by
  interval_cases n
  · exact exists_926
  · exact exists_927
  · exact exists_928
  · exact exists_929
  · exact exists_930
  · exact exists_931
  · exact exists_932
  · exact exists_933
  · exact exists_934
  · exact exists_935
  · exact exists_936
  · exact exists_937
  · exact exists_938
  · exact exists_939
  · exact exists_940
  · exact exists_941
  · exact exists_942
  · exact exists_943
  · exact exists_944
  · exact exists_945
  · exact exists_946
  · exact exists_947
  · exact exists_948
  · exact exists_949
  · exact exists_950
private theorem block_951_975 (n : ℕ) (hlo : 951 ≤ n) (hhi : n ≤ 975) :
    ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * n - 1 = 2 * p + q := by
  interval_cases n
  · exact exists_951
  · exact exists_952
  · exact exists_953
  · exact exists_954
  · exact exists_955
  · exact exists_956
  · exact exists_957
  · exact exists_958
  · exact exists_959
  · exact exists_960
  · exact exists_961
  · exact exists_962
  · exact exists_963
  · exact exists_964
  · exact exists_965
  · exact exists_966
  · exact exists_967
  · exact exists_968
  · exact exists_969
  · exact exists_970
  · exact exists_971
  · exact exists_972
  · exact exists_973
  · exact exists_974
  · exact exists_975
private theorem block_976_1000 (n : ℕ) (hlo : 976 ≤ n) (hhi : n ≤ 1000) :
    ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * n - 1 = 2 * p + q := by
  interval_cases n
  · exact exists_976
  · exact exists_977
  · exact exists_978
  · exact exists_979
  · exact exists_980
  · exact exists_981
  · exact exists_982
  · exact exists_983
  · exact exists_984
  · exact exists_985
  · exact exists_986
  · exact exists_987
  · exact exists_988
  · exact exists_989
  · exact exists_990
  · exact exists_991
  · exact exists_992
  · exact exists_993
  · exact exists_994
  · exact exists_995
  · exact exists_996
  · exact exists_997
  · exact exists_998
  · exact exists_999
  · exact exists_1000
private theorem block_1001_1025 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 1025) :
    ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * n - 1 = 2 * p + q := by
  interval_cases n
  · exact exists_1001
  · exact exists_1002
  · exact exists_1003
  · exact exists_1004
  · exact exists_1005
  · exact exists_1006
  · exact exists_1007
  · exact exists_1008
  · exact exists_1009
  · exact exists_1010
  · exact exists_1011
  · exact exists_1012
  · exact exists_1013
  · exact exists_1014
  · exact exists_1015
  · exact exists_1016
  · exact exists_1017
  · exact exists_1018
  · exact exists_1019
  · exact exists_1020
  · exact exists_1021
  · exact exists_1022
  · exact exists_1023
  · exact exists_1024
  · exact exists_1025
private theorem block_1026_1050 (n : ℕ) (hlo : 1026 ≤ n) (hhi : n ≤ 1050) :
    ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * n - 1 = 2 * p + q := by
  interval_cases n
  · exact exists_1026
  · exact exists_1027
  · exact exists_1028
  · exact exists_1029
  · exact exists_1030
  · exact exists_1031
  · exact exists_1032
  · exact exists_1033
  · exact exists_1034
  · exact exists_1035
  · exact exists_1036
  · exact exists_1037
  · exact exists_1038
  · exact exists_1039
  · exact exists_1040
  · exact exists_1041
  · exact exists_1042
  · exact exists_1043
  · exact exists_1044
  · exact exists_1045
  · exact exists_1046
  · exact exists_1047
  · exact exists_1048
  · exact exists_1049
  · exact exists_1050

private theorem of_range (n : ℕ) (hlo : 901 ≤ n) (hN : n ≤ 1050) :
    ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * n - 1 = 2 * p + q := by
  rcases Nat.lt_or_ge n 926 with h926 | h926
  · exact block_901_925 n hlo (Nat.lt_succ_iff.mp h926)
  rcases Nat.lt_or_ge n 951 with h951 | h951
  · exact block_926_950 n h926 (Nat.lt_succ_iff.mp h951)
  rcases Nat.lt_or_ge n 976 with h976 | h976
  · exact block_951_975 n h951 (Nat.lt_succ_iff.mp h976)
  rcases Nat.lt_or_ge n 1001 with h1001 | h1001
  · exact block_976_1000 n h976 (Nat.lt_succ_iff.mp h1001)
  rcases Nat.lt_or_ge n 1026 with h1026 | h1026
  · exact block_1001_1025 n h1001 (Nat.lt_succ_iff.mp h1026)
  exact block_1026_1050 n h1026 hN

def H1 : Prop := ∀ n : ℕ, 900 < n → n ≤ 1050 → ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * n - 1 = 2 * p + q

def H2 : Prop := ∀ n : ℕ, 1050 < n → ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * n - 1 = 2 * p + q

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 901 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a185091_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1050
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a185091_R1_H2_R1_H2_R1_H2_R1_H2_R1
