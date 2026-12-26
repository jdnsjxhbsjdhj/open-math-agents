import OMAReductions.R_oeis_a195901_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a195901.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1050 (cases in [901, 1050]). -/

namespace OMA.R_oeis_a195901_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a195901

private theorem exists_901 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 901 ∧ Nat.Coprime k 901 ∧ (quots 901 k).foldr max 0 ≤ 5 := by
  refine ⟨154, by decide, by decide, by decide, by decide⟩
private theorem exists_902 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 902 ∧ Nat.Coprime k 902 ∧ (quots 902 k).foldr max 0 ≤ 5 := by
  refine ⟨171, by decide, by decide, by decide, by decide⟩
private theorem exists_903 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 903 ∧ Nat.Coprime k 903 ∧ (quots 903 k).foldr max 0 ≤ 5 := by
  refine ⟨160, by decide, by decide, by decide, by decide⟩
private theorem exists_904 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 904 ∧ Nat.Coprime k 904 ∧ (quots 904 k).foldr max 0 ≤ 5 := by
  refine ⟨159, by decide, by decide, by decide, by decide⟩
private theorem exists_905 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 905 ∧ Nat.Coprime k 905 ∧ (quots 905 k).foldr max 0 ≤ 5 := by
  refine ⟨161, by decide, by decide, by decide, by decide⟩
private theorem exists_906 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 906 ∧ Nat.Coprime k 906 ∧ (quots 906 k).foldr max 0 ≤ 5 := by
  refine ⟨155, by decide, by decide, by decide, by decide⟩
private theorem exists_907 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 907 ∧ Nat.Coprime k 907 ∧ (quots 907 k).foldr max 0 ≤ 5 := by
  refine ⟨155, by decide, by decide, by decide, by decide⟩
private theorem exists_908 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 908 ∧ Nat.Coprime k 908 ∧ (quots 908 k).foldr max 0 ≤ 5 := by
  refine ⟨157, by decide, by decide, by decide, by decide⟩
private theorem exists_909 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 909 ∧ Nat.Coprime k 909 ∧ (quots 909 k).foldr max 0 ≤ 5 := by
  refine ⟨161, by decide, by decide, by decide, by decide⟩
private theorem exists_910 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 910 ∧ Nat.Coprime k 910 ∧ (quots 910 k).foldr max 0 ≤ 5 := by
  refine ⟨159, by decide, by decide, by decide, by decide⟩
private theorem exists_911 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 911 ∧ Nat.Coprime k 911 ∧ (quots 911 k).foldr max 0 ≤ 5 := by
  refine ⟨158, by decide, by decide, by decide, by decide⟩
private theorem exists_912 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 912 ∧ Nat.Coprime k 912 ∧ (quots 912 k).foldr max 0 ≤ 5 := by
  refine ⟨157, by decide, by decide, by decide, by decide⟩
private theorem exists_913 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 913 ∧ Nat.Coprime k 913 ∧ (quots 913 k).foldr max 0 ≤ 5 := by
  refine ⟨156, by decide, by decide, by decide, by decide⟩
private theorem exists_914 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 914 ∧ Nat.Coprime k 914 ∧ (quots 914 k).foldr max 0 ≤ 5 := by
  refine ⟨157, by decide, by decide, by decide, by decide⟩
private theorem exists_915 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 915 ∧ Nat.Coprime k 915 ∧ (quots 915 k).foldr max 0 ≤ 5 := by
  refine ⟨157, by decide, by decide, by decide, by decide⟩
private theorem exists_916 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 916 ∧ Nat.Coprime k 916 ∧ (quots 916 k).foldr max 0 ≤ 5 := by
  refine ⟨159, by decide, by decide, by decide, by decide⟩
private theorem exists_917 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 917 ∧ Nat.Coprime k 917 ∧ (quots 917 k).foldr max 0 ≤ 5 := by
  refine ⟨157, by decide, by decide, by decide, by decide⟩
private theorem exists_918 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 918 ∧ Nat.Coprime k 918 ∧ (quots 918 k).foldr max 0 ≤ 5 := by
  refine ⟨157, by decide, by decide, by decide, by decide⟩
private theorem exists_919 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 919 ∧ Nat.Coprime k 919 ∧ (quots 919 k).foldr max 0 ≤ 5 := by
  refine ⟨157, by decide, by decide, by decide, by decide⟩
private theorem exists_920 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 920 ∧ Nat.Coprime k 920 ∧ (quots 920 k).foldr max 0 ≤ 5 := by
  refine ⟨163, by decide, by decide, by decide, by decide⟩
private theorem exists_921 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 921 ∧ Nat.Coprime k 921 ∧ (quots 921 k).foldr max 0 ≤ 5 := by
  refine ⟨158, by decide, by decide, by decide, by decide⟩
private theorem exists_922 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 922 ∧ Nat.Coprime k 922 ∧ (quots 922 k).foldr max 0 ≤ 5 := by
  refine ⟨171, by decide, by decide, by decide, by decide⟩
private theorem exists_923 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 923 ∧ Nat.Coprime k 923 ∧ (quots 923 k).foldr max 0 ≤ 5 := by
  refine ⟨162, by decide, by decide, by decide, by decide⟩
private theorem exists_924 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 924 ∧ Nat.Coprime k 924 ∧ (quots 924 k).foldr max 0 ≤ 5 := by
  refine ⟨193, by decide, by decide, by decide, by decide⟩
private theorem exists_925 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 925 ∧ Nat.Coprime k 925 ∧ (quots 925 k).foldr max 0 ≤ 5 := by
  refine ⟨162, by decide, by decide, by decide, by decide⟩
private theorem exists_926 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 926 ∧ Nat.Coprime k 926 ∧ (quots 926 k).foldr max 0 ≤ 5 := by
  refine ⟨165, by decide, by decide, by decide, by decide⟩
private theorem exists_927 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 927 ∧ Nat.Coprime k 927 ∧ (quots 927 k).foldr max 0 ≤ 5 := by
  refine ⟨160, by decide, by decide, by decide, by decide⟩
private theorem exists_928 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 928 ∧ Nat.Coprime k 928 ∧ (quots 928 k).foldr max 0 ≤ 5 := by
  refine ⟨161, by decide, by decide, by decide, by decide⟩
private theorem exists_929 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 929 ∧ Nat.Coprime k 929 ∧ (quots 929 k).foldr max 0 ≤ 5 := by
  refine ⟨159, by decide, by decide, by decide, by decide⟩
private theorem exists_930 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 930 ∧ Nat.Coprime k 930 ∧ (quots 930 k).foldr max 0 ≤ 5 := by
  refine ⟨197, by decide, by decide, by decide, by decide⟩
private theorem exists_931 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 931 ∧ Nat.Coprime k 931 ∧ (quots 931 k).foldr max 0 ≤ 5 := by
  refine ⟨167, by decide, by decide, by decide, by decide⟩
private theorem exists_932 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 932 ∧ Nat.Coprime k 932 ∧ (quots 932 k).foldr max 0 ≤ 5 := by
  refine ⟨161, by decide, by decide, by decide, by decide⟩
private theorem exists_933 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 933 ∧ Nat.Coprime k 933 ∧ (quots 933 k).foldr max 0 ≤ 5 := by
  refine ⟨163, by decide, by decide, by decide, by decide⟩
private theorem exists_934 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 934 ∧ Nat.Coprime k 934 ∧ (quots 934 k).foldr max 0 ≤ 5 := by
  refine ⟨163, by decide, by decide, by decide, by decide⟩
private theorem exists_935 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 935 ∧ Nat.Coprime k 935 ∧ (quots 935 k).foldr max 0 ≤ 5 := by
  refine ⟨162, by decide, by decide, by decide, by decide⟩
private theorem exists_936 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 936 ∧ Nat.Coprime k 936 ∧ (quots 936 k).foldr max 0 ≤ 5 := by
  refine ⟨161, by decide, by decide, by decide, by decide⟩
private theorem exists_937 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 937 ∧ Nat.Coprime k 937 ∧ (quots 937 k).foldr max 0 ≤ 5 := by
  refine ⟨161, by decide, by decide, by decide, by decide⟩
private theorem exists_938 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 938 ∧ Nat.Coprime k 938 ∧ (quots 938 k).foldr max 0 ≤ 5 := by
  refine ⟨165, by decide, by decide, by decide, by decide⟩
private theorem exists_939 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 939 ∧ Nat.Coprime k 939 ∧ (quots 939 k).foldr max 0 ≤ 5 := by
  refine ⟨163, by decide, by decide, by decide, by decide⟩
private theorem exists_940 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 940 ∧ Nat.Coprime k 940 ∧ (quots 940 k).foldr max 0 ≤ 5 := by
  refine ⟨161, by decide, by decide, by decide, by decide⟩
private theorem exists_941 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 941 ∧ Nat.Coprime k 941 ∧ (quots 941 k).foldr max 0 ≤ 5 := by
  refine ⟨161, by decide, by decide, by decide, by decide⟩
private theorem exists_942 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 942 ∧ Nat.Coprime k 942 ∧ (quots 942 k).foldr max 0 ≤ 5 := by
  refine ⟨161, by decide, by decide, by decide, by decide⟩
private theorem exists_943 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 943 ∧ Nat.Coprime k 943 ∧ (quots 943 k).foldr max 0 ≤ 5 := by
  refine ⟨162, by decide, by decide, by decide, by decide⟩
private theorem exists_944 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 944 ∧ Nat.Coprime k 944 ∧ (quots 944 k).foldr max 0 ≤ 5 := by
  refine ⟨165, by decide, by decide, by decide, by decide⟩
private theorem exists_945 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 945 ∧ Nat.Coprime k 945 ∧ (quots 945 k).foldr max 0 ≤ 5 := by
  refine ⟨169, by decide, by decide, by decide, by decide⟩
private theorem exists_946 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 946 ∧ Nat.Coprime k 946 ∧ (quots 946 k).foldr max 0 ≤ 5 := by
  refine ⟨181, by decide, by decide, by decide, by decide⟩
private theorem exists_947 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 947 ∧ Nat.Coprime k 947 ∧ (quots 947 k).foldr max 0 ≤ 5 := by
  refine ⟨164, by decide, by decide, by decide, by decide⟩
private theorem exists_948 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 948 ∧ Nat.Coprime k 948 ∧ (quots 948 k).foldr max 0 ≤ 5 := by
  refine ⟨163, by decide, by decide, by decide, by decide⟩
private theorem exists_949 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 949 ∧ Nat.Coprime k 949 ∧ (quots 949 k).foldr max 0 ≤ 5 := by
  refine ⟨163, by decide, by decide, by decide, by decide⟩
private theorem exists_950 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 950 ∧ Nat.Coprime k 950 ∧ (quots 950 k).foldr max 0 ≤ 5 := by
  refine ⟨163, by decide, by decide, by decide, by decide⟩
private theorem exists_951 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 951 ∧ Nat.Coprime k 951 ∧ (quots 951 k).foldr max 0 ≤ 5 := by
  refine ⟨166, by decide, by decide, by decide, by decide⟩
private theorem exists_952 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 952 ∧ Nat.Coprime k 952 ∧ (quots 952 k).foldr max 0 ≤ 5 := by
  refine ⟨163, by decide, by decide, by decide, by decide⟩
private theorem exists_953 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 953 ∧ Nat.Coprime k 953 ∧ (quots 953 k).foldr max 0 ≤ 5 := by
  refine ⟨164, by decide, by decide, by decide, by decide⟩
private theorem exists_954 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 954 ∧ Nat.Coprime k 954 ∧ (quots 954 k).foldr max 0 ≤ 5 := by
  refine ⟨163, by decide, by decide, by decide, by decide⟩
private theorem exists_955 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 955 ∧ Nat.Coprime k 955 ∧ (quots 955 k).foldr max 0 ≤ 5 := by
  refine ⟨167, by decide, by decide, by decide, by decide⟩
private theorem exists_956 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 956 ∧ Nat.Coprime k 956 ∧ (quots 956 k).foldr max 0 ≤ 5 := by
  refine ⟨165, by decide, by decide, by decide, by decide⟩
private theorem exists_957 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 957 ∧ Nat.Coprime k 957 ∧ (quots 957 k).foldr max 0 ≤ 5 := by
  refine ⟨172, by decide, by decide, by decide, by decide⟩
private theorem exists_958 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 958 ∧ Nat.Coprime k 958 ∧ (quots 958 k).foldr max 0 ≤ 5 := by
  refine ⟨177, by decide, by decide, by decide, by decide⟩
private theorem exists_959 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 959 ∧ Nat.Coprime k 959 ∧ (quots 959 k).foldr max 0 ≤ 5 := by
  refine ⟨164, by decide, by decide, by decide, by decide⟩
private theorem exists_960 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 960 ∧ Nat.Coprime k 960 ∧ (quots 960 k).foldr max 0 ≤ 5 := by
  refine ⟨173, by decide, by decide, by decide, by decide⟩
private theorem exists_961 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 961 ∧ Nat.Coprime k 961 ∧ (quots 961 k).foldr max 0 ≤ 5 := by
  refine ⟨165, by decide, by decide, by decide, by decide⟩
private theorem exists_962 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 962 ∧ Nat.Coprime k 962 ∧ (quots 962 k).foldr max 0 ≤ 5 := by
  refine ⟨167, by decide, by decide, by decide, by decide⟩
private theorem exists_963 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 963 ∧ Nat.Coprime k 963 ∧ (quots 963 k).foldr max 0 ≤ 5 := by
  refine ⟨167, by decide, by decide, by decide, by decide⟩
private theorem exists_964 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 964 ∧ Nat.Coprime k 964 ∧ (quots 964 k).foldr max 0 ≤ 5 := by
  refine ⟨169, by decide, by decide, by decide, by decide⟩
private theorem exists_965 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 965 ∧ Nat.Coprime k 965 ∧ (quots 965 k).foldr max 0 ≤ 5 := by
  refine ⟨166, by decide, by decide, by decide, by decide⟩
private theorem exists_966 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 966 ∧ Nat.Coprime k 966 ∧ (quots 966 k).foldr max 0 ≤ 5 := by
  refine ⟨167, by decide, by decide, by decide, by decide⟩
private theorem exists_967 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 967 ∧ Nat.Coprime k 967 ∧ (quots 967 k).foldr max 0 ≤ 5 := by
  refine ⟨166, by decide, by decide, by decide, by decide⟩
private theorem exists_968 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 968 ∧ Nat.Coprime k 968 ∧ (quots 968 k).foldr max 0 ≤ 5 := by
  refine ⟨179, by decide, by decide, by decide, by decide⟩
private theorem exists_969 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 969 ∧ Nat.Coprime k 969 ∧ (quots 969 k).foldr max 0 ≤ 5 := by
  refine ⟨172, by decide, by decide, by decide, by decide⟩
private theorem exists_970 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 970 ∧ Nat.Coprime k 970 ∧ (quots 970 k).foldr max 0 ≤ 5 := by
  refine ⟨167, by decide, by decide, by decide, by decide⟩
private theorem exists_971 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 971 ∧ Nat.Coprime k 971 ∧ (quots 971 k).foldr max 0 ≤ 5 := by
  refine ⟨166, by decide, by decide, by decide, by decide⟩
private theorem exists_972 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 972 ∧ Nat.Coprime k 972 ∧ (quots 972 k).foldr max 0 ≤ 5 := by
  refine ⟨167, by decide, by decide, by decide, by decide⟩
private theorem exists_973 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 973 ∧ Nat.Coprime k 973 ∧ (quots 973 k).foldr max 0 ≤ 5 := by
  refine ⟨170, by decide, by decide, by decide, by decide⟩
private theorem exists_974 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 974 ∧ Nat.Coprime k 974 ∧ (quots 974 k).foldr max 0 ≤ 5 := by
  refine ⟨169, by decide, by decide, by decide, by decide⟩
private theorem exists_975 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 975 ∧ Nat.Coprime k 975 ∧ (quots 975 k).foldr max 0 ≤ 5 := by
  refine ⟨167, by decide, by decide, by decide, by decide⟩
private theorem exists_976 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 976 ∧ Nat.Coprime k 976 ∧ (quots 976 k).foldr max 0 ≤ 5 := by
  refine ⟨167, by decide, by decide, by decide, by decide⟩
private theorem exists_977 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 977 ∧ Nat.Coprime k 977 ∧ (quots 977 k).foldr max 0 ≤ 5 := by
  refine ⟨168, by decide, by decide, by decide, by decide⟩
private theorem exists_978 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 978 ∧ Nat.Coprime k 978 ∧ (quots 978 k).foldr max 0 ≤ 5 := by
  refine ⟨169, by decide, by decide, by decide, by decide⟩
private theorem exists_979 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 979 ∧ Nat.Coprime k 979 ∧ (quots 979 k).foldr max 0 ≤ 5 := by
  refine ⟨168, by decide, by decide, by decide, by decide⟩
private theorem exists_980 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 980 ∧ Nat.Coprime k 980 ∧ (quots 980 k).foldr max 0 ≤ 5 := by
  refine ⟨181, by decide, by decide, by decide, by decide⟩
private theorem exists_981 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 981 ∧ Nat.Coprime k 981 ∧ (quots 981 k).foldr max 0 ≤ 5 := by
  refine ⟨170, by decide, by decide, by decide, by decide⟩
private theorem exists_982 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 982 ∧ Nat.Coprime k 982 ∧ (quots 982 k).foldr max 0 ≤ 5 := by
  refine ⟨169, by decide, by decide, by decide, by decide⟩
private theorem exists_983 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 983 ∧ Nat.Coprime k 983 ∧ (quots 983 k).foldr max 0 ≤ 5 := by
  refine ⟨168, by decide, by decide, by decide, by decide⟩
private theorem exists_984 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 984 ∧ Nat.Coprime k 984 ∧ (quots 984 k).foldr max 0 ≤ 5 := by
  refine ⟨169, by decide, by decide, by decide, by decide⟩
private theorem exists_985 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 985 ∧ Nat.Coprime k 985 ∧ (quots 985 k).foldr max 0 ≤ 5 := by
  refine ⟨169, by decide, by decide, by decide, by decide⟩
private theorem exists_986 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 986 ∧ Nat.Coprime k 986 ∧ (quots 986 k).foldr max 0 ≤ 5 := by
  refine ⟨171, by decide, by decide, by decide, by decide⟩
private theorem exists_987 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 987 ∧ Nat.Coprime k 987 ∧ (quots 987 k).foldr max 0 ≤ 5 := by
  refine ⟨172, by decide, by decide, by decide, by decide⟩
private theorem exists_988 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 988 ∧ Nat.Coprime k 988 ∧ (quots 988 k).foldr max 0 ≤ 5 := by
  refine ⟨173, by decide, by decide, by decide, by decide⟩
private theorem exists_989 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 989 ∧ Nat.Coprime k 989 ∧ (quots 989 k).foldr max 0 ≤ 5 := by
  refine ⟨171, by decide, by decide, by decide, by decide⟩
private theorem exists_990 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 990 ∧ Nat.Coprime k 990 ∧ (quots 990 k).foldr max 0 ≤ 5 := by
  refine ⟨191, by decide, by decide, by decide, by decide⟩
private theorem exists_991 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 991 ∧ Nat.Coprime k 991 ∧ (quots 991 k).foldr max 0 ≤ 5 := by
  refine ⟨176, by decide, by decide, by decide, by decide⟩
private theorem exists_992 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 992 ∧ Nat.Coprime k 992 ∧ (quots 992 k).foldr max 0 ≤ 5 := by
  refine ⟨173, by decide, by decide, by decide, by decide⟩
private theorem exists_993 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 993 ∧ Nat.Coprime k 993 ∧ (quots 993 k).foldr max 0 ≤ 5 := by
  refine ⟨170, by decide, by decide, by decide, by decide⟩
private theorem exists_994 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 994 ∧ Nat.Coprime k 994 ∧ (quots 994 k).foldr max 0 ≤ 5 := by
  refine ⟨179, by decide, by decide, by decide, by decide⟩
private theorem exists_995 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 995 ∧ Nat.Coprime k 995 ∧ (quots 995 k).foldr max 0 ≤ 5 := by
  refine ⟨172, by decide, by decide, by decide, by decide⟩
private theorem exists_996 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 996 ∧ Nat.Coprime k 996 ∧ (quots 996 k).foldr max 0 ≤ 5 := by
  refine ⟨179, by decide, by decide, by decide, by decide⟩
private theorem exists_997 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 997 ∧ Nat.Coprime k 997 ∧ (quots 997 k).foldr max 0 ≤ 5 := by
  refine ⟨173, by decide, by decide, by decide, by decide⟩
private theorem exists_998 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 998 ∧ Nat.Coprime k 998 ∧ (quots 998 k).foldr max 0 ≤ 5 := by
  refine ⟨175, by decide, by decide, by decide, by decide⟩
private theorem exists_999 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 999 ∧ Nat.Coprime k 999 ∧ (quots 999 k).foldr max 0 ≤ 5 := by
  refine ⟨172, by decide, by decide, by decide, by decide⟩
private theorem exists_1000 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 1000 ∧ Nat.Coprime k 1000 ∧ (quots 1000 k).foldr max 0 ≤ 5 := by
  refine ⟨171, by decide, by decide, by decide, by decide⟩
private theorem exists_1001 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 1001 ∧ Nat.Coprime k 1001 ∧ (quots 1001 k).foldr max 0 ≤ 5 := by
  refine ⟨171, by decide, by decide, by decide, by decide⟩
private theorem exists_1002 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 1002 ∧ Nat.Coprime k 1002 ∧ (quots 1002 k).foldr max 0 ≤ 5 := by
  refine ⟨175, by decide, by decide, by decide, by decide⟩
private theorem exists_1003 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 1003 ∧ Nat.Coprime k 1003 ∧ (quots 1003 k).foldr max 0 ≤ 5 := by
  refine ⟨175, by decide, by decide, by decide, by decide⟩
private theorem exists_1004 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 1004 ∧ Nat.Coprime k 1004 ∧ (quots 1004 k).foldr max 0 ≤ 5 := by
  refine ⟨181, by decide, by decide, by decide, by decide⟩
private theorem exists_1005 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 1005 ∧ Nat.Coprime k 1005 ∧ (quots 1005 k).foldr max 0 ≤ 5 := by
  refine ⟨172, by decide, by decide, by decide, by decide⟩
private theorem exists_1006 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 1006 ∧ Nat.Coprime k 1006 ∧ (quots 1006 k).foldr max 0 ≤ 5 := by
  refine ⟨179, by decide, by decide, by decide, by decide⟩
private theorem exists_1007 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 1007 ∧ Nat.Coprime k 1007 ∧ (quots 1007 k).foldr max 0 ≤ 5 := by
  refine ⟨173, by decide, by decide, by decide, by decide⟩
private theorem exists_1008 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 1008 ∧ Nat.Coprime k 1008 ∧ (quots 1008 k).foldr max 0 ≤ 5 := by
  refine ⟨173, by decide, by decide, by decide, by decide⟩
private theorem exists_1009 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 1009 ∧ Nat.Coprime k 1009 ∧ (quots 1009 k).foldr max 0 ≤ 5 := by
  refine ⟨175, by decide, by decide, by decide, by decide⟩
private theorem exists_1010 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 1010 ∧ Nat.Coprime k 1010 ∧ (quots 1010 k).foldr max 0 ≤ 5 := by
  refine ⟨173, by decide, by decide, by decide, by decide⟩
private theorem exists_1011 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 1011 ∧ Nat.Coprime k 1011 ∧ (quots 1011 k).foldr max 0 ≤ 5 := by
  refine ⟨173, by decide, by decide, by decide, by decide⟩
private theorem exists_1012 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 1012 ∧ Nat.Coprime k 1012 ∧ (quots 1012 k).foldr max 0 ≤ 5 := by
  refine ⟨177, by decide, by decide, by decide, by decide⟩
private theorem exists_1013 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 1013 ∧ Nat.Coprime k 1013 ∧ (quots 1013 k).foldr max 0 ≤ 5 := by
  refine ⟨174, by decide, by decide, by decide, by decide⟩
private theorem exists_1014 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 1014 ∧ Nat.Coprime k 1014 ∧ (quots 1014 k).foldr max 0 ≤ 5 := by
  refine ⟨187, by decide, by decide, by decide, by decide⟩
private theorem exists_1015 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 1015 ∧ Nat.Coprime k 1015 ∧ (quots 1015 k).foldr max 0 ≤ 5 := by
  refine ⟨176, by decide, by decide, by decide, by decide⟩
private theorem exists_1016 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 1016 ∧ Nat.Coprime k 1016 ∧ (quots 1016 k).foldr max 0 ≤ 5 := by
  refine ⟨177, by decide, by decide, by decide, by decide⟩
private theorem exists_1017 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 1017 ∧ Nat.Coprime k 1017 ∧ (quots 1017 k).foldr max 0 ≤ 5 := by
  refine ⟨175, by decide, by decide, by decide, by decide⟩
private theorem exists_1018 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 1018 ∧ Nat.Coprime k 1018 ∧ (quots 1018 k).foldr max 0 ≤ 5 := by
  refine ⟨189, by decide, by decide, by decide, by decide⟩
private theorem exists_1019 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 1019 ∧ Nat.Coprime k 1019 ∧ (quots 1019 k).foldr max 0 ≤ 5 := by
  refine ⟨175, by decide, by decide, by decide, by decide⟩
private theorem exists_1020 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 1020 ∧ Nat.Coprime k 1020 ∧ (quots 1020 k).foldr max 0 ≤ 5 := by
  refine ⟨179, by decide, by decide, by decide, by decide⟩
private theorem exists_1021 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 1021 ∧ Nat.Coprime k 1021 ∧ (quots 1021 k).foldr max 0 ≤ 5 := by
  refine ⟨178, by decide, by decide, by decide, by decide⟩
private theorem exists_1022 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 1022 ∧ Nat.Coprime k 1022 ∧ (quots 1022 k).foldr max 0 ≤ 5 := by
  refine ⟨177, by decide, by decide, by decide, by decide⟩
private theorem exists_1023 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 1023 ∧ Nat.Coprime k 1023 ∧ (quots 1023 k).foldr max 0 ≤ 5 := by
  refine ⟨188, by decide, by decide, by decide, by decide⟩
private theorem exists_1024 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 1024 ∧ Nat.Coprime k 1024 ∧ (quots 1024 k).foldr max 0 ≤ 5 := by
  refine ⟨175, by decide, by decide, by decide, by decide⟩
private theorem exists_1025 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 1025 ∧ Nat.Coprime k 1025 ∧ (quots 1025 k).foldr max 0 ≤ 5 := by
  refine ⟨177, by decide, by decide, by decide, by decide⟩
private theorem exists_1026 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 1026 ∧ Nat.Coprime k 1026 ∧ (quots 1026 k).foldr max 0 ≤ 5 := by
  refine ⟨179, by decide, by decide, by decide, by decide⟩
private theorem exists_1027 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 1027 ∧ Nat.Coprime k 1027 ∧ (quots 1027 k).foldr max 0 ≤ 5 := by
  refine ⟨179, by decide, by decide, by decide, by decide⟩
private theorem exists_1028 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 1028 ∧ Nat.Coprime k 1028 ∧ (quots 1028 k).foldr max 0 ≤ 5 := by
  refine ⟨183, by decide, by decide, by decide, by decide⟩
private theorem exists_1029 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 1029 ∧ Nat.Coprime k 1029 ∧ (quots 1029 k).foldr max 0 ≤ 5 := by
  refine ⟨178, by decide, by decide, by decide, by decide⟩
private theorem exists_1030 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 1030 ∧ Nat.Coprime k 1030 ∧ (quots 1030 k).foldr max 0 ≤ 5 := by
  refine ⟨181, by decide, by decide, by decide, by decide⟩
private theorem exists_1031 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 1031 ∧ Nat.Coprime k 1031 ∧ (quots 1031 k).foldr max 0 ≤ 5 := by
  refine ⟨177, by decide, by decide, by decide, by decide⟩
private theorem exists_1032 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 1032 ∧ Nat.Coprime k 1032 ∧ (quots 1032 k).foldr max 0 ≤ 5 := by
  refine ⟨179, by decide, by decide, by decide, by decide⟩
private theorem exists_1033 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 1033 ∧ Nat.Coprime k 1033 ∧ (quots 1033 k).foldr max 0 ≤ 5 := by
  refine ⟨179, by decide, by decide, by decide, by decide⟩
private theorem exists_1034 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 1034 ∧ Nat.Coprime k 1034 ∧ (quots 1034 k).foldr max 0 ≤ 5 := by
  refine ⟨185, by decide, by decide, by decide, by decide⟩
private theorem exists_1035 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 1035 ∧ Nat.Coprime k 1035 ∧ (quots 1035 k).foldr max 0 ≤ 5 := by
  refine ⟨179, by decide, by decide, by decide, by decide⟩
private theorem exists_1036 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 1036 ∧ Nat.Coprime k 1036 ∧ (quots 1036 k).foldr max 0 ≤ 5 := by
  refine ⟨177, by decide, by decide, by decide, by decide⟩
private theorem exists_1037 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 1037 ∧ Nat.Coprime k 1037 ∧ (quots 1037 k).foldr max 0 ≤ 5 := by
  refine ⟨180, by decide, by decide, by decide, by decide⟩
private theorem exists_1038 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 1038 ∧ Nat.Coprime k 1038 ∧ (quots 1038 k).foldr max 0 ≤ 5 := by
  refine ⟨181, by decide, by decide, by decide, by decide⟩
private theorem exists_1039 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 1039 ∧ Nat.Coprime k 1039 ∧ (quots 1039 k).foldr max 0 ≤ 5 := by
  refine ⟨180, by decide, by decide, by decide, by decide⟩
private theorem exists_1040 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 1040 ∧ Nat.Coprime k 1040 ∧ (quots 1040 k).foldr max 0 ≤ 5 := by
  refine ⟨179, by decide, by decide, by decide, by decide⟩
private theorem exists_1041 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 1041 ∧ Nat.Coprime k 1041 ∧ (quots 1041 k).foldr max 0 ≤ 5 := by
  refine ⟨178, by decide, by decide, by decide, by decide⟩
private theorem exists_1042 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 1042 ∧ Nat.Coprime k 1042 ∧ (quots 1042 k).foldr max 0 ≤ 5 := by
  refine ⟨183, by decide, by decide, by decide, by decide⟩
private theorem exists_1043 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 1043 ∧ Nat.Coprime k 1043 ∧ (quots 1043 k).foldr max 0 ≤ 5 := by
  refine ⟨179, by decide, by decide, by decide, by decide⟩
private theorem exists_1044 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 1044 ∧ Nat.Coprime k 1044 ∧ (quots 1044 k).foldr max 0 ≤ 5 := by
  refine ⟨181, by decide, by decide, by decide, by decide⟩
private theorem exists_1045 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 1045 ∧ Nat.Coprime k 1045 ∧ (quots 1045 k).foldr max 0 ≤ 5 := by
  refine ⟨179, by decide, by decide, by decide, by decide⟩
private theorem exists_1046 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 1046 ∧ Nat.Coprime k 1046 ∧ (quots 1046 k).foldr max 0 ≤ 5 := by
  refine ⟨179, by decide, by decide, by decide, by decide⟩
private theorem exists_1047 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 1047 ∧ Nat.Coprime k 1047 ∧ (quots 1047 k).foldr max 0 ≤ 5 := by
  refine ⟨179, by decide, by decide, by decide, by decide⟩
private theorem exists_1048 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 1048 ∧ Nat.Coprime k 1048 ∧ (quots 1048 k).foldr max 0 ≤ 5 := by
  refine ⟨181, by decide, by decide, by decide, by decide⟩
private theorem exists_1049 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 1049 ∧ Nat.Coprime k 1049 ∧ (quots 1049 k).foldr max 0 ≤ 5 := by
  refine ⟨182, by decide, by decide, by decide, by decide⟩
private theorem exists_1050 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 1050 ∧ Nat.Coprime k 1050 ∧ (quots 1050 k).foldr max 0 ≤ 5 := by
  refine ⟨193, by decide, by decide, by decide, by decide⟩

private theorem block_901_925 (n : ℕ) (hlo : 901 ≤ n) (hhi : n ≤ 925) :
    ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5 := by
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
    ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5 := by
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
    ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5 := by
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
    ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5 := by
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
    ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5 := by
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
    ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5 := by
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
    ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5 := by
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

def H1 : Prop := ∀ n : ℕ, 900 < n → n ≤ 1050 → ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5

def H2 : Prop := ∀ n : ℕ, 1050 < n → ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 901 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a195901_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1050
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a195901_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
