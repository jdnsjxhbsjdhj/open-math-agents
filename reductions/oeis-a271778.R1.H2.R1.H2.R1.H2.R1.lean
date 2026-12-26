import OMAReductions.R_oeis_a271778_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a271778.R1.H2.R1.H2.R1 at n = 1050 (cases in [901, 1050]). -/

namespace OMA.R_oeis_a271778_R1_H2_R1_H2_R1_H2_R1

private theorem exists_901 (ho : 901 % 4 = 2) :
    ∃ x y z w : ℕ, 901 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_902 (ho : 902 % 4 = 2) :
    ∃ x y z w : ℕ, 902 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨8, 26, 9, 9, by norm_num, ⟨43, by norm_num⟩⟩
private theorem exists_903 (ho : 903 % 4 = 2) :
    ∃ x y z w : ℕ, 903 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_904 (ho : 904 % 4 = 2) :
    ∃ x y z w : ℕ, 904 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_905 (ho : 905 % 4 = 2) :
    ∃ x y z w : ℕ, 905 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_906 (ho : 906 % 4 = 2) :
    ∃ x y z w : ℕ, 906 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 19, 23, 4, by norm_num, ⟨60, by norm_num⟩⟩
private theorem exists_907 (ho : 907 % 4 = 2) :
    ∃ x y z w : ℕ, 907 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_908 (ho : 908 % 4 = 2) :
    ∃ x y z w : ℕ, 908 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_909 (ho : 909 % 4 = 2) :
    ∃ x y z w : ℕ, 909 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_910 (ho : 910 % 4 = 2) :
    ∃ x y z w : ℕ, 910 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 5, 25, 16, by norm_num, ⟨34, by norm_num⟩⟩
private theorem exists_911 (ho : 911 % 4 = 2) :
    ∃ x y z w : ℕ, 911 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_912 (ho : 912 % 4 = 2) :
    ∃ x y z w : ℕ, 912 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_913 (ho : 913 % 4 = 2) :
    ∃ x y z w : ℕ, 913 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_914 (ho : 914 % 4 = 2) :
    ∃ x y z w : ℕ, 914 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 25, 12, 12, by norm_num, ⟨38, by norm_num⟩⟩
private theorem exists_915 (ho : 915 % 4 = 2) :
    ∃ x y z w : ℕ, 915 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_916 (ho : 916 % 4 = 2) :
    ∃ x y z w : ℕ, 916 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_917 (ho : 917 % 4 = 2) :
    ∃ x y z w : ℕ, 917 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_918 (ho : 918 % 4 = 2) :
    ∃ x y z w : ℕ, 918 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 8, 25, 15, by norm_num, ⟨39, by norm_num⟩⟩
private theorem exists_919 (ho : 919 % 4 = 2) :
    ∃ x y z w : ℕ, 919 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_920 (ho : 920 % 4 = 2) :
    ∃ x y z w : ℕ, 920 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_921 (ho : 921 % 4 = 2) :
    ∃ x y z w : ℕ, 921 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_922 (ho : 922 % 4 = 2) :
    ∃ x y z w : ℕ, 922 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 21, 15, 16, by norm_num, ⟨20, by norm_num⟩⟩
private theorem exists_923 (ho : 923 % 4 = 2) :
    ∃ x y z w : ℕ, 923 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_924 (ho : 924 % 4 = 2) :
    ∃ x y z w : ℕ, 924 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_925 (ho : 925 % 4 = 2) :
    ∃ x y z w : ℕ, 925 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_926 (ho : 926 % 4 = 2) :
    ∃ x y z w : ℕ, 926 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 14, 27, 1, by norm_num, ⟨65, by norm_num⟩⟩
private theorem exists_927 (ho : 927 % 4 = 2) :
    ∃ x y z w : ℕ, 927 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_928 (ho : 928 % 4 = 2) :
    ∃ x y z w : ℕ, 928 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_929 (ho : 929 % 4 = 2) :
    ∃ x y z w : ℕ, 929 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_930 (ho : 930 % 4 = 2) :
    ∃ x y z w : ℕ, 930 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 27, 14, 2, by norm_num, ⟨56, by norm_num⟩⟩
private theorem exists_931 (ho : 931 % 4 = 2) :
    ∃ x y z w : ℕ, 931 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_932 (ho : 932 % 4 = 2) :
    ∃ x y z w : ℕ, 932 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_933 (ho : 933 % 4 = 2) :
    ∃ x y z w : ℕ, 933 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_934 (ho : 934 % 4 = 2) :
    ∃ x y z w : ℕ, 934 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 6, 27, 13, by norm_num, ⟨49, by norm_num⟩⟩
private theorem exists_935 (ho : 935 % 4 = 2) :
    ∃ x y z w : ℕ, 935 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_936 (ho : 936 % 4 = 2) :
    ∃ x y z w : ℕ, 936 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_937 (ho : 937 % 4 = 2) :
    ∃ x y z w : ℕ, 937 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_938 (ho : 938 % 4 = 2) :
    ∃ x y z w : ℕ, 938 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨4, 27, 7, 12, by norm_num, ⟨36, by norm_num⟩⟩
private theorem exists_939 (ho : 939 % 4 = 2) :
    ∃ x y z w : ℕ, 939 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_940 (ho : 940 % 4 = 2) :
    ∃ x y z w : ℕ, 940 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_941 (ho : 941 % 4 = 2) :
    ∃ x y z w : ℕ, 941 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_942 (ho : 942 % 4 = 2) :
    ∃ x y z w : ℕ, 942 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 12, 25, 13, by norm_num, ⟨47, by norm_num⟩⟩
private theorem exists_943 (ho : 943 % 4 = 2) :
    ∃ x y z w : ℕ, 943 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_944 (ho : 944 % 4 = 2) :
    ∃ x y z w : ℕ, 944 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_945 (ho : 945 % 4 = 2) :
    ∃ x y z w : ℕ, 945 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_946 (ho : 946 % 4 = 2) :
    ∃ x y z w : ℕ, 946 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 19, 22, 10, by norm_num, ⟨52, by norm_num⟩⟩
private theorem exists_947 (ho : 947 % 4 = 2) :
    ∃ x y z w : ℕ, 947 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_948 (ho : 948 % 4 = 2) :
    ∃ x y z w : ℕ, 948 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_949 (ho : 949 % 4 = 2) :
    ∃ x y z w : ℕ, 949 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_950 (ho : 950 % 4 = 2) :
    ∃ x y z w : ℕ, 950 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨6, 20, 15, 17, by norm_num, ⟨7, by norm_num⟩⟩
private theorem exists_951 (ho : 951 % 4 = 2) :
    ∃ x y z w : ℕ, 951 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_952 (ho : 952 % 4 = 2) :
    ∃ x y z w : ℕ, 952 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_953 (ho : 953 % 4 = 2) :
    ∃ x y z w : ℕ, 953 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_954 (ho : 954 % 4 = 2) :
    ∃ x y z w : ℕ, 954 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 12, 24, 15, by norm_num, ⟨39, by norm_num⟩⟩
private theorem exists_955 (ho : 955 % 4 = 2) :
    ∃ x y z w : ℕ, 955 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_956 (ho : 956 % 4 = 2) :
    ∃ x y z w : ℕ, 956 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_957 (ho : 957 % 4 = 2) :
    ∃ x y z w : ℕ, 957 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_958 (ho : 958 % 4 = 2) :
    ∃ x y z w : ℕ, 958 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 0, 27, 15, by norm_num, ⟨43, by norm_num⟩⟩
private theorem exists_959 (ho : 959 % 4 = 2) :
    ∃ x y z w : ℕ, 959 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_960 (ho : 960 % 4 = 2) :
    ∃ x y z w : ℕ, 960 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_961 (ho : 961 % 4 = 2) :
    ∃ x y z w : ℕ, 961 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_962 (ho : 962 % 4 = 2) :
    ∃ x y z w : ℕ, 962 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 4, 24, 19, by norm_num, ⟨7, by norm_num⟩⟩
private theorem exists_963 (ho : 963 % 4 = 2) :
    ∃ x y z w : ℕ, 963 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_964 (ho : 964 % 4 = 2) :
    ∃ x y z w : ℕ, 964 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_965 (ho : 965 % 4 = 2) :
    ∃ x y z w : ℕ, 965 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_966 (ho : 966 % 4 = 2) :
    ∃ x y z w : ℕ, 966 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 2, 29, 11, by norm_num, ⟨57, by norm_num⟩⟩
private theorem exists_967 (ho : 967 % 4 = 2) :
    ∃ x y z w : ℕ, 967 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_968 (ho : 968 % 4 = 2) :
    ∃ x y z w : ℕ, 968 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_969 (ho : 969 % 4 = 2) :
    ∃ x y z w : ℕ, 969 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_970 (ho : 970 % 4 = 2) :
    ∃ x y z w : ℕ, 970 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 20, 20, 13, by norm_num, ⟨43, by norm_num⟩⟩
private theorem exists_971 (ho : 971 % 4 = 2) :
    ∃ x y z w : ℕ, 971 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_972 (ho : 972 % 4 = 2) :
    ∃ x y z w : ℕ, 972 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_973 (ho : 973 % 4 = 2) :
    ∃ x y z w : ℕ, 973 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_974 (ho : 974 % 4 = 2) :
    ∃ x y z w : ℕ, 974 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨4, 3, 25, 18, by norm_num, ⟨24, by norm_num⟩⟩
private theorem exists_975 (ho : 975 % 4 = 2) :
    ∃ x y z w : ℕ, 975 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_976 (ho : 976 % 4 = 2) :
    ∃ x y z w : ℕ, 976 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_977 (ho : 977 % 4 = 2) :
    ∃ x y z w : ℕ, 977 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_978 (ho : 978 % 4 = 2) :
    ∃ x y z w : ℕ, 978 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 7, 28, 12, by norm_num, ⟨54, by norm_num⟩⟩
private theorem exists_979 (ho : 979 % 4 = 2) :
    ∃ x y z w : ℕ, 979 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_980 (ho : 980 % 4 = 2) :
    ∃ x y z w : ℕ, 980 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_981 (ho : 981 % 4 = 2) :
    ∃ x y z w : ℕ, 981 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_982 (ho : 982 % 4 = 2) :
    ∃ x y z w : ℕ, 982 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 27, 12, 10, by norm_num, ⟨46, by norm_num⟩⟩
private theorem exists_983 (ho : 983 % 4 = 2) :
    ∃ x y z w : ℕ, 983 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_984 (ho : 984 % 4 = 2) :
    ∃ x y z w : ℕ, 984 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_985 (ho : 985 % 4 = 2) :
    ∃ x y z w : ℕ, 985 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_986 (ho : 986 % 4 = 2) :
    ∃ x y z w : ℕ, 986 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 1, 27, 16, by norm_num, ⟨40, by norm_num⟩⟩
private theorem exists_987 (ho : 987 % 4 = 2) :
    ∃ x y z w : ℕ, 987 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_988 (ho : 988 % 4 = 2) :
    ∃ x y z w : ℕ, 988 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_989 (ho : 989 % 4 = 2) :
    ∃ x y z w : ℕ, 989 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_990 (ho : 990 % 4 = 2) :
    ∃ x y z w : ℕ, 990 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 21, 23, 4, by norm_num, ⟨62, by norm_num⟩⟩
private theorem exists_991 (ho : 991 % 4 = 2) :
    ∃ x y z w : ℕ, 991 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_992 (ho : 992 % 4 = 2) :
    ∃ x y z w : ℕ, 992 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_993 (ho : 993 % 4 = 2) :
    ∃ x y z w : ℕ, 993 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_994 (ho : 994 % 4 = 2) :
    ∃ x y z w : ℕ, 994 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 25, 13, 14, by norm_num, ⟨34, by norm_num⟩⟩
private theorem exists_995 (ho : 995 % 4 = 2) :
    ∃ x y z w : ℕ, 995 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_996 (ho : 996 % 4 = 2) :
    ∃ x y z w : ℕ, 996 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_997 (ho : 997 % 4 = 2) :
    ∃ x y z w : ℕ, 997 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_998 (ho : 998 % 4 = 2) :
    ∃ x y z w : ℕ, 998 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨7, 7, 24, 18, by norm_num, ⟨22, by norm_num⟩⟩
private theorem exists_999 (ho : 999 % 4 = 2) :
    ∃ x y z w : ℕ, 999 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1000 (ho : 1000 % 4 = 2) :
    ∃ x y z w : ℕ, 1000 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1001 (ho : 1001 % 4 = 2) :
    ∃ x y z w : ℕ, 1001 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1002 (ho : 1002 % 4 = 2) :
    ∃ x y z w : ℕ, 1002 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 26, 10, 15, by norm_num, ⟨27, by norm_num⟩⟩
private theorem exists_1003 (ho : 1003 % 4 = 2) :
    ∃ x y z w : ℕ, 1003 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1004 (ho : 1004 % 4 = 2) :
    ∃ x y z w : ℕ, 1004 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1005 (ho : 1005 % 4 = 2) :
    ∃ x y z w : ℕ, 1005 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1006 (ho : 1006 % 4 = 2) :
    ∃ x y z w : ℕ, 1006 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 27, 9, 14, by norm_num, ⟨32, by norm_num⟩⟩
private theorem exists_1007 (ho : 1007 % 4 = 2) :
    ∃ x y z w : ℕ, 1007 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1008 (ho : 1008 % 4 = 2) :
    ∃ x y z w : ℕ, 1008 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1009 (ho : 1009 % 4 = 2) :
    ∃ x y z w : ℕ, 1009 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1010 (ho : 1010 % 4 = 2) :
    ∃ x y z w : ℕ, 1010 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨6, 27, 7, 14, by norm_num, ⟨30, by norm_num⟩⟩
private theorem exists_1011 (ho : 1011 % 4 = 2) :
    ∃ x y z w : ℕ, 1011 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1012 (ho : 1012 % 4 = 2) :
    ∃ x y z w : ℕ, 1012 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1013 (ho : 1013 % 4 = 2) :
    ∃ x y z w : ℕ, 1013 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1014 (ho : 1014 % 4 = 2) :
    ∃ x y z w : ℕ, 1014 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 26, 13, 13, by norm_num, ⟨39, by norm_num⟩⟩
private theorem exists_1015 (ho : 1015 % 4 = 2) :
    ∃ x y z w : ℕ, 1015 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1016 (ho : 1016 % 4 = 2) :
    ∃ x y z w : ℕ, 1016 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1017 (ho : 1017 % 4 = 2) :
    ∃ x y z w : ℕ, 1017 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1018 (ho : 1018 % 4 = 2) :
    ∃ x y z w : ℕ, 1018 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 22, 22, 7, by norm_num, ⟨59, by norm_num⟩⟩
private theorem exists_1019 (ho : 1019 % 4 = 2) :
    ∃ x y z w : ℕ, 1019 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1020 (ho : 1020 % 4 = 2) :
    ∃ x y z w : ℕ, 1020 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1021 (ho : 1021 % 4 = 2) :
    ∃ x y z w : ℕ, 1021 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1022 (ho : 1022 % 4 = 2) :
    ∃ x y z w : ℕ, 1022 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 27, 17, 2, by norm_num, ⟨60, by norm_num⟩⟩
private theorem exists_1023 (ho : 1023 % 4 = 2) :
    ∃ x y z w : ℕ, 1023 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1024 (ho : 1024 % 4 = 2) :
    ∃ x y z w : ℕ, 1024 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1025 (ho : 1025 % 4 = 2) :
    ∃ x y z w : ℕ, 1025 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1026 (ho : 1026 % 4 = 2) :
    ∃ x y z w : ℕ, 1026 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 6, 30, 9, by norm_num, ⟨63, by norm_num⟩⟩
private theorem exists_1027 (ho : 1027 % 4 = 2) :
    ∃ x y z w : ℕ, 1027 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1028 (ho : 1028 % 4 = 2) :
    ∃ x y z w : ℕ, 1028 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1029 (ho : 1029 % 4 = 2) :
    ∃ x y z w : ℕ, 1029 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1030 (ho : 1030 % 4 = 2) :
    ∃ x y z w : ℕ, 1030 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 7, 28, 14, by norm_num, ⟨50, by norm_num⟩⟩
private theorem exists_1031 (ho : 1031 % 4 = 2) :
    ∃ x y z w : ℕ, 1031 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1032 (ho : 1032 % 4 = 2) :
    ∃ x y z w : ℕ, 1032 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1033 (ho : 1033 % 4 = 2) :
    ∃ x y z w : ℕ, 1033 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1034 (ho : 1034 % 4 = 2) :
    ∃ x y z w : ℕ, 1034 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨9, 4, 24, 19, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_1035 (ho : 1035 % 4 = 2) :
    ∃ x y z w : ℕ, 1035 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1036 (ho : 1036 % 4 = 2) :
    ∃ x y z w : ℕ, 1036 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1037 (ho : 1037 % 4 = 2) :
    ∃ x y z w : ℕ, 1037 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1038 (ho : 1038 % 4 = 2) :
    ∃ x y z w : ℕ, 1038 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨4, 6, 25, 19, by norm_num, ⟨19, by norm_num⟩⟩
private theorem exists_1039 (ho : 1039 % 4 = 2) :
    ∃ x y z w : ℕ, 1039 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1040 (ho : 1040 % 4 = 2) :
    ∃ x y z w : ℕ, 1040 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1041 (ho : 1041 % 4 = 2) :
    ∃ x y z w : ℕ, 1041 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1042 (ho : 1042 % 4 = 2) :
    ∃ x y z w : ℕ, 1042 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 14, 22, 19, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_1043 (ho : 1043 % 4 = 2) :
    ∃ x y z w : ℕ, 1043 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1044 (ho : 1044 % 4 = 2) :
    ∃ x y z w : ℕ, 1044 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1045 (ho : 1045 % 4 = 2) :
    ∃ x y z w : ℕ, 1045 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1046 (ho : 1046 % 4 = 2) :
    ∃ x y z w : ℕ, 1046 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 26, 9, 17, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_1047 (ho : 1047 % 4 = 2) :
    ∃ x y z w : ℕ, 1047 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1048 (ho : 1048 % 4 = 2) :
    ∃ x y z w : ℕ, 1048 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1049 (ho : 1049 % 4 = 2) :
    ∃ x y z w : ℕ, 1049 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1050 (ho : 1050 % 4 = 2) :
    ∃ x y z w : ℕ, 1050 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 5, 25, 20, by norm_num, ⟨0, by norm_num⟩⟩

private theorem block_901_925 (n : ℕ) (hlo : 901 ≤ n) (hhi : n ≤ 925) (h0 : n % 4 = 2) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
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
private theorem block_926_950 (n : ℕ) (hlo : 926 ≤ n) (hhi : n ≤ 950) (h0 : n % 4 = 2) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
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
private theorem block_951_975 (n : ℕ) (hlo : 951 ≤ n) (hhi : n ≤ 975) (h0 : n % 4 = 2) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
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
private theorem block_976_1000 (n : ℕ) (hlo : 976 ≤ n) (hhi : n ≤ 1000) (h0 : n % 4 = 2) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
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
private theorem block_1001_1025 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 1025) (h0 : n % 4 = 2) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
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
private theorem block_1026_1050 (n : ℕ) (hlo : 1026 ≤ n) (hhi : n ≤ 1050) (h0 : n % 4 = 2) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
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

private theorem of_range (n : ℕ) (hlo : 901 ≤ n) (hN : n ≤ 1050) (h0 : n % 4 = 2) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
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

def H1 : Prop := ∀ n : ℕ, 900 < n → n ≤ 1050 → n % 4 = 2 → ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ)

def H2 : Prop := ∀ n : ℕ, 1050 < n → n % 4 = 2 → ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ)

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 901 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a271778_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1050
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a271778_R1_H2_R1_H2_R1_H2_R1
