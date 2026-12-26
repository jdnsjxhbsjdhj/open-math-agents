import OMAReductions.R_oeis_a256119_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a256119.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1070 (cases in [921, 1070]). -/

namespace OMA.R_oeis_a256119_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_921 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (921 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨311, Or.inr ⟨by norm_num, by decide⟩, -20, by norm_num⟩
private theorem exists_922 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (922 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨577, Or.inr ⟨by norm_num, by decide⟩, -15, by norm_num⟩
private theorem exists_923 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (923 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨47, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_924 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (924 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨373, Or.inr ⟨by norm_num, by decide⟩, -19, by norm_num⟩
private theorem exists_925 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (925 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨73, Or.inr ⟨by norm_num, by decide⟩, 24, by norm_num⟩
private theorem exists_926 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (926 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨431, Or.inr ⟨by norm_num, by decide⟩, -18, by norm_num⟩
private theorem exists_927 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (927 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨317, Or.inr ⟨by norm_num, by decide⟩, -20, by norm_num⟩
private theorem exists_928 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (928 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨191, Or.inr ⟨by norm_num, by decide⟩, -22, by norm_num⟩
private theorem exists_929 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (929 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨53, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_930 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (930 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨193, Or.inr ⟨by norm_num, by decide⟩, -22, by norm_num⟩
private theorem exists_931 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (931 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨709, Or.inr ⟨by norm_num, by decide⟩, -12, by norm_num⟩
private theorem exists_932 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (932 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨127, Or.inr ⟨by norm_num, by decide⟩, -23, by norm_num⟩
private theorem exists_933 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (933 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨491, Or.inr ⟨by norm_num, by decide⟩, -17, by norm_num⟩
private theorem exists_934 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (934 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨197, Or.inr ⟨by norm_num, by decide⟩, -22, by norm_num⟩
private theorem exists_935 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (935 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨59, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_936 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (936 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨131, Or.inr ⟨by norm_num, by decide⟩, -23, by norm_num⟩
private theorem exists_937 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (937 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨61, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_938 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (938 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨443, Or.inr ⟨by norm_num, by decide⟩, -18, by norm_num⟩
private theorem exists_939 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (939 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨547, Or.inr ⟨by norm_num, by decide⟩, -16, by norm_num⟩
private theorem exists_940 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (940 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨389, Or.inr ⟨by norm_num, by decide⟩, -19, by norm_num⟩
private theorem exists_941 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (941 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨269, Or.inr ⟨by norm_num, by decide⟩, -21, by norm_num⟩
private theorem exists_942 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (942 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨137, Or.inr ⟨by norm_num, by decide⟩, -23, by norm_num⟩
private theorem exists_943 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (943 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨67, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_944 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (944 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨139, Or.inr ⟨by norm_num, by decide⟩, -23, by norm_num⟩
private theorem exists_945 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (945 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨503, Or.inr ⟨by norm_num, by decide⟩, -17, by norm_num⟩
private theorem exists_946 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (946 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨601, Or.inr ⟨by norm_num, by decide⟩, -15, by norm_num⟩
private theorem exists_947 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (947 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨71, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_948 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (948 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨211, Or.inr ⟨by norm_num, by decide⟩, -22, by norm_num⟩
private theorem exists_949 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (949 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨73, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_950 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (950 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨0, Or.inl rfl, -25, by norm_num⟩
private theorem exists_951 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (951 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨509, Or.inr ⟨by norm_num, by decide⟩, -17, by norm_num⟩
private theorem exists_952 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (952 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨401, Or.inr ⟨by norm_num, by decide⟩, -19, by norm_num⟩
private theorem exists_953 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (953 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨3, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_954 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (954 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨149, Or.inr ⟨by norm_num, by decide⟩, -23, by norm_num⟩
private theorem exists_955 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (955 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨5, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_956 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (956 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨151, Or.inr ⟨by norm_num, by decide⟩, -23, by norm_num⟩
private theorem exists_957 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (957 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨7, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_958 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (958 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨463, Or.inr ⟨by norm_num, by decide⟩, -18, by norm_num⟩
private theorem exists_959 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (959 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨83, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_960 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (960 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨223, Or.inr ⟨by norm_num, by decide⟩, -22, by norm_num⟩
private theorem exists_961 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (961 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨11, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_962 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (962 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨157, Or.inr ⟨by norm_num, by decide⟩, -23, by norm_num⟩
private theorem exists_963 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (963 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨13, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_964 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (964 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨227, Or.inr ⟨by norm_num, by decide⟩, -22, by norm_num⟩
private theorem exists_965 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (965 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨89, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_966 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (966 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨229, Or.inr ⟨by norm_num, by decide⟩, -22, by norm_num⟩
private theorem exists_967 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (967 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨17, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_968 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (968 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨163, Or.inr ⟨by norm_num, by decide⟩, -23, by norm_num⟩
private theorem exists_969 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (969 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨19, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_970 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (970 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨233, Or.inr ⟨by norm_num, by decide⟩, -22, by norm_num⟩
private theorem exists_971 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (971 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨971, Or.inr ⟨by norm_num, by decide⟩, 0, by norm_num⟩
private theorem exists_972 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (972 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨167, Or.inr ⟨by norm_num, by decide⟩, -23, by norm_num⟩
private theorem exists_973 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (973 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨23, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_974 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (974 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨479, Or.inr ⟨by norm_num, by decide⟩, -18, by norm_num⟩
private theorem exists_975 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (975 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨953, Or.inr ⟨by norm_num, by decide⟩, 4, by norm_num⟩
private theorem exists_976 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (976 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨239, Or.inr ⟨by norm_num, by decide⟩, -22, by norm_num⟩
private theorem exists_977 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (977 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨101, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_978 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (978 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨173, Or.inr ⟨by norm_num, by decide⟩, -23, by norm_num⟩
private theorem exists_979 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (979 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨29, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_980 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (980 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨929, Or.inr ⟨by norm_num, by decide⟩, 6, by norm_num⟩
private theorem exists_981 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (981 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨31, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_982 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (982 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨431, Or.inr ⟨by norm_num, by decide⟩, -19, by norm_num⟩
private theorem exists_983 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (983 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨107, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_984 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (984 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨179, Or.inr ⟨by norm_num, by decide⟩, -23, by norm_num⟩
private theorem exists_985 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (985 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨109, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_986 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (986 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨181, Or.inr ⟨by norm_num, by decide⟩, -23, by norm_num⟩
private theorem exists_987 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (987 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨37, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_988 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (988 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨251, Or.inr ⟨by norm_num, by decide⟩, -22, by norm_num⟩
private theorem exists_989 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (989 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨113, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_990 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (990 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨439, Or.inr ⟨by norm_num, by decide⟩, -19, by norm_num⟩
private theorem exists_991 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (991 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨41, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_992 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (992 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨647, Or.inr ⟨by norm_num, by decide⟩, -15, by norm_num⟩
private theorem exists_993 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (993 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨43, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_994 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (994 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨257, Or.inr ⟨by norm_num, by decide⟩, -22, by norm_num⟩
private theorem exists_995 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (995 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨773, Or.inr ⟨by norm_num, by decide⟩, -12, by norm_num⟩
private theorem exists_996 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (996 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨191, Or.inr ⟨by norm_num, by decide⟩, -23, by norm_num⟩
private theorem exists_997 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (997 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨47, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_998 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (998 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨193, Or.inr ⟨by norm_num, by decide⟩, -23, by norm_num⟩
private theorem exists_999 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (999 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨389, Or.inr ⟨by norm_num, by decide⟩, -20, by norm_num⟩
private theorem exists_1000 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1000 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨263, Or.inr ⟨by norm_num, by decide⟩, -22, by norm_num⟩
private theorem exists_1001 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1001 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨149, Or.inr ⟨by norm_num, by decide⟩, 24, by norm_num⟩
private theorem exists_1002 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1002 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨197, Or.inr ⟨by norm_num, by decide⟩, -23, by norm_num⟩
private theorem exists_1003 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1003 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨53, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_1004 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1004 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨199, Or.inr ⟨by norm_num, by decide⟩, -23, by norm_num⟩
private theorem exists_1005 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1005 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨563, Or.inr ⟨by norm_num, by decide⟩, -17, by norm_num⟩
private theorem exists_1006 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1006 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨269, Or.inr ⟨by norm_num, by decide⟩, -22, by norm_num⟩
private theorem exists_1007 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1007 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨131, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_1008 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1008 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨271, Or.inr ⟨by norm_num, by decide⟩, -22, by norm_num⟩
private theorem exists_1009 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1009 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨59, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_1010 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1010 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨709, Or.inr ⟨by norm_num, by decide⟩, -14, by norm_num⟩
private theorem exists_1011 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1011 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨61, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_1012 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1012 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨461, Or.inr ⟨by norm_num, by decide⟩, -19, by norm_num⟩
private theorem exists_1013 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1013 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨137, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_1014 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1014 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨277, Or.inr ⟨by norm_num, by decide⟩, -22, by norm_num⟩
private theorem exists_1015 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1015 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨139, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_1016 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1016 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨211, Or.inr ⟨by norm_num, by decide⟩, -23, by norm_num⟩
private theorem exists_1017 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1017 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨67, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_1018 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1018 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨281, Or.inr ⟨by norm_num, by decide⟩, -22, by norm_num⟩
private theorem exists_1019 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1019 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨347, Or.inr ⟨by norm_num, by decide⟩, -21, by norm_num⟩
private theorem exists_1020 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1020 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨283, Or.inr ⟨by norm_num, by decide⟩, -22, by norm_num⟩
private theorem exists_1021 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1021 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨71, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_1022 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1022 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨677, Or.inr ⟨by norm_num, by decide⟩, -15, by norm_num⟩
private theorem exists_1023 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1023 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨73, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_1024 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1024 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨947, Or.inr ⟨by norm_num, by decide⟩, -7, by norm_num⟩
private theorem exists_1025 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1025 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨149, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_1026 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1026 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨839, Or.inr ⟨by norm_num, by decide⟩, -11, by norm_num⟩
private theorem exists_1027 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1027 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨0, Or.inl rfl, -26, by norm_num⟩
private theorem exists_1028 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1028 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨223, Or.inr ⟨by norm_num, by decide⟩, -23, by norm_num⟩
private theorem exists_1029 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1029 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨79, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_1030 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1030 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨3, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1031 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1031 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨359, Or.inr ⟨by norm_num, by decide⟩, -21, by norm_num⟩
private theorem exists_1032 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1032 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨5, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1033 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1033 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨83, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_1034 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1034 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨7, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1035 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1035 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨593, Or.inr ⟨by norm_num, by decide⟩, -17, by norm_num⟩
private theorem exists_1036 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1036 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨541, Or.inr ⟨by norm_num, by decide⟩, -18, by norm_num⟩
private theorem exists_1037 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1037 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨911, Or.inr ⟨by norm_num, by decide⟩, -9, by norm_num⟩
private theorem exists_1038 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1038 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨11, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1039 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1039 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨89, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_1040 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1040 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨13, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1041 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1041 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨431, Or.inr ⟨by norm_num, by decide⟩, -20, by norm_num⟩
private theorem exists_1042 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1042 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨491, Or.inr ⟨by norm_num, by decide⟩, -19, by norm_num⟩
private theorem exists_1043 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1043 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨167, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_1044 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1044 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨17, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1045 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1045 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨373, Or.inr ⟨by norm_num, by decide⟩, -21, by norm_num⟩
private theorem exists_1046 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1046 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨19, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1047 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1047 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨97, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_1048 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1048 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨311, Or.inr ⟨by norm_num, by decide⟩, -22, by norm_num⟩
private theorem exists_1049 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1049 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨173, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_1050 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1050 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨23, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1051 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1051 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨101, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_1052 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1052 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨557, Or.inr ⟨by norm_num, by decide⟩, -18, by norm_num⟩
private theorem exists_1053 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1053 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨103, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_1054 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1054 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨317, Or.inr ⟨by norm_num, by decide⟩, -22, by norm_num⟩
private theorem exists_1055 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1055 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨179, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_1056 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1056 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨29, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1057 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1057 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨107, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_1058 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1058 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨31, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1059 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1059 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨109, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_1060 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1060 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨509, Or.inr ⟨by norm_num, by decide⟩, -19, by norm_num⟩
private theorem exists_1061 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1061 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨389, Or.inr ⟨by norm_num, by decide⟩, -21, by norm_num⟩
private theorem exists_1062 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1062 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨257, Or.inr ⟨by norm_num, by decide⟩, -23, by norm_num⟩
private theorem exists_1063 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1063 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨113, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_1064 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1064 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨37, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1065 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1065 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨673, Or.inr ⟨by norm_num, by decide⟩, -16, by norm_num⟩
private theorem exists_1066 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1066 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨571, Or.inr ⟨by norm_num, by decide⟩, -18, by norm_num⟩
private theorem exists_1067 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1067 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨191, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_1068 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1068 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨41, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1069 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1069 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨193, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_1070 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1070 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨43, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩

private theorem block_921_945 (n : ℕ) (hlo : 921 ≤ n) (hhi : n ≤ 945) :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1) := by
  interval_cases n
  · exact exists_921
  · exact exists_922
  · exact exists_923
  · exact exists_924
  · exact exists_925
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
private theorem block_946_970 (n : ℕ) (hlo : 946 ≤ n) (hhi : n ≤ 970) :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1) := by
  interval_cases n
  · exact exists_946
  · exact exists_947
  · exact exists_948
  · exact exists_949
  · exact exists_950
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
private theorem block_971_995 (n : ℕ) (hlo : 971 ≤ n) (hhi : n ≤ 995) :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1) := by
  interval_cases n
  · exact exists_971
  · exact exists_972
  · exact exists_973
  · exact exists_974
  · exact exists_975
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
private theorem block_996_1020 (n : ℕ) (hlo : 996 ≤ n) (hhi : n ≤ 1020) :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1) := by
  interval_cases n
  · exact exists_996
  · exact exists_997
  · exact exists_998
  · exact exists_999
  · exact exists_1000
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
private theorem block_1021_1045 (n : ℕ) (hlo : 1021 ≤ n) (hhi : n ≤ 1045) :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1) := by
  interval_cases n
  · exact exists_1021
  · exact exists_1022
  · exact exists_1023
  · exact exists_1024
  · exact exists_1025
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
private theorem block_1046_1070 (n : ℕ) (hlo : 1046 ≤ n) (hhi : n ≤ 1070) :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1) := by
  interval_cases n
  · exact exists_1046
  · exact exists_1047
  · exact exists_1048
  · exact exists_1049
  · exact exists_1050
  · exact exists_1051
  · exact exists_1052
  · exact exists_1053
  · exact exists_1054
  · exact exists_1055
  · exact exists_1056
  · exact exists_1057
  · exact exists_1058
  · exact exists_1059
  · exact exists_1060
  · exact exists_1061
  · exact exists_1062
  · exact exists_1063
  · exact exists_1064
  · exact exists_1065
  · exact exists_1066
  · exact exists_1067
  · exact exists_1068
  · exact exists_1069
  · exact exists_1070

private theorem of_range (n : ℕ) (hlo : 921 ≤ n) (hN : n ≤ 1070) :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1) := by
  rcases Nat.lt_or_ge n 946 with h946 | h946
  · exact block_921_945 n hlo (Nat.lt_succ_iff.mp h946)
  rcases Nat.lt_or_ge n 971 with h971 | h971
  · exact block_946_970 n h946 (Nat.lt_succ_iff.mp h971)
  rcases Nat.lt_or_ge n 996 with h996 | h996
  · exact block_971_995 n h971 (Nat.lt_succ_iff.mp h996)
  rcases Nat.lt_or_ge n 1021 with h1021 | h1021
  · exact block_996_1020 n h996 (Nat.lt_succ_iff.mp h1021)
  rcases Nat.lt_or_ge n 1046 with h1046 | h1046
  · exact block_1021_1045 n h1021 (Nat.lt_succ_iff.mp h1046)
  exact block_1046_1070 n h1046 hN

def H1 : Prop := ∀ n : ℕ, 920 < n → n ≤ 1070 → ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1)

def H2 : Prop := ∀ n : ℕ, 1070 < n → ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1)

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 921 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a256119_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1070
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a256119_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
