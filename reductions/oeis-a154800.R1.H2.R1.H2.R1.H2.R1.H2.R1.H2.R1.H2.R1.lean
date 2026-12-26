import OMAReductions.R_oeis_a154800_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a154800.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at k = 1084 (cases in [935, 1084]). -/

namespace OMA.R_oeis_a154800_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_935 (hp : ¬ (5609).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 935 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 930, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_936 (hp : ¬ (5615).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 936 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨6, 930, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_937 (hp : ¬ (5621).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 937 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨7, 930, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_938 (hp : ¬ (5627).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 938 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 937, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_939 (hp : ¬ (5633).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 939 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 937, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_940 (hp : ¬ (5639).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 940 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 5639) hp
private theorem exists_941 (hp : ¬ (5645).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 941 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 940, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_942 (hp : ¬ (5651).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 942 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 5651) hp
private theorem exists_943 (hp : ¬ (5657).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 943 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 5657) hp
private theorem exists_944 (hp : ¬ (5663).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 944 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 943, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_945 (hp : ¬ (5669).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 945 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 5669) hp
private theorem exists_946 (hp : ¬ (5675).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 946 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 943, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_947 (hp : ¬ (5681).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 947 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 942, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_948 (hp : ¬ (5687).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 948 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 947, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_949 (hp : ¬ (5693).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 949 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 5693) hp
private theorem exists_950 (hp : ¬ (5699).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 950 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 948, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_951 (hp : ¬ (5705).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 951 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 950, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_952 (hp : ¬ (5711).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 952 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 5711) hp
private theorem exists_953 (hp : ¬ (5717).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 953 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 5717) hp
private theorem exists_954 (hp : ¬ (5723).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 954 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨6, 948, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_955 (hp : ¬ (5729).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 955 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 950, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_956 (hp : ¬ (5735).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 956 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨6, 950, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_957 (hp : ¬ (5741).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 957 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 5741) hp
private theorem exists_958 (hp : ¬ (5747).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 958 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 957, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_959 (hp : ¬ (5753).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 959 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 958, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_960 (hp : ¬ (5759).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 960 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 958, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_961 (hp : ¬ (5765).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 961 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 958, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_962 (hp : ¬ (5771).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 962 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 957, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_963 (hp : ¬ (5777).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 963 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 958, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_964 (hp : ¬ (5783).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 964 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 5783) hp
private theorem exists_965 (hp : ¬ (5789).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 965 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 963, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_966 (hp : ¬ (5795).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 966 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 965, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_967 (hp : ¬ (5801).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 967 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 5801) hp
private theorem exists_968 (hp : ¬ (5807).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 968 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 5807) hp
private theorem exists_969 (hp : ¬ (5813).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 969 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 5813) hp
private theorem exists_970 (hp : ¬ (5819).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 970 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 965, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_971 (hp : ¬ (5825).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 971 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 970, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_972 (hp : ¬ (5831).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 972 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 971, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_973 (hp : ¬ (5837).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 973 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 971, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_974 (hp : ¬ (5843).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 974 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 5843) hp
private theorem exists_975 (hp : ¬ (5849).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 975 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 5849) hp
private theorem exists_976 (hp : ¬ (5855).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 976 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 975, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_977 (hp : ¬ (5861).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 977 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 5861) hp
private theorem exists_978 (hp : ¬ (5867).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 978 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 5867) hp
private theorem exists_979 (hp : ¬ (5873).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 979 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 978, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_980 (hp : ¬ (5879).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 980 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 5879) hp
private theorem exists_981 (hp : ¬ (5885).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 981 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 980, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_982 (hp : ¬ (5891).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 982 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 980, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_983 (hp : ¬ (5897).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 983 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 5897) hp
private theorem exists_984 (hp : ¬ (5903).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 984 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 5903) hp
private theorem exists_985 (hp : ¬ (5909).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 985 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 980, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_986 (hp : ¬ (5915).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 986 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨6, 980, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_987 (hp : ¬ (5921).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 987 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨7, 980, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_988 (hp : ¬ (5927).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 988 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 5927) hp
private theorem exists_989 (hp : ¬ (5933).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 989 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 987, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_990 (hp : ¬ (5939).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 990 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 5939) hp
private theorem exists_991 (hp : ¬ (5945).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 991 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨11, 980, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_992 (hp : ¬ (5951).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 992 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 987, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_993 (hp : ¬ (5957).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 993 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 992, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_994 (hp : ¬ (5963).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 994 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 992, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_995 (hp : ¬ (5969).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 995 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 992, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_996 (hp : ¬ (5975).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 996 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨16, 980, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_997 (hp : ¬ (5981).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 997 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 5981) hp
private theorem exists_998 (hp : ¬ (5987).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 998 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 5987) hp
private theorem exists_999 (hp : ¬ (5993).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 999 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨7, 992, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000 (hp : ¬ (5999).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1000 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨13, 987, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001 (hp : ¬ (6005).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1001 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨21, 980, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1002 (hp : ¬ (6011).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1002 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 6011) hp
private theorem exists_1003 (hp : ¬ (6017).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1003 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1001, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1004 (hp : ¬ (6023).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1004 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1001, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1005 (hp : ¬ (6029).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1005 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 6029) hp
private theorem exists_1006 (hp : ¬ (6035).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1006 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 1001, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1007 (hp : ¬ (6041).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1007 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1006, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1008 (hp : ¬ (6047).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1008 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 6047) hp
private theorem exists_1009 (hp : ¬ (6053).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1009 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 6053) hp
private theorem exists_1010 (hp : ¬ (6059).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1010 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1007, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1011 (hp : ¬ (6065).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1011 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 1006, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1012 (hp : ¬ (6071).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1012 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1011, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1013 (hp : ¬ (6077).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1013 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1012, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1014 (hp : ¬ (6083).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1014 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1013, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1015 (hp : ¬ (6089).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1015 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 6089) hp
private theorem exists_1016 (hp : ¬ (6095).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1016 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1015, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1017 (hp : ¬ (6101).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1017 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 6101) hp
private theorem exists_1018 (hp : ¬ (6107).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1018 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1015, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1019 (hp : ¬ (6113).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1019 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 6113) hp
private theorem exists_1020 (hp : ¬ (6119).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1020 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 1015, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1021 (hp : ¬ (6125).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1021 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1020, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1022 (hp : ¬ (6131).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1022 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 6131) hp
private theorem exists_1023 (hp : ¬ (6137).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1023 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1022, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1024 (hp : ¬ (6143).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1024 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 6143) hp
private theorem exists_1025 (hp : ¬ (6149).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1025 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1022, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1026 (hp : ¬ (6155).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1026 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1025, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1027 (hp : ¬ (6161).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1027 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1025, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1028 (hp : ¬ (6167).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1028 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1027, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1029 (hp : ¬ (6173).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1029 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 6173) hp
private theorem exists_1030 (hp : ¬ (6179).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1030 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1027, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1031 (hp : ¬ (6185).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1031 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨6, 1025, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1032 (hp : ¬ (6191).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1032 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 1027, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1033 (hp : ¬ (6197).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1033 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 6197) hp
private theorem exists_1034 (hp : ¬ (6203).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1034 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 6203) hp
private theorem exists_1035 (hp : ¬ (6209).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1035 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1033, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1036 (hp : ¬ (6215).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1036 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1035, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1037 (hp : ¬ (6221).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1037 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 6221) hp
private theorem exists_1038 (hp : ¬ (6227).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1038 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1036, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1039 (hp : ¬ (6233).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1039 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1038, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1040 (hp : ¬ (6239).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1040 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1038, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1041 (hp : ¬ (6245).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1041 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1038, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1042 (hp : ¬ (6251).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1042 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1041, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1043 (hp : ¬ (6257).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1043 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 6257) hp
private theorem exists_1044 (hp : ¬ (6263).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1044 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 6263) hp
private theorem exists_1045 (hp : ¬ (6269).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1045 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 6269) hp
private theorem exists_1046 (hp : ¬ (6275).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1046 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1045, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1047 (hp : ¬ (6281).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1047 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1046, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1048 (hp : ¬ (6287).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1048 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 6287) hp
private theorem exists_1049 (hp : ¬ (6293).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1049 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1046, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1050 (hp : ¬ (6299).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1050 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 6299) hp
private theorem exists_1051 (hp : ¬ (6305).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1051 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1050, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1052 (hp : ¬ (6311).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1052 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 6311) hp
private theorem exists_1053 (hp : ¬ (6317).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1053 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 6317) hp
private theorem exists_1054 (hp : ¬ (6323).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1054 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 6323) hp
private theorem exists_1055 (hp : ¬ (6329).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1055 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 6329) hp
private theorem exists_1056 (hp : ¬ (6335).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1056 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨6, 1050, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1057 (hp : ¬ (6341).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1057 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1056, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1058 (hp : ¬ (6347).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1058 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1057, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1059 (hp : ¬ (6353).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1059 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 6353) hp
private theorem exists_1060 (hp : ¬ (6359).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1060 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 6359) hp
private theorem exists_1061 (hp : ¬ (6365).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1061 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1060, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1062 (hp : ¬ (6371).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1062 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1061, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1063 (hp : ¬ (6377).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1063 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1062, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1064 (hp : ¬ (6383).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1064 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1063, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1065 (hp : ¬ (6389).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1065 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 6389) hp
private theorem exists_1066 (hp : ¬ (6395).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1066 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1063, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1067 (hp : ¬ (6401).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1067 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1066, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1068 (hp : ¬ (6407).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1068 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1066, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1069 (hp : ¬ (6413).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1069 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1066, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1070 (hp : ¬ (6419).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1070 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨7, 1063, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1071 (hp : ¬ (6425).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1071 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1070, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1072 (hp : ¬ (6431).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1072 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1071, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1073 (hp : ¬ (6437).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1073 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1071, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1074 (hp : ¬ (6443).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1074 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1071, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1075 (hp : ¬ (6449).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1075 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 6449) hp
private theorem exists_1076 (hp : ¬ (6455).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1076 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1075, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1077 (hp : ¬ (6461).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1077 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1075, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1078 (hp : ¬ (6467).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1078 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1075, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1079 (hp : ¬ (6473).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1079 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 6473) hp
private theorem exists_1080 (hp : ¬ (6479).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1080 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1078, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1081 (hp : ¬ (6485).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1081 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1080, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1082 (hp : ¬ (6491).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1082 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 6491) hp
private theorem exists_1083 (hp : ¬ (6497).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1083 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1080, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1084 (hp : ¬ (6503).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1084 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨6, 1078, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_935_959 (k : ℕ) (hlo : 935 ≤ k) (hhi : k ≤ 959) (h0 : ¬ (6 * k - 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime := by
  interval_cases k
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
  · exact exists_951 h0
  · exact exists_952 h0
  · exact exists_953 h0
  · exact exists_954 h0
  · exact exists_955 h0
  · exact exists_956 h0
  · exact exists_957 h0
  · exact exists_958 h0
  · exact exists_959 h0
private theorem block_960_984 (k : ℕ) (hlo : 960 ≤ k) (hhi : k ≤ 984) (h0 : ¬ (6 * k - 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime := by
  interval_cases k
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
  · exact exists_976 h0
  · exact exists_977 h0
  · exact exists_978 h0
  · exact exists_979 h0
  · exact exists_980 h0
  · exact exists_981 h0
  · exact exists_982 h0
  · exact exists_983 h0
  · exact exists_984 h0
private theorem block_985_1009 (k : ℕ) (hlo : 985 ≤ k) (hhi : k ≤ 1009) (h0 : ¬ (6 * k - 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime := by
  interval_cases k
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
  · exact exists_1001 h0
  · exact exists_1002 h0
  · exact exists_1003 h0
  · exact exists_1004 h0
  · exact exists_1005 h0
  · exact exists_1006 h0
  · exact exists_1007 h0
  · exact exists_1008 h0
  · exact exists_1009 h0
private theorem block_1010_1034 (k : ℕ) (hlo : 1010 ≤ k) (hhi : k ≤ 1034) (h0 : ¬ (6 * k - 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime := by
  interval_cases k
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
  · exact exists_1026 h0
  · exact exists_1027 h0
  · exact exists_1028 h0
  · exact exists_1029 h0
  · exact exists_1030 h0
  · exact exists_1031 h0
  · exact exists_1032 h0
  · exact exists_1033 h0
  · exact exists_1034 h0
private theorem block_1035_1059 (k : ℕ) (hlo : 1035 ≤ k) (hhi : k ≤ 1059) (h0 : ¬ (6 * k - 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime := by
  interval_cases k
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
  · exact exists_1051 h0
  · exact exists_1052 h0
  · exact exists_1053 h0
  · exact exists_1054 h0
  · exact exists_1055 h0
  · exact exists_1056 h0
  · exact exists_1057 h0
  · exact exists_1058 h0
  · exact exists_1059 h0
private theorem block_1060_1084 (k : ℕ) (hlo : 1060 ≤ k) (hhi : k ≤ 1084) (h0 : ¬ (6 * k - 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime := by
  interval_cases k
  · exact exists_1060 h0
  · exact exists_1061 h0
  · exact exists_1062 h0
  · exact exists_1063 h0
  · exact exists_1064 h0
  · exact exists_1065 h0
  · exact exists_1066 h0
  · exact exists_1067 h0
  · exact exists_1068 h0
  · exact exists_1069 h0
  · exact exists_1070 h0
  · exact exists_1071 h0
  · exact exists_1072 h0
  · exact exists_1073 h0
  · exact exists_1074 h0
  · exact exists_1075 h0
  · exact exists_1076 h0
  · exact exists_1077 h0
  · exact exists_1078 h0
  · exact exists_1079 h0
  · exact exists_1080 h0
  · exact exists_1081 h0
  · exact exists_1082 h0
  · exact exists_1083 h0
  · exact exists_1084 h0

private theorem of_range (k : ℕ) (hlo : 935 ≤ k) (hN : k ≤ 1084) (h0 : ¬ (6 * k - 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime := by
  rcases Nat.lt_or_ge k 960 with h960 | h960
  · exact block_935_959 k hlo (Nat.lt_succ_iff.mp h960) h0
  rcases Nat.lt_or_ge k 985 with h985 | h985
  · exact block_960_984 k h960 (Nat.lt_succ_iff.mp h985) h0
  rcases Nat.lt_or_ge k 1010 with h1010 | h1010
  · exact block_985_1009 k h985 (Nat.lt_succ_iff.mp h1010) h0
  rcases Nat.lt_or_ge k 1035 with h1035 | h1035
  · exact block_1010_1034 k h1010 (Nat.lt_succ_iff.mp h1035) h0
  rcases Nat.lt_or_ge k 1060 with h1060 | h1060
  · exact block_1035_1059 k h1035 (Nat.lt_succ_iff.mp h1060) h0
  exact block_1060_1084 k h1060 hN h0

def H1 : Prop := ∀ k : ℕ, 934 < k → k ≤ 1084 → ¬ (6 * k - 1).Prime → ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime

def H2 : Prop := ∀ k : ℕ, 1084 < k → ¬ (6 * k - 1).Prime → ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime

theorem H1_holds : H1 := by
  intro k hlo hhi h0
  have hl : 935 ≤ k := by omega
  exact of_range k hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a154800_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo a0
  by_cases hle : k ≤ 1084
  · exact h1 k hlo hle a0
  · exact h2 k (by omega) a0

end OMA.R_oeis_a154800_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
