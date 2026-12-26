import OMAReductions.R_OeisA110835_conjecture_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of OeisA110835.conjecture.R2.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1 at x = 1100 (cases in [951, 1100]). -/

namespace OMA.R_OeisA110835_conjecture_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_951 : ∃ p : ℕ, p.Prime ∧ 951 < p ∧ p ≤ 951 + (951).sqrt + 3 + 3 * (2 * (951).sqrt + 3).sqrt := by
  refine ⟨953, by norm_num, by norm_num, ?_⟩
  have hs1 : 30 ≤ (951).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (951).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (951)])
  omega
private theorem exists_952 : ∃ p : ℕ, p.Prime ∧ 952 < p ∧ p ≤ 952 + (952).sqrt + 3 + 3 * (2 * (952).sqrt + 3).sqrt := by
  refine ⟨953, by norm_num, by norm_num, ?_⟩
  have hs1 : 30 ≤ (952).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (952).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (952)])
  omega
private theorem exists_953 : ∃ p : ℕ, p.Prime ∧ 953 < p ∧ p ≤ 953 + (953).sqrt + 3 + 3 * (2 * (953).sqrt + 3).sqrt := by
  refine ⟨967, by norm_num, by norm_num, ?_⟩
  have hs1 : 30 ≤ (953).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (953).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (953)])
  omega
private theorem exists_954 : ∃ p : ℕ, p.Prime ∧ 954 < p ∧ p ≤ 954 + (954).sqrt + 3 + 3 * (2 * (954).sqrt + 3).sqrt := by
  refine ⟨967, by norm_num, by norm_num, ?_⟩
  have hs1 : 30 ≤ (954).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (954).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (954)])
  omega
private theorem exists_955 : ∃ p : ℕ, p.Prime ∧ 955 < p ∧ p ≤ 955 + (955).sqrt + 3 + 3 * (2 * (955).sqrt + 3).sqrt := by
  refine ⟨967, by norm_num, by norm_num, ?_⟩
  have hs1 : 30 ≤ (955).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (955).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (955)])
  omega
private theorem exists_956 : ∃ p : ℕ, p.Prime ∧ 956 < p ∧ p ≤ 956 + (956).sqrt + 3 + 3 * (2 * (956).sqrt + 3).sqrt := by
  refine ⟨967, by norm_num, by norm_num, ?_⟩
  have hs1 : 30 ≤ (956).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (956).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (956)])
  omega
private theorem exists_957 : ∃ p : ℕ, p.Prime ∧ 957 < p ∧ p ≤ 957 + (957).sqrt + 3 + 3 * (2 * (957).sqrt + 3).sqrt := by
  refine ⟨967, by norm_num, by norm_num, ?_⟩
  have hs1 : 30 ≤ (957).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (957).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (957)])
  omega
private theorem exists_958 : ∃ p : ℕ, p.Prime ∧ 958 < p ∧ p ≤ 958 + (958).sqrt + 3 + 3 * (2 * (958).sqrt + 3).sqrt := by
  refine ⟨967, by norm_num, by norm_num, ?_⟩
  have hs1 : 30 ≤ (958).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (958).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (958)])
  omega
private theorem exists_959 : ∃ p : ℕ, p.Prime ∧ 959 < p ∧ p ≤ 959 + (959).sqrt + 3 + 3 * (2 * (959).sqrt + 3).sqrt := by
  refine ⟨967, by norm_num, by norm_num, ?_⟩
  have hs1 : 30 ≤ (959).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (959).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (959)])
  omega
private theorem exists_960 : ∃ p : ℕ, p.Prime ∧ 960 < p ∧ p ≤ 960 + (960).sqrt + 3 + 3 * (2 * (960).sqrt + 3).sqrt := by
  refine ⟨967, by norm_num, by norm_num, ?_⟩
  have hs1 : 30 ≤ (960).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (960).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (960)])
  omega
private theorem exists_961 : ∃ p : ℕ, p.Prime ∧ 961 < p ∧ p ≤ 961 + (961).sqrt + 3 + 3 * (2 * (961).sqrt + 3).sqrt := by
  refine ⟨967, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (961).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (961).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (961)])
  omega
private theorem exists_962 : ∃ p : ℕ, p.Prime ∧ 962 < p ∧ p ≤ 962 + (962).sqrt + 3 + 3 * (2 * (962).sqrt + 3).sqrt := by
  refine ⟨967, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (962).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (962).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (962)])
  omega
private theorem exists_963 : ∃ p : ℕ, p.Prime ∧ 963 < p ∧ p ≤ 963 + (963).sqrt + 3 + 3 * (2 * (963).sqrt + 3).sqrt := by
  refine ⟨967, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (963).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (963).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (963)])
  omega
private theorem exists_964 : ∃ p : ℕ, p.Prime ∧ 964 < p ∧ p ≤ 964 + (964).sqrt + 3 + 3 * (2 * (964).sqrt + 3).sqrt := by
  refine ⟨967, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (964).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (964).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (964)])
  omega
private theorem exists_965 : ∃ p : ℕ, p.Prime ∧ 965 < p ∧ p ≤ 965 + (965).sqrt + 3 + 3 * (2 * (965).sqrt + 3).sqrt := by
  refine ⟨967, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (965).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (965).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (965)])
  omega
private theorem exists_966 : ∃ p : ℕ, p.Prime ∧ 966 < p ∧ p ≤ 966 + (966).sqrt + 3 + 3 * (2 * (966).sqrt + 3).sqrt := by
  refine ⟨967, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (966).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (966).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (966)])
  omega
private theorem exists_967 : ∃ p : ℕ, p.Prime ∧ 967 < p ∧ p ≤ 967 + (967).sqrt + 3 + 3 * (2 * (967).sqrt + 3).sqrt := by
  refine ⟨971, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (967).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (967).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (967)])
  omega
private theorem exists_968 : ∃ p : ℕ, p.Prime ∧ 968 < p ∧ p ≤ 968 + (968).sqrt + 3 + 3 * (2 * (968).sqrt + 3).sqrt := by
  refine ⟨971, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (968).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (968).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (968)])
  omega
private theorem exists_969 : ∃ p : ℕ, p.Prime ∧ 969 < p ∧ p ≤ 969 + (969).sqrt + 3 + 3 * (2 * (969).sqrt + 3).sqrt := by
  refine ⟨971, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (969).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (969).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (969)])
  omega
private theorem exists_970 : ∃ p : ℕ, p.Prime ∧ 970 < p ∧ p ≤ 970 + (970).sqrt + 3 + 3 * (2 * (970).sqrt + 3).sqrt := by
  refine ⟨971, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (970).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (970).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (970)])
  omega
private theorem exists_971 : ∃ p : ℕ, p.Prime ∧ 971 < p ∧ p ≤ 971 + (971).sqrt + 3 + 3 * (2 * (971).sqrt + 3).sqrt := by
  refine ⟨977, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (971).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (971).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (971)])
  omega
private theorem exists_972 : ∃ p : ℕ, p.Prime ∧ 972 < p ∧ p ≤ 972 + (972).sqrt + 3 + 3 * (2 * (972).sqrt + 3).sqrt := by
  refine ⟨977, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (972).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (972).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (972)])
  omega
private theorem exists_973 : ∃ p : ℕ, p.Prime ∧ 973 < p ∧ p ≤ 973 + (973).sqrt + 3 + 3 * (2 * (973).sqrt + 3).sqrt := by
  refine ⟨977, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (973).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (973).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (973)])
  omega
private theorem exists_974 : ∃ p : ℕ, p.Prime ∧ 974 < p ∧ p ≤ 974 + (974).sqrt + 3 + 3 * (2 * (974).sqrt + 3).sqrt := by
  refine ⟨977, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (974).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (974).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (974)])
  omega
private theorem exists_975 : ∃ p : ℕ, p.Prime ∧ 975 < p ∧ p ≤ 975 + (975).sqrt + 3 + 3 * (2 * (975).sqrt + 3).sqrt := by
  refine ⟨977, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (975).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (975).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (975)])
  omega
private theorem exists_976 : ∃ p : ℕ, p.Prime ∧ 976 < p ∧ p ≤ 976 + (976).sqrt + 3 + 3 * (2 * (976).sqrt + 3).sqrt := by
  refine ⟨977, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (976).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (976).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (976)])
  omega
private theorem exists_977 : ∃ p : ℕ, p.Prime ∧ 977 < p ∧ p ≤ 977 + (977).sqrt + 3 + 3 * (2 * (977).sqrt + 3).sqrt := by
  refine ⟨983, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (977).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (977).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (977)])
  omega
private theorem exists_978 : ∃ p : ℕ, p.Prime ∧ 978 < p ∧ p ≤ 978 + (978).sqrt + 3 + 3 * (2 * (978).sqrt + 3).sqrt := by
  refine ⟨983, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (978).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (978).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (978)])
  omega
private theorem exists_979 : ∃ p : ℕ, p.Prime ∧ 979 < p ∧ p ≤ 979 + (979).sqrt + 3 + 3 * (2 * (979).sqrt + 3).sqrt := by
  refine ⟨983, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (979).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (979).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (979)])
  omega
private theorem exists_980 : ∃ p : ℕ, p.Prime ∧ 980 < p ∧ p ≤ 980 + (980).sqrt + 3 + 3 * (2 * (980).sqrt + 3).sqrt := by
  refine ⟨983, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (980).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (980).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (980)])
  omega
private theorem exists_981 : ∃ p : ℕ, p.Prime ∧ 981 < p ∧ p ≤ 981 + (981).sqrt + 3 + 3 * (2 * (981).sqrt + 3).sqrt := by
  refine ⟨983, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (981).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (981).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (981)])
  omega
private theorem exists_982 : ∃ p : ℕ, p.Prime ∧ 982 < p ∧ p ≤ 982 + (982).sqrt + 3 + 3 * (2 * (982).sqrt + 3).sqrt := by
  refine ⟨983, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (982).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (982).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (982)])
  omega
private theorem exists_983 : ∃ p : ℕ, p.Prime ∧ 983 < p ∧ p ≤ 983 + (983).sqrt + 3 + 3 * (2 * (983).sqrt + 3).sqrt := by
  refine ⟨991, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (983).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (983).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (983)])
  omega
private theorem exists_984 : ∃ p : ℕ, p.Prime ∧ 984 < p ∧ p ≤ 984 + (984).sqrt + 3 + 3 * (2 * (984).sqrt + 3).sqrt := by
  refine ⟨991, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (984).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (984).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (984)])
  omega
private theorem exists_985 : ∃ p : ℕ, p.Prime ∧ 985 < p ∧ p ≤ 985 + (985).sqrt + 3 + 3 * (2 * (985).sqrt + 3).sqrt := by
  refine ⟨991, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (985).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (985).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (985)])
  omega
private theorem exists_986 : ∃ p : ℕ, p.Prime ∧ 986 < p ∧ p ≤ 986 + (986).sqrt + 3 + 3 * (2 * (986).sqrt + 3).sqrt := by
  refine ⟨991, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (986).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (986).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (986)])
  omega
private theorem exists_987 : ∃ p : ℕ, p.Prime ∧ 987 < p ∧ p ≤ 987 + (987).sqrt + 3 + 3 * (2 * (987).sqrt + 3).sqrt := by
  refine ⟨991, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (987).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (987).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (987)])
  omega
private theorem exists_988 : ∃ p : ℕ, p.Prime ∧ 988 < p ∧ p ≤ 988 + (988).sqrt + 3 + 3 * (2 * (988).sqrt + 3).sqrt := by
  refine ⟨991, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (988).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (988).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (988)])
  omega
private theorem exists_989 : ∃ p : ℕ, p.Prime ∧ 989 < p ∧ p ≤ 989 + (989).sqrt + 3 + 3 * (2 * (989).sqrt + 3).sqrt := by
  refine ⟨991, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (989).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (989).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (989)])
  omega
private theorem exists_990 : ∃ p : ℕ, p.Prime ∧ 990 < p ∧ p ≤ 990 + (990).sqrt + 3 + 3 * (2 * (990).sqrt + 3).sqrt := by
  refine ⟨991, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (990).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (990).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (990)])
  omega
private theorem exists_991 : ∃ p : ℕ, p.Prime ∧ 991 < p ∧ p ≤ 991 + (991).sqrt + 3 + 3 * (2 * (991).sqrt + 3).sqrt := by
  refine ⟨997, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (991).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (991).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (991)])
  omega
private theorem exists_992 : ∃ p : ℕ, p.Prime ∧ 992 < p ∧ p ≤ 992 + (992).sqrt + 3 + 3 * (2 * (992).sqrt + 3).sqrt := by
  refine ⟨997, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (992).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (992).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (992)])
  omega
private theorem exists_993 : ∃ p : ℕ, p.Prime ∧ 993 < p ∧ p ≤ 993 + (993).sqrt + 3 + 3 * (2 * (993).sqrt + 3).sqrt := by
  refine ⟨997, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (993).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (993).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (993)])
  omega
private theorem exists_994 : ∃ p : ℕ, p.Prime ∧ 994 < p ∧ p ≤ 994 + (994).sqrt + 3 + 3 * (2 * (994).sqrt + 3).sqrt := by
  refine ⟨997, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (994).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (994).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (994)])
  omega
private theorem exists_995 : ∃ p : ℕ, p.Prime ∧ 995 < p ∧ p ≤ 995 + (995).sqrt + 3 + 3 * (2 * (995).sqrt + 3).sqrt := by
  refine ⟨997, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (995).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (995).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (995)])
  omega
private theorem exists_996 : ∃ p : ℕ, p.Prime ∧ 996 < p ∧ p ≤ 996 + (996).sqrt + 3 + 3 * (2 * (996).sqrt + 3).sqrt := by
  refine ⟨997, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (996).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (996).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (996)])
  omega
private theorem exists_997 : ∃ p : ℕ, p.Prime ∧ 997 < p ∧ p ≤ 997 + (997).sqrt + 3 + 3 * (2 * (997).sqrt + 3).sqrt := by
  refine ⟨1009, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (997).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (997).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (997)])
  omega
private theorem exists_998 : ∃ p : ℕ, p.Prime ∧ 998 < p ∧ p ≤ 998 + (998).sqrt + 3 + 3 * (2 * (998).sqrt + 3).sqrt := by
  refine ⟨1009, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (998).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (998).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (998)])
  omega
private theorem exists_999 : ∃ p : ℕ, p.Prime ∧ 999 < p ∧ p ≤ 999 + (999).sqrt + 3 + 3 * (2 * (999).sqrt + 3).sqrt := by
  refine ⟨1009, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (999).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (999).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (999)])
  omega
private theorem exists_1000 : ∃ p : ℕ, p.Prime ∧ 1000 < p ∧ p ≤ 1000 + (1000).sqrt + 3 + 3 * (2 * (1000).sqrt + 3).sqrt := by
  refine ⟨1009, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (1000).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1000).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1000)])
  omega
private theorem exists_1001 : ∃ p : ℕ, p.Prime ∧ 1001 < p ∧ p ≤ 1001 + (1001).sqrt + 3 + 3 * (2 * (1001).sqrt + 3).sqrt := by
  refine ⟨1009, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (1001).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1001).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1001)])
  omega
private theorem exists_1002 : ∃ p : ℕ, p.Prime ∧ 1002 < p ∧ p ≤ 1002 + (1002).sqrt + 3 + 3 * (2 * (1002).sqrt + 3).sqrt := by
  refine ⟨1009, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (1002).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1002).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1002)])
  omega
private theorem exists_1003 : ∃ p : ℕ, p.Prime ∧ 1003 < p ∧ p ≤ 1003 + (1003).sqrt + 3 + 3 * (2 * (1003).sqrt + 3).sqrt := by
  refine ⟨1009, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (1003).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1003).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1003)])
  omega
private theorem exists_1004 : ∃ p : ℕ, p.Prime ∧ 1004 < p ∧ p ≤ 1004 + (1004).sqrt + 3 + 3 * (2 * (1004).sqrt + 3).sqrt := by
  refine ⟨1009, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (1004).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1004).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1004)])
  omega
private theorem exists_1005 : ∃ p : ℕ, p.Prime ∧ 1005 < p ∧ p ≤ 1005 + (1005).sqrt + 3 + 3 * (2 * (1005).sqrt + 3).sqrt := by
  refine ⟨1009, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (1005).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1005).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1005)])
  omega
private theorem exists_1006 : ∃ p : ℕ, p.Prime ∧ 1006 < p ∧ p ≤ 1006 + (1006).sqrt + 3 + 3 * (2 * (1006).sqrt + 3).sqrt := by
  refine ⟨1009, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (1006).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1006).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1006)])
  omega
private theorem exists_1007 : ∃ p : ℕ, p.Prime ∧ 1007 < p ∧ p ≤ 1007 + (1007).sqrt + 3 + 3 * (2 * (1007).sqrt + 3).sqrt := by
  refine ⟨1009, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (1007).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1007).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1007)])
  omega
private theorem exists_1008 : ∃ p : ℕ, p.Prime ∧ 1008 < p ∧ p ≤ 1008 + (1008).sqrt + 3 + 3 * (2 * (1008).sqrt + 3).sqrt := by
  refine ⟨1009, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (1008).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1008).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1008)])
  omega
private theorem exists_1009 : ∃ p : ℕ, p.Prime ∧ 1009 < p ∧ p ≤ 1009 + (1009).sqrt + 3 + 3 * (2 * (1009).sqrt + 3).sqrt := by
  refine ⟨1013, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (1009).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1009).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1009)])
  omega
private theorem exists_1010 : ∃ p : ℕ, p.Prime ∧ 1010 < p ∧ p ≤ 1010 + (1010).sqrt + 3 + 3 * (2 * (1010).sqrt + 3).sqrt := by
  refine ⟨1013, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (1010).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1010).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1010)])
  omega
private theorem exists_1011 : ∃ p : ℕ, p.Prime ∧ 1011 < p ∧ p ≤ 1011 + (1011).sqrt + 3 + 3 * (2 * (1011).sqrt + 3).sqrt := by
  refine ⟨1013, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (1011).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1011).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1011)])
  omega
private theorem exists_1012 : ∃ p : ℕ, p.Prime ∧ 1012 < p ∧ p ≤ 1012 + (1012).sqrt + 3 + 3 * (2 * (1012).sqrt + 3).sqrt := by
  refine ⟨1013, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (1012).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1012).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1012)])
  omega
private theorem exists_1013 : ∃ p : ℕ, p.Prime ∧ 1013 < p ∧ p ≤ 1013 + (1013).sqrt + 3 + 3 * (2 * (1013).sqrt + 3).sqrt := by
  refine ⟨1019, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (1013).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1013).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1013)])
  omega
private theorem exists_1014 : ∃ p : ℕ, p.Prime ∧ 1014 < p ∧ p ≤ 1014 + (1014).sqrt + 3 + 3 * (2 * (1014).sqrt + 3).sqrt := by
  refine ⟨1019, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (1014).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1014).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1014)])
  omega
private theorem exists_1015 : ∃ p : ℕ, p.Prime ∧ 1015 < p ∧ p ≤ 1015 + (1015).sqrt + 3 + 3 * (2 * (1015).sqrt + 3).sqrt := by
  refine ⟨1019, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (1015).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1015).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1015)])
  omega
private theorem exists_1016 : ∃ p : ℕ, p.Prime ∧ 1016 < p ∧ p ≤ 1016 + (1016).sqrt + 3 + 3 * (2 * (1016).sqrt + 3).sqrt := by
  refine ⟨1019, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (1016).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1016).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1016)])
  omega
private theorem exists_1017 : ∃ p : ℕ, p.Prime ∧ 1017 < p ∧ p ≤ 1017 + (1017).sqrt + 3 + 3 * (2 * (1017).sqrt + 3).sqrt := by
  refine ⟨1019, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (1017).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1017).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1017)])
  omega
private theorem exists_1018 : ∃ p : ℕ, p.Prime ∧ 1018 < p ∧ p ≤ 1018 + (1018).sqrt + 3 + 3 * (2 * (1018).sqrt + 3).sqrt := by
  refine ⟨1019, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (1018).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1018).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1018)])
  omega
private theorem exists_1019 : ∃ p : ℕ, p.Prime ∧ 1019 < p ∧ p ≤ 1019 + (1019).sqrt + 3 + 3 * (2 * (1019).sqrt + 3).sqrt := by
  refine ⟨1021, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (1019).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1019).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1019)])
  omega
private theorem exists_1020 : ∃ p : ℕ, p.Prime ∧ 1020 < p ∧ p ≤ 1020 + (1020).sqrt + 3 + 3 * (2 * (1020).sqrt + 3).sqrt := by
  refine ⟨1021, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (1020).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1020).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1020)])
  omega
private theorem exists_1021 : ∃ p : ℕ, p.Prime ∧ 1021 < p ∧ p ≤ 1021 + (1021).sqrt + 3 + 3 * (2 * (1021).sqrt + 3).sqrt := by
  refine ⟨1031, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (1021).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1021).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1021)])
  omega
private theorem exists_1022 : ∃ p : ℕ, p.Prime ∧ 1022 < p ∧ p ≤ 1022 + (1022).sqrt + 3 + 3 * (2 * (1022).sqrt + 3).sqrt := by
  refine ⟨1031, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (1022).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1022).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1022)])
  omega
private theorem exists_1023 : ∃ p : ℕ, p.Prime ∧ 1023 < p ∧ p ≤ 1023 + (1023).sqrt + 3 + 3 * (2 * (1023).sqrt + 3).sqrt := by
  refine ⟨1031, by norm_num, by norm_num, ?_⟩
  have hs1 : 31 ≤ (1023).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1023).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1023)])
  omega
private theorem exists_1024 : ∃ p : ℕ, p.Prime ∧ 1024 < p ∧ p ≤ 1024 + (1024).sqrt + 3 + 3 * (2 * (1024).sqrt + 3).sqrt := by
  refine ⟨1031, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1024).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1024).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1024)])
  omega
private theorem exists_1025 : ∃ p : ℕ, p.Prime ∧ 1025 < p ∧ p ≤ 1025 + (1025).sqrt + 3 + 3 * (2 * (1025).sqrt + 3).sqrt := by
  refine ⟨1031, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1025).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1025).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1025)])
  omega
private theorem exists_1026 : ∃ p : ℕ, p.Prime ∧ 1026 < p ∧ p ≤ 1026 + (1026).sqrt + 3 + 3 * (2 * (1026).sqrt + 3).sqrt := by
  refine ⟨1031, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1026).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1026).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1026)])
  omega
private theorem exists_1027 : ∃ p : ℕ, p.Prime ∧ 1027 < p ∧ p ≤ 1027 + (1027).sqrt + 3 + 3 * (2 * (1027).sqrt + 3).sqrt := by
  refine ⟨1031, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1027).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1027).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1027)])
  omega
private theorem exists_1028 : ∃ p : ℕ, p.Prime ∧ 1028 < p ∧ p ≤ 1028 + (1028).sqrt + 3 + 3 * (2 * (1028).sqrt + 3).sqrt := by
  refine ⟨1031, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1028).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1028).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1028)])
  omega
private theorem exists_1029 : ∃ p : ℕ, p.Prime ∧ 1029 < p ∧ p ≤ 1029 + (1029).sqrt + 3 + 3 * (2 * (1029).sqrt + 3).sqrt := by
  refine ⟨1031, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1029).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1029).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1029)])
  omega
private theorem exists_1030 : ∃ p : ℕ, p.Prime ∧ 1030 < p ∧ p ≤ 1030 + (1030).sqrt + 3 + 3 * (2 * (1030).sqrt + 3).sqrt := by
  refine ⟨1031, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1030).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1030).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1030)])
  omega
private theorem exists_1031 : ∃ p : ℕ, p.Prime ∧ 1031 < p ∧ p ≤ 1031 + (1031).sqrt + 3 + 3 * (2 * (1031).sqrt + 3).sqrt := by
  refine ⟨1033, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1031).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1031).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1031)])
  omega
private theorem exists_1032 : ∃ p : ℕ, p.Prime ∧ 1032 < p ∧ p ≤ 1032 + (1032).sqrt + 3 + 3 * (2 * (1032).sqrt + 3).sqrt := by
  refine ⟨1033, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1032).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1032).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1032)])
  omega
private theorem exists_1033 : ∃ p : ℕ, p.Prime ∧ 1033 < p ∧ p ≤ 1033 + (1033).sqrt + 3 + 3 * (2 * (1033).sqrt + 3).sqrt := by
  refine ⟨1039, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1033).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1033).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1033)])
  omega
private theorem exists_1034 : ∃ p : ℕ, p.Prime ∧ 1034 < p ∧ p ≤ 1034 + (1034).sqrt + 3 + 3 * (2 * (1034).sqrt + 3).sqrt := by
  refine ⟨1039, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1034).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1034).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1034)])
  omega
private theorem exists_1035 : ∃ p : ℕ, p.Prime ∧ 1035 < p ∧ p ≤ 1035 + (1035).sqrt + 3 + 3 * (2 * (1035).sqrt + 3).sqrt := by
  refine ⟨1039, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1035).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1035).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1035)])
  omega
private theorem exists_1036 : ∃ p : ℕ, p.Prime ∧ 1036 < p ∧ p ≤ 1036 + (1036).sqrt + 3 + 3 * (2 * (1036).sqrt + 3).sqrt := by
  refine ⟨1039, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1036).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1036).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1036)])
  omega
private theorem exists_1037 : ∃ p : ℕ, p.Prime ∧ 1037 < p ∧ p ≤ 1037 + (1037).sqrt + 3 + 3 * (2 * (1037).sqrt + 3).sqrt := by
  refine ⟨1039, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1037).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1037).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1037)])
  omega
private theorem exists_1038 : ∃ p : ℕ, p.Prime ∧ 1038 < p ∧ p ≤ 1038 + (1038).sqrt + 3 + 3 * (2 * (1038).sqrt + 3).sqrt := by
  refine ⟨1039, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1038).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1038).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1038)])
  omega
private theorem exists_1039 : ∃ p : ℕ, p.Prime ∧ 1039 < p ∧ p ≤ 1039 + (1039).sqrt + 3 + 3 * (2 * (1039).sqrt + 3).sqrt := by
  refine ⟨1049, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1039).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1039).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1039)])
  omega
private theorem exists_1040 : ∃ p : ℕ, p.Prime ∧ 1040 < p ∧ p ≤ 1040 + (1040).sqrt + 3 + 3 * (2 * (1040).sqrt + 3).sqrt := by
  refine ⟨1049, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1040).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1040).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1040)])
  omega
private theorem exists_1041 : ∃ p : ℕ, p.Prime ∧ 1041 < p ∧ p ≤ 1041 + (1041).sqrt + 3 + 3 * (2 * (1041).sqrt + 3).sqrt := by
  refine ⟨1049, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1041).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1041).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1041)])
  omega
private theorem exists_1042 : ∃ p : ℕ, p.Prime ∧ 1042 < p ∧ p ≤ 1042 + (1042).sqrt + 3 + 3 * (2 * (1042).sqrt + 3).sqrt := by
  refine ⟨1049, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1042).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1042).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1042)])
  omega
private theorem exists_1043 : ∃ p : ℕ, p.Prime ∧ 1043 < p ∧ p ≤ 1043 + (1043).sqrt + 3 + 3 * (2 * (1043).sqrt + 3).sqrt := by
  refine ⟨1049, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1043).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1043).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1043)])
  omega
private theorem exists_1044 : ∃ p : ℕ, p.Prime ∧ 1044 < p ∧ p ≤ 1044 + (1044).sqrt + 3 + 3 * (2 * (1044).sqrt + 3).sqrt := by
  refine ⟨1049, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1044).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1044).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1044)])
  omega
private theorem exists_1045 : ∃ p : ℕ, p.Prime ∧ 1045 < p ∧ p ≤ 1045 + (1045).sqrt + 3 + 3 * (2 * (1045).sqrt + 3).sqrt := by
  refine ⟨1049, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1045).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1045).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1045)])
  omega
private theorem exists_1046 : ∃ p : ℕ, p.Prime ∧ 1046 < p ∧ p ≤ 1046 + (1046).sqrt + 3 + 3 * (2 * (1046).sqrt + 3).sqrt := by
  refine ⟨1049, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1046).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1046).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1046)])
  omega
private theorem exists_1047 : ∃ p : ℕ, p.Prime ∧ 1047 < p ∧ p ≤ 1047 + (1047).sqrt + 3 + 3 * (2 * (1047).sqrt + 3).sqrt := by
  refine ⟨1049, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1047).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1047).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1047)])
  omega
private theorem exists_1048 : ∃ p : ℕ, p.Prime ∧ 1048 < p ∧ p ≤ 1048 + (1048).sqrt + 3 + 3 * (2 * (1048).sqrt + 3).sqrt := by
  refine ⟨1049, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1048).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1048).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1048)])
  omega
private theorem exists_1049 : ∃ p : ℕ, p.Prime ∧ 1049 < p ∧ p ≤ 1049 + (1049).sqrt + 3 + 3 * (2 * (1049).sqrt + 3).sqrt := by
  refine ⟨1051, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1049).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1049).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1049)])
  omega
private theorem exists_1050 : ∃ p : ℕ, p.Prime ∧ 1050 < p ∧ p ≤ 1050 + (1050).sqrt + 3 + 3 * (2 * (1050).sqrt + 3).sqrt := by
  refine ⟨1051, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1050).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1050).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1050)])
  omega
private theorem exists_1051 : ∃ p : ℕ, p.Prime ∧ 1051 < p ∧ p ≤ 1051 + (1051).sqrt + 3 + 3 * (2 * (1051).sqrt + 3).sqrt := by
  refine ⟨1061, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1051).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1051).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1051)])
  omega
private theorem exists_1052 : ∃ p : ℕ, p.Prime ∧ 1052 < p ∧ p ≤ 1052 + (1052).sqrt + 3 + 3 * (2 * (1052).sqrt + 3).sqrt := by
  refine ⟨1061, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1052).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1052).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1052)])
  omega
private theorem exists_1053 : ∃ p : ℕ, p.Prime ∧ 1053 < p ∧ p ≤ 1053 + (1053).sqrt + 3 + 3 * (2 * (1053).sqrt + 3).sqrt := by
  refine ⟨1061, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1053).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1053).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1053)])
  omega
private theorem exists_1054 : ∃ p : ℕ, p.Prime ∧ 1054 < p ∧ p ≤ 1054 + (1054).sqrt + 3 + 3 * (2 * (1054).sqrt + 3).sqrt := by
  refine ⟨1061, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1054).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1054).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1054)])
  omega
private theorem exists_1055 : ∃ p : ℕ, p.Prime ∧ 1055 < p ∧ p ≤ 1055 + (1055).sqrt + 3 + 3 * (2 * (1055).sqrt + 3).sqrt := by
  refine ⟨1061, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1055).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1055).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1055)])
  omega
private theorem exists_1056 : ∃ p : ℕ, p.Prime ∧ 1056 < p ∧ p ≤ 1056 + (1056).sqrt + 3 + 3 * (2 * (1056).sqrt + 3).sqrt := by
  refine ⟨1061, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1056).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1056).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1056)])
  omega
private theorem exists_1057 : ∃ p : ℕ, p.Prime ∧ 1057 < p ∧ p ≤ 1057 + (1057).sqrt + 3 + 3 * (2 * (1057).sqrt + 3).sqrt := by
  refine ⟨1061, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1057).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1057).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1057)])
  omega
private theorem exists_1058 : ∃ p : ℕ, p.Prime ∧ 1058 < p ∧ p ≤ 1058 + (1058).sqrt + 3 + 3 * (2 * (1058).sqrt + 3).sqrt := by
  refine ⟨1061, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1058).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1058).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1058)])
  omega
private theorem exists_1059 : ∃ p : ℕ, p.Prime ∧ 1059 < p ∧ p ≤ 1059 + (1059).sqrt + 3 + 3 * (2 * (1059).sqrt + 3).sqrt := by
  refine ⟨1061, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1059).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1059).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1059)])
  omega
private theorem exists_1060 : ∃ p : ℕ, p.Prime ∧ 1060 < p ∧ p ≤ 1060 + (1060).sqrt + 3 + 3 * (2 * (1060).sqrt + 3).sqrt := by
  refine ⟨1061, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1060).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1060).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1060)])
  omega
private theorem exists_1061 : ∃ p : ℕ, p.Prime ∧ 1061 < p ∧ p ≤ 1061 + (1061).sqrt + 3 + 3 * (2 * (1061).sqrt + 3).sqrt := by
  refine ⟨1063, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1061).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1061).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1061)])
  omega
private theorem exists_1062 : ∃ p : ℕ, p.Prime ∧ 1062 < p ∧ p ≤ 1062 + (1062).sqrt + 3 + 3 * (2 * (1062).sqrt + 3).sqrt := by
  refine ⟨1063, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1062).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1062).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1062)])
  omega
private theorem exists_1063 : ∃ p : ℕ, p.Prime ∧ 1063 < p ∧ p ≤ 1063 + (1063).sqrt + 3 + 3 * (2 * (1063).sqrt + 3).sqrt := by
  refine ⟨1069, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1063).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1063).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1063)])
  omega
private theorem exists_1064 : ∃ p : ℕ, p.Prime ∧ 1064 < p ∧ p ≤ 1064 + (1064).sqrt + 3 + 3 * (2 * (1064).sqrt + 3).sqrt := by
  refine ⟨1069, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1064).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1064).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1064)])
  omega
private theorem exists_1065 : ∃ p : ℕ, p.Prime ∧ 1065 < p ∧ p ≤ 1065 + (1065).sqrt + 3 + 3 * (2 * (1065).sqrt + 3).sqrt := by
  refine ⟨1069, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1065).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1065).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1065)])
  omega
private theorem exists_1066 : ∃ p : ℕ, p.Prime ∧ 1066 < p ∧ p ≤ 1066 + (1066).sqrt + 3 + 3 * (2 * (1066).sqrt + 3).sqrt := by
  refine ⟨1069, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1066).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1066).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1066)])
  omega
private theorem exists_1067 : ∃ p : ℕ, p.Prime ∧ 1067 < p ∧ p ≤ 1067 + (1067).sqrt + 3 + 3 * (2 * (1067).sqrt + 3).sqrt := by
  refine ⟨1069, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1067).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1067).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1067)])
  omega
private theorem exists_1068 : ∃ p : ℕ, p.Prime ∧ 1068 < p ∧ p ≤ 1068 + (1068).sqrt + 3 + 3 * (2 * (1068).sqrt + 3).sqrt := by
  refine ⟨1069, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1068).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1068).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1068)])
  omega
private theorem exists_1069 : ∃ p : ℕ, p.Prime ∧ 1069 < p ∧ p ≤ 1069 + (1069).sqrt + 3 + 3 * (2 * (1069).sqrt + 3).sqrt := by
  refine ⟨1087, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1069).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1069).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1069)])
  omega
private theorem exists_1070 : ∃ p : ℕ, p.Prime ∧ 1070 < p ∧ p ≤ 1070 + (1070).sqrt + 3 + 3 * (2 * (1070).sqrt + 3).sqrt := by
  refine ⟨1087, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1070).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1070).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1070)])
  omega
private theorem exists_1071 : ∃ p : ℕ, p.Prime ∧ 1071 < p ∧ p ≤ 1071 + (1071).sqrt + 3 + 3 * (2 * (1071).sqrt + 3).sqrt := by
  refine ⟨1087, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1071).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1071).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1071)])
  omega
private theorem exists_1072 : ∃ p : ℕ, p.Prime ∧ 1072 < p ∧ p ≤ 1072 + (1072).sqrt + 3 + 3 * (2 * (1072).sqrt + 3).sqrt := by
  refine ⟨1087, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1072).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1072).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1072)])
  omega
private theorem exists_1073 : ∃ p : ℕ, p.Prime ∧ 1073 < p ∧ p ≤ 1073 + (1073).sqrt + 3 + 3 * (2 * (1073).sqrt + 3).sqrt := by
  refine ⟨1087, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1073).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1073).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1073)])
  omega
private theorem exists_1074 : ∃ p : ℕ, p.Prime ∧ 1074 < p ∧ p ≤ 1074 + (1074).sqrt + 3 + 3 * (2 * (1074).sqrt + 3).sqrt := by
  refine ⟨1087, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1074).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1074).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1074)])
  omega
private theorem exists_1075 : ∃ p : ℕ, p.Prime ∧ 1075 < p ∧ p ≤ 1075 + (1075).sqrt + 3 + 3 * (2 * (1075).sqrt + 3).sqrt := by
  refine ⟨1087, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1075).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1075).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1075)])
  omega
private theorem exists_1076 : ∃ p : ℕ, p.Prime ∧ 1076 < p ∧ p ≤ 1076 + (1076).sqrt + 3 + 3 * (2 * (1076).sqrt + 3).sqrt := by
  refine ⟨1087, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1076).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1076).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1076)])
  omega
private theorem exists_1077 : ∃ p : ℕ, p.Prime ∧ 1077 < p ∧ p ≤ 1077 + (1077).sqrt + 3 + 3 * (2 * (1077).sqrt + 3).sqrt := by
  refine ⟨1087, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1077).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1077).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1077)])
  omega
private theorem exists_1078 : ∃ p : ℕ, p.Prime ∧ 1078 < p ∧ p ≤ 1078 + (1078).sqrt + 3 + 3 * (2 * (1078).sqrt + 3).sqrt := by
  refine ⟨1087, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1078).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1078).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1078)])
  omega
private theorem exists_1079 : ∃ p : ℕ, p.Prime ∧ 1079 < p ∧ p ≤ 1079 + (1079).sqrt + 3 + 3 * (2 * (1079).sqrt + 3).sqrt := by
  refine ⟨1087, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1079).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1079).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1079)])
  omega
private theorem exists_1080 : ∃ p : ℕ, p.Prime ∧ 1080 < p ∧ p ≤ 1080 + (1080).sqrt + 3 + 3 * (2 * (1080).sqrt + 3).sqrt := by
  refine ⟨1087, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1080).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1080).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1080)])
  omega
private theorem exists_1081 : ∃ p : ℕ, p.Prime ∧ 1081 < p ∧ p ≤ 1081 + (1081).sqrt + 3 + 3 * (2 * (1081).sqrt + 3).sqrt := by
  refine ⟨1087, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1081).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1081).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1081)])
  omega
private theorem exists_1082 : ∃ p : ℕ, p.Prime ∧ 1082 < p ∧ p ≤ 1082 + (1082).sqrt + 3 + 3 * (2 * (1082).sqrt + 3).sqrt := by
  refine ⟨1087, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1082).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1082).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1082)])
  omega
private theorem exists_1083 : ∃ p : ℕ, p.Prime ∧ 1083 < p ∧ p ≤ 1083 + (1083).sqrt + 3 + 3 * (2 * (1083).sqrt + 3).sqrt := by
  refine ⟨1087, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1083).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1083).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1083)])
  omega
private theorem exists_1084 : ∃ p : ℕ, p.Prime ∧ 1084 < p ∧ p ≤ 1084 + (1084).sqrt + 3 + 3 * (2 * (1084).sqrt + 3).sqrt := by
  refine ⟨1087, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1084).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1084).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1084)])
  omega
private theorem exists_1085 : ∃ p : ℕ, p.Prime ∧ 1085 < p ∧ p ≤ 1085 + (1085).sqrt + 3 + 3 * (2 * (1085).sqrt + 3).sqrt := by
  refine ⟨1087, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1085).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1085).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1085)])
  omega
private theorem exists_1086 : ∃ p : ℕ, p.Prime ∧ 1086 < p ∧ p ≤ 1086 + (1086).sqrt + 3 + 3 * (2 * (1086).sqrt + 3).sqrt := by
  refine ⟨1087, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1086).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1086).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1086)])
  omega
private theorem exists_1087 : ∃ p : ℕ, p.Prime ∧ 1087 < p ∧ p ≤ 1087 + (1087).sqrt + 3 + 3 * (2 * (1087).sqrt + 3).sqrt := by
  refine ⟨1091, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1087).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1087).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1087)])
  omega
private theorem exists_1088 : ∃ p : ℕ, p.Prime ∧ 1088 < p ∧ p ≤ 1088 + (1088).sqrt + 3 + 3 * (2 * (1088).sqrt + 3).sqrt := by
  refine ⟨1091, by norm_num, by norm_num, ?_⟩
  have hs1 : 32 ≤ (1088).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1088).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1088)])
  omega
private theorem exists_1089 : ∃ p : ℕ, p.Prime ∧ 1089 < p ∧ p ≤ 1089 + (1089).sqrt + 3 + 3 * (2 * (1089).sqrt + 3).sqrt := by
  refine ⟨1091, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1089).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1089).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1089)])
  omega
private theorem exists_1090 : ∃ p : ℕ, p.Prime ∧ 1090 < p ∧ p ≤ 1090 + (1090).sqrt + 3 + 3 * (2 * (1090).sqrt + 3).sqrt := by
  refine ⟨1091, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1090).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1090).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1090)])
  omega
private theorem exists_1091 : ∃ p : ℕ, p.Prime ∧ 1091 < p ∧ p ≤ 1091 + (1091).sqrt + 3 + 3 * (2 * (1091).sqrt + 3).sqrt := by
  refine ⟨1093, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1091).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1091).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1091)])
  omega
private theorem exists_1092 : ∃ p : ℕ, p.Prime ∧ 1092 < p ∧ p ≤ 1092 + (1092).sqrt + 3 + 3 * (2 * (1092).sqrt + 3).sqrt := by
  refine ⟨1093, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1092).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1092).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1092)])
  omega
private theorem exists_1093 : ∃ p : ℕ, p.Prime ∧ 1093 < p ∧ p ≤ 1093 + (1093).sqrt + 3 + 3 * (2 * (1093).sqrt + 3).sqrt := by
  refine ⟨1097, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1093).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1093).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1093)])
  omega
private theorem exists_1094 : ∃ p : ℕ, p.Prime ∧ 1094 < p ∧ p ≤ 1094 + (1094).sqrt + 3 + 3 * (2 * (1094).sqrt + 3).sqrt := by
  refine ⟨1097, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1094).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1094).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1094)])
  omega
private theorem exists_1095 : ∃ p : ℕ, p.Prime ∧ 1095 < p ∧ p ≤ 1095 + (1095).sqrt + 3 + 3 * (2 * (1095).sqrt + 3).sqrt := by
  refine ⟨1097, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1095).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1095).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1095)])
  omega
private theorem exists_1096 : ∃ p : ℕ, p.Prime ∧ 1096 < p ∧ p ≤ 1096 + (1096).sqrt + 3 + 3 * (2 * (1096).sqrt + 3).sqrt := by
  refine ⟨1097, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1096).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1096).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1096)])
  omega
private theorem exists_1097 : ∃ p : ℕ, p.Prime ∧ 1097 < p ∧ p ≤ 1097 + (1097).sqrt + 3 + 3 * (2 * (1097).sqrt + 3).sqrt := by
  refine ⟨1103, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1097).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1097).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1097)])
  omega
private theorem exists_1098 : ∃ p : ℕ, p.Prime ∧ 1098 < p ∧ p ≤ 1098 + (1098).sqrt + 3 + 3 * (2 * (1098).sqrt + 3).sqrt := by
  refine ⟨1103, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1098).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1098).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1098)])
  omega
private theorem exists_1099 : ∃ p : ℕ, p.Prime ∧ 1099 < p ∧ p ≤ 1099 + (1099).sqrt + 3 + 3 * (2 * (1099).sqrt + 3).sqrt := by
  refine ⟨1103, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1099).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1099).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1099)])
  omega
private theorem exists_1100 : ∃ p : ℕ, p.Prime ∧ 1100 < p ∧ p ≤ 1100 + (1100).sqrt + 3 + 3 * (2 * (1100).sqrt + 3).sqrt := by
  refine ⟨1103, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1100).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1100).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1100)])
  omega

private theorem block_951_975 (x : ℕ) (hlo : 951 ≤ x) (hhi : x ≤ 975) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + (x).sqrt + 3 + 3 * (2 * (x).sqrt + 3).sqrt := by
  interval_cases x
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
private theorem block_976_1000 (x : ℕ) (hlo : 976 ≤ x) (hhi : x ≤ 1000) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + (x).sqrt + 3 + 3 * (2 * (x).sqrt + 3).sqrt := by
  interval_cases x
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
private theorem block_1001_1025 (x : ℕ) (hlo : 1001 ≤ x) (hhi : x ≤ 1025) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + (x).sqrt + 3 + 3 * (2 * (x).sqrt + 3).sqrt := by
  interval_cases x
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
private theorem block_1026_1050 (x : ℕ) (hlo : 1026 ≤ x) (hhi : x ≤ 1050) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + (x).sqrt + 3 + 3 * (2 * (x).sqrt + 3).sqrt := by
  interval_cases x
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
private theorem block_1051_1075 (x : ℕ) (hlo : 1051 ≤ x) (hhi : x ≤ 1075) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + (x).sqrt + 3 + 3 * (2 * (x).sqrt + 3).sqrt := by
  interval_cases x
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
  · exact exists_1071
  · exact exists_1072
  · exact exists_1073
  · exact exists_1074
  · exact exists_1075
private theorem block_1076_1100 (x : ℕ) (hlo : 1076 ≤ x) (hhi : x ≤ 1100) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + (x).sqrt + 3 + 3 * (2 * (x).sqrt + 3).sqrt := by
  interval_cases x
  · exact exists_1076
  · exact exists_1077
  · exact exists_1078
  · exact exists_1079
  · exact exists_1080
  · exact exists_1081
  · exact exists_1082
  · exact exists_1083
  · exact exists_1084
  · exact exists_1085
  · exact exists_1086
  · exact exists_1087
  · exact exists_1088
  · exact exists_1089
  · exact exists_1090
  · exact exists_1091
  · exact exists_1092
  · exact exists_1093
  · exact exists_1094
  · exact exists_1095
  · exact exists_1096
  · exact exists_1097
  · exact exists_1098
  · exact exists_1099
  · exact exists_1100

private theorem of_range (x : ℕ) (hlo : 951 ≤ x) (hN : x ≤ 1100) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + (x).sqrt + 3 + 3 * (2 * (x).sqrt + 3).sqrt := by
  rcases Nat.lt_or_ge x 976 with h976 | h976
  · exact block_951_975 x hlo (Nat.lt_succ_iff.mp h976)
  rcases Nat.lt_or_ge x 1001 with h1001 | h1001
  · exact block_976_1000 x h976 (Nat.lt_succ_iff.mp h1001)
  rcases Nat.lt_or_ge x 1026 with h1026 | h1026
  · exact block_1001_1025 x h1001 (Nat.lt_succ_iff.mp h1026)
  rcases Nat.lt_or_ge x 1051 with h1051 | h1051
  · exact block_1026_1050 x h1026 (Nat.lt_succ_iff.mp h1051)
  rcases Nat.lt_or_ge x 1076 with h1076 | h1076
  · exact block_1051_1075 x h1051 (Nat.lt_succ_iff.mp h1076)
  exact block_1076_1100 x h1076 hN

def H1 : Prop := ∀ x : ℕ, 950 < x → x ≤ 1100 → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + (x).sqrt + 3 + 3 * (2 * (x).sqrt + 3).sqrt

def H2 : Prop := ∀ x : ℕ, 1100 < x → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + (x).sqrt + 3 + 3 * (2 * (x).sqrt + 3).sqrt

theorem H1_holds : H1 := by
  intro x hlo hhi
  have hl : 951 ≤ x := by omega
  exact of_range x hl hhi

theorem main : H1 → H2 → OMA.R_OeisA110835_conjecture_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 x hlo
  by_cases hle : x ≤ 1100
  · exact h1 x hlo hle
  · exact h2 x (by omega)

end OMA.R_OeisA110835_conjecture_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
