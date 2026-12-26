import OMAReductions.R_oeis_a187757_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a187757.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 5200 (cases in [5051, 5200]). -/

namespace OMA.R_oeis_a187757_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_5051 (h1 : 1 < 5051) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5051 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨33, 5018, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5052 (h1 : 1 < 5052) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5052 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨30, 5022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5053 (h1 : 1 < 5053) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5053 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨217, 4836, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5054 (h1 : 1 < 5054) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5054 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 5053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5055 (h1 : 1 < 5055) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5055 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 5053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5056 (h1 : 1 < 5056) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5056 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 5053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5057 (h1 : 1 < 5057) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5057 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨220, 4837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5058 (h1 : 1 < 5058) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5058 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 5053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5059 (h1 : 1 < 5059) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5059 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨87, 4972, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5060 (h1 : 1 < 5060) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5060 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 5053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5061 (h1 : 1 < 5061) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5061 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨348, 4713, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5062 (h1 : 1 < 5062) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5062 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨40, 5022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5063 (h1 : 1 < 5063) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5063 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 5053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5064 (h1 : 1 < 5064) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5064 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨87, 4977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5065 (h1 : 1 < 5065) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5065 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨12, 5053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5066 (h1 : 1 < 5066) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5066 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨138, 4928, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5067 (h1 : 1 < 5067) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5067 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨45, 5022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5068 (h1 : 1 < 5068) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5068 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨147, 4921, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5069 (h1 : 1 < 5069) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5069 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨47, 5022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5070 (h1 : 1 < 5070) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5070 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨17, 5053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5071 (h1 : 1 < 5071) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5071 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨18, 5053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5072 (h1 : 1 < 5072) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5072 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 5071, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5073 (h1 : 1 < 5073) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5073 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 5071, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5074 (h1 : 1 < 5074) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5074 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 5071, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5075 (h1 : 1 < 5075) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5075 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨103, 4972, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5076 (h1 : 1 < 5076) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5076 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 5071, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5077 (h1 : 1 < 5077) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5077 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨100, 4977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5078 (h1 : 1 < 5078) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5078 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 5071, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5079 (h1 : 1 < 5079) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5079 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨107, 4972, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5080 (h1 : 1 < 5080) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5080 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨58, 5022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5081 (h1 : 1 < 5081) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5081 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 5071, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5082 (h1 : 1 < 5082) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5082 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨110, 4972, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5083 (h1 : 1 < 5083) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5083 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 5082, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5084 (h1 : 1 < 5084) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5084 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 5082, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5085 (h1 : 1 < 5085) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5085 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 5082, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5086 (h1 : 1 < 5086) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5086 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨33, 5053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5087 (h1 : 1 < 5087) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5087 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 5082, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5088 (h1 : 1 < 5088) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5088 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨17, 5071, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5089 (h1 : 1 < 5089) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5089 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 5082, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5090 (h1 : 1 < 5090) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5090 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨72, 5018, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5091 (h1 : 1 < 5091) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5091 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨38, 5053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5092 (h1 : 1 < 5092) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5092 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 5082, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5093 (h1 : 1 < 5093) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5093 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 5092, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5094 (h1 : 1 < 5094) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5094 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 5092, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5095 (h1 : 1 < 5095) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5095 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 5092, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5096 (h1 : 1 < 5096) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5096 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 5071, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5097 (h1 : 1 < 5097) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5097 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 5092, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5098 (h1 : 1 < 5098) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5098 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨45, 5053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5099 (h1 : 1 < 5099) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5099 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 5092, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5100 (h1 : 1 < 5100) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5100 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨18, 5082, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5101 (h1 : 1 < 5101) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5101 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨30, 5071, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5102 (h1 : 1 < 5102) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5102 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 5092, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5103 (h1 : 1 < 5103) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5103 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨32, 5071, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5104 (h1 : 1 < 5104) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5104 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨12, 5092, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5105 (h1 : 1 < 5105) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5105 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨23, 5082, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5106 (h1 : 1 < 5106) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5106 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨270, 4836, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5107 (h1 : 1 < 5107) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5107 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 5082, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5108 (h1 : 1 < 5108) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5108 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨170, 4938, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5109 (h1 : 1 < 5109) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5109 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨17, 5092, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5110 (h1 : 1 < 5110) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5110 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨18, 5092, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5111 (h1 : 1 < 5111) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5111 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨40, 5071, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5112 (h1 : 1 < 5112) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5112 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨30, 5082, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5113 (h1 : 1 < 5113) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5113 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨95, 5018, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5114 (h1 : 1 < 5114) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5114 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨32, 5082, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5115 (h1 : 1 < 5115) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5115 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨23, 5092, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5116 (h1 : 1 < 5116) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5116 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨45, 5071, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5117 (h1 : 1 < 5117) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5117 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 5092, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5118 (h1 : 1 < 5118) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5118 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 5117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5119 (h1 : 1 < 5119) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5119 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 5117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5120 (h1 : 1 < 5120) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5120 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 5117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5121 (h1 : 1 < 5121) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5121 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨103, 5018, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5122 (h1 : 1 < 5122) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5122 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 5117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5123 (h1 : 1 < 5123) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5123 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨52, 5071, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5124 (h1 : 1 < 5124) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5124 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 5117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5125 (h1 : 1 < 5125) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5125 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨33, 5092, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5126 (h1 : 1 < 5126) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5126 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨205, 4921, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5127 (h1 : 1 < 5127) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5127 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 5117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5128 (h1 : 1 < 5128) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5128 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨110, 5018, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5129 (h1 : 1 < 5129) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5129 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨12, 5117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5130 (h1 : 1 < 5130) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5130 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨38, 5092, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5131 (h1 : 1 < 5131) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5131 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨333, 4798, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5132 (h1 : 1 < 5132) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5132 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨40, 5092, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5133 (h1 : 1 < 5133) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5133 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨147, 4986, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5134 (h1 : 1 < 5134) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5134 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨17, 5117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5135 (h1 : 1 < 5135) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5135 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨18, 5117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5136 (h1 : 1 < 5136) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5136 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨215, 4921, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5137 (h1 : 1 < 5137) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5137 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨45, 5092, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5138 (h1 : 1 < 5138) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5138 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨217, 4921, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5139 (h1 : 1 < 5139) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5139 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨47, 5092, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5140 (h1 : 1 < 5140) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5140 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨23, 5117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5141 (h1 : 1 < 5141) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5141 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨70, 5071, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5142 (h1 : 1 < 5142) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5142 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 5117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5143 (h1 : 1 < 5143) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5143 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨72, 5071, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5144 (h1 : 1 < 5144) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5144 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨52, 5092, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5145 (h1 : 1 < 5145) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5145 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨217, 4928, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5146 (h1 : 1 < 5146) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5146 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨348, 4798, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5147 (h1 : 1 < 5147) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5147 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨30, 5117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5148 (h1 : 1 < 5148) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5148 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨77, 5071, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5149 (h1 : 1 < 5149) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5149 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨32, 5117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5150 (h1 : 1 < 5150) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5150 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨33, 5117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5151 (h1 : 1 < 5151) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5151 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨213, 4938, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5152 (h1 : 1 < 5152) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5152 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨70, 5082, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5153 (h1 : 1 < 5153) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5153 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨100, 5053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5154 (h1 : 1 < 5154) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5154 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨72, 5082, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5155 (h1 : 1 < 5155) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5155 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨38, 5117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5156 (h1 : 1 < 5156) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5156 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨103, 5053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5157 (h1 : 1 < 5157) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5157 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 5156, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5158 (h1 : 1 < 5158) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5158 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 5156, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5159 (h1 : 1 < 5159) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5159 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 5156, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5160 (h1 : 1 < 5160) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5160 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨107, 5053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5161 (h1 : 1 < 5161) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5161 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 5156, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5162 (h1 : 1 < 5162) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5162 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨45, 5117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5163 (h1 : 1 < 5163) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5163 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 5156, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5164 (h1 : 1 < 5164) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5164 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨47, 5117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5165 (h1 : 1 < 5165) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5165 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨143, 5022, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5166 (h1 : 1 < 5166) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5166 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 5156, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5167 (h1 : 1 < 5167) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5167 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨270, 4897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5168 (h1 : 1 < 5168) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5168 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨12, 5156, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5169 (h1 : 1 < 5169) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5169 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨52, 5117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5170 (h1 : 1 < 5170) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5170 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨242, 4928, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5171 (h1 : 1 < 5171) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5171 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨100, 5071, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5172 (h1 : 1 < 5172) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5172 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨550, 4622, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5173 (h1 : 1 < 5173) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5173 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨17, 5156, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5174 (h1 : 1 < 5174) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5174 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨18, 5156, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5175 (h1 : 1 < 5175) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5175 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨58, 5117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5176 (h1 : 1 < 5176) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5176 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨238, 4938, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5177 (h1 : 1 < 5177) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5177 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨95, 5082, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5178 (h1 : 1 < 5178) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5178 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨107, 5071, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5179 (h1 : 1 < 5179) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5179 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨23, 5156, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5180 (h1 : 1 < 5180) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5180 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨242, 4938, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5181 (h1 : 1 < 5181) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5181 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 5156, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5182 (h1 : 1 < 5182) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5182 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨100, 5082, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5183 (h1 : 1 < 5183) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5183 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨347, 4836, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5184 (h1 : 1 < 5184) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5184 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨287, 4897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5185 (h1 : 1 < 5185) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5185 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨103, 5082, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5186 (h1 : 1 < 5186) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5186 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨30, 5156, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5187 (h1 : 1 < 5187) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5187 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨70, 5117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5188 (h1 : 1 < 5188) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5188 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨32, 5156, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5189 (h1 : 1 < 5189) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5189 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨33, 5156, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5190 (h1 : 1 < 5190) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5190 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨137, 5053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5191 (h1 : 1 < 5191) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5191 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨138, 5053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5192 (h1 : 1 < 5192) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5192 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 5191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5193 (h1 : 1 < 5193) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5193 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 5191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5194 (h1 : 1 < 5194) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5194 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 5191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5195 (h1 : 1 < 5195) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5195 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨103, 5092, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5196 (h1 : 1 < 5196) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5196 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 5191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5197 (h1 : 1 < 5197) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5197 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 5196, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5198 (h1 : 1 < 5198) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5198 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 5196, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5199 (h1 : 1 < 5199) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5199 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 5198, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5200 (h1 : 1 < 5200) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 5200 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 5198, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_5051_5075 (n : ℕ) (hlo : 5051 ≤ n) (hhi : n ≤ 5075) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_5051 h0
  · exact exists_5052 h0
  · exact exists_5053 h0
  · exact exists_5054 h0
  · exact exists_5055 h0
  · exact exists_5056 h0
  · exact exists_5057 h0
  · exact exists_5058 h0
  · exact exists_5059 h0
  · exact exists_5060 h0
  · exact exists_5061 h0
  · exact exists_5062 h0
  · exact exists_5063 h0
  · exact exists_5064 h0
  · exact exists_5065 h0
  · exact exists_5066 h0
  · exact exists_5067 h0
  · exact exists_5068 h0
  · exact exists_5069 h0
  · exact exists_5070 h0
  · exact exists_5071 h0
  · exact exists_5072 h0
  · exact exists_5073 h0
  · exact exists_5074 h0
  · exact exists_5075 h0
private theorem block_5076_5100 (n : ℕ) (hlo : 5076 ≤ n) (hhi : n ≤ 5100) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_5076 h0
  · exact exists_5077 h0
  · exact exists_5078 h0
  · exact exists_5079 h0
  · exact exists_5080 h0
  · exact exists_5081 h0
  · exact exists_5082 h0
  · exact exists_5083 h0
  · exact exists_5084 h0
  · exact exists_5085 h0
  · exact exists_5086 h0
  · exact exists_5087 h0
  · exact exists_5088 h0
  · exact exists_5089 h0
  · exact exists_5090 h0
  · exact exists_5091 h0
  · exact exists_5092 h0
  · exact exists_5093 h0
  · exact exists_5094 h0
  · exact exists_5095 h0
  · exact exists_5096 h0
  · exact exists_5097 h0
  · exact exists_5098 h0
  · exact exists_5099 h0
  · exact exists_5100 h0
private theorem block_5101_5125 (n : ℕ) (hlo : 5101 ≤ n) (hhi : n ≤ 5125) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_5101 h0
  · exact exists_5102 h0
  · exact exists_5103 h0
  · exact exists_5104 h0
  · exact exists_5105 h0
  · exact exists_5106 h0
  · exact exists_5107 h0
  · exact exists_5108 h0
  · exact exists_5109 h0
  · exact exists_5110 h0
  · exact exists_5111 h0
  · exact exists_5112 h0
  · exact exists_5113 h0
  · exact exists_5114 h0
  · exact exists_5115 h0
  · exact exists_5116 h0
  · exact exists_5117 h0
  · exact exists_5118 h0
  · exact exists_5119 h0
  · exact exists_5120 h0
  · exact exists_5121 h0
  · exact exists_5122 h0
  · exact exists_5123 h0
  · exact exists_5124 h0
  · exact exists_5125 h0
private theorem block_5126_5150 (n : ℕ) (hlo : 5126 ≤ n) (hhi : n ≤ 5150) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_5126 h0
  · exact exists_5127 h0
  · exact exists_5128 h0
  · exact exists_5129 h0
  · exact exists_5130 h0
  · exact exists_5131 h0
  · exact exists_5132 h0
  · exact exists_5133 h0
  · exact exists_5134 h0
  · exact exists_5135 h0
  · exact exists_5136 h0
  · exact exists_5137 h0
  · exact exists_5138 h0
  · exact exists_5139 h0
  · exact exists_5140 h0
  · exact exists_5141 h0
  · exact exists_5142 h0
  · exact exists_5143 h0
  · exact exists_5144 h0
  · exact exists_5145 h0
  · exact exists_5146 h0
  · exact exists_5147 h0
  · exact exists_5148 h0
  · exact exists_5149 h0
  · exact exists_5150 h0
private theorem block_5151_5175 (n : ℕ) (hlo : 5151 ≤ n) (hhi : n ≤ 5175) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_5151 h0
  · exact exists_5152 h0
  · exact exists_5153 h0
  · exact exists_5154 h0
  · exact exists_5155 h0
  · exact exists_5156 h0
  · exact exists_5157 h0
  · exact exists_5158 h0
  · exact exists_5159 h0
  · exact exists_5160 h0
  · exact exists_5161 h0
  · exact exists_5162 h0
  · exact exists_5163 h0
  · exact exists_5164 h0
  · exact exists_5165 h0
  · exact exists_5166 h0
  · exact exists_5167 h0
  · exact exists_5168 h0
  · exact exists_5169 h0
  · exact exists_5170 h0
  · exact exists_5171 h0
  · exact exists_5172 h0
  · exact exists_5173 h0
  · exact exists_5174 h0
  · exact exists_5175 h0
private theorem block_5176_5200 (n : ℕ) (hlo : 5176 ≤ n) (hhi : n ≤ 5200) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_5176 h0
  · exact exists_5177 h0
  · exact exists_5178 h0
  · exact exists_5179 h0
  · exact exists_5180 h0
  · exact exists_5181 h0
  · exact exists_5182 h0
  · exact exists_5183 h0
  · exact exists_5184 h0
  · exact exists_5185 h0
  · exact exists_5186 h0
  · exact exists_5187 h0
  · exact exists_5188 h0
  · exact exists_5189 h0
  · exact exists_5190 h0
  · exact exists_5191 h0
  · exact exists_5192 h0
  · exact exists_5193 h0
  · exact exists_5194 h0
  · exact exists_5195 h0
  · exact exists_5196 h0
  · exact exists_5197 h0
  · exact exists_5198 h0
  · exact exists_5199 h0
  · exact exists_5200 h0

private theorem of_range (n : ℕ) (hlo : 5051 ≤ n) (hN : n ≤ 5200) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  rcases Nat.lt_or_ge n 5076 with h5076 | h5076
  · exact block_5051_5075 n hlo (Nat.lt_succ_iff.mp h5076) h0
  rcases Nat.lt_or_ge n 5101 with h5101 | h5101
  · exact block_5076_5100 n h5076 (Nat.lt_succ_iff.mp h5101) h0
  rcases Nat.lt_or_ge n 5126 with h5126 | h5126
  · exact block_5101_5125 n h5101 (Nat.lt_succ_iff.mp h5126) h0
  rcases Nat.lt_or_ge n 5151 with h5151 | h5151
  · exact block_5126_5150 n h5126 (Nat.lt_succ_iff.mp h5151) h0
  rcases Nat.lt_or_ge n 5176 with h5176 | h5176
  · exact block_5151_5175 n h5151 (Nat.lt_succ_iff.mp h5176) h0
  exact block_5176_5200 n h5176 hN h0

def H1 : Prop := ∀ n : ℕ, 5050 < n → n ≤ 5200 → 1 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime

def H2 : Prop := ∀ n : ℕ, 5200 < n → 1 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 5051 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a187757_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 5200
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a187757_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
