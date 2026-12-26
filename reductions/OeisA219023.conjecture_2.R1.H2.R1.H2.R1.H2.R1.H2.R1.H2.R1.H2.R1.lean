import OMAReductions.R_OeisA219023_conjecture_2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of OeisA219023.conjecture_2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 5200 (cases in [5051, 5200]). -/

namespace OMA.R_OeisA219023_conjecture_2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_5051 : ∃ p : ℕ, p.Prime ∧ 5051 < p ∧ p < 2 * 5051 ∧ Nat.Prime (5051 ^ 2 - 5051 + p) ∧ Nat.Prime (5051 ^ 2 + 5051 - p) :=
  ⟨5351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5052 : ∃ p : ℕ, p.Prime ∧ 5052 < p ∧ p < 2 * 5052 ∧ Nat.Prime (5052 ^ 2 - 5052 + p) ∧ Nat.Prime (5052 ^ 2 + 5052 - p) :=
  ⟨5107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5053 : ∃ p : ℕ, p.Prime ∧ 5053 < p ∧ p < 2 * 5053 ∧ Nat.Prime (5053 ^ 2 - 5053 + p) ∧ Nat.Prime (5053 ^ 2 + 5053 - p) :=
  ⟨5233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5054 : ∃ p : ℕ, p.Prime ∧ 5054 < p ∧ p < 2 * 5054 ∧ Nat.Prime (5054 ^ 2 - 5054 + p) ∧ Nat.Prime (5054 ^ 2 + 5054 - p) :=
  ⟨5231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5055 : ∃ p : ℕ, p.Prime ∧ 5055 < p ∧ p < 2 * 5055 ∧ Nat.Prime (5055 ^ 2 - 5055 + p) ∧ Nat.Prime (5055 ^ 2 + 5055 - p) :=
  ⟨5309, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5056 : ∃ p : ℕ, p.Prime ∧ 5056 < p ∧ p < 2 * 5056 ∧ Nat.Prime (5056 ^ 2 - 5056 + p) ∧ Nat.Prime (5056 ^ 2 + 5056 - p) :=
  ⟨5113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5057 : ∃ p : ℕ, p.Prime ∧ 5057 < p ∧ p < 2 * 5057 ∧ Nat.Prime (5057 ^ 2 - 5057 + p) ∧ Nat.Prime (5057 ^ 2 + 5057 - p) :=
  ⟨5309, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5058 : ∃ p : ℕ, p.Prime ∧ 5058 < p ∧ p < 2 * 5058 ∧ Nat.Prime (5058 ^ 2 - 5058 + p) ∧ Nat.Prime (5058 ^ 2 + 5058 - p) :=
  ⟨5303, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5059 : ∃ p : ℕ, p.Prime ∧ 5059 < p ∧ p < 2 * 5059 ∧ Nat.Prime (5059 ^ 2 - 5059 + p) ∧ Nat.Prime (5059 ^ 2 + 5059 - p) :=
  ⟨5857, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5060 : ∃ p : ℕ, p.Prime ∧ 5060 < p ∧ p < 2 * 5060 ∧ Nat.Prime (5060 ^ 2 - 5060 + p) ∧ Nat.Prime (5060 ^ 2 + 5060 - p) :=
  ⟨5387, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5061 : ∃ p : ℕ, p.Prime ∧ 5061 < p ∧ p < 2 * 5061 ∧ Nat.Prime (5061 ^ 2 - 5061 + p) ∧ Nat.Prime (5061 ^ 2 + 5061 - p) :=
  ⟨5099, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5062 : ∃ p : ℕ, p.Prime ∧ 5062 < p ∧ p < 2 * 5062 ∧ Nat.Prime (5062 ^ 2 - 5062 + p) ∧ Nat.Prime (5062 ^ 2 + 5062 - p) :=
  ⟨5689, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5063 : ∃ p : ℕ, p.Prime ∧ 5063 < p ∧ p < 2 * 5063 ∧ Nat.Prime (5063 ^ 2 - 5063 + p) ∧ Nat.Prime (5063 ^ 2 + 5063 - p) :=
  ⟨7583, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5064 : ∃ p : ℕ, p.Prime ∧ 5064 < p ∧ p < 2 * 5064 ∧ Nat.Prime (5064 ^ 2 - 5064 + p) ∧ Nat.Prime (5064 ^ 2 + 5064 - p) :=
  ⟨5897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5065 : ∃ p : ℕ, p.Prime ∧ 5065 < p ∧ p < 2 * 5065 ∧ Nat.Prime (5065 ^ 2 - 5065 + p) ∧ Nat.Prime (5065 ^ 2 + 5065 - p) :=
  ⟨6277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5066 : ∃ p : ℕ, p.Prime ∧ 5066 < p ∧ p < 2 * 5066 ∧ Nat.Prime (5066 ^ 2 - 5066 + p) ∧ Nat.Prime (5066 ^ 2 + 5066 - p) :=
  ⟨6101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5067 : ∃ p : ℕ, p.Prime ∧ 5067 < p ∧ p < 2 * 5067 ∧ Nat.Prime (5067 ^ 2 - 5067 + p) ∧ Nat.Prime (5067 ^ 2 + 5067 - p) :=
  ⟨5309, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5068 : ∃ p : ℕ, p.Prime ∧ 5068 < p ∧ p < 2 * 5068 ∧ Nat.Prime (5068 ^ 2 - 5068 + p) ∧ Nat.Prime (5068 ^ 2 + 5068 - p) :=
  ⟨5101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5069 : ∃ p : ℕ, p.Prime ∧ 5069 < p ∧ p < 2 * 5069 ∧ Nat.Prime (5069 ^ 2 - 5069 + p) ∧ Nat.Prime (5069 ^ 2 + 5069 - p) :=
  ⟨5261, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5070 : ∃ p : ℕ, p.Prime ∧ 5070 < p ∧ p < 2 * 5070 ∧ Nat.Prime (5070 ^ 2 - 5070 + p) ∧ Nat.Prime (5070 ^ 2 + 5070 - p) :=
  ⟨5233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5071 : ∃ p : ℕ, p.Prime ∧ 5071 < p ∧ p < 2 * 5071 ∧ Nat.Prime (5071 ^ 2 - 5071 + p) ∧ Nat.Prime (5071 ^ 2 + 5071 - p) :=
  ⟨5323, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5072 : ∃ p : ℕ, p.Prime ∧ 5072 < p ∧ p < 2 * 5072 ∧ Nat.Prime (5072 ^ 2 - 5072 + p) ∧ Nat.Prime (5072 ^ 2 + 5072 - p) :=
  ⟨5639, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5073 : ∃ p : ℕ, p.Prime ∧ 5073 < p ∧ p < 2 * 5073 ∧ Nat.Prime (5073 ^ 2 - 5073 + p) ∧ Nat.Prime (5073 ^ 2 + 5073 - p) :=
  ⟨5171, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5074 : ∃ p : ℕ, p.Prime ∧ 5074 < p ∧ p < 2 * 5074 ∧ Nat.Prime (5074 ^ 2 - 5074 + p) ∧ Nat.Prime (5074 ^ 2 + 5074 - p) :=
  ⟨5107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5075 : ∃ p : ℕ, p.Prime ∧ 5075 < p ∧ p < 2 * 5075 ∧ Nat.Prime (5075 ^ 2 - 5075 + p) ∧ Nat.Prime (5075 ^ 2 + 5075 - p) :=
  ⟨5501, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5076 : ∃ p : ℕ, p.Prime ∧ 5076 < p ∧ p < 2 * 5076 ∧ Nat.Prime (5076 ^ 2 - 5076 + p) ∧ Nat.Prime (5076 ^ 2 + 5076 - p) :=
  ⟨5153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5077 : ∃ p : ℕ, p.Prime ∧ 5077 < p ∧ p < 2 * 5077 ∧ Nat.Prime (5077 ^ 2 - 5077 + p) ∧ Nat.Prime (5077 ^ 2 + 5077 - p) :=
  ⟨5209, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5078 : ∃ p : ℕ, p.Prime ∧ 5078 < p ∧ p < 2 * 5078 ∧ Nat.Prime (5078 ^ 2 - 5078 + p) ∧ Nat.Prime (5078 ^ 2 + 5078 - p) :=
  ⟨6521, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5079 : ∃ p : ℕ, p.Prime ∧ 5079 < p ∧ p < 2 * 5079 ∧ Nat.Prime (5079 ^ 2 - 5079 + p) ∧ Nat.Prime (5079 ^ 2 + 5079 - p) :=
  ⟨5087, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5080 : ∃ p : ℕ, p.Prime ∧ 5080 < p ∧ p < 2 * 5080 ∧ Nat.Prime (5080 ^ 2 - 5080 + p) ∧ Nat.Prime (5080 ^ 2 + 5080 - p) :=
  ⟨5101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5081 : ∃ p : ℕ, p.Prime ∧ 5081 < p ∧ p < 2 * 5081 ∧ Nat.Prime (5081 ^ 2 - 5081 + p) ∧ Nat.Prime (5081 ^ 2 + 5081 - p) :=
  ⟨5099, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5082 : ∃ p : ℕ, p.Prime ∧ 5082 < p ∧ p < 2 * 5082 ∧ Nat.Prime (5082 ^ 2 - 5082 + p) ∧ Nat.Prime (5082 ^ 2 + 5082 - p) :=
  ⟨5407, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5083 : ∃ p : ℕ, p.Prime ∧ 5083 < p ∧ p < 2 * 5083 ∧ Nat.Prime (5083 ^ 2 - 5083 + p) ∧ Nat.Prime (5083 ^ 2 + 5083 - p) :=
  ⟨5503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5084 : ∃ p : ℕ, p.Prime ∧ 5084 < p ∧ p < 2 * 5084 ∧ Nat.Prime (5084 ^ 2 - 5084 + p) ∧ Nat.Prime (5084 ^ 2 + 5084 - p) :=
  ⟨5147, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5085 : ∃ p : ℕ, p.Prime ∧ 5085 < p ∧ p < 2 * 5085 ∧ Nat.Prime (5085 ^ 2 - 5085 + p) ∧ Nat.Prime (5085 ^ 2 + 5085 - p) :=
  ⟨5827, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5086 : ∃ p : ℕ, p.Prime ∧ 5086 < p ∧ p < 2 * 5086 ∧ Nat.Prime (5086 ^ 2 - 5086 + p) ∧ Nat.Prime (5086 ^ 2 + 5086 - p) :=
  ⟨6121, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5087 : ∃ p : ℕ, p.Prime ∧ 5087 < p ∧ p < 2 * 5087 ∧ Nat.Prime (5087 ^ 2 - 5087 + p) ∧ Nat.Prime (5087 ^ 2 + 5087 - p) :=
  ⟨5417, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5088 : ∃ p : ℕ, p.Prime ∧ 5088 < p ∧ p < 2 * 5088 ∧ Nat.Prime (5088 ^ 2 - 5088 + p) ∧ Nat.Prime (5088 ^ 2 + 5088 - p) :=
  ⟨5501, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5089 : ∃ p : ℕ, p.Prime ∧ 5089 < p ∧ p < 2 * 5089 ∧ Nat.Prime (5089 ^ 2 - 5089 + p) ∧ Nat.Prime (5089 ^ 2 + 5089 - p) :=
  ⟨5197, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5090 : ∃ p : ℕ, p.Prime ∧ 5090 < p ∧ p < 2 * 5090 ∧ Nat.Prime (5090 ^ 2 - 5090 + p) ∧ Nat.Prime (5090 ^ 2 + 5090 - p) :=
  ⟨5801, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5091 : ∃ p : ℕ, p.Prime ∧ 5091 < p ∧ p < 2 * 5091 ∧ Nat.Prime (5091 ^ 2 - 5091 + p) ∧ Nat.Prime (5091 ^ 2 + 5091 - p) :=
  ⟨5309, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5092 : ∃ p : ℕ, p.Prime ∧ 5092 < p ∧ p < 2 * 5092 ∧ Nat.Prime (5092 ^ 2 - 5092 + p) ∧ Nat.Prime (5092 ^ 2 + 5092 - p) :=
  ⟨5749, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5093 : ∃ p : ℕ, p.Prime ∧ 5093 < p ∧ p < 2 * 5093 ∧ Nat.Prime (5093 ^ 2 - 5093 + p) ∧ Nat.Prime (5093 ^ 2 + 5093 - p) :=
  ⟨5351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5094 : ∃ p : ℕ, p.Prime ∧ 5094 < p ∧ p < 2 * 5094 ∧ Nat.Prime (5094 ^ 2 - 5094 + p) ∧ Nat.Prime (5094 ^ 2 + 5094 - p) :=
  ⟨5591, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5095 : ∃ p : ℕ, p.Prime ∧ 5095 < p ∧ p < 2 * 5095 ∧ Nat.Prime (5095 ^ 2 - 5095 + p) ∧ Nat.Prime (5095 ^ 2 + 5095 - p) :=
  ⟨5581, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5096 : ∃ p : ℕ, p.Prime ∧ 5096 < p ∧ p < 2 * 5096 ∧ Nat.Prime (5096 ^ 2 - 5096 + p) ∧ Nat.Prime (5096 ^ 2 + 5096 - p) :=
  ⟨5309, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5097 : ∃ p : ℕ, p.Prime ∧ 5097 < p ∧ p < 2 * 5097 ∧ Nat.Prime (5097 ^ 2 - 5097 + p) ∧ Nat.Prime (5097 ^ 2 + 5097 - p) :=
  ⟨5237, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5098 : ∃ p : ℕ, p.Prime ∧ 5098 < p ∧ p < 2 * 5098 ∧ Nat.Prime (5098 ^ 2 - 5098 + p) ∧ Nat.Prime (5098 ^ 2 + 5098 - p) :=
  ⟨5923, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5099 : ∃ p : ℕ, p.Prime ∧ 5099 < p ∧ p < 2 * 5099 ∧ Nat.Prime (5099 ^ 2 - 5099 + p) ∧ Nat.Prime (5099 ^ 2 + 5099 - p) :=
  ⟨5189, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5100 : ∃ p : ℕ, p.Prime ∧ 5100 < p ∧ p < 2 * 5100 ∧ Nat.Prime (5100 ^ 2 - 5100 + p) ∧ Nat.Prime (5100 ^ 2 + 5100 - p) :=
  ⟨5167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5101 : ∃ p : ℕ, p.Prime ∧ 5101 < p ∧ p < 2 * 5101 ∧ Nat.Prime (5101 ^ 2 - 5101 + p) ∧ Nat.Prime (5101 ^ 2 + 5101 - p) :=
  ⟨5233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5102 : ∃ p : ℕ, p.Prime ∧ 5102 < p ∧ p < 2 * 5102 ∧ Nat.Prime (5102 ^ 2 - 5102 + p) ∧ Nat.Prime (5102 ^ 2 + 5102 - p) :=
  ⟨5399, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5103 : ∃ p : ℕ, p.Prime ∧ 5103 < p ∧ p < 2 * 5103 ∧ Nat.Prime (5103 ^ 2 - 5103 + p) ∧ Nat.Prime (5103 ^ 2 + 5103 - p) :=
  ⟨5651, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5104 : ∃ p : ℕ, p.Prime ∧ 5104 < p ∧ p < 2 * 5104 ∧ Nat.Prime (5104 ^ 2 - 5104 + p) ∧ Nat.Prime (5104 ^ 2 + 5104 - p) :=
  ⟨5197, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5105 : ∃ p : ℕ, p.Prime ∧ 5105 < p ∧ p < 2 * 5105 ∧ Nat.Prime (5105 ^ 2 - 5105 + p) ∧ Nat.Prime (5105 ^ 2 + 5105 - p) :=
  ⟨5261, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5106 : ∃ p : ℕ, p.Prime ∧ 5106 < p ∧ p < 2 * 5106 ∧ Nat.Prime (5106 ^ 2 - 5106 + p) ∧ Nat.Prime (5106 ^ 2 + 5106 - p) :=
  ⟨5413, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5107 : ∃ p : ℕ, p.Prime ∧ 5107 < p ∧ p < 2 * 5107 ∧ Nat.Prime (5107 ^ 2 - 5107 + p) ∧ Nat.Prime (5107 ^ 2 + 5107 - p) :=
  ⟨7057, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5108 : ∃ p : ℕ, p.Prime ∧ 5108 < p ∧ p < 2 * 5108 ∧ Nat.Prime (5108 ^ 2 - 5108 + p) ∧ Nat.Prime (5108 ^ 2 + 5108 - p) :=
  ⟨5171, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5109 : ∃ p : ℕ, p.Prime ∧ 5109 < p ∧ p < 2 * 5109 ∧ Nat.Prime (5109 ^ 2 - 5109 + p) ∧ Nat.Prime (5109 ^ 2 + 5109 - p) :=
  ⟨5441, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5110 : ∃ p : ℕ, p.Prime ∧ 5110 < p ∧ p < 2 * 5110 ∧ Nat.Prime (5110 ^ 2 - 5110 + p) ∧ Nat.Prime (5110 ^ 2 + 5110 - p) :=
  ⟨5323, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5111 : ∃ p : ℕ, p.Prime ∧ 5111 < p ∧ p < 2 * 5111 ∧ Nat.Prime (5111 ^ 2 - 5111 + p) ∧ Nat.Prime (5111 ^ 2 + 5111 - p) :=
  ⟨5261, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5112 : ∃ p : ℕ, p.Prime ∧ 5112 < p ∧ p < 2 * 5112 ∧ Nat.Prime (5112 ^ 2 - 5112 + p) ∧ Nat.Prime (5112 ^ 2 + 5112 - p) :=
  ⟨5197, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5113 : ∃ p : ℕ, p.Prime ∧ 5113 < p ∧ p < 2 * 5113 ∧ Nat.Prime (5113 ^ 2 - 5113 + p) ∧ Nat.Prime (5113 ^ 2 + 5113 - p) :=
  ⟨6073, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5114 : ∃ p : ℕ, p.Prime ∧ 5114 < p ∧ p < 2 * 5114 ∧ Nat.Prime (5114 ^ 2 - 5114 + p) ∧ Nat.Prime (5114 ^ 2 + 5114 - p) :=
  ⟨5279, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5115 : ∃ p : ℕ, p.Prime ∧ 5115 < p ∧ p < 2 * 5115 ∧ Nat.Prime (5115 ^ 2 - 5115 + p) ∧ Nat.Prime (5115 ^ 2 + 5115 - p) :=
  ⟨5477, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5116 : ∃ p : ℕ, p.Prime ∧ 5116 < p ∧ p < 2 * 5116 ∧ Nat.Prime (5116 ^ 2 - 5116 + p) ∧ Nat.Prime (5116 ^ 2 + 5116 - p) :=
  ⟨5413, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5117 : ∃ p : ℕ, p.Prime ∧ 5117 < p ∧ p < 2 * 5117 ∧ Nat.Prime (5117 ^ 2 - 5117 + p) ∧ Nat.Prime (5117 ^ 2 + 5117 - p) :=
  ⟨5147, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5118 : ∃ p : ℕ, p.Prime ∧ 5118 < p ∧ p < 2 * 5118 ∧ Nat.Prime (5118 ^ 2 - 5118 + p) ∧ Nat.Prime (5118 ^ 2 + 5118 - p) :=
  ⟨5591, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5119 : ∃ p : ℕ, p.Prime ∧ 5119 < p ∧ p < 2 * 5119 ∧ Nat.Prime (5119 ^ 2 - 5119 + p) ∧ Nat.Prime (5119 ^ 2 + 5119 - p) :=
  ⟨5407, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5120 : ∃ p : ℕ, p.Prime ∧ 5120 < p ∧ p < 2 * 5120 ∧ Nat.Prime (5120 ^ 2 - 5120 + p) ∧ Nat.Prime (5120 ^ 2 + 5120 - p) :=
  ⟨5351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5121 : ∃ p : ℕ, p.Prime ∧ 5121 < p ∧ p < 2 * 5121 ∧ Nat.Prime (5121 ^ 2 - 5121 + p) ∧ Nat.Prime (5121 ^ 2 + 5121 - p) :=
  ⟨5153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5122 : ∃ p : ℕ, p.Prime ∧ 5122 < p ∧ p < 2 * 5122 ∧ Nat.Prime (5122 ^ 2 - 5122 + p) ∧ Nat.Prime (5122 ^ 2 + 5122 - p) :=
  ⟨5857, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5123 : ∃ p : ℕ, p.Prime ∧ 5123 < p ∧ p < 2 * 5123 ∧ Nat.Prime (5123 ^ 2 - 5123 + p) ∧ Nat.Prime (5123 ^ 2 + 5123 - p) :=
  ⟨8273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5124 : ∃ p : ℕ, p.Prime ∧ 5124 < p ∧ p < 2 * 5124 ∧ Nat.Prime (5124 ^ 2 - 5124 + p) ∧ Nat.Prime (5124 ^ 2 + 5124 - p) :=
  ⟨5231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5125 : ∃ p : ℕ, p.Prime ∧ 5125 < p ∧ p < 2 * 5125 ∧ Nat.Prime (5125 ^ 2 - 5125 + p) ∧ Nat.Prime (5125 ^ 2 + 5125 - p) :=
  ⟨5281, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5126 : ∃ p : ℕ, p.Prime ∧ 5126 < p ∧ p < 2 * 5126 ∧ Nat.Prime (5126 ^ 2 - 5126 + p) ∧ Nat.Prime (5126 ^ 2 + 5126 - p) :=
  ⟨5231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5127 : ∃ p : ℕ, p.Prime ∧ 5127 < p ∧ p < 2 * 5127 ∧ Nat.Prime (5127 ^ 2 - 5127 + p) ∧ Nat.Prime (5127 ^ 2 + 5127 - p) :=
  ⟨6379, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5128 : ∃ p : ℕ, p.Prime ∧ 5128 < p ∧ p < 2 * 5128 ∧ Nat.Prime (5128 ^ 2 - 5128 + p) ∧ Nat.Prime (5128 ^ 2 + 5128 - p) :=
  ⟨5323, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5129 : ∃ p : ℕ, p.Prime ∧ 5129 < p ∧ p < 2 * 5129 ∧ Nat.Prime (5129 ^ 2 - 5129 + p) ∧ Nat.Prime (5129 ^ 2 + 5129 - p) :=
  ⟨5297, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5130 : ∃ p : ℕ, p.Prime ∧ 5130 < p ∧ p < 2 * 5130 ∧ Nat.Prime (5130 ^ 2 - 5130 + p) ∧ Nat.Prime (5130 ^ 2 + 5130 - p) :=
  ⟨5281, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5131 : ∃ p : ℕ, p.Prime ∧ 5131 < p ∧ p < 2 * 5131 ∧ Nat.Prime (5131 ^ 2 - 5131 + p) ∧ Nat.Prime (5131 ^ 2 + 5131 - p) :=
  ⟨5179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5132 : ∃ p : ℕ, p.Prime ∧ 5132 < p ∧ p < 2 * 5132 ∧ Nat.Prime (5132 ^ 2 - 5132 + p) ∧ Nat.Prime (5132 ^ 2 + 5132 - p) :=
  ⟨5309, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5133 : ∃ p : ℕ, p.Prime ∧ 5133 < p ∧ p < 2 * 5133 ∧ Nat.Prime (5133 ^ 2 - 5133 + p) ∧ Nat.Prime (5133 ^ 2 + 5133 - p) :=
  ⟨5483, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5134 : ∃ p : ℕ, p.Prime ∧ 5134 < p ∧ p < 2 * 5134 ∧ Nat.Prime (5134 ^ 2 - 5134 + p) ∧ Nat.Prime (5134 ^ 2 + 5134 - p) :=
  ⟨5347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5135 : ∃ p : ℕ, p.Prime ∧ 5135 < p ∧ p < 2 * 5135 ∧ Nat.Prime (5135 ^ 2 - 5135 + p) ∧ Nat.Prime (5135 ^ 2 + 5135 - p) :=
  ⟨5393, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5136 : ∃ p : ℕ, p.Prime ∧ 5136 < p ∧ p < 2 * 5136 ∧ Nat.Prime (5136 ^ 2 - 5136 + p) ∧ Nat.Prime (5136 ^ 2 + 5136 - p) :=
  ⟨5171, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5137 : ∃ p : ℕ, p.Prime ∧ 5137 < p ∧ p < 2 * 5137 ∧ Nat.Prime (5137 ^ 2 - 5137 + p) ∧ Nat.Prime (5137 ^ 2 + 5137 - p) :=
  ⟨5779, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5138 : ∃ p : ℕ, p.Prime ∧ 5138 < p ∧ p < 2 * 5138 ∧ Nat.Prime (5138 ^ 2 - 5138 + p) ∧ Nat.Prime (5138 ^ 2 + 5138 - p) :=
  ⟨5153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5139 : ∃ p : ℕ, p.Prime ∧ 5139 < p ∧ p < 2 * 5139 ∧ Nat.Prime (5139 ^ 2 - 5139 + p) ∧ Nat.Prime (5139 ^ 2 + 5139 - p) :=
  ⟨5261, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5140 : ∃ p : ℕ, p.Prime ∧ 5140 < p ∧ p < 2 * 5140 ∧ Nat.Prime (5140 ^ 2 - 5140 + p) ∧ Nat.Prime (5140 ^ 2 + 5140 - p) :=
  ⟨5419, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5141 : ∃ p : ℕ, p.Prime ∧ 5141 < p ∧ p < 2 * 5141 ∧ Nat.Prime (5141 ^ 2 - 5141 + p) ∧ Nat.Prime (5141 ^ 2 + 5141 - p) :=
  ⟨5303, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5142 : ∃ p : ℕ, p.Prime ∧ 5142 < p ∧ p < 2 * 5142 ∧ Nat.Prime (5142 ^ 2 - 5142 + p) ∧ Nat.Prime (5142 ^ 2 + 5142 - p) :=
  ⟨6269, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5143 : ∃ p : ℕ, p.Prime ∧ 5143 < p ∧ p < 2 * 5143 ∧ Nat.Prime (5143 ^ 2 - 5143 + p) ∧ Nat.Prime (5143 ^ 2 + 5143 - p) :=
  ⟨5953, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5144 : ∃ p : ℕ, p.Prime ∧ 5144 < p ∧ p < 2 * 5144 ∧ Nat.Prime (5144 ^ 2 - 5144 + p) ∧ Nat.Prime (5144 ^ 2 + 5144 - p) :=
  ⟨5987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5145 : ∃ p : ℕ, p.Prime ∧ 5145 < p ∧ p < 2 * 5145 ∧ Nat.Prime (5145 ^ 2 - 5145 + p) ∧ Nat.Prime (5145 ^ 2 + 5145 - p) :=
  ⟨5153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5146 : ∃ p : ℕ, p.Prime ∧ 5146 < p ∧ p < 2 * 5146 ∧ Nat.Prime (5146 ^ 2 - 5146 + p) ∧ Nat.Prime (5146 ^ 2 + 5146 - p) :=
  ⟨5503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5147 : ∃ p : ℕ, p.Prime ∧ 5147 < p ∧ p < 2 * 5147 ∧ Nat.Prime (5147 ^ 2 - 5147 + p) ∧ Nat.Prime (5147 ^ 2 + 5147 - p) :=
  ⟨5309, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5148 : ∃ p : ℕ, p.Prime ∧ 5148 < p ∧ p < 2 * 5148 ∧ Nat.Prime (5148 ^ 2 - 5148 + p) ∧ Nat.Prime (5148 ^ 2 + 5148 - p) :=
  ⟨5281, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5149 : ∃ p : ℕ, p.Prime ∧ 5149 < p ∧ p < 2 * 5149 ∧ Nat.Prime (5149 ^ 2 - 5149 + p) ∧ Nat.Prime (5149 ^ 2 + 5149 - p) :=
  ⟨6091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5150 : ∃ p : ℕ, p.Prime ∧ 5150 < p ∧ p < 2 * 5150 ∧ Nat.Prime (5150 ^ 2 - 5150 + p) ∧ Nat.Prime (5150 ^ 2 + 5150 - p) :=
  ⟨7283, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5151 : ∃ p : ℕ, p.Prime ∧ 5151 < p ∧ p < 2 * 5151 ∧ Nat.Prime (5151 ^ 2 - 5151 + p) ∧ Nat.Prime (5151 ^ 2 + 5151 - p) :=
  ⟨5273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5152 : ∃ p : ℕ, p.Prime ∧ 5152 < p ∧ p < 2 * 5152 ∧ Nat.Prime (5152 ^ 2 - 5152 + p) ∧ Nat.Prime (5152 ^ 2 + 5152 - p) :=
  ⟨6217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5153 : ∃ p : ℕ, p.Prime ∧ 5153 < p ∧ p < 2 * 5153 ∧ Nat.Prime (5153 ^ 2 - 5153 + p) ∧ Nat.Prime (5153 ^ 2 + 5153 - p) :=
  ⟨5261, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5154 : ∃ p : ℕ, p.Prime ∧ 5154 < p ∧ p < 2 * 5154 ∧ Nat.Prime (5154 ^ 2 - 5154 + p) ∧ Nat.Prime (5154 ^ 2 + 5154 - p) :=
  ⟨5237, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5155 : ∃ p : ℕ, p.Prime ∧ 5155 < p ∧ p < 2 * 5155 ∧ Nat.Prime (5155 ^ 2 - 5155 + p) ∧ Nat.Prime (5155 ^ 2 + 5155 - p) :=
  ⟨5527, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5156 : ∃ p : ℕ, p.Prime ∧ 5156 < p ∧ p < 2 * 5156 ∧ Nat.Prime (5156 ^ 2 - 5156 + p) ∧ Nat.Prime (5156 ^ 2 + 5156 - p) :=
  ⟨5849, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5157 : ∃ p : ℕ, p.Prime ∧ 5157 < p ∧ p < 2 * 5157 ∧ Nat.Prime (5157 ^ 2 - 5157 + p) ∧ Nat.Prime (5157 ^ 2 + 5157 - p) :=
  ⟨5387, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5158 : ∃ p : ℕ, p.Prime ∧ 5158 < p ∧ p < 2 * 5158 ∧ Nat.Prime (5158 ^ 2 - 5158 + p) ∧ Nat.Prime (5158 ^ 2 + 5158 - p) :=
  ⟨5233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5159 : ∃ p : ℕ, p.Prime ∧ 5159 < p ∧ p < 2 * 5159 ∧ Nat.Prime (5159 ^ 2 - 5159 + p) ∧ Nat.Prime (5159 ^ 2 + 5159 - p) :=
  ⟨5381, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5160 : ∃ p : ℕ, p.Prime ∧ 5160 < p ∧ p < 2 * 5160 ∧ Nat.Prime (5160 ^ 2 - 5160 + p) ∧ Nat.Prime (5160 ^ 2 + 5160 - p) :=
  ⟨5197, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5161 : ∃ p : ℕ, p.Prime ∧ 5161 < p ∧ p < 2 * 5161 ∧ Nat.Prime (5161 ^ 2 - 5161 + p) ∧ Nat.Prime (5161 ^ 2 + 5161 - p) :=
  ⟨5569, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5162 : ∃ p : ℕ, p.Prime ∧ 5162 < p ∧ p < 2 * 5162 ∧ Nat.Prime (5162 ^ 2 - 5162 + p) ∧ Nat.Prime (5162 ^ 2 + 5162 - p) :=
  ⟨5477, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5163 : ∃ p : ℕ, p.Prime ∧ 5163 < p ∧ p < 2 * 5163 ∧ Nat.Prime (5163 ^ 2 - 5163 + p) ∧ Nat.Prime (5163 ^ 2 + 5163 - p) :=
  ⟨5351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5164 : ∃ p : ℕ, p.Prime ∧ 5164 < p ∧ p < 2 * 5164 ∧ Nat.Prime (5164 ^ 2 - 5164 + p) ∧ Nat.Prime (5164 ^ 2 + 5164 - p) :=
  ⟨5869, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5165 : ∃ p : ℕ, p.Prime ∧ 5165 < p ∧ p < 2 * 5165 ∧ Nat.Prime (5165 ^ 2 - 5165 + p) ∧ Nat.Prime (5165 ^ 2 + 5165 - p) :=
  ⟨5639, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5166 : ∃ p : ℕ, p.Prime ∧ 5166 < p ∧ p < 2 * 5166 ∧ Nat.Prime (5166 ^ 2 - 5166 + p) ∧ Nat.Prime (5166 ^ 2 + 5166 - p) :=
  ⟨5233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5167 : ∃ p : ℕ, p.Prime ∧ 5167 < p ∧ p < 2 * 5167 ∧ Nat.Prime (5167 ^ 2 - 5167 + p) ∧ Nat.Prime (5167 ^ 2 + 5167 - p) :=
  ⟨5179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5168 : ∃ p : ℕ, p.Prime ∧ 5168 < p ∧ p < 2 * 5168 ∧ Nat.Prime (5168 ^ 2 - 5168 + p) ∧ Nat.Prime (5168 ^ 2 + 5168 - p) :=
  ⟨5693, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5169 : ∃ p : ℕ, p.Prime ∧ 5169 < p ∧ p < 2 * 5169 ∧ Nat.Prime (5169 ^ 2 - 5169 + p) ∧ Nat.Prime (5169 ^ 2 + 5169 - p) :=
  ⟨5231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5170 : ∃ p : ℕ, p.Prime ∧ 5170 < p ∧ p < 2 * 5170 ∧ Nat.Prime (5170 ^ 2 - 5170 + p) ∧ Nat.Prime (5170 ^ 2 + 5170 - p) :=
  ⟨5779, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5171 : ∃ p : ℕ, p.Prime ∧ 5171 < p ∧ p < 2 * 5171 ∧ Nat.Prime (5171 ^ 2 - 5171 + p) ∧ Nat.Prime (5171 ^ 2 + 5171 - p) :=
  ⟨5471, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5172 : ∃ p : ℕ, p.Prime ∧ 5172 < p ∧ p < 2 * 5172 ∧ Nat.Prime (5172 ^ 2 - 5172 + p) ∧ Nat.Prime (5172 ^ 2 + 5172 - p) :=
  ⟨5639, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5173 : ∃ p : ℕ, p.Prime ∧ 5173 < p ∧ p < 2 * 5173 ∧ Nat.Prime (5173 ^ 2 - 5173 + p) ∧ Nat.Prime (5173 ^ 2 + 5173 - p) :=
  ⟨5581, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5174 : ∃ p : ℕ, p.Prime ∧ 5174 < p ∧ p < 2 * 5174 ∧ Nat.Prime (5174 ^ 2 - 5174 + p) ∧ Nat.Prime (5174 ^ 2 + 5174 - p) :=
  ⟨5507, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5175 : ∃ p : ℕ, p.Prime ∧ 5175 < p ∧ p < 2 * 5175 ∧ Nat.Prime (5175 ^ 2 - 5175 + p) ∧ Nat.Prime (5175 ^ 2 + 5175 - p) :=
  ⟨5351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5176 : ∃ p : ℕ, p.Prime ∧ 5176 < p ∧ p < 2 * 5176 ∧ Nat.Prime (5176 ^ 2 - 5176 + p) ∧ Nat.Prime (5176 ^ 2 + 5176 - p) :=
  ⟨5953, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5177 : ∃ p : ℕ, p.Prime ∧ 5177 < p ∧ p < 2 * 5177 ∧ Nat.Prime (5177 ^ 2 - 5177 + p) ∧ Nat.Prime (5177 ^ 2 + 5177 - p) :=
  ⟨5867, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5178 : ∃ p : ℕ, p.Prime ∧ 5178 < p ∧ p < 2 * 5178 ∧ Nat.Prime (5178 ^ 2 - 5178 + p) ∧ Nat.Prime (5178 ^ 2 + 5178 - p) :=
  ⟨5711, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5179 : ∃ p : ℕ, p.Prime ∧ 5179 < p ∧ p < 2 * 5179 ∧ Nat.Prime (5179 ^ 2 - 5179 + p) ∧ Nat.Prime (5179 ^ 2 + 5179 - p) :=
  ⟨6709, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5180 : ∃ p : ℕ, p.Prime ∧ 5180 < p ∧ p < 2 * 5180 ∧ Nat.Prime (5180 ^ 2 - 5180 + p) ∧ Nat.Prime (5180 ^ 2 + 5180 - p) :=
  ⟨5231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5181 : ∃ p : ℕ, p.Prime ∧ 5181 < p ∧ p < 2 * 5181 ∧ Nat.Prime (5181 ^ 2 - 5181 + p) ∧ Nat.Prime (5181 ^ 2 + 5181 - p) :=
  ⟨5381, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5182 : ∃ p : ℕ, p.Prime ∧ 5182 < p ∧ p < 2 * 5182 ∧ Nat.Prime (5182 ^ 2 - 5182 + p) ∧ Nat.Prime (5182 ^ 2 + 5182 - p) :=
  ⟨6367, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5183 : ∃ p : ℕ, p.Prime ∧ 5183 < p ∧ p < 2 * 5183 ∧ Nat.Prime (5183 ^ 2 - 5183 + p) ∧ Nat.Prime (5183 ^ 2 + 5183 - p) :=
  ⟨5261, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5184 : ∃ p : ℕ, p.Prime ∧ 5184 < p ∧ p < 2 * 5184 ∧ Nat.Prime (5184 ^ 2 - 5184 + p) ∧ Nat.Prime (5184 ^ 2 + 5184 - p) :=
  ⟨5737, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5185 : ∃ p : ℕ, p.Prime ∧ 5185 < p ∧ p < 2 * 5185 ∧ Nat.Prime (5185 ^ 2 - 5185 + p) ∧ Nat.Prime (5185 ^ 2 + 5185 - p) :=
  ⟨5437, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5186 : ∃ p : ℕ, p.Prime ∧ 5186 < p ∧ p < 2 * 5186 ∧ Nat.Prime (5186 ^ 2 - 5186 + p) ∧ Nat.Prime (5186 ^ 2 + 5186 - p) :=
  ⟨5573, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5187 : ∃ p : ℕ, p.Prime ∧ 5187 < p ∧ p < 2 * 5187 ∧ Nat.Prime (5187 ^ 2 - 5187 + p) ∧ Nat.Prime (5187 ^ 2 + 5187 - p) :=
  ⟨5479, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5188 : ∃ p : ℕ, p.Prime ∧ 5188 < p ∧ p < 2 * 5188 ∧ Nat.Prime (5188 ^ 2 - 5188 + p) ∧ Nat.Prime (5188 ^ 2 + 5188 - p) :=
  ⟨6343, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5189 : ∃ p : ℕ, p.Prime ∧ 5189 < p ∧ p < 2 * 5189 ∧ Nat.Prime (5189 ^ 2 - 5189 + p) ∧ Nat.Prime (5189 ^ 2 + 5189 - p) :=
  ⟨5351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5190 : ∃ p : ℕ, p.Prime ∧ 5190 < p ∧ p < 2 * 5190 ∧ Nat.Prime (5190 ^ 2 - 5190 + p) ∧ Nat.Prime (5190 ^ 2 + 5190 - p) :=
  ⟨5387, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5191 : ∃ p : ℕ, p.Prime ∧ 5191 < p ∧ p < 2 * 5191 ∧ Nat.Prime (5191 ^ 2 - 5191 + p) ∧ Nat.Prime (5191 ^ 2 + 5191 - p) :=
  ⟨5323, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5192 : ∃ p : ℕ, p.Prime ∧ 5192 < p ∧ p < 2 * 5192 ∧ Nat.Prime (5192 ^ 2 - 5192 + p) ∧ Nat.Prime (5192 ^ 2 + 5192 - p) :=
  ⟨6599, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5193 : ∃ p : ℕ, p.Prime ∧ 5193 < p ∧ p < 2 * 5193 ∧ Nat.Prime (5193 ^ 2 - 5193 + p) ∧ Nat.Prime (5193 ^ 2 + 5193 - p) :=
  ⟨5303, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5194 : ∃ p : ℕ, p.Prime ∧ 5194 < p ∧ p < 2 * 5194 ∧ Nat.Prime (5194 ^ 2 - 5194 + p) ∧ Nat.Prime (5194 ^ 2 + 5194 - p) :=
  ⟨5689, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5195 : ∃ p : ℕ, p.Prime ∧ 5195 < p ∧ p < 2 * 5195 ∧ Nat.Prime (5195 ^ 2 - 5195 + p) ∧ Nat.Prime (5195 ^ 2 + 5195 - p) :=
  ⟨6269, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5196 : ∃ p : ℕ, p.Prime ∧ 5196 < p ∧ p < 2 * 5196 ∧ Nat.Prime (5196 ^ 2 - 5196 + p) ∧ Nat.Prime (5196 ^ 2 + 5196 - p) :=
  ⟨6491, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5197 : ∃ p : ℕ, p.Prime ∧ 5197 < p ∧ p < 2 * 5197 ∧ Nat.Prime (5197 ^ 2 - 5197 + p) ∧ Nat.Prime (5197 ^ 2 + 5197 - p) :=
  ⟨6079, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5198 : ∃ p : ℕ, p.Prime ∧ 5198 < p ∧ p < 2 * 5198 ∧ Nat.Prime (5198 ^ 2 - 5198 + p) ∧ Nat.Prime (5198 ^ 2 + 5198 - p) :=
  ⟨6563, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5199 : ∃ p : ℕ, p.Prime ∧ 5199 < p ∧ p < 2 * 5199 ∧ Nat.Prime (5199 ^ 2 - 5199 + p) ∧ Nat.Prime (5199 ^ 2 + 5199 - p) :=
  ⟨5351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5200 : ∃ p : ℕ, p.Prime ∧ 5200 < p ∧ p < 2 * 5200 ∧ Nat.Prime (5200 ^ 2 - 5200 + p) ∧ Nat.Prime (5200 ^ 2 + 5200 - p) :=
  ⟨5623, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_5051_5075 (n : ℕ) (hlo : 5051 ≤ n) (hhi : n ≤ 5075) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ Nat.Prime (n ^ 2 - n + p) ∧ Nat.Prime (n ^ 2 + n - p) := by
  interval_cases n
  · exact exists_5051
  · exact exists_5052
  · exact exists_5053
  · exact exists_5054
  · exact exists_5055
  · exact exists_5056
  · exact exists_5057
  · exact exists_5058
  · exact exists_5059
  · exact exists_5060
  · exact exists_5061
  · exact exists_5062
  · exact exists_5063
  · exact exists_5064
  · exact exists_5065
  · exact exists_5066
  · exact exists_5067
  · exact exists_5068
  · exact exists_5069
  · exact exists_5070
  · exact exists_5071
  · exact exists_5072
  · exact exists_5073
  · exact exists_5074
  · exact exists_5075
private theorem block_5076_5100 (n : ℕ) (hlo : 5076 ≤ n) (hhi : n ≤ 5100) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ Nat.Prime (n ^ 2 - n + p) ∧ Nat.Prime (n ^ 2 + n - p) := by
  interval_cases n
  · exact exists_5076
  · exact exists_5077
  · exact exists_5078
  · exact exists_5079
  · exact exists_5080
  · exact exists_5081
  · exact exists_5082
  · exact exists_5083
  · exact exists_5084
  · exact exists_5085
  · exact exists_5086
  · exact exists_5087
  · exact exists_5088
  · exact exists_5089
  · exact exists_5090
  · exact exists_5091
  · exact exists_5092
  · exact exists_5093
  · exact exists_5094
  · exact exists_5095
  · exact exists_5096
  · exact exists_5097
  · exact exists_5098
  · exact exists_5099
  · exact exists_5100
private theorem block_5101_5125 (n : ℕ) (hlo : 5101 ≤ n) (hhi : n ≤ 5125) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ Nat.Prime (n ^ 2 - n + p) ∧ Nat.Prime (n ^ 2 + n - p) := by
  interval_cases n
  · exact exists_5101
  · exact exists_5102
  · exact exists_5103
  · exact exists_5104
  · exact exists_5105
  · exact exists_5106
  · exact exists_5107
  · exact exists_5108
  · exact exists_5109
  · exact exists_5110
  · exact exists_5111
  · exact exists_5112
  · exact exists_5113
  · exact exists_5114
  · exact exists_5115
  · exact exists_5116
  · exact exists_5117
  · exact exists_5118
  · exact exists_5119
  · exact exists_5120
  · exact exists_5121
  · exact exists_5122
  · exact exists_5123
  · exact exists_5124
  · exact exists_5125
private theorem block_5126_5150 (n : ℕ) (hlo : 5126 ≤ n) (hhi : n ≤ 5150) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ Nat.Prime (n ^ 2 - n + p) ∧ Nat.Prime (n ^ 2 + n - p) := by
  interval_cases n
  · exact exists_5126
  · exact exists_5127
  · exact exists_5128
  · exact exists_5129
  · exact exists_5130
  · exact exists_5131
  · exact exists_5132
  · exact exists_5133
  · exact exists_5134
  · exact exists_5135
  · exact exists_5136
  · exact exists_5137
  · exact exists_5138
  · exact exists_5139
  · exact exists_5140
  · exact exists_5141
  · exact exists_5142
  · exact exists_5143
  · exact exists_5144
  · exact exists_5145
  · exact exists_5146
  · exact exists_5147
  · exact exists_5148
  · exact exists_5149
  · exact exists_5150
private theorem block_5151_5175 (n : ℕ) (hlo : 5151 ≤ n) (hhi : n ≤ 5175) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ Nat.Prime (n ^ 2 - n + p) ∧ Nat.Prime (n ^ 2 + n - p) := by
  interval_cases n
  · exact exists_5151
  · exact exists_5152
  · exact exists_5153
  · exact exists_5154
  · exact exists_5155
  · exact exists_5156
  · exact exists_5157
  · exact exists_5158
  · exact exists_5159
  · exact exists_5160
  · exact exists_5161
  · exact exists_5162
  · exact exists_5163
  · exact exists_5164
  · exact exists_5165
  · exact exists_5166
  · exact exists_5167
  · exact exists_5168
  · exact exists_5169
  · exact exists_5170
  · exact exists_5171
  · exact exists_5172
  · exact exists_5173
  · exact exists_5174
  · exact exists_5175
private theorem block_5176_5200 (n : ℕ) (hlo : 5176 ≤ n) (hhi : n ≤ 5200) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ Nat.Prime (n ^ 2 - n + p) ∧ Nat.Prime (n ^ 2 + n - p) := by
  interval_cases n
  · exact exists_5176
  · exact exists_5177
  · exact exists_5178
  · exact exists_5179
  · exact exists_5180
  · exact exists_5181
  · exact exists_5182
  · exact exists_5183
  · exact exists_5184
  · exact exists_5185
  · exact exists_5186
  · exact exists_5187
  · exact exists_5188
  · exact exists_5189
  · exact exists_5190
  · exact exists_5191
  · exact exists_5192
  · exact exists_5193
  · exact exists_5194
  · exact exists_5195
  · exact exists_5196
  · exact exists_5197
  · exact exists_5198
  · exact exists_5199
  · exact exists_5200

private theorem of_range (n : ℕ) (hlo : 5051 ≤ n) (hN : n ≤ 5200) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ Nat.Prime (n ^ 2 - n + p) ∧ Nat.Prime (n ^ 2 + n - p) := by
  rcases Nat.lt_or_ge n 5076 with h5076 | h5076
  · exact block_5051_5075 n hlo (Nat.lt_succ_iff.mp h5076)
  rcases Nat.lt_or_ge n 5101 with h5101 | h5101
  · exact block_5076_5100 n h5076 (Nat.lt_succ_iff.mp h5101)
  rcases Nat.lt_or_ge n 5126 with h5126 | h5126
  · exact block_5101_5125 n h5101 (Nat.lt_succ_iff.mp h5126)
  rcases Nat.lt_or_ge n 5151 with h5151 | h5151
  · exact block_5126_5150 n h5126 (Nat.lt_succ_iff.mp h5151)
  rcases Nat.lt_or_ge n 5176 with h5176 | h5176
  · exact block_5151_5175 n h5151 (Nat.lt_succ_iff.mp h5176)
  exact block_5176_5200 n h5176 hN

def H1 : Prop := ∀ n : ℕ, 5050 < n → n ≤ 5200 → ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ Nat.Prime (n ^ 2 - n + p) ∧ Nat.Prime (n ^ 2 + n - p)

def H2 : Prop := ∀ n : ℕ, 5200 < n → ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ Nat.Prime (n ^ 2 - n + p) ∧ Nat.Prime (n ^ 2 + n - p)

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 5051 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_OeisA219023_conjecture_2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 5200
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_OeisA219023_conjecture_2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
