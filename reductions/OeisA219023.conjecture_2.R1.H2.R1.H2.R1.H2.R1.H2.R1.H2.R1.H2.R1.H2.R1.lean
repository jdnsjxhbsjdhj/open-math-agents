import OMAReductions.R_OeisA219023_conjecture_2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of OeisA219023.conjecture_2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 5350 (cases in [5201, 5350]). -/

namespace OMA.R_OeisA219023_conjecture_2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_5201 : ∃ p : ℕ, p.Prime ∧ 5201 < p ∧ p < 2 * 5201 ∧ Nat.Prime (5201 ^ 2 - 5201 + p) ∧ Nat.Prime (5201 ^ 2 + 5201 - p) :=
  ⟨5669, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5202 : ∃ p : ℕ, p.Prime ∧ 5202 < p ∧ p < 2 * 5202 ∧ Nat.Prime (5202 ^ 2 - 5202 + p) ∧ Nat.Prime (5202 ^ 2 + 5202 - p) :=
  ⟨5437, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5203 : ∃ p : ℕ, p.Prime ∧ 5203 < p ∧ p < 2 * 5203 ∧ Nat.Prime (5203 ^ 2 - 5203 + p) ∧ Nat.Prime (5203 ^ 2 + 5203 - p) :=
  ⟨5413, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5204 : ∃ p : ℕ, p.Prime ∧ 5204 < p ∧ p < 2 * 5204 ∧ Nat.Prime (5204 ^ 2 - 5204 + p) ∧ Nat.Prime (5204 ^ 2 + 5204 - p) :=
  ⟨5501, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5205 : ∃ p : ℕ, p.Prime ∧ 5205 < p ∧ p < 2 * 5205 ∧ Nat.Prime (5205 ^ 2 - 5205 + p) ∧ Nat.Prime (5205 ^ 2 + 5205 - p) :=
  ⟨5279, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5206 : ∃ p : ℕ, p.Prime ∧ 5206 < p ∧ p < 2 * 5206 ∧ Nat.Prime (5206 ^ 2 - 5206 + p) ∧ Nat.Prime (5206 ^ 2 + 5206 - p) :=
  ⟨5653, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5207 : ∃ p : ℕ, p.Prime ∧ 5207 < p ∧ p < 2 * 5207 ∧ Nat.Prime (5207 ^ 2 - 5207 + p) ∧ Nat.Prime (5207 ^ 2 + 5207 - p) :=
  ⟨8387, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5208 : ∃ p : ℕ, p.Prime ∧ 5208 < p ∧ p < 2 * 5208 ∧ Nat.Prime (5208 ^ 2 - 5208 + p) ∧ Nat.Prime (5208 ^ 2 + 5208 - p) :=
  ⟨5303, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5209 : ∃ p : ℕ, p.Prime ∧ 5209 < p ∧ p < 2 * 5209 ∧ Nat.Prime (5209 ^ 2 - 5209 + p) ∧ Nat.Prime (5209 ^ 2 + 5209 - p) :=
  ⟨5647, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5210 : ∃ p : ℕ, p.Prime ∧ 5210 < p ∧ p < 2 * 5210 ∧ Nat.Prime (5210 ^ 2 - 5210 + p) ∧ Nat.Prime (5210 ^ 2 + 5210 - p) :=
  ⟨5387, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5211 : ∃ p : ℕ, p.Prime ∧ 5211 < p ∧ p < 2 * 5211 ∧ Nat.Prime (5211 ^ 2 - 5211 + p) ∧ Nat.Prime (5211 ^ 2 + 5211 - p) :=
  ⟨5273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5212 : ∃ p : ℕ, p.Prime ∧ 5212 < p ∧ p < 2 * 5212 ∧ Nat.Prime (5212 ^ 2 - 5212 + p) ∧ Nat.Prime (5212 ^ 2 + 5212 - p) :=
  ⟨6367, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5213 : ∃ p : ℕ, p.Prime ∧ 5213 < p ∧ p < 2 * 5213 ∧ Nat.Prime (5213 ^ 2 - 5213 + p) ∧ Nat.Prime (5213 ^ 2 + 5213 - p) :=
  ⟨5501, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5214 : ∃ p : ℕ, p.Prime ∧ 5214 < p ∧ p < 2 * 5214 ∧ Nat.Prime (5214 ^ 2 - 5214 + p) ∧ Nat.Prime (5214 ^ 2 + 5214 - p) :=
  ⟨5231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5215 : ∃ p : ℕ, p.Prime ∧ 5215 < p ∧ p < 2 * 5215 ∧ Nat.Prime (5215 ^ 2 - 5215 + p) ∧ Nat.Prime (5215 ^ 2 + 5215 - p) :=
  ⟨5701, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5216 : ∃ p : ℕ, p.Prime ∧ 5216 < p ∧ p < 2 * 5216 ∧ Nat.Prime (5216 ^ 2 - 5216 + p) ∧ Nat.Prime (5216 ^ 2 + 5216 - p) :=
  ⟨5279, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5217 : ∃ p : ℕ, p.Prime ∧ 5217 < p ∧ p < 2 * 5217 ∧ Nat.Prime (5217 ^ 2 - 5217 + p) ∧ Nat.Prime (5217 ^ 2 + 5217 - p) :=
  ⟨5309, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5218 : ∃ p : ℕ, p.Prime ∧ 5218 < p ∧ p < 2 * 5218 ∧ Nat.Prime (5218 ^ 2 - 5218 + p) ∧ Nat.Prime (5218 ^ 2 + 5218 - p) :=
  ⟨6793, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5219 : ∃ p : ℕ, p.Prime ∧ 5219 < p ∧ p < 2 * 5219 ∧ Nat.Prime (5219 ^ 2 - 5219 + p) ∧ Nat.Prime (5219 ^ 2 + 5219 - p) :=
  ⟨5351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5220 : ∃ p : ℕ, p.Prime ∧ 5220 < p ∧ p < 2 * 5220 ∧ Nat.Prime (5220 ^ 2 - 5220 + p) ∧ Nat.Prime (5220 ^ 2 + 5220 - p) :=
  ⟨5387, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5221 : ∃ p : ℕ, p.Prime ∧ 5221 < p ∧ p < 2 * 5221 ∧ Nat.Prime (5221 ^ 2 - 5221 + p) ∧ Nat.Prime (5221 ^ 2 + 5221 - p) :=
  ⟨5431, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5222 : ∃ p : ℕ, p.Prime ∧ 5222 < p ∧ p < 2 * 5222 ∧ Nat.Prime (5222 ^ 2 - 5222 + p) ∧ Nat.Prime (5222 ^ 2 + 5222 - p) :=
  ⟨5309, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5223 : ∃ p : ℕ, p.Prime ∧ 5223 < p ∧ p < 2 * 5223 ∧ Nat.Prime (5223 ^ 2 - 5223 + p) ∧ Nat.Prime (5223 ^ 2 + 5223 - p) :=
  ⟨5431, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5224 : ∃ p : ℕ, p.Prime ∧ 5224 < p ∧ p < 2 * 5224 ∧ Nat.Prime (5224 ^ 2 - 5224 + p) ∧ Nat.Prime (5224 ^ 2 + 5224 - p) :=
  ⟨5659, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5225 : ∃ p : ℕ, p.Prime ∧ 5225 < p ∧ p < 2 * 5225 ∧ Nat.Prime (5225 ^ 2 - 5225 + p) ∧ Nat.Prime (5225 ^ 2 + 5225 - p) :=
  ⟨5231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5226 : ∃ p : ℕ, p.Prime ∧ 5226 < p ∧ p < 2 * 5226 ∧ Nat.Prime (5226 ^ 2 - 5226 + p) ∧ Nat.Prime (5226 ^ 2 + 5226 - p) :=
  ⟨5419, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5227 : ∃ p : ℕ, p.Prime ∧ 5227 < p ∧ p < 2 * 5227 ∧ Nat.Prime (5227 ^ 2 - 5227 + p) ∧ Nat.Prime (5227 ^ 2 + 5227 - p) :=
  ⟨5689, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5228 : ∃ p : ℕ, p.Prime ∧ 5228 < p ∧ p < 2 * 5228 ∧ Nat.Prime (5228 ^ 2 - 5228 + p) ∧ Nat.Prime (5228 ^ 2 + 5228 - p) :=
  ⟨5981, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5229 : ∃ p : ℕ, p.Prime ∧ 5229 < p ∧ p < 2 * 5229 ∧ Nat.Prime (5229 ^ 2 - 5229 + p) ∧ Nat.Prime (5229 ^ 2 + 5229 - p) :=
  ⟨5387, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5230 : ∃ p : ℕ, p.Prime ∧ 5230 < p ∧ p < 2 * 5230 ∧ Nat.Prime (5230 ^ 2 - 5230 + p) ∧ Nat.Prime (5230 ^ 2 + 5230 - p) :=
  ⟨6037, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5231 : ∃ p : ℕ, p.Prime ∧ 5231 < p ∧ p < 2 * 5231 ∧ Nat.Prime (5231 ^ 2 - 5231 + p) ∧ Nat.Prime (5231 ^ 2 + 5231 - p) :=
  ⟨5351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5232 : ∃ p : ℕ, p.Prime ∧ 5232 < p ∧ p < 2 * 5232 ∧ Nat.Prime (5232 ^ 2 - 5232 + p) ∧ Nat.Prime (5232 ^ 2 + 5232 - p) :=
  ⟨5527, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5233 : ∃ p : ℕ, p.Prime ∧ 5233 < p ∧ p < 2 * 5233 ∧ Nat.Prime (5233 ^ 2 - 5233 + p) ∧ Nat.Prime (5233 ^ 2 + 5233 - p) :=
  ⟨6781, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5234 : ∃ p : ℕ, p.Prime ∧ 5234 < p ∧ p < 2 * 5234 ∧ Nat.Prime (5234 ^ 2 - 5234 + p) ∧ Nat.Prime (5234 ^ 2 + 5234 - p) :=
  ⟨6269, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5235 : ∃ p : ℕ, p.Prime ∧ 5235 < p ∧ p < 2 * 5235 ∧ Nat.Prime (5235 ^ 2 - 5235 + p) ∧ Nat.Prime (5235 ^ 2 + 5235 - p) :=
  ⟨5261, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5236 : ∃ p : ℕ, p.Prime ∧ 5236 < p ∧ p < 2 * 5236 ∧ Nat.Prime (5236 ^ 2 - 5236 + p) ∧ Nat.Prime (5236 ^ 2 + 5236 - p) :=
  ⟨5443, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5237 : ∃ p : ℕ, p.Prime ∧ 5237 < p ∧ p < 2 * 5237 ∧ Nat.Prime (5237 ^ 2 - 5237 + p) ∧ Nat.Prime (5237 ^ 2 + 5237 - p) :=
  ⟨5279, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5238 : ∃ p : ℕ, p.Prime ∧ 5238 < p ∧ p < 2 * 5238 ∧ Nat.Prime (5238 ^ 2 - 5238 + p) ∧ Nat.Prime (5238 ^ 2 + 5238 - p) :=
  ⟨5351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5239 : ∃ p : ℕ, p.Prime ∧ 5239 < p ∧ p < 2 * 5239 ∧ Nat.Prime (5239 ^ 2 - 5239 + p) ∧ Nat.Prime (5239 ^ 2 + 5239 - p) :=
  ⟨5869, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5240 : ∃ p : ℕ, p.Prime ∧ 5240 < p ∧ p < 2 * 5240 ∧ Nat.Prime (5240 ^ 2 - 5240 + p) ∧ Nat.Prime (5240 ^ 2 + 5240 - p) :=
  ⟨5639, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5241 : ∃ p : ℕ, p.Prime ∧ 5241 < p ∧ p < 2 * 5241 ∧ Nat.Prime (5241 ^ 2 - 5241 + p) ∧ Nat.Prime (5241 ^ 2 + 5241 - p) :=
  ⟨5281, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5242 : ∃ p : ℕ, p.Prime ∧ 5242 < p ∧ p < 2 * 5242 ∧ Nat.Prime (5242 ^ 2 - 5242 + p) ∧ Nat.Prime (5242 ^ 2 + 5242 - p) :=
  ⟨5347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5243 : ∃ p : ℕ, p.Prime ∧ 5243 < p ∧ p < 2 * 5243 ∧ Nat.Prime (5243 ^ 2 - 5243 + p) ∧ Nat.Prime (5243 ^ 2 + 5243 - p) :=
  ⟨5393, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5244 : ∃ p : ℕ, p.Prime ∧ 5244 < p ∧ p < 2 * 5244 ∧ Nat.Prime (5244 ^ 2 - 5244 + p) ∧ Nat.Prime (5244 ^ 2 + 5244 - p) :=
  ⟨5417, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5245 : ∃ p : ℕ, p.Prime ∧ 5245 < p ∧ p < 2 * 5245 ∧ Nat.Prime (5245 ^ 2 - 5245 + p) ∧ Nat.Prime (5245 ^ 2 + 5245 - p) :=
  ⟨5449, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5246 : ∃ p : ℕ, p.Prime ∧ 5246 < p ∧ p < 2 * 5246 ∧ Nat.Prime (5246 ^ 2 - 5246 + p) ∧ Nat.Prime (5246 ^ 2 + 5246 - p) :=
  ⟨5303, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5247 : ∃ p : ℕ, p.Prime ∧ 5247 < p ∧ p < 2 * 5247 ∧ Nat.Prime (5247 ^ 2 - 5247 + p) ∧ Nat.Prime (5247 ^ 2 + 5247 - p) :=
  ⟨5297, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5248 : ∃ p : ℕ, p.Prime ∧ 5248 < p ∧ p < 2 * 5248 ∧ Nat.Prime (5248 ^ 2 - 5248 + p) ∧ Nat.Prime (5248 ^ 2 + 5248 - p) :=
  ⟨5521, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5249 : ∃ p : ℕ, p.Prime ∧ 5249 < p ∧ p < 2 * 5249 ∧ Nat.Prime (5249 ^ 2 - 5249 + p) ∧ Nat.Prime (5249 ^ 2 + 5249 - p) :=
  ⟨6317, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5250 : ∃ p : ℕ, p.Prime ∧ 5250 < p ∧ p < 2 * 5250 ∧ Nat.Prime (5250 ^ 2 - 5250 + p) ∧ Nat.Prime (5250 ^ 2 + 5250 - p) :=
  ⟨5261, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5251 : ∃ p : ℕ, p.Prime ∧ 5251 < p ∧ p < 2 * 5251 ∧ Nat.Prime (5251 ^ 2 - 5251 + p) ∧ Nat.Prime (5251 ^ 2 + 5251 - p) :=
  ⟨5701, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5252 : ∃ p : ℕ, p.Prime ∧ 5252 < p ∧ p < 2 * 5252 ∧ Nat.Prime (5252 ^ 2 - 5252 + p) ∧ Nat.Prime (5252 ^ 2 + 5252 - p) :=
  ⟨5279, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5253 : ∃ p : ℕ, p.Prime ∧ 5253 < p ∧ p < 2 * 5253 ∧ Nat.Prime (5253 ^ 2 - 5253 + p) ∧ Nat.Prime (5253 ^ 2 + 5253 - p) :=
  ⟨5303, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5254 : ∃ p : ℕ, p.Prime ∧ 5254 < p ∧ p < 2 * 5254 ∧ Nat.Prime (5254 ^ 2 - 5254 + p) ∧ Nat.Prime (5254 ^ 2 + 5254 - p) :=
  ⟨5701, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5255 : ∃ p : ℕ, p.Prime ∧ 5255 < p ∧ p < 2 * 5255 ∧ Nat.Prime (5255 ^ 2 - 5255 + p) ∧ Nat.Prime (5255 ^ 2 + 5255 - p) :=
  ⟨5351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5256 : ∃ p : ℕ, p.Prime ∧ 5256 < p ∧ p < 2 * 5256 ∧ Nat.Prime (5256 ^ 2 - 5256 + p) ∧ Nat.Prime (5256 ^ 2 + 5256 - p) :=
  ⟨5261, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5257 : ∃ p : ℕ, p.Prime ∧ 5257 < p ∧ p < 2 * 5257 ∧ Nat.Prime (5257 ^ 2 - 5257 + p) ∧ Nat.Prime (5257 ^ 2 + 5257 - p) :=
  ⟨5689, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5258 : ∃ p : ℕ, p.Prime ∧ 5258 < p ∧ p < 2 * 5258 ∧ Nat.Prime (5258 ^ 2 - 5258 + p) ∧ Nat.Prime (5258 ^ 2 + 5258 - p) :=
  ⟨5303, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5259 : ∃ p : ℕ, p.Prime ∧ 5259 < p ∧ p < 2 * 5259 ∧ Nat.Prime (5259 ^ 2 - 5259 + p) ∧ Nat.Prime (5259 ^ 2 + 5259 - p) :=
  ⟨5569, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5260 : ∃ p : ℕ, p.Prime ∧ 5260 < p ∧ p < 2 * 5260 ∧ Nat.Prime (5260 ^ 2 - 5260 + p) ∧ Nat.Prime (5260 ^ 2 + 5260 - p) :=
  ⟨5569, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5261 : ∃ p : ℕ, p.Prime ∧ 5261 < p ∧ p < 2 * 5261 ∧ Nat.Prime (5261 ^ 2 - 5261 + p) ∧ Nat.Prime (5261 ^ 2 + 5261 - p) :=
  ⟨5519, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5262 : ∃ p : ℕ, p.Prime ∧ 5262 < p ∧ p < 2 * 5262 ∧ Nat.Prime (5262 ^ 2 - 5262 + p) ∧ Nat.Prime (5262 ^ 2 + 5262 - p) :=
  ⟨5449, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5263 : ∃ p : ℕ, p.Prime ∧ 5263 < p ∧ p < 2 * 5263 ∧ Nat.Prime (5263 ^ 2 - 5263 + p) ∧ Nat.Prime (5263 ^ 2 + 5263 - p) :=
  ⟨5323, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5264 : ∃ p : ℕ, p.Prime ∧ 5264 < p ∧ p < 2 * 5264 ∧ Nat.Prime (5264 ^ 2 - 5264 + p) ∧ Nat.Prime (5264 ^ 2 + 5264 - p) :=
  ⟨5501, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5265 : ∃ p : ℕ, p.Prime ∧ 5265 < p ∧ p < 2 * 5265 ∧ Nat.Prime (5265 ^ 2 - 5265 + p) ∧ Nat.Prime (5265 ^ 2 + 5265 - p) :=
  ⟨5323, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5266 : ∃ p : ℕ, p.Prime ∧ 5266 < p ∧ p < 2 * 5266 ∧ Nat.Prime (5266 ^ 2 - 5266 + p) ∧ Nat.Prime (5266 ^ 2 + 5266 - p) :=
  ⟨5791, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5267 : ∃ p : ℕ, p.Prime ∧ 5267 < p ∧ p < 2 * 5267 ∧ Nat.Prime (5267 ^ 2 - 5267 + p) ∧ Nat.Prime (5267 ^ 2 + 5267 - p) :=
  ⟨7907, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5268 : ∃ p : ℕ, p.Prime ∧ 5268 < p ∧ p < 2 * 5268 ∧ Nat.Prime (5268 ^ 2 - 5268 + p) ∧ Nat.Prime (5268 ^ 2 + 5268 - p) :=
  ⟨5503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5269 : ∃ p : ℕ, p.Prime ∧ 5269 < p ∧ p < 2 * 5269 ∧ Nat.Prime (5269 ^ 2 - 5269 + p) ∧ Nat.Prime (5269 ^ 2 + 5269 - p) :=
  ⟨5407, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5270 : ∃ p : ℕ, p.Prime ∧ 5270 < p ∧ p < 2 * 5270 ∧ Nat.Prime (5270 ^ 2 - 5270 + p) ∧ Nat.Prime (5270 ^ 2 + 5270 - p) :=
  ⟨5333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5271 : ∃ p : ℕ, p.Prime ∧ 5271 < p ∧ p < 2 * 5271 ∧ Nat.Prime (5271 ^ 2 - 5271 + p) ∧ Nat.Prime (5271 ^ 2 + 5271 - p) :=
  ⟨5351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5272 : ∃ p : ℕ, p.Prime ∧ 5272 < p ∧ p < 2 * 5272 ∧ Nat.Prime (5272 ^ 2 - 5272 + p) ∧ Nat.Prime (5272 ^ 2 + 5272 - p) :=
  ⟨5407, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5273 : ∃ p : ℕ, p.Prime ∧ 5273 < p ∧ p < 2 * 5273 ∧ Nat.Prime (5273 ^ 2 - 5273 + p) ∧ Nat.Prime (5273 ^ 2 + 5273 - p) :=
  ⟨6311, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5274 : ∃ p : ℕ, p.Prime ∧ 5274 < p ∧ p < 2 * 5274 ∧ Nat.Prime (5274 ^ 2 - 5274 + p) ∧ Nat.Prime (5274 ^ 2 + 5274 - p) :=
  ⟨5701, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5275 : ∃ p : ℕ, p.Prime ∧ 5275 < p ∧ p < 2 * 5275 ∧ Nat.Prime (5275 ^ 2 - 5275 + p) ∧ Nat.Prime (5275 ^ 2 + 5275 - p) :=
  ⟨5449, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5276 : ∃ p : ℕ, p.Prime ∧ 5276 < p ∧ p < 2 * 5276 ∧ Nat.Prime (5276 ^ 2 - 5276 + p) ∧ Nat.Prime (5276 ^ 2 + 5276 - p) :=
  ⟨5879, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5277 : ∃ p : ℕ, p.Prime ∧ 5277 < p ∧ p < 2 * 5277 ∧ Nat.Prime (5277 ^ 2 - 5277 + p) ∧ Nat.Prime (5277 ^ 2 + 5277 - p) :=
  ⟨5657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5278 : ∃ p : ℕ, p.Prime ∧ 5278 < p ∧ p < 2 * 5278 ∧ Nat.Prime (5278 ^ 2 - 5278 + p) ∧ Nat.Prime (5278 ^ 2 + 5278 - p) :=
  ⟨5443, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5279 : ∃ p : ℕ, p.Prime ∧ 5279 < p ∧ p < 2 * 5279 ∧ Nat.Prime (5279 ^ 2 - 5279 + p) ∧ Nat.Prime (5279 ^ 2 + 5279 - p) :=
  ⟨5807, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5280 : ∃ p : ℕ, p.Prime ∧ 5280 < p ∧ p < 2 * 5280 ∧ Nat.Prime (5280 ^ 2 - 5280 + p) ∧ Nat.Prime (5280 ^ 2 + 5280 - p) :=
  ⟨5351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5281 : ∃ p : ℕ, p.Prime ∧ 5281 < p ∧ p < 2 * 5281 ∧ Nat.Prime (5281 ^ 2 - 5281 + p) ∧ Nat.Prime (5281 ^ 2 + 5281 - p) :=
  ⟨6379, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5282 : ∃ p : ℕ, p.Prime ∧ 5282 < p ∧ p < 2 * 5282 ∧ Nat.Prime (5282 ^ 2 - 5282 + p) ∧ Nat.Prime (5282 ^ 2 + 5282 - p) :=
  ⟨5309, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5283 : ∃ p : ℕ, p.Prime ∧ 5283 < p ∧ p < 2 * 5283 ∧ Nat.Prime (5283 ^ 2 - 5283 + p) ∧ Nat.Prime (5283 ^ 2 + 5283 - p) :=
  ⟨5443, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5284 : ∃ p : ℕ, p.Prime ∧ 5284 < p ∧ p < 2 * 5284 ∧ Nat.Prime (5284 ^ 2 - 5284 + p) ∧ Nat.Prime (5284 ^ 2 + 5284 - p) :=
  ⟨5659, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5285 : ∃ p : ℕ, p.Prime ∧ 5285 < p ∧ p < 2 * 5285 ∧ Nat.Prime (5285 ^ 2 - 5285 + p) ∧ Nat.Prime (5285 ^ 2 + 5285 - p) :=
  ⟨5573, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5286 : ∃ p : ℕ, p.Prime ∧ 5286 < p ∧ p < 2 * 5286 ∧ Nat.Prime (5286 ^ 2 - 5286 + p) ∧ Nat.Prime (5286 ^ 2 + 5286 - p) :=
  ⟨5303, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5287 : ∃ p : ℕ, p.Prime ∧ 5287 < p ∧ p < 2 * 5287 ∧ Nat.Prime (5287 ^ 2 - 5287 + p) ∧ Nat.Prime (5287 ^ 2 + 5287 - p) :=
  ⟨5449, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5288 : ∃ p : ℕ, p.Prime ∧ 5288 < p ∧ p < 2 * 5288 ∧ Nat.Prime (5288 ^ 2 - 5288 + p) ∧ Nat.Prime (5288 ^ 2 + 5288 - p) :=
  ⟨5351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5289 : ∃ p : ℕ, p.Prime ∧ 5289 < p ∧ p < 2 * 5289 ∧ Nat.Prime (5289 ^ 2 - 5289 + p) ∧ Nat.Prime (5289 ^ 2 + 5289 - p) :=
  ⟨5647, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5290 : ∃ p : ℕ, p.Prime ∧ 5290 < p ∧ p < 2 * 5290 ∧ Nat.Prime (5290 ^ 2 - 5290 + p) ∧ Nat.Prime (5290 ^ 2 + 5290 - p) :=
  ⟨5557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5291 : ∃ p : ℕ, p.Prime ∧ 5291 < p ∧ p < 2 * 5291 ∧ Nat.Prime (5291 ^ 2 - 5291 + p) ∧ Nat.Prime (5291 ^ 2 + 5291 - p) :=
  ⟨5693, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5292 : ∃ p : ℕ, p.Prime ∧ 5292 < p ∧ p < 2 * 5292 ∧ Nat.Prime (5292 ^ 2 - 5292 + p) ∧ Nat.Prime (5292 ^ 2 + 5292 - p) :=
  ⟨5417, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5293 : ∃ p : ℕ, p.Prime ∧ 5293 < p ∧ p < 2 * 5293 ∧ Nat.Prime (5293 ^ 2 - 5293 + p) ∧ Nat.Prime (5293 ^ 2 + 5293 - p) :=
  ⟨5683, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5294 : ∃ p : ℕ, p.Prime ∧ 5294 < p ∧ p < 2 * 5294 ∧ Nat.Prime (5294 ^ 2 - 5294 + p) ∧ Nat.Prime (5294 ^ 2 + 5294 - p) :=
  ⟨5387, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5295 : ∃ p : ℕ, p.Prime ∧ 5295 < p ∧ p < 2 * 5295 ∧ Nat.Prime (5295 ^ 2 - 5295 + p) ∧ Nat.Prime (5295 ^ 2 + 5295 - p) :=
  ⟨5387, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5296 : ∃ p : ℕ, p.Prime ∧ 5296 < p ∧ p < 2 * 5296 ∧ Nat.Prime (5296 ^ 2 - 5296 + p) ∧ Nat.Prime (5296 ^ 2 + 5296 - p) :=
  ⟨5443, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5297 : ∃ p : ℕ, p.Prime ∧ 5297 < p ∧ p < 2 * 5297 ∧ Nat.Prime (5297 ^ 2 - 5297 + p) ∧ Nat.Prime (5297 ^ 2 + 5297 - p) :=
  ⟨5717, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5298 : ∃ p : ℕ, p.Prime ∧ 5298 < p ∧ p < 2 * 5298 ∧ Nat.Prime (5298 ^ 2 - 5298 + p) ∧ Nat.Prime (5298 ^ 2 + 5298 - p) :=
  ⟨5641, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5299 : ∃ p : ℕ, p.Prime ∧ 5299 < p ∧ p < 2 * 5299 ∧ Nat.Prime (5299 ^ 2 - 5299 + p) ∧ Nat.Prime (5299 ^ 2 + 5299 - p) :=
  ⟨5347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5300 : ∃ p : ℕ, p.Prime ∧ 5300 < p ∧ p < 2 * 5300 ∧ Nat.Prime (5300 ^ 2 - 5300 + p) ∧ Nat.Prime (5300 ^ 2 + 5300 - p) :=
  ⟨5807, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5301 : ∃ p : ℕ, p.Prime ∧ 5301 < p ∧ p < 2 * 5301 ∧ Nat.Prime (5301 ^ 2 - 5301 + p) ∧ Nat.Prime (5301 ^ 2 + 5301 - p) :=
  ⟨5303, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5302 : ∃ p : ℕ, p.Prime ∧ 5302 < p ∧ p < 2 * 5302 ∧ Nat.Prime (5302 ^ 2 - 5302 + p) ∧ Nat.Prime (5302 ^ 2 + 5302 - p) :=
  ⟨5749, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5303 : ∃ p : ℕ, p.Prime ∧ 5303 < p ∧ p < 2 * 5303 ∧ Nat.Prime (5303 ^ 2 - 5303 + p) ∧ Nat.Prime (5303 ^ 2 + 5303 - p) :=
  ⟨5351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5304 : ∃ p : ℕ, p.Prime ∧ 5304 < p ∧ p < 2 * 5304 ∧ Nat.Prime (5304 ^ 2 - 5304 + p) ∧ Nat.Prime (5304 ^ 2 + 5304 - p) :=
  ⟨5449, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5305 : ∃ p : ℕ, p.Prime ∧ 5305 < p ∧ p < 2 * 5305 ∧ Nat.Prime (5305 ^ 2 - 5305 + p) ∧ Nat.Prime (5305 ^ 2 + 5305 - p) :=
  ⟨5419, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5306 : ∃ p : ℕ, p.Prime ∧ 5306 < p ∧ p < 2 * 5306 ∧ Nat.Prime (5306 ^ 2 - 5306 + p) ∧ Nat.Prime (5306 ^ 2 + 5306 - p) :=
  ⟨5639, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5307 : ∃ p : ℕ, p.Prime ∧ 5307 < p ∧ p < 2 * 5307 ∧ Nat.Prime (5307 ^ 2 - 5307 + p) ∧ Nat.Prime (5307 ^ 2 + 5307 - p) :=
  ⟨5477, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5308 : ∃ p : ℕ, p.Prime ∧ 5308 < p ∧ p < 2 * 5308 ∧ Nat.Prime (5308 ^ 2 - 5308 + p) ∧ Nat.Prime (5308 ^ 2 + 5308 - p) :=
  ⟨5323, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5309 : ∃ p : ℕ, p.Prime ∧ 5309 < p ∧ p < 2 * 5309 ∧ Nat.Prime (5309 ^ 2 - 5309 + p) ∧ Nat.Prime (5309 ^ 2 + 5309 - p) :=
  ⟨5441, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5310 : ∃ p : ℕ, p.Prime ∧ 5310 < p ∧ p < 2 * 5310 ∧ Nat.Prime (5310 ^ 2 - 5310 + p) ∧ Nat.Prime (5310 ^ 2 + 5310 - p) :=
  ⟨5659, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5311 : ∃ p : ℕ, p.Prime ∧ 5311 < p ∧ p < 2 * 5311 ∧ Nat.Prime (5311 ^ 2 - 5311 + p) ∧ Nat.Prime (5311 ^ 2 + 5311 - p) :=
  ⟨5851, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5312 : ∃ p : ℕ, p.Prime ∧ 5312 < p ∧ p < 2 * 5312 ∧ Nat.Prime (5312 ^ 2 - 5312 + p) ∧ Nat.Prime (5312 ^ 2 + 5312 - p) :=
  ⟨6029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5313 : ∃ p : ℕ, p.Prime ∧ 5313 < p ∧ p < 2 * 5313 ∧ Nat.Prime (5313 ^ 2 - 5313 + p) ∧ Nat.Prime (5313 ^ 2 + 5313 - p) :=
  ⟨5441, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5314 : ∃ p : ℕ, p.Prime ∧ 5314 < p ∧ p < 2 * 5314 ∧ Nat.Prime (5314 ^ 2 - 5314 + p) ∧ Nat.Prime (5314 ^ 2 + 5314 - p) :=
  ⟨6577, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5315 : ∃ p : ℕ, p.Prime ∧ 5315 < p ∧ p < 2 * 5315 ∧ Nat.Prime (5315 ^ 2 - 5315 + p) ∧ Nat.Prime (5315 ^ 2 + 5315 - p) :=
  ⟨5897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5316 : ∃ p : ℕ, p.Prime ∧ 5316 < p ∧ p < 2 * 5316 ∧ Nat.Prime (5316 ^ 2 - 5316 + p) ∧ Nat.Prime (5316 ^ 2 + 5316 - p) :=
  ⟨5569, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5317 : ∃ p : ℕ, p.Prime ∧ 5317 < p ∧ p < 2 * 5317 ∧ Nat.Prime (5317 ^ 2 - 5317 + p) ∧ Nat.Prime (5317 ^ 2 + 5317 - p) :=
  ⟨5857, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5318 : ∃ p : ℕ, p.Prime ∧ 5318 < p ∧ p < 2 * 5318 ∧ Nat.Prime (5318 ^ 2 - 5318 + p) ∧ Nat.Prime (5318 ^ 2 + 5318 - p) :=
  ⟨5351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5319 : ∃ p : ℕ, p.Prime ∧ 5319 < p ∧ p < 2 * 5319 ∧ Nat.Prime (5319 ^ 2 - 5319 + p) ∧ Nat.Prime (5319 ^ 2 + 5319 - p) :=
  ⟨5387, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5320 : ∃ p : ℕ, p.Prime ∧ 5320 < p ∧ p < 2 * 5320 ∧ Nat.Prime (5320 ^ 2 - 5320 + p) ∧ Nat.Prime (5320 ^ 2 + 5320 - p) :=
  ⟨5581, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5321 : ∃ p : ℕ, p.Prime ∧ 5321 < p ∧ p < 2 * 5321 ∧ Nat.Prime (5321 ^ 2 - 5321 + p) ∧ Nat.Prime (5321 ^ 2 + 5321 - p) :=
  ⟨5471, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5322 : ∃ p : ℕ, p.Prime ∧ 5322 < p ∧ p < 2 * 5322 ∧ Nat.Prime (5322 ^ 2 - 5322 + p) ∧ Nat.Prime (5322 ^ 2 + 5322 - p) :=
  ⟨5519, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5323 : ∃ p : ℕ, p.Prime ∧ 5323 < p ∧ p < 2 * 5323 ∧ Nat.Prime (5323 ^ 2 - 5323 + p) ∧ Nat.Prime (5323 ^ 2 + 5323 - p) :=
  ⟨8053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5324 : ∃ p : ℕ, p.Prime ∧ 5324 < p ∧ p < 2 * 5324 ∧ Nat.Prime (5324 ^ 2 - 5324 + p) ∧ Nat.Prime (5324 ^ 2 + 5324 - p) :=
  ⟨5507, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5325 : ∃ p : ℕ, p.Prime ∧ 5325 < p ∧ p < 2 * 5325 ∧ Nat.Prime (5325 ^ 2 - 5325 + p) ∧ Nat.Prime (5325 ^ 2 + 5325 - p) :=
  ⟨5387, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5326 : ∃ p : ℕ, p.Prime ∧ 5326 < p ∧ p < 2 * 5326 ∧ Nat.Prime (5326 ^ 2 - 5326 + p) ∧ Nat.Prime (5326 ^ 2 + 5326 - p) :=
  ⟨5413, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5327 : ∃ p : ℕ, p.Prime ∧ 5327 < p ∧ p < 2 * 5327 ∧ Nat.Prime (5327 ^ 2 - 5327 + p) ∧ Nat.Prime (5327 ^ 2 + 5327 - p) :=
  ⟨5717, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5328 : ∃ p : ℕ, p.Prime ∧ 5328 < p ∧ p < 2 * 5328 ∧ Nat.Prime (5328 ^ 2 - 5328 + p) ∧ Nat.Prime (5328 ^ 2 + 5328 - p) :=
  ⟨5503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5329 : ∃ p : ℕ, p.Prime ∧ 5329 < p ∧ p < 2 * 5329 ∧ Nat.Prime (5329 ^ 2 - 5329 + p) ∧ Nat.Prime (5329 ^ 2 + 5329 - p) :=
  ⟨6247, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5330 : ∃ p : ℕ, p.Prime ∧ 5330 < p ∧ p < 2 * 5330 ∧ Nat.Prime (5330 ^ 2 - 5330 + p) ∧ Nat.Prime (5330 ^ 2 + 5330 - p) :=
  ⟨5897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5331 : ∃ p : ℕ, p.Prime ∧ 5331 < p ∧ p < 2 * 5331 ∧ Nat.Prime (5331 ^ 2 - 5331 + p) ∧ Nat.Prime (5331 ^ 2 + 5331 - p) :=
  ⟨5521, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5332 : ∃ p : ℕ, p.Prime ∧ 5332 < p ∧ p < 2 * 5332 ∧ Nat.Prime (5332 ^ 2 - 5332 + p) ∧ Nat.Prime (5332 ^ 2 + 5332 - p) :=
  ⟨5437, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5333 : ∃ p : ℕ, p.Prime ∧ 5333 < p ∧ p < 2 * 5333 ∧ Nat.Prime (5333 ^ 2 - 5333 + p) ∧ Nat.Prime (5333 ^ 2 + 5333 - p) :=
  ⟨6491, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5334 : ∃ p : ℕ, p.Prime ∧ 5334 < p ∧ p < 2 * 5334 ∧ Nat.Prime (5334 ^ 2 - 5334 + p) ∧ Nat.Prime (5334 ^ 2 + 5334 - p) :=
  ⟨5521, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5335 : ∃ p : ℕ, p.Prime ∧ 5335 < p ∧ p < 2 * 5335 ∧ Nat.Prime (5335 ^ 2 - 5335 + p) ∧ Nat.Prime (5335 ^ 2 + 5335 - p) :=
  ⟨5407, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5336 : ∃ p : ℕ, p.Prime ∧ 5336 < p ∧ p < 2 * 5336 ∧ Nat.Prime (5336 ^ 2 - 5336 + p) ∧ Nat.Prime (5336 ^ 2 + 5336 - p) :=
  ⟨5813, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5337 : ∃ p : ℕ, p.Prime ∧ 5337 < p ∧ p < 2 * 5337 ∧ Nat.Prime (5337 ^ 2 - 5337 + p) ∧ Nat.Prime (5337 ^ 2 + 5337 - p) :=
  ⟨5939, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5338 : ∃ p : ℕ, p.Prime ∧ 5338 < p ∧ p < 2 * 5338 ∧ Nat.Prime (5338 ^ 2 - 5338 + p) ∧ Nat.Prime (5338 ^ 2 + 5338 - p) :=
  ⟨6151, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5339 : ∃ p : ℕ, p.Prime ∧ 5339 < p ∧ p < 2 * 5339 ∧ Nat.Prime (5339 ^ 2 - 5339 + p) ∧ Nat.Prime (5339 ^ 2 + 5339 - p) :=
  ⟨5471, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5340 : ∃ p : ℕ, p.Prime ∧ 5340 < p ∧ p < 2 * 5340 ∧ Nat.Prime (5340 ^ 2 - 5340 + p) ∧ Nat.Prime (5340 ^ 2 + 5340 - p) :=
  ⟨5477, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5341 : ∃ p : ℕ, p.Prime ∧ 5341 < p ∧ p < 2 * 5341 ∧ Nat.Prime (5341 ^ 2 - 5341 + p) ∧ Nat.Prime (5341 ^ 2 + 5341 - p) :=
  ⟨7129, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5342 : ∃ p : ℕ, p.Prime ∧ 5342 < p ∧ p < 2 * 5342 ∧ Nat.Prime (5342 ^ 2 - 5342 + p) ∧ Nat.Prime (5342 ^ 2 + 5342 - p) :=
  ⟨5417, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5343 : ∃ p : ℕ, p.Prime ∧ 5343 < p ∧ p < 2 * 5343 ∧ Nat.Prime (5343 ^ 2 - 5343 + p) ∧ Nat.Prime (5343 ^ 2 + 5343 - p) :=
  ⟨5651, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5344 : ∃ p : ℕ, p.Prime ∧ 5344 < p ∧ p < 2 * 5344 ∧ Nat.Prime (5344 ^ 2 - 5344 + p) ∧ Nat.Prime (5344 ^ 2 + 5344 - p) :=
  ⟨6709, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5345 : ∃ p : ℕ, p.Prime ∧ 5345 < p ∧ p < 2 * 5345 ∧ Nat.Prime (5345 ^ 2 - 5345 + p) ∧ Nat.Prime (5345 ^ 2 + 5345 - p) :=
  ⟨5591, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5346 : ∃ p : ℕ, p.Prime ∧ 5346 < p ∧ p < 2 * 5346 ∧ Nat.Prime (5346 ^ 2 - 5346 + p) ∧ Nat.Prime (5346 ^ 2 + 5346 - p) :=
  ⟨6163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5347 : ∃ p : ℕ, p.Prime ∧ 5347 < p ∧ p < 2 * 5347 ∧ Nat.Prime (5347 ^ 2 - 5347 + p) ∧ Nat.Prime (5347 ^ 2 + 5347 - p) :=
  ⟨6199, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5348 : ∃ p : ℕ, p.Prime ∧ 5348 < p ∧ p < 2 * 5348 ∧ Nat.Prime (5348 ^ 2 - 5348 + p) ∧ Nat.Prime (5348 ^ 2 + 5348 - p) :=
  ⟨5471, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5349 : ∃ p : ℕ, p.Prime ∧ 5349 < p ∧ p < 2 * 5349 ∧ Nat.Prime (5349 ^ 2 - 5349 + p) ∧ Nat.Prime (5349 ^ 2 + 5349 - p) :=
  ⟨5839, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5350 : ∃ p : ℕ, p.Prime ∧ 5350 < p ∧ p < 2 * 5350 ∧ Nat.Prime (5350 ^ 2 - 5350 + p) ∧ Nat.Prime (5350 ^ 2 + 5350 - p) :=
  ⟨5701, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_5201_5225 (n : ℕ) (hlo : 5201 ≤ n) (hhi : n ≤ 5225) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ Nat.Prime (n ^ 2 - n + p) ∧ Nat.Prime (n ^ 2 + n - p) := by
  interval_cases n
  · exact exists_5201
  · exact exists_5202
  · exact exists_5203
  · exact exists_5204
  · exact exists_5205
  · exact exists_5206
  · exact exists_5207
  · exact exists_5208
  · exact exists_5209
  · exact exists_5210
  · exact exists_5211
  · exact exists_5212
  · exact exists_5213
  · exact exists_5214
  · exact exists_5215
  · exact exists_5216
  · exact exists_5217
  · exact exists_5218
  · exact exists_5219
  · exact exists_5220
  · exact exists_5221
  · exact exists_5222
  · exact exists_5223
  · exact exists_5224
  · exact exists_5225
private theorem block_5226_5250 (n : ℕ) (hlo : 5226 ≤ n) (hhi : n ≤ 5250) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ Nat.Prime (n ^ 2 - n + p) ∧ Nat.Prime (n ^ 2 + n - p) := by
  interval_cases n
  · exact exists_5226
  · exact exists_5227
  · exact exists_5228
  · exact exists_5229
  · exact exists_5230
  · exact exists_5231
  · exact exists_5232
  · exact exists_5233
  · exact exists_5234
  · exact exists_5235
  · exact exists_5236
  · exact exists_5237
  · exact exists_5238
  · exact exists_5239
  · exact exists_5240
  · exact exists_5241
  · exact exists_5242
  · exact exists_5243
  · exact exists_5244
  · exact exists_5245
  · exact exists_5246
  · exact exists_5247
  · exact exists_5248
  · exact exists_5249
  · exact exists_5250
private theorem block_5251_5275 (n : ℕ) (hlo : 5251 ≤ n) (hhi : n ≤ 5275) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ Nat.Prime (n ^ 2 - n + p) ∧ Nat.Prime (n ^ 2 + n - p) := by
  interval_cases n
  · exact exists_5251
  · exact exists_5252
  · exact exists_5253
  · exact exists_5254
  · exact exists_5255
  · exact exists_5256
  · exact exists_5257
  · exact exists_5258
  · exact exists_5259
  · exact exists_5260
  · exact exists_5261
  · exact exists_5262
  · exact exists_5263
  · exact exists_5264
  · exact exists_5265
  · exact exists_5266
  · exact exists_5267
  · exact exists_5268
  · exact exists_5269
  · exact exists_5270
  · exact exists_5271
  · exact exists_5272
  · exact exists_5273
  · exact exists_5274
  · exact exists_5275
private theorem block_5276_5300 (n : ℕ) (hlo : 5276 ≤ n) (hhi : n ≤ 5300) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ Nat.Prime (n ^ 2 - n + p) ∧ Nat.Prime (n ^ 2 + n - p) := by
  interval_cases n
  · exact exists_5276
  · exact exists_5277
  · exact exists_5278
  · exact exists_5279
  · exact exists_5280
  · exact exists_5281
  · exact exists_5282
  · exact exists_5283
  · exact exists_5284
  · exact exists_5285
  · exact exists_5286
  · exact exists_5287
  · exact exists_5288
  · exact exists_5289
  · exact exists_5290
  · exact exists_5291
  · exact exists_5292
  · exact exists_5293
  · exact exists_5294
  · exact exists_5295
  · exact exists_5296
  · exact exists_5297
  · exact exists_5298
  · exact exists_5299
  · exact exists_5300
private theorem block_5301_5325 (n : ℕ) (hlo : 5301 ≤ n) (hhi : n ≤ 5325) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ Nat.Prime (n ^ 2 - n + p) ∧ Nat.Prime (n ^ 2 + n - p) := by
  interval_cases n
  · exact exists_5301
  · exact exists_5302
  · exact exists_5303
  · exact exists_5304
  · exact exists_5305
  · exact exists_5306
  · exact exists_5307
  · exact exists_5308
  · exact exists_5309
  · exact exists_5310
  · exact exists_5311
  · exact exists_5312
  · exact exists_5313
  · exact exists_5314
  · exact exists_5315
  · exact exists_5316
  · exact exists_5317
  · exact exists_5318
  · exact exists_5319
  · exact exists_5320
  · exact exists_5321
  · exact exists_5322
  · exact exists_5323
  · exact exists_5324
  · exact exists_5325
private theorem block_5326_5350 (n : ℕ) (hlo : 5326 ≤ n) (hhi : n ≤ 5350) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ Nat.Prime (n ^ 2 - n + p) ∧ Nat.Prime (n ^ 2 + n - p) := by
  interval_cases n
  · exact exists_5326
  · exact exists_5327
  · exact exists_5328
  · exact exists_5329
  · exact exists_5330
  · exact exists_5331
  · exact exists_5332
  · exact exists_5333
  · exact exists_5334
  · exact exists_5335
  · exact exists_5336
  · exact exists_5337
  · exact exists_5338
  · exact exists_5339
  · exact exists_5340
  · exact exists_5341
  · exact exists_5342
  · exact exists_5343
  · exact exists_5344
  · exact exists_5345
  · exact exists_5346
  · exact exists_5347
  · exact exists_5348
  · exact exists_5349
  · exact exists_5350

private theorem of_range (n : ℕ) (hlo : 5201 ≤ n) (hN : n ≤ 5350) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ Nat.Prime (n ^ 2 - n + p) ∧ Nat.Prime (n ^ 2 + n - p) := by
  rcases Nat.lt_or_ge n 5226 with h5226 | h5226
  · exact block_5201_5225 n hlo (Nat.lt_succ_iff.mp h5226)
  rcases Nat.lt_or_ge n 5251 with h5251 | h5251
  · exact block_5226_5250 n h5226 (Nat.lt_succ_iff.mp h5251)
  rcases Nat.lt_or_ge n 5276 with h5276 | h5276
  · exact block_5251_5275 n h5251 (Nat.lt_succ_iff.mp h5276)
  rcases Nat.lt_or_ge n 5301 with h5301 | h5301
  · exact block_5276_5300 n h5276 (Nat.lt_succ_iff.mp h5301)
  rcases Nat.lt_or_ge n 5326 with h5326 | h5326
  · exact block_5301_5325 n h5301 (Nat.lt_succ_iff.mp h5326)
  exact block_5326_5350 n h5326 hN

def H1 : Prop := ∀ n : ℕ, 5200 < n → n ≤ 5350 → ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ Nat.Prime (n ^ 2 - n + p) ∧ Nat.Prime (n ^ 2 + n - p)

def H2 : Prop := ∀ n : ℕ, 5350 < n → ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ Nat.Prime (n ^ 2 - n + p) ∧ Nat.Prime (n ^ 2 + n - p)

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 5201 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_OeisA219023_conjecture_2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 5350
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_OeisA219023_conjecture_2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
