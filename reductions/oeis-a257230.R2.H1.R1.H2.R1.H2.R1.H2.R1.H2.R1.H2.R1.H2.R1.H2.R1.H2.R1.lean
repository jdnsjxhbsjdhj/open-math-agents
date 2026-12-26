import OMAReductions.R_oeis_a257230_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a257230.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at k = 2350 (cases in [2201, 2350]). -/

namespace OMA.R_oeis_a257230_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_2201 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2201^2 ∧ 2201^2 < q ∧ q-p < 2201 :=
  ⟨4842221, 4844417, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2202 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2202^2 ∧ 2202^2 < q ∧ q-p < 2202 :=
  ⟨4846679, 4848839, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2203 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2203^2 ∧ 2203^2 < q ∧ q-p < 2203 :=
  ⟨4851053, 4853243, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2204 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2204^2 ∧ 2204^2 < q ∧ q-p < 2204 :=
  ⟨4855471, 4857637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2205 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2205^2 ∧ 2205^2 < q ∧ q-p < 2205 :=
  ⟨4859837, 4862027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2206 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2206^2 ∧ 2206^2 < q ∧ q-p < 2206 :=
  ⟨4864243, 4866443, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2207 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2207^2 ∧ 2207^2 < q ∧ q-p < 2207 :=
  ⟨4868657, 4870861, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2208 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2208^2 ∧ 2208^2 < q ∧ q-p < 2208 :=
  ⟨4873091, 4875271, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2209 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2209^2 ∧ 2209^2 < q ∧ q-p < 2209 :=
  ⟨4877489, 4879687, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2210 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2210^2 ∧ 2210^2 < q ∧ q-p < 2210 :=
  ⟨4881901, 4884101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2211 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2211^2 ∧ 2211^2 < q ∧ q-p < 2211 :=
  ⟨4886317, 4888523, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2212 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2212^2 ∧ 2212^2 < q ∧ q-p < 2212 :=
  ⟨4890779, 4892977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2213 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2213^2 ∧ 2213^2 < q ∧ q-p < 2213 :=
  ⟨4895173, 4897379, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2214 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2214^2 ∧ 2214^2 < q ∧ q-p < 2214 :=
  ⟨4899593, 4901801, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2215 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2215^2 ∧ 2215^2 < q ∧ q-p < 2215 :=
  ⟨4904023, 4906229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2216 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2216^2 ∧ 2216^2 < q ∧ q-p < 2216 :=
  ⟨4908451, 4910663, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2217 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2217^2 ∧ 2217^2 < q ∧ q-p < 2217 :=
  ⟨4912891, 4915093, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2218 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2218^2 ∧ 2218^2 < q ∧ q-p < 2218 :=
  ⟨4917329, 4919527, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2219 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2219^2 ∧ 2219^2 < q ∧ q-p < 2219 :=
  ⟨4921757, 4923967, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2220 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2220^2 ∧ 2220^2 < q ∧ q-p < 2220 :=
  ⟨4926247, 4928461, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2221 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2221^2 ∧ 2221^2 < q ∧ q-p < 2221 :=
  ⟨4930637, 4932853, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2222 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2222^2 ∧ 2222^2 < q ∧ q-p < 2222 :=
  ⟨4935089, 4937287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2223 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2223^2 ∧ 2223^2 < q ∧ q-p < 2223 :=
  ⟨4939511, 4941731, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2224 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2224^2 ∧ 2224^2 < q ∧ q-p < 2224 :=
  ⟨4943959, 4946177, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2225 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2225^2 ∧ 2225^2 < q ∧ q-p < 2225 :=
  ⟨4948409, 4950629, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2226 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2226^2 ∧ 2226^2 < q ∧ q-p < 2226 :=
  ⟨4952861, 4955081, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2227 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2227^2 ∧ 2227^2 < q ∧ q-p < 2227 :=
  ⟨4957307, 4959533, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2228 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2228^2 ∧ 2228^2 < q ∧ q-p < 2228 :=
  ⟨4961783, 4964009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2229 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2229^2 ∧ 2229^2 < q ∧ q-p < 2229 :=
  ⟨4966267, 4968473, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2230 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2230^2 ∧ 2230^2 < q ∧ q-p < 2230 :=
  ⟨4970683, 4972909, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2231 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2231^2 ∧ 2231^2 < q ∧ q-p < 2231 :=
  ⟨4975141, 4977367, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2232 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2232^2 ∧ 2232^2 < q ∧ q-p < 2232 :=
  ⟨4979633, 4981861, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2233 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2233^2 ∧ 2233^2 < q ∧ q-p < 2233 :=
  ⟨4984073, 4986299, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2234 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2234^2 ∧ 2234^2 < q ∧ q-p < 2234 :=
  ⟨4988527, 4990759, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2235 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2235^2 ∧ 2235^2 < q ∧ q-p < 2235 :=
  ⟨4992997, 4995227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2236 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2236^2 ∧ 2236^2 < q ∧ q-p < 2236 :=
  ⟨4997471, 4999703, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2237 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2237^2 ∧ 2237^2 < q ∧ q-p < 2237 :=
  ⟨5001967, 5004193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2238 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2238^2 ∧ 2238^2 < q ∧ q-p < 2238 :=
  ⟨5006429, 5008657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2239 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2239^2 ∧ 2239^2 < q ∧ q-p < 2239 :=
  ⟨5010931, 5013133, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2240 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2240^2 ∧ 2240^2 < q ∧ q-p < 2240 :=
  ⟨5015371, 5017603, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2241 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2241^2 ∧ 2241^2 < q ∧ q-p < 2241 :=
  ⟨5019869, 5022097, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2242 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2242^2 ∧ 2242^2 < q ∧ q-p < 2242 :=
  ⟨5024359, 5026589, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2243 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2243^2 ∧ 2243^2 < q ∧ q-p < 2243 :=
  ⟨5028841, 5031071, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2244 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2244^2 ∧ 2244^2 < q ∧ q-p < 2244 :=
  ⟨5033317, 5035543, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2245 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2245^2 ∧ 2245^2 < q ∧ q-p < 2245 :=
  ⟨5037817, 5040031, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2246 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2246^2 ∧ 2246^2 < q ∧ q-p < 2246 :=
  ⟨5042287, 5044531, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2247 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2247^2 ∧ 2247^2 < q ∧ q-p < 2247 :=
  ⟨5046817, 5049047, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2248 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2248^2 ∧ 2248^2 < q ∧ q-p < 2248 :=
  ⟨5051269, 5053507, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2249 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2249^2 ∧ 2249^2 < q ∧ q-p < 2249 :=
  ⟨5055781, 5058013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2250 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2250^2 ∧ 2250^2 < q ∧ q-p < 2250 :=
  ⟨5060317, 5062529, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2251 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2251^2 ∧ 2251^2 < q ∧ q-p < 2251 :=
  ⟨5064809, 5067047, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2252 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2252^2 ∧ 2252^2 < q ∧ q-p < 2252 :=
  ⟨5069297, 5071511, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2253 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2253^2 ∧ 2253^2 < q ∧ q-p < 2253 :=
  ⟨5073767, 5076017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2254 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2254^2 ∧ 2254^2 < q ∧ q-p < 2254 :=
  ⟨5078279, 5080529, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2255 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2255^2 ∧ 2255^2 < q ∧ q-p < 2255 :=
  ⟨5082809, 5085049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2256 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2256^2 ∧ 2256^2 < q ∧ q-p < 2256 :=
  ⟨5087293, 5089541, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2257 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2257^2 ∧ 2257^2 < q ∧ q-p < 2257 :=
  ⟨5091803, 5094059, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2258 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2258^2 ∧ 2258^2 < q ∧ q-p < 2258 :=
  ⟨5096323, 5098567, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2259 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2259^2 ∧ 2259^2 < q ∧ q-p < 2259 :=
  ⟨5100827, 5103083, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2260 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2260^2 ∧ 2260^2 < q ∧ q-p < 2260 :=
  ⟨5105377, 5107601, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2261 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2261^2 ∧ 2261^2 < q ∧ q-p < 2261 :=
  ⟨5109883, 5112127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2262 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2262^2 ∧ 2262^2 < q ∧ q-p < 2262 :=
  ⟨5114413, 5116667, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2263 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2263^2 ∧ 2263^2 < q ∧ q-p < 2263 :=
  ⟨5118917, 5121173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2264 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2264^2 ∧ 2264^2 < q ∧ q-p < 2264 :=
  ⟨5123441, 5125699, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2265 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2265^2 ∧ 2265^2 < q ∧ q-p < 2265 :=
  ⟨5128007, 5130253, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2266 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2266^2 ∧ 2266^2 < q ∧ q-p < 2266 :=
  ⟨5132497, 5134757, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2267 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2267^2 ∧ 2267^2 < q ∧ q-p < 2267 :=
  ⟨5137037, 5139301, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2268 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2268^2 ∧ 2268^2 < q ∧ q-p < 2268 :=
  ⟨5141573, 5143837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2269 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2269^2 ∧ 2269^2 < q ∧ q-p < 2269 :=
  ⟨5146103, 5148371, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2270 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2270^2 ∧ 2270^2 < q ∧ q-p < 2270 :=
  ⟨5150671, 5152909, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2271 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2271^2 ∧ 2271^2 < q ∧ q-p < 2271 :=
  ⟨5155193, 5157457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2272 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2272^2 ∧ 2272^2 < q ∧ q-p < 2272 :=
  ⟨5159723, 5161993, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2273 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2273^2 ∧ 2273^2 < q ∧ q-p < 2273 :=
  ⟨5164273, 5166541, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2274 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2274^2 ∧ 2274^2 < q ∧ q-p < 2274 :=
  ⟨5168837, 5171087, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2275 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2275^2 ∧ 2275^2 < q ∧ q-p < 2275 :=
  ⟨5173379, 5175637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2276 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2276^2 ∧ 2276^2 < q ∧ q-p < 2276 :=
  ⟨5177947, 5180213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2277 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2277^2 ∧ 2277^2 < q ∧ q-p < 2277 :=
  ⟨5182469, 5184733, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2278 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2278^2 ∧ 2278^2 < q ∧ q-p < 2278 :=
  ⟨5187089, 5189291, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2279 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2279^2 ∧ 2279^2 < q ∧ q-p < 2279 :=
  ⟨5191597, 5193847, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2280 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2280^2 ∧ 2280^2 < q ∧ q-p < 2280 :=
  ⟨5196151, 5198423, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2281 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2281^2 ∧ 2281^2 < q ∧ q-p < 2281 :=
  ⟨5200703, 5202971, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2282 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2282^2 ∧ 2282^2 < q ∧ q-p < 2282 :=
  ⟨5205269, 5207549, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2283 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2283^2 ∧ 2283^2 < q ∧ q-p < 2283 :=
  ⟨5209817, 5212091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2284 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2284^2 ∧ 2284^2 < q ∧ q-p < 2284 :=
  ⟨5214383, 5216663, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2285 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2285^2 ∧ 2285^2 < q ∧ q-p < 2285 :=
  ⟨5218951, 5221231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2286 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2286^2 ∧ 2286^2 < q ∧ q-p < 2286 :=
  ⟨5223557, 5225797, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2287 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2287^2 ∧ 2287^2 < q ∧ q-p < 2287 :=
  ⟨5228101, 5230387, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2288 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2288^2 ∧ 2288^2 < q ∧ q-p < 2288 :=
  ⟨5232701, 5234987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2289 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2289^2 ∧ 2289^2 < q ∧ q-p < 2289 :=
  ⟨5237237, 5239523, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2290 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2290^2 ∧ 2290^2 < q ∧ q-p < 2290 :=
  ⟨5241839, 5244103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2291 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2291^2 ∧ 2291^2 < q ∧ q-p < 2291 :=
  ⟨5246399, 5248687, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2292 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2292^2 ∧ 2292^2 < q ∧ q-p < 2292 :=
  ⟨5251007, 5253277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2293 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2293^2 ∧ 2293^2 < q ∧ q-p < 2293 :=
  ⟨5255603, 5257877, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2294 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2294^2 ∧ 2294^2 < q ∧ q-p < 2294 :=
  ⟨5260159, 5262437, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2295 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2295^2 ∧ 2295^2 < q ∧ q-p < 2295 :=
  ⟨5264771, 5267039, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2296 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2296^2 ∧ 2296^2 < q ∧ q-p < 2296 :=
  ⟨5269339, 5271619, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2297 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2297^2 ∧ 2297^2 < q ∧ q-p < 2297 :=
  ⟨5273941, 5276233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2298 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2298^2 ∧ 2298^2 < q ∧ q-p < 2298 :=
  ⟨5278519, 5280809, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2299 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2299^2 ∧ 2299^2 < q ∧ q-p < 2299 :=
  ⟨5283139, 5285417, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2300 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2300^2 ∧ 2300^2 < q ∧ q-p < 2300 :=
  ⟨5287727, 5290007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2301 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2301^2 ∧ 2301^2 < q ∧ q-p < 2301 :=
  ⟨5292337, 5294603, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2302 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2302^2 ∧ 2302^2 < q ∧ q-p < 2302 :=
  ⟨5296927, 5299213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2303 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2303^2 ∧ 2303^2 < q ∧ q-p < 2303 :=
  ⟨5301521, 5303819, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2304 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2304^2 ∧ 2304^2 < q ∧ q-p < 2304 :=
  ⟨5306117, 5308417, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2305 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2305^2 ∧ 2305^2 < q ∧ q-p < 2305 :=
  ⟨5310737, 5313041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2306 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2306^2 ∧ 2306^2 < q ∧ q-p < 2306 :=
  ⟨5315377, 5317639, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2307 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2307^2 ∧ 2307^2 < q ∧ q-p < 2307 :=
  ⟨5319949, 5322253, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2308 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2308^2 ∧ 2308^2 < q ∧ q-p < 2308 :=
  ⟨5324593, 5326889, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2309 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2309^2 ∧ 2309^2 < q ∧ q-p < 2309 :=
  ⟨5329187, 5331493, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2310 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2310^2 ∧ 2310^2 < q ∧ q-p < 2310 :=
  ⟨5333827, 5336101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2311 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2311^2 ∧ 2311^2 < q ∧ q-p < 2311 :=
  ⟨5338433, 5340743, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2312 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2312^2 ∧ 2312^2 < q ∧ q-p < 2312 :=
  ⟨5343073, 5345359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2313 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2313^2 ∧ 2313^2 < q ∧ q-p < 2313 :=
  ⟨5347681, 5349983, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2314 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2314^2 ∧ 2314^2 < q ∧ q-p < 2314 :=
  ⟨5352289, 5354597, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2315 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2315^2 ∧ 2315^2 < q ∧ q-p < 2315 :=
  ⟨5356943, 5359231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2316 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2316^2 ∧ 2316^2 < q ∧ q-p < 2316 :=
  ⟨5361547, 5363861, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2317 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2317^2 ∧ 2317^2 < q ∧ q-p < 2317 :=
  ⟨5366243, 5368541, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2318 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2318^2 ∧ 2318^2 < q ∧ q-p < 2318 :=
  ⟨5370817, 5373127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2319 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2319^2 ∧ 2319^2 < q ∧ q-p < 2319 :=
  ⟨5375453, 5377769, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2320 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2320^2 ∧ 2320^2 < q ∧ q-p < 2320 :=
  ⟨5380093, 5382401, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2321 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2321^2 ∧ 2321^2 < q ∧ q-p < 2321 :=
  ⟨5384777, 5387059, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2322 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2322^2 ∧ 2322^2 < q ∧ q-p < 2322 :=
  ⟨5389379, 5391689, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2323 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2323^2 ∧ 2323^2 < q ∧ q-p < 2323 :=
  ⟨5394061, 5396341, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2324 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2324^2 ∧ 2324^2 < q ∧ q-p < 2324 :=
  ⟨5398697, 5400979, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2325 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2325^2 ∧ 2325^2 < q ∧ q-p < 2325 :=
  ⟨5403317, 5405641, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2326 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2326^2 ∧ 2326^2 < q ∧ q-p < 2326 :=
  ⟨5408003, 5410277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2327 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2327^2 ∧ 2327^2 < q ∧ q-p < 2327 :=
  ⟨5412629, 5414951, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2328 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2328^2 ∧ 2328^2 < q ∧ q-p < 2328 :=
  ⟨5417273, 5419597, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2329 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2329^2 ∧ 2329^2 < q ∧ q-p < 2329 :=
  ⟨5421947, 5424257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2330 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2330^2 ∧ 2330^2 < q ∧ q-p < 2330 :=
  ⟨5426579, 5428901, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2331 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2331^2 ∧ 2331^2 < q ∧ q-p < 2331 :=
  ⟨5431241, 5433569, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2332 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2332^2 ∧ 2332^2 < q ∧ q-p < 2332 :=
  ⟨5435897, 5438227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2333 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2333^2 ∧ 2333^2 < q ∧ q-p < 2333 :=
  ⟨5440571, 5442893, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2334 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2334^2 ∧ 2334^2 < q ∧ q-p < 2334 :=
  ⟨5445257, 5447579, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2335 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2335^2 ∧ 2335^2 < q ∧ q-p < 2335 :=
  ⟨5449901, 5452231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2336 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2336^2 ∧ 2336^2 < q ∧ q-p < 2336 :=
  ⟨5454563, 5456897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2337 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2337^2 ∧ 2337^2 < q ∧ q-p < 2337 :=
  ⟨5459281, 5461613, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2338 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2338^2 ∧ 2338^2 < q ∧ q-p < 2338 :=
  ⟨5463961, 5466257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2339 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2339^2 ∧ 2339^2 < q ∧ q-p < 2339 :=
  ⟨5468609, 5470943, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2340 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2340^2 ∧ 2340^2 < q ∧ q-p < 2340 :=
  ⟨5473301, 5475637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2341 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2341^2 ∧ 2341^2 < q ∧ q-p < 2341 :=
  ⟨5477951, 5480287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2342 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2342^2 ∧ 2342^2 < q ∧ q-p < 2342 :=
  ⟨5482657, 5484979, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2343 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2343^2 ∧ 2343^2 < q ∧ q-p < 2343 :=
  ⟨5487343, 5489683, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2344 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2344^2 ∧ 2344^2 < q ∧ q-p < 2344 :=
  ⟨5491999, 5494339, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2345 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2345^2 ∧ 2345^2 < q ∧ q-p < 2345 :=
  ⟨5496713, 5499031, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2346 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2346^2 ∧ 2346^2 < q ∧ q-p < 2346 :=
  ⟨5501381, 5503721, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2347 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2347^2 ∧ 2347^2 < q ∧ q-p < 2347 :=
  ⟨5506129, 5508469, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2348 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2348^2 ∧ 2348^2 < q ∧ q-p < 2348 :=
  ⟨5510761, 5513107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2349 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2349^2 ∧ 2349^2 < q ∧ q-p < 2349 :=
  ⟨5515501, 5517823, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2350 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2350^2 ∧ 2350^2 < q ∧ q-p < 2350 :=
  ⟨5520191, 5522519, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_2201_2225 (k : ℕ) (hlo : 2201 ≤ k) (hhi : k ≤ 2225) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
  interval_cases k
  · exact exists_2201
  · exact exists_2202
  · exact exists_2203
  · exact exists_2204
  · exact exists_2205
  · exact exists_2206
  · exact exists_2207
  · exact exists_2208
  · exact exists_2209
  · exact exists_2210
  · exact exists_2211
  · exact exists_2212
  · exact exists_2213
  · exact exists_2214
  · exact exists_2215
  · exact exists_2216
  · exact exists_2217
  · exact exists_2218
  · exact exists_2219
  · exact exists_2220
  · exact exists_2221
  · exact exists_2222
  · exact exists_2223
  · exact exists_2224
  · exact exists_2225
private theorem block_2226_2250 (k : ℕ) (hlo : 2226 ≤ k) (hhi : k ≤ 2250) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
  interval_cases k
  · exact exists_2226
  · exact exists_2227
  · exact exists_2228
  · exact exists_2229
  · exact exists_2230
  · exact exists_2231
  · exact exists_2232
  · exact exists_2233
  · exact exists_2234
  · exact exists_2235
  · exact exists_2236
  · exact exists_2237
  · exact exists_2238
  · exact exists_2239
  · exact exists_2240
  · exact exists_2241
  · exact exists_2242
  · exact exists_2243
  · exact exists_2244
  · exact exists_2245
  · exact exists_2246
  · exact exists_2247
  · exact exists_2248
  · exact exists_2249
  · exact exists_2250
private theorem block_2251_2275 (k : ℕ) (hlo : 2251 ≤ k) (hhi : k ≤ 2275) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
  interval_cases k
  · exact exists_2251
  · exact exists_2252
  · exact exists_2253
  · exact exists_2254
  · exact exists_2255
  · exact exists_2256
  · exact exists_2257
  · exact exists_2258
  · exact exists_2259
  · exact exists_2260
  · exact exists_2261
  · exact exists_2262
  · exact exists_2263
  · exact exists_2264
  · exact exists_2265
  · exact exists_2266
  · exact exists_2267
  · exact exists_2268
  · exact exists_2269
  · exact exists_2270
  · exact exists_2271
  · exact exists_2272
  · exact exists_2273
  · exact exists_2274
  · exact exists_2275
private theorem block_2276_2300 (k : ℕ) (hlo : 2276 ≤ k) (hhi : k ≤ 2300) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
  interval_cases k
  · exact exists_2276
  · exact exists_2277
  · exact exists_2278
  · exact exists_2279
  · exact exists_2280
  · exact exists_2281
  · exact exists_2282
  · exact exists_2283
  · exact exists_2284
  · exact exists_2285
  · exact exists_2286
  · exact exists_2287
  · exact exists_2288
  · exact exists_2289
  · exact exists_2290
  · exact exists_2291
  · exact exists_2292
  · exact exists_2293
  · exact exists_2294
  · exact exists_2295
  · exact exists_2296
  · exact exists_2297
  · exact exists_2298
  · exact exists_2299
  · exact exists_2300
private theorem block_2301_2325 (k : ℕ) (hlo : 2301 ≤ k) (hhi : k ≤ 2325) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
  interval_cases k
  · exact exists_2301
  · exact exists_2302
  · exact exists_2303
  · exact exists_2304
  · exact exists_2305
  · exact exists_2306
  · exact exists_2307
  · exact exists_2308
  · exact exists_2309
  · exact exists_2310
  · exact exists_2311
  · exact exists_2312
  · exact exists_2313
  · exact exists_2314
  · exact exists_2315
  · exact exists_2316
  · exact exists_2317
  · exact exists_2318
  · exact exists_2319
  · exact exists_2320
  · exact exists_2321
  · exact exists_2322
  · exact exists_2323
  · exact exists_2324
  · exact exists_2325
private theorem block_2326_2350 (k : ℕ) (hlo : 2326 ≤ k) (hhi : k ≤ 2350) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
  interval_cases k
  · exact exists_2326
  · exact exists_2327
  · exact exists_2328
  · exact exists_2329
  · exact exists_2330
  · exact exists_2331
  · exact exists_2332
  · exact exists_2333
  · exact exists_2334
  · exact exists_2335
  · exact exists_2336
  · exact exists_2337
  · exact exists_2338
  · exact exists_2339
  · exact exists_2340
  · exact exists_2341
  · exact exists_2342
  · exact exists_2343
  · exact exists_2344
  · exact exists_2345
  · exact exists_2346
  · exact exists_2347
  · exact exists_2348
  · exact exists_2349
  · exact exists_2350

private theorem of_range (k : ℕ) (hlo : 2201 ≤ k) (hN : k ≤ 2350) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
  rcases Nat.lt_or_ge k 2226 with h2226 | h2226
  · exact block_2201_2225 k hlo (Nat.lt_succ_iff.mp h2226)
  rcases Nat.lt_or_ge k 2251 with h2251 | h2251
  · exact block_2226_2250 k h2226 (Nat.lt_succ_iff.mp h2251)
  rcases Nat.lt_or_ge k 2276 with h2276 | h2276
  · exact block_2251_2275 k h2251 (Nat.lt_succ_iff.mp h2276)
  rcases Nat.lt_or_ge k 2301 with h2301 | h2301
  · exact block_2276_2300 k h2276 (Nat.lt_succ_iff.mp h2301)
  rcases Nat.lt_or_ge k 2326 with h2326 | h2326
  · exact block_2301_2325 k h2301 (Nat.lt_succ_iff.mp h2326)
  exact block_2326_2350 k h2326 hN

def H1 : Prop := ∀ k : ℕ, 2200 < k → k ≤ 2350 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k

def H2 : Prop := ∀ k : ℕ, 2350 < k → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k

theorem H1_holds : H1 := by
  intro k hlo hhi
  have hl : 2201 ≤ k := by omega
  exact of_range k hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a257230_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 2350
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a257230_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
