import OMAReductions.R_oeis_a257230_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a257230.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at k = 2350 (cases in [2201, 2350]). -/

namespace OMA.R_oeis_a257230_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_2201 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2201*(2201+1) ∧ 2201*(2201+1) < q ∧ q-p < 2201 :=
  ⟨4844417, 4846603, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2202 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2202*(2202+1) ∧ 2202*(2202+1) < q ∧ q-p < 2202 :=
  ⟨4848839, 4851013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2203 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2203*(2203+1) ∧ 2203*(2203+1) < q ∧ q-p < 2203 :=
  ⟨4853273, 4855471, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2204 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2204*(2204+1) ∧ 2204*(2204+1) < q ∧ q-p < 2204 :=
  ⟨4857637, 4859821, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2205 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2205*(2205+1) ∧ 2205*(2205+1) < q ∧ q-p < 2205 :=
  ⟨4862027, 4864231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2206 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2206*(2206+1) ∧ 2206*(2206+1) < q ∧ q-p < 2206 :=
  ⟨4866469, 4868651, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2207 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2207*(2207+1) ∧ 2207*(2207+1) < q ∧ q-p < 2207 :=
  ⟨4870907, 4873091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2208 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2208*(2208+1) ∧ 2208*(2208+1) < q ∧ q-p < 2208 :=
  ⟨4875289, 4877489, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2209 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2209*(2209+1) ∧ 2209*(2209+1) < q ∧ q-p < 2209 :=
  ⟨4879709, 4881901, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2210 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2210*(2210+1) ∧ 2210*(2210+1) < q ∧ q-p < 2210 :=
  ⟨4884127, 4886317, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2211 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2211*(2211+1) ∧ 2211*(2211+1) < q ∧ q-p < 2211 :=
  ⟨4888547, 4890751, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2212 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2212*(2212+1) ∧ 2212*(2212+1) < q ∧ q-p < 2212 :=
  ⟨4892977, 4895173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2213 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2213*(2213+1) ∧ 2213*(2213+1) < q ∧ q-p < 2213 :=
  ⟨4897381, 4899593, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2214 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2214*(2214+1) ∧ 2214*(2214+1) < q ∧ q-p < 2214 :=
  ⟨4901849, 4904023, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2215 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2215*(2215+1) ∧ 2215*(2215+1) < q ∧ q-p < 2215 :=
  ⟨4906241, 4908451, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2216 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2216*(2216+1) ∧ 2216*(2216+1) < q ∧ q-p < 2216 :=
  ⟨4910681, 4912891, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2217 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2217*(2217+1) ∧ 2217*(2217+1) < q ∧ q-p < 2217 :=
  ⟨4915133, 4917329, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2218 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2218*(2218+1) ∧ 2218*(2218+1) < q ∧ q-p < 2218 :=
  ⟨4919561, 4921757, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2219 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2219*(2219+1) ∧ 2219*(2219+1) < q ∧ q-p < 2219 :=
  ⟨4924013, 4926199, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2220 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2220*(2220+1) ∧ 2220*(2220+1) < q ∧ q-p < 2220 :=
  ⟨4928461, 4930631, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2221 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2221*(2221+1) ∧ 2221*(2221+1) < q ∧ q-p < 2221 :=
  ⟨4932881, 4935089, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2222 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2222*(2222+1) ∧ 2222*(2222+1) < q ∧ q-p < 2222 :=
  ⟨4937291, 4939511, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2223 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2223*(2223+1) ∧ 2223*(2223+1) < q ∧ q-p < 2223 :=
  ⟨4941749, 4943959, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2224 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2224*(2224+1) ∧ 2224*(2224+1) < q ∧ q-p < 2224 :=
  ⟨4946189, 4948409, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2225 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2225*(2225+1) ∧ 2225*(2225+1) < q ∧ q-p < 2225 :=
  ⟨4950661, 4952861, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2226 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2226*(2226+1) ∧ 2226*(2226+1) < q ∧ q-p < 2226 :=
  ⟨4955087, 4957307, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2227 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2227*(2227+1) ∧ 2227*(2227+1) < q ∧ q-p < 2227 :=
  ⟨4959569, 4961777, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2228 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2228*(2228+1) ∧ 2228*(2228+1) < q ∧ q-p < 2228 :=
  ⟨4964041, 4966243, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2229 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2229*(2229+1) ∧ 2229*(2229+1) < q ∧ q-p < 2229 :=
  ⟨4968473, 4970683, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2230 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2230*(2230+1) ∧ 2230*(2230+1) < q ∧ q-p < 2230 :=
  ⟨4972921, 4975141, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2231 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2231*(2231+1) ∧ 2231*(2231+1) < q ∧ q-p < 2231 :=
  ⟨4977403, 4979599, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2232 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2232*(2232+1) ∧ 2232*(2232+1) < q ∧ q-p < 2232 :=
  ⟨4981861, 4984073, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2233 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2233*(2233+1) ∧ 2233*(2233+1) < q ∧ q-p < 2233 :=
  ⟨4986299, 4988527, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2234 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2234*(2234+1) ∧ 2234*(2234+1) < q ∧ q-p < 2234 :=
  ⟨4990771, 4992997, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2235 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2235*(2235+1) ∧ 2235*(2235+1) < q ∧ q-p < 2235 :=
  ⟨4995241, 4997471, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2236 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2236*(2236+1) ∧ 2236*(2236+1) < q ∧ q-p < 2236 :=
  ⟨4999733, 5001967, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2237 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2237*(2237+1) ∧ 2237*(2237+1) < q ∧ q-p < 2237 :=
  ⟨5004193, 5006411, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2238 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2238*(2238+1) ∧ 2238*(2238+1) < q ∧ q-p < 2238 :=
  ⟨5008657, 5010883, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2239 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2239*(2239+1) ∧ 2239*(2239+1) < q ∧ q-p < 2239 :=
  ⟨5013133, 5015371, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2240 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2240*(2240+1) ∧ 2240*(2240+1) < q ∧ q-p < 2240 :=
  ⟨5017633, 5019869, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2241 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2241*(2241+1) ∧ 2241*(2241+1) < q ∧ q-p < 2241 :=
  ⟨5022097, 5024323, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2242 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2242*(2242+1) ∧ 2242*(2242+1) < q ∧ q-p < 2242 :=
  ⟨5026589, 5028811, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2243 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2243*(2243+1) ∧ 2243*(2243+1) < q ∧ q-p < 2243 :=
  ⟨5031071, 5033299, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2244 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2244*(2244+1) ∧ 2244*(2244+1) < q ∧ q-p < 2244 :=
  ⟨5035577, 5037817, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2245 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2245*(2245+1) ∧ 2245*(2245+1) < q ∧ q-p < 2245 :=
  ⟨5040031, 5042273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2246 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2246*(2246+1) ∧ 2246*(2246+1) < q ∧ q-p < 2246 :=
  ⟨5044547, 5046787, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2247 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2247*(2247+1) ∧ 2247*(2247+1) < q ∧ q-p < 2247 :=
  ⟨5049047, 5051257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2248 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2248*(2248+1) ∧ 2248*(2248+1) < q ∧ q-p < 2248 :=
  ⟨5053541, 5055781, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2249 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2249*(2249+1) ∧ 2249*(2249+1) < q ∧ q-p < 2249 :=
  ⟨5058013, 5060257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2250 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2250*(2250+1) ∧ 2250*(2250+1) < q ∧ q-p < 2250 :=
  ⟨5062543, 5064779, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2251 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2251*(2251+1) ∧ 2251*(2251+1) < q ∧ q-p < 2251 :=
  ⟨5067047, 5069297, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2252 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2252*(2252+1) ∧ 2252*(2252+1) < q ∧ q-p < 2252 :=
  ⟨5071519, 5073763, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2253 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2253*(2253+1) ∧ 2253*(2253+1) < q ∧ q-p < 2253 :=
  ⟨5076037, 5078273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2254 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2254*(2254+1) ∧ 2254*(2254+1) < q ∧ q-p < 2254 :=
  ⟨5080529, 5082773, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2255 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2255*(2255+1) ∧ 2255*(2255+1) < q ∧ q-p < 2255 :=
  ⟨5085049, 5087281, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2256 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2256*(2256+1) ∧ 2256*(2256+1) < q ∧ q-p < 2256 :=
  ⟨5089547, 5091797, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2257 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2257*(2257+1) ∧ 2257*(2257+1) < q ∧ q-p < 2257 :=
  ⟨5094083, 5096323, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2258 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2258*(2258+1) ∧ 2258*(2258+1) < q ∧ q-p < 2258 :=
  ⟨5098573, 5100827, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2259 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2259*(2259+1) ∧ 2259*(2259+1) < q ∧ q-p < 2259 :=
  ⟨5103083, 5105341, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2260 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2260*(2260+1) ∧ 2260*(2260+1) < q ∧ q-p < 2260 :=
  ⟨5107643, 5109883, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2261 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2261*(2261+1) ∧ 2261*(2261+1) < q ∧ q-p < 2261 :=
  ⟨5112127, 5114387, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2262 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2262*(2262+1) ∧ 2262*(2262+1) < q ∧ q-p < 2262 :=
  ⟨5116667, 5118907, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2263 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2263*(2263+1) ∧ 2263*(2263+1) < q ∧ q-p < 2263 :=
  ⟨5121191, 5123441, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2264 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2264*(2264+1) ∧ 2264*(2264+1) < q ∧ q-p < 2264 :=
  ⟨5125699, 5127961, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2265 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2265*(2265+1) ∧ 2265*(2265+1) < q ∧ q-p < 2265 :=
  ⟨5130253, 5132497, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2266 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2266*(2266+1) ∧ 2266*(2266+1) < q ∧ q-p < 2266 :=
  ⟨5134781, 5137037, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2267 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2267*(2267+1) ∧ 2267*(2267+1) < q ∧ q-p < 2267 :=
  ⟨5139319, 5141573, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2268 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2268*(2268+1) ∧ 2268*(2268+1) < q ∧ q-p < 2268 :=
  ⟨5143837, 5146103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2269 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2269*(2269+1) ∧ 2269*(2269+1) < q ∧ q-p < 2269 :=
  ⟨5148371, 5150633, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2270 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2270*(2270+1) ∧ 2270*(2270+1) < q ∧ q-p < 2270 :=
  ⟨5152937, 5155193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2271 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2271*(2271+1) ∧ 2271*(2271+1) < q ∧ q-p < 2271 :=
  ⟨5157457, 5159717, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2272 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2272*(2272+1) ∧ 2272*(2272+1) < q ∧ q-p < 2272 :=
  ⟨5161993, 5164261, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2273 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2273*(2273+1) ∧ 2273*(2273+1) < q ∧ q-p < 2273 :=
  ⟨5166541, 5168803, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2274 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2274*(2274+1) ∧ 2274*(2274+1) < q ∧ q-p < 2274 :=
  ⟨5171119, 5173379, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2275 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2275*(2275+1) ∧ 2275*(2275+1) < q ∧ q-p < 2275 :=
  ⟨5175637, 5177903, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2276 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2276*(2276+1) ∧ 2276*(2276+1) < q ∧ q-p < 2276 :=
  ⟨5180213, 5182453, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2277 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2277*(2277+1) ∧ 2277*(2277+1) < q ∧ q-p < 2277 :=
  ⟨5184757, 5187011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2278 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2278*(2278+1) ∧ 2278*(2278+1) < q ∧ q-p < 2278 :=
  ⟨5189333, 5191597, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2279 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2279*(2279+1) ∧ 2279*(2279+1) < q ∧ q-p < 2279 :=
  ⟨5193869, 5196131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2280 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2280*(2280+1) ∧ 2280*(2280+1) < q ∧ q-p < 2280 :=
  ⟨5198423, 5200681, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2281 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2281*(2281+1) ∧ 2281*(2281+1) < q ∧ q-p < 2281 :=
  ⟨5202971, 5205251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2282 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2282*(2282+1) ∧ 2282*(2282+1) < q ∧ q-p < 2282 :=
  ⟨5207549, 5209817, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2283 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2283*(2283+1) ∧ 2283*(2283+1) < q ∧ q-p < 2283 :=
  ⟨5212111, 5214383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2284 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2284*(2284+1) ∧ 2284*(2284+1) < q ∧ q-p < 2284 :=
  ⟨5216681, 5218951, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2285 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2285*(2285+1) ∧ 2285*(2285+1) < q ∧ q-p < 2285 :=
  ⟨5221283, 5223557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2286 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2286*(2286+1) ∧ 2286*(2286+1) < q ∧ q-p < 2286 :=
  ⟨5225821, 5228089, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2287 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2287*(2287+1) ∧ 2287*(2287+1) < q ∧ q-p < 2287 :=
  ⟨5230387, 5232659, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2288 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2288*(2288+1) ∧ 2288*(2288+1) < q ∧ q-p < 2288 :=
  ⟨5234987, 5237237, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2289 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2289*(2289+1) ∧ 2289*(2289+1) < q ∧ q-p < 2289 :=
  ⟨5239567, 5241839, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2290 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2290*(2290+1) ∧ 2290*(2290+1) < q ∧ q-p < 2290 :=
  ⟨5244139, 5246393, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2291 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2291*(2291+1) ∧ 2291*(2291+1) < q ∧ q-p < 2291 :=
  ⟨5248723, 5251007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2292 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2292*(2292+1) ∧ 2292*(2292+1) < q ∧ q-p < 2292 :=
  ⟨5253277, 5255561, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2293 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2293*(2293+1) ∧ 2293*(2293+1) < q ∧ q-p < 2293 :=
  ⟨5257877, 5260159, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2294 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2294*(2294+1) ∧ 2294*(2294+1) < q ∧ q-p < 2294 :=
  ⟨5262451, 5264741, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2295 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2295*(2295+1) ∧ 2295*(2295+1) < q ∧ q-p < 2295 :=
  ⟨5267077, 5269339, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2296 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2296*(2296+1) ∧ 2296*(2296+1) < q ∧ q-p < 2296 :=
  ⟨5271631, 5273921, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2297 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2297*(2297+1) ∧ 2297*(2297+1) < q ∧ q-p < 2297 :=
  ⟨5276233, 5278519, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2298 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2298*(2298+1) ∧ 2298*(2298+1) < q ∧ q-p < 2298 :=
  ⟨5280851, 5283139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2299 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2299*(2299+1) ∧ 2299*(2299+1) < q ∧ q-p < 2299 :=
  ⟨5285417, 5287703, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2300 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2300*(2300+1) ∧ 2300*(2300+1) < q ∧ q-p < 2300 :=
  ⟨5290039, 5292337, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2301 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2301*(2301+1) ∧ 2301*(2301+1) < q ∧ q-p < 2301 :=
  ⟨5294603, 5296903, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2302 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2302*(2302+1) ∧ 2302*(2302+1) < q ∧ q-p < 2302 :=
  ⟨5299213, 5301511, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2303 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2303*(2303+1) ∧ 2303*(2303+1) < q ∧ q-p < 2303 :=
  ⟨5303819, 5306113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2304 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2304*(2304+1) ∧ 2304*(2304+1) < q ∧ q-p < 2304 :=
  ⟨5308441, 5310727, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2305 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2305*(2305+1) ∧ 2305*(2305+1) < q ∧ q-p < 2305 :=
  ⟨5313041, 5315333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2306 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2306*(2306+1) ∧ 2306*(2306+1) < q ∧ q-p < 2306 :=
  ⟨5317699, 5319949, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2307 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2307*(2307+1) ∧ 2307*(2307+1) < q ∧ q-p < 2307 :=
  ⟨5322257, 5324563, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2308 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2308*(2308+1) ∧ 2308*(2308+1) < q ∧ q-p < 2308 :=
  ⟨5326889, 5329187, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2309 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2309*(2309+1) ∧ 2309*(2309+1) < q ∧ q-p < 2309 :=
  ⟨5331493, 5333791, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2310 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2310*(2310+1) ∧ 2310*(2310+1) < q ∧ q-p < 2310 :=
  ⟨5336119, 5338427, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2311 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2311*(2311+1) ∧ 2311*(2311+1) < q ∧ q-p < 2311 :=
  ⟨5340763, 5343073, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2312 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2312*(2312+1) ∧ 2312*(2312+1) < q ∧ q-p < 2312 :=
  ⟨5345359, 5347663, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2313 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2313*(2313+1) ∧ 2313*(2313+1) < q ∧ q-p < 2313 :=
  ⟨5349983, 5352283, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2314 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2314*(2314+1) ∧ 2314*(2314+1) < q ∧ q-p < 2314 :=
  ⟨5354617, 5356913, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2315 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2315*(2315+1) ∧ 2315*(2315+1) < q ∧ q-p < 2315 :=
  ⟨5359247, 5361547, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2316 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2316*(2316+1) ∧ 2316*(2316+1) < q ∧ q-p < 2316 :=
  ⟨5363887, 5366177, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2317 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2317*(2317+1) ∧ 2317*(2317+1) < q ∧ q-p < 2317 :=
  ⟨5368541, 5370817, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2318 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2318*(2318+1) ∧ 2318*(2318+1) < q ∧ q-p < 2318 :=
  ⟨5373127, 5375443, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2319 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2319*(2319+1) ∧ 2319*(2319+1) < q ∧ q-p < 2319 :=
  ⟨5377781, 5380093, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2320 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2320*(2320+1) ∧ 2320*(2320+1) < q ∧ q-p < 2320 :=
  ⟨5382463, 5384777, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2321 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2321*(2321+1) ∧ 2321*(2321+1) < q ∧ q-p < 2321 :=
  ⟨5387059, 5389367, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2322 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2322*(2322+1) ∧ 2322*(2322+1) < q ∧ q-p < 2322 :=
  ⟨5391761, 5394061, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2323 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2323*(2323+1) ∧ 2323*(2323+1) < q ∧ q-p < 2323 :=
  ⟨5396393, 5398697, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2324 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2324*(2324+1) ∧ 2324*(2324+1) < q ∧ q-p < 2324 :=
  ⟨5400979, 5403301, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2325 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2325*(2325+1) ∧ 2325*(2325+1) < q ∧ q-p < 2325 :=
  ⟨5405681, 5408003, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2326 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2326*(2326+1) ∧ 2326*(2326+1) < q ∧ q-p < 2326 :=
  ⟨5410283, 5412607, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2327 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2327*(2327+1) ∧ 2327*(2327+1) < q ∧ q-p < 2327 :=
  ⟨5414951, 5417273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2328 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2328*(2328+1) ∧ 2328*(2328+1) < q ∧ q-p < 2328 :=
  ⟨5419597, 5421919, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2329 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2329*(2329+1) ∧ 2329*(2329+1) < q ∧ q-p < 2329 :=
  ⟨5424257, 5426579, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2330 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2330*(2330+1) ∧ 2330*(2330+1) < q ∧ q-p < 2330 :=
  ⟨5428921, 5431241, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2331 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2331*(2331+1) ∧ 2331*(2331+1) < q ∧ q-p < 2331 :=
  ⟨5433569, 5435897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2332 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2332*(2332+1) ∧ 2332*(2332+1) < q ∧ q-p < 2332 :=
  ⟨5438263, 5440571, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2333 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2333*(2333+1) ∧ 2333*(2333+1) < q ∧ q-p < 2333 :=
  ⟨5442917, 5445239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2334 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2334*(2334+1) ∧ 2334*(2334+1) < q ∧ q-p < 2334 :=
  ⟨5447579, 5449901, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2335 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2335*(2335+1) ∧ 2335*(2335+1) < q ∧ q-p < 2335 :=
  ⟨5452231, 5454563, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2336 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2336*(2336+1) ∧ 2336*(2336+1) < q ∧ q-p < 2336 :=
  ⟨5456951, 5459281, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2337 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2337*(2337+1) ∧ 2337*(2337+1) < q ∧ q-p < 2337 :=
  ⟨5461627, 5463961, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2338 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2338*(2338+1) ∧ 2338*(2338+1) < q ∧ q-p < 2338 :=
  ⟨5466257, 5468587, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2339 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2339*(2339+1) ∧ 2339*(2339+1) < q ∧ q-p < 2339 :=
  ⟨5470943, 5473261, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2340 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2340*(2340+1) ∧ 2340*(2340+1) < q ∧ q-p < 2340 :=
  ⟨5475637, 5477951, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2341 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2341*(2341+1) ∧ 2341*(2341+1) < q ∧ q-p < 2341 :=
  ⟨5480287, 5482627, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2342 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2342*(2342+1) ∧ 2342*(2342+1) < q ∧ q-p < 2342 :=
  ⟨5485057, 5487323, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2343 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2343*(2343+1) ∧ 2343*(2343+1) < q ∧ q-p < 2343 :=
  ⟨5489683, 5491999, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2344 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2344*(2344+1) ∧ 2344*(2344+1) < q ∧ q-p < 2344 :=
  ⟨5494381, 5496713, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2345 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2345*(2345+1) ∧ 2345*(2345+1) < q ∧ q-p < 2345 :=
  ⟨5499031, 5501371, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2346 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2346*(2346+1) ∧ 2346*(2346+1) < q ∧ q-p < 2346 :=
  ⟨5503741, 5506073, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2347 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2347*(2347+1) ∧ 2347*(2347+1) < q ∧ q-p < 2347 :=
  ⟨5508469, 5510759, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2348 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2348*(2348+1) ∧ 2348*(2348+1) < q ∧ q-p < 2348 :=
  ⟨5513129, 5515457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2349 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2349*(2349+1) ∧ 2349*(2349+1) < q ∧ q-p < 2349 :=
  ⟨5517823, 5520157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2350 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2350*(2350+1) ∧ 2350*(2350+1) < q ∧ q-p < 2350 :=
  ⟨5522519, 5524867, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_2201_2225 (k : ℕ) (hlo : 2201 ≤ k) (hhi : k ≤ 2225) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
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

def H1 : Prop := ∀ k : ℕ, 2200 < k → k ≤ 2350 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k

def H2 : Prop := ∀ k : ℕ, 2350 < k → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k

theorem H1_holds : H1 := by
  intro k hlo hhi
  have hl : 2201 ≤ k := by omega
  exact of_range k hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a257230_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 2350
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a257230_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
