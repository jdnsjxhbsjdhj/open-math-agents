import OMAReductions.R_oeis_a303702_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a303702.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 2371 (cases in [2222, 2371]). -/

namespace OMA.R_oeis_a303702_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_2222 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2222 :=
  ⟨4441, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2223 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2223 :=
  ⟨4441, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2224 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2224 :=
  ⟨4441, 2, 1, by norm_num, by norm_num⟩
private theorem exists_2225 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2225 :=
  ⟨4447, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2226 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2226 :=
  ⟨4447, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2227 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2227 :=
  ⟨4451, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2228 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2228 :=
  ⟨4451, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2229 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2229 :=
  ⟨4447, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2230 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2230 :=
  ⟨4457, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2231 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2231 :=
  ⟨4457, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2232 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2232 :=
  ⟨4219, 1, 5, by norm_num, by norm_num⟩
private theorem exists_2233 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2233 :=
  ⟨4463, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2234 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2234 :=
  ⟨4463, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2235 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2235 :=
  ⟨4441, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2236 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2236 :=
  ⟨4441, 2, 3, by norm_num, by norm_num⟩
private theorem exists_2237 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2237 :=
  ⟨4463, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2238 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2238 :=
  ⟨4447, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2239 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2239 :=
  ⟨4447, 2, 3, by norm_num, by norm_num⟩
private theorem exists_2240 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2240 :=
  ⟨4451, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2241 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2241 :=
  ⟨2293, 1, 7, by norm_num, by norm_num⟩
private theorem exists_2242 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2242 :=
  ⟨4481, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2243 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2243 :=
  ⟨4483, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2244 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2244 :=
  ⟨4483, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2245 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2245 :=
  ⟨4483, 2, 1, by norm_num, by norm_num⟩
private theorem exists_2246 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2246 :=
  ⟨4481, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2247 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2247 :=
  ⟨4483, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2248 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2248 :=
  ⟨4493, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2249 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2249 :=
  ⟨4493, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2250 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2250 :=
  ⟨3769, 1, 6, by norm_num, by norm_num⟩
private theorem exists_2251 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2251 :=
  ⟨3769, 2, 6, by norm_num, by norm_num⟩
private theorem exists_2252 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2252 :=
  ⟨4493, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2253 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2253 :=
  ⟨4423, 1, 4, by norm_num, by norm_num⟩
private theorem exists_2254 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2254 :=
  ⟨4423, 2, 4, by norm_num, by norm_num⟩
private theorem exists_2255 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2255 :=
  ⟨4507, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2256 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2256 :=
  ⟨4507, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2257 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2257 :=
  ⟨4507, 2, 1, by norm_num, by norm_num⟩
private theorem exists_2258 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2258 :=
  ⟨4513, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2259 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2259 :=
  ⟨4513, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2260 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2260 :=
  ⟨4517, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2261 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2261 :=
  ⟨4519, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2262 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2262 :=
  ⟨4519, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2263 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2263 :=
  ⟨4523, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2264 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2264 :=
  ⟨4523, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2265 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2265 :=
  ⟨4519, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2266 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2266 :=
  ⟨4519, 2, 2, by norm_num, by norm_num⟩
private theorem exists_2267 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2267 :=
  ⟨4523, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2268 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2268 :=
  ⟨4507, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2269 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2269 :=
  ⟨4507, 2, 3, by norm_num, by norm_num⟩
private theorem exists_2270 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2270 :=
  ⟨4457, 1, 4, by norm_num, by norm_num⟩
private theorem exists_2271 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2271 :=
  ⟨4513, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2272 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2272 :=
  ⟨4513, 2, 3, by norm_num, by norm_num⟩
private theorem exists_2273 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2273 :=
  ⟨4517, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2274 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2274 :=
  ⟨4519, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2275 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2275 :=
  ⟨4547, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2276 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2276 :=
  ⟨4549, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2277 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2277 :=
  ⟨4549, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2278 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2278 :=
  ⟨4549, 2, 1, by norm_num, by norm_num⟩
private theorem exists_2279 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2279 :=
  ⟨4547, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2280 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2280 :=
  ⟨4549, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2281 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2281 :=
  ⟨4549, 2, 2, by norm_num, by norm_num⟩
private theorem exists_2282 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2282 :=
  ⟨4561, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2283 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2283 :=
  ⟨4561, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2284 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2284 :=
  ⟨4561, 2, 1, by norm_num, by norm_num⟩
private theorem exists_2285 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2285 :=
  ⟨4567, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2286 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2286 :=
  ⟨4567, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2287 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2287 :=
  ⟨4567, 2, 1, by norm_num, by norm_num⟩
private theorem exists_2288 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2288 :=
  ⟨4547, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2289 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2289 :=
  ⟨4567, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2290 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2290 :=
  ⟨4567, 2, 2, by norm_num, by norm_num⟩
private theorem exists_2291 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2291 :=
  ⟨4337, 1, 5, by norm_num, by norm_num⟩
private theorem exists_2292 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2292 :=
  ⟨4339, 1, 5, by norm_num, by norm_num⟩
private theorem exists_2293 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2293 :=
  ⟨4583, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2294 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2294 :=
  ⟨4583, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2295 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2295 :=
  ⟨4561, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2296 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2296 :=
  ⟨4561, 2, 3, by norm_num, by norm_num⟩
private theorem exists_2297 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2297 :=
  ⟨4591, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2298 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2298 :=
  ⟨4591, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2299 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2299 :=
  ⟨4591, 2, 1, by norm_num, by norm_num⟩
private theorem exists_2300 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2300 :=
  ⟨4597, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2301 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2301 :=
  ⟨4597, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2302 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2302 :=
  ⟨4597, 2, 1, by norm_num, by norm_num⟩
private theorem exists_2303 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2303 :=
  ⟨4603, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2304 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2304 :=
  ⟨4603, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2305 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2305 :=
  ⟨4603, 2, 1, by norm_num, by norm_num⟩
private theorem exists_2306 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2306 :=
  ⟨4583, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2307 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2307 :=
  ⟨4603, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2308 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2308 :=
  ⟨4603, 2, 2, by norm_num, by norm_num⟩
private theorem exists_2309 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2309 :=
  ⟨4373, 1, 5, by norm_num, by norm_num⟩
private theorem exists_2310 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2310 :=
  ⟨4591, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2311 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2311 :=
  ⟨4591, 2, 3, by norm_num, by norm_num⟩
private theorem exists_2312 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2312 :=
  ⟨4621, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2313 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2313 :=
  ⟨4621, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2314 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2314 :=
  ⟨4621, 2, 1, by norm_num, by norm_num⟩
private theorem exists_2315 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2315 :=
  ⟨4547, 1, 4, by norm_num, by norm_num⟩
private theorem exists_2316 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2316 :=
  ⟨4621, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2317 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2317 :=
  ⟨4621, 2, 2, by norm_num, by norm_num⟩
private theorem exists_2318 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2318 :=
  ⟨4391, 1, 5, by norm_num, by norm_num⟩
private theorem exists_2319 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2319 :=
  ⟨3907, 1, 6, by norm_num, by norm_num⟩
private theorem exists_2320 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2320 :=
  ⟨4637, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2321 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2321 :=
  ⟨4639, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2322 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2322 :=
  ⟨4639, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2323 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2323 :=
  ⟨4643, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2324 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2324 :=
  ⟨4643, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2325 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2325 :=
  ⟨4639, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2326 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2326 :=
  ⟨4649, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2327 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2327 :=
  ⟨4651, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2328 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2328 :=
  ⟨4651, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2329 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2329 :=
  ⟨4651, 2, 1, by norm_num, by norm_num⟩
private theorem exists_2330 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2330 :=
  ⟨4657, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2331 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2331 :=
  ⟨4657, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2332 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2332 :=
  ⟨4657, 2, 1, by norm_num, by norm_num⟩
private theorem exists_2333 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2333 :=
  ⟨4663, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2334 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2334 :=
  ⟨4663, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2335 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2335 :=
  ⟨4663, 2, 1, by norm_num, by norm_num⟩
private theorem exists_2336 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2336 :=
  ⟨4643, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2337 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2337 :=
  ⟨4663, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2338 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2338 :=
  ⟨4673, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2339 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2339 :=
  ⟨4673, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2340 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2340 :=
  ⟨4651, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2341 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2341 :=
  ⟨4679, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2342 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2342 :=
  ⟨4679, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2343 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2343 :=
  ⟨4657, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2344 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2344 :=
  ⟨4657, 2, 3, by norm_num, by norm_num⟩
private theorem exists_2345 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2345 :=
  ⟨4679, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2346 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2346 :=
  ⟨4663, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2347 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2347 :=
  ⟨4691, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2348 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2348 :=
  ⟨4691, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2349 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2349 :=
  ⟨3967, 1, 6, by norm_num, by norm_num⟩
private theorem exists_2350 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2350 :=
  ⟨3967, 2, 6, by norm_num, by norm_num⟩
private theorem exists_2351 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2351 :=
  ⟨4691, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2352 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2352 :=
  ⟨4621, 1, 4, by norm_num, by norm_num⟩
private theorem exists_2353 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2353 :=
  ⟨4703, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2354 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2354 :=
  ⟨4703, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2355 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2355 :=
  ⟨2521, 1, 7, by norm_num, by norm_num⟩
private theorem exists_2356 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2356 :=
  ⟨2521, 2, 7, by norm_num, by norm_num⟩
private theorem exists_2357 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2357 :=
  ⟨4703, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2358 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2358 :=
  ⟨4703, 2, 2, by norm_num, by norm_num⟩
private theorem exists_2359 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2359 :=
  ⟨4621, 4, 4, by norm_num, by norm_num⟩
private theorem exists_2360 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2360 :=
  ⟨4691, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2361 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2361 :=
  ⟨4639, 1, 4, by norm_num, by norm_num⟩
private theorem exists_2362 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2362 :=
  ⟨4721, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2363 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2363 :=
  ⟨4723, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2364 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2364 :=
  ⟨4723, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2365 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2365 :=
  ⟨4723, 2, 1, by norm_num, by norm_num⟩
private theorem exists_2366 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2366 :=
  ⟨4729, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2367 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2367 :=
  ⟨4729, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2368 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2368 :=
  ⟨4733, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2369 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2369 :=
  ⟨4733, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2370 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2370 :=
  ⟨4729, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2371 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2371 :=
  ⟨4729, 2, 2, by norm_num, by norm_num⟩

private theorem block_2222_2246 (n : ℕ) (hlo : 2222 ≤ n) (hhi : n ≤ 2246) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
  · exact exists_2222
  · exact exists_2223
  · exact exists_2224
  · exact exists_2225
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
private theorem block_2247_2271 (n : ℕ) (hlo : 2247 ≤ n) (hhi : n ≤ 2271) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
  · exact exists_2247
  · exact exists_2248
  · exact exists_2249
  · exact exists_2250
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
private theorem block_2272_2296 (n : ℕ) (hlo : 2272 ≤ n) (hhi : n ≤ 2296) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
  · exact exists_2272
  · exact exists_2273
  · exact exists_2274
  · exact exists_2275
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
private theorem block_2297_2321 (n : ℕ) (hlo : 2297 ≤ n) (hhi : n ≤ 2321) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
  · exact exists_2297
  · exact exists_2298
  · exact exists_2299
  · exact exists_2300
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
private theorem block_2322_2346 (n : ℕ) (hlo : 2322 ≤ n) (hhi : n ≤ 2346) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
  · exact exists_2322
  · exact exists_2323
  · exact exists_2324
  · exact exists_2325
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
private theorem block_2347_2371 (n : ℕ) (hlo : 2347 ≤ n) (hhi : n ≤ 2371) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
  · exact exists_2347
  · exact exists_2348
  · exact exists_2349
  · exact exists_2350
  · exact exists_2351
  · exact exists_2352
  · exact exists_2353
  · exact exists_2354
  · exact exists_2355
  · exact exists_2356
  · exact exists_2357
  · exact exists_2358
  · exact exists_2359
  · exact exists_2360
  · exact exists_2361
  · exact exists_2362
  · exact exists_2363
  · exact exists_2364
  · exact exists_2365
  · exact exists_2366
  · exact exists_2367
  · exact exists_2368
  · exact exists_2369
  · exact exists_2370
  · exact exists_2371

private theorem of_range (n : ℕ) (hlo : 2222 ≤ n) (hN : n ≤ 2371) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  rcases Nat.lt_or_ge n 2247 with h2247 | h2247
  · exact block_2222_2246 n hlo (Nat.lt_succ_iff.mp h2247) h0
  rcases Nat.lt_or_ge n 2272 with h2272 | h2272
  · exact block_2247_2271 n h2247 (Nat.lt_succ_iff.mp h2272) h0
  rcases Nat.lt_or_ge n 2297 with h2297 | h2297
  · exact block_2272_2296 n h2272 (Nat.lt_succ_iff.mp h2297) h0
  rcases Nat.lt_or_ge n 2322 with h2322 | h2322
  · exact block_2297_2321 n h2297 (Nat.lt_succ_iff.mp h2322) h0
  rcases Nat.lt_or_ge n 2347 with h2347 | h2347
  · exact block_2322_2346 n h2322 (Nat.lt_succ_iff.mp h2347) h0
  exact block_2347_2371 n h2347 hN h0

def H1 : Prop := ∀ n : ℕ, 2221 < n → n ≤ 2371 → 1 < n → ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n

def H2 : Prop := ∀ n : ℕ, 2371 < n → 1 < n → ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 2222 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a303702_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 2371
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a303702_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
