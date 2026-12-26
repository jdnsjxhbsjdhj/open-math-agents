import OMAReductions.R_oeis_a308621_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a308621.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 2370 (cases in [2221, 2370]). -/

namespace OMA.R_oeis_a308621_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_2221 : ∃ a b c d : ℕ, 2221 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨3, 66, 2, 0, by norm_num⟩
private theorem exists_2222 : ∃ a b c d : ℕ, 2222 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 66, 0, 0, by norm_num⟩
private theorem exists_2223 : ∃ a b c d : ℕ, 2223 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 66, 1, 0, by norm_num⟩
private theorem exists_2224 : ∃ a b c d : ℕ, 2224 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨12, 65, 0, 0, by norm_num⟩
private theorem exists_2225 : ∃ a b c d : ℕ, 2225 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨12, 65, 1, 0, by norm_num⟩
private theorem exists_2226 : ∃ a b c d : ℕ, 2226 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨46, 46, 6, 0, by norm_num⟩
private theorem exists_2227 : ∃ a b c d : ℕ, 2227 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 66, 0, 0, by norm_num⟩
private theorem exists_2228 : ∃ a b c d : ℕ, 2228 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 66, 1, 0, by norm_num⟩
private theorem exists_2229 : ∃ a b c d : ℕ, 2229 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 66, 3, 0, by norm_num⟩
private theorem exists_2230 : ∃ a b c d : ℕ, 2230 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨23, 62, 0, 0, by norm_num⟩
private theorem exists_2231 : ∃ a b c d : ℕ, 2231 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨23, 62, 1, 0, by norm_num⟩
private theorem exists_2232 : ∃ a b c d : ℕ, 2232 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨16, 64, 4, 0, by norm_num⟩
private theorem exists_2233 : ∃ a b c d : ℕ, 2233 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨6, 66, 0, 0, by norm_num⟩
private theorem exists_2234 : ∃ a b c d : ℕ, 2234 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨17, 64, 0, 0, by norm_num⟩
private theorem exists_2235 : ∃ a b c d : ℕ, 2235 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨17, 64, 1, 0, by norm_num⟩
private theorem exists_2236 : ∃ a b c d : ℕ, 2236 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨30, 59, 0, 0, by norm_num⟩
private theorem exists_2237 : ∃ a b c d : ℕ, 2237 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨13, 65, 0, 0, by norm_num⟩
private theorem exists_2238 : ∃ a b c d : ℕ, 2238 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨13, 65, 1, 0, by norm_num⟩
private theorem exists_2239 : ∃ a b c d : ℕ, 2239 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨30, 59, 2, 0, by norm_num⟩
private theorem exists_2240 : ∃ a b c d : ℕ, 2240 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 66, 0, 0, by norm_num⟩
private theorem exists_2241 : ∃ a b c d : ℕ, 2241 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 66, 1, 0, by norm_num⟩
private theorem exists_2242 : ∃ a b c d : ℕ, 2242 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 66, 4, 0, by norm_num⟩
private theorem exists_2243 : ∃ a b c d : ℕ, 2243 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨26, 61, 0, 0, by norm_num⟩
private theorem exists_2244 : ∃ a b c d : ℕ, 2244 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨37, 55, 0, 0, by norm_num⟩
private theorem exists_2245 : ∃ a b c d : ℕ, 2245 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨37, 55, 1, 0, by norm_num⟩
private theorem exists_2246 : ∃ a b c d : ℕ, 2246 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨26, 61, 2, 0, by norm_num⟩
private theorem exists_2247 : ∃ a b c d : ℕ, 2247 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨37, 55, 2, 0, by norm_num⟩
private theorem exists_2248 : ∃ a b c d : ℕ, 2248 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨8, 66, 0, 0, by norm_num⟩
private theorem exists_2249 : ∃ a b c d : ℕ, 2249 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨34, 57, 0, 0, by norm_num⟩
private theorem exists_2250 : ∃ a b c d : ℕ, 2250 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨34, 57, 1, 0, by norm_num⟩
private theorem exists_2251 : ∃ a b c d : ℕ, 2251 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨14, 65, 0, 0, by norm_num⟩
private theorem exists_2252 : ∃ a b c d : ℕ, 2252 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨18, 64, 0, 0, by norm_num⟩
private theorem exists_2253 : ∃ a b c d : ℕ, 2253 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨18, 64, 1, 0, by norm_num⟩
private theorem exists_2254 : ∃ a b c d : ℕ, 2254 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨24, 62, 0, 0, by norm_num⟩
private theorem exists_2255 : ∃ a b c d : ℕ, 2255 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨24, 62, 1, 0, by norm_num⟩
private theorem exists_2256 : ∃ a b c d : ℕ, 2256 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨34, 57, 3, 0, by norm_num⟩
private theorem exists_2257 : ∃ a b c d : ℕ, 2257 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨9, 66, 0, 0, by norm_num⟩
private theorem exists_2258 : ∃ a b c d : ℕ, 2258 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨46, 48, 0, 0, by norm_num⟩
private theorem exists_2259 : ∃ a b c d : ℕ, 2259 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨46, 48, 1, 0, by norm_num⟩
private theorem exists_2260 : ∃ a b c d : ℕ, 2260 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨9, 66, 2, 0, by norm_num⟩
private theorem exists_2261 : ∃ a b c d : ℕ, 2261 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨45, 49, 0, 0, by norm_num⟩
private theorem exists_2262 : ∃ a b c d : ℕ, 2262 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨45, 49, 1, 0, by norm_num⟩
private theorem exists_2263 : ∃ a b c d : ℕ, 2263 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨36, 56, 0, 0, by norm_num⟩
private theorem exists_2264 : ∃ a b c d : ℕ, 2264 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨36, 56, 1, 0, by norm_num⟩
private theorem exists_2265 : ∃ a b c d : ℕ, 2265 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨46, 48, 3, 0, by norm_num⟩
private theorem exists_2266 : ∃ a b c d : ℕ, 2266 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨15, 65, 0, 0, by norm_num⟩
private theorem exists_2267 : ∃ a b c d : ℕ, 2267 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨10, 66, 0, 0, by norm_num⟩
private theorem exists_2268 : ∃ a b c d : ℕ, 2268 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨10, 66, 1, 0, by norm_num⟩
private theorem exists_2269 : ∃ a b c d : ℕ, 2269 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨15, 65, 2, 0, by norm_num⟩
private theorem exists_2270 : ∃ a b c d : ℕ, 2270 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨22, 63, 0, 0, by norm_num⟩
private theorem exists_2271 : ∃ a b c d : ℕ, 2271 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨19, 64, 0, 0, by norm_num⟩
private theorem exists_2272 : ∃ a b c d : ℕ, 2272 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨19, 64, 1, 0, by norm_num⟩
private theorem exists_2273 : ∃ a b c d : ℕ, 2273 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨33, 58, 0, 0, by norm_num⟩
private theorem exists_2274 : ∃ a b c d : ℕ, 2274 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨33, 58, 1, 0, by norm_num⟩
private theorem exists_2275 : ∃ a b c d : ℕ, 2275 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨37, 55, 5, 0, by norm_num⟩
private theorem exists_2276 : ∃ a b c d : ℕ, 2276 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨33, 58, 2, 0, by norm_num⟩
private theorem exists_2277 : ∃ a b c d : ℕ, 2277 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨22, 63, 3, 0, by norm_num⟩
private theorem exists_2278 : ∃ a b c d : ℕ, 2278 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨11, 66, 0, 0, by norm_num⟩
private theorem exists_2279 : ∃ a b c d : ℕ, 2279 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨0, 67, 0, 0, by norm_num⟩
private theorem exists_2280 : ∃ a b c d : ℕ, 2280 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨1, 67, 0, 0, by norm_num⟩
private theorem exists_2281 : ∃ a b c d : ℕ, 2281 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨1, 67, 1, 0, by norm_num⟩
private theorem exists_2282 : ∃ a b c d : ℕ, 2282 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨2, 67, 0, 0, by norm_num⟩
private theorem exists_2283 : ∃ a b c d : ℕ, 2283 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨2, 67, 1, 0, by norm_num⟩
private theorem exists_2284 : ∃ a b c d : ℕ, 2284 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨35, 57, 0, 0, by norm_num⟩
private theorem exists_2285 : ∃ a b c d : ℕ, 2285 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨3, 67, 0, 0, by norm_num⟩
private theorem exists_2286 : ∃ a b c d : ℕ, 2286 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨3, 67, 1, 0, by norm_num⟩
private theorem exists_2287 : ∃ a b c d : ℕ, 2287 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨35, 57, 2, 0, by norm_num⟩
private theorem exists_2288 : ∃ a b c d : ℕ, 2288 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨3, 67, 2, 0, by norm_num⟩
private theorem exists_2289 : ∃ a b c d : ℕ, 2289 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 67, 0, 0, by norm_num⟩
private theorem exists_2290 : ∃ a b c d : ℕ, 2290 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨12, 66, 0, 0, by norm_num⟩
private theorem exists_2291 : ∃ a b c d : ℕ, 2291 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨20, 64, 0, 0, by norm_num⟩
private theorem exists_2292 : ∃ a b c d : ℕ, 2292 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨20, 64, 1, 0, by norm_num⟩
private theorem exists_2293 : ∃ a b c d : ℕ, 2293 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨23, 63, 0, 0, by norm_num⟩
private theorem exists_2294 : ∃ a b c d : ℕ, 2294 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 67, 0, 0, by norm_num⟩
private theorem exists_2295 : ∃ a b c d : ℕ, 2295 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 67, 1, 0, by norm_num⟩
private theorem exists_2296 : ∃ a b c d : ℕ, 2296 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨30, 60, 0, 0, by norm_num⟩
private theorem exists_2297 : ∃ a b c d : ℕ, 2297 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨30, 60, 1, 0, by norm_num⟩
private theorem exists_2298 : ∃ a b c d : ℕ, 2298 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨28, 61, 0, 0, by norm_num⟩
private theorem exists_2299 : ∃ a b c d : ℕ, 2299 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨17, 65, 0, 0, by norm_num⟩
private theorem exists_2300 : ∃ a b c d : ℕ, 2300 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨6, 67, 0, 0, by norm_num⟩
private theorem exists_2301 : ∃ a b c d : ℕ, 2301 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨6, 67, 1, 0, by norm_num⟩
private theorem exists_2302 : ∃ a b c d : ℕ, 2302 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨17, 65, 2, 0, by norm_num⟩
private theorem exists_2303 : ∃ a b c d : ℕ, 2303 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨13, 66, 0, 0, by norm_num⟩
private theorem exists_2304 : ∃ a b c d : ℕ, 2304 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨13, 66, 1, 0, by norm_num⟩
private theorem exists_2305 : ∃ a b c d : ℕ, 2305 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨26, 62, 0, 0, by norm_num⟩
private theorem exists_2306 : ∃ a b c d : ℕ, 2306 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨40, 54, 0, 0, by norm_num⟩
private theorem exists_2307 : ∃ a b c d : ℕ, 2307 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 67, 0, 0, by norm_num⟩
private theorem exists_2308 : ∃ a b c d : ℕ, 2308 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 67, 1, 0, by norm_num⟩
private theorem exists_2309 : ∃ a b c d : ℕ, 2309 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨40, 54, 2, 0, by norm_num⟩
private theorem exists_2310 : ∃ a b c d : ℕ, 2310 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 67, 2, 0, by norm_num⟩
private theorem exists_2311 : ∃ a b c d : ℕ, 2311 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨45, 50, 0, 0, by norm_num⟩
private theorem exists_2312 : ∃ a b c d : ℕ, 2312 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨21, 64, 0, 0, by norm_num⟩
private theorem exists_2313 : ∃ a b c d : ℕ, 2313 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨21, 64, 1, 0, by norm_num⟩
private theorem exists_2314 : ∃ a b c d : ℕ, 2314 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨45, 50, 2, 0, by norm_num⟩
private theorem exists_2315 : ∃ a b c d : ℕ, 2315 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨8, 67, 0, 0, by norm_num⟩
private theorem exists_2316 : ∃ a b c d : ℕ, 2316 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨8, 67, 1, 0, by norm_num⟩
private theorem exists_2317 : ∃ a b c d : ℕ, 2317 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨14, 66, 0, 0, by norm_num⟩
private theorem exists_2318 : ∃ a b c d : ℕ, 2318 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨14, 66, 1, 0, by norm_num⟩
private theorem exists_2319 : ∃ a b c d : ℕ, 2319 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨21, 64, 3, 0, by norm_num⟩
private theorem exists_2320 : ∃ a b c d : ℕ, 2320 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨36, 57, 0, 0, by norm_num⟩
private theorem exists_2321 : ∃ a b c d : ℕ, 2321 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨39, 55, 0, 0, by norm_num⟩
private theorem exists_2322 : ∃ a b c d : ℕ, 2322 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨39, 55, 1, 0, by norm_num⟩
private theorem exists_2323 : ∃ a b c d : ℕ, 2323 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨36, 57, 2, 0, by norm_num⟩
private theorem exists_2324 : ∃ a b c d : ℕ, 2324 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨9, 67, 0, 0, by norm_num⟩
private theorem exists_2325 : ∃ a b c d : ℕ, 2325 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨43, 52, 0, 0, by norm_num⟩
private theorem exists_2326 : ∃ a b c d : ℕ, 2326 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨43, 52, 1, 0, by norm_num⟩
private theorem exists_2327 : ∃ a b c d : ℕ, 2327 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨29, 61, 0, 0, by norm_num⟩
private theorem exists_2328 : ∃ a b c d : ℕ, 2328 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨29, 61, 1, 0, by norm_num⟩
private theorem exists_2329 : ∃ a b c d : ℕ, 2329 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨28, 61, 5, 0, by norm_num⟩
private theorem exists_2330 : ∃ a b c d : ℕ, 2330 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨29, 61, 2, 0, by norm_num⟩
private theorem exists_2331 : ∃ a b c d : ℕ, 2331 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨9, 67, 3, 0, by norm_num⟩
private theorem exists_2332 : ∃ a b c d : ℕ, 2332 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨15, 66, 0, 0, by norm_num⟩
private theorem exists_2333 : ∃ a b c d : ℕ, 2333 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨15, 66, 1, 0, by norm_num⟩
private theorem exists_2334 : ∃ a b c d : ℕ, 2334 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨10, 67, 0, 0, by norm_num⟩
private theorem exists_2335 : ∃ a b c d : ℕ, 2335 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨42, 53, 0, 0, by norm_num⟩
private theorem exists_2336 : ∃ a b c d : ℕ, 2336 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨19, 65, 0, 0, by norm_num⟩
private theorem exists_2337 : ∃ a b c d : ℕ, 2337 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨19, 65, 1, 0, by norm_num⟩
private theorem exists_2338 : ∃ a b c d : ℕ, 2338 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨38, 56, 0, 0, by norm_num⟩
private theorem exists_2339 : ∃ a b c d : ℕ, 2339 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨38, 56, 1, 0, by norm_num⟩
private theorem exists_2340 : ∃ a b c d : ℕ, 2340 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨43, 52, 4, 0, by norm_num⟩
private theorem exists_2341 : ∃ a b c d : ℕ, 2341 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨38, 56, 2, 0, by norm_num⟩
private theorem exists_2342 : ∃ a b c d : ℕ, 2342 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨25, 63, 0, 0, by norm_num⟩
private theorem exists_2343 : ∃ a b c d : ℕ, 2343 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨25, 63, 1, 0, by norm_num⟩
private theorem exists_2344 : ∃ a b c d : ℕ, 2344 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨16, 64, 7, 0, by norm_num⟩
private theorem exists_2345 : ∃ a b c d : ℕ, 2345 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨11, 67, 0, 0, by norm_num⟩
private theorem exists_2346 : ∃ a b c d : ℕ, 2346 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨11, 67, 1, 0, by norm_num⟩
private theorem exists_2347 : ∃ a b c d : ℕ, 2347 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨0, 68, 0, 0, by norm_num⟩
private theorem exists_2348 : ∃ a b c d : ℕ, 2348 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨1, 68, 0, 0, by norm_num⟩
private theorem exists_2349 : ∃ a b c d : ℕ, 2349 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨1, 68, 1, 0, by norm_num⟩
private theorem exists_2350 : ∃ a b c d : ℕ, 2350 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨2, 68, 0, 0, by norm_num⟩
private theorem exists_2351 : ∃ a b c d : ℕ, 2351 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨2, 68, 1, 0, by norm_num⟩
private theorem exists_2352 : ∃ a b c d : ℕ, 2352 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨11, 67, 3, 0, by norm_num⟩
private theorem exists_2353 : ∃ a b c d : ℕ, 2353 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨3, 68, 0, 0, by norm_num⟩
private theorem exists_2354 : ∃ a b c d : ℕ, 2354 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨47, 49, 0, 0, by norm_num⟩
private theorem exists_2355 : ∃ a b c d : ℕ, 2355 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨47, 49, 1, 0, by norm_num⟩
private theorem exists_2356 : ∃ a b c d : ℕ, 2356 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨20, 65, 0, 0, by norm_num⟩
private theorem exists_2357 : ∃ a b c d : ℕ, 2357 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 68, 0, 0, by norm_num⟩
private theorem exists_2358 : ∃ a b c d : ℕ, 2358 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 68, 1, 0, by norm_num⟩
private theorem exists_2359 : ∃ a b c d : ℕ, 2359 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨32, 60, 0, 0, by norm_num⟩
private theorem exists_2360 : ∃ a b c d : ℕ, 2360 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨28, 62, 0, 0, by norm_num⟩
private theorem exists_2361 : ∃ a b c d : ℕ, 2361 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨40, 55, 0, 0, by norm_num⟩
private theorem exists_2362 : ∃ a b c d : ℕ, 2362 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 68, 0, 0, by norm_num⟩
private theorem exists_2363 : ∃ a b c d : ℕ, 2363 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 68, 1, 0, by norm_num⟩
private theorem exists_2364 : ∃ a b c d : ℕ, 2364 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨40, 55, 2, 0, by norm_num⟩
private theorem exists_2365 : ∃ a b c d : ℕ, 2365 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨17, 66, 0, 0, by norm_num⟩
private theorem exists_2366 : ∃ a b c d : ℕ, 2366 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨34, 59, 0, 0, by norm_num⟩
private theorem exists_2367 : ∃ a b c d : ℕ, 2367 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨34, 59, 1, 0, by norm_num⟩
private theorem exists_2368 : ∃ a b c d : ℕ, 2368 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨6, 68, 0, 0, by norm_num⟩
private theorem exists_2369 : ∃ a b c d : ℕ, 2369 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨44, 52, 0, 0, by norm_num⟩
private theorem exists_2370 : ∃ a b c d : ℕ, 2370 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨13, 67, 0, 0, by norm_num⟩

private theorem block_2221_2245 (n : ℕ) (hlo : 2221 ≤ n) (hhi : n ≤ 2245) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  interval_cases n
  · exact exists_2221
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
private theorem block_2246_2270 (n : ℕ) (hlo : 2246 ≤ n) (hhi : n ≤ 2270) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  interval_cases n
  · exact exists_2246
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
private theorem block_2271_2295 (n : ℕ) (hlo : 2271 ≤ n) (hhi : n ≤ 2295) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  interval_cases n
  · exact exists_2271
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
private theorem block_2296_2320 (n : ℕ) (hlo : 2296 ≤ n) (hhi : n ≤ 2320) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  interval_cases n
  · exact exists_2296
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
private theorem block_2321_2345 (n : ℕ) (hlo : 2321 ≤ n) (hhi : n ≤ 2345) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  interval_cases n
  · exact exists_2321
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
private theorem block_2346_2370 (n : ℕ) (hlo : 2346 ≤ n) (hhi : n ≤ 2370) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  interval_cases n
  · exact exists_2346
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

private theorem of_range (n : ℕ) (hlo : 2221 ≤ n) (hN : n ≤ 2370) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  rcases Nat.lt_or_ge n 2246 with h2246 | h2246
  · exact block_2221_2245 n hlo (Nat.lt_succ_iff.mp h2246)
  rcases Nat.lt_or_ge n 2271 with h2271 | h2271
  · exact block_2246_2270 n h2246 (Nat.lt_succ_iff.mp h2271)
  rcases Nat.lt_or_ge n 2296 with h2296 | h2296
  · exact block_2271_2295 n h2271 (Nat.lt_succ_iff.mp h2296)
  rcases Nat.lt_or_ge n 2321 with h2321 | h2321
  · exact block_2296_2320 n h2296 (Nat.lt_succ_iff.mp h2321)
  rcases Nat.lt_or_ge n 2346 with h2346 | h2346
  · exact block_2321_2345 n h2321 (Nat.lt_succ_iff.mp h2346)
  exact block_2346_2370 n h2346 hN

def H1 : Prop := ∀ n : ℕ, 2220 < n → n ≤ 2370 → ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d)

def H2 : Prop := ∀ n : ℕ, 2370 < n → ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d)

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 2221 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a308621_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 2370
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a308621_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
