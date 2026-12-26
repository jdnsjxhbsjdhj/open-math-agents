import OMAReductions.R_oeis_a219026_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a219026.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 2350 (cases in [2201, 2350]). -/

namespace OMA.R_oeis_a219026_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_2201 (ho : Odd 2201) : ∃ p : ℕ, p ≤ 2201 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2201 - p) ∧ Nat.Prime (2 * 2201 + p - 2) :=
  ⟨113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2202 (ho : Odd 2202) : ∃ p : ℕ, p ≤ 2202 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2202 - p) ∧ Nat.Prime (2 * 2202 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2203 (ho : Odd 2203) : ∃ p : ℕ, p ≤ 2203 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2203 - p) ∧ Nat.Prime (2 * 2203 + p - 2) :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2204 (ho : Odd 2204) : ∃ p : ℕ, p ≤ 2204 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2204 - p) ∧ Nat.Prime (2 * 2204 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2205 (ho : Odd 2205) : ∃ p : ℕ, p ≤ 2205 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2205 - p) ∧ Nat.Prime (2 * 2205 + p - 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2206 (ho : Odd 2206) : ∃ p : ℕ, p ≤ 2206 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2206 - p) ∧ Nat.Prime (2 * 2206 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2207 (ho : Odd 2207) : ∃ p : ℕ, p ≤ 2207 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2207 - p) ∧ Nat.Prime (2 * 2207 + p - 2) :=
  ⟨401, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2208 (ho : Odd 2208) : ∃ p : ℕ, p ≤ 2208 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2208 - p) ∧ Nat.Prime (2 * 2208 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2209 (ho : Odd 2209) : ∃ p : ℕ, p ≤ 2209 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2209 - p) ∧ Nat.Prime (2 * 2209 + p - 2) :=
  ⟨241, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2210 (ho : Odd 2210) : ∃ p : ℕ, p ≤ 2210 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2210 - p) ∧ Nat.Prime (2 * 2210 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2211 (ho : Odd 2211) : ∃ p : ℕ, p ≤ 2211 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2211 - p) ∧ Nat.Prime (2 * 2211 + p - 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2212 (ho : Odd 2212) : ∃ p : ℕ, p ≤ 2212 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2212 - p) ∧ Nat.Prime (2 * 2212 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2213 (ho : Odd 2213) : ∃ p : ℕ, p ≤ 2213 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2213 - p) ∧ Nat.Prime (2 * 2213 + p - 2) :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2214 (ho : Odd 2214) : ∃ p : ℕ, p ≤ 2214 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2214 - p) ∧ Nat.Prime (2 * 2214 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2215 (ho : Odd 2215) : ∃ p : ℕ, p ≤ 2215 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2215 - p) ∧ Nat.Prime (2 * 2215 + p - 2) :=
  ⟨211, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2216 (ho : Odd 2216) : ∃ p : ℕ, p ≤ 2216 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2216 - p) ∧ Nat.Prime (2 * 2216 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2217 (ho : Odd 2217) : ∃ p : ℕ, p ≤ 2217 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2217 - p) ∧ Nat.Prime (2 * 2217 + p - 2) :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2218 (ho : Odd 2218) : ∃ p : ℕ, p ≤ 2218 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2218 - p) ∧ Nat.Prime (2 * 2218 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2219 (ho : Odd 2219) : ∃ p : ℕ, p ≤ 2219 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2219 - p) ∧ Nat.Prime (2 * 2219 + p - 2) :=
  ⟨47, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2220 (ho : Odd 2220) : ∃ p : ℕ, p ≤ 2220 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2220 - p) ∧ Nat.Prime (2 * 2220 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2221 (ho : Odd 2221) : ∃ p : ℕ, p ≤ 2221 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2221 - p) ∧ Nat.Prime (2 * 2221 + p - 2) :=
  ⟨79, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2222 (ho : Odd 2222) : ∃ p : ℕ, p ≤ 2222 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2222 - p) ∧ Nat.Prime (2 * 2222 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2223 (ho : Odd 2223) : ∃ p : ℕ, p ≤ 2223 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2223 - p) ∧ Nat.Prime (2 * 2223 + p - 2) :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2224 (ho : Odd 2224) : ∃ p : ℕ, p ≤ 2224 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2224 - p) ∧ Nat.Prime (2 * 2224 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2225 (ho : Odd 2225) : ∃ p : ℕ, p ≤ 2225 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2225 - p) ∧ Nat.Prime (2 * 2225 + p - 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2226 (ho : Odd 2226) : ∃ p : ℕ, p ≤ 2226 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2226 - p) ∧ Nat.Prime (2 * 2226 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2227 (ho : Odd 2227) : ∃ p : ℕ, p ≤ 2227 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2227 - p) ∧ Nat.Prime (2 * 2227 + p - 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2228 (ho : Odd 2228) : ∃ p : ℕ, p ≤ 2228 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2228 - p) ∧ Nat.Prime (2 * 2228 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2229 (ho : Odd 2229) : ∃ p : ℕ, p ≤ 2229 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2229 - p) ∧ Nat.Prime (2 * 2229 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2230 (ho : Odd 2230) : ∃ p : ℕ, p ≤ 2230 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2230 - p) ∧ Nat.Prime (2 * 2230 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2231 (ho : Odd 2231) : ∃ p : ℕ, p ≤ 2231 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2231 - p) ∧ Nat.Prime (2 * 2231 + p - 2) :=
  ⟨53, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2232 (ho : Odd 2232) : ∃ p : ℕ, p ≤ 2232 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2232 - p) ∧ Nat.Prime (2 * 2232 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2233 (ho : Odd 2233) : ∃ p : ℕ, p ≤ 2233 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2233 - p) ∧ Nat.Prime (2 * 2233 + p - 2) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2234 (ho : Odd 2234) : ∃ p : ℕ, p ≤ 2234 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2234 - p) ∧ Nat.Prime (2 * 2234 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2235 (ho : Odd 2235) : ∃ p : ℕ, p ≤ 2235 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2235 - p) ∧ Nat.Prime (2 * 2235 + p - 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2236 (ho : Odd 2236) : ∃ p : ℕ, p ≤ 2236 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2236 - p) ∧ Nat.Prime (2 * 2236 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2237 (ho : Odd 2237) : ∃ p : ℕ, p ≤ 2237 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2237 - p) ∧ Nat.Prime (2 * 2237 + p - 2) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2238 (ho : Odd 2238) : ∃ p : ℕ, p ≤ 2238 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2238 - p) ∧ Nat.Prime (2 * 2238 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2239 (ho : Odd 2239) : ∃ p : ℕ, p ≤ 2239 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2239 - p) ∧ Nat.Prime (2 * 2239 + p - 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2240 (ho : Odd 2240) : ∃ p : ℕ, p ≤ 2240 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2240 - p) ∧ Nat.Prime (2 * 2240 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2241 (ho : Odd 2241) : ∃ p : ℕ, p ≤ 2241 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2241 - p) ∧ Nat.Prime (2 * 2241 + p - 2) :=
  ⟨193, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2242 (ho : Odd 2242) : ∃ p : ℕ, p ≤ 2242 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2242 - p) ∧ Nat.Prime (2 * 2242 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2243 (ho : Odd 2243) : ∃ p : ℕ, p ≤ 2243 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2243 - p) ∧ Nat.Prime (2 * 2243 + p - 2) :=
  ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2244 (ho : Odd 2244) : ∃ p : ℕ, p ≤ 2244 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2244 - p) ∧ Nat.Prime (2 * 2244 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2245 (ho : Odd 2245) : ∃ p : ℕ, p ≤ 2245 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2245 - p) ∧ Nat.Prime (2 * 2245 + p - 2) :=
  ⟨151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2246 (ho : Odd 2246) : ∃ p : ℕ, p ≤ 2246 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2246 - p) ∧ Nat.Prime (2 * 2246 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2247 (ho : Odd 2247) : ∃ p : ℕ, p ≤ 2247 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2247 - p) ∧ Nat.Prime (2 * 2247 + p - 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2248 (ho : Odd 2248) : ∃ p : ℕ, p ≤ 2248 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2248 - p) ∧ Nat.Prime (2 * 2248 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2249 (ho : Odd 2249) : ∃ p : ℕ, p ≤ 2249 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2249 - p) ∧ Nat.Prime (2 * 2249 + p - 2) :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2250 (ho : Odd 2250) : ∃ p : ℕ, p ≤ 2250 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2250 - p) ∧ Nat.Prime (2 * 2250 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2251 (ho : Odd 2251) : ∃ p : ℕ, p ≤ 2251 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2251 - p) ∧ Nat.Prime (2 * 2251 + p - 2) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2252 (ho : Odd 2252) : ∃ p : ℕ, p ≤ 2252 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2252 - p) ∧ Nat.Prime (2 * 2252 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2253 (ho : Odd 2253) : ∃ p : ℕ, p ≤ 2253 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2253 - p) ∧ Nat.Prime (2 * 2253 + p - 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2254 (ho : Odd 2254) : ∃ p : ℕ, p ≤ 2254 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2254 - p) ∧ Nat.Prime (2 * 2254 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2255 (ho : Odd 2255) : ∃ p : ℕ, p ≤ 2255 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2255 - p) ∧ Nat.Prime (2 * 2255 + p - 2) :=
  ⟨53, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2256 (ho : Odd 2256) : ∃ p : ℕ, p ≤ 2256 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2256 - p) ∧ Nat.Prime (2 * 2256 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2257 (ho : Odd 2257) : ∃ p : ℕ, p ≤ 2257 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2257 - p) ∧ Nat.Prime (2 * 2257 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2258 (ho : Odd 2258) : ∃ p : ℕ, p ≤ 2258 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2258 - p) ∧ Nat.Prime (2 * 2258 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2259 (ho : Odd 2259) : ∃ p : ℕ, p ≤ 2259 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2259 - p) ∧ Nat.Prime (2 * 2259 + p - 2) :=
  ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2260 (ho : Odd 2260) : ∃ p : ℕ, p ≤ 2260 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2260 - p) ∧ Nat.Prime (2 * 2260 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2261 (ho : Odd 2261) : ∃ p : ℕ, p ≤ 2261 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2261 - p) ∧ Nat.Prime (2 * 2261 + p - 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2262 (ho : Odd 2262) : ∃ p : ℕ, p ≤ 2262 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2262 - p) ∧ Nat.Prime (2 * 2262 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2263 (ho : Odd 2263) : ∃ p : ℕ, p ≤ 2263 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2263 - p) ∧ Nat.Prime (2 * 2263 + p - 2) :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2264 (ho : Odd 2264) : ∃ p : ℕ, p ≤ 2264 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2264 - p) ∧ Nat.Prime (2 * 2264 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2265 (ho : Odd 2265) : ∃ p : ℕ, p ≤ 2265 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2265 - p) ∧ Nat.Prime (2 * 2265 + p - 2) :=
  ⟨109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2266 (ho : Odd 2266) : ∃ p : ℕ, p ≤ 2266 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2266 - p) ∧ Nat.Prime (2 * 2266 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2267 (ho : Odd 2267) : ∃ p : ℕ, p ≤ 2267 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2267 - p) ∧ Nat.Prime (2 * 2267 + p - 2) :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2268 (ho : Odd 2268) : ∃ p : ℕ, p ≤ 2268 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2268 - p) ∧ Nat.Prime (2 * 2268 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2269 (ho : Odd 2269) : ∃ p : ℕ, p ≤ 2269 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2269 - p) ∧ Nat.Prime (2 * 2269 + p - 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2270 (ho : Odd 2270) : ∃ p : ℕ, p ≤ 2270 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2270 - p) ∧ Nat.Prime (2 * 2270 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2271 (ho : Odd 2271) : ∃ p : ℕ, p ≤ 2271 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2271 - p) ∧ Nat.Prime (2 * 2271 + p - 2) :=
  ⟨151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2272 (ho : Odd 2272) : ∃ p : ℕ, p ≤ 2272 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2272 - p) ∧ Nat.Prime (2 * 2272 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2273 (ho : Odd 2273) : ∃ p : ℕ, p ≤ 2273 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2273 - p) ∧ Nat.Prime (2 * 2273 + p - 2) :=
  ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2274 (ho : Odd 2274) : ∃ p : ℕ, p ≤ 2274 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2274 - p) ∧ Nat.Prime (2 * 2274 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2275 (ho : Odd 2275) : ∃ p : ℕ, p ≤ 2275 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2275 - p) ∧ Nat.Prime (2 * 2275 + p - 2) :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2276 (ho : Odd 2276) : ∃ p : ℕ, p ≤ 2276 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2276 - p) ∧ Nat.Prime (2 * 2276 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2277 (ho : Odd 2277) : ∃ p : ℕ, p ≤ 2277 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2277 - p) ∧ Nat.Prime (2 * 2277 + p - 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2278 (ho : Odd 2278) : ∃ p : ℕ, p ≤ 2278 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2278 - p) ∧ Nat.Prime (2 * 2278 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2279 (ho : Odd 2279) : ∃ p : ℕ, p ≤ 2279 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2279 - p) ∧ Nat.Prime (2 * 2279 + p - 2) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2280 (ho : Odd 2280) : ∃ p : ℕ, p ≤ 2280 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2280 - p) ∧ Nat.Prime (2 * 2280 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2281 (ho : Odd 2281) : ∃ p : ℕ, p ≤ 2281 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2281 - p) ∧ Nat.Prime (2 * 2281 + p - 2) :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2282 (ho : Odd 2282) : ∃ p : ℕ, p ≤ 2282 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2282 - p) ∧ Nat.Prime (2 * 2282 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2283 (ho : Odd 2283) : ∃ p : ℕ, p ≤ 2283 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2283 - p) ∧ Nat.Prime (2 * 2283 + p - 2) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2284 (ho : Odd 2284) : ∃ p : ℕ, p ≤ 2284 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2284 - p) ∧ Nat.Prime (2 * 2284 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2285 (ho : Odd 2285) : ∃ p : ℕ, p ≤ 2285 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2285 - p) ∧ Nat.Prime (2 * 2285 + p - 2) :=
  ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2286 (ho : Odd 2286) : ∃ p : ℕ, p ≤ 2286 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2286 - p) ∧ Nat.Prime (2 * 2286 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2287 (ho : Odd 2287) : ∃ p : ℕ, p ≤ 2287 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2287 - p) ∧ Nat.Prime (2 * 2287 + p - 2) :=
  ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2288 (ho : Odd 2288) : ∃ p : ℕ, p ≤ 2288 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2288 - p) ∧ Nat.Prime (2 * 2288 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2289 (ho : Odd 2289) : ∃ p : ℕ, p ≤ 2289 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2289 - p) ∧ Nat.Prime (2 * 2289 + p - 2) :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2290 (ho : Odd 2290) : ∃ p : ℕ, p ≤ 2290 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2290 - p) ∧ Nat.Prime (2 * 2290 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2291 (ho : Odd 2291) : ∃ p : ℕ, p ≤ 2291 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2291 - p) ∧ Nat.Prime (2 * 2291 + p - 2) :=
  ⟨59, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2292 (ho : Odd 2292) : ∃ p : ℕ, p ≤ 2292 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2292 - p) ∧ Nat.Prime (2 * 2292 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2293 (ho : Odd 2293) : ∃ p : ℕ, p ≤ 2293 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2293 - p) ∧ Nat.Prime (2 * 2293 + p - 2) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2294 (ho : Odd 2294) : ∃ p : ℕ, p ≤ 2294 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2294 - p) ∧ Nat.Prime (2 * 2294 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2295 (ho : Odd 2295) : ∃ p : ℕ, p ≤ 2295 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2295 - p) ∧ Nat.Prime (2 * 2295 + p - 2) :=
  ⟨199, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2296 (ho : Odd 2296) : ∃ p : ℕ, p ≤ 2296 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2296 - p) ∧ Nat.Prime (2 * 2296 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2297 (ho : Odd 2297) : ∃ p : ℕ, p ≤ 2297 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2297 - p) ∧ Nat.Prime (2 * 2297 + p - 2) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2298 (ho : Odd 2298) : ∃ p : ℕ, p ≤ 2298 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2298 - p) ∧ Nat.Prime (2 * 2298 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2299 (ho : Odd 2299) : ∃ p : ℕ, p ≤ 2299 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2299 - p) ∧ Nat.Prime (2 * 2299 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2300 (ho : Odd 2300) : ∃ p : ℕ, p ≤ 2300 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2300 - p) ∧ Nat.Prime (2 * 2300 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2301 (ho : Odd 2301) : ∃ p : ℕ, p ≤ 2301 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2301 - p) ∧ Nat.Prime (2 * 2301 + p - 2) :=
  ⟨79, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2302 (ho : Odd 2302) : ∃ p : ℕ, p ≤ 2302 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2302 - p) ∧ Nat.Prime (2 * 2302 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2303 (ho : Odd 2303) : ∃ p : ℕ, p ≤ 2303 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2303 - p) ∧ Nat.Prime (2 * 2303 + p - 2) :=
  ⟨59, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2304 (ho : Odd 2304) : ∃ p : ℕ, p ≤ 2304 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2304 - p) ∧ Nat.Prime (2 * 2304 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2305 (ho : Odd 2305) : ∃ p : ℕ, p ≤ 2305 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2305 - p) ∧ Nat.Prime (2 * 2305 + p - 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2306 (ho : Odd 2306) : ∃ p : ℕ, p ≤ 2306 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2306 - p) ∧ Nat.Prime (2 * 2306 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2307 (ho : Odd 2307) : ∃ p : ℕ, p ≤ 2307 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2307 - p) ∧ Nat.Prime (2 * 2307 + p - 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2308 (ho : Odd 2308) : ∃ p : ℕ, p ≤ 2308 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2308 - p) ∧ Nat.Prime (2 * 2308 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2309 (ho : Odd 2309) : ∃ p : ℕ, p ≤ 2309 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2309 - p) ∧ Nat.Prime (2 * 2309 + p - 2) :=
  ⟨167, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2310 (ho : Odd 2310) : ∃ p : ℕ, p ≤ 2310 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2310 - p) ∧ Nat.Prime (2 * 2310 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2311 (ho : Odd 2311) : ∃ p : ℕ, p ≤ 2311 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2311 - p) ∧ Nat.Prime (2 * 2311 + p - 2) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2312 (ho : Odd 2312) : ∃ p : ℕ, p ≤ 2312 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2312 - p) ∧ Nat.Prime (2 * 2312 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2313 (ho : Odd 2313) : ∃ p : ℕ, p ≤ 2313 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2313 - p) ∧ Nat.Prime (2 * 2313 + p - 2) :=
  ⟨79, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2314 (ho : Odd 2314) : ∃ p : ℕ, p ≤ 2314 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2314 - p) ∧ Nat.Prime (2 * 2314 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2315 (ho : Odd 2315) : ∃ p : ℕ, p ≤ 2315 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2315 - p) ∧ Nat.Prime (2 * 2315 + p - 2) :=
  ⟨173, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2316 (ho : Odd 2316) : ∃ p : ℕ, p ≤ 2316 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2316 - p) ∧ Nat.Prime (2 * 2316 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2317 (ho : Odd 2317) : ∃ p : ℕ, p ≤ 2317 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2317 - p) ∧ Nat.Prime (2 * 2317 + p - 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2318 (ho : Odd 2318) : ∃ p : ℕ, p ≤ 2318 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2318 - p) ∧ Nat.Prime (2 * 2318 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2319 (ho : Odd 2319) : ∃ p : ℕ, p ≤ 2319 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2319 - p) ∧ Nat.Prime (2 * 2319 + p - 2) :=
  ⟨157, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2320 (ho : Odd 2320) : ∃ p : ℕ, p ≤ 2320 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2320 - p) ∧ Nat.Prime (2 * 2320 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2321 (ho : Odd 2321) : ∃ p : ℕ, p ≤ 2321 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2321 - p) ∧ Nat.Prime (2 * 2321 + p - 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2322 (ho : Odd 2322) : ∃ p : ℕ, p ≤ 2322 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2322 - p) ∧ Nat.Prime (2 * 2322 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2323 (ho : Odd 2323) : ∃ p : ℕ, p ≤ 2323 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2323 - p) ∧ Nat.Prime (2 * 2323 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2324 (ho : Odd 2324) : ∃ p : ℕ, p ≤ 2324 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2324 - p) ∧ Nat.Prime (2 * 2324 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2325 (ho : Odd 2325) : ∃ p : ℕ, p ≤ 2325 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2325 - p) ∧ Nat.Prime (2 * 2325 + p - 2) :=
  ⟨103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2326 (ho : Odd 2326) : ∃ p : ℕ, p ≤ 2326 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2326 - p) ∧ Nat.Prime (2 * 2326 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2327 (ho : Odd 2327) : ∃ p : ℕ, p ≤ 2327 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2327 - p) ∧ Nat.Prime (2 * 2327 + p - 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2328 (ho : Odd 2328) : ∃ p : ℕ, p ≤ 2328 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2328 - p) ∧ Nat.Prime (2 * 2328 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2329 (ho : Odd 2329) : ∃ p : ℕ, p ≤ 2329 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2329 - p) ∧ Nat.Prime (2 * 2329 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2330 (ho : Odd 2330) : ∃ p : ℕ, p ≤ 2330 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2330 - p) ∧ Nat.Prime (2 * 2330 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2331 (ho : Odd 2331) : ∃ p : ℕ, p ≤ 2331 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2331 - p) ∧ Nat.Prime (2 * 2331 + p - 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2332 (ho : Odd 2332) : ∃ p : ℕ, p ≤ 2332 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2332 - p) ∧ Nat.Prime (2 * 2332 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2333 (ho : Odd 2333) : ∃ p : ℕ, p ≤ 2333 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2333 - p) ∧ Nat.Prime (2 * 2333 + p - 2) :=
  ⟨149, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2334 (ho : Odd 2334) : ∃ p : ℕ, p ≤ 2334 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2334 - p) ∧ Nat.Prime (2 * 2334 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2335 (ho : Odd 2335) : ∃ p : ℕ, p ≤ 2335 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2335 - p) ∧ Nat.Prime (2 * 2335 + p - 2) :=
  ⟨163, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2336 (ho : Odd 2336) : ∃ p : ℕ, p ≤ 2336 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2336 - p) ∧ Nat.Prime (2 * 2336 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2337 (ho : Odd 2337) : ∃ p : ℕ, p ≤ 2337 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2337 - p) ∧ Nat.Prime (2 * 2337 + p - 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2338 (ho : Odd 2338) : ∃ p : ℕ, p ≤ 2338 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2338 - p) ∧ Nat.Prime (2 * 2338 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2339 (ho : Odd 2339) : ∃ p : ℕ, p ≤ 2339 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2339 - p) ∧ Nat.Prime (2 * 2339 + p - 2) :=
  ⟨227, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2340 (ho : Odd 2340) : ∃ p : ℕ, p ≤ 2340 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2340 - p) ∧ Nat.Prime (2 * 2340 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2341 (ho : Odd 2341) : ∃ p : ℕ, p ≤ 2341 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2341 - p) ∧ Nat.Prime (2 * 2341 + p - 2) :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2342 (ho : Odd 2342) : ∃ p : ℕ, p ≤ 2342 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2342 - p) ∧ Nat.Prime (2 * 2342 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2343 (ho : Odd 2343) : ∃ p : ℕ, p ≤ 2343 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2343 - p) ∧ Nat.Prime (2 * 2343 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2344 (ho : Odd 2344) : ∃ p : ℕ, p ≤ 2344 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2344 - p) ∧ Nat.Prime (2 * 2344 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2345 (ho : Odd 2345) : ∃ p : ℕ, p ≤ 2345 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2345 - p) ∧ Nat.Prime (2 * 2345 + p - 2) :=
  ⟨41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2346 (ho : Odd 2346) : ∃ p : ℕ, p ≤ 2346 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2346 - p) ∧ Nat.Prime (2 * 2346 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2347 (ho : Odd 2347) : ∃ p : ℕ, p ≤ 2347 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2347 - p) ∧ Nat.Prime (2 * 2347 + p - 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2348 (ho : Odd 2348) : ∃ p : ℕ, p ≤ 2348 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2348 - p) ∧ Nat.Prime (2 * 2348 + p - 2) :=
  by exact absurd ho (by decide)
private theorem exists_2349 (ho : Odd 2349) : ∃ p : ℕ, p ≤ 2349 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2349 - p) ∧ Nat.Prime (2 * 2349 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2350 (ho : Odd 2350) : ∃ p : ℕ, p ≤ 2350 ∧ Nat.Prime p ∧ Nat.Prime (2 * 2350 - p) ∧ Nat.Prime (2 * 2350 + p - 2) :=
  by exact absurd ho (by decide)

private theorem block_2201_2225 (n : ℕ) (hlo : 2201 ≤ n) (hhi : n ≤ 2225) (h0 : 150 < n) (h1 : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_2201 h1
  · exact exists_2202 h1
  · exact exists_2203 h1
  · exact exists_2204 h1
  · exact exists_2205 h1
  · exact exists_2206 h1
  · exact exists_2207 h1
  · exact exists_2208 h1
  · exact exists_2209 h1
  · exact exists_2210 h1
  · exact exists_2211 h1
  · exact exists_2212 h1
  · exact exists_2213 h1
  · exact exists_2214 h1
  · exact exists_2215 h1
  · exact exists_2216 h1
  · exact exists_2217 h1
  · exact exists_2218 h1
  · exact exists_2219 h1
  · exact exists_2220 h1
  · exact exists_2221 h1
  · exact exists_2222 h1
  · exact exists_2223 h1
  · exact exists_2224 h1
  · exact exists_2225 h1
private theorem block_2226_2250 (n : ℕ) (hlo : 2226 ≤ n) (hhi : n ≤ 2250) (h0 : 150 < n) (h1 : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_2226 h1
  · exact exists_2227 h1
  · exact exists_2228 h1
  · exact exists_2229 h1
  · exact exists_2230 h1
  · exact exists_2231 h1
  · exact exists_2232 h1
  · exact exists_2233 h1
  · exact exists_2234 h1
  · exact exists_2235 h1
  · exact exists_2236 h1
  · exact exists_2237 h1
  · exact exists_2238 h1
  · exact exists_2239 h1
  · exact exists_2240 h1
  · exact exists_2241 h1
  · exact exists_2242 h1
  · exact exists_2243 h1
  · exact exists_2244 h1
  · exact exists_2245 h1
  · exact exists_2246 h1
  · exact exists_2247 h1
  · exact exists_2248 h1
  · exact exists_2249 h1
  · exact exists_2250 h1
private theorem block_2251_2275 (n : ℕ) (hlo : 2251 ≤ n) (hhi : n ≤ 2275) (h0 : 150 < n) (h1 : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_2251 h1
  · exact exists_2252 h1
  · exact exists_2253 h1
  · exact exists_2254 h1
  · exact exists_2255 h1
  · exact exists_2256 h1
  · exact exists_2257 h1
  · exact exists_2258 h1
  · exact exists_2259 h1
  · exact exists_2260 h1
  · exact exists_2261 h1
  · exact exists_2262 h1
  · exact exists_2263 h1
  · exact exists_2264 h1
  · exact exists_2265 h1
  · exact exists_2266 h1
  · exact exists_2267 h1
  · exact exists_2268 h1
  · exact exists_2269 h1
  · exact exists_2270 h1
  · exact exists_2271 h1
  · exact exists_2272 h1
  · exact exists_2273 h1
  · exact exists_2274 h1
  · exact exists_2275 h1
private theorem block_2276_2300 (n : ℕ) (hlo : 2276 ≤ n) (hhi : n ≤ 2300) (h0 : 150 < n) (h1 : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_2276 h1
  · exact exists_2277 h1
  · exact exists_2278 h1
  · exact exists_2279 h1
  · exact exists_2280 h1
  · exact exists_2281 h1
  · exact exists_2282 h1
  · exact exists_2283 h1
  · exact exists_2284 h1
  · exact exists_2285 h1
  · exact exists_2286 h1
  · exact exists_2287 h1
  · exact exists_2288 h1
  · exact exists_2289 h1
  · exact exists_2290 h1
  · exact exists_2291 h1
  · exact exists_2292 h1
  · exact exists_2293 h1
  · exact exists_2294 h1
  · exact exists_2295 h1
  · exact exists_2296 h1
  · exact exists_2297 h1
  · exact exists_2298 h1
  · exact exists_2299 h1
  · exact exists_2300 h1
private theorem block_2301_2325 (n : ℕ) (hlo : 2301 ≤ n) (hhi : n ≤ 2325) (h0 : 150 < n) (h1 : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_2301 h1
  · exact exists_2302 h1
  · exact exists_2303 h1
  · exact exists_2304 h1
  · exact exists_2305 h1
  · exact exists_2306 h1
  · exact exists_2307 h1
  · exact exists_2308 h1
  · exact exists_2309 h1
  · exact exists_2310 h1
  · exact exists_2311 h1
  · exact exists_2312 h1
  · exact exists_2313 h1
  · exact exists_2314 h1
  · exact exists_2315 h1
  · exact exists_2316 h1
  · exact exists_2317 h1
  · exact exists_2318 h1
  · exact exists_2319 h1
  · exact exists_2320 h1
  · exact exists_2321 h1
  · exact exists_2322 h1
  · exact exists_2323 h1
  · exact exists_2324 h1
  · exact exists_2325 h1
private theorem block_2326_2350 (n : ℕ) (hlo : 2326 ≤ n) (hhi : n ≤ 2350) (h0 : 150 < n) (h1 : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_2326 h1
  · exact exists_2327 h1
  · exact exists_2328 h1
  · exact exists_2329 h1
  · exact exists_2330 h1
  · exact exists_2331 h1
  · exact exists_2332 h1
  · exact exists_2333 h1
  · exact exists_2334 h1
  · exact exists_2335 h1
  · exact exists_2336 h1
  · exact exists_2337 h1
  · exact exists_2338 h1
  · exact exists_2339 h1
  · exact exists_2340 h1
  · exact exists_2341 h1
  · exact exists_2342 h1
  · exact exists_2343 h1
  · exact exists_2344 h1
  · exact exists_2345 h1
  · exact exists_2346 h1
  · exact exists_2347 h1
  · exact exists_2348 h1
  · exact exists_2349 h1
  · exact exists_2350 h1

private theorem of_range (n : ℕ) (hlo : 2201 ≤ n) (hN : n ≤ 2350) (h0 : 150 < n) (h1 : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  rcases Nat.lt_or_ge n 2226 with h2226 | h2226
  · exact block_2201_2225 n hlo (Nat.lt_succ_iff.mp h2226) h0 h1
  rcases Nat.lt_or_ge n 2251 with h2251 | h2251
  · exact block_2226_2250 n h2226 (Nat.lt_succ_iff.mp h2251) h0 h1
  rcases Nat.lt_or_ge n 2276 with h2276 | h2276
  · exact block_2251_2275 n h2251 (Nat.lt_succ_iff.mp h2276) h0 h1
  rcases Nat.lt_or_ge n 2301 with h2301 | h2301
  · exact block_2276_2300 n h2276 (Nat.lt_succ_iff.mp h2301) h0 h1
  rcases Nat.lt_or_ge n 2326 with h2326 | h2326
  · exact block_2301_2325 n h2301 (Nat.lt_succ_iff.mp h2326) h0 h1
  exact block_2326_2350 n h2326 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 2200 < n → n ≤ 2350 → 150 < n → Odd n → ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2)

def H2 : Prop := ∀ n : ℕ, 2350 < n → 150 < n → Odd n → ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2)

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 2201 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a219026_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 2350
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a219026_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
