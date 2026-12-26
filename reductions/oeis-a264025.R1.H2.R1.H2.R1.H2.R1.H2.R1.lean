import OMAReductions.R_oeis_a264025_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a264025.R1.H2.R1.H2.R1.H2.R1 at n = 2450 (cases in [2301, 2450]). -/

namespace OMA.R_oeis_a264025_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_2301 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2301 ∧ u % 4 = 1 ∧ 8 * (2301 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 65, 119, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2302 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2302 ∧ u % 4 = 1 ∧ 8 * (2302 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 13, 135, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2303 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2303 ∧ u % 4 = 1 ∧ 8 * (2303 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 133, 27, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2304 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2304 ∧ u % 4 = 1 ∧ 8 * (2304 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 65, 119, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2305 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2305 ∧ u % 4 = 1 ∧ 8 * (2305 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 53, 125, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2306 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2306 ∧ u % 4 = 1 ∧ 8 * (2306 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 81, 109, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2307 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2307 ∧ u % 4 = 1 ∧ 8 * (2307 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 69, 117, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2308 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2308 ∧ u % 4 = 1 ∧ 8 * (2308 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 81, 109, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2309 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2309 ∧ u % 4 = 1 ∧ 8 * (2309 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 69, 117, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2310 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2310 ∧ u % 4 = 1 ∧ 8 * (2310 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 53, 125, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2311 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2311 ∧ u % 4 = 1 ∧ 8 * (2311 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 101, 91, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2312 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2312 ∧ u % 4 = 1 ∧ 8 * (2312 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 129, 43, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2313 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2313 ∧ u % 4 = 1 ∧ 8 * (2313 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 101, 91, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2314 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2314 ∧ u % 4 = 1 ∧ 8 * (2314 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 129, 43, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2315 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2315 ∧ u % 4 = 1 ∧ 8 * (2315 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 17, 135, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2316 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2316 ∧ u % 4 = 1 ∧ 8 * (2316 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 101, 91, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2317 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2317 ∧ u % 4 = 1 ∧ 8 * (2317 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 29, 133, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2318 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2318 ∧ u % 4 = 1 ∧ 8 * (2318 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨6, 57, 123, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2319 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2319 ∧ u % 4 = 1 ∧ 8 * (2319 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 29, 133, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2320 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2320 ∧ u % 4 = 1 ∧ 8 * (2320 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 73, 115, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2321 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2321 ∧ u % 4 = 1 ∧ 8 * (2321 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨4, 129, 43, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2322 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2322 ∧ u % 4 = 1 ∧ 8 * (2322 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 73, 115, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2323 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2323 ∧ u % 4 = 1 ∧ 8 * (2323 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨6, 133, 27, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2324 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2324 ∧ u % 4 = 1 ∧ 8 * (2324 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨4, 17, 135, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2325 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2325 ∧ u % 4 = 1 ∧ 8 * (2325 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 105, 87, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2326 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2326 ∧ u % 4 = 1 ∧ 8 * (2326 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨4, 29, 133, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2327 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2327 ∧ u % 4 = 1 ∧ 8 * (2327 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 121, 63, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2328 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2328 ∧ u % 4 = 1 ∧ 8 * (2328 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨11, 73, 113, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2329 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2329 ∧ u % 4 = 1 ∧ 8 * (2329 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 121, 63, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2330 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2330 ∧ u % 4 = 1 ∧ 8 * (2330 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 105, 87, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2331 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2331 ∧ u % 4 = 1 ∧ 8 * (2331 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨5, 29, 133, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2332 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2332 ∧ u % 4 = 1 ∧ 8 * (2332 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 125, 55, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2333 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2333 ∧ u % 4 = 1 ∧ 8 * (2333 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨7, 81, 109, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2334 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2334 ∧ u % 4 = 1 ∧ 8 * (2334 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 21, 135, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2335 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2335 ∧ u % 4 = 1 ∧ 8 * (2335 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 85, 107, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2336 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2336 ∧ u % 4 = 1 ∧ 8 * (2336 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 21, 135, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2337 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2337 ∧ u % 4 = 1 ∧ 8 * (2337 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 85, 107, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2338 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2338 ∧ u % 4 = 1 ∧ 8 * (2338 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 77, 113, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2339 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2339 ∧ u % 4 = 1 ∧ 8 * (2339 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 21, 135, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2340 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2340 ∧ u % 4 = 1 ∧ 8 * (2340 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 77, 113, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2341 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2341 ∧ u % 4 = 1 ∧ 8 * (2341 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨4, 125, 55, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2342 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2342 ∧ u % 4 = 1 ∧ 8 * (2342 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 117, 71, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2343 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2343 ∧ u % 4 = 1 ∧ 8 * (2343 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 77, 113, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2344 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2344 ∧ u % 4 = 1 ∧ 8 * (2344 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 117, 71, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2345 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2345 ∧ u % 4 = 1 ∧ 8 * (2345 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨6, 105, 87, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2346 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2346 ∧ u % 4 = 1 ∧ 8 * (2346 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨5, 125, 55, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2347 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2347 ∧ u % 4 = 1 ∧ 8 * (2347 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 1, 137, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2348 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2348 ∧ u % 4 = 1 ∧ 8 * (2348 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 33, 133, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2349 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2349 ∧ u % 4 = 1 ∧ 8 * (2349 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 1, 137, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2350 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2350 ∧ u % 4 = 1 ∧ 8 * (2350 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 5, 137, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2351 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2351 ∧ u % 4 = 1 ∧ 8 * (2351 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨4, 117, 71, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2352 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2352 ∧ u % 4 = 1 ∧ 8 * (2352 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 5, 137, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2353 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2353 ∧ u % 4 = 1 ∧ 8 * (2353 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 97, 97, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2354 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2354 ∧ u % 4 = 1 ∧ 8 * (2354 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨6, 21, 135, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2355 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2355 ∧ u % 4 = 1 ∧ 8 * (2355 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 97, 97, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2356 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2356 ∧ u % 4 = 1 ∧ 8 * (2356 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 41, 131, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2357 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2357 ∧ u % 4 = 1 ∧ 8 * (2357 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 9, 137, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2358 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2358 ∧ u % 4 = 1 ∧ 8 * (2358 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 41, 131, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2359 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2359 ∧ u % 4 = 1 ∧ 8 * (2359 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 65, 121, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2360 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2360 ∧ u % 4 = 1 ∧ 8 * (2360 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 57, 125, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2361 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2361 ∧ u % 4 = 1 ∧ 8 * (2361 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 81, 111, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2362 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2362 ∧ u % 4 = 1 ∧ 8 * (2362 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 137, 11, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2363 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2363 ∧ u % 4 = 1 ∧ 8 * (2363 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 81, 111, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2364 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2364 ∧ u % 4 = 1 ∧ 8 * (2364 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 137, 11, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2365 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2365 ∧ u % 4 = 1 ∧ 8 * (2365 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 133, 35, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2366 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2366 ∧ u % 4 = 1 ∧ 8 * (2366 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 69, 119, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2367 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2367 ∧ u % 4 = 1 ∧ 8 * (2367 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 133, 35, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2368 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2368 ∧ u % 4 = 1 ∧ 8 * (2368 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 13, 137, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2369 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2369 ∧ u % 4 = 1 ∧ 8 * (2369 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 89, 105, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2370 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2370 ∧ u % 4 = 1 ∧ 8 * (2370 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 13, 137, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2371 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2371 ∧ u % 4 = 1 ∧ 8 * (2371 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 89, 105, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2372 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2372 ∧ u % 4 = 1 ∧ 8 * (2372 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨11, 69, 117, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2373 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2373 ∧ u % 4 = 1 ∧ 8 * (2373 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 13, 137, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2374 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2374 ∧ u % 4 = 1 ∧ 8 * (2374 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 89, 105, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2375 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2375 ∧ u % 4 = 1 ∧ 8 * (2375 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 137, 15, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2376 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2376 ∧ u % 4 = 1 ∧ 8 * (2376 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨5, 137, 11, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2377 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2377 ∧ u % 4 = 1 ∧ 8 * (2377 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 113, 79, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2378 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2378 ∧ u % 4 = 1 ∧ 8 * (2378 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 73, 117, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2379 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2379 ∧ u % 4 = 1 ∧ 8 * (2379 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 113, 79, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2380 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2380 ∧ u % 4 = 1 ∧ 8 * (2380 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 73, 117, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2381 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2381 ∧ u % 4 = 1 ∧ 8 * (2381 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 49, 129, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2382 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2382 ∧ u % 4 = 1 ∧ 8 * (2382 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 113, 79, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2383 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2383 ∧ u % 4 = 1 ∧ 8 * (2383 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 17, 137, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2384 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2384 ∧ u % 4 = 1 ∧ 8 * (2384 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 29, 135, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2385 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2385 ∧ u % 4 = 1 ∧ 8 * (2385 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 17, 137, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2386 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2386 ∧ u % 4 = 1 ∧ 8 * (2386 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 29, 135, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2387 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2387 ∧ u % 4 = 1 ∧ 8 * (2387 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨4, 73, 117, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2388 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2388 ∧ u % 4 = 1 ∧ 8 * (2388 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 17, 137, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2389 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2389 ∧ u % 4 = 1 ∧ 8 * (2389 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 85, 109, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2390 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2390 ∧ u % 4 = 1 ∧ 8 * (2390 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨4, 49, 129, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2391 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2391 ∧ u % 4 = 1 ∧ 8 * (2391 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 85, 109, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2392 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2392 ∧ u % 4 = 1 ∧ 8 * (2392 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 121, 67, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2393 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2393 ∧ u % 4 = 1 ∧ 8 * (2393 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨4, 29, 135, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2394 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2394 ∧ u % 4 = 1 ∧ 8 * (2394 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 121, 67, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2395 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2395 ∧ u % 4 = 1 ∧ 8 * (2395 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 77, 115, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2396 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2396 ∧ u % 4 = 1 ∧ 8 * (2396 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨7, 89, 105, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2397 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2397 ∧ u % 4 = 1 ∧ 8 * (2397 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 77, 115, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2398 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2398 ∧ u % 4 = 1 ∧ 8 * (2398 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨4, 85, 109, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2399 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2399 ∧ u % 4 = 1 ∧ 8 * (2399 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 45, 131, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2400 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2400 ∧ u % 4 = 1 ∧ 8 * (2400 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 77, 115, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2401 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2401 ∧ u % 4 = 1 ∧ 8 * (2401 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 45, 131, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2402 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2402 ∧ u % 4 = 1 ∧ 8 * (2402 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 21, 137, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2403 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2403 ∧ u % 4 = 1 ∧ 8 * (2403 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨5, 85, 109, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2404 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2404 ∧ u % 4 = 1 ∧ 8 * (2404 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 101, 95, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2405 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2405 ∧ u % 4 = 1 ∧ 8 * (2405 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨7, 73, 117, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2406 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2406 ∧ u % 4 = 1 ∧ 8 * (2406 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 129, 51, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2407 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2407 ∧ u % 4 = 1 ∧ 8 * (2407 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 21, 137, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2408 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2408 ∧ u % 4 = 1 ∧ 8 * (2408 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 93, 103, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2409 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2409 ∧ u % 4 = 1 ∧ 8 * (2409 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 101, 95, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2410 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2410 ∧ u % 4 = 1 ∧ 8 * (2410 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 93, 103, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2411 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2411 ∧ u % 4 = 1 ∧ 8 * (2411 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 129, 51, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2412 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2412 ∧ u % 4 = 1 ∧ 8 * (2412 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨6, 121, 67, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2413 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2413 ∧ u % 4 = 1 ∧ 8 * (2413 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 137, 23, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2414 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2414 ∧ u % 4 = 1 ∧ 8 * (2414 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 105, 91, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2415 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2415 ∧ u % 4 = 1 ∧ 8 * (2415 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 33, 135, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2416 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2416 ∧ u % 4 = 1 ∧ 8 * (2416 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 1, 139, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2417 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2417 ∧ u % 4 = 1 ∧ 8 * (2417 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 81, 113, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2418 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2418 ∧ u % 4 = 1 ∧ 8 * (2418 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 1, 139, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2419 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2419 ∧ u % 4 = 1 ∧ 8 * (2419 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 5, 139, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2420 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2420 ∧ u % 4 = 1 ∧ 8 * (2420 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 65, 123, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2421 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2421 ∧ u % 4 = 1 ∧ 8 * (2421 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 5, 139, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2422 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2422 ∧ u % 4 = 1 ∧ 8 * (2422 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 41, 133, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2423 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2423 ∧ u % 4 = 1 ∧ 8 * (2423 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 57, 127, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2424 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2424 ∧ u % 4 = 1 ∧ 8 * (2424 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 41, 133, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2425 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2425 ∧ u % 4 = 1 ∧ 8 * (2425 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 25, 137, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2426 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2426 ∧ u % 4 = 1 ∧ 8 * (2426 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 9, 139, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2427 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2427 ∧ u % 4 = 1 ∧ 8 * (2427 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 25, 137, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2428 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2428 ∧ u % 4 = 1 ∧ 8 * (2428 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 9, 139, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2429 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2429 ∧ u % 4 = 1 ∧ 8 * (2429 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨4, 65, 123, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2430 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2430 ∧ u % 4 = 1 ∧ 8 * (2430 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 25, 137, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2431 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2431 ∧ u % 4 = 1 ∧ 8 * (2431 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 9, 139, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2432 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2432 ∧ u % 4 = 1 ∧ 8 * (2432 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 53, 129, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2433 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2433 ∧ u % 4 = 1 ∧ 8 * (2433 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨5, 5, 139, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2434 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2434 ∧ u % 4 = 1 ∧ 8 * (2434 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 53, 129, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2435 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2435 ∧ u % 4 = 1 ∧ 8 * (2435 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨4, 9, 139, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2436 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2436 ∧ u % 4 = 1 ∧ 8 * (2436 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨5, 41, 133, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2437 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2437 ∧ u % 4 = 1 ∧ 8 * (2437 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 13, 139, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2438 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2438 ∧ u % 4 = 1 ∧ 8 * (2438 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 137, 27, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2439 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2439 ∧ u % 4 = 1 ∧ 8 * (2439 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 13, 139, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2440 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2440 ∧ u % 4 = 1 ∧ 8 * (2440 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 137, 27, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2441 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2441 ∧ u % 4 = 1 ∧ 8 * (2441 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨4, 53, 129, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2442 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2442 ∧ u % 4 = 1 ∧ 8 * (2442 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 13, 139, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2443 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2443 ∧ u % 4 = 1 ∧ 8 * (2443 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 133, 43, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2444 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2444 ∧ u % 4 = 1 ∧ 8 * (2444 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 85, 111, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2445 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2445 ∧ u % 4 = 1 ∧ 8 * (2445 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 133, 43, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2446 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2446 ∧ u % 4 = 1 ∧ 8 * (2446 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 49, 131, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2447 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2447 ∧ u % 4 = 1 ∧ 8 * (2447 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨4, 137, 27, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2448 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2448 ∧ u % 4 = 1 ∧ 8 * (2448 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 49, 131, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2449 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2449 ∧ u % 4 = 1 ∧ 8 * (2449 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 85, 111, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2450 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2450 ∧ u % 4 = 1 ∧ 8 * (2450 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 37, 135, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩

private theorem block_2301_2325 (n : ℕ) (hlo : 2301 ≤ n) (hhi : n ≤ 2325) :
    ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ n ∧ u % 4 = 1 ∧ 8 * (n - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 := by
  interval_cases n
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
private theorem block_2326_2350 (n : ℕ) (hlo : 2326 ≤ n) (hhi : n ≤ 2350) :
    ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ n ∧ u % 4 = 1 ∧ 8 * (n - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 := by
  interval_cases n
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
private theorem block_2351_2375 (n : ℕ) (hlo : 2351 ≤ n) (hhi : n ≤ 2375) :
    ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ n ∧ u % 4 = 1 ∧ 8 * (n - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 := by
  interval_cases n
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
  · exact exists_2372
  · exact exists_2373
  · exact exists_2374
  · exact exists_2375
private theorem block_2376_2400 (n : ℕ) (hlo : 2376 ≤ n) (hhi : n ≤ 2400) :
    ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ n ∧ u % 4 = 1 ∧ 8 * (n - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 := by
  interval_cases n
  · exact exists_2376
  · exact exists_2377
  · exact exists_2378
  · exact exists_2379
  · exact exists_2380
  · exact exists_2381
  · exact exists_2382
  · exact exists_2383
  · exact exists_2384
  · exact exists_2385
  · exact exists_2386
  · exact exists_2387
  · exact exists_2388
  · exact exists_2389
  · exact exists_2390
  · exact exists_2391
  · exact exists_2392
  · exact exists_2393
  · exact exists_2394
  · exact exists_2395
  · exact exists_2396
  · exact exists_2397
  · exact exists_2398
  · exact exists_2399
  · exact exists_2400
private theorem block_2401_2425 (n : ℕ) (hlo : 2401 ≤ n) (hhi : n ≤ 2425) :
    ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ n ∧ u % 4 = 1 ∧ 8 * (n - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 := by
  interval_cases n
  · exact exists_2401
  · exact exists_2402
  · exact exists_2403
  · exact exists_2404
  · exact exists_2405
  · exact exists_2406
  · exact exists_2407
  · exact exists_2408
  · exact exists_2409
  · exact exists_2410
  · exact exists_2411
  · exact exists_2412
  · exact exists_2413
  · exact exists_2414
  · exact exists_2415
  · exact exists_2416
  · exact exists_2417
  · exact exists_2418
  · exact exists_2419
  · exact exists_2420
  · exact exists_2421
  · exact exists_2422
  · exact exists_2423
  · exact exists_2424
  · exact exists_2425
private theorem block_2426_2450 (n : ℕ) (hlo : 2426 ≤ n) (hhi : n ≤ 2450) :
    ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ n ∧ u % 4 = 1 ∧ 8 * (n - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 := by
  interval_cases n
  · exact exists_2426
  · exact exists_2427
  · exact exists_2428
  · exact exists_2429
  · exact exists_2430
  · exact exists_2431
  · exact exists_2432
  · exact exists_2433
  · exact exists_2434
  · exact exists_2435
  · exact exists_2436
  · exact exists_2437
  · exact exists_2438
  · exact exists_2439
  · exact exists_2440
  · exact exists_2441
  · exact exists_2442
  · exact exists_2443
  · exact exists_2444
  · exact exists_2445
  · exact exists_2446
  · exact exists_2447
  · exact exists_2448
  · exact exists_2449
  · exact exists_2450

private theorem of_range (n : ℕ) (hlo : 2301 ≤ n) (hN : n ≤ 2450) :
    ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ n ∧ u % 4 = 1 ∧ 8 * (n - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 := by
  rcases Nat.lt_or_ge n 2326 with h2326 | h2326
  · exact block_2301_2325 n hlo (Nat.lt_succ_iff.mp h2326)
  rcases Nat.lt_or_ge n 2351 with h2351 | h2351
  · exact block_2326_2350 n h2326 (Nat.lt_succ_iff.mp h2351)
  rcases Nat.lt_or_ge n 2376 with h2376 | h2376
  · exact block_2351_2375 n h2351 (Nat.lt_succ_iff.mp h2376)
  rcases Nat.lt_or_ge n 2401 with h2401 | h2401
  · exact block_2376_2400 n h2376 (Nat.lt_succ_iff.mp h2401)
  rcases Nat.lt_or_ge n 2426 with h2426 | h2426
  · exact block_2401_2425 n h2401 (Nat.lt_succ_iff.mp h2426)
  exact block_2426_2450 n h2426 hN

def H1 : Prop := ∀ n : ℕ, 2300 < n → n ≤ 2450 → ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ n ∧ u % 4 = 1 ∧ 8 * (n - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2

def H2 : Prop := ∀ n : ℕ, 2450 < n → ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ n ∧ u % 4 = 1 ∧ 8 * (n - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 2301 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a264025_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 2450
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a264025_R1_H2_R1_H2_R1_H2_R1_H2_R1
