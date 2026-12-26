import OMAReductions.R_oeis_a308621_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a308621.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 2520 (cases in [2371, 2520]). -/

namespace OMA.R_oeis_a308621_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_2371 : ∃ a b c d : ℕ, 2371 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨13, 67, 1, 0, by norm_num⟩
private theorem exists_2372 : ∃ a b c d : ℕ, 2372 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨44, 52, 2, 0, by norm_num⟩
private theorem exists_2373 : ∃ a b c d : ℕ, 2373 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨13, 67, 2, 0, by norm_num⟩
private theorem exists_2374 : ∃ a b c d : ℕ, 2374 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨32, 60, 4, 0, by norm_num⟩
private theorem exists_2375 : ∃ a b c d : ℕ, 2375 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 68, 0, 0, by norm_num⟩
private theorem exists_2376 : ∃ a b c d : ℕ, 2376 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 68, 1, 0, by norm_num⟩
private theorem exists_2377 : ∃ a b c d : ℕ, 2377 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨21, 65, 0, 0, by norm_num⟩
private theorem exists_2378 : ∃ a b c d : ℕ, 2378 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨36, 58, 0, 0, by norm_num⟩
private theorem exists_2379 : ∃ a b c d : ℕ, 2379 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨36, 58, 1, 0, by norm_num⟩
private theorem exists_2380 : ∃ a b c d : ℕ, 2380 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨21, 65, 2, 0, by norm_num⟩
private theorem exists_2381 : ∃ a b c d : ℕ, 2381 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨24, 64, 0, 0, by norm_num⟩
private theorem exists_2382 : ∃ a b c d : ℕ, 2382 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨24, 64, 1, 0, by norm_num⟩
private theorem exists_2383 : ∃ a b c d : ℕ, 2383 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨8, 68, 0, 0, by norm_num⟩
private theorem exists_2384 : ∃ a b c d : ℕ, 2384 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨14, 67, 0, 0, by norm_num⟩
private theorem exists_2385 : ∃ a b c d : ℕ, 2385 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨14, 67, 1, 0, by norm_num⟩
private theorem exists_2386 : ∃ a b c d : ℕ, 2386 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨8, 68, 2, 0, by norm_num⟩
private theorem exists_2387 : ∃ a b c d : ℕ, 2387 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨14, 67, 2, 0, by norm_num⟩
private theorem exists_2388 : ∃ a b c d : ℕ, 2388 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨31, 61, 0, 0, by norm_num⟩
private theorem exists_2389 : ∃ a b c d : ℕ, 2389 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨29, 62, 0, 0, by norm_num⟩
private theorem exists_2390 : ∃ a b c d : ℕ, 2390 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨29, 62, 1, 0, by norm_num⟩
private theorem exists_2391 : ∃ a b c d : ℕ, 2391 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨31, 61, 2, 0, by norm_num⟩
private theorem exists_2392 : ∃ a b c d : ℕ, 2392 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨9, 68, 0, 0, by norm_num⟩
private theorem exists_2393 : ∃ a b c d : ℕ, 2393 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨9, 68, 1, 0, by norm_num⟩
private theorem exists_2394 : ∃ a b c d : ℕ, 2394 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨10, 66, 7, 0, by norm_num⟩
private theorem exists_2395 : ∃ a b c d : ℕ, 2395 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨27, 63, 0, 0, by norm_num⟩
private theorem exists_2396 : ∃ a b c d : ℕ, 2396 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨27, 63, 1, 0, by norm_num⟩
private theorem exists_2397 : ∃ a b c d : ℕ, 2397 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨34, 59, 5, 0, by norm_num⟩
private theorem exists_2398 : ∃ a b c d : ℕ, 2398 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨27, 63, 2, 0, by norm_num⟩
private theorem exists_2399 : ∃ a b c d : ℕ, 2399 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨15, 67, 0, 0, by norm_num⟩
private theorem exists_2400 : ∃ a b c d : ℕ, 2400 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨15, 67, 1, 0, by norm_num⟩
private theorem exists_2401 : ∃ a b c d : ℕ, 2401 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨35, 59, 0, 0, by norm_num⟩
private theorem exists_2402 : ∃ a b c d : ℕ, 2402 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨10, 68, 0, 0, by norm_num⟩
private theorem exists_2403 : ∃ a b c d : ℕ, 2403 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨10, 68, 1, 0, by norm_num⟩
private theorem exists_2404 : ∃ a b c d : ℕ, 2404 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨47, 50, 0, 0, by norm_num⟩
private theorem exists_2405 : ∃ a b c d : ℕ, 2405 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨47, 50, 1, 0, by norm_num⟩
private theorem exists_2406 : ∃ a b c d : ℕ, 2406 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨25, 64, 0, 0, by norm_num⟩
private theorem exists_2407 : ∃ a b c d : ℕ, 2407 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨25, 64, 1, 0, by norm_num⟩
private theorem exists_2408 : ∃ a b c d : ℕ, 2408 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨46, 51, 0, 0, by norm_num⟩
private theorem exists_2409 : ∃ a b c d : ℕ, 2409 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨46, 51, 1, 0, by norm_num⟩
private theorem exists_2410 : ∃ a b c d : ℕ, 2410 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨27, 63, 4, 0, by norm_num⟩
private theorem exists_2411 : ∃ a b c d : ℕ, 2411 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨46, 51, 2, 0, by norm_num⟩
private theorem exists_2412 : ∃ a b c d : ℕ, 2412 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨24, 64, 5, 0, by norm_num⟩
private theorem exists_2413 : ∃ a b c d : ℕ, 2413 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨11, 68, 0, 0, by norm_num⟩
private theorem exists_2414 : ∃ a b c d : ℕ, 2414 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨45, 52, 0, 0, by norm_num⟩
private theorem exists_2415 : ∃ a b c d : ℕ, 2415 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨16, 67, 0, 0, by norm_num⟩
private theorem exists_2416 : ∃ a b c d : ℕ, 2416 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨0, 69, 0, 0, by norm_num⟩
private theorem exists_2417 : ∃ a b c d : ℕ, 2417 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨1, 69, 0, 0, by norm_num⟩
private theorem exists_2418 : ∃ a b c d : ℕ, 2418 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨1, 69, 1, 0, by norm_num⟩
private theorem exists_2419 : ∃ a b c d : ℕ, 2419 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨2, 69, 0, 0, by norm_num⟩
private theorem exists_2420 : ∃ a b c d : ℕ, 2420 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨32, 61, 0, 0, by norm_num⟩
private theorem exists_2421 : ∃ a b c d : ℕ, 2421 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨32, 61, 1, 0, by norm_num⟩
private theorem exists_2422 : ∃ a b c d : ℕ, 2422 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨3, 69, 0, 0, by norm_num⟩
private theorem exists_2423 : ∃ a b c d : ℕ, 2423 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨28, 63, 0, 0, by norm_num⟩
private theorem exists_2424 : ∃ a b c d : ℕ, 2424 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨28, 63, 1, 0, by norm_num⟩
private theorem exists_2425 : ∃ a b c d : ℕ, 2425 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨12, 68, 0, 0, by norm_num⟩
private theorem exists_2426 : ∃ a b c d : ℕ, 2426 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 69, 0, 0, by norm_num⟩
private theorem exists_2427 : ∃ a b c d : ℕ, 2427 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 69, 1, 0, by norm_num⟩
private theorem exists_2428 : ∃ a b c d : ℕ, 2428 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨12, 68, 2, 0, by norm_num⟩
private theorem exists_2429 : ∃ a b c d : ℕ, 2429 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 69, 2, 0, by norm_num⟩
private theorem exists_2430 : ∃ a b c d : ℕ, 2430 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨28, 63, 3, 0, by norm_num⟩
private theorem exists_2431 : ∃ a b c d : ℕ, 2431 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 69, 0, 0, by norm_num⟩
private theorem exists_2432 : ∃ a b c d : ℕ, 2432 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨17, 67, 0, 0, by norm_num⟩
private theorem exists_2433 : ∃ a b c d : ℕ, 2433 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨17, 67, 1, 0, by norm_num⟩
private theorem exists_2434 : ∃ a b c d : ℕ, 2434 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨39, 57, 0, 0, by norm_num⟩
private theorem exists_2435 : ∃ a b c d : ℕ, 2435 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨39, 57, 1, 0, by norm_num⟩
private theorem exists_2436 : ∃ a b c d : ℕ, 2436 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 27, 11, 0, by norm_num⟩
private theorem exists_2437 : ∃ a b c d : ℕ, 2437 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨6, 69, 0, 0, by norm_num⟩
private theorem exists_2438 : ∃ a b c d : ℕ, 2438 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨13, 68, 0, 0, by norm_num⟩
private theorem exists_2439 : ∃ a b c d : ℕ, 2439 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨13, 68, 1, 0, by norm_num⟩
private theorem exists_2440 : ∃ a b c d : ℕ, 2440 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨6, 69, 2, 0, by norm_num⟩
private theorem exists_2441 : ∃ a b c d : ℕ, 2441 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨13, 68, 2, 0, by norm_num⟩
private theorem exists_2442 : ∃ a b c d : ℕ, 2442 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨8, 67, 7, 0, by norm_num⟩
private theorem exists_2443 : ∃ a b c d : ℕ, 2443 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨21, 66, 0, 0, by norm_num⟩
private theorem exists_2444 : ∃ a b c d : ℕ, 2444 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 69, 0, 0, by norm_num⟩
private theorem exists_2445 : ∃ a b c d : ℕ, 2445 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 69, 1, 0, by norm_num⟩
private theorem exists_2446 : ∃ a b c d : ℕ, 2446 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨24, 65, 0, 0, by norm_num⟩
private theorem exists_2447 : ∃ a b c d : ℕ, 2447 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨24, 65, 1, 0, by norm_num⟩
private theorem exists_2448 : ∃ a b c d : ℕ, 2448 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨1, 69, 5, 0, by norm_num⟩
private theorem exists_2449 : ∃ a b c d : ℕ, 2449 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨24, 65, 2, 0, by norm_num⟩
private theorem exists_2450 : ∃ a b c d : ℕ, 2450 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨18, 67, 0, 0, by norm_num⟩
private theorem exists_2451 : ∃ a b c d : ℕ, 2451 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨49, 49, 0, 0, by norm_num⟩
private theorem exists_2452 : ∃ a b c d : ℕ, 2452 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨8, 69, 0, 0, by norm_num⟩
private theorem exists_2453 : ∃ a b c d : ℕ, 2453 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨33, 61, 0, 0, by norm_num⟩
private theorem exists_2454 : ∃ a b c d : ℕ, 2454 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨33, 61, 1, 0, by norm_num⟩
private theorem exists_2455 : ∃ a b c d : ℕ, 2455 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨47, 51, 0, 0, by norm_num⟩
private theorem exists_2456 : ∃ a b c d : ℕ, 2456 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨47, 51, 1, 0, by norm_num⟩
private theorem exists_2457 : ∃ a b c d : ℕ, 2457 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨18, 67, 3, 0, by norm_num⟩
private theorem exists_2458 : ∃ a b c d : ℕ, 2458 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨41, 56, 0, 0, by norm_num⟩
private theorem exists_2459 : ∃ a b c d : ℕ, 2459 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨27, 64, 0, 0, by norm_num⟩
private theorem exists_2460 : ∃ a b c d : ℕ, 2460 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨46, 52, 0, 0, by norm_num⟩
private theorem exists_2461 : ∃ a b c d : ℕ, 2461 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨9, 69, 0, 0, by norm_num⟩
private theorem exists_2462 : ∃ a b c d : ℕ, 2462 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨9, 69, 1, 0, by norm_num⟩
private theorem exists_2463 : ∃ a b c d : ℕ, 2463 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨46, 52, 2, 0, by norm_num⟩
private theorem exists_2464 : ∃ a b c d : ℕ, 2464 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨9, 69, 2, 0, by norm_num⟩
private theorem exists_2465 : ∃ a b c d : ℕ, 2465 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨22, 66, 0, 0, by norm_num⟩
private theorem exists_2466 : ∃ a b c d : ℕ, 2466 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨22, 66, 1, 0, by norm_num⟩
private theorem exists_2467 : ∃ a b c d : ℕ, 2467 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨15, 68, 0, 0, by norm_num⟩
private theorem exists_2468 : ∃ a b c d : ℕ, 2468 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨15, 68, 1, 0, by norm_num⟩
private theorem exists_2469 : ∃ a b c d : ℕ, 2469 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨19, 67, 0, 0, by norm_num⟩
private theorem exists_2470 : ∃ a b c d : ℕ, 2470 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨19, 67, 1, 0, by norm_num⟩
private theorem exists_2471 : ∃ a b c d : ℕ, 2471 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨10, 69, 0, 0, by norm_num⟩
private theorem exists_2472 : ∃ a b c d : ℕ, 2472 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨10, 69, 1, 0, by norm_num⟩
private theorem exists_2473 : ∃ a b c d : ℕ, 2473 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨41, 56, 4, 0, by norm_num⟩
private theorem exists_2474 : ∃ a b c d : ℕ, 2474 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨37, 59, 0, 0, by norm_num⟩
private theorem exists_2475 : ∃ a b c d : ℕ, 2475 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨37, 59, 1, 0, by norm_num⟩
private theorem exists_2476 : ∃ a b c d : ℕ, 2476 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨44, 54, 0, 0, by norm_num⟩
private theorem exists_2477 : ∃ a b c d : ℕ, 2477 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨44, 54, 1, 0, by norm_num⟩
private theorem exists_2478 : ∃ a b c d : ℕ, 2478 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨10, 69, 3, 0, by norm_num⟩
private theorem exists_2479 : ∃ a b c d : ℕ, 2479 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨44, 54, 2, 0, by norm_num⟩
private theorem exists_2480 : ∃ a b c d : ℕ, 2480 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨22, 66, 4, 0, by norm_num⟩
private theorem exists_2481 : ∃ a b c d : ℕ, 2481 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨37, 59, 3, 0, by norm_num⟩
private theorem exists_2482 : ∃ a b c d : ℕ, 2482 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨11, 69, 0, 0, by norm_num⟩
private theorem exists_2483 : ∃ a b c d : ℕ, 2483 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨16, 68, 0, 0, by norm_num⟩
private theorem exists_2484 : ∃ a b c d : ℕ, 2484 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨16, 68, 1, 0, by norm_num⟩
private theorem exists_2485 : ∃ a b c d : ℕ, 2485 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨11, 69, 2, 0, by norm_num⟩
private theorem exists_2486 : ∃ a b c d : ℕ, 2486 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨0, 70, 0, 0, by norm_num⟩
private theorem exists_2487 : ∃ a b c d : ℕ, 2487 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨1, 70, 0, 0, by norm_num⟩
private theorem exists_2488 : ∃ a b c d : ℕ, 2488 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨23, 66, 0, 0, by norm_num⟩
private theorem exists_2489 : ∃ a b c d : ℕ, 2489 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨2, 70, 0, 0, by norm_num⟩
private theorem exists_2490 : ∃ a b c d : ℕ, 2490 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨2, 70, 1, 0, by norm_num⟩
private theorem exists_2491 : ∃ a b c d : ℕ, 2491 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨23, 66, 2, 0, by norm_num⟩
private theorem exists_2492 : ∃ a b c d : ℕ, 2492 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨3, 70, 0, 0, by norm_num⟩
private theorem exists_2493 : ∃ a b c d : ℕ, 2493 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨3, 70, 1, 0, by norm_num⟩
private theorem exists_2494 : ∃ a b c d : ℕ, 2494 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨12, 69, 0, 0, by norm_num⟩
private theorem exists_2495 : ∃ a b c d : ℕ, 2495 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨12, 69, 1, 0, by norm_num⟩
private theorem exists_2496 : ∃ a b c d : ℕ, 2496 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 70, 0, 0, by norm_num⟩
private theorem exists_2497 : ∃ a b c d : ℕ, 2497 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨26, 65, 0, 0, by norm_num⟩
private theorem exists_2498 : ∃ a b c d : ℕ, 2498 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨26, 65, 1, 0, by norm_num⟩
private theorem exists_2499 : ∃ a b c d : ℕ, 2499 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 70, 2, 0, by norm_num⟩
private theorem exists_2500 : ∃ a b c d : ℕ, 2500 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨17, 68, 0, 0, by norm_num⟩
private theorem exists_2501 : ∃ a b c d : ℕ, 2501 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 70, 0, 0, by norm_num⟩
private theorem exists_2502 : ∃ a b c d : ℕ, 2502 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 70, 1, 0, by norm_num⟩
private theorem exists_2503 : ∃ a b c d : ℕ, 2503 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨48, 51, 0, 0, by norm_num⟩
private theorem exists_2504 : ∃ a b c d : ℕ, 2504 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨48, 51, 1, 0, by norm_num⟩
private theorem exists_2505 : ∃ a b c d : ℕ, 2505 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨37, 59, 5, 0, by norm_num⟩
private theorem exists_2506 : ∃ a b c d : ℕ, 2506 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨48, 51, 2, 0, by norm_num⟩
private theorem exists_2507 : ∃ a b c d : ℕ, 2507 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨6, 70, 0, 0, by norm_num⟩
private theorem exists_2508 : ∃ a b c d : ℕ, 2508 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨6, 70, 1, 0, by norm_num⟩
private theorem exists_2509 : ∃ a b c d : ℕ, 2509 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨12, 69, 4, 0, by norm_num⟩
private theorem exists_2510 : ∃ a b c d : ℕ, 2510 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨21, 67, 0, 0, by norm_num⟩
private theorem exists_2511 : ∃ a b c d : ℕ, 2511 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨21, 67, 1, 0, by norm_num⟩
private theorem exists_2512 : ∃ a b c d : ℕ, 2512 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨24, 66, 0, 0, by norm_num⟩
private theorem exists_2513 : ∃ a b c d : ℕ, 2513 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨31, 63, 0, 0, by norm_num⟩
private theorem exists_2514 : ∃ a b c d : ℕ, 2514 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 70, 0, 0, by norm_num⟩
private theorem exists_2515 : ∃ a b c d : ℕ, 2515 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨33, 62, 0, 0, by norm_num⟩
private theorem exists_2516 : ∃ a b c d : ℕ, 2516 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨29, 64, 0, 0, by norm_num⟩
private theorem exists_2517 : ∃ a b c d : ℕ, 2517 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨29, 64, 1, 0, by norm_num⟩
private theorem exists_2518 : ∃ a b c d : ℕ, 2518 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨18, 68, 0, 0, by norm_num⟩
private theorem exists_2519 : ∃ a b c d : ℕ, 2519 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨18, 68, 1, 0, by norm_num⟩
private theorem exists_2520 : ∃ a b c d : ℕ, 2520 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨31, 63, 3, 0, by norm_num⟩

private theorem block_2371_2395 (n : ℕ) (hlo : 2371 ≤ n) (hhi : n ≤ 2395) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  interval_cases n
  · exact exists_2371
  · exact exists_2372
  · exact exists_2373
  · exact exists_2374
  · exact exists_2375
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
private theorem block_2396_2420 (n : ℕ) (hlo : 2396 ≤ n) (hhi : n ≤ 2420) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  interval_cases n
  · exact exists_2396
  · exact exists_2397
  · exact exists_2398
  · exact exists_2399
  · exact exists_2400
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
private theorem block_2421_2445 (n : ℕ) (hlo : 2421 ≤ n) (hhi : n ≤ 2445) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  interval_cases n
  · exact exists_2421
  · exact exists_2422
  · exact exists_2423
  · exact exists_2424
  · exact exists_2425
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
private theorem block_2446_2470 (n : ℕ) (hlo : 2446 ≤ n) (hhi : n ≤ 2470) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  interval_cases n
  · exact exists_2446
  · exact exists_2447
  · exact exists_2448
  · exact exists_2449
  · exact exists_2450
  · exact exists_2451
  · exact exists_2452
  · exact exists_2453
  · exact exists_2454
  · exact exists_2455
  · exact exists_2456
  · exact exists_2457
  · exact exists_2458
  · exact exists_2459
  · exact exists_2460
  · exact exists_2461
  · exact exists_2462
  · exact exists_2463
  · exact exists_2464
  · exact exists_2465
  · exact exists_2466
  · exact exists_2467
  · exact exists_2468
  · exact exists_2469
  · exact exists_2470
private theorem block_2471_2495 (n : ℕ) (hlo : 2471 ≤ n) (hhi : n ≤ 2495) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  interval_cases n
  · exact exists_2471
  · exact exists_2472
  · exact exists_2473
  · exact exists_2474
  · exact exists_2475
  · exact exists_2476
  · exact exists_2477
  · exact exists_2478
  · exact exists_2479
  · exact exists_2480
  · exact exists_2481
  · exact exists_2482
  · exact exists_2483
  · exact exists_2484
  · exact exists_2485
  · exact exists_2486
  · exact exists_2487
  · exact exists_2488
  · exact exists_2489
  · exact exists_2490
  · exact exists_2491
  · exact exists_2492
  · exact exists_2493
  · exact exists_2494
  · exact exists_2495
private theorem block_2496_2520 (n : ℕ) (hlo : 2496 ≤ n) (hhi : n ≤ 2520) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  interval_cases n
  · exact exists_2496
  · exact exists_2497
  · exact exists_2498
  · exact exists_2499
  · exact exists_2500
  · exact exists_2501
  · exact exists_2502
  · exact exists_2503
  · exact exists_2504
  · exact exists_2505
  · exact exists_2506
  · exact exists_2507
  · exact exists_2508
  · exact exists_2509
  · exact exists_2510
  · exact exists_2511
  · exact exists_2512
  · exact exists_2513
  · exact exists_2514
  · exact exists_2515
  · exact exists_2516
  · exact exists_2517
  · exact exists_2518
  · exact exists_2519
  · exact exists_2520

private theorem of_range (n : ℕ) (hlo : 2371 ≤ n) (hN : n ≤ 2520) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  rcases Nat.lt_or_ge n 2396 with h2396 | h2396
  · exact block_2371_2395 n hlo (Nat.lt_succ_iff.mp h2396)
  rcases Nat.lt_or_ge n 2421 with h2421 | h2421
  · exact block_2396_2420 n h2396 (Nat.lt_succ_iff.mp h2421)
  rcases Nat.lt_or_ge n 2446 with h2446 | h2446
  · exact block_2421_2445 n h2421 (Nat.lt_succ_iff.mp h2446)
  rcases Nat.lt_or_ge n 2471 with h2471 | h2471
  · exact block_2446_2470 n h2446 (Nat.lt_succ_iff.mp h2471)
  rcases Nat.lt_or_ge n 2496 with h2496 | h2496
  · exact block_2471_2495 n h2471 (Nat.lt_succ_iff.mp h2496)
  exact block_2496_2520 n h2496 hN

def H1 : Prop := ∀ n : ℕ, 2370 < n → n ≤ 2520 → ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d)

def H2 : Prop := ∀ n : ℕ, 2520 < n → ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d)

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 2371 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a308621_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 2520
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a308621_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
