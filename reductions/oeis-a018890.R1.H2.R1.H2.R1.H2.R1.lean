import OMAReductions.R_oeis_a018890_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a018890.R1.H2.R1.H2.R1 at n = 20450 (cases in [20301, 20450]). -/

namespace OMA.R_oeis_a018890_R1_H2_R1_H2_R1_H2_R1

private theorem exists_20301 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20301 :=
  ⟨[1, 2, 5, 20, 23], by decide, by decide, by decide⟩
private theorem exists_20302 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20302 :=
  ⟨[4, 11, 11, 26], by decide, by decide, by decide⟩
private theorem exists_20303 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20303 :=
  ⟨[1, 4, 11, 11, 26], by decide, by decide, by decide⟩
private theorem exists_20304 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20304 :=
  ⟨[10, 12, 26], by decide, by decide, by decide⟩
private theorem exists_20305 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20305 :=
  ⟨[1, 10, 12, 26], by decide, by decide, by decide⟩
private theorem exists_20306 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20306 :=
  ⟨[4, 6, 7, 27], by decide, by decide, by decide⟩
private theorem exists_20307 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20307 :=
  ⟨[1, 4, 6, 7, 27], by decide, by decide, by decide⟩
private theorem exists_20308 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20308 :=
  ⟨[2, 2, 5, 20, 23], by decide, by decide, by decide⟩
private theorem exists_20309 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20309 :=
  ⟨[13, 13, 13, 19, 19], by decide, by decide, by decide⟩
private theorem exists_20310 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20310 :=
  ⟨[2, 4, 11, 11, 26], by decide, by decide, by decide⟩
private theorem exists_20311 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20311 :=
  ⟨[3, 6, 11, 17, 24], by decide, by decide, by decide⟩
private theorem exists_20312 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20312 :=
  ⟨[2, 10, 12, 26], by decide, by decide, by decide⟩
private theorem exists_20313 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20313 :=
  ⟨[6, 12, 14, 25], by decide, by decide, by decide⟩
private theorem exists_20314 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20314 :=
  ⟨[4, 12, 21, 21], by decide, by decide, by decide⟩
private theorem exists_20315 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20315 :=
  ⟨[4, 14, 19, 22], by decide, by decide, by decide⟩
private theorem exists_20316 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20316 :=
  ⟨[4, 7, 21, 22], by decide, by decide, by decide⟩
private theorem exists_20317 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20317 :=
  ⟨[1, 4, 7, 21, 22], by decide, by decide, by decide⟩
private theorem exists_20318 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20318 :=
  ⟨[5, 5, 11, 17, 24], by decide, by decide, by decide⟩
private theorem exists_20319 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20319 :=
  ⟨[3, 5, 20, 23], by decide, by decide, by decide⟩
private theorem exists_20320 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20320 :=
  ⟨[14, 26], by decide, by decide, by decide⟩
private theorem exists_20321 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20321 :=
  ⟨[1, 14, 26], by decide, by decide, by decide⟩
private theorem exists_20322 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20322 :=
  ⟨[1, 1, 14, 26], by decide, by decide, by decide⟩
private theorem exists_20323 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20323 :=
  ⟨[4, 4, 8, 27], by decide, by decide, by decide⟩
private theorem exists_20324 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20324 :=
  ⟨[1, 4, 4, 8, 27], by decide, by decide, by decide⟩
private theorem exists_20325 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20325 :=
  ⟨[1, 1, 4, 4, 8, 27], by decide, by decide, by decide⟩
private theorem exists_20326 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20326 :=
  ⟨[2, 5, 5, 11, 17, 24], by decide, by decide, by decide⟩
private theorem exists_20327 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20327 :=
  ⟨[2, 3, 5, 20, 23], by decide, by decide, by decide⟩
private theorem exists_20328 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20328 :=
  ⟨[2, 14, 26], by decide, by decide, by decide⟩
private theorem exists_20329 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20329 :=
  ⟨[1, 2, 14, 26], by decide, by decide, by decide⟩
private theorem exists_20330 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20330 :=
  ⟨[10, 11, 18, 23], by decide, by decide, by decide⟩
private theorem exists_20331 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20331 :=
  ⟨[11, 15, 25], by decide, by decide, by decide⟩
private theorem exists_20332 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20332 :=
  ⟨[1, 11, 15, 25], by decide, by decide, by decide⟩
private theorem exists_20333 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20333 :=
  ⟨[6, 13, 16, 24], by decide, by decide, by decide⟩
private theorem exists_20334 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20334 :=
  ⟨[1, 6, 13, 16, 24], by decide, by decide, by decide⟩
private theorem exists_20335 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20335 :=
  ⟨[1, 1, 6, 13, 16, 24], by decide, by decide, by decide⟩
private theorem exists_20336 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20336 :=
  ⟨[2, 2, 14, 26], by decide, by decide, by decide⟩
private theorem exists_20337 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20337 :=
  ⟨[1, 2, 2, 14, 26], by decide, by decide, by decide⟩
private theorem exists_20338 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20338 :=
  ⟨[11, 14, 16, 23], by decide, by decide, by decide⟩
private theorem exists_20339 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20339 :=
  ⟨[2, 11, 15, 25], by decide, by decide, by decide⟩
private theorem exists_20340 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20340 :=
  ⟨[1, 2, 11, 15, 25], by decide, by decide, by decide⟩
private theorem exists_20341 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20341 :=
  ⟨[5, 16, 19, 21], by decide, by decide, by decide⟩
private theorem exists_20342 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20342 :=
  ⟨[7, 7, 18, 24], by decide, by decide, by decide⟩
private theorem exists_20343 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20343 :=
  ⟨[7, 10, 15, 25], by decide, by decide, by decide⟩
private theorem exists_20344 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20344 :=
  ⟨[1, 7, 10, 15, 25], by decide, by decide, by decide⟩
private theorem exists_20345 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20345 :=
  ⟨[1, 1, 7, 10, 15, 25], by decide, by decide, by decide⟩
private theorem exists_20346 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20346 :=
  ⟨[2, 11, 14, 16, 23], by decide, by decide, by decide⟩
private theorem exists_20347 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20347 :=
  ⟨[3, 14, 26], by decide, by decide, by decide⟩
private theorem exists_20348 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20348 :=
  ⟨[1, 3, 14, 26], by decide, by decide, by decide⟩
private theorem exists_20349 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20349 :=
  ⟨[4, 8, 13, 26], by decide, by decide, by decide⟩
private theorem exists_20350 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20350 :=
  ⟨[1, 4, 8, 13, 26], by decide, by decide, by decide⟩
private theorem exists_20351 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20351 :=
  ⟨[2, 7, 10, 15, 25], by decide, by decide, by decide⟩
private theorem exists_20352 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20352 :=
  ⟨[4, 16, 16, 16, 20], by decide, by decide, by decide⟩
private theorem exists_20353 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20353 :=
  ⟨[10, 10, 10, 12, 25], by decide, by decide, by decide⟩
private theorem exists_20354 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20354 :=
  ⟨[7, 13, 16, 19, 19], by decide, by decide, by decide⟩
private theorem exists_20355 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20355 :=
  ⟨[2, 3, 14, 26], by decide, by decide, by decide⟩
private theorem exists_20356 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20356 :=
  ⟨[4, 5, 20, 23], by decide, by decide, by decide⟩
private theorem exists_20357 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20357 :=
  ⟨[11, 19, 23], by decide, by decide, by decide⟩
private theorem exists_20358 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20358 :=
  ⟨[1, 11, 19, 23], by decide, by decide, by decide⟩
private theorem exists_20359 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20359 :=
  ⟨[16, 16, 23], by decide, by decide, by decide⟩
private theorem exists_20360 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20360 :=
  ⟨[1, 16, 16, 23], by decide, by decide, by decide⟩
private theorem exists_20361 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20361 :=
  ⟨[1, 1, 16, 16, 23], by decide, by decide, by decide⟩
private theorem exists_20362 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20362 :=
  ⟨[7, 13, 13, 25], by decide, by decide, by decide⟩
private theorem exists_20363 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20363 :=
  ⟨[5, 11, 11, 26], by decide, by decide, by decide⟩
private theorem exists_20364 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20364 :=
  ⟨[1, 5, 11, 11, 26], by decide, by decide, by decide⟩
private theorem exists_20365 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20365 :=
  ⟨[2, 11, 19, 23], by decide, by decide, by decide⟩
private theorem exists_20366 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20366 :=
  ⟨[1, 2, 11, 19, 23], by decide, by decide, by decide⟩
private theorem exists_20367 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20367 :=
  ⟨[2, 16, 16, 23], by decide, by decide, by decide⟩
private theorem exists_20368 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20368 :=
  ⟨[4, 10, 12, 26], by decide, by decide, by decide⟩
private theorem exists_20369 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20369 :=
  ⟨[7, 7, 27], by decide, by decide, by decide⟩
private theorem exists_20370 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20370 :=
  ⟨[1, 7, 7, 27], by decide, by decide, by decide⟩
private theorem exists_20371 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20371 :=
  ⟨[1, 1, 7, 7, 27], by decide, by decide, by decide⟩
private theorem exists_20372 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20372 :=
  ⟨[1, 1, 1, 7, 7, 27], by decide, by decide, by decide⟩
private theorem exists_20373 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20373 :=
  ⟨[2, 2, 11, 19, 23], by decide, by decide, by decide⟩
private theorem exists_20374 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20374 :=
  ⟨[3, 3, 14, 26], by decide, by decide, by decide⟩
private theorem exists_20375 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20375 :=
  ⟨[5, 12, 21, 21], by decide, by decide, by decide⟩
private theorem exists_20376 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20376 :=
  ⟨[12, 20, 22], by decide, by decide, by decide⟩
private theorem exists_20377 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20377 :=
  ⟨[1, 12, 20, 22], by decide, by decide, by decide⟩
private theorem exists_20378 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20378 :=
  ⟨[1, 1, 12, 20, 22], by decide, by decide, by decide⟩
private theorem exists_20379 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20379 :=
  ⟨[4, 4, 14, 19, 22], by decide, by decide, by decide⟩
private theorem exists_20380 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20380 :=
  ⟨[4, 4, 7, 21, 22], by decide, by decide, by decide⟩
private theorem exists_20381 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20381 :=
  ⟨[9, 17, 17, 17, 17], by decide, by decide, by decide⟩
private theorem exists_20382 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20382 :=
  ⟨[2, 3, 3, 14, 26], by decide, by decide, by decide⟩
private theorem exists_20383 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20383 :=
  ⟨[6, 20, 23], by decide, by decide, by decide⟩
private theorem exists_20384 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20384 :=
  ⟨[4, 14, 26], by decide, by decide, by decide⟩
private theorem exists_20385 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20385 :=
  ⟨[9, 18, 24], by decide, by decide, by decide⟩
private theorem exists_20386 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20386 :=
  ⟨[1, 9, 18, 24], by decide, by decide, by decide⟩
private theorem exists_20387 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20387 :=
  ⟨[1, 1, 9, 18, 24], by decide, by decide, by decide⟩
private theorem exists_20388 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20388 :=
  ⟨[7, 12, 13, 19, 21], by decide, by decide, by decide⟩
private theorem exists_20389 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20389 :=
  ⟨[3, 7, 13, 13, 25], by decide, by decide, by decide⟩
private theorem exists_20390 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20390 :=
  ⟨[3, 5, 11, 11, 26], by decide, by decide, by decide⟩
private theorem exists_20391 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20391 :=
  ⟨[2, 6, 20, 23], by decide, by decide, by decide⟩
private theorem exists_20392 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20392 :=
  ⟨[2, 4, 14, 26], by decide, by decide, by decide⟩
private theorem exists_20393 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20393 :=
  ⟨[2, 9, 18, 24], by decide, by decide, by decide⟩
private theorem exists_20394 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20394 :=
  ⟨[13, 13, 20, 20], by decide, by decide, by decide⟩
private theorem exists_20395 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20395 :=
  ⟨[4, 11, 15, 25], by decide, by decide, by decide⟩
private theorem exists_20396 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20396 :=
  ⟨[3, 7, 7, 27], by decide, by decide, by decide⟩
private theorem exists_20397 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20397 :=
  ⟨[1, 3, 7, 7, 27], by decide, by decide, by decide⟩
private theorem exists_20398 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20398 :=
  ⟨[1, 1, 3, 7, 7, 27], by decide, by decide, by decide⟩
private theorem exists_20399 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20399 :=
  ⟨[14, 14, 14, 23], by decide, by decide, by decide⟩
private theorem exists_20400 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20400 :=
  ⟨[1, 14, 14, 14, 23], by decide, by decide, by decide⟩
private theorem exists_20401 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20401 :=
  ⟨[2, 2, 9, 18, 24], by decide, by decide, by decide⟩
private theorem exists_20402 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20402 :=
  ⟨[2, 13, 13, 20, 20], by decide, by decide, by decide⟩
private theorem exists_20403 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20403 :=
  ⟨[3, 12, 20, 22], by decide, by decide, by decide⟩
private theorem exists_20404 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20404 :=
  ⟨[1, 3, 12, 20, 22], by decide, by decide, by decide⟩
private theorem exists_20405 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20405 :=
  ⟨[12, 13, 18, 22], by decide, by decide, by decide⟩
private theorem exists_20406 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20406 :=
  ⟨[1, 12, 13, 18, 22], by decide, by decide, by decide⟩
private theorem exists_20407 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20407 :=
  ⟨[7, 7, 16, 25], by decide, by decide, by decide⟩
private theorem exists_20408 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20408 :=
  ⟨[1, 7, 7, 16, 25], by decide, by decide, by decide⟩
private theorem exists_20409 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20409 :=
  ⟨[5, 6, 11, 17, 24], by decide, by decide, by decide⟩
private theorem exists_20410 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20410 :=
  ⟨[3, 6, 20, 23], by decide, by decide, by decide⟩
private theorem exists_20411 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20411 :=
  ⟨[6, 8, 27], by decide, by decide, by decide⟩
private theorem exists_20412 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20412 :=
  ⟨[9, 27], by decide, by decide, by decide⟩
private theorem exists_20413 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20413 :=
  ⟨[1, 9, 27], by decide, by decide, by decide⟩
private theorem exists_20414 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20414 :=
  ⟨[1, 1, 9, 27], by decide, by decide, by decide⟩
private theorem exists_20415 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20415 :=
  ⟨[13, 13, 13, 24], by decide, by decide, by decide⟩
private theorem exists_20416 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20416 :=
  ⟨[1, 13, 13, 13, 24], by decide, by decide, by decide⟩
private theorem exists_20417 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20417 :=
  ⟨[5, 5, 20, 23], by decide, by decide, by decide⟩
private theorem exists_20418 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20418 :=
  ⟨[11, 17, 17, 21], by decide, by decide, by decide⟩
private theorem exists_20419 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20419 :=
  ⟨[2, 6, 8, 27], by decide, by decide, by decide⟩
private theorem exists_20420 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20420 :=
  ⟨[2, 9, 27], by decide, by decide, by decide⟩
private theorem exists_20421 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20421 :=
  ⟨[8, 21, 22], by decide, by decide, by decide⟩
private theorem exists_20422 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20422 :=
  ⟨[1, 8, 21, 22], by decide, by decide, by decide⟩
private theorem exists_20423 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20423 :=
  ⟨[4, 16, 16, 23], by decide, by decide, by decide⟩
private theorem exists_20424 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20424 :=
  ⟨[1, 4, 16, 16, 23], by decide, by decide, by decide⟩
private theorem exists_20425 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20425 :=
  ⟨[2, 5, 5, 20, 23], by decide, by decide, by decide⟩
private theorem exists_20426 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20426 :=
  ⟨[2, 11, 17, 17, 21], by decide, by decide, by decide⟩
private theorem exists_20427 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20427 :=
  ⟨[2, 2, 6, 8, 27], by decide, by decide, by decide⟩
private theorem exists_20428 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20428 :=
  ⟨[2, 2, 9, 27], by decide, by decide, by decide⟩
private theorem exists_20429 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20429 :=
  ⟨[2, 8, 21, 22], by decide, by decide, by decide⟩
private theorem exists_20430 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20430 :=
  ⟨[1, 2, 8, 21, 22], by decide, by decide, by decide⟩
private theorem exists_20431 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20431 :=
  ⟨[13, 15, 19, 20], by decide, by decide, by decide⟩
private theorem exists_20432 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20432 :=
  ⟨[6, 16, 19, 21], by decide, by decide, by decide⟩
private theorem exists_20433 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20433 :=
  ⟨[4, 7, 7, 27], by decide, by decide, by decide⟩
private theorem exists_20434 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20434 :=
  ⟨[1, 4, 7, 7, 27], by decide, by decide, by decide⟩
private theorem exists_20435 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20435 :=
  ⟨[8, 11, 11, 20, 21], by decide, by decide, by decide⟩
private theorem exists_20436 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20436 :=
  ⟨[2, 2, 2, 9, 27], by decide, by decide, by decide⟩
private theorem exists_20437 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20437 :=
  ⟨[2, 2, 8, 21, 22], by decide, by decide, by decide⟩
private theorem exists_20438 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20438 :=
  ⟨[3, 6, 8, 27], by decide, by decide, by decide⟩
private theorem exists_20439 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20439 :=
  ⟨[3, 9, 27], by decide, by decide, by decide⟩
private theorem exists_20440 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20440 :=
  ⟨[1, 3, 9, 27], by decide, by decide, by decide⟩
private theorem exists_20441 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20441 :=
  ⟨[1, 1, 3, 9, 27], by decide, by decide, by decide⟩
private theorem exists_20442 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20442 :=
  ⟨[3, 13, 13, 13, 24], by decide, by decide, by decide⟩
private theorem exists_20443 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20443 :=
  ⟨[8, 8, 8, 11, 26], by decide, by decide, by decide⟩
private theorem exists_20444 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20444 :=
  ⟨[3, 5, 5, 20, 23], by decide, by decide, by decide⟩
private theorem exists_20445 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20445 :=
  ⟨[5, 14, 26], by decide, by decide, by decide⟩
private theorem exists_20446 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20446 :=
  ⟨[1, 5, 14, 26], by decide, by decide, by decide⟩
private theorem exists_20447 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20447 :=
  ⟨[2, 3, 9, 27], by decide, by decide, by decide⟩
private theorem exists_20448 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20448 :=
  ⟨[3, 8, 21, 22], by decide, by decide, by decide⟩
private theorem exists_20449 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20449 :=
  ⟨[4, 9, 18, 24], by decide, by decide, by decide⟩
private theorem exists_20450 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20450 :=
  ⟨[9, 16, 25], by decide, by decide, by decide⟩

private theorem block_20301_20325 (n : ℕ) (hlo : 20301 ≤ n) (hhi : n ≤ 20325) :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = n := by
  interval_cases n
  · exact exists_20301
  · exact exists_20302
  · exact exists_20303
  · exact exists_20304
  · exact exists_20305
  · exact exists_20306
  · exact exists_20307
  · exact exists_20308
  · exact exists_20309
  · exact exists_20310
  · exact exists_20311
  · exact exists_20312
  · exact exists_20313
  · exact exists_20314
  · exact exists_20315
  · exact exists_20316
  · exact exists_20317
  · exact exists_20318
  · exact exists_20319
  · exact exists_20320
  · exact exists_20321
  · exact exists_20322
  · exact exists_20323
  · exact exists_20324
  · exact exists_20325
private theorem block_20326_20350 (n : ℕ) (hlo : 20326 ≤ n) (hhi : n ≤ 20350) :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = n := by
  interval_cases n
  · exact exists_20326
  · exact exists_20327
  · exact exists_20328
  · exact exists_20329
  · exact exists_20330
  · exact exists_20331
  · exact exists_20332
  · exact exists_20333
  · exact exists_20334
  · exact exists_20335
  · exact exists_20336
  · exact exists_20337
  · exact exists_20338
  · exact exists_20339
  · exact exists_20340
  · exact exists_20341
  · exact exists_20342
  · exact exists_20343
  · exact exists_20344
  · exact exists_20345
  · exact exists_20346
  · exact exists_20347
  · exact exists_20348
  · exact exists_20349
  · exact exists_20350
private theorem block_20351_20375 (n : ℕ) (hlo : 20351 ≤ n) (hhi : n ≤ 20375) :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = n := by
  interval_cases n
  · exact exists_20351
  · exact exists_20352
  · exact exists_20353
  · exact exists_20354
  · exact exists_20355
  · exact exists_20356
  · exact exists_20357
  · exact exists_20358
  · exact exists_20359
  · exact exists_20360
  · exact exists_20361
  · exact exists_20362
  · exact exists_20363
  · exact exists_20364
  · exact exists_20365
  · exact exists_20366
  · exact exists_20367
  · exact exists_20368
  · exact exists_20369
  · exact exists_20370
  · exact exists_20371
  · exact exists_20372
  · exact exists_20373
  · exact exists_20374
  · exact exists_20375
private theorem block_20376_20400 (n : ℕ) (hlo : 20376 ≤ n) (hhi : n ≤ 20400) :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = n := by
  interval_cases n
  · exact exists_20376
  · exact exists_20377
  · exact exists_20378
  · exact exists_20379
  · exact exists_20380
  · exact exists_20381
  · exact exists_20382
  · exact exists_20383
  · exact exists_20384
  · exact exists_20385
  · exact exists_20386
  · exact exists_20387
  · exact exists_20388
  · exact exists_20389
  · exact exists_20390
  · exact exists_20391
  · exact exists_20392
  · exact exists_20393
  · exact exists_20394
  · exact exists_20395
  · exact exists_20396
  · exact exists_20397
  · exact exists_20398
  · exact exists_20399
  · exact exists_20400
private theorem block_20401_20425 (n : ℕ) (hlo : 20401 ≤ n) (hhi : n ≤ 20425) :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = n := by
  interval_cases n
  · exact exists_20401
  · exact exists_20402
  · exact exists_20403
  · exact exists_20404
  · exact exists_20405
  · exact exists_20406
  · exact exists_20407
  · exact exists_20408
  · exact exists_20409
  · exact exists_20410
  · exact exists_20411
  · exact exists_20412
  · exact exists_20413
  · exact exists_20414
  · exact exists_20415
  · exact exists_20416
  · exact exists_20417
  · exact exists_20418
  · exact exists_20419
  · exact exists_20420
  · exact exists_20421
  · exact exists_20422
  · exact exists_20423
  · exact exists_20424
  · exact exists_20425
private theorem block_20426_20450 (n : ℕ) (hlo : 20426 ≤ n) (hhi : n ≤ 20450) :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = n := by
  interval_cases n
  · exact exists_20426
  · exact exists_20427
  · exact exists_20428
  · exact exists_20429
  · exact exists_20430
  · exact exists_20431
  · exact exists_20432
  · exact exists_20433
  · exact exists_20434
  · exact exists_20435
  · exact exists_20436
  · exact exists_20437
  · exact exists_20438
  · exact exists_20439
  · exact exists_20440
  · exact exists_20441
  · exact exists_20442
  · exact exists_20443
  · exact exists_20444
  · exact exists_20445
  · exact exists_20446
  · exact exists_20447
  · exact exists_20448
  · exact exists_20449
  · exact exists_20450

private theorem of_range (n : ℕ) (hlo : 20301 ≤ n) (hN : n ≤ 20450) :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = n := by
  rcases Nat.lt_or_ge n 20326 with h20326 | h20326
  · exact block_20301_20325 n hlo (Nat.lt_succ_iff.mp h20326)
  rcases Nat.lt_or_ge n 20351 with h20351 | h20351
  · exact block_20326_20350 n h20326 (Nat.lt_succ_iff.mp h20351)
  rcases Nat.lt_or_ge n 20376 with h20376 | h20376
  · exact block_20351_20375 n h20351 (Nat.lt_succ_iff.mp h20376)
  rcases Nat.lt_or_ge n 20401 with h20401 | h20401
  · exact block_20376_20400 n h20376 (Nat.lt_succ_iff.mp h20401)
  rcases Nat.lt_or_ge n 20426 with h20426 | h20426
  · exact block_20401_20425 n h20401 (Nat.lt_succ_iff.mp h20426)
  exact block_20426_20450 n h20426 hN

def H1 : Prop := ∀ n : ℕ, 20300 < n → n ≤ 20450 → ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = n

def H2 : Prop := ∀ n : ℕ, 20450 < n → ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = n

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 20301 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a018890_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 20450
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a018890_R1_H2_R1_H2_R1_H2_R1
