import OMAReductions.R_oeis_a182481_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a182481.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 3450 (cases in [3301, 3450]). -/

namespace OMA.R_oeis_a182481_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_3301 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3301 - 1) ∧ Nat.Prime (6 * k * 3301 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3302 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3302 - 1) ∧ Nat.Prime (6 * k * 3302 + 1) :=
  ⟨40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3303 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3303 - 1) ∧ Nat.Prime (6 * k * 3303 + 1) :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3304 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3304 - 1) ∧ Nat.Prime (6 * k * 3304 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3305 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3305 - 1) ∧ Nat.Prime (6 * k * 3305 + 1) :=
  ⟨25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3306 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3306 - 1) ∧ Nat.Prime (6 * k * 3306 + 1) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3307 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3307 - 1) ∧ Nat.Prime (6 * k * 3307 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3308 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3308 - 1) ∧ Nat.Prime (6 * k * 3308 + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3309 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3309 - 1) ∧ Nat.Prime (6 * k * 3309 + 1) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3310 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3310 - 1) ∧ Nat.Prime (6 * k * 3310 + 1) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3311 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3311 - 1) ∧ Nat.Prime (6 * k * 3311 + 1) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3312 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3312 - 1) ∧ Nat.Prime (6 * k * 3312 + 1) :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3313 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3313 - 1) ∧ Nat.Prime (6 * k * 3313 + 1) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3314 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3314 - 1) ∧ Nat.Prime (6 * k * 3314 + 1) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3315 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3315 - 1) ∧ Nat.Prime (6 * k * 3315 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3316 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3316 - 1) ∧ Nat.Prime (6 * k * 3316 + 1) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3317 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3317 - 1) ∧ Nat.Prime (6 * k * 3317 + 1) :=
  ⟨39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3318 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3318 - 1) ∧ Nat.Prime (6 * k * 3318 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3319 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3319 - 1) ∧ Nat.Prime (6 * k * 3319 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3320 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3320 - 1) ∧ Nat.Prime (6 * k * 3320 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3321 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3321 - 1) ∧ Nat.Prime (6 * k * 3321 + 1) :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3322 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3322 - 1) ∧ Nat.Prime (6 * k * 3322 + 1) :=
  ⟨50, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3323 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3323 - 1) ∧ Nat.Prime (6 * k * 3323 + 1) :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3324 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3324 - 1) ∧ Nat.Prime (6 * k * 3324 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3325 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3325 - 1) ∧ Nat.Prime (6 * k * 3325 + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3326 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3326 - 1) ∧ Nat.Prime (6 * k * 3326 + 1) :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3327 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3327 - 1) ∧ Nat.Prime (6 * k * 3327 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3328 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3328 - 1) ∧ Nat.Prime (6 * k * 3328 + 1) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3329 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3329 - 1) ∧ Nat.Prime (6 * k * 3329 + 1) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3330 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3330 - 1) ∧ Nat.Prime (6 * k * 3330 + 1) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3331 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3331 - 1) ∧ Nat.Prime (6 * k * 3331 + 1) :=
  ⟨53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3332 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3332 - 1) ∧ Nat.Prime (6 * k * 3332 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3333 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3333 - 1) ∧ Nat.Prime (6 * k * 3333 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3334 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3334 - 1) ∧ Nat.Prime (6 * k * 3334 + 1) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3335 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3335 - 1) ∧ Nat.Prime (6 * k * 3335 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3336 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3336 - 1) ∧ Nat.Prime (6 * k * 3336 + 1) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3337 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3337 - 1) ∧ Nat.Prime (6 * k * 3337 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3338 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3338 - 1) ∧ Nat.Prime (6 * k * 3338 + 1) :=
  ⟨75, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3339 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3339 - 1) ∧ Nat.Prime (6 * k * 3339 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3340 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3340 - 1) ∧ Nat.Prime (6 * k * 3340 + 1) :=
  ⟨26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3341 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3341 - 1) ∧ Nat.Prime (6 * k * 3341 + 1) :=
  ⟨35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3342 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3342 - 1) ∧ Nat.Prime (6 * k * 3342 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3343 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3343 - 1) ∧ Nat.Prime (6 * k * 3343 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3344 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3344 - 1) ∧ Nat.Prime (6 * k * 3344 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3345 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3345 - 1) ∧ Nat.Prime (6 * k * 3345 + 1) :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3346 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3346 - 1) ∧ Nat.Prime (6 * k * 3346 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3347 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3347 - 1) ∧ Nat.Prime (6 * k * 3347 + 1) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3348 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3348 - 1) ∧ Nat.Prime (6 * k * 3348 + 1) :=
  ⟨36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3349 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3349 - 1) ∧ Nat.Prime (6 * k * 3349 + 1) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3350 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3350 - 1) ∧ Nat.Prime (6 * k * 3350 + 1) :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3351 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3351 - 1) ∧ Nat.Prime (6 * k * 3351 + 1) :=
  ⟨35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3352 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3352 - 1) ∧ Nat.Prime (6 * k * 3352 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3353 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3353 - 1) ∧ Nat.Prime (6 * k * 3353 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3354 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3354 - 1) ∧ Nat.Prime (6 * k * 3354 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3355 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3355 - 1) ∧ Nat.Prime (6 * k * 3355 + 1) :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3356 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3356 - 1) ∧ Nat.Prime (6 * k * 3356 + 1) :=
  ⟨45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3357 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3357 - 1) ∧ Nat.Prime (6 * k * 3357 + 1) :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3358 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3358 - 1) ∧ Nat.Prime (6 * k * 3358 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3359 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3359 - 1) ∧ Nat.Prime (6 * k * 3359 + 1) :=
  ⟨37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3360 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3360 - 1) ∧ Nat.Prime (6 * k * 3360 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3361 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3361 - 1) ∧ Nat.Prime (6 * k * 3361 + 1) :=
  ⟨25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3362 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3362 - 1) ∧ Nat.Prime (6 * k * 3362 + 1) :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3363 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3363 - 1) ∧ Nat.Prime (6 * k * 3363 + 1) :=
  ⟨55, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3364 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3364 - 1) ∧ Nat.Prime (6 * k * 3364 + 1) :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3365 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3365 - 1) ∧ Nat.Prime (6 * k * 3365 + 1) :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3366 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3366 - 1) ∧ Nat.Prime (6 * k * 3366 + 1) :=
  ⟨32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3367 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3367 - 1) ∧ Nat.Prime (6 * k * 3367 + 1) :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3368 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3368 - 1) ∧ Nat.Prime (6 * k * 3368 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3369 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3369 - 1) ∧ Nat.Prime (6 * k * 3369 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3370 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3370 - 1) ∧ Nat.Prime (6 * k * 3370 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3371 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3371 - 1) ∧ Nat.Prime (6 * k * 3371 + 1) :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3372 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3372 - 1) ∧ Nat.Prime (6 * k * 3372 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3373 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3373 - 1) ∧ Nat.Prime (6 * k * 3373 + 1) :=
  ⟨31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3374 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3374 - 1) ∧ Nat.Prime (6 * k * 3374 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3375 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3375 - 1) ∧ Nat.Prime (6 * k * 3375 + 1) :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3376 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3376 - 1) ∧ Nat.Prime (6 * k * 3376 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3377 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3377 - 1) ∧ Nat.Prime (6 * k * 3377 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3378 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3378 - 1) ∧ Nat.Prime (6 * k * 3378 + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3379 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3379 - 1) ∧ Nat.Prime (6 * k * 3379 + 1) :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3380 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3380 - 1) ∧ Nat.Prime (6 * k * 3380 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3381 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3381 - 1) ∧ Nat.Prime (6 * k * 3381 + 1) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3382 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3382 - 1) ∧ Nat.Prime (6 * k * 3382 + 1) :=
  ⟨35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3383 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3383 - 1) ∧ Nat.Prime (6 * k * 3383 + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3384 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3384 - 1) ∧ Nat.Prime (6 * k * 3384 + 1) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3385 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3385 - 1) ∧ Nat.Prime (6 * k * 3385 + 1) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3386 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3386 - 1) ∧ Nat.Prime (6 * k * 3386 + 1) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3387 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3387 - 1) ∧ Nat.Prime (6 * k * 3387 + 1) :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3388 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3388 - 1) ∧ Nat.Prime (6 * k * 3388 + 1) :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3389 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3389 - 1) ∧ Nat.Prime (6 * k * 3389 + 1) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3390 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3390 - 1) ∧ Nat.Prime (6 * k * 3390 + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3391 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3391 - 1) ∧ Nat.Prime (6 * k * 3391 + 1) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3392 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3392 - 1) ∧ Nat.Prime (6 * k * 3392 + 1) :=
  ⟨35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3393 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3393 - 1) ∧ Nat.Prime (6 * k * 3393 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3394 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3394 - 1) ∧ Nat.Prime (6 * k * 3394 + 1) :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3395 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3395 - 1) ∧ Nat.Prime (6 * k * 3395 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3396 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3396 - 1) ∧ Nat.Prime (6 * k * 3396 + 1) :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3397 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3397 - 1) ∧ Nat.Prime (6 * k * 3397 + 1) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3398 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3398 - 1) ∧ Nat.Prime (6 * k * 3398 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3399 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3399 - 1) ∧ Nat.Prime (6 * k * 3399 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3400 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3400 - 1) ∧ Nat.Prime (6 * k * 3400 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3401 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3401 - 1) ∧ Nat.Prime (6 * k * 3401 + 1) :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3402 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3402 - 1) ∧ Nat.Prime (6 * k * 3402 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3403 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3403 - 1) ∧ Nat.Prime (6 * k * 3403 + 1) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3404 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3404 - 1) ∧ Nat.Prime (6 * k * 3404 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3405 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3405 - 1) ∧ Nat.Prime (6 * k * 3405 + 1) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3406 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3406 - 1) ∧ Nat.Prime (6 * k * 3406 + 1) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3407 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3407 - 1) ∧ Nat.Prime (6 * k * 3407 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3408 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3408 - 1) ∧ Nat.Prime (6 * k * 3408 + 1) :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3409 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3409 - 1) ∧ Nat.Prime (6 * k * 3409 + 1) :=
  ⟨22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3410 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3410 - 1) ∧ Nat.Prime (6 * k * 3410 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3411 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3411 - 1) ∧ Nat.Prime (6 * k * 3411 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3412 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3412 - 1) ∧ Nat.Prime (6 * k * 3412 + 1) :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3413 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3413 - 1) ∧ Nat.Prime (6 * k * 3413 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3414 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3414 - 1) ∧ Nat.Prime (6 * k * 3414 + 1) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3415 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3415 - 1) ∧ Nat.Prime (6 * k * 3415 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3416 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3416 - 1) ∧ Nat.Prime (6 * k * 3416 + 1) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3417 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3417 - 1) ∧ Nat.Prime (6 * k * 3417 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3418 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3418 - 1) ∧ Nat.Prime (6 * k * 3418 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3419 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3419 - 1) ∧ Nat.Prime (6 * k * 3419 + 1) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3420 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3420 - 1) ∧ Nat.Prime (6 * k * 3420 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3421 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3421 - 1) ∧ Nat.Prime (6 * k * 3421 + 1) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3422 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3422 - 1) ∧ Nat.Prime (6 * k * 3422 + 1) :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3423 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3423 - 1) ∧ Nat.Prime (6 * k * 3423 + 1) :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3424 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3424 - 1) ∧ Nat.Prime (6 * k * 3424 + 1) :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3425 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3425 - 1) ∧ Nat.Prime (6 * k * 3425 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3426 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3426 - 1) ∧ Nat.Prime (6 * k * 3426 + 1) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3427 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3427 - 1) ∧ Nat.Prime (6 * k * 3427 + 1) :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3428 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3428 - 1) ∧ Nat.Prime (6 * k * 3428 + 1) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3429 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3429 - 1) ∧ Nat.Prime (6 * k * 3429 + 1) :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3430 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3430 - 1) ∧ Nat.Prime (6 * k * 3430 + 1) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3431 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3431 - 1) ∧ Nat.Prime (6 * k * 3431 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3432 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3432 - 1) ∧ Nat.Prime (6 * k * 3432 + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3433 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3433 - 1) ∧ Nat.Prime (6 * k * 3433 + 1) :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3434 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3434 - 1) ∧ Nat.Prime (6 * k * 3434 + 1) :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3435 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3435 - 1) ∧ Nat.Prime (6 * k * 3435 + 1) :=
  ⟨26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3436 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3436 - 1) ∧ Nat.Prime (6 * k * 3436 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3437 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3437 - 1) ∧ Nat.Prime (6 * k * 3437 + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3438 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3438 - 1) ∧ Nat.Prime (6 * k * 3438 + 1) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3439 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3439 - 1) ∧ Nat.Prime (6 * k * 3439 + 1) :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3440 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3440 - 1) ∧ Nat.Prime (6 * k * 3440 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3441 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3441 - 1) ∧ Nat.Prime (6 * k * 3441 + 1) :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3442 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3442 - 1) ∧ Nat.Prime (6 * k * 3442 + 1) :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3443 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3443 - 1) ∧ Nat.Prime (6 * k * 3443 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3444 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3444 - 1) ∧ Nat.Prime (6 * k * 3444 + 1) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3445 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3445 - 1) ∧ Nat.Prime (6 * k * 3445 + 1) :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3446 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3446 - 1) ∧ Nat.Prime (6 * k * 3446 + 1) :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3447 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3447 - 1) ∧ Nat.Prime (6 * k * 3447 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3448 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3448 - 1) ∧ Nat.Prime (6 * k * 3448 + 1) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3449 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3449 - 1) ∧ Nat.Prime (6 * k * 3449 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3450 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3450 - 1) ∧ Nat.Prime (6 * k * 3450 + 1) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩

private theorem block_3301_3325 (n : ℕ) (hlo : 3301 ≤ n) (hhi : n ≤ 3325) :
    ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1) := by
  interval_cases n
  · exact exists_3301
  · exact exists_3302
  · exact exists_3303
  · exact exists_3304
  · exact exists_3305
  · exact exists_3306
  · exact exists_3307
  · exact exists_3308
  · exact exists_3309
  · exact exists_3310
  · exact exists_3311
  · exact exists_3312
  · exact exists_3313
  · exact exists_3314
  · exact exists_3315
  · exact exists_3316
  · exact exists_3317
  · exact exists_3318
  · exact exists_3319
  · exact exists_3320
  · exact exists_3321
  · exact exists_3322
  · exact exists_3323
  · exact exists_3324
  · exact exists_3325
private theorem block_3326_3350 (n : ℕ) (hlo : 3326 ≤ n) (hhi : n ≤ 3350) :
    ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1) := by
  interval_cases n
  · exact exists_3326
  · exact exists_3327
  · exact exists_3328
  · exact exists_3329
  · exact exists_3330
  · exact exists_3331
  · exact exists_3332
  · exact exists_3333
  · exact exists_3334
  · exact exists_3335
  · exact exists_3336
  · exact exists_3337
  · exact exists_3338
  · exact exists_3339
  · exact exists_3340
  · exact exists_3341
  · exact exists_3342
  · exact exists_3343
  · exact exists_3344
  · exact exists_3345
  · exact exists_3346
  · exact exists_3347
  · exact exists_3348
  · exact exists_3349
  · exact exists_3350
private theorem block_3351_3375 (n : ℕ) (hlo : 3351 ≤ n) (hhi : n ≤ 3375) :
    ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1) := by
  interval_cases n
  · exact exists_3351
  · exact exists_3352
  · exact exists_3353
  · exact exists_3354
  · exact exists_3355
  · exact exists_3356
  · exact exists_3357
  · exact exists_3358
  · exact exists_3359
  · exact exists_3360
  · exact exists_3361
  · exact exists_3362
  · exact exists_3363
  · exact exists_3364
  · exact exists_3365
  · exact exists_3366
  · exact exists_3367
  · exact exists_3368
  · exact exists_3369
  · exact exists_3370
  · exact exists_3371
  · exact exists_3372
  · exact exists_3373
  · exact exists_3374
  · exact exists_3375
private theorem block_3376_3400 (n : ℕ) (hlo : 3376 ≤ n) (hhi : n ≤ 3400) :
    ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1) := by
  interval_cases n
  · exact exists_3376
  · exact exists_3377
  · exact exists_3378
  · exact exists_3379
  · exact exists_3380
  · exact exists_3381
  · exact exists_3382
  · exact exists_3383
  · exact exists_3384
  · exact exists_3385
  · exact exists_3386
  · exact exists_3387
  · exact exists_3388
  · exact exists_3389
  · exact exists_3390
  · exact exists_3391
  · exact exists_3392
  · exact exists_3393
  · exact exists_3394
  · exact exists_3395
  · exact exists_3396
  · exact exists_3397
  · exact exists_3398
  · exact exists_3399
  · exact exists_3400
private theorem block_3401_3425 (n : ℕ) (hlo : 3401 ≤ n) (hhi : n ≤ 3425) :
    ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1) := by
  interval_cases n
  · exact exists_3401
  · exact exists_3402
  · exact exists_3403
  · exact exists_3404
  · exact exists_3405
  · exact exists_3406
  · exact exists_3407
  · exact exists_3408
  · exact exists_3409
  · exact exists_3410
  · exact exists_3411
  · exact exists_3412
  · exact exists_3413
  · exact exists_3414
  · exact exists_3415
  · exact exists_3416
  · exact exists_3417
  · exact exists_3418
  · exact exists_3419
  · exact exists_3420
  · exact exists_3421
  · exact exists_3422
  · exact exists_3423
  · exact exists_3424
  · exact exists_3425
private theorem block_3426_3450 (n : ℕ) (hlo : 3426 ≤ n) (hhi : n ≤ 3450) :
    ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1) := by
  interval_cases n
  · exact exists_3426
  · exact exists_3427
  · exact exists_3428
  · exact exists_3429
  · exact exists_3430
  · exact exists_3431
  · exact exists_3432
  · exact exists_3433
  · exact exists_3434
  · exact exists_3435
  · exact exists_3436
  · exact exists_3437
  · exact exists_3438
  · exact exists_3439
  · exact exists_3440
  · exact exists_3441
  · exact exists_3442
  · exact exists_3443
  · exact exists_3444
  · exact exists_3445
  · exact exists_3446
  · exact exists_3447
  · exact exists_3448
  · exact exists_3449
  · exact exists_3450

private theorem of_range (n : ℕ) (hlo : 3301 ≤ n) (hN : n ≤ 3450) :
    ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1) := by
  rcases Nat.lt_or_ge n 3326 with h3326 | h3326
  · exact block_3301_3325 n hlo (Nat.lt_succ_iff.mp h3326)
  rcases Nat.lt_or_ge n 3351 with h3351 | h3351
  · exact block_3326_3350 n h3326 (Nat.lt_succ_iff.mp h3351)
  rcases Nat.lt_or_ge n 3376 with h3376 | h3376
  · exact block_3351_3375 n h3351 (Nat.lt_succ_iff.mp h3376)
  rcases Nat.lt_or_ge n 3401 with h3401 | h3401
  · exact block_3376_3400 n h3376 (Nat.lt_succ_iff.mp h3401)
  rcases Nat.lt_or_ge n 3426 with h3426 | h3426
  · exact block_3401_3425 n h3401 (Nat.lt_succ_iff.mp h3426)
  exact block_3426_3450 n h3426 hN

def H1 : Prop := ∀ n : ℕ, 3300 < n → n ≤ 3450 → ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1)

def H2 : Prop := ∀ n : ℕ, 3450 < n → ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1)

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 3301 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a182481_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 3450
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a182481_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
