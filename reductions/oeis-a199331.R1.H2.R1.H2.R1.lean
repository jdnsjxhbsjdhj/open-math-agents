import OMAReductions.R_oeis_a199331_R1_H2_R1
import Mathlib
open OMA.S_oeis_a199331

/-! Threshold split for H2 of oeis-a199331.R1.H2.R1 at n = 450 (cases in [301, 450]). -/

namespace OMA.R_oeis_a199331_R1_H2_R1_H2_R1

private theorem exists_301 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 301 :=
  ⟨6, 295, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨5, 59, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_302 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 302 :=
  ⟨4, 298, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 149, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_303 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 303 :=
  ⟨4, 299, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨13, 23, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_304 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 304 :=
  ⟨6, 298, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 149, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_305 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 305 :=
  ⟨4, 301, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨7, 43, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_306 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 306 :=
  ⟨4, 302, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 151, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_307 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 307 :=
  ⟨4, 303, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨3, 101, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_308 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 308 :=
  ⟨6, 302, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 151, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_309 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 309 :=
  ⟨4, 305, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨5, 61, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_310 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 310 :=
  ⟨9, 301, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨7, 43, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_311 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 311 :=
  ⟨6, 305, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨5, 61, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_312 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 312 :=
  ⟨9, 303, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 101, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_313 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 313 :=
  ⟨4, 309, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨3, 103, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_314 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 314 :=
  ⟨9, 305, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨5, 61, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_315 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 315 :=
  ⟨6, 309, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 103, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_316 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 316 :=
  ⟨14, 302, ⟨2, 7, by norm_num, by norm_num, by norm_num⟩, ⟨2, 151, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_317 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 317 :=
  ⟨14, 303, ⟨2, 7, by norm_num, by norm_num, by norm_num⟩, ⟨3, 101, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_318 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 318 :=
  ⟨4, 314, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 157, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_319 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 319 :=
  ⟨10, 309, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨3, 103, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_320 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 320 :=
  ⟨6, 314, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 157, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_321 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 321 :=
  ⟨22, 299, ⟨2, 11, by norm_num, by norm_num, by norm_num⟩, ⟨13, 23, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_322 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 322 :=
  ⟨21, 301, ⟨3, 7, by norm_num, by norm_num, by norm_num⟩, ⟨7, 43, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_323 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 323 :=
  ⟨4, 319, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨11, 29, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_324 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 324 :=
  ⟨10, 314, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨2, 157, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_325 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 325 :=
  ⟨4, 321, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨3, 107, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_326 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 326 :=
  ⟨21, 305, ⟨3, 7, by norm_num, by norm_num, by norm_num⟩, ⟨5, 61, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_327 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 327 :=
  ⟨4, 323, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨17, 19, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_328 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 328 :=
  ⟨9, 319, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨11, 29, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_329 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 329 :=
  ⟨6, 323, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨17, 19, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_330 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 330 :=
  ⟨4, 326, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 163, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_331 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 331 :=
  ⟨4, 327, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨3, 109, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_332 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 332 :=
  ⟨6, 326, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 163, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_333 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 333 :=
  ⟨4, 329, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨7, 47, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_334 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 334 :=
  ⟨15, 319, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, ⟨11, 29, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_335 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 335 :=
  ⟨6, 329, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨7, 47, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_336 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 336 :=
  ⟨9, 327, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 109, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_337 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 337 :=
  ⟨10, 327, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨3, 109, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_338 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 338 :=
  ⟨4, 334, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 167, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_339 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 339 :=
  ⟨4, 335, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨5, 67, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_340 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 340 :=
  ⟨6, 334, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 167, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_341 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 341 :=
  ⟨6, 335, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨5, 67, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_342 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 342 :=
  ⟨15, 327, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, ⟨3, 109, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_343 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 343 :=
  ⟨4, 339, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨3, 113, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_344 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 344 :=
  ⟨9, 335, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨5, 67, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_345 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 345 :=
  ⟨4, 341, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨11, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_346 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 346 :=
  ⟨25, 321, ⟨5, 5, by norm_num, by norm_num, by norm_num⟩, ⟨3, 107, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_347 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 347 :=
  ⟨6, 341, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨11, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_348 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 348 :=
  ⟨9, 339, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 113, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_349 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 349 :=
  ⟨10, 339, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨3, 113, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_350 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 350 :=
  ⟨4, 346, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 173, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_351 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 351 :=
  ⟨10, 341, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨11, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_352 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 352 :=
  ⟨6, 346, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 173, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_353 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 353 :=
  ⟨14, 339, ⟨2, 7, by norm_num, by norm_num, by norm_num⟩, ⟨3, 113, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_354 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 354 :=
  ⟨15, 339, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, ⟨3, 113, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_355 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 355 :=
  ⟨9, 346, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 173, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_356 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 356 :=
  ⟨10, 346, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨2, 173, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_357 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 357 :=
  ⟨22, 335, ⟨2, 11, by norm_num, by norm_num, by norm_num⟩, ⟨5, 67, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_358 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 358 :=
  ⟨35, 323, ⟨5, 7, by norm_num, by norm_num, by norm_num⟩, ⟨17, 19, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_359 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 359 :=
  ⟨4, 355, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨5, 71, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_360 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 360 :=
  ⟨14, 346, ⟨2, 7, by norm_num, by norm_num, by norm_num⟩, ⟨2, 173, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_361 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 361 :=
  ⟨6, 355, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨5, 71, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_362 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 362 :=
  ⟨4, 358, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 179, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_363 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 363 :=
  ⟨22, 341, ⟨2, 11, by norm_num, by norm_num, by norm_num⟩, ⟨11, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_364 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 364 :=
  ⟨6, 358, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 179, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_365 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 365 :=
  ⟨4, 361, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨19, 19, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_366 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 366 :=
  ⟨4, 362, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 181, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_367 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 367 :=
  ⟨6, 361, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨19, 19, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_368 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 368 :=
  ⟨6, 362, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 181, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_369 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 369 :=
  ⟨4, 365, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨5, 73, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_370 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 370 :=
  ⟨9, 361, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨19, 19, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_371 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 371 :=
  ⟨6, 365, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨5, 73, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_372 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 372 :=
  ⟨10, 362, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨2, 181, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_373 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 373 :=
  ⟨15, 358, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, ⟨2, 179, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_374 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 374 :=
  ⟨9, 365, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨5, 73, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_375 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 375 :=
  ⟨4, 371, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨7, 53, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_376 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 376 :=
  ⟨14, 362, ⟨2, 7, by norm_num, by norm_num, by norm_num⟩, ⟨2, 181, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_377 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 377 :=
  ⟨6, 371, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨7, 53, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_378 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 378 :=
  ⟨39, 339, ⟨3, 13, by norm_num, by norm_num, by norm_num⟩, ⟨3, 113, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_379 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 379 :=
  ⟨14, 365, ⟨2, 7, by norm_num, by norm_num, by norm_num⟩, ⟨5, 73, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_380 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 380 :=
  ⟨9, 371, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨7, 53, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_381 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 381 :=
  ⟨4, 377, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨13, 29, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_382 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 382 :=
  ⟨21, 361, ⟨3, 7, by norm_num, by norm_num, by norm_num⟩, ⟨19, 19, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_383 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 383 :=
  ⟨6, 377, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨13, 29, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_384 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 384 :=
  ⟨22, 362, ⟨2, 11, by norm_num, by norm_num, by norm_num⟩, ⟨2, 181, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_385 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 385 :=
  ⟨4, 381, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨3, 127, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_386 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 386 :=
  ⟨4, 382, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 191, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_387 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 387 :=
  ⟨6, 381, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 127, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_388 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 388 :=
  ⟨6, 382, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 191, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_389 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 389 :=
  ⟨34, 355, ⟨2, 17, by norm_num, by norm_num, by norm_num⟩, ⟨5, 71, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_390 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 390 :=
  ⟨4, 386, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 193, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_391 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 391 :=
  ⟨9, 382, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 191, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_392 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 392 :=
  ⟨6, 386, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 193, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_393 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 393 :=
  ⟨22, 371, ⟨2, 11, by norm_num, by norm_num, by norm_num⟩, ⟨7, 53, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_394 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 394 :=
  ⟨33, 361, ⟨3, 11, by norm_num, by norm_num, by norm_num⟩, ⟨19, 19, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_395 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 395 :=
  ⟨4, 391, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨17, 23, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_396 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 396 :=
  ⟨10, 386, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨2, 193, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_397 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 397 :=
  ⟨4, 393, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨3, 131, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_398 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 398 :=
  ⟨4, 394, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 197, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_399 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 399 :=
  ⟨4, 395, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨5, 79, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_400 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 400 :=
  ⟨6, 394, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 197, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_401 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 401 :=
  ⟨6, 395, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨5, 79, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_402 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 402 :=
  ⟨4, 398, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 199, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_403 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 403 :=
  ⟨9, 394, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 197, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_404 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 404 :=
  ⟨6, 398, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 199, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_405 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 405 :=
  ⟨10, 395, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨5, 79, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_406 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 406 :=
  ⟨15, 391, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, ⟨17, 23, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_407 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 407 :=
  ⟨4, 403, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨13, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_408 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 408 :=
  ⟨10, 398, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨2, 199, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_409 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 409 :=
  ⟨6, 403, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨13, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_410 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 410 :=
  ⟨15, 395, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, ⟨5, 79, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_411 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 411 :=
  ⟨4, 407, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨11, 37, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_412 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 412 :=
  ⟨9, 403, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨13, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_413 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 413 :=
  ⟨6, 407, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨11, 37, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_414 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 414 :=
  ⟨21, 393, ⟨3, 7, by norm_num, by norm_num, by norm_num⟩, ⟨3, 131, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_415 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 415 :=
  ⟨4, 411, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨3, 137, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_416 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 416 :=
  ⟨9, 407, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨11, 37, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_417 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 417 :=
  ⟨4, 413, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨7, 59, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_418 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 418 :=
  ⟨15, 403, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, ⟨13, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_419 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 419 :=
  ⟨4, 415, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨5, 83, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_420 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 420 :=
  ⟨9, 411, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 137, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_421 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 421 :=
  ⟨4, 417, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨3, 139, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_422 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 422 :=
  ⟨9, 413, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨7, 59, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_423 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 423 :=
  ⟨6, 417, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 139, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_424 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 424 :=
  ⟨9, 415, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨5, 83, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_425 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 425 :=
  ⟨10, 415, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨5, 83, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_426 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 426 :=
  ⟨4, 422, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 211, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_427 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 427 :=
  ⟨10, 417, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨3, 139, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_428 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 428 :=
  ⟨6, 422, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 211, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_429 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 429 :=
  ⟨14, 415, ⟨2, 7, by norm_num, by norm_num, by norm_num⟩, ⟨5, 83, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_430 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 430 :=
  ⟨15, 415, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, ⟨5, 83, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_431 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 431 :=
  ⟨4, 427, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨7, 61, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_432 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 432 :=
  ⟨10, 422, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨2, 211, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_433 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 433 :=
  ⟨6, 427, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨7, 61, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_434 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 434 :=
  ⟨21, 413, ⟨3, 7, by norm_num, by norm_num, by norm_num⟩, ⟨7, 59, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_435 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 435 :=
  ⟨22, 413, ⟨2, 11, by norm_num, by norm_num, by norm_num⟩, ⟨7, 59, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_436 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 436 :=
  ⟨9, 427, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨7, 61, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_437 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 437 :=
  ⟨10, 427, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨7, 61, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_438 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 438 :=
  ⟨21, 417, ⟨3, 7, by norm_num, by norm_num, by norm_num⟩, ⟨3, 139, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_439 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 439 :=
  ⟨22, 417, ⟨2, 11, by norm_num, by norm_num, by norm_num⟩, ⟨3, 139, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_440 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 440 :=
  ⟨25, 415, ⟨5, 5, by norm_num, by norm_num, by norm_num⟩, ⟨5, 83, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_441 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 441 :=
  ⟨4, 437, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨19, 23, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_442 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 442 :=
  ⟨15, 427, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, ⟨7, 61, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_443 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 443 :=
  ⟨6, 437, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨19, 23, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_444 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 444 :=
  ⟨22, 422, ⟨2, 11, by norm_num, by norm_num, by norm_num⟩, ⟨2, 211, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_445 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 445 :=
  ⟨34, 411, ⟨2, 17, by norm_num, by norm_num, by norm_num⟩, ⟨3, 137, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_446 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 446 :=
  ⟨9, 437, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨19, 23, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_447 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 447 :=
  ⟨10, 437, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨19, 23, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_448 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 448 :=
  ⟨21, 427, ⟨3, 7, by norm_num, by norm_num, by norm_num⟩, ⟨7, 61, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_449 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 449 :=
  ⟨4, 445, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨5, 89, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_450 : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = 450 :=
  ⟨4, 446, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 223, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩

private theorem block_301_325 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 325) :
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = n := by
  interval_cases n
  · exact exists_301
  · exact exists_302
  · exact exists_303
  · exact exists_304
  · exact exists_305
  · exact exists_306
  · exact exists_307
  · exact exists_308
  · exact exists_309
  · exact exists_310
  · exact exists_311
  · exact exists_312
  · exact exists_313
  · exact exists_314
  · exact exists_315
  · exact exists_316
  · exact exists_317
  · exact exists_318
  · exact exists_319
  · exact exists_320
  · exact exists_321
  · exact exists_322
  · exact exists_323
  · exact exists_324
  · exact exists_325
private theorem block_326_350 (n : ℕ) (hlo : 326 ≤ n) (hhi : n ≤ 350) :
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = n := by
  interval_cases n
  · exact exists_326
  · exact exists_327
  · exact exists_328
  · exact exists_329
  · exact exists_330
  · exact exists_331
  · exact exists_332
  · exact exists_333
  · exact exists_334
  · exact exists_335
  · exact exists_336
  · exact exists_337
  · exact exists_338
  · exact exists_339
  · exact exists_340
  · exact exists_341
  · exact exists_342
  · exact exists_343
  · exact exists_344
  · exact exists_345
  · exact exists_346
  · exact exists_347
  · exact exists_348
  · exact exists_349
  · exact exists_350
private theorem block_351_375 (n : ℕ) (hlo : 351 ≤ n) (hhi : n ≤ 375) :
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = n := by
  interval_cases n
  · exact exists_351
  · exact exists_352
  · exact exists_353
  · exact exists_354
  · exact exists_355
  · exact exists_356
  · exact exists_357
  · exact exists_358
  · exact exists_359
  · exact exists_360
  · exact exists_361
  · exact exists_362
  · exact exists_363
  · exact exists_364
  · exact exists_365
  · exact exists_366
  · exact exists_367
  · exact exists_368
  · exact exists_369
  · exact exists_370
  · exact exists_371
  · exact exists_372
  · exact exists_373
  · exact exists_374
  · exact exists_375
private theorem block_376_400 (n : ℕ) (hlo : 376 ≤ n) (hhi : n ≤ 400) :
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = n := by
  interval_cases n
  · exact exists_376
  · exact exists_377
  · exact exists_378
  · exact exists_379
  · exact exists_380
  · exact exists_381
  · exact exists_382
  · exact exists_383
  · exact exists_384
  · exact exists_385
  · exact exists_386
  · exact exists_387
  · exact exists_388
  · exact exists_389
  · exact exists_390
  · exact exists_391
  · exact exists_392
  · exact exists_393
  · exact exists_394
  · exact exists_395
  · exact exists_396
  · exact exists_397
  · exact exists_398
  · exact exists_399
  · exact exists_400
private theorem block_401_425 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 425) :
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = n := by
  interval_cases n
  · exact exists_401
  · exact exists_402
  · exact exists_403
  · exact exists_404
  · exact exists_405
  · exact exists_406
  · exact exists_407
  · exact exists_408
  · exact exists_409
  · exact exists_410
  · exact exists_411
  · exact exists_412
  · exact exists_413
  · exact exists_414
  · exact exists_415
  · exact exists_416
  · exact exists_417
  · exact exists_418
  · exact exists_419
  · exact exists_420
  · exact exists_421
  · exact exists_422
  · exact exists_423
  · exact exists_424
  · exact exists_425
private theorem block_426_450 (n : ℕ) (hlo : 426 ≤ n) (hhi : n ≤ 450) :
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = n := by
  interval_cases n
  · exact exists_426
  · exact exists_427
  · exact exists_428
  · exact exists_429
  · exact exists_430
  · exact exists_431
  · exact exists_432
  · exact exists_433
  · exact exists_434
  · exact exists_435
  · exact exists_436
  · exact exists_437
  · exact exists_438
  · exact exists_439
  · exact exists_440
  · exact exists_441
  · exact exists_442
  · exact exists_443
  · exact exists_444
  · exact exists_445
  · exact exists_446
  · exact exists_447
  · exact exists_448
  · exact exists_449
  · exact exists_450

private theorem of_range (n : ℕ) (hlo : 301 ≤ n) (hN : n ≤ 450) :
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = n := by
  rcases Nat.lt_or_ge n 326 with h326 | h326
  · exact block_301_325 n hlo (Nat.lt_succ_iff.mp h326)
  rcases Nat.lt_or_ge n 351 with h351 | h351
  · exact block_326_350 n h326 (Nat.lt_succ_iff.mp h351)
  rcases Nat.lt_or_ge n 376 with h376 | h376
  · exact block_351_375 n h351 (Nat.lt_succ_iff.mp h376)
  rcases Nat.lt_or_ge n 401 with h401 | h401
  · exact block_376_400 n h376 (Nat.lt_succ_iff.mp h401)
  rcases Nat.lt_or_ge n 426 with h426 | h426
  · exact block_401_425 n h401 (Nat.lt_succ_iff.mp h426)
  exact block_426_450 n h426 hN

def H1 : Prop := ∀ n : ℕ, 300 < n → n ≤ 450 → ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = n

def H2 : Prop := ∀ n : ℕ, 450 < n → ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a + b = n

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 301 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a199331_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 450
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a199331_R1_H2_R1_H2_R1
