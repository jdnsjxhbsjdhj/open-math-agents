import OMAReductions.R_oeis_a053001_R3_H1_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a053001.R3.H1.R1.H2.R1 at N = 400. -/

namespace OMA.R_oeis_a053001_R3_H1_R1_H2_R1_H2_R1

private theorem exists_311 : ∃ p : ℕ, p.Prime ∧ 311 ^ 2 < p ∧ p < (311 + 1) ^ 2 := ⟨96731, by norm_num, by norm_num, by norm_num⟩
private theorem exists_312 : ∃ p : ℕ, p.Prime ∧ 312 ^ 2 < p ∧ p < (312 + 1) ^ 2 := ⟨97367, by norm_num, by norm_num, by norm_num⟩
private theorem exists_313 : ∃ p : ℕ, p.Prime ∧ 313 ^ 2 < p ∧ p < (313 + 1) ^ 2 := ⟨97973, by norm_num, by norm_num, by norm_num⟩
private theorem exists_314 : ∃ p : ℕ, p.Prime ∧ 314 ^ 2 < p ∧ p < (314 + 1) ^ 2 := ⟨98597, by norm_num, by norm_num, by norm_num⟩
private theorem exists_315 : ∃ p : ℕ, p.Prime ∧ 315 ^ 2 < p ∧ p < (315 + 1) ^ 2 := ⟨99233, by norm_num, by norm_num, by norm_num⟩
private theorem exists_316 : ∃ p : ℕ, p.Prime ∧ 316 ^ 2 < p ∧ p < (316 + 1) ^ 2 := ⟨99859, by norm_num, by norm_num, by norm_num⟩
private theorem exists_317 : ∃ p : ℕ, p.Prime ∧ 317 ^ 2 < p ∧ p < (317 + 1) ^ 2 := ⟨100493, by norm_num, by norm_num, by norm_num⟩
private theorem exists_318 : ∃ p : ℕ, p.Prime ∧ 318 ^ 2 < p ∧ p < (318 + 1) ^ 2 := ⟨101141, by norm_num, by norm_num, by norm_num⟩
private theorem exists_319 : ∃ p : ℕ, p.Prime ∧ 319 ^ 2 < p ∧ p < (319 + 1) ^ 2 := ⟨101771, by norm_num, by norm_num, by norm_num⟩
private theorem exists_320 : ∃ p : ℕ, p.Prime ∧ 320 ^ 2 < p ∧ p < (320 + 1) ^ 2 := ⟨102407, by norm_num, by norm_num, by norm_num⟩
private theorem exists_321 : ∃ p : ℕ, p.Prime ∧ 321 ^ 2 < p ∧ p < (321 + 1) ^ 2 := ⟨103043, by norm_num, by norm_num, by norm_num⟩
private theorem exists_322 : ∃ p : ℕ, p.Prime ∧ 322 ^ 2 < p ∧ p < (322 + 1) ^ 2 := ⟨103687, by norm_num, by norm_num, by norm_num⟩
private theorem exists_323 : ∃ p : ℕ, p.Prime ∧ 323 ^ 2 < p ∧ p < (323 + 1) ^ 2 := ⟨104347, by norm_num, by norm_num, by norm_num⟩
private theorem exists_324 : ∃ p : ℕ, p.Prime ∧ 324 ^ 2 < p ∧ p < (324 + 1) ^ 2 := ⟨104987, by norm_num, by norm_num, by norm_num⟩
private theorem exists_325 : ∃ p : ℕ, p.Prime ∧ 325 ^ 2 < p ∧ p < (325 + 1) ^ 2 := ⟨105649, by norm_num, by norm_num, by norm_num⟩
private theorem exists_326 : ∃ p : ℕ, p.Prime ∧ 326 ^ 2 < p ∧ p < (326 + 1) ^ 2 := ⟨106277, by norm_num, by norm_num, by norm_num⟩
private theorem exists_327 : ∃ p : ℕ, p.Prime ∧ 327 ^ 2 < p ∧ p < (327 + 1) ^ 2 := ⟨106937, by norm_num, by norm_num, by norm_num⟩
private theorem exists_328 : ∃ p : ℕ, p.Prime ∧ 328 ^ 2 < p ∧ p < (328 + 1) ^ 2 := ⟨107599, by norm_num, by norm_num, by norm_num⟩
private theorem exists_329 : ∃ p : ℕ, p.Prime ∧ 329 ^ 2 < p ∧ p < (329 + 1) ^ 2 := ⟨108247, by norm_num, by norm_num, by norm_num⟩
private theorem exists_330 : ∃ p : ℕ, p.Prime ∧ 330 ^ 2 < p ∧ p < (330 + 1) ^ 2 := ⟨108907, by norm_num, by norm_num, by norm_num⟩
private theorem exists_331 : ∃ p : ℕ, p.Prime ∧ 331 ^ 2 < p ∧ p < (331 + 1) ^ 2 := ⟨109567, by norm_num, by norm_num, by norm_num⟩
private theorem exists_332 : ∃ p : ℕ, p.Prime ∧ 332 ^ 2 < p ∧ p < (332 + 1) ^ 2 := ⟨110233, by norm_num, by norm_num, by norm_num⟩
private theorem exists_333 : ∃ p : ℕ, p.Prime ∧ 333 ^ 2 < p ∧ p < (333 + 1) ^ 2 := ⟨110899, by norm_num, by norm_num, by norm_num⟩
private theorem exists_334 : ∃ p : ℕ, p.Prime ∧ 334 ^ 2 < p ∧ p < (334 + 1) ^ 2 := ⟨111577, by norm_num, by norm_num, by norm_num⟩
private theorem exists_335 : ∃ p : ℕ, p.Prime ∧ 335 ^ 2 < p ∧ p < (335 + 1) ^ 2 := ⟨112237, by norm_num, by norm_num, by norm_num⟩
private theorem exists_336 : ∃ p : ℕ, p.Prime ∧ 336 ^ 2 < p ∧ p < (336 + 1) ^ 2 := ⟨112901, by norm_num, by norm_num, by norm_num⟩
private theorem exists_337 : ∃ p : ℕ, p.Prime ∧ 337 ^ 2 < p ∧ p < (337 + 1) ^ 2 := ⟨113591, by norm_num, by norm_num, by norm_num⟩
private theorem exists_338 : ∃ p : ℕ, p.Prime ∧ 338 ^ 2 < p ∧ p < (338 + 1) ^ 2 := ⟨114259, by norm_num, by norm_num, by norm_num⟩
private theorem exists_339 : ∃ p : ℕ, p.Prime ∧ 339 ^ 2 < p ∧ p < (339 + 1) ^ 2 := ⟨114941, by norm_num, by norm_num, by norm_num⟩
private theorem exists_340 : ∃ p : ℕ, p.Prime ∧ 340 ^ 2 < p ∧ p < (340 + 1) ^ 2 := ⟨115601, by norm_num, by norm_num, by norm_num⟩
private theorem exists_341 : ∃ p : ℕ, p.Prime ∧ 341 ^ 2 < p ∧ p < (341 + 1) ^ 2 := ⟨116293, by norm_num, by norm_num, by norm_num⟩
private theorem exists_342 : ∃ p : ℕ, p.Prime ∧ 342 ^ 2 < p ∧ p < (342 + 1) ^ 2 := ⟨116969, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343 : ∃ p : ℕ, p.Prime ∧ 343 ^ 2 < p ∧ p < (343 + 1) ^ 2 := ⟨117659, by norm_num, by norm_num, by norm_num⟩
private theorem exists_344 : ∃ p : ℕ, p.Prime ∧ 344 ^ 2 < p ∧ p < (344 + 1) ^ 2 := ⟨118343, by norm_num, by norm_num, by norm_num⟩
private theorem exists_345 : ∃ p : ℕ, p.Prime ∧ 345 ^ 2 < p ∧ p < (345 + 1) ^ 2 := ⟨119027, by norm_num, by norm_num, by norm_num⟩
private theorem exists_346 : ∃ p : ℕ, p.Prime ∧ 346 ^ 2 < p ∧ p < (346 + 1) ^ 2 := ⟨119723, by norm_num, by norm_num, by norm_num⟩
private theorem exists_347 : ∃ p : ℕ, p.Prime ∧ 347 ^ 2 < p ∧ p < (347 + 1) ^ 2 := ⟨120413, by norm_num, by norm_num, by norm_num⟩
private theorem exists_348 : ∃ p : ℕ, p.Prime ∧ 348 ^ 2 < p ∧ p < (348 + 1) ^ 2 := ⟨121123, by norm_num, by norm_num, by norm_num⟩
private theorem exists_349 : ∃ p : ℕ, p.Prime ∧ 349 ^ 2 < p ∧ p < (349 + 1) ^ 2 := ⟨121843, by norm_num, by norm_num, by norm_num⟩
private theorem exists_350 : ∃ p : ℕ, p.Prime ∧ 350 ^ 2 < p ∧ p < (350 + 1) ^ 2 := ⟨122501, by norm_num, by norm_num, by norm_num⟩
private theorem exists_351 : ∃ p : ℕ, p.Prime ∧ 351 ^ 2 < p ∧ p < (351 + 1) ^ 2 := ⟨123203, by norm_num, by norm_num, by norm_num⟩
private theorem exists_352 : ∃ p : ℕ, p.Prime ∧ 352 ^ 2 < p ∧ p < (352 + 1) ^ 2 := ⟨123911, by norm_num, by norm_num, by norm_num⟩
private theorem exists_353 : ∃ p : ℕ, p.Prime ∧ 353 ^ 2 < p ∧ p < (353 + 1) ^ 2 := ⟨124633, by norm_num, by norm_num, by norm_num⟩
private theorem exists_354 : ∃ p : ℕ, p.Prime ∧ 354 ^ 2 < p ∧ p < (354 + 1) ^ 2 := ⟨125329, by norm_num, by norm_num, by norm_num⟩
private theorem exists_355 : ∃ p : ℕ, p.Prime ∧ 355 ^ 2 < p ∧ p < (355 + 1) ^ 2 := ⟨126031, by norm_num, by norm_num, by norm_num⟩
private theorem exists_356 : ∃ p : ℕ, p.Prime ∧ 356 ^ 2 < p ∧ p < (356 + 1) ^ 2 := ⟨126739, by norm_num, by norm_num, by norm_num⟩
private theorem exists_357 : ∃ p : ℕ, p.Prime ∧ 357 ^ 2 < p ∧ p < (357 + 1) ^ 2 := ⟨127453, by norm_num, by norm_num, by norm_num⟩
private theorem exists_358 : ∃ p : ℕ, p.Prime ∧ 358 ^ 2 < p ∧ p < (358 + 1) ^ 2 := ⟨128173, by norm_num, by norm_num, by norm_num⟩
private theorem exists_359 : ∃ p : ℕ, p.Prime ∧ 359 ^ 2 < p ∧ p < (359 + 1) ^ 2 := ⟨128903, by norm_num, by norm_num, by norm_num⟩
private theorem exists_360 : ∃ p : ℕ, p.Prime ∧ 360 ^ 2 < p ∧ p < (360 + 1) ^ 2 := ⟨129607, by norm_num, by norm_num, by norm_num⟩
private theorem exists_361 : ∃ p : ℕ, p.Prime ∧ 361 ^ 2 < p ∧ p < (361 + 1) ^ 2 := ⟨130337, by norm_num, by norm_num, by norm_num⟩
private theorem exists_362 : ∃ p : ℕ, p.Prime ∧ 362 ^ 2 < p ∧ p < (362 + 1) ^ 2 := ⟨131059, by norm_num, by norm_num, by norm_num⟩
private theorem exists_363 : ∃ p : ℕ, p.Prime ∧ 363 ^ 2 < p ∧ p < (363 + 1) ^ 2 := ⟨131771, by norm_num, by norm_num, by norm_num⟩
private theorem exists_364 : ∃ p : ℕ, p.Prime ∧ 364 ^ 2 < p ∧ p < (364 + 1) ^ 2 := ⟨132499, by norm_num, by norm_num, by norm_num⟩
private theorem exists_365 : ∃ p : ℕ, p.Prime ∧ 365 ^ 2 < p ∧ p < (365 + 1) ^ 2 := ⟨133241, by norm_num, by norm_num, by norm_num⟩
private theorem exists_366 : ∃ p : ℕ, p.Prime ∧ 366 ^ 2 < p ∧ p < (366 + 1) ^ 2 := ⟨133963, by norm_num, by norm_num, by norm_num⟩
private theorem exists_367 : ∃ p : ℕ, p.Prime ∧ 367 ^ 2 < p ∧ p < (367 + 1) ^ 2 := ⟨134699, by norm_num, by norm_num, by norm_num⟩
private theorem exists_368 : ∃ p : ℕ, p.Prime ∧ 368 ^ 2 < p ∧ p < (368 + 1) ^ 2 := ⟨135427, by norm_num, by norm_num, by norm_num⟩
private theorem exists_369 : ∃ p : ℕ, p.Prime ∧ 369 ^ 2 < p ∧ p < (369 + 1) ^ 2 := ⟨136163, by norm_num, by norm_num, by norm_num⟩
private theorem exists_370 : ∃ p : ℕ, p.Prime ∧ 370 ^ 2 < p ∧ p < (370 + 1) ^ 2 := ⟨136943, by norm_num, by norm_num, by norm_num⟩
private theorem exists_371 : ∃ p : ℕ, p.Prime ∧ 371 ^ 2 < p ∧ p < (371 + 1) ^ 2 := ⟨137653, by norm_num, by norm_num, by norm_num⟩
private theorem exists_372 : ∃ p : ℕ, p.Prime ∧ 372 ^ 2 < p ∧ p < (372 + 1) ^ 2 := ⟨138389, by norm_num, by norm_num, by norm_num⟩
private theorem exists_373 : ∃ p : ℕ, p.Prime ∧ 373 ^ 2 < p ∧ p < (373 + 1) ^ 2 := ⟨139133, by norm_num, by norm_num, by norm_num⟩
private theorem exists_374 : ∃ p : ℕ, p.Prime ∧ 374 ^ 2 < p ∧ p < (374 + 1) ^ 2 := ⟨139883, by norm_num, by norm_num, by norm_num⟩
private theorem exists_375 : ∃ p : ℕ, p.Prime ∧ 375 ^ 2 < p ∧ p < (375 + 1) ^ 2 := ⟨140627, by norm_num, by norm_num, by norm_num⟩
private theorem exists_376 : ∃ p : ℕ, p.Prime ∧ 376 ^ 2 < p ∧ p < (376 + 1) ^ 2 := ⟨141397, by norm_num, by norm_num, by norm_num⟩
private theorem exists_377 : ∃ p : ℕ, p.Prime ∧ 377 ^ 2 < p ∧ p < (377 + 1) ^ 2 := ⟨142151, by norm_num, by norm_num, by norm_num⟩
private theorem exists_378 : ∃ p : ℕ, p.Prime ∧ 378 ^ 2 < p ∧ p < (378 + 1) ^ 2 := ⟨142897, by norm_num, by norm_num, by norm_num⟩
private theorem exists_379 : ∃ p : ℕ, p.Prime ∧ 379 ^ 2 < p ∧ p < (379 + 1) ^ 2 := ⟨143651, by norm_num, by norm_num, by norm_num⟩
private theorem exists_380 : ∃ p : ℕ, p.Prime ∧ 380 ^ 2 < p ∧ p < (380 + 1) ^ 2 := ⟨144407, by norm_num, by norm_num, by norm_num⟩
private theorem exists_381 : ∃ p : ℕ, p.Prime ∧ 381 ^ 2 < p ∧ p < (381 + 1) ^ 2 := ⟨145177, by norm_num, by norm_num, by norm_num⟩
private theorem exists_382 : ∃ p : ℕ, p.Prime ∧ 382 ^ 2 < p ∧ p < (382 + 1) ^ 2 := ⟨145931, by norm_num, by norm_num, by norm_num⟩
private theorem exists_383 : ∃ p : ℕ, p.Prime ∧ 383 ^ 2 < p ∧ p < (383 + 1) ^ 2 := ⟨146701, by norm_num, by norm_num, by norm_num⟩
private theorem exists_384 : ∃ p : ℕ, p.Prime ∧ 384 ^ 2 < p ∧ p < (384 + 1) ^ 2 := ⟨147457, by norm_num, by norm_num, by norm_num⟩
private theorem exists_385 : ∃ p : ℕ, p.Prime ∧ 385 ^ 2 < p ∧ p < (385 + 1) ^ 2 := ⟨148229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_386 : ∃ p : ℕ, p.Prime ∧ 386 ^ 2 < p ∧ p < (386 + 1) ^ 2 := ⟨148997, by norm_num, by norm_num, by norm_num⟩
private theorem exists_387 : ∃ p : ℕ, p.Prime ∧ 387 ^ 2 < p ∧ p < (387 + 1) ^ 2 := ⟨149771, by norm_num, by norm_num, by norm_num⟩
private theorem exists_388 : ∃ p : ℕ, p.Prime ∧ 388 ^ 2 < p ∧ p < (388 + 1) ^ 2 := ⟨150551, by norm_num, by norm_num, by norm_num⟩
private theorem exists_389 : ∃ p : ℕ, p.Prime ∧ 389 ^ 2 < p ∧ p < (389 + 1) ^ 2 := ⟨151337, by norm_num, by norm_num, by norm_num⟩
private theorem exists_390 : ∃ p : ℕ, p.Prime ∧ 390 ^ 2 < p ∧ p < (390 + 1) ^ 2 := ⟨152111, by norm_num, by norm_num, by norm_num⟩
private theorem exists_391 : ∃ p : ℕ, p.Prime ∧ 391 ^ 2 < p ∧ p < (391 + 1) ^ 2 := ⟨152897, by norm_num, by norm_num, by norm_num⟩
private theorem exists_392 : ∃ p : ℕ, p.Prime ∧ 392 ^ 2 < p ∧ p < (392 + 1) ^ 2 := ⟨153689, by norm_num, by norm_num, by norm_num⟩
private theorem exists_393 : ∃ p : ℕ, p.Prime ∧ 393 ^ 2 < p ∧ p < (393 + 1) ^ 2 := ⟨154459, by norm_num, by norm_num, by norm_num⟩
private theorem exists_394 : ∃ p : ℕ, p.Prime ∧ 394 ^ 2 < p ∧ p < (394 + 1) ^ 2 := ⟨155251, by norm_num, by norm_num, by norm_num⟩
private theorem exists_395 : ∃ p : ℕ, p.Prime ∧ 395 ^ 2 < p ∧ p < (395 + 1) ^ 2 := ⟨156041, by norm_num, by norm_num, by norm_num⟩
private theorem exists_396 : ∃ p : ℕ, p.Prime ∧ 396 ^ 2 < p ∧ p < (396 + 1) ^ 2 := ⟨156817, by norm_num, by norm_num, by norm_num⟩
private theorem exists_397 : ∃ p : ℕ, p.Prime ∧ 397 ^ 2 < p ∧ p < (397 + 1) ^ 2 := ⟨157627, by norm_num, by norm_num, by norm_num⟩
private theorem exists_398 : ∃ p : ℕ, p.Prime ∧ 398 ^ 2 < p ∧ p < (398 + 1) ^ 2 := ⟨158407, by norm_num, by norm_num, by norm_num⟩
private theorem exists_399 : ∃ p : ℕ, p.Prime ∧ 399 ^ 2 < p ∧ p < (399 + 1) ^ 2 := ⟨159209, by norm_num, by norm_num, by norm_num⟩
private theorem exists_400 : ∃ p : ℕ, p.Prime ∧ 400 ^ 2 < p ∧ p < (400 + 1) ^ 2 := ⟨160001, by norm_num, by norm_num, by norm_num⟩

private theorem block_311_335 (N : ℕ) (hlo : 311 ≤ N) (hhi : N ≤ 335) :
    ∃ p : ℕ, p.Prime ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2 := by
  interval_cases N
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

private theorem block_336_360 (N : ℕ) (hlo : 336 ≤ N) (hhi : N ≤ 360) :
    ∃ p : ℕ, p.Prime ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2 := by
  interval_cases N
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

private theorem block_361_385 (N : ℕ) (hlo : 361 ≤ N) (hhi : N ≤ 385) :
    ∃ p : ℕ, p.Prime ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2 := by
  interval_cases N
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

private theorem block_386_400 (N : ℕ) (hlo : 386 ≤ N) (hhi : N ≤ 400) :
    ∃ p : ℕ, p.Prime ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2 := by
  interval_cases N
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

private theorem of_range (N : ℕ) (hlo : 311 ≤ N) (hN : N ≤ 400) :
    ∃ p : ℕ, p.Prime ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2 := by
  rcases Nat.lt_or_ge N 336 with h336 | h336
  · exact block_311_335 N hlo (Nat.lt_succ_iff.mp h336)
  have hlo := h336
  rcases Nat.lt_or_ge N 361 with h361 | h361
  · exact block_336_360 N hlo (Nat.lt_succ_iff.mp h361)
  have hlo := h361
  rcases Nat.lt_or_ge N 386 with h386 | h386
  · exact block_361_385 N hlo (Nat.lt_succ_iff.mp h386)
  have hlo := h386
  exact block_386_400 N hlo hN

def H1 : Prop := ∀ N : ℕ, 310 < N → N ≤ 400 → N < 10 ^ 12 → ∃ p : ℕ, p.Prime ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2

def H2 : Prop := ∀ N : ℕ, 400 < N → N < 10 ^ 12 → ∃ p : ℕ, p.Prime ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2

theorem H1_holds : H1 := by
  intro N hlo hhi h0
  have hl : 311 ≤ N := by omega
  exact of_range N hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a053001_R3_H1_R1_H2_R1.H2 := by
  intro h1 h2 N hlo a0
  by_cases hle : N ≤ 400
  · exact h1 N hlo hle a0
  · exact h2 N (by omega) a0

end OMA.R_oeis_a053001_R3_H1_R1_H2_R1_H2_R1
