import OMAReductions.R_oeis_a071636_R1_H2_R1_H3_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a071636.R1.H2.R1.H3.R1.H2.R1 at k = 461 (cases in [312, 461]). -/

namespace OMA.R_oeis_a071636_R1_H2_R1_H3_R1_H2_R1_H2_R1

private theorem exists_312 : ∃ a ≤ 312, (24 * a + 17).Prime ∧ (24 * (312 - a) + 5).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_313 : ∃ a ≤ 313, (24 * a + 17).Prime ∧ (24 * (313 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_314 : ∃ a ≤ 314, (24 * a + 17).Prime ∧ (24 * (314 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_315 : ∃ a ≤ 315, (24 * a + 17).Prime ∧ (24 * (315 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_316 : ∃ a ≤ 316, (24 * a + 17).Prime ∧ (24 * (316 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_317 : ∃ a ≤ 317, (24 * a + 17).Prime ∧ (24 * (317 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_318 : ∃ a ≤ 318, (24 * a + 17).Prime ∧ (24 * (318 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_319 : ∃ a ≤ 319, (24 * a + 17).Prime ∧ (24 * (319 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_320 : ∃ a ≤ 320, (24 * a + 17).Prime ∧ (24 * (320 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_321 : ∃ a ≤ 321, (24 * a + 17).Prime ∧ (24 * (321 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_322 : ∃ a ≤ 322, (24 * a + 17).Prime ∧ (24 * (322 - a) + 5).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_323 : ∃ a ≤ 323, (24 * a + 17).Prime ∧ (24 * (323 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_324 : ∃ a ≤ 324, (24 * a + 17).Prime ∧ (24 * (324 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_325 : ∃ a ≤ 325, (24 * a + 17).Prime ∧ (24 * (325 - a) + 5).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_326 : ∃ a ≤ 326, (24 * a + 17).Prime ∧ (24 * (326 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_327 : ∃ a ≤ 327, (24 * a + 17).Prime ∧ (24 * (327 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_328 : ∃ a ≤ 328, (24 * a + 17).Prime ∧ (24 * (328 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_329 : ∃ a ≤ 329, (24 * a + 17).Prime ∧ (24 * (329 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_330 : ∃ a ≤ 330, (24 * a + 17).Prime ∧ (24 * (330 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_331 : ∃ a ≤ 331, (24 * a + 17).Prime ∧ (24 * (331 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_332 : ∃ a ≤ 332, (24 * a + 17).Prime ∧ (24 * (332 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_333 : ∃ a ≤ 333, (24 * a + 17).Prime ∧ (24 * (333 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_334 : ∃ a ≤ 334, (24 * a + 17).Prime ∧ (24 * (334 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_335 : ∃ a ≤ 335, (24 * a + 17).Prime ∧ (24 * (335 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_336 : ∃ a ≤ 336, (24 * a + 17).Prime ∧ (24 * (336 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_337 : ∃ a ≤ 337, (24 * a + 17).Prime ∧ (24 * (337 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_338 : ∃ a ≤ 338, (24 * a + 17).Prime ∧ (24 * (338 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_339 : ∃ a ≤ 339, (24 * a + 17).Prime ∧ (24 * (339 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_340 : ∃ a ≤ 340, (24 * a + 17).Prime ∧ (24 * (340 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_341 : ∃ a ≤ 341, (24 * a + 17).Prime ∧ (24 * (341 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_342 : ∃ a ≤ 342, (24 * a + 17).Prime ∧ (24 * (342 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343 : ∃ a ≤ 343, (24 * a + 17).Prime ∧ (24 * (343 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_344 : ∃ a ≤ 344, (24 * a + 17).Prime ∧ (24 * (344 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_345 : ∃ a ≤ 345, (24 * a + 17).Prime ∧ (24 * (345 - a) + 5).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_346 : ∃ a ≤ 346, (24 * a + 17).Prime ∧ (24 * (346 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_347 : ∃ a ≤ 347, (24 * a + 17).Prime ∧ (24 * (347 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_348 : ∃ a ≤ 348, (24 * a + 17).Prime ∧ (24 * (348 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_349 : ∃ a ≤ 349, (24 * a + 17).Prime ∧ (24 * (349 - a) + 5).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_350 : ∃ a ≤ 350, (24 * a + 17).Prime ∧ (24 * (350 - a) + 5).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_351 : ∃ a ≤ 351, (24 * a + 17).Prime ∧ (24 * (351 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_352 : ∃ a ≤ 352, (24 * a + 17).Prime ∧ (24 * (352 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_353 : ∃ a ≤ 353, (24 * a + 17).Prime ∧ (24 * (353 - a) + 5).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_354 : ∃ a ≤ 354, (24 * a + 17).Prime ∧ (24 * (354 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_355 : ∃ a ≤ 355, (24 * a + 17).Prime ∧ (24 * (355 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_356 : ∃ a ≤ 356, (24 * a + 17).Prime ∧ (24 * (356 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_357 : ∃ a ≤ 357, (24 * a + 17).Prime ∧ (24 * (357 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_358 : ∃ a ≤ 358, (24 * a + 17).Prime ∧ (24 * (358 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_359 : ∃ a ≤ 359, (24 * a + 17).Prime ∧ (24 * (359 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_360 : ∃ a ≤ 360, (24 * a + 17).Prime ∧ (24 * (360 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_361 : ∃ a ≤ 361, (24 * a + 17).Prime ∧ (24 * (361 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_362 : ∃ a ≤ 362, (24 * a + 17).Prime ∧ (24 * (362 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_363 : ∃ a ≤ 363, (24 * a + 17).Prime ∧ (24 * (363 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_364 : ∃ a ≤ 364, (24 * a + 17).Prime ∧ (24 * (364 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_365 : ∃ a ≤ 365, (24 * a + 17).Prime ∧ (24 * (365 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_366 : ∃ a ≤ 366, (24 * a + 17).Prime ∧ (24 * (366 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_367 : ∃ a ≤ 367, (24 * a + 17).Prime ∧ (24 * (367 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_368 : ∃ a ≤ 368, (24 * a + 17).Prime ∧ (24 * (368 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_369 : ∃ a ≤ 369, (24 * a + 17).Prime ∧ (24 * (369 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_370 : ∃ a ≤ 370, (24 * a + 17).Prime ∧ (24 * (370 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_371 : ∃ a ≤ 371, (24 * a + 17).Prime ∧ (24 * (371 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_372 : ∃ a ≤ 372, (24 * a + 17).Prime ∧ (24 * (372 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_373 : ∃ a ≤ 373, (24 * a + 17).Prime ∧ (24 * (373 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_374 : ∃ a ≤ 374, (24 * a + 17).Prime ∧ (24 * (374 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_375 : ∃ a ≤ 375, (24 * a + 17).Prime ∧ (24 * (375 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_376 : ∃ a ≤ 376, (24 * a + 17).Prime ∧ (24 * (376 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_377 : ∃ a ≤ 377, (24 * a + 17).Prime ∧ (24 * (377 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_378 : ∃ a ≤ 378, (24 * a + 17).Prime ∧ (24 * (378 - a) + 5).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_379 : ∃ a ≤ 379, (24 * a + 17).Prime ∧ (24 * (379 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_380 : ∃ a ≤ 380, (24 * a + 17).Prime ∧ (24 * (380 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_381 : ∃ a ≤ 381, (24 * a + 17).Prime ∧ (24 * (381 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_382 : ∃ a ≤ 382, (24 * a + 17).Prime ∧ (24 * (382 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_383 : ∃ a ≤ 383, (24 * a + 17).Prime ∧ (24 * (383 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_384 : ∃ a ≤ 384, (24 * a + 17).Prime ∧ (24 * (384 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_385 : ∃ a ≤ 385, (24 * a + 17).Prime ∧ (24 * (385 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_386 : ∃ a ≤ 386, (24 * a + 17).Prime ∧ (24 * (386 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_387 : ∃ a ≤ 387, (24 * a + 17).Prime ∧ (24 * (387 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_388 : ∃ a ≤ 388, (24 * a + 17).Prime ∧ (24 * (388 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_389 : ∃ a ≤ 389, (24 * a + 17).Prime ∧ (24 * (389 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_390 : ∃ a ≤ 390, (24 * a + 17).Prime ∧ (24 * (390 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_391 : ∃ a ≤ 391, (24 * a + 17).Prime ∧ (24 * (391 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_392 : ∃ a ≤ 392, (24 * a + 17).Prime ∧ (24 * (392 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_393 : ∃ a ≤ 393, (24 * a + 17).Prime ∧ (24 * (393 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_394 : ∃ a ≤ 394, (24 * a + 17).Prime ∧ (24 * (394 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_395 : ∃ a ≤ 395, (24 * a + 17).Prime ∧ (24 * (395 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_396 : ∃ a ≤ 396, (24 * a + 17).Prime ∧ (24 * (396 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_397 : ∃ a ≤ 397, (24 * a + 17).Prime ∧ (24 * (397 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_398 : ∃ a ≤ 398, (24 * a + 17).Prime ∧ (24 * (398 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_399 : ∃ a ≤ 399, (24 * a + 17).Prime ∧ (24 * (399 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_400 : ∃ a ≤ 400, (24 * a + 17).Prime ∧ (24 * (400 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_401 : ∃ a ≤ 401, (24 * a + 17).Prime ∧ (24 * (401 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_402 : ∃ a ≤ 402, (24 * a + 17).Prime ∧ (24 * (402 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_403 : ∃ a ≤ 403, (24 * a + 17).Prime ∧ (24 * (403 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_404 : ∃ a ≤ 404, (24 * a + 17).Prime ∧ (24 * (404 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_405 : ∃ a ≤ 405, (24 * a + 17).Prime ∧ (24 * (405 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_406 : ∃ a ≤ 406, (24 * a + 17).Prime ∧ (24 * (406 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_407 : ∃ a ≤ 407, (24 * a + 17).Prime ∧ (24 * (407 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_408 : ∃ a ≤ 408, (24 * a + 17).Prime ∧ (24 * (408 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_409 : ∃ a ≤ 409, (24 * a + 17).Prime ∧ (24 * (409 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_410 : ∃ a ≤ 410, (24 * a + 17).Prime ∧ (24 * (410 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_411 : ∃ a ≤ 411, (24 * a + 17).Prime ∧ (24 * (411 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_412 : ∃ a ≤ 412, (24 * a + 17).Prime ∧ (24 * (412 - a) + 5).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_413 : ∃ a ≤ 413, (24 * a + 17).Prime ∧ (24 * (413 - a) + 5).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_414 : ∃ a ≤ 414, (24 * a + 17).Prime ∧ (24 * (414 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_415 : ∃ a ≤ 415, (24 * a + 17).Prime ∧ (24 * (415 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_416 : ∃ a ≤ 416, (24 * a + 17).Prime ∧ (24 * (416 - a) + 5).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_417 : ∃ a ≤ 417, (24 * a + 17).Prime ∧ (24 * (417 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_418 : ∃ a ≤ 418, (24 * a + 17).Prime ∧ (24 * (418 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_419 : ∃ a ≤ 419, (24 * a + 17).Prime ∧ (24 * (419 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_420 : ∃ a ≤ 420, (24 * a + 17).Prime ∧ (24 * (420 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_421 : ∃ a ≤ 421, (24 * a + 17).Prime ∧ (24 * (421 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_422 : ∃ a ≤ 422, (24 * a + 17).Prime ∧ (24 * (422 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_423 : ∃ a ≤ 423, (24 * a + 17).Prime ∧ (24 * (423 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_424 : ∃ a ≤ 424, (24 * a + 17).Prime ∧ (24 * (424 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_425 : ∃ a ≤ 425, (24 * a + 17).Prime ∧ (24 * (425 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_426 : ∃ a ≤ 426, (24 * a + 17).Prime ∧ (24 * (426 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_427 : ∃ a ≤ 427, (24 * a + 17).Prime ∧ (24 * (427 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_428 : ∃ a ≤ 428, (24 * a + 17).Prime ∧ (24 * (428 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_429 : ∃ a ≤ 429, (24 * a + 17).Prime ∧ (24 * (429 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_430 : ∃ a ≤ 430, (24 * a + 17).Prime ∧ (24 * (430 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_431 : ∃ a ≤ 431, (24 * a + 17).Prime ∧ (24 * (431 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_432 : ∃ a ≤ 432, (24 * a + 17).Prime ∧ (24 * (432 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_433 : ∃ a ≤ 433, (24 * a + 17).Prime ∧ (24 * (433 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_434 : ∃ a ≤ 434, (24 * a + 17).Prime ∧ (24 * (434 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_435 : ∃ a ≤ 435, (24 * a + 17).Prime ∧ (24 * (435 - a) + 5).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_436 : ∃ a ≤ 436, (24 * a + 17).Prime ∧ (24 * (436 - a) + 5).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_437 : ∃ a ≤ 437, (24 * a + 17).Prime ∧ (24 * (437 - a) + 5).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_438 : ∃ a ≤ 438, (24 * a + 17).Prime ∧ (24 * (438 - a) + 5).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_439 : ∃ a ≤ 439, (24 * a + 17).Prime ∧ (24 * (439 - a) + 5).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_440 : ∃ a ≤ 440, (24 * a + 17).Prime ∧ (24 * (440 - a) + 5).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_441 : ∃ a ≤ 441, (24 * a + 17).Prime ∧ (24 * (441 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_442 : ∃ a ≤ 442, (24 * a + 17).Prime ∧ (24 * (442 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_443 : ∃ a ≤ 443, (24 * a + 17).Prime ∧ (24 * (443 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_444 : ∃ a ≤ 444, (24 * a + 17).Prime ∧ (24 * (444 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_445 : ∃ a ≤ 445, (24 * a + 17).Prime ∧ (24 * (445 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_446 : ∃ a ≤ 446, (24 * a + 17).Prime ∧ (24 * (446 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_447 : ∃ a ≤ 447, (24 * a + 17).Prime ∧ (24 * (447 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_448 : ∃ a ≤ 448, (24 * a + 17).Prime ∧ (24 * (448 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_449 : ∃ a ≤ 449, (24 * a + 17).Prime ∧ (24 * (449 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_450 : ∃ a ≤ 450, (24 * a + 17).Prime ∧ (24 * (450 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_451 : ∃ a ≤ 451, (24 * a + 17).Prime ∧ (24 * (451 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_452 : ∃ a ≤ 452, (24 * a + 17).Prime ∧ (24 * (452 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_453 : ∃ a ≤ 453, (24 * a + 17).Prime ∧ (24 * (453 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_454 : ∃ a ≤ 454, (24 * a + 17).Prime ∧ (24 * (454 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_455 : ∃ a ≤ 455, (24 * a + 17).Prime ∧ (24 * (455 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_456 : ∃ a ≤ 456, (24 * a + 17).Prime ∧ (24 * (456 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_457 : ∃ a ≤ 457, (24 * a + 17).Prime ∧ (24 * (457 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_458 : ∃ a ≤ 458, (24 * a + 17).Prime ∧ (24 * (458 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_459 : ∃ a ≤ 459, (24 * a + 17).Prime ∧ (24 * (459 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_460 : ∃ a ≤ 460, (24 * a + 17).Prime ∧ (24 * (460 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_461 : ∃ a ≤ 461, (24 * a + 17).Prime ∧ (24 * (461 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩

private theorem block_312_336 (k : ℕ) (hlo : 312 ≤ k) (hhi : k ≤ 336) :
    ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime := by
  interval_cases k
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
  · exact exists_336
private theorem block_337_361 (k : ℕ) (hlo : 337 ≤ k) (hhi : k ≤ 361) :
    ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime := by
  interval_cases k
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
  · exact exists_361
private theorem block_362_386 (k : ℕ) (hlo : 362 ≤ k) (hhi : k ≤ 386) :
    ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime := by
  interval_cases k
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
  · exact exists_386
private theorem block_387_411 (k : ℕ) (hlo : 387 ≤ k) (hhi : k ≤ 411) :
    ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime := by
  interval_cases k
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
private theorem block_412_436 (k : ℕ) (hlo : 412 ≤ k) (hhi : k ≤ 436) :
    ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime := by
  interval_cases k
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
private theorem block_437_461 (k : ℕ) (hlo : 437 ≤ k) (hhi : k ≤ 461) :
    ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime := by
  interval_cases k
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
  · exact exists_451
  · exact exists_452
  · exact exists_453
  · exact exists_454
  · exact exists_455
  · exact exists_456
  · exact exists_457
  · exact exists_458
  · exact exists_459
  · exact exists_460
  · exact exists_461

private theorem of_range (k : ℕ) (hlo : 312 ≤ k) (hN : k ≤ 461) :
    ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime := by
  rcases Nat.lt_or_ge k 337 with h337 | h337
  · exact block_312_336 k hlo (Nat.lt_succ_iff.mp h337)
  rcases Nat.lt_or_ge k 362 with h362 | h362
  · exact block_337_361 k h337 (Nat.lt_succ_iff.mp h362)
  rcases Nat.lt_or_ge k 387 with h387 | h387
  · exact block_362_386 k h362 (Nat.lt_succ_iff.mp h387)
  rcases Nat.lt_or_ge k 412 with h412 | h412
  · exact block_387_411 k h387 (Nat.lt_succ_iff.mp h412)
  rcases Nat.lt_or_ge k 437 with h437 | h437
  · exact block_412_436 k h412 (Nat.lt_succ_iff.mp h437)
  exact block_437_461 k h437 hN

def H1 : Prop := ∀ k : ℕ, 311 < k → k ≤ 461 → ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime

def H2 : Prop := ∀ k : ℕ, 461 < k → ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime

theorem H1_holds : H1 := by
  intro k hlo hhi
  have hl : 312 ≤ k := by omega
  exact of_range k hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a071636_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 461
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a071636_R1_H2_R1_H3_R1_H2_R1_H2_R1
