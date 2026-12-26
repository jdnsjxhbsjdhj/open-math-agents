import OMAReductions.R_oeis_a053001_R2_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a053001.R2.H1.R1.H2.R1.H2.R1 at N = 520. -/

namespace OMA.R_oeis_a053001_R2_H1_R1_H2_R1_H2_R1_H2_R1

private theorem exists_401 : ∃ p : ℕ, p.Prime ∧ 401 ^ 2 < p ∧ p < (401 + 1) ^ 2 := ⟨160807, by norm_num, by norm_num, by norm_num⟩
private theorem exists_402 : ∃ p : ℕ, p.Prime ∧ 402 ^ 2 < p ∧ p < (402 + 1) ^ 2 := ⟨161611, by norm_num, by norm_num, by norm_num⟩
private theorem exists_403 : ∃ p : ℕ, p.Prime ∧ 403 ^ 2 < p ∧ p < (403 + 1) ^ 2 := ⟨162413, by norm_num, by norm_num, by norm_num⟩
private theorem exists_404 : ∃ p : ℕ, p.Prime ∧ 404 ^ 2 < p ∧ p < (404 + 1) ^ 2 := ⟨163223, by norm_num, by norm_num, by norm_num⟩
private theorem exists_405 : ∃ p : ℕ, p.Prime ∧ 405 ^ 2 < p ∧ p < (405 + 1) ^ 2 := ⟨164039, by norm_num, by norm_num, by norm_num⟩
private theorem exists_406 : ∃ p : ℕ, p.Prime ∧ 406 ^ 2 < p ∧ p < (406 + 1) ^ 2 := ⟨164837, by norm_num, by norm_num, by norm_num⟩
private theorem exists_407 : ∃ p : ℕ, p.Prime ∧ 407 ^ 2 < p ∧ p < (407 + 1) ^ 2 := ⟨165653, by norm_num, by norm_num, by norm_num⟩
private theorem exists_408 : ∃ p : ℕ, p.Prime ∧ 408 ^ 2 < p ∧ p < (408 + 1) ^ 2 := ⟨166471, by norm_num, by norm_num, by norm_num⟩
private theorem exists_409 : ∃ p : ℕ, p.Prime ∧ 409 ^ 2 < p ∧ p < (409 + 1) ^ 2 := ⟨167309, by norm_num, by norm_num, by norm_num⟩
private theorem exists_410 : ∃ p : ℕ, p.Prime ∧ 410 ^ 2 < p ∧ p < (410 + 1) ^ 2 := ⟨168109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_411 : ∃ p : ℕ, p.Prime ∧ 411 ^ 2 < p ∧ p < (411 + 1) ^ 2 := ⟨168937, by norm_num, by norm_num, by norm_num⟩
private theorem exists_412 : ∃ p : ℕ, p.Prime ∧ 412 ^ 2 < p ∧ p < (412 + 1) ^ 2 := ⟨169751, by norm_num, by norm_num, by norm_num⟩
private theorem exists_413 : ∃ p : ℕ, p.Prime ∧ 413 ^ 2 < p ∧ p < (413 + 1) ^ 2 := ⟨170579, by norm_num, by norm_num, by norm_num⟩
private theorem exists_414 : ∃ p : ℕ, p.Prime ∧ 414 ^ 2 < p ∧ p < (414 + 1) ^ 2 := ⟨171401, by norm_num, by norm_num, by norm_num⟩
private theorem exists_415 : ∃ p : ℕ, p.Prime ∧ 415 ^ 2 < p ∧ p < (415 + 1) ^ 2 := ⟨172243, by norm_num, by norm_num, by norm_num⟩
private theorem exists_416 : ∃ p : ℕ, p.Prime ∧ 416 ^ 2 < p ∧ p < (416 + 1) ^ 2 := ⟨173059, by norm_num, by norm_num, by norm_num⟩
private theorem exists_417 : ∃ p : ℕ, p.Prime ∧ 417 ^ 2 < p ∧ p < (417 + 1) ^ 2 := ⟨173891, by norm_num, by norm_num, by norm_num⟩
private theorem exists_418 : ∃ p : ℕ, p.Prime ∧ 418 ^ 2 < p ∧ p < (418 + 1) ^ 2 := ⟨174737, by norm_num, by norm_num, by norm_num⟩
private theorem exists_419 : ∃ p : ℕ, p.Prime ∧ 419 ^ 2 < p ∧ p < (419 + 1) ^ 2 := ⟨175573, by norm_num, by norm_num, by norm_num⟩
private theorem exists_420 : ∃ p : ℕ, p.Prime ∧ 420 ^ 2 < p ∧ p < (420 + 1) ^ 2 := ⟨176401, by norm_num, by norm_num, by norm_num⟩
private theorem exists_421 : ∃ p : ℕ, p.Prime ∧ 421 ^ 2 < p ∧ p < (421 + 1) ^ 2 := ⟨177257, by norm_num, by norm_num, by norm_num⟩
private theorem exists_422 : ∃ p : ℕ, p.Prime ∧ 422 ^ 2 < p ∧ p < (422 + 1) ^ 2 := ⟨178091, by norm_num, by norm_num, by norm_num⟩
private theorem exists_423 : ∃ p : ℕ, p.Prime ∧ 423 ^ 2 < p ∧ p < (423 + 1) ^ 2 := ⟨178931, by norm_num, by norm_num, by norm_num⟩
private theorem exists_424 : ∃ p : ℕ, p.Prime ∧ 424 ^ 2 < p ∧ p < (424 + 1) ^ 2 := ⟨179779, by norm_num, by norm_num, by norm_num⟩
private theorem exists_425 : ∃ p : ℕ, p.Prime ∧ 425 ^ 2 < p ∧ p < (425 + 1) ^ 2 := ⟨180629, by norm_num, by norm_num, by norm_num⟩
private theorem exists_426 : ∃ p : ℕ, p.Prime ∧ 426 ^ 2 < p ∧ p < (426 + 1) ^ 2 := ⟨181499, by norm_num, by norm_num, by norm_num⟩
private theorem exists_427 : ∃ p : ℕ, p.Prime ∧ 427 ^ 2 < p ∧ p < (427 + 1) ^ 2 := ⟨182333, by norm_num, by norm_num, by norm_num⟩
private theorem exists_428 : ∃ p : ℕ, p.Prime ∧ 428 ^ 2 < p ∧ p < (428 + 1) ^ 2 := ⟨183191, by norm_num, by norm_num, by norm_num⟩
private theorem exists_429 : ∃ p : ℕ, p.Prime ∧ 429 ^ 2 < p ∧ p < (429 + 1) ^ 2 := ⟨184043, by norm_num, by norm_num, by norm_num⟩
private theorem exists_430 : ∃ p : ℕ, p.Prime ∧ 430 ^ 2 < p ∧ p < (430 + 1) ^ 2 := ⟨184901, by norm_num, by norm_num, by norm_num⟩
private theorem exists_431 : ∃ p : ℕ, p.Prime ∧ 431 ^ 2 < p ∧ p < (431 + 1) ^ 2 := ⟨185767, by norm_num, by norm_num, by norm_num⟩
private theorem exists_432 : ∃ p : ℕ, p.Prime ∧ 432 ^ 2 < p ∧ p < (432 + 1) ^ 2 := ⟨186629, by norm_num, by norm_num, by norm_num⟩
private theorem exists_433 : ∃ p : ℕ, p.Prime ∧ 433 ^ 2 < p ∧ p < (433 + 1) ^ 2 := ⟨187507, by norm_num, by norm_num, by norm_num⟩
private theorem exists_434 : ∃ p : ℕ, p.Prime ∧ 434 ^ 2 < p ∧ p < (434 + 1) ^ 2 := ⟨188359, by norm_num, by norm_num, by norm_num⟩
private theorem exists_435 : ∃ p : ℕ, p.Prime ∧ 435 ^ 2 < p ∧ p < (435 + 1) ^ 2 := ⟨189229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_436 : ∃ p : ℕ, p.Prime ∧ 436 ^ 2 < p ∧ p < (436 + 1) ^ 2 := ⟨190097, by norm_num, by norm_num, by norm_num⟩
private theorem exists_437 : ∃ p : ℕ, p.Prime ∧ 437 ^ 2 < p ∧ p < (437 + 1) ^ 2 := ⟨190979, by norm_num, by norm_num, by norm_num⟩
private theorem exists_438 : ∃ p : ℕ, p.Prime ∧ 438 ^ 2 < p ∧ p < (438 + 1) ^ 2 := ⟨191861, by norm_num, by norm_num, by norm_num⟩
private theorem exists_439 : ∃ p : ℕ, p.Prime ∧ 439 ^ 2 < p ∧ p < (439 + 1) ^ 2 := ⟨192737, by norm_num, by norm_num, by norm_num⟩
private theorem exists_440 : ∃ p : ℕ, p.Prime ∧ 440 ^ 2 < p ∧ p < (440 + 1) ^ 2 := ⟨193601, by norm_num, by norm_num, by norm_num⟩
private theorem exists_441 : ∃ p : ℕ, p.Prime ∧ 441 ^ 2 < p ∧ p < (441 + 1) ^ 2 := ⟨194483, by norm_num, by norm_num, by norm_num⟩
private theorem exists_442 : ∃ p : ℕ, p.Prime ∧ 442 ^ 2 < p ∧ p < (442 + 1) ^ 2 := ⟨195389, by norm_num, by norm_num, by norm_num⟩
private theorem exists_443 : ∃ p : ℕ, p.Prime ∧ 443 ^ 2 < p ∧ p < (443 + 1) ^ 2 := ⟨196271, by norm_num, by norm_num, by norm_num⟩
private theorem exists_444 : ∃ p : ℕ, p.Prime ∧ 444 ^ 2 < p ∧ p < (444 + 1) ^ 2 := ⟨197137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_445 : ∃ p : ℕ, p.Prime ∧ 445 ^ 2 < p ∧ p < (445 + 1) ^ 2 := ⟨198031, by norm_num, by norm_num, by norm_num⟩
private theorem exists_446 : ∃ p : ℕ, p.Prime ∧ 446 ^ 2 < p ∧ p < (446 + 1) ^ 2 := ⟨198929, by norm_num, by norm_num, by norm_num⟩
private theorem exists_447 : ∃ p : ℕ, p.Prime ∧ 447 ^ 2 < p ∧ p < (447 + 1) ^ 2 := ⟨199811, by norm_num, by norm_num, by norm_num⟩
private theorem exists_448 : ∃ p : ℕ, p.Prime ∧ 448 ^ 2 < p ∧ p < (448 + 1) ^ 2 := ⟨200713, by norm_num, by norm_num, by norm_num⟩
private theorem exists_449 : ∃ p : ℕ, p.Prime ∧ 449 ^ 2 < p ∧ p < (449 + 1) ^ 2 := ⟨201611, by norm_num, by norm_num, by norm_num⟩
private theorem exists_450 : ∃ p : ℕ, p.Prime ∧ 450 ^ 2 < p ∧ p < (450 + 1) ^ 2 := ⟨202519, by norm_num, by norm_num, by norm_num⟩
private theorem exists_451 : ∃ p : ℕ, p.Prime ∧ 451 ^ 2 < p ∧ p < (451 + 1) ^ 2 := ⟨203417, by norm_num, by norm_num, by norm_num⟩
private theorem exists_452 : ∃ p : ℕ, p.Prime ∧ 452 ^ 2 < p ∧ p < (452 + 1) ^ 2 := ⟨204311, by norm_num, by norm_num, by norm_num⟩
private theorem exists_453 : ∃ p : ℕ, p.Prime ∧ 453 ^ 2 < p ∧ p < (453 + 1) ^ 2 := ⟨205211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_454 : ∃ p : ℕ, p.Prime ∧ 454 ^ 2 < p ∧ p < (454 + 1) ^ 2 := ⟨206123, by norm_num, by norm_num, by norm_num⟩
private theorem exists_455 : ∃ p : ℕ, p.Prime ∧ 455 ^ 2 < p ∧ p < (455 + 1) ^ 2 := ⟨207029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_456 : ∃ p : ℕ, p.Prime ∧ 456 ^ 2 < p ∧ p < (456 + 1) ^ 2 := ⟨207941, by norm_num, by norm_num, by norm_num⟩
private theorem exists_457 : ∃ p : ℕ, p.Prime ∧ 457 ^ 2 < p ∧ p < (457 + 1) ^ 2 := ⟨208877, by norm_num, by norm_num, by norm_num⟩
private theorem exists_458 : ∃ p : ℕ, p.Prime ∧ 458 ^ 2 < p ∧ p < (458 + 1) ^ 2 := ⟨209767, by norm_num, by norm_num, by norm_num⟩
private theorem exists_459 : ∃ p : ℕ, p.Prime ∧ 459 ^ 2 < p ∧ p < (459 + 1) ^ 2 := ⟨210709, by norm_num, by norm_num, by norm_num⟩
private theorem exists_460 : ∃ p : ℕ, p.Prime ∧ 460 ^ 2 < p ∧ p < (460 + 1) ^ 2 := ⟨211619, by norm_num, by norm_num, by norm_num⟩
private theorem exists_461 : ∃ p : ℕ, p.Prime ∧ 461 ^ 2 < p ∧ p < (461 + 1) ^ 2 := ⟨212557, by norm_num, by norm_num, by norm_num⟩
private theorem exists_462 : ∃ p : ℕ, p.Prime ∧ 462 ^ 2 < p ∧ p < (462 + 1) ^ 2 := ⟨213449, by norm_num, by norm_num, by norm_num⟩
private theorem exists_463 : ∃ p : ℕ, p.Prime ∧ 463 ^ 2 < p ∧ p < (463 + 1) ^ 2 := ⟨214373, by norm_num, by norm_num, by norm_num⟩
private theorem exists_464 : ∃ p : ℕ, p.Prime ∧ 464 ^ 2 < p ∧ p < (464 + 1) ^ 2 := ⟨215297, by norm_num, by norm_num, by norm_num⟩
private theorem exists_465 : ∃ p : ℕ, p.Prime ∧ 465 ^ 2 < p ∧ p < (465 + 1) ^ 2 := ⟨216233, by norm_num, by norm_num, by norm_num⟩
private theorem exists_466 : ∃ p : ℕ, p.Prime ∧ 466 ^ 2 < p ∧ p < (466 + 1) ^ 2 := ⟨217157, by norm_num, by norm_num, by norm_num⟩
private theorem exists_467 : ∃ p : ℕ, p.Prime ∧ 467 ^ 2 < p ∧ p < (467 + 1) ^ 2 := ⟨218107, by norm_num, by norm_num, by norm_num⟩
private theorem exists_468 : ∃ p : ℕ, p.Prime ∧ 468 ^ 2 < p ∧ p < (468 + 1) ^ 2 := ⟨219031, by norm_num, by norm_num, by norm_num⟩
private theorem exists_469 : ∃ p : ℕ, p.Prime ∧ 469 ^ 2 < p ∧ p < (469 + 1) ^ 2 := ⟨219971, by norm_num, by norm_num, by norm_num⟩
private theorem exists_470 : ∃ p : ℕ, p.Prime ∧ 470 ^ 2 < p ∧ p < (470 + 1) ^ 2 := ⟨220901, by norm_num, by norm_num, by norm_num⟩
private theorem exists_471 : ∃ p : ℕ, p.Prime ∧ 471 ^ 2 < p ∧ p < (471 + 1) ^ 2 := ⟨221849, by norm_num, by norm_num, by norm_num⟩
private theorem exists_472 : ∃ p : ℕ, p.Prime ∧ 472 ^ 2 < p ∧ p < (472 + 1) ^ 2 := ⟨222787, by norm_num, by norm_num, by norm_num⟩
private theorem exists_473 : ∃ p : ℕ, p.Prime ∧ 473 ^ 2 < p ∧ p < (473 + 1) ^ 2 := ⟨223747, by norm_num, by norm_num, by norm_num⟩
private theorem exists_474 : ∃ p : ℕ, p.Prime ∧ 474 ^ 2 < p ∧ p < (474 + 1) ^ 2 := ⟨224677, by norm_num, by norm_num, by norm_num⟩
private theorem exists_475 : ∃ p : ℕ, p.Prime ∧ 475 ^ 2 < p ∧ p < (475 + 1) ^ 2 := ⟨225629, by norm_num, by norm_num, by norm_num⟩
private theorem exists_476 : ∃ p : ℕ, p.Prime ∧ 476 ^ 2 < p ∧ p < (476 + 1) ^ 2 := ⟨226601, by norm_num, by norm_num, by norm_num⟩
private theorem exists_477 : ∃ p : ℕ, p.Prime ∧ 477 ^ 2 < p ∧ p < (477 + 1) ^ 2 := ⟨227531, by norm_num, by norm_num, by norm_num⟩
private theorem exists_478 : ∃ p : ℕ, p.Prime ∧ 478 ^ 2 < p ∧ p < (478 + 1) ^ 2 := ⟨228509, by norm_num, by norm_num, by norm_num⟩
private theorem exists_479 : ∃ p : ℕ, p.Prime ∧ 479 ^ 2 < p ∧ p < (479 + 1) ^ 2 := ⟨229459, by norm_num, by norm_num, by norm_num⟩
private theorem exists_480 : ∃ p : ℕ, p.Prime ∧ 480 ^ 2 < p ∧ p < (480 + 1) ^ 2 := ⟨230431, by norm_num, by norm_num, by norm_num⟩
private theorem exists_481 : ∃ p : ℕ, p.Prime ∧ 481 ^ 2 < p ∧ p < (481 + 1) ^ 2 := ⟨231367, by norm_num, by norm_num, by norm_num⟩
private theorem exists_482 : ∃ p : ℕ, p.Prime ∧ 482 ^ 2 < p ∧ p < (482 + 1) ^ 2 := ⟨232333, by norm_num, by norm_num, by norm_num⟩
private theorem exists_483 : ∃ p : ℕ, p.Prime ∧ 483 ^ 2 < p ∧ p < (483 + 1) ^ 2 := ⟨233293, by norm_num, by norm_num, by norm_num⟩
private theorem exists_484 : ∃ p : ℕ, p.Prime ∧ 484 ^ 2 < p ∧ p < (484 + 1) ^ 2 := ⟨234259, by norm_num, by norm_num, by norm_num⟩
private theorem exists_485 : ∃ p : ℕ, p.Prime ∧ 485 ^ 2 < p ∧ p < (485 + 1) ^ 2 := ⟨235231, by norm_num, by norm_num, by norm_num⟩
private theorem exists_486 : ∃ p : ℕ, p.Prime ∧ 486 ^ 2 < p ∧ p < (486 + 1) ^ 2 := ⟨236207, by norm_num, by norm_num, by norm_num⟩
private theorem exists_487 : ∃ p : ℕ, p.Prime ∧ 487 ^ 2 < p ∧ p < (487 + 1) ^ 2 := ⟨237173, by norm_num, by norm_num, by norm_num⟩
private theorem exists_488 : ∃ p : ℕ, p.Prime ∧ 488 ^ 2 < p ∧ p < (488 + 1) ^ 2 := ⟨238151, by norm_num, by norm_num, by norm_num⟩
private theorem exists_489 : ∃ p : ℕ, p.Prime ∧ 489 ^ 2 < p ∧ p < (489 + 1) ^ 2 := ⟨239137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_490 : ∃ p : ℕ, p.Prime ∧ 490 ^ 2 < p ∧ p < (490 + 1) ^ 2 := ⟨240101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_491 : ∃ p : ℕ, p.Prime ∧ 491 ^ 2 < p ∧ p < (491 + 1) ^ 2 := ⟨241093, by norm_num, by norm_num, by norm_num⟩
private theorem exists_492 : ∃ p : ℕ, p.Prime ∧ 492 ^ 2 < p ∧ p < (492 + 1) ^ 2 := ⟨242069, by norm_num, by norm_num, by norm_num⟩
private theorem exists_493 : ∃ p : ℕ, p.Prime ∧ 493 ^ 2 < p ∧ p < (493 + 1) ^ 2 := ⟨243073, by norm_num, by norm_num, by norm_num⟩
private theorem exists_494 : ∃ p : ℕ, p.Prime ∧ 494 ^ 2 < p ∧ p < (494 + 1) ^ 2 := ⟨244043, by norm_num, by norm_num, by norm_num⟩
private theorem exists_495 : ∃ p : ℕ, p.Prime ∧ 495 ^ 2 < p ∧ p < (495 + 1) ^ 2 := ⟨245029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_496 : ∃ p : ℕ, p.Prime ∧ 496 ^ 2 < p ∧ p < (496 + 1) ^ 2 := ⟨246017, by norm_num, by norm_num, by norm_num⟩
private theorem exists_497 : ∃ p : ℕ, p.Prime ∧ 497 ^ 2 < p ∧ p < (497 + 1) ^ 2 := ⟨247031, by norm_num, by norm_num, by norm_num⟩
private theorem exists_498 : ∃ p : ℕ, p.Prime ∧ 498 ^ 2 < p ∧ p < (498 + 1) ^ 2 := ⟨248021, by norm_num, by norm_num, by norm_num⟩
private theorem exists_499 : ∃ p : ℕ, p.Prime ∧ 499 ^ 2 < p ∧ p < (499 + 1) ^ 2 := ⟨249017, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500 : ∃ p : ℕ, p.Prime ∧ 500 ^ 2 < p ∧ p < (500 + 1) ^ 2 := ⟨250007, by norm_num, by norm_num, by norm_num⟩
private theorem exists_501 : ∃ p : ℕ, p.Prime ∧ 501 ^ 2 < p ∧ p < (501 + 1) ^ 2 := ⟨251003, by norm_num, by norm_num, by norm_num⟩
private theorem exists_502 : ∃ p : ℕ, p.Prime ∧ 502 ^ 2 < p ∧ p < (502 + 1) ^ 2 := ⟨252013, by norm_num, by norm_num, by norm_num⟩
private theorem exists_503 : ∃ p : ℕ, p.Prime ∧ 503 ^ 2 < p ∧ p < (503 + 1) ^ 2 := ⟨253013, by norm_num, by norm_num, by norm_num⟩
private theorem exists_504 : ∃ p : ℕ, p.Prime ∧ 504 ^ 2 < p ∧ p < (504 + 1) ^ 2 := ⟨254021, by norm_num, by norm_num, by norm_num⟩
private theorem exists_505 : ∃ p : ℕ, p.Prime ∧ 505 ^ 2 < p ∧ p < (505 + 1) ^ 2 := ⟨255043, by norm_num, by norm_num, by norm_num⟩
private theorem exists_506 : ∃ p : ℕ, p.Prime ∧ 506 ^ 2 < p ∧ p < (506 + 1) ^ 2 := ⟨256049, by norm_num, by norm_num, by norm_num⟩
private theorem exists_507 : ∃ p : ℕ, p.Prime ∧ 507 ^ 2 < p ∧ p < (507 + 1) ^ 2 := ⟨257053, by norm_num, by norm_num, by norm_num⟩
private theorem exists_508 : ∃ p : ℕ, p.Prime ∧ 508 ^ 2 < p ∧ p < (508 + 1) ^ 2 := ⟨258067, by norm_num, by norm_num, by norm_num⟩
private theorem exists_509 : ∃ p : ℕ, p.Prime ∧ 509 ^ 2 < p ∧ p < (509 + 1) ^ 2 := ⟨259099, by norm_num, by norm_num, by norm_num⟩
private theorem exists_510 : ∃ p : ℕ, p.Prime ∧ 510 ^ 2 < p ∧ p < (510 + 1) ^ 2 := ⟨260111, by norm_num, by norm_num, by norm_num⟩
private theorem exists_511 : ∃ p : ℕ, p.Prime ∧ 511 ^ 2 < p ∧ p < (511 + 1) ^ 2 := ⟨261127, by norm_num, by norm_num, by norm_num⟩
private theorem exists_512 : ∃ p : ℕ, p.Prime ∧ 512 ^ 2 < p ∧ p < (512 + 1) ^ 2 := ⟨262147, by norm_num, by norm_num, by norm_num⟩
private theorem exists_513 : ∃ p : ℕ, p.Prime ∧ 513 ^ 2 < p ∧ p < (513 + 1) ^ 2 := ⟨263171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_514 : ∃ p : ℕ, p.Prime ∧ 514 ^ 2 < p ∧ p < (514 + 1) ^ 2 := ⟨264211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_515 : ∃ p : ℕ, p.Prime ∧ 515 ^ 2 < p ∧ p < (515 + 1) ^ 2 := ⟨265231, by norm_num, by norm_num, by norm_num⟩
private theorem exists_516 : ∃ p : ℕ, p.Prime ∧ 516 ^ 2 < p ∧ p < (516 + 1) ^ 2 := ⟨266261, by norm_num, by norm_num, by norm_num⟩
private theorem exists_517 : ∃ p : ℕ, p.Prime ∧ 517 ^ 2 < p ∧ p < (517 + 1) ^ 2 := ⟨267299, by norm_num, by norm_num, by norm_num⟩
private theorem exists_518 : ∃ p : ℕ, p.Prime ∧ 518 ^ 2 < p ∧ p < (518 + 1) ^ 2 := ⟨268343, by norm_num, by norm_num, by norm_num⟩
private theorem exists_519 : ∃ p : ℕ, p.Prime ∧ 519 ^ 2 < p ∧ p < (519 + 1) ^ 2 := ⟨269377, by norm_num, by norm_num, by norm_num⟩
private theorem exists_520 : ∃ p : ℕ, p.Prime ∧ 520 ^ 2 < p ∧ p < (520 + 1) ^ 2 := ⟨270407, by norm_num, by norm_num, by norm_num⟩

private theorem block_401_425 (N : ℕ) (hlo : 401 ≤ N) (hhi : N ≤ 425) :
    ∃ p : ℕ, p.Prime ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2 := by
  interval_cases N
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

private theorem block_426_450 (N : ℕ) (hlo : 426 ≤ N) (hhi : N ≤ 450) :
    ∃ p : ℕ, p.Prime ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2 := by
  interval_cases N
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

private theorem block_451_475 (N : ℕ) (hlo : 451 ≤ N) (hhi : N ≤ 475) :
    ∃ p : ℕ, p.Prime ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2 := by
  interval_cases N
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
  · exact exists_462
  · exact exists_463
  · exact exists_464
  · exact exists_465
  · exact exists_466
  · exact exists_467
  · exact exists_468
  · exact exists_469
  · exact exists_470
  · exact exists_471
  · exact exists_472
  · exact exists_473
  · exact exists_474
  · exact exists_475

private theorem block_476_500 (N : ℕ) (hlo : 476 ≤ N) (hhi : N ≤ 500) :
    ∃ p : ℕ, p.Prime ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2 := by
  interval_cases N
  · exact exists_476
  · exact exists_477
  · exact exists_478
  · exact exists_479
  · exact exists_480
  · exact exists_481
  · exact exists_482
  · exact exists_483
  · exact exists_484
  · exact exists_485
  · exact exists_486
  · exact exists_487
  · exact exists_488
  · exact exists_489
  · exact exists_490
  · exact exists_491
  · exact exists_492
  · exact exists_493
  · exact exists_494
  · exact exists_495
  · exact exists_496
  · exact exists_497
  · exact exists_498
  · exact exists_499
  · exact exists_500

private theorem block_501_520 (N : ℕ) (hlo : 501 ≤ N) (hhi : N ≤ 520) :
    ∃ p : ℕ, p.Prime ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2 := by
  interval_cases N
  · exact exists_501
  · exact exists_502
  · exact exists_503
  · exact exists_504
  · exact exists_505
  · exact exists_506
  · exact exists_507
  · exact exists_508
  · exact exists_509
  · exact exists_510
  · exact exists_511
  · exact exists_512
  · exact exists_513
  · exact exists_514
  · exact exists_515
  · exact exists_516
  · exact exists_517
  · exact exists_518
  · exact exists_519
  · exact exists_520

private theorem of_range (N : ℕ) (hlo : 401 ≤ N) (hN : N ≤ 520) :
    ∃ p : ℕ, p.Prime ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2 := by
  rcases Nat.lt_or_ge N 426 with h426 | h426
  · exact block_401_425 N hlo (Nat.lt_succ_iff.mp h426)
  have hlo := h426
  rcases Nat.lt_or_ge N 451 with h451 | h451
  · exact block_426_450 N hlo (Nat.lt_succ_iff.mp h451)
  have hlo := h451
  rcases Nat.lt_or_ge N 476 with h476 | h476
  · exact block_451_475 N hlo (Nat.lt_succ_iff.mp h476)
  have hlo := h476
  rcases Nat.lt_or_ge N 501 with h501 | h501
  · exact block_476_500 N hlo (Nat.lt_succ_iff.mp h501)
  have hlo := h501
  exact block_501_520 N hlo hN

def H1 : Prop := ∀ N : ℕ, 400 < N → N ≤ 520 → N < 10 ^ 12 → ∃ p : ℕ, p.Prime ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2

def H2 : Prop := ∀ N : ℕ, 520 < N → N < 10 ^ 12 → ∃ p : ℕ, p.Prime ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2

theorem H1_holds : H1 := by
  intro N hlo hhi h0
  have hl : 401 ≤ N := by omega
  exact of_range N hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a053001_R2_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 N hlo a0
  by_cases hle : N ≤ 520
  · exact h1 N hlo hle a0
  · exact h2 N (by omega) a0

end OMA.R_oeis_a053001_R2_H1_R1_H2_R1_H2_R1_H2_R1
