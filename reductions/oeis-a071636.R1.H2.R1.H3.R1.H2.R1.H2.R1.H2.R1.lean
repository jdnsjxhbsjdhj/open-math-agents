import OMAReductions.R_oeis_a071636_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a071636.R1.H2.R1.H3.R1.H2.R1.H2.R1 at k = 611 (cases in [462, 611]). -/

namespace OMA.R_oeis_a071636_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

private theorem exists_462 : ∃ a ≤ 462, (24 * a + 17).Prime ∧ (24 * (462 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_463 : ∃ a ≤ 463, (24 * a + 17).Prime ∧ (24 * (463 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_464 : ∃ a ≤ 464, (24 * a + 17).Prime ∧ (24 * (464 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_465 : ∃ a ≤ 465, (24 * a + 17).Prime ∧ (24 * (465 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_466 : ∃ a ≤ 466, (24 * a + 17).Prime ∧ (24 * (466 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_467 : ∃ a ≤ 467, (24 * a + 17).Prime ∧ (24 * (467 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_468 : ∃ a ≤ 468, (24 * a + 17).Prime ∧ (24 * (468 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_469 : ∃ a ≤ 469, (24 * a + 17).Prime ∧ (24 * (469 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_470 : ∃ a ≤ 470, (24 * a + 17).Prime ∧ (24 * (470 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_471 : ∃ a ≤ 471, (24 * a + 17).Prime ∧ (24 * (471 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_472 : ∃ a ≤ 472, (24 * a + 17).Prime ∧ (24 * (472 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_473 : ∃ a ≤ 473, (24 * a + 17).Prime ∧ (24 * (473 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_474 : ∃ a ≤ 474, (24 * a + 17).Prime ∧ (24 * (474 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_475 : ∃ a ≤ 475, (24 * a + 17).Prime ∧ (24 * (475 - a) + 5).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_476 : ∃ a ≤ 476, (24 * a + 17).Prime ∧ (24 * (476 - a) + 5).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_477 : ∃ a ≤ 477, (24 * a + 17).Prime ∧ (24 * (477 - a) + 5).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_478 : ∃ a ≤ 478, (24 * a + 17).Prime ∧ (24 * (478 - a) + 5).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_479 : ∃ a ≤ 479, (24 * a + 17).Prime ∧ (24 * (479 - a) + 5).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_480 : ∃ a ≤ 480, (24 * a + 17).Prime ∧ (24 * (480 - a) + 5).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_481 : ∃ a ≤ 481, (24 * a + 17).Prime ∧ (24 * (481 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_482 : ∃ a ≤ 482, (24 * a + 17).Prime ∧ (24 * (482 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_483 : ∃ a ≤ 483, (24 * a + 17).Prime ∧ (24 * (483 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_484 : ∃ a ≤ 484, (24 * a + 17).Prime ∧ (24 * (484 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_485 : ∃ a ≤ 485, (24 * a + 17).Prime ∧ (24 * (485 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_486 : ∃ a ≤ 486, (24 * a + 17).Prime ∧ (24 * (486 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_487 : ∃ a ≤ 487, (24 * a + 17).Prime ∧ (24 * (487 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_488 : ∃ a ≤ 488, (24 * a + 17).Prime ∧ (24 * (488 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_489 : ∃ a ≤ 489, (24 * a + 17).Prime ∧ (24 * (489 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_490 : ∃ a ≤ 490, (24 * a + 17).Prime ∧ (24 * (490 - a) + 5).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_491 : ∃ a ≤ 491, (24 * a + 17).Prime ∧ (24 * (491 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_492 : ∃ a ≤ 492, (24 * a + 17).Prime ∧ (24 * (492 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_493 : ∃ a ≤ 493, (24 * a + 17).Prime ∧ (24 * (493 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_494 : ∃ a ≤ 494, (24 * a + 17).Prime ∧ (24 * (494 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_495 : ∃ a ≤ 495, (24 * a + 17).Prime ∧ (24 * (495 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_496 : ∃ a ≤ 496, (24 * a + 17).Prime ∧ (24 * (496 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_497 : ∃ a ≤ 497, (24 * a + 17).Prime ∧ (24 * (497 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_498 : ∃ a ≤ 498, (24 * a + 17).Prime ∧ (24 * (498 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_499 : ∃ a ≤ 499, (24 * a + 17).Prime ∧ (24 * (499 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500 : ∃ a ≤ 500, (24 * a + 17).Prime ∧ (24 * (500 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_501 : ∃ a ≤ 501, (24 * a + 17).Prime ∧ (24 * (501 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_502 : ∃ a ≤ 502, (24 * a + 17).Prime ∧ (24 * (502 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_503 : ∃ a ≤ 503, (24 * a + 17).Prime ∧ (24 * (503 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_504 : ∃ a ≤ 504, (24 * a + 17).Prime ∧ (24 * (504 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_505 : ∃ a ≤ 505, (24 * a + 17).Prime ∧ (24 * (505 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_506 : ∃ a ≤ 506, (24 * a + 17).Prime ∧ (24 * (506 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_507 : ∃ a ≤ 507, (24 * a + 17).Prime ∧ (24 * (507 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_508 : ∃ a ≤ 508, (24 * a + 17).Prime ∧ (24 * (508 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_509 : ∃ a ≤ 509, (24 * a + 17).Prime ∧ (24 * (509 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_510 : ∃ a ≤ 510, (24 * a + 17).Prime ∧ (24 * (510 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_511 : ∃ a ≤ 511, (24 * a + 17).Prime ∧ (24 * (511 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_512 : ∃ a ≤ 512, (24 * a + 17).Prime ∧ (24 * (512 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_513 : ∃ a ≤ 513, (24 * a + 17).Prime ∧ (24 * (513 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_514 : ∃ a ≤ 514, (24 * a + 17).Prime ∧ (24 * (514 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_515 : ∃ a ≤ 515, (24 * a + 17).Prime ∧ (24 * (515 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_516 : ∃ a ≤ 516, (24 * a + 17).Prime ∧ (24 * (516 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_517 : ∃ a ≤ 517, (24 * a + 17).Prime ∧ (24 * (517 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_518 : ∃ a ≤ 518, (24 * a + 17).Prime ∧ (24 * (518 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_519 : ∃ a ≤ 519, (24 * a + 17).Prime ∧ (24 * (519 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_520 : ∃ a ≤ 520, (24 * a + 17).Prime ∧ (24 * (520 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_521 : ∃ a ≤ 521, (24 * a + 17).Prime ∧ (24 * (521 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_522 : ∃ a ≤ 522, (24 * a + 17).Prime ∧ (24 * (522 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_523 : ∃ a ≤ 523, (24 * a + 17).Prime ∧ (24 * (523 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_524 : ∃ a ≤ 524, (24 * a + 17).Prime ∧ (24 * (524 - a) + 5).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_525 : ∃ a ≤ 525, (24 * a + 17).Prime ∧ (24 * (525 - a) + 5).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_526 : ∃ a ≤ 526, (24 * a + 17).Prime ∧ (24 * (526 - a) + 5).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_527 : ∃ a ≤ 527, (24 * a + 17).Prime ∧ (24 * (527 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_528 : ∃ a ≤ 528, (24 * a + 17).Prime ∧ (24 * (528 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_529 : ∃ a ≤ 529, (24 * a + 17).Prime ∧ (24 * (529 - a) + 5).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_530 : ∃ a ≤ 530, (24 * a + 17).Prime ∧ (24 * (530 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_531 : ∃ a ≤ 531, (24 * a + 17).Prime ∧ (24 * (531 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_532 : ∃ a ≤ 532, (24 * a + 17).Prime ∧ (24 * (532 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_533 : ∃ a ≤ 533, (24 * a + 17).Prime ∧ (24 * (533 - a) + 5).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_534 : ∃ a ≤ 534, (24 * a + 17).Prime ∧ (24 * (534 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_535 : ∃ a ≤ 535, (24 * a + 17).Prime ∧ (24 * (535 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_536 : ∃ a ≤ 536, (24 * a + 17).Prime ∧ (24 * (536 - a) + 5).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_537 : ∃ a ≤ 537, (24 * a + 17).Prime ∧ (24 * (537 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_538 : ∃ a ≤ 538, (24 * a + 17).Prime ∧ (24 * (538 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_539 : ∃ a ≤ 539, (24 * a + 17).Prime ∧ (24 * (539 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_540 : ∃ a ≤ 540, (24 * a + 17).Prime ∧ (24 * (540 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_541 : ∃ a ≤ 541, (24 * a + 17).Prime ∧ (24 * (541 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_542 : ∃ a ≤ 542, (24 * a + 17).Prime ∧ (24 * (542 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_543 : ∃ a ≤ 543, (24 * a + 17).Prime ∧ (24 * (543 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_544 : ∃ a ≤ 544, (24 * a + 17).Prime ∧ (24 * (544 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_545 : ∃ a ≤ 545, (24 * a + 17).Prime ∧ (24 * (545 - a) + 5).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_546 : ∃ a ≤ 546, (24 * a + 17).Prime ∧ (24 * (546 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_547 : ∃ a ≤ 547, (24 * a + 17).Prime ∧ (24 * (547 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_548 : ∃ a ≤ 548, (24 * a + 17).Prime ∧ (24 * (548 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_549 : ∃ a ≤ 549, (24 * a + 17).Prime ∧ (24 * (549 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_550 : ∃ a ≤ 550, (24 * a + 17).Prime ∧ (24 * (550 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_551 : ∃ a ≤ 551, (24 * a + 17).Prime ∧ (24 * (551 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_552 : ∃ a ≤ 552, (24 * a + 17).Prime ∧ (24 * (552 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_553 : ∃ a ≤ 553, (24 * a + 17).Prime ∧ (24 * (553 - a) + 5).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_554 : ∃ a ≤ 554, (24 * a + 17).Prime ∧ (24 * (554 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_555 : ∃ a ≤ 555, (24 * a + 17).Prime ∧ (24 * (555 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_556 : ∃ a ≤ 556, (24 * a + 17).Prime ∧ (24 * (556 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_557 : ∃ a ≤ 557, (24 * a + 17).Prime ∧ (24 * (557 - a) + 5).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_558 : ∃ a ≤ 558, (24 * a + 17).Prime ∧ (24 * (558 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_559 : ∃ a ≤ 559, (24 * a + 17).Prime ∧ (24 * (559 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_560 : ∃ a ≤ 560, (24 * a + 17).Prime ∧ (24 * (560 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_561 : ∃ a ≤ 561, (24 * a + 17).Prime ∧ (24 * (561 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_562 : ∃ a ≤ 562, (24 * a + 17).Prime ∧ (24 * (562 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_563 : ∃ a ≤ 563, (24 * a + 17).Prime ∧ (24 * (563 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_564 : ∃ a ≤ 564, (24 * a + 17).Prime ∧ (24 * (564 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_565 : ∃ a ≤ 565, (24 * a + 17).Prime ∧ (24 * (565 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_566 : ∃ a ≤ 566, (24 * a + 17).Prime ∧ (24 * (566 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_567 : ∃ a ≤ 567, (24 * a + 17).Prime ∧ (24 * (567 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_568 : ∃ a ≤ 568, (24 * a + 17).Prime ∧ (24 * (568 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_569 : ∃ a ≤ 569, (24 * a + 17).Prime ∧ (24 * (569 - a) + 5).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_570 : ∃ a ≤ 570, (24 * a + 17).Prime ∧ (24 * (570 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_571 : ∃ a ≤ 571, (24 * a + 17).Prime ∧ (24 * (571 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_572 : ∃ a ≤ 572, (24 * a + 17).Prime ∧ (24 * (572 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_573 : ∃ a ≤ 573, (24 * a + 17).Prime ∧ (24 * (573 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_574 : ∃ a ≤ 574, (24 * a + 17).Prime ∧ (24 * (574 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_575 : ∃ a ≤ 575, (24 * a + 17).Prime ∧ (24 * (575 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_576 : ∃ a ≤ 576, (24 * a + 17).Prime ∧ (24 * (576 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_577 : ∃ a ≤ 577, (24 * a + 17).Prime ∧ (24 * (577 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_578 : ∃ a ≤ 578, (24 * a + 17).Prime ∧ (24 * (578 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_579 : ∃ a ≤ 579, (24 * a + 17).Prime ∧ (24 * (579 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_580 : ∃ a ≤ 580, (24 * a + 17).Prime ∧ (24 * (580 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_581 : ∃ a ≤ 581, (24 * a + 17).Prime ∧ (24 * (581 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_582 : ∃ a ≤ 582, (24 * a + 17).Prime ∧ (24 * (582 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_583 : ∃ a ≤ 583, (24 * a + 17).Prime ∧ (24 * (583 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_584 : ∃ a ≤ 584, (24 * a + 17).Prime ∧ (24 * (584 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_585 : ∃ a ≤ 585, (24 * a + 17).Prime ∧ (24 * (585 - a) + 5).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_586 : ∃ a ≤ 586, (24 * a + 17).Prime ∧ (24 * (586 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_587 : ∃ a ≤ 587, (24 * a + 17).Prime ∧ (24 * (587 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_588 : ∃ a ≤ 588, (24 * a + 17).Prime ∧ (24 * (588 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_589 : ∃ a ≤ 589, (24 * a + 17).Prime ∧ (24 * (589 - a) + 5).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_590 : ∃ a ≤ 590, (24 * a + 17).Prime ∧ (24 * (590 - a) + 5).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_591 : ∃ a ≤ 591, (24 * a + 17).Prime ∧ (24 * (591 - a) + 5).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_592 : ∃ a ≤ 592, (24 * a + 17).Prime ∧ (24 * (592 - a) + 5).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_593 : ∃ a ≤ 593, (24 * a + 17).Prime ∧ (24 * (593 - a) + 5).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_594 : ∃ a ≤ 594, (24 * a + 17).Prime ∧ (24 * (594 - a) + 5).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_595 : ∃ a ≤ 595, (24 * a + 17).Prime ∧ (24 * (595 - a) + 5).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_596 : ∃ a ≤ 596, (24 * a + 17).Prime ∧ (24 * (596 - a) + 5).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_597 : ∃ a ≤ 597, (24 * a + 17).Prime ∧ (24 * (597 - a) + 5).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_598 : ∃ a ≤ 598, (24 * a + 17).Prime ∧ (24 * (598 - a) + 5).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_599 : ∃ a ≤ 599, (24 * a + 17).Prime ∧ (24 * (599 - a) + 5).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_600 : ∃ a ≤ 600, (24 * a + 17).Prime ∧ (24 * (600 - a) + 5).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_601 : ∃ a ≤ 601, (24 * a + 17).Prime ∧ (24 * (601 - a) + 5).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_602 : ∃ a ≤ 602, (24 * a + 17).Prime ∧ (24 * (602 - a) + 5).Prime :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_603 : ∃ a ≤ 603, (24 * a + 17).Prime ∧ (24 * (603 - a) + 5).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_604 : ∃ a ≤ 604, (24 * a + 17).Prime ∧ (24 * (604 - a) + 5).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_605 : ∃ a ≤ 605, (24 * a + 17).Prime ∧ (24 * (605 - a) + 5).Prime :=
  ⟨26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_606 : ∃ a ≤ 606, (24 * a + 17).Prime ∧ (24 * (606 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_607 : ∃ a ≤ 607, (24 * a + 17).Prime ∧ (24 * (607 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_608 : ∃ a ≤ 608, (24 * a + 17).Prime ∧ (24 * (608 - a) + 5).Prime :=
  ⟨25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_609 : ∃ a ≤ 609, (24 * a + 17).Prime ∧ (24 * (609 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_610 : ∃ a ≤ 610, (24 * a + 17).Prime ∧ (24 * (610 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_611 : ∃ a ≤ 611, (24 * a + 17).Prime ∧ (24 * (611 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩

private theorem block_462_486 (k : ℕ) (hlo : 462 ≤ k) (hhi : k ≤ 486) :
    ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime := by
  interval_cases k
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
private theorem block_487_511 (k : ℕ) (hlo : 487 ≤ k) (hhi : k ≤ 511) :
    ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime := by
  interval_cases k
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
private theorem block_512_536 (k : ℕ) (hlo : 512 ≤ k) (hhi : k ≤ 536) :
    ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime := by
  interval_cases k
  · exact exists_512
  · exact exists_513
  · exact exists_514
  · exact exists_515
  · exact exists_516
  · exact exists_517
  · exact exists_518
  · exact exists_519
  · exact exists_520
  · exact exists_521
  · exact exists_522
  · exact exists_523
  · exact exists_524
  · exact exists_525
  · exact exists_526
  · exact exists_527
  · exact exists_528
  · exact exists_529
  · exact exists_530
  · exact exists_531
  · exact exists_532
  · exact exists_533
  · exact exists_534
  · exact exists_535
  · exact exists_536
private theorem block_537_561 (k : ℕ) (hlo : 537 ≤ k) (hhi : k ≤ 561) :
    ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime := by
  interval_cases k
  · exact exists_537
  · exact exists_538
  · exact exists_539
  · exact exists_540
  · exact exists_541
  · exact exists_542
  · exact exists_543
  · exact exists_544
  · exact exists_545
  · exact exists_546
  · exact exists_547
  · exact exists_548
  · exact exists_549
  · exact exists_550
  · exact exists_551
  · exact exists_552
  · exact exists_553
  · exact exists_554
  · exact exists_555
  · exact exists_556
  · exact exists_557
  · exact exists_558
  · exact exists_559
  · exact exists_560
  · exact exists_561
private theorem block_562_586 (k : ℕ) (hlo : 562 ≤ k) (hhi : k ≤ 586) :
    ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime := by
  interval_cases k
  · exact exists_562
  · exact exists_563
  · exact exists_564
  · exact exists_565
  · exact exists_566
  · exact exists_567
  · exact exists_568
  · exact exists_569
  · exact exists_570
  · exact exists_571
  · exact exists_572
  · exact exists_573
  · exact exists_574
  · exact exists_575
  · exact exists_576
  · exact exists_577
  · exact exists_578
  · exact exists_579
  · exact exists_580
  · exact exists_581
  · exact exists_582
  · exact exists_583
  · exact exists_584
  · exact exists_585
  · exact exists_586
private theorem block_587_611 (k : ℕ) (hlo : 587 ≤ k) (hhi : k ≤ 611) :
    ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime := by
  interval_cases k
  · exact exists_587
  · exact exists_588
  · exact exists_589
  · exact exists_590
  · exact exists_591
  · exact exists_592
  · exact exists_593
  · exact exists_594
  · exact exists_595
  · exact exists_596
  · exact exists_597
  · exact exists_598
  · exact exists_599
  · exact exists_600
  · exact exists_601
  · exact exists_602
  · exact exists_603
  · exact exists_604
  · exact exists_605
  · exact exists_606
  · exact exists_607
  · exact exists_608
  · exact exists_609
  · exact exists_610
  · exact exists_611

private theorem of_range (k : ℕ) (hlo : 462 ≤ k) (hN : k ≤ 611) :
    ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime := by
  rcases Nat.lt_or_ge k 487 with h487 | h487
  · exact block_462_486 k hlo (Nat.lt_succ_iff.mp h487)
  rcases Nat.lt_or_ge k 512 with h512 | h512
  · exact block_487_511 k h487 (Nat.lt_succ_iff.mp h512)
  rcases Nat.lt_or_ge k 537 with h537 | h537
  · exact block_512_536 k h512 (Nat.lt_succ_iff.mp h537)
  rcases Nat.lt_or_ge k 562 with h562 | h562
  · exact block_537_561 k h537 (Nat.lt_succ_iff.mp h562)
  rcases Nat.lt_or_ge k 587 with h587 | h587
  · exact block_562_586 k h562 (Nat.lt_succ_iff.mp h587)
  exact block_587_611 k h587 hN

def H1 : Prop := ∀ k : ℕ, 461 < k → k ≤ 611 → ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime

def H2 : Prop := ∀ k : ℕ, 611 < k → ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime

theorem H1_holds : H1 := by
  intro k hlo hhi
  have hl : 462 ≤ k := by omega
  exact of_range k hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a071636_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 611
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a071636_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
