import OMAReductions.R_OeisA103151_conjecture_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of OeisA103151.conjecture.R1.H2.R2.H1.R1.H2.R1.H2.R1.H2.R1 at k = 1000600 (cases in [1000451, 1000600]). -/

namespace OMA.R_OeisA103151_conjecture_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1000451 : ∃ u v : ℕ, u + v + 1 = 1000451 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000450, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000452 : ∃ u v : ℕ, u + v + 1 = 1000452 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000451, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000453 : ∃ u v : ℕ, u + v + 1 = 1000453 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000451, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000454 : ∃ u v : ℕ, u + v + 1 = 1000454 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000451, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000455 : ∃ u v : ℕ, u + v + 1 = 1000455 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000451, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000456 : ∃ u v : ℕ, u + v + 1 = 1000456 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000451, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000457 : ∃ u v : ℕ, u + v + 1 = 1000457 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000456, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000458 : ∃ u v : ℕ, u + v + 1 = 1000458 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000456, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000459 : ∃ u v : ℕ, u + v + 1 = 1000459 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000456, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000460 : ∃ u v : ℕ, u + v + 1 = 1000460 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000456, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000461 : ∃ u v : ℕ, u + v + 1 = 1000461 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000460, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000462 : ∃ u v : ℕ, u + v + 1 = 1000462 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000460, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000463 : ∃ u v : ℕ, u + v + 1 = 1000463 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000460, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000464 : ∃ u v : ℕ, u + v + 1 = 1000464 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000460, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000465 : ∃ u v : ℕ, u + v + 1 = 1000465 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000460, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000466 : ∃ u v : ℕ, u + v + 1 = 1000466 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨9, 1000456, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000467 : ∃ u v : ℕ, u + v + 1 = 1000467 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000466, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000468 : ∃ u v : ℕ, u + v + 1 = 1000468 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000467, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000469 : ∃ u v : ℕ, u + v + 1 = 1000469 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000467, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000470 : ∃ u v : ℕ, u + v + 1 = 1000470 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000467, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000471 : ∃ u v : ℕ, u + v + 1 = 1000471 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000467, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000472 : ∃ u v : ℕ, u + v + 1 = 1000472 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000471, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000473 : ∃ u v : ℕ, u + v + 1 = 1000473 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000471, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000474 : ∃ u v : ℕ, u + v + 1 = 1000474 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000473, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000475 : ∃ u v : ℕ, u + v + 1 = 1000475 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000473, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000476 : ∃ u v : ℕ, u + v + 1 = 1000476 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000473, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000477 : ∃ u v : ℕ, u + v + 1 = 1000477 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000473, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000478 : ∃ u v : ℕ, u + v + 1 = 1000478 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000477, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000479 : ∃ u v : ℕ, u + v + 1 = 1000479 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000477, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000480 : ∃ u v : ℕ, u + v + 1 = 1000480 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000477, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000481 : ∃ u v : ℕ, u + v + 1 = 1000481 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000480, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000482 : ∃ u v : ℕ, u + v + 1 = 1000482 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000481, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000483 : ∃ u v : ℕ, u + v + 1 = 1000483 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000481, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000484 : ∃ u v : ℕ, u + v + 1 = 1000484 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000481, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000485 : ∃ u v : ℕ, u + v + 1 = 1000485 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000481, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000486 : ∃ u v : ℕ, u + v + 1 = 1000486 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000485, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000487 : ∃ u v : ℕ, u + v + 1 = 1000487 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000485, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000488 : ∃ u v : ℕ, u + v + 1 = 1000488 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000485, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000489 : ∃ u v : ℕ, u + v + 1 = 1000489 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000485, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000490 : ∃ u v : ℕ, u + v + 1 = 1000490 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000485, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000491 : ∃ u v : ℕ, u + v + 1 = 1000491 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨9, 1000481, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000492 : ∃ u v : ℕ, u + v + 1 = 1000492 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000485, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000493 : ∃ u v : ℕ, u + v + 1 = 1000493 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1000485, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000494 : ∃ u v : ℕ, u + v + 1 = 1000494 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000493, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000495 : ∃ u v : ℕ, u + v + 1 = 1000495 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000493, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000496 : ∃ u v : ℕ, u + v + 1 = 1000496 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000493, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000497 : ∃ u v : ℕ, u + v + 1 = 1000497 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000493, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000498 : ∃ u v : ℕ, u + v + 1 = 1000498 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000493, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000499 : ∃ u v : ℕ, u + v + 1 = 1000499 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨13, 1000485, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000500 : ∃ u v : ℕ, u + v + 1 = 1000500 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000493, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000501 : ∃ u v : ℕ, u + v + 1 = 1000501 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1000493, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000502 : ∃ u v : ℕ, u + v + 1 = 1000502 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨8, 1000493, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000503 : ∃ u v : ℕ, u + v + 1 = 1000503 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000502, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000504 : ∃ u v : ℕ, u + v + 1 = 1000504 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000502, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000505 : ∃ u v : ℕ, u + v + 1 = 1000505 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000502, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000506 : ∃ u v : ℕ, u + v + 1 = 1000506 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000502, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000507 : ∃ u v : ℕ, u + v + 1 = 1000507 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000506, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000508 : ∃ u v : ℕ, u + v + 1 = 1000508 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000506, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000509 : ∃ u v : ℕ, u + v + 1 = 1000509 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000506, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000510 : ∃ u v : ℕ, u + v + 1 = 1000510 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000506, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000511 : ∃ u v : ℕ, u + v + 1 = 1000511 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000506, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000512 : ∃ u v : ℕ, u + v + 1 = 1000512 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨9, 1000502, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000513 : ∃ u v : ℕ, u + v + 1 = 1000513 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000506, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000514 : ∃ u v : ℕ, u + v + 1 = 1000514 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1000506, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000515 : ∃ u v : ℕ, u + v + 1 = 1000515 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨8, 1000506, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000516 : ∃ u v : ℕ, u + v + 1 = 1000516 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000515, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000517 : ∃ u v : ℕ, u + v + 1 = 1000517 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000515, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000518 : ∃ u v : ℕ, u + v + 1 = 1000518 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000515, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000519 : ∃ u v : ℕ, u + v + 1 = 1000519 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000518, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000520 : ∃ u v : ℕ, u + v + 1 = 1000520 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000518, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000521 : ∃ u v : ℕ, u + v + 1 = 1000521 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000518, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000522 : ∃ u v : ℕ, u + v + 1 = 1000522 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000521, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000523 : ∃ u v : ℕ, u + v + 1 = 1000523 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000521, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000524 : ∃ u v : ℕ, u + v + 1 = 1000524 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000523, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000525 : ∃ u v : ℕ, u + v + 1 = 1000525 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000523, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000526 : ∃ u v : ℕ, u + v + 1 = 1000526 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000525, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000527 : ∃ u v : ℕ, u + v + 1 = 1000527 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000525, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000528 : ∃ u v : ℕ, u + v + 1 = 1000528 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000525, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000529 : ∃ u v : ℕ, u + v + 1 = 1000529 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000528, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000530 : ∃ u v : ℕ, u + v + 1 = 1000530 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000528, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000531 : ∃ u v : ℕ, u + v + 1 = 1000531 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000528, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000532 : ∃ u v : ℕ, u + v + 1 = 1000532 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000528, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000533 : ∃ u v : ℕ, u + v + 1 = 1000533 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000528, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000534 : ∃ u v : ℕ, u + v + 1 = 1000534 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨8, 1000525, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000535 : ∃ u v : ℕ, u + v + 1 = 1000535 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000528, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000536 : ∃ u v : ℕ, u + v + 1 = 1000536 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000535, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000537 : ∃ u v : ℕ, u + v + 1 = 1000537 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000535, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000538 : ∃ u v : ℕ, u + v + 1 = 1000538 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000535, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000539 : ∃ u v : ℕ, u + v + 1 = 1000539 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000535, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000540 : ∃ u v : ℕ, u + v + 1 = 1000540 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000535, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000541 : ∃ u v : ℕ, u + v + 1 = 1000541 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨17, 1000523, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000542 : ∃ u v : ℕ, u + v + 1 = 1000542 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000535, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000543 : ∃ u v : ℕ, u + v + 1 = 1000543 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1000535, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000544 : ∃ u v : ℕ, u + v + 1 = 1000544 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000543, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000545 : ∃ u v : ℕ, u + v + 1 = 1000545 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000543, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000546 : ∃ u v : ℕ, u + v + 1 = 1000546 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000543, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000547 : ∃ u v : ℕ, u + v + 1 = 1000547 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000543, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000548 : ∃ u v : ℕ, u + v + 1 = 1000548 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000543, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000549 : ∃ u v : ℕ, u + v + 1 = 1000549 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000548, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000550 : ∃ u v : ℕ, u + v + 1 = 1000550 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000548, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000551 : ∃ u v : ℕ, u + v + 1 = 1000551 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000548, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000552 : ∃ u v : ℕ, u + v + 1 = 1000552 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000551, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000553 : ∃ u v : ℕ, u + v + 1 = 1000553 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000551, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000554 : ∃ u v : ℕ, u + v + 1 = 1000554 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000551, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000555 : ∃ u v : ℕ, u + v + 1 = 1000555 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000551, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000556 : ∃ u v : ℕ, u + v + 1 = 1000556 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000551, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000557 : ∃ u v : ℕ, u + v + 1 = 1000557 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000556, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000558 : ∃ u v : ℕ, u + v + 1 = 1000558 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000556, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000559 : ∃ u v : ℕ, u + v + 1 = 1000559 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000556, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000560 : ∃ u v : ℕ, u + v + 1 = 1000560 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000556, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000561 : ∃ u v : ℕ, u + v + 1 = 1000561 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000556, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000562 : ∃ u v : ℕ, u + v + 1 = 1000562 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨13, 1000548, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000563 : ∃ u v : ℕ, u + v + 1 = 1000563 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000562, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000564 : ∃ u v : ℕ, u + v + 1 = 1000564 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000563, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000565 : ∃ u v : ℕ, u + v + 1 = 1000565 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000563, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000566 : ∃ u v : ℕ, u + v + 1 = 1000566 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000563, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000567 : ∃ u v : ℕ, u + v + 1 = 1000567 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000563, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000568 : ∃ u v : ℕ, u + v + 1 = 1000568 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000563, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000569 : ∃ u v : ℕ, u + v + 1 = 1000569 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000562, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000570 : ∃ u v : ℕ, u + v + 1 = 1000570 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000563, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000571 : ∃ u v : ℕ, u + v + 1 = 1000571 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1000563, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000572 : ∃ u v : ℕ, u + v + 1 = 1000572 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000571, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000573 : ∃ u v : ℕ, u + v + 1 = 1000573 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000571, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000574 : ∃ u v : ℕ, u + v + 1 = 1000574 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000571, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000575 : ∃ u v : ℕ, u + v + 1 = 1000575 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000571, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000576 : ∃ u v : ℕ, u + v + 1 = 1000576 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000571, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000577 : ∃ u v : ℕ, u + v + 1 = 1000577 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨13, 1000563, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000578 : ∃ u v : ℕ, u + v + 1 = 1000578 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000571, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000579 : ∃ u v : ℕ, u + v + 1 = 1000579 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1000571, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000580 : ∃ u v : ℕ, u + v + 1 = 1000580 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨8, 1000571, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000581 : ∃ u v : ℕ, u + v + 1 = 1000581 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨9, 1000571, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000582 : ∃ u v : ℕ, u + v + 1 = 1000582 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨18, 1000563, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000583 : ∃ u v : ℕ, u + v + 1 = 1000583 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨11, 1000571, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000584 : ∃ u v : ℕ, u + v + 1 = 1000584 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨21, 1000562, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000585 : ∃ u v : ℕ, u + v + 1 = 1000585 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨13, 1000571, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000586 : ∃ u v : ℕ, u + v + 1 = 1000586 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000585, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000587 : ∃ u v : ℕ, u + v + 1 = 1000587 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000585, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000588 : ∃ u v : ℕ, u + v + 1 = 1000588 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000585, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000589 : ∃ u v : ℕ, u + v + 1 = 1000589 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000585, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000590 : ∃ u v : ℕ, u + v + 1 = 1000590 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000585, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000591 : ∃ u v : ℕ, u + v + 1 = 1000591 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨27, 1000563, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000592 : ∃ u v : ℕ, u + v + 1 = 1000592 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000585, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000593 : ∃ u v : ℕ, u + v + 1 = 1000593 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000592, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000594 : ∃ u v : ℕ, u + v + 1 = 1000594 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000593, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000595 : ∃ u v : ℕ, u + v + 1 = 1000595 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000593, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000596 : ∃ u v : ℕ, u + v + 1 = 1000596 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000595, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000597 : ∃ u v : ℕ, u + v + 1 = 1000597 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000596, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000598 : ∃ u v : ℕ, u + v + 1 = 1000598 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000596, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000599 : ∃ u v : ℕ, u + v + 1 = 1000599 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000596, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000600 : ∃ u v : ℕ, u + v + 1 = 1000600 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000596, by norm_num, by norm_num, by norm_num⟩

private theorem block_1000451_1000475 (k : ℕ) (hlo : 1000451 ≤ k) (hhi : k ≤ 1000475) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  interval_cases k
  · exact exists_1000451
  · exact exists_1000452
  · exact exists_1000453
  · exact exists_1000454
  · exact exists_1000455
  · exact exists_1000456
  · exact exists_1000457
  · exact exists_1000458
  · exact exists_1000459
  · exact exists_1000460
  · exact exists_1000461
  · exact exists_1000462
  · exact exists_1000463
  · exact exists_1000464
  · exact exists_1000465
  · exact exists_1000466
  · exact exists_1000467
  · exact exists_1000468
  · exact exists_1000469
  · exact exists_1000470
  · exact exists_1000471
  · exact exists_1000472
  · exact exists_1000473
  · exact exists_1000474
  · exact exists_1000475
private theorem block_1000476_1000500 (k : ℕ) (hlo : 1000476 ≤ k) (hhi : k ≤ 1000500) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  interval_cases k
  · exact exists_1000476
  · exact exists_1000477
  · exact exists_1000478
  · exact exists_1000479
  · exact exists_1000480
  · exact exists_1000481
  · exact exists_1000482
  · exact exists_1000483
  · exact exists_1000484
  · exact exists_1000485
  · exact exists_1000486
  · exact exists_1000487
  · exact exists_1000488
  · exact exists_1000489
  · exact exists_1000490
  · exact exists_1000491
  · exact exists_1000492
  · exact exists_1000493
  · exact exists_1000494
  · exact exists_1000495
  · exact exists_1000496
  · exact exists_1000497
  · exact exists_1000498
  · exact exists_1000499
  · exact exists_1000500
private theorem block_1000501_1000525 (k : ℕ) (hlo : 1000501 ≤ k) (hhi : k ≤ 1000525) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  interval_cases k
  · exact exists_1000501
  · exact exists_1000502
  · exact exists_1000503
  · exact exists_1000504
  · exact exists_1000505
  · exact exists_1000506
  · exact exists_1000507
  · exact exists_1000508
  · exact exists_1000509
  · exact exists_1000510
  · exact exists_1000511
  · exact exists_1000512
  · exact exists_1000513
  · exact exists_1000514
  · exact exists_1000515
  · exact exists_1000516
  · exact exists_1000517
  · exact exists_1000518
  · exact exists_1000519
  · exact exists_1000520
  · exact exists_1000521
  · exact exists_1000522
  · exact exists_1000523
  · exact exists_1000524
  · exact exists_1000525
private theorem block_1000526_1000550 (k : ℕ) (hlo : 1000526 ≤ k) (hhi : k ≤ 1000550) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  interval_cases k
  · exact exists_1000526
  · exact exists_1000527
  · exact exists_1000528
  · exact exists_1000529
  · exact exists_1000530
  · exact exists_1000531
  · exact exists_1000532
  · exact exists_1000533
  · exact exists_1000534
  · exact exists_1000535
  · exact exists_1000536
  · exact exists_1000537
  · exact exists_1000538
  · exact exists_1000539
  · exact exists_1000540
  · exact exists_1000541
  · exact exists_1000542
  · exact exists_1000543
  · exact exists_1000544
  · exact exists_1000545
  · exact exists_1000546
  · exact exists_1000547
  · exact exists_1000548
  · exact exists_1000549
  · exact exists_1000550
private theorem block_1000551_1000575 (k : ℕ) (hlo : 1000551 ≤ k) (hhi : k ≤ 1000575) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  interval_cases k
  · exact exists_1000551
  · exact exists_1000552
  · exact exists_1000553
  · exact exists_1000554
  · exact exists_1000555
  · exact exists_1000556
  · exact exists_1000557
  · exact exists_1000558
  · exact exists_1000559
  · exact exists_1000560
  · exact exists_1000561
  · exact exists_1000562
  · exact exists_1000563
  · exact exists_1000564
  · exact exists_1000565
  · exact exists_1000566
  · exact exists_1000567
  · exact exists_1000568
  · exact exists_1000569
  · exact exists_1000570
  · exact exists_1000571
  · exact exists_1000572
  · exact exists_1000573
  · exact exists_1000574
  · exact exists_1000575
private theorem block_1000576_1000600 (k : ℕ) (hlo : 1000576 ≤ k) (hhi : k ≤ 1000600) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  interval_cases k
  · exact exists_1000576
  · exact exists_1000577
  · exact exists_1000578
  · exact exists_1000579
  · exact exists_1000580
  · exact exists_1000581
  · exact exists_1000582
  · exact exists_1000583
  · exact exists_1000584
  · exact exists_1000585
  · exact exists_1000586
  · exact exists_1000587
  · exact exists_1000588
  · exact exists_1000589
  · exact exists_1000590
  · exact exists_1000591
  · exact exists_1000592
  · exact exists_1000593
  · exact exists_1000594
  · exact exists_1000595
  · exact exists_1000596
  · exact exists_1000597
  · exact exists_1000598
  · exact exists_1000599
  · exact exists_1000600

private theorem of_range (k : ℕ) (hlo : 1000451 ≤ k) (hN : k ≤ 1000600) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  rcases Nat.lt_or_ge k 1000476 with h1000476 | h1000476
  · exact block_1000451_1000475 k hlo (Nat.lt_succ_iff.mp h1000476)
  rcases Nat.lt_or_ge k 1000501 with h1000501 | h1000501
  · exact block_1000476_1000500 k h1000476 (Nat.lt_succ_iff.mp h1000501)
  rcases Nat.lt_or_ge k 1000526 with h1000526 | h1000526
  · exact block_1000501_1000525 k h1000501 (Nat.lt_succ_iff.mp h1000526)
  rcases Nat.lt_or_ge k 1000551 with h1000551 | h1000551
  · exact block_1000526_1000550 k h1000526 (Nat.lt_succ_iff.mp h1000551)
  rcases Nat.lt_or_ge k 1000576 with h1000576 | h1000576
  · exact block_1000551_1000575 k h1000551 (Nat.lt_succ_iff.mp h1000576)
  exact block_1000576_1000600 k h1000576 hN

def H1 : Prop := ∀ k : ℕ, 1000450 < k → k ≤ 1000600 → ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime

def H2 : Prop := ∀ k : ℕ, 1000600 < k → ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime

theorem H1_holds : H1 := by
  intro k hlo hhi
  have hl : 1000451 ≤ k := by omega
  exact of_range k hl hhi

theorem main : H1 → H2 → OMA.R_OeisA103151_conjecture_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 1000600
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_OeisA103151_conjecture_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
