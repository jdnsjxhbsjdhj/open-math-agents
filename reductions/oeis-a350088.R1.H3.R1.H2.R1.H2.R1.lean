import OMAReductions.R_oeis_a350088_R1_H3_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a350088.R1.H3.R1.H2.R1 at n = 600 (cases in [451, 600]). -/

namespace OMA.R_oeis_a350088_R1_H3_R1_H2_R1_H2_R1

private theorem exists_451 (hc : 451 % 16 ≠ 0) (hs : ¬ IsSquare 451) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 451 % 2 ∧
      451 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨9, 4, 1, 0, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 0, 3, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_452 (hc : 452 % 16 ≠ 0) (hs : ¬ IsSquare 452) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 452 % 2 ∧
      452 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨4, 0, 0, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 2, 3, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_453 (hc : 453 % 16 ≠ 0) (hs : ¬ IsSquare 453) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 453 % 2 ∧
      453 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 2, 0, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 3, 2, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_454 (hc : 454 % 16 ≠ 0) (hs : ¬ IsSquare 454) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 454 % 2 ∧
      454 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨4, 0, 1, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 1, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_455 (hc : 455 % 16 ≠ 0) (hs : ¬ IsSquare 455) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 455 % 2 ∧
      455 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 2, 1, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 3, 3, 0, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_456 (hc : 456 % 16 ≠ 0) (hs : ¬ IsSquare 456) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 456 % 2 ∧
      456 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 2, 0, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3, 1, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_457 (hc : 457 % 16 ≠ 0) (hs : ¬ IsSquare 457) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 457 % 2 ∧
      457 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨5, 4, 0, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 2, 3, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_458 (hc : 458 % 16 ≠ 0) (hs : ¬ IsSquare 458) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 458 % 2 ∧
      458 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 2, 1, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4, 3, 1, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_459 (hc : 459 % 16 ≠ 0) (hs : ¬ IsSquare 459) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 459 % 2 ∧
      459 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨5, 4, 1, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4, 1, 0, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_460 (hc : 460 % 16 ≠ 0) (hs : ¬ IsSquare 460) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 460 % 2 ∧
      460 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨4, 3, 2, 3, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1, 3, 0, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_461 (hc : 461 % 16 ≠ 0) (hs : ¬ IsSquare 461) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 461 % 2 ∧
      461 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 2, 0, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4, 0, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_462 (hc : 462 % 16 ≠ 0) (hs : ¬ IsSquare 462) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 462 % 2 ∧
      462 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨5, 1, 0, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3, 2, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_463 (hc : 463 % 16 ≠ 0) (hs : ¬ IsSquare 463) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 463 % 2 ∧
      463 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 2, 1, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4, 1, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_464 (hc : 464 % 16 ≠ 0) (hs : ¬ IsSquare 464) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 464 % 2 ∧
      464 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd (by decide) hc
private theorem exists_465 (hc : 465 % 16 ≠ 0) (hs : ¬ IsSquare 465) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 465 % 2 ∧
      465 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 4, 2, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 2, 0, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_466 (hc : 466 % 16 ≠ 0) (hs : ¬ IsSquare 466) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 466 % 2 ∧
      466 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨12, 4, 1, 2, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 0, 3, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_467 (hc : 467 % 16 ≠ 0) (hs : ¬ IsSquare 467) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 467 % 2 ∧
      467 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨7, 4, 3, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2, 3, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_468 (hc : 468 % 16 ≠ 0) (hs : ¬ IsSquare 468) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 468 % 2 ∧
      468 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 4, 2, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 2, 0, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_469 (hc : 469 % 16 ≠ 0) (hs : ¬ IsSquare 469) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 469 % 2 ∧
      469 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 0, 2, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 2, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_470 (hc : 470 % 16 ≠ 0) (hs : ¬ IsSquare 470) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 470 % 2 ∧
      470 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 1, 2, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 4, 1, 0, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_471 (hc : 471 % 16 ≠ 0) (hs : ¬ IsSquare 471) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 471 % 2 ∧
      471 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨7, 4, 3, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4, 3, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_472 (hc : 472 % 16 ≠ 0) (hs : ¬ IsSquare 472) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 472 % 2 ∧
      472 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 0, 2, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 2, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_473 (hc : 473 % 16 ≠ 0) (hs : ¬ IsSquare 473) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 473 % 2 ∧
      473 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 1, 2, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 2, 0, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_474 (hc : 474 % 16 ≠ 0) (hs : ¬ IsSquare 474) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 474 % 2 ∧
      474 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨6, 0, 1, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 4, 1, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_475 (hc : 475 % 16 ≠ 0) (hs : ¬ IsSquare 475) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 475 % 2 ∧
      475 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨6, 1, 1, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2, 3, 0, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_476 (hc : 476 % 16 ≠ 0) (hs : ¬ IsSquare 476) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 476 % 2 ∧
      476 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨8, 3, 0, 3, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 3, 3, 2, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_477 (hc : 477 % 16 ≠ 0) (hs : ¬ IsSquare 477) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 477 % 2 ∧
      477 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 0, 2, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 2, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_478 (hc : 478 % 16 ≠ 0) (hs : ¬ IsSquare 478) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 478 % 2 ∧
      478 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 1, 2, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4, 3, 0, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_479 (hc : 479 % 16 ≠ 0) (hs : ¬ IsSquare 479) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 479 % 2 ∧
      479 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨5, 2, 1, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2, 3, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_480 (hc : 480 % 16 ≠ 0) (hs : ¬ IsSquare 480) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 480 % 2 ∧
      480 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd (by decide) hc
private theorem exists_481 (hc : 481 % 16 ≠ 0) (hs : ¬ IsSquare 481) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 481 % 2 ∧
      481 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨7, 4, 0, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4, 0, 0, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_482 (hc : 482 % 16 ≠ 0) (hs : ¬ IsSquare 482) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 482 % 2 ∧
      482 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨8, 4, 3, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4, 3, 1, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_483 (hc : 483 % 16 ≠ 0) (hs : ¬ IsSquare 483) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 483 % 2 ∧
      483 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 4, 3, 2, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 3, 2, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_484 (hc : 484 % 16 ≠ 0) (hs : ¬ IsSquare 484) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 484 % 2 ∧
      484 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd ⟨22, by norm_num⟩ hs
private theorem exists_485 (hc : 485 % 16 ≠ 0) (hs : ¬ IsSquare 485) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 485 % 2 ∧
      485 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 2, 2, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4, 0, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_486 (hc : 486 % 16 ≠ 0) (hs : ¬ IsSquare 486) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 486 % 2 ∧
      486 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 4, 3, 2, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 3, 2, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_487 (hc : 487 % 16 ≠ 0) (hs : ¬ IsSquare 487) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 487 % 2 ∧
      487 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 0, 3, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 3, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_488 (hc : 488 % 16 ≠ 0) (hs : ¬ IsSquare 488) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 488 % 2 ∧
      488 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 1, 3, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 3, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_489 (hc : 489 % 16 ≠ 0) (hs : ¬ IsSquare 489) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 489 % 2 ∧
      489 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨5, 4, 2, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4, 2, 0, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_490 (hc : 490 % 16 ≠ 0) (hs : ¬ IsSquare 490) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 490 % 2 ∧
      490 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 4, 3, 2, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 3, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_491 (hc : 491 % 16 ≠ 0) (hs : ¬ IsSquare 491) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 491 % 2 ∧
      491 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 1, 3, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_492 (hc : 492 % 16 ≠ 0) (hs : ¬ IsSquare 492) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 492 % 2 ∧
      492 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨15, 4, 0, 1, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 3, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_493 (hc : 493 % 16 ≠ 0) (hs : ¬ IsSquare 493) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 493 % 2 ∧
      493 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 4, 3, 2, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4, 2, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_494 (hc : 494 % 16 ≠ 0) (hs : ¬ IsSquare 494) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 494 % 2 ∧
      494 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 0, 3, 3, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 3, 2, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_495 (hc : 495 % 16 ≠ 0) (hs : ¬ IsSquare 495) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 495 % 2 ∧
      495 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 1, 3, 3, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 0, 3, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_496 (hc : 496 % 16 ≠ 0) (hs : ¬ IsSquare 496) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 496 % 2 ∧
      496 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd (by decide) hc
private theorem exists_497 (hc : 497 % 16 ≠ 0) (hs : ¬ IsSquare 497) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 497 % 2 ∧
      497 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 0, 3, 3, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 0, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_498 (hc : 498 % 16 ≠ 0) (hs : ¬ IsSquare 498) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 498 % 2 ∧
      498 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 1, 3, 3, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 3, 3, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_499 (hc : 499 % 16 ≠ 0) (hs : ¬ IsSquare 499) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 499 % 2 ∧
      499 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨9, 4, 3, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 3, 3, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500 (hc : 500 % 16 ≠ 0) (hs : ¬ IsSquare 500) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 500 % 2 ∧
      500 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨4, 2, 2, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 0, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_501 (hc : 501 % 16 ≠ 0) (hs : ¬ IsSquare 501) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 501 % 2 ∧
      501 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨7, 2, 0, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 0, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_502 (hc : 502 % 16 ≠ 0) (hs : ¬ IsSquare 502) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 502 % 2 ∧
      502 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 0, 3, 3, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 0, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_503 (hc : 503 % 16 ≠ 0) (hs : ¬ IsSquare 503) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 503 % 2 ∧
      503 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 2, 3, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 1, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_504 (hc : 504 % 16 ≠ 0) (hs : ¬ IsSquare 504) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 504 % 2 ∧
      504 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨6, 0, 2, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 1, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_505 (hc : 505 % 16 ≠ 0) (hs : ¬ IsSquare 505) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 505 % 2 ∧
      505 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨4, 4, 3, 2, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 0, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_506 (hc : 506 % 16 ≠ 0) (hs : ¬ IsSquare 506) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 506 % 2 ∧
      506 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 2, 3, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 1, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_507 (hc : 507 % 16 ≠ 0) (hs : ¬ IsSquare 507) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 507 % 2 ∧
      507 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨5, 4, 3, 2, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_508 (hc : 508 % 16 ≠ 0) (hs : ¬ IsSquare 508) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 508 % 2 ∧
      508 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨8, 3, 2, 3, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3, 3, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_509 (hc : 509 % 16 ≠ 0) (hs : ¬ IsSquare 509) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 509 % 2 ∧
      509 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨4, 0, 3, 3, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 0, 0, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_510 (hc : 510 % 16 ≠ 0) (hs : ¬ IsSquare 510) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 510 % 2 ∧
      510 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 2, 3, 3, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 0, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_511 (hc : 511 % 16 ≠ 0) (hs : ¬ IsSquare 511) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 511 % 2 ∧
      511 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 2, 3, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 0, 1, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_512 (hc : 512 % 16 ≠ 0) (hs : ¬ IsSquare 512) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 512 % 2 ∧
      512 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd (by decide) hc
private theorem exists_513 (hc : 513 % 16 ≠ 0) (hs : ¬ IsSquare 513) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 513 % 2 ∧
      513 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 0, 4, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 4, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_514 (hc : 514 % 16 ≠ 0) (hs : ¬ IsSquare 514) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 514 % 2 ∧
      514 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 1, 4, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 4, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_515 (hc : 515 % 16 ≠ 0) (hs : ¬ IsSquare 515) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 515 % 2 ∧
      515 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨9, 4, 1, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 4, 1, 0, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_516 (hc : 516 % 16 ≠ 0) (hs : ¬ IsSquare 516) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 516 % 2 ∧
      516 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 0, 4, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 4, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_517 (hc : 517 % 16 ≠ 0) (hs : ¬ IsSquare 517) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 517 % 2 ∧
      517 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 0, 4, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 4, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_518 (hc : 518 % 16 ≠ 0) (hs : ¬ IsSquare 518) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 518 % 2 ∧
      518 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 1, 4, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 4, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_519 (hc : 519 % 16 ≠ 0) (hs : ¬ IsSquare 519) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 519 % 2 ∧
      519 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨5, 1, 3, 3, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 1, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_520 (hc : 520 % 16 ≠ 0) (hs : ¬ IsSquare 520) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 520 % 2 ∧
      520 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 0, 4, 0, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 4, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_521 (hc : 521 % 16 ≠ 0) (hs : ¬ IsSquare 521) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 521 % 2 ∧
      521 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 1, 4, 0, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 4, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_522 (hc : 522 % 16 ≠ 0) (hs : ¬ IsSquare 522) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 522 % 2 ∧
      522 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 1, 4, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 1, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_523 (hc : 523 % 16 ≠ 0) (hs : ¬ IsSquare 523) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 523 % 2 ∧
      523 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 0, 4, 0, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1, 3, 3, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_524 (hc : 524 % 16 ≠ 0) (hs : ¬ IsSquare 524) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 524 % 2 ∧
      524 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 0, 4, 1, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 4, 0, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_525 (hc : 525 % 16 ≠ 0) (hs : ¬ IsSquare 525) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 525 % 2 ∧
      525 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 1, 4, 1, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 4, 0, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_526 (hc : 526 % 16 ≠ 0) (hs : ¬ IsSquare 526) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 526 % 2 ∧
      526 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 1, 4, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 4, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_527 (hc : 527 % 16 ≠ 0) (hs : ¬ IsSquare 527) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 527 % 2 ∧
      527 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 0, 4, 1, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 4, 0, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_528 (hc : 528 % 16 ≠ 0) (hs : ¬ IsSquare 528) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 528 % 2 ∧
      528 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd (by decide) hc
private theorem exists_529 (hc : 529 % 16 ≠ 0) (hs : ¬ IsSquare 529) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 529 % 2 ∧
      529 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd ⟨23, by norm_num⟩ hs
private theorem exists_530 (hc : 530 % 16 ≠ 0) (hs : ¬ IsSquare 530) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 530 % 2 ∧
      530 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨6, 1, 3, 3, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1, 0, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_531 (hc : 531 % 16 ≠ 0) (hs : ¬ IsSquare 531) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 531 % 2 ∧
      531 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 4, 3, 0, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 4, 1, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_532 (hc : 532 % 16 ≠ 0) (hs : ¬ IsSquare 532) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 532 % 2 ∧
      532 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 2, 4, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 4, 1, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_533 (hc : 533 % 16 ≠ 0) (hs : ¬ IsSquare 533) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 533 % 2 ∧
      533 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 2, 4, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 2, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_534 (hc : 534 % 16 ≠ 0) (hs : ¬ IsSquare 534) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 534 % 2 ∧
      534 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 4, 3, 0, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 2, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_535 (hc : 535 % 16 ≠ 0) (hs : ¬ IsSquare 535) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 535 % 2 ∧
      535 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 4, 3, 1, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 0, 3, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_536 (hc : 536 % 16 ≠ 0) (hs : ¬ IsSquare 536) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 536 % 2 ∧
      536 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 2, 4, 0, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 2, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_537 (hc : 537 % 16 ≠ 0) (hs : ¬ IsSquare 537) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 537 % 2 ∧
      537 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 2, 4, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 2, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_538 (hc : 538 % 16 ≠ 0) (hs : ¬ IsSquare 538) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 538 % 2 ∧
      538 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 4, 3, 1, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1, 4, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_539 (hc : 539 % 16 ≠ 0) (hs : ¬ IsSquare 539) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 539 % 2 ∧
      539 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 2, 4, 0, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 0, 4, 0, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_540 (hc : 540 % 16 ≠ 0) (hs : ¬ IsSquare 540) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 540 % 2 ∧
      540 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 2, 4, 1, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 4, 0, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_541 (hc : 541 % 16 ≠ 0) (hs : ¬ IsSquare 541) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 541 % 2 ∧
      541 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 2, 4, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 0, 2, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_542 (hc : 542 % 16 ≠ 0) (hs : ¬ IsSquare 542) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 542 % 2 ∧
      542 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨5, 1, 4, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 2, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_543 (hc : 543 % 16 ≠ 0) (hs : ¬ IsSquare 543) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 543 % 2 ∧
      543 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 2, 4, 1, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 4, 0, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_544 (hc : 544 % 16 ≠ 0) (hs : ¬ IsSquare 544) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 544 % 2 ∧
      544 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd (by decide) hc
private theorem exists_545 (hc : 545 % 16 ≠ 0) (hs : ¬ IsSquare 545) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 545 % 2 ∧
      545 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨5, 1, 4, 0, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4, 0, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_546 (hc : 546 % 16 ≠ 0) (hs : ¬ IsSquare 546) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 546 % 2 ∧
      546 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨4, 4, 3, 0, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 0, 3, 3, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_547 (hc : 547 % 16 ≠ 0) (hs : ¬ IsSquare 547) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 547 % 2 ∧
      547 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨15, 4, 1, 2, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 4, 1, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_548 (hc : 548 % 16 ≠ 0) (hs : ¬ IsSquare 548) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 548 % 2 ∧
      548 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 2, 4, 1, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 4, 0, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_549 (hc : 549 % 16 ≠ 0) (hs : ¬ IsSquare 549) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 549 % 2 ∧
      549 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨5, 1, 4, 1, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 2, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_550 (hc : 550 % 16 ≠ 0) (hs : ¬ IsSquare 550) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 550 % 2 ∧
      550 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 3, 2, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1, 0, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_551 (hc : 551 % 16 ≠ 0) (hs : ¬ IsSquare 551) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 551 % 2 ∧
      551 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨4, 2, 4, 0, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 0, 1, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_552 (hc : 552 % 16 ≠ 0) (hs : ¬ IsSquare 552) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 552 % 2 ∧
      552 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨6, 0, 4, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 2, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_553 (hc : 553 % 16 ≠ 0) (hs : ¬ IsSquare 553) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 553 % 2 ∧
      553 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 3, 2, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1, 4, 1, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_554 (hc : 554 % 16 ≠ 0) (hs : ¬ IsSquare 554) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 554 % 2 ∧
      554 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨10, 2, 1, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 2, 1, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_555 (hc : 555 % 16 ≠ 0) (hs : ¬ IsSquare 555) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 555 % 2 ∧
      555 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨4, 2, 4, 1, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2, 4, 0, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_556 (hc : 556 % 16 ≠ 0) (hs : ¬ IsSquare 556) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 556 % 2 ∧
      556 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨6, 1, 4, 0, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 4, 0, 2, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_557 (hc : 557 % 16 ≠ 0) (hs : ¬ IsSquare 557) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 557 % 2 ∧
      557 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨5, 2, 4, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 2, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_558 (hc : 558 % 16 ≠ 0) (hs : ¬ IsSquare 558) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 558 % 2 ∧
      558 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 3, 2, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1, 2, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_559 (hc : 559 % 16 ≠ 0) (hs : ¬ IsSquare 559) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 559 % 2 ∧
      559 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨5, 4, 3, 1, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2, 4, 1, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_560 (hc : 560 % 16 ≠ 0) (hs : ¬ IsSquare 560) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 560 % 2 ∧
      560 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd (by decide) hc
private theorem exists_561 (hc : 561 % 16 ≠ 0) (hs : ¬ IsSquare 561) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 561 % 2 ∧
      561 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨7, 0, 4, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 0, 4, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_562 (hc : 562 % 16 ≠ 0) (hs : ¬ IsSquare 562) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 562 % 2 ∧
      562 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨7, 1, 4, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1, 4, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_563 (hc : 563 % 16 ≠ 0) (hs : ¬ IsSquare 563) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 563 % 2 ∧
      563 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨9, 4, 3, 2, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 0, 4, 1, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_564 (hc : 564 % 16 ≠ 0) (hs : ¬ IsSquare 564) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 564 % 2 ∧
      564 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨5, 2, 4, 1, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2, 2, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_565 (hc : 565 % 16 ≠ 0) (hs : ¬ IsSquare 565) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 565 % 2 ∧
      565 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨4, 3, 2, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 0, 4, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_566 (hc : 566 % 16 ≠ 0) (hs : ¬ IsSquare 566) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 566 % 2 ∧
      566 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨6, 4, 3, 0, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1, 4, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_567 (hc : 567 % 16 ≠ 0) (hs : ¬ IsSquare 567) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 567 % 2 ∧
      567 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨9, 0, 3, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2, 1, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_568 (hc : 568 % 16 ≠ 0) (hs : ¬ IsSquare 568) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 568 % 2 ∧
      568 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 0, 0, 0, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 3, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_569 (hc : 569 % 16 ≠ 0) (hs : ¬ IsSquare 569) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 569 % 2 ∧
      569 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 1, 0, 0, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 2, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_570 (hc : 570 % 16 ≠ 0) (hs : ¬ IsSquare 570) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 570 % 2 ∧
      570 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 0, 1, 0, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1, 2, 0, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_571 (hc : 571 % 16 ≠ 0) (hs : ¬ IsSquare 571) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 571 % 2 ∧
      571 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 1, 1, 0, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 3, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_572 (hc : 572 % 16 ≠ 0) (hs : ¬ IsSquare 572) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 572 % 2 ∧
      572 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 0, 0, 1, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 0, 4, 0, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_573 (hc : 573 % 16 ≠ 0) (hs : ¬ IsSquare 573) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 573 % 2 ∧
      573 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 1, 0, 1, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2, 2, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_574 (hc : 574 % 16 ≠ 0) (hs : ¬ IsSquare 574) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 574 % 2 ∧
      574 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 0, 1, 1, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 4, 3, 2, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_575 (hc : 575 % 16 ≠ 0) (hs : ¬ IsSquare 575) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 575 % 2 ∧
      575 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 1, 1, 1, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 2, 4, 0, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_576 (hc : 576 % 16 ≠ 0) (hs : ¬ IsSquare 576) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 576 % 2 ∧
      576 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd (by decide) hc
private theorem exists_577 (hc : 577 % 16 ≠ 0) (hs : ¬ IsSquare 577) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 577 % 2 ∧
      577 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 0, 4, 2, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 4, 2, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_578 (hc : 578 % 16 ≠ 0) (hs : ¬ IsSquare 578) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 578 % 2 ∧
      578 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 1, 4, 2, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 4, 2, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_579 (hc : 579 % 16 ≠ 0) (hs : ¬ IsSquare 579) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 579 % 2 ∧
      579 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 1, 1, 0, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 3, 3, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_580 (hc : 580 % 16 ≠ 0) (hs : ¬ IsSquare 580) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 580 % 2 ∧
      580 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 0, 4, 2, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 4, 2, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_581 (hc : 581 % 16 ≠ 0) (hs : ¬ IsSquare 581) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 581 % 2 ∧
      581 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 4, 0, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 0, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_582 (hc : 582 % 16 ≠ 0) (hs : ¬ IsSquare 582) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 582 % 2 ∧
      582 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 0, 1, 1, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 0, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_583 (hc : 583 % 16 ≠ 0) (hs : ¬ IsSquare 583) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 583 % 2 ∧
      583 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 4, 1, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 1, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_584 (hc : 584 % 16 ≠ 0) (hs : ¬ IsSquare 584) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 584 % 2 ∧
      584 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 0, 4, 2, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 1, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_585 (hc : 585 % 16 ≠ 0) (hs : ¬ IsSquare 585) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 585 % 2 ∧
      585 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 1, 4, 2, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 0, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_586 (hc : 586 % 16 ≠ 0) (hs : ¬ IsSquare 586) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 586 % 2 ∧
      586 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 2, 1, 0, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 1, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_587 (hc : 587 % 16 ≠ 0) (hs : ¬ IsSquare 587) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 587 % 2 ∧
      587 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 0, 4, 2, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 1, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_588 (hc : 588 % 16 ≠ 0) (hs : ¬ IsSquare 588) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 588 % 2 ∧
      588 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 2, 0, 1, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 4, 2, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_589 (hc : 589 % 16 ≠ 0) (hs : ¬ IsSquare 589) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 589 % 2 ∧
      589 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 2, 1, 0, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 4, 2, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_590 (hc : 590 % 16 ≠ 0) (hs : ¬ IsSquare 590) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 590 % 2 ∧
      590 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 2, 1, 1, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 0, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_591 (hc : 591 % 16 ≠ 0) (hs : ¬ IsSquare 591) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 591 % 2 ∧
      591 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 2, 0, 1, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 4, 2, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_592 (hc : 592 % 16 ≠ 0) (hs : ¬ IsSquare 592) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 592 % 2 ∧
      592 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd (by decide) hc
private theorem exists_593 (hc : 593 % 16 ≠ 0) (hs : ¬ IsSquare 593) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 593 % 2 ∧
      593 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 2, 4, 2, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 4, 2, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_594 (hc : 594 % 16 ≠ 0) (hs : ¬ IsSquare 594) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 594 % 2 ∧
      594 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 3, 4, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 4, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_595 (hc : 595 % 16 ≠ 0) (hs : ¬ IsSquare 595) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 595 % 2 ∧
      595 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 4, 3, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 3, 0, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_596 (hc : 596 % 16 ≠ 0) (hs : ¬ IsSquare 596) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 596 % 2 ∧
      596 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 2, 4, 2, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 4, 2, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_597 (hc : 597 % 16 ≠ 0) (hs : ¬ IsSquare 597) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 597 % 2 ∧
      597 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 3, 4, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 4, 0, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_598 (hc : 598 % 16 ≠ 0) (hs : ¬ IsSquare 598) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 598 % 2 ∧
      598 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 3, 4, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 4, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_599 (hc : 599 % 16 ≠ 0) (hs : ¬ IsSquare 599) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 599 % 2 ∧
      599 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 0, 3, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 3, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_600 (hc : 600 % 16 ≠ 0) (hs : ¬ IsSquare 600) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 600 % 2 ∧
      600 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 0, 2, 0, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 0, 3, 1, by norm_num, by norm_num, by norm_num⟩

private theorem block_451_475 (n : ℕ) (hlo : 451 ≤ n) (hhi : n ≤ 475) (h0 : n % 16 ≠ 0) (h1 : ¬ IsSquare n) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = n % 2 ∧
      n = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  interval_cases n
  · exact exists_451 h0 h1
  · exact exists_452 h0 h1
  · exact exists_453 h0 h1
  · exact exists_454 h0 h1
  · exact exists_455 h0 h1
  · exact exists_456 h0 h1
  · exact exists_457 h0 h1
  · exact exists_458 h0 h1
  · exact exists_459 h0 h1
  · exact exists_460 h0 h1
  · exact exists_461 h0 h1
  · exact exists_462 h0 h1
  · exact exists_463 h0 h1
  · exact exists_464 h0 h1
  · exact exists_465 h0 h1
  · exact exists_466 h0 h1
  · exact exists_467 h0 h1
  · exact exists_468 h0 h1
  · exact exists_469 h0 h1
  · exact exists_470 h0 h1
  · exact exists_471 h0 h1
  · exact exists_472 h0 h1
  · exact exists_473 h0 h1
  · exact exists_474 h0 h1
  · exact exists_475 h0 h1
private theorem block_476_500 (n : ℕ) (hlo : 476 ≤ n) (hhi : n ≤ 500) (h0 : n % 16 ≠ 0) (h1 : ¬ IsSquare n) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = n % 2 ∧
      n = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  interval_cases n
  · exact exists_476 h0 h1
  · exact exists_477 h0 h1
  · exact exists_478 h0 h1
  · exact exists_479 h0 h1
  · exact exists_480 h0 h1
  · exact exists_481 h0 h1
  · exact exists_482 h0 h1
  · exact exists_483 h0 h1
  · exact exists_484 h0 h1
  · exact exists_485 h0 h1
  · exact exists_486 h0 h1
  · exact exists_487 h0 h1
  · exact exists_488 h0 h1
  · exact exists_489 h0 h1
  · exact exists_490 h0 h1
  · exact exists_491 h0 h1
  · exact exists_492 h0 h1
  · exact exists_493 h0 h1
  · exact exists_494 h0 h1
  · exact exists_495 h0 h1
  · exact exists_496 h0 h1
  · exact exists_497 h0 h1
  · exact exists_498 h0 h1
  · exact exists_499 h0 h1
  · exact exists_500 h0 h1
private theorem block_501_525 (n : ℕ) (hlo : 501 ≤ n) (hhi : n ≤ 525) (h0 : n % 16 ≠ 0) (h1 : ¬ IsSquare n) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = n % 2 ∧
      n = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  interval_cases n
  · exact exists_501 h0 h1
  · exact exists_502 h0 h1
  · exact exists_503 h0 h1
  · exact exists_504 h0 h1
  · exact exists_505 h0 h1
  · exact exists_506 h0 h1
  · exact exists_507 h0 h1
  · exact exists_508 h0 h1
  · exact exists_509 h0 h1
  · exact exists_510 h0 h1
  · exact exists_511 h0 h1
  · exact exists_512 h0 h1
  · exact exists_513 h0 h1
  · exact exists_514 h0 h1
  · exact exists_515 h0 h1
  · exact exists_516 h0 h1
  · exact exists_517 h0 h1
  · exact exists_518 h0 h1
  · exact exists_519 h0 h1
  · exact exists_520 h0 h1
  · exact exists_521 h0 h1
  · exact exists_522 h0 h1
  · exact exists_523 h0 h1
  · exact exists_524 h0 h1
  · exact exists_525 h0 h1
private theorem block_526_550 (n : ℕ) (hlo : 526 ≤ n) (hhi : n ≤ 550) (h0 : n % 16 ≠ 0) (h1 : ¬ IsSquare n) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = n % 2 ∧
      n = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  interval_cases n
  · exact exists_526 h0 h1
  · exact exists_527 h0 h1
  · exact exists_528 h0 h1
  · exact exists_529 h0 h1
  · exact exists_530 h0 h1
  · exact exists_531 h0 h1
  · exact exists_532 h0 h1
  · exact exists_533 h0 h1
  · exact exists_534 h0 h1
  · exact exists_535 h0 h1
  · exact exists_536 h0 h1
  · exact exists_537 h0 h1
  · exact exists_538 h0 h1
  · exact exists_539 h0 h1
  · exact exists_540 h0 h1
  · exact exists_541 h0 h1
  · exact exists_542 h0 h1
  · exact exists_543 h0 h1
  · exact exists_544 h0 h1
  · exact exists_545 h0 h1
  · exact exists_546 h0 h1
  · exact exists_547 h0 h1
  · exact exists_548 h0 h1
  · exact exists_549 h0 h1
  · exact exists_550 h0 h1
private theorem block_551_575 (n : ℕ) (hlo : 551 ≤ n) (hhi : n ≤ 575) (h0 : n % 16 ≠ 0) (h1 : ¬ IsSquare n) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = n % 2 ∧
      n = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  interval_cases n
  · exact exists_551 h0 h1
  · exact exists_552 h0 h1
  · exact exists_553 h0 h1
  · exact exists_554 h0 h1
  · exact exists_555 h0 h1
  · exact exists_556 h0 h1
  · exact exists_557 h0 h1
  · exact exists_558 h0 h1
  · exact exists_559 h0 h1
  · exact exists_560 h0 h1
  · exact exists_561 h0 h1
  · exact exists_562 h0 h1
  · exact exists_563 h0 h1
  · exact exists_564 h0 h1
  · exact exists_565 h0 h1
  · exact exists_566 h0 h1
  · exact exists_567 h0 h1
  · exact exists_568 h0 h1
  · exact exists_569 h0 h1
  · exact exists_570 h0 h1
  · exact exists_571 h0 h1
  · exact exists_572 h0 h1
  · exact exists_573 h0 h1
  · exact exists_574 h0 h1
  · exact exists_575 h0 h1
private theorem block_576_600 (n : ℕ) (hlo : 576 ≤ n) (hhi : n ≤ 600) (h0 : n % 16 ≠ 0) (h1 : ¬ IsSquare n) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = n % 2 ∧
      n = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  interval_cases n
  · exact exists_576 h0 h1
  · exact exists_577 h0 h1
  · exact exists_578 h0 h1
  · exact exists_579 h0 h1
  · exact exists_580 h0 h1
  · exact exists_581 h0 h1
  · exact exists_582 h0 h1
  · exact exists_583 h0 h1
  · exact exists_584 h0 h1
  · exact exists_585 h0 h1
  · exact exists_586 h0 h1
  · exact exists_587 h0 h1
  · exact exists_588 h0 h1
  · exact exists_589 h0 h1
  · exact exists_590 h0 h1
  · exact exists_591 h0 h1
  · exact exists_592 h0 h1
  · exact exists_593 h0 h1
  · exact exists_594 h0 h1
  · exact exists_595 h0 h1
  · exact exists_596 h0 h1
  · exact exists_597 h0 h1
  · exact exists_598 h0 h1
  · exact exists_599 h0 h1
  · exact exists_600 h0 h1

private theorem of_range (n : ℕ) (hlo : 451 ≤ n) (hN : n ≤ 600) (h0 : n % 16 ≠ 0) (h1 : ¬ IsSquare n) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = n % 2 ∧
      n = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  rcases Nat.lt_or_ge n 476 with h476 | h476
  · exact block_451_475 n hlo (Nat.lt_succ_iff.mp h476) h0 h1
  rcases Nat.lt_or_ge n 501 with h501 | h501
  · exact block_476_500 n h476 (Nat.lt_succ_iff.mp h501) h0 h1
  rcases Nat.lt_or_ge n 526 with h526 | h526
  · exact block_501_525 n h501 (Nat.lt_succ_iff.mp h526) h0 h1
  rcases Nat.lt_or_ge n 551 with h551 | h551
  · exact block_526_550 n h526 (Nat.lt_succ_iff.mp h551) h0 h1
  rcases Nat.lt_or_ge n 576 with h576 | h576
  · exact block_551_575 n h551 (Nat.lt_succ_iff.mp h576) h0 h1
  exact block_576_600 n h576 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 450 < n → n ≤ 600 → n % 16 ≠ 0 → ¬ IsSquare n → ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = n % 2 ∧
      n = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4

def H2 : Prop := ∀ n : ℕ, 600 < n → n % 16 ≠ 0 → ¬ IsSquare n → ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = n % 2 ∧
      n = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 451 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a350088_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 600
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a350088_R1_H3_R1_H2_R1_H2_R1
