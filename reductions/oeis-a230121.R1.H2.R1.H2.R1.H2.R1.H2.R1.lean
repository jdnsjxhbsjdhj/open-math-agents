import OMAReductions.R_oeis_a230121_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a230121.R1.H2.R1.H2.R1.H2.R1 at n = 480 (cases in [331, 480]). -/

namespace OMA.R_oeis_a230121_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_331 (hm : 331 % 10 = 7) (h2 : 331 % 11 ≠ 2) (h9 : 331 % 11 ≠ 9) (h10 : 331 % 11 ≠ 10) (h13 : 331 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 331))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 331 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_332 (hm : 332 % 10 = 7) (h2 : 332 % 11 ≠ 2) (h9 : 332 % 11 ≠ 9) (h10 : 332 % 11 ≠ 10) (h13 : 332 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 332))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 332 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_333 (hm : 333 % 10 = 7) (h2 : 333 % 11 ≠ 2) (h9 : 333 % 11 ≠ 9) (h10 : 333 % 11 ≠ 10) (h13 : 333 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 333))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 333 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_334 (hm : 334 % 10 = 7) (h2 : 334 % 11 ≠ 2) (h9 : 334 % 11 ≠ 9) (h10 : 334 % 11 ≠ 10) (h13 : 334 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 334))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 334 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_335 (hm : 335 % 10 = 7) (h2 : 335 % 11 ≠ 2) (h9 : 335 % 11 ≠ 9) (h10 : 335 % 11 ≠ 10) (h13 : 335 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 335))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 335 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_336 (hm : 336 % 10 = 7) (h2 : 336 % 11 ≠ 2) (h9 : 336 % 11 ≠ 9) (h10 : 336 % 11 ≠ 10) (h13 : 336 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 336))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 336 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_337 (hm : 337 % 10 = 7) (h2 : 337 % 11 ≠ 2) (h9 : 337 % 11 ≠ 9) (h10 : 337 % 11 ≠ 10) (h13 : 337 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 337))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 337 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨4, 24, 309, 310, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_338 (hm : 338 % 10 = 7) (h2 : 338 % 11 ≠ 2) (h9 : 338 % 11 ≠ 9) (h10 : 338 % 11 ≠ 10) (h13 : 338 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 338))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 338 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_339 (hm : 339 % 10 = 7) (h2 : 339 % 11 ≠ 2) (h9 : 339 % 11 ≠ 9) (h10 : 339 % 11 ≠ 10) (h13 : 339 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 339))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 339 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_340 (hm : 340 % 10 = 7) (h2 : 340 % 11 ≠ 2) (h9 : 340 % 11 ≠ 9) (h10 : 340 % 11 ≠ 10) (h13 : 340 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 340))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 340 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_341 (hm : 341 % 10 = 7) (h2 : 341 % 11 ≠ 2) (h9 : 341 % 11 ≠ 9) (h10 : 341 % 11 ≠ 10) (h13 : 341 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 341))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 341 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_342 (hm : 342 % 10 = 7) (h2 : 342 % 11 ≠ 2) (h9 : 342 % 11 ≠ 9) (h10 : 342 % 11 ≠ 10) (h13 : 342 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 342))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 342 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_343 (hm : 343 % 10 = 7) (h2 : 343 % 11 ≠ 2) (h9 : 343 % 11 ≠ 9) (h10 : 343 % 11 ≠ 10) (h13 : 343 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 343))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 343 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_344 (hm : 344 % 10 = 7) (h2 : 344 % 11 ≠ 2) (h9 : 344 % 11 ≠ 9) (h10 : 344 % 11 ≠ 10) (h13 : 344 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 344))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 344 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_345 (hm : 345 % 10 = 7) (h2 : 345 % 11 ≠ 2) (h9 : 345 % 11 ≠ 9) (h10 : 345 % 11 ≠ 10) (h13 : 345 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 345))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 345 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_346 (hm : 346 % 10 = 7) (h2 : 346 % 11 ≠ 2) (h9 : 346 % 11 ≠ 9) (h10 : 346 % 11 ≠ 10) (h13 : 346 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 346))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 346 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_347 (hm : 347 % 10 = 7) (h2 : 347 % 11 ≠ 2) (h9 : 347 % 11 ≠ 9) (h10 : 347 % 11 ≠ 10) (h13 : 347 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 347))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 347 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨3, 80, 264, 276, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_348 (hm : 348 % 10 = 7) (h2 : 348 % 11 ≠ 2) (h9 : 348 % 11 ≠ 9) (h10 : 348 % 11 ≠ 10) (h13 : 348 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 348))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 348 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_349 (hm : 349 % 10 = 7) (h2 : 349 % 11 ≠ 2) (h9 : 349 % 11 ≠ 9) (h10 : 349 % 11 ≠ 10) (h13 : 349 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 349))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 349 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_350 (hm : 350 % 10 = 7) (h2 : 350 % 11 ≠ 2) (h9 : 350 % 11 ≠ 9) (h10 : 350 % 11 ≠ 10) (h13 : 350 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 350))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 350 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_351 (hm : 351 % 10 = 7) (h2 : 351 % 11 ≠ 2) (h9 : 351 % 11 ≠ 9) (h10 : 351 % 11 ≠ 10) (h13 : 351 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 351))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 351 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_352 (hm : 352 % 10 = 7) (h2 : 352 % 11 ≠ 2) (h9 : 352 % 11 ≠ 9) (h10 : 352 % 11 ≠ 10) (h13 : 352 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 352))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 352 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_353 (hm : 353 % 10 = 7) (h2 : 353 % 11 ≠ 2) (h9 : 353 % 11 ≠ 9) (h10 : 353 % 11 ≠ 10) (h13 : 353 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 353))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 353 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_354 (hm : 354 % 10 = 7) (h2 : 354 % 11 ≠ 2) (h9 : 354 % 11 ≠ 9) (h10 : 354 % 11 ≠ 10) (h13 : 354 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 354))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 354 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_355 (hm : 355 % 10 = 7) (h2 : 355 % 11 ≠ 2) (h9 : 355 % 11 ≠ 9) (h10 : 355 % 11 ≠ 10) (h13 : 355 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 355))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 355 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_356 (hm : 356 % 10 = 7) (h2 : 356 % 11 ≠ 2) (h9 : 356 % 11 ≠ 9) (h10 : 356 % 11 ≠ 10) (h13 : 356 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 356))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 356 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_357 (hm : 357 % 10 = 7) (h2 : 357 % 11 ≠ 2) (h9 : 357 % 11 ≠ 9) (h10 : 357 % 11 ≠ 10) (h13 : 357 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 357))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 357 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd (show (2 ^ 2 + 5 * 2 + 7) ∣ 357 by norm_num) (hd 2 (by norm_num))
private theorem exists_358 (hm : 358 % 10 = 7) (h2 : 358 % 11 ≠ 2) (h9 : 358 % 11 ≠ 9) (h10 : 358 % 11 ≠ 10) (h13 : 358 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 358))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 358 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_359 (hm : 359 % 10 = 7) (h2 : 359 % 11 ≠ 2) (h9 : 359 % 11 ≠ 9) (h10 : 359 % 11 ≠ 10) (h13 : 359 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 359))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 359 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_360 (hm : 360 % 10 = 7) (h2 : 360 % 11 ≠ 2) (h9 : 360 % 11 ≠ 9) (h10 : 360 % 11 ≠ 10) (h13 : 360 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 360))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 360 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_361 (hm : 361 % 10 = 7) (h2 : 361 % 11 ≠ 2) (h9 : 361 % 11 ≠ 9) (h10 : 361 % 11 ≠ 10) (h13 : 361 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 361))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 361 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_362 (hm : 362 % 10 = 7) (h2 : 362 % 11 ≠ 2) (h9 : 362 % 11 ≠ 9) (h10 : 362 % 11 ≠ 10) (h13 : 362 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 362))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 362 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_363 (hm : 363 % 10 = 7) (h2 : 363 % 11 ≠ 2) (h9 : 363 % 11 ≠ 9) (h10 : 363 % 11 ≠ 10) (h13 : 363 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 363))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 363 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_364 (hm : 364 % 10 = 7) (h2 : 364 % 11 ≠ 2) (h9 : 364 % 11 ≠ 9) (h10 : 364 % 11 ≠ 10) (h13 : 364 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 364))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 364 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_365 (hm : 365 % 10 = 7) (h2 : 365 % 11 ≠ 2) (h9 : 365 % 11 ≠ 9) (h10 : 365 % 11 ≠ 10) (h13 : 365 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 365))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 365 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_366 (hm : 366 % 10 = 7) (h2 : 366 % 11 ≠ 2) (h9 : 366 % 11 ≠ 9) (h10 : 366 % 11 ≠ 10) (h13 : 366 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 366))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 366 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_367 (hm : 367 % 10 = 7) (h2 : 367 % 11 ≠ 2) (h9 : 367 % 11 ≠ 9) (h10 : 367 % 11 ≠ 10) (h13 : 367 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 367))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 367 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨5, 167, 195, 257, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_368 (hm : 368 % 10 = 7) (h2 : 368 % 11 ≠ 2) (h9 : 368 % 11 ≠ 9) (h10 : 368 % 11 ≠ 10) (h13 : 368 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 368))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 368 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_369 (hm : 369 % 10 = 7) (h2 : 369 % 11 ≠ 2) (h9 : 369 % 11 ≠ 9) (h10 : 369 % 11 ≠ 10) (h13 : 369 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 369))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 369 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_370 (hm : 370 % 10 = 7) (h2 : 370 % 11 ≠ 2) (h9 : 370 % 11 ≠ 9) (h10 : 370 % 11 ≠ 10) (h13 : 370 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 370))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 370 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_371 (hm : 371 % 10 = 7) (h2 : 371 % 11 ≠ 2) (h9 : 371 % 11 ≠ 9) (h10 : 371 % 11 ≠ 10) (h13 : 371 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 371))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 371 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_372 (hm : 372 % 10 = 7) (h2 : 372 % 11 ≠ 2) (h9 : 372 % 11 ≠ 9) (h10 : 372 % 11 ≠ 10) (h13 : 372 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 372))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 372 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_373 (hm : 373 % 10 = 7) (h2 : 373 % 11 ≠ 2) (h9 : 373 % 11 ≠ 9) (h10 : 373 % 11 ≠ 10) (h13 : 373 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 373))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 373 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_374 (hm : 374 % 10 = 7) (h2 : 374 % 11 ≠ 2) (h9 : 374 % 11 ≠ 9) (h10 : 374 % 11 ≠ 10) (h13 : 374 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 374))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 374 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_375 (hm : 375 % 10 = 7) (h2 : 375 % 11 ≠ 2) (h9 : 375 % 11 ≠ 9) (h10 : 375 % 11 ≠ 10) (h13 : 375 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 375))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 375 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_376 (hm : 376 % 10 = 7) (h2 : 376 % 11 ≠ 2) (h9 : 376 % 11 ≠ 9) (h10 : 376 % 11 ≠ 10) (h13 : 376 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 376))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 376 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_377 (hm : 377 % 10 = 7) (h2 : 377 % 11 ≠ 2) (h9 : 377 % 11 ≠ 9) (h10 : 377 % 11 ≠ 10) (h13 : 377 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 377))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 377 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd (show (1 ^ 2 + 5 * 1 + 7) ∣ 377 by norm_num) (hd 1 (by norm_num))
private theorem exists_378 (hm : 378 % 10 = 7) (h2 : 378 % 11 ≠ 2) (h9 : 378 % 11 ≠ 9) (h10 : 378 % 11 ≠ 10) (h13 : 378 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 378))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 378 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_379 (hm : 379 % 10 = 7) (h2 : 379 % 11 ≠ 2) (h9 : 379 % 11 ≠ 9) (h10 : 379 % 11 ≠ 10) (h13 : 379 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 379))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 379 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_380 (hm : 380 % 10 = 7) (h2 : 380 % 11 ≠ 2) (h9 : 380 % 11 ≠ 9) (h10 : 380 % 11 ≠ 10) (h13 : 380 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 380))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 380 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_381 (hm : 381 % 10 = 7) (h2 : 381 % 11 ≠ 2) (h9 : 381 % 11 ≠ 9) (h10 : 381 % 11 ≠ 10) (h13 : 381 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 381))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 381 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_382 (hm : 382 % 10 = 7) (h2 : 382 % 11 ≠ 2) (h9 : 382 % 11 ≠ 9) (h10 : 382 % 11 ≠ 10) (h13 : 382 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 382))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 382 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_383 (hm : 383 % 10 = 7) (h2 : 383 % 11 ≠ 2) (h9 : 383 % 11 ≠ 9) (h10 : 383 % 11 ≠ 10) (h13 : 383 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 383))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 383 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_384 (hm : 384 % 10 = 7) (h2 : 384 % 11 ≠ 2) (h9 : 384 % 11 ≠ 9) (h10 : 384 % 11 ≠ 10) (h13 : 384 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 384))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 384 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_385 (hm : 385 % 10 = 7) (h2 : 385 % 11 ≠ 2) (h9 : 385 % 11 ≠ 9) (h10 : 385 % 11 ≠ 10) (h13 : 385 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 385))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 385 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_386 (hm : 386 % 10 = 7) (h2 : 386 % 11 ≠ 2) (h9 : 386 % 11 ≠ 9) (h10 : 386 % 11 ≠ 10) (h13 : 386 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 386))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 386 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_387 (hm : 387 % 10 = 7) (h2 : 387 % 11 ≠ 2) (h9 : 387 % 11 ≠ 9) (h10 : 387 % 11 ≠ 10) (h13 : 387 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 387))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 387 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd (by decide) h2
private theorem exists_388 (hm : 388 % 10 = 7) (h2 : 388 % 11 ≠ 2) (h9 : 388 % 11 ≠ 9) (h10 : 388 % 11 ≠ 10) (h13 : 388 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 388))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 388 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_389 (hm : 389 % 10 = 7) (h2 : 389 % 11 ≠ 2) (h9 : 389 % 11 ≠ 9) (h10 : 389 % 11 ≠ 10) (h13 : 389 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 389))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 389 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_390 (hm : 390 % 10 = 7) (h2 : 390 % 11 ≠ 2) (h9 : 390 % 11 ≠ 9) (h10 : 390 % 11 ≠ 10) (h13 : 390 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 390))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 390 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_391 (hm : 391 % 10 = 7) (h2 : 391 % 11 ≠ 2) (h9 : 391 % 11 ≠ 9) (h10 : 391 % 11 ≠ 10) (h13 : 391 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 391))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 391 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_392 (hm : 392 % 10 = 7) (h2 : 392 % 11 ≠ 2) (h9 : 392 % 11 ≠ 9) (h10 : 392 % 11 ≠ 10) (h13 : 392 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 392))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 392 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_393 (hm : 393 % 10 = 7) (h2 : 393 % 11 ≠ 2) (h9 : 393 % 11 ≠ 9) (h10 : 393 % 11 ≠ 10) (h13 : 393 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 393))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 393 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_394 (hm : 394 % 10 = 7) (h2 : 394 % 11 ≠ 2) (h9 : 394 % 11 ≠ 9) (h10 : 394 % 11 ≠ 10) (h13 : 394 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 394))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 394 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_395 (hm : 395 % 10 = 7) (h2 : 395 % 11 ≠ 2) (h9 : 395 % 11 ≠ 9) (h10 : 395 % 11 ≠ 10) (h13 : 395 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 395))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 395 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_396 (hm : 396 % 10 = 7) (h2 : 396 % 11 ≠ 2) (h9 : 396 % 11 ≠ 9) (h10 : 396 % 11 ≠ 10) (h13 : 396 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 396))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 396 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_397 (hm : 397 % 10 = 7) (h2 : 397 % 11 ≠ 2) (h9 : 397 % 11 ≠ 9) (h10 : 397 % 11 ≠ 10) (h13 : 397 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 397))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 397 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨5, 95, 297, 312, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_398 (hm : 398 % 10 = 7) (h2 : 398 % 11 ≠ 2) (h9 : 398 % 11 ≠ 9) (h10 : 398 % 11 ≠ 10) (h13 : 398 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 398))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 398 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_399 (hm : 399 % 10 = 7) (h2 : 399 % 11 ≠ 2) (h9 : 399 % 11 ≠ 9) (h10 : 399 % 11 ≠ 10) (h13 : 399 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 399))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 399 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_400 (hm : 400 % 10 = 7) (h2 : 400 % 11 ≠ 2) (h9 : 400 % 11 ≠ 9) (h10 : 400 % 11 ≠ 10) (h13 : 400 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 400))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 400 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_401 (hm : 401 % 10 = 7) (h2 : 401 % 11 ≠ 2) (h9 : 401 % 11 ≠ 9) (h10 : 401 % 11 ≠ 10) (h13 : 401 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 401))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 401 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_402 (hm : 402 % 10 = 7) (h2 : 402 % 11 ≠ 2) (h9 : 402 % 11 ≠ 9) (h10 : 402 % 11 ≠ 10) (h13 : 402 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 402))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 402 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_403 (hm : 403 % 10 = 7) (h2 : 403 % 11 ≠ 2) (h9 : 403 % 11 ≠ 9) (h10 : 403 % 11 ≠ 10) (h13 : 403 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 403))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 403 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_404 (hm : 404 % 10 = 7) (h2 : 404 % 11 ≠ 2) (h9 : 404 % 11 ≠ 9) (h10 : 404 % 11 ≠ 10) (h13 : 404 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 404))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 404 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_405 (hm : 405 % 10 = 7) (h2 : 405 % 11 ≠ 2) (h9 : 405 % 11 ≠ 9) (h10 : 405 % 11 ≠ 10) (h13 : 405 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 405))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 405 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_406 (hm : 406 % 10 = 7) (h2 : 406 % 11 ≠ 2) (h9 : 406 % 11 ≠ 9) (h10 : 406 % 11 ≠ 10) (h13 : 406 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 406))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 406 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_407 (hm : 407 % 10 = 7) (h2 : 407 % 11 ≠ 2) (h9 : 407 % 11 ≠ 9) (h10 : 407 % 11 ≠ 10) (h13 : 407 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 407))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 407 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨8, 150, 249, 291, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_408 (hm : 408 % 10 = 7) (h2 : 408 % 11 ≠ 2) (h9 : 408 % 11 ≠ 9) (h10 : 408 % 11 ≠ 10) (h13 : 408 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 408))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 408 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_409 (hm : 409 % 10 = 7) (h2 : 409 % 11 ≠ 2) (h9 : 409 % 11 ≠ 9) (h10 : 409 % 11 ≠ 10) (h13 : 409 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 409))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 409 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_410 (hm : 410 % 10 = 7) (h2 : 410 % 11 ≠ 2) (h9 : 410 % 11 ≠ 9) (h10 : 410 % 11 ≠ 10) (h13 : 410 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 410))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 410 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_411 (hm : 411 % 10 = 7) (h2 : 411 % 11 ≠ 2) (h9 : 411 % 11 ≠ 9) (h10 : 411 % 11 ≠ 10) (h13 : 411 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 411))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 411 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_412 (hm : 412 % 10 = 7) (h2 : 412 % 11 ≠ 2) (h9 : 412 % 11 ≠ 9) (h10 : 412 % 11 ≠ 10) (h13 : 412 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 412))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 412 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_413 (hm : 413 % 10 = 7) (h2 : 413 % 11 ≠ 2) (h9 : 413 % 11 ≠ 9) (h10 : 413 % 11 ≠ 10) (h13 : 413 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 413))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 413 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_414 (hm : 414 % 10 = 7) (h2 : 414 % 11 ≠ 2) (h9 : 414 % 11 ≠ 9) (h10 : 414 % 11 ≠ 10) (h13 : 414 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 414))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 414 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_415 (hm : 415 % 10 = 7) (h2 : 415 % 11 ≠ 2) (h9 : 415 % 11 ≠ 9) (h10 : 415 % 11 ≠ 10) (h13 : 415 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 415))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 415 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_416 (hm : 416 % 10 = 7) (h2 : 416 % 11 ≠ 2) (h9 : 416 % 11 ≠ 9) (h10 : 416 % 11 ≠ 10) (h13 : 416 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 416))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 416 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_417 (hm : 417 % 10 = 7) (h2 : 417 % 11 ≠ 2) (h9 : 417 % 11 ≠ 9) (h10 : 417 % 11 ≠ 10) (h13 : 417 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 417))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 417 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd (by decide) h10
private theorem exists_418 (hm : 418 % 10 = 7) (h2 : 418 % 11 ≠ 2) (h9 : 418 % 11 ≠ 9) (h10 : 418 % 11 ≠ 10) (h13 : 418 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 418))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 418 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_419 (hm : 419 % 10 = 7) (h2 : 419 % 11 ≠ 2) (h9 : 419 % 11 ≠ 9) (h10 : 419 % 11 ≠ 10) (h13 : 419 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 419))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 419 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_420 (hm : 420 % 10 = 7) (h2 : 420 % 11 ≠ 2) (h9 : 420 % 11 ≠ 9) (h10 : 420 % 11 ≠ 10) (h13 : 420 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 420))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 420 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_421 (hm : 421 % 10 = 7) (h2 : 421 % 11 ≠ 2) (h9 : 421 % 11 ≠ 9) (h10 : 421 % 11 ≠ 10) (h13 : 421 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 421))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 421 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_422 (hm : 422 % 10 = 7) (h2 : 422 % 11 ≠ 2) (h9 : 422 % 11 ≠ 9) (h10 : 422 % 11 ≠ 10) (h13 : 422 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 422))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 422 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_423 (hm : 423 % 10 = 7) (h2 : 423 % 11 ≠ 2) (h9 : 423 % 11 ≠ 9) (h10 : 423 % 11 ≠ 10) (h13 : 423 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 423))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 423 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_424 (hm : 424 % 10 = 7) (h2 : 424 % 11 ≠ 2) (h9 : 424 % 11 ≠ 9) (h10 : 424 % 11 ≠ 10) (h13 : 424 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 424))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 424 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_425 (hm : 425 % 10 = 7) (h2 : 425 % 11 ≠ 2) (h9 : 425 % 11 ≠ 9) (h10 : 425 % 11 ≠ 10) (h13 : 425 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 425))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 425 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_426 (hm : 426 % 10 = 7) (h2 : 426 % 11 ≠ 2) (h9 : 426 % 11 ≠ 9) (h10 : 426 % 11 ≠ 10) (h13 : 426 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 426))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 426 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_427 (hm : 427 % 10 = 7) (h2 : 427 % 11 ≠ 2) (h9 : 427 % 11 ≠ 9) (h10 : 427 % 11 ≠ 10) (h13 : 427 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 427))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 427 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd (by decide) h9
private theorem exists_428 (hm : 428 % 10 = 7) (h2 : 428 % 11 ≠ 2) (h9 : 428 % 11 ≠ 9) (h10 : 428 % 11 ≠ 10) (h13 : 428 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 428))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 428 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_429 (hm : 429 % 10 = 7) (h2 : 429 % 11 ≠ 2) (h9 : 429 % 11 ≠ 9) (h10 : 429 % 11 ≠ 10) (h13 : 429 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 429))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 429 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_430 (hm : 430 % 10 = 7) (h2 : 430 % 11 ≠ 2) (h9 : 430 % 11 ≠ 9) (h10 : 430 % 11 ≠ 10) (h13 : 430 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 430))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 430 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_431 (hm : 431 % 10 = 7) (h2 : 431 % 11 ≠ 2) (h9 : 431 % 11 ≠ 9) (h10 : 431 % 11 ≠ 10) (h13 : 431 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 431))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 431 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_432 (hm : 432 % 10 = 7) (h2 : 432 % 11 ≠ 2) (h9 : 432 % 11 ≠ 9) (h10 : 432 % 11 ≠ 10) (h13 : 432 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 432))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 432 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_433 (hm : 433 % 10 = 7) (h2 : 433 % 11 ≠ 2) (h9 : 433 % 11 ≠ 9) (h10 : 433 % 11 ≠ 10) (h13 : 433 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 433))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 433 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_434 (hm : 434 % 10 = 7) (h2 : 434 % 11 ≠ 2) (h9 : 434 % 11 ≠ 9) (h10 : 434 % 11 ≠ 10) (h13 : 434 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 434))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 434 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_435 (hm : 435 % 10 = 7) (h2 : 435 % 11 ≠ 2) (h9 : 435 % 11 ≠ 9) (h10 : 435 % 11 ≠ 10) (h13 : 435 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 435))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 435 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_436 (hm : 436 % 10 = 7) (h2 : 436 % 11 ≠ 2) (h9 : 436 % 11 ≠ 9) (h10 : 436 % 11 ≠ 10) (h13 : 436 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 436))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 436 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_437 (hm : 437 % 10 = 7) (h2 : 437 % 11 ≠ 2) (h9 : 437 % 11 ≠ 9) (h10 : 437 % 11 ≠ 10) (h13 : 437 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 437))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 437 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨5, 114, 318, 338, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_438 (hm : 438 % 10 = 7) (h2 : 438 % 11 ≠ 2) (h9 : 438 % 11 ≠ 9) (h10 : 438 % 11 ≠ 10) (h13 : 438 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 438))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 438 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_439 (hm : 439 % 10 = 7) (h2 : 439 % 11 ≠ 2) (h9 : 439 % 11 ≠ 9) (h10 : 439 % 11 ≠ 10) (h13 : 439 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 439))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 439 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_440 (hm : 440 % 10 = 7) (h2 : 440 % 11 ≠ 2) (h9 : 440 % 11 ≠ 9) (h10 : 440 % 11 ≠ 10) (h13 : 440 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 440))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 440 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_441 (hm : 441 % 10 = 7) (h2 : 441 % 11 ≠ 2) (h9 : 441 % 11 ≠ 9) (h10 : 441 % 11 ≠ 10) (h13 : 441 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 441))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 441 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_442 (hm : 442 % 10 = 7) (h2 : 442 % 11 ≠ 2) (h9 : 442 % 11 ≠ 9) (h10 : 442 % 11 ≠ 10) (h13 : 442 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 442))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 442 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_443 (hm : 443 % 10 = 7) (h2 : 443 % 11 ≠ 2) (h9 : 443 % 11 ≠ 9) (h10 : 443 % 11 ≠ 10) (h13 : 443 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 443))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 443 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_444 (hm : 444 % 10 = 7) (h2 : 444 % 11 ≠ 2) (h9 : 444 % 11 ≠ 9) (h10 : 444 % 11 ≠ 10) (h13 : 444 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 444))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 444 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_445 (hm : 445 % 10 = 7) (h2 : 445 % 11 ≠ 2) (h9 : 445 % 11 ≠ 9) (h10 : 445 % 11 ≠ 10) (h13 : 445 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 445))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 445 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_446 (hm : 446 % 10 = 7) (h2 : 446 % 11 ≠ 2) (h9 : 446 % 11 ≠ 9) (h10 : 446 % 11 ≠ 10) (h13 : 446 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 446))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 446 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_447 (hm : 447 % 10 = 7) (h2 : 447 % 11 ≠ 2) (h9 : 447 % 11 ≠ 9) (h10 : 447 % 11 ≠ 10) (h13 : 447 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 447))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 447 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨4, 28, 415, 416, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_448 (hm : 448 % 10 = 7) (h2 : 448 % 11 ≠ 2) (h9 : 448 % 11 ≠ 9) (h10 : 448 % 11 ≠ 10) (h13 : 448 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 448))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 448 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_449 (hm : 449 % 10 = 7) (h2 : 449 % 11 ≠ 2) (h9 : 449 % 11 ≠ 9) (h10 : 449 % 11 ≠ 10) (h13 : 449 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 449))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 449 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_450 (hm : 450 % 10 = 7) (h2 : 450 % 11 ≠ 2) (h9 : 450 % 11 ≠ 9) (h10 : 450 % 11 ≠ 10) (h13 : 450 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 450))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 450 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_451 (hm : 451 % 10 = 7) (h2 : 451 % 11 ≠ 2) (h9 : 451 % 11 ≠ 9) (h10 : 451 % 11 ≠ 10) (h13 : 451 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 451))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 451 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_452 (hm : 452 % 10 = 7) (h2 : 452 % 11 ≠ 2) (h9 : 452 % 11 ≠ 9) (h10 : 452 % 11 ≠ 10) (h13 : 452 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 452))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 452 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_453 (hm : 453 % 10 = 7) (h2 : 453 % 11 ≠ 2) (h9 : 453 % 11 ≠ 9) (h10 : 453 % 11 ≠ 10) (h13 : 453 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 453))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 453 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_454 (hm : 454 % 10 = 7) (h2 : 454 % 11 ≠ 2) (h9 : 454 % 11 ≠ 9) (h10 : 454 % 11 ≠ 10) (h13 : 454 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 454))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 454 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_455 (hm : 455 % 10 = 7) (h2 : 455 % 11 ≠ 2) (h9 : 455 % 11 ≠ 9) (h10 : 455 % 11 ≠ 10) (h13 : 455 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 455))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 455 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_456 (hm : 456 % 10 = 7) (h2 : 456 % 11 ≠ 2) (h9 : 456 % 11 ≠ 9) (h10 : 456 % 11 ≠ 10) (h13 : 456 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 456))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 456 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_457 (hm : 457 % 10 = 7) (h2 : 457 % 11 ≠ 2) (h9 : 457 % 11 ≠ 9) (h10 : 457 % 11 ≠ 10) (h13 : 457 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 457))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 457 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd (by decide) h13
private theorem exists_458 (hm : 458 % 10 = 7) (h2 : 458 % 11 ≠ 2) (h9 : 458 % 11 ≠ 9) (h10 : 458 % 11 ≠ 10) (h13 : 458 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 458))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 458 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_459 (hm : 459 % 10 = 7) (h2 : 459 % 11 ≠ 2) (h9 : 459 % 11 ≠ 9) (h10 : 459 % 11 ≠ 10) (h13 : 459 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 459))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 459 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_460 (hm : 460 % 10 = 7) (h2 : 460 % 11 ≠ 2) (h9 : 460 % 11 ≠ 9) (h10 : 460 % 11 ≠ 10) (h13 : 460 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 460))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 460 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_461 (hm : 461 % 10 = 7) (h2 : 461 % 11 ≠ 2) (h9 : 461 % 11 ≠ 9) (h10 : 461 % 11 ≠ 10) (h13 : 461 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 461))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 461 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_462 (hm : 462 % 10 = 7) (h2 : 462 % 11 ≠ 2) (h9 : 462 % 11 ≠ 9) (h10 : 462 % 11 ≠ 10) (h13 : 462 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 462))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 462 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_463 (hm : 463 % 10 = 7) (h2 : 463 % 11 ≠ 2) (h9 : 463 % 11 ≠ 9) (h10 : 463 % 11 ≠ 10) (h13 : 463 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 463))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 463 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_464 (hm : 464 % 10 = 7) (h2 : 464 % 11 ≠ 2) (h9 : 464 % 11 ≠ 9) (h10 : 464 % 11 ≠ 10) (h13 : 464 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 464))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 464 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_465 (hm : 465 % 10 = 7) (h2 : 465 % 11 ≠ 2) (h9 : 465 % 11 ≠ 9) (h10 : 465 % 11 ≠ 10) (h13 : 465 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 465))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 465 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_466 (hm : 466 % 10 = 7) (h2 : 466 % 11 ≠ 2) (h9 : 466 % 11 ≠ 9) (h10 : 466 % 11 ≠ 10) (h13 : 466 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 466))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 466 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_467 (hm : 467 % 10 = 7) (h2 : 467 % 11 ≠ 2) (h9 : 467 % 11 ≠ 9) (h10 : 467 % 11 ≠ 10) (h13 : 467 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 467))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 467 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨10, 179, 278, 331, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_468 (hm : 468 % 10 = 7) (h2 : 468 % 11 ≠ 2) (h9 : 468 % 11 ≠ 9) (h10 : 468 % 11 ≠ 10) (h13 : 468 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 468))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 468 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_469 (hm : 469 % 10 = 7) (h2 : 469 % 11 ≠ 2) (h9 : 469 % 11 ≠ 9) (h10 : 469 % 11 ≠ 10) (h13 : 469 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 469))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 469 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_470 (hm : 470 % 10 = 7) (h2 : 470 % 11 ≠ 2) (h9 : 470 % 11 ≠ 9) (h10 : 470 % 11 ≠ 10) (h13 : 470 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 470))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 470 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_471 (hm : 471 % 10 = 7) (h2 : 471 % 11 ≠ 2) (h9 : 471 % 11 ≠ 9) (h10 : 471 % 11 ≠ 10) (h13 : 471 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 471))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 471 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_472 (hm : 472 % 10 = 7) (h2 : 472 % 11 ≠ 2) (h9 : 472 % 11 ≠ 9) (h10 : 472 % 11 ≠ 10) (h13 : 472 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 472))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 472 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_473 (hm : 473 % 10 = 7) (h2 : 473 % 11 ≠ 2) (h9 : 473 % 11 ≠ 9) (h10 : 473 % 11 ≠ 10) (h13 : 473 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 473))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 473 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_474 (hm : 474 % 10 = 7) (h2 : 474 % 11 ≠ 2) (h9 : 474 % 11 ≠ 9) (h10 : 474 % 11 ≠ 10) (h13 : 474 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 474))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 474 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_475 (hm : 475 % 10 = 7) (h2 : 475 % 11 ≠ 2) (h9 : 475 % 11 ≠ 9) (h10 : 475 % 11 ≠ 10) (h13 : 475 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 475))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 475 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_476 (hm : 476 % 10 = 7) (h2 : 476 % 11 ≠ 2) (h9 : 476 % 11 ≠ 9) (h10 : 476 % 11 ≠ 10) (h13 : 476 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 476))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 476 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_477 (hm : 477 % 10 = 7) (h2 : 477 % 11 ≠ 2) (h9 : 477 % 11 ≠ 9) (h10 : 477 % 11 ≠ 10) (h13 : 477 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 477))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 477 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨2, 220, 255, 337, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_478 (hm : 478 % 10 = 7) (h2 : 478 % 11 ≠ 2) (h9 : 478 % 11 ≠ 9) (h10 : 478 % 11 ≠ 10) (h13 : 478 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 478))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 478 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_479 (hm : 479 % 10 = 7) (h2 : 479 % 11 ≠ 2) (h9 : 479 % 11 ≠ 9) (h10 : 479 % 11 ≠ 10) (h13 : 479 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 479))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 479 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_480 (hm : 480 % 10 = 7) (h2 : 480 % 11 ≠ 2) (h9 : 480 % 11 ≠ 9) (h10 : 480 % 11 ≠ 10) (h13 : 480 % 13 ≠ 2) (hd : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 480))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 480 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)

private theorem block_331_355 (n : ℕ) (hlo : 331 ≤ n) (hhi : n ≤ 355) (h0 : n % 10 = 7) (h1 : n % 11 ≠ 2) (h2 : n % 11 ≠ 9) (h3 : n % 11 ≠ 10) (h4 : n % 13 ≠ 2) (h5 : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  interval_cases n
  · exact exists_331 h0 h1 h2 h3 h4 h5
  · exact exists_332 h0 h1 h2 h3 h4 h5
  · exact exists_333 h0 h1 h2 h3 h4 h5
  · exact exists_334 h0 h1 h2 h3 h4 h5
  · exact exists_335 h0 h1 h2 h3 h4 h5
  · exact exists_336 h0 h1 h2 h3 h4 h5
  · exact exists_337 h0 h1 h2 h3 h4 h5
  · exact exists_338 h0 h1 h2 h3 h4 h5
  · exact exists_339 h0 h1 h2 h3 h4 h5
  · exact exists_340 h0 h1 h2 h3 h4 h5
  · exact exists_341 h0 h1 h2 h3 h4 h5
  · exact exists_342 h0 h1 h2 h3 h4 h5
  · exact exists_343 h0 h1 h2 h3 h4 h5
  · exact exists_344 h0 h1 h2 h3 h4 h5
  · exact exists_345 h0 h1 h2 h3 h4 h5
  · exact exists_346 h0 h1 h2 h3 h4 h5
  · exact exists_347 h0 h1 h2 h3 h4 h5
  · exact exists_348 h0 h1 h2 h3 h4 h5
  · exact exists_349 h0 h1 h2 h3 h4 h5
  · exact exists_350 h0 h1 h2 h3 h4 h5
  · exact exists_351 h0 h1 h2 h3 h4 h5
  · exact exists_352 h0 h1 h2 h3 h4 h5
  · exact exists_353 h0 h1 h2 h3 h4 h5
  · exact exists_354 h0 h1 h2 h3 h4 h5
  · exact exists_355 h0 h1 h2 h3 h4 h5
private theorem block_356_380 (n : ℕ) (hlo : 356 ≤ n) (hhi : n ≤ 380) (h0 : n % 10 = 7) (h1 : n % 11 ≠ 2) (h2 : n % 11 ≠ 9) (h3 : n % 11 ≠ 10) (h4 : n % 13 ≠ 2) (h5 : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  interval_cases n
  · exact exists_356 h0 h1 h2 h3 h4 h5
  · exact exists_357 h0 h1 h2 h3 h4 h5
  · exact exists_358 h0 h1 h2 h3 h4 h5
  · exact exists_359 h0 h1 h2 h3 h4 h5
  · exact exists_360 h0 h1 h2 h3 h4 h5
  · exact exists_361 h0 h1 h2 h3 h4 h5
  · exact exists_362 h0 h1 h2 h3 h4 h5
  · exact exists_363 h0 h1 h2 h3 h4 h5
  · exact exists_364 h0 h1 h2 h3 h4 h5
  · exact exists_365 h0 h1 h2 h3 h4 h5
  · exact exists_366 h0 h1 h2 h3 h4 h5
  · exact exists_367 h0 h1 h2 h3 h4 h5
  · exact exists_368 h0 h1 h2 h3 h4 h5
  · exact exists_369 h0 h1 h2 h3 h4 h5
  · exact exists_370 h0 h1 h2 h3 h4 h5
  · exact exists_371 h0 h1 h2 h3 h4 h5
  · exact exists_372 h0 h1 h2 h3 h4 h5
  · exact exists_373 h0 h1 h2 h3 h4 h5
  · exact exists_374 h0 h1 h2 h3 h4 h5
  · exact exists_375 h0 h1 h2 h3 h4 h5
  · exact exists_376 h0 h1 h2 h3 h4 h5
  · exact exists_377 h0 h1 h2 h3 h4 h5
  · exact exists_378 h0 h1 h2 h3 h4 h5
  · exact exists_379 h0 h1 h2 h3 h4 h5
  · exact exists_380 h0 h1 h2 h3 h4 h5
private theorem block_381_405 (n : ℕ) (hlo : 381 ≤ n) (hhi : n ≤ 405) (h0 : n % 10 = 7) (h1 : n % 11 ≠ 2) (h2 : n % 11 ≠ 9) (h3 : n % 11 ≠ 10) (h4 : n % 13 ≠ 2) (h5 : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  interval_cases n
  · exact exists_381 h0 h1 h2 h3 h4 h5
  · exact exists_382 h0 h1 h2 h3 h4 h5
  · exact exists_383 h0 h1 h2 h3 h4 h5
  · exact exists_384 h0 h1 h2 h3 h4 h5
  · exact exists_385 h0 h1 h2 h3 h4 h5
  · exact exists_386 h0 h1 h2 h3 h4 h5
  · exact exists_387 h0 h1 h2 h3 h4 h5
  · exact exists_388 h0 h1 h2 h3 h4 h5
  · exact exists_389 h0 h1 h2 h3 h4 h5
  · exact exists_390 h0 h1 h2 h3 h4 h5
  · exact exists_391 h0 h1 h2 h3 h4 h5
  · exact exists_392 h0 h1 h2 h3 h4 h5
  · exact exists_393 h0 h1 h2 h3 h4 h5
  · exact exists_394 h0 h1 h2 h3 h4 h5
  · exact exists_395 h0 h1 h2 h3 h4 h5
  · exact exists_396 h0 h1 h2 h3 h4 h5
  · exact exists_397 h0 h1 h2 h3 h4 h5
  · exact exists_398 h0 h1 h2 h3 h4 h5
  · exact exists_399 h0 h1 h2 h3 h4 h5
  · exact exists_400 h0 h1 h2 h3 h4 h5
  · exact exists_401 h0 h1 h2 h3 h4 h5
  · exact exists_402 h0 h1 h2 h3 h4 h5
  · exact exists_403 h0 h1 h2 h3 h4 h5
  · exact exists_404 h0 h1 h2 h3 h4 h5
  · exact exists_405 h0 h1 h2 h3 h4 h5
private theorem block_406_430 (n : ℕ) (hlo : 406 ≤ n) (hhi : n ≤ 430) (h0 : n % 10 = 7) (h1 : n % 11 ≠ 2) (h2 : n % 11 ≠ 9) (h3 : n % 11 ≠ 10) (h4 : n % 13 ≠ 2) (h5 : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  interval_cases n
  · exact exists_406 h0 h1 h2 h3 h4 h5
  · exact exists_407 h0 h1 h2 h3 h4 h5
  · exact exists_408 h0 h1 h2 h3 h4 h5
  · exact exists_409 h0 h1 h2 h3 h4 h5
  · exact exists_410 h0 h1 h2 h3 h4 h5
  · exact exists_411 h0 h1 h2 h3 h4 h5
  · exact exists_412 h0 h1 h2 h3 h4 h5
  · exact exists_413 h0 h1 h2 h3 h4 h5
  · exact exists_414 h0 h1 h2 h3 h4 h5
  · exact exists_415 h0 h1 h2 h3 h4 h5
  · exact exists_416 h0 h1 h2 h3 h4 h5
  · exact exists_417 h0 h1 h2 h3 h4 h5
  · exact exists_418 h0 h1 h2 h3 h4 h5
  · exact exists_419 h0 h1 h2 h3 h4 h5
  · exact exists_420 h0 h1 h2 h3 h4 h5
  · exact exists_421 h0 h1 h2 h3 h4 h5
  · exact exists_422 h0 h1 h2 h3 h4 h5
  · exact exists_423 h0 h1 h2 h3 h4 h5
  · exact exists_424 h0 h1 h2 h3 h4 h5
  · exact exists_425 h0 h1 h2 h3 h4 h5
  · exact exists_426 h0 h1 h2 h3 h4 h5
  · exact exists_427 h0 h1 h2 h3 h4 h5
  · exact exists_428 h0 h1 h2 h3 h4 h5
  · exact exists_429 h0 h1 h2 h3 h4 h5
  · exact exists_430 h0 h1 h2 h3 h4 h5
private theorem block_431_455 (n : ℕ) (hlo : 431 ≤ n) (hhi : n ≤ 455) (h0 : n % 10 = 7) (h1 : n % 11 ≠ 2) (h2 : n % 11 ≠ 9) (h3 : n % 11 ≠ 10) (h4 : n % 13 ≠ 2) (h5 : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  interval_cases n
  · exact exists_431 h0 h1 h2 h3 h4 h5
  · exact exists_432 h0 h1 h2 h3 h4 h5
  · exact exists_433 h0 h1 h2 h3 h4 h5
  · exact exists_434 h0 h1 h2 h3 h4 h5
  · exact exists_435 h0 h1 h2 h3 h4 h5
  · exact exists_436 h0 h1 h2 h3 h4 h5
  · exact exists_437 h0 h1 h2 h3 h4 h5
  · exact exists_438 h0 h1 h2 h3 h4 h5
  · exact exists_439 h0 h1 h2 h3 h4 h5
  · exact exists_440 h0 h1 h2 h3 h4 h5
  · exact exists_441 h0 h1 h2 h3 h4 h5
  · exact exists_442 h0 h1 h2 h3 h4 h5
  · exact exists_443 h0 h1 h2 h3 h4 h5
  · exact exists_444 h0 h1 h2 h3 h4 h5
  · exact exists_445 h0 h1 h2 h3 h4 h5
  · exact exists_446 h0 h1 h2 h3 h4 h5
  · exact exists_447 h0 h1 h2 h3 h4 h5
  · exact exists_448 h0 h1 h2 h3 h4 h5
  · exact exists_449 h0 h1 h2 h3 h4 h5
  · exact exists_450 h0 h1 h2 h3 h4 h5
  · exact exists_451 h0 h1 h2 h3 h4 h5
  · exact exists_452 h0 h1 h2 h3 h4 h5
  · exact exists_453 h0 h1 h2 h3 h4 h5
  · exact exists_454 h0 h1 h2 h3 h4 h5
  · exact exists_455 h0 h1 h2 h3 h4 h5
private theorem block_456_480 (n : ℕ) (hlo : 456 ≤ n) (hhi : n ≤ 480) (h0 : n % 10 = 7) (h1 : n % 11 ≠ 2) (h2 : n % 11 ≠ 9) (h3 : n % 11 ≠ 10) (h4 : n % 13 ≠ 2) (h5 : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  interval_cases n
  · exact exists_456 h0 h1 h2 h3 h4 h5
  · exact exists_457 h0 h1 h2 h3 h4 h5
  · exact exists_458 h0 h1 h2 h3 h4 h5
  · exact exists_459 h0 h1 h2 h3 h4 h5
  · exact exists_460 h0 h1 h2 h3 h4 h5
  · exact exists_461 h0 h1 h2 h3 h4 h5
  · exact exists_462 h0 h1 h2 h3 h4 h5
  · exact exists_463 h0 h1 h2 h3 h4 h5
  · exact exists_464 h0 h1 h2 h3 h4 h5
  · exact exists_465 h0 h1 h2 h3 h4 h5
  · exact exists_466 h0 h1 h2 h3 h4 h5
  · exact exists_467 h0 h1 h2 h3 h4 h5
  · exact exists_468 h0 h1 h2 h3 h4 h5
  · exact exists_469 h0 h1 h2 h3 h4 h5
  · exact exists_470 h0 h1 h2 h3 h4 h5
  · exact exists_471 h0 h1 h2 h3 h4 h5
  · exact exists_472 h0 h1 h2 h3 h4 h5
  · exact exists_473 h0 h1 h2 h3 h4 h5
  · exact exists_474 h0 h1 h2 h3 h4 h5
  · exact exists_475 h0 h1 h2 h3 h4 h5
  · exact exists_476 h0 h1 h2 h3 h4 h5
  · exact exists_477 h0 h1 h2 h3 h4 h5
  · exact exists_478 h0 h1 h2 h3 h4 h5
  · exact exists_479 h0 h1 h2 h3 h4 h5
  · exact exists_480 h0 h1 h2 h3 h4 h5

private theorem of_range (n : ℕ) (hlo : 331 ≤ n) (hN : n ≤ 480) (h0 : n % 10 = 7) (h1 : n % 11 ≠ 2) (h2 : n % 11 ≠ 9) (h3 : n % 11 ≠ 10) (h4 : n % 13 ≠ 2) (h5 : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n))) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  rcases Nat.lt_or_ge n 356 with h356 | h356
  · exact block_331_355 n hlo (Nat.lt_succ_iff.mp h356) h0 h1 h2 h3 h4 h5
  rcases Nat.lt_or_ge n 381 with h381 | h381
  · exact block_356_380 n h356 (Nat.lt_succ_iff.mp h381) h0 h1 h2 h3 h4 h5
  rcases Nat.lt_or_ge n 406 with h406 | h406
  · exact block_381_405 n h381 (Nat.lt_succ_iff.mp h406) h0 h1 h2 h3 h4 h5
  rcases Nat.lt_or_ge n 431 with h431 | h431
  · exact block_406_430 n h406 (Nat.lt_succ_iff.mp h431) h0 h1 h2 h3 h4 h5
  rcases Nat.lt_or_ge n 456 with h456 | h456
  · exact block_431_455 n h431 (Nat.lt_succ_iff.mp h456) h0 h1 h2 h3 h4 h5
  exact block_456_480 n h456 hN h0 h1 h2 h3 h4 h5

def H1 : Prop := ∀ n : ℕ, 330 < n → n ≤ 480 → n % 10 = 7 → n % 11 ≠ 2 → n % 11 ≠ 9 → n % 11 ≠ 10 → n % 13 ≠ 2 → (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n)) → ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2

def H2 : Prop := ∀ n : ℕ, 480 < n → n % 10 = 7 → n % 11 ≠ 2 → n % 11 ≠ 9 → n % 11 ≠ 10 → n % 13 ≠ 2 → (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n)) → ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1 h2 h3 h4 h5
  have hl : 331 ≤ n := by omega
  exact of_range n hl hhi h0 h1 h2 h3 h4 h5

theorem main : H1 → H2 → OMA.R_oeis_a230121_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1 a2 a3 a4 a5
  by_cases hle : n ≤ 480
  · exact h1 n hlo hle a0 a1 a2 a3 a4 a5
  · exact h2 n (by omega) a0 a1 a2 a3 a4 a5

end OMA.R_oeis_a230121_R1_H2_R1_H2_R1_H2_R1_H2_R1
