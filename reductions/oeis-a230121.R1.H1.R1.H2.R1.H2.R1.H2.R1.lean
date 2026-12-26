import OMAReductions.R_oeis_a230121_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a230121.R1.H1.R1.H2.R1.H2.R1 at n = 460 (cases in [311, 460]). -/

namespace OMA.R_oeis_a230121_R1_H1_R1_H2_R1_H2_R1_H2_R1

private theorem exists_311 (hm : 311 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 311)) (h9 : 311 % 11 ≠ 9) (h10 : 311 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 311 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_312 (hm : 312 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 312)) (h9 : 312 % 11 ≠ 9) (h10 : 312 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 312 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_313 (hm : 313 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 313)) (h9 : 313 % 11 ≠ 9) (h10 : 313 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 313 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_314 (hm : 314 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 314)) (h9 : 314 % 11 ≠ 9) (h10 : 314 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 314 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_315 (hm : 315 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 315)) (h9 : 315 % 11 ≠ 9) (h10 : 315 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 315 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd (show 2 ^ 2 + 5 * 2 + 7 ∣ 315 from ⟨15, by norm_num⟩) (hd 2 (by norm_num))
private theorem exists_316 (hm : 316 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 316)) (h9 : 316 % 11 ≠ 9) (h10 : 316 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 316 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_317 (hm : 317 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 317)) (h9 : 317 % 11 ≠ 9) (h10 : 317 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 317 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_318 (hm : 318 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 318)) (h9 : 318 % 11 ≠ 9) (h10 : 318 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 318 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_319 (hm : 319 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 319)) (h9 : 319 % 11 ≠ 9) (h10 : 319 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 319 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_320 (hm : 320 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 320)) (h9 : 320 % 11 ≠ 9) (h10 : 320 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 320 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_321 (hm : 321 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 321)) (h9 : 321 % 11 ≠ 9) (h10 : 321 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 321 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_322 (hm : 322 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 322)) (h9 : 322 % 11 ≠ 9) (h10 : 322 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 322 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_323 (hm : 323 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 323)) (h9 : 323 % 11 ≠ 9) (h10 : 323 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 323 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_324 (hm : 324 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 324)) (h9 : 324 % 11 ≠ 9) (h10 : 324 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 324 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_325 (hm : 325 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 325)) (h9 : 325 % 11 ≠ 9) (h10 : 325 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 325 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd (show 1 ^ 2 + 5 * 1 + 7 ∣ 325 from ⟨25, by norm_num⟩) (hd 1 (by norm_num))
private theorem exists_326 (hm : 326 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 326)) (h9 : 326 % 11 ≠ 9) (h10 : 326 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 326 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_327 (hm : 327 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 327)) (h9 : 327 % 11 ≠ 9) (h10 : 327 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 327 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_328 (hm : 328 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 328)) (h9 : 328 % 11 ≠ 9) (h10 : 328 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 328 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_329 (hm : 329 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 329)) (h9 : 329 % 11 ≠ 9) (h10 : 329 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 329 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_330 (hm : 330 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 330)) (h9 : 330 % 11 ≠ 9) (h10 : 330 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 330 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_331 (hm : 331 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 331)) (h9 : 331 % 11 ≠ 9) (h10 : 331 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 331 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_332 (hm : 332 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 332)) (h9 : 332 % 11 ≠ 9) (h10 : 332 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 332 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_333 (hm : 333 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 333)) (h9 : 333 % 11 ≠ 9) (h10 : 333 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 333 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_334 (hm : 334 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 334)) (h9 : 334 % 11 ≠ 9) (h10 : 334 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 334 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_335 (hm : 335 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 335)) (h9 : 335 % 11 ≠ 9) (h10 : 335 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 335 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨9, 56, 270, 276, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_336 (hm : 336 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 336)) (h9 : 336 % 11 ≠ 9) (h10 : 336 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 336 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_337 (hm : 337 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 337)) (h9 : 337 % 11 ≠ 9) (h10 : 337 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 337 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_338 (hm : 338 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 338)) (h9 : 338 % 11 ≠ 9) (h10 : 338 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 338 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_339 (hm : 339 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 339)) (h9 : 339 % 11 ≠ 9) (h10 : 339 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 339 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_340 (hm : 340 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 340)) (h9 : 340 % 11 ≠ 9) (h10 : 340 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 340 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_341 (hm : 341 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 341)) (h9 : 341 % 11 ≠ 9) (h10 : 341 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 341 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_342 (hm : 342 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 342)) (h9 : 342 % 11 ≠ 9) (h10 : 342 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 342 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_343 (hm : 343 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 343)) (h9 : 343 % 11 ≠ 9) (h10 : 343 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 343 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_344 (hm : 344 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 344)) (h9 : 344 % 11 ≠ 9) (h10 : 344 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 344 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_345 (hm : 345 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 345)) (h9 : 345 % 11 ≠ 9) (h10 : 345 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 345 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨4, 106, 235, 258, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_346 (hm : 346 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 346)) (h9 : 346 % 11 ≠ 9) (h10 : 346 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 346 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_347 (hm : 347 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 347)) (h9 : 347 % 11 ≠ 9) (h10 : 347 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 347 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_348 (hm : 348 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 348)) (h9 : 348 % 11 ≠ 9) (h10 : 348 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 348 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_349 (hm : 349 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 349)) (h9 : 349 % 11 ≠ 9) (h10 : 349 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 349 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_350 (hm : 350 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 350)) (h9 : 350 % 11 ≠ 9) (h10 : 350 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 350 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_351 (hm : 351 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 351)) (h9 : 351 % 11 ≠ 9) (h10 : 351 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 351 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_352 (hm : 352 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 352)) (h9 : 352 % 11 ≠ 9) (h10 : 352 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 352 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_353 (hm : 353 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 353)) (h9 : 353 % 11 ≠ 9) (h10 : 353 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 353 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_354 (hm : 354 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 354)) (h9 : 354 % 11 ≠ 9) (h10 : 354 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 354 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_355 (hm : 355 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 355)) (h9 : 355 % 11 ≠ 9) (h10 : 355 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 355 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨9, 146, 200, 248, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_356 (hm : 356 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 356)) (h9 : 356 % 11 ≠ 9) (h10 : 356 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 356 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_357 (hm : 357 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 357)) (h9 : 357 % 11 ≠ 9) (h10 : 357 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 357 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_358 (hm : 358 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 358)) (h9 : 358 % 11 ≠ 9) (h10 : 358 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 358 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_359 (hm : 359 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 359)) (h9 : 359 % 11 ≠ 9) (h10 : 359 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 359 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_360 (hm : 360 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 360)) (h9 : 360 % 11 ≠ 9) (h10 : 360 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 360 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_361 (hm : 361 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 361)) (h9 : 361 % 11 ≠ 9) (h10 : 361 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 361 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_362 (hm : 362 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 362)) (h9 : 362 % 11 ≠ 9) (h10 : 362 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 362 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_363 (hm : 363 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 363)) (h9 : 363 % 11 ≠ 9) (h10 : 363 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 363 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_364 (hm : 364 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 364)) (h9 : 364 % 11 ≠ 9) (h10 : 364 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 364 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_365 (hm : 365 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 365)) (h9 : 365 % 11 ≠ 9) (h10 : 365 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 365 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd (show 6 ^ 2 + 5 * 6 + 7 ∣ 365 from ⟨5, by norm_num⟩) (hd 6 (by norm_num))
private theorem exists_366 (hm : 366 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 366)) (h9 : 366 % 11 ≠ 9) (h10 : 366 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 366 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_367 (hm : 367 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 367)) (h9 : 367 % 11 ≠ 9) (h10 : 367 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 367 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_368 (hm : 368 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 368)) (h9 : 368 % 11 ≠ 9) (h10 : 368 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 368 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_369 (hm : 369 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 369)) (h9 : 369 % 11 ≠ 9) (h10 : 369 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 369 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_370 (hm : 370 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 370)) (h9 : 370 % 11 ≠ 9) (h10 : 370 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 370 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_371 (hm : 371 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 371)) (h9 : 371 % 11 ≠ 9) (h10 : 371 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 371 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_372 (hm : 372 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 372)) (h9 : 372 % 11 ≠ 9) (h10 : 372 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 372 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_373 (hm : 373 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 373)) (h9 : 373 % 11 ≠ 9) (h10 : 373 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 373 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_374 (hm : 374 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 374)) (h9 : 374 % 11 ≠ 9) (h10 : 374 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 374 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_375 (hm : 375 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 375)) (h9 : 375 % 11 ≠ 9) (h10 : 375 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 375 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨2, 44, 329, 332, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_376 (hm : 376 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 376)) (h9 : 376 % 11 ≠ 9) (h10 : 376 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 376 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_377 (hm : 377 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 377)) (h9 : 377 % 11 ≠ 9) (h10 : 377 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 377 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_378 (hm : 378 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 378)) (h9 : 378 % 11 ≠ 9) (h10 : 378 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 378 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_379 (hm : 379 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 379)) (h9 : 379 % 11 ≠ 9) (h10 : 379 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 379 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_380 (hm : 380 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 380)) (h9 : 380 % 11 ≠ 9) (h10 : 380 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 380 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_381 (hm : 381 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 381)) (h9 : 381 % 11 ≠ 9) (h10 : 381 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 381 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_382 (hm : 382 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 382)) (h9 : 382 % 11 ≠ 9) (h10 : 382 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 382 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_383 (hm : 383 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 383)) (h9 : 383 % 11 ≠ 9) (h10 : 383 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 383 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_384 (hm : 384 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 384)) (h9 : 384 % 11 ≠ 9) (h10 : 384 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 384 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_385 (hm : 385 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 385)) (h9 : 385 % 11 ≠ 9) (h10 : 385 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 385 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨3, 26, 356, 357, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_386 (hm : 386 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 386)) (h9 : 386 % 11 ≠ 9) (h10 : 386 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 386 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_387 (hm : 387 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 387)) (h9 : 387 % 11 ≠ 9) (h10 : 387 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 387 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_388 (hm : 388 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 388)) (h9 : 388 % 11 ≠ 9) (h10 : 388 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 388 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_389 (hm : 389 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 389)) (h9 : 389 % 11 ≠ 9) (h10 : 389 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 389 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_390 (hm : 390 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 390)) (h9 : 390 % 11 ≠ 9) (h10 : 390 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 390 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_391 (hm : 391 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 391)) (h9 : 391 % 11 ≠ 9) (h10 : 391 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 391 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_392 (hm : 392 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 392)) (h9 : 392 % 11 ≠ 9) (h10 : 392 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 392 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_393 (hm : 393 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 393)) (h9 : 393 % 11 ≠ 9) (h10 : 393 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 393 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_394 (hm : 394 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 394)) (h9 : 394 % 11 ≠ 9) (h10 : 394 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 394 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_395 (hm : 395 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 395)) (h9 : 395 % 11 ≠ 9) (h10 : 395 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 395 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd (by decide) h10
private theorem exists_396 (hm : 396 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 396)) (h9 : 396 % 11 ≠ 9) (h10 : 396 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 396 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_397 (hm : 397 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 397)) (h9 : 397 % 11 ≠ 9) (h10 : 397 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 397 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_398 (hm : 398 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 398)) (h9 : 398 % 11 ≠ 9) (h10 : 398 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 398 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_399 (hm : 399 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 399)) (h9 : 399 % 11 ≠ 9) (h10 : 399 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 399 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_400 (hm : 400 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 400)) (h9 : 400 % 11 ≠ 9) (h10 : 400 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 400 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_401 (hm : 401 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 401)) (h9 : 401 % 11 ≠ 9) (h10 : 401 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 401 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_402 (hm : 402 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 402)) (h9 : 402 % 11 ≠ 9) (h10 : 402 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 402 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_403 (hm : 403 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 403)) (h9 : 403 % 11 ≠ 9) (h10 : 403 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 403 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_404 (hm : 404 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 404)) (h9 : 404 % 11 ≠ 9) (h10 : 404 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 404 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_405 (hm : 405 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 405)) (h9 : 405 % 11 ≠ 9) (h10 : 405 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 405 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd (by decide) h9
private theorem exists_406 (hm : 406 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 406)) (h9 : 406 % 11 ≠ 9) (h10 : 406 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 406 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_407 (hm : 407 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 407)) (h9 : 407 % 11 ≠ 9) (h10 : 407 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 407 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_408 (hm : 408 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 408)) (h9 : 408 % 11 ≠ 9) (h10 : 408 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 408 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_409 (hm : 409 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 409)) (h9 : 409 % 11 ≠ 9) (h10 : 409 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 409 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_410 (hm : 410 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 410)) (h9 : 410 % 11 ≠ 9) (h10 : 410 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 410 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_411 (hm : 411 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 411)) (h9 : 411 % 11 ≠ 9) (h10 : 411 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 411 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_412 (hm : 412 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 412)) (h9 : 412 % 11 ≠ 9) (h10 : 412 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 412 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_413 (hm : 413 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 413)) (h9 : 413 % 11 ≠ 9) (h10 : 413 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 413 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_414 (hm : 414 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 414)) (h9 : 414 % 11 ≠ 9) (h10 : 414 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 414 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_415 (hm : 415 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 415)) (h9 : 415 % 11 ≠ 9) (h10 : 415 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 415 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨1, 129, 285, 313, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_416 (hm : 416 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 416)) (h9 : 416 % 11 ≠ 9) (h10 : 416 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 416 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_417 (hm : 417 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 417)) (h9 : 417 % 11 ≠ 9) (h10 : 417 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 417 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_418 (hm : 418 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 418)) (h9 : 418 % 11 ≠ 9) (h10 : 418 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 418 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_419 (hm : 419 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 419)) (h9 : 419 % 11 ≠ 9) (h10 : 419 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 419 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_420 (hm : 420 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 420)) (h9 : 420 % 11 ≠ 9) (h10 : 420 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 420 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_421 (hm : 421 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 421)) (h9 : 421 % 11 ≠ 9) (h10 : 421 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 421 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_422 (hm : 422 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 422)) (h9 : 422 % 11 ≠ 9) (h10 : 422 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 422 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_423 (hm : 423 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 423)) (h9 : 423 % 11 ≠ 9) (h10 : 423 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 423 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_424 (hm : 424 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 424)) (h9 : 424 % 11 ≠ 9) (h10 : 424 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 424 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_425 (hm : 425 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 425)) (h9 : 425 % 11 ≠ 9) (h10 : 425 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 425 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨4, 86, 335, 346, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_426 (hm : 426 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 426)) (h9 : 426 % 11 ≠ 9) (h10 : 426 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 426 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_427 (hm : 427 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 427)) (h9 : 427 % 11 ≠ 9) (h10 : 427 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 427 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_428 (hm : 428 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 428)) (h9 : 428 % 11 ≠ 9) (h10 : 428 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 428 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_429 (hm : 429 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 429)) (h9 : 429 % 11 ≠ 9) (h10 : 429 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 429 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_430 (hm : 430 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 430)) (h9 : 430 % 11 ≠ 9) (h10 : 430 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 430 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_431 (hm : 431 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 431)) (h9 : 431 % 11 ≠ 9) (h10 : 431 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 431 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_432 (hm : 432 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 432)) (h9 : 432 % 11 ≠ 9) (h10 : 432 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 432 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_433 (hm : 433 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 433)) (h9 : 433 % 11 ≠ 9) (h10 : 433 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 433 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_434 (hm : 434 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 434)) (h9 : 434 % 11 ≠ 9) (h10 : 434 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 434 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_435 (hm : 435 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 435)) (h9 : 435 % 11 ≠ 9) (h10 : 435 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 435 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨1, 28, 406, 407, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_436 (hm : 436 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 436)) (h9 : 436 % 11 ≠ 9) (h10 : 436 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 436 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_437 (hm : 437 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 437)) (h9 : 437 % 11 ≠ 9) (h10 : 437 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 437 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_438 (hm : 438 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 438)) (h9 : 438 % 11 ≠ 9) (h10 : 438 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 438 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_439 (hm : 439 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 439)) (h9 : 439 % 11 ≠ 9) (h10 : 439 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 439 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_440 (hm : 440 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 440)) (h9 : 440 % 11 ≠ 9) (h10 : 440 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 440 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_441 (hm : 441 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 441)) (h9 : 441 % 11 ≠ 9) (h10 : 441 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 441 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_442 (hm : 442 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 442)) (h9 : 442 % 11 ≠ 9) (h10 : 442 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 442 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_443 (hm : 443 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 443)) (h9 : 443 % 11 ≠ 9) (h10 : 443 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 443 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_444 (hm : 444 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 444)) (h9 : 444 % 11 ≠ 9) (h10 : 444 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 444 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_445 (hm : 445 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 445)) (h9 : 445 % 11 ≠ 9) (h10 : 445 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 445 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨8, 66, 371, 377, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_446 (hm : 446 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 446)) (h9 : 446 % 11 ≠ 9) (h10 : 446 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 446 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_447 (hm : 447 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 447)) (h9 : 447 % 11 ≠ 9) (h10 : 447 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 447 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_448 (hm : 448 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 448)) (h9 : 448 % 11 ≠ 9) (h10 : 448 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 448 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_449 (hm : 449 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 449)) (h9 : 449 % 11 ≠ 9) (h10 : 449 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 449 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_450 (hm : 450 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 450)) (h9 : 450 % 11 ≠ 9) (h10 : 450 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 450 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_451 (hm : 451 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 451)) (h9 : 451 % 11 ≠ 9) (h10 : 451 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 451 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_452 (hm : 452 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 452)) (h9 : 452 % 11 ≠ 9) (h10 : 452 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 452 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_453 (hm : 453 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 453)) (h9 : 453 % 11 ≠ 9) (h10 : 453 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 453 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_454 (hm : 454 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 454)) (h9 : 454 % 11 ≠ 9) (h10 : 454 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 454 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_455 (hm : 455 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 455)) (h9 : 455 % 11 ≠ 9) (h10 : 455 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 455 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd (show 1 ^ 2 + 5 * 1 + 7 ∣ 455 from ⟨35, by norm_num⟩) (hd 1 (by norm_num))
private theorem exists_456 (hm : 456 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 456)) (h9 : 456 % 11 ≠ 9) (h10 : 456 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 456 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_457 (hm : 457 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 457)) (h9 : 457 % 11 ≠ 9) (h10 : 457 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 457 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_458 (hm : 458 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 458)) (h9 : 458 % 11 ≠ 9) (h10 : 458 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 458 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_459 (hm : 459 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 459)) (h9 : 459 % 11 ≠ 9) (h10 : 459 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 459 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)
private theorem exists_460 (hm : 460 % 10 = 5) (hd : ∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ 460)) (h9 : 460 % 11 ≠ 9) (h10 : 460 % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 460 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  absurd hm (by decide)

private theorem block_311_335 (n : ℕ) (hlo : 311 ≤ n) (hhi : n ≤ 335) (h0 : n % 10 = 5) (h1 : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n))) (h2 : n % 11 ≠ 9) (h3 : n % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  interval_cases n
  · exact exists_311 h0 h1 h2 h3
  · exact exists_312 h0 h1 h2 h3
  · exact exists_313 h0 h1 h2 h3
  · exact exists_314 h0 h1 h2 h3
  · exact exists_315 h0 h1 h2 h3
  · exact exists_316 h0 h1 h2 h3
  · exact exists_317 h0 h1 h2 h3
  · exact exists_318 h0 h1 h2 h3
  · exact exists_319 h0 h1 h2 h3
  · exact exists_320 h0 h1 h2 h3
  · exact exists_321 h0 h1 h2 h3
  · exact exists_322 h0 h1 h2 h3
  · exact exists_323 h0 h1 h2 h3
  · exact exists_324 h0 h1 h2 h3
  · exact exists_325 h0 h1 h2 h3
  · exact exists_326 h0 h1 h2 h3
  · exact exists_327 h0 h1 h2 h3
  · exact exists_328 h0 h1 h2 h3
  · exact exists_329 h0 h1 h2 h3
  · exact exists_330 h0 h1 h2 h3
  · exact exists_331 h0 h1 h2 h3
  · exact exists_332 h0 h1 h2 h3
  · exact exists_333 h0 h1 h2 h3
  · exact exists_334 h0 h1 h2 h3
  · exact exists_335 h0 h1 h2 h3
private theorem block_336_360 (n : ℕ) (hlo : 336 ≤ n) (hhi : n ≤ 360) (h0 : n % 10 = 5) (h1 : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n))) (h2 : n % 11 ≠ 9) (h3 : n % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  interval_cases n
  · exact exists_336 h0 h1 h2 h3
  · exact exists_337 h0 h1 h2 h3
  · exact exists_338 h0 h1 h2 h3
  · exact exists_339 h0 h1 h2 h3
  · exact exists_340 h0 h1 h2 h3
  · exact exists_341 h0 h1 h2 h3
  · exact exists_342 h0 h1 h2 h3
  · exact exists_343 h0 h1 h2 h3
  · exact exists_344 h0 h1 h2 h3
  · exact exists_345 h0 h1 h2 h3
  · exact exists_346 h0 h1 h2 h3
  · exact exists_347 h0 h1 h2 h3
  · exact exists_348 h0 h1 h2 h3
  · exact exists_349 h0 h1 h2 h3
  · exact exists_350 h0 h1 h2 h3
  · exact exists_351 h0 h1 h2 h3
  · exact exists_352 h0 h1 h2 h3
  · exact exists_353 h0 h1 h2 h3
  · exact exists_354 h0 h1 h2 h3
  · exact exists_355 h0 h1 h2 h3
  · exact exists_356 h0 h1 h2 h3
  · exact exists_357 h0 h1 h2 h3
  · exact exists_358 h0 h1 h2 h3
  · exact exists_359 h0 h1 h2 h3
  · exact exists_360 h0 h1 h2 h3
private theorem block_361_385 (n : ℕ) (hlo : 361 ≤ n) (hhi : n ≤ 385) (h0 : n % 10 = 5) (h1 : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n))) (h2 : n % 11 ≠ 9) (h3 : n % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  interval_cases n
  · exact exists_361 h0 h1 h2 h3
  · exact exists_362 h0 h1 h2 h3
  · exact exists_363 h0 h1 h2 h3
  · exact exists_364 h0 h1 h2 h3
  · exact exists_365 h0 h1 h2 h3
  · exact exists_366 h0 h1 h2 h3
  · exact exists_367 h0 h1 h2 h3
  · exact exists_368 h0 h1 h2 h3
  · exact exists_369 h0 h1 h2 h3
  · exact exists_370 h0 h1 h2 h3
  · exact exists_371 h0 h1 h2 h3
  · exact exists_372 h0 h1 h2 h3
  · exact exists_373 h0 h1 h2 h3
  · exact exists_374 h0 h1 h2 h3
  · exact exists_375 h0 h1 h2 h3
  · exact exists_376 h0 h1 h2 h3
  · exact exists_377 h0 h1 h2 h3
  · exact exists_378 h0 h1 h2 h3
  · exact exists_379 h0 h1 h2 h3
  · exact exists_380 h0 h1 h2 h3
  · exact exists_381 h0 h1 h2 h3
  · exact exists_382 h0 h1 h2 h3
  · exact exists_383 h0 h1 h2 h3
  · exact exists_384 h0 h1 h2 h3
  · exact exists_385 h0 h1 h2 h3
private theorem block_386_410 (n : ℕ) (hlo : 386 ≤ n) (hhi : n ≤ 410) (h0 : n % 10 = 5) (h1 : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n))) (h2 : n % 11 ≠ 9) (h3 : n % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  interval_cases n
  · exact exists_386 h0 h1 h2 h3
  · exact exists_387 h0 h1 h2 h3
  · exact exists_388 h0 h1 h2 h3
  · exact exists_389 h0 h1 h2 h3
  · exact exists_390 h0 h1 h2 h3
  · exact exists_391 h0 h1 h2 h3
  · exact exists_392 h0 h1 h2 h3
  · exact exists_393 h0 h1 h2 h3
  · exact exists_394 h0 h1 h2 h3
  · exact exists_395 h0 h1 h2 h3
  · exact exists_396 h0 h1 h2 h3
  · exact exists_397 h0 h1 h2 h3
  · exact exists_398 h0 h1 h2 h3
  · exact exists_399 h0 h1 h2 h3
  · exact exists_400 h0 h1 h2 h3
  · exact exists_401 h0 h1 h2 h3
  · exact exists_402 h0 h1 h2 h3
  · exact exists_403 h0 h1 h2 h3
  · exact exists_404 h0 h1 h2 h3
  · exact exists_405 h0 h1 h2 h3
  · exact exists_406 h0 h1 h2 h3
  · exact exists_407 h0 h1 h2 h3
  · exact exists_408 h0 h1 h2 h3
  · exact exists_409 h0 h1 h2 h3
  · exact exists_410 h0 h1 h2 h3
private theorem block_411_435 (n : ℕ) (hlo : 411 ≤ n) (hhi : n ≤ 435) (h0 : n % 10 = 5) (h1 : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n))) (h2 : n % 11 ≠ 9) (h3 : n % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  interval_cases n
  · exact exists_411 h0 h1 h2 h3
  · exact exists_412 h0 h1 h2 h3
  · exact exists_413 h0 h1 h2 h3
  · exact exists_414 h0 h1 h2 h3
  · exact exists_415 h0 h1 h2 h3
  · exact exists_416 h0 h1 h2 h3
  · exact exists_417 h0 h1 h2 h3
  · exact exists_418 h0 h1 h2 h3
  · exact exists_419 h0 h1 h2 h3
  · exact exists_420 h0 h1 h2 h3
  · exact exists_421 h0 h1 h2 h3
  · exact exists_422 h0 h1 h2 h3
  · exact exists_423 h0 h1 h2 h3
  · exact exists_424 h0 h1 h2 h3
  · exact exists_425 h0 h1 h2 h3
  · exact exists_426 h0 h1 h2 h3
  · exact exists_427 h0 h1 h2 h3
  · exact exists_428 h0 h1 h2 h3
  · exact exists_429 h0 h1 h2 h3
  · exact exists_430 h0 h1 h2 h3
  · exact exists_431 h0 h1 h2 h3
  · exact exists_432 h0 h1 h2 h3
  · exact exists_433 h0 h1 h2 h3
  · exact exists_434 h0 h1 h2 h3
  · exact exists_435 h0 h1 h2 h3
private theorem block_436_460 (n : ℕ) (hlo : 436 ≤ n) (hhi : n ≤ 460) (h0 : n % 10 = 5) (h1 : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n))) (h2 : n % 11 ≠ 9) (h3 : n % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  interval_cases n
  · exact exists_436 h0 h1 h2 h3
  · exact exists_437 h0 h1 h2 h3
  · exact exists_438 h0 h1 h2 h3
  · exact exists_439 h0 h1 h2 h3
  · exact exists_440 h0 h1 h2 h3
  · exact exists_441 h0 h1 h2 h3
  · exact exists_442 h0 h1 h2 h3
  · exact exists_443 h0 h1 h2 h3
  · exact exists_444 h0 h1 h2 h3
  · exact exists_445 h0 h1 h2 h3
  · exact exists_446 h0 h1 h2 h3
  · exact exists_447 h0 h1 h2 h3
  · exact exists_448 h0 h1 h2 h3
  · exact exists_449 h0 h1 h2 h3
  · exact exists_450 h0 h1 h2 h3
  · exact exists_451 h0 h1 h2 h3
  · exact exists_452 h0 h1 h2 h3
  · exact exists_453 h0 h1 h2 h3
  · exact exists_454 h0 h1 h2 h3
  · exact exists_455 h0 h1 h2 h3
  · exact exists_456 h0 h1 h2 h3
  · exact exists_457 h0 h1 h2 h3
  · exact exists_458 h0 h1 h2 h3
  · exact exists_459 h0 h1 h2 h3
  · exact exists_460 h0 h1 h2 h3

private theorem of_range (n : ℕ) (hlo : 311 ≤ n) (hN : n ≤ 460) (h0 : n % 10 = 5) (h1 : (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n))) (h2 : n % 11 ≠ 9) (h3 : n % 11 ≠ 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  rcases Nat.lt_or_ge n 336 with h336 | h336
  · exact block_311_335 n hlo (Nat.lt_succ_iff.mp h336) h0 h1 h2 h3
  rcases Nat.lt_or_ge n 361 with h361 | h361
  · exact block_336_360 n h336 (Nat.lt_succ_iff.mp h361) h0 h1 h2 h3
  rcases Nat.lt_or_ge n 386 with h386 | h386
  · exact block_361_385 n h361 (Nat.lt_succ_iff.mp h386) h0 h1 h2 h3
  rcases Nat.lt_or_ge n 411 with h411 | h411
  · exact block_386_410 n h386 (Nat.lt_succ_iff.mp h411) h0 h1 h2 h3
  rcases Nat.lt_or_ge n 436 with h436 | h436
  · exact block_411_435 n h411 (Nat.lt_succ_iff.mp h436) h0 h1 h2 h3
  exact block_436_460 n h436 hN h0 h1 h2 h3

def H1 : Prop := ∀ n : ℕ, 310 < n → n ≤ 460 → n % 10 = 5 → (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n)) → n % 11 ≠ 9 → n % 11 ≠ 10 → ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2

def H2 : Prop := ∀ n : ℕ, 460 < n → n % 10 = 5 → (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n)) → n % 11 ≠ 9 → n % 11 ≠ 10 → ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1 h2 h3
  have hl : 311 ≤ n := by omega
  exact of_range n hl hhi h0 h1 h2 h3

theorem main : H1 → H2 → OMA.R_oeis_a230121_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1 a2 a3
  by_cases hle : n ≤ 460
  · exact h1 n hlo hle a0 a1 a2 a3
  · exact h2 n (by omega) a0 a1 a2 a3

end OMA.R_oeis_a230121_R1_H1_R1_H2_R1_H2_R1_H2_R1
