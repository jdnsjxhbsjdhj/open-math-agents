import OMAReductions.R_oeis_a276825_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a276825.R1.H2.R1.H1.R1.H2.R1 at k = 456 (cases in [307, 456]). -/

namespace OMA.R_oeis_a276825_R1_H2_R1_H1_R1_H2_R1_H2_R1

private theorem exists_307 :
    ∃ x : ℕ, 0 < x ∧ x < 307 ∧ let q := 307 ^ 2 + 307 * x + x ^ 2; (307 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (307 - x) ∧ Nat.Prime q) :=
  ⟨56, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_308 :
    ∃ x : ℕ, 0 < x ∧ x < 308 ∧ let q := 308 ^ 2 + 308 * x + x ^ 2; (308 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (308 - x) ∧ Nat.Prime q) :=
  ⟨15, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_309 :
    ∃ x : ℕ, 0 < x ∧ x < 309 ∧ let q := 309 ^ 2 + 309 * x + x ^ 2; (309 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (309 - x) ∧ Nat.Prime q) :=
  ⟨28, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_310 :
    ∃ x : ℕ, 0 < x ∧ x < 310 ∧ let q := 310 ^ 2 + 310 * x + x ^ 2; (310 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (310 - x) ∧ Nat.Prime q) :=
  ⟨3, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_311 :
    ∃ x : ℕ, 0 < x ∧ x < 311 ∧ let q := 311 ^ 2 + 311 * x + x ^ 2; (311 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (311 - x) ∧ Nat.Prime q) :=
  ⟨18, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_312 :
    ∃ x : ℕ, 0 < x ∧ x < 312 ∧ let q := 312 ^ 2 + 312 * x + x ^ 2; (312 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (312 - x) ∧ Nat.Prime q) :=
  ⟨5, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_313 :
    ∃ x : ℕ, 0 < x ∧ x < 313 ∧ let q := 313 ^ 2 + 313 * x + x ^ 2; (313 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (313 - x) ∧ Nat.Prime q) :=
  ⟨36, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_314 :
    ∃ x : ℕ, 0 < x ∧ x < 314 ∧ let q := 314 ^ 2 + 314 * x + x ^ 2; (314 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (314 - x) ∧ Nat.Prime q) :=
  ⟨1, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_315 :
    ∃ x : ℕ, 0 < x ∧ x < 315 ∧ let q := 315 ^ 2 + 315 * x + x ^ 2; (315 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (315 - x) ∧ Nat.Prime q) :=
  ⟨2, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_316 :
    ∃ x : ℕ, 0 < x ∧ x < 316 ∧ let q := 316 ^ 2 + 316 * x + x ^ 2; (316 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (316 - x) ∧ Nat.Prime q) :=
  ⟨33, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_317 :
    ∃ x : ℕ, 0 < x ∧ x < 317 ∧ let q := 317 ^ 2 + 317 * x + x ^ 2; (317 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (317 - x) ∧ Nat.Prime q) :=
  ⟨40, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_318 :
    ∃ x : ℕ, 0 < x ∧ x < 318 ∧ let q := 318 ^ 2 + 318 * x + x ^ 2; (318 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (318 - x) ∧ Nat.Prime q) :=
  ⟨7, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_319 :
    ∃ x : ℕ, 0 < x ∧ x < 319 ∧ let q := 319 ^ 2 + 319 * x + x ^ 2; (319 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (319 - x) ∧ Nat.Prime q) :=
  ⟨12, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_320 :
    ∃ x : ℕ, 0 < x ∧ x < 320 ∧ let q := 320 ^ 2 + 320 * x + x ^ 2; (320 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (320 - x) ∧ Nat.Prime q) :=
  ⟨9, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_321 :
    ∃ x : ℕ, 0 < x ∧ x < 321 ∧ let q := 321 ^ 2 + 321 * x + x ^ 2; (321 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (321 - x) ∧ Nat.Prime q) :=
  ⟨8, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_322 :
    ∃ x : ℕ, 0 < x ∧ x < 322 ∧ let q := 322 ^ 2 + 322 * x + x ^ 2; (322 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (322 - x) ∧ Nat.Prime q) :=
  ⟨5, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_323 :
    ∃ x : ℕ, 0 < x ∧ x < 323 ∧ let q := 323 ^ 2 + 323 * x + x ^ 2; (323 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (323 - x) ∧ Nat.Prime q) :=
  ⟨6, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_324 :
    ∃ x : ℕ, 0 < x ∧ x < 324 ∧ let q := 324 ^ 2 + 324 * x + x ^ 2; (324 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (324 - x) ∧ Nat.Prime q) :=
  ⟨13, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_325 :
    ∃ x : ℕ, 0 < x ∧ x < 325 ∧ let q := 325 ^ 2 + 325 * x + x ^ 2; (325 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (325 - x) ∧ Nat.Prime q) :=
  ⟨8, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_326 :
    ∃ x : ℕ, 0 < x ∧ x < 326 ∧ let q := 326 ^ 2 + 326 * x + x ^ 2; (326 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (326 - x) ∧ Nat.Prime q) :=
  ⟨19, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_327 :
    ∃ x : ℕ, 0 < x ∧ x < 327 ∧ let q := 327 ^ 2 + 327 * x + x ^ 2; (327 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (327 - x) ∧ Nat.Prime q) :=
  ⟨46, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_328 :
    ∃ x : ℕ, 0 < x ∧ x < 328 ∧ let q := 328 ^ 2 + 328 * x + x ^ 2; (328 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (328 - x) ∧ Nat.Prime q) :=
  ⟨21, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_329 :
    ∃ x : ℕ, 0 < x ∧ x < 329 ∧ let q := 329 ^ 2 + 329 * x + x ^ 2; (329 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (329 - x) ∧ Nat.Prime q) :=
  ⟨16, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_330 :
    ∃ x : ℕ, 0 < x ∧ x < 330 ∧ let q := 330 ^ 2 + 330 * x + x ^ 2; (330 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (330 - x) ∧ Nat.Prime q) :=
  ⟨13, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_331 :
    ∃ x : ℕ, 0 < x ∧ x < 331 ∧ let q := 331 ^ 2 + 331 * x + x ^ 2; (331 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (331 - x) ∧ Nat.Prime q) :=
  ⟨24, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_332 :
    ∃ x : ℕ, 0 < x ∧ x < 332 ∧ let q := 332 ^ 2 + 332 * x + x ^ 2; (332 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (332 - x) ∧ Nat.Prime q) :=
  ⟨1, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_333 :
    ∃ x : ℕ, 0 < x ∧ x < 333 ∧ let q := 333 ^ 2 + 333 * x + x ^ 2; (333 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (333 - x) ∧ Nat.Prime q) :=
  ⟨26, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_334 :
    ∃ x : ℕ, 0 < x ∧ x < 334 ∧ let q := 334 ^ 2 + 334 * x + x ^ 2; (334 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (334 - x) ∧ Nat.Prime q) :=
  ⟨57, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_335 :
    ∃ x : ℕ, 0 < x ∧ x < 335 ∧ let q := 335 ^ 2 + 335 * x + x ^ 2; (335 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (335 - x) ∧ Nat.Prime q) :=
  ⟨22, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_336 :
    ∃ x : ℕ, 0 < x ∧ x < 336 ∧ let q := 336 ^ 2 + 336 * x + x ^ 2; (336 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (336 - x) ∧ Nat.Prime q) :=
  ⟨5, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_337 :
    ∃ x : ℕ, 0 < x ∧ x < 337 ∧ let q := 337 ^ 2 + 337 * x + x ^ 2; (337 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (337 - x) ∧ Nat.Prime q) :=
  ⟨20, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_338 :
    ∃ x : ℕ, 0 < x ∧ x < 338 ∧ let q := 338 ^ 2 + 338 * x + x ^ 2; (338 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (338 - x) ∧ Nat.Prime q) :=
  ⟨31, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_339 :
    ∃ x : ℕ, 0 < x ∧ x < 339 ∧ let q := 339 ^ 2 + 339 * x + x ^ 2; (339 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (339 - x) ∧ Nat.Prime q) :=
  ⟨2, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_340 :
    ∃ x : ℕ, 0 < x ∧ x < 340 ∧ let q := 340 ^ 2 + 340 * x + x ^ 2; (340 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (340 - x) ∧ Nat.Prime q) :=
  ⟨27, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_341 :
    ∃ x : ℕ, 0 < x ∧ x < 341 ∧ let q := 341 ^ 2 + 341 * x + x ^ 2; (341 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (341 - x) ∧ Nat.Prime q) :=
  ⟨28, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_342 :
    ∃ x : ℕ, 0 < x ∧ x < 342 ∧ let q := 342 ^ 2 + 342 * x + x ^ 2; (342 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (342 - x) ∧ Nat.Prime q) :=
  ⟨11, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_343 :
    ∃ x : ℕ, 0 < x ∧ x < 343 ∧ let q := 343 ^ 2 + 343 * x + x ^ 2; (343 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (343 - x) ∧ Nat.Prime q) :=
  ⟨12, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_344 :
    ∃ x : ℕ, 0 < x ∧ x < 344 ∧ let q := 344 ^ 2 + 344 * x + x ^ 2; (344 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (344 - x) ∧ Nat.Prime q) :=
  ⟨63, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_345 :
    ∃ x : ℕ, 0 < x ∧ x < 345 ∧ let q := 345 ^ 2 + 345 * x + x ^ 2; (345 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (345 - x) ∧ Nat.Prime q) :=
  ⟨28, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_346 :
    ∃ x : ℕ, 0 < x ∧ x < 346 ∧ let q := 346 ^ 2 + 346 * x + x ^ 2; (346 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (346 - x) ∧ Nat.Prime q) :=
  ⟨15, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_347 :
    ∃ x : ℕ, 0 < x ∧ x < 347 ∧ let q := 347 ^ 2 + 347 * x + x ^ 2; (347 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (347 - x) ∧ Nat.Prime q) :=
  ⟨10, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_348 :
    ∃ x : ℕ, 0 < x ∧ x < 348 ∧ let q := 348 ^ 2 + 348 * x + x ^ 2; (348 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (348 - x) ∧ Nat.Prime q) :=
  ⟨1, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_349 :
    ∃ x : ℕ, 0 < x ∧ x < 349 ∧ let q := 349 ^ 2 + 349 * x + x ^ 2; (349 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (349 - x) ∧ Nat.Prime q) :=
  ⟨2, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_350 :
    ∃ x : ℕ, 0 < x ∧ x < 350 ∧ let q := 350 ^ 2 + 350 * x + x ^ 2; (350 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (350 - x) ∧ Nat.Prime q) :=
  ⟨13, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_351 :
    ∃ x : ℕ, 0 < x ∧ x < 351 ∧ let q := 351 ^ 2 + 351 * x + x ^ 2; (351 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (351 - x) ∧ Nat.Prime q) :=
  ⟨14, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_352 :
    ∃ x : ℕ, 0 < x ∧ x < 352 ∧ let q := 352 ^ 2 + 352 * x + x ^ 2; (352 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (352 - x) ∧ Nat.Prime q) :=
  ⟨45, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_353 :
    ∃ x : ℕ, 0 < x ∧ x < 353 ∧ let q := 353 ^ 2 + 353 * x + x ^ 2; (353 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (353 - x) ∧ Nat.Prime q) :=
  ⟨4, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_354 :
    ∃ x : ℕ, 0 < x ∧ x < 354 ∧ let q := 354 ^ 2 + 354 * x + x ^ 2; (354 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (354 - x) ∧ Nat.Prime q) :=
  ⟨7, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_355 :
    ∃ x : ℕ, 0 < x ∧ x < 355 ∧ let q := 355 ^ 2 + 355 * x + x ^ 2; (355 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (355 - x) ∧ Nat.Prime q) :=
  ⟨2, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_356 :
    ∃ x : ℕ, 0 < x ∧ x < 356 ∧ let q := 356 ^ 2 + 356 * x + x ^ 2; (356 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (356 - x) ∧ Nat.Prime q) :=
  ⟨7, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_357 :
    ∃ x : ℕ, 0 < x ∧ x < 357 ∧ let q := 357 ^ 2 + 357 * x + x ^ 2; (357 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (357 - x) ∧ Nat.Prime q) :=
  ⟨8, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_358 :
    ∃ x : ℕ, 0 < x ∧ x < 358 ∧ let q := 358 ^ 2 + 358 * x + x ^ 2; (358 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (358 - x) ∧ Nat.Prime q) :=
  ⟨27, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_359 :
    ∃ x : ℕ, 0 < x ∧ x < 359 ∧ let q := 359 ^ 2 + 359 * x + x ^ 2; (359 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (359 - x) ∧ Nat.Prime q) :=
  ⟨6, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_360 :
    ∃ x : ℕ, 0 < x ∧ x < 360 ∧ let q := 360 ^ 2 + 360 * x + x ^ 2; (360 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (360 - x) ∧ Nat.Prime q) :=
  ⟨7, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_361 :
    ∃ x : ℕ, 0 < x ∧ x < 361 ∧ let q := 361 ^ 2 + 361 * x + x ^ 2; (361 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (361 - x) ∧ Nat.Prime q) :=
  ⟨14, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_362 :
    ∃ x : ℕ, 0 < x ∧ x < 362 ∧ let q := 362 ^ 2 + 362 * x + x ^ 2; (362 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (362 - x) ∧ Nat.Prime q) :=
  ⟨79, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_363 :
    ∃ x : ℕ, 0 < x ∧ x < 363 ∧ let q := 363 ^ 2 + 363 * x + x ^ 2; (363 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (363 - x) ∧ Nat.Prime q) :=
  ⟨32, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_364 :
    ∃ x : ℕ, 0 < x ∧ x < 364 ∧ let q := 364 ^ 2 + 364 * x + x ^ 2; (364 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (364 - x) ∧ Nat.Prime q) :=
  ⟨5, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_365 :
    ∃ x : ℕ, 0 < x ∧ x < 365 ∧ let q := 365 ^ 2 + 365 * x + x ^ 2; (365 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (365 - x) ∧ Nat.Prime q) :=
  ⟨54, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_366 :
    ∃ x : ℕ, 0 < x ∧ x < 366 ∧ let q := 366 ^ 2 + 366 * x + x ^ 2; (366 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (366 - x) ∧ Nat.Prime q) :=
  ⟨13, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_367 :
    ∃ x : ℕ, 0 < x ∧ x < 367 ∧ let q := 367 ^ 2 + 367 * x + x ^ 2; (367 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (367 - x) ∧ Nat.Prime q) :=
  ⟨18, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_368 :
    ∃ x : ℕ, 0 < x ∧ x < 368 ∧ let q := 368 ^ 2 + 368 * x + x ^ 2; (368 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (368 - x) ∧ Nat.Prime q) :=
  ⟨21, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_369 :
    ∃ x : ℕ, 0 < x ∧ x < 369 ∧ let q := 369 ^ 2 + 369 * x + x ^ 2; (369 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (369 - x) ∧ Nat.Prime q) :=
  ⟨22, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_370 :
    ∃ x : ℕ, 0 < x ∧ x < 370 ∧ let q := 370 ^ 2 + 370 * x + x ^ 2; (370 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (370 - x) ∧ Nat.Prime q) :=
  ⟨39, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_371 :
    ∃ x : ℕ, 0 < x ∧ x < 371 ∧ let q := 371 ^ 2 + 371 * x + x ^ 2; (371 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (371 - x) ∧ Nat.Prime q) :=
  ⟨12, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_372 :
    ∃ x : ℕ, 0 < x ∧ x < 372 ∧ let q := 372 ^ 2 + 372 * x + x ^ 2; (372 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (372 - x) ∧ Nat.Prime q) :=
  ⟨5, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_373 :
    ∃ x : ℕ, 0 < x ∧ x < 373 ∧ let q := 373 ^ 2 + 373 * x + x ^ 2; (373 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (373 - x) ∧ Nat.Prime q) :=
  ⟨6, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_374 :
    ∃ x : ℕ, 0 < x ∧ x < 374 ∧ let q := 374 ^ 2 + 374 * x + x ^ 2; (374 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (374 - x) ∧ Nat.Prime q) :=
  ⟨7, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_375 :
    ∃ x : ℕ, 0 < x ∧ x < 375 ∧ let q := 375 ^ 2 + 375 * x + x ^ 2; (375 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (375 - x) ∧ Nat.Prime q) :=
  ⟨26, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_376 :
    ∃ x : ℕ, 0 < x ∧ x < 376 ∧ let q := 376 ^ 2 + 376 * x + x ^ 2; (376 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (376 - x) ∧ Nat.Prime q) :=
  ⟨39, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_377 :
    ∃ x : ℕ, 0 < x ∧ x < 377 ∧ let q := 377 ^ 2 + 377 * x + x ^ 2; (377 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (377 - x) ∧ Nat.Prime q) :=
  ⟨4, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_378 :
    ∃ x : ℕ, 0 < x ∧ x < 378 ∧ let q := 378 ^ 2 + 378 * x + x ^ 2; (378 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (378 - x) ∧ Nat.Prime q) :=
  ⟨11, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_379 :
    ∃ x : ℕ, 0 < x ∧ x < 379 ∧ let q := 379 ^ 2 + 379 * x + x ^ 2; (379 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (379 - x) ∧ Nat.Prime q) :=
  ⟨42, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_380 :
    ∃ x : ℕ, 0 < x ∧ x < 380 ∧ let q := 380 ^ 2 + 380 * x + x ^ 2; (380 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (380 - x) ∧ Nat.Prime q) :=
  ⟨21, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_381 :
    ∃ x : ℕ, 0 < x ∧ x < 381 ∧ let q := 381 ^ 2 + 381 * x + x ^ 2; (381 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (381 - x) ∧ Nat.Prime q) :=
  ⟨22, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_382 :
    ∃ x : ℕ, 0 < x ∧ x < 382 ∧ let q := 382 ^ 2 + 382 * x + x ^ 2; (382 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (382 - x) ∧ Nat.Prime q) :=
  ⟨69, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_383 :
    ∃ x : ℕ, 0 < x ∧ x < 383 ∧ let q := 383 ^ 2 + 383 * x + x ^ 2; (383 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (383 - x) ∧ Nat.Prime q) :=
  ⟨16, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_384 :
    ∃ x : ℕ, 0 < x ∧ x < 384 ∧ let q := 384 ^ 2 + 384 * x + x ^ 2; (384 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (384 - x) ∧ Nat.Prime q) :=
  ⟨77, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_385 :
    ∃ x : ℕ, 0 < x ∧ x < 385 ∧ let q := 385 ^ 2 + 385 * x + x ^ 2; (385 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (385 - x) ∧ Nat.Prime q) :=
  ⟨6, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_386 :
    ∃ x : ℕ, 0 < x ∧ x < 386 ∧ let q := 386 ^ 2 + 386 * x + x ^ 2; (386 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (386 - x) ∧ Nat.Prime q) :=
  ⟨13, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_387 :
    ∃ x : ℕ, 0 < x ∧ x < 387 ∧ let q := 387 ^ 2 + 387 * x + x ^ 2; (387 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (387 - x) ∧ Nat.Prime q) :=
  ⟨14, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_388 :
    ∃ x : ℕ, 0 < x ∧ x < 388 ∧ let q := 388 ^ 2 + 388 * x + x ^ 2; (388 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (388 - x) ∧ Nat.Prime q) :=
  ⟨15, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_389 :
    ∃ x : ℕ, 0 < x ∧ x < 389 ∧ let q := 389 ^ 2 + 389 * x + x ^ 2; (389 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (389 - x) ∧ Nat.Prime q) :=
  ⟨40, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_390 :
    ∃ x : ℕ, 0 < x ∧ x < 390 ∧ let q := 390 ^ 2 + 390 * x + x ^ 2; (390 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (390 - x) ∧ Nat.Prime q) :=
  ⟨11, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_391 :
    ∃ x : ℕ, 0 < x ∧ x < 391 ∧ let q := 391 ^ 2 + 391 * x + x ^ 2; (391 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (391 - x) ∧ Nat.Prime q) :=
  ⟨18, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_392 :
    ∃ x : ℕ, 0 < x ∧ x < 392 ∧ let q := 392 ^ 2 + 392 * x + x ^ 2; (392 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (392 - x) ∧ Nat.Prime q) :=
  ⟨3, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_393 :
    ∃ x : ℕ, 0 < x ∧ x < 393 ∧ let q := 393 ^ 2 + 393 * x + x ^ 2; (393 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (393 - x) ∧ Nat.Prime q) :=
  ⟨20, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_394 :
    ∃ x : ℕ, 0 < x ∧ x < 394 ∧ let q := 394 ^ 2 + 394 * x + x ^ 2; (394 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (394 - x) ∧ Nat.Prime q) :=
  ⟨5, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_395 :
    ∃ x : ℕ, 0 < x ∧ x < 395 ∧ let q := 395 ^ 2 + 395 * x + x ^ 2; (395 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (395 - x) ∧ Nat.Prime q) :=
  ⟨16, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_396 :
    ∃ x : ℕ, 0 < x ∧ x < 396 ∧ let q := 396 ^ 2 + 396 * x + x ^ 2; (396 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (396 - x) ∧ Nat.Prime q) :=
  ⟨49, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_397 :
    ∃ x : ℕ, 0 < x ∧ x < 397 ∧ let q := 397 ^ 2 + 397 * x + x ^ 2; (397 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (397 - x) ∧ Nat.Prime q) :=
  ⟨14, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_398 :
    ∃ x : ℕ, 0 < x ∧ x < 398 ∧ let q := 398 ^ 2 + 398 * x + x ^ 2; (398 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (398 - x) ∧ Nat.Prime q) :=
  ⟨1, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_399 :
    ∃ x : ℕ, 0 < x ∧ x < 399 ∧ let q := 399 ^ 2 + 399 * x + x ^ 2; (399 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (399 - x) ∧ Nat.Prime q) :=
  ⟨32, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_400 :
    ∃ x : ℕ, 0 < x ∧ x < 400 ∧ let q := 400 ^ 2 + 400 * x + x ^ 2; (400 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (400 - x) ∧ Nat.Prime q) :=
  ⟨27, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_401 :
    ∃ x : ℕ, 0 < x ∧ x < 401 ∧ let q := 401 ^ 2 + 401 * x + x ^ 2; (401 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (401 - x) ∧ Nat.Prime q) :=
  ⟨42, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_402 :
    ∃ x : ℕ, 0 < x ∧ x < 402 ∧ let q := 402 ^ 2 + 402 * x + x ^ 2; (402 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (402 - x) ∧ Nat.Prime q) :=
  ⟨1, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_403 :
    ∃ x : ℕ, 0 < x ∧ x < 403 ∧ let q := 403 ^ 2 + 403 * x + x ^ 2; (403 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (403 - x) ∧ Nat.Prime q) :=
  ⟨14, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_404 :
    ∃ x : ℕ, 0 < x ∧ x < 404 ∧ let q := 404 ^ 2 + 404 * x + x ^ 2; (404 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (404 - x) ∧ Nat.Prime q) :=
  ⟨15, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_405 :
    ∃ x : ℕ, 0 < x ∧ x < 405 ∧ let q := 405 ^ 2 + 405 * x + x ^ 2; (405 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (405 - x) ∧ Nat.Prime q) :=
  ⟨8, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_406 :
    ∃ x : ℕ, 0 < x ∧ x < 406 ∧ let q := 406 ^ 2 + 406 * x + x ^ 2; (406 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (406 - x) ∧ Nat.Prime q) :=
  ⟨17, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_407 :
    ∃ x : ℕ, 0 < x ∧ x < 407 ∧ let q := 407 ^ 2 + 407 * x + x ^ 2; (407 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (407 - x) ∧ Nat.Prime q) :=
  ⟨6, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_408 :
    ∃ x : ℕ, 0 < x ∧ x < 408 ∧ let q := 408 ^ 2 + 408 * x + x ^ 2; (408 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (408 - x) ∧ Nat.Prime q) :=
  ⟨7, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_409 :
    ∃ x : ℕ, 0 < x ∧ x < 409 ∧ let q := 409 ^ 2 + 409 * x + x ^ 2; (409 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (409 - x) ∧ Nat.Prime q) :=
  ⟨36, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_410 :
    ∃ x : ℕ, 0 < x ∧ x < 410 ∧ let q := 410 ^ 2 + 410 * x + x ^ 2; (410 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (410 - x) ∧ Nat.Prime q) :=
  ⟨13, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_411 :
    ∃ x : ℕ, 0 < x ∧ x < 411 ∧ let q := 411 ^ 2 + 411 * x + x ^ 2; (411 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (411 - x) ∧ Nat.Prime q) :=
  ⟨22, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_412 :
    ∃ x : ℕ, 0 < x ∧ x < 412 ∧ let q := 412 ^ 2 + 412 * x + x ^ 2; (412 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (412 - x) ∧ Nat.Prime q) :=
  ⟨23, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_413 :
    ∃ x : ℕ, 0 < x ∧ x < 413 ∧ let q := 413 ^ 2 + 413 * x + x ^ 2; (413 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (413 - x) ∧ Nat.Prime q) :=
  ⟨16, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_414 :
    ∃ x : ℕ, 0 < x ∧ x < 414 ∧ let q := 414 ^ 2 + 414 * x + x ^ 2; (414 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (414 - x) ∧ Nat.Prime q) :=
  ⟨5, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_415 :
    ∃ x : ℕ, 0 < x ∧ x < 415 ∧ let q := 415 ^ 2 + 415 * x + x ^ 2; (415 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (415 - x) ∧ Nat.Prime q) :=
  ⟨14, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_416 :
    ∃ x : ℕ, 0 < x ∧ x < 416 ∧ let q := 416 ^ 2 + 416 * x + x ^ 2; (416 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (416 - x) ∧ Nat.Prime q) :=
  ⟨7, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_417 :
    ∃ x : ℕ, 0 < x ∧ x < 417 ∧ let q := 417 ^ 2 + 417 * x + x ^ 2; (417 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (417 - x) ∧ Nat.Prime q) :=
  ⟨34, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_418 :
    ∃ x : ℕ, 0 < x ∧ x < 418 ∧ let q := 418 ^ 2 + 418 * x + x ^ 2; (418 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (418 - x) ∧ Nat.Prime q) :=
  ⟨9, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_419 :
    ∃ x : ℕ, 0 < x ∧ x < 419 ∧ let q := 419 ^ 2 + 419 * x + x ^ 2; (419 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (419 - x) ∧ Nat.Prime q) :=
  ⟨60, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_420 :
    ∃ x : ℕ, 0 < x ∧ x < 420 ∧ let q := 420 ^ 2 + 420 * x + x ^ 2; (420 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (420 - x) ∧ Nat.Prime q) :=
  ⟨11, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_421 :
    ∃ x : ℕ, 0 < x ∧ x < 421 ∧ let q := 421 ^ 2 + 421 * x + x ^ 2; (421 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (421 - x) ∧ Nat.Prime q) :=
  ⟨24, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_422 :
    ∃ x : ℕ, 0 < x ∧ x < 422 ∧ let q := 422 ^ 2 + 422 * x + x ^ 2; (422 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (422 - x) ∧ Nat.Prime q) :=
  ⟨21, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_423 :
    ∃ x : ℕ, 0 < x ∧ x < 423 ∧ let q := 423 ^ 2 + 423 * x + x ^ 2; (423 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (423 - x) ∧ Nat.Prime q) :=
  ⟨2, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_424 :
    ∃ x : ℕ, 0 < x ∧ x < 424 ∧ let q := 424 ^ 2 + 424 * x + x ^ 2; (424 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (424 - x) ∧ Nat.Prime q) :=
  ⟨27, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_425 :
    ∃ x : ℕ, 0 < x ∧ x < 425 ∧ let q := 425 ^ 2 + 425 * x + x ^ 2; (425 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (425 - x) ∧ Nat.Prime q) :=
  ⟨4, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_426 :
    ∃ x : ℕ, 0 < x ∧ x < 426 ∧ let q := 426 ^ 2 + 426 * x + x ^ 2; (426 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (426 - x) ∧ Nat.Prime q) :=
  ⟨29, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_427 :
    ∃ x : ℕ, 0 < x ∧ x < 427 ∧ let q := 427 ^ 2 + 427 * x + x ^ 2; (427 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (427 - x) ∧ Nat.Prime q) :=
  ⟨18, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_428 :
    ∃ x : ℕ, 0 < x ∧ x < 428 ∧ let q := 428 ^ 2 + 428 * x + x ^ 2; (428 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (428 - x) ∧ Nat.Prime q) :=
  ⟨7, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_429 :
    ∃ x : ℕ, 0 < x ∧ x < 429 ∧ let q := 429 ^ 2 + 429 * x + x ^ 2; (429 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (429 - x) ∧ Nat.Prime q) :=
  ⟨10, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_430 :
    ∃ x : ℕ, 0 < x ∧ x < 430 ∧ let q := 430 ^ 2 + 430 * x + x ^ 2; (430 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (430 - x) ∧ Nat.Prime q) :=
  ⟨21, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_431 :
    ∃ x : ℕ, 0 < x ∧ x < 431 ∧ let q := 431 ^ 2 + 431 * x + x ^ 2; (431 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (431 - x) ∧ Nat.Prime q) :=
  ⟨42, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_432 :
    ∃ x : ℕ, 0 < x ∧ x < 432 ∧ let q := 432 ^ 2 + 432 * x + x ^ 2; (432 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (432 - x) ∧ Nat.Prime q) :=
  ⟨11, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_433 :
    ∃ x : ℕ, 0 < x ∧ x < 433 ∧ let q := 433 ^ 2 + 433 * x + x ^ 2; (433 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (433 - x) ∧ Nat.Prime q) :=
  ⟨2, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_434 :
    ∃ x : ℕ, 0 < x ∧ x < 434 ∧ let q := 434 ^ 2 + 434 * x + x ^ 2; (434 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (434 - x) ∧ Nat.Prime q) :=
  ⟨1, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_435 :
    ∃ x : ℕ, 0 < x ∧ x < 435 ∧ let q := 435 ^ 2 + 435 * x + x ^ 2; (435 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (435 - x) ∧ Nat.Prime q) :=
  ⟨14, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_436 :
    ∃ x : ℕ, 0 < x ∧ x < 436 ∧ let q := 436 ^ 2 + 436 * x + x ^ 2; (436 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (436 - x) ∧ Nat.Prime q) :=
  ⟨3, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_437 :
    ∃ x : ℕ, 0 < x ∧ x < 437 ∧ let q := 437 ^ 2 + 437 * x + x ^ 2; (437 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (437 - x) ∧ Nat.Prime q) :=
  ⟨28, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_438 :
    ∃ x : ℕ, 0 < x ∧ x < 438 ∧ let q := 438 ^ 2 + 438 * x + x ^ 2; (438 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (438 - x) ∧ Nat.Prime q) :=
  ⟨89, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_439 :
    ∃ x : ℕ, 0 < x ∧ x < 439 ∧ let q := 439 ^ 2 + 439 * x + x ^ 2; (439 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (439 - x) ∧ Nat.Prime q) :=
  ⟨42, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_440 :
    ∃ x : ℕ, 0 < x ∧ x < 440 ∧ let q := 440 ^ 2 + 440 * x + x ^ 2; (440 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (440 - x) ∧ Nat.Prime q) :=
  ⟨9, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_441 :
    ∃ x : ℕ, 0 < x ∧ x < 441 ∧ let q := 441 ^ 2 + 441 * x + x ^ 2; (441 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (441 - x) ∧ Nat.Prime q) :=
  ⟨8, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_442 :
    ∃ x : ℕ, 0 < x ∧ x < 442 ∧ let q := 442 ^ 2 + 442 * x + x ^ 2; (442 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (442 - x) ∧ Nat.Prime q) :=
  ⟨3, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_443 :
    ∃ x : ℕ, 0 < x ∧ x < 443 ∧ let q := 443 ^ 2 + 443 * x + x ^ 2; (443 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (443 - x) ∧ Nat.Prime q) :=
  ⟨10, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_444 :
    ∃ x : ℕ, 0 < x ∧ x < 444 ∧ let q := 444 ^ 2 + 444 * x + x ^ 2; (444 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (444 - x) ∧ Nat.Prime q) :=
  ⟨23, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_445 :
    ∃ x : ℕ, 0 < x ∧ x < 445 ∧ let q := 445 ^ 2 + 445 * x + x ^ 2; (445 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (445 - x) ∧ Nat.Prime q) :=
  ⟨6, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_446 :
    ∃ x : ℕ, 0 < x ∧ x < 446 ∧ let q := 446 ^ 2 + 446 * x + x ^ 2; (446 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (446 - x) ∧ Nat.Prime q) :=
  ⟨7, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_447 :
    ∃ x : ℕ, 0 < x ∧ x < 447 ∧ let q := 447 ^ 2 + 447 * x + x ^ 2; (447 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (447 - x) ∧ Nat.Prime q) :=
  ⟨8, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_448 :
    ∃ x : ℕ, 0 < x ∧ x < 448 ∧ let q := 448 ^ 2 + 448 * x + x ^ 2; (448 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (448 - x) ∧ Nat.Prime q) :=
  ⟨17, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_449 :
    ∃ x : ℕ, 0 < x ∧ x < 449 ∧ let q := 449 ^ 2 + 449 * x + x ^ 2; (449 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (449 - x) ∧ Nat.Prime q) :=
  ⟨6, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_450 :
    ∃ x : ℕ, 0 < x ∧ x < 450 ∧ let q := 450 ^ 2 + 450 * x + x ^ 2; (450 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (450 - x) ∧ Nat.Prime q) :=
  ⟨31, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_451 :
    ∃ x : ℕ, 0 < x ∧ x < 451 ∧ let q := 451 ^ 2 + 451 * x + x ^ 2; (451 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (451 - x) ∧ Nat.Prime q) :=
  ⟨8, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_452 :
    ∃ x : ℕ, 0 < x ∧ x < 452 ∧ let q := 452 ^ 2 + 452 * x + x ^ 2; (452 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (452 - x) ∧ Nat.Prime q) :=
  ⟨19, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_453 :
    ∃ x : ℕ, 0 < x ∧ x < 453 ∧ let q := 453 ^ 2 + 453 * x + x ^ 2; (453 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (453 - x) ∧ Nat.Prime q) :=
  ⟨4, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_454 :
    ∃ x : ℕ, 0 < x ∧ x < 454 ∧ let q := 454 ^ 2 + 454 * x + x ^ 2; (454 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (454 - x) ∧ Nat.Prime q) :=
  ⟨11, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_455 :
    ∃ x : ℕ, 0 < x ∧ x < 455 ∧ let q := 455 ^ 2 + 455 * x + x ^ 2; (455 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (455 - x) ∧ Nat.Prime q) :=
  ⟨16, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_456 :
    ∃ x : ℕ, 0 < x ∧ x < 456 ∧ let q := 456 ^ 2 + 456 * x + x ^ 2; (456 - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (456 - x) ∧ Nat.Prime q) :=
  ⟨7, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩

private theorem block_307_331 (k : ℕ) (hlo : 307 ≤ k) (hhi : k ≤ 331) :
    ∃ x : ℕ, 0 < x ∧ x < k ∧ let q := k ^ 2 + k * x + x ^ 2; (k - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (k - x) ∧ Nat.Prime q) := by
  interval_cases k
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
  · exact exists_326
  · exact exists_327
  · exact exists_328
  · exact exists_329
  · exact exists_330
  · exact exists_331
private theorem block_332_356 (k : ℕ) (hlo : 332 ≤ k) (hhi : k ≤ 356) :
    ∃ x : ℕ, 0 < x ∧ x < k ∧ let q := k ^ 2 + k * x + x ^ 2; (k - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (k - x) ∧ Nat.Prime q) := by
  interval_cases k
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
  · exact exists_351
  · exact exists_352
  · exact exists_353
  · exact exists_354
  · exact exists_355
  · exact exists_356
private theorem block_357_381 (k : ℕ) (hlo : 357 ≤ k) (hhi : k ≤ 381) :
    ∃ x : ℕ, 0 < x ∧ x < k ∧ let q := k ^ 2 + k * x + x ^ 2; (k - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (k - x) ∧ Nat.Prime q) := by
  interval_cases k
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
  · exact exists_376
  · exact exists_377
  · exact exists_378
  · exact exists_379
  · exact exists_380
  · exact exists_381
private theorem block_382_406 (k : ℕ) (hlo : 382 ≤ k) (hhi : k ≤ 406) :
    ∃ x : ℕ, 0 < x ∧ x < k ∧ let q := k ^ 2 + k * x + x ^ 2; (k - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (k - x) ∧ Nat.Prime q) := by
  interval_cases k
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
  · exact exists_401
  · exact exists_402
  · exact exists_403
  · exact exists_404
  · exact exists_405
  · exact exists_406
private theorem block_407_431 (k : ℕ) (hlo : 407 ≤ k) (hhi : k ≤ 431) :
    ∃ x : ℕ, 0 < x ∧ x < k ∧ let q := k ^ 2 + k * x + x ^ 2; (k - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (k - x) ∧ Nat.Prime q) := by
  interval_cases k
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
  · exact exists_426
  · exact exists_427
  · exact exists_428
  · exact exists_429
  · exact exists_430
  · exact exists_431
private theorem block_432_456 (k : ℕ) (hlo : 432 ≤ k) (hhi : k ≤ 456) :
    ∃ x : ℕ, 0 < x ∧ x < k ∧ let q := k ^ 2 + k * x + x ^ 2; (k - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (k - x) ∧ Nat.Prime q) := by
  interval_cases k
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
  · exact exists_451
  · exact exists_452
  · exact exists_453
  · exact exists_454
  · exact exists_455
  · exact exists_456

private theorem of_range (k : ℕ) (hlo : 307 ≤ k) (hN : k ≤ 456) :
    ∃ x : ℕ, 0 < x ∧ x < k ∧ let q := k ^ 2 + k * x + x ^ 2; (k - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (k - x) ∧ Nat.Prime q) := by
  rcases Nat.lt_or_ge k 332 with h332 | h332
  · exact block_307_331 k hlo (Nat.lt_succ_iff.mp h332)
  rcases Nat.lt_or_ge k 357 with h357 | h357
  · exact block_332_356 k h332 (Nat.lt_succ_iff.mp h357)
  rcases Nat.lt_or_ge k 382 with h382 | h382
  · exact block_357_381 k h357 (Nat.lt_succ_iff.mp h382)
  rcases Nat.lt_or_ge k 407 with h407 | h407
  · exact block_382_406 k h382 (Nat.lt_succ_iff.mp h407)
  rcases Nat.lt_or_ge k 432 with h432 | h432
  · exact block_407_431 k h407 (Nat.lt_succ_iff.mp h432)
  exact block_432_456 k h432 hN

def H1 : Prop := ∀ k : ℕ, 306 < k → k ≤ 456 → ∃ x : ℕ, 0 < x ∧ x < k ∧ let q := k ^ 2 + k * x + x ^ 2; (k - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (k - x) ∧ Nat.Prime q)

def H2 : Prop := ∀ k : ℕ, 456 < k → ∃ x : ℕ, 0 < x ∧ x < k ∧ let q := k ^ 2 + k * x + x ^ 2; (k - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨ (Nat.Prime (k - x) ∧ Nat.Prime q)

theorem H1_holds : H1 := by
  intro k hlo hhi
  have hl : 307 ≤ k := by omega
  exact of_range k hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a276825_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 456
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a276825_R1_H2_R1_H1_R1_H2_R1_H2_R1
