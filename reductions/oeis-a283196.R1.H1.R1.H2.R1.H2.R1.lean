import OMAReductions.R_oeis_a283196_R1_H1_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a283196.R1.H1.R1.H2.R1 at n = 450 (cases in [301, 450]). -/

namespace OMA.R_oeis_a283196_R1_H1_R1_H2_R1_H2_R1

private theorem exists_301 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 301 :=
  ⟨(-2 : ℤ), (4 : ℤ), (5 : ℤ), (16 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_302 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 302 :=
  ⟨(-3 : ℤ), (7 : ℤ), (10 : ℤ), (12 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_303 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 303 :=
  ⟨(-5 : ℤ), (11 : ℤ), (11 : ℤ), (6 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_304 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 304 :=
  ⟨(4 : ℤ), (-4 : ℤ), (-4 : ℤ), (16 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_305 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 305 :=
  ⟨(-4 : ℤ), (8 : ℤ), (9 : ℤ), (12 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_306 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 306 :=
  ⟨(-5 : ℤ), (10 : ℤ), (10 : ℤ), (9 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_307 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 307 :=
  ⟨(-1 : ℤ), (11 : ℤ), (11 : ℤ), (8 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_308 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 308 :=
  ⟨(-4 : ℤ), (12 : ℤ), (12 : ℤ), (2 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_309 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 309 :=
  ⟨(-3 : ℤ), (10 : ℤ), (10 : ℤ), (10 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_310 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 310 :=
  ⟨(-5 : ℤ), (10 : ℤ), (11 : ℤ), (8 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_311 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 311 :=
  ⟨(2 : ℤ), (-3 : ℤ), (-3 : ℤ), (17 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_312 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 312 :=
  ⟨(6 : ℤ), (4 : ℤ), (-8 : ℤ), (14 : ℤ), by norm_num, by norm_num, ⟨4, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_313 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 313 :=
  ⟨(-4 : ℤ), (8 : ℤ), (8 : ℤ), (13 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_314 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 314 :=
  ⟨(-3 : ℤ), (6 : ℤ), (10 : ℤ), (13 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_315 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 315 :=
  ⟨(3 : ℤ), (-5 : ℤ), (-5 : ℤ), (16 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_316 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 316 :=
  ⟨(-5 : ℤ), (11 : ℤ), (11 : ℤ), (7 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_317 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 317 :=
  ⟨(2 : ℤ), (0 : ℤ), (12 : ℤ), (13 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_318 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 318 :=
  ⟨(-2 : ℤ), (5 : ℤ), (8 : ℤ), (15 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_319 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 319 :=
  ⟨(-3 : ℤ), (6 : ℤ), (7 : ℤ), (15 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_320 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 320 :=
  ⟨(-4 : ℤ), (12 : ℤ), (12 : ℤ), (4 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_321 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 321 :=
  ⟨(0 : ℤ), (1 : ℤ), (16 : ℤ), (8 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_322 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 322 :=
  ⟨(-5 : ℤ), (10 : ℤ), (14 : ℤ), (1 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_323 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 323 :=
  ⟨(9 : ℤ), (7 : ℤ), (7 : ℤ), (12 : ℤ), by norm_num, by norm_num, ⟨5, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_324 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 324 :=
  ⟨(-4 : ℤ), (8 : ℤ), (12 : ℤ), (10 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_325 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 325 :=
  ⟨(-6 : ℤ), (12 : ℤ), (12 : ℤ), (1 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_326 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 326 :=
  ⟨(0 : ℤ), (1 : ℤ), (1 : ℤ), (18 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_327 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 327 :=
  ⟨(-5 : ℤ), (10 : ℤ), (11 : ℤ), (9 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_328 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 328 :=
  ⟨(-6 : ℤ), (12 : ℤ), (12 : ℤ), (2 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_329 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 329 :=
  ⟨(-4 : ℤ), (12 : ℤ), (12 : ℤ), (5 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_330 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 330 :=
  ⟨(-5 : ℤ), (10 : ℤ), (14 : ℤ), (3 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_331 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 331 :=
  ⟨(-5 : ℤ), (11 : ℤ), (11 : ℤ), (8 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_332 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 332 :=
  ⟨(-3 : ℤ), (7 : ℤ), (7 : ℤ), (15 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_333 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 333 :=
  ⟨(-6 : ℤ), (12 : ℤ), (12 : ℤ), (3 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_334 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 334 :=
  ⟨(-3 : ℤ), (6 : ℤ), (15 : ℤ), (8 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_335 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 335 :=
  ⟨(-3 : ℤ), (10 : ℤ), (15 : ℤ), (1 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_336 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 336 :=
  ⟨(0 : ℤ), (4 : ℤ), (16 : ℤ), (8 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_337 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 337 :=
  ⟨(-5 : ℤ), (10 : ℤ), (14 : ℤ), (4 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_338 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 338 :=
  ⟨(-3 : ℤ), (10 : ℤ), (15 : ℤ), (2 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_339 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 339 :=
  ⟨(4 : ℤ), (-7 : ℤ), (-7 : ℤ), (15 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_340 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 340 :=
  ⟨(-6 : ℤ), (12 : ℤ), (12 : ℤ), (4 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_341 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 341 :=
  ⟨(-4 : ℤ), (9 : ℤ), (12 : ℤ), (10 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_342 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 342 :=
  ⟨(-2 : ℤ), (5 : ℤ), (13 : ℤ), (12 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_343 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 343 :=
  ⟨(-5 : ℤ), (11 : ℤ), (14 : ℤ), (1 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_344 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 344 :=
  ⟨(2 : ℤ), (0 : ℤ), (-4 : ℤ), (18 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_345 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 345 :=
  ⟨(-4 : ℤ), (8 : ℤ), (12 : ℤ), (11 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_346 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 346 :=
  ⟨(-5 : ℤ), (10 : ℤ), (10 : ℤ), (11 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_347 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 347 :=
  ⟨(-4 : ℤ), (9 : ℤ), (9 : ℤ), (13 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_348 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 348 :=
  ⟨(-5 : ℤ), (11 : ℤ), (11 : ℤ), (9 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_349 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 349 :=
  ⟨(-6 : ℤ), (12 : ℤ), (12 : ℤ), (5 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_350 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 350 :=
  ⟨(-6 : ℤ), (12 : ℤ), (13 : ℤ), (1 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_351 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 351 :=
  ⟨(-5 : ℤ), (11 : ℤ), (14 : ℤ), (3 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_352 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 352 :=
  ⟨(4 : ℤ), (-4 : ℤ), (-8 : ℤ), (16 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_353 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 353 :=
  ⟨(-6 : ℤ), (12 : ℤ), (13 : ℤ), (2 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_354 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 354 :=
  ⟨(-3 : ℤ), (7 : ℤ), (10 : ℤ), (14 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_355 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 355 :=
  ⟨(1 : ℤ), (7 : ℤ), (7 : ℤ), (16 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_356 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 356 :=
  ⟨(-1 : ℤ), (3 : ℤ), (11 : ℤ), (15 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_357 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 357 :=
  ⟨(-5 : ℤ), (10 : ℤ), (14 : ℤ), (6 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_358 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 358 :=
  ⟨(-6 : ℤ), (12 : ℤ), (13 : ℤ), (3 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_359 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 359 :=
  ⟨(-3 : ℤ), (10 : ℤ), (15 : ℤ), (5 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_360 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 360 :=
  ⟨(-6 : ℤ), (12 : ℤ), (12 : ℤ), (6 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_361 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 361 :=
  ⟨(0 : ℤ), (0 : ℤ), (0 : ℤ), (19 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_362 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 362 :=
  ⟨(-4 : ℤ), (9 : ℤ), (12 : ℤ), (11 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_363 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 363 :=
  ⟨(-3 : ℤ), (7 : ℤ), (7 : ℤ), (16 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_364 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 364 :=
  ⟨(-3 : ℤ), (7 : ℤ), (15 : ℤ), (9 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_365 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 365 :=
  ⟨(-6 : ℤ), (12 : ℤ), (13 : ℤ), (4 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_366 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 366 :=
  ⟨(5 : ℤ), (-10 : ℤ), (15 : ℤ), (4 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_367 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 367 :=
  ⟨(-5 : ℤ), (10 : ℤ), (11 : ℤ), (11 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_368 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 368 :=
  ⟨(-4 : ℤ), (8 : ℤ), (12 : ℤ), (12 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_369 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 369 :=
  ⟨(-5 : ℤ), (10 : ℤ), (10 : ℤ), (12 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_370 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 370 :=
  ⟨(-5 : ℤ), (10 : ℤ), (14 : ℤ), (7 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_371 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 371 :=
  ⟨(0 : ℤ), (1 : ℤ), (9 : ℤ), (17 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_372 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 372 :=
  ⟨(0 : ℤ), (4 : ℤ), (16 : ℤ), (10 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_373 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 373 :=
  ⟨(-6 : ℤ), (12 : ℤ), (12 : ℤ), (7 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_374 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 374 :=
  ⟨(-6 : ℤ), (12 : ℤ), (13 : ℤ), (5 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_375 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 375 :=
  ⟨(-6 : ℤ), (13 : ℤ), (13 : ℤ), (1 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_376 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 376 :=
  ⟨(10 : ℤ), (-4 : ℤ), (-16 : ℤ), (2 : ℤ), by norm_num, by norm_num, ⟨4, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_377 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 377 :=
  ⟨(-1 : ℤ), (6 : ℤ), (18 : ℤ), (4 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_378 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 378 :=
  ⟨(-6 : ℤ), (13 : ℤ), (13 : ℤ), (2 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_379 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 379 :=
  ⟨(4 : ℤ), (-7 : ℤ), (17 : ℤ), (5 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_380 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 380 :=
  ⟨(-1 : ℤ), (3 : ℤ), (3 : ℤ), (19 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_381 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 381 :=
  ⟨(-2 : ℤ), (8 : ℤ), (13 : ℤ), (12 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_382 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 382 :=
  ⟨(-2 : ℤ), (5 : ℤ), (8 : ℤ), (17 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_383 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 383 :=
  ⟨(-6 : ℤ), (13 : ℤ), (13 : ℤ), (3 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_384 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 384 :=
  ⟨(8 : ℤ), (0 : ℤ), (-16 : ℤ), (8 : ℤ), by norm_num, by norm_num, ⟨4, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_385 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 385 :=
  ⟨(-6 : ℤ), (12 : ℤ), (13 : ℤ), (6 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_386 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 386 :=
  ⟨(-4 : ℤ), (8 : ℤ), (9 : ℤ), (15 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_387 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 387 :=
  ⟨(-4 : ℤ), (9 : ℤ), (17 : ℤ), (1 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_388 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 388 :=
  ⟨(-6 : ℤ), (12 : ℤ), (12 : ℤ), (8 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_389 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 389 :=
  ⟨(2 : ℤ), (-4 : ℤ), (12 : ℤ), (15 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_390 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 390 :=
  ⟨(-6 : ℤ), (13 : ℤ), (13 : ℤ), (4 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_391 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 391 :=
  ⟨(-5 : ℤ), (11 : ℤ), (14 : ℤ), (7 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_392 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 392 :=
  ⟨(2 : ℤ), (12 : ℤ), (12 : ℤ), (10 : ℤ), by norm_num, by norm_num, ⟨4, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_393 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 393 :=
  ⟨(-4 : ℤ), (8 : ℤ), (12 : ℤ), (13 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_394 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 394 :=
  ⟨(-5 : ℤ), (10 : ℤ), (10 : ℤ), (13 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_395 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 395 :=
  ⟨(-4 : ℤ), (9 : ℤ), (17 : ℤ), (3 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_396 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 396 :=
  ⟨(-3 : ℤ), (7 : ℤ), (7 : ℤ), (17 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_397 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 397 :=
  ⟨(-2 : ℤ), (4 : ℤ), (4 : ℤ), (19 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_398 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 398 :=
  ⟨(-6 : ℤ), (12 : ℤ), (13 : ℤ), (7 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_399 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 399 :=
  ⟨(-6 : ℤ), (13 : ℤ), (13 : ℤ), (5 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_400 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 400 :=
  ⟨(-4 : ℤ), (8 : ℤ), (8 : ℤ), (16 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_401 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 401 :=
  ⟨(-3 : ℤ), (6 : ℤ), (10 : ℤ), (16 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_402 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 402 :=
  ⟨(-5 : ℤ), (10 : ℤ), (14 : ℤ), (9 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_403 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 403 :=
  ⟨(-4 : ℤ), (9 : ℤ), (9 : ℤ), (15 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_404 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 404 :=
  ⟨(-4 : ℤ), (12 : ℤ), (12 : ℤ), (10 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_405 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 405 :=
  ⟨(-6 : ℤ), (12 : ℤ), (12 : ℤ), (9 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_406 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 406 :=
  ⟨(-5 : ℤ), (11 : ℤ), (14 : ℤ), (8 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_407 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 407 :=
  ⟨(-1 : ℤ), (3 : ℤ), (6 : ℤ), (19 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_408 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 408 :=
  ⟨(-2 : ℤ), (4 : ℤ), (8 : ℤ), (18 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_409 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 409 :=
  ⟨(-1 : ℤ), (2 : ℤ), (2 : ℤ), (20 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_410 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 410 :=
  ⟨(-6 : ℤ), (13 : ℤ), (13 : ℤ), (6 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_411 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 411 :=
  ⟨(-5 : ℤ), (11 : ℤ), (11 : ℤ), (12 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_412 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 412 :=
  ⟨(-1 : ℤ), (11 : ℤ), (11 : ℤ), (13 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_413 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 413 :=
  ⟨(-6 : ℤ), (12 : ℤ), (13 : ℤ), (8 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_414 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 414 :=
  ⟨(-3 : ℤ), (6 : ℤ), (15 : ℤ), (12 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_415 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 415 :=
  ⟨(-5 : ℤ), (10 : ℤ), (11 : ℤ), (13 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_416 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 416 :=
  ⟨(0 : ℤ), (0 : ℤ), (4 : ℤ), (20 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_417 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 417 :=
  ⟨(-4 : ℤ), (8 : ℤ), (9 : ℤ), (16 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_418 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 418 :=
  ⟨(-5 : ℤ), (14 : ℤ), (14 : ℤ), (1 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_419 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 419 :=
  ⟨(-1 : ℤ), (3 : ℤ), (3 : ℤ), (20 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_420 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 420 :=
  ⟨(-4 : ℤ), (8 : ℤ), (12 : ℤ), (14 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_421 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 421 :=
  ⟨(-5 : ℤ), (10 : ℤ), (10 : ℤ), (14 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_422 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 422 :=
  ⟨(-4 : ℤ), (9 : ℤ), (17 : ℤ), (6 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_423 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 423 :=
  ⟨(-6 : ℤ), (13 : ℤ), (13 : ℤ), (7 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_424 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 424 :=
  ⟨(-6 : ℤ), (12 : ℤ), (12 : ℤ), (10 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_425 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 425 :=
  ⟨(-4 : ℤ), (12 : ℤ), (12 : ℤ), (11 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_426 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 426 :=
  ⟨(-5 : ℤ), (14 : ℤ), (14 : ℤ), (3 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_427 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 427 :=
  ⟨(-3 : ℤ), (7 : ℤ), (15 : ℤ), (12 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_428 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 428 :=
  ⟨(3 : ℤ), (3 : ℤ), (19 : ℤ), (7 : ℤ), by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_429 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 429 :=
  ⟨(-2 : ℤ), (4 : ℤ), (20 : ℤ), (3 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_430 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 430 :=
  ⟨(-6 : ℤ), (12 : ℤ), (13 : ℤ), (9 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_431 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 431 :=
  ⟨(-3 : ℤ), (7 : ℤ), (7 : ℤ), (18 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_432 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 432 :=
  ⟨(0 : ℤ), (4 : ℤ), (4 : ℤ), (20 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_433 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 433 :=
  ⟨(-5 : ℤ), (14 : ℤ), (14 : ℤ), (4 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_434 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 434 :=
  ⟨(-4 : ℤ), (9 : ℤ), (9 : ℤ), (16 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_435 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 435 :=
  ⟨(-4 : ℤ), (9 : ℤ), (17 : ℤ), (7 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_436 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 436 :=
  ⟨(-5 : ℤ), (11 : ℤ), (11 : ℤ), (13 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_437 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 437 :=
  ⟨(-6 : ℤ), (12 : ℤ), (16 : ℤ), (1 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_438 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 438 :=
  ⟨(-6 : ℤ), (13 : ℤ), (13 : ℤ), (8 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_439 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 439 :=
  ⟨(-3 : ℤ), (6 : ℤ), (15 : ℤ), (13 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_440 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 440 :=
  ⟨(-6 : ℤ), (12 : ℤ), (16 : ℤ), (2 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_441 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 441 :=
  ⟨(-1 : ℤ), (2 : ℤ), (6 : ℤ), (20 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_442 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 442 :=
  ⟨(-7 : ℤ), (14 : ℤ), (14 : ℤ), (1 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_443 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 443 :=
  ⟨(0 : ℤ), (1 : ℤ), (1 : ℤ), (21 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_444 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 444 :=
  ⟨(1 : ℤ), (-1 : ℤ), (-1 : ℤ), (21 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_445 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 445 :=
  ⟨(-7 : ℤ), (14 : ℤ), (14 : ℤ), (2 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
private theorem exists_446 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 446 :=
  ⟨(-1 : ℤ), (3 : ℤ), (6 : ℤ), (20 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_447 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 447 :=
  ⟨(-3 : ℤ), (7 : ℤ), (10 : ℤ), (17 : ℤ), by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_448 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 448 :=
  ⟨(-4 : ℤ), (12 : ℤ), (12 : ℤ), (12 : ℤ), by norm_num, by norm_num, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_449 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 449 :=
  ⟨(-6 : ℤ), (12 : ℤ), (13 : ℤ), (10 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_450 : ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 450 :=
  ⟨(-7 : ℤ), (14 : ℤ), (14 : ℤ), (3 : ℤ), by norm_num, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩

private theorem block_301_325 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 325) :
    ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n := by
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
    ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n := by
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
    ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n := by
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
    ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n := by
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
    ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n := by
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
    ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n := by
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
    ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n := by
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

def H1 : Prop := ∀ n : ℕ, 300 < n → n ≤ 450 → ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n

def H2 : Prop := ∀ n : ℕ, 450 < n → ∃ x y z w : ℤ, 0 < w ∧ |y| ≤ |z| ∧ IsSquare (2 * x + y) ∧ IsSquare (2 * x + z) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 301 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a283196_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 450
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a283196_R1_H1_R1_H2_R1_H2_R1
