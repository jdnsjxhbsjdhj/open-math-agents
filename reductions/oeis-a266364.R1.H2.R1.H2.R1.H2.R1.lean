import OMAReductions.R_oeis_a266364_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a266364.R1.H2.R1.H2.R1 at n = 450 (cases in [301, 450]). -/

namespace OMA.R_oeis_a266364_R1_H2_R1_H2_R1_H2_R1

private theorem exists_301 (hpos : 0 < 301) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 301)) (h69984 : 301 % 69984 ≠ 0) (h8 : 301 % 8 ≠ 0) (h26 : 301 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(301:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨30, 7, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_302 (hpos : 0 < 302) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 302)) (h69984 : 302 % 69984 ≠ 0) (h8 : 302 % 8 ≠ 0) (h26 : 302 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(302:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨50, 13, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_303 (hpos : 0 < 303) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 303)) (h69984 : 303 % 69984 ≠ 0) (h8 : 303 % 8 ≠ 0) (h26 : 303 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(303:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨40, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_304 (hpos : 0 < 304) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 304)) (h69984 : 304 % 69984 ≠ 0) (h8 : 304 % 8 ≠ 0) (h26 : 304 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(304:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_305 (hpos : 0 < 305) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 305)) (h69984 : 305 % 69984 ≠ 0) (h8 : 305 % 8 ≠ 0) (h26 : 305 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(305:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨25, 4, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_306 (hpos : 0 < 306) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 306)) (h69984 : 306 % 69984 ≠ 0) (h8 : 306 % 8 ≠ 0) (h26 : 306 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(306:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨325, 7, 18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_307 (hpos : 0 < 307) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 307)) (h69984 : 307 % 69984 ≠ 0) (h8 : 307 % 8 ≠ 0) (h26 : 307 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(307:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h26
private theorem exists_308 (hpos : 0 < 308) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 308)) (h69984 : 308 % 69984 ≠ 0) (h8 : 308 % 8 ≠ 0) (h26 : 308 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(308:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨46, 8, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_309 (hpos : 0 < 309) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 309)) (h69984 : 309 % 69984 ≠ 0) (h8 : 309 % 8 ≠ 0) (h26 : 309 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(309:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨31, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_310 (hpos : 0 < 310) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 310)) (h69984 : 310 % 69984 ≠ 0) (h8 : 310 % 8 ≠ 0) (h26 : 310 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(310:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨282, 37, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_311 (hpos : 0 < 311) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 311)) (h69984 : 311 % 69984 ≠ 0) (h8 : 311 % 8 ≠ 0) (h26 : 311 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(311:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨20, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_312 (hpos : 0 < 312) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 312)) (h69984 : 312 % 69984 ≠ 0) (h8 : 312 % 8 ≠ 0) (h26 : 312 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(312:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_313 (hpos : 0 < 313) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 313)) (h69984 : 313 % 69984 ≠ 0) (h8 : 313 % 8 ≠ 0) (h26 : 313 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(313:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨29, 8, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_314 (hpos : 0 < 314) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 314)) (h69984 : 314 % 69984 ≠ 0) (h8 : 314 % 8 ≠ 0) (h26 : 314 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(314:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨56, 13, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_315 (hpos : 0 < 315) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 315)) (h69984 : 315 % 69984 ≠ 0) (h8 : 315 % 8 ≠ 0) (h26 : 315 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(315:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨18, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_316 (hpos : 0 < 316) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 316)) (h69984 : 316 % 69984 ≠ 0) (h8 : 316 % 8 ≠ 0) (h26 : 316 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(316:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨66, 14, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_317 (hpos : 0 < 317) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 317)) (h69984 : 317 % 69984 ≠ 0) (h8 : 317 % 8 ≠ 0) (h26 : 317 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(317:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨26, 7, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_318 (hpos : 0 < 318) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 318)) (h69984 : 318 % 69984 ≠ 0) (h8 : 318 % 8 ≠ 0) (h26 : 318 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(318:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨19, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_319 (hpos : 0 < 319) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 319)) (h69984 : 319 % 69984 ≠ 0) (h8 : 319 % 8 ≠ 0) (h26 : 319 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(319:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨24, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_320 (hpos : 0 < 320) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 320)) (h69984 : 320 % 69984 ≠ 0) (h8 : 320 % 8 ≠ 0) (h26 : 320 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(320:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_321 (hpos : 0 < 321) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 321)) (h69984 : 321 % 69984 ≠ 0) (h8 : 321 % 8 ≠ 0) (h26 : 321 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(321:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨33, 8, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_322 (hpos : 0 < 322) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 322)) (h69984 : 322 % 69984 ≠ 0) (h8 : 322 % 8 ≠ 0) (h26 : 322 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(322:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨18, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_323 (hpos : 0 < 323) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 323)) (h69984 : 323 % 69984 ≠ 0) (h8 : 323 % 8 ≠ 0) (h26 : 323 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(323:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨23, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_324 (hpos : 0 < 324) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 324)) (h69984 : 324 % 69984 ≠ 0) (h8 : 324 % 8 ≠ 0) (h26 : 324 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(324:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨226, 36, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_325 (hpos : 0 < 325) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 325)) (h69984 : 325 % 69984 ≠ 0) (h8 : 325 % 8 ≠ 0) (h26 : 325 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(325:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨163, 27, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_326 (hpos : 0 < 326) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 326)) (h69984 : 326 % 69984 ≠ 0) (h8 : 326 % 8 ≠ 0) (h26 : 326 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(326:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨226, 5, 15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_327 (hpos : 0 < 327) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 327)) (h69984 : 327 % 69984 ≠ 0) (h8 : 327 % 8 ≠ 0) (h26 : 327 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(327:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨41, 9, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_328 (hpos : 0 < 328) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 328)) (h69984 : 328 % 69984 ≠ 0) (h8 : 328 % 8 ≠ 0) (h26 : 328 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(328:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_329 (hpos : 0 < 329) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 329)) (h69984 : 329 % 69984 ≠ 0) (h8 : 329 % 8 ≠ 0) (h26 : 329 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(329:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨67, 4, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_330 (hpos : 0 < 330) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 330)) (h69984 : 330 % 69984 ≠ 0) (h8 : 330 % 8 ≠ 0) (h26 : 330 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(330:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨61, 15, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_331 (hpos : 0 < 331) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 331)) (h69984 : 331 % 69984 ≠ 0) (h8 : 331 % 8 ≠ 0) (h26 : 331 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(331:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨74, 14, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_332 (hpos : 0 < 332) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 332)) (h69984 : 332 % 69984 ≠ 0) (h8 : 332 % 8 ≠ 0) (h26 : 332 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(332:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨26, 7, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_333 (hpos : 0 < 333) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 333)) (h69984 : 333 % 69984 ≠ 0) (h8 : 333 % 8 ≠ 0) (h26 : 333 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(333:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h26
private theorem exists_334 (hpos : 0 < 334) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 334)) (h69984 : 334 % 69984 ≠ 0) (h8 : 334 % 8 ≠ 0) (h26 : 334 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(334:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨41, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_335 (hpos : 0 < 335) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 335)) (h69984 : 335 % 69984 ≠ 0) (h8 : 335 % 8 ≠ 0) (h26 : 335 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(335:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨20, 4, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_336 (hpos : 0 < 336) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 336)) (h69984 : 336 % 69984 ≠ 0) (h8 : 336 % 8 ≠ 0) (h26 : 336 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(336:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_337 (hpos : 0 < 337) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 337)) (h69984 : 337 % 69984 ≠ 0) (h8 : 337 % 8 ≠ 0) (h26 : 337 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(337:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨19, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_338 (hpos : 0 < 338) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 338)) (h69984 : 338 % 69984 ≠ 0) (h8 : 338 % 8 ≠ 0) (h26 : 338 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(338:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨63, 15, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_339 (hpos : 0 < 339) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 339)) (h69984 : 339 % 69984 ≠ 0) (h8 : 339 % 8 ≠ 0) (h26 : 339 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(339:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨22, 4, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_340 (hpos : 0 < 340) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 340)) (h69984 : 340 % 69984 ≠ 0) (h8 : 340 % 8 ≠ 0) (h26 : 340 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(340:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨58, 12, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_341 (hpos : 0 < 341) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 341)) (h69984 : 341 % 69984 ≠ 0) (h8 : 341 % 8 ≠ 0) (h26 : 341 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(341:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨2227, 43, 47, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_342 (hpos : 0 < 342) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 342)) (h69984 : 342 % 69984 ≠ 0) (h8 : 342 % 8 ≠ 0) (h26 : 342 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(342:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨25, 3, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343 (hpos : 0 < 343) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 343)) (h69984 : 343 % 69984 ≠ 0) (h8 : 343 % 8 ≠ 0) (h26 : 343 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(343:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨22, 5, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_344 (hpos : 0 < 344) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 344)) (h69984 : 344 % 69984 ≠ 0) (h8 : 344 % 8 ≠ 0) (h26 : 344 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(344:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_345 (hpos : 0 < 345) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 345)) (h69984 : 345 % 69984 ≠ 0) (h8 : 345 % 8 ≠ 0) (h26 : 345 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(345:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨61, 15, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_346 (hpos : 0 < 346) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 346)) (h69984 : 346 % 69984 ≠ 0) (h8 : 346 % 8 ≠ 0) (h26 : 346 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(346:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨34, 9, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_347 (hpos : 0 < 347) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 347)) (h69984 : 347 % 69984 ≠ 0) (h8 : 347 % 8 ≠ 0) (h26 : 347 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(347:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨112, 13, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_348 (hpos : 0 < 348) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 348)) (h69984 : 348 % 69984 ≠ 0) (h8 : 348 % 8 ≠ 0) (h26 : 348 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(348:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨27, 5, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_349 (hpos : 0 < 349) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 349)) (h69984 : 349 % 69984 ≠ 0) (h8 : 349 % 8 ≠ 0) (h26 : 349 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(349:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨41, 11, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_350 (hpos : 0 < 350) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 350)) (h69984 : 350 % 69984 ≠ 0) (h8 : 350 % 8 ≠ 0) (h26 : 350 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(350:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨85, 19, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_351 (hpos : 0 < 351) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 351)) (h69984 : 351 % 69984 ≠ 0) (h8 : 351 % 8 ≠ 0) (h26 : 351 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(351:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨52, 12, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_352 (hpos : 0 < 352) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 352)) (h69984 : 352 % 69984 ≠ 0) (h8 : 352 % 8 ≠ 0) (h26 : 352 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(352:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_353 (hpos : 0 < 353) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 353)) (h69984 : 353 % 69984 ≠ 0) (h8 : 353 % 8 ≠ 0) (h26 : 353 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(353:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨37, 10, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_354 (hpos : 0 < 354) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 354)) (h69984 : 354 % 69984 ≠ 0) (h8 : 354 % 8 ≠ 0) (h26 : 354 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(354:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨651, 71, 16, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_355 (hpos : 0 < 355) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 355)) (h69984 : 355 % 69984 ≠ 0) (h8 : 355 % 8 ≠ 0) (h26 : 355 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(355:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨182, 32, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_356 (hpos : 0 < 356) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 356)) (h69984 : 356 % 69984 ≠ 0) (h8 : 356 % 8 ≠ 0) (h26 : 356 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(356:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨26, 4, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_357 (hpos : 0 < 357) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 357)) (h69984 : 357 % 69984 ≠ 0) (h8 : 357 % 8 ≠ 0) (h26 : 357 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(357:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨20, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_358 (hpos : 0 < 358) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 358)) (h69984 : 358 % 69984 ≠ 0) (h8 : 358 % 8 ≠ 0) (h26 : 358 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(358:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨22, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_359 (hpos : 0 < 359) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 359)) (h69984 : 359 % 69984 ≠ 0) (h8 : 359 % 8 ≠ 0) (h26 : 359 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(359:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h26
private theorem exists_360 (hpos : 0 < 360) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 360)) (h69984 : 360 % 69984 ≠ 0) (h8 : 360 % 8 ≠ 0) (h26 : 360 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(360:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_361 (hpos : 0 < 361) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 361)) (h69984 : 361 % 69984 ≠ 0) (h8 : 361 % 8 ≠ 0) (h26 : 361 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(361:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨21, 4, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_362 (hpos : 0 < 362) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 362)) (h69984 : 362 % 69984 ≠ 0) (h8 : 362 % 8 ≠ 0) (h26 : 362 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(362:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨31, 7, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_363 (hpos : 0 < 363) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 363)) (h69984 : 363 % 69984 ≠ 0) (h8 : 363 % 8 ≠ 0) (h26 : 363 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(363:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨38, 10, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_364 (hpos : 0 < 364) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 364)) (h69984 : 364 % 69984 ≠ 0) (h8 : 364 % 8 ≠ 0) (h26 : 364 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(364:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨58, 14, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_365 (hpos : 0 < 365) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 365)) (h69984 : 365 % 69984 ≠ 0) (h8 : 365 % 8 ≠ 0) (h26 : 365 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(365:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨85, 19, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_366 (hpos : 0 < 366) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 366)) (h69984 : 366 % 69984 ≠ 0) (h8 : 366 % 8 ≠ 0) (h26 : 366 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(366:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨67, 3, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_367 (hpos : 0 < 367) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 367)) (h69984 : 367 % 69984 ≠ 0) (h8 : 367 % 8 ≠ 0) (h26 : 367 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(367:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨884, 92, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_368 (hpos : 0 < 368) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 368)) (h69984 : 368 % 69984 ≠ 0) (h8 : 368 % 8 ≠ 0) (h26 : 368 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(368:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_369 (hpos : 0 < 369) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 369)) (h69984 : 369 % 69984 ≠ 0) (h8 : 369 % 8 ≠ 0) (h26 : 369 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(369:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨29, 6, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_370 (hpos : 0 < 370) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 370)) (h69984 : 370 % 69984 ≠ 0) (h8 : 370 % 8 ≠ 0) (h26 : 370 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(370:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨24, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_371 (hpos : 0 < 371) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 371)) (h69984 : 371 % 69984 ≠ 0) (h8 : 371 % 8 ≠ 0) (h26 : 371 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(371:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨388, 53, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_372 (hpos : 0 < 372) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 372)) (h69984 : 372 % 69984 ≠ 0) (h8 : 372 % 8 ≠ 0) (h26 : 372 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(372:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨20, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_373 (hpos : 0 < 373) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 373)) (h69984 : 373 % 69984 ≠ 0) (h8 : 373 % 8 ≠ 0) (h26 : 373 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(373:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨208, 35, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_374 (hpos : 0 < 374) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 374)) (h69984 : 374 % 69984 ≠ 0) (h8 : 374 % 8 ≠ 0) (h26 : 374 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(374:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨385, 35, 18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_375 (hpos : 0 < 375) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 375)) (h69984 : 375 % 69984 ≠ 0) (h8 : 375 % 8 ≠ 0) (h26 : 375 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(375:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨525, 65, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_376 (hpos : 0 < 376) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 376)) (h69984 : 376 % 69984 ≠ 0) (h8 : 376 % 8 ≠ 0) (h26 : 376 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(376:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_377 (hpos : 0 < 377) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 377)) (h69984 : 377 % 69984 ≠ 0) (h8 : 377 % 8 ≠ 0) (h26 : 377 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(377:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨41, 2, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_378 (hpos : 0 < 378) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 378)) (h69984 : 378 % 69984 ≠ 0) (h8 : 378 % 8 ≠ 0) (h26 : 378 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(378:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨129, 23, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_379 (hpos : 0 < 379) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 379)) (h69984 : 379 % 69984 ≠ 0) (h8 : 379 % 8 ≠ 0) (h26 : 379 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(379:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨26, 6, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_380 (hpos : 0 < 380) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 380)) (h69984 : 380 % 69984 ≠ 0) (h8 : 380 % 8 ≠ 0) (h26 : 380 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(380:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨74, 10, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_381 (hpos : 0 < 381) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 381)) (h69984 : 381 % 69984 ≠ 0) (h8 : 381 % 8 ≠ 0) (h26 : 381 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(381:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨53, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_382 (hpos : 0 < 382) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 382)) (h69984 : 382 % 69984 ≠ 0) (h8 : 382 % 8 ≠ 0) (h26 : 382 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(382:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨184, 17, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_383 (hpos : 0 < 383) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 383)) (h69984 : 383 % 69984 ≠ 0) (h8 : 383 % 8 ≠ 0) (h26 : 383 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(383:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨20, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_384 (hpos : 0 < 384) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 384)) (h69984 : 384 % 69984 ≠ 0) (h8 : 384 % 8 ≠ 0) (h26 : 384 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(384:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_385 (hpos : 0 < 385) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 385)) (h69984 : 385 % 69984 ≠ 0) (h8 : 385 % 8 ≠ 0) (h26 : 385 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(385:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h26
private theorem exists_386 (hpos : 0 < 386) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 386)) (h69984 : 386 % 69984 ≠ 0) (h8 : 386 % 8 ≠ 0) (h26 : 386 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(386:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨45, 7, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_387 (hpos : 0 < 387) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 387)) (h69984 : 387 % 69984 ≠ 0) (h8 : 387 % 8 ≠ 0) (h26 : 387 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(387:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨30, 8, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_388 (hpos : 0 < 388) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 388)) (h69984 : 388 % 69984 ≠ 0) (h8 : 388 % 8 ≠ 0) (h26 : 388 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(388:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨23, 5, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_389 (hpos : 0 < 389) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 389)) (h69984 : 389 % 69984 ≠ 0) (h8 : 389 % 8 ≠ 0) (h26 : 389 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(389:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨91, 11, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_390 (hpos : 0 < 390) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 390)) (h69984 : 390 % 69984 ≠ 0) (h8 : 390 % 8 ≠ 0) (h26 : 390 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(390:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨54, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_391 (hpos : 0 < 391) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 391)) (h69984 : 391 % 69984 ≠ 0) (h8 : 391 % 8 ≠ 0) (h26 : 391 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(391:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨20, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_392 (hpos : 0 < 392) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 392)) (h69984 : 392 % 69984 ≠ 0) (h8 : 392 % 8 ≠ 0) (h26 : 392 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(392:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_393 (hpos : 0 < 393) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 393)) (h69984 : 393 % 69984 ≠ 0) (h8 : 393 % 8 ≠ 0) (h26 : 393 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(393:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨25, 6, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_394 (hpos : 0 < 394) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 394)) (h69984 : 394 % 69984 ≠ 0) (h8 : 394 % 8 ≠ 0) (h26 : 394 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(394:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨247, 39, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_395 (hpos : 0 < 395) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 395)) (h69984 : 395 % 69984 ≠ 0) (h8 : 395 % 8 ≠ 0) (h26 : 395 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(395:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨22, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_396 (hpos : 0 < 396) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 396)) (h69984 : 396 % 69984 ≠ 0) (h8 : 396 % 8 ≠ 0) (h26 : 396 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(396:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨102, 2, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_397 (hpos : 0 < 397) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 397)) (h69984 : 397 % 69984 ≠ 0) (h8 : 397 % 8 ≠ 0) (h26 : 397 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(397:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨602, 71, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_398 (hpos : 0 < 398) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 398)) (h69984 : 398 % 69984 ≠ 0) (h8 : 398 % 8 ≠ 0) (h26 : 398 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(398:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨20, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_399 (hpos : 0 < 399) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 399)) (h69984 : 399 % 69984 ≠ 0) (h8 : 399 % 8 ≠ 0) (h26 : 399 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(399:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨353, 49, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_400 (hpos : 0 < 400) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 400)) (h69984 : 400 % 69984 ≠ 0) (h8 : 400 % 8 ≠ 0) (h26 : 400 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(400:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_401 (hpos : 0 < 401) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 401)) (h69984 : 401 % 69984 ≠ 0) (h8 : 401 % 8 ≠ 0) (h26 : 401 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(401:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨37, 7, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_402 (hpos : 0 < 402) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 402)) (h69984 : 402 % 69984 ≠ 0) (h8 : 402 % 8 ≠ 0) (h26 : 402 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(402:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨22, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_403 (hpos : 0 < 403) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 403)) (h69984 : 403 % 69984 ≠ 0) (h8 : 403 % 8 ≠ 0) (h26 : 403 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(403:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨23, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_404 (hpos : 0 < 404) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 404)) (h69984 : 404 % 69984 ≠ 0) (h8 : 404 % 8 ≠ 0) (h26 : 404 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(404:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨22, 4, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_405 (hpos : 0 < 405) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 405)) (h69984 : 405 % 69984 ≠ 0) (h8 : 405 % 8 ≠ 0) (h26 : 405 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(405:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨661, 75, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_406 (hpos : 0 < 406) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 406)) (h69984 : 406 % 69984 ≠ 0) (h8 : 406 % 8 ≠ 0) (h26 : 406 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(406:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨34, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_407 (hpos : 0 < 407) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 407)) (h69984 : 407 % 69984 ≠ 0) (h8 : 407 % 8 ≠ 0) (h26 : 407 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(407:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨53, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_408 (hpos : 0 < 408) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 408)) (h69984 : 408 % 69984 ≠ 0) (h8 : 408 % 8 ≠ 0) (h26 : 408 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(408:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_409 (hpos : 0 < 409) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 409)) (h69984 : 409 % 69984 ≠ 0) (h8 : 409 % 8 ≠ 0) (h26 : 409 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(409:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨27, 4, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_410 (hpos : 0 < 410) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 410)) (h69984 : 410 % 69984 ≠ 0) (h8 : 410 % 8 ≠ 0) (h26 : 410 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(410:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨42, 9, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_411 (hpos : 0 < 411) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 411)) (h69984 : 411 % 69984 ≠ 0) (h8 : 411 % 8 ≠ 0) (h26 : 411 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(411:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h26
private theorem exists_412 (hpos : 0 < 412) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 412)) (h69984 : 412 % 69984 ≠ 0) (h8 : 412 % 8 ≠ 0) (h26 : 412 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(412:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨26, 2, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_413 (hpos : 0 < 413) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 413)) (h69984 : 413 % 69984 ≠ 0) (h8 : 413 % 8 ≠ 0) (h26 : 413 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(413:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨21, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_414 (hpos : 0 < 414) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 414)) (h69984 : 414 % 69984 ≠ 0) (h8 : 414 % 8 ≠ 0) (h26 : 414 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(414:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨1594, 61, 39, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_415 (hpos : 0 < 415) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 415)) (h69984 : 415 % 69984 ≠ 0) (h8 : 415 % 8 ≠ 0) (h26 : 415 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(415:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨35, 9, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_416 (hpos : 0 < 416) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 416)) (h69984 : 416 % 69984 ≠ 0) (h8 : 416 % 8 ≠ 0) (h26 : 416 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(416:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_417 (hpos : 0 < 417) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 417)) (h69984 : 417 % 69984 ≠ 0) (h8 : 417 % 8 ≠ 0) (h26 : 417 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(417:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨21, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_418 (hpos : 0 < 418) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 418)) (h69984 : 418 % 69984 ≠ 0) (h8 : 418 % 8 ≠ 0) (h26 : 418 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(418:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨453, 55, 14, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_419 (hpos : 0 < 419) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 419)) (h69984 : 419 % 69984 ≠ 0) (h8 : 419 % 8 ≠ 0) (h26 : 419 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(419:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨22, 4, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_420 (hpos : 0 < 420) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 420)) (h69984 : 420 % 69984 ≠ 0) (h8 : 420 % 8 ≠ 0) (h26 : 420 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(420:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨1227, 77, 32, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_421 (hpos : 0 < 421) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 421)) (h69984 : 421 % 69984 ≠ 0) (h8 : 421 % 8 ≠ 0) (h26 : 421 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(421:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨23, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_422 (hpos : 0 < 422) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 422)) (h69984 : 422 % 69984 ≠ 0) (h8 : 422 % 8 ≠ 0) (h26 : 422 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(422:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨226, 37, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_423 (hpos : 0 < 423) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 423)) (h69984 : 423 % 69984 ≠ 0) (h8 : 423 % 8 ≠ 0) (h26 : 423 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(423:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨127, 25, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_424 (hpos : 0 < 424) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 424)) (h69984 : 424 % 69984 ≠ 0) (h8 : 424 % 8 ≠ 0) (h26 : 424 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(424:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_425 (hpos : 0 < 425) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 425)) (h69984 : 425 % 69984 ≠ 0) (h8 : 425 % 8 ≠ 0) (h26 : 425 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(425:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨28, 7, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_426 (hpos : 0 < 426) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 426)) (h69984 : 426 % 69984 ≠ 0) (h8 : 426 % 8 ≠ 0) (h26 : 426 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(426:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨34, 9, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_427 (hpos : 0 < 427) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 427)) (h69984 : 427 % 69984 ≠ 0) (h8 : 427 % 8 ≠ 0) (h26 : 427 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(427:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨57, 13, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_428 (hpos : 0 < 428) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 428)) (h69984 : 428 % 69984 ≠ 0) (h8 : 428 % 8 ≠ 0) (h26 : 428 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(428:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨30, 6, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_429 (hpos : 0 < 429) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 429)) (h69984 : 429 % 69984 ≠ 0) (h8 : 429 % 8 ≠ 0) (h26 : 429 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(429:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨410, 55, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_430 (hpos : 0 < 430) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 430)) (h69984 : 430 % 69984 ≠ 0) (h8 : 430 % 8 ≠ 0) (h26 : 430 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(430:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨88, 17, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_431 (hpos : 0 < 431) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 431)) (h69984 : 431 % 69984 ≠ 0) (h8 : 431 % 8 ≠ 0) (h26 : 431 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(431:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨24, 4, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_432 (hpos : 0 < 432) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 432)) (h69984 : 432 % 69984 ≠ 0) (h8 : 432 % 8 ≠ 0) (h26 : 432 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(432:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_433 (hpos : 0 < 433) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 433)) (h69984 : 433 % 69984 ≠ 0) (h8 : 433 % 8 ≠ 0) (h26 : 433 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(433:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨31, 8, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_434 (hpos : 0 < 434) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 434)) (h69984 : 434 % 69984 ≠ 0) (h8 : 434 % 8 ≠ 0) (h26 : 434 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(434:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨156, 21, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_435 (hpos : 0 < 435) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 435)) (h69984 : 435 % 69984 ≠ 0) (h8 : 435 % 8 ≠ 0) (h26 : 435 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(435:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨24, 5, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_436 (hpos : 0 < 436) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 436)) (h69984 : 436 % 69984 ≠ 0) (h8 : 436 % 8 ≠ 0) (h26 : 436 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(436:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨509, 29, 22, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_437 (hpos : 0 < 437) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 437)) (h69984 : 437 % 69984 ≠ 0) (h8 : 437 % 8 ≠ 0) (h26 : 437 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(437:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h26
private theorem exists_438 (hpos : 0 < 438) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 438)) (h69984 : 438 % 69984 ≠ 0) (h8 : 438 % 8 ≠ 0) (h26 : 438 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(438:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨45, 11, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_439 (hpos : 0 < 439) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 439)) (h69984 : 439 % 69984 ≠ 0) (h8 : 439 % 8 ≠ 0) (h26 : 439 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(439:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨21, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_440 (hpos : 0 < 440) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 440)) (h69984 : 440 % 69984 ≠ 0) (h8 : 440 % 8 ≠ 0) (h26 : 440 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(440:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_441 (hpos : 0 < 441) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 441)) (h69984 : 441 % 69984 ≠ 0) (h8 : 441 % 8 ≠ 0) (h26 : 441 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(441:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨22, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_442 (hpos : 0 < 442) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 442)) (h69984 : 442 % 69984 ≠ 0) (h8 : 442 % 8 ≠ 0) (h26 : 442 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(442:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨492, 61, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_443 (hpos : 0 < 443) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 443)) (h69984 : 443 % 69984 ≠ 0) (h8 : 443 % 8 ≠ 0) (h26 : 443 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(443:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨38, 10, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_444 (hpos : 0 < 444) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 444)) (h69984 : 444 % 69984 ≠ 0) (h8 : 444 % 8 ≠ 0) (h26 : 444 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(444:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨26, 6, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_445 (hpos : 0 < 445) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 445)) (h69984 : 445 % 69984 ≠ 0) (h8 : 445 % 8 ≠ 0) (h26 : 445 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(445:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨49, 11, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_446 (hpos : 0 < 446) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 446)) (h69984 : 446 % 69984 ≠ 0) (h8 : 446 % 8 ≠ 0) (h26 : 446 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(446:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨27, 3, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_447 (hpos : 0 < 447) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 447)) (h69984 : 447 % 69984 ≠ 0) (h8 : 447 % 8 ≠ 0) (h26 : 447 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(447:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨23, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_448 (hpos : 0 < 448) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 448)) (h69984 : 448 % 69984 ≠ 0) (h8 : 448 % 8 ≠ 0) (h26 : 448 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(448:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h8
private theorem exists_449 (hpos : 0 < 449) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 449)) (h69984 : 449 % 69984 ≠ 0) (h8 : 449 % 8 ≠ 0) (h26 : 449 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(449:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨23, 4, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_450 (hpos : 0 < 450) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 450)) (h69984 : 450 % 69984 ≠ 0) (h8 : 450 % 8 ≠ 0) (h26 : 450 % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(450:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨24, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_301_325 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 325) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 8 ≠ 0) (h4 : n % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_301 h0 h1 h2 h3 h4
  · exact exists_302 h0 h1 h2 h3 h4
  · exact exists_303 h0 h1 h2 h3 h4
  · exact exists_304 h0 h1 h2 h3 h4
  · exact exists_305 h0 h1 h2 h3 h4
  · exact exists_306 h0 h1 h2 h3 h4
  · exact exists_307 h0 h1 h2 h3 h4
  · exact exists_308 h0 h1 h2 h3 h4
  · exact exists_309 h0 h1 h2 h3 h4
  · exact exists_310 h0 h1 h2 h3 h4
  · exact exists_311 h0 h1 h2 h3 h4
  · exact exists_312 h0 h1 h2 h3 h4
  · exact exists_313 h0 h1 h2 h3 h4
  · exact exists_314 h0 h1 h2 h3 h4
  · exact exists_315 h0 h1 h2 h3 h4
  · exact exists_316 h0 h1 h2 h3 h4
  · exact exists_317 h0 h1 h2 h3 h4
  · exact exists_318 h0 h1 h2 h3 h4
  · exact exists_319 h0 h1 h2 h3 h4
  · exact exists_320 h0 h1 h2 h3 h4
  · exact exists_321 h0 h1 h2 h3 h4
  · exact exists_322 h0 h1 h2 h3 h4
  · exact exists_323 h0 h1 h2 h3 h4
  · exact exists_324 h0 h1 h2 h3 h4
  · exact exists_325 h0 h1 h2 h3 h4
private theorem block_326_350 (n : ℕ) (hlo : 326 ≤ n) (hhi : n ≤ 350) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 8 ≠ 0) (h4 : n % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_326 h0 h1 h2 h3 h4
  · exact exists_327 h0 h1 h2 h3 h4
  · exact exists_328 h0 h1 h2 h3 h4
  · exact exists_329 h0 h1 h2 h3 h4
  · exact exists_330 h0 h1 h2 h3 h4
  · exact exists_331 h0 h1 h2 h3 h4
  · exact exists_332 h0 h1 h2 h3 h4
  · exact exists_333 h0 h1 h2 h3 h4
  · exact exists_334 h0 h1 h2 h3 h4
  · exact exists_335 h0 h1 h2 h3 h4
  · exact exists_336 h0 h1 h2 h3 h4
  · exact exists_337 h0 h1 h2 h3 h4
  · exact exists_338 h0 h1 h2 h3 h4
  · exact exists_339 h0 h1 h2 h3 h4
  · exact exists_340 h0 h1 h2 h3 h4
  · exact exists_341 h0 h1 h2 h3 h4
  · exact exists_342 h0 h1 h2 h3 h4
  · exact exists_343 h0 h1 h2 h3 h4
  · exact exists_344 h0 h1 h2 h3 h4
  · exact exists_345 h0 h1 h2 h3 h4
  · exact exists_346 h0 h1 h2 h3 h4
  · exact exists_347 h0 h1 h2 h3 h4
  · exact exists_348 h0 h1 h2 h3 h4
  · exact exists_349 h0 h1 h2 h3 h4
  · exact exists_350 h0 h1 h2 h3 h4
private theorem block_351_375 (n : ℕ) (hlo : 351 ≤ n) (hhi : n ≤ 375) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 8 ≠ 0) (h4 : n % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_351 h0 h1 h2 h3 h4
  · exact exists_352 h0 h1 h2 h3 h4
  · exact exists_353 h0 h1 h2 h3 h4
  · exact exists_354 h0 h1 h2 h3 h4
  · exact exists_355 h0 h1 h2 h3 h4
  · exact exists_356 h0 h1 h2 h3 h4
  · exact exists_357 h0 h1 h2 h3 h4
  · exact exists_358 h0 h1 h2 h3 h4
  · exact exists_359 h0 h1 h2 h3 h4
  · exact exists_360 h0 h1 h2 h3 h4
  · exact exists_361 h0 h1 h2 h3 h4
  · exact exists_362 h0 h1 h2 h3 h4
  · exact exists_363 h0 h1 h2 h3 h4
  · exact exists_364 h0 h1 h2 h3 h4
  · exact exists_365 h0 h1 h2 h3 h4
  · exact exists_366 h0 h1 h2 h3 h4
  · exact exists_367 h0 h1 h2 h3 h4
  · exact exists_368 h0 h1 h2 h3 h4
  · exact exists_369 h0 h1 h2 h3 h4
  · exact exists_370 h0 h1 h2 h3 h4
  · exact exists_371 h0 h1 h2 h3 h4
  · exact exists_372 h0 h1 h2 h3 h4
  · exact exists_373 h0 h1 h2 h3 h4
  · exact exists_374 h0 h1 h2 h3 h4
  · exact exists_375 h0 h1 h2 h3 h4
private theorem block_376_400 (n : ℕ) (hlo : 376 ≤ n) (hhi : n ≤ 400) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 8 ≠ 0) (h4 : n % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_376 h0 h1 h2 h3 h4
  · exact exists_377 h0 h1 h2 h3 h4
  · exact exists_378 h0 h1 h2 h3 h4
  · exact exists_379 h0 h1 h2 h3 h4
  · exact exists_380 h0 h1 h2 h3 h4
  · exact exists_381 h0 h1 h2 h3 h4
  · exact exists_382 h0 h1 h2 h3 h4
  · exact exists_383 h0 h1 h2 h3 h4
  · exact exists_384 h0 h1 h2 h3 h4
  · exact exists_385 h0 h1 h2 h3 h4
  · exact exists_386 h0 h1 h2 h3 h4
  · exact exists_387 h0 h1 h2 h3 h4
  · exact exists_388 h0 h1 h2 h3 h4
  · exact exists_389 h0 h1 h2 h3 h4
  · exact exists_390 h0 h1 h2 h3 h4
  · exact exists_391 h0 h1 h2 h3 h4
  · exact exists_392 h0 h1 h2 h3 h4
  · exact exists_393 h0 h1 h2 h3 h4
  · exact exists_394 h0 h1 h2 h3 h4
  · exact exists_395 h0 h1 h2 h3 h4
  · exact exists_396 h0 h1 h2 h3 h4
  · exact exists_397 h0 h1 h2 h3 h4
  · exact exists_398 h0 h1 h2 h3 h4
  · exact exists_399 h0 h1 h2 h3 h4
  · exact exists_400 h0 h1 h2 h3 h4
private theorem block_401_425 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 425) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 8 ≠ 0) (h4 : n % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_401 h0 h1 h2 h3 h4
  · exact exists_402 h0 h1 h2 h3 h4
  · exact exists_403 h0 h1 h2 h3 h4
  · exact exists_404 h0 h1 h2 h3 h4
  · exact exists_405 h0 h1 h2 h3 h4
  · exact exists_406 h0 h1 h2 h3 h4
  · exact exists_407 h0 h1 h2 h3 h4
  · exact exists_408 h0 h1 h2 h3 h4
  · exact exists_409 h0 h1 h2 h3 h4
  · exact exists_410 h0 h1 h2 h3 h4
  · exact exists_411 h0 h1 h2 h3 h4
  · exact exists_412 h0 h1 h2 h3 h4
  · exact exists_413 h0 h1 h2 h3 h4
  · exact exists_414 h0 h1 h2 h3 h4
  · exact exists_415 h0 h1 h2 h3 h4
  · exact exists_416 h0 h1 h2 h3 h4
  · exact exists_417 h0 h1 h2 h3 h4
  · exact exists_418 h0 h1 h2 h3 h4
  · exact exists_419 h0 h1 h2 h3 h4
  · exact exists_420 h0 h1 h2 h3 h4
  · exact exists_421 h0 h1 h2 h3 h4
  · exact exists_422 h0 h1 h2 h3 h4
  · exact exists_423 h0 h1 h2 h3 h4
  · exact exists_424 h0 h1 h2 h3 h4
  · exact exists_425 h0 h1 h2 h3 h4
private theorem block_426_450 (n : ℕ) (hlo : 426 ≤ n) (hhi : n ≤ 450) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 8 ≠ 0) (h4 : n % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_426 h0 h1 h2 h3 h4
  · exact exists_427 h0 h1 h2 h3 h4
  · exact exists_428 h0 h1 h2 h3 h4
  · exact exists_429 h0 h1 h2 h3 h4
  · exact exists_430 h0 h1 h2 h3 h4
  · exact exists_431 h0 h1 h2 h3 h4
  · exact exists_432 h0 h1 h2 h3 h4
  · exact exists_433 h0 h1 h2 h3 h4
  · exact exists_434 h0 h1 h2 h3 h4
  · exact exists_435 h0 h1 h2 h3 h4
  · exact exists_436 h0 h1 h2 h3 h4
  · exact exists_437 h0 h1 h2 h3 h4
  · exact exists_438 h0 h1 h2 h3 h4
  · exact exists_439 h0 h1 h2 h3 h4
  · exact exists_440 h0 h1 h2 h3 h4
  · exact exists_441 h0 h1 h2 h3 h4
  · exact exists_442 h0 h1 h2 h3 h4
  · exact exists_443 h0 h1 h2 h3 h4
  · exact exists_444 h0 h1 h2 h3 h4
  · exact exists_445 h0 h1 h2 h3 h4
  · exact exists_446 h0 h1 h2 h3 h4
  · exact exists_447 h0 h1 h2 h3 h4
  · exact exists_448 h0 h1 h2 h3 h4
  · exact exists_449 h0 h1 h2 h3 h4
  · exact exists_450 h0 h1 h2 h3 h4

private theorem of_range (n : ℕ) (hlo : 301 ≤ n) (hN : n ≤ 450) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 8 ≠ 0) (h4 : n % 26 ≠ 21) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  rcases Nat.lt_or_ge n 326 with h326 | h326
  · exact block_301_325 n hlo (Nat.lt_succ_iff.mp h326) h0 h1 h2 h3 h4
  rcases Nat.lt_or_ge n 351 with h351 | h351
  · exact block_326_350 n h326 (Nat.lt_succ_iff.mp h351) h0 h1 h2 h3 h4
  rcases Nat.lt_or_ge n 376 with h376 | h376
  · exact block_351_375 n h351 (Nat.lt_succ_iff.mp h376) h0 h1 h2 h3 h4
  rcases Nat.lt_or_ge n 401 with h401 | h401
  · exact block_376_400 n h376 (Nat.lt_succ_iff.mp h401) h0 h1 h2 h3 h4
  rcases Nat.lt_or_ge n 426 with h426 | h426
  · exact block_401_425 n h401 (Nat.lt_succ_iff.mp h426) h0 h1 h2 h3 h4
  exact block_426_450 n h426 hN h0 h1 h2 h3 h4

def H1 : Prop := ∀ n : ℕ, 300 < n → n ≤ 450 → 0 < n → (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n) → n % 69984 ≠ 0 → n % 8 ≠ 0 → n % 26 ≠ 21 → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4

def H2 : Prop := ∀ n : ℕ, 450 < n → 0 < n → (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n) → n % 69984 ≠ 0 → n % 8 ≠ 0 → n % 26 ≠ 21 → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ -(n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1 h2 h3 h4
  have hl : 301 ≤ n := by omega
  exact of_range n hl hhi h0 h1 h2 h3 h4

theorem main : H1 → H2 → OMA.R_oeis_a266364_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1 a2 a3 a4
  by_cases hle : n ≤ 450
  · exact h1 n hlo hle a0 a1 a2 a3 a4
  · exact h2 n (by omega) a0 a1 a2 a3 a4

end OMA.R_oeis_a266364_R1_H2_R1_H2_R1_H2_R1
