import OMAReductions.R_oeis_a266364_R1_H1_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a266364.R1.H1.R1.H2.R1 at n = 450 (cases in [301, 450]). -/

namespace OMA.R_oeis_a266364_R1_H1_R1_H2_R1_H2_R1

private theorem exists_301 (hpos : 0 < 301) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 301)) (h69984 : 301 % 69984 ≠ 0) (h64 : 301 % 64 ≠ 0) (h22a : 301 % 22 ≠ 1) (h22b : 301 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (301:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨96, 21, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_302 (hpos : 0 < 302) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 302)) (h69984 : 302 % 69984 ≠ 0) (h64 : 302 % 64 ≠ 0) (h22a : 302 % 22 ≠ 1) (h22b : 302 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (302:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨18, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_303 (hpos : 0 < 303) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 303)) (h69984 : 303 % 69984 ≠ 0) (h64 : 303 % 64 ≠ 0) (h22a : 303 % 22 ≠ 1) (h22b : 303 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (303:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨11, 7, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_304 (hpos : 0 < 304) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 304)) (h69984 : 304 % 69984 ≠ 0) (h64 : 304 % 64 ≠ 0) (h22a : 304 % 22 ≠ 1) (h22b : 304 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (304:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨4, 4, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_305 (hpos : 0 < 305) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 305)) (h69984 : 305 % 69984 ≠ 0) (h64 : 305 % 64 ≠ 0) (h22a : 305 % 22 ≠ 1) (h22b : 305 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (305:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22b
private theorem exists_306 (hpos : 0 < 306) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 306)) (h69984 : 306 % 69984 ≠ 0) (h64 : 306 % 64 ≠ 0) (h22a : 306 % 22 ≠ 1) (h22b : 306 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (306:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨105, 11, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_307 (hpos : 0 < 307) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 307)) (h69984 : 307 % 69984 ≠ 0) (h64 : 307 % 64 ≠ 0) (h22a : 307 % 22 ≠ 1) (h22b : 307 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (307:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨2265, 171, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_308 (hpos : 0 < 308) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 308)) (h69984 : 308 % 69984 ≠ 0) (h64 : 308 % 64 ≠ 0) (h22a : 308 % 22 ≠ 1) (h22b : 308 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (308:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨6, 7, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_309 (hpos : 0 < 309) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 309)) (h69984 : 309 % 69984 ≠ 0) (h64 : 309 % 64 ≠ 0) (h22a : 309 % 22 ≠ 1) (h22b : 309 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (309:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22a
private theorem exists_310 (hpos : 0 < 310) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 310)) (h69984 : 310 % 69984 ≠ 0) (h64 : 310 % 64 ≠ 0) (h22a : 310 % 22 ≠ 1) (h22b : 310 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (310:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨7, 7, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_311 (hpos : 0 < 311) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 311)) (h69984 : 311 % 69984 ≠ 0) (h64 : 311 % 64 ≠ 0) (h22a : 311 % 22 ≠ 1) (h22b : 311 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (311:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨3, 4, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_312 (hpos : 0 < 312) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 312)) (h69984 : 312 % 69984 ≠ 0) (h64 : 312 % 64 ≠ 0) (h22a : 312 % 22 ≠ 1) (h22b : 312 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (312:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨23, 6, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_313 (hpos : 0 < 313) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 313)) (h69984 : 313 % 69984 ≠ 0) (h64 : 313 % 64 ≠ 0) (h22a : 313 % 22 ≠ 1) (h22b : 313 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (313:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨48, 6, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_314 (hpos : 0 < 314) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 314)) (h69984 : 314 % 69984 ≠ 0) (h64 : 314 % 64 ≠ 0) (h22a : 314 % 22 ≠ 1) (h22b : 314 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (314:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨81, 19, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_315 (hpos : 0 < 315) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 315)) (h69984 : 315 % 69984 ≠ 0) (h64 : 315 % 64 ≠ 0) (h22a : 315 % 22 ≠ 1) (h22b : 315 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (315:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨66, 15, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_316 (hpos : 0 < 316) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 316)) (h69984 : 316 % 69984 ≠ 0) (h64 : 316 % 64 ≠ 0) (h22a : 316 % 22 ≠ 1) (h22b : 316 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (316:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨2, 4, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_317 (hpos : 0 < 317) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 317)) (h69984 : 317 % 69984 ≠ 0) (h64 : 317 % 64 ≠ 0) (h22a : 317 % 22 ≠ 1) (h22b : 317 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (317:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨8, 5, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_318 (hpos : 0 < 318) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 318)) (h69984 : 318 % 69984 ≠ 0) (h64 : 318 % 64 ≠ 0) (h22a : 318 % 22 ≠ 1) (h22b : 318 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (318:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨2902, 81, 53, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_319 (hpos : 0 < 319) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 319)) (h69984 : 319 % 69984 ≠ 0) (h64 : 319 % 64 ≠ 0) (h22a : 319 % 22 ≠ 1) (h22b : 319 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (319:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨1, 4, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_320 (hpos : 0 < 320) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 320)) (h69984 : 320 % 69984 ≠ 0) (h64 : 320 % 64 ≠ 0) (h22a : 320 % 22 ≠ 1) (h22b : 320 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (320:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h64
private theorem exists_321 (hpos : 0 < 321) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 321)) (h69984 : 321 % 69984 ≠ 0) (h64 : 321 % 64 ≠ 0) (h22a : 321 % 22 ≠ 1) (h22b : 321 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (321:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨53, 9, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_322 (hpos : 0 < 322) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 322)) (h69984 : 322 % 69984 ≠ 0) (h64 : 322 % 64 ≠ 0) (h22a : 322 % 22 ≠ 1) (h22b : 322 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (322:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨50, 13, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_323 (hpos : 0 < 323) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 323)) (h69984 : 323 % 69984 ≠ 0) (h64 : 323 % 64 ≠ 0) (h22a : 323 % 22 ≠ 1) (h22b : 323 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (323:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨6, 7, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_324 (hpos : 0 < 324) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 324)) (h69984 : 324 % 69984 ≠ 0) (h64 : 324 % 64 ≠ 0) (h22a : 324 % 22 ≠ 1) (h22b : 324 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (324:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨10, 7, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_325 (hpos : 0 < 325) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 325)) (h69984 : 325 % 69984 ≠ 0) (h64 : 325 % 64 ≠ 0) (h22a : 325 % 22 ≠ 1) (h22b : 325 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (325:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨26, 10, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_326 (hpos : 0 < 326) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 326)) (h69984 : 326 % 69984 ≠ 0) (h64 : 326 % 64 ≠ 0) (h22a : 326 % 22 ≠ 1) (h22b : 326 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (326:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨22, 9, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_327 (hpos : 0 < 327) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 327)) (h69984 : 327 % 69984 ≠ 0) (h64 : 327 % 64 ≠ 0) (h22a : 327 % 22 ≠ 1) (h22b : 327 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (327:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22b
private theorem exists_328 (hpos : 0 < 328) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 328)) (h69984 : 328 % 69984 ≠ 0) (h64 : 328 % 64 ≠ 0) (h22a : 328 % 22 ≠ 1) (h22b : 328 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (328:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨4, 7, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_329 (hpos : 0 < 329) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 329)) (h69984 : 329 % 69984 ≠ 0) (h64 : 329 % 64 ≠ 0) (h22a : 329 % 22 ≠ 1) (h22b : 329 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (329:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨36, 10, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_330 (hpos : 0 < 330) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 330)) (h69984 : 330 % 69984 ≠ 0) (h64 : 330 % 64 ≠ 0) (h22a : 330 % 22 ≠ 1) (h22b : 330 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (330:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨20, 9, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_331 (hpos : 0 < 331) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 331)) (h69984 : 331 % 69984 ≠ 0) (h64 : 331 % 64 ≠ 0) (h22a : 331 % 22 ≠ 1) (h22b : 331 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (331:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22a
private theorem exists_332 (hpos : 0 < 332) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 332)) (h69984 : 332 % 69984 ≠ 0) (h64 : 332 % 64 ≠ 0) (h22a : 332 % 22 ≠ 1) (h22b : 332 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (332:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨7, 5, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_333 (hpos : 0 < 333) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 333)) (h69984 : 333 % 69984 ≠ 0) (h64 : 333 % 64 ≠ 0) (h22a : 333 % 22 ≠ 1) (h22b : 333 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (333:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨62, 16, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_334 (hpos : 0 < 334) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 334)) (h69984 : 334 % 69984 ≠ 0) (h64 : 334 % 64 ≠ 0) (h22a : 334 % 22 ≠ 1) (h22b : 334 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (334:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨5, 7, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_335 (hpos : 0 < 335) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 335)) (h69984 : 335 % 69984 ≠ 0) (h64 : 335 % 64 ≠ 0) (h22a : 335 % 22 ≠ 1) (h22b : 335 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (335:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨3, 7, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_336 (hpos : 0 < 336) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 336)) (h69984 : 336 % 69984 ≠ 0) (h64 : 336 % 64 ≠ 0) (h22a : 336 % 22 ≠ 1) (h22b : 336 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (336:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨31, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_337 (hpos : 0 < 337) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 337)) (h69984 : 337 % 69984 ≠ 0) (h64 : 337 % 64 ≠ 0) (h22a : 337 % 22 ≠ 1) (h22b : 337 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (337:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨16, 8, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_338 (hpos : 0 < 338) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 338)) (h69984 : 338 % 69984 ≠ 0) (h64 : 338 % 64 ≠ 0) (h22a : 338 % 22 ≠ 1) (h22b : 338 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (338:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨168, 1, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_339 (hpos : 0 < 339) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 339)) (h69984 : 339 % 69984 ≠ 0) (h64 : 339 % 64 ≠ 0) (h22a : 339 % 22 ≠ 1) (h22b : 339 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (339:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨140, 27, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_340 (hpos : 0 < 340) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 340)) (h69984 : 340 % 69984 ≠ 0) (h64 : 340 % 64 ≠ 0) (h22a : 340 % 22 ≠ 1) (h22b : 340 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (340:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨2, 7, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_341 (hpos : 0 < 341) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 341)) (h69984 : 341 % 69984 ≠ 0) (h64 : 341 % 64 ≠ 0) (h22a : 341 % 22 ≠ 1) (h22b : 341 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (341:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨214, 26, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_342 (hpos : 0 < 342) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 342)) (h69984 : 342 % 69984 ≠ 0) (h64 : 342 % 64 ≠ 0) (h22a : 342 % 22 ≠ 1) (h22b : 342 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (342:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨44, 13, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343 (hpos : 0 < 343) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 343)) (h69984 : 343 % 69984 ≠ 0) (h64 : 343 % 64 ≠ 0) (h22a : 343 % 22 ≠ 1) (h22b : 343 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (343:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨1, 7, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_344 (hpos : 0 < 344) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 344)) (h69984 : 344 % 69984 ≠ 0) (h64 : 344 % 64 ≠ 0) (h22a : 344 % 22 ≠ 1) (h22b : 344 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (344:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨13, 8, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_345 (hpos : 0 < 345) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 345)) (h69984 : 345 % 69984 ≠ 0) (h64 : 345 % 64 ≠ 0) (h22a : 345 % 22 ≠ 1) (h22b : 345 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (345:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨6, 5, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_346 (hpos : 0 < 346) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 346)) (h69984 : 346 % 69984 ≠ 0) (h64 : 346 % 64 ≠ 0) (h22a : 346 % 22 ≠ 1) (h22b : 346 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (346:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨103, 19, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_347 (hpos : 0 < 347) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 347)) (h69984 : 347 % 69984 ≠ 0) (h64 : 347 % 64 ≠ 0) (h22a : 347 % 22 ≠ 1) (h22b : 347 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (347:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨79, 3, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_348 (hpos : 0 < 348) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 348)) (h69984 : 348 % 69984 ≠ 0) (h64 : 348 % 64 ≠ 0) (h22a : 348 % 22 ≠ 1) (h22b : 348 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (348:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨74, 12, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_349 (hpos : 0 < 349) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 349)) (h69984 : 349 % 69984 ≠ 0) (h64 : 349 % 64 ≠ 0) (h22a : 349 % 22 ≠ 1) (h22b : 349 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (349:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22b
private theorem exists_350 (hpos : 0 < 350) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 350)) (h69984 : 350 % 69984 ≠ 0) (h64 : 350 % 64 ≠ 0) (h22a : 350 % 22 ≠ 1) (h22b : 350 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (350:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨3, 7, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_351 (hpos : 0 < 351) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 351)) (h69984 : 351 % 69984 ≠ 0) (h64 : 351 % 64 ≠ 0) (h22a : 351 % 22 ≠ 1) (h22b : 351 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (351:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨11, 6, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_352 (hpos : 0 < 352) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 352)) (h69984 : 352 % 69984 ≠ 0) (h64 : 352 % 64 ≠ 0) (h22a : 352 % 22 ≠ 1) (h22b : 352 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (352:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨27, 10, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_353 (hpos : 0 < 353) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 353)) (h69984 : 353 % 69984 ≠ 0) (h64 : 353 % 64 ≠ 0) (h22a : 353 % 22 ≠ 1) (h22b : 353 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (353:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22a
private theorem exists_354 (hpos : 0 < 354) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 354)) (h69984 : 354 % 69984 ≠ 0) (h64 : 354 % 64 ≠ 0) (h22a : 354 % 22 ≠ 1) (h22b : 354 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (354:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨72, 17, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_355 (hpos : 0 < 355) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 355)) (h69984 : 355 % 69984 ≠ 0) (h64 : 355 % 64 ≠ 0) (h22a : 355 % 22 ≠ 1) (h22b : 355 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (355:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨2, 7, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_356 (hpos : 0 < 356) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 356)) (h69984 : 356 % 69984 ≠ 0) (h64 : 356 % 64 ≠ 0) (h22a : 356 % 22 ≠ 1) (h22b : 356 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (356:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨5, 5, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_357 (hpos : 0 < 357) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 357)) (h69984 : 357 % 69984 ≠ 0) (h64 : 357 % 64 ≠ 0) (h22a : 357 % 22 ≠ 1) (h22b : 357 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (357:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨22, 6, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_358 (hpos : 0 < 358) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 358)) (h69984 : 358 % 69984 ≠ 0) (h64 : 358 % 64 ≠ 0) (h22a : 358 % 22 ≠ 1) (h22b : 358 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (358:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨1, 7, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_359 (hpos : 0 < 359) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 359)) (h69984 : 359 % 69984 ≠ 0) (h64 : 359 % 64 ≠ 0) (h22a : 359 % 22 ≠ 1) (h22b : 359 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (359:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨13, 8, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_360 (hpos : 0 < 360) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 360)) (h69984 : 360 % 69984 ≠ 0) (h64 : 360 % 64 ≠ 0) (h22a : 360 % 22 ≠ 1) (h22b : 360 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (360:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨8, 7, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_361 (hpos : 0 < 361) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 361)) (h69984 : 361 % 69984 ≠ 0) (h64 : 361 % 64 ≠ 0) (h22a : 361 % 22 ≠ 1) (h22b : 361 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (361:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨114, 21, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_362 (hpos : 0 < 362) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 362)) (h69984 : 362 % 69984 ≠ 0) (h64 : 362 % 64 ≠ 0) (h22a : 362 % 22 ≠ 1) (h22b : 362 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (362:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨31, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_363 (hpos : 0 < 363) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 363)) (h69984 : 363 % 69984 ≠ 0) (h64 : 363 % 64 ≠ 0) (h22a : 363 % 22 ≠ 1) (h22b : 363 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (363:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨17, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_364 (hpos : 0 < 364) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 364)) (h69984 : 364 % 69984 ≠ 0) (h64 : 364 % 64 ≠ 0) (h22a : 364 % 22 ≠ 1) (h22b : 364 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (364:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨38, 8, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_365 (hpos : 0 < 365) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 365)) (h69984 : 365 % 69984 ≠ 0) (h64 : 365 % 64 ≠ 0) (h22a : 365 % 22 ≠ 1) (h22b : 365 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (365:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨4, 5, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_366 (hpos : 0 < 366) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 366)) (h69984 : 366 % 69984 ≠ 0) (h64 : 366 % 64 ≠ 0) (h22a : 366 % 22 ≠ 1) (h22b : 366 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (366:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨55, 15, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_367 (hpos : 0 < 367) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 367)) (h69984 : 367 % 69984 ≠ 0) (h64 : 367 % 64 ≠ 0) (h22a : 367 % 22 ≠ 1) (h22b : 367 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (367:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨109, 23, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_368 (hpos : 0 < 368) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 368)) (h69984 : 368 % 69984 ≠ 0) (h64 : 368 % 64 ≠ 0) (h22a : 368 % 22 ≠ 1) (h22b : 368 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (368:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨15, 8, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_369 (hpos : 0 < 369) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 369)) (h69984 : 369 % 69984 ≠ 0) (h64 : 369 % 64 ≠ 0) (h22a : 369 % 22 ≠ 1) (h22b : 369 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (369:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨12, 8, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_370 (hpos : 0 < 370) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 370)) (h69984 : 370 % 69984 ≠ 0) (h64 : 370 % 64 ≠ 0) (h22a : 370 % 22 ≠ 1) (h22b : 370 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (370:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨16, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_371 (hpos : 0 < 371) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 371)) (h69984 : 371 % 69984 ≠ 0) (h64 : 371 % 64 ≠ 0) (h22a : 371 % 22 ≠ 1) (h22b : 371 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (371:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22b
private theorem exists_372 (hpos : 0 < 372) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 372)) (h69984 : 372 % 69984 ≠ 0) (h64 : 372 % 64 ≠ 0) (h22a : 372 % 22 ≠ 1) (h22b : 372 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (372:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨3, 5, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_373 (hpos : 0 < 373) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 373)) (h69984 : 373 % 69984 ≠ 0) (h64 : 373 % 64 ≠ 0) (h22a : 373 % 22 ≠ 1) (h22b : 373 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (373:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨65, 13, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_374 (hpos : 0 < 374) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 374)) (h69984 : 374 % 69984 ≠ 0) (h64 : 374 % 64 ≠ 0) (h22a : 374 % 22 ≠ 1) (h22b : 374 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (374:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨15, 7, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_375 (hpos : 0 < 375) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 375)) (h69984 : 375 % 69984 ≠ 0) (h64 : 375 % 64 ≠ 0) (h22a : 375 % 22 ≠ 1) (h22b : 375 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (375:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22a
private theorem exists_376 (hpos : 0 < 376) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 376)) (h69984 : 376 % 69984 ≠ 0) (h64 : 376 % 64 ≠ 0) (h22a : 376 % 22 ≠ 1) (h22b : 376 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (376:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨25, 10, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_377 (hpos : 0 < 377) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 377)) (h69984 : 377 % 69984 ≠ 0) (h64 : 377 % 64 ≠ 0) (h22a : 377 % 22 ≠ 1) (h22b : 377 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (377:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨2, 5, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_378 (hpos : 0 < 378) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 378)) (h69984 : 378 % 69984 ≠ 0) (h64 : 378 % 64 ≠ 0) (h22a : 378 % 22 ≠ 1) (h22b : 378 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (378:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨139, 27, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_379 (hpos : 0 < 379) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 379)) (h69984 : 379 % 69984 ≠ 0) (h64 : 379 % 64 ≠ 0) (h22a : 379 % 22 ≠ 1) (h22b : 379 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (379:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨81, 19, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_380 (hpos : 0 < 380) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 380)) (h69984 : 380 % 69984 ≠ 0) (h64 : 380 % 64 ≠ 0) (h22a : 380 % 22 ≠ 1) (h22b : 380 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (380:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨1, 5, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_381 (hpos : 0 < 381) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 381)) (h69984 : 381 % 69984 ≠ 0) (h64 : 381 % 64 ≠ 0) (h22a : 381 % 22 ≠ 1) (h22b : 381 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (381:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨229, 13, 15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_382 (hpos : 0 < 382) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 382)) (h69984 : 382 % 69984 ≠ 0) (h64 : 382 % 64 ≠ 0) (h22a : 382 % 22 ≠ 1) (h22b : 382 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (382:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨57, 15, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_383 (hpos : 0 < 383) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 383)) (h69984 : 383 % 69984 ≠ 0) (h64 : 383 % 64 ≠ 0) (h22a : 383 % 22 ≠ 1) (h22b : 383 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (383:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨61, 2, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_384 (hpos : 0 < 384) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 384)) (h69984 : 384 % 69984 ≠ 0) (h64 : 384 % 64 ≠ 0) (h22a : 384 % 22 ≠ 1) (h22b : 384 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (384:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h64
private theorem exists_385 (hpos : 0 < 385) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 385)) (h69984 : 385 % 69984 ≠ 0) (h64 : 385 % 64 ≠ 0) (h22a : 385 % 22 ≠ 1) (h22b : 385 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (385:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨368, 44, 15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_386 (hpos : 0 < 386) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 386)) (h69984 : 386 % 69984 ≠ 0) (h64 : 386 % 64 ≠ 0) (h22a : 386 % 22 ≠ 1) (h22b : 386 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (386:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨31, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_387 (hpos : 0 < 387) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 387)) (h69984 : 387 % 69984 ≠ 0) (h64 : 387 % 64 ≠ 0) (h22a : 387 % 22 ≠ 1) (h22b : 387 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (387:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨126, 23, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_388 (hpos : 0 < 388) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 388)) (h69984 : 388 % 69984 ≠ 0) (h64 : 388 % 64 ≠ 0) (h22a : 388 % 22 ≠ 1) (h22b : 388 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (388:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨6, 7, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_389 (hpos : 0 < 389) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 389)) (h69984 : 389 % 69984 ≠ 0) (h64 : 389 % 64 ≠ 0) (h22a : 389 % 22 ≠ 1) (h22b : 389 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (389:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨19, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_390 (hpos : 0 < 390) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 390)) (h69984 : 390 % 69984 ≠ 0) (h64 : 390 % 64 ≠ 0) (h22a : 390 % 22 ≠ 1) (h22b : 390 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (390:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨170, 9, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_391 (hpos : 0 < 391) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 391)) (h69984 : 391 % 69984 ≠ 0) (h64 : 391 % 64 ≠ 0) (h22a : 391 % 22 ≠ 1) (h22b : 391 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (391:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨9, 6, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_392 (hpos : 0 < 392) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 392)) (h69984 : 392 % 69984 ≠ 0) (h64 : 392 % 64 ≠ 0) (h22a : 392 % 22 ≠ 1) (h22b : 392 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (392:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨11, 8, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_393 (hpos : 0 < 393) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 393)) (h69984 : 393 % 69984 ≠ 0) (h64 : 393 % 64 ≠ 0) (h22a : 393 % 22 ≠ 1) (h22b : 393 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (393:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22b
private theorem exists_394 (hpos : 0 < 394) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 394)) (h69984 : 394 % 69984 ≠ 0) (h64 : 394 % 64 ≠ 0) (h22a : 394 % 22 ≠ 1) (h22b : 394 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (394:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨110307, 2283, 128, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_395 (hpos : 0 < 395) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 395)) (h69984 : 395 % 69984 ≠ 0) (h64 : 395 % 64 ≠ 0) (h22a : 395 % 22 ≠ 1) (h22b : 395 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (395:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨154, 15, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_396 (hpos : 0 < 396) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 396)) (h69984 : 396 % 69984 ≠ 0) (h64 : 396 % 64 ≠ 0) (h22a : 396 % 22 ≠ 1) (h22b : 396 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (396:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨16, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_397 (hpos : 0 < 397) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 397)) (h69984 : 397 % 69984 ≠ 0) (h64 : 397 % 64 ≠ 0) (h22a : 397 % 22 ≠ 1) (h22b : 397 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (397:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22a
private theorem exists_398 (hpos : 0 < 398) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 398)) (h69984 : 398 % 69984 ≠ 0) (h64 : 398 % 64 ≠ 0) (h22a : 398 % 22 ≠ 1) (h22b : 398 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (398:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨183, 31, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_399 (hpos : 0 < 399) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 399)) (h69984 : 399 % 69984 ≠ 0) (h64 : 399 % 64 ≠ 0) (h22a : 399 % 22 ≠ 1) (h22b : 399 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (399:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨5, 7, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_400 (hpos : 0 < 400) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 400)) (h69984 : 400 % 69984 ≠ 0) (h64 : 400 % 64 ≠ 0) (h22a : 400 % 22 ≠ 1) (h22b : 400 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (400:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨17, 4, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_401 (hpos : 0 < 401) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 401)) (h69984 : 401 % 69984 ≠ 0) (h64 : 401 % 64 ≠ 0) (h22a : 401 % 22 ≠ 1) (h22b : 401 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (401:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨15, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_402 (hpos : 0 < 402) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 402)) (h69984 : 402 % 69984 ≠ 0) (h64 : 402 % 64 ≠ 0) (h22a : 402 % 22 ≠ 1) (h22b : 402 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (402:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨61, 3, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_403 (hpos : 0 < 403) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 403)) (h69984 : 403 % 69984 ≠ 0) (h64 : 403 % 64 ≠ 0) (h22a : 403 % 22 ≠ 1) (h22b : 403 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (403:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨14, 7, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_404 (hpos : 0 < 404) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 404)) (h69984 : 404 % 69984 ≠ 0) (h64 : 404 % 64 ≠ 0) (h22a : 404 % 22 ≠ 1) (h22b : 404 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (404:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨30, 2, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_405 (hpos : 0 < 405) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 405)) (h69984 : 405 % 69984 ≠ 0) (h64 : 405 % 64 ≠ 0) (h22a : 405 % 22 ≠ 1) (h22b : 405 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (405:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨26, 10, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_406 (hpos : 0 < 406) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 406)) (h69984 : 406 % 69984 ≠ 0) (h64 : 406 % 64 ≠ 0) (h22a : 406 % 22 ≠ 1) (h22b : 406 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (406:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨18, 9, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_407 (hpos : 0 < 407) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 407)) (h69984 : 407 % 69984 ≠ 0) (h64 : 407 % 64 ≠ 0) (h22a : 407 % 22 ≠ 1) (h22b : 407 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (407:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨11, 8, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_408 (hpos : 0 < 408) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 408)) (h69984 : 408 % 69984 ≠ 0) (h64 : 408 % 64 ≠ 0) (h22a : 408 % 22 ≠ 1) (h22b : 408 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (408:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨4, 7, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_409 (hpos : 0 < 409) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 409)) (h69984 : 409 % 69984 ≠ 0) (h64 : 409 % 64 ≠ 0) (h22a : 409 % 22 ≠ 1) (h22b : 409 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (409:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨24, 9, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_410 (hpos : 0 < 410) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 410)) (h69984 : 410 % 69984 ≠ 0) (h64 : 410 % 64 ≠ 0) (h22a : 410 % 22 ≠ 1) (h22b : 410 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (410:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨20, 9, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_411 (hpos : 0 < 411) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 411)) (h69984 : 411 % 69984 ≠ 0) (h64 : 411 % 64 ≠ 0) (h22a : 411 % 22 ≠ 1) (h22b : 411 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (411:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨88, 19, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_412 (hpos : 0 < 412) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 412)) (h69984 : 412 % 69984 ≠ 0) (h64 : 412 % 64 ≠ 0) (h22a : 412 % 22 ≠ 1) (h22b : 412 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (412:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨143, 5, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_413 (hpos : 0 < 413) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 413)) (h69984 : 413 % 69984 ≠ 0) (h64 : 413 % 64 ≠ 0) (h22a : 413 % 22 ≠ 1) (h22b : 413 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (413:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨10, 8, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_414 (hpos : 0 < 414) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 414)) (h69984 : 414 % 69984 ≠ 0) (h64 : 414 % 64 ≠ 0) (h22a : 414 % 22 ≠ 1) (h22b : 414 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (414:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨35, 7, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_415 (hpos : 0 < 415) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 415)) (h69984 : 415 % 69984 ≠ 0) (h64 : 415 % 64 ≠ 0) (h22a : 415 % 22 ≠ 1) (h22b : 415 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (415:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22b
private theorem exists_416 (hpos : 0 < 416) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 416)) (h69984 : 416 % 69984 ≠ 0) (h64 : 416 % 64 ≠ 0) (h22a : 416 % 22 ≠ 1) (h22b : 416 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (416:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨131, 26, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_417 (hpos : 0 < 417) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 417)) (h69984 : 417 % 69984 ≠ 0) (h64 : 417 % 64 ≠ 0) (h22a : 417 % 22 ≠ 1) (h22b : 417 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (417:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨44, 12, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_418 (hpos : 0 < 418) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 418)) (h69984 : 418 % 69984 ≠ 0) (h64 : 418 % 64 ≠ 0) (h22a : 418 % 22 ≠ 1) (h22b : 418 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (418:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨47, 11, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_419 (hpos : 0 < 419) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 419)) (h69984 : 419 % 69984 ≠ 0) (h64 : 419 % 64 ≠ 0) (h22a : 419 % 22 ≠ 1) (h22b : 419 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (419:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22a
private theorem exists_420 (hpos : 0 < 420) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 420)) (h69984 : 420 % 69984 ≠ 0) (h64 : 420 % 64 ≠ 0) (h22a : 420 % 22 ≠ 1) (h22b : 420 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (420:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨2, 7, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_421 (hpos : 0 < 421) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 421)) (h69984 : 421 % 69984 ≠ 0) (h64 : 421 % 64 ≠ 0) (h22a : 421 % 22 ≠ 1) (h22b : 421 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (421:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨18, 9, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_422 (hpos : 0 < 422) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 422)) (h69984 : 422 % 69984 ≠ 0) (h64 : 422 % 64 ≠ 0) (h22a : 422 % 22 ≠ 1) (h22b : 422 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (422:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨615, 71, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_423 (hpos : 0 < 423) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 423)) (h69984 : 423 % 69984 ≠ 0) (h64 : 423 % 64 ≠ 0) (h22a : 423 % 22 ≠ 1) (h22b : 423 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (423:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨1, 7, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_424 (hpos : 0 < 424) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 424)) (h69984 : 424 % 69984 ≠ 0) (h64 : 424 % 64 ≠ 0) (h22a : 424 % 22 ≠ 1) (h22b : 424 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (424:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨13, 8, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_425 (hpos : 0 < 425) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 425)) (h69984 : 425 % 69984 ≠ 0) (h64 : 425 % 64 ≠ 0) (h22a : 425 % 22 ≠ 1) (h22b : 425 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (425:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨24, 10, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_426 (hpos : 0 < 426) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 426)) (h69984 : 426 % 69984 ≠ 0) (h64 : 426 % 64 ≠ 0) (h22a : 426 % 22 ≠ 1) (h22b : 426 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (426:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨18, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_427 (hpos : 0 < 427) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 427)) (h69984 : 427 % 69984 ≠ 0) (h64 : 427 % 64 ≠ 0) (h22a : 427 % 22 ≠ 1) (h22b : 427 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (427:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨15, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_428 (hpos : 0 < 428) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 428)) (h69984 : 428 % 69984 ≠ 0) (h64 : 428 % 64 ≠ 0) (h22a : 428 % 22 ≠ 1) (h22b : 428 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (428:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨10, 8, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_429 (hpos : 0 < 429) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 429)) (h69984 : 429 % 69984 ≠ 0) (h64 : 429 % 64 ≠ 0) (h22a : 429 % 22 ≠ 1) (h22b : 429 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (429:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨43, 13, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_430 (hpos : 0 < 430) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 430)) (h69984 : 430 % 69984 ≠ 0) (h64 : 430 % 64 ≠ 0) (h22a : 430 % 22 ≠ 1) (h22b : 430 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (430:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨13, 7, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_431 (hpos : 0 < 431) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 431)) (h69984 : 431 % 69984 ≠ 0) (h64 : 431 % 64 ≠ 0) (h22a : 431 % 22 ≠ 1) (h22b : 431 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (431:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨34, 11, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_432 (hpos : 0 < 432) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 432)) (h69984 : 432 % 69984 ≠ 0) (h64 : 432 % 64 ≠ 0) (h22a : 432 % 22 ≠ 1) (h22b : 432 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (432:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨9, 8, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_433 (hpos : 0 < 433) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 433)) (h69984 : 433 % 69984 ≠ 0) (h64 : 433 % 64 ≠ 0) (h22a : 433 % 22 ≠ 1) (h22b : 433 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (433:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨16, 4, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_434 (hpos : 0 < 434) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 434)) (h69984 : 434 % 69984 ≠ 0) (h64 : 434 % 64 ≠ 0) (h22a : 434 % 22 ≠ 1) (h22b : 434 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (434:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨42, 13, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_435 (hpos : 0 < 435) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 435)) (h69984 : 435 % 69984 ≠ 0) (h64 : 435 % 64 ≠ 0) (h22a : 435 % 22 ≠ 1) (h22b : 435 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (435:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨39, 11, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_436 (hpos : 0 < 436) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 436)) (h69984 : 436 % 69984 ≠ 0) (h64 : 436 % 64 ≠ 0) (h22a : 436 % 22 ≠ 1) (h22b : 436 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (436:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨6, 6, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_437 (hpos : 0 < 437) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 437)) (h69984 : 437 % 69984 ≠ 0) (h64 : 437 % 64 ≠ 0) (h22a : 437 % 22 ≠ 1) (h22b : 437 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (437:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22b
private theorem exists_438 (hpos : 0 < 438) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 438)) (h69984 : 438 % 69984 ≠ 0) (h64 : 438 % 64 ≠ 0) (h22a : 438 % 22 ≠ 1) (h22b : 438 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (438:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨411, 47, 16, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_439 (hpos : 0 < 439) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 439)) (h69984 : 439 % 69984 ≠ 0) (h64 : 439 % 64 ≠ 0) (h22a : 439 % 22 ≠ 1) (h22b : 439 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (439:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨23, 7, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_440 (hpos : 0 < 440) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 440)) (h69984 : 440 % 69984 ≠ 0) (h64 : 440 % 64 ≠ 0) (h22a : 440 % 22 ≠ 1) (h22b : 440 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (440:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨24, 10, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_441 (hpos : 0 < 441) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 441)) (h69984 : 441 % 69984 ≠ 0) (h64 : 441 % 64 ≠ 0) (h22a : 441 % 22 ≠ 1) (h22b : 441 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (441:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h22a
private theorem exists_442 (hpos : 0 < 442) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 442)) (h69984 : 442 % 69984 ≠ 0) (h64 : 442 % 64 ≠ 0) (h22a : 442 % 22 ≠ 1) (h22b : 442 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (442:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨171, 27, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_443 (hpos : 0 < 443) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 443)) (h69984 : 443 % 69984 ≠ 0) (h64 : 443 % 64 ≠ 0) (h22a : 443 % 22 ≠ 1) (h22b : 443 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (443:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨139, 27, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_444 (hpos : 0 < 444) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 444)) (h69984 : 444 % 69984 ≠ 0) (h64 : 444 % 64 ≠ 0) (h22a : 444 % 22 ≠ 1) (h22b : 444 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (444:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨18, 8, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_445 (hpos : 0 < 445) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 445)) (h69984 : 445 % 69984 ≠ 0) (h64 : 445 % 64 ≠ 0) (h22a : 445 % 22 ≠ 1) (h22b : 445 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (445:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨79, 5, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_446 (hpos : 0 < 446) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 446)) (h69984 : 446 % 69984 ≠ 0) (h64 : 446 % 64 ≠ 0) (h22a : 446 % 22 ≠ 1) (h22b : 446 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (446:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨65, 15, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_447 (hpos : 0 < 447) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 447)) (h69984 : 447 % 69984 ≠ 0) (h64 : 447 % 64 ≠ 0) (h22a : 447 % 22 ≠ 1) (h22b : 447 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (447:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨5, 6, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_448 (hpos : 0 < 448) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 448)) (h69984 : 448 % 69984 ≠ 0) (h64 : 448 % 64 ≠ 0) (h22a : 448 % 22 ≠ 1) (h22b : 448 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (448:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  absurd rfl h64
private theorem exists_449 (hpos : 0 < 449) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 449)) (h69984 : 449 % 69984 ≠ 0) (h64 : 449 % 64 ≠ 0) (h22a : 449 % 22 ≠ 1) (h22b : 449 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (449:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨8, 8, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_450 (hpos : 0 < 450) (hd : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ 450)) (h69984 : 450 % 69984 ≠ 0) (h64 : 450 % 64 ≠ 0) (h22a : 450 % 22 ≠ 1) (h22b : 450 % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (450:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 :=
  ⟨224, 1, 15, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_301_325 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 325) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 64 ≠ 0) (h4 : n % 22 ≠ 1) (h5 : n % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_301 h0 h1 h2 h3 h4 h5
  · exact exists_302 h0 h1 h2 h3 h4 h5
  · exact exists_303 h0 h1 h2 h3 h4 h5
  · exact exists_304 h0 h1 h2 h3 h4 h5
  · exact exists_305 h0 h1 h2 h3 h4 h5
  · exact exists_306 h0 h1 h2 h3 h4 h5
  · exact exists_307 h0 h1 h2 h3 h4 h5
  · exact exists_308 h0 h1 h2 h3 h4 h5
  · exact exists_309 h0 h1 h2 h3 h4 h5
  · exact exists_310 h0 h1 h2 h3 h4 h5
  · exact exists_311 h0 h1 h2 h3 h4 h5
  · exact exists_312 h0 h1 h2 h3 h4 h5
  · exact exists_313 h0 h1 h2 h3 h4 h5
  · exact exists_314 h0 h1 h2 h3 h4 h5
  · exact exists_315 h0 h1 h2 h3 h4 h5
  · exact exists_316 h0 h1 h2 h3 h4 h5
  · exact exists_317 h0 h1 h2 h3 h4 h5
  · exact exists_318 h0 h1 h2 h3 h4 h5
  · exact exists_319 h0 h1 h2 h3 h4 h5
  · exact exists_320 h0 h1 h2 h3 h4 h5
  · exact exists_321 h0 h1 h2 h3 h4 h5
  · exact exists_322 h0 h1 h2 h3 h4 h5
  · exact exists_323 h0 h1 h2 h3 h4 h5
  · exact exists_324 h0 h1 h2 h3 h4 h5
  · exact exists_325 h0 h1 h2 h3 h4 h5
private theorem block_326_350 (n : ℕ) (hlo : 326 ≤ n) (hhi : n ≤ 350) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 64 ≠ 0) (h4 : n % 22 ≠ 1) (h5 : n % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_326 h0 h1 h2 h3 h4 h5
  · exact exists_327 h0 h1 h2 h3 h4 h5
  · exact exists_328 h0 h1 h2 h3 h4 h5
  · exact exists_329 h0 h1 h2 h3 h4 h5
  · exact exists_330 h0 h1 h2 h3 h4 h5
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
private theorem block_351_375 (n : ℕ) (hlo : 351 ≤ n) (hhi : n ≤ 375) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 64 ≠ 0) (h4 : n % 22 ≠ 1) (h5 : n % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_351 h0 h1 h2 h3 h4 h5
  · exact exists_352 h0 h1 h2 h3 h4 h5
  · exact exists_353 h0 h1 h2 h3 h4 h5
  · exact exists_354 h0 h1 h2 h3 h4 h5
  · exact exists_355 h0 h1 h2 h3 h4 h5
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
private theorem block_376_400 (n : ℕ) (hlo : 376 ≤ n) (hhi : n ≤ 400) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 64 ≠ 0) (h4 : n % 22 ≠ 1) (h5 : n % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_376 h0 h1 h2 h3 h4 h5
  · exact exists_377 h0 h1 h2 h3 h4 h5
  · exact exists_378 h0 h1 h2 h3 h4 h5
  · exact exists_379 h0 h1 h2 h3 h4 h5
  · exact exists_380 h0 h1 h2 h3 h4 h5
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
private theorem block_401_425 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 425) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 64 ≠ 0) (h4 : n % 22 ≠ 1) (h5 : n % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_401 h0 h1 h2 h3 h4 h5
  · exact exists_402 h0 h1 h2 h3 h4 h5
  · exact exists_403 h0 h1 h2 h3 h4 h5
  · exact exists_404 h0 h1 h2 h3 h4 h5
  · exact exists_405 h0 h1 h2 h3 h4 h5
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
private theorem block_426_450 (n : ℕ) (hlo : 426 ≤ n) (hhi : n ≤ 450) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 64 ≠ 0) (h4 : n % 22 ≠ 1) (h5 : n % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  interval_cases n
  · exact exists_426 h0 h1 h2 h3 h4 h5
  · exact exists_427 h0 h1 h2 h3 h4 h5
  · exact exists_428 h0 h1 h2 h3 h4 h5
  · exact exists_429 h0 h1 h2 h3 h4 h5
  · exact exists_430 h0 h1 h2 h3 h4 h5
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

private theorem of_range (n : ℕ) (hlo : 301 ≤ n) (hN : n ≤ 450) (h0 : 0 < n) (h1 : (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n)) (h2 : n % 69984 ≠ 0) (h3 : n % 64 ≠ 0) (h4 : n % 22 ≠ 1) (h5 : n % 22 ≠ 19) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4 := by
  rcases Nat.lt_or_ge n 326 with h326 | h326
  · exact block_301_325 n hlo (Nat.lt_succ_iff.mp h326) h0 h1 h2 h3 h4 h5
  rcases Nat.lt_or_ge n 351 with h351 | h351
  · exact block_326_350 n h326 (Nat.lt_succ_iff.mp h351) h0 h1 h2 h3 h4 h5
  rcases Nat.lt_or_ge n 376 with h376 | h376
  · exact block_351_375 n h351 (Nat.lt_succ_iff.mp h376) h0 h1 h2 h3 h4 h5
  rcases Nat.lt_or_ge n 401 with h401 | h401
  · exact block_376_400 n h376 (Nat.lt_succ_iff.mp h401) h0 h1 h2 h3 h4 h5
  rcases Nat.lt_or_ge n 426 with h426 | h426
  · exact block_401_425 n h401 (Nat.lt_succ_iff.mp h426) h0 h1 h2 h3 h4 h5
  exact block_426_450 n h426 hN h0 h1 h2 h3 h4 h5

def H1 : Prop := ∀ n : ℕ, 300 < n → n ≤ 450 → 0 < n → (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n) → n % 69984 ≠ 0 → n % 64 ≠ 0 → n % 22 ≠ 1 → n % 22 ≠ 19 → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4

def H2 : Prop := ∀ n : ℕ, 450 < n → 0 < n → (∀ d : ℕ, 2 ≤ d → ¬ d^12 ∣ n) → n % 69984 ≠ 0 → n % 64 ≠ 0 → n % 22 ≠ 1 → n % 22 ≠ 19 → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (n:ℤ) + (x:ℤ)^2 = (y:ℤ)^3 + (z:ℤ)^4

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1 h2 h3 h4 h5
  have hl : 301 ≤ n := by omega
  exact of_range n hl hhi h0 h1 h2 h3 h4 h5

theorem main : H1 → H2 → OMA.R_oeis_a266364_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1 a2 a3 a4 a5
  by_cases hle : n ≤ 450
  · exact h1 n hlo hle a0 a1 a2 a3 a4 a5
  · exact h2 n (by omega) a0 a1 a2 a3 a4 a5

end OMA.R_oeis_a266364_R1_H1_R1_H2_R1_H2_R1
