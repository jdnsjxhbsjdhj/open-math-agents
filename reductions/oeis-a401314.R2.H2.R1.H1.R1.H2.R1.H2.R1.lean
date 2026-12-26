import OMAReductions.R_oeis_a401314_R2_H2_R1_H1_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a401314.R2.H2.R1.H1.R1.H2.R1 at i = 450 (cases in [301, 450]). -/

namespace OMA.R_oeis_a401314_R2_H2_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a401314

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private theorem exists_301 :
    ∃ t : ℕ, step^[t] (2 * (27 * 301 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 16280 = 182) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_302 :
    ∃ t : ℕ, step^[t] (2 * (27 * 302 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 16334 = 17446) (by decide : step^[15] 17446 = 776)) (by decide : step^[15] 776 = 35)) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_303 :
    ∃ t : ℕ, step^[t] (2 * (27 * 303 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 16388 = 364) (by decide : step^[15] 364 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_304 :
    ∃ t : ℕ, step^[t] (2 * (27 * 304 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 16442 = 30) (by decide : step^[11] 30 = 2))⟩
private theorem exists_305 :
    ∃ t : ℕ, step^[t] (2 * (27 * 305 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 16496 = 422818) (by decide : step^[15] 422818 = 18814)) (by decide : step^[15] 18814 = 40186)) (by decide : step^[15] 40186 = 3576)) (by decide : step^[15] 3576 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_306 :
    ∃ t : ℕ, step^[t] (2 * (27 * 306 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 16550 = 17678) (by decide : step^[15] 17678 = 393)) (by decide : step^[15] 393 = 422)) (by decide : step^[15] 422 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_307 :
    ∃ t : ℕ, step^[t] (2 * (27 * 307 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 16604 = 369) (by decide : step^[10] 369 = 2))⟩
private theorem exists_308 :
    ∃ t : ℕ, step^[t] (2 * (27 * 308 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 16658 = 17792) (by decide : step^[15] 17792 = 4751)) (by decide : step^[15] 4751 = 10150)) (by decide : step^[15] 10150 = 903)) (by decide : step^[15] 903 = 161)) (by decide : step^[15] 161 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_309 :
    ∃ t : ℕ, step^[t] (2 * (27 * 309 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 16712 = 8926) (by decide : step^[15] 8926 = 794)) (by decide : step^[15] 794 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_310 :
    ∃ t : ℕ, step^[t] (2 * (27 * 310 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 16766 = 17906) (by decide : step^[15] 17906 = 398)) (by decide : step^[15] 398 = 430)) (by decide : step^[15] 430 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_311 :
    ∃ t : ℕ, step^[t] (2 * (27 * 311 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 16820 = 17963) (by decide : step^[15] 17963 = 66)) (by decide : step^[15] 66 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_312 :
    ∃ t : ℕ, step^[t] (2 * (27 * 312 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 16874 = 125) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_313 :
    ∃ t : ℕ, step^[t] (2 * (27 * 313 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 16928 = 4522) (by decide : step^[10] 4522 = 2))⟩
private theorem exists_314 :
    ∃ t : ℕ, step^[t] (2 * (27 * 314 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 16982 = 18142) (by decide : step^[15] 18142 = 1614)) (by decide : step^[15] 1614 = 3454)) (by decide : step^[15] 3454 = 3690)) (by decide : step^[15] 3690 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_315 :
    ∃ t : ℕ, step^[t] (2 * (27 * 315 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 17036 = 18194) (by decide : step^[15] 18194 = 9716)) (by decide : step^[15] 9716 = 249046)) (by decide : step^[15] 249046 = 66488)) (by decide : step^[15] 66488 = 61)) (by decide : step^[15] 61 = 33)) (by decide : step^[15] 33 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_316 :
    ∃ t : ℕ, step^[t] (2 * (27 * 316 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 17090 = 2282) (by decide : step^[15] 2282 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_317 :
    ∃ t : ℕ, step^[t] (2 * (27 * 317 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 17144 = 381) (by decide : step^[15] 381 = 2450)) (by decide : step^[15] 2450 = 27)) (by decide : step^[15] 27 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_318 :
    ∃ t : ℕ, step^[t] (2 * (27 * 318 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 17198 = 766) (by decide : step^[15] 766 = 136)) (by decide : step^[15] 136 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_319 :
    ∃ t : ℕ, step^[t] (2 * (27 * 319 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 17252 = 1535) (by decide : step^[15] 1535 = 157462)) (by decide : step^[15] 157462 = 336310)) (by decide : step^[15] 336310 = 179570)) (by decide : step^[15] 179570 = 47942)) (by decide : step^[15] 47942 = 2134)) (by decide : step^[15] 2134 = 574)) (by decide : step^[15] 574 = 25)) (by decide : step^[15] 25 = 2))⟩
private theorem exists_320 :
    ∃ t : ℕ, step^[t] (2 * (27 * 320 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 17306 = 386) (by decide : step^[15] 386 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_321 :
    ∃ t : ℕ, step^[t] (2 * (27 * 321 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 17360 = 386) (by decide : step^[15] 386 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_322 :
    ∃ t : ℕ, step^[t] (2 * (27 * 322 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 17414 = 194) (by decide : step^[15] 194 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_323 :
    ∃ t : ℕ, step^[t] (2 * (27 * 323 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 17468 = 9327) (by decide : step^[15] 9327 = 19922)) (by decide : step^[15] 19922 = 5319)) (by decide : step^[15] 5319 = 473)) (by decide : step^[15] 473 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_324 :
    ∃ t : ℕ, step^[t] (2 * (27 * 324 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 17522 = 4679) (by decide : step^[15] 4679 = 416)) (by decide : step^[15] 416 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_325 :
    ∃ t : ℕ, step^[t] (2 * (27 * 325 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 17576 = 18771) (by decide : step^[15] 18771 = 120278)) (by decide : step^[15] 120278 = 128446)) (by decide : step^[15] 128446 = 11430)) (by decide : step^[15] 11430 = 1017)) (by decide : step^[15] 1017 = 1088)) (by decide : step^[15] 1088 = 146)) (by decide : step^[15] 146 = 322)) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_326 :
    ∃ t : ℕ, step^[t] (2 * (27 * 326 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 17630 = 9414) (by decide : step^[15] 9414 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_327 :
    ∃ t : ℕ, step^[t] (2 * (27 * 327 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 17684 = 18885) (by decide : step^[15] 18885 = 40337)) (by decide : step^[15] 40337 = 3590)) (by decide : step^[15] 3590 = 962)) (by decide : step^[15] 962 = 21)) (by decide : step^[15] 21 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_328 :
    ∃ t : ℕ, step^[t] (2 * (27 * 328 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 17738 = 37906) (by decide : step^[15] 37906 = 843)) (by decide : step^[15] 843 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_329 :
    ∃ t : ℕ, step^[t] (2 * (27 * 329 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 17792 = 4751) (by decide : step^[15] 4751 = 10150)) (by decide : step^[15] 10150 = 903)) (by decide : step^[15] 903 = 161)) (by decide : step^[15] 161 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_330 :
    ∃ t : ℕ, step^[t] (2 * (27 * 330 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 17846 = 38122) (by decide : step^[15] 38122 = 1697)) (by decide : step^[15] 1697 = 75)) (by decide : step^[7] 75 = 2))⟩
private theorem exists_331 :
    ∃ t : ℕ, step^[t] (2 * (27 * 331 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 17900 = 33) (by decide : step^[15] 33 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_332 :
    ∃ t : ℕ, step^[t] (2 * (27 * 332 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 17954 = 66) (by decide : step^[15] 66 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_333 :
    ∃ t : ℕ, step^[t] (2 * (27 * 333 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 18008 = 4810) (by decide : step^[15] 4810 = 215)) (by decide : step^[15] 215 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_334 :
    ∃ t : ℕ, step^[t] (2 * (27 * 334 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 18062 = 9645) (by decide : step^[15] 9645 = 5150)) (by decide : step^[15] 5150 = 917)) (by decide : step^[15] 917 = 20)) (by decide : step^[15] 20 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_335 :
    ∃ t : ℕ, step^[t] (2 * (27 * 335 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 18116 = 9674) (by decide : step^[15] 9674 = 431)) (by decide : step^[15] 431 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_336 :
    ∃ t : ℕ, step^[t] (2 * (27 * 336 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 18170 = 1617) (by decide : step^[15] 1617 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_337 :
    ∃ t : ℕ, step^[t] (2 * (27 * 337 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 18224 = 405) (by decide : step^[15] 405 = 54)) (by decide : step^[15] 54 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_338 :
    ∃ t : ℕ, step^[t] (2 * (27 * 338 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 18278 = 34) (by decide : step^[6] 34 = 2))⟩
private theorem exists_339 :
    ∃ t : ℕ, step^[t] (2 * (27 * 339 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 18332 = 9790) (by decide : step^[15] 9790 = 20914)) (by decide : step^[15] 20914 = 1862)) (by decide : step^[15] 1862 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_340 :
    ∃ t : ℕ, step^[t] (2 * (27 * 340 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 18386 = 19637) (by decide : step^[15] 19637 = 10486)) (by decide : step^[15] 10486 = 5602)) (by decide : step^[15] 5602 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_341 :
    ∃ t : ℕ, step^[t] (2 * (27 * 341 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 18440 = 410) (by decide : step^[15] 410 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_342 :
    ∃ t : ℕ, step^[t] (2 * (27 * 342 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 18494 = 19751) (by decide : step^[15] 19751 = 3515)) (by decide : step^[15] 3515 = 156)) (by decide : step^[15] 156 = 506)) (by decide : step^[15] 506 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_343 :
    ∃ t : ℕ, step^[t] (2 * (27 * 343 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 18548 = 19808) (by decide : step^[15] 19808 = 10582)) (by decide : step^[15] 10582 = 118)) (by decide : step^[15] 118 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_344 :
    ∃ t : ℕ, step^[t] (2 * (27 * 344 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 18602 = 35) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_345 :
    ∃ t : ℕ, step^[t] (2 * (27 * 345 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 18656 = 19925) (by decide : step^[15] 19925 = 221)) (by decide : step^[15] 221 = 238)) (by decide : step^[15] 238 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_346 :
    ∃ t : ℕ, step^[t] (2 * (27 * 346 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 18710 = 9994) (by decide : step^[15] 9994 = 10690)) (by decide : step^[15] 10690 = 11420)) (by decide : step^[15] 11420 = 6098)) (by decide : step^[15] 6098 = 6515)) (by decide : step^[15] 6515 = 167002)) (by decide : step^[15] 167002 = 7431)) (by decide : step^[15] 7431 = 31750)) (by decide : step^[15] 31750 = 29)) (by decide : step^[15] 29 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_347 :
    ∃ t : ℕ, step^[t] (2 * (27 * 347 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 18764 = 417) (by decide : step^[15] 417 = 224)) (by decide : step^[15] 224 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_348 :
    ∃ t : ℕ, step^[t] (2 * (27 * 348 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 18818 = 209) (by decide : step^[15] 209 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_349 :
    ∃ t : ℕ, step^[t] (2 * (27 * 349 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 18872 = 5042) (by decide : step^[15] 5042 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_350 :
    ∃ t : ℕ, step^[t] (2 * (27 * 350 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 18926 = 842) (by decide : step^[15] 842 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_351 :
    ∃ t : ℕ, step^[t] (2 * (27 * 351 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 18980 = 20270) (by decide : step^[15] 20270 = 37)) (by decide : step^[6] 37 = 2))⟩
private theorem exists_352 :
    ∃ t : ℕ, step^[t] (2 * (27 * 352 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 19034 = 850) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_353 :
    ∃ t : ℕ, step^[t] (2 * (27 * 353 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 19088 = 850) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_354 :
    ∃ t : ℕ, step^[t] (2 * (27 * 354 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 19142 = 213) (by decide : step^[15] 213 = 114)) (by decide : step^[15] 114 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_355 :
    ∃ t : ℕ, step^[t] (2 * (27 * 355 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 19196 = 10250) (by decide : step^[15] 10250 = 114)) (by decide : step^[15] 114 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_356 :
    ∃ t : ℕ, step^[t] (2 * (27 * 356 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 19250 = 1714) (by decide : step^[15] 1714 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_357 :
    ∃ t : ℕ, step^[t] (2 * (27 * 357 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 19304 = 5154) (by decide : step^[15] 5154 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_358 :
    ∃ t : ℕ, step^[t] (2 * (27 * 358 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 19358 = 41350) (by decide : step^[15] 41350 = 3680)) (by decide : step^[15] 3680 = 82)) (by decide : step^[15] 82 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_359 :
    ∃ t : ℕ, step^[t] (2 * (27 * 359 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 19412 = 497542) (by decide : step^[15] 497542 = 44276)) (by decide : step^[15] 44276 = 47282)) (by decide : step^[15] 47282 = 12626)) (by decide : step^[15] 12626 = 26972)) (by decide : step^[15] 26972 = 7202)) (by decide : step^[15] 7202 = 646)) (by decide : step^[15] 646 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_360 :
    ∃ t : ℕ, step^[t] (2 * (27 * 360 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 19466 = 108) (by decide : step^[15] 108 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_361 :
    ∃ t : ℕ, step^[t] (2 * (27 * 361 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 19520 = 2606) (by decide : step^[15] 2606 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_362 :
    ∃ t : ℕ, step^[t] (2 * (27 * 362 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 19574 = 435) (by decide : step^[15] 435 = 22354)) (by decide : step^[15] 22354 = 23874)) (by decide : step^[15] 23874 = 265)) (by decide : step^[15] 265 = 286)) (by decide : step^[15] 286 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_363 :
    ∃ t : ℕ, step^[t] (2 * (27 * 363 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 19628 = 5242) (by decide : step^[15] 5242 = 467)) (by decide : step^[15] 467 = 250)) (by decide : step^[15] 250 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_364 :
    ∃ t : ℕ, step^[t] (2 * (27 * 364 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 19682 = 18) (by decide : step^[12] 18 = 2))⟩
private theorem exists_365 :
    ∃ t : ℕ, step^[t] (2 * (27 * 365 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 19736 = 5270) (by decide : step^[15] 5270 = 118)) (by decide : step^[15] 118 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_366 :
    ∃ t : ℕ, step^[t] (2 * (27 * 366 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 19790 = 880) (by decide : step^[15] 880 = 941)) (by decide : step^[15] 941 = 6038)) (by decide : step^[15] 6038 = 269)) (by decide : step^[15] 269 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_367 :
    ∃ t : ℕ, step^[t] (2 * (27 * 367 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 19844 = 63578) (by decide : step^[15] 63578 = 2830)) (by decide : step^[15] 2830 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_368 :
    ∃ t : ℕ, step^[t] (2 * (27 * 368 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 19898 = 147) (by decide : step^[15] 147 = 158)) (by decide : step^[15] 158 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_369 :
    ∃ t : ℕ, step^[t] (2 * (27 * 369 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 19952 = 10654) (by decide : step^[15] 10654 = 1896)) (by decide : step^[15] 1896 = 254)) (by decide : step^[15] 254 = 546)) (by decide : step^[15] 546 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_370 :
    ∃ t : ℕ, step^[t] (2 * (27 * 370 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 20006 = 21370) (by decide : step^[15] 21370 = 11414)) (by decide : step^[15] 11414 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_371 :
    ∃ t : ℕ, step^[t] (2 * (27 * 371 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 20060 = 892) (by decide : step^[15] 892 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_372 :
    ∃ t : ℕ, step^[t] (2 * (27 * 372 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 20114 = 1790) (by decide : step^[15] 1790 = 7654)) (by decide : step^[15] 7654 = 681)) (by decide : step^[15] 681 = 2915)) (by decide : step^[15] 2915 = 130)) (by decide : step^[15] 130 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_373 :
    ∃ t : ℕ, step^[t] (2 * (27 * 373 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 20168 = 897) (by decide : step^[15] 897 = 240)) (by decide : step^[15] 240 = 130)) (by decide : step^[15] 130 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_374 :
    ∃ t : ℕ, step^[t] (2 * (27 * 374 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 20222 = 86386) (by decide : step^[15] 86386 = 1922)) (by decide : step^[15] 1922 = 21)) (by decide : step^[15] 21 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_375 :
    ∃ t : ℕ, step^[t] (2 * (27 * 375 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 20276 = 43307) (by decide : step^[15] 43307 = 46250)) (by decide : step^[15] 46250 = 86)) (by decide : step^[15] 86 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_376 :
    ∃ t : ℕ, step^[t] (2 * (27 * 376 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 20330 = 454) (by decide : step^[6] 454 = 2))⟩
private theorem exists_377 :
    ∃ t : ℕ, step^[t] (2 * (27 * 377 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 20384 = 454) (by decide : step^[6] 454 = 2))⟩
private theorem exists_378 :
    ∃ t : ℕ, step^[t] (2 * (27 * 378 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 20438 = 10914) (by decide : step^[15] 10914 = 23326)) (by decide : step^[15] 23326 = 86)) (by decide : step^[15] 86 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_379 :
    ∃ t : ℕ, step^[t] (2 * (27 * 379 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 20492 = 21886) (by decide : step^[15] 21886 = 23373)) (by decide : step^[15] 23373 = 24960)) (by decide : step^[15] 24960 = 3334)) (by decide : step^[15] 3334 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_380 :
    ∃ t : ℕ, step^[t] (2 * (27 * 380 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 20546 = 914) (by decide : step^[15] 914 = 20)) (by decide : step^[15] 20 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_381 :
    ∃ t : ℕ, step^[t] (2 * (27 * 381 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 20600 = 917) (by decide : step^[15] 917 = 20)) (by decide : step^[15] 20 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_382 :
    ∃ t : ℕ, step^[t] (2 * (27 * 382 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 20654 = 230) (by decide : step^[15] 230 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_383 :
    ∃ t : ℕ, step^[t] (2 * (27 * 383 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 20708 = 5530) (by decide : step^[15] 5530 = 250)) (by decide : step^[15] 250 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_384 :
    ∃ t : ℕ, step^[t] (2 * (27 * 384 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 20762 = 77) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_385 :
    ∃ t : ℕ, step^[t] (2 * (27 * 385 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 20816 = 66694) (by decide : step^[15] 66694 = 5938)) (by decide : step^[15] 5938 = 132)) (by decide : step^[15] 132 = 71)) (by decide : step^[15] 71 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_386 :
    ∃ t : ℕ, step^[t] (2 * (27 * 386 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 20870 = 1858) (by decide : step^[15] 1858 = 41)) (by decide : step^[15] 41 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_387 :
    ∃ t : ℕ, step^[t] (2 * (27 * 387 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 20924 = 268150) (by decide : step^[15] 268150 = 11931)) (by decide : step^[15] 11931 = 25484)) (by decide : step^[15] 25484 = 54431)) (by decide : step^[15] 54431 = 232505)) (by decide : step^[15] 232505 = 248290)) (by decide : step^[15] 248290 = 11050)) (by decide : step^[15] 11050 = 250)) (by decide : step^[15] 250 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_388 :
    ∃ t : ℕ, step^[t] (2 * (27 * 388 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 20978 = 933) (by decide : step^[15] 933 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_389 :
    ∃ t : ℕ, step^[t] (2 * (27 * 389 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 21032 = 44926) (by decide : step^[15] 44926 = 95954)) (by decide : step^[15] 95954 = 4269)) (by decide : step^[15] 4269 = 190)) (by decide : step^[15] 190 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_390 :
    ∃ t : ℕ, step^[t] (2 * (27 * 390 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 21086 = 5630) (by decide : step^[15] 5630 = 24056)) (by decide : step^[15] 24056 = 2141)) (by decide : step^[15] 2141 = 190)) (by decide : step^[15] 190 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_391 :
    ∃ t : ℕ, step^[t] (2 * (27 * 391 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 21140 = 45152) (by decide : step^[15] 45152 = 24110)) (by decide : step^[15] 24110 = 4292)) (by decide : step^[15] 4292 = 2292)) (by decide : step^[15] 2292 = 1224)) (by decide : step^[15] 1224 = 166)) (by decide : step^[15] 166 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_392 :
    ∃ t : ℕ, step^[t] (2 * (27 * 392 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 21194 = 944) (by decide : step^[15] 944 = 252)) (by decide : step^[15] 252 = 814)) (by decide : step^[15] 814 = 18)) (by decide : step^[12] 18 = 2))⟩
private theorem exists_393 :
    ∃ t : ℕ, step^[t] (2 * (27 * 393 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 21248 = 2836) (by decide : step^[15] 2836 = 72718)) (by decide : step^[15] 72718 = 38830)) (by decide : step^[15] 38830 = 82942)) (by decide : step^[15] 82942 = 354293)) (by decide : step^[15] 354293 = 4540090)) (by decide : step^[15] 4540090 = 202010)) (by decide : step^[15] 202010 = 35962)) (by decide : step^[15] 35962 = 3202)) (by decide : step^[15] 3202 = 862)) (by decide : step^[15] 862 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_394 :
    ∃ t : ℕ, step^[t] (2 * (27 * 394 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 21302 = 45502) (by decide : step^[15] 45502 = 97186)) (by decide : step^[15] 97186 = 1082)) (by decide : step^[15] 1082 = 24)) (by decide : step^[14] 24 = 2))⟩
private theorem exists_395 :
    ∃ t : ℕ, step^[t] (2 * (27 * 395 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 21356 = 950) (by decide : step^[15] 950 = 42)) (by decide : step^[2] 42 = 2))⟩
private theorem exists_396 :
    ∃ t : ℕ, step^[t] (2 * (27 * 396 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 21410 = 953) (by decide : step^[15] 953 = 42)) (by decide : step^[2] 42 = 2))⟩
private theorem exists_397 :
    ∃ t : ℕ, step^[t] (2 * (27 * 397 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 21464 = 239) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_398 :
    ∃ t : ℕ, step^[t] (2 * (27 * 398 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 21518 = 957) (by decide : step^[15] 957 = 6142)) (by decide : step^[15] 6142 = 26243)) (by decide : step^[15] 26243 = 56051)) (by decide : step^[15] 56051 = 59856)) (by decide : step^[15] 59856 = 15980)) (by decide : step^[15] 15980 = 355)) (by decide : step^[15] 355 = 95)) (by decide : step^[15] 95 = 102)) (by decide : step^[15] 102 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_399 :
    ∃ t : ℕ, step^[t] (2 * (27 * 399 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 21572 = 23037) (by decide : step^[15] 23037 = 6150)) (by decide : step^[15] 6150 = 1646)) (by decide : step^[15] 1646 = 293)) (by decide : step^[15] 293 = 322)) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_400 :
    ∃ t : ℕ, step^[t] (2 * (27 * 400 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 21626 = 1925) (by decide : step^[15] 1925 = 1030)) (by decide : step^[15] 1030 = 23)) (by decide : step^[15] 23 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_401 :
    ∃ t : ℕ, step^[t] (2 * (27 * 401 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 21680 = 138922) (by decide : step^[15] 138922 = 21)) (by decide : step^[15] 21 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_402 :
    ∃ t : ℕ, step^[t] (2 * (27 * 402 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 21734 = 23218) (by decide : step^[15] 23218 = 258)) (by decide : step^[15] 258 = 142)) (by decide : step^[15] 142 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_403 :
    ∃ t : ℕ, step^[t] (2 * (27 * 403 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 21788 = 2908) (by decide : step^[15] 2908 = 778)) (by decide : step^[15] 778 = 35)) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_404 :
    ∃ t : ℕ, step^[t] (2 * (27 * 404 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 21842 = 46655) (by decide : step^[15] 46655 = 1195742)) (by decide : step^[15] 1195742 = 2553802)) (by decide : step^[15] 2553802 = 4734)) (by decide : step^[15] 4734 = 20230)) (by decide : step^[15] 20230 = 450)) (by decide : step^[15] 450 = 485)) (by decide : step^[15] 485 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_405 :
    ∃ t : ℕ, step^[t] (2 * (27 * 405 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 21896 = 974) (by decide : step^[15] 974 = 2086)) (by decide : step^[15] 2086 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_406 :
    ∃ t : ℕ, step^[t] (2 * (27 * 406 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 21950 = 1953) (by decide : step^[15] 1953 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_407 :
    ∃ t : ℕ, step^[t] (2 * (27 * 407 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 22004 = 563974) (by decide : step^[15] 563974 = 1045)) (by decide : step^[15] 1045 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_408 :
    ∃ t : ℕ, step^[t] (2 * (27 * 408 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 22058 = 250) (by decide : step^[15] 250 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_409 :
    ∃ t : ℕ, step^[t] (2 * (27 * 409 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 22112 = 20) (by decide : step^[15] 20 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_410 :
    ∃ t : ℕ, step^[t] (2 * (27 * 410 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 22166 = 494) (by decide : step^[15] 494 = 44)) (by decide : step^[15] 44 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_411 :
    ∃ t : ℕ, step^[t] (2 * (27 * 411 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 22220 = 1977) (by decide : step^[15] 1977 = 530)) (by decide : step^[15] 530 = 286)) (by decide : step^[15] 286 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_412 :
    ∃ t : ℕ, step^[t] (2 * (27 * 412 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 22274 = 5948) (by decide : step^[15] 5948 = 6353)) (by decide : step^[15] 6353 = 6790)) (by decide : step^[15] 6790 = 302)) (by decide : step^[8] 302 = 2))⟩
private theorem exists_413 :
    ∃ t : ℕ, step^[t] (2 * (27 * 413 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 22328 = 41) (by decide : step^[15] 41 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_414 :
    ∃ t : ℕ, step^[t] (2 * (27 * 414 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 22382 = 166) (by decide : step^[15] 166 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_415 :
    ∃ t : ℕ, step^[t] (2 * (27 * 415 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 22436 = 23962) (by decide : step^[15] 23962 = 89)) (by decide : step^[15] 89 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_416 :
    ∃ t : ℕ, step^[t] (2 * (27 * 416 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 22490 = 12014) (by decide : step^[15] 12014 = 1070)) (by decide : step^[13] 1070 = 2))⟩
private theorem exists_417 :
    ∃ t : ℕ, step^[t] (2 * (27 * 417 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 22544 = 12038) (by decide : step^[15] 12038 = 536)) (by decide : step^[12] 536 = 2))⟩
private theorem exists_418 :
    ∃ t : ℕ, step^[t] (2 * (27 * 418 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 22598 = 3) (by decide : step^[9] 3 = 2))⟩
private theorem exists_419 :
    ∃ t : ℕ, step^[t] (2 * (27 * 419 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 22652 = 24191) (by decide : step^[15] 24191 = 103335)) (by decide : step^[15] 103335 = 110350)) (by decide : step^[15] 110350 = 4910)) (by decide : step^[15] 4910 = 110)) (by decide : step^[15] 110 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_420 :
    ∃ t : ℕ, step^[t] (2 * (27 * 420 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 22706 = 12130) (by decide : step^[12] 12130 = 2))⟩
private theorem exists_421 :
    ∃ t : ℕ, step^[t] (2 * (27 * 421 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 22760 = 506) (by decide : step^[15] 506 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_422 :
    ∃ t : ℕ, step^[t] (2 * (27 * 422 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 22814 = 2030) (by decide : step^[15] 2030 = 90)) (by decide : step^[9] 90 = 2))⟩
private theorem exists_423 :
    ∃ t : ℕ, step^[t] (2 * (27 * 423 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 22868 = 1172230) (by decide : step^[15] 1172230 = 26079)) (by decide : step^[15] 26079 = 668402)) (by decide : step^[15] 668402 = 713771)) (by decide : step^[15] 713771 = 15879)) (by decide : step^[15] 15879 = 706)) (by decide : step^[15] 706 = 190)) (by decide : step^[15] 190 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_424 :
    ∃ t : ℕ, step^[t] (2 * (27 * 424 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 22922 = 42) (by decide : step^[2] 42 = 2))⟩
private theorem exists_425 :
    ∃ t : ℕ, step^[t] (2 * (27 * 425 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 22976 = 6134) (by decide : step^[15] 6134 = 1638)) (by decide : step^[15] 1638 = 74)) (by decide : step^[13] 74 = 2))⟩
private theorem exists_426 :
    ∃ t : ℕ, step^[t] (2 * (27 * 426 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 23030 = 24596) (by decide : step^[15] 24596 = 315202)) (by decide : step^[15] 315202 = 3506)) (by decide : step^[15] 3506 = 78)) (by decide : step^[15] 78 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_427 :
    ∃ t : ℕ, step^[t] (2 * (27 * 427 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 23084 = 513) (by decide : step^[15] 513 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_428 :
    ∃ t : ℕ, step^[t] (2 * (27 * 428 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 23138 = 6182) (by decide : step^[15] 6182 = 275)) (by decide : step^[15] 275 = 24)) (by decide : step^[14] 24 = 2))⟩
private theorem exists_429 :
    ∃ t : ℕ, step^[t] (2 * (27 * 429 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 23192 = 3096) (by decide : step^[15] 3096 = 1655)) (by decide : step^[15] 1655 = 84886)) (by decide : step^[15] 84886 = 22666)) (by decide : step^[15] 22666 = 506)) (by decide : step^[15] 506 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_430 :
    ∃ t : ℕ, step^[t] (2 * (27 * 430 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 23246 = 49652) (by decide : step^[15] 49652 = 1272562)) (by decide : step^[15] 1272562 = 1358936)) (by decide : step^[15] 1358936 = 362794)) (by decide : step^[15] 362794 = 32290)) (by decide : step^[15] 32290 = 1437)) (by decide : step^[15] 1437 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_431 :
    ∃ t : ℕ, step^[t] (2 * (27 * 431 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 23300 = 12442) (by decide : step^[15] 12442 = 554)) (by decide : step^[8] 554 = 2))⟩
private theorem exists_432 :
    ∃ t : ℕ, step^[t] (2 * (27 * 432 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 23354 = 49894) (by decide : step^[15] 49894 = 2220)) (by decide : step^[15] 2220 = 1187)) (by decide : step^[15] 1187 = 30454)) (by decide : step^[15] 30454 = 16262)) (by decide : step^[15] 16262 = 17374)) (by decide : step^[15] 17374 = 18555)) (by decide : step^[15] 18555 = 39634)) (by decide : step^[15] 39634 = 3527)) (by decide : step^[15] 3527 = 78)) (by decide : step^[15] 78 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_433 :
    ∃ t : ℕ, step^[t] (2 * (27 * 433 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 23408 = 24998) (by decide : step^[15] 24998 = 4450)) (by decide : step^[15] 4450 = 598)) (by decide : step^[15] 598 = 646)) (by decide : step^[15] 646 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_434 :
    ∃ t : ℕ, step^[t] (2 * (27 * 434 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 23462 = 12530) (by decide : step^[15] 12530 = 6692)) (by decide : step^[15] 6692 = 595)) (by decide : step^[15] 595 = 636)) (by decide : step^[15] 636 = 682)) (by decide : step^[4] 682 = 2))⟩
private theorem exists_435 :
    ∃ t : ℕ, step^[t] (2 * (27 * 435 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 23516 = 261) (by decide : step^[15] 261 = 23)) (by decide : step^[15] 23 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_436 :
    ∃ t : ℕ, step^[t] (2 * (27 * 436 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 23570 = 524) (by decide : step^[15] 524 = 562)) (by decide : step^[15] 562 = 50)) (by decide : step^[15] 50 = 2))⟩
private theorem exists_437 :
    ∃ t : ℕ, step^[t] (2 * (27 * 437 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 23624 = 12615) (by decide : step^[15] 12615 = 26945)) (by decide : step^[15] 26945 = 50)) (by decide : step^[15] 50 = 2))⟩
private theorem exists_438 :
    ∃ t : ℕ, step^[t] (2 * (27 * 438 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 23678 = 4214) (by decide : step^[15] 4214 = 2254)) (by decide : step^[15] 2254 = 2409)) (by decide : step^[15] 2409 = 430)) (by decide : step^[15] 430 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_439 :
    ∃ t : ℕ, step^[t] (2 * (27 * 439 + 13)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 23732 = 3) (by decide : step^[9] 3 = 2))⟩
private theorem exists_440 :
    ∃ t : ℕ, step^[t] (2 * (27 * 440 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 23786 = 1059) (by decide : step^[15] 1059 = 6794)) (by decide : step^[15] 6794 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_441 :
    ∃ t : ℕ, step^[t] (2 * (27 * 441 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 23840 = 6370) (by decide : step^[15] 6370 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_442 :
    ∃ t : ℕ, step^[t] (2 * (27 * 442 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 23894 = 6380) (by decide : step^[15] 6380 = 854)) (by decide : step^[15] 854 = 458)) (by decide : step^[15] 458 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_443 :
    ∃ t : ℕ, step^[t] (2 * (27 * 443 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 23948 = 25575) (by decide : step^[15] 25575 = 189)) (by decide : step^[15] 189 = 1222)) (by decide : step^[15] 1222 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_444 :
    ∃ t : ℕ, step^[t] (2 * (27 * 444 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 24002 = 12818) (by decide : step^[15] 12818 = 142)) (by decide : step^[15] 142 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_445 :
    ∃ t : ℕ, step^[t] (2 * (27 * 445 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 24056 = 2141) (by decide : step^[15] 2141 = 190)) (by decide : step^[15] 190 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_446 :
    ∃ t : ℕ, step^[t] (2 * (27 * 446 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 24110 = 4292) (by decide : step^[15] 4292 = 2292)) (by decide : step^[15] 2292 = 1224)) (by decide : step^[15] 1224 = 166)) (by decide : step^[15] 166 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_447 :
    ∃ t : ℕ, step^[t] (2 * (27 * 447 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 24164 = 25810) (by decide : step^[15] 25810 = 27566)) (by decide : step^[15] 27566 = 2453)) (by decide : step^[15] 2453 = 54)) (by decide : step^[15] 54 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_448 :
    ∃ t : ℕ, step^[t] (2 * (27 * 448 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 24218 = 2156) (by decide : step^[15] 2156 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_449 :
    ∃ t : ℕ, step^[t] (2 * (27 * 449 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 24272 = 19442) (by decide : step^[15] 19442 = 432)) (by decide : step^[15] 432 = 231)) (by decide : step^[15] 231 = 20)) (by decide : step^[15] 20 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_450 :
    ∃ t : ℕ, step^[t] (2 * (27 * 450 + 13)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 24326 = 542) (by decide : step^[15] 542 = 24)) (by decide : step^[14] 24 = 2))⟩

private theorem block_301_325 (i : ℕ) (hlo : 301 ≤ i) (hhi : i ≤ 325) :
    ∃ t : ℕ, step^[t] (2 * (27 * i + 13)) = 2 := by
  interval_cases i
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
private theorem block_326_350 (i : ℕ) (hlo : 326 ≤ i) (hhi : i ≤ 350) :
    ∃ t : ℕ, step^[t] (2 * (27 * i + 13)) = 2 := by
  interval_cases i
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
private theorem block_351_375 (i : ℕ) (hlo : 351 ≤ i) (hhi : i ≤ 375) :
    ∃ t : ℕ, step^[t] (2 * (27 * i + 13)) = 2 := by
  interval_cases i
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
private theorem block_376_400 (i : ℕ) (hlo : 376 ≤ i) (hhi : i ≤ 400) :
    ∃ t : ℕ, step^[t] (2 * (27 * i + 13)) = 2 := by
  interval_cases i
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
private theorem block_401_425 (i : ℕ) (hlo : 401 ≤ i) (hhi : i ≤ 425) :
    ∃ t : ℕ, step^[t] (2 * (27 * i + 13)) = 2 := by
  interval_cases i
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
private theorem block_426_450 (i : ℕ) (hlo : 426 ≤ i) (hhi : i ≤ 450) :
    ∃ t : ℕ, step^[t] (2 * (27 * i + 13)) = 2 := by
  interval_cases i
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

private theorem of_range (i : ℕ) (hlo : 301 ≤ i) (hN : i ≤ 450) :
    ∃ t : ℕ, step^[t] (2 * (27 * i + 13)) = 2 := by
  rcases Nat.lt_or_ge i 326 with h326 | h326
  · exact block_301_325 i hlo (Nat.lt_succ_iff.mp h326)
  rcases Nat.lt_or_ge i 351 with h351 | h351
  · exact block_326_350 i h326 (Nat.lt_succ_iff.mp h351)
  rcases Nat.lt_or_ge i 376 with h376 | h376
  · exact block_351_375 i h351 (Nat.lt_succ_iff.mp h376)
  rcases Nat.lt_or_ge i 401 with h401 | h401
  · exact block_376_400 i h376 (Nat.lt_succ_iff.mp h401)
  rcases Nat.lt_or_ge i 426 with h426 | h426
  · exact block_401_425 i h401 (Nat.lt_succ_iff.mp h426)
  exact block_426_450 i h426 hN

def H1 : Prop := ∀ i : ℕ, 300 < i → i ≤ 450 → ∃ t : ℕ, step^[t] (2 * (27 * i + 13)) = 2

def H2 : Prop := ∀ i : ℕ, 450 < i → ∃ t : ℕ, step^[t] (2 * (27 * i + 13)) = 2

theorem H1_holds : H1 := by
  intro i hlo hhi
  have hl : 301 ≤ i := by omega
  exact of_range i hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a401314_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 i hlo
  by_cases hle : i ≤ 450
  · exact h1 i hlo hle
  · exact h2 i (by omega)

end OMA.R_oeis_a401314_R2_H2_R1_H1_R1_H2_R1_H2_R1
