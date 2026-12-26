import OMAReductions.R_oeis_a401314_R2_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a401314.R2.H1.R1.H2.R1.H2.R1 at i = 450 (cases in [301, 450]). -/

namespace OMA.R_oeis_a401314_R2_H1_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a401314

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private theorem exists_301 :
    ∃ t : ℕ, step^[t] (2 * (54 * 301 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 32542 = 17378) (by decide : step^[15] 17378 = 32)) (by decide : step^[15] 32 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_302 :
    ∃ t : ℕ, step^[t] (2 * (54 * 302 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 32650 = 2914) (by decide : step^[15] 2914 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_303 :
    ∃ t : ℕ, step^[t] (2 * (54 * 303 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 32758 = 17492) (by decide : step^[15] 17492 = 448334)) (by decide : step^[15] 448334 = 119691)) (by decide : step^[15] 119691 = 511270)) (by decide : step^[15] 511270 = 3791)) (by decide : step^[15] 3791 = 97186)) (by decide : step^[15] 97186 = 1082)) (by decide : step^[15] 1082 = 24)) (by decide : step^[14] 24 = 2))⟩
private theorem exists_304 :
    ∃ t : ℕ, step^[t] (2 * (54 * 304 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 32866 = 731) (by decide : step^[15] 731 = 3130)) (by decide : step^[15] 3130 = 142)) (by decide : step^[15] 142 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_305 :
    ∃ t : ℕ, step^[t] (2 * (54 * 305 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 32974 = 35214) (by decide : step^[15] 35214 = 783)) (by decide : step^[15] 783 = 418)) (by decide : step^[15] 418 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_306 :
    ∃ t : ℕ, step^[t] (2 * (54 * 306 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 33082 = 1472) (by decide : step^[15] 1472 = 393)) (by decide : step^[15] 393 = 422)) (by decide : step^[15] 422 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_307 :
    ∃ t : ℕ, step^[t] (2 * (54 * 307 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 33190 = 2954) (by decide : step^[11] 2954 = 2))⟩
private theorem exists_308 :
    ∃ t : ℕ, step^[t] (2 * (54 * 308 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 33298 = 17782) (by decide : step^[15] 17782 = 18994)) (by decide : step^[15] 18994 = 20290)) (by decide : step^[15] 20290 = 226)) (by decide : step^[5] 226 = 2))⟩
private theorem exists_309 :
    ∃ t : ℕ, step^[t] (2 * (54 * 309 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 33406 = 142702) (by decide : step^[15] 142702 = 6349)) (by decide : step^[15] 6349 = 13562)) (by decide : step^[15] 13562 = 28978)) (by decide : step^[15] 28978 = 15478)) (by decide : step^[15] 15478 = 344)) (by decide : step^[15] 344 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_310 :
    ∃ t : ℕ, step^[t] (2 * (54 * 310 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 33514 = 250) (by decide : step^[15] 250 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_311 :
    ∃ t : ℕ, step^[t] (2 * (54 * 311 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 33622 = 17954) (by decide : step^[15] 17954 = 66)) (by decide : step^[15] 66 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_312 :
    ∃ t : ℕ, step^[t] (2 * (54 * 312 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 33730 = 750) (by decide : step^[15] 750 = 134)) (by decide : step^[15] 134 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_313 :
    ∃ t : ℕ, step^[t] (2 * (54 * 313 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 33838 = 125) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_314 :
    ∃ t : ℕ, step^[t] (2 * (54 * 314 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 33946 = 6046) (by decide : step^[15] 6046 = 1076)) (by decide : step^[15] 1076 = 2302)) (by decide : step^[15] 2302 = 4920)) (by decide : step^[15] 4920 = 4)) (by decide : step^[11] 4 = 2))⟩
private theorem exists_315 :
    ∃ t : ℕ, step^[t] (2 * (54 * 315 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 34054 = 31) (by decide : step^[15] 31 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_316 :
    ∃ t : ℕ, step^[t] (2 * (54 * 316 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 34162 = 1520) (by decide : step^[15] 1520 = 812)) (by decide : step^[15] 812 = 218)) (by decide : step^[15] 218 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_317 :
    ∃ t : ℕ, step^[t] (2 * (54 * 317 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 34270 = 73196) (by decide : step^[15] 73196 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_318 :
    ∃ t : ℕ, step^[t] (2 * (54 * 318 + 17)) = 2 :=
  ⟨_, (by decide : step^[15] 34378 = 2)⟩
private theorem exists_319 :
    ∃ t : ℕ, step^[t] (2 * (54 * 319 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 34486 = 9207) (by decide : step^[15] 9207 = 19666)) (by decide : step^[15] 19666 = 42010)) (by decide : step^[15] 42010 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_320 :
    ∃ t : ℕ, step^[t] (2 * (54 * 320 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 34594 = 192) (by decide : step^[15] 192 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_321 :
    ∃ t : ℕ, step^[t] (2 * (54 * 321 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 34702 = 18530) (by decide : step^[15] 18530 = 826)) (by decide : step^[15] 826 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_322 :
    ∃ t : ℕ, step^[t] (2 * (54 * 322 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 34810 = 148714) (by decide : step^[15] 148714 = 551)) (by decide : step^[15] 551 = 98)) (by decide : step^[15] 98 = 2))⟩
private theorem exists_323 :
    ∃ t : ℕ, step^[t] (2 * (54 * 323 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 34918 = 129) (by decide : step^[15] 129 = 142)) (by decide : step^[15] 142 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_324 :
    ∃ t : ℕ, step^[t] (2 * (54 * 324 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 35026 = 1558) (by decide : step^[15] 1558 = 69)) (by decide : step^[15] 69 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_325 :
    ∃ t : ℕ, step^[t] (2 * (54 * 325 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 35134 = 75041) (by decide : step^[15] 75041 = 278)) (by decide : step^[15] 278 = 12)) (by decide : step^[14] 12 = 2))⟩
private theorem exists_326 :
    ∃ t : ℕ, step^[t] (2 * (54 * 326 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 35242 = 131) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_327 :
    ∃ t : ℕ, step^[t] (2 * (54 * 327 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 35350 = 786) (by decide : step^[15] 786 = 422)) (by decide : step^[15] 422 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_328 :
    ∃ t : ℕ, step^[t] (2 * (54 * 328 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 35458 = 789) (by decide : step^[15] 789 = 35)) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_329 :
    ∃ t : ℕ, step^[t] (2 * (54 * 329 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 35566 = 3165) (by decide : step^[15] 3165 = 3381)) (by decide : step^[15] 3381 = 37)) (by decide : step^[6] 37 = 2))⟩
private theorem exists_330 :
    ∃ t : ℕ, step^[t] (2 * (54 * 330 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 35674 = 794) (by decide : step^[15] 794 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_331 :
    ∃ t : ℕ, step^[t] (2 * (54 * 331 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 35782 = 134) (by decide : step^[15] 134 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_332 :
    ∃ t : ℕ, step^[t] (2 * (54 * 332 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 35890 = 3194) (by decide : step^[15] 3194 = 286)) (by decide : step^[15] 286 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_333 :
    ∃ t : ℕ, step^[t] (2 * (54 * 333 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 35998 = 6407) (by decide : step^[15] 6407 = 1140)) (by decide : step^[15] 1140 = 609)) (by decide : step^[15] 609 = 13)) (by decide : step^[15] 13 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_334 :
    ∃ t : ℕ, step^[t] (2 * (54 * 334 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 36106 = 9646) (by decide : step^[15] 9646 = 429)) (by decide : step^[15] 429 = 2758)) (by decide : step^[15] 2758 = 62)) (by decide : step^[15] 62 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_335 :
    ∃ t : ℕ, step^[t] (2 * (54 * 335 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 36214 = 1611) (by decide : step^[11] 1611 = 2))⟩
private theorem exists_336 :
    ∃ t : ℕ, step^[t] (2 * (54 * 336 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 36322 = 3238) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_337 :
    ∃ t : ℕ, step^[t] (2 * (54 * 337 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 36430 = 38906) (by decide : step^[15] 38906 = 166210)) (by decide : step^[15] 166210 = 88748)) (by decide : step^[15] 88748 = 493)) (by decide : step^[15] 493 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_338 :
    ∃ t : ℕ, step^[t] (2 * (54 * 338 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 36538 = 1626) (by decide : step^[15] 1626 = 18)) (by decide : step^[12] 18 = 2))⟩
private theorem exists_339 :
    ∃ t : ℕ, step^[t] (2 * (54 * 339 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 36646 = 3262) (by decide : step^[15] 3262 = 290)) (by decide : step^[15] 290 = 322)) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_340 :
    ∃ t : ℕ, step^[t] (2 * (54 * 340 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 36754 = 1635) (by decide : step^[15] 1635 = 874)) (by decide : step^[15] 874 = 80)) (by decide : step^[15] 80 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_341 :
    ∃ t : ℕ, step^[t] (2 * (54 * 341 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 36862 = 157463) (by decide : step^[15] 157463 = 4035634)) (by decide : step^[15] 4035634 = 179564)) (by decide : step^[15] 179564 = 15982)) (by decide : step^[15] 15982 = 1422)) (by decide : step^[15] 1422 = 382)) (by decide : step^[15] 382 = 410)) (by decide : step^[15] 410 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_342 :
    ∃ t : ℕ, step^[t] (2 * (54 * 342 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 36970 = 70) (by decide : step^[7] 70 = 2))⟩
private theorem exists_343 :
    ∃ t : ℕ, step^[t] (2 * (54 * 343 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 37078 = 19799) (by decide : step^[15] 19799 = 1762)) (by decide : step^[15] 1762 = 80)) (by decide : step^[15] 80 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_344 :
    ∃ t : ℕ, step^[t] (2 * (54 * 344 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 37186 = 19858) (by decide : step^[15] 19858 = 73)) (by decide : step^[15] 73 = 322)) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_345 :
    ∃ t : ℕ, step^[t] (2 * (54 * 345 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 37294 = 1659) (by decide : step^[15] 1659 = 74)) (by decide : step^[13] 74 = 2))⟩
private theorem exists_346 :
    ∃ t : ℕ, step^[t] (2 * (54 * 346 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 37402 = 69) (by decide : step^[15] 69 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_347 :
    ∃ t : ℕ, step^[t] (2 * (54 * 347 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 37510 = 40066) (by decide : step^[15] 40066 = 111)) (by decide : step^[15] 111 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_348 :
    ∃ t : ℕ, step^[t] (2 * (54 * 348 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 37618 = 40175) (by decide : step^[15] 40175 = 171611)) (by decide : step^[15] 171611 = 15271)) (by decide : step^[15] 15271 = 8154)) (by decide : step^[15] 8154 = 181)) (by decide : step^[15] 181 = 98)) (by decide : step^[15] 98 = 2))⟩
private theorem exists_349 :
    ∃ t : ℕ, step^[t] (2 * (54 * 349 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 37726 = 20146) (by decide : step^[15] 20146 = 898)) (by decide : step^[15] 898 = 970)) (by decide : step^[15] 970 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_350 :
    ∃ t : ℕ, step^[t] (2 * (54 * 350 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 37834 = 842) (by decide : step^[15] 842 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_351 :
    ∃ t : ℕ, step^[t] (2 * (54 * 351 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 37942 = 3376) (by decide : step^[15] 3376 = 902)) (by decide : step^[15] 902 = 1942)) (by decide : step^[15] 1942 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_352 :
    ∃ t : ℕ, step^[t] (2 * (54 * 352 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 38050 = 40642) (by decide : step^[15] 40642 = 10851)) (by decide : step^[15] 10851 = 11590)) (by decide : step^[15] 11590 = 1032)) (by decide : step^[15] 1032 = 23)) (by decide : step^[15] 23 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_353 :
    ∃ t : ℕ, step^[t] (2 * (54 * 353 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 38158 = 850) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_354 :
    ∃ t : ℕ, step^[t] (2 * (54 * 354 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 38266 = 3406) (by decide : step^[15] 3406 = 151)) (by decide : step^[15] 151 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_355 :
    ∃ t : ℕ, step^[t] (2 * (54 * 355 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 38374 = 81970) (by decide : step^[15] 81970 = 3647)) (by decide : step^[15] 3647 = 93494)) (by decide : step^[15] 93494 = 99842)) (by decide : step^[15] 99842 = 555)) (by decide : step^[15] 555 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_356 :
    ∃ t : ℕ, step^[t] (2 * (54 * 356 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 38482 = 41098) (by decide : step^[15] 41098 = 1834)) (by decide : step^[15] 1834 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_357 :
    ∃ t : ℕ, step^[t] (2 * (54 * 357 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 38590 = 3434) (by decide : step^[15] 3434 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_358 :
    ∃ t : ℕ, step^[t] (2 * (54 * 358 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 38698 = 1726) (by decide : step^[15] 1726 = 154)) (by decide : step^[14] 154 = 2))⟩
private theorem exists_359 :
    ∃ t : ℕ, step^[t] (2 * (54 * 359 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 38806 = 1727) (by decide : step^[15] 1727 = 3690)) (by decide : step^[15] 3690 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_360 :
    ∃ t : ℕ, step^[t] (2 * (54 * 360 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 38914 = 216) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_361 :
    ∃ t : ℕ, step^[t] (2 * (54 * 361 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 39022 = 6945) (by decide : step^[15] 6945 = 154)) (by decide : step^[14] 154 = 2))⟩
private theorem exists_362 :
    ∃ t : ℕ, step^[t] (2 * (54 * 362 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 39130 = 83590) (by decide : step^[15] 83590 = 44638)) (by decide : step^[15] 44638 = 11918)) (by decide : step^[15] 11918 = 12730)) (by decide : step^[15] 12730 = 2267)) (by decide : step^[15] 2267 = 4846)) (by decide : step^[15] 4846 = 863)) (by decide : step^[15] 863 = 922)) (by decide : step^[15] 922 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_363 :
    ∃ t : ℕ, step^[t] (2 * (54 * 363 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 39238 = 1746) (by decide : step^[15] 1746 = 1870)) (by decide : step^[15] 1870 = 41)) (by decide : step^[15] 41 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_364 :
    ∃ t : ℕ, step^[t] (2 * (54 * 364 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 39346 = 1751) (by decide : step^[15] 1751 = 1871)) (by decide : step^[15] 1871 = 47978)) (by decide : step^[15] 47978 = 178)) (by decide : step^[15] 178 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_365 :
    ∃ t : ℕ, step^[t] (2 * (54 * 365 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 39454 = 878) (by decide : step^[15] 878 = 78)) (by decide : step^[15] 78 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_366 :
    ∃ t : ℕ, step^[t] (2 * (54 * 366 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 39562 = 1761) (by decide : step^[15] 1761 = 3766)) (by decide : step^[15] 3766 = 2012)) (by decide : step^[15] 2012 = 1078)) (by decide : step^[15] 1078 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_367 :
    ∃ t : ℕ, step^[t] (2 * (54 * 367 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 39670 = 882) (by decide : step^[15] 882 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_368 :
    ∃ t : ℕ, step^[t] (2 * (54 * 368 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 39778 = 886) (by decide : step^[15] 886 = 39)) (by decide : step^[15] 39 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_369 :
    ∃ t : ℕ, step^[t] (2 * (54 * 369 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 39886 = 3549) (by decide : step^[15] 3549 = 158)) (by decide : step^[15] 158 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_370 :
    ∃ t : ℕ, step^[t] (2 * (54 * 370 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 39994 = 3562) (by decide : step^[15] 3562 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_371 :
    ∃ t : ℕ, step^[t] (2 * (54 * 371 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 40102 = 7138) (by decide : step^[15] 7138 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_372 :
    ∃ t : ℕ, step^[t] (2 * (54 * 372 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 40210 = 21471) (by decide : step^[15] 21471 = 45858)) (by decide : step^[15] 45858 = 510)) (by decide : step^[15] 510 = 2186)) (by decide : step^[15] 2186 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_373 :
    ∃ t : ℕ, step^[t] (2 * (54 * 373 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 40318 = 43056) (by decide : step^[15] 43056 = 45980)) (by decide : step^[15] 45980 = 24551)) (by decide : step^[15] 24551 = 52438)) (by decide : step^[15] 52438 = 14000)) (by decide : step^[15] 14000 = 311)) (by decide : step^[15] 311 = 166)) (by decide : step^[15] 166 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_374 :
    ∃ t : ℕ, step^[t] (2 * (54 * 374 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 40426 = 3599) (by decide : step^[15] 3599 = 92266)) (by decide : step^[15] 92266 = 85)) (by decide : step^[15] 85 = 23)) (by decide : step^[15] 23 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_375 :
    ∃ t : ℕ, step^[t] (2 * (54 * 375 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 40534 = 902) (by decide : step^[15] 902 = 1942)) (by decide : step^[15] 1942 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_376 :
    ∃ t : ℕ, step^[t] (2 * (54 * 376 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 40642 = 10851) (by decide : step^[15] 10851 = 11590)) (by decide : step^[15] 11590 = 1032)) (by decide : step^[15] 1032 = 23)) (by decide : step^[15] 23 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_377 :
    ∃ t : ℕ, step^[t] (2 * (54 * 377 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 40750 = 75) (by decide : step^[7] 75 = 2))⟩
private theorem exists_378 :
    ∃ t : ℕ, step^[t] (2 * (54 * 378 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 40858 = 909) (by decide : step^[15] 909 = 46654)) (by decide : step^[15] 46654 = 99646)) (by decide : step^[15] 99646 = 212822)) (by decide : step^[15] 212822 = 56818)) (by decide : step^[15] 56818 = 2528)) (by decide : step^[15] 2528 = 338)) (by decide : step^[15] 338 = 728)) (by decide : step^[15] 728 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_379 :
    ∃ t : ℕ, step^[t] (2 * (54 * 379 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 40966 = 10942) (by decide : step^[15] 10942 = 974)) (by decide : step^[15] 974 = 2086)) (by decide : step^[15] 2086 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_380 :
    ∃ t : ℕ, step^[t] (2 * (54 * 380 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 41074 = 228) (by decide : step^[15] 228 = 62)) (by decide : step^[15] 62 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_381 :
    ∃ t : ℕ, step^[t] (2 * (54 * 381 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 41182 = 43979) (by decide : step^[15] 43979 = 3914)) (by decide : step^[15] 3914 = 174)) (by decide : step^[15] 174 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_382 :
    ∃ t : ℕ, step^[t] (2 * (54 * 382 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 41290 = 1837) (by decide : step^[15] 1837 = 981)) (by decide : step^[15] 981 = 6298)) (by decide : step^[15] 6298 = 562)) (by decide : step^[15] 562 = 50)) (by decide : step^[15] 50 = 2))⟩
private theorem exists_383 :
    ∃ t : ℕ, step^[t] (2 * (54 * 383 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 41398 = 22106) (by decide : step^[15] 22106 = 492)) (by decide : step^[12] 492 = 2))⟩
private theorem exists_384 :
    ∃ t : ℕ, step^[t] (2 * (54 * 384 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 41506 = 154) (by decide : step^[14] 154 = 2))⟩
private theorem exists_385 :
    ∃ t : ℕ, step^[t] (2 * (54 * 385 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 41614 = 44441) (by decide : step^[15] 44441 = 7910)) (by decide : step^[15] 7910 = 176)) (by decide : step^[15] 176 = 47)) (by decide : step^[15] 47 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_386 :
    ∃ t : ℕ, step^[t] (2 * (54 * 386 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 41722 = 3713) (by decide : step^[15] 3713 = 3968)) (by decide : step^[15] 3968 = 44)) (by decide : step^[15] 44 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_387 :
    ∃ t : ℕ, step^[t] (2 * (54 * 387 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 41830 = 7450) (by decide : step^[15] 7450 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_388 :
    ∃ t : ℕ, step^[t] (2 * (54 * 388 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 41938 = 22394) (by decide : step^[15] 22394 = 47842)) (by decide : step^[15] 47842 = 1066)) (by decide : step^[15] 1066 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_389 :
    ∃ t : ℕ, step^[t] (2 * (54 * 389 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 42046 = 44902) (by decide : step^[15] 44902 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_390 :
    ∃ t : ℕ, step^[t] (2 * (54 * 390 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 42154 = 78) (by decide : step^[15] 78 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_391 :
    ∃ t : ℕ, step^[t] (2 * (54 * 391 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 42262 = 3761) (by decide : step^[15] 3761 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_392 :
    ∃ t : ℕ, step^[t] (2 * (54 * 392 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 42370 = 78) (by decide : step^[15] 78 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_393 :
    ∃ t : ℕ, step^[t] (2 * (54 * 393 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 42478 = 11342) (by decide : step^[15] 11342 = 252)) (by decide : step^[15] 252 = 814)) (by decide : step^[15] 814 = 18)) (by decide : step^[12] 18 = 2))⟩
private theorem exists_394 :
    ∃ t : ℕ, step^[t] (2 * (54 * 394 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 42586 = 39) (by decide : step^[15] 39 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_395 :
    ∃ t : ℕ, step^[t] (2 * (54 * 395 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 42694 = 158) (by decide : step^[15] 158 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_396 :
    ∃ t : ℕ, step^[t] (2 * (54 * 396 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 42802 = 1906) (by decide : step^[15] 1906 = 42)) (by decide : step^[2] 42 = 2))⟩
private theorem exists_397 :
    ∃ t : ℕ, step^[t] (2 * (54 * 397 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 42910 = 7637) (by decide : step^[15] 7637 = 2039)) (by decide : step^[15] 2039 = 2178)) (by decide : step^[15] 2178 = 24)) (by decide : step^[14] 24 = 2))⟩
private theorem exists_398 :
    ∃ t : ℕ, step^[t] (2 * (54 * 398 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 43018 = 958) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_399 :
    ∃ t : ℕ, step^[t] (2 * (54 * 399 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 43126 = 23030) (by decide : step^[15] 23030 = 24596)) (by decide : step^[15] 24596 = 315202)) (by decide : step^[15] 315202 = 3506)) (by decide : step^[15] 3506 = 78)) (by decide : step^[15] 78 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_400 :
    ∃ t : ℕ, step^[t] (2 * (54 * 400 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 43234 = 161) (by decide : step^[15] 161 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_401 :
    ∃ t : ℕ, step^[t] (2 * (54 * 401 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 43342 = 46286) (by decide : step^[15] 46286 = 49430)) (by decide : step^[15] 49430 = 2199)) (by decide : step^[15] 2199 = 14098)) (by decide : step^[15] 14098 = 7529)) (by decide : step^[15] 7529 = 1340)) (by decide : step^[15] 1340 = 716)) (by decide : step^[15] 716 = 2))⟩
private theorem exists_402 :
    ∃ t : ℕ, step^[t] (2 * (54 * 402 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 43450 = 3867) (by decide : step^[15] 3867 = 16523)) (by decide : step^[15] 16523 = 1470)) (by decide : step^[15] 1470 = 262)) (by decide : step^[15] 262 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_403 :
    ∃ t : ℕ, step^[t] (2 * (54 * 403 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 43558 = 3876) (by decide : step^[15] 3876 = 2070)) (by decide : step^[15] 2070 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_404 :
    ∃ t : ℕ, step^[t] (2 * (54 * 404 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 43666 = 23318) (by decide : step^[15] 23318 = 2075)) (by decide : step^[15] 2075 = 4434)) (by decide : step^[15] 4434 = 9476)) (by decide : step^[15] 9476 = 5062)) (by decide : step^[15] 5062 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_405 :
    ∃ t : ℕ, step^[t] (2 * (54 * 405 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 43774 = 93494) (by decide : step^[15] 93494 = 99842)) (by decide : step^[15] 99842 = 555)) (by decide : step^[15] 555 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_406 :
    ∃ t : ℕ, step^[t] (2 * (54 * 406 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 43882 = 1954) (by decide : step^[15] 1954 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_407 :
    ∃ t : ℕ, step^[t] (2 * (54 * 407 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 43990 = 46979) (by decide : step^[15] 46979 = 50170)) (by decide : step^[15] 50170 = 107162)) (by decide : step^[15] 107162 = 9537)) (by decide : step^[15] 9537 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_408 :
    ∃ t : ℕ, step^[t] (2 * (54 * 408 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 44098 = 490) (by decide : step^[13] 490 = 2))⟩
private theorem exists_409 :
    ∃ t : ℕ, step^[t] (2 * (54 * 409 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 44206 = 1967) (by decide : step^[15] 1967 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_410 :
    ∃ t : ℕ, step^[t] (2 * (54 * 410 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 44314 = 164) (by decide : step^[15] 164 = 178)) (by decide : step^[15] 178 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_411 :
    ∃ t : ℕ, step^[t] (2 * (54 * 411 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 44422 = 47446) (by decide : step^[15] 47446 = 12670)) (by decide : step^[15] 12670 = 1127)) (by decide : step^[15] 1127 = 2409)) (by decide : step^[15] 2409 = 430)) (by decide : step^[15] 430 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_412 :
    ∃ t : ℕ, step^[t] (2 * (54 * 412 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 44530 = 495) (by decide : step^[15] 495 = 1059)) (by decide : step^[15] 1059 = 6794)) (by decide : step^[15] 6794 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_413 :
    ∃ t : ℕ, step^[t] (2 * (54 * 413 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 44638 = 11918) (by decide : step^[15] 11918 = 12730)) (by decide : step^[15] 12730 = 2267)) (by decide : step^[15] 2267 = 4846)) (by decide : step^[15] 4846 = 863)) (by decide : step^[15] 863 = 922)) (by decide : step^[15] 922 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_414 :
    ∃ t : ℕ, step^[t] (2 * (54 * 414 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 44746 = 998) (by decide : step^[15] 998 = 89)) (by decide : step^[15] 89 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_415 :
    ∃ t : ℕ, step^[t] (2 * (54 * 415 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 44854 = 47902) (by decide : step^[15] 47902 = 177)) (by decide : step^[15] 177 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_416 :
    ∃ t : ℕ, step^[t] (2 * (54 * 416 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 44962 = 2002) (by decide : step^[15] 2002 = 2141)) (by decide : step^[15] 2141 = 190)) (by decide : step^[15] 190 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_417 :
    ∃ t : ℕ, step^[t] (2 * (54 * 417 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 45070 = 2006) (by decide : step^[15] 2006 = 2146)) (by decide : step^[13] 2146 = 2))⟩
private theorem exists_418 :
    ∃ t : ℕ, step^[t] (2 * (54 * 418 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 45178 = 4022) (by decide : step^[15] 4022 = 2150)) (by decide : step^[14] 2150 = 2))⟩
private theorem exists_419 :
    ∃ t : ℕ, step^[t] (2 * (54 * 419 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 45286 = 2015) (by decide : step^[15] 2015 = 4305)) (by decide : step^[15] 4305 = 383)) (by decide : step^[15] 383 = 19682)) (by decide : step^[15] 19682 = 18)) (by decide : step^[12] 18 = 2))⟩
private theorem exists_420 :
    ∃ t : ℕ, step^[t] (2 * (54 * 420 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 45394 = 96956) (by decide : step^[15] 96956 = 1242458)) (by decide : step^[15] 1242458 = 331702)) (by decide : step^[15] 331702 = 177110)) (by decide : step^[15] 177110 = 189134)) (by decide : step^[15] 189134 = 403946)) (by decide : step^[15] 403946 = 35950)) (by decide : step^[15] 35950 = 153574)) (by decide : step^[15] 153574 = 6833)) (by decide : step^[15] 6833 = 152)) (by decide : step^[15] 152 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_421 :
    ∃ t : ℕ, step^[t] (2 * (54 * 421 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 45502 = 97186) (by decide : step^[15] 97186 = 1082)) (by decide : step^[15] 1082 = 24)) (by decide : step^[14] 24 = 2))⟩
private theorem exists_422 :
    ∃ t : ℕ, step^[t] (2 * (54 * 422 + 17)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 45610 = 42) (by decide : step^[2] 42 = 2))⟩
private theorem exists_423 :
    ∃ t : ℕ, step^[t] (2 * (54 * 423 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 45718 = 1017) (by decide : step^[15] 1017 = 1088)) (by decide : step^[15] 1088 = 146)) (by decide : step^[15] 146 = 322)) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_424 :
    ∃ t : ℕ, step^[t] (2 * (54 * 424 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 45826 = 12238) (by decide : step^[15] 12238 = 544)) (by decide : step^[15] 544 = 74)) (by decide : step^[13] 74 = 2))⟩
private theorem exists_425 :
    ∃ t : ℕ, step^[t] (2 * (54 * 425 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 45934 = 340) (by decide : step^[15] 340 = 17494)) (by decide : step^[15] 17494 = 32)) (by decide : step^[15] 32 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_426 :
    ∃ t : ℕ, step^[t] (2 * (54 * 426 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 46042 = 2050) (by decide : step^[15] 2050 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_427 :
    ∃ t : ℕ, step^[t] (2 * (54 * 427 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 46150 = 85) (by decide : step^[15] 85 = 23)) (by decide : step^[15] 23 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_428 :
    ∃ t : ℕ, step^[t] (2 * (54 * 428 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 46258 = 2058) (by decide : step^[15] 2058 = 23)) (by decide : step^[15] 23 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_429 :
    ∃ t : ℕ, step^[t] (2 * (54 * 429 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 46366 = 99034) (by decide : step^[15] 99034 = 105766)) (by decide : step^[15] 105766 = 18826)) (by decide : step^[15] 18826 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_430 :
    ∃ t : ℕ, step^[t] (2 * (54 * 430 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 46474 = 21) (by decide : step^[15] 21 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_431 :
    ∃ t : ℕ, step^[t] (2 * (54 * 431 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 46582 = 24873) (by decide : step^[15] 24873 = 53126)) (by decide : step^[15] 53126 = 28370)) (by decide : step^[15] 28370 = 1262)) (by decide : step^[15] 1262 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_432 :
    ∃ t : ℕ, step^[t] (2 * (54 * 432 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 46690 = 2078) (by decide : step^[15] 2078 = 185)) (by decide : step^[15] 185 = 202)) (by decide : step^[15] 202 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_433 :
    ∃ t : ℕ, step^[t] (2 * (54 * 433 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 46798 = 99953) (by decide : step^[15] 99953 = 742)) (by decide : step^[15] 742 = 33)) (by decide : step^[15] 33 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_434 :
    ∃ t : ℕ, step^[t] (2 * (54 * 434 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 46906 = 50098) (by decide : step^[15] 50098 = 1115)) (by decide : step^[15] 1115 = 2384)) (by decide : step^[15] 2384 = 318)) (by decide : step^[15] 318 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_435 :
    ∃ t : ℕ, step^[t] (2 * (54 * 435 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 47014 = 50210) (by decide : step^[15] 50210 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_436 :
    ∃ t : ℕ, step^[t] (2 * (54 * 436 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 47122 = 50326) (by decide : step^[15] 50326 = 2240)) (by decide : step^[15] 2240 = 12)) (by decide : step^[14] 12 = 2))⟩
private theorem exists_437 :
    ∃ t : ℕ, step^[t] (2 * (54 * 437 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 47230 = 50438) (by decide : step^[15] 50438 = 93)) (by decide : step^[15] 93 = 202)) (by decide : step^[15] 202 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_438 :
    ∃ t : ℕ, step^[t] (2 * (54 * 438 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 47338 = 1054) (by decide : step^[15] 1054 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_439 :
    ∃ t : ℕ, step^[t] (2 * (54 * 439 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 47446 = 12670) (by decide : step^[15] 12670 = 1127)) (by decide : step^[15] 1127 = 2409)) (by decide : step^[15] 2409 = 430)) (by decide : step^[15] 430 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_440 :
    ∃ t : ℕ, step^[t] (2 * (54 * 440 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 47554 = 50786) (by decide : step^[15] 50786 = 1130)) (by decide : step^[9] 1130 = 2))⟩
private theorem exists_441 :
    ∃ t : ℕ, step^[t] (2 * (54 * 441 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 47662 = 353) (by decide : step^[15] 353 = 190)) (by decide : step^[15] 190 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_442 :
    ∃ t : ℕ, step^[t] (2 * (54 * 442 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 47770 = 8504) (by decide : step^[15] 8504 = 190)) (by decide : step^[15] 190 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_443 :
    ∃ t : ℕ, step^[t] (2 * (54 * 443 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 47878 = 177) (by decide : step^[15] 177 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_444 :
    ∃ t : ℕ, step^[t] (2 * (54 * 444 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 47986 = 44) (by decide : step^[15] 44 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_445 :
    ∃ t : ℕ, step^[t] (2 * (54 * 445 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 48094 = 51360) (by decide : step^[15] 51360 = 27430)) (by decide : step^[15] 27430 = 203)) (by decide : step^[15] 203 = 4)) (by decide : step^[11] 4 = 2))⟩
private theorem exists_446 :
    ∃ t : ℕ, step^[t] (2 * (54 * 446 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 48202 = 1072) (by decide : step^[15] 1072 = 573)) (by decide : step^[15] 573 = 153)) (by decide : step^[15] 153 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_447 :
    ∃ t : ℕ, step^[t] (2 * (54 * 447 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 48310 = 2149) (by decide : step^[15] 2149 = 1150)) (by decide : step^[15] 1150 = 102)) (by decide : step^[15] 102 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_448 :
    ∃ t : ℕ, step^[t] (2 * (54 * 448 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 48418 = 1077) (by decide : step^[15] 1077 = 13822)) (by decide : step^[15] 13822 = 59048)) (by decide : step^[15] 59048 = 126116)) (by decide : step^[15] 126116 = 33669)) (by decide : step^[15] 33669 = 17978)) (by decide : step^[15] 17978 = 800)) (by decide : step^[15] 800 = 215)) (by decide : step^[15] 215 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_449 :
    ∃ t : ℕ, step^[t] (2 * (54 * 449 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 48526 = 2159) (by decide : step^[15] 2159 = 4613)) (by decide : step^[15] 4613 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_450 :
    ∃ t : ℕ, step^[t] (2 * (54 * 450 + 17)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 48634 = 103882) (by decide : step^[15] 103882 = 192)) (by decide : step^[15] 192 = 106)) (by decide : step^[5] 106 = 2))⟩

private theorem block_301_325 (i : ℕ) (hlo : 301 ≤ i) (hhi : i ≤ 325) :
    ∃ t : ℕ, step^[t] (2 * (54 * i + 17)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (54 * i + 17)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (54 * i + 17)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (54 * i + 17)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (54 * i + 17)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (54 * i + 17)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (54 * i + 17)) = 2 := by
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

def H1 : Prop := ∀ i : ℕ, 300 < i → i ≤ 450 → ∃ t : ℕ, step^[t] (2 * (54 * i + 17)) = 2

def H2 : Prop := ∀ i : ℕ, 450 < i → ∃ t : ℕ, step^[t] (2 * (54 * i + 17)) = 2

theorem H1_holds : H1 := by
  intro i hlo hhi
  have hl : 301 ≤ i := by omega
  exact of_range i hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a401314_R2_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 i hlo
  by_cases hle : i ≤ 450
  · exact h1 i hlo hle
  · exact h2 i (by omega)

end OMA.R_oeis_a401314_R2_H1_R1_H2_R1_H2_R1_H2_R1
