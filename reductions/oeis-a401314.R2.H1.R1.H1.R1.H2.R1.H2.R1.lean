import OMAReductions.R_oeis_a401314_R2_H1_R1_H1_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a401314.R2.H1.R1.H1.R1.H2.R1 at i = 450 (cases in [301, 450]). -/

namespace OMA.R_oeis_a401314_R2_H1_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a401314

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private theorem exists_301 :
    ∃ t : ℕ, step^[t] (2 * (9 * 301 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 5432 = 485) (by decide : step^[15] 485 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_302 :
    ∃ t : ℕ, step^[t] (2 * (9 * 302 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 5450 = 11662) (by decide : step^[15] 11662 = 21)) (by decide : step^[15] 21 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_303 :
    ∃ t : ℕ, step^[t] (2 * (9 * 303 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 5468 = 1462) (by decide : step^[15] 1462 = 3130)) (by decide : step^[15] 3130 = 142)) (by decide : step^[15] 142 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_304 :
    ∃ t : ℕ, step^[t] (2 * (9 * 304 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 5486 = 488) (by decide : step^[15] 488 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_305 :
    ∃ t : ℕ, step^[t] (2 * (9 * 305 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 5504 = 735) (by decide : step^[15] 735 = 37726)) (by decide : step^[15] 37726 = 20146)) (by decide : step^[15] 20146 = 898)) (by decide : step^[15] 898 = 970)) (by decide : step^[15] 970 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_306 :
    ∃ t : ℕ, step^[t] (2 * (9 * 306 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 5522 = 20) (by decide : step^[15] 20 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_307 :
    ∃ t : ℕ, step^[t] (2 * (9 * 307 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 5540 = 246) (by decide : step^[15] 246 = 134)) (by decide : step^[15] 134 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_308 :
    ∃ t : ℕ, step^[t] (2 * (9 * 308 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 5558 = 11878) (by decide : step^[15] 11878 = 530)) (by decide : step^[15] 530 = 286)) (by decide : step^[15] 286 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_309 :
    ∃ t : ℕ, step^[t] (2 * (9 * 309 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 5576 = 746) (by decide : step^[11] 746 = 2))⟩
private theorem exists_310 :
    ∃ t : ℕ, step^[t] (2 * (9 * 310 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 5594 = 249) (by decide : step^[15] 249 = 538)) (by decide : step^[15] 538 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_311 :
    ∃ t : ℕ, step^[t] (2 * (9 * 311 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 5612 = 5) (by decide : step^[7] 5 = 2))⟩
private theorem exists_312 :
    ∃ t : ℕ, step^[t] (2 * (9 * 312 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 5630 = 24056) (by decide : step^[15] 24056 = 2141)) (by decide : step^[15] 2141 = 190)) (by decide : step^[15] 190 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_313 :
    ∃ t : ℕ, step^[t] (2 * (9 * 313 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 5648 = 6034) (by decide : step^[15] 6034 = 3226)) (by decide : step^[12] 3226 = 2))⟩
private theorem exists_314 :
    ∃ t : ℕ, step^[t] (2 * (9 * 314 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 5666 = 126) (by decide : step^[15] 126 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_315 :
    ∃ t : ℕ, step^[t] (2 * (9 * 315 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 5684 = 6071) (by decide : step^[15] 6071 = 12968)) (by decide : step^[15] 12968 = 27701)) (by decide : step^[15] 27701 = 354994)) (by decide : step^[15] 354994 = 1974)) (by decide : step^[15] 1974 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_316 :
    ∃ t : ℕ, step^[t] (2 * (9 * 316 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 5702 = 10) (by decide : step^[1] 10 = 2))⟩
private theorem exists_317 :
    ∃ t : ℕ, step^[t] (2 * (9 * 317 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 5720 = 3058) (by decide : step^[15] 3058 = 818)) (by decide : step^[15] 818 = 18)) (by decide : step^[12] 18 = 2))⟩
private theorem exists_318 :
    ∃ t : ℕ, step^[t] (2 * (9 * 318 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 5738 = 22) (by decide : step^[8] 22 = 2))⟩
private theorem exists_319 :
    ∃ t : ℕ, step^[t] (2 * (9 * 319 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 5756 = 3074) (by decide : step^[15] 3074 = 411)) (by decide : step^[15] 411 = 1762)) (by decide : step^[15] 1762 = 80)) (by decide : step^[15] 80 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_320 :
    ∃ t : ℕ, step^[t] (2 * (9 * 320 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 5774 = 3084) (by decide : step^[15] 3084 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_321 :
    ∃ t : ℕ, step^[t] (2 * (9 * 321 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 5792 = 130) (by decide : step^[15] 130 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_322 :
    ∃ t : ℕ, step^[t] (2 * (9 * 322 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 5810 = 130) (by decide : step^[15] 130 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_323 :
    ∃ t : ℕ, step^[t] (2 * (9 * 323 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 5828 = 6226) (by decide : step^[15] 6226 = 3326)) (by decide : step^[15] 3326 = 7107)) (by decide : step^[15] 7107 = 7594)) (by decide : step^[15] 7594 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_324 :
    ∃ t : ℕ, step^[t] (2 * (9 * 324 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 5846 = 260) (by decide : step^[15] 260 = 142)) (by decide : step^[15] 142 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_325 :
    ∃ t : ℕ, step^[t] (2 * (9 * 325 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 5864 = 22) (by decide : step^[8] 22 = 2))⟩
private theorem exists_326 :
    ∃ t : ℕ, step^[t] (2 * (9 * 326 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 5882 = 43) (by decide : step^[15] 43 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_327 :
    ∃ t : ℕ, step^[t] (2 * (9 * 327 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 5900 = 262) (by decide : step^[15] 262 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_328 :
    ∃ t : ℕ, step^[t] (2 * (9 * 328 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 5918 = 263) (by decide : step^[15] 263 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_329 :
    ∃ t : ℕ, step^[t] (2 * (9 * 329 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 5936 = 1586) (by decide : step^[15] 1586 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_330 :
    ∃ t : ℕ, step^[t] (2 * (9 * 330 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 5954 = 132) (by decide : step^[15] 132 = 71)) (by decide : step^[15] 71 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_331 :
    ∃ t : ℕ, step^[t] (2 * (9 * 331 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 5972 = 306178) (by decide : step^[15] 306178 = 81742)) (by decide : step^[15] 81742 = 43646)) (by decide : step^[15] 43646 = 186442)) (by decide : step^[15] 186442 = 49778)) (by decide : step^[15] 49778 = 13290)) (by decide : step^[15] 13290 = 1184)) (by decide : step^[15] 1184 = 53)) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_332 :
    ∃ t : ℕ, step^[t] (2 * (9 * 332 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 5990 = 538) (by decide : step^[15] 538 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_333 :
    ∃ t : ℕ, step^[t] (2 * (9 * 333 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 6008 = 538) (by decide : step^[15] 538 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_334 :
    ∃ t : ℕ, step^[t] (2 * (9 * 334 + 7)) = 2 :=
  ⟨_, (by decide : step^[12] 6026 = 2)⟩
private theorem exists_335 :
    ∃ t : ℕ, step^[t] (2 * (9 * 335 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 6044 = 134) (by decide : step^[15] 134 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_336 :
    ∃ t : ℕ, step^[t] (2 * (9 * 336 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6062 = 12958) (by decide : step^[15] 12958 = 27682)) (by decide : step^[15] 27682 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_337 :
    ∃ t : ℕ, step^[t] (2 * (9 * 337 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 6080 = 67) (by decide : step^[15] 67 = 18)) (by decide : step^[12] 18 = 2))⟩
private theorem exists_338 :
    ∃ t : ℕ, step^[t] (2 * (9 * 338 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6098 = 6515) (by decide : step^[15] 6515 = 167002)) (by decide : step^[15] 167002 = 7431)) (by decide : step^[15] 7431 = 31750)) (by decide : step^[15] 31750 = 29)) (by decide : step^[15] 29 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_339 :
    ∃ t : ℕ, step^[t] (2 * (9 * 339 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6116 = 6533) (by decide : step^[15] 6533 = 3489)) (by decide : step^[15] 3489 = 932)) (by decide : step^[15] 932 = 998)) (by decide : step^[15] 998 = 89)) (by decide : step^[15] 89 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_340 :
    ∃ t : ℕ, step^[t] (2 * (9 * 340 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 6134 = 1638) (by decide : step^[15] 1638 = 74)) (by decide : step^[13] 74 = 2))⟩
private theorem exists_341 :
    ∃ t : ℕ, step^[t] (2 * (9 * 341 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6152 = 1646) (by decide : step^[15] 1646 = 293)) (by decide : step^[15] 293 = 322)) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_342 :
    ∃ t : ℕ, step^[t] (2 * (9 * 342 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 6170 = 11) (by decide : step^[8] 11 = 2))⟩
private theorem exists_343 :
    ∃ t : ℕ, step^[t] (2 * (9 * 343 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 6188 = 275) (by decide : step^[15] 275 = 24)) (by decide : step^[14] 24 = 2))⟩
private theorem exists_344 :
    ∃ t : ℕ, step^[t] (2 * (9 * 344 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6206 = 6629) (by decide : step^[15] 6629 = 147)) (by decide : step^[15] 147 = 158)) (by decide : step^[15] 158 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_345 :
    ∃ t : ℕ, step^[t] (2 * (9 * 345 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6224 = 19946) (by decide : step^[15] 19946 = 888)) (by decide : step^[15] 888 = 80)) (by decide : step^[15] 80 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_346 :
    ∃ t : ℕ, step^[t] (2 * (9 * 346 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 6242 = 278) (by decide : step^[15] 278 = 12)) (by decide : step^[14] 12 = 2))⟩
private theorem exists_347 :
    ∃ t : ℕ, step^[t] (2 * (9 * 347 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 6260 = 6686) (by decide : step^[15] 6686 = 298)) (by decide : step^[14] 298 = 2))⟩
private theorem exists_348 :
    ∃ t : ℕ, step^[t] (2 * (9 * 348 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 6278 = 11) (by decide : step^[8] 11 = 2))⟩
private theorem exists_349 :
    ∃ t : ℕ, step^[t] (2 * (9 * 349 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 6296 = 1682) (by decide : step^[15] 1682 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_350 :
    ∃ t : ℕ, step^[t] (2 * (9 * 350 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 6314 = 6) (by decide : step^[3] 6 = 2))⟩
private theorem exists_351 :
    ∃ t : ℕ, step^[t] (2 * (9 * 351 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6332 = 162322) (by decide : step^[15] 162322 = 1805)) (by decide : step^[15] 1805 = 3857)) (by decide : step^[15] 3857 = 28)) (by decide : step^[15] 28 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_352 :
    ∃ t : ℕ, step^[t] (2 * (9 * 352 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6350 = 6783) (by decide : step^[15] 6783 = 28977)) (by decide : step^[15] 28977 = 15478)) (by decide : step^[15] 15478 = 344)) (by decide : step^[15] 344 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_353 :
    ∃ t : ℕ, step^[t] (2 * (9 * 353 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6368 = 6803) (by decide : step^[15] 6803 = 605)) (by decide : step^[15] 605 = 1295)) (by decide : step^[15] 1295 = 57)) (by decide : step^[15] 57 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_354 :
    ∃ t : ℕ, step^[t] (2 * (9 * 354 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 6386 = 1706) (by decide : step^[7] 1706 = 2))⟩
private theorem exists_355 :
    ∃ t : ℕ, step^[t] (2 * (9 * 355 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6404 = 286) (by decide : step^[15] 286 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_356 :
    ∃ t : ℕ, step^[t] (2 * (9 * 356 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6422 = 286) (by decide : step^[15] 286 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_357 :
    ∃ t : ℕ, step^[t] (2 * (9 * 357 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6440 = 286) (by decide : step^[15] 286 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_358 :
    ∃ t : ℕ, step^[t] (2 * (9 * 358 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 6458 = 575) (by decide : step^[15] 575 = 14762)) (by decide : step^[15] 14762 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_359 :
    ∃ t : ℕ, step^[t] (2 * (9 * 359 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6476 = 1730) (by decide : step^[15] 1730 = 926)) (by decide : step^[15] 926 = 82)) (by decide : step^[15] 82 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_360 :
    ∃ t : ℕ, step^[t] (2 * (9 * 360 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 6494 = 6938) (by decide : step^[15] 6938 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_361 :
    ∃ t : ℕ, step^[t] (2 * (9 * 361 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6512 = 83470) (by decide : step^[15] 83470 = 44570)) (by decide : step^[15] 44570 = 3968)) (by decide : step^[15] 3968 = 44)) (by decide : step^[15] 44 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_362 :
    ∃ t : ℕ, step^[t] (2 * (9 * 362 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6530 = 36) (by decide : step^[15] 36 = 80)) (by decide : step^[15] 80 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_363 :
    ∃ t : ℕ, step^[t] (2 * (9 * 363 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6548 = 6994) (by decide : step^[15] 6994 = 622)) (by decide : step^[15] 622 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_364 :
    ∃ t : ℕ, step^[t] (2 * (9 * 364 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 6566 = 1169) (by decide : step^[15] 1169 = 104)) (by decide : step^[15] 104 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_365 :
    ∃ t : ℕ, step^[t] (2 * (9 * 365 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6584 = 293) (by decide : step^[15] 293 = 322)) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_366 :
    ∃ t : ℕ, step^[t] (2 * (9 * 366 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6602 = 73) (by decide : step^[15] 73 = 322)) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_367 :
    ∃ t : ℕ, step^[t] (2 * (9 * 367 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6620 = 3536) (by decide : step^[15] 3536 = 1889)) (by decide : step^[15] 1889 = 1010)) (by decide : step^[15] 1010 = 135)) (by decide : step^[15] 135 = 74)) (by decide : step^[13] 74 = 2))⟩
private theorem exists_368 :
    ∃ t : ℕ, step^[t] (2 * (9 * 368 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 6638 = 24) (by decide : step^[14] 24 = 2))⟩
private theorem exists_369 :
    ∃ t : ℕ, step^[t] (2 * (9 * 369 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6656 = 890) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_370 :
    ∃ t : ℕ, step^[t] (2 * (9 * 370 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 6674 = 891) (by decide : step^[15] 891 = 953)) (by decide : step^[15] 953 = 42)) (by decide : step^[2] 42 = 2))⟩
private theorem exists_371 :
    ∃ t : ℕ, step^[t] (2 * (9 * 371 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 6692 = 595) (by decide : step^[15] 595 = 636)) (by decide : step^[15] 636 = 682)) (by decide : step^[4] 682 = 2))⟩
private theorem exists_372 :
    ∃ t : ℕ, step^[t] (2 * (9 * 372 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6710 = 14336) (by decide : step^[15] 14336 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_373 :
    ∃ t : ℕ, step^[t] (2 * (9 * 373 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6728 = 299) (by decide : step^[15] 299 = 646)) (by decide : step^[15] 646 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_374 :
    ∃ t : ℕ, step^[t] (2 * (9 * 374 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 6746 = 12) (by decide : step^[14] 12 = 2))⟩
private theorem exists_375 :
    ∃ t : ℕ, step^[t] (2 * (9 * 375 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 6764 = 602) (by decide : step^[8] 602 = 2))⟩
private theorem exists_376 :
    ∃ t : ℕ, step^[t] (2 * (9 * 376 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6782 = 28978) (by decide : step^[15] 28978 = 15478)) (by decide : step^[15] 15478 = 344)) (by decide : step^[15] 344 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_377 :
    ∃ t : ℕ, step^[t] (2 * (9 * 377 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 6800 = 12) (by decide : step^[14] 12 = 2))⟩
private theorem exists_378 :
    ∃ t : ℕ, step^[t] (2 * (9 * 378 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6818 = 14578) (by decide : step^[15] 14578 = 7786)) (by decide : step^[15] 7786 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_379 :
    ∃ t : ℕ, step^[t] (2 * (9 * 379 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6836 = 608) (by decide : step^[15] 608 = 82)) (by decide : step^[15] 82 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_380 :
    ∃ t : ℕ, step^[t] (2 * (9 * 380 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 6854 = 6) (by decide : step^[3] 6 = 2))⟩
private theorem exists_381 :
    ∃ t : ℕ, step^[t] (2 * (9 * 381 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 6872 = 6) (by decide : step^[3] 6 = 2))⟩
private theorem exists_382 :
    ∃ t : ℕ, step^[t] (2 * (9 * 382 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6890 = 310) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_383 :
    ∃ t : ℕ, step^[t] (2 * (9 * 383 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6908 = 3689) (by decide : step^[15] 3689 = 15766)) (by decide : step^[15] 15766 = 16846)) (by decide : step^[15] 16846 = 749)) (by decide : step^[15] 749 = 33)) (by decide : step^[15] 33 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_384 :
    ∃ t : ℕ, step^[t] (2 * (9 * 384 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6926 = 310) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_385 :
    ∃ t : ℕ, step^[t] (2 * (9 * 385 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 6944 = 38) (by decide : step^[13] 38 = 2))⟩
private theorem exists_386 :
    ∃ t : ℕ, step^[t] (2 * (9 * 386 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 6962 = 620) (by decide : step^[15] 620 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_387 :
    ∃ t : ℕ, step^[t] (2 * (9 * 387 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6980 = 3727) (by decide : step^[15] 3727 = 3982)) (by decide : step^[15] 3982 = 88)) (by decide : step^[15] 88 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_388 :
    ∃ t : ℕ, step^[t] (2 * (9 * 388 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 6998 = 1869) (by decide : step^[15] 1869 = 23966)) (by decide : step^[15] 23966 = 102382)) (by decide : step^[15] 102382 = 4555)) (by decide : step^[15] 4555 = 101)) (by decide : step^[15] 101 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_389 :
    ∃ t : ℕ, step^[t] (2 * (9 * 389 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 7016 = 1874) (by decide : step^[15] 1874 = 2004)) (by decide : step^[15] 2004 = 51394)) (by decide : step^[15] 51394 = 1143)) (by decide : step^[15] 1143 = 58642)) (by decide : step^[15] 58642 = 62626)) (by decide : step^[15] 62626 = 66886)) (by decide : step^[15] 66886 = 11906)) (by decide : step^[15] 11906 = 134)) (by decide : step^[15] 134 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_390 :
    ∃ t : ℕ, step^[t] (2 * (9 * 390 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 7034 = 626) (by decide : step^[15] 626 = 168)) (by decide : step^[15] 168 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_391 :
    ∃ t : ℕ, step^[t] (2 * (9 * 391 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 7052 = 15065) (by decide : step^[15] 15065 = 4)) (by decide : step^[11] 4 = 2))⟩
private theorem exists_392 :
    ∃ t : ℕ, step^[t] (2 * (9 * 392 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 7070 = 15106) (by decide : step^[15] 15106 = 2018)) (by decide : step^[15] 2018 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_393 :
    ∃ t : ℕ, step^[t] (2 * (9 * 393 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 7088 = 3785) (by decide : step^[15] 3785 = 674)) (by decide : step^[15] 674 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_394 :
    ∃ t : ℕ, step^[t] (2 * (9 * 394 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 7106 = 7594) (by decide : step^[15] 7594 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_395 :
    ∃ t : ℕ, step^[t] (2 * (9 * 395 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 7124 = 182614) (by decide : step^[15] 182614 = 2031)) (by decide : step^[15] 2031 = 361)) (by decide : step^[15] 361 = 32)) (by decide : step^[15] 32 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_396 :
    ∃ t : ℕ, step^[t] (2 * (9 * 396 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 7142 = 26) (by decide : step^[4] 26 = 2))⟩
private theorem exists_397 :
    ∃ t : ℕ, step^[t] (2 * (9 * 397 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 7160 = 7654) (by decide : step^[15] 7654 = 681)) (by decide : step^[15] 681 = 2915)) (by decide : step^[15] 2915 = 130)) (by decide : step^[15] 130 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_398 :
    ∃ t : ℕ, step^[t] (2 * (9 * 398 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 7178 = 962) (by decide : step^[15] 962 = 21)) (by decide : step^[15] 21 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_399 :
    ∃ t : ℕ, step^[t] (2 * (9 * 399 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 7196 = 962) (by decide : step^[15] 962 = 21)) (by decide : step^[15] 21 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_400 :
    ∃ t : ℕ, step^[t] (2 * (9 * 400 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 7214 = 321) (by decide : step^[14] 321 = 2))⟩
private theorem exists_401 :
    ∃ t : ℕ, step^[t] (2 * (9 * 401 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 7232 = 1931) (by decide : step^[15] 1931 = 4130)) (by decide : step^[15] 4130 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_402 :
    ∃ t : ℕ, step^[t] (2 * (9 * 402 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 7250 = 7745) (by decide : step^[15] 7745 = 86)) (by decide : step^[15] 86 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_403 :
    ∃ t : ℕ, step^[t] (2 * (9 * 403 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 7268 = 647) (by decide : step^[15] 647 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_404 :
    ∃ t : ℕ, step^[t] (2 * (9 * 404 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 7286 = 974) (by decide : step^[15] 974 = 2086)) (by decide : step^[15] 2086 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_405 :
    ∃ t : ℕ, step^[t] (2 * (9 * 405 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 7304 = 81) (by decide : step^[14] 81 = 2))⟩
private theorem exists_406 :
    ∃ t : ℕ, step^[t] (2 * (9 * 406 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 7322 = 13) (by decide : step^[15] 13 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_407 :
    ∃ t : ℕ, step^[t] (2 * (9 * 407 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 7340 = 3922) (by decide : step^[15] 3922 = 4191)) (by decide : step^[15] 4191 = 4476)) (by decide : step^[15] 4476 = 99)) (by decide : step^[15] 99 = 107)) (by decide : step^[15] 107 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_408 :
    ∃ t : ℕ, step^[t] (2 * (9 * 408 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 7358 = 327) (by decide : step^[15] 327 = 701)) (by decide : step^[15] 701 = 15)) (by decide : step^[15] 15 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_409 :
    ∃ t : ℕ, step^[t] (2 * (9 * 409 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 7376 = 23638) (by decide : step^[15] 23638 = 1052)) (by decide : step^[15] 1052 = 23)) (by decide : step^[15] 23 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_410 :
    ∃ t : ℕ, step^[t] (2 * (9 * 410 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 7394 = 3) (by decide : step^[9] 3 = 2))⟩
private theorem exists_411 :
    ∃ t : ℕ, step^[t] (2 * (9 * 411 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 7412 = 7916) (by decide : step^[15] 7916 = 176)) (by decide : step^[15] 176 = 47)) (by decide : step^[15] 47 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_412 :
    ∃ t : ℕ, step^[t] (2 * (9 * 412 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 7430 = 3) (by decide : step^[9] 3 = 2))⟩
private theorem exists_413 :
    ∃ t : ℕ, step^[t] (2 * (9 * 413 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 7448 = 1989) (by decide : step^[15] 1989 = 2126)) (by decide : step^[15] 2126 = 1138)) (by decide : step^[15] 1138 = 305)) (by decide : step^[15] 305 = 3)) (by decide : step^[9] 3 = 2))⟩
private theorem exists_414 :
    ∃ t : ℕ, step^[t] (2 * (9 * 414 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 7466 = 334) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_415 :
    ∃ t : ℕ, step^[t] (2 * (9 * 415 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 7484 = 1998) (by decide : step^[15] 1998 = 178)) (by decide : step^[15] 178 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_416 :
    ∃ t : ℕ, step^[t] (2 * (9 * 416 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 7502 = 8014) (by decide : step^[15] 8014 = 4280)) (by decide : step^[13] 4280 = 2))⟩
private theorem exists_417 :
    ∃ t : ℕ, step^[t] (2 * (9 * 417 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 7520 = 167) (by decide : step^[15] 167 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_418 :
    ∃ t : ℕ, step^[t] (2 * (9 * 418 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 7538 = 4030) (by decide : step^[15] 4030 = 717)) (by decide : step^[15] 717 = 1534)) (by decide : step^[15] 1534 = 6560)) (by decide : step^[15] 6560 = 74)) (by decide : step^[13] 74 = 2))⟩
private theorem exists_419 :
    ∃ t : ℕ, step^[t] (2 * (9 * 419 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 7556 = 2017) (by decide : step^[15] 2017 = 2156)) (by decide : step^[15] 2156 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_420 :
    ∃ t : ℕ, step^[t] (2 * (9 * 420 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 7574 = 8098) (by decide : step^[15] 8098 = 180)) (by decide : step^[15] 180 = 98)) (by decide : step^[15] 98 = 2))⟩
private theorem exists_421 :
    ∃ t : ℕ, step^[t] (2 * (9 * 421 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 7592 = 8110) (by decide : step^[15] 8110 = 8666)) (by decide : step^[15] 8666 = 386)) (by decide : step^[15] 386 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_422 :
    ∃ t : ℕ, step^[t] (2 * (9 * 422 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 7610 = 56) (by decide : step^[4] 56 = 2))⟩
private theorem exists_423 :
    ∃ t : ℕ, step^[t] (2 * (9 * 423 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 7628 = 339) (by decide : step^[15] 339 = 181)) (by decide : step^[15] 181 = 98)) (by decide : step^[15] 98 = 2))⟩
private theorem exists_424 :
    ∃ t : ℕ, step^[t] (2 * (9 * 424 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 7646 = 16334) (by decide : step^[15] 16334 = 17446)) (by decide : step^[15] 17446 = 776)) (by decide : step^[15] 776 = 35)) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_425 :
    ∃ t : ℕ, step^[t] (2 * (9 * 425 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 7664 = 2046) (by decide : step^[15] 2046 = 8747)) (by decide : step^[15] 8747 = 32)) (by decide : step^[15] 32 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_426 :
    ∃ t : ℕ, step^[t] (2 * (9 * 426 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 7682 = 3) (by decide : step^[9] 3 = 2))⟩
private theorem exists_427 :
    ∃ t : ℕ, step^[t] (2 * (9 * 427 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 7700 = 342) (by decide : step^[15] 342 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_428 :
    ∃ t : ℕ, step^[t] (2 * (9 * 428 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 7718 = 343) (by decide : step^[15] 343 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_429 :
    ∃ t : ℕ, step^[t] (2 * (9 * 429 + 7)) = 2 :=
  ⟨_, (by decide : step^[14] 7736 = 2)⟩
private theorem exists_430 :
    ∃ t : ℕ, step^[t] (2 * (9 * 430 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 7754 = 346) (by decide : step^[15] 346 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_431 :
    ∃ t : ℕ, step^[t] (2 * (9 * 431 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 7772 = 8302) (by decide : step^[15] 8302 = 17738)) (by decide : step^[15] 17738 = 37906)) (by decide : step^[15] 37906 = 843)) (by decide : step^[15] 843 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_432 :
    ∃ t : ℕ, step^[t] (2 * (9 * 432 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 7790 = 693) (by decide : step^[15] 693 = 742)) (by decide : step^[15] 742 = 33)) (by decide : step^[15] 33 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_433 :
    ∃ t : ℕ, step^[t] (2 * (9 * 433 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 7808 = 2085) (by decide : step^[15] 2085 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_434 :
    ∃ t : ℕ, step^[t] (2 * (9 * 434 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 7826 = 348) (by decide : step^[15] 348 = 15)) (by decide : step^[15] 15 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_435 :
    ∃ t : ℕ, step^[t] (2 * (9 * 435 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 7844 = 8378) (by decide : step^[15] 8378 = 62)) (by decide : step^[15] 62 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_436 :
    ∃ t : ℕ, step^[t] (2 * (9 * 436 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 7862 = 4199) (by decide : step^[15] 4199 = 8970)) (by decide : step^[15] 8970 = 16)) (by decide : step^[15] 16 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_437 :
    ∃ t : ℕ, step^[t] (2 * (9 * 437 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 7880 = 8422) (by decide : step^[15] 8422 = 15)) (by decide : step^[15] 15 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_438 :
    ∃ t : ℕ, step^[t] (2 * (9 * 438 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 7898 = 14) (by decide : step^[10] 14 = 2))⟩
private theorem exists_439 :
    ∃ t : ℕ, step^[t] (2 * (9 * 439 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 7916 = 176) (by decide : step^[15] 176 = 47)) (by decide : step^[15] 47 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_440 :
    ∃ t : ℕ, step^[t] (2 * (9 * 440 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 7934 = 33898) (by decide : step^[15] 33898 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_441 :
    ∃ t : ℕ, step^[t] (2 * (9 * 441 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 7952 = 4247) (by decide : step^[15] 4247 = 13610)) (by decide : step^[15] 13610 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_442 :
    ∃ t : ℕ, step^[t] (2 * (9 * 442 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 7970 = 177) (by decide : step^[15] 177 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_443 :
    ∃ t : ℕ, step^[t] (2 * (9 * 443 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 7988 = 17063) (by decide : step^[15] 17063 = 18222)) (by decide : step^[15] 18222 = 406)) (by decide : step^[15] 406 = 4)) (by decide : step^[11] 4 = 2))⟩
private theorem exists_444 :
    ∃ t : ℕ, step^[t] (2 * (9 * 444 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 8006 = 59) (by decide : step^[15] 59 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_445 :
    ∃ t : ℕ, step^[t] (2 * (9 * 445 + 7)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 8024 = 2146) (by decide : step^[13] 2146 = 2))⟩
private theorem exists_446 :
    ∃ t : ℕ, step^[t] (2 * (9 * 446 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 8042 = 359) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_447 :
    ∃ t : ℕ, step^[t] (2 * (9 * 447 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 8060 = 4306) (by decide : step^[15] 4306 = 383)) (by decide : step^[15] 383 = 19682)) (by decide : step^[15] 19682 = 18)) (by decide : step^[12] 18 = 2))⟩
private theorem exists_448 :
    ∃ t : ℕ, step^[t] (2 * (9 * 448 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 8078 = 2157) (by decide : step^[15] 2157 = 1152)) (by decide : step^[15] 1152 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_449 :
    ∃ t : ℕ, step^[t] (2 * (9 * 449 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 8096 = 542) (by decide : step^[15] 542 = 24)) (by decide : step^[14] 24 = 2))⟩
private theorem exists_450 :
    ∃ t : ℕ, step^[t] (2 * (9 * 450 + 7)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 8114 = 182) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩

private theorem block_301_325 (i : ℕ) (hlo : 301 ≤ i) (hhi : i ≤ 325) :
    ∃ t : ℕ, step^[t] (2 * (9 * i + 7)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (9 * i + 7)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (9 * i + 7)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (9 * i + 7)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (9 * i + 7)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (9 * i + 7)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (9 * i + 7)) = 2 := by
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

def H1 : Prop := ∀ i : ℕ, 300 < i → i ≤ 450 → ∃ t : ℕ, step^[t] (2 * (9 * i + 7)) = 2

def H2 : Prop := ∀ i : ℕ, 450 < i → ∃ t : ℕ, step^[t] (2 * (9 * i + 7)) = 2

theorem H1_holds : H1 := by
  intro i hlo hhi
  have hl : 301 ≤ i := by omega
  exact of_range i hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a401314_R2_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 i hlo
  by_cases hle : i ≤ 450
  · exact h1 i hlo hle
  · exact h2 i (by omega)

end OMA.R_oeis_a401314_R2_H1_R1_H1_R1_H2_R1_H2_R1
