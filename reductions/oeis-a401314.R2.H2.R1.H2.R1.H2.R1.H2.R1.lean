import OMAReductions.R_oeis_a401314_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a401314.R2.H2.R1.H2.R1.H2.R1 at i = 450 (cases in [301, 450]). -/

namespace OMA.R_oeis_a401314_R2_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a401314

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private theorem exists_301 :
    ∃ t : ℕ, step^[t] (2 * (162 * 301 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 97846 = 208979) (by decide : step^[15] 208979 = 5355934)) (by decide : step^[15] 5355934 = 953241)) (by decide : step^[15] 953241 = 42414)) (by decide : step^[15] 42414 = 1887)) (by decide : step^[15] 1887 = 24194)) (by decide : step^[15] 24194 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_302 :
    ∃ t : ℕ, step^[t] (2 * (162 * 302 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 98170 = 8736) (by decide : step^[15] 8736 = 194)) (by decide : step^[15] 194 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_303 :
    ∃ t : ℕ, step^[t] (2 * (162 * 303 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 98494 = 105182) (by decide : step^[15] 105182 = 56162)) (by decide : step^[15] 56162 = 1250)) (by decide : step^[15] 1250 = 2))⟩
private theorem exists_304 :
    ∃ t : ℕ, step^[t] (2 * (162 * 304 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 98818 = 26386) (by decide : step^[15] 26386 = 14090)) (by decide : step^[15] 14090 = 627)) (by decide : step^[15] 627 = 8050)) (by decide : step^[15] 8050 = 179)) (by decide : step^[15] 179 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_305 :
    ∃ t : ℕ, step^[t] (2 * (162 * 305 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 99142 = 367) (by decide : step^[15] 367 = 65)) (by decide : step^[15] 65 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_306 :
    ∃ t : ℕ, step^[t] (2 * (162 * 306 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 99466 = 4427) (by decide : step^[15] 4427 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_307 :
    ∃ t : ℕ, step^[t] (2 * (162 * 307 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 99790 = 106565) (by decide : step^[15] 106565 = 4741)) (by decide : step^[15] 4741 = 1266)) (by decide : step^[15] 1266 = 56)) (by decide : step^[4] 56 = 2))⟩
private theorem exists_308 :
    ∃ t : ℕ, step^[t] (2 * (162 * 308 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 100114 = 53456) (by decide : step^[15] 53456 = 14271)) (by decide : step^[15] 14271 = 60962)) (by decide : step^[15] 60962 = 5426)) (by decide : step^[15] 5426 = 2902)) (by decide : step^[15] 2902 = 64)) (by decide : step^[15] 64 = 35)) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_309 :
    ∃ t : ℕ, step^[t] (2 * (162 * 309 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 100438 = 26818) (by decide : step^[15] 26818 = 1193)) (by decide : step^[15] 1193 = 5102)) (by decide : step^[15] 5102 = 10906)) (by decide : step^[15] 10906 = 1943)) (by decide : step^[15] 1943 = 86)) (by decide : step^[15] 86 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_310 :
    ∃ t : ℕ, step^[t] (2 * (162 * 310 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 100762 = 4486) (by decide : step^[15] 4486 = 16)) (by decide : step^[15] 16 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_311 :
    ∃ t : ℕ, step^[t] (2 * (162 * 311 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 101086 = 107950) (by decide : step^[15] 107950 = 4803)) (by decide : step^[15] 4803 = 430)) (by decide : step^[15] 430 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_312 :
    ∃ t : ℕ, step^[t] (2 * (162 * 312 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 101410 = 2258) (by decide : step^[15] 2258 = 100)) (by decide : step^[9] 100 = 2))⟩
private theorem exists_313 :
    ∃ t : ℕ, step^[t] (2 * (162 * 313 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 101734 = 377) (by decide : step^[15] 377 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_314 :
    ∃ t : ℕ, step^[t] (2 * (162 * 314 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 102058 = 190) (by decide : step^[15] 190 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_315 :
    ∃ t : ℕ, step^[t] (2 * (162 * 315 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 102382 = 4555) (by decide : step^[15] 4555 = 101)) (by decide : step^[15] 101 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_316 :
    ∃ t : ℕ, step^[t] (2 * (162 * 316 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 102706 = 27422) (by decide : step^[15] 27422 = 1220)) (by decide : step^[15] 1220 = 1304)) (by decide : step^[15] 1304 = 698)) (by decide : step^[15] 698 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_317 :
    ∃ t : ℕ, step^[t] (2 * (162 * 317 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 103030 = 2292) (by decide : step^[15] 2292 = 1224)) (by decide : step^[15] 1224 = 166)) (by decide : step^[15] 166 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_318 :
    ∃ t : ℕ, step^[t] (2 * (162 * 318 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 103354 = 383) (by decide : step^[15] 383 = 19682)) (by decide : step^[15] 19682 = 18)) (by decide : step^[12] 18 = 2))⟩
private theorem exists_319 :
    ∃ t : ℕ, step^[t] (2 * (162 * 319 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 103678 = 221433) (by decide : step^[15] 221433 = 472930)) (by decide : step^[15] 472930 = 5261)) (by decide : step^[15] 5261 = 11238)) (by decide : step^[15] 11238 = 500)) (by decide : step^[15] 500 = 12850)) (by decide : step^[15] 12850 = 47)) (by decide : step^[15] 47 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_320 :
    ∃ t : ℕ, step^[t] (2 * (162 * 320 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 104002 = 2314) (by decide : step^[15] 2314 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_321 :
    ∃ t : ℕ, step^[t] (2 * (162 * 321 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 104326 = 9284) (by decide : step^[15] 9284 = 9915)) (by decide : step^[15] 9915 = 882)) (by decide : step^[15] 882 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_322 :
    ∃ t : ℕ, step^[t] (2 * (162 * 322 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 104650 = 9314) (by decide : step^[15] 9314 = 207)) (by decide : step^[15] 207 = 2666)) (by decide : step^[15] 2666 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_323 :
    ∃ t : ℕ, step^[t] (2 * (162 * 323 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 104974 = 224206) (by decide : step^[15] 224206 = 239426)) (by decide : step^[15] 239426 = 63922)) (by decide : step^[15] 63922 = 1422)) (by decide : step^[15] 1422 = 382)) (by decide : step^[15] 382 = 410)) (by decide : step^[15] 410 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_324 :
    ∃ t : ℕ, step^[t] (2 * (162 * 324 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 105298 = 9370) (by decide : step^[15] 9370 = 69)) (by decide : step^[15] 69 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_325 :
    ∃ t : ℕ, step^[t] (2 * (162 * 325 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 105622 = 1175) (by decide : step^[15] 1175 = 314)) (by decide : step^[15] 314 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_326 :
    ∃ t : ℕ, step^[t] (2 * (162 * 326 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 105946 = 9430) (by decide : step^[15] 9430 = 5038)) (by decide : step^[15] 5038 = 5386)) (by decide : step^[15] 5386 = 722)) (by decide : step^[15] 722 = 32)) (by decide : step^[15] 32 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_327 :
    ∃ t : ℕ, step^[t] (2 * (162 * 327 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 106270 = 4728) (by decide : step^[15] 4728 = 105)) (by decide : step^[15] 105 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_328 :
    ∃ t : ℕ, step^[t] (2 * (162 * 328 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 106594 = 28462) (by decide : step^[15] 28462 = 105)) (by decide : step^[15] 105 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_329 :
    ∃ t : ℕ, step^[t] (2 * (162 * 329 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 106918 = 19030) (by decide : step^[15] 19030 = 423)) (by decide : step^[15] 423 = 454)) (by decide : step^[6] 454 = 2))⟩
private theorem exists_330 :
    ∃ t : ℕ, step^[t] (2 * (162 * 330 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 107242 = 398) (by decide : step^[15] 398 = 430)) (by decide : step^[15] 430 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_331 :
    ∃ t : ℕ, step^[t] (2 * (162 * 331 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 107566 = 9574) (by decide : step^[15] 9574 = 213)) (by decide : step^[15] 213 = 114)) (by decide : step^[15] 114 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_332 :
    ∃ t : ℕ, step^[t] (2 * (162 * 332 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 107890 = 2400) (by decide : step^[15] 2400 = 107)) (by decide : step^[15] 107 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_333 :
    ∃ t : ℕ, step^[t] (2 * (162 * 333 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 108214 = 28890) (by decide : step^[15] 28890 = 2571)) (by decide : step^[15] 2571 = 458)) (by decide : step^[15] 458 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_334 :
    ∃ t : ℕ, step^[t] (2 * (162 * 334 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 108538 = 463642) (by decide : step^[15] 463642 = 10318)) (by decide : step^[15] 10318 = 229)) (by decide : step^[15] 229 = 62)) (by decide : step^[15] 62 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_335 :
    ∃ t : ℕ, step^[t] (2 * (162 * 335 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 108862 = 232505) (by decide : step^[15] 232505 = 248290)) (by decide : step^[15] 248290 = 11050)) (by decide : step^[15] 11050 = 250)) (by decide : step^[15] 250 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_336 :
    ∃ t : ℕ, step^[t] (2 * (162 * 336 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 109186 = 4859) (by decide : step^[15] 4859 = 5190)) (by decide : step^[15] 5190 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_337 :
    ∃ t : ℕ, step^[t] (2 * (162 * 337 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 109510 = 203) (by decide : step^[15] 203 = 4)) (by decide : step^[11] 4 = 2))⟩
private theorem exists_338 :
    ∃ t : ℕ, step^[t] (2 * (162 * 338 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 109834 = 1222) (by decide : step^[15] 1222 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_339 :
    ∃ t : ℕ, step^[t] (2 * (162 * 339 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 110158 = 117638) (by decide : step^[15] 117638 = 125630)) (by decide : step^[15] 125630 = 931)) (by decide : step^[15] 931 = 995)) (by decide : step^[15] 995 = 266)) (by decide : step^[15] 266 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_340 :
    ∃ t : ℕ, step^[t] (2 * (162 * 340 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 110482 = 58994) (by decide : step^[15] 58994 = 7875)) (by decide : step^[15] 7875 = 701)) (by decide : step^[15] 701 = 15)) (by decide : step^[15] 15 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_341 :
    ∃ t : ℕ, step^[t] (2 * (162 * 341 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 110806 = 59165) (by decide : step^[15] 59165 = 7898)) (by decide : step^[15] 7898 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_342 :
    ∃ t : ℕ, step^[t] (2 * (162 * 342 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 111130 = 2474) (by decide : step^[15] 2474 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_343 :
    ∃ t : ℕ, step^[t] (2 * (162 * 343 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 111454 = 2479) (by decide : step^[15] 2479 = 2650)) (by decide : step^[15] 2650 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_344 :
    ∃ t : ℕ, step^[t] (2 * (162 * 344 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 111778 = 119374) (by decide : step^[15] 119374 = 5311)) (by decide : step^[15] 5311 = 22690)) (by decide : step^[15] 22690 = 1010)) (by decide : step^[15] 1010 = 135)) (by decide : step^[15] 135 = 74)) (by decide : step^[13] 74 = 2))⟩
private theorem exists_345 :
    ∃ t : ℕ, step^[t] (2 * (162 * 345 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 112102 = 239434) (by decide : step^[15] 239434 = 10654)) (by decide : step^[15] 10654 = 1896)) (by decide : step^[15] 1896 = 254)) (by decide : step^[15] 254 = 546)) (by decide : step^[15] 546 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_346 :
    ∃ t : ℕ, step^[t] (2 * (162 * 346 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 112426 = 104) (by decide : step^[15] 104 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_347 :
    ∃ t : ℕ, step^[t] (2 * (162 * 347 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 112750 = 20067) (by decide : step^[15] 20067 = 10715)) (by decide : step^[15] 10715 = 1907)) (by decide : step^[15] 1907 = 2037)) (by decide : step^[15] 2037 = 26122)) (by decide : step^[15] 26122 = 146)) (by decide : step^[15] 146 = 322)) (by decide : step^[15] 322 = 87)) (by decide : step^[15] 87 = 188)) (by decide : step^[15] 188 = 4858)) (by decide : step^[15] 4858 = 216)) (by decide : step^[15] 216 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_348 :
    ∃ t : ℕ, step^[t] (2 * (162 * 348 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 113074 = 209) (by decide : step^[15] 209 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_349 :
    ∃ t : ℕ, step^[t] (2 * (162 * 349 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 113398 = 60550) (by decide : step^[15] 60550 = 1347)) (by decide : step^[15] 1347 = 2))⟩
private theorem exists_350 :
    ∃ t : ℕ, step^[t] (2 * (162 * 350 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 113722 = 5062) (by decide : step^[15] 5062 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_351 :
    ∃ t : ℕ, step^[t] (2 * (162 * 351 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 114046 = 121788) (by decide : step^[15] 121788 = 130055)) (by decide : step^[15] 130055 = 23147)) (by decide : step^[15] 23147 = 1030)) (by decide : step^[15] 1030 = 23)) (by decide : step^[15] 23 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_352 :
    ∃ t : ℕ, step^[t] (2 * (162 * 352 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 114370 = 30534) (by decide : step^[15] 30534 = 113)) (by decide : step^[5] 113 = 2))⟩
private theorem exists_353 :
    ∃ t : ℕ, step^[t] (2 * (162 * 353 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 114694 = 638) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_354 :
    ∃ t : ℕ, step^[t] (2 * (162 * 354 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 115018 = 61418) (by decide : step^[15] 61418 = 10934)) (by decide : step^[15] 10934 = 486)) (by decide : step^[15] 486 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_355 :
    ∃ t : ℕ, step^[t] (2 * (162 * 355 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 115342 = 123173) (by decide : step^[15] 123173 = 131542)) (by decide : step^[15] 131542 = 35118)) (by decide : step^[15] 35118 = 3130)) (by decide : step^[15] 3130 = 142)) (by decide : step^[15] 142 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_356 :
    ∃ t : ℕ, step^[t] (2 * (162 * 356 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 115666 = 5146) (by decide : step^[15] 5146 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_357 :
    ∃ t : ℕ, step^[t] (2 * (162 * 357 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 115990 = 10322) (by decide : step^[15] 10322 = 11026)) (by decide : step^[15] 11026 = 5890)) (by decide : step^[15] 5890 = 1574)) (by decide : step^[15] 1574 = 140)) (by decide : step^[15] 140 = 12)) (by decide : step^[14] 12 = 2))⟩
private theorem exists_358 :
    ∃ t : ℕ, step^[t] (2 * (162 * 358 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 116314 = 2588) (by decide : step^[15] 2588 = 57)) (by decide : step^[15] 57 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_359 :
    ∃ t : ℕ, step^[t] (2 * (162 * 359 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 116638 = 20759) (by decide : step^[15] 20759 = 266030)) (by decide : step^[15] 266030 = 986)) (by decide : step^[15] 986 = 44)) (by decide : step^[15] 44 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_360 :
    ∃ t : ℕ, step^[t] (2 * (162 * 360 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 116962 = 54) (by decide : step^[15] 54 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_361 :
    ∃ t : ℕ, step^[t] (2 * (162 * 361 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 117286 = 10437) (by decide : step^[15] 10437 = 11147)) (by decide : step^[15] 11147 = 47626)) (by decide : step^[15] 47626 = 44)) (by decide : step^[15] 44 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_362 :
    ∃ t : ℕ, step^[t] (2 * (162 * 362 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 117610 = 5234) (by decide : step^[15] 5234 = 699)) (by decide : step^[15] 699 = 1498)) (by decide : step^[15] 1498 = 134)) (by decide : step^[15] 134 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_363 :
    ∃ t : ℕ, step^[t] (2 * (162 * 363 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 117934 = 218) (by decide : step^[15] 218 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_364 :
    ∃ t : ℕ, step^[t] (2 * (162 * 364 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 118258 = 109) (by decide : step^[15] 109 = 118)) (by decide : step^[15] 118 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_365 :
    ∃ t : ℕ, step^[t] (2 * (162 * 365 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 118582 = 126634) (by decide : step^[15] 126634 = 19)) (by decide : step^[15] 19 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_366 :
    ∃ t : ℕ, step^[t] (2 * (162 * 366 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 118906 = 21166) (by decide : step^[15] 21166 = 19)) (by decide : step^[15] 19 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_367 :
    ∃ t : ℕ, step^[t] (2 * (162 * 367 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 119230 = 254650) (by decide : step^[15] 254650 = 944)) (by decide : step^[15] 944 = 252)) (by decide : step^[15] 252 = 814)) (by decide : step^[15] 814 = 18)) (by decide : step^[12] 18 = 2))⟩
private theorem exists_368 :
    ∃ t : ℕ, step^[t] (2 * (162 * 368 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 119554 = 1330) (by decide : step^[15] 1330 = 59)) (by decide : step^[15] 59 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_369 :
    ∃ t : ℕ, step^[t] (2 * (162 * 369 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 119878 = 444) (by decide : step^[15] 444 = 5710)) (by decide : step^[15] 5710 = 12202)) (by decide : step^[15] 12202 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_370 :
    ∃ t : ℕ, step^[t] (2 * (162 * 370 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 120202 = 670) (by decide : step^[15] 670 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_371 :
    ∃ t : ℕ, step^[t] (2 * (162 * 371 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 120526 = 257417) (by decide : step^[15] 257417 = 22907)) (by decide : step^[15] 22907 = 509)) (by decide : step^[15] 509 = 272)) (by decide : step^[15] 272 = 74)) (by decide : step^[13] 74 = 2))⟩
private theorem exists_372 :
    ∃ t : ℕ, step^[t] (2 * (162 * 372 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 120850 = 129058) (by decide : step^[15] 129058 = 119)) (by decide : step^[15] 119 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_373 :
    ∃ t : ℕ, step^[t] (2 * (162 * 373 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 121174 = 674) (by decide : step^[15] 674 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_374 :
    ∃ t : ℕ, step^[t] (2 * (162 * 374 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 121498 = 21626) (by decide : step^[15] 21626 = 1925)) (by decide : step^[15] 1925 = 1030)) (by decide : step^[15] 1030 = 23)) (by decide : step^[15] 23 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_375 :
    ∃ t : ℕ, step^[t] (2 * (162 * 375 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 121822 = 130092) (by decide : step^[15] 130092 = 2894)) (by decide : step^[15] 2894 = 3094)) (by decide : step^[15] 3094 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_376 :
    ∃ t : ℕ, step^[t] (2 * (162 * 376 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 122146 = 5435) (by decide : step^[15] 5435 = 970)) (by decide : step^[15] 970 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_377 :
    ∃ t : ℕ, step^[t] (2 * (162 * 377 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 122470 = 908) (by decide : step^[15] 908 = 1943)) (by decide : step^[15] 1943 = 86)) (by decide : step^[15] 86 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_378 :
    ∃ t : ℕ, step^[t] (2 * (162 * 378 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 122794 = 10934) (by decide : step^[15] 10934 = 486)) (by decide : step^[15] 486 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_379 :
    ∃ t : ℕ, step^[t] (2 * (162 * 379 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 123118 = 5478) (by decide : step^[15] 5478 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_380 :
    ∃ t : ℕ, step^[t] (2 * (162 * 380 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 123442 = 10985) (by decide : step^[15] 10985 = 11732)) (by decide : step^[15] 11732 = 12529)) (by decide : step^[15] 12529 = 23)) (by decide : step^[15] 23 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_381 :
    ∃ t : ℕ, step^[t] (2 * (162 * 381 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 123766 = 66086) (by decide : step^[15] 66086 = 141154)) (by decide : step^[15] 141154 = 65)) (by decide : step^[15] 65 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_382 :
    ∃ t : ℕ, step^[t] (2 * (162 * 382 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 124090 = 230) (by decide : step^[15] 230 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_383 :
    ∃ t : ℕ, step^[t] (2 * (162 * 383 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 124414 = 531440) (by decide : step^[15] 531440 = 283755)) (by decide : step^[15] 283755 = 12625)) (by decide : step^[15] 12625 = 2247)) (by decide : step^[15] 2247 = 2402)) (by decide : step^[15] 2402 = 1294)) (by decide : step^[15] 1294 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_384 :
    ∃ t : ℕ, step^[t] (2 * (162 * 384 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 124738 = 1387) (by decide : step^[15] 1387 = 123)) (by decide : step^[15] 123 = 134)) (by decide : step^[15] 134 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_385 :
    ∃ t : ℕ, step^[t] (2 * (162 * 385 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 125062 = 5566) (by decide : step^[15] 5566 = 495)) (by decide : step^[15] 495 = 1059)) (by decide : step^[15] 1059 = 6794)) (by decide : step^[15] 6794 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_386 :
    ∃ t : ℕ, step^[t] (2 * (162 * 386 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 125386 = 66958) (by decide : step^[15] 66958 = 17878)) (by decide : step^[15] 17878 = 795)) (by decide : step^[15] 795 = 3401)) (by decide : step^[15] 3401 = 7270)) (by decide : step^[15] 7270 = 1295)) (by decide : step^[15] 1295 = 57)) (by decide : step^[15] 57 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_387 :
    ∃ t : ℕ, step^[t] (2 * (162 * 387 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 125710 = 2798) (by decide : step^[15] 2798 = 249)) (by decide : step^[15] 249 = 538)) (by decide : step^[15] 538 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_388 :
    ∃ t : ℕ, step^[t] (2 * (162 * 388 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 126034 = 134591) (by decide : step^[15] 134591 = 574907)) (by decide : step^[15] 574907 = 613930)) (by decide : step^[15] 613930 = 47)) (by decide : step^[15] 47 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_389 :
    ∃ t : ℕ, step^[t] (2 * (162 * 389 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 126358 = 5622) (by decide : step^[15] 5622 = 3003)) (by decide : step^[15] 3003 = 267)) (by decide : step^[12] 267 = 2))⟩
private theorem exists_390 :
    ∃ t : ℕ, step^[t] (2 * (162 * 390 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 126682 = 5638) (by decide : step^[15] 5638 = 251)) (by decide : step^[15] 251 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_391 :
    ∃ t : ℕ, step^[t] (2 * (162 * 391 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 127006 = 22606) (by decide : step^[15] 22606 = 1006)) (by decide : step^[15] 1006 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_392 :
    ∃ t : ℕ, step^[t] (2 * (162 * 392 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 127330 = 1416) (by decide : step^[15] 1416 = 31)) (by decide : step^[15] 31 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_393 :
    ∃ t : ℕ, step^[t] (2 * (162 * 393 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 127654 = 545290) (by decide : step^[15] 545290 = 126)) (by decide : step^[15] 126 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_394 :
    ∃ t : ℕ, step^[t] (2 * (162 * 394 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 127978 = 11390) (by decide : step^[15] 11390 = 2027)) (by decide : step^[15] 2027 = 2166)) (by decide : step^[15] 2166 = 96)) (by decide : step^[15] 96 = 53)) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_395 :
    ∃ t : ℕ, step^[t] (2 * (162 * 395 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 128302 = 951) (by decide : step^[15] 951 = 2033)) (by decide : step^[15] 2033 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_396 :
    ∃ t : ℕ, step^[t] (2 * (162 * 396 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 128626 = 34340) (by decide : step^[15] 34340 = 36672)) (by decide : step^[15] 36672 = 19581)) (by decide : step^[15] 19581 = 501874)) (by decide : step^[15] 501874 = 11165)) (by decide : step^[15] 11165 = 994)) (by decide : step^[13] 994 = 2))⟩
private theorem exists_397 :
    ∃ t : ℕ, step^[t] (2 * (162 * 397 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 128950 = 68854) (by decide : step^[15] 68854 = 127)) (by decide : step^[15] 127 = 546)) (by decide : step^[15] 546 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_398 :
    ∃ t : ℕ, step^[t] (2 * (162 * 398 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 129274 = 11504) (by decide : step^[15] 11504 = 6143)) (by decide : step^[15] 6143 = 629854)) (by decide : step^[15] 629854 = 672605)) (by decide : step^[15] 672605 = 718258)) (by decide : step^[15] 718258 = 2663)) (by decide : step^[15] 2663 = 5690)) (by decide : step^[15] 5690 = 63)) (by decide : step^[15] 63 = 136)) (by decide : step^[15] 136 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_399 :
    ∃ t : ℕ, step^[t] (2 * (162 * 399 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 129598 = 5766) (by decide : step^[15] 5766 = 128)) (by decide : step^[15] 128 = 35)) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_400 :
    ∃ t : ℕ, step^[t] (2 * (162 * 400 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 129922 = 2890) (by decide : step^[15] 2890 = 130)) (by decide : step^[15] 130 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_401 :
    ∃ t : ℕ, step^[t] (2 * (162 * 401 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 130246 = 242) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_402 :
    ∃ t : ℕ, step^[t] (2 * (162 * 402 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 130570 = 2906) (by decide : step^[15] 2906 = 130)) (by decide : step^[15] 130 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_403 :
    ∃ t : ℕ, step^[t] (2 * (162 * 403 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 130894 = 69890) (by decide : step^[15] 69890 = 777)) (by decide : step^[15] 777 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_404 :
    ∃ t : ℕ, step^[t] (2 * (162 * 404 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 131218 = 280258) (by decide : step^[15] 280258 = 149642)) (by decide : step^[15] 149642 = 278)) (by decide : step^[15] 278 = 12)) (by decide : step^[14] 12 = 2))⟩
private theorem exists_405 :
    ∃ t : ℕ, step^[t] (2 * (162 * 405 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 131542 = 35118) (by decide : step^[15] 35118 = 3130)) (by decide : step^[15] 3130 = 142)) (by decide : step^[15] 142 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_406 :
    ∃ t : ℕ, step^[t] (2 * (162 * 406 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 131866 = 244) (by decide : step^[15] 244 = 262)) (by decide : step^[15] 262 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_407 :
    ∃ t : ℕ, step^[t] (2 * (162 * 407 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 132190 = 141164) (by decide : step^[15] 141164 = 6281)) (by decide : step^[15] 6281 = 13418)) (by decide : step^[15] 13418 = 50)) (by decide : step^[15] 50 = 2))⟩
private theorem exists_408 :
    ∃ t : ℕ, step^[t] (2 * (162 * 408 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 132514 = 2948) (by decide : step^[15] 2948 = 37798)) (by decide : step^[15] 37798 = 1682)) (by decide : step^[15] 1682 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_409 :
    ∃ t : ℕ, step^[t] (2 * (162 * 409 + 161)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 132838 = 492) (by decide : step^[12] 492 = 2))⟩
private theorem exists_410 :
    ∃ t : ℕ, step^[t] (2 * (162 * 410 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 133162 = 123) (by decide : step^[15] 123 = 134)) (by decide : step^[15] 134 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_411 :
    ∃ t : ℕ, step^[t] (2 * (162 * 411 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 133486 = 142550) (by decide : step^[15] 142550 = 38057)) (by decide : step^[15] 38057 = 162566)) (by decide : step^[15] 162566 = 14470)) (by decide : step^[15] 14470 = 644)) (by decide : step^[15] 644 = 4138)) (by decide : step^[15] 4138 = 94)) (by decide : step^[15] 94 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_412 :
    ∃ t : ℕ, step^[t] (2 * (162 * 412 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 133810 = 1488) (by decide : step^[15] 1488 = 398)) (by decide : step^[15] 398 = 430)) (by decide : step^[15] 430 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_413 :
    ∃ t : ℕ, step^[t] (2 * (162 * 413 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 134134 = 143242) (by decide : step^[15] 143242 = 3190)) (by decide : step^[15] 3190 = 854)) (by decide : step^[15] 854 = 458)) (by decide : step^[15] 458 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_414 :
    ∃ t : ℕ, step^[t] (2 * (162 * 414 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 134458 = 2991) (by decide : step^[15] 2991 = 266)) (by decide : step^[15] 266 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_415 :
    ∃ t : ℕ, step^[t] (2 * (162 * 415 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 134782 = 23988) (by decide : step^[15] 23988 = 25618)) (by decide : step^[15] 25618 = 47)) (by decide : step^[15] 47 = 51)) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_416 :
    ∃ t : ℕ, step^[t] (2 * (162 * 416 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 135106 = 72140) (by decide : step^[15] 72140 = 1606)) (by decide : step^[11] 1606 = 2))⟩
private theorem exists_417 :
    ∃ t : ℕ, step^[t] (2 * (162 * 417 + 161)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 135430 = 3014) (by decide : step^[12] 3014 = 2))⟩
private theorem exists_418 :
    ∃ t : ℕ, step^[t] (2 * (162 * 418 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 135754 = 12082) (by decide : step^[15] 12082 = 1078)) (by decide : step^[15] 1078 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_419 :
    ∃ t : ℕ, step^[t] (2 * (162 * 419 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 136078 = 36329) (by decide : step^[15] 36329 = 38796)) (by decide : step^[15] 38796 = 82862)) (by decide : step^[15] 82862 = 44246)) (by decide : step^[15] 44246 = 11813)) (by decide : step^[15] 11813 = 1052)) (by decide : step^[15] 1052 = 23)) (by decide : step^[15] 23 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_420 :
    ∃ t : ℕ, step^[t] (2 * (162 * 420 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 136402 = 12138) (by decide : step^[15] 12138 = 135)) (by decide : step^[15] 135 = 74)) (by decide : step^[13] 74 = 2))⟩
private theorem exists_421 :
    ∃ t : ℕ, step^[t] (2 * (162 * 421 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 136726 = 146014) (by decide : step^[15] 146014 = 77963)) (by decide : step^[15] 77963 = 83258)) (by decide : step^[15] 83258 = 88918)) (by decide : step^[15] 88918 = 23739)) (by decide : step^[15] 23739 = 101410)) (by decide : step^[15] 101410 = 2258)) (by decide : step^[15] 2258 = 100)) (by decide : step^[9] 100 = 2))⟩
private theorem exists_422 :
    ∃ t : ℕ, step^[t] (2 * (162 * 422 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 137050 = 6098) (by decide : step^[15] 6098 = 6515)) (by decide : step^[15] 6515 = 167002)) (by decide : step^[15] 167002 = 7431)) (by decide : step^[15] 7431 = 31750)) (by decide : step^[15] 31750 = 29)) (by decide : step^[15] 29 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_423 :
    ∃ t : ℕ, step^[t] (2 * (162 * 423 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 137374 = 12226) (by decide : step^[15] 12226 = 6530)) (by decide : step^[15] 6530 = 36)) (by decide : step^[15] 36 = 80)) (by decide : step^[15] 80 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_424 :
    ∃ t : ℕ, step^[t] (2 * (162 * 424 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 137698 = 6128) (by decide : step^[15] 6128 = 78550)) (by decide : step^[15] 78550 = 1747)) (by decide : step^[15] 1747 = 933)) (by decide : step^[15] 933 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_425 :
    ∃ t : ℕ, step^[t] (2 * (162 * 425 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 138022 = 1023) (by decide : step^[15] 1023 = 104974)) (by decide : step^[15] 104974 = 224206)) (by decide : step^[15] 224206 = 239426)) (by decide : step^[15] 239426 = 63922)) (by decide : step^[15] 63922 = 1422)) (by decide : step^[15] 1422 = 382)) (by decide : step^[15] 382 = 410)) (by decide : step^[15] 410 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_426 :
    ∃ t : ℕ, step^[t] (2 * (162 * 426 + 161)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 138346 = 22) (by decide : step^[8] 22 = 2))⟩
private theorem exists_427 :
    ∃ t : ℕ, step^[t] (2 * (162 * 427 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 138670 = 6170) (by decide : step^[15] 6170 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_428 :
    ∃ t : ℕ, step^[t] (2 * (162 * 428 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 138994 = 6184) (by decide : step^[15] 6184 = 275)) (by decide : step^[15] 275 = 24)) (by decide : step^[14] 24 = 2))⟩
private theorem exists_429 :
    ∃ t : ℕ, step^[t] (2 * (162 * 429 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 139318 = 148776) (by decide : step^[15] 148776 = 158876)) (by decide : step^[15] 158876 = 84830)) (by decide : step^[15] 84830 = 3774)) (by decide : step^[15] 3774 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_430 :
    ∃ t : ℕ, step^[t] (2 * (162 * 430 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 139642 = 6213) (by decide : step^[15] 6213 = 3318)) (by decide : step^[15] 3318 = 74)) (by decide : step^[13] 74 = 2))⟩
private theorem exists_431 :
    ∃ t : ℕ, step^[t] (2 * (162 * 431 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 139966 = 24911) (by decide : step^[15] 24911 = 53205)) (by decide : step^[15] 53205 = 14204)) (by decide : step^[15] 14204 = 7586)) (by decide : step^[15] 7586 = 84)) (by decide : step^[15] 84 = 2186)) (by decide : step^[15] 2186 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_432 :
    ∃ t : ℕ, step^[t] (2 * (162 * 432 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 140290 = 1560) (by decide : step^[15] 1560 = 69)) (by decide : step^[15] 69 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_433 :
    ∃ t : ℕ, step^[t] (2 * (162 * 433 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 140614 = 25028) (by decide : step^[15] 25028 = 160370)) (by decide : step^[15] 160370 = 85630)) (by decide : step^[15] 85630 = 15240)) (by decide : step^[15] 15240 = 1356)) (by decide : step^[15] 1356 = 725)) (by decide : step^[15] 725 = 194)) (by decide : step^[15] 194 = 214)) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_434 :
    ∃ t : ℕ, step^[t] (2 * (162 * 434 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 140938 = 6272) (by decide : step^[15] 6272 = 838)) (by decide : step^[15] 838 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_435 :
    ∃ t : ℕ, step^[t] (2 * (162 * 435 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 141262 = 6285) (by decide : step^[15] 6285 = 13425)) (by decide : step^[15] 13425 = 50)) (by decide : step^[15] 50 = 2))⟩
private theorem exists_436 :
    ∃ t : ℕ, step^[t] (2 * (162 * 436 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 141586 = 151199) (by decide : step^[15] 151199 = 645848)) (by decide : step^[15] 645848 = 7186)) (by decide : step^[15] 7186 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_437 :
    ∃ t : ℕ, step^[t] (2 * (162 * 437 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 141910 = 6314) (by decide : step^[15] 6314 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_438 :
    ∃ t : ℕ, step^[t] (2 * (162 * 438 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 142234 = 527) (by decide : step^[15] 527 = 13534)) (by decide : step^[15] 13534 = 7227)) (by decide : step^[15] 7227 = 15442)) (by decide : step^[15] 15442 = 16493)) (by decide : step^[15] 16493 = 17614)) (by decide : step^[15] 17614 = 1567)) (by decide : step^[15] 1567 = 1674)) (by decide : step^[15] 1674 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_439 :
    ∃ t : ℕ, step^[t] (2 * (162 * 439 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 142558 = 76118) (by decide : step^[15] 76118 = 423)) (by decide : step^[15] 423 = 454)) (by decide : step^[6] 454 = 2))⟩
private theorem exists_440 :
    ∃ t : ℕ, step^[t] (2 * (162 * 440 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 142882 = 12716) (by decide : step^[15] 12716 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_441 :
    ∃ t : ℕ, step^[t] (2 * (162 * 441 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 143206 = 44) (by decide : step^[15] 44 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_442 :
    ∃ t : ℕ, step^[t] (2 * (162 * 442 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 143530 = 266) (by decide : step^[15] 266 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_443 :
    ∃ t : ℕ, step^[t] (2 * (162 * 443 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 143854 = 12802) (by decide : step^[15] 12802 = 286)) (by decide : step^[15] 286 = 310)) (by decide : step^[15] 310 = 334)) (by decide : step^[15] 334 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_444 :
    ∃ t : ℕ, step^[t] (2 * (162 * 444 + 161)) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 144178 = 534) (by decide : step^[12] 534 = 2))⟩
private theorem exists_445 :
    ∃ t : ℕ, step^[t] (2 * (162 * 445 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 144502 = 6430) (by decide : step^[15] 6430 = 572)) (by decide : step^[15] 572 = 1838)) (by decide : step^[15] 1838 = 41)) (by decide : step^[15] 41 = 45)) (by decide : step^[15] 45 = 1186)) (by decide : step^[15] 1186 = 638)) (by decide : step^[15] 638 = 2734)) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_446 :
    ∃ t : ℕ, step^[t] (2 * (162 * 446 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 144826 = 6444) (by decide : step^[15] 6444 = 6884)) (by decide : step^[15] 6884 = 76)) (by decide : step^[15] 76 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_447 :
    ∃ t : ℕ, step^[t] (2 * (162 * 447 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 145150 = 620014) (by decide : step^[15] 620014 = 27587)) (by decide : step^[15] 27587 = 1227)) (by decide : step^[15] 1227 = 27)) (by decide : step^[15] 27 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_448 :
    ∃ t : ℕ, step^[t] (2 * (162 * 448 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 145474 = 77678) (by decide : step^[15] 77678 = 3456)) (by decide : step^[15] 3456 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_449 :
    ∃ t : ℕ, step^[t] (2 * (162 * 449 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 145798 = 540) (by decide : step^[15] 540 = 72)) (by decide : step^[15] 72 = 80)) (by decide : step^[15] 80 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_450 :
    ∃ t : ℕ, step^[t] (2 * (162 * 450 + 161)) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 146122 = 135) (by decide : step^[15] 135 = 74)) (by decide : step^[13] 74 = 2))⟩

private theorem block_301_325 (i : ℕ) (hlo : 301 ≤ i) (hhi : i ≤ 325) :
    ∃ t : ℕ, step^[t] (2 * (162 * i + 161)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (162 * i + 161)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (162 * i + 161)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (162 * i + 161)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (162 * i + 161)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (162 * i + 161)) = 2 := by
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
    ∃ t : ℕ, step^[t] (2 * (162 * i + 161)) = 2 := by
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

def H1 : Prop := ∀ i : ℕ, 300 < i → i ≤ 450 → ∃ t : ℕ, step^[t] (2 * (162 * i + 161)) = 2

def H2 : Prop := ∀ i : ℕ, 450 < i → ∃ t : ℕ, step^[t] (2 * (162 * i + 161)) = 2

theorem H1_holds : H1 := by
  intro i hlo hhi
  have hl : 301 ≤ i := by omega
  exact of_range i hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a401314_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 i hlo
  by_cases hle : i ≤ 450
  · exact h1 i hlo hle
  · exact h2 i (by omega)

end OMA.R_oeis_a401314_R2_H2_R1_H2_R1_H2_R1_H2_R1
