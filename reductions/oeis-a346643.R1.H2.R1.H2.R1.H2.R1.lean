import OMAReductions.R_oeis_a346643_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a346643.R1.H2.R1.H2.R1 at n = 450 (cases in [301, 450]). -/

namespace OMA.R_oeis_a346643_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a346643

private theorem exists_301 (he : Even 301) (h16 : ¬ (16 ∣ 301)) (hne : 301 ≠ 158) : ∃ w x y z : ℕ, P 301 w x y z :=
  absurd he (by decide)
private theorem exists_302 (he : Even 302) (h16 : ¬ (16 ∣ 302)) (hne : 302 ≠ 158) : ∃ w x y z : ℕ, P 302 w x y z :=
  ⟨3, 5, 3, 0, by unfold P; norm_num⟩
private theorem exists_303 (he : Even 303) (h16 : ¬ (16 ∣ 303)) (hne : 303 ≠ 158) : ∃ w x y z : ℕ, P 303 w x y z :=
  absurd he (by decide)
private theorem exists_304 (he : Even 304) (h16 : ¬ (16 ∣ 304)) (hne : 304 ≠ 158) : ∃ w x y z : ℕ, P 304 w x y z :=
  absurd (by decide) h16
private theorem exists_305 (he : Even 305) (h16 : ¬ (16 ∣ 305)) (hne : 305 ≠ 158) : ∃ w x y z : ℕ, P 305 w x y z :=
  absurd he (by decide)
private theorem exists_306 (he : Even 306) (h16 : ¬ (16 ∣ 306)) (hne : 306 ≠ 158) : ∃ w x y z : ℕ, P 306 w x y z :=
  ⟨16, 5, 0, 0, by unfold P; norm_num⟩
private theorem exists_307 (he : Even 307) (h16 : ¬ (16 ∣ 307)) (hne : 307 ≠ 158) : ∃ w x y z : ℕ, P 307 w x y z :=
  absurd he (by decide)
private theorem exists_308 (he : Even 308) (h16 : ¬ (16 ∣ 308)) (hne : 308 ≠ 158) : ∃ w x y z : ℕ, P 308 w x y z :=
  ⟨4, 12, 0, 1, by unfold P; norm_num⟩
private theorem exists_309 (he : Even 309) (h16 : ¬ (16 ∣ 309)) (hne : 309 ≠ 158) : ∃ w x y z : ℕ, P 309 w x y z :=
  absurd he (by decide)
private theorem exists_310 (he : Even 310) (h16 : ¬ (16 ∣ 310)) (hne : 310 ≠ 158) : ∃ w x y z : ℕ, P 310 w x y z :=
  ⟨17, 3, 1, 0, by unfold P; norm_num⟩
private theorem exists_311 (he : Even 311) (h16 : ¬ (16 ∣ 311)) (hne : 311 ≠ 158) : ∃ w x y z : ℕ, P 311 w x y z :=
  absurd he (by decide)
private theorem exists_312 (he : Even 312) (h16 : ¬ (16 ∣ 312)) (hne : 312 ≠ 158) : ∃ w x y z : ℕ, P 312 w x y z :=
  ⟨16, 2, 2, 0, by unfold P; norm_num⟩
private theorem exists_313 (he : Even 313) (h16 : ¬ (16 ∣ 313)) (hne : 313 ≠ 158) : ∃ w x y z : ℕ, P 313 w x y z :=
  absurd he (by decide)
private theorem exists_314 (he : Even 314) (h16 : ¬ (16 ∣ 314)) (hne : 314 ≠ 158) : ∃ w x y z : ℕ, P 314 w x y z :=
  ⟨17, 3, 1, 1, by unfold P; norm_num⟩
private theorem exists_315 (he : Even 315) (h16 : ¬ (16 ∣ 315)) (hne : 315 ≠ 158) : ∃ w x y z : ℕ, P 315 w x y z :=
  absurd he (by decide)
private theorem exists_316 (he : Even 316) (h16 : ¬ (16 ∣ 316)) (hne : 316 ≠ 158) : ∃ w x y z : ℕ, P 316 w x y z :=
  ⟨5, 12, 1, 0, by unfold P; norm_num⟩
private theorem exists_317 (he : Even 317) (h16 : ¬ (16 ∣ 317)) (hne : 317 ≠ 158) : ∃ w x y z : ℕ, P 317 w x y z :=
  absurd he (by decide)
private theorem exists_318 (he : Even 318) (h16 : ¬ (16 ∣ 318)) (hne : 318 ≠ 158) : ∃ w x y z : ℕ, P 318 w x y z :=
  ⟨5, 5, 3, 0, by unfold P; norm_num⟩
private theorem exists_319 (he : Even 319) (h16 : ¬ (16 ∣ 319)) (hne : 319 ≠ 158) : ∃ w x y z : ℕ, P 319 w x y z :=
  absurd he (by decide)
private theorem exists_320 (he : Even 320) (h16 : ¬ (16 ∣ 320)) (hne : 320 ≠ 158) : ∃ w x y z : ℕ, P 320 w x y z :=
  absurd (by decide) h16
private theorem exists_321 (he : Even 321) (h16 : ¬ (16 ∣ 321)) (hne : 321 ≠ 158) : ∃ w x y z : ℕ, P 321 w x y z :=
  absurd he (by decide)
private theorem exists_322 (he : Even 322) (h16 : ¬ (16 ∣ 322)) (hne : 322 ≠ 158) : ∃ w x y z : ℕ, P 322 w x y z :=
  ⟨16, 3, 2, 0, by unfold P; norm_num⟩
private theorem exists_323 (he : Even 323) (h16 : ¬ (16 ∣ 323)) (hne : 323 ≠ 158) : ∃ w x y z : ℕ, P 323 w x y z :=
  absurd he (by decide)
private theorem exists_324 (he : Even 324) (h16 : ¬ (16 ∣ 324)) (hne : 324 ≠ 158) : ∃ w x y z : ℕ, P 324 w x y z :=
  ⟨18, 0, 0, 0, by unfold P; norm_num⟩
private theorem exists_325 (he : Even 325) (h16 : ¬ (16 ∣ 325)) (hne : 325 ≠ 158) : ∃ w x y z : ℕ, P 325 w x y z :=
  absurd he (by decide)
private theorem exists_326 (he : Even 326) (h16 : ¬ (16 ∣ 326)) (hne : 326 ≠ 158) : ∃ w x y z : ℕ, P 326 w x y z :=
  ⟨18, 1, 0, 0, by unfold P; norm_num⟩
private theorem exists_327 (he : Even 327) (h16 : ¬ (16 ∣ 327)) (hne : 327 ≠ 158) : ∃ w x y z : ℕ, P 327 w x y z :=
  absurd he (by decide)
private theorem exists_328 (he : Even 328) (h16 : ¬ (16 ∣ 328)) (hne : 328 ≠ 158) : ∃ w x y z : ℕ, P 328 w x y z :=
  ⟨16, 6, 0, 0, by unfold P; norm_num⟩
private theorem exists_329 (he : Even 329) (h16 : ¬ (16 ∣ 329)) (hne : 329 ≠ 158) : ∃ w x y z : ℕ, P 329 w x y z :=
  absurd he (by decide)
private theorem exists_330 (he : Even 330) (h16 : ¬ (16 ∣ 330)) (hne : 330 ≠ 158) : ∃ w x y z : ℕ, P 330 w x y z :=
  ⟨18, 1, 0, 1, by unfold P; norm_num⟩
private theorem exists_331 (he : Even 331) (h16 : ¬ (16 ∣ 331)) (hne : 331 ≠ 158) : ∃ w x y z : ℕ, P 331 w x y z :=
  absurd he (by decide)
private theorem exists_332 (he : Even 332) (h16 : ¬ (16 ∣ 332)) (hne : 332 ≠ 158) : ∃ w x y z : ℕ, P 332 w x y z :=
  ⟨18, 2, 0, 0, by unfold P; norm_num⟩
private theorem exists_333 (he : Even 333) (h16 : ¬ (16 ∣ 333)) (hne : 333 ≠ 158) : ∃ w x y z : ℕ, P 333 w x y z :=
  absurd he (by decide)
private theorem exists_334 (he : Even 334) (h16 : ¬ (16 ∣ 334)) (hne : 334 ≠ 158) : ∃ w x y z : ℕ, P 334 w x y z :=
  ⟨13, 9, 1, 0, by unfold P; norm_num⟩
private theorem exists_335 (he : Even 335) (h16 : ¬ (16 ∣ 335)) (hne : 335 ≠ 158) : ∃ w x y z : ℕ, P 335 w x y z :=
  absurd he (by decide)
private theorem exists_336 (he : Even 336) (h16 : ¬ (16 ∣ 336)) (hne : 336 ≠ 158) : ∃ w x y z : ℕ, P 336 w x y z :=
  absurd (by decide) h16
private theorem exists_337 (he : Even 337) (h16 : ¬ (16 ∣ 337)) (hne : 337 ≠ 158) : ∃ w x y z : ℕ, P 337 w x y z :=
  absurd he (by decide)
private theorem exists_338 (he : Even 338) (h16 : ¬ (16 ∣ 338)) (hne : 338 ≠ 158) : ∃ w x y z : ℕ, P 338 w x y z :=
  ⟨0, 13, 0, 0, by unfold P; norm_num⟩
private theorem exists_339 (he : Even 339) (h16 : ¬ (16 ∣ 339)) (hne : 339 ≠ 158) : ∃ w x y z : ℕ, P 339 w x y z :=
  absurd he (by decide)
private theorem exists_340 (he : Even 340) (h16 : ¬ (16 ∣ 340)) (hne : 340 ≠ 158) : ∃ w x y z : ℕ, P 340 w x y z :=
  ⟨7, 12, 1, 0, by unfold P; norm_num⟩
private theorem exists_341 (he : Even 341) (h16 : ¬ (16 ∣ 341)) (hne : 341 ≠ 158) : ∃ w x y z : ℕ, P 341 w x y z :=
  absurd he (by decide)
private theorem exists_342 (he : Even 342) (h16 : ¬ (16 ∣ 342)) (hne : 342 ≠ 158) : ∃ w x y z : ℕ, P 342 w x y z :=
  ⟨18, 3, 0, 0, by unfold P; norm_num⟩
private theorem exists_343 (he : Even 343) (h16 : ¬ (16 ∣ 343)) (hne : 343 ≠ 158) : ∃ w x y z : ℕ, P 343 w x y z :=
  absurd he (by decide)
private theorem exists_344 (he : Even 344) (h16 : ¬ (16 ∣ 344)) (hne : 344 ≠ 158) : ∃ w x y z : ℕ, P 344 w x y z :=
  ⟨12, 10, 0, 0, by unfold P; norm_num⟩
private theorem exists_345 (he : Even 345) (h16 : ¬ (16 ∣ 345)) (hne : 345 ≠ 158) : ∃ w x y z : ℕ, P 345 w x y z :=
  absurd he (by decide)
private theorem exists_346 (he : Even 346) (h16 : ¬ (16 ∣ 346)) (hne : 346 ≠ 158) : ∃ w x y z : ℕ, P 346 w x y z :=
  ⟨18, 3, 0, 1, by unfold P; norm_num⟩
private theorem exists_347 (he : Even 347) (h16 : ¬ (16 ∣ 347)) (hne : 347 ≠ 158) : ∃ w x y z : ℕ, P 347 w x y z :=
  absurd he (by decide)
private theorem exists_348 (he : Even 348) (h16 : ¬ (16 ∣ 348)) (hne : 348 ≠ 158) : ∃ w x y z : ℕ, P 348 w x y z :=
  ⟨10, 10, 2, 0, by unfold P; norm_num⟩
private theorem exists_349 (he : Even 349) (h16 : ¬ (16 ∣ 349)) (hne : 349 ≠ 158) : ∃ w x y z : ℕ, P 349 w x y z :=
  absurd he (by decide)
private theorem exists_350 (he : Even 350) (h16 : ¬ (16 ∣ 350)) (hne : 350 ≠ 158) : ∃ w x y z : ℕ, P 350 w x y z :=
  ⟨3, 13, 1, 0, by unfold P; norm_num⟩
private theorem exists_351 (he : Even 351) (h16 : ¬ (16 ∣ 351)) (hne : 351 ≠ 158) : ∃ w x y z : ℕ, P 351 w x y z :=
  absurd he (by decide)
private theorem exists_352 (he : Even 352) (h16 : ¬ (16 ∣ 352)) (hne : 352 ≠ 158) : ∃ w x y z : ℕ, P 352 w x y z :=
  absurd (by decide) h16
private theorem exists_353 (he : Even 353) (h16 : ¬ (16 ∣ 353)) (hne : 353 ≠ 158) : ∃ w x y z : ℕ, P 353 w x y z :=
  absurd he (by decide)
private theorem exists_354 (he : Even 354) (h16 : ¬ (16 ∣ 354)) (hne : 354 ≠ 158) : ∃ w x y z : ℕ, P 354 w x y z :=
  ⟨16, 7, 0, 0, by unfold P; norm_num⟩
private theorem exists_355 (he : Even 355) (h16 : ¬ (16 ∣ 355)) (hne : 355 ≠ 158) : ∃ w x y z : ℕ, P 355 w x y z :=
  absurd he (by decide)
private theorem exists_356 (he : Even 356) (h16 : ¬ (16 ∣ 356)) (hne : 356 ≠ 158) : ∃ w x y z : ℕ, P 356 w x y z :=
  ⟨18, 4, 0, 0, by unfold P; norm_num⟩
private theorem exists_357 (he : Even 357) (h16 : ¬ (16 ∣ 357)) (hne : 357 ≠ 158) : ∃ w x y z : ℕ, P 357 w x y z :=
  absurd he (by decide)
private theorem exists_358 (he : Even 358) (h16 : ¬ (16 ∣ 358)) (hne : 358 ≠ 158) : ∃ w x y z : ℕ, P 358 w x y z :=
  ⟨14, 9, 0, 0, by unfold P; norm_num⟩
private theorem exists_359 (he : Even 359) (h16 : ¬ (16 ∣ 359)) (hne : 359 ≠ 158) : ∃ w x y z : ℕ, P 359 w x y z :=
  absurd he (by decide)
private theorem exists_360 (he : Even 360) (h16 : ¬ (16 ∣ 360)) (hne : 360 ≠ 158) : ∃ w x y z : ℕ, P 360 w x y z :=
  ⟨18, 4, 0, 1, by unfold P; norm_num⟩
private theorem exists_361 (he : Even 361) (h16 : ¬ (16 ∣ 361)) (hne : 361 ≠ 158) : ∃ w x y z : ℕ, P 361 w x y z :=
  absurd he (by decide)
private theorem exists_362 (he : Even 362) (h16 : ¬ (16 ∣ 362)) (hne : 362 ≠ 158) : ∃ w x y z : ℕ, P 362 w x y z :=
  ⟨14, 9, 0, 1, by unfold P; norm_num⟩
private theorem exists_363 (he : Even 363) (h16 : ¬ (16 ∣ 363)) (hne : 363 ≠ 158) : ∃ w x y z : ℕ, P 363 w x y z :=
  absurd he (by decide)
private theorem exists_364 (he : Even 364) (h16 : ¬ (16 ∣ 364)) (hne : 364 ≠ 158) : ∃ w x y z : ℕ, P 364 w x y z :=
  ⟨19, 0, 1, 0, by unfold P; norm_num⟩
private theorem exists_365 (he : Even 365) (h16 : ¬ (16 ∣ 365)) (hne : 365 ≠ 158) : ∃ w x y z : ℕ, P 365 w x y z :=
  absurd he (by decide)
private theorem exists_366 (he : Even 366) (h16 : ¬ (16 ∣ 366)) (hne : 366 ≠ 158) : ∃ w x y z : ℕ, P 366 w x y z :=
  ⟨19, 1, 1, 0, by unfold P; norm_num⟩
private theorem exists_367 (he : Even 367) (h16 : ¬ (16 ∣ 367)) (hne : 367 ≠ 158) : ∃ w x y z : ℕ, P 367 w x y z :=
  absurd he (by decide)
private theorem exists_368 (he : Even 368) (h16 : ¬ (16 ∣ 368)) (hne : 368 ≠ 158) : ∃ w x y z : ℕ, P 368 w x y z :=
  absurd (by decide) h16
private theorem exists_369 (he : Even 369) (h16 : ¬ (16 ∣ 369)) (hne : 369 ≠ 158) : ∃ w x y z : ℕ, P 369 w x y z :=
  absurd he (by decide)
private theorem exists_370 (he : Even 370) (h16 : ¬ (16 ∣ 370)) (hne : 370 ≠ 158) : ∃ w x y z : ℕ, P 370 w x y z :=
  ⟨19, 1, 1, 1, by unfold P; norm_num⟩
private theorem exists_371 (he : Even 371) (h16 : ¬ (16 ∣ 371)) (hne : 371 ≠ 158) : ∃ w x y z : ℕ, P 371 w x y z :=
  absurd he (by decide)
private theorem exists_372 (he : Even 372) (h16 : ¬ (16 ∣ 372)) (hne : 372 ≠ 158) : ∃ w x y z : ℕ, P 372 w x y z :=
  ⟨19, 2, 1, 0, by unfold P; norm_num⟩
private theorem exists_373 (he : Even 373) (h16 : ¬ (16 ∣ 373)) (hne : 373 ≠ 158) : ∃ w x y z : ℕ, P 373 w x y z :=
  absurd he (by decide)
private theorem exists_374 (he : Even 374) (h16 : ¬ (16 ∣ 374)) (hne : 374 ≠ 158) : ∃ w x y z : ℕ, P 374 w x y z :=
  ⟨18, 5, 0, 0, by unfold P; norm_num⟩
private theorem exists_375 (he : Even 375) (h16 : ¬ (16 ∣ 375)) (hne : 375 ≠ 158) : ∃ w x y z : ℕ, P 375 w x y z :=
  absurd he (by decide)
private theorem exists_376 (he : Even 376) (h16 : ¬ (16 ∣ 376)) (hne : 376 ≠ 158) : ∃ w x y z : ℕ, P 376 w x y z :=
  ⟨16, 6, 2, 0, by unfold P; norm_num⟩
private theorem exists_377 (he : Even 377) (h16 : ¬ (16 ∣ 377)) (hne : 377 ≠ 158) : ∃ w x y z : ℕ, P 377 w x y z :=
  absurd he (by decide)
private theorem exists_378 (he : Even 378) (h16 : ¬ (16 ∣ 378)) (hne : 378 ≠ 158) : ∃ w x y z : ℕ, P 378 w x y z :=
  ⟨18, 5, 0, 1, by unfold P; norm_num⟩
private theorem exists_379 (he : Even 379) (h16 : ¬ (16 ∣ 379)) (hne : 379 ≠ 158) : ∃ w x y z : ℕ, P 379 w x y z :=
  absurd he (by decide)
private theorem exists_380 (he : Even 380) (h16 : ¬ (16 ∣ 380)) (hne : 380 ≠ 158) : ∃ w x y z : ℕ, P 380 w x y z :=
  ⟨18, 2, 2, 0, by unfold P; norm_num⟩
private theorem exists_381 (he : Even 381) (h16 : ¬ (16 ∣ 381)) (hne : 381 ≠ 158) : ∃ w x y z : ℕ, P 381 w x y z :=
  absurd he (by decide)
private theorem exists_382 (he : Even 382) (h16 : ¬ (16 ∣ 382)) (hne : 382 ≠ 158) : ∃ w x y z : ℕ, P 382 w x y z :=
  ⟨19, 3, 1, 0, by unfold P; norm_num⟩
private theorem exists_383 (he : Even 383) (h16 : ¬ (16 ∣ 383)) (hne : 383 ≠ 158) : ∃ w x y z : ℕ, P 383 w x y z :=
  absurd he (by decide)
private theorem exists_384 (he : Even 384) (h16 : ¬ (16 ∣ 384)) (hne : 384 ≠ 158) : ∃ w x y z : ℕ, P 384 w x y z :=
  absurd (by decide) h16
private theorem exists_385 (he : Even 385) (h16 : ¬ (16 ∣ 385)) (hne : 385 ≠ 158) : ∃ w x y z : ℕ, P 385 w x y z :=
  absurd he (by decide)
private theorem exists_386 (he : Even 386) (h16 : ¬ (16 ∣ 386)) (hne : 386 ≠ 158) : ∃ w x y z : ℕ, P 386 w x y z :=
  ⟨12, 11, 0, 0, by unfold P; norm_num⟩
private theorem exists_387 (he : Even 387) (h16 : ¬ (16 ∣ 387)) (hne : 387 ≠ 158) : ∃ w x y z : ℕ, P 387 w x y z :=
  absurd he (by decide)
private theorem exists_388 (he : Even 388) (h16 : ¬ (16 ∣ 388)) (hne : 388 ≠ 158) : ∃ w x y z : ℕ, P 388 w x y z :=
  ⟨10, 12, 0, 0, by unfold P; norm_num⟩
private theorem exists_389 (he : Even 389) (h16 : ¬ (16 ∣ 389)) (hne : 389 ≠ 158) : ∃ w x y z : ℕ, P 389 w x y z :=
  absurd he (by decide)
private theorem exists_390 (he : Even 390) (h16 : ¬ (16 ∣ 390)) (hne : 390 ≠ 158) : ∃ w x y z : ℕ, P 390 w x y z :=
  ⟨17, 7, 1, 0, by unfold P; norm_num⟩
private theorem exists_391 (he : Even 391) (h16 : ¬ (16 ∣ 391)) (hne : 391 ≠ 158) : ∃ w x y z : ℕ, P 391 w x y z :=
  absurd he (by decide)
private theorem exists_392 (he : Even 392) (h16 : ¬ (16 ∣ 392)) (hne : 392 ≠ 158) : ∃ w x y z : ℕ, P 392 w x y z :=
  ⟨0, 14, 0, 0, by unfold P; norm_num⟩
private theorem exists_393 (he : Even 393) (h16 : ¬ (16 ∣ 393)) (hne : 393 ≠ 158) : ∃ w x y z : ℕ, P 393 w x y z :=
  absurd he (by decide)
private theorem exists_394 (he : Even 394) (h16 : ¬ (16 ∣ 394)) (hne : 394 ≠ 158) : ∃ w x y z : ℕ, P 394 w x y z :=
  ⟨17, 7, 1, 1, by unfold P; norm_num⟩
private theorem exists_395 (he : Even 395) (h16 : ¬ (16 ∣ 395)) (hne : 395 ≠ 158) : ∃ w x y z : ℕ, P 395 w x y z :=
  absurd he (by decide)
private theorem exists_396 (he : Even 396) (h16 : ¬ (16 ∣ 396)) (hne : 396 ≠ 158) : ∃ w x y z : ℕ, P 396 w x y z :=
  ⟨18, 6, 0, 0, by unfold P; norm_num⟩
private theorem exists_397 (he : Even 397) (h16 : ¬ (16 ∣ 397)) (hne : 397 ≠ 158) : ∃ w x y z : ℕ, P 397 w x y z :=
  absurd he (by decide)
private theorem exists_398 (he : Even 398) (h16 : ¬ (16 ∣ 398)) (hne : 398 ≠ 158) : ∃ w x y z : ℕ, P 398 w x y z :=
  ⟨13, 9, 1, 2, by unfold P; norm_num⟩
private theorem exists_399 (he : Even 399) (h16 : ¬ (16 ∣ 399)) (hne : 399 ≠ 158) : ∃ w x y z : ℕ, P 399 w x y z :=
  absurd he (by decide)
private theorem exists_400 (he : Even 400) (h16 : ¬ (16 ∣ 400)) (hne : 400 ≠ 158) : ∃ w x y z : ℕ, P 400 w x y z :=
  absurd (by decide) h16
private theorem exists_401 (he : Even 401) (h16 : ¬ (16 ∣ 401)) (hne : 401 ≠ 158) : ∃ w x y z : ℕ, P 401 w x y z :=
  absurd he (by decide)
private theorem exists_402 (he : Even 402) (h16 : ¬ (16 ∣ 402)) (hne : 402 ≠ 158) : ∃ w x y z : ℕ, P 402 w x y z :=
  ⟨20, 1, 0, 0, by unfold P; norm_num⟩
private theorem exists_403 (he : Even 403) (h16 : ¬ (16 ∣ 403)) (hne : 403 ≠ 158) : ∃ w x y z : ℕ, P 403 w x y z :=
  absurd he (by decide)
private theorem exists_404 (he : Even 404) (h16 : ¬ (16 ∣ 404)) (hne : 404 ≠ 158) : ∃ w x y z : ℕ, P 404 w x y z :=
  ⟨3, 14, 1, 0, by unfold P; norm_num⟩
private theorem exists_405 (he : Even 405) (h16 : ¬ (16 ∣ 405)) (hne : 405 ≠ 158) : ∃ w x y z : ℕ, P 405 w x y z :=
  absurd he (by decide)
private theorem exists_406 (he : Even 406) (h16 : ¬ (16 ∣ 406)) (hne : 406 ≠ 158) : ∃ w x y z : ℕ, P 406 w x y z :=
  ⟨14, 9, 2, 0, by unfold P; norm_num⟩
private theorem exists_407 (he : Even 407) (h16 : ¬ (16 ∣ 407)) (hne : 407 ≠ 158) : ∃ w x y z : ℕ, P 407 w x y z :=
  absurd he (by decide)
private theorem exists_408 (he : Even 408) (h16 : ¬ (16 ∣ 408)) (hne : 408 ≠ 158) : ∃ w x y z : ℕ, P 408 w x y z :=
  ⟨20, 2, 0, 0, by unfold P; norm_num⟩
private theorem exists_409 (he : Even 409) (h16 : ¬ (16 ∣ 409)) (hne : 409 ≠ 158) : ∃ w x y z : ℕ, P 409 w x y z :=
  absurd he (by decide)
private theorem exists_410 (he : Even 410) (h16 : ¬ (16 ∣ 410)) (hne : 410 ≠ 158) : ∃ w x y z : ℕ, P 410 w x y z :=
  ⟨14, 9, 2, 1, by unfold P; norm_num⟩
private theorem exists_411 (he : Even 411) (h16 : ¬ (16 ∣ 411)) (hne : 411 ≠ 158) : ∃ w x y z : ℕ, P 411 w x y z :=
  absurd he (by decide)
private theorem exists_412 (he : Even 412) (h16 : ¬ (16 ∣ 412)) (hne : 412 ≠ 158) : ∃ w x y z : ℕ, P 412 w x y z :=
  ⟨11, 12, 1, 0, by unfold P; norm_num⟩
private theorem exists_413 (he : Even 413) (h16 : ¬ (16 ∣ 413)) (hne : 413 ≠ 158) : ∃ w x y z : ℕ, P 413 w x y z :=
  absurd he (by decide)
private theorem exists_414 (he : Even 414) (h16 : ¬ (16 ∣ 414)) (hne : 414 ≠ 158) : ∃ w x y z : ℕ, P 414 w x y z :=
  ⟨19, 5, 1, 0, by unfold P; norm_num⟩
private theorem exists_415 (he : Even 415) (h16 : ¬ (16 ∣ 415)) (hne : 415 ≠ 158) : ∃ w x y z : ℕ, P 415 w x y z :=
  absurd he (by decide)
private theorem exists_416 (he : Even 416) (h16 : ¬ (16 ∣ 416)) (hne : 416 ≠ 158) : ∃ w x y z : ℕ, P 416 w x y z :=
  absurd (by decide) h16
private theorem exists_417 (he : Even 417) (h16 : ¬ (16 ∣ 417)) (hne : 417 ≠ 158) : ∃ w x y z : ℕ, P 417 w x y z :=
  absurd he (by decide)
private theorem exists_418 (he : Even 418) (h16 : ¬ (16 ∣ 418)) (hne : 418 ≠ 158) : ∃ w x y z : ℕ, P 418 w x y z :=
  ⟨20, 3, 0, 0, by unfold P; norm_num⟩
private theorem exists_419 (he : Even 419) (h16 : ¬ (16 ∣ 419)) (hne : 419 ≠ 158) : ∃ w x y z : ℕ, P 419 w x y z :=
  absurd he (by decide)
private theorem exists_420 (he : Even 420) (h16 : ¬ (16 ∣ 420)) (hne : 420 ≠ 158) : ∃ w x y z : ℕ, P 420 w x y z :=
  ⟨17, 8, 1, 0, by unfold P; norm_num⟩
private theorem exists_421 (he : Even 421) (h16 : ¬ (16 ∣ 421)) (hne : 421 ≠ 158) : ∃ w x y z : ℕ, P 421 w x y z :=
  absurd he (by decide)
private theorem exists_422 (he : Even 422) (h16 : ¬ (16 ∣ 422)) (hne : 422 ≠ 158) : ∃ w x y z : ℕ, P 422 w x y z :=
  ⟨18, 7, 0, 0, by unfold P; norm_num⟩
private theorem exists_423 (he : Even 423) (h16 : ¬ (16 ∣ 423)) (hne : 423 ≠ 158) : ∃ w x y z : ℕ, P 423 w x y z :=
  absurd he (by decide)
private theorem exists_424 (he : Even 424) (h16 : ¬ (16 ∣ 424)) (hne : 424 ≠ 158) : ∃ w x y z : ℕ, P 424 w x y z :=
  ⟨17, 8, 1, 1, by unfold P; norm_num⟩
private theorem exists_425 (he : Even 425) (h16 : ¬ (16 ∣ 425)) (hne : 425 ≠ 158) : ∃ w x y z : ℕ, P 425 w x y z :=
  absurd he (by decide)
private theorem exists_426 (he : Even 426) (h16 : ¬ (16 ∣ 426)) (hne : 426 ≠ 158) : ∃ w x y z : ℕ, P 426 w x y z :=
  ⟨18, 7, 0, 1, by unfold P; norm_num⟩
private theorem exists_427 (he : Even 427) (h16 : ¬ (16 ∣ 427)) (hne : 427 ≠ 158) : ∃ w x y z : ℕ, P 427 w x y z :=
  absurd he (by decide)
private theorem exists_428 (he : Even 428) (h16 : ¬ (16 ∣ 428)) (hne : 428 ≠ 158) : ∃ w x y z : ℕ, P 428 w x y z :=
  ⟨6, 14, 0, 0, by unfold P; norm_num⟩
private theorem exists_429 (he : Even 429) (h16 : ¬ (16 ∣ 429)) (hne : 429 ≠ 158) : ∃ w x y z : ℕ, P 429 w x y z :=
  absurd he (by decide)
private theorem exists_430 (he : Even 430) (h16 : ¬ (16 ∣ 430)) (hne : 430 ≠ 158) : ∃ w x y z : ℕ, P 430 w x y z :=
  ⟨13, 3, 3, 0, by unfold P; norm_num⟩
private theorem exists_431 (he : Even 431) (h16 : ¬ (16 ∣ 431)) (hne : 431 ≠ 158) : ∃ w x y z : ℕ, P 431 w x y z :=
  absurd he (by decide)
private theorem exists_432 (he : Even 432) (h16 : ¬ (16 ∣ 432)) (hne : 432 ≠ 158) : ∃ w x y z : ℕ, P 432 w x y z :=
  absurd (by decide) h16
private theorem exists_433 (he : Even 433) (h16 : ¬ (16 ∣ 433)) (hne : 433 ≠ 158) : ∃ w x y z : ℕ, P 433 w x y z :=
  absurd he (by decide)
private theorem exists_434 (he : Even 434) (h16 : ¬ (16 ∣ 434)) (hne : 434 ≠ 158) : ∃ w x y z : ℕ, P 434 w x y z :=
  ⟨12, 11, 2, 0, by unfold P; norm_num⟩
private theorem exists_435 (he : Even 435) (h16 : ¬ (16 ∣ 435)) (hne : 435 ≠ 158) : ∃ w x y z : ℕ, P 435 w x y z :=
  absurd he (by decide)
private theorem exists_436 (he : Even 436) (h16 : ¬ (16 ∣ 436)) (hne : 436 ≠ 158) : ∃ w x y z : ℕ, P 436 w x y z :=
  ⟨19, 6, 1, 0, by unfold P; norm_num⟩
private theorem exists_437 (he : Even 437) (h16 : ¬ (16 ∣ 437)) (hne : 437 ≠ 158) : ∃ w x y z : ℕ, P 437 w x y z :=
  absurd he (by decide)
private theorem exists_438 (he : Even 438) (h16 : ¬ (16 ∣ 438)) (hne : 438 ≠ 158) : ∃ w x y z : ℕ, P 438 w x y z :=
  ⟨14, 11, 0, 0, by unfold P; norm_num⟩
private theorem exists_439 (he : Even 439) (h16 : ¬ (16 ∣ 439)) (hne : 439 ≠ 158) : ∃ w x y z : ℕ, P 439 w x y z :=
  absurd he (by decide)
private theorem exists_440 (he : Even 440) (h16 : ¬ (16 ∣ 440)) (hne : 440 ≠ 158) : ∃ w x y z : ℕ, P 440 w x y z :=
  ⟨0, 14, 2, 0, by unfold P; norm_num⟩
private theorem exists_441 (he : Even 441) (h16 : ¬ (16 ∣ 441)) (hne : 441 ≠ 158) : ∃ w x y z : ℕ, P 441 w x y z :=
  absurd he (by decide)
private theorem exists_442 (he : Even 442) (h16 : ¬ (16 ∣ 442)) (hne : 442 ≠ 158) : ∃ w x y z : ℕ, P 442 w x y z :=
  ⟨14, 11, 0, 1, by unfold P; norm_num⟩
private theorem exists_443 (he : Even 443) (h16 : ¬ (16 ∣ 443)) (hne : 443 ≠ 158) : ∃ w x y z : ℕ, P 443 w x y z :=
  absurd he (by decide)
private theorem exists_444 (he : Even 444) (h16 : ¬ (16 ∣ 444)) (hne : 444 ≠ 158) : ∃ w x y z : ℕ, P 444 w x y z :=
  ⟨21, 0, 1, 0, by unfold P; norm_num⟩
private theorem exists_445 (he : Even 445) (h16 : ¬ (16 ∣ 445)) (hne : 445 ≠ 158) : ∃ w x y z : ℕ, P 445 w x y z :=
  absurd he (by decide)
private theorem exists_446 (he : Even 446) (h16 : ¬ (16 ∣ 446)) (hne : 446 ≠ 158) : ∃ w x y z : ℕ, P 446 w x y z :=
  ⟨21, 1, 1, 0, by unfold P; norm_num⟩
private theorem exists_447 (he : Even 447) (h16 : ¬ (16 ∣ 447)) (hne : 447 ≠ 158) : ∃ w x y z : ℕ, P 447 w x y z :=
  absurd he (by decide)
private theorem exists_448 (he : Even 448) (h16 : ¬ (16 ∣ 448)) (hne : 448 ≠ 158) : ∃ w x y z : ℕ, P 448 w x y z :=
  absurd (by decide) h16
private theorem exists_449 (he : Even 449) (h16 : ¬ (16 ∣ 449)) (hne : 449 ≠ 158) : ∃ w x y z : ℕ, P 449 w x y z :=
  absurd he (by decide)
private theorem exists_450 (he : Even 450) (h16 : ¬ (16 ∣ 450)) (hne : 450 ≠ 158) : ∃ w x y z : ℕ, P 450 w x y z :=
  ⟨20, 5, 0, 0, by unfold P; norm_num⟩

private theorem block_301_325 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 325) (h0 : Even n) (h1 : ¬ (16 ∣ n)) (h2 : n ≠ 158) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_301 h0 h1 h2
  · exact exists_302 h0 h1 h2
  · exact exists_303 h0 h1 h2
  · exact exists_304 h0 h1 h2
  · exact exists_305 h0 h1 h2
  · exact exists_306 h0 h1 h2
  · exact exists_307 h0 h1 h2
  · exact exists_308 h0 h1 h2
  · exact exists_309 h0 h1 h2
  · exact exists_310 h0 h1 h2
  · exact exists_311 h0 h1 h2
  · exact exists_312 h0 h1 h2
  · exact exists_313 h0 h1 h2
  · exact exists_314 h0 h1 h2
  · exact exists_315 h0 h1 h2
  · exact exists_316 h0 h1 h2
  · exact exists_317 h0 h1 h2
  · exact exists_318 h0 h1 h2
  · exact exists_319 h0 h1 h2
  · exact exists_320 h0 h1 h2
  · exact exists_321 h0 h1 h2
  · exact exists_322 h0 h1 h2
  · exact exists_323 h0 h1 h2
  · exact exists_324 h0 h1 h2
  · exact exists_325 h0 h1 h2
private theorem block_326_350 (n : ℕ) (hlo : 326 ≤ n) (hhi : n ≤ 350) (h0 : Even n) (h1 : ¬ (16 ∣ n)) (h2 : n ≠ 158) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_326 h0 h1 h2
  · exact exists_327 h0 h1 h2
  · exact exists_328 h0 h1 h2
  · exact exists_329 h0 h1 h2
  · exact exists_330 h0 h1 h2
  · exact exists_331 h0 h1 h2
  · exact exists_332 h0 h1 h2
  · exact exists_333 h0 h1 h2
  · exact exists_334 h0 h1 h2
  · exact exists_335 h0 h1 h2
  · exact exists_336 h0 h1 h2
  · exact exists_337 h0 h1 h2
  · exact exists_338 h0 h1 h2
  · exact exists_339 h0 h1 h2
  · exact exists_340 h0 h1 h2
  · exact exists_341 h0 h1 h2
  · exact exists_342 h0 h1 h2
  · exact exists_343 h0 h1 h2
  · exact exists_344 h0 h1 h2
  · exact exists_345 h0 h1 h2
  · exact exists_346 h0 h1 h2
  · exact exists_347 h0 h1 h2
  · exact exists_348 h0 h1 h2
  · exact exists_349 h0 h1 h2
  · exact exists_350 h0 h1 h2
private theorem block_351_375 (n : ℕ) (hlo : 351 ≤ n) (hhi : n ≤ 375) (h0 : Even n) (h1 : ¬ (16 ∣ n)) (h2 : n ≠ 158) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_351 h0 h1 h2
  · exact exists_352 h0 h1 h2
  · exact exists_353 h0 h1 h2
  · exact exists_354 h0 h1 h2
  · exact exists_355 h0 h1 h2
  · exact exists_356 h0 h1 h2
  · exact exists_357 h0 h1 h2
  · exact exists_358 h0 h1 h2
  · exact exists_359 h0 h1 h2
  · exact exists_360 h0 h1 h2
  · exact exists_361 h0 h1 h2
  · exact exists_362 h0 h1 h2
  · exact exists_363 h0 h1 h2
  · exact exists_364 h0 h1 h2
  · exact exists_365 h0 h1 h2
  · exact exists_366 h0 h1 h2
  · exact exists_367 h0 h1 h2
  · exact exists_368 h0 h1 h2
  · exact exists_369 h0 h1 h2
  · exact exists_370 h0 h1 h2
  · exact exists_371 h0 h1 h2
  · exact exists_372 h0 h1 h2
  · exact exists_373 h0 h1 h2
  · exact exists_374 h0 h1 h2
  · exact exists_375 h0 h1 h2
private theorem block_376_400 (n : ℕ) (hlo : 376 ≤ n) (hhi : n ≤ 400) (h0 : Even n) (h1 : ¬ (16 ∣ n)) (h2 : n ≠ 158) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_376 h0 h1 h2
  · exact exists_377 h0 h1 h2
  · exact exists_378 h0 h1 h2
  · exact exists_379 h0 h1 h2
  · exact exists_380 h0 h1 h2
  · exact exists_381 h0 h1 h2
  · exact exists_382 h0 h1 h2
  · exact exists_383 h0 h1 h2
  · exact exists_384 h0 h1 h2
  · exact exists_385 h0 h1 h2
  · exact exists_386 h0 h1 h2
  · exact exists_387 h0 h1 h2
  · exact exists_388 h0 h1 h2
  · exact exists_389 h0 h1 h2
  · exact exists_390 h0 h1 h2
  · exact exists_391 h0 h1 h2
  · exact exists_392 h0 h1 h2
  · exact exists_393 h0 h1 h2
  · exact exists_394 h0 h1 h2
  · exact exists_395 h0 h1 h2
  · exact exists_396 h0 h1 h2
  · exact exists_397 h0 h1 h2
  · exact exists_398 h0 h1 h2
  · exact exists_399 h0 h1 h2
  · exact exists_400 h0 h1 h2
private theorem block_401_425 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 425) (h0 : Even n) (h1 : ¬ (16 ∣ n)) (h2 : n ≠ 158) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_401 h0 h1 h2
  · exact exists_402 h0 h1 h2
  · exact exists_403 h0 h1 h2
  · exact exists_404 h0 h1 h2
  · exact exists_405 h0 h1 h2
  · exact exists_406 h0 h1 h2
  · exact exists_407 h0 h1 h2
  · exact exists_408 h0 h1 h2
  · exact exists_409 h0 h1 h2
  · exact exists_410 h0 h1 h2
  · exact exists_411 h0 h1 h2
  · exact exists_412 h0 h1 h2
  · exact exists_413 h0 h1 h2
  · exact exists_414 h0 h1 h2
  · exact exists_415 h0 h1 h2
  · exact exists_416 h0 h1 h2
  · exact exists_417 h0 h1 h2
  · exact exists_418 h0 h1 h2
  · exact exists_419 h0 h1 h2
  · exact exists_420 h0 h1 h2
  · exact exists_421 h0 h1 h2
  · exact exists_422 h0 h1 h2
  · exact exists_423 h0 h1 h2
  · exact exists_424 h0 h1 h2
  · exact exists_425 h0 h1 h2
private theorem block_426_450 (n : ℕ) (hlo : 426 ≤ n) (hhi : n ≤ 450) (h0 : Even n) (h1 : ¬ (16 ∣ n)) (h2 : n ≠ 158) :
    ∃ w x y z : ℕ, P n w x y z := by
  interval_cases n
  · exact exists_426 h0 h1 h2
  · exact exists_427 h0 h1 h2
  · exact exists_428 h0 h1 h2
  · exact exists_429 h0 h1 h2
  · exact exists_430 h0 h1 h2
  · exact exists_431 h0 h1 h2
  · exact exists_432 h0 h1 h2
  · exact exists_433 h0 h1 h2
  · exact exists_434 h0 h1 h2
  · exact exists_435 h0 h1 h2
  · exact exists_436 h0 h1 h2
  · exact exists_437 h0 h1 h2
  · exact exists_438 h0 h1 h2
  · exact exists_439 h0 h1 h2
  · exact exists_440 h0 h1 h2
  · exact exists_441 h0 h1 h2
  · exact exists_442 h0 h1 h2
  · exact exists_443 h0 h1 h2
  · exact exists_444 h0 h1 h2
  · exact exists_445 h0 h1 h2
  · exact exists_446 h0 h1 h2
  · exact exists_447 h0 h1 h2
  · exact exists_448 h0 h1 h2
  · exact exists_449 h0 h1 h2
  · exact exists_450 h0 h1 h2

private theorem of_range (n : ℕ) (hlo : 301 ≤ n) (hN : n ≤ 450) (h0 : Even n) (h1 : ¬ (16 ∣ n)) (h2 : n ≠ 158) :
    ∃ w x y z : ℕ, P n w x y z := by
  rcases Nat.lt_or_ge n 326 with h326 | h326
  · exact block_301_325 n hlo (Nat.lt_succ_iff.mp h326) h0 h1 h2
  rcases Nat.lt_or_ge n 351 with h351 | h351
  · exact block_326_350 n h326 (Nat.lt_succ_iff.mp h351) h0 h1 h2
  rcases Nat.lt_or_ge n 376 with h376 | h376
  · exact block_351_375 n h351 (Nat.lt_succ_iff.mp h376) h0 h1 h2
  rcases Nat.lt_or_ge n 401 with h401 | h401
  · exact block_376_400 n h376 (Nat.lt_succ_iff.mp h401) h0 h1 h2
  rcases Nat.lt_or_ge n 426 with h426 | h426
  · exact block_401_425 n h401 (Nat.lt_succ_iff.mp h426) h0 h1 h2
  exact block_426_450 n h426 hN h0 h1 h2

def H1 : Prop := ∀ n : ℕ, 300 < n → n ≤ 450 → Even n → ¬ (16 ∣ n) → n ≠ 158 → ∃ w x y z : ℕ, P n w x y z

def H2 : Prop := ∀ n : ℕ, 450 < n → Even n → ¬ (16 ∣ n) → n ≠ 158 → ∃ w x y z : ℕ, P n w x y z

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1 h2
  have hl : 301 ≤ n := by omega
  exact of_range n hl hhi h0 h1 h2

theorem main : H1 → H2 → OMA.R_oeis_a346643_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1 a2
  by_cases hle : n ≤ 450
  · exact h1 n hlo hle a0 a1 a2
  · exact h2 n (by omega) a0 a1 a2

end OMA.R_oeis_a346643_R1_H2_R1_H2_R1_H2_R1
