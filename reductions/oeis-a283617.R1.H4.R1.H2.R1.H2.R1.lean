import OMAReductions.R_oeis_a283617_R1_H4_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a283617.R1.H4.R1.H2.R1 at n = 450 (cases in [301, 450]). -/

namespace OMA.R_oeis_a283617_R1_H4_R1_H2_R1_H2_R1

private theorem exists_301 (hc : 301%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=301) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=301) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=301 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_302 (hc : 302%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=302) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=302) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=302 ∧ x^3+19*y^3+19*z^3=s^3 :=
  ⟨(-16 : ℤ), 1, 6, 3, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_303 (hc : 303%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=303) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=303) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=303 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_304 (hc : 304%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=304) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=304) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=304 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_305 (hc : 305%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=305) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=305) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=305 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_306 (hc : 306%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=306) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=306) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=306 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_307 (hc : 307%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=307) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=307) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=307 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_308 (hc : 308%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=308) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=308) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=308 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_309 (hc : 309%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=309) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=309) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=309 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_310 (hc : 310%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=310) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=310) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=310 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_311 (hc : 311%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=311) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=311) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=311 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_312 (hc : 312%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=312) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=312) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=312 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_313 (hc : 313%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=313) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=313) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=313 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_314 (hc : 314%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=314) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=314) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=314 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_315 (hc : 315%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=315) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=315) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=315 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_316 (hc : 316%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=316) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=316) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=316 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_317 (hc : 317%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=317) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=317) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=317 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_318 (hc : 318%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=318) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=318) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=318 ∧ x^3+19*y^3+19*z^3=s^3 :=
  ⟨(-16 : ℤ), 1, 6, 5, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_319 (hc : 319%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=319) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=319) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=319 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_320 (hc : 320%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=320) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=320) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=320 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_321 (hc : 321%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=321) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=321) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=321 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_322 (hc : 322%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=322) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=322) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=322 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_323 (hc : 323%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=323) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=323) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=323 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_324 (hc : 324%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=324) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=324) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=324 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_325 (hc : 325%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=325) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=325) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=325 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_326 (hc : 326%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=326) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=326) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=326 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_327 (hc : 327%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=327) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=327) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=327 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_328 (hc : 328%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=328) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=328) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=328 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_329 (hc : 329%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=329) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=329) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=329 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_330 (hc : 330%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=330) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=330) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=330 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_331 (hc : 331%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=331) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=331) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=331 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_332 (hc : 332%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=332) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=332) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=332 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_333 (hc : 333%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=333) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=333) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=333 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_334 (hc : 334%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=334) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=334) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=334 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd ⟨3, 17, by norm_num, by norm_num⟩ h5
private theorem exists_335 (hc : 335%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=335) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=335) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=335 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_336 (hc : 336%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=336) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=336) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=336 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_337 (hc : 337%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=337) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=337) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=337 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_338 (hc : 338%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=338) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=338) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=338 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_339 (hc : 339%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=339) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=339) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=339 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_340 (hc : 340%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=340) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=340) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=340 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_341 (hc : 341%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=341) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=341) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=341 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_342 (hc : 342%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=342) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=342) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=342 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_343 (hc : 343%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=343) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=343) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=343 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_344 (hc : 344%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=344) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=344) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=344 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_345 (hc : 345%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=345) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=345) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=345 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_346 (hc : 346%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=346) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=346) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=346 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_347 (hc : 347%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=347) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=347) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=347 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_348 (hc : 348%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=348) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=348) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=348 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_349 (hc : 349%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=349) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=349) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=349 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_350 (hc : 350%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=350) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=350) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=350 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd ⟨5, 15, by norm_num, by norm_num⟩ h5
private theorem exists_351 (hc : 351%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=351) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=351) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=351 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_352 (hc : 352%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=352) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=352) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=352 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_353 (hc : 353%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=353) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=353) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=353 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_354 (hc : 354%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=354) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=354) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=354 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_355 (hc : 355%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=355) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=355) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=355 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_356 (hc : 356%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=356) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=356) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=356 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_357 (hc : 357%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=357) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=357) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=357 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_358 (hc : 358%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=358) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=358) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=358 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_359 (hc : 359%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=359) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=359) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=359 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_360 (hc : 360%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=360) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=360) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=360 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_361 (hc : 361%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=361) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=361) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=361 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_362 (hc : 362%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=362) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=362) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=362 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_363 (hc : 363%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=363) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=363) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=363 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_364 (hc : 364%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=364) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=364) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=364 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_365 (hc : 365%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=365) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=365) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=365 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_366 (hc : 366%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=366) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=366) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=366 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd ⟨1, 19, by norm_num, by norm_num⟩ h5
private theorem exists_367 (hc : 367%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=367) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=367) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=367 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_368 (hc : 368%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=368) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=368) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=368 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_369 (hc : 369%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=369) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=369) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=369 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_370 (hc : 370%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=370) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=370) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=370 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_371 (hc : 371%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=371) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=371) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=371 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_372 (hc : 372%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=372) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=372) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=372 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_373 (hc : 373%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=373) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=373) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=373 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_374 (hc : 374%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=374) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=374) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=374 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_375 (hc : 375%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=375) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=375) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=375 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_376 (hc : 376%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=376) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=376) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=376 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_377 (hc : 377%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=377) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=377) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=377 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_378 (hc : 378%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=378) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=378) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=378 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_379 (hc : 379%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=379) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=379) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=379 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_380 (hc : 380%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=380) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=380) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=380 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_381 (hc : 381%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=381) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=381) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=381 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_382 (hc : 382%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=382) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=382) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=382 ∧ x^3+19*y^3+19*z^3=s^3 :=
  ⟨(-3 : ℤ), (-16 : ℤ), 9, 6, (-40 : ℤ), by norm_num, by norm_num, by norm_num⟩
private theorem exists_383 (hc : 383%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=383) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=383) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=383 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_384 (hc : 384%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=384) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=384) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=384 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_385 (hc : 385%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=385) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=385) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=385 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_386 (hc : 386%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=386) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=386) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=386 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_387 (hc : 387%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=387) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=387) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=387 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_388 (hc : 388%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=388) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=388) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=388 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_389 (hc : 389%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=389) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=389) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=389 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_390 (hc : 390%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=390) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=390) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=390 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_391 (hc : 391%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=391) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=391) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=391 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_392 (hc : 392%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=392) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=392) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=392 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_393 (hc : 393%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=393) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=393) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=393 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_394 (hc : 394%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=394) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=394) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=394 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_395 (hc : 395%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=395) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=395) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=395 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_396 (hc : 396%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=396) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=396) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=396 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_397 (hc : 397%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=397) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=397) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=397 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_398 (hc : 398%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=398) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=398) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=398 ∧ x^3+19*y^3+19*z^3=s^3 :=
  ⟨(-15 : ℤ), (-11 : ℤ), (-6 : ℤ), 4, (-32 : ℤ), by norm_num, by norm_num, by norm_num⟩
private theorem exists_399 (hc : 399%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=399) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=399) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=399 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_400 (hc : 400%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=400) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=400) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=400 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_401 (hc : 401%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=401) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=401) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=401 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_402 (hc : 402%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=402) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=402) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=402 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_403 (hc : 403%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=403) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=403) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=403 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_404 (hc : 404%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=404) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=404) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=404 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_405 (hc : 405%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=405) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=405) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=405 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_406 (hc : 406%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=406) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=406) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=406 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_407 (hc : 407%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=407) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=407) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=407 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_408 (hc : 408%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=408) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=408) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=408 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_409 (hc : 409%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=409) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=409) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=409 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_410 (hc : 410%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=410) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=410) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=410 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_411 (hc : 411%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=411) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=411) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=411 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_412 (hc : 412%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=412) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=412) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=412 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_413 (hc : 413%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=413) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=413) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=413 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_414 (hc : 414%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=414) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=414) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=414 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd ⟨5, 17, by norm_num, by norm_num⟩ h5
private theorem exists_415 (hc : 415%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=415) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=415) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=415 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_416 (hc : 416%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=416) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=416) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=416 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_417 (hc : 417%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=417) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=417) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=417 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_418 (hc : 418%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=418) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=418) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=418 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_419 (hc : 419%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=419) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=419) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=419 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_420 (hc : 420%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=420) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=420) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=420 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_421 (hc : 421%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=421) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=421) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=421 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_422 (hc : 422%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=422) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=422) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=422 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_423 (hc : 423%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=423) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=423) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=423 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_424 (hc : 424%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=424) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=424) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=424 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_425 (hc : 425%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=425) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=425) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=425 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_426 (hc : 426%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=426) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=426) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=426 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_427 (hc : 427%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=427) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=427) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=427 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_428 (hc : 428%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=428) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=428) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=428 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_429 (hc : 429%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=429) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=429) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=429 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_430 (hc : 430%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=430) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=430) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=430 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd ⟨9, 5, by norm_num, by norm_num⟩ h5
private theorem exists_431 (hc : 431%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=431) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=431) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=431 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_432 (hc : 432%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=432) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=432) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=432 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_433 (hc : 433%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=433) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=433) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=433 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_434 (hc : 434%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=434) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=434) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=434 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_435 (hc : 435%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=435) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=435) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=435 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_436 (hc : 436%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=436) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=436) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=436 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_437 (hc : 437%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=437) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=437) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=437 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_438 (hc : 438%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=438) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=438) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=438 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_439 (hc : 439%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=439) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=439) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=439 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_440 (hc : 440%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=440) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=440) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=440 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_441 (hc : 441%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=441) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=441) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=441 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_442 (hc : 442%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=442) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=442) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=442 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_443 (hc : 443%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=443) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=443) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=443 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_444 (hc : 444%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=444) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=444) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=444 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_445 (hc : 445%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=445) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=445) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=445 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_446 (hc : 446%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=446) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=446) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=446 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd ⟨1, 21, by norm_num, by norm_num⟩ h5
private theorem exists_447 (hc : 447%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=447) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=447) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=447 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_448 (hc : 448%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=448) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=448) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=448 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_449 (hc : 449%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=449) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=449) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=449 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_450 (hc : 450%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=450) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=450) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=450 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)

private theorem block_301_325 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 325) (h0 : n%16=14) (h1 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=n) (h2 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=n) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=n ∧ x^3+19*y^3+19*z^3=s^3 := by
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
private theorem block_326_350 (n : ℕ) (hlo : 326 ≤ n) (hhi : n ≤ 350) (h0 : n%16=14) (h1 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=n) (h2 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=n) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=n ∧ x^3+19*y^3+19*z^3=s^3 := by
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
private theorem block_351_375 (n : ℕ) (hlo : 351 ≤ n) (hhi : n ≤ 375) (h0 : n%16=14) (h1 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=n) (h2 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=n) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=n ∧ x^3+19*y^3+19*z^3=s^3 := by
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
private theorem block_376_400 (n : ℕ) (hlo : 376 ≤ n) (hhi : n ≤ 400) (h0 : n%16=14) (h1 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=n) (h2 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=n) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=n ∧ x^3+19*y^3+19*z^3=s^3 := by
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
private theorem block_401_425 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 425) (h0 : n%16=14) (h1 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=n) (h2 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=n) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=n ∧ x^3+19*y^3+19*z^3=s^3 := by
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
private theorem block_426_450 (n : ℕ) (hlo : 426 ≤ n) (hhi : n ≤ 450) (h0 : n%16=14) (h1 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=n) (h2 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=n) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=n ∧ x^3+19*y^3+19*z^3=s^3 := by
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

private theorem of_range (n : ℕ) (hlo : 301 ≤ n) (hN : n ≤ 450) (h0 : n%16=14) (h1 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=n) (h2 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=n) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=n ∧ x^3+19*y^3+19*z^3=s^3 := by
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

def H1 : Prop := ∀ n : ℕ, 300 < n → n ≤ 450 → n%16=14 → (¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=n) → (¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=n) → ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=n ∧ x^3+19*y^3+19*z^3=s^3

def H2 : Prop := ∀ n : ℕ, 450 < n → n%16=14 → (¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=n) → (¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=n) → ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=n ∧ x^3+19*y^3+19*z^3=s^3

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1 h2
  have hl : 301 ≤ n := by omega
  exact of_range n hl hhi h0 h1 h2

theorem main : H1 → H2 → OMA.R_oeis_a283617_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1 a2
  by_cases hle : n ≤ 450
  · exact h1 n hlo hle a0 a1 a2
  · exact h2 n (by omega) a0 a1 a2

end OMA.R_oeis_a283617_R1_H4_R1_H2_R1_H2_R1
