import OMAReductions.R_oeis_a283170_R1_H1_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a283170.R1.H1.R1.H2.R1 at n = 450 (cases in [301, 450]). -/

namespace OMA.R_oeis_a283170_R1_H1_R1_H2_R1_H2_R1

private theorem exists_301 (hc : ¬ (16 ∣ 301)) : ∃ a t b s : ℤ, 5 * (301 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (7 : ℤ), (-2 : ℤ), (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_302 (hc : ¬ (16 ∣ 302)) : ∃ a t b s : ℤ, 5 * (302 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-5 : ℤ), (10 : ℤ), (-4 : ℤ), (-23 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_303 (hc : ¬ (16 ∣ 303)) : ∃ a t b s : ℤ, 5 * (303 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (7 : ℤ), (-1 : ℤ), (-13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_304 (hc : ¬ (16 ∣ 304)) : ∃ a t b s : ℤ, 5 * (304 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  absurd hc (by decide)
private theorem exists_305 (hc : ¬ (16 ∣ 305)) : ∃ a t b s : ℤ, 5 * (305 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (2 : ℤ), (-3 : ℤ), (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_306 (hc : ¬ (16 ∣ 306)) : ∃ a t b s : ℤ, 5 * (306 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (12 : ℤ), (-3 : ℤ), (3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_307 (hc : ¬ (16 ∣ 307)) : ∃ a t b s : ℤ, 5 * (307 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-5 : ℤ), (10 : ℤ), (-3 : ℤ), (-27 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_308 (hc : ¬ (16 ∣ 308)) : ∃ a t b s : ℤ, 5 * (308 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (12 : ℤ), (0 : ℤ), (-10 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_309 (hc : ¬ (16 ∣ 309)) : ∃ a t b s : ℤ, 5 * (309 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-5 : ℤ), (30 : ℤ), (-2 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_310 (hc : ¬ (16 ∣ 310)) : ∃ a t b s : ℤ, 5 * (310 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (2 : ℤ), (-3 : ℤ), (13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_311 (hc : ¬ (16 ∣ 311)) : ∃ a t b s : ℤ, 5 * (311 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-5 : ℤ), (25 : ℤ), (-4 : ℤ), (7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_312 (hc : ¬ (16 ∣ 312)) : ∃ a t b s : ℤ, 5 * (312 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (2 : ℤ), (-4 : ℤ), (2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_313 (hc : ¬ (16 ∣ 313)) : ∃ a t b s : ℤ, 5 * (313 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (2 : ℤ), (-4 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_314 (hc : ¬ (16 ∣ 314)) : ∃ a t b s : ℤ, 5 * (314 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (7 : ℤ), (-3 : ℤ), (-12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_315 (hc : ¬ (16 ∣ 315)) : ∃ a t b s : ℤ, 5 * (315 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-5 : ℤ), (10 : ℤ), (-5 : ℤ), (15 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_316 (hc : ¬ (16 ∣ 316)) : ∃ a t b s : ℤ, 5 * (316 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-1 : ℤ), (27 : ℤ), (-5 : ℤ), (15 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_317 (hc : ¬ (16 ∣ 317)) : ∃ a t b s : ℤ, 5 * (317 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (12 : ℤ), (-3 : ℤ), (8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_318 (hc : ¬ (16 ∣ 318)) : ∃ a t b s : ℤ, 5 * (318 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (17 : ℤ), (-1 : ℤ), (2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_319 (hc : ¬ (16 ∣ 319)) : ∃ a t b s : ℤ, 5 * (319 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (7 : ℤ), (-3 : ℤ), (13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_320 (hc : ¬ (16 ∣ 320)) : ∃ a t b s : ℤ, 5 * (320 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  absurd hc (by decide)
private theorem exists_321 (hc : ¬ (16 ∣ 321)) : ∃ a t b s : ℤ, 5 * (321 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (2 : ℤ), (-4 : ℤ), (7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_322 (hc : ¬ (16 ∣ 322)) : ∃ a t b s : ℤ, 5 * (322 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (7 : ℤ), (-4 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_323 (hc : ¬ (16 ∣ 323)) : ∃ a t b s : ℤ, 5 * (323 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-5 : ℤ), (30 : ℤ), (-3 : ℤ), (3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_324 (hc : ¬ (16 ∣ 324)) : ∃ a t b s : ℤ, 5 * (324 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (2 : ℤ), (-4 : ℤ), (-8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_325 (hc : ¬ (16 ∣ 325)) : ∃ a t b s : ℤ, 5 * (325 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (2 : ℤ), (-1 : ℤ), (-18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_326 (hc : ¬ (16 ∣ 326)) : ∃ a t b s : ℤ, 5 * (326 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-4 : ℤ), (37 : ℤ), (-1 : ℤ), (2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_327 (hc : ¬ (16 ∣ 327)) : ∃ a t b s : ℤ, 5 * (327 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-5 : ℤ), (5 : ℤ), (-4 : ℤ), (27 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_328 (hc : ¬ (16 ∣ 328)) : ∃ a t b s : ℤ, 5 * (328 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-4 : ℤ), (22 : ℤ), (0 : ℤ), (-30 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_329 (hc : ¬ (16 ∣ 329)) : ∃ a t b s : ℤ, 5 * (329 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-4 : ℤ), (2 : ℤ), (-2 : ℤ), (-37 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_330 (hc : ¬ (16 ∣ 330)) : ∃ a t b s : ℤ, 5 * (330 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (7 : ℤ), (-4 : ℤ), (7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_331 (hc : ¬ (16 ∣ 331)) : ∃ a t b s : ℤ, 5 * (331 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-5 : ℤ), (25 : ℤ), (-3 : ℤ), (18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_332 (hc : ¬ (16 ∣ 332)) : ∃ a t b s : ℤ, 5 * (332 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-5 : ℤ), (15 : ℤ), (-3 : ℤ), (-27 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_333 (hc : ¬ (16 ∣ 333)) : ∃ a t b s : ℤ, 5 * (333 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (7 : ℤ), (-4 : ℤ), (-8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_334 (hc : ¬ (16 ∣ 334)) : ∃ a t b s : ℤ, 5 * (334 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (2 : ℤ), (-3 : ℤ), (-17 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_335 (hc : ¬ (16 ∣ 335)) : ∃ a t b s : ℤ, 5 * (335 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (17 : ℤ), (-3 : ℤ), (3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_336 (hc : ¬ (16 ∣ 336)) : ∃ a t b s : ℤ, 5 * (336 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  absurd hc (by decide)
private theorem exists_337 (hc : ¬ (16 ∣ 337)) : ∃ a t b s : ℤ, 5 * (337 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (17 : ℤ), (0 : ℤ), (-10 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_338 (hc : ¬ (16 ∣ 338)) : ∃ a t b s : ℤ, 5 * (338 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (12 : ℤ), (-3 : ℤ), (13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_339 (hc : ¬ (16 ∣ 339)) : ∃ a t b s : ℤ, 5 * (339 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-5 : ℤ), (30 : ℤ), (-1 : ℤ), (-13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_340 (hc : ¬ (16 ∣ 340)) : ∃ a t b s : ℤ, 5 * (340 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (2 : ℤ), (-4 : ℤ), (12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_341 (hc : ¬ (16 ∣ 341)) : ∃ a t b s : ℤ, 5 * (341 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (12 : ℤ), (-4 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_342 (hc : ¬ (16 ∣ 342)) : ∃ a t b s : ℤ, 5 * (342 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-5 : ℤ), (10 : ℤ), (-4 : ℤ), (27 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343 (hc : ¬ (16 ∣ 343)) : ∃ a t b s : ℤ, 5 * (343 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (7 : ℤ), (-3 : ℤ), (-17 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_344 (hc : ¬ (16 ∣ 344)) : ∃ a t b s : ℤ, 5 * (344 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-2 : ℤ), (38 : ℤ), (-4 : ℤ), (2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_345 (hc : ¬ (16 ∣ 345)) : ∃ a t b s : ℤ, 5 * (345 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (2 : ℤ), (-4 : ℤ), (-13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_346 (hc : ¬ (16 ∣ 346)) : ∃ a t b s : ℤ, 5 * (346 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (17 : ℤ), (-3 : ℤ), (8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_347 (hc : ¬ (16 ∣ 347)) : ∃ a t b s : ℤ, 5 * (347 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-3 : ℤ), (33 : ℤ), (-3 : ℤ), (-22 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_348 (hc : ¬ (16 ∣ 348)) : ∃ a t b s : ℤ, 5 * (348 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-5 : ℤ), (5 : ℤ), (-1 : ℤ), (-33 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_349 (hc : ¬ (16 ∣ 349)) : ∃ a t b s : ℤ, 5 * (349 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (7 : ℤ), (-4 : ℤ), (12 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_350 (hc : ¬ (16 ∣ 350)) : ∃ a t b s : ℤ, 5 * (350 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (7 : ℤ), (-3 : ℤ), (18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_351 (hc : ¬ (16 ∣ 351)) : ∃ a t b s : ℤ, 5 * (351 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (17 : ℤ), (-1 : ℤ), (-13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_352 (hc : ¬ (16 ∣ 352)) : ∃ a t b s : ℤ, 5 * (352 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  absurd hc (by decide)
private theorem exists_353 (hc : ¬ (16 ∣ 353)) : ∃ a t b s : ℤ, 5 * (353 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (12 : ℤ), (-1 : ℤ), (-18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_354 (hc : ¬ (16 ∣ 354)) : ∃ a t b s : ℤ, 5 * (354 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (7 : ℤ), (-4 : ℤ), (-13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_355 (hc : ¬ (16 ∣ 355)) : ∃ a t b s : ℤ, 5 * (355 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-5 : ℤ), (30 : ℤ), (-3 : ℤ), (13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_356 (hc : ¬ (16 ∣ 356)) : ∃ a t b s : ℤ, 5 * (356 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (22 : ℤ), (0 : ℤ), (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_357 (hc : ¬ (16 ∣ 357)) : ∃ a t b s : ℤ, 5 * (357 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (22 : ℤ), (-1 : ℤ), (2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_358 (hc : ¬ (16 ∣ 358)) : ∃ a t b s : ℤ, 5 * (358 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (22 : ℤ), (-1 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_359 (hc : ¬ (16 ∣ 359)) : ∃ a t b s : ℤ, 5 * (359 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-5 : ℤ), (25 : ℤ), (-4 : ℤ), (17 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_360 (hc : ¬ (16 ∣ 360)) : ∃ a t b s : ℤ, 5 * (360 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (2 : ℤ), (-2 : ℤ), (-22 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_361 (hc : ¬ (16 ∣ 361)) : ∃ a t b s : ℤ, 5 * (361 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (22 : ℤ), (-2 : ℤ), (3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_362 (hc : ¬ (16 ∣ 362)) : ∃ a t b s : ℤ, 5 * (362 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (12 : ℤ), (-3 : ℤ), (-17 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_363 (hc : ¬ (16 ∣ 363)) : ∃ a t b s : ℤ, 5 * (363 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-5 : ℤ), (25 : ℤ), (-3 : ℤ), (-22 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_364 (hc : ¬ (16 ∣ 364)) : ∃ a t b s : ℤ, 5 * (364 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-3 : ℤ), (33 : ℤ), (-5 : ℤ), (5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_365 (hc : ¬ (16 ∣ 365)) : ∃ a t b s : ℤ, 5 * (365 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-4 : ℤ), (17 : ℤ), (-4 : ℤ), (32 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_366 (hc : ¬ (16 ∣ 366)) : ∃ a t b s : ℤ, 5 * (366 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (2 : ℤ), (-1 : ℤ), (-23 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_367 (hc : ¬ (16 ∣ 367)) : ∃ a t b s : ℤ, 5 * (367 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (17 : ℤ), (-3 : ℤ), (13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_368 (hc : ¬ (16 ∣ 368)) : ∃ a t b s : ℤ, 5 * (368 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  absurd hc (by decide)
private theorem exists_369 (hc : ¬ (16 ∣ 369)) : ∃ a t b s : ℤ, 5 * (369 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (2 : ℤ), (-4 : ℤ), (17 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_370 (hc : ¬ (16 ∣ 370)) : ∃ a t b s : ℤ, 5 * (370 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (17 : ℤ), (-4 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_371 (hc : ¬ (16 ∣ 371)) : ∃ a t b s : ℤ, 5 * (371 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-5 : ℤ), (35 : ℤ), (-1 : ℤ), (2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_372 (hc : ¬ (16 ∣ 372)) : ∃ a t b s : ℤ, 5 * (372 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (22 : ℤ), (-2 : ℤ), (8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_373 (hc : ¬ (16 ∣ 373)) : ∃ a t b s : ℤ, 5 * (373 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (12 : ℤ), (-4 : ℤ), (-13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_374 (hc : ¬ (16 ∣ 374)) : ∃ a t b s : ℤ, 5 * (374 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (22 : ℤ), (-3 : ℤ), (3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_375 (hc : ¬ (16 ∣ 375)) : ∃ a t b s : ℤ, 5 * (375 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (7 : ℤ), (-1 : ℤ), (-23 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_376 (hc : ¬ (16 ∣ 376)) : ∃ a t b s : ℤ, 5 * (376 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (2 : ℤ), (-4 : ℤ), (-18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_377 (hc : ¬ (16 ∣ 377)) : ∃ a t b s : ℤ, 5 * (377 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-4 : ℤ), (37 : ℤ), (-4 : ℤ), (2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_378 (hc : ¬ (16 ∣ 378)) : ∃ a t b s : ℤ, 5 * (378 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (7 : ℤ), (-4 : ℤ), (17 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_379 (hc : ¬ (16 ∣ 379)) : ∃ a t b s : ℤ, 5 * (379 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-5 : ℤ), (30 : ℤ), (-3 : ℤ), (-17 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_380 (hc : ¬ (16 ∣ 380)) : ∃ a t b s : ℤ, 5 * (380 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-5 : ℤ), (5 : ℤ), (-5 : ℤ), (25 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_381 (hc : ¬ (16 ∣ 381)) : ∃ a t b s : ℤ, 5 * (381 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (17 : ℤ), (-4 : ℤ), (-8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_382 (hc : ¬ (16 ∣ 382)) : ∃ a t b s : ℤ, 5 * (382 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (7 : ℤ), (-3 : ℤ), (-22 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_383 (hc : ¬ (16 ∣ 383)) : ∃ a t b s : ℤ, 5 * (383 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-5 : ℤ), (35 : ℤ), (-2 : ℤ), (-7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_384 (hc : ¬ (16 ∣ 384)) : ∃ a t b s : ℤ, 5 * (384 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  absurd hc (by decide)
private theorem exists_385 (hc : ¬ (16 ∣ 385)) : ∃ a t b s : ℤ, 5 * (385 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (2 : ℤ), (-5 : ℤ), (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_386 (hc : ¬ (16 ∣ 386)) : ∃ a t b s : ℤ, 5 * (386 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-5 : ℤ), (0 : ℤ), (-6 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_387 (hc : ¬ (16 ∣ 387)) : ∃ a t b s : ℤ, 5 * (387 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-5 : ℤ), (35 : ℤ), (-3 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_388 (hc : ¬ (16 ∣ 388)) : ∃ a t b s : ℤ, 5 * (388 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (12 : ℤ), (-2 : ℤ), (-22 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_389 (hc : ¬ (16 ∣ 389)) : ∃ a t b s : ℤ, 5 * (389 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-4 : ℤ), (37 : ℤ), (-4 : ℤ), (-8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_390 (hc : ¬ (16 ∣ 390)) : ∃ a t b s : ℤ, 5 * (390 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (2 : ℤ), (-5 : ℤ), (5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_391 (hc : ¬ (16 ∣ 391)) : ∃ a t b s : ℤ, 5 * (391 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (17 : ℤ), (-3 : ℤ), (-17 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_392 (hc : ¬ (16 ∣ 392)) : ∃ a t b s : ℤ, 5 * (392 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-4 : ℤ), (2 : ℤ), (-4 : ℤ), (-38 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_393 (hc : ¬ (16 ∣ 393)) : ∃ a t b s : ℤ, 5 * (393 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-4 : ℤ), (22 : ℤ), (0 : ℤ), (-35 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_394 (hc : ¬ (16 ∣ 394)) : ∃ a t b s : ℤ, 5 * (394 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (7 : ℤ), (-5 : ℤ), (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_395 (hc : ¬ (16 ∣ 395)) : ∃ a t b s : ℤ, 5 * (395 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-5 : ℤ), (10 : ℤ), (-5 : ℤ), (25 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_396 (hc : ¬ (16 ∣ 396)) : ∃ a t b s : ℤ, 5 * (396 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-5 : ℤ), (35 : ℤ), (-3 : ℤ), (-7 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_397 (hc : ¬ (16 ∣ 397)) : ∃ a t b s : ℤ, 5 * (397 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (12 : ℤ), (-4 : ℤ), (17 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_398 (hc : ¬ (16 ∣ 398)) : ∃ a t b s : ℤ, 5 * (398 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (17 : ℤ), (-3 : ℤ), (18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_399 (hc : ¬ (16 ∣ 399)) : ∃ a t b s : ℤ, 5 * (399 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (7 : ℤ), (-5 : ℤ), (5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_400 (hc : ¬ (16 ∣ 400)) : ∃ a t b s : ℤ, 5 * (400 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  absurd hc (by decide)
private theorem exists_401 (hc : ¬ (16 ∣ 401)) : ∃ a t b s : ℤ, 5 * (401 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (12 : ℤ), (-3 : ℤ), (-22 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_402 (hc : ¬ (16 ∣ 402)) : ∃ a t b s : ℤ, 5 * (402 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (17 : ℤ), (-4 : ℤ), (-13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_403 (hc : ¬ (16 ∣ 403)) : ∃ a t b s : ℤ, 5 * (403 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-3 : ℤ), (43 : ℤ), (-3 : ℤ), (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_404 (hc : ¬ (16 ∣ 404)) : ∃ a t b s : ℤ, 5 * (404 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (12 : ℤ), (-4 : ℤ), (-18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_405 (hc : ¬ (16 ∣ 405)) : ∃ a t b s : ℤ, 5 * (405 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (2 : ℤ), (-5 : ℤ), (10 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_406 (hc : ¬ (16 ∣ 406)) : ∃ a t b s : ℤ, 5 * (406 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (22 : ℤ), (-3 : ℤ), (13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_407 (hc : ¬ (16 ∣ 407)) : ∃ a t b s : ℤ, 5 * (407 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (27 : ℤ), (-1 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_408 (hc : ¬ (16 ∣ 408)) : ∃ a t b s : ℤ, 5 * (408 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (2 : ℤ), (-4 : ℤ), (22 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_409 (hc : ¬ (16 ∣ 409)) : ∃ a t b s : ℤ, 5 * (409 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (22 : ℤ), (-4 : ℤ), (-3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_410 (hc : ¬ (16 ∣ 410)) : ∃ a t b s : ℤ, 5 * (410 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (27 : ℤ), (-2 : ℤ), (3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_411 (hc : ¬ (16 ∣ 411)) : ∃ a t b s : ℤ, 5 * (411 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-5 : ℤ), (30 : ℤ), (-1 : ℤ), (-23 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_412 (hc : ¬ (16 ∣ 412)) : ∃ a t b s : ℤ, 5 * (412 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-5 : ℤ), (25 : ℤ), (-3 : ℤ), (-27 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_413 (hc : ¬ (16 ∣ 413)) : ∃ a t b s : ℤ, 5 * (413 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (12 : ℤ), (-5 : ℤ), (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_414 (hc : ¬ (16 ∣ 414)) : ∃ a t b s : ℤ, 5 * (414 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (7 : ℤ), (-5 : ℤ), (10 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_415 (hc : ¬ (16 ∣ 415)) : ∃ a t b s : ℤ, 5 * (415 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-5 : ℤ), (0 : ℤ), (-3 : ℤ), (-37 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_416 (hc : ¬ (16 ∣ 416)) : ∃ a t b s : ℤ, 5 * (416 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  absurd hc (by decide)
private theorem exists_417 (hc : ¬ (16 ∣ 417)) : ∃ a t b s : ℤ, 5 * (417 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (2 : ℤ), (-4 : ℤ), (-23 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_418 (hc : ¬ (16 ∣ 418)) : ∃ a t b s : ℤ, 5 * (418 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (12 : ℤ), (-5 : ℤ), (5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_419 (hc : ¬ (16 ∣ 419)) : ∃ a t b s : ℤ, 5 * (419 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-5 : ℤ), (5 : ℤ), (-1 : ℤ), (-38 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_420 (hc : ¬ (16 ∣ 420)) : ∃ a t b s : ℤ, 5 * (420 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (22 : ℤ), (-4 : ℤ), (-8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_421 (hc : ¬ (16 ∣ 421)) : ∃ a t b s : ℤ, 5 * (421 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (27 : ℤ), (-2 : ℤ), (8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_422 (hc : ¬ (16 ∣ 422)) : ∃ a t b s : ℤ, 5 * (422 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (2 : ℤ), (-3 : ℤ), (-27 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_423 (hc : ¬ (16 ∣ 423)) : ∃ a t b s : ℤ, 5 * (423 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (27 : ℤ), (-3 : ℤ), (3 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_424 (hc : ¬ (16 ∣ 424)) : ∃ a t b s : ℤ, 5 * (424 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-4 : ℤ), (42 : ℤ), (0 : ℤ), (-10 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_425 (hc : ¬ (16 ∣ 425)) : ∃ a t b s : ℤ, 5 * (425 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (27 : ℤ), (0 : ℤ), (-10 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_426 (hc : ¬ (16 ∣ 426)) : ∃ a t b s : ℤ, 5 * (426 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (7 : ℤ), (-4 : ℤ), (-23 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_427 (hc : ¬ (16 ∣ 427)) : ∃ a t b s : ℤ, 5 * (427 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-3 : ℤ), (23 : ℤ), (-5 : ℤ), (30 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_428 (hc : ¬ (16 ∣ 428)) : ∃ a t b s : ℤ, 5 * (428 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-1 : ℤ), (17 : ℤ), (-5 : ℤ), (35 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_429 (hc : ¬ (16 ∣ 429)) : ∃ a t b s : ℤ, 5 * (429 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-4 : ℤ), (17 : ℤ), (0 : ℤ), (-40 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_430 (hc : ¬ (16 ∣ 430)) : ∃ a t b s : ℤ, 5 * (430 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (2 : ℤ), (-5 : ℤ), (15 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_431 (hc : ¬ (16 ∣ 431)) : ∃ a t b s : ℤ, 5 * (431 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (7 : ℤ), (-3 : ℤ), (-27 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_432 (hc : ¬ (16 ∣ 432)) : ∃ a t b s : ℤ, 5 * (432 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  absurd hc (by decide)
private theorem exists_433 (hc : ¬ (16 ∣ 433)) : ∃ a t b s : ℤ, 5 * (433 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (12 : ℤ), (-5 : ℤ), (10 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_434 (hc : ¬ (16 ∣ 434)) : ∃ a t b s : ℤ, 5 * (434 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (27 : ℤ), (-3 : ℤ), (8 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_435 (hc : ¬ (16 ∣ 435)) : ∃ a t b s : ℤ, 5 * (435 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-5 : ℤ), (5 : ℤ), (-5 : ℤ), (30 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_436 (hc : ¬ (16 ∣ 436)) : ∃ a t b s : ℤ, 5 * (436 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (12 : ℤ), (-4 : ℤ), (22 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_437 (hc : ¬ (16 ∣ 437)) : ∃ a t b s : ℤ, 5 * (437 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (22 : ℤ), (-3 : ℤ), (18 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_438 (hc : ¬ (16 ∣ 438)) : ∃ a t b s : ℤ, 5 * (438 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-5 : ℤ), (10 : ℤ), (-6 : ℤ), (-13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_439 (hc : ¬ (16 ∣ 439)) : ∃ a t b s : ℤ, 5 * (439 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (7 : ℤ), (-5 : ℤ), (15 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_440 (hc : ¬ (16 ∣ 440)) : ∃ a t b s : ℤ, 5 * (440 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (2 : ℤ), (0 : ℤ), (-30 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_441 (hc : ¬ (16 ∣ 441)) : ∃ a t b s : ℤ, 5 * (441 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (22 : ℤ), (-4 : ℤ), (-13 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_442 (hc : ¬ (16 ∣ 442)) : ∃ a t b s : ℤ, 5 * (442 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (17 : ℤ), (-5 : ℤ), (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_443 (hc : ¬ (16 ∣ 443)) : ∃ a t b s : ℤ, 5 * (443 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-1 : ℤ), (47 : ℤ), (-1 : ℤ), (2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_444 (hc : ¬ (16 ∣ 444)) : ∃ a t b s : ℤ, 5 * (444 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-5 : ℤ), (35 : ℤ), (-3 : ℤ), (-17 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_445 (hc : ¬ (16 ∣ 445)) : ∃ a t b s : ℤ, 5 * (445 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (12 : ℤ), (-4 : ℤ), (-23 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_446 (hc : ¬ (16 ∣ 446)) : ∃ a t b s : ℤ, 5 * (446 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-5 : ℤ), (40 : ℤ), (-1 : ℤ), (2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_447 (hc : ¬ (16 ∣ 447)) : ∃ a t b s : ℤ, 5 * (447 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (17 : ℤ), (-5 : ℤ), (5 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_448 (hc : ¬ (16 ∣ 448)) : ∃ a t b s : ℤ, 5 * (448 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  absurd hc (by decide)
private theorem exists_449 (hc : ¬ (16 ∣ 449)) : ∃ a t b s : ℤ, 5 * (449 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (7 : ℤ), (0 : ℤ), (-30 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_450 (hc : ¬ (16 ∣ 450)) : ∃ a t b s : ℤ, 5 * (450 : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 :=
  ⟨(-6 : ℤ), (12 : ℤ), (-3 : ℤ), (-27 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_301_325 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 325) (h0 : ¬ (16 ∣ n)) :
    ∃ a t b s : ℤ, 5 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 := by
  interval_cases n
  · exact exists_301 h0
  · exact exists_302 h0
  · exact exists_303 h0
  · exact exists_304 h0
  · exact exists_305 h0
  · exact exists_306 h0
  · exact exists_307 h0
  · exact exists_308 h0
  · exact exists_309 h0
  · exact exists_310 h0
  · exact exists_311 h0
  · exact exists_312 h0
  · exact exists_313 h0
  · exact exists_314 h0
  · exact exists_315 h0
  · exact exists_316 h0
  · exact exists_317 h0
  · exact exists_318 h0
  · exact exists_319 h0
  · exact exists_320 h0
  · exact exists_321 h0
  · exact exists_322 h0
  · exact exists_323 h0
  · exact exists_324 h0
  · exact exists_325 h0
private theorem block_326_350 (n : ℕ) (hlo : 326 ≤ n) (hhi : n ≤ 350) (h0 : ¬ (16 ∣ n)) :
    ∃ a t b s : ℤ, 5 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 := by
  interval_cases n
  · exact exists_326 h0
  · exact exists_327 h0
  · exact exists_328 h0
  · exact exists_329 h0
  · exact exists_330 h0
  · exact exists_331 h0
  · exact exists_332 h0
  · exact exists_333 h0
  · exact exists_334 h0
  · exact exists_335 h0
  · exact exists_336 h0
  · exact exists_337 h0
  · exact exists_338 h0
  · exact exists_339 h0
  · exact exists_340 h0
  · exact exists_341 h0
  · exact exists_342 h0
  · exact exists_343 h0
  · exact exists_344 h0
  · exact exists_345 h0
  · exact exists_346 h0
  · exact exists_347 h0
  · exact exists_348 h0
  · exact exists_349 h0
  · exact exists_350 h0
private theorem block_351_375 (n : ℕ) (hlo : 351 ≤ n) (hhi : n ≤ 375) (h0 : ¬ (16 ∣ n)) :
    ∃ a t b s : ℤ, 5 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 := by
  interval_cases n
  · exact exists_351 h0
  · exact exists_352 h0
  · exact exists_353 h0
  · exact exists_354 h0
  · exact exists_355 h0
  · exact exists_356 h0
  · exact exists_357 h0
  · exact exists_358 h0
  · exact exists_359 h0
  · exact exists_360 h0
  · exact exists_361 h0
  · exact exists_362 h0
  · exact exists_363 h0
  · exact exists_364 h0
  · exact exists_365 h0
  · exact exists_366 h0
  · exact exists_367 h0
  · exact exists_368 h0
  · exact exists_369 h0
  · exact exists_370 h0
  · exact exists_371 h0
  · exact exists_372 h0
  · exact exists_373 h0
  · exact exists_374 h0
  · exact exists_375 h0
private theorem block_376_400 (n : ℕ) (hlo : 376 ≤ n) (hhi : n ≤ 400) (h0 : ¬ (16 ∣ n)) :
    ∃ a t b s : ℤ, 5 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 := by
  interval_cases n
  · exact exists_376 h0
  · exact exists_377 h0
  · exact exists_378 h0
  · exact exists_379 h0
  · exact exists_380 h0
  · exact exists_381 h0
  · exact exists_382 h0
  · exact exists_383 h0
  · exact exists_384 h0
  · exact exists_385 h0
  · exact exists_386 h0
  · exact exists_387 h0
  · exact exists_388 h0
  · exact exists_389 h0
  · exact exists_390 h0
  · exact exists_391 h0
  · exact exists_392 h0
  · exact exists_393 h0
  · exact exists_394 h0
  · exact exists_395 h0
  · exact exists_396 h0
  · exact exists_397 h0
  · exact exists_398 h0
  · exact exists_399 h0
  · exact exists_400 h0
private theorem block_401_425 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 425) (h0 : ¬ (16 ∣ n)) :
    ∃ a t b s : ℤ, 5 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 := by
  interval_cases n
  · exact exists_401 h0
  · exact exists_402 h0
  · exact exists_403 h0
  · exact exists_404 h0
  · exact exists_405 h0
  · exact exists_406 h0
  · exact exists_407 h0
  · exact exists_408 h0
  · exact exists_409 h0
  · exact exists_410 h0
  · exact exists_411 h0
  · exact exists_412 h0
  · exact exists_413 h0
  · exact exists_414 h0
  · exact exists_415 h0
  · exact exists_416 h0
  · exact exists_417 h0
  · exact exists_418 h0
  · exact exists_419 h0
  · exact exists_420 h0
  · exact exists_421 h0
  · exact exists_422 h0
  · exact exists_423 h0
  · exact exists_424 h0
  · exact exists_425 h0
private theorem block_426_450 (n : ℕ) (hlo : 426 ≤ n) (hhi : n ≤ 450) (h0 : ¬ (16 ∣ n)) :
    ∃ a t b s : ℤ, 5 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 := by
  interval_cases n
  · exact exists_426 h0
  · exact exists_427 h0
  · exact exists_428 h0
  · exact exists_429 h0
  · exact exists_430 h0
  · exact exists_431 h0
  · exact exists_432 h0
  · exact exists_433 h0
  · exact exists_434 h0
  · exact exists_435 h0
  · exact exists_436 h0
  · exact exists_437 h0
  · exact exists_438 h0
  · exact exists_439 h0
  · exact exists_440 h0
  · exact exists_441 h0
  · exact exists_442 h0
  · exact exists_443 h0
  · exact exists_444 h0
  · exact exists_445 h0
  · exact exists_446 h0
  · exact exists_447 h0
  · exact exists_448 h0
  · exact exists_449 h0
  · exact exists_450 h0

private theorem of_range (n : ℕ) (hlo : 301 ≤ n) (hN : n ≤ 450) (h0 : ¬ (16 ∣ n)) :
    ∃ a t b s : ℤ, 5 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2 := by
  rcases Nat.lt_or_ge n 326 with h326 | h326
  · exact block_301_325 n hlo (Nat.lt_succ_iff.mp h326) h0
  rcases Nat.lt_or_ge n 351 with h351 | h351
  · exact block_326_350 n h326 (Nat.lt_succ_iff.mp h351) h0
  rcases Nat.lt_or_ge n 376 with h376 | h376
  · exact block_351_375 n h351 (Nat.lt_succ_iff.mp h376) h0
  rcases Nat.lt_or_ge n 401 with h401 | h401
  · exact block_376_400 n h376 (Nat.lt_succ_iff.mp h401) h0
  rcases Nat.lt_or_ge n 426 with h426 | h426
  · exact block_401_425 n h401 (Nat.lt_succ_iff.mp h426) h0
  exact block_426_450 n h426 hN h0

def H1 : Prop := ∀ n : ℕ, 300 < n → n ≤ 450 → ¬ (16 ∣ n) → ∃ a t b s : ℤ, 5 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2

def H2 : Prop := ∀ n : ℕ, 450 < n → ¬ (16 ∣ n) → ∃ a t b s : ℤ, 5 * (n : ℤ) = a^4 + t^2 + b^4 + s^2 ∧ 5 ∣ 2*a^2-t ∧ 5 ∣ 2*b^2-s ∧ 0 ≤ a^2+2*t ∧ s ≤ 2*b^2

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 301 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a283170_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 450
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a283170_R1_H1_R1_H2_R1_H2_R1
