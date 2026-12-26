import OMAReductions.R_oeis_a275471_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a275471.R1.H1.R1.H2.R1.H2.R1.H2.R1 at b = 450 (cases in [301, 450]). -/

namespace OMA.R_oeis_a275471_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_301 (hs : ¬ (∃ u v : ℕ, 301 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 301 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 301 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨7, 33, 47, by decide⟩ hb
private theorem exists_302 (hs : ¬ (∃ u v : ℕ, 302 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 302 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 302 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨19, 29, 17, by decide⟩ hb
private theorem exists_303 (hs : ¬ (∃ u v : ℕ, 303 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 303 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 303 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨5, 34, 33, by decide⟩ hb
private theorem exists_304 (hs : ¬ (∃ u v : ℕ, 304 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 304 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 304 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨11, 33, 17, by decide⟩ hb
private theorem exists_305 (hs : ¬ (∃ u v : ℕ, 305 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 305 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 305 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 17, by decide⟩ hs
private theorem exists_306 (hs : ¬ (∃ u v : ℕ, 306 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 306 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 306 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨9, 15, by decide⟩ hs
private theorem exists_307 (hs : ¬ (∃ u v : ℕ, 307 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 307 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 307 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨18, 30, 15, by decide⟩ hb
private theorem exists_308 (hs : ¬ (∃ u v : ℕ, 308 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 308 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 308 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 35, 17, by decide⟩ hb
private theorem exists_309 (hs : ¬ (∃ u v : ℕ, 309 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 309 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 309 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨7, 34, 33, by decide⟩ hb
private theorem exists_310 (hs : ¬ (∃ u v : ℕ, 310 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 310 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 310 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨3, 35, 17, by decide⟩ hb
private theorem exists_311 (hs : ¬ (∃ u v : ℕ, 311 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 311 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 311 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨16, 31, 31, by decide⟩ hb
private theorem exists_312 (hs : ¬ (∃ u v : ℕ, 312 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 312 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 312 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨16, 31, 33, by decide⟩ hb
private theorem exists_313 (hs : ¬ (∃ u v : ℕ, 313 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 313 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 313 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨12, 13, by decide⟩ hs
private theorem exists_314 (hs : ¬ (∃ u v : ℕ, 314 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 314 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 314 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨5, 17, by decide⟩ hs
private theorem exists_315 (hs : ¬ (∃ u v : ℕ, 315 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 315 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 315 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨10, 34, 15, by decide⟩ hb
private theorem exists_316 (hs : ¬ (∃ u v : ℕ, 316 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 316 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 316 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨13, 33, 17, by decide⟩ hb
private theorem exists_317 (hs : ¬ (∃ u v : ℕ, 317 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 317 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 317 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨11, 14, by decide⟩ hs
private theorem exists_318 (hs : ¬ (∃ u v : ℕ, 318 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 318 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 318 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨22, 28, 15, by decide⟩ hb
private theorem exists_319 (hs : ¬ (∃ u v : ℕ, 319 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 319 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 319 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨15, 32, 31, by decide⟩ hb
private theorem exists_320 (hs : ¬ (∃ u v : ℕ, 320 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 320 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 320 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨8, 16, by decide⟩ hs
private theorem exists_321 (hs : ¬ (∃ u v : ℕ, 321 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 321 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 321 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨16, 32, 15, by decide⟩ hb
private theorem exists_322 (hs : ¬ (∃ u v : ℕ, 322 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 322 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 322 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨21, 29, 17, by decide⟩ hb
private theorem exists_323 (hs : ¬ (∃ u v : ℕ, 323 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 323 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 323 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 35, 33, by decide⟩ hb
private theorem exists_324 (hs : ¬ (∃ u v : ℕ, 324 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 324 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 324 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨0, 18, by decide⟩ hs
private theorem exists_325 (hs : ¬ (∃ u v : ℕ, 325 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 325 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 325 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 18, by decide⟩ hs
private theorem exists_326 (hs : ¬ (∃ u v : ℕ, 326 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 326 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 326 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 36, 15, by decide⟩ hb
private theorem exists_327 (hs : ¬ (∃ u v : ℕ, 327 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 327 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 327 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨11, 34, 33, by decide⟩ hb
private theorem exists_328 (hs : ¬ (∃ u v : ℕ, 328 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 328 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 328 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 18, by decide⟩ hs
private theorem exists_329 (hs : ¬ (∃ u v : ℕ, 329 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 329 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 329 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 36, 15, by decide⟩ hb
private theorem exists_330 (hs : ¬ (∃ u v : ℕ, 330 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 330 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 330 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨15, 33, 17, by decide⟩ hb
private theorem exists_331 (hs : ¬ (∃ u v : ℕ, 331 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 331 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 331 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 36, 31, by decide⟩ hb
private theorem exists_332 (hs : ¬ (∃ u v : ℕ, 332 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 332 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 332 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨19, 31, 17, by decide⟩ hb
private theorem exists_333 (hs : ¬ (∃ u v : ℕ, 333 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 333 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 333 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨3, 18, by decide⟩ hs
private theorem exists_334 (hs : ¬ (∃ u v : ℕ, 334 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 334 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 334 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 36, 15, by decide⟩ hb
private theorem exists_335 (hs : ¬ (∃ u v : ℕ, 335 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 335 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 335 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨17, 32, 31, by decide⟩ hb
private theorem exists_336 (hs : ¬ (∃ u v : ℕ, 336 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 336 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 336 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨17, 32, 33, by decide⟩ hb
private theorem exists_337 (hs : ¬ (∃ u v : ℕ, 337 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 337 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 337 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨9, 16, by decide⟩ hs
private theorem exists_338 (hs : ¬ (∃ u v : ℕ, 338 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 338 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 338 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨7, 17, by decide⟩ hs
private theorem exists_339 (hs : ¬ (∃ u v : ℕ, 339 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 339 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 339 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨14, 34, 15, by decide⟩ hb
private theorem exists_340 (hs : ¬ (∃ u v : ℕ, 340 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 340 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 340 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 18, by decide⟩ hs
private theorem exists_341 (hs : ¬ (∃ u v : ℕ, 341 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 341 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 341 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨8, 36, 15, by decide⟩ hb
private theorem exists_342 (hs : ¬ (∃ u v : ℕ, 342 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 342 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 342 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨21, 30, 31, by decide⟩ hb
private theorem exists_343 (hs : ¬ (∃ u v : ℕ, 343 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 343 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 343 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨7, 36, 31, by decide⟩ hb
private theorem exists_344 (hs : ¬ (∃ u v : ℕ, 344 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 344 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 344 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 37, 17, by decide⟩ hb
private theorem exists_345 (hs : ¬ (∃ u v : ℕ, 345 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 345 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 345 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨15, 33, 47, by decide⟩ hb
private theorem exists_346 (hs : ¬ (∃ u v : ℕ, 346 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 346 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 346 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨11, 15, by decide⟩ hs
private theorem exists_347 (hs : ¬ (∃ u v : ℕ, 347 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 347 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 347 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨22, 30, 15, by decide⟩ hb
private theorem exists_348 (hs : ¬ (∃ u v : ℕ, 348 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 348 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 348 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨20, 31, 33, by decide⟩ hb
private theorem exists_349 (hs : ¬ (∃ u v : ℕ, 349 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 349 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 349 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨5, 18, by decide⟩ hs
private theorem exists_350 (hs : ¬ (∃ u v : ℕ, 350 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 350 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 350 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨10, 36, 15, by decide⟩ hb
private theorem exists_351 (hs : ¬ (∃ u v : ℕ, 351 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 351 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 351 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨9, 36, 31, by decide⟩ hb
private theorem exists_352 (hs : ¬ (∃ u v : ℕ, 352 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 352 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 352 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨21, 31, 17, by decide⟩ hb
private theorem exists_353 (hs : ¬ (∃ u v : ℕ, 353 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 353 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 353 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨8, 17, by decide⟩ hs
private theorem exists_354 (hs : ¬ (∃ u v : ℕ, 354 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 354 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 354 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨16, 34, 15, by decide⟩ hb
private theorem exists_355 (hs : ¬ (∃ u v : ℕ, 355 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 355 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 355 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨25, 27, 47, by decide⟩ hb
private theorem exists_356 (hs : ¬ (∃ u v : ℕ, 356 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 356 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 356 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨10, 16, by decide⟩ hs
private theorem exists_357 (hs : ¬ (∃ u v : ℕ, 357 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 357 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 357 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨20, 32, 15, by decide⟩ hb
private theorem exists_358 (hs : ¬ (∃ u v : ℕ, 358 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 358 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 358 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 37, 31, by decide⟩ hb
private theorem exists_359 (hs : ¬ (∃ u v : ℕ, 359 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 359 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 359 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨25, 28, 31, by decide⟩ hb
private theorem exists_360 (hs : ¬ (∃ u v : ℕ, 360 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 360 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 360 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 18, by decide⟩ hs
private theorem exists_361 (hs : ¬ (∃ u v : ℕ, 361 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 361 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 361 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨0, 19, by decide⟩ hs
private theorem exists_362 (hs : ¬ (∃ u v : ℕ, 362 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 362 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 362 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 19, by decide⟩ hs
private theorem exists_363 (hs : ¬ (∃ u v : ℕ, 363 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 363 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 363 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 38, 15, by decide⟩ hb
private theorem exists_364 (hs : ¬ (∃ u v : ℕ, 364 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 364 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 364 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨9, 37, 17, by decide⟩ hb
private theorem exists_365 (hs : ¬ (∃ u v : ℕ, 365 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 365 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 365 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 19, by decide⟩ hs
private theorem exists_366 (hs : ¬ (∃ u v : ℕ, 366 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 366 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 366 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 38, 15, by decide⟩ hb
private theorem exists_367 (hs : ¬ (∃ u v : ℕ, 367 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 367 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 367 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨21, 31, 47, by decide⟩ hb
private theorem exists_368 (hs : ¬ (∃ u v : ℕ, 368 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 368 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 368 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨25, 29, 17, by decide⟩ hb
private theorem exists_369 (hs : ¬ (∃ u v : ℕ, 369 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 369 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 369 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨12, 15, by decide⟩ hs
private theorem exists_370 (hs : ¬ (∃ u v : ℕ, 370 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 370 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 370 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨3, 19, by decide⟩ hs
private theorem exists_371 (hs : ¬ (∃ u v : ℕ, 371 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 371 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 371 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 38, 15, by decide⟩ hb
private theorem exists_372 (hs : ¬ (∃ u v : ℕ, 372 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 372 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 372 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨0, 36, 79, by decide⟩ hb
private theorem exists_373 (hs : ¬ (∃ u v : ℕ, 373 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 373 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 373 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨7, 18, by decide⟩ hs
private theorem exists_374 (hs : ¬ (∃ u v : ℕ, 374 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 374 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 374 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨14, 36, 15, by decide⟩ hb
private theorem exists_375 (hs : ¬ (∃ u v : ℕ, 375 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 375 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 375 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨5, 38, 33, by decide⟩ hb
private theorem exists_376 (hs : ¬ (∃ u v : ℕ, 376 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 376 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 376 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 36, 79, by decide⟩ hb
private theorem exists_377 (hs : ¬ (∃ u v : ℕ, 377 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 377 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 377 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 19, by decide⟩ hs
private theorem exists_378 (hs : ¬ (∃ u v : ℕ, 378 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 378 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 378 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨8, 38, 15, by decide⟩ hb
private theorem exists_379 (hs : ¬ (∃ u v : ℕ, 379 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 379 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 379 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨20, 33, 31, by decide⟩ hb
private theorem exists_380 (hs : ¬ (∃ u v : ℕ, 380 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 380 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 380 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨17, 35, 17, by decide⟩ hb
private theorem exists_381 (hs : ¬ (∃ u v : ℕ, 381 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 381 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 381 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨7, 38, 33, by decide⟩ hb
private theorem exists_382 (hs : ¬ (∃ u v : ℕ, 382 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 382 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 382 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 39, 17, by decide⟩ hb
private theorem exists_383 (hs : ¬ (∃ u v : ℕ, 383 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 383 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 383 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨25, 29, 47, by decide⟩ hb
private theorem exists_384 (hs : ¬ (∃ u v : ℕ, 384 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 384 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 384 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨3, 39, 17, by decide⟩ hb
private theorem exists_385 (hs : ¬ (∃ u v : ℕ, 385 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 385 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 385 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨12, 37, 31, by decide⟩ hb
private theorem exists_386 (hs : ¬ (∃ u v : ℕ, 386 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 386 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 386 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨5, 19, by decide⟩ hs
private theorem exists_387 (hs : ¬ (∃ u v : ℕ, 387 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 387 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 387 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨10, 38, 15, by decide⟩ hb
private theorem exists_388 (hs : ¬ (∃ u v : ℕ, 388 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 388 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 388 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨8, 18, by decide⟩ hs
private theorem exists_389 (hs : ¬ (∃ u v : ℕ, 389 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 389 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 389 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨10, 17, by decide⟩ hs
private theorem exists_390 (hs : ¬ (∃ u v : ℕ, 390 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 390 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 390 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨20, 34, 15, by decide⟩ hb
private theorem exists_391 (hs : ¬ (∃ u v : ℕ, 391 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 391 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 391 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 39, 31, by decide⟩ hb
private theorem exists_392 (hs : ¬ (∃ u v : ℕ, 392 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 392 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 392 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨14, 14, by decide⟩ hs
private theorem exists_393 (hs : ¬ (∃ u v : ℕ, 393 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 393 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 393 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨28, 28, 15, by decide⟩ hb
private theorem exists_394 (hs : ¬ (∃ u v : ℕ, 394 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 394 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 394 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨13, 15, by decide⟩ hs
private theorem exists_395 (hs : ¬ (∃ u v : ℕ, 395 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 395 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 395 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨26, 30, 15, by decide⟩ hb
private theorem exists_396 (hs : ¬ (∃ u v : ℕ, 396 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 396 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 396 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 39, 31, by decide⟩ hb
private theorem exists_397 (hs : ¬ (∃ u v : ℕ, 397 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 397 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 397 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 19, by decide⟩ hs
private theorem exists_398 (hs : ¬ (∃ u v : ℕ, 398 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 398 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 398 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨12, 38, 15, by decide⟩ hb
private theorem exists_399 (hs : ¬ (∃ u v : ℕ, 399 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 399 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 399 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨11, 38, 33, by decide⟩ hb
private theorem exists_400 (hs : ¬ (∃ u v : ℕ, 400 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 400 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 400 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨0, 20, by decide⟩ hs
private theorem exists_401 (hs : ¬ (∃ u v : ℕ, 401 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 401 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 401 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 20, by decide⟩ hs
private theorem exists_402 (hs : ¬ (∃ u v : ℕ, 402 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 402 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 402 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 40, 15, by decide⟩ hb
private theorem exists_403 (hs : ¬ (∃ u v : ℕ, 403 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 403 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 403 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨8, 39, 31, by decide⟩ hb
private theorem exists_404 (hs : ¬ (∃ u v : ℕ, 404 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 404 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 404 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 20, by decide⟩ hs
private theorem exists_405 (hs : ¬ (∃ u v : ℕ, 405 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 405 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 405 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨9, 18, by decide⟩ hs
private theorem exists_406 (hs : ¬ (∃ u v : ℕ, 406 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 406 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 406 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨18, 36, 15, by decide⟩ hb
private theorem exists_407 (hs : ¬ (∃ u v : ℕ, 407 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 407 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 407 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 40, 31, by decide⟩ hb
private theorem exists_408 (hs : ¬ (∃ u v : ℕ, 408 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 408 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 408 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 40, 33, by decide⟩ hb
private theorem exists_409 (hs : ¬ (∃ u v : ℕ, 409 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 409 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 409 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨3, 20, by decide⟩ hs
private theorem exists_410 (hs : ¬ (∃ u v : ℕ, 410 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 410 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 410 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨7, 19, by decide⟩ hs
private theorem exists_411 (hs : ¬ (∃ u v : ℕ, 411 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 411 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 411 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨14, 38, 15, by decide⟩ hb
private theorem exists_412 (hs : ¬ (∃ u v : ℕ, 412 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 412 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 412 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨11, 39, 17, by decide⟩ hb
private theorem exists_413 (hs : ¬ (∃ u v : ℕ, 413 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 413 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 413 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨5, 40, 31, by decide⟩ hb
private theorem exists_414 (hs : ¬ (∃ u v : ℕ, 414 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 414 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 414 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨27, 30, 31, by decide⟩ hb
private theorem exists_415 (hs : ¬ (∃ u v : ℕ, 415 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 415 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 415 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨27, 30, 33, by decide⟩ hb
private theorem exists_416 (hs : ¬ (∃ u v : ℕ, 416 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 416 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 416 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 20, by decide⟩ hs
private theorem exists_417 (hs : ¬ (∃ u v : ℕ, 417 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 417 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 417 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨8, 40, 15, by decide⟩ hb
private theorem exists_418 (hs : ¬ (∃ u v : ℕ, 418 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 418 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 418 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨21, 35, 17, by decide⟩ hb
private theorem exists_419 (hs : ¬ (∃ u v : ℕ, 419 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 419 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 419 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨7, 40, 31, by decide⟩ hb
private theorem exists_420 (hs : ¬ (∃ u v : ℕ, 420 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 420 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 420 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨7, 40, 33, by decide⟩ hb
private theorem exists_421 (hs : ¬ (∃ u v : ℕ, 421 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 421 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 421 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨14, 15, by decide⟩ hs
private theorem exists_422 (hs : ¬ (∃ u v : ℕ, 422 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 422 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 422 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨28, 30, 15, by decide⟩ hb
private theorem exists_423 (hs : ¬ (∃ u v : ℕ, 423 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 423 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 423 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨12, 39, 31, by decide⟩ hb
private theorem exists_424 (hs : ¬ (∃ u v : ℕ, 424 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 424 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 424 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨10, 18, by decide⟩ hs
private theorem exists_425 (hs : ¬ (∃ u v : ℕ, 425 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 425 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 425 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨5, 20, by decide⟩ hs
private theorem exists_426 (hs : ¬ (∃ u v : ℕ, 426 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 426 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 426 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨10, 40, 15, by decide⟩ hb
private theorem exists_427 (hs : ¬ (∃ u v : ℕ, 427 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 427 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 427 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨0, 41, 31, by decide⟩ hb
private theorem exists_428 (hs : ¬ (∃ u v : ℕ, 428 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 428 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 428 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨5, 41, 17, by decide⟩ hb
private theorem exists_429 (hs : ¬ (∃ u v : ℕ, 429 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 429 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 429 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 41, 33, by decide⟩ hb
private theorem exists_430 (hs : ¬ (∃ u v : ℕ, 430 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 430 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 430 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨25, 33, 17, by decide⟩ hb
private theorem exists_431 (hs : ¬ (∃ u v : ℕ, 431 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 431 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 431 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 41, 31, by decide⟩ hb
private theorem exists_432 (hs : ¬ (∃ u v : ℕ, 432 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 432 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 432 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 41, 33, by decide⟩ hb
private theorem exists_433 (hs : ¬ (∃ u v : ℕ, 433 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 433 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 433 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨12, 17, by decide⟩ hs
private theorem exists_434 (hs : ¬ (∃ u v : ℕ, 434 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 434 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 434 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨24, 34, 15, by decide⟩ hb
private theorem exists_435 (hs : ¬ (∃ u v : ℕ, 435 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 435 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 435 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨22, 35, 33, by decide⟩ hb
private theorem exists_436 (hs : ¬ (∃ u v : ℕ, 436 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 436 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 436 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨6, 20, by decide⟩ hs
private theorem exists_437 (hs : ¬ (∃ u v : ℕ, 437 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 437 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 437 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨12, 40, 15, by decide⟩ hb
private theorem exists_438 (hs : ¬ (∃ u v : ℕ, 438 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 438 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 438 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨15, 39, 17, by decide⟩ hb
private theorem exists_439 (hs : ¬ (∃ u v : ℕ, 439 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 439 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 439 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨3, 41, 47, by decide⟩ hb
private theorem exists_440 (hs : ¬ (∃ u v : ℕ, 440 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 440 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 440 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨23, 35, 17, by decide⟩ hb
private theorem exists_441 (hs : ¬ (∃ u v : ℕ, 441 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 441 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 441 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨0, 21, by decide⟩ hs
private theorem exists_442 (hs : ¬ (∃ u v : ℕ, 442 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 442 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 442 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 21, by decide⟩ hs
private theorem exists_443 (hs : ¬ (∃ u v : ℕ, 443 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 443 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 443 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 42, 15, by decide⟩ hb
private theorem exists_444 (hs : ¬ (∃ u v : ℕ, 444 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 444 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 444 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨8, 41, 33, by decide⟩ hb
private theorem exists_445 (hs : ¬ (∃ u v : ℕ, 445 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 445 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 445 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨2, 21, by decide⟩ hs
private theorem exists_446 (hs : ¬ (∃ u v : ℕ, 446 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 446 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 446 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨4, 42, 15, by decide⟩ hb
private theorem exists_447 (hs : ¬ (∃ u v : ℕ, 447 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 447 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 447 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨19, 35, 81, by decide⟩ hb
private theorem exists_448 (hs : ¬ (∃ u v : ℕ, 448 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 448 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 448 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨1, 42, 31, by decide⟩ hb
private theorem exists_449 (hs : ¬ (∃ u v : ℕ, 449 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 449 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 449 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨7, 20, by decide⟩ hs
private theorem exists_450 (hs : ¬ (∃ u v : ℕ, 450 = u ^ 2 + v ^ 2)) (hb : ¬ (∃ u v z : ℕ, 128 * 450 + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * 450 + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) :=
  absurd ⟨3, 21, by decide⟩ hs

private theorem block_301_325 (b : ℕ) (hlo : 301 ≤ b) (hhi : b ≤ 325) (h0 : ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2)) (h1 : ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) := by
  interval_cases b
  · exact exists_301 h0 h1
  · exact exists_302 h0 h1
  · exact exists_303 h0 h1
  · exact exists_304 h0 h1
  · exact exists_305 h0 h1
  · exact exists_306 h0 h1
  · exact exists_307 h0 h1
  · exact exists_308 h0 h1
  · exact exists_309 h0 h1
  · exact exists_310 h0 h1
  · exact exists_311 h0 h1
  · exact exists_312 h0 h1
  · exact exists_313 h0 h1
  · exact exists_314 h0 h1
  · exact exists_315 h0 h1
  · exact exists_316 h0 h1
  · exact exists_317 h0 h1
  · exact exists_318 h0 h1
  · exact exists_319 h0 h1
  · exact exists_320 h0 h1
  · exact exists_321 h0 h1
  · exact exists_322 h0 h1
  · exact exists_323 h0 h1
  · exact exists_324 h0 h1
  · exact exists_325 h0 h1
private theorem block_326_350 (b : ℕ) (hlo : 326 ≤ b) (hhi : b ≤ 350) (h0 : ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2)) (h1 : ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) := by
  interval_cases b
  · exact exists_326 h0 h1
  · exact exists_327 h0 h1
  · exact exists_328 h0 h1
  · exact exists_329 h0 h1
  · exact exists_330 h0 h1
  · exact exists_331 h0 h1
  · exact exists_332 h0 h1
  · exact exists_333 h0 h1
  · exact exists_334 h0 h1
  · exact exists_335 h0 h1
  · exact exists_336 h0 h1
  · exact exists_337 h0 h1
  · exact exists_338 h0 h1
  · exact exists_339 h0 h1
  · exact exists_340 h0 h1
  · exact exists_341 h0 h1
  · exact exists_342 h0 h1
  · exact exists_343 h0 h1
  · exact exists_344 h0 h1
  · exact exists_345 h0 h1
  · exact exists_346 h0 h1
  · exact exists_347 h0 h1
  · exact exists_348 h0 h1
  · exact exists_349 h0 h1
  · exact exists_350 h0 h1
private theorem block_351_375 (b : ℕ) (hlo : 351 ≤ b) (hhi : b ≤ 375) (h0 : ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2)) (h1 : ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) := by
  interval_cases b
  · exact exists_351 h0 h1
  · exact exists_352 h0 h1
  · exact exists_353 h0 h1
  · exact exists_354 h0 h1
  · exact exists_355 h0 h1
  · exact exists_356 h0 h1
  · exact exists_357 h0 h1
  · exact exists_358 h0 h1
  · exact exists_359 h0 h1
  · exact exists_360 h0 h1
  · exact exists_361 h0 h1
  · exact exists_362 h0 h1
  · exact exists_363 h0 h1
  · exact exists_364 h0 h1
  · exact exists_365 h0 h1
  · exact exists_366 h0 h1
  · exact exists_367 h0 h1
  · exact exists_368 h0 h1
  · exact exists_369 h0 h1
  · exact exists_370 h0 h1
  · exact exists_371 h0 h1
  · exact exists_372 h0 h1
  · exact exists_373 h0 h1
  · exact exists_374 h0 h1
  · exact exists_375 h0 h1
private theorem block_376_400 (b : ℕ) (hlo : 376 ≤ b) (hhi : b ≤ 400) (h0 : ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2)) (h1 : ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) := by
  interval_cases b
  · exact exists_376 h0 h1
  · exact exists_377 h0 h1
  · exact exists_378 h0 h1
  · exact exists_379 h0 h1
  · exact exists_380 h0 h1
  · exact exists_381 h0 h1
  · exact exists_382 h0 h1
  · exact exists_383 h0 h1
  · exact exists_384 h0 h1
  · exact exists_385 h0 h1
  · exact exists_386 h0 h1
  · exact exists_387 h0 h1
  · exact exists_388 h0 h1
  · exact exists_389 h0 h1
  · exact exists_390 h0 h1
  · exact exists_391 h0 h1
  · exact exists_392 h0 h1
  · exact exists_393 h0 h1
  · exact exists_394 h0 h1
  · exact exists_395 h0 h1
  · exact exists_396 h0 h1
  · exact exists_397 h0 h1
  · exact exists_398 h0 h1
  · exact exists_399 h0 h1
  · exact exists_400 h0 h1
private theorem block_401_425 (b : ℕ) (hlo : 401 ≤ b) (hhi : b ≤ 425) (h0 : ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2)) (h1 : ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) := by
  interval_cases b
  · exact exists_401 h0 h1
  · exact exists_402 h0 h1
  · exact exists_403 h0 h1
  · exact exists_404 h0 h1
  · exact exists_405 h0 h1
  · exact exists_406 h0 h1
  · exact exists_407 h0 h1
  · exact exists_408 h0 h1
  · exact exists_409 h0 h1
  · exact exists_410 h0 h1
  · exact exists_411 h0 h1
  · exact exists_412 h0 h1
  · exact exists_413 h0 h1
  · exact exists_414 h0 h1
  · exact exists_415 h0 h1
  · exact exists_416 h0 h1
  · exact exists_417 h0 h1
  · exact exists_418 h0 h1
  · exact exists_419 h0 h1
  · exact exists_420 h0 h1
  · exact exists_421 h0 h1
  · exact exists_422 h0 h1
  · exact exists_423 h0 h1
  · exact exists_424 h0 h1
  · exact exists_425 h0 h1
private theorem block_426_450 (b : ℕ) (hlo : 426 ≤ b) (hhi : b ≤ 450) (h0 : ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2)) (h1 : ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) := by
  interval_cases b
  · exact exists_426 h0 h1
  · exact exists_427 h0 h1
  · exact exists_428 h0 h1
  · exact exists_429 h0 h1
  · exact exists_430 h0 h1
  · exact exists_431 h0 h1
  · exact exists_432 h0 h1
  · exact exists_433 h0 h1
  · exact exists_434 h0 h1
  · exact exists_435 h0 h1
  · exact exists_436 h0 h1
  · exact exists_437 h0 h1
  · exact exists_438 h0 h1
  · exact exists_439 h0 h1
  · exact exists_440 h0 h1
  · exact exists_441 h0 h1
  · exact exists_442 h0 h1
  · exact exists_443 h0 h1
  · exact exists_444 h0 h1
  · exact exists_445 h0 h1
  · exact exists_446 h0 h1
  · exact exists_447 h0 h1
  · exact exists_448 h0 h1
  · exact exists_449 h0 h1
  · exact exists_450 h0 h1

private theorem of_range (b : ℕ) (hlo : 301 ≤ b) (hN : b ≤ 450) (h0 : ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2)) (h1 : ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2))) :
    ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2)) := by
  rcases Nat.lt_or_ge b 326 with h326 | h326
  · exact block_301_325 b hlo (Nat.lt_succ_iff.mp h326) h0 h1
  rcases Nat.lt_or_ge b 351 with h351 | h351
  · exact block_326_350 b h326 (Nat.lt_succ_iff.mp h351) h0 h1
  rcases Nat.lt_or_ge b 376 with h376 | h376
  · exact block_351_375 b h351 (Nat.lt_succ_iff.mp h376) h0 h1
  rcases Nat.lt_or_ge b 401 with h401 | h401
  · exact block_376_400 b h376 (Nat.lt_succ_iff.mp h401) h0 h1
  rcases Nat.lt_or_ge b 426 with h426 | h426
  · exact block_401_425 b h401 (Nat.lt_succ_iff.mp h426) h0 h1
  exact block_426_450 b h426 hN h0 h1

def H1 : Prop := ∀ b : ℕ, 300 < b → b ≤ 450 → ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2) → ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2)) → ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2))

def H2 : Prop := ∀ b : ℕ, 450 < b → ¬ (∃ u v : ℕ, b = u ^ 2 + v ^ 2) → ¬ (∃ u v z : ℕ, 128 * b + 97 = z ^ 2 + 32 * (u ^ 2 + v ^ 2)) → ∃ t u v z : ℕ, 128 * b + 113 = z ^ 2 + 4 ^ (t + 3) * (1 + 2 * (u ^ 2 + v ^ 2))

theorem H1_holds : H1 := by
  intro b hlo hhi h0 h1
  have hl : 301 ≤ b := by omega
  exact of_range b hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a275471_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 b hlo a0 a1
  by_cases hle : b ≤ 450
  · exact h1 b hlo hle a0 a1
  · exact h2 b (by omega) a0 a1

end OMA.R_oeis_a275471_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
