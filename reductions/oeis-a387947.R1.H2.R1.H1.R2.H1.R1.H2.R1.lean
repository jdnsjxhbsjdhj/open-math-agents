import OMAReductions.R_oeis_a387947_R1_H2_R1_H1_R2_H1_R1
import Mathlib

/-! Threshold split for H2 of oeis-a387947.R1.H2.R1.H1.R2.H1.R1 at k = 450 (cases in [301, 450]). -/

namespace OMA.R_oeis_a387947_R1_H2_R1_H1_R2_H1_R1_H2_R1

private theorem exists_301 (hp : (6 * 301 + 1).Prime) (h1 : ¬ (12 * 301 + 1).Prime) (h2 : ¬ (12 * 301 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 301 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 301 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_302 (hp : (6 * 302 + 1).Prime) (h1 : ¬ (12 * 302 + 1).Prime) (h2 : ¬ (12 * 302 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 302 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 302 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_303 (hp : (6 * 303 + 1).Prime) (h1 : ¬ (12 * 303 + 1).Prime) (h2 : ¬ (12 * 303 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 303 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 303 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_304 (hp : (6 * 304 + 1).Prime) (h1 : ¬ (12 * 304 + 1).Prime) (h2 : ¬ (12 * 304 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 304 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 304 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_305 (hp : (6 * 305 + 1).Prime) (h1 : ¬ (12 * 305 + 1).Prime) (h2 : ¬ (12 * 305 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 305 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 305 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_306 (hp : (6 * 306 + 1).Prime) (h1 : ¬ (12 * 306 + 1).Prime) (h2 : ¬ (12 * 306 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 306 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 306 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_307 (hp : (6 * 307 + 1).Prime) (h1 : ¬ (12 * 307 + 1).Prime) (h2 : ¬ (12 * 307 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 307 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 307 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_308 (hp : (6 * 308 + 1).Prime) (h1 : ¬ (12 * 308 + 1).Prime) (h2 : ¬ (12 * 308 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 308 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 308 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_309 (hp : (6 * 309 + 1).Prime) (h1 : ¬ (12 * 309 + 1).Prime) (h2 : ¬ (12 * 309 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 309 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 309 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_310 (hp : (6 * 310 + 1).Prime) (h1 : ¬ (12 * 310 + 1).Prime) (h2 : ¬ (12 * 310 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 310 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 310 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_311 (hp : (6 * 311 + 1).Prime) (h1 : ¬ (12 * 311 + 1).Prime) (h2 : ¬ (12 * 311 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 311 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 311 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_312 (hp : (6 * 312 + 1).Prime) (h1 : ¬ (12 * 312 + 1).Prime) (h2 : ¬ (12 * 312 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 312 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 312 - 1 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_313 (hp : (6 * 313 + 1).Prime) (h1 : ¬ (12 * 313 + 1).Prime) (h2 : ¬ (12 * 313 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 313 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 313 - 1 - a) + 5).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_314 (hp : (6 * 314 + 1).Prime) (h1 : ¬ (12 * 314 + 1).Prime) (h2 : ¬ (12 * 314 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 314 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 314 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_315 (hp : (6 * 315 + 1).Prime) (h1 : ¬ (12 * 315 + 1).Prime) (h2 : ¬ (12 * 315 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 315 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 315 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_316 (hp : (6 * 316 + 1).Prime) (h1 : ¬ (12 * 316 + 1).Prime) (h2 : ¬ (12 * 316 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 316 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 316 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_317 (hp : (6 * 317 + 1).Prime) (h1 : ¬ (12 * 317 + 1).Prime) (h2 : ¬ (12 * 317 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 317 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 317 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_318 (hp : (6 * 318 + 1).Prime) (h1 : ¬ (12 * 318 + 1).Prime) (h2 : ¬ (12 * 318 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 318 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 318 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_319 (hp : (6 * 319 + 1).Prime) (h1 : ¬ (12 * 319 + 1).Prime) (h2 : ¬ (12 * 319 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 319 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 319 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_320 (hp : (6 * 320 + 1).Prime) (h1 : ¬ (12 * 320 + 1).Prime) (h2 : ¬ (12 * 320 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 320 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 320 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_321 (hp : (6 * 321 + 1).Prime) (h1 : ¬ (12 * 321 + 1).Prime) (h2 : ¬ (12 * 321 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 321 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 321 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_322 (hp : (6 * 322 + 1).Prime) (h1 : ¬ (12 * 322 + 1).Prime) (h2 : ¬ (12 * 322 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 322 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 322 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_323 (hp : (6 * 323 + 1).Prime) (h1 : ¬ (12 * 323 + 1).Prime) (h2 : ¬ (12 * 323 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 323 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 323 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_324 (hp : (6 * 324 + 1).Prime) (h1 : ¬ (12 * 324 + 1).Prime) (h2 : ¬ (12 * 324 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 324 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 324 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_325 (hp : (6 * 325 + 1).Prime) (h1 : ¬ (12 * 325 + 1).Prime) (h2 : ¬ (12 * 325 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 325 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 325 - 1 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_326 (hp : (6 * 326 + 1).Prime) (h1 : ¬ (12 * 326 + 1).Prime) (h2 : ¬ (12 * 326 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 326 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 326 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_327 (hp : (6 * 327 + 1).Prime) (h1 : ¬ (12 * 327 + 1).Prime) (h2 : ¬ (12 * 327 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 327 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 327 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_328 (hp : (6 * 328 + 1).Prime) (h1 : ¬ (12 * 328 + 1).Prime) (h2 : ¬ (12 * 328 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 328 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 328 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_329 (hp : (6 * 329 + 1).Prime) (h1 : ¬ (12 * 329 + 1).Prime) (h2 : ¬ (12 * 329 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 329 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 329 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_330 (hp : (6 * 330 + 1).Prime) (h1 : ¬ (12 * 330 + 1).Prime) (h2 : ¬ (12 * 330 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 330 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 330 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_331 (hp : (6 * 331 + 1).Prime) (h1 : ¬ (12 * 331 + 1).Prime) (h2 : ¬ (12 * 331 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 331 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 331 - 1 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_332 (hp : (6 * 332 + 1).Prime) (h1 : ¬ (12 * 332 + 1).Prime) (h2 : ¬ (12 * 332 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 332 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 332 - 1 - a) + 5).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_333 (hp : (6 * 333 + 1).Prime) (h1 : ¬ (12 * 333 + 1).Prime) (h2 : ¬ (12 * 333 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 333 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 333 - 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_334 (hp : (6 * 334 + 1).Prime) (h1 : ¬ (12 * 334 + 1).Prime) (h2 : ¬ (12 * 334 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 334 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 334 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_335 (hp : (6 * 335 + 1).Prime) (h1 : ¬ (12 * 335 + 1).Prime) (h2 : ¬ (12 * 335 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 335 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 335 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_336 (hp : (6 * 336 + 1).Prime) (h1 : ¬ (12 * 336 + 1).Prime) (h2 : ¬ (12 * 336 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 336 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 336 - 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_337 (hp : (6 * 337 + 1).Prime) (h1 : ¬ (12 * 337 + 1).Prime) (h2 : ¬ (12 * 337 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 337 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 337 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_338 (hp : (6 * 338 + 1).Prime) (h1 : ¬ (12 * 338 + 1).Prime) (h2 : ¬ (12 * 338 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 338 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 338 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_339 (hp : (6 * 339 + 1).Prime) (h1 : ¬ (12 * 339 + 1).Prime) (h2 : ¬ (12 * 339 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 339 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 339 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_340 (hp : (6 * 340 + 1).Prime) (h1 : ¬ (12 * 340 + 1).Prime) (h2 : ¬ (12 * 340 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 340 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 340 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_341 (hp : (6 * 341 + 1).Prime) (h1 : ¬ (12 * 341 + 1).Prime) (h2 : ¬ (12 * 341 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 341 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 341 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_342 (hp : (6 * 342 + 1).Prime) (h1 : ¬ (12 * 342 + 1).Prime) (h2 : ¬ (12 * 342 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 342 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 342 - 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343 (hp : (6 * 343 + 1).Prime) (h1 : ¬ (12 * 343 + 1).Prime) (h2 : ¬ (12 * 343 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 343 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 343 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_344 (hp : (6 * 344 + 1).Prime) (h1 : ¬ (12 * 344 + 1).Prime) (h2 : ¬ (12 * 344 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 344 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 344 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_345 (hp : (6 * 345 + 1).Prime) (h1 : ¬ (12 * 345 + 1).Prime) (h2 : ¬ (12 * 345 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 345 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 345 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_346 (hp : (6 * 346 + 1).Prime) (h1 : ¬ (12 * 346 + 1).Prime) (h2 : ¬ (12 * 346 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 346 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 346 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_347 (hp : (6 * 347 + 1).Prime) (h1 : ¬ (12 * 347 + 1).Prime) (h2 : ¬ (12 * 347 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 347 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 347 - 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_348 (hp : (6 * 348 + 1).Prime) (h1 : ¬ (12 * 348 + 1).Prime) (h2 : ¬ (12 * 348 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 348 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 348 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_349 (hp : (6 * 349 + 1).Prime) (h1 : ¬ (12 * 349 + 1).Prime) (h2 : ¬ (12 * 349 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 349 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 349 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_350 (hp : (6 * 350 + 1).Prime) (h1 : ¬ (12 * 350 + 1).Prime) (h2 : ¬ (12 * 350 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 350 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 350 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_351 (hp : (6 * 351 + 1).Prime) (h1 : ¬ (12 * 351 + 1).Prime) (h2 : ¬ (12 * 351 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 351 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 351 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_352 (hp : (6 * 352 + 1).Prime) (h1 : ¬ (12 * 352 + 1).Prime) (h2 : ¬ (12 * 352 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 352 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 352 - 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_353 (hp : (6 * 353 + 1).Prime) (h1 : ¬ (12 * 353 + 1).Prime) (h2 : ¬ (12 * 353 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 353 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 353 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_354 (hp : (6 * 354 + 1).Prime) (h1 : ¬ (12 * 354 + 1).Prime) (h2 : ¬ (12 * 354 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 354 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 354 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_355 (hp : (6 * 355 + 1).Prime) (h1 : ¬ (12 * 355 + 1).Prime) (h2 : ¬ (12 * 355 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 355 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 355 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_356 (hp : (6 * 356 + 1).Prime) (h1 : ¬ (12 * 356 + 1).Prime) (h2 : ¬ (12 * 356 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 356 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 356 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_357 (hp : (6 * 357 + 1).Prime) (h1 : ¬ (12 * 357 + 1).Prime) (h2 : ¬ (12 * 357 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 357 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 357 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_358 (hp : (6 * 358 + 1).Prime) (h1 : ¬ (12 * 358 + 1).Prime) (h2 : ¬ (12 * 358 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 358 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 358 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_359 (hp : (6 * 359 + 1).Prime) (h1 : ¬ (12 * 359 + 1).Prime) (h2 : ¬ (12 * 359 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 359 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 359 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_360 (hp : (6 * 360 + 1).Prime) (h1 : ¬ (12 * 360 + 1).Prime) (h2 : ¬ (12 * 360 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 360 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 360 - 1 - a) + 5).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_361 (hp : (6 * 361 + 1).Prime) (h1 : ¬ (12 * 361 + 1).Prime) (h2 : ¬ (12 * 361 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 361 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 361 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_362 (hp : (6 * 362 + 1).Prime) (h1 : ¬ (12 * 362 + 1).Prime) (h2 : ¬ (12 * 362 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 362 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 362 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_363 (hp : (6 * 363 + 1).Prime) (h1 : ¬ (12 * 363 + 1).Prime) (h2 : ¬ (12 * 363 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 363 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 363 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_364 (hp : (6 * 364 + 1).Prime) (h1 : ¬ (12 * 364 + 1).Prime) (h2 : ¬ (12 * 364 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 364 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 364 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_365 (hp : (6 * 365 + 1).Prime) (h1 : ¬ (12 * 365 + 1).Prime) (h2 : ¬ (12 * 365 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 365 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 365 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_366 (hp : (6 * 366 + 1).Prime) (h1 : ¬ (12 * 366 + 1).Prime) (h2 : ¬ (12 * 366 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 366 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 366 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_367 (hp : (6 * 367 + 1).Prime) (h1 : ¬ (12 * 367 + 1).Prime) (h2 : ¬ (12 * 367 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 367 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 367 - 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_368 (hp : (6 * 368 + 1).Prime) (h1 : ¬ (12 * 368 + 1).Prime) (h2 : ¬ (12 * 368 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 368 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 368 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_369 (hp : (6 * 369 + 1).Prime) (h1 : ¬ (12 * 369 + 1).Prime) (h2 : ¬ (12 * 369 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 369 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 369 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_370 (hp : (6 * 370 + 1).Prime) (h1 : ¬ (12 * 370 + 1).Prime) (h2 : ¬ (12 * 370 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 370 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 370 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_371 (hp : (6 * 371 + 1).Prime) (h1 : ¬ (12 * 371 + 1).Prime) (h2 : ¬ (12 * 371 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 371 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 371 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_372 (hp : (6 * 372 + 1).Prime) (h1 : ¬ (12 * 372 + 1).Prime) (h2 : ¬ (12 * 372 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 372 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 372 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_373 (hp : (6 * 373 + 1).Prime) (h1 : ¬ (12 * 373 + 1).Prime) (h2 : ¬ (12 * 373 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 373 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 373 - 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_374 (hp : (6 * 374 + 1).Prime) (h1 : ¬ (12 * 374 + 1).Prime) (h2 : ¬ (12 * 374 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 374 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 374 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_375 (hp : (6 * 375 + 1).Prime) (h1 : ¬ (12 * 375 + 1).Prime) (h2 : ¬ (12 * 375 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 375 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 375 - 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_376 (hp : (6 * 376 + 1).Prime) (h1 : ¬ (12 * 376 + 1).Prime) (h2 : ¬ (12 * 376 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 376 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 376 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_377 (hp : (6 * 377 + 1).Prime) (h1 : ¬ (12 * 377 + 1).Prime) (h2 : ¬ (12 * 377 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 377 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 377 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_378 (hp : (6 * 378 + 1).Prime) (h1 : ¬ (12 * 378 + 1).Prime) (h2 : ¬ (12 * 378 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 378 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 378 - 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_379 (hp : (6 * 379 + 1).Prime) (h1 : ¬ (12 * 379 + 1).Prime) (h2 : ¬ (12 * 379 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 379 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 379 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_380 (hp : (6 * 380 + 1).Prime) (h1 : ¬ (12 * 380 + 1).Prime) (h2 : ¬ (12 * 380 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 380 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 380 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_381 (hp : (6 * 381 + 1).Prime) (h1 : ¬ (12 * 381 + 1).Prime) (h2 : ¬ (12 * 381 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 381 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 381 - 1 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_382 (hp : (6 * 382 + 1).Prime) (h1 : ¬ (12 * 382 + 1).Prime) (h2 : ¬ (12 * 382 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 382 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 382 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_383 (hp : (6 * 383 + 1).Prime) (h1 : ¬ (12 * 383 + 1).Prime) (h2 : ¬ (12 * 383 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 383 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 383 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_384 (hp : (6 * 384 + 1).Prime) (h1 : ¬ (12 * 384 + 1).Prime) (h2 : ¬ (12 * 384 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 384 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 384 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_385 (hp : (6 * 385 + 1).Prime) (h1 : ¬ (12 * 385 + 1).Prime) (h2 : ¬ (12 * 385 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 385 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 385 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_386 (hp : (6 * 386 + 1).Prime) (h1 : ¬ (12 * 386 + 1).Prime) (h2 : ¬ (12 * 386 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 386 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 386 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_387 (hp : (6 * 387 + 1).Prime) (h1 : ¬ (12 * 387 + 1).Prime) (h2 : ¬ (12 * 387 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 387 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 387 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_388 (hp : (6 * 388 + 1).Prime) (h1 : ¬ (12 * 388 + 1).Prime) (h2 : ¬ (12 * 388 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 388 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 388 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_389 (hp : (6 * 389 + 1).Prime) (h1 : ¬ (12 * 389 + 1).Prime) (h2 : ¬ (12 * 389 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 389 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 389 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_390 (hp : (6 * 390 + 1).Prime) (h1 : ¬ (12 * 390 + 1).Prime) (h2 : ¬ (12 * 390 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 390 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 390 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_391 (hp : (6 * 391 + 1).Prime) (h1 : ¬ (12 * 391 + 1).Prime) (h2 : ¬ (12 * 391 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 391 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 391 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_392 (hp : (6 * 392 + 1).Prime) (h1 : ¬ (12 * 392 + 1).Prime) (h2 : ¬ (12 * 392 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 392 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 392 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_393 (hp : (6 * 393 + 1).Prime) (h1 : ¬ (12 * 393 + 1).Prime) (h2 : ¬ (12 * 393 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 393 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 393 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_394 (hp : (6 * 394 + 1).Prime) (h1 : ¬ (12 * 394 + 1).Prime) (h2 : ¬ (12 * 394 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 394 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 394 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_395 (hp : (6 * 395 + 1).Prime) (h1 : ¬ (12 * 395 + 1).Prime) (h2 : ¬ (12 * 395 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 395 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 395 - 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_396 (hp : (6 * 396 + 1).Prime) (h1 : ¬ (12 * 396 + 1).Prime) (h2 : ¬ (12 * 396 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 396 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 396 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_397 (hp : (6 * 397 + 1).Prime) (h1 : ¬ (12 * 397 + 1).Prime) (h2 : ¬ (12 * 397 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 397 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 397 - 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_398 (hp : (6 * 398 + 1).Prime) (h1 : ¬ (12 * 398 + 1).Prime) (h2 : ¬ (12 * 398 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 398 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 398 - 1 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_399 (hp : (6 * 399 + 1).Prime) (h1 : ¬ (12 * 399 + 1).Prime) (h2 : ¬ (12 * 399 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 399 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 399 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_400 (hp : (6 * 400 + 1).Prime) (h1 : ¬ (12 * 400 + 1).Prime) (h2 : ¬ (12 * 400 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 400 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 400 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_401 (hp : (6 * 401 + 1).Prime) (h1 : ¬ (12 * 401 + 1).Prime) (h2 : ¬ (12 * 401 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 401 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 401 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_402 (hp : (6 * 402 + 1).Prime) (h1 : ¬ (12 * 402 + 1).Prime) (h2 : ¬ (12 * 402 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 402 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 402 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_403 (hp : (6 * 403 + 1).Prime) (h1 : ¬ (12 * 403 + 1).Prime) (h2 : ¬ (12 * 403 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 403 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 403 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_404 (hp : (6 * 404 + 1).Prime) (h1 : ¬ (12 * 404 + 1).Prime) (h2 : ¬ (12 * 404 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 404 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 404 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_405 (hp : (6 * 405 + 1).Prime) (h1 : ¬ (12 * 405 + 1).Prime) (h2 : ¬ (12 * 405 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 405 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 405 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_406 (hp : (6 * 406 + 1).Prime) (h1 : ¬ (12 * 406 + 1).Prime) (h2 : ¬ (12 * 406 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 406 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 406 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_407 (hp : (6 * 407 + 1).Prime) (h1 : ¬ (12 * 407 + 1).Prime) (h2 : ¬ (12 * 407 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 407 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 407 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_408 (hp : (6 * 408 + 1).Prime) (h1 : ¬ (12 * 408 + 1).Prime) (h2 : ¬ (12 * 408 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 408 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 408 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_409 (hp : (6 * 409 + 1).Prime) (h1 : ¬ (12 * 409 + 1).Prime) (h2 : ¬ (12 * 409 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 409 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 409 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_410 (hp : (6 * 410 + 1).Prime) (h1 : ¬ (12 * 410 + 1).Prime) (h2 : ¬ (12 * 410 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 410 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 410 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_411 (hp : (6 * 411 + 1).Prime) (h1 : ¬ (12 * 411 + 1).Prime) (h2 : ¬ (12 * 411 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 411 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 411 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_412 (hp : (6 * 412 + 1).Prime) (h1 : ¬ (12 * 412 + 1).Prime) (h2 : ¬ (12 * 412 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 412 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 412 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_413 (hp : (6 * 413 + 1).Prime) (h1 : ¬ (12 * 413 + 1).Prime) (h2 : ¬ (12 * 413 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 413 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 413 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_414 (hp : (6 * 414 + 1).Prime) (h1 : ¬ (12 * 414 + 1).Prime) (h2 : ¬ (12 * 414 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 414 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 414 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_415 (hp : (6 * 415 + 1).Prime) (h1 : ¬ (12 * 415 + 1).Prime) (h2 : ¬ (12 * 415 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 415 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 415 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_416 (hp : (6 * 416 + 1).Prime) (h1 : ¬ (12 * 416 + 1).Prime) (h2 : ¬ (12 * 416 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 416 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 416 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_417 (hp : (6 * 417 + 1).Prime) (h1 : ¬ (12 * 417 + 1).Prime) (h2 : ¬ (12 * 417 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 417 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 417 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_418 (hp : (6 * 418 + 1).Prime) (h1 : ¬ (12 * 418 + 1).Prime) (h2 : ¬ (12 * 418 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 418 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 418 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_419 (hp : (6 * 419 + 1).Prime) (h1 : ¬ (12 * 419 + 1).Prime) (h2 : ¬ (12 * 419 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 419 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 419 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_420 (hp : (6 * 420 + 1).Prime) (h1 : ¬ (12 * 420 + 1).Prime) (h2 : ¬ (12 * 420 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 420 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 420 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_421 (hp : (6 * 421 + 1).Prime) (h1 : ¬ (12 * 421 + 1).Prime) (h2 : ¬ (12 * 421 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 421 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 421 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_422 (hp : (6 * 422 + 1).Prime) (h1 : ¬ (12 * 422 + 1).Prime) (h2 : ¬ (12 * 422 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 422 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 422 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_423 (hp : (6 * 423 + 1).Prime) (h1 : ¬ (12 * 423 + 1).Prime) (h2 : ¬ (12 * 423 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 423 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 423 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_424 (hp : (6 * 424 + 1).Prime) (h1 : ¬ (12 * 424 + 1).Prime) (h2 : ¬ (12 * 424 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 424 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 424 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_425 (hp : (6 * 425 + 1).Prime) (h1 : ¬ (12 * 425 + 1).Prime) (h2 : ¬ (12 * 425 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 425 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 425 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_426 (hp : (6 * 426 + 1).Prime) (h1 : ¬ (12 * 426 + 1).Prime) (h2 : ¬ (12 * 426 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 426 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 426 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_427 (hp : (6 * 427 + 1).Prime) (h1 : ¬ (12 * 427 + 1).Prime) (h2 : ¬ (12 * 427 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 427 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 427 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_428 (hp : (6 * 428 + 1).Prime) (h1 : ¬ (12 * 428 + 1).Prime) (h2 : ¬ (12 * 428 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 428 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 428 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_429 (hp : (6 * 429 + 1).Prime) (h1 : ¬ (12 * 429 + 1).Prime) (h2 : ¬ (12 * 429 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 429 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 429 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_430 (hp : (6 * 430 + 1).Prime) (h1 : ¬ (12 * 430 + 1).Prime) (h2 : ¬ (12 * 430 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 430 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 430 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_431 (hp : (6 * 431 + 1).Prime) (h1 : ¬ (12 * 431 + 1).Prime) (h2 : ¬ (12 * 431 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 431 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 431 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_432 (hp : (6 * 432 + 1).Prime) (h1 : ¬ (12 * 432 + 1).Prime) (h2 : ¬ (12 * 432 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 432 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 432 - 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_433 (hp : (6 * 433 + 1).Prime) (h1 : ¬ (12 * 433 + 1).Prime) (h2 : ¬ (12 * 433 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 433 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 433 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_434 (hp : (6 * 434 + 1).Prime) (h1 : ¬ (12 * 434 + 1).Prime) (h2 : ¬ (12 * 434 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 434 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 434 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_435 (hp : (6 * 435 + 1).Prime) (h1 : ¬ (12 * 435 + 1).Prime) (h2 : ¬ (12 * 435 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 435 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 435 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_436 (hp : (6 * 436 + 1).Prime) (h1 : ¬ (12 * 436 + 1).Prime) (h2 : ¬ (12 * 436 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 436 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 436 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h1
private theorem exists_437 (hp : (6 * 437 + 1).Prime) (h1 : ¬ (12 * 437 + 1).Prime) (h2 : ¬ (12 * 437 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 437 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 437 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_438 (hp : (6 * 438 + 1).Prime) (h1 : ¬ (12 * 438 + 1).Prime) (h2 : ¬ (12 * 438 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 438 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 438 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_439 (hp : (6 * 439 + 1).Prime) (h1 : ¬ (12 * 439 + 1).Prime) (h2 : ¬ (12 * 439 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 439 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 439 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_440 (hp : (6 * 440 + 1).Prime) (h1 : ¬ (12 * 440 + 1).Prime) (h2 : ¬ (12 * 440 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 440 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 440 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_441 (hp : (6 * 441 + 1).Prime) (h1 : ¬ (12 * 441 + 1).Prime) (h2 : ¬ (12 * 441 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 441 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 441 - 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_442 (hp : (6 * 442 + 1).Prime) (h1 : ¬ (12 * 442 + 1).Prime) (h2 : ¬ (12 * 442 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 442 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 442 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_443 (hp : (6 * 443 + 1).Prime) (h1 : ¬ (12 * 443 + 1).Prime) (h2 : ¬ (12 * 443 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 443 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 443 - 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_444 (hp : (6 * 444 + 1).Prime) (h1 : ¬ (12 * 444 + 1).Prime) (h2 : ¬ (12 * 444 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 444 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 444 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_445 (hp : (6 * 445 + 1).Prime) (h1 : ¬ (12 * 445 + 1).Prime) (h2 : ¬ (12 * 445 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 445 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 445 - 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_446 (hp : (6 * 446 + 1).Prime) (h1 : ¬ (12 * 446 + 1).Prime) (h2 : ¬ (12 * 446 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 446 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 446 - 1 - a) + 5).Prime :=
  absurd (by norm_num) h2
private theorem exists_447 (hp : (6 * 447 + 1).Prime) (h1 : ¬ (12 * 447 + 1).Prime) (h2 : ¬ (12 * 447 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 447 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 447 - 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_448 (hp : (6 * 448 + 1).Prime) (h1 : ¬ (12 * 448 + 1).Prime) (h2 : ¬ (12 * 448 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 448 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 448 - 1 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_449 (hp : (6 * 449 + 1).Prime) (h1 : ¬ (12 * 449 + 1).Prime) (h2 : ¬ (12 * 449 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 449 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 449 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_450 (hp : (6 * 450 + 1).Prime) (h1 : ¬ (12 * 450 + 1).Prime) (h2 : ¬ (12 * 450 - 1).Prime) : ∃ a : ℕ, 1 ≤ a ∧ a < 450 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 450 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)

private theorem block_301_325 (k : ℕ) (hlo : 301 ≤ k) (hhi : k ≤ 325) (h0 : (6 * k + 1).Prime) (h1 : ¬ (12 * k + 1).Prime) (h2 : ¬ (12 * k - 1).Prime) :
    ∃ a : ℕ, 1 ≤ a ∧ a < k ∧ (6 * a + 5).Prime ∧ (6 * (2 * k - 1 - a) + 5).Prime := by
  interval_cases k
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
private theorem block_326_350 (k : ℕ) (hlo : 326 ≤ k) (hhi : k ≤ 350) (h0 : (6 * k + 1).Prime) (h1 : ¬ (12 * k + 1).Prime) (h2 : ¬ (12 * k - 1).Prime) :
    ∃ a : ℕ, 1 ≤ a ∧ a < k ∧ (6 * a + 5).Prime ∧ (6 * (2 * k - 1 - a) + 5).Prime := by
  interval_cases k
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
private theorem block_351_375 (k : ℕ) (hlo : 351 ≤ k) (hhi : k ≤ 375) (h0 : (6 * k + 1).Prime) (h1 : ¬ (12 * k + 1).Prime) (h2 : ¬ (12 * k - 1).Prime) :
    ∃ a : ℕ, 1 ≤ a ∧ a < k ∧ (6 * a + 5).Prime ∧ (6 * (2 * k - 1 - a) + 5).Prime := by
  interval_cases k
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
private theorem block_376_400 (k : ℕ) (hlo : 376 ≤ k) (hhi : k ≤ 400) (h0 : (6 * k + 1).Prime) (h1 : ¬ (12 * k + 1).Prime) (h2 : ¬ (12 * k - 1).Prime) :
    ∃ a : ℕ, 1 ≤ a ∧ a < k ∧ (6 * a + 5).Prime ∧ (6 * (2 * k - 1 - a) + 5).Prime := by
  interval_cases k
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
private theorem block_401_425 (k : ℕ) (hlo : 401 ≤ k) (hhi : k ≤ 425) (h0 : (6 * k + 1).Prime) (h1 : ¬ (12 * k + 1).Prime) (h2 : ¬ (12 * k - 1).Prime) :
    ∃ a : ℕ, 1 ≤ a ∧ a < k ∧ (6 * a + 5).Prime ∧ (6 * (2 * k - 1 - a) + 5).Prime := by
  interval_cases k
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
private theorem block_426_450 (k : ℕ) (hlo : 426 ≤ k) (hhi : k ≤ 450) (h0 : (6 * k + 1).Prime) (h1 : ¬ (12 * k + 1).Prime) (h2 : ¬ (12 * k - 1).Prime) :
    ∃ a : ℕ, 1 ≤ a ∧ a < k ∧ (6 * a + 5).Prime ∧ (6 * (2 * k - 1 - a) + 5).Prime := by
  interval_cases k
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

private theorem of_range (k : ℕ) (hlo : 301 ≤ k) (hN : k ≤ 450) (h0 : (6 * k + 1).Prime) (h1 : ¬ (12 * k + 1).Prime) (h2 : ¬ (12 * k - 1).Prime) :
    ∃ a : ℕ, 1 ≤ a ∧ a < k ∧ (6 * a + 5).Prime ∧ (6 * (2 * k - 1 - a) + 5).Prime := by
  rcases Nat.lt_or_ge k 326 with h326 | h326
  · exact block_301_325 k hlo (Nat.lt_succ_iff.mp h326) h0 h1 h2
  rcases Nat.lt_or_ge k 351 with h351 | h351
  · exact block_326_350 k h326 (Nat.lt_succ_iff.mp h351) h0 h1 h2
  rcases Nat.lt_or_ge k 376 with h376 | h376
  · exact block_351_375 k h351 (Nat.lt_succ_iff.mp h376) h0 h1 h2
  rcases Nat.lt_or_ge k 401 with h401 | h401
  · exact block_376_400 k h376 (Nat.lt_succ_iff.mp h401) h0 h1 h2
  rcases Nat.lt_or_ge k 426 with h426 | h426
  · exact block_401_425 k h401 (Nat.lt_succ_iff.mp h426) h0 h1 h2
  exact block_426_450 k h426 hN h0 h1 h2

def H1 : Prop := ∀ k : ℕ, 300 < k → k ≤ 450 → (6 * k + 1).Prime → ¬ (12 * k + 1).Prime → ¬ (12 * k - 1).Prime → ∃ a : ℕ, 1 ≤ a ∧ a < k ∧ (6 * a + 5).Prime ∧ (6 * (2 * k - 1 - a) + 5).Prime

def H2 : Prop := ∀ k : ℕ, 450 < k → (6 * k + 1).Prime → ¬ (12 * k + 1).Prime → ¬ (12 * k - 1).Prime → ∃ a : ℕ, 1 ≤ a ∧ a < k ∧ (6 * a + 5).Prime ∧ (6 * (2 * k - 1 - a) + 5).Prime

theorem H1_holds : H1 := by
  intro k hlo hhi h0 h1 h2
  have hl : 301 ≤ k := by omega
  exact of_range k hl hhi h0 h1 h2

theorem main : H1 → H2 → OMA.R_oeis_a387947_R1_H2_R1_H1_R2_H1_R1.H2 := by
  intro h1 h2 k hlo a0 a1 a2
  by_cases hle : k ≤ 450
  · exact h1 k hlo hle a0 a1 a2
  · exact h2 k (by omega) a0 a1 a2

end OMA.R_oeis_a387947_R1_H2_R1_H1_R2_H1_R1_H2_R1
