import OMAReductions.R_OeisA219023_conjecture_2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of OeisA219023.conjecture_2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 5500 (cases in [5351, 5500]). -/

namespace OMA.R_OeisA219023_conjecture_2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_5351 : ∃ p : ℕ, p.Prime ∧ 5351 < p ∧ p < 2 * 5351 ∧ Nat.Prime (5351 ^ 2 - 5351 + p) ∧ Nat.Prime (5351 ^ 2 + 5351 - p) :=
  ⟨5501, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5352 : ∃ p : ℕ, p.Prime ∧ 5352 < p ∧ p < 2 * 5352 ∧ Nat.Prime (5352 ^ 2 - 5352 + p) ∧ Nat.Prime (5352 ^ 2 + 5352 - p) :=
  ⟨5519, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5353 : ∃ p : ℕ, p.Prime ∧ 5353 < p ∧ p < 2 * 5353 ∧ Nat.Prime (5353 ^ 2 - 5353 + p) ∧ Nat.Prime (5353 ^ 2 + 5353 - p) :=
  ⟨6793, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5354 : ∃ p : ℕ, p.Prime ∧ 5354 < p ∧ p < 2 * 5354 ∧ Nat.Prime (5354 ^ 2 - 5354 + p) ∧ Nat.Prime (5354 ^ 2 + 5354 - p) :=
  ⟨5531, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5355 : ∃ p : ℕ, p.Prime ∧ 5355 < p ∧ p < 2 * 5355 ∧ Nat.Prime (5355 ^ 2 - 5355 + p) ∧ Nat.Prime (5355 ^ 2 + 5355 - p) :=
  ⟨5387, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5356 : ∃ p : ℕ, p.Prime ∧ 5356 < p ∧ p < 2 * 5356 ∧ Nat.Prime (5356 ^ 2 - 5356 + p) ∧ Nat.Prime (5356 ^ 2 + 5356 - p) :=
  ⟨5521, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5357 : ∃ p : ℕ, p.Prime ∧ 5357 < p ∧ p < 2 * 5357 ∧ Nat.Prime (5357 ^ 2 - 5357 + p) ∧ Nat.Prime (5357 ^ 2 + 5357 - p) :=
  ⟨6899, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5358 : ∃ p : ℕ, p.Prime ∧ 5358 < p ∧ p < 2 * 5358 ∧ Nat.Prime (5358 ^ 2 - 5358 + p) ∧ Nat.Prime (5358 ^ 2 + 5358 - p) :=
  ⟨6971, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5359 : ∃ p : ℕ, p.Prime ∧ 5359 < p ∧ p < 2 * 5359 ∧ Nat.Prime (5359 ^ 2 - 5359 + p) ∧ Nat.Prime (5359 ^ 2 + 5359 - p) :=
  ⟨8461, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5360 : ∃ p : ℕ, p.Prime ∧ 5360 < p ∧ p < 2 * 5360 ∧ Nat.Prime (5360 ^ 2 - 5360 + p) ∧ Nat.Prime (5360 ^ 2 + 5360 - p) :=
  ⟨5477, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5361 : ∃ p : ℕ, p.Prime ∧ 5361 < p ∧ p < 2 * 5361 ∧ Nat.Prime (5361 ^ 2 - 5361 + p) ∧ Nat.Prime (5361 ^ 2 + 5361 - p) :=
  ⟨5441, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5362 : ∃ p : ℕ, p.Prime ∧ 5362 < p ∧ p < 2 * 5362 ∧ Nat.Prime (5362 ^ 2 - 5362 + p) ∧ Nat.Prime (5362 ^ 2 + 5362 - p) :=
  ⟨5869, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5363 : ∃ p : ℕ, p.Prime ∧ 5363 < p ∧ p < 2 * 5363 ∧ Nat.Prime (5363 ^ 2 - 5363 + p) ∧ Nat.Prime (5363 ^ 2 + 5363 - p) :=
  ⟨6203, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5364 : ∃ p : ℕ, p.Prime ∧ 5364 < p ∧ p < 2 * 5364 ∧ Nat.Prime (5364 ^ 2 - 5364 + p) ∧ Nat.Prime (5364 ^ 2 + 5364 - p) :=
  ⟨5407, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5365 : ∃ p : ℕ, p.Prime ∧ 5365 < p ∧ p < 2 * 5365 ∧ Nat.Prime (5365 ^ 2 - 5365 + p) ∧ Nat.Prime (5365 ^ 2 + 5365 - p) :=
  ⟨5527, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5366 : ∃ p : ℕ, p.Prime ∧ 5366 < p ∧ p < 2 * 5366 ∧ Nat.Prime (5366 ^ 2 - 5366 + p) ∧ Nat.Prime (5366 ^ 2 + 5366 - p) :=
  ⟨5573, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5367 : ∃ p : ℕ, p.Prime ∧ 5367 < p ∧ p < 2 * 5367 ∧ Nat.Prime (5367 ^ 2 - 5367 + p) ∧ Nat.Prime (5367 ^ 2 + 5367 - p) :=
  ⟨5387, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5368 : ∃ p : ℕ, p.Prime ∧ 5368 < p ∧ p < 2 * 5368 ∧ Nat.Prime (5368 ^ 2 - 5368 + p) ∧ Nat.Prime (5368 ^ 2 + 5368 - p) :=
  ⟨5413, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5369 : ∃ p : ℕ, p.Prime ∧ 5369 < p ∧ p < 2 * 5369 ∧ Nat.Prime (5369 ^ 2 - 5369 + p) ∧ Nat.Prime (5369 ^ 2 + 5369 - p) :=
  ⟨5387, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5370 : ∃ p : ℕ, p.Prime ∧ 5370 < p ∧ p < 2 * 5370 ∧ Nat.Prime (5370 ^ 2 - 5370 + p) ∧ Nat.Prime (5370 ^ 2 + 5370 - p) :=
  ⟨5437, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5371 : ∃ p : ℕ, p.Prime ∧ 5371 < p ∧ p < 2 * 5371 ∧ Nat.Prime (5371 ^ 2 - 5371 + p) ∧ Nat.Prime (5371 ^ 2 + 5371 - p) :=
  ⟨5701, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5372 : ∃ p : ℕ, p.Prime ∧ 5372 < p ∧ p < 2 * 5372 ∧ Nat.Prime (5372 ^ 2 - 5372 + p) ∧ Nat.Prime (5372 ^ 2 + 5372 - p) :=
  ⟨6869, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5373 : ∃ p : ℕ, p.Prime ∧ 5373 < p ∧ p < 2 * 5373 ∧ Nat.Prime (5373 ^ 2 - 5373 + p) ∧ Nat.Prime (5373 ^ 2 + 5373 - p) :=
  ⟨5443, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5374 : ∃ p : ℕ, p.Prime ∧ 5374 < p ∧ p < 2 * 5374 ∧ Nat.Prime (5374 ^ 2 - 5374 + p) ∧ Nat.Prime (5374 ^ 2 + 5374 - p) :=
  ⟨5407, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5375 : ∃ p : ℕ, p.Prime ∧ 5375 < p ∧ p < 2 * 5375 ∧ Nat.Prime (5375 ^ 2 - 5375 + p) ∧ Nat.Prime (5375 ^ 2 + 5375 - p) :=
  ⟨6257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5376 : ∃ p : ℕ, p.Prime ∧ 5376 < p ∧ p < 2 * 5376 ∧ Nat.Prime (5376 ^ 2 - 5376 + p) ∧ Nat.Prime (5376 ^ 2 + 5376 - p) :=
  ⟨5531, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5377 : ∃ p : ℕ, p.Prime ∧ 5377 < p ∧ p < 2 * 5377 ∧ Nat.Prime (5377 ^ 2 - 5377 + p) ∧ Nat.Prime (5377 ^ 2 + 5377 - p) :=
  ⟨6037, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5378 : ∃ p : ℕ, p.Prime ∧ 5378 < p ∧ p < 2 * 5378 ∧ Nat.Prime (5378 ^ 2 - 5378 + p) ∧ Nat.Prime (5378 ^ 2 + 5378 - p) :=
  ⟨6203, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5379 : ∃ p : ℕ, p.Prime ∧ 5379 < p ∧ p < 2 * 5379 ∧ Nat.Prime (5379 ^ 2 - 5379 + p) ∧ Nat.Prime (5379 ^ 2 + 5379 - p) :=
  ⟨5407, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5380 : ∃ p : ℕ, p.Prime ∧ 5380 < p ∧ p < 2 * 5380 ∧ Nat.Prime (5380 ^ 2 - 5380 + p) ∧ Nat.Prime (5380 ^ 2 + 5380 - p) :=
  ⟨5521, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5381 : ∃ p : ℕ, p.Prime ∧ 5381 < p ∧ p < 2 * 5381 ∧ Nat.Prime (5381 ^ 2 - 5381 + p) ∧ Nat.Prime (5381 ^ 2 + 5381 - p) :=
  ⟨6899, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5382 : ∃ p : ℕ, p.Prime ∧ 5382 < p ∧ p < 2 * 5382 ∧ Nat.Prime (5382 ^ 2 - 5382 + p) ∧ Nat.Prime (5382 ^ 2 + 5382 - p) :=
  ⟨5569, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5383 : ∃ p : ℕ, p.Prime ∧ 5383 < p ∧ p < 2 * 5383 ∧ Nat.Prime (5383 ^ 2 - 5383 + p) ∧ Nat.Prime (5383 ^ 2 + 5383 - p) :=
  ⟨5413, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5384 : ∃ p : ℕ, p.Prime ∧ 5384 < p ∧ p < 2 * 5384 ∧ Nat.Prime (5384 ^ 2 - 5384 + p) ∧ Nat.Prime (5384 ^ 2 + 5384 - p) :=
  ⟨5417, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5385 : ∃ p : ℕ, p.Prime ∧ 5385 < p ∧ p < 2 * 5385 ∧ Nat.Prime (5385 ^ 2 - 5385 + p) ∧ Nat.Prime (5385 ^ 2 + 5385 - p) :=
  ⟨5881, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5386 : ∃ p : ℕ, p.Prime ∧ 5386 < p ∧ p < 2 * 5386 ∧ Nat.Prime (5386 ^ 2 - 5386 + p) ∧ Nat.Prime (5386 ^ 2 + 5386 - p) :=
  ⟨5431, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5387 : ∃ p : ℕ, p.Prime ∧ 5387 < p ∧ p < 2 * 5387 ∧ Nat.Prime (5387 ^ 2 - 5387 + p) ∧ Nat.Prime (5387 ^ 2 + 5387 - p) :=
  ⟨5507, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5388 : ∃ p : ℕ, p.Prime ∧ 5388 < p ∧ p < 2 * 5388 ∧ Nat.Prime (5388 ^ 2 - 5388 + p) ∧ Nat.Prime (5388 ^ 2 + 5388 - p) :=
  ⟨6793, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5389 : ∃ p : ℕ, p.Prime ∧ 5389 < p ∧ p < 2 * 5389 ∧ Nat.Prime (5389 ^ 2 - 5389 + p) ∧ Nat.Prime (5389 ^ 2 + 5389 - p) :=
  ⟨5749, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5390 : ∃ p : ℕ, p.Prime ∧ 5390 < p ∧ p < 2 * 5390 ∧ Nat.Prime (5390 ^ 2 - 5390 + p) ∧ Nat.Prime (5390 ^ 2 + 5390 - p) :=
  ⟨5741, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5391 : ∃ p : ℕ, p.Prime ∧ 5391 < p ∧ p < 2 * 5391 ∧ Nat.Prime (5391 ^ 2 - 5391 + p) ∧ Nat.Prime (5391 ^ 2 + 5391 - p) :=
  ⟨5519, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5392 : ∃ p : ℕ, p.Prime ∧ 5392 < p ∧ p < 2 * 5392 ∧ Nat.Prime (5392 ^ 2 - 5392 + p) ∧ Nat.Prime (5392 ^ 2 + 5392 - p) :=
  ⟨5527, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5393 : ∃ p : ℕ, p.Prime ∧ 5393 < p ∧ p < 2 * 5393 ∧ Nat.Prime (5393 ^ 2 - 5393 + p) ∧ Nat.Prime (5393 ^ 2 + 5393 - p) :=
  ⟨5861, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5394 : ∃ p : ℕ, p.Prime ∧ 5394 < p ∧ p < 2 * 5394 ∧ Nat.Prime (5394 ^ 2 - 5394 + p) ∧ Nat.Prime (5394 ^ 2 + 5394 - p) :=
  ⟨5479, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5395 : ∃ p : ℕ, p.Prime ∧ 5395 < p ∧ p < 2 * 5395 ∧ Nat.Prime (5395 ^ 2 - 5395 + p) ∧ Nat.Prime (5395 ^ 2 + 5395 - p) :=
  ⟨5521, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5396 : ∃ p : ℕ, p.Prime ∧ 5396 < p ∧ p < 2 * 5396 ∧ Nat.Prime (5396 ^ 2 - 5396 + p) ∧ Nat.Prime (5396 ^ 2 + 5396 - p) :=
  ⟨5441, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5397 : ∃ p : ℕ, p.Prime ∧ 5397 < p ∧ p < 2 * 5397 ∧ Nat.Prime (5397 ^ 2 - 5397 + p) ∧ Nat.Prime (5397 ^ 2 + 5397 - p) :=
  ⟨5449, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5398 : ∃ p : ℕ, p.Prime ∧ 5398 < p ∧ p < 2 * 5398 ∧ Nat.Prime (5398 ^ 2 - 5398 + p) ∧ Nat.Prime (5398 ^ 2 + 5398 - p) :=
  ⟨5743, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5399 : ∃ p : ℕ, p.Prime ∧ 5399 < p ∧ p < 2 * 5399 ∧ Nat.Prime (5399 ^ 2 - 5399 + p) ∧ Nat.Prime (5399 ^ 2 + 5399 - p) :=
  ⟨5531, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5400 : ∃ p : ℕ, p.Prime ∧ 5400 < p ∧ p < 2 * 5400 ∧ Nat.Prime (5400 ^ 2 - 5400 + p) ∧ Nat.Prime (5400 ^ 2 + 5400 - p) :=
  ⟨5879, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5401 : ∃ p : ℕ, p.Prime ∧ 5401 < p ∧ p < 2 * 5401 ∧ Nat.Prime (5401 ^ 2 - 5401 + p) ∧ Nat.Prime (5401 ^ 2 + 5401 - p) :=
  ⟨5779, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5402 : ∃ p : ℕ, p.Prime ∧ 5402 < p ∧ p < 2 * 5402 ∧ Nat.Prime (5402 ^ 2 - 5402 + p) ∧ Nat.Prime (5402 ^ 2 + 5402 - p) :=
  ⟨5897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5403 : ∃ p : ℕ, p.Prime ∧ 5403 < p ∧ p < 2 * 5403 ∧ Nat.Prime (5403 ^ 2 - 5403 + p) ∧ Nat.Prime (5403 ^ 2 + 5403 - p) :=
  ⟨5923, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5404 : ∃ p : ℕ, p.Prime ∧ 5404 < p ∧ p < 2 * 5404 ∧ Nat.Prime (5404 ^ 2 - 5404 + p) ∧ Nat.Prime (5404 ^ 2 + 5404 - p) :=
  ⟨5737, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5405 : ∃ p : ℕ, p.Prime ∧ 5405 < p ∧ p < 2 * 5405 ∧ Nat.Prime (5405 ^ 2 - 5405 + p) ∧ Nat.Prime (5405 ^ 2 + 5405 - p) :=
  ⟨5711, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5406 : ∃ p : ℕ, p.Prime ∧ 5406 < p ∧ p < 2 * 5406 ∧ Nat.Prime (5406 ^ 2 - 5406 + p) ∧ Nat.Prime (5406 ^ 2 + 5406 - p) :=
  ⟨5443, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5407 : ∃ p : ℕ, p.Prime ∧ 5407 < p ∧ p < 2 * 5407 ∧ Nat.Prime (5407 ^ 2 - 5407 + p) ∧ Nat.Prime (5407 ^ 2 + 5407 - p) :=
  ⟨5659, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5408 : ∃ p : ℕ, p.Prime ∧ 5408 < p ∧ p < 2 * 5408 ∧ Nat.Prime (5408 ^ 2 - 5408 + p) ∧ Nat.Prime (5408 ^ 2 + 5408 - p) :=
  ⟨5741, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5409 : ∃ p : ℕ, p.Prime ∧ 5409 < p ∧ p < 2 * 5409 ∧ Nat.Prime (5409 ^ 2 - 5409 + p) ∧ Nat.Prime (5409 ^ 2 + 5409 - p) :=
  ⟨5659, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5410 : ∃ p : ℕ, p.Prime ∧ 5410 < p ∧ p < 2 * 5410 ∧ Nat.Prime (5410 ^ 2 - 5410 + p) ∧ Nat.Prime (5410 ^ 2 + 5410 - p) :=
  ⟨5737, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5411 : ∃ p : ℕ, p.Prime ∧ 5411 < p ∧ p < 2 * 5411 ∧ Nat.Prime (5411 ^ 2 - 5411 + p) ∧ Nat.Prime (5411 ^ 2 + 5411 - p) :=
  ⟨6053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5412 : ∃ p : ℕ, p.Prime ∧ 5412 < p ∧ p < 2 * 5412 ∧ Nat.Prime (5412 ^ 2 - 5412 + p) ∧ Nat.Prime (5412 ^ 2 + 5412 - p) :=
  ⟨5449, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5413 : ∃ p : ℕ, p.Prime ∧ 5413 < p ∧ p < 2 * 5413 ∧ Nat.Prime (5413 ^ 2 - 5413 + p) ∧ Nat.Prime (5413 ^ 2 + 5413 - p) :=
  ⟨6451, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5414 : ∃ p : ℕ, p.Prime ∧ 5414 < p ∧ p < 2 * 5414 ∧ Nat.Prime (5414 ^ 2 - 5414 + p) ∧ Nat.Prime (5414 ^ 2 + 5414 - p) :=
  ⟨6101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5415 : ∃ p : ℕ, p.Prime ∧ 5415 < p ∧ p < 2 * 5415 ∧ Nat.Prime (5415 ^ 2 - 5415 + p) ∧ Nat.Prime (5415 ^ 2 + 5415 - p) :=
  ⟨5519, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5416 : ∃ p : ℕ, p.Prime ∧ 5416 < p ∧ p < 2 * 5416 ∧ Nat.Prime (5416 ^ 2 - 5416 + p) ∧ Nat.Prime (5416 ^ 2 + 5416 - p) :=
  ⟨7213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5417 : ∃ p : ℕ, p.Prime ∧ 5417 < p ∧ p < 2 * 5417 ∧ Nat.Prime (5417 ^ 2 - 5417 + p) ∧ Nat.Prime (5417 ^ 2 + 5417 - p) :=
  ⟨5897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5418 : ∃ p : ℕ, p.Prime ∧ 5418 < p ∧ p < 2 * 5418 ∧ Nat.Prime (5418 ^ 2 - 5418 + p) ∧ Nat.Prime (5418 ^ 2 + 5418 - p) :=
  ⟨5483, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5419 : ∃ p : ℕ, p.Prime ∧ 5419 < p ∧ p < 2 * 5419 ∧ Nat.Prime (5419 ^ 2 - 5419 + p) ∧ Nat.Prime (5419 ^ 2 + 5419 - p) :=
  ⟨5647, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5420 : ∃ p : ℕ, p.Prime ∧ 5420 < p ∧ p < 2 * 5420 ∧ Nat.Prime (5420 ^ 2 - 5420 + p) ∧ Nat.Prime (5420 ^ 2 + 5420 - p) :=
  ⟨5441, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5421 : ∃ p : ℕ, p.Prime ∧ 5421 < p ∧ p < 2 * 5421 ∧ Nat.Prime (5421 ^ 2 - 5421 + p) ∧ Nat.Prime (5421 ^ 2 + 5421 - p) :=
  ⟨5669, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5422 : ∃ p : ℕ, p.Prime ∧ 5422 < p ∧ p < 2 * 5422 ∧ Nat.Prime (5422 ^ 2 - 5422 + p) ∧ Nat.Prime (5422 ^ 2 + 5422 - p) :=
  ⟨5437, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5423 : ∃ p : ℕ, p.Prime ∧ 5423 < p ∧ p < 2 * 5423 ∧ Nat.Prime (5423 ^ 2 - 5423 + p) ∧ Nat.Prime (5423 ^ 2 + 5423 - p) :=
  ⟨5501, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5424 : ∃ p : ℕ, p.Prime ∧ 5424 < p ∧ p < 2 * 5424 ∧ Nat.Prime (5424 ^ 2 - 5424 + p) ∧ Nat.Prime (5424 ^ 2 + 5424 - p) :=
  ⟨5669, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5425 : ∃ p : ℕ, p.Prime ∧ 5425 < p ∧ p < 2 * 5425 ∧ Nat.Prime (5425 ^ 2 - 5425 + p) ∧ Nat.Prime (5425 ^ 2 + 5425 - p) :=
  ⟨5437, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5426 : ∃ p : ℕ, p.Prime ∧ 5426 < p ∧ p < 2 * 5426 ∧ Nat.Prime (5426 ^ 2 - 5426 + p) ∧ Nat.Prime (5426 ^ 2 + 5426 - p) :=
  ⟨5981, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5427 : ∃ p : ℕ, p.Prime ∧ 5427 < p ∧ p < 2 * 5427 ∧ Nat.Prime (5427 ^ 2 - 5427 + p) ∧ Nat.Prime (5427 ^ 2 + 5427 - p) :=
  ⟨5519, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5428 : ∃ p : ℕ, p.Prime ∧ 5428 < p ∧ p < 2 * 5428 ∧ Nat.Prime (5428 ^ 2 - 5428 + p) ∧ Nat.Prime (5428 ^ 2 + 5428 - p) :=
  ⟨6373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5429 : ∃ p : ℕ, p.Prime ∧ 5429 < p ∧ p < 2 * 5429 ∧ Nat.Prime (5429 ^ 2 - 5429 + p) ∧ Nat.Prime (5429 ^ 2 + 5429 - p) :=
  ⟨5897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5430 : ∃ p : ℕ, p.Prime ∧ 5430 < p ∧ p < 2 * 5430 ∧ Nat.Prime (5430 ^ 2 - 5430 + p) ∧ Nat.Prime (5430 ^ 2 + 5430 - p) :=
  ⟨5477, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5431 : ∃ p : ℕ, p.Prime ∧ 5431 < p ∧ p < 2 * 5431 ∧ Nat.Prime (5431 ^ 2 - 5431 + p) ∧ Nat.Prime (5431 ^ 2 + 5431 - p) :=
  ⟨5701, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5432 : ∃ p : ℕ, p.Prime ∧ 5432 < p ∧ p < 2 * 5432 ∧ Nat.Prime (5432 ^ 2 - 5432 + p) ∧ Nat.Prime (5432 ^ 2 + 5432 - p) :=
  ⟨6029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5433 : ∃ p : ℕ, p.Prime ∧ 5433 < p ∧ p < 2 * 5433 ∧ Nat.Prime (5433 ^ 2 - 5433 + p) ∧ Nat.Prime (5433 ^ 2 + 5433 - p) :=
  ⟨5521, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5434 : ∃ p : ℕ, p.Prime ∧ 5434 < p ∧ p < 2 * 5434 ∧ Nat.Prime (5434 ^ 2 - 5434 + p) ∧ Nat.Prime (5434 ^ 2 + 5434 - p) :=
  ⟨5569, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5435 : ∃ p : ℕ, p.Prime ∧ 5435 < p ∧ p < 2 * 5435 ∧ Nat.Prime (5435 ^ 2 - 5435 + p) ∧ Nat.Prime (5435 ^ 2 + 5435 - p) :=
  ⟨5483, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5436 : ∃ p : ℕ, p.Prime ∧ 5436 < p ∧ p < 2 * 5436 ∧ Nat.Prime (5436 ^ 2 - 5436 + p) ∧ Nat.Prime (5436 ^ 2 + 5436 - p) :=
  ⟨5689, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5437 : ∃ p : ℕ, p.Prime ∧ 5437 < p ∧ p < 2 * 5437 ∧ Nat.Prime (5437 ^ 2 - 5437 + p) ∧ Nat.Prime (5437 ^ 2 + 5437 - p) :=
  ⟨5689, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5438 : ∃ p : ℕ, p.Prime ∧ 5438 < p ∧ p < 2 * 5438 ∧ Nat.Prime (5438 ^ 2 - 5438 + p) ∧ Nat.Prime (5438 ^ 2 + 5438 - p) :=
  ⟨6101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5439 : ∃ p : ℕ, p.Prime ∧ 5439 < p ∧ p < 2 * 5439 ∧ Nat.Prime (5439 ^ 2 - 5439 + p) ∧ Nat.Prime (5439 ^ 2 + 5439 - p) :=
  ⟨5857, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5440 : ∃ p : ℕ, p.Prime ∧ 5440 < p ∧ p < 2 * 5440 ∧ Nat.Prime (5440 ^ 2 - 5440 + p) ∧ Nat.Prime (5440 ^ 2 + 5440 - p) :=
  ⟨5659, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5441 : ∃ p : ℕ, p.Prime ∧ 5441 < p ∧ p < 2 * 5441 ∧ Nat.Prime (5441 ^ 2 - 5441 + p) ∧ Nat.Prime (5441 ^ 2 + 5441 - p) :=
  ⟨6563, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5442 : ∃ p : ℕ, p.Prime ∧ 5442 < p ∧ p < 2 * 5442 ∧ Nat.Prime (5442 ^ 2 - 5442 + p) ∧ Nat.Prime (5442 ^ 2 + 5442 - p) :=
  ⟨7307, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5443 : ∃ p : ℕ, p.Prime ∧ 5443 < p ∧ p < 2 * 5443 ∧ Nat.Prime (5443 ^ 2 - 5443 + p) ∧ Nat.Prime (5443 ^ 2 + 5443 - p) :=
  ⟨5653, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5444 : ∃ p : ℕ, p.Prime ∧ 5444 < p ∧ p < 2 * 5444 ∧ Nat.Prime (5444 ^ 2 - 5444 + p) ∧ Nat.Prime (5444 ^ 2 + 5444 - p) :=
  ⟨5501, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5445 : ∃ p : ℕ, p.Prime ∧ 5445 < p ∧ p < 2 * 5445 ∧ Nat.Prime (5445 ^ 2 - 5445 + p) ∧ Nat.Prime (5445 ^ 2 + 5445 - p) :=
  ⟨6323, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5446 : ∃ p : ℕ, p.Prime ∧ 5446 < p ∧ p < 2 * 5446 ∧ Nat.Prime (5446 ^ 2 - 5446 + p) ∧ Nat.Prime (5446 ^ 2 + 5446 - p) :=
  ⟨5581, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5447 : ∃ p : ℕ, p.Prime ∧ 5447 < p ∧ p < 2 * 5447 ∧ Nat.Prime (5447 ^ 2 - 5447 + p) ∧ Nat.Prime (5447 ^ 2 + 5447 - p) :=
  ⟨5669, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5448 : ∃ p : ℕ, p.Prime ∧ 5448 < p ∧ p < 2 * 5448 ∧ Nat.Prime (5448 ^ 2 - 5448 + p) ∧ Nat.Prime (5448 ^ 2 + 5448 - p) :=
  ⟨5471, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5449 : ∃ p : ℕ, p.Prime ∧ 5449 < p ∧ p < 2 * 5449 ∧ Nat.Prime (5449 ^ 2 - 5449 + p) ∧ Nat.Prime (5449 ^ 2 + 5449 - p) :=
  ⟨5749, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5450 : ∃ p : ℕ, p.Prime ∧ 5450 < p ∧ p < 2 * 5450 ∧ Nat.Prime (5450 ^ 2 - 5450 + p) ∧ Nat.Prime (5450 ^ 2 + 5450 - p) :=
  ⟨6263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5451 : ∃ p : ℕ, p.Prime ∧ 5451 < p ∧ p < 2 * 5451 ∧ Nat.Prime (5451 ^ 2 - 5451 + p) ∧ Nat.Prime (5451 ^ 2 + 5451 - p) :=
  ⟨5639, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5452 : ∃ p : ℕ, p.Prime ∧ 5452 < p ∧ p < 2 * 5452 ∧ Nat.Prime (5452 ^ 2 - 5452 + p) ∧ Nat.Prime (5452 ^ 2 + 5452 - p) :=
  ⟨5569, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5453 : ∃ p : ℕ, p.Prime ∧ 5453 < p ∧ p < 2 * 5453 ∧ Nat.Prime (5453 ^ 2 - 5453 + p) ∧ Nat.Prime (5453 ^ 2 + 5453 - p) :=
  ⟨5531, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5454 : ∃ p : ℕ, p.Prime ∧ 5454 < p ∧ p < 2 * 5454 ∧ Nat.Prime (5454 ^ 2 - 5454 + p) ∧ Nat.Prime (5454 ^ 2 + 5454 - p) :=
  ⟨5471, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5455 : ∃ p : ℕ, p.Prime ∧ 5455 < p ∧ p < 2 * 5455 ∧ Nat.Prime (5455 ^ 2 - 5455 + p) ∧ Nat.Prime (5455 ^ 2 + 5455 - p) :=
  ⟨5821, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5456 : ∃ p : ℕ, p.Prime ∧ 5456 < p ∧ p < 2 * 5456 ∧ Nat.Prime (5456 ^ 2 - 5456 + p) ∧ Nat.Prime (5456 ^ 2 + 5456 - p) :=
  ⟨6899, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5457 : ∃ p : ℕ, p.Prime ∧ 5457 < p ∧ p < 2 * 5457 ∧ Nat.Prime (5457 ^ 2 - 5457 + p) ∧ Nat.Prime (5457 ^ 2 + 5457 - p) :=
  ⟨5657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5458 : ∃ p : ℕ, p.Prime ∧ 5458 < p ∧ p < 2 * 5458 ∧ Nat.Prime (5458 ^ 2 - 5458 + p) ∧ Nat.Prime (5458 ^ 2 + 5458 - p) :=
  ⟨5821, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5459 : ∃ p : ℕ, p.Prime ∧ 5459 < p ∧ p < 2 * 5459 ∧ Nat.Prime (5459 ^ 2 - 5459 + p) ∧ Nat.Prime (5459 ^ 2 + 5459 - p) :=
  ⟨5639, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5460 : ∃ p : ℕ, p.Prime ∧ 5460 < p ∧ p < 2 * 5460 ∧ Nat.Prime (5460 ^ 2 - 5460 + p) ∧ Nat.Prime (5460 ^ 2 + 5460 - p) :=
  ⟨5479, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5461 : ∃ p : ℕ, p.Prime ∧ 5461 < p ∧ p < 2 * 5461 ∧ Nat.Prime (5461 ^ 2 - 5461 + p) ∧ Nat.Prime (5461 ^ 2 + 5461 - p) :=
  ⟨5743, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5462 : ∃ p : ℕ, p.Prime ∧ 5462 < p ∧ p < 2 * 5462 ∧ Nat.Prime (5462 ^ 2 - 5462 + p) ∧ Nat.Prime (5462 ^ 2 + 5462 - p) :=
  ⟨5477, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5463 : ∃ p : ℕ, p.Prime ∧ 5463 < p ∧ p < 2 * 5463 ∧ Nat.Prime (5463 ^ 2 - 5463 + p) ∧ Nat.Prime (5463 ^ 2 + 5463 - p) :=
  ⟨5471, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5464 : ∃ p : ℕ, p.Prime ∧ 5464 < p ∧ p < 2 * 5464 ∧ Nat.Prime (5464 ^ 2 - 5464 + p) ∧ Nat.Prime (5464 ^ 2 + 5464 - p) :=
  ⟨5659, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5465 : ∃ p : ℕ, p.Prime ∧ 5465 < p ∧ p < 2 * 5465 ∧ Nat.Prime (5465 ^ 2 - 5465 + p) ∧ Nat.Prime (5465 ^ 2 + 5465 - p) :=
  ⟨5471, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5466 : ∃ p : ℕ, p.Prime ∧ 5466 < p ∧ p < 2 * 5466 ∧ Nat.Prime (5466 ^ 2 - 5466 + p) ∧ Nat.Prime (5466 ^ 2 + 5466 - p) :=
  ⟨5501, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5467 : ∃ p : ℕ, p.Prime ∧ 5467 < p ∧ p < 2 * 5467 ∧ Nat.Prime (5467 ^ 2 - 5467 + p) ∧ Nat.Prime (5467 ^ 2 + 5467 - p) :=
  ⟨7039, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5468 : ∃ p : ℕ, p.Prime ∧ 5468 < p ∧ p < 2 * 5468 ∧ Nat.Prime (5468 ^ 2 - 5468 + p) ∧ Nat.Prime (5468 ^ 2 + 5468 - p) :=
  ⟨5801, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5469 : ∃ p : ℕ, p.Prime ∧ 5469 < p ∧ p < 2 * 5469 ∧ Nat.Prime (5469 ^ 2 - 5469 + p) ∧ Nat.Prime (5469 ^ 2 + 5469 - p) :=
  ⟨5527, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5470 : ∃ p : ℕ, p.Prime ∧ 5470 < p ∧ p < 2 * 5470 ∧ Nat.Prime (5470 ^ 2 - 5470 + p) ∧ Nat.Prime (5470 ^ 2 + 5470 - p) :=
  ⟨5701, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5471 : ∃ p : ℕ, p.Prime ∧ 5471 < p ∧ p < 2 * 5471 ∧ Nat.Prime (5471 ^ 2 - 5471 + p) ∧ Nat.Prime (5471 ^ 2 + 5471 - p) :=
  ⟨5573, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5472 : ∃ p : ℕ, p.Prime ∧ 5472 < p ∧ p < 2 * 5472 ∧ Nat.Prime (5472 ^ 2 - 5472 + p) ∧ Nat.Prime (5472 ^ 2 + 5472 - p) :=
  ⟨5647, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5473 : ∃ p : ℕ, p.Prime ∧ 5473 < p ∧ p < 2 * 5473 ∧ Nat.Prime (5473 ^ 2 - 5473 + p) ∧ Nat.Prime (5473 ^ 2 + 5473 - p) :=
  ⟨6121, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5474 : ∃ p : ℕ, p.Prime ∧ 5474 < p ∧ p < 2 * 5474 ∧ Nat.Prime (5474 ^ 2 - 5474 + p) ∧ Nat.Prime (5474 ^ 2 + 5474 - p) :=
  ⟨7457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5475 : ∃ p : ℕ, p.Prime ∧ 5475 < p ∧ p < 2 * 5475 ∧ Nat.Prime (5475 ^ 2 - 5475 + p) ∧ Nat.Prime (5475 ^ 2 + 5475 - p) :=
  ⟨5507, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5476 : ∃ p : ℕ, p.Prime ∧ 5476 < p ∧ p < 2 * 5476 ∧ Nat.Prime (5476 ^ 2 - 5476 + p) ∧ Nat.Prime (5476 ^ 2 + 5476 - p) :=
  ⟨5881, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5477 : ∃ p : ℕ, p.Prime ∧ 5477 < p ∧ p < 2 * 5477 ∧ Nat.Prime (5477 ^ 2 - 5477 + p) ∧ Nat.Prime (5477 ^ 2 + 5477 - p) :=
  ⟨6359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5478 : ∃ p : ℕ, p.Prime ∧ 5478 < p ∧ p < 2 * 5478 ∧ Nat.Prime (5478 ^ 2 - 5478 + p) ∧ Nat.Prime (5478 ^ 2 + 5478 - p) :=
  ⟨5813, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5479 : ∃ p : ℕ, p.Prime ∧ 5479 < p ∧ p < 2 * 5479 ∧ Nat.Prime (5479 ^ 2 - 5479 + p) ∧ Nat.Prime (5479 ^ 2 + 5479 - p) :=
  ⟨5701, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5480 : ∃ p : ℕ, p.Prime ∧ 5480 < p ∧ p < 2 * 5480 ∧ Nat.Prime (5480 ^ 2 - 5480 + p) ∧ Nat.Prime (5480 ^ 2 + 5480 - p) :=
  ⟨5813, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5481 : ∃ p : ℕ, p.Prime ∧ 5481 < p ∧ p < 2 * 5481 ∧ Nat.Prime (5481 ^ 2 - 5481 + p) ∧ Nat.Prime (5481 ^ 2 + 5481 - p) :=
  ⟨5531, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5482 : ∃ p : ℕ, p.Prime ∧ 5482 < p ∧ p < 2 * 5482 ∧ Nat.Prime (5482 ^ 2 - 5482 + p) ∧ Nat.Prime (5482 ^ 2 + 5482 - p) :=
  ⟨7417, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5483 : ∃ p : ℕ, p.Prime ∧ 5483 < p ∧ p < 2 * 5483 ∧ Nat.Prime (5483 ^ 2 - 5483 + p) ∧ Nat.Prime (5483 ^ 2 + 5483 - p) :=
  ⟨6353, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5484 : ∃ p : ℕ, p.Prime ∧ 5484 < p ∧ p < 2 * 5484 ∧ Nat.Prime (5484 ^ 2 - 5484 + p) ∧ Nat.Prime (5484 ^ 2 + 5484 - p) :=
  ⟨5749, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5485 : ∃ p : ℕ, p.Prime ∧ 5485 < p ∧ p < 2 * 5485 ∧ Nat.Prime (5485 ^ 2 - 5485 + p) ∧ Nat.Prime (5485 ^ 2 + 5485 - p) :=
  ⟨5569, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5486 : ∃ p : ℕ, p.Prime ∧ 5486 < p ∧ p < 2 * 5486 ∧ Nat.Prime (5486 ^ 2 - 5486 + p) ∧ Nat.Prime (5486 ^ 2 + 5486 - p) :=
  ⟨5669, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5487 : ∃ p : ℕ, p.Prime ∧ 5487 < p ∧ p < 2 * 5487 ∧ Nat.Prime (5487 ^ 2 - 5487 + p) ∧ Nat.Prime (5487 ^ 2 + 5487 - p) :=
  ⟨5749, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5488 : ∃ p : ℕ, p.Prime ∧ 5488 < p ∧ p < 2 * 5488 ∧ Nat.Prime (5488 ^ 2 - 5488 + p) ∧ Nat.Prime (5488 ^ 2 + 5488 - p) :=
  ⟨6133, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5489 : ∃ p : ℕ, p.Prime ∧ 5489 < p ∧ p < 2 * 5489 ∧ Nat.Prime (5489 ^ 2 - 5489 + p) ∧ Nat.Prime (5489 ^ 2 + 5489 - p) :=
  ⟨5501, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5490 : ∃ p : ℕ, p.Prime ∧ 5490 < p ∧ p < 2 * 5490 ∧ Nat.Prime (5490 ^ 2 - 5490 + p) ∧ Nat.Prime (5490 ^ 2 + 5490 - p) :=
  ⟨5531, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5491 : ∃ p : ℕ, p.Prime ∧ 5491 < p ∧ p < 2 * 5491 ∧ Nat.Prime (5491 ^ 2 - 5491 + p) ∧ Nat.Prime (5491 ^ 2 + 5491 - p) :=
  ⟨5653, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5492 : ∃ p : ℕ, p.Prime ∧ 5492 < p ∧ p < 2 * 5492 ∧ Nat.Prime (5492 ^ 2 - 5492 + p) ∧ Nat.Prime (5492 ^ 2 + 5492 - p) :=
  ⟨6389, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5493 : ∃ p : ℕ, p.Prime ∧ 5493 < p ∧ p < 2 * 5493 ∧ Nat.Prime (5493 ^ 2 - 5493 + p) ∧ Nat.Prime (5493 ^ 2 + 5493 - p) :=
  ⟨6163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5494 : ∃ p : ℕ, p.Prime ∧ 5494 < p ∧ p < 2 * 5494 ∧ Nat.Prime (5494 ^ 2 - 5494 + p) ∧ Nat.Prime (5494 ^ 2 + 5494 - p) :=
  ⟨5581, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5495 : ∃ p : ℕ, p.Prime ∧ 5495 < p ∧ p < 2 * 5495 ∧ Nat.Prime (5495 ^ 2 - 5495 + p) ∧ Nat.Prime (5495 ^ 2 + 5495 - p) :=
  ⟨5507, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5496 : ∃ p : ℕ, p.Prime ∧ 5496 < p ∧ p < 2 * 5496 ∧ Nat.Prime (5496 ^ 2 - 5496 + p) ∧ Nat.Prime (5496 ^ 2 + 5496 - p) :=
  ⟨5741, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5497 : ∃ p : ℕ, p.Prime ∧ 5497 < p ∧ p < 2 * 5497 ∧ Nat.Prime (5497 ^ 2 - 5497 + p) ∧ Nat.Prime (5497 ^ 2 + 5497 - p) :=
  ⟨5569, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5498 : ∃ p : ℕ, p.Prime ∧ 5498 < p ∧ p < 2 * 5498 ∧ Nat.Prime (5498 ^ 2 - 5498 + p) ∧ Nat.Prime (5498 ^ 2 + 5498 - p) :=
  ⟨5693, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5499 : ∃ p : ℕ, p.Prime ∧ 5499 < p ∧ p < 2 * 5499 ∧ Nat.Prime (5499 ^ 2 - 5499 + p) ∧ Nat.Prime (5499 ^ 2 + 5499 - p) :=
  ⟨5717, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5500 : ∃ p : ℕ, p.Prime ∧ 5500 < p ∧ p < 2 * 5500 ∧ Nat.Prime (5500 ^ 2 - 5500 + p) ∧ Nat.Prime (5500 ^ 2 + 5500 - p) :=
  ⟨5563, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_5351_5375 (n : ℕ) (hlo : 5351 ≤ n) (hhi : n ≤ 5375) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ Nat.Prime (n ^ 2 - n + p) ∧ Nat.Prime (n ^ 2 + n - p) := by
  interval_cases n
  · exact exists_5351
  · exact exists_5352
  · exact exists_5353
  · exact exists_5354
  · exact exists_5355
  · exact exists_5356
  · exact exists_5357
  · exact exists_5358
  · exact exists_5359
  · exact exists_5360
  · exact exists_5361
  · exact exists_5362
  · exact exists_5363
  · exact exists_5364
  · exact exists_5365
  · exact exists_5366
  · exact exists_5367
  · exact exists_5368
  · exact exists_5369
  · exact exists_5370
  · exact exists_5371
  · exact exists_5372
  · exact exists_5373
  · exact exists_5374
  · exact exists_5375
private theorem block_5376_5400 (n : ℕ) (hlo : 5376 ≤ n) (hhi : n ≤ 5400) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ Nat.Prime (n ^ 2 - n + p) ∧ Nat.Prime (n ^ 2 + n - p) := by
  interval_cases n
  · exact exists_5376
  · exact exists_5377
  · exact exists_5378
  · exact exists_5379
  · exact exists_5380
  · exact exists_5381
  · exact exists_5382
  · exact exists_5383
  · exact exists_5384
  · exact exists_5385
  · exact exists_5386
  · exact exists_5387
  · exact exists_5388
  · exact exists_5389
  · exact exists_5390
  · exact exists_5391
  · exact exists_5392
  · exact exists_5393
  · exact exists_5394
  · exact exists_5395
  · exact exists_5396
  · exact exists_5397
  · exact exists_5398
  · exact exists_5399
  · exact exists_5400
private theorem block_5401_5425 (n : ℕ) (hlo : 5401 ≤ n) (hhi : n ≤ 5425) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ Nat.Prime (n ^ 2 - n + p) ∧ Nat.Prime (n ^ 2 + n - p) := by
  interval_cases n
  · exact exists_5401
  · exact exists_5402
  · exact exists_5403
  · exact exists_5404
  · exact exists_5405
  · exact exists_5406
  · exact exists_5407
  · exact exists_5408
  · exact exists_5409
  · exact exists_5410
  · exact exists_5411
  · exact exists_5412
  · exact exists_5413
  · exact exists_5414
  · exact exists_5415
  · exact exists_5416
  · exact exists_5417
  · exact exists_5418
  · exact exists_5419
  · exact exists_5420
  · exact exists_5421
  · exact exists_5422
  · exact exists_5423
  · exact exists_5424
  · exact exists_5425
private theorem block_5426_5450 (n : ℕ) (hlo : 5426 ≤ n) (hhi : n ≤ 5450) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ Nat.Prime (n ^ 2 - n + p) ∧ Nat.Prime (n ^ 2 + n - p) := by
  interval_cases n
  · exact exists_5426
  · exact exists_5427
  · exact exists_5428
  · exact exists_5429
  · exact exists_5430
  · exact exists_5431
  · exact exists_5432
  · exact exists_5433
  · exact exists_5434
  · exact exists_5435
  · exact exists_5436
  · exact exists_5437
  · exact exists_5438
  · exact exists_5439
  · exact exists_5440
  · exact exists_5441
  · exact exists_5442
  · exact exists_5443
  · exact exists_5444
  · exact exists_5445
  · exact exists_5446
  · exact exists_5447
  · exact exists_5448
  · exact exists_5449
  · exact exists_5450
private theorem block_5451_5475 (n : ℕ) (hlo : 5451 ≤ n) (hhi : n ≤ 5475) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ Nat.Prime (n ^ 2 - n + p) ∧ Nat.Prime (n ^ 2 + n - p) := by
  interval_cases n
  · exact exists_5451
  · exact exists_5452
  · exact exists_5453
  · exact exists_5454
  · exact exists_5455
  · exact exists_5456
  · exact exists_5457
  · exact exists_5458
  · exact exists_5459
  · exact exists_5460
  · exact exists_5461
  · exact exists_5462
  · exact exists_5463
  · exact exists_5464
  · exact exists_5465
  · exact exists_5466
  · exact exists_5467
  · exact exists_5468
  · exact exists_5469
  · exact exists_5470
  · exact exists_5471
  · exact exists_5472
  · exact exists_5473
  · exact exists_5474
  · exact exists_5475
private theorem block_5476_5500 (n : ℕ) (hlo : 5476 ≤ n) (hhi : n ≤ 5500) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ Nat.Prime (n ^ 2 - n + p) ∧ Nat.Prime (n ^ 2 + n - p) := by
  interval_cases n
  · exact exists_5476
  · exact exists_5477
  · exact exists_5478
  · exact exists_5479
  · exact exists_5480
  · exact exists_5481
  · exact exists_5482
  · exact exists_5483
  · exact exists_5484
  · exact exists_5485
  · exact exists_5486
  · exact exists_5487
  · exact exists_5488
  · exact exists_5489
  · exact exists_5490
  · exact exists_5491
  · exact exists_5492
  · exact exists_5493
  · exact exists_5494
  · exact exists_5495
  · exact exists_5496
  · exact exists_5497
  · exact exists_5498
  · exact exists_5499
  · exact exists_5500

private theorem of_range (n : ℕ) (hlo : 5351 ≤ n) (hN : n ≤ 5500) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ Nat.Prime (n ^ 2 - n + p) ∧ Nat.Prime (n ^ 2 + n - p) := by
  rcases Nat.lt_or_ge n 5376 with h5376 | h5376
  · exact block_5351_5375 n hlo (Nat.lt_succ_iff.mp h5376)
  rcases Nat.lt_or_ge n 5401 with h5401 | h5401
  · exact block_5376_5400 n h5376 (Nat.lt_succ_iff.mp h5401)
  rcases Nat.lt_or_ge n 5426 with h5426 | h5426
  · exact block_5401_5425 n h5401 (Nat.lt_succ_iff.mp h5426)
  rcases Nat.lt_or_ge n 5451 with h5451 | h5451
  · exact block_5426_5450 n h5426 (Nat.lt_succ_iff.mp h5451)
  rcases Nat.lt_or_ge n 5476 with h5476 | h5476
  · exact block_5451_5475 n h5451 (Nat.lt_succ_iff.mp h5476)
  exact block_5476_5500 n h5476 hN

def H1 : Prop := ∀ n : ℕ, 5350 < n → n ≤ 5500 → ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ Nat.Prime (n ^ 2 - n + p) ∧ Nat.Prime (n ^ 2 + n - p)

def H2 : Prop := ∀ n : ℕ, 5500 < n → ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧ Nat.Prime (n ^ 2 - n + p) ∧ Nat.Prime (n ^ 2 + n - p)

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 5351 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_OeisA219023_conjecture_2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 5500
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_OeisA219023_conjecture_2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
