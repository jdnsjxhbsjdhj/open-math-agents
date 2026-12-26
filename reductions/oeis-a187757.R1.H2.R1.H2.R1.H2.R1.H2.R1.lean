import OMAReductions.R_oeis_a187757_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a187757.R1.H2.R1.H2.R1.H2.R1 at n = 4450 (cases in [4301, 4450]). -/

namespace OMA.R_oeis_a187757_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_4301 (h1 : 1 < 4301) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4301 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨38, 4263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4302 (h1 : 1 < 4302) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4302 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨95, 4207, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4303 (h1 : 1 < 4303) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4303 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 4293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4304 (h1 : 1 < 4304) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4304 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨87, 4217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4305 (h1 : 1 < 4305) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4305 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨12, 4293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4306 (h1 : 1 < 4306) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4306 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨33, 4273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4307 (h1 : 1 < 4307) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4307 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨100, 4207, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4308 (h1 : 1 < 4308) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4308 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨45, 4263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4309 (h1 : 1 < 4309) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4309 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨137, 4172, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4310 (h1 : 1 < 4310) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4310 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨17, 4293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4311 (h1 : 1 < 4311) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4311 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨18, 4293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4312 (h1 : 1 < 4312) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4312 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨70, 4242, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4313 (h1 : 1 < 4313) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4313 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨40, 4273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4314 (h1 : 1 < 4314) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4314 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨58, 4256, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4315 (h1 : 1 < 4315) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4315 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨52, 4263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4316 (h1 : 1 < 4316) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4316 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨23, 4293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4317 (h1 : 1 < 4317) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4317 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨100, 4217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4318 (h1 : 1 < 4318) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4318 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 4293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4319 (h1 : 1 < 4319) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4319 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨77, 4242, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4320 (h1 : 1 < 4320) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4320 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨47, 4273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4321 (h1 : 1 < 4321) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4321 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨58, 4263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4322 (h1 : 1 < 4322) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4322 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨385, 3937, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4323 (h1 : 1 < 4323) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4323 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨30, 4293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4324 (h1 : 1 < 4324) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4324 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4323, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4325 (h1 : 1 < 4325) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4325 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4323, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4326 (h1 : 1 < 4326) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4326 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 4323, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4327 (h1 : 1 < 4327) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4327 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨110, 4217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4328 (h1 : 1 < 4328) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4328 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 4323, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4329 (h1 : 1 < 4329) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4329 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨87, 4242, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4330 (h1 : 1 < 4330) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4330 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 4323, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4331 (h1 : 1 < 4331) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4331 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨38, 4293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4332 (h1 : 1 < 4332) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4332 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨205, 4127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4333 (h1 : 1 < 4333) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4333 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 4323, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4334 (h1 : 1 < 4334) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4334 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4335 (h1 : 1 < 4335) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4335 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4336 (h1 : 1 < 4336) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4336 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 4333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4337 (h1 : 1 < 4337) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4337 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4336, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4338 (h1 : 1 < 4338) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4338 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4336, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4339 (h1 : 1 < 4339) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4339 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 4336, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4340 (h1 : 1 < 4340) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4340 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 4333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4341 (h1 : 1 < 4341) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4341 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 4336, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4342 (h1 : 1 < 4342) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4342 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨100, 4242, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4343 (h1 : 1 < 4343) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4343 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 4336, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4344 (h1 : 1 < 4344) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4344 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨137, 4207, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4345 (h1 : 1 < 4345) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4345 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨12, 4333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4346 (h1 : 1 < 4346) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4346 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 4336, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4347 (h1 : 1 < 4347) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4347 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨175, 4172, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4348 (h1 : 1 < 4348) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4348 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨12, 4336, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4349 (h1 : 1 < 4349) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4349 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨107, 4242, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4350 (h1 : 1 < 4350) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4350 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨17, 4333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4351 (h1 : 1 < 4351) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4351 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨18, 4333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4352 (h1 : 1 < 4352) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4352 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4353 (h1 : 1 < 4353) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4353 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4354 (h1 : 1 < 4354) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4354 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 4351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4355 (h1 : 1 < 4355) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4355 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨32, 4323, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4356 (h1 : 1 < 4356) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4356 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 4351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4357 (h1 : 1 < 4357) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4357 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨560, 3797, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4358 (h1 : 1 < 4358) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4358 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 4351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4359 (h1 : 1 < 4359) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4359 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨23, 4336, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4360 (h1 : 1 < 4360) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4360 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨87, 4273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4361 (h1 : 1 < 4361) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4361 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 4351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4362 (h1 : 1 < 4362) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4362 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨425, 3937, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4363 (h1 : 1 < 4363) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4363 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨12, 4351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4364 (h1 : 1 < 4364) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4364 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨147, 4217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4365 (h1 : 1 < 4365) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4365 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨32, 4333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4366 (h1 : 1 < 4366) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4366 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨30, 4336, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4367 (h1 : 1 < 4367) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4367 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨655, 3712, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4368 (h1 : 1 < 4368) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4368 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨17, 4351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4369 (h1 : 1 < 4369) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4369 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨18, 4351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4370 (h1 : 1 < 4370) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4370 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨47, 4323, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4371 (h1 : 1 < 4371) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4371 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨38, 4333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4372 (h1 : 1 < 4372) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4372 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨355, 4017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4373 (h1 : 1 < 4373) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4373 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨40, 4333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4374 (h1 : 1 < 4374) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4374 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨23, 4351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4375 (h1 : 1 < 4375) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4375 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨52, 4323, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4376 (h1 : 1 < 4376) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4376 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 4351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4377 (h1 : 1 < 4377) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4377 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨135, 4242, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4378 (h1 : 1 < 4378) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4378 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4377, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4379 (h1 : 1 < 4379) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4379 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4377, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4380 (h1 : 1 < 4380) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4380 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 4377, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4381 (h1 : 1 < 4381) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4381 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨30, 4351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4382 (h1 : 1 < 4382) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4382 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 4377, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4383 (h1 : 1 < 4383) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4383 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4382, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4384 (h1 : 1 < 4384) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4384 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4382, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4385 (h1 : 1 < 4385) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4385 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 4382, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4386 (h1 : 1 < 4386) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4386 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨313, 4073, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4387 (h1 : 1 < 4387) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4387 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4386, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4388 (h1 : 1 < 4388) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4388 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4386, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4389 (h1 : 1 < 4389) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4389 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 4386, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4390 (h1 : 1 < 4390) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4390 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨312, 4078, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4391 (h1 : 1 < 4391) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4391 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 4386, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4392 (h1 : 1 < 4392) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4392 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 4382, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4393 (h1 : 1 < 4393) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4393 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 4386, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4394 (h1 : 1 < 4394) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4394 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨12, 4382, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4395 (h1 : 1 < 4395) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4395 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨18, 4377, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4396 (h1 : 1 < 4396) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4396 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 4386, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4397 (h1 : 1 < 4397) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4397 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨270, 4127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4398 (h1 : 1 < 4398) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4398 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨12, 4386, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4399 (h1 : 1 < 4399) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4399 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨17, 4382, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4400 (h1 : 1 < 4400) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4400 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨18, 4382, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4401 (h1 : 1 < 4401) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4401 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨138, 4263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4402 (h1 : 1 < 4402) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4402 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 4377, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4403 (h1 : 1 < 4403) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4403 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨17, 4386, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4404 (h1 : 1 < 4404) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4404 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨18, 4386, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4405 (h1 : 1 < 4405) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4405 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨23, 4382, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4406 (h1 : 1 < 4406) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4406 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨70, 4336, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4407 (h1 : 1 < 4407) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4407 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 4382, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4408 (h1 : 1 < 4408) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4408 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨72, 4336, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4409 (h1 : 1 < 4409) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4409 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨23, 4386, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4410 (h1 : 1 < 4410) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4410 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨33, 4377, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4411 (h1 : 1 < 4411) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4411 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 4386, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4412 (h1 : 1 < 4412) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4412 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨30, 4382, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4413 (h1 : 1 < 4413) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4413 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨77, 4336, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4414 (h1 : 1 < 4414) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4414 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨32, 4382, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4415 (h1 : 1 < 4415) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4415 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨33, 4382, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4416 (h1 : 1 < 4416) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4416 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨30, 4386, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4417 (h1 : 1 < 4417) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4417 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4416, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4418 (h1 : 1 < 4418) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4418 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4416, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4419 (h1 : 1 < 4419) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4419 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 4416, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4420 (h1 : 1 < 4420) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4420 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨38, 4382, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4421 (h1 : 1 < 4421) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4421 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 4416, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4422 (h1 : 1 < 4422) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4422 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨40, 4382, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4423 (h1 : 1 < 4423) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4423 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 4416, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4424 (h1 : 1 < 4424) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4424 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨38, 4386, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4425 (h1 : 1 < 4425) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4425 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨298, 4127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4426 (h1 : 1 < 4426) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4426 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 4416, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4427 (h1 : 1 < 4427) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4427 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4426, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4428 (h1 : 1 < 4428) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4428 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4426, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4429 (h1 : 1 < 4429) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4429 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 4426, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4430 (h1 : 1 < 4430) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4430 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨107, 4323, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4431 (h1 : 1 < 4431) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4431 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨5, 4426, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4432 (h1 : 1 < 4432) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4432 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨215, 4217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4433 (h1 : 1 < 4433) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4433 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨7, 4426, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4434 (h1 : 1 < 4434) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4434 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨18, 4416, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4435 (h1 : 1 < 4435) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4435 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨58, 4377, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4436 (h1 : 1 < 4436) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4436 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨10, 4426, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4437 (h1 : 1 < 4437) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4437 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨220, 4217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4438 (h1 : 1 < 4438) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4438 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨12, 4426, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4439 (h1 : 1 < 4439) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4439 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨23, 4416, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4440 (h1 : 1 < 4440) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4440 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨58, 4382, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4441 (h1 : 1 < 4441) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4441 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨25, 4416, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4442 (h1 : 1 < 4442) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4442 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨270, 4172, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4443 (h1 : 1 < 4443) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4443 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨17, 4426, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4444 (h1 : 1 < 4444) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4444 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨18, 4426, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4445 (h1 : 1 < 4445) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4445 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨172, 4273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4446 (h1 : 1 < 4446) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4446 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨30, 4416, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4447 (h1 : 1 < 4447) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4447 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨70, 4377, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4448 (h1 : 1 < 4448) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4448 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨1, 4447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4449 (h1 : 1 < 4449) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4449 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨2, 4447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4450 (h1 : 1 < 4450) : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 4450 ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime :=
  ⟨3, 4447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_4301_4325 (n : ℕ) (hlo : 4301 ≤ n) (hhi : n ≤ 4325) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_4301 h0
  · exact exists_4302 h0
  · exact exists_4303 h0
  · exact exists_4304 h0
  · exact exists_4305 h0
  · exact exists_4306 h0
  · exact exists_4307 h0
  · exact exists_4308 h0
  · exact exists_4309 h0
  · exact exists_4310 h0
  · exact exists_4311 h0
  · exact exists_4312 h0
  · exact exists_4313 h0
  · exact exists_4314 h0
  · exact exists_4315 h0
  · exact exists_4316 h0
  · exact exists_4317 h0
  · exact exists_4318 h0
  · exact exists_4319 h0
  · exact exists_4320 h0
  · exact exists_4321 h0
  · exact exists_4322 h0
  · exact exists_4323 h0
  · exact exists_4324 h0
  · exact exists_4325 h0
private theorem block_4326_4350 (n : ℕ) (hlo : 4326 ≤ n) (hhi : n ≤ 4350) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_4326 h0
  · exact exists_4327 h0
  · exact exists_4328 h0
  · exact exists_4329 h0
  · exact exists_4330 h0
  · exact exists_4331 h0
  · exact exists_4332 h0
  · exact exists_4333 h0
  · exact exists_4334 h0
  · exact exists_4335 h0
  · exact exists_4336 h0
  · exact exists_4337 h0
  · exact exists_4338 h0
  · exact exists_4339 h0
  · exact exists_4340 h0
  · exact exists_4341 h0
  · exact exists_4342 h0
  · exact exists_4343 h0
  · exact exists_4344 h0
  · exact exists_4345 h0
  · exact exists_4346 h0
  · exact exists_4347 h0
  · exact exists_4348 h0
  · exact exists_4349 h0
  · exact exists_4350 h0
private theorem block_4351_4375 (n : ℕ) (hlo : 4351 ≤ n) (hhi : n ≤ 4375) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_4351 h0
  · exact exists_4352 h0
  · exact exists_4353 h0
  · exact exists_4354 h0
  · exact exists_4355 h0
  · exact exists_4356 h0
  · exact exists_4357 h0
  · exact exists_4358 h0
  · exact exists_4359 h0
  · exact exists_4360 h0
  · exact exists_4361 h0
  · exact exists_4362 h0
  · exact exists_4363 h0
  · exact exists_4364 h0
  · exact exists_4365 h0
  · exact exists_4366 h0
  · exact exists_4367 h0
  · exact exists_4368 h0
  · exact exists_4369 h0
  · exact exists_4370 h0
  · exact exists_4371 h0
  · exact exists_4372 h0
  · exact exists_4373 h0
  · exact exists_4374 h0
  · exact exists_4375 h0
private theorem block_4376_4400 (n : ℕ) (hlo : 4376 ≤ n) (hhi : n ≤ 4400) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_4376 h0
  · exact exists_4377 h0
  · exact exists_4378 h0
  · exact exists_4379 h0
  · exact exists_4380 h0
  · exact exists_4381 h0
  · exact exists_4382 h0
  · exact exists_4383 h0
  · exact exists_4384 h0
  · exact exists_4385 h0
  · exact exists_4386 h0
  · exact exists_4387 h0
  · exact exists_4388 h0
  · exact exists_4389 h0
  · exact exists_4390 h0
  · exact exists_4391 h0
  · exact exists_4392 h0
  · exact exists_4393 h0
  · exact exists_4394 h0
  · exact exists_4395 h0
  · exact exists_4396 h0
  · exact exists_4397 h0
  · exact exists_4398 h0
  · exact exists_4399 h0
  · exact exists_4400 h0
private theorem block_4401_4425 (n : ℕ) (hlo : 4401 ≤ n) (hhi : n ≤ 4425) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_4401 h0
  · exact exists_4402 h0
  · exact exists_4403 h0
  · exact exists_4404 h0
  · exact exists_4405 h0
  · exact exists_4406 h0
  · exact exists_4407 h0
  · exact exists_4408 h0
  · exact exists_4409 h0
  · exact exists_4410 h0
  · exact exists_4411 h0
  · exact exists_4412 h0
  · exact exists_4413 h0
  · exact exists_4414 h0
  · exact exists_4415 h0
  · exact exists_4416 h0
  · exact exists_4417 h0
  · exact exists_4418 h0
  · exact exists_4419 h0
  · exact exists_4420 h0
  · exact exists_4421 h0
  · exact exists_4422 h0
  · exact exists_4423 h0
  · exact exists_4424 h0
  · exact exists_4425 h0
private theorem block_4426_4450 (n : ℕ) (hlo : 4426 ≤ n) (hhi : n ≤ 4450) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  interval_cases n
  · exact exists_4426 h0
  · exact exists_4427 h0
  · exact exists_4428 h0
  · exact exists_4429 h0
  · exact exists_4430 h0
  · exact exists_4431 h0
  · exact exists_4432 h0
  · exact exists_4433 h0
  · exact exists_4434 h0
  · exact exists_4435 h0
  · exact exists_4436 h0
  · exact exists_4437 h0
  · exact exists_4438 h0
  · exact exists_4439 h0
  · exact exists_4440 h0
  · exact exists_4441 h0
  · exact exists_4442 h0
  · exact exists_4443 h0
  · exact exists_4444 h0
  · exact exists_4445 h0
  · exact exists_4446 h0
  · exact exists_4447 h0
  · exact exists_4448 h0
  · exact exists_4449 h0
  · exact exists_4450 h0

private theorem of_range (n : ℕ) (hlo : 4301 ≤ n) (hN : n ≤ 4450) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime := by
  rcases Nat.lt_or_ge n 4326 with h4326 | h4326
  · exact block_4301_4325 n hlo (Nat.lt_succ_iff.mp h4326) h0
  rcases Nat.lt_or_ge n 4351 with h4351 | h4351
  · exact block_4326_4350 n h4326 (Nat.lt_succ_iff.mp h4351) h0
  rcases Nat.lt_or_ge n 4376 with h4376 | h4376
  · exact block_4351_4375 n h4351 (Nat.lt_succ_iff.mp h4376) h0
  rcases Nat.lt_or_ge n 4401 with h4401 | h4401
  · exact block_4376_4400 n h4376 (Nat.lt_succ_iff.mp h4401) h0
  rcases Nat.lt_or_ge n 4426 with h4426 | h4426
  · exact block_4401_4425 n h4401 (Nat.lt_succ_iff.mp h4426) h0
  exact block_4426_4450 n h4426 hN h0

def H1 : Prop := ∀ n : ℕ, 4300 < n → n ≤ 4450 → 1 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime

def H2 : Prop := ∀ n : ℕ, 4450 < n → 1 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (6 * x + 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * y + 5).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 4301 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a187757_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 4450
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a187757_R1_H2_R1_H2_R1_H2_R1_H2_R1
