import OMAReductions.R_oeis_a171751_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a171751.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 4420 (cases in [4271, 4420]). -/

namespace OMA.R_oeis_a171751_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_4271 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4271 ∧ (4271 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4272 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4272 ∧ (4272 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4273 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4273 ∧ (4273 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4274 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4274 ∧ (4274 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4275 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4275 ∧ (4275 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4276 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4276 ∧ (4276 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4277 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4277 ∧ (4277 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4278 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4278 ∧ (4278 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4279 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4279 ∧ (4279 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4280 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4280 ∧ (4280 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4281 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4281 ∧ (4281 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4282 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4282 ∧ (4282 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4283 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4283 ∧ (4283 * k + 1).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4284 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4284 ∧ (4284 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4285 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4285 ∧ (4285 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4286 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4286 ∧ (4286 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4287 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4287 ∧ (4287 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4288 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4288 ∧ (4288 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4289 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4289 ∧ (4289 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4290 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4290 ∧ (4290 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4291 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4291 ∧ (4291 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4292 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4292 ∧ (4292 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4293 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4293 ∧ (4293 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4294 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4294 ∧ (4294 * k + 1).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4295 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4295 ∧ (4295 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4296 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4296 ∧ (4296 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4297 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4297 ∧ (4297 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4298 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4298 ∧ (4298 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4299 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4299 ∧ (4299 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4300 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4300 ∧ (4300 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4301 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4301 ∧ (4301 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4302 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4302 ∧ (4302 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4303 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4303 ∧ (4303 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4304 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4304 ∧ (4304 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4305 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4305 ∧ (4305 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4306 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4306 ∧ (4306 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4307 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4307 ∧ (4307 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4308 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4308 ∧ (4308 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4309 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4309 ∧ (4309 * k + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4310 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4310 ∧ (4310 * k + 1).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4311 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4311 ∧ (4311 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4312 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4312 ∧ (4312 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4313 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4313 ∧ (4313 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4314 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4314 ∧ (4314 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4315 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4315 ∧ (4315 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4316 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4316 ∧ (4316 * k + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4317 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4317 ∧ (4317 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4318 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4318 ∧ (4318 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4319 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4319 ∧ (4319 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4320 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4320 ∧ (4320 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4321 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4321 ∧ (4321 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4322 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4322 ∧ (4322 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4323 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4323 ∧ (4323 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4324 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4324 ∧ (4324 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4325 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4325 ∧ (4325 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4326 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4326 ∧ (4326 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4327 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4327 ∧ (4327 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4328 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4328 ∧ (4328 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4329 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4329 ∧ (4329 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4330 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4330 ∧ (4330 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4331 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4331 ∧ (4331 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4332 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4332 ∧ (4332 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4333 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4333 ∧ (4333 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4334 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4334 ∧ (4334 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4335 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4335 ∧ (4335 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4336 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4336 ∧ (4336 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4337 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4337 ∧ (4337 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4338 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4338 ∧ (4338 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4339 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4339 ∧ (4339 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4340 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4340 ∧ (4340 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4341 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4341 ∧ (4341 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4342 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4342 ∧ (4342 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4343 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4343 ∧ (4343 * k + 1).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4344 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4344 ∧ (4344 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4345 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4345 ∧ (4345 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4346 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4346 ∧ (4346 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4347 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4347 ∧ (4347 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4348 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4348 ∧ (4348 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4349 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4349 ∧ (4349 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4350 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4350 ∧ (4350 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4351 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4351 ∧ (4351 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4352 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4352 ∧ (4352 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4353 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4353 ∧ (4353 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4354 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4354 ∧ (4354 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4355 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4355 ∧ (4355 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4356 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4356 ∧ (4356 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4357 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4357 ∧ (4357 * k + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4358 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4358 ∧ (4358 * k + 1).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4359 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4359 ∧ (4359 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4360 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4360 ∧ (4360 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4361 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4361 ∧ (4361 * k + 1).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4362 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4362 ∧ (4362 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4363 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4363 ∧ (4363 * k + 1).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4364 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4364 ∧ (4364 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4365 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4365 ∧ (4365 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4366 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4366 ∧ (4366 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4367 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4367 ∧ (4367 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4368 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4368 ∧ (4368 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4369 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4369 ∧ (4369 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4370 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4370 ∧ (4370 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4371 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4371 ∧ (4371 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4372 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4372 ∧ (4372 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4373 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4373 ∧ (4373 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4374 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4374 ∧ (4374 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4375 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4375 ∧ (4375 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4376 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4376 ∧ (4376 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4377 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4377 ∧ (4377 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4378 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4378 ∧ (4378 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4379 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4379 ∧ (4379 * k + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4380 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4380 ∧ (4380 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4381 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4381 ∧ (4381 * k + 1).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4382 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4382 ∧ (4382 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4383 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4383 ∧ (4383 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4384 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4384 ∧ (4384 * k + 1).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4385 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4385 ∧ (4385 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4386 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4386 ∧ (4386 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4387 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4387 ∧ (4387 * k + 1).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4388 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4388 ∧ (4388 * k + 1).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4389 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4389 ∧ (4389 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4390 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4390 ∧ (4390 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4391 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4391 ∧ (4391 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4392 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4392 ∧ (4392 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4393 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4393 ∧ (4393 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4394 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4394 ∧ (4394 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4395 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4395 ∧ (4395 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4396 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4396 ∧ (4396 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4397 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4397 ∧ (4397 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4398 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4398 ∧ (4398 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4399 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4399 ∧ (4399 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4400 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4400 ∧ (4400 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4401 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4401 ∧ (4401 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4402 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4402 ∧ (4402 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4403 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4403 ∧ (4403 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4404 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4404 ∧ (4404 * k + 1).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4405 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4405 ∧ (4405 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4406 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4406 ∧ (4406 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4407 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4407 ∧ (4407 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4408 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4408 ∧ (4408 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4409 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4409 ∧ (4409 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4410 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4410 ∧ (4410 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4411 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4411 ∧ (4411 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4412 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4412 ∧ (4412 * k + 1).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4413 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4413 ∧ (4413 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4414 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4414 ∧ (4414 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4415 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4415 ∧ (4415 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4416 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4416 ∧ (4416 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4417 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4417 ∧ (4417 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4418 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4418 ∧ (4418 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4419 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4419 ∧ (4419 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4420 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4420 ∧ (4420 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩

private theorem block_4271_4295 (n : ℕ) (hlo : 4271 ≤ n) (hhi : n ≤ 4295) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_4271
  · exact exists_4272
  · exact exists_4273
  · exact exists_4274
  · exact exists_4275
  · exact exists_4276
  · exact exists_4277
  · exact exists_4278
  · exact exists_4279
  · exact exists_4280
  · exact exists_4281
  · exact exists_4282
  · exact exists_4283
  · exact exists_4284
  · exact exists_4285
  · exact exists_4286
  · exact exists_4287
  · exact exists_4288
  · exact exists_4289
  · exact exists_4290
  · exact exists_4291
  · exact exists_4292
  · exact exists_4293
  · exact exists_4294
  · exact exists_4295
private theorem block_4296_4320 (n : ℕ) (hlo : 4296 ≤ n) (hhi : n ≤ 4320) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_4296
  · exact exists_4297
  · exact exists_4298
  · exact exists_4299
  · exact exists_4300
  · exact exists_4301
  · exact exists_4302
  · exact exists_4303
  · exact exists_4304
  · exact exists_4305
  · exact exists_4306
  · exact exists_4307
  · exact exists_4308
  · exact exists_4309
  · exact exists_4310
  · exact exists_4311
  · exact exists_4312
  · exact exists_4313
  · exact exists_4314
  · exact exists_4315
  · exact exists_4316
  · exact exists_4317
  · exact exists_4318
  · exact exists_4319
  · exact exists_4320
private theorem block_4321_4345 (n : ℕ) (hlo : 4321 ≤ n) (hhi : n ≤ 4345) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_4321
  · exact exists_4322
  · exact exists_4323
  · exact exists_4324
  · exact exists_4325
  · exact exists_4326
  · exact exists_4327
  · exact exists_4328
  · exact exists_4329
  · exact exists_4330
  · exact exists_4331
  · exact exists_4332
  · exact exists_4333
  · exact exists_4334
  · exact exists_4335
  · exact exists_4336
  · exact exists_4337
  · exact exists_4338
  · exact exists_4339
  · exact exists_4340
  · exact exists_4341
  · exact exists_4342
  · exact exists_4343
  · exact exists_4344
  · exact exists_4345
private theorem block_4346_4370 (n : ℕ) (hlo : 4346 ≤ n) (hhi : n ≤ 4370) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_4346
  · exact exists_4347
  · exact exists_4348
  · exact exists_4349
  · exact exists_4350
  · exact exists_4351
  · exact exists_4352
  · exact exists_4353
  · exact exists_4354
  · exact exists_4355
  · exact exists_4356
  · exact exists_4357
  · exact exists_4358
  · exact exists_4359
  · exact exists_4360
  · exact exists_4361
  · exact exists_4362
  · exact exists_4363
  · exact exists_4364
  · exact exists_4365
  · exact exists_4366
  · exact exists_4367
  · exact exists_4368
  · exact exists_4369
  · exact exists_4370
private theorem block_4371_4395 (n : ℕ) (hlo : 4371 ≤ n) (hhi : n ≤ 4395) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_4371
  · exact exists_4372
  · exact exists_4373
  · exact exists_4374
  · exact exists_4375
  · exact exists_4376
  · exact exists_4377
  · exact exists_4378
  · exact exists_4379
  · exact exists_4380
  · exact exists_4381
  · exact exists_4382
  · exact exists_4383
  · exact exists_4384
  · exact exists_4385
  · exact exists_4386
  · exact exists_4387
  · exact exists_4388
  · exact exists_4389
  · exact exists_4390
  · exact exists_4391
  · exact exists_4392
  · exact exists_4393
  · exact exists_4394
  · exact exists_4395
private theorem block_4396_4420 (n : ℕ) (hlo : 4396 ≤ n) (hhi : n ≤ 4420) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_4396
  · exact exists_4397
  · exact exists_4398
  · exact exists_4399
  · exact exists_4400
  · exact exists_4401
  · exact exists_4402
  · exact exists_4403
  · exact exists_4404
  · exact exists_4405
  · exact exists_4406
  · exact exists_4407
  · exact exists_4408
  · exact exists_4409
  · exact exists_4410
  · exact exists_4411
  · exact exists_4412
  · exact exists_4413
  · exact exists_4414
  · exact exists_4415
  · exact exists_4416
  · exact exists_4417
  · exact exists_4418
  · exact exists_4419
  · exact exists_4420

private theorem of_range (n : ℕ) (hlo : 4271 ≤ n) (hN : n ≤ 4420) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  rcases Nat.lt_or_ge n 4296 with h4296 | h4296
  · exact block_4271_4295 n hlo (Nat.lt_succ_iff.mp h4296)
  rcases Nat.lt_or_ge n 4321 with h4321 | h4321
  · exact block_4296_4320 n h4296 (Nat.lt_succ_iff.mp h4321)
  rcases Nat.lt_or_ge n 4346 with h4346 | h4346
  · exact block_4321_4345 n h4321 (Nat.lt_succ_iff.mp h4346)
  rcases Nat.lt_or_ge n 4371 with h4371 | h4371
  · exact block_4346_4370 n h4346 (Nat.lt_succ_iff.mp h4371)
  rcases Nat.lt_or_ge n 4396 with h4396 | h4396
  · exact block_4371_4395 n h4371 (Nat.lt_succ_iff.mp h4396)
  exact block_4396_4420 n h4396 hN

def H1 : Prop := ∀ n : ℕ, 4270 < n → n ≤ 4420 → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime

def H2 : Prop := ∀ n : ℕ, 4420 < n → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 4271 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a171751_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 4420
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a171751_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
