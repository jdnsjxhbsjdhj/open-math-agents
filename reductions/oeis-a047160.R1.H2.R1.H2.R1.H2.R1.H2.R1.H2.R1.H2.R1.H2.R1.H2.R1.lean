import OMAReductions.R_oeis_a047160_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a047160.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 4400 (cases in [4251, 4400]). -/

namespace OMA.R_oeis_a047160_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_4251 : ∃ m : ℕ, m ≤ 4251 ∧ (4251 - m).Prime ∧ (4251 + m).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4252 : ∃ m : ℕ, m ≤ 4252 ∧ (4252 - m).Prime ∧ (4252 + m).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4253 : ∃ m : ℕ, m ≤ 4253 ∧ (4253 - m).Prime ∧ (4253 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4254 : ∃ m : ℕ, m ≤ 4254 ∧ (4254 - m).Prime ∧ (4254 + m).Prime :=
  ⟨35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4255 : ∃ m : ℕ, m ≤ 4255 ∧ (4255 - m).Prime ∧ (4255 + m).Prime :=
  ⟨102, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4256 : ∃ m : ℕ, m ≤ 4256 ∧ (4256 - m).Prime ∧ (4256 + m).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4257 : ∃ m : ℕ, m ≤ 4257 ∧ (4257 - m).Prime ∧ (4257 + m).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4258 : ∃ m : ℕ, m ≤ 4258 ∧ (4258 - m).Prime ∧ (4258 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4259 : ∃ m : ℕ, m ≤ 4259 ∧ (4259 - m).Prime ∧ (4259 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4260 : ∃ m : ℕ, m ≤ 4260 ∧ (4260 - m).Prime ∧ (4260 + m).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4261 : ∃ m : ℕ, m ≤ 4261 ∧ (4261 - m).Prime ∧ (4261 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4262 : ∃ m : ℕ, m ≤ 4262 ∧ (4262 - m).Prime ∧ (4262 + m).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4263 : ∃ m : ℕ, m ≤ 4263 ∧ (4263 - m).Prime ∧ (4263 + m).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4264 : ∃ m : ℕ, m ≤ 4264 ∧ (4264 - m).Prime ∧ (4264 + m).Prime :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4265 : ∃ m : ℕ, m ≤ 4265 ∧ (4265 - m).Prime ∧ (4265 + m).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4266 : ∃ m : ℕ, m ≤ 4266 ∧ (4266 - m).Prime ∧ (4266 + m).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4267 : ∃ m : ℕ, m ≤ 4267 ∧ (4267 - m).Prime ∧ (4267 + m).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4268 : ∃ m : ℕ, m ≤ 4268 ∧ (4268 - m).Prime ∧ (4268 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4269 : ∃ m : ℕ, m ≤ 4269 ∧ (4269 - m).Prime ∧ (4269 + m).Prime :=
  ⟨28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4270 : ∃ m : ℕ, m ≤ 4270 ∧ (4270 - m).Prime ∧ (4270 + m).Prime :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4271 : ∃ m : ℕ, m ≤ 4271 ∧ (4271 - m).Prime ∧ (4271 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4272 : ∃ m : ℕ, m ≤ 4272 ∧ (4272 - m).Prime ∧ (4272 + m).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4273 : ∃ m : ℕ, m ≤ 4273 ∧ (4273 - m).Prime ∧ (4273 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4274 : ∃ m : ℕ, m ≤ 4274 ∧ (4274 - m).Prime ∧ (4274 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4275 : ∃ m : ℕ, m ≤ 4275 ∧ (4275 - m).Prime ∧ (4275 + m).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4276 : ∃ m : ℕ, m ≤ 4276 ∧ (4276 - m).Prime ∧ (4276 + m).Prime :=
  ⟨147, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4277 : ∃ m : ℕ, m ≤ 4277 ∧ (4277 - m).Prime ∧ (4277 + m).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4278 : ∃ m : ℕ, m ≤ 4278 ∧ (4278 - m).Prime ∧ (4278 + m).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4279 : ∃ m : ℕ, m ≤ 4279 ∧ (4279 - m).Prime ∧ (4279 + m).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4280 : ∃ m : ℕ, m ≤ 4280 ∧ (4280 - m).Prime ∧ (4280 + m).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4281 : ∃ m : ℕ, m ≤ 4281 ∧ (4281 - m).Prime ∧ (4281 + m).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4282 : ∃ m : ℕ, m ≤ 4282 ∧ (4282 - m).Prime ∧ (4282 + m).Prime :=
  ⟨81, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4283 : ∃ m : ℕ, m ≤ 4283 ∧ (4283 - m).Prime ∧ (4283 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4284 : ∃ m : ℕ, m ≤ 4284 ∧ (4284 - m).Prime ∧ (4284 + m).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4285 : ∃ m : ℕ, m ≤ 4285 ∧ (4285 - m).Prime ∧ (4285 + m).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4286 : ∃ m : ℕ, m ≤ 4286 ∧ (4286 - m).Prime ∧ (4286 + m).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4287 : ∃ m : ℕ, m ≤ 4287 ∧ (4287 - m).Prime ∧ (4287 + m).Prime :=
  ⟨70, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4288 : ∃ m : ℕ, m ≤ 4288 ∧ (4288 - m).Prime ∧ (4288 + m).Prime :=
  ⟨69, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4289 : ∃ m : ℕ, m ≤ 4289 ∧ (4289 - m).Prime ∧ (4289 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4290 : ∃ m : ℕ, m ≤ 4290 ∧ (4290 - m).Prime ∧ (4290 + m).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4291 : ∃ m : ℕ, m ≤ 4291 ∧ (4291 - m).Prime ∧ (4291 + m).Prime :=
  ⟨48, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4292 : ∃ m : ℕ, m ≤ 4292 ∧ (4292 - m).Prime ∧ (4292 + m).Prime :=
  ⟨81, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4293 : ∃ m : ℕ, m ≤ 4293 ∧ (4293 - m).Prime ∧ (4293 + m).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4294 : ∃ m : ℕ, m ≤ 4294 ∧ (4294 - m).Prime ∧ (4294 + m).Prime :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4295 : ∃ m : ℕ, m ≤ 4295 ∧ (4295 - m).Prime ∧ (4295 + m).Prime :=
  ⟨42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4296 : ∃ m : ℕ, m ≤ 4296 ∧ (4296 - m).Prime ∧ (4296 + m).Prime :=
  ⟨43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4297 : ∃ m : ℕ, m ≤ 4297 ∧ (4297 - m).Prime ∧ (4297 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4298 : ∃ m : ℕ, m ≤ 4298 ∧ (4298 - m).Prime ∧ (4298 + m).Prime :=
  ⟨39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4299 : ∃ m : ℕ, m ≤ 4299 ∧ (4299 - m).Prime ∧ (4299 + m).Prime :=
  ⟨28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4300 : ∃ m : ℕ, m ≤ 4300 ∧ (4300 - m).Prime ∧ (4300 + m).Prime :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4301 : ∃ m : ℕ, m ≤ 4301 ∧ (4301 - m).Prime ∧ (4301 + m).Prime :=
  ⟨48, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4302 : ∃ m : ℕ, m ≤ 4302 ∧ (4302 - m).Prime ∧ (4302 + m).Prime :=
  ⟨61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4303 : ∃ m : ℕ, m ≤ 4303 ∧ (4303 - m).Prime ∧ (4303 + m).Prime :=
  ⟨60, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4304 : ∃ m : ℕ, m ≤ 4304 ∧ (4304 - m).Prime ∧ (4304 + m).Prime :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4305 : ∃ m : ℕ, m ≤ 4305 ∧ (4305 - m).Prime ∧ (4305 + m).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4306 : ∃ m : ℕ, m ≤ 4306 ∧ (4306 - m).Prime ∧ (4306 + m).Prime :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4307 : ∃ m : ℕ, m ≤ 4307 ∧ (4307 - m).Prime ∧ (4307 + m).Prime :=
  ⟨66, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4308 : ∃ m : ℕ, m ≤ 4308 ∧ (4308 - m).Prime ∧ (4308 + m).Prime :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4309 : ∃ m : ℕ, m ≤ 4309 ∧ (4309 - m).Prime ∧ (4309 + m).Prime :=
  ⟨48, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4310 : ∃ m : ℕ, m ≤ 4310 ∧ (4310 - m).Prime ∧ (4310 + m).Prime :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4311 : ∃ m : ℕ, m ≤ 4311 ∧ (4311 - m).Prime ∧ (4311 + m).Prime :=
  ⟨28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4312 : ∃ m : ℕ, m ≤ 4312 ∧ (4312 - m).Prime ∧ (4312 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4313 : ∃ m : ℕ, m ≤ 4313 ∧ (4313 - m).Prime ∧ (4313 + m).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4314 : ∃ m : ℕ, m ≤ 4314 ∧ (4314 - m).Prime ∧ (4314 + m).Prime :=
  ⟨25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4315 : ∃ m : ℕ, m ≤ 4315 ∧ (4315 - m).Prime ∧ (4315 + m).Prime :=
  ⟨42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4316 : ∃ m : ℕ, m ≤ 4316 ∧ (4316 - m).Prime ∧ (4316 + m).Prime :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4317 : ∃ m : ℕ, m ≤ 4317 ∧ (4317 - m).Prime ∧ (4317 + m).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4318 : ∃ m : ℕ, m ≤ 4318 ∧ (4318 - m).Prime ∧ (4318 + m).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4319 : ∃ m : ℕ, m ≤ 4319 ∧ (4319 - m).Prime ∧ (4319 + m).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4320 : ∃ m : ℕ, m ≤ 4320 ∧ (4320 - m).Prime ∧ (4320 + m).Prime :=
  ⟨37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4321 : ∃ m : ℕ, m ≤ 4321 ∧ (4321 - m).Prime ∧ (4321 + m).Prime :=
  ⟨102, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4322 : ∃ m : ℕ, m ≤ 4322 ∧ (4322 - m).Prime ∧ (4322 + m).Prime :=
  ⟨51, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4323 : ∃ m : ℕ, m ≤ 4323 ∧ (4323 - m).Prime ∧ (4323 + m).Prime :=
  ⟨26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4324 : ∃ m : ℕ, m ≤ 4324 ∧ (4324 - m).Prime ∧ (4324 + m).Prime :=
  ⟨123, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4325 : ∃ m : ℕ, m ≤ 4325 ∧ (4325 - m).Prime ∧ (4325 + m).Prime :=
  ⟨66, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4326 : ∃ m : ℕ, m ≤ 4326 ∧ (4326 - m).Prime ∧ (4326 + m).Prime :=
  ⟨37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4327 : ∃ m : ℕ, m ≤ 4327 ∧ (4327 - m).Prime ∧ (4327 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4328 : ∃ m : ℕ, m ≤ 4328 ∧ (4328 - m).Prime ∧ (4328 + m).Prime :=
  ⟨45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4329 : ∃ m : ℕ, m ≤ 4329 ∧ (4329 - m).Prime ∧ (4329 + m).Prime :=
  ⟨68, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4330 : ∃ m : ℕ, m ≤ 4330 ∧ (4330 - m).Prime ∧ (4330 + m).Prime :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4331 : ∃ m : ℕ, m ≤ 4331 ∧ (4331 - m).Prime ∧ (4331 + m).Prime :=
  ⟨42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4332 : ∃ m : ℕ, m ≤ 4332 ∧ (4332 - m).Prime ∧ (4332 + m).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4333 : ∃ m : ℕ, m ≤ 4333 ∧ (4333 - m).Prime ∧ (4333 + m).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4334 : ∃ m : ℕ, m ≤ 4334 ∧ (4334 - m).Prime ∧ (4334 + m).Prime :=
  ⟨63, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4335 : ∃ m : ℕ, m ≤ 4335 ∧ (4335 - m).Prime ∧ (4335 + m).Prime :=
  ⟨38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4336 : ∃ m : ℕ, m ≤ 4336 ∧ (4336 - m).Prime ∧ (4336 + m).Prime :=
  ⟨105, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4337 : ∃ m : ℕ, m ≤ 4337 ∧ (4337 - m).Prime ∧ (4337 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4338 : ∃ m : ℕ, m ≤ 4338 ∧ (4338 - m).Prime ∧ (4338 + m).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4339 : ∃ m : ℕ, m ≤ 4339 ∧ (4339 - m).Prime ∧ (4339 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4340 : ∃ m : ℕ, m ≤ 4340 ∧ (4340 - m).Prime ∧ (4340 + m).Prime :=
  ⟨51, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4341 : ∃ m : ℕ, m ≤ 4341 ∧ (4341 - m).Prime ∧ (4341 + m).Prime :=
  ⟨68, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4342 : ∃ m : ℕ, m ≤ 4342 ∧ (4342 - m).Prime ∧ (4342 + m).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4343 : ∃ m : ℕ, m ≤ 4343 ∧ (4343 - m).Prime ∧ (4343 + m).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4344 : ∃ m : ℕ, m ≤ 4344 ∧ (4344 - m).Prime ∧ (4344 + m).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4345 : ∃ m : ℕ, m ≤ 4345 ∧ (4345 - m).Prime ∧ (4345 + m).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4346 : ∃ m : ℕ, m ≤ 4346 ∧ (4346 - m).Prime ∧ (4346 + m).Prime :=
  ⟨63, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4347 : ∃ m : ℕ, m ≤ 4347 ∧ (4347 - m).Prime ∧ (4347 + m).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4348 : ∃ m : ℕ, m ≤ 4348 ∧ (4348 - m).Prime ∧ (4348 + m).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4349 : ∃ m : ℕ, m ≤ 4349 ∧ (4349 - m).Prime ∧ (4349 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4350 : ∃ m : ℕ, m ≤ 4350 ∧ (4350 - m).Prime ∧ (4350 + m).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4351 : ∃ m : ℕ, m ≤ 4351 ∧ (4351 - m).Prime ∧ (4351 + m).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4352 : ∃ m : ℕ, m ≤ 4352 ∧ (4352 - m).Prime ∧ (4352 + m).Prime :=
  ⟨69, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4353 : ∃ m : ℕ, m ≤ 4353 ∧ (4353 - m).Prime ∧ (4353 + m).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4354 : ∃ m : ℕ, m ≤ 4354 ∧ (4354 - m).Prime ∧ (4354 + m).Prime :=
  ⟨93, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4355 : ∃ m : ℕ, m ≤ 4355 ∧ (4355 - m).Prime ∧ (4355 + m).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4356 : ∃ m : ℕ, m ≤ 4356 ∧ (4356 - m).Prime ∧ (4356 + m).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4357 : ∃ m : ℕ, m ≤ 4357 ∧ (4357 - m).Prime ∧ (4357 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4358 : ∃ m : ℕ, m ≤ 4358 ∧ (4358 - m).Prime ∧ (4358 + m).Prime :=
  ⟨99, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4359 : ∃ m : ℕ, m ≤ 4359 ∧ (4359 - m).Prime ∧ (4359 + m).Prime :=
  ⟨32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4360 : ∃ m : ℕ, m ≤ 4360 ∧ (4360 - m).Prime ∧ (4360 + m).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4361 : ∃ m : ℕ, m ≤ 4361 ∧ (4361 - m).Prime ∧ (4361 + m).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4362 : ∃ m : ℕ, m ≤ 4362 ∧ (4362 - m).Prime ∧ (4362 + m).Prime :=
  ⟨35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4363 : ∃ m : ℕ, m ≤ 4363 ∧ (4363 - m).Prime ∧ (4363 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4364 : ∃ m : ℕ, m ≤ 4364 ∧ (4364 - m).Prime ∧ (4364 + m).Prime :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4365 : ∃ m : ℕ, m ≤ 4365 ∧ (4365 - m).Prime ∧ (4365 + m).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4366 : ∃ m : ℕ, m ≤ 4366 ∧ (4366 - m).Prime ∧ (4366 + m).Prime :=
  ⟨147, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4367 : ∃ m : ℕ, m ≤ 4367 ∧ (4367 - m).Prime ∧ (4367 + m).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4368 : ∃ m : ℕ, m ≤ 4368 ∧ (4368 - m).Prime ∧ (4368 + m).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4369 : ∃ m : ℕ, m ≤ 4369 ∧ (4369 - m).Prime ∧ (4369 + m).Prime :=
  ⟨72, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4370 : ∃ m : ℕ, m ≤ 4370 ∧ (4370 - m).Prime ∧ (4370 + m).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4371 : ∃ m : ℕ, m ≤ 4371 ∧ (4371 - m).Prime ∧ (4371 + m).Prime :=
  ⟨110, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4372 : ∃ m : ℕ, m ≤ 4372 ∧ (4372 - m).Prime ∧ (4372 + m).Prime :=
  ⟨75, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4373 : ∃ m : ℕ, m ≤ 4373 ∧ (4373 - m).Prime ∧ (4373 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4374 : ∃ m : ℕ, m ≤ 4374 ∧ (4374 - m).Prime ∧ (4374 + m).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4375 : ∃ m : ℕ, m ≤ 4375 ∧ (4375 - m).Prime ∧ (4375 + m).Prime :=
  ⟨48, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4376 : ∃ m : ℕ, m ≤ 4376 ∧ (4376 - m).Prime ∧ (4376 + m).Prime :=
  ⟨87, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4377 : ∃ m : ℕ, m ≤ 4377 ∧ (4377 - m).Prime ∧ (4377 + m).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4378 : ∃ m : ℕ, m ≤ 4378 ∧ (4378 - m).Prime ∧ (4378 + m).Prime :=
  ⟨105, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4379 : ∃ m : ℕ, m ≤ 4379 ∧ (4379 - m).Prime ∧ (4379 + m).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4380 : ∃ m : ℕ, m ≤ 4380 ∧ (4380 - m).Prime ∧ (4380 + m).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4381 : ∃ m : ℕ, m ≤ 4381 ∧ (4381 - m).Prime ∧ (4381 + m).Prime :=
  ⟨42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4382 : ∃ m : ℕ, m ≤ 4382 ∧ (4382 - m).Prime ∧ (4382 + m).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4383 : ∃ m : ℕ, m ≤ 4383 ∧ (4383 - m).Prime ∧ (4383 + m).Prime :=
  ⟨26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4384 : ∃ m : ℕ, m ≤ 4384 ∧ (4384 - m).Prime ∧ (4384 + m).Prime :=
  ⟨57, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4385 : ∃ m : ℕ, m ≤ 4385 ∧ (4385 - m).Prime ∧ (4385 + m).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4386 : ∃ m : ℕ, m ≤ 4386 ∧ (4386 - m).Prime ∧ (4386 + m).Prime :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4387 : ∃ m : ℕ, m ≤ 4387 ∧ (4387 - m).Prime ∧ (4387 + m).Prime :=
  ⟨60, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4388 : ∃ m : ℕ, m ≤ 4388 ∧ (4388 - m).Prime ∧ (4388 + m).Prime :=
  ⟨105, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4389 : ∃ m : ℕ, m ≤ 4389 ∧ (4389 - m).Prime ∧ (4389 + m).Prime :=
  ⟨32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4390 : ∃ m : ℕ, m ≤ 4390 ∧ (4390 - m).Prime ∧ (4390 + m).Prime :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4391 : ∃ m : ℕ, m ≤ 4391 ∧ (4391 - m).Prime ∧ (4391 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4392 : ∃ m : ℕ, m ≤ 4392 ∧ (4392 - m).Prime ∧ (4392 + m).Prime :=
  ⟨29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4393 : ∃ m : ℕ, m ≤ 4393 ∧ (4393 - m).Prime ∧ (4393 + m).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4394 : ∃ m : ℕ, m ≤ 4394 ∧ (4394 - m).Prime ∧ (4394 + m).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4395 : ∃ m : ℕ, m ≤ 4395 ∧ (4395 - m).Prime ∧ (4395 + m).Prime :=
  ⟨46, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4396 : ∃ m : ℕ, m ≤ 4396 ∧ (4396 - m).Prime ∧ (4396 + m).Prime :=
  ⟨123, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4397 : ∃ m : ℕ, m ≤ 4397 ∧ (4397 - m).Prime ∧ (4397 + m).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4398 : ∃ m : ℕ, m ≤ 4398 ∧ (4398 - m).Prime ∧ (4398 + m).Prime :=
  ⟨25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4399 : ∃ m : ℕ, m ≤ 4399 ∧ (4399 - m).Prime ∧ (4399 + m).Prime :=
  ⟨42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4400 : ∃ m : ℕ, m ≤ 4400 ∧ (4400 - m).Prime ∧ (4400 + m).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩

private theorem block_4251_4275 (n : ℕ) (hlo : 4251 ≤ n) (hhi : n ≤ 4275) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
  · exact exists_4251
  · exact exists_4252
  · exact exists_4253
  · exact exists_4254
  · exact exists_4255
  · exact exists_4256
  · exact exists_4257
  · exact exists_4258
  · exact exists_4259
  · exact exists_4260
  · exact exists_4261
  · exact exists_4262
  · exact exists_4263
  · exact exists_4264
  · exact exists_4265
  · exact exists_4266
  · exact exists_4267
  · exact exists_4268
  · exact exists_4269
  · exact exists_4270
  · exact exists_4271
  · exact exists_4272
  · exact exists_4273
  · exact exists_4274
  · exact exists_4275
private theorem block_4276_4300 (n : ℕ) (hlo : 4276 ≤ n) (hhi : n ≤ 4300) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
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
  · exact exists_4296
  · exact exists_4297
  · exact exists_4298
  · exact exists_4299
  · exact exists_4300
private theorem block_4301_4325 (n : ℕ) (hlo : 4301 ≤ n) (hhi : n ≤ 4325) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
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
  · exact exists_4321
  · exact exists_4322
  · exact exists_4323
  · exact exists_4324
  · exact exists_4325
private theorem block_4326_4350 (n : ℕ) (hlo : 4326 ≤ n) (hhi : n ≤ 4350) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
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
  · exact exists_4346
  · exact exists_4347
  · exact exists_4348
  · exact exists_4349
  · exact exists_4350
private theorem block_4351_4375 (n : ℕ) (hlo : 4351 ≤ n) (hhi : n ≤ 4375) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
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
  · exact exists_4371
  · exact exists_4372
  · exact exists_4373
  · exact exists_4374
  · exact exists_4375
private theorem block_4376_4400 (n : ℕ) (hlo : 4376 ≤ n) (hhi : n ≤ 4400) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  interval_cases n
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
  · exact exists_4396
  · exact exists_4397
  · exact exists_4398
  · exact exists_4399
  · exact exists_4400

private theorem of_range (n : ℕ) (hlo : 4251 ≤ n) (hN : n ≤ 4400) :
    ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime := by
  rcases Nat.lt_or_ge n 4276 with h4276 | h4276
  · exact block_4251_4275 n hlo (Nat.lt_succ_iff.mp h4276)
  rcases Nat.lt_or_ge n 4301 with h4301 | h4301
  · exact block_4276_4300 n h4276 (Nat.lt_succ_iff.mp h4301)
  rcases Nat.lt_or_ge n 4326 with h4326 | h4326
  · exact block_4301_4325 n h4301 (Nat.lt_succ_iff.mp h4326)
  rcases Nat.lt_or_ge n 4351 with h4351 | h4351
  · exact block_4326_4350 n h4326 (Nat.lt_succ_iff.mp h4351)
  rcases Nat.lt_or_ge n 4376 with h4376 | h4376
  · exact block_4351_4375 n h4351 (Nat.lt_succ_iff.mp h4376)
  exact block_4376_4400 n h4376 hN

def H1 : Prop := ∀ n : ℕ, 4250 < n → n ≤ 4400 → ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime

def H2 : Prop := ∀ n : ℕ, 4400 < n → ∃ m : ℕ, m ≤ n ∧ (n - m).Prime ∧ (n + m).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 4251 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a047160_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 4400
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a047160_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
