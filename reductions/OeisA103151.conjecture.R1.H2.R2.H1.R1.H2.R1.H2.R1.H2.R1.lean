import OMAReductions.R_OeisA103151_conjecture_R1_H2_R2_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of OeisA103151.conjecture.R1.H2.R2.H1.R1.H2.R1.H2.R1 at k = 1000450 (cases in [1000301, 1000450]). -/

namespace OMA.R_OeisA103151_conjecture_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1000301 : ∃ u v : ℕ, u + v + 1 = 1000301 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000297, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000302 : ∃ u v : ℕ, u + v + 1 = 1000302 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000301, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000303 : ∃ u v : ℕ, u + v + 1 = 1000303 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000301, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000304 : ∃ u v : ℕ, u + v + 1 = 1000304 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000301, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000305 : ∃ u v : ℕ, u + v + 1 = 1000305 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000301, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000306 : ∃ u v : ℕ, u + v + 1 = 1000306 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000301, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000307 : ∃ u v : ℕ, u + v + 1 = 1000307 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000306, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000308 : ∃ u v : ℕ, u + v + 1 = 1000308 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000306, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000309 : ∃ u v : ℕ, u + v + 1 = 1000309 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000308, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000310 : ∃ u v : ℕ, u + v + 1 = 1000310 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000308, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000311 : ∃ u v : ℕ, u + v + 1 = 1000311 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000308, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000312 : ∃ u v : ℕ, u + v + 1 = 1000312 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000308, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000313 : ∃ u v : ℕ, u + v + 1 = 1000313 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000308, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000314 : ∃ u v : ℕ, u + v + 1 = 1000314 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1000306, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000315 : ∃ u v : ℕ, u + v + 1 = 1000315 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000308, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000316 : ∃ u v : ℕ, u + v + 1 = 1000316 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1000308, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000317 : ∃ u v : ℕ, u + v + 1 = 1000317 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨8, 1000308, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000318 : ∃ u v : ℕ, u + v + 1 = 1000318 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨9, 1000308, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000319 : ∃ u v : ℕ, u + v + 1 = 1000319 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨17, 1000301, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000320 : ∃ u v : ℕ, u + v + 1 = 1000320 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨11, 1000308, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000321 : ∃ u v : ℕ, u + v + 1 = 1000321 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨14, 1000306, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000322 : ∃ u v : ℕ, u + v + 1 = 1000322 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨13, 1000308, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000323 : ∃ u v : ℕ, u + v + 1 = 1000323 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨14, 1000308, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000324 : ∃ u v : ℕ, u + v + 1 = 1000324 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨17, 1000306, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000325 : ∃ u v : ℕ, u + v + 1 = 1000325 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨16, 1000308, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000326 : ∃ u v : ℕ, u + v + 1 = 1000326 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨17, 1000308, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000327 : ∃ u v : ℕ, u + v + 1 = 1000327 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨18, 1000308, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000328 : ∃ u v : ℕ, u + v + 1 = 1000328 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨21, 1000306, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000329 : ∃ u v : ℕ, u + v + 1 = 1000329 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨22, 1000306, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000330 : ∃ u v : ℕ, u + v + 1 = 1000330 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨21, 1000308, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000331 : ∃ u v : ℕ, u + v + 1 = 1000331 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨22, 1000308, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000332 : ∃ u v : ℕ, u + v + 1 = 1000332 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨44, 1000287, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000333 : ∃ u v : ℕ, u + v + 1 = 1000333 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨24, 1000308, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000334 : ∃ u v : ℕ, u + v + 1 = 1000334 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨27, 1000306, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000335 : ∃ u v : ℕ, u + v + 1 = 1000335 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨28, 1000306, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000336 : ∃ u v : ℕ, u + v + 1 = 1000336 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨27, 1000308, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000337 : ∃ u v : ℕ, u + v + 1 = 1000337 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨28, 1000308, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000338 : ∃ u v : ℕ, u + v + 1 = 1000338 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000337, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000339 : ∃ u v : ℕ, u + v + 1 = 1000339 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000337, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000340 : ∃ u v : ℕ, u + v + 1 = 1000340 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000337, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000341 : ∃ u v : ℕ, u + v + 1 = 1000341 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000340, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000342 : ∃ u v : ℕ, u + v + 1 = 1000342 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000340, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000343 : ∃ u v : ℕ, u + v + 1 = 1000343 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000340, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000344 : ∃ u v : ℕ, u + v + 1 = 1000344 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000340, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000345 : ∃ u v : ℕ, u + v + 1 = 1000345 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000340, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000346 : ∃ u v : ℕ, u + v + 1 = 1000346 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨8, 1000337, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000347 : ∃ u v : ℕ, u + v + 1 = 1000347 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000340, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000348 : ∃ u v : ℕ, u + v + 1 = 1000348 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000347, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000349 : ∃ u v : ℕ, u + v + 1 = 1000349 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000347, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000350 : ∃ u v : ℕ, u + v + 1 = 1000350 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000347, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000351 : ∃ u v : ℕ, u + v + 1 = 1000351 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000347, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000352 : ∃ u v : ℕ, u + v + 1 = 1000352 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000347, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000353 : ∃ u v : ℕ, u + v + 1 = 1000353 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨44, 1000308, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000354 : ∃ u v : ℕ, u + v + 1 = 1000354 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000347, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000355 : ∃ u v : ℕ, u + v + 1 = 1000355 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1000347, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000356 : ∃ u v : ℕ, u + v + 1 = 1000356 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨8, 1000347, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000357 : ∃ u v : ℕ, u + v + 1 = 1000357 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨9, 1000347, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000358 : ∃ u v : ℕ, u + v + 1 = 1000358 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨17, 1000340, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000359 : ∃ u v : ℕ, u + v + 1 = 1000359 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000358, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000360 : ∃ u v : ℕ, u + v + 1 = 1000360 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000358, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000361 : ∃ u v : ℕ, u + v + 1 = 1000361 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000358, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000362 : ∃ u v : ℕ, u + v + 1 = 1000362 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000358, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000363 : ∃ u v : ℕ, u + v + 1 = 1000363 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000358, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000364 : ∃ u v : ℕ, u + v + 1 = 1000364 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨16, 1000347, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000365 : ∃ u v : ℕ, u + v + 1 = 1000365 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000358, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000366 : ∃ u v : ℕ, u + v + 1 = 1000366 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000365, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000367 : ∃ u v : ℕ, u + v + 1 = 1000367 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000365, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000368 : ∃ u v : ℕ, u + v + 1 = 1000368 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000365, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000369 : ∃ u v : ℕ, u + v + 1 = 1000369 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000365, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000370 : ∃ u v : ℕ, u + v + 1 = 1000370 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000365, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000371 : ∃ u v : ℕ, u + v + 1 = 1000371 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨64, 1000306, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000372 : ∃ u v : ℕ, u + v + 1 = 1000372 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000365, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000373 : ∃ u v : ℕ, u + v + 1 = 1000373 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1000365, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000374 : ∃ u v : ℕ, u + v + 1 = 1000374 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨8, 1000365, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000375 : ∃ u v : ℕ, u + v + 1 = 1000375 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨9, 1000365, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000376 : ∃ u v : ℕ, u + v + 1 = 1000376 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨17, 1000358, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000377 : ∃ u v : ℕ, u + v + 1 = 1000377 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000376, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000378 : ∃ u v : ℕ, u + v + 1 = 1000378 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000376, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000379 : ∃ u v : ℕ, u + v + 1 = 1000379 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000378, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000380 : ∃ u v : ℕ, u + v + 1 = 1000380 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000378, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000381 : ∃ u v : ℕ, u + v + 1 = 1000381 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000378, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000382 : ∃ u v : ℕ, u + v + 1 = 1000382 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000378, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000383 : ∃ u v : ℕ, u + v + 1 = 1000383 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000378, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000384 : ∃ u v : ℕ, u + v + 1 = 1000384 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1000376, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000385 : ∃ u v : ℕ, u + v + 1 = 1000385 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000378, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000386 : ∃ u v : ℕ, u + v + 1 = 1000386 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000385, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000387 : ∃ u v : ℕ, u + v + 1 = 1000387 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000385, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000388 : ∃ u v : ℕ, u + v + 1 = 1000388 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000385, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000389 : ∃ u v : ℕ, u + v + 1 = 1000389 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000385, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000390 : ∃ u v : ℕ, u + v + 1 = 1000390 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000385, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000391 : ∃ u v : ℕ, u + v + 1 = 1000391 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨14, 1000376, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000392 : ∃ u v : ℕ, u + v + 1 = 1000392 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000385, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000393 : ∃ u v : ℕ, u + v + 1 = 1000393 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000392, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000394 : ∃ u v : ℕ, u + v + 1 = 1000394 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000393, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000395 : ∃ u v : ℕ, u + v + 1 = 1000395 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000393, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000396 : ∃ u v : ℕ, u + v + 1 = 1000396 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000395, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000397 : ∃ u v : ℕ, u + v + 1 = 1000397 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000395, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000398 : ∃ u v : ℕ, u + v + 1 = 1000398 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000395, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000399 : ∃ u v : ℕ, u + v + 1 = 1000399 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000395, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000400 : ∃ u v : ℕ, u + v + 1 = 1000400 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000395, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000401 : ∃ u v : ℕ, u + v + 1 = 1000401 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000400, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000402 : ∃ u v : ℕ, u + v + 1 = 1000402 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000400, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000403 : ∃ u v : ℕ, u + v + 1 = 1000403 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000400, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000404 : ∃ u v : ℕ, u + v + 1 = 1000404 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000400, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000405 : ∃ u v : ℕ, u + v + 1 = 1000405 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000400, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000406 : ∃ u v : ℕ, u + v + 1 = 1000406 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨13, 1000392, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000407 : ∃ u v : ℕ, u + v + 1 = 1000407 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000406, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000408 : ∃ u v : ℕ, u + v + 1 = 1000408 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000407, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000409 : ∃ u v : ℕ, u + v + 1 = 1000409 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000407, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000410 : ∃ u v : ℕ, u + v + 1 = 1000410 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000407, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000411 : ∃ u v : ℕ, u + v + 1 = 1000411 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000407, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000412 : ∃ u v : ℕ, u + v + 1 = 1000412 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000407, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000413 : ∃ u v : ℕ, u + v + 1 = 1000413 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000406, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000414 : ∃ u v : ℕ, u + v + 1 = 1000414 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000413, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000415 : ∃ u v : ℕ, u + v + 1 = 1000415 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000413, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000416 : ∃ u v : ℕ, u + v + 1 = 1000416 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000415, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000417 : ∃ u v : ℕ, u + v + 1 = 1000417 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000416, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000418 : ∃ u v : ℕ, u + v + 1 = 1000418 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000416, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000419 : ∃ u v : ℕ, u + v + 1 = 1000419 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000418, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000420 : ∃ u v : ℕ, u + v + 1 = 1000420 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000418, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000421 : ∃ u v : ℕ, u + v + 1 = 1000421 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000420, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000422 : ∃ u v : ℕ, u + v + 1 = 1000422 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000420, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000423 : ∃ u v : ℕ, u + v + 1 = 1000423 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000420, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000424 : ∃ u v : ℕ, u + v + 1 = 1000424 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000420, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000425 : ∃ u v : ℕ, u + v + 1 = 1000425 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000420, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000426 : ∃ u v : ℕ, u + v + 1 = 1000426 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1000418, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000427 : ∃ u v : ℕ, u + v + 1 = 1000427 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000420, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000428 : ∃ u v : ℕ, u + v + 1 = 1000428 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1000420, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000429 : ∃ u v : ℕ, u + v + 1 = 1000429 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨8, 1000420, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000430 : ∃ u v : ℕ, u + v + 1 = 1000430 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨9, 1000420, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000431 : ∃ u v : ℕ, u + v + 1 = 1000431 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000430, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000432 : ∃ u v : ℕ, u + v + 1 = 1000432 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000430, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000433 : ∃ u v : ℕ, u + v + 1 = 1000433 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000430, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000434 : ∃ u v : ℕ, u + v + 1 = 1000434 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000430, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000435 : ∃ u v : ℕ, u + v + 1 = 1000435 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000430, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000436 : ∃ u v : ℕ, u + v + 1 = 1000436 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨17, 1000418, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000437 : ∃ u v : ℕ, u + v + 1 = 1000437 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨6, 1000430, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000438 : ∃ u v : ℕ, u + v + 1 = 1000438 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨7, 1000430, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000439 : ∃ u v : ℕ, u + v + 1 = 1000439 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨8, 1000430, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000440 : ∃ u v : ℕ, u + v + 1 = 1000440 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨9, 1000430, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000441 : ∃ u v : ℕ, u + v + 1 = 1000441 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨22, 1000418, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000442 : ∃ u v : ℕ, u + v + 1 = 1000442 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨11, 1000430, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000443 : ∃ u v : ℕ, u + v + 1 = 1000443 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨22, 1000420, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000444 : ∃ u v : ℕ, u + v + 1 = 1000444 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨13, 1000430, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000445 : ∃ u v : ℕ, u + v + 1 = 1000445 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨14, 1000430, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000446 : ∃ u v : ℕ, u + v + 1 = 1000446 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨0, 1000445, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000447 : ∃ u v : ℕ, u + v + 1 = 1000447 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨1, 1000445, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000448 : ∃ u v : ℕ, u + v + 1 = 1000448 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨2, 1000445, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000449 : ∃ u v : ℕ, u + v + 1 = 1000449 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨3, 1000445, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000450 : ∃ u v : ℕ, u + v + 1 = 1000450 ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime :=
  ⟨4, 1000445, by norm_num, by norm_num, by norm_num⟩

private theorem block_1000301_1000325 (k : ℕ) (hlo : 1000301 ≤ k) (hhi : k ≤ 1000325) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  interval_cases k
  · exact exists_1000301
  · exact exists_1000302
  · exact exists_1000303
  · exact exists_1000304
  · exact exists_1000305
  · exact exists_1000306
  · exact exists_1000307
  · exact exists_1000308
  · exact exists_1000309
  · exact exists_1000310
  · exact exists_1000311
  · exact exists_1000312
  · exact exists_1000313
  · exact exists_1000314
  · exact exists_1000315
  · exact exists_1000316
  · exact exists_1000317
  · exact exists_1000318
  · exact exists_1000319
  · exact exists_1000320
  · exact exists_1000321
  · exact exists_1000322
  · exact exists_1000323
  · exact exists_1000324
  · exact exists_1000325
private theorem block_1000326_1000350 (k : ℕ) (hlo : 1000326 ≤ k) (hhi : k ≤ 1000350) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  interval_cases k
  · exact exists_1000326
  · exact exists_1000327
  · exact exists_1000328
  · exact exists_1000329
  · exact exists_1000330
  · exact exists_1000331
  · exact exists_1000332
  · exact exists_1000333
  · exact exists_1000334
  · exact exists_1000335
  · exact exists_1000336
  · exact exists_1000337
  · exact exists_1000338
  · exact exists_1000339
  · exact exists_1000340
  · exact exists_1000341
  · exact exists_1000342
  · exact exists_1000343
  · exact exists_1000344
  · exact exists_1000345
  · exact exists_1000346
  · exact exists_1000347
  · exact exists_1000348
  · exact exists_1000349
  · exact exists_1000350
private theorem block_1000351_1000375 (k : ℕ) (hlo : 1000351 ≤ k) (hhi : k ≤ 1000375) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  interval_cases k
  · exact exists_1000351
  · exact exists_1000352
  · exact exists_1000353
  · exact exists_1000354
  · exact exists_1000355
  · exact exists_1000356
  · exact exists_1000357
  · exact exists_1000358
  · exact exists_1000359
  · exact exists_1000360
  · exact exists_1000361
  · exact exists_1000362
  · exact exists_1000363
  · exact exists_1000364
  · exact exists_1000365
  · exact exists_1000366
  · exact exists_1000367
  · exact exists_1000368
  · exact exists_1000369
  · exact exists_1000370
  · exact exists_1000371
  · exact exists_1000372
  · exact exists_1000373
  · exact exists_1000374
  · exact exists_1000375
private theorem block_1000376_1000400 (k : ℕ) (hlo : 1000376 ≤ k) (hhi : k ≤ 1000400) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  interval_cases k
  · exact exists_1000376
  · exact exists_1000377
  · exact exists_1000378
  · exact exists_1000379
  · exact exists_1000380
  · exact exists_1000381
  · exact exists_1000382
  · exact exists_1000383
  · exact exists_1000384
  · exact exists_1000385
  · exact exists_1000386
  · exact exists_1000387
  · exact exists_1000388
  · exact exists_1000389
  · exact exists_1000390
  · exact exists_1000391
  · exact exists_1000392
  · exact exists_1000393
  · exact exists_1000394
  · exact exists_1000395
  · exact exists_1000396
  · exact exists_1000397
  · exact exists_1000398
  · exact exists_1000399
  · exact exists_1000400
private theorem block_1000401_1000425 (k : ℕ) (hlo : 1000401 ≤ k) (hhi : k ≤ 1000425) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  interval_cases k
  · exact exists_1000401
  · exact exists_1000402
  · exact exists_1000403
  · exact exists_1000404
  · exact exists_1000405
  · exact exists_1000406
  · exact exists_1000407
  · exact exists_1000408
  · exact exists_1000409
  · exact exists_1000410
  · exact exists_1000411
  · exact exists_1000412
  · exact exists_1000413
  · exact exists_1000414
  · exact exists_1000415
  · exact exists_1000416
  · exact exists_1000417
  · exact exists_1000418
  · exact exists_1000419
  · exact exists_1000420
  · exact exists_1000421
  · exact exists_1000422
  · exact exists_1000423
  · exact exists_1000424
  · exact exists_1000425
private theorem block_1000426_1000450 (k : ℕ) (hlo : 1000426 ≤ k) (hhi : k ≤ 1000450) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  interval_cases k
  · exact exists_1000426
  · exact exists_1000427
  · exact exists_1000428
  · exact exists_1000429
  · exact exists_1000430
  · exact exists_1000431
  · exact exists_1000432
  · exact exists_1000433
  · exact exists_1000434
  · exact exists_1000435
  · exact exists_1000436
  · exact exists_1000437
  · exact exists_1000438
  · exact exists_1000439
  · exact exists_1000440
  · exact exists_1000441
  · exact exists_1000442
  · exact exists_1000443
  · exact exists_1000444
  · exact exists_1000445
  · exact exists_1000446
  · exact exists_1000447
  · exact exists_1000448
  · exact exists_1000449
  · exact exists_1000450

private theorem of_range (k : ℕ) (hlo : 1000301 ≤ k) (hN : k ≤ 1000450) :
    ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime := by
  rcases Nat.lt_or_ge k 1000326 with h1000326 | h1000326
  · exact block_1000301_1000325 k hlo (Nat.lt_succ_iff.mp h1000326)
  rcases Nat.lt_or_ge k 1000351 with h1000351 | h1000351
  · exact block_1000326_1000350 k h1000326 (Nat.lt_succ_iff.mp h1000351)
  rcases Nat.lt_or_ge k 1000376 with h1000376 | h1000376
  · exact block_1000351_1000375 k h1000351 (Nat.lt_succ_iff.mp h1000376)
  rcases Nat.lt_or_ge k 1000401 with h1000401 | h1000401
  · exact block_1000376_1000400 k h1000376 (Nat.lt_succ_iff.mp h1000401)
  rcases Nat.lt_or_ge k 1000426 with h1000426 | h1000426
  · exact block_1000401_1000425 k h1000401 (Nat.lt_succ_iff.mp h1000426)
  exact block_1000426_1000450 k h1000426 hN

def H1 : Prop := ∀ k : ℕ, 1000300 < k → k ≤ 1000450 → ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime

def H2 : Prop := ∀ k : ℕ, 1000450 < k → ∃ u v : ℕ, u + v + 1 = k ∧ (6 * u + 5).Prime ∧ (12 * v + 7).Prime

theorem H1_holds : H1 := by
  intro k hlo hhi
  have hl : 1000301 ≤ k := by omega
  exact of_range k hl hhi

theorem main : H1 → H2 → OMA.R_OeisA103151_conjecture_R1_H2_R2_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 1000450
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_OeisA103151_conjecture_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1
