import OMAReductions.R_oeis_a282290_R1_H3_R1_H2_R1

-- Credit: @vavo

private def bad (n : ℕ) : Prop :=
  ∀ u : ℕ, u + 2 ≤ n →
    ((∃ k : ℕ, u = 2 ^ (k + 2)) ∨
      ∃ p j : ℕ, p.Prime ∧ p % 4 = 3 ∧ u = p ^ (2 * j + 3)) →
    ∃ r : ℕ, r.Prime ∧ r ≤ (n - u).sqrt ∧ r ^ 2 ∣ n - u

private lemma exclude (n u : ℕ) (hn : n ≤ 500) (hu : u + 2 ≤ n)
    (hw : (∃ k : ℕ, u = 2 ^ (k + 2)) ∨
      ∃ p j : ℕ, p.Prime ∧ p % 4 = 3 ∧ u = p ^ (2 * j + 3))
    (cert : ∀ r : Fin 23, r.val.Prime → ¬ r.val ^ 2 ∣ n - u) : ¬ bad n := by
  intro h
  obtain ⟨r, hp, hr, hd⟩ := h u hu hw
  have bound : r < 23 := by
    have e := Nat.sqrt_le (n - u)
    have b := Nat.mul_self_le_mul_self hr
    by_contra! hb
    have c := Nat.mul_self_le_mul_self hb
    omega
  exact cert ⟨r, bound⟩ hp hd

set_option maxHeartbeats 1600000 in
private theorem block50 (k : ℕ) (lo : 50 ≤ k) (hi : k ≤ 64) : ¬ bad (4*k+1) := by
  interval_cases k
  · exact exclude 201 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)
  · exact exclude 205 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)
  · exact exclude 209 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)
  · exact exclude 213 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)
  · exact exclude 217 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)
  · exact exclude 221 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)
  · exact exclude 225 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)
  · exact exclude 229 8 (by decide) (by decide) (Or.inl ⟨1, by decide⟩) (by decide)
  · exact exclude 233 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)
  · exact exclude 237 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)
  · exact exclude 241 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)
  · exact exclude 245 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)
  · exact exclude 249 8 (by decide) (by decide) (Or.inl ⟨1, by decide⟩) (by decide)
  · exact exclude 253 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)
  · exact exclude 257 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)
set_option maxHeartbeats 1600000 in
private theorem block65 (k : ℕ) (lo : 65 ≤ k) (hi : k ≤ 79) : ¬ bad (4*k+1) := by
  interval_cases k
  · exact exclude 261 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)
  · exact exclude 265 8 (by decide) (by decide) (Or.inl ⟨1, by decide⟩) (by decide)
  · exact exclude 269 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)
  · exact exclude 273 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)
  · exact exclude 277 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)
  · exact exclude 281 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)
  · exact exclude 285 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)
  · exact exclude 289 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)
  · exact exclude 293 8 (by decide) (by decide) (Or.inl ⟨1, by decide⟩) (by decide)
  · exact exclude 297 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)
  · exact exclude 301 8 (by decide) (by decide) (Or.inl ⟨1, by decide⟩) (by decide)
  · exact exclude 305 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)
  · exact exclude 309 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)
  · exact exclude 313 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)
  · exact exclude 317 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)
set_option maxHeartbeats 1600000 in
private theorem block80 (k : ℕ) (lo : 80 ≤ k) (hi : k ≤ 94) : ¬ bad (4*k+1) := by
  interval_cases k
  · exact exclude 321 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)
  · exact exclude 325 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)
  · exact exclude 329 8 (by decide) (by decide) (Or.inl ⟨1, by decide⟩) (by decide)
  · exact exclude 333 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)
  · exact exclude 337 8 (by decide) (by decide) (Or.inl ⟨1, by decide⟩) (by decide)
  · exact exclude 341 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)
  · exact exclude 345 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)
  · exact exclude 349 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)
  · exact exclude 353 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)
  · exact exclude 357 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)
  · exact exclude 361 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)
  · exact exclude 365 8 (by decide) (by decide) (Or.inl ⟨1, by decide⟩) (by decide)
  · exact exclude 369 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)
  · exact exclude 373 8 (by decide) (by decide) (Or.inl ⟨1, by decide⟩) (by decide)
  · exact exclude 377 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)
set_option maxHeartbeats 1600000 in
private theorem block95 (k : ℕ) (lo : 95 ≤ k) (hi : k ≤ 109) : ¬ bad (4*k+1) := by
  interval_cases k
  · exact exclude 381 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)
  · exact exclude 385 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)
  · exact exclude 389 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)
  · exact exclude 393 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)
  · exact exclude 397 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)
  · exact exclude 401 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)
  · exact exclude 405 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)
  · exact exclude 409 8 (by decide) (by decide) (Or.inl ⟨1, by decide⟩) (by decide)
  · exact exclude 413 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)
  · exact exclude 417 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)
  · exact exclude 421 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)
  · exact exclude 425 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)
  · exact exclude 429 8 (by decide) (by decide) (Or.inl ⟨1, by decide⟩) (by decide)
  · exact exclude 433 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)
  · exact exclude 437 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)
set_option maxHeartbeats 1600000 in
private theorem block110 (k : ℕ) (lo : 110 ≤ k) (hi : k ≤ 124) : ¬ bad (4*k+1) := by
  interval_cases k
  · exact exclude 441 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)
  · exact exclude 445 8 (by decide) (by decide) (Or.inl ⟨1, by decide⟩) (by decide)
  · exact exclude 449 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)
  · exact exclude 453 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)
  · exact exclude 457 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)
  · exact exclude 461 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)
  · exact exclude 465 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)
  · exact exclude 469 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)
  · exact exclude 473 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)
  · exact exclude 477 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)
  · exact exclude 481 8 (by decide) (by decide) (Or.inl ⟨1, by decide⟩) (by decide)
  · exact exclude 485 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)
  · exact exclude 489 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)
  · exact exclude 493 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)
  · exact exclude 497 4 (by decide) (by decide) (Or.inl ⟨0, by decide⟩) (by decide)

theorem OMA.solution : OMA.R_oeis_a282290_R1_H3_R1_H2_R1.H1 := by
  intro n lo hi hm
  change ¬ bad n
  rw [show n = 4*(n/4)+1 by omega]
  by_cases h50 : n/4 ≤ 64
  · exact block50 _ (by omega) h50
  by_cases h65 : n/4 ≤ 79
  · exact block65 _ (by omega) h65
  by_cases h80 : n/4 ≤ 94
  · exact block80 _ (by omega) h80
  by_cases h95 : n/4 ≤ 109
  · exact block95 _ (by omega) h95
  exact block110 _ (by omega) (by omega)
