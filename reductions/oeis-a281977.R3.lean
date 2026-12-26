import OMAStatements.S_oeis_a281977

-- Credit: @MacChan1203
-- A281977. Set d = z - y. The remaining square test is for s = y + z.
-- Its parity condition follows from the equation itself.
-- Related fourth-power descent for A281976 (via LTS Wiki):
-- https://github.com/lefttosolve2/open-math-agents/blob/790688ae5a8c4383e803ef3e5792b8c3ea523224/reductions/OeisA281976.conjecture.R1.lean

namespace OMA.R_oeis_a281977_R3

/-- The two lowest 2-adic valuations. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → ¬ 4 ∣ n →
    (∀ k : ℕ, 1 < k → ¬ k ^ 4 ∣ n) →
    ∃ u w : ℕ, ∃ d s : ℤ,
      IsSquare (8 * d + 16 * (w : ℤ) - 7 * (u : ℤ) ^ 2) ∧
      |d| ≤ s ∧ s ^ 2 + d ^ 2 = 2 * ((n : ℤ) - (u : ℤ) ^ 4 - (w : ℤ) ^ 2)

/-- The remaining valuations, with the factor four extracted. -/
def H2 : Prop := ∀ m : ℕ, 0 < m → ¬ 4 ∣ m →
    (∀ k : ℕ, 1 < k → ¬ k ^ 4 ∣ 4 * m) →
    ∃ u w : ℕ, ∃ d s : ℤ,
      IsSquare (8 * d + 16 * (w : ℤ) - 7 * (u : ℤ) ^ 2) ∧
      |d| ≤ s ∧ s ^ 2 + d ^ 2 = 2 * (4 * (m : ℤ) - (u : ℤ) ^ 4 - (w : ℤ) ^ 2)

lemma halves (s d a : ℤ) (hb : |d| ≤ s) (he : s ^ 2 + d ^ 2 = 2 * a) :
    ∃ y z : ℕ, (z : ℤ) - y = d ∧ (y : ℤ) ^ 2 + (z : ℤ) ^ 2 = a := by
  have hp : (s - d) % 2 = 0 := by
    by_contra h
    let k := (s - d) / 2
    have hk : s - d = 2 * k + 1 := by dsimp [k]; omega
    have hsq : (s - d) ^ 2 = (2 * k + 1) ^ 2 := congrArg (fun x : ℤ => x ^ 2) hk
    have bad : 2 * (a - s * d - 2 * k ^ 2 - 2 * k) = 1 := by
      linear_combination hsq - he
    omega
  obtain ⟨hl, hr⟩ := abs_le.mp hb
  let y := ((s - d) / 2).toNat
  let z := ((s + d) / 2).toNat
  have hd : (z : ℤ) - y = d := by dsimp [y, z]; omega
  have hs : (z : ℤ) + y = s := by dsimp [y, z]; omega
  refine ⟨y, z, hd, ?_⟩
  rw [← hs, ← hd] at he
  nlinarith only [he]

lemma recover (n u w : ℕ) (d s : ℤ)
    (hq : IsSquare (8 * d + 16 * (w : ℤ) - 7 * (u : ℤ) ^ 2))
    (hb : |d| ≤ s) (he : s ^ 2 + d ^ 2 = 2 * ((n : ℤ) - (u : ℤ) ^ 4 - (w : ℤ) ^ 2)) :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ IsSquare x ∧
      IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) := by
  obtain ⟨y, z, hd, ha⟩ := halves s d _ hb he
  refine ⟨u ^ 2, y, z, w, ?_, ⟨u, pow_two u⟩, ?_⟩
  · apply Int.ofNat_inj.mp
    push_cast
    nlinarith only [ha]
  · push_cast
    rw [← hd] at hq
    obtain ⟨v, hv⟩ := hq
    exact ⟨v, by linear_combination hv⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a281977.main := by
  intro h₁ h₂ n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      exact recover 0 0 0 0 0 ⟨0, by norm_num⟩ (by norm_num) (by norm_num)
    by_cases hf : ∀ k : ℕ, 1 < k → ¬ k ^ 4 ∣ n
    · by_cases h4 : 4 ∣ n
      · obtain ⟨m, rfl⟩ := h4
        have hm : ¬ 4 ∣ m := by
          rintro ⟨j, rfl⟩
          exact hf 2 (by decide) ⟨j, by ring⟩
        obtain ⟨u, w, d, s, hq, hb, he⟩ := h₂ m (by omega) hm hf
        exact recover (4 * m) u w d s hq hb (by push_cast; exact he)
      · obtain ⟨u, w, d, s, hq, hb, he⟩ := h₁ n (by omega) h4 hf
        exact recover n u w d s hq hb he
    · obtain ⟨k, h⟩ := not_forall.mp hf
      have hk : 1 < k := by
        by_contra hle
        exact h (fun hlt => (hle hlt).elim)
      have hd : k ^ 4 ∣ n := by
        by_contra hnd
        exact h (fun _ => hnd)
      obtain ⟨m, rfl⟩ := hd
      have hm : 0 < m := Nat.pos_of_ne_zero (fun h => hn (by rw [h, mul_zero]))
      have hlt : m < k ^ 4 * m := by
        have hpow : 1 < k ^ 4 := lt_of_lt_of_le (by decide : 1 < (2 : ℕ) ^ 4) (Nat.pow_le_pow_left hk 4)
        simpa using Nat.mul_lt_mul_of_pos_right hpow hm
      obtain ⟨x, y, z, w, he, ⟨u, hu⟩, ⟨v, hv⟩⟩ := ih m hlt
      refine ⟨k ^ 2 * x, k ^ 2 * y, k ^ 2 * z, k ^ 2 * w, ?_, ⟨k * u, ?_⟩,
        ⟨(k : ℤ) * v, ?_⟩⟩
      · rw [← he]
        ring
      · rw [hu]
        ring
      · push_cast
        linear_combination (k : ℤ) ^ 2 * hv

end OMA.R_oeis_a281977_R3
