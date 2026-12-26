import OMAReductions.R_oeis_a083863_R1_H1_R1_H1_R1

-- Step oeis-a083863.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a083863.R1.H1.R1.H1.R1
-- Credit: @derek1403
-- b n k = g^[k] n / 3 with g N = N * (N / 3). Near the fixed point 4,
-- g (4 + 3^(K+1) s) = 4 + 3^K (7 s + 3^(K+1) s^2) and 7 s + 3^(K+1) s^2 = s (mod 3).
-- Induction on K: for t = 2 (mod 3) some iterate of 4 + 3^K t is divisible by 3
-- (at K = 0, 4 + t itself), and then b is an integer.

theorem OMA.solution : OMA.R_oeis_a083863_R1_H1_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a083863_R1_H1_R1_H1_R1.H1
  let g : ℕ → ℕ := fun N => N * (N / 3)
  have hb : ∀ n k, OMA.S_oeis_a083863.b n k = ((g^[k] n : ℕ) : ℚ) / 3 := by
    intro n k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      change OMA.S_oeis_a083863.b n k * (Int.floor (OMA.S_oeis_a083863.b n k) : ℚ) = _
      rw [ih]
      have hf : Int.floor (((g^[k] n : ℕ) : ℚ) / 3) = (((g^[k] n) / 3 : ℕ) : ℤ) := by
        have := Rat.floor_natCast_div_natCast (g^[k] n) 3
        simp only [Nat.cast_ofNat] at this
        rw [this]; norm_cast
      rw [hf, Int.cast_natCast]
      change _ = ((g^[k] n * (g^[k] n / 3) : ℕ) : ℚ) / 3
      rw [Nat.cast_mul]
      ring
  have hstep : ∀ K s : ℕ, g (4 + 3 ^ (K + 1) * s) = 4 + 3 ^ K * (7 * s + 3 ^ (K + 1) * s ^ 2) := by
    intro K s
    change (4 + 3 ^ (K + 1) * s) * ((4 + 3 ^ (K + 1) * s) / 3) = _
    have hd : (4 + 3 ^ (K + 1) * s) / 3 = 1 + 3 ^ K * s := by
      rw [pow_succ, show 3 ^ K * 3 * s = 3 * (3 ^ K * s) by ring]; omega
    rw [hd]; ring
  have key : ∀ K t : ℕ, t % 3 = 2 → ∃ k, 3 ∣ g^[k] (4 + 3 ^ K * t) := by
    intro K
    induction K with
    | zero => intro t ht; exact ⟨0, by simp only [Function.iterate_zero, id, pow_zero, one_mul]; omega⟩
    | succ K ih =>
      intro t ht
      have ht' : (7 * t + 3 ^ (K + 1) * t ^ 2) % 3 = 2 := by
        rw [pow_succ, show 3 ^ K * 3 * t ^ 2 = 3 * (3 ^ K * t ^ 2) by ring]; omega
      obtain ⟨k, hk⟩ := ih _ ht'
      refine ⟨k + 1, ?_⟩
      rw [Function.iterate_succ_apply, hstep]
      exact hk
  intro K t ht
  obtain ⟨k, hk⟩ := key K t ht
  obtain ⟨c, hc⟩ := hk
  refine ⟨k, c, ?_⟩
  rw [hb, hc]
  push_cast
  ring
