import OMAStatements.S_mo_278970

/-!
# Finitely many points over the base field, infinitely many over a quadratic extension

Source: https://mathoverflow.net/questions/278970
Credit: @Kay0k1

Proof: infinite descent modulo 3 for a^2 + b^2 = 3 c^2 over the integers, and the rational
parametrisation of the circle scaled by sqrt 3. Scope: conic example only. Partial fit.
-/

open OMA.S_mo_278970

theorem OMA.solution : type_of% @OMA.S_mo_278970.main := by
  have desc : ∀ n : ℕ, ∀ a b c : ℤ, c.natAbs ≤ n → a ^ 2 + b ^ 2 = 3 * c ^ 2 → c = 0 := by
    intro n
    induction n with
    | zero => intro a b c hc _; omega
    | succ k ih =>
      intro a b c hc h
      by_contra hc0
      have hmod : (a * a + b * b) % 3 = 0 := by
        have : a * a + b * b = 3 * c ^ 2 := by rw [← h]; ring
        rw [this]; exact Int.mul_emod_right 3 _
      have h1 : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
      have h2 : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
      rw [Int.add_emod, Int.mul_emod a a, Int.mul_emod b b] at hmod
      have hab : a % 3 = 0 ∧ b % 3 = 0 := by
        rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
          rw [h1, h2] at hmod <;> first | exact ⟨h1, h2⟩ | (exfalso; revert hmod; decide)
      obtain ⟨a', rfl⟩ : ∃ a', a = 3 * a' := ⟨a / 3, by omega⟩
      obtain ⟨b', rfl⟩ : ∃ b', b = 3 * b' := ⟨b / 3, by omega⟩
      have h3 : c ^ 2 = 3 * (a' ^ 2 + b' ^ 2) := by nlinarith
      have hc3 : (3 : ℤ) ∣ c := Int.prime_three.dvd_of_dvd_pow ⟨_, h3⟩
      obtain ⟨c', rfl⟩ := hc3
      have h4 : a' ^ 2 + b' ^ 2 = 3 * c' ^ 2 := by nlinarith
      have h5 := ih a' b' c' (by omega) h4
      subst h5
      simp at hc0
  refine ⟨?_, ?_⟩
  · rintro ⟨x, y, hxy⟩
    have ex : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
    have ey : (y.num : ℚ) = y * y.den := (Rat.mul_den_eq_num y).symm
    have key : (x.num * y.den) ^ 2 + (y.num * x.den) ^ 2 = 3 * ((x.den : ℤ) * y.den) ^ 2 := by
      have hq : ((x.num : ℚ) * y.den) ^ 2 + ((y.num : ℚ) * x.den) ^ 2
          = 3 * ((x.den : ℚ) * y.den) ^ 2 := by
        rw [ex, ey]
        linear_combination ((x.den : ℚ) * y.den) ^ 2 * hxy
      exact_mod_cast hq
    have h0 := desc _ _ _ _ le_rfl key
    have hx : (x.den : ℤ) ≠ 0 := by exact_mod_cast x.den_ne_zero
    have hy : (y.den : ℤ) ≠ 0 := by exact_mod_cast y.den_ne_zero
    exact mul_ne_zero hx hy h0
  · have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs0 : Real.sqrt 3 ≠ 0 := by
      intro h0; rw [h0] at hs; norm_num at hs
    apply Set.infinite_of_injective_forall_mem
      (f := fun t : ℕ => ((Real.sqrt 3 * ((1 - (t : ℝ) ^ 2) / (1 + (t : ℝ) ^ 2)),
        Real.sqrt 3 * (2 * (t : ℝ) / (1 + (t : ℝ) ^ 2))) : ℝ × ℝ))
    · intro s t hst
      have h1 : Real.sqrt 3 * ((1 - (s : ℝ) ^ 2) / (1 + (s : ℝ) ^ 2))
          = Real.sqrt 3 * ((1 - (t : ℝ) ^ 2) / (1 + (t : ℝ) ^ 2)) := congrArg Prod.fst hst
      have h2 := mul_left_cancel₀ hs0 h1
      have hs' : (0 : ℝ) < 1 + (s : ℝ) ^ 2 := by positivity
      have ht' : (0 : ℝ) < 1 + (t : ℝ) ^ 2 := by positivity
      rw [div_eq_div_iff hs'.ne' ht'.ne'] at h2
      have h3 : (s : ℝ) ^ 2 = (t : ℝ) ^ 2 := by nlinarith
      have a0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
      have b0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
      have h4 : (s : ℝ) = t := le_antisymm (by nlinarith) (by nlinarith)
      exact_mod_cast h4
    · intro t
      have ht' : (1 + (t : ℝ) ^ 2) ≠ 0 := by positivity
      have hA : ((1 - (t : ℝ) ^ 2) / (1 + (t : ℝ) ^ 2)) ^ 2
          + (2 * (t : ℝ) / (1 + (t : ℝ) ^ 2)) ^ 2 = 1 := by
        field_simp; ring
      refine ⟨?_, 0, (1 - (t : ℚ) ^ 2) / (1 + (t : ℚ) ^ 2), 0, 2 * (t : ℚ) / (1 + (t : ℚ) ^ 2),
        ?_, ?_⟩
      · show (Real.sqrt 3 * ((1 - (t : ℝ) ^ 2) / (1 + (t : ℝ) ^ 2))) ^ 2
          + (Real.sqrt 3 * (2 * (t : ℝ) / (1 + (t : ℝ) ^ 2))) ^ 2 = 3
        linear_combination (((1 - (t : ℝ) ^ 2) / (1 + (t : ℝ) ^ 2)) ^ 2
          + (2 * (t : ℝ) / (1 + (t : ℝ) ^ 2)) ^ 2) * hs + 3 * hA
      · push_cast; ring
      · push_cast; ring
