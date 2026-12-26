import OMAStatements.S_mo_431797
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_431797.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y h
    have hd : (x.gcd y : ℤ) ≠ 0 := by exact_mod_cast (Int.gcd_pos_iff.2 h).ne'
    have e := Int.gcd_eq_gcd_ab x y
    obtain ⟨x', hx⟩ := Int.gcd_dvd_left x y
    obtain ⟨y', hy⟩ := Int.gcd_dvd_right x y
    generalize (x.gcd y : ℤ) = d, x.gcdA y = a, x.gcdB y = b at *
    subst hx hy
    simp only [Int.mul_ediv_cancel_left _ hd]
    refine ⟨a, b, by linarith, mul_left_cancel₀ hd (by linarith), by ring, fun u v =>
      ⟨fun huv => ⟨a * v - b * u, mul_left_cancel₀ hd (by linear_combination u * e + a * huv),
        mul_left_cancel₀ hd (by linear_combination v * e + b * huv)⟩, by rintro ⟨k, rfl, rfl⟩; ring⟩⟩
  · intro A B C hA hD
    obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 < s ∧ s ^ 2 = A := ⟨√A, Real.sqrt_pos.2 hA, Real.sq_sqrt hA.le⟩
    obtain ⟨b, rfl⟩ : ∃ b : ℝ, s * b = B := ⟨B / s, mul_div_cancel₀ B hs.ne'⟩
    have hw := Real.sq_sqrt (show 0 ≤ C - b ^ 2 by nlinarith [pow_pos hs 2])
    exact ⟨s, 0, b, √(C - b ^ 2), by linear_combination s ^ 2 * hw,
      fun m n => by linear_combination n ^ 2 * hw⟩
  · intro A B C hA hAC hB
    have I : ∀ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) → (1 : ℝ) ≤ m ^ 2 - |(m : ℝ) * n| + n ^ 2 := fun m n h => by
      have : 0 < m ^ 2 + n ^ 2 := by rcases h with h | h <;> positivity
      exact_mod_cast (show (1 : ℤ) ≤ m ^ 2 - |m * n| + n ^ 2 by
        nlinarith [sq_nonneg (|m| - |n|), abs_mul m n, sq_abs m, sq_abs n])
    have F : ∀ m n : ℤ, -(A * |(m : ℝ) * n|) ≤ 2 * B * m * n := fun m n => by
      nlinarith [neg_abs_le (B * (m * n)), abs_mul B (m * n), abs_nonneg ((m : ℝ) * n)]
    exact ⟨fun m n h => by nlinarith [I m n h, F m n], fun m n h => by
      nlinarith [I m n (.inr h), F m n,
        (mod_cast (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs h) : (1 : ℝ) ≤ n ^ 2)],
      by nlinarith [abs_nonneg B, sq_abs B]⟩
  · intro A B C hA hD
    let Q (m n : ℤ) : ℝ := A * m ^ 2 + 2 * B * m * n + C * n ^ 2
    have hC : 0 < C := by nlinarith [sq_nonneg B]
    have hQ : ∀ m n : ℤ, (A * C - B ^ 2) * (m ^ 2 + n ^ 2) ≤ (A + C) * Q m n := fun m n => by
      simp only [Q]; nlinarith [sq_nonneg (A * m + B * n), sq_nonneg (B * m + C * n)]
    have hP : ∀ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) → 0 < Q m n := fun m n h => by
      nlinarith [hQ m n, mul_pos hD (show (0 : ℝ) < m ^ 2 + n ^ 2 by rcases h with h | h <;> positivity)]
    obtain ⟨R, hR⟩ := exists_int_gt (A * (A + C) / (A * C - B ^ 2))
    rw [div_lt_iff₀ hD] at hR
    obtain ⟨⟨p, r⟩, ⟨hpr, hpA⟩, hmin⟩ := Set.exists_min_image
      {x : ℤ × ℤ | (x.1 ≠ 0 ∨ x.2 ≠ 0) ∧ Q x.1 x.2 ≤ A} (fun x => Q x.1 x.2)
      (((Set.finite_Icc (-R) R).prod (Set.finite_Icc (-R) R)).subset (by
        rintro ⟨m, n⟩ ⟨-, h : Q m n ≤ A⟩
        have : m ^ 2 + n ^ 2 < R := by exact_mod_cast (by nlinarith [hQ m n] : (m : ℝ) ^ 2 + n ^ 2 < R)
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
          nlinarith [Int.le_self_sq m, Int.le_self_sq (-m), Int.le_self_sq n, Int.le_self_sq (-n)]))
      ⟨(1, 0), .inl one_ne_zero, by simp [Q]⟩
    have hm : ∀ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) → Q p r ≤ Q m n := fun m n h =>
      not_lt.1 fun h' => h'.not_ge (hmin (m, n) ⟨h, h'.le.trans hpA⟩)
    obtain ⟨g, p, r, hg0, hg, rfl, rfl⟩ := @Int.exists_gcd_one' p r (Int.gcd_pos_iff.2 hpr)
    replace hpr : p ≠ 0 ∨ r ≠ 0 := by contrapose! hpr; simp [hpr]
    have hq : Q p r ≤ Q (p * g) (r * g) := by
      have := hP p r hpr
      push_cast [Q] at this ⊢
      nlinarith [one_le_pow₀ (n := 2) (Nat.one_le_cast.2 hg0 : (1 : ℝ) ≤ g)]
    replace hm := fun m n h => hq.trans (hm m n h)
    have hr : ∀ y a : ℝ, 0 < a → ∃ k : ℤ, 2 * |y - a * k| ≤ a := fun y a ha => ⟨round (y / a), by
      rw [show y - a * round (y / a) = a * (y / a - round (y / a)) by
        rw [mul_sub, mul_div_cancel₀ _ ha.ne'], abs_mul, abs_of_pos ha]
      nlinarith [abs_sub_round (y / a)]⟩
    obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.2 hg
    obtain ⟨k, hk⟩ := hr (A * p * -v + B * (p * u + -v * r) + C * r * u) _ (hP p r hpr)
    have hd : p * (u - k * r) - (-v - k * p) * r = 1 := by linear_combination huv
    have h2 := congrArg (fun x : ℤ => (x : ℝ) ^ 2) hd
    refine ⟨p, -v - k * p, r, u - k * r, hd, hP p r hpr, hm _ _ (by contrapose! hd; simp [hd]), ?_, ?_, hm⟩
    · convert hk using 3
      push_cast [Q]
      ring
    · push_cast at h2 ⊢
      linear_combination (A * C - B ^ 2) * h2
