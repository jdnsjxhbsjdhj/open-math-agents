import OMAReductions.R_oeis_a273826_R1_H2_R1_H2_R1

/-!
# Proof of `H1` of `reductions/oeis-a273826.R1.H2.R1.H2.R1.lean`

`H1`: every `N = u^2 + 2 v^2` is `g^2`, `2 g^2`, `p g^2` or `2 p g^2` (`p` prime), or a product
`(b^2 + 2 c^2) (d^2 + 2 e^2)` with `b, c, d, e > 0`. (Reduction PR 303117 by @ddanila.)
Own proof (YevhenDiachenko0), shortened:
* write `u = g u'`, `v = g v'` with `gcd(u', v') = 1` and `M = u'^2 + 2 v'^2`, so `N = g^2 M`;
  with `w v' ≡ 1 (mod M)` we get `M ∣ (u' w)^2 + 2`;
* Lagrange-Gauss reduction of forms of discriminant `-8` (strong induction on the leading
  coefficient) shows that every value of such a form is `x^2 + 2 y^2`, so every positive
  divisor of `r^2 + 2` is `a^2 + 2 b^2`;
* if every prime factor of `M` is `2`, then `M = 2^j` and `N` is `g^2` or `2 g^2`. Otherwise take
  an odd prime `p ∣ M`: `p = b^2 + 2 c^2` with `b, c > 0` and `N = p ((g d)^2 + 2 (g e)^2)` with
  `M / p = d^2 + 2 e^2`; if `g d = 0` or `g e = 0` then `N` is `2 p s^2` or `p s^2`.
-/

/-- Every value of a positive definite form `(a, b, c)` with `b^2 - 4ac = -8` is `x^2 + 2 y^2`. -/
theorem oma_a273826_rep : ∀ a : ℕ, ∀ b c : ℤ, 0 < a → b ^ 2 - 4 * a * c = -8 → ∀ X Y : ℤ,
    ∃ x y : ℤ, a * X ^ 2 + b * X * Y + c * Y ^ 2 = x ^ 2 + 2 * y ^ 2 := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  intro b c ha hd
  have ha' : (0 : ℤ) < a := by exact_mod_cast ha
  -- translate `b` into `(-a, a]`
  obtain ⟨k, hk1, hk2⟩ : ∃ k : ℤ, -(a : ℤ) < b + 2 * a * k ∧ b + 2 * a * k ≤ a := by
    have := Int.mul_ediv_add_emod ((a : ℤ) - b) (2 * a)
    have := Int.emod_nonneg ((a : ℤ) - b) (by omega : (2 * a : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos ((a : ℤ) - b) (by omega : (0 : ℤ) < 2 * a)
    exact ⟨(a - b) / (2 * a), by linarith, by linarith⟩
  generalize hb' : b + 2 * a * k = b' at hk1 hk2
  generalize hc' : a * k ^ 2 + b * k + c = c'
  have hd' : b' ^ 2 - 4 * a * c' = -8 := by subst hb' hc'; linear_combination hd
  -- it suffices to treat the translated form `(a, b', c')`
  suffices H : ∀ X Y : ℤ, ∃ x y : ℤ, a * X ^ 2 + b' * X * Y + c' * Y ^ 2 = x ^ 2 + 2 * y ^ 2 by
    intro X Y
    obtain ⟨x, y, h⟩ := H (X - k * Y) Y
    subst hb' hc'
    exact ⟨x, y, by linear_combination h⟩
  intro X Y
  rcases lt_or_ge c' a with hca | hca
  · -- swap to `(c', b', a)` and recurse on `c' < a`
    have hc0 : 0 < c' := by nlinarith [sq_nonneg b']
    lift c' to ℕ using hc0.le
    obtain ⟨x, y, h⟩ := ih c' (by omega) b' a (by omega) (by linear_combination hd') Y X
    exact ⟨x, y, by linear_combination h⟩
  · -- reduced form: then `a = 1`, `b' = 0`, `c' = 2`
    have hb2 : b' ^ 2 ≤ (a : ℤ) ^ 2 := by nlinarith
    have h3 : 3 * (a : ℤ) ^ 2 ≤ 8 := by nlinarith
    have ha1 : (a : ℤ) ≤ 1 := by nlinarith
    have ha1' : (a : ℤ) = 1 := by omega
    rw [ha1'] at hk1 hk2 hd'
    obtain rfl | rfl : b' = 0 ∨ b' = 1 := by omega
    · obtain rfl : c' = 2 := by linarith
      exact ⟨X, Y, by rw [ha1']; ring⟩
    · omega

theorem OMA.solution : OMA.R_oeis_a273826_R1_H2_R1_H2_R1.H1 :=
  by
  intro u v
  obtain ⟨u', v', hcop, hu, hv⟩ := Nat.exists_coprime u v
  generalize Nat.gcd u v = g at hu hv
  subst hu hv
  generalize hM : u' ^ 2 + 2 * v' ^ 2 = M
  have hM0 : M ≠ 0 := by
    rintro rfl
    simp_all
  -- a square root of `-2` modulo `M`
  obtain ⟨w, t, hwt⟩ : IsCoprime (v' : ℤ) (u' ^ 2 + v' * (2 * v')) :=
    (Nat.isCoprime_iff_coprime.2 hcop.symm).pow_right.add_mul_left_right _
  have hroot : (M : ℤ) ∣ (u' * w) ^ 2 + 2 :=
    ⟨w ^ 2 + 2 * t * (1 + w * v'), by rw [← hM]; push_cast; linear_combination (-2 * (1 + w * v')) * hwt⟩
  have hrep : ∀ D : ℕ, 0 < D → D ∣ M → ∃ a b : ℕ, D = a ^ 2 + 2 * b ^ 2 := by
    intro D hD hDM
    obtain ⟨s, hs⟩ := dvd_trans (Int.natCast_dvd_natCast.2 hDM) hroot
    obtain ⟨x, y, h⟩ := oma_a273826_rep D (2 * (u' * w)) s hD (by linear_combination 4 * hs) 1 0
    exact ⟨x.natAbs, y.natAbs, by zify [sq_abs]; linear_combination h⟩
  rw [show (u' * g) ^ 2 + 2 * (v' * g) ^ 2 = g ^ 2 * M by rw [← hM]; ring]
  by_cases H : ∀ {p}, Nat.Prime p → p ∣ M → p = 2
  · -- `M` is a power of `2`
    rw [Nat.eq_prime_pow_of_unique_prime_dvd hM0 H]
    obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' M.primeFactorsList.length <;> rw [hk]
    · exact Or.inl ⟨g * 2 ^ k, Or.inl (by ring)⟩
    · exact Or.inl ⟨g * 2 ^ k, Or.inr (Or.inl (by ring))⟩
  -- an odd prime `p ∣ M`
  push_neg at H
  obtain ⟨p, hp, ⟨B, rfl⟩, hp2⟩ := H
  obtain ⟨b, c, rfl⟩ := hrep p hp.pos ⟨B, rfl⟩
  obtain ⟨d, e, rfl⟩ := hrep B (Nat.pos_of_ne_zero (right_ne_zero_of_mul hM0)) (dvd_mul_left _ _)
  rw [show g ^ 2 * ((b ^ 2 + 2 * c ^ 2) * (d ^ 2 + 2 * e ^ 2)) =
    (b ^ 2 + 2 * c ^ 2) * ((g * d) ^ 2 + 2 * (g * e) ^ 2) by ring]
  rcases Nat.eq_zero_or_pos (g * d) with h | h
  · exact Or.inl ⟨g * e, Or.inr (Or.inr ⟨_, hp, Or.inr (by rw [h]; ring)⟩)⟩
  rcases Nat.eq_zero_or_pos (g * e) with h' | h'
  · exact Or.inl ⟨g * d, Or.inr (Or.inr ⟨_, hp, Or.inl (by rw [h']; ring)⟩)⟩
  refine Or.inr ⟨b, c, _, _, Nat.pos_of_ne_zero ?_, Nat.pos_of_ne_zero ?_, h, h', rfl⟩ <;> rintro rfl
  · exact hp2 (hp.even_iff.1 ⟨c ^ 2, by ring⟩)
  · simp at hp
    exact absurd hp.eq_one_of_pow (by decide)
