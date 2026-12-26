import OMAReductions.R_oeis_a347824_R2

-- Credit: @longvvy
/-!
# Binary quadratic form reduction for `oeis-a347824.R2.H1`

Any divisor `d > 0` of `r^2 + 23` is represented by the positive-definite
binary quadratic form `d x^2 + 2 r x y + c y^2` of discriminant `-92`.
Gaussian reduction reaches a reduced form `a x^2 + b x y + c y^2` with
`1 ≤ a ≤ 5`, `|b| ≤ a ≤ c`, and `4 a c - b^2 = 92`, leaving only the seven
forms `(1,0,23)`, `(2,±2,12)`, `(3,±2,8)`, and `(4,±2,6)`, each of which
satisfies an explicit identity `16 (a x^2 + b x y + c y^2) = z^2 + 23 w^2`.
-/

namespace OMA.P_oeis_a347824_R2_H1

private lemma reduced_rep {a b c x y : ℤ}
    (ha : 0 < a) (hac : a ≤ c) (hb1 : -a ≤ b) (hb2 : b ≤ a)
    (hdisc : 4 * a * c - b ^ 2 = 92) :
    ∃ z w : ℤ, z ^ 2 + 23 * w ^ 2 = 16 * (a * x ^ 2 + b * x * y + c * y ^ 2) := by
  have h3a : 3 * a ^ 2 ≤ 92 := by nlinarith
  have ha5 : a ≤ 5 := by nlinarith
  interval_cases a <;> interval_cases b
  all_goals
    try (exfalso; omega)
  · -- (1, 0, 23)
    have hc : c = 23 := by omega
    subst hc
    exact ⟨4 * x, 4 * y, by ring⟩
  · -- (2, -2, 12)
    have hc : c = 12 := by omega
    subst hc
    exact ⟨3 * x + 10 * y, x - 2 * y, by ring⟩
  · -- (2, 2, 12)
    have hc : c = 12 := by omega
    subst hc
    exact ⟨3 * x - 10 * y, x + 2 * y, by ring⟩
  · -- (3, -2, 8)
    have hc : c = 8 := by omega
    subst hc
    exact ⟨5 * x + 6 * y, x - 2 * y, by ring⟩
  · -- (3, 2, 8)
    have hc : c = 8 := by omega
    subst hc
    exact ⟨5 * x - 6 * y, x + 2 * y, by ring⟩
  · -- (4, -2, 6)
    have hc : c = 6 := by omega
    subst hc
    exact ⟨8 * x - 2 * y, 2 * y, by ring⟩
  · -- (4, 2, 6)
    have hc : c = 6 := by omega
    subst hc
    exact ⟨8 * x + 2 * y, 2 * y, by ring⟩

private lemma form_rep :
    ∀ n : ℕ, ∀ a b c x y : ℤ, a = n → 0 < a → 0 < c → 4 * a * c - b ^ 2 = 92 →
      ∃ z w : ℤ, z ^ 2 + 23 * w ^ 2 = 16 * (a * x ^ 2 + b * x * y + c * y ^ 2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b c x y han ha hc hdisc
    let q : ℤ := (b + a) / (2 * a)
    let b' : ℤ := b - 2 * a * q
    let c' : ℤ := a * q ^ 2 - b * q + c
    let x' : ℤ := x + q * y
    have h2a : 0 < 2 * a := by omega
    have hmod_lo : 0 ≤ (b + a) % (2 * a) := Int.emod_nonneg _ (by omega)
    have hmod_hi : (b + a) % (2 * a) < 2 * a := Int.emod_lt_of_pos _ h2a
    have hdiv : (b + a) % (2 * a) + 2 * a * q = b + a := Int.emod_add_mul_ediv (b + a) (2 * a)
    have hb'_lo : -a ≤ b' := by dsimp only [b']; omega
    have hb'_hi : b' ≤ a := by dsimp only [b']; omega
    have hdisc' : 4 * a * c' - b' ^ 2 = 92 := by
      dsimp only [b', c']
      linarith [show 4 * a * (a * q ^ 2 - b * q + c) - (b - 2 * a * q) ^ 2 =
        4 * a * c - b ^ 2 by ring]
    have hc'_pos : 0 < c' := by nlinarith
    have hval : a * x' ^ 2 + b' * x' * y + c' * y ^ 2 = a * x ^ 2 + b * x * y + c * y ^ 2 := by
      dsimp only [b', c', x']
      ring
    by_cases hca : c' < a
    · obtain ⟨z, w, hzw⟩ := ih c'.toNat (by omega) c' b' a y x' (by omega) hc'_pos ha
        (by linarith)
      refine ⟨z, w, ?_⟩
      rw [hzw, ← hval]
      ring
    · obtain ⟨z, w, hzw⟩ := reduced_rep (x := x') (y := y) ha (by omega) hb'_lo hb'_hi hdisc'
      exact ⟨z, w, by rw [hzw, hval]⟩

theorem solution : OMA.R_oeis_a347824_R2.H1 := by
  intro d r hd hr
  obtain ⟨c, hc⟩ := hr
  have hc_pos : 0 < c := by
    by_contra h
    have hc0 : c = 0 := by omega
    rw [hc0, mul_zero] at hc
    omega
  have hdisc : 4 * (d : ℤ) * (c : ℤ) - (2 * (r : ℤ)) ^ 2 = 92 := by
    have hc' : (r : ℤ) ^ 2 + 23 = (d : ℤ) * (c : ℤ) := by exact_mod_cast hc
    linarith
  obtain ⟨z, w, hzw⟩ := form_rep d (d : ℤ) (2 * (r : ℤ)) (c : ℤ) 1 0 rfl
    (by exact_mod_cast hd) (by exact_mod_cast hc_pos) hdisc
  refine ⟨z.natAbs, w.natAbs, ?_⟩
  have hInt : ((z.natAbs ^ 2 + 23 * w.natAbs ^ 2 : ℕ) : ℤ) = ((16 * d : ℕ) : ℤ) := by
    push_cast
    rw [sq_abs, sq_abs, hzw]
    ring
  exact_mod_cast hInt

end OMA.P_oeis_a347824_R2_H1

theorem OMA.solution : OMA.R_oeis_a347824_R2.H1 :=
  OMA.P_oeis_a347824_R2_H1.solution
