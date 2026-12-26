import OMAStatements.S_mo_487260

/-!
Source: https://mathoverflow.net/questions/487260
Credit: @Kay0k1

Canonical divisor and blow-ups.
Intersection-theoretic content of the exercise and of its singular (semistable) variant.
(1) Regular centre: with K' = pi^*K + E, strict transform G' = pi^*G - mu E, E.E = -1 and E orthogonal to pullbacks,
one gets K'.G' = K.G + mu and G'.G' = G.G - mu^2.
(2) Node of thickness e = n + 1 (an A_n point): on the minimal resolution, a chain of n rational (-2)-curves, the
discrepancies a_i in K' = pi^*K + sum a_i E_i satisfy 2 a_i = a_(i-1) + a_(i+1) with a_0 = a_(n+1) = 0 by
adjunction, and this forces all a_i = 0. So the resolution is crepant and no +E term appears; statement (a) does
not carry over verbatim to singular centres.
Not proved: existence of the pullback and of the canonical divisor on the arithmetic surface, and the adjunction
inputs themselves.
-/

theorem OMA.solution : type_of% @OMA.S_mo_487260.main := by
  constructor
  · intro M N _ _ b b' π E K Γ μ hsym hπ hE hEE
    have hE' : ∀ x, b' E (π x) = 0 := by
      intro x
      rw [hsym]
      exact hE x
    constructor
    · simp only [map_add, map_sub, map_zsmul, AddMonoidHom.add_apply, hπ, hE, hE', hEE]
      simp
    · simp only [map_add, map_sub, map_zsmul, AddMonoidHom.sub_apply, AddMonoidHom.smul_apply,
        hπ, hE, hE', hEE]
      simp
      ring
  · intro n a h0 hn hrec
    have hlin : ∀ i, i ≤ n + 1 → a i = (i : ℤ) * a 1 := by
      intro i
      induction i using Nat.strong_induction_on with
      | _ i ih =>
        intro hi
        match i, ih, hi with
        | 0, _, _ => simp [h0]
        | 1, _, _ => simp
        | (j + 2), ih, hi =>
          have r := hrec j (by omega)
          have i1 := ih j (by omega) (by omega)
          have i2 := ih (j + 1) (by omega) (by omega)
          push_cast at i2 ⊢
          linarith
    have h1 : a 1 = 0 := by
      have h := hlin (n + 1) le_rfl
      rw [hn] at h
      have hne : ((n + 1 : ℕ) : ℤ) ≠ 0 := by positivity
      exact (mul_eq_zero.mp h.symm).resolve_left hne
    intro i hi
    rw [hlin i hi, h1, mul_zero]
