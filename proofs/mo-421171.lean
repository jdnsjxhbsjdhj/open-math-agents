import OMAStatements.S_mo_421171

open OMA.S_mo_421171

theorem OMA.solution : type_of% @OMA.S_mo_421171.main := by
  intro R B M N P _ _ _ _ _ _ _ f t g
  constructor
  · intro h
    exact ⟨fun r => by simpa using h (Polynomial.C r), by simpa using h Polynomial.X⟩
  · rintro ⟨hc, ht⟩ p
    have mulBal : ∀ a b : B, Balanced g a → Balanced g b → Balanced g (a*b) := by
      intro a b ha hb m n
      rw [mul_smul, ha, hb, ← mul_smul, mul_comm b a]
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      intro m n
      rw [map_add, add_smul, add_smul, map_add, AddMonoidHom.add_apply, map_add, hp, hq]
    | monomial n r =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      apply mulBal
      · simpa using hc r
      · suffices ∀ k : ℕ, Balanced g (t^k) by simpa using this n
        intro k
        induction k with
        | zero => intro m n; simp
        | succ k ih => rw [pow_succ]; exact mulBal _ _ ih ht
