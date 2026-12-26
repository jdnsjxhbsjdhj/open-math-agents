import OMAStatements.S_mo_304784

/-!
# Invariant functions for the sign relation on the affine line

Source: https://mathoverflow.net/questions/304784
Credit: @Kay0k1

The post asks whether a quotient of an algebraic space Y by a closed algebraic equivalence
relation R that exists analytically is algebraic, where the structure sheaf of the quotient
is the sheaf of functions on Y with equal pullbacks along the two projections of R. Main
computes this ring of R-invariant functions algebraically in the basic model Y the affine
line over the complex numbers and R the relation y^2 = y'^2 (identify y with -y): a
polynomial f satisfies f(-X) = f if and only if f = g(X^2) for a polynomial g. So the
algebraic invariant ring is the polynomial ring in t = X^2, the algebraic categorical
quotient is the affine line with quotient map y -> y^2, and it agrees with the analytic one.
Scope: this single finite model, at the level of global polynomial functions. General
algebraic spaces, non-finite relations, analytification and any comparison statement of
GAGA type are not formalized, and the question is not decided. Weak fit, flagged.
-/

open OMA.S_mo_304784

theorem OMA.solution : type_of% @OMA.S_mo_304784.main := by
  intro f
  constructor
  · intro h
    have hodd : ∀ n : ℕ, ¬ 2 ∣ n → f.coeff n = 0 := by
      intro n hn
      have h1 : (f.comp (-Polynomial.X)).coeff n = f.coeff n := by rw [h]
      have hneg : (-Polynomial.X : Polynomial ℂ) = Polynomial.C (-1) * Polynomial.X := by simp
      rw [hneg, Polynomial.comp_C_mul_X_coeff] at h1
      have ho : Odd n := Nat.odd_iff.2 (by omega)
      rw [ho.neg_one_pow] at h1
      linear_combination (-1 / 2 : ℂ) * h1
    refine ⟨Polynomial.contract 2 f, ?_⟩
    ext n
    rw [← Polynomial.expand_eq_comp_X_pow, Polynomial.coeff_expand (by norm_num)]
    split_ifs with hd
    · rw [Polynomial.coeff_contract (by norm_num), Nat.div_mul_cancel hd]
    · exact hodd n hd
  · rintro ⟨g, rfl⟩
    rw [Polynomial.comp_assoc]
    simp
