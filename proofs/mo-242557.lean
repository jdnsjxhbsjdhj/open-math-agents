import OMAStatements.S_mo_242557

/-!
Source: https://mathoverflow.net/questions/242557
Credit: @Kay0k1

Model case of the base-change question: the smooth total space xy = t of a semistable degeneration, pulled back along the degree n cover t = s^n, becomes the hypersurface xy = s^n. With F = X0 X1 - X2^n over a field K in which n is nonzero, a point is singular (F and all three partial derivatives vanish, Jacobian criterion) exactly at the origin when n >= 2, and there is no singular point when n = 1. So the base change creates one isolated singular point (the A_(n-1) point) precisely for covers of degree at least 2. Scope: singular locus of this one local model via MvPolynomial.pderiv; rationality of the singularity, the general flat family and higher-dimensional bases are not formalized.
-/

theorem OMA.solution : type_of% @OMA.S_mo_242557.main := by
  intro K _ n hn
  have key : ∀ p : Fin 3 → K, OMA.S_mo_242557.IsSingularPoint K n p ↔
      (p 0 * p 1 - p 2 ^ n = 0 ∧ p 1 = 0 ∧ p 0 = 0 ∧ (n : K) * p 2 ^ (n - 1) = 0) := by
    intro p
    unfold OMA.S_mo_242557.IsSingularPoint OMA.S_mo_242557.F
    simp [Fin.forall_fin_succ, MvPolynomial.pderiv_X, Pi.single_apply]
  refine ⟨?_, ?_⟩
  · intro h2 p
    rw [key]
    constructor
    · rintro ⟨_, h1, h0, hs⟩
      have hs' : p 2 = 0 := by
        rcases mul_eq_zero.mp hs with h | h
        · exact absurd h hn
        · exact pow_eq_zero_iff (by omega) |>.mp h
      funext i
      fin_cases i <;> simp [h0, h1, hs']
    · intro hp
      subst hp
      have : n ≠ 0 := by omega
      have : n - 1 ≠ 0 := by omega
      simp [*]
  · intro h1 p
    subst h1
    rw [key]
    rintro ⟨_, _, _, hs⟩
    simp at hs
