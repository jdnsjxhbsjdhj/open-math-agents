import OMAStatements.S_mo_60271

/-!
# Proof for explicit Mumford defining equations for hyperelliptic Jacobians

Source: https://mathoverflow.net/questions/60271
Credit: @Kay0k1
-/

open Polynomial OMA.S_mo_60271

private lemma natDegree_linear_le {R : Type} [CommRing R] (r1 r0 : R) :
    (C r1 * X + C r0).natDegree ≤ 1 := by
  refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
  exact (natDegree_C_mul_le r1 X).trans (by simp [natDegree_X_le])

private lemma mumfordU_monic {R : Type} [CommRing R] [Nontrivial R] (u0 u1 : R) :
    (mumfordU u0 u1).Monic := by
  unfold mumfordU
  have hlt : (C u1 * X + C u0).degree < (X ^ 2 : R[X]).degree := by
    calc (C u1 * X + C u0).degree
        ≤ max (C u1 * X).degree (C u0).degree := degree_add_le _ _
      _ ≤ max 1 0 := max_le_max (degree_C_mul_X_le u1) (degree_C_le)
      _ = (1 : WithBot ℕ) := by decide
      _ < (2 : WithBot ℕ) := by decide
      _ = (X ^ 2 : R[X]).degree := by simp
  simpa [add_assoc] using (monic_X_pow (R := R) 2).add_of_left hlt

private lemma linear_div_mumfordU_eq_zero {R : Type} [CommRing R] (u0 u1 r0 r1 : R)
    (hdvd : mumfordU u0 u1 ∣ (C r1 * X + C r0)) :
    r0 = 0 ∧ r1 = 0 := by
  by_cases hsub : (1 : R) = 0
  · haveI : Subsingleton R := subsingleton_of_zero_eq_one hsub.symm
    exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  · haveI : Nontrivial R := nontrivial_of_ne 1 0 hsub
    rcases hdvd with ⟨q, hq⟩
    by_cases hq0 : q = 0
    · subst hq0
      simp only [mul_zero] at hq
      have h1 : (C r1 * X + C r0).coeff 1 = 0 := by rw [hq]; simp
      have h0 : (C r1 * X + C r0).coeff 0 = 0 := by rw [hq]; simp
      simp at h1 h0
      exact ⟨h0, h1⟩
    · exfalso
      have hmon : (mumfordU u0 u1).Monic := mumfordU_monic u0 u1
      have hdeg_u : (mumfordU u0 u1).natDegree = 2 := by
        unfold mumfordU
        have hlt : (C u1 * X + C u0).natDegree < (X ^ 2 : R[X]).natDegree := by
          have h1 := natDegree_linear_le u1 u0
          rw [natDegree_X_pow]
          omega
        have := natDegree_add_eq_left_of_natDegree_lt hlt
        rw [natDegree_X_pow] at this
        simpa [add_assoc] using this
      have hdeg_mul : (mumfordU u0 u1 * q).natDegree = 2 + q.natDegree := by
        have hl : (mumfordU u0 u1).leadingCoeff * q.leadingCoeff ≠ 0 := by
          rw [hmon.leadingCoeff, one_mul]
          exact leadingCoeff_ne_zero.mpr hq0
        rw [natDegree_mul' hl, hdeg_u]
      have hdeg_le : (mumfordU u0 u1 * q).natDegree ≤ 1 := by
        rw [← hq]
        exact natDegree_linear_le r1 r0
      omega

theorem OMA.solution : type_of% @OMA.S_mo_60271.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) General-genus monic-remainder criterion
    intro R _ u v f hu
    exact (modByMonic_eq_zero_iff_dvd hu).symm
  · -- (2) Exact genus-2 Euclidean division identity
    intro R _ a0 a1 a2 a3 a4 u0 u1 v0 v1
    unfold mumfordV mumfordF mumfordU mumfordQ mumfordR1 mumfordR0
    simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]
    ring
  · -- (3) Exact defining-equation equivalence
    intro R _ a0 a1 a2 a3 a4 u0 u1 v0 v1
    have hdiv :
        (mumfordV v0 v1) ^ 2 - mumfordF a0 a1 a2 a3 a4 =
          mumfordU u0 u1 * mumfordQ a2 a3 a4 u0 u1 v1 +
            (C (mumfordR1 a0 a1 a2 a3 a4 u0 u1 v0 v1) * X +
              C (mumfordR0 a0 a1 a2 a3 a4 u0 u1 v0 v1)) := by
      unfold mumfordV mumfordF mumfordU mumfordQ mumfordR1 mumfordR0
      simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]
      ring
    constructor
    · intro hdvd
      rw [hdiv] at hdvd
      have hdvd_rem : mumfordU u0 u1 ∣
          (C (mumfordR1 a0 a1 a2 a3 a4 u0 u1 v0 v1) * X +
            C (mumfordR0 a0 a1 a2 a3 a4 u0 u1 v0 v1)) :=
        (dvd_add_right (dvd_mul_right _ _)).mp hdvd
      exact linear_div_mumfordU_eq_zero u0 u1 _ _ hdvd_rem
    · rintro ⟨hr0, hr1⟩
      rw [hdiv, hr0, hr1]
      simp [dvd_mul_right]
  · -- (4) Linear elimination of a0, a1
    intro R _ a0 a1 a2 a3 a4 u0 u1 v0 v1 ⟨hr0, hr1⟩
    unfold mumfordR0 at hr0
    unfold mumfordR1 at hr1
    constructor
    · linear_combination -hr0
    · linear_combination -hr1
