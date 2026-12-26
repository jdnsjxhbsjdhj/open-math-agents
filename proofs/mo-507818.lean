import OMAStatements.S_mo_507818

/-!
Source: https://mathoverflow.net/questions/507818
Credit: @Kay0k1

Smoothness and dimension of strata of quadratic differentials of a given type on a compact Riemann surface.
Tangent space constraint for the stratum of differentials with zero divisor sum n_i p_i.
Locally a member of the stratum is q = c * prod f_i^(n_i) with f_i a local equation of the moving zero p_i.
Proved: for any derivation D (differentiation along a parameter of a family inside the stratum),
prod f_i^(n_i - 1) divides D q. Hence every first-order deformation along the stratum vanishes to order n_i - 1
at p_i, i.e. the tangent space lies in H^0(K^2(-sum (n_i - 1) p_i)).
Not proved: algebraicity, the dimension formula and smoothness (these need Riemann-Roch and a surjectivity argument).
-/

theorem OMA.solution : type_of% @OMA.S_mo_507818.main := by
  intro R A _ _ _ D ι s f n c
  classical
  have hP : (∏ i ∈ s, f i ^ (n i - 1)) ∣ (∏ i ∈ s, f i ^ n i) ∧
      (∏ i ∈ s, f i ^ (n i - 1)) ∣ D (∏ i ∈ s, f i ^ n i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      have hpow : f i ^ (n i - 1) ∣ f i ^ n i := pow_dvd_pow _ (Nat.sub_le _ _)
      refine ⟨mul_dvd_mul hpow ih.1, ?_⟩
      rw [D.leibniz, D.leibniz_pow, smul_eq_mul, smul_eq_mul, smul_eq_mul, nsmul_eq_mul]
      apply dvd_add
      · exact mul_dvd_mul hpow ih.2
      · rw [mul_comm]
        exact mul_dvd_mul ih.1 (Dvd.dvd.mul_left (dvd_mul_right _ _) _)
  rw [D.leibniz, smul_eq_mul, smul_eq_mul]
  exact dvd_add (Dvd.dvd.mul_left hP.2 _) (Dvd.dvd.mul_right hP.1 _)
