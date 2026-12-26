import OMAStatements.S_mo_374025

open OMA.S_mo_374025 Polynomial

theorem twistD_apply (n : ℕ) (z : ℂ) (g : Polynomial ℂ) :
    twistD n z g = derivative g + C ((n : ℂ) / z) * X ^ (n - 1) * g := by
  simp [twistD, mul_assoc]

theorem eigen_rel (n : ℕ) (hn : 2 ≤ n) (z : ℂ) (hz : z ≠ 0) (j : ℕ) :
    -(C z⁻¹ * X ^ n) * X ^ j - C (((j : ℂ) + 1) / n) * X ^ j
      = twistD n z (C (-1 / (n : ℂ)) * X ^ (j + 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hn0 : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero m)
  have e1 : C (-1 / ((m + 1 : ℕ) : ℂ)) * C (((m + 1 : ℕ) : ℂ) / z) = -C z⁻¹ := by
    rw [← C_mul, ← C_neg]
    congr 1
    field_simp
  have e2 : C (-1 / ((m + 1 : ℕ) : ℂ)) * C ((j : ℂ) + 1)
      = -C (((j : ℂ) + 1) / ((m + 1 : ℕ) : ℂ)) := by
    rw [← C_mul, ← C_neg]
    congr 1
    field_simp
  rw [twistD_apply, derivative_C_mul, derivative_X_pow]
  simp only [Nat.add_sub_cancel]
  push_cast
  push_cast at e1 e2
  linear_combination (-(X ^ m * X ^ (j + 1))) * e1 - X ^ j * e2

theorem gm_exact (n : ℕ) (z : ℂ) (hz : z ≠ 0) (g : Polynomial ℂ) :
    -(C z⁻¹ * X ^ n) * twistD n z g - C ((n : ℂ) / z) * X ^ (n - 1) * g
      = twistD n z (-(C z⁻¹ * X ^ n) * g) := by
  have e3 : C (z⁻¹ * (n : ℂ)) = C ((n : ℂ) / z) := by
    congr 1
    field_simp
  rw [twistD_apply, twistD_apply, derivative_mul, derivative_neg, derivative_C_mul_X_pow, e3]
  ring

theorem root_part (n : ℕ) (j : ℕ) (hj : j + 1 < n) :
    Complex.exp (2 * Real.pi * Complex.I * (((j : ℂ) + 1) / n)) ^ n = 1 ∧
    Complex.exp (2 * Real.pi * Complex.I * (((j : ℂ) + 1) / n)) ≠ 1 := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  constructor
  · rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    refine ⟨(j : ℤ) + 1, ?_⟩
    push_cast
    field_simp
  · intro h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨k, hk⟩ := h
    have h0 : (((j : ℂ) + 1) / n - k) * (2 * Real.pi * Complex.I) = 0 := by
      linear_combination hk
    have h1 : ((j : ℂ) + 1) / n - k = 0 := by
      rcases mul_eq_zero.1 h0 with h | h
      · exact h
      · exact absurd h (by simpa using Complex.two_pi_I_ne_zero)
    have h2 : ((j : ℂ) + 1) = k * n := by
      field_simp at h1
      linear_combination h1
    have h3 : ((j : ℤ) + 1) = k * n := by exact_mod_cast h2
    have : (0 : ℤ) < (j : ℤ) + 1 := by omega
    have : (j : ℤ) + 1 < n := by omega
    rcases lt_or_ge k 1 with hk1 | hk1
    · nlinarith
    · nlinarith

theorem disj (n : ℕ) (hn : 2 ≤ n) (z : ℂ) (hz : z ≠ 0) :
    Disjoint (degreeLT ℂ (n - 1)) (LinearMap.range (twistD n z)) := by
  rw [Submodule.disjoint_def]
  rintro r hr ⟨g, rfl⟩
  by_contra hne
  have hg : g ≠ 0 := by
    rintro rfl
    exact hne (map_zero _)
  have hc : ((n : ℂ) / z) ≠ 0 := div_ne_zero (by exact_mod_cast (show n ≠ 0 by omega)) hz
  have hdeg2 : (C ((n : ℂ) / z) * X ^ (n - 1) * g).degree = ((n - 1 + g.natDegree : ℕ) : WithBot ℕ) := by
    rw [degree_mul, degree_C_mul_X_pow _ hc, degree_eq_natDegree hg]
    norm_cast
  have hlt : (derivative g).degree < (C ((n : ℂ) / z) * X ^ (n - 1) * g).degree := by
    refine lt_of_lt_of_le (degree_derivative_lt hg) ?_
    rw [hdeg2, degree_eq_natDegree hg]
    exact_mod_cast (show g.natDegree ≤ n - 1 + g.natDegree by omega)
  rw [mem_degreeLT, twistD_apply, degree_add_eq_right_of_degree_lt hlt, hdeg2] at hr
  have h4 : n - 1 + g.natDegree < n - 1 := by exact_mod_cast hr
  omega

theorem codisj (n : ℕ) (hn : 2 ≤ n) (z : ℂ) (hz : z ≠ 0) :
    Codisjoint (degreeLT ℂ (n - 1)) (LinearMap.range (twistD n z)) := by
  rw [codisjoint_iff, eq_top_iff]
  set S := degreeLT ℂ (n - 1) ⊔ LinearMap.range (twistD n z) with hS
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have e : C (z / n) * C ((n : ℂ) / z) = (1 : Polynomial ℂ) := by
    rw [← C_mul, ← C_1]
    congr 1
    field_simp
  have hX : ∀ m, (X ^ m : Polynomial ℂ) ∈ S := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < n - 1
      · refine Submodule.mem_sup_left (mem_degreeLT.2 ?_)
        rw [degree_X_pow]
        exact_mod_cast hm
      · obtain ⟨k, rfl⟩ : ∃ k, m = (n - 1) + k := ⟨m - (n - 1), by omega⟩
        have h1 : (X ^ (n - 1 + k) : Polynomial ℂ)
            = (z / n) • twistD n z (X ^ k) - ((z / n) * k) • X ^ (k - 1) := by
          rw [twistD_apply, derivative_X_pow, smul_eq_C_mul, smul_eq_C_mul, C_mul]
          linear_combination (-(X ^ (n - 1) * X ^ k)) * e
        rw [h1]
        exact S.sub_mem (S.smul_mem _ (Submodule.mem_sup_right ⟨_, rfl⟩))
          (S.smul_mem _ (ih _ (by omega)))
  intro p _
  rw [p.as_sum_support_C_mul_X_pow]
  refine Submodule.sum_mem _ (fun i _ => ?_)
  rw [← smul_eq_C_mul]
  exact S.smul_mem _ (hX i)

theorem OMA.solution : type_of% @OMA.S_mo_374025.main := by
  intro n hn z hz
  refine ⟨⟨disj n hn z hz, codisj n hn z hz⟩, gm_exact n z hz, fun j hj => ?_,
    fun j hj => root_part n j hj⟩
  exact ⟨_, (eigen_rel n hn z hz j).symm⟩
