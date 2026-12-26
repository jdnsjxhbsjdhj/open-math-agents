import OMAStatements.S_mo_463986

open OMA.S_mo_463986

namespace OMA.P463986

variable {p : ℕ} [Fact p.Prime]

/-! ### The norm form x^2 + y^2 over Q_p, p = 3 mod 4 -/

theorem unit_one_add_sq (hp3 : p % 4 = 3) (T : ℤ_[p]) : ‖1 + T ^ 2‖ = 1 := by
  by_contra h
  have h1 : ‖1 + T ^ 2‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one _) h
  have hm : 1 + T ^ 2 ∈ IsLocalRing.maximalIdeal ℤ_[p] :=
    (IsLocalRing.mem_maximalIdeal _).2 (PadicInt.mem_nonunits.2 h1)
  rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_add, map_one, map_pow] at hm
  have h2 : (PadicInt.toZMod T) ^ 2 = -1 := by linear_combination hm
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one h2 hp3

theorem norm_sq_add_sq (hp3 : p % 4 = 3) (x y : ℚ_[p]) (hx : x ≠ 0) (hyx : ‖y‖ ≤ ‖x‖) :
    ‖x ^ 2 + y ^ 2‖ = ‖x‖ ^ 2 := by
  have ht : ‖y / x‖ ≤ 1 := by
    rw [norm_div]
    exact div_le_one_of_le₀ hyx (norm_nonneg _)
  have h1 : ‖(1 : ℚ_[p]) + (y / x) ^ 2‖ = 1 := unit_one_add_sq hp3 ⟨y / x, ht⟩
  have e : x ^ 2 + y ^ 2 = x ^ 2 * (1 + (y / x) ^ 2) := by field_simp
  rw [e, norm_mul, norm_pow, h1, mul_one]

theorem no_sol_aux (hp3 : p % 4 = 3) (x y z : ℚ_[p]) (hx : x ≠ 0) (hyx : ‖y‖ ≤ ‖x‖)
    (h : x ^ 2 + y ^ 2 = (p : ℚ_[p]) * z ^ 2) : False := by
  have hp : p.Prime := Fact.out
  have hn : ‖x‖ ^ 2 = (p : ℝ)⁻¹ * ‖z‖ ^ 2 := by
    rw [← norm_sq_add_sq hp3 x y hx hyx, h, norm_mul, norm_pow, Padic.norm_p]
  have hz : z ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hn
    have : ‖x‖ ^ 2 = 0 := by rw [hn]; ring
    exact hx (norm_eq_zero.1 ((pow_eq_zero_iff (two_ne_zero)).1 this))
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hppos : (0 : ℝ) < p := Nat.cast_pos.2 hp.pos
  have hp1 : (p : ℝ) ≠ 1 := by
    have : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.one_lt
    exact ne_of_gt this
  rw [Padic.norm_eq_zpow_neg_valuation hx, Padic.norm_eq_zpow_neg_valuation hz] at hn
  have e1 : ((p : ℝ) ^ (-x.valuation)) ^ 2 = (p : ℝ) ^ (-x.valuation * 2) := by
    rw [zpow_mul, zpow_ofNat]
  have e2 : (p : ℝ)⁻¹ * ((p : ℝ) ^ (-z.valuation)) ^ 2 = (p : ℝ) ^ (-1 + -z.valuation * 2) := by
    rw [zpow_add₀ hp0, zpow_neg_one, zpow_mul, zpow_ofNat]
  rw [e1, e2] at hn
  have h3 := (zpow_right_inj₀ hppos hp1).1 hn
  omega

theorem no_sol (hp3 : p % 4 = 3) (x y z : ℚ_[p]) (h : x ^ 2 + y ^ 2 = (p : ℚ_[p]) * z ^ 2) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have hp : p.Prime := Fact.out
  by_cases hx : x = 0
  · by_cases hy : y = 0
    · refine ⟨hx, hy, ?_⟩
      rw [hx, hy] at h
      have h2 : (p : ℚ_[p]) * z ^ 2 = 0 := by rw [← h]; ring
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact absurd h3 (Nat.cast_ne_zero.2 hp.ne_zero)
      · exact (pow_eq_zero_iff (two_ne_zero)).1 h3
    · exfalso
      refine no_sol_aux hp3 y x z hy ?_ (by rw [← h]; ring)
      rw [hx, norm_zero]; exact norm_nonneg _
  · exfalso
    rcases le_total ‖y‖ ‖x‖ with hle | hle
    · exact no_sol_aux hp3 x y z hx hle h
    · have hy : y ≠ 0 := by
        rintro rfl
        rw [norm_zero] at hle
        exact hx (norm_eq_zero.1 (le_antisymm hle (norm_nonneg _)))
      exact no_sol_aux hp3 y x z hy hle (by rw [← h]; ring)

/-! ### No such pair of 2 x 2 matrices -/

theorem no_pair (hp3 : p % 4 = 3) (a b : Matrix (Fin 2) (Fin 2) ℚ_[p]) (haa : a * a = -1)
    (hbb : b * b = (p : ℚ_[p]) • (1 : Matrix (Fin 2) (Fin 2) ℚ_[p])) (hab : a * b = -(b * a)) : False := by
  have E3 := congrFun (congrFun haa 0) 0
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply, Matrix.one_apply_eq] at E3
  have E1 := congrFun (congrFun hbb 0) 0
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at E1
  have E2 := congrFun (congrFun hab 0) 0
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two] at E2
  have key : (b 0 0 * a 1 0 - a 0 0 * b 1 0) ^ 2 + (b 1 0) ^ 2 = (p : ℚ_[p]) * (a 1 0) ^ 2 := by
    linear_combination (a 1 0) ^ 2 * E1 + (b 1 0) ^ 2 * E3 - a 1 0 * b 1 0 * E2
  obtain ⟨-, -, ha10⟩ := no_sol hp3 _ _ _ key
  rw [ha10, mul_zero, add_zero] at E3
  have k2 : (a 0 0) ^ 2 + (1 : ℚ_[p]) ^ 2 = (p : ℚ_[p]) * (0 : ℚ_[p]) ^ 2 := by linear_combination E3
  obtain ⟨-, h1, -⟩ := no_sol hp3 _ _ _ k2
  exact one_ne_zero h1

/-! ### The explicit object -/

/-- Right multiplication by i. -/
noncomputable def Am (p : ℕ) [Fact p.Prime] : Matrix (Fin 4) (Fin 4) ℚ_[p] :=
  !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0]

/-- Right multiplication by F. -/
noncomputable def Bm (p : ℕ) [Fact p.Prime] : Matrix (Fin 4) (Fin 4) ℚ_[p] :=
  !![0, 0, (p : ℚ_[p]), 0; 0, 0, 0, (p : ℚ_[p]); 1, 0, 0, 0; 0, 1, 0, 0]

theorem JJ : Jm p * Jm p = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Jm, Matrix.mul_apply, Fin.sum_univ_four]

theorem FJ : Fm p * Jm p = -(Jm p * Fm p) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Jm, Fm, Matrix.mul_apply, Fin.sum_univ_four]

theorem FF : Fm p * Fm p = (p : ℚ_[p]) • (1 : Matrix (Fin 4) (Fin 4) ℚ_[p]) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Fm, Matrix.mul_apply, Fin.sum_univ_four]

theorem JA : Jm p * Am p = Am p * Jm p := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Jm, Am, Matrix.mul_apply, Fin.sum_univ_four]

theorem FA : Fm p * Am p = Am p * Fm p := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Fm, Am, Matrix.mul_apply, Fin.sum_univ_four]

theorem JB : Jm p * Bm p = Bm p * Jm p := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Jm, Bm, Matrix.mul_apply, Fin.sum_univ_four]

theorem FB : Fm p * Bm p = Bm p * Fm p := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Fm, Bm, Matrix.mul_apply, Fin.sum_univ_four]

theorem AA : Am p * Am p = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Am, Matrix.mul_apply, Fin.sum_univ_four]

theorem BB : Bm p * Bm p = (p : ℚ_[p]) • (1 : Matrix (Fin 4) (Fin 4) ℚ_[p]) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Bm, Matrix.mul_apply, Fin.sum_univ_four]

theorem AB : Am p * Bm p = -(Bm p * Am p) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Am, Bm, Matrix.mul_apply, Fin.sum_univ_four]

theorem A_mem : Am p ∈ Subalgebra.centralizer ℚ_[p] {Jm p, Fm p} := by
  rw [Subalgebra.mem_centralizer_iff]
  intro g hg
  rcases hg with rfl | rfl
  · exact JA
  · exact FA

theorem B_mem : Bm p ∈ Subalgebra.centralizer ℚ_[p] {Jm p, Fm p} := by
  rw [Subalgebra.mem_centralizer_iff]
  intro g hg
  rcases hg with rfl | rfl
  · exact JB
  · exact FB

theorem quat : ∃ α β : Subalgebra.centralizer ℚ_[p] {Jm p, Fm p},
    α * α = -1 ∧ β * β = (p : ℚ_[p]) • 1 ∧ α * β = -(β * α) :=
  ⟨⟨Am p, A_mem⟩, ⟨Bm p, B_mem⟩, Subtype.ext AA, Subtype.ext BB, Subtype.ext AB⟩

theorem no_fibre (hp3 : p % 4 = 3) :
    IsEmpty (Subalgebra.centralizer ℚ_[p] {Jm p, Fm p} →ₐ[ℚ_[p]] Matrix (Fin 2) (Fin 2) ℚ_[p]) := by
  refine ⟨fun φ => ?_⟩
  obtain ⟨α, β, h1, h2, h3⟩ := quat (p := p)
  refine no_pair hp3 (φ α) (φ β) ?_ ?_ ?_
  · rw [← map_mul, h1, map_neg, map_one]
  · rw [← map_mul, h2, map_smul, map_one]
  · rw [← map_mul, h3, map_neg, map_mul]

/-! ### Divided powers of p -/

theorem div_pow (n : ℕ) : ‖(p : ℚ_[p]) ^ n / (n.factorial : ℚ_[p])‖ ≤ 1 := by
  have hp : p.Prime := Fact.out
  have hne : (n.factorial : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  have hv : padicValNat p n.factorial ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have h1 := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p hn.ne'
      have h2 : 1 ≤ p - 1 := by have := hp.two_le; omega
      nlinarith
  have hp1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 hp.one_lt.le
  have hppos : (0 : ℝ) < p := Nat.cast_pos.2 hp.pos
  rw [norm_div, norm_pow, Padic.norm_p, Padic.norm_eq_zpow_neg_valuation hne, Padic.valuation_natCast,
    div_le_one (zpow_pos hppos _), inv_pow, ← zpow_natCast, ← zpow_neg]
  exact zpow_le_zpow_right₀ hp1 (by omega)

end OMA.P463986

open OMA.P463986 in
theorem OMA.solution : type_of% @OMA.S_mo_463986.main := by
  intro p _ hp3
  refine ⟨fun x y h => ?_, ⟨JJ, FJ, FF⟩, quat, fun x y z h => no_sol hp3 x y z h, no_fibre hp3, div_pow⟩
  have h' : x ^ 2 + y ^ 2 = (p : ℚ_[p]) * (0 : ℚ_[p]) ^ 2 := by rw [h]; ring
  obtain ⟨hx, hy, -⟩ := no_sol hp3 x y 0 h'
  exact ⟨hx, hy⟩
