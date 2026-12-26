import OMAStatements.S_mo_333296

open OMA.S_mo_333296

namespace OMA.P_mo_333296

theorem conj_pow' {n : ℕ} {K : Type} [Field K] (s x : Matrix (Fin n) (Fin n) K) (q : K)
    (h : s * x = q • (x * s)) (k : ℕ) : s * x ^ k = q ^ k • (x ^ k * s) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc s * x ^ (k + 1) = (s * x ^ k) * x := by rw [pow_succ, mul_assoc]
      _ = q ^ k • (x ^ k * (s * x)) := by rw [ih, Matrix.smul_mul, mul_assoc]
      _ = q ^ k • (x ^ k * (q • (x * s))) := by rw [h]
      _ = q ^ (k + 1) • (x ^ (k + 1) * s) := by
          simp only [Matrix.mul_smul, smul_smul, pow_succ, mul_assoc]

theorem conj_aeval {n : ℕ} {K : Type} [Field K] (s x : Matrix (Fin n) (Fin n) K) (q : K)
    (h : s * x = q • (x * s)) (p : Polynomial K) :
    s * Polynomial.aeval x p = Polynomial.aeval (q • x) p * s := by
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul, conj_pow' s x q h i, smul_pow, Matrix.smul_mul, Matrix.smul_mul]

theorem nilp {n : ℕ} {K : Type} [Field K] (s x : Matrix (Fin n) (Fin n) K) (q : K)
    (hs : IsUnit s) (hq : q ≠ 0) (hq' : ∀ k : ℕ, 1 ≤ k → k ≤ n → q ^ k ≠ 1)
    (h : s * x = q • (x * s)) : x ^ n = 0 := by
  classical
  have hint : IsIntegral K x := IsIntegral.of_finite K x
  obtain ⟨μ, hμ⟩ : ∃ μ : Polynomial K, μ = minpoly K x := ⟨_, rfl⟩
  have hmon : μ.Monic := by rw [hμ]; exact minpoly.monic hint
  have hroot : Polynomial.aeval x μ = 0 := by rw [hμ]; exact minpoly.aeval K x
  have hmin : ∀ p : Polynomial K, p ≠ 0 → Polynomial.aeval x p = 0 → μ.degree ≤ p.degree := by
    intro p hp hp0
    rw [hμ]
    exact minpoly.degree_le_of_ne_zero K x hp hp0
  have hdn : μ.natDegree ≤ n := by
    rw [hμ]
    have h1 := Polynomial.natDegree_le_of_dvd (Matrix.minpoly_dvd_charpoly x)
      (Matrix.charpoly_monic x).ne_zero
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at h1
    exact h1
  have h0 : Polynomial.aeval (q • x) μ = 0 := by
    have h1 := conj_aeval s x q h μ
    rw [hroot, mul_zero] at h1
    exact (hs.mul_left_eq_zero).mp h1.symm
  have e1 : Polynomial.aeval x (Polynomial.C q * Polynomial.X) = q • x := by
    rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.smul_def]
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Polynomial K,
      ρ = μ.comp (Polynomial.C q * Polynomial.X) - Polynomial.C (q ^ μ.natDegree) * μ := ⟨_, rfl⟩
  have hρ0 : Polynomial.aeval x ρ = 0 := by
    rw [hρ, map_sub, Polynomial.aeval_comp, e1, h0, map_mul, hroot, mul_zero, sub_zero]
  have hcoef : ∀ i : ℕ, ρ.coeff i = μ.coeff i * q ^ i - q ^ μ.natDegree * μ.coeff i := by
    intro i
    rw [hρ, Polynomial.coeff_sub, Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_C_mul]
  have hρz : ρ = 0 := by
    by_contra hne
    have h1 := hmin ρ hne hρ0
    have h2 : ρ.degree < (μ.natDegree : WithBot ℕ) := by
      refine (Polynomial.degree_lt_iff_coeff_zero ρ μ.natDegree).mpr ?_
      intro m hm
      rw [hcoef]
      rcases hm.eq_or_lt with heq | hlt
      · rw [← heq, hmon.coeff_natDegree]
        ring
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
        ring
    rw [Polynomial.degree_eq_natDegree hmon.ne_zero] at h1
    exact absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _)
  have hz : ∀ i : ℕ, i < μ.natDegree → μ.coeff i = 0 := by
    intro i hi
    obtain ⟨k, hk⟩ : ∃ k : ℕ, μ.natDegree = i + k := ⟨μ.natDegree - i, by omega⟩
    have hqk : q ^ k ≠ 1 := hq' k (by omega) (by omega)
    have e : μ.coeff i * q ^ i * (1 - q ^ k) = 0 := by
      have h3 := hcoef i
      rw [hρz, Polynomial.coeff_zero, hk, pow_add] at h3
      linear_combination (-1 : K) * h3
    rcases mul_eq_zero.mp e with h4 | h4
    · rcases mul_eq_zero.mp h4 with h5 | h5
      · exact h5
      · exact absurd h5 (pow_ne_zero i hq)
    · exact absurd (sub_eq_zero.mp h4).symm hqk
  have hx : Polynomial.aeval x μ = x ^ μ.natDegree := by
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ,
      Finset.sum_eq_zero (fun i hi => by rw [hz i (Finset.mem_range.mp hi), zero_smul]),
      zero_add, hmon.coeff_natDegree, one_smul]
  rw [hx] at hroot
  have hsplit : x ^ n = x ^ μ.natDegree * x ^ (n - μ.natDegree) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hsplit, hroot, zero_mul]

theorem partTwo {n : ℕ} {K : Type} [Field K] (s : Matrix (Fin n) (Fin n) K) (q : K) :
    InVogan s q 0 ∧
    (∀ x y : Matrix (Fin n) (Fin n) K, InVogan s q x → InVogan s q y → InVogan s q (x + y)) ∧
    (∀ (c : K) (x : Matrix (Fin n) (Fin n) K), InVogan s q x → InVogan s q (c • x)) ∧
    (∀ (g : (Matrix (Fin n) (Fin n) K)ˣ) (x : Matrix (Fin n) (Fin n) K),
      Commute (g : Matrix (Fin n) (Fin n) K) s → InVogan s q x →
      InVogan s q ((g : Matrix (Fin n) (Fin n) K) * x *
        ((g⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show s * 0 = q • (0 * s)
    simp
  · intro x y hx hy
    have hx' : s * x = q • (x * s) := hx
    have hy' : s * y = q • (y * s) := hy
    show s * (x + y) = q • ((x + y) * s)
    rw [mul_add, add_mul, smul_add, hx', hy']
  · intro c x hx
    have hx' : s * x = q • (x * s) := hx
    show s * (c • x) = q • ((c • x) * s)
    rw [Matrix.mul_smul, hx', Matrix.smul_mul, smul_comm]
  · intro g x hg hx
    have hx' : s * x = q • (x * s) := hx
    have hgi : Commute ((g⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K) s :=
      hg.units_inv_left
    show s * ((g : Matrix (Fin n) (Fin n) K) * x *
        ((g⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K)) =
      q • ((g : Matrix (Fin n) (Fin n) K) * x *
        ((g⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K) * s)
    generalize ((g⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K) = Gi at hgi ⊢
    generalize (g : Matrix (Fin n) (Fin n) K) = G at hg ⊢
    calc s * (G * x * Gi) = (s * G) * x * Gi := by simp only [mul_assoc]
      _ = (G * s) * x * Gi := by rw [hg.eq]
      _ = G * (s * x) * Gi := by simp only [mul_assoc]
      _ = G * (q • (x * s)) * Gi := by rw [hx']
      _ = q • (G * x * (s * Gi)) := by
          rw [Matrix.mul_smul, Matrix.smul_mul]
          simp only [mul_assoc]
      _ = q • (G * x * (Gi * s)) := by rw [← hgi.eq]
      _ = q • (G * x * Gi * s) := by simp only [mul_assoc]

theorem entries {K : Type} [Field K] (q : K) (x : Matrix (Fin 2) (Fin 2) K) :
    InVogan (Matrix.diagonal ![q, 1] : Matrix (Fin 2) (Fin 2) K) q x ↔
      ∀ i j : Fin 2, (![q, 1] : Fin 2 → K) i * x i j = q * (x i j * (![q, 1] : Fin 2 → K) j) := by
  unfold InVogan
  rw [← Matrix.ext_iff]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul]

theorem gl2_iff {K : Type} [Field K] (q : K) (hq : q ≠ 0) (hq1 : q ≠ 1) (hq2 : q ^ 2 ≠ 1)
    (x : Matrix (Fin 2) (Fin 2) K) :
    InVogan (Matrix.diagonal ![q, 1] : Matrix (Fin 2) (Fin 2) K) q x ↔
      (x 0 0 = 0 ∧ x 1 0 = 0 ∧ x 1 1 = 0) := by
  have hd0 : (![q, 1] : Fin 2 → K) 0 = q := by simp
  have hd1 : (![q, 1] : Fin 2 → K) 1 = 1 := by simp
  have h1q : (1 : K) - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq1)
  rw [entries]
  constructor
  · intro h
    have h00 := h 0 0
    have h10 := h 1 0
    have h11 := h 1 1
    rw [hd0] at h00
    rw [hd1, hd0] at h10
    rw [hd1] at h11
    refine ⟨?_, ?_, ?_⟩
    · have e : x 0 0 * (q * (1 - q)) = 0 := by linear_combination h00
      rcases mul_eq_zero.mp e with h | h
      · exact h
      · exact absurd h (mul_ne_zero hq h1q)
    · have e : x 1 0 * (1 - q ^ 2) = 0 := by linear_combination h10
      rcases mul_eq_zero.mp e with h | h
      · exact h
      · exact absurd (sub_eq_zero.mp h).symm hq2
    · have e : x 1 1 * (1 - q) = 0 := by linear_combination h11
      rcases mul_eq_zero.mp e with h | h
      · exact h
      · exact absurd h h1q
  · rintro ⟨h00, h10, h11⟩
    simp only [Fin.forall_fin_two]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [h00]; ring
    · rw [hd0, hd1]; ring
    · rw [h10]; ring
    · rw [h11]; ring

theorem gl2_orbit {K : Type} [Field K] (q : K) (hq : q ≠ 0) (hq1 : q ≠ 1) (hq2 : q ^ 2 ≠ 1)
    (x y : Matrix (Fin 2) (Fin 2) K)
    (hx : InVogan (Matrix.diagonal ![q, 1] : Matrix (Fin 2) (Fin 2) K) q x)
    (hy : InVogan (Matrix.diagonal ![q, 1] : Matrix (Fin 2) (Fin 2) K) q y)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    ∃ g : (Matrix (Fin 2) (Fin 2) K)ˣ,
      Commute (g : Matrix (Fin 2) (Fin 2) K) (Matrix.diagonal ![q, 1]) ∧
      (g : Matrix (Fin 2) (Fin 2) K) * x *
        ((g⁻¹ : (Matrix (Fin 2) (Fin 2) K)ˣ) : Matrix (Fin 2) (Fin 2) K) = y := by
  obtain ⟨x00, x10, x11⟩ := (gl2_iff q hq hq1 hq2 x).mp hx
  obtain ⟨y00, y10, y11⟩ := (gl2_iff q hq hq1 hq2 y).mp hy
  have ha : x 0 1 ≠ 0 := by
    intro ha
    apply hx0
    rw [← Matrix.ext_iff]
    simp only [Fin.forall_fin_two, Matrix.zero_apply]
    exact ⟨⟨x00, ha⟩, ⟨x10, x11⟩⟩
  have hb : y 0 1 ≠ 0 := by
    intro hb
    apply hy0
    rw [← Matrix.ext_iff]
    simp only [Fin.forall_fin_two, Matrix.zero_apply]
    exact ⟨⟨y00, hb⟩, ⟨y10, y11⟩⟩
  obtain ⟨c, hc⟩ : ∃ c : K, c = y 0 1 / x 0 1 := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := by rw [hc]; exact div_ne_zero hb ha
  have hd0 : (![c, 1] : Fin 2 → K) 0 = c := by simp
  have hd1 : (![c, 1] : Fin 2 → K) 1 = 1 := by simp
  have hG : IsUnit (Matrix.diagonal ![c, 1] : Matrix (Fin 2) (Fin 2) K) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, Fin.prod_univ_two, hd0, hd1, mul_one]
    exact isUnit_iff_ne_zero.mpr hc0
  obtain ⟨g, hg⟩ := hG
  refine ⟨g, ?_, ?_⟩
  · rw [hg, commute_iff_eq, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  · rw [Units.mul_inv_eq_iff_eq_mul, hg, ← Matrix.ext_iff]
    simp only [Fin.forall_fin_two, Matrix.diagonal_mul, Matrix.mul_diagonal]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [x00, y00]; ring
    · rw [hd0, hd1, hc]
      field_simp
    · rw [x10, y10]; ring
    · rw [x11, y11]; ring

end OMA.P_mo_333296

open OMA.P_mo_333296

theorem OMA.solution : type_of% @OMA.S_mo_333296.main := by
  intro K _
  refine ⟨?_, ?_, ?_⟩
  · intro n s x q hs hq hq' h
    exact nilp s x q hs hq hq' h
  · intro n s q
    exact partTwo s q
  · intro q hq hq1 hq2
    exact ⟨fun x => gl2_iff q hq hq1 hq2 x, fun x y hx hy hx0 hy0 =>
      gl2_orbit q hq hq1 hq2 x y hx hy hx0 hy0⟩
