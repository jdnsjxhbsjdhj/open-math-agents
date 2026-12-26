import OMAStatements.S_mo_291947
import Mathlib

open OMA.S_mo_291947

private lemma dvd_X_pow_iff_coeff (k : ℕ) (p : Polynomial ℤ) :
    (Polynomial.X : Polynomial ℤ) ^ k ∣ p ↔ ∀ j < k, p.coeff j = 0 := by
  constructor
  · rintro ⟨q, rfl⟩ j hj
    rw [Polynomial.coeff_X_pow_mul', if_neg (by omega)]
  · intro hall
    refine ⟨∑ j ∈ p.support.filter (k ≤ ·), Polynomial.C (p.coeff j) * Polynomial.X ^ (j - k), ?_⟩
    ext d
    rw [Polynomial.coeff_X_pow_mul']
    split_ifs with hle
    · rw [Polynomial.finsetSum_coeff]
      by_cases hmem : d ∈ p.support
      · rw [Finset.sum_eq_single d]
        · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        · intro e he hed
          have hke : k ≤ e := (Finset.mem_filter.mp he).2
          simp [Polynomial.coeff_X_pow, show d - k ≠ e - k by omega]
        · intro hnot
          exact absurd (Finset.mem_filter.mpr ⟨hmem, hle⟩) hnot
      · rw [Finset.sum_eq_zero]
        · exact (Polynomial.notMem_support_iff.mp hmem)
        · intro e he
          have hme := (Finset.mem_filter.mp he).1
          have hke := (Finset.mem_filter.mp he).2
          have hed : e ≠ d := fun h => hmem (h ▸ hme)
          simp [Polynomial.coeff_X_pow, show d - k ≠ e - k by omega]
    · exact hall d (by omega)

theorem OMA.solution : type_of% @OMA.S_mo_291947.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨by simp [Kfilt], ?_, ?_⟩
    · intro k
      unfold Kfilt
      refine Ideal.span_le.mpr ?_
      rintro _ rfl
      rw [show (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℤ) ^ (n + 1)}) Polynomial.X) ^ (k + 1) =
            (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℤ) ^ (n + 1)}) Polynomial.X) ^ k *
            Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℤ) ^ (n + 1)}) Polynomial.X
          from pow_succ _ k]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    · unfold Kfilt
      have h0 : (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℤ) ^ (n + 1)})
          Polynomial.X) ^ (n + 1) = 0 := by
        rw [← map_pow]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      rw [h0, Ideal.span_singleton_zero]
  · intro n k hkn
    set I : Ideal (Polynomial ℤ) := Ideal.span {(Polynomial.X : Polynomial ℤ) ^ (n + 1)}
    have hmem_filt : ∀ (m : ℕ) (p : Polynomial ℤ), m ≤ n + 1 →
        (Ideal.Quotient.mk I p ∈ Kfilt n m ↔ ∀ j < m, p.coeff j = 0) := by
      intro m p hmn
      unfold Kfilt
      rw [Ideal.mem_span_singleton]
      constructor
      · rintro ⟨q, hq⟩
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
        rw [← map_pow, ← map_mul] at hq
        have hdiff : p - Polynomial.X ^ m * r ∈ I := Ideal.Quotient.eq.mp hq
        rw [Ideal.mem_span_singleton, dvd_X_pow_iff_coeff] at hdiff
        intro j hj
        have h0 := hdiff j (by omega)
        rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', if_neg (by omega), sub_zero] at h0
        exact h0
      · intro hall
        obtain ⟨r, rfl⟩ := (dvd_X_pow_iff_coeff m p).mpr hall
        exact ⟨Ideal.Quotient.mk I r, by rw [← map_pow, ← map_mul]⟩
    let evK : (Kring n) →ₗ[ℤ] ℤ :=
      Submodule.liftQ (I.restrictScalars ℤ)
        { toFun := fun p => p.coeff k
          map_add' := fun _ _ => Polynomial.coeff_add _ _ _
          map_smul' := fun c p => by simp }
        (fun p hp => by
          rw [LinearMap.mem_ker]
          change p.coeff k = 0
          exact (dvd_X_pow_iff_coeff (n + 1) p).mp (Ideal.mem_span_singleton.mp hp) k (by omega))
    let evSub : (Kfilt n k).restrictScalars ℤ →ₗ[ℤ] ℤ :=
      evK.comp ((Kfilt n k).restrictScalars ℤ).subtype
    have hker : ((Kfilt n (k + 1)).restrictScalars ℤ).comap
        ((Kfilt n k).restrictScalars ℤ).subtype ≤ LinearMap.ker evSub := by
      rintro ⟨x, _⟩ hx
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [LinearMap.mem_ker]
      change p.coeff k = 0
      exact (hmem_filt (k + 1) p (by omega)).mp hx k (by omega)
    let φ : ((Kfilt n k).restrictScalars ℤ ⧸
        ((Kfilt n (k + 1)).restrictScalars ℤ).comap
          ((Kfilt n k).restrictScalars ℤ).subtype) →ₗ[ℤ] ℤ :=
      Submodule.liftQ _ evSub hker
    have hbij : Function.Bijective φ := by
      refine ⟨?_, ?_⟩
      · intro u v huv
        obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ u
        obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ v
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
        apply (Submodule.Quotient.eq _).mpr
        change Ideal.Quotient.mk I (p - q) ∈ Kfilt n (k + 1)
        rw [hmem_filt (k + 1) (p - q) (by omega)]
        intro j hj
        rw [Polynomial.coeff_sub]
        by_cases hjk : j < k
        · rw [(hmem_filt k p (by omega)).mp hx j hjk,
              (hmem_filt k q (by omega)).mp hy j hjk, sub_self]
        · have hj_eq : j = k := by omega
          subst j
          have hpq : p.coeff k = q.coeff k := huv
          rw [hpq, sub_self]
      · intro c
        have hmem : Ideal.Quotient.mk I (Polynomial.C c * Polynomial.X ^ k) ∈ Kfilt n k := by
          rw [hmem_filt k _ (by omega)]
          intro j hj
          simp [Polynomial.coeff_X_pow, show j ≠ k by omega]
        refine ⟨Submodule.Quotient.mk ⟨Ideal.Quotient.mk I (Polynomial.C c * Polynomial.X ^ k), hmem⟩, ?_⟩
        change (Polynomial.C c * Polynomial.X ^ k).coeff k = c
        simp
    exact ⟨LinearEquiv.ofBijective φ hbij⟩
  · intro n a b
    rw [Ideal.mem_span_singleton]
    have hcoeff : ∀ j ≤ n, (chPoly n a * chPoly n b - chPoly n (a + b)).coeff j = 0 := by
      intro j hj
      rw [Polynomial.coeff_sub, Polynomial.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i l => (chPoly n a).coeff i * (chPoly n b).coeff l) j]
      have hca : ∀ m ≤ n, (chPoly n a).coeff m = a ^ m / (m.factorial : ℚ) := by
        intro m hm; unfold chPoly; rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single m]
        · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        · intro r _ hrm; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hrm.symm]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      have hcb : ∀ m ≤ n, (chPoly n b).coeff m = b ^ m / (m.factorial : ℚ) := by
        intro m hm; unfold chPoly; rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single m]
        · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        · intro r _ hrm; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hrm.symm]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      have hterm : ∑ i ∈ Finset.range (j + 1), (chPoly n a).coeff i * (chPoly n b).coeff (j - i) =
          ∑ i ∈ Finset.range (j + 1),
            (a ^ i / (i.factorial : ℚ)) * (b ^ (j - i) / ((j - i).factorial : ℚ)) := by
        apply Finset.sum_congr rfl; intro i hi
        have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [hca i (by omega), hcb (j - i) (by omega)]
      rw [hterm]
      have hcab : (chPoly n (a + b)).coeff j = (a + b) ^ j / (j.factorial : ℚ) := by
        unfold chPoly; rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
        · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        · intro r _ hrj; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hrj.symm]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      rw [hcab, add_pow, Finset.sum_div]
      have hmatch : ∑ i ∈ Finset.range (j + 1),
          (a ^ i / (i.factorial : ℚ)) * (b ^ (j - i) / ((j - i).factorial : ℚ)) =
          ∑ i ∈ Finset.range (j + 1),
            a ^ i * b ^ (j - i) * (j.choose i : ℚ) / (j.factorial : ℚ) := by
        apply Finset.sum_congr rfl; intro i hi
        have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hfac_eq : (i.factorial : ℚ) * ((j - i).factorial : ℚ) * (j.choose i : ℚ) =
            (j.factorial : ℚ) := by
          exact_mod_cast (by
            have h := Nat.choose_mul_factorial_mul_factorial hij
            linarith : i.factorial * (j - i).factorial * j.choose i = j.factorial)
        have hi0 : (i.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
        have hji0 : ((j - i).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (j - i)
        have hj0 : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
        field_simp [hi0, hji0, hj0]
        rw [← hfac_eq]; ring
      rw [hmatch, sub_self]
    set p := chPoly n a * chPoly n b - chPoly n (a + b)
    refine ⟨∑ j ∈ p.support.filter (n + 1 ≤ ·), Polynomial.C (p.coeff j) * Polynomial.X ^ (j - (n + 1)), ?_⟩
    ext d
    rw [Polynomial.coeff_X_pow_mul']
    split_ifs with hle
    · rw [Polynomial.finsetSum_coeff]
      by_cases hmem : d ∈ p.support
      · rw [Finset.sum_eq_single d]
        · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        · intro e he hed
          have hke : n + 1 ≤ e := (Finset.mem_filter.mp he).2
          simp [Polynomial.coeff_X_pow, show d - (n + 1) ≠ e - (n + 1) by omega]
        · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hmem, hle⟩) hnot
      · rw [Finset.sum_eq_zero]
        · exact Polynomial.notMem_support_iff.mp hmem
        · intro e he
          have hme := (Finset.mem_filter.mp he).1
          have hke := (Finset.mem_filter.mp he).2
          have hed : e ≠ d := fun h => hmem (h ▸ hme)
          simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, show d - (n + 1) ≠ e - (n + 1) by omega]
    · exact hcoeff d (by omega)
  · intro n l; omega
