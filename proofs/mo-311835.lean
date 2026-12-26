import OMAStatements.S_mo_311835

open OMA.S_mo_311835

namespace OMA.Proof_mo_311835

private lemma nilpExp_eq_of_le (K : Type*) [Field K] {A : Type*} [Ring A] [Algebra K A]
    {N : A} {a c : ℕ} (ha : N ^ a = 0) (hac : a ≤ c) :
    nilpExp K c N = nilpExp K a N := by
  symm
  apply Finset.sum_subset (Finset.range_mono hac)
  intro m _ hm
  rw [Finset.mem_range, not_lt] at hm
  have hpow : N ^ m = 0 := by
    rw [show m = a + (m - a) by omega, pow_add, ha, zero_mul]
  rw [hpow, smul_zero]

private lemma conj_pow {A : Type*} [Ring A] (g : Aˣ) (N : A) :
    ∀ m : ℕ, ((g : A) * N * ((g⁻¹ : Aˣ) : A)) ^ m = (g : A) * N ^ m * ((g⁻¹ : Aˣ) : A)
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ, conj_pow g N m, pow_succ]
    calc (g : A) * N ^ m * ((g⁻¹ : Aˣ) : A) * ((g : A) * N * ((g⁻¹ : Aˣ) : A))
        = (g : A) * N ^ m * (((g⁻¹ : Aˣ) : A) * (g : A)) * N * ((g⁻¹ : Aˣ) : A) := by
          simp only [mul_assoc]
      _ = (g : A) * (N ^ m * N) * ((g⁻¹ : Aˣ) : A) := by
          rw [Units.inv_mul, mul_one]; simp only [mul_assoc]

end OMA.Proof_mo_311835

theorem OMA.solution : type_of% @OMA.S_mo_311835.main := by
  intro K _ _ A _ _ N M F a b z w g
  have hmul : ∀ (X Y : A) (p q : ℕ), Commute X Y → X ^ p = 0 → Y ^ q = 0 →
      nilpExp K (p + q) (X + Y) = nilpExp K p X * nilpExp K q Y := by
    intro X Y p q hcomm hXp hYq
    -- Clean proof via Finset.sum_nbij on nonzero terms
    simp only [nilpExp]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
    rw [← Finset.sum_product']
    have hterm : ∀ m ∈ Finset.range (p + q),
        ((Nat.factorial m : K)⁻¹) • (X + Y) ^ m =
          ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m,
            ((Nat.factorial ij.1 : K)⁻¹ * (Nat.factorial ij.2 : K)⁻¹) • (X ^ ij.1 * Y ^ ij.2) := by
      intro m _
      rw [hcomm.add_pow, Finset.smul_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => ((Nat.factorial i : K)⁻¹ * (Nat.factorial j : K)⁻¹) • (X ^ i * Y ^ j))]
      apply Finset.sum_congr rfl
      intro i hi_mem
      rw [show (X ^ i * Y ^ (m - i)) * (Nat.choose m i : A) =
          (Nat.choose m i : K) • (X ^ i * Y ^ (m - i)) by
        rw [Algebra.smul_def, map_natCast, (Nat.cast_commute (Nat.choose m i) _).eq]]
      rw [smul_smul]
      congr 1
      have hi : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi_mem)
      have hchoose : (Nat.choose m i : K) * (Nat.factorial i : K) * (Nat.factorial (m - i) : K) =
          (Nat.factorial m : K) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
      have hf1 : (Nat.factorial i : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      have hf2 : (Nat.factorial (m - i) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - i))
      have hfm : (Nat.factorial m : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      field_simp [hf1, hf2, hfm]
      linear_combination hchoose
    rw [Finset.sum_congr rfl hterm,
        Finset.sum_sigma' (Finset.range (p + q))
          (fun x => Finset.HasAntidiagonal.antidiagonal x)
          (fun _ ij => ((Nat.factorial ij.1 : K)⁻¹ * (Nat.factorial ij.2 : K)⁻¹) • (X ^ ij.1 * Y ^ ij.2))]
    symm
    refine Finset.sum_bij_ne_zero
      (fun p' _ _ => ⟨p'.1 + p'.2, p'⟩) ?_ ?_ ?_ ?_
    · intro p' hp' _
      simp only [Finset.mem_product, Finset.mem_range] at hp'
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal]
      exact ⟨by omega, trivial⟩
    · intro p₁ _ _ p₂ _ _ h
      exact congrArg Sigma.snd h
    · intro r hr hne
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal] at hr
      have hlt_p : r.2.1 < p := by
        by_contra hge
        push_neg at hge
        apply hne
        have hp' : X ^ r.2.1 = 0 := by
          rw [show r.2.1 = p + (r.2.1 - p) by omega, pow_add, hXp, zero_mul]
        rw [hp', zero_mul, smul_zero]
      have hlt_q : r.2.2 < q := by
        by_contra hge
        push_neg at hge
        apply hne
        have hq' : Y ^ r.2.2 = 0 := by
          rw [show r.2.2 = q + (r.2.2 - q) by omega, pow_add, hYq, zero_mul]
        rw [hq', mul_zero, smul_zero]
      exact ⟨r.2, Finset.mem_product.mpr ⟨Finset.mem_range.mpr hlt_p, Finset.mem_range.mpr hlt_q⟩,
             hne, Sigma.ext hr.2 (heq_of_eq rfl)⟩
    · intro p' _ _; rfl
  refine ⟨?_, ?_, ?_⟩
  · intro hNa
    have hneg_pow : (-N) ^ a = 0 := by rw [neg_pow, hNa, mul_zero]
    have hzero : nilpExp K (a + a) (0 : A) = 1 := by
      by_cases ha0 : a = 0
      · subst ha0
        have h1 : (1 : A) = 0 := by simpa using hNa
        simp [nilpExp]
        exact h1.symm
      · simp only [nilpExp]
        rw [Finset.sum_eq_single 0]
        · simp
        · intro m _ hm
          rw [zero_pow hm, smul_zero]
        · intro h0
          exact absurd (Finset.mem_range.mpr (by omega)) h0
    have h1 : nilpExp K a N * nilpExp K a (-N) = 1 := by
      rw [← hmul N (-N) a a (Commute.neg_right rfl) hNa hneg_pow, add_neg_cancel]
      exact hzero
    have h2 : nilpExp K a (-N) * nilpExp K a N = 1 := by
      rw [← hmul (-N) N a a (Commute.neg_left rfl) hneg_pow hNa, neg_add_cancel]
      exact hzero
    have hcpow : ((g : A) * N * ((g⁻¹ : Aˣ) : A)) ^ a = 0 := by
      rw [OMA.Proof_mo_311835.conj_pow, hNa, mul_zero, zero_mul]
    have hcexp : nilpExp K a ((g : A) * N * ((g⁻¹ : Aˣ) : A)) =
        (g : A) * nilpExp K a N * ((g⁻¹ : Aˣ) : A) := by
      simp only [nilpExp, Finset.mul_sum, Finset.sum_mul]
      congr 1; ext m
      rw [OMA.Proof_mo_311835.conj_pow, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    exact ⟨h1, h2, hcpow, hcexp⟩
  · intro hcomm hNa hMb
    exact hmul N M a b hcomm hNa hMb
  · intro hNa
    have hz_pow : (z • N) ^ a = 0 := by rw [smul_pow, hNa, smul_zero]
    have hw_pow : (w • N) ^ a = 0 := by rw [smul_pow, hNa, smul_zero]
    have hcomm : Commute (w • N) (z • N) := (Commute.refl N).smul_left w |>.smul_right z
    have heq : nilpExp K a ((z + w) • N) = nilpExp K a (w • N) * nilpExp K a (z • N) := by
      have hsum_pow : (w • N + z • N) ^ a = 0 := by
        rw [← add_smul, smul_pow, hNa, smul_zero]
      rw [add_comm z w, add_smul,
          ← OMA.Proof_mo_311835.nilpExp_eq_of_le K hsum_pow (Nat.le_add_right a a)]
      exact hmul (w • N) (z • N) a a hcomm hw_pow hz_pow
    rw [heq, mul_assoc]
