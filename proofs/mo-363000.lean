import OMAStatements.S_mo_363000

open OMA.S_mo_363000

namespace OMA.P363000

theorem step (p q : ℕ) [hp : Fact p.Prime] [Fact q.Prime] (μ : ℕ → ℕ → ℚ_[q])
    (hadd : ∀ n a, a < p ^ n → μ n a = ∑ j ∈ Finset.range p, μ (n + 1) (a + j * p ^ n))
    (htr : ∀ n a, a < p ^ n → μ n a = μ n 0) (n : ℕ) :
    μ n 0 = (p : ℚ_[q]) * μ (n + 1) 0 := by
  have hP : 0 < p ^ n := pow_pos hp.out.pos n
  have h : ∀ j ∈ Finset.range p, μ (n + 1) (0 + j * p ^ n) = μ (n + 1) 0 := by
    intro j hj
    have hj' : j < p := Finset.mem_range.mp hj
    apply htr
    rw [zero_add, pow_succ]
    nlinarith
  rw [hadd n 0 hP, Finset.sum_congr rfl h, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem uniq (p q : ℕ) [hp : Fact p.Prime] [Fact q.Prime] (μ : ℕ → ℕ → ℚ_[q]) (h0 : μ 0 0 = 1)
    (hadd : ∀ n a, a < p ^ n → μ n a = ∑ j ∈ Finset.range p, μ (n + 1) (a + j * p ^ n))
    (htr : ∀ n a, a < p ^ n → μ n a = μ n 0) :
    ∀ n a, a < p ^ n → μ n a = ((p : ℚ_[q]) ^ n)⁻¹ := by
  have key : ∀ n, (p : ℚ_[q]) ^ n * μ n 0 = 1 := by
    intro n
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      rw [pow_succ, mul_assoc, ← step p q μ hadd htr n, ih]
  intro n a ha
  rw [htr n a ha]
  exact (inv_eq_of_mul_eq_one_right (key n)).symm

end OMA.P363000

open OMA.P363000

theorem OMA.solution : type_of% @OMA.S_mo_363000.main := by
  intro p q hp hq
  refine ⟨uniq p q, ?_⟩
  have hp0 : (p : ℚ_[q]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  constructor
  · rintro ⟨μ, h0, hadd, htr, C, hC⟩ hpq
    subst hpq
    have hu := uniq p p μ h0 hadd htr
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C (by exact_mod_cast hp.out.one_lt : (1 : ℝ) < p)
    have h1 := hC n 0 (pow_pos hp.out.pos n)
    rw [hu n 0 (pow_pos hp.out.pos n), norm_inv, norm_pow, Padic.norm_p, inv_pow, inv_inv] at h1
    linarith
  · intro hpq
    have hnorm : ‖(p : ℚ_[q])‖ = 1 :=
      Padic.norm_natCast_eq_one_iff.mpr ((Nat.coprime_primes hq.out hp.out).mpr (Ne.symm hpq))
    refine ⟨fun n _ => ((p : ℚ_[q]) ^ n)⁻¹, by simp, ?_, fun _ _ _ => rfl, 1, ?_⟩
    · intro n a _
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_succ]
      field_simp
    · intro n a _
      rw [norm_inv, norm_pow, hnorm, one_pow, inv_one]
