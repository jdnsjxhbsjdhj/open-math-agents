import OMAReductions.R_RamanujanTau_ramanujan_petersson_R1

-- Credit: @bigdegenenergy

/-!
Reduce the Frobenius root weight-eleven bound for `ModularForm.discriminant` to two hypotheses:
1. The Hecke prime-power recurrence on the Fourier coefficients of `ModularForm.discriminant`.
2. Sub-exponential growth of prime-power coefficients beyond `p^(11/2)`.
-/

namespace OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R2

open UpperHalfPlane

private lemma binet_recurrence {a : ℕ → ℂ} {p : ℕ} {α β : ℂ}
    (h0 : a 1 = 1)
    (h1 : a p = α + β)
    (hrec : ∀ k : ℕ, a (p ^ (k + 2)) = (α + β) * a (p ^ (k + 1)) - (α * β) * a (p ^ k)) :
    ∀ k : ℕ, (α - β) * a (p ^ k) = α ^ (k + 1) - β ^ (k + 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [h0]
    | 1 =>
      rw [pow_one, h1]
      ring
    | m + 2 =>
      have hm1 := ih (m + 1) (by omega)
      have hm0 := ih m (by omega)
      rw [hrec m]
      linear_combination (α + β) * hm1 - (α * β) * hm0

private lemma norm_le_of_binet {a : ℕ → ℂ} {p : ℕ} (hp : Prime p) {α β : ℂ}
    (hprod : ‖α‖ * ‖β‖ = (p : ℝ) ^ 11)
    (hbinet : ∀ k : ℕ, (α - β) * a (p ^ k) = α ^ (k + 1) - β ^ (k + 1))
    (hGrowth : ∀ r : ℝ, (p : ℝ) ^ ((11 : ℝ) / 2) < r →
      ∃ C : ℝ, ∀ k : ℕ, ‖a (p ^ k)‖ ≤ C * r ^ k) :
    ‖α‖ ≤ (p : ℝ) ^ ((11 : ℝ) / 2) := by
  by_contra hlt
  push Not at hlt
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    exact_mod_cast (Nat.prime_iff.mpr hp).pos
  set R0 : ℝ := (p : ℝ) ^ ((11 : ℝ) / 2)
  have hR0_pos : 0 < R0 := Real.rpow_pos_of_pos hp_pos _
  have hR0_sq : R0 ^ 2 = (p : ℝ) ^ 11 := by
    dsimp [R0]
    rw [← Real.rpow_mul_natCast hp_pos.le]
    norm_num
  have hα_pos : 0 < ‖α‖ := lt_trans hR0_pos hlt
  have hβ_lt_R0 : ‖β‖ < R0 := by
    by_contra hge
    push Not at hge
    nlinarith [hprod, hR0_sq, hlt, hge, hR0_pos]
  set r : ℝ := (R0 + ‖α‖) / 2
  have hR0_lt_r : R0 < r := by dsimp [r]; linarith
  have hr_lt_α : r < ‖α‖ := by dsimp [r]; linarith
  have hr_pos : 0 < r := lt_trans hR0_pos hR0_lt_r
  have hβ_le_r : ‖β‖ ≤ r := (lt_trans hβ_lt_R0 hR0_lt_r).le
  obtain ⟨C, hC⟩ := hGrowth r hR0_lt_r
  set C' : ℝ := max C 0
  have hC' : ∀ k : ℕ, ‖a (p ^ k)‖ ≤ C' * r ^ k := fun k =>
    (hC k).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg hr_pos.le k))
  set M : ℝ := (r + ‖α - β‖ * C') / ‖α‖
  have hbound : ∀ k : ℕ, (‖α‖ / r) ^ k ≤ M := by
    intro k
    have h1 : ‖α‖ ^ (k + 1) - ‖β‖ ^ (k + 1) ≤ ‖α ^ (k + 1) - β ^ (k + 1)‖ := by
      simpa [norm_pow] using norm_sub_norm_le (α ^ (k + 1)) (β ^ (k + 1))
    have h2 : ‖α ^ (k + 1) - β ^ (k + 1)‖ = ‖α - β‖ * ‖a (p ^ k)‖ := by
      rw [← hbinet k, norm_mul]
    have h3 : ‖α - β‖ * ‖a (p ^ k)‖ ≤ ‖α - β‖ * (C' * r ^ k) :=
      mul_le_mul_of_nonneg_left (hC' k) (norm_nonneg _)
    have h4 : ‖β‖ ^ (k + 1) ≤ r ^ (k + 1) :=
      pow_le_pow_left₀ (norm_nonneg _) hβ_le_r (k + 1)
    have h5 : ‖α‖ ^ (k + 1) ≤ (r + ‖α - β‖ * C') * r ^ k := by
      have hrpow : r ^ (k + 1) = r * r ^ k := by ring
      linarith
    have h6 : ‖α‖ * ‖α‖ ^ k ≤ (r + ‖α - β‖ * C') * r ^ k := by
      simpa [pow_succ'] using h5
    have h7 : ‖α‖ ^ k / r ^ k ≤ M := by
      rw [div_le_iff₀ (pow_pos hr_pos k)]
      dsimp [M]
      rw [div_mul_eq_mul_div, le_div_iff₀ hα_pos]
      linarith
    simpa [div_pow] using h7
  set δ : ℝ := (‖α‖ - r) / r
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hr_lt_α) hr_pos
  have hratio : ‖α‖ / r = 1 + δ := by
    dsimp [δ]
    field_simp [hr_pos.ne']
    ring
  obtain ⟨k, hk⟩ := exists_nat_gt (M / δ)
  have hbern : 1 + (k : ℝ) * δ ≤ (1 + δ) ^ k :=
    one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ δ) k
  have hkM : M < (k : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hk
  have hle : (1 + δ) ^ k ≤ M := by
    rw [← hratio]
    exact hbound k
  linarith

/-- The Hecke prime-power recurrence for the q-expansion coefficients of the modular discriminant. -/
def H1 : Prop :=
  ∀ p : ℕ, Prime p → ∀ k : ℕ,
    (qExpansion 1 ModularForm.discriminant).coeff (p ^ (k + 2)) =
      (qExpansion 1 ModularForm.discriminant).coeff p *
        (qExpansion 1 ModularForm.discriminant).coeff (p ^ (k + 1)) -
      (p : ℂ) ^ 11 * (qExpansion 1 ModularForm.discriminant).coeff (p ^ k)

/-- For every prime `p` and every radius `r > p^(11/2)`, the prime-power coefficients grow at most
like `O(r^k)`. -/
def H2 : Prop :=
  ∀ p : ℕ, Prime p → ∀ r : ℝ, (p : ℝ) ^ ((11 : ℝ) / 2) < r →
    ∃ C : ℝ, ∀ k : ℕ, ‖(qExpansion 1 ModularForm.discriminant).coeff (p ^ k)‖ ≤ C * r ^ k

theorem main : H1 → H2 → OMA.R_RamanujanTau_ramanujan_petersson_R1.H2 := by
  intro hRec hGrowth p hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    exact_mod_cast (Nat.prime_iff.mpr hp).pos
  set t : ℂ := (qExpansion 1 ModularForm.discriminant).coeff p
  set P : ℂ := (p : ℂ) ^ 11
  have hsqrt : ∃ d : ℂ, d ^ 2 = t ^ 2 - 4 * P := by
    by_cases hz : t ^ 2 - 4 * P = 0
    · exact ⟨0, by simp [hz]⟩
    · refine ⟨Complex.exp (Complex.log (t ^ 2 - 4 * P) / 2), ?_⟩
      rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hz]
  obtain ⟨d, hd⟩ := hsqrt
  set α : ℂ := (t + d) / 2
  set β : ℂ := (t - d) / 2
  have hsum : t = α + β := by dsimp [α, β]; ring
  have hprod : α * β = P := by
    dsimp [α, β]
    linear_combination -hd / 4
  have hnorm_prod : ‖α‖ * ‖β‖ = (p : ℝ) ^ 11 := by
    rw [← norm_mul, hprod]
    simp [P]
  have hbinet_α : ∀ k : ℕ,
      (α - β) * (qExpansion 1 ModularForm.discriminant).coeff (p ^ k) =
        α ^ (k + 1) - β ^ (k + 1) := by
    apply binet_recurrence (a := fun n => (qExpansion 1 ModularForm.discriminant).coeff n)
      ModularForm.discriminant_qExpansion_coeff_one hsum
    intro k
    rw [← hsum, hprod]
    exact hRec p hp k
  have hbinet_β : ∀ k : ℕ,
      (β - α) * (qExpansion 1 ModularForm.discriminant).coeff (p ^ k) =
        β ^ (k + 1) - α ^ (k + 1) := by
    intro k
    have hk := hbinet_α k
    linear_combination -hk
  have hα_le : ‖α‖ ≤ (p : ℝ) ^ ((11 : ℝ) / 2) :=
    norm_le_of_binet (a := fun n => (qExpansion 1 ModularForm.discriminant).coeff n)
      hp hnorm_prod hbinet_α (hGrowth p hp)
  have hβ_le : ‖β‖ ≤ (p : ℝ) ^ ((11 : ℝ) / 2) :=
    norm_le_of_binet (a := fun n => (qExpansion 1 ModularForm.discriminant).coeff n)
      hp (by rw [mul_comm]; exact hnorm_prod) hbinet_β (hGrowth p hp)
  set R0 : ℝ := (p : ℝ) ^ ((11 : ℝ) / 2)
  have hR0_pos : 0 < R0 := Real.rpow_pos_of_pos hp_pos _
  have hR0_sq : R0 * R0 = (p : ℝ) ^ 11 := by
    rw [← sq]
    dsimp [R0]
    rw [← Real.rpow_mul_natCast hp_pos.le]
    norm_num
  have hα_eq : ‖α‖ = R0 := by
    by_contra hne
    have hlt : ‖α‖ < R0 := lt_of_le_of_ne hα_le hne
    have h1 : ‖α‖ * ‖β‖ ≤ ‖α‖ * R0 := mul_le_mul_of_nonneg_left hβ_le (norm_nonneg α)
    have h2 : ‖α‖ * R0 < R0 * R0 := mul_lt_mul_of_pos_right hlt hR0_pos
    linarith [hnorm_prod, hR0_sq]
  have hβ_eq : ‖β‖ = R0 := by
    by_contra hne
    have hlt : ‖β‖ < R0 := lt_of_le_of_ne hβ_le hne
    have h1 : ‖β‖ * ‖α‖ ≤ ‖β‖ * R0 := mul_le_mul_of_nonneg_left hα_le (norm_nonneg β)
    have h2 : ‖β‖ * R0 < R0 * R0 := mul_lt_mul_of_pos_right hlt hR0_pos
    linarith [hnorm_prod, hR0_sq]
  exact ⟨α, β, hsum, hprod, hα_eq, hβ_eq⟩

end OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R2
