import OMAReductions.R_flagged_hesse_ququart_projective_simulability_R1
import Mathlib

-- Credit: @longvvy

open OMA.S_flagged_hesse_ququart_projective_simulability
open OMA.R_flagged_hesse_ququart_projective_simulability_R1
open Matrix

private lemma star_mul_self (x : ℂ) : star x * x = (Complex.normSq x : ℂ) := by
  apply Complex.ext
  · simp [Complex.normSq_apply]
  · simp [Complex.normSq_apply]; ring

private lemma vec_eq_zero_of_star_dot_self_eq_zero {y : Fin 4 → ℂ} (h : star y ⬝ᵥ y = 0) :
    y = 0 := by
  have hsum : ∑ i : Fin 4, Complex.normSq (y i) = 0 := by
    have hre := congrArg Complex.re h
    simp only [dotProduct, Pi.star_apply, star_mul_self, Complex.re_sum,
      Complex.ofReal_re, Complex.zero_re] at hre
    exact hre
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Complex.normSq_nonneg (y i))).mp hsum
  funext i
  exact Complex.normSq_eq_zero.mp (hzero i (Finset.mem_univ i))

private lemma star_dot_proj_mulVec {M : M4} (hh : Mᴴ = M) (hi : M * M = M) (w : Fin 4 → ℂ) :
    star w ⬝ᵥ (M *ᵥ w) = ∑ i : Fin 4, (Complex.normSq ((M *ᵥ w) i) : ℂ) := by
  calc
    star w ⬝ᵥ (M *ᵥ w)
        = star w ⬝ᵥ ((M * M) *ᵥ w) := by rw [hi]
    _ = star w ⬝ᵥ (Mᴴ *ᵥ (M *ᵥ w)) := by rw [← Matrix.mulVec_mulVec, hh]
    _ = (star w ᵥ* Mᴴ) ⬝ᵥ (M *ᵥ w) := by rw [Matrix.dotProduct_mulVec]
    _ = star (M *ᵥ w) ⬝ᵥ (M *ᵥ w) := by rw [Matrix.star_mulVec]
    _ = ∑ i : Fin 4, (Complex.normSq ((M *ᵥ w) i) : ℂ) := by
        simp only [dotProduct, Pi.star_apply, star_mul_self]

private lemma proj_mulVec_re_nonneg {M : M4} (hh : Mᴴ = M) (hi : M * M = M) (w : Fin 4 → ℂ) :
    0 ≤ (star w ⬝ᵥ (M *ᵥ w)).re := by
  rw [star_dot_proj_mulVec hh hi]
  simp only [Complex.re_sum, Complex.ofReal_re]
  exact Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _

private lemma proj_mulVec_eq_zero_of_re_eq_zero {M : M4} (hh : Mᴴ = M) (hi : M * M = M)
    {w : Fin 4 → ℂ} (h0 : (star w ⬝ᵥ (M *ᵥ w)).re = 0) : M *ᵥ w = 0 := by
  rw [star_dot_proj_mulVec hh hi] at h0
  simp only [Complex.re_sum, Complex.ofReal_re] at h0
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Complex.normSq_nonneg ((M *ᵥ w) i))).mp h0
  funext i
  exact Complex.normSq_eq_zero.mp (hzero i (Finset.mem_univ i))

private lemma proj_rank1_dichotomy {Q : M4} {u : Fin 4 → ℂ}
    (hh : Qᴴ = Q) (hi : Q * Q = Q)
    (hu : star u ⬝ᵥ u ≠ 0)
    (hker : ∀ w : Fin 4 → ℂ, star u ⬝ᵥ w = 0 → Q *ᵥ w = 0) :
    (Q = 0 ∧ (Q.trace).re = 0) ∨ (Q *ᵥ u = u ∧ (Q.trace).re = 1) := by
  let d : ℂ := star u ⬝ᵥ u
  let c : ℂ := (star u ⬝ᵥ (Q *ᵥ u)) / d
  let y : Fin 4 → ℂ := Q *ᵥ u - c • u
  have huy : star u ⬝ᵥ y = 0 := by
    simp only [y, dotProduct_sub, dotProduct_smul, smul_eq_mul, c, d]
    field_simp [hu]
    ring
  have hQy : Q *ᵥ y = 0 := hker y huy
  have hyu : star y ⬝ᵥ u = 0 := by
    have hconj : star (star u ⬝ᵥ y) = star y ⬝ᵥ u := by
      simp [dotProduct, mul_comm]
    rw [← hconj, huy, star_zero]
  have hyQu : star y ⬝ᵥ (Q *ᵥ u) = 0 := by
    calc
      star y ⬝ᵥ (Q *ᵥ u)
          = (star y ᵥ* Q) ⬝ᵥ u := by rw [Matrix.dotProduct_mulVec]
      _ = (star y ᵥ* Qᴴ) ⬝ᵥ u := by rw [hh]
      _ = star (Q *ᵥ y) ⬝ᵥ u := by rw [Matrix.star_mulVec]
      _ = 0 := by simp [hQy]
  have hyy : star y ⬝ᵥ y = 0 := by
    simp only [y, dotProduct_sub, dotProduct_smul, smul_eq_mul, hyQu, hyu, mul_zero, sub_self]
  have hQu : Q *ᵥ u = c • u := sub_eq_zero.mp (vec_eq_zero_of_star_dot_self_eq_zero hyy)
  have hu_ne : u ≠ 0 := by
    intro h0
    apply hu
    simp [h0]
  have hcsq : c * c = c := by
    have h1 : Q *ᵥ (Q *ᵥ u) = c • u := by
      rw [Matrix.mulVec_mulVec, hi, hQu]
    have h2 : Q *ᵥ (Q *ᵥ u) = (c * c) • u := by
      rw [hQu, Matrix.mulVec_smul, hQu, smul_smul]
    have h3 : (c * c - c) • u = 0 := by
      rw [sub_smul, ← h2, ← h1, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h3).resolve_right hu_ne)
  have hc01 : c = 0 ∨ c = 1 := by
    have hfac : c * (c - 1) = 0 := by linear_combination hcsq
    exact (mul_eq_zero.mp hfac).imp id sub_eq_zero.mp
  have hQx : ∀ x : Fin 4 → ℂ, Q *ᵥ x = (c * ((star u ⬝ᵥ x) / d)) • u := by
    intro x
    let w : Fin 4 → ℂ := x - ((star u ⬝ᵥ x) / d) • u
    have huw : star u ⬝ᵥ w = 0 := by
      simp only [w, dotProduct_sub, dotProduct_smul, smul_eq_mul, d]
      field_simp [hu]
      ring
    have hQw : Q *ᵥ w = 0 := hker w huw
    have hx_eq : Q *ᵥ x = Q *ᵥ (((star u ⬝ᵥ x) / d) • u) := by
      have : Q *ᵥ x - Q *ᵥ (((star u ⬝ᵥ x) / d) • u) = 0 := by
        rw [← Matrix.mulVec_sub]; exact hQw
      exact sub_eq_zero.mp this
    rw [hx_eq, Matrix.mulVec_smul, hQu, smul_smul, mul_comm]
  rcases hc01 with hc0 | hc1
  · left
    have hQ0 : Q = 0 := by
      ext i j
      have h := congrFun (hQx (Pi.single j 1)) i
      simp only [hc0, zero_mul, zero_smul, Pi.zero_apply] at h
      simpa [Matrix.mulVec_single] using h
    refine ⟨hQ0, ?_⟩
    simp [hQ0]
  · right
    have hQu1 : Q *ᵥ u = u := by simpa [hc1] using hQu
    have hQmat : Q = d⁻¹ • Matrix.vecMulVec u (star u) := by
      ext i j
      have h := congrFun (hQx (Pi.single j 1)) i
      simp only [hc1, one_mul, Matrix.mulVec_single, Pi.smul_apply, smul_eq_mul,
        div_eq_mul_inv] at h
      have hdot : star u ⬝ᵥ Pi.single j (1 : ℂ) = star (u j) := by
        simp [dotProduct, Pi.single_apply]
      rw [hdot] at h
      simp only [Matrix.col_apply, MulOpposite.op_one, one_smul] at h
      simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, Pi.star_apply]
      rw [h]
      ring
    have htr : Q.trace = 1 := by
      rw [hQmat, Matrix.trace_smul, smul_eq_mul]
      have hvt : (Matrix.vecMulVec u (star u)).trace = d := by
        simp [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, dotProduct, d, mul_comm]
      rw [hvt]
      exact inv_mul_cancel₀ hu
    refine ⟨hQu1, ?_⟩
    simp [htr]

private lemma ω_sq_add_ω_add_one : ω ^ 2 + ω + 1 = 0 := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp [ω, sq]
    nlinarith [hsq]
  · simp [ω, sq]
    ring

private lemma ω_cube : ω ^ 3 = 1 := by
  linear_combination (ω - 1) * ω_sq_add_ω_add_one

private lemma star_ω : star ω = ω ^ 2 := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp [ω, sq]
    nlinarith [hsq]
  · simp [ω, sq]
    ring

private lemma ω_ne_zero : ω ≠ 0 := by
  intro h
  have := ω_cube
  simp [h] at this

private lemma one_add_ω_ne_zero : 1 + ω ≠ 0 := by
  intro h
  have h0 : ω ^ 2 = 0 := by linear_combination ω_sq_add_ω_add_one - h
  exact pow_ne_zero 2 ω_ne_zero h0

private lemma one_add_ω_sq_ne_zero : 1 + ω ^ 2 ≠ 0 := by
  intro h
  have h0 : ω = 0 := by linear_combination ω_sq_add_ω_add_one - h
  exact ω_ne_zero h0

private lemma one_add_star_ω_pow_mul_ω_pow_ne_zero {k₁ k₂ : ℕ} (hk₁ : k₁ < 3) (hk₂ : k₂ < 3) :
    1 + star (ω ^ k₁) * ω ^ k₂ ≠ 0 := by
  have h1 : star ω * ω = 1 := by rw [star_ω]; linear_combination ω_cube
  have h2 : star ω * (ω * ω) = ω := by
    rw [star_ω]; linear_combination ω * ω_cube
  have h3 : star (ω ^ 2) * ω = ω ^ 2 := by
    rw [star_pow, star_ω]; linear_combination ω ^ 2 * ω_cube
  have h4 : star (ω ^ 2) * ω ^ 2 = 1 := by
    rw [star_pow, star_ω]; linear_combination (ω ^ 3 + 1) * ω_cube
  interval_cases k₁ <;> interval_cases k₂
  · norm_num
  · simpa using one_add_ω_ne_zero
  · simpa using one_add_ω_sq_ne_zero
  · simpa [star_ω] using one_add_ω_sq_ne_zero
  · rw [pow_one, h1]; norm_num
  · rw [pow_one, sq, h2]; exact one_add_ω_ne_zero
  · rw [star_pow, star_ω, pow_zero, mul_one,
      show (ω ^ 2) ^ 2 = ω by linear_combination ω * ω_cube]
    exact one_add_ω_ne_zero
  · rw [pow_one, h3]; exact one_add_ω_sq_ne_zero
  · rw [h4]; norm_num

private lemma star_z_dot_z_ne_zero {r₁ r₂ k₁ k₂ : ℕ}
    (hr₁ : r₁ < 3) (hr₂ : r₂ < 3) (hk₁ : k₁ < 3) (hk₂ : k₂ < 3) :
    star (z r₁ k₁) ⬝ᵥ z r₂ k₂ ≠ 0 := by
  have hsame := one_add_star_ω_pow_mul_ω_pow_ne_zero hk₁ hk₂
  simp only [dotProduct, Fin.sum_univ_four, Pi.star_apply, z, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, e]
  interval_cases r₁ <;> interval_cases r₂
  · simpa using hsame
  · simp [ω_ne_zero]
  · simp [ω_ne_zero]
  · simp [ω_ne_zero]
  · simpa [add_comm] using hsame
  · simp [ω_ne_zero]
  · simp [ω_ne_zero]
  · simp [ω_ne_zero]
  · simpa using hsame

private noncomputable def hv (a : Fin 10) : Fin 4 → ℂ :=
  if a.val < 9 then z (a.val / 3) (a.val % 3) else e 3

private noncomputable def hscale (a : Fin 10) : ℂ :=
  if a.val < 9 then 1 / 6 else 1

private lemma flaggedHesse_eq (a : Fin 10) :
    flaggedHesse a = hscale a • Matrix.vecMulVec (hv a) (star (hv a)) := by
  unfold flaggedHesse hscale hv
  split_ifs with h
  · rfl
  · simp

private lemma star_hv_dot_hv_ne_zero (a : Fin 10) : star (hv a) ⬝ᵥ hv a ≠ 0 := by
  unfold hv
  split_ifs with h
  · exact star_z_dot_z_ne_zero (by omega) (by omega) (by omega) (by omega)
  · simp [dotProduct, Fin.sum_univ_four, e]

private lemma star_hv_dot_hv_ne_zero_of_lt9 {a b : Fin 10} (ha : a.val < 9) (hb : b.val < 9) :
    star (hv a) ⬝ᵥ hv b ≠ 0 := by
  unfold hv
  rw [if_pos ha, if_pos hb]
  exact star_z_dot_z_ne_zero (by omega) (by omega) (by omega) (by omega)

private lemma depolarize_one {N : ℕ} (E : Fin N → M4) : depolarize 1 E = E := by
  funext a
  unfold depolarize
  simp

theorem OMA.solution : OMA.R_flagged_hesse_ququart_projective_simulability_R1.H1 := by
  intro hF
  exfalso
  rw [depolarize_one] at hF
  obtain ⟨L, p, P, _, hp_nn, hp_sum, hP_proj, hP_orth, hP_sum, hP_rep⟩ := hF
  have hex : ∃ j₀ : Fin L, 0 < p j₀ := by
    by_contra h
    push Not at h
    have hzero : ∑ j : Fin L, p j = 0 :=
      Finset.sum_eq_zero fun j _ => le_antisymm (h j) (hp_nn j)
    linarith [hp_sum, hzero]
  obtain ⟨j₀, hp₀⟩ := hex
  let Q : Fin 10 → M4 := P j₀
  have hker : ∀ a : Fin 10, ∀ w : Fin 4 → ℂ, star (hv a) ⬝ᵥ w = 0 → Q a *ᵥ w = 0 := by
    intro a w hw
    have hF0 : star w ⬝ᵥ (flaggedHesse a *ᵥ w) = 0 := by
      rw [flaggedHesse_eq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      have hvec : Matrix.vecMulVec (hv a) (star (hv a)) *ᵥ w = 0 := by
        funext i
        calc
          (Matrix.vecMulVec (hv a) (star (hv a)) *ᵥ w) i
              = hv a i * (star (hv a) ⬝ᵥ w) := by
                simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
                  Finset.mul_sum, mul_assoc]
          _ = 0 := by rw [hw, mul_zero]
      rw [hvec, dotProduct_zero, mul_zero]
    have hsum_re : ∑ j : Fin L, p j * (star w ⬝ᵥ (P j a *ᵥ w)).re = 0 := by
      have hre := congrArg Complex.re hF0
      rw [hP_rep a, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum] at hre
      have hterm : ∀ j : Fin L,
          (star w ⬝ᵥ (((p j : ℂ) • P j a) *ᵥ w)).re = p j * (star w ⬝ᵥ (P j a *ᵥ w)).re := by
        intro j
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
      simp_rw [hterm] at hre
      simpa using hre
    have hterm_nn : ∀ j ∈ Finset.univ, 0 ≤ p j * (star w ⬝ᵥ (P j a *ᵥ w)).re := fun j _ =>
      mul_nonneg (hp_nn j) (proj_mulVec_re_nonneg (hP_proj j a).1 (hP_proj j a).2 w)
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_re j₀ (Finset.mem_univ j₀)
    have hQre0 : (star w ⬝ᵥ (Q a *ᵥ w)).re = 0 := (mul_eq_zero.mp hterm0).resolve_left (ne_of_gt hp₀)
    exact proj_mulVec_eq_zero_of_re_eq_zero (hP_proj j₀ a).1 (hP_proj j₀ a).2 hQre0
  have hdich : ∀ a : Fin 10,
      (Q a = 0 ∧ ((Q a).trace).re = 0) ∨ (Q a *ᵥ hv a = hv a ∧ ((Q a).trace).re = 1) :=
    fun a => proj_rank1_dichotomy (hP_proj j₀ a).1 (hP_proj j₀ a).2 (star_hv_dot_hv_ne_zero a) (hker a)
  have htr_le_one : ∀ a : Fin 10, ((Q a).trace).re ≤ 1 := by
    intro a
    rcases hdich a with ⟨_, h0⟩ | ⟨_, h1⟩ <;> linarith
  have huniq : ∀ a b : Fin 10, a.val < 9 → b.val < 9 →
      ((Q a).trace).re = 1 → ((Q b).trace).re = 1 → a = b := by
    intro a b ha hb hta htb
    by_contra hab
    have hQa : Q a *ᵥ hv a = hv a := by
      rcases hdich a with ⟨_, h0⟩ | ⟨hva, _⟩
      · linarith
      · exact hva
    have hQb : Q b *ᵥ hv b = hv b := by
      rcases hdich b with ⟨_, h0⟩ | ⟨hvb, _⟩
      · linarith
      · exact hvb
    have hzero : star (hv a) ⬝ᵥ hv b = 0 := by
      calc
        star (hv a) ⬝ᵥ hv b
            = star (Q a *ᵥ hv a) ⬝ᵥ (Q b *ᵥ hv b) := by rw [hQa, hQb]
        _ = (star (hv a) ᵥ* (Q a)ᴴ) ⬝ᵥ (Q b *ᵥ hv b) := by rw [Matrix.star_mulVec]
        _ = star (hv a) ⬝ᵥ ((Q a)ᴴ *ᵥ (Q b *ᵥ hv b)) := by rw [← Matrix.dotProduct_mulVec]
        _ = star (hv a) ⬝ᵥ ((Q a * Q b) *ᵥ hv b) := by rw [(hP_proj j₀ a).1, Matrix.mulVec_mulVec]
        _ = 0 := by rw [hP_orth j₀ a b hab, Matrix.zero_mulVec, dotProduct_zero]
    exact star_hv_dot_hv_ne_zero_of_lt9 ha hb hzero
  have hsum_lt9 : ∑ a ∈ Finset.univ.filter (fun a : Fin 10 => a.val < 9), ((Q a).trace).re ≤ 1 := by
    let S := Finset.univ.filter (fun a : Fin 10 => a.val < 9 ∧ ((Q a).trace).re = 1)
    have hsplit :
        ∑ a ∈ Finset.univ.filter (fun a : Fin 10 => a.val < 9), ((Q a).trace).re =
        ∑ a ∈ S, ((Q a).trace).re := by
      symm
      apply Finset.sum_subset
      · intro a ha
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        exact ha.1
      · intro a ha haS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at haS
        rcases hdich a with ⟨_, h0⟩ | ⟨_, h1⟩
        · exact h0
        · exact absurd h1 (haS ha)
    rw [hsplit]
    have hS1 : ∑ a ∈ S, ((Q a).trace).re = (S.card : ℝ) := by
      have : ∀ a ∈ S, ((Q a).trace).re = 1 := fun a ha =>
        (Finset.mem_filter.mp ha).2.2
      simp [Finset.sum_congr rfl this]
    rw [hS1]
    have hcard : S.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
      huniq a b (Finset.mem_filter.mp ha).2.1 (Finset.mem_filter.mp hb).2.1
        (Finset.mem_filter.mp ha).2.2 (Finset.mem_filter.mp hb).2.2
    exact_mod_cast hcard
  have hsum_total_le : ∑ a : Fin 10, ((Q a).trace).re ≤ 2 := by
    have hpart : ∑ a : Fin 10, ((Q a).trace).re =
        (∑ a ∈ Finset.univ.filter (fun a : Fin 10 => a.val < 9), ((Q a).trace).re) +
        (∑ a ∈ Finset.univ.filter (fun a : Fin 10 => ¬ a.val < 9), ((Q a).trace).re) := by
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin 10 => a.val < 9) _).symm
    have hfilt9 : Finset.univ.filter (fun a : Fin 10 => ¬ a.val < 9) = {9} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      omega
    rw [hpart, hfilt9, Finset.sum_singleton]
    linarith [hsum_lt9, htr_le_one 9]
  have hsum_total_eq : ∑ a : Fin 10, ((Q a).trace).re = 4 := by
    calc
      ∑ a : Fin 10, ((Q a).trace).re
          = (∑ a : Fin 10, (Q a).trace).re := by rw [Complex.re_sum]
      _ = ((∑ a : Fin 10, Q a).trace).re := by rw [← Matrix.trace_sum]
      _ = ((1 : M4).trace).re := by rw [hP_sum j₀]
      _ = 4 := by simp [Matrix.trace_one]
  linarith [hsum_total_le, hsum_total_eq]
