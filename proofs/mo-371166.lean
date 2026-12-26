import OMAStatements.S_mo_371166
import Mathlib

namespace OMA_Helpers

open Polynomial Filter Topology

lemma poly_lim (P : Polynomial ℂ) (n : ℕ) (hn : P.natDegree ≤ n) :
    Tendsto (fun p : ℕ => ‖P.eval (p : ℂ)‖ / (p : ℝ) ^ n) atTop (𝓝 ‖P.coeff n‖) := by
  set g : ℂ → ℂ := fun q => ∑ i ∈ Finset.range (n + 1), P.coeff i * q ^ (n - i) with hg
  have hgc : Continuous g := by
    simp only [hg]; fun_prop
  have hg0 : g 0 = P.coeff n := by
    simp only [hg]
    rw [Finset.sum_eq_single n]
    · simp
    · intro i hi hin
      have : n - i ≠ 0 := by
        have := Finset.mem_range.1 hi; omega
      simp [zero_pow this]
    · intro h; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self n)) h
  have hinv : Tendsto (fun p : ℕ => ((p : ℂ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)
  have h1 : Tendsto (fun p : ℕ => g ((p : ℂ))⁻¹) atTop (𝓝 (P.coeff n)) := by
    rw [← hg0]; exact (hgc.tendsto 0).comp hinv
  have h2 := h1.norm
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with p hp
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have heval : P.eval (p : ℂ) = ∑ i ∈ Finset.range (n + 1), P.coeff i * (p : ℂ) ^ i :=
    eval_eq_sum_range' (by omega) _
  have : g ((p : ℂ))⁻¹ = P.eval (p : ℂ) / (p : ℂ) ^ n := by
    rw [heval, Finset.sum_div]
    simp only [hg]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := by have := Finset.mem_range.1 hi; omega
    have hpn : (p : ℂ) ^ n = (p : ℂ) ^ (n - i) * (p : ℂ) ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hi']
    rw [hpn, inv_pow]
    field_simp
  rw [this, norm_div, norm_pow, Complex.norm_natCast]

lemma lsum_bound (d : ℕ) (b : Fin (d + 1) → ℕ) (α : ∀ k : Fin (d + 1), ℕ → Fin (b k) → ℂ) (p : ℕ)
    (h : ∀ k j, ‖α k p j‖ = (p : ℝ) ^ ((k : ℝ) / 2)) :
    ‖OMA.S_mo_371166.lefschetzSum d b α p‖ ≤
      ∑ k : Fin (d + 1), (b k : ℝ) * (p : ℝ) ^ ((k : ℝ) / 2) := by
  unfold OMA.S_mo_371166.lefschetzSum
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  refine (norm_sum_le _ _).trans ?_
  simp [h]

lemma rhs_lim (d n : ℕ) (hd : d ≤ 2 * n) (b : Fin (d + 1) → ℕ) :
    Tendsto (fun p : ℕ => ∑ k : Fin (d + 1), (b k : ℝ) * (p : ℝ) ^ ((k : ℝ) / 2 - n)) atTop
      (𝓝 (∑ k : Fin (d + 1), (b k : ℝ) * (if (k : ℕ) = 2 * n then 1 else 0))) := by
  refine tendsto_finset_sum _ fun k _ => (tendsto_const_nhds.mul ?_)
  split_ifs with hk
  · have : (k : ℝ) / 2 - n = 0 := by
      have : (k : ℝ) = 2 * n := by exact_mod_cast hk
      rw [this]; ring
    simp [this]
  · have hlt : (k : ℕ) < 2 * n := by have := k.isLt; omega
    have hpos : 0 < (n : ℝ) - (k : ℝ) / 2 := by
      have : (k : ℝ) + 1 ≤ 2 * n := by exact_mod_cast hlt
      linarith
    have := (tendsto_rpow_neg_atTop hpos).comp tendsto_natCast_atTop_atTop
    refine this.congr fun p => ?_
    simp only [Function.comp_apply, neg_sub]

lemma key (d : ℕ) (b : Fin (d + 1) → ℕ) (α : ∀ k : Fin (d + 1), ℕ → Fin (b k) → ℂ)
    (P : Polynomial ℂ) (S : Set ℕ) (hS : S.Infinite)
    (hα : ∀ p ∈ S, ∀ k j, ‖α k p j‖ = (p : ℝ) ^ ((k : ℝ) / 2))
    (hP : ∀ p ∈ S, P.eval (p : ℂ) = OMA.S_mo_371166.lefschetzSum d b α p)
    (n : ℕ) (hn : P.natDegree ≤ n) (hd : d ≤ 2 * n) :
    ‖P.coeff n‖ ≤ ∑ k : Fin (d + 1), (b k : ℝ) * (if (k : ℕ) = 2 * n then 1 else 0) := by
  have hfr := (Nat.frequently_atTop_iff_infinite (p := fun x => x ∈ S)).2 hS
  set F : Filter ℕ := (atTop : Filter ℕ) ⊓ Filter.principal S with hF
  haveI hne : NeBot F := frequently_iff_neBot.1 hfr
  have t1 : Tendsto (fun p : ℕ => ‖P.eval (p : ℂ)‖ / (p : ℝ) ^ n) F (𝓝 ‖P.coeff n‖) :=
    (poly_lim P n hn).mono_left inf_le_left
  have t2 : Tendsto (fun p : ℕ => ∑ k : Fin (d + 1), (b k : ℝ) * (p : ℝ) ^ ((k : ℝ) / 2 - n)) F
      (𝓝 (∑ k : Fin (d + 1), (b k : ℝ) * (if (k : ℕ) = 2 * n then 1 else 0))) :=
    (rhs_lim d n hd b).mono_left inf_le_left
  refine le_of_tendsto_of_tendsto t1 t2 ?_
  filter_upwards [mem_inf_of_left (eventually_ge_atTop 1),
    mem_inf_of_right (mem_principal_self S)] with p hp hpS
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  rw [div_le_iff₀ (pow_pos hp0 n), Finset.sum_mul, hP p hpS]
  refine (lsum_bound d b α p (hα p hpS)).trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
  rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hp0, sub_add_cancel]

end OMA_Helpers

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_371166.main := by
  have part1 : ∀ (d : ℕ) (b : Fin (d + 1) → ℕ) (α : ∀ k : Fin (d + 1), ℕ → Fin (b k) → ℂ)
      (P : Polynomial ℂ) (S : Set ℕ), S.Infinite →
      (∀ p ∈ S, ∀ k j, ‖α k p j‖ = (p : ℝ) ^ ((k : ℝ) / 2)) →
      (∀ p ∈ S, P.eval (p : ℂ) = OMA.S_mo_371166.lefschetzSum d b α p) →
      P.natDegree ≤ d / 2 := by
    intro d b α P S hS hα hP
    by_contra hlt
    push_neg at hlt
    have h := OMA_Helpers.key d b α P S hS hα hP P.natDegree le_rfl (by omega)
    have h0 : ∑ k : Fin (d + 1), (b k : ℝ) * (if (k : ℕ) = 2 * P.natDegree then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have : (k : ℕ) ≠ 2 * P.natDegree := by have := k.isLt; omega
      simp [this]
    rw [h0] at h
    have hc : P.leadingCoeff = 0 := norm_le_zero_iff.1 h
    rw [Polynomial.leadingCoeff_eq_zero] at hc
    rw [hc] at hlt; simp at hlt
  refine ⟨part1, ?_, ?_, ?_⟩
  · intro m b α P S hS hα hP
    have hdeg := part1 (2 * m) b α P S hS hα hP
    have hdeg' : P.natDegree ≤ m := by omega
    have h := OMA_Helpers.key (2 * m) b α P S hS hα hP m hdeg' le_rfl
    rw [Finset.sum_eq_single (⟨2 * m, by omega⟩ : Fin (2 * m + 1))] at h
    · simpa using h
    · intro k _ hk
      have : (k : ℕ) ≠ 2 * m := fun h => hk (Fin.ext h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro N c c' S hS hP
    let Q : Polynomial ℂ := ∑ i : Fin N, C ((c i : ℂ) - c' i) * X ^ (i : ℕ)
    have hQ : Q = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      refine Set.Infinite.mono ?_ (hS.image (Nat.cast_injective (R := ℂ)).injOn)
      rintro _ ⟨p, hp, rfl⟩
      simp only [Set.mem_setOf_eq, IsRoot, Q, eval_finset_sum, eval_mul, eval_C, eval_pow,
        eval_X, sub_mul, Finset.sum_sub_distrib]
      rw [hP p hp, sub_self]
    funext i
    have := congrArg (fun q => q.coeff i) hQ
    simp only [Q, finset_sum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
    rw [Finset.sum_eq_single i] at this
    · simp at this; exact_mod_cast sub_eq_zero.1 this
    · intro j _ hj; rw [if_neg]; exact fun h => hj (Fin.ext h.symm)
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro p
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · exact ⟨fun _ => 0, by simp, by simp, fun h => absurd h (lt_irrefl 0)⟩
    · refine ⟨![(p : ℂ), (p : ℂ) * Complex.I, -((p : ℂ) * Complex.I)], ?_, ?_, ?_⟩
      · intro j; fin_cases j <;> simp
      · simp [Fin.sum_univ_three]
      · intro _ h
        have := congrArg Complex.re h
        simp at this
        norm_cast at this
        omega
