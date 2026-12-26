import OMAReductions.R_mo_485683_R1
import Mathlib

-- Credit: @longvvy

-- Credit: @bigdegenenergy

namespace OMA.P_mo_485683_R1_H2

open OMA.S_mo_485683
open scoped ENNReal InnerProductSpace

private noncomputable def powAut {A : Type*} [Semiring A] [Algebra ℂ A] [Star A]
    (e : A ≃⋆ₐ[ℂ] A) : ℕ → (A ≃⋆ₐ[ℂ] A)
  | 0 => StarAlgEquiv.refl ℂ A
  | n + 1 => (powAut e n).trans e

private lemma powAut_zero {A : Type*} [Semiring A] [Algebra ℂ A] [Star A]
    (e : A ≃⋆ₐ[ℂ] A) (x : A) : powAut e 0 x = x := rfl

private lemma powAut_succ {A : Type*} [Semiring A] [Algebra ℂ A] [Star A]
    (e : A ≃⋆ₐ[ℂ] A) (n : ℕ) (x : A) : powAut e (n + 1) x = e (powAut e n x) := rfl

private lemma powAut_one {A : Type*} [Semiring A] [Algebra ℂ A] [Star A]
    (e : A ≃⋆ₐ[ℂ] A) (x : A) : powAut e 1 x = e x := rfl

private lemma powAut_add {A : Type*} [Semiring A] [Algebra ℂ A] [Star A]
    (e : A ≃⋆ₐ[ℂ] A) (m n : ℕ) (x : A) :
    powAut e (m + n) x = powAut e n (powAut e m x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc, powAut_succ, powAut_succ, ih]

private lemma powAut_mul {A : Type*} [Semiring A] [Algebra ℂ A] [Star A]
    (e : A ≃⋆ₐ[ℂ] A) (m n : ℕ) (x : A) :
    powAut (powAut e m) n x = powAut e (m * n) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [powAut_succ, ih, Nat.mul_succ, powAut_add]

private lemma powAut_congr {A : Type*} [Semiring A] [Algebra ℂ A] [Star A]
    (e₁ e₂ : A ≃⋆ₐ[ℂ] A) (h : ∀ x, e₁ x = e₂ x) (n : ℕ) (x : A) :
    powAut e₁ n x = powAut e₂ n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [powAut_succ, powAut_succ, ih, h]

private lemma powAut_comm {A : Type*} [Semiring A] [Algebra ℂ A] [Star A]
    (e₁ e₂ : A ≃⋆ₐ[ℂ] A) (hcomm : ∀ x, e₁ (e₂ x) = e₂ (e₁ x)) (n : ℕ) (x : A) :
    powAut e₁ n (e₂ x) = e₂ (powAut e₁ n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [powAut_succ, powAut_succ, ih, hcomm]

private lemma powAut_trans_of_comm {A : Type*} [Semiring A] [Algebra ℂ A] [Star A]
    (e₁ e₂ : A ≃⋆ₐ[ℂ] A) (hcomm : ∀ x, e₁ (e₂ x) = e₂ (e₁ x)) (n : ℕ) (x : A) :
    powAut (e₂.trans e₁) n x = powAut e₁ n (powAut e₂ n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [powAut_succ, ih]
    change e₁ (e₂ (powAut e₁ n (powAut e₂ n x))) = _
    rw [← powAut_comm e₁ e₂ hcomm n (powAut e₂ n x), ← powAut_succ, ← powAut_succ]

private lemma powAut_b_eq {A : Type*} [Semiring A] [Algebra ℂ A] [Star A]
    {δ : ℝ} {b : ℝ → (A ≃⋆ₐ[ℂ] A)}
    (hb0 : ∀ T, b 0 T = T)
    (hbadd : ∀ s t, |s| < δ → |t| < δ → |s + t| < δ → ∀ T, b (s + t) T = b s (b t T))
    {u : ℝ} {k : ℕ} (hk : (k : ℝ) * |u| < δ) (T : A) :
    powAut (b u) k T = b ((k : ℝ) * u) T := by
  induction k with
  | zero =>
    simpa [powAut_zero] using (hb0 T).symm
  | succ k ih =>
    have h1 : (k : ℝ) * |u| < δ := by
      have hle : (k : ℝ) * |u| ≤ ((k + 1 : ℕ) : ℝ) * |u| := by
        push_cast
        nlinarith [abs_nonneg u]
      exact lt_of_le_of_lt hle hk
    have hu : |u| < δ := by
      have hle : |u| ≤ ((k + 1 : ℕ) : ℝ) * |u| := by
        have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        nlinarith [abs_nonneg u]
      exact lt_of_le_of_lt hle hk
    have hku : |(k : ℝ) * u| < δ := by
      rwa [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
    have hsum_eq : u + (k : ℝ) * u = ((k + 1 : ℕ) : ℝ) * u := by
      push_cast
      ring
    have hsum : |u + (k : ℝ) * u| < δ := by
      rw [hsum_eq, abs_mul, abs_of_nonneg (Nat.cast_nonneg (k + 1))]
      exact hk
    rw [powAut_succ, ih h1, ← hbadd u ((k : ℝ) * u) hu hku hsum T, hsum_eq]

private lemma powAut_b_indep {A : Type*} [Semiring A] [Algebra ℂ A] [Star A]
    {δ : ℝ} {b : ℝ → (A ≃⋆ₐ[ℂ] A)}
    (hb0 : ∀ T, b 0 T = T)
    (hbadd : ∀ s t, |s| < δ → |t| < δ → |s + t| < δ → ∀ T, b (s + t) T = b s (b t T))
    {t : ℝ} {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (htm : |t| < (m : ℝ) * δ) (htn : |t| < (n : ℝ) * δ) (T : A) :
    powAut (b (t / (m : ℝ))) m T = powAut (b (t / (n : ℝ))) n T := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let u : ℝ := t / ((m : ℝ) * (n : ℝ))
  have hnu : (n : ℝ) * |u| < δ := by
    have hEq : (n : ℝ) * |u| = |t| / (m : ℝ) := by
      simp only [u, abs_div, abs_mul, abs_of_pos hmpos, abs_of_pos hnpos]
      field_simp [hm0, hn0]
    rw [hEq, div_lt_iff₀ hmpos]
    simpa [mul_comm] using htm
  have hmu : (m : ℝ) * |u| < δ := by
    have hEq : (m : ℝ) * |u| = |t| / (n : ℝ) := by
      simp only [u, abs_div, abs_mul, abs_of_pos hmpos, abs_of_pos hnpos]
      field_simp [hm0, hn0]
    rw [hEq, div_lt_iff₀ hnpos]
    simpa [mul_comm] using htn
  have hbm : ∀ X, b (t / (m : ℝ)) X = powAut (b u) n X := by
    intro X
    have hEq : (n : ℝ) * u = t / (m : ℝ) := by
      simp only [u]
      field_simp [hm0, hn0]
    rw [powAut_b_eq hb0 hbadd hnu X, hEq]
  have hbn : ∀ X, b (t / (n : ℝ)) X = powAut (b u) m X := by
    intro X
    have hEq : (m : ℝ) * u = t / (n : ℝ) := by
      simp only [u]
      field_simp [hm0, hn0]
    rw [powAut_b_eq hb0 hbadd hmu X, hEq]
  rw [powAut_congr _ _ hbm m T, powAut_mul, Nat.mul_comm, ← powAut_mul,
    ← powAut_congr _ _ hbn n T]

private noncomputable def chooseN (δ t : ℝ) : ℕ :=
  Nat.floor (|t| / δ) + 1

private lemma abs_lt_chooseN_mul {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    |t| < (chooseN δ t : ℝ) * δ := by
  have hlt : |t| / δ < (chooseN δ t : ℝ) := by
    simp only [chooseN, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one (|t| / δ)
  exact (div_lt_iff₀ hδ).mp hlt

private noncomputable def extendAut {A : Type*} [Semiring A] [Algebra ℂ A] [Star A]
    (δ : ℝ) (b : ℝ → (A ≃⋆ₐ[ℂ] A)) (t : ℝ) : A ≃⋆ₐ[ℂ] A :=
  powAut (b (t / (chooseN δ t : ℝ))) (chooseN δ t)

private lemma extendAut_indep {A : Type*} [Semiring A] [Algebra ℂ A] [Star A]
    {δ : ℝ} (hδ : 0 < δ) {b : ℝ → (A ≃⋆ₐ[ℂ] A)}
    (hb0 : ∀ T, b 0 T = T)
    (hbadd : ∀ s t, |s| < δ → |t| < δ → |s + t| < δ → ∀ T, b (s + t) T = b s (b t T))
    (t : ℝ) (m : ℕ) (hm : 0 < m) (htm : |t| < (m : ℝ) * δ) (T : A) :
    extendAut δ b t T = powAut (b (t / (m : ℝ))) m T :=
  powAut_b_indep hb0 hbadd (Nat.succ_pos _) hm (abs_lt_chooseN_mul hδ t) htm T

private lemma extendAut_eq_b {A : Type*} [Semiring A] [Algebra ℂ A] [Star A]
    {δ : ℝ} (hδ : 0 < δ) {b : ℝ → (A ≃⋆ₐ[ℂ] A)}
    (hb0 : ∀ T, b 0 T = T)
    (hbadd : ∀ s t, |s| < δ → |t| < δ → |s + t| < δ → ∀ T, b (s + t) T = b s (b t T))
    (t : ℝ) (ht : |t| < δ) (T : A) :
    extendAut δ b t T = b t T := by
  have ht1 : |t| < ((1 : ℕ) : ℝ) * δ := by simpa using ht
  simpa [powAut_one] using extendAut_indep hδ hb0 hbadd t 1 Nat.one_pos ht1 T

private lemma extendAut_add {A : Type*} [Semiring A] [Algebra ℂ A] [Star A]
    {δ : ℝ} (hδ : 0 < δ) {b : ℝ → (A ≃⋆ₐ[ℂ] A)}
    (hb0 : ∀ T, b 0 T = T)
    (hbadd : ∀ s t, |s| < δ → |t| < δ → |s + t| < δ → ∀ T, b (s + t) T = b s (b t T))
    (s t : ℝ) (T : A) :
    extendAut δ b (s + t) T = extendAut δ b s (extendAut δ b t T) := by
  let m : ℕ := Nat.floor ((|s| + |t|) / δ) + 1
  have hm : 0 < m := Nat.succ_pos _
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_bound : |s| + |t| < (m : ℝ) * δ := by
    have hlt : (|s| + |t|) / δ < (m : ℝ) := by
      simp only [m, Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one _
    exact (div_lt_iff₀ hδ).mp hlt
  have hs_lt : |s| < (m : ℝ) * δ :=
    lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg t)) hm_bound
  have ht_lt : |t| < (m : ℝ) * δ :=
    lt_of_le_of_lt (le_add_of_nonneg_left (abs_nonneg s)) hm_bound
  have hst_lt : |s + t| < (m : ℝ) * δ :=
    lt_of_le_of_lt (abs_add_le s t) hm_bound
  have hsm : |s / (m : ℝ)| < δ := by
    rw [abs_div, abs_of_pos hmpos, div_lt_iff₀ hmpos]
    simpa [mul_comm] using hs_lt
  have htm : |t / (m : ℝ)| < δ := by
    rw [abs_div, abs_of_pos hmpos, div_lt_iff₀ hmpos]
    simpa [mul_comm] using ht_lt
  have hstm : |s / (m : ℝ) + t / (m : ℝ)| < δ := by
    rw [← add_div, abs_div, abs_of_pos hmpos, div_lt_iff₀ hmpos]
    simpa [mul_comm] using hst_lt
  have htsm : |t / (m : ℝ) + s / (m : ℝ)| < δ := by
    simpa [add_comm] using hstm
  have hcomm : ∀ X, b (s / (m : ℝ)) (b (t / (m : ℝ)) X) =
      b (t / (m : ℝ)) (b (s / (m : ℝ)) X) := by
    intro X
    rw [← hbadd (s / (m : ℝ)) (t / (m : ℝ)) hsm htm hstm X, add_comm,
      hbadd (t / (m : ℝ)) (s / (m : ℝ)) htm hsm htsm X]
  have hcomp : ∀ X, b ((s + t) / (m : ℝ)) X =
      ((b (t / (m : ℝ))).trans (b (s / (m : ℝ)))) X := by
    intro X
    rw [add_div]
    exact hbadd (s / (m : ℝ)) (t / (m : ℝ)) hsm htm hstm X
  rw [extendAut_indep hδ hb0 hbadd (s + t) m hm hst_lt T,
    extendAut_indep hδ hb0 hbadd s m hm hs_lt,
    extendAut_indep hδ hb0 hbadd t m hm ht_lt,
    powAut_congr _ _ hcomp m T,
    powAut_trans_of_comm _ _ hcomm m T]

private lemma starAlgEquiv_star_mul_self {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
    [StarModule ℂ R] (S : StarSubalgebra ℂ R) (e : S ≃⋆ₐ[ℂ] S) (x : S) :
    star (e x : R) * (e x : R) = (e (star x * x) : R) := by
  have h : e (star x * x) = star (e x) * e x := by
    rw [map_mul, map_star]
  simpa using congrArg Subtype.val h.symm

private lemma scalesTrace_powAut {G : Type} [Group G] (N : VonNeumannAlgebra (H G ℕ))
    (hpos : ∀ (a : N.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra) (T : N.toStarSubalgebra),
      (T : Op G ℕ).IsPositive → (a T : Op G ℕ).IsPositive)
    (α : N.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra) {r : ℝ} (hr : 0 ≤ r)
    (hα : ScalesTrace α r) (k : ℕ) :
    ScalesTrace (powAut α k) (r ^ k) := by
  induction k with
  | zero =>
    intro T _
    simp [powAut_zero]
  | succ k ih =>
    intro T hT
    have hTk : (powAut α k T : Op G ℕ).IsPositive := hpos (powAut α k) T hT
    rw [powAut_succ, hα (powAut α k T) hTk, ih T hT, ← mul_assoc,
      ← ENNReal.ofReal_mul hr, pow_succ']

private lemma exists_finset_approx {G : Type} (ξ : H G ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ s : Finset (G × ℕ), ‖ξ - ∑ v ∈ s, ξ v • basisVector v‖ < r := by
  classical
  have hsingle : ∀ v : G × ℕ,
      lp.single (E := fun _ : G × ℕ => ℂ) (2 : ℝ≥0∞) v (ξ v) = ξ v • basisVector v := by
    intro v
    ext x
    simp only [basisVector, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply]
    by_cases h : x = v <;> simp [h]
  have hsum : HasSum (fun v : G × ℕ => ξ v • basisVector v) ξ := by
    simpa only [hsingle] using
      lp.hasSum_single (E := fun _ : G × ℕ => ℂ) ENNReal.ofNat_ne_top ξ
  rw [HasSum, Metric.tendsto_nhds] at hsum
  obtain ⟨s, hs⟩ := (hsum r hr).exists
  refine ⟨s, ?_⟩
  simpa only [dist_eq_norm, norm_sub_rev] using hs

private lemma hilbert_sot_identity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    (A B : E →L[ℂ] E) (ξ : E) :
    ‖A ξ - B ξ‖ ^ 2 =
      (⟪ξ, (star A * A) ξ⟫_ℂ).re + (⟪ξ, (star B * B) ξ⟫_ℂ).re -
        2 * (⟪B ξ, A ξ⟫_ℂ).re := by
  have h1 : ‖A ξ - B ξ‖ ^ 2 = (⟪A ξ - B ξ, A ξ - B ξ⟫_ℂ).re := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [h1, inner_sub_left, inner_sub_right, inner_sub_right]
  simp only [Complex.sub_re]
  have hAA : ⟪A ξ, A ξ⟫_ℂ = ⟪ξ, (star A * A) ξ⟫_ℂ := by
    have hmul : (star A * A) ξ = ContinuousLinearMap.adjoint A (A ξ) := rfl
    rw [hmul, ContinuousLinearMap.adjoint_inner_right]
  have hBB : ⟪B ξ, B ξ⟫_ℂ = ⟪ξ, (star B * B) ξ⟫_ℂ := by
    have hmul : (star B * B) ξ = ContinuousLinearMap.adjoint B (B ξ) := rfl
    rw [hmul, ContinuousLinearMap.adjoint_inner_right]
  have hAB : (⟪A ξ, B ξ⟫_ℂ).re = (⟪B ξ, A ξ⟫_ℂ).re := by
    rw [← inner_conj_symm (B ξ) (A ξ)]
    exact Complex.conj_re _
  rw [hAA, hBB, hAB]
  ring

private lemma wot_basis_to_all {G : Type} (F : ℝ → Op G ℕ) (T₀ : Op G ℕ)
    (hbound : ∀ t : ℝ, ‖F t‖ ≤ ‖T₀‖)
    (hwot_basis : ∀ v w : G × ℕ,
      Filter.Tendsto
        (fun t => ⟪basisVector v, F t (basisVector w)⟫_ℂ)
        (nhds 0)
        (nhds ⟪basisVector v, T₀ (basisVector w)⟫_ℂ))
    (ξ η : H G ℕ) :
    Filter.Tendsto
      (fun t => ⟪η, F t ξ⟫_ℂ)
      (nhds 0)
      (nhds ⟪η, T₀ ξ⟫_ℂ) := by
  have hwot_finset : ∀ (s₁ s₂ : Finset (G × ℕ)) (c₁ c₂ : G × ℕ → ℂ),
      Filter.Tendsto
        (fun t => ⟪∑ v ∈ s₁, c₁ v • basisVector v,
          F t (∑ w ∈ s₂, c₂ w • basisVector w)⟫_ℂ)
        (nhds 0)
        (nhds ⟪∑ v ∈ s₁, c₁ v • basisVector v,
          T₀ (∑ w ∈ s₂, c₂ w • basisVector w)⟫_ℂ) := by
    intro s₁ s₂ c₁ c₂
    have hfun : ∀ (S : Op G ℕ),
        ⟪∑ v ∈ s₁, c₁ v • basisVector v, S (∑ w ∈ s₂, c₂ w • basisVector w)⟫_ℂ =
          ∑ w ∈ s₂, c₂ w *
            ∑ v ∈ s₁, starRingEnd ℂ (c₁ v) * ⟪basisVector v, S (basisVector w)⟫_ℂ := by
      intro S
      simp only [map_sum, map_smul, inner_sum, inner_smul_right, sum_inner, inner_smul_left]
    simp only [hfun]
    refine tendsto_finsetSum s₂ fun w _ => ?_
    exact (tendsto_finsetSum s₁ fun v _ =>
      (hwot_basis v w).const_mul (starRingEnd ℂ (c₁ v))).const_mul (c₂ w)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let M : ℝ := 2 * ‖T₀‖ + 1
  have hMpos : 0 < M := by positivity
  have hD_le : ∀ t : ℝ, ‖F t - T₀‖ ≤ M := by
    intro t
    have h1 : ‖F t - T₀‖ ≤ ‖F t‖ + ‖T₀‖ := norm_sub_le (F t) T₀
    have h2 : ‖F t‖ ≤ ‖T₀‖ := hbound t
    linarith [h1, h2]
  have hr1 : 0 < ε / (3 * M * (‖ξ‖ + 1)) := by positivity
  obtain ⟨s₁, hs₁⟩ := exists_finset_approx η hr1
  let η₀ : H G ℕ := ∑ v ∈ s₁, η v • basisVector v
  have hr2 : 0 < ε / (3 * M * (‖η₀‖ + 1)) := by positivity
  obtain ⟨s₂, hs₂⟩ := exists_finset_approx ξ hr2
  let ξ₀ : H G ℕ := ∑ w ∈ s₂, ξ w • basisVector w
  have hfin := Metric.tendsto_nhds.mp (hwot_finset s₁ s₂ (fun v => η v) (fun w => ξ w))
    (ε / 3) (by positivity)
  filter_upwards [hfin] with t ht
  rw [dist_eq_norm] at ht ⊢
  let D : Op G ℕ := F t - T₀
  have hsplit : ⟪η, F t ξ⟫_ℂ - ⟪η, T₀ ξ⟫_ℂ =
      ⟪η - η₀, D ξ⟫_ℂ + ⟪η₀, D (ξ - ξ₀)⟫_ℂ + (⟪η₀, F t ξ₀⟫_ℂ - ⟪η₀, T₀ ξ₀⟫_ℂ) := by
    simp only [D, sub_apply, inner_sub_left, inner_sub_right, map_sub]
    ring
  rw [hsplit]
  have hterm1 : ‖⟪η - η₀, D ξ⟫_ℂ‖ < ε / 3 := by
    calc ‖⟪η - η₀, D ξ⟫_ℂ‖
        ≤ ‖η - η₀‖ * ‖D ξ‖ := norm_inner_le_norm _ _
      _ ≤ ‖η - η₀‖ * (‖D‖ * ‖ξ‖) := by
          gcongr
          exact D.le_opNorm ξ
      _ ≤ ‖η - η₀‖ * (M * (‖ξ‖ + 1)) := by
          have h1' : ‖D‖ * ‖ξ‖ ≤ M * (‖ξ‖ + 1) := by
            nlinarith [hD_le t, norm_nonneg D, norm_nonneg ξ]
          exact mul_le_mul_of_nonneg_left h1' (norm_nonneg _)
      _ < (ε / (3 * M * (‖ξ‖ + 1))) * (M * (‖ξ‖ + 1)) := by
          exact mul_lt_mul_of_pos_right hs₁ (by positivity)
      _ = ε / 3 := by
          have hden : M * (‖ξ‖ + 1) ≠ 0 := by positivity
          field_simp [hden]
  have hterm2 : ‖⟪η₀, D (ξ - ξ₀)⟫_ℂ‖ < ε / 3 := by
    calc ‖⟪η₀, D (ξ - ξ₀)⟫_ℂ‖
        ≤ ‖η₀‖ * ‖D (ξ - ξ₀)‖ := norm_inner_le_norm _ _
      _ ≤ ‖η₀‖ * (‖D‖ * ‖ξ - ξ₀‖) := by
          gcongr
          exact D.le_opNorm (ξ - ξ₀)
      _ ≤ (‖η₀‖ + 1) * (M * ‖ξ - ξ₀‖) := by
          have h1' : ‖D‖ * ‖ξ - ξ₀‖ ≤ M * ‖ξ - ξ₀‖ :=
            mul_le_mul_of_nonneg_right (hD_le t) (norm_nonneg _)
          have h2' : ‖η₀‖ * (‖D‖ * ‖ξ - ξ₀‖) ≤ ‖η₀‖ * (M * ‖ξ - ξ₀‖) :=
            mul_le_mul_of_nonneg_left h1' (norm_nonneg _)
          nlinarith [norm_nonneg (ξ - ξ₀), hMpos]
      _ < (‖η₀‖ + 1) * (M * (ε / (3 * M * (‖η₀‖ + 1)))) := by
          have h3' : M * ‖ξ - ξ₀‖ < M * (ε / (3 * M * (‖η₀‖ + 1))) :=
            mul_lt_mul_of_pos_left hs₂ hMpos
          exact mul_lt_mul_of_pos_left h3' (by positivity)
      _ = ε / 3 := by
          have hden : M * (‖η₀‖ + 1) ≠ 0 := by positivity
          field_simp [hden]
  calc ‖⟪η - η₀, D ξ⟫_ℂ + ⟪η₀, D (ξ - ξ₀)⟫_ℂ + (⟪η₀, F t ξ₀⟫_ℂ - ⟪η₀, T₀ ξ₀⟫_ℂ)‖
      ≤ ‖⟪η - η₀, D ξ⟫_ℂ + ⟪η₀, D (ξ - ξ₀)⟫_ℂ‖ + ‖⟪η₀, F t ξ₀⟫_ℂ - ⟪η₀, T₀ ξ₀⟫_ℂ‖ :=
        norm_add_le _ _
    _ ≤ ‖⟪η - η₀, D ξ⟫_ℂ‖ + ‖⟪η₀, D (ξ - ξ₀)⟫_ℂ‖ + ‖⟪η₀, F t ξ₀⟫_ℂ - ⟪η₀, T₀ ξ₀⟫_ℂ‖ := by
        linarith [norm_add_le ⟪η - η₀, D ξ⟫_ℂ ⟪η₀, D (ξ - ξ₀)⟫_ℂ]
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

private lemma wot_zero_to_sot_tendsto {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    (A A2 : ℝ → (E →L[ℂ] E)) (B : E →L[ℂ] E) (ξ : E)
    (hstar : ∀ h : ℝ, star (A h) * A h = A2 h)
    (ht1 : Filter.Tendsto (fun h : ℝ => ⟪ξ, A2 h ξ⟫_ℂ) (nhds 0) (nhds ⟪ξ, (star B * B) ξ⟫_ℂ))
    (ht2 : Filter.Tendsto (fun h : ℝ => ⟪B ξ, A h ξ⟫_ℂ) (nhds 0) (nhds ⟪B ξ, B ξ⟫_ℂ)) :
    Filter.Tendsto (fun h : ℝ => A h ξ) (nhds 0) (nhds (B ξ)) := by
  have hr1 : Filter.Tendsto (fun h : ℝ => (⟪ξ, A2 h ξ⟫_ℂ).re) (nhds 0)
      (nhds (⟪ξ, (star B * B) ξ⟫_ℂ).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp ht1
  have hr2 : Filter.Tendsto (fun h : ℝ => (⟪B ξ, A h ξ⟫_ℂ).re) (nhds 0)
      (nhds (⟪B ξ, B ξ⟫_ℂ).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp ht2
  have hsq : Filter.Tendsto (fun h : ℝ => ‖A h ξ - B ξ‖ ^ 2) (nhds 0) (nhds 0) := by
    have hcomb := (hr1.add (tendsto_const_nhds (x := (⟪ξ, (star B * B) ξ⟫_ℂ).re))).sub
      (hr2.const_mul 2)
    have hzero : (⟪ξ, (star B * B) ξ⟫_ℂ).re + (⟪ξ, (star B * B) ξ⟫_ℂ).re -
        2 * (⟪B ξ, B ξ⟫_ℂ).re = 0 := by
      have hBB : ⟪B ξ, B ξ⟫_ℂ = ⟪ξ, (star B * B) ξ⟫_ℂ := by
        have hmul : (star B * B) ξ = ContinuousLinearMap.adjoint B (B ξ) := rfl
        rw [hmul, ContinuousLinearMap.adjoint_inner_right]
      rw [hBB]
      ring
    rw [hzero] at hcomb
    refine hcomb.congr fun h => ?_
    rw [hilbert_sot_identity (A h) B ξ, hstar h]
  have hnorm : Filter.Tendsto (fun h : ℝ => ‖A h ξ - B ξ‖) (nhds 0) (nhds 0) := by
    have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun h => ?_
    exact Real.sqrt_sq (norm_nonneg _)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm

theorem main : OMA.R_mo_485683_R1.H2 := by
  intro G _ N h1 δ hδ b hb0 hbadd hbscale hbwot
  have hpos : ∀ (α : N.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra) (T : N.toStarSubalgebra),
      (T : Op G ℕ).IsPositive → (α T : Op G ℕ).IsPositive :=
    fun α T => (h1 α T).1
  have hnorm : ∀ (α : N.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra) (T : N.toStarSubalgebra),
      ‖(α T : Op G ℕ)‖ ≤ ‖(T : Op G ℕ)‖ :=
    fun α T => (h1 α T).2
  refine ⟨extendAut δ b, ?_, ?_, ?_, ?_⟩
  · intro T
    rw [extendAut_eq_b hδ hb0 hbadd 0 (by simpa using hδ) T, hb0 T]
  · intro s t T
    exact extendAut_add hδ hb0 hbadd s t T
  · intro t
    let m := chooseN δ t
    have hm : 0 < m := Nat.succ_pos _
    have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hm0 : (m : ℝ) ≠ 0 := ne_of_gt hmpos
    have htm : |t / (m : ℝ)| < δ := by
      rw [abs_div, abs_of_pos hmpos, div_lt_iff₀ hmpos]
      simpa [mul_comm] using abs_lt_chooseN_mul hδ t
    have hpow := scalesTrace_powAut N hpos (b (t / (m : ℝ)))
      (Real.exp_pos _).le (hbscale (t / (m : ℝ)) htm) m
    have hexp : (Real.exp (t / (m : ℝ))) ^ m = Real.exp t := by
      rw [← Real.exp_nat_mul, mul_div_cancel₀ t hm0]
    rw [hexp] at hpow
    exact hpow
  · intro T ξ
    have ha_wot : ∀ (X : N.toStarSubalgebra) (u w : H G ℕ),
        Filter.Tendsto
          (fun t => ⟪w, (extendAut δ b t X : Op G ℕ) u⟫_ℂ)
          (nhds 0)
          (nhds ⟪w, (X : Op G ℕ) u⟫_ℂ) := by
      intro X u w
      refine wot_basis_to_all (fun t => (extendAut δ b t X : Op G ℕ)) (X : Op G ℕ)
        (fun t => hnorm (extendAut δ b t) X) ?_ u w
      intro v₁ v₂
      refine (hbwot X v₁ v₂).congr' ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
      have htd : |t| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using ht
      rw [extendAut_eq_b hδ hb0 hbadd t htd X]
    rw [continuous_iff_continuousAt]
    intro s
    let S : N.toStarSubalgebra := extendAut δ b s T
    have ht0 : Filter.Tendsto (fun h : ℝ => (extendAut δ b h S : Op G ℕ) ξ)
        (nhds 0) (nhds ((S : Op G ℕ) ξ)) :=
      wot_zero_to_sot_tendsto
        (fun h => (extendAut δ b h S : Op G ℕ))
        (fun h => (extendAut δ b h (star S * S) : Op G ℕ))
        (S : Op G ℕ) ξ
        (fun h => starAlgEquiv_star_mul_self N.toStarSubalgebra (extendAut δ b h) S)
        (ha_wot (star S * S) ξ ξ)
        (ha_wot S ξ ((S : Op G ℕ) ξ))
    have hsub : Filter.Tendsto (fun t : ℝ => t - s) (nhds s) (nhds 0) := by
      simpa [sub_self] using (continuous_sub_right s).tendsto s
    have hcomp := ht0.comp hsub
    refine hcomp.congr fun t => ?_
    have hat : extendAut δ b t T = extendAut δ b (t - s) S := by
      have htEq : t = (t - s) + s := by ring
      conv_lhs => rw [htEq]
      exact extendAut_add hδ hb0 hbadd (t - s) s T
    exact congrArg (fun x : N.toStarSubalgebra => (x : Op G ℕ) ξ) hat.symm

end OMA.P_mo_485683_R1_H2

theorem OMA.solution : OMA.R_mo_485683_R1.H2 := OMA.P_mo_485683_R1_H2.main
