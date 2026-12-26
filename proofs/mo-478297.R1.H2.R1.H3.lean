import OMAReductions.R_mo_478297_R1_H2_R1
import Mathlib

/-!
Proof of `mo-478297.R1.H2.R1.H3`: every nonfinite (properly infinite) separable concrete factor `M`
satisfies the uniform amplified commutator bound with constant `9`.

Proof structure:
1. Basic properties of `commSeminorm` and the elementary Rademacher-averaging proof of the
   amplified commutator bound (constant `5 ≤ 9`) whenever `M` contains two isometries `s, t ∈ M`
   with orthogonal ranges (`star s * s = 1`, `star t * t = 1`, `star s * t = 0`).
2. From `¬ IsFiniteVNA M`, obtain an isometry `v ∈ M` with `r := 1 - v * star v ≠ 0` and
   orthogonal replicas `a n := v ^ n * r ∈ M` (`star (a n) * a m = δ_{nm} r`).
3. Elementary spectral-cut link-isometry extraction via `cfc`: given any nonzero `x = e * b * r ∈ M`,
   cutting `y = star x * x` at `c = ‖y‖ / 2 > 0` with `h(s) = (√(max c s))⁻¹` produces a nonzero
   link operator `w = x * z * q ∈ M` with `star w * w = q ≤ r` and `e * w = w`.
4. Zorn's lemma produces a maximal orthogonal family `S` of nonzero links `u ∈ M` with
   `star u * u ≤ r`, whose ranges span a dense subspace of `K` (by `IsFactor M`).
5. Separability of `K` implies `Countable S`; an injection `S × Bool ↪ ℕ` packs two disjoint
   strong-limit shift isometries `s, t ∈ M` into the replicas `a n`, yielding `HasAmplifiedCommBound 9 M`.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_mo_478297_R1_H2_R1_H3

open OMA.R_mo_478297_R1_H2_R1
open scoped InnerProductSpace ComplexOrder BigOperators
open Complex ContinuousLinearMap

noncomputable section

private def diagOp {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (n : ℕ) (T : K →L[ℂ] K) :
    PiLp 2 (fun _ : Fin n => K) →L[ℂ] PiLp 2 (fun _ : Fin n => K) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => K)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => T.comp (PiLp.proj 2 (fun _ : Fin n => K) i))

private def matOp {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (n : ℕ) (X : Matrix (Fin n) (Fin n) (K →L[ℂ] K)) :
    PiLp 2 (fun _ : Fin n => K) →L[ℂ] PiLp 2 (fun _ : Fin n => K) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => K)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i =>
      ∑ j : Fin n, (X i j).comp (PiLp.proj 2 (fun _ : Fin n => K) j))

private def commSeminorm {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (M : Set (K →L[ℂ] K)) (T : K →L[ℂ] K) : ℝ :=
  sSup {r : ℝ | ∃ Y ∈ M, ‖Y‖ ≤ 1 ∧ r = ‖T * Y - Y * T‖}

private def IsVNA {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (M : StarSubalgebra ℂ (K →L[ℂ] K)) : Prop :=
  Set.centralizer (Set.centralizer (M : Set (K →L[ℂ] K))) = M

private def IsFactor {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (M : StarSubalgebra ℂ (K →L[ℂ] K)) : Prop :=
  ∀ Z ∈ M, Z ∈ Set.centralizer (M : Set (K →L[ℂ] K)) → ∃ c : ℂ, Z = c • (1 : K →L[ℂ] K)

private def HasAmplifiedCommBound {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (C : ℝ) (M : StarSubalgebra ℂ (K →L[ℂ] K)) : Prop :=
  ∀ (T : K →L[ℂ] K) (n : ℕ) (X : Matrix (Fin n) (Fin n) (K →L[ℂ] K)),
    (∀ i j, X i j ∈ M) →
    ‖diagOp n T * matOp n X - matOp n X * diagOp n T‖ ≤
      C * commSeminorm (M : Set (K →L[ℂ] K)) T * ‖matOp n X‖

section TwoIsometries

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private lemma commSeminorm_nonneg (M : Set (K →L[ℂ] K)) (T : K →L[ℂ] K) :
    0 ≤ commSeminorm M T := by
  apply Real.sSup_nonneg
  rintro r ⟨_, _, _, rfl⟩
  exact norm_nonneg _

private lemma commSeminorm_bddAbove (M : Set (K →L[ℂ] K)) (T : K →L[ℂ] K) :
    BddAbove {r : ℝ | ∃ Y ∈ M, ‖Y‖ ≤ 1 ∧ r = ‖T * Y - Y * T‖} := by
  refine ⟨2 * ‖T‖, ?_⟩
  rintro r ⟨Y, -, hY, rfl⟩
  calc ‖T * Y - Y * T‖ ≤ ‖T * Y‖ + ‖Y * T‖ := norm_sub_le _ _
    _ ≤ ‖T‖ * ‖Y‖ + ‖Y‖ * ‖T‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2 * ‖T‖ * ‖Y‖ := by ring
    _ ≤ 2 * ‖T‖ * 1 := mul_le_mul_of_nonneg_left hY (mul_nonneg (by norm_num) (norm_nonneg T))
    _ = 2 * ‖T‖ := mul_one _

private lemma norm_comm_le_commSeminorm {M : StarSubalgebra ℂ (K →L[ℂ] K)} {T Y : K →L[ℂ] K}
    (hY : Y ∈ M) (hYn : ‖Y‖ ≤ 1) :
    ‖T * Y - Y * T‖ ≤ commSeminorm (M : Set (K →L[ℂ] K)) T :=
  le_csSup (commSeminorm_bddAbove _ _) ⟨Y, hY, hYn, rfl⟩

private lemma norm_comm_le_commSeminorm_mul {M : StarSubalgebra ℂ (K →L[ℂ] K)} {T Y : K →L[ℂ] K}
    (hY : Y ∈ M) :
    ‖T * Y - Y * T‖ ≤ commSeminorm (M : Set (K →L[ℂ] K)) T * ‖Y‖ := by
  by_cases h0 : Y = 0
  · simp [h0]
  have hpos : 0 < ‖Y‖ := norm_pos_iff.mpr h0
  set Y1 : K →L[ℂ] K := ((‖Y‖⁻¹ : ℝ) : ℂ) • Y
  have hY1M : Y1 ∈ M := M.smul_mem hY _
  have hY1n : ‖Y1‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ hpos.ne']
  have hb := norm_comm_le_commSeminorm (T := T) hY1M hY1n
  have hrew : T * Y1 - Y1 * T = ((‖Y‖⁻¹ : ℝ) : ℂ) • (T * Y - Y * T) := by
    simp only [Y1, mul_smul_comm, smul_mul_assoc, smul_sub]
  rw [hrew, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)] at hb
  rwa [inv_mul_le_iff₀ hpos, mul_comm] at hb

private lemma commSeminorm_star_le (M : StarSubalgebra ℂ (K →L[ℂ] K)) (T : K →L[ℂ] K) :
    commSeminorm (M : Set (K →L[ℂ] K)) (star T) ≤ commSeminorm (M : Set (K →L[ℂ] K)) T := by
  apply Real.sSup_le _ (commSeminorm_nonneg _ _)
  rintro r ⟨Y, hY, hYn, rfl⟩
  have hb := norm_comm_le_commSeminorm (M := M) (T := T) (star_mem hY) (by simpa using hYn)
  calc ‖star T * Y - Y * star T‖
      = ‖star (star T * Y - Y * star T)‖ := (norm_star _).symm
    _ = ‖star Y * T - T * star Y‖ := by rw [star_sub, star_mul, star_mul, star_star]
    _ = ‖T * star Y - star Y * T‖ := norm_sub_rev _ _
    _ ≤ commSeminorm (M : Set (K →L[ℂ] K)) T := hb

private lemma commSeminorm_star (M : StarSubalgebra ℂ (K →L[ℂ] K)) (T : K →L[ℂ] K) :
    commSeminorm (M : Set (K →L[ℂ] K)) (star T) = commSeminorm (M : Set (K →L[ℂ] K)) T :=
  le_antisymm (commSeminorm_star_le M T) (by simpa using commSeminorm_star_le M (star T))

private def opCol (h : ℕ) (a : Fin h → (K →L[ℂ] K)) :
    K →L[ℂ] PiLp 2 (fun _ : Fin h => K) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin h => K)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi a)

private def opRow (h : ℕ) (a : Fin h → (K →L[ℂ] K)) :
    PiLp 2 (fun _ : Fin h => K) →L[ℂ] K :=
  ∑ i : Fin h, (a i).comp (PiLp.proj 2 (fun _ : Fin h => K) i)

private lemma opCol_apply (h : ℕ) (a : Fin h → (K →L[ℂ] K)) (x : K) (i : Fin h) :
    opCol h a x i = a i x := rfl

private lemma opRow_apply (h : ℕ) (a : Fin h → (K →L[ℂ] K))
    (w : PiLp 2 (fun _ : Fin h => K)) :
    opRow h a w = ∑ i : Fin h, a i (w i) := by
  simp [opRow]

private lemma opRow_adjoint (h : ℕ) (a : Fin h → (K →L[ℂ] K)) :
    ContinuousLinearMap.adjoint (opRow h a) = opCol h (fun i => ContinuousLinearMap.adjoint (a i)) := by
  apply ContinuousLinearMap.ext; intro x
  apply ext_inner_right ℂ; intro w
  rw [adjoint_inner_left, opRow_apply, PiLp.inner_apply, inner_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [opCol_apply, adjoint_inner_left]

private lemma matOp_apply' (h : ℕ) (X : Matrix (Fin h) (Fin h) (K →L[ℂ] K))
    (w : PiLp 2 (fun _ : Fin h => K)) (i : Fin h) :
    matOp h X w i = ∑ j : Fin h, X i j (w j) := by
  simp [matOp]

private lemma diagOp_adjoint' (h : ℕ) (T : K →L[ℂ] K) :
    ContinuousLinearMap.adjoint (diagOp h T) = diagOp h (ContinuousLinearMap.adjoint T) := by
  apply ContinuousLinearMap.ext; intro w₁
  apply ext_inner_right ℂ; intro w₂
  rw [adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply]
  apply Finset.sum_congr rfl; intro i _
  exact (adjoint_inner_left T (w₂ i) (w₁ i)).symm

private lemma two_isometries_words {s t : K →L[ℂ] K}
    (hs : star s * s = 1) (ht : star t * t = 1) (hst : star s * t = 0) :
    ∀ n m : ℕ, star (s ^ n * t) * (s ^ m * t) = if n = m then 1 else 0 := by
  intro n
  induction n with
  | zero =>
    intro m
    cases m with
    | zero => simpa using ht
    | succ m =>
      simp only [pow_zero, one_mul, Nat.zero_ne_add_one, ↓reduceIte, pow_succ']
      have hts : star t * s = 0 := by simpa [star_mul, star_star] using congrArg star hst
      calc star t * (s * s ^ m * t) = (star t * s) * (s ^ m * t) := by noncomm_ring
        _ = 0 := by rw [hts, zero_mul]
  | succ n ih =>
    intro m
    cases m with
    | zero =>
      simp only [pow_zero, one_mul, Nat.add_one_ne_zero, ↓reduceIte, pow_succ', star_mul]
      calc star t * (star (s ^ n) * star s) * t = star t * star (s ^ n) * (star s * t) := by
            noncomm_ring
        _ = 0 := by rw [hst, mul_zero]
    | succ m =>
      simp only [pow_succ', star_mul, Nat.add_right_cancel_iff]
      have hstep : star t * (star (s ^ n) * star s) * (s * s ^ m * t) =
          star (s ^ n * t) * (star s * s) * (s ^ m * t) := by
        rw [star_mul]; noncomm_ring
      rw [hstep, hs, mul_one]
      exact ih m

private lemma rademacher_sq_sum (h : ℕ) (w : Fin h → K) :
    ∑ ε : Fin h → Bool, ‖∑ i : Fin h, (if ε i then (1 : ℂ) else -1) • w i‖ ^ 2 =
      ((2 : ℝ) ^ h) * ∑ i : Fin h, ‖w i‖ ^ 2 := by
  classical
  have hexp : ∀ ε : Fin h → Bool,
      ‖∑ i : Fin h, (if ε i then (1 : ℂ) else -1) • w i‖ ^ 2 =
        ∑ i : Fin h, ∑ j : Fin h,
          ((if ε i then (1 : ℝ) else -1) * (if ε j then (1 : ℝ) else -1)) * (⟪w i, w j⟫_ℂ).re := by
    intro ε
    have h1 : (‖∑ i : Fin h, (if ε i then (1 : ℂ) else -1) • w i‖ ^ 2 : ℝ) =
        (⟪∑ i : Fin h, (if ε i then (1 : ℂ) else -1) • w i,
          ∑ j : Fin h, (if ε j then (1 : ℂ) else -1) • w j⟫_ℂ).re := by
      rw [inner_self_eq_norm_sq_to_K]
      change _ = (((‖_‖ : ℝ) : ℂ) ^ 2).re
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rw [h1, sum_inner, Complex.re_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [inner_sum, Complex.re_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [inner_smul_left, inner_smul_right]
    cases ε i <;> cases ε j <;> simp [mul_comm]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  trans ∑ i : Fin h, ∑ j : Fin h,
      (∑ ε : Fin h → Bool,
        ((if ε i then (1 : ℝ) else -1) * (if ε j then (1 : ℝ) else -1))) * (⟪w i, w j⟫_ℂ).re
  · apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.sum_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_eq_single i]
  · have hdiag : ∑ ε : Fin h → Bool,
        ((if ε i then (1 : ℝ) else -1) * (if ε i then (1 : ℝ) else -1)) = (2 : ℝ) ^ h := by
      have hterm : ∀ ε : Fin h → Bool,
          ((if ε i then (1 : ℝ) else -1) * (if ε i then (1 : ℝ) else -1)) = 1 := by
        intro ε; cases ε i <;> norm_num
      simp [hterm]
    rw [hdiag]
    have hre : (⟪w i, w i⟫_ℂ).re = ‖w i‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      change (((‖w i‖ : ℝ) : ℂ) ^ 2).re = _
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hre]
  · intro j _ hji
    have hoff : ∑ ε : Fin h → Bool,
        ((if ε i then (1 : ℝ) else -1) * (if ε j then (1 : ℝ) else -1)) = 0 := by
      let flip : (Fin h → Bool) ≃ (Fin h → Bool) :=
        { toFun := fun ε => Function.update ε i (!(ε i))
          invFun := fun ε => Function.update ε i (!(ε i))
          left_inv := fun ε => by
            ext k; by_cases hk : k = i
            · subst hk; simp
            · simp [Function.update_of_ne hk]
          right_inv := fun ε => by
            ext k; by_cases hk : k = i
            · subst hk; simp
            · simp [Function.update_of_ne hk] }
      have hneg : ∑ ε : Fin h → Bool,
            ((if ε i then (1 : ℝ) else -1) * (if ε j then (1 : ℝ) else -1)) =
          -(∑ ε : Fin h → Bool,
            ((if ε i then (1 : ℝ) else -1) * (if ε j then (1 : ℝ) else -1))) := by
        calc ∑ ε : Fin h → Bool,
              ((if ε i then (1 : ℝ) else -1) * (if ε j then (1 : ℝ) else -1))
            = ∑ ε : Fin h → Bool,
              ((if flip ε i then (1 : ℝ) else -1) * (if flip ε j then (1 : ℝ) else -1)) :=
              (Fintype.sum_equiv flip _ _ fun _ => rfl).symm
          _ = ∑ ε : Fin h → Bool,
              -((if ε i then (1 : ℝ) else -1) * (if ε j then (1 : ℝ) else -1)) := by
              apply Finset.sum_congr rfl; intro ε _
              change ((if Function.update ε i (!(ε i)) i then (1 : ℝ) else -1) *
                (if Function.update ε i (!(ε i)) j then (1 : ℝ) else -1)) = _
              rw [Function.update_self, Function.update_of_ne hji]
              cases ε i <;> cases ε j <;> norm_num
          _ = -(∑ ε : Fin h → Bool,
              ((if ε i then (1 : ℝ) else -1) * (if ε j then (1 : ℝ) else -1))) := by
              rw [Finset.sum_neg_distrib]
      linarith
    rw [hoff, zero_mul]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma orth_proj_sum_sq_le (h : ℕ) (p : Fin h → (K →L[ℂ] K))
    (hp_sa : ∀ i, star (p i) = p i) (hp_idem : ∀ i, p i * p i = p i)
    (hp_orth : ∀ i j, i ≠ j → p i * p j = 0) (x : K) :
    ∑ i : Fin h, ‖p i x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  let Q : K →L[ℂ] K := ∑ i : Fin h, p i
  have hQ_inner : ⟪Q x, x⟫_ℂ = ∑ i : Fin h, ((‖p i x‖ ^ 2 : ℝ) : ℂ) := by
    dsimp only [Q]
    rw [ContinuousLinearMap.sum_apply, sum_inner]
    apply Finset.sum_congr rfl; intro i _
    have h1 : ⟪p i x, x⟫_ℂ = ⟪p i x, p i x⟫_ℂ := by
      calc ⟪p i x, x⟫_ℂ = ⟪(p i * p i) x, x⟫_ℂ := by rw [hp_idem i]
        _ = ⟪p i (p i x), x⟫_ℂ := rfl
        _ = ⟪p i x, ContinuousLinearMap.adjoint (p i) x⟫_ℂ := (adjoint_inner_right _ _ _).symm
        _ = ⟪p i x, p i x⟫_ℂ := by rw [← star_eq_adjoint, hp_sa i]
    rw [h1, inner_self_eq_norm_sq_to_K]; simp [Complex.ofReal_pow]
  have hQ_norm_sq : ‖Q x‖ ^ 2 = ∑ i : Fin h, ‖p i x‖ ^ 2 := by
    have h1 : (‖Q x‖ ^ 2 : ℝ) = (⟪Q x, Q x⟫_ℂ).re := by
      rw [inner_self_eq_norm_sq_to_K]
      change _ = (((‖Q x‖ : ℝ) : ℂ) ^ 2).re
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    have hQQ : Q * Q = Q := by
      dsimp only [Q]; rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum, Finset.sum_eq_single i]
      · exact hp_idem i
      · intro j _ hji; exact hp_orth i j hji.symm
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hQsa : star Q = Q := by
      dsimp only [Q]; rw [star_sum]
      exact Finset.sum_congr rfl fun i _ => hp_sa i
    have h2 : ⟪Q x, Q x⟫_ℂ = ⟪Q x, x⟫_ℂ := by
      calc ⟪Q x, Q x⟫_ℂ = ⟪ContinuousLinearMap.adjoint Q (Q x), x⟫_ℂ := (adjoint_inner_left _ _ _).symm
        _ = ⟪(Q * Q) x, x⟫_ℂ := by rw [← star_eq_adjoint, hQsa]; rfl
        _ = ⟪Q x, x⟫_ℂ := by rw [hQQ]
    rw [h1, h2, hQ_inner, Complex.re_sum]
    apply Finset.sum_congr rfl; intro i _; exact Complex.ofReal_re _
  have hQ_le : ‖Q x‖ ≤ ‖x‖ := by
    have hle : ‖Q x‖ ^ 2 ≤ ‖Q x‖ * ‖x‖ := by
      have h1 : (‖Q x‖ ^ 2 : ℝ) = (⟪Q x, x⟫_ℂ).re := by
        rw [hQ_norm_sq, hQ_inner, Complex.re_sum]
        apply Finset.sum_congr rfl; intro i _; exact (Complex.ofReal_re _).symm
      rw [h1]
      exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    by_cases h0 : ‖Q x‖ = 0
    · rw [h0]; exact norm_nonneg x
    · have hpos : 0 < ‖Q x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith
  rw [← hQ_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) hQ_le 2

private lemma isometry_column_error_bound (M : StarSubalgebra ℂ (K →L[ℂ] K))
    (h : ℕ) (v : Fin h → (K →L[ℂ] K)) (hvM : ∀ i, v i ∈ M)
    (hv : ∀ i j, star (v i) * v j = if i = j then 1 else 0) (T : K →L[ℂ] K) :
    ‖opCol h (fun i => T * star (v i) - star (v i) * T)‖ ≤
      2 * commSeminorm (M : Set (K →L[ℂ] K)) T := by
  let p : Fin h → (K →L[ℂ] K) := fun i => v i * star (v i)
  have hpM : ∀ i, p i ∈ M := fun i => M.mul_mem (hvM i) (M.star_mem' (hvM i))
  have hp_sa : ∀ i, star (p i) = p i := fun i => by simp [p, star_mul]
  have hp_idem : ∀ i, p i * p i = p i := fun i => by
    dsimp only [p]
    have hv1 : star (v i) * v i = 1 := by simpa using hv i i
    calc (v i * star (v i)) * (v i * star (v i)) = v i * (star (v i) * v i) * star (v i) := by
          noncomm_ring
      _ = v i * star (v i) := by rw [hv1, mul_one]
  have hp_orth : ∀ i j, i ≠ j → p i * p j = 0 := fun i j hij => by
    dsimp only [p]
    have hv0 : star (v i) * v j = 0 := by simpa [hij] using hv i j
    calc (v i * star (v i)) * (v j * star (v j)) = v i * (star (v i) * v j) * star (v j) := by
          noncomm_ring
      _ = 0 := by rw [hv0, mul_zero, zero_mul]
  have hv_norm : ∀ i, ‖star (v i)‖ ≤ 1 := by
    intro i
    have h1 : ‖star (v i) * v i‖ = ‖v i‖ * ‖v i‖ := CStarRing.norm_star_mul_self
    have hv1 : star (v i) * v i = 1 := by simpa using hv i i
    rw [hv1] at h1
    have hle1 : ‖(1 : K →L[ℂ] K)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    rw [norm_star]
    nlinarith [norm_nonneg (v i)]
  have hvp : ∀ i, star (v i) * p i = star (v i) := by
    intro i
    have hv1 : star (v i) * v i = 1 := by simpa using hv i i
    calc star (v i) * (v i * star (v i)) = (star (v i) * v i) * star (v i) := by noncomm_ring
      _ = star (v i) := by rw [hv1, one_mul]
  let C1 : K →L[ℂ] PiLp 2 (fun _ : Fin h => K) :=
    opCol h (fun i => (T * star (v i) - star (v i) * T) * p i)
  let C2 : K →L[ℂ] PiLp 2 (fun _ : Fin h => K) :=
    opCol h (fun i => star (v i) * (T * p i - p i * T))
  have hsplit : opCol h (fun i => T * star (v i) - star (v i) * T) = C1 + C2 := by
    ext x i
    simp only [opCol_apply, C1, C2, ContinuousLinearMap.add_apply, PiLp.add_apply]
    have hid : (T * star (v i) - star (v i) * T) =
        (T * star (v i) - star (v i) * T) * p i + star (v i) * (T * p i - p i * T) := by
      symm
      calc (T * star (v i) - star (v i) * T) * p i + star (v i) * (T * p i - p i * T)
          = T * (star (v i) * p i) - star (v i) * T * p i +
              star (v i) * T * p i - (star (v i) * p i) * T := by noncomm_ring
        _ = T * star (v i) - star (v i) * T := by rw [hvp i]; abel
    exact congrArg (fun A : K →L[ℂ] K => A x) hid
  have hC1 : ‖C1‖ ≤ commSeminorm (M : Set (K →L[ℂ] K)) T := by
    apply ContinuousLinearMap.opNorm_le_bound _ (commSeminorm_nonneg _ _)
    intro x
    have hsq : ‖C1 x‖ ^ 2 ≤ (commSeminorm (M : Set (K →L[ℂ] K)) T * ‖x‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow]
      calc ∑ i : Fin h, ‖C1 x i‖ ^ 2
          = ∑ i : Fin h, ‖(T * star (v i) - star (v i) * T) (p i x)‖ ^ 2 := by rfl
        _ ≤ ∑ i : Fin h, (commSeminorm (M : Set (K →L[ℂ] K)) T * ‖p i x‖) ^ 2 := by
            apply Finset.sum_le_sum; intro i _
            have hcomm := norm_comm_le_commSeminorm (M := M) (T := T) (M.star_mem' (hvM i)) (hv_norm i)
            have hle : ‖(T * star (v i) - star (v i) * T) (p i x)‖ ≤
                commSeminorm (M : Set (K →L[ℂ] K)) T * ‖p i x‖ :=
              (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right hcomm (norm_nonneg _))
            exact pow_le_pow_left₀ (norm_nonneg _) hle 2
        _ = commSeminorm (M : Set (K →L[ℂ] K)) T ^ 2 * ∑ i : Fin h, ‖p i x‖ ^ 2 := by
            simp_rw [mul_pow, ← Finset.mul_sum]
        _ ≤ commSeminorm (M : Set (K →L[ℂ] K)) T ^ 2 * ‖x‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (orth_proj_sum_sq_le h p hp_sa hp_idem hp_orth x) (sq_nonneg _)
    nlinarith [norm_nonneg (C1 x), mul_nonneg (commSeminorm_nonneg (M : Set (K →L[ℂ] K)) T) (norm_nonneg x)]
  have hC2 : ‖C2‖ ≤ commSeminorm (M : Set (K →L[ℂ] K)) T := by
    apply ContinuousLinearMap.opNorm_le_bound _ (commSeminorm_nonneg _ _)
    intro x
    have hrad := rademacher_sq_sum h (fun i => (T * p i - p i * T) x)
    have hW_bound : ∀ ε : Fin h → Bool,
        ‖∑ i : Fin h, (if ε i then (1 : ℂ) else -1) • (T * p i - p i * T) x‖ ^ 2 ≤
          (commSeminorm (M : Set (K →L[ℂ] K)) T * ‖x‖) ^ 2 := by
      intro ε
      let W : K →L[ℂ] K := ∑ i : Fin h, (if ε i then (1 : ℂ) else -1) • p i
      have hWM : W ∈ M := M.sum_mem fun i _ => M.smul_mem (hpM i) _
      have hWn : ‖W‖ ≤ 1 := by
        apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        intro y; rw [one_mul]
        have hsq : ‖W y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
          have hW_inner : (‖W y‖ ^ 2 : ℝ) = ∑ i : Fin h, ‖p i y‖ ^ 2 := by
            have h1 : (‖W y‖ ^ 2 : ℝ) = (⟪W y, W y⟫_ℂ).re := by
              rw [inner_self_eq_norm_sq_to_K]
              change _ = (((‖W y‖ : ℝ) : ℂ) ^ 2).re
              rw [← Complex.ofReal_pow, Complex.ofReal_re]
            have hWsa : star W = W := by
              dsimp only [W]; rw [star_sum]
              apply Finset.sum_congr rfl; intro i _
              rw [star_smul, hp_sa i]; cases ε i <;> simp
            have hWW : W * W = ∑ i : Fin h, p i := by
              dsimp only [W]; rw [Finset.sum_mul]
              apply Finset.sum_congr rfl; intro i _
              rw [Finset.mul_sum, Finset.sum_eq_single i]
              · rw [smul_mul_assoc, mul_smul_comm, smul_smul, hp_idem i]
                cases ε i <;> simp
              · intro j _ hji
                rw [smul_mul_assoc, mul_smul_comm, hp_orth i j hji.symm, smul_zero, smul_zero]
              · intro hi; exact absurd (Finset.mem_univ i) hi
            have h2 : ⟪W y, W y⟫_ℂ = ⟪(∑ i : Fin h, p i) y, y⟫_ℂ := by
              calc ⟪W y, W y⟫_ℂ = ⟪ContinuousLinearMap.adjoint W (W y), y⟫_ℂ :=
                    (adjoint_inner_left _ _ _).symm
                _ = ⟪(W * W) y, y⟫_ℂ := by rw [← star_eq_adjoint, hWsa]; rfl
                _ = ⟪(∑ i : Fin h, p i) y, y⟫_ℂ := by rw [hWW]
            rw [h1, h2, ContinuousLinearMap.sum_apply, sum_inner, Complex.re_sum]
            apply Finset.sum_congr rfl; intro i _
            have h3 : ⟪p i y, y⟫_ℂ = ⟪p i y, p i y⟫_ℂ := by
              calc ⟪p i y, y⟫_ℂ = ⟪(p i * p i) y, y⟫_ℂ := by rw [hp_idem i]
                _ = ⟪p i (p i y), y⟫_ℂ := rfl
                _ = ⟪p i y, ContinuousLinearMap.adjoint (p i) y⟫_ℂ := (adjoint_inner_right _ _ _).symm
                _ = ⟪p i y, p i y⟫_ℂ := by rw [← star_eq_adjoint, hp_sa i]
            rw [h3, inner_self_eq_norm_sq_to_K]
            change (((‖p i y‖ : ℝ) : ℂ) ^ 2).re = _
            rw [← Complex.ofReal_pow, Complex.ofReal_re]
          rw [hW_inner]
          exact orth_proj_sum_sq_le h p hp_sa hp_idem hp_orth y
        nlinarith [norm_nonneg (W y), norm_nonneg y]
      have heq : ∑ i : Fin h, (if ε i then (1 : ℂ) else -1) • (T * p i - p i * T) x =
          (T * W - W * T) x := by
        have hTW : T * W - W * T = ∑ i : Fin h, (if ε i then (1 : ℂ) else -1) • (T * p i - p i * T) := by
          simp only [W, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
            mul_smul_comm, smul_mul_assoc, ← smul_sub]
        rw [hTW, ContinuousLinearMap.sum_apply]
        apply Finset.sum_congr rfl; intro i _; rfl
      rw [heq]
      have hcomm := norm_comm_le_commSeminorm (M := M) (T := T) hWM hWn
      have hle : ‖(T * W - W * T) x‖ ≤ commSeminorm (M : Set (K →L[ℂ] K)) T * ‖x‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hcomm (norm_nonneg x))
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hsum_le : ((2 : ℝ) ^ h) * ∑ i : Fin h, ‖(T * p i - p i * T) x‖ ^ 2 ≤
        ((2 : ℝ) ^ h) * (commSeminorm (M : Set (K →L[ℂ] K)) T * ‖x‖) ^ 2 := by
      rw [← hrad]
      calc ∑ ε : Fin h → Bool, ‖∑ i : Fin h, (if ε i then (1 : ℂ) else -1) • (T * p i - p i * T) x‖ ^ 2
          ≤ ∑ _ε : Fin h → Bool, (commSeminorm (M : Set (K →L[ℂ] K)) T * ‖x‖) ^ 2 :=
            Finset.sum_le_sum fun ε _ => hW_bound ε
        _ = ((2 : ℝ) ^ h) * (commSeminorm (M : Set (K →L[ℂ] K)) T * ‖x‖) ^ 2 := by simp
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ h := by positivity
    have hsum_p : ∑ i : Fin h, ‖(T * p i - p i * T) x‖ ^ 2 ≤
        (commSeminorm (M : Set (K →L[ℂ] K)) T * ‖x‖) ^ 2 :=
      le_of_mul_le_mul_left hsum_le h2pos
    have hsq : ‖C2 x‖ ^ 2 ≤ (commSeminorm (M : Set (K →L[ℂ] K)) T * ‖x‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      calc ∑ i : Fin h, ‖C2 x i‖ ^ 2
          = ∑ i : Fin h, ‖star (v i) ((T * p i - p i * T) x)‖ ^ 2 := by rfl
        _ ≤ ∑ i : Fin h, ‖(T * p i - p i * T) x‖ ^ 2 := by
            apply Finset.sum_le_sum; intro i _
            have hle : ‖star (v i) ((T * p i - p i * T) x)‖ ≤ ‖(T * p i - p i * T) x‖ :=
              (ContinuousLinearMap.le_opNorm _ _).trans
                (by simpa using mul_le_mul_of_nonneg_right (hv_norm i) (norm_nonneg _))
            exact pow_le_pow_left₀ (norm_nonneg _) hle 2
        _ ≤ (commSeminorm (M : Set (K →L[ℂ] K)) T * ‖x‖) ^ 2 := hsum_p
    nlinarith [norm_nonneg (C2 x), mul_nonneg (commSeminorm_nonneg (M : Set (K →L[ℂ] K)) T) (norm_nonneg x)]
  rw [hsplit]
  calc ‖C1 + C2‖ ≤ ‖C1‖ + ‖C2‖ := norm_add_le C1 C2
    _ ≤ commSeminorm (M : Set (K →L[ℂ] K)) T + commSeminorm (M : Set (K →L[ℂ] K)) T :=
      add_le_add hC1 hC2
    _ = 2 * commSeminorm (M : Set (K →L[ℂ] K)) T := by ring

private lemma uniform_commutator_of_two_isometries (M : StarSubalgebra ℂ (K →L[ℂ] K))
    (s t : K →L[ℂ] K) (hsM : s ∈ M) (htM : t ∈ M)
    (hs : star s * s = 1) (ht : star t * t = 1) (hst : star s * t = 0) :
    HasAmplifiedCommBound 9 M := by
  intro T h X hX
  let v : Fin h → (K →L[ℂ] K) := fun i => s ^ i.val * t
  have hvM : ∀ i, v i ∈ M := fun i => M.mul_mem (M.pow_mem hsM i.val) htM
  have hv : ∀ i j, star (v i) * v j = if i = j then 1 else 0 := by
    intro i j
    simpa only [Fin.val_inj] using two_isometries_words hs ht hst i.val j.val
  let V : PiLp 2 (fun _ : Fin h => K) →L[ℂ] K := opRow h v
  let U : K →L[ℂ] PiLp 2 (fun _ : Fin h => K) := opCol h (fun i => star (v i))
  have hU_adj : U = ContinuousLinearMap.adjoint V := by rw [opRow_adjoint]; rfl
  have hUV : U.comp V = ContinuousLinearMap.id ℂ (PiLp 2 (fun _ : Fin h => K)) := by
    ext w i
    simp only [comp_apply, U, V, opRow_apply, map_sum, id_apply, WithLp.ofLp_sum, Finset.sum_apply]
    change ∑ j : Fin h, (star (v i) * v j) (w j) = w i
    rw [Finset.sum_eq_single i]
    · have hv1 : star (v i) * v i = 1 := by simpa using hv i i
      rw [hv1]; rfl
    · intro j _ hji
      have hv0 : star (v i) * v j = 0 := by simpa [hji.symm] using hv i j
      rw [hv0]; simp
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hV_norm : ‖V‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro w; rw [one_mul]
    have hsq : ‖V w‖ ^ 2 = ‖w‖ ^ 2 := by
      have h1 : (‖V w‖ ^ 2 : ℝ) = (⟪V w, V w⟫_ℂ).re := by
        rw [inner_self_eq_norm_sq_to_K]
        change _ = (((‖V w‖ : ℝ) : ℂ) ^ 2).re
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
      have h2 : ⟪V w, V w⟫_ℂ = ⟪w, w⟫_ℂ := by
        calc ⟪V w, V w⟫_ℂ = ⟪ContinuousLinearMap.adjoint V (V w), w⟫_ℂ :=
              (adjoint_inner_left _ _ _).symm
          _ = ⟪(U.comp V) w, w⟫_ℂ := by rw [← hU_adj]; rfl
          _ = ⟪w, w⟫_ℂ := by rw [hUV]; rfl
      rw [h1, h2, inner_self_eq_norm_sq_to_K]
      change (((‖w‖ : ℝ) : ℂ) ^ 2).re = _
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    nlinarith [norm_nonneg (V w), norm_nonneg w]
  have hU_norm : ‖U‖ ≤ 1 := by
    rw [hU_adj, ContinuousLinearMap.adjoint.norm_map]; exact hV_norm
  have hCol_err : ‖(diagOp h T).comp U - U.comp T‖ ≤ 2 * commSeminorm (M : Set (K →L[ℂ] K)) T := by
    have heq : (diagOp h T).comp U - U.comp T = opCol h (fun i => T * star (v i) - star (v i) * T) := by
      ext x i; rfl
    rw [heq]; exact isometry_column_error_bound M h v hvM hv T
  have hRow_err : ‖T.comp V - V.comp (diagOp h T)‖ ≤ 2 * commSeminorm (M : Set (K →L[ℂ] K)) T := by
    have hadj : ContinuousLinearMap.adjoint (T.comp V - V.comp (diagOp h T)) =
        -((diagOp h (star T)).comp U - U.comp (star T)) := by
      rw [map_sub, adjoint_comp, adjoint_comp, diagOp_adjoint', ← hU_adj]
      change U.comp (star T) - (diagOp h (star T)).comp U = _; abel
    rw [← ContinuousLinearMap.adjoint.norm_map, hadj, norm_neg]
    have heq : (diagOp h (star T)).comp U - U.comp (star T) =
        opCol h (fun i => star T * star (v i) - star (v i) * star T) := by
      ext x i; rfl
    rw [heq]
    simpa only [commSeminorm_star] using isometry_column_error_bound M h v hvM hv (star T)
  let A : K →L[ℂ] K := (V.comp (matOp h X)).comp U
  have hAM : A ∈ M := by
    have hA_eq : A = ∑ i : Fin h, ∑ j : Fin h, v i * X i j * star (v j) := by
      ext x
      simp only [A, comp_apply, V, U, opRow_apply, matOp_apply', opCol_apply, map_sum,
        ContinuousLinearMap.sum_apply]
      rfl
    rw [hA_eq]
    exact M.sum_mem fun i _ => M.sum_mem fun j _ =>
      M.mul_mem (M.mul_mem (hvM i) (hX i j)) (M.star_mem' (hvM j))
  have hAnorm : ‖A‖ ≤ ‖matOp h X‖ := by
    calc ‖A‖ ≤ ‖V.comp (matOp h X)‖ * ‖U‖ := opNorm_comp_le _ _
      _ ≤ (‖V‖ * ‖matOp h X‖) * ‖U‖ :=
        mul_le_mul_of_nonneg_right (opNorm_comp_le _ _) (opNorm_nonneg _)
      _ ≤ (1 * ‖matOp h X‖) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hV_norm (opNorm_nonneg _)) hU_norm (opNorm_nonneg _)
          (mul_nonneg zero_le_one (opNorm_nonneg _))
      _ = ‖matOp h X‖ := by ring
  have hid : diagOp h T * matOp h X - matOp h X * diagOp h T =
      (U.comp (T * A - A * T)).comp V -
        (U.comp (T.comp V - V.comp (diagOp h T))).comp (matOp h X) -
        (matOp h X).comp (((diagOp h T).comp U - U.comp T).comp V) := by
    have hc : ∀ Z : PiLp 2 (fun _ : Fin h => K) →L[ℂ] PiLp 2 (fun _ : Fin h => K),
        U.comp (V.comp Z) = Z := fun Z => by rw [← comp_assoc, hUV, id_comp]
    dsimp only [A]
    simp only [mul_def, comp_sub, sub_comp, comp_assoc, hUV, comp_id, hc]; abel
  have ht1 : ‖(U.comp (T * A - A * T)).comp V‖ ≤
      commSeminorm (M : Set (K →L[ℂ] K)) T * ‖matOp h X‖ := by
    calc ‖(U.comp (T * A - A * T)).comp V‖
        ≤ ‖U.comp (T * A - A * T)‖ * ‖V‖ := opNorm_comp_le _ _
      _ ≤ (‖U‖ * ‖T * A - A * T‖) * ‖V‖ :=
        mul_le_mul_of_nonneg_right (opNorm_comp_le _ _) (opNorm_nonneg _)
      _ ≤ (1 * (commSeminorm (M : Set (K →L[ℂ] K)) T * ‖A‖)) * 1 := by
        apply mul_le_mul _ hV_norm (opNorm_nonneg _)
          (mul_nonneg zero_le_one (mul_nonneg (commSeminorm_nonneg _ _) (opNorm_nonneg _)))
        exact mul_le_mul hU_norm (norm_comm_le_commSeminorm_mul hAM) (opNorm_nonneg _) zero_le_one
      _ = commSeminorm (M : Set (K →L[ℂ] K)) T * ‖A‖ := by ring
      _ ≤ commSeminorm (M : Set (K →L[ℂ] K)) T * ‖matOp h X‖ :=
        mul_le_mul_of_nonneg_left hAnorm (commSeminorm_nonneg _ _)
  have ht2 : ‖(U.comp (T.comp V - V.comp (diagOp h T))).comp (matOp h X)‖ ≤
      2 * commSeminorm (M : Set (K →L[ℂ] K)) T * ‖matOp h X‖ := by
    calc ‖(U.comp (T.comp V - V.comp (diagOp h T))).comp (matOp h X)‖
        ≤ ‖U.comp (T.comp V - V.comp (diagOp h T))‖ * ‖matOp h X‖ := opNorm_comp_le _ _
      _ ≤ (‖U‖ * ‖T.comp V - V.comp (diagOp h T)‖) * ‖matOp h X‖ :=
        mul_le_mul_of_nonneg_right (opNorm_comp_le _ _) (opNorm_nonneg _)
      _ ≤ (1 * (2 * commSeminorm (M : Set (K →L[ℂ] K)) T)) * ‖matOp h X‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hU_norm hRow_err (opNorm_nonneg _) zero_le_one) (opNorm_nonneg _)
      _ = 2 * commSeminorm (M : Set (K →L[ℂ] K)) T * ‖matOp h X‖ := by ring
  have ht3 : ‖(matOp h X).comp (((diagOp h T).comp U - U.comp T).comp V)‖ ≤
      2 * commSeminorm (M : Set (K →L[ℂ] K)) T * ‖matOp h X‖ := by
    calc ‖(matOp h X).comp (((diagOp h T).comp U - U.comp T).comp V)‖
        ≤ ‖matOp h X‖ * ‖((diagOp h T).comp U - U.comp T).comp V‖ := opNorm_comp_le _ _
      _ ≤ ‖matOp h X‖ * (‖(diagOp h T).comp U - U.comp T‖ * ‖V‖) :=
        mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (opNorm_nonneg _)
      _ ≤ ‖matOp h X‖ * ((2 * commSeminorm (M : Set (K →L[ℂ] K)) T) * 1) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hCol_err hV_norm (opNorm_nonneg _)
            (mul_nonneg (by norm_num) (commSeminorm_nonneg _ _))) (opNorm_nonneg _)
      _ = 2 * commSeminorm (M : Set (K →L[ℂ] K)) T * ‖matOp h X‖ := by ring
  set T1 := (U.comp (T * A - A * T)).comp V
  set T2 := (U.comp (T.comp V - V.comp (diagOp h T))).comp (matOp h X)
  set T3 := (matOp h X).comp (((diagOp h T).comp U - U.comp T).comp V)
  have h5 : ‖diagOp h T * matOp h X - matOp h X * diagOp h T‖ ≤
      5 * commSeminorm (M : Set (K →L[ℂ] K)) T * ‖matOp h X‖ := by
    rw [hid]
    calc ‖T1 - T2 - T3‖
        ≤ ‖T1 - T2‖ + ‖T3‖ := norm_sub_le (T1 - T2) T3
      _ ≤ (‖T1‖ + ‖T2‖) + ‖T3‖ := add_le_add (norm_sub_le T1 T2) le_rfl
      _ ≤ (commSeminorm (M : Set (K →L[ℂ] K)) T * ‖matOp h X‖ +
            2 * commSeminorm (M : Set (K →L[ℂ] K)) T * ‖matOp h X‖) +
            2 * commSeminorm (M : Set (K →L[ℂ] K)) T * ‖matOp h X‖ :=
          add_le_add (add_le_add ht1 ht2) ht3
      _ = 5 * commSeminorm (M : Set (K →L[ℂ] K)) T * ‖matOp h X‖ := by ring
  have hnn : 0 ≤ commSeminorm (M : Set (K →L[ℂ] K)) T * ‖matOp h X‖ :=
    mul_nonneg (commSeminorm_nonneg _ _) (opNorm_nonneg _)
  linarith [h5, hnn]

end TwoIsometries

section NonfiniteFactor

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private lemma starProjection_of_sub (L : Submodule ℂ K) [L.HasOrthogonalProjection] :
    IsStarProjection L.starProjection := by
  refine ⟨Submodule.isIdempotentElem_starProjection L, ?_⟩
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  exact Submodule.inner_starProjection_left_eq_right L x y

private lemma isStarProjection_one_sub' {E : K →L[ℂ] K} (hE : IsStarProjection E) :
    IsStarProjection (1 - E) := by
  refine ⟨?_, IsSelfAdjoint.sub (IsSelfAdjoint.one _) hE.isSelfAdjoint⟩
  change (1 - E) * (1 - E) = 1 - E
  rw [sub_mul, one_mul, mul_sub, mul_one, hE.isIdempotentElem.eq, sub_self, sub_zero]

private lemma starProjection_commute_of_invariant (L : Submodule ℂ K) [L.HasOrthogonalProjection]
    (Z : K →L[ℂ] K) (hZ : ∀ x ∈ L, Z x ∈ L) (hZs : ∀ x ∈ L, (star Z) x ∈ L) :
    Commute L.starProjection Z := by
  have hL_orth : ∀ x ∈ Lᗮ, Z x ∈ Lᗮ := by
    intro x hx y hy
    have h1 : ⟪y, Z x⟫_ℂ = ⟪(star Z) y, x⟫_ℂ := by rw [star_eq_adjoint, adjoint_inner_left]
    rw [h1]; exact hx _ (hZs y hy)
  apply ContinuousLinearMap.ext; intro w
  set p := L.starProjection w
  set q := w - p
  have hp : p ∈ L := Submodule.starProjection_apply_mem L w
  have hq : q ∈ Lᗮ := Submodule.sub_starProjection_mem_orthogonal w
  have hw : w = p + q := (add_sub_cancel p w).symm
  have hZp : L.starProjection (Z p) = Z p := Submodule.starProjection_eq_self_iff.mpr (hZ p hp)
  have hZq : L.starProjection (Z q) = 0 := L.starProjection_apply_eq_zero_iff.mpr (hL_orth q hq)
  have hQp : L.starProjection p = p := Submodule.starProjection_eq_self_iff.mpr hp
  have hQq : L.starProjection q = 0 := L.starProjection_apply_eq_zero_iff.mpr hq
  change L.starProjection (Z w) = Z (L.starProjection w)
  rw [hw, map_add, map_add, map_add, hZp, hZq, add_zero, hQp, hQq, add_zero]

private lemma central_support_eq_one {M : StarSubalgebra ℂ (K →L[ℂ] K)}
    (hVNA : IsVNA M) (hFac : IsFactor M) {r : K →L[ℂ] K} (hrM : r ∈ M) (hrne : r ≠ 0) :
    (Submodule.span ℂ {y : K | ∃ a ∈ M, ∃ x : K, a (r x) = y}).topologicalClosure.starProjection = 1 := by
  let L : Submodule ℂ K := (Submodule.span ℂ {y : K | ∃ a ∈ M, ∃ x : K, a (r x) = y}).topologicalClosure
  haveI : CompleteSpace L := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  haveI : L.HasOrthogonalProjection := inferInstance
  have hinv_M : ∀ b ∈ M, ∀ z ∈ L, b z ∈ L := by
    intro b hb z hz
    have hpre : (Submodule.span ℂ {y : K | ∃ a ∈ M, ∃ x : K, a (r x) = y} : Set K) ⊆ b ⁻¹' (L : Set K) := by
      intro w hw
      refine Submodule.span_induction ?_ (by simp)
        (fun u v _ _ hu hv => by simp only [Set.mem_preimage, map_add]; exact L.add_mem hu hv)
        (fun c u _ hu => by simp only [Set.mem_preimage, map_smul]; exact L.smul_mem c hu) hw
      rintro _ ⟨a, ha, x, rfl⟩
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨b * a, M.mul_mem hb ha, x, rfl⟩)
    have hcl : IsClosed (b ⁻¹' (L : Set K)) :=
      (Submodule.isClosed_topologicalClosure _).preimage b.continuous
    have := closure_mono hpre hz
    rwa [hcl.closure_eq] at this
  have hinv_M' : ∀ Z ∈ Set.centralizer (M : Set (K →L[ℂ] K)), ∀ z ∈ L, Z z ∈ L := by
    intro Z hZ z hz
    have hpre : (Submodule.span ℂ {y : K | ∃ a ∈ M, ∃ x : K, a (r x) = y} : Set K) ⊆ Z ⁻¹' (L : Set K) := by
      intro w hw
      refine Submodule.span_induction ?_ (by simp)
        (fun u v _ _ hu hv => by simp only [Set.mem_preimage, map_add]; exact L.add_mem hu hv)
        (fun c u _ hu => by simp only [Set.mem_preimage, map_smul]; exact L.smul_mem c hu) hw
      rintro _ ⟨a, ha, x, rfl⟩
      have hZa : Z * a = a * Z := (hZ a ha).symm
      have hZr : Z * r = r * Z := (hZ r hrM).symm
      have h1 : Z (a (r x)) = a (r (Z x)) := by
        calc Z (a (r x)) = (Z * a) (r x) := rfl
          _ = (a * Z) (r x) := by rw [hZa]
          _ = a ((Z * r) x) := rfl
          _ = a ((r * Z) x) := by rw [hZr]
          _ = a (r (Z x)) := rfl
      rw [Set.mem_preimage, h1]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a, ha, Z x, rfl⟩)
    have hcl : IsClosed (Z ⁻¹' (L : Set K)) :=
      (Submodule.isClosed_topologicalClosure _).preimage Z.continuous
    have := closure_mono hpre hz
    rwa [hcl.closure_eq] at this
  have hPL_cent : L.starProjection ∈ Set.centralizer (M : Set (K →L[ℂ] K)) := by
    intro b hb
    exact (starProjection_commute_of_invariant L b (hinv_M b hb) (hinv_M (star b) (star_mem hb))).eq.symm
  have hPL_M : L.starProjection ∈ M := by
    change L.starProjection ∈ (M : Set (K →L[ℂ] K))
    rw [← hVNA]
    intro Z hZ
    have hZstar : star Z ∈ Set.centralizer (M : Set (K →L[ℂ] K)) := by
      intro X hX
      have h := congrArg star (hZ (star X) (star_mem hX))
      simpa [star_mul] using h.symm
    exact (starProjection_commute_of_invariant L Z (hinv_M' Z hZ) (hinv_M' (star Z) hZstar)).eq.symm
  obtain ⟨c, hc⟩ := hFac L.starProjection hPL_M hPL_cent
  have hproj : L.starProjection * L.starProjection = L.starProjection :=
    (starProjection_of_sub L).isIdempotentElem.eq
  have hne : L.starProjection ≠ 0 := by
    intro h0; apply hrne; apply ContinuousLinearMap.ext; intro x
    have hmem : r x ∈ L :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨1, M.one_mem, x, by simp⟩)
    have h1 := Submodule.starProjection_eq_self_iff.mpr hmem
    rw [h0] at h1; exact h1.symm
  have hc_ne : c ≠ 0 := by intro hc0; rw [hc0, zero_smul] at hc; exact hne hc
  have h1ne : (1 : K →L[ℂ] K) ≠ 0 := by intro h0; rw [h0, smul_zero] at hc; exact hne hc
  have hcsq : (c * c - c) • (1 : K →L[ℂ] K) = 0 := by
    rw [sub_smul, ← smul_smul]
    calc c • c • (1 : K →L[ℂ] K) - c • 1
        = (c • (1 : K →L[ℂ] K)) * (c • 1) - c • 1 := by
          rw [smul_mul_assoc, mul_smul_comm, one_mul]
      _ = L.starProjection * L.starProjection - L.starProjection := by rw [hc]
      _ = 0 := by rw [hproj, sub_self]
  have hc1 : c = 1 := by
    rcases smul_eq_zero.mp hcsq with h0 | h0
    · have : c * (c - 1) = 0 := by linear_combination h0
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hc_ne)
    · exact absurd h0 h1ne
  rw [hc, hc1, one_smul]

/-- Elementary spectral-cut link extraction: given nonzero `x = e * b * r ∈ M`,
produce a nonzero link operator `w ∈ M` with `w * star w * w = w`, `star w * w * r = star w * w`,
and `e * w = w`. -/
private lemma exists_link_below {M : StarSubalgebra ℂ (K →L[ℂ] K)}
    (hVNA : IsVNA M) {e r x : K →L[ℂ] K}
    (he : IsStarProjection e) (hr : IsStarProjection r)
    (hxM : x ∈ M) (hxne : x ≠ 0) (hex : e * x = x) (hxr : x * r = x) :
    ∃ w : K →L[ℂ] K, w ∈ M ∧ w ≠ 0 ∧ w * star w * w = w ∧
      (star w * w) * r = star w * w ∧ e * w = w := by
  let y : K →L[ℂ] K := star x * x
  have hyM : y ∈ M := M.mul_mem (M.star_mem' hxM) hxM
  have hy_nonneg : 0 ≤ y := star_mul_self_nonneg x
  have hy_sa : IsSelfAdjoint y := IsSelfAdjoint.star_mul_self x
  have hy_ne : y ≠ 0 := by
    intro h0
    have : ‖x‖ * ‖x‖ = 0 := by
      rw [← CStarRing.norm_star_mul_self]
      change ‖y‖ = 0
      rw [h0, norm_zero]
    exact hxne (norm_eq_zero.mp (mul_self_eq_zero.mp this))
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
  set c : ℝ := ‖y‖ / 2
  have hc_pos : 0 < c := by positivity
  let g : ℝ → ℝ := fun s => max 0 (s - c)
  let kfun : ℝ → ℝ := fun s => max 0 (s - c) / max c s
  let hfun : ℝ → ℝ := fun s => (Real.sqrt (max c s))⁻¹
  have hg_cont : Continuous g := continuous_const.max (continuous_id.sub continuous_const)
  have hmax_pos : ∀ s : ℝ, 0 < max c s := fun s => lt_of_lt_of_le hc_pos (le_max_left c s)
  have hk_cont : Continuous kfun :=
    hg_cont.div (continuous_const.max continuous_id) (fun s => (hmax_pos s).ne')
  have hh_cont : Continuous hfun :=
    (Real.continuous_sqrt.comp (continuous_const.max continuous_id)).inv₀
      (fun s => (Real.sqrt_pos.mpr (hmax_pos s)).ne')
  let A : K →L[ℂ] K := cfc g y
  let z : K →L[ℂ] K := cfc hfun y
  have hAM : A ∈ M := by
    change A ∈ (M : Set (K →L[ℂ] K)); rw [← hVNA]
    intro Z hZ; exact (Commute.cfc_real (a := y) (b := Z) (hZ y hyM) g).eq.symm
  have hzM : z ∈ M := by
    change z ∈ (M : Set (K →L[ℂ] K)); rw [← hVNA]
    intro Z hZ; exact (Commute.cfc_real (a := y) (b := Z) (hZ y hyM) hfun).eq.symm
  have hz_sa : star z = z := (IsSelfAdjoint.cfc (a := y) (f := hfun)).star_eq
  have hA_ne : A ≠ 0 := by
    intro hA0
    have hle_spec : ∀ s ∈ spectrum ℝ y, s ≤ c := by
      intro s hs
      have h0 : cfc g y = cfc (fun _ : ℝ => (0 : ℝ)) y := by
        rw [cfc_const (0 : ℝ) y, map_zero]; exact hA0
      have hle := (cfc_le_iff g (fun _ => (0 : ℝ)) y hg_cont.continuousOn continuousOn_const).mp
        h0.le s hs
      have : s - c ≤ 0 := le_trans (le_max_right 0 (s - c)) hle
      linarith
    have hnn_spec : ∀ s ∈ spectrum ℝ y, 0 ≤ s := (StarOrderedRing.nonneg_iff_spectrum_nonneg y).mp hy_nonneg
    have hnorm_le : ‖y‖ ≤ c := by
      have hid_eq : y = cfc (id : ℝ → ℝ) y := (cfc_id ℝ y).symm
      rw [hid_eq]
      exact norm_cfc_le hc_pos.le (fun s hs => by
        dsimp only [id]; rw [Real.norm_of_nonneg (hnn_spec s hs)]; exact hle_spec s hs)
    dsimp only [c] at hnorm_le
    linarith
  let L : Submodule ℂ K := LinearMap.ker A.toLinearMap
  have hL_closed : IsClosed (L : Set K) := isClosed_singleton.preimage A.continuous
  haveI : CompleteSpace L := hL_closed.completeSpace_coe
  haveI : L.HasOrthogonalProjection := inferInstance
  let q : K →L[ℂ] K := 1 - L.starProjection
  have hq_proj : IsStarProjection q := isStarProjection_one_sub' (starProjection_of_sub L)
  have hq_ne : q ≠ 0 := by
    intro hq0
    apply hA_ne; apply ContinuousLinearMap.ext; intro u
    have h1 : L.starProjection u = u := by
      have h2 : q u = 0 := by rw [hq0]; rfl
      change u - L.starProjection u = 0 at h2
      exact (sub_eq_zero.mp h2).symm
    have huL : u ∈ L := by rw [← h1]; exact Submodule.starProjection_apply_mem L u
    exact huL
  have hL_comm : ∀ Z : K →L[ℂ] K, Commute A Z → Commute A (star Z) → Commute q Z := by
    intro Z hZ hZs
    have hinv : ∀ u ∈ L, Z u ∈ L := by
      intro u hu
      change A (Z u) = 0
      have h1 : (A * Z) u = (Z * A) u := congrArg (fun f : K →L[ℂ] K => f u) hZ.eq
      change A (Z u) = Z (A u) at h1
      rw [h1, show A u = 0 from hu, map_zero]
    have hinvs : ∀ u ∈ L, (star Z) u ∈ L := by
      intro u hu
      change A ((star Z) u) = 0
      have h1 : (A * star Z) u = (star Z * A) u := congrArg (fun f : K →L[ℂ] K => f u) hZs.eq
      change A ((star Z) u) = (star Z) (A u) at h1
      rw [h1, show A u = 0 from hu, map_zero]
    have hc := starProjection_commute_of_invariant L Z hinv hinvs
    change (1 - L.starProjection) * Z = Z * (1 - L.starProjection)
    rw [sub_mul, one_mul, mul_sub, mul_one, hc.eq]
  have hqM : q ∈ M := by
    change q ∈ (M : Set (K →L[ℂ] K)); rw [← hVNA]
    intro Z hZ
    have hZstar : star Z ∈ Set.centralizer (M : Set (K →L[ℂ] K)) := by
      intro X hX
      have h := congrArg star (hZ (star X) (star_mem hX))
      simpa [star_mul] using h.symm
    exact (hL_comm Z (Commute.cfc_real (a := y) (b := Z) (hZ y hyM) g)
      (Commute.cfc_real (a := y) (b := star Z) (hZstar y hyM) g)).eq.symm
  have hA_fac : A = cfc kfun y * y := by
    have h1 : cfc kfun y * y = cfc (fun s => kfun s * s) y := by
      conv_lhs => arg 2; rw [← cfc_id ℝ y]
      exact (cfc_mul (f := kfun) (g := id) (a := y) hk_cont.continuousOn continuousOn_id).symm
    rw [h1]
    apply cfc_congr
    intro s _
    dsimp only [g, kfun]
    rcases le_total s c with hsc | hcs
    · rw [max_eq_left (by linarith : s - c ≤ 0), zero_div, zero_mul]
    · rw [max_eq_right (by linarith : 0 ≤ s - c), max_eq_right hcs]
      have hspos : 0 < s := lt_of_lt_of_le hc_pos hcs
      field_simp [hspos.ne']
  have hqr : q * r = q := by
    have hy_one_sub : y * (1 - r) = 0 := by
      dsimp only [y]
      calc star x * x * (1 - r) = star x * (x - x * r) := by noncomm_ring
        _ = 0 := by rw [hxr, sub_self, mul_zero]
    have hA_one_sub : A * (1 - r) = 0 := by
      rw [hA_fac, mul_assoc, hy_one_sub, mul_zero]
    have hq_one_sub : q * (1 - r) = 0 := by
      apply ContinuousLinearMap.ext; intro u
      have huL : (1 - r) u ∈ L := by
        change A ((1 - r) u) = 0
        exact congrArg (fun f : K →L[ℂ] K => f u) hA_one_sub
      have h1 : L.starProjection ((1 - r) u) = (1 - r) u :=
        Submodule.starProjection_eq_self_iff.mpr huL
      change (1 - r) u - L.starProjection ((1 - r) u) = 0
      rw [h1, sub_self]
    rw [mul_sub, mul_one] at hq_one_sub
    exact (sub_eq_zero.mp hq_one_sub).symm
  have hAzzy : A * (z * z * y - 1) = 0 := by
    have hzzy_cfc : z * z * y - 1 = cfc (fun s => hfun s * hfun s * s - 1) y := by
      have h1 : z * z = cfc (fun s => hfun s * hfun s) y :=
        (cfc_mul (f := hfun) (g := hfun) (a := y) hh_cont.continuousOn hh_cont.continuousOn).symm
      have h2 : z * z * y = cfc (fun s => (hfun s * hfun s) * s) y := by
        rw [h1]
        conv_lhs => arg 2; rw [← cfc_id ℝ y]
        exact (cfc_mul (f := fun s => hfun s * hfun s) (g := id) (a := y)
          (hh_cont.mul hh_cont).continuousOn continuousOn_id).symm
      rw [h2]
      have h1c : (1 : K →L[ℂ] K) = cfc (fun _ : ℝ => (1 : ℝ)) y := by
        rw [cfc_const (1 : ℝ) y, map_one]
      rw [h1c]
      exact (cfc_sub (f := fun s => hfun s * hfun s * s) (g := fun _ => (1 : ℝ)) (a := y)
        ((hh_cont.mul hh_cont).mul continuous_id).continuousOn continuousOn_const).symm
    rw [hzzy_cfc]
    have hmul : A * cfc (fun s => hfun s * hfun s * s - 1) y =
        cfc (fun s => g s * (hfun s * hfun s * s - 1)) y :=
      (cfc_mul (f := g) (g := fun s => hfun s * hfun s * s - 1) (a := y)
        hg_cont.continuousOn (((hh_cont.mul hh_cont).mul continuous_id).sub continuous_const).continuousOn).symm
    rw [hmul]
    have hz : ∀ s ∈ spectrum ℝ y, g s * (hfun s * hfun s * s - 1) = 0 := by
      intro s _
      dsimp only [g, hfun]
      rcases le_total s c with hsc | hcs
      · rw [max_eq_left (by linarith : s - c ≤ 0), zero_mul]
      · rw [max_eq_right hcs]
        have hspos : 0 < s := lt_of_lt_of_le hc_pos hcs
        have hsq : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hspos.le
        have hsne : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hspos).ne'
        have h1 : (Real.sqrt s)⁻¹ * (Real.sqrt s)⁻¹ * s - 1 = 0 := by
          field_simp [hsne]; linarith
        rw [h1, mul_zero]
    rw [cfc_congr hz, cfc_const (0 : ℝ) y, map_zero]
  have hqzzy : q * (z * z * y) = q := by
    have hq_sub : q * (z * z * y - 1) = 0 := by
      apply ContinuousLinearMap.ext; intro u
      have huL : (z * z * y - 1) u ∈ L := by
        change A ((z * z * y - 1) u) = 0
        exact congrArg (fun f : K →L[ℂ] K => f u) hAzzy
      have h1 : L.starProjection ((z * z * y - 1) u) = (z * z * y - 1) u :=
        Submodule.starProjection_eq_self_iff.mpr huL
      change (z * z * y - 1) u - L.starProjection ((z * z * y - 1) u) = 0
      rw [h1, sub_self]
    rw [mul_sub, mul_one] at hq_sub
    exact sub_eq_zero.mp hq_sub
  have hcomm_zy : Commute z y := Commute.cfc_real (a := y) (b := y) (Commute.refl y) hfun
  let w : K →L[ℂ] K := x * z * q
  have hwM : w ∈ M := M.mul_mem (M.mul_mem hxM hzM) hqM
  have hw_init : star w * w = q := by
    dsimp only [w]
    rw [star_mul, star_mul, hq_proj.isSelfAdjoint.star_eq, hz_sa]
    calc q * z * star x * (x * z * q) = q * z * (star x * x) * z * q := by noncomm_ring
      _ = q * (z * (y * z)) * q := by dsimp only [y]; noncomm_ring
      _ = q * (z * (z * y)) * q := by rw [← hcomm_zy.eq]
      _ = (q * (z * z * y)) * q := by noncomm_ring
      _ = q * q := by rw [hqzzy]
      _ = q := hq_proj.isIdempotentElem.eq
  have hw_ne : w ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hw_init; exact hq_ne hw_init.symm
  have hw_triple : w * star w * w = w := by
    calc w * star w * w = w * (star w * w) := by noncomm_ring
      _ = (x * z * q) * q := by rw [hw_init]
      _ = x * z * (q * q) := by noncomm_ring
      _ = w := by rw [hq_proj.isIdempotentElem.eq]
  have hew : e * w = w := by
    dsimp only [w]
    calc e * (x * z * q) = (e * x) * z * q := by noncomm_ring
      _ = x * z * q := by rw [hex]
  exact ⟨w, hwM, hw_ne, hw_triple, by rw [hw_init, hqr], hew⟩

private structure LinkDecomp (M : StarSubalgebra ℂ (K →L[ℂ] K)) (r : K →L[ℂ] K) where
  S : Set (K →L[ℂ] K)
  mem : ∀ u ∈ S, u ∈ M
  nonzero : ∀ u ∈ S, u ≠ 0
  triple : ∀ u ∈ S, u * star u * u = u
  init_le : ∀ u ∈ S, (star u * u) * r = star u * u
  cross : ∀ u ∈ S, ∀ w ∈ S, u ≠ w → star u * w = 0
  dense_span : (Submodule.span ℂ {y : K | ∃ u ∈ S, ∃ x : K, u x = y}).topologicalClosure = ⊤

private lemma exists_link_decomp {M : StarSubalgebra ℂ (K →L[ℂ] K)}
    (hVNA : IsVNA M) (hFac : IsFactor M) {r : K →L[ℂ] K}
    (hrM : r ∈ M) (hr : IsStarProjection r) (hrne : r ≠ 0) :
    Nonempty (LinkDecomp M r) := by
  classical
  let IsGood (S : Set (K →L[ℂ] K)) : Prop :=
    (∀ u ∈ S, u ∈ M) ∧ (∀ u ∈ S, u ≠ 0) ∧ (∀ u ∈ S, u * star u * u = u) ∧
    (∀ u ∈ S, (star u * u) * r = star u * u) ∧
    (∀ u ∈ S, ∀ w ∈ S, u ≠ w → star u * w = 0)
  have hchain : ∀ c ⊆ {S | IsGood S}, IsChain (· ⊆ ·) c →
      ∃ ub ∈ {S | IsGood S}, ∀ S ∈ c, S ⊆ ub := by
    intro c hc hch
    refine ⟨⋃₀ c, ⟨?_, ?_, ?_, ?_, ?_⟩, fun S hS => Set.subset_sUnion_of_mem hS⟩
    · rintro u ⟨S, hS, hu⟩; exact (hc hS).1 u hu
    · rintro u ⟨S, hS, hu⟩; exact (hc hS).2.1 u hu
    · rintro u ⟨S, hS, hu⟩; exact (hc hS).2.2.1 u hu
    · rintro u ⟨S, hS, hu⟩; exact (hc hS).2.2.2.1 u hu
    · rintro u ⟨S₁, hS₁, hu⟩ w ⟨S₂, hS₂, hw⟩ hne
      rcases hch.total hS₁ hS₂ with h12 | h21
      · exact (hc hS₂).2.2.2.2 u (h12 hu) w hw hne
      · exact (hc hS₁).2.2.2.2 u hu w (h21 hw) hne
  obtain ⟨S, hS_max⟩ := zorn_subset {S | IsGood S} hchain
  have hS : IsGood S := hS_max.prop
  let L : Submodule ℂ K := (Submodule.span ℂ {y : K | ∃ u ∈ S, ∃ x : K, u x = y}).topologicalClosure
  haveI : CompleteSpace L := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  haveI : L.HasOrthogonalProjection := inferInstance
  have hL_top : L = ⊤ := by
    let e : K →L[ℂ] K := 1 - L.starProjection
    have he_proj : IsStarProjection e := isStarProjection_one_sub' (starProjection_of_sub L)
    have hPL_M : L.starProjection ∈ M := by
      change L.starProjection ∈ (M : Set (K →L[ℂ] K)); rw [← hVNA]
      intro Z hZ
      have hinv : ∀ W ∈ Set.centralizer (M : Set (K →L[ℂ] K)), ∀ z ∈ L, W z ∈ L := by
        intro W hW z hz
        have hpre : (Submodule.span ℂ {y : K | ∃ u ∈ S, ∃ x : K, u x = y} : Set K) ⊆ W ⁻¹' (L : Set K) := by
          intro w hw
          refine Submodule.span_induction ?_ (by simp)
            (fun a b _ _ ha hb => by simp only [Set.mem_preimage, map_add]; exact L.add_mem ha hb)
            (fun c a _ ha => by simp only [Set.mem_preimage, map_smul]; exact L.smul_mem c ha) hw
          rintro _ ⟨u, hu, x, rfl⟩
          have hWu : W * u = u * W := (hW u (hS.1 u hu)).symm
          have h1 : W (u x) = u (W x) := congrArg (fun f : K →L[ℂ] K => f x) hWu
          rw [Set.mem_preimage, h1]
          exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨u, hu, W x, rfl⟩)
        have hcl : IsClosed (W ⁻¹' (L : Set K)) :=
          (Submodule.isClosed_topologicalClosure _).preimage W.continuous
        have := closure_mono hpre hz
        rwa [hcl.closure_eq] at this
      have hZstar : star Z ∈ Set.centralizer (M : Set (K →L[ℂ] K)) := by
        intro X hX
        have h := congrArg star (hZ (star X) (star_mem hX))
        simpa [star_mul] using h.symm
      exact (starProjection_commute_of_invariant L Z (hinv Z hZ) (hinv (star Z) hZstar)).eq.symm
    have heM : e ∈ M := M.sub_mem M.one_mem hPL_M
    have he0 : e = 0 := by
      by_contra he_ne
      have hex : ∃ b ∈ M, e * b * r ≠ 0 := by
        by_contra h; push Not at h
        have hcs := central_support_eq_one hVNA hFac hrM hrne
        apply he_ne; apply ContinuousLinearMap.ext; intro x
        let Ls : Submodule ℂ K :=
          (Submodule.span ℂ {y : K | ∃ a ∈ M, ∃ u : K, a (r u) = y}).topologicalClosure
        haveI : CompleteSpace Ls := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
        haveI : Ls.HasOrthogonalProjection := inferInstance
        have hxLs : x ∈ Ls := by
          have h1 : Ls.starProjection x = x := congrArg (fun f : K →L[ℂ] K => f x) hcs
          rw [← h1]; exact Submodule.starProjection_apply_mem Ls x
        have hpre : (Submodule.span ℂ {y : K | ∃ a ∈ M, ∃ u : K, a (r u) = y} : Set K) ⊆
            {y : K | e y = 0} := by
          intro w hw
          refine Submodule.span_induction ?_ (by simp)
            (fun a b _ _ ha hb => by simp only [Set.mem_setOf_eq, map_add]; rw [ha, hb, add_zero])
            (fun c a _ ha => by simp only [Set.mem_setOf_eq, map_smul]; rw [ha, smul_zero]) hw
          rintro _ ⟨a, ha, u, rfl⟩
          exact congrArg (fun f : K →L[ℂ] K => f u) (h a ha)
        have hcl : IsClosed {y : K | e y = 0} := isClosed_singleton.preimage e.continuous
        have := closure_mono hpre hxLs
        rwa [hcl.closure_eq] at this
      obtain ⟨b, hbM, hx_ne⟩ := hex
      set x : K →L[ℂ] K := e * b * r
      have hxM : x ∈ M := M.mul_mem (M.mul_mem heM hbM) hrM
      have hex' : e * x = x := by
        dsimp only [x]; rw [← mul_assoc, ← mul_assoc, he_proj.isIdempotentElem.eq]
      have hxr' : x * r = x := by
        dsimp only [x]; rw [mul_assoc, hr.isIdempotentElem.eq]
      obtain ⟨w, hwM, hw_ne, hw_triple, hw_init, hew⟩ :=
        exists_link_below hVNA he_proj hr hxM hx_ne hex' hxr'
      have hw_orth : ∀ u ∈ S, star u * w = 0 := by
        intro u hu
        have heu : e * u = 0 := by
          apply ContinuousLinearMap.ext; intro y
          have hmem : u y ∈ L :=
            Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨u, hu, y, rfl⟩)
          have h1 : L.starProjection (u y) = u y := Submodule.starProjection_eq_self_iff.mpr hmem
          change u y - L.starProjection (u y) = 0
          rw [h1, sub_self]
        have huse : star u * e = 0 := by
          simpa only [star_mul, he_proj.isSelfAdjoint.star_eq, star_zero] using congrArg star heu
        calc star u * w = star u * (e * w) := by rw [hew]
          _ = (star u * e) * w := by noncomm_ring
          _ = 0 := by rw [huse, zero_mul]
      have hw_not_mem : w ∉ S := by
        intro hwS
        have h0 := hw_orth w hwS
        have : ‖w‖ * ‖w‖ = 0 := by rw [← CStarRing.norm_star_mul_self, h0, norm_zero]
        exact hw_ne (norm_eq_zero.mp (mul_self_eq_zero.mp this))
      have hS'_good : IsGood (insert w S) := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rintro u (rfl | hu); exact hwM; exact hS.1 u hu
        · rintro u (rfl | hu); exact hw_ne; exact hS.2.1 u hu
        · rintro u (rfl | hu); exact hw_triple; exact hS.2.2.1 u hu
        · rintro u (rfl | hu); exact hw_init; exact hS.2.2.2.1 u hu
        · rintro u (rfl | hu) z (rfl | hz) hne
          · exact absurd rfl hne
          · simpa only [star_mul, star_star, star_zero] using congrArg star (hw_orth z hz)
          · exact hw_orth u hu
          · exact hS.2.2.2.2 u hu z hz hne
      exact hw_not_mem (hS_max.2 hS'_good (Set.subset_insert w S) (Set.mem_insert w S))
    rw [Submodule.eq_top_iff']
    intro x
    have h1 : L.starProjection x = x := by
      have h2 : e x = 0 := by rw [he0]; rfl
      change x - L.starProjection x = 0 at h2
      exact (sub_eq_zero.mp h2).symm
    rw [← h1]
    exact Submodule.starProjection_apply_mem L x
  exact ⟨⟨S, hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2, hL_top⟩⟩

private lemma link_decomp_countable [TopologicalSpace.SeparableSpace K]
    {M : StarSubalgebra ℂ (K →L[ℂ] K)} {r : K →L[ℂ] K} (D : LinkDecomp M r) :
    Countable D.S := by
  classical
  have hex_vec : ∀ u : D.S, ∃ ξ : K, ‖ξ‖ = 1 ∧ (u.1 * star u.1) ξ = ξ := by
    intro u
    obtain ⟨x, hx⟩ : ∃ x : K, u.1 x ≠ 0 := by
      by_contra h; push Not at h; exact D.nonzero u.1 u.2 (ContinuousLinearMap.ext h)
    set y : K := u.1 x
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hx
    refine ⟨((‖y‖⁻¹ : ℝ) : ℂ) • y, ?_, ?_⟩
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le),
        inv_mul_cancel₀ hy_pos.ne']
    · rw [map_smul]
      congr 1
      change (u.1 * star u.1 * u.1) x = u.1 x
      rw [D.triple u.1 u.2]
  choose ξ hξ_norm hξ_fix using hex_vec
  have hdist : ∀ u w : D.S, u ≠ w → 1 ≤ dist (ξ u) (ξ w) := by
    intro u w huw
    have horth : ⟪ξ u, ξ w⟫_ℂ = 0 := by
      have hne : w.1 ≠ u.1 := fun h => huw (Subtype.ext h).symm
      calc ⟪ξ u, ξ w⟫_ℂ = ⟪(u.1 * star u.1) (ξ u), (w.1 * star w.1) (ξ w)⟫_ℂ := by
            rw [hξ_fix u, hξ_fix w]
        _ = ⟪(star (w.1 * star w.1) * (u.1 * star u.1)) (ξ u), ξ w⟫_ℂ := by
            rw [← adjoint_inner_left, ← star_eq_adjoint]; rfl
        _ = 0 := by
            rw [star_mul, star_star]
            have h0 : w.1 * star w.1 * (u.1 * star u.1) = 0 := by
              calc w.1 * star w.1 * (u.1 * star u.1)
                  = w.1 * (star w.1 * u.1) * star u.1 := by noncomm_ring
                _ = 0 := by rw [D.cross w.1 w.2 u.1 u.2 hne, mul_zero, zero_mul]
            rw [h0]; simp
    have hsq : ‖ξ u - ξ w‖ ^ 2 = 2 := by
      have h1 : (‖ξ u - ξ w‖ ^ 2 : ℝ) = (⟪ξ u - ξ w, ξ u - ξ w⟫_ℂ).re := by
        rw [inner_self_eq_norm_sq_to_K]
        change _ = (((‖ξ u - ξ w‖ : ℝ) : ℂ) ^ 2).re
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
      have horth2 : ⟪ξ w, ξ u⟫_ℂ = 0 := by rw [← inner_conj_symm, horth, map_zero]
      rw [h1, inner_sub_left, inner_sub_right, inner_sub_right, horth, horth2, sub_zero, zero_sub,
        sub_neg_eq_add, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
        hξ_norm u, hξ_norm w]
      norm_num
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (ξ u - ξ w)]
  obtain ⟨d, hd_count, hd_dense⟩ := TopologicalSpace.exists_countable_dense K
  have hpick : ∀ u : D.S, ∃ y ∈ d, dist (ξ u) y < 1 / 2 := by
    intro u
    have hne : (Metric.ball (ξ u) (1 / 2) ∩ d).Nonempty :=
      hd_dense.inter_open_nonempty _ Metric.isOpen_ball (Metric.nonempty_ball.mpr (by norm_num))
    rcases hne with ⟨y, hyb, hyd⟩
    exact ⟨y, hyd, by rwa [dist_comm]⟩
  choose g hg_mem hg_dist using hpick
  have hinj : Function.Injective (fun u : D.S => (⟨g u, hg_mem u⟩ : d)) := by
    intro u w heq
    by_contra hne
    have hg_eq : g u = g w := congrArg Subtype.val heq
    have h1 := hdist u w hne
    have h2 : dist (ξ u) (ξ w) ≤ dist (ξ u) (g u) + dist (g u) (ξ w) := dist_triangle _ _ _
    have hgu := hg_dist u
    rw [hg_eq] at hgu
    rw [hg_eq, dist_comm (g w) (ξ w)] at h2
    linarith [hgu, hg_dist w]
  haveI : Countable d := hd_count.to_subtype
  exact Function.Injective.countable hinj

private lemma exists_replica_packing {M : StarSubalgebra ℂ (K →L[ℂ] K)}
    (hVNA : IsVNA M) {r : K →L[ℂ] K} (hr : IsStarProjection r)
    (D : LinkDecomp M r) (a : ℕ → (K →L[ℂ] K))
    (haM : ∀ n, a n ∈ M) (ha_init : ∀ n, star (a n) * a n = r)
    (ha_cross : ∀ n m, n ≠ m → star (a n) * a m = 0)
    (f : D.S → ℕ) (hf : Function.Injective f) :
    ∃ W : K →L[ℂ] K, W ∈ M ∧
      (∀ i : D.S, ∀ x : K, W (i.1 x) = a (f i) ((star i.1 * i.1) x)) ∧
      star W * W = 1 := by
  classical
  let s_op : Finset D.S → (K →L[ℂ] K) := fun F => ∑ i ∈ F, a (f i) * star i.1
  have hpi_idem : ∀ i : D.S, (i.1 * star i.1) * (i.1 * star i.1) = i.1 * star i.1 := by
    intro i
    calc (i.1 * star i.1) * (i.1 * star i.1) = (i.1 * star i.1 * i.1) * star i.1 := by noncomm_ring
      _ = i.1 * star i.1 := by rw [D.triple i.1 i.2]
  have hri : ∀ i : D.S, i.1 * r = i.1 := by
    intro i
    have h1 : i.1 * (star i.1 * i.1) = i.1 := by rw [← mul_assoc, D.triple i.1 i.2]
    calc i.1 * r = (i.1 * (star i.1 * i.1)) * r := by rw [h1]
      _ = i.1 * ((star i.1 * i.1) * r) := by noncomm_ring
      _ = i.1 * (star i.1 * i.1) := by rw [D.init_le i.1 i.2]
      _ = i.1 := h1
  have hs_orth : ∀ (F : Finset D.S) (x : K),
      ‖s_op F x‖ ^ 2 = ∑ i ∈ F, ‖i.1 (star i.1 x)‖ ^ 2 := by
    intro F x
    have h1 : (‖s_op F x‖ ^ 2 : ℝ) = (⟪s_op F x, s_op F x⟫_ℂ).re := by
      rw [inner_self_eq_norm_sq_to_K]
      change _ = (((‖s_op F x‖ : ℝ) : ℂ) ^ 2).re
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    have h2 : star (s_op F) * s_op F = ∑ i ∈ F, i.1 * star i.1 := by
      dsimp only [s_op]; rw [star_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i hi
      rw [Finset.mul_sum, Finset.sum_eq_single_of_mem i hi]
      · rw [star_mul, star_star]
        calc i.1 * star (a (f i)) * (a (f i) * star i.1)
            = i.1 * (star (a (f i)) * a (f i)) * star i.1 := by noncomm_ring
          _ = (i.1 * r) * star i.1 := by rw [ha_init (f i)]
          _ = i.1 * star i.1 := by rw [hri i]
      · intro j _ hji
        rw [star_mul, star_star]
        have hne : f i ≠ f j := fun h => hji (hf h).symm
        calc i.1 * star (a (f i)) * (a (f j) * star j.1)
            = i.1 * (star (a (f i)) * a (f j)) * star j.1 := by noncomm_ring
          _ = 0 := by rw [ha_cross _ _ hne, mul_zero, zero_mul]
    have h3 : ⟪s_op F x, s_op F x⟫_ℂ = ∑ i ∈ F, ((‖i.1 (star i.1 x)‖ ^ 2 : ℝ) : ℂ) := by
      calc ⟪s_op F x, s_op F x⟫_ℂ
          = ⟪ContinuousLinearMap.adjoint (s_op F) (s_op F x), x⟫_ℂ := (adjoint_inner_left _ _ _).symm
        _ = ⟪(star (s_op F) * s_op F) x, x⟫_ℂ := by rw [← star_eq_adjoint]; rfl
        _ = ⟪∑ i ∈ F, (i.1 * star i.1) x, x⟫_ℂ := by rw [h2, ContinuousLinearMap.sum_apply]
        _ = ∑ i ∈ F, ⟪(i.1 * star i.1) x, x⟫_ℂ := sum_inner _ _ _
        _ = ∑ i ∈ F, ((‖i.1 (star i.1 x)‖ ^ 2 : ℝ) : ℂ) := by
            apply Finset.sum_congr rfl; intro i _
            have hpi_sa : star (i.1 * star i.1) = i.1 * star i.1 := by simp [star_mul]
            calc ⟪(i.1 * star i.1) x, x⟫_ℂ
                = ⟪((i.1 * star i.1) * (i.1 * star i.1)) x, x⟫_ℂ := by rw [hpi_idem i]
              _ = ⟪(i.1 * star i.1) ((i.1 * star i.1) x), x⟫_ℂ := rfl
              _ = ⟪(i.1 * star i.1) x, ContinuousLinearMap.adjoint (i.1 * star i.1) x⟫_ℂ :=
                  (adjoint_inner_right _ _ _).symm
              _ = ⟪(i.1 * star i.1) x, (i.1 * star i.1) x⟫_ℂ := by rw [← star_eq_adjoint, hpi_sa]
              _ = ((‖i.1 (star i.1 x)‖ ^ 2 : ℝ) : ℂ) := by
                  rw [inner_self_eq_norm_sq_to_K]; simp [Complex.ofReal_pow]
    rw [h1, h3, Complex.re_sum]
    apply Finset.sum_congr rfl; intro i _; exact Complex.ofReal_re _
  have hs_norm : ∀ F : Finset D.S, ‖s_op F‖ ≤ 1 := by
    intro F
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x; rw [one_mul]
    let eqF : Fin (Fintype.card F) ≃ F := (Fintype.equivFin F).symm
    let q : Fin (Fintype.card F) → (K →L[ℂ] K) := fun k => (eqF k).1.1 * star (eqF k).1.1
    have hq_sa : ∀ k, star (q k) = q k := fun k => by simp [q, star_mul]
    have hq_idem : ∀ k, q k * q k = q k := fun k => hpi_idem (eqF k).1
    have hq_orth : ∀ k l, k ≠ l → q k * q l = 0 := fun k l hkl => by
      dsimp only [q]
      have hne : (eqF k).1.1 ≠ (eqF l).1.1 :=
        fun h => hkl (eqF.injective (Subtype.ext (Subtype.ext h)))
      calc ((eqF k).1.1 * star (eqF k).1.1) * ((eqF l).1.1 * star (eqF l).1.1)
          = (eqF k).1.1 * (star (eqF k).1.1 * (eqF l).1.1) * star (eqF l).1.1 := by noncomm_ring
        _ = 0 := by rw [D.cross _ (eqF k).1.2 _ (eqF l).1.2 hne, mul_zero, zero_mul]
    have hsum_eq : ∑ i ∈ F, ‖i.1 (star i.1 x)‖ ^ 2 = ∑ k : Fin (Fintype.card F), ‖q k x‖ ^ 2 := by
      rw [← Finset.sum_attach F]
      exact (Fintype.sum_equiv eqF _ _ fun _ => rfl).symm
    have hle := orth_proj_sum_sq_le (Fintype.card F) q hq_sa hq_idem hq_orth x
    rw [← hsum_eq, ← hs_orth F x] at hle
    nlinarith [norm_nonneg (s_op F x), norm_nonneg x]
  have hs_eval : ∀ (F : Finset D.S) (i : D.S), i ∈ F → ∀ x : K,
      s_op F (i.1 x) = a (f i) ((star i.1 * i.1) x) := by
    intro F i hi x
    dsimp only [s_op]
    rw [ContinuousLinearMap.sum_apply, Finset.sum_eq_single_of_mem i hi]
    · calc (a (f i) * star i.1) (i.1 x) = (a (f i) * (star i.1 * i.1)) x := by rw [← mul_assoc]; rfl
        _ = a (f i) ((star i.1 * i.1) x) := rfl
    · intro j _ hji
      have hne : j.1 ≠ i.1 := fun h => hji (Subtype.ext h)
      calc (a (f j) * star j.1) (i.1 x) = (a (f j) * (star j.1 * i.1)) x := by rw [← mul_assoc]; rfl
        _ = 0 := by rw [D.cross _ j.2 _ i.2 hne, mul_zero]; simp
  have hs_cauchy : ∀ x : K, Cauchy (Filter.map (fun F : Finset D.S => s_op F x) Filter.atTop) := by
    intro x
    rw [Metric.cauchy_iff]
    refine ⟨Filter.map_neBot, ?_⟩
    intro ε hε
    have hx_cl : x ∈ closure (Submodule.span ℂ {y : K | ∃ u ∈ D.S, ∃ z : K, u z = y} : Set K) := by
      change x ∈ (Submodule.span ℂ {y : K | ∃ u ∈ D.S, ∃ z : K, u z = y}).topologicalClosure
      rw [D.dense_span]; trivial
    rw [Metric.mem_closure_iff] at hx_cl
    obtain ⟨y, hy_span, hy_dist⟩ := hx_cl (ε / 3) (by positivity)
    have hex_F : ∃ F0 : Finset D.S, ∀ F₁ F₂ : Finset D.S, F0 ⊆ F₁ → F0 ⊆ F₂ →
        s_op F₁ y = s_op F₂ y := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy_span
      · rintro _ ⟨u, huS, z, rfl⟩
        refine ⟨{⟨u, huS⟩}, fun F₁ F₂ h1 h2 => ?_⟩
        rw [hs_eval F₁ ⟨u, huS⟩ (h1 (Finset.mem_singleton_self _)) z,
            hs_eval F₂ ⟨u, huS⟩ (h2 (Finset.mem_singleton_self _)) z]
      · exact ⟨∅, fun _ _ _ _ => by simp⟩
      · rintro u v _ _ ⟨F1, hF1⟩ ⟨F2, hF2⟩
        refine ⟨F1 ∪ F2, fun G₁ G₂ hG1 hG2 => ?_⟩
        simp only [map_add]
        rw [hF1 G₁ G₂ (Finset.subset_union_left.trans hG1) (Finset.subset_union_left.trans hG2),
            hF2 G₁ G₂ (Finset.subset_union_right.trans hG1) (Finset.subset_union_right.trans hG2)]
      · rintro c u _ ⟨F1, hF1⟩
        refine ⟨F1, fun G₁ G₂ hG1 hG2 => ?_⟩
        simp only [map_smul, hF1 G₁ G₂ hG1 hG2]
    obtain ⟨F0, hF0⟩ := hex_F
    refine ⟨(fun F => s_op F x) '' {F : Finset D.S | F0 ⊆ F},
      Filter.image_mem_map (Filter.eventually_ge_atTop F0), ?_⟩
    rintro _ ⟨F₁, hF₁, rfl⟩ _ ⟨F₂, hF₂, rfl⟩
    rw [dist_eq_norm]
    have hdiff : s_op F₁ x - s_op F₂ x = s_op F₁ (x - y) - s_op F₂ (x - y) := by
      rw [map_sub, map_sub, hF0 F₁ F₂ hF₁ hF₂]; abel
    rw [hdiff]
    have hxy : ‖x - y‖ < ε / 3 := by rwa [dist_eq_norm] at hy_dist
    calc ‖s_op F₁ (x - y) - s_op F₂ (x - y)‖
        ≤ ‖s_op F₁ (x - y)‖ + ‖s_op F₂ (x - y)‖ := norm_sub_le _ _
      _ ≤ ‖s_op F₁‖ * ‖x - y‖ + ‖s_op F₂‖ * ‖x - y‖ :=
          add_le_add ((s_op F₁).le_opNorm _) ((s_op F₂).le_opNorm _)
      _ ≤ 1 * ‖x - y‖ + 1 * ‖x - y‖ :=
          add_le_add (mul_le_mul_of_nonneg_right (hs_norm F₁) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right (hs_norm F₂) (norm_nonneg _))
      _ = 2 * ‖x - y‖ := by ring
      _ < ε := by linarith
  have hlim_ex : ∀ x : K, ∃ y : K, Filter.Tendsto (fun F : Finset D.S => s_op F x) Filter.atTop (nhds y) :=
    fun x => CompleteSpace.complete (hs_cauchy x)
  choose Wf hWf using hlim_ex
  let W : K →L[ℂ] K := LinearMap.mkContinuous
    { toFun := Wf
      map_add' := fun x₁ x₂ =>
        tendsto_nhds_unique (by simpa [map_add] using hWf (x₁ + x₂)) ((hWf x₁).add (hWf x₂))
      map_smul' := fun c x =>
        tendsto_nhds_unique (by simpa [map_smul] using hWf (c • x)) ((hWf x).const_smul c) }
    1
    (fun x => by
      rw [one_mul]
      apply le_of_tendsto (hWf x).norm
      filter_upwards with F
      exact ((s_op F).le_opNorm x).trans (by simpa using mul_le_mul_of_nonneg_right (hs_norm F) (norm_nonneg x)))
  have hWM : W ∈ M := by
    change W ∈ (M : Set (K →L[ℂ] K)); rw [← hVNA]
    intro Z hZ; ext x
    have hZ_comm : ∀ F : Finset D.S, Z * s_op F = s_op F * Z := fun F =>
      (hZ (s_op F) (M.sum_mem fun i _ => M.mul_mem (haM (f i)) (M.star_mem' (D.mem _ i.2)))).symm
    have h1 : Filter.Tendsto (fun F : Finset D.S => Z (s_op F x)) Filter.atTop (nhds (Z (W x))) :=
      (Z.continuous.tendsto (W x)).comp (hWf x)
    have h2 : Filter.Tendsto (fun F : Finset D.S => s_op F (Z x)) Filter.atTop (nhds (W (Z x))) :=
      hWf (Z x)
    have heq : (fun F : Finset D.S => Z (s_op F x)) = (fun F : Finset D.S => s_op F (Z x)) := by
      funext F; exact congrArg (fun A : K →L[ℂ] K => A x) (hZ_comm F)
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  have hW_eval : ∀ i : D.S, ∀ x : K, W (i.1 x) = a (f i) ((star i.1 * i.1) x) := by
    intro i x
    apply tendsto_nhds_unique (hWf (i.1 x))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop ({i} : Finset D.S)] with F hF
    exact (hs_eval F i (hF (Finset.mem_singleton_self i)) x).symm
  have hW_isom : star W * W = 1 := by
    have hinner : ∀ x y : K, ⟪W x, W y⟫_ℂ = ⟪x, y⟫_ℂ := by
      have hgen : ∀ i j : D.S, ∀ u v : K, ⟪W (i.1 u), W (j.1 v)⟫_ℂ = ⟪i.1 u, j.1 v⟫_ℂ := by
        intro i j u v
        rw [hW_eval i u, hW_eval j v]
        have h1 : ⟪a (f i) ((star i.1 * i.1) u), a (f j) ((star j.1 * j.1) v)⟫_ℂ =
            ⟪(star (a (f j)) * a (f i)) ((star i.1 * i.1) u), (star j.1 * j.1) v⟫_ℂ := by
          rw [← adjoint_inner_left, ← star_eq_adjoint]; rfl
        have h2 : ⟪i.1 u, j.1 v⟫_ℂ = ⟪(star j.1 * i.1) u, v⟫_ℂ := by
          rw [← adjoint_inner_left, ← star_eq_adjoint]; rfl
        rw [h1, h2]
        by_cases hij : i = j
        · subst hij
          rw [ha_init (f i)]
          have hqi_idem : (star i.1 * i.1) * (star i.1 * i.1) = star i.1 * i.1 := by
            calc (star i.1 * i.1) * (star i.1 * i.1)
                = star i.1 * (i.1 * star i.1 * i.1) := by noncomm_ring
              _ = star i.1 * i.1 := by rw [D.triple i.1 i.2]
          have hqi_sa : star (star i.1 * i.1) = star i.1 * i.1 := by simp [star_mul]
          have hrr : r * (star i.1 * i.1) = star i.1 * i.1 := by
            simpa only [star_mul, hr.isSelfAdjoint.star_eq, hqi_sa] using congrArg star (D.init_le i.1 i.2)
          calc ⟪r ((star i.1 * i.1) u), (star i.1 * i.1) v⟫_ℂ
              = ⟪(r * (star i.1 * i.1)) u, (star i.1 * i.1) v⟫_ℂ := rfl
            _ = ⟪(star i.1 * i.1) u, (star i.1 * i.1) v⟫_ℂ := by rw [hrr]
            _ = ⟪((star i.1 * i.1) * (star i.1 * i.1)) u, v⟫_ℂ := by
                rw [← adjoint_inner_left, ← star_eq_adjoint, hqi_sa]; rfl
            _ = ⟪(star i.1 * i.1) u, v⟫_ℂ := by rw [hqi_idem]
        · have hne1 : j.1 ≠ i.1 := fun h => hij (Subtype.ext h).symm
          have hne2 : f j ≠ f i := fun h => hij (hf h).symm
          rw [ha_cross _ _ hne2, D.cross _ j.2 _ i.2 hne1]; simp
      have hspan_r : ∀ i : D.S, ∀ u y : K, ⟪W (i.1 u), W y⟫_ℂ = ⟪i.1 u, y⟫_ℂ := by
        intro i u y
        have hy : y ∈ (Submodule.span ℂ {z : K | ∃ w ∈ D.S, ∃ v : K, w v = z}).topologicalClosure := by
          rw [D.dense_span]; trivial
        have hpre : (Submodule.span ℂ {z : K | ∃ w ∈ D.S, ∃ v : K, w v = z} : Set K) ⊆
            {z : K | ⟪W (i.1 u), W z⟫_ℂ = ⟪i.1 u, z⟫_ℂ} := by
          intro z hz
          refine Submodule.span_induction ?_ (by simp)
            (fun x₁ x₂ _ _ h₁ h₂ => by
              simp only [Set.mem_setOf_eq, map_add, inner_add_right]; rw [h₁, h₂])
            (fun c x₁ _ h₁ => by
              simp only [Set.mem_setOf_eq, map_smul, inner_smul_right]; rw [h₁]) hz
          rintro _ ⟨w, hwS, v, rfl⟩
          exact hgen i ⟨w, hwS⟩ u v
        have hcl : IsClosed {z : K | ⟪W (i.1 u), W z⟫_ℂ = ⟪i.1 u, z⟫_ℂ} :=
          isClosed_eq (continuous_const.inner W.continuous) (continuous_const.inner continuous_id)
        have := closure_mono hpre hy
        rwa [hcl.closure_eq] at this
      intro x y
      have hx : x ∈ (Submodule.span ℂ {z : K | ∃ w ∈ D.S, ∃ v : K, w v = z}).topologicalClosure := by
        rw [D.dense_span]; trivial
      have hpre : (Submodule.span ℂ {z : K | ∃ w ∈ D.S, ∃ v : K, w v = z} : Set K) ⊆
          {z : K | ⟪W z, W y⟫_ℂ = ⟪z, y⟫_ℂ} := by
        intro z hz
        refine Submodule.span_induction ?_ (by simp)
          (fun x₁ x₂ _ _ h₁ h₂ => by
            simp only [Set.mem_setOf_eq, map_add, inner_add_left]; rw [h₁, h₂])
          (fun c x₁ _ h₁ => by
            simp only [Set.mem_setOf_eq, map_smul, inner_smul_left]; rw [h₁]) hz
        rintro _ ⟨w, hwS, u, rfl⟩
        exact hspan_r ⟨w, hwS⟩ u y
      have hcl : IsClosed {z : K | ⟪W z, W y⟫_ℂ = ⟪z, y⟫_ℂ} :=
        isClosed_eq (W.continuous.inner continuous_const) (continuous_id.inner continuous_const)
      have := closure_mono hpre hx
      rwa [hcl.closure_eq] at this
    apply ContinuousLinearMap.ext; intro x
    apply ext_inner_right ℂ; intro y
    calc ⟪(star W * W) x, y⟫_ℂ = ⟪ContinuousLinearMap.adjoint W (W x), y⟫_ℂ := by
          rw [← star_eq_adjoint]; rfl
      _ = ⟪W x, W y⟫_ℂ := adjoint_inner_left _ _ _
      _ = ⟪x, y⟫_ℂ := hinner x y
  exact ⟨W, hWM, hW_eval, hW_isom⟩

private lemma nonfinite_factor_bound [TopologicalSpace.SeparableSpace K]
    {M : StarSubalgebra ℂ (K →L[ℂ] K)} (hVNA : IsVNA M) (hFac : IsFactor M)
    (hnonfin : ¬ ∀ v ∈ M, star v * v = 1 → v * star v = 1) :
    HasAmplifiedCommBound 9 M := by
  classical
  push Not at hnonfin
  obtain ⟨v, hvM, hvi, hvn⟩ := hnonfin
  have hq_proj : IsStarProjection (v * star v) := by
    refine ⟨?_, IsSelfAdjoint.mul_star_self v⟩
    change (v * star v) * (v * star v) = v * star v
    calc (v * star v) * (v * star v) = v * (star v * v) * star v := by noncomm_ring
      _ = v * star v := by rw [hvi, mul_one]
  let r : K →L[ℂ] K := 1 - v * star v
  have hrM : r ∈ M := M.sub_mem M.one_mem (M.mul_mem hvM (M.star_mem' hvM))
  have hr : IsStarProjection r := isStarProjection_one_sub' hq_proj
  have hrne : r ≠ 0 := by
    intro h0; exact hvn (sub_eq_zero.mp h0).symm
  let a : ℕ → (K →L[ℂ] K) := fun n => v ^ n * r
  have haM : ∀ n, a n ∈ M := fun n => M.mul_mem (M.pow_mem hvM n) hrM
  have hvr0 : star v * r = 0 := by
    dsimp only [r]
    calc star v * (1 - v * star v) = star v - (star v * v) * star v := by noncomm_ring
      _ = 0 := by rw [hvi, one_mul, sub_self]
  have hrv0 : r * v = 0 := by
    simpa only [star_mul, hr.isSelfAdjoint.star_eq, star_star, star_zero] using congrArg star hvr0
  have ha_cross_all : ∀ n m : ℕ, star (a n) * a m = if n = m then r else 0 := by
    intro n
    induction n with
    | zero =>
      intro m
      cases m with
      | zero =>
        simp only [a, pow_zero, one_mul, ↓reduceIte, hr.isSelfAdjoint.star_eq, hr.isIdempotentElem.eq]
      | succ m =>
        simp only [a, pow_zero, one_mul, Nat.zero_ne_add_one, ↓reduceIte, pow_succ',
          hr.isSelfAdjoint.star_eq]
        calc r * (v * v ^ m * r) = (r * v) * (v ^ m * r) := by noncomm_ring
          _ = 0 := by rw [hrv0, zero_mul]
    | succ n ih =>
      intro m
      cases m with
      | zero =>
        simp only [a, pow_zero, one_mul, Nat.add_one_ne_zero, ↓reduceIte, pow_succ', star_mul,
          hr.isSelfAdjoint.star_eq]
        calc r * (star (v ^ n) * star v) * r = r * star (v ^ n) * (star v * r) := by noncomm_ring
          _ = 0 := by rw [hvr0, mul_zero]
      | succ m =>
        simp only [a, pow_succ', star_mul, Nat.add_right_cancel_iff, hr.isSelfAdjoint.star_eq]
        have hstep : r * (star (v ^ n) * star v) * (v * v ^ m * r) =
            star (v ^ n * r) * (star v * v) * (v ^ m * r) := by
          rw [star_mul, hr.isSelfAdjoint.star_eq]; noncomm_ring
        rw [hstep, hvi, mul_one]
        exact ih m
  have ha_init : ∀ n, star (a n) * a n = r := fun n => by simpa using ha_cross_all n n
  have ha_cross : ∀ n m, n ≠ m → star (a n) * a m = 0 := fun n m h => by simpa [h] using ha_cross_all n m
  obtain ⟨D⟩ := exists_link_decomp hVNA hFac hrM hr hrne
  haveI : Countable D.S := link_decomp_countable D
  obtain ⟨enc, henc⟩ := Countable.exists_injective_nat (D.S × Bool)
  let f : D.S → ℕ := fun i => enc (i, false)
  let g : D.S → ℕ := fun i => enc (i, true)
  have hf : Function.Injective f := fun i j h => congrArg Prod.fst (henc h)
  have hg : Function.Injective g := fun i j h => congrArg Prod.fst (henc h)
  have hfg : ∀ i j, f i ≠ g j := fun i j h => Bool.false_ne_true (congrArg Prod.snd (henc h))
  obtain ⟨s, hsM, hs_eval, hs_isom⟩ := exists_replica_packing hVNA hr D a haM ha_init ha_cross f hf
  obtain ⟨t, htM, ht_eval, ht_isom⟩ := exists_replica_packing hVNA hr D a haM ha_init ha_cross g hg
  have hst : star s * t = 0 := by
    have hinner : ∀ x y : K, ⟪t x, s y⟫_ℂ = 0 := by
      have hgen : ∀ i j : D.S, ∀ u v : K, ⟪t (i.1 u), s (j.1 v)⟫_ℂ = 0 := by
        intro i j u v
        rw [ht_eval i u, hs_eval j v]
        calc ⟪a (g i) ((star i.1 * i.1) u), a (f j) ((star j.1 * j.1) v)⟫_ℂ
            = ⟪(star (a (f j)) * a (g i)) ((star i.1 * i.1) u), (star j.1 * j.1) v⟫_ℂ := by
              rw [← adjoint_inner_left, ← star_eq_adjoint]; rfl
          _ = 0 := by rw [ha_cross (f j) (g i) (hfg j i)]; simp
      have hspan_r : ∀ i : D.S, ∀ u y : K, ⟪t (i.1 u), s y⟫_ℂ = 0 := by
        intro i u y
        have hy : y ∈ (Submodule.span ℂ {z : K | ∃ w ∈ D.S, ∃ z' : K, w z' = z}).topologicalClosure := by
          rw [D.dense_span]; trivial
        have hpre : (Submodule.span ℂ {z : K | ∃ w ∈ D.S, ∃ z' : K, w z' = z} : Set K) ⊆
            {z : K | ⟪t (i.1 u), s z⟫_ℂ = 0} := by
          intro z hz
          refine Submodule.span_induction ?_ (by simp)
            (fun x₁ x₂ _ _ h₁ h₂ => by
              simp only [Set.mem_setOf_eq, map_add, inner_add_right]; rw [h₁, h₂, add_zero])
            (fun c x₁ _ h₁ => by
              simp only [Set.mem_setOf_eq, map_smul, inner_smul_right]; rw [h₁, mul_zero]) hz
          rintro _ ⟨w, hwS, z', rfl⟩
          exact hgen i ⟨w, hwS⟩ u z'
        have hcl : IsClosed {z : K | ⟪t (i.1 u), s z⟫_ℂ = 0} :=
          isClosed_singleton.preimage (continuous_const.inner s.continuous)
        have := closure_mono hpre hy
        rwa [hcl.closure_eq] at this
      intro x y
      have hx : x ∈ (Submodule.span ℂ {z : K | ∃ w ∈ D.S, ∃ z' : K, w z' = z}).topologicalClosure := by
        rw [D.dense_span]; trivial
      have hpre : (Submodule.span ℂ {z : K | ∃ w ∈ D.S, ∃ z' : K, w z' = z} : Set K) ⊆
          {z : K | ⟪t z, s y⟫_ℂ = 0} := by
        intro z hz
        refine Submodule.span_induction ?_ (by simp)
          (fun x₁ x₂ _ _ h₁ h₂ => by
            simp only [Set.mem_setOf_eq, map_add, inner_add_left]; rw [h₁, h₂, add_zero])
          (fun c x₁ _ h₁ => by
            simp only [Set.mem_setOf_eq, map_smul, inner_smul_left]; rw [h₁, mul_zero]) hz
        rintro _ ⟨w, hwS, u, rfl⟩
        exact hspan_r ⟨w, hwS⟩ u y
      have hcl : IsClosed {z : K | ⟪t z, s y⟫_ℂ = 0} :=
        isClosed_singleton.preimage (t.continuous.inner continuous_const)
      have := closure_mono hpre hx
      rwa [hcl.closure_eq] at this
    apply ContinuousLinearMap.ext; intro x
    apply ext_inner_right ℂ; intro y
    calc ⟪(star s * t) x, y⟫_ℂ = ⟪ContinuousLinearMap.adjoint s (t x), y⟫_ℂ := by
          rw [← star_eq_adjoint]; rfl
      _ = ⟪t x, s y⟫_ℂ := adjoint_inner_left _ _ _
      _ = 0 := hinner x y
      _ = ⟪(0 : K), y⟫_ℂ := by simp
  exact uniform_commutator_of_two_isometries M s t hsM htM hs_isom ht_isom hst

end NonfiniteFactor

theorem main_proof : OMA.R_mo_478297_R1_H2_R1.H3 := by
  intro K _ _ _ _ M hVNA hFac hnonfin T n X D Q hX hD hQ
  have hDeq : D = diagOp n T := by ext w i; exact hD w i
  have hQeq : Q = matOp n X := by ext w i; rw [hQ w i]; simp [matOp]
  rw [hDeq, hQeq]
  exact nonfinite_factor_bound hVNA hFac hnonfin T n X hX

end

end OMA.P_mo_478297_R1_H2_R1_H3

theorem OMA.solution : OMA.R_mo_478297_R1_H2_R1.H3 :=
  OMA.P_mo_478297_R1_H2_R1_H3.main_proof
