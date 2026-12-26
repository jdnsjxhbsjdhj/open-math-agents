import OMAStatements.S_arxiv_2308_15929
import Mathlib

section
open OMA.S_arxiv_2308_15929

private lemma mixedNorm_nonneg {m n : ℕ} {p q : ℝ} (g : Fin m → Fin n → ℂ) :
    0 ≤ mixedNorm p q g := by
  unfold mixedNorm; positivity

private lemma mixedNorm_sq_eq {m n : ℕ} {p q : ℝ} (f : Fin m → Fin n → ℂ) :
    mixedNorm (2 * p) (2 * q) f ^ 2 = mixedNorm p q (fun t x => ((‖f t x‖ ^ 2 : ℝ) : ℂ)) := by
  unfold mixedNorm
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
  congr 1
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
    congr 1
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), ← Real.rpow_natCast ‖f t x‖ 2,
        ← Real.rpow_mul (norm_nonneg _)]
      norm_num
    · ring
  · push_cast; ring

private lemma sum_mul_le_mixedNorm {m n : ℕ} {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (g h : Fin m → Fin n → ℂ) :
    ∑ t : Fin m, ∑ x : Fin n, ‖g t x‖ * ‖h t x‖ ≤
      mixedNorm p q g * mixedNorm (p / (p - 1)) (q / (q - 1)) h :=
  calc _ ≤ ∑ t, (∑ x, ‖g t x‖ ^ q) ^ (1 / q) *
        (∑ x, ‖h t x‖ ^ (q / (q - 1))) ^ (1 / (q / (q - 1))) := by
        gcongr with t
        exact Real.inner_le_Lp_mul_Lq_of_nonneg _ (.conjExponent hq) (fun _ _ => by positivity)
          fun _ _ => by positivity
    _ ≤ _ := Real.inner_le_Lp_mul_Lq_of_nonneg _ (.conjExponent hp) (fun _ _ => by positivity)
          fun _ _ => by positivity

private lemma exists_dual_mixedNorm {m n : ℕ} {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (g : Fin m → Fin n → ℂ) :
    ∃ w : Fin m → Fin n → ℝ,
      (∀ t x, 0 ≤ w t x) ∧
      mixedNorm (p / (p - 1)) (q / (q - 1)) (fun t x => (w t x : ℂ)) ≤ 1 ∧
      mixedNorm p q g = ∑ t : Fin m, ∑ x : Fin n, w t x * ‖g t x‖ := by
  set p' := p / (p - 1)
  set q' := q / (q - 1)
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < q := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hp'_pos : 0 < p' := div_pos hp_pos hp1
  have hq'_pos : 0 < q' := div_pos hq_pos hq1
  by_cases hg0 : mixedNorm p q g = 0
  · refine ⟨fun _ _ => 0, fun _ _ => le_rfl, ?_, by simp [hg0]⟩
    unfold mixedNorm
    simp [Real.zero_rpow hq'_pos.ne', Real.zero_rpow (inv_ne_zero hq'_pos.ne'),
      Real.zero_rpow hp'_pos.ne', Real.zero_rpow (inv_ne_zero hp'_pos.ne')]
  have hg_pos : 0 < mixedNorm p q g := lt_of_le_of_ne (mixedNorm_nonneg g) (Ne.symm hg0)
  let G : Fin m → ℝ := fun t => (∑ x : Fin n, ‖g t x‖ ^ q) ^ (1 / q)
  have hG_nn : ∀ t, 0 ≤ G t := fun t => Real.rpow_nonneg (by positivity) _
  have hsum_q : ∀ t, ∑ x : Fin n, ‖g t x‖ ^ q = (G t) ^ q := fun t => by
    dsimp [G]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hq_pos.ne', Real.rpow_one]
  have hsum_p : ∑ t : Fin m, (G t) ^ p = (mixedNorm p q g) ^ p := by
    unfold mixedNorm
    dsimp [G]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  let w : Fin m → Fin n → ℝ := fun t x =>
    if G t = 0 then 0 else
      (mixedNorm p q g) ^ (1 - p) * (G t) ^ (p - q) * ‖g t x‖ ^ (q - 1)
  have hw_nn : ∀ t x, 0 ≤ w t x := fun t x => by
    dsimp [w]
    split_ifs <;> positivity
  have hG_zero : ∀ t, G t = 0 → ∀ x, ‖g t x‖ = 0 := by
    intro t ht x
    have hs0 : ∑ y : Fin n, ‖g t y‖ ^ q = 0 := by rw [hsum_q, ht, Real.zero_rpow hq_pos.ne']
    exact (Real.rpow_eq_zero (norm_nonneg _) hq_pos.ne').1
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 hs0 x (Finset.mem_univ x))
  have hpair_t : ∀ t : Fin m,
      ∑ x : Fin n, w t x * ‖g t x‖ = (mixedNorm p q g) ^ (1 - p) * (G t) ^ p := by
    intro t
    by_cases ht : G t = 0
    · simp [w, ht, hG_zero t ht, Real.zero_rpow hp_pos.ne']
    · have hGt_pos : 0 < G t := lt_of_le_of_ne (hG_nn t) (Ne.symm ht)
      have heq : ∑ x : Fin n, w t x * ‖g t x‖ =
          (mixedNorm p q g) ^ (1 - p) * (G t) ^ (p - q) * ∑ x : Fin n, ‖g t x‖ ^ q := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [w, ht, ↓reduceIte, mul_assoc]
        congr 2
        rw [← Real.rpow_add_one' (norm_nonneg _) (by simpa using hq_pos.ne'), sub_add_cancel]
      rw [heq, hsum_q, mul_assoc, ← Real.rpow_add hGt_pos, sub_add_cancel]
  have hpair : ∑ t : Fin m, ∑ x : Fin n, w t x * ‖g t x‖ = mixedNorm p q g := by
    simp_rw [hpair_t]
    rw [← Finset.mul_sum, hsum_p, ← Real.rpow_add hg_pos, sub_add_cancel, Real.rpow_one]
  have hnorm_t : ∀ t : Fin m,
      ((∑ x : Fin n, ‖(w t x : ℂ)‖ ^ q') ^ (1 / q')) ^ p' =
        (mixedNorm p q g) ^ (-p) * (G t) ^ p := by
    intro t
    by_cases ht : G t = 0
    · simp [w, ht, Real.zero_rpow hq'_pos.ne', Real.zero_rpow (inv_ne_zero hq'_pos.ne'),
        Real.zero_rpow hp'_pos.ne', Real.zero_rpow hp_pos.ne']
    · have hGt_pos : 0 < G t := lt_of_le_of_ne (hG_nn t) (Ne.symm ht)
      have hsum_w : ∑ x : Fin n, ‖(w t x : ℂ)‖ ^ q' =
          ((mixedNorm p q g) ^ (1 - p) * (G t) ^ (p - q)) ^ q' * (G t) ^ q := by
        rw [← hsum_q, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Complex.norm_real, Real.norm_of_nonneg (hw_nn t x)]
        simp only [w, ht, ↓reduceIte]
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (norm_nonneg _)]
        congr 2
        dsimp [q']
        field_simp [hq1.ne']
      rw [hsum_w, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by positivity), mul_one_div_cancel hq'_pos.ne', Real.rpow_one,
        ← Real.rpow_mul (hG_nn t), Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hg_pos.le, ← Real.rpow_mul (hG_nn t), ← Real.rpow_mul (hG_nn t),
        mul_assoc, ← Real.rpow_add hGt_pos]
      congr 1
      · congr 1; dsimp [p']; field_simp [hp1.ne']; ring
      · congr 1; dsimp [p', q']; field_simp [hp1.ne', hq_pos.ne', hq1.ne']; ring
  have hnorm_w : mixedNorm p' q' (fun t x => (w t x : ℂ)) = 1 := by
    unfold mixedNorm
    simp_rw [hnorm_t]
    rw [← Finset.mul_sum, hsum_p, ← Real.rpow_add hg_pos, neg_add_cancel, Real.rpow_zero,
      Real.one_rpow]
  exact ⟨w, hw_nn, hnorm_w.le, hpair.symm⟩

private lemma opMulR_eq_adjoint_opMulL {m n d : ℕ}
    (A : Fin m → HSpace d →L[ℂ] HSpace n) (f : Fin m → Fin n → ℂ) :
    opMulR A f = (opMulL A (star f)).adjoint := by
  ext g : 1
  apply ext_inner_right ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_left]
  change inner ℂ (∑ t : Fin m, (A t).adjoint (WithLp.toLp 2 fun x => f t x * g (t, x))) u =
    inner ℂ g (WithLp.toLp 2 fun tx : Fin m × Fin n => star (f tx.1 tx.2) * A tx.1 u tx.2)
  rw [sum_inner]
  simp_rw [ContinuousLinearMap.adjoint_inner_left, EuclideanSpace.inner_eq_star_dotProduct]
  rw [dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [dotProduct]
  refine Finset.sum_congr rfl fun x _ => ?_
  change A t u x * star (f t x * g (t, x)) =
    star (f t x) * A t u x * star (g (t, x))
  simp [star_mul']
  ring

private lemma density_rankOne {m n d : ℕ}
    (A : Fin m → HSpace d →L[ℂ] HSpace n)
    (u v : HSpace d) (t : Fin m) (x : Fin n) :
    density A (rankOne u v) t x = A t u x * star (A t v x) := by
  unfold density rankOne
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    map_smul, PiLp.smul_apply, smul_eq_mul]
  rw [mul_comm]
  congr 1
  rw [ContinuousLinearMap.adjoint_inner_right]
  rw [EuclideanSpace.inner_single_right]
  simp

private lemma density_sum {m n d k : ℕ}
    (A : Fin m → HSpace d →L[ℂ] HSpace n)
    (γ : Fin k → HSpace d →L[ℂ] HSpace d) (t : Fin m) (x : Fin n) :
    density A (∑ l : Fin k, γ l) t x = ∑ l : Fin k, density A (γ l) t x := by
  unfold density
  rw [sum_apply, map_sum]
  simp [Finset.sum_apply]

private lemma norm_opMulL_sq {m n d : ℕ}
    (A : Fin m → HSpace d →L[ℂ] HSpace n) (f : Fin m → Fin n → ℂ) (u : HSpace d) :
    ‖opMulL A f u‖ ^ 2 =
      ∑ t : Fin m, ∑ x : Fin n, ‖density A (rankOne u u) t x‖ * ‖((‖f t x‖ ^ 2 : ℝ) : ℂ)‖ := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun x _ => ?_
  change ‖f t x * A t u x‖ ^ 2 = _
  rw [density_rankOne, norm_mul, norm_mul, norm_star, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _)]
  ring

private lemma nucNorm_rankOne_le {d : ℕ} (u : HSpace d) : nucNorm (rankOne u u) ≤ ‖u‖ ^ 2 := by
  unfold nucNorm
  exact csInf_le ⟨0, by rintro _ ⟨k, u', v', _, rfl⟩; positivity⟩
    ⟨1, fun _ => u, fun _ => u, by simp, by simp [sq]⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_15929.main := by
  intro m n d p q hp hq A C hC
  refine ⟨⟨fun h1 f => (opMulL A f).opNorm_le_bound (by unfold mixedNorm; positivity)
    fun u => le_of_pow_le_pow_left₀ two_ne_zero (by unfold mixedNorm; positivity) ?_,
    fun h2 γ => ?_⟩, ?_⟩
  · rw [mul_pow, mul_pow, Real.sq_sqrt hC, mixedNorm_sq_eq, norm_opMulL_sq, mul_right_comm]
    exact (sum_mul_le_mixedNorm hp hq _ _).trans (mul_le_mul_of_nonneg_right
      ((h1 _).trans (mul_le_mul_of_nonneg_left (nucNorm_rankOne_le u) hC)) (mixedNorm_nonneg _))
  · obtain ⟨w, hw_nn, hw_norm, hw_eq⟩ := exists_dual_mixedNorm hp hq (density A γ)
    let f : Fin m → Fin n → ℂ := fun t x => (√(w t x) : ℂ)
    have hf : ∀ t x, ‖f t x‖ ^ 2 = w t x := fun t x => by simp [f, Real.sq_sqrt (hw_nn t x)]
    have hF : ∀ a (tx : Fin m × Fin n), ‖opMulL A f a tx‖ = ‖f tx.1 tx.2‖ * ‖A tx.1 a tx.2‖ :=
      fun a tx => norm_mul (f tx.1 tx.2) (A tx.1 a tx.2)
    have hop : ‖opMulL A f‖ ≤ √C := (h2 f).trans (mul_le_of_le_one_right (by positivity)
      ((sq_le_one_iff₀ (mixedNorm_nonneg _)).1 (by rw [mixedNorm_sq_eq]; simpa only [hf] using hw_norm)))
    have key : ∀ a b, ∑ tx : Fin m × Fin n, ‖opMulL A f a tx‖ * ‖opMulL A f b tx‖ ≤
        C * (‖a‖ * ‖b‖) := fun a b => by
      refine ((Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans_eq
        (by simp only [EuclideanSpace.norm_eq])).trans
        ((mul_le_mul ((opMulL A f).le_of_opNorm_le hop a) ((opMulL A f).le_of_opNorm_le hop b)
          (norm_nonneg _) (by positivity)).trans_eq ?_)
      rw [mul_mul_mul_comm, Real.mul_self_sqrt hC]
    rw [nucNorm, ← smul_eq_mul, ← Real.sInf_smul_of_nonneg hC]
    refine le_csInf (Set.Nonempty.smul_set ⟨_, d, fun l => γ (EuclideanSpace.single l 1),
      fun l => EuclideanSpace.single l 1, ?_, rfl⟩) ?_
    · ext x : 1
      conv_lhs => rw [← (EuclideanSpace.basisFun _ ℂ).sum_repr' x]
      simp [rankOne]
    rintro _ ⟨_, ⟨k, u, v, rfl, rfl⟩, rfl⟩
    simp only [hw_eq, smul_eq_mul, Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    refine le_trans ?_ (Finset.sum_le_sum fun l _ => key (u l) (v l))
    rw [Finset.sum_comm]
    gcongr with tx
    rw [density_sum, ← hf]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans_eq ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [density_rankOne, norm_mul, norm_star, hF, hF]
    ring
  · constructor <;> intro h f <;> simpa [opMulR_eq_adjoint_opMulL, mixedNorm] using h (star f)

end
