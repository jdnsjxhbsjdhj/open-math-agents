import OMAStatements.S_mo_495139

open Set Filter MeasureTheory OMA.S_mo_495139
open scoped ENNReal Topology BigOperators ContDiff Classical

namespace LargestRiesz

private theorem summable_norm_lp_one {E : Type} [NormedAddCommGroup E]
    (a : lp (fun _ : ℕ => E) 1) : Summable (fun n => ‖a n‖) := by
  simpa using (lp.memℓp a).summable (p := 1) (by simp)

private theorem norm_lp_one {E : Type} [NormedAddCommGroup E]
    (a : lp (fun _ : ℕ => E) 1) : ‖a‖ = ∑' n, ‖a n‖ := by
  simpa using lp.norm_eq_tsum_rpow (p := 1) (by simp) a

private theorem mem_lp_one {E : Type} [NormedAddCommGroup E] {a : ℕ → E}
    (ha : Summable (fun n => ‖a n‖)) : Memℓp a 1 := by
  apply memℓp_gen
  simpa using ha

variable {D : Type} [Nonempty D] (X : FunctionSpace D)

private noncomputable def term (g : Bdd D) (a : lp (fun _ : ℕ => X.E) 1) (n : ℕ) : Bdd D :=
  ((n : ℝ) + 1)⁻¹ • (X.embed (a n) * g ^ n)

private theorem term_bound (g : Bdd D) (hg : ‖g‖ ≤ 1)
    (a : lp (fun _ : ℕ => X.E) 1) (n : ℕ) : ‖term X g a n‖ ≤ ‖X.embed‖ * ‖a n‖ := by
  have hgpow : ‖g ^ n‖ ≤ 1 :=
    (norm_pow_le g n).trans (by simpa using pow_le_pow_left₀ (norm_nonneg g) hg n)
  have hcoef : |((n : ℝ) + 1)⁻¹| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), inv_le_one₀ (by positivity)]
    exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  calc
    ‖term X g a n‖
        = |((n : ℝ) + 1)⁻¹| * ‖X.embed (a n) * g ^ n‖ := by
          rw [term, norm_smul, Real.norm_eq_abs]
    _ ≤ 1 * (‖X.embed (a n)‖ * 1) := by
      gcongr
      exact (norm_mul_le ..).trans (by gcongr)
    _ ≤ ‖X.embed‖ * ‖a n‖ := by simpa using X.embed.le_opNorm (a n)

private theorem term_summable (g : Bdd D) (hg : ‖g‖ ≤ 1) (a : lp (fun _ : ℕ => X.E) 1) :
    Summable (fun n => ‖term X g a n‖) :=
  ((summable_norm_lp_one a).mul_left ‖X.embed‖).of_nonneg_of_le
    (fun _ => norm_nonneg _) (term_bound X g hg a)

private noncomputable def series (g : Bdd D) (hg : ‖g‖ ≤ 1) :
    lp (fun _ : ℕ => X.E) 1 →L[ℝ] Bdd D :=
  LinearMap.mkContinuous
    { toFun := fun a => ∑' n, term X g a n
      map_add' := fun a b => by
        rw [← (term_summable X g hg a).of_norm.tsum_add (term_summable X g hg b).of_norm]
        congr 1
        funext n
        simp [term, add_mul, smul_add]
      map_smul' := fun c a => by
        simp only [RingHom.id_apply, ← (term_summable X g hg a).of_norm.tsum_const_smul c]
        congr 1
        funext n
        simp [term, smul_comm c] }
    ‖X.embed‖ (fun a => by
      calc
        ‖∑' n, term X g a n‖ ≤ ∑' n, ‖term X g a n‖ :=
          norm_tsum_le_tsum_norm (term_summable X g hg a)
        _ ≤ ∑' n, ‖X.embed‖ * ‖a n‖ :=
          (term_summable X g hg a).tsum_le_tsum (term_bound X g hg a)
            ((summable_norm_lp_one a).mul_left _)
        _ = ‖X.embed‖ * ‖a‖ := by rw [tsum_mul_left, norm_lp_one])

private theorem series_single (g : Bdd D) (hg : ‖g‖ ≤ 1) (a : X.E) (n : ℕ) :
    series X g hg (lp.single 1 n a) = term X g (lp.single 1 n a) n := by
  change (∑' i, term X g (lp.single 1 n a) i) = _
  apply tsum_eq_single
  intro m hm
  simp [term, Pi.single_eq_of_ne hm]

private theorem base_subset_series (g : Bdd D) (hg : ‖g‖ ≤ 1) :
    X.carrier ⊆ Set.range (series X g hg) := by
  rintro _ ⟨a, rfl⟩
  refine ⟨lp.single 1 0 a, ?_⟩
  rw [series_single]
  simp [term]

private theorem gen_mem_series (g : Bdd D) (hg : ‖g‖ ≤ 1) :
    g ∈ Set.range (series X g hg) := by
  obtain ⟨a, ha⟩ := X.const_mem
  refine ⟨lp.single 1 1 ((2 : ℝ) • a), ?_⟩
  rw [series_single]
  simp only [term, lp.coeFn_single, Pi.single_eq_same, map_smul, ha,
    Nat.cast_one, pow_one, smul_mul_assoc, one_mul, smul_smul]
  norm_num


private theorem mul_series (hb : X.BoundedProduct) (g : Bdd D) (hg : ‖g‖ ≤ 1)
    (a b : lp (fun _ : ℕ => X.E) 1) :
    series X g hg a * series X g hg b ∈ Set.range (series X g hg) := by
  classical
  obtain ⟨C, hC, hprod⟩ := hb
  let lift (i j : ℕ) : X.E := (hprod (a i) (b j)).choose
  have hlift (i j : ℕ) : X.embed (lift i j) = X.embed (a i) * X.embed (b j) :=
    (hprod (a i) (b j)).choose_spec.1
  have hliftNorm (i j : ℕ) : ‖lift i j‖ ≤ C * ‖a i‖ * ‖b j‖ :=
    (hprod (a i) (b j)).choose_spec.2
  let w (n : ℕ) (p : ℕ × ℕ) : ℝ := ((n : ℝ) + 1) / ((p.1 + 1 : ℝ) * (p.2 + 1 : ℝ))
  let coeff (n : ℕ) := ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, w n p • lift p.1 p.2
  let F (i : ℕ) : ℝ := C * ‖a i‖
  let G (j : ℕ) : ℝ := ‖b j‖
  have hsF : Summable F := (summable_norm_lp_one a).mul_left C
  have hsG : Summable G := summable_norm_lp_one b
  have hFG : Summable (fun q : ℕ × ℕ => F q.1 * G q.2) :=
    hsF.mul_of_nonneg hsG (fun _ => mul_nonneg hC (norm_nonneg _)) (fun _ => norm_nonneg _)
  have hs : Summable (fun n => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      (C * ‖a p.1‖) * ‖b p.2‖) :=
    summable_sum_mul_antidiagonal_of_summable_mul (f := F) (g := G) hFG
  have hc : Summable (fun n => ‖coeff n‖) := by
    apply hs.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro n
    calc
      ‖coeff n‖ ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, ‖w n p • lift p.1 p.2‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, (C * ‖a p.1‖) * ‖b p.2‖ := by
        apply Finset.sum_le_sum
        intro p hp
        have hn : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        have hw : 0 ≤ w n p := by dsimp [w]; positivity
        have hw1 : w n p ≤ 1 := by
          unfold w
          apply (div_le_one₀ (by positivity)).2
          rw [← hn]
          push_cast
          nlinarith [mul_nonneg (Nat.cast_nonneg p.1 : (0 : ℝ) ≤ p.1)
            (Nat.cast_nonneg p.2 : (0 : ℝ) ≤ p.2)]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw]
        exact (mul_le_mul_of_nonneg_right hw1 (norm_nonneg _)).trans
          (by simpa using hliftNorm p.1 p.2)
  let out : lp (fun _ : ℕ => X.E) 1 := ⟨coeff, mem_lp_one hc⟩
  refine ⟨out, ?_⟩
  change (∑' n, term X g out n) = (∑' n, term X g a n) * (∑' n, term X g b n)
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (term_summable X g hg a) (term_summable X g hg b)]
  congr 1
  funext n
  change ((n : ℝ) + 1)⁻¹ • (X.embed (coeff n) * g ^ n) = _
  simp only [coeff, map_sum, map_smul, Finset.sum_mul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hn : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [hlift]
  ext z
  simp only [term, lp.infty_coeFn_mul, lp.infty_coeFn_pow, Pi.mul_apply, Pi.pow_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  rw [← hn, pow_add]
  simp only [w, Nat.cast_add]
  field_simp

private theorem cutoff_series (hb : X.BoundedProduct) (g : Bdd D) (hg : ‖g‖ ≤ 1)
    (χ : Bdd D) (hχ : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∃ b : X.E,
      X.embed b = χ * g ^ n ∧ ‖b‖ ≤ C * ((n : ℝ) + 1))
    (a : lp (fun _ : ℕ => X.E) 1) : χ * series X g hg a ∈ X.carrier := by
  classical
  obtain ⟨C, hC, hχ⟩ := hχ
  obtain ⟨K, hK, hprod⟩ := hb
  choose b hb hbn using hχ
  choose c hc hcn using (fun n : ℕ => hprod (a n) (b n))
  let d (n : ℕ) := ((n : ℝ) + 1)⁻¹ • c n
  have hs : Summable (fun n => ‖d n‖) := by
    apply ((summable_norm_lp_one a).mul_left (K * C)).of_nonneg_of_le
      (fun _ => norm_nonneg _)
    intro n
    have hn : 0 < (n : ℝ) + 1 := by positivity
    change ‖((n : ℝ) + 1)⁻¹ • c n‖ ≤ K * C * ‖a n‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn)]
    calc
      ((n : ℝ) + 1)⁻¹ * ‖c n‖ ≤
          ((n : ℝ) + 1)⁻¹ * (K * ‖a n‖ * (C * ((n : ℝ) + 1))) := by
        gcongr
        exact (hcn n).trans (by gcongr; exact hbn n)
      _ = K * C * ‖a n‖ := by field_simp
  refine ⟨∑' n, d n, ?_⟩
  change X.embed (∑' n, d n) = χ * ∑' n, term X g a n
  rw [X.embed.map_tsum hs.of_norm, ← (term_summable X g hg a).of_norm.tsum_mul_left]
  congr 1
  funext n
  simp only [d, map_smul, hc, hb, term]
  ext z
  simp only [lp.infty_coeFn_mul, lp.coeFn_smul, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem enlarge (hb : X.BoundedProduct) (g : Bdd D) (hg : ‖g‖ ≤ 1)
    (cutoffs : Set (Bdd D))
    (hcut : ∀ χ ∈ cutoffs, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∃ b : X.E,
      X.embed b = χ * g ^ n ∧ ‖b‖ ≤ C * ((n : ℝ) + 1)) :
    ∃ Y : FunctionSpace D, X.carrier ⊆ Y.carrier ∧ g ∈ Y.carrier ∧
      (∀ χ ∈ cutoffs, ∀ y ∈ Y.carrier, χ * y ∈ X.carrier) ∧
      Y.carrier = Set.range (series X g hg) := by
  let L : lp (fun _ : ℕ => X.E) 1 →L[ℝ] Bdd D := series X g hg
  let K : Submodule ℝ (lp (fun _ : ℕ => X.E) 1) := L.toLinearMap.ker
  let : IsClosed (K : Set (lp (fun _ : ℕ => X.E) 1)) := L.isClosed_ker
  let J := K.liftQL L le_rfl
  have hJ (a) : J (Submodule.Quotient.mk a) = L a := rfl
  have hjinj : Function.Injective J := by
    intro x y h
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective K x
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective K y
    rw [hJ, hJ] at h
    apply (Submodule.Quotient.eq K).mpr
    change L (a - b) = 0
    rw [map_sub, h, sub_self]
  have hrange : Set.range J = Set.range L := by
    ext f
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective K a
      exact ⟨b, (hJ b).symm⟩
    · rintro ⟨a, rfl⟩
      exact ⟨Submodule.Quotient.mk a, hJ a⟩
  let Y : FunctionSpace D :=
    { E := _ ⧸ K
      embed := J
      injective := hjinj
      const_mem := by
        rw [hrange]
        exact base_subset_series X g hg X.const_mem
      mul_mem := fun a b => by
        rw [hrange]
        obtain ⟨a', rfl⟩ := Submodule.Quotient.mk_surjective K a
        obtain ⟨b', rfl⟩ := Submodule.Quotient.mk_surjective K b
        rw [hJ, hJ]
        exact mul_series X hb g hg a' b' }
  have hYrange : Y.carrier = Set.range L := hrange
  refine ⟨Y, ?_, ?_, ?_, hYrange⟩
  · rw [hYrange]
    exact base_subset_series X g hg
  · rw [hYrange]
    exact gen_mem_series X g hg
  · intro χ hχ y hy
    rw [hYrange] at hy
    obtain ⟨a, rfl⟩ := hy
    exact cutoff_series X hb g hg χ (hcut χ hχ) a

end LargestRiesz

namespace LargestRiesz
variable {D : Type} [Nonempty D] (X : FunctionSpace D)

variable [NormedAddCommGroup D] [NormedSpace ℝ D]

omit [Nonempty D] [NormedAddCommGroup D] [NormedSpace ℝ D] in
private theorem vseries_summable (v : ℕ → Bdd D) (hv : ∀ n, ‖v n‖ ≤ 1)
    (a : lp (fun _ : ℕ => ℝ) 1) : Summable fun n => ‖a n • v n‖ :=
  (summable_norm_lp_one a).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => by
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hv n)

private noncomputable def vseries (v : ℕ → Bdd D) (hv : ∀ n, ‖v n‖ ≤ 1) :
    lp (fun _ : ℕ => ℝ) 1 →L[ℝ] Bdd D :=
  LinearMap.mkContinuous
    { toFun := fun a => ∑' n, a n • v n
      map_add' := fun a b => by
        change (∑' n, (a n + b n) • v n) = _
        simp_rw [add_smul]
        exact (vseries_summable v hv a).of_norm.tsum_add (vseries_summable v hv b).of_norm
      map_smul' := fun c a => by
        change (∑' n, (c * a n) • v n) = c • ∑' n, a n • v n
        simp_rw [mul_smul]
        exact (vseries_summable v hv a).of_norm.tsum_const_smul c }
    1 (fun a => by
      rw [one_mul, norm_lp_one]
      calc
        ‖∑' n, a n • v n‖ ≤ ∑' n, ‖a n • v n‖ :=
          norm_tsum_le_tsum_norm (vseries_summable v hv a)
        _ ≤ _ := (vseries_summable v hv a).tsum_le_tsum
          (fun n => by rw [norm_smul]; exact mul_le_of_le_one_right (norm_nonneg _) (hv n))
          (summable_norm_lp_one a))

omit [Nonempty D] [NormedAddCommGroup D] [NormedSpace ℝ D] in
private theorem vseries_single (v : ℕ → Bdd D) (hv : ∀ n, ‖v n‖ ≤ 1) (m : ℕ) :
    vseries v hv (lp.single 1 m 1) = v m := by
  change (∑' n, (lp.single 1 m (1 : ℝ) : lp (fun _ : ℕ => ℝ) 1) n • v n) = _
  rw [tsum_eq_single m]
  · simp
  · intro b hb
    simp [Pi.single_eq_of_ne hb]

omit [Nonempty D] in
private theorem vseries_smooth (v : ℕ → Bdd D) (hv : ∀ n, ‖v n‖ ≤ 1)
    (vs : ∀ n, ContDiff ℝ ∞ (v n : D → ℝ))
    (htail : ∀ (n : ℕ) (z : D), ‖z‖ ≤ n → v n z = 0)
    (a : lp (fun _ : ℕ => ℝ) 1) : ContDiff ℝ ∞ (vseries v hv a : D → ℝ) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  obtain ⟨N, hN⟩ := exists_nat_gt (‖z‖ + 1)
  have he : (vseries v hv a : D → ℝ) =ᶠ[𝓝 z]
      (fun w => ∑ n ∈ Finset.range N, a n * v n w) := by
    filter_upwards [Metric.ball_mem_nhds z (show (0 : ℝ) < 1 by norm_num)] with w hw
    have hdist : ‖w - z‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have hn : ‖w‖ ≤ N := by
      have htri := norm_add_le (w - z) z
      rw [sub_add_cancel] at htri
      linarith
    change (lp.evalCLM ℝ (fun _ : D => ℝ) ∞ w) (∑' n, a n • v n) = _
    rw [(lp.evalCLM ℝ (fun _ : D => ℝ) ∞ w).map_tsum (vseries_summable v hv a).of_norm]
    apply tsum_eq_sum
    intro i hi
    have hin : N ≤ i := Nat.le_of_not_gt (fun hh => hi (Finset.mem_range.mpr hh))
    rw [map_smul]
    change a i * v i w = 0
    rw [htail i w (hn.trans (Nat.cast_le.mpr hin)), mul_zero]
  apply ContDiffAt.congr_of_eventuallyEq _ he
  apply ContDiff.contDiffAt
  exact ContDiff.sum (fun n _ => contDiff_const.mul (vs n))

omit [Nonempty D] in
theorem tail_norm_bound
    (hSmooth : ∀ f : Bdd D, ContDiff ℝ ∞ (f : D → ℝ) → f ∈ X.carrier) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ a : X.E,
      ContDiff ℝ ∞ (X.embed a : D → ℝ) →
      (∀ z : D, ‖z‖ ≤ N → X.embed a z = 0) →
      ‖a‖ ≤ C * ‖X.embed a‖ := by
  classical
  by_contra! h
  have hbad (n : ℕ) := h n n (Nat.cast_nonneg n)
  choose v hvS hvT hvN using hbad
  have hnorm (n : ℕ) : 0 < ‖X.embed (v n)‖ := by
    by_contra! hh
    have he : X.embed (v n) = 0 := norm_eq_zero.mp (le_antisymm hh (norm_nonneg _))
    have hz : v n = 0 := X.injective (he.trans X.embed.map_zero.symm)
    simpa [hz] using hvN n
  let f (n : ℕ) : X.E := ‖X.embed (v n)‖⁻¹ • v n
  have hfn (n : ℕ) : ‖X.embed (f n)‖ = 1 := by
    change ‖X.embed (‖X.embed (v n)‖⁻¹ • v n)‖ = 1
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hnorm n)),
      inv_mul_cancel₀ (hnorm n).ne']
  have hfs (n : ℕ) : ContDiff ℝ ∞ (X.embed (f n) : D → ℝ) := by
    change ContDiff ℝ ∞ ((X.embed (‖X.embed (v n)‖⁻¹ • v n) : Bdd D) : D → ℝ)
    rw [map_smul, lp.coeFn_smul]
    change ContDiff ℝ ∞ (fun z => ‖X.embed (v n)‖⁻¹ • X.embed (v n) z)
    exact (hvS n).const_smul _
  have hft (n : ℕ) (z : D) (hz : ‖z‖ ≤ n) : X.embed (f n) z = 0 := by
    change (X.embed (‖X.embed (v n)‖⁻¹ • v n)) z = 0
    simp [lp.coeFn_smul, hvT n z hz]
  have hfl (n : ℕ) : (n : ℝ) < ‖f n‖ := by
    simpa [f, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hnorm n)),
      mul_comm] using (lt_inv_mul_iff₀ (hnorm n)).mpr (by simpa [mul_comm] using hvN n)
  let L := vseries (fun n => X.embed (f n)) (fun n => (hfn n).le)
  have hrange : ∀ a, L a ∈ X.carrier := fun a =>
    hSmooth (L a) (vseries_smooth _ _ hfs hft a)
  choose lift hlift using hrange
  let U : lp (fun _ : ℕ => ℝ) 1 →ₗ[ℝ] X.E :=
    { toFun := lift
      map_add' := fun a b => X.injective (by simp only [hlift, map_add])
      map_smul' := fun c a => X.injective (by simp only [hlift, map_smul, RingHom.id_apply]) }
  have hcont := U.continuous_of_seq_closed_graph (fun a x y hx hy => by
    apply X.injective
    have hEq : X.embed ∘ (U ∘ a) = L ∘ a := by
      funext n
      exact hlift (a n)
    have hLim := X.embed.continuous.continuousAt.tendsto.comp hy
    rw [hEq] at hLim
    change X.embed y = X.embed (lift x)
    rw [hlift]
    exact tendsto_nhds_unique hLim (L.continuous.continuousAt.tendsto.comp hx))
  let W : lp (fun _ : ℕ => ℝ) 1 →L[ℝ] X.E := ⟨U, hcont⟩
  obtain ⟨m, hm⟩ := exists_nat_gt ‖W‖
  have hW : W (lp.single 1 m 1) = f m := by
    apply X.injective
    change X.embed (lift (lp.single 1 m 1)) = X.embed (f m)
    rw [hlift]
    exact vseries_single _ _ _
  have hop := W.le_opNorm (lp.single 1 m 1)
  rw [hW, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 1), norm_one, mul_one] at hop
  exact (not_lt_of_ge hop) (hm.trans (hfl m))


end LargestRiesz

namespace LargestRiesz
noncomputable def corners (x y : ℝ) : ℝ :=
  logKernel x y - logKernel (x - 1) y - logKernel x (y - 1) +
    logKernel (x - 1) (y - 1)

private theorem logKernel_x {a b x : ℝ} (hb : b ≠ 0) :
    HasDerivAt (fun s => logKernel (a - s) b)
      (-2 * (a - x) / ((a - x) ^ 2 + b ^ 2)) x := by
  have hp : 0 < (a - x) ^ 2 + b ^ 2 := by positivity
  have h := (((hasDerivAt_const x a).sub (hasDerivAt_id x)).pow 2).add_const (b ^ 2)
  convert h.log hp.ne' using 1 <;> simp [logKernel, Pi.sub_apply, Pi.pow_apply]

private theorem sliceKernel_y {a b t : ℝ} (ha : a ≠ 0) :
    HasDerivAt (fun z => -2 * a / (a ^ 2 + (b - z) ^ 2))
      (mixedKernel a (b - t)) t := by
  have hp : 0 < a ^ 2 + (b - t) ^ 2 := by positivity
  have h := (((hasDerivAt_const t b).sub (hasDerivAt_id t)).pow 2).const_add (a ^ 2)
  convert! (hasDerivAt_const t (-2 * a)).div h hp.ne' using 1
  simp [mixedKernel, Pi.pow_apply]
  ring

theorem box_mixed {x y : ℝ} (hx : x < 0) (hy : y < 0) :
    (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, mixedKernel (x - s) (y - t)) =
      corners x y := by
  have hy1 : y - 1 ≠ 0 := by linarith
  have help : ∀ s ∈ uIcc (0 : ℝ) 1,
      (∫ t in (0 : ℝ)..1, mixedKernel (x - s) (y - t)) =
        -2 * (x - s) / ((x - s) ^ 2 + (y - 1) ^ 2) -
          -2 * (x - s) / ((x - s) ^ 2 + y ^ 2) := by
    intro s hs
    have hs0 : 0 ≤ s := by simpa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hs.1
    have ha : x - s ≠ 0 := by linarith
    have hcont : Continuous (fun t => mixedKernel (x - s) (y - t)) := by
      unfold mixedKernel
      apply (continuous_const.mul (continuous_const.sub continuous_id)).div
      · fun_prop
      · intro t
        positivity
    simpa only [sub_zero] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := 0) (b := 1) (fun t _ => sliceKernel_y (a := x - s) (b := y) (t := t) ha)
        (hcont.intervalIntegrable _ _)
  rw [intervalIntegral.integral_congr help]
  have hc (b : ℝ) (hb : b ≠ 0) :
      Continuous (fun s => -2 * (x - s) / ((x - s) ^ 2 + b ^ 2)) := by
    apply ((continuous_const : Continuous fun _ : ℝ => (-2 : ℝ)).mul
      (continuous_const.sub continuous_id)).div
    · fun_prop
    · intro s
      positivity
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := 0) (b := 1)
      (fun s _ => (logKernel_x (a := x) (x := s) hy1).sub
        (logKernel_x (a := x) (x := s) hy.ne))
      (((hc _ hy1).sub (hc _ hy.ne)).intervalIntegrable _ _)
  rw [hh]
  simp only [corners, Pi.sub_apply, sub_zero]
  ring

theorem corner_unbounded {r : ℝ} (hr : 0 < r) (B : ℝ) :
    ∃ x : ℝ, -r < x ∧ x < 0 ∧ corners x x < -B := by
  let u := min (min (r / 2) (1 / 2)) (Real.exp (-B - 1) / 16)
  have hu : 0 < u := by dsimp [u]; positivity
  have hur : u ≤ r / 2 := (min_le_left ..).trans (min_le_left ..)
  have hu1 : u ≤ 1 / 2 := (min_le_left ..).trans (min_le_right ..)
  have hue : u ≤ Real.exp (-B - 1) / 16 := min_le_right .. 
  refine ⟨-u, by linarith, by linarith, ?_⟩
  have h₁ : 0 ≤ Real.log ((-u - 1) ^ 2 + (-u) ^ 2) := by
    apply Real.log_nonneg
    nlinarith [sq_nonneg u]
  have h₂ : 0 ≤ Real.log ((-u) ^ 2 + (-u - 1) ^ 2) := by
    rw [add_comm]
    exact h₁
  have h₃ : Real.log ((-u - 1) ^ 2 + (-u - 1) ^ 2) ≤ Real.log 8 := by
    apply Real.log_le_log
    · have : -u - 1 ≠ 0 := by linarith
      positivity
    · nlinarith [mul_nonneg hu.le (show 0 ≤ 1 / 2 - u by linarith)]
  have h₄ : 8 * ((-u) ^ 2 + (-u) ^ 2) ≤ Real.exp (-B - 1) := by
    nlinarith [mul_nonneg hu.le (show 0 ≤ 1 - u by linarith)]
  have hupos : 0 < (-u) ^ 2 + (-u) ^ 2 := by
    have : -u ≠ 0 := by linarith
    positivity
  have hh : Real.log ((-u) ^ 2 + (-u) ^ 2) + Real.log 8 ≤ -B - 1 := by
    rw [← Real.log_mul hupos.ne' (by norm_num : (8 : ℝ) ≠ 0), ← Real.log_exp (-B - 1)]
    exact Real.log_le_log (by positivity) (by simpa [mul_comm] using h₄)
  unfold corners logKernel
  linarith


noncomputable def box : Set Plane := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

private theorem box_closed : IsClosed box := isClosed_Icc.prod isClosed_Icc

private theorem box_compact : IsCompact box := isCompact_Icc.prod isCompact_Icc

noncomputable def boxIndicator : Bdd Plane := ⟨box.indicator 1, memℓp_infty ⟨1, by
  rintro _ ⟨x, rfl⟩
  by_cases hx : x ∈ box <;> simp [hx]⟩⟩

private theorem boxIndicator_apply (x : Plane) : boxIndicator x = if x ∈ box then 1 else 0 := by

  change box.indicator (fun _ => 1) x = _
  rw [Set.indicator]

private theorem boxSupport : tsupport (boxIndicator : Plane → ℝ) = box := by
  rw [tsupport, show Function.support (boxIndicator : Plane → ℝ) = box by
    ext x
    simp only [Function.mem_support, boxIndicator_apply]
    split <;> simp_all, box_closed.closure_eq]

private theorem exterior_box {x y : ℝ} (hx : x < 0) (hy : y < 0) :
    exteriorMixed boxIndicator (x,y) = corners x y := by

  have hi (s t : ℝ) :
      mixedKernel (x - s) (y - t) * boxIndicator (s, t) =
      (Icc (0 : ℝ) 1).indicator
        (fun s => (Icc (0 : ℝ) 1).indicator (fun t => mixedKernel (x - s) (y - t)) t) s := by
    have hp : (s,t) ∈ box ↔ s ∈ Icc (0 : ℝ) 1 ∧ t ∈ Icc (0 : ℝ) 1 := Iff.rfl
    by_cases hs : s ∈ Icc (0 : ℝ) 1 <;> by_cases ht : t ∈ Icc (0 : ℝ) 1 <;>
      simp only [boxIndicator_apply, hp, Set.indicator, hs, ht,
        and_true, and_false, if_true, if_false, mul_zero, mul_one]
  unfold exteriorMixed
  simp_rw [hi]
  have hj (s : ℝ) :
      (∫ t : ℝ, (Icc (0 : ℝ) 1).indicator
          (fun s => (Icc (0 : ℝ) 1).indicator (fun t => mixedKernel (x - s) (y - t)) t) s) =
      (Icc (0 : ℝ) 1).indicator
        (fun s => ∫ t in Icc (0 : ℝ) 1, mixedKernel (x - s) (y - t)) s := by
    by_cases hs : s ∈ Icc (0 : ℝ) 1
    · simp only [indicator_of_mem hs]
      rw [integral_indicator measurableSet_Icc]
    · simp [hs]
  simp_rw [hj]
  rw [integral_indicator measurableSet_Icc]
  simp_rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact box_mixed hx hy


private def side (b : Bool) : Set Plane :=
  {x | 2 ≤ x.1} ∪ if b then box else ∅

private theorem side_meas (b : Bool) : MeasurableSet (side b) := by
  cases b
  · simpa [side] using (measurableSet_le measurable_const measurable_fst :
      MeasurableSet {x : Plane | (2 : ℝ) ≤ x.1})
  · simpa [side] using (measurableSet_le measurable_const measurable_fst :
      MeasurableSet {x : Plane | (2 : ℝ) ≤ x.1}).union box_closed.measurableSet

private noncomputable def partsFun (b : Bool) (p : ℝ × ℝ) : Bdd Plane :=
  ⟨fun x => if x ∈ side b then p.1 else p.2,
    memℓp_infty ⟨‖p‖, by
      rintro _ ⟨x, rfl⟩
      change ‖if x ∈ side b then p.1 else p.2‖ ≤ ‖p‖
      split
      · exact norm_fst_le p
      · exact norm_snd_le p⟩⟩

private theorem partsFun_apply (b : Bool) (p : ℝ × ℝ) (x : Plane) :
    partsFun b p x = if x ∈ side b then p.1 else p.2 := rfl

private noncomputable def partsEmbed (b : Bool) : (ℝ × ℝ) →L[ℝ] Bdd Plane :=
  LinearMap.mkContinuous
    { toFun := partsFun b
      map_add' := fun p q => by
        ext x
        simp only [partsFun_apply, lp.coeFn_add, Pi.add_apply, Prod.fst_add, Prod.snd_add]
        split <;> simp_all
      map_smul' := fun c p => by
        ext x
        simp only [partsFun_apply, RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply,
          Prod.smul_fst, Prod.smul_snd]
        split <;> simp_all }
    1 (fun p => by
      rw [one_mul]
      exact lp.norm_le_of_forall_le (norm_nonneg _) (fun x => by
        change ‖partsFun b p x‖ ≤ _
        rw [partsFun_apply]
        split
        · exact norm_fst_le p
        · exact norm_snd_le p))

private theorem mem_side_right (b : Bool) (s : ℝ) (hs : 2 ≤ s) :
    (s, (0 : ℝ)) ∈ side b := Or.inl hs

private theorem not_mem_side_left (b : Bool) (s : ℝ) (hs : s ≤ -2) :
    (s, (0 : ℝ)) ∉ side b := by
  have hs1 : ¬ (2 : ℝ) ≤ s := by linarith
  have hs2 : ¬ (0 : ℝ) ≤ s := by linarith
  cases b <;> simp [side, box, hs1, hs2]

private noncomputable def parts (b : Bool) : FunctionSpace Plane :=
  { E := ℝ × ℝ
    embed := partsEmbed b
    injective := by
      intro p q h
      apply Prod.ext
      · have he := congrArg (fun f : Bdd Plane => f (2, 0)) h
        change partsFun b p (2, 0) = partsFun b q (2, 0) at he
        simpa [partsFun_apply, mem_side_right b 2 le_rfl] using he
      · have he := congrArg (fun f : Bdd Plane => f (-2, 0)) h
        change partsFun b p (-2, 0) = partsFun b q (-2, 0) at he
        simpa [partsFun_apply, not_mem_side_left b (-2) le_rfl] using he
    const_mem := ⟨(1, 1), by
      ext x
      change partsFun b (1, 1) x = (1 : ℝ)
      simp [partsFun_apply]⟩
    mul_mem := fun p q => ⟨(p.1*q.1, p.2*q.2), by
      ext x
      change partsFun b (p.1*q.1, p.2*q.2) x = partsFun b p x * partsFun b q x
      by_cases hx : x ∈ side b <;> simp [partsFun_apply, hx]⟩ }

private theorem parts_admissible (b : Bool) : Admissible (parts b) := by
  constructor
  · rintro _ ⟨p, rfl⟩
    change Measurable ((side b).piecewise (fun _ => p.1) (fun _ => p.2))
    exact measurable_const.piecewise (side_meas b) measurable_const
  · rintro _ ⟨p, rfl⟩ hs
    change HasCompactSupport (partsFun b p : Plane → ℝ) at hs
    have hb := hs.isBounded.subset (subset_closure : Function.support (partsFun b p : Plane → ℝ) ⊆ _)
    obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : Plane) |>.mp hb
    let s := max (R + 1) 2
    have hr : 2 ≤ s := le_max_right _ _
    have hsR : R < s := by
      have h := le_max_left (R+1) (2 : ℝ)
      linarith
    have hRpos : 0 ≤ s := by linarith
    have hp1 : p.1 = 0 := by
      by_contra hh
      have hm : (s, (0 : ℝ)) ∈ Function.support (partsFun b p : Plane → ℝ) := by
        change partsFun b p (s, 0) ≠ 0
        exact fun he => hh ((if_pos (mem_side_right b s hr) : partsFun b p (s, 0) = p.1).symm.trans he)
      have h := hR hm
      simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, norm_zero,
        Real.norm_eq_abs, abs_of_nonneg hRpos, max_eq_left hRpos] at h
      exact (not_le_of_gt hsR) h
    have hp2 : p.2 = 0 := by
      by_contra hh
      have hsl : -s ≤ -2 := by linarith
      have hm : (-s, (0 : ℝ)) ∈ Function.support (partsFun b p : Plane → ℝ) := by
        change partsFun b p (-s, 0) ≠ 0
        exact fun he => hh ((if_neg (not_mem_side_left b (-s) hsl) : partsFun b p (-s, 0) = p.2).symm.trans he)
      have h := hR hm
      simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, norm_zero,
        Real.norm_eq_abs, abs_neg, abs_of_nonneg hRpos, max_eq_left hRpos] at h
      exact (not_le_of_gt hsR) h
    have hp : p = 0 := Prod.ext hp1 hp2
    subst p
    rw [map_zero]
    intro χ hχ i j
    refine ⟨0, ⟨0, map_zero _⟩, ?_, ?_⟩
    · intro φ hφ
      simp [potential]
    · intro hi hj x hx
      simp [exteriorMixed]

private theorem boxIndicator_mem {X : FunctionSpace Plane}
    (h0 : (parts false).carrier ⊆ X.carrier)
    (h1 : (parts true).carrier ⊆ X.carrier) :
    boxIndicator ∈ X.carrier := by
  obtain ⟨p, hp⟩ := h0 (show partsFun false (1,0) ∈ (parts false).carrier from ⟨(1,0), rfl⟩)
  obtain ⟨q, hq⟩ := h1 (show partsFun true (1,0) ∈ (parts true).carrier from ⟨(1,0), rfl⟩)
  refine ⟨q - p, ?_⟩
  rw [map_sub, hp, hq]
  ext x
  have hdis : ¬ (x ∈ box ∧ (2 : ℝ) ≤ x.1) := fun h => by
    have hx : x.1 ≤ 1 := h.1.1.2
    linarith [h.2]
  by_cases hx : x ∈ box <;> by_cases hs : (2 : ℝ) ≤ x.1 <;>
    simp_all [partsFun_apply, side, boxIndicator_apply]

theorem no_greatest :
    ¬ ∃ X : FunctionSpace Plane, Admissible X ∧
      ∀ Y : FunctionSpace Plane, Admissible Y → Y.carrier ⊆ X.carrier := by
  rintro ⟨X, hX, hGreat⟩
  have hb := boxIndicator_mem (hGreat _ (parts_admissible false))
    (hGreat _ (parts_admissible true))
  have hbs : HasCompactSupport (boxIndicator : Plane → ℝ) := by
    change IsCompact (tsupport (boxIndicator : Plane → ℝ))
    rw [boxSupport]
    exact box_compact
  let χ : ContDiffBump (0 : Plane) := ⟨1, 2, by norm_num, by norm_num⟩
  obtain ⟨h, ⟨a, ha⟩, _, hExterior⟩ :=
    hX.2 boxIndicator hb hbs χ ⟨χ.contDiff, χ.hasCompactSupport⟩ false true
  obtain ⟨x, hx1, hx2, hx3⟩ := corner_unbounded (show (0 : ℝ) < 1 by norm_num) ‖h‖
  have hOut : (x,x) ∉ tsupport (boxIndicator : Plane → ℝ) := by
    rw [boxSupport]
    intro he
    exact (not_le_of_gt hx2) he.1.1
  have hIn : (x,x) ∈ Metric.closedBall (0 : Plane) χ.rIn := by
    simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_self, Real.norm_eq_abs]
    rw [abs_of_neg hx2]
    change -x ≤ 1
    linarith
  have hh : h (x,x) = corners x x := by
    rw [hExterior rfl rfl _ hOut, χ.one_of_mem_closedBall hIn, one_mul, exterior_box hx2 hx2]
  have hbound := lp.norm_apply_le_norm (by simp : (∞ : ℝ≥0∞) ≠ 0) h (x,x)
  rw [hh, Real.norm_eq_abs, abs_of_neg (by linarith [norm_nonneg h])] at hbound
  linarith


private noncomputable def boundedBump {c : Plane} (χ : ContDiffBump c) : Bdd Plane :=
  ⟨(χ : Plane → ℝ), memℓp_infty ⟨1, by
    rintro _ ⟨x, rfl⟩
    change ‖χ x‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (χ.nonneg)]
    exact χ.le_one⟩⟩

private theorem boundedBump_cutoff {c : Plane} (χ : ContDiffBump c) :
    Cutoff (boundedBump χ) := by
  change Cutoff (χ : Plane → ℝ)
  exact ⟨χ.contDiff, χ.hasCompactSupport⟩

private theorem boundedBump_apply {c : Plane} (χ : ContDiffBump c) (x : Plane) :
    boundedBump χ x = χ x := rfl

theorem enlarge_admissible (X : FunctionSpace Plane) (hX : Admissible X)
    (hb : X.BoundedProduct) (hPow : SmoothPowerControl X)
    (g : Bdd Plane) (hgS : ContDiff ℝ ∞ (g : Plane → ℝ)) (hg : ‖g‖ ≤ 1) :
    ∃ Y : FunctionSpace Plane, Admissible Y ∧ X.carrier ⊆ Y.carrier ∧ g ∈ Y.carrier := by
  obtain ⟨Y, hXY, hG, hLoc, hRange⟩ :=
    enlarge X hb g hg {χ | Cutoff χ} (hPow _ hgS hg)
  refine ⟨Y, ⟨?_, ?_⟩, hXY, hG⟩
  · intro y hy
    rw [hRange] at hy
    obtain ⟨a, rfl⟩ := hy
    have he (x : Plane) :
        series X g hg a x = ∑' n : ℕ, ((n : ℝ) + 1)⁻¹ * X.embed (a n) x * g x ^ n := by
      change lp.evalCLM ℝ (fun _ : Plane => ℝ) ∞ x (∑' n, term X g a n) = _
      rw [(lp.evalCLM ℝ (fun _ : Plane => ℝ) ∞ x).map_tsum (term_summable X g hg a).of_norm]
      congr 1
      funext n
      change term X g a n x = _
      simp only [term, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.infty_coeFn_mul,
        Pi.mul_apply, lp.infty_coeFn_pow, Pi.pow_apply]
      ring
    rw [show (series X g hg a : Plane → ℝ) = _ from funext he]
    apply Measurable.tsum
    intro n
    exact (measurable_const.mul (hX.1 _ ⟨a n, rfl⟩)).mul (hgS.continuous.measurable.pow_const _)
  · intro y hy hys
    have hbounded := hys.isBounded
    obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : Plane) |>.mp hbounded
    let χ : ContDiffBump (0 : Plane) := ⟨max R 1, max R 1 + 1,
      lt_of_lt_of_le zero_lt_one (le_max_right ..), by linarith⟩
    have hlocal := hLoc (boundedBump χ) (boundedBump_cutoff χ) y hy
    have hEq : boundedBump χ * y = y := by
      ext z
      rw [show (boundedBump χ * y) z = χ z * y z from rfl]
      by_cases hz : z ∈ tsupport (y : Plane → ℝ)
      · have hzz : z ∈ Metric.closedBall (0 : Plane) χ.rIn :=
          Metric.closedBall_subset_closedBall (le_max_left _ _) (hR hz)
        rw [χ.one_of_mem_closedBall hzz, one_mul]
      · have hz0 : y z = 0 := by
          by_contra h
          exact hz (subset_closure (show z ∈ Function.support (y : Plane → ℝ) from h))
        rw [hz0, mul_zero]
    rw [hEq] at hlocal
    intro ψ hψ i j
    obtain ⟨h, hh, hw, he⟩ := hX.2 y hlocal hys ψ hψ i j
    exact ⟨h, hXY hh, hw, he⟩

theorem smooth_in_greatest (X W : FunctionSpace Plane) (hX : Admissible X)
    (hb : X.BoundedProduct) (hPow : SmoothPowerControl X)
    (hsup : ∀ Y : FunctionSpace Plane, Admissible Y → X.carrier ⊆ Y.carrier →
      Y.carrier ⊆ W.carrier) :
    ∀ g : Bdd Plane, ContDiff ℝ ∞ (g : Plane → ℝ) → g ∈ W.carrier := by
  intro g hg
  let c := 1 + ‖g‖
  have hc : 0 < c := by dsimp [c]; positivity
  have hz : ‖c⁻¹ • g‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc), ← div_eq_inv_mul]
    exact (div_le_one₀ hc).2 (by dsimp [c]; linarith)
  have hSmooth : ContDiff ℝ ∞ ((c⁻¹ • g : Bdd Plane) : Plane → ℝ) := by
    change ContDiff ℝ ∞ (fun x => c⁻¹ • g x)
    exact hg.const_smul c⁻¹
  obtain ⟨Y, hY, hXY, hGY⟩ := enlarge_admissible X hX hb hPow _ hSmooth hz
  obtain ⟨w, hw⟩ := hsup Y hY hXY hGY
  refine ⟨c • w, ?_⟩
  rw [map_smul, hw, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]


private def shiftedBox (a : ℝ) : Set Plane :=
  Icc a (a + 1) ×ˢ Icc a (a + 1)

private theorem shiftedClosed (a : ℝ) : IsClosed (shiftedBox a) :=
  isClosed_Icc.prod isClosed_Icc

private theorem shiftedCompact (a : ℝ) : IsCompact (shiftedBox a) :=
  isCompact_Icc.prod isCompact_Icc

private noncomputable def shiftedKernel (a x : ℝ) (z : Plane) : ℝ :=
  mixedKernel (a + x - z.1) (a + x - z.2)

private theorem shiftedKernel_cont (a x : ℝ) (hx : x < 0) :
    ContinuousOn (shiftedKernel a x) (shiftedBox a) := by
  unfold shiftedKernel mixedKernel
  apply ContinuousOn.div
  · fun_prop
  · fun_prop
  · intro z hz
    have hzleft : a ≤ z.1 := hz.1.1
    have : a + x - z.1 ≠ 0 := by linarith
    positivity

private theorem shiftedKernel_meas (a x : ℝ) : Measurable (shiftedKernel a x) := by
  unfold shiftedKernel mixedKernel
  fun_prop

private theorem shiftedKernel_bound (a x : ℝ) (hx : x < 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ shiftedBox a, ‖shiftedKernel a x z‖ ≤ M := by
  obtain ⟨M, hM⟩ := (shiftedCompact a).exists_bound_of_continuousOn (shiftedKernel_cont a x hx)
  exact ⟨max M 0, le_max_right _ _, fun z hz => (hM z hz).trans (le_max_left _ _)⟩

private def supportSubmodule (X : FunctionSpace Plane) (K : Set Plane) : Submodule ℝ X.E where
  carrier := {f | ∀ z ∉ K, X.embed f z = 0}
  zero_mem' := by simp
  add_mem' := fun hf hg z hz => by simp [hf z hz, hg z hz]
  smul_mem' := fun c f hf z hz => by
    change (X.embed (c • f) : Bdd Plane) z = 0
    rw [map_smul]
    change c * X.embed f z = 0
    rw [hf z hz, mul_zero]

private theorem supportSubmodule_isClosed (X : FunctionSpace Plane) (K : Set Plane) :
    IsClosed (supportSubmodule X K : Set X.E) := by
  have hs : (supportSubmodule X K : Set X.E) =
      ⋂ z : ↥(Kᶜ), {f : X.E | X.embed f z = 0} := by
    ext f
    simp only [mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro h z
      exact h z z.property
    · intro h z hz
      exact h ⟨z, hz⟩
  rw [hs]
  apply isClosed_iInter
  intro z
  exact isClosed_eq ((lp.evalCLM ℝ (fun _ : Plane => ℝ) ∞ z).continuous.comp X.embed.continuous)
    continuous_const

private theorem supportSubmodule_subset {X : FunctionSpace Plane} {K : Set Plane} (hK : IsClosed K)
    (f : supportSubmodule X K) :
    tsupport (X.embed f.1 : Plane → ℝ) ⊆ K := by
  apply closure_minimal _ hK
  intro x hx
  by_contra h
  exact hx (f.2 x h)

private theorem integral_kernel_integrable (X : FunctionSpace Plane) (hX : Admissible X)
    (a x : ℝ) (hx : x < 0) (f : supportSubmodule X (shiftedBox a)) :
    Integrable (fun z => shiftedKernel a x z * X.embed f.1 z) := by
  obtain ⟨M, hM, hBd⟩ := shiftedKernel_bound a x hx
  have hbound : ∀ z ∈ shiftedBox a, ‖shiftedKernel a x z * X.embed f.1 z‖ ≤
      M * ‖X.embed f.1‖ := by
    intro z hz
    rw [norm_mul]
    gcongr
    · exact hBd z hz
    · exact lp.norm_apply_le_norm (by simp : (∞ : ℝ≥0∞) ≠ 0) _ _
  have hMeas : AEStronglyMeasurable (fun z => shiftedKernel a x z * X.embed f.1 z)
      (volume : Measure Plane) :=
    ((shiftedKernel_meas a x).mul (hX.1 _ ⟨f.1, rfl⟩)).aestronglyMeasurable
  have hk := (shiftedClosed a).measurableSet
  have hI : IntegrableOn (fun z => shiftedKernel a x z * X.embed f.1 z) (shiftedBox a) :=
    Measure.integrableOn_of_bounded (shiftedCompact a).measure_lt_top.ne hMeas
      ((ae_restrict_iff' hk).2 (Eventually.of_forall hbound))
  convert! hI.integrable_indicator hk using 1
  funext z
  by_cases hz : z ∈ shiftedBox a
  · simp [hz]
  · have he := f.2 z hz
    simp [hz, he]

private noncomputable def evalExterior (X : FunctionSpace Plane) (hX : Admissible X)
    (a x : ℝ) (hx : x < 0) : supportSubmodule X (shiftedBox a) →L[ℝ] ℝ := by
  let M := (shiftedKernel_bound a x hx).choose
  have hM : 0 ≤ M := (shiftedKernel_bound a x hx).choose_spec.1
  have hBd := (shiftedKernel_bound a x hx).choose_spec.2
  let K := shiftedBox a
  have hvol : volume K ≠ (∞ : ℝ≥0∞) := (shiftedCompact a).measure_lt_top.ne
  let μ : Measure Plane := volume.restrict K
  letI : IsFiniteMeasure μ := ⟨by simpa [μ] using hvol.lt_top⟩
  have hI (f : supportSubmodule X K) :
      Integrable (fun z => shiftedKernel a x z * X.embed f.1 z) μ :=
    (integral_kernel_integrable X hX a x hx f).integrableOn
  let L : supportSubmodule X K →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ z, shiftedKernel a x z * X.embed f.1 z ∂μ
      map_add' := fun f g => by
        change (∫ z, shiftedKernel a x z * X.embed (f.1 + g.1) z ∂μ) = _
        simp only [map_add, lp.coeFn_add, Pi.add_apply, mul_add]
        exact integral_add (hI f) (hI g)
      map_smul' := fun c f => by
        change (∫ z, shiftedKernel a x z * X.embed (c • f.1) z ∂μ) =
          c * ∫ z, shiftedKernel a x z * X.embed f.1 z ∂μ
        simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        simp_rw [mul_left_comm (shiftedKernel a x _) c, integral_const_mul] }
  let C := M * ‖X.embed‖ * μ.real univ
  refine L.mkContinuous C ?_
  intro f
  change ‖∫ z, shiftedKernel a x z * X.embed f.1 z ∂μ‖ ≤ _
  calc
    _ ≤ (M * (‖X.embed‖ * ‖f.1‖)) * μ.real univ := by
      apply norm_integral_le_of_norm_le_const
      apply (ae_restrict_iff' (shiftedClosed a).measurableSet).2
      apply Eventually.of_forall
      intro z hz
      rw [norm_mul]
      exact mul_le_mul (hBd z hz)
        ((lp.norm_apply_le_norm (by simp : (∞ : ℝ≥0∞) ≠ 0) _ _).trans
          (X.embed.le_opNorm f.1)) (norm_nonneg _) hM
    _ = C * ‖f‖ := by
      change _ = (M * ‖X.embed‖ * μ.real univ) * ‖f.1‖
      ring

private theorem evalExterior_apply (X : FunctionSpace Plane) (hX : Admissible X)
    (a x : ℝ) (hx : x < 0) (f : supportSubmodule X (shiftedBox a)) :
    evalExterior X hX a x hx f = exteriorMixed (X.embed f.1) (a + x, a + x) := by
  change (∫ z in shiftedBox a, shiftedKernel a x z * X.embed f.1 z) = _
  rw [← integral_indicator (shiftedClosed a).measurableSet]
  have he (z : Plane) : (shiftedBox a).indicator
      (fun z => shiftedKernel a x z * X.embed f.1 z) z =
        shiftedKernel a x z * X.embed f.1 z := by
    by_cases hz : z ∈ shiftedBox a
    · simp [hz]
    · simp [hz, f.2 z hz]
  simp_rw [he]
  exact integral_prod _ (integral_kernel_integrable X hX a x hx f)

private theorem exterior_translate (f : Plane → ℝ) (a x : ℝ) :
    exteriorMixed (fun z => f (z.1 - a, z.2 - a)) (a + x, a + x) =
      exteriorMixed f (x, x) := by
  unfold exteriorMixed
  rw [← integral_add_right_eq_self
    (fun s : ℝ => ∫ t : ℝ, mixedKernel (a + x - s) (a + x - t) * f (s - a, t - a)) a]
  congr 1
  funext s
  rw [← integral_add_right_eq_self
    (fun t : ℝ => mixedKernel (a + x - (s + a)) (a + x - t) * f (s + a - a, t - a)) a]
  simp only [add_sub_cancel_right]
  have h (z : ℝ) : a + x - (z + a) = x - z := by ring
  simp_rw [h]
private noncomputable def ramp (n : ℕ) (x : ℝ) :=
  Real.smoothTransition ((n : ℝ) * (x * (1 - x)))

private theorem ramp_out (n : ℕ) {x : ℝ} (h : x ∉ Icc (0 : ℝ) 1) :
    ramp n x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  apply mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n)
  by_cases hx : 0 ≤ x
  · have hy : 1 < x := lt_of_not_ge (fun h' => h ⟨hx,h'⟩)
    exact mul_nonpos_of_nonneg_of_nonpos hx (sub_nonpos.mpr hy.le)
  · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hx)
      (sub_nonneg.mpr ((le_of_not_ge hx).trans zero_le_one))

private theorem ramp_in {x : ℝ} (h : x ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ n in atTop, ramp n x = 1 := by
  have hpos := mul_pos h.1 (sub_pos.mpr h.2)
  obtain ⟨N,hN⟩ := exists_nat_gt (1/(x*(1-x)))
  filter_upwards [eventually_ge_atTop N] with n hn
  apply Real.smoothTransition.one_of_one_le
  exact (div_le_iff₀ hpos).mp (hN.le.trans (Nat.cast_le.mpr hn))

theorem smooth_square_approx : ∃ f : ℕ → (ℝ × ℝ) → ℝ,
    (∀ n, ContDiff ℝ ∞ (f n)) ∧
    (∀ n x, 0 ≤ f n x ∧ f n x ≤ 1) ∧
    (∀ n x, x ∉ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) → f n x = 0) ∧
    (∀ x ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, Tendsto (fun n => f n x) atTop (𝓝 1)) := by
  refine ⟨fun n x => ramp n x.1 * ramp n x.2, ?_, ?_, ?_, ?_⟩
  · intro n
    unfold ramp
    fun_prop
  · intro n x
    have hb : ∀ y : ℝ, 0 ≤ ramp n y ∧ ramp n y ≤ 1 :=
      fun y => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    exact ⟨mul_nonneg (hb _).1 (hb _).1, mul_le_one₀ (hb _).2 (hb _).1 (hb _).2⟩
  · intro n x hx
    change ramp n x.1 * ramp n x.2 = 0
    by_cases h : x.1 ∈ Icc (0 : ℝ) 1
    · have h' : x.2 ∉ Icc (0 : ℝ) 1 := fun h' => hx ⟨h,h'⟩
      rw [ramp_out n h', mul_zero]
    · rw [ramp_out n h, zero_mul]
  · intro x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ramp_in hx.1, ramp_in hx.2] with n h₁ h₂
    simp [h₁,h₂]

theorem square_approx_exterior (f : ℕ → (ℝ × ℝ) → ℝ)
    (hs : ∀ n, ContDiff ℝ ∞ (f n)) (hb : ∀ n z, 0 ≤ f n z ∧ f n z ≤ 1)
    (hout : ∀ n z, z ∉ box → f n z = 0)
    (hin : ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
      Tendsto (fun n => f n z) atTop (𝓝 1)) {x : ℝ} (hx : x < 0) :
    Tendsto (fun n => exteriorMixed (f n) (x, x)) atTop (𝓝 (corners x x)) := by
  let I : Set ℝ := Ioo 0 1
  let J : Set ℝ := Icc 0 1
  have hI : MeasurableSet I := measurableSet_Ioo
  let r : Measure ℝ := volume.restrict I
  let μ := r.prod r
  let _ : IsFiniteMeasure r := ⟨by simp [r, I, Real.volume_Ioo]⟩
  have hμ : μ = (volume : Measure (ℝ × ℝ)).restrict (I ×ˢ I) := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod_restrict I I
  have hμmem : ∀ᵐ z ∂μ, z ∈ I ×ˢ I := by
    rw [hμ]
    exact ae_restrict_mem (hI.prod hI)
  let k : ℝ × ℝ → ℝ := fun z => mixedKernel (x - z.1) (x - z.2)
  have hkc : ContinuousOn k (J ×ˢ J) := by
    unfold k mixedKernel
    apply (show Continuous (fun z : ℝ × ℝ => -4 * (x - z.1) * (x - z.2)) by fun_prop).continuousOn.div
    · exact (show Continuous (fun z : ℝ × ℝ => ((x - z.1)^2 + (x - z.2)^2)^2) by
        fun_prop).continuousOn
    · intro z hz
      have hz₁ : 0 ≤ z.1 := hz.1.1
      have hne : x - z.1 ≠ 0 := by linarith
      positivity
  have hkm : Measurable k := by unfold k mixedKernel; fun_prop
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hkc.norm
  have hbound : ∀ᵐ z ∂μ, ‖k z‖ ≤ C := by
    filter_upwards [hμmem] with z hz
    exact hC ⟨z, ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩, rfl⟩
  have hCInt : Integrable (fun _ : ℝ × ℝ => C) μ := integrable_const _
  let g (n : ℕ) (z : ℝ × ℝ) := k z * f n z
  have hgm (n : ℕ) : AEStronglyMeasurable (g n) μ :=
    (hkm.mul (hs n).continuous.measurable).aestronglyMeasurable
  have hgb (n : ℕ) : ∀ᵐ z ∂μ, ‖g n z‖ ≤ C := by
    filter_upwards [hbound] with z hz
    have hf : ‖f n z‖ ≤ 1 := by rw [Real.norm_of_nonneg (hb n z).1]; exact (hb n z).2
    change ‖k z * f n z‖ ≤ C
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hf).trans hz
  have hgInt (n : ℕ) : Integrable (g n) μ := hCInt.mono' (hgm n) (hgb n)
  have hkInt : Integrable k μ := hCInt.mono' hkm.aestronglyMeasurable hbound
  have hConv : Tendsto (fun n => ∫ z, g n z ∂μ) atTop (𝓝 (∫ z, k z ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => C) hgm hCInt hgb
    filter_upwards [hμmem] with z hz
    simpa [g] using tendsto_const_nhds.mul (hin z hz)
  have hLeft (n : ℕ) : exteriorMixed (f n) (x, x) = ∫ z, g n z ∂μ := by
    rw [integral_prod _ (hgInt n)]
    change (∫ s : ℝ, ∫ t : ℝ, k (s, t) * f n (s, t)) =
      ∫ s in I, ∫ t in I, k (s, t) * f n (s, t)
    have hsupp : ∀ s ∉ J, (∫ t : ℝ, k (s, t) * f n (s, t)) = 0 := by
      intro s hs'
      have hz (t : ℝ) : f n (s, t) = 0 := hout n (s, t) (fun h => hs' h.1)
      simp [hz]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
    rw [integral_Icc_eq_integral_Ioo]
    apply setIntegral_congr_fun hI
    intro s _
    have htsupp : ∀ t ∉ J, k (s, t) * f n (s, t) = 0 := by
      intro t ht
      rw [hout n (s, t) (fun h => ht h.2), mul_zero]
    change (∫ t : ℝ, k (s, t) * f n (s, t)) = ∫ t in I, k (s, t) * f n (s, t)
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero htsupp, integral_Icc_eq_integral_Ioo]
  have hRight : (∫ z, k z ∂μ) = corners x x := by
    rw [integral_prod _ hkInt]
    change (∫ s in I, ∫ t in I, mixedKernel (x - s) (x - t)) = corners x x
    have h := box_mixed hx hx
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo] at h
    exact h
  simpa only [← hLeft, hRight] using hConv

private theorem diagonal_bound (X : FunctionSpace Plane) (hX : Admissible X) (a : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioo (-1 : ℝ) 0, ∀ f : supportSubmodule X (shiftedBox a),
      ‖exteriorMixed (X.embed f.1) (a + t, a + t)‖ ≤ C * ‖f‖ := by
  let Z := supportSubmodule X (shiftedBox a)
  let : CompleteSpace Z := (supportSubmodule_isClosed X (shiftedBox a)).completeSpace_coe
  let op (t : Ioo (-1 : ℝ) 0) : Z →L[ℝ] ℝ := evalExterior X hX a t t.property.2
  let χ : ContDiffBump (a,a) := ⟨1, 2, by norm_num, by norm_num⟩
  have hpt (f : Z) : ∃ B, ∀ t, ‖op t f‖ ≤ B := by
    have hts := supportSubmodule_subset (shiftedClosed a) f
    have hcs : HasCompactSupport (X.embed f.1 : Plane → ℝ) :=
      (shiftedCompact a).of_isClosed_subset isClosed_closure hts
    obtain ⟨h, _, _, he⟩ := hX.2 _ ⟨f.1, rfl⟩ hcs χ ⟨χ.contDiff, χ.hasCompactSupport⟩ false true
    refine ⟨‖h‖, fun t => ?_⟩
    have ht0 := t.property.2
    have ht1 := t.property.1
    change ‖evalExterior X hX a t ht0 f‖ ≤ _
    rw [evalExterior_apply]
    have hnear : (a + (t : ℝ), a + (t : ℝ)) ∈ Metric.closedBall (a,a) χ.rIn := by
      simp only [Metric.mem_closedBall, dist_eq_norm, Prod.sub_def, add_sub_cancel_left,
        Prod.norm_def, max_self, Real.norm_eq_abs]
      rw [abs_of_neg ht0]
      change -(t : ℝ) ≤ 1
      linarith
    have hfar : (a + (t : ℝ), a + (t : ℝ)) ∉ tsupport (X.embed f.1 : Plane → ℝ) := by
      intro hz
      have hv : a ≤ a + (t : ℝ) := (hts hz).1.1
      linarith
    have heval := he rfl rfl _ hfar
    rw [χ.one_of_mem_closedBall hnear, one_mul] at heval
    rw [← heval]
    exact lp.norm_apply_le_norm (by simp : (∞ : ℝ≥0∞) ≠ 0) _ _
  obtain ⟨B, hB⟩ := banach_steinhaus hpt
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro t ht f
  rw [← evalExterior_apply X hX a t ht.2 f]
  exact (op ⟨t, ht⟩).le_opNorm f |>.trans
    (mul_le_mul_of_nonneg_right ((hB ⟨t, ht⟩).trans (le_max_left _ _)) (norm_nonneg _))

theorem no_greatest_above (X : FunctionSpace Plane) (hX : Admissible X)
    (hb : X.BoundedProduct) (hPower : SmoothPowerControl X) :
    ¬ ∃ W : FunctionSpace Plane, Admissible W ∧ X.carrier ⊆ W.carrier ∧
      ∀ Y : FunctionSpace Plane, Admissible Y → X.carrier ⊆ Y.carrier →
        Y.carrier ⊆ W.carrier := by
  rintro ⟨W, hW, _, hGreat⟩
  have hSmooth := smooth_in_greatest X W hX hb hPower hGreat
  obtain ⟨N, C, hC, hTail⟩ := tail_norm_bound W hSmooth
  let a : ℝ := (N : ℝ) + 1
  obtain ⟨M, hM, hUniform⟩ := diagonal_bound W hW a
  obtain ⟨f, hfS, hfB, hfOut, hfIn⟩ := smooth_square_approx
  let g (n : ℕ) : Bdd Plane := ⟨fun z => f n (z.1 - a, z.2 - a),
    memℓp_infty ⟨1, by
      rintro _ ⟨z, rfl⟩
      change ‖f n (z.1 - a, z.2 - a)‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (hfB _ _).1]
      exact (hfB _ _).2⟩⟩
  have hg_form (n : ℕ) (z : Plane) : g n z = f n (z.1 - a, z.2 - a) := rfl
  have hgS (n : ℕ) : ContDiff ℝ ∞ (g n : Plane → ℝ) :=
    (hfS n).comp (by fun_prop : ContDiff ℝ ∞ (fun z : Plane => (z.1 - a, z.2 - a)))
  have hgB (n : ℕ) : ‖g n‖ ≤ 1 := by
    apply lp.norm_le_of_forall_le zero_le_one
    intro z
    rw [hg_form, Real.norm_eq_abs, abs_of_nonneg (hfB _ _).1]
    exact (hfB _ _).2
  have hgK (n : ℕ) (z : Plane) (hz : z ∉ shiftedBox a) : g n z = 0 := by
    rw [hg_form]
    apply hfOut
    intro he
    apply hz
    rcases he with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  choose u hu using (fun n => hSmooth (g n) (hgS n))
  have huN (n : ℕ) : ‖u n‖ ≤ C := by
    refine (hTail (u n) (by rw [hu]; exact hgS n) ?_).trans ?_
    · intro z hz
      rw [hu]
      apply hgK
      intro he
      have hp := he.1.1
      have hnorm := norm_fst_le z
      rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [a] at hp; linarith)] at hnorm
      dsimp [a] at hp
      linarith
    · rw [hu]
      exact (mul_le_mul_of_nonneg_left (hgB n) hC).trans_eq (mul_one _)
  obtain ⟨t, ht1, ht2, hbad⟩ := corner_unbounded (show 0 < (1 : ℝ) by norm_num) (M * C)
  have hseq (n : ℕ) : ‖exteriorMixed (f n) (t,t)‖ ≤ M * C := by
    let v : supportSubmodule W (shiftedBox a) := ⟨u n, by
      intro z hz
      rw [hu]
      exact hgK n z hz⟩
    have hu' := hUniform t ⟨by simpa using ht1, ht2⟩ v
    change ‖exteriorMixed (W.embed (u n)) (a+t,a+t)‖ ≤ M * ‖u n‖ at hu'
    rw [hu, show (g n : Plane → ℝ) = _ from funext (hg_form n), exterior_translate] at hu'
    exact hu'.trans (mul_le_mul_of_nonneg_left (huN n) hM)
  have hLim := (square_approx_exterior f hfS hfB hfOut hfIn ht2).norm
  have he := le_of_tendsto hLim (Eventually.of_forall hseq)
  rw [Real.norm_eq_abs, abs_of_neg (by linarith [mul_nonneg hM hC])] at he
  linarith

private noncomputable def rapidOscillation : Bdd Plane :=
  ⟨fun z => Real.sin (z.1 ^ 2), memℓp_infty ⟨1, by
    rintro _ ⟨z, rfl⟩
    change ‖Real.sin (z.1 ^ 2)‖ ≤ 1
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩⟩⟩

private theorem rapidOscillation_apply (z : Plane) :
    rapidOscillation z = Real.sin (z.1 ^ 2) := rfl

private theorem rapidOscillation_smooth : ContDiff ℝ ∞ (rapidOscillation : Plane → ℝ) := by
  change ContDiff ℝ ∞ (fun z : Plane => Real.sin (z.1 ^ 2))
  fun_prop

private theorem rapidOscillation_norm : ‖rapidOscillation‖ ≤ 1 := by
  apply lp.norm_le_of_forall_le zero_le_one
  intro z
  rw [rapidOscillation_apply, Real.norm_eq_abs]
  exact abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩

private theorem rapidOscillation_not_uniform : ¬ UniformContinuous (rapidOscillation : Plane → ℝ) := by
  intro h
  obtain ⟨δ, hδ, hsmall⟩ := Metric.uniformContinuous_iff.mp h 1 zero_lt_one
  let B := Real.pi / (2 * δ)
  have hB : 0 < B := by dsimp [B]; positivity
  have hpi := Real.pi_pos
  obtain ⟨n, hn⟩ := exists_nat_gt (B ^ 2 / (2 * Real.pi))
  have hn' : B ^ 2 < n * (2 * Real.pi) := (div_lt_iff₀ (by positivity)).mp hn
  let s := Real.sqrt (n * (2 * Real.pi))
  let t := Real.sqrt (n * (2 * Real.pi) + Real.pi / 2)
  have hs : s ^ 2 = n * (2 * Real.pi) := Real.sq_sqrt (by positivity)
  have ht : t ^ 2 = n * (2 * Real.pi) + Real.pi / 2 := Real.sq_sqrt (by positivity)
  have hsB : B < s := (Real.lt_sqrt hB.le).mpr hn'
  have hst : s < t := Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hmul : Real.pi / 2 < δ * s := by
    have hb : Real.pi = 2 * δ * B := by
      change Real.pi = 2 * δ * (Real.pi / (2 * δ))
      field_simp
    rw [hb]
    nlinarith [mul_lt_mul_of_pos_left hsB hδ]
  have hdist : t - s < δ := by
    by_contra! hh
    have hmul' := mul_le_mul_of_nonneg_right hh
      (show 0 ≤ t + s by have := Real.sqrt_nonneg (n * (2 * Real.pi)); linarith)
    have hmul'' := mul_le_mul_of_nonneg_left (show s ≤ t + s by
      have := Real.sqrt_nonneg (n * (2 * Real.pi) + Real.pi / 2)
      linarith) hδ.le
    nlinarith
  have hd : dist (s, (0 : ℝ)) (t, 0) < δ := by
    simp only [dist_eq_norm, Prod.sub_def, sub_self, Prod.norm_def, norm_zero,
      Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hst), neg_sub, max_eq_left (sub_nonneg.mpr hst.le)]
    exact hdist
  have hA : rapidOscillation (s, 0) = 0 := by
    rw [rapidOscillation_apply, hs]
    simpa using Real.sin_nat_mul_two_pi_sub 0 n
  have hD : rapidOscillation (t, 0) = 1 := by
    rw [rapidOscillation_apply, ht, Real.sin_add_pi_div_two, Real.cos_nat_mul_two_pi]
  have he := hsmall hd
  rw [hA, hD] at he
  norm_num at he

theorem strict_enlargement (X : FunctionSpace Plane) (hX : Admissible X)
    (hb : X.BoundedProduct) (hPow : SmoothPowerControl X)
    (hUC : ∀ f ∈ X.carrier, UniformContinuous (f : Plane → ℝ)) :
    ∃ Y : FunctionSpace Plane, Admissible Y ∧ X.carrier ⊂ Y.carrier := by
  obtain ⟨Y, hY, hXY, hg⟩ := enlarge_admissible X hX hb hPow rapidOscillation
    rapidOscillation_smooth rapidOscillation_norm
  exact ⟨Y, hY, ⟨hXY, fun hYX => rapidOscillation_not_uniform (hUC _ (hYX hg))⟩⟩
end LargestRiesz

theorem OMA.solution : type_of% @OMA.S_mo_495139.main := by
  exact ⟨LargestRiesz.no_greatest, LargestRiesz.no_greatest_above,
    LargestRiesz.strict_enlargement⟩
