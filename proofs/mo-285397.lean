import OMAStatements.S_mo_285397

open OMA.S_mo_285397 Filter Topology

/-! ### The Golod-Shafarevich condition -/

lemma of_sub_mem (p : ℕ) {X : Type} (g h : FreeGroup X) :
    MonoidAlgebra.of (ZMod p) _ g - MonoidAlgebra.of (ZMod p) _ h ∈ augSpan p X := by
  have h1 : MonoidAlgebra.of (ZMod p) _ g - 1 ∈ augSpan p X := Submodule.subset_span ⟨g, rfl⟩
  have h2 : MonoidAlgebra.of (ZMod p) _ h - 1 ∈ augSpan p X := Submodule.subset_span ⟨h, rfl⟩
  simpa using Submodule.sub_mem _ h1 h2

lemma comm_deg (p : ℕ) {X : Type} (a b : FreeGroup X) : ZassenhausGE p 2 (a * b * a⁻¹ * b⁻¹) := by
  have key : MonoidAlgebra.of (ZMod p) _ (a * b * a⁻¹ * b⁻¹) - 1
      = (MonoidAlgebra.of (ZMod p) _ a - 1) *
          (MonoidAlgebra.of (ZMod p) _ (b * a⁻¹ * b⁻¹) - MonoidAlgebra.of (ZMod p) _ (a⁻¹ * b⁻¹))
        - (MonoidAlgebra.of (ZMod p) _ b - 1) *
          (MonoidAlgebra.of (ZMod p) _ (a * a⁻¹ * b⁻¹) - MonoidAlgebra.of (ZMod p) _ (a⁻¹ * b⁻¹)) := by
    simp only [sub_mul, mul_sub, ← map_mul, one_mul]
    have e1 : a * (a⁻¹ * b⁻¹) = b⁻¹ := by group
    have e2 : b * (a * a⁻¹ * b⁻¹) = 1 := by group
    have e3 : a * (b * a⁻¹ * b⁻¹) = a * b * a⁻¹ * b⁻¹ := by group
    have e4 : b * (a⁻¹ * b⁻¹) = b * a⁻¹ * b⁻¹ := by group
    have e5 : a * a⁻¹ * b⁻¹ = b⁻¹ := by group
    rw [e1, e2, e3, e4, e5, map_one]
    abel
  unfold ZassenhausGE
  rw [key, pow_two]
  exact Submodule.sub_mem _
    (Submodule.mul_mem_mul (Submodule.subset_span ⟨a, rfl⟩) (of_sub_mem p _ _))
    (Submodule.mul_mem_mul (Submodule.subset_span ⟨b, rfl⟩) (of_sub_mem p _ _))

/-- The relators. -/
def rel (d : ℕ) (i : Fin d) : FreeGroup (Option (Fin d)) :=
  FreeGroup.of (some i) * FreeGroup.of none * (FreeGroup.of (some i))⁻¹ * (FreeGroup.of none)⁻¹

/-- Images of the generators. -/
def gen (d : ℕ) : Option (Fin d) → G d
  | none => z
  | some i => x i

lemma gen_rel (d : ℕ) : ∀ r ∈ Set.range (rel d), FreeGroup.lift (gen d) r = 1 := by
  rintro _ ⟨i, rfl⟩
  simp [rel, gen, x, z]

lemma pcomm (d : ℕ) (w : FreeGroup (Fin d)) (n : Multiplicative ℤ) :
    Commute (FreeGroup.lift (fun i => (PresentedGroup.of (some i) : PresentedGroup (Set.range (rel d)))) w)
      (zpowersHom _ (PresentedGroup.of none : PresentedGroup (Set.range (rel d))) n) := by
  have h0 : ∀ i, Commute (PresentedGroup.of (some i) : PresentedGroup (Set.range (rel d)))
      (PresentedGroup.of none) := by
    intro i
    have h := PresentedGroup.one_of_mem (rels := Set.range (rel d)) ⟨i, rfl⟩
    simp only [rel, map_mul, map_inv] at h
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h
    exact h
  rw [zpowersHom_apply]
  apply Commute.zpow_right
  induction w using FreeGroup.induction_on with
  | C1 => simp
  | of i => simpa using h0 i
  | inv_of i h => simpa using (h0 i)
  | mul a b ha hb => rw [map_mul]; exact ha.mul_left hb

noncomputable def presIso (d : ℕ) : G d ≃* PresentedGroup (Set.range (rel d)) :=
  MonoidHom.toMulEquiv
    (MonoidHom.noncommCoprod _ _ (pcomm d))
    (PresentedGroup.toGroup (gen_rel d))
    (by
      apply MonoidHom.ext
      rintro ⟨w, n⟩
      have h1 : ((PresentedGroup.toGroup (gen_rel d)).comp
          (FreeGroup.lift (fun i => (PresentedGroup.of (some i) :
            PresentedGroup (Set.range (rel d)))))) = MonoidHom.inl _ _ := by
        ext i <;> simp [gen, x]
      have h2 : ((PresentedGroup.toGroup (gen_rel d)).comp
          (zpowersHom _ (PresentedGroup.of none : PresentedGroup (Set.range (rel d)))))
            = MonoidHom.inr _ _ := by
        ext <;> simp [gen, z]
      have h3 := DFunLike.congr_fun h1 w
      have h4 := DFunLike.congr_fun h2 n
      simp only [MonoidHom.comp_apply, MonoidHom.inl_apply, MonoidHom.inr_apply] at h3 h4
      simp only [MonoidHom.comp_apply, MonoidHom.noncommCoprod_apply, map_mul, MonoidHom.id_apply]
      rw [h3, h4]
      simp)
    (by
      apply PresentedGroup.ext
      rintro (_ | i)
      · simp [gen, z, MonoidHom.noncommCoprod_apply]
      · simp [gen, x, MonoidHom.noncommCoprod_apply])

lemma isGS (d : ℕ) (hd : 2 ≤ d) (p : ℕ) : IsGolodShafarevich p (G d) := by
  refine ⟨Option (Fin d), Fin d, inferInstance, inferInstance, rel d, fun _ => 2,
    fun i => ⟨by norm_num, comm_deg p _ _⟩, ⟨presIso d⟩, 3 / 4, by norm_num, by norm_num, ?_⟩
  have h : (2 : ℝ) ≤ d := by exact_mod_cast hd
  simp only [Fintype.card_option, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  push_cast
  nlinarith

/-! ### The L2 complex -/

section
variable {d : ℕ}

/-- The central shift as a continuous linear map. -/
noncomputable def Z (d : ℕ) : L2 (G d) →L[ℂ] L2 (G d) := (rmul (z (d := d))).toContinuousLinearMap

lemma Z_apply (f : L2 (G d)) (a : G d) : Z d f a = f (a * z⁻¹) := rfl

lemma rmul_apply (g : G d) (f : L2 (G d)) (a : G d) : rmul g f a = f (a * g⁻¹) := rfl

lemma z_comm (i : Fin d) : (x i)⁻¹ * z⁻¹ = (z⁻¹ * (x i)⁻¹ : G d) := by
  simp [x, z]

lemma Z_rmul (i : Fin d) (f : L2 (G d)) : Z d (rmul (x i) f) = rmul (x i) (Z d f) := by
  apply lp.ext
  funext a
  rw [Z_apply, rmul_apply, rmul_apply, Z_apply, mul_assoc, mul_assoc, z_comm]

lemma z_pow_inj : Function.Injective fun n : ℕ => (z⁻¹ : G d) ^ n := by
  intro m n h
  have h2 := congrArg (fun g : G d => Multiplicative.toAdd g.2) h
  simpa [z] using h2

lemma fixed_zero (f : L2 (G d)) (h : Z d f = f) : f = 0 := by
  apply lp.ext
  funext a
  have h1 : ∀ n : ℕ, f (a * z⁻¹ ^ n) = f a := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, ← Z_apply, h, ih]
  have hs := lp.memℓp f
  rw [memℓp_gen_iff (by norm_num)] at hs
  have hi : Function.Injective fun n : ℕ => a * (z⁻¹ : G d) ^ n :=
    (mul_right_injective a).comp z_pow_inj
  have h2 := hs.comp_injective hi
  simp only [Function.comp_def, h1] at h2
  have h3 := (summable_const_iff _).1 h2
  have h4 : ‖f a‖ = 0 := by
    by_contra h5
    exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h5)) _).ne' h3
  simpa using h4

/-- The ergodic averages of the central shift. -/
noncomputable def avg (N : ℕ) (f : L2 (G d)) : L2 (G d) :=
  (N : ℂ)⁻¹ • ∑ k ∈ Finset.range N, (Z d)^[k] f

lemma avg_tendsto (f : L2 (G d)) : Tendsto (fun N => avg N f) atTop (𝓝 0) := by
  have h := (Z d).tendsto_birkhoffAverage_orthogonalProjection
    (rmul (z (d := d))).norm_toContinuousLinearMap_le f
  have h0 : (((Z d).eqLocus (1 : L2 (G d) →L[ℂ] L2 (G d))).orthogonalProjectionOnto f : L2 (G d))
      = 0 := by
    apply fixed_zero
    exact ((Z d).eqLocus (1 : L2 (G d) →L[ℂ] L2 (G d))).orthogonalProjectionOnto f |>.2
  rw [h0] at h
  exact h

lemma tele {K : Type*} [AddCommGroup K] [Module ℂ K] (S : Submodule ℂ K) (T : K → K) (w : K)
    (h : ∀ k : ℕ, T^[k] w - T^[k + 1] w ∈ S) (N : ℕ) (hN : N ≠ 0) :
    w - (N : ℂ)⁻¹ • ∑ k ∈ Finset.range N, T^[k] w ∈ S := by
  have h1 : ∀ k : ℕ, w - T^[k] w ∈ S := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => simpa using S.add_mem ih (h k)
  have h2 : w - (N : ℂ)⁻¹ • ∑ k ∈ Finset.range N, T^[k] w
      = (N : ℂ)⁻¹ • ∑ k ∈ Finset.range N, (w - T^[k] w) := by
    have : (N : ℂ) ≠ 0 := by exact_mod_cast hN
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, smul_sub, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_smul, inv_mul_cancel₀ this, one_smul]
  rw [h2]
  exact S.smul_mem _ (S.sum_mem fun k _ => h1 k)

/-- The second differential as a linear map. -/
noncomputable def D2 (d : ℕ) : (Fin d → L2 (G d)) →ₗ[ℂ] (Fin d → L2 (G d)) × L2 (G d) where
  toFun := d2
  map_add' a b := by
    apply Prod.ext
    · funext i; simp [d2]; abel
    · simp only [d2, Pi.add_apply, map_add, Prod.snd_add, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by abel
  map_smul' c a := by
    apply Prod.ext
    · funext i; simp [d2, smul_sub]
    · simp [d2, smul_sub, Finset.smul_sum]

/-- The central shift on one-chains. -/
noncomputable def ZK (w : (Fin d → L2 (G d)) × L2 (G d)) : (Fin d → L2 (G d)) × L2 (G d) :=
  (fun i => Z d (w.1 i), Z d w.2)

lemma ZK_iter (k : ℕ) (w : (Fin d → L2 (G d)) × L2 (G d)) :
    ZK^[k] w = (fun i => (Z d)^[k] (w.1 i), (Z d)^[k] w.2) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; simp only [ZK, Function.iterate_succ_apply']

lemma d1_ZK (w : (Fin d → L2 (G d)) × L2 (G d)) : d1 (ZK w) = Z d (d1 w) := by
  simp only [d1, ZK, map_add, map_sum, map_sub, Z_rmul]
  rfl

lemma step (w : (Fin d → L2 (G d)) × L2 (G d)) (h : d1 w = 0) : w - ZK w = d2 w.1 := by
  apply Prod.ext
  · rfl
  · have h1 : ∑ i, (rmul (x i) (w.1 i) - w.1 i) = -(rmul z w.2 - w.2) := eq_neg_of_add_eq_zero_left h
    simp only [d2, h1]
    show w.2 - rmul z w.2 = _
    abel

lemma d1_d2 (b : Fin d → L2 (G d)) : d1 (d2 b) = 0 := by
  simp only [d1, d2, map_sub, map_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  have : rmul z (rmul (x i) (b i)) = rmul (x i) (rmul z (b i)) := Z_rmul i (b i)
  rw [this]
  abel

lemma d1_cont : Continuous (d1 (d := d)) := by
  unfold d1
  refine Continuous.add (continuous_finsetSum _ fun i _ => ?_) ?_
  · exact ((rmul (x i)).continuous.comp ((continuous_apply i).comp continuous_fst)).sub
      ((continuous_apply i).comp continuous_fst)
  · exact ((rmul z).continuous.comp continuous_snd).sub continuous_snd

lemma ker_sub (w : (Fin d → L2 (G d)) × L2 (G d)) (h : d1 w = 0) :
    w ∈ closure (Set.range (d2 (d := d))) := by
  have hk : ∀ k : ℕ, d1 (ZK^[k] w) = 0 := by
    intro k
    induction k with
    | zero => exact h
    | succ k ih => rw [Function.iterate_succ_apply', d1_ZK, ih, map_zero]
  have ht : Tendsto (fun N : ℕ => w - (N : ℂ)⁻¹ • ∑ k ∈ Finset.range N, ZK^[k] w) atTop (𝓝 w) := by
    have h1 : Tendsto (fun N : ℕ => (N : ℂ)⁻¹ • ∑ k ∈ Finset.range N, ZK^[k] w) atTop (𝓝 0) := by
      have h2 : (fun N : ℕ => (N : ℂ)⁻¹ • ∑ k ∈ Finset.range N, ZK^[k] w)
          = fun N : ℕ => ((fun i => avg N (w.1 i), avg N w.2) :
            (Fin d → L2 (G d)) × L2 (G d)) := by
        funext N
        apply Prod.ext
        · funext i
          simp only [ZK_iter, avg, Prod.smul_fst, Prod.fst_sum, Pi.smul_apply, Finset.sum_apply]
        · simp only [ZK_iter, avg, Prod.smul_snd, Prod.snd_sum]
      rw [h2]
      exact (tendsto_pi_nhds.2 fun i => avg_tendsto (w.1 i)).prodMk_nhds (avg_tendsto w.2)
    simpa using tendsto_const_nhds.sub h1
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  have := tele (LinearMap.range (D2 d)) ZK w (fun k => by
    rw [Function.iterate_succ_apply', step _ (hk k)]
    exact ⟨_, rfl⟩) N hN
  obtain ⟨b, hb⟩ := this
  exact ⟨b, hb⟩

/-- The operator `z - 1`. -/
noncomputable def U (d : ℕ) : L2 (G d) →ₗ[ℂ] L2 (G d) := (Z d : L2 (G d) →ₗ[ℂ] L2 (G d)) - LinearMap.id

lemma dense1 : DenseRange (d1 (d := d)) := by
  intro f
  have ht : Tendsto (fun N : ℕ => f - avg N f) atTop (𝓝 f) := by
    simpa using tendsto_const_nhds.sub (avg_tendsto f)
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  have := tele (LinearMap.range (U d)) (Z d) f (fun k => by
    rw [Function.iterate_succ_apply']
    refine ⟨-(Z d)^[k] f, ?_⟩
    simp [U]
    abel) N hN
  obtain ⟨c, hc⟩ := this
  refine ⟨(0, c), ?_⟩
  show d1 (0, c) = f - avg N f
  rw [avg, ← hc]
  simp [d1, U]
  rfl
end

theorem OMA.solution : type_of% @OMA.S_mo_285397.main := by
  intro d hd
  refine ⟨fun p _ => isGS d hd p, dense1, ?_, ?_⟩
  · apply Set.Subset.antisymm
    · exact fun w h => ker_sub w h
    · refine closure_minimal ?_ (isClosed_eq d1_cont continuous_const)
      rintro _ ⟨b, rfl⟩
      exact d1_d2 b
  · intro a b h
    have h1 : D2 d (a - b) = 0 := by rw [map_sub, sub_eq_zero]; exact h
    have h2 : a - b = 0 := by
      funext i
      apply fixed_zero
      have h3 : (a - b) i - rmul z ((a - b) i) = 0 := congrFun (congrArg Prod.fst h1) i
      exact (sub_eq_zero.1 h3).symm
    exact sub_eq_zero.1 h2
