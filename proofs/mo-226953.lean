import OMAStatements.S_mo_226953

open OMA.S_mo_226953

namespace OMA.P_mo_226953

/-! ### Lifting lines in ℝ⁴ to vectors -/

/-- the projection matrix onto the line spanned by w -/
noncomputable def Pr {m : ℕ} (w : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  (w ⬝ᵥ w)⁻¹ • Matrix.vecMulVec w w

lemma dp_pos {m : ℕ} {w : Fin m → ℝ} (h : w ≠ 0) : 0 < w ⬝ᵥ w := by
  have h1 : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  exact lt_of_le_of_ne h1 fun h2 => h (dotProduct_self_eq_zero.1 h2.symm)

lemma Pr_smul {m : ℕ} (w : Fin m → ℝ) {c : ℝ} (hc : c ≠ 0) : Pr (c • w) = Pr w := by
  ext i j
  simp only [Pr, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    smul_dotProduct, dotProduct_smul]
  by_cases h : w ⬝ᵥ w = 0
  · simp [h]
  · field_simp

lemma Pr_mulVec {m : ℕ} {w : Fin m → ℝ} (h : w ≠ 0) (v : Fin m → ℝ) :
    (Pr w).mulVec v = ((w ⬝ᵥ v) / (w ⬝ᵥ w)) • w := by
  ext i
  simp only [Pr, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, Pi.smul_apply]
  rw [div_eq_inv_mul, mul_assoc, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma Pr_inj {m : ℕ} {w v : Fin m → ℝ} (hw : w ≠ 0) (hv : v ≠ 0) (h : Pr w = Pr v) :
    ∃ c : ℝ, c ≠ 0 ∧ v = c • w := by
  have h1 := Pr_mulVec hw v
  have h2 := Pr_mulVec hv v
  rw [h, h2, div_self (dp_pos hv).ne', one_smul] at h1
  refine ⟨_, ?_, h1⟩
  rintro h0
  rw [h0, zero_smul] at h1
  exact hv h1

lemma Pr_cont {m : ℕ} {w : Fin m → ℝ} (h : w ≠ 0) :
    ContinuousAt (Pr : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ) w := by
  have h1 : ContinuousAt (fun w : Fin m → ℝ => (w ⬝ᵥ w)⁻¹) w :=
    ContinuousAt.inv₀ (Continuous.dotProduct continuous_id continuous_id).continuousAt
      (dp_pos h).ne'
  have h2 : ContinuousAt (fun w : Fin m → ℝ => Matrix.vecMulVec w w) w :=
    (Continuous.matrix_vecMulVec continuous_id continuous_id).continuousAt
  exact h1.smul h2

/-- unit vectors -/
abbrev USph (m : ℕ) := {w : Fin m → ℝ // w ⬝ᵥ w = 1}

lemma USph.ne {m : ℕ} (w : USph m) : (w : Fin m → ℝ) ≠ 0 := by
  intro h
  have := w.2
  rw [h] at this
  simp at this

instance (m : ℕ) : MulAction ℤˣ (USph m) where
  smul u w := ⟨((u : ℤ) : ℝ) • (w : Fin m → ℝ), by
    rw [smul_dotProduct, dotProduct_smul, w.2]
    rcases Int.units_eq_one_or u with h | h <;> simp [h]⟩
  one_smul w := Subtype.ext (by
    change (((1 : ℤˣ) : ℤ) : ℝ) • (w : Fin m → ℝ) = w
    simp)
  mul_smul u v w := Subtype.ext (by
    change (((u * v : ℤˣ) : ℤ) : ℝ) • (w : Fin m → ℝ) = ((u : ℤ) : ℝ) • ((v : ℤ) : ℝ) • (w : Fin m → ℝ)
    rw [smul_smul]; push_cast; rfl)

lemma USph.smul_def {m : ℕ} (u : ℤˣ) (w : USph m) :
    ((u • w : USph m) : Fin m → ℝ) = ((u : ℤ) : ℝ) • (w : Fin m → ℝ) := rfl

instance (m : ℕ) : CompactSpace (USph m) := by
  suffices h : IsCompact {w : Fin m → ℝ | w ⬝ᵥ w = 1} from isCompact_iff_compactSpace.1 h
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact isClosed_eq (Continuous.dotProduct continuous_id continuous_id) continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : Fin m → ℝ)) (r := 1)).subset ?_
    intro w hw
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have h1 : w i * w i ≤ w ⬝ᵥ w :=
      Finset.single_le_sum (f := fun i => w i * w i) (fun j _ => mul_self_nonneg _)
        (Finset.mem_univ i)
    rw [show w ⬝ᵥ w = 1 from hw] at h1
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith

lemma Pr_unit {m : ℕ} (w : USph m) : Pr (w : Fin m → ℝ) = Matrix.vecMulVec (w : Fin m → ℝ) w := by
  rw [Pr, w.2, inv_one, one_smul]

/-- A continuous family of lines over a simply connected space lifts to unit vectors. -/
lemma line_lift {A : Type*} [TopologicalSpace A] [SimplyConnectedSpace A]
    [LocallyPathConnectedSpace A] {m : ℕ} (c : A → Matrix (Fin m) (Fin m) ℝ) (hc : Continuous c)
    (h : ∀ a, ∃ w : Fin m → ℝ, w ≠ 0 ∧ c a = Pr w) :
    ∃ g : A → (Fin m → ℝ), Continuous g ∧ ∀ a, g a ⬝ᵥ g a = 1 ∧ c a = Pr (g a) := by
  let π : USph m → Set.range (fun w : USph m => Pr (w : Fin m → ℝ)) :=
    Set.rangeFactorization _
  have hπc : Continuous π := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_iff_continuousAt.2 fun w =>
      (Pr_cont w.ne).comp continuous_subtype_val.continuousAt
  have hπ : Topology.IsQuotientMap π :=
    hπc.isClosedMap.isQuotientMap hπc Set.rangeFactorization_surjective
  have hcov : IsQuotientCoveringMap π ℤˣ := by
    refine ⟨hπ, ⟨?_⟩, ?_, ?_⟩
    · intro u
      exact Continuous.subtype_mk ((continuous_subtype_val (p := fun w : Fin m → ℝ => w ⬝ᵥ w = 1)).const_smul ((u : ℤ) : ℝ)) _
    · intro a b
      constructor
      · intro hab
        obtain ⟨t, _, ht⟩ := Pr_inj b.ne a.ne (congrArg Subtype.val hab).symm
        have h1 := a.2
        rw [ht, smul_dotProduct, dotProduct_smul, b.2] at h1
        simp only [smul_eq_mul, mul_one] at h1
        rcases mul_self_eq_one_iff.1 h1 with h2 | h2
        · exact ⟨1, Subtype.ext (by
            change ((1 : ℤˣ) • b : USph m).1 = _; rw [USph.smul_def, ht, h2]; simp)⟩
        · exact ⟨-1, Subtype.ext (by
            change ((-1 : ℤˣ) • b : USph m).1 = _; rw [USph.smul_def, ht, h2]; simp)⟩
      · rintro ⟨u, rfl⟩
        refine Subtype.ext ?_
        change Pr ((u • b : USph m) : Fin m → ℝ) = Pr (b : Fin m → ℝ)
        rw [USph.smul_def, Pr_smul]
        exact_mod_cast u.ne_zero
    · intro e
      refine ⟨{w | 0 < (w : Fin m → ℝ) ⬝ᵥ (e : Fin m → ℝ)}, ?_, ?_⟩
      · refine (isOpen_lt continuous_const
          (Continuous.dotProduct continuous_subtype_val continuous_const)).mem_nhds ?_
        change 0 < (e : Fin m → ℝ) ⬝ᵥ (e : Fin m → ℝ)
        rw [e.2]; exact one_pos
      · rintro u ⟨_, ⟨w, hw, rfl⟩, hw'⟩
        rcases Int.units_eq_one_or u with h | h
        · exact h
        · exfalso
          subst h
          have h1 : 0 < ((-1 : ℤˣ) • w : USph m).1 ⬝ᵥ (e : Fin m → ℝ) := hw'
          have h2 : 0 < (w : Fin m → ℝ) ⬝ᵥ (e : Fin m → ℝ) := hw
          rw [USph.smul_def, smul_dotProduct] at h1
          simp at h1
          linarith
  have hmem : ∀ a, ∃ w : USph m, Pr (w : Fin m → ℝ) = c a := by
    intro a
    obtain ⟨w, hw, hca⟩ := h a
    have hp := dp_pos hw
    refine ⟨⟨(Real.sqrt (w ⬝ᵥ w))⁻¹ • w, ?_⟩, ?_⟩
    · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
        Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne']
    · change Pr ((Real.sqrt (w ⬝ᵥ w))⁻¹ • w) = _
      rw [Pr_smul _ (inv_ne_zero (Real.sqrt_pos.2 hp).ne'), hca]
  let f : C(A, Set.range (fun w : USph m => Pr (w : Fin m → ℝ))) :=
    ⟨fun a => ⟨c a, hmem a⟩, Continuous.subtype_mk hc _⟩
  obtain ⟨a₀⟩ : Nonempty A := inferInstance
  obtain ⟨e₀, he₀⟩ := hmem a₀
  obtain ⟨g, ⟨_, hg⟩, _⟩ := hcov.isCoveringMap.existsUnique_continuousMap_lifts f a₀ e₀
    (Subtype.ext he₀)
  refine ⟨fun a => (g a : Fin m → ℝ), continuous_subtype_val.comp g.continuous, fun a =>
    ⟨(g a).2, ?_⟩⟩
  have := congrArg Subtype.val (congrFun hg a)
  exact this.symm
/-! ### Linear algebra in dimension three -/

abbrev V3 := Fin 3 → ℝ

/-- determinant with columns a, b, c -/
def det3 (a b c : V3) : ℝ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) + a 2 * (b 0 * c 1 - b 1 * c 0)

def e3 (i : Fin 3) : V3 := Pi.single i 1

lemma lin3 (T : V3 →ₗ[ℝ] V3) (v : V3) :
    T v = v 0 • T (e3 0) + v 1 • T (e3 1) + v 2 • T (e3 2) := by
  have h : v = v 0 • e3 0 + v 1 • e3 1 + v 2 • e3 2 := by
    ext i; fin_cases i <;> simp [e3]
  conv_lhs => rw [h]
  simp

lemma det3_eq (T : V3 →ₗ[ℝ] V3) :
    (LinearMap.toMatrix' T).det = det3 (T (e3 0)) (T (e3 1)) (T (e3 2)) := by
  rw [Matrix.det_fin_three]
  simp only [LinearMap.toMatrix'_apply, det3]
  have h : ∀ j : Fin 3, (fun j' => if j' = j then (1 : ℝ) else 0) = e3 j := by
    intro j; ext i; simp [e3, Pi.single_apply]
  simp only [e3]
  ring

lemma det3_ne (T : V3 →ₗ[ℝ] V3) (h : ∀ v, T v = 0 → v = 0) :
    det3 (T (e3 0)) (T (e3 1)) (T (e3 2)) ≠ 0 := by
  rw [← det3_eq]
  intro h0
  obtain ⟨v, hv, h1⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  rw [LinearMap.toMatrix'_mulVec] at h1
  exact hv (h v h1)

lemma det3_zero (T : V3 →ₗ[ℝ] V3) (v : V3) (hv : v ≠ 0) (h : T v = 0) :
    det3 (T (e3 0)) (T (e3 1)) (T (e3 2)) = 0 := by
  rw [← det3_eq]
  exact Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv, by rw [LinearMap.toMatrix'_mulVec]; exact h⟩

/-- the normal vector -/
def nrm (x a b c : V3) : V3 :=
  ![x 0 * (b 1 * c 2 - b 2 * c 1) + x 1 * (c 1 * a 2 - c 2 * a 1) + x 2 * (a 1 * b 2 - a 2 * b 1),
    x 0 * (b 2 * c 0 - b 0 * c 2) + x 1 * (c 2 * a 0 - c 0 * a 2) + x 2 * (a 2 * b 0 - a 0 * b 2),
    x 0 * (b 0 * c 1 - b 1 * c 0) + x 1 * (c 0 * a 1 - c 1 * a 0) + x 2 * (a 0 * b 1 - a 1 * b 0)]

lemma nrm_dot (x a b c v : V3) :
    nrm x a b c ⬝ᵥ (v 0 • a + v 1 • b + v 2 • c) = (x ⬝ᵥ v) * det3 a b c := by
  simp only [nrm, det3, dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

lemma nrm_det (x a b c w : V3) :
    det3 (a + x 0 • w) (b + x 1 • w) (c + x 2 • w) = det3 a b c + nrm x a b c ⬝ᵥ w := by
  simp only [nrm, det3, dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- a rank two map with kernel the line of x has nonzero normal vector -/
lemma nrm_ne (D : V3 →ₗ[ℝ] V3) (x : V3) (hx : x ≠ 0) (h0 : D x = 0)
    (hk : ∀ v, D v = 0 → ∃ c : ℝ, v = c • x) :
    nrm x (D (e3 0)) (D (e3 1)) (D (e3 2)) ≠ 0 := by
  have hns : ¬ Function.Surjective D := by
    intro hs
    exact hx ((LinearMap.injective_iff_surjective.2 hs) (by rw [h0, map_zero]))
  obtain ⟨w, hw⟩ := not_forall.1 hns
  let T : V3 →ₗ[ℝ] V3 := D + (LinearMap.toSpanSingleton ℝ V3 w) ∘ₗ
    { toFun := fun v => x ⬝ᵥ v
      map_add' := fun a b => dotProduct_add _ _ _
      map_smul' := fun a b => dotProduct_smul _ _ _ }
  have hT : ∀ v, T v = D v + (x ⬝ᵥ v) • w := fun v => rfl
  have h1 := det3_ne T (by
    intro v hv
    rw [hT] at hv
    have h2 : x ⬝ᵥ v = 0 := by
      by_contra h3
      apply hw
      refine ⟨-(x ⬝ᵥ v)⁻¹ • v, ?_⟩
      rw [map_smul, eq_neg_of_add_eq_zero_left hv, smul_neg, neg_smul, neg_neg, smul_smul,
        inv_mul_cancel₀ h3, one_smul]
    rw [h2, zero_smul, add_zero] at hv
    obtain ⟨c, rfl⟩ := hk v hv
    rw [dotProduct_smul, smul_eq_mul, mul_eq_zero] at h2
    rcases h2 with h2 | h2
    · rw [h2, zero_smul]
    · exact absurd h2 (dp_pos hx).ne')
  have h3 : ∀ i, x ⬝ᵥ e3 i = x i := fun i => by simp [e3]
  rw [hT, hT, hT, h3, h3, h3, nrm_det, det3_zero D x hx h0, zero_add] at h1
  intro h4
  rw [h4, zero_dotProduct] at h1
  exact h1 rfl

/-! ### Consequences of homogeneity -/

lemma fd_smul {k : ℕ} (F : V3 → (Fin k → ℝ)) (hc : ∀ x, x ≠ 0 → ∀ c : ℝ, c ≠ 0 → F (c • x) = F x)
    {x : V3} (hx : x ≠ 0) {c : ℝ} (h : c ≠ 0) : fderiv ℝ F (c • x) = c⁻¹ • fderiv ℝ F x := by
  have h1 : (fun y => F (c • y)) =ᶠ[nhds x] F := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact hc y hy c h
  have h2 := h1.fderiv_eq (𝕜 := ℝ)
  have h3 : fderiv ℝ (fun y => F (c • y)) x = c • fderiv ℝ F (c • x) :=
    fderiv_comp_smul (𝕜 := ℝ) (f := F) (x := x) c
  rw [← h2, h3, smul_smul, inv_mul_cancel₀ h, one_smul]

lemma fd_self {k : ℕ} (F : V3 → (Fin k → ℝ)) (hc : ∀ x, x ≠ 0 → ∀ c : ℝ, c ≠ 0 → F (c • x) = F x)
    {x : V3} (hx : x ≠ 0) (hd : DifferentiableAt ℝ F x) : fderiv ℝ F x x = 0 := by
  have h1 : HasDerivAt (fun t : ℝ => t • x) x 1 := by
    have := (hasDerivAt_id (1 : ℝ)).smul_const x
    rw [one_smul] at this
    exact this
  have h2 : HasDerivAt (fun t : ℝ => F (t • x)) (fderiv ℝ F x x) 1 := by
    have h3 : HasFDerivAt F (fderiv ℝ F x) ((1 : ℝ) • x) := by
      rw [one_smul]; exact hd.hasFDerivAt
    exact h3.comp_hasDerivAt (1 : ℝ) h1
  have h4 : HasDerivAt (fun t : ℝ => F (t • x)) 0 1 := by
    refine (hasDerivAt_const (1 : ℝ) (F x)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds (one_ne_zero : (1 : ℝ) ≠ 0)] with t ht
    exact hc x hx t ht
  exact h2.unique h4

/-! ### The projective plane minus a point is not immersed in the plane -/

/-- the great circle -/
noncomputable def cc (t : ℝ) : V3 := ![Real.cos t, Real.sin t, 0]

lemma cc_ne (t : ℝ) : cc t ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [cc, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h0 h1
  have := Real.sin_sq_add_cos_sq t
  rw [h0, h1] at this
  norm_num at this

lemma cc_pi : cc Real.pi = (-1 : ℝ) • cc 0 := by
  ext i; fin_cases i <;> simp [cc]

lemma cc_cont : Continuous cc := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact Real.continuous_cos
  · exact Real.continuous_sin
  · exact continuous_const

lemma no_immersion_plane (F : V3 → (Fin 2 → ℝ))
    (hc : ∀ x, x ≠ 0 → ∀ c : ℝ, c ≠ 0 → F (c • x) = F x)
    (hs : ∀ t, ContDiffAt ℝ (⊤ : ℕ∞) F (cc t))
    (hk : ∀ t v, fderiv ℝ F (cc t) v = 0 → ∃ c : ℝ, v = c • cc t) : False := by
  let T : ℝ → V3 →ₗ[ℝ] V3 := fun t =>
    { toFun := fun v => ![fderiv ℝ F (cc t) v 0, fderiv ℝ F (cc t) v 1, cc t ⬝ᵥ v]
      map_add' := fun a b => by
        ext i; fin_cases i <;> simp [dotProduct_add]
      map_smul' := fun a b => by
        ext i; fin_cases i <;> simp [dotProduct_smul] }
  have hT : ∀ t v, T t v = ![fderiv ℝ F (cc t) v 0, fderiv ℝ F (cc t) v 1, cc t ⬝ᵥ v] :=
    fun t v => rfl
  let g : ℝ → ℝ := fun t => det3 (T t (e3 0)) (T t (e3 1)) (T t (e3 2))
  have hg : ∀ t, g t ≠ 0 := by
    intro t
    refine det3_ne (T t) fun v hv => ?_
    rw [hT] at hv
    have h0 := congrFun hv 0
    have h1 := congrFun hv 1
    have h2 := congrFun hv 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply]
      at h0 h1 h2
    obtain ⟨c, rfl⟩ := hk t v (by ext i; fin_cases i; exacts [h0, h1])
    rw [dotProduct_smul, smul_eq_mul, mul_eq_zero] at h2
    rcases h2 with h2 | h2
    · rw [h2, zero_smul]
    · exact absurd h2 (dp_pos (cc_ne t)).ne'
  have hD : ∀ (v : V3) (i : Fin 2), Continuous fun t => fderiv ℝ F (cc t) v i := by
    intro v i
    refine continuous_iff_continuousAt.2 fun t => ?_
    have h1 : ContinuousAt (fderiv ℝ F) (cc t) :=
      ((hs t).fderiv_right (m := 0) (by norm_num)).continuousAt
    have h2 : ContinuousAt (fun t => fderiv ℝ F (cc t)) t :=
      ContinuousAt.comp (f := cc) h1 cc_cont.continuousAt
    exact (continuous_apply i).continuousAt.comp (h2.clm_apply continuousAt_const)
  have hE : ∀ (v : V3) (i : Fin 3), Continuous fun t => T t v i := by
    intro v i
    fin_cases i
    · exact hD v 0
    · exact hD v 1
    · exact cc_cont.dotProduct continuous_const
  have hgc : Continuous g := by
    simp only [g, det3]
    have := hE
    fun_prop
  have hneg : g Real.pi = - g 0 := by
    have h1 : ∀ v, T Real.pi v = - T 0 v := by
      intro v
      rw [hT, hT, cc_pi, fd_smul F hc (cc_ne 0) (by norm_num)]
      ext i; fin_cases i <;> simp
    simp only [g, h1, det3, Pi.neg_apply]
    ring
  rcases lt_or_gt_of_ne (hg 0) with h | h
  · obtain ⟨t, _, ht⟩ := intermediate_value_Icc Real.pi_pos.le hgc.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (g 0) (g Real.pi) from ⟨h.le, by rw [hneg]; linarith⟩)
    exact hg t ht
  · obtain ⟨t, _, ht⟩ := intermediate_value_Icc' Real.pi_pos.le hgc.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (g Real.pi) (g 0) from ⟨by rw [hneg]; linarith, h.le⟩)
    exact hg t ht

/-! ### The tube -/

/-- partial derivative columns -/
noncomputable def col (F : V3 → V3) (i : Fin 3) (x : V3) : V3 := fderiv ℝ F x (e3 i)

noncomputable def nF (F : V3 → V3) (x : V3) : V3 := nrm x (col F 0 x) (col F 1 x) (col F 2 x)

/-- the tube map -/
noncomputable def tube (F : V3 → V3) (x : V3) : V3 := F x + (x ⬝ᵥ x - 1) • nF F x

/-- the inversion -/
noncomputable def inv3 (x : V3) : V3 := (-(x ⬝ᵥ x)⁻¹) • x

lemma inv3_dot {x : V3} (hx : x ≠ 0) : inv3 x ⬝ᵥ inv3 x = (x ⬝ᵥ x)⁻¹ := by
  have := (dp_pos hx).ne'
  rw [inv3, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  field_simp

lemma inv3_ne {x : V3} (hx : x ≠ 0) : inv3 x ≠ 0 :=
  smul_ne_zero (neg_ne_zero.2 (inv_ne_zero (dp_pos hx).ne')) hx

lemma inv3_inv3 {x : V3} (hx : x ≠ 0) : inv3 (inv3 x) = x := by
  have h := (dp_pos hx).ne'
  conv_lhs => rw [inv3, inv3_dot hx, inv3, smul_smul]
  rw [inv_inv, neg_mul_neg, mul_inv_cancel₀ h, one_smul]

lemma inv3_cont {x : V3} (hx : x ≠ 0) : ContinuousAt inv3 x := by
  have h1 : ContinuousAt (fun x : V3 => -(x ⬝ᵥ x)⁻¹) x :=
    (ContinuousAt.inv₀ (Continuous.dotProduct continuous_id continuous_id).continuousAt
      (dp_pos hx).ne').neg
  exact h1.smul continuousAt_id

lemma nF_smul (F : V3 → V3) (hc : ∀ x, x ≠ 0 → ∀ c : ℝ, c ≠ 0 → F (c • x) = F x)
    {x : V3} (hx : x ≠ 0) {c : ℝ} (h : c ≠ 0) : nF F (c • x) = c⁻¹ • nF F x := by
  simp only [nF, col, fd_smul F hc hx h]
  ext i
  fin_cases i <;> simp [nrm] <;> field_simp

lemma tube_inv (F : V3 → V3) (hc : ∀ x, x ≠ 0 → ∀ c : ℝ, c ≠ 0 → F (c • x) = F x)
    {x : V3} (hx : x ≠ 0) : tube F (inv3 x) = tube F x := by
  have h := (dp_pos hx).ne'
  have h1 : -(x ⬝ᵥ x)⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero h)
  rw [tube, tube, inv3_dot hx, inv3, hc x hx _ h1, nF_smul F hc hx h1, smul_smul]
  congr 2
  field_simp
  ring

lemma tube_smooth (F : V3 → V3) {x : V3} (hs : ContDiffAt ℝ (⊤ : ℕ∞) F x) :
    ContDiffAt ℝ 1 (nF F) x ∧ ContDiffAt ℝ 1 (tube F) x := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ F) x := hs.fderiv_right (m := 1) (by
    norm_cast)
  have h2 : ∀ i j, ContDiffAt ℝ 1 (fun y => col F i y j) x := by
    intro i j
    exact contDiffAt_pi.1 (h1.clm_apply contDiffAt_const) j
  have h3 : ∀ j, ContDiffAt ℝ 1 (fun y : V3 => y j) x := fun j => contDiffAt_pi.1 contDiffAt_id j
  have h4 : ContDiffAt ℝ 1 (nF F) x := by
    refine contDiffAt_pi.2 fun i => ?_
    fin_cases i <;> simp only [nF, nrm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    · exact (((h3 _).mul (((h2 _ _).mul (h2 _ _)).sub ((h2 _ _).mul (h2 _ _)))).add
        ((h3 _).mul (((h2 _ _).mul (h2 _ _)).sub ((h2 _ _).mul (h2 _ _))))).add
        ((h3 _).mul (((h2 _ _).mul (h2 _ _)).sub ((h2 _ _).mul (h2 _ _))))
  have h5 : (fun y : V3 => y ⬝ᵥ y - 1) = fun y => y 0 * y 0 + y 1 * y 1 + y 2 * y 2 - 1 := by
    ext y; simp [dotProduct, Fin.sum_univ_three]
  have h6 : ContDiffAt ℝ 1 (fun y : V3 => y ⬝ᵥ y - 1) x := by
    rw [h5]
    exact ((((h3 0).mul (h3 0)).add ((h3 1).mul (h3 1))).add ((h3 2).mul (h3 2))).sub contDiffAt_const
  have h7 : ContDiffAt ℝ 1 (fun y : V3 => (y ⬝ᵥ y - 1) • nF F y) x := h6.smul h4
  have h8 : ContDiffAt ℝ 1 F x := hs.of_le (by norm_cast)
  exact ⟨h4, h8.add h7⟩

lemma tube_fderiv (F : V3 → V3) {x : V3} (hs : ContDiffAt ℝ (⊤ : ℕ∞) F x) (h1 : x ⬝ᵥ x = 1)
    (v : V3) : fderiv ℝ (tube F) x v = fderiv ℝ F x v + (2 * (x ⬝ᵥ v)) • nF F x := by
  have a1 : HasFDerivAt F (fderiv ℝ F x) x := (hs.differentiableAt (by simp)).hasFDerivAt
  have a2 : HasFDerivAt (nF F) (fderiv ℝ (nF F) x) x :=
    ((tube_smooth F hs).1.differentiableAt (by simp)).hasFDerivAt
  have l : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hx0 : x + (0 : ℝ) • v = x := by simp
  have b1 : HasDerivAt (fun t : ℝ => F (x + t • v)) (fderiv ℝ F x v) 0 := by
    have : HasFDerivAt F (fderiv ℝ F x) (x + (0 : ℝ) • v) := by rw [hx0]; exact a1
    exact this.comp_hasDerivAt (0 : ℝ) l
  have b2 : HasDerivAt (fun t : ℝ => nF F (x + t • v)) (fderiv ℝ (nF F) x v) 0 := by
    have : HasFDerivAt (nF F) (fderiv ℝ (nF F) x) (x + (0 : ℝ) • v) := by rw [hx0]; exact a2
    exact this.comp_hasDerivAt (0 : ℝ) l
  have b3 : HasDerivAt (fun t : ℝ => (x + t • v) ⬝ᵥ (x + t • v) - 1) (2 * (x ⬝ᵥ v)) 0 := by
    have e : (fun t : ℝ => (x + t • v) ⬝ᵥ (x + t • v) - 1) =
        fun t => (x ⬝ᵥ x - 1) + (2 * (x ⬝ᵥ v)) * t + (v ⬝ᵥ v) * t ^ 2 := by
      ext t
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        dotProduct_comm v x]
      ring
    rw [e]
    have := (((hasDerivAt_id (0 : ℝ)).const_mul (2 * (x ⬝ᵥ v))).const_add (x ⬝ᵥ x - 1)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (v ⬝ᵥ v))
    refine this.congr_deriv ?_
    simp
  have b4 := b1.add (b3.smul b2)
  have a3 : HasFDerivAt (tube F) (fderiv ℝ (tube F) x) (x + (0 : ℝ) • v) := by
    rw [hx0]
    exact ((tube_smooth F hs).2.differentiableAt (by simp)).hasFDerivAt
  have b5 : HasDerivAt (fun t : ℝ => tube F (x + t • v)) (fderiv ℝ (tube F) x v) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := tube F) (0 : ℝ) a3 l
  refine (b5.unique b4).trans ?_
  simp [h1]

/-- the tube map is a local homeomorphism near the unit sphere -/
lemma tube_local (F : V3 → V3) (hc : ∀ x, x ≠ 0 → ∀ c : ℝ, c ≠ 0 → F (c • x) = F x)
    {x : V3} (hs : ContDiffAt ℝ (⊤ : ℕ∞) F x) (h1 : x ⬝ᵥ x = 1)
    (hk : ∀ v, fderiv ℝ F x v = 0 → ∃ c : ℝ, v = c • x) :
    ∃ U ∈ nhds x, Set.InjOn (tube F) U ∧ ∀ y ∈ U, Filter.map (tube F) (nhds y) = nhds (tube F y) := by
  have hx : x ≠ 0 := by rintro rfl; simp at h1
  have h0 : fderiv ℝ F x x = 0 := fd_self F hc hx (hs.differentiableAt (by simp))
  let D : V3 →ₗ[ℝ] V3 := (fderiv ℝ F x).toLinearMap
  have hn : nF F x ≠ 0 := nrm_ne D x hx h0 hk
  have hdot : ∀ v, nF F x ⬝ᵥ fderiv ℝ F x v = 0 := by
    intro v
    have h2 := lin3 D v
    have h3 := nrm_dot x (D (e3 0)) (D (e3 1)) (D (e3 2)) v
    rw [← h2, det3_zero D x hx h0, mul_zero] at h3
    exact h3
  have hinj : Function.Injective (fderiv ℝ (tube F) x).toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h2 : fderiv ℝ F x v + (2 * (x ⬝ᵥ v)) • nF F x = 0 := (tube_fderiv F hs h1 v).symm.trans hv
    have h3 := congrArg (fun w => nF F x ⬝ᵥ w) h2
    simp only [dotProduct_add, hdot, dotProduct_smul, zero_add, dotProduct_zero, smul_eq_mul] at h3
    have h4 : x ⬝ᵥ v = 0 := by
      rcases mul_eq_zero.1 h3 with h | h
      · linarith
      · exact absurd h (dp_pos hn).ne'
    rw [h4, mul_zero, zero_smul, add_zero] at h2
    obtain ⟨c, rfl⟩ := hk v h2
    rw [dotProduct_smul, h1, smul_eq_mul, mul_one] at h4
    rw [h4, zero_smul]
  let L : V3 ≃L[ℝ] V3 := (LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv
  have hL : HasFDerivAt (tube F) (L : V3 →L[ℝ] V3) x := by
    have : (L : V3 →L[ℝ] V3) = fderiv ℝ (tube F) x := by
      ext v; rfl
    rw [this]
    exact ((tube_smooth F hs).2.differentiableAt (by simp)).hasFDerivAt
  have hsm := (tube_smooth F hs).2
  let e := hsm.toOpenPartialHomeomorph (tube F) hL (by simp)
  have he : (e : V3 → V3) = tube F := hsm.toOpenPartialHomeomorph_coe hL (by simp)
  refine ⟨e.source, e.open_source.mem_nhds (hsm.mem_toOpenPartialHomeomorph_source hL (by simp)),
    ?_, ?_⟩
  · have := e.injOn
    rwa [he] at this
  · intro y hy
    have := e.map_nhds_eq hy
    rwa [he] at this

/-! ### The projective plane does not embed in space -/

/-- shells around the unit sphere -/
def shell (ε : ℝ) : Set V3 := {x | (1 + ε)⁻¹ ≤ x ⬝ᵥ x ∧ x ⬝ᵥ x ≤ 1 + ε}

lemma shell_ne {ε : ℝ} (hε : 0 < ε) {x : V3} (hx : x ∈ shell ε) : x ≠ 0 := by
  rintro rfl
  have h1 := hx.1
  rw [zero_dotProduct] at h1
  have : 0 < (1 + ε)⁻¹ := by positivity
  linarith

lemma shell_compact {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : IsCompact (shell ε) := by
  have hdc : Continuous fun x : V3 => x ⬝ᵥ x := continuous_id.dotProduct continuous_id
  refine Metric.isCompact_of_isClosed_isBounded
    ((isClosed_le continuous_const hdc).inter (isClosed_le hdc continuous_const)) ?_
  refine (Metric.isBounded_closedBall (x := (0 : V3)) (r := 2)).subset ?_
  intro w hw
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  have h1 : w i * w i ≤ w ⬝ᵥ w :=
    Finset.single_le_sum (f := fun i => w i * w i) (fun j _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  have h2 := hw.2
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith

/-- a map on the image of a compact set is continuous if its pullback is -/
lemma cont_image {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    [TopologicalSpace Z] {K : Set X} (hK : IsCompact K) {G : X → Y} (hG : ContinuousOn G K)
    {c : Y → Z} (hc : ContinuousOn (fun x => c (G x)) K) : ContinuousOn c (G '' K) := by
  rw [continuousOn_iff_isClosed]
  intro t ht
  obtain ⟨u, hu, hu'⟩ := (continuousOn_iff_isClosed.1 hc) t ht
  refine ⟨G '' (K ∩ u), ((hK.inter_right hu).image_of_continuousOn
    (hG.mono Set.inter_subset_left)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨h1, x, hx, rfl⟩
    refine ⟨⟨x, ⟨hx, ?_⟩, rfl⟩, ⟨x, hx, rfl⟩⟩
    have : x ∈ (fun x => c (G x)) ⁻¹' t ∩ K := ⟨h1, hx⟩
    rw [hu'] at this
    exact this.1
  · rintro ⟨⟨x, ⟨hx, hxu⟩, rfl⟩, h2⟩
    have : x ∈ u ∩ K := ⟨hxu, hx⟩
    rw [← hu'] at this
    exact ⟨this.1, h2⟩

/-- uniform size of the tube -/
lemma exists_tube (F : V3 → V3) (hc : ∀ x, x ≠ 0 → ∀ c : ℝ, c ≠ 0 → F (c • x) = F x)
    (hs : ∀ x, x ≠ 0 → ContDiffAt ℝ (⊤ : ℕ∞) F x)
    (hi : ∀ x y, x ≠ 0 → y ≠ 0 → F x = F y → ∃ c : ℝ, y = c • x)
    (hk : ∀ x, x ≠ 0 → ∀ v, fderiv ℝ F x v = 0 → ∃ c : ℝ, v = c • x) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      (∀ x ∈ shell ε, Filter.map (tube F) (nhds x) = nhds (tube F x)) ∧
      ∀ x ∈ shell ε, ∀ y ∈ shell ε, tube F x = tube F y → y = x ∨ y = inv3 x := by
  let W : Set (V3 × V3) := {p | Filter.map (tube F) (nhds p.1) = nhds (tube F p.1) ∧
    (tube F p.1 = tube F p.2 → p.2 = p.1 ∨ p.2 = inv3 p.1)}
  have hW : ∀ x y : V3, x ⬝ᵥ x = 1 → y ⬝ᵥ y = 1 → W ∈ nhds (x, y) := by
    intro x y hx hy
    have hx0 : x ≠ 0 := by rintro rfl; simp at hx
    have hy0 : y ≠ 0 := by rintro rfl; simp at hy
    obtain ⟨U, hU, hUi, hUo⟩ := tube_local F hc (hs x hx0) hx (hk x hx0)
    by_cases h1 : F x = F y
    · obtain ⟨c, hcy⟩ := hi x y hx0 hy0 h1
      have hc2 : c * c = 1 := by
        rw [hcy, smul_dotProduct, dotProduct_smul, hx] at hy
        simpa using hy
      rcases mul_self_eq_one_iff.1 hc2 with h2 | h2
      · have hyx : y = x := by rw [hcy, h2, one_smul]
        subst hyx
        filter_upwards [prod_mem_nhds hU hU] with p hp
        exact ⟨hUo _ hp.1, fun h => Or.inl (hUi hp.1 hp.2 h).symm⟩
      · have hyx : inv3 y = x := by
          rw [inv3, hy, hcy, h2, smul_smul]; simp
        have hU2 : inv3 ⁻¹' U ∩ {z | z ≠ 0} ∈ nhds y :=
          Filter.inter_mem ((inv3_cont hy0) (by rw [hyx]; exact hU)) (isOpen_ne.mem_nhds hy0)
        filter_upwards [prod_mem_nhds hU hU2] with p hp
        refine ⟨hUo _ hp.1, fun h => Or.inr ?_⟩
        have h3 : tube F p.1 = tube F (inv3 p.2) := by rw [tube_inv F hc hp.2.2, h]
        rw [hUi hp.1 hp.2.1 h3, inv3_inv3 hp.2.2]
    · have e : ∀ z : V3, z ⬝ᵥ z = 1 → tube F z = F z := fun z hz => by simp [tube, hz]
      have ct : ∀ z, z ≠ 0 → ContinuousAt (tube F) z := fun z hz =>
        (tube_smooth F (hs z hz)).2.continuousAt
      have h2 : ∀ᶠ p : V3 × V3 in nhds (x, y), tube F p.1 ≠ tube F p.2 := by
        have a1 : ContinuousAt (fun p : V3 × V3 => tube F p.1) (x, y) :=
          ContinuousAt.comp (x := (x, y)) (g := tube F) (f := Prod.fst) (ct x hx0) continuousAt_fst
        have a2 : ContinuousAt (fun p : V3 × V3 => tube F p.2) (x, y) :=
          ContinuousAt.comp (x := (x, y)) (g := tube F) (f := Prod.snd) (ct y hy0) continuousAt_snd
        have a3 := (a1.sub a2).eventually_ne (y := 0) (by
          change tube F x - tube F y ≠ 0
          rw [e x hx, e y hy]
          exact sub_ne_zero.2 h1)
        filter_upwards [a3] with p hp using sub_ne_zero.1 hp
      filter_upwards [h2, continuousAt_fst.preimage_mem_nhds hU] with p hp hp'
      exact ⟨hUo _ hp', fun h => absurd h hp⟩
  have hdc : Continuous fun x : V3 => x ⬝ᵥ x := continuous_id.dotProduct continuous_id
  let K : Set (V3 × V3) := (shell 1 ×ˢ shell 1) \ interior W
  have hK : IsCompact K :=
    ((shell_compact one_pos le_rfl).prod (shell_compact one_pos le_rfl)).diff isOpen_interior
  let m : V3 × V3 → ℝ := fun p => max |p.1 ⬝ᵥ p.1 - 1| |p.2 ⬝ᵥ p.2 - 1|
  have hm : Continuous m :=
    ((hdc.comp continuous_fst).sub continuous_const).abs.max
      ((hdc.comp continuous_snd).sub continuous_const).abs
  have hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ K, δ ≤ m p := by
    rcases K.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn h hm.continuousOn
      refine ⟨m p, ?_, fun q hq => hmin hq⟩
      by_contra hneg
      have h0 : m p ≤ 0 := not_lt.1 hneg
      have a1 : |p.1 ⬝ᵥ p.1 - 1| ≤ 0 := (le_max_left _ _).trans h0
      have a2 : |p.2 ⬝ᵥ p.2 - 1| ≤ 0 := (le_max_right _ _).trans h0
      have b1 := abs_nonpos_iff.1 a1
      have b2 := abs_nonpos_iff.1 a2
      exact hp.2 (mem_interior_iff_mem_nhds.2 (hW p.1 p.2 (by linarith) (by linarith)))
  obtain ⟨δ, hδ0, hδ⟩ := hδ
  let ε : ℝ := min (δ / 2) 1
  have hε0 : 0 < ε := lt_min (by linarith) one_pos
  have hε1 : ε ≤ 1 := min_le_right _ _
  have hε2 : ε < δ := (min_le_left _ _).trans_lt (by linarith)
  have hsub : ∀ x ∈ shell ε, x ∈ shell 1 ∧ |x ⬝ᵥ x - 1| < δ := by
    intro x hx
    have h1 : (1 + 1 : ℝ)⁻¹ ≤ (1 + ε)⁻¹ := inv_anti₀ (by linarith) (by linarith)
    have h2 : 1 - ε ≤ (1 + ε)⁻¹ := by
      rw [← one_div, le_div_iff₀ (by linarith)]
      nlinarith
    refine ⟨⟨h1.trans hx.1, hx.2.trans (by linarith)⟩, ?_⟩
    have := hx.1
    have := hx.2
    rw [abs_lt]
    constructor <;> linarith
  have hfin : ∀ x ∈ shell ε, ∀ y ∈ shell ε, (x, y) ∈ W := by
    intro x hx y hy
    by_contra h
    have h1 : (x, y) ∈ K := ⟨⟨(hsub x hx).1, (hsub y hy).1⟩, fun h' => h (interior_subset h')⟩
    exact absurd (hδ _ h1) (not_le.2 (max_lt (hsub x hx).2 (hsub y hy).2))
  exact ⟨ε, hε0, hε1, fun x hx => (hfin x hx x hx).1, fun x hx y hy => (hfin x hx y hy).2⟩

/-- the vector in ℝ⁴ attached to a point of the tube -/
noncomputable def ww (ε : ℝ) (x : V3) : Fin 4 → ℝ :=
  let b := (1 + ε - x ⬝ᵥ x) * (1 + ε - (x ⬝ᵥ x)⁻¹)
  ![b * x 0, b * x 1, b * x 2, x ⬝ᵥ x - 1]

lemma ww_inv (ε : ℝ) {x : V3} (hx : x ≠ 0) : ww ε (inv3 x) = (-(x ⬝ᵥ x)⁻¹) • ww ε x := by
  have h := (dp_pos hx).ne'
  have e : ∀ i, inv3 x i = -(x ⬝ᵥ x)⁻¹ * x i := fun i => rfl
  ext i
  simp only [ww, inv3_dot hx, e, inv_inv]
  fin_cases i <;> simp <;> field_simp <;> ring

lemma ww_ne {ε : ℝ} (hε : 0 < ε) {x : V3} (hx : x ≠ 0) : ww ε x ≠ 0 := by
  intro h
  have h3 := congrFun h 3
  simp only [ww, Matrix.cons_val, Pi.zero_apply] at h3
  have h4 : x ⬝ᵥ x = 1 := by linarith
  apply hx
  ext i
  have hi : ε * ε * x i = 0 := by
    fin_cases i
    · have := congrFun h 0
      simpa [ww, h4] using this
    · have := congrFun h 1
      simpa [ww, h4] using this
    · have := congrFun h 2
      simpa [ww, h4] using this
  have : ε * ε ≠ 0 := by positivity
  simpa [this] using hi

lemma ww_cont (ε : ℝ) {x : V3} (hx : x ≠ 0) : ContinuousAt (ww ε) x := by
  have hd : ContinuousAt (fun x : V3 => x ⬝ᵥ x) x :=
    (continuous_id.dotProduct continuous_id).continuousAt
  have hb : ContinuousAt (fun x : V3 => (1 + ε - x ⬝ᵥ x) * (1 + ε - (x ⬝ᵥ x)⁻¹)) x :=
    (continuousAt_const.sub hd).mul (continuousAt_const.sub (hd.inv₀ (dp_pos hx).ne'))
  refine continuousAt_pi.2 fun i => ?_
  fin_cases i
  · exact hb.mul (continuous_apply 0).continuousAt
  · exact hb.mul (continuous_apply 1).continuousAt
  · exact hb.mul (continuous_apply 2).continuousAt
  · exact hd.sub continuousAt_const

lemma no_embed (F : V3 → V3) (hc : ∀ x, x ≠ 0 → ∀ c : ℝ, c ≠ 0 → F (c • x) = F x)
    (hs : ∀ x, x ≠ 0 → ContDiffAt ℝ (⊤ : ℕ∞) F x)
    (hi : ∀ x y, x ≠ 0 → y ≠ 0 → F x = F y → ∃ c : ℝ, y = c • x)
    (hk : ∀ x, x ≠ 0 → ∀ v, fderiv ℝ F x v = 0 → ∃ c : ℝ, v = c • x) : False := by
  obtain ⟨ε, hε, hε1, hopen, hinj⟩ := exists_tube F hc hs hi hk
  have hdc : Continuous fun x : V3 => x ⬝ᵥ x := continuous_id.dotProduct continuous_id
  let north : Fin 4 → ℝ := ![0, 0, 0, 1]
  have hnorth : north ≠ 0 := by
    intro h
    have := congrFun h 3
    simp [north] at this
  classical
  let c : V3 → Matrix (Fin 4) (Fin 4) ℝ := fun p =>
    if h : ∃ x ∈ shell ε, tube F x = p then Pr (ww ε h.choose) else Pr north
  have hcG : ∀ x ∈ shell ε, c (tube F x) = Pr (ww ε x) := by
    intro x hx
    have hex : ∃ y ∈ shell ε, tube F y = tube F x := ⟨x, hx, rfl⟩
    have h1 : c (tube F x) = Pr (ww ε hex.choose) := dif_pos hex
    rw [h1]
    have h2 := hex.choose_spec
    have hx0 := shell_ne hε hx
    rcases hinj x hx _ h2.1 h2.2.symm with h | h
    · rw [h]
    · rw [h, ww_inv ε hx0, Pr_smul _ (neg_ne_zero.2 (inv_ne_zero (dp_pos hx0).ne'))]
  have hcout : ∀ p, p ∉ tube F '' {x | (1 + ε)⁻¹ < x ⬝ᵥ x ∧ x ⬝ᵥ x < 1 + ε} → c p = Pr north := by
    intro p hp
    by_cases hex : ∃ y ∈ shell ε, tube F y = p
    · obtain ⟨x, hx, rfl⟩ := hex
      rw [hcG x hx]
      have hx0 := shell_ne hε hx
      have h1 : ¬ ((1 + ε)⁻¹ < x ⬝ᵥ x ∧ x ⬝ᵥ x < 1 + ε) := fun h => hp ⟨x, h, rfl⟩
      have h2 : x ⬝ᵥ x = (1 + ε)⁻¹ ∨ x ⬝ᵥ x = 1 + ε := by
        by_contra h3
        rw [not_or] at h3
        exact h1 ⟨lt_of_le_of_ne hx.1 (Ne.symm h3.1), lt_of_le_of_ne hx.2 h3.2⟩
      have h3 : (1 + ε - x ⬝ᵥ x) * (1 + ε - (x ⬝ᵥ x)⁻¹) = 0 := by
        rcases h2 with h | h <;> rw [h] <;> simp
      have h4 : x ⬝ᵥ x - 1 ≠ 0 := by
        intro h5
        have h6 : x ⬝ᵥ x = 1 := by linarith
        rw [h6] at h3
        have : ε * ε = 0 := by simpa using h3
        nlinarith
      have h5 : ww ε x = (x ⬝ᵥ x - 1) • north := by
        ext i
        fin_cases i <;> simp [ww, h3, north]
      rw [h5, Pr_smul _ h4]
    · exact dif_neg hex
  have hO : IsOpen (tube F '' {x | (1 + ε)⁻¹ < x ⬝ᵥ x ∧ x ⬝ᵥ x < 1 + ε}) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, hx, rfl⟩
    rw [← hopen x ⟨hx.1.le, hx.2.le⟩]
    exact Filter.image_mem_map (((isOpen_lt continuous_const hdc).inter
      (isOpen_lt hdc continuous_const)).mem_nhds hx)
  have hKc := shell_compact hε hε1
  have hGc : ContinuousOn (tube F) (shell ε) := fun x hx =>
    (tube_smooth F (hs x (shell_ne hε hx))).2.continuousAt.continuousWithinAt
  have hc1 : ContinuousOn c (tube F '' shell ε) := by
    refine cont_image hKc hGc ?_
    refine ContinuousOn.congr (f := fun x => Pr (ww ε x)) ?_ hcG
    intro x hx
    have hx0 := shell_ne hε hx
    exact (ContinuousAt.comp (f := ww ε) (Pr_cont (ww_ne hε hx0))
      (ww_cont ε hx0)).continuousWithinAt
  have hc2 : ContinuousOn c (tube F '' {x | (1 + ε)⁻¹ < x ⬝ᵥ x ∧ x ⬝ᵥ x < 1 + ε})ᶜ :=
    ContinuousOn.congr continuousOn_const hcout
  have hcc : Continuous c := by
    rw [← continuousOn_univ]
    have h1 := hc1.union_of_isClosed hc2 (hKc.image_of_continuousOn hGc).isClosed hO.isClosed_compl
    refine h1.mono fun p _ => ?_
    by_cases hp : p ∈ tube F '' {x | (1 + ε)⁻¹ < x ⬝ᵥ x ∧ x ⬝ᵥ x < 1 + ε}
    · obtain ⟨x, hx, rfl⟩ := hp
      exact Or.inl ⟨x, ⟨hx.1.le, hx.2.le⟩, rfl⟩
    · exact Or.inr hp
  have hline : ∀ p, ∃ w : Fin 4 → ℝ, w ≠ 0 ∧ c p = Pr w := by
    intro p
    by_cases hex : ∃ y ∈ shell ε, tube F y = p
    · obtain ⟨x, hx, rfl⟩ := hex
      exact ⟨_, ww_ne hε (shell_ne hε hx), hcG x hx⟩
    · exact ⟨north, hnorth, dif_neg hex⟩
  obtain ⟨g, hgc, hg⟩ := line_lift c hcc hline
  -- restriction to the unit sphere
  have hsph : ∀ x : V3, x ⬝ᵥ x = 1 → x ∈ shell ε := fun x hx => by
    refine ⟨?_, by rw [hx]; linarith⟩
    rw [hx]; exact inv_le_one_of_one_le₀ (by linarith)
  have hcu : ∀ t, cc t ⬝ᵥ cc t = 1 := by
    intro t
    have := Real.sin_sq_add_cos_sq t
    simp only [cc, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    linarith
  let s : ℝ → ℝ := fun t => g (F (cc t)) 0 * cc t 0 + g (F (cc t)) 1 * cc t 1
  have hsne : ∀ t, s t ≠ 0 := by
    intro t
    have h1 : tube F (cc t) = F (cc t) := by simp [tube, hcu t]
    have h2 := hcG _ (hsph _ (hcu t))
    rw [h1, (hg _).2] at h2
    have hgn : g (F (cc t)) ≠ 0 := by
      intro h; have := (hg (F (cc t))).1; rw [h] at this; simp at this
    obtain ⟨b, hb, hb'⟩ := Pr_inj (ww_ne hε (cc_ne t)) hgn h2.symm
    have h3 : s t = b * (ε * ε) := by
      have := Real.sin_sq_add_cos_sq t
      have e0 : g (F (cc t)) 0 = b * (ε * ε) * Real.cos t := by
        rw [hb']
        change b * ((1 + ε - cc t ⬝ᵥ cc t) * (1 + ε - (cc t ⬝ᵥ cc t)⁻¹) * Real.cos t) = _
        rw [hcu t, inv_one]
        ring
      have e1 : g (F (cc t)) 1 = b * (ε * ε) * Real.sin t := by
        rw [hb']
        change b * ((1 + ε - cc t ⬝ᵥ cc t) * (1 + ε - (cc t ⬝ᵥ cc t)⁻¹) * Real.sin t) = _
        rw [hcu t, inv_one]
        ring
      change g (F (cc t)) 0 * Real.cos t + g (F (cc t)) 1 * Real.sin t = _
      rw [e0, e1]
      linear_combination (b * (ε * ε)) * this
    rw [h3]
    exact mul_ne_zero hb (by positivity)
  have hFc : Continuous fun t => F (cc t) := continuous_iff_continuousAt.2 fun t =>
    ContinuousAt.comp (f := cc) (hs _ (cc_ne t)).continuousAt cc_cont.continuousAt
  have hsc : Continuous s := by
    have h1 := hgc.comp hFc
    exact (((continuous_apply 0).comp h1).mul ((continuous_apply 0).comp cc_cont)).add
      (((continuous_apply 1).comp h1).mul ((continuous_apply 1).comp cc_cont))
  have hneg : s Real.pi = - s 0 := by
    have h1 : F (cc Real.pi) = F (cc 0) := by rw [cc_pi, hc _ (cc_ne 0) _ (by norm_num)]
    simp only [s, h1]
    rw [cc_pi]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rcases lt_or_gt_of_ne (hsne 0) with h | h
  · obtain ⟨t, _, ht⟩ := intermediate_value_Icc Real.pi_pos.le hsc.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (s 0) (s Real.pi) from ⟨h.le, by rw [hneg]; linarith⟩)
    exact hsne t ht
  · obtain ⟨t, _, ht⟩ := intermediate_value_Icc' Real.pi_pos.le hsc.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (s Real.pi) (s 0) from ⟨by rw [hneg]; linarith, h.le⟩)
    exact hsne t ht

/-! ### Topology of the projective plane -/

section posit
variable {k : ℕ}

/-- a function of vectors that only depends on the line -/
def Hmg {β : Type*} (φ : (Fin 3 → ℝ) → β) : Prop := ∀ x, x ≠ 0 → ∀ c : ℝ, c ≠ 0 → φ (c • x) = φ x

/-- the induced map on the projective plane -/
def desc {β : Type*} (φ : (Fin 3 → ℝ) → β) (h : Hmg φ) : RP2 → β :=
  Quotient.lift (fun x : Vec => φ x) (by
    rintro x y ⟨c, hc, hy⟩
    change φ x = φ y
    rw [hy, h x x.2 c hc])

lemma onVec_desc (φ : (Fin 3 → ℝ) → (Fin k → ℝ)) (h : Hmg φ) {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    onVec (desc φ h) x = φ x := by
  rw [onVec, dif_pos hx]; rfl

lemma onVec_ev (φ : (Fin 3 → ℝ) → (Fin k → ℝ)) (h : Hmg φ) {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    onVec (desc φ h) =ᶠ[nhds x] φ := by
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy using onVec_desc φ h hy

lemma Pr_hmg : Hmg (Pr : (Fin 3 → ℝ) → _) := fun x _ _ hc => Pr_smul x hc

lemma mk_cont : Continuous (Quotient.mk lineSetoid : Vec → RP2) := continuous_quot_mk

lemma mk_quot : Topology.IsQuotientMap (Quotient.mk lineSetoid : Vec → RP2) :=
  isQuotientMap_quot_mk

instance : CompactSpace RP2 := by
  let q : USph 3 → RP2 := fun w => Quotient.mk lineSetoid ⟨w, w.ne⟩
  have hq : Continuous q := mk_cont.comp (Continuous.subtype_mk continuous_subtype_val _)
  have hs : Function.Surjective q := by
    intro p
    obtain ⟨x, rfl⟩ := Quotient.exists_rep p
    have hp := dp_pos x.2
    refine ⟨⟨(Real.sqrt ((x : Fin 3 → ℝ) ⬝ᵥ x))⁻¹ • (x : Fin 3 → ℝ), ?_⟩, ?_⟩
    · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
        Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne']
    · refine Quotient.sound ⟨Real.sqrt ((x : Fin 3 → ℝ) ⬝ᵥ x), (Real.sqrt_pos.2 hp).ne', ?_⟩
      change (x : Fin 3 → ℝ) = _ • (_ • (x : Fin 3 → ℝ))
      rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 hp).ne', one_smul]
  have := isCompact_range hq
  rw [hs.range_eq] at this
  exact isCompact_univ_iff.1 this

lemma ver_emb : Topology.IsEmbedding (desc _ Pr_hmg) := by
  have hc : Continuous (desc _ Pr_hmg) := by
    refine mk_quot.continuous_iff.2 (continuous_iff_continuousAt.2 fun x => ?_)
    exact ContinuousAt.comp (f := (Subtype.val : Vec → Fin 3 → ℝ)) (Pr_cont x.2)
      continuous_subtype_val.continuousAt
  refine (hc.isClosedEmbedding ?_).isEmbedding
  intro p q
  refine Quotient.inductionOn₂ p q fun x y h => ?_
  obtain ⟨c, hc, h'⟩ := Pr_inj x.2 y.2 h
  exact Quotient.sound ⟨c, hc, h'⟩

instance : T2Space RP2 := ver_emb.t2Space

/-- criterion for a smooth embedding -/
lemma emb_of (U : Set RP2) (hU : IsOpen U) (φ : (Fin 3 → ℝ) → (Fin k → ℝ)) (hφ : Hmg φ)
    (h : (Fin k → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (H : ∀ (x : Fin 3 → ℝ) (hx : x ≠ 0), pt x hx ∈ U →
      h (φ x) = Pr x ∧ ContinuousAt h (φ x) ∧ ContDiffAt ℝ (⊤ : ℕ∞) φ x ∧
      ∀ v, fderiv ℝ φ x v = 0 → ∃ c : ℝ, v = c • x) :
    IsSmoothEmbeddingOn U (desc φ hφ) := by
  refine ⟨?_, ?_⟩
  · have hcon : ContinuousOn (desc φ hφ) U := by
      refine (mk_quot.continuousOn_isOpen_iff hU).2 fun x hx => ?_
      exact (ContinuousAt.comp (f := (Subtype.val : Vec → Fin 3 → ℝ))
        (H x x.2 hx).2.2.1.continuousAt continuous_subtype_val.continuousAt).continuousWithinAt
    have hv : Topology.IsEmbedding (fun p : U => desc _ Pr_hmg (p : RP2)) :=
      ver_emb.comp Topology.IsEmbedding.subtypeVal
    have hh : ∀ p : U, h (desc φ hφ p) = desc _ Pr_hmg (p : RP2) ∧
        ContinuousAt h (desc φ hφ p) := by
      rintro ⟨p, hp⟩
      obtain ⟨x, rfl⟩ := Quotient.exists_rep p
      exact ⟨(H x x.2 hp).1, (H x x.2 hp).2.1⟩
    refine ⟨Topology.isInducing_iff_nhds.2 fun p => le_antisymm ?_ ?_, ?_⟩
    · exact Filter.map_le_iff_le_comap.1 (hcon.domRestrict.continuousAt (x := p))
    · rw [hv.isInducing.nhds_eq_comap p]
      have e : (fun p : U => desc _ Pr_hmg (p : RP2)) = h ∘ fun p : U => desc φ hφ p :=
        funext fun p => (hh p).1.symm
      rw [e, ← Filter.comap_comap]
      have h2 : Filter.Tendsto h (nhds (desc φ hφ p)) (nhds (desc _ Pr_hmg (p : RP2))) := by
        rw [← (hh p).1]; exact (hh p).2
      exact Filter.comap_mono (Filter.map_le_iff_le_comap.1 h2)
    · intro p q hpq
      apply hv.injective
      change desc _ Pr_hmg (p : RP2) = desc _ Pr_hmg (q : RP2)
      rw [← (hh p).1, ← (hh q).1]
      exact congrArg h hpq
  · intro x hx hxU
    have hev := onVec_ev φ hφ hx
    refine ⟨(H x hx hxU).2.2.1.congr_of_eventuallyEq hev, fun v hv => ?_⟩
    rw [hev.fderiv_eq] at hv
    exact (H x hx hxU).2.2.2 v hv

/-! ### Derivatives of quadratic quotients -/

lemma dq (x v : Fin 3 → ℝ) (hx : x ≠ 0) (i j : Fin 3) :
    HasDerivAt (fun t : ℝ => (x + t • v) i * (x + t • v) j / ((x + t • v) ⬝ᵥ (x + t • v)))
      (((v i * x j + x i * v j) * (x ⬝ᵥ x) - x i * x j * (2 * (x ⬝ᵥ v))) / (x ⬝ᵥ x) ^ 2) 0 := by
  have l : ∀ i, HasDerivAt (fun t : ℝ => (x + t • v) i) (v i) 0 := by
    intro i
    have := ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (x i)
    rw [one_mul] at this
    exact this
  have b3 : HasDerivAt (fun t : ℝ => (x + t • v) ⬝ᵥ (x + t • v)) (2 * (x ⬝ᵥ v)) 0 := by
    have e : (fun t : ℝ => (x + t • v) ⬝ᵥ (x + t • v)) =
        fun t => (x + t • v) 0 * (x + t • v) 0 + (x + t • v) 1 * (x + t • v) 1 +
          (x + t • v) 2 * (x + t • v) 2 := by
      ext t; simp only [dotProduct, Fin.sum_univ_three]
    rw [e]
    refine ((((l 0).mul (l 0)).add ((l 1).mul (l 1))).add ((l 2).mul (l 2))).congr_deriv ?_
    simp [dotProduct, Fin.sum_univ_three]
    ring
  have h0 : (x + (0 : ℝ) • v) ⬝ᵥ (x + (0 : ℝ) • v) ≠ 0 := by
    simpa using (dp_pos hx).ne'
  refine (((l i).mul (l j)).div b3 h0).congr_deriv ?_
  simp

lemma line_deriv {m : ℕ} (φ : (Fin 3 → ℝ) → (Fin m → ℝ)) (x v : Fin 3 → ℝ)
    (hd : DifferentiableAt ℝ φ x) (i : Fin m) :
    HasDerivAt (fun t : ℝ => φ (x + t • v) i) (fderiv ℝ φ x v i) 0 := by
  have l : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    rw [one_smul] at this
    exact this
  have hx0 : x + (0 : ℝ) • v = x := by simp
  have : HasFDerivAt φ (fderiv ℝ φ x) (x + (0 : ℝ) • v) := by rw [hx0]; exact hd.hasFDerivAt
  exact hasDerivAt_pi.1 (HasFDerivAt.comp_hasDerivAt (l := φ) (0 : ℝ) this l) i

/-! ### The embedding in dimension four -/

noncomputable def f4 (x : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![x 0 * x 1 / (x ⬝ᵥ x), x 0 * x 2 / (x ⬝ᵥ x), x 1 * x 1 / (x ⬝ᵥ x) - x 2 * x 2 / (x ⬝ᵥ x),
    x 1 * x 2 / (x ⬝ᵥ x)]

noncomputable def h4 (y : Fin 4 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let s := Real.sqrt (y 2 * y 2 + 4 * (y 3 * y 3))
  !![1 - s, y 0, y 1; y 0, (s + y 2) / 2, y 3; y 1, y 3, (s - y 2) / 2]

lemma dp3 (x : Fin 3 → ℝ) : x ⬝ᵥ x = x 0 * x 0 + x 1 * x 1 + x 2 * x 2 := by
  simp [dotProduct, Fin.sum_univ_three]

lemma Pr_apply (x : Fin 3 → ℝ) (i j : Fin 3) : Pr x i j = x i * x j / (x ⬝ᵥ x) := by
  simp [Pr, Matrix.vecMulVec_apply]; ring

lemma quo_hmg (i j : Fin 3) : Hmg fun x : Fin 3 → ℝ => x i * x j / (x ⬝ᵥ x) := by
  intro x hx c hc
  have := congrFun (congrFun (Pr_smul x hc) i) j
  rwa [Pr_apply, Pr_apply] at this

lemma quo_smooth {x : Fin 3 → ℝ} (hx : x ≠ 0) (i j : Fin 3) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun x : Fin 3 → ℝ => x i * x j / (x ⬝ᵥ x)) x := by
  have h3 : ∀ j, ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Fin 3 → ℝ => y j) x :=
    fun j => contDiffAt_pi.1 contDiffAt_id j
  have h5 : (fun y : Fin 3 → ℝ => y ⬝ᵥ y) = fun y => y 0 * y 0 + y 1 * y 1 + y 2 * y 2 :=
    funext dp3
  have h6 : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Fin 3 → ℝ => y ⬝ᵥ y) x := by
    rw [h5]
    exact (((h3 0).mul (h3 0)).add ((h3 1).mul (h3 1))).add ((h3 2).mul (h3 2))
  exact ((h3 i).mul (h3 j)).div h6 (dp_pos hx).ne'

lemma f4_hmg : Hmg f4 := by
  intro x hx c hc
  have q := fun i j => quo_hmg i j x hx c hc
  simp only at q
  simp only [f4, q]

lemma embeds4 : Embeds Set.univ 4 := by
  refine ⟨_, emb_of Set.univ isOpen_univ f4 f4_hmg h4 fun x hx _ => ?_⟩
  have hp := dp_pos hx
  have hsm : ContDiffAt ℝ (⊤ : ℕ∞) f4 x := by
    refine contDiffAt_pi.2 fun i => ?_
    fin_cases i
    · exact quo_smooth hx 0 1
    · exact quo_smooth hx 0 2
    · exact (quo_smooth hx 1 1).sub (quo_smooth hx 2 2)
    · exact quo_smooth hx 1 2
  refine ⟨?_, ?_, hsm, ?_⟩
  · have hs : Real.sqrt (f4 x 2 * f4 x 2 + 4 * (f4 x 3 * f4 x 3)) =
        (x 1 * x 1 + x 2 * x 2) / (x ⬝ᵥ x) := by
      have e : f4 x 2 * f4 x 2 + 4 * (f4 x 3 * f4 x 3) =
          ((x 1 * x 1 + x 2 * x 2) / (x ⬝ᵥ x)) ^ 2 := by
        simp only [f4, Matrix.cons_val]
        field_simp
        ring
      rw [e, Real.sqrt_sq]
      exact div_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) hp.le
    ext i j
    rw [Pr_apply]
    simp only [h4, hs]
    have hQ := dp3 x
    have hp' := hp.ne'
    fin_cases i <;> fin_cases j <;>
      simp only [f4, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> field_simp <;>
      first | rfl | (rw [hQ]; ring) | ring
  · refine Continuous.continuousAt ?_
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp only [h4, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> fun_prop
  · intro v hv
    have L := line_deriv f4 x v (hsm.differentiableAt (by simp))
    have hQ := hp.ne'
    have E : ∀ {a : ℝ}, a / (x ⬝ᵥ x) ^ 2 = 0 → a = 0 := fun h => by
      rcases div_eq_zero_iff.1 h with h | h
      · exact h
      · exact absurd h (pow_ne_zero 2 hQ)
    have a0 := E ((dq x v hx 0 1).unique ((L 0).congr_deriv (by rw [hv]; rfl)))
    have a1 := E ((dq x v hx 0 2).unique ((L 1).congr_deriv (by rw [hv]; rfl)))
    have a3 := E ((dq x v hx 1 2).unique ((L 3).congr_deriv (by rw [hv]; rfl)))
    have a2' := ((dq x v hx 1 1).sub (dq x v hx 2 2)).unique ((L 2).congr_deriv (g' := 0) (by rw [hv]; rfl))
    rw [← sub_div] at a2'
    have a2 := E a2'
    set Q := x ⬝ᵥ x with hQd
    set P := x ⬝ᵥ v with hPd
    have hP : P = x 0 * v 0 + x 1 * v 1 + x 2 * v 2 := by
      rw [hPd]; simp [dotProduct, Fin.sum_univ_three]
    have hQ3 : Q = x 0 * x 0 + x 1 * x 1 + x 2 * x 2 := dp3 x
    -- w = Q v - P x is orthogonal to x and killed by the polar forms
    obtain ⟨w, hw⟩ : ∃ w : Fin 3 → ℝ, ∀ i, w i = Q * v i - P * x i := ⟨_, fun i => rfl⟩
    have b0 : w 0 * x 1 + x 0 * w 1 = 0 := by rw [hw, hw]; linear_combination a0
    have b1 : w 0 * x 2 + x 0 * w 2 = 0 := by rw [hw, hw]; linear_combination a1
    have b3 : w 1 * x 2 + x 1 * w 2 = 0 := by rw [hw, hw]; linear_combination a3
    have b2 : x 1 * w 1 - x 2 * w 2 = 0 := by rw [hw, hw]; linear_combination (1 / 2) * a2
    have b4 : x 0 * w 0 + x 1 * w 1 + x 2 * w 2 = 0 := by
      rw [hw, hw, hw]; linear_combination (-Q) * hP + P * hQ3
    have c1 : (x 1 * x 1 + x 2 * x 2) * w 1 = 0 := by linear_combination x 1 * b2 + x 2 * b3
    have c2 : (x 1 * x 1 + x 2 * x 2) * w 2 = 0 := by linear_combination x 1 * b3 - x 2 * b2
    have hw0 : ∀ i, w i = 0 := by
      by_cases hz : x 1 * x 1 + x 2 * x 2 = 0
      · have z1 : x 1 = 0 := by nlinarith [mul_self_nonneg (x 1), mul_self_nonneg (x 2)]
        have z2 : x 2 = 0 := by nlinarith [mul_self_nonneg (x 1), mul_self_nonneg (x 2)]
        have z0 : x 0 ≠ 0 := by
          intro z0; apply hx; ext i; fin_cases i; exacts [z0, z1, z2]
        rw [z1] at b0 b4
        rw [z2] at b1 b4
        have d1 : w 1 = 0 := by simpa [z0] using b0
        have d2 : w 2 = 0 := by simpa [z0] using b1
        have d0 : w 0 = 0 := by simpa [z0] using b4
        intro i; fin_cases i; exacts [d0, d1, d2]
      · have d1 : w 1 = 0 := by simpa [hz] using c1
        have d2 : w 2 = 0 := by simpa [hz] using c2
        rw [d1] at b0
        rw [d2] at b1
        have d0 : w 0 = 0 := by
          by_contra h
          have e1 : x 1 = 0 := by simpa [h] using b0
          have e2 : x 2 = 0 := by simpa [h] using b1
          exact hz (by rw [e1, e2]; ring)
        intro i; fin_cases i; exacts [d0, d1, d2]
    refine ⟨P / Q, ?_⟩
    ext i
    have := hw0 i
    rw [hw] at this
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linarith

/-! ### The embedding of the punctured plane in dimension three -/

/-- squared distance to the removed axis -/
def rr (x : Fin 3 → ℝ) : ℝ := x 0 * x 0 + x 1 * x 1

noncomputable def f3 (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![Real.exp (x 0 * x 2 / rr x) * ((x 0 * x 0 - x 1 * x 1) / rr x),
    Real.exp (x 0 * x 2 / rr x) * (2 * (x 0 * x 1) / rr x), x 1 * x 2 / rr x]

/-- entries of the left inverse -/
noncomputable def h3 (y : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let r := Real.sqrt (y 0 * y 0 + y 1 * y 1)
  let u := Real.log r
  let d := 1 + u * u + y 2 * y 2
  !![(1 + y 0 / r) / 2 / d, y 1 / r / 2 / d, u / d;
     y 1 / r / 2 / d, (1 - y 0 / r) / 2 / d, y 2 / d;
     u / d, y 2 / d, (u * u + y 2 * y 2) / d]

lemma f3_hmg : Hmg f3 := by
  intro x hx c hc
  have q : ∀ a : ℝ, c * c * a / rr (c • x) = a / rr x := by
    intro a
    have : rr (c • x) = c * c * rr x := by simp [rr]; ring
    rw [this, mul_div_mul_left _ _ (mul_ne_zero hc hc)]
  simp only [f3, Pi.smul_apply, smul_eq_mul]
  rw [← q (x 0 * x 2), ← q (x 0 * x 0 - x 1 * x 1), ← q (2 * (x 0 * x 1)), ← q (x 1 * x 2)]
  ring_nf

lemma rr_pos {x : Fin 3 → ℝ} (h : ¬ (x 0 = 0 ∧ x 1 = 0)) : 0 < rr x := by
  rw [rr]
  rcases not_and_or.1 h with h | h
  · have := mul_self_pos.2 h
    nlinarith [mul_self_nonneg (x 1)]
  · have := mul_self_pos.2 h
    nlinarith [mul_self_nonneg (x 0)]

lemma f3_sqrt {x : Fin 3 → ℝ} (h : 0 < rr x) :
    Real.sqrt (f3 x 0 * f3 x 0 + f3 x 1 * f3 x 1) = Real.exp (x 0 * x 2 / rr x) := by
  have e : f3 x 0 * f3 x 0 + f3 x 1 * f3 x 1 = Real.exp (x 0 * x 2 / rr x) ^ 2 := by
    have h1 : ((x 0 * x 0 - x 1 * x 1) / rr x) ^ 2 + (2 * (x 0 * x 1) / rr x) ^ 2 = 1 := by
      have := h.ne'
      field_simp
      simp only [rr]
      ring
    simp only [f3, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination Real.exp (x 0 * x 2 / rr x) ^ 2 * h1
  rw [e, Real.sqrt_sq (Real.exp_pos _).le]

lemma f3_smooth {x : Fin 3 → ℝ} (h : 0 < rr x) : ContDiffAt ℝ (⊤ : ℕ∞) f3 x := by
  have h3 : ∀ j, ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Fin 3 → ℝ => y j) x :=
    fun j => contDiffAt_pi.1 contDiffAt_id j
  have h6 : ContDiffAt ℝ (⊤ : ℕ∞) rr x := ((h3 0).mul (h3 0)).add ((h3 1).mul (h3 1))
  have hu : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : Fin 3 → ℝ => Real.exp (x 0 * x 2 / rr x)) x :=
    (((h3 0).mul (h3 2)).div h6 h.ne').exp
  refine contDiffAt_pi.2 fun i => ?_
  fin_cases i
  · exact hu.mul ((((h3 0).mul (h3 0)).sub ((h3 1).mul (h3 1))).div h6 h.ne')
  · exact hu.mul ((contDiffAt_const.mul ((h3 0).mul (h3 1))).div h6 h.ne')
  · exact ((h3 1).mul (h3 2)).div h6 h.ne'

lemma h3_f3 {x : Fin 3 → ℝ} (h : 0 < rr x) : h3 (f3 x) = Pr x := by
  have hs := f3_sqrt h
  have he := (Real.exp_pos (x 0 * x 2 / rr x)).ne'
  have hr := h.ne'
  have hQ : x ⬝ᵥ x = rr x + x 2 * x 2 := by rw [dp3, rr]
  have hQ0 : 0 < rr x + x 2 * x 2 := by nlinarith [mul_self_nonneg (x 2)]
  have hd : 1 + x 0 * x 2 / rr x * (x 0 * x 2 / rr x) + f3 x 2 * f3 x 2 =
      (rr x + x 2 * x 2) / rr x := by
    simp only [f3, Matrix.cons_val]
    field_simp
    simp only [rr]
    ring
  have e0 : f3 x 0 / Real.exp (x 0 * x 2 / rr x) = (x 0 * x 0 - x 1 * x 1) / rr x := by
    simp only [f3, Matrix.cons_val_zero]; field_simp
  have e1 : f3 x 1 / Real.exp (x 0 * x 2 / rr x) = 2 * (x 0 * x 1) / rr x := by
    simp only [f3, Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp
  have e2 : f3 x 2 = x 1 * x 2 / rr x := by simp only [f3, Matrix.cons_val]
  have hQ0' := hQ0.ne'
  ext i j
  rw [Pr_apply, hQ]
  simp only [h3, hs, Real.log_exp, hd, e0, e1]
  fin_cases i <;> fin_cases j <;>
    simp only [e2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> field_simp <;>
    simp only [rr] <;> ring

lemma dv {f g : (Fin 3 → ℝ) → ℝ} {a : Fin 3 → ℝ} (hf : DifferentiableAt ℝ f a)
    (hg : DifferentiableAt ℝ g a) (h : g a ≠ 0) : DifferentiableAt ℝ (fun y => f y / g y) a := by
  simp only [div_eq_mul_inv]
  exact hf.fun_mul (hg.fun_inv h)

lemma h3_diff {x : Fin 3 → ℝ} (h : 0 < rr x) (i j : Fin 3) :
    DifferentiableAt ℝ (fun y => h3 y i j) (f3 x) := by
  have hr0 : Real.sqrt (f3 x 0 * f3 x 0 + f3 x 1 * f3 x 1) ≠ 0 := by
    rw [f3_sqrt h]; exact (Real.exp_pos _).ne'
  have hq0 : f3 x 0 * f3 x 0 + f3 x 1 * f3 x 1 ≠ 0 := fun h0 => hr0 (by rw [h0, Real.sqrt_zero])
  have c : ∀ i, DifferentiableAt ℝ (fun y : Fin 3 → ℝ => y i) (f3 x) := fun i => by fun_prop
  have hr : DifferentiableAt ℝ (fun y : Fin 3 → ℝ => Real.sqrt (y 0 * y 0 + y 1 * y 1)) (f3 x) :=
    (((c 0).mul (c 0)).add ((c 1).mul (c 1))).sqrt hq0
  have hu := hr.log hr0
  have hd := ((differentiableAt_const (1 : ℝ)).add (hu.mul hu)).add ((c 2).mul (c 2))
  have hd0 : 1 + Real.log (Real.sqrt (f3 x 0 * f3 x 0 + f3 x 1 * f3 x 1)) *
      Real.log (Real.sqrt (f3 x 0 * f3 x 0 + f3 x 1 * f3 x 1)) + f3 x 2 * f3 x 2 ≠ 0 := by
    nlinarith [mul_self_nonneg (f3 x 2),
      mul_self_nonneg (Real.log (Real.sqrt (f3 x 0 * f3 x 0 + f3 x 1 * f3 x 1)))]
  have k0 : DifferentiableAt ℝ (fun y : Fin 3 → ℝ => y 0 / Real.sqrt (y 0 * y 0 + y 1 * y 1))
      (f3 x) := dv (c 0) hr hr0
  have k1 : DifferentiableAt ℝ (fun y : Fin 3 → ℝ => y 1 / Real.sqrt (y 0 * y 0 + y 1 * y 1))
      (f3 x) := dv (c 1) hr hr0
  fin_cases i <;> fin_cases j
  · exact dv (dv ((differentiableAt_const (1 : ℝ)).add k0) (differentiableAt_const (2 : ℝ)) two_ne_zero) hd hd0
  · exact dv (dv k1 (differentiableAt_const (2 : ℝ)) two_ne_zero) hd hd0
  · exact dv hu hd hd0
  · exact dv (dv k1 (differentiableAt_const (2 : ℝ)) two_ne_zero) hd hd0
  · exact dv (dv ((differentiableAt_const (1 : ℝ)).sub k0) (differentiableAt_const (2 : ℝ)) two_ne_zero) hd hd0
  · exact dv (c 2) hd hd0
  · exact dv hu hd hd0
  · exact dv (c 2) hd hd0
  · exact dv ((hu.mul hu).add ((c 2).mul (c 2))) hd hd0

/-- the removed point -/
def pole : RP2 := Quotient.mk lineSetoid ⟨![0, 0, 1], fun h => by simpa using congrFun h 2⟩

lemma ne_pole {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    pt x hx ∈ ({pole}ᶜ : Set RP2) ↔ ¬ (x 0 = 0 ∧ x 1 = 0) := by
  rw [Set.mem_compl_iff, not_iff_not, Set.mem_singleton_iff]
  constructor
  · intro h
    obtain ⟨c, hc, h'⟩ := Quotient.exact h.symm
    have h' : x = c • ![0, 0, 1] := h'
    rw [h']; simp
  · rintro ⟨h0, h1⟩
    have h2 : x 2 ≠ 0 := by
      intro h2; apply hx; ext i; fin_cases i; exacts [h0, h1, h2]
    refine (Quotient.sound ⟨x 2, h2, ?_⟩ : pole = _).symm
    change x = x 2 • ![0, 0, 1]
    ext i; fin_cases i <;> simp [h0, h1]

lemma embeds3 : Embeds ({pole}ᶜ : Set RP2) 3 := by
  refine ⟨_, emb_of _ isOpen_compl_singleton f3 f3_hmg h3 fun x hx hxU => ?_⟩
  have h := rr_pos ((ne_pole hx).1 hxU)
  have hsm := f3_smooth h
  refine ⟨h3_f3 h, ?_, hsm, ?_⟩
  · exact continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => (h3_diff h i j).continuousAt
  · intro v hv
    have hrc : ∀ᶠ y in nhds x, 0 < rr y := by
      have : Continuous rr := by unfold rr; fun_prop
      exact (isOpen_lt continuous_const this).mem_nhds h
    have key : ∀ i j, (v i * x j + x i * v j) * (x ⬝ᵥ x) - x i * x j * (2 * (x ⬝ᵥ v)) = 0 := by
      intro i j
      have e1 : (fun y : Fin 3 → ℝ => y i * y j / (y ⬝ᵥ y)) =ᶠ[nhds x] fun y => h3 (f3 y) i j := by
        filter_upwards [hrc] with y hy
        rw [h3_f3 hy, Pr_apply]
      have d1 : HasFDerivAt (fun y => h3 (f3 y) i j)
          ((fderiv ℝ (fun y => h3 y i j) (f3 x)).comp (fderiv ℝ f3 x)) x :=
        (h3_diff h i j).hasFDerivAt.comp x (hsm.differentiableAt (by simp)).hasFDerivAt
      have d2 := d1.congr_of_eventuallyEq e1
      have l : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
        have := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
        rw [one_smul] at this
        exact this
      have hx0 : x + (0 : ℝ) • v = x := by simp
      rw [← hx0] at d2
      have d3 := HasFDerivAt.comp_hasDerivAt
        (l := fun y : Fin 3 → ℝ => y i * y j / (y ⬝ᵥ y)) (0 : ℝ) d2 l
      have d4 := (dq x v hx i j).unique d3
      rw [hx0, ContinuousLinearMap.comp_apply, hv, map_zero] at d4
      rcases div_eq_zero_iff.1 d4 with h | h
      · exact h
      · exact absurd h (pow_ne_zero 2 (dp_pos hx).ne')
    have hp := (dp_pos hx).ne'
    refine ⟨(x ⬝ᵥ v) / (x ⬝ᵥ x), ?_⟩
    ext i
    have hQ := dp3 x
    have hP : x ⬝ᵥ v = x 0 * v 0 + x 1 * v 1 + x 2 * v 2 := by
      simp [dotProduct, Fin.sum_univ_three]
    have s : (x ⬝ᵥ x) * (v i * (x ⬝ᵥ x) - (x ⬝ᵥ v) * x i) = 0 := by
      linear_combination x 0 * key i 0 + x 1 * key i 1 + x 2 * key i 2 +
        (v i * (x ⬝ᵥ x) - 2 * (x ⬝ᵥ v) * x i) * hQ + x i * (x ⬝ᵥ x) * hP
    have s2 := (mul_eq_zero.1 s).resolve_left hp
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linarith

/-! ### Monotonicity -/

lemma embeds_mono {U : Set RP2} {k l : ℕ} (hkl : k ≤ l) (h : Embeds U k) : Embeds U l := by
  obtain ⟨f, h1, h2⟩ := h
  let L₀ : (Fin k → ℝ) →ₗ[ℝ] (Fin l → ℝ) :=
    { toFun := fun y i => if h : i.1 < k then y ⟨i.1, h⟩ else 0
      map_add' := fun a b => by ext i; by_cases h : i.1 < k <;> simp [h]
      map_smul' := fun a b => by ext i; by_cases h : i.1 < k <;> simp [h] }
  have hL : Function.Injective L₀ := by
    intro a b hab
    ext i
    have := congrFun hab ⟨i.1, i.2.trans_le hkl⟩
    simpa [L₀] using this
  let L : (Fin k → ℝ) →L[ℝ] (Fin l → ℝ) := LinearMap.toContinuousLinearMap L₀
  have hLe : Topology.IsEmbedding L :=
    (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 hL)).isEmbedding
  have hon : onVec (fun p => L (f p)) = fun x => L (onVec f x) := by
    ext1 x
    by_cases hx : x ≠ 0
    · rw [onVec, onVec, dif_pos hx, dif_pos hx]
    · rw [onVec, onVec, dif_neg hx, dif_neg hx, map_zero]
  refine ⟨fun p => L (f p), hLe.comp h1, fun x hx hxU => ?_⟩
  obtain ⟨h3, h4⟩ := h2 x hx hxU
  rw [hon]
  refine ⟨L.contDiff.contDiffAt.comp x h3, fun v hv => h4 v ?_⟩
  have h5 : HasFDerivAt (fun x => L (onVec f x)) (L.comp (fderiv ℝ (onVec f) x)) x :=
    L.hasFDerivAt.comp x (h3.differentiableAt (by simp)).hasFDerivAt
  rw [h5.fderiv, ContinuousLinearMap.comp_apply] at hv
  exact hL (by rw [map_zero]; exact hv)

lemma embDim_eq {U : Set RP2} {k : ℕ} (h : Embeds U (k + 1)) (h' : ¬ Embeds U k) :
    embDim U = k + 1 := by
  refine le_antisymm (Nat.sInf_le h) (le_csInf ⟨_, h⟩ fun l hl => ?_)
  by_contra hlt
  exact h' (embeds_mono (by omega) hl)

lemma onVec_hmg (f : RP2 → (Fin k → ℝ)) : Hmg (onVec f) := by
  intro x hx c hc
  rw [onVec, onVec, dif_pos hx, dif_pos (smul_ne_zero hc hx)]
  congr 1
  exact (Quotient.sound ⟨c, hc, rfl⟩ : pt x hx = _).symm

lemma onVec_inj {U : Set RP2} {f : RP2 → (Fin k → ℝ)} (h : IsSmoothEmbeddingOn U f)
    {x y : Fin 3 → ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hxU : pt x hx ∈ U)
    (hyU : pt y hy ∈ U) (hxy : onVec f x = onVec f y) :
    ∃ c : ℝ, y = c • x := by
  rw [onVec, onVec, dif_pos hx, dif_pos hy] at hxy
  have := h.1.injective (a₁ := ⟨_, hxU⟩) (a₂ := ⟨_, hyU⟩) hxy
  obtain ⟨c, _, hc⟩ := Quotient.exact (congrArg Subtype.val this)
  exact ⟨c, hc⟩

end posit

end OMA.P_mo_226953

open OMA.P_mo_226953 in
theorem OMA.solution : type_of% @OMA.S_mo_226953.main := by
  have h3 : ¬ Embeds Set.univ 3 := by
    rintro ⟨f, hf⟩
    exact no_embed (onVec f) (onVec_hmg f) (fun x hx => (hf.2 x hx trivial).1)
      (fun x y hx hy hxy => onVec_inj hf hx hy trivial trivial hxy)
      (fun x hx => (hf.2 x hx trivial).2)
  have h2 : ¬ Embeds ({pole}ᶜ : Set RP2) 2 := by
    rintro ⟨f, hf⟩
    have hU : ∀ t, pt (cc t) (cc_ne t) ∈ ({pole}ᶜ : Set RP2) := by
      intro t
      rw [ne_pole]
      rintro ⟨h0, h1⟩
      refine cc_ne t ?_
      ext i
      fin_cases i
      exacts [h0, h1, rfl]
    exact no_immersion_plane (onVec f) (onVec_hmg f) (fun t => (hf.2 _ (cc_ne t) (hU t)).1)
      (fun t => (hf.2 _ (cc_ne t) (hU t)).2)
  exact ⟨⟨embeds4, h3, embDim_eq embeds4 h3⟩, pole, isOpen_compl_singleton, embeds3, h2,
    embDim_eq embeds3 h2⟩
