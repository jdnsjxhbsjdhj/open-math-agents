import OMAStatements.S_mo_442334

noncomputable section

open scoped ContDiff Topology unitInterval
open OMA.S_mo_442334

variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {P : Type} [TopologicalSpace P] {U : Set X} {F : P → X → Y} {G : P → X → Z}
  {ι V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {A : Frames ι V} {J J' : Op V} {t : ℝ}

def TdReg (U : Set X) (F : P → X → Y) : Prop :=
  (∀ p x, x ∈ U → ContDiffAt ℝ ∞ (F p) x) ∧
    ∀ n : ℕ, Continuous (fun q : P × U => iteratedFDeriv ℝ n (F q.1) q.2)

theorem TdReg.deriv (hf : TdReg U F) :
    TdReg U (fun p => fderiv ℝ (F p)) :=
  ⟨fun p x hx => (hf.1 p x hx).fderiv_right (by simp), fun n => by
    simpa only [Function.comp_def, iteratedFDeriv_succ_eq_comp_right,
      LinearIsometryEquiv.apply_symm_apply] using
      (continuousMultilinearCurryRightEquiv' ℝ n X Y).continuous.comp (hf.2 (n+1))⟩

theorem TdReg.pair (hf : TdReg U F) (hg : TdReg U G) :
    TdReg U (fun p x => (F p x, G p x)) :=
  ⟨fun p x hx => (hf.1 p x hx).prodMk (hg.1 p x hx), fun n =>
    ((ContinuousMultilinearMap.prodL ℝ (fun _ : Fin n => X) Y Z).continuous.comp
      ((hf.2 n).prodMk (hg.2 n))).congr fun q =>
        (iteratedFDeriv_prodMk (hf.1 q.1 _ q.2.2) (hg.1 q.1 _ q.2.2) (i := n)
          (by exact WithTop.coe_le_coe.mpr (show (n : ℕ∞) ≤ ⊤ from le_top))).symm⟩

theorem TdReg.param {r : P → Y} (hr : Continuous r) :
    TdReg U (fun p _ => r p) := by
  refine ⟨fun _ _ _ => contDiffAt_const, fun n => ?_⟩
  cases n
  · exact (continuousMultilinearCurryFin0 ℝ X Y).symm.continuous.comp hr.fst'
  · simp [iteratedFDeriv_succ_const, continuous_const]

theorem td_jets_comp (hu : IsOpen U) (n : ℕ) {φ : Y → Z} (hf : TdReg U F)
    (hφ : ∀ p x, x ∈ U → ContDiffAt ℝ ∞ φ (F p x)) :
    Continuous (fun q : P × U => iteratedFDeriv ℝ n (φ ∘ F q.1) q.2) := by
  induction n generalizing Y Z with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ X Z).symm.continuous.comp
      (f := fun q : P × U => φ (F q.1 q.2)) (continuous_iff_continuousAt.2 fun q =>
        (hφ q.1 _ q.2.2).continuousAt.comp (x := q) ((hf.2 0).eval_const 0).continuousAt)
  | succ n ih =>
    refine ((continuousMultilinearCurryRightEquiv' ℝ n X Z).symm.continuous.comp
      (ih (hf.pair hf.deriv) fun p x hx =>
        ((hφ p x hx).fderiv_right (m := ∞) (by simp)).fst'.clm_comp contDiffAt_snd)).congr
      fun q => ?_
    have he : fderiv ℝ (φ ∘ F q.1) =ᶠ[𝓝 ↑q.2]
        fun x => (fderiv ℝ φ (F q.1 x)).comp (fderiv ℝ (F q.1) x) := by
      filter_upwards [hu.mem_nhds q.2.2] with x hx
      exact fderiv_comp x ((hφ _ _ hx).differentiableAt (by simp))
        ((hf.1 _ _ hx).differentiableAt (by simp))
    rw [iteratedFDeriv_succ_eq_comp_right]
    exact congrArg (continuousMultilinearCurryRightEquiv' ℝ n X Z).symm
      (he.iteratedFDeriv ℝ n).self_of_nhds.symm

def TdR (A : Frames ι V) (J : Op V) (t : ℝ) : Op V := 1 - t • (A.K * J)

theorem td_positive (hJ : Tame A.w J) (ht : 0 ≤ t) (v : V) (hv : v ≠ 0) :
    0 < A.w (TdR A J t v) (TdR A J t (J v)) := by
  simp [TdR, hJ.1, A.compatible, A.skew (A.K (J v)) (J v), A.skew (J v) v]
  nlinarith [hJ.2 _ hv, A.tame.2 _ hv, A.tame.2 (J v) fun he => hv (by simpa [he] using hJ.1 v),
    sq_nonneg t]

theorem td_bij (hJ : Tame A.w J) (ht : 0 ≤ t) : Function.Bijective (TdR A J t) :=
  have hi : Function.Injective (TdR A J t) := (injective_iff_map_eq_zero _).2 fun x hx =>
    of_not_not fun h => by simpa [hx] using td_positive hJ ht x h
  ⟨hi, LinearMap.surjective_of_injective (f := (TdR A J t).toLinearMap) hi⟩

theorem td_unit (hJ : Tame A.w J) (ht : 0 ≤ t) : IsUnit (TdR A J t) :=
  ContinuousLinearMap.isUnit_iff_bijective.2 (td_bij hJ ht)

def TdH (A : Frames ι V) (t : ℝ) (J : Op V) : Op V :=
  TdR A J t * J * Ring.inverse (TdR A J t)

theorem td_intertwine (hJ : Tame A.w J) (ht : 0 ≤ t) (v : V) :
    TdH A t J (TdR A J t v) = TdR A J t (J v) :=
  DFunLike.congr_fun (by rw [TdH, mul_assoc, Ring.inverse_mul_cancel _ (td_unit hJ ht), mul_one] :
    TdH A t J * TdR A J t = TdR A J t * J) v

theorem td_preserve (hJ : Tame A.w J) (ht : 0 ≤ t) : Tame A.w (TdH A t J) := by
  refine ⟨fun x => ?_, fun x hx => ?_⟩ <;> obtain ⟨v, rfl⟩ := (td_bij hJ ht).2 x <;>
    simp [td_intertwine hJ ht, hJ.1]
  exact td_positive hJ ht v (by rintro rfl; simp at hx)

theorem td_start (A : Frames ι V) (J : Op V) : TdH A 0 J = J := by
  simp [TdH, TdR]

theorem td_finish (hJ : Tame A.w J) : TdH A 1 J = A.K := by
  ext x
  obtain ⟨v, rfl⟩ := (td_bij hJ zero_le_one).2 x
  rw [td_intertwine hJ zero_le_one]
  simp [TdR, hJ.1, A.tame.1, add_comm]

theorem td_fixed (ht : 0 ≤ t) : TdH A t A.K = A.K := by
  ext x
  obtain ⟨v, rfl⟩ := (td_bij A.tame ht).2 x
  rw [td_intertwine A.tame ht]
  simp [TdR]

theorem td_equivariant (hJ : Tame A.w J) (hJ' : Tame A.w J') (ht : 0 ≤ t)
    {T : Op V} (hK : ∀ v, T (A.K v) = A.K (T v)) (hg : ∀ v, T (J v) = J' (T v))
    (x : V) : T (TdH A t J x) = TdH A t J' (T x) := by
  have hr (v : V) : T (TdR A J t v) = TdR A J' t (T v) := by simp [TdR, hK, hg]
  obtain ⟨v, rfl⟩ := (td_bij hJ ht).2 x
  rw [td_intertwine hJ ht, hr, hg, hr, td_intertwine hJ' ht]

def td_deform (A : Frames ι V) (q : ℝ × Op V) := TdH A q.1 q.2

theorem td_smooth_deform (hJ : Tame A.w J) (ht : 0 ≤ t) :
    ContDiffAt ℝ ∞ (td_deform A) (t,J) := by
  let f (z : ℝ × Op V) := TdR A z.2 z.1
  have hf : ContDiffAt ℝ ∞ f (t,J) := by
    unfold f TdR
    fun_prop
  have hi : ContDiffAt ℝ ∞ Ring.inverse (f (t,J)) :=
    contDiffAt_ringInverse ℝ (td_unit hJ ht).unit
  exact (hf.mul contDiffAt_snd).mul (hi.comp _ hf)

def td_base (A : Frames ι V) : TameSection A where
  J _ _ := A.K
  smooth _ _ _ := contDiffAt_const
  tame _ _ := A.tame
  outside _ _ _ := rfl
  glue i x j y T _ _ := A.unitary i x j y T

def td_path (p : I × TameSection A) : TameSection A where
  J i x := TdH A p.1 (p.2.J i x)
  smooth i x hx := (td_smooth_deform (p.2.tame i x) p.1.2.1).comp₂ contDiffAt_const
    (p.2.smooth i x hx)
  tame i x := td_preserve (p.2.tame i x) p.1.2.1
  outside i x hx := by rw [p.2.outside i x hx, td_fixed p.1.2.1]
  glue i x j y T hx hy h :=
    td_equivariant (p.2.tame i x) (p.2.tame j y) p.1.2.1
      (A.unitary i x j y T h) (p.2.glue i x j y T hx hy h)

theorem td_section_reg (A : Frames ι V) (i : ι) :
    TdReg (A.U i) (fun p : I × TameSection A => p.2.J i) :=
  have := (A.isOpen i).locallyCompactSpace
  ⟨fun p => p.2.smooth i, fun n => ((continuous_iInf_dom (continuous_iInf_dom
    continuous_induced_dom) : Continuous (jet A i n)).snd'.fst').eval continuous_snd⟩

theorem td_section_ext {u v : TameSection A} (h : ∀ i x, u.J i x = v.J i x) : u = v := by
  cases u
  cases v
  congr
  funext i x
  exact h i x

def td_contraction (A : Frames ι V) :
    (ContinuousMap.id (TameSection A)).Homotopy (ContinuousMap.const _ (td_base A)) where
  toFun := td_path
  continuous_toFun :=
    continuous_iInf_rng.2 fun i => continuous_iInf_rng.2 fun n => continuous_induced_rng.2 <|
      ContinuousMap.continuous_of_continuous_uncurry _ <|
        td_jets_comp (A.isOpen i) n (φ := td_deform A)
          ((TdReg.param continuous_subtype_val.fst').pair (td_section_reg A i))
          fun p x _ => td_smooth_deform (p.2.tame i x) p.1.2.1
  map_zero_left s := td_section_ext fun i x => td_start A (s.J i x)
  map_one_left s := td_section_ext fun i x => td_finish (s.tame i x)

theorem OMA.solution : type_of% @OMA.S_mo_442334.main := by
  exact fun A => (contractible_iff_id_nullhomotopic _).2 ⟨td_base A, ⟨td_contraction A⟩⟩

end
