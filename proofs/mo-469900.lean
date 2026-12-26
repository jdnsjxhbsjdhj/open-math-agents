import OMAStatements.S_mo_469900

open OMA.S_mo_469900 MeasureTheory Filter Topology

namespace OMA.P469900

variable {N : ℕ}

/-! ### Linear forms -/

/-- The linear form with coefficients `a`. -/
noncomputable def lf {m : ℕ} (a : Fin m → ℂ) : (Fin m → ℂ) →L[ℂ] ℂ :=
  ∑ i, a i • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) i

theorem lf_apply {m : ℕ} (a y : Fin m → ℂ) : lf a y = ∑ i, a i * y i := by
  simp [lf, ContinuousLinearMap.sum_apply]

theorem lf_comm {m : ℕ} (a y : Fin m → ℂ) : lf a y = lf y a := by
  rw [lf_apply, lf_apply]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem lf_single {m : ℕ} (a : Fin m → ℂ) (i : Fin m) : lf a (Pi.single i 1) = a i := by
  rw [lf_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ h; simp [h]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem exists_vec {m : ℕ} (L : (Fin m → ℂ) →L[ℂ] ℂ) : ∃ a : Fin m → ℂ, lf a = L := by
  refine ⟨fun i => L (Pi.single i 1), ?_⟩
  apply ContinuousLinearMap.coe_injective
  apply LinearMap.pi_ext'
  intro i
  ext
  simp [lf_single]

theorem mem_hyp (a y : HC N) : y ∈ Hyp a ↔ lf a y = 0 := by
  rw [lf_apply]; rfl

theorem mem_hyp_smul (a y : HC N) {c : ℂ} (hc : c ≠ 0) : c • y ∈ Hyp a ↔ lf a y = 0 := by
  rw [mem_hyp, map_smul, smul_eq_mul, mul_eq_zero, or_iff_right hc]

/-! ### The extended derivative of a chart -/

section chart
variable {M : Set (HC N)} {n : ℕ} {V : Set (Fin n → ℂ)} {γ : (Fin n → ℂ) → HC N}

/-- The map `(c, v) ↦ c γ(t) + Dγ(t) v`. -/
noncomputable def T (γ : (Fin n → ℂ) → HC N) (t : Fin n → ℂ) : (ℂ × (Fin n → ℂ)) →L[ℂ] HC N :=
  ContinuousLinearMap.smulRightL ℂ (ℂ × (Fin n → ℂ)) (HC N) (ContinuousLinearMap.fst ℂ ℂ (Fin n → ℂ)) (γ t) +
    (fderiv ℂ γ t).comp (ContinuousLinearMap.snd ℂ ℂ (Fin n → ℂ))

theorem T_apply (t : Fin n → ℂ) (x : ℂ × (Fin n → ℂ)) : T γ t x = x.1 • γ t + fderiv ℂ γ t x.2 := by
  simp [T]

theorem T_diff (h : IsChart M n V γ) {t : Fin n → ℂ} (ht : t ∈ V) : DifferentiableAt ℂ (T γ) t := by
  have h1 := (h.holo t ht).differentiableAt
  have h2 := (h.holo t ht).fderiv.differentiableAt
  exact ((ContinuousLinearMap.differentiableAt _).comp t h1).add (h2.clm_comp (differentiableAt_const _))

theorem T_inv (h : IsChart M n V γ) {t : Fin n → ℂ} (ht : t ∈ V) :
    ∃ S : HC N →L[ℂ] (ℂ × (Fin n → ℂ)), ∀ x, S (T γ t x) = x := by
  have hker : LinearMap.ker (T γ t).toLinearMap = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have hx' : T γ t x = 0 := hx
    rw [T_apply] at hx'
    obtain ⟨h1, h2⟩ := h.imm t ht _ _ hx'
    exact Prod.ext h1 h2
  obtain ⟨S, hS⟩ := (T γ t).toLinearMap.exists_leftInverse_of_injective hker
  exact ⟨S.toContinuousLinearMap, fun x => LinearMap.congr_fun hS x⟩

/-- The hyperplanes tangent to the chart at a point of `V₁`. -/
def Bad (γ : (Fin n → ℂ) → HC N) (V₁ : Set (Fin n → ℂ)) : Set (HC N) :=
  {a | ∃ t ∈ V₁, lf a (γ t) = 0 ∧ ∀ v, lf a (fderiv ℂ γ t v) = 0}

theorem null_local (h : IsChart M n V γ) {t₀ : Fin n → ℂ} (ht₀ : t₀ ∈ V) :
    ∃ V₁ ⊆ V, IsOpen V₁ ∧ t₀ ∈ V₁ ∧ volume (Bad γ V₁) = 0 := by
  obtain ⟨S, hS⟩ := T_inv h ht₀
  let A : (Fin n → ℂ) → ((ℂ × (Fin n → ℂ)) →L[ℂ] (ℂ × (Fin n → ℂ))) := fun t => S.comp (T γ t)
  have hA : ∀ t ∈ V, DifferentiableAt ℂ A t := fun t ht => (differentiableAt_const S).clm_comp (T_diff h ht)
  have hAc : ContinuousOn A V := fun t ht => (hA t ht).continuousAt.continuousWithinAt
  have hA0 : A t₀ = 1 := ContinuousLinearMap.ext fun x => hS x
  refine ⟨V ∩ A ⁻¹' {x | IsUnit x}, Set.inter_subset_left, hAc.isOpen_inter_preimage h.isOpen_dom Units.isOpen,
    ⟨ht₀, by show IsUnit (A t₀); rw [hA0]; exact isUnit_one⟩, ?_⟩
  let Ψ : (Fin n → ℂ) → (HC N →L[ℂ] HC N) := fun t =>
    ContinuousLinearMap.id ℂ (HC N) - (T γ t).comp ((Ring.inverse (A t)).comp S)
  have hΨ : ∀ t ∈ V, IsUnit (A t) → DifferentiableAt ℂ Ψ t := by
    intro t ht hu
    have h1 : DifferentiableAt ℂ (fun t => Ring.inverse (A t)) t :=
      (differentiableAt_inverse (𝕜 := ℂ) hu).comp t (hA t ht)
    exact (differentiableAt_const _).sub ((T_diff h ht).clm_comp (h1.clm_comp (differentiableAt_const _)))
  let Q : HC N →L[ℂ] HC N := ContinuousLinearMap.id ℂ (HC N) - (T γ t₀).comp S
  have hQ : ∀ y, Q y = y - T γ t₀ (S y) := fun y => rfl
  have hSQ : ∀ y, S (Q y) = 0 := fun y => by rw [hQ, map_sub, hS, sub_self]
  have hQT : ∀ x, Q (T γ t₀ x) = 0 := fun x => by rw [hQ, hS, sub_self]
  let P : HC N → (Fin n → ℂ) := fun a j => ∑ i, a i * T γ t₀ (0, Pi.single j 1) i
  let g : HC N → HC N := fun a i => ∑ l, a l * Q (Ψ (P a) (Pi.single i 1)) l
  let w : HC N := T γ t₀ (1, 0)
  have hw : w ≠ 0 := by
    intro h0
    have h1 := hS (1, 0)
    rw [show T γ t₀ (1, 0) = 0 from h0, map_zero] at h1
    exact zero_ne_one (congrArg Prod.fst h1)
  let s : Submodule ℝ (HC N) := LinearMap.ker ((lf w).restrictScalars ℝ).toLinearMap
  have hs : s ≠ ⊤ := by
    intro hs
    apply hw
    funext i
    have : (Pi.single i 1 : HC N) ∈ s := by rw [hs]; trivial
    have h1 : lf w (Pi.single i 1) = 0 := this
    rwa [lf_single] at h1
  have hnull : volume ((s : Set (HC N)) ∩ P ⁻¹' (V ∩ A ⁻¹' {x | IsUnit x})) = 0 :=
    measure_mono_null Set.inter_subset_left (Measure.addHaar_submodule volume s hs)
  have hP : Differentiable ℂ P := by
    intro a
    rw [differentiableAt_pi]
    intro j
    exact DifferentiableAt.fun_sum fun i _ => (differentiableAt_apply i a).mul_const _
  have hg : DifferentiableOn ℝ g ((s : Set (HC N)) ∩ P ⁻¹' (V ∩ A ⁻¹' {x | IsUnit x})) := by
    rintro a ⟨-, ha1, ha2⟩
    have h1 : DifferentiableAt ℂ (fun a => Ψ (P a)) a := (hΨ (P a) ha1 ha2).comp a (hP a)
    have h2 : DifferentiableAt ℂ g a := by
      rw [differentiableAt_pi]
      intro i
      have h3 : DifferentiableAt ℂ (fun a => Q (Ψ (P a) (Pi.single i 1))) a :=
        Q.differentiableAt.comp a (h1.clm_apply (differentiableAt_const _))
      exact DifferentiableAt.fun_sum fun l _ => (differentiableAt_apply l a).mul (differentiableAt_pi.1 h3 l)
    exact (h2.restrictScalars ℝ).differentiableWithinAt
  refine measure_mono_null ?_ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hg hnull)
  rintro α ⟨t, ht, hα1, hα2⟩
  have hαT : ∀ x, lf α (T γ t x) = 0 := by
    intro x
    rw [T_apply, map_add, map_smul, hα1, hα2, smul_zero, add_zero]
  obtain ⟨a, ha⟩ := exists_vec ((lf α).comp Q +
    ((lf t).comp (ContinuousLinearMap.snd ℂ ℂ (Fin n → ℂ))).comp S)
  have ha' : ∀ y, lf a y = lf α (Q y) + lf t (S y).2 := fun y => by rw [ha]; rfl
  have haT : ∀ x, lf a (T γ t₀ x) = lf t x.2 := fun x => by rw [ha', hQT, map_zero, zero_add, hS]
  have hPa : P a = t := by
    funext j
    have := haT (0, Pi.single j 1)
    rw [lf_single, lf_apply] at this
    exact this
  refine ⟨a, ⟨?_, ?_⟩, ?_⟩
  · show lf w a = 0
    rw [lf_comm, haT]; exact map_zero _
  · rw [Set.mem_preimage, hPa]; exact ht
  · funext i
    have h1 : g a i = lf a (Q (Ψ (P a) (Pi.single i 1))) := (lf_apply _ _).symm
    set z := Ψ t (Pi.single i 1) with hz
    have hSz : S z = 0 := by
      have h2 : S z = S (Pi.single i 1) - A t (Ring.inverse (A t) (S (Pi.single i 1))) := by
        rw [hz]; exact map_sub S _ _
      have h3 : A t (Ring.inverse (A t) (S (Pi.single i 1))) = S (Pi.single i 1) := by
        have := Ring.mul_inverse_cancel (A t) ht.2
        exact congrArg (fun B : (ℂ × (Fin n → ℂ)) →L[ℂ] (ℂ × (Fin n → ℂ)) => B (S (Pi.single i 1))) this
      rw [h2, h3, sub_self]
    have hQz : Q z = z := by rw [hQ, hSz, map_zero, sub_zero]
    rw [h1, hPa, ha', hSQ, hQz, hQz]
    have h4 : lf α z = lf α (Pi.single i 1) - lf α (T γ t (Ring.inverse (A t) (S (Pi.single i 1)))) := by
      rw [hz]; exact map_sub (lf α) _ _
    rw [h4, hαT, lf_single]
    simp

/-! ### Cutting a chart by a transversal hyperplane -/

/-- Insertion of a zero coordinate. -/
noncomputable def ins {k : ℕ} (j : Fin (k + 1)) : (Fin k → ℂ) →L[ℂ] (Fin (k + 1) → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun s => j.insertNth (α := fun _ => ℂ) 0 s
      map_add' := by
        intro s s'
        funext i
        refine Fin.succAboveCases j ?_ (fun i => ?_) i <;> simp
      map_smul' := by
        intro c s
        funext i
        refine Fin.succAboveCases j ?_ (fun i => ?_) i <;> simp }

theorem ins_same {k : ℕ} (j : Fin (k + 1)) (s : Fin k → ℂ) : ins j s j = 0 :=
  Fin.insertNth_apply_same (α := fun _ => ℂ) j 0 s

theorem ins_succ {k : ℕ} (j : Fin (k + 1)) (s : Fin k → ℂ) (i : Fin k) : ins j s (j.succAbove i) = s i :=
  Fin.insertNth_apply_succAbove (α := fun _ => ℂ) j 0 s i

/-- Removal of a coordinate. -/
noncomputable def rem {k : ℕ} (j : Fin (k + 1)) : (Fin (k + 1) → ℂ) →L[ℂ] (Fin k → ℂ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (j.succAbove i)

theorem rem_apply {k : ℕ} (j : Fin (k + 1)) (t : Fin (k + 1) → ℂ) (i : Fin k) : rem j t i = t (j.succAbove i) := rfl

theorem straighten {k : ℕ} {V : Set (Fin (k + 1) → ℂ)} (j : Fin (k + 1)) (h : (Fin (k + 1) → ℂ) → ℂ)
    {t₀ : Fin (k + 1) → ℂ} (hh : AnalyticAt ℂ h t₀) (hj : fderiv ℂ h t₀ (Pi.single j 1) ≠ 0) :
    ∃ e : OpenPartialHomeomorph (Fin (k + 1) → ℂ) (Fin (k + 1) → ℂ), t₀ ∈ e.source ∧
      (∀ t, e t j = h t) ∧ (∀ t, rem j (e t) = rem j t) ∧ AnalyticAt ℂ e.symm (e t₀) := by
  let Θ : (Fin (k + 1) → ℂ) → (Fin (k + 1) → ℂ) := fun t => t + (h t - t j) • (Pi.single j 1 : Fin (k + 1) → ℂ)
  have hΘ : AnalyticAt ℂ Θ t₀ := by
    refine analyticAt_id.add ((hh.sub ?_).smul analyticAt_const)
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (k + 1) => ℂ) j).analyticAt t₀
  let L : (Fin (k + 1) → ℂ) →L[ℂ] (Fin (k + 1) → ℂ) := ContinuousLinearMap.id ℂ _ +
    (fderiv ℂ h t₀ - ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (k + 1) => ℂ) j).smulRight
      (Pi.single j 1 : Fin (k + 1) → ℂ)
  have hL : HasFDerivAt Θ L t₀ :=
    (hasFDerivAt_id t₀).add ((hh.differentiableAt.hasFDerivAt.sub
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (k + 1) => ℂ) j).hasFDerivAt).smul_const _)
  have hLa : ∀ v, L v = v + (fderiv ℂ h t₀ v - v j) • (Pi.single j 1 : Fin (k + 1) → ℂ) := fun v => rfl
  have hinj : Function.Injective L.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hv' : v + (fderiv ℂ h t₀ v - v j) • (Pi.single j 1 : Fin (k + 1) → ℂ) = 0 := by rw [← hLa]; exact hv
    have h1 : ∀ i, i ≠ j → v i = 0 := by
      intro i hi
      have := congrFun hv' i
      simpa [hi] using this
    have h2 : fderiv ℂ h t₀ v = 0 := by
      have := congrFun hv' j
      simpa using this
    have h3 : v = v j • (Pi.single j 1 : Fin (k + 1) → ℂ) := by
      funext i
      by_cases hi : i = j
      · subst hi; simp
      · simp [hi, h1 i hi]
    rw [h3, map_smul, smul_eq_mul] at h2
    rw [h3, (mul_eq_zero.1 h2).resolve_right hj, zero_smul]
  let I : (Fin (k + 1) → ℂ) ≃L[ℂ] (Fin (k + 1) → ℂ) := (LinearEquiv.ofInjectiveEndo L.toLinearMap hinj).toContinuousLinearEquiv
  have hI : (I : (Fin (k + 1) → ℂ) →L[ℂ] (Fin (k + 1) → ℂ)) = L := by ext1 v; rfl
  have hst : HasStrictFDerivAt Θ (I : (Fin (k + 1) → ℂ) →L[ℂ] (Fin (k + 1) → ℂ)) t₀ := by
    rw [hI, ← hL.fderiv]; exact hΘ.hasStrictFDerivAt
  let e := hst.toOpenPartialHomeomorph Θ
  have he : ∀ t, e t = Θ t := fun t => rfl
  have hmem : t₀ ∈ e.source := hst.mem_toOpenPartialHomeomorph_source
  refine ⟨e, hmem, fun t => ?_, fun t => ?_, ?_⟩
  · rw [he]; simp [Θ]
  · rw [he]; funext i
    simp [Θ, rem_apply, Fin.succAbove_ne]
  · exact e.analyticAt_symm' (i := I) hmem hΘ (by rw [hI]; exact hL.fderiv)

theorem cut {k : ℕ} {V : Set (Fin (k + 1) → ℂ)} {γ : (Fin (k + 1) → ℂ) → HC N} (hc : IsChart M (k + 1) V γ) (a : HC N)
    {t₀ : Fin (k + 1) → ℂ} (ht₀ : t₀ ∈ V) (h0 : lf a (γ t₀) = 0) (h1 : ∃ v, lf a (fderiv ℂ γ t₀ v) ≠ 0) :
    ∃ (V' : Set (Fin k → ℂ)) (σ : (Fin k → ℂ) → (Fin (k + 1) → ℂ)), IsChart (M ∩ Hyp a) k V' (γ ∘ σ) ∧
      ∃ s ∈ V', σ s = t₀ := by
  let h : (Fin (k + 1) → ℂ) → ℂ := fun t => lf a (γ t)
  have hh : AnalyticAt ℂ h t₀ := ((lf a).analyticAt _).comp (hc.holo t₀ ht₀)
  have hd : fderiv ℂ h t₀ = (lf a).comp (fderiv ℂ γ t₀) :=
    ((lf a).hasFDerivAt.comp t₀ (hc.holo t₀ ht₀).differentiableAt.hasFDerivAt).fderiv
  obtain ⟨j, hj⟩ : ∃ j, fderiv ℂ h t₀ (Pi.single j 1) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨v, hv⟩ := h1
    apply hv
    have h2 : (fderiv ℂ h t₀).toLinearMap = 0 := by
      apply LinearMap.pi_ext'
      intro i
      ext
      simpa using hcon i
    have h3 : fderiv ℂ h t₀ v = 0 := LinearMap.congr_fun h2 v
    rw [hd] at h3; exact h3
  obtain ⟨e, hmem, hej, her, hsymm⟩ := straighten (V := V) j h hh hj
  have key : ∀ t, h t = 0 → ins j (rem j t) = e t := by
    intro t ht
    funext i
    refine Fin.succAboveCases j ?_ (fun i => ?_) i
    · rw [ins_same, hej, ht]
    · rw [ins_succ, ← her t, rem_apply]
  let V' : Set (Fin k → ℂ) := ins j ⁻¹' ((e.target ∩ e.symm ⁻¹' V) ∩ {y | AnalyticAt ℂ e.symm y})
  let σ : (Fin k → ℂ) → (Fin (k + 1) → ℂ) := fun s => e.symm (ins j s)
  have hV' : IsOpen V' :=
    ((e.isOpen_inter_preimage_symm hc.isOpen_dom).inter (isOpen_analyticAt ℂ e.symm)).preimage (ins j).continuous
  have hσV : ∀ s ∈ V', σ s ∈ V := fun s hs => hs.1.2
  have heσ : ∀ s ∈ V', e (σ s) = ins j s := fun s hs => e.right_inv hs.1.1
  have hhσ : ∀ s ∈ V', h (σ s) = 0 := fun s hs => by rw [← hej, heσ s hs, ins_same]
  have hrσ : ∀ s ∈ V', rem j (σ s) = s := fun s hs => by
    rw [← her, heσ s hs]; funext i; rw [rem_apply, ins_succ]
  have hσa : ∀ s ∈ V', AnalyticAt ℂ σ s := fun s hs => AnalyticAt.comp (g := e.symm) hs.2 ((ins j).analyticAt s)
  have hσt : σ (rem j t₀) = t₀ := by
    show e.symm (ins j (rem j t₀)) = t₀
    rw [key t₀ h0]; exact e.left_inv hmem
  refine ⟨V', σ, ⟨hV', fun s hs => ?_, ?_, ?_⟩, rem j t₀, ?_, hσt⟩
  · exact (hc.holo _ (hσV s hs)).comp (hσa s hs)
  · intro s hs c v hcv
    have hds := (hσa s hs).differentiableAt
    rw [fderiv_comp s (hc.holo _ (hσV s hs)).differentiableAt hds] at hcv
    obtain ⟨h2, h3⟩ := hc.imm _ (hσV s hs) c (fderiv ℂ σ s v) hcv
    refine ⟨h2, ?_⟩
    have h4 : HasFDerivAt (fun s => rem j (σ s)) ((rem j).comp (fderiv ℂ σ s)) s :=
      (rem j).hasFDerivAt.comp s hds.hasFDerivAt
    have h5 : HasFDerivAt (fun s => rem j (σ s)) (ContinuousLinearMap.id ℂ (Fin k → ℂ)) s := by
      refine (hasFDerivAt_id s).congr_of_eventuallyEq ?_
      filter_upwards [hV'.mem_nhds hs] with s' hs'
      exact hrσ s' hs'
    have h6 := congrArg (fun B : (Fin k → ℂ) →L[ℂ] (Fin k → ℂ) => B v) (h4.unique h5)
    have h7 : rem j (fderiv ℂ σ s v) = v := h6
    rw [← h7, h3, map_zero]
  · intro V'' hV'' hop
    obtain ⟨U, hU, hMU⟩ := hc.emb ((e.source ∩ V) ∩ rem j ⁻¹' V'') (fun t ht => ht.1.2)
      ((e.open_source.inter hc.isOpen_dom).inter (hop.preimage (rem j).continuous))
    refine ⟨U, hU, ?_⟩
    rw [Set.inter_right_comm, hMU]
    ext y
    constructor
    · rintro ⟨⟨c, hc0, _, ⟨t, ⟨⟨ht1, _⟩, ht3⟩, rfl⟩, rfl⟩, hy⟩
      have h2 : h t = 0 := (mem_hyp_smul a _ hc0).1 hy
      refine ⟨c, hc0, _, ⟨rem j t, ht3, rfl⟩, ?_⟩
      have h3 : σ (rem j t) = t := by
        show e.symm (ins j (rem j t)) = t
        rw [key t h2]; exact e.left_inv ht1
      show c • γ t = c • γ (σ (rem j t))
      rw [h3]
    · rintro ⟨c, hc0, _, ⟨s, hs, rfl⟩, rfl⟩
      have hs' := hV'' hs
      refine ⟨⟨c, hc0, _, ⟨σ s, ⟨⟨e.map_target hs'.1.1, hσV s hs'⟩, ?_⟩, rfl⟩, rfl⟩, ?_⟩
      · show rem j (σ s) ∈ V''
        rw [hrσ s hs']; exact hs
      · exact (mem_hyp_smul a _ hc0).2 (hhσ s hs')
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [key t₀ h0]; exact e.map_source hmem
    · show e.symm (ins j (rem j t₀)) ∈ V
      rw [key t₀ h0, e.left_inv hmem]; exact ht₀
    · show AnalyticAt ℂ e.symm (ins j (rem j t₀))
      rw [key t₀ h0]; exact hsymm

/-- `Hyp a` is transversal to `M` at the point `y`. -/
def Transv (M : Set (HC N)) (n : ℕ) (a y : HC N) : Prop :=
  ∃ (V : Set (Fin n → ℂ)) (γ : (Fin n → ℂ) → HC N), IsChart M n V γ ∧ ∃ t ∈ V, ∃ c : ℂ, c ≠ 0 ∧ y = c • γ t ∧
    lf a (γ t) = 0 ∧ ∃ v, lf a (fderiv ℂ γ t v) ≠ 0

theorem ae_transv (hM : IsProjMfd n M) : ∀ᵐ a : HC N ∂volume, ∀ y ∈ M ∩ Hyp a, Transv M n a y := by
  have h1 : ∀ p : HC N, ∃ U Z : Set (HC N), p ∈ M → IsOpen U ∧ p ∈ U ∧ volume Z = 0 ∧
      ∀ a ∉ Z, ∀ y ∈ M ∩ U, y ∈ Hyp a → Transv M n a y := by
    intro p
    by_cases hp : p ∈ M
    · obtain ⟨V, γ, hc, c, hc0, _, ⟨t₀, ht₀, rfl⟩, hpc⟩ := hM p hp
      obtain ⟨V₁, hV₁, hop, htV, hnull⟩ := null_local hc ht₀
      obtain ⟨U, hU, hMU⟩ := hc.emb V₁ hV₁ hop
      refine ⟨U, Bad γ V₁, fun _ => ⟨hU, ?_, hnull, ?_⟩⟩
      · have : p ∈ M ∩ U := by rw [hMU]; exact ⟨c, hc0, _, ⟨t₀, htV, rfl⟩, hpc⟩
        exact this.2
      · intro a ha y hy hya
        rw [hMU] at hy
        obtain ⟨c', hc', _, ⟨t, ht, rfl⟩, rfl⟩ := hy
        have h2 := (mem_hyp_smul a _ hc').1 hya
        refine ⟨V, γ, hc, t, hV₁ ht, c', hc', rfl, h2, ?_⟩
        by_contra hcon
        push Not at hcon
        exact ha ⟨t, ht, h2, hcon⟩
    · exact ⟨∅, ∅, fun h => absurd h hp⟩
  choose U Z hUZ using h1
  obtain ⟨C, hCM, hCc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := M) (f := U)
    fun p hp => mem_nhdsWithin_of_mem_nhds ((hUZ p hp).1.mem_nhds (hUZ p hp).2.1)
  have h2 : volume (⋃ p ∈ C, Z p) = 0 := (measure_biUnion_null_iff hCc).2 fun p hp => (hUZ p (hCM hp)).2.2.1
  refine measure_mono_null ?_ h2
  intro a ha
  by_contra hcon
  apply ha
  intro y hy
  obtain ⟨p, hp, hyU⟩ := Set.mem_iUnion₂.1 (hcov hy.1)
  refine (hUZ p (hCM hp)).2.2.2 a ?_ y ⟨hy.1, hyU⟩ hy.2
  exact fun h => hcon (Set.mem_iUnion₂.2 ⟨p, hp, h⟩)

theorem bertini (hM : IsProjMfd n M) :
    ∀ᵐ a : HC N ∂volume, (n = 0 → M ∩ Hyp a = ∅) ∧ ∀ k, n = k + 1 → IsProjMfd k (M ∩ Hyp a) := by
  filter_upwards [ae_transv hM] with a ha
  constructor
  · rintro rfl
    rw [Set.eq_empty_iff_forall_notMem]
    intro y hy
    obtain ⟨V, γ, hc, t, ht, c, hc0, -, -, v, hv⟩ := ha y hy
    apply hv
    rw [Subsingleton.elim v 0, map_zero, map_zero]
  · rintro k rfl p hp
    obtain ⟨V, γ, hc, t, ht, c, hc0, hpc, h0, h1⟩ := ha p hp
    obtain ⟨V', σ, hc', s, hs, hst⟩ := cut hc a ht h0 h1
    exact ⟨V', γ ∘ σ, hc', c, hc0, _, ⟨s, hs, rfl⟩, by rw [hpc, ← hst]; rfl⟩

/-! ### Hyperplanes meeting a given submanifold -/

/-- Linear forms as a linear function of the coefficients. -/
noncomputable def lfL : HC N →L[ℂ] (HC N →L[ℂ] ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := lf
      map_add' := by intro a b; ext1 y; simp [lf_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := by intro c a; ext1 y; simp [lf_apply, Finset.mul_sum, mul_assoc] }

theorem lfL_apply (a : HC N) : lfL a = lf a := rfl

theorem meets {k : ℕ} {G : Set (HC N)} (hG : IsProjMfd (k + 1) G) (hne : G.Nonempty) :
    ∃ O : Set (HC N), IsOpen O ∧ O.Nonempty ∧ ∀ a ∈ O, (G ∩ Hyp a).Nonempty := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨V, γ, hc, c, hc0, _, ⟨t₀, ht₀, rfl⟩, hpc⟩ := hG p hp
  obtain ⟨S, hS⟩ := T_inv hc ht₀
  let u : Fin (k + 1) → ℂ := Pi.single 0 1
  obtain ⟨a₀, ha₀⟩ := exists_vec (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (k + 1) => ℂ) 0).comp
    (ContinuousLinearMap.snd ℂ ℂ (Fin (k + 1) → ℂ))).comp S)
  have haT : ∀ x, lf a₀ (T γ t₀ x) = x.2 0 := fun x => by
    rw [ha₀]; show (S (T γ t₀ x)).2 0 = _; rw [hS]
  have h1 : lf a₀ (γ t₀) = 0 := by
    have := haT (1, 0); rw [T_apply] at this; simpa using this
  have h2 : lf a₀ (fderiv ℂ γ t₀ u) = 1 := by
    have := haT (0, u); rw [T_apply] at this; simpa [u] using this
  let ℓ : ℂ → (Fin (k + 1) → ℂ) := fun z => t₀ + z • u
  have hℓ0 : ℓ 0 = t₀ := by simp [ℓ]
  have hℓ : HasStrictFDerivAt (fun x : HC N × ℂ => ℓ x.2)
      ((ContinuousLinearMap.snd ℂ (HC N) ℂ).smulRight u) (a₀, 0) :=
    ((ContinuousLinearMap.snd ℂ (HC N) ℂ).hasStrictFDerivAt.smul_const u).const_add t₀
  have hγ : HasStrictFDerivAt γ (fderiv ℂ γ t₀) (ℓ (a₀, (0 : ℂ)).2) := by
    show HasStrictFDerivAt γ (fderiv ℂ γ t₀) (ℓ 0)
    rw [hℓ0]; exact (hc.holo t₀ ht₀).hasStrictFDerivAt
  have h3 := hγ.comp (a₀, (0 : ℂ)) hℓ
  have h4 : HasStrictFDerivAt (fun x : HC N × ℂ => lfL x.1) (lfL.comp (ContinuousLinearMap.fst ℂ (HC N) ℂ)) (a₀, 0) :=
    lfL.hasStrictFDerivAt.comp (a₀, (0 : ℂ)) (ContinuousLinearMap.fst ℂ (HC N) ℂ).hasStrictFDerivAt
  have h5 := (ContinuousLinearMap.fst ℂ (HC N) ℂ).hasStrictFDerivAt (x := (a₀, (0 : ℂ))) |>.prodMk (h4.clm_apply h3)
  have h6 := h5.map_nhds_eq_of_surj (by
    rw [LinearMap.range_eq_top]
    rintro ⟨b, w⟩
    refine ⟨(b, w - lf b (γ t₀)), Prod.ext rfl ?_⟩
    have e1 : (γ ∘ fun x : HC N × ℂ => ℓ x.2) (a₀, 0) = γ t₀ := by show γ (ℓ 0) = _; rw [hℓ0]
    show lf a₀ (fderiv ℂ γ t₀ ((w - lf b (γ t₀)) • u)) + lf b ((γ ∘ fun x : HC N × ℂ => ℓ x.2) (a₀, 0)) = w
    rw [e1, map_smul, map_smul, h2, smul_eq_mul, mul_one, sub_add_cancel])
  have h7 : {x : HC N × ℂ | ℓ x.2 ∈ V} ∈ 𝓝 (a₀, (0 : ℂ)) :=
    hℓ.continuousAt.preimage_mem_nhds (hc.isOpen_dom.mem_nhds (by show ℓ 0 ∈ V; rw [hℓ0]; exact ht₀))
  have h8 := image_mem_map (m := fun x : HC N × ℂ => (x.1, lfL x.1 ((γ ∘ fun x : HC N × ℂ => ℓ x.2) x))) h7
  have h9 : map (fun x : HC N × ℂ => (x.1, lfL x.1 ((γ ∘ fun x : HC N × ℂ => ℓ x.2) x))) (𝓝 (a₀, (0 : ℂ))) =
      𝓝 (a₀, (0 : ℂ)) := by
    refine h6.trans ?_
    congr 1
    refine Prod.ext rfl ?_
    show lf a₀ (γ (ℓ 0)) = 0
    rw [hℓ0, h1]
  rw [h9] at h8
  have h10 : Continuous fun a : HC N => (a, (0 : ℂ)) := by fun_prop
  have h11 := h10.continuousAt (x := a₀) |>.preimage_mem_nhds h8
  obtain ⟨O, hO, hOo, hOa⟩ := mem_nhds_iff.1 h11
  refine ⟨O, hOo, ⟨a₀, hOa⟩, fun a ha => ?_⟩
  obtain ⟨x, hx, hxa⟩ := hO ha
  have e1 : x.1 = a := congrArg Prod.fst hxa
  have e2 : lf x.1 (γ (ℓ x.2)) = 0 := congrArg Prod.snd hxa
  rw [e1] at e2
  obtain ⟨U, -, hU⟩ := hc.emb V le_rfl hc.isOpen_dom
  have hmem : γ (ℓ x.2) ∈ G ∩ U := by
    rw [hU]; exact ⟨1, one_ne_zero, _, ⟨_, hx, rfl⟩, (one_smul _ _).symm⟩
  exact ⟨_, hmem.1, (mem_hyp a _).2 e2⟩

end chart

theorem iInter_cons {r : ℕ} (a₀ : HC N) (a : Fin r → HC N) (M : Set (HC N)) :
    M ∩ ⋂ j, Hyp ((Fin.cons a₀ a : Fin (r + 1) → HC N) j) = (M ∩ Hyp a₀) ∩ ⋂ j, Hyp (a j) := by
  ext y
  simp only [Set.mem_inter_iff, Set.mem_iInter, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, and_assoc]

theorem several : ∀ (r : ℕ) (ι : Type) [Countable ι] (d : ι → ℕ) (M : ι → Set (HC N)) (g : ℕ) (G : Set (HC N)),
      (∀ i, IsProjMfd (d i) (M i)) → IsProjMfd g G → G.Nonempty → r ≤ g →
      ∃ a : Fin r → HC N,
        (∀ i, (d i < r → M i ∩ ⋂ j, Hyp (a j) = ∅) ∧ (r ≤ d i → IsProjMfd (d i - r) (M i ∩ ⋂ j, Hyp (a j)))) ∧
        (G ∩ ⋂ j, Hyp (a j)).Nonempty ∧ IsProjMfd (g - r) (G ∩ ⋂ j, Hyp (a j)) := by
  intro r
  induction r with
  | zero =>
    intro ι _ d M g G hM hG hne _
    have e : ∀ X : Set (HC N), X ∩ ⋂ j : Fin 0, Hyp ((fun j => j.elim0 : Fin 0 → HC N) j) = X := by
      intro X; rw [Set.iInter_of_empty, Set.inter_univ]
    refine ⟨fun j => j.elim0, fun i => ⟨fun h => absurd h (Nat.not_lt_zero _), fun _ => ?_⟩, ?_, ?_⟩
    · rw [e]; exact hM i
    · rw [e]; exact hne
    · rw [e]; exact hG
  | succ r ih =>
    intro ι _ d M g G hM hG hne hr
    obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
    obtain ⟨O, hO, hOne, hOG⟩ := meets hG hne
    have hae := (ae_all_iff.2 fun i => bertini (hM i)).and (bertini hG)
    obtain ⟨a₀, ha₀O, ha₀, haG⟩ := (Measure.dense_of_ae hae).inter_open_nonempty O hO hOne
    have hM' : ∀ i, IsProjMfd (d i - 1) (M i ∩ Hyp a₀) := by
      intro i
      rcases Nat.eq_zero_or_pos (d i) with h | h
      · rw [(ha₀ i).1 h]; intro p hp; exact absurd hp (Set.notMem_empty p)
      · exact (ha₀ i).2 (d i - 1) (by omega)
    obtain ⟨a, h1, h2, h3⟩ := ih ι (fun i => d i - 1) (fun i => M i ∩ Hyp a₀) k (G ∩ Hyp a₀) hM' (haG.2 k rfl)
      (hOG a₀ ha₀O) (by omega)
    refine ⟨Fin.cons a₀ a, fun i => ⟨fun h => ?_, fun h => ?_⟩, ?_, ?_⟩
    · rw [iInter_cons]
      rcases Nat.eq_zero_or_pos (d i) with h0 | h0
      · rw [(ha₀ i).1 h0, Set.empty_inter]
      · exact (h1 i).1 (by show d i - 1 < r; omega)
    · rw [iInter_cons]
      have := (h1 i).2 (by show r ≤ d i - 1; omega)
      rwa [show d i - 1 - r = d i - (r + 1) by omega] at this
    · rw [iInter_cons]; exact h2
    · rw [iInter_cons, show k + 1 - (r + 1) = k - r by omega]; exact h3

end OMA.P469900

open OMA.P469900

theorem OMA.solution : type_of% @OMA.S_mo_469900.main := by
  refine ⟨fun N n M hM => bertini hM, fun N ι _ d M g G r h1 h2 h3 h4 => several r ι d M g G h1 h2 h3 h4, ?_⟩
  intro N n R D S s hn hR hD _ hne hS
  obtain ⟨a, h1, h2, h3⟩ := several (n - 2) (Option ℕ) (fun o => o.elim n s) (fun o => o.elim R S) (n - 1) D
    (fun o => by cases o with
      | none => exact hR
      | some j => exact (hS j).1) hD hne (by omega)
  refine ⟨a, ?_, ?_, h2, ?_⟩
  · rw [Set.union_inter_distrib_right, Set.iUnion_inter]
    apply Set.union_eq_self_of_subset_right
    apply Set.iUnion_subset
    intro j
    have := (h1 (some j)).1 (by show s j < n - 2; have := (hS j).2; omega)
    have h4 : S j ∩ ⋂ j, Hyp (a j) = ∅ := this
    rw [h4]; exact Set.empty_subset _
  · have := (h1 none).2 (by show n - 2 ≤ n; omega)
    have h4 : IsProjMfd (n - (n - 2)) (R ∩ ⋂ j, Hyp (a j)) := this
    rwa [show n - (n - 2) = 2 by omega] at h4
  · rwa [show n - 1 - (n - 2) = 1 by omega] at h3
