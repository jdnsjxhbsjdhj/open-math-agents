import OMAStatements.S_mo_142093

open OMA.S_mo_142093
open Set Topology

lemma p142_cov : IsCoveringMap Circle.exp := Circle.isCoveringMap_exp

lemma p142_oq : IsOpenQuotientMap Circle.exp :=
  IsOpenQuotientMap.mk Circle.exp_surjective Circle.exp.continuous
    p142_cov.isLocalHomeomorph.isOpenMap

lemma p142_disc : IsDiscrete ((AddSubgroup.zmultiples (2 * Real.pi) : AddSubgroup ℝ) : Set ℝ) :=
  isDiscrete_iff_discreteTopology.mpr
    (inferInstanceAs (DiscreteTopology (AddSubgroup.zmultiples (2 * Real.pi))))

lemma p142_const {α : Type*} [TopologicalSpace α] [PreconnectedSpace α] (D : α → ℝ)
    (hD : Continuous D) (hm : ∀ a, D a ∈ AddSubgroup.zmultiples (2 * Real.pi)) (a b : α) :
    D a = D b :=
  isPreconnected_univ.constant_of_mapsTo p142_disc hD.continuousOn (fun x _ => hm x)
    (mem_univ a) (mem_univ b)

lemma p142_mem {x y : ℝ} (h : Circle.exp x = Circle.exp y) :
    x - y ∈ AddSubgroup.zmultiples (2 * Real.pi) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  exact AddSubgroup.mem_zmultiples_iff.2 ⟨m, by rw [zsmul_eq_mul]; linarith⟩

lemma p142_int {x : ℝ} (h : x ∈ AddSubgroup.zmultiples (2 * Real.pi)) :
    ∃ n : ℤ, x = n * (2 * Real.pi) := by
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 h
  exact ⟨n, by rw [← hn, zsmul_eq_mul]⟩

lemma p142_cancel {a b : ℤ} (h : (a : ℝ) * (2 * Real.pi) = b * (2 * Real.pi)) : a = b := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  exact_mod_cast mul_right_cancel₀ hpi h

lemma p142_exp_sum {ι : Type} (s : Finset ι) (a : ι → ℝ) :
    Circle.exp (∑ i ∈ s, a i) = ∏ i ∈ s, Circle.exp (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, Circle.exp_add, ih]

section torus

variable {ι : Type} [Fintype ι]

/-- The covering (R)^ι to (S^1)^ι. -/
noncomputable def p142_pe (ι : Type) : C(ι → ℝ, ι → Circle) :=
  ⟨fun x i => Circle.exp (x i), continuous_pi fun i => Circle.exp.continuous.comp (continuous_apply i)⟩

lemma p142_pe_quot : IsQuotientMap (p142_pe ι) :=
  (IsOpenQuotientMap.piMap (fun _ : ι => p142_oq)).isQuotientMap

/-- The lattice vector 2 pi m. -/
noncomputable def p142_sh (m : ι → ℤ) : ι → ℝ := fun i => (m i : ℝ) * (2 * Real.pi)

lemma p142_pe_sh (x : ι → ℝ) (m : ι → ℤ) : p142_pe ι (x + p142_sh m) = p142_pe ι x := by
  funext i
  exact Circle.exp_eq_exp.2 ⟨m i, rfl⟩

lemma p142_pe_sh0 (m : ι → ℤ) : p142_pe ι (p142_sh m) = p142_pe ι 0 := by
  simpa using p142_pe_sh (0 : ι → ℝ) m

lemma p142_sh_add (m m' : ι → ℤ) : p142_sh (m + m') = p142_sh m + p142_sh m' := by
  funext i
  simp only [p142_sh, Pi.add_apply]
  push_cast
  ring

lemma p142_exists_lift (f : C(ι → Circle, Circle)) :
    ∃ L : C(ι → ℝ, ℝ), ∀ x, Circle.exp (L x) = f (p142_pe ι x) := by
  obtain ⟨e, he⟩ := Circle.exp_surjective (f (p142_pe ι 0))
  obtain ⟨L, ⟨-, hL⟩, -⟩ :=
    p142_cov.existsUnique_continuousMap_lifts (f.comp (p142_pe ι)) 0 e he
  exact ⟨L, fun t => congrFun hL t⟩

lemma p142_per (f : C(ι → Circle, Circle)) (L : C(ι → ℝ, ℝ))
    (hL : ∀ x, Circle.exp (L x) = f (p142_pe ι x)) (m : ι → ℤ) :
    ∃ c : ℤ, ∀ x, L (x + p142_sh m) = L x + c * (2 * Real.pi) := by
  have hm : ∀ x, L (x + p142_sh m) - L x ∈ AddSubgroup.zmultiples (2 * Real.pi) := fun x =>
    p142_mem (by rw [hL, hL, p142_pe_sh])
  obtain ⟨n, hn⟩ := p142_int (hm 0)
  refine ⟨n, fun x => ?_⟩
  have := p142_const (fun x => L (x + p142_sh m) - L x)
    ((L.continuous.comp (continuous_add_const _)).sub L.continuous) hm x 0
  linarith

/-- The full shift law of a lift: it is linear on the lattice. -/
lemma p142_lin (f : C(ι → Circle, Circle)) (L : C(ι → ℝ, ℝ))
    (hL : ∀ x, Circle.exp (L x) = f (p142_pe ι x)) :
    ∃ n : ι → ℤ, ∀ (m : ι → ℤ) (x : ι → ℝ),
      L (x + p142_sh m) = L x + ((∑ i, m i * n i : ℤ) : ℝ) * (2 * Real.pi) := by
  classical
  choose c hc using p142_per f L hL
  have hadd : ∀ m m', c (m + m') = c m + c m' := by
    intro m m'
    have h1 := hc (m + m') 0
    have h2 := hc m' (0 + p142_sh m)
    have h3 := hc m 0
    rw [p142_sh_add, ← add_assoc, h2, h3] at h1
    apply p142_cancel
    push_cast
    linarith
  let C : (ι → ℤ) →+ ℤ := AddMonoidHom.mk' c hadd
  refine ⟨fun i => c (Pi.single i 1), fun m x => ?_⟩
  have key : C m = ∑ i, m i * C (Pi.single i 1) := by
    conv_lhs => rw [← Finset.univ_sum_single m]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [show (Pi.single i (m i) : ι → ℤ) = m i • (Pi.single i (1 : ℤ) : ι → ℤ) by
      ext j
      by_cases h : j = i
      · subst h
        simp
      · simp [h], map_zsmul, smul_eq_mul]
  have key' : c m = ∑ i, m i * c (Pi.single i 1) := key
  rw [hc m x, key']

/-- A chosen lift of f along the covering. -/
noncomputable def p142_L (f : C(ι → Circle, Circle)) : C(ι → ℝ, ℝ) :=
  Classical.choose (p142_exists_lift f)

lemma p142_L_spec (f : C(ι → Circle, Circle)) (x : ι → ℝ) :
    Circle.exp (p142_L f x) = f (p142_pe ι x) :=
  Classical.choose_spec (p142_exists_lift f) x

/-- The degree vector of an operation. -/
noncomputable def p142_deg (f : C(ι → Circle, Circle)) : ι → ℤ :=
  Classical.choose (p142_lin f (p142_L f) (p142_L_spec f))

lemma p142_deg_spec (f : C(ι → Circle, Circle)) (m : ι → ℤ) (x : ι → ℝ) :
    p142_L f (x + p142_sh m) = p142_L f x + ((∑ i, m i * p142_deg f i : ℤ) : ℝ) * (2 * Real.pi) :=
  Classical.choose_spec (p142_lin f (p142_L f) (p142_L_spec f)) m x

lemma p142_sum_single [DecidableEq ι] (i : ι) (a : ι → ℤ) (d : ℤ) :
    (∑ j, (Pi.single i d : ι → ℤ) j * a j) = d * a i := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · intro h
    exact absurd (Finset.mem_univ i) h

lemma p142_deg_eq [DecidableEq ι] (f : C(ι → Circle, Circle)) (L : C(ι → ℝ, ℝ))
    (hL : ∀ x, Circle.exp (L x) = f (p142_pe ι x)) (n : ι → ℤ)
    (hn : ∀ i, L (p142_sh (Pi.single i 1)) = L 0 + n i * (2 * Real.pi)) : p142_deg f = n := by
  funext i
  have hm : ∀ x, L x - p142_L f x ∈ AddSubgroup.zmultiples (2 * Real.pi) := fun x =>
    p142_mem (by rw [hL, p142_L_spec])
  have hc := p142_const (fun x => L x - p142_L f x) (L.continuous.sub (p142_L f).continuous) hm
    (p142_sh (Pi.single i 1)) 0
  have h0 := p142_deg_spec f (Pi.single i 1) 0
  rw [zero_add, p142_sum_single] at h0
  have h1 := hn i
  apply p142_cancel
  push_cast at h0
  linarith

lemma p142_deg_mono [DecidableEq ι] (d : ι → ℤ) : p142_deg (mono d) = d := by
  apply p142_deg_eq (mono d) ⟨fun x => ∑ i, (d i : ℝ) * x i,
    continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_apply i))⟩
  · intro x
    show Circle.exp (∑ i, (d i : ℝ) * x i) = ∏ i, (Circle.exp (x i)) ^ d i
    rw [p142_exp_sum]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    exact Circle.exp_intCast_mul (x i) (d i)
  · intro i
    show ∑ j, (d j : ℝ) * p142_sh (Pi.single i 1) j = ∑ j, (d j : ℝ) * (0 : ι → ℝ) j + _
    rw [Finset.sum_eq_single i]
    · simp [p142_sh]
    · intro j _ hj
      simp [p142_sh, hj]
    · intro h
      exact absurd (Finset.mem_univ i) h

lemma p142_hom_deg [DecidableEq ι] {f g : C(ι → Circle, Circle)} (H : f.Homotopy g) :
    p142_deg f = p142_deg g := by
  let Hc : C(unitInterval × (ι → ℝ), Circle) :=
    ⟨fun x => H (x.1, p142_pe ι x.2),
      H.continuous.comp (continuous_fst.prodMk ((p142_pe ι).continuous.comp continuous_snd))⟩
  have h0 : ∀ a, Hc (0, a) = Circle.exp (p142_L f a) := by
    intro a
    show H (0, p142_pe ι a) = _
    rw [H.apply_zero, p142_L_spec]
  let Λ := p142_cov.liftHomotopy Hc (p142_L f) h0
  have hΛ : ∀ x, Circle.exp (Λ x) = Hc x := fun x =>
    congrFun (p142_cov.liftHomotopy_lifts Hc (p142_L f) h0) x
  have hΛ0 : ∀ a, Λ (0, a) = p142_L f a := p142_cov.liftHomotopy_zero Hc (p142_L f) h0
  symm
  apply p142_deg_eq g ⟨fun t => Λ (1, t), Λ.continuous.comp (continuous_const.prodMk continuous_id)⟩
  · intro t
    show Circle.exp (Λ (1, t)) = g (p142_pe ι t)
    rw [hΛ]
    show H (1, p142_pe ι t) = g (p142_pe ι t)
    exact H.apply_one _
  · intro i
    have hm : ∀ s : unitInterval, Λ (s, p142_sh (Pi.single i 1)) - Λ (s, 0) ∈
        AddSubgroup.zmultiples (2 * Real.pi) := by
      intro s
      apply p142_mem
      rw [hΛ, hΛ]
      show H (s, p142_pe ι (p142_sh (Pi.single i 1))) = H (s, p142_pe ι 0)
      rw [p142_pe_sh0]
    have hc := p142_const (fun s : unitInterval => Λ (s, p142_sh (Pi.single i 1)) - Λ (s, 0))
      ((Λ.continuous.comp (continuous_id.prodMk continuous_const)).sub
        (Λ.continuous.comp (continuous_id.prodMk continuous_const))) hm 1 0
    rw [hΛ0, hΛ0] at hc
    have h0' := p142_deg_spec f (Pi.single i 1) 0
    rw [zero_add, p142_sum_single] at h0'
    push_cast at h0'
    show Λ (1, p142_sh (Pi.single i 1)) = Λ (1, 0) + _
    linarith

lemma p142_to_mono (f : C(ι → Circle, Circle)) : f.Homotopic (mono (p142_deg f)) := by
  have hL := p142_L_spec f
  have hd := p142_deg_spec f
  generalize p142_L f = L at hL hd
  generalize p142_deg f = n at hd ⊢
  let φ : (ι → ℝ) → ℝ := fun x => L x - ∑ i, (n i : ℝ) * x i
  have hφ : Continuous φ := L.continuous.sub
    (continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_apply i)))
  have hper : ∀ y x, p142_pe ι y = p142_pe ι x → φ y = φ x := by
    intro y x h
    have hi : ∀ i, ∃ m : ℤ, y i = x i + m * (2 * Real.pi) := fun i =>
      Circle.exp_eq_exp.1 (congrFun h i)
    choose m hm using hi
    have hy : y = x + p142_sh m := funext fun i => hm i
    subst hy
    simp only [φ]
    rw [hd m x]
    simp only [p142_sh, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    push_cast
    rw [Finset.sum_mul]
    have : ∀ i, (n i : ℝ) * ((m i : ℝ) * (2 * Real.pi)) = (m i : ℝ) * (n i : ℝ) * (2 * Real.pi) :=
      fun i => by ring
    simp only [this]
    ring
  let Q : (ι → Circle) → ℝ := fun z => φ (Function.surjInv (p142_pe_quot (ι := ι)).surjective z)
  have hQ : ∀ x, Q (p142_pe ι x) = φ x := fun x =>
    hper _ _ (Function.surjInv_eq (p142_pe_quot (ι := ι)).surjective _)
  have hQc : Continuous Q := by
    rw [(p142_pe_quot (ι := ι)).continuous_iff]
    have : Q ∘ p142_pe ι = φ := funext hQ
    rw [this]
    exact hφ
  have hf : ∀ z, f z = mono n z * Circle.exp (Q z) := by
    intro z
    obtain ⟨x, rfl⟩ := (p142_pe_quot (ι := ι)).surjective z
    rw [hQ, ← hL]
    show Circle.exp (L x) = (∏ i, (Circle.exp (x i)) ^ n i) * Circle.exp (φ x)
    have e1 : (∏ i, (Circle.exp (x i)) ^ n i) = Circle.exp (∑ i, (n i : ℝ) * x i) := by
      rw [p142_exp_sum]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      exact (Circle.exp_intCast_mul (x i) (n i)).symm
    rw [e1, ← Circle.exp_add]
    congr 1
    simp only [φ]
    ring
  refine ⟨{ toFun := fun x => mono n x.2 * Circle.exp ((1 - (x.1 : ℝ)) * Q x.2),
            continuous_toFun := ?_, map_zero_left := ?_, map_one_left := ?_ }⟩
  · exact ((mono n).continuous.comp continuous_snd).mul (Circle.exp.continuous.comp
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (hQc.comp continuous_snd)))
  · intro z
    simp [hf z]
  · intro z
    simp

end torus

lemma p142_deg_ocomp {ι : Type} [Fintype ι] (κ : ι → Type) [∀ i, Fintype (κ i)]
    (f : C(ι → Circle, Circle)) (g : (i : ι) → C(κ i → Circle, Circle)) :
    p142_deg (ocomp f g) = fun p => p142_deg f p.1 * p142_deg (g p.1) p.2 := by
  classical
  let Lh : C((Σ i, κ i) → ℝ, ℝ) := (p142_L f).comp
    ⟨fun x i => p142_L (g i) (fun k => x ⟨i, k⟩),
      continuous_pi fun i => (p142_L (g i)).continuous.comp
        (continuous_pi fun k => continuous_apply _)⟩
  apply p142_deg_eq (ocomp f g) Lh
  · intro x
    show Circle.exp (p142_L f (fun i => p142_L (g i) (fun k => x ⟨i, k⟩))) =
      f (fun i => g i (fun k => p142_pe _ x ⟨i, k⟩))
    rw [p142_L_spec]
    congr 1
    funext i
    show Circle.exp (p142_L (g i) (fun k => x ⟨i, k⟩)) = _
    rw [p142_L_spec]
    rfl
  · rintro ⟨i0, k0⟩
    let y0 : ι → ℝ := fun i => p142_L (g i) 0
    have hy : (fun i => p142_L (g i) (fun k => p142_sh (Pi.single (⟨i0, k0⟩ : Σ i, κ i) 1) ⟨i, k⟩))
        = y0 + p142_sh (Pi.single i0 (p142_deg (g i0) k0)) := by
      funext i
      by_cases hi : i = i0
      · subst hi
        have e : (fun k => p142_sh (Pi.single (⟨i, k0⟩ : Σ i, κ i) 1) ⟨i, k⟩) =
            0 + p142_sh (Pi.single k0 1) := by
          funext k
          by_cases hk : k = k0
          · subst hk
            simp [p142_sh]
          · simp [p142_sh, hk]
        rw [e, p142_deg_spec, p142_sum_single]
        simp [y0, p142_sh]
      · have e : (fun k => p142_sh (Pi.single (⟨i0, k0⟩ : Σ i, κ i) 1) ⟨i, k⟩) = 0 := by
          funext k
          simp [p142_sh, hi]
        rw [e]
        simp [y0, p142_sh, hi]
    have h0 : (fun i => p142_L (g i) (fun k => (0 : (Σ i, κ i) → ℝ) ⟨i, k⟩)) = y0 := rfl
    show p142_L f (fun i => p142_L (g i)
        (fun k => p142_sh (Pi.single (⟨i0, k0⟩ : Σ i, κ i) 1) ⟨i, k⟩)) =
      p142_L f (fun i => p142_L (g i) (fun k => (0 : (Σ i, κ i) → ℝ) ⟨i, k⟩)) + _
    rw [hy, h0, p142_deg_spec, p142_sum_single]
    push_cast
    ring

theorem OMA.solution : type_of% @OMA.S_mo_142093.main := by
  classical
  refine ⟨fun ι _ f => p142_deg f, fun ι _ f g => ⟨fun ⟨H⟩ => p142_hom_deg H, fun h => ?_⟩,
    fun ι _ d => p142_deg_mono d, fun ι _ κ _ f g => p142_deg_ocomp κ f g⟩
  have h1 := p142_to_mono f
  have h2 := p142_to_mono g
  have h' : p142_deg f = p142_deg g := h
  rw [h'] at h1
  exact h1.trans h2.symm
