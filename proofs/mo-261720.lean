import OMAStatements.S_mo_261720

open OMA.S_mo_261720 Filter Topology

namespace W261720

/-- Local holomorphic sections of a submersion. -/
lemma sect {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] {f : E → F} {x₀ : E}
    (hf : AnalyticAt ℂ f x₀) (hs : Function.Surjective (fderiv ℂ f x₀)) :
    ∃ s : F → E, AnalyticAt ℂ s (f x₀) ∧ s (f x₀) = x₀ ∧ ∀ᶠ v in 𝓝 (f x₀), f (s v) = v := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℂ E
  haveI : CompleteSpace F := FiniteDimensional.complete ℂ F
  obtain ⟨R, hR⟩ := (fderiv ℂ f x₀).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hs)
  let φ : F → F := fun v => f (x₀ + R v)
  have ha : AnalyticAt ℂ (fun v : F => x₀ + R v) 0 := analyticAt_const.add (R.analyticAt 0)
  have hf' : AnalyticAt ℂ f (x₀ + R 0) := by simpa using hf
  have hφ : AnalyticAt ℂ φ 0 := AnalyticAt.comp (g := f) (f := fun v : F => x₀ + R v) hf' ha
  have hd : HasFDerivAt φ ((ContinuousLinearEquiv.refl ℂ F : F ≃L[ℂ] F) : F →L[ℂ] F) 0 := by
    have h1 : HasFDerivAt (fun v : F => x₀ + R v) R 0 := R.hasFDerivAt.const_add x₀
    have h2 : HasFDerivAt f (fderiv ℂ f x₀) (x₀ + R 0) := by
      simpa using hf.differentiableAt.hasFDerivAt
    have h3 := h2.comp (0 : F) h1
    rw [hR] at h3
    exact h3
  have hst : HasStrictFDerivAt φ ((ContinuousLinearEquiv.refl ℂ F : F ≃L[ℂ] F) : F →L[ℂ] F) 0 := by
    have := hφ.hasStrictFDerivAt
    rwa [hd.fderiv] at this
  have e0 : φ 0 = f x₀ := by simp [φ]
  have hinv : AnalyticAt ℂ (hφ.contDiffAt.localInverse (n := ⊤) hd (by simp)) (φ 0) :=
    (ContDiffAt.to_localInverse (hφ.contDiffAt (n := ⊤)) hd (by simp)).analyticAt
  have hinv0 : hφ.contDiffAt.localInverse (n := ⊤) hd (by simp) (φ 0) = 0 :=
    ContDiffAt.localInverse_apply_image _ hd _
  have hr : ∀ᶠ v in 𝓝 (φ 0), φ (hφ.contDiffAt.localInverse (n := ⊤) hd (by simp) v) = v :=
    HasStrictFDerivAt.eventually_right_inverse _
  set j := hφ.contDiffAt.localInverse (n := ⊤) hd (by simp) with hj
  rw [e0] at hinv hinv0 hr
  refine ⟨fun v => x₀ + R (j v), ?_, by simp [hinv0], hr⟩
  exact analyticAt_const.add ((R.analyticAt _).comp hinv)

lemma sect' {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] {f : E → F} {U : Set E}
    (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U) {x₀ : E} (hx : x₀ ∈ U)
    (hs : Function.Surjective (fderiv ℂ f x₀)) :
    ∃ (s : F → E) (W : Set F), IsOpen W ∧ f x₀ ∈ W ∧ AnalyticOnNhd ℂ s W ∧
      ∀ v ∈ W, s v ∈ U ∧ f (s v) = v := by
  obtain ⟨s, h1, h2, h3⟩ := sect (hf x₀ hx) hs
  have h4 : ∀ᶠ v in 𝓝 (f x₀), s v ∈ U := h1.continuousAt (by rw [h2]; exact hU.mem_nhds hx)
  obtain ⟨W, hW, hWo, hm⟩ := eventually_nhds_iff.1 ((h1.eventually_analyticAt.and h4).and h3)
  exact ⟨s, W, hWo, hm, fun v hv => (hW v hv).1.1, fun v hv => ⟨(hW v hv).1.2, (hW v hv).2⟩⟩

lemma im_open {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] {f : E → F} {U : Set E}
    (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U)
    (hs : ∀ x ∈ U, Function.Surjective (fderiv ℂ f x)) : IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨s, W, hW, hm, -, h⟩ := sect' hU hf hx (hs x hx)
  exact mem_of_superset (hW.mem_nhds hm) fun v hv => ⟨s v, (h v hv).1, (h v hv).2⟩

/-- Descent of functions along a submersion, on an open part `W` of the base. -/
lemma desc {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] {f : E → F} {U : Set E}
    (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U) {x₀ : E} (hx : x₀ ∈ U)
    (hs : Function.Surjective (fderiv ℂ f x₀)) {h : E → ℂ} (hh : AnalyticAt ℂ h x₀)
    {g : F → ℂ} (hg : ∀ z ∈ U, g (f z) = h z) : AnalyticAt ℂ g (f x₀) := by
  obtain ⟨s, h1, h2, h3⟩ := sect (hf x₀ hx) hs
  have h4 : ∀ᶠ v in 𝓝 (f x₀), s v ∈ U := h1.continuousAt (by rw [h2]; exact hU.mem_nhds hx)
  have h5 : AnalyticAt ℂ (fun v => h (s v)) (f x₀) :=
    AnalyticAt.comp (g := h) (by rw [h2]; exact hh) h1
  refine h5.congr ?_
  filter_upwards [h3, h4] with v hv hv'
  rw [← hg _ hv', hv]

open Classical in
/-- The descended map, by choice of a point in the fibre. -/
noncomputable def low {E F T : Type} [Inhabited T] (f : E → F) (U : Set E) (h : E → T) (v : F) : T :=
  if hv : ∃ x ∈ U, f x = v then h hv.choose else default

lemma low_eq {E F T : Type} [Inhabited T] {f : E → F} {U : Set E} {h : E → T}
    (hc : ∀ x ∈ U, ∀ y ∈ U, f x = f y → h x = h y) {x : E} (hx : x ∈ U) :
    low f U h (f x) = h x := by
  have hv : ∃ y ∈ U, f y = f x := ⟨x, hx, rfl⟩
  rw [low, dif_pos hv]
  exact hc _ hv.choose_spec.1 _ hx hv.choose_spec.2

theorem ramified (U : Set ℂ) (f h : ℂ → ℂ) (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U)
    (hn : ∀ z ∈ U, ¬ ∀ᶠ w in 𝓝 z, f w = f z) (hh : AnalyticOnNhd ℂ h U)
    (hc : ∀ z ∈ U, ∀ w ∈ U, f z = f w → h z = h w) :
    IsOpen (f '' U) ∧ ∃ g : ℂ → ℂ, (AnalyticOnNhd ℂ g (f '' U) ∧ ∀ z ∈ U, g (f z) = h z) ∧
        ∀ g' : ℂ → ℂ, (∀ z ∈ U, g' (f z) = h z) → Set.EqOn g' g (f '' U) := by
  have hmap : ∀ z ∈ U, map f (𝓝 z) = 𝓝 (f z) := fun z hz =>
    le_antisymm (hf z hz).continuousAt
      ((hf z hz).eventually_constant_or_nhds_le_map_nhds.resolve_left (hn z hz))
  have hg : ∀ z ∈ U, low f U h (f z) = h z := fun z hz => low_eq hc hz
  refine ⟨?_, low f U h, ⟨?_, hg⟩, ?_⟩
  · rw [isOpen_iff_mem_nhds]
    rintro _ ⟨z, hz, rfl⟩
    rw [← hmap z hz]
    exact image_mem_map (hU.mem_nhds hz)
  · rintro _ ⟨z₀, hz₀, rfl⟩
    have hd : ∀ᶠ z in 𝓝[≠] z₀, deriv f z ≠ 0 := by
      rcases (hf z₀ hz₀).deriv.eventually_eq_zero_or_eventually_ne_zero with h0 | h0
      · exfalso
        apply hn z₀ hz₀
        obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1
          (h0.and ((hf z₀ hz₀).eventually_analyticAt))
        refine Metric.eventually_nhds_iff_ball.2 ⟨ε, hε, fun w hw => ?_⟩
        exact (convex_ball z₀ ε).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
          (fun x hx => (hb x hx).2.differentiableAt.differentiableWithinAt)
          (fun x hx => by
            rw [fderivWithin_of_isOpen Metric.isOpen_ball hx]
            ext
            simpa using (hb x hx).1)
          hw (Metric.mem_ball_self hε)
      · exact h0
    refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_
    · have h1 : ∀ᶠ z in 𝓝 z₀, z ≠ z₀ → DifferentiableAt ℂ (low f U h) (f z) := by
        filter_upwards [eventually_nhdsWithin_iff.1 hd, hU.mem_nhds hz₀] with z hz hzU hne
        refine (desc hU hf hzU ?_ (hh z hzU) hg).differentiableAt
        intro y
        refine ⟨y / deriv f z, ?_⟩
        rw [← mul_one (y / deriv f z), ← smul_eq_mul, map_smul, fderiv_apply_one_eq_deriv, smul_eq_mul,
          div_mul_cancel₀ _ (hz hne)]
      rw [eventually_nhdsWithin_iff, ← hmap z₀ hz₀, eventually_map]
      filter_upwards [h1] with z hz hne
      exact hz (by rintro rfl; exact hne rfl)
    · rw [ContinuousAt, ← hmap z₀ hz₀, tendsto_map'_iff, hg z₀ hz₀]
      refine (hh z₀ hz₀).continuousAt.tendsto.congr' ?_
      filter_upwards [hU.mem_nhds hz₀] with z hz
      exact (hg z hz).symm
  · rintro g' h' _ ⟨z, hz, rfl⟩
    rw [h' z hz, hg z hz]

lemma holMat_mul {n p q r : ℕ} {U : Set (Aff n)} {M : Aff n → Matrix (Fin p) (Fin q) ℂ}
    {N : Aff n → Matrix (Fin q) (Fin r) ℂ} (hM : HolMat U M) (hN : HolMat U N) :
    HolMat U (fun x => M x * N x) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Finset.analyticOnNhd_fun_sum _ fun k _ => (hM i k).mul (hN k j)

lemma full {n m : ℕ} (U : Set (Aff n)) (f : Aff n → Aff m) (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) (hs : ∀ x ∈ U, Function.Surjective (fderiv ℂ f x))
    (p q : ℕ) (M : Aff n → Matrix (Fin p) (Fin q) ℂ) (hM : HolMat U M)
    (hc : ∀ x ∈ U, ∀ y ∈ U, f x = f y → M x = M y) :
    ∃ N : Aff m → Matrix (Fin p) (Fin q) ℂ, (HolMat (f '' U) N ∧ ∀ x ∈ U, N (f x) = M x) ∧
          ∀ N' : Aff m → Matrix (Fin p) (Fin q) ℂ, (∀ x ∈ U, N' (f x) = M x) →
            Set.EqOn N' N (f '' U) := by
  have hg : ∀ z ∈ U, low f U M (f z) = M z := fun z hz => low_eq hc hz
  refine ⟨low f U M, ⟨?_, hg⟩, ?_⟩
  · rintro i j _ ⟨x, hx, rfl⟩
    exact desc hU hf hx (hs x hx) (hM i j x hx) fun z hz => by rw [hg z hz]
  · rintro g' h' _ ⟨z, hz, rfl⟩
    rw [h' z hz, hg z hz]

lemma eff {n m : ℕ} (U : Set (Aff n)) (f : Aff n → Aff m) (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) (hs : ∀ x ∈ U, Function.Surjective (fderiv ℂ f x))
    (r : ℕ) (G : Aff n → Aff n → Matrix (Fin r) (Fin r) ℂ) (hG : DescentDatum U f r G)
    (v : Aff m) (hv : v ∈ f '' U) : ∃ W : Set (Aff m), IsOpen W ∧ v ∈ W ∧ W ⊆ f '' U ∧
          ∃ A B : Aff n → Matrix (Fin r) (Fin r) ℂ,
            HolMat (U ∩ f ⁻¹' W) A ∧ HolMat (U ∩ f ⁻¹' W) B ∧
            (∀ x ∈ U ∩ f ⁻¹' W, A x * B x = 1 ∧ B x * A x = 1) ∧
            (∀ x ∈ U ∩ f ⁻¹' W, ∀ y ∈ U ∩ f ⁻¹' W, f x = f y → G x y = A x * B y) ∧
            ∀ W' ⊆ W, IsOpen W' → ∀ s : Aff n → Matrix (Fin r) (Fin 1) ℂ, HolMat (U ∩ f ⁻¹' W') s →
              (∀ x ∈ U ∩ f ⁻¹' W', ∀ y ∈ U ∩ f ⁻¹' W', f x = f y → s x = G x y * s y) →
              ∃ c : Aff m → Matrix (Fin r) (Fin 1) ℂ,
                (HolMat W' c ∧ ∀ x ∈ U ∩ f ⁻¹' W', s x = A x * c (f x)) ∧
                ∀ c' : Aff m → Matrix (Fin r) (Fin 1) ℂ,
                  (∀ x ∈ U ∩ f ⁻¹' W', s x = A x * c' (f x)) → Set.EqOn c' c W' := by
  obtain ⟨x₀, hx₀, rfl⟩ := hv
  obtain ⟨s, W, hW, hm, hsa, hsW⟩ := sect' hU hf hx₀ (hs x₀ hx₀)
  have hopen : ∀ W' : Set (Aff m), IsOpen W' → IsOpen (U ∩ f ⁻¹' W') := fun W' h =>
    hf.continuousOn.isOpen_inter_preimage hU h
  have hid : AnalyticOnNhd ℂ (fun x : Aff n => x) (U ∩ f ⁻¹' W) := analyticOnNhd_id
  have hsf : AnalyticOnNhd ℂ (fun x => s (f x)) (U ∩ f ⁻¹' W) := fun x hx =>
    AnalyticAt.comp (g := s) (hsa _ hx.2) (hf x hx.1)
  have hA : HolMat (U ∩ f ⁻¹' W) (fun x => G x (s (f x))) :=
    hG.holomorphic n _ _ _ (hopen W hW) hid hsf fun x hx =>
      ⟨hx.1, (hsW _ hx.2).1, (hsW _ hx.2).2.symm⟩
  have hB : HolMat (U ∩ f ⁻¹' W) (fun x => G (s (f x)) x) :=
    hG.holomorphic n _ _ _ (hopen W hW) hsf hid fun x hx =>
      ⟨(hsW _ hx.2).1, hx.1, (hsW _ hx.2).2⟩
  have hAB : ∀ x ∈ U ∩ f ⁻¹' W, G x (s (f x)) * G (s (f x)) x = 1 ∧
      G (s (f x)) x * G x (s (f x)) = 1 := by
    intro x hx
    obtain ⟨h1, h2⟩ := hsW _ hx.2
    exact ⟨by rw [hG.cocycle x hx.1 _ h1 x hx.1 h2.symm h2, hG.unit x hx.1],
      by rw [hG.cocycle _ h1 x hx.1 _ h1 h2 h2.symm, hG.unit _ h1]⟩
  have hfac : ∀ x ∈ U ∩ f ⁻¹' W, ∀ y ∈ U ∩ f ⁻¹' W, f x = f y →
      G x y = G x (s (f x)) * G (s (f y)) y := by
    intro x hx y hy hxy
    obtain ⟨h1, h2⟩ := hsW _ hx.2
    rw [← hxy, hG.cocycle x hx.1 _ h1 y hy.1 h2.symm (h2.trans hxy)]
  refine ⟨W, hW, hm, fun v hv => ⟨s v, (hsW v hv).1, (hsW v hv).2⟩, fun x => G x (s (f x)),
    fun x => G (s (f x)) x, hA, hB, hAB, hfac, ?_⟩
  intro W' hWW hW' σ hσ hσc
  have hsub : U ∩ f ⁻¹' W' ⊆ U ∩ f ⁻¹' W := fun x hx => ⟨hx.1, hWW hx.2⟩
  have himg : f '' (U ∩ f ⁻¹' W') = W' := by
    ext v; constructor
    · rintro ⟨x, hx, rfl⟩; exact hx.2
    · intro hv
      obtain ⟨h1, h2⟩ := hsW v (hWW hv)
      exact ⟨s v, ⟨h1, by rw [Set.mem_preimage, h2]; exact hv⟩, h2⟩
  obtain ⟨c, ⟨hc1, hc2⟩, hc3⟩ := full (U ∩ f ⁻¹' W') f (hopen W' hW') (hf.mono Set.inter_subset_left)
    (fun x hx => hs x hx.1) r 1 (fun x => G (s (f x)) x * σ x)
    (holMat_mul (fun i j => (hB i j).mono hsub) hσ) (by
      intro x hx y hy hxy
      obtain ⟨h1, h2⟩ := hsW _ (hsub hx).2
      rw [hσc x hx y hy hxy, ← Matrix.mul_assoc, hG.cocycle _ h1 x hx.1 y hy.1 h2 hxy, hxy])
  rw [himg] at hc1 hc3
  refine ⟨c, ⟨hc1, ?_⟩, ?_⟩
  · intro x hx
    rw [hc2 x hx, ← Matrix.mul_assoc, (hAB x (hsub hx)).1, Matrix.one_mul]
  · intro c' hc'
    refine hc3 c' fun x hx => ?_
    rw [hc' x hx, ← Matrix.mul_assoc, (hAB x (hsub hx)).2, Matrix.one_mul]

theorem tensor : ¬ ∃ (N : ℕ) (f g : Fin N → ℂ → ℂ), ∀ z w : ℂ,
    Complex.exp (z * w) = ∑ i, f i z * g i w := by
  rintro ⟨N, f, g, h⟩
  let a : Fin (N + 1) → ℂ := fun j => Complex.exp (j : ℕ)
  let F : Matrix (Fin (N + 1)) (Fin N) ℂ := fun j i => f i (j : ℕ)
  let H : Matrix (Fin N) (Fin (N + 1)) ℂ := fun i k => g i (k : ℕ)
  have e : Matrix.vandermonde a = F * H := by
    ext j k
    rw [Matrix.vandermonde_apply, Matrix.mul_apply, ← h, ← Complex.exp_nat_mul, mul_comm]
  have hdet : (Matrix.vandermonde a).det ≠ 0 := by
    rw [Matrix.det_vandermonde_ne_zero_iff]
    intro i j hij
    have h1 : Real.exp ((i : ℕ) : ℝ) = Real.exp ((j : ℕ) : ℝ) := by
      have h2 : Complex.exp ((i : ℕ) : ℂ) = Complex.exp ((j : ℕ) : ℂ) := hij
      apply Complex.ofReal_injective
      push_cast
      exact h2
    exact Fin.ext (by exact_mod_cast Real.exp_injective h1)
  have h1 : (Matrix.vandermonde a).rank = N + 1 := by
    rw [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)),
      Fintype.card_fin]
  have h2 : (F * H).rank ≤ N := (Matrix.rank_mul_le_left F H).trans (Matrix.rank_le_width F)
  rw [← e, h1] at h2
  omega

end W261720

theorem OMA.solution : type_of% @OMA.S_mo_261720.main :=
  ⟨W261720.ramified, fun _ _ U f hU hf hs => ⟨W261720.im_open hU hf hs, W261720.full U f hU hf hs,
    W261720.eff U f hU hf hs⟩, W261720.tensor⟩
