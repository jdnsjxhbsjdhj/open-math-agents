import OMAStatements.S_mo_404085

namespace OMA.P_mo_404085

open OMA.S_mo_404085

section Part1_TopologicalBundle

lemma contractible_c3_and_c : ContractibleSpace (Fin 3 → ℂ) ∧ ContractibleSpace ℂ :=
  ⟨inferInstance, inferInstance⟩

lemma fiber_homeomorph_of_triv
    {E B F : Type} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace F]
    (f : E → B) (e : E ≃ₜ B × F) (he : ∀ x : E, (e x).1 = f x) (c : B) :
    Nonempty ({x : E // f x = c} ≃ₜ F) := by
  refine ⟨{
    toFun := fun x => (e x.1).2
    invFun := fun y => ⟨e.symm (c, y), by
      have h := he (e.symm (c, y))
      simpa using h.symm⟩
    left_inv := fun x => by
      apply Subtype.ext
      dsimp only
      have h1 : (e x.1).1 = c := (he x.1).trans x.2
      have hpair : (c, (e x.1).2) = e x.1 := Prod.ext h1.symm rfl
      rw [hpair, e.symm_apply_apply]
    right_inv := fun y => by simp
    continuous_toFun := continuous_snd.comp (e.continuous.comp continuous_subtype_val)
    continuous_invFun := Continuous.subtype_mk
      (e.continuous_symm.comp (continuous_const.prodMk continuous_id))
      (fun y => by have h := he (e.symm (c, y)); simpa using h.symm)
  }⟩

lemma bundle_fibers_and_contractible
    (E B F : Type) [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace F]
    [ContractibleSpace E] (f : E → B) (e : E ≃ₜ B × F) (he : ∀ x : E, (e x).1 = f x) :
    (∀ c : B, Nonempty ({x : E // f x = c} ≃ₜ F)) ∧
    (∀ c₁ c₂ : B, Nonempty ({x : E // f x = c₁} ≃ₜ {x : E // f x = c₂})) ∧
    (Nonempty B → ContractibleSpace F ∧ PathConnectedSpace F) := by
  have hfib : ∀ c : B, Nonempty ({x : E // f x = c} ≃ₜ F) :=
    fun c => fiber_homeomorph_of_triv f e he c
  refine ⟨hfib, ?_, ?_⟩
  · intro c₁ c₂
    rcases hfib c₁ with ⟨h1⟩
    rcases hfib c₂ with ⟨h2⟩
    exact ⟨h1.trans h2.symm⟩
  · rintro ⟨b₀⟩
    have hE_he := ContractibleSpace.hequiv_unit E
    -- Build direct HomotopyEquiv F PUnit via section y ↦ e.symm (b₀, y) and retraction x ↦ (e x).2
    have hF_contr : ContractibleSpace F := by
      let r : C(E, F) := ⟨fun x => (e x).2, continuous_snd.comp e.continuous⟩
      let s : C(F, E) := ⟨fun y => e.symm (b₀, y),
        e.continuous_symm.comp (continuous_const.prodMk continuous_id)⟩
      have hrs : ∀ y : F, r (s y) = y := fun y => by simp [r, s]
      obtain ⟨H⟩ := ContractibleSpace.hequiv_unit E
      let x₀ : E := H.invFun PUnit.unit
      have hid : ContinuousMap.Homotopic (ContinuousMap.id E) (ContinuousMap.const E x₀) := by
        have hcomp : ContinuousMap.Homotopic (H.invFun.comp H.toFun) (ContinuousMap.id E) := H.left_inv
        have hconst : H.invFun.comp H.toFun = ContinuousMap.const E x₀ := by
          ext x; rfl
        rw [hconst] at hcomp
        exact hcomp.symm
      obtain ⟨hE⟩ := hid
      let hF : ContinuousMap.Homotopy (ContinuousMap.id F) (ContinuousMap.const F (r x₀)) := {
        toFun := fun p => r (hE (p.1, s p.2))
        continuous_toFun := r.continuous.comp
          (hE.continuous.comp (continuous_fst.prodMk (s.continuous.comp continuous_snd)))
        map_zero_left := fun y => by simp [hE.map_zero_left, hrs]
        map_one_left := fun y => by simp [hE.map_one_left]
      }
      have hleft : ContinuousMap.Homotopic
          ((ContinuousMap.const Unit (r x₀)).comp (ContinuousMap.const F ()))
          (ContinuousMap.id F) := by
        have hc : (ContinuousMap.const Unit (r x₀)).comp (ContinuousMap.const F ()) =
            ContinuousMap.const F (r x₀) := by ext; rfl
        rw [hc]
        exact ContinuousMap.Homotopic.symm ⟨hF⟩
      have hright : ContinuousMap.Homotopic
          ((ContinuousMap.const F ()).comp (ContinuousMap.const Unit (r x₀)))
          (ContinuousMap.id Unit) := by
        have hc : (ContinuousMap.const F ()).comp (ContinuousMap.const Unit (r x₀)) =
            ContinuousMap.id Unit := by ext
        rw [hc]
      refine ContractibleSpace.mk ⟨{
        toFun := ContinuousMap.const F ()
        invFun := ContinuousMap.const Unit (r x₀)
        left_inv := hleft
        right_inv := hright
      }⟩
    exact ⟨hF_contr, inferInstance⟩

end Part1_TopologicalBundle

section Part2_TriangularTrivialization

private lemma eval_lift23 (g : MvPolynomial (Fin 2) ℂ) (x : Fin 3 → ℂ) :
    MvPolynomial.eval x (lift23 g) =
      MvPolynomial.eval (fun i : Fin 2 => match i with | ⟨0, _⟩ => x 1 | ⟨1, _⟩ => x 2) g := by
  unfold lift23
  induction g using MvPolynomial.induction_on with
  | C c => simp
  | add p q ihp ihq => simp only [map_add, ihp, ihq]
  | mul_X p i ih =>
    simp only [map_mul, MvPolynomial.aeval_X, ih]
    fin_cases i <;> simp

private lemma continuous_mvPoly_eval {n : ℕ} (p : MvPolynomial (Fin n) ℂ) :
    Continuous (fun x : Fin n → ℂ => MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.eval_C]
    exact continuous_const
  | add p q ihp ihq =>
    simp only [map_add]
    exact Continuous.add ihp ihq
  | mul_X p i ih =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact Continuous.mul ih (continuous_apply i)

lemma triPoly_trivialization (a : ℂ) (g : MvPolynomial (Fin 2) ℂ) (ha : a ≠ 0) :
    (∃ Φ : (Fin 3 → ℂ) ≃ₜ ℂ × (Fin 2 → ℂ),
      ∀ x : Fin 3 → ℂ, (Φ x).1 = MvPolynomial.eval x (triPoly a g)) ∧
    (∀ c : ℂ, Nonempty ({x : Fin 3 → ℂ // MvPolynomial.eval x (triPoly a g) = c} ≃ₜ (Fin 2 → ℂ))) ∧
    (∀ c : ℂ, Nonempty
      ((MvPolynomial (Fin 3) ℂ ⧸ Ideal.span {triPoly a g - MvPolynomial.C c}) ≃ₐ[ℂ]
        MvPolynomial (Fin 2) ℂ)) := by
  let proj2 : (Fin 3 → ℂ) → (Fin 2 → ℂ) :=
    fun x i => match i with | ⟨0, _⟩ => x 1 | ⟨1, _⟩ => x 2
  have hproj2_cont : Continuous proj2 := by
    refine continuous_pi (fun i => ?_)
    fin_cases i
    · exact continuous_apply (1 : Fin 3)
    · exact continuous_apply (2 : Fin 3)
  let Φ : (Fin 3 → ℂ) ≃ₜ ℂ × (Fin 2 → ℂ) := {
    toFun := fun x => (MvPolynomial.eval x (triPoly a g), proj2 x)
    invFun := fun p i => match i with
      | ⟨0, _⟩ => a⁻¹ * (p.1 - MvPolynomial.eval p.2 g)
      | ⟨1, _⟩ => p.2 0
      | ⟨2, _⟩ => p.2 1
    left_inv := fun x => by
      ext i
      fin_cases i
      · change a⁻¹ * (MvPolynomial.eval x (triPoly a g) - MvPolynomial.eval (proj2 x) g) = x 0
        unfold triPoly
        simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, eval_lift23]
        change a⁻¹ * (a * x 0 + MvPolynomial.eval (proj2 x) g - MvPolynomial.eval (proj2 x) g) = x 0
        field_simp [ha]
        ring
      · rfl
      · rfl
    right_inv := fun ⟨c, y⟩ => by
      ext
      · change MvPolynomial.eval _ (triPoly a g) = c
        unfold triPoly
        simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, eval_lift23]
        have hy : (fun i : Fin 2 => match i with
            | ⟨0, _⟩ => y 0
            | ⟨1, _⟩ => y 1) = y := by
          ext i; fin_cases i <;> rfl
        change a * (a⁻¹ * (c - MvPolynomial.eval y g)) +
          MvPolynomial.eval (fun i : Fin 2 => match i with | ⟨0, _⟩ => y 0 | ⟨1, _⟩ => y 1) g = c
        rw [hy]
        field_simp [ha]
        ring
      · rename_i i
        fin_cases i <;> rfl
    continuous_toFun := (continuous_mvPoly_eval (triPoly a g)).prodMk hproj2_cont
    continuous_invFun := by
      refine continuous_pi (fun i => ?_)
      fin_cases i
      · exact continuous_const.mul
          (continuous_fst.sub ((continuous_mvPoly_eval g).comp continuous_snd))
      · exact (continuous_apply (0 : Fin 2)).comp continuous_snd
      · exact (continuous_apply (1 : Fin 2)).comp continuous_snd
  }
  refine ⟨⟨Φ, fun _ => rfl⟩, ?_, ?_⟩
  · intro c
    exact fiber_homeomorph_of_triv (fun x => MvPolynomial.eval x (triPoly a g)) Φ (fun _ => rfl) c
  · intro c
    let I : Ideal (MvPolynomial (Fin 3) ℂ) := Ideal.span {triPoly a g - MvPolynomial.C c}
    let φ : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
      MvPolynomial.aeval fun i : Fin 3 =>
        match i with
        | ⟨0, _⟩ => MvPolynomial.C a⁻¹ * (MvPolynomial.C c - g)
        | ⟨1, _⟩ => MvPolynomial.X (0 : Fin 2)
        | ⟨2, _⟩ => MvPolynomial.X (1 : Fin 2)
    have hφ_lift23 : ∀ p : MvPolynomial (Fin 2) ℂ, φ (lift23 p) = p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C r => simp [φ, lift23]
      | add p q ihp ihq => simp [map_add, ihp, ihq]
      | mul_X p i ih =>
        simp only [map_mul, ih]
        fin_cases i <;> simp [φ, lift23]
    have hφ_ker : ∀ p ∈ I, φ p = 0 := by
      intro p hp
      rw [Ideal.mem_span_singleton] at hp
      rcases hp with ⟨q, rfl⟩
      rw [map_mul]
      have hgen : φ (triPoly a g - MvPolynomial.C c) = 0 := by
        unfold triPoly
        simp only [map_sub, map_add, map_mul, hφ_lift23, φ, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
        change MvPolynomial.C a * (MvPolynomial.C a⁻¹ * (MvPolynomial.C c - g)) + g - MvPolynomial.C c = 0
        rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul]
        ring
      rw [hgen, zero_mul]
    let toF : (MvPolynomial (Fin 3) ℂ ⧸ I) →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
      Ideal.Quotient.liftₐ I φ hφ_ker
    let invF : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] (MvPolynomial (Fin 3) ℂ ⧸ I) :=
      (Ideal.Quotient.mkₐ ℂ I).comp lift23
    have hright : ∀ p : MvPolynomial (Fin 2) ℂ, toF (invF p) = p := by
      intro p
      change φ (lift23 p) = p
      exact hφ_lift23 p
    have hleft : ∀ q : MvPolynomial (Fin 3) ℂ ⧸ I, invF (toF q) = q := by
      intro q
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
      change invF (φ p) = Ideal.Quotient.mkₐ ℂ I p
      have hcomp : invF.comp φ = Ideal.Quotient.mkₐ ℂ I := by
        apply MvPolynomial.algHom_ext
        intro i
        fin_cases i
        · simp only [AlgHom.comp_apply, invF, φ, MvPolynomial.aeval_X]
          have hlift : lift23 (MvPolynomial.C a⁻¹ * (MvPolynomial.C c - g)) =
              MvPolynomial.C a⁻¹ * (MvPolynomial.C c - lift23 g) := by
            simp only [map_mul, map_sub, lift23, MvPolynomial.aeval_C]
            rfl
          rw [hlift]
          change Ideal.Quotient.mk I
            (MvPolynomial.C a⁻¹ * (MvPolynomial.C c - lift23 g)) =
            Ideal.Quotient.mk I (MvPolynomial.X (0 : Fin 3))
          rw [Ideal.Quotient.eq]
          rw [Ideal.mem_span_singleton]
          refine ⟨-MvPolynomial.C a⁻¹, ?_⟩
          unfold triPoly
          have ha1 : MvPolynomial.C a⁻¹ * MvPolynomial.C a = (1 : MvPolynomial (Fin 3) ℂ) := by
            rw [← map_mul, inv_mul_cancel₀ ha, map_one]
          calc MvPolynomial.C a⁻¹ * (MvPolynomial.C c - lift23 g) - MvPolynomial.X 0
              = MvPolynomial.C a⁻¹ * MvPolynomial.C c - MvPolynomial.C a⁻¹ * lift23 g -
                  (MvPolynomial.C a⁻¹ * MvPolynomial.C a) * MvPolynomial.X 0 := by rw [ha1, one_mul]; ring
            _ = (MvPolynomial.C a * MvPolynomial.X 0 + lift23 g - MvPolynomial.C c) *
                  (-MvPolynomial.C a⁻¹) := by ring
        · simp [invF, φ, lift23]
        · simp [invF, φ, lift23]
      exact AlgHom.congr_fun hcomp p
    exact ⟨AlgEquiv.ofAlgHom toF invF (AlgHom.ext hright) (AlgHom.ext hleft)⟩

end Part2_TriangularTrivialization

section Part3_ObstructionsAndRigidity

lemma homog_critical_at_zero (d : ℕ) (f : MvPolynomial (Fin 3) ℂ)
    (hd : 2 ≤ d) (hhom : IsHomogDeg d f) (i : Fin 3) :
    MvPolynomial.eval 0 (MvPolynomial.pderiv i f) = 0 := by
  rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq, MvPolynomial.coeff_pderiv]
  have hnotmem : Finsupp.single i 1 ∉ f.support := by
    intro hmem
    have hsum := hhom (Finsupp.single i 1) hmem
    have h1 : ∑ j : Fin 3, (Finsupp.single i 1) j = 1 := by
      simp [Finsupp.single_apply]
    omega
  have hcoeff0 : MvPolynomial.coeff (Finsupp.single i 1) f = 0 :=
    MvPolynomial.notMem_support_iff.mp hnotmem
  simp [hcoeff0]

private lemma poly_unit_eq_C {R : Type*} [CommRing R] [IsDomain R] (u : Polynomial R)
    (hu : IsUnit u) : ∃ r : R, IsUnit r ∧ u = Polynomial.C r := by
  rcases hu with ⟨⟨u', v, huv, hvu⟩, rfl⟩
  have hu0 : u' ≠ 0 := by intro h; rw [h, zero_mul] at huv; exact zero_ne_one huv
  have hv0 : v ≠ 0 := by intro h; rw [h, mul_zero] at huv; exact zero_ne_one huv
  have hdeg : u'.natDegree + v.natDegree = 0 := by
    rw [← Polynomial.natDegree_mul hu0 hv0, huv, Polynomial.natDegree_one]
  have hdu : u'.natDegree = 0 := by omega
  have hdv : v.natDegree = 0 := by omega
  have huC : u' = Polynomial.C (u'.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdu
  have hvC : v = Polynomial.C (v.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdv
  refine ⟨u'.coeff 0, ?_, huC⟩
  have hmul : u'.coeff 0 * v.coeff 0 = 1 := by
    have := congrArg (fun p => Polynomial.coeff p 0) huv
    rw [huC, hvC, ← Polynomial.C_mul, Polynomial.coeff_C_zero, Polynomial.coeff_one_zero] at this
    exact this
  exact isUnit_iff_exists_inv.mpr ⟨v.coeff 0, hmul⟩

lemma mvPoly_unit_eq_C :
    ∀ (n : ℕ) (u : (MvPolynomial (Fin n) ℂ)ˣ),
      ∃ c : ℂ, c ≠ 0 ∧ (u : MvPolynomial (Fin n) ℂ) = MvPolynomial.C c := by
  intro n
  induction n with
  | zero =>
    intro u
    let e := MvPolynomial.isEmptyAlgEquiv ℂ (Fin 0)
    have h : (u : MvPolynomial (Fin 0) ℂ) = MvPolynomial.C (e u) := by
      have := e.symm_apply_apply (u : MvPolynomial (Fin 0) ℂ)
      exact this.symm
    have hne : e u ≠ 0 := by
      intro h0
      have hu0 : (u : MvPolynomial (Fin 0) ℂ) = 0 := by rw [h, h0, map_zero]
      exact u.ne_zero hu0
    exact ⟨e u, hne, h⟩
  | succ m ih =>
    intro u
    let e := MvPolynomial.finSuccEquiv ℂ m
    have hu_unit : IsUnit (e (u : MvPolynomial (Fin (m + 1)) ℂ)) := u.isUnit.map e.toRingHom
    obtain ⟨r, hr_unit, hr_eq⟩ := poly_unit_eq_C (e u) hu_unit
    rcases hr_unit with ⟨ru, rfl⟩
    obtain ⟨c, hcne, hceq⟩ := ih ru
    refine ⟨c, hcne, ?_⟩
    apply e.injective
    rw [hr_eq, hceq]
    exact (e.commutes c).symm

lemma smooth_hyperbola_not_isom_c2 :
    ¬ Nonempty
      ((MvPolynomial (Fin 3) ℂ ⧸
          Ideal.span {(MvPolynomial.X (0 : Fin 3) * MvPolynomial.X (1 : Fin 3) - 1 : MvPolynomial (Fin 3) ℂ)}) ≃ₐ[ℂ]
        MvPolynomial (Fin 2) ℂ) := by
  rintro ⟨e⟩
  let I : Ideal (MvPolynomial (Fin 3) ℂ) :=
    Ideal.span {(MvPolynomial.X (0 : Fin 3) * MvPolynomial.X (1 : Fin 3) - 1 : MvPolynomial (Fin 3) ℂ)}
  let x0 : MvPolynomial (Fin 3) ℂ ⧸ I := Ideal.Quotient.mk I (MvPolynomial.X 0)
  let x1 : MvPolynomial (Fin 3) ℂ ⧸ I := Ideal.Quotient.mk I (MvPolynomial.X 1)
  have hmul : x0 * x1 = 1 := by
    change Ideal.Quotient.mk I (MvPolynomial.X 0 * MvPolynomial.X 1) = Ideal.Quotient.mk I 1
    rw [Ideal.Quotient.eq]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hx0_unit : IsUnit x0 := isUnit_iff_exists_inv.mpr ⟨x1, hmul⟩
  have he_unit : IsUnit (e x0) := hx0_unit.map e.toRingHom
  rcases he_unit with ⟨u, hu⟩
  obtain ⟨c, _, hc⟩ := mvPoly_unit_eq_C 2 u
  have hx0_scalar : x0 = algebraMap ℂ (MvPolynomial (Fin 3) ℂ ⧸ I) c := by
    apply e.injective
    rw [← hu, hc, e.commutes]
    rfl
  -- Evaluate at two points (1, 1, 0) and (2, 1/2, 0) on the fiber X₀ X₁ = 1 to contradict x₀ = C c
  have heval_eq : ∀ (t : ℂ), t ≠ 0 → t = c := by
    intro t ht
    have hker : ∀ p ∈ I, MvPolynomial.eval (fun i : Fin 3 =>
        match i with | ⟨0, _⟩ => t | ⟨1, _⟩ => t⁻¹ | ⟨2, _⟩ => 0) p = 0 := by
      intro p hp
      rw [Ideal.mem_span_singleton] at hp
      rcases hp with ⟨q, rfl⟩
      simp only [map_mul, map_sub, MvPolynomial.eval_X, map_one]
      have : t * t⁻¹ - 1 = 0 := by field_simp [ht]; ring
      rw [this, zero_mul]
    let ev : (MvPolynomial (Fin 3) ℂ ⧸ I) →ₐ[ℂ] ℂ :=
      Ideal.Quotient.liftₐ I
        (MvPolynomial.aeval fun i : Fin 3 => match i with | ⟨0, _⟩ => t | ⟨1, _⟩ => t⁻¹ | ⟨2, _⟩ => 0)
        (by intro p hp; simpa [MvPolynomial.aeval_def] using hker p hp)
    have h := congrArg ev hx0_scalar
    simpa [ev, x0] using h
  have h1 := heval_eq 1 one_ne_zero
  have h2 := heval_eq 2 (by norm_num)
  norm_num [← h1] at h2

end Part3_ObstructionsAndRigidity

section Part4_CancellationInvariants

lemma product_cancellation_invariants
    (A : Type) [CommRing A] [Algebra ℂ A]
    (he : Nonempty (Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin 3) ℂ)) :
    IsDomain A ∧
    (∀ u : Aˣ, ∃ c : ℂ, c ≠ 0 ∧ (u : A) = algebraMap ℂ A c) ∧
    (∀ c : ℂ, Nonempty
      ((Polynomial A ⧸ Ideal.span {Polynomial.X - Polynomial.C (algebraMap ℂ A c)}) ≃ₐ[ℂ] A)) := by
  rcases he with ⟨e⟩
  have hdom_poly : IsDomain (Polynomial A) := Function.Injective.isDomain e.toRingHom e.injective
  have hdom_A : IsDomain A := by
    have hinj : Function.Injective (Polynomial.C : A →+* Polynomial A) := Polynomial.C_injective
    exact hinj.isDomain Polynomial.C
  refine ⟨hdom_A, ?_, ?_⟩
  · intro u
    have hu_poly : IsUnit (e (Polynomial.C (u : A))) :=
      (u.isUnit.map (Polynomial.C : A →+* Polynomial A)).map e.toRingHom
    rcases hu_poly with ⟨v, hv⟩
    obtain ⟨c, hcne, hceq⟩ := mvPoly_unit_eq_C 3 v
    refine ⟨c, hcne, ?_⟩
    apply Polynomial.C_injective
    apply e.injective
    rw [← hv, hceq]
    have hcomm : e (Polynomial.C (algebraMap ℂ A c)) = MvPolynomial.C c := by
      have : Polynomial.C (algebraMap ℂ A c) = algebraMap ℂ (Polynomial A) c := rfl
      rw [this, e.commutes]
      rfl
    exact hcomm.symm
  · intro c
    let a : A := algebraMap ℂ A c
    let I : Ideal (Polynomial A) := Ideal.span {Polynomial.X - Polynomial.C a}
    let evA : Polynomial A →ₐ[ℂ] A := {
      toRingHom := Polynomial.evalRingHom a
      commutes' := fun r => by
        change Polynomial.eval a (Polynomial.C (algebraMap ℂ A r)) = algebraMap ℂ A r
        exact Polynomial.eval_C
    }
    have hker : ∀ p ∈ I, evA p = 0 := by
      intro p hp
      rw [Ideal.mem_span_singleton] at hp
      rcases hp with ⟨q, rfl⟩
      rw [map_mul]
      have hgen : evA (Polynomial.X - Polynomial.C a) = 0 := by
        change Polynomial.eval a (Polynomial.X - Polynomial.C a) = 0
        simp
      rw [hgen, zero_mul]
    let toF : (Polynomial A ⧸ I) →ₐ[ℂ] A := Ideal.Quotient.liftₐ I evA hker
    let invF : A →ₐ[ℂ] (Polynomial A ⧸ I) := {
      toRingHom := (Ideal.Quotient.mk I).comp Polynomial.C
      commutes' := fun r => rfl
    }
    have hright : ∀ x : A, toF (invF x) = x := by
      intro x
      change Polynomial.eval a (Polynomial.C x) = x
      exact Polynomial.eval_C
    have hleft : ∀ q : Polynomial A ⧸ I, invF (toF q) = q := by
      intro q
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
      change Ideal.Quotient.mk I (Polynomial.C (Polynomial.eval a p)) = Ideal.Quotient.mk I p
      rw [Ideal.Quotient.eq]
      have hdvd : (Polynomial.X - Polynomial.C a) ∣ (p - Polynomial.C (Polynomial.eval a p)) :=
        Polynomial.dvd_iff_isRoot.mpr (by simp [Polynomial.IsRoot])
      rw [Ideal.mem_span_singleton]
      rcases hdvd with ⟨q, hq⟩
      exact ⟨-q, by linear_combination -hq⟩
    exact ⟨AlgEquiv.ofAlgHom toF invF (AlgHom.ext hright) (AlgHom.ext hleft)⟩

end Part4_CancellationInvariants

end OMA.P_mo_404085

open OMA.S_mo_404085 OMA.P_mo_404085

theorem OMA.solution : type_of% @OMA.S_mo_404085.main :=
  ⟨⟨contractible_c3_and_c, bundle_fibers_and_contractible⟩,
   triPoly_trivialization,
   ⟨homog_critical_at_zero, mvPoly_unit_eq_C, smooth_hyperbola_not_isom_c2⟩,
   product_cancellation_invariants⟩
