import OMAStatements.S_mo_266658

open OMA.S_mo_266658
open Topology

namespace RCS

/-- Implicit function theorem with a parameter in a topological space. -/
theorem ift {Λ Θ ι σ : Type} [TopologicalSpace Λ] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [FiniteDimensional ℝ Θ] [Fintype ι] [Fintype σ] {n : ℕ} (en : Fin n → ι)
    (hcard : Fintype.card ι = n + Fintype.card σ) (q : Λ → Θ) (hq : Continuous q)
    (H : Θ × (ι → ℝ) → (σ → ℝ)) (hH : ContDiff ℝ 1 H) (l0 : Λ) (x0 : ι → ℝ)
    (h0 : H (q l0, x0) = 0)
    (J : ∀ w : ι → ℝ, (∀ i, w (en i) = 0) → fderiv ℝ H (q l0, x0) (0, w) = 0 → w = 0) :
    ∃ (U : Set Λ) (V : Set (Λ × (ι → ℝ))), IsOpen U ∧ IsOpen V ∧ (l0, x0) ∈ V ∧
      ∃ e : ↥(V ∩ {z | H (q z.1, z.2) = 0}) ≃ₜ U × (Fin n → Set.Ioo (0 : ℝ) 1),
        ∀ z, ((e z).1 : Λ) = z.1.1 := by
  classical
  have : CompleteSpace Θ := FiniteDimensional.complete ℝ Θ
  let Ψ : Θ × (ι → ℝ) → Θ × ((Fin n → ℝ) × (σ → ℝ)) := fun p => (p.1, (fun i => p.2 (en i), H p))
  let R : (ι → ℝ) →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (en i)
  let L : (Θ × (ι → ℝ)) →L[ℝ] (Θ × ((Fin n → ℝ) × (σ → ℝ))) :=
    (ContinuousLinearMap.fst ℝ Θ (ι → ℝ)).prod
      ((R.comp (ContinuousLinearMap.snd ℝ Θ (ι → ℝ))).prod (fderiv ℝ H (q l0, x0)))
  have hLinj : Function.Injective (L : (Θ × (ι → ℝ)) →ₗ[ℝ] (Θ × ((Fin n → ℝ) × (σ → ℝ)))) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨θ, w⟩ hw
    have h1 : θ = 0 := congrArg (fun p => p.1) hw
    have h2 : ∀ i, w (en i) = 0 := fun i => congrFun (congrArg (fun p => p.2.1) hw) i
    have h3 : fderiv ℝ H (q l0, x0) (θ, w) = 0 := congrArg (fun p => p.2.2) hw
    subst h1
    rw [J w h2 h3]
    rfl
  have hdim : Module.finrank ℝ (Θ × (ι → ℝ)) =
      Module.finrank ℝ (Θ × ((Fin n → ℝ) × (σ → ℝ))) := by
    simp [Module.finrank_prod, hcard]
  let Le : (Θ × (ι → ℝ)) ≃L[ℝ] (Θ × ((Fin n → ℝ) × (σ → ℝ))) :=
    (LinearEquiv.ofInjectiveOfFinrankEq _ hLinj hdim).toContinuousLinearEquiv
  have hLe : (Le : (Θ × (ι → ℝ)) →L[ℝ] (Θ × ((Fin n → ℝ) × (σ → ℝ)))) = L := by
    ext p <;> rfl
  have hΨ : HasStrictFDerivAt Ψ (Le : (Θ × (ι → ℝ)) →L[ℝ] (Θ × ((Fin n → ℝ) × (σ → ℝ))))
      (q l0, x0) := by
    rw [hLe]
    have a1 : HasStrictFDerivAt (fun p : Θ × (ι → ℝ) => p.1) (ContinuousLinearMap.fst ℝ Θ (ι → ℝ))
        (q l0, x0) := hasStrictFDerivAt_fst
    have a2 : HasStrictFDerivAt (fun p : Θ × (ι → ℝ) => fun i => p.2 (en i))
        (R.comp (ContinuousLinearMap.snd ℝ Θ (ι → ℝ))) (q l0, x0) :=
      (R.comp (ContinuousLinearMap.snd ℝ Θ (ι → ℝ))).hasStrictFDerivAt
    have a3 : HasStrictFDerivAt H (fderiv ℝ H (q l0, x0)) (q l0, x0) :=
      hH.contDiffAt.hasStrictFDerivAt one_ne_zero
    exact a1.prodMk (a2.prodMk a3)
  obtain ⟨E, hEΨ, hEs⟩ : ∃ E : OpenPartialHomeomorph (Θ × (ι → ℝ)) (Θ × ((Fin n → ℝ) × (σ → ℝ))),
      (∀ p, E p = Ψ p) ∧ (q l0, x0) ∈ E.source :=
    ⟨hΨ.toOpenPartialHomeomorph Ψ, fun p => by rw [hΨ.toOpenPartialHomeomorph_coe],
      hΨ.mem_toOpenPartialHomeomorph_source⟩
  have hΨd : ∀ p, Ψ p = (p.1, (fun i => p.2 (en i), H p)) := fun p => rfl
  let y0 : Fin n → ℝ := fun i => x0 (en i)
  have ht0 : (q l0, (y0, (0 : σ → ℝ))) ∈ E.target := by
    have := E.map_source hEs
    rw [hEΨ, hΨd, h0] at this
    exact this
  have hjc : Continuous (fun p : Θ × (Fin n → ℝ) => (p.1, (p.2, (0 : σ → ℝ)))) := by fun_prop
  have hopen : IsOpen {p : Θ × (Fin n → ℝ) | (p.1, (p.2, (0 : σ → ℝ))) ∈ E.target} :=
    E.open_target.preimage hjc
  obtain ⟨W, Y, hW, hY, hW0, hY0, hWY⟩ := isOpen_prod_iff.1 hopen (q l0) y0 ht0
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hY y0 hY0
  have htar : ∀ θ ∈ W, ∀ y : Fin n → ℝ, (∀ i, |y i - y0 i| < ε) →
      (θ, (y, (0 : σ → ℝ))) ∈ E.target := by
    intro θ hθ y hy
    refine hWY (Set.mk_mem_prod hθ (hball ?_))
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro i
    rw [Real.dist_eq]; exact hy i
  let U : Set Λ := q ⁻¹' W
  let V : Set (Λ × (ι → ℝ)) :=
    {z | (q z.1, z.2) ∈ E.source ∧ q z.1 ∈ W ∧ ∀ i, |z.2 (en i) - y0 i| < ε}
  have hV : IsOpen V := by
    have c1 : Continuous (fun z : Λ × (ι → ℝ) => (q z.1, z.2)) := by fun_prop
    have c2 : Continuous (fun z : Λ × (ι → ℝ) => q z.1) := by fun_prop
    have o3 : IsOpen {z : Λ × (ι → ℝ) | ∀ i, |z.2 (en i) - y0 i| < ε} := by
      rw [Set.setOf_forall]
      refine isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
    exact (E.open_source.preimage c1).inter ((hW.preimage c2).inter o3)
  -- the coordinate change on the cube
  let yy : (Fin n → Set.Ioo (0 : ℝ) 1) → Fin n → ℝ := fun s i => y0 i + ε * (2 * (s i : ℝ) - 1)
  have hyy : ∀ s i, |yy s i - y0 i| < ε := by
    intro s i
    have h1 := (s i).2.1
    have h2 := (s i).2.2
    simp only [yy, add_sub_cancel_left]
    rw [abs_lt]
    constructor <;> nlinarith
  have hyyc : Continuous yy := by
    refine continuous_pi fun i => ?_
    fun_prop
  let back : U × (Fin n → Set.Ioo (0 : ℝ) 1) → Θ × (ι → ℝ) := fun p =>
    E.symm (q p.1, (yy p.2, (0 : σ → ℝ)))
  have hbt : ∀ p : U × (Fin n → Set.Ioo (0 : ℝ) 1),
      (q p.1, (yy p.2, (0 : σ → ℝ))) ∈ E.target := fun p => htar _ p.1.2 _ (hyy p.2)
  have hbΨ : ∀ p, Ψ (back p) = (q p.1, (yy p.2, (0 : σ → ℝ))) := by
    intro p
    rw [← hEΨ]; exact E.right_inv (hbt p)
  have hb1 : ∀ p, (back p).1 = q p.1 := fun p => congrArg (fun r => r.1) (hbΨ p)
  have hb2 : ∀ p i, (back p).2 (en i) = yy p.2 i := fun p i =>
    congrFun (congrArg (fun r => r.2.1) (hbΨ p)) i
  have hb3 : ∀ p, H (back p) = 0 := fun p => congrArg (fun r => r.2.2) (hbΨ p)
  have hbe : ∀ p, (q p.1, (back p).2) = back p := fun p => Prod.ext (hb1 p).symm rfl
  have hbc : Continuous back := by
    have c1 : Continuous (fun p : U × (Fin n → Set.Ioo (0 : ℝ) 1) =>
        (q p.1, (yy p.2, (0 : σ → ℝ)))) := by fun_prop
    exact E.symm.continuousOn.comp_continuous c1 hbt
  have hinv : ∀ z : Λ × (ι → ℝ), z ∈ V → H (q z.1, z.2) = 0 →
      ∀ i, (z.2 (en i) - y0 i + ε) / (2 * ε) ∈ Set.Ioo (0 : ℝ) 1 := by
    intro z hz _ i
    have h1 := abs_lt.1 (hz.2.2 i)
    constructor
    · exact div_pos (by linarith [h1.1]) (by linarith)
    · rw [div_lt_one (by linarith)]; linarith [h1.2]
  refine ⟨U, V, hW.preimage hq, hV, ⟨hEs, hW0, fun i => by simpa [y0] using hε⟩, ?_⟩
  refine ⟨
    { toFun := fun z => (⟨z.1.1, z.2.1.2.1⟩, fun i =>
        ⟨(z.1.2 (en i) - y0 i + ε) / (2 * ε), hinv z.1 z.2.1 z.2.2 i⟩)
      invFun := fun p => ⟨(p.1, (back p).2), ⟨⟨by
          change (q p.1, (back p).2) ∈ E.source
          rw [hbe]; exact E.map_target (hbt p), p.1.2, fun i => by
          change |(back p).2 (en i) - y0 i| < ε
          rw [hb2]; exact hyy p.2 i⟩, by
          change H (q p.1, (back p).2) = 0
          rw [hbe]; exact hb3 p⟩⟩
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }, fun z => rfl⟩
  · rintro ⟨⟨l, x⟩, hz, hz0⟩
    apply Subtype.ext
    refine Prod.ext rfl ?_
    have hx : (yy fun i => ⟨(x (en i) - y0 i + ε) / (2 * ε), hinv (l, x) hz hz0 i⟩) =
        fun i => x (en i) := by
      funext i
      simp only [yy]
      field_simp
      ring
    have h1 : E.symm (q l, ((fun i => x (en i)), (0 : σ → ℝ))) = (q l, x) := by
      have h2 := E.left_inv hz.1
      rw [hEΨ, hΨd] at h2
      have h3 : H (q l, x) = 0 := hz0
      simp only [h3] at h2
      exact h2
    change (E.symm (q l, ((yy fun i => ⟨(x (en i) - y0 i + ε) / (2 * ε), hinv (l, x) hz hz0 i⟩),
      (0 : σ → ℝ)))).2 = x
    rw [hx, h1]
  · rintro p
    refine Prod.ext rfl ?_
    funext i
    apply Subtype.ext
    change ((back p).2 (en i) - y0 i + ε) / (2 * ε) = p.2 i
    rw [hb2]
    simp only [yy]
    field_simp
    ring
  · refine Continuous.prodMk ?_ (continuous_pi fun i => ?_)
    · exact Continuous.subtype_mk (by fun_prop) _
    · refine Continuous.subtype_mk ?_ _
      have c1 : Continuous (fun z : ↥(V ∩ {z | H (q z.1, z.2) = 0}) => z.1.2 (en i)) :=
        (continuous_apply (en i)).comp (continuous_snd.comp continuous_subtype_val)
      exact ((c1.sub continuous_const).add continuous_const).div_const _
  · refine Continuous.subtype_mk ?_ _
    exact (continuous_subtype_val.comp continuous_fst).prodMk (continuous_snd.comp hbc)

section points

variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℝ A] [Algebra ℝ B] [Algebra A B]
  [IsScalarTower ℝ A B]

/-- A real point as an algebra homomorphism. -/
def ev (φ : RealPoints A) : A →ₐ[ℝ] ℝ := φ

theorem cont_ev (a : A) : Continuous (fun φ : RealPoints A => ev φ a) :=
  (continuous_apply a).comp continuous_induced_dom

theorem pt_ext {φ ψ : RealPoints A} (h : ∀ a, ev φ a = ev ψ a) : φ = ψ := AlgHom.ext h

theorem cont_of {X : Type} [TopologicalSpace X] (f : X → RealPoints A)
    (h : ∀ a, Continuous fun x => ev (f x) a) : Continuous f :=
  continuous_induced_rng.2 (continuous_pi h)

theorem ev_restrict (φ : RealPoints B) (a : A) : ev (restrict A B φ) a = ev φ (algebraMap A B a) :=
  rfl

theorem inducing_of {Y : Type} [TopologicalSpace Y] (p : RealPoints A → Y) (hp : Continuous p)
    (h : ∀ a, @Continuous _ _ (TopologicalSpace.induced p inferInstance) _
      (fun φ : RealPoints A => ev φ a)) : IsInducing p := by
  constructor
  refine le_antisymm hp.le_induced ?_
  have h1 : @Continuous (RealPoints A) (A → ℝ) (TopologicalSpace.induced p inferInstance) _
      (fun φ a => ev φ a) := @continuous_pi _ _ _ (TopologicalSpace.induced p inferInstance) _ _ h
  exact h1.le_induced

theorem inducing_of_fun {Y : Type} [TopologicalSpace Y] (p : RealPoints A → Y) (hp : Continuous p)
    (h : ∀ a, ∃ g : Y → ℝ, Continuous g ∧ ∀ φ : RealPoints A, ev φ a = g (p φ)) :
    IsInducing p := by
  refine inducing_of p hp fun a => ?_
  obtain ⟨g, hg, hga⟩ := h a
  have h1 : (fun φ : RealPoints A => ev φ a) = g ∘ p := funext hga
  rw [h1]
  exact @Continuous.comp _ _ _ (TopologicalSpace.induced p inferInstance) _ _ _ _ hg
    continuous_induced_dom

theorem eval_sum {ι : Type} [Fintype ι] (g : A →+* ℝ) (x : ι → ℝ) (r : MvPolynomial ι A) :
    MvPolynomial.eval₂ g x r =
      ∑ m : r.support, g (r.coeff m.1) * ∏ i, x i ^ (m.1 i) := by
  rw [MvPolynomial.eval₂_eq']
  exact (Finset.sum_coe_sort r.support (fun m => g (r.coeff m) * ∏ i, x i ^ (m i))).symm

theorem poly_deriv {ι : Type} [Fintype ι] (x w : ι → ℝ) (r : MvPolynomial ι ℝ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => MvPolynomial.eval (x + s • w) r)
      (∑ i, w i * MvPolynomial.eval (x + s • w) (MvPolynomial.pderiv i r)) s := by
  classical
  induction r using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const s a
  | add p q hp hq =>
    simp only [map_add, mul_add, Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p j hp =>
    have h1 : HasDerivAt (fun s : ℝ => (x + s • w) j) (w j) s := by
      simpa using ((hasDerivAt_id s).mul_const (w j)).const_add (x j)
    simp only [map_mul, MvPolynomial.eval_X]
    refine (hp.mul h1).congr_deriv ?_
    have h2 : ∀ i, w i * MvPolynomial.eval (x + s • w) (MvPolynomial.pderiv i (p * MvPolynomial.X j)) =
        w i * MvPolynomial.eval (x + s • w) (MvPolynomial.pderiv i p) * (x + s • w) j +
          (if i = j then w i * MvPolynomial.eval (x + s • w) p else 0) := by
      intro i
      rw [Derivation.leibniz, MvPolynomial.pderiv_X]
      by_cases hij : i = j
      · subst hij
        simp
        ring
      · simp [hij, Pi.single_apply, Ne.symm hij]
        ring
    rw [Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_add_distrib, ← Finset.sum_mul,
      Finset.sum_ite_eq' Finset.univ j]
    simp
    ring

theorem core {ι σ : Type} [Fintype ι] [Fintype σ] (P : Algebra.SubmersivePresentation A B ι σ)
    (y : RealPoints B) :
    ∃ (U : Set (RealPoints A)) (V : Set (RealPoints B)), IsOpen U ∧ IsOpen V ∧ y ∈ V ∧
      ∃ e : V ≃ₜ U × (Fin P.dimension → Set.Ioo (0 : ℝ) 1),
        ∀ z : V, ((e z).1 : RealPoints A) = restrict A B z := by
  classical
  -- complementary variables
  have hle : Nat.card σ ≤ Nat.card ι :=
    P.toPreSubmersivePresentation.card_relations_le_card_vars_of_isFinite
  have hcd : Fintype.card ι = P.dimension + Fintype.card σ := by
    have h1 : P.dimension = Nat.card ι - Nat.card σ := rfl
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h1 hle
    omega
  have hcompl : Fintype.card {i // i ∉ Set.range P.map} = P.dimension := by
    have h1 : Fintype.card {i // i ∈ Set.range P.map} = Fintype.card σ :=
      (Fintype.card_congr (Equiv.ofInjective P.map P.map_inj)).symm
    have h2 := Fintype.card_subtype_compl (fun i => i ∈ Set.range P.map)
    rw [h2, h1, hcd]
    omega
  let ec : {i // i ∉ Set.range P.map} ≃ Fin P.dimension := Fintype.equivFinOfCardEq hcompl
  let en : Fin P.dimension → ι := fun i => (ec.symm i).1
  have hen : ∀ i, i ∉ Set.range P.map → ∃ j, en j = i := by
    intro i hi
    exact ⟨ec ⟨i, hi⟩, by simp [en]⟩
  -- the equations with their coefficients as parameters
  let Θ : Type := ∀ j : σ, (P.relation j).support → ℝ
  let q : RealPoints A → Θ := fun l j m => ev l ((P.relation j).coeff m.1)
  have hq : Continuous q := continuous_pi fun j => continuous_pi fun m => cont_ev _
  let H : Θ × (ι → ℝ) → (σ → ℝ) := fun p j =>
    ∑ m : (P.relation j).support, p.1 j m * ∏ i, p.2 i ^ (m.1 i)
  have hH : ContDiff ℝ 1 H := by
    refine contDiff_pi.2 fun j => ContDiff.sum fun m _ => ContDiff.mul ?_ ?_
    · have h0 : ContDiff ℝ 1 (fun p : Θ × (ι → ℝ) => p.1) := contDiff_fst
      exact contDiff_pi.1 (contDiff_pi.1 h0 j) m
    · refine contDiff_prod fun i _ => ContDiff.pow ?_ _
      exact (contDiff_apply ℝ ℝ i).comp contDiff_snd
  have hHe : ∀ (l : RealPoints A) (x : ι → ℝ) (j : σ),
      H (q l, x) j = MvPolynomial.eval₂ (ev l : A →+* ℝ) x (P.relation j) := by
    intro l x j
    rw [eval_sum]; rfl
  -- the embedding of the points of B
  let p : RealPoints B → RealPoints A × (ι → ℝ) := fun φ => (restrict A B φ, fun i => ev φ (P.val i))
  have hcr : Continuous (restrict A B) := cont_of _ fun a => cont_ev (algebraMap A B a)
  have hpc : Continuous p := hcr.prodMk (continuous_pi fun i => cont_ev _)
  have hev : ∀ (φ : RealPoints B) (r : MvPolynomial ι A), ev φ (MvPolynomial.aeval P.val r) =
      MvPolynomial.eval₂ (ev (restrict A B φ) : A →+* ℝ) (fun i => ev φ (P.val i)) r := by
    intro φ r
    rw [MvPolynomial.aeval_def]
    exact MvPolynomial.hom_eval₂ r (algebraMap A B) (ev φ : B →+* ℝ) P.val
  have hpi : IsInducing p := by
    refine inducing_of_fun p hpc fun b => ⟨fun z : RealPoints A × (ι → ℝ) =>
        ∑ m : (P.σ b).support, ev z.1 ((P.σ b).coeff m.1) * ∏ i, z.2 i ^ (m.1 i), ?_, fun φ => ?_⟩
    · refine continuous_finsetSum _ fun m _ => Continuous.mul ((cont_ev _).comp continuous_fst) ?_
      exact continuous_finsetProd _ fun i _ => ((continuous_apply i).comp continuous_snd).pow _
    · have h2 := hev φ (P.σ b)
      rw [P.aeval_val_σ, eval_sum] at h2
      exact h2
  have hpinj : Function.Injective p := by
    intro φ ψ h
    refine pt_ext fun b => ?_
    have h1 := hev φ (P.σ b)
    have h2 := hev ψ (P.σ b)
    rw [P.aeval_val_σ] at h1 h2
    rw [h1, h2]
    have h3 : restrict A B φ = restrict A B ψ := congrArg (fun r => r.1) h
    have h4 : (fun i => ev φ (P.val i)) = fun i => ev ψ (P.val i) := congrArg (fun r => r.2) h
    rw [h3, h4]
  have hpe : IsEmbedding p := ⟨hpi, hpinj⟩
  have hrange : Set.range p = {z | H (q z.1, z.2) = 0} := by
    ext z
    constructor
    · rintro ⟨φ, rfl⟩
      funext j
      rw [hHe]
      change MvPolynomial.eval₂ (ev (restrict A B φ) : A →+* ℝ) (fun i => ev φ (P.val i)) _ = 0
      rw [← hev, P.aeval_val_relation, map_zero]
    · intro hz
      obtain ⟨l, x⟩ := z
      have hz' : H (q l, x) = 0 := hz
      let g : MvPolynomial ι A →+* ℝ := MvPolynomial.eval₂Hom (ev l : A →+* ℝ) x
      let f : MvPolynomial ι A →+* B := (MvPolynomial.aeval P.val : MvPolynomial ι A →ₐ[A] B)
      have hker : RingHom.ker f ≤ RingHom.ker g := by
        have h1 : RingHom.ker f = Ideal.span (Set.range P.relation) := by
          rw [P.span_range_relation_eq_ker, P.ker_eq_ker_aeval_val]
          rfl
        rw [h1, Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        change MvPolynomial.eval₂ (ev l : A →+* ℝ) x (P.relation j) = 0
        rw [← hHe, hz']; rfl
      have hri : Function.RightInverse P.σ f := fun b => P.aeval_val_σ b
      let ψ : B →+* ℝ := f.liftOfRightInverse P.σ hri ⟨g, hker⟩
      have hψ : ∀ r, ψ (f r) = g r := fun r => f.liftOfRightInverse_comp_apply P.σ hri ⟨g, hker⟩ r
      have hψA : ∀ a, ψ (algebraMap A B a) = ev l a := by
        intro a
        have h1 : f (MvPolynomial.C a) = algebraMap A B a := MvPolynomial.aeval_C _ a
        rw [← h1, hψ]
        exact MvPolynomial.eval₂_C _ _ a
      let φ : B →ₐ[ℝ] ℝ := { ψ with
        commutes' := fun r => by
          change ψ (algebraMap ℝ B r) = _
          rw [IsScalarTower.algebraMap_apply ℝ A B, hψA, AlgHom.commutes] }
      refine ⟨φ, Prod.ext (pt_ext fun a => hψA a) (funext fun i => ?_)⟩
      change ψ (P.val i) = x i
      have h1 : f (MvPolynomial.X i) = P.val i := MvPolynomial.aeval_X _ i
      rw [← h1, hψ]
      exact MvPolynomial.eval₂_X _ _ i
  -- the Jacobian condition
  have hy0 : H (q (p y).1, (p y).2) = 0 := by
    have h1 : p y ∈ Set.range p := ⟨y, rfl⟩
    rw [hrange] at h1
    exact h1
  have hJ : ∀ w : ι → ℝ, (∀ i, w (en i) = 0) →
      fderiv ℝ H (q (p y).1, (p y).2) (0, w) = 0 → w = 0 := by
    intro w hw hD
    let M : Matrix σ σ ℝ := fun i j =>
      ev y (MvPolynomial.aeval P.val (MvPolynomial.pderiv (P.map i) (P.relation j)))
    have hM : M.det ≠ 0 := by
      have h1 := P.jacobian_isUnit
      rw [P.jacobian_eq_jacobiMatrix_det] at h1
      have h2 := (h1.map (ev y)).ne_zero
      rw [P.algebraMap_apply] at h2
      let g : MvPolynomial ι A →+* ℝ :=
        (ev y : B →+* ℝ).comp (MvPolynomial.aeval P.val : MvPolynomial ι A →ₐ[A] B)
      have h3 : g P.jacobiMatrix.det = M.det := by
        rw [RingHom.map_det]
        congr 1
        ext i j
        rw [RingHom.mapMatrix_apply, Matrix.map_apply, P.jacobiMatrix_apply]
        rfl
      rw [← h3]
      exact h2
    have hder : ∀ j, fderiv ℝ H (q (p y).1, (p y).2) (0, w) j =
        ∑ i, w i * ev y (MvPolynomial.aeval P.val (MvPolynomial.pderiv i (P.relation j))) := by
      intro j
      let r : MvPolynomial ι ℝ :=
        MvPolynomial.map (ev (restrict A B y) : A →+* ℝ) (P.relation j)
      have hF : HasFDerivAt H (fderiv ℝ H (q (p y).1, (p y).2 + (0 : ℝ) • w))
          (q (p y).1, (p y).2 + (0 : ℝ) • w) :=
        ((hH.differentiable one_ne_zero) _).hasFDerivAt
      have hl : HasDerivAt (fun s : ℝ => (q (p y).1, (p y).2 + s • w)) ((0 : Θ), w) 0 := by
        have h1 : HasDerivAt (fun s : ℝ => (p y).2 + s • w) w 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (p y).2
        exact (hasDerivAt_const (0 : ℝ) (q (p y).1)).prodMk h1
      have h1 := hasDerivAt_pi.1 (hF.comp_hasDerivAt (0 : ℝ) hl) j
      have h2 := poly_deriv (p y).2 w r 0
      have h3 : (fun s : ℝ => H (q (p y).1, (p y).2 + s • w) j) =
          fun s : ℝ => MvPolynomial.eval ((p y).2 + s • w) r := by
        funext s
        rw [hHe, MvPolynomial.eval_map]
      have h1' : HasDerivAt (fun s : ℝ => H (q (p y).1, (p y).2 + s • w) j)
          (fderiv ℝ H (q (p y).1, (p y).2 + (0 : ℝ) • w) (0, w) j) 0 := h1
      rw [h3] at h1'
      have h4 := h1'.unique h2
      rw [zero_smul, add_zero] at h4
      rw [h4]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hev, MvPolynomial.pderiv_map, MvPolynomial.eval_map]
    have hvec : Matrix.vecMul (fun j => w (P.map j)) M = 0 := by
      funext j
      have h1 := congrFun hD j
      rw [hder] at h1
      rw [Pi.zero_apply] at h1 ⊢
      rw [← h1]
      refine Fintype.sum_of_injective P.map P.map_inj _ _ (fun i hi => ?_) (fun i => rfl)
      obtain ⟨k, hk⟩ := hen i hi
      rw [← hk, hw k, zero_mul]
    have hz := Matrix.eq_zero_of_vecMul_eq_zero hM hvec
    funext i
    by_cases hi : i ∈ Set.range P.map
    · obtain ⟨j, rfl⟩ := hi
      exact congrFun hz j
    · obtain ⟨k, hk⟩ := hen i hi
      rw [← hk]; exact hw k
  obtain ⟨U, V, hU, hV, hyV, e, he⟩ := ift en hcd q hq H hH (p y).1 (p y).2 hy0 hJ
  have himg : p '' (p ⁻¹' V) = V ∩ {z | H (q z.1, z.2) = 0} := by
    rw [Set.image_preimage_eq_inter_range, hrange]
  refine ⟨U, p ⁻¹' V, hU, hV.preimage hpc, hyV,
    ((hpe.homeomorphImage (p ⁻¹' V)).trans (Homeomorph.setCongr himg)).trans e, fun z => ?_⟩
  exact he _

/-- Real points of a principal open subset. -/
theorem away (f : B) (y : RealPoints B) (hy : ev y f ≠ 0) :
    IsOpenEmbedding (restrict B (Localization.Away f)) ∧
      ∃ y' : RealPoints (Localization.Away f), restrict B (Localization.Away f) y' = y := by
  have hlift : ∀ z : RealPoints B, ev z f ≠ 0 →
      ∃ z' : RealPoints (Localization.Away f), restrict B (Localization.Away f) z' = z := by
    intro z hz
    let g : Localization.Away f →+* ℝ :=
      IsLocalization.Away.lift (S := Localization.Away f) f (g := (ev z : B →+* ℝ))
        (isUnit_iff_ne_zero.2 hz)
    have hg : ∀ b, g (algebraMap B _ b) = ev z b := fun b => IsLocalization.Away.lift_eq f _ b
    let z' : Localization.Away f →ₐ[ℝ] ℝ := { g with
      commutes' := fun r => by
        change g (algebraMap ℝ _ r) = _
        rw [IsScalarTower.algebraMap_apply ℝ B (Localization.Away f), hg, AlgHom.commutes] }
    exact ⟨z', pt_ext fun b => hg b⟩
  have hunit : ∀ (φ : RealPoints (Localization.Away f)) (s : Submonoid.powers f),
      ev φ (algebraMap B _ s.1) ≠ 0 := fun φ s =>
    ((IsLocalization.map_units (Localization.Away f) s).map (ev φ)).ne_zero
  have hform : ∀ c : Localization.Away f, ∃ (b : B) (s : Submonoid.powers f),
      ∀ φ : RealPoints (Localization.Away f),
        ev φ c = ev (restrict B _ φ) b / ev (restrict B _ φ) s.1 := by
    intro c
    obtain ⟨⟨b, s⟩, h⟩ := IsLocalization.surj (Submonoid.powers f) c
    refine ⟨b, s, fun φ => ?_⟩
    have h1 := congrArg (ev φ) h
    rw [map_mul] at h1
    rw [ev_restrict, ev_restrict, eq_div_iff (hunit φ s)]
    exact h1
  have hc : Continuous (restrict B (Localization.Away f)) :=
    cont_of _ fun b => cont_ev (algebraMap B _ b)
  refine ⟨⟨⟨inducing_of _ hc fun c => ?_, fun φ ψ h => pt_ext fun c => ?_⟩, ?_⟩, hlift y hy⟩
  · obtain ⟨b, s, h⟩ := hform c
    have h1 : (fun φ : RealPoints (Localization.Away f) => ev φ c) = fun φ =>
        ev (restrict B (Localization.Away f) φ) b / ev (restrict B (Localization.Away f) φ) s.1 :=
      funext h
    rw [h1]
    let _ : TopologicalSpace (RealPoints (Localization.Away f)) :=
      TopologicalSpace.induced (restrict B (Localization.Away f)) inferInstance
    have h2 : Continuous (restrict B (Localization.Away f)) := continuous_induced_dom
    exact ((cont_ev b).comp h2).div ((cont_ev s.1).comp h2) fun φ => hunit φ s
  · obtain ⟨b, s, h⟩ := hform c
    rw [h φ, h ψ, ‹restrict B (Localization.Away f) φ = restrict B (Localization.Away f) ψ›]
  · have h1 : Set.range (restrict B (Localization.Away f)) = {z | ev z f ≠ 0} := by
      ext z
      constructor
      · rintro ⟨φ, rfl⟩
        exact hunit φ ⟨f, Submonoid.mem_powers f⟩
      · intro hz
        exact hlift z hz
    rw [h1]
    exact isOpen_ne_fun (cont_ev f) continuous_const

theorem smooth_case (hs : Algebra.Smooth A B) (y : RealPoints B) :
    ∃ (n : ℕ) (U : Set (RealPoints A)) (V : Set (RealPoints B)),
      IsOpen U ∧ IsOpen V ∧ y ∈ V ∧
      ∃ e : V ≃ₜ U × (Fin n → Set.Ioo (0 : ℝ) 1),
        ∀ z : V, ((e z).1 : RealPoints A) = restrict A B z := by
  obtain ⟨S, hS, hSs⟩ := Algebra.Smooth.exists_span_eq_top_isStandardSmooth A B
  obtain ⟨f, hfS, hf⟩ : ∃ f ∈ S, ev y f ≠ 0 := by
    by_contra hc
    push Not at hc
    have h1 : Ideal.span S ≤ RingHom.ker (ev y : B →+* ℝ) := Ideal.span_le.2 fun f hf => hc f hf
    rw [hS] at h1
    have h2 : ev y 1 = 0 := h1 (Submodule.mem_top (x := (1 : B)))
    rw [map_one] at h2
    exact one_ne_zero h2
  obtain ⟨ι, σ, hσ, hι, ⟨P⟩⟩ := (hSs f hfS).out
  cases nonempty_fintype ι
  cases nonempty_fintype σ
  obtain ⟨hemb, y', hy'⟩ := away f y hf
  obtain ⟨U, V, hU, hV, hyV, e, he⟩ := core P y'
  let j := restrict B (Localization.Away f)
  refine ⟨P.dimension, U, j '' V, hU, hemb.isOpenMap V hV, ⟨y', hyV, hy'⟩,
    (hemb.isEmbedding.homeomorphImage V).symm.trans e, fun z => ?_⟩
  obtain ⟨v, rfl⟩ := (hemb.isEmbedding.homeomorphImage V).surjective z
  rw [Homeomorph.trans_apply, Homeomorph.symm_apply_apply, he]
  refine pt_ext fun a => ?_
  change ev (v : RealPoints (Localization.Away f)) (algebraMap A _ a) =
    ev (v : RealPoints (Localization.Away f)) (algebraMap B _ (algebraMap A B a))
  rw [← IsScalarTower.algebraMap_apply A B (Localization.Away f)]

theorem etale_case (hs : Algebra.Etale A B) (y : RealPoints B) :
    ∃ (U : Set (RealPoints A)) (V : Set (RealPoints B)),
      IsOpen U ∧ IsOpen V ∧ y ∈ V ∧
      ∃ e : V ≃ₜ U, ∀ z : V, (e z : RealPoints A) = restrict A B z := by
  obtain ⟨ι, σ, hσ, hι, P, hP⟩ := (Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero.1 hs).out
  cases nonempty_fintype ι
  cases nonempty_fintype σ
  obtain ⟨U, V, hU, hV, hyV, e, he⟩ := core P y
  have : IsEmpty (Fin P.dimension) := by rw [hP]; infer_instance
  exact ⟨U, V, hU, hV, hyV, e.trans (Homeomorph.prodUnique U _), fun z => he z⟩

end points

end RCS

theorem OMA.solution : type_of% @OMA.S_mo_266658.main := by
  intro A B _ _ _ _ _ _
  exact ⟨RCS.smooth_case, RCS.etale_case⟩
