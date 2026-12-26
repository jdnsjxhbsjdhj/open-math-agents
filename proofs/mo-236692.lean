import OMAStatements.S_mo_236692
import Mathlib

namespace OMA_Helpers
open AlgebraicGeometry CategoryTheory Diffeology OMA.S_mo_236692
open scoped ContDiff Topology

lemma lies_top {X : Scheme.{0}} (s : SpecR ⟶ X) : Lies s ⊤ := fun _ _ => trivial

lemma value_eq {X : Scheme.{0}} (s : SpecR ⟶ X) (U : X.Opens) (h : Lies s U) (f : Γ(X, U)) :
    value s U h f = (s.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (CommRingCat.of ℝ)).hom).hom f := rfl

lemma value_comp {X Y : Scheme.{0}} (s : SpecR ⟶ X) (f : X ⟶ Y) (U : Y.Opens)
    (h : Lies (s ≫ f) U) (g : Γ(Y, U)) :
    value (s ≫ f) U h g = value s (f ⁻¹ᵁ U) h (f.app U g) := by
  simp only [value]
  congr 1

lemma value₀_comp {X Y : Scheme.{0}} (s : SpecR ⟶ X) (f : X ⟶ Y) (U : Y.Opens) (g : Γ(Y, U)) :
    value₀ (s ≫ f) U g = value₀ s (f ⁻¹ᵁ U) (f.app U g) := by
  by_cases h : Lies s (f ⁻¹ᵁ U)
  · have h' : Lies (s ≫ f) U := h
    rw [value₀, value₀, dif_pos h', dif_pos h]
    exact value_comp s f U h' g
  · have h' : ¬ Lies (s ≫ f) U := h
    rw [value₀, value₀, dif_neg h', dif_neg h]

lemma value_res {X : Scheme.{0}} (s : SpecR ⟶ X) (U V : X.Opens) (i : V ≤ U)
    (h : Lies s U) (h' : Lies s V) (g : Γ(X, U)) :
    value s V h' (X.presheaf.map (homOfLE i).op g) = value s U h g := by
  simp only [value]
  congr 1
  exact congrArg (fun q => q.hom g) (s.map_appLE h' (homOfLE i).op)

lemma lies_basicOpen {X : Scheme.{0}} (s : SpecR ⟶ X) (U : X.Opens) (h : Lies s U) (g : Γ(X, U)) :
    Lies s (X.basicOpen g) ↔ value s U h g ≠ 0 := by
  constructor
  · intro h'
    rw [← value_res s U _ (X.basicOpen_le g) h h' g, value_eq]
    exact (((X.toRingedSpace.isUnit_res_basicOpen g)).map _).ne_zero
  · intro h'
    have h1 : IsUnit (s.appLE U ⊤ h g) := by
      have := (isUnit_iff_ne_zero.2 h').map (Scheme.ΓSpecIso (CommRingCat.of ℝ)).inv.hom
      simpa [value] using this
    have h2 := (Scheme.basicOpen_appLE s ⊤ U h g).symm.trans (Scheme.basicOpen_of_isUnit _ h1)
    exact h2.ge.trans inf_le_right

lemma lies_iff {X : Scheme.{0}} (s : SpecR ⟶ X) (U : X.Opens) :
    Lies s U ↔ s (default : Spec (CommRingCat.of ℝ)) ∈ U := by
  constructor
  · intro h; exact h (show default ∈ (⊤ : SpecR.Opens) from trivial)
  · intro h x _
    rw [Subsingleton.elim x default]; exact h

/-- the core -/
def core (X : Over SpecR) : DiffeologicalSpace.CorePlotsOn (Pts X) where
  isPlotOn {n} u _ p := ∀ (U : X.left.Opens) (f : Γ(X.left, U)),
    IsOpen (u ∩ {u | Lies (p u).left U}) ∧
      ContDiffOn ℝ ∞ (fun u => value₀ (p u).left U f) (u ∩ {u | Lies (p u).left U})
  isPlotOn_congr {n u} hu p q h := by
    refine forall₂_congr fun U f => ?_
    have : u ∩ {u | Lies (p u).left U} = u ∩ {u | Lies (q u).left U} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact and_congr_right fun hx => by rw [h hx]
    rw [this]
    refine and_congr_right fun _ => contDiffOn_congr fun x hx => ?_
    simp only [h hx.1]
  isPlot p := SmoothFamily X p
  isPlotOn_univ := by simp [SmoothFamily]
  isPlot_const x U f := by
    refine ⟨?_, contDiffOn_const⟩
    by_cases h : Lies x.left U <;> simp [h]
  isPlotOn_reparam {n m u v hu} hv {p f} h hp hf U g := by
    obtain ⟨h1, h2⟩ := hp U g
    have e : v ∩ {x | Lies ((p ∘ f) x).left U} = v ∩ f ⁻¹' (u ∩ {u | Lies (p u).left U}) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Function.comp]
      exact ⟨fun a => ⟨a.1, h a.1, a.2⟩, fun a => ⟨a.1, a.2.2⟩⟩
    rw [e]
    exact ⟨hf.continuousOn.isOpen_inter_preimage hv h1,
      h2.comp (hf.mono Set.inter_subset_left) fun x hx => hx.2⟩
  locality {n u} hu {p} hp U g := by
    constructor
    · rw [isOpen_iff_mem_nhds]
      rintro x ⟨hx, hx'⟩
      obtain ⟨v, hv, hxv, h⟩ := hp x hx
      filter_upwards [(h U g).1.mem_nhds ⟨hxv, hx'⟩, hu.mem_nhds hx] with y hy hy'
      exact ⟨hy', hy.2⟩
    · rintro x ⟨hx, hx'⟩
      obtain ⟨v, hv, hxv, h⟩ := hp x hx
      exact (((h U g).2 x ⟨hxv, hx'⟩).contDiffAt ((h U g).1.mem_nhds ⟨hxv, hx'⟩)).contDiffWithinAt

lemma smooth_comp {X Y : Over SpecR} (f : X ⟶ Y) {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → Pts X}
    (hp : SmoothFamily X p) : SmoothFamily Y fun u => p u ≫ f := by
  intro U g
  have h := hp (f.left ⁻¹ᵁ U) (f.left.app U g)
  exact ⟨h.1, h.2.congr fun u _ => value₀_comp (p u).left f.left U g⟩

lemma smooth_imm {X Y : Over SpecR} (j : X ⟶ Y) [IsOpenImmersion j.left] {n : ℕ}
    {p : EuclideanSpace ℝ (Fin n) → Pts X}
    (hp : SmoothFamily Y fun u => p u ≫ j) : SmoothFamily X p := by
  intro U g
  have key : ∀ s : Pts X, Lies (s ≫ j).left (j.left ''ᵁ U) ↔ Lies s.left U := fun s => by
    simp only [Lies, Over.comp_left, Scheme.Hom.comp_preimage, Scheme.Hom.preimage_image_eq]
  have := hp (j.left ''ᵁ U) ((j.left.appIso U).inv g)
  simp only [key] at this
  refine ⟨this.1, this.2.congr fun u hu => ?_⟩
  have h : Lies (p u).left U := hu
  have h' := (key (p u)).2 h
  simp only [value₀, h, h', dif_pos]
  symm
  refine (value_comp (p u).left j.left _ h' _).trans ?_
  rw [← CommRingCat.comp_apply, Scheme.Hom.appIso_inv_app]
  exact value_res _ _ _ (Scheme.Hom.preimage_image_eq _ _).le _ _ _

lemma smooth_affine {X : Over SpecR} [IsAffine X.left] {n : ℕ}
    {p : EuclideanSpace ℝ (Fin n) → Pts X}
    (hp : ∀ g : Γ(X.left, ⊤), ContDiff ℝ ∞ fun u => value (p u).left ⊤ (lies_top _) g) :
    SmoothFamily X p := by
  intro U f
  have key : ∀ u, Lies (p u).left U → {u | Lies (p u).left U} ∈ 𝓝 u ∧
      ContDiffAt ℝ ∞ (fun u => value₀ (p u).left U f) u := by
    intro u hu
    obtain ⟨g, hg, hx⟩ := (isAffineOpen_top X.left).exists_basicOpen_le
      ⟨_, (lies_iff _ _).1 hu⟩ trivial
    have hug := (lies_basicOpen _ _ (lies_top _) g).1 ((lies_iff _ _).2 hx)
    have hev : ∀ᶠ v in 𝓝 u, value (p v).left ⊤ (lies_top _) g ≠ 0 :=
      (hp g).continuous.continuousAt.eventually_ne hug
    have hL : ∀ v, value (p v).left ⊤ (lies_top _) g ≠ 0 → Lies (p v).left U := fun v hv =>
      ((lies_basicOpen _ _ (lies_top _) g).2 hv).trans ((p v).left.preimage_mono hg)
    refine ⟨hev.mono hL, ?_⟩
    have := (isAffineOpen_top X.left).isLocalization_basicOpen g
    obtain ⟨k, a, ha⟩ := IsLocalization.Away.surj g (X.left.presheaf.map (homOfLE hg).op f)
    refine (((hp a).contDiffAt).div ((hp g).contDiffAt.pow k) (pow_ne_zero k hug)).congr_of_eventuallyEq
      (hev.mono fun v hv => ?_)
    have hb := (lies_basicOpen _ _ (lies_top _) g).2 hv
    simp only [value₀, hL v hv, dif_pos]
    change _ = value (p v).left ⊤ (lies_top _) a / value (p v).left ⊤ (lies_top _) g ^ k
    rw [eq_div_iff (pow_ne_zero k hv), ← value_res _ _ _ hg _ hb,
      ← value_res _ _ _ (X.left.basicOpen_le g) _ hb g, ← value_res _ _ _ (X.left.basicOpen_le g) _ hb a]
    have := congrArg (value (p v).left _ hb) ha
    simp only [value_eq, map_mul, map_pow] at this ⊢
    exact this
  exact ⟨isOpen_iff_mem_nhds.2 fun u hu => (key u hu).1,
    fun u hu => (key u hu).2.contDiffWithinAt⟩

lemma value_spec {A : CommRingCat.{0}} (φ : A ⟶ CommRingCat.of ℝ) (a : A) :
    value (Spec.map φ) ⊤ (lies_top _) ((Scheme.ΓSpecIso A).inv a) = φ.hom a := by
  have h : (Spec.map φ).appLE ⊤ ⊤ le_top = (Spec.map φ).appTop := Scheme.Hom.appLE_eq_app _
  have h2 : (Scheme.ΓSpecIso A).inv ≫ (Spec.map φ).appLE ⊤ ⊤ le_top ≫
      (Scheme.ΓSpecIso (CommRingCat.of ℝ)).hom = φ := by
    rw [h, ← Scheme.ΓSpecIso_inv_naturality_assoc]
    simp
  exact congrArg (fun q => q.hom a) h2

lemma value_affine {A : Type} [CommRing A] [Algebra ℝ A] (s : Pts (Aff A)) (a : A) :
    value s.left ⊤ (lies_top _) ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)
      = (Spec.preimage s.left).hom a := by
  have h := value_spec (Spec.preimage s.left) a
  simp only [Spec.map_preimage] at h
  exact h

lemma ev_alg {A : Type} [CommRing A] [Algebra ℝ A] (s : Pts (Aff A)) (r : ℝ) :
    (Spec.preimage s.left).hom (algebraMap ℝ A r) = r := by
  have h := Over.w s
  obtain ⟨φ, hφ⟩ := Spec.map_surjective s.left
  rw [← hφ, Spec.preimage_map]
  rw [← hφ] at h
  have h2 : CommRingCat.ofHom (algebraMap ℝ A) ≫ φ = 𝟙 _ := by
    apply Spec.map_injective
    simpa using h
  exact congrArg (fun q => q.hom r) h2

/-- the algebra map -/
noncomputable def ev {A : Type} [CommRing A] [Algebra ℝ A] (s : Pts (Aff A)) : A →ₐ[ℝ] ℝ :=
  { (Spec.preimage s.left).hom with commutes' := ev_alg s }

lemma ev_aeval {A : Type} [CommRing A] [Algebra ℝ A] {m : ℕ} (a : Fin m → A)
    (s : Pts (Aff A)) (P : MvPolynomial (Fin m) ℝ) :
    ev s (MvPolynomial.aeval a P) = MvPolynomial.eval (fun i => coords a s i) P := by
  rw [MvPolynomial.comp_aeval_apply]
  rfl

/-- point from algebra map -/
noncomputable def pt {A : Type} [CommRing A] [Algebra ℝ A] (φ : A →ₐ[ℝ] ℝ) : Pts (Aff A) :=
  Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom)) (by
    have : CommRingCat.ofHom (algebraMap ℝ A) ≫ CommRingCat.ofHom φ.toRingHom = 𝟙 _ := by
      ext r; exact φ.commutes r
    change Spec.map _ ≫ Spec.map _ = 𝟙 _
    rw [← Spec.map_comp, this]; simp)

lemma smooth_poly {m n : ℕ} (P : MvPolynomial (Fin m) ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ fun u => MvPolynomial.eval (fun i => c u i) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simpa using contDiff_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (contDiff_euclidean.1 hc i)

lemma aff_plot {m : ℕ} {A : Type} [CommRing A] [Algebra ℝ A] (a : Fin m → A)
    (ha : Function.Surjective (MvPolynomial.aeval (R := ℝ) a)) (n : ℕ)
    (p : EuclideanSpace ℝ (Fin n) → Pts (Aff A)) :
    SmoothFamily (Aff A) p ↔ ContDiff ℝ ∞ fun u => coords a (p u) := by
  constructor
  · intro h
    rw [contDiff_euclidean]
    intro i
    have h1 := (h ⊤ ((Scheme.ΓSpecIso (CommRingCat.of A)).inv (a i))).2
    have e : {u | Lies (p u).left ⊤} = Set.univ := Set.eq_univ_of_forall fun u => lies_top _
    rw [e, contDiffOn_univ] at h1
    refine (congrArg (ContDiff ℝ ∞) (funext fun u => ?_)).mpr h1
    rw [value₀, dif_pos (lies_top _)]
    exact (value_affine _ _).symm
  · intro h
    have : IsAffine (Aff A).left := inferInstanceAs (IsAffine (Spec _))
    refine smooth_affine fun g => ?_
    obtain ⟨b, rfl⟩ := (Scheme.ΓSpecIso (CommRingCat.of A)).symm.commRingCatIsoToRingEquiv.surjective g
    obtain ⟨P, rfl⟩ := ha b
    refine (congrArg (ContDiff ℝ ∞) (funext fun u => ?_)).mpr (smooth_poly P _ h)
    exact (value_affine _ _).trans (ev_aeval a (p u) P)

lemma aff_inj {m : ℕ} {A : Type} [CommRing A] [Algebra ℝ A] (a : Fin m → A)
    (ha : Function.Surjective (MvPolynomial.aeval (R := ℝ) a)) : Function.Injective (coords a) := by
  intro s t h
  apply Over.OverMorphism.ext
  rw [← Spec.map_preimage s.left, ← Spec.map_preimage t.left]
  congr 1
  ext b
  obtain ⟨P, rfl⟩ := ha b
  have e := congrArg (fun v : EuclideanSpace ℝ (Fin m) => MvPolynomial.eval (fun i => v i) P) h
  exact (ev_aeval a s P).trans (e.trans (ev_aeval a t P).symm)

lemma aff_range {m : ℕ} {A : Type} [CommRing A] [Algebra ℝ A] (a : Fin m → A)
    (ha : Function.Surjective (MvPolynomial.aeval (R := ℝ) a)) :
    Set.range (coords a) = {v | ∀ P : MvPolynomial (Fin m) ℝ, MvPolynomial.aeval a P = 0 →
          MvPolynomial.eval (fun i => v i) P = 0} := by
  ext v
  constructor
  · rintro ⟨s, rfl⟩ P hP
    rw [← ev_aeval, hP, map_zero]
  · intro hv
    let φ : A →ₐ[ℝ] ℝ := AlgHom.liftOfSurjective (MvPolynomial.aeval a) ha
      (MvPolynomial.aeval fun i => v i) (fun P hP => hv P hP)
    have hφ : ∀ P, φ (MvPolynomial.aeval a P) = MvPolynomial.aeval (fun i => v i) P := fun P =>
      AlgHom.liftOfSurjective_apply ..
    refine ⟨pt φ, ?_⟩
    ext i
    change (Spec.preimage (Spec.map (CommRingCat.ofHom φ.toRingHom))).hom (a i) = _
    rw [Spec.preimage_map]
    simpa using hφ (MvPolynomial.X i)

lemma range_imm {X Y : Over SpecR} (j : X ⟶ Y) [IsOpenImmersion j.left] (s : Pts Y) :
    s ∈ Set.range (fun s : Pts X => s ≫ j) ↔ Lies s.left j.left.opensRange := by
  constructor
  · rintro ⟨t, rfl⟩
    simp [Lies]
  · intro h
    have h' : Set.range s.left ⊆ Set.range j.left := by
      rintro _ ⟨x, rfl⟩
      exact h (show x ∈ (⊤ : SpecR.Opens) from trivial)
    refine ⟨Over.homMk (IsOpenImmersion.lift j.left s.left h') ?_, ?_⟩
    · rw [← Over.w j, IsOpenImmersion.lift_fac_assoc]
      exact Over.w s
    · ext1
      simp

end OMA_Helpers

open OMA_Helpers AlgebraicGeometry CategoryTheory Diffeology OMA.S_mo_236692 in
theorem OMA.solution : type_of% @OMA.S_mo_236692.main := by
  refine ⟨fun X => .ofCorePlotsOn (core X), fun X n p => Iff.rfl, fun X Y f n p hp =>
    smooth_comp f hp, fun m => ?_, fun m A _ _ a ha => ⟨aff_inj a ha, aff_range a ha, aff_plot a ha⟩,
    fun X Y j _ => ⟨fun s t h => ?_, ?_, fun n p => ⟨smooth_comp j, smooth_imm j⟩⟩⟩
  · have hX : Function.Surjective (MvPolynomial.aeval (R := ℝ)
        (MvPolynomial.X (R := ℝ) (σ := Fin m))) := fun P => ⟨P, by simp⟩
    refine ⟨⟨aff_inj _ hX, ?_⟩, aff_plot _ hX⟩
    rw [← Set.range_eq_univ, aff_range _ hX]
    refine Set.eq_univ_of_forall fun v P hP => ?_
    have : P = 0 := by simpa using hP
    simp [this]
  · apply Over.OverMorphism.ext
    rw [← cancel_mono j.left]
    exact congrArg (fun q => q.left) h
  · refine (@isOpen_iff_preimages_plots _ (.ofCorePlotsOn (core Y)) _).2 fun n p hp => ?_
    have e : p ⁻¹' (Set.range fun s : Pts X => s ≫ j) = {u | Lies (p u).left j.left.opensRange} := by
      ext u; exact range_imm j (p u)
    rw [e]
    exact ((show SmoothFamily Y p from hp) _ 0).1
