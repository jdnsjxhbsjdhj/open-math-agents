import OMAStatements.S_mo_308377
import Mathlib

open TensorProduct

namespace Aux308377
universe u

section points
variable {S B : Type u} [CommRing S] [CommRing B] [Algebra S B]

theorem field_point [Module.FaithfullyFlat S B] [Algebra.FiniteType S B] (L : Type u) [Field L] [IsAlgClosed L]
    [Algebra S L] : Nonempty (B →ₐ[S] L) := by
  haveI : Nontrivial (L ⊗[S] B) := inferInstance
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (L ⊗[S] B)
  letI := Ideal.Quotient.field m
  haveI : Module.Finite L ((L ⊗[S] B) ⧸ m) := finite_of_finite_type_of_isJacobsonRing L _
  let e : L ≃ₐ[L] ((L ⊗[S] B) ⧸ m) := AlgEquiv.ofBijective (Algebra.ofId L _) IsAlgClosed.algebraMap_bijective_of_isIntegral
  exact ⟨((e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ L m)).restrictScalars S).comp Algebra.TensorProduct.includeRight⟩

theorem artin_point [Module.FaithfullyFlat S B] [Algebra.Smooth S B] (A : Type u) [CommRing A] [Algebra S A]
    [IsArtinianRing A] (h : ∀ m : Ideal A, ∀ _ : m.IsMaximal, ∃ (K : Type u) (_ : Field K) (_ : IsAlgClosed K) (g : K →+* A), g.IsIntegral) :
    Nonempty (B →ₐ[S] A) := by
  have hp : ∀ m : MaximalSpectrum A, Nonempty (B →ₐ[S] (A ⧸ m.asIdeal)) := by
    intro m
    haveI := m.isMaximal
    letI := Ideal.Quotient.field m.asIdeal
    obtain ⟨K, _, _, g, hg⟩ := h m.asIdeal m.isMaximal
    have h1 : ((Ideal.Quotient.mk m.asIdeal).comp g).IsIntegral :=
      RingHom.IsIntegral.trans _ _ hg (RingHom.isIntegral_of_surjective _ Ideal.Quotient.mk_surjective)
    have h2 := IsAlgClosed.ringHom_bijective_of_isIntegral _ h1
    haveI : IsAlgClosed (A ⧸ m.asIdeal) := IsAlgClosed.of_ringEquiv K _ (RingEquiv.ofBijective _ h2)
    exact field_point (A ⧸ m.asIdeal)
  let F : B →ₐ[S] (∀ m : MaximalSpectrum A, A ⧸ m.asIdeal) := AlgHom.pi fun m => (hp m).some
  let G : B →ₐ[S] (A ⧸ nilradical A) :=
    ((IsArtinianRing.quotNilradicalEquivPi A).symm.toAlgHom.restrictScalars S).comp F
  exact ⟨Algebra.FormallySmooth.lift (nilradical A) IsArtinianRing.isNilpotent_nilradical G⟩

theorem geometric_point {R : Type u} [CommRing R] [Algebra R S] [Module.Finite R S] [Module.FaithfullyFlat S B]
    [Algebra.Smooth S B] (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K] : Nonempty (B →ₐ[S] S ⊗[R] K) := by
  let g : K →+* S ⊗[R] K := (Algebra.TensorProduct.comm R K S).toRingHom.comp (algebraMap K (K ⊗[R] S))
  have hg : g.Finite := by
    refine RingHom.Finite.comp (RingHom.Finite.of_surjective _ (Algebra.TensorProduct.comm R K S).surjective) ?_
    exact RingHom.finite_algebraMap.2 inferInstance
  haveI : IsArtinianRing (S ⊗[R] K) := by
    letI := g.toAlgebra
    haveI : Module.Finite K (S ⊗[R] K) := hg
    exact IsArtinianRing.of_finite K _
  exact artin_point _ fun m _ => ⟨K, _, ‹_›, g, hg.to_isIntegral⟩

end points

section weil
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

/-- contraction with a linear form on S -/
noncomputable def ctr (T : Type u) [CommRing T] [Algebra R T] (c : S →ₗ[R] R) : S ⊗[R] T →ₗ[R] T :=
  (TensorProduct.lid R T).toLinearMap ∘ₗ LinearMap.rTensor T c

theorem ctr_tmul (T : Type u) [CommRing T] [Algebra R T] (c : S →ₗ[R] R) (x : S) (t : T) : ctr T c (x ⊗ₜ t) = c x • t := by
  simp [ctr]

theorem ctr_map {T T' : Type u} [CommRing T] [Algebra R T] [CommRing T'] [Algebra R T'] (c : S →ₗ[R] R) (f : T →ₐ[R] T')
    (z : S ⊗[R] T) : ctr T' c (Algebra.TensorProduct.map (AlgHom.id S S) f z) = f (ctr T c z) := by
  induction z with
  | zero => simp
  | tmul x t => simp [ctr_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

variable {d : ℕ} {s : Fin d → S} {c : Fin d → S →ₗ[R] R} (hs : ∀ x, ∑ j, c j x • s j = x)

include hs in
theorem expand {T : Type u} [CommRing T] [Algebra R T] (z : S ⊗[R] T) : ∑ j, s j ⊗ₜ[R] ctr T (c j) z = z := by
  induction z with
  | zero => simp
  | tmul x t =>
    conv_rhs => rw [← hs x, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ctr_tmul, TensorProduct.smul_tmul]
  | add x y hx hy =>
    conv_rhs => rw [← hx, ← hy]
    rw [← Finset.sum_add_distrib]
    simp [TensorProduct.tmul_add]

include hs in
theorem eq_zero_of_ctr {T : Type u} [CommRing T] [Algebra R T] (z : S ⊗[R] T) (h : ∀ j, ctr T (c j) z = 0) : z = 0 := by
  rw [← expand hs z]
  simp [h]

variable (R s) in
/-- the point of affine n-space over S ⊗ T with coordinates given by v -/
noncomputable def ev {n : ℕ} {T : Type u} [CommRing T] [Algebra R T] (v : Fin n × Fin d → T) :
    MvPolynomial (Fin n) S →ₐ[S] S ⊗[R] T :=
  MvPolynomial.aeval fun i => ∑ j, s j ⊗ₜ[R] v (i, j)

theorem ev_map {n : ℕ} {T T' : Type u} [CommRing T] [Algebra R T] [CommRing T'] [Algebra R T'] (v : Fin n × Fin d → T)
    (f : T →ₐ[R] T') : (Algebra.TensorProduct.map (AlgHom.id S S) f).comp (ev R s v) = ev R s (f ∘ v) := by
  ext i
  simp [ev]

variable (s c) in
/-- the equations for the coordinates of points of the zero set of G -/
def rel {n : ℕ} (G : Finset (MvPolynomial (Fin n) S)) : Set (MvPolynomial (Fin n × Fin d) R) :=
  Set.range fun p : Fin d × G => ctr _ (c p.1) (ev R s (MvPolynomial.X (R := R)) p.2.1)

variable (s c) in
abbrev W {n : ℕ} (G : Finset (MvPolynomial (Fin n) S)) : Type u := MvPolynomial (Fin n × Fin d) R ⧸ Ideal.span (rel s c G)

theorem ev_X {n : ℕ} {T : Type u} [CommRing T] [Algebra R T] (v : Fin n × Fin d → T) (g : MvPolynomial (Fin n) S) (j : Fin d) :
    MvPolynomial.aeval v (ctr _ (c j) (ev R s (MvPolynomial.X (R := R)) g)) = ctr T (c j) (ev R s v g) := by
  rw [← ctr_map, ← AlgHom.comp_apply, ev_map]
  congr 3
  ext p
  simp

variable (s c) in
noncomputable def x {n : ℕ} (G : Finset (MvPolynomial (Fin n) S)) (p : Fin n × Fin d) : W s c G := Ideal.Quotient.mk _ (MvPolynomial.X p)

include hs in
theorem ev_x {n : ℕ} (G : Finset (MvPolynomial (Fin n) S)) (g : MvPolynomial (Fin n) S) (hg : g ∈ G) : ev R s (x s c G) g = 0 := by
  apply eq_zero_of_ctr hs
  intro j
  have h : x s c G = (Ideal.Quotient.mkₐ R (Ideal.span (rel s c G))) ∘ (MvPolynomial.X (R := R)) := rfl
  rw [h, ← ev_map, AlgHom.comp_apply, ctr_map]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨(j, ⟨g, hg⟩), rfl⟩)

theorem exists_hom {n : ℕ} (G : Finset (MvPolynomial (Fin n) S)) {T : Type u} [CommRing T] [Algebra R T]
    (v : Fin n × Fin d → T) (h : ∀ g ∈ G, ev R s v g = 0) : ∃ φ : W s c G →ₐ[R] T, ∀ p, φ (x s c G p) = v p := by
  refine ⟨Ideal.Quotient.liftₐ _ (MvPolynomial.aeval v) ?_, fun p => ?_⟩
  · intro a ha
    have : Ideal.span (rel s c G) ≤ RingHom.ker (MvPolynomial.aeval (R := R) v) := by
      rw [Ideal.span_le]
      rintro _ ⟨⟨j, g⟩, rfl⟩
      change MvPolynomial.aeval v _ = 0
      dsimp only
      rw [ev_X, h g.1 g.2, map_zero]
    exact this ha
  · change MvPolynomial.aeval v (MvPolynomial.X p) = v p
    simp

theorem factor {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] [Algebra S A] [Algebra S B] [Algebra S C]
    (f : A →ₐ[S] B) (hf : Function.Surjective f) (g : A →ₐ[S] C) (h : ∀ a, f a = 0 → g a = 0) :
    ∃ β : B →ₐ[S] C, ∀ a, β (f a) = g a := by
  refine ⟨(Ideal.Quotient.liftₐ (RingHom.ker f) g h).comp (Ideal.quotientKerAlgEquivOfSurjective hf).symm.toAlgHom, fun a => ?_⟩
  have : (Ideal.quotientKerAlgEquivOfSurjective hf).symm (f a) = Ideal.Quotient.mk _ a := by
    rw [AlgEquiv.symm_apply_eq]
    rfl
  rw [AlgHom.comp_apply]
  change Ideal.Quotient.liftₐ (RingHom.ker f) g h ((Ideal.quotientKerAlgEquivOfSurjective hf).symm (f a)) = g a
  rw [this]
  rfl

variable {B : Type u} [CommRing B] [Algebra S B]

theorem ker_zero {n : ℕ} {G : Finset (MvPolynomial (Fin n) S)} {q : MvPolynomial (Fin n) S →ₐ[S] B}
    (hG : Ideal.span (G : Set (MvPolynomial (Fin n) S)) = RingHom.ker q) {C : Type*} [CommRing C] [Algebra S C]
    (e : MvPolynomial (Fin n) S →ₐ[S] C) (h : ∀ g ∈ G, e g = 0) (a) (ha : q a = 0) : e a = 0 := by
  have h1 : Ideal.span (G : Set (MvPolynomial (Fin n) S)) ≤ RingHom.ker e := Ideal.span_le.2 fun g hg => h g hg
  exact h1 (hG ▸ (show a ∈ RingHom.ker q from ha))

include hs in
theorem smooth_W [Algebra.Smooth S B] {n : ℕ} (G : Finset (MvPolynomial (Fin n) S)) (q : MvPolynomial (Fin n) S →ₐ[S] B)
    (hq : Function.Surjective q) (hG : Ideal.span (G : Set (MvPolynomial (Fin n) S)) = RingHom.ker q) :
    Algebra.Smooth R (W s c G) := by
  have hfp : Algebra.FinitePresentation R (W s c G) := by
    refine Algebra.FinitePresentation.quotient ?_
    have h1 : (rel s c G).Finite := Set.finite_range _
    exact ⟨h1.toFinset, by simp⟩
  refine ⟨?_, hfp⟩
  apply Algebra.FormallySmooth.of_comp_surjective
  intro T _ _ J hJ φ
  let π : T →ₐ[R] T ⧸ J := Ideal.Quotient.mkₐ R J
  let Pm : S ⊗[R] T →ₐ[S] S ⊗[R] (T ⧸ J) := Algebra.TensorProduct.map (AlgHom.id S S) π
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hPm : Function.Surjective Pm := by
    intro z
    induction z with
    | zero => exact ⟨0, map_zero _⟩
    | tmul a b => obtain ⟨t, rfl⟩ := hπ b; exact ⟨a ⊗ₜ t, by simp [Pm]⟩
    | add a b ha hb => obtain ⟨a', rfl⟩ := ha; obtain ⟨b', rfl⟩ := hb; exact ⟨a' + b', map_add _ _ _⟩
  -- elements of the kernel have contractions in J
  have hker : ∀ z, Pm z = 0 → ∀ j, ctr T (c j) z ∈ J := by
    intro z hz j
    have h1 : π (ctr T (c j) z) = 0 := by rw [← ctr_map]; exact (congrArg _ hz).trans (map_zero _)
    exact Ideal.Quotient.eq_zero_iff_mem.1 h1
  have hnil : IsNilpotent (RingHom.ker Pm) := by
    refine ⟨2, ?_⟩
    rw [Ideal.zero_eq_bot, eq_bot_iff, pow_two, Ideal.mul_le]
    intro a ha b hb
    rw [← expand hs a, ← expand hs b, Finset.sum_mul_sum]
    refine Ideal.sum_mem _ fun i _ => Ideal.sum_mem _ fun j _ => ?_
    have h1 : ctr T (c i) a * ctr T (c j) b ∈ J ^ 2 := by
      rw [pow_two]
      exact Ideal.mul_mem_mul (hker a ha i) (hker b hb j)
    rw [hJ, Ideal.mem_bot] at h1
    simp [h1]
  obtain ⟨β, hβ⟩ := factor q hq (ev R s (φ ∘ x s c G)) (ker_zero hG _ fun g hg => by
    rw [← ev_map, AlgHom.comp_apply, ev_x hs G g hg, map_zero])
  let β' : B →ₐ[S] S ⊗[R] T := Algebra.FormallySmooth.liftOfSurjective β Pm hPm hnil
  have hβ' : ∀ b, Pm (β' b) = β b := fun b => Algebra.FormallySmooth.liftOfSurjective_apply β Pm hPm hnil b
  choose w hw using fun p => hπ (φ (x s c G p))
  let ε : Fin n × Fin d → T := fun p => ctr T (c p.2) (β' (q (MvPolynomial.X p.1)) - ∑ j, s j ⊗ₜ[R] w (p.1, j))
  have hε : ∀ p, ε p ∈ J := by
    intro p
    apply hker
    rw [map_sub, hβ', hβ, sub_eq_zero]
    simp [Pm, ev, hw]
  have hev : ev R s (w + ε) = β'.comp q := by
    ext i
    have h1 := expand hs (β' (q (MvPolynomial.X i)) - ∑ j, s j ⊗ₜ[R] w (i, j))
    simp only [ev, MvPolynomial.aeval_X, Pi.add_apply, TensorProduct.tmul_add, Finset.sum_add_distrib, AlgHom.comp_apply]
    change _ + ∑ j, s j ⊗ₜ[R] ctr T (c j) _ = _
    rw [h1]
    ring
  obtain ⟨ψ, hψ⟩ := exists_hom (c := c) G (w + ε) (fun g hg => by
    have : q g = 0 := by
      have h2 : g ∈ RingHom.ker q := hG ▸ Ideal.subset_span hg
      exact h2
    rw [hev, AlgHom.comp_apply, this, map_zero])
  refine ⟨ψ, ?_⟩
  apply Ideal.Quotient.algHom_ext
  ext p
  change π (ψ (x s c G p)) = φ (x s c G p)
  rw [hψ, ← hw p, Pi.add_apply, map_add]
  have : π (ε p) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (hε p)
  rw [this, add_zero]

include hs in
theorem flat_W [Module.Finite R S] [Algebra.Smooth S B] [Module.FaithfullyFlat S B] {n : ℕ} (G : Finset (MvPolynomial (Fin n) S)) (q : MvPolynomial (Fin n) S →ₐ[S] B)
    (hq : Function.Surjective q) (hG : Ideal.span (G : Set (MvPolynomial (Fin n) S)) = RingHom.ker q) :
    Module.FaithfullyFlat R (W s c G) := by
  haveI := smooth_W hs G q hq hG
  apply Module.FaithfullyFlat.of_comap_surjective
  intro p
  let K := AlgebraicClosure p.asIdeal.ResidueField
  obtain ⟨β⟩ := geometric_point (R := R) (S := S) (B := B) K
  let v : Fin n × Fin d → K := fun i => ctr K (c i.2) (β (q (MvPolynomial.X i.1)))
  have hev : ev R s v = β.comp q := by
    ext i
    have h1 := expand hs (β (q (MvPolynomial.X i)))
    simpa [ev] using h1
  obtain ⟨ψ, -⟩ := exists_hom (c := c) G v (fun g hg => by
    have : q g = 0 := by
      have h2 : g ∈ RingHom.ker q := hG ▸ Ideal.subset_span hg
      exact h2
    rw [hev, AlgHom.comp_apply, this, map_zero])
  refine ⟨⟨RingHom.ker ψ, RingHom.ker_isPrime _⟩, ?_⟩
  ext r
  change ψ (algebraMap R _ r) = 0 ↔ r ∈ p.asIdeal
  rw [AlgHom.commutes, IsScalarTower.algebraMap_apply R p.asIdeal.ResidueField K, map_eq_zero,
    Ideal.algebraMap_residueField_eq_zero]

end weil

/-- a smooth cover of the base over which a smooth faithfully flat algebra gets a point -/
theorem exists_cover {R S B : Type u} [CommRing R] [CommRing S] [CommRing B] [Algebra R S] [Algebra S B] [Module.Finite R S]
    [Module.Projective R S] [Algebra.Smooth S B] [Module.FaithfullyFlat S B] :
    ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra R R'), Algebra.Smooth R R' ∧ Module.FaithfullyFlat R R' ∧
      Nonempty (B →ₐ[S] S ⊗[R] R') := by
  obtain ⟨d, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R S
  let s : Fin d → S := fun j => f (Pi.single j 1)
  let c : Fin d → S →ₗ[R] R := fun j => LinearMap.proj j ∘ₗ g
  have hs : ∀ y, ∑ j, c j y • s j = y := by
    intro y
    have h1 : f (g y) = y := LinearMap.congr_fun hfg y
    conv_rhs => rw [← h1, LinearMap.pi_apply_eq_sum_univ f (g y)]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    refine congrArg f ?_
    ext i
    simp [Pi.single_apply, eq_comm]
  obtain ⟨n, q, hq, G, hG⟩ := (inferInstance : Algebra.FinitePresentation S B).out
  refine ⟨W s c G, inferInstance, inferInstance, smooth_W hs G q hq hG, flat_W hs G q hq hG, ?_⟩
  obtain ⟨β, -⟩ := factor q hq (ev R s (x s c G)) (ker_zero hG _ (ev_x hs G))
  exact ⟨β⟩

section torsor
open OMA.S_mo_308377
variable {S B H : Type u} [CommRing S] [CommRing B] [Algebra S B] [CommRing H] [HopfAlgebra S H]

theorem smooth_torsor [Algebra.Smooth S H] (ρ : B →ₐ[S] B ⊗[S] H) (h : IsTorsor S H B ρ) : Algebra.Smooth S B := by
  haveI := h.faithfullyFlat
  haveI : Algebra.Smooth B (B ⊗[S] B) := Algebra.Smooth.of_equiv
    (AlgEquiv.ofBijective (orbitMap ρ (AlgHom.id S B)) h.orbit_bijective).symm
  exact Algebra.Smooth.of_smooth_tensorProduct_of_faithfullyFlat B

theorem orbit_bij (ρ : B →ₐ[S] B ⊗[S] H) (h : Function.Bijective (orbitMap ρ (AlgHom.id S B)))
    (T : Type u) [CommRing T] [Algebra S T] (σ : B →ₐ[S] T) : Function.Bijective (orbitMap ρ σ) := by
  letI : Algebra B T := σ.toRingHom.toAlgebra
  haveI : IsScalarTower S B T := IsScalarTower.of_algebraMap_eq fun r => (σ.commutes r).symm
  let e : B ⊗[S] B ≃ₗ[B] B ⊗[S] H := (AlgEquiv.ofBijective (orbitMap ρ (AlgHom.id S B)) h).toLinearEquiv
  let E : T ⊗[S] B ≃ₗ[T] T ⊗[S] H :=
    (AlgebraTensorModule.cancelBaseChange S B T T B).symm ≪≫ₗ (AlgebraTensorModule.congr (LinearEquiv.refl T T) e) ≪≫ₗ
      AlgebraTensorModule.cancelBaseChange S B T T H
  have hE : ∀ z, E z = orbitMap ρ σ z := by
    intro z
    induction z with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | tmul t b =>
      have h1 : ∀ w : B ⊗[S] H, AlgebraTensorModule.cancelBaseChange S B T T H (t ⊗ₜ[B] w) =
          (t ⊗ₜ[S] (1 : H)) * Algebra.TensorProduct.map σ (AlgHom.id S H) w := by
        intro w
        induction w with
        | zero => simp
        | add a b ha hb => simp [TensorProduct.tmul_add, ha, hb, mul_add]
        | tmul a b =>
          simp only [AlgebraTensorModule.cancelBaseChange_tmul, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul,
            one_mul, AlgHom.id_apply, Algebra.smul_def]
          rw [mul_comm]
          rfl
      have h2 : e (1 ⊗ₜ b) = ρ b := by
        change orbitMap ρ (AlgHom.id S B) (1 ⊗ₜ b) = ρ b
        simp only [orbitMap, Algebra.TensorProduct.lift_tmul, map_one, one_mul, AlgHom.comp_apply, Algebra.TensorProduct.map_id, AlgHom.id_apply]
      simp only [E, LinearEquiv.trans_apply, AlgebraTensorModule.cancelBaseChange_symm_tmul, AlgebraTensorModule.congr_tmul,
        LinearEquiv.refl_apply, h2, h1]
      simp [orbitMap]
  have : (orbitMap ρ σ : T ⊗[S] B → T ⊗[S] H) = E := funext fun z => (hE z).symm
  rw [this]
  exact E.bijective

end torsor

end Aux308377

open Aux308377 in
theorem OMA.solution : type_of% @OMA.S_mo_308377.main := by
  intro R S H _ _ _ _ _ _ _ _ B _ _ ρ h
  haveI := h.faithfullyFlat
  haveI := smooth_torsor ρ h
  obtain ⟨R', i1, i2, h1, h2, ⟨σ⟩⟩ := exists_cover (R := R) (S := S) (B := B)
  exact ⟨R', i1, i2, h1, h2, σ, orbit_bij ρ h.orbit_bijective _ σ⟩
