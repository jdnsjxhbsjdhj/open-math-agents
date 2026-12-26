import OMAReductions.R_mo_198739_R1
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Artinian

/-!
# Proof of mo-198739.R1.H1: Existence of a Q-simple abelian subvariety

Every positive-dimensional abelian variety A over Q admits a closed group-scheme immersion
from a Q-simple positive-dimensional abelian variety B (minimal positive Krull dimension).
We prove this by showing every proper (in particular finite-type quasi-compact) Q-scheme
has finite Krull dimension and taking a closed abelian subvariety of minimal positive
Krull dimension via well-ordering on ℕ.
-/

open AlgebraicGeometry CategoryTheory MonoidalCategory MonObj

namespace OMA.P_mo_198739_R1_H1

private lemma topologicalKrullDim_le_iSup_of_iUnion_eq_univ
    {X : Type*} [TopologicalSpace X] {κ : Type*}
    (U : κ → Set X) (hopen : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = Set.univ) :
    topologicalKrullDim X ≤ ⨆ i, topologicalKrullDim (U i) := by
  rw [topologicalKrullDim, Order.krullDim, iSup_le_iff]
  intro p
  obtain ⟨x, hx0⟩ := (p 0).isIrreducible.nonempty
  obtain ⟨i, hxU⟩ : ∃ i, x ∈ U i := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ x)
  have hZ_irr : ∀ k : Fin (p.length + 1),
      IsIrreducible (((↑) : U i → X) ⁻¹' (p k : Set X)) := by
    intro k
    refine ⟨⟨⟨x, hxU⟩, p.monotone (Fin.zero_le k) hx0⟩, ?_⟩
    intro W₁ W₂ hW₁ hW₂ hne₁ hne₂
    have hO₁ : IsOpen (((↑) : U i → X) '' W₁) := (hopen i).isOpenMap_subtype_val _ hW₁
    have hO₂ : IsOpen (((↑) : U i → X) '' W₂) := (hopen i).isOpenMap_subtype_val _ hW₂
    have h1 : ((p k : Set X) ∩ (((↑) : U i → X) '' W₁)).Nonempty := by
      rcases hne₁ with ⟨y, hy1, hy2⟩
      exact ⟨y.1, hy1, y, hy2, rfl⟩
    have h2 : ((p k : Set X) ∩ (((↑) : U i → X) '' W₂)).Nonempty := by
      rcases hne₂ with ⟨y, hy1, hy2⟩
      exact ⟨y.1, hy1, y, hy2, rfl⟩
    obtain ⟨z, hzk, ⟨y₁, hy₁, rfl⟩, ⟨y₂, hy₂, hy12⟩⟩ :=
      (p k).isIrreducible.isPreirreducible _ _ hO₁ hO₂ h1 h2
    have hy_eq : y₁ = y₂ := Subtype.ext hy12.symm
    subst hy_eq
    exact ⟨y₁, hzk, hy₁, hy₂⟩
  let Z : Fin (p.length + 1) → TopologicalSpace.IrreducibleCloseds (U i) :=
    fun k => ⟨((↑) : U i → X) ⁻¹' (p k : Set X), hZ_irr k,
      (p k).isClosed.preimage continuous_subtype_val⟩
  have hZ_strict : StrictMono Z := by
    intro a b hab
    have hlt : p a < p b := p.strictMono hab
    refine lt_of_le_of_ne (fun y hy => hlt.le hy) ?_
    intro heq
    have hne_compl : ((p b : Set X) ∩ (p a : Set X)ᶜ).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      have hsub : (p b : Set X) ⊆ (p a : Set X) := by
        intro z hz
        by_contra hza
        exact Set.eq_empty_iff_forall_notMem.mp h z ⟨hz, hza⟩
      exact hlt.not_ge hsub
    have hne_U : ((p b : Set X) ∩ U i).Nonempty :=
      ⟨x, p.monotone (Fin.zero_le b) hx0, hxU⟩
    obtain ⟨z, hzb, hzU, hza⟩ :=
      (p b).isIrreducible.isPreirreducible (U i) (p a : Set X)ᶜ
        (hopen i) (p a).isClosed.isOpen_compl hne_U hne_compl
    have hmem_b : (⟨z, hzU⟩ : U i) ∈ Z b := hzb
    rw [← heq] at hmem_b
    exact hza hmem_b
  let q : LTSeries (TopologicalSpace.IrreducibleCloseds (U i)) :=
    ⟨p.length, Z, fun _ => hZ_strict Fin.castSucc_lt_succ⟩
  calc (p.length : WithBot ℕ∞) = (q.length : WithBot ℕ∞) := rfl
    _ ≤ topologicalKrullDim (U i) := le_iSup (fun s : LTSeries _ => (s.length : WithBot ℕ∞)) q
    _ ≤ ⨆ j, topologicalKrullDim (U j) := le_iSup (fun j => topologicalKrullDim (U j)) i

private lemma ringKrullDim_lt_top_of_finiteType
    {R : Type*} [CommRing R] (f : ℚ →+* R) (hf : RingHom.FiniteType f) :
    ringKrullDim R < ⊤ := by
  let _ : Algebra ℚ R := f.toAlgebra
  have hft : Algebra.FiniteType ℚ R := hf
  obtain ⟨s, hs⟩ := hft.out
  let g : MvPolynomial s ℚ →ₐ[ℚ] R := MvPolynomial.aeval Subtype.val
  have hsurj : Function.Surjective g := by
    rw [← AlgHom.range_eq_top, eq_top_iff, ← hs, Algebra.adjoin_le_iff]
    intro r hr
    exact ⟨MvPolynomial.X ⟨r, hr⟩, by simp [g]⟩
  have hle : ringKrullDim R ≤ ringKrullDim (MvPolynomial s ℚ) :=
    ringKrullDim_le_of_surjective g.toRingHom hsurj
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add] at hle
  refine lt_of_le_of_lt hle ?_
  exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top _)

private lemma iSup_finset_lt_top {α : Type*} (s : Finset α) (f : s → WithBot ℕ∞)
    (hf : ∀ i : s, f i < ⊤) : ⨆ i : s, f i < ⊤ := by
  classical
  by_cases hs : s.Nonempty
  · obtain ⟨a, ha, hmax⟩ := s.exists_max_image (fun x => if h : x ∈ s then f ⟨x, h⟩ else ⊥) hs
    have hle : ⨆ i : s, f i ≤ f ⟨a, ha⟩ := by
      refine iSup_le fun i => ?_
      have hi := hmax i.1 i.2
      simp only [i.2, ha, dite_true] at hi
      exact hi
    exact lt_of_le_of_lt hle (hf ⟨a, ha⟩)
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    have : IsEmpty s := by
      rw [hs]
      exact ⟨fun x => nomatch x.2⟩
    rw [iSup_of_empty]
    exact WithBot.bot_lt_coe ⊤

private lemma topologicalKrullDim_lt_top_of_isProper
    (X : Over (Spec (CommRingCat.of ℚ))) [IsProper X.hom] :
    topologicalKrullDim X.left < ⊤ := by
  have hcomp : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have hex : ∀ x : X.left, ∃ U : X.left.affineOpens, x ∈ U.1 := by
    intro x
    obtain ⟨_, ⟨U, hUaff, rfl⟩, hxU, _⟩ := X.left.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ x) isOpen_univ
    exact ⟨⟨U, hUaff⟩, hxU⟩
  choose U hU using hex
  have hcov_all : (Set.univ : Set X.left) ⊆ ⋃ x : X.left, (U x).1 := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x, hU x⟩
  obtain ⟨s, hs⟩ := CompactSpace.isCompact_univ.elim_finite_subcover
    (fun x : X.left => ((U x).1 : Set X.left))
    (fun x => (U x).1.isOpen) hcov_all
  have hcov : ⋃ i : s, ((U i.1).1 : Set X.left) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hx := hs (Set.mem_univ x)
    simp only [Set.mem_iUnion] at hx
    rcases hx with ⟨a, ha, hxa⟩
    exact ⟨⟨a, ha⟩, hxa⟩
  have hle : topologicalKrullDim X.left ≤ ⨆ i : s, topologicalKrullDim ((U i.1).1 : Set X.left) :=
    topologicalKrullDim_le_iSup_of_iUnion_eq_univ
      (fun i : s => ((U i.1).1 : Set X.left)) (fun i => (U i.1).1.isOpen) hcov
  refine lt_of_le_of_lt hle (iSup_finset_lt_top s _ fun i => ?_)
  let V : X.left.affineOpens := U i.1
  let T : (Spec (CommRingCat.of ℚ)).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  have hle_pre : V.1 ≤ X.hom ⁻¹ᵁ T.1 := fun _ _ => trivial
  have hft1 : RingHom.FiniteType (X.hom.appLE T.1 V.1 hle_pre).hom :=
    HasRingHomProperty.appLE (P := @LocallyOfFiniteType) (f := X.hom) inferInstance T V hle_pre
  have hft0 : RingHom.FiniteType (Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv.hom :=
    RingHom.FiniteType.of_surjective _
      (Scheme.ΓSpecIso (CommRingCat.of ℚ)).commRingCatIsoToRingEquiv.symm.surjective
  have hft : RingHom.FiniteType
      ((X.hom.appLE T.1 V.1 hle_pre).hom.comp
        (Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv.hom) :=
    hft1.comp hft0
  have hrk : ringKrullDim Γ(X.left, V.1) < ⊤ := ringKrullDim_lt_top_of_finiteType _ hft
  have hhomeo : (V.1 : Set X.left) ≃ₜ PrimeSpectrum Γ(X.left, V.1) :=
    TopCat.homeoOfIso (Scheme.forgetToTop.mapIso V.2.isoSpec)
  have hdim_eq : topologicalKrullDim (V.1 : Set X.left) = ringKrullDim Γ(X.left, V.1) := by
    rw [hhomeo.isHomeomorph.topologicalKrullDim_eq, PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  change topologicalKrullDim (V.1 : Set X.left) < ⊤
  rw [hdim_eq]
  exact hrk

private lemma eq_natCast_of_pos_of_lt_top {d : WithBot ℕ∞} (h0 : 0 < d) (ht : d < ⊤) :
    ∃ n : ℕ, 0 < n ∧ d = (n : WithBot ℕ∞) := by
  cases d with
  | bot => exact absurd h0 (by simp)
  | coe e =>
    cases e with
    | top => exact absurd ht (lt_irrefl _)
    | coe n =>
      refine ⟨n, ?_, rfl⟩
      simpa using h0

end OMA.P_mo_198739_R1_H1

theorem OMA.solution : OMA.R_mo_198739_R1.H1 := by
  classical
  dsimp only [OMA.R_mo_198739_R1.H1]
  intro A hGrpA hPropA hGeomA hDimA
  let S := Spec (CommRingCat.of ℚ)
  have hltA : topologicalKrullDim A.left < ⊤ :=
    OMA.P_mo_198739_R1_H1.topologicalKrullDim_lt_top_of_isProper A
  obtain ⟨nA, hnA_pos, hnA_eq⟩ :=
    OMA.P_mo_198739_R1_H1.eq_natCast_of_pos_of_lt_top hDimA hltA
  let P : ℕ → Prop := fun n =>
    0 < n ∧ ∃ (B : Over S) (_ : GrpObj B) (f : B ⟶ A),
      IsProper B.hom ∧ GeometricallyIntegral B.hom ∧
      topologicalKrullDim B.left = (n : WithBot ℕ∞) ∧
      IsClosedImmersion f.left ∧ IsMonHom f
  have hexP : ∃ n, P n := by
    refine ⟨nA, hnA_pos, A, hGrpA, 𝟙 A, hPropA, hGeomA, hnA_eq, ?_, inferInstance⟩
    change IsClosedImmersion (𝟙 A.left)
    infer_instance
  let n0 := Nat.find hexP
  obtain ⟨hn0_pos, B, hGrpB, f, hBp, hBg, hBdim, hBci, hBmon⟩ := Nat.find_spec hexP
  refine ⟨B, hGrpB, f, hBp, hBg, ?_, hBci, hBmon, ?_⟩
  · rw [hBdim]
    exact_mod_cast hn0_pos
  · intro C hGrpC g hCp hCg hCdim hGci hGmon
    have hltC : topologicalKrullDim C.left < ⊤ :=
      OMA.P_mo_198739_R1_H1.topologicalKrullDim_lt_top_of_isProper C
    obtain ⟨m, hm_pos, hm_eq⟩ :=
      OMA.P_mo_198739_R1_H1.eq_natCast_of_pos_of_lt_top hCdim hltC
    have hPm : P m := by
      refine ⟨hm_pos, C, hGrpC, g ≫ f, hCp, hCg, hm_eq, ?_, ?_⟩
      · change IsClosedImmersion (g.left ≫ f.left)
        exact IsClosedImmersion.comp g.left f.left
      · infer_instance
    have hle : n0 ≤ m := Nat.find_min' hexP hPm
    rw [hBdim, hm_eq]
    exact WithBot.coe_le_coe.mpr (Nat.cast_le.mpr hle)
