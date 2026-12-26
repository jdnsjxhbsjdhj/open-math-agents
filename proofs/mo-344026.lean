import OMAStatements.S_mo_344026
import Mathlib.Algebra.DirectSum.Algebra
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Submodule
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Smooth.StandardSmooth

/-!
# Disproof of MO 344026: Self intersection number for special fibers

Counterexample for `n = 2`: let `S = Bl_{[0:0:1]}(ℙ²_ℂ)` (constructed as `Proj ℂ[s, st, w, st², wt]`
with grading `![1, 0, 1]`), `bl : S ⟶ ℙ²_ℂ` the blow-up with exceptional divisor `E ≅ ℙ¹_ℂ`, and
`π = bl × bl : S ×_ℂ S ⟶ ℙ²_ℂ ×_ℂ ℙ²_ℂ`. Then `π` is a proper morphism of smooth proper integral
complex varieties with `dim X = 4 = 2 * 2`, general fibers over `D_+(x₀) × D_+(x₀)` are single
points (dimension `0 < 2`), and the scheme-theoretic fiber over the closed point
`p = ([0:0:1], [0:0:1])` is isomorphic to `E ×_ℂ E ≅ ℙ¹_ℂ ×_ℂ ℙ¹_ℂ` (integral, dimension `2`).

The rational equivalence `[E] ~ [H] - [L]` on `S` (given by `div_S(a/c) = [E] + [L] - [H]`) yields
`[E × E] ~ [H × H] - [H × L] - [L × H] + [L × L]` via three principal divisors on `S ×_ℂ ℙ¹_ℂ`.
Since `E ∩ H = ∅` and `E ∩ L` is a single reduced point over `Spec ℂ`, the transverse intersection
sum is `1 * 0 + (-1) * 0 + (-1) * 0 + 1 * 1 = 1`, contradicting `< 0`.
-/

namespace Mo344026Proof

open AlgebraicGeometry CategoryTheory Limits
open scoped TensorProduct

noncomputable section

private abbrev specC : Scheme.{0} := OMA.S_mo_344026.specC

private abbrev Poly (k : ℕ) : Type := MvPolynomial (Fin k) ℂ

/-! ### Part 1: Generic helpers for affine covers by `Spec ℂ[Fin k]` -/

private lemma ringKrullDim_poly (k : ℕ) : ringKrullDim (Poly k) = (k : WithBot ℕ∞) := by
  have hC : ringKrullDim ℂ = 0 := by
    simpa [ringKrullDim] using (Order.krullDim_eq_zero_of_unique (α := PrimeSpectrum ℂ))
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, hC, Nat.card_fin, zero_add]

private lemma topologicalKrullDim_spec_poly (k : ℕ) :
    topologicalKrullDim (Spec (CommRingCat.of (Poly k))) = (k : WithBot ℕ∞) := by
  change topologicalKrullDim (PrimeSpectrum (Poly k)) = _
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ringKrullDim_poly]

private lemma closure_inter_open_eq {T : Type*} [TopologicalSpace T] {s u : Set T}
    (hs : IsIrreducible s) (hsc : IsClosed s) (hu : IsOpen u) (hsu : (s ∩ u).Nonempty) :
    closure (s ∩ u) = s := by
  refine Set.Subset.antisymm (closure_minimal Set.inter_subset_left hsc) ?_
  intro x hxs
  rw [mem_closure_iff]
  intro v hv hxv
  have h1 : (s ∩ (v ∩ u)).Nonempty :=
    hs.isPreirreducible v u hv hu ⟨x, hxs, hxv⟩ hsu
  exact h1.imp fun y ⟨hys, hyv, hyu⟩ => ⟨hyv, hys, hyu⟩

private lemma topologicalKrullDim_le_of_openCover {Z : Scheme.{0}} {ι : Type*}
    (U : ι → Scheme.{0}) (f : ∀ i, U i ⟶ Z) [∀ i, IsOpenImmersion (f i)]
    (hcov : ∀ x : Z, ∃ i, x ∈ (f i).opensRange) {d : WithBot ℕ∞}
    (hdim : ∀ i, topologicalKrullDim (U i) ≤ d) :
    topologicalKrullDim Z ≤ d := by
  rw [topologicalKrullDim]
  refine iSup_le fun s => ?_
  obtain ⟨x, hx0⟩ := (s 0).isIrreducible.nonempty
  obtain ⟨i, hxi⟩ := hcov x
  have hopen : IsOpen ((f i).opensRange : Set Z) := (f i).opensRange.isOpen
  have hemb : Topology.IsOpenEmbedding (f i).base := (f i).isOpenEmbedding
  have hpre_irr : ∀ j : Fin (s.length + 1),
      IsIrreducible ((f i).base ⁻¹' (s j : Set Z)) := fun j => by
    have hxj : x ∈ (s j : Set Z) := s.monotone (Fin.zero_le j) hx0
    have h1 : IsPreirreducible ((f i).base ⁻¹' (s j : Set Z)) :=
      (s j).isIrreducible.isPreirreducible.preimage hemb
    obtain ⟨y, hy⟩ := hxi
    exact ⟨⟨y, by simpa [hy] using hxj⟩, h1⟩
  have hpre_closed : ∀ j : Fin (s.length + 1),
      IsClosed ((f i).base ⁻¹' (s j : Set Z)) := fun j =>
    (s j).isClosed.preimage (f i).continuous
  let s' : LTSeries (TopologicalSpace.IrreducibleCloseds (U i)) :=
    { length := s.length
      toFun := fun j => ⟨(f i).base ⁻¹' (s j : Set Z), hpre_irr j, hpre_closed j⟩
      step := fun j => by
        have hlt : s j.castSucc < s j.succ := s.step j
        have hle : (f i).base ⁻¹' (s j.castSucc : Set Z) ⊆
            (f i).base ⁻¹' (s j.succ : Set Z) :=
          Set.preimage_mono hlt.le
        refine lt_of_le_of_ne hle fun heq => hlt.ne ?_
        apply TopologicalSpace.IrreducibleCloseds.ext
        have hsub : (s j.succ : Set Z) ∩ (f i).opensRange ⊆ (s j.castSucc : Set Z) := by
          rintro z ⟨hzs, y, rfl⟩
          have : y ∈ (f i).base ⁻¹' (s j.succ : Set Z) := hzs
          rw [← heq] at this
          exact this
        have hxj : x ∈ (s j.succ : Set Z) ∩ (f i).opensRange :=
          ⟨s.monotone (Fin.zero_le _) hx0, hxi⟩
        have hdense : closure ((s j.succ : Set Z) ∩ (f i).opensRange) = (s j.succ : Set Z) :=
          closure_inter_open_eq (s j.succ).isIrreducible (s j.succ).isClosed hopen ⟨x, hxj⟩
        refine Set.Subset.antisymm hlt.le ?_
        rw [← hdense]
        exact closure_minimal hsub (s j.castSucc).isClosed }
  calc (s.length : WithBot ℕ∞) = (s'.length : WithBot ℕ∞) := rfl
    _ ≤ topologicalKrullDim (U i) := le_iSup (fun t : LTSeries _ => (t.length : WithBot ℕ∞)) s'
    _ ≤ d := hdim i

private lemma topologicalKrullDim_ge_of_openImmersion {U Z : Scheme.{0}}
    (f : U ⟶ Z) [IsOpenImmersion f] :
    topologicalKrullDim U ≤ topologicalKrullDim Z := by
  have hemb : Topology.IsOpenEmbedding f.base := f.isOpenEmbedding
  rw [topologicalKrullDim]
  refine iSup_le fun s => ?_
  let s' : LTSeries (TopologicalSpace.IrreducibleCloseds Z) :=
    { length := s.length
      toFun := fun j => ⟨closure (f.base '' (s j : Set U)),
        ((s j).isIrreducible.image f.base f.continuous.continuousOn).closure, isClosed_closure⟩
      step := fun j => by
        have hlt : s j.castSucc < s j.succ := s.step j
        have hle : closure (f.base '' (s j.castSucc : Set U)) ⊆
            closure (f.base '' (s j.succ : Set U)) :=
          closure_mono (Set.image_mono hlt.le)
        refine lt_of_le_of_ne hle fun heq => hlt.ne ?_
        apply TopologicalSpace.IrreducibleCloseds.ext
        have hrec : ∀ k : Fin (s.length + 1),
            f.base ⁻¹' closure (f.base '' (s k : Set U)) = (s k : Set U) := fun k => by
          rw [← hemb.isInducing.closure_eq_preimage_closure_image, (s k).isClosed.closure_eq]
        rw [← hrec j.castSucc, ← hrec j.succ, heq] }
  exact le_iSup (fun t : LTSeries _ => (t.length : WithBot ℕ∞)) s'

private lemma isIntegral_of_openCover_commonPt {Z : Scheme.{0}} {ι : Type*} [Nonempty ι]
    (U : ι → Scheme.{0}) [∀ i, IsIntegral (U i)]
    (f : ∀ i, U i ⟶ Z) [∀ i, IsOpenImmersion (f i)]
    (hcov : ∀ x : Z, ∃ i, x ∈ (f i).opensRange)
    (hpt : ∃ z0 : Z, ∀ i, z0 ∈ (f i).opensRange) :
    IsIntegral Z := by
  obtain ⟨z0, hz0⟩ := hpt
  have hpre : PreirreducibleSpace Z :=
    { isPreirreducible_univ := by
        intro A B hAo hBo hAne hBne
        obtain ⟨a, _, ha⟩ := hAne
        obtain ⟨b, _, hb⟩ := hBne
        obtain ⟨ia, hia⟩ := hcov a
        obtain ⟨ib, hib⟩ := hcov b
        have hUirr : ∀ i, IsIrreducible ((f i).opensRange : Set Z) := fun i => by
          have : ((f i).opensRange : Set Z) = f i '' Set.univ := by
            ext x; simp [Scheme.Hom.opensRange]
          rw [this]
          exact (IrreducibleSpace.isIrreducible_univ (X := U i)).image _
            (f i).continuous.continuousOn
        have hAB_ia :=
          (hUirr ia).isPreirreducible A ((f ia).opensRange ∩ (f ib).opensRange) hAo
            ((f ia).opensRange.isOpen.inter (f ib).opensRange.isOpen)
            ⟨a, hia, ha⟩ ⟨z0, hz0 ia, hz0 ia, hz0 ib⟩
        obtain ⟨c, _, hcA, _, hcib⟩ := hAB_ia
        have h2 := (hUirr ib).isPreirreducible A B hAo hBo ⟨c, hcib, hcA⟩ ⟨b, hib, hb⟩
        exact h2.imp fun x ⟨_, hxA, hxB⟩ => ⟨Set.mem_univ x, hxA, hxB⟩ }
  have hirr : IrreducibleSpace Z :=
    @IrreducibleSpace.mk Z _ hpre ⟨z0⟩
  have hstalk : ∀ x : Z, _root_.IsReduced (Z.presheaf.stalk x) := fun x => by
    obtain ⟨i, y, rfl⟩ := hcov x
    exact isReduced_of_injective ((f i).stalkMap y).hom
      (ConcreteCategory.bijective_of_isIso ((f i).stalkMap y)).1
  have hred : IsReduced Z := @isReduced_of_isReduced_stalk Z hstalk
  exact @isIntegral_of_irreducibleSpace_of_isReduced Z hred hirr

private lemma isStandardSmooth_poly (k : ℕ) :
    Algebra.IsStandardSmoothOfRelativeDimension k ℂ (Poly k) := by
  let P : Algebra.SubmersivePresentation ℂ (Poly k) (Fin k) PEmpty :=
    { toPresentation :=
        { val := MvPolynomial.X
          σ' := id
          aeval_val_σ' := fun p => by simp
          relation := PEmpty.elim
          span_range_relation_eq_ker := by
            ext p
            change p ∈ Ideal.span (Set.range (PEmpty.elim : PEmpty → _)) ↔
              MvPolynomial.aeval (R := ℂ) (S₁ := Poly k) MvPolynomial.X p = 0
            rw [Set.range_eq_empty, Ideal.span_empty, Ideal.mem_bot,
              MvPolynomial.aeval_X_left_apply] }
      map := PEmpty.elim
      map_inj := fun a => a.elim
      jacobian_isUnit := by
        rw [Algebra.PreSubmersivePresentation.jacobian]
        have hdet : ∀ {R' : Type} [CommRing R'] {M : Type} [AddCommGroup M] [Module R' M]
            [Subsingleton M] (L : M →ₗ[R'] M), LinearMap.det L = 1 := fun L => by
          rw [Subsingleton.elim L LinearMap.id, LinearMap.det_id]
        rw [hdet, map_one]
        exact isUnit_one }
  refine ⟨Fin k, PEmpty, inferInstance, inferInstance, P, ?_⟩
  simp [Algebra.Presentation.dimension]

/-! ### Part 2: Graded subalgebra `AS ⊆ ℂ[s, t, w]` for `S = Bl_{[0:0:1]}(ℙ²)` -/

private abbrev P3C : Type := MvPolynomial (Fin 3) ℂ

private def sVar : P3C := MvPolynomial.X 0
private def tVar : P3C := MvPolynomial.X 1
private def wVar : P3C := MvPolynomial.X 2

private def gA : P3C := sVar
private def gB : P3C := sVar * tVar
private def gC : P3C := wVar
private def gD : P3C := sVar * tVar ^ 2
private def gE : P3C := wVar * tVar

private def genSetS : Set P3C := {gA, gB, gC, gD, gE}

private def AS : Subalgebra ℂ P3C := Algebra.adjoin ℂ genSetS

private def wtS : Fin 3 → ℕ := ![1, 0, 1]

private lemma gen_mem_wt {x : P3C} (hx : x ∈ genSetS) :
    x ∈ MvPolynomial.weightedHomogeneousSubmodule ℂ wtS 1 := by
  simp only [genSetS, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact MvPolynomial.isWeightedHomogeneous_X ℂ wtS 0
  · simpa [gB, sVar, tVar, wtS] using
      (MvPolynomial.isWeightedHomogeneous_X ℂ wtS 0).mul
        (MvPolynomial.isWeightedHomogeneous_X ℂ wtS 1)
  · exact MvPolynomial.isWeightedHomogeneous_X ℂ wtS 2
  · simpa [gD, sVar, tVar, wtS] using
      (MvPolynomial.isWeightedHomogeneous_X ℂ wtS 0).mul
        ((MvPolynomial.isWeightedHomogeneous_X ℂ wtS 1).pow 2)
  · simpa [gE, wVar, tVar, wtS] using
      (MvPolynomial.isWeightedHomogeneous_X ℂ wtS 2).mul
        (MvPolynomial.isWeightedHomogeneous_X ℂ wtS 1)

private lemma weightedHomogeneousComponent_mul (p q : P3C) (n : ℕ) :
    MvPolynomial.weightedHomogeneousComponent wtS n (p * q) =
      ∑ ij ∈ Finset.antidiagonal n,
        MvPolynomial.weightedHomogeneousComponent wtS ij.1 p *
        MvPolynomial.weightedHomogeneousComponent wtS ij.2 q := by
  ext d
  rw [MvPolynomial.coeff_weightedHomogeneousComponent, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_mul, MvPolynomial.coeff_weightedHomogeneousComponent]
  split_ifs with hd
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ⟨a, b⟩ hab => ?_
    rw [Finset.mem_antidiagonal] at hab
    have hsum : Finsupp.weight wtS a + Finsupp.weight wtS b = n := by
      rw [← map_add, hab, hd]
    rw [Finset.sum_eq_single (Finsupp.weight wtS a, Finsupp.weight wtS b)]
    · simp
    · rintro ⟨i, j⟩ _ hne
      by_cases hi : Finsupp.weight wtS a = i
      · have hj : Finsupp.weight wtS b ≠ j := fun h => hne (Prod.ext hi.symm h.symm)
        simp [hj]
      · simp [hi]
    · intro hmem
      exact absurd (Finset.mem_antidiagonal.mpr hsum) hmem
  · symm
    apply Finset.sum_eq_zero
    rintro ⟨i, j⟩ hij
    rw [Finset.mem_antidiagonal] at hij
    apply Finset.sum_eq_zero
    rintro ⟨a, b⟩ hab
    rw [Finset.mem_antidiagonal] at hab
    by_cases ha : Finsupp.weight wtS a = i
    · by_cases hb : Finsupp.weight wtS b = j
      · exfalso; apply hd; rw [← hab, map_add, ha, hb, hij]
      · simp [hb]
    · simp [ha]

private lemma comp_mem_AS {p : P3C} (hp : p ∈ AS) (n : ℕ) :
    MvPolynomial.weightedHomogeneousComponent wtS n p ∈ AS := by
  induction hp using Algebra.adjoin_induction generalizing n with
  | mem x hx =>
    have hxw := gen_mem_wt hx
    by_cases hn : n = 1
    · subst hn
      rw [hxw.weightedHomogeneousComponent_same]
      exact Algebra.subset_adjoin hx
    · rw [hxw.weightedHomogeneousComponent_ne n hn]
      exact zero_mem AS
  | algebraMap c =>
    change MvPolynomial.weightedHomogeneousComponent wtS n (MvPolynomial.C c) ∈ AS
    have hcw : MvPolynomial.C c ∈ MvPolynomial.weightedHomogeneousSubmodule ℂ wtS 0 :=
      MvPolynomial.isWeightedHomogeneous_C wtS c
    by_cases hn : n = 0
    · subst hn
      rw [hcw.weightedHomogeneousComponent_same]
      exact algebraMap_mem AS c
    · rw [hcw.weightedHomogeneousComponent_ne n hn]
      exact zero_mem AS
  | add x y _ _ ihx ihy =>
    rw [map_add]
    exact add_mem (ihx n) (ihy n)
  | mul x y _ _ ihx ihy =>
    rw [weightedHomogeneousComponent_mul]
    exact sum_mem fun ij _ => mul_mem (ihx ij.1) (ihy ij.2)

private def gradingAS (n : ℕ) : Submodule ℂ AS :=
  (MvPolynomial.weightedHomogeneousSubmodule ℂ wtS n).comap AS.val.toLinearMap

private instance setLikeGradedMonoidAS : SetLike.GradedMonoid gradingAS where
  one_mem := MvPolynomial.isWeightedHomogeneous_one ℂ wtS
  mul_mem _ _ _ _ hp hq := hp.mul hq

private def decomposeAS (p : AS) : DirectSum ℕ (fun i => gradingAS i) :=
  ∑ i ∈ p.1.support.image (Finsupp.weight wtS),
    DirectSum.of (fun j => gradingAS j) i
      ⟨⟨MvPolynomial.weightedHomogeneousComponent wtS i p.1, comp_mem_AS p.2 i⟩,
        MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous i p.1⟩

private lemma decomposeAS_apply (p : AS) (n : ℕ) :
    ((decomposeAS p n : gradingAS n) : P3C) =
      MvPolynomial.weightedHomogeneousComponent wtS n p.1 := by
  have hcoe : ∀ (s : Finset ℕ) (f : ℕ → DirectSum ℕ (fun j => gradingAS j)),
      (((∑ i ∈ s, f i) n : gradingAS n) : P3C) = ∑ i ∈ s, ((f i n : gradingAS n) : P3C) := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons a s has ih =>
      rw [Finset.sum_cons, Finset.sum_cons, DirectSum.add_apply]
      exact congrArg (((f a n : gradingAS n) : P3C) + ·) ih
  change (((∑ i ∈ p.1.support.image (Finsupp.weight wtS),
    DirectSum.of (fun j => gradingAS j) i
      ⟨⟨MvPolynomial.weightedHomogeneousComponent wtS i p.1, comp_mem_AS p.2 i⟩,
        MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous i p.1⟩) n :
    gradingAS n) : P3C) = _
  rw [hcoe]
  by_cases hmem : n ∈ p.1.support.image (Finsupp.weight wtS)
  · rw [Finset.sum_eq_single n]
    · simp [DirectSum.of_eq_same]
    · intro i _ hni
      rw [DirectSum.of_eq_of_ne _ _ _ hni.symm]
      rfl
    · intro h; exact absurd hmem h
  · rw [Finset.sum_eq_zero]
    · symm
      ext d
      rw [MvPolynomial.coeff_weightedHomogeneousComponent, MvPolynomial.coeff_zero]
      split_ifs with hd
      · by_contra hne
        exact hmem (Finset.mem_image.mpr ⟨d, MvPolynomial.mem_support_iff.mpr hne, hd⟩)
      · rfl
    · intro i hi
      have hni : i ≠ n := fun h => hmem (h ▸ hi)
      rw [DirectSum.of_eq_of_ne _ _ _ hni.symm]
      rfl

private lemma decomposeAS_left_inv (p : AS) :
    DirectSum.coeAddMonoidHom gradingAS (decomposeAS p) = p := by
  apply Subtype.ext
  have h1 : (DirectSum.coeAddMonoidHom gradingAS (decomposeAS p) : P3C) =
      ∑ i ∈ p.1.support.image (Finsupp.weight wtS),
        MvPolynomial.weightedHomogeneousComponent wtS i p.1 := by
    rw [decomposeAS, map_sum, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [DirectSum.coeAddMonoidHom_of]
  rw [h1]
  ext d
  rw [MvPolynomial.coeff_sum]
  by_cases hd : MvPolynomial.coeff d p.1 = 0
  · rw [hd]
    apply Finset.sum_eq_zero
    intro i _
    rw [MvPolynomial.coeff_weightedHomogeneousComponent]
    split_ifs <;> simp [hd]
  · have hmem : Finsupp.weight wtS d ∈ p.1.support.image (Finsupp.weight wtS) :=
      Finset.mem_image.mpr ⟨d, MvPolynomial.mem_support_iff.mpr hd, rfl⟩
    rw [Finset.sum_eq_single (Finsupp.weight wtS d)]
    · simp [MvPolynomial.coeff_weightedHomogeneousComponent]
    · intro i _ hne
      simp [MvPolynomial.coeff_weightedHomogeneousComponent, Ne.symm hne]
    · intro h; exact absurd hmem h

private lemma decomposeAS_right_inv (x : DirectSum ℕ (fun i => gradingAS i)) :
    decomposeAS (DirectSum.coeAddMonoidHom gradingAS x) = x := by
  refine DirectSum.induction_on x ?_ ?_ ?_
  · apply DFinsupp.ext; intro n
    apply Subtype.ext; apply Subtype.ext
    rw [map_zero, decomposeAS_apply]
    simp
  · intro i ⟨⟨p, hpAS⟩, hp⟩
    apply DFinsupp.ext; intro n
    apply Subtype.ext; apply Subtype.ext
    rw [DirectSum.coeAddMonoidHom_of, decomposeAS_apply]
    by_cases hn : n = i
    · subst hn
      simpa [DirectSum.of_eq_same] using hp.weightedHomogeneousComponent_same
    · rw [DirectSum.of_eq_of_ne _ _ _ hn]
      exact hp.weightedHomogeneousComponent_ne n hn
  · intro a b iha ihb
    apply DFinsupp.ext; intro n
    apply Subtype.ext; apply Subtype.ext
    rw [map_add, decomposeAS_apply]
    change MvPolynomial.weightedHomogeneousComponent wtS n
      ((DirectSum.coeAddMonoidHom gradingAS a : P3C) +
        (DirectSum.coeAddMonoidHom gradingAS b : P3C)) = _
    rw [map_add, ← decomposeAS_apply, ← decomposeAS_apply, iha, ihb]
    rfl

private instance gradedRingAS : GradedRing gradingAS :=
  { setLikeGradedMonoidAS with
    decompose' := decomposeAS
    left_inv := decomposeAS_left_inv
    right_inv := decomposeAS_right_inv }

/-- Degree-0 part of `AS` is `ℂ` (every generator has positive weight). -/
private lemma comp_zero_mem_C {p : P3C} (hp : p ∈ AS) :
    ∃ c : ℂ, MvPolynomial.weightedHomogeneousComponent wtS 0 p = MvPolynomial.C c := by
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    exact ⟨0, by rw [(gen_mem_wt hx).weightedHomogeneousComponent_ne 0 (by omega), map_zero]⟩
  | algebraMap c =>
    change ∃ c' : ℂ,
      MvPolynomial.weightedHomogeneousComponent wtS 0 (MvPolynomial.C c) = MvPolynomial.C c'
    exact ⟨c, (MvPolynomial.isWeightedHomogeneous_C wtS c).weightedHomogeneousComponent_same⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨cx, hcx⟩ := ihx
    obtain ⟨cy, hcy⟩ := ihy
    exact ⟨cx + cy, by rw [map_add, hcx, hcy, map_add]⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨cx, hcx⟩ := ihx
    obtain ⟨cy, hcy⟩ := ihy
    rw [weightedHomogeneousComponent_mul]
    have h0 : Finset.antidiagonal (0 : ℕ) = {(0, 0)} := rfl
    rw [h0, Finset.sum_singleton, hcx, hcy, ← map_mul]
    exact ⟨cx * cy, rfl⟩

private lemma mem_AS_zero_iff {p : P3C} (hp : p ∈ AS)
    (hw : p ∈ MvPolynomial.weightedHomogeneousSubmodule ℂ wtS 0) :
    ∃ c : ℂ, p = MvPolynomial.C c := by
  rw [← hw.weightedHomogeneousComponent_same]
  exact comp_zero_mem_C hp

private def zeroEquivAS : gradingAS 0 ≃+* ℂ where
  toFun x := MvPolynomial.constantCoeff x.1.1
  invFun c := ⟨⟨MvPolynomial.C c, algebraMap_mem AS c⟩, MvPolynomial.isWeightedHomogeneous_C wtS c⟩
  left_inv x := by
    obtain ⟨c, hc⟩ := mem_AS_zero_iff x.1.2 x.2
    exact Subtype.ext (Subtype.ext (by simp [hc]))
  right_inv c := by simp
  map_mul' x y := by simp
  map_add' x y := by simp

private def aS : AS := ⟨gA, Algebra.subset_adjoin (by simp [genSetS])⟩
private def bS : AS := ⟨gB, Algebra.subset_adjoin (by simp [genSetS])⟩
private def cS : AS := ⟨gC, Algebra.subset_adjoin (by simp [genSetS])⟩
private def dS : AS := ⟨gD, Algebra.subset_adjoin (by simp [genSetS])⟩
private def eS : AS := ⟨gE, Algebra.subset_adjoin (by simp [genSetS])⟩

private def evalFiveAS : MvPolynomial (Fin 5) (gradingAS 0) →ₐ[gradingAS 0] AS :=
  MvPolynomial.aeval ![aS, bS, cS, dS, eS]

private lemma evalFiveAS_surjective : Function.Surjective evalFiveAS := by
  rintro ⟨p, hp⟩
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    simp only [genSetS, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact ⟨MvPolynomial.X 0, by simp [evalFiveAS, aS]⟩
    · exact ⟨MvPolynomial.X 1, by simp [evalFiveAS, bS]⟩
    · exact ⟨MvPolynomial.X 2, by simp [evalFiveAS, cS]⟩
    · exact ⟨MvPolynomial.X 3, by simp [evalFiveAS, dS]⟩
    · exact ⟨MvPolynomial.X 4, by simp [evalFiveAS, eS]⟩
  | algebraMap c =>
    refine ⟨MvPolynomial.C ⟨⟨MvPolynomial.C c, algebraMap_mem AS c⟩,
      MvPolynomial.isWeightedHomogeneous_C wtS c⟩, ?_⟩
    apply Subtype.ext
    simp [evalFiveAS]
  | add x y hx hy ihx ihy =>
    obtain ⟨px, hpx⟩ := ihx
    obtain ⟨py, hpy⟩ := ihy
    exact ⟨px + py, by rw [map_add, hpx, hpy]; rfl⟩
  | mul x y hx hy ihx ihy =>
    obtain ⟨px, hpx⟩ := ihx
    obtain ⟨py, hpy⟩ := ihy
    exact ⟨px * py, by rw [map_mul, hpx, hpy]; rfl⟩

private instance algebraFiniteTypeAS : Algebra.FiniteType (gradingAS 0) AS :=
  Algebra.FiniteType.of_surjective evalFiveAS evalFiveAS_surjective

/-! ### Part 3: Degree-1 generators, `S = Proj gradingAS`, `P1`, `P2`, and affine charts -/

private lemma aS_deg : aS ∈ gradingAS 1 := gen_mem_wt (by simp [aS, genSetS])
private lemma bS_deg : bS ∈ gradingAS 1 := gen_mem_wt (by simp [bS, genSetS])
private lemma cS_deg : cS ∈ gradingAS 1 := gen_mem_wt (by simp [cS, genSetS])
private lemma dS_deg : dS ∈ gradingAS 1 := gen_mem_wt (by simp [dS, genSetS])
private lemma eS_deg : eS ∈ gradingAS 1 := gen_mem_wt (by simp [eS, genSetS])

private lemma rel_ad : aS * dS = bS ^ 2 := Subtype.ext (by simp [aS, bS, dS, gA, gB, gD]; ring)
private lemma rel_ae : aS * eS = bS * cS := Subtype.ext (by
  simp [aS, bS, cS, eS, gA, gB, gC, gE]; ring)
private lemma rel_be : bS * eS = cS * dS := Subtype.ext (by
  simp [bS, cS, dS, eS, gB, gC, gD, gE]; ring)

/-- `ℂ[Fin k]` with standard homogeneous grading as a `GradedRing`. -/
private abbrev homGr (k : ℕ) : ℕ →
    Submodule ℂ (Poly k) := MvPolynomial.homogeneousSubmodule (Fin k) ℂ

private instance gradedRingPoly (k : ℕ) : GradedRing (homGr k) :=
  MvPolynomial.gradedAlgebra

private def zeroHomPoly (k : ℕ) : homGr k 0 →+* ℂ where
  toFun x := MvPolynomial.constantCoeff x.1
  map_one' := by simp
  map_mul' x y := by simp
  map_zero' := by simp
  map_add' x y := by simp

private lemma eq_C_constantCoeff_of_hom_zero {k : ℕ} {p : Poly k} (hp : p ∈ homGr k 0) :
    p = MvPolynomial.C (MvPolynomial.constantCoeff p) := by
  ext d
  by_cases hd : d = 0
  · subst hd; simp [MvPolynomial.coeff_C, MvPolynomial.constantCoeff_eq]
  · rw [MvPolynomial.coeff_C, if_neg (Ne.symm hd)]
    by_contra hne
    have hdeg : Finsupp.weight (1 : Fin k → ℕ) d = 0 := hp hne
    rw [Finsupp.weight_apply] at hdeg
    exact hd (Finsupp.ext fun i => by
      by_cases hi : d i = 0
      · exact hi
      · have hmem : i ∈ d.support := Finsupp.mem_support_iff.mpr hi
        have hle : d i ≤ ∑ j ∈ d.support, d j * 1 := by
          simpa using Finset.single_le_sum (f := fun j => d j * 1)
            (fun _ _ => Nat.zero_le _) hmem
        change ∑ j ∈ d.support, d j • (1 : ℕ) = 0 at hdeg
        simp only [smul_eq_mul, mul_one] at hdeg hle
        omega)

private def zeroEquivPoly (k : ℕ) : homGr k 0 ≃+* ℂ where
  toFun x := MvPolynomial.constantCoeff x.1
  invFun c := ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C (Fin k) c⟩
  left_inv x := Subtype.ext (eq_C_constantCoeff_of_hom_zero x.2).symm
  right_inv c := by simp
  map_mul' x y := by simp
  map_add' x y := by simp

private def evalPolyZero (k : ℕ) : MvPolynomial (Fin k) (homGr k 0) →ₐ[homGr k 0] Poly k :=
  MvPolynomial.aeval MvPolynomial.X

private lemma evalPolyZero_surjective (k : ℕ) : Function.Surjective (evalPolyZero k) := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C c =>
    exact ⟨MvPolynomial.C ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C (Fin k) c⟩,
      by simp [evalPolyZero]⟩
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp; obtain ⟨b, hb⟩ := hq
    exact ⟨a + b, by rw [map_add, ha, hb]⟩
  | mul_X p i hp =>
    obtain ⟨a, ha⟩ := hp
    exact ⟨a * MvPolynomial.X i, by rw [map_mul, ha]; simp [evalPolyZero]⟩

private instance algebraFiniteTypePoly (k : ℕ) : Algebra.FiniteType (homGr k 0) (Poly k) :=
  Algebra.FiniteType.of_surjective (evalPolyZero k) (evalPolyZero_surjective k)

private abbrev P1 : Scheme.{0} := Proj (homGr 2)
private abbrev P2 : Scheme.{0} := Proj (homGr 3)
private abbrev S : Scheme.{0} := Proj gradingAS

private def zeroIsoPoly (k : ℕ) : CommRingCat.of ℂ ≅ CommRingCat.of (homGr k 0) :=
  { hom := CommRingCat.ofHom
      { toFun := (zeroEquivPoly k).symm
        map_one' := map_one _
        map_mul' := map_mul _
        map_zero' := map_zero _
        map_add' := map_add _ }
    inv := CommRingCat.ofHom
      { toFun := zeroEquivPoly k
        map_one' := map_one _
        map_mul' := map_mul _
        map_zero' := map_zero _
        map_add' := map_add _ }
    hom_inv_id := CommRingCat.hom_ext (RingHom.ext fun c => (zeroEquivPoly k).apply_symm_apply c)
    inv_hom_id := CommRingCat.hom_ext (RingHom.ext fun x => (zeroEquivPoly k).symm_apply_apply x) }

private def zeroIsoAS : CommRingCat.of ℂ ≅ CommRingCat.of (gradingAS 0) :=
  { hom := CommRingCat.ofHom
      { toFun := zeroEquivAS.symm
        map_one' := map_one _
        map_mul' := map_mul _
        map_zero' := map_zero _
        map_add' := map_add _ }
    inv := CommRingCat.ofHom
      { toFun := zeroEquivAS
        map_one' := map_one _
        map_mul' := map_mul _
        map_zero' := map_zero _
        map_add' := map_add _ }
    hom_inv_id := CommRingCat.hom_ext (RingHom.ext fun c => zeroEquivAS.apply_symm_apply c)
    inv_hom_id := CommRingCat.hom_ext (RingHom.ext fun x => zeroEquivAS.symm_apply_apply x) }

private def sP1 : P1 ⟶ specC := Proj.toSpecZero (homGr 2) ≫ Spec.map (zeroIsoPoly 2).hom
private def sP2 : P2 ⟶ specC := Proj.toSpecZero (homGr 3) ≫ Spec.map (zeroIsoPoly 3).hom
private def sS : S ⟶ specC := Proj.toSpecZero gradingAS ≫ Spec.map zeroIsoAS.hom

private instance isIso_spec_zeroIsoPoly (k : ℕ) : IsIso (Spec.map (zeroIsoPoly k).hom) :=
  (Scheme.Spec.mapIso (zeroIsoPoly k).op).isIso_hom

private instance isIso_spec_zeroIsoAS : IsIso (Spec.map zeroIsoAS.hom) :=
  (Scheme.Spec.mapIso zeroIsoAS.op).isIso_hom

private lemma isProper_comp_of_isIso {A B C : Scheme.{0}} (f : A ⟶ B) (g : B ⟶ C)
    [IsProper f] [IsIso g] : IsProper (f ≫ g) :=
  (MorphismProperty.cancel_right_of_respectsIso @IsProper f g).mpr ‹IsProper f›

private instance isProper_proj_poly (k : ℕ) : IsProper (Proj.toSpecZero (homGr k)) := by
  have : Algebra.FiniteType (homGr k 0) (Poly k) := algebraFiniteTypePoly k
  constructor

private instance isProper_proj_AS : IsProper (Proj.toSpecZero gradingAS) := by
  have : Algebra.FiniteType (gradingAS 0) AS := algebraFiniteTypeAS
  constructor

private instance isProper_sP1 : IsProper sP1 :=
  @isProper_comp_of_isIso _ _ _ (Proj.toSpecZero (homGr 2)) _ (isProper_proj_poly 2) _
private instance isProper_sP2 : IsProper sP2 :=
  @isProper_comp_of_isIso _ _ _ (Proj.toSpecZero (homGr 3)) _ (isProper_proj_poly 3) _
private instance isProper_sS : IsProper sS :=
  @isProper_comp_of_isIso _ _ _ (Proj.toSpecZero gradingAS) _ isProper_proj_AS _

private instance instAlgebraAwayAS (f : AS) :
    Algebra ℂ (HomogeneousLocalization.Away gradingAS f) :=
  ((HomogeneousLocalization.fromZeroRingHom gradingAS (.powers f)).comp
    zeroIsoAS.hom.hom).toAlgebra

private def mkAS {f : AS} (hf : f ∈ gradingAS 1) (n : ℕ) (x : AS) (hx : x ∈ gradingAS n) :
    HomogeneousLocalization.Away gradingAS f :=
  HomogeneousLocalization.Away.mk gradingAS hf n x (by simpa only [smul_eq_mul, mul_one] using hx)

private def compAS (p : AS) (n : ℕ) : AS :=
  ⟨MvPolynomial.weightedHomogeneousComponent wtS n p.1, comp_mem_AS p.2 n⟩

private lemma compAS_deg (p : AS) (n : ℕ) : compAS p n ∈ gradingAS n :=
  MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous n p.1

private def mkCompAS {f : AS} (hf : f ∈ gradingAS 1) (n : ℕ) (p : AS) :
    HomogeneousLocalization.Away gradingAS f :=
  mkAS hf n (compAS p n) (compAS_deg p n)

private lemma mkCompAS_eq_zero {f : AS} (hf : f ∈ gradingAS 1) {n : ℕ} {p : AS}
    (h : MvPolynomial.weightedHomogeneousComponent wtS n p.1 = 0) :
    mkCompAS hf n p = 0 := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_zero]
  have hc : compAS p n = 0 := Subtype.ext h
  change Localization.mk (compAS p n) (⟨f ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers f) = 0
  rw [hc, Localization.mk_zero]

/-- Every element of `Away gradingAS f` lies in the `ℂ`-subalgebra generated by the 5 ratios
`g / f` (`g ∈ {aS, bS, cS, dS, eS}`). -/
private lemma mem_adjoin_awayAS {f : AS} (hf : f ∈ gradingAS 1)
    (z : HomogeneousLocalization.Away gradingAS f) :
    z ∈ Algebra.adjoin ℂ
      ({mkAS hf 1 aS aS_deg, mkAS hf 1 bS bS_deg, mkAS hf 1 cS cS_deg,
        mkAS hf 1 dS dS_deg, mkAS hf 1 eS eS_deg} :
        Set (HomogeneousLocalization.Away gradingAS f)) := by
  let T : Subalgebra ℂ (HomogeneousLocalization.Away gradingAS f) := Algebra.adjoin ℂ
    {mkAS hf 1 aS aS_deg, mkAS hf 1 bS bS_deg, mkAS hf 1 cS cS_deg,
     mkAS hf 1 dS dS_deg, mkAS hf 1 eS eS_deg}
  obtain ⟨m, x, hxm, rfl⟩ := HomogeneousLocalization.Away.mk_surjective gradingAS hf z
  have hx : x ∈ gradingAS m := by simpa only [smul_eq_mul, mul_one] using hxm
  have hgen : ∀ (q : MvPolynomial (Fin 5) (gradingAS 0)) (n : ℕ),
      mkCompAS hf n (evalFiveAS q) ∈ T := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c0 =>
      intro n
      obtain ⟨c, hc⟩ := mem_AS_zero_iff c0.1.2 c0.2
      by_cases hn : n = 0
      · subst hn
        have heq : mkCompAS hf 0 (evalFiveAS (MvPolynomial.C c0)) =
            @algebraMap ℂ (HomogeneousLocalization.Away gradingAS f) _ _
              (instAlgebraAwayAS f) c := by
          apply HomogeneousLocalization.val_injective
          change Localization.mk (compAS (evalFiveAS (MvPolynomial.C c0)) 0)
              (⟨f ^ 0, ⟨0, rfl⟩⟩ : Submonoid.powers f) =
            Localization.mk (⟨MvPolynomial.C c, algebraMap_mem AS c⟩ : AS) 1
          have h1 : compAS (evalFiveAS (MvPolynomial.C c0)) 0 =
              ⟨MvPolynomial.C c, algebraMap_mem AS c⟩ := by
            apply Subtype.ext
            simp only [compAS, evalFiveAS, MvPolynomial.aeval_C]
            change MvPolynomial.weightedHomogeneousComponent wtS 0 c0.1.1 = MvPolynomial.C c
            rw [hc]
            exact (MvPolynomial.isWeightedHomogeneous_C wtS c).weightedHomogeneousComponent_same
          rw [h1]
          congr 1
        rw [heq]; exact T.algebraMap_mem c
      · rw [mkCompAS_eq_zero hf]
        · exact T.zero_mem
        · simp only [evalFiveAS, MvPolynomial.aeval_C]
          change MvPolynomial.weightedHomogeneousComponent wtS n c0.1.1 = 0
          rw [hc]
          exact (MvPolynomial.isWeightedHomogeneous_C wtS c).weightedHomogeneousComponent_ne n hn
    | add p q ihp ihq =>
      intro n
      have hadd : mkCompAS hf n (evalFiveAS (p + q)) =
          mkCompAS hf n (evalFiveAS p) + mkCompAS hf n (evalFiveAS q) := by
        apply HomogeneousLocalization.val_injective
        rw [map_add, HomogeneousLocalization.val_add]
        change Localization.mk (compAS (evalFiveAS p + evalFiveAS q) n)
            (⟨f ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers f) =
          Localization.mk (compAS (evalFiveAS p) n) (⟨f ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers f) +
          Localization.mk (compAS (evalFiveAS q) n) (⟨f ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers f)
        rw [Localization.add_mk_self]
        congr 1
        exact Subtype.ext (map_add _ (evalFiveAS p).1 (evalFiveAS q).1)
      rw [hadd]; exact T.add_mem (ihp n) (ihq n)
    | mul_X p i ihp =>
      intro n
      let gi : AS := ![aS, bS, cS, dS, eS] i
      have hgi_deg : gi ∈ gradingAS 1 := by
        fin_cases i
        · exact aS_deg
        · exact bS_deg
        · exact cS_deg
        · exact dS_deg
        · exact eS_deg
      have hgi_mem : mkAS hf 1 gi hgi_deg ∈ T := by
        refine Algebra.subset_adjoin ?_
        fin_cases i <;> simp [gi]
      have hmul_eq : evalFiveAS (p * MvPolynomial.X i) = evalFiveAS p * gi := by
        rw [map_mul]; simp [evalFiveAS, gi]
      rw [hmul_eq]
      have hgi_w : MvPolynomial.IsWeightedHomogeneous wtS gi.1 1 := hgi_deg
      by_cases hn : n = 0
      · subst hn
        rw [mkCompAS_eq_zero hf]
        · exact T.zero_mem
        · change MvPolynomial.weightedHomogeneousComponent wtS 0 ((evalFiveAS p).1 * gi.1) = 0
          rw [weightedHomogeneousComponent_mul]
          have h0 : Finset.antidiagonal (0 : ℕ) = {(0, 0)} := rfl
          rw [h0, Finset.sum_singleton]
          dsimp only
          rw [hgi_w.weightedHomogeneousComponent_ne 0 (by omega), mul_zero]
      · have hstep : mkCompAS hf n (evalFiveAS p * gi) =
            mkCompAS hf (n - 1) (evalFiveAS p) * mkAS hf 1 gi hgi_deg := by
          apply HomogeneousLocalization.val_injective
          rw [HomogeneousLocalization.val_mul]
          change Localization.mk (compAS (evalFiveAS p * gi) n)
              (⟨f ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers f) =
            Localization.mk (compAS (evalFiveAS p) (n - 1))
              (⟨f ^ (n - 1), ⟨n - 1, rfl⟩⟩ : Submonoid.powers f) *
            Localization.mk gi (⟨f ^ 1, ⟨1, rfl⟩⟩ : Submonoid.powers f)
          rw [Localization.mk_mul]
          have hpow : (⟨f ^ (n - 1), ⟨n - 1, rfl⟩⟩ : Submonoid.powers f) *
              ⟨f ^ 1, ⟨1, rfl⟩⟩ = ⟨f ^ n, ⟨n, rfl⟩⟩ :=
            Subtype.ext (by
              change f ^ (n - 1) * f ^ 1 = f ^ n
              rw [← pow_add, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)])
          rw [hpow]
          congr 1
          apply Subtype.ext
          change MvPolynomial.weightedHomogeneousComponent wtS n ((evalFiveAS p).1 * gi.1) =
            MvPolynomial.weightedHomogeneousComponent wtS (n - 1) (evalFiveAS p).1 * gi.1
          rw [weightedHomogeneousComponent_mul, Finset.sum_eq_single (n - 1, 1)]
          · dsimp only; rw [hgi_w.weightedHomogeneousComponent_same]
          · rintro ⟨a, b⟩ hab hne
            have hb : b ≠ 1 := fun hb1 => by
              apply hne; rw [Finset.mem_antidiagonal] at hab; ext <;> omega
            dsimp only; rw [hgi_w.weightedHomogeneousComponent_ne b hb, mul_zero]
          · intro hmem
            exact absurd (Finset.mem_antidiagonal.mpr (Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)))
              hmem
        rw [hstep]; exact T.mul_mem (ihp (n - 1)) hgi_mem
  obtain ⟨q, hq⟩ := evalFiveAS_surjective x
  have hfin : HomogeneousLocalization.Away.mk gradingAS hf m x hxm = mkCompAS hf m x := by
    apply HomogeneousLocalization.val_injective
    change Localization.mk x (⟨f ^ m, ⟨m, rfl⟩⟩ : Submonoid.powers f) =
      Localization.mk (compAS x m) (⟨f ^ m, ⟨m, rfl⟩⟩ : Submonoid.powers f)
    congr 1
    exact Subtype.ext hx.weightedHomogeneousComponent_same.symm
  rw [hfin, ← hq]
  exact hgen q m

  /-! #### The 4 affine chart `AlgEquiv`s for `S = Proj gradingAS` -/

private lemma awayAS_val_algebraMap (f : AS) (c : ℂ) :
    (@algebraMap ℂ (HomogeneousLocalization.Away gradingAS f) _ _
      (instAlgebraAwayAS f) c).val =
      Localization.mk (⟨MvPolynomial.C c, algebraMap_mem AS c⟩ : AS) 1 := rfl

private lemma mkAS_div_self {f : AS} (hf : f ∈ gradingAS 1) : mkAS hf 1 f hf = 1 := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_one]
  change Localization.mk f (⟨f ^ 1, ⟨1, rfl⟩⟩ : Submonoid.powers f) = 1
  simp

private lemma mkAS_mul_eq {f g1 g2 h1 h2 : AS} (hf : f ∈ gradingAS 1)
    (hg1 : g1 ∈ gradingAS 1) (hg2 : g2 ∈ gradingAS 1)
    (hh1 : h1 ∈ gradingAS 1) (hh2 : h2 ∈ gradingAS 1)
    (heq : g1 * g2 = h1 * h2) :
    mkAS hf 1 g1 hg1 * mkAS hf 1 g2 hg2 = mkAS hf 1 h1 hh1 * mkAS hf 1 h2 hh2 := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_mul]
  change Localization.mk g1 (⟨f ^ 1, ⟨1, rfl⟩⟩ : Submonoid.powers f) *
      Localization.mk g2 (⟨f ^ 1, ⟨1, rfl⟩⟩ : Submonoid.powers f) =
    Localization.mk h1 (⟨f ^ 1, ⟨1, rfl⟩⟩ : Submonoid.powers f) *
      Localization.mk h2 (⟨f ^ 1, ⟨1, rfl⟩⟩ : Submonoid.powers f)
  rw [Localization.mk_mul, Localization.mk_mul, heq]

/-- Helper to build `Poly 2 ≃ₐ[ℂ] Away gradingAS f` from two degree-1 generators and an
injective test map `ev : P3C →ₐ[ℂ] K` mapping `f` to a unit and sending the two ratios to `u, v`. -/
private def awayASEquivOfTest {f x y : AS} (hf : f ∈ gradingAS 1)
    (hx : x ∈ gradingAS 1) (hy : y ∈ gradingAS 1)
    (hsurj_gens : ∀ g ∈ ({mkAS hf 1 aS aS_deg, mkAS hf 1 bS bS_deg, mkAS hf 1 cS cS_deg,
      mkAS hf 1 dS dS_deg, mkAS hf 1 eS eS_deg} :
      Set (HomogeneousLocalization.Away gradingAS f)),
      g ∈ Algebra.adjoin ℂ ({mkAS hf 1 x hx, mkAS hf 1 y hy} :
        Set (HomogeneousLocalization.Away gradingAS f)))
    {K : Type} [CommRing K] [Algebra ℂ K] (ev : P3C →ₐ[ℂ] K)
    (hf_unit : IsUnit (ev f.1))
    (jK : Poly 2 →ₐ[ℂ] K) (hjK : Function.Injective jK)
    (hux : ev x.1 = jK (MvPolynomial.X 0) * ev f.1)
    (huy : ev y.1 = jK (MvPolynomial.X 1) * ev f.1) :
    Poly 2 ≃ₐ[ℂ] HomogeneousLocalization.Away gradingAS f :=
  let φ : Poly 2 →ₐ[ℂ] HomogeneousLocalization.Away gradingAS f :=
    MvPolynomial.aeval ![mkAS hf 1 x hx, mkAS hf 1 y hy]
  AlgEquiv.ofBijective φ
    ⟨by
      -- Lift `ev ∘ AS.val` to `Localization.Away f` and compose with `val`
      let evAS : AS →+* K := ev.toRingHom.comp AS.val.toRingHom
      have hunit : ∀ s : Submonoid.powers f, IsUnit (evAS s.1) := by
        rintro ⟨_, n, rfl⟩
        change IsUnit (ev (f.1 ^ n))
        rw [map_pow]
        exact hf_unit.pow n
      let liftEv : Localization (Submonoid.powers f) →+* K := IsLocalization.lift hunit
      have hcomp : ∀ p : Poly 2, liftEv (φ p).val = jK p := by
        intro p
        induction p using MvPolynomial.induction_on with
        | C c =>
          have h1 : φ (MvPolynomial.C c) = algebraMap ℂ _ c := MvPolynomial.aeval_C _ c
          rw [h1, awayAS_val_algebraMap]
          change liftEv (Localization.mk ⟨MvPolynomial.C c, algebraMap_mem AS c⟩ 1) = jK _
          rw [Localization.mk_one_eq_algebraMap, IsLocalization.lift_eq]
          change ev (algebraMap ℂ P3C c) = jK (algebraMap ℂ (Poly 2) c)
          rw [ev.commutes, jK.commutes]
        | add p q hp hq =>
          rw [map_add, HomogeneousLocalization.val_add, map_add, map_add, hp, hq]
        | mul_X p i hp =>
          rw [map_mul, HomogeneousLocalization.val_mul, map_mul, map_mul, hp]
          congr 1
          have hxi : ∀ (z : AS) (hz : z ∈ gradingAS 1) (t : Poly 2),
              ev z.1 = jK t * ev f.1 →
              liftEv (mkAS hf 1 z hz).val = jK t := fun z hz t ht => by
            apply hf_unit.mul_right_cancel
            let sf : Submonoid.powers f := ⟨f ^ 1, ⟨1, rfl⟩⟩
            have hfm : liftEv (Localization.mk z sf) * evAS sf.1 = evAS z := by
              have hlift := @IsLocalization.lift_eq _ _ (Submonoid.powers f)
                (Localization (Submonoid.powers f)) _ _ _ _ _ evAS hunit
              rw [← hlift sf.1, ← map_mul, ← Localization.mk_one_eq_algebraMap,
                Localization.mk_mul, mul_one]
              have hcancel : Localization.mk (z * sf.1) sf = Localization.mk z 1 := by
                rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
                exact ⟨1, by simp; ring⟩
              rw [hcancel, Localization.mk_one_eq_algebraMap, hlift z]
            have hf1 : evAS sf.1 = ev f.1 := by
              change ev (f.1 ^ 1) = ev f.1; rw [pow_one]
            change liftEv (Localization.mk z sf) * ev f.1 = jK t * ev f.1
            rw [← hf1, hfm]
            exact ht.trans (congrArg (jK t * ·) hf1.symm)
          fin_cases i
          · simpa [φ] using hxi x hx (MvPolynomial.X 0) hux
          · simpa [φ] using hxi y hy (MvPolynomial.X 1) huy
      intro p q hpq
      apply hjK
      rw [← hcomp p, ← hcomp q, hpq],
     by
      intro z
      have hz := mem_adjoin_awayAS hf z
      have hsub : Algebra.adjoin ℂ
          ({mkAS hf 1 aS aS_deg, mkAS hf 1 bS bS_deg, mkAS hf 1 cS cS_deg,
            mkAS hf 1 dS dS_deg, mkAS hf 1 eS eS_deg} :
            Set (HomogeneousLocalization.Away gradingAS f)) ≤ φ.range := by
        rw [Algebra.adjoin_le_iff]
        intro g hg
        have hg2 := hsurj_gens g hg
        have hle : Algebra.adjoin ℂ ({mkAS hf 1 x hx, mkAS hf 1 y hy} :
            Set (HomogeneousLocalization.Away gradingAS f)) ≤ φ.range := by
          rw [Algebra.adjoin_le_iff]
          rintro w (rfl | rfl)
          · exact ⟨MvPolynomial.X 0, by simp [φ]⟩
          · exact ⟨MvPolynomial.X 1, by simp [φ]⟩
        exact hle hg2
      exact hsub hz⟩

/-- Chart 0: `D_+(aS) ≅ Spec ℂ[u, v]` via `u = b/a, v = c/a`. -/
private def chartA : Poly 2 ≃ₐ[ℂ] HomogeneousLocalization.Away gradingAS aS :=
  awayASEquivOfTest aS_deg bS_deg cS_deg
    (by
      intro g hg
      let T := Algebra.adjoin ℂ ({mkAS aS_deg 1 bS bS_deg, mkAS aS_deg 1 cS cS_deg} :
        Set (HomogeneousLocalization.Away gradingAS aS))
      have hb : mkAS aS_deg 1 bS bS_deg ∈ T := Algebra.subset_adjoin (by simp)
      have hc : mkAS aS_deg 1 cS cS_deg ∈ T := Algebra.subset_adjoin (by simp)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl
      · rw [mkAS_div_self]; exact T.one_mem
      · exact hb
      · exact hc
      · have hd : mkAS aS_deg 1 dS dS_deg =
            mkAS aS_deg 1 bS bS_deg * mkAS aS_deg 1 bS bS_deg := by
          rw [← one_mul (mkAS aS_deg 1 dS dS_deg), ← mkAS_div_self aS_deg]
          exact mkAS_mul_eq aS_deg aS_deg dS_deg bS_deg bS_deg (by rw [rel_ad, sq])
        rw [hd]; exact T.mul_mem hb hb
      · have he : mkAS aS_deg 1 eS eS_deg =
            mkAS aS_deg 1 bS bS_deg * mkAS aS_deg 1 cS cS_deg := by
          rw [← one_mul (mkAS aS_deg 1 eS eS_deg), ← mkAS_div_self aS_deg]
          exact mkAS_mul_eq aS_deg aS_deg eS_deg bS_deg cS_deg rel_ae
        rw [he]; exact T.mul_mem hb hc)
    (MvPolynomial.aeval ![1, MvPolynomial.X 0, MvPolynomial.X 1])
    (by simp [aS, gA, sVar])
    (AlgHom.id ℂ (Poly 2))
    Function.injective_id
    (by simp [aS, bS, gA, gB, sVar, tVar])
    (by simp [aS, cS, gA, gC, sVar, wVar])

/-- Chart 2: `D_+(cS) ≅ Spec ℂ[u, v]` via `u = a/c, v = e/c`. -/
private def chartC : Poly 2 ≃ₐ[ℂ] HomogeneousLocalization.Away gradingAS cS :=
  awayASEquivOfTest cS_deg aS_deg eS_deg
    (by
      intro g hg
      let T := Algebra.adjoin ℂ ({mkAS cS_deg 1 aS aS_deg, mkAS cS_deg 1 eS eS_deg} :
        Set (HomogeneousLocalization.Away gradingAS cS))
      have ha : mkAS cS_deg 1 aS aS_deg ∈ T := Algebra.subset_adjoin (by simp)
      have he : mkAS cS_deg 1 eS eS_deg ∈ T := Algebra.subset_adjoin (by simp)
      have hb_eq : mkAS cS_deg 1 bS bS_deg =
          mkAS cS_deg 1 aS aS_deg * mkAS cS_deg 1 eS eS_deg := by
        rw [← mul_one (mkAS cS_deg 1 bS bS_deg), ← mkAS_div_self cS_deg]
        exact mkAS_mul_eq cS_deg bS_deg cS_deg aS_deg eS_deg rel_ae.symm
      have hb : mkAS cS_deg 1 bS bS_deg ∈ T := hb_eq ▸ T.mul_mem ha he
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl
      · exact ha
      · exact hb
      · rw [mkAS_div_self]; exact T.one_mem
      · have hd : mkAS cS_deg 1 dS dS_deg =
            mkAS cS_deg 1 bS bS_deg * mkAS cS_deg 1 eS eS_deg := by
          rw [← one_mul (mkAS cS_deg 1 dS dS_deg), ← mkAS_div_self cS_deg]
          exact mkAS_mul_eq cS_deg cS_deg dS_deg bS_deg eS_deg rel_be.symm
        rw [hd]; exact T.mul_mem hb he
      · exact he)
    (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, 1])
    (by simp [cS, gC, wVar])
    (AlgHom.id ℂ (Poly 2))
    Function.injective_id
    (by simp [cS, aS, gC, gA, sVar, wVar])
    (by simp [cS, eS, gC, gE, tVar, wVar])

/-- Chart 1: `D_+(dS) ≅ Spec ℂ[u, v]` via `u = b/d, v = e/d`. -/
private def chartD : Poly 2 ≃ₐ[ℂ] HomogeneousLocalization.Away gradingAS dS :=
  let u : Poly 2 := MvPolynomial.X 0
  let v : Poly 2 := MvPolynomial.X 1
  let K := FractionRing (Poly 2)
  let jK : Poly 2 →ₐ[ℂ] K := IsScalarTower.toAlgHom ℂ (Poly 2) K
  let uK : K := jK u
  let vK : K := jK v
  have hu_ne : uK ≠ 0 := by
    intro h
    exact MvPolynomial.X_ne_zero 0 (IsFractionRing.injective (Poly 2) K (h.trans (map_zero _).symm))
  awayASEquivOfTest dS_deg bS_deg eS_deg
    (by
      intro g hg
      let T := Algebra.adjoin ℂ ({mkAS dS_deg 1 bS bS_deg, mkAS dS_deg 1 eS eS_deg} :
        Set (HomogeneousLocalization.Away gradingAS dS))
      have hb : mkAS dS_deg 1 bS bS_deg ∈ T := Algebra.subset_adjoin (by simp)
      have he : mkAS dS_deg 1 eS eS_deg ∈ T := Algebra.subset_adjoin (by simp)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl
      · have ha : mkAS dS_deg 1 aS aS_deg =
            mkAS dS_deg 1 bS bS_deg * mkAS dS_deg 1 bS bS_deg := by
          rw [← mul_one (mkAS dS_deg 1 aS aS_deg), ← mkAS_div_self dS_deg]
          exact mkAS_mul_eq dS_deg aS_deg dS_deg bS_deg bS_deg (by rw [rel_ad, sq])
        rw [ha]; exact T.mul_mem hb hb
      · exact hb
      · have hc : mkAS dS_deg 1 cS cS_deg =
            mkAS dS_deg 1 bS bS_deg * mkAS dS_deg 1 eS eS_deg := by
          rw [← mul_one (mkAS dS_deg 1 cS cS_deg), ← mkAS_div_self dS_deg]
          exact mkAS_mul_eq dS_deg cS_deg dS_deg bS_deg eS_deg rel_be.symm
        rw [hc]; exact T.mul_mem hb he
      · rw [mkAS_div_self]; exact T.one_mem
      · exact he)
    (MvPolynomial.aeval ![uK ^ 2, uK⁻¹, uK * vK])
    (by
      have h1 : (MvPolynomial.aeval ![uK ^ 2, uK⁻¹, uK * vK] : P3C →ₐ[ℂ] K) dS.1 = 1 := by
        simp only [dS, gD, sVar, tVar, map_mul, map_pow, MvPolynomial.aeval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [← mul_pow, mul_inv_cancel₀ hu_ne, one_pow]
      rw [h1]; exact isUnit_one)
    jK
    (IsFractionRing.injective (Poly 2) K)
    (by
      simp only [bS, dS, gB, gD, sVar, tVar, map_mul, map_pow, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      change uK ^ 2 * uK⁻¹ = uK * (uK ^ 2 * uK⁻¹ ^ 2)
      rw [← mul_pow, mul_inv_cancel₀ hu_ne, one_pow, mul_one, sq, mul_assoc,
        mul_inv_cancel₀ hu_ne, mul_one])
    (by
      simp only [eS, dS, gE, gD, sVar, tVar, wVar, map_mul, map_pow, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      change uK * vK * uK⁻¹ = vK * (uK ^ 2 * uK⁻¹ ^ 2)
      rw [← mul_pow, mul_inv_cancel₀ hu_ne, one_pow, mul_one, mul_right_comm,
        mul_inv_cancel₀ hu_ne, one_mul])

/-- Chart 3: `D_+(eS) ≅ Spec ℂ[u, v]` via `u = c/e, v = d/e`. -/
private def chartE : Poly 2 ≃ₐ[ℂ] HomogeneousLocalization.Away gradingAS eS :=
  let u : Poly 2 := MvPolynomial.X 0
  let v : Poly 2 := MvPolynomial.X 1
  let K := FractionRing (Poly 2)
  let jK : Poly 2 →ₐ[ℂ] K := IsScalarTower.toAlgHom ℂ (Poly 2) K
  let uK : K := jK u
  let vK : K := jK v
  have hu_ne : uK ≠ 0 := by
    intro h
    exact MvPolynomial.X_ne_zero 0 (IsFractionRing.injective (Poly 2) K (h.trans (map_zero _).symm))
  awayASEquivOfTest eS_deg cS_deg dS_deg
    (by
      intro g hg
      let T := Algebra.adjoin ℂ ({mkAS eS_deg 1 cS cS_deg, mkAS eS_deg 1 dS dS_deg} :
        Set (HomogeneousLocalization.Away gradingAS eS))
      have hc : mkAS eS_deg 1 cS cS_deg ∈ T := Algebra.subset_adjoin (by simp)
      have hd : mkAS eS_deg 1 dS dS_deg ∈ T := Algebra.subset_adjoin (by simp)
      have hb_eq : mkAS eS_deg 1 bS bS_deg =
          mkAS eS_deg 1 cS cS_deg * mkAS eS_deg 1 dS dS_deg := by
        rw [← mul_one (mkAS eS_deg 1 bS bS_deg), ← mkAS_div_self eS_deg]
        exact mkAS_mul_eq eS_deg bS_deg eS_deg cS_deg dS_deg rel_be
      have hb : mkAS eS_deg 1 bS bS_deg ∈ T := hb_eq ▸ T.mul_mem hc hd
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl
      · have ha : mkAS eS_deg 1 aS aS_deg =
            mkAS eS_deg 1 bS bS_deg * mkAS eS_deg 1 cS cS_deg := by
          rw [← mul_one (mkAS eS_deg 1 aS aS_deg), ← mkAS_div_self eS_deg]
          exact mkAS_mul_eq eS_deg aS_deg eS_deg bS_deg cS_deg rel_ae
        rw [ha]; exact T.mul_mem hb hc
      · exact hb
      · exact hc
      · exact hd
      · rw [mkAS_div_self]; exact T.one_mem)
    (MvPolynomial.aeval ![uK ^ 2 * vK, uK⁻¹, uK])
    (by
      have h1 : (MvPolynomial.aeval ![uK ^ 2 * vK, uK⁻¹, uK] : P3C →ₐ[ℂ] K) eS.1 = 1 := by
        simp only [eS, gE, tVar, wVar, map_mul, MvPolynomial.aeval_X,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        change uK * uK⁻¹ = 1
        exact mul_inv_cancel₀ hu_ne
      rw [h1]; exact isUnit_one)
    jK
    (IsFractionRing.injective (Poly 2) K)
    (by
      simp only [cS, eS, gC, gE, tVar, wVar, map_mul, MvPolynomial.aeval_X,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      change uK = uK * (uK * uK⁻¹)
      rw [mul_inv_cancel₀ hu_ne, mul_one])
    (by
      simp only [dS, eS, gD, gE, sVar, tVar, wVar, map_mul, map_pow, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      change uK ^ 2 * vK * uK⁻¹ ^ 2 = vK * (uK * uK⁻¹)
      rw [mul_inv_cancel₀ hu_ne, mul_one, mul_right_comm, ← mul_pow,
        mul_inv_cancel₀ hu_ne, one_pow, one_mul])

/-! ### Part 4: Covering, smoothness, integrality, Krull dim for `P1`, `P2`, `S`, and products -/

private lemma smoothOfRelDim_of_poly_cover {Z : Scheme.{0}} (sZ : Z ⟶ specC) (k : ℕ) {ι : Type*}
    (f : ι → (Spec (CommRingCat.of (Poly k)) ⟶ Z)) [∀ i, IsOpenImmersion (f i)]
    (hcov : ∀ x : Z, ∃ i, x ∈ (f i).opensRange)
    (hcomp : ∀ i, f i ≫ sZ = Spec.map (CommRingCat.ofHom (algebraMap ℂ (Poly k)))) :
    SmoothOfRelativeDimension k sZ := by
  refine ⟨fun x => ?_⟩
  obtain ⟨i, hxi⟩ := hcov x
  have hpre : (f i).opensRange ≤ sZ ⁻¹ᵁ ⊤ := fun _ _ => trivial
  refine ⟨⊤, isAffineOpen_top specC, (f i).opensRange, isAffineOpen_opensRange (f i),
    hxi, hpre, ?_⟩
  have h1 : RingHom.IsStandardSmoothOfRelativeDimension k (algebraMap ℂ (Poly k)) :=
    (RingHom.isStandardSmoothOfRelativeDimension_algebraMap k).mpr (isStandardSmooth_poly k)
  let eL : CommRingCat.of ℂ ≅ Γ(specC, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).symm
  have hpre2 : (⊤ : (Spec (CommRingCat.of (Poly k))).Opens) ≤ (f i) ⁻¹ᵁ (f i).opensRange :=
    fun y _ => ⟨y, rfl⟩
  have hf_iso_app : IsIso ((f i).appLE (f i).opensRange ⊤ hpre2) := by
    have heq : (f i).opensRange = f i ''ᵁ ⊤ := by ext y; simp [Scheme.Hom.opensRange]
    have h1' : IsIso ((f i).app (f i ''ᵁ ⊤)) := inferInstance
    have h2' : IsIso ((f i).app (f i).opensRange) := heq ▸ h1'
    have htop : (⊤ : (Spec (CommRingCat.of (Poly k))).Opens) =
        (f i) ⁻¹ᵁ (f i).opensRange := (top_unique hpre2).symm
    have h3' : IsIso ((Spec (CommRingCat.of (Poly k))).presheaf.map (homOfLE hpre2).op) := by
      have : homOfLE hpre2 = eqToHom htop := Subsingleton.elim _ _
      rw [this]
      exact inferInstance
    exact IsIso.comp_isIso
  let eR : Γ(Z, (f i).opensRange) ≅ CommRingCat.of (Poly k) :=
    @asIso _ _ _ _ ((f i).appLE (f i).opensRange ⊤ hpre2) hf_iso_app ≪≫
      Scheme.ΓSpecIso (CommRingCat.of (Poly k))
  have hsq : eL.hom ≫ sZ.appLE ⊤ (f i).opensRange hpre ≫ eR.hom =
      CommRingCat.ofHom (algebraMap ℂ (Poly k)) := by
    have hcomp_app : (f i ≫ sZ).appTop =
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Poly k)))).appTop :=
      congrArg Scheme.Hom.appTop (hcomp i)
    have happ : sZ.appLE ⊤ (f i).opensRange hpre ≫
        (f i).appLE (f i).opensRange ⊤ hpre2 = (f i ≫ sZ).appTop := by
      rw [Scheme.Hom.appLE_comp_appLE]; rfl
    have h3 : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Poly k)))).appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of (Poly k))).hom =
        CommRingCat.ofHom (algebraMap ℂ (Poly k)) := by
      rw [← Scheme.ΓSpecIso_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
    calc eL.hom ≫ sZ.appLE ⊤ (f i).opensRange hpre ≫ eR.hom
        = (Scheme.ΓSpecIso _).inv ≫
          (sZ.appLE ⊤ (f i).opensRange hpre ≫ (f i).appLE (f i).opensRange ⊤ hpre2) ≫
          (Scheme.ΓSpecIso _).hom := by
            simp only [eL, eR, Iso.symm_hom, Iso.trans_hom, asIso_hom, Category.assoc]
      _ = (Scheme.ΓSpecIso _).inv ≫
          (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Poly k)))).appTop ≫
          (Scheme.ΓSpecIso _).hom := by rw [happ, hcomp_app]
      _ = CommRingCat.ofHom (algebraMap ℂ (Poly k)) := h3
  have hr : RingHom.IsStandardSmoothOfRelativeDimension k
      (eL.hom ≫ sZ.appLE ⊤ (f i).opensRange hpre ≫ eR.hom).hom := by
    rw [hsq]; exact h1
  have hr1 : RingHom.IsStandardSmoothOfRelativeDimension k
      (sZ.appLE ⊤ (f i).opensRange hpre ≫ eR.hom).hom := by
    have h := RingHom.isStandardSmoothOfRelativeDimension_respectsIso.2
      (eL.hom ≫ sZ.appLE ⊤ (f i).opensRange hpre ≫ eR.hom).hom
      eL.symm.commRingCatIsoToRingEquiv hr
    have hEq : ((eL.hom ≫ sZ.appLE ⊤ (f i).opensRange hpre ≫ eR.hom).hom).comp
        eL.symm.commRingCatIsoToRingEquiv.toRingHom =
        (sZ.appLE ⊤ (f i).opensRange hpre ≫ eR.hom).hom :=
      CommRingCat.hom_ext_iff.mp (by
        change eL.inv ≫ eL.hom ≫ sZ.appLE ⊤ (f i).opensRange hpre ≫ eR.hom = _
        rw [Iso.inv_hom_id_assoc])
    rwa [hEq] at h
  have h := RingHom.isStandardSmoothOfRelativeDimension_respectsIso.1
    (sZ.appLE ⊤ (f i).opensRange hpre ≫ eR.hom).hom
    eR.symm.commRingCatIsoToRingEquiv hr1
  have hEq : eR.symm.commRingCatIsoToRingEquiv.toRingHom.comp
      (sZ.appLE ⊤ (f i).opensRange hpre ≫ eR.hom).hom =
      (sZ.appLE ⊤ (f i).opensRange hpre).hom :=
    CommRingCat.hom_ext_iff.mp (by
      change (sZ.appLE ⊤ (f i).opensRange hpre ≫ eR.hom) ≫ eR.inv = _
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id])
  rwa [hEq] at h

/-- Generic `AlgEquiv` `Poly k ≃ₐ[ℂ] Away (homGr (k+1)) (X i)`. -/
private instance instAlgebraAwayPoly (k : ℕ) (f : Poly k) :
    Algebra ℂ (HomogeneousLocalization.Away (homGr k) f) :=
  ((HomogeneousLocalization.fromZeroRingHom (homGr k) (.powers f)).comp
    (zeroIsoPoly k).hom.hom).toAlgebra

private lemma awayPoly_val_algebraMap (k : ℕ) (f : Poly k) (c : ℂ) :
    (@algebraMap ℂ (HomogeneousLocalization.Away (homGr k) f) _ _
      (instAlgebraAwayPoly k f) c).val =
      Localization.mk (MvPolynomial.C c) 1 := rfl

private def mkP {k : ℕ} (i : Fin k) (n : ℕ) (x : Poly k) (hx : x ∈ homGr k n) :
    HomogeneousLocalization.Away (homGr k) (MvPolynomial.X i) :=
  HomogeneousLocalization.Away.mk (homGr k) (MvPolynomial.isHomogeneous_X ℂ i) n x
    (by simpa only [smul_eq_mul, mul_one] using hx)

private def mkCompP {k : ℕ} (i : Fin k) (n : ℕ) (p : Poly k) :
    HomogeneousLocalization.Away (homGr k) (MvPolynomial.X i) :=
  mkP i n (MvPolynomial.homogeneousComponent n p)
    (MvPolynomial.homogeneousComponent_isHomogeneous n p)

private lemma mkP_div_self {k : ℕ} (i : Fin k) :
    mkP i 1 (MvPolynomial.X i) (MvPolynomial.isHomogeneous_X ℂ i) = 1 := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_one]
  change Localization.mk (MvPolynomial.X (R := ℂ) i)
    (⟨MvPolynomial.X (R := ℂ) i ^ 1, ⟨1, rfl⟩⟩ :
      Submonoid.powers (MvPolynomial.X (R := ℂ) i)) = 1
  simp

private lemma mem_adjoin_awayPoly {k : ℕ} (i : Fin k)
    (z : HomogeneousLocalization.Away (homGr k) (MvPolynomial.X i)) :
    z ∈ Algebra.adjoin ℂ
      (Set.range fun j : Fin k =>
        mkP i 1 (MvPolynomial.X j) (MvPolynomial.isHomogeneous_X ℂ j)) := by
  let R := HomogeneousLocalization.Away (homGr k) (MvPolynomial.X i)
  let T : Subalgebra ℂ R := Algebra.adjoin ℂ
    (Set.range fun j : Fin k => mkP i 1 (MvPolynomial.X j) (MvPolynomial.isHomogeneous_X ℂ j))
  obtain ⟨m, x, hxm, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (homGr k)
    (MvPolynomial.isHomogeneous_X ℂ i) z
  have hx : x ∈ homGr k m := by simpa only [smul_eq_mul, mul_one] using hxm
  have hgen : ∀ (p : Poly k) (n : ℕ), mkCompP i n p ∈ T := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      intro n
      by_cases hn : n = 0
      · subst hn
        have heq : mkCompP i 0 (MvPolynomial.C c) =
            @algebraMap ℂ R _ _ (instAlgebraAwayPoly k _) c := by
          apply HomogeneousLocalization.val_injective
          rw [awayPoly_val_algebraMap]
          change Localization.mk (MvPolynomial.homogeneousComponent 0 (MvPolynomial.C c))
              (⟨MvPolynomial.X i ^ 0, ⟨0, rfl⟩⟩ :
                Submonoid.powers (MvPolynomial.X (R := ℂ) i)) =
            Localization.mk (MvPolynomial.C c) 1
          have hc0 : MvPolynomial.homogeneousComponent 0 (MvPolynomial.C c : Poly k) =
              MvPolynomial.C c :=
            (MvPolynomial.isHomogeneous_C (Fin k) c).weightedHomogeneousComponent_same
          rw [hc0]
          congr 1
        rw [heq]; exact T.algebraMap_mem c
      · have h0 : mkCompP i n (MvPolynomial.C c) = 0 := by
          apply HomogeneousLocalization.val_injective
          rw [HomogeneousLocalization.val_zero]
          change Localization.mk (MvPolynomial.homogeneousComponent n (MvPolynomial.C c))
              (⟨MvPolynomial.X i ^ n, ⟨n, rfl⟩⟩ :
                Submonoid.powers (MvPolynomial.X (R := ℂ) i)) = 0
          have hcn : MvPolynomial.homogeneousComponent n (MvPolynomial.C c : Poly k) = 0 :=
            (MvPolynomial.isHomogeneous_C (Fin k) c).weightedHomogeneousComponent_ne n hn
          rw [hcn, Localization.mk_zero]
        rw [h0]; exact T.zero_mem
    | add p q ihp ihq =>
      intro n
      have hadd : mkCompP i n (p + q) = mkCompP i n p + mkCompP i n q := by
        apply HomogeneousLocalization.val_injective
        rw [HomogeneousLocalization.val_add]
        change Localization.mk (MvPolynomial.homogeneousComponent n (p + q))
            (⟨MvPolynomial.X i ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers (MvPolynomial.X (R := ℂ) i)) =
          Localization.mk (MvPolynomial.homogeneousComponent n p)
            (⟨MvPolynomial.X i ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers (MvPolynomial.X (R := ℂ) i)) +
          Localization.mk (MvPolynomial.homogeneousComponent n q)
            (⟨MvPolynomial.X i ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers (MvPolynomial.X (R := ℂ) i))
        rw [map_add, Localization.add_mk_self]
      rw [hadd]; exact T.add_mem (ihp n) (ihq n)
    | mul_X p j ihp =>
      intro n
      by_cases hn : n = 0
      · subst hn
        have h0 : mkCompP i 0 (p * MvPolynomial.X j) = 0 := by
          apply HomogeneousLocalization.val_injective
          rw [HomogeneousLocalization.val_zero]
          change Localization.mk (MvPolynomial.homogeneousComponent 0 (p * MvPolynomial.X j))
              (⟨MvPolynomial.X i ^ 0, ⟨0, rfl⟩⟩ :
                Submonoid.powers (MvPolynomial.X (R := ℂ) i)) = 0
          have hc0 : MvPolynomial.homogeneousComponent 0 (p * MvPolynomial.X j) = 0 := by
            ext d
            rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero]
            split_ifs with hd
            · rw [MvPolynomial.coeff_mul_X']
              split_ifs with hle
              · exfalso
                have hj : d j ≠ 0 := Finsupp.mem_support_iff.mp hle
                have hle2 : d j ≤ ∑ r ∈ d.support, d r :=
                  Finset.single_le_sum (fun _ _ => Nat.zero_le _) hle
                have hsum : ∑ r ∈ d.support, d r = 0 := hd
                omega
              · rfl
            · rfl
          rw [hc0, Localization.mk_zero]
        rw [h0]; exact T.zero_mem
      · have hstep : mkCompP i n (p * MvPolynomial.X j) =
            mkCompP i (n - 1) p *
              mkP i 1 (MvPolynomial.X j) (MvPolynomial.isHomogeneous_X ℂ j) := by
          apply HomogeneousLocalization.val_injective
          rw [HomogeneousLocalization.val_mul]
          change Localization.mk (MvPolynomial.homogeneousComponent n (p * MvPolynomial.X j))
              (⟨MvPolynomial.X i ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers (MvPolynomial.X (R := ℂ) i)) =
            Localization.mk (MvPolynomial.homogeneousComponent (n - 1) p)
              (⟨MvPolynomial.X i ^ (n - 1), ⟨n - 1, rfl⟩⟩ :
                Submonoid.powers (MvPolynomial.X (R := ℂ) i)) *
            Localization.mk (MvPolynomial.X j)
              (⟨MvPolynomial.X i ^ 1, ⟨1, rfl⟩⟩ : Submonoid.powers (MvPolynomial.X (R := ℂ) i))
          rw [Localization.mk_mul]
          have hpow : (⟨MvPolynomial.X i ^ (n - 1), ⟨n - 1, rfl⟩⟩ :
                Submonoid.powers (MvPolynomial.X (R := ℂ) i)) *
              ⟨MvPolynomial.X i ^ 1, ⟨1, rfl⟩⟩ =
              ⟨MvPolynomial.X i ^ n, ⟨n, rfl⟩⟩ :=
            Subtype.ext (by
              change MvPolynomial.X i ^ (n - 1) * MvPolynomial.X i ^ 1 = MvPolynomial.X i ^ n
              rw [← pow_add, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)])
          rw [hpow]
          congr 1
          ext d
          rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_mul_X',
            MvPolynomial.coeff_mul_X']
          by_cases hd : d.degree = n
          · rw [if_pos hd]
            by_cases hle : j ∈ d.support
            · rw [if_pos hle, if_pos hle, MvPolynomial.coeff_homogeneousComponent, if_pos]
              have hle_s : Finsupp.single j 1 ≤ d :=
                Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hle))
              have ha := congrArg Finsupp.degree (tsub_add_cancel_of_le hle_s)
              rw [map_add, Finsupp.degree_single] at ha
              omega
            · rw [if_neg hle, if_neg hle]
          · rw [if_neg hd]
            by_cases hle : j ∈ d.support
            · rw [if_pos hle, MvPolynomial.coeff_homogeneousComponent, if_neg]
              intro hsub
              apply hd
              have hle_s : Finsupp.single j 1 ≤ d :=
                Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hle))
              have ha := congrArg Finsupp.degree (tsub_add_cancel_of_le hle_s)
              rw [map_add, Finsupp.degree_single] at ha
              omega
            · rw [if_neg hle]
        rw [hstep]
        exact T.mul_mem (ihp (n - 1)) (Algebra.subset_adjoin ⟨j, rfl⟩)
  have hfin : HomogeneousLocalization.Away.mk (homGr k) (MvPolynomial.isHomogeneous_X ℂ i) m x hxm =
      mkCompP i m x := by
    apply HomogeneousLocalization.val_injective
    change Localization.mk x
        (⟨MvPolynomial.X i ^ m, ⟨m, rfl⟩⟩ : Submonoid.powers (MvPolynomial.X (R := ℂ) i)) =
      Localization.mk (MvPolynomial.homogeneousComponent m x)
        (⟨MvPolynomial.X i ^ m, ⟨m, rfl⟩⟩ : Submonoid.powers (MvPolynomial.X (R := ℂ) i))
    congr 1
    exact (MvPolynomial.IsWeightedHomogeneous.weightedHomogeneousComponent_same hx).symm
  rw [hfin]
  exact hgen x m

private lemma awayPoly_X_mem {k : ℕ} (j : Fin k) : (MvPolynomial.X j : Poly k) ∈ homGr k 1 :=
  MvPolynomial.isHomogeneous_X ℂ j

private def awayPolyHom {k : ℕ} (i : Fin (k + 1)) :
    Poly k →ₐ[ℂ] HomogeneousLocalization.Away (homGr (k + 1)) (MvPolynomial.X i) :=
  MvPolynomial.aeval fun j : Fin k => mkP i 1 (MvPolynomial.X (i.succAbove j)) (awayPoly_X_mem _)

private def awayPolyEv {k : ℕ} (i : Fin (k + 1)) : Poly (k + 1) →ₐ[ℂ] Poly k :=
  MvPolynomial.aeval (Fin.insertNth i (1 : Poly k) MvPolynomial.X)

private lemma awayPolyEv_unit {k : ℕ} (i : Fin (k + 1))
    (s : Submonoid.powers (MvPolynomial.X (R := ℂ) i)) :
    IsUnit ((awayPolyEv i).toRingHom s.1) := by
  rcases s with ⟨_, n, rfl⟩
  change IsUnit (awayPolyEv i (MvPolynomial.X i ^ n))
  rw [map_pow, awayPolyEv, MvPolynomial.aeval_X, Fin.insertNth_apply_same, one_pow]
  exact isUnit_one

private lemma awayPolyHom_injective {k : ℕ} (i : Fin (k + 1)) :
    Function.Injective (awayPolyHom i) := by
  let liftEv : Localization (Submonoid.powers (MvPolynomial.X (R := ℂ) i)) →+* Poly k :=
    IsLocalization.lift (awayPolyEv_unit i)
  have hlift : ∀ p : Poly (k + 1), liftEv (algebraMap _ _ p) = awayPolyEv i p :=
    fun p => @IsLocalization.lift_eq _ _ (Submonoid.powers (MvPolynomial.X (R := ℂ) i))
      (Localization (Submonoid.powers (MvPolynomial.X (R := ℂ) i))) _ _ _ _ _
      (awayPolyEv i).toRingHom (awayPolyEv_unit i) p
  have hcomp_C : ∀ c : ℂ, liftEv (awayPolyHom i (MvPolynomial.C c)).val = MvPolynomial.C c := by
    intro c
    have h1 : awayPolyHom i (MvPolynomial.C c) = algebraMap ℂ _ c := MvPolynomial.aeval_C _ c
    rw [h1, awayPoly_val_algebraMap, Localization.mk_one_eq_algebraMap, hlift]
    change awayPolyEv i (algebraMap ℂ (Poly (k + 1)) c) = algebraMap ℂ (Poly k) c
    exact (awayPolyEv i).commutes c
  have hcomp_X : ∀ j : Fin k,
      liftEv (awayPolyHom i (MvPolynomial.X j)).val = MvPolynomial.X j := by
    intro j
    let sf : Submonoid.powers (MvPolynomial.X (R := ℂ) i) := ⟨MvPolynomial.X i ^ 1, ⟨1, rfl⟩⟩
    have h1 : awayPolyEv i sf.1 = 1 := by
      change awayPolyEv i (MvPolynomial.X i ^ 1) = 1
      rw [pow_one, awayPolyEv, MvPolynomial.aeval_X, Fin.insertNth_apply_same]
    have hfm : liftEv (Localization.mk (MvPolynomial.X (i.succAbove j)) sf) *
        awayPolyEv i sf.1 = awayPolyEv i (MvPolynomial.X (i.succAbove j)) := by
      rw [← hlift sf.1, ← map_mul, ← Localization.mk_one_eq_algebraMap,
        Localization.mk_mul, mul_one]
      have hcancel : Localization.mk (MvPolynomial.X (i.succAbove j) * sf.1) sf =
          Localization.mk (MvPolynomial.X (i.succAbove j)) 1 := by
        rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        exact ⟨1, by simp; ring⟩
      rw [hcancel, Localization.mk_one_eq_algebraMap, hlift]
    rw [h1, mul_one] at hfm
    have hval : (awayPolyHom i (MvPolynomial.X j)).val =
        Localization.mk (MvPolynomial.X (i.succAbove j)) sf := by
      rw [awayPolyHom, MvPolynomial.aeval_X]; rfl
    rw [hval, hfm, awayPolyEv, MvPolynomial.aeval_X, Fin.insertNth_apply_succAbove]
  have hcomp : ∀ p : Poly k, liftEv (awayPolyHom i p).val = p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => exact hcomp_C c
    | add p q hp hq => rw [map_add, HomogeneousLocalization.val_add, map_add, hp, hq]
    | mul_X p j hp =>
      rw [map_mul, HomogeneousLocalization.val_mul, map_mul, hp, hcomp_X j]
  intro p q hpq
  rw [← hcomp p, ← hcomp q, hpq]

private lemma awayPolyHom_surjective {k : ℕ} (i : Fin (k + 1)) :
    Function.Surjective (awayPolyHom i) := by
  intro z
  have hz := mem_adjoin_awayPoly i z
  have hsub : Algebra.adjoin ℂ
      (Set.range fun j : Fin (k + 1) =>
        mkP i 1 (MvPolynomial.X j) (MvPolynomial.isHomogeneous_X ℂ j)) ≤
      (awayPolyHom i).range := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    dsimp only
    by_cases hji : j = i
    · subst hji
      exact ⟨1, (map_one (awayPolyHom j)).trans (mkP_div_self j).symm⟩
    · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hji
      refine ⟨MvPolynomial.X r, ?_⟩
      change awayPolyHom i (MvPolynomial.X r) = _
      rw [awayPolyHom, MvPolynomial.aeval_X]
  exact hsub hz

private def awayPolyEquiv {k : ℕ} (i : Fin (k + 1)) :
    Poly k ≃ₐ[ℂ] HomogeneousLocalization.Away (homGr (k + 1)) (MvPolynomial.X i) :=
  AlgEquiv.ofBijective (awayPolyHom i) ⟨awayPolyHom_injective i, awayPolyHom_surjective i⟩

/-- `S` is covered by the 4 basic opens `D_+(aS), D_+(dS), D_+(cS), D_+(eS)`. -/
private lemma S_cover (x : S) :
    x ∈ Proj.basicOpen gradingAS aS ∨ x ∈ Proj.basicOpen gradingAS dS ∨
    x ∈ Proj.basicOpen gradingAS cS ∨ x ∈ Proj.basicOpen gradingAS eS := by
  by_contra h
  simp only [not_or] at h
  have hmem_of_not : ∀ g : AS, x ∉ Proj.basicOpen gradingAS g → g ∈ x.asHomogeneousIdeal :=
    fun g hg => not_not.mp hg
  have ha : aS ∈ x.asHomogeneousIdeal := hmem_of_not aS h.1
  have hd : dS ∈ x.asHomogeneousIdeal := hmem_of_not dS h.2.1
  have hc : cS ∈ x.asHomogeneousIdeal := hmem_of_not cS h.2.2.1
  have he : eS ∈ x.asHomogeneousIdeal := hmem_of_not eS h.2.2.2
  have hb2 : bS ^ 2 ∈ x.asHomogeneousIdeal := by rw [← rel_ad]; exact Ideal.mul_mem_right dS _ ha
  have hb : bS ∈ x.asHomogeneousIdeal := x.isPrime.mem_of_pow_mem 2 hb2
  apply x.not_irrelevant_le
  intro z hz
  have hcomp : ∀ n ≥ 1, compAS z n ∈ x.asHomogeneousIdeal := by
    intro n hn
    obtain ⟨q, hq⟩ := evalFiveAS_surjective z
    rw [← hq]
    clear hq z hz
    induction q using MvPolynomial.induction_on generalizing n with
    | C c0 =>
      obtain ⟨c, hc0⟩ := mem_AS_zero_iff c0.1.2 c0.2
      have h0 : compAS (evalFiveAS (MvPolynomial.C c0)) n = 0 := by
        apply Subtype.ext
        simp only [compAS, evalFiveAS, MvPolynomial.aeval_C]
        change MvPolynomial.weightedHomogeneousComponent wtS n c0.1.1 = 0
        rw [hc0]
        exact (MvPolynomial.isWeightedHomogeneous_C wtS c).weightedHomogeneousComponent_ne n
          (by omega)
      rw [h0]; exact Ideal.zero_mem _
    | add p q ihp ihq =>
      have hadd : compAS (evalFiveAS (p + q)) n =
          compAS (evalFiveAS p) n + compAS (evalFiveAS q) n :=
        Subtype.ext (by rw [map_add]; exact map_add _ _ _)
      rw [hadd]; exact Ideal.add_mem _ (ihp n hn) (ihq n hn)
    | mul_X p j _ =>
      let gj : AS := ![aS, bS, cS, dS, eS] j
      have hgj_mem : gj ∈ x.asHomogeneousIdeal := by
        fin_cases j
        · exact ha
        · exact hb
        · exact hc
        · exact hd
        · exact he
      have hgj_w : MvPolynomial.IsWeightedHomogeneous wtS gj.1 1 := by
        fin_cases j
        · exact aS_deg
        · exact bS_deg
        · exact cS_deg
        · exact dS_deg
        · exact eS_deg
      have hmul_eq : evalFiveAS (p * MvPolynomial.X j) = evalFiveAS p * gj := by
        rw [map_mul]; simp [evalFiveAS, gj]
      have hmul : compAS (evalFiveAS (p * MvPolynomial.X j)) n =
          compAS (evalFiveAS p) (n - 1) * gj := by
        rw [hmul_eq]
        apply Subtype.ext
        change MvPolynomial.weightedHomogeneousComponent wtS n ((evalFiveAS p).1 * gj.1) =
          MvPolynomial.weightedHomogeneousComponent wtS (n - 1) (evalFiveAS p).1 * gj.1
        rw [weightedHomogeneousComponent_mul, Finset.sum_eq_single (n - 1, 1)]
        · dsimp only; rw [hgj_w.weightedHomogeneousComponent_same]
        · rintro ⟨a, b⟩ hab hne
          have hb1 : b ≠ 1 := fun h1 => by
            apply hne; rw [Finset.mem_antidiagonal] at hab; ext <;> omega
          dsimp only; rw [hgj_w.weightedHomogeneousComponent_ne b hb1, mul_zero]
        · intro hm
          exact absurd (Finset.mem_antidiagonal.mpr (Nat.sub_add_cancel hn)) hm
      rw [hmul]; exact Ideal.mul_mem_left _ _ hgj_mem
  have hsum : z = DirectSum.coeAddMonoidHom gradingAS (decomposeAS z) :=
    (decomposeAS_left_inv z).symm
  rw [hsum, decomposeAS, map_sum]
  refine Ideal.sum_mem _ fun n _ => ?_
  rw [DirectSum.coeAddMonoidHom_of]
  change compAS z n ∈ x.asHomogeneousIdeal
  by_cases hn : n = 0
  · subst hn
    have hz0 : compAS z 0 = 0 := by
      have := hz
      change (decomposeAS z 0 : AS) = 0 at this
      apply Subtype.ext
      simpa [compAS, decomposeAS_apply] using congrArg Subtype.val this
    rw [hz0]; exact Ideal.zero_mem _
  · exact hcomp n (Nat.pos_of_ne_zero hn)

/-- Generic point `⊥` of `S` (since `AS` is an integral domain). -/
private def genPtS : S :=
  ⟨⟨⊥, fun _ _ hx => by simp at hx; subst hx; exact zero_mem _⟩,
   Ideal.isPrime_bot,
   fun h => by
     have ha : aS ∈ (HomogeneousIdeal.irrelevant gradingAS).toIdeal := by
       change (decomposeAS aS 0 : AS) = 0
       apply Subtype.ext
       rw [decomposeAS_apply]
       exact aS_deg.weightedHomogeneousComponent_ne 0 (by omega)
     have h0 : aS = 0 := h ha
     exact MvPolynomial.X_ne_zero 0 (congrArg Subtype.val h0)⟩

/-- Common `ℂ`-point `[1:1:1:1:1] : specC ⟶ S` factoring through `D_+(aS), D_+(dS), D_+(cS),
  D_+(eS)`. -/
private def chartSIso (i : Fin 4) :
    Spec (CommRingCat.of (Poly 2)) ⟶ S :=
  match i with
  | 0 => Spec.map (CommRingCat.ofHom chartA.symm.toRingHom) ≫
    Proj.awayι gradingAS aS aS_deg (by omega)
  | 1 => Spec.map (CommRingCat.ofHom chartD.symm.toRingHom) ≫
    Proj.awayι gradingAS dS dS_deg (by omega)
  | 2 => Spec.map (CommRingCat.ofHom chartC.symm.toRingHom) ≫
    Proj.awayι gradingAS cS cS_deg (by omega)
  | 3 => Spec.map (CommRingCat.ofHom chartE.symm.toRingHom) ≫
    Proj.awayι gradingAS eS eS_deg (by omega)

private def ptOneS : specC ⟶ S :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.aeval ![1, 1] : Poly 2 →ₐ[ℂ] ℂ).toRingHom) ≫
    chartSIso 0

/-! ### Part 5: `PolyCover`, products, `P1`/`P2`/`S` instances, and `ord` on affine charts -/

/-- A scheme over `Spec ℂ` covered by finitely many copies of `𝔸^k_ℂ` sharing a `ℂ`-point. -/
private structure PolyCover (Z : Scheme.{0}) (sZ : Z ⟶ specC) (k : ℕ) where
  ι : Type
  [nonempty : Nonempty ι]
  chart : ι → (Spec (CommRingCat.of (Poly k)) ⟶ Z)
  [openImm : ∀ i, IsOpenImmersion (chart i)]
  hcov : ∀ x : Z, ∃ i, x ∈ (chart i).opensRange
  hcomp : ∀ i, chart i ≫ sZ = Spec.map (CommRingCat.ofHom (algebraMap ℂ (Poly k)))
  pt : specC ⟶ Z
  hpt_s : pt ≫ sZ = 𝟙 specC
  hpt_in : ∀ i, ∃ y : Spec (CommRingCat.of (Poly k)), (chart i).base y = pt.base default

private lemma PolyCover.isIntegral {Z : Scheme.{0}} {sZ : Z ⟶ specC} {k : ℕ}
    (C : PolyCover Z sZ k) : IsIntegral Z :=
  @isIntegral_of_openCover_commonPt Z C.ι C.nonempty
    (fun _ => Spec (CommRingCat.of (Poly k))) (fun _ => inferInstance)
    C.chart C.openImm C.hcov ⟨C.pt.base default, fun i => C.hpt_in i⟩

private lemma PolyCover.smooth {Z : Scheme.{0}} {sZ : Z ⟶ specC} {k : ℕ}
    (C : PolyCover Z sZ k) : SmoothOfRelativeDimension k sZ :=
  @smoothOfRelDim_of_poly_cover Z sZ k C.ι C.chart C.openImm C.hcov C.hcomp

private lemma PolyCover.locallyNoetherian {Z : Scheme.{0}} {sZ : Z ⟶ specC} {k : ℕ}
    (C : PolyCover Z sZ k) : IsLocallyNoetherian Z := by
  have _ := C.openImm
  refine isLocallyNoetherian_of_affine_cover
    (S := fun i => ⟨(C.chart i).opensRange, isAffineOpen_opensRange (C.chart i)⟩) ?_ ?_
  · rw [eq_top_iff]; intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr (C.hcov x)
  · intro i
    have hpre2 : (⊤ : (Spec (CommRingCat.of (Poly k))).Opens) ≤
        (C.chart i) ⁻¹ᵁ (C.chart i).opensRange := fun y _ => ⟨y, rfl⟩
    have hf_iso_app : IsIso ((C.chart i).appLE (C.chart i).opensRange ⊤ hpre2) := by
      have heq : (C.chart i).opensRange = C.chart i ''ᵁ ⊤ := by
        ext y; simp [Scheme.Hom.opensRange]
      have h1' : IsIso ((C.chart i).app (C.chart i ''ᵁ ⊤)) := inferInstance
      have _ : IsIso ((C.chart i).app (C.chart i).opensRange) := heq ▸ h1'
      have htop : (⊤ : (Spec (CommRingCat.of (Poly k))).Opens) =
          (C.chart i) ⁻¹ᵁ (C.chart i).opensRange := (top_unique hpre2).symm
      have _ : IsIso ((Spec (CommRingCat.of (Poly k))).presheaf.map (homOfLE hpre2).op) := by
        have : homOfLE hpre2 = eqToHom htop := Subsingleton.elim _ _
        rw [this]; exact inferInstance
      exact IsIso.comp_isIso
    let eR : Γ(Z, (C.chart i).opensRange) ≅ CommRingCat.of (Poly k) :=
      @asIso _ _ _ _ ((C.chart i).appLE (C.chart i).opensRange ⊤ hpre2) hf_iso_app ≪≫
        Scheme.ΓSpecIso (CommRingCat.of (Poly k))
    exact isNoetherianRing_of_ringEquiv (Poly k) eR.symm.commRingCatIsoToRingEquiv

private lemma PolyCover.dim {Z : Scheme.{0}} {sZ : Z ⟶ specC} {k : ℕ}
    (C : PolyCover Z sZ k) : topologicalKrullDim Z = (k : WithBot ℕ∞) := by
  have _ := C.nonempty
  have _ := C.openImm
  refine le_antisymm ?_ ?_
  · exact @topologicalKrullDim_le_of_openCover Z C.ι
      (fun _ => Spec (CommRingCat.of (Poly k))) C.chart C.openImm C.hcov _
      (fun _ => (topologicalKrullDim_spec_poly k).le)
  · obtain ⟨i0⟩ := C.nonempty
    exact (topologicalKrullDim_spec_poly k).symm.le.trans
      (@topologicalKrullDim_ge_of_openImmersion _ Z (C.chart i0) (C.openImm i0))

/-- Tensor product of complex polynomial rings `ℂ[Fin k₁] ⊗_ℂ ℂ[Fin k₂] ≃ₐ[ℂ] ℂ[Fin (k₁ + k₂)]`. -/
private def polyTensorEquiv (k₁ k₂ : ℕ) :
    (Poly k₁ ⊗[ℂ] Poly k₂) ≃ₐ[ℂ] Poly (k₁ + k₂) :=
  AlgEquiv.ofAlgHom
    (Algebra.TensorProduct.lift
      (MvPolynomial.aeval fun i : Fin k₁ => (MvPolynomial.X (Fin.castAdd k₂ i) : Poly (k₁ + k₂)))
      (MvPolynomial.aeval fun j : Fin k₂ => (MvPolynomial.X (Fin.natAdd k₁ j) : Poly (k₁ + k₂)))
      (fun a b => Commute.all _ _))
    (MvPolynomial.aeval (Fin.addCases
      (fun i : Fin k₁ => (Algebra.TensorProduct.includeLeft : Poly k₁ →ₐ[ℂ] _) (MvPolynomial.X i))
      (fun j : Fin k₂ =>
        (Algebra.TensorProduct.includeRight : Poly k₂ →ₐ[ℂ] _) (MvPolynomial.X j))))
    (by
      apply MvPolynomial.algHom_ext
      intro m
      refine Fin.addCases (fun i => ?_) (fun j => ?_) m
      · simp [Fin.addCases_left]
      · simp [Fin.addCases_right])
    (by
      apply Algebra.TensorProduct.ext'
      intro p q
      induction p using MvPolynomial.induction_on with
      | C c =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply, Algebra.TensorProduct.lift_tmul]
        rw [MvPolynomial.aeval_C]
        induction q using MvPolynomial.induction_on with
        | C d =>
          rw [MvPolynomial.aeval_C, ← map_mul, AlgHom.commutes,
            Algebra.TensorProduct.algebraMap_apply, MvPolynomial.algebraMap_eq,
            MvPolynomial.C_mul, ← MvPolynomial.smul_eq_C_mul]
          rw [MvPolynomial.C_eq_smul_one, smul_comm, TensorProduct.smul_tmul,
            ← MvPolynomial.C_eq_smul_one, ← MvPolynomial.C_eq_smul_one]
        | add q1 q2 h1 h2 =>
          simp only [map_add, mul_add] at h1 h2 ⊢
          rw [h1, h2, TensorProduct.tmul_add]
        | mul_X q j hq =>
          simp only [map_mul, MvPolynomial.aeval_X, Fin.addCases_right, ← mul_assoc] at hq ⊢
          rw [hq]
          simp [Algebra.TensorProduct.tmul_mul_tmul]
      | add p1 p2 h1 h2 =>
        rw [TensorProduct.add_tmul, map_add, map_add, h1, h2]
      | mul_X p i hp =>
        have h1 : (p * MvPolynomial.X i) ⊗ₜ[ℂ] q =
            (p ⊗ₜ[ℂ] q) * (MvPolynomial.X i ⊗ₜ[ℂ] (1 : Poly k₂)) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        rw [h1, map_mul, map_mul, hp]
        simp [Algebra.TensorProduct.lift_tmul, Fin.addCases_left])

/-- Product `PolyCover` for the fiber product `Z₁ ×_{Spec ℂ} Z₂`. -/
private def PolyCover.prod {Z₁ Z₂ : Scheme.{0}} {s₁ : Z₁ ⟶ specC} {s₂ : Z₂ ⟶ specC} {k₁ k₂ : ℕ}
    (C₁ : PolyCover Z₁ s₁ k₁) (C₂ : PolyCover Z₂ s₂ k₂) :
    PolyCover (pullback s₁ s₂) (pullback.fst s₁ s₂ ≫ s₁) (k₁ + k₂) :=
  let f1 := CommRingCat.ofHom (algebraMap ℂ (Poly k₁))
  let f2 := CommRingCat.ofHom (algebraMap ℂ (Poly k₂))
  let eSpec :
      Spec (CommRingCat.of (Poly (k₁ + k₂))) ≅
        pullback (Spec.map f1) (Spec.map f2) :=
    Scheme.Spec.mapIso (polyTensorEquiv k₁ k₂).toRingEquiv.toCommRingCatIso.op ≪≫
      (pullbackSpecIso ℂ (Poly k₁) (Poly k₂)).symm
  let pmap (ij : C₁.ι × C₂.ι) :=
    pullback.map (Spec.map f1) (Spec.map f2) s₁ s₂ (C₁.chart ij.1) (C₂.chart ij.2) (𝟙 specC)
      (by rw [Category.comp_id, C₁.hcomp]) (by rw [Category.comp_id, C₂.hcomp])
  let chartProd (ij : C₁.ι × C₂.ι) :
      Spec (CommRingCat.of (Poly (k₁ + k₂))) ⟶ pullback s₁ s₂ :=
    eSpec.hom ≫ pmap ij
  have hopen : ∀ ij, IsOpenImmersion (chartProd ij) := fun ij => by
    have _ := C₁.openImm ij.1
    have _ := C₂.openImm ij.2
    have _ : IsOpenImmersion (pmap ij) := inferInstance
    exact IsOpenImmersion.comp eSpec.hom (pmap ij)
  let ptP : specC ⟶ pullback s₁ s₂ :=
    pullback.lift C₁.pt C₂.pt (by rw [C₁.hpt_s, C₂.hpt_s])
  have hmem_of : ∀ (x : ↥(pullback s₁ s₂)) (i : C₁.ι) (j : C₂.ι),
      (pullback.fst s₁ s₂).base x ∈ Set.range (C₁.chart i).base →
      (pullback.snd s₁ s₂).base x ∈ Set.range (C₂.chart j).base →
      ∃ y : ↥(Spec (CommRingCat.of (Poly (k₁ + k₂)))), (chartProd (i, j)).base y = x := by
    intro x i j hi hj
    have hr : x ∈ Set.range (pmap (i, j)).base := by
      rw [Scheme.Pullback.range_map]
      exact ⟨hi, hj⟩
    obtain ⟨z, hz⟩ := hr
    refine ⟨eSpec.inv.base z, ?_⟩
    change (eSpec.inv ≫ eSpec.hom ≫ pmap (i, j)).base z = x
    rw [Iso.inv_hom_id_assoc]
    exact hz
  { ι := C₁.ι × C₂.ι
    nonempty := @instNonemptyProd _ _ C₁.nonempty C₂.nonempty
    chart := chartProd
    openImm := hopen
    hcov := fun x => by
      obtain ⟨i, hi⟩ := C₁.hcov ((pullback.fst s₁ s₂).base x)
      obtain ⟨j, hj⟩ := C₂.hcov ((pullback.snd s₁ s₂).base x)
      exact ⟨(i, j), hmem_of x i j hi hj⟩
    hcomp := fun ij => by
      change eSpec.hom ≫ pmap ij ≫ pullback.fst s₁ s₂ ≫ s₁ = _
      rw [← Category.assoc (pmap ij), pullback.lift_fst, Category.assoc, C₁.hcomp]
      change Spec.map (polyTensorEquiv k₁ k₂).toRingEquiv.toCommRingCatIso.hom ≫
        (pullbackSpecIso ℂ (Poly k₁) (Poly k₂)).inv ≫
        pullback.fst (Spec.map f1) (Spec.map f2) ≫ Spec.map f1 = _
      rw [← Category.assoc (pullbackSpecIso _ _ _).inv, pullbackSpecIso_inv_fst,
        ← Spec.map_comp, ← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro c
      change (polyTensorEquiv k₁ k₂)
        ((Algebra.TensorProduct.includeLeft : Poly k₁ →ₐ[ℂ] Poly k₁ ⊗[ℂ] Poly k₂)
          (algebraMap ℂ (Poly k₁) c)) = algebraMap ℂ _ c
      rw [AlgHom.commutes, AlgEquiv.commutes]
    pt := ptP
    hpt_s := by rw [← Category.assoc, pullback.lift_fst, C₁.hpt_s]
    hpt_in := fun ij => by
      have h1 : (pullback.fst s₁ s₂).base (ptP.base default) ∈
          Set.range (C₁.chart ij.1).base := by
        change (ptP ≫ pullback.fst s₁ s₂).base default ∈ _
        rw [pullback.lift_fst]; exact C₁.hpt_in ij.1
      have h2 : (pullback.snd s₁ s₂).base (ptP.base default) ∈
          Set.range (C₂.chart ij.2).base := by
        change (ptP ≫ pullback.snd s₁ s₂).base default ∈ _
        rw [pullback.lift_snd]; exact C₂.hpt_in ij.2
      exact hmem_of (ptP.base default) ij.1 ij.2 h1 h2 }

/-- `PolyCover` for `Proj (homGr (k + 1))`. -/
private def chartPoly {k : ℕ} (i : Fin (k + 1)) :
    Spec (CommRingCat.of (Poly k)) ⟶ Proj (homGr (k + 1)) :=
  Spec.map (CommRingCat.ofHom (awayPolyEquiv i).symm.toRingHom) ≫
    Proj.awayι (homGr (k + 1)) (MvPolynomial.X i) (awayPoly_X_mem i) (by omega)

private instance isOpenImmersion_chartPoly {k : ℕ} (i : Fin (k + 1)) :
    IsOpenImmersion (chartPoly i) := by
  have _ : IsIso (Spec.map (CommRingCat.ofHom (awayPolyEquiv i).symm.toRingHom)) :=
    (Scheme.Spec.mapIso (awayPolyEquiv i).symm.toRingEquiv.toCommRingCatIso.op).isIso_hom
  have _ : IsOpenImmersion
      (Proj.awayι (homGr (k + 1)) (MvPolynomial.X i) (awayPoly_X_mem i) (by omega)) :=
    @Proj.instIsOpenImmersionAwayι (Submodule ℂ (Poly (k + 1))) (Poly (k + 1)) _ _ _
      (homGr (k + 1)) (gradedRingPoly (k + 1)) _ _ (awayPoly_X_mem i) (by omega)
  exact IsOpenImmersion.comp _ _

private lemma chartPoly_comp {k : ℕ} (i : Fin (k + 1)) :
    chartPoly i ≫ (Proj.toSpecZero (homGr (k + 1)) ≫ Spec.map (zeroIsoPoly (k + 1)).hom) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (Poly k))) := by
  unfold chartPoly
  rw [Category.assoc]
  have haw := @Proj.awayι_toSpecZero (Submodule ℂ (Poly (k + 1))) (Poly (k + 1)) _ _ _
    (homGr (k + 1)) (gradedRingPoly (k + 1)) _ _ (awayPoly_X_mem i) (by omega)
  rw [← Category.assoc (Proj.awayι _ _ _ _), haw, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  change (awayPolyEquiv i).symm
      (@algebraMap ℂ _ _ _ (instAlgebraAwayPoly (k + 1) (MvPolynomial.X i)) c) =
    algebraMap ℂ (Poly k) c
  exact (awayPolyEquiv i).symm.commutes c

private lemma proj_poly_cover {k : ℕ} (x : Proj (homGr (k + 1))) :
    ∃ i : Fin (k + 1), x ∈ (chartPoly i).opensRange := by
  have hsp : (HomogeneousIdeal.irrelevant (homGr (k + 1))).toIdeal ≤
      Ideal.span (Set.range (MvPolynomial.X : Fin (k + 1) → Poly (k + 1))) := by
    intro p hp
    have h0 : MvPolynomial.coeff 0 p = 0 := by
      have hdec : GradedRing.proj (homGr (k + 1)) 0 p = 0 :=
        (HomogeneousIdeal.mem_irrelevant_iff _ _).mp hp
      have hsum : p = ∑ i ∈ (DirectSum.decompose (homGr (k + 1)) p).support,
          ((DirectSum.decompose (homGr (k + 1)) p i : homGr (k + 1) i) : Poly (k + 1)) :=
        (DirectSum.sum_support_decompose (homGr (k + 1)) p).symm
      rw [hsum, MvPolynomial.coeff_sum]
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : i = 0
      · subst hi
        have : ((DirectSum.decompose (homGr (k + 1)) p 0 : homGr (k + 1) 0) : Poly (k + 1)) = 0 :=
          hdec
        rw [this, MvPolynomial.coeff_zero]
      · by_contra hne
        have hw : Finsupp.weight (1 : Fin (k + 1) → ℕ) (0 : Fin (k + 1) →₀ ℕ) = i :=
          (DirectSum.decompose (homGr (k + 1)) p i).2 hne
        rw [map_zero] at hw
        exact hi hw.symm
    rw [MvPolynomial.as_sum p]
    refine Ideal.sum_mem _ fun d _ => ?_
    by_cases hd0 : d = 0
    · subst hd0; simp [h0]
    · obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
        by_contra hall
        exact hd0 (Finsupp.ext fun j => not_not.mp fun hj => hall ⟨j, hj⟩)
      rw [MvPolynomial.monomial_eq, Finsupp.prod]
      have hmem : i ∈ d.support := Finsupp.mem_support_iff.mpr hi
      rw [← Finset.mul_prod_erase _ _ hmem,
        ← Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hi), pow_succ']
      have hX : MvPolynomial.X i ∈
          Ideal.span (Set.range (MvPolynomial.X : Fin (k + 1) → Poly (k + 1))) :=
        Ideal.subset_span ⟨i, rfl⟩
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hX))
  by_contra h
  apply x.not_irrelevant_le
  refine hsp.trans (Ideal.span_le.mpr ?_)
  rintro _ ⟨i, rfl⟩
  by_contra hni
  apply h
  refine ⟨i, ?_⟩
  have _ : IsIso (Spec.map (CommRingCat.ofHom (awayPolyEquiv i).symm.toRingHom)) :=
    (Scheme.Spec.mapIso (awayPolyEquiv i).symm.toRingEquiv.toCommRingCatIso.op).isIso_hom
  have hr : (chartPoly i).opensRange = Proj.basicOpen (homGr (k + 1)) (MvPolynomial.X i) := by
    change (Spec.map _ ≫ Proj.awayι _ _ _ _).opensRange = _
    rw [Scheme.Hom.opensRange_comp_of_isIso]
    exact @Proj.opensRange_awayι (Submodule ℂ (Poly (k + 1))) (Poly (k + 1)) _ _ _
      (homGr (k + 1)) (gradedRingPoly (k + 1)) _ _ (awayPoly_X_mem i) (by omega)
  rw [hr]
  exact hni

/-- Helper: `awayι f` applied to `q : Spec (Away 𝒜 f)` lies in `D_+(g)` iff `g/f ∉ q`. -/
private lemma awayι_mem_basicOpen_of_not_mem {σ A : Type} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] {f g : A}
    (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1)
    (q : PrimeSpectrum (HomogeneousLocalization.Away 𝒜 f))
    (h : HomogeneousLocalization.Away.mk 𝒜 hf 1 g (by simpa only [smul_eq_mul, mul_one] using hg) ∉
      q.asIdeal) :
    (Proj.awayι 𝒜 f hf (by omega)).base q ∈ Proj.basicOpen 𝒜 g := by
  have hpre : q ∈ Proj.awayι 𝒜 f hf (by omega) ⁻¹ᵁ Proj.basicOpen 𝒜 g ↔
      q ∈ PrimeSpectrum.basicOpen (HomogeneousLocalization.Away.isLocalizationElem hf hg) := by
    rw [Proj.awayι_preimage_basicOpen 𝒜 hf (by omega) hg (by omega)]
    rfl
  refine hpre.mpr ?_
  have helem : HomogeneousLocalization.Away.isLocalizationElem hf hg =
      HomogeneousLocalization.Away.mk 𝒜 hf 1 g (by simpa only [smul_eq_mul, mul_one] using hg) := by
    apply HomogeneousLocalization.val_injective
    simp [HomogeneousLocalization.Away.isLocalizationElem, HomogeneousLocalization.Away.val_mk]
  rw [helem]
  exact h

/-- A `ℂ`-point `[1 : ⋯ : 1]` of `Proj (homGr (k + 1))` lying in every `chartPoly i`. -/
private lemma chartPoly_ptOne_mem {k : ℕ} (i : Fin (k + 1)) :
    let pt := Spec.map (CommRingCat.ofHom
      (MvPolynomial.aeval (fun _ : Fin k => (1 : ℂ)) : Poly k →ₐ[ℂ] ℂ).toRingHom) ≫
      chartPoly (0 : Fin (k + 1))
    pt.base default ∈ Set.range (chartPoly i).base := by
  intro pt
  have _ : IsIso (Spec.map (CommRingCat.ofHom (awayPolyEquiv i).symm.toRingHom)) :=
    (Scheme.Spec.mapIso (awayPolyEquiv i).symm.toRingEquiv.toCommRingCatIso.op).isIso_hom
  have hr : Set.range (chartPoly i).base =
      (Proj.basicOpen (homGr (k + 1)) (MvPolynomial.X i) : Set (Proj (homGr (k + 1)))) := by
    have h1 : (chartPoly i).opensRange = Proj.basicOpen (homGr (k + 1)) (MvPolynomial.X i) := by
      change (Spec.map _ ≫ Proj.awayι _ _ _ _).opensRange = _
      rw [Scheme.Hom.opensRange_comp_of_isIso]
      exact @Proj.opensRange_awayι (Submodule ℂ (Poly (k + 1))) (Poly (k + 1)) _ _ _
        (homGr (k + 1)) (gradedRingPoly (k + 1)) _ _ (awayPoly_X_mem i) (by omega)
    exact congrArg SetLike.coe h1
  by_cases hi : i = 0
  · subst hi; exact ⟨_, rfl⟩
  · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hi
    rw [hr]
    let ev1 : Poly k →ₐ[ℂ] ℂ := MvPolynomial.aeval (fun _ => (1 : ℂ))
    let q : PrimeSpectrum (HomogeneousLocalization.Away (homGr (k + 1)) (MvPolynomial.X 0)) :=
      (Spec.map (CommRingCat.ofHom
        (ev1.toRingHom.comp (awayPolyEquiv (0 : Fin (k + 1))).symm.toRingHom))).base default
    have hpt_eq : pt = Spec.map (CommRingCat.ofHom
        (ev1.toRingHom.comp (awayPolyEquiv (0 : Fin (k + 1))).symm.toRingHom)) ≫
        Proj.awayι (homGr (k + 1)) (MvPolynomial.X 0) (awayPoly_X_mem 0) (by omega) := by
      dsimp only [pt, chartPoly, ev1]
      rw [← Category.assoc, ← Spec.map_comp]; rfl
    rw [hpt_eq]
    change (Proj.awayι (homGr (k + 1)) (MvPolynomial.X 0) (awayPoly_X_mem 0) (by omega)).base q ∈ _
    refine awayι_mem_basicOpen_of_not_mem (homGr (k + 1)) (awayPoly_X_mem 0)
      (awayPoly_X_mem _) q ?_
    intro hmem
    have h0 : ev1 ((awayPolyEquiv (0 : Fin (k + 1))).symm
        (mkP 0 1 (MvPolynomial.X ((0 : Fin (k + 1)).succAbove r)) (awayPoly_X_mem _))) = 0 := hmem
    have hX : (awayPolyEquiv (0 : Fin (k + 1))).symm
        (mkP 0 1 (MvPolynomial.X ((0 : Fin (k + 1)).succAbove r)) (awayPoly_X_mem _)) =
        MvPolynomial.X r := by
      apply (awayPolyEquiv (0 : Fin (k + 1))).injective
      rw [AlgEquiv.apply_symm_apply]
      change mkP 0 1 _ _ = awayPolyHom 0 (MvPolynomial.X r)
      rw [awayPolyHom, MvPolynomial.aeval_X]
    rw [hX] at h0
    simp [ev1] at h0

private def polyCoverProj (k : ℕ) :
    PolyCover (Proj (homGr (k + 1)))
      (Proj.toSpecZero (homGr (k + 1)) ≫ Spec.map (zeroIsoPoly (k + 1)).hom) k where
  ι := Fin (k + 1)
  chart := chartPoly
  hcov := proj_poly_cover
  hcomp := chartPoly_comp
  pt := Spec.map (CommRingCat.ofHom
    (MvPolynomial.aeval (fun _ : Fin k => (1 : ℂ)) : Poly k →ₐ[ℂ] ℂ).toRingHom) ≫
    chartPoly 0
  hpt_s := by
    rw [Category.assoc, chartPoly_comp, ← Spec.map_comp]
    have : CommRingCat.ofHom (algebraMap ℂ (Poly k)) ≫
        CommRingCat.ofHom
          (MvPolynomial.aeval (fun _ : Fin k => (1 : ℂ)) : Poly k →ₐ[ℂ] ℂ).toRingHom =
        𝟙 (CommRingCat.of ℂ) := by
      apply CommRingCat.hom_ext; apply RingHom.ext; intro c
      exact (MvPolynomial.aeval (fun _ : Fin k => (1 : ℂ)) : Poly k →ₐ[ℂ] ℂ).commutes c
    rw [this, Spec.map_id]
  hpt_in := chartPoly_ptOne_mem

private def polyCoverP1 : PolyCover P1 sP1 1 := polyCoverProj 1
private def polyCoverP2 : PolyCover P2 sP2 2 := polyCoverProj 2

private instance isOpenImmersion_chartSIso (i : Fin 4) : IsOpenImmersion (chartSIso i) := by
  fin_cases i
  · have _ : IsIso (Spec.map (CommRingCat.ofHom chartA.symm.toRingHom)) :=
      (Scheme.Spec.mapIso chartA.symm.toRingEquiv.toCommRingCatIso.op).isIso_hom
    exact IsOpenImmersion.comp _ _
  · have _ : IsIso (Spec.map (CommRingCat.ofHom chartD.symm.toRingHom)) :=
      (Scheme.Spec.mapIso chartD.symm.toRingEquiv.toCommRingCatIso.op).isIso_hom
    exact IsOpenImmersion.comp _ _
  · have _ : IsIso (Spec.map (CommRingCat.ofHom chartC.symm.toRingHom)) :=
      (Scheme.Spec.mapIso chartC.symm.toRingEquiv.toCommRingCatIso.op).isIso_hom
    exact IsOpenImmersion.comp _ _
  · have _ : IsIso (Spec.map (CommRingCat.ofHom chartE.symm.toRingHom)) :=
      (Scheme.Spec.mapIso chartE.symm.toRingEquiv.toCommRingCatIso.op).isIso_hom
    exact IsOpenImmersion.comp _ _

private lemma chartSIso_opensRange (i : Fin 4) :
    (chartSIso i).opensRange =
      Proj.basicOpen gradingAS (![aS, dS, cS, eS] i) := by
  fin_cases i
  · have _ : IsIso (Spec.map (CommRingCat.ofHom chartA.symm.toRingHom)) :=
      (Scheme.Spec.mapIso chartA.symm.toRingEquiv.toCommRingCatIso.op).isIso_hom
    change (Spec.map _ ≫ Proj.awayι _ _ _ _).opensRange = _
    rw [Scheme.Hom.opensRange_comp_of_isIso, Proj.opensRange_awayι]; rfl
  · have _ : IsIso (Spec.map (CommRingCat.ofHom chartD.symm.toRingHom)) :=
      (Scheme.Spec.mapIso chartD.symm.toRingEquiv.toCommRingCatIso.op).isIso_hom
    change (Spec.map _ ≫ Proj.awayι _ _ _ _).opensRange = _
    rw [Scheme.Hom.opensRange_comp_of_isIso, Proj.opensRange_awayι]; rfl
  · have _ : IsIso (Spec.map (CommRingCat.ofHom chartC.symm.toRingHom)) :=
      (Scheme.Spec.mapIso chartC.symm.toRingEquiv.toCommRingCatIso.op).isIso_hom
    change (Spec.map _ ≫ Proj.awayι _ _ _ _).opensRange = _
    rw [Scheme.Hom.opensRange_comp_of_isIso, Proj.opensRange_awayι]; rfl
  · have _ : IsIso (Spec.map (CommRingCat.ofHom chartE.symm.toRingHom)) :=
      (Scheme.Spec.mapIso chartE.symm.toRingEquiv.toCommRingCatIso.op).isIso_hom
    change (Spec.map _ ≫ Proj.awayι _ _ _ _).opensRange = _
    rw [Scheme.Hom.opensRange_comp_of_isIso, Proj.opensRange_awayι]; rfl

private lemma chartSIso_comp (i : Fin 4) :
    chartSIso i ≫ sS = Spec.map (CommRingCat.ofHom (algebraMap ℂ (Poly 2))) := by
  have helper : ∀ {f : AS} (hf : f ∈ gradingAS 1)
      (e : Poly 2 ≃ₐ[ℂ] HomogeneousLocalization.Away gradingAS f),
      Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫
        Proj.awayι gradingAS f hf (by omega) ≫ sS =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (Poly 2))) := by
    intro f hf e
    unfold sS
    rw [← Category.assoc (Proj.awayι _ _ _ _), Proj.awayι_toSpecZero,
      ← Spec.map_comp, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro c
    change e.symm (@algebraMap ℂ _ _ _ (instAlgebraAwayAS f) c) = algebraMap ℂ (Poly 2) c
    exact e.symm.commutes c
  fin_cases i
  · exact (Category.assoc _ _ _).trans (helper aS_deg chartA)
  · exact (Category.assoc _ _ _).trans (helper dS_deg chartD)
  · exact (Category.assoc _ _ _).trans (helper cS_deg chartC)
  · exact (Category.assoc _ _ _).trans (helper eS_deg chartE)

private lemma chartA_eval_gen_one (g : AS) (hg : g ∈ gradingAS 1)
    (hrel : g = aS ∨ g = dS ∨ g = cS ∨ g = eS) :
    (MvPolynomial.aeval ![1, 1] : Poly 2 →ₐ[ℂ] ℂ)
      (chartA.symm (mkAS aS_deg 1 g hg)) = 1 := by
  let ev1 : Poly 2 →ₐ[ℂ] ℂ := MvPolynomial.aeval ![1, 1]
  have hb : chartA (MvPolynomial.X 0) = mkAS aS_deg 1 bS bS_deg := by
    change MvPolynomial.aeval _ (MvPolynomial.X 0) = _; simp
  have hc : chartA (MvPolynomial.X 1) = mkAS aS_deg 1 cS cS_deg := by
    change MvPolynomial.aeval _ (MvPolynomial.X 1) = _; simp
  have hbs : chartA.symm (mkAS aS_deg 1 bS bS_deg) = MvPolynomial.X 0 := by
    rw [← hb, AlgEquiv.symm_apply_apply]
  have hcs : chartA.symm (mkAS aS_deg 1 cS cS_deg) = MvPolynomial.X 1 := by
    rw [← hc, AlgEquiv.symm_apply_apply]
  rcases hrel with rfl | rfl | rfl | rfl
  · rw [mkAS_div_self, map_one, map_one]
  · have hd : mkAS aS_deg 1 dS dS_deg = mkAS aS_deg 1 bS bS_deg * mkAS aS_deg 1 bS bS_deg := by
      rw [← one_mul (mkAS aS_deg 1 dS dS_deg), ← mkAS_div_self aS_deg]
      exact mkAS_mul_eq aS_deg aS_deg dS_deg bS_deg bS_deg (by rw [rel_ad, sq])
    rw [hd, map_mul, hbs, map_mul]; simp
  · rw [hcs]; simp
  · have he : mkAS aS_deg 1 eS eS_deg = mkAS aS_deg 1 bS bS_deg * mkAS aS_deg 1 cS cS_deg := by
      rw [← one_mul (mkAS aS_deg 1 eS eS_deg), ← mkAS_div_self aS_deg]
      exact mkAS_mul_eq aS_deg aS_deg eS_deg bS_deg cS_deg rel_ae
    rw [he, map_mul, hbs, hcs, map_mul]; simp

private def polyCoverS : PolyCover S sS 2 where
  ι := Fin 4
  chart := chartSIso
  hcov := fun x => by
    rcases S_cover x with h | h | h | h
    · exact ⟨0, by rw [chartSIso_opensRange 0]; exact h⟩
    · exact ⟨1, by rw [chartSIso_opensRange 1]; exact h⟩
    · exact ⟨2, by rw [chartSIso_opensRange 2]; exact h⟩
    · exact ⟨3, by rw [chartSIso_opensRange 3]; exact h⟩
  hcomp := chartSIso_comp
  pt := ptOneS
  hpt_s := by
    dsimp only [ptOneS]
    rw [Category.assoc, chartSIso_comp 0, ← Spec.map_comp]
    have : CommRingCat.ofHom (algebraMap ℂ (Poly 2)) ≫
        CommRingCat.ofHom (MvPolynomial.aeval ![1, 1] : Poly 2 →ₐ[ℂ] ℂ).toRingHom =
        𝟙 (CommRingCat.of ℂ) := by
      apply CommRingCat.hom_ext; apply RingHom.ext; intro c
      exact (MvPolynomial.aeval ![1, 1] : Poly 2 →ₐ[ℂ] ℂ).commutes c
    rw [this, Spec.map_id]
  hpt_in := fun i => by
    change ptOneS.base default ∈ ((chartSIso i).opensRange : Set S)
    rw [chartSIso_opensRange i]
    let ev1 : Poly 2 →ₐ[ℂ] ℂ := MvPolynomial.aeval ![1, 1]
    let q : PrimeSpectrum (HomogeneousLocalization.Away gradingAS aS) :=
      (Spec.map (CommRingCat.ofHom (ev1.toRingHom.comp chartA.symm.toRingHom))).base default
    have hpt_eq : ptOneS =
        Spec.map (CommRingCat.ofHom (ev1.toRingHom.comp chartA.symm.toRingHom)) ≫
          Proj.awayι gradingAS aS aS_deg (by omega) := by
      dsimp only [ptOneS, chartSIso, ev1]
      rw [← Category.assoc, ← Spec.map_comp]; rfl
    rw [hpt_eq]
    change (Proj.awayι gradingAS aS aS_deg (by omega)).base q ∈ _
    have hdeg : ![aS, dS, cS, eS] i ∈ gradingAS 1 := by
      fin_cases i
      · exact aS_deg
      · exact dS_deg
      · exact cS_deg
      · exact eS_deg
    refine awayι_mem_basicOpen_of_not_mem gradingAS aS_deg hdeg q ?_
    intro hmem
    have h0 : ev1 (chartA.symm (mkAS aS_deg 1 (![aS, dS, cS, eS] i) hdeg)) = 0 := hmem
    have h1 : ev1 (chartA.symm (mkAS aS_deg 1 (![aS, dS, cS, eS] i) hdeg)) = 1 :=
      chartA_eval_gen_one _ hdeg (by fin_cases i <;> simp)
    exact one_ne_zero (h1.symm.trans h0)

/-- The product schemes: `X = S × S` (dim 4), `Y = ℙ² × ℙ²` (dim 4), `W = S × ℙ¹` (dim 3),
`Q = ℙ¹ × ℙ¹` (dim 2). -/
private abbrev X_sch : Scheme.{0} := pullback sS sS
private abbrev Y_sch : Scheme.{0} := pullback sP2 sP2
private abbrev W_sch : Scheme.{0} := pullback sS sP1
private abbrev Q_sch : Scheme.{0} := pullback sP1 sP1

private abbrev sX_sch : X_sch ⟶ specC := pullback.fst sS sS ≫ sS
private abbrev sY_sch : Y_sch ⟶ specC := pullback.fst sP2 sP2 ≫ sP2
private abbrev sW_sch : W_sch ⟶ specC := pullback.fst sS sP1 ≫ sS
private abbrev sQ_sch : Q_sch ⟶ specC := pullback.fst sP1 sP1 ≫ sP1

private def polyCoverX : PolyCover X_sch sX_sch 4 := polyCoverS.prod polyCoverS
private def polyCoverY : PolyCover Y_sch sY_sch 4 := polyCoverP2.prod polyCoverP2
private def polyCoverW : PolyCover W_sch sW_sch 3 := polyCoverS.prod polyCoverP1
private def polyCoverQ : PolyCover Q_sch sQ_sch 2 := polyCoverP1.prod polyCoverP1

private instance : IsIntegral X_sch := polyCoverX.isIntegral
private instance : IsIntegral Y_sch := polyCoverY.isIntegral
private instance : IsIntegral W_sch := polyCoverW.isIntegral
private instance : IsIntegral Q_sch := polyCoverQ.isIntegral
private instance : IsIntegral S := polyCoverS.isIntegral
private instance : IsIntegral P1 := polyCoverP1.isIntegral
private instance : IsIntegral P2 := polyCoverP2.isIntegral

private instance : IsLocallyNoetherian X_sch := polyCoverX.locallyNoetherian
private instance : IsLocallyNoetherian Y_sch := polyCoverY.locallyNoetherian
private instance : IsLocallyNoetherian W_sch := polyCoverW.locallyNoetherian
private instance : IsLocallyNoetherian Q_sch := polyCoverQ.locallyNoetherian
private instance : IsLocallyNoetherian S := polyCoverS.locallyNoetherian
private instance : IsLocallyNoetherian P1 := polyCoverP1.locallyNoetherian
private instance : IsLocallyNoetherian P2 := polyCoverP2.locallyNoetherian

private instance : SmoothOfRelativeDimension 4 sX_sch := polyCoverX.smooth
private instance : SmoothOfRelativeDimension 4 sY_sch := polyCoverY.smooth
private instance : Smooth sY_sch := SmoothOfRelativeDimension.smooth 4 sY_sch
private instance : SmoothOfRelativeDimension 3 sW_sch := polyCoverW.smooth
private instance : SmoothOfRelativeDimension 2 sQ_sch := polyCoverQ.smooth

private instance : IsProper sX_sch := inferInstance
private instance : IsProper sY_sch := inferInstance

private lemma dim_X_sch : topologicalKrullDim X_sch = (4 : WithBot ℕ∞) := polyCoverX.dim
private lemma dim_W_sch : topologicalKrullDim W_sch = (3 : WithBot ℕ∞) := polyCoverW.dim
private lemma dim_Q_sch : topologicalKrullDim Q_sch = (2 : WithBot ℕ∞) := polyCoverQ.dim

/-! ### Part 6: `ord` on polynomial charts, plus `ιE`, `ιL`, `ιH` and `bl : S ⟶ P2` -/

private lemma scheme_ord_inv {Z : Scheme.{0}} [IsIntegral Z] [IsLocallyNoetherian Z]
    {r : Z.functionField} (hr : r ≠ 0) (z : Z) :
    Z.ord r⁻¹ z = -Z.ord r z := by
  have h1 : Z.ord (1 : Z.functionField) z = 0 := by
    have hmul := Scheme.ord_mul (X := Z) (x := z) (f := 1) (g := 1) one_ne_zero one_ne_zero
    rw [one_mul] at hmul
    omega
  have hmul := Scheme.ord_mul (X := Z) (x := z) (f := r) (g := r⁻¹) hr (inv_ne_zero hr)
  rw [mul_inv_cancel₀ hr, h1] at hmul
  omega

private lemma prime_X_poly {k : ℕ} (j : Fin k) : Prime (MvPolynomial.X j : Poly k) := by
  rw [← Ideal.span_singleton_prime (MvPolynomial.X_ne_zero j)]
  let ev0 : Poly k →+* MvPolynomial {i : Fin k // i ≠ j} ℂ :=
    (MvPolynomial.aeval fun i : Fin k =>
      if h : i = j then (0 : MvPolynomial {i : Fin k // i ≠ j} ℂ)
      else MvPolynomial.X ⟨i, h⟩).toRingHom
  have hker : RingHom.ker ev0 = Ideal.span {MvPolynomial.X j} := by
    refine le_antisymm ?_ ?_
    · intro p hp
      rw [RingHom.mem_ker] at hp
      rw [MvPolynomial.as_sum p]
      refine Ideal.sum_mem _ fun d _ => ?_
      by_cases hdj : d j = 0
      · have hcoeff : MvPolynomial.coeff d p = 0 := by
          let d' : {i : Fin k // i ≠ j} →₀ ℕ :=
            d.comapDomain Subtype.val Subtype.val_injective.injOn
          have hc := congrArg (MvPolynomial.coeff d') hp
          rw [MvPolynomial.coeff_zero, MvPolynomial.as_sum p, map_sum, MvPolynomial.coeff_sum] at hc
          have hsingle : ∑ e ∈ p.support,
            MvPolynomial.coeff d' (ev0 (MvPolynomial.monomial e (MvPolynomial.coeff e p))) =
              MvPolynomial.coeff d p := by
            rw [Finset.sum_eq_single d]
            · rw [MvPolynomial.monomial_eq, map_mul]
              have hC : ev0 (MvPolynomial.C (MvPolynomial.coeff d p)) =
                  MvPolynomial.C (MvPolynomial.coeff d p) := by
                change (MvPolynomial.aeval _) (MvPolynomial.C _) = _
                exact MvPolynomial.aeval_C _ _
              rw [hC, MvPolynomial.coeff_C_mul]
              have hprod : ev0 (d.prod fun i n => MvPolynomial.X i ^ n) =
                  MvPolynomial.monomial d' 1 := by
                rw [Finsupp.prod, map_prod, MvPolynomial.monomial_eq, map_one, one_mul,
                  Finsupp.prod]
                refine Finset.prod_bij (fun i hi => ⟨i, fun hij => by
                  subst hij; exact (Finsupp.mem_support_iff.mp hi) hdj⟩) ?_ ?_ ?_ ?_
                · intro i hi
                  rw [Finsupp.mem_support_iff] at hi ⊢
                  simpa [d'] using hi
                · intro a _ b _ hab
                  exact congrArg Subtype.val hab
                · rintro ⟨i, hij⟩ hi
                  rw [Finsupp.mem_support_iff] at hi
                  exact ⟨i, Finsupp.mem_support_iff.mpr (by simpa [d'] using hi), rfl⟩
                · intro i hi
                  have hij : i ≠ j := fun h => by subst h; exact (Finsupp.mem_support_iff.mp hi) hdj
                  rw [map_pow]
                  change (MvPolynomial.aeval _ (MvPolynomial.X i)) ^ d i = _
                  simp [hij, d']
              rw [hprod, MvPolynomial.coeff_monomial, if_pos rfl, mul_one]
            · intro e _ hed
              rw [MvPolynomial.monomial_eq, map_mul]
              have hC : ev0 (MvPolynomial.C (MvPolynomial.coeff e p)) =
                  MvPolynomial.C (MvPolynomial.coeff e p) := MvPolynomial.aeval_C _ _
              rw [hC, MvPolynomial.coeff_C_mul]
              by_cases hej : e j = 0
              · let e' : {i : Fin k // i ≠ j} →₀ ℕ :=
                  e.comapDomain Subtype.val Subtype.val_injective.injOn
                have hprod : ev0 (e.prod fun i n => MvPolynomial.X i ^ n) =
                    MvPolynomial.monomial e' 1 := by
                  rw [Finsupp.prod, map_prod, MvPolynomial.monomial_eq, map_one, one_mul,
                    Finsupp.prod]
                  refine Finset.prod_bij (fun i hi => ⟨i, fun hij => by
                    subst hij; exact (Finsupp.mem_support_iff.mp hi) hej⟩) ?_ ?_ ?_ ?_
                  · intro i hi
                    rw [Finsupp.mem_support_iff] at hi ⊢
                    simpa [e'] using hi
                  · intro a _ b _ hab; exact congrArg Subtype.val hab
                  · rintro ⟨i, hij⟩ hi
                    rw [Finsupp.mem_support_iff] at hi
                    exact ⟨i, Finsupp.mem_support_iff.mpr (by simpa [e'] using hi), rfl⟩
                  · intro i hi
                    have hij : i ≠ j :=
                      fun h => by subst h; exact (Finsupp.mem_support_iff.mp hi) hej
                    rw [map_pow]
                    change (MvPolynomial.aeval _ (MvPolynomial.X i)) ^ e i = _
                    simp [hij, e']
                have hne' : e' ≠ d' := fun h => hed (Finsupp.ext fun i => by
                  by_cases hij : i = j
                  · subst hij; rw [hej, hdj]
                  · exact congrArg (fun f => f ⟨i, hij⟩) h)
                rw [hprod, MvPolynomial.coeff_monomial, if_neg hne', mul_zero]
              · have hmem : j ∈ e.support := Finsupp.mem_support_iff.mpr hej
                rw [Finsupp.prod, map_prod, ← Finset.mul_prod_erase _ _ hmem, map_pow]
                have hj0 : ev0 (MvPolynomial.X j) = 0 := by
                  change MvPolynomial.aeval _ (MvPolynomial.X j) = 0; simp
                rw [hj0, zero_pow hej, zero_mul, MvPolynomial.coeff_zero, mul_zero]
            · intro hnot
              simp [MvPolynomial.notMem_support_iff.mp hnot]
          exact hsingle.symm.trans hc
        simp [hcoeff]
      · rw [MvPolynomial.monomial_eq, Finsupp.prod]
        have hmem : j ∈ d.support := Finsupp.mem_support_iff.mpr hdj
        rw [← Finset.mul_prod_erase _ _ hmem,
          ← Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hdj), pow_succ']
        exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _
          (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))))
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      change MvPolynomial.aeval _ (MvPolynomial.X j) = 0; simp
  rw [← hker]
  exact RingHom.ker_isPrime ev0

private lemma isMaximal_span_algebraMap_prime {R : Type} [CommRing R] [IsDomain R] {x : R}
    (p : Ideal R) [p.IsPrime] (hp : p = Ideal.span {x}) :
    IsLocalRing.maximalIdeal (Localization.AtPrime p) =
      Ideal.span {algebraMap R (Localization.AtPrime p) x} := by
  have hmap := congrArg (Ideal.map (algebraMap R (Localization.AtPrime p))) hp
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p (Localization.AtPrime p), hmap,
    Ideal.map_span, Set.image_singleton]

private lemma prime_lt_span_eq_bot
    {R : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    {x : R} (hx : Prime x) {q : Ideal R} [q.IsPrime] (hq : q < Ideal.span {x}) : q = ⊥ := by
  rw [eq_bot_iff]
  intro a ha
  by_contra ha0
  have hnu : ¬ IsUnit a := fun hu =>
    Ideal.IsPrime.ne_top ‹q.IsPrime› (Ideal.eq_top_of_isUnit_mem q ha hu)
  have hex : ∃ r : R, Irreducible r ∧ r ∈ q := by
    induction a using WfDvdMonoid.induction_on_irreducible with
    | zero => exact (ha0 rfl).elim
    | unit u hu => exact (hnu hu).elim
    | mul b c hb hc ih =>
      rcases Ideal.IsPrime.mem_or_mem ‹q.IsPrime› ha with hcq | hbq
      · exact ⟨c, hc, hcq⟩
      · exact ih hbq hb fun hbu =>
          Ideal.IsPrime.ne_top ‹q.IsPrime› (Ideal.eq_top_of_isUnit_mem q hbq hbu)
  obtain ⟨r, hr, hrq⟩ := hex
  have hxr : x ∣ r := Ideal.mem_span_singleton.mp (hq.le hrq)
  obtain ⟨u, rfl⟩ := hxr
  rcases hr.isUnit_or_isUnit rfl with hxu | hu
  · exact hx.not_isUnit hxu
  · have hxq : x ∈ q := by
      have := q.mul_mem_right ((hu.unit⁻¹ : Rˣ) : R) hrq
      simpa [mul_assoc] using this
    exact hq.ne (le_antisymm hq.le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxq)))

private lemma prime_X_coheight_one {k : ℕ} (j : Fin k) (P : Spec (CommRingCat.of (Poly k)))
    (hP : P.asIdeal = Ideal.span {MvPolynomial.X j}) :
    Order.coheight P = 1 := by
  let P' : PrimeSpectrum (Poly k) := P
  rw [← AlgebraicGeometry.idealHeight_eq_coheight (CommRingCat.of (Poly k)) P]
  change P'.asIdeal.height = 1
  rw [PrimeSpectrum.height_eq_orderHeight P']
  have hbot_lt : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (Poly k)) < P' :=
    lt_of_le_of_ne bot_le fun h => by
      have h0 : P'.asIdeal = ⊥ := (congrArg PrimeSpectrum.asIdeal h).symm
      have h1 : Ideal.span ({MvPolynomial.X j} : Set (Poly k)) = ⊥ := hP.symm.trans h0
      exact MvPolynomial.X_ne_zero j (Ideal.mem_bot.mp
        (h1 ▸ Ideal.subset_span (Set.mem_singleton _)))
  refine le_antisymm ?_ ?_
  · exact (Order.height_le_coe_iff (x := P') (n := 1)).mpr fun Q hQ => by
      have hQ' : Q.asIdeal < Ideal.span {MvPolynomial.X j} := hP ▸ hQ
      have hQbot : Q.asIdeal = ⊥ := prime_lt_span_eq_bot (prime_X_poly j) hQ'
      have hQ0 : Order.height Q ≤ (0 : ℕ) :=
        (Order.height_le_coe_iff (x := Q) (n := 0)).mpr fun R hR => by
          have : R.asIdeal < ⊥ := hQbot ▸ hR
          exact (not_lt_bot this).elim
      exact lt_of_le_of_lt hQ0 (by exact_mod_cast (Nat.zero_lt_one : 0 < 1))
  · by_contra hlt
    have h0 : Order.height P' ≤ (0 : ℕ) := by
      have h' : Order.height P' < 1 := lt_of_not_ge hlt
      cases hh : Order.height P' with
      | top => rw [hh] at h'; exact (not_top_lt h').elim
      | coe m =>
        rw [hh] at h'
        have hm : m < 1 := by exact_mod_cast h'
        have : m = 0 := by omega
        subst this; exact le_rfl
    exact not_lt_bot ((Order.height_le_coe_iff (x := P') (n := 0)).mp h0 _ hbot_lt)

/-- Key lemma: if `e : A ≃+* B` is a ring isomorphism, then
`Ring.ord A a = Ring.ord B (e a)`. -/
private lemma ring_ord_map_ringEquiv {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) (a : A) :
    Ring.ord A a = Ring.ord B (e a) := by
  unfold Ring.ord
  let I : Ideal A := Ideal.span {a}
  let J : Ideal B := Ideal.span {e a}
  have hIJ : J = I.map e.toRingHom := by
    rw [Ideal.map_span, Set.image_singleton]; rfl
  let eqQuot : (A ⧸ I) ≃+* (B ⧸ J) := Ideal.quotientEquiv I J e hIJ
  have hsmul_to : ∀ (r : A) (x : A ⧸ I), eqQuot (r • x) = e r • eqQuot x := fun r x =>
    Quotient.inductionOn' x fun y => by
      change Ideal.Quotient.mk J (e (r * y)) = e r • Ideal.Quotient.mk J (e y)
      rw [map_mul, Algebra.smul_def]; rfl
  have hsmul_inv : ∀ (s : B) (y : B ⧸ J), eqQuot.symm (s • y) = e.symm s • eqQuot.symm y :=
    fun s y => eqQuot.injective (by
      rw [eqQuot.apply_symm_apply, hsmul_to, e.apply_symm_apply, eqQuot.apply_symm_apply])
  let oIso : Submodule A (A ⧸ I) ≃o Submodule B (B ⧸ J) :=
    { toFun := fun M =>
        { carrier := eqQuot '' M
          add_mem' := by
            rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
            exact ⟨x + y, M.add_mem hx hy, map_add _ _ _⟩
          zero_mem' := ⟨0, M.zero_mem, map_zero _⟩
          smul_mem' := by
            rintro b _ ⟨x, hx, rfl⟩
            exact ⟨e.symm b • x, M.smul_mem _ hx, by rw [hsmul_to, e.apply_symm_apply]⟩ }
      invFun := fun N =>
        { carrier := eqQuot.symm '' N
          add_mem' := by
            rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
            exact ⟨x + y, N.add_mem hx hy, map_add _ _ _⟩
          zero_mem' := ⟨0, N.zero_mem, map_zero _⟩
          smul_mem' := by
            rintro a _ ⟨x, hx, rfl⟩
            exact ⟨e a • x, N.smul_mem _ hx, by rw [hsmul_inv, e.symm_apply_apply]⟩ }
      left_inv := fun M => by
        ext x
        exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hzx⟩ => (eqQuot.symm_apply_apply z ▸ hzx) ▸ hz,
          fun hx => ⟨eqQuot x, ⟨x, hx, rfl⟩, eqQuot.symm_apply_apply x⟩⟩
      right_inv := fun N => by
        ext y
        exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hzy⟩ => (eqQuot.apply_symm_apply z ▸ hzy) ▸ hz,
          fun hy => ⟨eqQuot.symm y, ⟨y, hy, rfl⟩, eqQuot.apply_symm_apply y⟩⟩
      map_rel_iff' := by
        intro M₁ M₂
        constructor
        · intro h x hx
          obtain ⟨y, hy, hyx⟩ := h ⟨x, hx, rfl⟩
          exact (eqQuot.injective hyx) ▸ hy
        · rintro h _ ⟨x, hx, rfl⟩; exact ⟨x, h hx, rfl⟩ }
  apply WithBot.coe_injective
  rw [Module.coe_length, Module.coe_length]
  exact Order.krullDim_eq_of_orderIso oIso

private lemma module_length_quot_maximal {L : Type} [CommRing L] [IsLocalRing L] :
    Module.length L (L ⧸ IsLocalRing.maximalIdeal L) = 1 := by
  let _ : Field (L ⧸ IsLocalRing.maximalIdeal L) :=
    Ideal.Quotient.field (IsLocalRing.maximalIdeal L)
  have hsimple : IsSimpleOrder (Submodule L (L ⧸ IsLocalRing.maximalIdeal L)) :=
    { exists_pair_ne := ⟨⊥, ⊤, fun h => by
        have h1 : (1 : L ⧸ IsLocalRing.maximalIdeal L) ∈ (⊥ : Submodule L _) := by
          rw [h]; trivial
        exact one_ne_zero ((Submodule.mem_bot L).mp h1)⟩
      eq_bot_or_eq_top := fun M => by
        by_cases h : M = ⊥
        · exact Or.inl h
        · right
          rw [eq_top_iff]
          obtain ⟨x, hxM, hx0⟩ : ∃ x ∈ M, x ≠ 0 := by
            by_contra hall
            apply h
            ext y
            simp only [Submodule.mem_bot]
            exact ⟨fun hy => by_contra fun hy0 => hall ⟨y, hy, hy0⟩, fun hy => hy ▸ M.zero_mem⟩
          intro y _
          obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (y * x⁻¹)
          have : r • x = y := by
            rw [Algebra.smul_def]
            change Ideal.Quotient.mk (IsLocalRing.maximalIdeal L) r * x = y
            rw [hr, inv_mul_cancel_right₀ hx0]
          rw [← this]
          exact M.smul_mem r hxM }
  have _ : IsSimpleModule L (L ⧸ IsLocalRing.maximalIdeal L) :=
    (isSimpleModule_iff L (L ⧸ IsLocalRing.maximalIdeal L)).mpr hsimple
  exact Module.length_eq_one L (L ⧸ IsLocalRing.maximalIdeal L)

/-- Universal chart `ord` evaluator: if `u : Spec (Poly k) ⟶ W` is an open immersion into an
integral locally Noetherian scheme `W`, `s : Γ(W, u.opensRange)` pulls back along `u` to `X j`,
and `r = W.germToFunctionField u.opensRange s`, then at every `P : Spec (CommRingCat.of (Poly k))`:
`W.ord r (u.base P) = if P.asIdeal = Ideal.span {X j} then 1 else 0`. -/
private lemma scheme_ord_of_chart_X {W : Scheme.{0}} [IsIntegral W] [IsLocallyNoetherian W] {k : ℕ}
    (u : Spec (CommRingCat.of (Poly k)) ⟶ W) [IsOpenImmersion u]
    (s : Γ(W, u.opensRange)) (j : Fin k)
    (hs : (Scheme.ΓSpecIso (CommRingCat.of (Poly k))).hom
      ((u.appLE u.opensRange ⊤ (fun y _ => ⟨y, rfl⟩)) s) = MvPolynomial.X j)
    (P : Spec (CommRingCat.of (Poly k))) :
    have _ : Nonempty u.opensRange := ⟨⟨u.base P, P, rfl⟩⟩
    W.ord (W.germToFunctionField u.opensRange s) (u.base P) =
      if P.asIdeal = Ideal.span {MvPolynomial.X j} then 1 else 0 := by
  have _ : Nonempty u.opensRange := ⟨⟨u.base P, P, rfl⟩⟩
  have hco_eq : Order.coheight (u.base P) = Order.coheight P :=
    AlgebraicGeometry.coheight_eq_of_isOpenImmersion u
  let P' : PrimeSpectrum (Poly k) := P
  have _ : P'.asIdeal.IsPrime := P'.isPrime
  have hmemU : u.base P ∈ u.opensRange := ⟨P, rfl⟩
  let eStalkSpec : Localization.AtPrime P'.asIdeal ≃ₐ[Poly k]
      (Spec.structureSheaf (Poly k)).presheaf.stalk P' :=
    @IsLocalization.algEquiv (Poly k) _ P'.asIdeal.primeCompl
      (Localization.AtPrime P'.asIdeal) _ _ _
      ((Spec.structureSheaf (Poly k)).presheaf.stalk P') _
      (StructureSheaf.stalkAlgebra (Poly k) P')
      (StructureSheaf.IsLocalization.to_stalk (Poly k) P')
  let eStalk : W.presheaf.stalk (u.base P) ≃+* Localization.AtPrime P'.asIdeal :=
    (asIso (u.stalkMap P)).commRingCatIsoToRingEquiv.trans eStalkSpec.symm.toRingEquiv
  have he_germ : eStalk (W.presheaf.germ u.opensRange (u.base P) hmemU s) =
      algebraMap (Poly k) (Localization.AtPrime P'.asIdeal) (MvPolynomial.X j) := by
    have hs' : u.appLE u.opensRange ⊤ (fun y _ => ⟨y, rfl⟩) s =
        (Scheme.ΓSpecIso (CommRingCat.of (Poly k))).inv (MvPolynomial.X j) := by
      rw [← hs]
      exact (ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso (CommRingCat.of (Poly k))).hom_inv_id _).symm
    have hle : (⊤ : (Spec (CommRingCat.of (Poly k))).Opens) ≤ u ⁻¹ᵁ u.opensRange :=
      fun y _ => ⟨y, rfl⟩
    have hnat : u.stalkMap P (W.presheaf.germ u.opensRange (u.base P) hmemU s) =
        (Spec (CommRingCat.of (Poly k))).presheaf.germ ⊤ P trivial
          (u.appLE u.opensRange ⊤ hle s) := by
      have h1 := u.germ_stalkMap_apply u.opensRange P hmemU s
      have h2 := (Spec (CommRingCat.of (Poly k))).presheaf.germ_res_apply
        (homOfLE hle) P trivial (u.app u.opensRange s)
      exact h1.trans h2.symm
    change eStalkSpec.symm (u.stalkMap P (W.presheaf.germ u.opensRange (u.base P) hmemU s)) = _
    rw [hnat, hs']
    have htop : (Spec (CommRingCat.of (Poly k))).presheaf.germ ⊤ P trivial
        ((Scheme.ΓSpecIso (CommRingCat.of (Poly k))).inv (MvPolynomial.X j)) =
        @algebraMap (Poly k) ((Spec.structureSheaf (Poly k)).presheaf.stalk P') _ _
          (StructureSheaf.stalkAlgebra (Poly k) P') (MvPolynomial.X j) := rfl
    rw [htop]
    exact eStalkSpec.symm.commutes (MvPolynomial.X j)
  split_ifs with hP
  · have hcoP : Order.coheight P = 1 := prime_X_coheight_one j P hP
    have hco : Order.coheight (u.base P) = 1 := hco_eq.trans hcoP
    have _ : Ring.KrullDimLE 1 (W.presheaf.stalk (u.base P)) := krullDimLE_of_coheight_le hco.le
    set g0 : W.presheaf.stalk (u.base P) :=
      W.presheaf.germ u.opensRange (u.base P) hmemU s
    have hg0_ne : g0 ≠ 0 := fun h => by
      have h0 := congrArg eStalk h
      rw [map_zero, he_germ] at h0
      have hinj : Function.Injective
          (algebraMap (Poly k) (Localization.AtPrime P'.asIdeal)) :=
        IsLocalization.injective _ P'.asIdeal.primeCompl_le_nonZeroDivisors
      exact MvPolynomial.X_ne_zero j (hinj (h0.trans (map_zero _).symm))
    have hr_eq : W.germToFunctionField u.opensRange s =
        algebraMap (W.presheaf.stalk (u.base P)) W.functionField g0 :=
      (W.algebraMap_germ_eq_germToFunctionField (U := u.opensRange) hmemU s).symm
    have hr_ne : W.germToFunctionField u.opensRange s ≠ 0 := by
      rw [hr_eq]
      exact fun h => hg0_ne (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
    rw [Scheme.ord_eq_iff hco hr_ne, hr_eq]
    change Ring.ordFrac (W.presheaf.stalk (u.base P)) (algebraMap _ _ g0) = _
    rw [Ring.ordFrac_eq_ord (R := W.presheaf.stalk (u.base P)) hg0_ne]
    have hord1 : Ring.ord (W.presheaf.stalk (u.base P)) g0 = 1 := by
      rw [ring_ord_map_ringEquiv eStalk g0, he_germ]
      rw [Ring.ord, ← isMaximal_span_algebraMap_prime P'.asIdeal hP]
      exact module_length_quot_maximal
    have hmem : g0 ∈ nonZeroDivisors (W.presheaf.stalk (u.base P)) :=
      mem_nonZeroDivisors_iff_ne_zero.mpr hg0_ne
    simp [Ring.ordMonoidWithZeroHom, hmem, hord1]
  · by_cases hco : Order.coheight (u.base P) = 1
    · have hcoP : Order.coheight P = 1 := hco_eq.symm.trans hco
      have hhtP : Order.height P' = 1 := by
        rw [← PrimeSpectrum.height_eq_orderHeight,
          AlgebraicGeometry.idealHeight_eq_coheight (CommRingCat.of (Poly k)) P, hcoP]
      have hnotmem : MvPolynomial.X j ∉ P'.asIdeal := by
        intro hmem
        apply hP
        let Q : PrimeSpectrum (Poly k) :=
          ⟨Ideal.span {MvPolynomial.X j},
            (Ideal.span_singleton_prime (MvPolynomial.X_ne_zero j)).mpr (prime_X_poly j)⟩
        have hQP : Q ≤ P' := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
        have hbotQ : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (Poly k)) < Q :=
          lt_of_le_of_ne bot_le fun h => by
            have hq0 : Ideal.span ({MvPolynomial.X j} : Set (Poly k)) = ⊥ :=
              (congrArg PrimeSpectrum.asIdeal h).symm
            exact MvPolynomial.X_ne_zero j (Ideal.mem_bot.mp
              (hq0 ▸ Ideal.subset_span (Set.mem_singleton _)))
        have hlt_eq : Q = P' := by
          by_contra hne
          have hQP' : Q < P' := lt_of_le_of_ne hQP hne
          have hQlt : Order.height Q < (1 : ℕ) :=
            (Order.height_le_coe_iff (x := P') (n := 1)).mp (by simpa using hhtP.le) Q hQP'
          have hQ0 : Order.height Q ≤ (0 : ℕ) := by
            cases hh : Order.height Q with
            | top => rw [hh] at hQlt; exact (not_top_lt hQlt).elim
            | coe m =>
              rw [hh] at hQlt
              have hm : m < 1 := by exact_mod_cast hQlt
              have : m = 0 := by omega
              subst this; exact le_rfl
          exact not_lt_bot ((Order.height_le_coe_iff (x := Q) (n := 0)).mp hQ0 _ hbotQ)
        exact (congrArg PrimeSpectrum.asIdeal hlt_eq).symm
      have _ : Ring.KrullDimLE 1 (W.presheaf.stalk (u.base P)) := krullDimLE_of_coheight_le hco.le
      set g0 : W.presheaf.stalk (u.base P) :=
        W.presheaf.germ u.opensRange (u.base P) hmemU s
      have hunit : IsUnit g0 := by
        have h1 : IsUnit (eStalk g0) := by
          rw [he_germ]
          exact IsLocalization.map_units (Localization.AtPrime P'.asIdeal)
            (⟨MvPolynomial.X j, hnotmem⟩ : P'.asIdeal.primeCompl)
        simpa using h1.map eStalk.symm.toRingHom
      have hr_eq : W.germToFunctionField u.opensRange s =
          algebraMap (W.presheaf.stalk (u.base P)) W.functionField g0 :=
        (W.algebraMap_germ_eq_germToFunctionField (U := u.opensRange) hmemU s).symm
      have hr_ne : W.germToFunctionField u.opensRange s ≠ 0 := by
        rw [hr_eq]
        exact fun h => hunit.ne_zero (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
      rw [Scheme.ord_eq_iff hco hr_ne, hr_eq]
      change Ring.ordFrac (W.presheaf.stalk (u.base P)) (algebraMap _ _ g0) = 1
      exact Ring.ordFrac_of_isUnit hunit
    · exact Scheme.ord_eq_zero_of_coheight_neq_one hco _

/-! ### Part 7: `Proj` overlap gluing, blow-up `bl : S ⟶ P2`, curves `ιE, ιL, ιH : P1 ⟶ S` -/

private lemma awayMap_mul_cross {σ B : Type} [CommRing B] [SetLike σ B] [AddSubgroupClass σ B]
    (ℬ : ℕ → σ) [GradedRing ℬ] {p q s : B} (hp : p ∈ ℬ 1) (hq : q ∈ ℬ 1) (hs : s ∈ ℬ 1) :
    HomogeneousLocalization.awayMap ℬ hq (rfl : p * q = p * q)
        (HomogeneousLocalization.Away.mk ℬ hp 1 s (by simpa using hs)) *
      HomogeneousLocalization.awayMap ℬ hp (mul_comm p q)
        (HomogeneousLocalization.Away.mk ℬ hq 1 p (by simpa using hp)) =
      HomogeneousLocalization.awayMap ℬ hp (mul_comm p q)
        (HomogeneousLocalization.Away.mk ℬ hq 1 s (by simpa using hs)) := by
  rw [HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.val_mul,
    HomogeneousLocalization.awayMap_mk, HomogeneousLocalization.awayMap_mk,
    HomogeneousLocalization.awayMap_mk, HomogeneousLocalization.Away.val_mk,
    HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
    Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp; ring⟩

private lemma awayMap_fromZero {σ B : Type} [CommRing B] [SetLike σ B] [AddSubgroupClass σ B]
    (ℬ : ℕ → σ) [GradedRing ℬ] {p q : B} (hp : p ∈ ℬ 1) (hq : q ∈ ℬ 1) (z : ℬ 0) :
    HomogeneousLocalization.awayMap ℬ hq (rfl : p * q = p * q)
        (HomogeneousLocalization.fromZeroRingHom ℬ (.powers p) z) =
      HomogeneousLocalization.awayMap ℬ hp (mul_comm p q)
        (HomogeneousLocalization.fromZeroRingHom ℬ (.powers q) z) := by
  rw [HomogeneousLocalization.ext_iff_val]
  have h1 : HomogeneousLocalization.fromZeroRingHom ℬ (.powers p) z =
      HomogeneousLocalization.Away.mk ℬ hp 0 z.1 (by simp [z.2]) := by
    rw [HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.Away.val_mk]
    change Localization.mk z.1 ⟨1, _⟩ = Localization.mk z.1 ⟨p ^ 0, _⟩
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp⟩
  have h2 : HomogeneousLocalization.fromZeroRingHom ℬ (.powers q) z =
      HomogeneousLocalization.Away.mk ℬ hq 0 z.1 (by simp [z.2]) := by
    rw [HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.Away.val_mk]
    change Localization.mk z.1 ⟨1, _⟩ = Localization.mk z.1 ⟨q ^ 0, _⟩
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp⟩
  rw [h1, h2, HomogeneousLocalization.awayMap_mk, HomogeneousLocalization.awayMap_mk,
    HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp⟩

private lemma isLocalizationElem_eq_mk
    {σ B : Type} [CommRing B] [SetLike σ B] [AddSubgroupClass σ B]
    (ℬ : ℕ → σ) [GradedRing ℬ] {p q : B} (hp : p ∈ ℬ 1) (hq : q ∈ ℬ 1) :
    HomogeneousLocalization.Away.isLocalizationElem hp hq =
      HomogeneousLocalization.Away.mk ℬ hp 1 q (by simpa using hq) := by
  rw [HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.Away.val_mk,
    HomogeneousLocalization.Away.val_mk]
  simp [pow_one]

/-- Master overlap lemma for gluing two affine morphisms into degree-1 basic opens `D_+(p), D_+(q)`
of a `Proj ℬ` scheme when `Away ℬ p ≃ₐ[ℂ] Poly k` via degree-1 numerators `g j / p`. -/
private lemma specMap_awayι_eq_of_cross
    {σ B : Type} [CommRing B] [SetLike σ B] [AddSubgroupClass σ B]
    (ℬ : ℕ → σ) [GradedRing ℬ] {p q : B} (hp : p ∈ ℬ 1) (hq : q ∈ ℬ 1)
    {R : Type} [CommRing R] (φ₁ : HomogeneousLocalization.Away ℬ p →+* R)
    (φ₂ : HomogeneousLocalization.Away ℬ q →+* R)
    (hzero : ∀ z : ℬ 0,
      φ₁ (HomogeneousLocalization.fromZeroRingHom ℬ (.powers p) z) =
      φ₂ (HomogeneousLocalization.fromZeroRingHom ℬ (.powers q) z))
    (hinv :
      φ₁ (HomogeneousLocalization.Away.mk ℬ hp 1 q (by simpa using hq)) *
        φ₂ (HomogeneousLocalization.Away.mk ℬ hq 1 p (by simpa using hp)) = 1)
    {k : ℕ} [Algebra ℂ (HomogeneousLocalization.Away ℬ p)] (zeroRing : ℂ →+* ℬ 0)
    (e : Poly k ≃ₐ[ℂ] HomogeneousLocalization.Away ℬ p)
    (he_c : ∀ c : ℂ, e (MvPolynomial.C c) =
      HomogeneousLocalization.fromZeroRingHom ℬ (.powers p) (zeroRing c))
    (g : Fin k → B) (hg : ∀ j, g j ∈ ℬ 1)
    (he_X : ∀ j, e (MvPolynomial.X j) =
      HomogeneousLocalization.Away.mk ℬ hp 1 (g j) (by simpa using hg j))
    (hcross : ∀ j,
      φ₁ (HomogeneousLocalization.Away.mk ℬ hp 1 (g j) (by simpa using hg j)) *
        φ₂ (HomogeneousLocalization.Away.mk ℬ hq 1 p (by simpa using hp)) =
      φ₂ (HomogeneousLocalization.Away.mk ℬ hq 1 (g j) (by simpa using hg j))) :
    Spec.map (CommRingCat.ofHom φ₁) ≫ Proj.awayι ℬ p hp (by omega) =
      Spec.map (CommRingCat.ofHom φ₂) ≫ Proj.awayι ℬ q hq (by omega) := by
  let t₁ := HomogeneousLocalization.Away.isLocalizationElem hp hq
  let t₂ := HomogeneousLocalization.Away.isLocalizationElem hq hp
  have ht₁ : t₁ = HomogeneousLocalization.Away.mk ℬ hp 1 q (by simpa using hq) :=
    isLocalizationElem_eq_mk ℬ hp hq
  have ht₂ : t₂ = HomogeneousLocalization.Away.mk ℬ hq 1 p (by simpa using hp) :=
    isLocalizationElem_eq_mk ℬ hq hp
  have hu₁ : IsUnit (φ₁ t₁) := isUnit_iff_exists_inv.mpr ⟨φ₂ t₂, by rw [ht₁, ht₂]; exact hinv⟩
  have hu₂ : IsUnit (φ₂ t₂) :=
    isUnit_iff_exists_inv.mpr ⟨φ₁ t₁, by rw [ht₁, ht₂, mul_comm]; exact hinv⟩
  have hloc₁ : @IsLocalization (HomogeneousLocalization.Away ℬ p) _ (Submonoid.powers t₁)
      (HomogeneousLocalization.Away ℬ (p * q)) _
      (HomogeneousLocalization.awayMap ℬ hq rfl).toAlgebra :=
    HomogeneousLocalization.Away.isLocalization_mul hp hq rfl one_ne_zero
  have hloc₂ : @IsLocalization (HomogeneousLocalization.Away ℬ q) _ (Submonoid.powers t₂)
      (HomogeneousLocalization.Away ℬ (p * q)) _
      (HomogeneousLocalization.awayMap ℬ hp (mul_comm p q)).toAlgebra :=
    HomogeneousLocalization.Away.isLocalization_mul hq hp (mul_comm p q) one_ne_zero
  let inst₁ : Algebra (HomogeneousLocalization.Away ℬ p)
      (HomogeneousLocalization.Away ℬ (p * q)) :=
    (HomogeneousLocalization.awayMap ℬ hq rfl).toAlgebra
  let inst₂ : Algebra (HomogeneousLocalization.Away ℬ q)
      (HomogeneousLocalization.Away ℬ (p * q)) :=
    (HomogeneousLocalization.awayMap ℬ hp (mul_comm p q)).toAlgebra
  let ψ₁ : HomogeneousLocalization.Away ℬ (p * q) →+* R :=
    @IsLocalization.lift _ _ (Submonoid.powers t₁) (HomogeneousLocalization.Away ℬ (p * q)) _
      inst₁ R _ hloc₁ φ₁ (by rintro ⟨_, n, rfl⟩; rw [map_pow]; exact hu₁.pow n)
  let ψ₂ : HomogeneousLocalization.Away ℬ (p * q) →+* R :=
    @IsLocalization.lift _ _ (Submonoid.powers t₂) (HomogeneousLocalization.Away ℬ (p * q)) _
      inst₂ R _ hloc₂ φ₂ (by rintro ⟨_, n, rfl⟩; rw [map_pow]; exact hu₂.pow n)
  have hψ₁ : ∀ z, ψ₁ (HomogeneousLocalization.awayMap ℬ hq rfl z) = φ₁ z := fun z =>
    @IsLocalization.lift_eq _ _ (Submonoid.powers t₁) (HomogeneousLocalization.Away ℬ (p * q)) _
      inst₁ R _ hloc₁ φ₁ _ z
  have hψ₂ : ∀ w, ψ₂ (HomogeneousLocalization.awayMap ℬ hp (mul_comm p q) w) = φ₂ w := fun w =>
    @IsLocalization.lift_eq _ _ (Submonoid.powers t₂) (HomogeneousLocalization.Away ℬ (p * q)) _
      inst₂ R _ hloc₂ φ₂ _ w
  have hψ_eq : ψ₁ = ψ₂ := by
    refine @IsLocalization.ringHom_ext _ _ (Submonoid.powers t₁)
      (HomogeneousLocalization.Away ℬ (p * q)) _ inst₁ hloc₁ R _ ψ₁ ψ₂ ?_
    apply RingHom.ext; intro z
    change ψ₁ (HomogeneousLocalization.awayMap ℬ hq rfl z) =
      ψ₂ (HomogeneousLocalization.awayMap ℬ hq rfl z)
    rw [hψ₁]
    suffices hpoly : ∀ f : Poly k,
        φ₁ (e f) = ψ₂ (HomogeneousLocalization.awayMap ℬ hq rfl (e f)) by
      simpa using hpoly (e.symm z)
    intro f
    induction f using MvPolynomial.induction_on with
    | C c =>
      rw [he_c c, awayMap_fromZero ℬ hp hq, hψ₂, hzero]
    | add f1 f2 h1 h2 =>
      simp only [map_add, h1, h2]
    | mul_X f j hf =>
      simp only [map_mul, hf]
      congr 1
      rw [he_X j]
      have hm := congrArg ψ₂ (awayMap_mul_cross ℬ hp hq (hg j))
      rw [map_mul, hψ₂, hψ₂] at hm
      have hmul : φ₁ (HomogeneousLocalization.Away.mk ℬ hp 1 (g j) (by simpa using hg j)) *
          φ₂ (HomogeneousLocalization.Away.mk ℬ hq 1 p (by simpa using hp)) =
          ψ₂ (HomogeneousLocalization.awayMap ℬ hq rfl
            (HomogeneousLocalization.Away.mk ℬ hp 1 (g j) (by simpa using hg j))) *
          φ₂ (HomogeneousLocalization.Away.mk ℬ hq 1 p (by simpa using hp)) :=
        (hcross j).trans hm.symm
      have := congrArg (· * φ₁ (HomogeneousLocalization.Away.mk ℬ hp 1 q (by simpa using hq))) hmul
      simp only [mul_assoc] at this
      rw [mul_comm (φ₂ _) (φ₁ _), hinv, mul_one, mul_one] at this
      exact this
  have hl : Spec.map (CommRingCat.ofHom φ₁) =
      Spec.map (CommRingCat.ofHom ψ₁) ≫
        Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap ℬ hq rfl)) := by
    rw [← Spec.map_comp]; congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro z
    exact (hψ₁ z).symm
  have hr : Spec.map (CommRingCat.ofHom φ₂) =
      Spec.map (CommRingCat.ofHom ψ₂) ≫
        Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap ℬ hp (mul_comm p q))) := by
    rw [← Spec.map_comp]; congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro w
    exact (hψ₂ w).symm
  rw [hl, hr, Category.assoc, Category.assoc,
    Proj.SpecMap_awayMap_awayι ℬ hp (by omega) hq rfl,
    Proj.SpecMap_awayMap_awayι ℬ hq (by omega) hp (mul_comm p q), hψ_eq]

/-- Helper: `awayMap` on `AS` preserves degree-1 fractions `x/f` and `y/g` matching via `x*g = y*f`
or `x*y = f*g`. -/
private lemma awayMap_AS_mul_eq_one {f g x y : AS} (hf : f ∈ gradingAS 1) (hg : g ∈ gradingAS 1)
    (hx : x ∈ gradingAS 1) (hy : y ∈ gradingAS 1) (hrel : x * y = f * g) :
    HomogeneousLocalization.awayMap gradingAS hg rfl (mkAS hf 1 x hx) *
      HomogeneousLocalization.awayMap gradingAS hf (mul_comm f g) (mkAS hg 1 y hy) = 1 := by
  rw [HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.val_mul,
    HomogeneousLocalization.val_one]
  change (HomogeneousLocalization.awayMap gradingAS hg rfl
      (HomogeneousLocalization.Away.mk gradingAS hf 1 x _)).val *
    (HomogeneousLocalization.awayMap gradingAS hf (mul_comm f g)
      (HomogeneousLocalization.Away.mk gradingAS hg 1 y _)).val = 1
  rw [HomogeneousLocalization.awayMap_mk, HomogeneousLocalization.awayMap_mk,
    HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
    Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  exact ⟨1, by simp; linear_combination hrel * (f * g)⟩

private lemma awayMap_AS_eq_of_cross {f g x y : AS} (hf : f ∈ gradingAS 1) (hg : g ∈ gradingAS 1)
    (hx : x ∈ gradingAS 1) (hy : y ∈ gradingAS 1) (hrel : x * g = y * f) :
    HomogeneousLocalization.awayMap gradingAS hg rfl (mkAS hf 1 x hx) =
      HomogeneousLocalization.awayMap gradingAS hf (mul_comm f g) (mkAS hg 1 y hy) := by
  rw [HomogeneousLocalization.ext_iff_val]
  change (HomogeneousLocalization.awayMap gradingAS hg rfl
      (HomogeneousLocalization.Away.mk gradingAS hf 1 x _)).val =
    (HomogeneousLocalization.awayMap gradingAS hf (mul_comm f g)
      (HomogeneousLocalization.Away.mk gradingAS hg 1 y _)).val
  rw [HomogeneousLocalization.awayMap_mk, HomogeneousLocalization.awayMap_mk,
    HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp [hrel]⟩

private lemma awayMap_AS_mul_eq_right {f g x y z : AS} (hf : f ∈ gradingAS 1) (hg : g ∈ gradingAS 1)
    (hx : x ∈ gradingAS 1) (hy : y ∈ gradingAS 1) (hz : z ∈ gradingAS 1)
    (hrel : x * y = z * f) :
    HomogeneousLocalization.awayMap gradingAS hg rfl (mkAS hf 1 x hx) *
      HomogeneousLocalization.awayMap gradingAS hf (mul_comm f g) (mkAS hg 1 y hy) =
      HomogeneousLocalization.awayMap gradingAS hf (mul_comm f g) (mkAS hg 1 z hz) := by
  rw [HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.val_mul]
  change (HomogeneousLocalization.awayMap gradingAS hg rfl
      (HomogeneousLocalization.Away.mk gradingAS hf 1 x _)).val *
    (HomogeneousLocalization.awayMap gradingAS hf (mul_comm f g)
      (HomogeneousLocalization.Away.mk gradingAS hg 1 y _)).val =
    (HomogeneousLocalization.awayMap gradingAS hf (mul_comm f g)
      (HomogeneousLocalization.Away.mk gradingAS hg 1 z _)).val
  rw [HomogeneousLocalization.awayMap_mk, HomogeneousLocalization.awayMap_mk,
    HomogeneousLocalization.awayMap_mk, HomogeneousLocalization.Away.val_mk,
    HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
    Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, pow_one]
  linear_combination hrel * (f ^ 2 * g ^ 2)

/-- Generator tables for `chartA, chartD, chartC, chartE`. -/
private lemma chartA_X0 : chartA (MvPolynomial.X 0) = mkAS aS_deg 1 bS bS_deg := by
  change MvPolynomial.aeval _ (MvPolynomial.X 0) = _; simp
private lemma chartA_X1 : chartA (MvPolynomial.X 1) = mkAS aS_deg 1 cS cS_deg := by
  change MvPolynomial.aeval _ (MvPolynomial.X 1) = _; simp
private lemma chartA_symm_a : chartA.symm (mkAS aS_deg 1 aS aS_deg) = 1 := by
  rw [mkAS_div_self, map_one]
private lemma chartA_symm_b : chartA.symm (mkAS aS_deg 1 bS bS_deg) = MvPolynomial.X 0 := by
  rw [← chartA_X0, AlgEquiv.symm_apply_apply]
private lemma chartA_symm_c : chartA.symm (mkAS aS_deg 1 cS cS_deg) = MvPolynomial.X 1 := by
  rw [← chartA_X1, AlgEquiv.symm_apply_apply]
private lemma chartA_symm_d : chartA.symm (mkAS aS_deg 1 dS dS_deg) = MvPolynomial.X 0 ^ 2 := by
  have hd : mkAS aS_deg 1 dS dS_deg = mkAS aS_deg 1 bS bS_deg * mkAS aS_deg 1 bS bS_deg := by
    rw [← one_mul (mkAS aS_deg 1 dS dS_deg), ← mkAS_div_self aS_deg]
    exact mkAS_mul_eq aS_deg aS_deg dS_deg bS_deg bS_deg (by rw [rel_ad, sq])
  rw [hd, map_mul, chartA_symm_b, sq]
private lemma chartA_symm_e :
    chartA.symm (mkAS aS_deg 1 eS eS_deg) = MvPolynomial.X 0 * MvPolynomial.X 1 := by
  have he : mkAS aS_deg 1 eS eS_deg = mkAS aS_deg 1 bS bS_deg * mkAS aS_deg 1 cS cS_deg := by
    rw [← one_mul (mkAS aS_deg 1 eS eS_deg), ← mkAS_div_self aS_deg]
    exact mkAS_mul_eq aS_deg aS_deg eS_deg bS_deg cS_deg rel_ae
  rw [he, map_mul, chartA_symm_b, chartA_symm_c]

private lemma chartD_X0 : chartD (MvPolynomial.X 0) = mkAS dS_deg 1 bS bS_deg := by
  change MvPolynomial.aeval _ (MvPolynomial.X 0) = _; simp
private lemma chartD_X1 : chartD (MvPolynomial.X 1) = mkAS dS_deg 1 eS eS_deg := by
  change MvPolynomial.aeval _ (MvPolynomial.X 1) = _; simp
private lemma chartD_symm_d : chartD.symm (mkAS dS_deg 1 dS dS_deg) = 1 := by
  rw [mkAS_div_self, map_one]
private lemma chartD_symm_b : chartD.symm (mkAS dS_deg 1 bS bS_deg) = MvPolynomial.X 0 := by
  rw [← chartD_X0, AlgEquiv.symm_apply_apply]
private lemma chartD_symm_e : chartD.symm (mkAS dS_deg 1 eS eS_deg) = MvPolynomial.X 1 := by
  rw [← chartD_X1, AlgEquiv.symm_apply_apply]
private lemma chartD_symm_a : chartD.symm (mkAS dS_deg 1 aS aS_deg) = MvPolynomial.X 0 ^ 2 := by
  have ha : mkAS dS_deg 1 aS aS_deg = mkAS dS_deg 1 bS bS_deg * mkAS dS_deg 1 bS bS_deg := by
    rw [← mul_one (mkAS dS_deg 1 aS aS_deg), ← mkAS_div_self dS_deg]
    exact mkAS_mul_eq dS_deg aS_deg dS_deg bS_deg bS_deg (by rw [rel_ad, sq])
  rw [ha, map_mul, chartD_symm_b, sq]
private lemma chartD_symm_c :
    chartD.symm (mkAS dS_deg 1 cS cS_deg) = MvPolynomial.X 0 * MvPolynomial.X 1 := by
  have hc : mkAS dS_deg 1 cS cS_deg = mkAS dS_deg 1 bS bS_deg * mkAS dS_deg 1 eS eS_deg := by
    rw [← mul_one (mkAS dS_deg 1 cS cS_deg), ← mkAS_div_self dS_deg]
    exact mkAS_mul_eq dS_deg cS_deg dS_deg bS_deg eS_deg rel_be.symm
  rw [hc, map_mul, chartD_symm_b, chartD_symm_e]

private lemma chartC_X0 : chartC (MvPolynomial.X 0) = mkAS cS_deg 1 aS aS_deg := by
  change MvPolynomial.aeval _ (MvPolynomial.X 0) = _; simp
private lemma chartC_X1 : chartC (MvPolynomial.X 1) = mkAS cS_deg 1 eS eS_deg := by
  change MvPolynomial.aeval _ (MvPolynomial.X 1) = _; simp
private lemma chartC_symm_c : chartC.symm (mkAS cS_deg 1 cS cS_deg) = 1 := by
  rw [mkAS_div_self, map_one]
private lemma chartC_symm_a : chartC.symm (mkAS cS_deg 1 aS aS_deg) = MvPolynomial.X 0 := by
  rw [← chartC_X0, AlgEquiv.symm_apply_apply]
private lemma chartC_symm_e : chartC.symm (mkAS cS_deg 1 eS eS_deg) = MvPolynomial.X 1 := by
  rw [← chartC_X1, AlgEquiv.symm_apply_apply]
private lemma chartC_symm_b :
    chartC.symm (mkAS cS_deg 1 bS bS_deg) = MvPolynomial.X 0 * MvPolynomial.X 1 := by
  have hb : mkAS cS_deg 1 bS bS_deg = mkAS cS_deg 1 aS aS_deg * mkAS cS_deg 1 eS eS_deg := by
    rw [← mul_one (mkAS cS_deg 1 bS bS_deg), ← mkAS_div_self cS_deg]
    exact mkAS_mul_eq cS_deg bS_deg cS_deg aS_deg eS_deg rel_ae.symm
  rw [hb, map_mul, chartC_symm_a, chartC_symm_e]
private lemma chartC_symm_d :
    chartC.symm (mkAS cS_deg 1 dS dS_deg) = MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 := by
  have hd : mkAS cS_deg 1 dS dS_deg = mkAS cS_deg 1 bS bS_deg * mkAS cS_deg 1 eS eS_deg := by
    rw [← one_mul (mkAS cS_deg 1 dS dS_deg), ← mkAS_div_self cS_deg]
    exact mkAS_mul_eq cS_deg cS_deg dS_deg bS_deg eS_deg rel_be.symm
  rw [hd, map_mul, chartC_symm_b, chartC_symm_e]; ring

private lemma chartE_X0 : chartE (MvPolynomial.X 0) = mkAS eS_deg 1 cS cS_deg := by
  change MvPolynomial.aeval _ (MvPolynomial.X 0) = _; simp
private lemma chartE_X1 : chartE (MvPolynomial.X 1) = mkAS eS_deg 1 dS dS_deg := by
  change MvPolynomial.aeval _ (MvPolynomial.X 1) = _; simp
private lemma chartE_symm_e : chartE.symm (mkAS eS_deg 1 eS eS_deg) = 1 := by
  rw [mkAS_div_self, map_one]
private lemma chartE_symm_c : chartE.symm (mkAS eS_deg 1 cS cS_deg) = MvPolynomial.X 0 := by
  rw [← chartE_X0, AlgEquiv.symm_apply_apply]
private lemma chartE_symm_d : chartE.symm (mkAS eS_deg 1 dS dS_deg) = MvPolynomial.X 1 := by
  rw [← chartE_X1, AlgEquiv.symm_apply_apply]
private lemma chartE_symm_b :
    chartE.symm (mkAS eS_deg 1 bS bS_deg) = MvPolynomial.X 0 * MvPolynomial.X 1 := by
  have hb : mkAS eS_deg 1 bS bS_deg = mkAS eS_deg 1 cS cS_deg * mkAS eS_deg 1 dS dS_deg := by
    rw [← mul_one (mkAS eS_deg 1 bS bS_deg), ← mkAS_div_self eS_deg]
    exact mkAS_mul_eq eS_deg bS_deg eS_deg cS_deg dS_deg rel_be
  rw [hb, map_mul, chartE_symm_c, chartE_symm_d]
private lemma chartE_symm_a :
    chartE.symm (mkAS eS_deg 1 aS aS_deg) = MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 := by
  have ha : mkAS eS_deg 1 aS aS_deg = mkAS eS_deg 1 bS bS_deg * mkAS eS_deg 1 cS cS_deg := by
    rw [← mul_one (mkAS eS_deg 1 aS aS_deg), ← mkAS_div_self eS_deg]
    exact mkAS_mul_eq eS_deg aS_deg eS_deg bS_deg cS_deg rel_ae
  rw [ha, map_mul, chartE_symm_b, chartE_symm_c]; ring

/-- Open covers of `S` and `P1` using raw `Proj.awayι` (for `Proj.pullbackAwayιIso`). -/
private abbrev genS : Fin 4 → AS
  | 0 => aS
  | 1 => dS
  | 2 => cS
  | 3 => eS
private lemma genS_deg (i : Fin 4) : genS i ∈ gradingAS 1 := by
  fin_cases i
  · exact aS_deg
  · exact dS_deg
  · exact cS_deg
  · exact eS_deg

private abbrev openCoverS_away : S.OpenCover where
  I₀ := Fin 4
  X i := Spec (CommRingCat.of (HomogeneousLocalization.Away gradingAS (genS i)))
  f i := Proj.awayι gradingAS (genS i) (genS_deg i) (by omega)
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, inferInstance⟩
    rcases S_cover x with h | h | h | h
    · exact ⟨0, by rwa [← Proj.opensRange_awayι] at h⟩
    · exact ⟨1, by rwa [← Proj.opensRange_awayι] at h⟩
    · exact ⟨2, by rwa [← Proj.opensRange_awayι] at h⟩
    · exact ⟨3, by rwa [← Proj.opensRange_awayι] at h⟩

private abbrev openCoverP1_away : P1.OpenCover where
  I₀ := Fin 2
  X j := Spec (CommRingCat.of (HomogeneousLocalization.Away (homGr 2) (MvPolynomial.X j)))
  f j := Proj.awayι (homGr 2) (MvPolynomial.X j) (awayPoly_X_mem j) (by omega)
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, inferInstance⟩
    obtain ⟨j, q, rfl⟩ : ∃ (j : Fin 2) (q : Spec (CommRingCat.of (Poly 1))),
        (chartPoly j).base q = x := polyCoverP1.hcov x
    exact ⟨j, (Spec.map (CommRingCat.ofHom (awayPolyEquiv (k := 1) j).symm.toRingHom)).base q, rfl⟩

private abbrev openCoverS_poly : S.OpenCover where
  I₀ := Fin 4
  X _ := Spec (CommRingCat.of (Poly 2))
  f := chartSIso
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨polyCoverS.hcov, inferInstance⟩

/-- Chart ring maps for `bl : S ⟶ P2`:
- `0`: `D_+(a) → D_+(x₀)`, `(x₁/x₀, x₂/x₀) ↦ (b/a, c/a)`
- `1`: `D_+(d) → D_+(x₁)`, `(x₀/x₁, x₂/x₁) ↦ (b/d, e/d)`
- `2`: `D_+(c) → D_+(x₂)`, `(x₀/x₂, x₁/x₂) ↦ (a/c, b/c)`
- `3`: `D_+(e) → D_+(x₂)`, `(x₀/x₂, x₁/x₂) ↦ (b/e, d/e)`. -/
private def blAlg0 : HomogeneousLocalization.Away (homGr 3) (MvPolynomial.X 0) →ₐ[ℂ]
    HomogeneousLocalization.Away gradingAS aS :=
  chartA.toAlgHom.comp (awayPolyEquiv (k := 2) 0).symm.toAlgHom

private def blAlg1 : HomogeneousLocalization.Away (homGr 3) (MvPolynomial.X 1) →ₐ[ℂ]
    HomogeneousLocalization.Away gradingAS dS :=
  chartD.toAlgHom.comp (awayPolyEquiv (k := 2) 1).symm.toAlgHom

private def blAlg2 : HomogeneousLocalization.Away (homGr 3) (MvPolynomial.X 2) →ₐ[ℂ]
    HomogeneousLocalization.Away gradingAS cS :=
  (chartC.toAlgHom.comp
    (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1])).comp
    (awayPolyEquiv (k := 2) 2).symm.toAlgHom

private def blAlg3 : HomogeneousLocalization.Away (homGr 3) (MvPolynomial.X 2) →ₐ[ℂ]
    HomogeneousLocalization.Away gradingAS eS :=
  (chartE.toAlgHom.comp
    (MvPolynomial.aeval ![MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1])).comp
    (awayPolyEquiv (k := 2) 2).symm.toAlgHom

private lemma blAlg0_x1 : blAlg0 (mkP 0 1 (MvPolynomial.X 1) (awayPoly_X_mem 1)) =
    mkAS aS_deg 1 bS bS_deg := by
  have h : (awayPolyEquiv (k := 2) 0) (MvPolynomial.X 0) =
      mkP 0 1 (MvPolynomial.X 1) (awayPoly_X_mem 1) := by
    change awayPolyHom 0 (MvPolynomial.X 0) = _; simp [awayPolyHom, Fin.succAbove]
  dsimp [blAlg0]; rw [← h, AlgEquiv.symm_apply_apply]; exact chartA_X0

private lemma blAlg0_x2 : blAlg0 (mkP 0 1 (MvPolynomial.X 2) (awayPoly_X_mem 2)) =
    mkAS aS_deg 1 cS cS_deg := by
  have h : (awayPolyEquiv (k := 2) 0) (MvPolynomial.X 1) =
      mkP 0 1 (MvPolynomial.X 2) (awayPoly_X_mem 2) := by
    change awayPolyHom 0 (MvPolynomial.X 1) = _; simp [awayPolyHom, Fin.succAbove]
  dsimp [blAlg0]; rw [← h, AlgEquiv.symm_apply_apply]; exact chartA_X1

private lemma blAlg1_x0 : blAlg1 (mkP 1 1 (MvPolynomial.X 0) (awayPoly_X_mem 0)) =
    mkAS dS_deg 1 bS bS_deg := by
  have h : (awayPolyEquiv (k := 2) 1) (MvPolynomial.X 0) =
      mkP 1 1 (MvPolynomial.X 0) (awayPoly_X_mem 0) := by
    change awayPolyHom 1 (MvPolynomial.X 0) = _; simp [awayPolyHom, Fin.succAbove]
  dsimp [blAlg1]; rw [← h, AlgEquiv.symm_apply_apply]; exact chartD_X0

private lemma blAlg1_x2 : blAlg1 (mkP 1 1 (MvPolynomial.X 2) (awayPoly_X_mem 2)) =
    mkAS dS_deg 1 eS eS_deg := by
  have h : (awayPolyEquiv (k := 2) 1) (MvPolynomial.X 1) =
      mkP 1 1 (MvPolynomial.X 2) (awayPoly_X_mem 2) := by
    change awayPolyHom 1 (MvPolynomial.X 1) = _; simp [awayPolyHom, Fin.succAbove]
  dsimp [blAlg1]; rw [← h, AlgEquiv.symm_apply_apply]; exact chartD_X1

private lemma blAlg2_x0 : blAlg2 (mkP 2 1 (MvPolynomial.X 0) (awayPoly_X_mem 0)) =
    mkAS cS_deg 1 aS aS_deg := by
  have h : (awayPolyEquiv (k := 2) 2) (MvPolynomial.X 0) =
      mkP 2 1 (MvPolynomial.X 0) (awayPoly_X_mem 0) := by
    change awayPolyHom 2 (MvPolynomial.X 0) = _; simp [awayPolyHom, Fin.succAbove]
  dsimp [blAlg2]; rw [← h, AlgEquiv.symm_apply_apply]; simp [chartC_X0]

private lemma blAlg2_x1 : blAlg2 (mkP 2 1 (MvPolynomial.X 1) (awayPoly_X_mem 1)) =
    mkAS cS_deg 1 bS bS_deg := by
  have h : (awayPolyEquiv (k := 2) 2) (MvPolynomial.X 1) =
      mkP 2 1 (MvPolynomial.X 1) (awayPoly_X_mem 1) := by
    change awayPolyHom 2 (MvPolynomial.X 1) = _; simp [awayPolyHom, Fin.succAbove]
  change chartC (MvPolynomial.aeval _ ((awayPolyEquiv (k := 2) 2).symm _)) = _
  rw [← h, AlgEquiv.symm_apply_apply, MvPolynomial.aeval_X]
  change chartC (MvPolynomial.X 0 * MvPolynomial.X 1) = _
  rw [map_mul, chartC_X0, chartC_X1]
  rw [← mul_one (mkAS cS_deg 1 bS bS_deg), ← mkAS_div_self cS_deg]
  exact mkAS_mul_eq cS_deg aS_deg eS_deg bS_deg cS_deg rel_ae

private lemma blAlg3_x0 : blAlg3 (mkP 2 1 (MvPolynomial.X 0) (awayPoly_X_mem 0)) =
    mkAS eS_deg 1 bS bS_deg := by
  have h : (awayPolyEquiv (k := 2) 2) (MvPolynomial.X 0) =
      mkP 2 1 (MvPolynomial.X 0) (awayPoly_X_mem 0) := by
    change awayPolyHom 2 (MvPolynomial.X 0) = _; simp [awayPolyHom, Fin.succAbove]
  change chartE (MvPolynomial.aeval _ ((awayPolyEquiv (k := 2) 2).symm _)) = _
  rw [← h, AlgEquiv.symm_apply_apply, MvPolynomial.aeval_X]
  change chartE (MvPolynomial.X 0 * MvPolynomial.X 1) = _
  rw [map_mul, chartE_X0, chartE_X1]
  rw [← mul_one (mkAS eS_deg 1 bS bS_deg), ← mkAS_div_self eS_deg]
  exact mkAS_mul_eq eS_deg cS_deg dS_deg bS_deg eS_deg rel_be.symm

private lemma blAlg3_x1 : blAlg3 (mkP 2 1 (MvPolynomial.X 1) (awayPoly_X_mem 1)) =
    mkAS eS_deg 1 dS dS_deg := by
  have h : (awayPolyEquiv (k := 2) 2) (MvPolynomial.X 1) =
      mkP 2 1 (MvPolynomial.X 1) (awayPoly_X_mem 1) := by
    change awayPolyHom 2 (MvPolynomial.X 1) = _; simp [awayPolyHom, Fin.succAbove]
  dsimp [blAlg3]; rw [← h, AlgEquiv.symm_apply_apply]; simp [chartE_X1]

private lemma awayMap_zeroPoly_AS {k : ℕ} {f g : AS} (hf : f ∈ gradingAS 1) (hg : g ∈ gradingAS 1)
    {p q : Poly k} (φ₁ : HomogeneousLocalization.Away (homGr k) p →ₐ[ℂ]
      HomogeneousLocalization.Away gradingAS f)
    (φ₂ : HomogeneousLocalization.Away (homGr k) q →ₐ[ℂ]
      HomogeneousLocalization.Away gradingAS g)
    (z : homGr k 0) :
    HomogeneousLocalization.awayMap gradingAS hg rfl
        (φ₁ (HomogeneousLocalization.fromZeroRingHom (homGr k) (.powers p) z)) =
      HomogeneousLocalization.awayMap gradingAS hf (mul_comm f g)
        (φ₂ (HomogeneousLocalization.fromZeroRingHom (homGr k) (.powers q) z)) := by
  set c : ℂ := (zeroEquivPoly k) z
  have hz : z = (zeroEquivPoly k).symm c := (RingEquiv.symm_apply_apply (zeroEquivPoly k) z).symm
  have h1 : HomogeneousLocalization.fromZeroRingHom (homGr k) (.powers p) z =
      @algebraMap ℂ _ _ _ (instAlgebraAwayPoly k p) c := by
    rw [hz]; rfl
  have h2 : HomogeneousLocalization.fromZeroRingHom (homGr k) (.powers q) z =
      @algebraMap ℂ _ _ _ (instAlgebraAwayPoly k q) c := by
    rw [hz]; rfl
  rw [h1, h2, φ₁.commutes, φ₂.commutes]
  exact awayMap_fromZero gradingAS hf hg ((zeroEquivAS).symm c)

private abbrev blChart (i : Fin 4) : openCoverS_away.X i ⟶ P2 :=
  match i with
  | 0 => Spec.map (CommRingCat.ofHom blAlg0.toRingHom) ≫
      Proj.awayι (homGr 3) (MvPolynomial.X 0) (awayPoly_X_mem 0) (by omega)
  | 1 => Spec.map (CommRingCat.ofHom blAlg1.toRingHom) ≫
      Proj.awayι (homGr 3) (MvPolynomial.X 1) (awayPoly_X_mem 1) (by omega)
  | 2 => Spec.map (CommRingCat.ofHom blAlg2.toRingHom) ≫
      Proj.awayι (homGr 3) (MvPolynomial.X 2) (awayPoly_X_mem 2) (by omega)
  | 3 => Spec.map (CommRingCat.ofHom blAlg3.toRingHom) ≫
      Proj.awayι (homGr 3) (MvPolynomial.X 2) (awayPoly_X_mem 2) (by omega)

private lemma awayPoly_C_eq_fromZero (i : Fin 3) (c : ℂ) :
    (awayPolyEquiv (k := 2) i) (MvPolynomial.C c) =
      HomogeneousLocalization.fromZeroRingHom (homGr 3) (.powers (MvPolynomial.X i))
        ((zeroEquivPoly 3).symm c) := by
  rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]; rfl

private lemma awayAS_C_eq_fromZero {f : AS}
    (e : Poly 2 ≃ₐ[ℂ] HomogeneousLocalization.Away gradingAS f)
    (c : ℂ) :
    e (MvPolynomial.C c) =
      HomogeneousLocalization.fromZeroRingHom gradingAS (.powers f) (zeroEquivAS.symm c) := by
  rw [← MvPolynomial.algebraMap_eq, e.commutes]; rfl

private lemma bl_glue_01 :
    pullback.fst (openCoverS_away.f 0) (openCoverS_away.f 1) ≫ blChart 0 =
      pullback.snd (openCoverS_away.f 0) (openCoverS_away.f 1) ≫ blChart 1 := by
  let eIso := Proj.pullbackAwayιIso gradingAS aS_deg (by omega) dS_deg (by omega) rfl
  have hl : eIso.inv ≫ pullback.fst (Proj.awayι gradingAS aS aS_deg (by omega))
      (Proj.awayι gradingAS dS dS_deg (by omega)) =
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap gradingAS dS_deg rfl)) :=
    Proj.pullbackAwayιIso_inv_fst gradingAS aS_deg (by omega) dS_deg (by omega) rfl
  have hr : eIso.inv ≫ pullback.snd (Proj.awayι gradingAS aS aS_deg (by omega))
      (Proj.awayι gradingAS dS dS_deg (by omega)) =
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap gradingAS aS_deg
        (mul_comm aS dS))) :=
    Proj.pullbackAwayιIso_inv_snd gradingAS aS_deg (by omega) dS_deg (by omega) rfl
  refine (cancel_epi eIso.inv).mp ?_
  rw [← Category.assoc, hl]
  symm
  rw [← Category.assoc, hr]
  symm
  rw [← Category.assoc, ← Spec.map_comp, ← Category.assoc, ← Spec.map_comp]
  refine specMap_awayι_eq_of_cross (homGr 3) (awayPoly_X_mem 0) (awayPoly_X_mem 1) _ _
    (awayMap_zeroPoly_AS aS_deg dS_deg blAlg0 blAlg1)
    (by
      change HomogeneousLocalization.awayMap gradingAS dS_deg rfl
          (blAlg0 (mkP 0 1 (MvPolynomial.X 1) (awayPoly_X_mem 1))) *
        HomogeneousLocalization.awayMap gradingAS aS_deg (mul_comm aS dS)
          (blAlg1 (mkP 1 1 (MvPolynomial.X 0) (awayPoly_X_mem 0))) = 1
      rw [blAlg0_x1, blAlg1_x0]
      exact awayMap_AS_mul_eq_one aS_deg dS_deg bS_deg bS_deg (by rw [← sq, rel_ad]))
    (zeroEquivPoly 3).symm.toRingHom (awayPolyEquiv (k := 2) 0) (awayPoly_C_eq_fromZero 0)
    ![MvPolynomial.X 1, MvPolynomial.X 2]
    (fun r => by fin_cases r <;> exact awayPoly_X_mem _)
    (fun r => by
      fin_cases r <;> (change awayPolyHom 0 _ = _; simp [awayPolyHom, mkP, Fin.succAbove]))
    (fun r => by
      fin_cases r
      · change HomogeneousLocalization.awayMap gradingAS dS_deg rfl
            (blAlg0 (mkP 0 1 (MvPolynomial.X 1) (awayPoly_X_mem 1))) *
          HomogeneousLocalization.awayMap gradingAS aS_deg (mul_comm aS dS)
            (blAlg1 (mkP 1 1 (MvPolynomial.X 0) (awayPoly_X_mem 0))) =
          HomogeneousLocalization.awayMap gradingAS aS_deg (mul_comm aS dS)
            (blAlg1 (mkP 1 1 (MvPolynomial.X 1) (awayPoly_X_mem 1)))
        rw [blAlg0_x1, blAlg1_x0, mkP_div_self 1, map_one, map_one]
        exact awayMap_AS_mul_eq_one aS_deg dS_deg bS_deg bS_deg (by rw [← sq, rel_ad])
      · change HomogeneousLocalization.awayMap gradingAS dS_deg rfl
            (blAlg0 (mkP 0 1 (MvPolynomial.X 2) (awayPoly_X_mem 2))) *
          HomogeneousLocalization.awayMap gradingAS aS_deg (mul_comm aS dS)
            (blAlg1 (mkP 1 1 (MvPolynomial.X 0) (awayPoly_X_mem 0))) =
          HomogeneousLocalization.awayMap gradingAS aS_deg (mul_comm aS dS)
            (blAlg1 (mkP 1 1 (MvPolynomial.X 2) (awayPoly_X_mem 2)))
        rw [blAlg0_x2, blAlg1_x0, blAlg1_x2]
        exact awayMap_AS_mul_eq_right aS_deg dS_deg cS_deg bS_deg eS_deg
          (by rw [mul_comm cS bS, ← rel_ae, mul_comm]))

private lemma bl_glue_02 :
    pullback.fst (openCoverS_away.f 0) (openCoverS_away.f 2) ≫ blChart 0 =
      pullback.snd (openCoverS_away.f 0) (openCoverS_away.f 2) ≫ blChart 2 := by
  let eIso := Proj.pullbackAwayιIso gradingAS aS_deg (by omega) cS_deg (by omega) rfl
  have hl : eIso.inv ≫ pullback.fst (Proj.awayι gradingAS aS aS_deg (by omega))
      (Proj.awayι gradingAS cS cS_deg (by omega)) =
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap gradingAS cS_deg rfl)) :=
    Proj.pullbackAwayιIso_inv_fst gradingAS aS_deg (by omega) cS_deg (by omega) rfl
  have hr : eIso.inv ≫ pullback.snd (Proj.awayι gradingAS aS aS_deg (by omega))
      (Proj.awayι gradingAS cS cS_deg (by omega)) =
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap gradingAS aS_deg
        (mul_comm aS cS))) :=
    Proj.pullbackAwayιIso_inv_snd gradingAS aS_deg (by omega) cS_deg (by omega) rfl
  refine (cancel_epi eIso.inv).mp ?_
  rw [← Category.assoc, hl]
  symm
  rw [← Category.assoc, hr]
  symm
  rw [← Category.assoc, ← Spec.map_comp, ← Category.assoc, ← Spec.map_comp]
  refine specMap_awayι_eq_of_cross (homGr 3) (awayPoly_X_mem 0) (awayPoly_X_mem 2) _ _
    (awayMap_zeroPoly_AS aS_deg cS_deg blAlg0 blAlg2)
    (by
      change HomogeneousLocalization.awayMap gradingAS cS_deg rfl
          (blAlg0 (mkP 0 1 (MvPolynomial.X 2) (awayPoly_X_mem 2))) *
        HomogeneousLocalization.awayMap gradingAS aS_deg (mul_comm aS cS)
          (blAlg2 (mkP 2 1 (MvPolynomial.X 0) (awayPoly_X_mem 0))) = 1
      rw [blAlg0_x2, blAlg2_x0]
      exact awayMap_AS_mul_eq_one aS_deg cS_deg cS_deg aS_deg (mul_comm cS aS))
    (zeroEquivPoly 3).symm.toRingHom (awayPolyEquiv (k := 2) 0) (awayPoly_C_eq_fromZero 0)
    ![MvPolynomial.X 1, MvPolynomial.X 2]
    (fun r => by fin_cases r <;> exact awayPoly_X_mem _)
    (fun r => by
      fin_cases r <;> (change awayPolyHom 0 _ = _; simp [awayPolyHom, mkP, Fin.succAbove]))
    (fun r => by
      fin_cases r
      · change HomogeneousLocalization.awayMap gradingAS cS_deg rfl
            (blAlg0 (mkP 0 1 (MvPolynomial.X 1) (awayPoly_X_mem 1))) *
          HomogeneousLocalization.awayMap gradingAS aS_deg (mul_comm aS cS)
            (blAlg2 (mkP 2 1 (MvPolynomial.X 0) (awayPoly_X_mem 0))) =
          HomogeneousLocalization.awayMap gradingAS aS_deg (mul_comm aS cS)
            (blAlg2 (mkP 2 1 (MvPolynomial.X 1) (awayPoly_X_mem 1)))
        rw [blAlg0_x1, blAlg2_x0, blAlg2_x1]
        exact awayMap_AS_mul_eq_right aS_deg cS_deg bS_deg aS_deg bS_deg rfl
      · change HomogeneousLocalization.awayMap gradingAS cS_deg rfl
            (blAlg0 (mkP 0 1 (MvPolynomial.X 2) (awayPoly_X_mem 2))) *
          HomogeneousLocalization.awayMap gradingAS aS_deg (mul_comm aS cS)
            (blAlg2 (mkP 2 1 (MvPolynomial.X 0) (awayPoly_X_mem 0))) =
          HomogeneousLocalization.awayMap gradingAS aS_deg (mul_comm aS cS)
            (blAlg2 (mkP 2 1 (MvPolynomial.X 2) (awayPoly_X_mem 2)))
        rw [blAlg0_x2, blAlg2_x0, mkP_div_self 2, map_one, map_one]
        exact awayMap_AS_mul_eq_one aS_deg cS_deg cS_deg aS_deg (mul_comm cS aS))

private lemma bl_glue_03 :
    pullback.fst (openCoverS_away.f 0) (openCoverS_away.f 3) ≫ blChart 0 =
      pullback.snd (openCoverS_away.f 0) (openCoverS_away.f 3) ≫ blChart 3 := by
  let eIso := Proj.pullbackAwayιIso gradingAS aS_deg (by omega) eS_deg (by omega) rfl
  have hl : eIso.inv ≫ pullback.fst (Proj.awayι gradingAS aS aS_deg (by omega))
      (Proj.awayι gradingAS eS eS_deg (by omega)) =
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap gradingAS eS_deg rfl)) :=
    Proj.pullbackAwayιIso_inv_fst gradingAS aS_deg (by omega) eS_deg (by omega) rfl
  have hr : eIso.inv ≫ pullback.snd (Proj.awayι gradingAS aS aS_deg (by omega))
      (Proj.awayι gradingAS eS eS_deg (by omega)) =
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap gradingAS aS_deg
        (mul_comm aS eS))) :=
    Proj.pullbackAwayιIso_inv_snd gradingAS aS_deg (by omega) eS_deg (by omega) rfl
  refine (cancel_epi eIso.inv).mp ?_
  rw [← Category.assoc, hl]
  symm
  rw [← Category.assoc, hr]
  symm
  rw [← Category.assoc, ← Spec.map_comp, ← Category.assoc, ← Spec.map_comp]
  refine specMap_awayι_eq_of_cross (homGr 3) (awayPoly_X_mem 0) (awayPoly_X_mem 2) _ _
    (awayMap_zeroPoly_AS aS_deg eS_deg blAlg0 blAlg3)
    (by
      change HomogeneousLocalization.awayMap gradingAS eS_deg rfl
          (blAlg0 (mkP 0 1 (MvPolynomial.X 2) (awayPoly_X_mem 2))) *
        HomogeneousLocalization.awayMap gradingAS aS_deg (mul_comm aS eS)
          (blAlg3 (mkP 2 1 (MvPolynomial.X 0) (awayPoly_X_mem 0))) = 1
      rw [blAlg0_x2, blAlg3_x0]
      exact awayMap_AS_mul_eq_one aS_deg eS_deg cS_deg bS_deg (by rw [mul_comm, ← rel_ae]))
    (zeroEquivPoly 3).symm.toRingHom (awayPolyEquiv (k := 2) 0) (awayPoly_C_eq_fromZero 0)
    ![MvPolynomial.X 1, MvPolynomial.X 2]
    (fun r => by fin_cases r <;> exact awayPoly_X_mem _)
    (fun r => by
      fin_cases r <;> (change awayPolyHom 0 _ = _; simp [awayPolyHom, mkP, Fin.succAbove]))
    (fun r => by
      fin_cases r
      · change HomogeneousLocalization.awayMap gradingAS eS_deg rfl
            (blAlg0 (mkP 0 1 (MvPolynomial.X 1) (awayPoly_X_mem 1))) *
          HomogeneousLocalization.awayMap gradingAS aS_deg (mul_comm aS eS)
            (blAlg3 (mkP 2 1 (MvPolynomial.X 0) (awayPoly_X_mem 0))) =
          HomogeneousLocalization.awayMap gradingAS aS_deg (mul_comm aS eS)
            (blAlg3 (mkP 2 1 (MvPolynomial.X 1) (awayPoly_X_mem 1)))
        rw [blAlg0_x1, blAlg3_x0, blAlg3_x1]
        exact awayMap_AS_mul_eq_right aS_deg eS_deg bS_deg bS_deg dS_deg
          (by rw [← sq, ← rel_ad, mul_comm])
      · change HomogeneousLocalization.awayMap gradingAS eS_deg rfl
            (blAlg0 (mkP 0 1 (MvPolynomial.X 2) (awayPoly_X_mem 2))) *
          HomogeneousLocalization.awayMap gradingAS aS_deg (mul_comm aS eS)
            (blAlg3 (mkP 2 1 (MvPolynomial.X 0) (awayPoly_X_mem 0))) =
          HomogeneousLocalization.awayMap gradingAS aS_deg (mul_comm aS eS)
            (blAlg3 (mkP 2 1 (MvPolynomial.X 2) (awayPoly_X_mem 2)))
        rw [blAlg0_x2, blAlg3_x0, mkP_div_self 2, map_one, map_one]
        exact awayMap_AS_mul_eq_one aS_deg eS_deg cS_deg bS_deg (by rw [mul_comm, ← rel_ae]))

private lemma bl_glue_12 :
    pullback.fst (openCoverS_away.f 1) (openCoverS_away.f 2) ≫ blChart 1 =
      pullback.snd (openCoverS_away.f 1) (openCoverS_away.f 2) ≫ blChart 2 := by
  let eIso := Proj.pullbackAwayιIso gradingAS dS_deg (by omega) cS_deg (by omega) rfl
  have hl : eIso.inv ≫ pullback.fst (Proj.awayι gradingAS dS dS_deg (by omega))
      (Proj.awayι gradingAS cS cS_deg (by omega)) =
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap gradingAS cS_deg rfl)) :=
    Proj.pullbackAwayιIso_inv_fst gradingAS dS_deg (by omega) cS_deg (by omega) rfl
  have hr : eIso.inv ≫ pullback.snd (Proj.awayι gradingAS dS dS_deg (by omega))
      (Proj.awayι gradingAS cS cS_deg (by omega)) =
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap gradingAS dS_deg
        (mul_comm dS cS))) :=
    Proj.pullbackAwayιIso_inv_snd gradingAS dS_deg (by omega) cS_deg (by omega) rfl
  refine (cancel_epi eIso.inv).mp ?_
  rw [← Category.assoc, hl]
  symm
  rw [← Category.assoc, hr]
  symm
  rw [← Category.assoc, ← Spec.map_comp, ← Category.assoc, ← Spec.map_comp]
  refine specMap_awayι_eq_of_cross (homGr 3) (awayPoly_X_mem 1) (awayPoly_X_mem 2) _ _
    (awayMap_zeroPoly_AS dS_deg cS_deg blAlg1 blAlg2)
    (by
      change HomogeneousLocalization.awayMap gradingAS cS_deg rfl
          (blAlg1 (mkP 1 1 (MvPolynomial.X 2) (awayPoly_X_mem 2))) *
        HomogeneousLocalization.awayMap gradingAS dS_deg (mul_comm dS cS)
          (blAlg2 (mkP 2 1 (MvPolynomial.X 1) (awayPoly_X_mem 1))) = 1
      rw [blAlg1_x2, blAlg2_x1]
      exact awayMap_AS_mul_eq_one dS_deg cS_deg eS_deg bS_deg
        (by rw [mul_comm eS bS, rel_be, mul_comm]))
    (zeroEquivPoly 3).symm.toRingHom (awayPolyEquiv (k := 2) 1) (awayPoly_C_eq_fromZero 1)
    ![MvPolynomial.X 0, MvPolynomial.X 2]
    (fun r => by fin_cases r <;> exact awayPoly_X_mem _)
    (fun r => by
      fin_cases r <;> (change awayPolyHom 1 _ = _; simp [awayPolyHom, mkP, Fin.succAbove]))
    (fun r => by
      fin_cases r
      · change HomogeneousLocalization.awayMap gradingAS cS_deg rfl
            (blAlg1 (mkP 1 1 (MvPolynomial.X 0) (awayPoly_X_mem 0))) *
          HomogeneousLocalization.awayMap gradingAS dS_deg (mul_comm dS cS)
            (blAlg2 (mkP 2 1 (MvPolynomial.X 1) (awayPoly_X_mem 1))) =
          HomogeneousLocalization.awayMap gradingAS dS_deg (mul_comm dS cS)
            (blAlg2 (mkP 2 1 (MvPolynomial.X 0) (awayPoly_X_mem 0)))
        rw [blAlg1_x0, blAlg2_x1, blAlg2_x0]
        exact awayMap_AS_mul_eq_right dS_deg cS_deg bS_deg bS_deg aS_deg (by rw [← sq, ← rel_ad])
      · change HomogeneousLocalization.awayMap gradingAS cS_deg rfl
            (blAlg1 (mkP 1 1 (MvPolynomial.X 2) (awayPoly_X_mem 2))) *
          HomogeneousLocalization.awayMap gradingAS dS_deg (mul_comm dS cS)
            (blAlg2 (mkP 2 1 (MvPolynomial.X 1) (awayPoly_X_mem 1))) =
          HomogeneousLocalization.awayMap gradingAS dS_deg (mul_comm dS cS)
            (blAlg2 (mkP 2 1 (MvPolynomial.X 2) (awayPoly_X_mem 2)))
        rw [blAlg1_x2, blAlg2_x1, mkP_div_self 2, map_one, map_one]
        exact awayMap_AS_mul_eq_one dS_deg cS_deg eS_deg bS_deg
          (by rw [mul_comm eS bS, rel_be, mul_comm]))

private lemma bl_glue_13 :
    pullback.fst (openCoverS_away.f 1) (openCoverS_away.f 3) ≫ blChart 1 =
      pullback.snd (openCoverS_away.f 1) (openCoverS_away.f 3) ≫ blChart 3 := by
  let eIso := Proj.pullbackAwayιIso gradingAS dS_deg (by omega) eS_deg (by omega) rfl
  have hl : eIso.inv ≫ pullback.fst (Proj.awayι gradingAS dS dS_deg (by omega))
      (Proj.awayι gradingAS eS eS_deg (by omega)) =
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap gradingAS eS_deg rfl)) :=
    Proj.pullbackAwayιIso_inv_fst gradingAS dS_deg (by omega) eS_deg (by omega) rfl
  have hr : eIso.inv ≫ pullback.snd (Proj.awayι gradingAS dS dS_deg (by omega))
      (Proj.awayι gradingAS eS eS_deg (by omega)) =
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap gradingAS dS_deg
        (mul_comm dS eS))) :=
    Proj.pullbackAwayιIso_inv_snd gradingAS dS_deg (by omega) eS_deg (by omega) rfl
  refine (cancel_epi eIso.inv).mp ?_
  rw [← Category.assoc, hl]
  symm
  rw [← Category.assoc, hr]
  symm
  rw [← Category.assoc, ← Spec.map_comp, ← Category.assoc, ← Spec.map_comp]
  refine specMap_awayι_eq_of_cross (homGr 3) (awayPoly_X_mem 1) (awayPoly_X_mem 2) _ _
    (awayMap_zeroPoly_AS dS_deg eS_deg blAlg1 blAlg3)
    (by
      change HomogeneousLocalization.awayMap gradingAS eS_deg rfl
          (blAlg1 (mkP 1 1 (MvPolynomial.X 2) (awayPoly_X_mem 2))) *
        HomogeneousLocalization.awayMap gradingAS dS_deg (mul_comm dS eS)
          (blAlg3 (mkP 2 1 (MvPolynomial.X 1) (awayPoly_X_mem 1))) = 1
      rw [blAlg1_x2, blAlg3_x1]
      exact awayMap_AS_mul_eq_one dS_deg eS_deg eS_deg dS_deg (mul_comm eS dS))
    (zeroEquivPoly 3).symm.toRingHom (awayPolyEquiv (k := 2) 1) (awayPoly_C_eq_fromZero 1)
    ![MvPolynomial.X 0, MvPolynomial.X 2]
    (fun r => by fin_cases r <;> exact awayPoly_X_mem _)
    (fun r => by
      fin_cases r <;> (change awayPolyHom 1 _ = _; simp [awayPolyHom, mkP, Fin.succAbove]))
    (fun r => by
      fin_cases r
      · change HomogeneousLocalization.awayMap gradingAS eS_deg rfl
            (blAlg1 (mkP 1 1 (MvPolynomial.X 0) (awayPoly_X_mem 0))) *
          HomogeneousLocalization.awayMap gradingAS dS_deg (mul_comm dS eS)
            (blAlg3 (mkP 2 1 (MvPolynomial.X 1) (awayPoly_X_mem 1))) =
          HomogeneousLocalization.awayMap gradingAS dS_deg (mul_comm dS eS)
            (blAlg3 (mkP 2 1 (MvPolynomial.X 0) (awayPoly_X_mem 0)))
        rw [blAlg1_x0, blAlg3_x1, blAlg3_x0]
        exact awayMap_AS_mul_eq_right dS_deg eS_deg bS_deg dS_deg bS_deg rfl
      · change HomogeneousLocalization.awayMap gradingAS eS_deg rfl
            (blAlg1 (mkP 1 1 (MvPolynomial.X 2) (awayPoly_X_mem 2))) *
          HomogeneousLocalization.awayMap gradingAS dS_deg (mul_comm dS eS)
            (blAlg3 (mkP 2 1 (MvPolynomial.X 1) (awayPoly_X_mem 1))) =
          HomogeneousLocalization.awayMap gradingAS dS_deg (mul_comm dS eS)
            (blAlg3 (mkP 2 1 (MvPolynomial.X 2) (awayPoly_X_mem 2)))
        rw [blAlg1_x2, blAlg3_x1, mkP_div_self 2, map_one, map_one]
        exact awayMap_AS_mul_eq_one dS_deg eS_deg eS_deg dS_deg (mul_comm eS dS))

private lemma bl_glue_23 :
    pullback.fst (openCoverS_away.f 2) (openCoverS_away.f 3) ≫ blChart 2 =
      pullback.snd (openCoverS_away.f 2) (openCoverS_away.f 3) ≫ blChart 3 := by
  let eIso := Proj.pullbackAwayιIso gradingAS cS_deg (by omega) eS_deg (by omega) rfl
  have hl : eIso.inv ≫ pullback.fst (Proj.awayι gradingAS cS cS_deg (by omega))
      (Proj.awayι gradingAS eS eS_deg (by omega)) =
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap gradingAS eS_deg rfl)) :=
    Proj.pullbackAwayιIso_inv_fst gradingAS cS_deg (by omega) eS_deg (by omega) rfl
  have hr : eIso.inv ≫ pullback.snd (Proj.awayι gradingAS cS cS_deg (by omega))
      (Proj.awayι gradingAS eS eS_deg (by omega)) =
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap gradingAS cS_deg
        (mul_comm cS eS))) :=
    Proj.pullbackAwayιIso_inv_snd gradingAS cS_deg (by omega) eS_deg (by omega) rfl
  refine (cancel_epi eIso.inv).mp ?_
  rw [← Category.assoc, hl]
  symm
  rw [← Category.assoc, hr]
  symm
  rw [← Category.assoc, ← Spec.map_comp, ← Category.assoc, ← Spec.map_comp]
  congr 1; congr 1
  apply CommRingCat.hom_ext; apply RingHom.ext; intro z
  suffices ∀ f : Poly 2,
      HomogeneousLocalization.awayMap gradingAS eS_deg rfl (blAlg2 (awayPolyEquiv 2 f)) =
      HomogeneousLocalization.awayMap gradingAS cS_deg (mul_comm cS eS)
        (blAlg3 (awayPolyEquiv 2 f)) by
    simpa using this ((awayPolyEquiv (k := 2) 2).symm z)
  intro f
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [awayPoly_C_eq_fromZero 2 c]
    exact awayMap_zeroPoly_AS cS_deg eS_deg blAlg2 blAlg3 ((zeroEquivPoly 3).symm c)
  | add f1 f2 h1 h2 => simp only [map_add, h1, h2]
  | mul_X f r hf =>
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, hf]
    apply congrArg (_ * ·)
    fin_cases r
    · have hx : (awayPolyEquiv (k := 2) 2) (MvPolynomial.X 0) =
          mkP 2 1 (MvPolynomial.X 0) (awayPoly_X_mem 0) := by
        change awayPolyHom 2 (MvPolynomial.X 0) = _; simp [awayPolyHom, Fin.succAbove]
      dsimp; rw [hx, blAlg2_x0, blAlg3_x0]
      exact awayMap_AS_eq_of_cross cS_deg eS_deg aS_deg bS_deg rel_ae
    · have hx : (awayPolyEquiv (k := 2) 2) (MvPolynomial.X 1) =
          mkP 2 1 (MvPolynomial.X 1) (awayPoly_X_mem 1) := by
        change awayPolyHom 2 (MvPolynomial.X 1) = _; simp [awayPolyHom, Fin.succAbove]
      dsimp; rw [hx, blAlg2_x1, blAlg3_x1]
      exact awayMap_AS_eq_of_cross cS_deg eS_deg bS_deg dS_deg (rel_be.trans (mul_comm cS dS))

private lemma bl_glue_lt (i j : Fin 4) (hij : i < j) :
    pullback.fst (openCoverS_away.f i) (openCoverS_away.f j) ≫ blChart i =
      pullback.snd (openCoverS_away.f i) (openCoverS_away.f j) ≫ blChart j := by
  fin_cases i <;> fin_cases j <;> simp at hij
  · exact bl_glue_01
  · exact bl_glue_02
  · exact bl_glue_03
  · exact bl_glue_12
  · exact bl_glue_13
  · exact bl_glue_23

/-- The blow-up morphism `bl : S = Bl_{[0:0:1]}(ℙ²) ⟶ ℙ²`. -/
private def bl : S ⟶ P2 :=
  openCoverS_away.glueMorphisms blChart fun i j => by
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact bl_glue_lt i j hij
    · have : pullback.fst (openCoverS_away.f i) (openCoverS_away.f i) =
          pullback.snd (openCoverS_away.f i) (openCoverS_away.f i) := by
        rw [← cancel_mono (openCoverS_away.f i)]; exact pullback.condition
      rw [this]
    · have h := bl_glue_lt j i hji
      rw [← cancel_epi (pullbackSymmetry _ _).hom, pullbackSymmetry_hom_comp_fst_assoc,
        pullbackSymmetry_hom_comp_snd_assoc]
      exact h.symm

private lemma awayι_bl_eq (i : Fin 4) :
    Proj.awayι gradingAS (genS i) (genS_deg i) (by omega) ≫ bl = blChart i :=
  openCoverS_away.ι_glueMorphisms blChart _ i

private lemma chartSIso_bl_0 : chartSIso 0 ≫ bl = chartPoly 0 := by
  unfold chartSIso
  rw [Category.assoc]
  have h0 : Proj.awayι gradingAS aS aS_deg (by omega) ≫ bl =
      Spec.map (CommRingCat.ofHom blAlg0.toRingHom) ≫
        Proj.awayι (homGr 3) (MvPolynomial.X 0) (awayPoly_X_mem 0) (by omega) :=
    awayι_bl_eq 0
  change Spec.map _ ≫ Proj.awayι gradingAS aS aS_deg (by omega) ≫ bl = _
  rw [h0, ← Category.assoc, ← Spec.map_comp]
  unfold chartPoly; congr 1; congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro z
  exact chartA.symm_apply_apply _

private lemma chartSIso_bl_1 : chartSIso 1 ≫ bl = chartPoly 1 := by
  unfold chartSIso
  rw [Category.assoc]
  have h1 : Proj.awayι gradingAS dS dS_deg (by omega) ≫ bl =
      Spec.map (CommRingCat.ofHom blAlg1.toRingHom) ≫
        Proj.awayι (homGr 3) (MvPolynomial.X 1) (awayPoly_X_mem 1) (by omega) :=
    awayι_bl_eq 1
  change Spec.map _ ≫ Proj.awayι gradingAS dS dS_deg (by omega) ≫ bl = _
  rw [h1, ← Category.assoc, ← Spec.map_comp]
  unfold chartPoly; congr 1; congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro z
  exact chartD.symm_apply_apply _

private lemma chartSIso_bl_2 : chartSIso 2 ≫ bl =
    Spec.map (CommRingCat.ofHom
      (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1] :
        Poly 2 →ₐ[ℂ] Poly 2).toRingHom) ≫ chartPoly 2 := by
  unfold chartSIso
  rw [Category.assoc]
  have h2 : Proj.awayι gradingAS cS cS_deg (by omega) ≫ bl =
      Spec.map (CommRingCat.ofHom blAlg2.toRingHom) ≫
        Proj.awayι (homGr 3) (MvPolynomial.X 2) (awayPoly_X_mem 2) (by omega) :=
    awayι_bl_eq 2
  change Spec.map _ ≫ Proj.awayι gradingAS cS cS_deg (by omega) ≫ bl = _
  rw [h2, ← Category.assoc, ← Spec.map_comp]
  unfold chartPoly; rw [← Category.assoc, ← Spec.map_comp]
  congr 1; congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro z
  exact chartC.symm_apply_apply _

private lemma chartSIso_bl_3 : chartSIso 3 ≫ bl =
    Spec.map (CommRingCat.ofHom
      (MvPolynomial.aeval ![MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1] :
        Poly 2 →ₐ[ℂ] Poly 2).toRingHom) ≫ chartPoly 2 := by
  unfold chartSIso
  rw [Category.assoc]
  have h3 : Proj.awayι gradingAS eS eS_deg (by omega) ≫ bl =
      Spec.map (CommRingCat.ofHom blAlg3.toRingHom) ≫
        Proj.awayι (homGr 3) (MvPolynomial.X 2) (awayPoly_X_mem 2) (by omega) :=
    awayι_bl_eq 3
  change Spec.map _ ≫ Proj.awayι gradingAS eS eS_deg (by omega) ≫ bl = _
  rw [h3, ← Category.assoc, ← Spec.map_comp]
  unfold chartPoly; rw [← Category.assoc, ← Spec.map_comp]
  congr 1; congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro z
  exact chartE.symm_apply_apply _

private lemma bl_comp_sP2 : bl ≫ sP2 = sS := by
  refine openCoverS_poly.hom_ext _ _ fun i => ?_
  dsimp [openCoverS_poly]
  unfold sP2; rw [← Category.assoc, chartSIso_comp i]
  fin_cases i <;> dsimp
  · rw [chartSIso_bl_0]; exact chartPoly_comp 0
  · rw [chartSIso_bl_1]; exact chartPoly_comp 1
  · rw [chartSIso_bl_2, Category.assoc, chartPoly_comp 2, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro c
    exact (MvPolynomial.aeval _ : Poly 2 →ₐ[ℂ] Poly 2).commutes c
  · rw [chartSIso_bl_3, Category.assoc, chartPoly_comp 2, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro c
    exact (MvPolynomial.aeval _ : Poly 2 →ₐ[ℂ] Poly 2).commutes c

private instance isProper_bl : IsProper bl := by
  have hcomp : IsProper (bl ≫ sP2) := bl_comp_sP2 ▸ isProper_sS
  exact IsProper.of_comp (f := bl) (g := sP2)

/-- Helper: `awayMap` on `P1` preserves `x₁/x₀ * x₀/x₁ = 1`. -/
private lemma awayMap_P1_inv :
    HomogeneousLocalization.awayMap (homGr 2) (awayPoly_X_mem 1) rfl
        (mkP 0 1 (MvPolynomial.X 1) (awayPoly_X_mem 1)) *
      HomogeneousLocalization.awayMap (homGr 2) (awayPoly_X_mem 0) (mul_comm _ _)
        (mkP 1 1 (MvPolynomial.X 0) (awayPoly_X_mem 0)) = 1 := by
  rw [HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.val_mul,
    HomogeneousLocalization.val_one]
  change (HomogeneousLocalization.awayMap (homGr 2) (awayPoly_X_mem 1) rfl
      (HomogeneousLocalization.Away.mk (homGr 2) (awayPoly_X_mem 0) 1 (MvPolynomial.X 1) _)).val *
    (HomogeneousLocalization.awayMap (homGr 2) (awayPoly_X_mem 0) (mul_comm _ _)
      (HomogeneousLocalization.Away.mk (homGr 2) (awayPoly_X_mem 1) 1 (MvPolynomial.X 0) _)).val =
    1
  rw [HomogeneousLocalization.awayMap_mk, HomogeneousLocalization.awayMap_mk,
    HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
    Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  exact ⟨1, by simp; ring⟩

private lemma awayMap_zeroAS_P1 {p q : AS}
    (φ₁ : HomogeneousLocalization.Away gradingAS p →ₐ[ℂ]
      HomogeneousLocalization.Away (homGr 2) (MvPolynomial.X 0))
    (φ₂ : HomogeneousLocalization.Away gradingAS q →ₐ[ℂ]
      HomogeneousLocalization.Away (homGr 2) (MvPolynomial.X 1))
    (z : gradingAS 0) :
    HomogeneousLocalization.awayMap (homGr 2) (awayPoly_X_mem 1) rfl
        (φ₁ (HomogeneousLocalization.fromZeroRingHom gradingAS (.powers p) z)) =
      HomogeneousLocalization.awayMap (homGr 2) (awayPoly_X_mem 0) (mul_comm _ _)
        (φ₂ (HomogeneousLocalization.fromZeroRingHom gradingAS (.powers q) z)) := by
  set c : ℂ := zeroEquivAS z
  have hz : z = zeroEquivAS.symm c := (zeroEquivAS.symm_apply_apply z).symm
  have h1 : HomogeneousLocalization.fromZeroRingHom gradingAS (.powers p) z =
      @algebraMap ℂ _ _ _ (instAlgebraAwayAS p) c := by rw [hz]; rfl
  have h2 : HomogeneousLocalization.fromZeroRingHom gradingAS (.powers q) z =
      @algebraMap ℂ _ _ _ (instAlgebraAwayAS q) c := by rw [hz]; rfl
  rw [h1, h2, φ₁.commutes, φ₂.commutes]
  exact awayMap_fromZero (homGr 2) (awayPoly_X_mem 0) (awayPoly_X_mem 1)
    ((zeroEquivPoly 2).symm c)

/-- `ιE : P1 ⟶ S` (the exceptional divisor `E = {a=b=d=0}`):
`D_+(x₀) → D_+(c)` via `(u_c, v_c) ↦ (0, t)`, `D_+(x₁) → D_+(e)` via `(u_e, v_e) ↦ (s, 0)`. -/
private def algE0 : HomogeneousLocalization.Away gradingAS cS →ₐ[ℂ]
    HomogeneousLocalization.Away (homGr 2) (MvPolynomial.X 0) :=
  ((awayPolyEquiv (k := 1) 0).toAlgHom.comp
    (MvPolynomial.aeval ![0, MvPolynomial.X 0])).comp chartC.symm.toAlgHom

private def algE1 : HomogeneousLocalization.Away gradingAS eS →ₐ[ℂ]
    HomogeneousLocalization.Away (homGr 2) (MvPolynomial.X 1) :=
  ((awayPolyEquiv (k := 1) 1).toAlgHom.comp
    (MvPolynomial.aeval ![MvPolynomial.X 0, 0])).comp chartE.symm.toAlgHom

private def ιE : P1 ⟶ S :=
  openCoverP1_away.glueMorphisms
    (fun j => match j with
      | 0 => Spec.map (CommRingCat.ofHom algE0.toRingHom) ≫
          Proj.awayι gradingAS cS cS_deg (by omega)
      | 1 => Spec.map (CommRingCat.ofHom algE1.toRingHom) ≫
          Proj.awayι gradingAS eS eS_deg (by omega))
    (fun i j => by
      have h01 : pullback.fst (openCoverP1_away.f 0) (openCoverP1_away.f 1) ≫
          (Spec.map (CommRingCat.ofHom algE0.toRingHom) ≫
            Proj.awayι gradingAS cS cS_deg (by omega)) =
          pullback.snd (openCoverP1_away.f 0) (openCoverP1_away.f 1) ≫
          (Spec.map (CommRingCat.ofHom algE1.toRingHom) ≫
            Proj.awayι gradingAS eS eS_deg (by omega)) := by
        let eIso := Proj.pullbackAwayιIso (homGr 2) (awayPoly_X_mem 0) (by omega)
          (awayPoly_X_mem 1) (by omega) rfl
        rw [← cancel_epi eIso.inv,
          Proj.pullbackAwayιIso_inv_fst_assoc, Proj.pullbackAwayιIso_inv_snd_assoc,
          ← Category.assoc, ← Spec.map_comp, ← Category.assoc, ← Spec.map_comp]
        have he0_e : algE0 (mkAS cS_deg 1 eS eS_deg) =
            mkP 0 1 (MvPolynomial.X 1) (awayPoly_X_mem 1) := by
          dsimp [algE0]; rw [chartC_symm_e]; simp [awayPolyEquiv, awayPolyHom, Fin.succAbove]
        have he1_c : algE1 (mkAS eS_deg 1 cS cS_deg) =
            mkP 1 1 (MvPolynomial.X 0) (awayPoly_X_mem 0) := by
          dsimp [algE1]; rw [chartE_symm_c]; simp [awayPolyEquiv, awayPolyHom, Fin.succAbove]
        refine specMap_awayι_eq_of_cross gradingAS cS_deg eS_deg _ _
          (awayMap_zeroAS_P1 algE0 algE1)
          (by
            change HomogeneousLocalization.awayMap (homGr 2) (awayPoly_X_mem 1) rfl
                (algE0 (mkAS cS_deg 1 eS eS_deg)) *
              HomogeneousLocalization.awayMap (homGr 2) (awayPoly_X_mem 0) (mul_comm _ _)
                (algE1 (mkAS eS_deg 1 cS cS_deg)) = 1
            rw [he0_e, he1_c]; exact awayMap_P1_inv)
          zeroEquivAS.symm.toRingHom chartC (awayAS_C_eq_fromZero chartC)
          ![aS, eS] (fun r => by fin_cases r; exact aS_deg; exact eS_deg)
          (fun r => by fin_cases r; exact chartC_X0; exact chartC_X1)
          (fun r => by
            fin_cases r
            · have h0 : algE0 (mkAS cS_deg 1 aS aS_deg) = 0 := by
                dsimp [algE0]; rw [chartC_symm_a]; simp
              have h1 : algE1 (mkAS eS_deg 1 aS aS_deg) = 0 := by
                dsimp [algE1]; rw [chartE_symm_a]; simp
              change HomogeneousLocalization.awayMap (homGr 2) (awayPoly_X_mem 1) rfl
                  (algE0 (mkAS cS_deg 1 aS aS_deg)) * _ =
                HomogeneousLocalization.awayMap (homGr 2) (awayPoly_X_mem 0) (mul_comm _ _)
                  (algE1 (mkAS eS_deg 1 aS aS_deg))
              rw [h0, h1, map_zero, map_zero, zero_mul]
            · change HomogeneousLocalization.awayMap (homGr 2) (awayPoly_X_mem 1) rfl
                  (algE0 (mkAS cS_deg 1 eS eS_deg)) *
                HomogeneousLocalization.awayMap (homGr 2) (awayPoly_X_mem 0) (mul_comm _ _)
                  (algE1 (mkAS eS_deg 1 cS cS_deg)) =
                HomogeneousLocalization.awayMap (homGr 2) (awayPoly_X_mem 0) (mul_comm _ _)
                  (algE1 (mkAS eS_deg 1 eS eS_deg))
              rw [he0_e, he1_c, mkAS_div_self eS_deg, map_one, map_one]
              exact awayMap_P1_inv)
      fin_cases i <;> fin_cases j
      · congr 1; rw [← cancel_mono (openCoverP1_away.f 0)]; exact pullback.condition
      · exact h01
      · rw [← cancel_epi (pullbackSymmetry _ _).hom, pullbackSymmetry_hom_comp_fst_assoc,
          pullbackSymmetry_hom_comp_snd_assoc]
        exact h01.symm
      · congr 1; rw [← cancel_mono (openCoverP1_away.f 1)]; exact pullback.condition)

/-- `ιL : P1 ⟶ S` (strict transform of line `{x₀ = 0}` through `p0`, `L = {a=b=c=0}`):
`D_+(x₀) → D_+(d)` via `(u_d, v_d) ↦ (0, t)`, `D_+(x₁) → D_+(e)` via `(u_e, v_e) ↦ (0, s)`. -/
private def algL0 : HomogeneousLocalization.Away gradingAS dS →ₐ[ℂ]
    HomogeneousLocalization.Away (homGr 2) (MvPolynomial.X 0) :=
  ((awayPolyEquiv (k := 1) 0).toAlgHom.comp
    (MvPolynomial.aeval ![0, MvPolynomial.X 0])).comp chartD.symm.toAlgHom

private def algL1 : HomogeneousLocalization.Away gradingAS eS →ₐ[ℂ]
    HomogeneousLocalization.Away (homGr 2) (MvPolynomial.X 1) :=
  ((awayPolyEquiv (k := 1) 1).toAlgHom.comp
    (MvPolynomial.aeval ![0, MvPolynomial.X 0])).comp chartE.symm.toAlgHom

private def ιL : P1 ⟶ S :=
  openCoverP1_away.glueMorphisms
    (fun j => match j with
      | 0 => Spec.map (CommRingCat.ofHom algL0.toRingHom) ≫
          Proj.awayι gradingAS dS dS_deg (by omega)
      | 1 => Spec.map (CommRingCat.ofHom algL1.toRingHom) ≫
          Proj.awayι gradingAS eS eS_deg (by omega))
    (fun i j => by
      have h01 : pullback.fst (openCoverP1_away.f 0) (openCoverP1_away.f 1) ≫
          (Spec.map (CommRingCat.ofHom algL0.toRingHom) ≫
            Proj.awayι gradingAS dS dS_deg (by omega)) =
          pullback.snd (openCoverP1_away.f 0) (openCoverP1_away.f 1) ≫
          (Spec.map (CommRingCat.ofHom algL1.toRingHom) ≫
            Proj.awayι gradingAS eS eS_deg (by omega)) := by
        let eIso := Proj.pullbackAwayιIso (homGr 2) (awayPoly_X_mem 0) (by omega)
          (awayPoly_X_mem 1) (by omega) rfl
        rw [← cancel_epi eIso.inv,
          Proj.pullbackAwayιIso_inv_fst_assoc, Proj.pullbackAwayιIso_inv_snd_assoc,
          ← Category.assoc, ← Spec.map_comp, ← Category.assoc, ← Spec.map_comp]
        have hl0_e : algL0 (mkAS dS_deg 1 eS eS_deg) =
            mkP 0 1 (MvPolynomial.X 1) (awayPoly_X_mem 1) := by
          dsimp [algL0]; rw [chartD_symm_e]; simp [awayPolyEquiv, awayPolyHom, Fin.succAbove]
        have hl1_d : algL1 (mkAS eS_deg 1 dS dS_deg) =
            mkP 1 1 (MvPolynomial.X 0) (awayPoly_X_mem 0) := by
          dsimp [algL1]; rw [chartE_symm_d]; simp [awayPolyEquiv, awayPolyHom, Fin.succAbove]
        refine specMap_awayι_eq_of_cross gradingAS dS_deg eS_deg _ _
          (awayMap_zeroAS_P1 algL0 algL1)
          (by
            change HomogeneousLocalization.awayMap (homGr 2) (awayPoly_X_mem 1) rfl
                (algL0 (mkAS dS_deg 1 eS eS_deg)) *
              HomogeneousLocalization.awayMap (homGr 2) (awayPoly_X_mem 0) (mul_comm _ _)
                (algL1 (mkAS eS_deg 1 dS dS_deg)) = 1
            rw [hl0_e, hl1_d]; exact awayMap_P1_inv)
          zeroEquivAS.symm.toRingHom chartD (awayAS_C_eq_fromZero chartD)
          ![bS, eS] (fun r => by fin_cases r; exact bS_deg; exact eS_deg)
          (fun r => by fin_cases r; exact chartD_X0; exact chartD_X1)
          (fun r => by
            fin_cases r
            · have h0 : algL0 (mkAS dS_deg 1 bS bS_deg) = 0 := by
                dsimp [algL0]; rw [chartD_symm_b]; simp
              have h1 : algL1 (mkAS eS_deg 1 bS bS_deg) = 0 := by
                dsimp [algL1]; rw [chartE_symm_b]; simp
              change HomogeneousLocalization.awayMap (homGr 2) (awayPoly_X_mem 1) rfl
                  (algL0 (mkAS dS_deg 1 bS bS_deg)) * _ =
                HomogeneousLocalization.awayMap (homGr 2) (awayPoly_X_mem 0) (mul_comm _ _)
                  (algL1 (mkAS eS_deg 1 bS bS_deg))
              rw [h0, h1, map_zero, map_zero, zero_mul]
            · change HomogeneousLocalization.awayMap (homGr 2) (awayPoly_X_mem 1) rfl
                  (algL0 (mkAS dS_deg 1 eS eS_deg)) *
                HomogeneousLocalization.awayMap (homGr 2) (awayPoly_X_mem 0) (mul_comm _ _)
                  (algL1 (mkAS eS_deg 1 dS dS_deg)) =
                HomogeneousLocalization.awayMap (homGr 2) (awayPoly_X_mem 0) (mul_comm _ _)
                  (algL1 (mkAS eS_deg 1 eS eS_deg))
              rw [hl0_e, hl1_d, mkAS_div_self eS_deg, map_one, map_one]
              exact awayMap_P1_inv)
      fin_cases i <;> fin_cases j
      · congr 1; rw [← cancel_mono (openCoverP1_away.f 0)]; exact pullback.condition
      · exact h01
      · rw [← cancel_epi (pullbackSymmetry _ _).hom, pullbackSymmetry_hom_comp_fst_assoc,
          pullbackSymmetry_hom_comp_snd_assoc]
        exact h01.symm
      · congr 1; rw [← cancel_mono (openCoverP1_away.f 1)]; exact pullback.condition)

/-- `ιH : P1 ⟶ S` (pullback of line `{x₂ = 0}` avoiding `p0`, `H = {c=e=0}`):
`D_+(x₀) → D_+(a)` via `(u_a, v_a) ↦ (t, 0)`, `D_+(x₁) → D_+(d)` via `(u_d, v_d) ↦ (s, 0)`. -/
private def algH0 : HomogeneousLocalization.Away gradingAS aS →ₐ[ℂ]
    HomogeneousLocalization.Away (homGr 2) (MvPolynomial.X 0) :=
  ((awayPolyEquiv (k := 1) 0).toAlgHom.comp
    (MvPolynomial.aeval ![MvPolynomial.X 0, 0])).comp chartA.symm.toAlgHom

private def algH1 : HomogeneousLocalization.Away gradingAS dS →ₐ[ℂ]
    HomogeneousLocalization.Away (homGr 2) (MvPolynomial.X 1) :=
  ((awayPolyEquiv (k := 1) 1).toAlgHom.comp
    (MvPolynomial.aeval ![MvPolynomial.X 0, 0])).comp chartD.symm.toAlgHom

private def ιH : P1 ⟶ S :=
  openCoverP1_away.glueMorphisms
    (fun j => match j with
      | 0 => Spec.map (CommRingCat.ofHom algH0.toRingHom) ≫
          Proj.awayι gradingAS aS aS_deg (by omega)
      | 1 => Spec.map (CommRingCat.ofHom algH1.toRingHom) ≫
          Proj.awayι gradingAS dS dS_deg (by omega))
    (fun i j => by
      have h01 : pullback.fst (openCoverP1_away.f 0) (openCoverP1_away.f 1) ≫
          (Spec.map (CommRingCat.ofHom algH0.toRingHom) ≫
            Proj.awayι gradingAS aS aS_deg (by omega)) =
          pullback.snd (openCoverP1_away.f 0) (openCoverP1_away.f 1) ≫
          (Spec.map (CommRingCat.ofHom algH1.toRingHom) ≫
            Proj.awayι gradingAS dS dS_deg (by omega)) := by
        let eIso := Proj.pullbackAwayιIso (homGr 2) (awayPoly_X_mem 0) (by omega)
          (awayPoly_X_mem 1) (by omega) rfl
        rw [← cancel_epi eIso.inv,
          Proj.pullbackAwayιIso_inv_fst_assoc, Proj.pullbackAwayιIso_inv_snd_assoc,
          ← Category.assoc, ← Spec.map_comp, ← Category.assoc, ← Spec.map_comp]
        have hh0_b : algH0 (mkAS aS_deg 1 bS bS_deg) =
            mkP 0 1 (MvPolynomial.X 1) (awayPoly_X_mem 1) := by
          dsimp [algH0]; rw [chartA_symm_b]; simp [awayPolyEquiv, awayPolyHom, Fin.succAbove]
        have hh1_b : algH1 (mkAS dS_deg 1 bS bS_deg) =
            mkP 1 1 (MvPolynomial.X 0) (awayPoly_X_mem 0) := by
          dsimp [algH1]; rw [chartD_symm_b]; simp [awayPolyEquiv, awayPolyHom, Fin.succAbove]
        have hh0_d : algH0 (mkAS aS_deg 1 dS dS_deg) =
            mkP 0 1 (MvPolynomial.X 1) (awayPoly_X_mem 1) ^ 2 := by
          dsimp [algH0]; rw [chartA_symm_d]; simp [awayPolyEquiv, awayPolyHom, Fin.succAbove]
        have hh1_a : algH1 (mkAS dS_deg 1 aS aS_deg) =
            mkP 1 1 (MvPolynomial.X 0) (awayPoly_X_mem 0) ^ 2 := by
          dsimp [algH1]; rw [chartD_symm_a]; simp [awayPolyEquiv, awayPolyHom, Fin.succAbove]
        have hsq : HomogeneousLocalization.awayMap (homGr 2) (awayPoly_X_mem 1) rfl
              (mkP 0 1 (MvPolynomial.X 1) (awayPoly_X_mem 1) ^ 2) *
            HomogeneousLocalization.awayMap (homGr 2) (awayPoly_X_mem 0) (mul_comm _ _)
              (mkP 1 1 (MvPolynomial.X 0) (awayPoly_X_mem 0) ^ 2) = 1 := by
          rw [map_pow, map_pow, ← mul_pow, awayMap_P1_inv, one_pow]
        refine specMap_awayι_eq_of_cross gradingAS aS_deg dS_deg _ _
          (awayMap_zeroAS_P1 algH0 algH1)
          (by
            change HomogeneousLocalization.awayMap (homGr 2) (awayPoly_X_mem 1) rfl
                (algH0 (mkAS aS_deg 1 dS dS_deg)) *
              HomogeneousLocalization.awayMap (homGr 2) (awayPoly_X_mem 0) (mul_comm _ _)
                (algH1 (mkAS dS_deg 1 aS aS_deg)) = 1
            rw [hh0_d, hh1_a]; exact hsq)
          zeroEquivAS.symm.toRingHom chartA (awayAS_C_eq_fromZero chartA)
          ![bS, cS] (fun r => by fin_cases r; exact bS_deg; exact cS_deg)
          (fun r => by fin_cases r; exact chartA_X0; exact chartA_X1)
          (fun r => by
            fin_cases r
            · change HomogeneousLocalization.awayMap (homGr 2) (awayPoly_X_mem 1) rfl
                  (algH0 (mkAS aS_deg 1 bS bS_deg)) *
                HomogeneousLocalization.awayMap (homGr 2) (awayPoly_X_mem 0) (mul_comm _ _)
                  (algH1 (mkAS dS_deg 1 aS aS_deg)) =
                HomogeneousLocalization.awayMap (homGr 2) (awayPoly_X_mem 0) (mul_comm _ _)
                  (algH1 (mkAS dS_deg 1 bS bS_deg))
              rw [hh0_b, hh1_a, hh1_b, map_pow, sq, ← mul_assoc, awayMap_P1_inv, one_mul]
            · have h0 : algH0 (mkAS aS_deg 1 cS cS_deg) = 0 := by
                dsimp [algH0]; rw [chartA_symm_c]; simp
              have h1 : algH1 (mkAS dS_deg 1 cS cS_deg) = 0 := by
                dsimp [algH1]; rw [chartD_symm_c]; simp
              change HomogeneousLocalization.awayMap (homGr 2) (awayPoly_X_mem 1) rfl
                  (algH0 (mkAS aS_deg 1 cS cS_deg)) * _ =
                HomogeneousLocalization.awayMap (homGr 2) (awayPoly_X_mem 0) (mul_comm _ _)
                  (algH1 (mkAS dS_deg 1 cS cS_deg))
              rw [h0, h1, map_zero, map_zero, zero_mul])
      fin_cases i <;> fin_cases j
      · congr 1; rw [← cancel_mono (openCoverP1_away.f 0)]; exact pullback.condition
      · exact h01
      · rw [← cancel_epi (pullbackSymmetry _ _).hom, pullbackSymmetry_hom_comp_fst_assoc,
          pullbackSymmetry_hom_comp_snd_assoc]
        exact h01.symm
      · congr 1; rw [← cancel_mono (openCoverP1_away.f 1)]; exact pullback.condition)

private lemma chartPoly_ιE_0 : chartPoly 0 ≫ ιE =
    Spec.map (CommRingCat.ofHom
      (MvPolynomial.aeval ![0, MvPolynomial.X 0] : Poly 2 →ₐ[ℂ] Poly 1).toRingHom) ≫
      chartSIso 2 := by
  change Spec.map (CommRingCat.ofHom (awayPolyEquiv (k := 1) 0).symm.toRingHom) ≫
      openCoverP1_away.f 0 ≫ ιE = _
  unfold ιE
  rw [openCoverP1_away.ι_glueMorphisms _ _ 0]
  dsimp [chartSIso]
  rw [← Category.assoc, ← Spec.map_comp, ← Category.assoc, ← Spec.map_comp]
  congr 1; congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro z
  exact (awayPolyEquiv (k := 1) 0).symm_apply_apply _

private lemma chartPoly_ιE_1 : chartPoly 1 ≫ ιE =
    Spec.map (CommRingCat.ofHom
      (MvPolynomial.aeval ![MvPolynomial.X 0, 0] : Poly 2 →ₐ[ℂ] Poly 1).toRingHom) ≫
      chartSIso 3 := by
  change Spec.map (CommRingCat.ofHom (awayPolyEquiv (k := 1) 1).symm.toRingHom) ≫
      openCoverP1_away.f 1 ≫ ιE = _
  unfold ιE
  rw [openCoverP1_away.ι_glueMorphisms _ _ 1]
  dsimp [chartSIso]
  rw [← Category.assoc, ← Spec.map_comp, ← Category.assoc, ← Spec.map_comp]
  congr 1; congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro z
  exact (awayPolyEquiv (k := 1) 1).symm_apply_apply _

private lemma chartPoly_ιL_0 : chartPoly 0 ≫ ιL =
    Spec.map (CommRingCat.ofHom
      (MvPolynomial.aeval ![0, MvPolynomial.X 0] : Poly 2 →ₐ[ℂ] Poly 1).toRingHom) ≫
      chartSIso 1 := by
  change Spec.map (CommRingCat.ofHom (awayPolyEquiv (k := 1) 0).symm.toRingHom) ≫
      openCoverP1_away.f 0 ≫ ιL = _
  unfold ιL
  rw [openCoverP1_away.ι_glueMorphisms _ _ 0]
  dsimp [chartSIso]
  rw [← Category.assoc, ← Spec.map_comp, ← Category.assoc, ← Spec.map_comp]
  congr 1; congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro z
  exact (awayPolyEquiv (k := 1) 0).symm_apply_apply _

private lemma chartPoly_ιL_1 : chartPoly 1 ≫ ιL =
    Spec.map (CommRingCat.ofHom
      (MvPolynomial.aeval ![0, MvPolynomial.X 0] : Poly 2 →ₐ[ℂ] Poly 1).toRingHom) ≫
      chartSIso 3 := by
  change Spec.map (CommRingCat.ofHom (awayPolyEquiv (k := 1) 1).symm.toRingHom) ≫
      openCoverP1_away.f 1 ≫ ιL = _
  unfold ιL
  rw [openCoverP1_away.ι_glueMorphisms _ _ 1]
  dsimp [chartSIso]
  rw [← Category.assoc, ← Spec.map_comp, ← Category.assoc, ← Spec.map_comp]
  congr 1; congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro z
  exact (awayPolyEquiv (k := 1) 1).symm_apply_apply _

private lemma chartPoly_ιH_0 : chartPoly 0 ≫ ιH =
    Spec.map (CommRingCat.ofHom
      (MvPolynomial.aeval ![MvPolynomial.X 0, 0] : Poly 2 →ₐ[ℂ] Poly 1).toRingHom) ≫
      chartSIso 0 := by
  change Spec.map (CommRingCat.ofHom (awayPolyEquiv (k := 1) 0).symm.toRingHom) ≫
      openCoverP1_away.f 0 ≫ ιH = _
  unfold ιH
  rw [openCoverP1_away.ι_glueMorphisms _ _ 0]
  dsimp [chartSIso]
  rw [← Category.assoc, ← Spec.map_comp, ← Category.assoc, ← Spec.map_comp]
  congr 1; congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro z
  exact (awayPolyEquiv (k := 1) 0).symm_apply_apply _

private lemma chartPoly_ιH_1 : chartPoly 1 ≫ ιH =
    Spec.map (CommRingCat.ofHom
      (MvPolynomial.aeval ![MvPolynomial.X 0, 0] : Poly 2 →ₐ[ℂ] Poly 1).toRingHom) ≫
      chartSIso 1 := by
  change Spec.map (CommRingCat.ofHom (awayPolyEquiv (k := 1) 1).symm.toRingHom) ≫
      openCoverP1_away.f 1 ≫ ιH = _
  unfold ιH
  rw [openCoverP1_away.ι_glueMorphisms _ _ 1]
  dsimp [chartSIso]
  rw [← Category.assoc, ← Spec.map_comp, ← Category.assoc, ← Spec.map_comp]
  congr 1; congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro z
  exact (awayPolyEquiv (k := 1) 1).symm_apply_apply _

private abbrev openCoverP1_poly : P1.OpenCover where
  I₀ := Fin 2
  X _ := Spec (CommRingCat.of (Poly 1))
  f := chartPoly
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨polyCoverP1.hcov, inferInstance⟩

private lemma ιE_comp_sS : ιE ≫ sS = sP1 := by
  refine openCoverP1_poly.hom_ext _ _ fun j => ?_
  dsimp [openCoverP1_poly]; unfold sP1; rw [← Category.assoc, chartPoly_comp j]
  fin_cases j <;> dsimp
  · rw [chartPoly_ιE_0, Category.assoc, chartSIso_comp 2, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro c
    exact (MvPolynomial.aeval _ : Poly 2 →ₐ[ℂ] Poly 1).commutes c
  · rw [chartPoly_ιE_1, Category.assoc, chartSIso_comp 3, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro c
    exact (MvPolynomial.aeval _ : Poly 2 →ₐ[ℂ] Poly 1).commutes c

private lemma ιL_comp_sS : ιL ≫ sS = sP1 := by
  refine openCoverP1_poly.hom_ext _ _ fun j => ?_
  dsimp [openCoverP1_poly]; unfold sP1; rw [← Category.assoc, chartPoly_comp j]
  fin_cases j <;> dsimp
  · rw [chartPoly_ιL_0, Category.assoc, chartSIso_comp 1, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro c
    exact (MvPolynomial.aeval _ : Poly 2 →ₐ[ℂ] Poly 1).commutes c
  · rw [chartPoly_ιL_1, Category.assoc, chartSIso_comp 3, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro c
    exact (MvPolynomial.aeval _ : Poly 2 →ₐ[ℂ] Poly 1).commutes c

private lemma ιH_comp_sS : ιH ≫ sS = sP1 := by
  refine openCoverP1_poly.hom_ext _ _ fun j => ?_
  dsimp [openCoverP1_poly]; unfold sP1; rw [← Category.assoc, chartPoly_comp j]
  fin_cases j <;> dsimp
  · rw [chartPoly_ιH_0, Category.assoc, chartSIso_comp 0, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro c
    exact (MvPolynomial.aeval _ : Poly 2 →ₐ[ℂ] Poly 1).commutes c
  · rw [chartPoly_ιH_1, Category.assoc, chartSIso_comp 1, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro c
    exact (MvPolynomial.aeval _ : Poly 2 →ₐ[ℂ] Poly 1).commutes c

/-- Membership criterion for `awayι`: `awayι f q ∈ basicOpen g ↔ mk f 1 g ∉ q.asIdeal`. -/
private lemma awayι_mem_basicOpen_iff {σ A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {f g : A} (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1)
    (q : PrimeSpectrum (HomogeneousLocalization.Away 𝒜 f)) :
    (Proj.awayι 𝒜 f hf (by omega)).base q ∈ Proj.basicOpen 𝒜 g ↔
      HomogeneousLocalization.Away.mk 𝒜 hf 1 g (by simpa using hg) ∉ q.asIdeal := by
  have hpre := Proj.awayι_preimage_basicOpen 𝒜 hf (by omega) hg (by omega)
  have h1 : q ∈ (Proj.awayι 𝒜 f hf (by omega)) ⁻¹ᵁ Proj.basicOpen 𝒜 g ↔
      q ∈ PrimeSpectrum.basicOpen (HomogeneousLocalization.Away.isLocalizationElem hf hg) := by
    rw [hpre]; rfl
  rw [isLocalizationElem_eq_mk 𝒜 hf hg] at h1
  exact h1

private lemma surj_aeval_0_X : Function.Surjective
    (MvPolynomial.aeval ![0, MvPolynomial.X 0] : Poly 2 →ₐ[ℂ] Poly 1) := fun p =>
  ⟨MvPolynomial.aeval ![MvPolynomial.X 1] p, by
    induction p using MvPolynomial.induction_on with
    | C c => simp
    | add p1 p2 h1 h2 => rw [map_add, map_add, h1, h2]
    | mul_X p i hp =>
      fin_cases i
      rw [map_mul, map_mul, hp, MvPolynomial.aeval_X]
      change _ * MvPolynomial.aeval ![0, MvPolynomial.X 0] (MvPolynomial.X 1) = _
      simp⟩

private lemma surj_aeval_X_0 : Function.Surjective
    (MvPolynomial.aeval ![MvPolynomial.X 0, 0] : Poly 2 →ₐ[ℂ] Poly 1) := fun p =>
  ⟨MvPolynomial.aeval ![MvPolynomial.X 0] p, by
    induction p using MvPolynomial.induction_on with
    | C c => simp
    | add p1 p2 h1 h2 => rw [map_add, map_add, h1, h2]
    | mul_X p i hp =>
      fin_cases i
      rw [map_mul, map_mul, hp, MvPolynomial.aeval_X]
      change _ * MvPolynomial.aeval ![MvPolynomial.X 0, 0] (MvPolynomial.X 0) = _
      simp⟩

/-- Helper: if `f : P1 ⟶ S` sends `chartPoly j` into `chartSIso i` via `Spec.map φ` (surjective)
and `Set.range (chartPoly j) = f ⁻¹' Set.range (chartSIso i)`, then `pullback.snd f (chartSIso i)`
is a closed immersion. -/
private lemma isClosedImmersion_pullback_of_chart {X Y : Scheme.{0}} {f : X ⟶ Y}
    {R T : Type} [CommRing R] [CommRing T]
    (u : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion u]
    (v : Spec (CommRingCat.of T) ⟶ Y) [IsOpenImmersion v]
    (φ : T →+* R) (hsurj : Function.Surjective φ)
    (hcomm : u ≫ f = Spec.map (CommRingCat.ofHom φ) ≫ v)
    (hpre : Set.range u.base = f.base ⁻¹' Set.range v.base) :
    IsClosedImmersion (pullback.snd f v) := by
  have _ : IsOpenImmersion (pullback.fst f v) := inferInstance
  have hrange : Set.range u.base = Set.range (pullback.fst f v).base := by
    rw [hpre]
    ext x; constructor
    · rintro ⟨y, hy⟩
      obtain ⟨z, hzx, _⟩ := Scheme.Pullback.exists_preimage_pullback x y hy.symm
      exact ⟨z, hzx⟩
    · rintro ⟨z, rfl⟩
      exact ⟨(pullback.snd f v).base z, by
        change (pullback.snd f v ≫ v).base z = (pullback.fst f v ≫ f).base z
        rw [pullback.condition]⟩
  let e : Spec (CommRingCat.of R) ≅ pullback f v :=
    IsOpenImmersion.isoOfRangeEq u (pullback.fst f v) hrange
  have he_fst : e.hom ≫ pullback.fst f v = u := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have he_snd : e.hom ≫ pullback.snd f v = Spec.map (CommRingCat.ofHom φ) := by
    rw [← cancel_mono v, Category.assoc, ← pullback.condition, ← Category.assoc, he_fst, hcomm]
  have _ : IsClosedImmersion (Spec.map (CommRingCat.ofHom φ)) :=
    IsClosedImmersion.spec_of_surjective _ hsurj
  have heq : pullback.snd f v = e.inv ≫ Spec.map (CommRingCat.ofHom φ) := by
    rw [← he_snd, Iso.inv_hom_id_assoc]
  rw [heq]
  infer_instance

private lemma isClosedImmersion_pullback_of_disjoint {X Y Z : Scheme.{0}} (f : X ⟶ Y) (v : Z ⟶ Y)
    [IsOpenImmersion v] (hdisj : f.base ⁻¹' Set.range v.base = ∅) :
    IsClosedImmersion (pullback.snd f v) := by
  have _ : IsEmpty (pullback f v : Scheme.{0}) := ⟨fun z => by
    have hmem : (pullback.fst f v).base z ∈ f.base ⁻¹' Set.range v.base := by
      rw [Set.mem_preimage]
      exact ⟨(pullback.snd f v).base z, by
        change (pullback.snd f v ≫ v).base z = (pullback.fst f v ≫ f).base z
        rw [pullback.condition]⟩
    rw [hdisj] at hmem; exact hmem⟩
  infer_instance

private lemma specMap_mem_asIdeal_iff {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B)
    (a : A) (q : Spec (CommRingCat.of B)) :
    a ∈ ((Spec.map (CommRingCat.ofHom φ)).base q).asIdeal ↔ φ a ∈ q.asIdeal := Iff.rfl

private lemma chartSIso_mem_basicOpen_iff (i : Fin 4) (g : AS) (hg : g ∈ gradingAS 1)
    (q : Spec (CommRingCat.of (Poly 2))) :
    (chartSIso i).base q ∈ Proj.basicOpen gradingAS g ↔
      (match i with
        | 0 => chartA.symm (mkAS aS_deg 1 g hg)
        | 1 => chartD.symm (mkAS dS_deg 1 g hg)
        | 2 => chartC.symm (mkAS cS_deg 1 g hg)
        | 3 => chartE.symm (mkAS eS_deg 1 g hg)) ∉ q.asIdeal := by
  fin_cases i
  · exact (awayι_mem_basicOpen_iff gradingAS aS_deg hg _).trans
      (not_congr (specMap_mem_asIdeal_iff chartA.symm.toRingHom _ q))
  · exact (awayι_mem_basicOpen_iff gradingAS dS_deg hg _).trans
      (not_congr (specMap_mem_asIdeal_iff chartD.symm.toRingHom _ q))
  · exact (awayι_mem_basicOpen_iff gradingAS cS_deg hg _).trans
      (not_congr (specMap_mem_asIdeal_iff chartC.symm.toRingHom _ q))
  · exact (awayι_mem_basicOpen_iff gradingAS eS_deg hg _).trans
      (not_congr (specMap_mem_asIdeal_iff chartE.symm.toRingHom _ q))

private lemma chartPoly1_mem_basicOpen_iff (j : Fin 2) (l : Fin 2)
    (q : Spec (CommRingCat.of (Poly 1))) :
    (chartPoly j).base q ∈ Proj.basicOpen (homGr 2) (MvPolynomial.X l) ↔
      (awayPolyEquiv (k := 1) j).symm (mkP j 1 (MvPolynomial.X l) (awayPoly_X_mem l)) ∉
        q.asIdeal := by
  exact (awayι_mem_basicOpen_iff (homGr 2) (awayPoly_X_mem j) (awayPoly_X_mem l) _).trans
    (not_congr (specMap_mem_asIdeal_iff (awayPolyEquiv (k := 1) j).symm.toRingHom _ q))

private lemma chartPoly1_opensRange (j : Fin 2) :
    (chartPoly (k := 1) j).opensRange = Proj.basicOpen (homGr 2) (MvPolynomial.X j) := by
  unfold chartPoly
  have _ : IsIso (Spec.map (CommRingCat.ofHom (awayPolyEquiv (k := 1) j).symm.toRingHom)) :=
    (Scheme.Spec.mapIso (awayPolyEquiv (k := 1) j).symm.toRingEquiv.toCommRingCatIso.op).isIso_hom
  rw [Scheme.Hom.opensRange_comp_of_isIso, Proj.opensRange_awayι]

private lemma ιE_preimage_0 : ιE.base ⁻¹' Set.range (chartSIso 0).base = ∅ := by
  ext x; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
  intro hx
  have hx' : ιE.base x ∈ Proj.basicOpen gradingAS aS := by
    have h0 : ιE.base x ∈ (chartSIso 0).opensRange := hx
    rw [chartSIso_opensRange 0] at h0; exact h0
  obtain ⟨j, q, rfl⟩ : ∃ (j : Fin 2) (q : Spec (CommRingCat.of (Poly 1))),
    (chartPoly j).base q = x := polyCoverP1.hcov x
  fin_cases j
  · have : (chartPoly 0 ≫ ιE).base q ∈ Proj.basicOpen gradingAS aS := hx'
    rw [chartPoly_ιE_0] at this
    have hnm := (chartSIso_mem_basicOpen_iff 2 aS aS_deg _).mp this
    rw [chartC_symm_a] at hnm
    exact hnm ((specMap_mem_asIdeal_iff _ _ q).mpr (by simp))
  · have : (chartPoly 1 ≫ ιE).base q ∈ Proj.basicOpen gradingAS aS := hx'
    rw [chartPoly_ιE_1] at this
    have hnm := (chartSIso_mem_basicOpen_iff 3 aS aS_deg _).mp this
    rw [chartE_symm_a] at hnm
    exact hnm ((specMap_mem_asIdeal_iff _ _ q).mpr (by simp))

private lemma ιE_preimage_1 : ιE.base ⁻¹' Set.range (chartSIso 1).base = ∅ := by
  ext x; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
  intro hx
  have hx' : ιE.base x ∈ Proj.basicOpen gradingAS dS := by
    have h0 : ιE.base x ∈ (chartSIso 1).opensRange := hx
    rw [chartSIso_opensRange 1] at h0; exact h0
  obtain ⟨j, q, rfl⟩ : ∃ (j : Fin 2) (q : Spec (CommRingCat.of (Poly 1))),
    (chartPoly j).base q = x := polyCoverP1.hcov x
  fin_cases j
  · have : (chartPoly 0 ≫ ιE).base q ∈ Proj.basicOpen gradingAS dS := hx'
    rw [chartPoly_ιE_0] at this
    have hnm := (chartSIso_mem_basicOpen_iff 2 dS dS_deg _).mp this
    rw [chartC_symm_d] at hnm
    exact hnm ((specMap_mem_asIdeal_iff _ _ q).mpr (by simp))
  · have : (chartPoly 1 ≫ ιE).base q ∈ Proj.basicOpen gradingAS dS := hx'
    rw [chartPoly_ιE_1] at this
    have hnm := (chartSIso_mem_basicOpen_iff 3 dS dS_deg _).mp this
    rw [chartE_symm_d] at hnm
    exact hnm ((specMap_mem_asIdeal_iff _ _ q).mpr (by simp))

private lemma ιE_preimage_2 : Set.range (chartPoly (k := 1) 0).base =
    ιE.base ⁻¹' Set.range (chartSIso 2).base := by
  ext x; constructor
  · rintro ⟨q, rfl⟩
    change (chartPoly 0 ≫ ιE).base q ∈ Set.range (chartSIso 2).base
    rw [chartPoly_ιE_0]; exact ⟨_, rfl⟩
  · intro hx
    have hx' : ιE.base x ∈ Proj.basicOpen gradingAS cS := by
      have h0 : ιE.base x ∈ (chartSIso 2).opensRange := hx
      rw [chartSIso_opensRange 2] at h0; exact h0
    obtain ⟨j, q, rfl⟩ : ∃ (j : Fin 2) (q : Spec (CommRingCat.of (Poly 1))),
      (chartPoly j).base q = x := polyCoverP1.hcov x
    fin_cases j
    · exact ⟨q, rfl⟩
    · have : (chartPoly 1 ≫ ιE).base q ∈ Proj.basicOpen gradingAS cS := hx'
      rw [chartPoly_ιE_1] at this
      have hnm := (chartSIso_mem_basicOpen_iff 3 cS cS_deg _).mp this
      rw [chartE_symm_c] at hnm
      have hX0 : (MvPolynomial.X 0 : Poly 1) ∉ q.asIdeal := fun hm =>
        hnm (by
          change (MvPolynomial.aeval ![MvPolynomial.X 0, 0] (MvPolynomial.X 0)) ∈ q.asIdeal
          simpa using hm)
      have hmem : (chartPoly (k := 1) 1).base q ∈
          Proj.basicOpen (homGr 2) (MvPolynomial.X 0) := by
        rw [chartPoly1_mem_basicOpen_iff]
        have heq : (awayPolyEquiv (k := 1) 1).symm
            (mkP 1 1 (MvPolynomial.X 0) (awayPoly_X_mem 0)) = MvPolynomial.X 0 := by
          have h : (awayPolyEquiv (k := 1) 1) (MvPolynomial.X 0) =
              mkP 1 1 (MvPolynomial.X 0) (awayPoly_X_mem 0) := by
            change awayPolyHom 1 (MvPolynomial.X 0) = _; simp [awayPolyHom, Fin.succAbove]
          rw [← h, AlgEquiv.symm_apply_apply]
        rwa [heq]
      change _ ∈ (chartPoly (k := 1) 0).opensRange; rwa [chartPoly1_opensRange 0]

private lemma ιE_preimage_3 : Set.range (chartPoly (k := 1) 1).base =
    ιE.base ⁻¹' Set.range (chartSIso 3).base := by
  ext x; constructor
  · rintro ⟨q, rfl⟩
    change (chartPoly 1 ≫ ιE).base q ∈ Set.range (chartSIso 3).base
    rw [chartPoly_ιE_1]; exact ⟨_, rfl⟩
  · intro hx
    have hx' : ιE.base x ∈ Proj.basicOpen gradingAS eS := by
      have h0 : ιE.base x ∈ (chartSIso 3).opensRange := hx
      rw [chartSIso_opensRange 3] at h0; exact h0
    obtain ⟨j, q, rfl⟩ : ∃ (j : Fin 2) (q : Spec (CommRingCat.of (Poly 1))),
      (chartPoly j).base q = x := polyCoverP1.hcov x
    fin_cases j
    · have : (chartPoly 0 ≫ ιE).base q ∈ Proj.basicOpen gradingAS eS := hx'
      rw [chartPoly_ιE_0] at this
      have hnm := (chartSIso_mem_basicOpen_iff 2 eS eS_deg _).mp this
      rw [chartC_symm_e] at hnm
      have hX0 : (MvPolynomial.X 0 : Poly 1) ∉ q.asIdeal := fun hm =>
        hnm (by
          change (MvPolynomial.aeval ![0, MvPolynomial.X 0] (MvPolynomial.X 1)) ∈ q.asIdeal
          simpa using hm)
      have hmem : (chartPoly (k := 1) 0).base q ∈
          Proj.basicOpen (homGr 2) (MvPolynomial.X 1) := by
        rw [chartPoly1_mem_basicOpen_iff]
        have heq : (awayPolyEquiv (k := 1) 0).symm
            (mkP 0 1 (MvPolynomial.X 1) (awayPoly_X_mem 1)) = MvPolynomial.X 0 := by
          have h : (awayPolyEquiv (k := 1) 0) (MvPolynomial.X 0) =
              mkP 0 1 (MvPolynomial.X 1) (awayPoly_X_mem 1) := by
            change awayPolyHom 0 (MvPolynomial.X 0) = _; simp [awayPolyHom, Fin.succAbove]
          rw [← h, AlgEquiv.symm_apply_apply]
        rwa [heq]
      change _ ∈ (chartPoly (k := 1) 1).opensRange; rwa [chartPoly1_opensRange 1]
    · exact ⟨q, rfl⟩

private lemma ιL_preimage_0 : ιL.base ⁻¹' Set.range (chartSIso 0).base = ∅ := by
  ext x; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
  intro hx
  have hx' : ιL.base x ∈ Proj.basicOpen gradingAS aS := by
    have h0 : ιL.base x ∈ (chartSIso 0).opensRange := hx
    rw [chartSIso_opensRange 0] at h0; exact h0
  obtain ⟨j, q, rfl⟩ : ∃ (j : Fin 2) (q : Spec (CommRingCat.of (Poly 1))),
    (chartPoly j).base q = x := polyCoverP1.hcov x
  fin_cases j
  · have : (chartPoly 0 ≫ ιL).base q ∈ Proj.basicOpen gradingAS aS := hx'
    rw [chartPoly_ιL_0] at this
    have hnm := (chartSIso_mem_basicOpen_iff 1 aS aS_deg _).mp this
    rw [chartD_symm_a] at hnm
    exact hnm ((specMap_mem_asIdeal_iff _ _ q).mpr (by simp))
  · have : (chartPoly 1 ≫ ιL).base q ∈ Proj.basicOpen gradingAS aS := hx'
    rw [chartPoly_ιL_1] at this
    have hnm := (chartSIso_mem_basicOpen_iff 3 aS aS_deg _).mp this
    rw [chartE_symm_a] at hnm
    exact hnm ((specMap_mem_asIdeal_iff _ _ q).mpr (by simp))

private lemma ιL_preimage_2 : ιL.base ⁻¹' Set.range (chartSIso 2).base = ∅ := by
  ext x; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
  intro hx
  have hx' : ιL.base x ∈ Proj.basicOpen gradingAS cS := by
    have h0 : ιL.base x ∈ (chartSIso 2).opensRange := hx
    rw [chartSIso_opensRange 2] at h0; exact h0
  obtain ⟨j, q, rfl⟩ : ∃ (j : Fin 2) (q : Spec (CommRingCat.of (Poly 1))),
    (chartPoly j).base q = x := polyCoverP1.hcov x
  fin_cases j
  · have : (chartPoly 0 ≫ ιL).base q ∈ Proj.basicOpen gradingAS cS := hx'
    rw [chartPoly_ιL_0] at this
    have hnm := (chartSIso_mem_basicOpen_iff 1 cS cS_deg _).mp this
    rw [chartD_symm_c] at hnm
    exact hnm ((specMap_mem_asIdeal_iff _ _ q).mpr (by simp))
  · have : (chartPoly 1 ≫ ιL).base q ∈ Proj.basicOpen gradingAS cS := hx'
    rw [chartPoly_ιL_1] at this
    have hnm := (chartSIso_mem_basicOpen_iff 3 cS cS_deg _).mp this
    rw [chartE_symm_c] at hnm
    exact hnm ((specMap_mem_asIdeal_iff _ _ q).mpr (by simp))

private lemma ιL_preimage_1 : Set.range (chartPoly (k := 1) 0).base =
    ιL.base ⁻¹' Set.range (chartSIso 1).base := by
  ext x; constructor
  · rintro ⟨q, rfl⟩
    change (chartPoly 0 ≫ ιL).base q ∈ Set.range (chartSIso 1).base
    rw [chartPoly_ιL_0]; exact ⟨_, rfl⟩
  · intro hx
    have hx' : ιL.base x ∈ Proj.basicOpen gradingAS dS := by
      have h0 : ιL.base x ∈ (chartSIso 1).opensRange := hx
      rw [chartSIso_opensRange 1] at h0; exact h0
    obtain ⟨j, q, rfl⟩ : ∃ (j : Fin 2) (q : Spec (CommRingCat.of (Poly 1))),
      (chartPoly j).base q = x := polyCoverP1.hcov x
    fin_cases j
    · exact ⟨q, rfl⟩
    · have : (chartPoly 1 ≫ ιL).base q ∈ Proj.basicOpen gradingAS dS := hx'
      rw [chartPoly_ιL_1] at this
      have hnm := (chartSIso_mem_basicOpen_iff 3 dS dS_deg _).mp this
      rw [chartE_symm_d] at hnm
      have hX0 : (MvPolynomial.X 0 : Poly 1) ∉ q.asIdeal := fun hm =>
        hnm (by
          change (MvPolynomial.aeval ![0, MvPolynomial.X 0] (MvPolynomial.X 1)) ∈ q.asIdeal
          simpa using hm)
      have hmem : (chartPoly (k := 1) 1).base q ∈
          Proj.basicOpen (homGr 2) (MvPolynomial.X 0) := by
        rw [chartPoly1_mem_basicOpen_iff]
        have heq : (awayPolyEquiv (k := 1) 1).symm
            (mkP 1 1 (MvPolynomial.X 0) (awayPoly_X_mem 0)) = MvPolynomial.X 0 := by
          have h : (awayPolyEquiv (k := 1) 1) (MvPolynomial.X 0) =
              mkP 1 1 (MvPolynomial.X 0) (awayPoly_X_mem 0) := by
            change awayPolyHom 1 (MvPolynomial.X 0) = _; simp [awayPolyHom, Fin.succAbove]
          rw [← h, AlgEquiv.symm_apply_apply]
        rwa [heq]
      change _ ∈ (chartPoly (k := 1) 0).opensRange; rwa [chartPoly1_opensRange 0]

private lemma ιL_preimage_3 : Set.range (chartPoly (k := 1) 1).base =
    ιL.base ⁻¹' Set.range (chartSIso 3).base := by
  ext x; constructor
  · rintro ⟨q, rfl⟩
    change (chartPoly 1 ≫ ιL).base q ∈ Set.range (chartSIso 3).base
    rw [chartPoly_ιL_1]; exact ⟨_, rfl⟩
  · intro hx
    have hx' : ιL.base x ∈ Proj.basicOpen gradingAS eS := by
      have h0 : ιL.base x ∈ (chartSIso 3).opensRange := hx
      rw [chartSIso_opensRange 3] at h0; exact h0
    obtain ⟨j, q, rfl⟩ : ∃ (j : Fin 2) (q : Spec (CommRingCat.of (Poly 1))),
      (chartPoly j).base q = x := polyCoverP1.hcov x
    fin_cases j
    · have : (chartPoly 0 ≫ ιL).base q ∈ Proj.basicOpen gradingAS eS := hx'
      rw [chartPoly_ιL_0] at this
      have hnm := (chartSIso_mem_basicOpen_iff 1 eS eS_deg _).mp this
      rw [chartD_symm_e] at hnm
      have hX0 : (MvPolynomial.X 0 : Poly 1) ∉ q.asIdeal := fun hm =>
        hnm (by
          change (MvPolynomial.aeval ![0, MvPolynomial.X 0] (MvPolynomial.X 1)) ∈ q.asIdeal
          simpa using hm)
      have hmem : (chartPoly (k := 1) 0).base q ∈
          Proj.basicOpen (homGr 2) (MvPolynomial.X 1) := by
        rw [chartPoly1_mem_basicOpen_iff]
        have heq : (awayPolyEquiv (k := 1) 0).symm
            (mkP 0 1 (MvPolynomial.X 1) (awayPoly_X_mem 1)) = MvPolynomial.X 0 := by
          have h : (awayPolyEquiv (k := 1) 0) (MvPolynomial.X 0) =
              mkP 0 1 (MvPolynomial.X 1) (awayPoly_X_mem 1) := by
            change awayPolyHom 0 (MvPolynomial.X 0) = _; simp [awayPolyHom, Fin.succAbove]
          rw [← h, AlgEquiv.symm_apply_apply]
        rwa [heq]
      change _ ∈ (chartPoly (k := 1) 1).opensRange; rwa [chartPoly1_opensRange 1]
    · exact ⟨q, rfl⟩

private lemma ιH_preimage_2 : ιH.base ⁻¹' Set.range (chartSIso 2).base = ∅ := by
  ext x; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
  intro hx
  have hx' : ιH.base x ∈ Proj.basicOpen gradingAS cS := by
    have h0 : ιH.base x ∈ (chartSIso 2).opensRange := hx
    rw [chartSIso_opensRange 2] at h0; exact h0
  obtain ⟨j, q, rfl⟩ : ∃ (j : Fin 2) (q : Spec (CommRingCat.of (Poly 1))),
    (chartPoly j).base q = x := polyCoverP1.hcov x
  fin_cases j
  · have : (chartPoly 0 ≫ ιH).base q ∈ Proj.basicOpen gradingAS cS := hx'
    rw [chartPoly_ιH_0] at this
    have hnm := (chartSIso_mem_basicOpen_iff 0 cS cS_deg _).mp this
    rw [chartA_symm_c] at hnm
    exact hnm ((specMap_mem_asIdeal_iff _ _ q).mpr (by simp))
  · have : (chartPoly 1 ≫ ιH).base q ∈ Proj.basicOpen gradingAS cS := hx'
    rw [chartPoly_ιH_1] at this
    have hnm := (chartSIso_mem_basicOpen_iff 1 cS cS_deg _).mp this
    rw [chartD_symm_c] at hnm
    exact hnm ((specMap_mem_asIdeal_iff _ _ q).mpr (by simp))

private lemma ιH_preimage_3 : ιH.base ⁻¹' Set.range (chartSIso 3).base = ∅ := by
  ext x; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
  intro hx
  have hx' : ιH.base x ∈ Proj.basicOpen gradingAS eS := by
    have h0 : ιH.base x ∈ (chartSIso 3).opensRange := hx
    rw [chartSIso_opensRange 3] at h0; exact h0
  obtain ⟨j, q, rfl⟩ : ∃ (j : Fin 2) (q : Spec (CommRingCat.of (Poly 1))),
    (chartPoly j).base q = x := polyCoverP1.hcov x
  fin_cases j
  · have : (chartPoly 0 ≫ ιH).base q ∈ Proj.basicOpen gradingAS eS := hx'
    rw [chartPoly_ιH_0] at this
    have hnm := (chartSIso_mem_basicOpen_iff 0 eS eS_deg _).mp this
    rw [chartA_symm_e] at hnm
    exact hnm ((specMap_mem_asIdeal_iff _ _ q).mpr (by simp))
  · have : (chartPoly 1 ≫ ιH).base q ∈ Proj.basicOpen gradingAS eS := hx'
    rw [chartPoly_ιH_1] at this
    have hnm := (chartSIso_mem_basicOpen_iff 1 eS eS_deg _).mp this
    rw [chartD_symm_e] at hnm
    exact hnm ((specMap_mem_asIdeal_iff _ _ q).mpr (by simp))

private lemma ιH_preimage_0 : Set.range (chartPoly (k := 1) 0).base =
    ιH.base ⁻¹' Set.range (chartSIso 0).base := by
  ext x; constructor
  · rintro ⟨q, rfl⟩
    change (chartPoly 0 ≫ ιH).base q ∈ Set.range (chartSIso 0).base
    rw [chartPoly_ιH_0]; exact ⟨_, rfl⟩
  · intro hx
    have hx' : ιH.base x ∈ Proj.basicOpen gradingAS aS := by
      have h0 : ιH.base x ∈ (chartSIso 0).opensRange := hx
      rw [chartSIso_opensRange 0] at h0; exact h0
    obtain ⟨j, q, rfl⟩ : ∃ (j : Fin 2) (q : Spec (CommRingCat.of (Poly 1))),
      (chartPoly j).base q = x := polyCoverP1.hcov x
    fin_cases j
    · exact ⟨q, rfl⟩
    · have : (chartPoly 1 ≫ ιH).base q ∈ Proj.basicOpen gradingAS aS := hx'
      rw [chartPoly_ιH_1] at this
      have hnm := (chartSIso_mem_basicOpen_iff 1 aS aS_deg _).mp this
      rw [chartD_symm_a] at hnm
      have hX0 : (MvPolynomial.X 0 : Poly 1) ∉ q.asIdeal := fun hm =>
        hnm (by
          change (MvPolynomial.aeval ![MvPolynomial.X 0, 0] (MvPolynomial.X 0 ^ 2)) ∈ q.asIdeal
          simp only [map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero]
          exact Ideal.pow_mem_of_mem _ hm 2 (by omega))
      have hmem : (chartPoly (k := 1) 1).base q ∈
          Proj.basicOpen (homGr 2) (MvPolynomial.X 0) := by
        rw [chartPoly1_mem_basicOpen_iff]
        have heq : (awayPolyEquiv (k := 1) 1).symm
            (mkP 1 1 (MvPolynomial.X 0) (awayPoly_X_mem 0)) = MvPolynomial.X 0 := by
          have h : (awayPolyEquiv (k := 1) 1) (MvPolynomial.X 0) =
              mkP 1 1 (MvPolynomial.X 0) (awayPoly_X_mem 0) := by
            change awayPolyHom 1 (MvPolynomial.X 0) = _; simp [awayPolyHom, Fin.succAbove]
          rw [← h, AlgEquiv.symm_apply_apply]
        rwa [heq]
      change _ ∈ (chartPoly (k := 1) 0).opensRange; rwa [chartPoly1_opensRange 0]

private lemma ιH_preimage_1 : Set.range (chartPoly (k := 1) 1).base =
    ιH.base ⁻¹' Set.range (chartSIso 1).base := by
  ext x; constructor
  · rintro ⟨q, rfl⟩
    change (chartPoly 1 ≫ ιH).base q ∈ Set.range (chartSIso 1).base
    rw [chartPoly_ιH_1]; exact ⟨_, rfl⟩
  · intro hx
    have hx' : ιH.base x ∈ Proj.basicOpen gradingAS dS := by
      have h0 : ιH.base x ∈ (chartSIso 1).opensRange := hx
      rw [chartSIso_opensRange 1] at h0; exact h0
    obtain ⟨j, q, rfl⟩ : ∃ (j : Fin 2) (q : Spec (CommRingCat.of (Poly 1))),
      (chartPoly j).base q = x := polyCoverP1.hcov x
    fin_cases j
    · have : (chartPoly 0 ≫ ιH).base q ∈ Proj.basicOpen gradingAS dS := hx'
      rw [chartPoly_ιH_0] at this
      have hnm := (chartSIso_mem_basicOpen_iff 0 dS dS_deg _).mp this
      rw [chartA_symm_d] at hnm
      have hX0 : (MvPolynomial.X 0 : Poly 1) ∉ q.asIdeal := fun hm =>
        hnm (by
          change (MvPolynomial.aeval ![MvPolynomial.X 0, 0] (MvPolynomial.X 0 ^ 2)) ∈ q.asIdeal
          simp only [map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero]
          exact Ideal.pow_mem_of_mem _ hm 2 (by omega))
      have hmem : (chartPoly (k := 1) 0).base q ∈
          Proj.basicOpen (homGr 2) (MvPolynomial.X 1) := by
        rw [chartPoly1_mem_basicOpen_iff]
        have heq : (awayPolyEquiv (k := 1) 0).symm
            (mkP 0 1 (MvPolynomial.X 1) (awayPoly_X_mem 1)) = MvPolynomial.X 0 := by
          have h : (awayPolyEquiv (k := 1) 0) (MvPolynomial.X 0) =
              mkP 0 1 (MvPolynomial.X 1) (awayPoly_X_mem 1) := by
            change awayPolyHom 0 (MvPolynomial.X 0) = _; simp [awayPolyHom, Fin.succAbove]
          rw [← h, AlgEquiv.symm_apply_apply]
        rwa [heq]
      change _ ∈ (chartPoly (k := 1) 1).opensRange; rwa [chartPoly1_opensRange 1]
    · exact ⟨q, rfl⟩

private instance isClosedImmersion_ιE : IsClosedImmersion ιE := by
  refine IsZariskiLocalAtTarget.of_openCover openCoverS_poly fun i => ?_
  change IsClosedImmersion (pullback.snd _ (chartSIso i))
  fin_cases i
  · exact isClosedImmersion_pullback_of_disjoint ιE (chartSIso 0) ιE_preimage_0
  · exact isClosedImmersion_pullback_of_disjoint ιE (chartSIso 1) ιE_preimage_1
  · exact isClosedImmersion_pullback_of_chart (chartPoly 0) (chartSIso 2) _ surj_aeval_0_X
      chartPoly_ιE_0 ιE_preimage_2
  · exact isClosedImmersion_pullback_of_chart (chartPoly 1) (chartSIso 3) _ surj_aeval_X_0
      chartPoly_ιE_1 ιE_preimage_3

private instance isClosedImmersion_ιL : IsClosedImmersion ιL := by
  refine IsZariskiLocalAtTarget.of_openCover openCoverS_poly fun i => ?_
  change IsClosedImmersion (pullback.snd _ (chartSIso i))
  fin_cases i
  · exact isClosedImmersion_pullback_of_disjoint ιL (chartSIso 0) ιL_preimage_0
  · exact isClosedImmersion_pullback_of_chart (chartPoly 0) (chartSIso 1) _ surj_aeval_0_X
      chartPoly_ιL_0 ιL_preimage_1
  · exact isClosedImmersion_pullback_of_disjoint ιL (chartSIso 2) ιL_preimage_2
  · exact isClosedImmersion_pullback_of_chart (chartPoly 1) (chartSIso 3) _ surj_aeval_0_X
      chartPoly_ιL_1 ιL_preimage_3

private instance isClosedImmersion_ιH : IsClosedImmersion ιH := by
  refine IsZariskiLocalAtTarget.of_openCover openCoverS_poly fun i => ?_
  change IsClosedImmersion (pullback.snd _ (chartSIso i))
  fin_cases i
  · exact isClosedImmersion_pullback_of_chart (chartPoly 0) (chartSIso 0) _ surj_aeval_X_0
      chartPoly_ιH_0 ιH_preimage_0
  · exact isClosedImmersion_pullback_of_chart (chartPoly 1) (chartSIso 1) _ surj_aeval_X_0
      chartPoly_ιH_1 ιH_preimage_1
  · exact isClosedImmersion_pullback_of_disjoint ιH (chartSIso 2) ιH_preimage_2
  · exact isClosedImmersion_pullback_of_disjoint ιH (chartSIso 3) ιH_preimage_3

/-! ### Part 8: `π_sch = bl × bl`, general fibers over dense open `U`, special fiber `E × E`, and
transverse intersections with `H × H`, `H × L`, `L × H`, `L × L` -/

/-- Helper: product morphism `f ×_ℂ g : pullback s₁ s₂ ⟶ pullback t₁ t₂`. -/
private abbrev prodMapC {A₁ A₂ B₁ B₂ : Scheme.{0}}
    {s₁ : A₁ ⟶ specC} {s₂ : A₂ ⟶ specC} {t₁ : B₁ ⟶ specC} {t₂ : B₂ ⟶ specC}
    (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) (hf : f ≫ t₁ = s₁) (hg : g ≫ t₂ = s₂) :
    pullback s₁ s₂ ⟶ pullback t₁ t₂ :=
  pullback.map s₁ s₂ t₁ t₂ f g (𝟙 specC)
    (by rw [hf, Category.comp_id]) (by rw [hg, Category.comp_id])

private lemma prodMapC_fst {A₁ A₂ B₁ B₂ : Scheme.{0}}
    {s₁ : A₁ ⟶ specC} {s₂ : A₂ ⟶ specC} {t₁ : B₁ ⟶ specC} {t₂ : B₂ ⟶ specC}
    (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) (hf : f ≫ t₁ = s₁) (hg : g ≫ t₂ = s₂) :
    prodMapC f g hf hg ≫ pullback.fst t₁ t₂ = pullback.fst s₁ s₂ ≫ f :=
  pullback.lift_fst _ _ _

private lemma prodMapC_snd {A₁ A₂ B₁ B₂ : Scheme.{0}}
    {s₁ : A₁ ⟶ specC} {s₂ : A₂ ⟶ specC} {t₁ : B₁ ⟶ specC} {t₂ : B₂ ⟶ specC}
    (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) (hf : f ≫ t₁ = s₁) (hg : g ≫ t₂ = s₂) :
    prodMapC f g hf hg ≫ pullback.snd t₁ t₂ = pullback.snd s₁ s₂ ≫ g :=
  pullback.lift_snd _ _ _

/-- If `f : A₁ ⟶ B₁` and `g : A₂ ⟶ B₂` are closed immersions over `specC`, then
`prodMapC f g` is a closed immersion. -/
private lemma isClosedImmersion_prodMapC {A₁ A₂ B₁ B₂ : Scheme.{0}}
    {s₁ : A₁ ⟶ specC} {s₂ : A₂ ⟶ specC} {t₁ : B₁ ⟶ specC} {t₂ : B₂ ⟶ specC}
    (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) [IsClosedImmersion f] [IsClosedImmersion g]
    (hf : f ≫ t₁ = s₁) (hg : g ≫ t₂ = s₂) :
    IsClosedImmersion (prodMapC f g hf hg) := by
  let m1 : pullback s₁ s₂ ⟶ pullback t₁ s₂ :=
    prodMapC f (𝟙 A₂) hf (Category.id_comp s₂)
  let m2 : pullback t₁ s₂ ⟶ pullback t₁ t₂ :=
    prodMapC (𝟙 B₁) g (Category.id_comp t₁) hg
  have hfac : prodMapC f g hf hg = m1 ≫ m2 := by
    apply pullback.hom_ext
    · rw [prodMapC_fst, Category.assoc, prodMapC_fst, ← Category.assoc, prodMapC_fst,
        Category.comp_id]
    · rw [prodMapC_snd, Category.assoc, prodMapC_snd, ← Category.assoc, prodMapC_snd,
        Category.comp_id]
  have hpb1 : IsClosedImmersion m1 := by
    have hpb : IsPullback m1 (pullback.fst s₁ s₂) (pullback.fst t₁ s₂) f := by
      refine IsPullback.mk ⟨prodMapC_fst _ _ _ _⟩ ⟨PullbackCone.IsLimit.mk _
        (fun s => pullback.lift s.snd (s.fst ≫ pullback.snd t₁ s₂) (by
          rw [← hf, ← Category.assoc, ← s.condition, Category.assoc, pullback.condition,
            Category.assoc]))
        (fun s => by
          apply pullback.hom_ext
          · rw [Category.assoc, prodMapC_fst, ← Category.assoc, pullback.lift_fst, s.condition]
          · rw [Category.assoc, prodMapC_snd, Category.comp_id, pullback.lift_snd])
        (fun s => pullback.lift_fst _ _ _)
        (fun s m hm1 hm2 => by
          apply pullback.hom_ext
          · rw [pullback.lift_fst]; exact hm2
          · rw [pullback.lift_snd]
            have := congrArg (· ≫ pullback.snd t₁ s₂) hm1
            rw [Category.assoc, prodMapC_snd, Category.comp_id] at this
            exact this)⟩
    exact MorphismProperty.of_isPullback hpb.flip inferInstance
  have hpb2 : IsClosedImmersion m2 := by
    have hpb : IsPullback m2 (pullback.snd t₁ s₂) (pullback.snd t₁ t₂) g := by
      refine IsPullback.mk ⟨prodMapC_snd _ _ _ _⟩ ⟨PullbackCone.IsLimit.mk _
        (fun s => pullback.lift (s.fst ≫ pullback.fst t₁ t₂) s.snd (by
          rw [← hg, ← Category.assoc, ← s.condition, Category.assoc, pullback.condition,
            ← Category.assoc]))
        (fun s => by
          apply pullback.hom_ext
          · rw [Category.assoc, prodMapC_fst, Category.comp_id, pullback.lift_fst]
          · rw [Category.assoc, prodMapC_snd, ← Category.assoc, pullback.lift_snd, s.condition])
        (fun s => pullback.lift_snd _ _ _)
        (fun s m hm1 hm2 => by
          apply pullback.hom_ext
          · rw [pullback.lift_fst]
            have := congrArg (· ≫ pullback.fst t₁ t₂) hm1
            rw [Category.assoc, prodMapC_fst, Category.comp_id] at this
            exact this
          · rw [pullback.lift_snd]; exact hm2)⟩
    exact MorphismProperty.of_isPullback hpb.flip inferInstance
  rw [hfac]
  infer_instance

/-- Direct `Fin 4` pullback open cover along `g : Z ⟶ S` (so `I₀` is defeq to `Fin 4`). -/
private abbrev pullbackCoverS {Z : Scheme.{0}} (g : Z ⟶ S) : Z.OpenCover where
  I₀ := Fin 4
  X i := pullback g (chartSIso i)
  f i := pullback.fst g (chartSIso i)
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun z => ?_, inferInstance⟩
    obtain ⟨i, q, hq⟩ : ∃ (i : Fin 4) (q : Spec (CommRingCat.of (Poly 2))),
        (chartSIso i).base q = g.base z := polyCoverS.hcov (g.base z)
    obtain ⟨w, hw, _⟩ := Scheme.Pullback.exists_preimage_pullback z q hq.symm
    exact ⟨i, w, hw⟩

/-- The morphism `π = bl × bl : X = S × S ⟶ Y = ℙ² × ℙ²`. -/
private def π_sch : X_sch ⟶ Y_sch := prodMapC bl bl bl_comp_sP2 bl_comp_sP2

private lemma π_sch_fst : π_sch ≫ pullback.fst sP2 sP2 = pullback.fst sS sS ≫ bl :=
  prodMapC_fst bl bl bl_comp_sP2 bl_comp_sP2
private lemma π_sch_snd : π_sch ≫ pullback.snd sP2 sP2 = pullback.snd sS sS ≫ bl :=
  prodMapC_snd bl bl bl_comp_sP2 bl_comp_sP2

private lemma π_comp_sY : π_sch ≫ sY_sch = sX_sch := by
  dsimp [sY_sch, sX_sch]
  rw [← Category.assoc, π_sch_fst, Category.assoc, bl_comp_sP2]

private instance isProper_π_sch : IsProper π_sch := by
  have _ : IsProper (π_sch ≫ sY_sch) := π_comp_sY ▸ (inferInstance : IsProper sX_sch)
  exact IsProper.of_comp (f := π_sch) (g := sY_sch)

/-- Explicit polynomial charts on `X_sch`, `Y_sch`, `W_sch`. -/
private abbrev specProdIso (k₁ k₂ : ℕ) :
    Spec (CommRingCat.of (Poly (k₁ + k₂))) ≅
      pullback (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Poly k₁))))
               (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Poly k₂)))) :=
  Scheme.Spec.mapIso (polyTensorEquiv k₁ k₂).toRingEquiv.toCommRingCatIso.op ≪≫
    (pullbackSpecIso ℂ (Poly k₁) (Poly k₂)).symm

private def chartX (i j : Fin 4) : Spec (CommRingCat.of (Poly 4)) ⟶ X_sch :=
  (specProdIso 2 2).hom ≫ prodMapC (chartSIso i) (chartSIso j) (chartSIso_comp i) (chartSIso_comp j)

private lemma chartPoly1_comp (j : Fin 2) :
    chartPoly (k := 1) j ≫ sP1 = Spec.map (CommRingCat.ofHom (algebraMap ℂ (Poly 1))) :=
  chartPoly_comp j

private lemma chartPoly2_comp (i : Fin 3) :
    chartPoly (k := 2) i ≫ sP2 = Spec.map (CommRingCat.ofHom (algebraMap ℂ (Poly 2))) :=
  chartPoly_comp i

private def chartY (i j : Fin 3) : Spec (CommRingCat.of (Poly 4)) ⟶ Y_sch :=
  (specProdIso 2 2).hom ≫
    prodMapC (chartPoly (k := 2) i) (chartPoly (k := 2) j) (chartPoly2_comp i) (chartPoly2_comp j)

private def chartW (i : Fin 4) (j : Fin 2) : Spec (CommRingCat.of (Poly 3)) ⟶ W_sch :=
  (specProdIso 2 1).hom ≫
    prodMapC (chartSIso i) (chartPoly (k := 1) j) (chartSIso_comp i) (chartPoly1_comp j)

private instance isOpenImmersion_chartX (i j : Fin 4) : IsOpenImmersion (chartX i j) := by
  dsimp [chartX]; infer_instance
private instance isOpenImmersion_chartY (i j : Fin 3) : IsOpenImmersion (chartY i j) := by
  dsimp [chartY]; infer_instance
private instance isOpenImmersion_chartW (i : Fin 4) (j : Fin 2) : IsOpenImmersion (chartW i j) := by
  dsimp [chartW]; infer_instance

private lemma range_chartX (i j : Fin 4) :
    Set.range (chartX i j).base =
      {x : X_sch | (pullback.fst sS sS).base x ∈ Set.range (chartSIso i).base ∧
        (pullback.snd sS sS).base x ∈ Set.range (chartSIso j).base} := by
  ext x; constructor
  · rintro ⟨y, rfl⟩
    let a1 := Spec.map (CommRingCat.ofHom (algebraMap ℂ (Poly 2)))
    refine ⟨⟨(pullback.fst a1 a1).base ((specProdIso 2 2).hom.base y), ?_⟩,
      ⟨(pullback.snd a1 a1).base ((specProdIso 2 2).hom.base y), ?_⟩⟩
    · have h1 : (specProdIso 2 2).hom ≫ pullback.fst a1 a1 ≫ chartSIso i =
          chartX i j ≫ pullback.fst sS sS := by
        unfold chartX; rw [Category.assoc, prodMapC_fst]
      exact congrArg (fun m => m.base y) h1
    · have h2 : (specProdIso 2 2).hom ≫ pullback.snd a1 a1 ≫ chartSIso j =
          chartX i j ≫ pullback.snd sS sS := by
        unfold chartX; rw [Category.assoc, prodMapC_snd]
      exact congrArg (fun m => m.base y) h2
  · rintro ⟨hi, hj⟩
    have hr : x ∈ Set.range (prodMapC (chartSIso i) (chartSIso j)
        (chartSIso_comp i) (chartSIso_comp j)).base := by
      rw [Scheme.Pullback.range_map]; exact ⟨hi, hj⟩
    obtain ⟨z, hz⟩ := hr
    exact ⟨(specProdIso 2 2).inv.base z, by
      change ((specProdIso 2 2).inv ≫ (specProdIso 2 2).hom ≫ _).base z = x
      rw [Iso.inv_hom_id_assoc]; exact hz⟩

private lemma range_chartY (i j : Fin 3) :
    Set.range (chartY i j).base =
      {y : Y_sch | (pullback.fst sP2 sP2).base y ∈ Set.range (chartPoly (k := 2) i).base ∧
        (pullback.snd sP2 sP2).base y ∈ Set.range (chartPoly (k := 2) j).base} := by
  ext y; constructor
  · rintro ⟨z, rfl⟩
    let a1 := Spec.map (CommRingCat.ofHom (algebraMap ℂ (Poly 2)))
    refine ⟨⟨(pullback.fst a1 a1).base ((specProdIso 2 2).hom.base z), ?_⟩,
      ⟨(pullback.snd a1 a1).base ((specProdIso 2 2).hom.base z), ?_⟩⟩
    · have h1 : (specProdIso 2 2).hom ≫ pullback.fst a1 a1 ≫ chartPoly (k := 2) i =
          chartY i j ≫ pullback.fst sP2 sP2 := by
        unfold chartY; rw [Category.assoc, prodMapC_fst]
      exact congrArg (fun m => m.base z) h1
    · have h2 : (specProdIso 2 2).hom ≫ pullback.snd a1 a1 ≫ chartPoly (k := 2) j =
          chartY i j ≫ pullback.snd sP2 sP2 := by
        unfold chartY; rw [Category.assoc, prodMapC_snd]
      exact congrArg (fun m => m.base z) h2
  · rintro ⟨hi, hj⟩
    have hr : y ∈ Set.range (prodMapC (chartPoly (k := 2) i) (chartPoly (k := 2) j)
        (chartPoly2_comp i) (chartPoly2_comp j)).base := by
      rw [Scheme.Pullback.range_map]; exact ⟨hi, hj⟩
    obtain ⟨z, hz⟩ := hr
    exact ⟨(specProdIso 2 2).inv.base z, by
      change ((specProdIso 2 2).inv ≫ (specProdIso 2 2).hom ≫ _).base z = y
      rw [Iso.inv_hom_id_assoc]; exact hz⟩

private lemma range_chartW (i : Fin 4) (j : Fin 2) :
    Set.range (chartW i j).base =
      {w : W_sch | (pullback.fst sS sP1).base w ∈ Set.range (chartSIso i).base ∧
        (pullback.snd sS sP1).base w ∈ Set.range (chartPoly (k := 1) j).base} := by
  ext w; constructor
  · rintro ⟨z, rfl⟩
    let a1 := Spec.map (CommRingCat.ofHom (algebraMap ℂ (Poly 2)))
    let a2 := Spec.map (CommRingCat.ofHom (algebraMap ℂ (Poly 1)))
    refine ⟨⟨(pullback.fst a1 a2).base ((specProdIso 2 1).hom.base z), ?_⟩,
      ⟨(pullback.snd a1 a2).base ((specProdIso 2 1).hom.base z), ?_⟩⟩
    · have h1 : (specProdIso 2 1).hom ≫ pullback.fst a1 a2 ≫ chartSIso i =
          chartW i j ≫ pullback.fst sS sP1 := by
        unfold chartW; rw [Category.assoc, prodMapC_fst]
      exact congrArg (fun m => m.base z) h1
    · have h2 : (specProdIso 2 1).hom ≫ pullback.snd a1 a2 ≫ chartPoly (k := 1) j =
          chartW i j ≫ pullback.snd sS sP1 := by
        unfold chartW; rw [Category.assoc, prodMapC_snd]
      exact congrArg (fun m => m.base z) h2
  · rintro ⟨hi, hj⟩
    have hr : w ∈ Set.range (prodMapC (chartSIso i) (chartPoly (k := 1) j)
        (chartSIso_comp i) (chartPoly1_comp j)).base := by
      rw [Scheme.Pullback.range_map]; exact ⟨hi, hj⟩
    obtain ⟨z, hz⟩ := hr
    exact ⟨(specProdIso 2 1).inv.base z, by
      change ((specProdIso 2 1).inv ≫ (specProdIso 2 1).hom ≫ _).base z = w
      rw [Iso.inv_hom_id_assoc]; exact hz⟩

private lemma chartPoly2_opensRange (i : Fin 3) :
    (chartPoly (k := 2) i).opensRange = Proj.basicOpen (homGr 3) (MvPolynomial.X i) := by
  unfold chartPoly
  have _ : IsIso (Spec.map (CommRingCat.ofHom (awayPolyEquiv (k := 2) i).symm.toRingHom)) :=
    (Scheme.Spec.mapIso (awayPolyEquiv (k := 2) i).symm.toRingEquiv.toCommRingCatIso.op).isIso_hom
  rw [Scheme.Hom.opensRange_comp_of_isIso, Proj.opensRange_awayι]

private lemma chartPoly2_mem_basicOpen_iff (i l : Fin 3) (q : Spec (CommRingCat.of (Poly 2))) :
    (chartPoly (k := 2) i).base q ∈ Proj.basicOpen (homGr 3) (MvPolynomial.X l) ↔
      (awayPolyEquiv (k := 2) i).symm (mkP i 1 (MvPolynomial.X l) (awayPoly_X_mem l)) ∉
        q.asIdeal :=
  (awayι_mem_basicOpen_iff (homGr 3) (awayPoly_X_mem i) (awayPoly_X_mem l) _).trans
    (not_congr (specMap_mem_asIdeal_iff (awayPolyEquiv (k := 2) i).symm.toRingHom _ q))

private lemma bl_preimage_0 :
    bl.base ⁻¹' Set.range (chartPoly (k := 2) 0).base = Set.range (chartSIso 0).base := by
  ext x; constructor
  · intro hx
    have hx' : bl.base x ∈ Proj.basicOpen (homGr 3) (MvPolynomial.X 0) := by
      have h0 : bl.base x ∈ (chartPoly (k := 2) 0).opensRange := hx
      rwa [chartPoly2_opensRange 0] at h0
    obtain ⟨i, q, rfl⟩ : ∃ (i : Fin 4) (q : Spec (CommRingCat.of (Poly 2))),
        (chartSIso i).base q = x := polyCoverS.hcov x
    fin_cases i <;> dsimp at hx' ⊢
    · exact ⟨q, rfl⟩
    · have h1 : (chartSIso 1 ≫ bl).base q ∈ Proj.basicOpen (homGr 3) (MvPolynomial.X 0) := hx'
      rw [chartSIso_bl_1, chartPoly2_mem_basicOpen_iff] at h1
      have heq : (awayPolyEquiv (k := 2) 1).symm
          (mkP 1 1 (MvPolynomial.X 0) (awayPoly_X_mem 0)) = MvPolynomial.X 0 := by
        have h : (awayPolyEquiv (k := 2) 1) (MvPolynomial.X 0) =
            mkP 1 1 (MvPolynomial.X 0) (awayPoly_X_mem 0) := by
          change awayPolyHom 1 (MvPolynomial.X 0) = _; simp [awayPolyHom, Fin.succAbove]
        rw [← h, AlgEquiv.symm_apply_apply]
      rw [heq] at h1
      have hmem : (chartSIso 1).base q ∈ Proj.basicOpen gradingAS aS := by
        rw [chartSIso_mem_basicOpen_iff 1 aS aS_deg q, chartD_symm_a]
        intro hsq
        exact h1 (q.isPrime.mem_of_pow_mem 2 hsq)
      change _ ∈ (chartSIso 0).opensRange
      rw [chartSIso_opensRange 0]; exact hmem
    · have h2 : (chartSIso 2 ≫ bl).base q ∈ Proj.basicOpen (homGr 3) (MvPolynomial.X 0) := hx'
      rw [chartSIso_bl_2] at h2
      have hnm := (chartPoly2_mem_basicOpen_iff 2 0 _).mp h2
      have heq : (awayPolyEquiv (k := 2) 2).symm
          (mkP 2 1 (MvPolynomial.X 0) (awayPoly_X_mem 0)) = MvPolynomial.X 0 := by
        have h : (awayPolyEquiv (k := 2) 2) (MvPolynomial.X 0) =
            mkP 2 1 (MvPolynomial.X 0) (awayPoly_X_mem 0) := by
          change awayPolyHom 2 (MvPolynomial.X 0) = _; simp [awayPolyHom, Fin.succAbove]
        rw [← h, AlgEquiv.symm_apply_apply]
      rw [heq] at hnm
      have hX0 : (MvPolynomial.X 0 : Poly 2) ∉ q.asIdeal := fun hm =>
        hnm ((specMap_mem_asIdeal_iff _ _ q).mpr (by simpa using hm))
      have hmem : (chartSIso 2).base q ∈ Proj.basicOpen gradingAS aS := by
        rw [chartSIso_mem_basicOpen_iff 2 aS aS_deg q, chartC_symm_a]; exact hX0
      change _ ∈ (chartSIso 0).opensRange
      rw [chartSIso_opensRange 0]; exact hmem
    · have h3 : (chartSIso 3 ≫ bl).base q ∈ Proj.basicOpen (homGr 3) (MvPolynomial.X 0) := hx'
      rw [chartSIso_bl_3] at h3
      have hnm := (chartPoly2_mem_basicOpen_iff 2 0 _).mp h3
      have heq : (awayPolyEquiv (k := 2) 2).symm
          (mkP 2 1 (MvPolynomial.X 0) (awayPoly_X_mem 0)) = MvPolynomial.X 0 := by
        have h : (awayPolyEquiv (k := 2) 2) (MvPolynomial.X 0) =
            mkP 2 1 (MvPolynomial.X 0) (awayPoly_X_mem 0) := by
          change awayPolyHom 2 (MvPolynomial.X 0) = _; simp [awayPolyHom, Fin.succAbove]
        rw [← h, AlgEquiv.symm_apply_apply]
      rw [heq] at hnm
      have hmul : (MvPolynomial.X 0 * MvPolynomial.X 1 : Poly 2) ∉ q.asIdeal := fun hm =>
        hnm ((specMap_mem_asIdeal_iff _ _ q).mpr (by simpa using hm))
      have hX0 : (MvPolynomial.X 0 : Poly 2) ∉ q.asIdeal := fun hm =>
        hmul (Ideal.mul_mem_right _ _ hm)
      have hX1 : (MvPolynomial.X 1 : Poly 2) ∉ q.asIdeal := fun hm =>
        hmul (Ideal.mul_mem_left _ _ hm)
      have hmem : (chartSIso 3).base q ∈ Proj.basicOpen gradingAS aS := by
        rw [chartSIso_mem_basicOpen_iff 3 aS aS_deg q, chartE_symm_a]
        intro hm
        rcases q.isPrime.mem_or_mem hm with hsq | hx1
        · exact hX0 (q.isPrime.mem_of_pow_mem 2 hsq)
        · exact hX1 hx1
      change _ ∈ (chartSIso 0).opensRange
      rw [chartSIso_opensRange 0]; exact hmem
  · rintro ⟨q, rfl⟩
    change (chartSIso 0 ≫ bl).base q ∈ Set.range (chartPoly (k := 2) 0).base
    rw [chartSIso_bl_0]; exact ⟨q, rfl⟩

private lemma chartX00_comp_π : chartX 0 0 ≫ π_sch = chartY 0 0 := by
  unfold chartX chartY
  rw [Category.assoc]; congr 1
  apply pullback.hom_ext
  · rw [Category.assoc, π_sch_fst, ← Category.assoc,
      prodMapC_fst (chartSIso 0) (chartSIso 0) (chartSIso_comp 0) (chartSIso_comp 0),
      Category.assoc, chartSIso_bl_0,
      prodMapC_fst (chartPoly (k := 2) 0) (chartPoly (k := 2) 0)
        (chartPoly2_comp 0) (chartPoly2_comp 0)]
  · rw [Category.assoc, π_sch_snd, ← Category.assoc,
      prodMapC_snd (chartSIso 0) (chartSIso 0) (chartSIso_comp 0) (chartSIso_comp 0),
      Category.assoc, chartSIso_bl_0,
      prodMapC_snd (chartPoly (k := 2) 0) (chartPoly (k := 2) 0)
        (chartPoly2_comp 0) (chartPoly2_comp 0)]

/-- General fibers of `π_sch` over the dense open `U = D_+(x₀) × D_+(x₀)` have dim `< 2`. -/
private lemma exists_dense_open_small_fibers :
    ∃ U : Y_sch.Opens, Dense (U : Set Y_sch) ∧
      ∀ q : Y_sch, q ∈ U → topologicalKrullDim (π_sch.fiber q) < (2 : WithBot ℕ∞) := by
  refine ⟨(chartY 0 0).opensRange, ?_, ?_⟩
  · rw [dense_iff_inter_open]
    intro V hV hVne
    have hUne : ((chartY 0 0).opensRange : Set Y_sch).Nonempty :=
      ⟨(chartY 0 0).base ⟨⊥, Ideal.isPrime_bot⟩, ⟨_, rfl⟩⟩
    simpa using (@PreirreducibleSpace.isPreirreducible_univ Y_sch _ _) V _ hV
      (chartY 0 0).opensRange.isOpen (by simpa using hVne) (by simpa using hUne)
  · intro q hq
    have hsub : Subsingleton (π_sch.base ⁻¹' {q}) := by
      constructor; rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩; apply Subtype.ext
      have hq' : (pullback.fst sP2 sP2).base q ∈ Set.range (chartPoly (k := 2) 0).base ∧
          (pullback.snd sP2 sP2).base q ∈ Set.range (chartPoly (k := 2) 0).base := by
        have : q ∈ Set.range (chartY 0 0).base := hq
        rwa [range_chartY] at this
      have memX : ∀ x : X_sch, π_sch.base x = q → x ∈ Set.range (chartX 0 0).base := fun x hx => by
        rw [range_chartX]
        refine ⟨?_, ?_⟩
        · rw [← bl_preimage_0, Set.mem_preimage]
          change (pullback.fst sS sS ≫ bl).base x ∈ _
          rw [← π_sch_fst]; change (pullback.fst sP2 sP2).base
            (π_sch.base x) ∈ _; rw [hx]; exact hq'.1
        · rw [← bl_preimage_0, Set.mem_preimage]
          change (pullback.snd sS sS ≫ bl).base x ∈ _
          rw [← π_sch_snd]; change (pullback.snd sP2 sP2).base
            (π_sch.base x) ∈ _; rw [hx]; exact hq'.2
      obtain ⟨z₁, rfl⟩ := memX x₁ hx₁
      obtain ⟨z₂, rfl⟩ := memX x₂ hx₂
      have heq : (chartY 0 0).base z₁ = (chartY 0 0).base z₂ := by
        rw [← chartX00_comp_π]
        exact hx₁.trans hx₂.symm
      exact congrArg (chartX 0 0).base ((chartY 0 0).isOpenEmbedding.injective heq)
    have hsubF : Subsingleton (π_sch.fiber q) :=
      (π_sch.fiberHomeo q).toEquiv.subsingleton
    have hsubIC : Subsingleton (TopologicalSpace.IrreducibleCloseds (π_sch.fiber q)) := by
      constructor; intro A B; ext x
      obtain ⟨a, ha⟩ := A.isIrreducible.nonempty
      obtain ⟨b, hb⟩ := B.isIrreducible.nonempty
      exact ⟨fun _ => (Subsingleton.elim x b) ▸ hb, fun _ => (Subsingleton.elim x a) ▸ ha⟩
    by_cases hne : Nonempty (TopologicalSpace.IrreducibleCloseds (π_sch.fiber q))
    · have _ : Unique (TopologicalSpace.IrreducibleCloseds (π_sch.fiber q)) :=
        uniqueOfSubsingleton hne.some
      have h0 : topologicalKrullDim (π_sch.fiber q) = 0 := by
        unfold topologicalKrullDim; exact Order.krullDim_eq_zero_of_unique
      rw [h0]
      exact WithBot.coe_lt_coe.mpr (by exact_mod_cast (show 0 < 2 by omega))
    · have _ : IsEmpty (TopologicalSpace.IrreducibleCloseds (π_sch.fiber q)) :=
        not_nonempty_iff.mp hne
      have hbot : topologicalKrullDim (π_sch.fiber q) = ⊥ := by
        unfold topologicalKrullDim; exact Order.krullDim_eq_bot_iff.mpr inferInstance
      rw [hbot]; exact WithBot.bot_lt_coe _

/-- Closed points `p0 = [0:0:1] ∈ P2` and `p_pt = (p0, p0) ∈ Y_sch`. -/
private def evZero (k : ℕ) : Poly k →ₐ[ℂ] ℂ := MvPolynomial.aeval (fun _ => (0 : ℂ))

private def ptOrigin (k : ℕ) : specC ⟶ Spec (CommRingCat.of (Poly k)) :=
  Spec.map (CommRingCat.ofHom (evZero k).toRingHom)

private lemma ptOrigin_comp_alg (k : ℕ) :
    ptOrigin k ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (Poly k))) = 𝟙 specC := by
  dsimp [ptOrigin]; rw [← Spec.map_comp, ← Spec.map_id]
  congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro c
  exact (evZero k).commutes c

private def p0Hom : specC ⟶ P2 := ptOrigin 2 ≫ chartPoly (k := 2) 2
private def p0 : P2 := p0Hom.base default

private lemma p0Hom_comp_sP2 : p0Hom ≫ sP2 = 𝟙 specC := by
  dsimp [p0Hom]; rw [Category.assoc]; unfold sP2
  rw [chartPoly_comp 2]; exact ptOrigin_comp_alg 2

private def pHom : specC ⟶ Y_sch := pullback.lift p0Hom p0Hom rfl
private def p_pt : Y_sch := pHom.base default

private lemma pHom_comp_sY : pHom ≫ sY_sch = 𝟙 specC := by
  dsimp [pHom, sY_sch]; rw [← Category.assoc, pullback.lift_fst]; exact p0Hom_comp_sP2

private lemma isClosed_p_pt : IsClosed ({p_pt} : Set Y_sch) := by
  have _ : IsProper (pHom ≫ sY_sch) := pHom_comp_sY ▸ inferInstance
  have _ : IsProper pHom := IsProper.of_comp (f := pHom) (g := sY_sch)
  have hrange : pHom.base '' Set.univ = {p_pt} := by
    ext y; constructor
    · rintro ⟨z, _, rfl⟩; rw [Set.mem_singleton_iff, Subsingleton.elim z default]; rfl
    · rintro rfl; exact ⟨default, trivial, rfl⟩
  rw [← hrange]
  exact pHom.isClosedMap _ isClosed_univ

private lemma polyTensorEquiv_tmul (k₁ k₂ : ℕ) (p : Poly k₁) (q : Poly k₂) :
    polyTensorEquiv k₁ k₂ (p ⊗ₜ[ℂ] q) =
      MvPolynomial.aeval (fun i : Fin k₁ => (MvPolynomial.X (Fin.castAdd k₂ i) : Poly (k₁ +
        k₂))) p *
      MvPolynomial.aeval (fun j : Fin k₂ => (MvPolynomial.X (Fin.natAdd k₁ j) : Poly (k₁ +
        k₂))) q :=
  Algebra.TensorProduct.lift_tmul _ _ (fun _ _ => Commute.all _ _) p q

private lemma polyTensorEquiv_X_tmul (k₁ k₂ : ℕ) (i : Fin k₁) :
    polyTensorEquiv k₁ k₂ (MvPolynomial.X i ⊗ₜ[ℂ] (1 : Poly k₂)) =
      MvPolynomial.X (Fin.castAdd k₂ i) := by
  rw [polyTensorEquiv_tmul, MvPolynomial.aeval_X, map_one, mul_one]

private lemma polyTensorEquiv_tmul_X (k₁ k₂ : ℕ) (j : Fin k₂) :
    polyTensorEquiv k₁ k₂ ((1 : Poly k₁) ⊗ₜ[ℂ] MvPolynomial.X j) =
      MvPolynomial.X (Fin.natAdd k₁ j) := by
  rw [polyTensorEquiv_tmul, map_one, one_mul, MvPolynomial.aeval_X]

private lemma polyTensorEquiv_C_tmul (k₁ k₂ : ℕ) (c : ℂ) :
    polyTensorEquiv k₁ k₂ (MvPolynomial.C c ⊗ₜ[ℂ] (1 : Poly k₂)) = MvPolynomial.C c := by
  rw [polyTensorEquiv_tmul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_one, mul_one]

private lemma polyTensorEquiv_tmul_C (k₁ k₂ : ℕ) (c : ℂ) :
    polyTensorEquiv k₁ k₂ ((1 : Poly k₁) ⊗ₜ[ℂ] MvPolynomial.C c) = MvPolynomial.C c := by
  rw [polyTensorEquiv_tmul, map_one, one_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]

private lemma pHom_eq_ptOrigin_chartY : pHom = ptOrigin 4 ≫ chartY 2 2 := by
  apply pullback.hom_ext
  · unfold pHom chartY
    rw [pullback.lift_fst, Category.assoc, Category.assoc, prodMapC_fst]
    unfold p0Hom
    change ptOrigin 2 ≫ chartPoly 2 =
      (ptOrigin 4 ≫ (specProdIso 2 2).hom ≫ pullback.fst _ _) ≫ chartPoly 2
    congr 1
    change ptOrigin 2 =
      ptOrigin 4 ≫
        (Spec.map (polyTensorEquiv 2 2).toRingEquiv.toCommRingCatIso.hom ≫
          (pullbackSpecIso ℂ (Poly 2) (Poly 2)).inv) ≫
        pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Poly 2))))
          (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Poly 2))))
    rw [Category.assoc (Spec.map (polyTensorEquiv 2 2).toRingEquiv.toCommRingCatIso.hom),
      pullbackSpecIso_inv_fst, ← Spec.map_comp]
    change Spec.map (CommRingCat.ofHom (evZero 2).toRingHom) =
      Spec.map (CommRingCat.ofHom (evZero 4).toRingHom) ≫ Spec.map _
    rw [← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro f
    induction f using MvPolynomial.induction_on with
    | C c =>
      change (evZero 2) (MvPolynomial.C c) = (evZero 4) _
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      change algebraMap ℂ ℂ c = (evZero 4) (polyTensorEquiv 2 2 (algebraMap ℂ _ c))
      rw [AlgEquiv.commutes, AlgHom.commutes]
    | add f1 f2 h1 h2 =>
      change (evZero 2) (f1 + f2) = (evZero 4) (polyTensorEquiv 2 2 ((f1 + f2) ⊗ₜ 1))
      rw [TensorProduct.add_tmul, map_add, map_add, map_add]
      exact congrArg₂ (· + ·) h1 h2
    | mul_X f r hf =>
      change (evZero 2) (f * MvPolynomial.X r) =
        (evZero 4) (polyTensorEquiv 2 2 ((f * MvPolynomial.X r) ⊗ₜ 1))
      have hx : polyTensorEquiv 2 2 ((MvPolynomial.X r : Poly 2) ⊗ₜ (1 : Poly 2)) =
          MvPolynomial.X (Fin.castAdd 2 r) := polyTensorEquiv_X_tmul 2 2 r
      have hm : (f * MvPolynomial.X r) ⊗ₜ[ℂ] (1 : Poly 2) =
          (f ⊗ₜ[ℂ] 1) * (MvPolynomial.X r ⊗ₜ[ℂ] 1) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      rw [hm, map_mul, map_mul, map_mul, hx, evZero, evZero, MvPolynomial.aeval_X,
        MvPolynomial.aeval_X, mul_zero, mul_zero]
  · unfold pHom chartY
    rw [pullback.lift_snd, Category.assoc, Category.assoc, prodMapC_snd]
    unfold p0Hom
    change ptOrigin 2 ≫ chartPoly 2 =
      (ptOrigin 4 ≫ (specProdIso 2 2).hom ≫ pullback.snd _ _) ≫ chartPoly 2
    congr 1
    change ptOrigin 2 =
      ptOrigin 4 ≫
        (Spec.map (polyTensorEquiv 2 2).toRingEquiv.toCommRingCatIso.hom ≫
          (pullbackSpecIso ℂ (Poly 2) (Poly 2)).inv) ≫
        pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Poly 2))))
          (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Poly 2))))
    rw [Category.assoc (Spec.map (polyTensorEquiv 2 2).toRingEquiv.toCommRingCatIso.hom),
      pullbackSpecIso_inv_snd, ← Spec.map_comp]
    change Spec.map (CommRingCat.ofHom (evZero 2).toRingHom) =
      Spec.map (CommRingCat.ofHom (evZero 4).toRingHom) ≫ Spec.map _
    rw [← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro f
    induction f using MvPolynomial.induction_on with
    | C c =>
      change (evZero 2) (MvPolynomial.C c) =
        (evZero 4) (polyTensorEquiv 2 2 ((1 : Poly 2) ⊗ₜ[ℂ] MvPolynomial.C c))
      rw [polyTensorEquiv_tmul_C, evZero, evZero, MvPolynomial.aeval_C, MvPolynomial.aeval_C]
    | add f1 f2 h1 h2 =>
      change (evZero 2) (f1 + f2) = (evZero 4) (polyTensorEquiv 2 2 (1 ⊗ₜ (f1 + f2)))
      rw [TensorProduct.tmul_add, map_add, map_add, map_add]
      exact congrArg₂ (· + ·) h1 h2
    | mul_X f r hf =>
      change (evZero 2) (f * MvPolynomial.X r) =
        (evZero 4) (polyTensorEquiv 2 2 (1 ⊗ₜ (f * MvPolynomial.X r)))
      have hx : polyTensorEquiv 2 2 ((1 : Poly 2) ⊗ₜ (MvPolynomial.X r : Poly 2)) =
          MvPolynomial.X (Fin.natAdd 2 r) := polyTensorEquiv_tmul_X 2 2 r
      have hm : (1 : Poly 2) ⊗ₜ[ℂ] (f * MvPolynomial.X r) =
          (1 ⊗ₜ[ℂ] f) * (1 ⊗ₜ[ℂ] MvPolynomial.X r) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      rw [hm, map_mul, map_mul, map_mul, hx, evZero, evZero, MvPolynomial.aeval_X,
        MvPolynomial.aeval_X, mul_zero, mul_zero]

/-- If `xHom = ptOrigin k ≫ u` for an open immersion `u : Spec (Poly k) ⟶ Z` over `specC`, then
`xHom` identifies `specC` with `Spec (Z.residueField (xHom default))`. -/
private lemma fromSpecResidueField_iso_of_origin {Z : Scheme.{0}} {sZ : Z ⟶ specC} {k : ℕ}
    (u : Spec (CommRingCat.of (Poly k)) ⟶ Z) [IsOpenImmersion u]
    (hu : u ≫ sZ = Spec.map (CommRingCat.ofHom (algebraMap ℂ (Poly k)))) :
    ∃ e : specC ≅ Spec (Z.residueField (u.base ((ptOrigin k).base default))),
      e.hom ≫ Z.fromSpecResidueField (u.base ((ptOrigin k).base default)) = ptOrigin k ≫ u := by
  let xHom := ptOrigin k ≫ u
  let cp : Spec (CommRingCat.of ℂ) := IsLocalRing.closedPoint ℂ
  have hcp : cp = default := Subsingleton.elim _ _
  let q0 : Spec (CommRingCat.of (Poly k)) := (ptOrigin k).base cp
  let q0' : PrimeSpectrum (Poly k) := q0
  have _ : q0'.asIdeal.IsPrime := q0'.isPrime
  let x0 : Z := xHom.base cp
  have hx0_def : x0 = u.base ((ptOrigin k).base default) := by
    dsimp [x0, xHom]; rw [← hcp]
  let β_hom : Z.residueField x0 ⟶ CommRingCat.of ℂ :=
    Z.descResidueField (Scheme.stalkClosedPointTo xHom)
  have hβ_fac : Spec.map β_hom ≫ Z.fromSpecResidueField x0 = xHom :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField ℂ Z xHom
  let α_hom : CommRingCat.of ℂ ⟶ Z.residueField x0 :=
    (Scheme.Spec.preimage (Z.fromSpecResidueField x0 ≫ sZ)).unop
  have hα_spec : Spec.map α_hom = Z.fromSpecResidueField x0 ≫ sZ :=
    Scheme.Spec.map_preimage _
  have hx_s : xHom ≫ sZ = 𝟙 specC := by
    dsimp [xHom]; rw [Category.assoc, hu]; exact ptOrigin_comp_alg k
  have hβα : α_hom ≫ β_hom = 𝟙 (CommRingCat.of ℂ) := by
    have hsp : Spec.map (α_hom ≫ β_hom) = Spec.map (𝟙 (CommRingCat.of ℂ)) := by
      rw [Spec.map_comp, Spec.map_id, hα_spec, ← Category.assoc, hβ_fac, hx_s]
    exact Quiver.Hom.op_inj (Scheme.Spec.map_injective hsp)
  have hα_surj : Function.Surjective α_hom.hom := by
    let eStalkSpec : Localization.AtPrime q0'.asIdeal ≃ₐ[Poly k]
        (Spec.structureSheaf (Poly k)).presheaf.stalk q0' :=
      @IsLocalization.algEquiv (Poly k) _ q0'.asIdeal.primeCompl
        (Localization.AtPrime q0'.asIdeal) _ _ _
        ((Spec.structureSheaf (Poly k)).presheaf.stalk q0') _
        (StructureSheaf.stalkAlgebra (Poly k) q0')
        (StructureSheaf.IsLocalization.to_stalk (Poly k) q0')
    let eStalk : Localization.AtPrime q0'.asIdeal ≃+* Z.presheaf.stalk x0 :=
      eStalkSpec.toRingEquiv.trans (asIso (u.stalkMap q0)).symm.commRingCatIsoToRingEquiv
    intro y
    obtain ⟨st, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj q0'.asIdeal.primeCompl (eStalk.symm st)
    have hb_ne : evZero k b.1 ≠ 0 := fun h =>
      b.2 ((specMap_mem_asIdeal_iff (evZero k).toRingHom b.1 cp).mpr
        (by rw [show ((evZero k).toRingHom b.1) = 0 from h]; exact Ideal.zero_mem _))
    let c : ℂ := evZero k a * (evZero k b.1)⁻¹
    refine ⟨c, ?_⟩
    have hdiff_mem : a - MvPolynomial.C c * b.1 ∈ q0'.asIdeal :=
      (specMap_mem_asIdeal_iff (evZero k).toRingHom _ cp).mpr (by
        have h0 : evZero k (a - MvPolynomial.C c * b.1) = 0 := by
          rw [map_sub, map_mul]
          have hC : evZero k (MvPolynomial.C c) = c := MvPolynomial.aeval_C _ c
          rw [hC]; dsimp [c]; rw [mul_assoc, inv_mul_cancel₀ hb_ne, mul_one, sub_self]
        change evZero k (a - MvPolynomial.C c * b.1) ∈ _
        rw [h0]; exact Ideal.zero_mem _)
    have hfrac_mem : eStalk.symm st -
        algebraMap (Poly k) (Localization.AtPrime q0'.asIdeal) (MvPolynomial.C c) ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime q0'.asIdeal) := by
      have hmul : (eStalk.symm st -
        algebraMap (Poly k) (Localization.AtPrime q0'.asIdeal) (MvPolynomial.C c)) *
          algebraMap (Poly k) (Localization.AtPrime q0'.asIdeal) b.1 =
          algebraMap (Poly k) (Localization.AtPrime q0'.asIdeal) (a - MvPolynomial.C c * b.1) := by
        dsimp only at hab
        rw [sub_mul, hab, ← map_mul, ← map_sub]
      have hu_b : IsUnit (algebraMap (Poly k) (Localization.AtPrime q0'.asIdeal) b.1) :=
        IsLocalization.map_units _ b
      have hmem1 : algebraMap (Poly k) (Localization.AtPrime q0'.asIdeal)
            (a - MvPolynomial.C c * b.1) ∈
          IsLocalRing.maximalIdeal (Localization.AtPrime q0'.asIdeal) := by
        rw [← IsLocalization.AtPrime.map_eq_maximalIdeal q0'.asIdeal]
        exact Ideal.mem_map_of_mem _ hdiff_mem
      have hmul' : algebraMap (Poly k) (Localization.AtPrime q0'.asIdeal)
            (a - MvPolynomial.C c * b.1) *
            ((hu_b.unit⁻¹ : (Localization.AtPrime q0'.asIdeal)ˣ) :
              Localization.AtPrime q0'.asIdeal) ∈
          IsLocalRing.maximalIdeal (Localization.AtPrime q0'.asIdeal) :=
        Ideal.mul_mem_right _ _ hmem1
      rw [← hmul, mul_assoc, IsUnit.mul_val_inv, mul_one] at hmul'
      exact hmul'
    have hcomp_c : α_hom c = Z.residue x0
        (eStalk (algebraMap (Poly k) (Localization.AtPrime q0'.asIdeal) (MvPolynomial.C c))) := by
      have h1 : β_hom (α_hom c) = c :=
        congrArg (fun f => f c) (congrArg CommRingCat.Hom.hom hβα)
      have h2 : β_hom (Z.residue x0
          (eStalk (algebraMap (Poly k) (Localization.AtPrime q0'.asIdeal) (MvPolynomial.C c)))) =
          c := by
        have hrb : β_hom (Z.residue x0
            (eStalk (algebraMap (Poly k) (Localization.AtPrime q0'.asIdeal) (MvPolynomial.C c)))) =
            (Scheme.stalkClosedPointTo xHom)
              (eStalk (algebraMap (Poly k) (Localization.AtPrime q0'.asIdeal)
                (MvPolynomial.C c))) := rfl
        rw [hrb]
        have hsc : (Scheme.stalkClosedPointTo xHom)
            (eStalk (algebraMap (Poly k) (Localization.AtPrime q0'.asIdeal) (MvPolynomial.C c))) =
            (AlgebraicGeometry.stalkClosedPointIso (CommRingCat.of ℂ)).hom
              ((ptOrigin k).stalkMap cp (u.stalkMap q0
                (eStalk (algebraMap (Poly k) (Localization.AtPrime q0'.asIdeal)
                  (MvPolynomial.C c))))) := by
          have hcomp := ConcreteCategory.congr_hom
            (Scheme.Hom.stalkMap_comp (ptOrigin k) u (IsLocalRing.closedPoint ℂ))
            (eStalk (algebraMap (Poly k) (Localization.AtPrime q0'.asIdeal) (MvPolynomial.C c)))
          exact congrArg (AlgebraicGeometry.stalkClosedPointIso (CommRingCat.of ℂ)).hom hcomp
        rw [hsc]
        have hu_c : u.stalkMap q0
            (eStalk (algebraMap (Poly k) (Localization.AtPrime q0'.asIdeal) (MvPolynomial.C c))) =
            StructureSheaf.toStalk (CommRingCat.of (Poly k)) q0' (MvPolynomial.C c) := by
          have : u.stalkMap q0 (eStalk (algebraMap (Poly k) (Localization.AtPrime q0'.asIdeal)
              (MvPolynomial.C c))) =
              eStalkSpec (algebraMap (Poly k) (Localization.AtPrime q0'.asIdeal)
                (MvPolynomial.C c)) :=
            ConcreteCategory.congr_hom (asIso (u.stalkMap q0)).inv_hom_id _
          rw [this, eStalkSpec.commutes]; rfl
        rw [hu_c]
        have hsm := ConcreteCategory.congr_hom
          (AlgebraicGeometry.stalkMap_toStalk (CommRingCat.ofHom (evZero k).toRingHom)
            (IsLocalRing.closedPoint ℂ)) (MvPolynomial.C c)
        have hev : (evZero k) (MvPolynomial.C c) = c := MvPolynomial.aeval_C _ c
        have hsm' : (ptOrigin k).stalkMap cp
            (StructureSheaf.toStalk (CommRingCat.of (Poly k)) q0' (MvPolynomial.C c)) =
            StructureSheaf.toStalk (CommRingCat.of ℂ) (IsLocalRing.closedPoint ℂ) c :=
          hsm.trans (congrArg (StructureSheaf.toStalk (CommRingCat.of ℂ)
            (IsLocalRing.closedPoint ℂ)) hev)
        rw [hsm']
        have hinv : StructureSheaf.toStalk (CommRingCat.of ℂ) (IsLocalRing.closedPoint ℂ) c =
            (AlgebraicGeometry.stalkClosedPointIso (CommRingCat.of ℂ)).inv c :=
          (ConcreteCategory.congr_hom
            (AlgebraicGeometry.stalkClosedPointIso_inv (CommRingCat.of ℂ)) c).symm
        rw [hinv, ← ConcreteCategory.comp_apply,
          (AlgebraicGeometry.stalkClosedPointIso (CommRingCat.of ℂ)).inv_hom_id,
          ConcreteCategory.id_apply]
      exact β_hom.hom.injective (h1.trans h2.symm)
    rw [hcomp_c]; symm
    change Ideal.Quotient.mk _ st = Ideal.Quotient.mk _ _
    rw [Ideal.Quotient.eq]
    have hm := hfrac_mem
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hm ⊢
    intro hu'
    have hu'' : IsUnit (eStalk.symm (st - eStalk
        (algebraMap (Poly k) (Localization.AtPrime q0'.asIdeal) (MvPolynomial.C c)))) :=
      hu'.map eStalk.symm.toRingHom
    rw [map_sub, eStalk.symm_apply_apply] at hu''
    exact hm hu''
  let eRing : Z.residueField x0 ≃+* ℂ :=
    { toFun := β_hom.hom
      invFun := α_hom.hom
      left_inv := fun y => by
        obtain ⟨c, rfl⟩ := hα_surj y
        exact congrArg α_hom.hom (congrArg (fun f => f c) (congrArg CommRingCat.Hom.hom hβα))
      right_inv := fun c => congrArg (fun f => f c) (congrArg CommRingCat.Hom.hom hβα)
      map_mul' := map_mul _
      map_add' := map_add _ }
  have _ : IsIso β_hom := eRing.toCommRingCatIso.isIso_hom
  refine ⟨asIso (Spec.map β_hom) ≪≫ Scheme.Spec.mapIso (Z.residueFieldCongr hx0_def.symm).op, ?_⟩
  change Spec.map β_hom ≫ Spec.map (Z.residueFieldCongr hx0_def.symm).hom ≫
    Z.fromSpecResidueField _ = xHom
  rw [Z.residueFieldCongr_fromSpecResidueField]
  exact hβ_fac

/-- Helper: if `f : X ⟶ Y` is mono and becomes an isomorphism over every member of an open cover
`𝒰 : Y.OpenCover`, then `f` is an isomorphism. -/
private def isoOfOpenCoverTarget {X Y : Scheme.{0}} (f : X ⟶ Y) [Mono f] (𝒰 : Y.OpenCover)
    (hiso : ∀ i : 𝒰.I₀, IsIso (pullback.snd f (𝒰.f i))) : X ≅ Y := by
  let g_i (i : 𝒰.I₀) : 𝒰.X i ⟶ X :=
    inv (pullback.snd f (𝒰.f i)) ≫ pullback.fst f (𝒰.f i)
  have hg_fac : ∀ i, g_i i ≫ f = 𝒰.f i := fun i => by
    dsimp [g_i]; rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]
  let g : Y ⟶ X := 𝒰.glueMorphisms g_i fun i j => by
    rw [← cancel_mono f, Category.assoc, Category.assoc]
    change pullback.fst _ _ ≫ g_i i ≫ f = pullback.snd _ _ ≫ g_i j ≫ f
    rw [hg_fac i, hg_fac j]
    exact pullback.condition
  have hgf : g ≫ f = 𝟙 Y := 𝒰.hom_ext _ _ fun i => by
    rw [← Category.assoc, 𝒰.ι_glueMorphisms, hg_fac i, Category.comp_id]
  have hfg : f ≫ g = 𝟙 X := by
    rw [← cancel_mono f, Category.assoc, hgf, Category.comp_id, Category.id_comp]
  exact ⟨f, g, hfg, hgf⟩

/-- Type wrappers to keep tensor-product `Algebra` instances completely diamond-free. -/
private def Bl0S : Type := Poly 2
private def Bl1S : Type := Poly 2
private def CTarg : Type := ℂ
private def ElL : Type := Poly 1
private def ElR : Type := Poly 1

private instance : CommRing Bl0S := inferInstanceAs (CommRing (Poly 2))
private instance : CommRing Bl1S := inferInstanceAs (CommRing (Poly 2))
private instance : CommRing CTarg := inferInstanceAs (CommRing ℂ)
private instance : CommRing ElL := inferInstanceAs (CommRing (Poly 1))
private instance : CommRing ElR := inferInstanceAs (CommRing (Poly 1))

private instance : Algebra (Poly 2) Bl0S :=
  (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1] :
    Poly 2 →ₐ[ℂ] Poly 2).toRingHom.toAlgebra
private instance : Algebra (Poly 2) Bl1S :=
  (MvPolynomial.aeval ![MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1] :
    Poly 2 →ₐ[ℂ] Poly 2).toRingHom.toAlgebra
private instance : Algebra (Poly 2) CTarg := (evZero 2).toRingHom.toAlgebra
private instance : Algebra (Poly 2) ElL :=
  (MvPolynomial.aeval ![MvPolynomial.X 0, 0] : Poly 2 →ₐ[ℂ] Poly 1).toRingHom.toAlgebra
private instance : Algebra (Poly 2) ElR :=
  (MvPolynomial.aeval ![0, MvPolynomial.X 0] : Poly 2 →ₐ[ℂ] Poly 1).toRingHom.toAlgebra

/-- Explicit identity ring homs to prevent `Poly k` vs wrapper unification noise. -/
private def toBl0 : Poly 2 →+* Bl0S := RingHom.id (Poly 2)
private def toBl1 : Poly 2 →+* Bl1S := RingHom.id (Poly 2)
private def toCTarg : ℂ →+* CTarg := RingHom.id ℂ
private def toElL : Poly 1 →+* ElL := RingHom.id (Poly 1)
private def toElR : Poly 1 →+* ElR := RingHom.id (Poly 1)

/-- Generic `RingEquiv`
  from a diamond-free `RS ⊗[RB] RC` to `RA` when inverse is `includeLeft ∘ β`. -/
private def ringEquiv_tensor_left {RB RS RC RA : Type} [CommRing RB] [CommRing RS] [CommRing RC]
    [CommRing RA] [Algebra RB RS] [Algebra RB RC]
    (toL : RS →+* RA) (toR : RC →+* RA)
    (hcomm : ∀ r : RB, toL (algebraMap RB RS r) = toR (algebraMap RB RC r))
    (β : RA →+* RS)
    (hleft : ∀ (a : RS) (b : RC), β (toL a * toR b) ⊗ₜ[RB] (1 : RC) = a ⊗ₜ[RB] b)
    (hright : ∀ (x : RA), toL (β x) = x) :
    (RS ⊗[RB] RC) ≃+* RA := by
  let _ : Algebra RB RA := (toL.comp (algebraMap RB RS)).toAlgebra
  let fwd : (RS ⊗[RB] RC) →+* RA :=
    (Algebra.TensorProduct.lift
      ({ toRingHom := toL, commutes' := fun _ => rfl } : RS →ₐ[RB] RA)
      ({ toRingHom := toR, commutes' := fun r => (hcomm r).symm } : RC →ₐ[RB] RA)
      (fun _ _ => mul_comm _ _)).toRingHom
  let bwd : RA →+* (RS ⊗[RB] RC) :=
    (Algebra.TensorProduct.includeLeftRingHom : RS →+* (RS ⊗[RB] RC)).comp β
  exact
    { toFun := fwd
      invFun := bwd
      left_inv := fun z => by
        induction z using TensorProduct.induction_on with
        | zero => simp [fwd, bwd]
        | add x y hx hy => rw [map_add, map_add, hx, hy]
        | tmul a b =>
          have hf : fwd (a ⊗ₜ[RB] b) = toL a * toR b :=
            Algebra.TensorProduct.lift_tmul _ _ _ a b
          rw [hf]; exact hleft a b
      right_inv := fun x => by
        change fwd (β x ⊗ₜ[RB] 1) = x
        rw [show fwd (β x ⊗ₜ[RB] 1) = toL (β x) * toR 1 from
          Algebra.TensorProduct.lift_tmul _ _ _ (β x) 1, map_one, mul_one]
        exact hright x
      map_mul' := map_mul fwd
      map_add' := map_add fwd }

private lemma ringEquiv_tensor_left_tmul
    {RB RS RC RA : Type} [CommRing RB] [CommRing RS] [CommRing RC]
    [CommRing RA] [Algebra RB RS] [Algebra RB RC]
    (toL : RS →+* RA) (toR : RC →+* RA)
    (hcomm : ∀ r : RB, toL (algebraMap RB RS r) = toR (algebraMap RB RC r))
    (β : RA →+* RS)
    (hleft : ∀ (a : RS) (b : RC), β (toL a * toR b) ⊗ₜ[RB] (1 : RC) = a ⊗ₜ[RB] b)
    (hright : ∀ (x : RA), toL (β x) = x) (a : RS) (b : RC) :
    ringEquiv_tensor_left toL toR hcomm β hleft hright (a ⊗ₜ[RB] b) = toL a * toR b := by
  let _ : Algebra RB RA := (toL.comp (algebraMap RB RS)).toAlgebra
  dsimp [ringEquiv_tensor_left]
  exact Algebra.TensorProduct.lift_tmul _ _ _ a b

private def bl0ToL : Bl0S →+* Poly 1 :=
  (MvPolynomial.aeval ![0, MvPolynomial.X 0] : Poly 2 →ₐ[ℂ] Poly 1).toRingHom
private def bl0ToR : CTarg →+* Poly 1 := algebraMap ℂ (Poly 1)
private def bl0Beta : Poly 1 →+* Bl0S :=
  toBl0.comp (MvPolynomial.aeval ![MvPolynomial.X 1] : Poly 1 →ₐ[ℂ] Poly 2).toRingHom

private def blFiberRingEquiv0 : (Bl0S ⊗[Poly 2] CTarg) ≃+* Poly 1 := by
  have hcomm : ∀ r : Poly 2,
      bl0ToL (algebraMap (Poly 2) Bl0S r) = bl0ToR (algebraMap (Poly 2) CTarg r) := fun r => by
    induction r using MvPolynomial.induction_on with
    | C c =>
      change MvPolynomial.aeval ![0, MvPolynomial.X 0]
        (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1]
          (MvPolynomial.C c)) = MvPolynomial.C (evZero 2 (MvPolynomial.C c))
      simp [evZero]
    | add r1 r2 h1 h2 => rw [map_add, map_add, map_add, map_add, h1, h2]
    | mul_X r i _ =>
      rw [map_mul, map_mul, map_mul, map_mul]
      fin_cases i <;> dsimp
      · rw [show bl0ToL (algebraMap (Poly 2) Bl0S (MvPolynomial.X 0)) = 0 by
            change MvPolynomial.aeval ![0, MvPolynomial.X 0]
              (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1]
                (MvPolynomial.X 0)) = 0; simp,
          show bl0ToR (algebraMap (Poly 2) CTarg (MvPolynomial.X 0)) = 0 by
            change MvPolynomial.C (evZero 2 (MvPolynomial.X 0)) = 0; simp [evZero],
          mul_zero, mul_zero]
      · rw [show bl0ToL (algebraMap (Poly 2) Bl0S (MvPolynomial.X 1)) = 0 by
            change MvPolynomial.aeval ![0, MvPolynomial.X 0]
              (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1]
                (MvPolynomial.X 1)) = 0; simp,
          show bl0ToR (algebraMap (Poly 2) CTarg (MvPolynomial.X 1)) = 0 by
            change MvPolynomial.C (evZero 2 (MvPolynomial.X 1)) = 0; simp [evZero],
          mul_zero, mul_zero]
  have hX0 : toBl0 (MvPolynomial.X 0) ⊗ₜ[Poly 2] (1 : CTarg) = 0 := by
    have hl : (MvPolynomial.X 0 : Poly 2) • (1 : Bl0S) = toBl0 (MvPolynomial.X 0) := by
      rw [Algebra.smul_def, mul_one]
      change MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1]
        (MvPolynomial.X 0) = MvPolynomial.X 0; simp
    have hr : (MvPolynomial.X 0 : Poly 2) • (1 : CTarg) = 0 := by
      rw [Algebra.smul_def, mul_one]; change evZero 2 (MvPolynomial.X 0) = 0; simp [evZero]
    rw [← hl, TensorProduct.smul_tmul, hr, TensorProduct.tmul_zero]
  refine ringEquiv_tensor_left bl0ToL bl0ToR hcomm bl0Beta ?_ ?_
  · intro a c
    let a' : Poly 2 := a
    let c' : ℂ := c
    have hc : a ⊗ₜ[Poly 2] c = toBl0 (a' * MvPolynomial.C c') ⊗ₜ[Poly 2] (1 : CTarg) := by
      have hl : (MvPolynomial.C c' : Poly 2) • a = toBl0 (a' * MvPolynomial.C c') := by
        rw [Algebra.smul_def]
        change MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1]
          (MvPolynomial.C c') * a' = a' * MvPolynomial.C c'
        rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, mul_comm]
      have hr : (MvPolynomial.C c' : Poly 2) • (1 : CTarg) = c := by
        rw [Algebra.smul_def, mul_one]
        change evZero 2 (MvPolynomial.C c') = c'
        exact MvPolynomial.aeval_C _ c'
      rw [← hr, ← TensorProduct.smul_tmul, hl]
    rw [hc]
    have hval : bl0ToL a * bl0ToR c = bl0ToL (toBl0 (a' * MvPolynomial.C c')) := by
      rw [map_mul, map_mul]
      refine congrArg (bl0ToL a * ·) ?_
      change MvPolynomial.C c' = MvPolynomial.aeval ![0, MvPolynomial.X 0] (MvPolynomial.C c')
      rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    rw [hval]
    generalize a' * MvPolynomial.C c' = p
    induction p using MvPolynomial.induction_on with
    | C d =>
      apply congrArg (· ⊗ₜ[Poly 2] (1 : CTarg))
      change toBl0 (MvPolynomial.aeval ![MvPolynomial.X 1]
        (MvPolynomial.aeval ![0, MvPolynomial.X 0] (MvPolynomial.C d))) = toBl0 (MvPolynomial.C d)
      rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    | add p1 p2 h1 h2 =>
      rw [map_add, map_add, map_add, TensorProduct.add_tmul, h1, h2, ← TensorProduct.add_tmul]
    | mul_X p i hp =>
      fin_cases i <;> dsimp
      · rw [map_mul, map_mul]
        have hm : (toBl0 p * toBl0 (MvPolynomial.X 0)) ⊗ₜ[Poly 2] (1 : CTarg) =
            (toBl0 p ⊗ₜ[Poly 2] (1 : CTarg)) *
              (toBl0 (MvPolynomial.X 0) ⊗ₜ[Poly 2] (1 : CTarg)) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        rw [hm, hX0, mul_zero,
          show bl0ToL (toBl0 (MvPolynomial.X 0)) = 0 by
            change MvPolynomial.aeval ![0, MvPolynomial.X 0] (MvPolynomial.X 0) = 0; simp,
          mul_zero, map_zero, TensorProduct.zero_tmul]
      · rw [map_mul, map_mul, map_mul]
        have h1 : (bl0Beta (bl0ToL (toBl0 p)) *
          bl0Beta (bl0ToL (toBl0 (MvPolynomial.X 1)))) ⊗ₜ[Poly 2]
            (1 : CTarg) =
            (bl0Beta (bl0ToL (toBl0 p)) ⊗ₜ[Poly 2] (1 : CTarg)) *
            (bl0Beta (bl0ToL (toBl0 (MvPolynomial.X 1))) ⊗ₜ[Poly 2] (1 : CTarg)) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        have h2 : (toBl0 p * toBl0 (MvPolynomial.X 1)) ⊗ₜ[Poly 2] (1 : CTarg) =
            (toBl0 p ⊗ₜ[Poly 2] (1 : CTarg)) *
              (toBl0 (MvPolynomial.X 1) ⊗ₜ[Poly 2] (1 : CTarg)) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        rw [h1, h2, hp]
        apply congrArg (_ * ·)
        apply congrArg (· ⊗ₜ[Poly 2] (1 : CTarg))
        change toBl0 (MvPolynomial.aeval ![MvPolynomial.X 1]
          (MvPolynomial.aeval ![0, MvPolynomial.X 0] (MvPolynomial.X 1))) = toBl0 (MvPolynomial.X 1)
        apply congrArg toBl0
        rw [MvPolynomial.aeval_X]; simp
  · intro q
    induction q using MvPolynomial.induction_on with
    | C c =>
      change MvPolynomial.aeval ![0, MvPolynomial.X 0]
        (MvPolynomial.aeval ![MvPolynomial.X 1] (MvPolynomial.C c)) = MvPolynomial.C c
      rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    | add q1 q2 h1 h2 => rw [map_add, map_add, h1, h2]
    | mul_X q i hq =>
      fin_cases i; dsimp; rw [map_mul, map_mul, hq]; apply congrArg (q * ·)
      change MvPolynomial.aeval ![0, MvPolynomial.X 0]
        (MvPolynomial.aeval ![MvPolynomial.X 1] (MvPolynomial.X 0)) = MvPolynomial.X 0
      rw [MvPolynomial.aeval_X]; simp

private lemma blFiberRingEquiv0_tmul (a : Bl0S) (b : CTarg) :
    blFiberRingEquiv0 (a ⊗ₜ[Poly 2] b) = bl0ToL a * bl0ToR b :=
  by dsimp only [blFiberRingEquiv0]; exact ringEquiv_tensor_left_tmul _ _ _ _ _ _ a b

private def bl1ToL : Bl1S →+* Poly 1 :=
  (MvPolynomial.aeval ![MvPolynomial.X 0, 0] : Poly 2 →ₐ[ℂ] Poly 1).toRingHom
private def bl1ToR : CTarg →+* Poly 1 := algebraMap ℂ (Poly 1)
private def bl1Beta : Poly 1 →+* Bl1S :=
  toBl1.comp (MvPolynomial.aeval ![MvPolynomial.X 0] : Poly 1 →ₐ[ℂ] Poly 2).toRingHom

private def blFiberRingEquiv1 : (Bl1S ⊗[Poly 2] CTarg) ≃+* Poly 1 := by
  have hcomm : ∀ r : Poly 2,
      bl1ToL (algebraMap (Poly 2) Bl1S r) = bl1ToR (algebraMap (Poly 2) CTarg r) := fun r => by
    induction r using MvPolynomial.induction_on with
    | C c =>
      change MvPolynomial.aeval ![MvPolynomial.X 0, 0]
        (MvPolynomial.aeval ![MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1]
          (MvPolynomial.C c)) = MvPolynomial.C (evZero 2 (MvPolynomial.C c))
      simp [evZero]
    | add r1 r2 h1 h2 => rw [map_add, map_add, map_add, map_add, h1, h2]
    | mul_X r i _ =>
      rw [map_mul, map_mul, map_mul, map_mul]
      fin_cases i <;> dsimp
      · rw [show bl1ToL (algebraMap (Poly 2) Bl1S (MvPolynomial.X 0)) = 0 by
            change MvPolynomial.aeval ![MvPolynomial.X 0, 0]
              (MvPolynomial.aeval ![MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1]
                (MvPolynomial.X 0)) = 0; simp,
          show bl1ToR (algebraMap (Poly 2) CTarg (MvPolynomial.X 0)) = 0 by
            change MvPolynomial.C (evZero 2 (MvPolynomial.X 0)) = 0; simp [evZero],
          mul_zero, mul_zero]
      · rw [show bl1ToL (algebraMap (Poly 2) Bl1S (MvPolynomial.X 1)) = 0 by
            change MvPolynomial.aeval ![MvPolynomial.X 0, 0]
              (MvPolynomial.aeval ![MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1]
                (MvPolynomial.X 1)) = 0; simp,
          show bl1ToR (algebraMap (Poly 2) CTarg (MvPolynomial.X 1)) = 0 by
            change MvPolynomial.C (evZero 2 (MvPolynomial.X 1)) = 0; simp [evZero],
          mul_zero, mul_zero]
  have hX1 : toBl1 (MvPolynomial.X 1) ⊗ₜ[Poly 2] (1 : CTarg) = 0 := by
    have hl : (MvPolynomial.X 1 : Poly 2) • (1 : Bl1S) = toBl1 (MvPolynomial.X 1) := by
      rw [Algebra.smul_def, mul_one]
      change MvPolynomial.aeval ![MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1]
        (MvPolynomial.X 1) = MvPolynomial.X 1; simp
    have hr : (MvPolynomial.X 1 : Poly 2) • (1 : CTarg) = 0 := by
      rw [Algebra.smul_def, mul_one]; change evZero 2 (MvPolynomial.X 1) = 0; simp [evZero]
    rw [← hl, TensorProduct.smul_tmul, hr, TensorProduct.tmul_zero]
  refine ringEquiv_tensor_left bl1ToL bl1ToR hcomm bl1Beta ?_ ?_
  · intro a c
    let a' : Poly 2 := a
    let c' : ℂ := c
    have hc : a ⊗ₜ[Poly 2] c = toBl1 (a' * MvPolynomial.C c') ⊗ₜ[Poly 2] (1 : CTarg) := by
      have hl : (MvPolynomial.C c' : Poly 2) • a = toBl1 (a' * MvPolynomial.C c') := by
        rw [Algebra.smul_def]
        change MvPolynomial.aeval ![MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1]
          (MvPolynomial.C c') * a' = a' * MvPolynomial.C c'
        rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, mul_comm]
      have hr : (MvPolynomial.C c' : Poly 2) • (1 : CTarg) = c := by
        rw [Algebra.smul_def, mul_one]
        change evZero 2 (MvPolynomial.C c') = c'
        exact MvPolynomial.aeval_C _ c'
      rw [← hr, ← TensorProduct.smul_tmul, hl]
    rw [hc]
    have hval : bl1ToL a * bl1ToR c = bl1ToL (toBl1 (a' * MvPolynomial.C c')) := by
      rw [map_mul, map_mul]
      refine congrArg (bl1ToL a * ·) ?_
      change MvPolynomial.C c' = MvPolynomial.aeval ![MvPolynomial.X 0, 0] (MvPolynomial.C c')
      rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    rw [hval]
    generalize a' * MvPolynomial.C c' = p
    induction p using MvPolynomial.induction_on with
    | C d =>
      apply congrArg (· ⊗ₜ[Poly 2] (1 : CTarg))
      change toBl1 (MvPolynomial.aeval ![MvPolynomial.X 0]
        (MvPolynomial.aeval ![MvPolynomial.X 0, 0] (MvPolynomial.C d))) = toBl1 (MvPolynomial.C d)
      rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    | add p1 p2 h1 h2 =>
      rw [map_add, map_add, map_add, TensorProduct.add_tmul, h1, h2, ← TensorProduct.add_tmul]
    | mul_X p i hp =>
      fin_cases i <;> dsimp
      · rw [map_mul, map_mul, map_mul]
        have h1 : (bl1Beta (bl1ToL (toBl1 p)) *
          bl1Beta (bl1ToL (toBl1 (MvPolynomial.X 0)))) ⊗ₜ[Poly 2]
            (1 : CTarg) =
            (bl1Beta (bl1ToL (toBl1 p)) ⊗ₜ[Poly 2] (1 : CTarg)) *
            (bl1Beta (bl1ToL (toBl1 (MvPolynomial.X 0))) ⊗ₜ[Poly 2] (1 : CTarg)) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        have h2 : (toBl1 p * toBl1 (MvPolynomial.X 0)) ⊗ₜ[Poly 2] (1 : CTarg) =
            (toBl1 p ⊗ₜ[Poly 2] (1 : CTarg)) *
              (toBl1 (MvPolynomial.X 0) ⊗ₜ[Poly 2] (1 : CTarg)) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        rw [h1, h2, hp]
        apply congrArg (_ * ·)
        apply congrArg (· ⊗ₜ[Poly 2] (1 : CTarg))
        change toBl1 (MvPolynomial.aeval ![MvPolynomial.X 0]
          (MvPolynomial.aeval ![MvPolynomial.X 0, 0] (MvPolynomial.X 0))) = toBl1 (MvPolynomial.X 0)
        apply congrArg toBl1
        rw [MvPolynomial.aeval_X]; simp
      · rw [map_mul, map_mul]
        have hm : (toBl1 p * toBl1 (MvPolynomial.X 1)) ⊗ₜ[Poly 2] (1 : CTarg) =
            (toBl1 p ⊗ₜ[Poly 2] (1 : CTarg)) *
              (toBl1 (MvPolynomial.X 1) ⊗ₜ[Poly 2] (1 : CTarg)) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        rw [hm, hX1, mul_zero,
          show bl1ToL (toBl1 (MvPolynomial.X 1)) = 0 by
            change MvPolynomial.aeval ![MvPolynomial.X 0, 0] (MvPolynomial.X 1) = 0; simp,
          mul_zero, map_zero, TensorProduct.zero_tmul]
  · intro q
    induction q using MvPolynomial.induction_on with
    | C c =>
      change MvPolynomial.aeval ![MvPolynomial.X 0, 0]
        (MvPolynomial.aeval ![MvPolynomial.X 0] (MvPolynomial.C c)) = MvPolynomial.C c
      rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    | add q1 q2 h1 h2 => rw [map_add, map_add, h1, h2]
    | mul_X q i hq =>
      fin_cases i; dsimp; rw [map_mul, map_mul, hq]; apply congrArg (q * ·)
      change MvPolynomial.aeval ![MvPolynomial.X 0, 0]
        (MvPolynomial.aeval ![MvPolynomial.X 0] (MvPolynomial.X 0)) = MvPolynomial.X 0
      rw [MvPolynomial.aeval_X]; simp

private lemma blFiberRingEquiv1_tmul (a : Bl1S) (b : CTarg) :
    blFiberRingEquiv1 (a ⊗ₜ[Poly 2] b) = bl1ToL a * bl1ToR b :=
  by dsimp only [blFiberRingEquiv1]; exact ringEquiv_tensor_left_tmul _ _ _ _ _ _ a b

private def elToL : ElL →+* ℂ := (evZero 1).toRingHom
private def elToR : ElR →+* ℂ := (evZero 1).toRingHom
private def elBeta : ℂ →+* ElL := toElL.comp (algebraMap ℂ (Poly 1))

private def elInterRingEquiv : (ElL ⊗[Poly 2] ElR) ≃+* ℂ := by
  have hcomm : ∀ r : Poly 2,
      elToL (algebraMap (Poly 2) ElL r) = elToR (algebraMap (Poly 2) ElR r) := fun r => by
    induction r using MvPolynomial.induction_on with
    | C c =>
      change evZero 1 (MvPolynomial.aeval ![MvPolynomial.X 0, 0] (MvPolynomial.C c)) =
        evZero 1 (MvPolynomial.aeval ![0, MvPolynomial.X 0] (MvPolynomial.C c))
      simp [evZero]
    | add r1 r2 h1 h2 => rw [map_add, map_add, map_add, map_add, h1, h2]
    | mul_X r i _ =>
      rw [map_mul, map_mul, map_mul, map_mul]
      fin_cases i <;> dsimp
      · rw [show elToL (algebraMap (Poly 2) ElL (MvPolynomial.X 0)) = 0 by
            change evZero 1 (MvPolynomial.aeval ![MvPolynomial.X 0, 0] (MvPolynomial.X 0)) = 0
            simp [evZero],
          show elToR (algebraMap (Poly 2) ElR (MvPolynomial.X 0)) = 0 by
            change evZero 1 (MvPolynomial.aeval ![0, MvPolynomial.X 0] (MvPolynomial.X 0)) = 0
            simp [evZero],
          mul_zero, mul_zero]
      · rw [show elToL (algebraMap (Poly 2) ElL (MvPolynomial.X 1)) = 0 by
            change evZero 1 (MvPolynomial.aeval ![MvPolynomial.X 0, 0] (MvPolynomial.X 1)) = 0
            simp [evZero],
          show elToR (algebraMap (Poly 2) ElR (MvPolynomial.X 1)) = 0 by
            change evZero 1 (MvPolynomial.aeval ![0, MvPolynomial.X 0] (MvPolynomial.X 1)) = 0
            simp [evZero],
          mul_zero, mul_zero]
  have hXL : toElL (MvPolynomial.X 0) ⊗ₜ[Poly 2] (1 : ElR) = 0 := by
    have hl : (MvPolynomial.X 0 : Poly 2) • (1 : ElL) = toElL (MvPolynomial.X 0) := by
      rw [Algebra.smul_def, mul_one]
      change MvPolynomial.aeval ![MvPolynomial.X 0, 0] (MvPolynomial.X 0) = MvPolynomial.X 0; simp
    have hr : (MvPolynomial.X 0 : Poly 2) • (1 : ElR) = 0 := by
      rw [Algebra.smul_def, mul_one]
      change MvPolynomial.aeval ![0, MvPolynomial.X 0] (MvPolynomial.X 0) = 0; simp
    rw [← hl, TensorProduct.smul_tmul, hr, TensorProduct.tmul_zero]
  have hXR : (1 : ElL) ⊗ₜ[Poly 2] toElR (MvPolynomial.X 0) = 0 := by
    have hl : (MvPolynomial.X 1 : Poly 2) • (1 : ElL) = 0 := by
      rw [Algebra.smul_def, mul_one]
      change MvPolynomial.aeval ![MvPolynomial.X 0, 0] (MvPolynomial.X 1) = 0; simp
    have hr : (MvPolynomial.X 1 : Poly 2) • (1 : ElR) = toElR (MvPolynomial.X 0) := by
      rw [Algebra.smul_def, mul_one]
      change MvPolynomial.aeval ![0, MvPolynomial.X 0] (MvPolynomial.X 1) = MvPolynomial.X 0; simp
    rw [← hr, ← TensorProduct.smul_tmul, hl, TensorProduct.zero_tmul]
  refine ringEquiv_tensor_left elToL elToR hcomm elBeta ?_ ?_
  · intro a b
    let a' : Poly 1 := a
    let b' : Poly 1 := b
    change elBeta (elToL (toElL a') * elToR (toElR b')) ⊗ₜ[Poly 2] (1 : ElR) =
      toElL a' ⊗ₜ[Poly 2] toElR b'
    induction a' using MvPolynomial.induction_on with
    | C c =>
      induction b' using MvPolynomial.induction_on with
      | C d =>
        have hl : (MvPolynomial.C d : Poly 2) • toElL (MvPolynomial.C c) =
            toElL (MvPolynomial.C (c * d)) := by
          rw [Algebra.smul_def]
          change toElL (MvPolynomial.aeval ![MvPolynomial.X 0, 0] (MvPolynomial.C d) *
            MvPolynomial.C c) = toElL (MvPolynomial.C (c * d))
          apply congrArg toElL
          rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, ← MvPolynomial.C_mul, mul_comm]
        have hr : (MvPolynomial.C d : Poly 2) • (1 : ElR) = toElR (MvPolynomial.C d) := by
          rw [Algebra.smul_def, mul_one]
          change MvPolynomial.aeval ![0, MvPolynomial.X 0] (MvPolynomial.C d) = MvPolynomial.C d
          rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
        have hrhs : toElL (MvPolynomial.C c) ⊗ₜ[Poly 2] toElR (MvPolynomial.C d) =
            toElL (MvPolynomial.C (c * d)) ⊗ₜ[Poly 2] (1 : ElR) := by
          rw [← hr, ← TensorProduct.smul_tmul, hl]
        rw [hrhs]
        apply congrArg (· ⊗ₜ[Poly 2] (1 : ElR))
        change toElL (MvPolynomial.C (evZero 1 (MvPolynomial.C c) * evZero 1 (MvPolynomial.C d))) =
          toElL (MvPolynomial.C (c * d))
        rw [show evZero 1 (MvPolynomial.C c) = c from MvPolynomial.aeval_C _ c,
            show evZero 1 (MvPolynomial.C d) = d from MvPolynomial.aeval_C _ d]
      | add b1 b2 h1 h2 =>
        rw [map_add, map_add, mul_add, map_add, TensorProduct.add_tmul, h1, h2,
          ← TensorProduct.tmul_add]
      | mul_X b1 i _ =>
        fin_cases i; dsimp
        rw [show toElR (b1 * MvPolynomial.X 0) = toElR b1 * toElR (MvPolynomial.X 0)
            from map_mul toElR _ _]
        have hm : toElL (MvPolynomial.C c) ⊗ₜ[Poly 2] (toElR b1 * toElR (MvPolynomial.X 0)) =
            (toElL (MvPolynomial.C c) ⊗ₜ[Poly 2] toElR b1) *
            ((1 : ElL) ⊗ₜ[Poly 2] toElR (MvPolynomial.X 0)) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        rw [hm, hXR, mul_zero, map_mul elToR,
          show elToR (toElR (MvPolynomial.X 0)) = 0 by
            change evZero 1 (MvPolynomial.X 0) = 0; simp [evZero],
          mul_zero, mul_zero, map_zero, TensorProduct.zero_tmul]
    | add a1 a2 h1 h2 =>
      rw [map_add, map_add, add_mul, map_add, TensorProduct.add_tmul, h1, h2,
        ← TensorProduct.add_tmul]
    | mul_X a1 i _ =>
      fin_cases i; dsimp
      rw [show toElL (a1 * MvPolynomial.X 0) = toElL a1 * toElL (MvPolynomial.X 0)
          from map_mul toElL _ _]
      have hm : (toElL a1 * toElL (MvPolynomial.X 0)) ⊗ₜ[Poly 2] toElR b' =
          (toElL a1 ⊗ₜ[Poly 2] toElR b') * (toElL (MvPolynomial.X 0) ⊗ₜ[Poly 2] (1 : ElR)) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      rw [hm, hXL, mul_zero, map_mul elToL,
        show elToL (toElL (MvPolynomial.X 0)) = 0 by
          change evZero 1 (MvPolynomial.X 0) = 0; simp [evZero],
        mul_zero, zero_mul, map_zero, TensorProduct.zero_tmul]
  · intro c; change evZero 1 (MvPolynomial.C c) = c; simp [evZero]

private lemma elInterRingEquiv_tmul (a : ElL) (b : ElR) :
    elInterRingEquiv (a ⊗ₜ[Poly 2] b) = elToL a * elToR b :=
  by dsimp only [elInterRingEquiv]; exact ringEquiv_tensor_left_tmul _ _ _ _ _ _ a b

/-- `ιE ≫ bl = sP1 ≫ p0Hom`. -/
private lemma ιE_comp_bl : ιE ≫ bl = sP1 ≫ p0Hom := by
  refine openCoverP1_poly.hom_ext _ _ fun j => ?_
  dsimp [openCoverP1_poly]
  rw [← Category.assoc, ← Category.assoc]
  unfold sP1
  rw [chartPoly_comp j]
  fin_cases j <;> dsimp
  · rw [chartPoly_ιE_0, Category.assoc, chartSIso_bl_2, ← Category.assoc, ← Spec.map_comp]
    dsimp [p0Hom, ptOrigin]; rw [← Category.assoc, ← Spec.map_comp]
    congr 1; congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro f
    induction f using MvPolynomial.induction_on with
    | C c => simp [evZero]
    | add f1 f2 h1 h2 =>
      simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, map_add] at h1 h2 ⊢
      exact congrArg₂ (· + ·) h1 h2
    | mul_X f i hf => fin_cases i <;> simp [evZero]
  · rw [chartPoly_ιE_1, Category.assoc, chartSIso_bl_3, ← Category.assoc, ← Spec.map_comp]
    dsimp [p0Hom, ptOrigin]; rw [← Category.assoc, ← Spec.map_comp]
    congr 1; congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro f
    induction f using MvPolynomial.induction_on with
    | C c => simp [evZero]
    | add f1 f2 h1 h2 =>
      simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, map_add] at h1 h2 ⊢
      exact congrArg₂ (· + ·) h1 h2
    | mul_X f i hf => fin_cases i <;> simp [evZero]

private lemma p0_not_mem_chartPoly0 : p0 ∉ Set.range (chartPoly (k := 2) 0).base := by
  intro h
  have h' : p0 ∈ Proj.basicOpen (homGr 3) (MvPolynomial.X 0) := by
    have h0 : p0 ∈ (chartPoly (k := 2) 0).opensRange := h
    rwa [chartPoly2_opensRange 0] at h0
  have hnm := (chartPoly2_mem_basicOpen_iff 2 0 ((ptOrigin 2).base default)).mp h'
  have heq : (awayPolyEquiv (k := 2) 2).symm
      (mkP 2 1 (MvPolynomial.X 0) (awayPoly_X_mem 0)) = MvPolynomial.X 0 := by
    have hx : (awayPolyEquiv (k := 2) 2) (MvPolynomial.X 0) =
        mkP 2 1 (MvPolynomial.X 0) (awayPoly_X_mem 0) := by
      change awayPolyHom 2 (MvPolynomial.X 0) = _; simp [awayPolyHom, Fin.succAbove]
    rw [← hx, AlgEquiv.symm_apply_apply]
  rw [heq] at hnm
  exact hnm ((specMap_mem_asIdeal_iff _ _ default).mpr (by simp [evZero]))

private lemma p0_not_mem_chartPoly1 : p0 ∉ Set.range (chartPoly (k := 2) 1).base := by
  intro h
  have h' : p0 ∈ Proj.basicOpen (homGr 3) (MvPolynomial.X 1) := by
    have h0 : p0 ∈ (chartPoly (k := 2) 1).opensRange := h
    rwa [chartPoly2_opensRange 1] at h0
  have hnm := (chartPoly2_mem_basicOpen_iff 2 1 ((ptOrigin 2).base default)).mp h'
  have heq : (awayPolyEquiv (k := 2) 2).symm
      (mkP 2 1 (MvPolynomial.X 1) (awayPoly_X_mem 1)) = MvPolynomial.X 1 := by
    have hx : (awayPolyEquiv (k := 2) 2) (MvPolynomial.X 1) =
        mkP 2 1 (MvPolynomial.X 1) (awayPoly_X_mem 1) := by
      change awayPolyHom 2 (MvPolynomial.X 1) = _; simp [awayPolyHom, Fin.succAbove]
    rw [← hx, AlgEquiv.symm_apply_apply]
  rw [heq] at hnm
  exact hnm ((specMap_mem_asIdeal_iff _ _ default).mpr (by simp [evZero]))

/-- Generic affine-chart isomorphism criterion for `h : A ⟶ pullback f g` over an open
`uS : Spec RS ⟶ S_base`. -/
private lemma isIso_pullback_snd_of_ringEquiv {A S_base B C : Scheme.{0}}
    {f : S_base ⟶ B} {g : C ⟶ B} (h : A ⟶ pullback f g)
    {RA RS RB RC : Type} [CommRing RA] [CommRing RS] [CommRing RB] [CommRing RC]
    [Algebra RB RS] [Algebra RB RC]
    (uA : Spec (CommRingCat.of RA) ⟶ A) [IsOpenImmersion uA]
    (uS : Spec (CommRingCat.of RS) ⟶ S_base) [IsOpenImmersion uS]
    (uB : Spec (CommRingCat.of RB) ⟶ B) [IsOpenImmersion uB]
    (uC : Spec (CommRingCat.of RC) ⟶ C) [IsOpenImmersion uC]
    (hf_ch : uS ≫ f = Spec.map (CommRingCat.ofHom (algebraMap RB RS)) ≫ uB)
    (hg_ch : uC ≫ g = Spec.map (CommRingCat.ofHom (algebraMap RB RC)) ≫ uB)
    (hpreA : Set.range uA.base = (h ≫ pullback.fst f g).base ⁻¹' Set.range uS.base)
    (hpreC : ∀ z : ↥(pullback f g), (pullback.fst f g).base z ∈ Set.range uS.base →
      (pullback.snd f g).base z ∈ Set.range uC.base)
    (eRing : (RS ⊗[RB] RC) ≃+* RA)
    (hA_S : uA ≫ h ≫ pullback.fst f g =
      Spec.map (CommRingCat.ofHom (eRing.toRingHom.comp Algebra.TensorProduct.includeLeftRingHom)) ≫
        uS)
    (hA_C : uA ≫ h ≫ pullback.snd f g =
      Spec.map (CommRingCat.ofHom (eRing.toRingHom.comp
        (Algebra.TensorProduct.includeRight : RC →ₐ[RB] RS ⊗[RB] RC).toRingHom)) ≫ uC) :
    IsIso (pullback.snd h (pullback.fst (pullback.fst f g) uS)) := by
  let P := pullback f g
  let Q := pullback (pullback.fst f g) uS
  let φS := CommRingCat.ofHom (algebraMap RB RS)
  let φC := CommRingCat.ofHom (algebraMap RB RC)
  let α : pullback (Spec.map φS) (Spec.map φC) ⟶ P :=
    pullback.map (Spec.map φS) (Spec.map φC) f g uS uC uB hf_ch.symm hg_ch.symm
  have _ : IsOpenImmersion α := inferInstance
  let αQ : pullback (Spec.map φS) (Spec.map φC) ⟶ Q :=
    pullback.lift α (pullback.fst _ _) (by dsimp [α]; rw [pullback.lift_fst])
  have hαQ_fst : αQ ≫ pullback.fst (pullback.fst f g) uS = α := pullback.lift_fst _ _ _
  have hαQ_range : Set.range α.base = Set.range (pullback.fst (pullback.fst f g) uS).base := by
    ext z; constructor
    · rintro ⟨w, rfl⟩
      exact ⟨αQ.base w, by
        change (αQ ≫ pullback.fst (pullback.fst f g) uS).base w = _; rw [hαQ_fst]⟩
    · rintro ⟨q, rfl⟩
      have hS : (pullback.fst f g).base ((pullback.fst (pullback.fst f g) uS).base q) ∈
          Set.range uS.base :=
        ⟨(pullback.snd (pullback.fst f g) uS).base q, by
          change (_ ≫ uS).base q = (_ ≫ pullback.fst f g).base q; rw [pullback.condition]⟩
      have hC := hpreC _ hS
      dsimp [α]
      rw [Scheme.Pullback.range_map]
      exact ⟨hS, hC⟩
  let eQ : pullback (Spec.map φS) (Spec.map φC) ≅ Q :=
    IsOpenImmersion.isoOfRangeEq α (pullback.fst (pullback.fst f g) uS) hαQ_range
  have heQ_fst : eQ.hom ≫ pullback.fst (pullback.fst f g) uS = α :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have hA_range : Set.range uA.base =
      Set.range (pullback.fst h (pullback.fst (pullback.fst f g) uS)).base := by
    rw [hpreA]
    ext a; constructor
    · rintro ⟨s0, hs0⟩
      obtain ⟨q, hq1, _⟩ := Scheme.Pullback.exists_preimage_pullback (h.base a) s0 hs0.symm
      obtain ⟨w, hw1, _⟩ := Scheme.Pullback.exists_preimage_pullback a q hq1.symm
      exact ⟨w, hw1⟩
    · rintro ⟨w, rfl⟩
      let q := (pullback.snd h (pullback.fst (pullback.fst f g) uS)).base w
      refine ⟨(pullback.snd (pullback.fst f g) uS).base q, ?_⟩
      change (pullback.snd _ _ ≫ pullback.snd _ _ ≫ uS).base w =
        (pullback.fst _ _ ≫ h ≫ pullback.fst f g).base w
      rw [← pullback.condition, ← Category.assoc, ← pullback.condition, Category.assoc]
  let eL : Spec (CommRingCat.of RA) ≅ pullback h (pullback.fst (pullback.fst f g) uS) :=
    IsOpenImmersion.isoOfRangeEq uA (pullback.fst h (pullback.fst (pullback.fst f g) uS)) hA_range
  have heL_fst : eL.hom ≫ pullback.fst h (pullback.fst (pullback.fst f g) uS) = uA :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  let eSpecA : Spec (CommRingCat.of RA) ≅ pullback (Spec.map φS) (Spec.map φC) :=
    Scheme.Spec.mapIso eRing.toCommRingCatIso.op ≪≫ (pullbackSpecIso RB RS RC).symm
  have htri : eL.hom ≫ pullback.snd h (pullback.fst (pullback.fst f g) uS) =
      eSpecA.hom ≫ eQ.hom := by
    rw [← cancel_mono (pullback.fst (pullback.fst f g) uS), Category.assoc, Category.assoc,
      heQ_fst, ← pullback.condition, ← Category.assoc, heL_fst]
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, show α ≫ pullback.fst f g = pullback.fst _ _ ≫ uS
        from pullback.lift_fst _ _ _, ← Category.assoc eSpecA.hom]
      have hf1 : eSpecA.hom ≫ pullback.fst (Spec.map φS) (Spec.map φC) =
          Spec.map (CommRingCat.ofHom
            (eRing.toRingHom.comp Algebra.TensorProduct.includeLeftRingHom)) := by
        change Spec.map eRing.toCommRingCatIso.hom ≫ (pullbackSpecIso RB RS RC).inv ≫
          pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap RB RS)))
            (Spec.map (CommRingCat.ofHom (algebraMap RB RC))) = _
        rw [pullbackSpecIso_inv_fst, ← Spec.map_comp]; rfl
      rw [hf1]; exact hA_S
    · rw [Category.assoc, Category.assoc, show α ≫ pullback.snd f g = pullback.snd _ _ ≫ uC
        from pullback.lift_snd _ _ _, ← Category.assoc eSpecA.hom]
      have hf2 : eSpecA.hom ≫ pullback.snd (Spec.map φS) (Spec.map φC) =
          Spec.map (CommRingCat.ofHom (eRing.toRingHom.comp
            (Algebra.TensorProduct.includeRight : RC →ₐ[RB] RS ⊗[RB] RC).toRingHom)) := by
        change Spec.map eRing.toCommRingCatIso.hom ≫ (pullbackSpecIso RB RS RC).inv ≫
          pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap RB RS)))
            (Spec.map (CommRingCat.ofHom (algebraMap RB RC))) = _
        rw [pullbackSpecIso_inv_snd, ← Spec.map_comp]; rfl
      rw [hf2]; exact hA_C
  have heq : pullback.snd h (pullback.fst (pullback.fst f g) uS) =
      eL.inv ≫ eSpecA.hom ≫ eQ.hom := by
    rw [← htri, Iso.inv_hom_id_assoc]
  rw [heq]
  infer_instance

/-- The scheme-theoretic fiber of `bl : S ⟶ P2` over `p0Hom : specC ⟶ P2` is `P1` via `ιE`. -/
private def hE_fiber : P1 ⟶ pullback bl p0Hom := pullback.lift ιE sP1 ιE_comp_bl

private instance mono_hE_fiber : Mono hE_fiber :=
  mono_of_mono_fac (show hE_fiber ≫ pullback.fst bl p0Hom = ιE from pullback.lift_fst _ _ _)

private def eF0 : P1 ≅ pullback bl p0Hom := by
  refine isoOfOpenCoverTarget hE_fiber (pullbackCoverS (pullback.fst bl p0Hom)) fun i => ?_
  fin_cases i <;> dsimp
  · have hE0 : IsEmpty (pullback (pullback.fst bl p0Hom) (chartSIso 0) : Scheme.{0}) :=
      ⟨fun z => p0_not_mem_chartPoly0 ⟨(pullback.snd (pullback.fst bl p0Hom) (chartSIso 0)).base z,
        by
        have h1 : (pullback.snd (pullback.fst bl p0Hom) (chartSIso 0) ≫ chartSIso 0 ≫ bl).base z =
            (pullback.fst (pullback.fst bl p0Hom) (chartSIso 0) ≫
              pullback.snd bl p0Hom ≫ p0Hom).base z := by
          rw [← Category.assoc, ← pullback.condition, Category.assoc, pullback.condition]
        rw [chartSIso_bl_0] at h1
        exact h1.trans (by
          exact congrArg p0Hom.base (Subsingleton.elim _ default))⟩⟩
    exact AlgebraicGeometry.isIso_of_isEmpty _
  · have hE1 : IsEmpty (pullback (pullback.fst bl p0Hom) (chartSIso 1) : Scheme.{0}) :=
      ⟨fun z => p0_not_mem_chartPoly1 ⟨(pullback.snd (pullback.fst bl p0Hom) (chartSIso 1)).base z,
        by
        have h1 : (pullback.snd (pullback.fst bl p0Hom) (chartSIso 1) ≫ chartSIso 1 ≫ bl).base z =
            (pullback.fst (pullback.fst bl p0Hom) (chartSIso 1) ≫
              pullback.snd bl p0Hom ≫ p0Hom).base z := by
          rw [← Category.assoc, ← pullback.condition, Category.assoc, pullback.condition]
        rw [chartSIso_bl_1] at h1
        exact h1.trans (by
          exact congrArg p0Hom.base (Subsingleton.elim _ default))⟩⟩
    exact AlgebraicGeometry.isIso_of_isEmpty _
  · let uS2 : Spec (CommRingCat.of Bl0S) ⟶ S := chartSIso 2
    let uC0 : Spec (CommRingCat.of CTarg) ⟶ specC := 𝟙 specC
    have _ : IsOpenImmersion uS2 := inferInstanceAs (IsOpenImmersion (chartSIso 2))
    have _ : IsOpenImmersion uC0 := inferInstanceAs (IsOpenImmersion (𝟙 specC))
    refine isIso_pullback_snd_of_ringEquiv hE_fiber (chartPoly (k := 1) 0) uS2
      (chartPoly (k := 2) 2) uC0 chartSIso_bl_2
      (by change 𝟙 specC ≫ p0Hom = p0Hom; exact Category.id_comp p0Hom)
      (by rw [show hE_fiber ≫ pullback.fst bl p0Hom = ιE from pullback.lift_fst _ _ _]
          exact ιE_preimage_2)
      (fun z _ => ⟨(pullback.snd bl p0Hom).base z, rfl⟩)
      blFiberRingEquiv0
      (by rw [show hE_fiber ≫ pullback.fst bl p0Hom = ιE from pullback.lift_fst _ _ _,
              chartPoly_ιE_0]
          congr 1; congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro p
          change bl0ToL (toBl0 p) = blFiberRingEquiv0 (toBl0 p ⊗ₜ[Poly 2] 1)
          rw [blFiberRingEquiv0_tmul, map_one, mul_one])
      (by rw [show hE_fiber ≫ pullback.snd bl p0Hom = sP1 from pullback.lift_snd _ _ _,
              show ∀ f : Spec (CommRingCat.of (Poly 1)) ⟶ Spec (CommRingCat.of CTarg),
                f ≫ uC0 = f from fun f => Category.comp_id f,
              chartPoly1_comp 0]
          congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro c
          change bl0ToR (toCTarg c) = blFiberRingEquiv0 (1 ⊗ₜ[Poly 2] toCTarg c)
          rw [blFiberRingEquiv0_tmul, map_one, one_mul])
  · let uS3 : Spec (CommRingCat.of Bl1S) ⟶ S := chartSIso 3
    let uC0 : Spec (CommRingCat.of CTarg) ⟶ specC := 𝟙 specC
    have _ : IsOpenImmersion uS3 := inferInstanceAs (IsOpenImmersion (chartSIso 3))
    have _ : IsOpenImmersion uC0 := inferInstanceAs (IsOpenImmersion (𝟙 specC))
    refine isIso_pullback_snd_of_ringEquiv hE_fiber (chartPoly (k := 1) 1) uS3
      (chartPoly (k := 2) 2) uC0 chartSIso_bl_3
      (by change 𝟙 specC ≫ p0Hom = p0Hom; exact Category.id_comp p0Hom)
      (by rw [show hE_fiber ≫ pullback.fst bl p0Hom = ιE from pullback.lift_fst _ _ _]
          exact ιE_preimage_3)
      (fun z _ => ⟨(pullback.snd bl p0Hom).base z, rfl⟩)
      blFiberRingEquiv1
      (by rw [show hE_fiber ≫ pullback.fst bl p0Hom = ιE from pullback.lift_fst _ _ _,
              chartPoly_ιE_1]
          congr 1; congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro p
          change bl1ToL (toBl1 p) = blFiberRingEquiv1 (toBl1 p ⊗ₜ[Poly 2] 1)
          rw [blFiberRingEquiv1_tmul, map_one, mul_one])
      (by rw [show hE_fiber ≫ pullback.snd bl p0Hom = sP1 from pullback.lift_snd _ _ _,
              show ∀ f : Spec (CommRingCat.of (Poly 1)) ⟶ Spec (CommRingCat.of CTarg),
                f ≫ uC0 = f from fun f => Category.comp_id f,
              chartPoly1_comp 1]
          congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro c
          change bl1ToR (toCTarg c) = blFiberRingEquiv1 (1 ⊗ₜ[Poly 2] toCTarg c)
          rw [blFiberRingEquiv1_tmul, map_one, one_mul])

private lemma eF0_hom_fst : eF0.hom ≫ pullback.fst bl p0Hom = ιE := pullback.lift_fst _ _ _
private lemma eF0_hom_snd : eF0.hom ≫ pullback.snd bl p0Hom = sP1 := pullback.lift_snd _ _ _
private lemma eF0_inv_ιE : eF0.inv ≫ ιE = pullback.fst bl p0Hom := by
  rw [Iso.inv_comp_eq, eF0_hom_fst]
private lemma eF0_inv_sP1 : eF0.inv ≫ sP1 = pullback.snd bl p0Hom := by
  rw [Iso.inv_comp_eq, eF0_hom_snd]

/-- The 5 product surfaces `E×E, H×H, H×L, L×H, L×L` in `X_sch`. -/
private def ιEE : Q_sch ⟶ X_sch := prodMapC ιE ιE ιE_comp_sS ιE_comp_sS
private def ιHH : Q_sch ⟶ X_sch := prodMapC ιH ιH ιH_comp_sS ιH_comp_sS
private def ιHL : Q_sch ⟶ X_sch := prodMapC ιH ιL ιH_comp_sS ιL_comp_sS
private def ιLH : Q_sch ⟶ X_sch := prodMapC ιL ιH ιL_comp_sS ιH_comp_sS
private def ιLL : Q_sch ⟶ X_sch := prodMapC ιL ιL ιL_comp_sS ιL_comp_sS

private instance : IsClosedImmersion ιEE := isClosedImmersion_prodMapC ιE ιE ιE_comp_sS ιE_comp_sS
private instance : IsClosedImmersion ιHH := isClosedImmersion_prodMapC ιH ιH ιH_comp_sS ιH_comp_sS
private instance : IsClosedImmersion ιHL := isClosedImmersion_prodMapC ιH ιL ιH_comp_sS ιL_comp_sS
private instance : IsClosedImmersion ιLH := isClosedImmersion_prodMapC ιL ιH ιL_comp_sS ιH_comp_sS
private instance : IsClosedImmersion ιLL := isClosedImmersion_prodMapC ιL ιL ιL_comp_sS ιL_comp_sS

private lemma ιEE_comp_π : ιEE ≫ π_sch = sQ_sch ≫ pHom := by
  apply pullback.hom_ext
  · rw [Category.assoc, π_sch_fst, ← Category.assoc]
    dsimp [ιEE, pHom, sQ_sch]
    rw [prodMapC_fst, Category.assoc, ιE_comp_bl, Category.assoc, pullback.lift_fst, Category.assoc]
  · rw [Category.assoc, π_sch_snd, ← Category.assoc]
    dsimp [ιEE, pHom, sQ_sch]
    rw [prodMapC_snd, Category.assoc, ιE_comp_bl, Category.assoc, pullback.lift_snd,
      ← Category.assoc, pullback.condition, Category.assoc]

private def eF_pHom : Q_sch ≅ pullback π_sch pHom where
  hom := pullback.lift ιEE sQ_sch ιEE_comp_π
  inv := pullback.lift
    (pullback.lift (pullback.fst π_sch pHom ≫ pullback.fst sS sS) (pullback.snd π_sch pHom) (by
      rw [Category.assoc, ← π_sch_fst, ← Category.assoc, pullback.condition, Category.assoc]
      dsimp [pHom]; rw [pullback.lift_fst]) ≫ eF0.inv)
    (pullback.lift (pullback.fst π_sch pHom ≫ pullback.snd sS sS) (pullback.snd π_sch pHom) (by
      rw [Category.assoc, ← π_sch_snd, ← Category.assoc, pullback.condition, Category.assoc]
      dsimp [pHom]; rw [pullback.lift_snd]) ≫ eF0.inv)
    (by
      rw [Category.assoc, eF0_inv_sP1, pullback.lift_snd,
          Category.assoc, eF0_inv_sP1, pullback.lift_snd])
  hom_inv_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp, ← Category.assoc, Iso.comp_inv_eq]
      apply pullback.hom_ext
      · rw [Category.assoc (pullback.lift ιEE sQ_sch ιEE_comp_π),
          Category.assoc (pullback.fst sP1 sP1), eF0_hom_fst, pullback.lift_fst,
          ← Category.assoc, pullback.lift_fst]
        exact prodMapC_fst ιE ιE ιE_comp_sS ιE_comp_sS
      · rw [Category.assoc (pullback.lift ιEE sQ_sch ιEE_comp_π),
          Category.assoc (pullback.fst sP1 sP1), eF0_hom_snd, pullback.lift_snd,
          pullback.lift_snd]
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp, ← Category.assoc, Iso.comp_inv_eq]
      apply pullback.hom_ext
      · rw [Category.assoc (pullback.lift ιEE sQ_sch ιEE_comp_π),
          Category.assoc (pullback.snd sP1 sP1), eF0_hom_fst, pullback.lift_fst,
          ← Category.assoc, pullback.lift_fst]
        exact prodMapC_snd ιE ιE ιE_comp_sS ιE_comp_sS
      · rw [Category.assoc (pullback.lift ιEE sQ_sch ιEE_comp_π),
          Category.assoc (pullback.snd sP1 sP1), eF0_hom_snd, pullback.lift_snd,
          pullback.lift_snd]
        exact pullback.condition
  inv_hom_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst ιEE sQ_sch ιEE_comp_π, Category.id_comp]
      apply pullback.hom_ext
      · rw [Category.assoc, show ιEE ≫ pullback.fst sS sS = pullback.fst sP1 sP1 ≫ ιE
          from prodMapC_fst ιE ιE ιE_comp_sS ιE_comp_sS, ← Category.assoc, pullback.lift_fst,
          Category.assoc, eF0_inv_ιE, pullback.lift_fst]
      · rw [Category.assoc, show ιEE ≫ pullback.snd sS sS = pullback.snd sP1 sP1 ≫ ιE
          from prodMapC_snd ιE ιE ιE_comp_sS ιE_comp_sS, ← Category.assoc, pullback.lift_snd,
          Category.assoc, eF0_inv_ιE, pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd ιEE sQ_sch ιEE_comp_π, Category.id_comp]
      dsimp [sQ_sch]
      rw [← Category.assoc, pullback.lift_fst, Category.assoc, eF0_inv_sP1, pullback.lift_snd]

private lemma chartY22_comp_sY :
    chartY 2 2 ≫ sY_sch = Spec.map (CommRingCat.ofHom (algebraMap ℂ (Poly 4))) := by
  unfold chartY sY_sch
  rw [Category.assoc, ← Category.assoc (prodMapC _ _ _ _),
    prodMapC_fst (chartPoly (k := 2) 2) (chartPoly (k := 2) 2)
      (chartPoly2_comp 2) (chartPoly2_comp 2), Category.assoc]
  have hc2 : chartPoly (k := 2) 2 ≫ sP2 = Spec.map (CommRingCat.ofHom (algebraMap ℂ (Poly 2))) :=
    chartPoly_comp 2
  rw [hc2]
  change Spec.map (polyTensorEquiv 2 2).toRingEquiv.toCommRingCatIso.hom ≫
    (pullbackSpecIso ℂ (Poly 2) (Poly 2)).inv ≫
    pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Poly 2))))
      (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Poly 2)))) ≫
    Spec.map (CommRingCat.ofHom (algebraMap ℂ (Poly 2))) = _
  rw [← Category.assoc ((pullbackSpecIso ℂ (Poly 2) (Poly 2)).inv), pullbackSpecIso_inv_fst,
    ← Spec.map_comp, ← Spec.map_comp]
  congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro c
  change polyTensorEquiv 2 2 (algebraMap ℂ _ c) = _
  exact (polyTensorEquiv 2 2).commutes c

private def pullbackRightIso {X Y Z W : Scheme.{0}} (f : X ⟶ Z) (g₁ : Y ⟶ Z) (g₂ : W ⟶ Z)
    (e : Y ≅ W) (he : e.hom ≫ g₂ = g₁) : pullback f g₁ ≅ pullback f g₂ where
  hom := pullback.lift (pullback.fst f g₁) (pullback.snd f g₁ ≫ e.hom)
    (by rw [Category.assoc, he, pullback.condition])
  inv := pullback.lift (pullback.fst f g₂) (pullback.snd f g₂ ≫ e.inv)
    (by rw [Category.assoc, (Iso.inv_comp_eq e).mpr he.symm, pullback.condition])
  hom_inv_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd,
        Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  inv_hom_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd,
        Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]

private lemma exists_fiber_iso_Q :
    ∃ e : Q_sch ≅ π_sch.fiber p_pt, e.hom ≫ π_sch.fiberι p_pt = ιEE := by
  have hp_eq : (chartY 2 2).base ((ptOrigin 4).base default) = p_pt := by
    change (ptOrigin 4 ≫ chartY 2 2).base default = pHom.base default
    rw [pHom_eq_ptOrigin_chartY]
  obtain ⟨eRes0, heRes0⟩ := fromSpecResidueField_iso_of_origin (chartY 2 2) chartY22_comp_sY
  let eRes : specC ≅ Spec (Y_sch.residueField p_pt) :=
    eRes0 ≪≫ Scheme.Spec.mapIso (Y_sch.residueFieldCongr hp_eq.symm).op
  have heRes : eRes.hom ≫ Y_sch.fromSpecResidueField p_pt = pHom := by
    change eRes0.hom ≫ Spec.map (Y_sch.residueFieldCongr hp_eq.symm).hom ≫
      Y_sch.fromSpecResidueField p_pt = pHom
    rw [Y_sch.residueFieldCongr_fromSpecResidueField]
    exact heRes0.trans pHom_eq_ptOrigin_chartY.symm
  let ePb : pullback π_sch pHom ≅ π_sch.fiber p_pt :=
    pullbackRightIso π_sch pHom (Y_sch.fromSpecResidueField p_pt) eRes heRes
  refine ⟨eF_pHom ≪≫ ePb, ?_⟩
  change eF_pHom.hom ≫ ePb.hom ≫ pullback.fst _ _ = ιEE
  rw [show ePb.hom ≫ pullback.fst π_sch (Y_sch.fromSpecResidueField p_pt) =
    pullback.fst π_sch pHom from pullback.lift_fst _ _ _]
  exact pullback.lift_fst _ _ _

/-- Disjointness `E ∩ H = ∅`. -/
private lemma isEmpty_pullback_ιE_ιH : IsEmpty (pullback ιE ιH : Scheme.{0}) := ⟨fun z => by
  let x : S := (pullback.fst ιE ιH ≫ ιE).base z
  have hxE : x ∈ Set.range ιE.base := ⟨(pullback.fst ιE ιH).base z, rfl⟩
  have hxH : x ∈ Set.range ιH.base :=
    ⟨(pullback.snd ιE ιH).base z, by
      change (pullback.snd ιE ιH ≫ ιH).base z = (pullback.fst ιE ιH ≫ ιE).base z
      rw [pullback.condition]⟩
  obtain ⟨i, q, hq⟩ : ∃ (i : Fin 4) (q : Spec (CommRingCat.of (Poly 2))),
      (chartSIso i).base q = x := polyCoverS.hcov x
  have hmem : x ∈ Set.range (chartSIso i).base := ⟨q, hq⟩
  fin_cases i <;> dsimp at hmem
  · obtain ⟨y, hy⟩ := hxE; rw [← hy] at hmem
    exact Set.notMem_empty y (ιE_preimage_0 ▸ hmem)
  · obtain ⟨y, hy⟩ := hxE; rw [← hy] at hmem
    exact Set.notMem_empty y (ιE_preimage_1 ▸ hmem)
  · obtain ⟨y, hy⟩ := hxH; rw [← hy] at hmem
    exact Set.notMem_empty y (ιH_preimage_2 ▸ hmem)
  · obtain ⟨y, hy⟩ := hxH; rw [← hy] at hmem
    exact Set.notMem_empty y (ιH_preimage_3 ▸ hmem)⟩

/-- Helper: `E ∩ L ≅ Spec ℂ` via the single transverse point `(0, 0) ∈ D_+(e)`. -/
private def ptEL : specC ⟶ P1 := ptOrigin 1 ≫ chartPoly (k := 1) 1

private lemma ptEL_ιE_eq_ιL : ptEL ≫ ιE = ptEL ≫ ιL := by
  dsimp [ptEL]
  rw [Category.assoc, chartPoly_ιE_1, Category.assoc, chartPoly_ιL_1]
  dsimp [ptOrigin]
  rw [← Category.assoc, ← Spec.map_comp, ← Category.assoc, ← Spec.map_comp]
  congr 1; congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro f
  induction f using MvPolynomial.induction_on with
  | C c => simp [evZero]
  | add f1 f2 h1 h2 =>
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, map_add] at h1 h2 ⊢
    exact congrArg₂ (· + ·) h1 h2
  | mul_X f i hf => fin_cases i <;> simp [evZero]

private def hEL : specC ⟶ pullback ιE ιL := pullback.lift ptEL ptEL ptEL_ιE_eq_ιL

private instance mono_ptEL : Mono ptEL := by
  have _ : IsClosedImmersion (ptOrigin 1) :=
    IsClosedImmersion.spec_of_surjective _ (fun c => ⟨MvPolynomial.C c, by simp [evZero]⟩)
  dsimp [ptEL]; infer_instance

private instance mono_hEL : Mono hEL :=
  mono_of_mono_fac (show hEL ≫ pullback.fst ιE ιL = ptEL from pullback.lift_fst _ _ _)

private def eEL : specC ≅ pullback ιE ιL := by
  let g0 : pullback ιE ιL ⟶ S := pullback.fst ιE ιL ≫ ιE
  refine isoOfOpenCoverTarget hEL (pullbackCoverS g0) fun i => ?_
  fin_cases i <;> dsimp
  · have _ : IsEmpty (pullback g0 (chartSIso 0) : Scheme.{0}) :=
      ⟨fun z => Set.notMem_empty ((pullback.fst g0 (chartSIso 0) ≫ pullback.fst ιE ιL).base z)
        (ιE_preimage_0 ▸ ⟨(pullback.snd g0 (chartSIso 0)).base z, by
          change (pullback.snd g0 (chartSIso 0) ≫ chartSIso 0).base z =
            (pullback.fst g0 (chartSIso 0) ≫ g0).base z
          rw [pullback.condition]⟩)⟩
    exact AlgebraicGeometry.isIso_of_isEmpty _
  · have _ : IsEmpty (pullback g0 (chartSIso 1) : Scheme.{0}) :=
      ⟨fun z => Set.notMem_empty ((pullback.fst g0 (chartSIso 1) ≫ pullback.fst ιE ιL).base z)
        (ιE_preimage_1 ▸ ⟨(pullback.snd g0 (chartSIso 1)).base z, by
          change (pullback.snd g0 (chartSIso 1) ≫ chartSIso 1).base z =
            (pullback.fst g0 (chartSIso 1) ≫ g0).base z
          rw [pullback.condition]⟩)⟩
    exact AlgebraicGeometry.isIso_of_isEmpty _
  · have _ : IsEmpty (pullback g0 (chartSIso 2) : Scheme.{0}) :=
      ⟨fun z => Set.notMem_empty ((pullback.fst g0 (chartSIso 2) ≫ pullback.snd ιE ιL).base z)
        (ιL_preimage_2 ▸ ⟨(pullback.snd g0 (chartSIso 2)).base z, by
          change (pullback.snd g0 (chartSIso 2) ≫ chartSIso 2).base z =
            (pullback.fst g0 (chartSIso 2) ≫ pullback.snd ιE ιL ≫ ιL).base z
          rw [← pullback.condition (f := ιE) (g := ιL)]
          exact congrArg (fun m => m.base z) (pullback.condition (f := g0) (g :=
            chartSIso 2)).symm⟩)⟩
    exact AlgebraicGeometry.isIso_of_isEmpty _
  · let uL : Spec (CommRingCat.of ElL) ⟶ P1 := chartPoly (k := 1) 1
    let uR : Spec (CommRingCat.of ElR) ⟶ P1 := chartPoly (k := 1) 1
    have _ : IsOpenImmersion uL := inferInstanceAs (IsOpenImmersion (chartPoly (k := 1) 1))
    have _ : IsOpenImmersion uR := inferInstanceAs (IsOpenImmersion (chartPoly (k := 1) 1))
    let eBase : pullback g0 (chartSIso 3) ≅ pullback (pullback.fst ιE ιL) uL := by
      have hr : Set.range (pullback.fst g0 (chartSIso 3)).base =
          Set.range (pullback.fst (pullback.fst ιE ιL) uL).base := by
        ext z; constructor
        · rintro ⟨w, rfl⟩
          have hm : (pullback.fst ιE ιL).base ((pullback.fst g0 (chartSIso 3)).base w) ∈
              ιE.base ⁻¹' Set.range (chartSIso 3).base :=
            ⟨(pullback.snd g0 (chartSIso 3)).base w, by
              change (pullback.snd g0 (chartSIso 3) ≫ chartSIso 3).base w =
                (pullback.fst g0 (chartSIso 3) ≫ g0).base w
              rw [pullback.condition]⟩
          rw [← ιE_preimage_3] at hm
          obtain ⟨q, hq⟩ := hm
          obtain ⟨u, hu, _⟩ := Scheme.Pullback.exists_preimage_pullback
            (f := pullback.fst ιE ιL) (g := uL)
            ((pullback.fst g0 (chartSIso 3)).base w) q hq.symm
          exact ⟨u, hu⟩
        · rintro ⟨w, rfl⟩
          have hm : (pullback.fst ιE ιL).base ((pullback.fst (pullback.fst ιE ιL) uL).base w) ∈
              Set.range (chartPoly (k := 1) 1).base :=
            ⟨(pullback.snd (pullback.fst ιE ιL) uL).base w, by
              change (pullback.snd (pullback.fst ιE ιL) uL ≫ uL).base w =
                (pullback.fst (pullback.fst ιE ιL) uL ≫ pullback.fst ιE ιL).base w
              rw [pullback.condition]⟩
          rw [ιE_preimage_3] at hm
          obtain ⟨q, hq⟩ := hm
          obtain ⟨u, hu, _⟩ := Scheme.Pullback.exists_preimage_pullback
            (f := g0) (g := chartSIso 3)
            ((pullback.fst (pullback.fst ιE ιL) uL).base w) q hq.symm
          exact ⟨u, hu⟩
      exact IsOpenImmersion.isoOfRangeEq _ _ hr
    have _ : IsIso (pullback.snd hEL (pullback.fst (pullback.fst ιE ιL) uL)) :=
      isIso_pullback_snd_of_ringEquiv hEL (𝟙 specC) uL (chartSIso 3) uR
        chartPoly_ιE_1 chartPoly_ιL_1
        (by rw [show hEL ≫ pullback.fst ιE ιL = ptEL from pullback.lift_fst _ _ _]
            ext z; exact ⟨fun _ => ⟨(ptOrigin 1).base z, rfl⟩, fun _ => ⟨z, rfl⟩⟩)
        (fun z hz => by
          have hz' : (pullback.fst ιE ιL).base z ∈ Set.range (chartPoly (k := 1) 1).base := hz
          rw [ιE_preimage_3] at hz'
          change (pullback.snd ιE ιL).base z ∈ Set.range (chartPoly (k := 1) 1).base
          rw [ιL_preimage_3, Set.mem_preimage]
          have hcond : (pullback.snd ιE ιL ≫ ιL).base z = (pullback.fst ιE ιL ≫ ιE).base z := by
            rw [pullback.condition]
          exact hcond.symm ▸ hz')
        elInterRingEquiv
        (by rw [Category.id_comp, show hEL ≫ pullback.fst ιE ιL = ptEL from pullback.lift_fst _ _ _]
            unfold ptEL ptOrigin; congr 1; congr 1; apply CommRingCat.hom_ext; apply RingHom.ext
            intro p
            change elToL (toElL p) = elInterRingEquiv (toElL p ⊗ₜ[Poly 2] 1)
            rw [elInterRingEquiv_tmul, map_one, mul_one])
        (by rw [Category.id_comp, show hEL ≫ pullback.snd ιE ιL = ptEL from pullback.lift_snd _ _ _]
            unfold ptEL ptOrigin; congr 1; congr 1; apply CommRingCat.hom_ext; apply RingHom.ext
            intro p
            change elToR (toElR p) = elInterRingEquiv (1 ⊗ₜ[Poly 2] toElR p)
            rw [elInterRingEquiv_tmul, map_one, one_mul])
    have hfac : eBase.hom ≫ pullback.fst (pullback.fst ιE ιL) uL =
        pullback.fst g0 (chartSIso 3) :=
      IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
    let eTop : pullback hEL (pullback.fst g0 (chartSIso 3)) ≅
        pullback hEL (pullback.fst (pullback.fst ιE ιL) uL) :=
      pullbackRightIso hEL _ _ eBase hfac
    have hsq : pullback.snd hEL (pullback.fst g0 (chartSIso 3)) =
        eTop.hom ≫ pullback.snd hEL (pullback.fst (pullback.fst ιE ιL) uL) ≫ eBase.inv := by
      rw [← Category.assoc, show eTop.hom ≫ pullback.snd _ _ =
        pullback.snd hEL (pullback.fst g0 (chartSIso 3)) ≫ eBase.hom from pullback.lift_snd _ _ _,
        Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [hsq]; infer_instance

private lemma ptEL_comp_sP1 : ptEL ≫ sP1 = 𝟙 specC := by
  dsimp [ptEL]; rw [Category.assoc]; unfold sP1
  rw [chartPoly_comp 1]; exact ptOrigin_comp_alg 1

/-- Smooth of relative dimension 0 for any morphism from an empty scheme. -/
private lemma smooth0_of_isEmpty {A B : Scheme.{0}} [IsEmpty A] (f : A ⟶ B) :
    SmoothOfRelativeDimension 0 f :=
  ⟨fun x => (IsEmpty.false x).elim⟩

/-- Smooth of relative dimension 0 + Finite + Nat.card = 0 for empty pullbacks. -/
private lemma transverse_of_isEmpty {F V : Scheme.{0}} (ιF : F ⟶ X_sch) (ιV : V ⟶ X_sch)
    [IsEmpty (pullback ιF ιV : Scheme.{0})] :
    (SmoothOfRelativeDimension 0 (pullback.fst ιF ιV ≫ ιF ≫ sX_sch) ∧
      Finite (pullback ιF ιV : Scheme.{0})) ∧
    Nat.card (pullback ιF ιV : Scheme.{0}).carrier = 0 := by
  refine ⟨⟨smooth0_of_isEmpty _, Finite.of_subsingleton⟩, ?_⟩
  let _ : Fintype (pullback ιF ιV : Scheme.{0}).carrier := Fintype.ofIsEmpty
  rw [Nat.card_eq_fintype_card]; exact Fintype.card_eq_zero

/-- `pullback ιEE ιHH`, `pullback ιEE ιHL`, `pullback ιEE ιLH` are empty. -/
private lemma isEmpty_pullback_left {f₁ f₂ g₁ g₂ : P1 ⟶ S}
    (hf₁ : f₁ ≫ sS = sP1) (hf₂ : f₂ ≫ sS = sP1) (hg₁ : g₁ ≫ sS = sP1) (hg₂ : g₂ ≫ sS = sP1)
    [IsEmpty (pullback f₁ g₁ : Scheme.{0})] :
    IsEmpty (pullback (prodMapC f₁ f₂ hf₁ hf₂) (prodMapC g₁ g₂ hg₁ hg₂) : Scheme.{0}) :=
      ⟨fun z => by
  let m : pullback (prodMapC f₁ f₂ hf₁ hf₂) (prodMapC g₁ g₂ hg₁ hg₂) ⟶ pullback f₁ g₁ :=
    pullback.lift
      (pullback.fst _ _ ≫ pullback.fst sP1 sP1)
      (pullback.snd _ _ ≫ pullback.fst sP1 sP1)
      (by
        rw [Category.assoc, ← prodMapC_fst f₁ f₂ hf₁ hf₂, ← Category.assoc, pullback.condition,
          Category.assoc, prodMapC_fst g₁ g₂ hg₁ hg₂, ← Category.assoc])
  exact IsEmpty.false (m.base z)⟩

private lemma isEmpty_pullback_right {f₁ f₂ g₁ g₂ : P1 ⟶ S}
    (hf₁ : f₁ ≫ sS = sP1) (hf₂ : f₂ ≫ sS = sP1) (hg₁ : g₁ ≫ sS = sP1) (hg₂ : g₂ ≫ sS = sP1)
    [IsEmpty (pullback f₂ g₂ : Scheme.{0})] :
    IsEmpty (pullback (prodMapC f₁ f₂ hf₁ hf₂) (prodMapC g₁ g₂ hg₁ hg₂) : Scheme.{0}) :=
      ⟨fun z => by
  let m : pullback (prodMapC f₁ f₂ hf₁ hf₂) (prodMapC g₁ g₂ hg₁ hg₂) ⟶ pullback f₂ g₂ :=
    pullback.lift
      (pullback.fst _ _ ≫ pullback.snd sP1 sP1)
      (pullback.snd _ _ ≫ pullback.snd sP1 sP1)
      (by
        rw [Category.assoc, ← prodMapC_snd f₁ f₂ hf₁ hf₂, ← Category.assoc, pullback.condition,
          Category.assoc, prodMapC_snd g₁ g₂ hg₁ hg₂, ← Category.assoc])
  exact IsEmpty.false (m.base z)⟩

/-- `pullback ιEE ιLL ≅ specC` over `specC`. -/
private def eEE_LL : specC ≅ pullback ιEE ιLL where
  hom := pullback.lift
    (pullback.lift ptEL ptEL rfl)
    (pullback.lift ptEL ptEL rfl)
    (by
      apply pullback.hom_ext
      · rw [Category.assoc, show ιEE ≫ pullback.fst sS sS = pullback.fst sP1 sP1 ≫ ιE
            from prodMapC_fst ιE ιE ιE_comp_sS ιE_comp_sS, ← Category.assoc, pullback.lift_fst,
          Category.assoc, show ιLL ≫ pullback.fst sS sS = pullback.fst sP1 sP1 ≫ ιL
            from prodMapC_fst ιL ιL ιL_comp_sS ιL_comp_sS, ← Category.assoc, pullback.lift_fst]
        exact ptEL_ιE_eq_ιL
      · rw [Category.assoc, show ιEE ≫ pullback.snd sS sS = pullback.snd sP1 sP1 ≫ ιE
            from prodMapC_snd ιE ιE ιE_comp_sS ιE_comp_sS, ← Category.assoc, pullback.lift_snd,
          Category.assoc, show ιLL ≫ pullback.snd sS sS = pullback.snd sP1 sP1 ≫ ιL
            from prodMapC_snd ιL ιL ιL_comp_sS ιL_comp_sS, ← Category.assoc, pullback.lift_snd]
        exact ptEL_ιE_eq_ιL)
  inv := pullback.fst ιEE ιLL ≫ sQ_sch
  hom_inv_id := by
    rw [← Category.assoc, pullback.lift_fst]
    dsimp [sQ_sch]; rw [← Category.assoc, pullback.lift_fst]; exact ptEL_comp_sP1
  inv_hom_id := by
    have hl : pullback.fst ιEE ιLL ≫ pullback.fst sP1 sP1 =
        pullback.fst ιEE ιLL ≫ sQ_sch ≫ ptEL ∧
        pullback.snd ιEE ιLL ≫ pullback.fst sP1 sP1 =
        pullback.fst ιEE ιLL ≫ sQ_sch ≫ ptEL := by
      let k1 : pullback ιEE ιLL ⟶ pullback ιE ιL :=
        pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _)
          (pullback.snd _ _ ≫ pullback.fst _ _) (by
            rw [Category.assoc,
              show pullback.fst sP1 sP1 ≫ ιE = ιEE ≫
              pullback.fst sS sS from (prodMapC_fst ιE ιE ιE_comp_sS ιE_comp_sS).symm,
              ← Category.assoc, pullback.condition, Category.assoc,
              show ιLL ≫ pullback.fst sS sS = pullback.fst sP1 sP1 ≫
                ιL from prodMapC_fst ιL ιL ιL_comp_sS ιL_comp_sS, ← Category.assoc])
      have hk1 : k1 ≫ pullback.fst ιE ιL = pullback.fst ιEE ιLL ≫ pullback.fst sP1 sP1 :=
        pullback.lift_fst _ _ _
      have hk2 : k1 ≫ pullback.snd ιE ιL = pullback.snd ιEE ιLL ≫ pullback.fst sP1 sP1 :=
        pullback.lift_snd _ _ _
      have hke : k1 = (k1 ≫ eEL.inv) ≫ eEL.hom := by
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      have hks : k1 ≫ eEL.inv = pullback.fst ιEE ιLL ≫ sQ_sch := by
        have h := congrArg (· ≫ sP1) hk1
        rw [hke, Category.assoc, Category.assoc, ← Category.assoc eEL.hom,
          show eEL.hom ≫ pullback.fst ιE ιL = ptEL from pullback.lift_fst _ _ _,
          Category.assoc, ptEL_comp_sP1, Category.comp_id] at h
        exact h
      rw [hke, hks] at hk1 hk2
      exact ⟨by rw [← hk1, Category.assoc]; exact congrArg _ (pullback.lift_fst _ _ _),
             by rw [← hk2, Category.assoc]; exact congrArg _ (pullback.lift_snd _ _ _)⟩
    have hr : pullback.fst ιEE ιLL ≫ pullback.snd sP1 sP1 =
        pullback.fst ιEE ιLL ≫ sQ_sch ≫ ptEL ∧
        pullback.snd ιEE ιLL ≫ pullback.snd sP1 sP1 =
        pullback.fst ιEE ιLL ≫ sQ_sch ≫ ptEL := by
      let k2 : pullback ιEE ιLL ⟶ pullback ιE ιL :=
        pullback.lift (pullback.fst _ _ ≫ pullback.snd _ _)
          (pullback.snd _ _ ≫ pullback.snd _ _) (by
            rw [Category.assoc,
              show pullback.snd sP1 sP1 ≫ ιE = ιEE ≫
              pullback.snd sS sS from (prodMapC_snd ιE ιE ιE_comp_sS ιE_comp_sS).symm,
              ← Category.assoc, pullback.condition, Category.assoc,
              show ιLL ≫ pullback.snd sS sS = pullback.snd sP1 sP1 ≫
                ιL from prodMapC_snd ιL ιL ιL_comp_sS ιL_comp_sS, ← Category.assoc])
      have hk1 : k2 ≫ pullback.fst ιE ιL = pullback.fst ιEE ιLL ≫ pullback.snd sP1 sP1 :=
        pullback.lift_fst _ _ _
      have hk2 : k2 ≫ pullback.snd ιE ιL = pullback.snd ιEE ιLL ≫ pullback.snd sP1 sP1 :=
        pullback.lift_snd _ _ _
      have hke : k2 = (k2 ≫ eEL.inv) ≫ eEL.hom := by
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      have hks : k2 ≫ eEL.inv = pullback.fst ιEE ιLL ≫ sQ_sch := by
        have h := congrArg (· ≫ sP1) hk1
        rw [hke, Category.assoc, Category.assoc, ← Category.assoc eEL.hom,
          show eEL.hom ≫ pullback.fst ιE ιL = ptEL from pullback.lift_fst _ _ _,
          Category.assoc, ptEL_comp_sP1, Category.comp_id,
          Category.assoc, ← pullback.condition] at h
        exact h
      rw [hke, hks] at hk1 hk2
      exact ⟨by rw [← hk1, Category.assoc]; exact congrArg _ (pullback.lift_fst _ _ _),
             by rw [← hk2, Category.assoc]; exact congrArg _ (pullback.lift_snd _ _ _)⟩
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, Category.assoc]; exact hl.1.symm
      · rw [Category.assoc, pullback.lift_snd, Category.assoc]; exact hr.1.symm
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, Category.assoc]; exact hl.2.symm
      · rw [Category.assoc, pullback.lift_snd, Category.assoc]; exact hr.2.symm

/-! ### Part 9: Divisor of `rW = p₁*(a/c)` on `W_sch = S ×_ℂ ℙ¹`, `RatEquivToFiber`, and disproof -/

/-- Pullback of `Proj.awayToSection` along `Proj.awayι` is `(ΓSpecIso _).inv`. -/
private lemma appLE_congr_hom {A B : Scheme.{0}} {f g : A ⟶ B} (h : f = g)
    {U : B.Opens} {V : A.Opens} (hl1 : V ≤ f ⁻¹ᵁ U) (hl2 : V ≤ g ⁻¹ᵁ U) :
    f.appLE U V hl1 = g.appLE U V hl2 := by
  subst h; rfl

private lemma awayι_appLE_awayToSection
    {σ A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {f : A} (hf : f ∈ 𝒜 1)
    (hle : (⊤ : (Spec (CommRingCat.of (HomogeneousLocalization.Away 𝒜 f))).Opens) ≤
      (Proj.awayι 𝒜 f hf (by omega)) ⁻¹ᵁ Proj.basicOpen 𝒜 f) :
    Proj.awayToSection 𝒜 f ≫ (Proj.awayι 𝒜 f hf (by omega)).appLE (Proj.basicOpen 𝒜 f) ⊤ hle =
      (Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜 f))).inv := by
  let U := Proj.basicOpen 𝒜 f
  let e := Proj.basicOpenIsoSpec 𝒜 f hf (by omega)
  let R := CommRingCat.of (HomogeneousLocalization.Away 𝒜 f)
  have h1 : e.hom.app ⊤ = (Scheme.ΓSpecIso R).hom ≫ Proj.awayToSection 𝒜 f ≫ U.topIso.inv :=
    Proj.basicOpenToSpec_app_top 𝒜 f
  have hle_ι : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U := fun x _ => x.2
  have hι : U.ι.appLE U ⊤ hle_ι = U.topIso.inv := by
    simp [Scheme.Opens.topIso, Scheme.Hom.appLE, Scheme.Opens.ι]
    exact (Functor.map_comp (Proj 𝒜).presheaf _ _).symm.trans
      (congrArg (Proj 𝒜).presheaf.map (Subsingleton.elim _ _))
  have hle_inv : (⊤ : (Spec R).Opens) ≤ e.inv ⁻¹ᵁ (⊤ : U.toScheme.Opens) := fun _ _ => trivial
  have hle_hom : (⊤ : U.toScheme.Opens) ≤ e.hom ⁻¹ᵁ (⊤ : (Spec R).Opens) := fun _ _ => trivial
  have happ : (Proj.awayι 𝒜 f hf (by omega)).appLE U ⊤ hle =
      U.topIso.inv ≫ e.inv.appLE ⊤ ⊤ hle_inv := by
    rw [← hι, Scheme.Hom.appLE_comp_appLE]; rfl
  have he_app : e.hom.app ⊤ = e.hom.appLE ⊤ ⊤ hle_hom := by
    have hmid : U.toScheme.presheaf.map (homOfLE hle_hom).op = 𝟙 _ := by
      change U.toScheme.presheaf.map (𝟙 _) = 𝟙 _
      exact U.toScheme.presheaf.map_id _
    exact (Category.comp_id (e.hom.app ⊤)).symm.trans (congrArg (e.hom.app ⊤ ≫ ·) hmid.symm)
  have hid : e.hom.appLE ⊤ ⊤ hle_hom ≫ e.inv.appLE ⊤ ⊤ hle_inv = 𝟙 Γ(Spec R, ⊤) := by
    rw [Scheme.Hom.appLE_comp_appLE]
    refine (appLE_congr_hom e.inv_hom_id _ le_rfl).trans ?_
    change (𝟙 Γ(Spec R, ⊤)) ≫
      (Spec R).presheaf.map (homOfLE (le_rfl : (⊤ : (Spec R).Opens) ≤ ⊤)).op = 𝟙 _
    rw [Category.id_comp]
    exact (Spec R).presheaf.map_id _
  rw [← cancel_epi (Scheme.ΓSpecIso R).hom, Iso.hom_inv_id, happ,
    ← Category.assoc, ← Category.assoc]
  have h2 : ((Scheme.ΓSpecIso R).hom ≫ Proj.awayToSection 𝒜 f) ≫ U.topIso.inv =
      e.hom.appLE ⊤ ⊤ hle_hom := by
    rw [Category.assoc, ← h1, he_app]
  rw [h2, hid]

/-- Naturality of `(Scheme.ΓSpecIso _).inv` under `Spec.map`. -/
private lemma specMap_appLE_ΓSpecIso_inv {R T : CommRingCat.{0}} (φ : R ⟶ T)
    (hle : (⊤ : (Spec T).Opens) ≤ (Spec.map φ) ⁻¹ᵁ ⊤) :
    (Scheme.ΓSpecIso R).inv ≫ (Spec.map φ).appLE ⊤ ⊤ hle = φ ≫ (Scheme.ΓSpecIso T).inv := by
  have hmid : (Spec T).presheaf.map (homOfLE hle).op = 𝟙 _ := by
    change (Spec T).presheaf.map (𝟙 _) = 𝟙 _
    exact (Spec T).presheaf.map_id _
  have htop : (Spec.map φ).appLE ⊤ ⊤ hle = (Spec.map φ).appTop :=
    (congrArg ((Spec.map φ).app ⊤ ≫ ·) hmid).trans (Category.comp_id _)
  rw [htop, ← Scheme.ΓSpecIso_inv_naturality]

/-- Pull back a section on `U : S.Opens` along `p₁ : W_sch ⟶ S` into `W_sch.functionField`. -/
private abbrev p1W : W_sch ⟶ S := pullback.fst sS sP1
private abbrev p2W : W_sch ⟶ P1 := pullback.snd sS sP1

private def pullSecW (U : S.Opens) [Nonempty (p1W ⁻¹ᵁ U)] (s : Γ(S, U)) : W_sch.functionField :=
  W_sch.germToFunctionField (p1W ⁻¹ᵁ U) (p1W.app U s)

private lemma pullSecW_mul (U : S.Opens) [Nonempty (p1W ⁻¹ᵁ U)] (s t : Γ(S, U)) :
    pullSecW U (s * t) = pullSecW U s * pullSecW U t := by
  dsimp [pullSecW]; rw [map_mul, map_mul]

private lemma pullSecW_one (U : S.Opens) [Nonempty (p1W ⁻¹ᵁ U)] :
    pullSecW U 1 = 1 := by
  dsimp [pullSecW]; rw [map_one, map_one]

private lemma pullSecW_res {U V : S.Opens} [Nonempty (p1W ⁻¹ᵁ U)] [Nonempty (p1W ⁻¹ᵁ V)]
    (hVU : V ≤ U) (s : Γ(S, U)) :
    pullSecW U s = pullSecW V (S.presheaf.map (homOfLE hVU).op s) := by
  dsimp [pullSecW]
  have hnat : p1W.app V (S.presheaf.map (homOfLE hVU).op s) =
      W_sch.presheaf.map (homOfLE (fun x hx => hVU hx)).op (p1W.app U s) :=
    ConcreteCategory.congr_hom (p1W.naturality (homOfLE hVU).op) s
  rw [hnat]
  exact (W_sch.presheaf.germ_res_apply (homOfLE (fun x hx => hVU hx))
    (genericPoint W_sch) _ (p1W.app U s)).symm

/-- Nonemptiness of `p1W ⁻¹ᵁ basicOpen g` for `g =
  genS i` and pairwise products `genS i * genS j`. -/
private lemma ptW_in_basicOpen (i : Fin 4) :
    polyCoverW.pt.base default ∈ p1W ⁻¹ᵁ Proj.basicOpen gradingAS (genS i) := by
  change p1W.base (polyCoverW.pt.base default) ∈ Proj.basicOpen gradingAS (genS i)
  have hpt : (polyCoverW.pt ≫ p1W).base default = ptOneS.base default := by
    have : polyCoverW.pt ≫ p1W = ptOneS := pullback.lift_fst _ _ _
    rw [this]
  change (polyCoverW.pt ≫ p1W).base default ∈ _
  rw [hpt]
  have h0 : ptOneS.base default ∈ (chartSIso i).opensRange := polyCoverS.hpt_in i
  rw [chartSIso_opensRange i] at h0
  fin_cases i <;> exact h0

private lemma nonempty_p1W_basicOpen (i : Fin 4) :
    Nonempty (p1W ⁻¹ᵁ Proj.basicOpen gradingAS (genS i)) :=
  ⟨⟨polyCoverW.pt.base default, ptW_in_basicOpen i⟩⟩

private lemma nonempty_p1W_basicOpen_mul (i j : Fin 4) :
    Nonempty (p1W ⁻¹ᵁ Proj.basicOpen gradingAS (genS i * genS j)) :=
  ⟨⟨polyCoverW.pt.base default, by
    change p1W.base (polyCoverW.pt.base default) ∈ Proj.basicOpen gradingAS (genS i * genS j)
    rw [Proj.basicOpen_mul]
    exact ⟨ptW_in_basicOpen i, ptW_in_basicOpen j⟩⟩⟩

/-- Helper: `pullSecW` of `awayToSection (genS i) x` matches `awayMap` on `genS i * genS j`. -/
private lemma pullSecW_awayMap_left (i j : Fin 4)
    (x : HomogeneousLocalization.Away gradingAS (genS i)) :
    @pullSecW (Proj.basicOpen gradingAS (genS i)) (nonempty_p1W_basicOpen i)
        (Proj.awayToSection gradingAS (genS i) x) =
      @pullSecW (Proj.basicOpen gradingAS (genS i * genS j)) (nonempty_p1W_basicOpen_mul i j)
        (Proj.awayToSection gradingAS (genS i * genS j)
          (HomogeneousLocalization.awayMap gradingAS (genS_deg j) rfl x)) := by
  let _ := nonempty_p1W_basicOpen i
  let _ := nonempty_p1W_basicOpen_mul i j
  rw [pullSecW_res (Proj.basicOpen_mono _ _ _ ⟨genS j, rfl⟩)]
  congr 1
  exact (ConcreteCategory.congr_hom
    (Proj.awayMap_awayToSection gradingAS (genS_deg j) rfl) x).symm

private lemma pullSecW_awayMap_right (i j : Fin 4)
    (y : HomogeneousLocalization.Away gradingAS (genS j)) :
    @pullSecW (Proj.basicOpen gradingAS (genS j)) (nonempty_p1W_basicOpen j)
        (Proj.awayToSection gradingAS (genS j) y) =
      @pullSecW (Proj.basicOpen gradingAS (genS i * genS j)) (nonempty_p1W_basicOpen_mul i j)
        (Proj.awayToSection gradingAS (genS i * genS j)
          (HomogeneousLocalization.awayMap gradingAS (genS_deg i)
            (mul_comm (genS i) (genS j)) y)) := by
  let _ := nonempty_p1W_basicOpen j
  let _ := nonempty_p1W_basicOpen_mul i j
  rw [pullSecW_res (Proj.basicOpen_mono _ _ _ ⟨genS i, mul_comm (genS i) (genS j)⟩)]
  congr 1
  exact (ConcreteCategory.congr_hom
    (Proj.awayMap_awayToSection gradingAS (genS_deg i) (mul_comm (genS i) (genS j))) y).symm

/-- Our rational function `rW = p₁*(a/c) ∈ K(W_sch)` and the coordinate elements on each chart. -/
private def secW (i : Fin 4) (x : HomogeneousLocalization.Away gradingAS
    (genS i)) : W_sch.functionField :=
  @pullSecW (Proj.basicOpen gradingAS (genS i)) (nonempty_p1W_basicOpen i)
    (Proj.awayToSection gradingAS (genS i) x)

private def rW : W_sch.functionField := secW 2 (mkAS cS_deg 1 aS aS_deg)

private lemma rW_mul_va : rW * secW 0 (mkAS aS_deg 1 cS cS_deg) = 1 := by
  dsimp [rW, secW]
  rw [pullSecW_awayMap_right 0 2, pullSecW_awayMap_left 0 2]
  let _ := nonempty_p1W_basicOpen_mul 0 2
  rw [← pullSecW_mul, ← map_mul]
  refine (congrArg (pullSecW _) (congrArg (Proj.awayToSection gradingAS _)
    ((mul_comm _ _).trans (awayMap_AS_mul_eq_one aS_deg cS_deg cS_deg aS_deg
      (mul_comm cS aS))))).trans ?_
  rw [map_one, pullSecW_one]

private lemma rW_ne_zero : rW ≠ 0 := by
  intro h; have := rW_mul_va; rw [h, zero_mul] at this; exact zero_ne_one this

private lemma rW_mul_vd : rW * secW 1 (mkAS dS_deg 1 eS eS_deg) =
    secW 1 (mkAS dS_deg 1 bS bS_deg) := by
  dsimp [rW, secW]
  rw [pullSecW_awayMap_left 2 1, pullSecW_awayMap_right 2 1, pullSecW_awayMap_right 2 1]
  let _ := nonempty_p1W_basicOpen_mul 2 1
  rw [← pullSecW_mul, ← map_mul,
    awayMap_AS_mul_eq_right cS_deg dS_deg aS_deg eS_deg bS_deg rel_ae]

private lemma rW_eq_ue_ve :
    rW = secW 3 (mkAS eS_deg 1 cS cS_deg) * secW 3 (mkAS eS_deg 1 dS dS_deg) := by
  dsimp [rW, secW]
  let _ := nonempty_p1W_basicOpen 3
  rw [← pullSecW_mul, ← map_mul]
  have hb : mkAS eS_deg 1 cS cS_deg * mkAS eS_deg 1 dS dS_deg = mkAS eS_deg 1 bS bS_deg := by
    rw [← mul_one (mkAS eS_deg 1 bS bS_deg), ← mkAS_div_self eS_deg]
    exact mkAS_mul_eq eS_deg cS_deg dS_deg bS_deg eS_deg rel_be.symm
  rw [hb, pullSecW_awayMap_left 2 3, pullSecW_awayMap_right 2 3,
    awayMap_AS_eq_of_cross cS_deg eS_deg aS_deg bS_deg rel_ae]

/-- Evaluation of `W_sch.ord` on `secW i (e_i (X m))` inside `chartW i j`. -/
private lemma chartW_comp_p1W (i : Fin 4) (j : Fin 2) :
    chartW i j ≫ p1W =
      Spec.map (CommRingCat.ofHom
        ((polyTensorEquiv 2 1).toRingHom.comp Algebra.TensorProduct.includeLeftRingHom)) ≫
        chartSIso i := by
  unfold chartW p1W
  rw [Category.assoc, prodMapC_fst]
  have h1 : (specProdIso 2 1).hom ≫
      pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Poly 2))))
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Poly 1)))) =
      Spec.map (CommRingCat.ofHom
        ((polyTensorEquiv 2 1).toRingHom.comp Algebra.TensorProduct.includeLeftRingHom)) := by
    change Spec.map (polyTensorEquiv 2 1).toRingEquiv.toCommRingCatIso.hom ≫
      (pullbackSpecIso ℂ (Poly 2) (Poly 1)).inv ≫
      pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Poly 2))))
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Poly 1)))) = _
    rw [pullbackSpecIso_inv_fst, ← Spec.map_comp]; rfl
  rw [← Category.assoc, h1]

private lemma secW_chart_ord (i : Fin 4) (j : Fin 2)
    (e_i : Poly 2 ≃ₐ[ℂ] HomogeneousLocalization.Away gradingAS (genS i))
    (he_chart : chartSIso i = Spec.map (CommRingCat.ofHom e_i.symm.toRingHom) ≫
      Proj.awayι gradingAS (genS i) (genS_deg i) (by omega))
    (m : Fin 2) (P : Spec (CommRingCat.of (Poly 3))) :
    W_sch.ord (secW i (e_i (MvPolynomial.X m))) ((chartW i j).base P) =
      if P.asIdeal = Ideal.span {MvPolynomial.X (Fin.castAdd 1 m)} then 1 else 0 := by
  have hsub : (chartW i j).opensRange ≤ p1W ⁻¹ᵁ Proj.basicOpen gradingAS (genS i) := by
    rintro _ ⟨q, rfl⟩
    change (chartW i j ≫ p1W).base q ∈ Proj.basicOpen gradingAS (genS i)
    rw [chartW_comp_p1W]
    let q' : Spec (CommRingCat.of (Poly 2)) :=
      (Spec.map (CommRingCat.ofHom
        ((polyTensorEquiv 2 1).toRingHom.comp Algebra.TensorProduct.includeLeftRingHom))).base q
    have h0 : (chartSIso i).base q' ∈ (chartSIso i).opensRange := ⟨q', rfl⟩
    rw [chartSIso_opensRange i] at h0; fin_cases i <;> exact h0
  let s : Γ(W_sch, (chartW i j).opensRange) :=
    W_sch.presheaf.map (homOfLE hsub).op
      (p1W.app (Proj.basicOpen gradingAS (genS i))
        (Proj.awayToSection gradingAS (genS i) (e_i (MvPolynomial.X m))))
  have _ : Nonempty (chartW i j).opensRange := ⟨⟨(chartW i j).base P, P, rfl⟩⟩
  have hsec_eq : secW i (e_i (MvPolynomial.X m)) =
      W_sch.germToFunctionField (chartW i j).opensRange s := by
    dsimp [secW, pullSecW, s]
    exact (W_sch.presheaf.germ_res_apply (homOfLE hsub) (genericPoint W_sch) _ _).symm
  rw [hsec_eq]
  refine scheme_ord_of_chart_X (chartW i j) s (Fin.castAdd 1 m) ?_ P
  have hle_r : (⊤ : (Spec (CommRingCat.of (Poly 3))).Opens) ≤
      (chartW i j) ⁻¹ᵁ (chartW i j).opensRange := fun y _ => ⟨y, rfl⟩
  have hle_c : (⊤ : (Spec (CommRingCat.of (Poly 3))).Opens) ≤
      (chartW i j ≫ p1W) ⁻¹ᵁ Proj.basicOpen gradingAS (genS i) := fun y _ => hsub ⟨y, rfl⟩
  have happ_hom : p1W.appLE (Proj.basicOpen gradingAS (genS i)) (chartW i j).opensRange hsub ≫
      (chartW i j).appLE (chartW i j).opensRange ⊤ hle_r =
      (chartW i j ≫ p1W).appLE (Proj.basicOpen gradingAS (genS i)) ⊤ hle_c := by
    rw [Scheme.Hom.appLE_comp_appLE]
  have happ : (chartW i j).appLE (chartW i j).opensRange ⊤ hle_r s =
      (chartW i j ≫ p1W).appLE (Proj.basicOpen gradingAS (genS i)) ⊤
        (fun y _ => hsub ⟨y, rfl⟩)
        (Proj.awayToSection gradingAS (genS i) (e_i (MvPolynomial.X m))) :=
    ConcreteCategory.congr_hom happ_hom
      (Proj.awayToSection gradingAS (genS i) (e_i (MvPolynomial.X m)))
  rw [happ]
  have hpull : (Proj.awayToSection gradingAS (genS i) ≫
      (chartW i j ≫ p1W).appLE (Proj.basicOpen gradingAS (genS i)) ⊤
        (fun y _ => hsub ⟨y, rfl⟩)) (e_i (MvPolynomial.X m)) =
      (Scheme.ΓSpecIso (CommRingCat.of (Poly 3))).inv (MvPolynomial.X (Fin.castAdd 1 m)) := by
    have hfac : chartW i j ≫ p1W =
        Spec.map (CommRingCat.ofHom
          (((polyTensorEquiv 2 1).toRingHom.comp
            Algebra.TensorProduct.includeLeftRingHom).comp e_i.symm.toRingHom)) ≫
          Proj.awayι gradingAS (genS i) (genS_deg i) (by omega) := by
      rw [chartW_comp_p1W, he_chart, ← Category.assoc, ← Spec.map_comp]; rfl
    have hle1 : (⊤ : (Spec (CommRingCat.of (HomogeneousLocalization.Away gradingAS
      (genS i)))).Opens) ≤
        (Proj.awayι gradingAS (genS i) (genS_deg i) (by omega)) ⁻¹ᵁ
          Proj.basicOpen gradingAS (genS i) := fun y _ => by
      have h0 : (Proj.awayι gradingAS (genS i) (genS_deg i) (by omega)).base y ∈
          (Proj.awayι gradingAS (genS i) (genS_deg i) (by omega)).opensRange := ⟨y, rfl⟩
      rwa [Proj.opensRange_awayι] at h0
    have hle2 : (⊤ : (Spec (CommRingCat.of (Poly 3))).Opens) ≤
        (Spec.map (CommRingCat.ofHom
          (((polyTensorEquiv 2 1).toRingHom.comp
            Algebra.TensorProduct.includeLeftRingHom).comp e_i.symm.toRingHom))) ⁻¹ᵁ ⊤ :=
      fun _ _ => trivial
    have hcomp_app : (chartW i j ≫ p1W).appLE (Proj.basicOpen gradingAS (genS i)) ⊤
        (fun y _ => hsub ⟨y, rfl⟩) =
        (Proj.awayι gradingAS (genS i) (genS_deg i) (by omega)).appLE _ ⊤ hle1 ≫
          (Spec.map (CommRingCat.ofHom
            (((polyTensorEquiv 2 1).toRingHom.comp
              Algebra.TensorProduct.includeLeftRingHom).comp e_i.symm.toRingHom))).appLE ⊤ ⊤ hle2 :=
                by
      rw [Scheme.Hom.appLE_comp_appLE]
      exact appLE_congr_hom hfac _ _
    rw [hcomp_app, ← Category.assoc, awayι_appLE_awayToSection gradingAS (genS_deg i) hle1,
      specMap_appLE_ΓSpecIso_inv]
    change (Scheme.ΓSpecIso (CommRingCat.of (Poly 3))).inv
      ((polyTensorEquiv 2 1) ((e_i.symm (e_i (MvPolynomial.X m))) ⊗ₜ[ℂ] (1 : Poly 1))) = _
    rw [e_i.symm_apply_apply]
    exact congrArg _ (polyTensorEquiv_X_tmul 2 1 m)
  rw [← ConcreteCategory.comp_apply (f := Proj.awayToSection gradingAS (genS i)), hpull]
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (CommRingCat.of (Poly 3))).inv_hom_id _

private lemma secW_ne_zero_of_X (i : Fin 4)
    (e_i : Poly 2 ≃ₐ[ℂ] HomogeneousLocalization.Away gradingAS (genS i))
    (he_chart : chartSIso i = Spec.map (CommRingCat.ofHom e_i.symm.toRingHom) ≫
      Proj.awayι gradingAS (genS i) (genS_deg i) (by omega))
    (m : Fin 2) :
    secW i (e_i (MvPolynomial.X m)) ≠ 0 := by
  intro h
  have h1 := secW_chart_ord i 0 e_i he_chart m
    ⟨Ideal.span {MvPolynomial.X (Fin.castAdd 1 m)},
      (Ideal.span_singleton_prime (MvPolynomial.X_ne_zero _)).mpr (prime_X_poly _)⟩
  rw [h, Scheme.ord_zero] at h1
  simp at h1

/-- Charts on `Q_sch = P1 ×_ℂ P1` and generic-point helpers. -/
private def chartQ (a b : Fin 2) : Spec (CommRingCat.of (Poly 2)) ⟶ Q_sch :=
  (specProdIso 1 1).hom ≫
    prodMapC (chartPoly (k := 1) a) (chartPoly (k := 1) b) (chartPoly1_comp a) (chartPoly1_comp b)

private instance isOpenImmersion_chartQ (a b : Fin 2) : IsOpenImmersion (chartQ a b) := by
  dsimp [chartQ]; infer_instance

private lemma genericPoint_of_openImmersion_spec {Z : Scheme.{0}} [IsIntegral Z] {k : ℕ}
    (u : Spec (CommRingCat.of (Poly k)) ⟶ Z) [IsOpenImmersion u] :
    u.base ⟨⊥, Ideal.isPrime_bot⟩ = genericPoint Z := by
  let p0 : Spec (CommRingCat.of (Poly k)) := ⟨⊥, Ideal.isPrime_bot⟩
  have hcl0 : closure ({p0} : Set (Spec (CommRingCat.of (Poly k)))) = Set.univ := by
    refine Set.Subset.antisymm (Set.subset_univ _) fun y _ =>
      mem_closure_iff.mpr fun V hV hyV => ?_
    obtain ⟨_, ⟨f, rfl⟩, hyf, hsub⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hyV hV
    refine ⟨p0, hsub ?_, rfl⟩
    intro hf
    rw [Ideal.mem_bot] at hf
    exact hyf (hf ▸ y.asIdeal.zero_mem)
  have hgen : IsGenericPoint (u.base p0) Set.univ := by
    refine Set.Subset.antisymm (Set.subset_univ _) fun z _ =>
      mem_closure_iff.mpr fun V hV hzV => ?_
    have hVU : (V ∩ Set.range u.base).Nonempty := by
      have hUne : (Set.range u.base).Nonempty := ⟨u.base p0, p0, rfl⟩
      simpa using (@PreirreducibleSpace.isPreirreducible_univ Z _ _) V (Set.range u.base)
        hV u.isOpenEmbedding.isOpen_range (by simpa using ⟨z, hzV⟩) (by simpa using hUne)
    obtain ⟨_, hwV, y, rfl⟩ := hVU
    have hy : y ∈ closure ({p0} : Set (Spec (CommRingCat.of (Poly k)))) := by
      rw [hcl0]; trivial
    obtain ⟨t, htV, ht0⟩ := (mem_closure_iff.mp hy) (u.base ⁻¹' V) (hV.preimage u.continuous) hwV
    have htp : t = p0 := ht0
    exact ⟨u.base t, htV, by rw [htp]; rfl⟩
  exact hgen.eq (genericPoint_spec Z)

/-- The three prime divisors `E×P1, L×P1,
  H×P1` inside `W_sch = S ×_ℂ P1` and their generic points. -/
private def ιEP : Q_sch ⟶ W_sch := prodMapC ιE (𝟙 P1) ιE_comp_sS (Category.id_comp sP1)
private def ιLP : Q_sch ⟶ W_sch := prodMapC ιL (𝟙 P1) ιL_comp_sS (Category.id_comp sP1)
private def ιHP : Q_sch ⟶ W_sch := prodMapC ιH (𝟙 P1) ιH_comp_sS (Category.id_comp sP1)

private def η_EP : W_sch := ιEP.base (genericPoint Q_sch)
private def η_LP : W_sch := ιLP.base (genericPoint Q_sch)
private def η_HP : W_sch := ιHP.base (genericPoint Q_sch)

private lemma ker_aeval_0_X0_X1 :
    RingHom.ker (MvPolynomial.aeval ![0, MvPolynomial.X 0, MvPolynomial.X 1] :
      Poly 3 →ₐ[ℂ] Poly 2).toRingHom = Ideal.span {MvPolynomial.X 0} := by
  let ev : Poly 3 →ₐ[ℂ] Poly 2 := MvPolynomial.aeval ![0, MvPolynomial.X 0, MvPolynomial.X 1]
  let sec : Poly 2 →ₐ[ℂ] Poly 3 := MvPolynomial.aeval ![MvPolynomial.X 1, MvPolynomial.X 2]
  refine le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (by
    change ev (MvPolynomial.X 0) = 0; simp [ev])))
  have hsub : ∀ r : Poly 3, r - sec (ev r) ∈ Ideal.span {MvPolynomial.X 0} := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C c =>
      have hc : sec (ev (MvPolynomial.C c)) = MvPolynomial.C c := by
        have h1 : ev (MvPolynomial.C c) = MvPolynomial.C c := by
          change MvPolynomial.aeval _ (MvPolynomial.C c) = _
          rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
        rw [h1]
        change MvPolynomial.aeval _ (MvPolynomial.C c) = _
        rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      rw [hc, sub_self]; exact Ideal.zero_mem _
    | add r1 r2 h1 h2 =>
      have h := Ideal.add_mem _ h1 h2
      rw [map_add, map_add, show r1 + r2 - (sec (ev r1) + sec (ev r2)) =
        (r1 - sec (ev r1)) + (r2 - sec (ev r2)) by ring]
      exact h
    | mul_X r i hr =>
      fin_cases i <;> dsimp
      · have h0 : ev (r * MvPolynomial.X 0) = 0 := by
          rw [map_mul, show ev (MvPolynomial.X 0) = 0 by simp [ev], mul_zero]
        rw [h0, map_zero, sub_zero]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
      · have h1 : sec (ev (MvPolynomial.X 1)) = MvPolynomial.X 1 := by simp [ev, sec]
        rw [map_mul, map_mul, h1, ← sub_mul]
        exact Ideal.mul_mem_right _ _ hr
      · have h2 : sec (ev (MvPolynomial.X 2)) = MvPolynomial.X 2 := by simp [ev, sec]
        rw [map_mul, map_mul, h2, ← sub_mul]
        exact Ideal.mul_mem_right _ _ hr
  intro p hp
  rw [RingHom.mem_ker] at hp
  have h := hsub p
  change p - sec (ev p) ∈ _ at h
  rw [show ev p = 0 from hp, map_zero, sub_zero] at h
  exact h

private lemma ker_aeval_X0_0_X1 :
    RingHom.ker (MvPolynomial.aeval ![MvPolynomial.X 0, 0, MvPolynomial.X 1] :
      Poly 3 →ₐ[ℂ] Poly 2).toRingHom = Ideal.span {MvPolynomial.X 1} := by
  let ev : Poly 3 →ₐ[ℂ] Poly 2 := MvPolynomial.aeval ![MvPolynomial.X 0, 0, MvPolynomial.X 1]
  let sec : Poly 2 →ₐ[ℂ] Poly 3 := MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 2]
  refine le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (by
    change ev (MvPolynomial.X 1) = 0; simp [ev])))
  have hsub : ∀ r : Poly 3, r - sec (ev r) ∈ Ideal.span {MvPolynomial.X 1} := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C c =>
      have hc : sec (ev (MvPolynomial.C c)) = MvPolynomial.C c := by
        have h1 : ev (MvPolynomial.C c) = MvPolynomial.C c := by
          change MvPolynomial.aeval _ (MvPolynomial.C c) = _
          rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
        rw [h1]
        change MvPolynomial.aeval _ (MvPolynomial.C c) = _
        rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      rw [hc, sub_self]; exact Ideal.zero_mem _
    | add r1 r2 h1 h2 =>
      have h := Ideal.add_mem _ h1 h2
      rw [map_add, map_add, show r1 + r2 - (sec (ev r1) + sec (ev r2)) =
        (r1 - sec (ev r1)) + (r2 - sec (ev r2)) by ring]
      exact h
    | mul_X r i hr =>
      fin_cases i <;> dsimp
      · have h0 : sec (ev (MvPolynomial.X 0)) = MvPolynomial.X 0 := by simp [ev, sec]
        rw [map_mul, map_mul, h0, ← sub_mul]
        exact Ideal.mul_mem_right _ _ hr
      · have h1 : ev (r * MvPolynomial.X 1) = 0 := by
          rw [map_mul, show ev (MvPolynomial.X 1) = 0 by simp [ev], mul_zero]
        rw [h1, map_zero, sub_zero]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
      · have h2 : sec (ev (MvPolynomial.X 2)) = MvPolynomial.X 2 := by simp [ev, sec]
        rw [map_mul, map_mul, h2, ← sub_mul]
        exact Ideal.mul_mem_right _ _ hr
  intro p hp
  rw [RingHom.mem_ker] at hp
  have h := hsub p
  change p - sec (ev p) ∈ _ at h
  rw [show ev p = 0 from hp, map_zero, sub_zero] at h
  exact h

/-- Generic chart identification: if `chartPoly a ≫ ιC = Spec.map α ≫ chartSIso i`, then
`chartQ a j ≫ prodMapC ιC id = Spec.map (α ⊗ id) ≫ chartW i j`, identifying `η_{C×P1}` in
`chartW i j` with `ker (α ⊗ id)`. -/
private lemma chartQ_prod_eq_0_X (ιC : P1 ⟶ S) (hC : ιC ≫ sS = sP1) (a j : Fin 2) (i : Fin 4)
    (hch : chartPoly (k := 1) a ≫ ιC =
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.aeval ![0, MvPolynomial.X 0] : Poly 2 →ₐ[ℂ] Poly 1).toRingHom) ≫
        chartSIso i) :
    chartQ a j ≫ prodMapC ιC (𝟙 P1) hC (Category.id_comp sP1) =
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.aeval ![0, MvPolynomial.X 0, MvPolynomial.X 1] :
          Poly 3 →ₐ[ℂ] Poly 2).toRingHom) ≫ chartW i j := by
  apply pullback.hom_ext
  · unfold chartQ chartW
    rw [Category.assoc, prodMapC_fst, Category.assoc ((specProdIso 1 1).hom),
      ← Category.assoc (prodMapC _ _ _ _), prodMapC_fst, Category.assoc, hch,
      Category.assoc, Category.assoc, prodMapC_fst]
    simp only [← Category.assoc]
    refine congrArg (· ≫ chartSIso i) ?_
    simp only [Category.assoc]
    change (Spec.map (polyTensorEquiv 1 1).toRingEquiv.toCommRingCatIso.hom ≫
        (pullbackSpecIso ℂ (Poly 1) (Poly 1)).inv) ≫
      pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Poly 1))))
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Poly 1)))) ≫ Spec.map _ =
      Spec.map _ ≫ (Spec.map (polyTensorEquiv 2 1).toRingEquiv.toCommRingCatIso.hom ≫
        (pullbackSpecIso ℂ (Poly 2) (Poly 1)).inv) ≫
      pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Poly 2))))
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Poly 1))))
    rw [Category.assoc (Spec.map (polyTensorEquiv 1 1).toRingEquiv.toCommRingCatIso.hom),
      ← Category.assoc ((pullbackSpecIso ℂ (Poly 1) (Poly 1)).inv), pullbackSpecIso_inv_fst,
      Category.assoc (Spec.map (polyTensorEquiv 2 1).toRingEquiv.toCommRingCatIso.hom),
      pullbackSpecIso_inv_fst,
      ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro f
    induction f using MvPolynomial.induction_on with
    | C c =>
      change polyTensorEquiv 1 1 ((MvPolynomial.aeval ![0,
        MvPolynomial.X 0] (MvPolynomial.C c)) ⊗ₜ 1) =
        MvPolynomial.aeval ![0, MvPolynomial.X 0, MvPolynomial.X 1]
          (polyTensorEquiv 2 1 (MvPolynomial.C c ⊗ₜ 1))
      rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        polyTensorEquiv_C_tmul, polyTensorEquiv_C_tmul,
        MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    | add f1 f2 h1 h2 =>
      simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, map_add] at h1 h2 ⊢
      exact congrArg₂ (· + ·) h1 h2
    | mul_X f r hf =>
      simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, map_mul] at hf ⊢
      rw [hf]; apply congrArg (_ * ·)
      fin_cases r
      · dsimp
        change polyTensorEquiv 1 1
            ((MvPolynomial.aeval ![0, MvPolynomial.X 0] (MvPolynomial.X 0)) ⊗ₜ[ℂ] (1 : Poly 1)) =
          MvPolynomial.aeval ![0, MvPolynomial.X 0, MvPolynomial.X 1]
            (polyTensorEquiv 2 1 (MvPolynomial.X 0 ⊗ₜ[ℂ] (1 : Poly 1)))
        rw [MvPolynomial.aeval_X, polyTensorEquiv_X_tmul]
        change polyTensorEquiv 1 1 ((0 : Poly 1) ⊗ₜ[ℂ] (1 : Poly 1)) =
          MvPolynomial.aeval ![0, MvPolynomial.X 0, MvPolynomial.X 1] (MvPolynomial.X 0)
        rw [TensorProduct.zero_tmul, map_zero, MvPolynomial.aeval_X]; rfl
      · dsimp
        change polyTensorEquiv 1 1
            ((MvPolynomial.aeval ![0, MvPolynomial.X 0] (MvPolynomial.X 1)) ⊗ₜ[ℂ] (1 : Poly 1)) =
          MvPolynomial.aeval ![0, MvPolynomial.X 0, MvPolynomial.X 1]
            (polyTensorEquiv 2 1 (MvPolynomial.X 1 ⊗ₜ[ℂ] (1 : Poly 1)))
        rw [MvPolynomial.aeval_X, polyTensorEquiv_X_tmul]
        change polyTensorEquiv 1 1 ((MvPolynomial.X 0 : Poly 1) ⊗ₜ[ℂ] (1 : Poly 1)) =
          MvPolynomial.aeval ![0, MvPolynomial.X 0, MvPolynomial.X 1] (MvPolynomial.X 1)
        rw [polyTensorEquiv_X_tmul, MvPolynomial.aeval_X]; rfl
  · unfold chartQ chartW
    rw [Category.assoc, prodMapC_snd, Category.comp_id, Category.assoc ((specProdIso 1 1).hom),
      prodMapC_snd, Category.assoc, Category.assoc, prodMapC_snd]
    simp only [← Category.assoc]
    refine congrArg (· ≫ chartPoly (k := 1) j) ?_
    simp only [Category.assoc]
    change (Spec.map (polyTensorEquiv 1 1).toRingEquiv.toCommRingCatIso.hom ≫
        (pullbackSpecIso ℂ (Poly 1) (Poly 1)).inv) ≫
      pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Poly 1))))
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Poly 1)))) =
      Spec.map _ ≫ (Spec.map (polyTensorEquiv 2 1).toRingEquiv.toCommRingCatIso.hom ≫
        (pullbackSpecIso ℂ (Poly 2) (Poly 1)).inv) ≫
      pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Poly 2))))
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Poly 1))))
    rw [Category.assoc (Spec.map (polyTensorEquiv 1 1).toRingEquiv.toCommRingCatIso.hom),
      pullbackSpecIso_inv_snd,
      Category.assoc (Spec.map (polyTensorEquiv 2 1).toRingEquiv.toCommRingCatIso.hom),
      pullbackSpecIso_inv_snd,
      ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro f
    induction f using MvPolynomial.induction_on with
    | C c =>
      change polyTensorEquiv 1 1 (1 ⊗ₜ MvPolynomial.C c) =
        MvPolynomial.aeval ![0, MvPolynomial.X 0, MvPolynomial.X 1]
          (polyTensorEquiv 2 1 (1 ⊗ₜ MvPolynomial.C c))
      rw [polyTensorEquiv_tmul_C, polyTensorEquiv_tmul_C,
        MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    | add f1 f2 h1 h2 =>
      simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, map_add] at h1 h2 ⊢
      exact congrArg₂ (· + ·) h1 h2
    | mul_X f r hf =>
      simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, map_mul] at hf ⊢
      rw [hf]; apply congrArg (_ * ·); fin_cases r
      change polyTensorEquiv 1 1 (1 ⊗ₜ MvPolynomial.X 0) =
        MvPolynomial.aeval ![0, MvPolynomial.X 0, MvPolynomial.X 1]
          (polyTensorEquiv 2 1 (1 ⊗ₜ MvPolynomial.X 0))
      rw [polyTensorEquiv_tmul_X, polyTensorEquiv_tmul_X]; simp

private lemma chartQ_prod_eq_X_0 (ιC : P1 ⟶ S) (hC : ιC ≫ sS = sP1) (a j : Fin 2) (i : Fin 4)
    (hch : chartPoly (k := 1) a ≫ ιC =
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.aeval ![MvPolynomial.X 0, 0] : Poly 2 →ₐ[ℂ] Poly 1).toRingHom) ≫
        chartSIso i) :
    chartQ a j ≫ prodMapC ιC (𝟙 P1) hC (Category.id_comp sP1) =
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.aeval ![MvPolynomial.X 0, 0, MvPolynomial.X 1] :
          Poly 3 →ₐ[ℂ] Poly 2).toRingHom) ≫ chartW i j := by
  apply pullback.hom_ext
  · unfold chartQ chartW
    rw [Category.assoc, prodMapC_fst, Category.assoc ((specProdIso 1 1).hom),
      ← Category.assoc (prodMapC _ _ _ _), prodMapC_fst, Category.assoc, hch,
      Category.assoc, Category.assoc, prodMapC_fst]
    simp only [← Category.assoc]
    refine congrArg (· ≫ chartSIso i) ?_
    simp only [Category.assoc]
    change (Spec.map (polyTensorEquiv 1 1).toRingEquiv.toCommRingCatIso.hom ≫
        (pullbackSpecIso ℂ (Poly 1) (Poly 1)).inv) ≫
      pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Poly 1))))
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Poly 1)))) ≫ Spec.map _ =
      Spec.map _ ≫ (Spec.map (polyTensorEquiv 2 1).toRingEquiv.toCommRingCatIso.hom ≫
        (pullbackSpecIso ℂ (Poly 2) (Poly 1)).inv) ≫
      pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Poly 2))))
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Poly 1))))
    rw [Category.assoc (Spec.map (polyTensorEquiv 1 1).toRingEquiv.toCommRingCatIso.hom),
      ← Category.assoc ((pullbackSpecIso ℂ (Poly 1) (Poly 1)).inv), pullbackSpecIso_inv_fst,
      Category.assoc (Spec.map (polyTensorEquiv 2 1).toRingEquiv.toCommRingCatIso.hom),
      pullbackSpecIso_inv_fst,
      ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro f
    induction f using MvPolynomial.induction_on with
    | C c =>
      change polyTensorEquiv 1 1 ((MvPolynomial.aeval ![MvPolynomial.X 0,
        0] (MvPolynomial.C c)) ⊗ₜ 1) =
        MvPolynomial.aeval ![MvPolynomial.X 0, 0, MvPolynomial.X 1]
          (polyTensorEquiv 2 1 (MvPolynomial.C c ⊗ₜ 1))
      rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        polyTensorEquiv_C_tmul, polyTensorEquiv_C_tmul,
        MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    | add f1 f2 h1 h2 =>
      simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, map_add] at h1 h2 ⊢
      exact congrArg₂ (· + ·) h1 h2
    | mul_X f r hf =>
      simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, map_mul] at hf ⊢
      rw [hf]; apply congrArg (_ * ·)
      fin_cases r
      · dsimp
        change polyTensorEquiv 1 1
            ((MvPolynomial.aeval ![MvPolynomial.X 0, 0] (MvPolynomial.X 0)) ⊗ₜ[ℂ] (1 : Poly 1)) =
          MvPolynomial.aeval ![MvPolynomial.X 0, 0, MvPolynomial.X 1]
            (polyTensorEquiv 2 1 (MvPolynomial.X 0 ⊗ₜ[ℂ] (1 : Poly 1)))
        rw [MvPolynomial.aeval_X, polyTensorEquiv_X_tmul]
        change polyTensorEquiv 1 1 ((MvPolynomial.X 0 : Poly 1) ⊗ₜ[ℂ] (1 : Poly 1)) =
          MvPolynomial.aeval ![MvPolynomial.X 0, 0, MvPolynomial.X 1] (MvPolynomial.X 0)
        rw [polyTensorEquiv_X_tmul, MvPolynomial.aeval_X]; rfl
      · dsimp
        change polyTensorEquiv 1 1
            ((MvPolynomial.aeval ![MvPolynomial.X 0, 0] (MvPolynomial.X 1)) ⊗ₜ[ℂ] (1 : Poly 1)) =
          MvPolynomial.aeval ![MvPolynomial.X 0, 0, MvPolynomial.X 1]
            (polyTensorEquiv 2 1 (MvPolynomial.X 1 ⊗ₜ[ℂ] (1 : Poly 1)))
        rw [MvPolynomial.aeval_X, polyTensorEquiv_X_tmul]
        change polyTensorEquiv 1 1 ((0 : Poly 1) ⊗ₜ[ℂ] (1 : Poly 1)) =
          MvPolynomial.aeval ![MvPolynomial.X 0, 0, MvPolynomial.X 1] (MvPolynomial.X 1)
        rw [TensorProduct.zero_tmul, map_zero, MvPolynomial.aeval_X]; rfl
  · unfold chartQ chartW
    rw [Category.assoc, prodMapC_snd, Category.comp_id, Category.assoc ((specProdIso 1 1).hom),
      prodMapC_snd, Category.assoc, Category.assoc, prodMapC_snd]
    simp only [← Category.assoc]
    refine congrArg (· ≫ chartPoly (k := 1) j) ?_
    simp only [Category.assoc]
    change (Spec.map (polyTensorEquiv 1 1).toRingEquiv.toCommRingCatIso.hom ≫
        (pullbackSpecIso ℂ (Poly 1) (Poly 1)).inv) ≫
      pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Poly 1))))
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Poly 1)))) =
      Spec.map _ ≫ (Spec.map (polyTensorEquiv 2 1).toRingEquiv.toCommRingCatIso.hom ≫
        (pullbackSpecIso ℂ (Poly 2) (Poly 1)).inv) ≫
      pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Poly 2))))
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Poly 1))))
    rw [Category.assoc (Spec.map (polyTensorEquiv 1 1).toRingEquiv.toCommRingCatIso.hom),
      pullbackSpecIso_inv_snd,
      Category.assoc (Spec.map (polyTensorEquiv 2 1).toRingEquiv.toCommRingCatIso.hom),
      pullbackSpecIso_inv_snd,
      ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro f
    induction f using MvPolynomial.induction_on with
    | C c =>
      change polyTensorEquiv 1 1 (1 ⊗ₜ MvPolynomial.C c) =
        MvPolynomial.aeval ![MvPolynomial.X 0, 0, MvPolynomial.X 1]
          (polyTensorEquiv 2 1 (1 ⊗ₜ MvPolynomial.C c))
      rw [polyTensorEquiv_tmul_C, polyTensorEquiv_tmul_C,
        MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    | add f1 f2 h1 h2 =>
      simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, map_add] at h1 h2 ⊢
      exact congrArg₂ (· + ·) h1 h2
    | mul_X f r hf =>
      simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, map_mul] at hf ⊢
      rw [hf]; apply congrArg (_ * ·); fin_cases r
      change polyTensorEquiv 1 1 (1 ⊗ₜ MvPolynomial.X 0) =
        MvPolynomial.aeval ![MvPolynomial.X 0, 0, MvPolynomial.X 1]
          (polyTensorEquiv 2 1 (1 ⊗ₜ MvPolynomial.X 0))
      rw [polyTensorEquiv_tmul_X, polyTensorEquiv_tmul_X]; simp

private lemma chartW_eq_eta_of_0_X {ιC : P1 ⟶ S} {hC : ιC ≫ sS = sP1} {a j : Fin 2} {i : Fin 4}
    (hch : chartPoly (k := 1) a ≫ ιC =
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.aeval ![0, MvPolynomial.X 0] : Poly 2 →ₐ[ℂ] Poly 1).toRingHom) ≫
        chartSIso i) (P : Spec (CommRingCat.of (Poly 3))) :
    (chartW i j).base P = (prodMapC ιC (𝟙 P1) hC (Category.id_comp sP1)).base (genericPoint Q_sch) ↔
      P.asIdeal = Ideal.span {MvPolynomial.X 0} := by
  have heq : (prodMapC ιC (𝟙 P1) hC (Category.id_comp sP1)).base (genericPoint Q_sch) =
      (chartW i j).base ((Spec.map (CommRingCat.ofHom
        (MvPolynomial.aeval ![0, MvPolynomial.X 0, MvPolynomial.X 1] :
          Poly 3 →ₐ[ℂ] Poly 2).toRingHom)).base ⟨⊥, Ideal.isPrime_bot⟩) := by
    rw [← genericPoint_of_openImmersion_spec (chartQ a j)]
    exact congrArg (fun m => m.base ⟨⊥, Ideal.isPrime_bot⟩)
      (chartQ_prod_eq_0_X ιC hC a j i hch)
  rw [heq, (chartW i j).isOpenEmbedding.injective.eq_iff]
  have hker : ((Spec.map (CommRingCat.ofHom
      (MvPolynomial.aeval ![0, MvPolynomial.X 0, MvPolynomial.X 1] :
        Poly 3 →ₐ[ℂ] Poly 2).toRingHom)).base ⟨⊥, Ideal.isPrime_bot⟩).asIdeal =
      Ideal.span {MvPolynomial.X 0} := ker_aeval_0_X0_X1
  exact ⟨fun h => h ▸ hker, fun h => PrimeSpectrum.ext (h.trans hker.symm)⟩

private lemma chartW_eq_eta_of_X_0 {ιC : P1 ⟶ S} {hC : ιC ≫ sS = sP1} {a j : Fin 2} {i : Fin 4}
    (hch : chartPoly (k := 1) a ≫ ιC =
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.aeval ![MvPolynomial.X 0, 0] : Poly 2 →ₐ[ℂ] Poly 1).toRingHom) ≫
        chartSIso i) (P : Spec (CommRingCat.of (Poly 3))) :
    (chartW i j).base P = (prodMapC ιC (𝟙 P1) hC (Category.id_comp sP1)).base (genericPoint Q_sch) ↔
      P.asIdeal = Ideal.span {MvPolynomial.X 1} := by
  have heq : (prodMapC ιC (𝟙 P1) hC (Category.id_comp sP1)).base (genericPoint Q_sch) =
      (chartW i j).base ((Spec.map (CommRingCat.ofHom
        (MvPolynomial.aeval ![MvPolynomial.X 0, 0, MvPolynomial.X 1] :
          Poly 3 →ₐ[ℂ] Poly 2).toRingHom)).base ⟨⊥, Ideal.isPrime_bot⟩) := by
    rw [← genericPoint_of_openImmersion_spec (chartQ a j)]
    exact congrArg (fun m => m.base ⟨⊥, Ideal.isPrime_bot⟩)
      (chartQ_prod_eq_X_0 ιC hC a j i hch)
  rw [heq, (chartW i j).isOpenEmbedding.injective.eq_iff]
  have hker : ((Spec.map (CommRingCat.ofHom
      (MvPolynomial.aeval ![MvPolynomial.X 0, 0, MvPolynomial.X 1] :
        Poly 3 →ₐ[ℂ] Poly 2).toRingHom)).base ⟨⊥, Ideal.isPrime_bot⟩).asIdeal =
      Ideal.span {MvPolynomial.X 1} := ker_aeval_X0_0_X1
  exact ⟨fun h => h ▸ hker, fun h => PrimeSpectrum.ext (h.trans hker.symm)⟩

private lemma chartW_ne_eta_of_disj {ιC : P1 ⟶ S} {hC : ιC ≫ sS = sP1} {i : Fin 4} {j : Fin 2}
    (hdisj : ιC.base ⁻¹' Set.range (chartSIso i).base = ∅)
    (P : Spec (CommRingCat.of (Poly 3))) :
    (chartW i j).base P ≠
      (prodMapC ιC (𝟙 P1) hC (Category.id_comp sP1)).base (genericPoint Q_sch) := by
  intro heq
  have hm : (chartW i j).base P ∈ Set.range (chartW i j).base := ⟨P, rfl⟩
  rw [heq, range_chartW] at hm
  have h1 : (pullback.fst sP1 sP1 ≫ ιC).base (genericPoint Q_sch) ∈
      Set.range (chartSIso i).base := by
    rw [← prodMapC_fst ιC (𝟙 P1) hC (Category.id_comp sP1)]; exact hm.1
  exact Set.notMem_empty ((pullback.fst sP1 sP1).base (genericPoint Q_sch)) (hdisj ▸ h1)

private lemma ite_int_congr {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) (a b : ℤ) :
    (if P then a else b) = (if Q then a else b) := by
  by_cases hP : P
  · rw [if_pos hP, if_pos (h.mp hP)]
  · rw [if_neg hP, if_neg (fun hQ => hP (h.mpr hQ))]

/-- Exact formula for the principal divisor `div_{W_sch}(rW) = [E×P1] + [L×P1] - [H×P1]`. -/
private lemma ord_rW_eq (z : W_sch) :
    open Classical in
    W_sch.ord rW z =
      (if z = η_EP then (1 : ℤ) else 0) +
      (if z = η_LP then 1 else 0) -
      (if z = η_HP then 1 else 0) := by
  classical
  obtain ⟨i, q1, hq1⟩ : ∃ (i : Fin 4) (q : Spec (CommRingCat.of (Poly 2))),
      (chartSIso i).base q = p1W.base z := polyCoverS.hcov (p1W.base z)
  obtain ⟨j, q2, hq2⟩ : ∃ (j : Fin 2) (q : Spec (CommRingCat.of (Poly 1))),
      (chartPoly (k := 1) j).base q = p2W.base z := polyCoverP1.hcov (p2W.base z)
  have hz_in : z ∈ Set.range (chartW i j).base := by
    rw [range_chartW]; exact ⟨⟨q1, hq1⟩, ⟨q2, hq2⟩⟩
  obtain ⟨P, rfl⟩ := hz_in
  fin_cases i <;> dsimp
  · -- `i = 0` (`D_+(a)`): `rW = (c/a)⁻¹`, only `H×P1` meets (`X 1 = 0`).
    have hEP : (chartW 0 j).base P ≠ η_EP := chartW_ne_eta_of_disj (hC :=
      ιE_comp_sS) ιE_preimage_0 P
    have hLP : (chartW 0 j).base P ≠ η_LP := chartW_ne_eta_of_disj (hC :=
      ιL_comp_sS) ιL_preimage_0 P
    have hHP := chartW_eq_eta_of_X_0 (hC := ιH_comp_sS) (j := j) chartPoly_ιH_0 P
    have hinv : rW = (secW 0 (chartA (MvPolynomial.X 1)))⁻¹ := by
      rw [chartA_X1]; exact eq_inv_of_mul_eq_one_left rW_mul_va
    have hne : secW 0 (chartA (MvPolynomial.X 1)) ≠ 0 := secW_ne_zero_of_X 0 chartA rfl 1
    rw [hinv, scheme_ord_inv hne, secW_chart_ord 0 j chartA rfl 1 P,
      if_neg hEP, if_neg hLP,
      ite_int_congr (show (chartW 0 j).base P = η_HP ↔ _ from hHP) 1 0,
      ite_int_congr (show (P.asIdeal = Ideal.span {MvPolynomial.X (Fin.castAdd 1 1)}) ↔
        (P.asIdeal = Ideal.span {MvPolynomial.X 1}) from Iff.rfl) 1 0]
    split_ifs <;> omega
  · -- `i = 1` (`D_+(d)`): `rW * (e/d) = (b/d)`, `L×P1` is `X 0 = 0`, `H×P1` is `X 1 = 0`.
    have hEP : (chartW 1 j).base P ≠ η_EP := chartW_ne_eta_of_disj (hC :=
      ιE_comp_sS) ιE_preimage_1 P
    have hLP := chartW_eq_eta_of_0_X (hC := ιL_comp_sS) (j := j) chartPoly_ιL_0 P
    have hHP := chartW_eq_eta_of_X_0 (hC := ιH_comp_sS) (j := j) chartPoly_ιH_1 P
    have hne0 : secW 1 (chartD (MvPolynomial.X 0)) ≠ 0 := secW_ne_zero_of_X 1 chartD rfl 0
    have hne1 : secW 1 (chartD (MvPolynomial.X 1)) ≠ 0 := secW_ne_zero_of_X 1 chartD rfl 1
    have hmul : W_sch.ord rW ((chartW 1 j).base P) +
        W_sch.ord (secW 1 (chartD (MvPolynomial.X 1))) ((chartW 1 j).base P) =
        W_sch.ord (secW 1 (chartD (MvPolynomial.X 0))) ((chartW 1 j).base P) := by
      rw [← Scheme.ord_mul rW_ne_zero hne1, chartD_X0, chartD_X1, rW_mul_vd]
    rw [secW_chart_ord 1 j chartD rfl 0 P, secW_chart_ord 1 j chartD rfl 1 P,
      ite_int_congr (show (P.asIdeal = Ideal.span {MvPolynomial.X (Fin.castAdd 1 0)}) ↔
        (P.asIdeal = Ideal.span {MvPolynomial.X 0}) from Iff.rfl) 1 0,
      ite_int_congr (show (P.asIdeal = Ideal.span {MvPolynomial.X (Fin.castAdd 1 1)}) ↔
        (P.asIdeal = Ideal.span {MvPolynomial.X 1}) from Iff.rfl) 1 0] at hmul
    rw [if_neg hEP,
      ite_int_congr (show (chartW 1 j).base P = η_LP ↔ _ from hLP) 1 0,
      ite_int_congr (show (chartW 1 j).base P = η_HP ↔ _ from hHP) 1 0]
    split_ifs at hmul ⊢ <;> omega
  · -- `i = 2` (`D_+(c)`): `rW = a/c`, only `E×P1` meets (`X 0 = 0`).
    have hLP : (chartW 2 j).base P ≠ η_LP := chartW_ne_eta_of_disj (hC :=
      ιL_comp_sS) ιL_preimage_2 P
    have hHP : (chartW 2 j).base P ≠ η_HP := chartW_ne_eta_of_disj (hC :=
      ιH_comp_sS) ιH_preimage_2 P
    have hEP := chartW_eq_eta_of_0_X (hC := ιE_comp_sS) (j := j) chartPoly_ιE_0 P
    have hreq : rW = secW 2 (chartC (MvPolynomial.X 0)) := by rw [chartC_X0]; rfl
    rw [hreq, secW_chart_ord 2 j chartC rfl 0 P,
      if_neg hLP, if_neg hHP,
      ite_int_congr (show (chartW 2 j).base P = η_EP ↔ _ from hEP) 1 0,
      ite_int_congr (show (P.asIdeal = Ideal.span {MvPolynomial.X (Fin.castAdd 1 0)}) ↔
        (P.asIdeal = Ideal.span {MvPolynomial.X 0}) from Iff.rfl) 1 0]
    split_ifs <;> omega
  · -- `i = 3` (`D_+(e)`): `rW = (c/e) * (d/e)`, `L×P1` is `X 0 = 0`, `E×P1` is `X 1 = 0`.
    have hHP : (chartW 3 j).base P ≠ η_HP := chartW_ne_eta_of_disj (hC :=
      ιH_comp_sS) ιH_preimage_3 P
    have hLP := chartW_eq_eta_of_0_X (hC := ιL_comp_sS) (j := j) chartPoly_ιL_1 P
    have hEP := chartW_eq_eta_of_X_0 (hC := ιE_comp_sS) (j := j) chartPoly_ιE_1 P
    have hne0 : secW 3 (chartE (MvPolynomial.X 0)) ≠ 0 := secW_ne_zero_of_X 3 chartE rfl 0
    have hne1 : secW 3 (chartE (MvPolynomial.X 1)) ≠ 0 := secW_ne_zero_of_X 3 chartE rfl 1
    have hreq : rW = secW 3 (chartE (MvPolynomial.X 0)) * secW 3 (chartE (MvPolynomial.X 1)) := by
      rw [chartE_X0, chartE_X1]; exact rW_eq_ue_ve
    rw [hreq, Scheme.ord_mul hne0 hne1, secW_chart_ord 3 j chartE rfl 0 P,
      secW_chart_ord 3 j chartE rfl 1 P, if_neg hHP,
      ite_int_congr (show (chartW 3 j).base P = η_EP ↔ _ from hEP) 1 0,
      ite_int_congr (show (chartW 3 j).base P = η_LP ↔ _ from hLP) 1 0,
      ite_int_congr (show (P.asIdeal = Ideal.span {MvPolynomial.X (Fin.castAdd 1 0)}) ↔
        (P.asIdeal = Ideal.span {MvPolynomial.X 0}) from Iff.rfl) 1 0,
      ite_int_congr (show (P.asIdeal = Ideal.span {MvPolynomial.X (Fin.castAdd 1 1)}) ↔
        (P.asIdeal = Ideal.span {MvPolynomial.X 1}) from Iff.rfl) 1 0]
    split_ifs <;> omega

/-- The three closed embeddings `W_sch ⟶ X_sch`: `S×E`, `H×S`, `L×S`. -/
private def j1W : W_sch ⟶ X_sch := prodMapC (𝟙 S) ιE (Category.id_comp sS) ιE_comp_sS
private def j2W : W_sch ⟶ X_sch :=
  (pullbackSymmetry sS sP1).hom ≫ prodMapC ιH (𝟙 S) ιH_comp_sS (Category.id_comp sS)
private def j3W : W_sch ⟶ X_sch :=
  (pullbackSymmetry sS sP1).hom ≫ prodMapC ιL (𝟙 S) ιL_comp_sS (Category.id_comp sS)

private instance : IsClosedImmersion j1W :=
    isClosedImmersion_prodMapC (𝟙 S) ιE (Category.id_comp sS) ιE_comp_sS
private instance : IsClosedImmersion j2W := by
  have _ : IsClosedImmersion (prodMapC ιH (𝟙 S) ιH_comp_sS (Category.id_comp sS)) :=
    isClosedImmersion_prodMapC ιH (𝟙 S) ιH_comp_sS (Category.id_comp sS)
  dsimp [j2W]; infer_instance
private instance : IsClosedImmersion j3W := by
  have _ : IsClosedImmersion (prodMapC ιL (𝟙 S) ιL_comp_sS (Category.id_comp sS)) :=
    isClosedImmersion_prodMapC ιL (𝟙 S) ιL_comp_sS (Category.id_comp sS)
  dsimp [j3W]; infer_instance

private def schemeHomeo {A B : Scheme.{0}} (e : A ≅ B) : A ≃ₜ B :=
  TopCat.homeoOfIso (Scheme.forgetToTop.mapIso e)

private lemma iso_preserves_genericPoint {A B : Scheme.{0}} [IsIntegral A] [IsIntegral B]
    (e : A ≅ B) :
    e.hom.base (genericPoint A) = genericPoint B := by
  have hcl : closure {e.hom.base (genericPoint A)} = Set.univ := by
    have h0 : closure ({genericPoint A} : Set A) = Set.univ := genericPoint_spec A
    have he := (schemeHomeo e).image_closure ({genericPoint A} : Set A)
    rw [Set.image_singleton] at he
    change closure {schemeHomeo e (genericPoint A)} = Set.univ
    rw [← he, h0, Set.image_univ, (schemeHomeo e).surjective.range_eq]
  exact IsGenericPoint.eq hcl (genericPoint_spec B)

private lemma push_eta_left (f g : P1 ⟶ S) (hf : f ≫ sS = sP1) (hg : g ≫ sS = sP1) :
    (prodMapC (𝟙 S) g (Category.id_comp sS) hg).base
        ((prodMapC f (𝟙 P1) hf (Category.id_comp sP1)).base (genericPoint Q_sch)) =
      (prodMapC f g hf hg).base (genericPoint Q_sch) := by
  change (prodMapC f (𝟙 P1) hf (Category.id_comp sP1) ≫
    prodMapC (𝟙 S) g (Category.id_comp sS) hg).base (genericPoint Q_sch) = _
  refine congrArg (fun m : Q_sch ⟶ X_sch => m.base (genericPoint Q_sch)) ?_
  apply pullback.hom_ext
  · rw [Category.assoc, prodMapC_fst, Category.comp_id, prodMapC_fst, prodMapC_fst]
  · rw [Category.assoc, prodMapC_snd, ← Category.assoc, prodMapC_snd, Category.comp_id,
    prodMapC_snd]

private lemma push_eta_swap (f g : P1 ⟶ S) (hf : f ≫ sS = sP1) (hg : g ≫ sS = sP1) :
    ((pullbackSymmetry sS sP1).hom ≫ prodMapC f (𝟙 S) hf (Category.id_comp sS)).base
        ((prodMapC g (𝟙 P1) hg (Category.id_comp sP1)).base (genericPoint Q_sch)) =
      (prodMapC f g hf hg).base (genericPoint Q_sch) := by
  have hcomp : prodMapC g (𝟙 P1) hg (Category.id_comp sP1) ≫
      (pullbackSymmetry sS sP1).hom ≫ prodMapC f (𝟙 S) hf (Category.id_comp sS) =
      (pullbackSymmetry sP1 sP1).hom ≫ prodMapC f g hf hg := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, prodMapC_fst,
        pullbackSymmetry_hom_comp_fst_assoc, ← Category.assoc, prodMapC_snd, Category.comp_id,
        Category.assoc, prodMapC_fst, pullbackSymmetry_hom_comp_fst_assoc]
    · rw [Category.assoc, Category.assoc, prodMapC_snd, Category.comp_id,
        pullbackSymmetry_hom_comp_snd, prodMapC_fst,
        Category.assoc, prodMapC_snd, pullbackSymmetry_hom_comp_snd_assoc]
  have hpt := congrArg (fun m : Q_sch ⟶ X_sch => m.base (genericPoint Q_sch)) hcomp
  change ((pullbackSymmetry sS sP1).hom ≫ prodMapC f (𝟙 S) hf (Category.id_comp sS)).base
      ((prodMapC g (𝟙 P1) hg (Category.id_comp sP1)).base (genericPoint Q_sch)) =
    (prodMapC f g hf hg).base ((pullbackSymmetry sP1 sP1).hom.base (genericPoint Q_sch)) at hpt
  rw [iso_preserves_genericPoint (pullbackSymmetry sP1 sP1)] at hpt
  exact hpt

/-- Pushforward `pushOrd` formula for an injective morphism `j : W_sch ⟶ X_sch`. -/
private lemma pushOrd_rW_eq (j : W_sch ⟶ X_sch) (hinj : Function.Injective j.base) (x : X_sch) :
    open Classical in
    (if h : ∃ z : W_sch, j.base z = x then W_sch.ord rW (Classical.choose h) else 0) =
      (if x = j.base η_EP then (1 : ℤ) else 0) +
      (if x = j.base η_LP then 1 else 0) -
      (if x = j.base η_HP then 1 else 0) := by
  classical
  by_cases h : ∃ z : W_sch, j.base z = x
  · rw [dif_pos h, ord_rW_eq]
    have hz : j.base (Classical.choose h) = x := Classical.choose_spec h
    have hiff : ∀ η : W_sch, (Classical.choose h = η) ↔ (x = j.base η) := fun η =>
      ⟨fun he => hz.symm.trans (congrArg j.base he), fun he => hinj (hz.trans he)⟩
    rw [ite_int_congr (hiff η_EP) 1 0, ite_int_congr (hiff η_LP) 1 0,
        ite_int_congr (hiff η_HP) 1 0]
  · rw [dif_neg h]
    have hne : ∀ η : W_sch, x ≠ j.base η := fun η he => h ⟨η, he.symm⟩
    rw [if_neg (hne η_EP), if_neg (hne η_LP), if_neg (hne η_HP)]
    ring

private lemma pushOrd_rW_inv_eq (j : W_sch ⟶ X_sch) (hinj : Function.Injective j.base) (x : X_sch) :
    open Classical in
    (if h : ∃ z : W_sch, j.base z = x then W_sch.ord rW⁻¹ (Classical.choose h) else 0) =
      -((if x = j.base η_EP then (1 : ℤ) else 0) +
        (if x = j.base η_LP then 1 else 0) -
        (if x = j.base η_HP then 1 else 0)) := by
  have hbase := pushOrd_rW_eq j hinj x
  rw [← hbase]
  classical
  by_cases h : ∃ z : W_sch, j.base z = x
  · rw [dif_pos h, dif_pos h, scheme_ord_inv rW_ne_zero]
  · rw [dif_neg h, dif_neg h, neg_zero]

/-- Indicator of generic point image along any morphism from an integral scheme. -/
private lemma gen_indicator_eq {Z : Scheme.{0}} [IsIntegral Z] (ι : Z ⟶ X_sch) (x : X_sch) :
    (∃ z : Z, ι.base z = x ∧ IsGenericPoint z Set.univ) ↔ x = ι.base (genericPoint Z) :=
  ⟨fun ⟨_, hzx, hzg⟩ => hzx.symm.trans (congrArg ι.base (hzg.eq (genericPoint_spec Z))),
   fun h => ⟨genericPoint Z, h.symm, genericPoint_spec Z⟩⟩

private def PolyCover.mapIso {Z Z' : Scheme.{0}} {sZ : Z ⟶ specC} {k : ℕ}
    (C : PolyCover Z sZ k) (e : Z ≅ Z') : PolyCover Z' (e.inv ≫ sZ) k where
  ι := C.ι
  nonempty := C.nonempty
  chart i := C.chart i ≫ e.hom
  openImm i := by have _ := C.openImm i; infer_instance
  hcov x := by
    obtain ⟨i, y, hy⟩ := C.hcov (e.inv.base x)
    refine ⟨i, y, ?_⟩
    change e.hom.base ((C.chart i).base y) = x
    rw [hy]
    exact (schemeHomeo e).apply_symm_apply x
  hcomp i := by rw [Category.assoc, Iso.hom_inv_id_assoc, C.hcomp i]
  pt := C.pt ≫ e.hom
  hpt_s := by rw [Category.assoc, Iso.hom_inv_id_assoc, C.hpt_s]
  hpt_in i := by
    obtain ⟨y, hy⟩ := C.hpt_in i
    exact ⟨y, congrArg e.hom.base hy⟩

/-- Complete end-to-end algebraic cancellation + intersection evaluation proving `¬ main`. -/
private lemma ratEquiv_algebraic_sum (eF : Q_sch ≅ π_sch.fiber p_pt)
    (heF : eF.hom ≫ π_sch.fiberι p_pt = ιEE) (x : X_sch) :
    (open Classical in
      (if ∃ z : π_sch.fiber p_pt, (π_sch.fiberι p_pt).base z = x ∧ IsGenericPoint z Set.univ
        then (1 : ℤ) else 0) -
      ((if ∃ z : Q_sch, ιHH.base z = x ∧ IsGenericPoint z Set.univ then (1 : ℤ) else 0) +
       (if ∃ z : Q_sch, ιHL.base z = x ∧ IsGenericPoint z Set.univ then (-1 : ℤ) else 0) +
       (if ∃ z : Q_sch, ιLH.base z = x ∧ IsGenericPoint z Set.univ then (-1 : ℤ) else 0) +
       (if ∃ z : Q_sch, ιLL.base z = x ∧ IsGenericPoint z Set.univ then (1 : ℤ) else 0))) =
    (open Classical in
      (if h : ∃ z : W_sch, j1W.base z = x then W_sch.ord rW (Classical.choose h) else 0) +
      (if h : ∃ z : W_sch, j2W.base z = x then W_sch.ord rW (Classical.choose h) else 0) +
      (if h : ∃ z : W_sch, j3W.base z = x then W_sch.ord rW⁻¹ (Classical.choose h) else 0)) := by
  have _ : IsIntegral (π_sch.fiber p_pt) := (polyCoverQ.mapIso eF).isIntegral
  have hF_gen : (π_sch.fiberι p_pt).base (genericPoint (π_sch.fiber p_pt)) =
      ιEE.base (genericPoint Q_sch) := by
    rw [← iso_preserves_genericPoint eF]
    exact congrArg (fun m => m.base (genericPoint Q_sch)) heF
  classical
  rw [pushOrd_rW_eq j1W j1W.isClosedEmbedding.injective x,
      pushOrd_rW_eq j2W j2W.isClosedEmbedding.injective x,
      pushOrd_rW_inv_eq j3W j3W.isClosedEmbedding.injective x]
  rw [ite_int_congr (gen_indicator_eq (π_sch.fiberι p_pt) x) 1 0, hF_gen,
      ite_int_congr (gen_indicator_eq ιHH x) 1 0,
      ite_int_congr (gen_indicator_eq ιHL x) (-1) 0,
      ite_int_congr (gen_indicator_eq ιLH x) (-1) 0,
      ite_int_congr (gen_indicator_eq ιLL x) 1 0]
  have h1E : j1W.base η_EP = ιEE.base (genericPoint Q_sch) :=
    push_eta_left ιE ιE ιE_comp_sS ιE_comp_sS
  have h1L : j1W.base η_LP = (prodMapC ιL ιE ιL_comp_sS ιE_comp_sS).base (genericPoint Q_sch) :=
    push_eta_left ιL ιE ιL_comp_sS ιE_comp_sS
  have h1H : j1W.base η_HP = (prodMapC ιH ιE ιH_comp_sS ιE_comp_sS).base (genericPoint Q_sch) :=
    push_eta_left ιH ιE ιH_comp_sS ιE_comp_sS
  have h2E : j2W.base η_EP = (prodMapC ιH ιE ιH_comp_sS ιE_comp_sS).base (genericPoint Q_sch) :=
    push_eta_swap ιH ιE ιH_comp_sS ιE_comp_sS
  have h2L : j2W.base η_LP = ιHL.base (genericPoint Q_sch) :=
    push_eta_swap ιH ιL ιH_comp_sS ιL_comp_sS
  have h2H : j2W.base η_HP = ιHH.base (genericPoint Q_sch) :=
    push_eta_swap ιH ιH ιH_comp_sS ιH_comp_sS
  have h3E : j3W.base η_EP = (prodMapC ιL ιE ιL_comp_sS ιE_comp_sS).base (genericPoint Q_sch) :=
    push_eta_swap ιL ιE ιL_comp_sS ιE_comp_sS
  have h3L : j3W.base η_LP = ιLL.base (genericPoint Q_sch) :=
    push_eta_swap ιL ιL ιL_comp_sS ιL_comp_sS
  have h3H : j3W.base η_HP = ιLH.base (genericPoint Q_sch) :=
    push_eta_swap ιL ιH ιL_comp_sS ιH_comp_sS
  rw [h1E, h1L, h1H, h2E, h2L, h2H, h3E, h3L, h3H]
  have hnegHL : (if x = ιHL.base (genericPoint Q_sch) then (-1 : ℤ) else 0) =
      -(if x = ιHL.base (genericPoint Q_sch) then (1 : ℤ) else 0) := by
    split_ifs <;> ring
  have hnegLH : (if x = ιLH.base (genericPoint Q_sch) then (-1 : ℤ) else 0) =
      -(if x = ιLH.base (genericPoint Q_sch) then (1 : ℤ) else 0) := by
    split_ifs <;> ring
  rw [hnegHL, hnegLH]
  ring

/-- Transverse intersection summary for `ιLL` against `π_sch.fiberι p_pt`. -/
private lemma transverse_LL (eF : Q_sch ≅ π_sch.fiber p_pt)
    (heF : eF.hom ≫ π_sch.fiberι p_pt = ιEE) :
    (SmoothOfRelativeDimension 0
        (pullback.fst (π_sch.fiberι p_pt) ιLL ≫ π_sch.fiberι p_pt ≫ sX_sch) ∧
      Finite (pullback (π_sch.fiberι p_pt) ιLL : Scheme.{0})) ∧
    Nat.card (pullback (π_sch.fiberι p_pt) ιLL : Scheme.{0}).carrier = 1 := by
  let eLeft : pullback ιEE ιLL ≅ pullback (π_sch.fiberι p_pt) ιLL :=
    pullbackSymmetry _ _ ≪≫
      pullbackRightIso ιLL ιEE (π_sch.fiberι p_pt) eF heF ≪≫
      pullbackSymmetry _ _
  let eAll : specC ≅ pullback (π_sch.fiberι p_pt) ιLL := eEE_LL ≪≫ eLeft
  have hcomp_id : eAll.hom ≫ pullback.fst (π_sch.fiberι p_pt) ιLL ≫ π_sch.fiberι p_pt ≫ sX_sch =
      𝟙 specC := by
    have hf : eLeft.hom ≫ pullback.fst (π_sch.fiberι p_pt) ιLL =
        pullback.fst ιEE ιLL ≫ eF.hom := by
      dsimp [eLeft, pullbackRightIso]
      rw [Category.assoc, Category.assoc, pullbackSymmetry_hom_comp_fst,
        pullback.lift_snd, pullbackSymmetry_hom_comp_snd_assoc]
    have hs : ιEE ≫ sX_sch = sQ_sch := by
      dsimp [ιEE, sX_sch, sQ_sch]; rw [← Category.assoc, prodMapC_fst, Category.assoc, ιE_comp_sS]
    dsimp [eAll]; rw [Category.assoc]
    change eEE_LL.hom ≫ eLeft.hom ≫ pullback.fst _ _ ≫ π_sch.fiberι p_pt ≫ sX_sch = 𝟙 specC
    rw [← Category.assoc (eLeft.hom), hf, Category.assoc, ← Category.assoc eF.hom, heF, hs]
    exact eEE_LL.hom_inv_id
  have hmap_eq : pullback.fst (π_sch.fiberι p_pt) ιLL ≫ π_sch.fiberι p_pt ≫ sX_sch = eAll.inv := by
    rw [← cancel_epi eAll.hom, hcomp_id, eAll.hom_inv_id]
  have _ : IsIso (pullback.fst (π_sch.fiberι p_pt) ιLL ≫ π_sch.fiberι p_pt ≫ sX_sch) := by
    rw [hmap_eq]; infer_instance
  refine ⟨⟨inferInstance, Finite.of_equiv specC.carrier (schemeHomeo eAll).toEquiv⟩, ?_⟩
  rw [Nat.card_congr (schemeHomeo eAll).symm.toEquiv]
  exact Nat.card_unique

private lemma isEmpty_pullback_fiber (eF : Q_sch ≅ π_sch.fiber p_pt)
    (heF : eF.hom ≫ π_sch.fiberι p_pt = ιEE) {ιV : Q_sch ⟶ X_sch}
    [IsEmpty (pullback ιEE ιV : Scheme.{0})] :
    IsEmpty (pullback (π_sch.fiberι p_pt) ιV : Scheme.{0}) := by
  let eLeft : pullback ιEE ιV ≅ pullback (π_sch.fiberι p_pt) ιV :=
    pullbackSymmetry _ _ ≪≫
      pullbackRightIso ιV ιEE (π_sch.fiberι p_pt) eF heF ≪≫
      pullbackSymmetry _ _
  exact (schemeHomeo eLeft).symm.isEmpty

private lemma π_sch_comp_sY : π_sch ≫ sY_sch = sX_sch := by
  dsimp [sY_sch, sX_sch]
  rw [← Category.assoc, π_sch_fst, Category.assoc, bl_comp_sP2]

end

end Mo344026Proof

section
open AlgebraicGeometry CategoryTheory

/-- Disproof of MO 344026 via `π = bl × bl : S ×_ℂ S ⟶ ℙ²_ℂ ×_ℂ ℙ²_ℂ` (`n = 2`, `F = E ×_ℂ E`,
`F² = (-1)² = +1 > 0`). -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_344026.main) := by
  intro hmain
  obtain ⟨eF, heF⟩ := Mo344026Proof.exists_fiber_iso_Q
  let covF := Mo344026Proof.polyCoverQ.mapIso eF
  let iInt : AlgebraicGeometry.IsIntegral (Mo344026Proof.π_sch.fiber Mo344026Proof.p_pt) :=
    covF.isIntegral
  let iNoe :
      AlgebraicGeometry.IsLocallyNoetherian (Mo344026Proof.π_sch.fiber Mo344026Proof.p_pt) :=
    covF.locallyNoetherian
  have hdimF :
      topologicalKrullDim (Mo344026Proof.π_sch.fiber Mo344026Proof.p_pt) = (2 : WithBot ℕ∞) :=
    covF.dim
  let tHH : OMA.S_mo_344026.CycleTerm Mo344026Proof.X_sch 2 :=
    ⟨1, Mo344026Proof.Q_sch, Mo344026Proof.ιHH, Mo344026Proof.dim_Q_sch⟩
  let tHL : OMA.S_mo_344026.CycleTerm Mo344026Proof.X_sch 2 :=
    ⟨-1, Mo344026Proof.Q_sch, Mo344026Proof.ιHL, Mo344026Proof.dim_Q_sch⟩
  let tLH : OMA.S_mo_344026.CycleTerm Mo344026Proof.X_sch 2 :=
    ⟨-1, Mo344026Proof.Q_sch, Mo344026Proof.ιLH, Mo344026Proof.dim_Q_sch⟩
  let tLL : OMA.S_mo_344026.CycleTerm Mo344026Proof.X_sch 2 :=
    ⟨1, Mo344026Proof.Q_sch, Mo344026Proof.ιLL, Mo344026Proof.dim_Q_sch⟩
  let terms : List (OMA.S_mo_344026.CycleTerm Mo344026Proof.X_sch 2) := [tHH, tHL, tLH, tLL]
  have hrat : OMA.S_mo_344026.RatEquivToFiber Mo344026Proof.X_sch 2
      (Mo344026Proof.π_sch.fiber Mo344026Proof.p_pt)
      (Mo344026Proof.π_sch.fiberι Mo344026Proof.p_pt) terms := by
    refine ⟨[
      ⟨Mo344026Proof.W_sch, Mo344026Proof.j1W, Mo344026Proof.dim_W_sch,
        Mo344026Proof.rW, Mo344026Proof.rW_ne_zero⟩,
      ⟨Mo344026Proof.W_sch, Mo344026Proof.j2W, Mo344026Proof.dim_W_sch,
        Mo344026Proof.rW, Mo344026Proof.rW_ne_zero⟩,
      ⟨Mo344026Proof.W_sch, Mo344026Proof.j3W, Mo344026Proof.dim_W_sch,
        Mo344026Proof.rW⁻¹, inv_ne_zero Mo344026Proof.rW_ne_zero⟩], fun x => ?_⟩
    have hsum := Mo344026Proof.ratEquiv_algebraic_sum eF heF x
    simp only [terms, tHH, tHL, tLH, tLL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, ← add_assoc, OMA.S_mo_344026.termCycle, OMA.S_mo_344026.pushOrd]
    exact hsum
  have _ : IsEmpty (Limits.pullback Mo344026Proof.ιE Mo344026Proof.ιH : Scheme.{0}) :=
    Mo344026Proof.isEmpty_pullback_ιE_ιH
  have _ : IsEmpty (Limits.pullback Mo344026Proof.ιEE Mo344026Proof.ιHH : Scheme.{0}) :=
    Mo344026Proof.isEmpty_pullback_left Mo344026Proof.ιE_comp_sS Mo344026Proof.ιE_comp_sS
      Mo344026Proof.ιH_comp_sS Mo344026Proof.ιH_comp_sS
  have _ : IsEmpty (Limits.pullback Mo344026Proof.ιEE Mo344026Proof.ιHL : Scheme.{0}) :=
    Mo344026Proof.isEmpty_pullback_left Mo344026Proof.ιE_comp_sS Mo344026Proof.ιE_comp_sS
      Mo344026Proof.ιH_comp_sS Mo344026Proof.ιL_comp_sS
  have _ : IsEmpty (Limits.pullback Mo344026Proof.ιEE Mo344026Proof.ιLH : Scheme.{0}) :=
    Mo344026Proof.isEmpty_pullback_right Mo344026Proof.ιE_comp_sS Mo344026Proof.ιE_comp_sS
      Mo344026Proof.ιL_comp_sS Mo344026Proof.ιH_comp_sS
  have _ : IsEmpty
      (Limits.pullback (Mo344026Proof.π_sch.fiberι Mo344026Proof.p_pt) Mo344026Proof.ιHH :
        Scheme.{0}) :=
    Mo344026Proof.isEmpty_pullback_fiber eF heF
  have _ : IsEmpty
      (Limits.pullback (Mo344026Proof.π_sch.fiberι Mo344026Proof.p_pt) Mo344026Proof.ιHL :
        Scheme.{0}) :=
    Mo344026Proof.isEmpty_pullback_fiber eF heF
  have _ : IsEmpty
      (Limits.pullback (Mo344026Proof.π_sch.fiberι Mo344026Proof.p_pt) Mo344026Proof.ιLH :
        Scheme.{0}) :=
    Mo344026Proof.isEmpty_pullback_fiber eF heF
  have hHH := Mo344026Proof.transverse_of_isEmpty
    (Mo344026Proof.π_sch.fiberι Mo344026Proof.p_pt) Mo344026Proof.ιHH
  have hHL := Mo344026Proof.transverse_of_isEmpty
    (Mo344026Proof.π_sch.fiberι Mo344026Proof.p_pt) Mo344026Proof.ιHL
  have hLH := Mo344026Proof.transverse_of_isEmpty
    (Mo344026Proof.π_sch.fiberι Mo344026Proof.p_pt) Mo344026Proof.ιLH
  have hLL := Mo344026Proof.transverse_LL eF heF
  have htrans : ∀ t ∈ terms,
      SmoothOfRelativeDimension 0
        (Limits.pullback.fst (Mo344026Proof.π_sch.fiberι Mo344026Proof.p_pt) t.ι ≫
          Mo344026Proof.π_sch.fiberι Mo344026Proof.p_pt ≫ Mo344026Proof.sX_sch) ∧
      Finite
        (Limits.pullback (Mo344026Proof.π_sch.fiberι Mo344026Proof.p_pt) t.ι : Scheme.{0}) := by
    intro t ht
    simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact hHH.1
    · exact hHL.1
    · exact hLH.1
    · exact hLL.1
  have iSm : SmoothOfRelativeDimension (2 * 2) Mo344026Proof.sX_sch :=
    inferInstanceAs (SmoothOfRelativeDimension 4 Mo344026Proof.sX_sch)
  have hlt := @hmain 2 (by omega) Mo344026Proof.X_sch Mo344026Proof.Y_sch _ _ _ _
    Mo344026Proof.sX_sch Mo344026Proof.sY_sch _ iSm _ _ Mo344026Proof.π_sch _
    Mo344026Proof.π_sch_comp_sY Mo344026Proof.dim_X_sch
    Mo344026Proof.exists_dense_open_small_fibers Mo344026Proof.p_pt Mo344026Proof.isClosed_p_pt
    iInt iNoe hdimF terms hrat htrans
  simp only [terms, tHH, tHL, tLH, tLL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, hHH.2, hHL.2, hLH.2, hLL.2] at hlt
  omega

end
