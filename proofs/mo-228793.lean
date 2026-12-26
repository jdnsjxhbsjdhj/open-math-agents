import OMAStatements.S_mo_228793
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

universe u

namespace Mo228793

open AlgebraicGeometry CategoryTheory Opposite MvPolynomial OMA.S_mo_228793

/-! ### Section 1: Graded quotient `R[x₀, x₁, x₂, x₃] ⧸ (F)` and its `Proj` -/

private noncomputable abbrev P4 (R : Type u) [CommRing R] := MvPolynomial (Fin 4) R
private noncomputable abbrev P3 (R : Type u) [CommRing R] := MvPolynomial (Fin 3) R
private noncomputable abbrev Q4 {R : Type u} [CommRing R] (F : P4 R) :=
  P4 R ⧸ Ideal.span ({F} : Set (P4 R))

private noncomputable def quotSub {R : Type u} [CommRing R] (F : P4 R) (n : ℕ) :
    Submodule R (Q4 F) :=
  (polyGrading R n).map (Ideal.Quotient.mkₐ R (Ideal.span ({F} : Set (P4 R)))).toLinearMap

private lemma weight_one_eq_degree {σ : Type*} (s : σ →₀ ℕ) :
    Finsupp.weight 1 s = s.degree := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one]; rfl

private lemma hcomp_self {σ R : Type*} [CommSemiring R] {m : ℕ}
    {p : MvPolynomial σ R} (hp : p.IsHomogeneous m) :
    homogeneousComponent m p = p := by
  ext s; rw [coeff_homogeneousComponent]
  split_ifs with h
  · rfl
  · symm; by_contra hne
    exact h ((weight_one_eq_degree s).symm.trans (hp hne))

private lemma hcomp_of_ne {σ R : Type*} [CommSemiring R] {m n : ℕ}
    {p : MvPolynomial σ R} (hp : p.IsHomogeneous m) (hmn : m ≠ n) :
    homogeneousComponent n p = 0 := by
  ext s; rw [coeff_homogeneousComponent, coeff_zero]
  split_ifs with h
  · by_contra hne
    exact hmn (((weight_one_eq_degree s).symm.trans (hp hne)).symm.trans h)
  · rfl

private lemma hcomp_of_gt {σ R : Type*} [CommSemiring R] {n : ℕ}
    (p : MvPolynomial σ R) (hn : p.totalDegree < n) :
    homogeneousComponent n p = 0 := by
  ext s; rw [coeff_homogeneousComponent, coeff_zero]
  split_ifs with h
  · by_contra hne
    have hle : s.degree ≤ p.totalDegree := Finset.le_sup (mem_support_iff.mpr hne)
    omega
  · rfl

private lemma span_mem_homogeneous {R : Type u} [CommRing R] {d : ℕ} {F : P4 R}
    (hF : F.IsHomogeneous d) {p : P4 R} (hp : p ∈ Ideal.span ({F} : Set (P4 R))) (n : ℕ) :
    homogeneousComponent n p ∈ Ideal.span ({F} : Set (P4 R)) := by
  rw [Ideal.mem_span_singleton] at hp ⊢
  rcases hp with ⟨q, rfl⟩
  have hq : F * q = ∑ m ∈ Finset.range (q.totalDegree + 1), F * homogeneousComponent m q := by
    rw [← Finset.mul_sum, sum_homogeneousComponent]
  rw [hq, map_sum]
  by_cases hnd : d ≤ n
  · refine ⟨homogeneousComponent (n - d) q, ?_⟩
    by_cases hlt : n - d < q.totalDegree + 1
    · rw [Finset.sum_eq_single (n - d)]
      · have hm : (F * homogeneousComponent (n - d) q).IsHomogeneous n := by
          simpa [show d + (n - d) = n by omega] using
            hF.mul (homogeneousComponent_isHomogeneous (n - d) q)
        exact hcomp_self hm
      · intro m _ hm
        exact hcomp_of_ne (hF.mul (homogeneousComponent_isHomogeneous m q)) (by omega)
      · intro h; exact (h (Finset.mem_range.mpr hlt)).elim
    · rw [hcomp_of_gt q (by omega), mul_zero]
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [Finset.mem_range] at hm
      exact hcomp_of_ne (hF.mul (homogeneousComponent_isHomogeneous m q)) (by omega)
  · refine ⟨0, ?_⟩
    rw [mul_zero]
    refine Finset.sum_eq_zero fun m _ =>
      hcomp_of_ne (hF.mul (homogeneousComponent_isHomogeneous m q)) (by omega)

private noncomputable def decompAux {R : Type u} [CommRing R] (F : P4 R) (p : P4 R) :
    DirectSum ℕ (fun n => quotSub F n) :=
  ∑ n ∈ Finset.range (p.totalDegree + 1),
    DirectSum.of (fun m => quotSub F m) n
      ⟨Ideal.Quotient.mk _ (homogeneousComponent n p),
        ⟨homogeneousComponent n p, homogeneousComponent_isHomogeneous n p, rfl⟩⟩

private lemma decompAux_range {R : Type u} [CommRing R] (F : P4 R) (p : P4 R) {N : ℕ}
    (hN : p.totalDegree < N) :
    decompAux F p = ∑ n ∈ Finset.range N,
      DirectSum.of (fun m => quotSub F m) n
        ⟨Ideal.Quotient.mk _ (homogeneousComponent n p),
          ⟨homogeneousComponent n p, homogeneousComponent_isHomogeneous n p, rfl⟩⟩ := by
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun n _ hn => ?_
  rw [Finset.mem_range] at hn
  have h0 : (⟨Ideal.Quotient.mk (Ideal.span {F}) (homogeneousComponent n p),
      ⟨homogeneousComponent n p, homogeneousComponent_isHomogeneous n p, rfl⟩⟩ :
      quotSub F n) = 0 := by
    apply Subtype.ext
    change Ideal.Quotient.mk _ (homogeneousComponent n p) = 0
    rw [hcomp_of_gt p (by omega), map_zero]
  rw [h0, map_zero]

private lemma decompAux_eq {R : Type u} [CommRing R] {d : ℕ} {F : P4 R}
    (hF : F.IsHomogeneous d) {a b : P4 R}
    (hab : Ideal.Quotient.mk (Ideal.span ({F} : Set (P4 R))) a = Ideal.Quotient.mk _ b) :
    decompAux F a = decompAux F b := by
  let N := max a.totalDegree b.totalDegree + 1
  rw [decompAux_range F a (N := N) (by omega), decompAux_range F b (N := N) (by omega)]
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1; apply Subtype.ext
  change Ideal.Quotient.mk _ (homogeneousComponent n a) =
    Ideal.Quotient.mk _ (homogeneousComponent n b)
  rw [Ideal.Quotient.eq, ← map_sub]
  exact span_mem_homogeneous hF (Ideal.Quotient.eq.mp hab) n

private lemma decompAux_add {R : Type u} [CommRing R] (F : P4 R) (a b : P4 R) :
    decompAux F (a + b) = decompAux F a + decompAux F b := by
  let N := max (a + b).totalDegree (max a.totalDegree b.totalDegree) + 1
  rw [decompAux_range F (a + b) (N := N) (by omega),
    decompAux_range F a (N := N) (by omega),
    decompAux_range F b (N := N) (by omega), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← map_add]; congr 1; apply Subtype.ext
  change Ideal.Quotient.mk _ (homogeneousComponent n (a + b)) =
    Ideal.Quotient.mk _ (homogeneousComponent n a) + Ideal.Quotient.mk _ (homogeneousComponent n b)
  rw [map_add, map_add]

private noncomputable abbrev quotDecomp {R : Type u} [CommRing R] {d : ℕ} {F : P4 R}
    (hF : F.IsHomogeneous d) : DirectSum.Decomposition (quotSub F) where
  decompose' := Quotient.lift (decompAux F) fun _ _ h => decompAux_eq hF (Quotient.sound h)
  left_inv x := by
    refine Quotient.inductionOn x fun p => ?_
    change DirectSum.coeAddMonoidHom (quotSub F) (decompAux F p) = Ideal.Quotient.mk _ p
    rw [decompAux, map_sum]
    simp only [DirectSum.coeAddMonoidHom_of]
    rw [← map_sum, sum_homogeneousComponent]
  right_inv y := by
    refine DirectSum.induction_on y ?_ ?_ ?_
    · change decompAux F 0 = 0
      rw [decompAux]
      refine Finset.sum_eq_zero fun n _ => ?_
      have h0 : (⟨Ideal.Quotient.mk (Ideal.span {F}) (homogeneousComponent n (0 : P4 R)),
          ⟨homogeneousComponent n 0, homogeneousComponent_isHomogeneous n 0, rfl⟩⟩ :
          quotSub F n) = 0 := by
        apply Subtype.ext
        change Ideal.Quotient.mk _ (homogeneousComponent n (0 : P4 R)) = 0
        rw [map_zero, map_zero]
      rw [h0, map_zero]
    · rintro n ⟨_, p, hp, rfl⟩
      rw [DirectSum.coeAddMonoidHom_of]
      change decompAux F p = _
      rw [decompAux_range F p (N := max p.totalDegree n + 1) (by omega),
        Finset.sum_eq_single n]
      · congr 1; apply Subtype.ext
        change Ideal.Quotient.mk _ (homogeneousComponent n p) = Ideal.Quotient.mk _ p
        rw [hcomp_self hp]
      · intro m _ hm
        have h0 : (⟨Ideal.Quotient.mk (Ideal.span {F}) (homogeneousComponent m p),
            ⟨homogeneousComponent m p, homogeneousComponent_isHomogeneous m p, rfl⟩⟩ :
            quotSub F m) = 0 := by
          apply Subtype.ext
          change Ideal.Quotient.mk _ (homogeneousComponent m p) = 0
          rw [hcomp_of_ne hp hm.symm, map_zero]
        rw [h0, map_zero]
      · intro hn; exact (hn (Finset.mem_range.mpr (by omega))).elim
    · intro a b ha hb
      rcases Quotient.exists_rep (DirectSum.coeAddMonoidHom (quotSub F) a) with ⟨pa, hpa⟩
      rcases Quotient.exists_rep (DirectSum.coeAddMonoidHom (quotSub F) b) with ⟨pb, hpb⟩
      rw [map_add, ← hpa, ← hpb]
      change decompAux F (pa + pb) = a + b
      rw [decompAux_add]
      rw [← hpa] at ha; rw [← hpb] at hb
      exact congrArg₂ (· + ·) ha hb

private noncomputable abbrev quotGradedAlgebra {R : Type u} [CommRing R] {d : ℕ} {F : P4 R}
    (hF : F.IsHomogeneous d) : GradedAlgebra (quotSub F) where
  one_mem := ⟨1, isHomogeneous_one (Fin 4) R, rfl⟩
  mul_mem := by
    rintro i j _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, ha.mul hb, rfl⟩
  toDecomposition := quotDecomp hF

private noncomputable def mkGradedHom {R : Type u} [CommRing R] {d : ℕ} {F : P4 R}
    (hF : F.IsHomogeneous d) :
    letI := MvPolynomial.gradedAlgebra (σ := Fin 4) (R := R)
    letI := quotGradedAlgebra hF
    polyGrading R →+*ᵍ quotSub F :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin 4) (R := R)
  letI := quotGradedAlgebra hF
  { toRingHom := Ideal.Quotient.mk (Ideal.span ({F} : Set (P4 R)))
    map_mem := fun hp => ⟨_, hp, rfl⟩ }

private lemma irrelevant_le_map {A B : Type u} [CommRing A] [CommRing B]
    {σ τ : Type u} [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    (g : 𝒜 →+*ᵍ ℬ) (hsurj : ∀ n (y : B), y ∈ ℬ n → ∃ x ∈ 𝒜 n, g x = y) :
    HomogeneousIdeal.irrelevant ℬ ≤ HomogeneousIdeal.map g (HomogeneousIdeal.irrelevant 𝒜) := by
  have hmem : ∀ (d : DirectSum ℕ fun n => ℬ n),
      (DirectSum.coeAddMonoidHom ℬ (d - DirectSum.of (fun n => ℬ n) 0 (d 0))) ∈
        Ideal.map g.toRingHom (HomogeneousIdeal.irrelevant 𝒜).toIdeal := by
    intro d
    refine DirectSum.induction_on d ?_ ?_ ?_
    · simp
    · intro n z
      by_cases hn : n = 0
      · subst hn; simp
      · have h0n : 0 ≠ n := fun h => hn h.symm
        have hz0 : (DirectSum.of (fun m => ℬ m) n z) 0 = 0 :=
          DirectSum.of_eq_of_ne (β := fun m => ℬ m) n 0 z h0n
        rw [hz0, map_zero, sub_zero, DirectSum.coeAddMonoidHom_of]
        rcases hsurj n z.1 z.2 with ⟨x, hx, hgx⟩
        rw [← hgx]
        refine Ideal.mem_map_of_mem g.toRingHom ?_
        change (DirectSum.decompose 𝒜 x 0 : A) = 0
        rw [DirectSum.decompose_of_mem_ne 𝒜 hx hn]
    · intro d1 d2 h1 h2
      have heq : d1 + d2 - DirectSum.of (fun n => ℬ n) 0 ((d1 + d2) 0) =
          (d1 - DirectSum.of (fun n => ℬ n) 0 (d1 0)) +
          (d2 - DirectSum.of (fun n => ℬ n) 0 (d2 0)) := by
        simp only [DirectSum.add_apply, map_add]; abel
      rw [heq, map_add]
      exact Ideal.add_mem _ h1 h2
  intro y hy
  have h0 : DirectSum.decompose ℬ y 0 = 0 := Subtype.ext hy
  have h1 := hmem (DirectSum.decompose ℬ y)
  rw [h0, map_zero, sub_zero] at h1
  rwa [show DirectSum.coeAddMonoidHom ℬ (DirectSum.decompose ℬ y) = y from
    DirectSum.Decomposition.left_inv y] at h1

private noncomputable def hypScheme {R : Type u} [CommRing R] {d : ℕ} {F : P4 R}
    (hF : F.IsHomogeneous d) : Scheme.{u} :=
  letI := quotGradedAlgebra hF
  Proj (quotSub F)

private noncomputable def hypToP3 {R : Type u} [CommRing R] {d : ℕ} {F : P4 R}
    (hF : F.IsHomogeneous d) : hypScheme hF ⟶ projectiveThreeSpace R :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin 4) (R := R)
  letI := quotGradedAlgebra hF
  Proj.map (mkGradedHom hF) (irrelevant_le_map (mkGradedHom hF) fun _ _ hy => by
    rcases hy with ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩)

private noncomputable def hypToSpec {R : Type u} [CommRing R] {d : ℕ} {F : P4 R}
    (hF : F.IsHomogeneous d) : hypScheme hF ⟶ Spec (.of R) :=
  letI := quotGradedAlgebra hF
  Proj.toSpecZero (quotSub F) ≫ Spec.map (CommRingCat.ofHom (algebraMap R (quotSub F 0)))

private noncomputable def modGradedHom {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) {d : ℕ} {FR : P4 R} {FS : P4 S}
    (hFR : FR.IsHomogeneous d) (hFS : FS.IsHomogeneous d)
    (hmap : MvPolynomial.map φ FR = FS) :
    letI := quotGradedAlgebra hFR
    letI := quotGradedAlgebra hFS
    quotSub FR →+*ᵍ quotSub FS :=
  letI := quotGradedAlgebra hFR
  letI := quotGradedAlgebra hFS
  { toRingHom :=
      Ideal.Quotient.lift (Ideal.span ({FR} : Set (P4 R)))
        ((Ideal.Quotient.mk (Ideal.span ({FS} : Set (P4 S)))).comp (MvPolynomial.map φ))
        (fun p hp => by
          rw [Ideal.mem_span_singleton] at hp
          rcases hp with ⟨q, rfl⟩
          simp only [RingHom.comp_apply, map_mul, hmap]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨_, rfl⟩))
    map_mem := by
      rintro n _ ⟨p, hp, rfl⟩
      exact ⟨MvPolynomial.map φ p, hp.map φ, rfl⟩ }

/-! ### Section 4: Generic finite-cover 1-cocycle invertible `𝒪_Y`-module -/

section CocycleModule

private structure CocycleData {Y : Scheme.{u}} {ι : Type} (U : ι → Y.Opens) where
  g : ∀ i j : ι, (Γ(Y, U i ⊓ U j))ˣ
  diag : ∀ i : ι, (g i i : Γ(Y, U i ⊓ U i)) = 1
  cocycle : ∀ i j k : ι,
    Y.presheaf.map (homOfLE (show U i ⊓ U j ⊓ U k ≤ U i ⊓ U j from inf_le_left)).op (g i j).1 *
    Y.presheaf.map (homOfLE (show U i ⊓ U j ⊓ U k ≤ U j ⊓ U k from
      le_inf (le_trans inf_le_left inf_le_right) inf_le_right)).op (g j k).1 =
    Y.presheaf.map (homOfLE (show U i ⊓ U j ⊓ U k ≤ U i ⊓ U k from
      le_inf (le_trans inf_le_left inf_le_left) inf_le_right)).op (g i k).1

private structure CocycleSec {Y : Scheme.{u}} {ι : Type} {U : ι → Y.Opens}
    (C : CocycleData U) (V : Y.Opens) : Type u where
  val : ∀ i : ι, Γ(Y, V ⊓ U i)
  prop : ∀ i j : ι,
    Y.presheaf.map (homOfLE (show V ⊓ (U i ⊓ U j) ≤ V ⊓ U i from
      inf_le_inf_left V inf_le_left)).op (val i) =
    Y.presheaf.map (homOfLE (show V ⊓ (U i ⊓ U j) ≤ U i ⊓ U j from inf_le_right)).op (C.g i j).1 *
    Y.presheaf.map (homOfLE (show V ⊓ (U i ⊓ U j) ≤ V ⊓ U j from
      inf_le_inf_left V inf_le_right)).op (val j)

private lemma CocycleSec.ext {Y : Scheme.{u}} {ι : Type} {U : ι → Y.Opens}
    {C : CocycleData U} {V : Y.Opens} {a b : CocycleSec C V}
    (h : ∀ i, a.val i = b.val i) : a = b := by
  cases a; cases b; simp only [mk.injEq]; exact funext h

private noncomputable instance cocycleSecAddCommGroup {Y : Scheme.{u}} {ι : Type}
    {U : ι → Y.Opens} (C : CocycleData U) (V : Y.Opens) : AddCommGroup (CocycleSec C V) where
  zero := ⟨fun _ => 0, fun _ _ => by simp⟩
  add a b := ⟨fun i => a.val i + b.val i, fun i j => by
    simp only [map_add, a.prop i j, b.prop i j, mul_add]⟩
  neg a := ⟨fun i => -a.val i, fun i j => by simp only [map_neg, a.prop i j, mul_neg]⟩
  sub a b := ⟨fun i => a.val i - b.val i, fun i j => by
    simp only [map_sub, a.prop i j, b.prop i j, mul_sub]⟩
  nsmul n a := ⟨fun i => n • a.val i, fun i j => by
    simp only [map_nsmul, a.prop i j, mul_smul_comm]⟩
  zsmul n a := ⟨fun i => n • a.val i, fun i j => by
    simp only [map_zsmul, a.prop i j, mul_smul_comm]⟩
  add_assoc _ _ _ := CocycleSec.ext fun _ => add_assoc _ _ _
  zero_add _ := CocycleSec.ext fun _ => zero_add _
  add_zero _ := CocycleSec.ext fun _ => add_zero _
  add_comm _ _ := CocycleSec.ext fun _ => add_comm _ _
  neg_add_cancel _ := CocycleSec.ext fun _ => neg_add_cancel _
  sub_eq_add_neg _ _ := CocycleSec.ext fun _ => sub_eq_add_neg _ _
  nsmul_zero _ := CocycleSec.ext fun _ => zero_smul ℕ _
  nsmul_succ _ _ := CocycleSec.ext fun _ => succ_nsmul _ _
  zsmul_zero' _ := CocycleSec.ext fun _ => zero_smul ℤ _
  zsmul_succ' _ _ := CocycleSec.ext fun _ => SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := CocycleSec.ext fun _ => SubNegMonoid.zsmul_neg' _ _

private def cocycleSMul {Y : Scheme.{u}} {ι : Type} {U : ι → Y.Opens}
    (C : CocycleData U) (V : Y.Opens) (r : Γ(Y, V)) (a : CocycleSec C V) : CocycleSec C V where
  val i := Y.presheaf.map (homOfLE inf_le_left).op r * a.val i
  prop i j := by
    have ha := a.prop i j
    have h1 : Y.presheaf.map (homOfLE (inf_le_inf_left V inf_le_left)).op
        (Y.presheaf.map (homOfLE (inf_le_left : V ⊓ U i ≤ V)).op r * a.val i) =
      Y.presheaf.map (homOfLE (inf_le_left : V ⊓ (U i ⊓ U j) ≤ V)).op r *
        Y.presheaf.map (homOfLE (inf_le_inf_left V inf_le_left)).op (a.val i) := by
      rw [map_mul, ← CommRingCat.comp_apply, ← Functor.map_comp]; rfl
    have h2 : Y.presheaf.map (homOfLE (inf_le_inf_left V inf_le_right)).op
        (Y.presheaf.map (homOfLE (inf_le_left : V ⊓ U j ≤ V)).op r * a.val j) =
      Y.presheaf.map (homOfLE (inf_le_left : V ⊓ (U i ⊓ U j) ≤ V)).op r *
        Y.presheaf.map (homOfLE (inf_le_inf_left V inf_le_right)).op (a.val j) := by
      rw [map_mul, ← CommRingCat.comp_apply, ← Functor.map_comp]; rfl
    rw [h1, h2, ha, ← mul_assoc,
      mul_comm (Y.presheaf.map (homOfLE inf_le_left).op r), mul_assoc]

private noncomputable def toRingObj {Y : Scheme.{u}} {V : Y.Opens}
    (r : Γ(Y, V)) : Y.ringCatSheaf.obj.obj (op V) := r

private noncomputable instance cocycleSecModuleOf {Y : Scheme.{u}} {ι : Type}
    {U : ι → Y.Opens} (C : CocycleData U) (V : (TopologicalSpace.Opens Y)ᵒᵖ) :
    Module (Y.ringCatSheaf.obj.obj V) (CocycleSec C (unop V)) where
  smul r a := cocycleSMul C (unop V) r a
  one_smul a := CocycleSec.ext fun i => by
    change Y.presheaf.map _ (1 : Γ(Y, unop V)) * a.val i = a.val i; rw [map_one, one_mul]
  mul_smul r s a := CocycleSec.ext fun i => by
    let r' : Γ(Y, unop V) := r; let s' : Γ(Y, unop V) := s
    change Y.presheaf.map _ (r' * s') * a.val i =
      Y.presheaf.map _ r' * (Y.presheaf.map _ s' * a.val i)
    rw [map_mul, mul_assoc]
  smul_zero _ := CocycleSec.ext fun _ => mul_zero _
  smul_add _ a b := CocycleSec.ext fun i => mul_add _ (a.val i) (b.val i)
  add_smul r s a := CocycleSec.ext fun i => by
    let r' : Γ(Y, unop V) := r; let s' : Γ(Y, unop V) := s
    change Y.presheaf.map _ (r' + s') * a.val i =
      Y.presheaf.map _ r' * a.val i + Y.presheaf.map _ s' * a.val i
    rw [map_add, add_mul]
  zero_smul _ := CocycleSec.ext fun _ => by
    change Y.presheaf.map _ (0 : Γ(Y, unop V)) * _ = 0; rw [map_zero, zero_mul]

private noncomputable def cocycleObj {Y : Scheme.{u}} {ι : Type} {U : ι → Y.Opens}
    (C : CocycleData U) (V : (TopologicalSpace.Opens Y)ᵒᵖ) :
    ModuleCat.{u} (Y.ringCatSheaf.obj.obj V) :=
  ModuleCat.of (Y.ringCatSheaf.obj.obj V) (CocycleSec C (unop V))

private lemma ymap_comp {Y : Scheme.{u}} {V₁ V₂ V₃ : Y.Opens}
    (h1 : V₁ ≤ V₂) (h2 : V₂ ≤ V₃) (x : Γ(Y, V₃)) :
    Y.presheaf.map (homOfLE h1).op (Y.presheaf.map (homOfLE h2).op x) =
      Y.presheaf.map (homOfLE (h1.trans h2)).op x := by
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]; rfl

private lemma ymap_id {Y : Scheme.{u}} {V : Y.Opens} (h : V ≤ V) (x : Γ(Y, V)) :
    Y.presheaf.map (homOfLE h).op x = x := by
  have hid : (homOfLE h).op = 𝟙 (op V) := Subsingleton.elim _ _
  rw [hid, Y.presheaf.map_id, CommRingCat.id_apply]

private def cocycleResFun {Y : Scheme.{u}} {ι : Type} {U : ι → Y.Opens}
    (C : CocycleData U) {V W : Y.Opens} (h : W ≤ V)
    (s : CocycleSec C V) : CocycleSec C W where
  val i := Y.presheaf.map (homOfLE (inf_le_inf_right (U i) h)).op (s.val i)
  prop i j := by
    have hs := congrArg (Y.presheaf.map (homOfLE
      (show W ⊓ (U i ⊓ U j) ≤ V ⊓ (U i ⊓ U j) from inf_le_inf_right _ h)).op) (s.prop i j)
    rw [map_mul, ymap_comp, ymap_comp, ymap_comp] at hs
    rwa [ymap_comp, ymap_comp]

private noncomputable def cocycleResLin {Y : Scheme.{u}} {ι : Type} {U : ι → Y.Opens}
    (C : CocycleData U) {V W : (TopologicalSpace.Opens Y)ᵒᵖ} (f : V ⟶ W) :
    cocycleObj C V ⟶ (ModuleCat.restrictScalars (Y.ringCatSheaf.obj.map f).hom).obj
      (cocycleObj C W) :=
  ModuleCat.ofHom (Y := (ModuleCat.restrictScalars (Y.ringCatSheaf.obj.map f).hom).obj
      (cocycleObj C W))
    { toFun := fun s : CocycleSec C (unop V) => cocycleResFun C (leOfHom f.unop) s
      map_add' := fun a b => CocycleSec.ext fun i => map_add _ (a.val i) (b.val i)
      map_smul' := fun r s => CocycleSec.ext fun i => by
        let r' : Γ(Y, unop V) := r
        change Y.presheaf.map _ (Y.presheaf.map (homOfLE inf_le_left).op r' * s.val i) =
          Y.presheaf.map (homOfLE inf_le_left).op (Y.presheaf.map f r') *
            Y.presheaf.map _ (s.val i)
        simp only [map_mul, ← CommRingCat.comp_apply, ← Functor.map_comp]
        rfl }

private noncomputable def cocyclePresheaf {Y : Scheme.{u}} {ι : Type} {U : ι → Y.Opens}
    (C : CocycleData U) : PresheafOfModules.{u} Y.ringCatSheaf.obj where
  obj V := cocycleObj C V
  map f := cocycleResLin C f
  map_id V := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro s
    let s0 : CocycleSec C (unop V) := s
    refine CocycleSec.ext fun i => ymap_id _ (s0.val i)
  map_comp f g := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro s
    refine CocycleSec.ext fun i => ?_
    change Y.presheaf.map _ (s.val i) = Y.presheaf.map _ (Y.presheaf.map _ (s.val i))
    rw [← CommRingCat.comp_apply, ← Functor.map_comp]; rfl

private lemma cocyclePresheaf_isSheaf {Y : Scheme.{u}} {ι : Type} {U : ι → Y.Opens}
    (C : CocycleData U) :
    Presheaf.IsSheaf (Opens.grothendieckTopology Y) (cocyclePresheaf C).presheaf := by
  change TopCat.Presheaf.IsSheaf (cocyclePresheaf C).presheaf
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro α W sf hcompat
  let sf' : ∀ a : α, CocycleSec C (W a) := sf
  have hgl : ∀ i : ι, ∃! t : Γ(Y, (⨆ a, W a) ⊓ U i),
      ∀ a : α, Y.presheaf.map (homOfLE (inf_le_inf_right (U i) (le_iSup W a))).op t =
        (sf' a).val i := by
    intro i
    let Wi : α → Y.Opens := fun a => W a ⊓ U i
    have hsup : (⨆ a, Wi a) = (⨆ a, W a) ⊓ U i := by
      apply le_antisymm
      · exact iSup_le fun a => inf_le_inf_right (U i) (le_iSup W a)
      · rintro x ⟨hx1, hx2⟩
        rcases TopologicalSpace.Opens.mem_iSup.mp hx1 with ⟨a, ha⟩
        exact TopologicalSpace.Opens.mem_iSup.mpr ⟨a, ha, hx2⟩
    have hci : TopCat.Presheaf.IsCompatible Y.presheaf Wi (fun a => (sf' a).val i) := by
      intro a b
      have hab := congrArg (fun z : CocycleSec C (W a ⊓ W b) => z.val i) (hcompat a b)
      change Y.presheaf.map (homOfLE (inf_le_inf_right (U i) inf_le_left)).op ((sf' a).val i) =
        Y.presheaf.map (homOfLE (inf_le_inf_right (U i) inf_le_right)).op ((sf' b).val i) at hab
      have heq : Wi a ⊓ Wi b ≤ (W a ⊓ W b) ⊓ U i :=
        le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
          (inf_le_left.trans inf_le_right)
      have h1 := congrArg (Y.presheaf.map (homOfLE heq).op) hab
      rw [ymap_comp, ymap_comp] at h1
      exact h1
    rcases Y.sheaf.existsUnique_gluing Wi (fun a => (sf' a).val i) hci with ⟨t0, ht0, huniq⟩
    refine ⟨Y.presheaf.map (homOfLE (le_of_eq hsup.symm)).op t0, fun a => ?_, fun t ht => ?_⟩
    · exact (ymap_comp _ _ (t0 : Γ(Y, ⨆ a, Wi a))).trans (ht0 a)
    · have ht' : TopCat.Presheaf.IsGluing Y.presheaf Wi (fun a => (sf' a).val i)
          (Y.presheaf.map (homOfLE (le_of_eq hsup)).op t) := fun a => by
        change Y.presheaf.map (homOfLE (le_iSup Wi a)).op _ = _
        rw [ymap_comp]; exact ht a
      have heq := congrArg (Y.presheaf.map (homOfLE (le_of_eq hsup.symm)).op) (huniq _ ht')
      rwa [ymap_comp, ymap_id] at heq
  let t : ∀ i : ι, Γ(Y, (⨆ a, W a) ⊓ U i) := fun i => (hgl i).choose
  have ht : ∀ i a, Y.presheaf.map (homOfLE (inf_le_inf_right (U i) (le_iSup W a))).op (t i) =
      (sf' a).val i := fun i a => (hgl i).choose_spec.1 a
  have hprop : ∀ i j : ι,
      Y.presheaf.map (homOfLE (inf_le_inf_left _ inf_le_left)).op (t i) =
      Y.presheaf.map (homOfLE inf_le_right).op (C.g i j).1 *
      Y.presheaf.map (homOfLE (inf_le_inf_left _ inf_le_right)).op (t j) := by
    intro i j
    let Wij : α → Y.Opens := fun a => W a ⊓ (U i ⊓ U j)
    have hsup : (⨆ a, Wij a) = (⨆ a, W a) ⊓ (U i ⊓ U j) := by
      apply le_antisymm
      · exact iSup_le fun a => inf_le_inf_right _ (le_iSup W a)
      · rintro x ⟨hx1, hx2⟩
        rcases TopologicalSpace.Opens.mem_iSup.mp hx1 with ⟨a, ha⟩
        exact TopologicalSpace.Opens.mem_iSup.mpr ⟨a, ha, hx2⟩
    refine TopCat.Sheaf.eq_of_locally_eq' Y.sheaf Wij ((⨆ a, W a) ⊓ (U i ⊓ U j))
      (fun a => homOfLE (inf_le_inf_right _ (le_iSup W a))) (le_of_eq hsup.symm) _ _ fun a => ?_
    have hmul : Y.presheaf.map (homOfLE (inf_le_inf_right (U i ⊓ U j) (le_iSup W a))).op
        (Y.presheaf.map (homOfLE inf_le_right).op (C.g i j).1 *
          Y.presheaf.map (homOfLE (inf_le_inf_left _ inf_le_right)).op (t j)) =
      Y.presheaf.map (homOfLE inf_le_right).op (C.g i j).1 *
        Y.presheaf.map (homOfLE (inf_le_inf (le_iSup W a) inf_le_right)).op (t j) := by
      rw [map_mul, ymap_comp, ymap_comp]
    change Y.presheaf.map (homOfLE (inf_le_inf_right (U i ⊓ U j) (le_iSup W a))).op
        (Y.presheaf.map (homOfLE (inf_le_inf_left _ inf_le_left)).op (t i)) = _
    refine (ymap_comp (inf_le_inf_right (U i ⊓ U j) (le_iSup W a))
      (inf_le_inf_left _ inf_le_left) (t i)).trans (Eq.trans ?_ hmul.symm)
    have hli : Y.presheaf.map (homOfLE (show Wij a ≤ (⨆ b, W b) ⊓ U i from
        inf_le_inf (le_iSup W a) inf_le_left)).op (t i) =
      Y.presheaf.map (homOfLE (inf_le_inf_left (W a) inf_le_left)).op ((sf' a).val i) := by
      rw [← ht i a, ymap_comp]
    have hlj : Y.presheaf.map (homOfLE (show Wij a ≤ (⨆ b, W b) ⊓ U j from
        inf_le_inf (le_iSup W a) inf_le_right)).op (t j) =
      Y.presheaf.map (homOfLE (inf_le_inf_left (W a) inf_le_right)).op ((sf' a).val j) := by
      rw [← ht j a, ymap_comp]
    rw [hli, hlj]
    exact (sf' a).prop i j
  let s0 : CocycleSec C (⨆ a, W a) := ⟨t, hprop⟩
  refine ⟨s0, fun a => CocycleSec.ext fun i => ht i a, fun s hs => ?_⟩
  let s' : CocycleSec C (⨆ a, W a) := s
  exact CocycleSec.ext fun i => (hgl i).choose_spec.2 (s'.val i) fun a =>
    congrArg (fun z : CocycleSec C (W a) => z.val i) (hs a)

private noncomputable def cocycleModule {Y : Scheme.{u}} {ι : Type} {U : ι → Y.Opens}
    (C : CocycleData U) : Y.Modules :=
  ⟨cocyclePresheaf C, cocyclePresheaf_isSheaf C⟩

private def cocycleBasis {Y : Scheme.{u}} {ι : Type} {U : ι → Y.Opens}
    (C : CocycleData U) (k : ι) : CocycleSec C (U k) where
  val i := Y.presheaf.map (homOfLE (le_inf inf_le_right inf_le_left)).op (C.g i k).1
  prop i j := by
    have h := congrArg (Y.presheaf.map (homOfLE
      (show U k ⊓ (U i ⊓ U j) ≤ U i ⊓ U j ⊓ U k from
        le_inf (le_inf (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right))
          inf_le_left)).op) (C.cocycle i j k)
    rw [map_mul, ymap_comp, ymap_comp, ymap_comp] at h
    rw [ymap_comp, ymap_comp]
    exact h.symm

private noncomputable def cocycleTrivIso {Y : Scheme.{u}} {ι : Type} {U : ι → Y.Opens}
    (C : CocycleData U) (k : ι) :
    (cocycleModule C).restrict (U k).ι ≅ SheafOfModules.unit (U k).toScheme.ringCatSheaf := by
  let M := (cocycleModule C).restrict (U k).ι
  let O := SheafOfModules.unit (U k).toScheme.ringCatSheaf
  have hle : ∀ V : (U k).toScheme.Opens, (U k).ι ''ᵁ V ≤ U k := fun V => (U k).ι_image_le V
  let toFunV : ∀ V : (U k).toScheme.Opens,
      CocycleSec C ((U k).ι ''ᵁ V) → Γ((U k).toScheme, V) := fun V s =>
    ((U k).ι.appIso V).hom (Y.presheaf.map (homOfLE (le_inf le_rfl (hle V))).op (s.val k))
  let invFunV : ∀ V : (U k).toScheme.Opens,
      Γ((U k).toScheme, V) → CocycleSec C ((U k).ι ''ᵁ V) := fun V r =>
    cocycleSMul C ((U k).ι ''ᵁ V) (((U k).ι.appIso V).inv r)
      (cocycleResFun C (hle V) (cocycleBasis C k))
  have happIso_nat : ∀ {V W : (U k).toScheme.Opens} (h : W ≤ V) (x : Γ(Y, (U k).ι ''ᵁ V)),
      (U k).toScheme.presheaf.map (homOfLE h).op (((U k).ι.appIso V).hom x) =
        ((U k).ι.appIso W).hom
          (Y.presheaf.map (homOfLE (show (U k).ι ''ᵁ W ≤ (U k).ι ''ᵁ V from Set.image_mono h)).op x) := by
    intro V W h x
    have h1 : ((U k).ι.appIso V).hom ≫ (U k).toScheme.presheaf.map (homOfLE h).op =
        Y.presheaf.map (homOfLE (show (U k).ι ''ᵁ W ≤ (U k).ι ''ᵁ V from Set.image_mono h)).op ≫
          ((U k).ι.appIso W).hom := by
      simp only [Scheme.Hom.appIso_hom', Scheme.Hom.appLE_map]
      exact (Scheme.Hom.map_appLE _ _ _).symm
    exact congrArg (fun φ : Γ(Y, (U k).ι ''ᵁ V) ⟶ Γ((U k).toScheme, W) => φ x) h1
  have happIso_inv_nat : ∀ {V W : (U k).toScheme.Opens} (h : W ≤ V) (r : Γ((U k).toScheme, V)),
      ((U k).ι.appIso W).inv ((U k).toScheme.presheaf.map (homOfLE h).op r) =
        Y.presheaf.map (homOfLE (show (U k).ι ''ᵁ W ≤ (U k).ι ''ᵁ V from Set.image_mono h)).op
          (((U k).ι.appIso V).inv r) := by
    intro V W h r
    apply (ConcreteCategory.bijective_of_isIso ((U k).ι.appIso W).hom).1
    rw [Iso.inv_hom_id_apply, ← happIso_nat h, Iso.inv_hom_id_apply]
  let toHom : M ⟶ O :=
    { val :=
        { app := fun V => ModuleCat.ofHom (X := M.val.obj V) (Y := O.val.obj V)
            { toFun := fun s => toFunV (unop V) s
              map_add' := fun a b => by
                let a' : CocycleSec C ((U k).ι ''ᵁ unop V) := a
                let b' : CocycleSec C ((U k).ι ''ᵁ unop V) := b
                have h1 : ((U k).ι.appIso (unop V)).hom
                    (Y.presheaf.map (homOfLE (le_inf le_rfl (hle (unop V)))).op
                      (a'.val k + b'.val k)) = toFunV (unop V) a' + toFunV (unop V) b' := by
                  simp only [toFunV, map_add]
                exact h1
              map_smul' := fun r s => by
                let r' : Γ((U k).toScheme, unop V) := r
                let s' : CocycleSec C ((U k).ι ''ᵁ unop V) := s
                have hr : ((U k).ι.appIso (unop V)).hom
                    (Y.presheaf.map (homOfLE (le_inf le_rfl (hle (unop V)))).op
                      (Y.presheaf.map (homOfLE inf_le_left).op
                        (((U k).ι.appIso (unop V)).inv r') * s'.val k)) =
                  r' * toFunV (unop V) s' := by
                  rw [map_mul, ymap_comp, ymap_id, map_mul, Iso.inv_hom_id_apply]
                exact hr }
          naturality := fun {V W} f => by
            apply ModuleCat.hom_ext; apply LinearMap.ext; intro s
            let s' : CocycleSec C ((U k).ι ''ᵁ unop V) := s
            have hnat := happIso_nat (leOfHom f.unop)
              (Y.presheaf.map (homOfLE (le_inf le_rfl (hle (unop V)))).op (s'.val k))
            have hgoal : toFunV (unop W)
                (cocycleResFun C (show (U k).ι ''ᵁ unop W ≤ (U k).ι ''ᵁ unop V from Set.image_mono (leOfHom f.unop)) s') =
              (U k).toScheme.presheaf.map (homOfLE (leOfHom f.unop)).op (toFunV (unop V) s') := by
              dsimp only [toFunV, cocycleResFun]
              rw [hnat]; congr 1; exact (ymap_comp _ _ (s'.val k)).trans (ymap_comp _ _ (s'.val k)).symm
            exact hgoal } }
  let invHom : O ⟶ M :=
    { val :=
        { app := fun V => ModuleCat.ofHom (X := O.val.obj V) (Y := M.val.obj V)
            { toFun := fun r => invFunV (unop V) r
              map_add' := fun a b => CocycleSec.ext fun i => by
                let a' : Γ((U k).toScheme, unop V) := a
                let b' : Γ((U k).toScheme, unop V) := b
                change Y.presheaf.map _ (((U k).ι.appIso (unop V)).inv (a' + b')) * _ = _
                rw [map_add, map_add, add_mul]; rfl
              map_smul' := fun r a => CocycleSec.ext fun i => by
                let r' : Γ((U k).toScheme, unop V) := r
                let a' : Γ((U k).toScheme, unop V) := a
                let z := (cocycleResFun C (hle (unop V)) (cocycleBasis C k)).val i
                let φ := Y.presheaf.map (homOfLE (inf_le_left : ((U k).ι ''ᵁ unop V) ⊓ U i ≤ _)).op
                let ψ := ((U k).ι.appIso (unop V)).inv
                show φ (ψ (r' * a')) * z = φ (ψ r') * (φ (ψ a') * z)
                rw [map_mul, map_mul, mul_assoc] }
          naturality := fun {V W} f => by
            apply ModuleCat.hom_ext; apply LinearMap.ext; intro r
            let r' : Γ((U k).toScheme, unop V) := r
            refine CocycleSec.ext fun i => ?_
            have hinvn := happIso_inv_nat (leOfHom f.unop) r'
            have hgoal : (invFunV (unop W)
                ((U k).toScheme.presheaf.map (homOfLE (leOfHom f.unop)).op r')).val i =
              (cocycleResFun C (show (U k).ι ''ᵁ unop W ≤ (U k).ι ''ᵁ unop V from Set.image_mono (leOfHom f.unop))
                (invFunV (unop V) r')).val i := by
              dsimp only [invFunV, cocycleSMul, cocycleResFun, cocycleBasis]
              rw [hinvn, map_mul]
              exact congrArg₂ (· * ·) ((ymap_comp _ _ _).trans (ymap_comp _ _ _).symm)
                ((ymap_comp _ _ _).trans ((ymap_comp _ _ _).symm.trans (ymap_comp _ _ _).symm))
            exact hgoal } }
  refine { hom := toHom, inv := invHom, hom_inv_id := ?_, inv_hom_id := ?_ }
  · apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro V; apply ModuleCat.hom_ext; apply LinearMap.ext; intro s
    let s' : CocycleSec C ((U k).ι ''ᵁ unop V) := s
    refine CocycleSec.ext fun i => ?_
    change (invFunV (unop V) (toFunV (unop V) s')).val i = s'.val i
    dsimp only [invFunV, toFunV, cocycleSMul, cocycleResFun, cocycleBasis]
    rw [Iso.hom_inv_id_apply, ymap_comp, ymap_comp, mul_comm]
    have hs := congrArg (Y.presheaf.map (homOfLE
      (show ((U k).ι ''ᵁ unop V) ⊓ U i ≤ ((U k).ι ''ᵁ unop V) ⊓ (U i ⊓ U k) from
        le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans (hle (unop V)))))).op)
      (s'.prop i k)
    rw [map_mul, ymap_comp, ymap_comp, ymap_comp, ymap_id] at hs
    exact hs.symm
  · apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro V; apply ModuleCat.hom_ext; apply LinearMap.ext; intro r
    let r' : Γ((U k).toScheme, unop V) := r
    change toFunV (unop V) (invFunV (unop V) r') = r'
    dsimp only [toFunV, invFunV, cocycleSMul, cocycleResFun, cocycleBasis]
    rw [C.diag k, map_one, map_one, mul_one, ymap_comp, ymap_id, Iso.inv_hom_id_apply]

private lemma cocycleModule_isInvertible {Y : Scheme.{u}} {ι : Type} {U : ι → Y.Opens}
    (hU : ⨆ i, U i = ⊤) (C : CocycleData U) :
    IsInvertibleSheaf (cocycleModule C) := by
  intro y
  have hy : y ∈ ⨆ i, U i := hU.symm ▸ trivial
  rcases TopologicalSpace.Opens.mem_iSup.mp hy with ⟨k, hk⟩
  exact ⟨U k, hk, ⟨cocycleTrivIso C k⟩⟩

/-- Pullback of a 1-cocycle along a scheme morphism `f : X ⟶ X'`. -/
private lemma hom_nat_apply {X X' : Scheme.{u}} (f : X ⟶ X') {A B : X'.Opens}
    (hle : A ≤ B) (z : Γ(X', B)) :
    f.app A (X'.presheaf.map (homOfLE hle).op z) =
      X.presheaf.map (homOfLE (show f ⁻¹ᵁ A ≤ f ⁻¹ᵁ B from fun _ hx => hle hx)).op
        (f.app B z) :=
  congrArg (fun φ : Γ(X', B) ⟶ Γ(X, f ⁻¹ᵁ A) => φ z) (f.naturality (homOfLE hle).op)

private noncomputable def CocycleData.comap {X X' : Scheme.{u}} (f : X ⟶ X')
    {ι : Type} {U' : ι → X'.Opens} (C' : CocycleData U') :
    CocycleData (fun i => f ⁻¹ᵁ U' i) where
  g i j := Units.map (f.app (U' i ⊓ U' j)).hom.toMonoidHom (C'.g i j)
  diag i := by
    change f.app (U' i ⊓ U' i) (C'.g i i).1 = 1
    rw [C'.diag i, map_one]
  cocycle i j k := by
    have h := congrArg (f.app (U' i ⊓ U' j ⊓ U' k)) (C'.cocycle i j k)
    rw [map_mul, hom_nat_apply, hom_nat_apply, hom_nat_apply] at h
    exact h

/-- Canonical morphism `cocycleModule C' ⟶ f_* (cocycleModule (C'.comap f))`. -/
private noncomputable def cocycleToPushforward {X X' : Scheme.{u}} (f : X ⟶ X')
    {ι : Type} {U' : ι → X'.Opens} (C' : CocycleData U') :
    cocycleModule C' ⟶ (Scheme.Modules.pushforward f).obj (cocycleModule (C'.comap f)) where
  val :=
    { app := fun V' => ModuleCat.ofHom
        (X := (cocycleModule C').val.obj V')
        (Y := ((Scheme.Modules.pushforward f).obj (cocycleModule (C'.comap f))).val.obj V')
        { toFun := fun s' =>
            let s0 : CocycleSec C' (unop V') := s'
            (⟨fun i => f.app (unop V' ⊓ U' i) (s0.val i), fun i j => by
              have h := congrArg (f.app (unop V' ⊓ (U' i ⊓ U' j))) (s0.prop i j)
              rw [map_mul, hom_nat_apply, hom_nat_apply, hom_nat_apply] at h
              exact h⟩ : CocycleSec (C'.comap f) (f ⁻¹ᵁ unop V'))
          map_add' := fun a b => CocycleSec.ext fun i =>
            map_add (f.app (unop V' ⊓ U' i)).hom
              ((a : CocycleSec C' (unop V')).val i) ((b : CocycleSec C' (unop V')).val i)
          map_smul' := fun r s' => CocycleSec.ext fun i => by
            let r0 : Γ(X', unop V') := r
            let s0 : CocycleSec C' (unop V') := s'
            have hm : f.app (unop V' ⊓ U' i)
                (X'.presheaf.map (homOfLE (inf_le_left : unop V' ⊓ U' i ≤ unop V')).op r0 *
                  s0.val i) =
              X.presheaf.map (homOfLE (show f ⁻¹ᵁ (unop V' ⊓ U' i) ≤ f ⁻¹ᵁ unop V' from fun _ hx => hx.1)).op
                (f.app (unop V') r0) * f.app (unop V' ⊓ U' i) (s0.val i) := by
              rw [map_mul, hom_nat_apply f (inf_le_left : unop V' ⊓ U' i ≤ unop V') r0]
            exact hm }
      naturality := fun {V' W'} g => by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro s'
        let s0 : CocycleSec C' (unop V') := s'
        refine CocycleSec.ext fun i => ?_
        change f.app _ (X'.presheaf.map (homOfLE _).op (s0.val i)) =
          X.presheaf.map (homOfLE _).op (f.app _ (s0.val i))
        exact hom_nat_apply f _ (s0.val i) }

private lemma cocycleSec_restrict_eq_smul {Y : Scheme.{u}} {ι : Type} {U : ι → Y.Opens}
    (C : CocycleData U) (V : Y.Opens) (k : ι) (s : CocycleSec C V) :
    cocycleResFun C (inf_le_left : V ⊓ U k ≤ V) s =
      cocycleSMul C (V ⊓ U k) (s.val k)
        (cocycleResFun C (inf_le_right : V ⊓ U k ≤ U k) (cocycleBasis C k)) := by
  refine CocycleSec.ext fun i => ?_
  change Y.presheaf.map _ (s.val i) =
    Y.presheaf.map _ (s.val k) * Y.presheaf.map _ (Y.presheaf.map _ (C.g i k).1)
  have hs := congrArg (Y.presheaf.map (homOfLE
    (show (V ⊓ U k) ⊓ U i ≤ V ⊓ (U i ⊓ U k) from
      le_inf (inf_le_left.trans inf_le_left)
        (le_inf inf_le_right (inf_le_left.trans inf_le_right)))).op) (s.prop i k)
  rw [map_mul, ymap_comp, ymap_comp, ymap_comp] at hs
  rw [ymap_comp, hs, mul_comm]

private lemma cocycleBasis_overlap {Y : Scheme.{u}} {ι : Type} {U : ι → Y.Opens}
    (C : CocycleData U) (j k : ι) :
    cocycleResFun C (inf_le_right : U j ⊓ U k ≤ U k) (cocycleBasis C k) =
      cocycleSMul C (U j ⊓ U k) (C.g j k).1
        (cocycleResFun C (inf_le_left : U j ⊓ U k ≤ U j) (cocycleBasis C j)) := by
  refine CocycleSec.ext fun i => ?_
  change Y.presheaf.map _ (Y.presheaf.map _ (C.g i k).1) =
    Y.presheaf.map _ (C.g j k).1 * Y.presheaf.map _ (Y.presheaf.map _ (C.g i j).1)
  have hc := congrArg (Y.presheaf.map (homOfLE
    (show (U j ⊓ U k) ⊓ U i ≤ U i ⊓ U j ⊓ U k from
      le_inf (le_inf inf_le_right (inf_le_left.trans inf_le_left))
        (inf_le_left.trans inf_le_right))).op) (C.cocycle i j k)
  rw [map_mul, ymap_comp, ymap_comp, ymap_comp] at hc
  rw [ymap_comp, ymap_comp, ← hc, mul_comm]

private lemma module_map_smul {Y : Scheme.{u}} (N : Y.Modules) {V W : Y.Opens}
    (h : W ≤ V) (r : Y.ringCatSheaf.obj.obj (op V)) (x : N.val.obj (op V)) :
    N.val.map (homOfLE h).op (r • x) = (Y.ringCatSheaf.obj.map (homOfLE h).op r) •
      N.val.map (homOfLE h).op x :=
  N.val.map_smul (homOfLE h).op r x

/-- Canonical pullback isomorphism `f^* (cocycleModule C') ≅ cocycleModule (C'.comap f)`. -/
private lemma n_map_comp {X : Scheme.{u}} (N : X.Modules) {V₁ V₂ V₃ : X.Opens}
    (h1 : V₁ ≤ V₂) (h2 : V₂ ≤ V₃) (x : N.val.obj (op V₃)) :
    N.val.map (homOfLE h1).op (N.val.map (homOfLE h2).op x) =
      N.val.map (homOfLE (h1.trans h2)).op x :=
  (congrArg (fun φ => φ x) (N.val.map_comp (homOfLE h2).op (homOfLE h1).op)).symm

private lemma ringObj_mul_smul {X : Scheme.{u}} (N : X.Modules) {W : X.Opens}
    {r0 r1 r2 : Γ(X, W)} (h : r0 = r1 * r2) (z : N.val.obj (op W)) :
    (toRingObj (V := W) r0) • z = (toRingObj (V := W) r1) • ((toRingObj (V := W) r2) • z) := by
  have h' : toRingObj (V := W) r0 = toRingObj (V := W) r1 * toRingObj (V := W) r2 := h
  rw [h', mul_smul]

private lemma cocycle_glue_compat {X : Scheme.{u}} {ι : Type} {U : ι → X.Opens}
    (C : CocycleData U) (N : X.Modules)
    (nk : ∀ k : ι, N.val.obj (op (U k)))
    (hnk : ∀ j k : ι,
      N.val.map (homOfLE (inf_le_right : U j ⊓ U k ≤ U k)).op (nk k) =
        (toRingObj (V := U j ⊓ U k) (C.g j k).1) •
          N.val.map (homOfLE (inf_le_left : U j ⊓ U k ≤ U j)).op (nk j))
    (V : X.Opens) (s : CocycleSec C V) (j k : ι) :
    N.val.map (homOfLE (inf_le_left : (V ⊓ U j) ⊓ (V ⊓ U k) ≤ V ⊓ U j)).op
      ((toRingObj (V := V ⊓ U j) (s.val j)) •
        N.val.map (homOfLE (inf_le_right : V ⊓ U j ≤ U j)).op (nk j)) =
    N.val.map (homOfLE (inf_le_right : (V ⊓ U j) ⊓ (V ⊓ U k) ≤ V ⊓ U k)).op
      ((toRingObj (V := V ⊓ U k) (s.val k)) •
        N.val.map (homOfLE (inf_le_right : V ⊓ U k ≤ U k)).op (nk k)) := by
  let W : X.Opens := (V ⊓ U j) ⊓ (V ⊓ U k)
  have hle : W ≤ V ⊓ (U j ⊓ U k) :=
    le_inf (inf_le_left.trans inf_le_left)
      (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right))
  have hle_jk : W ≤ U j ⊓ U k := hle.trans inf_le_right
  have hl : N.val.map (homOfLE (inf_le_left : W ≤ V ⊓ U j)).op
      ((toRingObj (V := V ⊓ U j) (s.val j)) •
        N.val.map (homOfLE (inf_le_right : V ⊓ U j ≤ U j)).op (nk j)) =
      (toRingObj (V := W) (X.presheaf.map (homOfLE (inf_le_left : W ≤ V ⊓ U j)).op (s.val j))) •
        N.val.map (homOfLE (hle_jk.trans inf_le_left)).op (nk j) :=
    (module_map_smul N (inf_le_left : W ≤ V ⊓ U j) (toRingObj (V := V ⊓ U j) (s.val j)) _).trans
      (congrArg _ (n_map_comp N _ _ (nk j)))
  have hr : N.val.map (homOfLE (inf_le_right : W ≤ V ⊓ U k)).op
      ((toRingObj (V := V ⊓ U k) (s.val k)) •
        N.val.map (homOfLE (inf_le_right : V ⊓ U k ≤ U k)).op (nk k)) =
      (toRingObj (V := W) (X.presheaf.map (homOfLE (inf_le_right : W ≤ V ⊓ U k)).op (s.val k))) •
        N.val.map (homOfLE (hle_jk.trans inf_le_right)).op (nk k) :=
    (module_map_smul N (inf_le_right : W ≤ V ⊓ U k) (toRingObj (V := V ⊓ U k) (s.val k)) _).trans
      (congrArg _ (n_map_comp N _ _ (nk k)))
  have hnk' : N.val.map (homOfLE (hle_jk.trans inf_le_right)).op (nk k) =
      (toRingObj (V := W) (X.presheaf.map (homOfLE hle_jk).op (C.g j k).1)) •
        N.val.map (homOfLE (hle_jk.trans inf_le_left)).op (nk j) :=
    (n_map_comp N hle_jk inf_le_right (nk k)).symm.trans
      ((congrArg (N.val.map (homOfLE hle_jk).op) (hnk j k)).trans
        ((module_map_smul N hle_jk (toRingObj (V := U j ⊓ U k) (C.g j k).1) _).trans
          (congrArg _ (n_map_comp N hle_jk inf_le_left (nk j)))))
  have hmul_eq : X.presheaf.map (homOfLE (inf_le_left : W ≤ V ⊓ U j)).op (s.val j) =
      X.presheaf.map (homOfLE (inf_le_right : W ≤ V ⊓ U k)).op (s.val k) *
      X.presheaf.map (homOfLE hle_jk).op (C.g j k).1 := by
    have hs := congrArg (X.presheaf.map (homOfLE hle).op) (s.prop j k)
    rw [map_mul, ymap_comp, ymap_comp, ymap_comp] at hs
    rw [hs, mul_comm]
  exact hl.trans ((ringObj_mul_smul N hmul_eq _).trans ((congrArg _ hnk'.symm).trans hr.symm))

private lemma module_presheaf_map_eq {X : Scheme.{u}} (N : X.Modules) {W V : X.Opens}
    (h : W ≤ V) (x : N.val.obj (op V)) :
    N.val.presheaf.map (homOfLE h).op x = N.val.map (homOfLE h).op x := rfl

private lemma module_sheaf_glue {X : Scheme.{u}} (N : X.Modules) {ι : Type}
    (W : ι → X.Opens) (sf : ∀ k : ι, N.val.obj (op (W k)))
    (hci : ∀ j k : ι,
      N.val.map (homOfLE (inf_le_left : W j ⊓ W k ≤ W j)).op (sf j) =
        N.val.map (homOfLE (inf_le_right : W j ⊓ W k ≤ W k)).op (sf k)) :
    ∃ y0 : N.val.obj (op (⨆ k, W k)), ∀ k : ι,
      N.val.map (homOfLE (le_iSup W k)).op y0 = sf k := by
  let Nsh : TopCat.Sheaf AddCommGrpCat.{u} X := ⟨N.val.presheaf, N.isSheaf⟩
  have hci' : TopCat.Presheaf.IsCompatible Nsh.obj W sf := fun j k =>
    (module_presheaf_map_eq N inf_le_left (sf j)).trans
      ((hci j k).trans (module_presheaf_map_eq N inf_le_right (sf k)).symm)
  rcases Nsh.existsUnique_gluing W sf hci' with ⟨y0, hy0, _⟩
  exact ⟨y0, fun k => (module_presheaf_map_eq N (le_iSup W k) y0).symm.trans (hy0 k)⟩

private lemma opens_iSup_inf_eq {X : Scheme.{u}} {ι : Type} {U : ι → X.Opens}
    (hU : ⨆ k, U k = ⊤) (V : X.Opens) : (⨆ k, V ⊓ U k) = V := by
  apply le_antisymm (iSup_le fun _ => inf_le_left)
  intro x hx; have hxu : x ∈ ⨆ k, U k := hU.symm ▸ trivial
  rcases TopologicalSpace.Opens.mem_iSup.mp hxu with ⟨k, hk⟩
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨k, hx, hk⟩

private lemma module_sheaf_glue_eq {X : Scheme.{u}} (N : X.Modules) {ι : Type}
    (W : ι → X.Opens) {V : X.Opens} (hV : (⨆ k, W k) = V) (hle : ∀ k : ι, W k ≤ V)
    (sf : ∀ k : ι, N.val.obj (op (W k)))
    (hci : ∀ j k : ι,
      N.val.map (homOfLE (inf_le_left : W j ⊓ W k ≤ W j)).op (sf j) =
        N.val.map (homOfLE (inf_le_right : W j ⊓ W k ≤ W k)).op (sf k)) :
    ∃ y : N.val.obj (op V), ∀ k : ι,
      N.val.map (homOfLE (hle k)).op y = sf k := by
  subst hV
  exact module_sheaf_glue N W sf hci

private lemma cocycle_glue_sec {X : Scheme.{u}} {ι : Type} {U : ι → X.Opens}
    (hU : ⨆ k, U k = ⊤) (C : CocycleData U) (N : X.Modules)
    (nk : ∀ k : ι, N.val.obj (op (U k)))
    (hnk : ∀ j k : ι,
      N.val.map (homOfLE (inf_le_right : U j ⊓ U k ≤ U k)).op (nk k) =
        (toRingObj (V := U j ⊓ U k) (C.g j k).1) •
          N.val.map (homOfLE (inf_le_left : U j ⊓ U k ≤ U j)).op (nk j))
    (V : X.Opens) (s : CocycleSec C V) :
    ∃ y : N.val.obj (op V), ∀ k : ι,
      N.val.map (homOfLE (inf_le_left : V ⊓ U k ≤ V)).op y =
        (toRingObj (V := V ⊓ U k) (s.val k)) •
          N.val.map (homOfLE (inf_le_right : V ⊓ U k ≤ U k)).op (nk k) :=
  module_sheaf_glue_eq N (fun k => V ⊓ U k) (opens_iSup_inf_eq hU V) (fun _ => inf_le_left)
    (fun k => (toRingObj (V := V ⊓ U k) (s.val k)) •
      N.val.map (homOfLE (inf_le_right : V ⊓ U k ≤ U k)).op (nk k))
    (cocycle_glue_compat C N nk hnk V s)

private lemma cocycle_loc_eq {X : Scheme.{u}} {ι : Type} {U : ι → X.Opens}
    (hU : ⨆ k, U k = ⊤) (N : X.Modules) {V : X.Opens} {y1 y2 : N.val.obj (op V)}
    (h : ∀ k : ι, N.val.map (homOfLE (inf_le_left : V ⊓ U k ≤ V)).op y1 =
      N.val.map (homOfLE (inf_le_left : V ⊓ U k ≤ V)).op y2) : y1 = y2 := by
  let Nsh : TopCat.Sheaf AddCommGrpCat X := ⟨N.val.presheaf, N.isSheaf⟩
  have hsupV : (⨆ k, V ⊓ U k) = V := by
    apply le_antisymm (iSup_le fun _ => inf_le_left)
    intro x hx; have hxu : x ∈ ⨆ k, U k := hU.symm ▸ trivial
    rcases TopologicalSpace.Opens.mem_iSup.mp hxu with ⟨k, hk⟩
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨k, hx, hk⟩
  exact TopCat.Sheaf.eq_of_locally_eq' Nsh (fun k => V ⊓ U k) V (fun _ => homOfLE inf_le_left)
    (le_of_eq hsupV.symm) y1 y2 h

private noncomputable def cocycle_build_hom {X : Scheme.{u}} {ι : Type} {U : ι → X.Opens}
    (hU : ⨆ k, U k = ⊤) (C : CocycleData U) (N : X.Modules)
    (nk : ∀ k : ι, N.val.obj (op (U k)))
    (hnk : ∀ j k : ι,
      N.val.map (homOfLE (inf_le_right : U j ⊓ U k ≤ U k)).op (nk k) =
        (toRingObj (V := U j ⊓ U k) (C.g j k).1) •
          N.val.map (homOfLE (inf_le_left : U j ⊓ U k ≤ U j)).op (nk j)) :
    cocycleModule C ⟶ N where
  val :=
    { app := fun V => ModuleCat.ofHom (X := (cocycleModule C).val.obj V) (Y := N.val.obj V)
        { toFun := fun s => (cocycle_glue_sec hU C N nk hnk (unop V) s).choose
          map_add' := fun a b => cocycle_loc_eq hU N fun k => by
            let a0 : CocycleSec C (unop V) := a; let b0 : CocycleSec C (unop V) := b
            have hab := (cocycle_glue_sec hU C N nk hnk (unop V) (a0 + b0)).choose_spec k
            have ha := (cocycle_glue_sec hU C N nk hnk (unop V) a0).choose_spec k
            have hb := (cocycle_glue_sec hU C N nk hnk (unop V) b0).choose_spec k
            refine hab.trans ((add_smul (toRingObj (V := unop V ⊓ U k) (a0.val k))
              (toRingObj (V := unop V ⊓ U k) (b0.val k)) _).trans ?_)
            exact (congrArg₂ (· + ·) ha.symm hb.symm).trans (map_add _ _ _).symm
          map_smul' := fun r s => cocycle_loc_eq hU N fun k => by
            let s0 : CocycleSec C (unop V) := s
            let r0 : X.ringCatSheaf.obj.obj (op (unop V)) := r
            have hsm := (cocycle_glue_sec hU C N nk hnk (unop V)
              (cocycleSMul C (unop V) r0 s0)).choose_spec k
            have hs := (cocycle_glue_sec hU C N nk hnk (unop V) s0).choose_spec k
            refine hsm.trans ((mul_smul (X.ringCatSheaf.obj.map (homOfLE inf_le_left).op r0)
              (toRingObj (V := unop V ⊓ U k) (s0.val k)) _).trans ?_)
            exact (congrArg _ hs.symm).trans
              (module_map_smul N (inf_le_left : unop V ⊓ U k ≤ unop V) r0 _).symm }
      naturality := fun {V W} g => by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro s
        let s0 : CocycleSec C (unop V) := s
        refine cocycle_loc_eq hU N (V := unop W) fun k => ?_
        have hw := (cocycle_glue_sec hU C N nk hnk (unop W)
          (cocycleResFun C (leOfHom g.unop) s0)).choose_spec k
        have hv := (cocycle_glue_sec hU C N nk hnk (unop V) s0).choose_spec k
        let yv := (cocycle_glue_sec hU C N nk hnk (unop V) s0).choose
        have h2 := (n_map_comp N (inf_le_inf_right (U k) (leOfHom g.unop)) inf_le_left yv).symm.trans
          ((congrArg (N.val.map (homOfLE (inf_le_inf_right (U k) (leOfHom g.unop))).op) hv).trans
            ((module_map_smul N (inf_le_inf_right (U k) (leOfHom g.unop))
              (toRingObj (V := unop V ⊓ U k) (s0.val k)) _).trans
              (congrArg _ (n_map_comp N _ _ (nk k)))))
        exact hw.trans (h2.symm.trans (n_map_comp N inf_le_left (leOfHom g.unop) yv).symm) }

private lemma cocycle_push_surj {X X' : Scheme.{u}} (f : X ⟶ X')
    {ι : Type} {U' : ι → X'.Opens} (hU : ⨆ i, f ⁻¹ᵁ U' i = ⊤)
    (C' : CocycleData U') (N : X.Modules)
    (γ : cocycleModule C' ⟶ (Scheme.Modules.pushforward f).obj N) :
    ∃ β : cocycleModule (C'.comap f) ⟶ N,
      cocycleToPushforward f C' ≫ (Scheme.Modules.pushforward f).map β = γ := by
  let U : ι → X.Opens := fun i => f ⁻¹ᵁ U' i
  let C := C'.comap f
  let M' := cocycleModule C'
  let nk : ∀ k : ι, N.val.obj (op (U k)) := fun k =>
    γ.val.app (op (U' k)) (cocycleBasis C' k : M'.val.obj (op (U' k)))
  have hnk : ∀ j k : ι,
      N.val.map (homOfLE (inf_le_right : U j ⊓ U k ≤ U k)).op (nk k) =
        (toRingObj (V := U j ⊓ U k) (C.g j k).1) •
          N.val.map (homOfLE (inf_le_left : U j ⊓ U k ≤ U j)).op (nk j) := by
    intro j k
    have h1 : γ.val.app (op (U' j ⊓ U' k))
        (M'.val.map (homOfLE (inf_le_right : U' j ⊓ U' k ≤ U' k)).op
          (cocycleBasis C' k : M'.val.obj (op (U' k)))) =
      N.val.map (homOfLE (inf_le_right : U j ⊓ U k ≤ U k)).op (nk k) :=
      congrArg (fun φ => φ (cocycleBasis C' k : M'.val.obj (op (U' k))))
        (γ.val.naturality (homOfLE (inf_le_right : U' j ⊓ U' k ≤ U' k)).op)
    have h2 : γ.val.app (op (U' j ⊓ U' k))
        (M'.val.map (homOfLE (inf_le_left : U' j ⊓ U' k ≤ U' j)).op
          (cocycleBasis C' j : M'.val.obj (op (U' j)))) =
      N.val.map (homOfLE (inf_le_left : U j ⊓ U k ≤ U j)).op (nk j) :=
      congrArg (fun φ => φ (cocycleBasis C' j : M'.val.obj (op (U' j))))
        (γ.val.naturality (homOfLE (inf_le_left : U' j ⊓ U' k ≤ U' j)).op)
    have hov : (M'.val.map (homOfLE (inf_le_right : U' j ⊓ U' k ≤ U' k)).op
        (cocycleBasis C' k : M'.val.obj (op (U' k))) : M'.val.obj (op (U' j ⊓ U' k))) =
      (toRingObj (V := U' j ⊓ U' k) (C'.g j k).1) •
        (M'.val.map (homOfLE (inf_le_left : U' j ⊓ U' k ≤ U' j)).op
          (cocycleBasis C' j : M'.val.obj (op (U' j))) : M'.val.obj (op (U' j ⊓ U' k))) :=
      cocycleBasis_overlap C' j k
    have hsm := (γ.val.app (op (U' j ⊓ U' k))).hom.map_smul
      (toRingObj (V := U' j ⊓ U' k) (C'.g j k).1)
      (M'.val.map (homOfLE (inf_le_left : U' j ⊓ U' k ≤ U' j)).op
        (cocycleBasis C' j : M'.val.obj (op (U' j))) : M'.val.obj (op (U' j ⊓ U' k)))
    exact h1.symm.trans ((congrArg (γ.val.app (op (U' j ⊓ U' k))) hov).trans
      (hsm.trans (congrArg _ h2)))
  refine ⟨cocycle_build_hom hU C N nk hnk, ?_⟩
  apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro V'
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro s'0
  let s' : CocycleSec C' (unop V') := s'0
  refine cocycle_loc_eq hU N (V := f ⁻¹ᵁ unop V') fun k => ?_
  refine ((cocycle_glue_sec hU C N nk hnk (f ⁻¹ᵁ unop V')
    ((cocycleToPushforward f C').val.app V' s'0)).choose_spec k).trans ?_
  have hnat1 : γ.val.app (op (unop V' ⊓ U' k))
      (M'.val.map (homOfLE (inf_le_left : unop V' ⊓ U' k ≤ unop V')).op s'0) =
    N.val.map (homOfLE (inf_le_left : f ⁻¹ᵁ unop V' ⊓ U k ≤ f ⁻¹ᵁ unop V')).op (γ.val.app V' s'0) :=
    congrArg (fun φ => φ s'0)
      (γ.val.naturality (homOfLE (inf_le_left : unop V' ⊓ U' k ≤ unop V')).op)
  have hnat2 : γ.val.app (op (unop V' ⊓ U' k))
      (M'.val.map (homOfLE (inf_le_right : unop V' ⊓ U' k ≤ U' k)).op
        (cocycleBasis C' k : M'.val.obj (op (U' k)))) =
    N.val.map (homOfLE (inf_le_right : f ⁻¹ᵁ unop V' ⊓ U k ≤ U k)).op (nk k) :=
    congrArg (fun φ => φ (cocycleBasis C' k : M'.val.obj (op (U' k))))
      (γ.val.naturality (homOfLE (inf_le_right : unop V' ⊓ U' k ≤ U' k)).op)
  have hsr : (M'.val.map (homOfLE (inf_le_left : unop V' ⊓ U' k ≤ unop V')).op s'0 :
      M'.val.obj (op (unop V' ⊓ U' k))) =
    (toRingObj (V := unop V' ⊓ U' k) (s'.val k)) •
      (M'.val.map (homOfLE (inf_le_right : unop V' ⊓ U' k ≤ U' k)).op
        (cocycleBasis C' k : M'.val.obj (op (U' k))) : M'.val.obj (op (unop V' ⊓ U' k))) :=
    cocycleSec_restrict_eq_smul C' (unop V') k s'
  have hsm := (γ.val.app (op (unop V' ⊓ U' k))).hom.map_smul
    (toRingObj (V := unop V' ⊓ U' k) (s'.val k))
    (M'.val.map (homOfLE (inf_le_right : unop V' ⊓ U' k ≤ U' k)).op
      (cocycleBasis C' k : M'.val.obj (op (U' k))) : M'.val.obj (op (unop V' ⊓ U' k)))
  symm
  exact hnat1.symm.trans ((congrArg (γ.val.app (op (unop V' ⊓ U' k))) hsr).trans
    (hsm.trans (congrArg _ hnat2)))

private noncomputable def cocyclePullbackIso {X X' : Scheme.{u}} (f : X ⟶ X')
    {ι : Type} {U' : ι → X'.Opens} (hU' : ⨆ i, U' i = ⊤) (C' : CocycleData U') :
    (Scheme.Modules.pullback f).obj (cocycleModule C') ≅ cocycleModule (C'.comap f) := by
  let U : ι → X.Opens := fun i => f ⁻¹ᵁ U' i
  have hU : ⨆ i, U i = ⊤ := by
    apply top_unique; intro x _
    have hx : f.base x ∈ ⨆ i, U' i := hU'.symm ▸ trivial
    rcases TopologicalSpace.Opens.mem_iSup.mp hx with ⟨i, hi⟩
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩
  let C := C'.comap f
  let M' := cocycleModule C'
  let M := cocycleModule C
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  let η₀ : M' ⟶ (Scheme.Modules.pushforward f).obj M := cocycleToPushforward f C'
  let ψ : (Scheme.Modules.pullback f).obj M' ⟶ M := (adj.homEquiv M' M).symm η₀
  have hbij : ∀ N : X.Modules, Function.Bijective (fun β : M ⟶ N => ψ ≫ β) := by
    intro N
    have hcomp : ∀ β : M ⟶ N,
        adj.homEquiv M' N (ψ ≫ β) = η₀ ≫ (Scheme.Modules.pushforward f).map β := fun β => by
      rw [Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc]
      congr 1
      exact (Adjunction.homEquiv_unit adj M' M ψ).symm.trans
        ((adj.homEquiv M' M).apply_symm_apply η₀)
    have hinj : Function.Injective
        (fun β : M ⟶ N => η₀ ≫ (Scheme.Modules.pushforward f).map β) := by
      intro β1 β2 h12
      let Nsh : TopCat.Sheaf AddCommGrpCat X := ⟨N.val.presheaf, N.isSheaf⟩
      apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro V
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro s0
      let s : CocycleSec C (unop V) := s0
      have hsupV : (⨆ k, unop V ⊓ U k) = unop V := by
        apply le_antisymm (iSup_le fun _ => inf_le_left)
        intro x hx; have hxu : x ∈ ⨆ k, U k := hU.symm ▸ trivial
        rcases TopologicalSpace.Opens.mem_iSup.mp hxu with ⟨k, hk⟩
        exact TopologicalSpace.Opens.mem_iSup.mpr ⟨k, hx, hk⟩
      refine TopCat.Sheaf.eq_of_locally_eq' Nsh (fun k => unop V ⊓ U k) (unop V)
        (fun _ => homOfLE inf_le_left) (le_of_eq hsupV.symm) _ _ fun k => ?_
      have hek : β1.val.app (op (U k)) (cocycleBasis C k : M.val.obj (op (U k))) =
          β2.val.app (op (U k)) (cocycleBasis C k : M.val.obj (op (U k))) := by
        have h12k := congrArg (fun γ : M' ⟶ (Scheme.Modules.pushforward f).obj N =>
          γ.val.app (op (U' k)) (cocycleBasis C' k : M'.val.obj (op (U' k)))) h12
        have hη : (η₀.val.app (op (U' k))) (cocycleBasis C' k : M'.val.obj (op (U' k))) =
            (cocycleBasis C k : M.val.obj (op (U k))) :=
          CocycleSec.ext fun i => hom_nat_apply f _ (C'.g i k).1
        change β1.val.app (op (U k)) (η₀.val.app (op (U' k)) _) =
          β2.val.app (op (U k)) (η₀.val.app (op (U' k)) _) at h12k
        rwa [hη] at h12k
      have hside : ∀ β : M ⟶ N,
          N.val.map (homOfLE (inf_le_left : unop V ⊓ U k ≤ unop V)).op (β.val.app V s0) =
            (toRingObj (V := unop V ⊓ U k) (s.val k)) •
              N.val.map (homOfLE (inf_le_right : unop V ⊓ U k ≤ U k)).op
                (β.val.app (op (U k)) (cocycleBasis C k : M.val.obj (op (U k)))) := fun β => by
        have hn1 : β.val.app (op (unop V ⊓ U k)) (M.val.map (homOfLE inf_le_left).op s0) =
          N.val.map (homOfLE inf_le_left).op (β.val.app V s0) :=
          congrArg (fun φ => φ s0)
            (β.val.naturality (homOfLE (inf_le_left : unop V ⊓ U k ≤ unop V)).op)
        have hn2 : β.val.app (op (unop V ⊓ U k))
            (M.val.map (homOfLE inf_le_right).op (cocycleBasis C k : M.val.obj (op (U k)))) =
          N.val.map (homOfLE inf_le_right).op
            (β.val.app (op (U k)) (cocycleBasis C k : M.val.obj (op (U k)))) :=
          congrArg (fun φ => φ (cocycleBasis C k : M.val.obj (op (U k))))
            (β.val.naturality (homOfLE (inf_le_right : unop V ⊓ U k ≤ U k)).op)
        have hsr : (M.val.map (homOfLE (inf_le_left : unop V ⊓ U k ≤ unop V)).op s0 :
            M.val.obj (op (unop V ⊓ U k))) =
          (toRingObj (V := unop V ⊓ U k) (s.val k)) •
            (M.val.map (homOfLE (inf_le_right : unop V ⊓ U k ≤ U k)).op
              (cocycleBasis C k : M.val.obj (op (U k))) : M.val.obj (op (unop V ⊓ U k))) :=
          cocycleSec_restrict_eq_smul C (unop V) k s
        exact hn1.symm.trans ((congrArg (β.val.app (op (unop V ⊓ U k))) hsr).trans
          (((β.val.app (op (unop V ⊓ U k))).hom.map_smul _ _).trans (congrArg _ hn2)))
      exact (hside β1).trans ((congrArg _ (congrArg _ hek)).trans (hside β2).symm)
    refine ⟨fun a b hab => hinj ((hcomp a).symm.trans ((congrArg _ hab).trans (hcomp b))), fun γ => ?_⟩
    rcases cocycle_push_surj f hU C' N (adj.homEquiv M' N γ) with ⟨β, hβ⟩
    exact ⟨β, (adj.homEquiv M' N).injective ((hcomp β).trans hβ)⟩
  haveI : IsIso ψ := by
    rcases (hbij ((Scheme.Modules.pullback f).obj M')).2 (𝟙 _) with ⟨φ, hφ⟩
    exact ⟨⟨φ, hφ, (hbij M).1 (by dsimp only at hφ ⊢; rw [← Category.assoc, hφ, Category.id_comp, Category.comp_id])⟩⟩
  exact asIso ψ

private lemma restrictGlobalSection_cocyclePullbackIso {X X' : Scheme.{u}} (f : X ⟶ X')
    {ι : Type} {U' : ι → X'.Opens} (hU' : ⨆ i, U' i = ⊤) (C' : CocycleData U')
    (s' : (cocycleModule C').val.obj (op ⊤)) (i : ι) :
    (restrictGlobalSection f (cocyclePullbackIso f hU' C') s' :
      CocycleSec (C'.comap f) ⊤).val i =
    f.app (⊤ ⊓ U' i) ((s' : CocycleSec C' ⊤).val i) := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  have hunit : adj.unit.app (cocycleModule C') ≫
      (Scheme.Modules.pushforward f).map (cocyclePullbackIso f hU' C').hom =
      cocycleToPushforward f C' := by
    exact (Adjunction.homEquiv_unit adj _ _ _).symm.trans
      ((adj.homEquiv _ _).apply_symm_apply _)
  unfold restrictGlobalSection
  rw [hunit]
  change (cocycleResFun (C'.comap f) (le_top : f ⁻¹ᵁ ⊤ ≤ ⊤)
    ((cocycleToPushforward f C').val.app (op ⊤) s')).val i = _
  dsimp only [cocycleResFun, cocycleToPushforward]
  exact ymap_id _ _

/-- Every endomorphism of `cocycleModule C` is multiplication by a unique global section `c`. -/
private lemma cocycleModule_end_eq_smul {Y : Scheme.{u}} {ι : Type} {U : ι → Y.Opens}
    (hU : ⨆ i, U i = ⊤) (C : CocycleData U) (α : cocycleModule C ⟶ cocycleModule C) :
    ∃ c : Γ(Y, ⊤),
      (∀ k : ι, Y.presheaf.map (homOfLE (le_inf le_rfl le_rfl)).op
        ((α.val.app (op (U k)) (cocycleBasis C k : (cocycleModule C).val.obj (op (U k))) :
          CocycleSec C (U k)).val k) = Y.presheaf.map (homOfLE le_top).op c) ∧
      (∀ (s : (cocycleModule C).val.obj (op ⊤)) (k : ι),
        ((α.val.app (op ⊤) s : CocycleSec C ⊤).val k) =
          Y.presheaf.map (homOfLE le_top).op c * (s : CocycleSec C ⊤).val k) := by
  let M := cocycleModule C
  let ck : ∀ k : ι, Γ(Y, U k) := fun k =>
    Y.presheaf.map (homOfLE (le_inf le_rfl le_rfl)).op
      ((α.val.app (op (U k)) (cocycleBasis C k : M.val.obj (op (U k))) : CocycleSec C (U k)).val k)
  have hcomp : TopCat.Presheaf.IsCompatible Y.presheaf U ck := by
    intro j k
    have hnj : α.val.app (op (U j ⊓ U k))
        (M.val.map (homOfLE inf_le_left).op (cocycleBasis C j : M.val.obj (op (U j)))) =
      M.val.map (homOfLE inf_le_left).op
        (α.val.app (op (U j)) (cocycleBasis C j : M.val.obj (op (U j)))) :=
      congrArg (fun φ => φ (cocycleBasis C j : M.val.obj (op (U j))))
        (α.val.naturality (homOfLE (inf_le_left : U j ⊓ U k ≤ U j)).op)
    have hnk : α.val.app (op (U j ⊓ U k))
        (M.val.map (homOfLE inf_le_right).op (cocycleBasis C k : M.val.obj (op (U k)))) =
      M.val.map (homOfLE inf_le_right).op
        (α.val.app (op (U k)) (cocycleBasis C k : M.val.obj (op (U k)))) :=
      congrArg (fun φ => φ (cocycleBasis C k : M.val.obj (op (U k))))
        (α.val.naturality (homOfLE (inf_le_right : U j ⊓ U k ≤ U k)).op)
    have hov : (M.val.map (homOfLE (inf_le_right : U j ⊓ U k ≤ U k)).op
        (cocycleBasis C k : M.val.obj (op (U k))) : M.val.obj (op (U j ⊓ U k))) =
      (toRingObj (V := U j ⊓ U k) (C.g j k).1) •
        (M.val.map (homOfLE (inf_le_left : U j ⊓ U k ≤ U j)).op
          (cocycleBasis C j : M.val.obj (op (U j))) : M.val.obj (op (U j ⊓ U k))) :=
      cocycleBasis_overlap C j k
    have hnk' : (toRingObj (V := U j ⊓ U k) (C.g j k).1) •
        (M.val.map (homOfLE inf_le_left).op
          (α.val.app (op (U j)) (cocycleBasis C j : M.val.obj (op (U j)))) :
          M.val.obj (op (U j ⊓ U k))) =
      M.val.map (homOfLE inf_le_right).op
        (α.val.app (op (U k)) (cocycleBasis C k : M.val.obj (op (U k)))) :=
      (congrArg _ hnj.symm).trans
        (((α.val.app (op (U j ⊓ U k))).hom.map_smul _ _).symm.trans
          ((congrArg (α.val.app (op (U j ⊓ U k))) hov.symm).trans hnk))
    have h1 := congrArg (fun z : CocycleSec C (U j ⊓ U k) =>
      Y.presheaf.map (homOfLE (le_inf le_rfl inf_le_left)).op (z.val j)) hnk'
    change Y.presheaf.map _ (Y.presheaf.map _ (C.g j k).1 * Y.presheaf.map _ _) =
      Y.presheaf.map _ (Y.presheaf.map _ _) at h1
    rw [map_mul, ymap_comp, ymap_id, ymap_comp, ymap_comp] at h1
    have hpk := congrArg (Y.presheaf.map (homOfLE
      (show U j ⊓ U k ≤ U k ⊓ (U j ⊓ U k) from le_inf inf_le_right le_rfl)).op)
      ((α.val.app (op (U k)) (cocycleBasis C k : M.val.obj (op (U k))) :
        CocycleSec C (U k)).prop j k)
    rw [map_mul, ymap_comp, ymap_comp, ymap_id, ymap_comp] at hpk
    have h3 : (C.g j k).1 * Y.presheaf.map (homOfLE inf_le_left).op (ck j) =
        (C.g j k).1 * Y.presheaf.map (homOfLE inf_le_right).op (ck k) := by
      dsimp only [ck]
      rw [ymap_comp, ymap_comp]
      exact h1.trans hpk
    exact (C.g j k).mul_right_inj.mp h3
  rcases Y.sheaf.existsUnique_gluing U ck hcomp with ⟨c0, hc0, _⟩
  let c : Γ(Y, ⊤) := Y.presheaf.map (homOfLE (le_of_eq hU.symm)).op (c0 : Γ(Y, ⨆ i, U i))
  have hck : ∀ k : ι, Y.presheaf.map (homOfLE (le_top : U k ≤ ⊤)).op c = ck k := fun k =>
    (ymap_comp _ _ (c0 : Γ(Y, ⨆ i, U i))).trans (hc0 k)
  refine ⟨c, fun k => (hck k).symm, fun s k => ?_⟩
  have hn1 : α.val.app (op (⊤ ⊓ U k)) (M.val.map (homOfLE inf_le_left).op s) =
      M.val.map (homOfLE inf_le_left).op (α.val.app (op ⊤) s) :=
    congrArg (fun φ => φ s) (α.val.naturality (homOfLE (inf_le_left : ⊤ ⊓ U k ≤ ⊤)).op)
  have hn2 : α.val.app (op (⊤ ⊓ U k))
      (M.val.map (homOfLE inf_le_right).op (cocycleBasis C k : M.val.obj (op (U k)))) =
      M.val.map (homOfLE inf_le_right).op
        (α.val.app (op (U k)) (cocycleBasis C k : M.val.obj (op (U k)))) :=
    congrArg (fun φ => φ (cocycleBasis C k : M.val.obj (op (U k))))
      (α.val.naturality (homOfLE (inf_le_right : ⊤ ⊓ U k ≤ U k)).op)
  let s0 : CocycleSec C ⊤ := s
  have hsr : (M.val.map (homOfLE (inf_le_left : ⊤ ⊓ U k ≤ ⊤)).op s :
      M.val.obj (op (⊤ ⊓ U k))) =
      (toRingObj (V := ⊤ ⊓ U k) (s0.val k)) •
        (M.val.map (homOfLE (inf_le_right : ⊤ ⊓ U k ≤ U k)).op
          (cocycleBasis C k : M.val.obj (op (U k))) : M.val.obj (op (⊤ ⊓ U k))) :=
    cocycleSec_restrict_eq_smul C ⊤ k s0
  have hn1' : (toRingObj (V := ⊤ ⊓ U k) (s0.val k)) •
      (M.val.map (homOfLE inf_le_right).op
        (α.val.app (op (U k)) (cocycleBasis C k : M.val.obj (op (U k)))) :
        M.val.obj (op (⊤ ⊓ U k))) =
      M.val.map (homOfLE inf_le_left).op (α.val.app (op ⊤) s) :=
    (congrArg _ hn2.symm).trans
      (((α.val.app (op (⊤ ⊓ U k))).hom.map_smul _ _).symm.trans
        ((congrArg (α.val.app (op (⊤ ⊓ U k))) hsr.symm).trans hn1))
  have hval := congrArg (fun z : CocycleSec C (⊤ ⊓ U k) =>
    Y.presheaf.map (homOfLE (le_inf le_rfl inf_le_right)).op (z.val k)) hn1'.symm
  change Y.presheaf.map _ (Y.presheaf.map _ ((α.val.app (op ⊤) s : CocycleSec C ⊤).val k)) =
    Y.presheaf.map _ (Y.presheaf.map _ ((s : CocycleSec C ⊤).val k) * Y.presheaf.map _ _) at hval
  rw [map_mul, ymap_comp, ymap_id, ymap_comp, ymap_id, ymap_comp] at hval
  have hck' : Y.presheaf.map (homOfLE (inf_le_right : ⊤ ⊓ U k ≤ U k)).op (ck k) =
      Y.presheaf.map (homOfLE (le_top : ⊤ ⊓ U k ≤ ⊤)).op c := by
    rw [← hck k, ymap_comp]
  have hck'' : Y.presheaf.map (homOfLE (inf_le_right : ⊤ ⊓ U k ≤ U k)).op (ck k) =
      Y.presheaf.map (homOfLE (le_inf inf_le_right inf_le_right)).op
        ((α.val.app (op (U k)) (cocycleBasis C k : M.val.obj (op (U k))) :
          CocycleSec C (U k)).val k) := by
    dsimp only [ck]; rw [ymap_comp]
  exact hval.trans (by rw [← hck'', hck', mul_comm])

private lemma cocycleModule_aut_eq_unit_smul {Y : Scheme.{u}} {ι : Type} {U : ι → Y.Opens}
    (hU : ⨆ i, U i = ⊤) (C : CocycleData U) (α : cocycleModule C ≅ cocycleModule C) :
    ∃ c : (Γ(Y, ⊤))ˣ, ∀ (s : (cocycleModule C).val.obj (op ⊤)) (k : ι),
      ((α.hom.val.app (op ⊤) s : CocycleSec C ⊤).val k) =
        Y.presheaf.map (homOfLE le_top).op c.1 * (s : CocycleSec C ⊤).val k := by
  let M := cocycleModule C
  rcases cocycleModule_end_eq_smul hU C α.hom with ⟨c, hcb, hcs⟩
  rcases cocycleModule_end_eq_smul hU C α.inv with ⟨d, hdb, _⟩
  have hcd : d * c = 1 := by
    refine TopCat.Sheaf.eq_of_locally_eq' Y.sheaf U ⊤ (fun _ => homOfLE le_top)
      (le_of_eq hU.symm) (d * c) 1 fun k => ?_
    let ek : M.val.obj (op (U k)) := cocycleBasis C k
    have hae : α.hom.val.app (op (U k)) ek =
        (toRingObj (V := U k) (Y.presheaf.map (homOfLE le_top).op c)) • ek := by
      refine CocycleSec.ext fun i => ?_
      have hp := congrArg (Y.presheaf.map (homOfLE
        (show U k ⊓ U i ≤ U k ⊓ (U i ⊓ U k) from
          le_inf inf_le_left (le_inf inf_le_right inf_le_left))).op)
        ((α.hom.val.app (op (U k)) ek : CocycleSec C (U k)).prop i k)
      rw [map_mul, ymap_comp, ymap_id, ymap_comp, ymap_comp] at hp
      have hcb' := congrArg (Y.presheaf.map (homOfLE (inf_le_left : U k ⊓ U i ≤ U k)).op) (hcb k)
      rw [ymap_comp, ymap_comp] at hcb'
      change ((α.hom.val.app (op (U k)) ek : CocycleSec C (U k)).val i) =
        Y.presheaf.map _ (Y.presheaf.map _ c) * Y.presheaf.map _ (C.g i k).1
      rw [hp, hcb', ymap_comp, mul_comm]
    have hid : α.inv.val.app (op (U k)) (α.hom.val.app (op (U k)) ek) = ek :=
      congrArg (fun φ => φ ek) (congrArg (fun γ : M ⟶ M => γ.val.app (op (U k))) α.hom_inv_id)
    rw [hae, (α.inv.val.app (op (U k))).hom.map_smul] at hid
    have hval := congrArg (fun z : CocycleSec C (U k) =>
      Y.presheaf.map (homOfLE (le_inf le_rfl le_rfl)).op (z.val k)) hid
    change Y.presheaf.map _ (Y.presheaf.map _ (Y.presheaf.map _ c) * _) =
      Y.presheaf.map _ (Y.presheaf.map _ (C.g k k).1) at hval
    rw [map_mul, ymap_comp, ymap_id, hdb k, C.diag k, map_one, map_one] at hval
    change Y.presheaf.map (homOfLE le_top).op (d * c) = Y.presheaf.map (homOfLE le_top).op 1
    rw [map_mul, map_one, mul_comm, hval]
  exact ⟨⟨c, d, by rwa [mul_comm], hcd⟩, hcs⟩

private lemma restrictGlobalSection_any_iso {X X' : Scheme.{u}} (f : X ⟶ X')
    {ι : Type} {U' : ι → X'.Opens} (hU' : ⨆ i, U' i = ⊤) (C' : CocycleData U')
    (φ : (Scheme.Modules.pullback f).obj (cocycleModule C') ≅ cocycleModule (C'.comap f)) :
    ∃ c : (Γ(X, ⊤))ˣ, ∀ (s' : (cocycleModule C').val.obj (op ⊤)) (k : ι),
      f.app (⊤ ⊓ U' k) ((s' : CocycleSec C' ⊤).val k) =
        X.presheaf.map (homOfLE le_top).op c.1 *
          (restrictGlobalSection f φ s' : CocycleSec (C'.comap f) ⊤).val k := by
  let φ₀ := cocyclePullbackIso f hU' C'
  have hU : ⨆ i, f ⁻¹ᵁ U' i = ⊤ := by
    apply top_unique; intro x _
    have hx : f.base x ∈ ⨆ i, U' i := hU'.symm ▸ trivial
    rcases TopologicalSpace.Opens.mem_iSup.mp hx with ⟨i, hi⟩
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩
  let α : cocycleModule (C'.comap f) ≅ cocycleModule (C'.comap f) := φ.symm ≪≫ φ₀
  rcases cocycleModule_aut_eq_unit_smul hU (C'.comap f) α with ⟨c, hc⟩
  refine ⟨c, fun s' k => ?_⟩
  refine (restrictGlobalSection_cocyclePullbackIso f hU' C' s' k).symm.trans
    (Eq.trans ?_ (hc (restrictGlobalSection f φ s') k))
  have hsec : restrictGlobalSection f φ₀ s' =
      α.hom.val.app (op ⊤) (restrictGlobalSection f φ s') := by
    have hhom : φ₀.hom = φ.hom ≫ α.hom := by simp [α]
    unfold restrictGlobalSection
    rw [hhom, Functor.map_comp, ← Category.assoc]
    have hnat := congrArg (fun ψ => ψ
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (cocycleModule C') ≫
          (Scheme.Modules.pushforward f).map φ.hom).val.app (op ⊤) s'))
      (α.hom.val.naturality (homOfLE (le_top : f ⁻¹ᵁ ⊤ ≤ ⊤)).op)
    exact hnat.symm
  exact congrArg (fun z : (cocycleModule (C'.comap f)).val.obj (op ⊤) =>
    (z : CocycleSec (C'.comap f) ⊤).val k) hsec

end CocycleModule


section ProjAwayBridge

private noncomputable def awaySectionIso {A σ : Type u} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] (f : A) {m : ℕ}
    (hf : f ∈ 𝒜 m) (hm : 0 < m) :
    CommRingCat.of (HomogeneousLocalization.Away 𝒜 f) ≅ Γ(Proj 𝒜, Proj.basicOpen 𝒜 f) :=
  (Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away 𝒜 f))).symm ≪≫
    { hom := (Proj.basicOpenIsoSpec 𝒜 f hf hm).hom.appTop
      inv := (Proj.basicOpenIsoSpec 𝒜 f hf hm).inv.appTop
      hom_inv_id := by rw [← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop]
      inv_hom_id := by rw [← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop] } ≪≫
    (Proj.basicOpen 𝒜 f).topIso

private lemma awaySectionIso_hom {A σ : Type u} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] (f : A) {m : ℕ}
    (hf : f ∈ 𝒜 m) (hm : 0 < m) :
    (awaySectionIso 𝒜 f hf hm).hom = Proj.awayToSection 𝒜 f := by
  dsimp only [awaySectionIso, Iso.trans_hom, Iso.symm_hom]
  change (Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away 𝒜 f))).inv ≫
      ((Proj.basicOpen 𝒜 f).toSpecΓ ≫ Spec.map (Proj.awayToSection 𝒜 f)).appTop ≫
      (Proj.basicOpen 𝒜 f).topIso.hom = _
  rw [Scheme.Hom.comp_appTop, Category.assoc, Scheme.Opens.toSpecΓ_appTop, Category.assoc,
    Iso.inv_hom_id, Category.comp_id,
    Scheme.ΓSpecIso_naturality (Proj.awayToSection 𝒜 f), Iso.inv_hom_id_assoc]

private noncomputable def awaySectionEquiv {A σ : Type u} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] (f : A) {m : ℕ}
    (hf : f ∈ 𝒜 m) (hm : 0 < m) :
    HomogeneousLocalization.Away 𝒜 f ≃+* Γ(Proj 𝒜, Proj.basicOpen 𝒜 f) :=
  (awaySectionIso 𝒜 f hf hm).commRingCatIsoToRingEquiv

private lemma awaySectionEquiv_apply {A σ : Type u} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] (f : A) {m : ℕ}
    (hf : f ∈ 𝒜 m) (hm : 0 < m) (z : HomogeneousLocalization.Away 𝒜 f) :
    awaySectionEquiv 𝒜 f hf hm z = Proj.awayToSection 𝒜 f z := by
  change (awaySectionIso 𝒜 f hf hm).hom z = _; rw [awaySectionIso_hom]

private lemma awayToSection_res_eq {A σ : Type u} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] {f g : A}
    {U : (Proj 𝒜).Opens} (hUf : U ≤ Proj.basicOpen 𝒜 f) (hUg : U ≤ Proj.basicOpen 𝒜 g)
    (ndf : HomogeneousLocalization.NumDenSameDeg 𝒜 (Submonoid.powers f))
    (ndg : HomogeneousLocalization.NumDenSameDeg 𝒜 (Submonoid.powers g))
    (heq : (ndf.num : A) * (ndg.den : A) = (ndg.num : A) * (ndf.den : A)) :
    (Proj 𝒜).presheaf.map (homOfLE hUf).op
        ((Proj.awayToSection 𝒜 f) (HomogeneousLocalization.mk ndf)) =
      (Proj 𝒜).presheaf.map (homOfLE hUg).op
        ((Proj.awayToSection 𝒜 g) (HomogeneousLocalization.mk ndg)) := by
  apply Subtype.ext; funext x
  apply HomogeneousLocalization.val_injective
  have hl : ((((Proj 𝒜).presheaf.map (homOfLE hUf).op
      ((Proj.awayToSection 𝒜 f) (HomogeneousLocalization.mk ndf))).1 x)).val =
      Localization.mk (ndf.num : A)
        ⟨(ndf.den : A), Submonoid.powers_le.mpr (hUf x.2) ndf.den_mem⟩ := rfl
  have hr : ((((Proj 𝒜).presheaf.map (homOfLE hUg).op
      ((Proj.awayToSection 𝒜 g) (HomogeneousLocalization.mk ndg))).1 x)).val =
      Localization.mk (ndg.num : A)
        ⟨(ndg.den : A), Submonoid.powers_le.mpr (hUg x.2) ndg.den_mem⟩ := rfl
  rw [hl, hr, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp only [OneMemClass.coe_one, one_mul]; linear_combination heq⟩

private lemma projMap_app_awayToSection {A B σ τ : Type u} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    (φ : 𝒜 →+*ᵍ ℬ)
    (hφ : HomogeneousIdeal.irrelevant ℬ ≤ HomogeneousIdeal.map φ (HomogeneousIdeal.irrelevant 𝒜))
    (f : A) (z : HomogeneousLocalization.Away 𝒜 f) :
    (Proj.map φ hφ).app (Proj.basicOpen 𝒜 f) ((Proj.awayToSection 𝒜 f) z) =
      (Proj ℬ).presheaf.map (homOfLE (le_of_eq (Proj.map_preimage_basicOpen φ hφ f))).op
        ((Proj.awayToSection ℬ (φ f)) (HomogeneousLocalization.Away.map φ f z)) := by
  induction z using Quotient.inductionOn with
  | h nd =>
    have hmap : HomogeneousLocalization.Away.map φ f (HomogeneousLocalization.mk nd) =
        HomogeneousLocalization.mk
          { deg := nd.deg
            num := ⟨φ nd.num.1, φ.map_mem nd.num.2⟩
            den := ⟨φ nd.den.1, φ.map_mem nd.den.2⟩
            den_mem := by
              have hdm : (nd.den : A) ∈ Submonoid.powers f := nd.den_mem
              rcases hdm with ⟨e, he⟩
              exact ⟨e, by change φ f ^ e = φ nd.den.1; rw [← map_pow]; exact congrArg φ he⟩ } := by
      apply HomogeneousLocalization.val_injective
      change Localization.mk (φ nd.num.1) _ = Localization.mk (φ nd.num.1) _
      rfl
    rw [hmap]
    apply Subtype.ext; funext x
    apply HomogeneousLocalization.val_injective
    change Localization.mk (φ nd.num.1) _ = Localization.mk (φ nd.num.1) _
    rfl

private lemma opens_toSpecΓ_nat {X Y : Scheme.{u}} {U : X.Opens} {V : Y.Opens}
    (g : U.toScheme ⟶ V.toScheme) :
    g ≫ V.toSpecΓ =
      U.toSpecΓ ≫ Spec.map (V.topIso.inv ≫ g.appTop ≫ U.topIso.hom) := by
  dsimp only [Scheme.Opens.toSpecΓ]
  rw [← Category.assoc, Scheme.toSpecΓ_naturality]
  simp only [Category.assoc, ← Spec.map_comp, Iso.hom_inv_id, Category.comp_id]

private lemma basicOpen_comp_toSpecZero {A σ : Type u} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] (f : A) {m : ℕ}
    (hf : f ∈ 𝒜 m) (hm : 0 < m) :
    (Proj.basicOpen 𝒜 f).ι ≫ Proj.toSpecZero 𝒜 =
      (Proj.basicOpenIsoSpec 𝒜 f hf hm).hom ≫
        Spec.map (CommRingCat.ofHom
          (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers f))) := by
  have hone : Proj.basicOpen 𝒜 1 = ⊤ := ProjectiveSpectrum.basicOpen_one 𝒜
  have hle : Proj.basicOpen 𝒜 f ≤ Proj.basicOpen 𝒜 1 := hone.symm ▸ le_top
  have hfac : (Proj.basicOpen 𝒜 f).ι ≫ (Proj 𝒜).topIso.inv ≫
      ((Proj 𝒜).isoOfEq hone).inv = (Proj 𝒜).homOfLE hle := by
    rw [← cancel_mono (Proj.basicOpen 𝒜 1).ι]
    simp [Category.assoc]
  dsimp only [Proj.toSpecZero]
  have hfac' : ((Proj.basicOpen 𝒜 f).ι ≫ (Proj 𝒜).topIso.inv) ≫ ((Proj 𝒜).isoOfEq hone).inv = (Proj 𝒜).homOfLE hle := by simpa only [Category.assoc] using hfac
  rw [← Category.assoc, ← Category.assoc, hfac']
  change (Proj 𝒜).homOfLE hle ≫
      ((Proj.basicOpen 𝒜 1).toSpecΓ ≫ Spec.map (Proj.awayToSection 𝒜 1)) ≫ _ =
    ((Proj.basicOpen 𝒜 f).toSpecΓ ≫ Spec.map (Proj.awayToSection 𝒜 f)) ≫ _
  rw [← Category.assoc, ← Category.assoc, opens_toSpecΓ_nat]
  simp only [Category.assoc, ← Spec.map_comp]
  congr 2
  have hres : ((Proj.basicOpen 𝒜 1).topIso.inv ≫
      ((Proj 𝒜).homOfLE hle).appTop ≫ (Proj.basicOpen 𝒜 f).topIso.hom) =
      (Proj 𝒜).presheaf.map (homOfLE hle).op := by
    simp only [Scheme.Opens.topIso_inv, Scheme.Opens.topIso_hom, Scheme.Hom.appTop,
      Scheme.homOfLE_app]
    rfl
  rw [hres]
  ext x
  apply Subtype.ext; funext p
  apply HomogeneousLocalization.val_injective
  rfl

private lemma basicOpenIsoSpec_comp_projMap {A B σ τ : Type u} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    (φ : 𝒜 →+*ᵍ ℬ)
    (hφ : HomogeneousIdeal.irrelevant ℬ ≤ HomogeneousIdeal.map φ (HomogeneousIdeal.irrelevant 𝒜))
    (f : A) {m : ℕ} (hf : f ∈ 𝒜 m) (hm : 0 < m) :
    Proj.map φ hφ ∣_ Proj.basicOpen 𝒜 f =
      ((Proj ℬ).isoOfEq (Proj.map_preimage_basicOpen φ hφ f)).hom ≫
        (Proj.basicOpenIsoSpec ℬ (φ f) (φ.map_mem hf) hm).hom ≫
        Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map φ f)) ≫
        (Proj.basicOpenIsoSpec 𝒜 f hf hm).inv := by
  have heq : (Proj.map φ hφ ∣_ Proj.basicOpen 𝒜 f) ≫ (Proj.basicOpenIsoSpec 𝒜 f hf hm).hom =
      ((Proj ℬ).isoOfEq (Proj.map_preimage_basicOpen φ hφ f)).hom ≫
        (Proj.basicOpenIsoSpec ℬ (φ f) (φ.map_mem hf) hm).hom ≫
        Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map φ f)) := by
    change (Proj.map φ hφ ∣_ Proj.basicOpen 𝒜 f) ≫
        ((Proj.basicOpen 𝒜 f).toSpecΓ ≫ Spec.map (Proj.awayToSection 𝒜 f)) =
      ((Proj ℬ).isoOfEq (Proj.map_preimage_basicOpen φ hφ f)).hom ≫
        ((Proj.basicOpen ℬ (φ f)).toSpecΓ ≫ Spec.map (Proj.awayToSection ℬ (φ f))) ≫
        Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map φ f))
    rw [← Category.assoc, opens_toSpecΓ_nat]
    have hiso := opens_toSpecΓ_nat ((Proj ℬ).isoOfEq (Proj.map_preimage_basicOpen φ hφ f)).hom
    simp only [← Category.assoc]
    rw [hiso]
    simp only [Category.assoc, ← Spec.map_comp]
    congr 2
    have h1 : ((Proj.basicOpen 𝒜 f).topIso.inv ≫
        (Proj.map φ hφ ∣_ Proj.basicOpen 𝒜 f).appTop ≫
        (Proj.map φ hφ ⁻¹ᵁ Proj.basicOpen 𝒜 f).topIso.hom) =
        (Proj.map φ hφ).app (Proj.basicOpen 𝒜 f) := by
      rw [Scheme.Opens.topIso_inv, Scheme.Opens.topIso_hom, Scheme.Hom.appTop,
        morphismRestrict_app']
      exact (congrArg _ (Scheme.Hom.appLE_map _ _ _)).trans
        ((Scheme.Hom.map_appLE _ _ _).trans (@Scheme.Hom.app_eq_appLE _ _ _ _).symm)
    have h2 : ((Proj.basicOpen ℬ (φ f)).topIso.inv ≫
        ((Proj ℬ).isoOfEq (Proj.map_preimage_basicOpen φ hφ f)).hom.appTop ≫
        (Proj.map φ hφ ⁻¹ᵁ Proj.basicOpen 𝒜 f).topIso.hom) =
        (Proj ℬ).presheaf.map (homOfLE (le_of_eq (Proj.map_preimage_basicOpen φ hφ f))).op := by
      rw [Scheme.isoOfEq_hom]
      simp only [Scheme.Opens.topIso_inv, Scheme.Opens.topIso_hom, Scheme.Hom.appTop,
        Scheme.homOfLE_app]
      rfl
    rw [h1, h2]
    ext z
    exact projMap_app_awayToSection φ hφ f z
  rw [← Iso.eq_comp_inv] at heq
  simpa only [Category.assoc] using heq

end ProjAwayBridge

section SmoothAndFlat

private noncomputable def dehomVec (R : Type u) [CommRing R] : Fin 4 → Fin 4 → P3 R
  | 0 => ![1, X 0, X 1, X 2]
  | 1 => ![X 0, 1, X 1, X 2]
  | 2 => ![X 0, X 1, 1, X 2]
  | 3 => ![X 0, X 1, X 2, 1]

private noncomputable def dehomEval (R : Type u) [CommRing R] (i : Fin 4) : P4 R →ₐ[R] P3 R :=
  aeval (dehomVec R i)

private lemma dehomVec_self (R : Type u) [CommRing R] (i : Fin 4) : dehomVec R i i = 1 := by
  fin_cases i <;> rfl

private lemma dehomVec_succAbove (R : Type u) [CommRing R] (i : Fin 4) (m : Fin 3) :
    dehomVec R i (i.succAbove m) = X m := by
  fin_cases i <;> fin_cases m <;> rfl

private lemma dehomEval_map {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    (i : Fin 4) (p : P4 R) :
    MvPolynomial.map φ (dehomEval R i p) = dehomEval S i (MvPolynomial.map φ p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [dehomEval]
  | add a b ha hb => simp [map_add, ha, hb]
  | mul_X a r ha =>
    simp only [map_mul, map_X]; rw [ha]; congr 1
    fin_cases i <;> fin_cases r <;> simp [dehomEval, dehomVec]

private noncomputable def polyAwayToP3 (R : Type u) [CommRing R] (i : Fin 4) :
    letI := MvPolynomial.gradedAlgebra (σ := Fin 4) (R := R)
    HomogeneousLocalization.Away (homogeneousSubmodule (Fin 4) R) (X i) →+* P3 R :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin 4) (R := R)
  { toFun := Quotient.lift
      (fun nd => dehomEval R i nd.num.1)
      (fun a b hab => by
        change Localization.mk a.num.1 ⟨a.den.1, a.den_mem⟩ =
          Localization.mk b.num.1 ⟨b.den.1, b.den_mem⟩ at hab
        rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hab
        rcases hab with ⟨⟨c, hc⟩, hce⟩
        have hden : ∀ y : P4 R, y ∈ Submonoid.powers (X i : P4 R) → dehomEval R i y = 1 := by
          rintro _ ⟨n, rfl⟩
          rw [map_pow, dehomEval, aeval_X, dehomVec_self, one_pow]
        have h := congrArg (dehomEval R i) hce
        simp only [map_mul, hden c hc, hden a.den.1 a.den_mem,
          hden b.den.1 b.den_mem, one_mul] at h
        exact h)
    map_one' := by
      change dehomEval R i 1 = 1; exact map_one _
    map_mul' := fun x y => by
      induction x using Quotient.inductionOn with | h a =>
      induction y using Quotient.inductionOn with | h b =>
      exact map_mul (dehomEval R i) a.num.1 b.num.1
    map_zero' := by
      change dehomEval R i 0 = 0; exact map_zero _
    map_add' := fun x y => by
      induction x using Quotient.inductionOn with | h a =>
      induction y using Quotient.inductionOn with | h b =>
      have hden : ∀ y : P4 R, y ∈ Submonoid.powers (X i : P4 R) → dehomEval R i y = 1 := by
        rintro _ ⟨n, rfl⟩; rw [map_pow, dehomEval, aeval_X, dehomVec_self, one_pow]
      have hadd : dehomEval R i (a.den.1 * b.num.1 + b.den.1 * a.num.1) =
          dehomEval R i a.num.1 + dehomEval R i b.num.1 := by
        rw [map_add, map_mul, map_mul, hden a.den.1 a.den_mem, hden b.den.1 b.den_mem,
          one_mul, one_mul, add_comm]
      exact hadd
 }

private noncomputable def p3ToPolyAway (R : Type u) [CommRing R] (i : Fin 4) :
    letI := MvPolynomial.gradedAlgebra (σ := Fin 4) (R := R)
    P3 R →+* HomogeneousLocalization.Away (homogeneousSubmodule (Fin 4) R) (X i) :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin 4) (R := R)
  eval₂Hom ((HomogeneousLocalization.fromZeroRingHom (homogeneousSubmodule (Fin 4) R)
      (Submonoid.powers (X i))).comp (algebraMap R (homogeneousSubmodule (Fin 4) R 0)))
    fun m : Fin 3 =>
      HomogeneousLocalization.mk
        { deg := 1
          num := ⟨X (i.succAbove m), isHomogeneous_X R _⟩
          den := ⟨X i, isHomogeneous_X R i⟩
          den_mem := ⟨1, pow_one _⟩ }

private lemma homog_rehomog {R : Type u} [CommRing R] (i : Fin 4) {d : ℕ} {p : P4 R}
    (hp : p.IsHomogeneous d) :
    letI := MvPolynomial.gradedAlgebra (σ := Fin 4) (R := R)
    p3ToPolyAway R i (dehomEval R i p) =
      HomogeneousLocalization.mk
        ({ deg := d
           num := ⟨p, hp⟩
           den := ⟨(X i) ^ d, by simpa using (isHomogeneous_X R i).pow d⟩
           den_mem := ⟨d, rfl⟩ } :
          HomogeneousLocalization.NumDenSameDeg (homogeneousSubmodule (Fin 4) R)
            (Submonoid.powers (X i))) := by
  classical
  let _ := MvPolynomial.gradedAlgebra (σ := Fin 4) (R := R)
  let mkd : ∀ (q : P4 R), q.IsHomogeneous d →
      HomogeneousLocalization.Away (homogeneousSubmodule (Fin 4) R) (X i) :=
    fun q hq => HomogeneousLocalization.mk
      ({ deg := d
         num := ⟨q, hq⟩
         den := ⟨(X i) ^ d, by simpa using (isHomogeneous_X R i).pow d⟩
         den_mem := ⟨d, rfl⟩ } :
        HomogeneousLocalization.NumDenSameDeg (homogeneousSubmodule (Fin 4) R)
          (Submonoid.powers (X i)))
  have hadd : ∀ (a b : P4 R) (ha : a.IsHomogeneous d) (hb : b.IsHomogeneous d),
      mkd (a + b) (ha.add hb) = mkd a ha + mkd b hb := fun a b ha hb => by
    apply HomogeneousLocalization.val_injective
    simp only [mkd, HomogeneousLocalization.val_add, HomogeneousLocalization.val_mk,
      Localization.add_mk_self]
  have hsum : ∀ (S : Finset (Fin 4 →₀ ℕ)) (hs : ∀ s ∈ S, (monomial s (coeff s p)).IsHomogeneous d),
      p3ToPolyAway R i (dehomEval R i (∑ s ∈ S, monomial s (coeff s p))) =
        mkd (∑ s ∈ S, monomial s (coeff s p)) (IsHomogeneous.sum _ _ _ hs) := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · intro _
      simp only [Finset.sum_empty, map_zero]
      apply HomogeneousLocalization.val_injective
      simp [mkd, HomogeneousLocalization.val_zero, HomogeneousLocalization.val_mk,
        Localization.mk_zero]
    · intro s T hsT ih hs
      simp only [Finset.sum_insert hsT, map_add]
      rw [hadd _ _ (hs s (Finset.mem_insert_self s T))
        (IsHomogeneous.sum _ _ _ fun t ht => hs t (Finset.mem_insert_of_mem ht)),
        ih (fun t ht => hs t (Finset.mem_insert_of_mem ht))]
      congr 1
      by_cases hc : coeff s p = 0
      · have hm0 : monomial s (coeff s p) = 0 := by rw [hc, monomial_zero]
        simp only [hm0, map_zero]
        apply HomogeneousLocalization.val_injective
        simp [mkd, Localization.mk_zero]
      · have hsd : ∑ r : Fin 4, s r = d := by
          have h1 := hp hc
          simp only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] at h1
          rwa [Finset.sum_subset (Finset.subset_univ _) (fun r _ hr => by simpa using hr)] at h1
        rw [Fin.sum_univ_succAbove _ i] at hsd
        simp only [dehomEval, aeval_monomial, map_mul, algebraMap_eq]
        rw [Finsupp.prod_of_support_subset s (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
          Fin.prod_univ_succAbove _ i, dehomVec_self, one_pow, one_mul, map_prod]
        simp only [map_pow, dehomVec_succAbove, p3ToPolyAway, eval₂Hom_X', eval₂Hom_C]
        apply HomogeneousLocalization.val_injective
        have hval_pow : ∀ (m : Fin 3) (n : ℕ),
            ((HomogeneousLocalization.mk
              { deg := 1
                num := ⟨X (i.succAbove m), isHomogeneous_X R _⟩
                den := ⟨X i, isHomogeneous_X R i⟩
                den_mem := ⟨1, pow_one _⟩ } :
              HomogeneousLocalization.Away (homogeneousSubmodule (Fin 4) R) (X i)) ^ n).val =
            Localization.mk ((X (i.succAbove m) : P4 R) ^ n)
              (⟨(X i) ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers (X i : P4 R)) := fun m n => by
          induction n with
          | zero => rw [pow_zero, pow_zero, HomogeneousLocalization.val_one]; exact (Localization.mk_one).symm
          | succ n ihn =>
            rw [pow_succ, HomogeneousLocalization.val_mul, ihn]
            change Localization.mk _ _ * Localization.mk (X (i.succAbove m)) (⟨X i, ⟨1, pow_one _⟩⟩ : Submonoid.powers (X i : P4 R)) = _
            rw [Localization.mk_mul, pow_succ]; rfl
        have hval_prod : ∀ (U : Finset (Fin 3)),
            (∏ m ∈ U, (HomogeneousLocalization.mk
              { deg := 1
                num := ⟨X (i.succAbove m), isHomogeneous_X R _⟩
                den := ⟨X i, isHomogeneous_X R i⟩
                den_mem := ⟨1, pow_one _⟩ } :
              HomogeneousLocalization.Away (homogeneousSubmodule (Fin 4) R) (X i)) ^
              s (i.succAbove m)).val =
            Localization.mk (∏ m ∈ U, (X (i.succAbove m) : P4 R) ^ s (i.succAbove m))
              (⟨(X i) ^ (∑ m ∈ U, s (i.succAbove m)), ⟨_, rfl⟩⟩ : Submonoid.powers (X i : P4 R)) := fun U => by
          refine Finset.induction_on U ?_ ?_
          · rw [Finset.prod_empty, Finset.prod_empty, Finset.sum_empty, HomogeneousLocalization.val_one]; exact (Localization.mk_one).symm
          · intro m V hmV ihV
            rw [Finset.prod_insert hmV, HomogeneousLocalization.val_mul, hval_pow, ihV,
              Localization.mk_mul, Finset.prod_insert hmV]
            congr 1; apply Subtype.ext; change X i ^ s (i.succAbove m) * X i ^ _ = X i ^ _; rw [Finset.sum_insert hmV, pow_add]
        rw [HomogeneousLocalization.val_mul, hval_prod, HomogeneousLocalization.val_mk]
        have halg : (HomogeneousLocalization.fromZeroRingHom (homogeneousSubmodule (Fin 4) R)
            (Submonoid.powers (X i))
            (algebraMap R (homogeneousSubmodule (Fin 4) R 0) (coeff s p))).val =
            Localization.mk (C (coeff s p)) 1 := by
          have hc0 : (algebraMap R (homogeneousSubmodule (Fin 4) R 0) (coeff s p)).1 =
              C (coeff s p) := by
            rw [Algebra.algebraMap_eq_smul_one, SetLike.val_smul]
            change coeff s p • (1 : P4 R) = C (coeff s p)
            rw [Algebra.smul_def, mul_one, algebraMap_eq]
          change Localization.mk (algebraMap R (homogeneousSubmodule (Fin 4) R 0) (coeff s p)).1
              1 = Localization.mk (C (coeff s p)) 1
          rw [hc0]
        dsimp only [Function.comp_apply, RingHom.coe_comp]; rw [halg, Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        refine ⟨1, ?_⟩
        simp only [OneMemClass.coe_one, one_mul, ← hsd, pow_add]
        rw [monomial_eq, Finsupp.prod_of_support_subset s (Finset.subset_univ _) _
          (fun _ _ => pow_zero _), Fin.prod_univ_succAbove _ i]
        ring
  have h1 := hsum p.support fun s hs => by
    intro s' hs'
    rw [coeff_monomial] at hs'
    split_ifs at hs' with h
    · subst h; exact hp (mem_support_iff.mp hs)
    · exact (hs' rfl).elim
  have hps : ∑ s ∈ p.support, monomial s (coeff s p) = p := p.as_sum.symm
  simpa only [hps] using h1

private noncomputable def polyAwayRingEquiv (R : Type u) [CommRing R] (i : Fin 4) :
    letI := MvPolynomial.gradedAlgebra (σ := Fin 4) (R := R)
    HomogeneousLocalization.Away (homogeneousSubmodule (Fin 4) R) (X i) ≃+* P3 R :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin 4) (R := R)
  RingEquiv.ofRingHom (polyAwayToP3 R i) (p3ToPolyAway R i)
    (by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [RingHom.comp_apply, RingHom.id_apply, p3ToPolyAway, eval₂Hom_C]
        change dehomEval R i (algebraMap R (homogeneousSubmodule (Fin 4) R 0) r).1 = C r
        have hc0 : (algebraMap R (homogeneousSubmodule (Fin 4) R 0) r).1 = C r := by
          rw [Algebra.algebraMap_eq_smul_one, SetLike.val_smul]
          change r • (1 : P4 R) = C r; rw [Algebra.smul_def, mul_one, algebraMap_eq]
        rw [hc0, dehomEval, aeval_C, algebraMap_eq]
      · intro m
        simp only [RingHom.comp_apply, RingHom.id_apply, p3ToPolyAway, eval₂Hom_X']
        change dehomEval R i (X (i.succAbove m)) = X m
        rw [dehomEval, aeval_X, dehomVec_succAbove])
    (RingHom.ext fun z => by
      induction z using Quotient.inductionOn with
      | h nd =>
        change p3ToPolyAway R i (dehomEval R i nd.num.1) = HomogeneousLocalization.mk nd
        rw [homog_rehomog i nd.num.2]
        have hdm : (nd.den : P4 R) ∈ Submonoid.powers (X i : P4 R) := nd.den_mem
        rcases hdm with ⟨e, he⟩
        by_cases h0 : (nd.den : P4 R) = 0
        · have _ : Subsingleton
              (HomogeneousLocalization.Away (homogeneousSubmodule (Fin 4) R) (X i)) :=
            HomogeneousLocalization.subsingleton _ (h0 ▸ nd.den_mem)
          exact Subsingleton.elim _ _
        · have hdeg : e = nd.deg := by
            have h1 : (nd.den : P4 R).IsHomogeneous nd.deg := nd.den.2
            have h2 : (nd.den : P4 R).IsHomogeneous e := by
              rw [← he]; simpa using (isHomogeneous_X R i).pow e
            exact IsHomogeneous.inj_right h2 h1 h0
          subst hdeg
          apply HomogeneousLocalization.val_injective
          change Localization.mk nd.num.1 _ = Localization.mk nd.num.1 _
          congr 1; exact Subtype.ext he)

/-! ### Smoothness of the dehomogenized quartic on all 4 standard affine charts -/

private lemma generic_quartic_bezout {R : Type u} [CommRing R] (a b c : R) :
    let f := a * b * (a ^ 2 - b ^ 2) + c * (c ^ 2 - 1)
    let da := b * (3 * a ^ 2 - b ^ 2)
    let db := a * (a ^ 2 - 3 * b ^ 2)
    let dc := 3 * c ^ 2 - 1
    (432 * f) * f + (27 * a ^ 2 * da + 54 * a * b * db - 216 * a * f) * da +
      (27 * b ^ 2 * db - 216 * b * f) * db +
      (16 * (-(9 * c ^ 4) + 15 * c ^ 2 - 4)) * dc = 64 := by
  intro f da db dc; ring

private lemma quartic_chart_bezout {k : Type u} [Field k] [CharZero k] (i : Fin 4) :
    let f : P3 k := dehomEval k i
      (X 0 * X 2 * (X 0 ^ 2 - X 2 ^ 2) + X 1 * X 3 * (X 1 ^ 2 - X 3 ^ 2))
    ∃ cF c0 c1 c2 : P3 k,
      cF * f + c0 * pderiv 0 f + c1 * pderiv 1 f + c2 * pderiv 2 f = 1 := by
  have h64 : (64 : k) ≠ 0 := by norm_num
  have h64p : C (64 : k)⁻¹ * (64 : P3 k) = 1 := by
    rw [show (64 : P3 k) = C (64 : k) from (map_ofNat C 64).symm, ← map_mul, inv_mul_cancel₀ h64, map_one]
  have mk1 : ∀ {f cF c0 c1 c2 : P3 k},
      cF * f + c0 * pderiv 0 f + c1 * pderiv 1 f + c2 * pderiv 2 f = 64 →
      ∃ dF d0 d1 d2 : P3 k,
        dF * f + d0 * pderiv 0 f + d1 * pderiv 1 f + d2 * pderiv 2 f = 1 := by
    intro f cF c0 c1 c2 h
    refine ⟨C (64 : k)⁻¹ * cF, C (64 : k)⁻¹ * c0, C (64 : k)⁻¹ * c1, C (64 : k)⁻¹ * c2, ?_⟩
    calc C (64 : k)⁻¹ * cF * f + C (64 : k)⁻¹ * c0 * pderiv 0 f +
          C (64 : k)⁻¹ * c1 * pderiv 1 f + C (64 : k)⁻¹ * c2 * pderiv 2 f
        = C (64 : k)⁻¹ * (cF * f + c0 * pderiv 0 f + c1 * pderiv 1 f + c2 * pderiv 2 f) := by ring
      _ = 1 := by rw [h, h64p]
  fin_cases i
  · intro f
    have hf : f = X 0 * X 2 * (X 0 ^ 2 - X 2 ^ 2) + (-X 1) * ((-X 1) ^ 2 - 1) := by
      simp [f, dehomEval, dehomVec]; ring
    have hd0 : pderiv 0 f = X 2 * (3 * X 0 ^ 2 - X 2 ^ 2) := by
      rw [hf]; simp [pderiv_X, show (2 : Fin 3) ≠ 0 by omega, show (1 : Fin 3) ≠ 0 by omega]; ring
    have hd1 : pderiv 1 f = -(3 * (-X 1) ^ 2 - 1) := by
      rw [hf]; simp [pderiv_X, show (0 : Fin 3) ≠ 1 by omega, show (2 : Fin 3) ≠ 1 by omega]; ring
    have hd2 : pderiv 2 f = X 0 * (X 0 ^ 2 - 3 * X 2 ^ 2) := by
      rw [hf]; simp [pderiv_X, show (0 : Fin 3) ≠ 2 by omega, show (1 : Fin 3) ≠ 2 by omega]; ring
    have hb := generic_quartic_bezout (X 0 : P3 k) (X 2) (-X 1)
    dsimp only at hb
    refine mk1 (cF := 432 * f)
      (c0 := 27 * X 0 ^ 2 * pderiv 0 f + 54 * X 0 * X 2 * pderiv 2 f - 216 * X 0 * f)
      (c1 := -(16 * (-(9 * (-X 1) ^ 4) + 15 * (-X 1) ^ 2 - 4)))
      (c2 := 27 * X 2 ^ 2 * pderiv 2 f - 216 * X 2 * f) ?_
    rw [hd0, hd1, hd2, hf]; linear_combination hb
  · intro f
    have hf : f = X 0 * X 1 * (X 0 ^ 2 - X 1 ^ 2) + (-X 2) * ((-X 2) ^ 2 - 1) := by
      simp [f, dehomEval, dehomVec]; ring
    have hd0 : pderiv 0 f = X 1 * (3 * X 0 ^ 2 - X 1 ^ 2) := by
      rw [hf]; simp [pderiv_X, show (1 : Fin 3) ≠ 0 by omega, show (2 : Fin 3) ≠ 0 by omega]; ring
    have hd1 : pderiv 1 f = X 0 * (X 0 ^ 2 - 3 * X 1 ^ 2) := by
      rw [hf]; simp [pderiv_X, show (0 : Fin 3) ≠ 1 by omega, show (2 : Fin 3) ≠ 1 by omega]; ring
    have hd2 : pderiv 2 f = -(3 * (-X 2) ^ 2 - 1) := by
      rw [hf]; simp [pderiv_X, show (0 : Fin 3) ≠ 2 by omega, show (1 : Fin 3) ≠ 2 by omega]; ring
    have hb := generic_quartic_bezout (X 0 : P3 k) (X 1) (-X 2)
    dsimp only at hb
    refine mk1 (cF := 432 * f)
      (c0 := 27 * X 0 ^ 2 * pderiv 0 f + 54 * X 0 * X 1 * pderiv 1 f - 216 * X 0 * f)
      (c1 := 27 * X 1 ^ 2 * pderiv 1 f - 216 * X 1 * f)
      (c2 := -(16 * (-(9 * (-X 2) ^ 4) + 15 * (-X 2) ^ 2 - 4))) ?_
    rw [hd0, hd1, hd2, hf]; linear_combination hb
  · intro f
    have hf : f = X 1 * X 2 * (X 1 ^ 2 - X 2 ^ 2) + X 0 * (X 0 ^ 2 - 1) := by
      simp [f, dehomEval, dehomVec]; ring
    have hd0 : pderiv 0 f = 3 * X 0 ^ 2 - 1 := by
      rw [hf]; simp [pderiv_X, show (1 : Fin 3) ≠ 0 by omega, show (2 : Fin 3) ≠ 0 by omega]; ring
    have hd1 : pderiv 1 f = X 2 * (3 * X 1 ^ 2 - X 2 ^ 2) := by
      rw [hf]; simp [pderiv_X, show (0 : Fin 3) ≠ 1 by omega, show (2 : Fin 3) ≠ 1 by omega]; ring
    have hd2 : pderiv 2 f = X 1 * (X 1 ^ 2 - 3 * X 2 ^ 2) := by
      rw [hf]; simp [pderiv_X, show (0 : Fin 3) ≠ 2 by omega, show (1 : Fin 3) ≠ 2 by omega]; ring
    have hb := generic_quartic_bezout (X 1 : P3 k) (X 2) (X 0)
    dsimp only at hb
    refine mk1 (cF := 432 * f)
      (c0 := 16 * (-(9 * X 0 ^ 4) + 15 * X 0 ^ 2 - 4))
      (c1 := 27 * X 1 ^ 2 * pderiv 1 f + 54 * X 1 * X 2 * pderiv 2 f - 216 * X 1 * f)
      (c2 := 27 * X 2 ^ 2 * pderiv 2 f - 216 * X 2 * f) ?_
    rw [hd0, hd1, hd2, hf]; linear_combination hb
  · intro f
    have hf : f = X 0 * X 2 * (X 0 ^ 2 - X 2 ^ 2) + X 1 * (X 1 ^ 2 - 1) := by
      simp [f, dehomEval, dehomVec]
    have hd0 : pderiv 0 f = X 2 * (3 * X 0 ^ 2 - X 2 ^ 2) := by
      rw [hf]; simp [pderiv_X, show (2 : Fin 3) ≠ 0 by omega, show (1 : Fin 3) ≠ 0 by omega]; ring
    have hd1 : pderiv 1 f = 3 * X 1 ^ 2 - 1 := by
      rw [hf]; simp [pderiv_X, show (0 : Fin 3) ≠ 1 by omega, show (2 : Fin 3) ≠ 1 by omega]; ring
    have hd2 : pderiv 2 f = X 0 * (X 0 ^ 2 - 3 * X 2 ^ 2) := by
      rw [hf]; simp [pderiv_X, show (0 : Fin 3) ≠ 2 by omega, show (1 : Fin 3) ≠ 2 by omega]; ring
    have hb := generic_quartic_bezout (X 0 : P3 k) (X 2) (X 1)
    dsimp only at hb
    refine mk1 (cF := 432 * f)
      (c0 := 27 * X 0 ^ 2 * pderiv 0 f + 54 * X 0 * X 2 * pderiv 2 f - 216 * X 0 * f)
      (c1 := 16 * (-(9 * X 1 ^ 4) + 15 * X 1 ^ 2 - 4))
      (c2 := 27 * X 2 ^ 2 * pderiv 2 f - 216 * X 2 * f) ?_
    rw [hd0, hd1, hd2, hf]; linear_combination hb

/-! ### Standard smoothness of `(k[x₀,x₁,x₂] ⧸ (f))[1 / (∂ₘ f)]` over `k` -/

private noncomputable def emb3to4 (R : Type u) [CommRing R] : P3 R →ₐ[R] P4 R :=
  rename Fin.castSucc

private lemma pderiv_emb3_castSucc {R : Type u} [CommRing R] (m : Fin 3) (p : P3 R) :
    pderiv (Fin.castSucc m) (emb3to4 R p) = emb3to4 R (pderiv m p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [emb3to4]
  | add a b ha hb => simp [map_add, ha, hb]
  | mul_X a r ha =>
    have hx : emb3to4 R (X r) = X (Fin.castSucc r) := rename_X Fin.castSucc r
    have hdx : pderiv (Fin.castSucc m) (X (Fin.castSucc r) : P4 R) =
        emb3to4 R (pderiv m (X r)) := by
      simp only [pderiv_X, Pi.single_apply, Fin.castSucc_inj]; split_ifs <;> simp
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, map_add, ha, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_mul, map_mul, hx, hdx]

private lemma pderiv_emb3_last {R : Type u} [CommRing R] (p : P3 R) :
    pderiv (3 : Fin 4) (emb3to4 R p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [emb3to4]
  | add a b ha hb => simp [map_add, ha, hb]
  | mul_X a r ha =>
    have hne : (3 : Fin 4) ≠ Fin.castSucc r := fun h => by
      have h' : 3 = (r : ℕ) := congrArg Fin.val h; omega
    have hx : emb3to4 R (X r) = X (Fin.castSucc r) := rename_X Fin.castSucc r
    rw [map_mul, Derivation.leibniz, ha, hx, pderiv_X_of_ne hne.symm, smul_zero, smul_zero, add_zero]

private lemma hypersurface_away_pderiv_stdSmooth {k : Type u} [Field k]
    (f : P3 k) (m : Fin 3) (T : Type u) [CommRing T] [Algebra k T]
    (φ : (P3 k ⧸ Ideal.span ({f} : Set (P3 k))) →ₐ[k] T)
    (hloc : letI := φ.toRingHom.toAlgebra
      IsLocalization.Away (Ideal.Quotient.mk (Ideal.span ({f} : Set (P3 k))) (pderiv m f)) T) :
    Algebra.IsStandardSmoothOfRelativeDimension 2 k T := by
  let _ : Algebra (P3 k ⧸ Ideal.span ({f} : Set (P3 k))) T := φ.toRingHom.toAlgebra
  have hφ_eq : ∀ x, algebraMap (P3 k ⧸ Ideal.span ({f} : Set (P3 k))) T x = φ x := fun _ => rfl
  let mkS : P3 k →ₐ[k] P3 k ⧸ Ideal.span ({f} : Set (P3 k)) := Ideal.Quotient.mkₐ k _
  let g : P3 k := pderiv m f
  let gS : P3 k ⧸ Ideal.span ({f} : Set (P3 k)) := mkS g
  have _ : IsLocalization.Away gS T := hloc
  let invG : T := IsLocalization.Away.invSelf (S := T) gS
  have hg_inv : φ gS * invG = 1 := IsLocalization.Away.mul_invSelf (S := T) gS
  let val : Fin 4 → T := Fin.snoc (fun r : Fin 3 => φ (mkS (X r))) invG
  have hval_emb : ∀ p : P3 k, aeval val (emb3to4 k p) = φ (mkS p) := fun p => by
    induction p using MvPolynomial.induction_on with
    | C r => simp [emb3to4, AlgHom.commutes]
    | add a b ha hb => simp [map_add, ha, hb]
    | mul_X a r ha => rw [map_mul, map_mul, ha]; simp [emb3to4, val, Fin.snoc_castSucc]
  have hval_3 : aeval val (X 3 : P4 k) = invG := by
    rw [aeval_X]; exact Fin.snoc_last (α := fun _ : Fin 4 => T) invG (fun r : Fin 3 => φ (mkS (X r)))
  have hsurj : Function.Surjective (aeval val : P4 k →ₐ[k] T) := by
    intro t
    rcases IsLocalization.Away.surj (S := T) gS t with ⟨n, s, hsn⟩
    rcases Ideal.Quotient.mk_surjective s with ⟨p, rfl⟩
    refine ⟨emb3to4 k p * (X 3) ^ n, ?_⟩
    rw [map_mul, map_pow, hval_emb, hval_3]
    have hmul : (φ gS * invG) ^ n = 1 := by rw [hg_inv, one_pow]
    calc φ (mkS p) * invG ^ n
        = (t * φ gS ^ n) * invG ^ n := by
            have hsn' : t * φ gS ^ n = φ (mkS p) := hsn
            rw [hsn']
      _ = t * (φ gS * invG) ^ n := by ring
      _ = t := by rw [hmul, mul_one]
  let G : Algebra.Generators k T (Fin 4) := Algebra.Generators.ofSurjective val hsurj
  let rel : Fin 2 → P4 k := ![emb3to4 k f, emb3to4 k g * X 3 - 1]
  have hker : RingHom.ker (aeval G.val).toRingHom = Ideal.span (Set.range rel) := by
    have hvalG : G.val = val := rfl
    apply le_antisymm
    · intro Q hQ
      let I : Ideal (P4 k) := Ideal.span (Set.range rel)
      have hfI : emb3to4 k f ∈ I := Ideal.subset_span ⟨0, rfl⟩
      have hgI : emb3to4 k g * X 3 - 1 ∈ I := Ideal.subset_span ⟨1, rfl⟩
      have hpow : ∀ n : ℕ, (emb3to4 k g * X 3) ^ n - 1 ∈ I := fun n => by
        induction n with
        | zero => simp
        | succ n ihn =>
          have heq : (emb3to4 k g * X 3) ^ (n + 1) - 1 =
              (emb3to4 k g * X 3) * ((emb3to4 k g * X 3) ^ n - 1) +
                (emb3to4 k g * X 3 - 1) := by ring
          rw [heq]; exact I.add_mem (I.mul_mem_left _ ihn) hgI
      have helim : ∀ (Q' : P4 k) (N : ℕ), Q'.totalDegree ≤ N →
          ∃ R : P3 k, emb3to4 k g ^ N * Q' - emb3to4 k R ∈ I := by
        intro Q' N hN
        classical
        have hmon : ∀ s ∈ Q'.support,
            ∃ Rs : P3 k, emb3to4 k g ^ N * monomial s (coeff s Q') - emb3to4 k Rs ∈ I := by
          intro s hs
          have hsN : s 3 ≤ N :=
            le_trans (show s 3 ≤ s.degree by
                change s 3 ≤ ∑ r ∈ s.support, s r
                by_cases h3 : s 3 = 0
                · omega
                · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
                    (Finsupp.mem_support_iff.mpr h3))
              (le_trans (Finset.le_sup hs) hN)
          let Rs : P3 k := g ^ (N - s 3) * C (coeff s Q') *
            ∏ r : Fin 3, (X r : P3 k) ^ s (Fin.castSucc r)
          refine ⟨Rs, ?_⟩
          have hmeq : monomial s (coeff s Q') =
              emb3to4 k (C (coeff s Q') * ∏ r : Fin 3, (X r : P3 k) ^ s (Fin.castSucc r)) *
                (X 3) ^ s 3 := by
            rw [monomial_eq, Finsupp.prod_of_support_subset s (Finset.subset_univ _) _
              (fun _ _ => pow_zero _), Fin.prod_univ_castSucc]
            simp [emb3to4, map_mul, map_prod, Fin.last]
            ring
          have hdiff : emb3to4 k g ^ N * monomial s (coeff s Q') - emb3to4 k Rs =
              emb3to4 k Rs * ((emb3to4 k g * X 3) ^ s 3 - 1) := by
            rw [hmeq]; dsimp only [Rs]
            simp only [map_mul, map_pow, mul_pow]
            have hsub : emb3to4 k g ^ N = emb3to4 k g ^ (N - s 3) * emb3to4 k g ^ s 3 := by
              rw [← pow_add, Nat.sub_add_cancel hsN]
            rw [hsub]; ring
          rw [hdiff]; exact I.mul_mem_left _ (hpow (s 3))
        let Rfn : (Fin 4 →₀ ℕ) → P3 k := fun s =>
          if hs : s ∈ Q'.support then (hmon s hs).choose else 0
        refine ⟨∑ s ∈ Q'.support, Rfn s, ?_⟩
        have hq : Q' = ∑ s ∈ Q'.support, monomial s (coeff s Q') :=
          Q'.support_sum_monomial_coeff.symm
        have hsum_eq : emb3to4 k g ^ N * Q' - emb3to4 k (∑ s ∈ Q'.support, Rfn s) =
            ∑ s ∈ Q'.support,
              (emb3to4 k g ^ N * monomial s (coeff s Q') - emb3to4 k (Rfn s)) := by
          conv_lhs => arg 1; arg 2; rw [hq]
          rw [Finset.mul_sum, map_sum, ← Finset.sum_sub_distrib]
        rw [hsum_eq]
        refine I.sum_mem fun s hs => ?_
        simpa only [Rfn, dif_pos hs] using (hmon s hs).choose_spec
      rcases helim Q Q.totalDegree le_rfl with ⟨R, hRI⟩
      have hsub_ker : I ≤ RingHom.ker (aeval G.val).toRingHom := by
        rw [Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        fin_cases j
        · change aeval val (emb3to4 k f) = 0
          rw [hval_emb]
          have h0 : mkS f = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
          rw [h0, map_zero]
        · change aeval val (emb3to4 k g * X 3 - 1) = 0
          rw [map_sub, map_mul, map_one, hval_emb, hval_3, hg_inv, sub_self]
      have haR : φ (mkS R) = 0 := by
        have h1 : aeval val (emb3to4 k g ^ Q.totalDegree * Q - emb3to4 k R) = 0 := hsub_ker hRI
        have hQ' : aeval val Q = 0 := hQ
        rw [map_sub, map_mul, hQ', mul_zero, zero_sub, neg_eq_zero, hval_emb] at h1
        exact h1
      have hex : ∃ M : ℕ, gS ^ M * mkS R = 0 := by
        have h1 : algebraMap _ T (mkS R) = 0 := haR
        rw [IsLocalization.map_eq_zero_iff (Submonoid.powers gS) T] at h1
        rcases h1 with ⟨⟨_, M, rfl⟩, hM⟩
        exact ⟨M, hM⟩
      rcases hex with ⟨M, hM⟩
      have hdiv : g ^ M * R ∈ Ideal.span ({f} : Set (P3 k)) := by
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        change mkS (g ^ M * R) = 0
        rwa [map_mul, map_pow]
      rw [Ideal.mem_span_singleton] at hdiv
      rcases hdiv with ⟨H, hH⟩
      have hgMQ : emb3to4 k g ^ (M + Q.totalDegree) * Q ∈ I := by
        have heq : emb3to4 k g ^ (M + Q.totalDegree) * Q =
            emb3to4 k g ^ M * (emb3to4 k g ^ Q.totalDegree * Q - emb3to4 k R) +
              emb3to4 k H * emb3to4 k f := by
          rw [pow_add, ← map_mul (emb3to4 k) H f, mul_comm H f, ← hH, map_mul, map_pow]; ring
        rw [heq]
        exact I.add_mem (I.mul_mem_left _ hRI) (I.mul_mem_left _ hfI)
      have hfin : Q = (X 3) ^ (M + Q.totalDegree) * (emb3to4 k g ^ (M + Q.totalDegree) * Q) -
          Q * ((emb3to4 k g * X 3) ^ (M + Q.totalDegree) - 1) := by
        rw [mul_pow]; ring
      rw [hfin]
      exact I.sub_mem (I.mul_mem_left _ hgMQ) (I.mul_mem_left _ (hpow _))
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      fin_cases j
      · change aeval val (emb3to4 k f) = 0
        rw [hval_emb, show mkS f = 0 from
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), map_zero]
      · change aeval val (emb3to4 k g * X 3 - 1) = 0
        rw [map_sub, map_mul, map_one, hval_emb, hval_3, hg_inv, sub_self]
  have hminj : Function.Injective (![Fin.castSucc m, (3 : Fin 4)] : Fin 2 → Fin 4) := by
    intro a b hab; fin_cases a <;> fin_cases b
    · rfl
    · exfalso; have h' : (m : ℕ) = 3 := congrArg Fin.val hab; omega
    · exfalso; have h' : 3 = (m : ℕ) := congrArg Fin.val hab; omega
    · rfl
  let preP : Algebra.PreSubmersivePresentation k T (Fin 4) (Fin 2) :=
    { toGenerators := G, relation := rel, span_range_relation_eq_ker := hker.symm,
      map := ![Fin.castSucc m, 3], map_inj := hminj }
  let P : Algebra.SubmersivePresentation k T (Fin 4) (Fin 2) :=
    { toPreSubmersivePresentation := preP
      jacobian_isUnit := by
        rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
        rw [Matrix.det_fin_two]
        have h00 : pderiv (Fin.castSucc m) (rel 0) = emb3to4 k g := pderiv_emb3_castSucc m f
        have h10 : pderiv (3 : Fin 4) (rel 0) = 0 := pderiv_emb3_last f
        have h11 : pderiv (3 : Fin 4) (rel 1) = emb3to4 k g := by
          change pderiv (3 : Fin 4) (emb3to4 k g * X 3 - 1) = emb3to4 k g
          rw [map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz,
            pderiv_emb3_last g, pderiv_X_self, smul_eq_mul, smul_eq_mul, mul_one, mul_zero,
            add_zero]
        have hj : ∀ a b : Fin 2,
            preP.jacobiMatrix a b = pderiv (![Fin.castSucc m, (3 : Fin 4)] a) (rel b) :=
          fun a b => by fin_cases b <;> simp [Algebra.PreSubmersivePresentation.jacobiMatrix, Algebra.PreSubmersivePresentation.differential, preP]
        rw [hj 0 0, hj 1 1, hj 0 1, hj 1 0]
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [h00, h11, h10, mul_zero, sub_zero, map_mul]
        have halg_g : (algebraMap G.Ring T) (emb3to4 k g) = φ gS := hval_emb g
        rw [halg_g]
        have hu : IsUnit (φ gS) := ⟨⟨φ gS, invG, hg_inv, by rwa [mul_comm]⟩, rfl⟩
        exact hu.mul hu }
  exact P.isStandardSmoothOfRelativeDimension (by simp [Algebra.Presentation.dimension])

/-! ### Flatness of `R[y₀, y₁, y₂] ⧸ (f₀ + ε g₀)` over `R = DualNumber k` -/

private noncomputable def dualSndPoly {k : Type u} [Field k] {σ : Type*}
    (p : MvPolynomial σ (DualNumber k)) : MvPolynomial σ k :=
  ∑ s ∈ p.support, monomial s (coeff s p).snd

private lemma coeff_dualSndPoly {k : Type u} [Field k] {σ : Type*}
    (p : MvPolynomial σ (DualNumber k)) (s : σ →₀ ℕ) :
    coeff s (dualSndPoly p) = (coeff s p).snd := by
  classical
  unfold dualSndPoly
  rw [coeff_sum]
  by_cases hs : s ∈ p.support
  · rw [Finset.sum_eq_single s]
    · simp
    · intro t _ hts; rw [coeff_monomial, if_neg hts]
    · intro h; exact (h hs).elim
  · rw [Finset.sum_eq_zero fun t ht => by
      rw [coeff_monomial, if_neg (fun h : t = s => hs (h ▸ ht))]]
    have h0 : coeff s p = 0 := notMem_support_iff.mp hs
    rw [h0]; rfl

private lemma dual_ext {k : Type u} [Field k] {a b : DualNumber k}
    (h1 : a.fst = b.fst) (h2 : a.snd = b.snd) : a = b :=
  TrivSqZeroExt.ext h1 h2

private lemma dual_eps_fst (k : Type u) [Field k] : (DualNumber.eps : DualNumber k).fst = 0 := rfl
private lemma dual_eps_snd (k : Type u) [Field k] : (DualNumber.eps : DualNumber k).snd = 1 := rfl
private lemma dual_alg_fst {k : Type u} [Field k] (r : k) :
    (algebraMap k (DualNumber k) r).fst = r := rfl
private lemma dual_alg_snd {k : Type u} [Field k] (r : k) :
    (algebraMap k (DualNumber k) r).snd = 0 := rfl

private lemma dualNumber_decomp_poly {k : Type u} [Field k] {σ : Type*}
    (p : MvPolynomial σ (DualNumber k)) :
    p = MvPolynomial.map (algebraMap k (DualNumber k))
          (MvPolynomial.map (TrivSqZeroExt.fstHom k k k).toRingHom p) +
        C (DualNumber.eps : DualNumber k) *
          MvPolynomial.map (algebraMap k (DualNumber k)) (dualSndPoly p) := by
  ext s : 1
  rw [coeff_add, coeff_C_mul, coeff_map, coeff_map, coeff_map, coeff_dualSndPoly]
  refine TrivSqZeroExt.ext ?_ ?_
  · change (coeff s p).fst = (coeff s p).fst + (0 : k) * (coeff s p).snd; ring
  · change (coeff s p).snd = (0 : k) + ((0 : k) * 0 + 1 * (coeff s p).snd); ring

private lemma dualNumber_flat_quotient {k : Type u} [Field k] (f0 g0 : P3 k) (hf0 : f0 ≠ 0) :
    let R := DualNumber k
    let mapI : P3 k →+* P3 R := MvPolynomial.map (algebraMap k R)
    let f' : P3 R := mapI f0 + C (DualNumber.eps : R) * mapI g0
    RingHom.Flat (algebraMap R (P3 R ⧸ Ideal.span ({f'} : Set (P3 R)))) := by
  intro R mapI f'
  rw [RingHom.flat_algebraMap_iff]
  let S' := P3 R ⧸ Ideal.span ({f'} : Set (P3 R))
  let eps : R := DualNumber.eps
  let fstP : P3 R →+* P3 k := MvPolynomial.map (TrivSqZeroExt.fstHom k k k).toRingHom
  have hsnd_eps : ∀ q : P3 k, dualSndPoly (C eps * mapI q) = q := fun q => by
    ext s; rw [coeff_dualSndPoly, coeff_C_mul, coeff_map]; change (0 : k) * 0 + 1 * coeff s q = coeff s q; ring
  have hsnd_mapI : ∀ q : P3 k, dualSndPoly (mapI q) = 0 := fun q => by
    ext s; rw [coeff_dualSndPoly, coeff_map, coeff_zero]; rfl
  have hsnd_add : ∀ a b : P3 R, dualSndPoly (a + b) = dualSndPoly a + dualSndPoly b :=
    fun a b => by ext s; simp only [coeff_dualSndPoly, coeff_add]; rfl
  have hsnd_mul : ∀ a b : P3 R,
      dualSndPoly (a * b) = fstP a * dualSndPoly b + dualSndPoly a * fstP b := fun a b => by
    conv_lhs => rw [dualNumber_decomp_poly a, dualNumber_decomp_poly b]
    have hexp : (mapI (fstP a) + C eps * mapI (dualSndPoly a)) *
        (mapI (fstP b) + C eps * mapI (dualSndPoly b)) =
        mapI (fstP a * fstP b) +
          C eps * mapI (fstP a * dualSndPoly b + dualSndPoly a * fstP b) := by
      have he2 : (C eps : P3 R) * C eps = 0 := by
        rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
      simp only [map_add, map_mul]
      linear_combination (mapI (dualSndPoly a) * mapI (dualSndPoly b)) * he2
    rw [hexp, hsnd_add, hsnd_mapI, zero_add, hsnd_eps]
  have hfst_mapI : ∀ q : P3 k, fstP (mapI q) = q := fun q => by
    dsimp only [fstP, mapI]; rw [MvPolynomial.map_map]
    have hc : (TrivSqZeroExt.fstHom k k k).toRingHom.comp (algebraMap k R) = RingHom.id k := by
      ext; rfl
    rw [hc, MvPolynomial.map_id]
  have hfst_eps : fstP (C eps) = 0 := by
    dsimp only [fstP, eps]; rw [map_C]; change C (DualNumber.eps : R).fst = 0; rw [dual_eps_fst, map_zero]
  have hfst_f' : fstP f' = f0 := by
    dsimp only [f']; rw [map_add, map_mul, hfst_mapI, hfst_eps, zero_mul, add_zero]
  rw [Module.Flat.iff_rTensor_injective]
  intro I _
  by_cases hu : ∃ z ∈ I, z.fst ≠ 0
  · rcases hu with ⟨z, hzI, hzf⟩
    let zinv : R :=
      algebraMap k R z.fst⁻¹ - algebraMap k R (z.fst⁻¹ * z.fst⁻¹ * z.snd) * eps
    have hmul : z * zinv = 1 := by
      refine TrivSqZeroExt.ext ?_ ?_
      · change z.fst * zinv.fst = 1
        have hzi : zinv.fst = z.fst⁻¹ := by
          dsimp only [zinv, eps]
          rw [TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_mul, dual_alg_fst, dual_eps_fst,
            mul_zero, sub_zero]
        rw [hzi, mul_inv_cancel₀ hzf]
      · change z.fst * zinv.snd + z.snd * zinv.fst = 0
        have hzf' : zinv.fst = z.fst⁻¹ := by
          dsimp only [zinv, eps]
          rw [TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_mul, dual_alg_fst, dual_eps_fst,
            mul_zero, sub_zero]
        have hzs' : zinv.snd = -(z.fst⁻¹ * z.fst⁻¹ * z.snd) := by
          dsimp only [zinv, eps]
          change (0 : k) - ((z.fst⁻¹ * z.fst⁻¹ * z.snd) * 1 + 0 * 0) = _; ring
        rw [hzf', hzs']; field_simp [hzf]; ring
    have hzu : IsUnit z := ⟨⟨z, zinv, hmul, by rwa [mul_comm]⟩, rfl⟩
    have hItop : I = ⊤ := Ideal.eq_top_of_isUnit_mem I hzI hzu
    let eI : I ≃ₗ[R] R :=
      { toLinearMap := I.subtype
        invFun := fun r => ⟨r, hItop.symm ▸ trivial⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    exact (eI.rTensor S').injective
  · have hu' : ∀ z ∈ I, z.fst = 0 := fun z hz => by_contra fun h => hu ⟨z, hz, h⟩
    have hI_eps : ∀ z : I, z.1 = algebraMap k R z.1.snd * eps := fun z => by
      apply TrivSqZeroExt.ext
      · rw [hu' z.1 z.2]; change (0 : k) = z.1.snd * 0; ring
      · change z.1.snd = z.1.snd * 1 + 0 * 0; ring
    by_cases hbot : ∀ z : I, z.1 = 0
    · have _ : Subsingleton I := ⟨fun a b => Subtype.ext ((hbot a).trans (hbot b).symm)⟩
      have hsub : ∀ x : TensorProduct R I S', x = 0 := fun x => by
        refine TensorProduct.induction_on x rfl (fun z m => ?_)
          (fun _ _ h1 h2 => by rw [h1, h2, add_zero])
        rw [Subsingleton.elim z 0, TensorProduct.zero_tmul]
      intro x y _; exact (hsub x).trans (hsub y).symm
    · rcases not_forall.mp hbot with ⟨z0, hz0⟩
      have hzs : z0.1.snd ≠ 0 := by
        intro h0; apply hz0; rw [hI_eps z0, h0, map_zero, zero_mul]
      have heps_mem : eps ∈ I := by
        have h1 : algebraMap k R z0.1.snd⁻¹ * z0.1 ∈ I := I.mul_mem_left _ z0.2
        have h2 : algebraMap k R z0.1.snd⁻¹ * z0.1 = eps := by
          conv_lhs => arg 2; rw [hI_eps z0]
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hzs, map_one, one_mul]
        rwa [h2] at h1
      let e0 : I := ⟨eps, heps_mem⟩
      have hsingle : ∀ x : TensorProduct R I S', ∃ P : P3 R,
          x = e0 ⊗ₜ[R] (Ideal.Quotient.mk _ P : S') := fun x => by
        refine TensorProduct.induction_on x ⟨0, by simp⟩ (fun z s => ?_) ?_
        · rcases Ideal.Quotient.mk_surjective s with ⟨P, rfl⟩
          let c : R := algebraMap k R z.1.snd
          refine ⟨C c * P, ?_⟩
          have hze : z = c • e0 := Subtype.ext (hI_eps z)
          have hsm : c • (Ideal.Quotient.mk (Ideal.span ({f'} : Set (P3 R))) P : S') =
              Ideal.Quotient.mk _ (C c * P) := by
            change Ideal.Quotient.mk _ (c • P) = _
            rw [Algebra.smul_def, algebraMap_eq]
          rw [hze, TensorProduct.smul_tmul, hsm]
        · rintro _ _ ⟨P1, rfl⟩ ⟨P2, rfl⟩
          exact ⟨P1 + P2, by rw [map_add, TensorProduct.tmul_add]⟩
      intro x y hxy
      rw [← sub_eq_zero] at hxy ⊢
      rw [← map_sub] at hxy
      rcases hsingle (x - y) with ⟨P, hxP⟩
      rw [hxP] at hxy ⊢
      have hmul0 : Ideal.Quotient.mk (Ideal.span ({f'} : Set (P3 R))) (C eps * P) = 0 := by
        have h1 : (eps : R) ⊗ₜ[R] (Ideal.Quotient.mk _ P : S') = 0 := by
          simpa [LinearMap.rTensor_tmul] using hxy
        have h2 := congrArg (TensorProduct.lid R S').toLinearMap h1
        rw [LinearMap.map_zero, LinearEquiv.coe_coe, TensorProduct.lid_tmul] at h2
        change Ideal.Quotient.mk _ (eps • P) = 0 at h2
        rwa [Algebra.smul_def, algebraMap_eq] at h2
      have hmem : C eps * P ∈ Ideal.span ({f'} : Set (P3 R)) :=
        Ideal.Quotient.eq_zero_iff_mem.mp hmul0
      rw [Ideal.mem_span_singleton] at hmem
      rcases hmem with ⟨Q, hQ⟩
      have hQ0 : fstP Q = 0 := by
        have h := congrArg fstP hQ
        rw [map_mul, map_mul, hfst_eps, hfst_f', zero_mul] at h
        exact (mul_eq_zero.mp h.symm).resolve_left hf0
      have hP0 : fstP P = dualSndPoly Q * f0 := by
        have h := congrArg dualSndPoly hQ
        have hce : dualSndPoly (C eps : P3 R) = 1 := by simpa using hsnd_eps 1
        rw [hsnd_mul, hsnd_mul, hfst_eps, zero_mul, zero_add, hQ0, mul_zero, add_zero,
          hfst_f', hce, one_mul] at h
        rw [h, mul_comm]
      have hPeq : P = mapI (dualSndPoly Q) * f' +
          C eps * mapI (dualSndPoly P - dualSndPoly Q * g0) := by
        conv_lhs => rw [dualNumber_decomp_poly P]
        change mapI (fstP P) + C eps * mapI (dualSndPoly P) = _
        rw [hP0]; dsimp only [f']; simp only [map_mul, map_sub]; ring
      have hmkP : (Ideal.Quotient.mk (Ideal.span ({f'} : Set (P3 R))) P : S') =
          eps • Ideal.Quotient.mk _ (mapI (dualSndPoly P - dualSndPoly Q * g0)) := by
        have hkill : Ideal.Quotient.mk (Ideal.span ({f'} : Set (P3 R)))
            (mapI (dualSndPoly Q) * f') = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr
            (Ideal.mem_span_singleton.mpr ⟨_, mul_comm _ _⟩)
        conv_lhs => rw [hPeq]
        rw [map_add, hkill, zero_add]
        change _ = Ideal.Quotient.mk _ (eps • _)
        rw [Algebra.smul_def, algebraMap_eq]
      have he00 : eps • e0 = 0 := Subtype.ext (show eps * eps = 0 from DualNumber.eps_mul_eps)
      rw [hmkP, ← TensorProduct.smul_tmul, he00, TensorProduct.zero_tmul]

end SmoothAndFlat

section ExplicitCocycle

private noncomputable abbrev x0 {R : Type u} [CommRing R] : P4 R := X 0
private noncomputable abbrev x1 {R : Type u} [CommRing R] : P4 R := X 1
private noncomputable abbrev x2 {R : Type u} [CommRing R] : P4 R := X 2
private noncomputable abbrev x3 {R : Type u} [CommRing R] : P4 R := X 3
private noncomputable abbrev uPoly {R : Type u} [CommRing R] : P4 R := x0 ^ 2 - x2 ^ 2
private noncomputable abbrev vPoly {R : Type u} [CommRing R] : P4 R := x1 ^ 2 - x3 ^ 2

private noncomputable def quarticF (R : Type u) [CommRing R] : P4 R :=
  x0 * x2 * uPoly + x1 * x3 * vPoly

private noncomputable def deformG (R : Type u) [CommRing R] : P4 R :=
  x2 ^ 2 * x3 ^ 2 - x0 ^ 2 * x1 ^ 2

private noncomputable def deformF (k : Type u) [Field k] : P4 (DualNumber k) :=
  quarticF (DualNumber k) + C (DualNumber.eps : DualNumber k) * deformG (DualNumber k)

private lemma ih_sub {R : Type u} [CommRing R] {n : ℕ} {a b : P4 R}
    (ha : a.IsHomogeneous n) (hb : b.IsHomogeneous n) : (a - b).IsHomogeneous n := by
  rw [sub_eq_add_neg]; exact ha.add hb.neg

private lemma ih_x {R : Type u} [CommRing R] (i : Fin 4) : (X i : P4 R).IsHomogeneous 1 :=
  isHomogeneous_X R i

private lemma ih_xp {R : Type u} [CommRing R] (i : Fin 4) (n : ℕ) :
    ((X i : P4 R) ^ n).IsHomogeneous n := by
  simpa using (isHomogeneous_X R i).pow n

private lemma ih_u {R : Type u} [CommRing R] : (uPoly : P4 R).IsHomogeneous 2 :=
  ih_sub (ih_xp 0 2) (ih_xp 2 2)

private lemma ih_v {R : Type u} [CommRing R] : (vPoly : P4 R).IsHomogeneous 2 :=
  ih_sub (ih_xp 1 2) (ih_xp 3 2)

private lemma ih_up {R : Type u} [CommRing R] (m : ℕ) :
    (uPoly ^ m : P4 R).IsHomogeneous (2 * m) := ih_u.pow m

private lemma ih_vp {R : Type u} [CommRing R] (m : ℕ) :
    (vPoly ^ m : P4 R).IsHomogeneous (2 * m) := ih_v.pow m

private lemma ih_ofNat {R : Type u} [CommRing R] (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : P4 R).IsHomogeneous 0 := by
  change (Nat.cast n : P4 R).IsHomogeneous 0
  rw [← C_eq_coe_nat]; exact isHomogeneous_C _ _

private lemma ih_eq {R : Type u} [CommRing R] {a b : ℕ} {p : P4 R}
    (hp : p.IsHomogeneous a) (h : a = b) : p.IsHomogeneous b := h ▸ hp

private lemma isHomog_quarticF (R : Type u) [CommRing R] : (quarticF R).IsHomogeneous 4 :=
  (((ih_x 0).mul (ih_x 2)).mul ih_u).add (((ih_x 1).mul (ih_x 3)).mul ih_v)

private lemma isHomog_deformG (R : Type u) [CommRing R] : (deformG R).IsHomogeneous 4 :=
  ih_sub ((ih_xp 2 2).mul (ih_xp 3 2)) ((ih_xp 0 2).mul (ih_xp 1 2))

private lemma isHomog_deformF (k : Type u) [Field k] : (deformF k).IsHomogeneous 4 :=
  (isHomog_quarticF _).add ((isHomogeneous_C _ _).mul (isHomog_deformG _))

private def coverDeg : Fin 6 → ℕ
  | 0 => 2 | 1 => 2 | 2 => 3 | 3 => 3 | 4 => 3 | 5 => 3

private lemma coverDeg_pos (i : Fin 6) : 0 < coverDeg i := by fin_cases i <;> dsimp only [coverDeg] <;> omega

private noncomputable def coverPoly (R : Type u) [CommRing R] : Fin 6 → P4 R
  | 0 => x0 * x2
  | 1 => x1 * x3
  | 2 => x2 * uPoly
  | 3 => x3 * vPoly
  | 4 => x0 * uPoly
  | 5 => x1 * vPoly

private lemma isHomog_coverPoly (R : Type u) [CommRing R] (i : Fin 6) :
    (coverPoly R i).IsHomogeneous (coverDeg i) := by
  fin_cases i
  · exact (ih_x 0).mul (ih_x 2)
  · exact (ih_x 1).mul (ih_x 3)
  · exact (ih_x 2).mul ih_u
  · exact (ih_x 3).mul ih_v
  · exact (ih_x 0).mul ih_u
  · exact (ih_x 1).mul ih_v

private lemma coverPoly_span_vars (R : Type u) [CommRing R] :
    (x0 : P4 R) ^ 3 = coverPoly R 4 + x2 * coverPoly R 0 ∧
    (x1 : P4 R) ^ 3 = coverPoly R 5 + x3 * coverPoly R 1 ∧
    (x2 : P4 R) ^ 3 = x0 * coverPoly R 0 - coverPoly R 2 ∧
    (x3 : P4 R) ^ 3 = x1 * coverPoly R 1 - coverPoly R 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only [coverPoly, uPoly, vPoly] <;> ring

private structure TransSpec (k : Type u) [CommRing k] (i j : Fin 6) where
  deg : ℕ
  n0 : P4 k
  n1 : P4 k
  den : P4 k
  eDen : ℕ
  denMul : P4 k
  eUnit : ℕ
  u0 : P4 k
  qUnit : P4 k
  hn0 : n0.IsHomogeneous deg
  hn1 : n1.IsHomogeneous deg
  hden : den.IsHomogeneous deg
  hdm : denMul.IsHomogeneous (eDen * (coverDeg i + coverDeg j) - deg)
  hu0 : u0.IsHomogeneous (eUnit * (coverDeg i + coverDeg j) - deg)
  hqU : qUnit.IsHomogeneous (eUnit * (coverDeg i + coverDeg j) - 4)
  heDen : 0 < eDen
  heUnit : 0 < eUnit
  hdeg_le : deg ≤ eDen * (coverDeg i + coverDeg j)
  hdeg_u : deg ≤ eUnit * (coverDeg i + coverDeg j)
  h4_u : 4 ≤ eUnit * (coverDeg i + coverDeg j)
  den_eq : den * denMul = (coverPoly k i * coverPoly k j) ^ eDen
  unit_eq : n0 * u0 - (coverPoly k i * coverPoly k j) ^ eUnit = qUnit * quarticF k

private noncomputable def tspec_01 (k : Type u) [CommRing k] : TransSpec k 0 1 where
  deg := 2
  n0 := x0 * x2
  n1 := vPoly
  den := x0 * x2
  eDen := 1
  denMul := x1 * x3
  eUnit := 1
  u0 := x1 * x3
  qUnit :=
    0
  hn0 := ih_eq ((ih_x 0).mul (ih_x 2)) (by omega)
  hn1 := ih_eq ih_v (by omega)
  hden := ih_eq ((ih_x 0).mul (ih_x 2)) (by omega)
  hdm := by dsimp only [coverDeg]; exact ih_eq ((ih_x 1).mul (ih_x 3)) (by omega)
  hu0 := by dsimp only [coverDeg]; exact ih_eq ((ih_x 1).mul (ih_x 3)) (by omega)
  hqU := by
    dsimp only [coverDeg]
    exact isHomogeneous_zero (Fin 4) k _
  heDen := by omega
  heUnit := by omega
  hdeg_le := by dsimp only [coverDeg]; omega
  hdeg_u := by dsimp only [coverDeg]; omega
  h4_u := by dsimp only [coverDeg]; omega
  den_eq := by dsimp only [coverPoly, uPoly, vPoly]; ring
  unit_eq := by dsimp only [coverPoly, quarticF, uPoly, vPoly]; ring

private noncomputable def tspec_02 (k : Type u) [CommRing k] : TransSpec k 0 2 where
  deg := 3
  n0 := -(x3 * vPoly)
  n1 := x1 * uPoly
  den := x0 * uPoly
  eDen := 1
  denMul := x2 ^ 2
  eUnit := 1
  u0 := x1 * x2
  qUnit :=
    -(x2)
  hn0 := ih_eq ((ih_x 3).mul ih_v).neg (by omega)
  hn1 := ih_eq ((ih_x 1).mul ih_u) (by omega)
  hden := ih_eq ((ih_x 0).mul ih_u) (by omega)
  hdm := by dsimp only [coverDeg]; exact ih_eq (ih_xp 2 2) (by omega)
  hu0 := by dsimp only [coverDeg]; exact ih_eq ((ih_x 1).mul (ih_x 2)) (by omega)
  hqU := by
    dsimp only [coverDeg]
    exact ih_eq (ih_x 2).neg (by omega)
  heDen := by omega
  heUnit := by omega
  hdeg_le := by dsimp only [coverDeg]; omega
  hdeg_u := by dsimp only [coverDeg]; omega
  h4_u := by dsimp only [coverDeg]; omega
  den_eq := by dsimp only [coverPoly, uPoly, vPoly]; ring
  unit_eq := by dsimp only [coverPoly, quarticF, uPoly, vPoly]; ring

private noncomputable def tspec_03 (k : Type u) [CommRing k] : TransSpec k 0 3 where
  deg := 3
  n0 := x3 * vPoly
  n1 := -(x1 * uPoly)
  den := x0 * vPoly
  eDen := 1
  denMul := x2 * x3
  eUnit := 1
  u0 := x0 * x2
  qUnit :=
    0
  hn0 := ih_eq ((ih_x 3).mul ih_v) (by omega)
  hn1 := ih_eq ((ih_x 1).mul ih_u).neg (by omega)
  hden := ih_eq ((ih_x 0).mul ih_v) (by omega)
  hdm := by dsimp only [coverDeg]; exact ih_eq ((ih_x 2).mul (ih_x 3)) (by omega)
  hu0 := by dsimp only [coverDeg]; exact ih_eq ((ih_x 0).mul (ih_x 2)) (by omega)
  hqU := by
    dsimp only [coverDeg]
    exact isHomogeneous_zero (Fin 4) k _
  heDen := by omega
  heUnit := by omega
  hdeg_le := by dsimp only [coverDeg]; omega
  hdeg_u := by dsimp only [coverDeg]; omega
  h4_u := by dsimp only [coverDeg]; omega
  den_eq := by dsimp only [coverPoly, uPoly, vPoly]; ring
  unit_eq := by dsimp only [coverPoly, quarticF, uPoly, vPoly]; ring

private noncomputable def tspec_04 (k : Type u) [CommRing k] : TransSpec k 0 4 where
  deg := 5
  n0 := -(x0 * x1 * x2 * vPoly)
  n1 := x0 * x2 * x3 * uPoly - x1 * vPoly ^ 2
  den := x0 * x2 ^ 2 * uPoly
  eDen := 2
  denMul := x0 ^ 3 * uPoly
  eUnit := 2
  u0 := x0 ^ 2 * x3 * uPoly
  qUnit :=
    -(x0 ^ 5 * x2) + x0 ^ 3 * x2 ^ 3
  hn0 := ih_eq ((((ih_x 0).mul (ih_x 1)).mul (ih_x 2)).mul ih_v).neg (by omega)
  hn1 := ih_eq (ih_sub ((((ih_x 0).mul (ih_x 2)).mul (ih_x 3)).mul ih_u) ((ih_x 1).mul
    (ih_vp 2))) (by omega)
  hden := ih_eq (((ih_x 0).mul (ih_xp 2 2)).mul ih_u) (by omega)
  hdm := by dsimp only [coverDeg]; exact ih_eq ((ih_xp 0 3).mul ih_u) (by omega)
  hu0 := by dsimp only [coverDeg]; exact ih_eq (((ih_xp 0 2).mul (ih_x 3)).mul ih_u) (by omega)
  hqU := by
    dsimp only [coverDeg]
    exact ih_eq (((ih_xp 0 5).mul (ih_x 2)).neg.add ((ih_xp 0 3).mul (ih_xp 2 3))) (by omega)
  heDen := by omega
  heUnit := by omega
  hdeg_le := by dsimp only [coverDeg]; omega
  hdeg_u := by dsimp only [coverDeg]; omega
  h4_u := by dsimp only [coverDeg]; omega
  den_eq := by dsimp only [coverPoly, uPoly, vPoly]; ring
  unit_eq := by dsimp only [coverPoly, quarticF, uPoly, vPoly]; ring

private noncomputable def tspec_05 (k : Type u) [CommRing k] : TransSpec k 0 5 where
  deg := 5
  n0 := x0 * x1 * x2 * vPoly
  n1 := x1 * vPoly ^ 2 - x0 * x2 * x3 * uPoly
  den := x0 * x2 ^ 2 * vPoly
  eDen := 2
  denMul := x0 * x1 ^ 2 * vPoly
  eUnit := 1
  u0 := 1
  qUnit :=
    0
  hn0 := ih_eq ((((ih_x 0).mul (ih_x 1)).mul (ih_x 2)).mul ih_v) (by omega)
  hn1 := ih_eq (ih_sub ((ih_x 1).mul (ih_vp 2)) ((((ih_x 0).mul (ih_x 2)).mul (ih_x 3)).mul
    ih_u)) (by omega)
  hden := ih_eq (((ih_x 0).mul (ih_xp 2 2)).mul ih_v) (by omega)
  hdm := by dsimp only [coverDeg]; exact ih_eq (((ih_x 0).mul (ih_xp 1 2)).mul ih_v) (by omega)
  hu0 := by dsimp only [coverDeg]; exact ih_eq (isHomogeneous_one (Fin 4) k) (by omega)
  hqU := by
    dsimp only [coverDeg]
    exact isHomogeneous_zero (Fin 4) k _
  heDen := by omega
  heUnit := by omega
  hdeg_le := by dsimp only [coverDeg]; omega
  hdeg_u := by dsimp only [coverDeg]; omega
  h4_u := by dsimp only [coverDeg]; omega
  den_eq := by dsimp only [coverPoly, uPoly, vPoly]; ring
  unit_eq := by dsimp only [coverPoly, quarticF, uPoly, vPoly]; ring

private noncomputable def tspec_12 (k : Type u) [CommRing k] : TransSpec k 1 2 where
  deg := 3
  n0 := x2 * uPoly
  n1 := -(x0 * vPoly)
  den := x1 * uPoly
  eDen := 1
  denMul := x2 * x3
  eUnit := 1
  u0 := x1 * x3
  qUnit :=
    0
  hn0 := ih_eq ((ih_x 2).mul ih_u) (by omega)
  hn1 := ih_eq ((ih_x 0).mul ih_v).neg (by omega)
  hden := ih_eq ((ih_x 1).mul ih_u) (by omega)
  hdm := by dsimp only [coverDeg]; exact ih_eq ((ih_x 2).mul (ih_x 3)) (by omega)
  hu0 := by dsimp only [coverDeg]; exact ih_eq ((ih_x 1).mul (ih_x 3)) (by omega)
  hqU := by
    dsimp only [coverDeg]
    exact isHomogeneous_zero (Fin 4) k _
  heDen := by omega
  heUnit := by omega
  hdeg_le := by dsimp only [coverDeg]; omega
  hdeg_u := by dsimp only [coverDeg]; omega
  h4_u := by dsimp only [coverDeg]; omega
  den_eq := by dsimp only [coverPoly, uPoly, vPoly]; ring
  unit_eq := by dsimp only [coverPoly, quarticF, uPoly, vPoly]; ring

private noncomputable def tspec_13 (k : Type u) [CommRing k] : TransSpec k 1 3 where
  deg := 3
  n0 := -(x2 * uPoly)
  n1 := x0 * vPoly
  den := x1 * vPoly
  eDen := 1
  denMul := x3 ^ 2
  eUnit := 1
  u0 := x0 * x3
  qUnit :=
    -(x3)
  hn0 := ih_eq ((ih_x 2).mul ih_u).neg (by omega)
  hn1 := ih_eq ((ih_x 0).mul ih_v) (by omega)
  hden := ih_eq ((ih_x 1).mul ih_v) (by omega)
  hdm := by dsimp only [coverDeg]; exact ih_eq (ih_xp 3 2) (by omega)
  hu0 := by dsimp only [coverDeg]; exact ih_eq ((ih_x 0).mul (ih_x 3)) (by omega)
  hqU := by
    dsimp only [coverDeg]
    exact ih_eq (ih_x 3).neg (by omega)
  heDen := by omega
  heUnit := by omega
  hdeg_le := by dsimp only [coverDeg]; omega
  hdeg_u := by dsimp only [coverDeg]; omega
  h4_u := by dsimp only [coverDeg]; omega
  den_eq := by dsimp only [coverPoly, uPoly, vPoly]; ring
  unit_eq := by dsimp only [coverPoly, quarticF, uPoly, vPoly]; ring

private noncomputable def tspec_14 (k : Type u) [CommRing k] : TransSpec k 1 4 where
  deg := 5
  n0 := x0 * x1 * x3 * uPoly
  n1 := x0 * uPoly ^ 2 - x1 * x2 * x3 * vPoly
  den := x1 * x3 ^ 2 * uPoly
  eDen := 2
  denMul := x0 ^ 2 * x1 * uPoly
  eUnit := 1
  u0 := 1
  qUnit :=
    0
  hn0 := ih_eq ((((ih_x 0).mul (ih_x 1)).mul (ih_x 3)).mul ih_u) (by omega)
  hn1 := ih_eq (ih_sub ((ih_x 0).mul (ih_up 2)) ((((ih_x 1).mul (ih_x 2)).mul (ih_x 3)).mul
    ih_v)) (by omega)
  hden := ih_eq (((ih_x 1).mul (ih_xp 3 2)).mul ih_u) (by omega)
  hdm := by dsimp only [coverDeg]; exact ih_eq (((ih_xp 0 2).mul (ih_x 1)).mul ih_u) (by omega)
  hu0 := by dsimp only [coverDeg]; exact ih_eq (isHomogeneous_one (Fin 4) k) (by omega)
  hqU := by
    dsimp only [coverDeg]
    exact isHomogeneous_zero (Fin 4) k _
  heDen := by omega
  heUnit := by omega
  hdeg_le := by dsimp only [coverDeg]; omega
  hdeg_u := by dsimp only [coverDeg]; omega
  h4_u := by dsimp only [coverDeg]; omega
  den_eq := by dsimp only [coverPoly, uPoly, vPoly]; ring
  unit_eq := by dsimp only [coverPoly, quarticF, uPoly, vPoly]; ring

private noncomputable def tspec_15 (k : Type u) [CommRing k] : TransSpec k 1 5 where
  deg := 5
  n0 := -(x0 * x1 * x3 * uPoly)
  n1 := x1 * x2 * x3 * vPoly - x0 * uPoly ^ 2
  den := x1 * x3 ^ 2 * vPoly
  eDen := 2
  denMul := x1 ^ 3 * vPoly
  eUnit := 2
  u0 := x1 ^ 2 * x2 * vPoly
  qUnit :=
    -(x1 ^ 5 * x3) + x1 ^ 3 * x3 ^ 3
  hn0 := ih_eq ((((ih_x 0).mul (ih_x 1)).mul (ih_x 3)).mul ih_u).neg (by omega)
  hn1 := ih_eq (ih_sub ((((ih_x 1).mul (ih_x 2)).mul (ih_x 3)).mul ih_v) ((ih_x 0).mul
    (ih_up 2))) (by omega)
  hden := ih_eq (((ih_x 1).mul (ih_xp 3 2)).mul ih_v) (by omega)
  hdm := by dsimp only [coverDeg]; exact ih_eq ((ih_xp 1 3).mul ih_v) (by omega)
  hu0 := by dsimp only [coverDeg]; exact ih_eq (((ih_xp 1 2).mul (ih_x 2)).mul ih_v) (by omega)
  hqU := by
    dsimp only [coverDeg]
    exact ih_eq (((ih_xp 1 5).mul (ih_x 3)).neg.add ((ih_xp 1 3).mul (ih_xp 3 3))) (by omega)
  heDen := by omega
  heUnit := by omega
  hdeg_le := by dsimp only [coverDeg]; omega
  hdeg_u := by dsimp only [coverDeg]; omega
  h4_u := by dsimp only [coverDeg]; omega
  den_eq := by dsimp only [coverPoly, uPoly, vPoly]; ring
  unit_eq := by dsimp only [coverPoly, quarticF, uPoly, vPoly]; ring

private noncomputable def tspec_23 (k : Type u) [CommRing k] : TransSpec k 2 3 where
  deg := 2
  n0 := -uPoly
  n1 := 0
  den := vPoly
  eDen := 1
  denMul := x2 * x3 * uPoly
  eUnit := 1
  u0 := -(x2 * x3 * vPoly)
  qUnit :=
    0
  hn0 := ih_eq ih_u.neg (by omega)
  hn1 := isHomogeneous_zero (Fin 4) k _
  hden := ih_eq ih_v (by omega)
  hdm := by dsimp only [coverDeg]; exact ih_eq (((ih_x 2).mul (ih_x 3)).mul ih_u) (by omega)
  hu0 := by dsimp only [coverDeg]; exact ih_eq (((ih_x 2).mul (ih_x 3)).mul ih_v).neg (by omega)
  hqU := by
    dsimp only [coverDeg]
    exact isHomogeneous_zero (Fin 4) k _
  heDen := by omega
  heUnit := by omega
  hdeg_le := by dsimp only [coverDeg]; omega
  hdeg_u := by dsimp only [coverDeg]; omega
  h4_u := by dsimp only [coverDeg]; omega
  den_eq := by dsimp only [coverPoly, uPoly, vPoly]; ring
  unit_eq := by dsimp only [coverPoly, quarticF, uPoly, vPoly]; ring

private noncomputable def tspec_24 (k : Type u) [CommRing k] : TransSpec k 2 4 where
  deg := 7
  n0 := -(x1 ^ 2 * x2 * uPoly * vPoly)
  n1 := x1 * x2 * x3 * uPoly ^ 2 - x0 * x1 ^ 2 * vPoly ^ 2
  den := x2 ^ 3 * uPoly ^ 2
  eDen := 3
  denMul := x0 ^ 3 * uPoly ^ 4
  eUnit := 3
  u0 := -(x0 * x3 ^ 2 * uPoly ^ 3 * vPoly)
  qUnit :=
    -(x0 ^ 12 * x2 ^ 2) + 5 * x0 ^ 10 * x2 ^ 4 + x0 ^ 9 * x1 ^ 3 * x2 * x3 -
      x0 ^ 9 * x1 * x2 * x3 ^ 3 - 10 * x0 ^ 8 * x2 ^ 6 - 4 * x0 ^ 7 * x1 ^ 3 * x2 ^ 3 * x3 +
      4 * x0 ^ 7 * x1 * x2 ^ 3 * x3 ^ 3 + 10 * x0 ^ 6 * x2 ^ 8 +
      6 * x0 ^ 5 * x1 ^ 3 * x2 ^ 5 * x3 - 6 * x0 ^ 5 * x1 * x2 ^ 5 * x3 ^ 3 -
      5 * x0 ^ 4 * x2 ^ 10 - 4 * x0 ^ 3 * x1 ^ 3 * x2 ^ 7 * x3 +
      4 * x0 ^ 3 * x1 * x2 ^ 7 * x3 ^ 3 + x0 ^ 2 * x2 ^ 12 + x0 * x1 ^ 3 * x2 ^ 9 * x3 -
      x0 * x1 * x2 ^ 9 * x3 ^ 3
  hn0 := ih_eq ((((ih_xp 1 2).mul (ih_x 2)).mul ih_u).mul ih_v).neg (by omega)
  hn1 := ih_eq (ih_sub ((((ih_x 1).mul (ih_x 2)).mul (ih_x 3)).mul (ih_up 2)) (((ih_x 0).mul
    (ih_xp 1 2)).mul (ih_vp 2))) (by omega)
  hden := ih_eq ((ih_xp 2 3).mul (ih_up 2)) (by omega)
  hdm := by dsimp only [coverDeg]; exact ih_eq ((ih_xp 0 3).mul (ih_up 4)) (by omega)
  hu0 := by dsimp only [coverDeg]; exact ih_eq ((((ih_x 0).mul (ih_xp 3 2)).mul (ih_up 3)).mul
    ih_v).neg (by omega)
  hqU := by
    dsimp only [coverDeg]
    exact ih_eq (ih_sub ((((ih_sub (ih_sub (ih_sub ((((ih_sub (ih_sub (ih_sub ((((ih_xp 0 12).mul
      (ih_xp 2 2)).neg.add (((ih_ofNat 5).mul (ih_xp 0 10)).mul (ih_xp 2 4))).add
      ((((ih_xp 0 9).mul (ih_xp 1 3)).mul (ih_x 2)).mul (ih_x 3))) ((((ih_xp 0 9).mul
      (ih_x 1)).mul (ih_x 2)).mul (ih_xp 3 3))) (((ih_ofNat 10).mul (ih_xp 0 8)).mul
      (ih_xp 2 6))) (((((ih_ofNat 4).mul (ih_xp 0 7)).mul (ih_xp 1 3)).mul (ih_xp 2 3)).mul
      (ih_x 3))).add (((((ih_ofNat 4).mul (ih_xp 0 7)).mul (ih_x 1)).mul (ih_xp 2 3)).mul
      (ih_xp 3 3))).add (((ih_ofNat 10).mul (ih_xp 0 6)).mul (ih_xp 2 8))).add
      (((((ih_ofNat 6).mul (ih_xp 0 5)).mul (ih_xp 1 3)).mul (ih_xp 2 5)).mul
      (ih_x 3))) (((((ih_ofNat 6).mul (ih_xp 0 5)).mul (ih_x 1)).mul (ih_xp 2 5)).mul
      (ih_xp 3 3))) (((ih_ofNat 5).mul (ih_xp 0 4)).mul (ih_xp 2 10))) (((((ih_ofNat 4).mul
      (ih_xp 0 3)).mul (ih_xp 1 3)).mul (ih_xp 2 7)).mul (ih_x 3))).add (((((ih_ofNat 4).mul
      (ih_xp 0 3)).mul (ih_x 1)).mul (ih_xp 2 7)).mul (ih_xp 3 3))).add ((ih_xp 0 2).mul
      (ih_xp 2 12))).add ((((ih_x 0).mul (ih_xp 1 3)).mul (ih_xp 2 9)).mul
      (ih_x 3))) ((((ih_x 0).mul (ih_x 1)).mul (ih_xp 2 9)).mul (ih_xp 3 3))) (by omega)
  heDen := by omega
  heUnit := by omega
  hdeg_le := by dsimp only [coverDeg]; omega
  hdeg_u := by dsimp only [coverDeg]; omega
  h4_u := by dsimp only [coverDeg]; omega
  den_eq := by dsimp only [coverPoly, uPoly, vPoly]; ring
  unit_eq := by dsimp only [coverPoly, quarticF, uPoly, vPoly]; ring

private noncomputable def tspec_25 (k : Type u) [CommRing k] : TransSpec k 2 5 where
  deg := 8
  n0 := x1 ^ 3 * x2 * uPoly * vPoly
  n1 := x1 ^ 2 * (x0 * x1 * vPoly ^ 2 - x2 * x3 * uPoly ^ 2)
  den := x1 * x2 ^ 3 * uPoly * vPoly
  eDen := 3
  denMul := x1 ^ 2 * uPoly ^ 2 * vPoly ^ 2
  eUnit := 3
  u0 := x2 ^ 2 * uPoly ^ 2 * vPoly ^ 2
  qUnit :=
    0
  hn0 := ih_eq ((((ih_xp 1 3).mul (ih_x 2)).mul ih_u).mul ih_v) (by omega)
  hn1 := ih_eq ((ih_xp 1 2).mul (ih_sub (((ih_x 0).mul (ih_x 1)).mul (ih_vp 2)) (((ih_x 2).mul
    (ih_x 3)).mul (ih_up 2)))) (by omega)
  hden := ih_eq ((((ih_x 1).mul (ih_xp 2 3)).mul ih_u).mul ih_v) (by omega)
  hdm := by dsimp only [coverDeg]; exact ih_eq (((ih_xp 1 2).mul (ih_up 2)).mul
    (ih_vp 2)) (by omega)
  hu0 := by dsimp only [coverDeg]; exact ih_eq (((ih_xp 2 2).mul (ih_up 2)).mul
    (ih_vp 2)) (by omega)
  hqU := by
    dsimp only [coverDeg]
    exact isHomogeneous_zero (Fin 4) k _
  heDen := by omega
  heUnit := by omega
  hdeg_le := by dsimp only [coverDeg]; omega
  hdeg_u := by dsimp only [coverDeg]; omega
  h4_u := by dsimp only [coverDeg]; omega
  den_eq := by dsimp only [coverPoly, uPoly, vPoly]; ring
  unit_eq := by dsimp only [coverPoly, quarticF, uPoly, vPoly]; ring

private noncomputable def tspec_34 (k : Type u) [CommRing k] : TransSpec k 3 4 where
  deg := 8
  n0 := x0 ^ 3 * x3 * uPoly * vPoly
  n1 := x0 ^ 2 * (x0 * x1 * uPoly ^ 2 - x2 * x3 * vPoly ^ 2)
  den := x0 * x3 ^ 3 * uPoly * vPoly
  eDen := 3
  denMul := x0 ^ 2 * uPoly ^ 2 * vPoly ^ 2
  eUnit := 3
  u0 := x3 ^ 2 * uPoly ^ 2 * vPoly ^ 2
  qUnit :=
    0
  hn0 := ih_eq ((((ih_xp 0 3).mul (ih_x 3)).mul ih_u).mul ih_v) (by omega)
  hn1 := ih_eq ((ih_xp 0 2).mul (ih_sub (((ih_x 0).mul (ih_x 1)).mul (ih_up 2)) (((ih_x 2).mul
    (ih_x 3)).mul (ih_vp 2)))) (by omega)
  hden := ih_eq ((((ih_x 0).mul (ih_xp 3 3)).mul ih_u).mul ih_v) (by omega)
  hdm := by dsimp only [coverDeg]; exact ih_eq (((ih_xp 0 2).mul (ih_up 2)).mul
    (ih_vp 2)) (by omega)
  hu0 := by dsimp only [coverDeg]; exact ih_eq (((ih_xp 3 2).mul (ih_up 2)).mul
    (ih_vp 2)) (by omega)
  hqU := by
    dsimp only [coverDeg]
    exact isHomogeneous_zero (Fin 4) k _
  heDen := by omega
  heUnit := by omega
  hdeg_le := by dsimp only [coverDeg]; omega
  hdeg_u := by dsimp only [coverDeg]; omega
  h4_u := by dsimp only [coverDeg]; omega
  den_eq := by dsimp only [coverPoly, uPoly, vPoly]; ring
  unit_eq := by dsimp only [coverPoly, quarticF, uPoly, vPoly]; ring

private noncomputable def tspec_35 (k : Type u) [CommRing k] : TransSpec k 3 5 where
  deg := 7
  n0 := -(x0 ^ 2 * x3 * uPoly * vPoly)
  n1 := x0 * x2 * x3 * vPoly ^ 2 - x0 ^ 2 * x1 * uPoly ^ 2
  den := x3 ^ 3 * vPoly ^ 2
  eDen := 3
  denMul := x1 ^ 3 * vPoly ^ 4
  eUnit := 3
  u0 := -(x1 * x2 ^ 2 * uPoly * vPoly ^ 3)
  qUnit :=
    x0 ^ 3 * x1 ^ 9 * x2 * x3 - 4 * x0 ^ 3 * x1 ^ 7 * x2 * x3 ^ 3 +
      6 * x0 ^ 3 * x1 ^ 5 * x2 * x3 ^ 5 - 4 * x0 ^ 3 * x1 ^ 3 * x2 * x3 ^ 7 +
      x0 ^ 3 * x1 * x2 * x3 ^ 9 - x0 * x1 ^ 9 * x2 ^ 3 * x3 +
      4 * x0 * x1 ^ 7 * x2 ^ 3 * x3 ^ 3 - 6 * x0 * x1 ^ 5 * x2 ^ 3 * x3 ^ 5 +
      4 * x0 * x1 ^ 3 * x2 ^ 3 * x3 ^ 7 - x0 * x1 * x2 ^ 3 * x3 ^ 9 - x1 ^ 12 * x3 ^ 2 +
      5 * x1 ^ 10 * x3 ^ 4 - 10 * x1 ^ 8 * x3 ^ 6 + 10 * x1 ^ 6 * x3 ^ 8 -
      5 * x1 ^ 4 * x3 ^ 10 + x1 ^ 2 * x3 ^ 12
  hn0 := ih_eq ((((ih_xp 0 2).mul (ih_x 3)).mul ih_u).mul ih_v).neg (by omega)
  hn1 := ih_eq (ih_sub ((((ih_x 0).mul (ih_x 2)).mul (ih_x 3)).mul (ih_vp 2)) (((ih_xp 0 2).mul
    (ih_x 1)).mul (ih_up 2))) (by omega)
  hden := ih_eq ((ih_xp 3 3).mul (ih_vp 2)) (by omega)
  hdm := by dsimp only [coverDeg]; exact ih_eq ((ih_xp 1 3).mul (ih_vp 4)) (by omega)
  hu0 := by dsimp only [coverDeg]; exact ih_eq ((((ih_x 1).mul (ih_xp 2 2)).mul ih_u).mul
    (ih_vp 3)).neg (by omega)
  hqU := by
    dsimp only [coverDeg]
    exact ih_eq ((ih_sub ((ih_sub ((ih_sub (ih_sub ((ih_sub ((ih_sub ((ih_sub ((ih_sub ((((ih_xp 0 3).mul
      (ih_xp 1 9)).mul (ih_x 2)).mul (ih_x 3)) (((((ih_ofNat 4).mul (ih_xp 0 3)).mul
      (ih_xp 1 7)).mul (ih_x 2)).mul (ih_xp 3 3))).add (((((ih_ofNat 6).mul (ih_xp 0 3)).mul
      (ih_xp 1 5)).mul (ih_x 2)).mul (ih_xp 3 5))) (((((ih_ofNat 4).mul (ih_xp 0 3)).mul
      (ih_xp 1 3)).mul (ih_x 2)).mul (ih_xp 3 7))).add ((((ih_xp 0 3).mul (ih_x 1)).mul
      (ih_x 2)).mul (ih_xp 3 9))) ((((ih_x 0).mul (ih_xp 1 9)).mul (ih_xp 2 3)).mul (ih_x 3))).add
      (((((ih_ofNat 4).mul (ih_x 0)).mul (ih_xp 1 7)).mul (ih_xp 2 3)).mul
      (ih_xp 3 3))) (((((ih_ofNat 6).mul (ih_x 0)).mul (ih_xp 1 5)).mul (ih_xp 2 3)).mul
      (ih_xp 3 5))).add (((((ih_ofNat 4).mul (ih_x 0)).mul (ih_xp 1 3)).mul (ih_xp 2 3)).mul
      (ih_xp 3 7))) ((((ih_x 0).mul (ih_x 1)).mul (ih_xp 2 3)).mul (ih_xp 3 9))) ((ih_xp 1 12).mul
      (ih_xp 3 2))).add (((ih_ofNat 5).mul (ih_xp 1 10)).mul (ih_xp 3 4))) (((ih_ofNat 10).mul
      (ih_xp 1 8)).mul (ih_xp 3 6))).add (((ih_ofNat 10).mul (ih_xp 1 6)).mul
      (ih_xp 3 8))) (((ih_ofNat 5).mul (ih_xp 1 4)).mul (ih_xp 3 10))).add ((ih_xp 1 2).mul
      (ih_xp 3 12))) (by omega)
  heDen := by omega
  heUnit := by omega
  hdeg_le := by dsimp only [coverDeg]; omega
  hdeg_u := by dsimp only [coverDeg]; omega
  h4_u := by dsimp only [coverDeg]; omega
  den_eq := by dsimp only [coverPoly, uPoly, vPoly]; ring
  unit_eq := by dsimp only [coverPoly, quarticF, uPoly, vPoly]; ring

private noncomputable def tspec_45 (k : Type u) [CommRing k] : TransSpec k 4 5 where
  deg := 2
  n0 := -uPoly
  n1 := 0
  den := vPoly
  eDen := 1
  denMul := x0 * x1 * uPoly
  eUnit := 1
  u0 := -(x0 * x1 * vPoly)
  qUnit :=
    0
  hn0 := ih_eq ih_u.neg (by omega)
  hn1 := isHomogeneous_zero (Fin 4) k _
  hden := ih_eq ih_v (by omega)
  hdm := by dsimp only [coverDeg]; exact ih_eq (((ih_x 0).mul (ih_x 1)).mul ih_u) (by omega)
  hu0 := by dsimp only [coverDeg]; exact ih_eq (((ih_x 0).mul (ih_x 1)).mul ih_v).neg (by omega)
  hqU := by
    dsimp only [coverDeg]
    exact isHomogeneous_zero (Fin 4) k _
  heDen := by omega
  heUnit := by omega
  hdeg_le := by dsimp only [coverDeg]; omega
  hdeg_u := by dsimp only [coverDeg]; omega
  h4_u := by dsimp only [coverDeg]; omega
  den_eq := by dsimp only [coverPoly, uPoly, vPoly]; ring
  unit_eq := by dsimp only [coverPoly, quarticF, uPoly, vPoly]; ring

private lemma tspec_dual_unit {k : Type u} [Field k] {i j : Fin 6} (T : TransSpec k i j) :
    let mapI : P4 k →+* P4 (DualNumber k) := MvPolynomial.map (algebraMap k (DualNumber k))
    let eps : P4 (DualNumber k) := C (DualNumber.eps : DualNumber k)
    let w : P4 k := (coverPoly k i * coverPoly k j) ^ T.eUnit
    let b0 : P4 k := T.u0 * w
    let b1 : P4 k := T.u0 * (T.qUnit * deformG k - T.n1 * T.u0)
    let q0 : P4 k := T.qUnit * w
    let q1 : P4 k := T.qUnit * (T.qUnit * deformG k - T.n1 * T.u0)
    (mapI T.n0 + eps * mapI T.n1) * (mapI b0 + eps * mapI b1) -
      (coverPoly (DualNumber k) i * coverPoly (DualNumber k) j) ^ (2 * T.eUnit) =
      (mapI q0 + eps * mapI q1) * deformF k := by
  intro mapI eps w b0 b1 q0 q1
  have heps2 : eps * eps = 0 := by
    dsimp only [eps]; rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
  have hcov : ∀ m : Fin 6, mapI (coverPoly k m) = coverPoly (DualNumber k) m := fun m => by
    fin_cases m <;> simp [mapI, coverPoly, uPoly, vPoly, x0, x1, x2, x3]
  have hqF : mapI (quarticF k) = quarticF (DualNumber k) := by
    simp [mapI, quarticF, uPoly, vPoly, x0, x1, x2, x3]
  have hdG : mapI (deformG k) = deformG (DualNumber k) := by
    simp [mapI, deformG, x0, x1, x2, x3]
  have hw : mapI (w ^ 2) =
      (coverPoly (DualNumber k) i * coverPoly (DualNumber k) j) ^ (2 * T.eUnit) := by
    dsimp only [w]; rw [map_pow, map_pow, map_mul, hcov i, hcov j, ← pow_mul, mul_comm T.eUnit 2]
  have hfst : T.n0 * b0 - w ^ 2 = q0 * quarticF k := by
    dsimp only [b0, q0]; linear_combination T.unit_eq * w
  have hsnd : T.n0 * b1 + T.n1 * b0 = q0 * deformG k + q1 * quarticF k := by
    dsimp only [b0, b1, q0, q1]
    linear_combination T.unit_eq * (T.qUnit * deformG k - T.n1 * T.u0)
  have hf' : mapI T.n0 * mapI b0 -
      (coverPoly (DualNumber k) i * coverPoly (DualNumber k) j) ^ (2 * T.eUnit) =
      mapI q0 * quarticF (DualNumber k) := by
    have h := congrArg mapI hfst
    rw [map_sub, map_mul mapI T.n0 b0, map_mul mapI q0 (quarticF k), hw, hqF] at h
    exact h
  have hs' : mapI T.n0 * mapI b1 + mapI T.n1 * mapI b0 =
      mapI q0 * deformG (DualNumber k) + mapI q1 * quarticF (DualNumber k) := by
    have h := congrArg mapI hsnd
    rw [map_add, map_mul mapI T.n0 b1, map_mul mapI T.n1 b0, map_add,
      map_mul mapI q0 (deformG k), map_mul mapI q1 (quarticF k), hdG, hqF] at h
    exact h
  change _ = _ * (quarticF (DualNumber k) + eps * deformG (DualNumber k))
  linear_combination hf' + eps * hs' +
    (mapI T.n1 * mapI b1 - mapI q1 * deformG (DualNumber k)) * heps2

private def cocycleTripleProp (k : Type u) [CommRing k] {i j m : Fin 6}
    (A : TransSpec k i j) (B : TransSpec k j m) (D : TransSpec k i m) : Prop :=
  ∃ q0 q1 : P4 k,
    A.n0 * B.n0 * D.den - D.n0 * A.den * B.den = q0 * quarticF k ∧
    (A.n0 * B.n1 + A.n1 * B.n0) * D.den - D.n1 * A.den * B.den =
      q0 * deformG k + q1 * quarticF k

private lemma cocycleTriple_dual {k : Type u} [Field k] {i j m : Fin 6}
    {A : TransSpec k i j} {B : TransSpec k j m} {D : TransSpec k i m}
    (h : cocycleTripleProp k A B D) :
    let mapI : P4 k →+* P4 (DualNumber k) := MvPolynomial.map (algebraMap k (DualNumber k))
    let eps : P4 (DualNumber k) := C (DualNumber.eps : DualNumber k)
    ∃ Q : P4 (DualNumber k),
      (mapI A.n0 + eps * mapI A.n1) * (mapI B.n0 + eps * mapI B.n1) * mapI D.den -
        (mapI D.n0 + eps * mapI D.n1) * mapI A.den * mapI B.den = Q * deformF k := by
  intro mapI eps
  rcases h with ⟨q0, q1, h0, h1⟩
  refine ⟨mapI q0 + eps * mapI q1, ?_⟩
  have heps2 : eps * eps = 0 := by
    dsimp only [eps]; rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
  have hqF : mapI (quarticF k) = quarticF (DualNumber k) := by
    simp [mapI, quarticF, uPoly, vPoly, x0, x1, x2, x3]
  have hdG : mapI (deformG k) = deformG (DualNumber k) := by
    simp [mapI, deformG, x0, x1, x2, x3]
  have h0' := congrArg mapI h0; simp only [map_sub, map_mul, hqF] at h0'
  have h1' := congrArg mapI h1; simp only [map_sub, map_add, map_mul, hqF, hdG] at h1'
  change _ = _ * (quarticF (DualNumber k) + eps * deformG (DualNumber k))
  linear_combination h0' + eps * h1' +
    (mapI A.n1 * mapI B.n1 * mapI D.den - mapI q1 * deformG (DualNumber k)) * heps2

private lemma ctriple_012 (k : Type u) [CommRing k] :
    cocycleTripleProp k (tspec_01 k) (tspec_12 k) (tspec_02 k) :=
  ⟨
    x0 ^ 3 * x2 - x0 * x2 ^ 3,
    0,
    by dsimp only [tspec_01, tspec_12, tspec_02, quarticF, uPoly, vPoly]; ring,
    by dsimp only [tspec_01, tspec_12, tspec_02, quarticF, deformG, uPoly, vPoly]; ring⟩

private lemma ctriple_013 (k : Type u) [CommRing k] :
    cocycleTripleProp k (tspec_01 k) (tspec_13 k) (tspec_03 k) :=
  ⟨
    -(x0 * x1 ^ 2 * x2) + x0 * x2 * x3 ^ 2,
    0,
    by dsimp only [tspec_01, tspec_13, tspec_03, quarticF, uPoly, vPoly]; ring,
    by dsimp only [tspec_01, tspec_13, tspec_03, quarticF, deformG, uPoly, vPoly]; ring⟩

private lemma ctriple_014 (k : Type u) [CommRing k] :
    cocycleTripleProp k (tspec_01 k) (tspec_14 k) (tspec_04 k) :=
  ⟨
    x0 ^ 4 * x1 * x2 ^ 2 * x3 - x0 ^ 2 * x1 * x2 ^ 4 * x3,
    x0 ^ 6 * x2 ^ 2 - 2 * x0 ^ 4 * x2 ^ 4 + x0 ^ 3 * x1 ^ 3 * x2 * x3 -
      x0 ^ 3 * x1 * x2 * x3 ^ 3 + x0 ^ 2 * x2 ^ 6 - x0 * x1 ^ 3 * x2 ^ 3 * x3 +
      x0 * x1 * x2 ^ 3 * x3 ^ 3,
    by dsimp only [tspec_01, tspec_14, tspec_04, quarticF, uPoly, vPoly]; ring,
    by dsimp only [tspec_01, tspec_14, tspec_04, quarticF, deformG, uPoly, vPoly]; ring⟩

private lemma ctriple_015 (k : Type u) [CommRing k] :
    cocycleTripleProp k (tspec_01 k) (tspec_15 k) (tspec_05 k) :=
  ⟨
    -(x0 ^ 2 * x1 ^ 3 * x2 ^ 2 * x3) + x0 ^ 2 * x1 * x2 ^ 2 * x3 ^ 3,
    -(x0 ^ 4 * x1 ^ 2 * x2 ^ 2) + x0 ^ 4 * x2 ^ 2 * x3 ^ 2 + x0 ^ 2 * x1 ^ 2 * x2 ^ 4 -
      x0 ^ 2 * x2 ^ 4 * x3 ^ 2 - x0 * x1 ^ 5 * x2 * x3 + 2 * x0 * x1 ^ 3 * x2 * x3 ^ 3 -
      x0 * x1 * x2 * x3 ^ 5,
    by dsimp only [tspec_01, tspec_15, tspec_05, quarticF, uPoly, vPoly]; ring,
    by dsimp only [tspec_01, tspec_15, tspec_05, quarticF, deformG, uPoly, vPoly]; ring⟩

private lemma ctriple_023 (k : Type u) [CommRing k] :
    cocycleTripleProp k (tspec_02 k) (tspec_23 k) (tspec_03 k) :=
  ⟨
    0,
    0,
    by dsimp only [tspec_02, tspec_23, tspec_03, quarticF, uPoly, vPoly]; ring,
    by dsimp only [tspec_02, tspec_23, tspec_03, quarticF, deformG, uPoly, vPoly]; ring⟩

private lemma ctriple_024 (k : Type u) [CommRing k] :
    cocycleTripleProp k (tspec_02 k) (tspec_24 k) (tspec_04 k) :=
  ⟨
    x0 ^ 5 * x1 ^ 3 * x2 ^ 3 - x0 ^ 5 * x1 * x2 ^ 3 * x3 ^ 2 - 2 * x0 ^ 3 * x1 ^ 3 * x2 ^ 5 +
      2 * x0 ^ 3 * x1 * x2 ^ 5 * x3 ^ 2 + x0 * x1 ^ 3 * x2 ^ 7 - x0 * x1 * x2 ^ 7 * x3 ^ 2,
    -(x0 ^ 7 * x2 ^ 3 * x3) + 3 * x0 ^ 5 * x2 ^ 5 * x3 + x0 ^ 4 * x1 ^ 5 * x2 ^ 2 -
      2 * x0 ^ 4 * x1 ^ 3 * x2 ^ 2 * x3 ^ 2 + x0 ^ 4 * x1 * x2 ^ 2 * x3 ^ 4 -
      3 * x0 ^ 3 * x2 ^ 7 * x3 - x0 ^ 2 * x1 ^ 5 * x2 ^ 4 +
      2 * x0 ^ 2 * x1 ^ 3 * x2 ^ 4 * x3 ^ 2 - x0 ^ 2 * x1 * x2 ^ 4 * x3 ^ 4 + x0 * x2 ^ 9 * x3,
    by dsimp only [tspec_02, tspec_24, tspec_04, quarticF, uPoly, vPoly]; ring,
    by dsimp only [tspec_02, tspec_24, tspec_04, quarticF, deformG, uPoly, vPoly]; ring⟩

private lemma ctriple_025 (k : Type u) [CommRing k] :
    cocycleTripleProp k (tspec_02 k) (tspec_25 k) (tspec_05 k) :=
  ⟨
    -(x0 ^ 3 * x1 ^ 6 * x2 ^ 3) + 2 * x0 ^ 3 * x1 ^ 4 * x2 ^ 3 * x3 ^ 2 -
      x0 ^ 3 * x1 ^ 2 * x2 ^ 3 * x3 ^ 4 + x0 * x1 ^ 6 * x2 ^ 5 -
      2 * x0 * x1 ^ 4 * x2 ^ 5 * x3 ^ 2 + x0 * x1 ^ 2 * x2 ^ 5 * x3 ^ 4,
    x0 ^ 5 * x1 ^ 3 * x2 ^ 3 * x3 - x0 ^ 5 * x1 * x2 ^ 3 * x3 ^ 3 -
      2 * x0 ^ 3 * x1 ^ 3 * x2 ^ 5 * x3 + 2 * x0 ^ 3 * x1 * x2 ^ 5 * x3 ^ 3 -
      x0 ^ 2 * x1 ^ 8 * x2 ^ 2 + 3 * x0 ^ 2 * x1 ^ 6 * x2 ^ 2 * x3 ^ 2 -
      3 * x0 ^ 2 * x1 ^ 4 * x2 ^ 2 * x3 ^ 4 + x0 ^ 2 * x1 ^ 2 * x2 ^ 2 * x3 ^ 6 +
      x0 * x1 ^ 3 * x2 ^ 7 * x3 - x0 * x1 * x2 ^ 7 * x3 ^ 3,
    by dsimp only [tspec_02, tspec_25, tspec_05, quarticF, uPoly, vPoly]; ring,
    by dsimp only [tspec_02, tspec_25, tspec_05, quarticF, deformG, uPoly, vPoly]; ring⟩

private lemma ctriple_034 (k : Type u) [CommRing k] :
    cocycleTripleProp k (tspec_03 k) (tspec_34 k) (tspec_04 k) :=
  ⟨
    x0 ^ 5 * x1 ^ 4 * x2 * x3 ^ 2 - 2 * x0 ^ 5 * x1 ^ 2 * x2 * x3 ^ 4 + x0 ^ 5 * x2 * x3 ^ 6 -
      x0 ^ 3 * x1 ^ 4 * x2 ^ 3 * x3 ^ 2 + 2 * x0 ^ 3 * x1 ^ 2 * x2 ^ 3 * x3 ^ 4 -
      x0 ^ 3 * x2 ^ 3 * x3 ^ 6,
    x0 ^ 4 * x1 ^ 6 * x3 ^ 2 - 3 * x0 ^ 4 * x1 ^ 4 * x3 ^ 4 + 3 * x0 ^ 4 * x1 ^ 2 * x3 ^ 6 -
      x0 ^ 4 * x3 ^ 8 - x0 ^ 2 * x1 ^ 6 * x2 ^ 2 * x3 ^ 2 +
      3 * x0 ^ 2 * x1 ^ 4 * x2 ^ 2 * x3 ^ 4 - 3 * x0 ^ 2 * x1 ^ 2 * x2 ^ 2 * x3 ^ 6 +
      x0 ^ 2 * x2 ^ 2 * x3 ^ 8,
    by dsimp only [tspec_03, tspec_34, tspec_04, quarticF, uPoly, vPoly]; ring,
    by dsimp only [tspec_03, tspec_34, tspec_04, quarticF, deformG, uPoly, vPoly]; ring⟩

private lemma ctriple_035 (k : Type u) [CommRing k] :
    cocycleTripleProp k (tspec_03 k) (tspec_35 k) (tspec_05 k) :=
  ⟨
    -(x0 ^ 2 * x1 ^ 6 * x2 * x3 ^ 2) + 3 * x0 ^ 2 * x1 ^ 4 * x2 * x3 ^ 4 -
      3 * x0 ^ 2 * x1 ^ 2 * x2 * x3 ^ 6 + x0 ^ 2 * x2 * x3 ^ 8,
    -(x0 * x1 ^ 8 * x3 ^ 2) + 4 * x0 * x1 ^ 6 * x3 ^ 4 - 6 * x0 * x1 ^ 4 * x3 ^ 6 +
      4 * x0 * x1 ^ 2 * x3 ^ 8 - x0 * x3 ^ 10,
    by dsimp only [tspec_03, tspec_35, tspec_05, quarticF, uPoly, vPoly]; ring,
    by dsimp only [tspec_03, tspec_35, tspec_05, quarticF, deformG, uPoly, vPoly]; ring⟩

private lemma ctriple_045_0 (k : Type u) [CommRing k] :
    (tspec_04 k).n0 * (tspec_45 k).n0 * (tspec_05 k).den -
      (tspec_05 k).n0 * (tspec_04 k).den * (tspec_45 k).den =
    (0) * quarticF k := by
  dsimp only [tspec_04, tspec_45, tspec_05, quarticF, uPoly, vPoly]; ring

private lemma ctriple_045_1 (k : Type u) [CommRing k] :
    ((tspec_04 k).n0 * (tspec_45 k).n1 + (tspec_04 k).n1 * (tspec_45 k).n0) *
        (tspec_05 k).den -
      (tspec_05 k).n1 * (tspec_04 k).den * (tspec_45 k).den =
    (0) * deformG k +
    (0) * quarticF k := by
  dsimp only [tspec_04, tspec_45, tspec_05, quarticF, deformG, uPoly, vPoly]; ring

private lemma ctriple_045 (k : Type u) [CommRing k] :
    cocycleTripleProp k (tspec_04 k) (tspec_45 k) (tspec_05 k) :=
  ⟨_, _, ctriple_045_0 k, ctriple_045_1 k⟩

private lemma ctriple_123 (k : Type u) [CommRing k] :
    cocycleTripleProp k (tspec_12 k) (tspec_23 k) (tspec_13 k) :=
  ⟨
    0,
    0,
    by dsimp only [tspec_12, tspec_23, tspec_13, quarticF, uPoly, vPoly]; ring,
    by dsimp only [tspec_12, tspec_23, tspec_13, quarticF, deformG, uPoly, vPoly]; ring⟩

private lemma ctriple_124 (k : Type u) [CommRing k] :
    cocycleTripleProp k (tspec_12 k) (tspec_24 k) (tspec_14 k) :=
  ⟨
    -(x0 ^ 6 * x1 ^ 2 * x2 ^ 2 * x3) + 3 * x0 ^ 4 * x1 ^ 2 * x2 ^ 4 * x3 -
      3 * x0 ^ 2 * x1 ^ 2 * x2 ^ 6 * x3 + x1 ^ 2 * x2 ^ 8 * x3,
    -(x0 ^ 8 * x1 * x2 ^ 2) + 4 * x0 ^ 6 * x1 * x2 ^ 4 - 6 * x0 ^ 4 * x1 * x2 ^ 6 +
      4 * x0 ^ 2 * x1 * x2 ^ 8 - x1 * x2 ^ 10,
    by dsimp only [tspec_12, tspec_24, tspec_14, quarticF, uPoly, vPoly]; ring,
    by dsimp only [tspec_12, tspec_24, tspec_14, quarticF, deformG, uPoly, vPoly]; ring⟩

private lemma ctriple_125 (k : Type u) [CommRing k] :
    cocycleTripleProp k (tspec_12 k) (tspec_25 k) (tspec_15 k) :=
  ⟨
    x0 ^ 4 * x1 ^ 5 * x2 ^ 2 * x3 - x0 ^ 4 * x1 ^ 3 * x2 ^ 2 * x3 ^ 3 -
      2 * x0 ^ 2 * x1 ^ 5 * x2 ^ 4 * x3 + 2 * x0 ^ 2 * x1 ^ 3 * x2 ^ 4 * x3 ^ 3 +
      x1 ^ 5 * x2 ^ 6 * x3 - x1 ^ 3 * x2 ^ 6 * x3 ^ 3,
    x0 ^ 6 * x1 ^ 4 * x2 ^ 2 - x0 ^ 6 * x1 ^ 2 * x2 ^ 2 * x3 ^ 2 -
      3 * x0 ^ 4 * x1 ^ 4 * x2 ^ 4 + 3 * x0 ^ 4 * x1 ^ 2 * x2 ^ 4 * x3 ^ 2 +
      3 * x0 ^ 2 * x1 ^ 4 * x2 ^ 6 - 3 * x0 ^ 2 * x1 ^ 2 * x2 ^ 6 * x3 ^ 2 - x1 ^ 4 * x2 ^ 8 +
      x1 ^ 2 * x2 ^ 8 * x3 ^ 2,
    by dsimp only [tspec_12, tspec_25, tspec_15, quarticF, uPoly, vPoly]; ring,
    by dsimp only [tspec_12, tspec_25, tspec_15, quarticF, deformG, uPoly, vPoly]; ring⟩

private lemma ctriple_134 (k : Type u) [CommRing k] :
    cocycleTripleProp k (tspec_13 k) (tspec_34 k) (tspec_14 k) :=
  ⟨
    -(x0 ^ 6 * x1 ^ 3 * x3 ^ 3) + x0 ^ 6 * x1 * x3 ^ 5 + 2 * x0 ^ 4 * x1 ^ 3 * x2 ^ 2 * x3 ^ 3 -
      2 * x0 ^ 4 * x1 * x2 ^ 2 * x3 ^ 5 - x0 ^ 2 * x1 ^ 3 * x2 ^ 4 * x3 ^ 3 +
      x0 ^ 2 * x1 * x2 ^ 4 * x3 ^ 5,
    -(x0 ^ 8 * x1 ^ 2 * x3 ^ 2) + 3 * x0 ^ 6 * x1 ^ 2 * x2 ^ 2 * x3 ^ 2 -
      3 * x0 ^ 4 * x1 ^ 2 * x2 ^ 4 * x3 ^ 2 + x0 ^ 3 * x1 ^ 5 * x2 * x3 ^ 3 -
      2 * x0 ^ 3 * x1 ^ 3 * x2 * x3 ^ 5 + x0 ^ 3 * x1 * x2 * x3 ^ 7 +
      x0 ^ 2 * x1 ^ 2 * x2 ^ 6 * x3 ^ 2 - x0 * x1 ^ 5 * x2 ^ 3 * x3 ^ 3 +
      2 * x0 * x1 ^ 3 * x2 ^ 3 * x3 ^ 5 - x0 * x1 * x2 ^ 3 * x3 ^ 7,
    by dsimp only [tspec_13, tspec_34, tspec_14, quarticF, uPoly, vPoly]; ring,
    by dsimp only [tspec_13, tspec_34, tspec_14, quarticF, deformG, uPoly, vPoly]; ring⟩

private lemma ctriple_135 (k : Type u) [CommRing k] :
    cocycleTripleProp k (tspec_13 k) (tspec_35 k) (tspec_15 k) :=
  ⟨
    x0 ^ 3 * x1 ^ 5 * x3 ^ 3 - 2 * x0 ^ 3 * x1 ^ 3 * x3 ^ 5 + x0 ^ 3 * x1 * x3 ^ 7 -
      x0 * x1 ^ 5 * x2 ^ 2 * x3 ^ 3 + 2 * x0 * x1 ^ 3 * x2 ^ 2 * x3 ^ 5 -
      x0 * x1 * x2 ^ 2 * x3 ^ 7,
    x0 ^ 5 * x1 ^ 4 * x3 ^ 2 - x0 ^ 5 * x1 ^ 2 * x3 ^ 4 -
      2 * x0 ^ 3 * x1 ^ 4 * x2 ^ 2 * x3 ^ 2 + 2 * x0 ^ 3 * x1 ^ 2 * x2 ^ 2 * x3 ^ 4 +
      x0 * x1 ^ 4 * x2 ^ 4 * x3 ^ 2 - x0 * x1 ^ 2 * x2 ^ 4 * x3 ^ 4 - x1 ^ 7 * x2 * x3 ^ 3 +
      3 * x1 ^ 5 * x2 * x3 ^ 5 - 3 * x1 ^ 3 * x2 * x3 ^ 7 + x1 * x2 * x3 ^ 9,
    by dsimp only [tspec_13, tspec_35, tspec_15, quarticF, uPoly, vPoly]; ring,
    by dsimp only [tspec_13, tspec_35, tspec_15, quarticF, deformG, uPoly, vPoly]; ring⟩

private lemma ctriple_145_0 (k : Type u) [CommRing k] :
    (tspec_14 k).n0 * (tspec_45 k).n0 * (tspec_15 k).den -
      (tspec_15 k).n0 * (tspec_14 k).den * (tspec_45 k).den =
    (0) * quarticF k := by
  dsimp only [tspec_14, tspec_45, tspec_15, quarticF, uPoly, vPoly]; ring

private lemma ctriple_145_1 (k : Type u) [CommRing k] :
    ((tspec_14 k).n0 * (tspec_45 k).n1 + (tspec_14 k).n1 * (tspec_45 k).n0) *
        (tspec_15 k).den -
      (tspec_15 k).n1 * (tspec_14 k).den * (tspec_45 k).den =
    (0) * deformG k +
    (0) * quarticF k := by
  dsimp only [tspec_14, tspec_45, tspec_15, quarticF, deformG, uPoly, vPoly]; ring

private lemma ctriple_145 (k : Type u) [CommRing k] :
    cocycleTripleProp k (tspec_14 k) (tspec_45 k) (tspec_15 k) :=
  ⟨_, _, ctriple_145_0 k, ctriple_145_1 k⟩

private lemma ctriple_234 (k : Type u) [CommRing k] :
    cocycleTripleProp k (tspec_23 k) (tspec_34 k) (tspec_24 k) := by
  let q0 : P4 k := -(x0 * x2 * x3 * uPoly ^ 2 * vPoly * (x0 * x2 * uPoly - x1 * x3 * vPoly))
  let q1 : P4 k := (x1 * x2 ^ 2 * x3 ^ 2) * uPoly * vPoly ^ 3 +
    (x1 * x3 ^ 2) * uPoly ^ 2 * vPoly ^ 3 + (-(x1 * x2 ^ 4)) * uPoly ^ 4 +
    (-(x1 * x2 ^ 2)) * uPoly ^ 5
  refine ⟨q0, q1, by dsimp only [tspec_23, tspec_34, tspec_24, quarticF, q0]; ring, ?_⟩
  have hg : deformG k = -uPoly * vPoly - x2 ^ 2 * vPoly - x3 ^ 2 * uPoly := by
    dsimp only [deformG, uPoly, vPoly]; ring
  have hgen : ∀ (a b c d U V : P4 k),
      (U + c ^ 2 = a ^ 2) → (V + d ^ 2 = b ^ 2) →
      (-U * (a ^ 2 * (a * b * U ^ 2 - c * d * V ^ 2))) * (c ^ 3 * U ^ 2) -
        (b * c * d * U ^ 2 - a * b ^ 2 * V ^ 2) * V * (a * d ^ 3 * U * V) =
      -(a * c * d * U ^ 2 * V * (a * c * U - b * d * V)) * (-U * V - c ^ 2 * V - d ^ 2 * U) +
      ((b * c ^ 2 * d ^ 2) * U * V ^ 3 + (b * d ^ 2) * U ^ 2 * V ^ 3 + (-(b * c ^ 4)) * U ^ 4 +
        (-(b * c ^ 2)) * U ^ 5) *
        (a * c * U + b * d * V) := by
    intro a b c d U V hU hV
    have ha3 : a ^ 3 = a * (U + c ^ 2) := by rw [hU]; ring
    ring_nf
    simp only [← hU, ← hV, ha3]
    ring
  dsimp only [tspec_23, tspec_34, tspec_24, quarticF, q0, q1]
  rw [hg, zero_mul, add_zero]
  exact hgen x0 x1 x2 x3 uPoly vPoly (by dsimp only [uPoly]; ring) (by dsimp only [vPoly]; ring)

private lemma ctriple_235 (k : Type u) [CommRing k] :
    cocycleTripleProp k (tspec_23 k) (tspec_35 k) (tspec_25 k) := by
  let q0 : P4 k := x1 * x2 * x3 * uPoly * vPoly ^ 2 * (x0 * x2 * uPoly - x1 * x3 * vPoly)
  let q1 : P4 k := (-(x0 * x3 ^ 4)) * vPoly ^ 4 + (-(x0 * x3 ^ 2)) * vPoly ^ 5 +
    (x0 * x2 ^ 2 * x3 ^ 2) * uPoly ^ 3 * vPoly + (x0 * x2 ^ 2) * uPoly ^ 3 * vPoly ^ 2
  refine ⟨q0, q1, by dsimp only [tspec_23, tspec_35, tspec_25, quarticF, q0]; ring, ?_⟩
  have hg : deformG k = -uPoly * vPoly - x2 ^ 2 * vPoly - x3 ^ 2 * uPoly := by
    dsimp only [deformG, uPoly, vPoly]; ring
  have hgen : ∀ (a b c d U V : P4 k),
      (U + c ^ 2 = a ^ 2) → (V + d ^ 2 = b ^ 2) →
      (-U * (a * c * d * V ^ 2 - a ^ 2 * b * U ^ 2)) * (b * c ^ 3 * U * V) -
        (b ^ 2 * (a * b * V ^ 2 - c * d * U ^ 2)) * V * (d ^ 3 * V ^ 2) =
      (b * c * d * U * V ^ 2 * (a * c * U - b * d * V)) * (-U * V - c ^ 2 * V - d ^ 2 * U) +
      ((-(a * d ^ 4)) * V ^ 4 + (-(a * d ^ 2)) * V ^ 5 + (a * c ^ 2 * d ^ 2) * U ^ 3 * V +
        (a * c ^ 2) * U ^ 3 * V ^ 2) *
        (a * c * U + b * d * V) := by
    intro a b c d U V hU hV
    have hb3 : b ^ 3 = b * (V + d ^ 2) := by rw [hV]; ring
    ring_nf
    simp only [← hU, ← hV, hb3]
    ring
  dsimp only [tspec_23, tspec_35, tspec_25, quarticF, q0, q1]
  rw [hg, zero_mul, add_zero]
  exact hgen x0 x1 x2 x3 uPoly vPoly (by dsimp only [uPoly]; ring) (by dsimp only [vPoly]; ring)

private lemma ctriple_245_0 (k : Type u) [CommRing k] :
    (tspec_24 k).n0 * (tspec_45 k).n0 * (tspec_25 k).den -
      (tspec_25 k).n0 * (tspec_24 k).den * (tspec_45 k).den =
    (0) * quarticF k := by
  dsimp only [tspec_24, tspec_45, tspec_25, quarticF, uPoly, vPoly]; ring

private lemma ctriple_245_1 (k : Type u) [CommRing k] :
    ((tspec_24 k).n0 * (tspec_45 k).n1 + (tspec_24 k).n1 * (tspec_45 k).n0) *
        (tspec_25 k).den -
      (tspec_25 k).n1 * (tspec_24 k).den * (tspec_45 k).den =
    (0) * deformG k +
    (0) * quarticF k := by
  dsimp only [tspec_24, tspec_45, tspec_25, quarticF, deformG, uPoly, vPoly]; ring

private lemma ctriple_245 (k : Type u) [CommRing k] :
    cocycleTripleProp k (tspec_24 k) (tspec_45 k) (tspec_25 k) :=
  ⟨_, _, ctriple_245_0 k, ctriple_245_1 k⟩

private lemma ctriple_345_0 (k : Type u) [CommRing k] :
    (tspec_34 k).n0 * (tspec_45 k).n0 * (tspec_35 k).den -
      (tspec_35 k).n0 * (tspec_34 k).den * (tspec_45 k).den =
    (0) * quarticF k := by
  dsimp only [tspec_34, tspec_45, tspec_35, quarticF, uPoly, vPoly]; ring

private lemma ctriple_345_1 (k : Type u) [CommRing k] :
    ((tspec_34 k).n0 * (tspec_45 k).n1 + (tspec_34 k).n1 * (tspec_45 k).n0) *
        (tspec_35 k).den -
      (tspec_35 k).n1 * (tspec_34 k).den * (tspec_45 k).den =
    (0) * deformG k +
    (0) * quarticF k := by
  dsimp only [tspec_34, tspec_45, tspec_35, quarticF, deformG, uPoly, vPoly]; ring

private lemma ctriple_345 (k : Type u) [CommRing k] :
    cocycleTripleProp k (tspec_34 k) (tspec_45 k) (tspec_35 k) :=
  ⟨_, _, ctriple_345_0 k, ctriple_345_1 k⟩

private noncomputable def strictSpec (k : Type u) [CommRing k] :
    ∀ (i j : Fin 6), i < j → TransSpec k i j
  | ⟨0, _⟩, ⟨1, _⟩, _ => tspec_01 k
  | ⟨0, _⟩, ⟨2, _⟩, _ => tspec_02 k
  | ⟨0, _⟩, ⟨3, _⟩, _ => tspec_03 k
  | ⟨0, _⟩, ⟨4, _⟩, _ => tspec_04 k
  | ⟨0, _⟩, ⟨5, _⟩, _ => tspec_05 k
  | ⟨1, _⟩, ⟨2, _⟩, _ => tspec_12 k
  | ⟨1, _⟩, ⟨3, _⟩, _ => tspec_13 k
  | ⟨1, _⟩, ⟨4, _⟩, _ => tspec_14 k
  | ⟨1, _⟩, ⟨5, _⟩, _ => tspec_15 k
  | ⟨2, _⟩, ⟨3, _⟩, _ => tspec_23 k
  | ⟨2, _⟩, ⟨4, _⟩, _ => tspec_24 k
  | ⟨2, _⟩, ⟨5, _⟩, _ => tspec_25 k
  | ⟨3, _⟩, ⟨4, _⟩, _ => tspec_34 k
  | ⟨3, _⟩, ⟨5, _⟩, _ => tspec_35 k
  | ⟨4, _⟩, ⟨5, _⟩, _ => tspec_45 k
  | _, ⟨0, _⟩, h => False.elim (Nat.not_lt_zero _ h)
  | ⟨i + 1, _⟩, ⟨1, _⟩, h => False.elim (by change i + 1 < 1 at h; omega)
  | ⟨i + 2, _⟩, ⟨2, _⟩, h => False.elim (by change i + 2 < 2 at h; omega)
  | ⟨i + 3, _⟩, ⟨3, _⟩, h => False.elim (by change i + 3 < 3 at h; omega)
  | ⟨i + 4, _⟩, ⟨4, _⟩, h => False.elim (by change i + 4 < 4 at h; omega)
  | ⟨i + 5, _⟩, ⟨5, _⟩, h => False.elim (by change i + 5 < 5 at h; omega)
  | _, ⟨j + 6, hj⟩, _ => False.elim (by omega)

private lemma strictSpec_triple (k : Type u) [CommRing k] :
    ∀ (i j m : Fin 6) (hij : i < j) (hjm : j < m),
      cocycleTripleProp k (strictSpec k i j hij) (strictSpec k j m hjm)
        (strictSpec k i m (lt_trans hij hjm))
  | ⟨0, _⟩, ⟨1, _⟩, ⟨2, _⟩, _, _ => ctriple_012 k
  | ⟨0, _⟩, ⟨1, _⟩, ⟨3, _⟩, _, _ => ctriple_013 k
  | ⟨0, _⟩, ⟨1, _⟩, ⟨4, _⟩, _, _ => ctriple_014 k
  | ⟨0, _⟩, ⟨1, _⟩, ⟨5, _⟩, _, _ => ctriple_015 k
  | ⟨0, _⟩, ⟨2, _⟩, ⟨3, _⟩, _, _ => ctriple_023 k
  | ⟨0, _⟩, ⟨2, _⟩, ⟨4, _⟩, _, _ => ctriple_024 k
  | ⟨0, _⟩, ⟨2, _⟩, ⟨5, _⟩, _, _ => ctriple_025 k
  | ⟨0, _⟩, ⟨3, _⟩, ⟨4, _⟩, _, _ => ctriple_034 k
  | ⟨0, _⟩, ⟨3, _⟩, ⟨5, _⟩, _, _ => ctriple_035 k
  | ⟨0, _⟩, ⟨4, _⟩, ⟨5, _⟩, _, _ => ctriple_045 k
  | ⟨1, _⟩, ⟨2, _⟩, ⟨3, _⟩, _, _ => ctriple_123 k
  | ⟨1, _⟩, ⟨2, _⟩, ⟨4, _⟩, _, _ => ctriple_124 k
  | ⟨1, _⟩, ⟨2, _⟩, ⟨5, _⟩, _, _ => ctriple_125 k
  | ⟨1, _⟩, ⟨3, _⟩, ⟨4, _⟩, _, _ => ctriple_134 k
  | ⟨1, _⟩, ⟨3, _⟩, ⟨5, _⟩, _, _ => ctriple_135 k
  | ⟨1, _⟩, ⟨4, _⟩, ⟨5, _⟩, _, _ => ctriple_145 k
  | ⟨2, _⟩, ⟨3, _⟩, ⟨4, _⟩, _, _ => ctriple_234 k
  | ⟨2, _⟩, ⟨3, _⟩, ⟨5, _⟩, _, _ => ctriple_235 k
  | ⟨2, _⟩, ⟨4, _⟩, ⟨5, _⟩, _, _ => ctriple_245 k
  | ⟨3, _⟩, ⟨4, _⟩, ⟨5, _⟩, _, _ => ctriple_345 k
  | _, ⟨0, _⟩, _, hij, _ => False.elim (Nat.not_lt_zero _ hij)
  | ⟨i + 1, _⟩, ⟨1, _⟩, _, hij, _ => False.elim (by change i + 1 < 1 at hij; omega)
  | ⟨i + 2, _⟩, ⟨2, _⟩, _, hij, _ => False.elim (by change i + 2 < 2 at hij; omega)
  | ⟨i + 3, _⟩, ⟨3, _⟩, _, hij, _ => False.elim (by change i + 3 < 3 at hij; omega)
  | ⟨i + 4, _⟩, ⟨4, _⟩, _, hij, _ => False.elim (by change i + 4 < 4 at hij; omega)
  | _, ⟨5, _⟩, ⟨m, hm⟩, _, hjm => False.elim (by change 5 < m at hjm; omega)
  | _, ⟨j + 6, hj⟩, _, _, _ => False.elim (by omega)
  | _, ⟨1, _⟩, ⟨0, _⟩, _, hjm => False.elim (by change 1 < 0 at hjm; omega)
  | _, ⟨1, _⟩, ⟨1, _⟩, _, hjm => False.elim (by change 1 < 1 at hjm; omega)
  | _, ⟨2, _⟩, ⟨0, _⟩, _, hjm => False.elim (by change 2 < 0 at hjm; omega)
  | _, ⟨2, _⟩, ⟨1, _⟩, _, hjm => False.elim (by change 2 < 1 at hjm; omega)
  | _, ⟨2, _⟩, ⟨2, _⟩, _, hjm => False.elim (by change 2 < 2 at hjm; omega)
  | _, ⟨3, _⟩, ⟨0, _⟩, _, hjm => False.elim (by change 3 < 0 at hjm; omega)
  | _, ⟨3, _⟩, ⟨1, _⟩, _, hjm => False.elim (by change 3 < 1 at hjm; omega)
  | _, ⟨3, _⟩, ⟨2, _⟩, _, hjm => False.elim (by change 3 < 2 at hjm; omega)
  | _, ⟨3, _⟩, ⟨3, _⟩, _, hjm => False.elim (by change 3 < 3 at hjm; omega)
  | _, ⟨4, _⟩, ⟨0, _⟩, _, hjm => False.elim (by change 4 < 0 at hjm; omega)
  | _, ⟨4, _⟩, ⟨1, _⟩, _, hjm => False.elim (by change 4 < 1 at hjm; omega)
  | _, ⟨4, _⟩, ⟨2, _⟩, _, hjm => False.elim (by change 4 < 2 at hjm; omega)
  | _, ⟨4, _⟩, ⟨3, _⟩, _, hjm => False.elim (by change 4 < 3 at hjm; omega)
  | _, ⟨4, _⟩, ⟨4, _⟩, _, hjm => False.elim (by change 4 < 4 at hjm; omega)
  | _, _, ⟨m + 6, hm⟩, _, _ => False.elim (by omega)

private noncomputable def secNum (k : Type u) [CommRing k] : Fin 6 → P4 k
  | 0 => x0 * x2
  | 1 => x1 * x3
  | 2 => x1 * uPoly
  | 3 => x0 * vPoly
  | 4 => x3 * uPoly
  | 5 => x2 * vPoly

private lemma isHomog_secNum (k : Type u) [CommRing k] (i : Fin 6) :
    (secNum k i).IsHomogeneous (coverDeg i) := by
  fin_cases i
  · exact (ih_x 0).mul (ih_x 2)
  · exact (ih_x 1).mul (ih_x 3)
  · exact (ih_x 1).mul ih_u
  · exact (ih_x 0).mul ih_v
  · exact (ih_x 3).mul ih_u
  · exact (ih_x 2).mul ih_v

private lemma scompat_01 (k : Type u) [CommRing k] :
    ∃ q : P4 k,
      secNum k 0 * (tspec_01 k).den * coverPoly k 1 -
        (tspec_01 k).n0 * secNum k 1 * coverPoly k 0 = q * quarticF k :=
  ⟨0, by dsimp only [tspec_01, secNum, coverPoly, quarticF, uPoly, vPoly]; ring⟩

private lemma scompat_02 (k : Type u) [CommRing k] :
    ∃ q : P4 k,
      secNum k 0 * (tspec_02 k).den * coverPoly k 2 -
        (tspec_02 k).n0 * secNum k 2 * coverPoly k 0 = q * quarticF k :=
  ⟨x0 ^ 3 * x2 -
    x0 * x2 ^ 3, by dsimp only [tspec_02, secNum, coverPoly, quarticF, uPoly, vPoly]; ring⟩

private lemma scompat_03 (k : Type u) [CommRing k] :
    ∃ q : P4 k,
      secNum k 0 * (tspec_03 k).den * coverPoly k 3 -
        (tspec_03 k).n0 * secNum k 3 * coverPoly k 0 = q * quarticF k :=
  ⟨0, by dsimp only [tspec_03, secNum, coverPoly, quarticF, uPoly, vPoly]; ring⟩

private lemma scompat_04 (k : Type u) [CommRing k] :
    ∃ q : P4 k,
      secNum k 0 * (tspec_04 k).den * coverPoly k 4 -
        (tspec_04 k).n0 * secNum k 4 * coverPoly k 0 = q * quarticF k :=
  ⟨x0 ^ 4 * x2 ^ 2 -
    x0 ^ 2 * x2 ^ 4, by dsimp only [tspec_04, secNum, coverPoly, quarticF, uPoly, vPoly]; ring⟩

private lemma scompat_05 (k : Type u) [CommRing k] :
    ∃ q : P4 k,
      secNum k 0 * (tspec_05 k).den * coverPoly k 5 -
        (tspec_05 k).n0 * secNum k 5 * coverPoly k 0 = q * quarticF k :=
  ⟨0, by dsimp only [tspec_05, secNum, coverPoly, quarticF, uPoly, vPoly]; ring⟩

private lemma scompat_12 (k : Type u) [CommRing k] :
    ∃ q : P4 k,
      secNum k 1 * (tspec_12 k).den * coverPoly k 2 -
        (tspec_12 k).n0 * secNum k 2 * coverPoly k 1 = q * quarticF k :=
  ⟨0, by dsimp only [tspec_12, secNum, coverPoly, quarticF, uPoly, vPoly]; ring⟩

private lemma scompat_13 (k : Type u) [CommRing k] :
    ∃ q : P4 k,
      secNum k 1 * (tspec_13 k).den * coverPoly k 3 -
        (tspec_13 k).n0 * secNum k 3 * coverPoly k 1 = q * quarticF k :=
  ⟨x1 ^ 3 * x3 -
    x1 * x3 ^ 3, by dsimp only [tspec_13, secNum, coverPoly, quarticF, uPoly, vPoly]; ring⟩

private lemma scompat_14 (k : Type u) [CommRing k] :
    ∃ q : P4 k,
      secNum k 1 * (tspec_14 k).den * coverPoly k 4 -
        (tspec_14 k).n0 * secNum k 4 * coverPoly k 1 = q * quarticF k :=
  ⟨0, by dsimp only [tspec_14, secNum, coverPoly, quarticF, uPoly, vPoly]; ring⟩

private lemma scompat_15 (k : Type u) [CommRing k] :
    ∃ q : P4 k,
      secNum k 1 * (tspec_15 k).den * coverPoly k 5 -
        (tspec_15 k).n0 * secNum k 5 * coverPoly k 1 = q * quarticF k :=
  ⟨x1 ^ 4 * x3 ^ 2 -
    x1 ^ 2 * x3 ^ 4, by dsimp only [tspec_15, secNum, coverPoly, quarticF, uPoly, vPoly]; ring⟩

private lemma scompat_23 (k : Type u) [CommRing k] :
    ∃ q : P4 k,
      secNum k 2 * (tspec_23 k).den * coverPoly k 3 -
        (tspec_23 k).n0 * secNum k 3 * coverPoly k 2 = q * quarticF k :=
  ⟨x0 ^ 2 * x1 ^ 2 - x0 ^ 2 * x3 ^ 2 - x1 ^ 2 * x2 ^ 2 +
    x2 ^ 2 * x3 ^ 2, by dsimp only [tspec_23, secNum, coverPoly, quarticF, uPoly, vPoly]; ring⟩

private lemma scompat_24 (k : Type u) [CommRing k] :
    ∃ q : P4 k,
      secNum k 2 * (tspec_24 k).den * coverPoly k 4 -
        (tspec_24 k).n0 * secNum k 4 * coverPoly k 2 = q * quarticF k :=
  ⟨x0 ^ 6 * x1 * x2 ^ 2 - 3 * x0 ^ 4 * x1 * x2 ^ 4 + 3 * x0 ^ 2 * x1 * x2 ^ 6 -
    x1 * x2 ^ 8, by dsimp only [tspec_24, secNum, coverPoly, quarticF, uPoly, vPoly]; ring⟩

private lemma scompat_25 (k : Type u) [CommRing k] :
    ∃ q : P4 k,
      secNum k 2 * (tspec_25 k).den * coverPoly k 5 -
        (tspec_25 k).n0 * secNum k 5 * coverPoly k 2 = q * quarticF k :=
  ⟨0, by dsimp only [tspec_25, secNum, coverPoly, quarticF, uPoly, vPoly]; ring⟩

private lemma scompat_34 (k : Type u) [CommRing k] :
    ∃ q : P4 k,
      secNum k 3 * (tspec_34 k).den * coverPoly k 4 -
        (tspec_34 k).n0 * secNum k 4 * coverPoly k 3 = q * quarticF k :=
  ⟨0, by dsimp only [tspec_34, secNum, coverPoly, quarticF, uPoly, vPoly]; ring⟩

private lemma scompat_35 (k : Type u) [CommRing k] :
    ∃ q : P4 k,
      secNum k 3 * (tspec_35 k).den * coverPoly k 5 -
        (tspec_35 k).n0 * secNum k 5 * coverPoly k 3 = q * quarticF k :=
  ⟨x0 * x1 ^ 6 * x3 ^ 2 - 3 * x0 * x1 ^ 4 * x3 ^ 4 + 3 * x0 * x1 ^ 2 * x3 ^ 6 -
    x0 * x3 ^ 8, by dsimp only [tspec_35, secNum, coverPoly, quarticF, uPoly, vPoly]; ring⟩

private lemma scompat_45 (k : Type u) [CommRing k] :
    ∃ q : P4 k,
      secNum k 4 * (tspec_45 k).den * coverPoly k 5 -
        (tspec_45 k).n0 * secNum k 5 * coverPoly k 4 = q * quarticF k :=
  ⟨x0 ^ 2 * x1 ^ 2 - x0 ^ 2 * x3 ^ 2 - x1 ^ 2 * x2 ^ 2 +
    x2 ^ 2 * x3 ^ 2, by dsimp only [tspec_45, secNum, coverPoly, quarticF, uPoly, vPoly]; ring⟩

private lemma secNum_compat (k : Type u) [CommRing k] :
    ∀ (i j : Fin 6) (hij : i < j),
      ∃ q : P4 k,
        secNum k i * (strictSpec k i j hij).den * coverPoly k j -
          (strictSpec k i j hij).n0 * secNum k j * coverPoly k i = q * quarticF k
  | ⟨0, _⟩, ⟨1, _⟩, _ => scompat_01 k
  | ⟨0, _⟩, ⟨2, _⟩, _ => scompat_02 k
  | ⟨0, _⟩, ⟨3, _⟩, _ => scompat_03 k
  | ⟨0, _⟩, ⟨4, _⟩, _ => scompat_04 k
  | ⟨0, _⟩, ⟨5, _⟩, _ => scompat_05 k
  | ⟨1, _⟩, ⟨2, _⟩, _ => scompat_12 k
  | ⟨1, _⟩, ⟨3, _⟩, _ => scompat_13 k
  | ⟨1, _⟩, ⟨4, _⟩, _ => scompat_14 k
  | ⟨1, _⟩, ⟨5, _⟩, _ => scompat_15 k
  | ⟨2, _⟩, ⟨3, _⟩, _ => scompat_23 k
  | ⟨2, _⟩, ⟨4, _⟩, _ => scompat_24 k
  | ⟨2, _⟩, ⟨5, _⟩, _ => scompat_25 k
  | ⟨3, _⟩, ⟨4, _⟩, _ => scompat_34 k
  | ⟨3, _⟩, ⟨5, _⟩, _ => scompat_35 k
  | ⟨4, _⟩, ⟨5, _⟩, _ => scompat_45 k
  | _, ⟨0, _⟩, h => False.elim (Nat.not_lt_zero _ h)
  | ⟨i + 1, _⟩, ⟨1, _⟩, h => False.elim (by change i + 1 < 1 at h; omega)
  | ⟨i + 2, _⟩, ⟨2, _⟩, h => False.elim (by change i + 2 < 2 at h; omega)
  | ⟨i + 3, _⟩, ⟨3, _⟩, h => False.elim (by change i + 3 < 3 at h; omega)
  | ⟨i + 4, _⟩, ⟨4, _⟩, h => False.elim (by change i + 4 < 4 at h; omega)
  | ⟨i + 5, _⟩, ⟨5, _⟩, h => False.elim (by change i + 5 < 5 at h; omega)
  | _, ⟨j + 6, hj⟩, _ => False.elim (by omega)

/-! ### Section 6: Elementary polynomial obstruction to lifting the global section -/

private noncomputable abbrev P2 (k : Type u) [CommRing k] := MvPolynomial (Fin 2) k

private noncomputable def evL1 (k : Type u) [CommRing k] : P4 k →ₐ[k] P2 k :=
  aeval ![0, 0, X 0, X 1]

private noncomputable def dxL1 (k : Type u) [CommRing k] (i : Fin 4) (p : P4 k) : P2 k :=
  evL1 k (pderiv i p)

private lemma dxL1_mul {k : Type u} [CommRing k] (i : Fin 4) (a b : P4 k) :
    dxL1 k i (a * b) = evL1 k a * dxL1 k i b + dxL1 k i a * evL1 k b := by
  simp only [dxL1, Derivation.leibniz, map_add, map_mul, smul_eq_mul, mul_comm (evL1 k b)]

private lemma dxL1_sub {k : Type u} [CommRing k] (i : Fin 4) (a b : P4 k) :
    dxL1 k i (a - b) = dxL1 k i a - dxL1 k i b := by simp only [dxL1, map_sub]

private lemma dxL1_add {k : Type u} [CommRing k] (i : Fin 4) (a b : P4 k) :
    dxL1 k i (a + b) = dxL1 k i a + dxL1 k i b := by simp only [dxL1, map_add]

private lemma dxL1_pow_zero {k : Type u} [CommRing k] (i : Fin 4) {a : P4 k}
    (ha : dxL1 k i a = 0) (n : ℕ) : dxL1 k i (a ^ n) = 0 := by
  induction n with
  | zero => simp [dxL1]
  | succ n ih => rw [pow_succ, dxL1_mul, ha, ih, mul_zero, zero_mul, add_zero]

private lemma evL1_basic (k : Type u) [CommRing k] :
    evL1 k x0 = 0 ∧ evL1 k x1 = 0 ∧ evL1 k x2 = X 0 ∧ evL1 k x3 = X 1 ∧
    evL1 k uPoly = -(X 0 ^ 2) ∧ evL1 k vPoly = -(X 1 ^ 2) ∧
    evL1 k (coverPoly k 2) = -(X 0 ^ 3) ∧ evL1 k (coverPoly k 3) = -(X 1 ^ 3) ∧
    evL1 k (quarticF k) = 0 ∧ evL1 k (deformG k) = X 0 ^ 2 * X 1 ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [evL1, coverPoly, quarticF, deformG, uPoly, vPoly, x0, x1, x2, x3] <;> ring

private lemma dxL1_x (k : Type u) [CommRing k] (i j : Fin 4) :
    dxL1 k i (X j) = if j = i then 1 else 0 := by
  simp only [dxL1, pderiv_X, Pi.single_apply]; split_ifs <;> simp

private lemma dxL1_basic (k : Type u) [CommRing k] :
    dxL1 k 0 uPoly = 0 ∧ dxL1 k 1 uPoly = 0 ∧
    dxL1 k 0 vPoly = 0 ∧ dxL1 k 1 vPoly = 0 ∧
    dxL1 k 0 (coverPoly k 2) = 0 ∧ dxL1 k 1 (coverPoly k 2) = 0 ∧
    dxL1 k 0 (coverPoly k 3) = 0 ∧ dxL1 k 1 (coverPoly k 3) = 0 ∧
    dxL1 k 0 (quarticF k) = -(X 0 ^ 3) ∧ dxL1 k 1 (quarticF k) = -(X 1 ^ 3) := by
  rcases evL1_basic k with ⟨hx0, hx1, hx2, hx3, hu, hv, _, _, _, _⟩
  have h20 : (2 : Fin 4) ≠ 0 := by omega
  have h21 : (2 : Fin 4) ≠ 1 := by omega
  have h30 : (3 : Fin 4) ≠ 0 := by omega
  have h31 : (3 : Fin 4) ≠ 1 := by omega
  have h10 : (1 : Fin 4) ≠ 0 := by omega
  have h01 : (0 : Fin 4) ≠ 1 := by omega
  have hdu0 : dxL1 k 0 uPoly = 0 := by
    simp [uPoly, sq, dxL1_sub, dxL1_mul, dxL1_x, hx0, hx2, h20]
  have hdu1 : dxL1 k 1 uPoly = 0 := by
    simp [uPoly, sq, dxL1_sub, dxL1_mul, dxL1_x, hx0, hx2, h01, h21]
  have hdv0 : dxL1 k 0 vPoly = 0 := by
    simp [vPoly, sq, dxL1_sub, dxL1_mul, dxL1_x, hx1, hx3, h10, h30]
  have hdv1 : dxL1 k 1 vPoly = 0 := by
    simp [vPoly, sq, dxL1_sub, dxL1_mul, dxL1_x, hx1, hx3, h31]
  refine ⟨hdu0, hdu1, hdv0, hdv1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [coverPoly, dxL1_mul, hdu0, dxL1_x, h20]
  · simp [coverPoly, dxL1_mul, hdu1, dxL1_x, h21]
  · simp [coverPoly, dxL1_mul, hdv0, dxL1_x, h30]
  · simp [coverPoly, dxL1_mul, hdv1, dxL1_x, h31]
  · simp [quarticF, dxL1_add, dxL1_mul, hdu0, hdv0, dxL1_x, hx0, hx1, hx2, hx3, hu, h20, h10, h30]
    ring
  · simp [quarticF, dxL1_add, dxL1_mul, hdu1, hdv1, dxL1_x, hx0, hx1, hx2, hx3, hv, h01, h21, h31]
    ring

private lemma evL1_isHomog {k : Type u} [CommRing k] {n : ℕ} {p : P4 k}
    (hp : p.IsHomogeneous n) : (evL1 k p).IsHomogeneous n := by
  classical
  rw [p.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun s hs => ?_
  have hsd : s.degree = n :=
    (show Finsupp.weight 1 s = s.degree by simp only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one]; rfl).symm.trans
      (hp (mem_support_iff.mp hs))
  simp only [evL1, aeval_monomial, algebraMap_eq]
  rw [Finsupp.prod_of_support_subset s (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
    Fin.prod_univ_four]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  by_cases h0 : s 0 = 0
  · by_cases h1 : s 1 = 0
    · have hdeg : s 2 + s 3 = n := by
        have hsd' : ∑ i ∈ s.support, s i = n := hsd
        rw [Finset.sum_subset (Finset.subset_univ _)
          (fun i _ hi => by simpa using hi), Fin.sum_univ_four, h0, h1] at hsd'
        omega
      have hx0p : ((X 0 : P2 k) ^ s 2).IsHomogeneous (s 2) := by
        simpa using (isHomogeneous_X k (0 : Fin 2)).pow (s 2)
      have hx1p : ((X 1 : P2 k) ^ s 3).IsHomogeneous (s 3) := by
        simpa using (isHomogeneous_X k (1 : Fin 2)).pow (s 3)
      rw [h0, h1, pow_zero, one_mul, one_mul, ← hdeg, ← zero_add (s 2 + s 3)]
      exact (isHomogeneous_C _ _).mul (hx0p.mul hx1p)
    · rw [zero_pow h1, mul_zero, zero_mul, zero_mul, mul_zero]; exact isHomogeneous_zero _ _ _
  · rw [zero_pow h0, zero_mul, zero_mul, zero_mul, mul_zero]; exact isHomogeneous_zero _ _ _

private lemma p2_neg_pow_ne_zero {k : Type u} [Field k] (i : Fin 2) (m : ℕ) :
    (-(X i : P2 k) ^ 3) ^ m ≠ 0 :=
  pow_ne_zero m (neg_ne_zero.mpr (pow_ne_zero 3 (X_ne_zero i)))

private lemma coeff_mul_X_pow_zero {k : Type u} [CommRing k] (a b : ℕ) {e : ℕ}
    (he : a < e) (p : P2 k) :
    coeff (Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) b)
      ((X 0 : P2 k) ^ e * p) = 0 := by
  rw [mul_comm, X_pow_eq_monomial, coeff_mul_monomial']
  split_ifs with h
  · exfalso; have h0 := h 0; simp [show (0 : Fin 2) ≠ 1 by omega] at h0; omega
  · rfl

private lemma coeff_mul_X_pow_one {k : Type u} [CommRing k] (a b : ℕ) {e : ℕ}
    (he : b < e) (p : P2 k) :
    coeff (Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) b)
      ((X 1 : P2 k) ^ e * p) = 0 := by
  rw [mul_comm, X_pow_eq_monomial, coeff_mul_monomial']
  split_ifs with h
  · exfalso; have h1 := h 1; simp [show (1 : Fin 2) ≠ 0 by omega] at h1; omega
  · rfl

private lemma coeff_X0_X1_pow {k : Type u} [CommRing k] (a b : ℕ) :
    coeff (Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) b)
      ((X 0 : P2 k) ^ a * (X 1 : P2 k) ^ b) = 1 := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul, coeff_monomial, if_pos rfl]

private lemma p1_unit_const {k : Type u} [Field k] {p2 p3 : ℕ} {g2 : P2 k} (g3 : P2 k)
    (hg2 : g2.IsHomogeneous (3 * p2)) (hne : g2 ≠ 0)
    (heq : g2 * (-(X 1 : P2 k) ^ 3) ^ p3 = g3 * (-(X 0 : P2 k) ^ 3) ^ p2) :
    ∃ c : k, c ≠ 0 ∧
      g2 = C c * (-(X 0 : P2 k) ^ 3) ^ p2 ∧ g3 = C c * (-(X 1 : P2 k) ^ 3) ^ p3 := by
  have hneg : ∀ (i : Fin 2) (m : ℕ),
      (-(X i : P2 k) ^ 3) ^ m = C ((-1 : k) ^ m) * (X i : P2 k) ^ (3 * m) := fun i m => by
    rw [show -(X i : P2 k) ^ 3 = C (-1 : k) * (X i : P2 k) ^ 3 by simp, mul_pow, ← map_pow,
      ← pow_mul]
  have hsub : ∀ s : Fin 2 →₀ ℕ, coeff s g2 ≠ 0 → s = Finsupp.single 0 (3 * p2) := by
    intro s hs
    have hdeg : s 0 + s 1 = 3 * p2 := by
      have h1 := hg2 hs
      simp only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] at h1
      rw [← h1, Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simpa using hi),
        Fin.sum_univ_two]
    by_cases hs0 : s 0 < 3 * p2
    · exfalso; apply hs
      have hs_eq : s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) := by
        ext i; fin_cases i <;> simp [show (0 : Fin 2) ≠ 1 by omega]
      have hc := congrArg (coeff (s + Finsupp.single 1 (3 * p3))) heq
      rw [hneg 1 p3, hneg 0 p2,
          show g2 * (C ((-1 : k) ^ p3) * X 1 ^ (3 * p3)) =
            C ((-1 : k) ^ p3) * (g2 * X 1 ^ (3 * p3)) by ring,
          show g3 * (C ((-1 : k) ^ p2) * X 0 ^ (3 * p2)) =
            X 0 ^ (3 * p2) * (C ((-1 : k) ^ p2) * g3) by ring,
          coeff_C_mul, X_pow_eq_monomial, coeff_mul_monomial, mul_one] at hc
      have hmon : s + Finsupp.single 1 (3 * p3) =
          Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1 + 3 * p3) := by
        nth_rw 1 [hs_eq]; rw [add_assoc, Finsupp.single_add]
      rw [hmon, coeff_mul_X_pow_zero _ _ hs0] at hc
      exact (mul_eq_zero.mp hc).resolve_left (pow_ne_zero p3 (neg_ne_zero.mpr one_ne_zero))
    · ext i; fin_cases i <;> simp <;> omega
  have hg2_eq : g2 = C (coeff (Finsupp.single 0 (3 * p2)) g2) * (X 0 : P2 k) ^ (3 * p2) := by
    ext s; rw [coeff_C_mul, X_pow_eq_monomial, coeff_monomial]
    by_cases h : Finsupp.single 0 (3 * p2) = s
    · subst h; simp
    · rw [if_neg h, mul_zero]; by_contra hne'; exact h (hsub s hne').symm
  let c : k := (-1 : k) ^ p2 * coeff (Finsupp.single 0 (3 * p2)) g2
  have hg2' : g2 = C c * (-(X 0 : P2 k) ^ 3) ^ p2 := by
    have h11 : (-1 : k) ^ p2 * (-1 : k) ^ p2 = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    rw [hneg 0 p2, ← mul_assoc, ← map_mul]
    dsimp only [c]
    rw [mul_comm ((-1 : k) ^ p2), mul_assoc, h11, mul_one, ← hg2_eq]
  have hc_ne : c ≠ 0 := by intro hc0; apply hne; rw [hg2', hc0, map_zero, zero_mul]
  refine ⟨c, hc_ne, hg2', ?_⟩
  rw [hg2', mul_right_comm] at heq
  exact mul_right_cancel₀ (p2_neg_pow_ne_zero 0 p2) heq.symm

private lemma no_lift_polynomial {k : Type u} [Field k]
    {p2 p3 p2' q qu a2 a3 r2 r3 r : ℕ}
    {C2 C3 C2' Hc Hu A2 B2 A3 B3 H2 H3 Q0 Q1 : P4 k}
    (hC2 : C2.IsHomogeneous (3 * p2))
    (hunit : coverPoly k 2 ^ qu * (C2 * C2' - coverPoly k 2 ^ (p2 + p2')) = Hu * quarticF k)
    (hc_ov : (coverPoly k 2 * coverPoly k 3) ^ q *
        (C2 * coverPoly k 3 ^ p3 - C3 * coverPoly k 2 ^ p2) = Hc * quarticF k)
    (hA2 : coverPoly k 2 ^ r2 *
        (A2 * coverPoly k 2 ^ (p2 + 1) - C2 * secNum k 2 * coverPoly k 2 ^ a2) =
        H2 * quarticF k)
    (hA3 : coverPoly k 3 ^ r3 *
        (A3 * coverPoly k 3 ^ (p3 + 1) - C3 * secNum k 3 * coverPoly k 3 ^ a3) =
        H3 * quarticF k)
    (hfst : (coverPoly k 2 * coverPoly k 3) ^ r *
        (A2 * (coverPoly k 2 * coverPoly k 3) * coverPoly k 3 ^ a3 -
          (-uPoly) * (x2 * x3 * uPoly) * A3 * coverPoly k 2 ^ a2) = Q0 * quarticF k)
    (hsnd : (coverPoly k 2 * coverPoly k 3) ^ r *
        (B2 * (coverPoly k 2 * coverPoly k 3) * coverPoly k 3 ^ a3 -
          (-uPoly) * (x2 * x3 * uPoly) * B3 * coverPoly k 2 ^ a2) =
        Q0 * deformG k + Q1 * quarticF k) : False := by
  rcases evL1_basic k with ⟨hx0, hx1, hx2, hx3, hu, hv, hf2, hf3, hF0, hG⟩
  rcases dxL1_basic k with ⟨_, _, hdv0, _, hdf20, _, hdf30, hdf31, hdF0, hdF1⟩
  have hz0_ne : (-(X 0 : P2 k) ^ 3) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 3 (X_ne_zero 0))
  have hz1_ne : (-(X 1 : P2 k) ^ 3) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 3 (X_ne_zero 1))
  have hz0 : ∀ m, (-(X 0 : P2 k) ^ 3) ^ m ≠ 0 := p2_neg_pow_ne_zero 0
  have hz1 : ∀ m, (-(X 1 : P2 k) ^ 3) ^ m ≠ 0 := p2_neg_pow_ne_zero 1
  have hz01 : ∀ m, ((-(X 0 : P2 k) ^ 3) * (-(X 1 : P2 k) ^ 3)) ^ m ≠ 0 :=
    fun m => pow_ne_zero m (mul_ne_zero hz0_ne hz1_ne)
  have hC2_ne : evL1 k C2 ≠ 0 := by
    intro h0
    have h := congrArg (evL1 k) hunit
    simp only [map_mul, map_sub, map_pow, hf2, hF0, h0, zero_mul, zero_sub, mul_zero] at h
    exact mul_ne_zero (hz0 qu) (neg_ne_zero.mpr (hz0 (p2 + p2'))) h
  have hcov' : evL1 k C2 * (-(X 1 : P2 k) ^ 3) ^ p3 =
      evL1 k C3 * (-(X 0 : P2 k) ^ 3) ^ p2 := by
    have h := congrArg (evL1 k) hc_ov
    simp only [map_mul, map_sub, map_pow, hf2, hf3, hF0, mul_zero] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (hz01 q))
  rcases p1_unit_const (evL1 k C3) (evL1_isHomog hC2) hC2_ne hcov' with ⟨c, hc_ne, _, heC3⟩
  have heA2 : evL1 k A2 = 0 := by
    have h := congrArg (evL1 k) hA2
    simp only [secNum, map_mul, map_sub, map_pow, hf2, hx1, hF0, mul_zero, zero_mul, sub_zero] at h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (hz0 r2))).resolve_right (hz0 (p2 + 1))
  have heA3 : evL1 k A3 = 0 := by
    have h := congrArg (evL1 k) hA3
    simp only [secNum, map_mul, map_sub, map_pow, hf3, hx0, hF0, mul_zero, zero_mul, sub_zero] at h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (hz1 r3))).resolve_right (hz1 (p3 + 1))
  have hs3 : evL1 k (secNum k 3) = 0 := by simp [secNum, hx0]
  have hd30 : (-(X 1 : P2 k) ^ 3) ^ r3 *
      (dxL1 k 0 A3 * (-(X 1 : P2 k) ^ 3) ^ (p3 + 1) +
        C c * (-(X 1 : P2 k) ^ 3) ^ p3 * (X 1) ^ 2 * (-(X 1 : P2 k) ^ 3) ^ a3) =
      evL1 k H3 * (-(X 0 : P2 k) ^ 3) := by
    have h := congrArg (dxL1 k 0) hA3
    have hds3 : dxL1 k 0 (secNum k 3) = -((X 1 : P2 k) ^ 2) := by
      simp [secNum, dxL1_mul, hx0, hv, hdv0, dxL1_x]
    simp only [dxL1_mul, dxL1_sub, dxL1_pow_zero 0 hdf30, map_pow, hf3, heA3, heC3, hs3, hds3,
      hF0, hdF0, mul_zero, zero_mul, add_zero, zero_add] at h
    linear_combination h
  have hd31 : (-(X 1 : P2 k) ^ 3) ^ r3 *
      (dxL1 k 1 A3 * (-(X 1 : P2 k) ^ 3) ^ (p3 + 1)) =
      evL1 k H3 * (-(X 1 : P2 k) ^ 3) := by
    have h := congrArg (dxL1 k 1) hA3
    have hds3 : dxL1 k 1 (secNum k 3) = 0 := by
      simp [secNum, dxL1_mul, hx0, dxL1_x, show (0 : Fin 4) ≠ 1 by omega]
    simp only [dxL1_mul, dxL1_sub, dxL1_pow_zero 1 hdf31, map_pow, hf3, heA3, hs3, hds3,
      hF0, hdF1, mul_zero, zero_mul, add_zero, zero_add, sub_zero] at h
    exact h
  set z0 : P2 k := -((X 0 : P2 k) ^ 3)
  set z1 : P2 k := -((X 1 : P2 k) ^ 3)
  have hrel3 : z1 * dxL1 k 0 A3 = z0 * dxL1 k 1 A3 - C c * z1 ^ a3 * (X 1) ^ 2 := by
    have hcomb : z1 ^ (r3 + p3) * z1 *
        (z1 * dxL1 k 0 A3 - (z0 * dxL1 k 1 A3 - C c * z1 ^ a3 * (X 1) ^ 2)) = 0 := by
      rw [pow_add, pow_succ]; linear_combination z1 * hd30 - z0 * hd31
    exact sub_eq_zero.mp
      ((mul_eq_zero.mp hcomb).resolve_left (mul_ne_zero (hz1 (r3 + p3)) hz1_ne))
  have hdfst0 : evL1 k Q0 = (z0 * z1) ^ r *
      (dxL1 k 0 A2 * z1 ^ (a3 + 1) - (X 0) ^ 2 * (X 1) * dxL1 k 0 A3 * z0 ^ a2) := by
    have h := congrArg (dxL1 k 0) hfst
    have hdf23 : dxL1 k 0 (coverPoly k 2 * coverPoly k 3) = 0 := by
      simp [dxL1_mul, hdf20, hdf30]
    have hcoef : evL1 k (-uPoly * (x2 * x3 * uPoly)) = -((X 0 : P2 k) ^ 5 * X 1) := by
      simp only [map_mul, map_neg, hu, hx2, hx3]; ring
    simp only [dxL1_mul, dxL1_sub, dxL1_pow_zero 0 hdf23, dxL1_pow_zero 0 hdf20,
      dxL1_pow_zero 0 hdf30, hcoef, map_pow, map_mul, hf2, hf3, heA2, heA3, hF0, hdF0,
      mul_zero, zero_mul, add_zero, zero_add] at h
    have h' : z0 * evL1 k Q0 = z0 * ((z0 * z1) ^ r *
        (dxL1 k 0 A2 * z1 ^ (a3 + 1) - (X 0) ^ 2 * (X 1) * dxL1 k 0 A3 * z0 ^ a2)) := by
      rw [pow_succ z1 a3]
      have hz0e : (X 0 : P2 k) ^ 5 = -z0 * (X 0) ^ 2 := by simp only [z0]; ring
      rw [hz0e] at h; linear_combination -h
    exact mul_left_cancel₀ hz0_ne h'
  have hesnd : evL1 k Q0 * ((X 0) ^ 2 * (X 1) ^ 2) = (z0 * z1) ^ r *
      (evL1 k B2 * (z0 * z1) * z1 ^ a3 + (X 0) ^ 5 * (X 1) * evL1 k B3 * z0 ^ a2) := by
    have h := congrArg (evL1 k) hsnd
    have hcoef : evL1 k (-uPoly * (x2 * x3 * uPoly)) = -((X 0 : P2 k) ^ 5 * X 1) := by
      rw [map_mul, map_neg, map_mul, map_mul, hu, hx2, hx3]; ring
    rw [map_mul, map_pow, map_mul, map_sub, map_mul, map_mul, map_mul, map_mul, map_mul,
      hcoef, map_pow, map_pow, hf2, hf3, map_add, map_mul, map_mul, hG, hF0, mul_zero,
      add_zero] at h
    linear_combination -h
  have h1 : evL1 k Q0 * ((X 0) ^ 2 * (X 1) ^ 2) = (z0 * z1) ^ r *
      ((X 0) ^ 2 * (X 1) ^ 2 * z1 ^ (a3 + 1) * dxL1 k 0 A2 +
        (X 0) ^ 4 * z0 ^ a2 * (z1 * dxL1 k 0 A3)) := by
    rw [hdfst0]
    have hz1e : (X 1 : P2 k) * (X 1) ^ 2 = -z1 := by simp only [z1]; ring
    linear_combination (z0 * z1) ^ r * (X 0) ^ 4 * z0 ^ a2 * dxL1 k 0 A3 * (-hz1e)
  rw [hrel3] at h1
  have h2 : C c * ((z0 * z1) ^ r * (z0 ^ a2 * z1 ^ a3 * ((X 0) ^ 4 * (X 1) ^ 2))) =
      (z0 * z1) ^ r *
        (z1 ^ (a3 + 1) * ((X 0) ^ 2 * (X 1) ^ 2 * dxL1 k 0 A2 - z0 * evL1 k B2)) +
      (z0 * z1) ^ r *
        (z0 ^ a2 * ((X 0) ^ 4 * z0 * dxL1 k 1 A3 - (X 0) ^ 5 * (X 1) * evL1 k B3)) := by
    rw [pow_succ z1 a3]; linear_combination h1 - hesnd
  have hz0p : ∀ m, z0 ^ m = C ((-1 : k) ^ m) * (X 0) ^ (3 * m) := fun m => by
    rw [show z0 = C (-1 : k) * (X 0) ^ 3 by simp [z0], mul_pow, ← map_pow, ← pow_mul]
  have hz1p : ∀ m, z1 ^ m = C ((-1 : k) ^ m) * (X 1) ^ (3 * m) := fun m => by
    rw [show z1 = C (-1 : k) * (X 1) ^ 3 by simp [z1], mul_pow, ← map_pow, ← pow_mul]
  have hz01p : (z0 * z1) ^ r =
      C ((-1 : k) ^ (2 * r)) * ((X 0) ^ (3 * r) * (X 1) ^ (3 * r)) := by
    rw [mul_pow, hz0p r, hz1p r, two_mul, pow_add, map_mul]; ring
  have hlhs : C c * ((z0 * z1) ^ r * (z0 ^ a2 * z1 ^ a3 * ((X 0) ^ 4 * (X 1) ^ 2))) =
      C (c * (-1 : k) ^ (2 * r) * (-1 : k) ^ a2 * (-1 : k) ^ a3) *
        ((X 0) ^ (3 * r + 3 * a2 + 4) * (X 1) ^ (3 * r + 3 * a3 + 2)) := by
    rw [hz01p, hz0p a2, hz1p a3]; simp only [map_mul, pow_add]; ring
  have hr1 : ∃ P : P2 k,
      (z0 * z1) ^ r *
        (z1 ^ (a3 + 1) * ((X 0) ^ 2 * (X 1) ^ 2 * dxL1 k 0 A2 - z0 * evL1 k B2)) =
        (X 1) ^ (3 * r + 3 * a3 + 3) * P := by
    refine ⟨C ((-1 : k) ^ (2 * r)) * (X 0) ^ (3 * r) * C ((-1 : k) ^ (a3 + 1)) *
      ((X 0) ^ 2 * (X 1) ^ 2 * dxL1 k 0 A2 - z0 * evL1 k B2), ?_⟩
    rw [hz01p, hz1p (a3 + 1), show 3 * r + 3 * a3 + 3 = 3 * r + 3 * (a3 + 1) by omega, pow_add]
    ring
  have hr2 : ∃ Q : P2 k,
      (z0 * z1) ^ r *
        (z0 ^ a2 * ((X 0) ^ 4 * z0 * dxL1 k 1 A3 - (X 0) ^ 5 * (X 1) * evL1 k B3)) =
        (X 0) ^ (3 * r + 3 * a2 + 5) * Q := by
    refine ⟨C ((-1 : k) ^ (2 * r)) * (X 1) ^ (3 * r) * C ((-1 : k) ^ a2) *
      (-((X 0) ^ 2) * dxL1 k 1 A3 - (X 1) * evL1 k B3), ?_⟩
    rw [hz01p, hz0p a2]; simp only [z0, pow_add]; ring
  rcases hr1 with ⟨P, hP⟩; rcases hr2 with ⟨Q, hQ⟩
  rw [hlhs, hP, hQ] at h2
  have hmon := congrArg
    (coeff (Finsupp.single (0 : Fin 2) (3 * r + 3 * a2 + 4) +
      Finsupp.single (1 : Fin 2) (3 * r + 3 * a3 + 2))) h2
  rw [coeff_C_mul, coeff_X0_X1_pow, mul_one, coeff_add,
    coeff_mul_X_pow_one _ _ (by omega), coeff_mul_X_pow_zero _ _ (by omega), add_zero] at hmon
  have hm1 : ∀ m : ℕ, (-1 : k) ^ m ≠ 0 := fun m => pow_ne_zero m (neg_ne_zero.mpr one_ne_zero)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hc_ne (hm1 _)) (hm1 _)) (hm1 _) hmon

end ExplicitCocycle

/-! ### Section 7: Quotient chart equivalence, smoothness, deformation, and cocycle assembly -/

section FinalAssembly

private noncomputable def hypOpen {R : Type u} [CommRing R] {d : ℕ} {F : P4 R}
    (hF : F.IsHomogeneous d) (f : P4 R) : (hypScheme hF).Opens :=
  letI := quotGradedAlgebra hF
  Proj.basicOpen (quotSub F) (Ideal.Quotient.mk (Ideal.span ({F} : Set (P4 R))) f)

private lemma mkF_zero {R : Type u} [CommRing R] (F : P4 R) :
    Ideal.Quotient.mk (Ideal.span ({F} : Set (P4 R))) F = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)

private lemma quotSub_inj_deg {R : Type u} [CommRing R] {d : ℕ} {F : P4 R}
    (hF : F.IsHomogeneous d) {a b : ℕ} {x : Q4 F}
    (ha : x ∈ quotSub F a) (hb : x ∈ quotSub F b) (hx : x ≠ 0) : a = b := by
  let _ := quotGradedAlgebra hF
  by_contra hab
  have h1 : (DirectSum.decompose (quotSub F) x b : Q4 F) = 0 := by
    rw [DirectSum.decompose_of_mem_ne (quotSub F) ha hab]
  have h2 : (DirectSum.decompose (quotSub F) x b : Q4 F) = x :=
    DirectSum.decompose_of_mem_same (quotSub F) hb
  exact hx (h2.symm.trans h1)

private noncomputable def quotDehom {R : Type u} [CommRing R] (F : P4 R) (i : Fin 4) :
    Q4 F →+* (P3 R ⧸ Ideal.span ({dehomEval R i F} : Set (P3 R))) :=
  Ideal.Quotient.lift (Ideal.span ({F} : Set (P4 R)))
    ((Ideal.Quotient.mk (Ideal.span ({dehomEval R i F} : Set (P3 R)))).comp
      (dehomEval R i).toRingHom)
    (fun p hp => by
      rw [Ideal.mem_span_singleton] at hp
      rcases hp with ⟨q, rfl⟩
      simp only [RingHom.comp_apply, map_mul]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨_, rfl⟩))

private lemma quotDehom_X_self {R : Type u} [CommRing R] (F : P4 R) (i : Fin 4) :
    quotDehom F i (Ideal.Quotient.mk _ (X i)) = 1 := by
  change Ideal.Quotient.mk _ (dehomEval R i (X i)) = 1
  rw [dehomEval, aeval_X, dehomVec_self, map_one]

private noncomputable def quotAwayToP3Quot {R : Type u} [CommRing R] {d : ℕ} {F : P4 R}
    (hF : F.IsHomogeneous d) (i : Fin 4) :
    letI := quotGradedAlgebra hF
    HomogeneousLocalization.Away (quotSub F)
      (Ideal.Quotient.mk (Ideal.span ({F} : Set (P4 R))) (X i)) →+*
      (P3 R ⧸ Ideal.span ({dehomEval R i F} : Set (P3 R))) :=
  letI := quotGradedAlgebra hF
  let xi : Q4 F := Ideal.Quotient.mk _ (X i)
  have hden : ∀ y : Q4 F, y ∈ Submonoid.powers xi → quotDehom F i y = 1 := by
    rintro _ ⟨n, rfl⟩; rw [map_pow, quotDehom_X_self, one_pow]
  { toFun := Quotient.lift (fun nd => quotDehom F i nd.num.1) fun a b hab => by
      change Localization.mk a.num.1 ⟨a.den.1, a.den_mem⟩ =
        Localization.mk b.num.1 ⟨b.den.1, b.den_mem⟩ at hab
      rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hab
      rcases hab with ⟨⟨c, hc⟩, hce⟩
      have h := congrArg (quotDehom F i) hce
      simp only [map_mul, hden c hc, hden a.den.1 a.den_mem, hden b.den.1 b.den_mem,
        one_mul] at h
      exact h
    map_one' := map_one (quotDehom F i)
    map_mul' := fun x y => by
      induction x using Quotient.inductionOn with | h a =>
      induction y using Quotient.inductionOn with | h b =>
      exact map_mul (quotDehom F i) a.num.1 b.num.1
    map_zero' := map_zero (quotDehom F i)
    map_add' := fun x y => by
      induction x using Quotient.inductionOn with | h a =>
      induction y using Quotient.inductionOn with | h b =>
      change quotDehom F i (a.den.1 * b.num.1 + b.den.1 * a.num.1) =
        quotDehom F i a.num.1 + quotDehom F i b.num.1
      rw [map_add, map_mul, map_mul, hden a.den.1 a.den_mem, hden b.den.1 b.den_mem,
        one_mul, one_mul, add_comm] }

private noncomputable def p3QuotToQuotAway {R : Type u} [CommRing R] {d : ℕ} {F : P4 R}
    (hF : F.IsHomogeneous d) (i : Fin 4) :
    letI := quotGradedAlgebra hF
    (P3 R ⧸ Ideal.span ({dehomEval R i F} : Set (P3 R))) →+*
      HomogeneousLocalization.Away (quotSub F)
        (Ideal.Quotient.mk (Ideal.span ({F} : Set (P4 R))) (X i)) :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin 4) (R := R)
  letI := quotGradedAlgebra hF
  Ideal.Quotient.lift (Ideal.span ({dehomEval R i F} : Set (P3 R)))
    ((HomogeneousLocalization.Away.map (mkGradedHom hF) (X i)).comp (p3ToPolyAway R i))
    (fun p hp => by
      rw [Ideal.mem_span_singleton] at hp
      rcases hp with ⟨q, rfl⟩
      change HomogeneousLocalization.Away.map (mkGradedHom hF) (X i)
        (p3ToPolyAway R i (dehomEval R i F * q)) = 0
      rw [map_mul, map_mul]
      have h0 : HomogeneousLocalization.Away.map (mkGradedHom hF) (X i)
          (p3ToPolyAway R i (dehomEval R i F)) = 0 := by
        rw [homog_rehomog i hF]
        apply HomogeneousLocalization.val_injective
        rw [HomogeneousLocalization.val_zero]
        change Localization.mk (Ideal.Quotient.mk (Ideal.span ({F} : Set (P4 R))) F) _ = 0
        rw [mkF_zero, Localization.mk_zero]
      rw [h0, zero_mul])

private noncomputable def quotAwayRingEquiv {R : Type u} [CommRing R] {d : ℕ} {F : P4 R}
    (hF : F.IsHomogeneous d) (i : Fin 4) :
    letI := quotGradedAlgebra hF
    HomogeneousLocalization.Away (quotSub F)
      (Ideal.Quotient.mk (Ideal.span ({F} : Set (P4 R))) (X i)) ≃+*
      (P3 R ⧸ Ideal.span ({dehomEval R i F} : Set (P3 R))) :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin 4) (R := R)
  letI := quotGradedAlgebra hF
  RingEquiv.ofRingHom (quotAwayToP3Quot hF i) (p3QuotToQuotAway hF i)
    (RingHom.ext fun z => by
      rcases Ideal.Quotient.mk_surjective z with ⟨p, rfl⟩
      have hcomp : ((quotAwayToP3Quot hF i).comp
          (HomogeneousLocalization.Away.map (mkGradedHom hF) (X i))) =
          (Ideal.Quotient.mk _).comp (polyAwayToP3 R i) :=
        RingHom.ext fun w => by
          induction w using Quotient.inductionOn with | h nd => rfl
      change ((quotAwayToP3Quot hF i).comp
        (HomogeneousLocalization.Away.map (mkGradedHom hF) (X i))) (p3ToPolyAway R i p) = _
      rw [hcomp, RingHom.comp_apply]
      exact congrArg (Ideal.Quotient.mk _) ((polyAwayRingEquiv R i).apply_symm_apply p))
    (RingHom.ext fun z => by
      induction z using Quotient.inductionOn with
      | h nd =>
        rcases nd.num.2 with ⟨p, hp, hmp⟩
        have h1 : p3QuotToQuotAway hF i (quotAwayToP3Quot hF i (HomogeneousLocalization.mk nd)) =
            HomogeneousLocalization.Away.map (mkGradedHom hF) (X i)
              (p3ToPolyAway R i (dehomEval R i p)) := by
          change p3QuotToQuotAway hF i (quotDehom F i nd.num.1) = _
          rw [← hmp]; rfl
        change p3QuotToQuotAway hF i (quotAwayToP3Quot hF i (HomogeneousLocalization.mk nd)) =
          HomogeneousLocalization.mk nd
        rw [h1]
        rw [homog_rehomog i hp]
        have hdm : (nd.den : Q4 F) ∈ Submonoid.powers (Ideal.Quotient.mk _ (X i)) := nd.den_mem
        rcases hdm with ⟨e, he⟩
        by_cases h0 : (nd.den : Q4 F) = 0
        · have _ : Subsingleton
              (HomogeneousLocalization.Away (quotSub F) (Ideal.Quotient.mk _ (X i))) :=
            HomogeneousLocalization.subsingleton _ (h0 ▸ nd.den_mem)
          exact Subsingleton.elim _ _
        · have hde : (nd.den : Q4 F) ∈ quotSub F e :=
            ⟨(X i) ^ e, by simpa using (isHomogeneous_X R i).pow e,
              (map_pow (Ideal.Quotient.mk _) (X i) e).trans he⟩
          have hdeg : e = nd.deg := quotSub_inj_deg hF hde nd.den.2 h0
          subst hdeg
          apply HomogeneousLocalization.val_injective
          have hmp' : Ideal.Quotient.mk (Ideal.span ({F} : Set (P4 R))) p = nd.num.1 := hmp
          change Localization.mk (Ideal.Quotient.mk _ p) _ = Localization.mk nd.num.1 _
          rw [hmp']; congr 1; apply Subtype.ext
          exact (map_pow (Ideal.Quotient.mk _) (X i) nd.deg).trans he)

private lemma quotAwayRingEquiv_mkGraded {R : Type u} [CommRing R] {d : ℕ} {F : P4 R}
    (hF : F.IsHomogeneous d) (i : Fin 4) :
    letI := MvPolynomial.gradedAlgebra (σ := Fin 4) (R := R)
    letI := quotGradedAlgebra hF
    (quotAwayRingEquiv hF i).toRingHom.comp
        (HomogeneousLocalization.Away.map (mkGradedHom hF) (X i)) =
      (Ideal.Quotient.mk (Ideal.span ({dehomEval R i F} : Set (P3 R)))).comp
        (polyAwayRingEquiv R i).toRingHom :=
  RingHom.ext fun z => by induction z using Quotient.inductionOn with | h _ => rfl

private lemma quotAwayRingEquiv_algebraMap {R : Type u} [CommRing R] {d : ℕ} {F : P4 R}
    (hF : F.IsHomogeneous d) (i : Fin 4) :
    letI := quotGradedAlgebra hF
    (quotAwayRingEquiv hF i).toRingHom.comp
        ((HomogeneousLocalization.fromZeroRingHom (quotSub F)
          (Submonoid.powers (Ideal.Quotient.mk _ (X i)))).comp
          (algebraMap R (quotSub F 0))) =
      algebraMap R (P3 R ⧸ Ideal.span ({dehomEval R i F} : Set (P3 R))) := by
  let _ := quotGradedAlgebra hF
  ext r
  change quotDehom F i (algebraMap R (quotSub F 0) r).1 = _
  have hr : (algebraMap R (quotSub F 0) r).1 = Ideal.Quotient.mk _ (C r) := by
    rw [Algebra.algebraMap_eq_smul_one, SetLike.val_smul]
    change (Ideal.Quotient.mkₐ R (Ideal.span ({F} : Set (P4 R)))) (r • (1 : P4 R)) = _
    rw [Algebra.smul_def, mul_one, algebraMap_eq]; rfl
  rw [hr]
  change Ideal.Quotient.mk _ (dehomEval R i (C r)) = Ideal.Quotient.mk _ (C r)
  rw [dehomEval, aeval_C, algebraMap_eq]

private noncomputable def p3QuotMap {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    {FR : P4 R} {FS : P4 S} (hmap : MvPolynomial.map φ FR = FS) (i : Fin 4) :
    (P3 R ⧸ Ideal.span ({dehomEval R i FR} : Set (P3 R))) →+*
      (P3 S ⧸ Ideal.span ({dehomEval S i FS} : Set (P3 S))) :=
  Ideal.Quotient.lift _
    ((Ideal.Quotient.mk _).comp (MvPolynomial.map φ))
    (fun p hp => by
      rw [Ideal.mem_span_singleton] at hp
      rcases hp with ⟨q, rfl⟩
      simp only [RingHom.comp_apply, map_mul, dehomEval_map, hmap]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨_, rfl⟩))

private lemma p3QuotMap_surjective {R S : Type u} [CommRing R] [CommRing S] {φ : R →+* S}
    (hφ : Function.Surjective φ) {FR : P4 R} {FS : P4 S}
    (hmap : MvPolynomial.map φ FR = FS) (i : Fin 4) :
    Function.Surjective (p3QuotMap φ hmap i) := by
  intro y
  rcases Ideal.Quotient.mk_surjective y with ⟨q, rfl⟩
  rcases MvPolynomial.map_surjective φ hφ q with ⟨p, rfl⟩
  exact ⟨Ideal.Quotient.mk _ p, rfl⟩

private noncomputable def awayCongr {A σ : Type u} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] {f g : A} (h : f = g) :
    HomogeneousLocalization.Away 𝒜 f ≃+* HomogeneousLocalization.Away 𝒜 g :=
  h ▸ RingEquiv.refl _

private lemma awayCongr_mk {σ A : Type u} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] {f g : A} (h : f = g)
    (nd1 : HomogeneousLocalization.NumDenSameDeg 𝒜 (Submonoid.powers f))
    (nd2 : HomogeneousLocalization.NumDenSameDeg 𝒜 (Submonoid.powers g))
    (h1 : (nd1.num : A) = (nd2.num : A)) (h2 : (nd1.den : A) = (nd2.den : A)) :
    awayCongr 𝒜 h (HomogeneousLocalization.mk nd1) = HomogeneousLocalization.mk nd2 := by
  subst h
  apply HomogeneousLocalization.val_injective
  change Localization.mk (nd1.num : A) _ = Localization.mk (nd2.num : A) _
  rw [h1]; congr 1; exact Subtype.ext h2

private lemma modGradedHom_X {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    {d : ℕ} {FR : P4 R} {FS : P4 S} (hFR : FR.IsHomogeneous d) (hFS : FS.IsHomogeneous d)
    (hmap : MvPolynomial.map φ FR = FS) (i : Fin 4) :
    letI := quotGradedAlgebra hFR
    letI := quotGradedAlgebra hFS
    (modGradedHom φ hFR hFS hmap) (Ideal.Quotient.mk _ (X i)) = Ideal.Quotient.mk _ (X i) := by
  change Ideal.Quotient.mk _ (MvPolynomial.map φ (X i)) = _; rw [map_X]

private lemma quotAwayRingEquiv_modGraded {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) {d : ℕ} {FR : P4 R} {FS : P4 S}
    (hFR : FR.IsHomogeneous d) (hFS : FS.IsHomogeneous d)
    (hmap : MvPolynomial.map φ FR = FS) (i : Fin 4) :
    letI := quotGradedAlgebra hFR
    letI := quotGradedAlgebra hFS
    ((quotAwayRingEquiv hFS i).toRingHom.comp
        (awayCongr (quotSub FS) (modGradedHom_X φ hFR hFS hmap i)).toRingHom).comp
        (HomogeneousLocalization.Away.map (modGradedHom φ hFR hFS hmap)
          (Ideal.Quotient.mk _ (X i))) =
      (p3QuotMap φ hmap i).comp (quotAwayRingEquiv hFR i).toRingHom := by
  let _ := quotGradedAlgebra hFR
  let _ := quotGradedAlgebra hFS
  apply RingHom.ext; intro z
  induction z using Quotient.inductionOn with
  | h nd =>
    rcases nd.num.2 with ⟨p, hp, hmp⟩
    have hdm : (nd.den : Q4 FR) ∈ Submonoid.powers (Ideal.Quotient.mk _ (X i)) := nd.den_mem
    rcases hdm with ⟨e, he⟩
    let g := modGradedHom φ hFR hFS hmap
    let nd' : HomogeneousLocalization.NumDenSameDeg (quotSub FS)
        (Submonoid.powers (Ideal.Quotient.mk _ (X i))) :=
      { deg := nd.deg
        num := ⟨g nd.num.1, g.map_mem nd.num.2⟩
        den := ⟨g nd.den.1, g.map_mem nd.den.2⟩
        den_mem := ⟨e, by
          rw [← modGradedHom_X φ hFR hFS hmap i]
          change (g _) ^ e = g nd.den.1
          rw [← map_pow]; exact congrArg g he⟩ }
    have hmv : awayCongr (quotSub FS) (modGradedHom_X φ hFR hFS hmap i)
        (HomogeneousLocalization.Away.map g (Ideal.Quotient.mk _ (X i))
          (HomogeneousLocalization.mk nd)) = HomogeneousLocalization.mk nd' := by
      have hw : HomogeneousLocalization.Away.map g (Ideal.Quotient.mk _ (X i))
          (HomogeneousLocalization.mk nd) = HomogeneousLocalization.mk
          { deg := nd.deg
            num := ⟨g nd.num.1, g.map_mem nd.num.2⟩
            den := ⟨g nd.den.1, g.map_mem nd.den.2⟩
            den_mem := (⟨e, by change (g _) ^ e = _; rw [← map_pow]; exact congrArg g he⟩ :
              _ ∈ Submonoid.powers (g (Ideal.Quotient.mk _ (X i)))) } := by
        apply HomogeneousLocalization.val_injective; rfl
      rw [hw]
      have _ := hp
      exact awayCongr_mk (quotSub FS) (modGradedHom_X φ hFR hFS hmap i) _ nd' rfl rfl
    change quotAwayRingEquiv hFS i (awayCongr (quotSub FS) (modGradedHom_X φ hFR hFS hmap i)
      (HomogeneousLocalization.Away.map g (Ideal.Quotient.mk _ (X i))
        (HomogeneousLocalization.mk nd))) =
      p3QuotMap φ hmap i (quotAwayRingEquiv hFR i (HomogeneousLocalization.mk nd))
    rw [hmv]
    change quotDehom FS i (g nd.num.1) = p3QuotMap φ hmap i (quotDehom FR i nd.num.1)
    have hmp' : Ideal.Quotient.mk (Ideal.span ({FR} : Set (P4 R))) p = nd.num.1 := hmp
    rw [← hmp']
    change Ideal.Quotient.mk _ (dehomEval S i (MvPolynomial.map φ p)) =
      Ideal.Quotient.mk _ (MvPolynomial.map φ (dehomEval R i p))
    rw [dehomEval_map]

/-! ### Covering of `ℙ³` and `Proj (R[x] ⧸ (F))` by standard charts and by the 6-open cover -/

private lemma pos_deg_mem_of_vars_mem {R : Type u} [CommRing R] {I : Ideal (P4 R)}
    (hvars : ∀ i : Fin 4, (X i : P4 R) ∈ I) {n : ℕ} (hn : 0 < n) {p : P4 R}
    (hp : p.IsHomogeneous n) : p ∈ I := by
  classical
  rw [← p.support_sum_monomial_coeff]
  refine I.sum_mem fun s hs => ?_
  have hdeg : ∑ i : Fin 4, s i = n := by
    have h1 := hp (mem_support_iff.mp hs)
    simp only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] at h1
    rwa [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simpa using hi)] at h1
  have hex : ∃ i : Fin 4, 0 < s i := by
    by_contra hall
    have h0 : ∀ i : Fin 4, s i = 0 := fun i => by
      have hi : ¬ 0 < s i := fun h => hall ⟨i, h⟩; omega
    simp [h0] at hdeg; omega
  rcases hex with ⟨i, hi⟩
  rw [monomial_eq, Finsupp.prod_of_support_subset s (Finset.subset_univ _) _
    (fun _ _ => pow_zero _), ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hpow : (X i : P4 R) ^ s i = X i * (X i) ^ (s i - 1) := by
    conv_lhs => rw [show s i = (s i - 1) + 1 by omega, pow_succ']
  rw [hpow]
  have hmul : C (coeff s p) *
      (X i * X i ^ (s i - 1) * ∏ x ∈ Finset.univ.erase i, (X x : P4 R) ^ s x) =
      (C (coeff s p) * X i ^ (s i - 1) * ∏ x ∈ Finset.univ.erase i, (X x : P4 R) ^ s x) *
        X i := by ring
  rw [hmul]; exact I.mul_mem_left _ (hvars i)

private lemma p3_stdChart_iSup (R : Type u) [CommRing R] :
    (⨆ i : Fin 4, (standardChart R i).1) = ⊤ := by
  classical
  let _ := MvPolynomial.gradedAlgebra (σ := Fin 4) (R := R)
  apply top_unique; intro x _
  by_contra hx
  have hvars : ∀ i : Fin 4, (X i : P4 R) ∈ x.asHomogeneousIdeal.toIdeal := fun i => by
    by_contra hi
    exact hx (TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩)
  apply x.not_irrelevant_le
  intro p hp
  have hmem : ∀ n : ℕ, (DirectSum.decompose (polyGrading R) p n : P4 R) ∈
      x.asHomogeneousIdeal.toIdeal := fun n => by
    by_cases hn : n = 0
    · subst hn; change (DirectSum.decompose (polyGrading R) p 0 : P4 R) = 0 at hp
      rw [hp]; exact x.asHomogeneousIdeal.toIdeal.zero_mem
    · exact pos_deg_mem_of_vars_mem hvars (Nat.pos_of_ne_zero hn)
        (DirectSum.decompose (polyGrading R) p n).2
  have hsum : ∑ n ∈ (DirectSum.decompose (polyGrading R) p).support,
      (DirectSum.decompose (polyGrading R) p n : P4 R) = p :=
    DirectSum.sum_support_decompose (polyGrading R) p
  rw [← hsum]
  exact x.asHomogeneousIdeal.toIdeal.sum_mem fun n _ => hmem n

private lemma hyp_stdChart_iSup {R : Type u} [CommRing R] {d : ℕ} {F : P4 R}
    (hF : F.IsHomogeneous d) :
    (⨆ i : Fin 4, hypOpen hF (X i)) = ⊤ := by
  classical
  let _ := quotGradedAlgebra hF
  apply top_unique; intro x _
  by_contra hx
  let I : Ideal (P4 R) := x.asHomogeneousIdeal.toIdeal.comap (Ideal.Quotient.mk _)
  have hvars : ∀ i : Fin 4, (X i : P4 R) ∈ I := fun i => by
    by_contra hi
    exact hx (TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩)
  apply x.not_irrelevant_le
  intro q hq
  have hmem : ∀ n : ℕ, (DirectSum.decompose (quotSub F) q n : Q4 F) ∈
      x.asHomogeneousIdeal.toIdeal := fun n => by
    by_cases hn : n = 0
    · subst hn; change (DirectSum.decompose (quotSub F) q 0 : Q4 F) = 0 at hq
      rw [hq]; exact x.asHomogeneousIdeal.toIdeal.zero_mem
    · rcases (DirectSum.decompose (quotSub F) q n).2 with ⟨p, hp, hmp⟩
      rw [← hmp]
      exact pos_deg_mem_of_vars_mem hvars (Nat.pos_of_ne_zero hn) hp
  have hsum : ∑ n ∈ (DirectSum.decompose (quotSub F) q).support,
      (DirectSum.decompose (quotSub F) q n : Q4 F) = q :=
    DirectSum.sum_support_decompose (quotSub F) q
  change q ∈ x.asHomogeneousIdeal.toIdeal
  rw [← hsum]
  exact x.asHomogeneousIdeal.toIdeal.sum_mem fun n _ => hmem n

private lemma hyp_cover6_iSup {R : Type u} [CommRing R] {d : ℕ} {F : P4 R}
    (hF : F.IsHomogeneous d) :
    (⨆ i : Fin 6, hypOpen hF (coverPoly R i)) = ⊤ := by
  let _ := quotGradedAlgebra hF
  apply top_unique; intro x _
  by_contra hx
  let J : Ideal (Q4 F) := x.asHomogeneousIdeal.toIdeal
  have hJ : J.IsPrime := x.isPrime
  have hc : ∀ i : Fin 6, Ideal.Quotient.mk _ (coverPoly R i) ∈ J := fun i => by
    by_contra hi
    exact hx (TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩)
  rcases coverPoly_span_vars R with ⟨h0, h1, h2, h3⟩
  have hvars : ∀ i : Fin 4, (X i : P4 R) ∈ J.comap (Ideal.Quotient.mk _) := fun i => by
    apply hJ.mem_of_pow_mem 3
    rw [← map_pow]
    fin_cases i
    · change Ideal.Quotient.mk _ (x0 ^ 3) ∈ J
      rw [h0, map_add, map_mul]; exact J.add_mem (hc 4) (J.mul_mem_left _ (hc 0))
    · change Ideal.Quotient.mk _ (x1 ^ 3) ∈ J
      rw [h1, map_add, map_mul]; exact J.add_mem (hc 5) (J.mul_mem_left _ (hc 1))
    · change Ideal.Quotient.mk _ (x2 ^ 3) ∈ J
      rw [h2, map_sub, map_mul]; exact J.sub_mem (J.mul_mem_left _ (hc 0)) (hc 2)
    · change Ideal.Quotient.mk _ (x3 ^ 3) ∈ J
      rw [h3, map_sub, map_mul]; exact J.sub_mem (J.mul_mem_left _ (hc 1)) (hc 3)
  have htop : x ∈ (⨆ i : Fin 4, hypOpen hF (X i)) := by
    rw [hyp_stdChart_iSup hF]; trivial
  rcases TopologicalSpace.Opens.mem_iSup.mp htop with ⟨i, hi⟩
  exact hi (hvars i)

/-! ### Part 1: `IsSmoothProjectiveHypersurface` for the smooth quartic `X ↪ ℙ³_k` -/

private lemma quarticF_ne_zero (k : Type u) [Field k] [CharZero k] : quarticF k ≠ 0 := by
  intro h
  have hev := congrArg (eval (![2, 0, 1, 0] : Fin 4 → k)) h
  simp [quarticF, uPoly, vPoly, x0, x1, x2, x3] at hev
  norm_num at hev

private lemma dehom_quarticF_ne_zero (k : Type u) [Field k] [CharZero k] (i : Fin 4) :
    dehomEval k i (quarticF k) ≠ 0 := by
  intro h
  fin_cases i
  · have hev := congrArg (eval (![2, 0, 1] : Fin 3 → k)) h
    simp [quarticF, uPoly, vPoly, x0, x1, x2, x3, dehomEval, dehomVec] at hev; norm_num at hev
  · have hev := congrArg (eval (![2, 1, 0] : Fin 3 → k)) h
    simp [quarticF, uPoly, vPoly, x0, x1, x2, x3, dehomEval, dehomVec] at hev; norm_num at hev
  · have hev := congrArg (eval (![2, 0, 0] : Fin 3 → k)) h
    simp [quarticF, uPoly, vPoly, x0, x1, x2, x3, dehomEval, dehomVec] at hev; norm_num at hev
  · have hev := congrArg (eval (![2, 0, 1] : Fin 3 → k)) h
    simp [quarticF, uPoly, vPoly, x0, x1, x2, x3, dehomEval, dehomVec] at hev; norm_num at hev

private lemma quartic_basicOpen0_nonempty (k : Type u) [Field k] :
    Nonempty (hypOpen (isHomog_quarticF k) (coverPoly k 0)) := by
  let _ := quotGradedAlgebra (isHomog_quarticF k)
  let evP : P4 k →ₐ[k] Polynomial k := aeval ![Polynomial.X, 0, Polynomial.X, 0]
  have hev_hom : ∀ (n : ℕ) (q : P4 k), q.IsHomogeneous n →
      ∃ c : k, evP q = Polynomial.C c * Polynomial.X ^ n := by
    intro n q hq
    classical
    rw [← q.support_sum_monomial_coeff, map_sum]
    have hterm : ∀ s ∈ q.support,
        ∃ c : k, evP (monomial s (coeff s q)) = Polynomial.C c * Polynomial.X ^ n := by
      intro s hs
      have hdeg : s 0 + s 1 + s 2 + s 3 = n := by
        have h1 := hq (mem_support_iff.mp hs)
        simp only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] at h1
        rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simpa using hi),
          Fin.sum_univ_four] at h1
        omega
      simp only [evP, aeval_monomial]
      rw [Finsupp.prod_of_support_subset s (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
        Fin.prod_univ_four]
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      by_cases h1 : s 1 = 0
      · by_cases h3 : s 3 = 0
        · refine ⟨coeff s q, ?_⟩
          rw [h1, h3, pow_zero, mul_one, mul_one, ← pow_add,
            show s 0 + s 2 = n by omega]; rfl
        · exact ⟨0, by rw [zero_pow h3, mul_zero, mul_zero, map_zero, zero_mul]⟩
      · exact ⟨0, by rw [zero_pow h1, mul_zero, zero_mul, zero_mul, mul_zero, map_zero, zero_mul]⟩
    choose cf hcf using fun (s : q.support) => hterm s.1 s.2
    refine ⟨∑ s : q.support, cf s, ?_⟩
    rw [← Finset.sum_attach q.support, map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => hcf s
  have hevF : evP (quarticF k) = 0 := by
    simp [evP, quarticF, uPoly, vPoly, x0, x1, x2, x3]
  let evQ : Q4 (quarticF k) →+* Polynomial k :=
    Ideal.Quotient.lift _ evP.toRingHom fun p hp => by
      rw [Ideal.mem_span_singleton] at hp; rcases hp with ⟨q, rfl⟩
      simp [map_mul, hevF]
  have hprime : (RingHom.ker evQ).IsPrime := RingHom.ker_isPrime evQ
  have hhom : (RingHom.ker evQ).IsHomogeneous (quotSub (quarticF k)) := by
    classical
    intro n q hq
    change evQ q = 0 at hq
    let d := DirectSum.decompose (quotSub (quarticF k)) q
    have hcoeff : ∀ m : ℕ, ∃ c : k, evQ (d m).1 = Polynomial.C c * Polynomial.X ^ m := fun m => by
      rcases (d m).2 with ⟨pm, hpm, hmpm⟩
      rcases hev_hom m pm hpm with ⟨c, hc⟩
      exact ⟨c, by rw [← hmpm]; exact hc⟩
    choose cm hcm using hcoeff
    have hsum0 : ∑ m ∈ d.support, Polynomial.C (cm m) * Polynomial.X ^ m = 0 := by
      have hdec : ∑ m ∈ d.support, (d m : Q4 (quarticF k)) = q :=
        DirectSum.sum_support_decompose (quotSub (quarticF k)) q
      have h1 := congrArg evQ hdec
      rw [hq, map_sum] at h1
      exact (Finset.sum_congr rfl fun m _ => (hcm m).symm).trans h1
    change evQ (d n).1 = 0
    rw [hcm n]
    have hcn := congrArg (Polynomial.coeff · n) hsum0
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, Polynomial.coeff_zero] at hcn
    by_cases hns : n ∈ d.support
    · rw [Finset.sum_eq_single n (fun m _ hm => if_neg hm.symm)
        (fun h => (h hns).elim), if_pos rfl] at hcn
      rw [hcn, map_zero, zero_mul]
    · have h0 : (d n : Q4 (quarticF k)) = 0 := by rw [DFinsupp.notMem_support_iff.mp hns]; rfl
      rw [← hcm n, h0]; exact map_zero evQ
  have hnirr : ¬ HomogeneousIdeal.irrelevant (quotSub (quarticF k)) ≤ ⟨RingHom.ker evQ, hhom⟩ := by
    intro hle
    have hmem : Ideal.Quotient.mk _ (X 0 : P4 k) ∈
        HomogeneousIdeal.irrelevant (quotSub (quarticF k)) := by
      change (DirectSum.decompose (quotSub (quarticF k))
        (Ideal.Quotient.mk _ (X 0 : P4 k)) 0 : Q4 (quarticF k)) = 0
      have hx1 : Ideal.Quotient.mk _ (X 0 : P4 k) ∈ quotSub (quarticF k) 1 :=
        ⟨X 0, isHomogeneous_X k 0, rfl⟩
      exact DirectSum.decompose_of_mem_ne (quotSub (quarticF k)) hx1 (by omega)
    have h0 : evP (X 0) = 0 := hle hmem
    simp [evP, Polynomial.X_ne_zero] at h0
  let pt : ProjectiveSpectrum (quotSub (quarticF k)) :=
    { asHomogeneousIdeal := ⟨RingHom.ker evQ, hhom⟩
      isPrime := hprime
      not_irrelevant_le := hnirr }
  refine ⟨⟨pt, ?_⟩⟩
  intro hmem
  have h0 : evP (coverPoly k 0) = 0 := hmem
  have hne : (Polynomial.X : Polynomial k) ^ 2 ≠ 0 := pow_ne_zero 2 Polynomial.X_ne_zero
  rw [sq] at hne
  simp [evP, coverPoly, x0, x2] at h0

private lemma hypToP3_comp_toSpec {R : Type u} [CommRing R] {d : ℕ} {F : P4 R}
    (hF : F.IsHomogeneous d) :
    hypToP3 hF ≫ projectiveThreeSpaceToSpec R = hypToSpec hF := by
  let _ := MvPolynomial.gradedAlgebra (σ := Fin 4) (R := R)
  let _ := quotGradedAlgebra hF
  have hloc : ∀ i : Fin 4,
      (Proj.basicOpen (quotSub F) (Ideal.Quotient.mk _ (X i))).ι ≫
        (hypToP3 hF ≫ projectiveThreeSpaceToSpec R) =
      (Proj.basicOpen (quotSub F) (Ideal.Quotient.mk _ (X i))).ι ≫ hypToSpec hF := by
    intro i
    let hmk := irrelevant_le_map (mkGradedHom hF) fun _ _ hy => by
      rcases hy with ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
    let U : (projectiveThreeSpace R).Opens := (standardChart R i).1
    let V : (hypScheme hF).Opens := Proj.basicOpen (quotSub F) (Ideal.Quotient.mk _ (X i))
    have hpre : hypToP3 hF ⁻¹ᵁ U = V := Proj.map_preimage_basicOpen (mkGradedHom hF) hmk (X i)
    have hl : V.ι ≫ (hypToP3 hF ≫ projectiveThreeSpaceToSpec R) =
        ((hypScheme hF).isoOfEq hpre).inv ≫ (hypToP3 hF ∣_ U) ≫
          U.ι ≫ projectiveThreeSpaceToSpec R := by
      simp only [← Category.assoc]
      rw [Category.assoc ((hypScheme hF).isoOfEq hpre).inv, morphismRestrict_ι,
        ← Category.assoc ((hypScheme hF).isoOfEq hpre).inv, Scheme.isoOfEq_inv,
        Scheme.homOfLE_ι]
    change V.ι ≫ (hypToP3 hF ≫ projectiveThreeSpaceToSpec R) = V.ι ≫ hypToSpec hF
    rw [hl]
    have hres := basicOpenIsoSpec_comp_projMap (mkGradedHom hF) hmk (X i)
      (isHomogeneous_X R i) Nat.one_pos
    have hU : U.ι ≫ projectiveThreeSpaceToSpec R =
        (Proj.basicOpenIsoSpec (polyGrading R) (X i) (isHomogeneous_X R i) Nat.one_pos).hom ≫
          Spec.map (CommRingCat.ofHom
            ((HomogeneousLocalization.fromZeroRingHom (polyGrading R)
              (Submonoid.powers (X i))).comp (algebraMap R (polyGrading R 0)))) := by
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (basicOpen_comp_toSpecZero (polyGrading R) (X i)
          (isHomogeneous_X R i) Nat.one_pos)).trans
          ((Category.assoc _ _ _).trans (congrArg _ (Spec.map_comp _ _).symm)))
    have hV : V.ι ≫ hypToSpec hF =
        (Proj.basicOpenIsoSpec (quotSub F) ((mkGradedHom hF) (X i))
          ((mkGradedHom hF).map_mem (isHomogeneous_X R i)) Nat.one_pos).hom ≫
          Spec.map (CommRingCat.ofHom
            ((HomogeneousLocalization.fromZeroRingHom (quotSub F)
              (Submonoid.powers ((mkGradedHom hF) (X i)))).comp
              (algebraMap R (quotSub F 0)))) := by
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (basicOpen_comp_toSpecZero (quotSub F) ((mkGradedHom hF) (X i))
          ((mkGradedHom hF).map_mem (show X i ∈ polyGrading R 1 from isHomogeneous_X R i))
          Nat.one_pos)).trans
          ((Category.assoc _ _ _).trans (congrArg _ (Spec.map_comp _ _).symm)))
    have hres' : hypToP3 hF ∣_ U = _ := hres
    rw [hres', hU, hV]
    have hcancel' : ∀ {A B C D E F1 : Scheme.{u}} (e1 : A ≅ B) (f1 : B ⟶ C) (f2 : C ⟶ D)
        (e2 : E ≅ D) (f3 : D ⟶ F1),
        e1.inv ≫ (e1.hom ≫ f1 ≫ f2 ≫ e2.inv) ≫ e2.hom ≫ f3 = f1 ≫ (f2 ≫ f3) := by
      intros; simp only [Category.assoc, Iso.inv_hom_id_assoc]
    have hassoc := (hcancel' ((hypScheme hF).isoOfEq hpre)
      (Proj.basicOpenIsoSpec (quotSub F) ((mkGradedHom hF) (X i))
        ((mkGradedHom hF).map_mem (show X i ∈ polyGrading R 1 from isHomogeneous_X R i))
        Nat.one_pos).hom
      (Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map (mkGradedHom hF) (X i))))
      (Proj.basicOpenIsoSpec (polyGrading R) (X i) (isHomogeneous_X R i) Nat.one_pos)
      (Spec.map (CommRingCat.ofHom
        ((HomogeneousLocalization.fromZeroRingHom (polyGrading R)
          (Submonoid.powers (X i))).comp (algebraMap R (polyGrading R 0)))))).trans
      (congrArg _ (Spec.map_comp _ _).symm)
    refine hassoc.trans (congrArg _ (congrArg Spec.map ?_))
    apply CommRingCat.hom_ext; apply RingHom.ext; intro r
    have h1 := congrArg (· r) (quotAwayRingEquiv_algebraMap hF i)
    apply (quotAwayRingEquiv hF i).injective
    have hr0 : (algebraMap R (polyGrading R 0) r).1 = C r := by
      rw [Algebra.algebraMap_eq_smul_one, SetLike.val_smul]
      change r • (1 : P4 R) = C r; rw [Algebra.smul_def, mul_one, algebraMap_eq]

    change (quotAwayRingEquiv hF i)
        (HomogeneousLocalization.Away.map (mkGradedHom hF) (X i)
          (HomogeneousLocalization.fromZeroRingHom (polyGrading R) _
            (algebraMap R (polyGrading R 0) r))) =
      (quotAwayRingEquiv hF i)
        (HomogeneousLocalization.fromZeroRingHom (quotSub F) _
          (algebraMap R (quotSub F 0) r))
    have h2 := congrArg (· (HomogeneousLocalization.fromZeroRingHom (polyGrading R)
      (Submonoid.powers (X i)) (algebraMap R (polyGrading R 0) r)))
      (quotAwayRingEquiv_mkGraded hF i)
    change (quotAwayRingEquiv hF i)
        (HomogeneousLocalization.Away.map (mkGradedHom hF) (X i)
          ((HomogeneousLocalization.fromZeroRingHom (polyGrading R) (Submonoid.powers (X i)))
            (algebraMap R (polyGrading R 0) r))) = _ at h2
    change (quotAwayRingEquiv hF i)
        ((HomogeneousLocalization.fromZeroRingHom (quotSub F)
          (Submonoid.powers ((mkGradedHom hF) (X i))))
          (algebraMap R (quotSub F 0) r)) = _ at h1
    refine h2.trans (Eq.trans ?_ h1.symm)
    change Ideal.Quotient.mk _ (dehomEval R i (algebraMap R (polyGrading R 0) r).1) =
      Ideal.Quotient.mk _ (C r)
    rw [hr0, dehomEval, aeval_C, algebraMap_eq]
  exact Scheme.Cover.hom_ext
    ((hypScheme hF).openCoverOfIsOpenCover _ (hyp_stdChart_iSup hF)) _ _ hloc

private lemma ringHom_stdSmooth_respects_left_iso {n : ℕ} {R R' S : Type u}
    [CommRing R] [CommRing R'] [CommRing S] (e : R' ≃+* R) (φ : R →+* S)
    (h : RingHom.IsStandardSmoothOfRelativeDimension n φ) :
    RingHom.IsStandardSmoothOfRelativeDimension n (φ.comp e.toRingHom) := by
  let _ : Algebra R S := φ.toAlgebra
  let _ : Algebra R' S := (φ.comp e.toRingHom).toAlgebra
  rcases h with ⟨ι, σ, hι, hσ, ⟨P, hdim⟩⟩
  have _ := hι; have _ := hσ
  let pE : MvPolynomial ι R' ≃+* MvPolynomial ι R := MvPolynomial.mapEquiv ι e
  let val' : ι → S := P.val
  have haev : ∀ q : MvPolynomial ι R',
      (aeval (R := R') val') q = (aeval (R := R) P.val) (pE q) := fun q => by
    induction q using MvPolynomial.induction_on with
    | C r' =>
      simp only [aeval_C, pE, mapEquiv_apply, map_C]
      exact rfl
    | add a b ha hb => simp only [map_add, ha, hb]
    | mul_X a j ha => simp only [map_mul, ha, pE, mapEquiv_apply, map_X, aeval_X, val']
  have hsurj' : Function.Surjective (aeval (R := R') val') := fun s => by
    rcases P.aeval_val_surjective s with ⟨q, rfl⟩
    exact ⟨pE.symm q, by rw [haev, pE.apply_symm_apply]⟩
  let G' : Algebra.Generators R' S ι := Algebra.Generators.ofSurjective val' hsurj'
  let rel' : σ → MvPolynomial ι R' := fun j => pE.symm (P.relation j)
  have hker' : Ideal.span (Set.range rel') = RingHom.ker (aeval (R := R') G'.val).toRingHom := by
    apply le_antisymm
    · rw [Ideal.span_le]; rintro _ ⟨j, rfl⟩
      change aeval (R := R') val' (pE.symm (P.relation j)) = 0
      rw [haev, pE.apply_symm_apply]
      have hmem : P.relation j ∈ Ideal.span (Set.range P.relation) := Ideal.subset_span ⟨j, rfl⟩
      rw [P.span_range_relation_eq_ker] at hmem
      exact (Algebra.Generators.algebraMap_apply P.toGenerators (P.relation j)).symm.trans (RingHom.mem_ker.mp hmem)
    · intro q hq
      have hmem : pE q ∈ Ideal.span (Set.range P.relation) := by
        rw [P.span_range_relation_eq_ker]
        have hq' : aeval (R := R') val' q = 0 := hq
        rw [haev] at hq'
        exact RingHom.mem_ker.mpr ((Algebra.Generators.algebraMap_apply P.toGenerators (pE q)).trans hq')
      have himg : q ∈ Ideal.map pE.symm.toRingHom (Ideal.span (Set.range P.relation)) := by
        simpa using Ideal.mem_map_of_mem pE.symm.toRingHom hmem
      rw [Ideal.map_span] at himg
      refine Ideal.span_mono ?_ himg
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩; exact ⟨j, rfl⟩
  have hpderiv : ∀ (a : ι) (q : MvPolynomial ι R'),
      pE (pderiv a q) = pderiv a (pE q) := fun a q => by
    induction q using MvPolynomial.induction_on with
    | C r' => simp [pE]
    | add x y hx hy => simp [map_add, hx, hy]
    | mul_X x b hx =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hx,
        map_mul pE, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      have hxb : pE (X b) = X b := map_X e.toRingHom b
      have hdx : pE (pderiv a (X b)) = pderiv a (X b) := by
        classical
        simp only [pderiv_X, Pi.single_apply]
        split_ifs
        · exact map_one pE
        · exact map_zero pE
      rw [hxb, hdx]
  let preP' : Algebra.PreSubmersivePresentation R' S ι σ :=
    { toGenerators := G', relation := rel', span_range_relation_eq_ker := hker',
      map := P.map, map_inj := P.map_inj }
  have hjac : preP'.jacobian = P.jacobian := by
    classical
    let _ : Fintype σ := Fintype.ofFinite σ
    rw [preP'.jacobian_eq_jacobiMatrix_det, P.jacobian_eq_jacobiMatrix_det]
    have hl : (algebraMap preP'.Ring S) preP'.jacobiMatrix.det =
        aeval (R := R') val' preP'.jacobiMatrix.det := Algebra.Generators.algebraMap_apply _ _
    have hr : (algebraMap P.Ring S) P.jacobiMatrix.det =
        aeval (R := R) P.val P.jacobiMatrix.det := Algebra.Generators.algebraMap_apply _ _
    rw [hl, hr]
    rw [haev]
    change aeval P.val (pE.toRingHom preP'.jacobiMatrix.det) = _
    rw [RingHom.map_det pE.toRingHom]
    congr 2; apply Matrix.ext; intro a b
    have hcell : ∀ (R₀ : Type u) [CommRing R₀] [Algebra R₀ S]
        (Q : Algebra.PreSubmersivePresentation R₀ S ι σ),
        Q.jacobiMatrix a b = pderiv (Q.map a) (Q.relation b) := fun _ _ _ Q => by
      simp [Algebra.PreSubmersivePresentation.jacobiMatrix,
        Algebra.PreSubmersivePresentation.differential, Pi.single_apply]
      rw [Finset.sum_eq_single b (fun c _ hcb => by rw [if_neg hcb]; rfl)
        (fun hb => absurd (Finset.mem_univ b) hb), if_pos rfl]
    change pE (preP'.jacobiMatrix a b) = P.jacobiMatrix a b
    rw [hcell R' preP', hcell R P.toPreSubmersivePresentation, hpderiv]
    dsimp only [preP', rel']; rw [pE.apply_symm_apply]
  let P' : Algebra.SubmersivePresentation R' S ι σ :=
    { toPreSubmersivePresentation := preP', jacobian_isUnit := hjac ▸ P.jacobian_isUnit }
  exact P'.isStandardSmoothOfRelativeDimension hdim

private lemma quartic_isSmoothProjectiveHypersurface (k : Type u) [Field k] [CharZero k] :
    IsSmoothProjectiveHypersurface (hypToP3 (isHomog_quarticF k)) := by
  let _ := MvPolynomial.gradedAlgebra (σ := Fin 4) (R := k)
  let F0 : P4 k := quarticF k
  let hF0 : F0.IsHomogeneous 4 := isHomog_quarticF k
  let _ := quotGradedAlgebra hF0
  let j := hypToP3 hF0
  let hmk := irrelevant_le_map (mkGradedHom hF0) fun _ _ hy => by
    rcases hy with ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
  -- 1. IsClosedImmersion j
  have hclosed : IsClosedImmersion j := by
    rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsClosedImmersion) (fun i : Fin 4 => (standardChart k i).1)
      (p3_stdChart_iSup k)]
    intro i
    have hres : j ∣_ (standardChart k i).1 = _ :=
      basicOpenIsoSpec_comp_projMap (mkGradedHom hF0) hmk (X i)
        (isHomogeneous_X k i) Nat.one_pos
    rw [hres]
    have hfac : Spec.map (CommRingCat.ofHom
        (HomogeneousLocalization.Away.map (mkGradedHom hF0) (X i))) =
        Spec.map (quotAwayRingEquiv hF0 i).symm.toCommRingCatIso.hom ≫
          Spec.map (CommRingCat.ofHom
            (Ideal.Quotient.mk (Ideal.span ({dehomEval k i F0} : Set (P3 k))))) ≫
          Spec.map (polyAwayRingEquiv k i).toCommRingCatIso.hom := by
      simp only [← Spec.map_comp]
      congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro z
      have h := congrArg (fun φ => (quotAwayRingEquiv hF0 i).symm (φ z))
        (quotAwayRingEquiv_mkGraded hF0 i)
      change HomogeneousLocalization.Away.map (mkGradedHom hF0) (X i) z =
        (quotAwayRingEquiv hF0 i).symm
          (Ideal.Quotient.mk _ (polyAwayRingEquiv k i z))
      exact ((quotAwayRingEquiv hF0 i).symm_apply_apply _).symm.trans h
    rw [hfac]
    have hci : IsClosedImmersion (Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.mk (Ideal.span ({dehomEval k i F0} : Set (P3 k)))))) :=
      IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
    have hci1 : IsClosedImmersion
        (Spec.map (CommRingCat.ofHom
          (Ideal.Quotient.mk (Ideal.span ({dehomEval k i F0} : Set (P3 k))))) ≫
          Spec.map (polyAwayRingEquiv k i).toCommRingCatIso.hom ≫
          (Proj.basicOpenIsoSpec (polyGrading k) (X i) (isHomogeneous_X k i) Nat.one_pos).inv) := by
      rw [← Category.assoc, MorphismProperty.cancel_right_of_respectsIso @IsClosedImmersion,
        MorphismProperty.cancel_right_of_respectsIso @IsClosedImmersion]
      exact hci
    have hci_left : ∀ {A B C : Scheme.{u}} (e : A ≅ B) {g : B ⟶ C},
        IsClosedImmersion g → IsClosedImmersion (e.hom ≫ g) := by
      intro A B C e g hg
      exact (MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion e.hom g).mpr hg
    refine hci_left ((Proj (quotSub F0)).isoOfEq _)
      (hci_left (Proj.basicOpenIsoSpec (quotSub F0) ((mkGradedHom hF0) (X i))
        ((mkGradedHom hF0).map_mem (show X i ∈ polyGrading k 1 from isHomogeneous_X k i))
        Nat.one_pos) ?_)
    have hmid : (Spec.map (quotAwayRingEquiv hF0 i).symm.toCommRingCatIso.hom ≫
        Spec.map (CommRingCat.ofHom
          (Ideal.Quotient.mk (Ideal.span ({dehomEval k i F0} : Set (P3 k))))) ≫
        Spec.map (polyAwayRingEquiv k i).toCommRingCatIso.hom) ≫
        (Proj.basicOpenIsoSpec (polyGrading k) (X i) (isHomogeneous_X k i) Nat.one_pos).inv =
        (Scheme.Spec.mapIso (quotAwayRingEquiv hF0 i).symm.toCommRingCatIso.op).hom ≫
        (Spec.map (CommRingCat.ofHom
          (Ideal.Quotient.mk (Ideal.span ({dehomEval k i F0} : Set (P3 k))))) ≫
          Spec.map (polyAwayRingEquiv k i).toCommRingCatIso.hom ≫
          (Proj.basicOpenIsoSpec (polyGrading k) (X i) (isHomogeneous_X k i) Nat.one_pos).inv) := by
      simp only [Category.assoc]; rfl
    exact hmid.symm ▸ hci_left _ hci1
  -- 2. Nonempty X
  have hne : Nonempty (hypScheme hF0) :=
    let ⟨pt⟩ := quartic_basicOpen0_nonempty k; ⟨pt.1⟩
  -- 3. SmoothOfRelativeDimension 2 (j ≫ projectiveThreeSpaceToSpec k)
  have hsmooth : SmoothOfRelativeDimension 2 (j ≫ projectiveThreeSpaceToSpec k) := by
    rw [hypToP3_comp_toSpec hF0]
    refine ⟨fun x => ?_⟩
    have hxtop : x ∈ (⨆ i : Fin 4, hypOpen hF0 (X i)) := by
      rw [hyp_stdChart_iSup hF0]; trivial
    rcases TopologicalSpace.Opens.mem_iSup.mp hxtop with ⟨i, hxi⟩
    let Ui : (hypScheme hF0).Opens := hypOpen hF0 (X i)
    have hxich : (Ideal.Quotient.mk _ (X i) : Q4 F0) ∈ quotSub F0 1 :=
      ⟨X i, isHomogeneous_X k i, rfl⟩
    have hUi_aff : IsAffineOpen Ui := by
      change IsAffine Ui.toScheme
      exact @IsAffine.of_isIso _ _
        (Proj.basicOpenIsoSpec (quotSub F0) _ hxich Nat.one_pos).hom
        (Iso.isIso_hom _) inferInstance
    let fi : P3 k := dehomEval k i F0
    let Si := P3 k ⧸ Ideal.span ({fi} : Set (P3 k))
    let ei : Si ≃+* Γ(hypScheme hF0, Ui) :=
      (quotAwayRingEquiv hF0 i).symm.trans
        (awaySectionEquiv (quotSub F0) _ hxich Nat.one_pos)
    let dm : Fin 3 → Γ(hypScheme hF0, Ui) := fun m => ei (Ideal.Quotient.mk _ (pderiv m fi))
    rcases quartic_chart_bezout (k := k) i with ⟨cF, c0, c1, c2, hbez⟩
    have h1_dm : ei (Ideal.Quotient.mk _ c0) * dm 0 + ei (Ideal.Quotient.mk _ c1) * dm 1 +
        ei (Ideal.Quotient.mk _ c2) * dm 2 = 1 := by
      dsimp only [dm]
      rw [← ei.map_mul, ← ei.map_mul, ← ei.map_mul, ← ei.map_add, ← ei.map_add, ← ei.map_one]
      congr 1
      let mkSi := Ideal.Quotient.mk (Ideal.span ({fi} : Set (P3 k)))
      change mkSi c0 * mkSi (pderiv 0 fi) + mkSi c1 * mkSi (pderiv 1 fi) +
        mkSi c2 * mkSi (pderiv 2 fi) = mkSi 1
      simp only [← map_mul, ← map_add]
      rw [Ideal.Quotient.eq]
      refine Ideal.mem_span_singleton.mpr ⟨-cF, ?_⟩
      dsimp only [fi, F0, quarticF, x0, x1, x2, x3]
      linear_combination hbez
    have hxm_ex : ∃ m : Fin 3, x ∈ (hypScheme hF0).basicOpen (dm m) := by
      by_contra hall
      have hmem : ∀ m : Fin 3,
          (hypScheme hF0).presheaf.germ Ui x hxi (dm m) ∈
            IsLocalRing.maximalIdeal ((hypScheme hF0).presheaf.stalk x) := fun m => by
        have hnm : x ∉ (hypScheme hF0).basicOpen (dm m) := fun h => hall ⟨m, h⟩
        exact not_not.mp fun hnu =>
          hnm (((hypScheme hF0).mem_basicOpen (dm m) x hxi).mpr
            (IsLocalRing.notMem_maximalIdeal.mp hnu))
      let M := IsLocalRing.maximalIdeal ((hypScheme hF0).presheaf.stalk x)
      let grm := ((hypScheme hF0).presheaf.germ Ui x hxi).hom
      have h1M : (1 : (hypScheme hF0).presheaf.stalk x) ∈ M := by
        rw [← map_one grm, ← h1_dm, map_add, map_add, map_mul, map_mul, map_mul]
        exact M.add_mem (M.add_mem (M.mul_mem_left _ (hmem 0)) (M.mul_mem_left _ (hmem 1)))
          (M.mul_mem_left _ (hmem 2))
      exact Ideal.IsPrime.ne_top' (Ideal.eq_top_of_isUnit_mem M h1M isUnit_one)
    rcases hxm_ex with ⟨m, hxm⟩
    let V : (hypScheme hF0).Opens := (hypScheme hF0).basicOpen (dm m)
    have hVle : V ≤ Ui := (hypScheme hF0).basicOpen_le (dm m)
    have hV_aff : IsAffineOpen V := hUi_aff.basicOpen (dm m)
    refine ⟨⊤, isAffineOpen_top (Spec (.of k)), V, hV_aff, hxm, le_top, ?_⟩
    have hloc1 : IsLocalization.Away (dm m) Γ(hypScheme hF0, V) :=
      hUi_aff.isLocalization_basicOpen (dm m)
    let resV : Γ(hypScheme hF0, Ui) →+* Γ(hypScheme hF0, V) :=
      ((hypScheme hF0).presheaf.map (homOfLE hVle).op).hom
    let ψ : Si →+* Γ(hypScheme hF0, V) := resV.comp ei.toRingHom
    let algk : k →+* Γ(hypScheme hF0, V) := ψ.comp (algebraMap k Si)
    have halg_eq : ((hypToSpec hF0).appLE ⊤ V le_top).hom =
        algk.comp (Scheme.ΓSpecIso (.of k)).hom.hom := by
      have hUi_spec : Ui.ι ≫ hypToSpec hF0 =
          (Proj.basicOpenIsoSpec (quotSub F0) _ hxich Nat.one_pos).hom ≫
            Spec.map (CommRingCat.ofHom
              ((HomogeneousLocalization.fromZeroRingHom (quotSub F0) _).comp
                (algebraMap k (quotSub F0 0)))) := by
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) (basicOpen_comp_toSpecZero (quotSub F0) _ hxich Nat.one_pos)).trans
            ((Category.assoc _ _ _).trans
              (congrArg _ (Spec.map_comp _ _).symm)))
      have hUi_app : ((hypToSpec hF0).appTop ≫
          (hypScheme hF0).presheaf.map (homOfLE (le_top : Ui ≤ ⊤)).op) =
          (Scheme.ΓSpecIso (.of k)).hom ≫
            CommRingCat.ofHom (ei.toRingHom.comp (algebraMap k Si)) := by
        have ht := congrArg (fun g => g.appTop ≫ Ui.topIso.hom) hUi_spec
        simp only [Scheme.Hom.comp_appTop, Category.assoc] at ht
        have hlhs : ((hypToSpec hF0).appTop ≫ Ui.ι.appTop ≫ Ui.topIso.hom) =
            (hypToSpec hF0).appTop ≫
              (hypScheme hF0).presheaf.map (homOfLE (le_top : Ui ≤ ⊤)).op := by
          refine congrArg ((hypToSpec hF0).appTop ≫ ·) ?_
          rw [Scheme.Opens.topIso_hom, Scheme.Opens.ι_appTop]
          exact ((hypScheme hF0).presheaf.map_comp _ _).symm
        rw [hlhs] at ht
        rw [ht]
        have hgn := Scheme.ΓSpecIso_naturality
          (CommRingCat.ofHom ((HomogeneousLocalization.fromZeroRingHom (quotSub F0)
            (Submonoid.powers (Ideal.Quotient.mk _ (X i)))).comp
              (algebraMap k (quotSub F0 0))))
        rw [← Iso.eq_comp_inv] at hgn
        have hgn' : (Spec.map (CommRingCat.ofHom
            ((HomogeneousLocalization.fromZeroRingHom (quotSub F0)
              (Submonoid.powers (Ideal.Quotient.mk _ (X i)))).comp
                (algebraMap k (quotSub F0 0))))).appTop = _ := hgn
        have hass3 : ∀ {C1 C2 C3 C4 C5 C6 : CommRingCat.{u}}
            (a : C1 ⟶ C2) (b : C2 ⟶ C3) (c : C3 ⟶ C4) (d : C4 ⟶ C5) (e : C5 ⟶ C6),
            (((a ≫ b) ≫ c) ≫ d) ≫ e = a ≫ b ≫ c ≫ d ≫ e := by
          intros; simp only [Category.assoc]
        rw [hgn']
        refine (hass3 _ _ _ _ _).trans (congrArg ((Scheme.ΓSpecIso (.of k)).hom ≫ ·) ?_)
        have haw : (Scheme.ΓSpecIso _).inv ≫
            ((Proj.basicOpenIsoSpec (quotSub F0) _ hxich Nat.one_pos).hom.appTop ≫
              Ui.topIso.hom) = Proj.awayToSection (quotSub F0) _ := by
          rw [← awaySectionIso_hom (quotSub F0) _ hxich Nat.one_pos]; rfl
        refine (congrArg (_ ≫ ·) haw).trans ?_
        apply CommRingCat.hom_ext; apply RingHom.ext; intro r
        change Proj.awayToSection (quotSub F0) (Ideal.Quotient.mk _ (X i))
            (HomogeneousLocalization.fromZeroRingHom (quotSub F0) _
              (algebraMap k (quotSub F0 0) r)) =
          awaySectionEquiv (quotSub F0) (Ideal.Quotient.mk _ (X i)) hxich Nat.one_pos
            ((quotAwayRingEquiv hF0 i).symm (algebraMap k Si r))
        rw [awaySectionEquiv_apply]
        congr 1
        have hqa := congrArg (fun ψ => (quotAwayRingEquiv hF0 i).symm (ψ r))
          (quotAwayRingEquiv_algebraMap hF0 i)
        exact ((quotAwayRingEquiv hF0 i).symm_apply_apply _).symm.trans hqa
      have hV_app : (hypToSpec hF0).appLE ⊤ V le_top =
          ((hypToSpec hF0).appTop ≫
            (hypScheme hF0).presheaf.map (homOfLE (le_top : Ui ≤ ⊤)).op) ≫
            (hypScheme hF0).presheaf.map (homOfLE hVle).op := by
        rw [Category.assoc, ← Functor.map_comp]
        rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
        exact (Scheme.Hom.appLE_map _ _ _).symm
      rw [hV_app, hUi_app, Category.assoc]; rfl
    rw [halg_eq]
    refine ringHom_stdSmooth_respects_left_iso
      (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv algk ?_
    let _ : Algebra k Γ(hypScheme hF0, V) := algk.toAlgebra
    let φalg : Si →ₐ[k] Γ(hypScheme hF0, V) :=
      { toRingHom := ψ, commutes' := fun _ => rfl }
    have hloc2 : let _ := φalg.toRingHom.toAlgebra
        IsLocalization.Away (Ideal.Quotient.mk (Ideal.span ({fi} : Set (P3 k))) (pderiv m fi))
          Γ(hypScheme hF0, V) := by
      let _ := φalg.toRingHom.toAlgebra
      exact
        { map_units := fun y => by
            rcases y with ⟨yv, n, hn⟩
            change IsUnit (ψ yv)
            rw [← hn, map_pow]
            exact (IsLocalization.map_units (M := Submonoid.powers (dm m))
              Γ(hypScheme hF0, V) ⟨dm m, 1, pow_one _⟩).pow n
          surj := fun z => by
            rcases IsLocalization.surj (Submonoid.powers (dm m)) z with ⟨⟨s, _, n, rfl⟩, hsn⟩
            refine ⟨⟨ei.symm s, _, n, rfl⟩, ?_⟩
            change z * ψ (Ideal.Quotient.mk _ (pderiv m fi) ^ n) = ψ (ei.symm s)
            rw [map_pow]
            change z * resV (dm m ^ n) = resV s at hsn
            rw [map_pow, show s = ei (ei.symm s) from (ei.apply_symm_apply s).symm] at hsn
            exact hsn
          exists_of_eq := fun {a b} hab => by
            have hab' : resV (ei a) = resV (ei b) := hab
            rcases IsLocalization.exists_of_eq (M := Submonoid.powers (dm m)) hab' with
              ⟨⟨_, n, rfl⟩, hcn⟩
            refine ⟨⟨_, n, rfl⟩, ei.injective ?_⟩
            simpa only [map_mul, map_pow] using hcn }
    exact hypersurface_away_pderiv_stdSmooth fi m Γ(hypScheme hF0, V) φalg hloc2
  -- 4. Equation ideal on all 4 standard charts
  refine ⟨hclosed, hne, hsmooth, 4, F0, hF0, by omega, quarticF_ne_zero k, fun i => ?_⟩
  have _ : IsClosedImmersion j := hclosed
  rw [Scheme.Hom.ker_apply j (standardChart k i)]
  let eP3 : HomogeneousLocalization.Away (polyGrading k) (X i) ≃+*
      Γ(projectiveThreeSpace k, (standardChart k i).1) :=
    awaySectionEquiv (polyGrading k) (X i) (isHomogeneous_X k i) Nat.one_pos
  have hceq : chartEquation i 4 F0 hF0 = eP3 (dehomogAway i 4 F0 hF0) := by
    change ((awaySectionIso (polyGrading k) (X i) (isHomogeneous_X k i) Nat.one_pos).hom)
      (dehomogAway i 4 F0 hF0) = _
    rfl
  have hdeh : (polyAwayRingEquiv k i).symm (dehomEval k i F0) = dehomogAway i 4 F0 hF0 := by
    change p3ToPolyAway k i (dehomEval k i F0) = dehomogAway i 4 F0 hF0
    rw [homog_rehomog i hF0]
    apply HomogeneousLocalization.val_injective; rfl
  ext s
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, hceq]
  let z := eP3.symm s
  have hsz : s = eP3 z := (eP3.apply_symm_apply s).symm
  rw [hsz]
  have happ : j.app (standardChart k i).1 (eP3 z) =
      (hypScheme hF0).presheaf.map
        (homOfLE (le_of_eq (Proj.map_preimage_basicOpen (mkGradedHom hF0) hmk (X i)))).op
        ((Proj.awayToSection (quotSub F0) ((mkGradedHom hF0) (X i)))
          (HomogeneousLocalization.Away.map (mkGradedHom hF0) (X i) z)) := by
    rw [show eP3 z = Proj.awayToSection (polyGrading k) (X i) z from
      awaySectionEquiv_apply _ _ _ _ z]
    exact projMap_app_awayToSection (mkGradedHom hF0) hmk (X i) z
  have hiso_res : Function.Injective
      ((hypScheme hF0).presheaf.map
        (homOfLE (le_of_eq (Proj.map_preimage_basicOpen (mkGradedHom hF0) hmk (X i)))).op) := by
    intro a b hab
    have hinv := congrArg ((hypScheme hF0).presheaf.map
      (homOfLE (le_of_eq (Proj.map_preimage_basicOpen (mkGradedHom hF0) hmk (X i)).symm)).op) hab
    have hl := ymap_comp (Y := hypScheme hF0)
      (le_of_eq (Proj.map_preimage_basicOpen (mkGradedHom hF0) hmk (X i)).symm)
      (le_of_eq (Proj.map_preimage_basicOpen (mkGradedHom hF0) hmk (X i))) a
    have hr := ymap_comp (Y := hypScheme hF0)
      (le_of_eq (Proj.map_preimage_basicOpen (mkGradedHom hF0) hmk (X i)).symm)
      (le_of_eq (Proj.map_preimage_basicOpen (mkGradedHom hF0) hmk (X i))) b
    exact ((ymap_id le_rfl a).symm.trans (hl.symm.trans (hinv.trans hr))).trans (ymap_id le_rfl b)
  have hxich : ((mkGradedHom hF0) (X i)) ∈ quotSub F0 1 := ⟨X i, isHomogeneous_X k i, rfl⟩
  rw [happ]
  let rmap := ((hypScheme hF0).presheaf.map
    (homOfLE (le_of_eq (Proj.map_preimage_basicOpen (mkGradedHom hF0) hmk (X i)))).op).hom
  have hz_iff : rmap (Proj.awayToSection (quotSub F0) ((mkGradedHom hF0) (X i))
        (HomogeneousLocalization.Away.map (mkGradedHom hF0) (X i) z)) = 0 ↔
      Proj.awayToSection (quotSub F0) ((mkGradedHom hF0) (X i))
        (HomogeneousLocalization.Away.map (mkGradedHom hF0) (X i) z) = 0 :=
    ⟨fun h0 => hiso_res (h0.trans (RingHom.map_zero rmap).symm),
      fun h0 => (congrArg rmap h0).trans (RingHom.map_zero rmap)⟩
  change rmap _ = 0 ↔ _
  rw [hz_iff, ← awaySectionEquiv_apply (quotSub F0) _ hxich Nat.one_pos]
  rw [map_eq_zero_iff _ (awaySectionEquiv (quotSub F0) _ hxich Nat.one_pos).injective]
  have hz2 : HomogeneousLocalization.Away.map (mkGradedHom hF0) (X i) z = 0 ↔
      quotAwayRingEquiv hF0 i
        (HomogeneousLocalization.Away.map (mkGradedHom hF0) (X i) z) = 0 :=
    (map_eq_zero_iff _ (quotAwayRingEquiv hF0 i).injective).symm
  rw [hz2]
  have hq : quotAwayRingEquiv hF0 i
      (HomogeneousLocalization.Away.map (mkGradedHom hF0) (X i) z) =
      Ideal.Quotient.mk (Ideal.span ({dehomEval k i F0} : Set (P3 k)))
        (polyAwayRingEquiv k i z) :=
    congrArg (· z) (quotAwayRingEquiv_mkGraded hF0 i)
  rw [hq, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨q, hq'⟩
    refine ⟨eP3 ((polyAwayRingEquiv k i).symm q), ?_⟩
    rw [← map_mul, ← hdeh, ← map_mul, ← hq', RingEquiv.symm_apply_apply]
  · rintro ⟨t, ht⟩
    refine ⟨polyAwayRingEquiv k i (eP3.symm t), ?_⟩
    have ht' : z = dehomogAway i 4 F0 hF0 * eP3.symm t :=
      eP3.injective (ht.trans (by rw [map_mul, eP3.apply_symm_apply]))
    rw [ht', map_mul, ← hdeh, RingEquiv.apply_symm_apply]

/-! ### Part 2: `IsFirstOrderDeformation` for `X ↪ X' → Spec (k[ε]/(ε²))` -/

private lemma deformF_map_fst (k : Type u) [Field k] :
    MvPolynomial.map (TrivSqZeroExt.fstHom k k k).toRingHom (deformF k) = quarticF k := by
  have he : MvPolynomial.map (TrivSqZeroExt.fstHom k k k).toRingHom
      (C (DualNumber.eps : DualNumber k) : P4 (DualNumber k)) = 0 := by
    rw [map_C]; change C (0 : k) = 0; rw [map_zero]
  have hq : MvPolynomial.map (TrivSqZeroExt.fstHom k k k).toRingHom
      (quarticF (DualNumber k)) = quarticF k := by
    simp [quarticF, uPoly, vPoly, x0, x1, x2, x3]
  dsimp only [deformF]; rw [map_add, map_mul, hq, he, zero_mul, add_zero]

private lemma deformF_eq_mapI (k : Type u) [Field k] :
    deformF k = MvPolynomial.map (algebraMap k (DualNumber k)) (quarticF k) +
      C (DualNumber.eps : DualNumber k) *
        MvPolynomial.map (algebraMap k (DualNumber k)) (deformG k) := by
  simp [deformF, quarticF, deformG, uPoly, vPoly, x0, x1, x2, x3]

private lemma fstHom_surjective (k : Type u) [Field k] :
    Function.Surjective (TrivSqZeroExt.fstHom k k k).toRingHom :=
  fun r => ⟨algebraMap k (DualNumber k) r, rfl⟩

private lemma specialFiber_irr_le (k : Type u) [Field k] :
    letI := quotGradedAlgebra (isHomog_deformF k)
    letI := quotGradedAlgebra (isHomog_quarticF k)
    let φ := modGradedHom (TrivSqZeroExt.fstHom k k k).toRingHom
      (isHomog_deformF k) (isHomog_quarticF k) (deformF_map_fst k)
    HomogeneousIdeal.irrelevant (quotSub (quarticF k)) ≤
      HomogeneousIdeal.map φ (HomogeneousIdeal.irrelevant (quotSub (deformF k))) := by
  let _ := quotGradedAlgebra (isHomog_deformF k)
  let _ := quotGradedAlgebra (isHomog_quarticF k)
  refine irrelevant_le_map _ fun _ _ hy => ?_
  rcases hy with ⟨p, hp, rfl⟩
  refine ⟨Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap k (DualNumber k)) p),
    ⟨_, hp.map _, rfl⟩, ?_⟩
  change Ideal.Quotient.mk _ (MvPolynomial.map (TrivSqZeroExt.fstHom k k k).toRingHom
    (MvPolynomial.map (algebraMap k (DualNumber k)) p)) = _
  rw [MvPolynomial.map_map,
    show (TrivSqZeroExt.fstHom k k k).toRingHom.comp (algebraMap k (DualNumber k)) =
      RingHom.id k from RingHom.ext fun _ => rfl,
    MvPolynomial.map_id]; rfl

private noncomputable def specialFiberInclusion (k : Type u) [Field k] :
    hypScheme (isHomog_quarticF k) ⟶ hypScheme (isHomog_deformF k) :=
  letI := quotGradedAlgebra (isHomog_deformF k)
  letI := quotGradedAlgebra (isHomog_quarticF k)
  let φ := modGradedHom (TrivSqZeroExt.fstHom k k k).toRingHom
    (isHomog_deformF k) (isHomog_quarticF k) (deformF_map_fst k)
  Proj.map φ (specialFiber_irr_le k)

private lemma chart_commRing_isPushout (k : Type u) [Field k] (i : Fin 4) :
    let R := DualNumber k
    let S' := P3 R ⧸ Ideal.span ({dehomEval R i (deformF k)} : Set (P3 R))
    let S := P3 k ⧸ Ideal.span ({dehomEval k i (quarticF k)} : Set (P3 k))
    IsPushout
      (CommRingCat.ofHom (algebraMap R S'))
      (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom)
      (CommRingCat.ofHom (p3QuotMap (TrivSqZeroExt.fstHom k k k).toRingHom
        (deformF_map_fst k) i))
      (CommRingCat.ofHom (algebraMap k S)) := by
  intro R S' S
  let aug : R →+* k := (TrivSqZeroExt.fstHom k k k).toRingHom
  let qmap : S' →+* S := p3QuotMap aug (deformF_map_fst k) i
  have hcomm : CommRingCat.ofHom (algebraMap R S') ≫ CommRingCat.ofHom qmap =
      CommRingCat.ofHom aug ≫ CommRingCat.ofHom (algebraMap k S) := by
    apply CommRingCat.hom_ext; apply RingHom.ext; intro r
    change qmap (Ideal.Quotient.mk _ (C r)) = Ideal.Quotient.mk _ (C (aug r))
    change Ideal.Quotient.mk _ (MvPolynomial.map aug (C r)) = _
    rw [map_C]
  have hα_eps_of : ∀ coc : Limits.PushoutCocone
      (CommRingCat.ofHom (algebraMap R S')) (CommRingCat.ofHom aug),
      coc.inl.hom (Ideal.Quotient.mk _ (C (DualNumber.eps : R))) = 0 := fun coc => by
    have h := congrArg (fun g : CommRingCat.of R ⟶ coc.pt => g DualNumber.eps) coc.condition
    change coc.inl.hom (Ideal.Quotient.mk _ (C DualNumber.eps)) = coc.inr.hom 0 at h
    rwa [map_zero] at h
  have hkill : ∀ coc : Limits.PushoutCocone
      (CommRingCat.ofHom (algebraMap R S')) (CommRingCat.ofHom aug),
      ∀ p : P3 k, p ∈ Ideal.span ({dehomEval k i (quarticF k)} : Set (P3 k)) →
        coc.inl.hom (Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap k R) p)) = 0 := by
    intro coc p hp
    rw [Ideal.mem_span_singleton] at hp; rcases hp with ⟨q, rfl⟩
    rw [map_mul, map_mul, map_mul]
    suffices h0 : coc.inl.hom (Ideal.Quotient.mk _
        (MvPolynomial.map (algebraMap k R) (dehomEval k i (quarticF k)))) = 0 by
      rw [h0, zero_mul]
    have hf' : dehomEval R i (deformF k) =
        MvPolynomial.map (algebraMap k R) (dehomEval k i (quarticF k)) +
          C (DualNumber.eps : R) *
            MvPolynomial.map (algebraMap k R) (dehomEval k i (deformG k)) := by
      rw [deformF_eq_mapI, map_add, map_mul, dehomEval_map, dehomEval_map, dehomEval,
        aeval_C, algebraMap_eq]
    have hmk0 : (Ideal.Quotient.mk (Ideal.span ({dehomEval R i (deformF k)} : Set (P3 R)))
        (MvPolynomial.map (algebraMap k R) (dehomEval k i (quarticF k)) +
          C (DualNumber.eps : R) *
            MvPolynomial.map (algebraMap k R) (dehomEval k i (deformG k))) : S') = 0 := by
      rw [← hf']; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    have h := congrArg coc.inl.hom hmk0
    rw [map_zero, map_add, map_mul, map_add, map_mul, hα_eps_of coc, zero_mul, add_zero] at h
    exact h
  let descFn : ∀ coc : Limits.PushoutCocone
      (CommRingCat.ofHom (algebraMap R S')) (CommRingCat.ofHom aug), CommRingCat.of S ⟶ coc.pt :=
    fun coc => CommRingCat.ofHom (Ideal.Quotient.lift _
      (coc.inl.hom.comp ((Ideal.Quotient.mk _).comp (MvPolynomial.map (algebraMap k R))))
      (hkill coc))
  have hred : ∀ (coc : Limits.PushoutCocone
      (CommRingCat.ofHom (algebraMap R S')) (CommRingCat.ofHom aug)) (p : P3 R),
      (descFn coc).hom (qmap (Ideal.Quotient.mk _ p)) = coc.inl.hom (Ideal.Quotient.mk _ p) := by
    intro coc p
    change coc.inl.hom (Ideal.Quotient.mk _
      (MvPolynomial.map (algebraMap k R) (MvPolynomial.map aug p))) = _
    conv_rhs => rw [dualNumber_decomp_poly p]
    rw [map_add, map_mul, map_add, map_mul, hα_eps_of coc, zero_mul, add_zero]
  refine { w := hcomm, isColimit' := ⟨Limits.PushoutCocone.IsColimit.mk hcomm descFn
    (fun coc => ?_) (fun coc => ?_) (fun coc m hm1 _ => ?_)⟩ }
  · apply CommRingCat.hom_ext; apply RingHom.ext; intro s'
    rcases Ideal.Quotient.mk_surjective s' with ⟨p, rfl⟩
    exact hred coc p
  · apply CommRingCat.hom_ext; apply RingHom.ext; intro r
    change coc.inl.hom (Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap k R) (C r))) =
      coc.inr.hom r
    rw [map_C]
    exact congrArg (fun g : CommRingCat.of R ⟶ coc.pt => g (algebraMap k R r)) coc.condition
  · apply CommRingCat.hom_ext; apply RingHom.ext; intro s
    rcases p3QuotMap_surjective (fstHom_surjective k) (deformF_map_fst k) i s with ⟨s', rfl⟩
    rcases Ideal.Quotient.mk_surjective s' with ⟨p, rfl⟩
    have h1 : m.hom (qmap (Ideal.Quotient.mk _ p)) = coc.inl.hom (Ideal.Quotient.mk _ p) :=
      congrArg (fun g : CommRingCat.of S' ⟶ coc.pt => g (Ideal.Quotient.mk _ p)) hm1
    exact h1.trans (hred coc p).symm

private lemma spec_isPullback_of_isPushout {R A B C : CommRingCat.{u}}
    {f : R ⟶ A} {g : R ⟶ B} {h : A ⟶ C} {l : B ⟶ C}
    (hp : IsPushout f g h l) :
    IsPullback (Spec.map h) (Spec.map l) (Spec.map f) (Spec.map g) :=
  let _ : Limits.PreservesLimitsOfSize.{u, u} Scheme.Spec.{u} :=
    Adjunction.rightAdjoint_preservesLimits ΓSpec.adjunction.{u}
  Functor.map_isPullback Scheme.Spec hp.flip.op

private lemma isPullback_of_left_isos {A B C D A' B' : Scheme.{u}}
    {f : A ⟶ B} {g : A ⟶ C} {h : B ⟶ D} {l : C ⟶ D}
    (hp : IsPullback f g h l) (eA : A' ≅ A) (eB : B' ≅ B)
    {f' : A' ⟶ B'} {g' : A' ⟶ C} {h' : B' ⟶ D}
    (h1 : eA.hom ≫ f = f' ≫ eB.hom) (h2 : eA.hom ≫ g = g') (h3 : eB.hom ≫ h = h') :
    IsPullback f' g' h' l :=
  IsPullback.of_iso hp eA.symm eB.symm (Iso.refl C) (Iso.refl D)
    (by rw [Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, h1, Category.assoc,
      Iso.hom_inv_id, Category.comp_id])
    (by rw [Iso.symm_hom, Iso.refl_hom, Category.comp_id, Iso.eq_inv_comp, h2])
    (by rw [Iso.symm_hom, Iso.refl_hom, Category.comp_id, Iso.eq_inv_comp, h3])
    (by rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id])

private lemma isPullback_of_target_cover {ι_t : Type*} {X X' S S' : Scheme.{u}}
    (f : X ⟶ X') (p : X ⟶ S) (p' : X' ⟶ S') (g : S ⟶ S')
    (U' : ι_t → X'.Opens) (hU' : (⨆ i, U' i) = ⊤)
    (hchart : ∀ i, IsPullback (f ∣_ U' i) ((f ⁻¹ᵁ U' i).ι ≫ p) ((U' i).ι ≫ p') g) :
    IsPullback f p p' g := by
  have hsup_X : (⨆ i, f ⁻¹ᵁ U' i) = ⊤ := by
    apply top_unique; intro x _
    have hx : f.base x ∈ ⨆ i, U' i := hU'.symm ▸ trivial
    rcases TopologicalSpace.Opens.mem_iSup.mp hx with ⟨i, hi⟩
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩
  have hcomm : f ≫ p' = p ≫ g := by
    refine Scheme.Cover.hom_ext (X.openCoverOfIsOpenCover _ hsup_X) _ _ fun i => ?_
    change (f ⁻¹ᵁ U' i).ι ≫ f ≫ p' = (f ⁻¹ᵁ U' i).ι ≫ p ≫ g
    rw [← Category.assoc, ← morphismRestrict_ι, Category.assoc, (hchart i).w, Category.assoc]
  let P := Limits.pullback p' g
  let fst : P ⟶ X' := Limits.pullback.fst p' g
  let snd : P ⟶ S := Limits.pullback.snd p' g
  let ψ : X ⟶ P := Limits.pullback.lift f p hcomm
  suffices hψ : IsIso ψ by
    exact IsPullback.of_iso (IsPullback.of_hasPullback p' g)
      (asIso ψ).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by rw [Iso.symm_hom, Iso.refl_hom, Category.comp_id, asIso_inv, IsIso.eq_inv_comp]; exact Limits.pullback.lift_fst f p hcomm)
      (by rw [Iso.symm_hom, Iso.refl_hom, Category.comp_id, asIso_inv, IsIso.eq_inv_comp]; exact Limits.pullback.lift_snd f p hcomm)
      (by simp) (by simp)
  let W : ι_t → P.Opens := fun i => fst ⁻¹ᵁ U' i
  have hsupW : (⨆ i, W i) = ⊤ := by
    apply top_unique; intro q _
    have hq : fst.base q ∈ ⨆ i, U' i := hU'.symm ▸ trivial
    rcases TopologicalSpace.Opens.mem_iSup.mp hq with ⟨i, hi⟩
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩
  change MorphismProperty.isomorphisms Scheme ψ
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme) W hsupW]
  intro i
  change IsIso (ψ ∣_ W i)
  have hpbW : IsPullback (fst ∣_ U' i) ((W i).ι ≫ snd) ((U' i).ι ≫ p') g :=
    (isPullback_morphismRestrict fst (U' i)).paste_vert (IsPullback.of_hasPullback p' g)
  have hpreψ : ψ ⁻¹ᵁ W i = f ⁻¹ᵁ U' i := by
    ext x; change (ψ ≫ fst).base x ∈ U' i ↔ f.base x ∈ U' i
    rw [Limits.pullback.lift_fst]
  let e_pre : (ψ ⁻¹ᵁ W i).toScheme ≅ (f ⁻¹ᵁ U' i).toScheme := X.isoOfEq hpreψ
  let limX := (hchart i).isLimit
  let limW := hpbW.isLimit
  let inv_i : (W i).toScheme ⟶ (f ⁻¹ᵁ U' i).toScheme :=
    Limits.PullbackCone.IsLimit.lift limX (fst ∣_ U' i) ((W i).ι ≫ snd) hpbW.w
  have hf1 : (ψ ∣_ W i) ≫ (fst ∣_ U' i) = e_pre.hom ≫ (f ∣_ U' i) := by
    rw [← cancel_mono (U' i).ι, Category.assoc, Category.assoc, morphismRestrict_ι,
      morphismRestrict_ι, ← Category.assoc, morphismRestrict_ι, Category.assoc,
      Limits.pullback.lift_fst]
    simp [e_pre]
  have hf2 : (ψ ∣_ W i) ≫ (W i).ι ≫ snd = e_pre.hom ≫ (f ⁻¹ᵁ U' i).ι ≫ p := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, Limits.pullback.lift_snd]
    simp [e_pre]
  have hinv1 : inv_i ≫ (f ∣_ U' i) = fst ∣_ U' i :=
    Limits.PullbackCone.IsLimit.lift_fst limX _ _ _
  have hinv2 : inv_i ≫ (f ⁻¹ᵁ U' i).ι ≫ p = (W i).ι ≫ snd :=
    Limits.PullbackCone.IsLimit.lift_snd limX _ _ _
  refine ⟨⟨inv_i ≫ e_pre.inv, ?_, ?_⟩⟩
  · rw [← cancel_mono e_pre.hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, Category.id_comp]
    apply Limits.PullbackCone.IsLimit.hom_ext limX
    · change (ψ ∣_ W i ≫ inv_i) ≫ (f ∣_ U' i) = e_pre.hom ≫ (f ∣_ U' i)
      rw [Category.assoc, hinv1, hf1]
    · change (ψ ∣_ W i ≫ inv_i) ≫ (f ⁻¹ᵁ U' i).ι ≫ p = e_pre.hom ≫ (f ⁻¹ᵁ U' i).ι ≫ p
      rw [Category.assoc, hinv2, hf2]
  · apply Limits.PullbackCone.IsLimit.hom_ext limW
    · change ((inv_i ≫ e_pre.inv) ≫ ψ ∣_ W i) ≫ (fst ∣_ U' i) = 𝟙 _ ≫ (fst ∣_ U' i)
      rw [Category.id_comp, Category.assoc, Category.assoc, hf1, Iso.inv_hom_id_assoc, hinv1]
    · change ((inv_i ≫ e_pre.inv) ≫ ψ ∣_ W i) ≫ (W i).ι ≫ snd = 𝟙 _ ≫ (W i).ι ≫ snd
      rw [Category.id_comp, Category.assoc, Category.assoc, hf2, Iso.inv_hom_id_assoc, hinv2]

private lemma deform_awayCongr_algebraMap (k : Type u) [Field k] (i : Fin 4) (r : k) :
    letI := quotGradedAlgebra (isHomog_quarticF k)
    (awayCongr (quotSub (quarticF k))
      (modGradedHom_X (TrivSqZeroExt.fstHom k k k).toRingHom
        (isHomog_deformF k) (isHomog_quarticF k) (deformF_map_fst k) i)).symm
      ((quotAwayRingEquiv (isHomog_quarticF k) i).symm
        (algebraMap k (P3 k ⧸ Ideal.span ({dehomEval k i (quarticF k)} : Set (P3 k))) r)) =
    HomogeneousLocalization.fromZeroRingHom (quotSub (quarticF k))
      (Submonoid.powers ((modGradedHom (TrivSqZeroExt.fstHom k k k).toRingHom
        (isHomog_deformF k) (isHomog_quarticF k) (deformF_map_fst k))
        (Ideal.Quotient.mk _ (X i))))
      (algebraMap k (quotSub (quarticF k) 0) r) := by
  let hF0 := isHomog_quarticF k
  let _ := quotGradedAlgebra hF0
  have hfz : ∀ {f1 f2 : Q4 (quarticF k)} (hf12 : f1 = f2) (x0 : quotSub (quarticF k) 0),
      (awayCongr (quotSub (quarticF k)) hf12).symm
        (HomogeneousLocalization.fromZeroRingHom (quotSub (quarticF k)) (Submonoid.powers f2) x0) =
      HomogeneousLocalization.fromZeroRingHom (quotSub (quarticF k)) (Submonoid.powers f1) x0 := by
    intro f1 f2 hf12 x0; subst hf12; rfl
  have hqa' : (quotAwayRingEquiv hF0 i).symm
      (algebraMap k (P3 k ⧸ Ideal.span ({dehomEval k i (quarticF k)} : Set (P3 k))) r) =
      HomogeneousLocalization.fromZeroRingHom (quotSub (quarticF k))
        (Submonoid.powers (Ideal.Quotient.mk _ (X i)))
        (algebraMap k (quotSub (quarticF k) 0) r) := by
    apply (quotAwayRingEquiv hF0 i).injective
    rw [(quotAwayRingEquiv hF0 i).apply_symm_apply]
    exact (congrArg (· r) (quotAwayRingEquiv_algebraMap hF0 i)).symm
  rw [hqa']
  exact hfz (modGradedHom_X (TrivSqZeroExt.fstHom k k k).toRingHom
    (isHomog_deformF k) hF0 (deformF_map_fst k) i) (algebraMap k (quotSub (quarticF k) 0) r)

private lemma quartic_deform_chart_pb (k : Type u) [Field k]
    (hx' : ∀ j : Fin 4,
      Ideal.Quotient.mk (Ideal.span ({deformF k} : Set (P4 (DualNumber k)))) (X j) ∈
        quotSub (deformF k) 1)
    (hchart_π' :
      letI := quotGradedAlgebra (isHomog_deformF k)
      ∀ i : Fin 4,
        (hypOpen (isHomog_deformF k) (X i)).ι ≫ hypToSpec (isHomog_deformF k) =
          (Proj.basicOpenIsoSpec (quotSub (deformF k)) _ (hx' i) Nat.one_pos).hom ≫
          Spec.map (quotAwayRingEquiv (isHomog_deformF k) i).symm.toCommRingCatIso.hom ≫
          Spec.map (CommRingCat.ofHom (algebraMap (DualNumber k)
            (P3 (DualNumber k) ⧸
              Ideal.span ({dehomEval (DualNumber k) i (deformF k)} : Set (P3 (DualNumber k)))))))
    (hchart_ι :
      letI := quotGradedAlgebra (isHomog_quarticF k)
      letI := quotGradedAlgebra (isHomog_deformF k)
      let aug := (TrivSqZeroExt.fstHom k k k).toRingHom
      let φ := modGradedHom aug (isHomog_deformF k) (isHomog_quarticF k) (deformF_map_fst k)
      ∀ i : Fin 4,
        specialFiberInclusion k ∣_ hypOpen (isHomog_deformF k) (X i) =
          ((hypScheme (isHomog_quarticF k)).isoOfEq (Proj.map_preimage_basicOpen φ _ _)).hom ≫
          (Proj.basicOpenIsoSpec (quotSub (quarticF k)) _
            (φ.map_mem (hx' i)) Nat.one_pos).hom ≫
          Spec.map (awayCongr (quotSub (quarticF k))
            (modGradedHom_X aug (isHomog_deformF k) (isHomog_quarticF k)
              (deformF_map_fst k) i)).symm.toCommRingCatIso.hom ≫
          Spec.map (quotAwayRingEquiv (isHomog_quarticF k) i).symm.toCommRingCatIso.hom ≫
          Spec.map (CommRingCat.ofHom (p3QuotMap aug (deformF_map_fst k) i)) ≫
          Spec.map (quotAwayRingEquiv (isHomog_deformF k) i).toCommRingCatIso.hom ≫
          (Proj.basicOpenIsoSpec (quotSub (deformF k)) _ (hx' i) Nat.one_pos).inv)
    (i : Fin 4) :
    IsPullback
      (specialFiberInclusion k ∣_ hypOpen (isHomog_deformF k) (X i))
      ((specialFiberInclusion k ⁻¹ᵁ hypOpen (isHomog_deformF k) (X i)).ι ≫
        hypToSpec (isHomog_quarticF k))
      ((hypOpen (isHomog_deformF k) (X i)).ι ≫ hypToSpec (isHomog_deformF k))
      (dualNumberClosedPoint k) := by
  let R := DualNumber k
  let F0 : P4 k := quarticF k
  let F' : P4 R := deformF k
  let hF0 := isHomog_quarticF k
  let hF' := isHomog_deformF k
  let _ := quotGradedAlgebra hF0
  let _ := quotGradedAlgebra hF'
  let π : hypScheme hF0 ⟶ Spec (.of k) := hypToSpec hF0
  let π' : hypScheme hF' ⟶ Spec (.of R) := hypToSpec hF'
  let ι := specialFiberInclusion k
  let aug : R →+* k := (TrivSqZeroExt.fstHom k k k).toRingHom
  let φ := modGradedHom aug hF' hF0 (deformF_map_fst k)
  let U' : Fin 4 → (hypScheme hF').Opens := fun j => hypOpen hF' (X j)
  let eS' : (U' i).toScheme ≅
      Spec (.of (P3 R ⧸ Ideal.span ({dehomEval R i F'} : Set (P3 R)))) :=
    Proj.basicOpenIsoSpec (quotSub F') _ (hx' i) Nat.one_pos ≪≫
      Scheme.Spec.mapIso (quotAwayRingEquiv hF' i).symm.toCommRingCatIso.op
  let eS : (ι ⁻¹ᵁ U' i).toScheme ≅
      Spec (.of (P3 k ⧸ Ideal.span ({dehomEval k i F0} : Set (P3 k)))) :=
    (hypScheme hF0).isoOfEq (Proj.map_preimage_basicOpen φ _ _) ≪≫
      Proj.basicOpenIsoSpec (quotSub F0) _ (φ.map_mem (hx' i)) Nat.one_pos ≪≫
      Scheme.Spec.mapIso (awayCongr (quotSub F0)
        (modGradedHom_X aug hF' hF0 (deformF_map_fst k) i)).symm.toCommRingCatIso.op ≪≫
      Scheme.Spec.mapIso (quotAwayRingEquiv hF0 i).symm.toCommRingCatIso.op
  have hpb0 := spec_isPullback_of_isPushout (chart_commRing_isPushout k i)
  have he1 : eS.hom ≫ Spec.map (CommRingCat.ofHom (p3QuotMap aug (deformF_map_fst k) i)) =
      (ι ∣_ U' i) ≫ eS'.hom := by
    rw [hchart_ι i]
    have hid : Spec.map (quotAwayRingEquiv hF' i).toCommRingCatIso.hom ≫
        ((Proj.basicOpenIsoSpec (quotSub F') _ (hx' i) Nat.one_pos).inv ≫ eS'.hom) = 𝟙 _ := by
      change Spec.map (quotAwayRingEquiv hF' i).toCommRingCatIso.hom ≫
        ((Proj.basicOpenIsoSpec (quotSub F') _ (hx' i) Nat.one_pos).inv ≫
          ((Proj.basicOpenIsoSpec (quotSub F') _ (hx' i) Nat.one_pos).hom ≫
            Spec.map (quotAwayRingEquiv hF' i).symm.toCommRingCatIso.hom)) = 𝟙 _
      rw [Iso.inv_hom_id_assoc, ← Spec.map_comp,
        show (quotAwayRingEquiv hF' i).symm.toCommRingCatIso.hom ≫
          (quotAwayRingEquiv hF' i).toCommRingCatIso.hom = 𝟙 _ by
          apply CommRingCat.hom_ext; apply RingHom.ext; intro z
          exact (quotAwayRingEquiv hF' i).apply_symm_apply z,
        Spec.map_id]
    have hsr : ((hypScheme hF0).isoOfEq (Proj.map_preimage_basicOpen φ _ _)).hom ≫
        (Proj.basicOpenIsoSpec (quotSub F0) _ (φ.map_mem (hx' i)) Nat.one_pos).hom ≫
        Spec.map (awayCongr (quotSub F0)
          (modGradedHom_X aug hF' hF0 (deformF_map_fst k) i)).symm.toCommRingCatIso.hom ≫
        Spec.map (quotAwayRingEquiv hF0 i).symm.toCommRingCatIso.hom ≫
        Spec.map (CommRingCat.ofHom (p3QuotMap aug (deformF_map_fst k) i)) ≫
        (Spec.map (quotAwayRingEquiv hF' i).toCommRingCatIso.hom ≫
          ((Proj.basicOpenIsoSpec (quotSub F') _ (hx' i) Nat.one_pos).inv ≫ eS'.hom)) =
        eS.hom ≫ Spec.map (CommRingCat.ofHom (p3QuotMap aug (deformF_map_fst k) i)) := by
      rw [hid, Category.comp_id]
      simp only [eS, Iso.trans_hom, Category.assoc]; rfl
    refine hsr.symm.trans ?_
    have hass : ∀ {X0 X1 X2 X3 X4 X5 X6 X7 : Scheme.{u}}
        (f1 : X0 ⟶ X1) (f2 : X1 ⟶ X2) (f3 : X2 ⟶ X3) (f4 : X3 ⟶ X4)
        (f5 : X4 ⟶ X5) (f6 : X5 ⟶ X6) (f7 : X6 ⟶ X7) {X8 : Scheme.{u}} (f8 : X7 ⟶ X8),
        f1 ≫ f2 ≫ f3 ≫ f4 ≫ f5 ≫ (f6 ≫ (f7 ≫ f8)) =
        (f1 ≫ f2 ≫ f3 ≫ f4 ≫ f5 ≫ f6 ≫ f7) ≫ f8 := by
      intros; simp only [Category.assoc]
    exact hass _ _ _ _ _ _ _ _
  have he2 : eS.hom ≫ Spec.map (CommRingCat.ofHom
      (algebraMap k (P3 k ⧸ Ideal.span ({dehomEval k i F0} : Set (P3 k))))) =
      (ι ⁻¹ᵁ U' i).ι ≫ π := by
    have hpre : (ι ⁻¹ᵁ U' i).ι =
        ((hypScheme hF0).isoOfEq (Proj.map_preimage_basicOpen φ _ _)).hom ≫
          (Proj.basicOpen (quotSub F0) (φ (Ideal.Quotient.mk _ (X i)))).ι :=
      (Scheme.homOfLE_ι (hypScheme hF0) (le_of_eq (Proj.map_preimage_basicOpen φ _ _))).symm
    have hbo : (Proj.basicOpen (quotSub F0) (φ (Ideal.Quotient.mk _ (X i)))).ι ≫ π =
        (Proj.basicOpenIsoSpec (quotSub F0) _ (φ.map_mem (hx' i)) Nat.one_pos).hom ≫
          Spec.map (CommRingCat.ofHom (algebraMap k (quotSub F0 0)) ≫
            CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom (quotSub F0) _)) :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (basicOpen_comp_toSpecZero _ _ (φ.map_mem (hx' i)) Nat.one_pos)).trans
          ((Category.assoc _ _ _).trans (congrArg _ (Spec.map_comp _ _).symm)))
    have hrhs : (ι ⁻¹ᵁ U' i).ι ≫ π =
        ((hypScheme hF0).isoOfEq (Proj.map_preimage_basicOpen φ _ _)).hom ≫
          (Proj.basicOpenIsoSpec (quotSub F0) _ (φ.map_mem (hx' i)) Nat.one_pos).hom ≫
          Spec.map (CommRingCat.ofHom (algebraMap k (quotSub F0 0)) ≫
            CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom (quotSub F0) _)) :=
      (congrArg (· ≫ π) hpre).trans ((Category.assoc _ _ _).trans (congrArg _ hbo))
    rw [hrhs]
    have hlhs : eS.hom ≫ Spec.map (CommRingCat.ofHom
        (algebraMap k (P3 k ⧸ Ideal.span ({dehomEval k i F0} : Set (P3 k))))) =
        ((hypScheme hF0).isoOfEq (Proj.map_preimage_basicOpen φ _ _)).hom ≫
          (Proj.basicOpenIsoSpec (quotSub F0) _ (φ.map_mem (hx' i)) Nat.one_pos).hom ≫
          Spec.map (CommRingCat.ofHom
            (algebraMap k (P3 k ⧸ Ideal.span ({dehomEval k i F0} : Set (P3 k)))) ≫
            (quotAwayRingEquiv hF0 i).symm.toCommRingCatIso.hom ≫
            (awayCongr (quotSub F0)
              (modGradedHom_X aug hF' hF0 (deformF_map_fst k) i)).symm.toCommRingCatIso.hom) := by
      have h3 : (Scheme.Spec.mapIso (awayCongr (quotSub F0)
          (modGradedHom_X aug hF' hF0 (deformF_map_fst k) i)).symm.toCommRingCatIso.op).hom ≫
          (Scheme.Spec.mapIso (quotAwayRingEquiv hF0 i).symm.toCommRingCatIso.op).hom ≫
          Spec.map (CommRingCat.ofHom
            (algebraMap k (P3 k ⧸ Ideal.span ({dehomEval k i F0} : Set (P3 k))))) =
          Spec.map (CommRingCat.ofHom
            (algebraMap k (P3 k ⧸ Ideal.span ({dehomEval k i F0} : Set (P3 k)))) ≫
            (quotAwayRingEquiv hF0 i).symm.toCommRingCatIso.hom ≫
            (awayCongr (quotSub F0)
              (modGradedHom_X aug hF' hF0 (deformF_map_fst k) i)).symm.toCommRingCatIso.hom) := by
        change Spec.map _ ≫ Spec.map _ ≫ Spec.map _ = _
        rw [← Spec.map_comp, ← Spec.map_comp, Category.assoc]; rfl
      have hass4 : ∀ {A1 A2 A3 A4 A5 A6 : Scheme.{u}}
          (a : A1 ⟶ A2) (b : A2 ⟶ A3) (c : A3 ⟶ A4) (d : A4 ⟶ A5) (e : A5 ⟶ A6),
          (a ≫ b ≫ c ≫ d) ≫ e = a ≫ b ≫ (c ≫ d ≫ e) := by
        intros; simp only [Category.assoc]
      dsimp only [eS, Iso.trans_hom]
      exact (hass4 _ _ _ _ _).trans (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) h3))
    rw [hlhs]
    refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg Spec.map ?_))
    apply CommRingCat.hom_ext; apply RingHom.ext; intro r
    exact deform_awayCongr_algebraMap k i r
  exact isPullback_of_left_isos hpb0 eS eS' he1 he2 (hchart_π' i).symm

private lemma quartic_isFirstOrderDeformation (k : Type u) [Field k] [CharZero k] :
    IsFirstOrderDeformation
      (hypToP3 (isHomog_quarticF k) ≫ projectiveThreeSpaceToSpec k)
      (hypToSpec (isHomog_deformF k))
      (specialFiberInclusion k) := by
  rw [hypToP3_comp_toSpec (isHomog_quarticF k)]
  let R := DualNumber k
  let F0 := quarticF k
  let F' := deformF k
  let hF0 := isHomog_quarticF k
  let hF' := isHomog_deformF k
  let _ := quotGradedAlgebra hF0
  let _ := quotGradedAlgebra hF'
  let π := hypToSpec hF0
  let π' := hypToSpec hF'
  let ι := specialFiberInclusion k
  let aug : R →+* k := (TrivSqZeroExt.fstHom k k k).toRingHom
  let φ := modGradedHom aug hF' hF0 (deformF_map_fst k)
  let U' : Fin 4 → (hypScheme hF').Opens := fun i => hypOpen hF' (X i)
  have hx' : ∀ i : Fin 4, (Ideal.Quotient.mk _ (X i) : Q4 F') ∈ quotSub F' 1 :=
    fun i => ⟨X i, isHomogeneous_X R i, rfl⟩
  -- Split into crisp standalone steps for ultra-low heartbeats
  have hchart_π' : ∀ i : Fin 4, (U' i).ι ≫ π' =
      (Proj.basicOpenIsoSpec (quotSub F') _ (hx' i) Nat.one_pos).hom ≫
        Spec.map (quotAwayRingEquiv hF' i).symm.toCommRingCatIso.hom ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap R (P3 R ⧸ Ideal.span ({dehomEval R i F'} : Set (P3 R))))) := by
    intro i
    have hb : (U' i).ι ≫ π' =
        (Proj.basicOpenIsoSpec (quotSub F') _ (hx' i) Nat.one_pos).hom ≫
          Spec.map (CommRingCat.ofHom (algebraMap R (quotSub F' 0)) ≫
            CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom (quotSub F') _)) :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (basicOpen_comp_toSpecZero (quotSub F') _ (hx' i) Nat.one_pos)).trans
          ((Category.assoc _ _ _).trans (congrArg _ (Spec.map_comp _ _).symm)))
    refine hb.trans (congrArg _ ?_)
    rw [← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro r
    change (HomogeneousLocalization.fromZeroRingHom (quotSub F') _) (algebraMap R _ r) =
      (quotAwayRingEquiv hF' i).symm (algebraMap R _ r)
    have h1 := congrArg (fun ψ => (quotAwayRingEquiv hF' i).symm (ψ r))
      (quotAwayRingEquiv_algebraMap hF' i)
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      RingEquiv.symm_apply_apply] at h1
    exact h1
  have hchart_ι : ∀ i : Fin 4, ι ∣_ U' i =
      ((hypScheme hF0).isoOfEq (Proj.map_preimage_basicOpen φ _ _)).hom ≫
        (Proj.basicOpenIsoSpec (quotSub F0) _ (φ.map_mem (hx' i)) Nat.one_pos).hom ≫
        Spec.map (awayCongr (quotSub F0)
          (modGradedHom_X aug hF' hF0 (deformF_map_fst k) i)).symm.toCommRingCatIso.hom ≫
        Spec.map (quotAwayRingEquiv hF0 i).symm.toCommRingCatIso.hom ≫
        Spec.map (CommRingCat.ofHom (p3QuotMap aug (deformF_map_fst k) i)) ≫
        Spec.map (quotAwayRingEquiv hF' i).toCommRingCatIso.hom ≫
        (Proj.basicOpenIsoSpec (quotSub F') _ (hx' i) Nat.one_pos).inv := by
    intro i
    have hres := basicOpenIsoSpec_comp_projMap φ
      (by
        dsimp only [φ]
        exact irrelevant_le_map φ fun n y hy => by
          rcases hy with ⟨p, hp, rfl⟩
          exact ⟨Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap k R) p),
            ⟨_, hp.map _, rfl⟩, by
              change Ideal.Quotient.mk _ (MvPolynomial.map aug (MvPolynomial.map _ p)) = _
              rw [MvPolynomial.map_map,
                show aug.comp (algebraMap k R) = RingHom.id k from RingHom.ext fun _ => rfl,
                MvPolynomial.map_id]; rfl⟩)
      (Ideal.Quotient.mk _ (X i)) (hx' i) Nat.one_pos
    change ι ∣_ U' i = _ at hres
    have hfac : Spec.map (CommRingCat.ofHom
        (HomogeneousLocalization.Away.map φ (Ideal.Quotient.mk _ (X i)))) =
        Spec.map (awayCongr (quotSub F0)
          (modGradedHom_X aug hF' hF0 (deformF_map_fst k) i)).symm.toCommRingCatIso.hom ≫
          Spec.map (quotAwayRingEquiv hF0 i).symm.toCommRingCatIso.hom ≫
          Spec.map (CommRingCat.ofHom (p3QuotMap aug (deformF_map_fst k) i)) ≫
          Spec.map (quotAwayRingEquiv hF' i).toCommRingCatIso.hom := by
      simp only [← Spec.map_comp]
      congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro z
      have h := congrArg
        (fun ψ => (awayCongr (quotSub F0)
          (modGradedHom_X aug hF' hF0 (deformF_map_fst k) i)).symm
          ((quotAwayRingEquiv hF0 i).symm (ψ z)))
        (quotAwayRingEquiv_modGraded aug hF' hF0 (deformF_map_fst k) i)
      change HomogeneousLocalization.Away.map φ (Ideal.Quotient.mk _ (X i)) z =
        (awayCongr (quotSub F0)
          (modGradedHom_X aug hF' hF0 (deformF_map_fst k) i)).symm
          ((quotAwayRingEquiv hF0 i).symm
            (p3QuotMap aug (deformF_map_fst k) i (quotAwayRingEquiv hF' i z)))
      refine ((awayCongr (quotSub F0)
        (modGradedHom_X aug hF' hF0 (deformF_map_fst k) i)).symm_apply_apply _).symm.trans ?_
      refine (congrArg (awayCongr (quotSub F0)
        (modGradedHom_X aug hF' hF0 (deformF_map_fst k) i)).symm
        ((quotAwayRingEquiv hF0 i).symm_apply_apply _)).symm.trans h
    refine hres.trans ?_
    rw [hfac]
    simp only [Category.assoc]; rfl
  -- 1. Flat π'
  have hflat : Flat π' := by
    let cov := (hypScheme hF').openCoverOfIsOpenCover U' (hyp_stdChart_iSup hF')
    have _ : ∀ i : cov.I₀, IsAffine (cov.X i) := fun i =>
      @IsAffine.of_isIso _ _
        (Proj.basicOpenIsoSpec (quotSub F') _ (hx' i) Nat.one_pos).hom
        (Iso.isIso_hom _) inferInstance
    refine HasRingHomProperty.of_source_openCover (P := @Flat) cov fun i => ?_
    have hfl : Flat (cov.f i ≫ π') := by
      change Flat ((U' i).ι ≫ π')
      rw [hchart_π' i]
      have hf_iso : ∀ {A B : Scheme.{u}} (e : A ≅ B), Flat e.hom := fun _ =>
        HasRingHomProperty.of_isOpenImmersion (P := @Flat) RingHom.Flat.containsIdentities
      refine Flat.comp _ _ (hf := hf_iso (Proj.basicOpenIsoSpec (quotSub F') _ (hx' i) Nat.one_pos))
        (hg := Flat.comp _ _
          (hf := hf_iso (Scheme.Spec.mapIso (quotAwayRingEquiv hF' i).symm.toCommRingCatIso.op))
          (hg := Flat.SpecMap_iff.mpr ?_))
      have hf' : dehomEval R i F' =
          MvPolynomial.map (algebraMap k R) (dehomEval k i F0) +
            C (DualNumber.eps : R) *
              MvPolynomial.map (algebraMap k R) (dehomEval k i (deformG k)) := by
        change dehomEval R i (deformF k) = _
        rw [deformF_eq_mapI, map_add, map_mul]
        have hc : dehomEval R i (C (DualNumber.eps : R)) = C (DualNumber.eps : R) := by
          simp [dehomEval]
        exact congrArg₂ (· + ·) (dehomEval_map (algebraMap k R) i (quarticF k)).symm
          (congrArg₂ (· * ·) hc (dehomEval_map (algebraMap k R) i (deformG k)).symm)
      rw [hf']
      exact dualNumber_flat_quotient (dehomEval k i F0) (dehomEval k i (deformG k))
        (dehom_quarticF_ne_zero k i)
    exact (HasRingHomProperty.iff_of_isAffine (P := @Flat) (f := cov.f i ≫ π')).mp hfl
  -- 2. IsClosedImmersion ι
  have hci : IsClosedImmersion ι := by
    rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsClosedImmersion) U' (hyp_stdChart_iSup hF')]
    intro i
    have hci0 : IsClosedImmersion
        (Spec.map (CommRingCat.ofHom (p3QuotMap aug (deformF_map_fst k) i)) ≫
          Spec.map (quotAwayRingEquiv hF' i).toCommRingCatIso.hom ≫
          (Proj.basicOpenIsoSpec (quotSub F') _ (hx' i) Nat.one_pos).inv) := by
      rw [← Category.assoc, MorphismProperty.cancel_right_of_respectsIso @IsClosedImmersion,
        MorphismProperty.cancel_right_of_respectsIso @IsClosedImmersion]
      exact IsClosedImmersion.spec_of_surjective _
        (p3QuotMap_surjective (fstHom_surjective k) (deformF_map_fst k) i)
    have hci_l : ∀ {A B C : Scheme.{u}} (e : A ≅ B) {g : B ⟶ C},
        IsClosedImmersion g → IsClosedImmersion (e.hom ≫ g) := by
      intro A B C e g hg
      exact (MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion e.hom g).mpr hg
    have hci_sp : ∀ {A B : CommRingCat.{u}} {C : Scheme.{u}} (e : A ≅ B) {g : Spec A ⟶ C},
        IsClosedImmersion g → IsClosedImmersion (Spec.map e.hom ≫ g) := by
      intro A B C e g hg; exact hci_l (Scheme.Spec.mapIso e.op) hg
    rw [hchart_ι i]
    exact hci_l ((hypScheme hF0).isoOfEq _)
      (hci_l (Proj.basicOpenIsoSpec (quotSub F0) _ (φ.map_mem (hx' i)) Nat.one_pos)
        (hci_sp (awayCongr (quotSub F0)
          (modGradedHom_X aug hF' hF0 (deformF_map_fst k) i)).symm.toCommRingCatIso
          (hci_sp (quotAwayRingEquiv hF0 i).symm.toCommRingCatIso hci0)))
  refine ⟨hflat, hci, isPullback_of_target_cover ι π π' (dualNumberClosedPoint k)
    U' (hyp_stdChart_iSup hF') (quartic_deform_chart_pb k hx' hchart_π' hchart_ι)⟩

/-! ### Part 3: 6-open `CocycleData` on `X'`, global section `s ≠ 0`, and non-lifting -/

private noncomputable def quotND {R : Type u} [CommRing R] (F : P4 R)
    {f p : P4 R} {df : ℕ} (hf : f.IsHomogeneous df) (e : ℕ) (hp : p.IsHomogeneous (e * df)) :
    HomogeneousLocalization.NumDenSameDeg (quotSub F)
      (Submonoid.powers (Ideal.Quotient.mk _ f)) where
  deg := e * df
  num := ⟨Ideal.Quotient.mk _ p, ⟨p, hp, rfl⟩⟩
  den := ⟨Ideal.Quotient.mk _ (f ^ e),
    ⟨f ^ e, by simpa [mul_comm] using hf.pow e, rfl⟩⟩
  den_mem := ⟨e, map_pow (Ideal.Quotient.mk _) f e⟩

private noncomputable def quotSec {R : Type u} [CommRing R] {d : ℕ} {F : P4 R}
    (hF : F.IsHomogeneous d) {f p : P4 R} {df : ℕ} (hf : f.IsHomogeneous df)
    (e : ℕ) (hp : p.IsHomogeneous (e * df)) :
    Γ(hypScheme hF, hypOpen hF f) :=
  letI := quotGradedAlgebra hF
  (Proj.awayToSection (quotSub F) (Ideal.Quotient.mk _ f))
    (HomogeneousLocalization.mk (quotND F hf e hp))

private lemma quotSec_res_eq {R : Type u} [CommRing R] {d : ℕ} {F : P4 R}
    (hF : F.IsHomogeneous d) {f1 f2 p1 p2 : P4 R} {d1 d2 : ℕ}
    (hf1 : f1.IsHomogeneous d1) (hf2 : f2.IsHomogeneous d2)
    (e1 e2 : ℕ) (hp1 : p1.IsHomogeneous (e1 * d1)) (hp2 : p2.IsHomogeneous (e2 * d2))
    {U : (hypScheme hF).Opens}
    (hU1 : U ≤ hypOpen hF f1) (hU2 : U ≤ hypOpen hF f2)
    (hq : ∃ q : P4 R, p1 * f2 ^ e2 - p2 * f1 ^ e1 = q * F) :
    (hypScheme hF).presheaf.map (homOfLE hU1).op (quotSec hF hf1 e1 hp1) =
      (hypScheme hF).presheaf.map (homOfLE hU2).op (quotSec hF hf2 e2 hp2) := by
  let _ := quotGradedAlgebra hF
  refine awayToSection_res_eq (quotSub F) hU1 hU2 (quotND F hf1 e1 hp1) (quotND F hf2 e2 hp2) ?_
  change Ideal.Quotient.mk _ p1 * Ideal.Quotient.mk _ (f2 ^ e2) =
    Ideal.Quotient.mk _ p2 * Ideal.Quotient.mk _ (f1 ^ e1)
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq]
  rcases hq with ⟨q, hq'⟩
  exact Ideal.mem_span_singleton.mpr ⟨q, by rw [hq', mul_comm]⟩

private lemma quotSec_mul {R : Type u} [CommRing R] {d : ℕ} {F : P4 R}
    (hF : F.IsHomogeneous d) {f p1 p2 : P4 R} {df : ℕ} (hf : f.IsHomogeneous df)
    (e1 e2 : ℕ) (hp1 : p1.IsHomogeneous (e1 * df)) (hp2 : p2.IsHomogeneous (e2 * df)) :
    quotSec hF hf e1 hp1 * quotSec hF hf e2 hp2 =
      quotSec hF hf (e1 + e2) (by rw [add_mul]; exact hp1.mul hp2) := by
  let _ := quotGradedAlgebra hF
  let φs := (Proj.awayToSection (quotSub F)
    (Ideal.Quotient.mk (Ideal.span ({F} : Set (P4 R))) f)).hom
  change φs _ * φs _ = φs _
  rw [← map_mul]; congr 1
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mul]
  change Localization.mk (Ideal.Quotient.mk _ p1) _ *
      Localization.mk (Ideal.Quotient.mk _ p2) _ =
    Localization.mk (Ideal.Quotient.mk _ (p1 * p2)) _
  rw [Localization.mk_mul, map_mul]
  congr 1; apply Subtype.ext
  change Ideal.Quotient.mk _ (f ^ e1) * Ideal.Quotient.mk _ (f ^ e2) =
    Ideal.Quotient.mk _ (f ^ (e1 + e2))
  rw [← map_mul, pow_add]

private lemma quotSec_one {R : Type u} [CommRing R] {d : ℕ} {F : P4 R}
    (hF : F.IsHomogeneous d) {f : P4 R} {df : ℕ} (hf : f.IsHomogeneous df) :
    quotSec hF hf 0 (by rw [zero_mul]; exact isHomogeneous_one (Fin 4) R) = 1 := by
  let _ := quotGradedAlgebra hF
  let φs := (Proj.awayToSection (quotSub F)
    (Ideal.Quotient.mk (Ideal.span ({F} : Set (P4 R))) f)).hom
  change φs _ = 1
  rw [← map_one φs]; congr 1
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_one]
  change Localization.mk (Ideal.Quotient.mk (Ideal.span ({F} : Set (P4 R))) 1) _ = 1
  rw [map_one]; exact Localization.mk_one

private lemma quotSec_surj {R : Type u} [CommRing R] {d : ℕ} {F : P4 R}
    (hF : F.IsHomogeneous d) {f : P4 R} {df : ℕ} (hf : f.IsHomogeneous df) (hdf : 0 < df)
    (s : Γ(hypScheme hF, hypOpen hF f)) :
    ∃ (e : ℕ) (p : P4 R) (hp : p.IsHomogeneous (e * df)), s = quotSec hF hf e hp := by
  let _ := quotGradedAlgebra hF
  have hfm : (Ideal.Quotient.mk _ f : Q4 F) ∈ quotSub F df := ⟨f, hf, rfl⟩
  let z := (awaySectionEquiv (quotSub F) _ hfm hdf).symm s
  have hsz : s = Proj.awayToSection (quotSub F) _ z := by
    rw [← awaySectionEquiv_apply _ _ hfm hdf]; exact (RingEquiv.apply_symm_apply _ s).symm
  rw [hsz]
  induction z using Quotient.inductionOn with
  | h nd =>
    have hdm : (nd.den : Q4 F) ∈ Submonoid.powers (Ideal.Quotient.mk _ f) := nd.den_mem
    rcases hdm with ⟨e, he⟩
    by_cases h0 : (nd.den : Q4 F) = 0
    · have _ : Subsingleton
          (HomogeneousLocalization.Away (quotSub F) (Ideal.Quotient.mk _ f)) :=
        HomogeneousLocalization.subsingleton _ (h0 ▸ nd.den_mem)
      refine ⟨0, 0, isHomogeneous_zero _ _ _, ?_⟩
      dsimp only [quotSec]; congr 1; exact Subsingleton.elim _ _
    · have hde : (nd.den : Q4 F) ∈ quotSub F (e * df) :=
        ⟨f ^ e, by simpa [mul_comm] using hf.pow e,
          (map_pow (Ideal.Quotient.mk _) f e).trans he⟩
      have hdeg : e * df = nd.deg := quotSub_inj_deg hF hde nd.den.2 h0
      rcases nd.num.2 with ⟨p, hp, hmp⟩
      refine ⟨e, p, hdeg.symm ▸ hp, ?_⟩
      dsimp only [quotSec]; congr 1
      apply HomogeneousLocalization.val_injective
      have hn : nd.num.1 = Ideal.Quotient.mk _ p := hmp.symm
      change Localization.mk nd.num.1 _ = Localization.mk (Ideal.Quotient.mk _ p) _
      rw [hn]; congr 1; apply Subtype.ext
      exact ((map_pow (Ideal.Quotient.mk _) f e).trans he).symm

private lemma quotSec_eq_imp {R : Type u} [CommRing R] {d : ℕ} {F : P4 R}
    (hF : F.IsHomogeneous d) {f p1 p2 : P4 R} {df : ℕ} (hf : f.IsHomogeneous df)
    (hdf : 0 < df) (e1 e2 : ℕ)
    (hp1 : p1.IsHomogeneous (e1 * df)) (hp2 : p2.IsHomogeneous (e2 * df))
    (heq : quotSec hF hf e1 hp1 = quotSec hF hf e2 hp2) :
    ∃ (r : ℕ) (q : P4 R), f ^ r * (p1 * f ^ e2 - p2 * f ^ e1) = q * F := by
  let _ := quotGradedAlgebra hF
  have hfm : (Ideal.Quotient.mk _ f : Q4 F) ∈ quotSub F df := ⟨f, hf, rfl⟩
  have hinj := (awaySectionEquiv (quotSub F) _ hfm hdf).injective
  have hmk : HomogeneousLocalization.mk (quotND F hf e1 hp1) =
      HomogeneousLocalization.mk (quotND F hf e2 hp2) := by
    apply hinj
    rw [awaySectionEquiv_apply, awaySectionEquiv_apply]; exact heq
  have hval := congrArg HomogeneousLocalization.val hmk
  change Localization.mk (Ideal.Quotient.mk _ p1) ⟨Ideal.Quotient.mk _ (f ^ e1), _⟩ =
    Localization.mk (Ideal.Quotient.mk _ p2) ⟨Ideal.Quotient.mk _ (f ^ e2), _⟩ at hval
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hval
  rcases hval with ⟨⟨_, r, rfl⟩, hr⟩
  have h0 : Ideal.Quotient.mk (Ideal.span ({F} : Set (P4 R)))
      (f ^ r * (p1 * f ^ e2 - p2 * f ^ e1)) = 0 := by
    change Ideal.Quotient.mk _ f ^ r *
      (Ideal.Quotient.mk _ (f ^ e2) * Ideal.Quotient.mk _ p1) =
      Ideal.Quotient.mk _ f ^ r *
      (Ideal.Quotient.mk _ (f ^ e1) * Ideal.Quotient.mk _ p2) at hr
    simp only [map_mul, map_sub, map_pow] at hr ⊢
    linear_combination hr
  rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0) with ⟨q, hq⟩
  exact ⟨r, q, by rw [hq, mul_comm]⟩

private noncomputable abbrev deformOpen (k : Type u) [Field k] (i : Fin 6) :
    (hypScheme (isHomog_deformF k)).Opens :=
  hypOpen (isHomog_deformF k) (coverPoly (DualNumber k) i)

private lemma basicOpen_cov_mul {R : Type u} [CommRing R] {d : ℕ} {F : P4 R}
    (hF : F.IsHomogeneous d) (i j : Fin 6) :
    hypOpen hF (coverPoly R i * coverPoly R j) =
      hypOpen hF (coverPoly R i) ⊓ hypOpen hF (coverPoly R j) := by
  let _ := quotGradedAlgebra hF
  change ProjectiveSpectrum.basicOpen (quotSub F)
    (Ideal.Quotient.mk _ (coverPoly R i) * Ideal.Quotient.mk _ (coverPoly R j)) = _
  exact ProjectiveSpectrum.basicOpen_mul (quotSub F) _ _

private noncomputable def strictUnit (k : Type u) [Field k] (i j : Fin 6) (hij : i < j) :
    (Γ(hypScheme (isHomog_deformF k), deformOpen k i ⊓ deformOpen k j))ˣ := by
  let R := DualNumber k
  let hF' := isHomog_deformF k
  let _ := quotGradedAlgebra hF'
  let mapI : P4 k →+* P4 R := MvPolynomial.map (algebraMap k R)
  let eps : P4 R := C (DualNumber.eps : R)
  let T := strictSpec k i j hij
  let dij := coverDeg i + coverDeg j
  let fij : P4 R := coverPoly R i * coverPoly R j
  have hfij : fij.IsHomogeneous dij := (isHomog_coverPoly R i).mul (isHomog_coverPoly R j)
  let nR : P4 R := mapI T.n0 + eps * mapI T.n1
  have hnR : nR.IsHomogeneous T.deg :=
    (T.hn0.map _).add (by simpa using (isHomogeneous_C _ _).mul (T.hn1.map _))
  let num : P4 R := nR * mapI T.denMul
  have hnum : num.IsHomogeneous (T.eDen * dij) := by
    have h := hnR.mul (T.hdm.map (algebraMap k R))
    have hdeg : T.deg + (T.eDen * dij - T.deg) = T.eDen * dij :=
      Nat.add_sub_of_le T.hdeg_le
    rwa [hdeg] at h
  let w : P4 k := (coverPoly k i * coverPoly k j) ^ T.eUnit
  have hw : w.IsHomogeneous (T.eUnit * dij) := by
    simpa [mul_comm] using ((isHomog_coverPoly k i).mul (isHomog_coverPoly k j)).pow T.eUnit
  let b0 : P4 k := T.u0 * w
  let b1 : P4 k := T.u0 * (T.qUnit * deformG k - T.n1 * T.u0)
  have hsub_h : (T.qUnit * deformG k - T.n1 * T.u0).IsHomogeneous (T.eUnit * dij) := by
    refine ih_sub ?_ ?_
    · have h := T.hqU.mul (isHomog_deformG k)
      have he : (T.eUnit * dij - 4) + 4 = T.eUnit * dij := Nat.sub_add_cancel T.h4_u
      rwa [he] at h
    · have h := T.hn1.mul T.hu0
      have he : T.deg + (T.eUnit * dij - T.deg) = T.eUnit * dij := Nat.add_sub_of_le T.hdeg_u
      rwa [he] at h
  let bR : P4 R := mapI b0 + eps * mapI b1
  have hbR : bR.IsHomogeneous (2 * T.eUnit * dij - T.deg) := by
    have he : (T.eUnit * dij - T.deg) + T.eUnit * dij = 2 * T.eUnit * dij - T.deg := by
      have h1 : T.deg ≤ T.eUnit * dij := T.hdeg_u
      have h2 : 2 * T.eUnit * dij = T.eUnit * dij + T.eUnit * dij := by ring
      omega
    have hb0 : b0.IsHomogeneous (2 * T.eUnit * dij - T.deg) := he ▸ (T.hu0.mul hw)
    have hb1 : b1.IsHomogeneous (2 * T.eUnit * dij - T.deg) := he ▸ (T.hu0.mul hsub_h)
    exact (hb0.map _).add (by simpa using (isHomogeneous_C _ _).mul (hb1.map _))
  let invNum : P4 R := bR * mapI T.den
  have hinvNum : invNum.IsHomogeneous ((2 * T.eUnit) * dij) := by
    have h := hbR.mul (T.hden.map (algebraMap k R))
    have he : (2 * T.eUnit * dij - T.deg) + T.deg = 2 * T.eUnit * dij := by
      have h1 : T.deg ≤ T.eUnit * dij := T.hdeg_u
      have h2 : 2 * T.eUnit * dij = T.eUnit * dij + T.eUnit * dij := by ring
      omega
    rwa [he] at h
  have hle : deformOpen k i ⊓ deformOpen k j ≤
      Proj.basicOpen (quotSub (deformF k)) (Ideal.Quotient.mk _ fij) :=
    le_of_eq (basicOpen_cov_mul hF' i j).symm
  let res := ((hypScheme hF').presheaf.map (homOfLE hle).op).hom
  let val := res (quotSec hF' hfij T.eDen hnum)
  let inv := res (quotSec hF' hfij (2 * T.eUnit) hinvNum)
  have hmul : val * inv = 1 := by
    refine (RingHom.map_mul res _ _).symm.trans ?_
    refine (congrArg res (quotSec_mul hF' hfij _ _ _ _)).trans ?_
    refine Eq.trans ?_ ((congrArg res (quotSec_one hF' hfij)).trans (RingHom.map_one res))
    refine quotSec_res_eq hF' hfij hfij (T.eDen + 2 * T.eUnit) 0 _ _ hle hle ?_
    have hdu := tspec_dual_unit T
    dsimp only at hdu
    have hcov : ∀ m : Fin 6, mapI (coverPoly k m) = coverPoly R m := fun m => by
      fin_cases m <;> simp [mapI, coverPoly, uPoly, vPoly, x0, x1, x2, x3]
    have hden' : mapI T.den * mapI T.denMul = fij ^ T.eDen := by
      rw [← map_mul, T.den_eq, map_pow, map_mul, hcov i, hcov j]
    refine ⟨fij ^ T.eDen * (mapI (T.qUnit * w) +
      eps * mapI (T.qUnit * (T.qUnit * deformG k - T.n1 * T.u0))), ?_⟩
    dsimp only [num, invNum, nR, bR, b0, b1, w]
    rw [pow_zero, mul_one, one_mul, pow_add]
    calc ((mapI T.n0 + eps * mapI T.n1) * mapI T.denMul) *
            ((mapI (T.u0 * (coverPoly k i * coverPoly k j) ^ T.eUnit) +
              eps * mapI (T.u0 * (T.qUnit * deformG k - T.n1 * T.u0))) * mapI T.den) -
            fij ^ T.eDen * fij ^ (2 * T.eUnit)
        = (mapI T.den * mapI T.denMul) *
            ((mapI T.n0 + eps * mapI T.n1) *
              (mapI (T.u0 * (coverPoly k i * coverPoly k j) ^ T.eUnit) +
                eps * mapI (T.u0 * (T.qUnit * deformG k - T.n1 * T.u0)))) -
            fij ^ T.eDen * fij ^ (2 * T.eUnit) := by ring
      _ = fij ^ T.eDen *
            ((mapI T.n0 + eps * mapI T.n1) *
              (mapI (T.u0 * (coverPoly k i * coverPoly k j) ^ T.eUnit) +
                eps * mapI (T.u0 * (T.qUnit * deformG k - T.n1 * T.u0))) -
              fij ^ (2 * T.eUnit)) := by rw [hden']; ring
      _ = _ := by rw [hdu]; ring
  exact ⟨val, inv, hmul, by rwa [mul_comm]⟩

private lemma strictUnit_triple (k : Type u) [Field k] (i j m : Fin 6)
    (hij : i < j) (hjm : j < m)
    {W : (hypScheme (isHomog_deformF k)).Opens}
    (hWij : W ≤ deformOpen k i ⊓ deformOpen k j)
    (hWjm : W ≤ deformOpen k j ⊓ deformOpen k m)
    (hWim : W ≤ deformOpen k i ⊓ deformOpen k m) :
    (hypScheme (isHomog_deformF k)).presheaf.map (homOfLE hWij).op (strictUnit k i j hij).1 *
      (hypScheme (isHomog_deformF k)).presheaf.map (homOfLE hWjm).op (strictUnit k j m hjm).1 =
    (hypScheme (isHomog_deformF k)).presheaf.map (homOfLE hWim).op
      (strictUnit k i m (lt_trans hij hjm)).1 := by
  let R := DualNumber k
  let hF' := isHomog_deformF k
  let _ := quotGradedAlgebra hF'
  let mapI : P4 k →+* P4 R := MvPolynomial.map (algebraMap k R)
  let eps : P4 R := C (DualNumber.eps : R)
  have hcov : ∀ a : Fin 6, mapI (coverPoly k a) = coverPoly R a := fun a => by
    fin_cases a <;> simp [mapI, coverPoly, uPoly, vPoly, x0, x1, x2, x3]
  let A := strictSpec k i j hij
  let B := strictSpec k j m hjm
  let D := strictSpec k i m (lt_trans hij hjm)
  let fi := coverPoly R i; let fj := coverPoly R j; let fm := coverPoly R m
  have hfi := isHomog_coverPoly R i
  have hfj := isHomog_coverPoly R j
  have hfm := isHomog_coverPoly R m
  let f3 : P4 R := fi * fj * fm
  have hf3 : f3.IsHomogeneous (coverDeg i + coverDeg j + coverDeg m) := (hfi.mul hfj).mul hfm
  have hWf3 : W ≤ Proj.basicOpen (quotSub (deformF k)) (Ideal.Quotient.mk _ f3) := by
    intro x hx
    change Ideal.Quotient.mk _ fi * Ideal.Quotient.mk _ fj * Ideal.Quotient.mk _ fm ∉
      x.asHomogeneousIdeal.toIdeal
    have hi : Ideal.Quotient.mk _ fi ∉ x.asHomogeneousIdeal.toIdeal := (hWij hx).1
    have hj : Ideal.Quotient.mk _ fj ∉ x.asHomogeneousIdeal.toIdeal := (hWij hx).2
    have hm : Ideal.Quotient.mk _ fm ∉ x.asHomogeneousIdeal.toIdeal := (hWjm hx).2
    exact fun h => (x.isPrime.mem_or_mem h).elim (fun h1 => (x.isPrime.mem_or_mem h1).elim hi hj) hm
  let nA : P4 R := mapI A.n0 + eps * mapI A.n1
  let nB : P4 R := mapI B.n0 + eps * mapI B.n1
  let nD : P4 R := mapI D.n0 + eps * mapI D.n1
  have hnA : nA.IsHomogeneous A.deg :=
    (A.hn0.map _).add (by simpa using (isHomogeneous_C _ _).mul (A.hn1.map _))
  have hnB : nB.IsHomogeneous B.deg :=
    (B.hn0.map _).add (by simpa using (isHomogeneous_C _ _).mul (B.hn1.map _))
  have hnD : nD.IsHomogeneous D.deg :=
    (D.hn0.map _).add (by simpa using (isHomogeneous_C _ _).mul (D.hn1.map _))
  have h1 : (hypScheme hF').presheaf.map (homOfLE hWij).op (strictUnit k i j hij).1 =
      (hypScheme hF').presheaf.map (homOfLE hWf3).op
        (quotSec hF' hf3 A.eDen (p := nA * mapI A.denMul * fm ^ A.eDen) (by
          have h := (hnA.mul (A.hdm.map (algebraMap k R))).mul (hfm.pow A.eDen)
          have he : A.deg + (A.eDen * (coverDeg i + coverDeg j) - A.deg) +
              coverDeg m * A.eDen = A.eDen * (coverDeg i + coverDeg j + coverDeg m) := by
            have hle0 := A.hdeg_le; rw [Nat.add_sub_of_le hle0]; ring
          rwa [he] at h)) := by
    exact (ymap_comp (Y := hypScheme hF') _ _ _).trans
      (quotSec_res_eq hF' (hfi.mul hfj) hf3 A.eDen A.eDen _ _ _ hWf3 ⟨0, by dsimp [f3]; ring⟩)
  have h2 : (hypScheme hF').presheaf.map (homOfLE hWjm).op (strictUnit k j m hjm).1 =
      (hypScheme hF').presheaf.map (homOfLE hWf3).op
        (quotSec hF' hf3 B.eDen (p := nB * mapI B.denMul * fi ^ B.eDen) (by
          have h := (hnB.mul (B.hdm.map (algebraMap k R))).mul (hfi.pow B.eDen)
          have he : B.deg + (B.eDen * (coverDeg j + coverDeg m) - B.deg) +
              coverDeg i * B.eDen = B.eDen * (coverDeg i + coverDeg j + coverDeg m) := by
            have hle0 := B.hdeg_le; rw [Nat.add_sub_of_le hle0]; ring
          rwa [he] at h)) := by
    exact (ymap_comp (Y := hypScheme hF') _ _ _).trans
      (quotSec_res_eq hF' (hfj.mul hfm) hf3 B.eDen B.eDen _ _ _ hWf3 ⟨0, by dsimp [f3]; ring⟩)
  have h3 : (hypScheme hF').presheaf.map (homOfLE hWim).op
      (strictUnit k i m (lt_trans hij hjm)).1 =
      (hypScheme hF').presheaf.map (homOfLE hWf3).op
        (quotSec hF' hf3 D.eDen (p := nD * mapI D.denMul * fj ^ D.eDen) (by
          have h := (hnD.mul (D.hdm.map (algebraMap k R))).mul (hfj.pow D.eDen)
          have he : D.deg + (D.eDen * (coverDeg i + coverDeg m) - D.deg) +
              coverDeg j * D.eDen = D.eDen * (coverDeg i + coverDeg j + coverDeg m) := by
            have hle0 := D.hdeg_le; rw [Nat.add_sub_of_le hle0]; ring
          rwa [he] at h)) := by
    exact (ymap_comp (Y := hypScheme hF') _ _ _).trans
      (quotSec_res_eq hF' (hfi.mul hfm) hf3 D.eDen D.eDen _ _ _ hWf3 ⟨0, by dsimp [f3]; ring⟩)
  rw [h1, h2, h3]
  refine (RingHom.map_mul ((hypScheme hF').presheaf.map (homOfLE hWf3).op).hom _ _).symm.trans ?_
  refine (congrArg ((hypScheme hF').presheaf.map (homOfLE hWf3).op).hom
    (quotSec_mul hF' hf3 _ _ _ _)).trans ?_
  refine quotSec_res_eq hF' hf3 hf3 (A.eDen + B.eDen) D.eDen _ _ hWf3 hWf3 ?_
  rcases cocycleTriple_dual (strictSpec_triple k i j m hij hjm) with ⟨Q, hQ⟩
  have hdA : mapI A.den * mapI A.denMul = (fi * fj) ^ A.eDen := by
    rw [← map_mul, A.den_eq, map_pow, map_mul, hcov i, hcov j]
  have hdB : mapI B.den * mapI B.denMul = (fj * fm) ^ B.eDen := by
    rw [← map_mul, B.den_eq, map_pow, map_mul, hcov j, hcov m]
  have hdD : mapI D.den * mapI D.denMul = (fi * fm) ^ D.eDen := by
    rw [← map_mul, D.den_eq, map_pow, map_mul, hcov i, hcov m]
  refine ⟨Q * mapI A.denMul * mapI B.denMul * mapI D.denMul *
    fm ^ A.eDen * fi ^ B.eDen * fj ^ D.eDen, ?_⟩
  have hkey : (nA * mapI A.denMul * fm ^ A.eDen * (nB * mapI B.denMul * fi ^ B.eDen)) *
        f3 ^ D.eDen -
      (nD * mapI D.denMul * fj ^ D.eDen) * f3 ^ (A.eDen + B.eDen) =
      (nA * nB * mapI D.den - nD * mapI A.den * mapI B.den) *
        (mapI A.denMul * mapI B.denMul * mapI D.denMul *
          fm ^ A.eDen * fi ^ B.eDen * fj ^ D.eDen) := by
    have hf3D : f3 ^ D.eDen = (mapI D.den * mapI D.denMul) * fj ^ D.eDen := by
      rw [hdD]; dsimp only [f3]; ring
    have hf3AB : f3 ^ (A.eDen + B.eDen) =
        (mapI A.den * mapI A.denMul) * fm ^ A.eDen *
          ((mapI B.den * mapI B.denMul) * fi ^ B.eDen) := by
      rw [pow_add, hdA, hdB]; dsimp only [f3]; ring
    rw [hf3D, hf3AB]; ring
  rw [hkey, hQ]; ring

private noncomputable def deformGUnit (k : Type u) [Field k] (i j : Fin 6) :
    (Γ(hypScheme (isHomog_deformF k), deformOpen k i ⊓ deformOpen k j))ˣ :=
  if h1 : i < j then strictUnit k i j h1
  else if h2 : j < i then
    Units.map ((hypScheme (isHomog_deformF k)).presheaf.map
      (homOfLE (show deformOpen k i ⊓ deformOpen k j ≤ deformOpen k j ⊓ deformOpen k i from
        le_inf inf_le_right inf_le_left)).op).hom.toMonoidHom (strictUnit k j i h2)⁻¹
  else 1

private lemma deformGUnit_diag (k : Type u) [Field k] (i : Fin 6) :
    (deformGUnit k i i).1 = 1 := by
  simp [deformGUnit]

private lemma deformGUnit_symm (k : Type u) [Field k] (i j : Fin 6)
    {W : (hypScheme (isHomog_deformF k)).Opens}
    (h1 : W ≤ deformOpen k i ⊓ deformOpen k j)
    (h2 : W ≤ deformOpen k j ⊓ deformOpen k i) :
    (hypScheme (isHomog_deformF k)).presheaf.map (homOfLE h1).op (deformGUnit k i j).1 *
      (hypScheme (isHomog_deformF k)).presheaf.map (homOfLE h2).op (deformGUnit k j i).1 = 1 := by
  by_cases hij : i < j
  · have hji : ¬ j < i := lt_asymm hij
    simp only [deformGUnit, dif_pos hij, dif_neg hji]
    change _ * (hypScheme _).presheaf.map _ ((hypScheme _).presheaf.map _ (strictUnit k i j hij).inv) = 1
    rw [ymap_comp, ← map_mul, (strictUnit k i j hij).val_inv, map_one]
  · by_cases hji : j < i
    · simp only [deformGUnit, dif_neg hij, dif_pos hji]
      change (hypScheme _).presheaf.map _ ((hypScheme _).presheaf.map _ (strictUnit k j i hji).inv) * _ = 1
      rw [ymap_comp, ← map_mul, (strictUnit k j i hji).inv_val, map_one]
    · simp only [deformGUnit, dif_neg hij, dif_neg hji, Units.val_one, map_one, mul_one]

private lemma deformGUnit_cocycle_gen (k : Type u) [Field k] (i j m : Fin 6)
    {W : (hypScheme (isHomog_deformF k)).Opens}
    (hWij : W ≤ deformOpen k i ⊓ deformOpen k j)
    (hWjm : W ≤ deformOpen k j ⊓ deformOpen k m)
    (hWim : W ≤ deformOpen k i ⊓ deformOpen k m) :
    (hypScheme (isHomog_deformF k)).presheaf.map (homOfLE hWij).op (deformGUnit k i j).1 *
      (hypScheme (isHomog_deformF k)).presheaf.map (homOfLE hWjm).op (deformGUnit k j m).1 =
    (hypScheme (isHomog_deformF k)).presheaf.map (homOfLE hWim).op (deformGUnit k i m).1 := by
  let P : Fin 6 → Fin 6 → Fin 6 → Prop := fun a b c =>
    ∀ (ha : W ≤ deformOpen k a ⊓ deformOpen k b)
      (hb : W ≤ deformOpen k b ⊓ deformOpen k c)
      (hc : W ≤ deformOpen k a ⊓ deformOpen k c),
      (hypScheme (isHomog_deformF k)).presheaf.map (homOfLE ha).op (deformGUnit k a b).1 *
        (hypScheme (isHomog_deformF k)).presheaf.map (homOfLE hb).op (deformGUnit k b c).1 =
      (hypScheme (isHomog_deformF k)).presheaf.map (homOfLE hc).op (deformGUnit k a c).1
  have hstrict : ∀ {a b c}, a < b → b < c → P a b c := by
    intro a b c hab hbc ha hb hc
    have hac : a < c := lt_trans hab hbc
    simp only [deformGUnit, dif_pos hab, dif_pos hbc, dif_pos hac]
    exact strictUnit_triple k _ _ _ hab hbc ha hb hc
  have hswap23 : ∀ {a b c}, P a b c → P a c b := by
    intro a b c h ha hb hc
    have hcb : W ≤ deformOpen k b ⊓ deformOpen k c := le_inf (hb.trans inf_le_right) (hb.trans inf_le_left)
    have h1 := congrArg
      (· * (hypScheme (isHomog_deformF k)).presheaf.map (homOfLE hb).op (deformGUnit k c b).1)
      (h hc hcb ha)
    rw [mul_assoc, deformGUnit_symm k _ _ hcb hb, mul_one] at h1
    exact h1.symm
  have hswap12 : ∀ {a b c}, P a b c → P b a c := by
    intro a b c h ha hb hc
    have hab : W ≤ deformOpen k a ⊓ deformOpen k b := le_inf (ha.trans inf_le_right) (ha.trans inf_le_left)
    have h1 := congrArg
      ((hypScheme (isHomog_deformF k)).presheaf.map (homOfLE ha).op (deformGUnit k b a).1 * ·)
      (h hab hc hb)
    rw [← mul_assoc, deformGUnit_symm k _ _ ha hab, one_mul] at h1
    exact h1.symm
  by_cases hij : i = j
  · subst hij; rw [deformGUnit_diag, map_one, one_mul]
  · by_cases hjm : j = m
    · subst hjm; rw [deformGUnit_diag, map_one, mul_one]
    · by_cases him : i = m
      · subst him; rw [deformGUnit_diag, map_one]; exact deformGUnit_symm k i j hWij hWjm
      · have hord : (i < j ∧ j < m) ∨ (i < m ∧ m < j) ∨ (j < i ∧ i < m) ∨
            (j < m ∧ m < i) ∨ (m < i ∧ i < j) ∨ (m < j ∧ j < i) := by omega
        rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hstrict h1 h2 hWij hWjm hWim
        · exact hswap23 (hstrict h1 h2) hWij hWjm hWim
        · exact hswap12 (hstrict h1 h2) hWij hWjm hWim
        · exact hswap12 (hswap23 (hstrict h1 h2)) hWij hWjm hWim
        · exact hswap23 (hswap12 (hstrict h1 h2)) hWij hWjm hWim
        · exact hswap12 (hswap23 (hswap12 (hstrict h1 h2))) hWij hWjm hWim

private noncomputable def deformCocycle (k : Type u) [Field k] : CocycleData (deformOpen k) where
  g := deformGUnit k
  diag := deformGUnit_diag k
  cocycle i j m := deformGUnit_cocycle_gen k i j m _ _ _

private lemma specialFiber_preimage_deformOpen (k : Type u) [Field k] (i : Fin 6) :
    specialFiberInclusion k ⁻¹ᵁ deformOpen k i =
      hypOpen (isHomog_quarticF k) (coverPoly k i) := by
  let _ := quotGradedAlgebra (isHomog_deformF k)
  let _ := quotGradedAlgebra (isHomog_quarticF k)
  have hcov : MvPolynomial.map (TrivSqZeroExt.fstHom k k k).toRingHom
      (coverPoly (DualNumber k) i) = coverPoly k i := by
    fin_cases i <;> simp [coverPoly, uPoly, vPoly, x0, x1, x2, x3]
  refine (Proj.map_preimage_basicOpen _ _ _).trans ?_
  congr 1
  change Ideal.Quotient.mk _
    (MvPolynomial.map (TrivSqZeroExt.fstHom k k k).toRingHom (coverPoly (DualNumber k) i)) = _
  rw [hcov]

private lemma specialFiber_app_strictUnit (k : Type u) [Field k] (i j : Fin 6) (hij : i < j) :
    let hF0 := isHomog_quarticF k
    let _ := quotGradedAlgebra hF0
    let T := strictSpec k i j hij
    let fij := coverPoly k i * coverPoly k j
    have hfij : fij.IsHomogeneous (coverDeg i + coverDeg j) :=
      (isHomog_coverPoly k i).mul (isHomog_coverPoly k j)
    have hnum0 : (T.n0 * T.denMul).IsHomogeneous (T.eDen * (coverDeg i + coverDeg j)) := by
      have h := T.hn0.mul T.hdm
      rwa [Nat.add_sub_of_le T.hdeg_le] at h
    have hle : specialFiberInclusion k ⁻¹ᵁ (deformOpen k i ⊓ deformOpen k j) ≤
        hypOpen hF0 fij := by
      intro x hx
      rw [basicOpen_cov_mul hF0 i j]
      exact ⟨(specialFiber_preimage_deformOpen k i) ▸ hx.1,
        (specialFiber_preimage_deformOpen k j) ▸ hx.2⟩
    (specialFiberInclusion k).app (deformOpen k i ⊓ deformOpen k j) (strictUnit k i j hij).1 =
      (hypScheme hF0).presheaf.map (homOfLE hle).op (quotSec hF0 hfij T.eDen hnum0) := by
  intro hF0 _ T fij hfij hnum0 hle
  let R := DualNumber k
  let hF' := isHomog_deformF k
  let _ := quotGradedAlgebra hF'
  let aug : R →+* k := (TrivSqZeroExt.fstHom k k k).toRingHom
  let mapI : P4 k →+* P4 R := MvPolynomial.map (algebraMap k R)
  let fij' : P4 R := coverPoly R i * coverPoly R j
  have hle' : deformOpen k i ⊓ deformOpen k j ≤
      Proj.basicOpen (quotSub (deformF k)) (Ideal.Quotient.mk _ fij') :=
    le_of_eq (basicOpen_cov_mul hF' i j).symm
  have hnat := congrArg
    (· ((Proj.awayToSection (quotSub (deformF k)) (Ideal.Quotient.mk _ fij'))
      (HomogeneousLocalization.mk (quotND (deformF k)
        ((isHomog_coverPoly R i).mul (isHomog_coverPoly R j)) T.eDen (p :=
          (mapI T.n0 + C (DualNumber.eps : R) * mapI T.n1) * mapI T.denMul) (by
          have hnR : (mapI T.n0 + C (DualNumber.eps : R) * mapI T.n1).IsHomogeneous T.deg :=
            (T.hn0.map _).add (by simpa using (isHomogeneous_C _ _).mul (T.hn1.map _))
          have h := hnR.mul (T.hdm.map (algebraMap k R))
          rwa [Nat.add_sub_of_le T.hdeg_le] at h)))))
    ((specialFiberInclusion k).naturality (homOfLE hle').op)
  change (specialFiberInclusion k).app (deformOpen k i ⊓ deformOpen k j) (strictUnit k i j hij).1 =
    (hypScheme hF0).presheaf.map _ ((specialFiberInclusion k).app _ _) at hnat
  have hnumR : IsHomogeneous ((mapI T.n0 + C (DualNumber.eps : R) * mapI T.n1) * mapI T.denMul)
      (T.eDen * (coverDeg i + coverDeg j)) := by
    have hnR : IsHomogeneous (mapI T.n0 + C (DualNumber.eps : R) * mapI T.n1) T.deg :=
      (T.hn0.map _).add (by simpa using (isHomogeneous_C _ _).mul (T.hn1.map _))
    have h := hnR.mul (T.hdm.map (algebraMap k R))
    rwa [Nat.add_sub_of_le T.hdeg_le] at h
  have hpma := projMap_app_awayToSection
    (modGradedHom aug hF' hF0 (deformF_map_fst k))
    (specialFiber_irr_le k)
    (Ideal.Quotient.mk _ fij')
    (HomogeneousLocalization.mk (quotND (deformF k)
      ((isHomog_coverPoly R i).mul (isHomog_coverPoly R j)) T.eDen hnumR))
  refine hnat.trans ((congrArg _ hpma).trans ((ymap_comp (Y := hypScheme hF0) _ _ _).trans ?_))
  have hfst_mapI : ∀ p : P4 k, MvPolynomial.map aug (mapI p) = p := fun p => by
    dsimp only [mapI]; rw [MvPolynomial.map_map]
    rw [show aug.comp (algebraMap k R) = RingHom.id k from RingHom.ext fun _ => rfl,
      MvPolynomial.map_id]
  have hfst_eps : MvPolynomial.map aug (C (DualNumber.eps : R) : P4 R) = 0 := by
    rw [map_C]; change C (0 : k) = 0; rw [map_zero]
  have hcov : ∀ a : Fin 6, MvPolynomial.map aug (coverPoly R a) = coverPoly k a := fun a => by
    fin_cases a <;> simp [coverPoly, uPoly, vPoly, x0, x1, x2, x3]
  have hfij_eq : MvPolynomial.map aug fij' = fij := by
    dsimp only [fij', fij]; rw [map_mul, hcov i, hcov j]
  have hnum_eq : MvPolynomial.map aug
      ((mapI T.n0 + C (DualNumber.eps : R) * mapI T.n1) * mapI T.denMul) =
      T.n0 * T.denMul := by
    rw [map_mul, map_add, map_mul, hfst_mapI, hfst_mapI, hfst_mapI, hfst_eps, zero_mul, add_zero]
  let nd0_k : HomogeneousLocalization.NumDenSameDeg (quotSub (quarticF k))
      (Submonoid.powers ((modGradedHom aug hF' hF0 (deformF_map_fst k))
        (Ideal.Quotient.mk _ fij'))) :=
    { deg := T.eDen * (coverDeg i + coverDeg j)
      num := ⟨Ideal.Quotient.mk _ (T.n0 * T.denMul), ⟨_, hnum0, rfl⟩⟩
      den := ⟨Ideal.Quotient.mk _ (fij ^ T.eDen),
        ⟨_, by simpa [mul_comm] using hfij.pow T.eDen, rfl⟩⟩
      den_mem := ⟨T.eDen, by
        change (Ideal.Quotient.mk _ (MvPolynomial.map aug fij')) ^ T.eDen =
          Ideal.Quotient.mk _ (fij ^ T.eDen)
        rw [hfij_eq, map_pow]⟩ }
  have haw : HomogeneousLocalization.Away.map
      (modGradedHom aug hF' hF0 (deformF_map_fst k)) (Ideal.Quotient.mk _ fij')
      (HomogeneousLocalization.mk (quotND (deformF k)
        ((isHomog_coverPoly R i).mul (isHomog_coverPoly R j)) T.eDen hnumR)) =
      HomogeneousLocalization.mk nd0_k := by
    apply HomogeneousLocalization.val_injective
    change Localization.mk (Ideal.Quotient.mk _ (MvPolynomial.map aug _)) _ =
      Localization.mk (Ideal.Quotient.mk _ (T.n0 * T.denMul)) _
    rw [hnum_eq]; congr 1; apply Subtype.ext
    change Ideal.Quotient.mk _ (MvPolynomial.map aug (fij' ^ T.eDen)) = _
    rw [map_pow, hfij_eq]
  rw [haw]
  exact awayToSection_res_eq (quotSub (quarticF k)) _ hle _ (quotND _ hfij T.eDen hnum0) rfl

private noncomputable def specialSection (k : Type u) [Field k] :
    CocycleSec ((deformCocycle k).comap (specialFiberInclusion k)) ⊤ := by
  let hF0 := isHomog_quarticF k
  let _ := quotGradedAlgebra hF0
  let ι := specialFiberInclusion k
  have hle : ∀ i : Fin 6, ⊤ ⊓ ι ⁻¹ᵁ deformOpen k i ≤
      hypOpen hF0 (coverPoly k i) :=
    fun i => inf_le_right.trans (le_of_eq (specialFiber_preimage_deformOpen k i))
  let sval : ∀ i : Fin 6, Γ(hypScheme hF0, ⊤ ⊓ ι ⁻¹ᵁ deformOpen k i) := fun i =>
    (hypScheme hF0).presheaf.map (homOfLE (hle i)).op
      (quotSec hF0 (isHomog_coverPoly k i) 1
        (by rw [one_mul]; exact isHomog_secNum k i))
  have hstrict : ∀ (i j : Fin 6) (hij : i < j),
      (hypScheme hF0).presheaf.map (homOfLE (inf_le_inf_left ⊤ inf_le_left)).op (sval i) =
        (hypScheme hF0).presheaf.map (homOfLE inf_le_right).op
          (((deformCocycle k).comap ι).g i j).1 *
        (hypScheme hF0).presheaf.map (homOfLE (inf_le_inf_left ⊤ inf_le_right)).op (sval j) := by
    intro i j hij
    let T := strictSpec k i j hij
    let fij := coverPoly k i * coverPoly k j
    have hfij : fij.IsHomogeneous (coverDeg i + coverDeg j) :=
      (isHomog_coverPoly k i).mul (isHomog_coverPoly k j)
    have hWij : (⊤ : (hypScheme hF0).Opens) ⊓ (ι ⁻¹ᵁ deformOpen k i ⊓ ι ⁻¹ᵁ deformOpen k j) ≤
        hypOpen hF0 fij := by
      intro x hx
      rw [basicOpen_cov_mul hF0 i j]
      exact ⟨(specialFiber_preimage_deformOpen k i) ▸ hx.2.1,
        (specialFiber_preimage_deformOpen k j) ▸ hx.2.2⟩
    have hg : (((deformCocycle k).comap ι).g i j).1 =
        ι.app (deformOpen k i ⊓ deformOpen k j) (strictUnit k i j hij).1 := by
      change ι.app _ (deformGUnit k i j).1 = _; simp [deformGUnit, dif_pos hij]
    have hsi0 : (hypScheme hF0).presheaf.map (homOfLE (inf_le_inf_left ⊤ inf_le_left)).op (sval i) =
        (hypScheme hF0).presheaf.map (homOfLE hWij).op
          (quotSec hF0 hfij 1 (p := secNum k i * coverPoly k j)
            (by rw [one_mul]; exact (isHomog_secNum k i).mul (isHomog_coverPoly k j))) :=
      (ymap_comp _ _ _).trans (quotSec_res_eq hF0 _ hfij 1 1 _ _ _ hWij ⟨0, by dsimp [fij]; ring⟩)
    have hsj0 : (hypScheme hF0).presheaf.map (homOfLE (inf_le_inf_left ⊤ inf_le_right)).op (sval j) =
        (hypScheme hF0).presheaf.map (homOfLE hWij).op
          (quotSec hF0 hfij 1 (p := secNum k j * coverPoly k i)
            (by rw [one_mul, add_comm]; exact (isHomog_secNum k j).mul (isHomog_coverPoly k i))) :=
      (ymap_comp _ _ _).trans (quotSec_res_eq hF0 _ hfij 1 1 _ _ _ hWij ⟨0, by dsimp [fij]; ring⟩)
    have hnum0_ij : IsHomogeneous (T.n0 * T.denMul) (T.eDen * (coverDeg i + coverDeg j)) := by
      have h := T.hn0.mul T.hdm; rwa [Nat.add_sub_of_le T.hdeg_le] at h
    have hgc : (hypScheme hF0).presheaf.map
        (homOfLE (inf_le_right : (⊤ : (hypScheme hF0).Opens) ⊓
          (ι ⁻¹ᵁ deformOpen k i ⊓ ι ⁻¹ᵁ deformOpen k j) ≤
          ι ⁻¹ᵁ deformOpen k i ⊓ ι ⁻¹ᵁ deformOpen k j)).op
        (((deformCocycle k).comap ι).g i j).1 =
        (hypScheme hF0).presheaf.map (homOfLE hWij).op (quotSec hF0 hfij T.eDen hnum0_ij) := by
      rw [hg, specialFiber_app_strictUnit k i j hij]
      exact ymap_comp (Y := hypScheme hF0) _ _ _
    rw [hsi0, hsj0, hgc]
    refine Eq.trans ?_
      (RingHom.map_mul ((hypScheme hF0).presheaf.map (homOfLE hWij).op).hom _ _)
    rw [quotSec_mul]
    refine quotSec_res_eq hF0 hfij hfij 1 (T.eDen + 1) _ _ hWij hWij ?_
    rcases secNum_compat k i j hij with ⟨q, hq⟩
    refine ⟨q * T.denMul * fij, ?_⟩
    rw [pow_add, pow_one, ← T.den_eq]
    dsimp only [fij]
    linear_combination hq * (T.denMul * (coverPoly k i * coverPoly k j))
  refine ⟨sval, fun i j => ?_⟩
  by_cases hij : i < j
  · exact hstrict i j hij
  · by_cases hji : j < i
    · have hswap : (⊤ : (hypScheme hF0).Opens) ⊓ (ι ⁻¹ᵁ deformOpen k i ⊓ ι ⁻¹ᵁ deformOpen k j) ≤
          ⊤ ⊓ (ι ⁻¹ᵁ deformOpen k j ⊓ ι ⁻¹ᵁ deformOpen k i) :=
        inf_le_inf_left ⊤ (le_inf inf_le_right inf_le_left)
      have hs := congrArg ((hypScheme hF0).presheaf.map (homOfLE hswap).op) (hstrict j i hji)
      rw [map_mul, ymap_comp, ymap_comp, ymap_comp] at hs
      have hsym : (hypScheme hF0).presheaf.map (homOfLE inf_le_right).op
          (((deformCocycle k).comap ι).g i j).1 *
          (hypScheme hF0).presheaf.map (homOfLE (hswap.trans inf_le_right)).op
            (((deformCocycle k).comap ι).g j i).1 = 1 := by
        have h1 := ((deformCocycle k).comap ι).cocycle i j i
        rw [((deformCocycle k).comap ι).diag, map_one] at h1
        have h2 := congrArg ((hypScheme hF0).presheaf.map (homOfLE
          (show (⊤ : (hypScheme hF0).Opens) ⊓ (ι ⁻¹ᵁ deformOpen k i ⊓ ι ⁻¹ᵁ deformOpen k j) ≤
            ι ⁻¹ᵁ deformOpen k i ⊓ ι ⁻¹ᵁ deformOpen k j ⊓ ι ⁻¹ᵁ deformOpen k i from
            le_inf inf_le_right (inf_le_right.trans inf_le_left))).op) h1
        rwa [map_mul, map_one, ymap_comp, ymap_comp] at h2
      let gij := (hypScheme hF0).presheaf.map
        (homOfLE (inf_le_right : (⊤ : (hypScheme hF0).Opens) ⊓
          (ι ⁻¹ᵁ deformOpen k i ⊓ ι ⁻¹ᵁ deformOpen k j) ≤ _)).op
        (((deformCocycle k).comap ι).g i j).1
      let gji := (hypScheme hF0).presheaf.map (homOfLE (hswap.trans inf_le_right)).op
        (((deformCocycle k).comap ι).g j i).1
      let si := (hypScheme hF0).presheaf.map
        (homOfLE (hswap.trans (inf_le_inf_left ⊤ inf_le_right))).op (sval i)
      let sj := (hypScheme hF0).presheaf.map
        (homOfLE (hswap.trans (inf_le_inf_left ⊤ inf_le_left))).op (sval j)
      have hs' : sj = gji * si := hs
      have hsym' : gij * gji = 1 := hsym
      change si = gij * sj
      rw [hs', ← mul_assoc, hsym', one_mul]
    · have heq : i = j := by omega
      subst heq
      rw [((deformCocycle k).comap ι).diag, map_one, one_mul]

private lemma specialSection_ne_zero (k : Type u) [Field k] :
    (specialSection k :
      (cocycleModule ((deformCocycle k).comap (specialFiberInclusion k))).val.obj (op ⊤)) ≠ 0 := by
  let hF0 := isHomog_quarticF k
  let _ := quotGradedAlgebra hF0
  intro h0
  have hv0 : (specialSection k).val 0 = 0 :=
    congrArg (fun z : CocycleSec _ ⊤ => z.val 0) h0
  have heq : hypOpen hF0 (coverPoly k 0) ≤
      ⊤ ⊓ specialFiberInclusion k ⁻¹ᵁ deformOpen k 0 :=
    le_inf le_top (le_of_eq (specialFiber_preimage_deformOpen k 0).symm)
  have h1 := congrArg ((hypScheme hF0).presheaf.map (homOfLE heq).op) hv0
  dsimp only [specialSection] at h1
  rw [map_zero, ymap_comp, ymap_id] at h1
  have hone : quotSec hF0 (isHomog_coverPoly k 0) 1
      (by rw [one_mul]; exact isHomog_secNum k 0) =
      quotSec hF0 (isHomog_coverPoly k 0) 0
        (by rw [zero_mul]; exact isHomogeneous_one (Fin 4) k) :=
    (ymap_id le_rfl _).symm.trans
      ((quotSec_res_eq hF0 (isHomog_coverPoly k 0) (isHomog_coverPoly k 0) 1 0 _ _ le_rfl le_rfl
        ⟨0, by simp [secNum, coverPoly]⟩).trans (ymap_id le_rfl _))
  rw [hone, quotSec_one] at h1
  rcases quartic_basicOpen0_nonempty k with ⟨pt⟩
  have _ : pt.1.asHomogeneousIdeal.toIdeal.IsPrime := pt.1.isPrime
  have hsub : Subsingleton
      (HomogeneousLocalization.AtPrime (quotSub (quarticF k)) pt.1.asHomogeneousIdeal.toIdeal) :=
    subsingleton_of_zero_eq_one (congrArg (fun s => s.1 pt) h1.symm)
  have hpt : (1 : HomogeneousLocalization.AtPrime (quotSub (quarticF k))
      pt.1.asHomogeneousIdeal.toIdeal) = 0 := Subsingleton.elim 1 0
  have hval := congrArg HomogeneousLocalization.val hpt
  rw [HomogeneousLocalization.val_one, HomogeneousLocalization.val_zero] at hval
  have _ : Nontrivial (Localization.AtPrime pt.1.asHomogeneousIdeal.toIdeal) :=
    IsLocalization.AtPrime.nontrivial _ pt.1.asHomogeneousIdeal.toIdeal
  exact one_ne_zero hval

private lemma global_unit_poly (k : Type u) [Field k]
    (c : (Γ(hypScheme (isHomog_quarticF k), ⊤))ˣ) :
    let hF0 := isHomog_quarticF k
    ∃ (p2 p3 p2' qu q : ℕ) (C2 C3 C2' Hu Hc : P4 k)
      (hC2 : C2.IsHomogeneous (p2 * coverDeg 2))
      (hC3 : C3.IsHomogeneous (p3 * coverDeg 3)),
      (hypScheme hF0).presheaf.map (homOfLE (le_top : hypOpen hF0 (coverPoly k 2) ≤ ⊤)).op c.1 =
        quotSec hF0 (isHomog_coverPoly k 2) p2 hC2 ∧
      (hypScheme hF0).presheaf.map (homOfLE (le_top : hypOpen hF0 (coverPoly k 3) ≤ ⊤)).op c.1 =
        quotSec hF0 (isHomog_coverPoly k 3) p3 hC3 ∧
      coverPoly k 2 ^ qu * (C2 * C2' - coverPoly k 2 ^ (p2 + p2')) = Hu * quarticF k ∧
      (coverPoly k 2 * coverPoly k 3) ^ q *
        (C2 * coverPoly k 3 ^ p3 - C3 * coverPoly k 2 ^ p2) = Hc * quarticF k := by
  intro hF0
  let c2s : Γ(hypScheme hF0, hypOpen hF0 (coverPoly k 2)) :=
    (hypScheme hF0).presheaf.map (homOfLE le_top).op c.1
  let c2i : Γ(hypScheme hF0, hypOpen hF0 (coverPoly k 2)) :=
    (hypScheme hF0).presheaf.map (homOfLE le_top).op c.inv
  let c3s : Γ(hypScheme hF0, hypOpen hF0 (coverPoly k 3)) :=
    (hypScheme hF0).presheaf.map (homOfLE le_top).op c.1
  rcases quotSec_surj hF0 (isHomog_coverPoly k 2) (coverDeg_pos 2) c2s with ⟨p2, C2, hC2, hc2⟩
  rcases quotSec_surj hF0 (isHomog_coverPoly k 2) (coverDeg_pos 2) c2i with ⟨p2', C2', hC2', hc2i⟩
  rcases quotSec_surj hF0 (isHomog_coverPoly k 3) (coverDeg_pos 3) c3s with ⟨p3, C3, hC3, hc3⟩
  have hm : quotSec hF0 (isHomog_coverPoly k 2) p2 hC2 *
      quotSec hF0 (isHomog_coverPoly k 2) p2' hC2' =
      quotSec hF0 (isHomog_coverPoly k 2) 0
        (by rw [zero_mul]; exact isHomogeneous_one (Fin 4) k) := by
    rw [← hc2, ← hc2i, quotSec_one]; dsimp only [c2s, c2i]
    rw [← map_mul, c.val_inv, map_one]
  rw [quotSec_mul] at hm
  rcases quotSec_eq_imp hF0 (isHomog_coverPoly k 2) (coverDeg_pos 2) (p2 + p2') 0 _ _ hm with
    ⟨qu, Hu, hHu⟩
  let f23 := coverPoly k 2 * coverPoly k 3
  have hf23 : f23.IsHomogeneous (coverDeg 2 + coverDeg 3) :=
    (isHomog_coverPoly k 2).mul (isHomog_coverPoly k 3)
  have hle2 : hypOpen hF0 f23 ≤ hypOpen hF0 (coverPoly k 2) :=
    (le_of_eq (basicOpen_cov_mul hF0 2 3)).trans inf_le_left
  have hle3 : hypOpen hF0 f23 ≤ hypOpen hF0 (coverPoly k 3) :=
    (le_of_eq (basicOpen_cov_mul hF0 2 3)).trans inf_le_right
  have heq : (hypScheme hF0).presheaf.map (homOfLE hle2).op c2s =
      (hypScheme hF0).presheaf.map (homOfLE hle3).op c3s :=
    (ymap_comp hle2 le_top c.1).trans (ymap_comp hle3 le_top c.1).symm
  rw [hc2, hc3] at heq
  have hl : (hypScheme hF0).presheaf.map (homOfLE hle2).op
      (quotSec hF0 (isHomog_coverPoly k 2) p2 hC2) =
      quotSec hF0 hf23 p2 (p := C2 * coverPoly k 3 ^ p2)
        (by
          rw [mul_add]
          exact hC2.mul (by simpa [mul_comm] using (isHomog_coverPoly k 3).pow p2)) :=
    (quotSec_res_eq hF0 _ hf23 p2 p2 _ _ hle2 le_rfl ⟨0, by dsimp [f23]; ring⟩).trans
      (ymap_id le_rfl _)
  have hr : (hypScheme hF0).presheaf.map (homOfLE hle3).op
      (quotSec hF0 (isHomog_coverPoly k 3) p3 hC3) =
      quotSec hF0 hf23 p3 (p := C3 * coverPoly k 2 ^ p3)
        (by
          rw [mul_add, add_comm]
          exact hC3.mul (by simpa [mul_comm] using (isHomog_coverPoly k 2).pow p3)) :=
    (quotSec_res_eq hF0 _ hf23 p3 p3 _ _ hle3 le_rfl ⟨0, by dsimp [f23]; ring⟩).trans
      (ymap_id le_rfl _)
  rw [hl, hr] at heq
  rcases quotSec_eq_imp hF0 hf23 (by dsimp [coverDeg]; omega) p2 p3 _ _ heq with ⟨q0, Hc, hHc⟩
  have hHc' : f23 ^ (q0 + p2 + p3) *
      (C2 * coverPoly k 3 ^ p3 - C3 * coverPoly k 2 ^ p2) =
      (coverPoly k 2 ^ p2 * coverPoly k 3 ^ p3 * Hc) * quarticF k := by
    have hmul := congrArg (coverPoly k 2 ^ p2 * coverPoly k 3 ^ p3 * ·) hHc
    dsimp only [f23] at hmul ⊢
    simp only [pow_add, mul_pow] at hmul ⊢
    linear_combination hmul
  exact ⟨p2, p3, p2', qu, q0 + p2 + p3, C2, C3, C2', Hu,
    coverPoly k 2 ^ p2 * coverPoly k 3 ^ p3 * Hc, hC2, hC3, hc2, hc3,
    by simpa only [pow_zero, mul_one, one_mul] using hHu, hHc'⟩

private lemma scheme_app_res_mul {X X' : Scheme.{u}} (f : X ⟶ X')
    {U1 : X'.Opens} {V : X.Opens} (hU : U1 ≤ ⊤ ⊓ U1) (hV : V ≤ f ⁻¹ᵁ U1)
    (s : Γ(X', ⊤ ⊓ U1)) (t : Γ(X', U1)) (c : Γ(X, ⊤)) (w : Γ(X, ⊤ ⊓ f ⁻¹ᵁ U1))
    (hs : X'.presheaf.map (homOfLE hU).op s = t)
    (hfs : f.app (⊤ ⊓ U1) s = X.presheaf.map (homOfLE le_top).op c * w) :
    X.presheaf.map (homOfLE hV).op (f.app U1 t) =
      X.presheaf.map (homOfLE le_top).op c *
        X.presheaf.map (homOfLE (le_inf le_top hV)).op w := by
  have hpre : f ⁻¹ᵁ U1 ≤ f ⁻¹ᵁ (⊤ ⊓ U1) := fun _ hx => hU hx
  have hnat := congrArg (fun g => X.presheaf.map (homOfLE hV).op (g s))
    (f.naturality (homOfLE hU).op)
  change X.presheaf.map (homOfLE hV).op (f.app U1 (X'.presheaf.map (homOfLE hU).op s)) =
    X.presheaf.map (homOfLE hV).op
      (X.presheaf.map (homOfLE hpre).op (f.app (⊤ ⊓ U1) s)) at hnat
  rw [hs, hfs] at hnat
  refine hnat.trans ((ymap_comp hV hpre _).trans ?_)
  refine (RingHom.map_mul (X.presheaf.map (homOfLE (hV.trans hpre)).op).hom _ _).trans ?_
  exact congrArg₂ (· * ·) (ymap_comp (hV.trans hpre) le_top c) rfl

private lemma special_fiber_sec_poly (k : Type u) [Field k] (m : Fin 6)
    (c1 : Γ(hypScheme (isHomog_quarticF k), ⊤))
    (sm' : Γ(hypScheme (isHomog_deformF k), ⊤ ⊓ deformOpen k m))
    (hc_m : (specialFiberInclusion k).app (⊤ ⊓ deformOpen k m) sm' =
      (hypScheme (isHomog_quarticF k)).presheaf.map (homOfLE le_top).op c1 *
        (specialSection k).val m)
    {pm : ℕ} {Cm : P4 k} (hCm : Cm.IsHomogeneous (pm * coverDeg m))
    (hcm : (hypScheme (isHomog_quarticF k)).presheaf.map
      (homOfLE (le_top : hypOpen (isHomog_quarticF k) (coverPoly k m) ≤ ⊤)).op c1 =
      quotSec (isHomog_quarticF k) (isHomog_coverPoly k m) pm hCm)
    {am : ℕ} {Sm : P4 (DualNumber k)} (hSm : Sm.IsHomogeneous (am * coverDeg m))
    (hsm : (hypScheme (isHomog_deformF k)).presheaf.map
      (homOfLE (le_inf le_top le_rfl : deformOpen k m ≤ ⊤ ⊓ deformOpen k m)).op sm' =
      quotSec (isHomog_deformF k) (isHomog_coverPoly (DualNumber k) m) am hSm) :
    ∃ (rm : ℕ) (Hm : P4 k),
      coverPoly k m ^ rm *
        (MvPolynomial.map (TrivSqZeroExt.fstHom k k k).toRingHom Sm * coverPoly k m ^ (pm + 1) -
          Cm * secNum k m * coverPoly k m ^ am) = Hm * quarticF k := by
  let R := DualNumber k
  let hF0 := isHomog_quarticF k
  let hF' := isHomog_deformF k
  let _ := quotGradedAlgebra hF0
  let _ := quotGradedAlgebra hF'
  let ι := specialFiberInclusion k
  let aug : R →+* k := (TrivSqZeroExt.fstHom k k k).toRingHom
  have hle' : deformOpen k m ≤ ⊤ ⊓ deformOpen k m := le_inf le_top le_rfl
  have hVm : hypOpen hF0 (coverPoly k m) ≤ ι ⁻¹ᵁ deformOpen k m :=
    le_of_eq (specialFiber_preimage_deformOpen k m).symm
  have hnat : (hypScheme hF0).presheaf.map (homOfLE hVm).op
      (ι.app (deformOpen k m) (quotSec hF' (isHomog_coverPoly R m) am hSm)) =
      (hypScheme hF0).presheaf.map (homOfLE le_top).op c1 *
      (hypScheme hF0).presheaf.map (homOfLE (le_inf le_top hVm)).op
        ((specialSection k).val m) :=
    scheme_app_res_mul ι hle' hVm sm' _ c1 ((specialSection k).val m) hsm hc_m
  have hcovm : MvPolynomial.map aug (coverPoly R m) = coverPoly k m := by
    fin_cases m <;> simp [coverPoly, uPoly, vPoly, x0, x1, x2, x3]
  have hlhs : (hypScheme hF0).presheaf.map (homOfLE hVm).op
      (ι.app (deformOpen k m) (quotSec hF' (isHomog_coverPoly R m) am hSm)) =
      quotSec hF0 (isHomog_coverPoly k m) am (hSm.map aug) := by
    have hpma := projMap_app_awayToSection
      (modGradedHom aug hF' hF0 (deformF_map_fst k)) (specialFiber_irr_le k)
      (Ideal.Quotient.mk _ (coverPoly R m))
      (HomogeneousLocalization.mk (quotND (deformF k) (isHomog_coverPoly R m) am hSm))
    exact (congrArg _ hpma).trans ((ymap_comp (Y := hypScheme hF0) _ _ _).trans (by
      let ndm_k : HomogeneousLocalization.NumDenSameDeg (quotSub (quarticF k))
          (Submonoid.powers ((modGradedHom aug hF' hF0 (deformF_map_fst k))
            (Ideal.Quotient.mk _ (coverPoly R m)))) :=
        { deg := am * coverDeg m
          num := ⟨Ideal.Quotient.mk _ (MvPolynomial.map aug Sm), ⟨_, hSm.map aug, rfl⟩⟩
          den := ⟨Ideal.Quotient.mk _ (coverPoly k m ^ am),
            ⟨_, by simpa [mul_comm] using (isHomog_coverPoly k m).pow am, rfl⟩⟩
          den_mem := ⟨am, by
            change (Ideal.Quotient.mk _ (MvPolynomial.map aug (coverPoly R m))) ^ am =
              Ideal.Quotient.mk _ (coverPoly k m ^ am)
            rw [hcovm, map_pow]⟩ }
      have haw : HomogeneousLocalization.Away.map
          (modGradedHom aug hF' hF0 (deformF_map_fst k)) _
          (HomogeneousLocalization.mk (quotND (deformF k) (isHomog_coverPoly R m) am hSm)) =
          HomogeneousLocalization.mk ndm_k := by
        apply HomogeneousLocalization.val_injective
        change Localization.mk (Ideal.Quotient.mk _ (MvPolynomial.map aug Sm)) _ = _
        congr 1; apply Subtype.ext
        change Ideal.Quotient.mk _ (MvPolynomial.map aug (coverPoly R m ^ am)) = _
        rw [map_pow, hcovm]
      rw [haw]
      have hUf : Proj.basicOpen (quotSub (quarticF k)) (Ideal.Quotient.mk _ (coverPoly k m)) ≤
          Proj.basicOpen (quotSub (quarticF k))
            ((modGradedHom aug hF' hF0 (deformF_map_fst k))
              (Ideal.Quotient.mk _ (coverPoly R m))) := by
        have hfe : (modGradedHom aug hF' hF0 (deformF_map_fst k))
            (Ideal.Quotient.mk _ (coverPoly R m)) =
            Ideal.Quotient.mk _ (coverPoly k m) := by
          change Ideal.Quotient.mk _ (MvPolynomial.map aug (coverPoly R m)) = _; rw [hcovm]
        rw [hfe]
      exact (awayToSection_res_eq (quotSub (quarticF k)) hUf le_rfl ndm_k
        (quotND _ (isHomog_coverPoly k m) am (hSm.map aug)) rfl).trans (ymap_id le_rfl _)))
  have hrhs : (hypScheme hF0).presheaf.map (homOfLE le_top).op c1 *
      (hypScheme hF0).presheaf.map (homOfLE (le_inf le_top hVm)).op ((specialSection k).val m) =
      quotSec hF0 (isHomog_coverPoly k m) (pm + 1) (p := Cm * secNum k m)
        (by rw [add_mul, one_mul]; exact hCm.mul (isHomog_secNum k m)) := by
    rw [hcm]; dsimp only [specialSection]; rw [ymap_comp, ymap_id, quotSec_mul]
  rw [hlhs, hrhs] at hnat
  exact quotSec_eq_imp hF0 (isHomog_coverPoly k m) (coverDeg_pos m) am (pm + 1) _ _ hnat

private lemma deform_overlap23_poly (k : Type u) [Field k]
    (s' : CocycleSec (deformCocycle k) ⊤) {a2 a3 : ℕ}
    {S2 S3 : P4 (DualNumber k)}
    (hS2 : S2.IsHomogeneous (a2 * coverDeg 2))
    (hS3 : S3.IsHomogeneous (a3 * coverDeg 3))
    (hs2' : (hypScheme (isHomog_deformF k)).presheaf.map
      (homOfLE (le_inf le_top le_rfl : deformOpen k 2 ≤ ⊤ ⊓ deformOpen k 2)).op (s'.val 2) =
      quotSec (isHomog_deformF k) (isHomog_coverPoly (DualNumber k) 2) a2 hS2)
    (hs3' : (hypScheme (isHomog_deformF k)).presheaf.map
      (homOfLE (le_inf le_top le_rfl : deformOpen k 3 ≤ ⊤ ⊓ deformOpen k 3)).op (s'.val 3) =
      quotSec (isHomog_deformF k) (isHomog_coverPoly (DualNumber k) 3) a3 hS3) :
    let aug := (TrivSqZeroExt.fstHom k k k).toRingHom
    ∃ (r : ℕ) (Q0 Q1 : P4 k),
      (coverPoly k 2 * coverPoly k 3) ^ r *
        (MvPolynomial.map aug S2 * (coverPoly k 2 * coverPoly k 3) * coverPoly k 3 ^ a3 -
          (-uPoly) * (x2 * x3 * uPoly) * MvPolynomial.map aug S3 * coverPoly k 2 ^ a2) =
        Q0 * quarticF k ∧
      (coverPoly k 2 * coverPoly k 3) ^ r *
        (dualSndPoly S2 * (coverPoly k 2 * coverPoly k 3) * coverPoly k 3 ^ a3 -
          (-uPoly) * (x2 * x3 * uPoly) * dualSndPoly S3 * coverPoly k 2 ^ a2) =
        Q0 * deformG k + Q1 * quarticF k := by
  intro aug
  let R := DualNumber k
  let hF' := isHomog_deformF k
  let _ := quotGradedAlgebra hF'
  let C' := deformCocycle k
  let A2 : P4 k := MvPolynomial.map aug S2
  let B2 : P4 k := dualSndPoly S2
  let A3 : P4 k := MvPolynomial.map aug S3
  let B3 : P4 k := dualSndPoly S3
  let s2' : Γ(hypScheme hF', deformOpen k 2) :=
    (hypScheme hF').presheaf.map (homOfLE (le_inf le_top le_rfl)).op (s'.val 2)
  let s3' : Γ(hypScheme hF', deformOpen k 3) :=
    (hypScheme hF').presheaf.map (homOfLE (le_inf le_top le_rfl)).op (s'.val 3)
  -- Overlap s'.prop 2 3 on U' 2 ⊓ U' 3
  let f23' : P4 R := coverPoly R 2 * coverPoly R 3
  have hf23' : f23'.IsHomogeneous (coverDeg 2 + coverDeg 3) :=
    (isHomog_coverPoly R 2).mul (isHomog_coverPoly R 3)
  let U23' : (hypScheme hF').Opens :=
    hypOpen hF' f23'
  have hU23_eq : U23' = deformOpen k 2 ⊓ deformOpen k 3 := basicOpen_cov_mul hF' 2 3
  have hsp23 := congrArg ((hypScheme hF').presheaf.map
    (homOfLE (show U23' ≤ ⊤ ⊓ (deformOpen k 2 ⊓ deformOpen k 3) from
      le_inf le_top (le_of_eq hU23_eq))).op)
    (s'.prop 2 3)
  rw [map_mul, ymap_comp, ymap_comp, ymap_comp] at hsp23
  have hl2 : (hypScheme hF').presheaf.map
      (homOfLE (le_inf le_top ((le_of_eq hU23_eq).trans inf_le_left))).op (s'.val 2) =
      quotSec hF' hf23' a2 (p := S2 * coverPoly R 3 ^ a2)
        (by rw [mul_add]; exact hS2.mul (by simpa [mul_comm] using (isHomog_coverPoly R 3).pow a2)) := by
    have h1 : (hypScheme hF').presheaf.map
        (homOfLE ((le_of_eq hU23_eq).trans inf_le_left)).op s2' = _ :=
      (ymap_comp _ _ _).trans rfl
    rw [← h1]; dsimp only [s2']; rw [hs2']
    exact (quotSec_res_eq hF' _ hf23' a2 a2 _ _ _ le_rfl ⟨0, by dsimp [f23']; ring⟩).trans
      (ymap_id le_rfl _)
  have hl3 : (hypScheme hF').presheaf.map
      (homOfLE (le_inf le_top ((le_of_eq hU23_eq).trans inf_le_right))).op (s'.val 3) =
      quotSec hF' hf23' a3 (p := S3 * coverPoly R 2 ^ a3)
        (by
          rw [mul_add, add_comm]
          exact hS3.mul (by simpa [mul_comm] using (isHomog_coverPoly R 2).pow a3)) := by
    have h1 : (hypScheme hF').presheaf.map
        (homOfLE ((le_of_eq hU23_eq).trans inf_le_right)).op s3' = _ :=
      (ymap_comp _ _ _).trans rfl
    rw [← h1]; dsimp only [s3']; rw [hs3']
    exact (quotSec_res_eq hF' _ hf23' a3 a3 _ _ _ le_rfl ⟨0, by dsimp [f23']; ring⟩).trans
      (ymap_id le_rfl _)
  have h23lt : (2 : Fin 6) < 3 := by omega
  have hg23 : (hypScheme hF').presheaf.map (homOfLE (le_of_eq hU23_eq)).op (C'.g 2 3).1 =
      quotSec hF' hf23' 1 (p := (-uPoly) * (x2 * x3 * uPoly))
        (by dsimp [coverDeg]; exact ih_eq ((ih_u.neg).mul (((ih_x 2).mul (ih_x 3)).mul ih_u)) (by omega)) := by
    change (hypScheme hF').presheaf.map _ (deformGUnit k 2 3).1 = _
    simp only [deformGUnit, dif_pos h23lt]
    have hsu : (hypScheme hF').presheaf.map (homOfLE (le_of_eq hU23_eq)).op
        (strictUnit k 2 3 h23lt).1 = quotSec hF' hf23' (strictSpec k 2 3 h23lt).eDen _ :=
      (ymap_comp (Y := hypScheme hF') _ _ _).trans (ymap_id le_rfl _)
    rw [hsu]
    refine (ymap_id le_rfl _).symm.trans
      ((quotSec_res_eq hF' hf23' hf23' 1 1 _ _ le_rfl le_rfl ⟨0, ?_⟩).trans (ymap_id le_rfl _))
    simp [strictSpec, tspec_23, uPoly, x0, x2, x3]
  rw [hl2, hl3, hg23, quotSec_mul] at hsp23
  rcases quotSec_eq_imp hF' hf23' (by dsimp [coverDeg]; omega) a2 (1 + a3) _ _ hsp23 with
    ⟨r0, Q, hQ⟩
  let Q' : P4 R := coverPoly R 2 ^ a2 * coverPoly R 3 ^ a3 * Q
  have hQ' : f23' ^ (r0 + a2 + a3) *
      (S2 * f23' * coverPoly R 3 ^ a3 -
        (-uPoly) * (x2 * x3 * uPoly) * S3 * coverPoly R 2 ^ a2) = Q' * deformF k := by
    have hmul := congrArg (coverPoly R 2 ^ a2 * coverPoly R 3 ^ a3 * ·) hQ
    dsimp only [f23', Q'] at hmul ⊢
    simp only [pow_add, pow_one, mul_pow] at hmul ⊢
    linear_combination hmul
  clear hQ; rename' Q' => Q
  -- Extract fst and snd of hQ'
  let mapI : P4 k →+* P4 R := MvPolynomial.map (algebraMap k R)
  have hcovI : ∀ m : Fin 6, mapI (coverPoly k m) = coverPoly R m := fun m => by
    fin_cases m <;> simp [mapI, coverPoly, uPoly, vPoly, x0, x1, x2, x3]
  have hfst : (coverPoly k 2 * coverPoly k 3) ^ (r0 + a2 + a3) *
      (A2 * (coverPoly k 2 * coverPoly k 3) * coverPoly k 3 ^ a3 -
        (-uPoly) * (x2 * x3 * uPoly) * A3 * coverPoly k 2 ^ a2) =
      MvPolynomial.map aug Q * quarticF k := by
    have h := congrArg (MvPolynomial.map aug) hQ'
    have hc2 : MvPolynomial.map aug (coverPoly R 2) = coverPoly k 2 := by
      simp [coverPoly, uPoly, x0, x2]
    have hc3 : MvPolynomial.map aug (coverPoly R 3) = coverPoly k 3 := by
      simp [coverPoly, vPoly, x1, x3]
    have hu' : MvPolynomial.map aug (uPoly : P4 R) = uPoly := by simp [uPoly, x0, x2]
    have hdf : MvPolynomial.map aug (deformF k) = quarticF k := deformF_map_fst k
    simpa only [f23', x2, x3, map_mul, map_sub, map_neg, map_pow, map_X, hc2, hc3, hu', hdf] using h
  have hsnd : (coverPoly k 2 * coverPoly k 3) ^ (r0 + a2 + a3) *
      (B2 * (coverPoly k 2 * coverPoly k 3) * coverPoly k 3 ^ a3 -
        (-uPoly) * (x2 * x3 * uPoly) * B3 * coverPoly k 2 ^ a2) =
      MvPolynomial.map aug Q * deformG k + dualSndPoly Q * quarticF k := by
    have he2 : (C (DualNumber.eps : R) : P4 R) * C DualNumber.eps = 0 := by
      rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
    have huI : mapI uPoly = uPoly := by simp [mapI, uPoly, x0, x2]
    have hcfI : mapI ((-uPoly) * (x2 * x3 * uPoly)) = (-uPoly) * (x2 * x3 * uPoly) := by
      simp [mapI, uPoly, x0, x2, x3]
    have hf23I : mapI (coverPoly k 2 * coverPoly k 3) = f23' := by
      dsimp only [f23']; rw [map_mul, hcovI 2, hcovI 3]
    have hlhs_d : f23' ^ (r0 + a2 + a3) *
        (S2 * f23' * coverPoly R 3 ^ a3 -
          (-uPoly) * (x2 * x3 * uPoly) * S3 * coverPoly R 2 ^ a2) =
        mapI ((coverPoly k 2 * coverPoly k 3) ^ (r0 + a2 + a3) *
          (A2 * (coverPoly k 2 * coverPoly k 3) * coverPoly k 3 ^ a3 -
            (-uPoly) * (x2 * x3 * uPoly) * A3 * coverPoly k 2 ^ a2)) +
        C (DualNumber.eps : R) *
          mapI ((coverPoly k 2 * coverPoly k 3) ^ (r0 + a2 + a3) *
            (B2 * (coverPoly k 2 * coverPoly k 3) * coverPoly k 3 ^ a3 -
              (-uPoly) * (x2 * x3 * uPoly) * B3 * coverPoly k 2 ^ a2)) := by
      conv_lhs => rw [dualNumber_decomp_poly S2, dualNumber_decomp_poly S3]
      change f23' ^ (r0 + a2 + a3) *
          ((mapI A2 + C DualNumber.eps * mapI B2) * f23' * coverPoly R 3 ^ a3 -
            (-uPoly) * (x2 * x3 * uPoly) * (mapI A3 + C DualNumber.eps * mapI B3) *
              coverPoly R 2 ^ a2) = _
      simp only [map_mul, map_sub, map_pow, hf23I, hcfI, hcovI 2, hcovI 3]
      ring
    have hrhs_d : Q * deformF k =
        mapI (MvPolynomial.map aug Q * quarticF k) +
        C (DualNumber.eps : R) *
          mapI (MvPolynomial.map aug Q * deformG k + dualSndPoly Q * quarticF k) := by
      conv_lhs => rw [dualNumber_decomp_poly Q, deformF_eq_mapI]
      simp only [map_add, map_mul]
      linear_combination (mapI (dualSndPoly Q) * mapI (deformG k)) * he2
    have hdiff : C (DualNumber.eps : R) *
        mapI ((coverPoly k 2 * coverPoly k 3) ^ (r0 + a2 + a3) *
          (B2 * (coverPoly k 2 * coverPoly k 3) * coverPoly k 3 ^ a3 -
            (-uPoly) * (x2 * x3 * uPoly) * B3 * coverPoly k 2 ^ a2)) =
        C (DualNumber.eps : R) *
          mapI (MvPolynomial.map aug Q * deformG k + dualSndPoly Q * quarticF k) := by
      rw [hlhs_d, hrhs_d, hfst] at hQ'
      exact add_left_cancel hQ'
    ext s
    have hs := congrArg (fun p : P4 R => (coeff s p).snd) hdiff
    simp only [mapI, coeff_C_mul, coeff_map] at hs
    have hmul_snd : ∀ r : k,
        ((DualNumber.eps : R) * algebraMap k R r).snd = r := fun r => by
      change (0 : k) * 0 + 1 * r = r; ring
    rwa [hmul_snd, hmul_snd] at hs
  exact ⟨r0 + a2 + a3, MvPolynomial.map aug Q, dualSndPoly Q, hfst, hsnd⟩

private lemma restrict_eq_unit_mul_of_lift {ι_t : Type} [Fintype ι_t] {X X' : Scheme.{u}}
    (f : X ⟶ X') {U : ι_t → X'.Opens} (hU : (⨆ i, U i) = ⊤) (C' : CocycleData U)
    (φ : (Scheme.Modules.pullback f).obj (cocycleModule C') ≅ cocycleModule (C'.comap f))
    (s' : (cocycleModule C').val.obj (op ⊤))
    (s : (cocycleModule (C'.comap f)).val.obj (op ⊤))
    (hlift : restrictGlobalSection f φ s' = s) :
    ∃ c : (Γ(X, ⊤))ˣ, ∀ m : ι_t,
      f.app (⊤ ⊓ U m) ((s' : CocycleSec C' ⊤).val m) =
        X.presheaf.map (homOfLE le_top).op c.1 * (s : CocycleSec (C'.comap f) ⊤).val m := by
  rcases restrictGlobalSection_any_iso f hU C' φ with ⟨c, hc⟩
  refine ⟨c, fun m => ?_⟩
  rw [hc s' m, hlift]

private lemma specialSection_no_lift (k : Type u) [Field k]
    (φ : (Scheme.Modules.pullback (specialFiberInclusion k)).obj
      (cocycleModule (deformCocycle k)) ≅
      cocycleModule ((deformCocycle k).comap (specialFiberInclusion k)))
    (s' : (cocycleModule (deformCocycle k)).val.obj (op ⊤)) :
    restrictGlobalSection (specialFiberInclusion k) φ s' ≠ specialSection k := by
  intro hlift
  let R := DualNumber k
  let hF0 := isHomog_quarticF k
  let hF' := isHomog_deformF k
  let _ := quotGradedAlgebra hF0
  let _ := quotGradedAlgebra hF'
  let ι := specialFiberInclusion k
  let C' := deformCocycle k
  rcases restrict_eq_unit_mul_of_lift ι (hyp_cover6_iSup hF') C' φ s'
    (specialSection k) hlift with ⟨c, hc_sp⟩
  rcases global_unit_poly k c with
    ⟨p2, p3, p2', qu, q, C2, C3, C2', Hu, Hc, hC2, hC3, hc2, hc3, hHu, hHc⟩
  let s2' : Γ(hypScheme hF', deformOpen k 2) :=
    (hypScheme hF').presheaf.map (homOfLE (le_inf le_top le_rfl)).op ((s' : CocycleSec C' ⊤).val 2)
  let s3' : Γ(hypScheme hF', deformOpen k 3) :=
    (hypScheme hF').presheaf.map (homOfLE (le_inf le_top le_rfl)).op ((s' : CocycleSec C' ⊤).val 3)
  rcases quotSec_surj hF' (isHomog_coverPoly R 2) (coverDeg_pos 2) s2' with ⟨a2, S2, hS2, hs2'⟩
  rcases quotSec_surj hF' (isHomog_coverPoly R 3) (coverDeg_pos 3) s3' with ⟨a3, S3, hS3, hs3'⟩
  rcases special_fiber_sec_poly k 2 c.1 _ (hc_sp 2) hC2 hc2 hS2 hs2' with ⟨r2, H2, hA2⟩
  rcases special_fiber_sec_poly k 3 c.1 _ (hc_sp 3) hC3 hc3 hS3 hs3' with ⟨r3, H3, hA3⟩
  rcases deform_overlap23_poly k (s' : CocycleSec C' ⊤) hS2 hS3 hs2' hs3' with
    ⟨r, Q0, Q1, hfst, hsnd⟩
  have hC2' : C2.IsHomogeneous (3 * p2) := by
    have : p2 * coverDeg 2 = 3 * p2 := by dsimp [coverDeg]; ring
    rwa [this] at hC2
  exact no_lift_polynomial hC2' hHu hHc hA2 hA3 hfst hsnd

private theorem main_proof : ∀ (k : Type u) [Field k] [CharZero k],
    ∃ (X : Scheme.{u}) (j : X ⟶ projectiveThreeSpace k)
      (L : X.Modules) (s : L.val.obj (op ⊤))
      (X' : Scheme.{u}) (π' : X' ⟶ Spec (.of (DualNumber k)))
      (ι : X ⟶ X') (L' : X'.Modules),
      IsSmoothProjectiveHypersurface j ∧
      IsInvertibleSheaf L ∧
      s ≠ 0 ∧
      IsFirstOrderDeformation (j ≫ projectiveThreeSpaceToSpec k) π' ι ∧
      IsInvertibleSheaf L' ∧
      Nonempty ((Scheme.Modules.pullback ι).obj L' ≅ L) ∧
      ∀ (φ : (Scheme.Modules.pullback ι).obj L' ≅ L) (s' : L'.val.obj (op ⊤)),
        restrictGlobalSection ι φ s' ≠ s := by
  intro k _ _
  let X := hypScheme (isHomog_quarticF k)
  let j := hypToP3 (isHomog_quarticF k)
  let X' := hypScheme (isHomog_deformF k)
  let π' := hypToSpec (isHomog_deformF k)
  let ι := specialFiberInclusion k
  let C' := deformCocycle k
  let L' := cocycleModule C'
  let L := cocycleModule (C'.comap ι)
  have hU' : (⨆ i : Fin 6, deformOpen k i) = ⊤ := hyp_cover6_iSup (isHomog_deformF k)
  have hU : (⨆ i : Fin 6, ι ⁻¹ᵁ deformOpen k i) = ⊤ := by
    apply top_unique; intro x _
    have hx : ι.base x ∈ ⨆ i : Fin 6, deformOpen k i := hU'.symm ▸ trivial
    rcases TopologicalSpace.Opens.mem_iSup.mp hx with ⟨i, hi⟩
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩
  exact ⟨X, j, L, specialSection k, X', π', ι, L',
    quartic_isSmoothProjectiveHypersurface k,
    cocycleModule_isInvertible hU (C'.comap ι),
    specialSection_ne_zero k,
    quartic_isFirstOrderDeformation k,
    cocycleModule_isInvertible hU' C',
    ⟨cocyclePullbackIso ι hU' C'⟩,
    specialSection_no_lift k⟩

end FinalAssembly

end Mo228793

theorem OMA.solution : type_of% @OMA.S_mo_228793.main := Mo228793.main_proof
