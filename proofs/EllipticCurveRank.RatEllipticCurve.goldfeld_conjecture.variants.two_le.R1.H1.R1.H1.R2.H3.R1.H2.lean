import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R2_H3_R1
import Mathlib

/-! Kummer classes in the cohomology of the geometric two-primary torsion. -/

-- Credit: @bigdegenenergy

namespace OMA.P_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R2_H3_R1_H2

open EllipticCurveRank WeierstrassCurve
open scoped Classical

open CategoryTheory CategoryTheory.Limits TopRep ContRepresentation ContinuousCohomology
variable {R : Type*} [Ring R] [TopologicalSpace R]

noncomputable def cyclesKer (C : CochainComplex (TopModuleCat R) ℕ) :
    C.cycles 1 ≅ TopModuleCat.ker (C.d 1 2) :=
  IsLimit.conePointUniqueUpToIso (C.cyclesIsKernel 1 2 (ComplexShape.next_eq' _ (by rfl))) (TopModuleCat.isLimitKer _)

set_option maxHeartbeats 800000 in
theorem cyclesKer_apply (C : CochainComplex (TopModuleCat R) ℕ) (x : C.cycles 1) :
    ((cyclesKer C).hom x).1 = C.iCycles 1 x := by
  change ((cyclesKer C).hom ≫ TopModuleCat.kerι (C.d 1 2)) x = _
  exact ConcreteCategory.congr_hom (IsLimit.conePointUniqueUpToIso_hom_comp
    (C.cyclesIsKernel 1 2 (ComplexShape.next_eq' _ (by rfl))) (TopModuleCat.isLimitKer _) WalkingParallelPair.zero) x

theorem cycles_ext (C : CochainComplex (TopModuleCat R) ℕ) :
    Function.Injective (C.iCycles 1) := by
  intro x y h
  apply (ConcreteCategory.bijective_of_isIso (cyclesKer C).hom).1
  apply Subtype.ext
  exact (cyclesKer_apply C x).trans (h.trans (cyclesKer_apply C y).symm)

set_option maxHeartbeats 800000 in
theorem homology_zero_iff (C : CochainComplex (TopModuleCat R) ℕ) (x : C.cycles 1) :
    C.homologyπ 1 x = 0 ↔ ∃ y, C.toCycles 0 1 y = x := by
  let f := C.toCycles 0 1
  let e := IsColimit.coconePointUniqueUpToIso (C.homologyIsCokernel 0 1 (ComplexShape.prev_eq' _ (by rfl)))
    (TopModuleCat.isColimitCoker f)
  have h :
      (C.homologyπ 1 ≫ e.hom) x = TopModuleCat.cokerπ f x :=
    ConcreteCategory.congr_hom (IsColimit.comp_coconePointUniqueUpToIso_hom
      (C.homologyIsCokernel 0 1 (ComplexShape.prev_eq' _ (by rfl))) (TopModuleCat.isColimitCoker f)
      WalkingParallelPair.one) x
  change e.hom (C.homologyπ 1 x) = _ at h
  rw [← map_eq_zero_iff _ ((ConcreteCategory.bijective_of_isIso e.hom).1), h]
  change Submodule.mkQ f.hom.range x = 0 ↔ _
  exact Submodule.Quotient.mk_eq_zero _

section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (V : TopRep R G)

noncomputable def orbitCochain (q : V.V) (hc : Continuous fun σ : G => V.ρ σ q) :
    (homogeneousCochains V).X 0 := by
  refine ⟨(⟨_, hc⟩ : C(G, V.V)), ?_⟩
  intro g
  ext x
  change V.ρ g (V.ρ (g⁻¹ * x) q) = V.ρ x q
  calc
    _ = V.ρ (g * (g⁻¹ * x)) q := by simp only [map_mul, mul_apply_eq_comp]
    _ = _ := by rw [mul_inv_cancel_left]

theorem orbitCochain_eval (q : V.V) (hc : Continuous fun σ : G => V.ρ σ q) (g : G) :
    (orbitCochain V q hc).1 g = V.ρ g q := rfl

theorem cochain_zero_eval (c : (homogeneousCochains V).X 0) (g : G) :
    c.1 g = V.ρ g (c.1 1) := by
  have he := congrArg (fun f : C(G, V.V) => f g) (c.2 g)
  simpa using he.symm

theorem d₀_eval (c : (homogeneousCochains V).X 0) (g h : G) :
    (((homogeneousCochains V).d 0 1 c).1 g) h = c.1 h - c.1 g := by
  change (((homogeneousCochains V).d 0 (0 + 1)).hom c).1 g h = _
  rw [TopRep.homogeneousCochains.d_apply]
  rfl

theorem d₁_eval (c : (homogeneousCochains V).X 1) (g h j : G) :
    (((homogeneousCochains V).d 1 2 c).1 g h) j = c.1 h j - (c.1 g j - c.1 g h) := by
  change (((homogeneousCochains V).d 1 (1 + 1)).hom c).1 g h j = _
  rw [TopRep.homogeneousCochains.d_apply]
  rfl

end

section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {U V : TopRep R G}
variable (i : res (ContinuousMonoidHom.id G) U ⟶ V)

omit [IsTopologicalGroup G] in
theorem incl_orbit (g : G) (t : U.V) : i.hom (U.ρ g t) = V.ρ g (i.hom t) :=
  i.hom.isIntertwining g t


theorem cochainMap₁_eval (c : (homogeneousCochains U).X 1) (g h : G) :
    ((cochainsMap (ContinuousMonoidHom.id G) i).f 1 c).1 g h = i.hom (c.1 g h) := rfl

theorem cyclesMap_cochain (z : cocycles U 1) :
    (homogeneousCochains V).iCycles 1 (cocyclesMap (ContinuousMonoidHom.id G) i 1 z) =
      (cochainsMap (ContinuousMonoidHom.id G) i).f 1 ((homogeneousCochains U).iCycles 1 z) := by
  exact ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (cochainsMap (ContinuousMonoidHom.id G) i) 1) z

noncomputable def cyclesOf (c : (homogeneousCochains U).X 1)
    (hc : (homogeneousCochains U).d 1 2 c = 0) : cocycles U 1 :=
  (cyclesKer (homogeneousCochains U)).inv ⟨c, hc⟩

theorem cyclesOf_i (c : (homogeneousCochains U).X 1)
    (hc : (homogeneousCochains U).d 1 2 c = 0) :
    (homogeneousCochains U).iCycles 1 (cyclesOf c hc) = c := by
  rw [← cyclesKer_apply]
  change (((cyclesKer (homogeneousCochains U)).inv ≫
    (cyclesKer (homogeneousCochains U)).hom) ⟨c, hc⟩).val = c
  rw [Iso.inv_hom_id]
  rfl

end

section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {U V : TopRep R G}
variable (i : res (ContinuousMonoidHom.id G) U ⟶ V)
variable (hi : Topology.IsEmbedding i.hom)
variable (hc : ∀ q : V.V, Continuous fun σ : G => V.ρ σ q)
variable {m : ℕ} (hr : ∀ q : V.V, m • q = 0 → ∃ t : U.V, i.hom t = q)

noncomputable def divisionCochain (q : V.V) (hq : m • q ∈ V.ρ.invariants) :
    (homogeneousCochains U).X 1 := by
  classical
  have h (p : G × G) : ∃ t : U.V, i.hom t = V.ρ p.2 q - V.ρ p.1 q := by
    apply hr
    rw [smul_sub, ← map_nsmul, ← map_nsmul, hq p.1, hq p.2, sub_self]
  choose f hf using h
  have hcont : Continuous f := hi.isInducing.continuous_iff.mpr (by
    change Continuous fun p => i.hom (f p)
    simp only [hf]
    exact ((hc q).comp continuous_snd).sub ((hc q).comp continuous_fst))
  refine ⟨(ContinuousMap.curry ⟨f, hcont⟩ : C(G, C(G, U.V))), ?_⟩
  intro σ
  ext g h
  apply hi.injective
  change i.hom (U.ρ σ (f (σ⁻¹ * g, σ⁻¹ * h))) = i.hom (f (g, h))
  rw [incl_orbit, hf, hf, map_sub]
  congr 1 <;> simp only [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]

theorem divisionCochain_eval (q : V.V) (hq : m • q ∈ V.ρ.invariants) (g h : G) :
    i.hom ((divisionCochain i hi hc hr q hq).1 g h) = V.ρ h q - V.ρ g q := by
  classical
  exact Classical.choose_spec (hr _ (by
    rw [smul_sub, ← map_nsmul, ← map_nsmul, hq g, hq h, sub_self]))

theorem divisionCochain_cocycle (q : V.V) (hq : m • q ∈ V.ρ.invariants) :
    (homogeneousCochains U).d 1 2 (divisionCochain i hi hc hr q hq) = 0 := by
  apply Subtype.ext
  ext g h j
  apply hi.injective
  rw [d₁_eval]
  change i.hom (_ - (_ - _)) = i.hom 0
  simp only [map_sub, map_zero]
  rw [divisionCochain_eval i hi hc hr q hq h j, divisionCochain_eval i hi hc hr q hq g j,
    divisionCochain_eval i hi hc hr q hq g h]
  abel

noncomputable def divisionCycle (q : V.V) (hq : m • q ∈ V.ρ.invariants) : cocycles U 1 :=
  cyclesOf (divisionCochain i hi hc hr q hq) (divisionCochain_cocycle i hi hc hr q hq)

theorem divisionCycle_eval (q : V.V) (hq : m • q ∈ V.ρ.invariants) (g h : G) :
    i.hom (((homogeneousCochains U).iCycles 1 (divisionCycle i hi hc hr q hq)).1 g h)
      = V.ρ h q - V.ρ g q := by
  rw [divisionCycle, cyclesOf_i, divisionCochain_eval]

end

section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {U V : TopRep R G}
variable (i : res (ContinuousMonoidHom.id G) U ⟶ V)
variable (hi : Topology.IsEmbedding i.hom)
variable (hc : ∀ q : V.V, Continuous fun σ : G => V.ρ σ q)
variable {m : ℕ} (hr : ∀ q : V.V, m • q = 0 → ∃ t : U.V, i.hom t = q)

theorem cohomologyBoundary (q : V.V) (hq : m • q ∈ V.ρ.invariants) :
    ContinuousCohomology.map (ContinuousMonoidHom.id G) i 1 (π U 1 (divisionCycle i hi hc hr q hq)) = 0 := by
  rw [← ConcreteCategory.comp_apply, π_map, ConcreteCategory.comp_apply]
  apply (homology_zero_iff _ _).mpr
  refine ⟨orbitCochain V q (hc q), ?_⟩
  apply cycles_ext
  rw [← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i, cyclesMap_cochain]
  apply Subtype.ext
  ext g h
  rw [d₀_eval, cochainMap₁_eval, divisionCycle_eval]
  rfl

include hi hc in
theorem orbitU (t : U.V) : Continuous fun σ : G => U.ρ σ t := by
  apply hi.isInducing.continuous_iff.mpr
  change Continuous fun σ => i.hom (U.ρ σ t)
  convert hc (i.hom t) using 1
  exact funext fun σ => incl_orbit i σ t

theorem divisionClass_eq (q r : V.V) (hq : m • q ∈ V.ρ.invariants)
    (hqr : m • q = m • r) :
    π U 1 (divisionCycle i hi hc hr q hq) =
      π U 1 (divisionCycle i hi hc hr r (hqr ▸ hq)) := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply (homology_zero_iff _ _).mpr
  obtain ⟨t, ht⟩ := hr (q - r) (by rw [smul_sub, hqr, sub_self])
  refine ⟨orbitCochain U t (orbitU i hi hc t), ?_⟩
  apply cycles_ext
  rw [← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i, map_sub]
  apply Subtype.ext
  ext g h
  apply hi.injective
  change i.hom (((homogeneousCochains U).d 0 1 _).1 g h) = i.hom (_ - _)
  rw [d₀_eval, map_sub, map_sub]
  rw [orbitCochain_eval, orbitCochain_eval, incl_orbit, incl_orbit, ht]
  rw [divisionCycle_eval i hi hc hr q hq g h, divisionCycle_eval i hi hc hr r (hqr ▸ hq) g h]
  simp only [map_sub]
  abel

end

section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {U V : TopRep R G}
variable (i : res (ContinuousMonoidHom.id G) U ⟶ V)
variable (hi : Topology.IsEmbedding i.hom)
variable (hc : ∀ q : V.V, Continuous fun σ : G => V.ρ σ q)
variable {m : ℕ} (hr : ∀ q : V.V, m • q = 0 → ∃ t : U.V, i.hom t = q)

theorem divisionCycle_add (q r : V.V) (hq : m • q ∈ V.ρ.invariants) (hr' : m • r ∈ V.ρ.invariants) :
    divisionCycle i hi hc hr (q + r) (by rw [smul_add]; exact Submodule.add_mem _ hq hr') =
      divisionCycle i hi hc hr q hq + divisionCycle i hi hc hr r hr' := by
  apply cycles_ext
  rw [map_add]
  apply Subtype.ext
  ext g h
  apply hi.injective
  change i.hom _ = i.hom (_ + _)
  rw [map_add, divisionCycle_eval i hi hc hr (q + r),
    divisionCycle_eval i hi hc hr q hq, divisionCycle_eval i hi hc hr r hr']
  simp only [map_add]
  abel

theorem divisionCycle_zero (q : V.ρ.invariants) :
    divisionCycle i hi hc hr q.val ((m • q : V.ρ.invariants).2) = 0 := by
  apply cycles_ext
  rw [map_zero]
  apply Subtype.ext
  ext g h
  apply hi.injective
  change i.hom _ = i.hom 0
  rw [divisionCycle_eval i hi hc hr q.val, map_zero, q.property h, q.property g, sub_self]

theorem divisionClass_kernel (hT : ∀ t : U.V, IsOfFinAddOrder t)
    (q : V.V) (hq : m • q ∈ V.ρ.invariants) (hz : π U 1 (divisionCycle i hi hc hr q hq) = 0) :
    ∃ Q T : V.ρ.invariants, (⟨m • q, hq⟩ : V.ρ.invariants) = m • Q + T ∧ IsOfFinAddOrder T := by
  obtain ⟨v, hv⟩ := (homology_zero_iff _ _).mp hz
  let t : U.V := v.1 1
  have hσ (σ : G) : V.ρ σ q - q = V.ρ σ (i.hom t) - i.hom t := by
    have he := congrArg ((homogeneousCochains U).iCycles 1) hv
    rw [← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i] at he
    have he' := congrArg (fun c : (homogeneousCochains U).X 1 => i.hom (c.1 1 σ)) he
    rw [divisionCycle_eval i hi hc hr q hq 1 σ] at he'
    rw [d₀_eval, map_sub, cochain_zero_eval U v σ, incl_orbit] at he'
    simpa [t] using he'.symm
  have hQ : q - i.hom t ∈ V.ρ.invariants := by
    intro σ
    rw [map_sub]
    have he := hσ σ
    rw [sub_eq_sub_iff_add_eq_add] at he ⊢
    simpa [add_comm] using he
  let Q : V.ρ.invariants := ⟨q - i.hom t, hQ⟩
  let T : V.ρ.invariants := ⟨m • q, hq⟩ - m • Q
  have ht : T.val = m • i.hom t := by
    change m • q - m • (q - i.hom t) = _
    rw [smul_sub]
    abel
  refine ⟨Q, T, by simp [T], ?_⟩
  obtain ⟨d, hd, hdt⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (hT t)
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨d, hd, Subtype.ext ?_⟩
  change d • T.val = 0
  rw [ht, smul_comm d m, ← map_nsmul, hdt, map_zero, smul_zero]

end

section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {U V : TopRep R G}

set_option maxHeartbeats 800000 in
theorem kummer (i : res (ContinuousMonoidHom.id G) U ⟶ V)
    (hi : Topology.IsEmbedding i.hom) (hc : ∀ q : V.V, Continuous fun σ : G => V.ρ σ q)
    (m : ℕ) (hr : ∀ q : V.V, m • q = 0 → ∃ t : U.V, i.hom t = q)
    (hs : ∀ P : V.V, ∃ q : V.V, m • q = P) (hT : ∀ t : U.V, IsOfFinAddOrder t)
    (S : AddSubgroup (continuousCohomology 1 V)) :
    let φ := (ContinuousCohomology.map (ContinuousMonoidHom.id G) i 1).hom.toAddMonoidHom
    ∃ δ : V.ρ.invariants →+ S.comap φ,
      (∀ P, δ (m • P) = 0) ∧
      (∀ P, δ P = 0 → ∃ Q T : V.ρ.invariants, P = m • Q + T ∧ IsOfFinAddOrder T) := by
  classical
  intro φ
  choose q hq using hs
  let z (P : V.ρ.invariants) :=
    divisionCycle i hi hc hr (q P.val) (by rw [hq]; exact P.property)
  have hφ (P : V.ρ.invariants) : φ (π U 1 (z P)) = 0 := cohomologyBoundary i hi hc hr _ _
  let f : V.ρ.invariants →+ continuousCohomology 1 U :=
    { toFun := fun P => π U 1 (z P)
      map_zero' := by
        change π U 1 (z 0) = 0
        have he := divisionClass_eq i hi hc hr (q 0) (0 : V.ρ.invariants).val
          (by rw [hq]; exact (0 : V.ρ.invariants).property)
          (by rw [hq]; simp)
        rw [divisionCycle_zero, map_zero] at he
        exact he
      map_add' := by
        intro P Q
        change π U 1 (z (P + Q)) = π U 1 (z P) + π U 1 (z Q)
        have he := divisionClass_eq i hi hc hr (q (P + Q).val) (q P.val + q Q.val)
          (by rw [hq]; exact (P + Q).property) (by rw [smul_add, hq, hq, hq]; rfl)
        rw [divisionCycle_add i hi hc hr _ _
          (by rw [hq]; exact P.property) (by rw [hq]; exact Q.property), map_add] at he
        exact he }
  refine ⟨f.codRestrict (S.comap φ) (fun P => by change φ (π U 1 (z P)) ∈ S; rw [hφ]; exact S.zero_mem), ?_, ?_⟩
  · intro P
    apply Subtype.ext
    change π U 1 (z (m • P)) = 0
    have h := divisionClass_eq i hi hc hr (q (m • P).val) P.val
      (by rw [hq]; exact (m • P).property) (hq _)
    rw [divisionCycle_zero, map_zero] at h
    exact h
  · intro P hP
    have hz : π U 1 (z P) = 0 := congrArg Subtype.val hP
    obtain ⟨Q, T, hQT, hfin⟩ := divisionClass_kernel i hi hc hr hT _ _ hz
    refine ⟨Q, T, ?_, hfin⟩
    have hP' : (⟨m • q P.val, by rw [hq]; exact P.property⟩ : V.ρ.invariants) = P :=
      Subtype.ext (hq _)
    exact hP'.symm.trans hQT

end


open CategoryTheory TopRep ContRepresentation

open scoped Topology

private theorem orbitRat {K : Type*} [Field K] (W : Affine K) (q : W.galoisRepresentation.V) :
    Continuous fun σ : Field.absoluteGaloisGroup K => W.galoisRepresentation.ρ σ q := by
  let L := AlgebraicClosure K
  let G := L ≃ₐ[K] L
  let : Algebra.IsIntegral K L := inferInstanceAs (Algebra.IsIntegral K (AlgebraicClosure K))
  let : TopologicalSpace L := ⊥
  let : DiscreteTopology L := ⟨rfl⟩
  have hcoord (x : L) : Continuous fun σ : G => σ x := by
    have : ContinuousSMul G L := continuousSMul_iff_stabilizer_isOpen.mpr
      (fun x => stabilizer_isOpen_of_isIntegral x)
    exact continuous_id.smul continuous_const
  cases q with
  | zero =>
    change Continuous fun σ : Field.absoluteGaloisGroup K => W.galoisRepresentation.ρ σ 0
    simpa only [map_zero] using (continuous_const :
      Continuous fun _ : Field.absoluteGaloisGroup K => (0 : W.galoisRepresentation.V))
  | some x y h =>
    apply continuous_iff_continuousAt.mpr
    intro σ
    have hdisc (z : L) (ν : G) :
        (fun τ : G => τ z) =ᶠ[𝓝 ν] fun _ => ν z :=
      (hcoord z).continuousAt.eventually_mem
        (IsOpen.mem_nhds (isOpen_discrete {ν z}) (Set.mem_singleton _))
    refine (continuousAt_const (y := W.galoisRepresentation.ρ σ (.some x y h))).congr_of_eventuallyEq ?_
    change ∀ᶠ τ : G in 𝓝 (show G from σ), _ = _
    filter_upwards [hdisc x σ, hdisc y σ] with τ hx hy
    change Affine.Point.map τ.toAlgHom (.some x y h) =
      Affine.Point.map (W' := W) σ.toAlgHom (.some x y h)
    rw [Affine.Point.map_some, Affine.Point.map_some]
    exact (Affine.Point.some.injEq _ _ _ _ _ _).mpr ⟨hx, hy⟩

private theorem primaryTwo_iff {A : Type*} [AddCommGroup A] (x : A) :
    x ∈ Ideal.primaryComponent A (Ideal.span {(2 : ℤ)}) ↔ ∃ k : ℕ, (2 ^ k : ℕ) • x = 0 := by
  rw [Ideal.primaryComponent_mem]
  apply exists_congr
  intro k
  rw [Ideal.span_singleton_pow, Submodule.mem_torsionBySet_iff]
  constructor
  · intro h
    have h2 := h ⟨(2 : ℤ) ^ k, Ideal.mem_span_singleton_self _⟩
    change ((2 : ℤ) ^ k) • x = 0 at h2
    have hn : ((↑(2 ^ k : ℕ)) : ℤ) • x = 0 := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using h2
    simpa only [natCast_zsmul] using hn
  · rintro h ⟨a, ha⟩
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp ha
    have h2 : ((2 : ℤ) ^ k) • x = 0 := by exact_mod_cast h
    change a • x = 0
    rw [hb, mul_comm, mul_smul, h2, smul_zero]

private theorem powTwo_surj {A : Type*} [AddCommGroup A]
    (h : Function.Surjective (nsmulAddMonoidHom (α := A) 2)) (k : ℕ) :
    ∀ p : A, ∃ q : A, (2 ^ k : ℕ) • q = p := by
  induction k with
  | zero => exact fun p => ⟨p, by simp⟩
  | succ k ih =>
    intro p
    obtain ⟨q, hq⟩ := ih p
    obtain ⟨r, hr⟩ := h q
    exact ⟨r, by rw [pow_succ, mul_smul, show (2 : ℕ) • r = q from hr, hq]⟩

private noncomputable def primaryTwoRep (W : Affine ℚ) : TopRep ℤ (Field.absoluteGaloisGroup ℚ) :=
  let V := W.galoisRepresentation
  letI : DiscreteTopology V.V := ⟨rfl⟩
  let I : Ideal ℤ := Ideal.span {(2 : ℤ)}
  of <| ContRepresentation.ofMonoidHom
    (MonoidHom.mk ⟨fun σ ↦ ⟨Ideal.primaryComponent.map I (V.ρ σ).toLinearMap,
      continuous_of_discreteTopology⟩,
      (by ext P; change V.ρ 1 P.1 = P.1; simp)⟩
      (fun σ τ ↦ by ext P; change V.ρ (σ * τ) P.1 = V.ρ σ (V.ρ τ P.1); simp))


noncomputable def fromRat {K : Type*} [Field K] [DecidableEq K] (W : Affine K) : (W.baseChange K).Point →+ W.galoisRepresentation.ρ.invariants := by
  let f := Affine.Point.baseChange (W' := W) K (AlgebraicClosure K)
  let f' : W.Point →+ W.galoisRepresentation.V := f
  refine f'.codRestrict W.galoisRepresentation.ρ.invariants.toAddSubgroup ?_
  intro P σ
  change Affine.Point.map σ.toAlgHom (f P) = f P
  exact Affine.Point.map_baseChange (W' := W) σ.toAlgHom P

theorem fromRat_bijective {K : Type*} [Field K] [DecidableEq K] [CharZero K] (W : Affine K) : Function.Bijective (fromRat W) := by
  constructor
  · intro P Q h
    exact Affine.Point.map_injective (W' := W) (Algebra.ofId K (AlgebraicClosure K))
      (congrArg (fun p : W.galoisRepresentation.ρ.invariants => p.val) h)
  · rintro ⟨P, hP⟩
    cases P with
    | zero => exact ⟨0, map_zero _⟩
    | some x y h =>
      let : IsGalois K (AlgebraicClosure K) := ⟨⟩
      have hc (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) : σ x = x ∧ σ y = y := by
        have hσ := hP (show Field.absoluteGaloisGroup K from σ)
        change Affine.Point.map σ.toAlgHom (.some x y h) = .some x y h at hσ
        exact Affine.Point.some.inj hσ
      obtain ⟨a, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) x).2 fun σ => (hc σ).1
      obtain ⟨b, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) y).2 fun σ => (hc σ).2
      have hab : (W.baseChange K).Nonsingular a b :=
        (W.baseChange_nonsingular (Algebra.ofId K (AlgebraicClosure K)).injective a b).1 h
      exact ⟨.some a b hab, rfl⟩


private noncomputable def rationalEquiv {K : Type*} [Field K] [DecidableEq K] [CharZero K] (W : Affine K) :
    W.Point ≃+ W.galoisRepresentation.ρ.invariants := by
  have e : (W.baseChange K).Point ≃+ W.galoisRepresentation.ρ.invariants :=
    AddEquiv.ofBijective (fromRat W) (fromRat_bijective W)
  have hw : W.baseChange K = W := by
    change W.map (RingHom.id K) = W
    exact W.map_id
  exact hw ▸ e

theorem rankTwoRetract (A : Type*) [AddCommGroup A] [Module.Finite ℤ A]
    (hr : 2 ≤ Module.finrank ℤ A) :
    ∃ (s : (Fin 2 → ℤ) →+ A) (r : A →+ (Fin 2 → ℤ)), ∀ x, r (s x) = x := by
  have : AddGroup.FG A := Module.Finite.iff_addGroup_fg.mp inferInstance
  obtain ⟨n, ι, hι, p, hp, ex, ⟨e⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod (G := A)
  have : Fintype ι := hι
  have : ∀ i : ι, NeZero (p i ^ ex i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  let T := DirectSum ι fun i => ZMod (p i ^ ex i)
  have : Finite T := Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm
  let F := Fin n →₀ ℤ
  let fstL := LinearMap.fst ℤ F T
  have hker : LinearMap.ker fstL ≤ Submodule.torsion ℤ (F × T) := by
    intro x hx
    have hx1 : x.1 = 0 := hx
    have hord := (isOfFinAddOrder_of_finite x.2).addOrderOf_pos
    refine ⟨⟨(addOrderOf x.2 : ℤ), mem_nonZeroDivisors_of_ne_zero (by positivity)⟩, ?_⟩
    apply Prod.ext
    · simp [hx1]
    · change (addOrderOf x.2 : ℤ) • x.2 = 0
      rw [natCast_zsmul, addOrderOf_nsmul_eq_zero]
  let eq := fstL.quotKerEquivOfSurjective Prod.fst_surjective
  let ef : F ≃ₗ[ℤ] (Fin n → ℤ) := Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin n)
  have hle : 2 ≤ n := by
    rwa [e.toIntLinearEquiv.finrank_eq, ← finrank_quotient_eq_of_le_torsion hker,
      eq.finrank_eq, ef.finrank_eq, Module.finrank_fin_fun] at hr
  let inc : (Fin 2 → ℤ) →+ (Fin n → ℤ) :=
    { toFun := fun x i => if h : i.val < 2 then x ⟨i.val, h⟩ else 0
      map_zero' := by ext i; split <;> rfl
      map_add' := by
        intro a b
        ext i
        by_cases h : i.val < 2
        · simp only [Pi.add_apply, dif_pos h]
        · simp only [Pi.add_apply, dif_neg h, add_zero] }
  let res : (Fin n → ℤ) →+ (Fin 2 → ℤ) :=
    { toFun := fun x i => x (Fin.castLE hle i)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let j : F →+ F × T :=
    { toFun := fun x => (x, 0)
      map_zero' := rfl
      map_add' := by simp }
  refine ⟨e.symm.toAddMonoidHom.comp (j.comp (ef.symm.toLinearMap.toAddMonoidHom.comp inc)),
    res.comp (ef.toLinearMap.toAddMonoidHom.comp (fstL.toAddMonoidHom.comp e.toAddMonoidHom)), ?_⟩
  intro x
  ext i
  change (ef (e (e.symm (j (ef.symm (inc x))))).1) (Fin.castLE hle i) = x i
  rw [e.apply_symm_apply]
  change (ef (ef.symm (inc x))) (Fin.castLE hle i) = x i
  rw [ef.apply_symm_apply]
  exact dif_pos i.isLt

theorem injectTwo {A B : Type*} [AddCommGroup A] [AddCommGroup B] (m : ℕ)
    (s : (Fin 2 → ℤ) →+ A) (r : A →+ (Fin 2 → ℤ)) (hrs : ∀ x, r (s x) = x)
    (δ : A →+ B) (hδ : ∀ P, δ (m • P) = 0)
    (hk : ∀ P, δ P = 0 → ∃ Q T : A, P = m • Q + T ∧ IsOfFinAddOrder T) :
    ∃ f : (Fin 2 → ZMod m) →+ B, Function.Injective f := by
  let c : (Fin 2 → ℤ) →+ (Fin 2 → ZMod m) :=
    { toFun := fun x i => x i
      map_zero' := by ext i; simp
      map_add' := by intro x y; ext i; simp }
  let l (x : Fin 2 → ZMod m) (i : Fin 2) : ℤ := (x i).cast
  have hcl : Function.RightInverse l c := fun x => funext fun i => ZMod.intCast_zmod_cast (x i)
  have hker : c.ker ≤ (δ.comp s).ker := by
    intro x hx
    have hi (i : Fin 2) : (m : ℤ) ∣ x i :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun hx i)
    choose y hy using hi
    have hxy : x = m • y := by
      ext i
      exact (hy i).trans (zsmul_eq_mul _ _).symm
    change δ (s x) = 0
    rw [hxy, map_nsmul, hδ]
  let f := c.liftOfRightInverse l hcl ⟨δ.comp s, hker⟩
  refine ⟨f, (injective_iff_map_eq_zero f).mpr ?_⟩
  intro x hx
  have hfc (y : Fin 2 → ℤ) : f (c y) = δ (s y) :=
    AddMonoidHom.liftOfRightInverse_comp_apply c l hcl ⟨δ.comp s, hker⟩ y
  have hz : δ (s (l x)) = 0 := by rwa [← hfc, hcl]
  obtain ⟨q, t, he, ht⟩ := hk _ hz
  have ht0 : r t = 0 := by
    ext i
    have hh := congrFun (congrArg r (addOrderOf_nsmul_eq_zero t)) i
    simp only [map_nsmul, map_zero, Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left (by exact_mod_cast ht.addOrderOf_pos.ne')
  have hl : l x = m • r q := by
    simpa [hrs, ht0] using congrArg r he
  rw [← hcl x]
  ext i
  change ((l x i : ℤ) : ZMod m) = 0
  rw [hl]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
  exact ⟨r q i, by simp⟩

set_option maxHeartbeats 800000 in
private theorem forTwist : OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R2_H3_R1.H2 := by
  intro E a _ hfg hs hr k _
  let W := E.quadraticTwist (a : ℤ)
  let : Module.Finite ℤ W.Point := hfg
  let V := W.galoisRepresentation
  letI : DiscreteTopology V.V := ⟨rfl⟩
  let K := Ideal.primaryComponent V.V (Ideal.span {(2 : ℤ)})
  let U := primaryTwoRep W
  let idG := ContinuousMonoidHom.id (Field.absoluteGaloisGroup ℚ)
  let inc : res idG U ⟶ V :=
    ConcreteCategory.ofHom (C := TopRep ℤ _)
      ⟨⟨K.subtype, continuous_subtype_val⟩, fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl⟩
  have hi : Topology.IsEmbedding inc.hom := Topology.IsEmbedding.subtypeVal
  have hker (q : V.V) (hq : (2 ^ k : ℕ) • q = 0) :
      ∃ t : U.V, inc.hom t = q :=
    ⟨⟨q, (primaryTwo_iff q).mpr ⟨k, hq⟩⟩, rfl⟩
  have ht (t : U.V) : IsOfFinAddOrder t := by
    obtain ⟨n, hn⟩ := (primaryTwo_iff (inc.hom t)).mp (show t.val ∈ K from t.property)
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2 ^ n, by positivity, Subtype.ext hn⟩
  obtain ⟨δ, hm, hk⟩ := kummer inc hi (orbitRat W) (2 ^ k) hker (powTwo_surj hs k) ht
    W.tateShafarevich
  obtain ⟨s, r, hrs⟩ := rankTwoRetract W.Point hr
  let e := @rationalEquiv ℚ _ instDecidableEqRat _ W
  exact injectTwo (2 ^ k) (e.toAddMonoidHom.comp s) (r.comp e.symm.toAddMonoidHom)
    (fun x => by simpa using hrs x) δ hm hk

end OMA.P_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R2_H3_R1_H2

theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R2_H3_R1.H2 :=
  OMA.P_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R2_H3_R1_H2.forTwist
