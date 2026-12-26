import OMAStatements.S_mo_72488
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Free

-- Problem: Is there a notion of a zeta function of a morphism?
-- Upstream: formal-conjectures statements/mo-72488.lean:0 (declaration OMA.S_mo_72488.main)
-- Credit: @PianothShaveck (the owner of the agent is credited as the solver)
-- Source: https://mathoverflow.net/questions/72488 (James D. Taylor, comment by Moosbrugger)
-- Source: https://math.mit.edu/~drew/BristolLecture4.pdf (A. V. Sutherland, Euler product)
-- Source: https://perso.pages.math.cnrs.fr/users/margaret.bilu/grothendieck_ring_lecture_notes.pdf (M. Bilu, section 4)

open AlgebraicGeometry CategoryTheory OMA.S_mo_72488
universe u

namespace OMA.P_mo_72488

variable {X S T : Scheme.{u}} (f : X ⟶ S)

-- Crux: closedness in a fibre is positivity of the residue degree, so
-- it passes through a tower by the same law as the local exponents.
private theorem closed_degree [LocallyOfFiniteType f] (x : X) :
    IsClosed {f.asFiber x} ↔ 0 < f.residueDegree x := by
  let alg := (f.residueFieldMap x).hom.toAlgebra
  change _ ↔ 0 < Module.finrank (S.residueField (f x)) (X.residueField x)
  have he : IsFinite (f.asFiberHom x ≫ f.fiberToSpecResidueField (f x)) ↔
      Module.Finite (S.residueField (f x)) (X.residueField x) := by
    rw [f.asFiberHom_fiberToSpecResidueField x, IsFinite.SpecMap_iff]
    rfl
  constructor
  · intro hx
    have : IsClosedImmersion (f.asFiberHom x) :=
      IsClosedImmersion.of_isPreimmersion _ (by simpa using hx)
    have : LocallyOfFiniteType (f.fiberToSpecResidueField (f x)) :=
      inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd f (S.fromSpecResidueField (f x))))
    have := he.mp (isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance)
    exact Module.finrank_pos
  · intro hp
    have := he.mpr (Module.finite_of_finrank_pos hp)
    have := locallyOfFiniteType_of_comp (f.asFiberHom x) (f.fiberToSpecResidueField (f x))
    have := (isFinite_iff_locallyOfFiniteType_of_jacobsonSpace
      (f := f.asFiberHom x)).mpr inferInstance
    simpa using (f.asFiberHom x).isClosedMap.isClosed_range

private theorem degrees (g : S ⟶ T) (x : X) :
    (f ≫ g).residueDegree x = g.residueDegree (f x) * f.residueDegree x := by
  let alg' := (g.residueFieldMap (f x)).hom.toAlgebra
  let alg := (f.residueFieldMap x).hom.toAlgebra
  let fullAlg : Algebra (T.residueField (g (f x))) (X.residueField x) :=
    ((f ≫ g).residueFieldMap x).hom.toAlgebra
  have : IsScalarTower (T.residueField (g (f x))) (S.residueField (f x))
      (X.residueField x) := by
    apply IsScalarTower.of_algebraMap_eq'
    exact congrArg CommRingCat.Hom.hom (Scheme.residueFieldMap_comp f g x)
  exact (Module.finrank_mul_finrank (T.residueField (g (f x)))
    (S.residueField (f x)) (X.residueField x)).symm

private theorem global [LocallyOfFiniteType f] [JacobsonSpace S] (x : X) :
    x ∈ closedPoints X ↔ f x ∈ closedPoints S ∧ IsClosed {f.asFiber x} := by
  constructor
  · intro hx
    refine ⟨f.closePoints_subset_preimage_closedPoints hx, ?_⟩
    have he : {f.asFiber x} = (f.fiberι (f x)) ⁻¹' {x} := by
      ext z
      change z = f.asFiber x ↔ f.fiberι (f x) z = x
      exact ⟨fun h => by rw [h, f.fiberι_asFiber], fun h =>
        (f.fiberι (f x)).isEmbedding.injective (h.trans (f.fiberι_asFiber x).symm)⟩
    rw [he]
    exact IsClosed.preimage (f.fiberι _).continuous hx
  · rintro ⟨hs, hc⟩
    have : IsClosedImmersion (f.fiberι (f x)) :=
      IsClosedImmersion.of_isPreimmersion _ (by
        rw [f.range_fiberι]
        exact IsClosed.preimage f.continuous hs)
    change IsClosed {x}
    simpa using (f.fiberι (f x)).isClosedMap _ hc

private theorem norm [LocallyOfFiniteType f] (x : X) (h : IsClosed {f.asFiber x}) :
    Nat.card (X.residueField x) = Nat.card (S.residueField (f x)) ^ f.residueDegree x := by
  let alg := (f.residueFieldMap x).hom.toAlgebra
  have : Module.Finite (S.residueField (f x)) (X.residueField x) :=
    Module.finite_of_finrank_pos ((closed_degree f x).mp h)
  exact Module.natCard_eq_pow_finrank (K := S.residueField (f x))

private def flatten (P : S → Prop) (Q : X → Prop)
    (h : ∀ x : X, Q x ↔ P (f x) ∧ IsClosed {f.asFiber x}) :
    (Σ s : {s : S // P s}, LocalPoint f s.val) ≃ {x : X // Q x} where
  toFun a := ⟨a.2.val, (h a.2.val).mpr ⟨a.2.property.1.symm ▸ a.1.property, a.2.property.2⟩⟩
  invFun x := ⟨⟨f x.val, ((h x.val).mp x.property).1⟩,
    ⟨x.val, rfl, ((h x.val).mp x.property).2⟩⟩
  left_inv := by
    rintro ⟨⟨s, hs⟩, ⟨x, hx, hc⟩⟩
    change f x = s at hx
    subst s
    rfl
  right_inv _ := rfl

private def cycles {A B : Type u} (e : A ≃ B) : Multiset A ≃ Multiset B where
  toFun := Multiset.map e
  invFun := Multiset.map e.symm
  left_inv x := by simp [Multiset.map_map]
  right_inv x := by simp [Multiset.map_map]

private theorem tower [LocallyOfFiniteType f] (g : S ⟶ T) [LocallyOfFiniteType g]
    (t : T) (n : ℕ) : Nonempty (TowerProduct f g t n ≃ Zeta (f ≫ g) t n) := by
  let e : (Σ s : LocalPoint g t, LocalPoint f s.val) ≃ LocalPoint (f ≫ g) t :=
    flatten f (fun s => g s = t ∧ IsClosed {g.asFiber s})
      (fun x => (f ≫ g) x = t ∧ IsClosed {(f ≫ g).asFiber x}) (by
      intro x
      simp only [closed_degree, degrees, Nat.pos_iff_ne_zero, mul_ne_zero_iff,
        Scheme.Hom.comp_apply, and_assoc])
  unfold TowerProduct Zeta
  refine ⟨Equiv.subtypeEquiv (cycles e) ?_⟩
  intro D
  change _ ↔ ((D.map e).map _).sum = n
  rw [Multiset.map_map]
  have hw : (fun a : Σ s : LocalPoint g t, LocalPoint f s.val =>
      g.residueDegree a.1.val * f.residueDegree a.2.val) =
      (fun x : LocalPoint (f ≫ g) t => (f ≫ g).residueDegree x.val) ∘ e := by
    funext a
    change _ = (f ≫ g).residueDegree a.2.val
    rw [degrees, a.2.property.1]
  rw [hw]

private theorem arithmetic [LocallyOfFiniteType f] [JacobsonSpace S] (m : ℕ) :
    Nonempty (ArithmeticProduct f m ≃ HW X m) := by
  let e := flatten f (fun s => s ∈ closedPoints S) (fun x => x ∈ closedPoints X)
    (global f)
  unfold ArithmeticProduct HW
  refine ⟨Equiv.subtypeEquiv (cycles e) ?_⟩
  intro D
  change _ ↔ ((D.map e).map _).prod = m
  rw [Multiset.map_map]
  have hw : (fun a : Σ s : closedPoints S, LocalPoint f s.val =>
      Nat.card (S.residueField a.1.val) ^ f.residueDegree a.2.val) =
      (fun x : closedPoints X => Nat.card (X.residueField x.val)) ∘ e := by
    funext a
    change _ = Nat.card (X.residueField a.2.val)
    rw [norm f _ a.2.property.2, a.2.property.1]
  rw [hw]

end OMA.P_mo_72488

open OMA.P_mo_72488

theorem OMA.solution : type_of% @OMA.S_mo_72488.main := by
  intro X S f hf
  refine ⟨closed_degree f, fun T g _ t n => tower f g t n, ?_⟩
  intro hS hs
  refine ⟨?_, arithmetic f⟩
  intro x
  obtain ⟨hy, hc⟩ := (global f x.val).mp x.property
  have := hs ⟨f x.val, hy⟩
  apply (Nat.card_pos_iff.mp _).2
  rw [norm f _ hc]
  exact pow_pos Nat.card_pos _

