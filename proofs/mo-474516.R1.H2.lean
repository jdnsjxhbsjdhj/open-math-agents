import OMAReductions.R_mo_474516_R1

/-!
# Finiteness of invariants and abelianization

Credit: @MonMothma1ABY. The argument follows @Harry-Jing's note #3121664
on mo-474516 and the reduction by @bigdegenenergy. For a cyclic module V
we use the exact sequence of the invariant subgroup I in V directly:
H₁(G,V/I) → H₀(G,I) → H₀(G,V). Both V and its quotient are generated
by one orbit. The outer terms are finitely generated, and H₀(G,I) ≃ I.
-/

open CategoryTheory Representation
namespace MSecond

lemma middle {C : ShortComplex (ModuleCat ℤ)} (ex : C.Exact)
    (h1 : Module.Finite ℤ C.X₁) (h3 : Module.Finite ℤ C.X₃) :
    Module.Finite ℤ C.X₂ := by
  refine ⟨Submodule.fg_of_fg_map_of_fg_inf_ker C.g.hom ?_ ?_⟩
  · exact Module.Finite.iff_fg.mp (by infer_instance)
  · rw [top_inf_eq,←ex.moduleCat_range_eq_ker]
    exact Module.Finite.iff_fg.mp (by infer_instance)

lemma homology_middle {G : Type} [Group G] {X : ShortComplex (Rep ℤ G)}
    (hex : X.ShortExact)
    (h1 : Module.Finite ℤ (groupHomology X.X₃ 1))
    (h0 : Module.Finite ℤ (groupHomology X.X₂ 0)) :
    Module.Finite ℤ (groupHomology X.X₁ 0) := by
  exact middle (groupHomology.mapShortComplex₁_exact hex (i:=1) (j:=0) rfl) h1 h0

lemma module_cyclic {G V : Type} [Group G] [AddCommGroup V] (ρ : Representation ℤ G V)
    (x : V) (hx : ∀ y, y ∈ Submodule.span ℤ (Set.range fun g => ρ g x)) :
    Module.Finite (MonoidAlgebra ℤ G) ρ.asModule := by
  classical
  refine ⟨⟨{ρ.asModuleEquiv.symm x},top_unique ?_⟩⟩
  intro z hz; clear hz
  obtain ⟨y,rfl⟩ := ρ.asModuleEquiv.symm.surjective z
  induction hx y using Submodule.span_induction with
  | mem y h =>
    obtain ⟨g,rfl⟩ := h
    rw [ρ.asModuleEquiv_symm_map_rho]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  | zero => rw [map_zero];exact zero_mem _
  | add a b _ _ h k => rw [map_add];exact add_mem h k
  | smul a b _ h => rw [ρ.asModuleEquiv_symm_map_smul];exact Submodule.smul_mem _ _ h

lemma hzero_cyclic {G V : Type} [Group G] [AddCommGroup V] (ρ : Representation ℤ G V)
    (x : V) (hx : ∀ y, y ∈ Submodule.span ℤ (Set.range fun g => ρ g x)) :
    Module.Finite ℤ (groupHomology (Rep.of ρ) 0) := by
  classical
  have hf : Module.Finite ℤ ρ.Coinvariants := by
    refine ⟨⟨{Coinvariants.mk ρ x},top_unique ?_⟩⟩
    intro z hz; clear hz
    obtain ⟨y,rfl⟩ := Coinvariants.mk_surjective ρ z
    induction hx y using Submodule.span_induction with
    | mem y h =>
      obtain ⟨g,rfl⟩ := h
      rw [Coinvariants.mk_self_apply]
      exact Submodule.subset_span (by simp)
    | zero => rw [map_zero];exact zero_mem _
    | add a b _ _ h k => rw [map_add];exact add_mem h k
    | smul a b _ h => rw [map_smul];exact Submodule.smul_mem _ _ h
  let e := groupHomology.H0Iso (Rep.of ρ)
  have : Module.Finite ℤ ((Rep.coinvariantsFunctor ℤ G).obj (Rep.of ρ)) := hf
  exact Module.Finite.of_surjective e.inv.hom ((ModuleCat.epi_iff_surjective _).mp inferInstance)

lemma reflect_exact {R G : Type} [CommRing R] [Group G] (X : ShortComplex (Rep R G))
    (h : (X.map (forget₂ (Rep R G) (ModuleCat R))).Exact) : X.Exact :=
  (forget₂ (Rep R G) (ModuleCat R)).reflects_exact_of_faithful _ h

lemma trivial_sub {G V : Type} [Group G] [AddCommGroup V] (ρ : Representation ℤ G V)
    (W : Submodule ℤ V) (hw : ∀ x ∈ W, ∀ g : G, ρ g x = x)
    (hs : ∀ g : G, W ≤ W.comap (ρ g))
    (hq : Module.Finite ℤ (groupHomology (Rep.of (ρ.quotient W hs)) 1))
    (h0 : Module.Finite ℤ (groupHomology (Rep.of ρ) 0)) : Module.Finite ℤ W := by
  let A := Rep.trivial ℤ G W
  let i : A ⟶ Rep.of ρ := Rep.ofHom ⟨W.subtype, fun g => by
    ext x
    exact (hw x x.property g).symm⟩
  let p := (Rep.of ρ).mkQ W hs
  let X : ShortComplex (Rep ℤ G) := ShortComplex.mk i p (by
    ext x
    exact (Submodule.Quotient.mk_eq_zero _).2 x.property)
  have ex : X.ShortExact := {
    exact := reflect_exact X <|
      (ShortComplex.moduleCat_exact_iff _).2 fun x hx =>
        ⟨(⟨x,(Submodule.Quotient.mk_eq_zero W).1 hx⟩ : W),rfl⟩
    mono_f := (Rep.mono_iff_injective _).2 fun _ _ h => Subtype.ext h
    epi_g := (Rep.epi_iff_surjective _).2 (Submodule.mkQ_surjective W) }
  have : Module.Finite ℤ (groupHomology A 0) := homology_middle ex hq h0
  let e := groupHomology.H0IsoOfIsTrivial A
  exact Module.Finite.of_surjective e.hom.hom ((ModuleCat.epi_iff_surjective _).mp inferInstance)

lemma cyclic_invariants {G V : Type} [Group G] [AddCommGroup V]
    (hG : ∀ (U : Type) [AddCommGroup U] (σ : Representation ℤ G U),
      Module.Finite (MonoidAlgebra ℤ G) σ.asModule →
      Module.Finite ℤ (groupHomology (Rep.of σ) 1))
    (ρ : Representation ℤ G V) (x : V)
    (hx : ∀ y, y ∈ Submodule.span ℤ (Set.range fun g => ρ g x)) :
    ρ.invariants.FG := by
  let W := ρ.invariants
  have hw : ∀ x ∈ W, ∀ g : G, ρ g x = x := fun _ hx => hx
  have hs : ∀ g : G, W ≤ W.comap (ρ g) := by
    intro g y hy
    change ρ g y ∈ W
    rwa [hw y hy g]
  refine Module.Finite.iff_fg.mp (trivial_sub ρ W hw hs ?_ (hzero_cyclic ρ x hx))
  apply hG
  apply module_cyclic _ (W.mkQ x)
  intro z
  obtain ⟨y,rfl⟩ := W.mkQ_surjective z
  induction hx y using Submodule.span_induction with
  | mem y h =>
    obtain ⟨g,rfl⟩ := h
    exact Submodule.subset_span ⟨g,rfl⟩
  | zero => rw [map_zero];exact zero_mem _
  | add a b _ _ h k => rw [map_add];exact add_mem h k
  | smul a b _ h => rw [map_smul];exact Submodule.smul_mem _ _ h

set_option maxHeartbeats 1000000 in
theorem invariants_fg (G : Type) [Group G]
    (hG : ∀ (V : Type) [AddCommGroup V] (ρ : Representation ℤ G V),
      Module.Finite (MonoidAlgebra ℤ G) ρ.asModule →
      Module.Finite ℤ (groupHomology (Rep.of ρ) 1))
    (K : Ideal (MonoidAlgebra ℤ G)) :
    ∃ s : Finset (MonoidAlgebra ℤ G ⧸ K),
      (∀ x ∈ s, ∀ g : G, MonoidAlgebra.single g (1 : ℤ) • x = x) ∧
      ∀ x : MonoidAlgebra ℤ G ⧸ K,
        (∀ g : G, MonoidAlgebra.single g (1 : ℤ) • x = x) →
        x ∈ Submodule.span ℤ (s : Set (MonoidAlgebra ℤ G ⧸ K)) := by
  let ρ : Representation ℤ G (MonoidAlgebra ℤ G ⧸ K) := Representation.ofModule' _
  have act (g : G) (x : MonoidAlgebra ℤ G ⧸ K) :
      ρ g x = MonoidAlgebra.single g (1 : ℤ) • x := by
    unfold ρ Representation.ofModule'
    rw [MonoidAlgebra.lift_symm_apply]
    rfl
  have hx : ∀ y, y ∈ Submodule.span ℤ (Set.range fun g => ρ g (K.mkQ 1)) := by
    intro y
    obtain ⟨z,rfl⟩ := K.mkQ_surjective y
    induction z using MonoidAlgebra.induction_on with
    | of g =>
      apply Submodule.subset_span
      refine ⟨g,?_⟩
      dsimp only
      rw [act,←map_smul,MonoidAlgebra.of_apply,smul_eq_mul,mul_one]
    | add a b ha hb => rw [map_add];exact add_mem ha hb
    | smul c a ha =>
      rw [map_zsmul]
      exact Submodule.smul_mem _ c ha
  obtain ⟨s,hs⟩ := cyclic_invariants hG ρ (K.mkQ 1) hx
  refine ⟨s,?_,?_⟩
  · intro x h g
    rw [←act]
    have hi : x ∈ ρ.invariants := by rw [←hs];exact Submodule.subset_span h
    exact hi g
  · intro x h
    rw [hs]
    exact fun g => (act g x).trans (h g)

end MSecond

-- The trivial-module case in @Harry-Jing's root note #3121664.
lemma ab_fg (G : Type) [Group G]
    (hG : ∀ (V : Type) [AddCommGroup V] (ρ : Representation ℤ G V),
      Module.Finite (MonoidAlgebra ℤ G) ρ.asModule →
      Module.Finite ℤ (groupHomology (Rep.of ρ) 1)) :
    Group.FG (Abelianization G) := by
  have : Module.Finite ℤ (Representation.trivial ℤ G ℤ).asModule :=
    Module.Finite.equiv (Representation.trivial ℤ G ℤ).asModuleEquiv.symm
  have h := hG ℤ (Representation.trivial ℤ G ℤ)
    (Module.Finite.of_restrictScalars_finite ℤ (MonoidAlgebra ℤ G) _)
  let e := groupHomology.H1AddEquivOfIsTrivial (Rep.trivial ℤ G ℤ)
  let f := TensorProduct.rid ℤ (Additive (Abelianization G))
  apply GroupFG.iff_add_fg.mpr
  apply Module.Finite.iff_addGroup_fg.mp
  exact (Module.Finite.equiv_iff (e.toIntLinearEquiv.trans f)).mp h

theorem OMA.solution : OMA.R_mo_474516_R1.H2 := by
  intro G _ hG
  exact ⟨MSecond.invariants_fg G hG, ab_fg G hG⟩

