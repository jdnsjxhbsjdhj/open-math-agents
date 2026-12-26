import OMAStatements.S_mo_186379
import Mathlib

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

universe u

namespace OMA_Helpers
open OMA.S_mo_186379

variable {P : Scheme.{u}} {G : Type} [Group G]

lemma hom_mul (ρ : G →* Aut P) (g h : G) : (ρ (g * h)).hom = (ρ h).hom ≫ (ρ g).hom := by
  rw [map_mul]; rfl

lemma act_mul (ρ : G →* Aut P) (g h : G) (x : P) :
    (ρ (g * h)).hom x = (ρ g).hom ((ρ h).hom x) := by
  rw [hom_mul]; simp

lemma act_one (ρ : G →* Aut P) (x : P) : (ρ 1).hom x = x := by
  rw [map_one]; rfl

lemma fixes_act {ρ : G →* Aut P} {g : G} {x : P} (h : FixesPointOver ρ g x) :
    (ρ g).hom x = x := by
  obtain ⟨T, t, ⟨y, rfl⟩, e⟩ := h
  rw [← Scheme.Hom.comp_apply, e]

lemma isClosed_fix [P.IsSeparated] (ρ : G →* Aut P) (g : G) :
    IsClosed {x : P | FixesPointOver ρ g x} := by
  let X : Over (⊤_ Scheme.{u}) := Over.mk (terminal.from P)
  have : IsSeparated X.hom := inferInstanceAs (IsSeparated (terminal.from P))
  let a : X ⟶ X := Over.homMk (ρ g).hom (Subsingleton.elim _ _)
  let i : (equalizer a (𝟙 X)).left ⟶ P := (equalizer.ι a (𝟙 X)).left
  have hc : IsClosed (Set.range i) :=
    (equalizer.ι a (𝟙 X)).left.isClosedEmbedding.isClosed_range
  have hs : {x : P | FixesPointOver ρ g x} = Set.range i := by
    ext x
    constructor
    · rintro ⟨T, t, ⟨y, rfl⟩, e⟩
      let t' : Over.mk (terminal.from T) ⟶ X := Over.homMk t (Subsingleton.elim _ _)
      have h' : t' ≫ a = t' ≫ 𝟙 X := by
        apply Over.OverMorphism.ext
        rw [Category.comp_id]
        exact e
      have h2 : (equalizer.lift t' h').left ≫ i = t := by
        change (equalizer.lift t' h').left ≫ (equalizer.ι a (𝟙 X)).left = t
        rw [← Over.comp_left, equalizer.lift_ι]; rfl
      refine ⟨(equalizer.lift t' h').left y, ?_⟩
      rw [← Scheme.Hom.comp_apply, h2]
    · intro hx
      refine ⟨_, i, hx, ?_⟩
      have := congrArg CommaMorphism.left (equalizer.condition a (𝟙 X))
      rw [Category.comp_id] at this
      exact this
  rw [hs]; exact hc

lemma fixes_conj {ρ : G →* Aut P} {k g : G} {x : P} (h : FixesPointOver ρ g ((ρ k).hom x)) :
    FixesPointOver ρ (k⁻¹ * g * k) x := by
  obtain ⟨T, t, ⟨y, hy⟩, e⟩ := h
  refine ⟨T, t ≫ (ρ k⁻¹).hom, ⟨y, ?_⟩, ?_⟩
  · rw [Scheme.Hom.comp_apply, hy, ← act_mul, inv_mul_cancel, act_one]
  · rw [Category.assoc, ← hom_mul, mul_assoc, mul_inv_cancel, mul_one, hom_mul,
      ← Category.assoc, e]

lemma goodAt [P.IsSeparated] [Finite G] (ρ : G →* Aut P) (hA : AtlasesAreSchemes ρ) (x : P)
    (hx : StabilizerComplemented ρ x) : GoodAt ρ x := by
  obtain ⟨S, K, hS, hK⟩ := hx
  let V : P.Opens := ⟨⋂ k : {k : G // k ∈ K ∧ k ≠ 1}, {x : P | FixesPointOver ρ k x}ᶜ,
    isOpen_iInter_of_finite fun k => (isClosed_fix ρ k).isOpen_compl⟩
  have hV : ∀ y, y ∈ V ↔ ∀ k ∈ K, k ≠ 1 → ¬ FixesPointOver ρ k y := by
    intro y
    change y ∈ (⋂ k : {k : G // k ∈ K ∧ k ≠ 1}, {x : P | FixesPointOver ρ k x}ᶜ) ↔ _
    simp
  have hmem : ∀ k ∈ K, ∀ y ∈ V, (ρ k).hom y ∈ V := by
    intro k hk y hy
    rw [hV] at hy ⊢
    intro g hg hg1 hf
    refine hy _ (K.mul_mem (K.mul_mem (K.inv_mem hk) hg) hk) ?_ (fixes_conj hf)
    intro h
    apply hg1
    have : g = k * (k⁻¹ * g * k) * k⁻¹ := by group
    rw [this, h]; group
  have hst : Stable ρ K V := by
    intro k hk
    ext y
    refine ⟨fun hy => ?_, fun hy => hmem k hk y hy⟩
    have := hmem k⁻¹ (K.inv_mem hk) _ hy
    rwa [← act_mul, inv_mul_cancel, act_one] at this
  have hxV : x ∈ V := by
    rw [hV]
    intro k hk h1 hf
    exact h1 (Subgroup.disjoint_def.1 hK.disjoint ((hS k).2 (fixes_act hf)) hk)
  obtain ⟨Y, π, hπ, hinv⟩ := hA K V hst (fun k hk h1 y hy => (hV y).1 hy k hk h1)
  obtain ⟨x', hx'⟩ : ∃ x' : (V : Scheme.{u}), V.ι x' = x := ⟨⟨x, hxV⟩, rfl⟩
  obtain ⟨W, hW, hxW, -⟩ := exists_isAffineOpen_mem_and_subset (x := π x') (U := ⊤) trivial
  let U : P.Opens := V.ι ''ᵁ (π ⁻¹ᵁ W)
  have hU : IsAffineOpen U := (hW.preimage π).image_of_isOpenImmersion V.ι
  have hKU : ∀ k ∈ K, (ρ k).hom x ∈ U := by
    intro k hk
    have hr : Set.range (V.ι ≫ (ρ k).hom) ⊆ Set.range V.ι := by
      rintro _ ⟨y, rfl⟩
      rw [Scheme.Opens.range_ι, Scheme.Hom.comp_apply]
      exact hmem k hk _ y.2
    let t := IsOpenImmersion.lift V.ι (V.ι ≫ (ρ k).hom) hr
    have ht : t ≫ V.ι = V.ι ≫ (ρ k).hom := IsOpenImmersion.lift_fac _ _ _
    have e := hinv k hk _ (𝟙 _) t (by rw [ht, Category.id_comp])
    refine ⟨t x', ?_, ?_⟩
    · change π (t x') ∈ W
      rw [← Scheme.Hom.comp_apply, ← e, Category.id_comp]
      exact hxW
    · change V.ι (t x') = _
      rw [← Scheme.Hom.comp_apply, ht, Scheme.Hom.comp_apply, hx']
  have hGU : ∀ g, (ρ g).hom x ∈ U := by
    intro g
    obtain ⟨⟨s, k⟩, h⟩ := hK.2 g⁻¹
    have hg : g = (k : G)⁻¹ * (s : G)⁻¹ := by
      rw [← mul_inv_rev]; exact (inv_eq_iff_eq_inv.1 h.symm)
    rw [hg, act_mul, (hS _).1 (S.inv_mem s.2)]
    exact hKU _ (K.inv_mem k.2)
  have hI : ∀ y, y ∈ (⨅ g : G, (ρ g).hom ⁻¹ᵁ U) ↔ ∀ g, (ρ g).hom y ∈ U := by
    intro y
    rw [← SetLike.mem_coe, TopologicalSpace.Opens.coe_iInf]
    · simp
  have hiso : ∀ g, IsIso (ρ g).hom := fun g => Iso.isIso_hom (ρ g)
  refine ⟨⨅ g : G, (ρ g).hom ⁻¹ᵁ U, (hI x).2 hGU,
    IsAffineOpen.iInf fun g => have := hiso g; hU.preimage _, ?_⟩
  intro k _
  ext y
  change (ρ k).hom y ∈ (⨅ g : G, (ρ g).hom ⁻¹ᵁ U) ↔ y ∈ (⨅ g : G, (ρ g).hom ⁻¹ᵁ U)
  rw [hI, hI]
  refine ⟨fun h g => ?_, fun h g => ?_⟩
  · have := h (g * k⁻¹)
    rwa [← act_mul, inv_mul_cancel_right] at this
  · rw [← act_mul]; exact h _

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_186379.main := by
  intro P _ _
  refine ⟨fun G _ _ ρ hA => ⟨OMA_Helpers.goodAt ρ hA, fun h x => ?_⟩,
    fun G _ _ _ ρ hA x => ?_⟩
  · obtain ⟨y, hy, hc⟩ := (isClosed_closure (s := {x})).exists_closed_singleton
      (Set.singleton_nonempty x).closure
    obtain ⟨U, hyU, hU, hs⟩ := OMA_Helpers.goodAt ρ hA y (h y hc)
    exact ⟨U, (specializes_iff_mem_closure.2 hy).mem_open U.2 hyU, hU, hs⟩
  · let S : Subgroup G :=
      { carrier := {g | (ρ g).hom x = x}
        one_mem' := OMA_Helpers.act_one ρ x
        mul_mem' := fun {a b} ha hb => by
          change (ρ (a * b)).hom x = x
          rw [OMA_Helpers.act_mul, show (ρ b).hom x = x from hb]; exact ha
        inv_mem' := fun {a} ha => by
          change (ρ a⁻¹).hom x = x
          have ha' : (ρ a).hom x = x := ha
          conv_lhs => rw [← ha']
          rw [← OMA_Helpers.act_mul, inv_mul_cancel, OMA_Helpers.act_one] }
    obtain ⟨K, hK⟩ := exists_isCompl S
    refine OMA_Helpers.goodAt ρ hA x ⟨S, K, fun g => Iff.rfl, ?_⟩
    refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ hK.disjoint ?_
    rw [← Subgroup.mul_normal, hK.sup_eq_top, Subgroup.coe_top]
