import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R3
import Mathlib.Algebra.Group.Ext
import Mathlib.Algebra.Group.TransferInstance

/-!
# Monotonicity of the number of groups of order 2^k

Taking the direct product with the cyclic group of order two gives an injection
on isomorphism classes of groups of each fixed order. We prove cancellation
for this factor by choosing a graph on which the first projection is injective.
-/

open CategoryTheory Erdos1160

private abbrev C₂ := Multiplicative (ZMod 2)

-- Choose a graph in G × C₂ avoiding the preimage of the unique nonidentity
-- element of {1} × C₂. Projection to H is then injective on its image.
private lemma cancelTwo {G H : Type} [Group G] [Group H] [Finite H]
    (hcard : Nat.card G = Nat.card H) (e : G × C₂ ≃* H × C₂) :
    Nonempty (G ≃* H) := by
  let u : C₂ := Multiplicative.ofAdd 1
  let p := e.symm (1, u)
  have avoid : ∃ t : G →* C₂, t p.1 ≠ p.2 := by
    by_cases hp : p.2 = 1
    · refine ⟨(MonoidHom.snd H C₂).comp
        (e.toMonoidHom.comp (MonoidHom.inl G C₂)), ?_⟩
      change (e (p.1, 1)).2 ≠ p.2
      have he : e p = (1, u) := e.apply_symm_apply _
      rw [show (p.1, (1 : C₂)) = p from Prod.ext rfl hp.symm, he, hp]
      exact show u ≠ 1 by decide
    · exact ⟨1, Ne.symm hp⟩
  obtain ⟨t, ht⟩ := avoid
  let f : G →* H := (MonoidHom.fst H C₂).comp
    (e.toMonoidHom.comp ((MonoidHom.id G).prod t))
  refine ⟨MulEquiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr
    ⟨(injective_iff_map_eq_one f).mpr ?_, hcard⟩)⟩
  intro x hx
  change (e (x, t x)).1 = 1 at hx
  have casesTwo : ∀ z : C₂, z = 1 ∨ z = u := by decide
  rcases casesTwo (e (x, t x)).2 with h | h
  · have h1 : e (x, t x) = 1 := Prod.ext hx h
    exact congrArg Prod.fst (e.injective (h1.trans (map_one e).symm))
  · have he : (x, t x) = p :=
      e.injective ((Prod.ext hx h).trans (e.apply_symm_apply (1, u)).symm)
    exact (ht (by rw [← he])).elim

-- The passage between multiplication-preserving equivalences and categorical
-- isomorphisms follows the corresponding lemmas in Erdos1160.erdos_1160.R2.
private lemma isoOfEquiv {G H : FiniteGrp.{0}} (e : G ≃* H) : Nonempty (G ≅ H) :=
  ⟨{ hom := FiniteGrp.ofHom e.toMonoidHom
     inv := FiniteGrp.ofHom e.symm.toMonoidHom
     hom_inv_id := by ext x; exact e.symm_apply_apply x
     inv_hom_id := by ext x; exact e.apply_symm_apply x }⟩

private def equivOfIso {G H : FiniteGrp.{0}} (e : G ≅ H) : G ≃* H where
  toFun := e.hom.hom.hom
  invFun := e.inv.hom.hom
  left_inv x := congrArg (fun f : G ⟶ G => f.hom.hom x) e.hom_inv_id
  right_inv x := congrArg (fun f : H ⟶ H => f.hom.hom x) e.inv_hom_id
  map_mul' := e.hom.hom.hom.map_mul

private abbrev classes (n : ℕ) :=
  Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = n}

-- A group structure on Fin n is determined by its multiplication table.
private lemma finiteClasses (n : ℕ) : (classes n).Finite := by
  have : Finite (Group (Fin n)) :=
    Finite.of_injective (fun g : Group (Fin n) => g.mul) (fun _ _ h => Group.ext h)
  let q := fun s : Group (Fin n) =>
    Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (@FiniteGrp.of (Fin n) s _)
  refine (Set.finite_range q).subset ?_
  rintro _ ⟨G, hG, rfl⟩
  let e : G ≃ Fin n := Finite.equivFinOfCardEq hG
  refine ⟨e.symm.group, Quotient.sound ?_⟩
  exact isoOfEquiv e.symm.mulEquiv

private lemma doubleOrder (n : ℕ) : g n ≤ g (n * 2) := by
  let Q := Quotient (isIsomorphicSetoid FiniteGrp.{0})
  let F : Q → Q := Quotient.lift
    (fun G => Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (FiniteGrp.of (G × C₂)))
    (fun _ _ ⟨e⟩ => Quotient.sound
      (isoOfEquiv ((equivOfIso e).prodCongr (MulEquiv.refl C₂))))
  refine Set.ncard_le_ncard_of_injOn F ?_ ?_ (finiteClasses (n * 2))
  · rintro _ ⟨G, hG, rfl⟩
    refine ⟨FiniteGrp.of (G × C₂), ?_, rfl⟩
    change Nat.card (G × C₂) = n * 2
    rw [Nat.card_prod, hG, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  · rintro _ ⟨G, hG, rfl⟩ _ ⟨H, hH, rfl⟩ h
    obtain ⟨e⟩ := Quotient.exact h
    have hc : Nat.card G = Nat.card H := Eq.trans hG (Eq.symm hH)
    obtain ⟨i⟩ := cancelTwo hc (equivOfIso e)
    exact Quotient.sound (isoOfEquiv i)

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R3.H1 := by
  apply monotone_nat_of_le_succ
  intro k
  simpa only [pow_succ] using doubleOrder (2 ^ k)
