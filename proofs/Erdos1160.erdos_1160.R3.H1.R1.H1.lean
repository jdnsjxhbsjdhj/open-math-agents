import OMAReductions.R_Erdos1160_erdos_1160_R3_H1_R1

/-! Doubling the order by adjoining a factor of order two. -/

open CategoryTheory Erdos1160

namespace Doubling

private abbrev C := Multiplicative (ZMod 2)

private theorem cancelTwo {G H : Type} [Group G] [Group H] [Finite H]
    (hc : Nat.card G = Nat.card H) (e : G × C ≃* H × C) : Nonempty (G ≃* H) := by
  let p := (MonoidHom.fst H C).comp e.toMonoidHom
  let i := MonoidHom.inl G C
  suffices ∃ f : G →* H, Function.Injective f by
    obtain ⟨f, hf⟩ := this
    exact ⟨MulEquiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).2 ⟨hf, hc⟩)⟩
  by_cases hi : Function.Injective (p.comp i)
  · exact ⟨_, hi⟩
  rw [injective_iff_map_eq_one] at hi
  push Not at hi
  obtain ⟨a, ha, hne⟩ := hi
  change (e (a, 1)).1 = 1 at ha
  have hn : (e (a, 1)).2 ≠ 1 := by
    intro h
    exact hne (congrArg Prod.fst (e.injective ((Prod.ext ha h : e (a, 1) = 1).trans
      (map_one e).symm)))
  -- The graph of the second coordinate avoids the unique nonidentity kernel element.
  let s := (MonoidHom.snd H C).comp (e.toMonoidHom.comp i)
  refine ⟨p.comp ((MonoidHom.id G).prod s), (injective_iff_map_eq_one _).2 ?_⟩
  intro x hx
  change (e (x, s x)).1 = 1 at hx
  by_cases h : (e (x, s x)).2 = 1
  · exact congrArg Prod.fst (e.injective ((Prod.ext hx h : e (x, s x) = 1).trans
      (map_one e).symm))
  have unique : ∀ u v : C, u ≠ 1 → v ≠ 1 → u = v := by decide
  have he : (x, s x) = (a, (1 : C)) :=
    e.injective (Prod.ext (hx.trans ha.symm) (unique _ _ h hn))
  obtain rfl : x = a := congrArg Prod.fst he
  exact (hn (congrArg Prod.snd he)).elim

private abbrev Q := Quotient (isIsomorphicSetoid FiniteGrp.{0})
private abbrev cl : FiniteGrp.{0} → Q := Quotient.mk _
private abbrev classes (n : ℕ) := cl '' {G : FiniteGrp.{0} | Nat.card G = n}

private theorem sound {G H : FiniteGrp.{0}} (e : G ≃* H) : cl G = cl H :=
  Quotient.sound ⟨(fullyFaithfulInducedFunctor FiniteGrp.toGrp).preimageIso
    (MulEquiv.toGrpIso (X := G.toGrp) (Y := H.toGrp) e)⟩

private theorem exactIso {G H : FiniteGrp.{0}} (h : cl G = cl H) : Nonempty (G ≃* H) := by
  obtain ⟨i⟩ : Nonempty (G ≅ H) := Quotient.exact h
  exact ⟨Iso.groupIsoToMulEquiv ((inducedFunctor FiniteGrp.toGrp).mapIso i)⟩

private theorem cardOut {n : ℕ} {q : Q} (h : q ∈ classes n) : Nat.card q.out = n := by
  obtain ⟨G, hG, rfl⟩ := h
  obtain ⟨e⟩ := exactIso (G := (cl G).out) (H := G) (Quotient.out_eq _)
  exact (Nat.card_congr e.toEquiv).trans hG

private theorem finiteClasses (n : ℕ) : (classes n).Finite := by
  classical
  let E (q : classes n) : q.val.out ≃ Fin n :=
    letI := Fintype.ofFinite q.val.out
    Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card]; exact cardOut q.property)
  let table (q : classes n) (x y : Fin n) :=
    E q ((E q).symm x * (E q).symm y)
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective table
  intro q r h
  let e : q.val.out ≃* r.val.out :=
    { (E q).trans (E r).symm with
      map_mul' := by
        intro x y
        apply (E r).injective
        have he := congrFun (congrFun h (E q x)) (E q y)
        simpa [table] using he }
  exact Subtype.ext (q.val.out_eq.symm.trans ((sound e).trans r.val.out_eq))

theorem step (n : ℕ) : g n ≤ g (n * 2) := by
  let f (q : Q) := cl (FiniteGrp.of (q.out × C))
  apply Set.ncard_le_ncard_of_injOn (s := classes n) (t := classes (n * 2)) f _ _ (finiteClasses _)
  · intro q h
    refine ⟨_, ?_, rfl⟩
    change Nat.card (q.out × C) = n * 2
    rw [Nat.card_prod, cardOut h, show Nat.card C = 2 by
      rw [Nat.card_eq_fintype_card]; decide]
  · intro q h r hr he
    obtain ⟨e⟩ := exactIso he
    obtain ⟨i⟩ := cancelTwo ((cardOut h).trans (cardOut hr).symm) e
    exact q.out_eq.symm.trans ((sound i).trans r.out_eq)

end Doubling

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_R3_H1_R1.H1 := by
  intro k
  rw [pow_succ]
  exact Doubling.step _
