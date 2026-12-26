import OMAStatements.S_mo_429115

namespace OMA.P_mo_429115

open OMA.S_mo_429115
open CategoryTheory MonoidalCategory Limits Pretriangulated

universe v u

variable {K : Type u} [Category.{v} K] [Preadditive K] [HasZeroObject K] [HasShift K ℤ]
  [∀ n : ℤ, (shiftFunctor K n).Additive] [Pretriangulated K] [MonoidalCategory K]

lemma isoc {J : K → Prop} (hJ : IsThickIdeal K J) {X Y : K} (e : X ≅ Y) (h : J Y) : J X :=
  hJ.retract X Y ⟨Retract.ofIso e⟩ h

variable [SymmetricCategory K] [MonoidalPreadditive K] [∀ x : K, (tensorLeft x).CommShift ℤ]
  [∀ x : K, (tensorLeft x).IsTriangulated]

lemma tz (y : K) {X : K} (h : IsZero X) : IsZero (y ⊗ X) := (tensorLeft y).map_isZero h

lemma zeroIdeal : IsThickIdeal K (fun X => IsZero X) where
  zero _ h := h
  shift X n h := (shiftFunctor K n).map_isZero h
  ext T hT h1 h3 := Triangle.isZero₂_of_isZero₁₃ T hT h1 h3
  retract X Y := fun ⟨r⟩ h => by
    rw [IsZero.iff_id_eq_zero, ← r.retract, h.eq_of_tgt r.i 0, zero_comp]
  tensor X Y h := tz Y h

lemma colon {J : K → Prop} (hJ : IsThickIdeal K J) (y : K) : IsThickIdeal K (fun z => J (y ⊗ z)) where
  zero X h := hJ.zero _ (tz y h)
  shift X n h := isoc hJ (((tensorLeft y).commShiftIso n).app X) (hJ.shift _ n h)
  ext T hT h1 h3 := hJ.ext _ ((tensorLeft y).map_distinguished T hT) h1 h3
  retract X Y := fun ⟨r⟩ h => hJ.retract _ _ ⟨r.map (tensorLeft y)⟩ h
  tensor X Y h := isoc hJ ((α_ y Y X).symm ≪≫ whiskerRightIso (β_ y Y) X ≪≫ α_ Y y X) (hJ.tensor _ Y h)

lemma colon_ge {J : K → Prop} (hJ : IsThickIdeal K J) (y : K) : J ≤ (fun z => J (y ⊗ z)) :=
  fun z h => hJ.tensor z y h

lemma exists_prime (c : K) (hc : ¬ IsZero c) (e : c ≅ c ⊗ c) : ∃ P : Spc K, P ∈ supp c := by
  let S : Set (K → Prop) := {J | IsThickIdeal K J ∧ ¬ J c}
  obtain ⟨J, -, hJ⟩ := zorn_le_nonempty₀ S (by
    intro C hC hchain J₀ hJ₀
    refine ⟨fun X => ∃ J ∈ C, J X, ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩, fun J hJ X hX => ⟨J, hJ, hX⟩⟩
    · exact fun X h => ⟨J₀, hJ₀, (hC hJ₀).1.zero X h⟩
    · rintro X n ⟨J, hJ, h⟩
      exact ⟨J, hJ, (hC hJ).1.shift X n h⟩
    · rintro T hT ⟨J, hJ, h⟩ ⟨J', hJ', h'⟩
      rcases hchain.total hJ hJ' with hle | hle
      · exact ⟨J', hJ', (hC hJ').1.ext T hT (hle _ h) h'⟩
      · exact ⟨J, hJ, (hC hJ).1.ext T hT h (hle _ h')⟩
    · rintro X Y r ⟨J, hJ, h⟩
      exact ⟨J, hJ, (hC hJ).1.retract X Y r h⟩
    · rintro X Y ⟨J, hJ, h⟩
      exact ⟨J, hJ, (hC hJ).1.tensor X Y h⟩
    · rintro ⟨J, hJ, h⟩
      exact (hC hJ).2 h) (fun X => IsZero X) ⟨zeroIdeal, hc⟩
  have hid : IsThickIdeal K J := hJ.prop.1
  have hJc : ¬ J c := hJ.prop.2
  have up : ∀ y z : K, J (y ⊗ z) → ¬ J z → J (y ⊗ c) := by
    intro y z hyz hz
    by_contra hcon
    exact hz (hJ.le_of_ge (y := fun z => J (y ⊗ z)) ⟨colon hid y, hcon⟩ (colon_ge hid y) z hyz)
  refine ⟨⟨J, hid, ?_, ?_⟩, hJc⟩
  · intro h1
    exact hJc (isoc hid (ρ_ c).symm (hid.tensor _ c h1))
  · intro X Y hXY
    by_contra hcon
    push Not at hcon
    have h1 : J (X ⊗ c) := up X Y hXY hcon.2
    have h2 : J (c ⊗ c) := up c X (isoc hid (β_ c X) h1) hcon.1
    exact hJc (isoc hid e h2)

lemma supp_closed (x : K) : IsClosed (supp x) :=
  ⟨TopologicalSpace.isOpen_generateFrom_of_mem ⟨x, rfl⟩⟩

lemma none_mem {U : Set Chrom} (hU : IsOpen U) : U.Nonempty → (none : Option (Nat.Primes × ℕ∞)) ∈ U := by
  induction hU with
  | basic s hs =>
    rintro -
    obtain ⟨p, n, rfl⟩ := hs
    rintro ⟨m, -, h⟩
    cases h
  | univ => exact fun _ => trivial
  | inter s t _ _ h1 h2 => exact fun ⟨x, hx⟩ => ⟨h1 ⟨x, hx.1⟩, h2 ⟨x, hx.2⟩⟩
  | sUnion S _ h =>
    rintro ⟨x, s, hs, hx⟩
    exact ⟨s, hs, h s hs ⟨x, hx⟩⟩

lemma chrom_irred : IrreducibleSpace Chrom where
  toPreirreducibleSpace := ⟨fun U V hU hV ⟨x, _, hx⟩ ⟨y, _, hy⟩ =>
    ⟨(none : Option (Nat.Primes × ℕ∞)), trivial, none_mem hU ⟨x, hx⟩, none_mem hV ⟨y, hy⟩⟩⟩
  toNonempty := ⟨(none : Option (Nat.Primes × ℕ∞))⟩

lemma part1 (a b : K) (f : a ⟶ 𝟙_ K) (g : 𝟙_ K ⟶ b) (h : b ⟶ a⟦(1 : ℤ)⟧)
    (hT : Triangle.mk f g h ∈ distTriang K) (hab : IsZero (a ⊗ b)) (ha : ¬ IsZero a) (hb : ¬ IsZero b) :
    (supp a).Nonempty ∧ (supp b).Nonempty ∧ Disjoint (supp a) (supp b) ∧ supp a ∪ supp b = Set.univ := by
  have hTa := (tensorLeft a).map_distinguished _ hT
  have hTb := (tensorLeft b).map_distinguished _ hT
  have hba : IsZero (b ⊗ a) := hab.of_iso (β_ b a)
  have i1 : IsIso ((tensorLeft a).map f) := (Triangle.isZero₃_iff_isIso₁ _ hTa).1 hab
  have i2 : IsIso ((tensorLeft b).map g) := (Triangle.isZero₁_iff_isIso₂ _ hTb).1 hba
  have ea : a ≅ a ⊗ a := (ρ_ a).symm ≪≫ (asIso ((tensorLeft a).map f)).symm
  have eb : b ≅ b ⊗ b := (ρ_ b).symm ≪≫ (asIso ((tensorLeft b).map g))
  refine ⟨exists_prime a ha ea, exists_prime b hb eb, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro P h1 h2
    rcases P.2.prime a b (P.2.zero _ hab) with h3 | h3
    · exact h1 h3
    · exact h2 h3
  · refine Set.eq_univ_of_forall fun P => ?_
    by_contra hcon
    rw [Set.mem_union, not_or] at hcon
    have h1 : P.1 a := not_not.1 hcon.1
    have h2 : P.1 b := not_not.1 hcon.2
    exact P.2.proper (P.2.ext _ hT h1 h2)

end OMA.P_mo_429115

open OMA.P_mo_429115 OMA.S_mo_429115

theorem OMA.solution : type_of% @OMA.S_mo_429115.main := by
  refine ⟨?_, chrom_irred⟩
  intro K _ _ _ _ _ _ _ _ _ _ _ a b f g h hT hab ha hb
  obtain ⟨n1, n2, d, un⟩ := part1 a b f g h hT hab ha hb
  have hn : ¬ PreconnectedSpace (Spc K) := by
    intro hp
    have hcompl : (supp a)ᶜ = supp b := (isCompl_iff.2 ⟨d, codisjoint_iff.2 un⟩).compl_eq
    have hcl : IsClopen (supp a) := ⟨supp_closed a, by
      rw [← compl_compl (supp a), hcompl]; exact (supp_closed b).isOpen_compl⟩
    rcases isClopen_iff.1 hcl with h0 | h0
    · exact n1.ne_empty h0
    · rw [h0, Set.compl_univ] at hcompl
      exact n2.ne_empty hcompl.symm
  refine ⟨⟨supp_closed a, supp_closed b, n1, n2, d, un⟩, hn, ⟨fun e => hn ?_⟩⟩
  have := chrom_irred
  exact ⟨by rw [← e.symm.surjective.range_eq]; exact isPreconnected_range e.symm.continuous⟩
