import OMAStatements.S_mo_495770

open OMA.S_mo_495770

namespace OMA.P_mo_495770

lemma sameComponent {X Y : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    [TopologicalSpace Y] {g : X → Y} (hg : Continuous g) (x y : X) :
    ConnectedComponents.mk (g x) = ConnectedComponents.mk (g y) := by
  apply ConnectedComponents.coe_eq_coe'.2
  exact hg.mapsTo_connectedComponent y
    (by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact Set.mem_univ x)

lemma cardSum : Nat.card (ConnectedComponents (Circle ⊕ Circle)) = 2 := by
  let g : Bool → ConnectedComponents (Circle ⊕ Circle) := fun b =>
    ConnectedComponents.mk (if b then Sum.inr 1 else Sum.inl 1)
  have hne : g false ≠ g true := by
    intro h
    have hm : (Sum.inr (1 : Circle) : Circle ⊕ Circle) ∈
        connectedComponent (Sum.inl 1 : Circle ⊕ Circle) :=
      ConnectedComponents.coe_eq_coe'.1 h.symm
    have hr := isClopen_range_inl.connectedComponent_subset
      (Set.mem_range_self (f := (Sum.inl : Circle → Circle ⊕ Circle)) 1) hm
    obtain ⟨x, hx⟩ := hr
    cases hx
  have hb : Function.Bijective g := by
    constructor
    · intro a b h
      cases a <;> cases b
      · rfl
      · exact (hne h).elim
      · exact (hne h.symm).elim
      · rfl
    · intro c
      obtain ⟨s, rfl⟩ := ConnectedComponents.surjective_coe c
      cases s with
      | inl x => exact ⟨false, sameComponent continuous_inl 1 x⟩
      | inr x => exact ⟨true, sameComponent continuous_inr 1 x⟩
  rw [← Nat.card_congr (Equiv.ofBijective g hb), Nat.card_eq_fintype_card,
    Fintype.card_bool]

end OMA.P_mo_495770

open OMA.P_mo_495770

theorem OMA.solution : type_of% @OMA.S_mo_495770.main := by
  let g : Circle → ℝ × ℝ := fun z => (Complex.re z, Complex.im z)
  have hg : Continuous g :=
    (Complex.continuous_re.comp continuous_subtype_val).prodMk
      (Complex.continuous_im.comp continuous_subtype_val)
  have hi : Function.Injective g := by
    intro x y h
    apply Subtype.ext
    exact Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  let f : Circle ⊕ Circle → ℝ × ℝ := Sum.elim g g
  refine ⟨f, continuous_sumElim.2 ⟨hg, hg⟩, ?_, ?_, ?_⟩
  · intro s
    cases s with
    | inl x =>
        refine ⟨Set.range Sum.inl, isOpen_range_inl.mem_nhds (Set.mem_range_self x), ?_⟩
        rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h
        exact congrArg Sum.inl (hi h)
    | inr x =>
        refine ⟨Set.range Sum.inr, isOpen_range_inr.mem_nhds (Set.mem_range_self x), ?_⟩
        rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h
        exact congrArg Sum.inr (hi h)
  · intro t
    have he (θ : ℝ) : g (Circle.exp θ) = (Real.cos θ, Real.sin θ) := by
      simp only [g, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have hd : HasDerivAt (fun θ : ℝ => g (Circle.exp θ)) (-Real.sin t, Real.cos t) t := by
      simpa only [he] using (Real.hasDerivAt_cos t).prodMk (Real.hasDerivAt_sin t)
    refine ⟨hd, hd, ?_⟩
    intro h
    have hs : -Real.sin t = 0 := congrArg Prod.fst h
    have hc : Real.cos t = 0 := congrArg Prod.snd h
    simpa [neg_eq_zero.mp hs, hc] using Real.sin_sq_add_cos_sq t
  · have hr : Set.range f = Set.range g := by
      ext z
      constructor
      · rintro ⟨s, rfl⟩
        cases s with
        | inl x => exact ⟨x, rfl⟩
        | inr x => exact ⟨x, rfl⟩
      · rintro ⟨x, rfl⟩
        exact ⟨Sum.inl x, rfl⟩
    rw [hr, cardSum]
    letI : ConnectedSpace (Set.range g) :=
      Set.rangeFactorization_surjective.connectedSpace hg.rangeFactorization
    rw [Nat.card_unique]
    decide
