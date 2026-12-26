import OMAStatements.S_mo_176383

open Topology MulAction
open OMA.S_mo_176383

theorem OMA.solution : type_of% @OMA.S_mo_176383.main := by
  have gen : ∀ (G X : Type) [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
      (ι : Type) (V : ι → Set X),
      (∀ a, IsOpenEmbedding (fun q : G × V a => q.1 • (q.2 : X))) →
      (∀ x : X, ∃ a, ∃ g : G, g • x ∈ V a) →
      (∀ a, IsOpenEmbedding (fun v : V a => (Quotient.mk'' (v : X) : orbitRel.Quotient G X))) ∧
      IsLocalHomeomorph
        (fun v : Σ a, V a => (Quotient.mk'' (v.2 : X) : orbitRel.Quotient G X)) ∧
      Function.Surjective
        (fun v : Σ a, V a => (Quotient.mk'' (v.2 : X) : orbitRel.Quotient G X)) ∧
      (∀ a b (v : V a) (w : V b),
        (Quotient.mk'' (v : X) : orbitRel.Quotient G X) = Quotient.mk'' (w : X) →
        ∃! g : G, g • (v : X) = w) := by
    intro G X _ _ _ _ ι V hV hcov
    have uniq : ∀ a (g g' : G) (v v' : V a), g • (v : X) = g' • (v' : X) → g = g' ∧ v = v' := by
      intro a g g' v v' h
      have := (hV a).injective (a₁ := (g, v)) (a₂ := (g', v')) h
      exact Prod.ext_iff.mp this
    have chart : ∀ a, IsOpenEmbedding
        (fun v : V a => (Quotient.mk'' (v : X) : orbitRel.Quotient G X)) := by
      intro a
      refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
      · exact continuous_quotient_mk'.comp continuous_subtype_val
      · intro v w h
        have h' : (v : X) ∈ orbit G (w : X) := Quotient.eq''.mp h
        obtain ⟨g, hg⟩ := h'
        have := uniq a g 1 w v (by rw [one_smul]; exact hg)
        exact this.2.symm
      · intro U hU
        apply (isQuotientMap_quotient_mk'.isOpen_preimage).mp
        have e : (Quotient.mk'' : X → orbitRel.Quotient G X) ⁻¹'
            ((fun v : V a => (Quotient.mk'' (v : X) : orbitRel.Quotient G X)) '' U) =
            (fun q : G × V a => q.1 • (q.2 : X)) '' (Set.univ ×ˢ U) := by
          ext x
          constructor
          · rintro ⟨u, hu, h⟩
            have h' : x ∈ orbit G (u : X) := Quotient.eq''.mp h.symm
            obtain ⟨g, hg⟩ := h'
            exact ⟨(g, u), ⟨trivial, hu⟩, hg⟩
          · rintro ⟨⟨g, u⟩, ⟨-, hu⟩, rfl⟩
            exact ⟨u, hu, (Quotient.eq''.mpr (show g • (u : X) ∈ orbit G (u : X) from ⟨g, rfl⟩)).symm⟩
        change IsOpen ((Quotient.mk'' : X → orbitRel.Quotient G X) ⁻¹' _)
        rw [e]
        exact (hV a).isOpenMap _ (isOpen_univ.prod hU)
    refine ⟨chart, ?_, ?_, ?_⟩
    · rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
      intro x
      refine ⟨Set.range (Sigma.mk x.1), isOpenMap_sigmaMk.isOpen_range.mem_nhds ⟨x.2, rfl⟩, ?_⟩
      have hs := IsOpenEmbedding.sigmaMk (σ := fun a => V a) (i := x.1)
      let E := hs.isEmbedding.toHomeomorph
      have := (chart x.1).comp E.symm.isOpenEmbedding
      convert this using 1
      funext y
      obtain ⟨y, v, rfl⟩ := y
      have : E.symm ⟨Sigma.mk x.1 v, ⟨v, rfl⟩⟩ = v := E.symm_apply_apply v
      simp only [Set.restrict_apply, Function.comp_apply, this]
    · intro q
      induction q using Quotient.inductionOn' with
      | h x =>
        obtain ⟨a, g, hg⟩ := hcov x
        exact ⟨⟨a, g • x, hg⟩, Quotient.eq''.mpr (show g • x ∈ orbit G x from ⟨g, rfl⟩)⟩
    · intro a b v w h
      have h' : (w : X) ∈ orbit G (v : X) := Quotient.eq''.mp h.symm
      obtain ⟨g, hg⟩ := h'
      refine ⟨g, hg, fun g' hg' => ?_⟩
      exact (uniq a g' g v v (hg'.trans hg.symm)).1
  have c1 : Continuous (fun q : ℂˣ => (q : ℂ)) := Units.continuous_val
  have c2 : Continuous (fun q : ℂˣ => ((q⁻¹ : ℂˣ) : ℂ)) :=
    Units.continuous_val.comp continuous_inv
  have mk0 : ∀ {α : Type} [TopologicalSpace α] (f : α → ℂ) (hf : ∀ a, f a ≠ 0), Continuous f →
      Continuous (fun a => Units.mk0 (f a) (hf a)) := by
    intro α _ f hf h
    refine Units.continuous_iff.mpr ⟨h, ?_⟩
    exact h.inv₀ hf
  have ox : IsOpenEmbedding (fun q : ℂˣ × sliceX => q.1 • (q.2 : Punctured)) := by
    have cf : Continuous (fun q : ℂˣ × sliceX => q.1 • (q.2 : Punctured)) := by
      apply Continuous.subtype_mk
      have h2 : Continuous (fun q : ℂˣ × sliceX => (q.2 : Punctured).1) :=
        continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
      exact ((c1.comp continuous_fst).mul h2.fst).prodMk ((c2.comp continuous_fst).mul h2.snd)
    let U : Set Punctured := {p | p.1.1 ≠ 0}
    have hU : IsOpen U :=
      isOpen_ne_fun (continuous_fst.comp continuous_subtype_val) continuous_const
    have hm : ∀ u : U, (⟨(1, u.1.1.1 * u.1.1.2), by simp [Prod.ext_iff]⟩ : Punctured) ∈ sliceX :=
      fun _ => rfl
    let g : U → ℂˣ × sliceX := fun u => (Units.mk0 u.1.1.1 u.2, ⟨_, hm u⟩)
    have cg : Continuous g := by
      have h1 : Continuous (fun u : U => u.1.1) := continuous_subtype_val.comp continuous_subtype_val
      refine (mk0 _ (fun u : U => u.2) h1.fst).prodMk ?_
      exact Continuous.subtype_mk (Continuous.subtype_mk
        (continuous_const.prodMk (h1.fst.mul h1.snd)) _) _
    have hu : ∀ q : ℂˣ × sliceX, q.1 • (q.2 : Punctured) ∈ U := by
      rintro ⟨t, ⟨p, hp⟩⟩
      show (t : ℂ) * p.1.1 ≠ 0
      rw [show p.1.1 = 1 from hp, mul_one]; exact t.ne_zero
    let e : ℂˣ × sliceX ≃ₜ U :=
      { toFun := fun q => ⟨q.1 • (q.2 : Punctured), hu q⟩
        invFun := g
        left_inv := by
          rintro ⟨t, ⟨p, hp⟩⟩
          have hp1 : p.1.1 = 1 := hp
          refine Prod.ext (Units.ext ?_) (Subtype.ext (Subtype.ext (Prod.ext ?_ ?_)))
          · show (t : ℂ) * p.1.1 = t
            rw [hp1, mul_one]
          · exact hp1.symm
          · show ((t : ℂ) * p.1.1) * (((t⁻¹ : ℂˣ) : ℂ) * p.1.2) = p.1.2
            rw [hp1, mul_one, ← mul_assoc, Units.mul_inv, one_mul]
        right_inv := by
          rintro ⟨⟨⟨x, y⟩, h0⟩, hx⟩
          have hx' : x ≠ 0 := hx
          refine Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))
          · show x * 1 = x
            rw [mul_one]
          · show (((Units.mk0 x hx')⁻¹ : ℂˣ) : ℂ) * (x * y) = y
            rw [Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel_left₀ hx']
        continuous_toFun := cf.subtype_mk _
        continuous_invFun := cg }
    exact hU.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
  have oy : IsOpenEmbedding (fun q : ℂˣ × sliceY => q.1 • (q.2 : Punctured)) := by
    have cf : Continuous (fun q : ℂˣ × sliceY => q.1 • (q.2 : Punctured)) := by
      apply Continuous.subtype_mk
      have h2 : Continuous (fun q : ℂˣ × sliceY => (q.2 : Punctured).1) :=
        continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
      exact ((c1.comp continuous_fst).mul h2.fst).prodMk ((c2.comp continuous_fst).mul h2.snd)
    let U : Set Punctured := {p | p.1.2 ≠ 0}
    have hU : IsOpen U :=
      isOpen_ne_fun (continuous_snd.comp continuous_subtype_val) continuous_const
    have hm : ∀ u : U, (⟨(u.1.1.1 * u.1.1.2, 1), by simp [Prod.ext_iff]⟩ : Punctured) ∈ sliceY :=
      fun _ => rfl
    let g : U → ℂˣ × sliceY := fun u => ((Units.mk0 u.1.1.2 u.2)⁻¹, ⟨_, hm u⟩)
    have cg : Continuous g := by
      have h1 : Continuous (fun u : U => u.1.1) := continuous_subtype_val.comp continuous_subtype_val
      refine (mk0 _ (fun u : U => u.2) h1.snd).inv.prodMk ?_
      exact Continuous.subtype_mk (Continuous.subtype_mk
        ((h1.fst.mul h1.snd).prodMk continuous_const) _) _
    have hu : ∀ q : ℂˣ × sliceY, q.1 • (q.2 : Punctured) ∈ U := by
      rintro ⟨t, ⟨p, hp⟩⟩
      show (((t⁻¹ : ℂˣ) : ℂ) * p.1.2) ≠ 0
      rw [show p.1.2 = 1 from hp, mul_one]; exact Units.ne_zero _
    let e : ℂˣ × sliceY ≃ₜ U :=
      { toFun := fun q => ⟨q.1 • (q.2 : Punctured), hu q⟩
        invFun := g
        left_inv := by
          rintro ⟨t, ⟨p, hp⟩⟩
          have hp1 : p.1.2 = 1 := hp
          refine Prod.ext (Units.ext ?_) (Subtype.ext (Subtype.ext (Prod.ext ?_ ?_)))
          · show (((t⁻¹ : ℂˣ) : ℂ) * p.1.2)⁻¹ = t
            rw [hp1, mul_one, Units.val_inv_eq_inv_val, inv_inv]
          · show ((t : ℂ) * p.1.1) * (((t⁻¹ : ℂˣ) : ℂ) * p.1.2) = p.1.1
            rw [hp1, mul_one, Units.val_inv_eq_inv_val]
            have := t.ne_zero
            field_simp
          · exact hp1.symm
        right_inv := by
          rintro ⟨⟨⟨x, y⟩, h0⟩, hy⟩
          have hy' : y ≠ 0 := hy
          refine Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))
          · show (((Units.mk0 y hy')⁻¹ : ℂˣ) : ℂ) * (x * y) = x
            rw [Units.val_inv_eq_inv_val, Units.val_mk0, mul_comm x, inv_mul_cancel_left₀ hy']
          · show (((((Units.mk0 y hy')⁻¹)⁻¹ : ℂˣ)) : ℂ) * 1 = y
            rw [inv_inv, mul_one, Units.val_mk0]
        continuous_toFun := cf.subtype_mk _
        continuous_invFun := cg }
    exact hU.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
  refine ⟨gen, ox, oy, ?_, ?_⟩
  · rintro ⟨⟨x, y⟩, h⟩
    by_cases hx : x = 0
    · have hy : y ≠ 0 := fun hy => h (by rw [hx, hy]; rfl)
      right
      refine ⟨Units.mk0 y hy, ?_⟩
      show (((Units.mk0 y hy)⁻¹ : ℂˣ) : ℂ) * y = 1
      rw [Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel₀ hy]
    · left
      refine ⟨(Units.mk0 x hx)⁻¹, ?_⟩
      show (((Units.mk0 x hx)⁻¹ : ℂˣ) : ℂ) * x = 1
      rw [Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel₀ hx]
  · intro hT
    let a : Punctured := ⟨(1, 0), by simp [Prod.ext_iff]⟩
    let b : Punctured := ⟨(0, 1), by simp [Prod.ext_iff]⟩
    let π : Punctured → orbitRel.Quotient ℂˣ Punctured := Quotient.mk''
    have hab : π a ≠ π b := by
      intro h
      have h' : a ∈ orbit ℂˣ b := Quotient.eq''.mp h
      obtain ⟨t, ht⟩ := h'
      have := congrArg (fun p : Punctured => p.1.1) ht
      change (t : ℂ) * 0 = 1 at this
      simp at this
    let u : ℕ → ℂ := fun n => 1 / ((n : ℂ) + 1)
    have hu0 : ∀ n, u n ≠ 0 := fun n =>
      div_ne_zero one_ne_zero (Nat.cast_add_one_ne_zero n)
    have hu : Filter.Tendsto u Filter.atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    let x : ℕ → Punctured := fun n => ⟨(1, u n), by simp [Prod.ext_iff]⟩
    let y : ℕ → Punctured := fun n => ⟨(u n, 1), by simp [Prod.ext_iff]⟩
    have hx : Filter.Tendsto x Filter.atTop (nhds a) :=
      tendsto_subtype_rng.mpr (tendsto_const_nhds.prodMk_nhds hu)
    have hy : Filter.Tendsto y Filter.atTop (nhds b) :=
      tendsto_subtype_rng.mpr (hu.prodMk_nhds tendsto_const_nhds)
    have hxy : ∀ n, π (x n) = π (y n) := by
      intro n
      refine Quotient.eq''.mpr ?_
      show x n ∈ orbit ℂˣ (y n)
      refine ⟨(Units.mk0 (u n) (hu0 n))⁻¹, Subtype.ext (Prod.ext ?_ ?_)⟩
      · show (((Units.mk0 (u n) (hu0 n))⁻¹ : ℂˣ) : ℂ) * u n = 1
        rw [Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel₀ (hu0 n)]
      · show (((((Units.mk0 (u n) (hu0 n))⁻¹)⁻¹ : ℂˣ)) : ℂ) * 1 = u n
        rw [inv_inv, mul_one, Units.val_mk0]
    have c : Continuous π := continuous_quotient_mk'
    have l1 : Filter.Tendsto (fun n => π (x n)) Filter.atTop (nhds (π a)) := (c.tendsto a).comp hx
    have l2 : Filter.Tendsto (fun n => π (x n)) Filter.atTop (nhds (π b)) := by
      simp only [hxy]; exact (c.tendsto b).comp hy
    exact hab (tendsto_nhds_unique l1 l2)
