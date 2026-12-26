import OMAStatements.S_mo_458607

/-!
# Forms of the rank one quadric SO_n in SO_(n+1) over an arbitrary field

Source: https://mathoverflow.net/questions/458607
Credit: @Kay0k1
-/

namespace Mo458607

open Module

variable {k V : Type} [Field k] [NeZero (2 : k)] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V]

/-- The stabilizer of an anisotropic vector in SO(V) fixes only its line. -/
lemma fixed_line (B : LinearMap.BilinForm k V) (hs : B.IsSymm) (hn : B.Nondegenerate)
    (h3 : 3 ≤ finrank k V) (v w : V) (hv : B v v ≠ 0)
    (hw : ∀ g : V ≃ₗ[k] V, (∀ x y, B (g x) (g y) = B x y) → LinearEquiv.det g = 1 →
      g v = v → g w = w) : ∃ α : k, w = α • v := by
  classical
  haveI : Invertible (2 : k) := invertibleOfNonzero (NeZero.ne 2)
  have hr : B.IsRefl := hs.isRefl
  set W := B.orthogonal (k ∙ v) with hW
  have hcompl : IsCompl (k ∙ v) W :=
    LinearMap.BilinForm.isCompl_span_singleton_orthogonal hv
  have hBW : (B.restrict W).Nondegenerate :=
    B.restrict_nondegenerate_orthogonal_spanSingleton hn hr hv
  have hsW : LinearMap.IsSymm (B.restrict W) := ⟨fun x y => hs.eq x y⟩
  obtain ⟨bW, hbW⟩ := LinearMap.BilinForm.exists_orthogonal_basis hsW
  have hv0 : v ≠ 0 := by
    intro h
    apply hv
    simp [h]
  have hli : ∀ (c : k), ∀ x ∈ W, c • v + x = 0 → c = 0 := by
    intro c x hx h
    have hxv : B v x = 0 := hx v (Submodule.mem_span_singleton_self v)
    have h' := congrArg (B v) h
    rw [map_add, map_smul, hxv, add_zero, map_zero, smul_eq_mul] at h'
    exact (mul_eq_zero.mp h').resolve_right hv
  have hsp : ∀ z : V, ∃ c : k, z + c • v ∈ W := by
    intro z
    refine ⟨-(B v z / B v v), fun n hn' => ?_⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hn'
    change B (a • v) (z + -(B v z / B v v) • v) = 0
    simp only [map_smul, LinearMap.smul_apply, map_add, smul_eq_mul]
    field_simp
    ring
  set b := Basis.mkFinCons v bW hli hsp with hb
  have hb0 : b 0 = v := by simp [hb]
  have hbs : ∀ i : Fin (finrank k W), b i.succ = (bW i : V) := by
    intro i
    simp [hb]
  have horth : ∀ l m, l ≠ m → B (b l) (b m) = 0 := by
    intro l m
    refine Fin.cases ?_ (fun i => ?_) l <;> refine Fin.cases ?_ (fun j => ?_) m <;> intro hlm
    · exact absurd rfl hlm
    · rw [hb0, hbs]
      exact (bW j).2 v (Submodule.mem_span_singleton_self v)
    · rw [hb0, hbs]
      exact hr _ _ ((bW i).2 v (Submodule.mem_span_singleton_self v))
    · rw [hbs, hbs]
      exact hbW (fun h => hlm (congrArg Fin.succ h))
  have hdim : 2 ≤ finrank k W := by
    have h1 := finrank_eq_card_basis b
    rw [Fintype.card_fin] at h1
    omega
  have haniso : ∀ i : Fin (finrank k W), B (b i.succ) (b i.succ) ≠ 0 := by
    intro i
    have h := LinearMap.IsOrthoᵢ.not_isOrtho_basis_self_of_separatingLeft hbW hBW.1 i
    rw [hbs]
    exact h
  have hcoef : ∀ i : Fin (finrank k W), b.repr w i.succ = 0 := by
    intro i
    have : Nontrivial (Fin (finrank k W)) := Fin.nontrivial_iff_two_le.mpr hdim
    obtain ⟨j, hj⟩ := exists_ne i
    set ε : Fin (finrank k W + 1) → k := fun l => if l = i.succ ∨ l = j.succ then -1 else 1 with hε
    have hε2 : ∀ l, ε l * ε l = 1 := by
      intro l
      simp only [hε]
      split <;> ring
    set f : V →ₗ[k] V := b.constr k (fun l => ε l • b l) with hf
    have hfb : ∀ l, f (b l) = ε l • b l := fun l => b.constr_basis k _ l
    have hff : f ∘ₗ f = LinearMap.id := by
      apply b.ext
      intro l
      rw [LinearMap.comp_apply, hfb, map_smul, hfb, smul_smul, hε2, one_smul, LinearMap.id_apply]
    set g : V ≃ₗ[k] V := LinearEquiv.ofLinear f f hff hff with hg
    have hgf : ∀ x, g x = f x := fun x => rfl
    have hpres : ∀ x y, B (g x) (g y) = B x y := by
      have : B.compl₁₂ f f = B := by
        apply LinearMap.BilinForm.ext_basis b
        intro l m
        rw [LinearMap.compl₁₂_apply, hfb, hfb]
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        by_cases hlm : l = m
        · subst hlm
          rw [← mul_assoc, hε2, one_mul]
        · rw [horth l m hlm, mul_zero, mul_zero]
      intro x y
      rw [hgf, hgf, ← LinearMap.compl₁₂_apply, this]
    have hdet : LinearEquiv.det g = 1 := by
      apply Units.ext
      rw [LinearEquiv.coe_det]
      change LinearMap.det f = 1
      have hm : LinearMap.toMatrix b b f = Matrix.diagonal ε := by
        ext l m
        rw [LinearMap.toMatrix_apply, hfb, map_smul, b.repr_self, Matrix.diagonal_apply]
        by_cases h : l = m
        · subst h
          simp
        · simp [h, Finsupp.single_eq_of_ne h]
      rw [← LinearMap.det_toMatrix b, hm, Matrix.det_diagonal]
      have hij : i.succ ≠ j.succ := fun h => hj (Fin.succ_injective _ h).symm
      have hprod : ∏ l, ε l = ∏ l ∈ ({i.succ, j.succ} : Finset _), ε l := by
        symm
        apply Finset.prod_subset (Finset.subset_univ _)
        intro l _ hl
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        simp only [hε, if_neg hl]
      rw [hprod, Finset.prod_pair hij]
      simp [hε]
    have hgv : g v = v := by
      rw [hgf, ← hb0, hfb]
      have : ε 0 = 1 := by
        simp only [hε]
        rw [if_neg]
        rintro (h | h)
        · exact Fin.succ_ne_zero i h.symm
        · exact Fin.succ_ne_zero j h.symm
      rw [this, one_smul]
    have hgw := hw g hpres hdet hgv
    have hrepr : ∀ x, b.repr (f x) i.succ = -(b.repr x i.succ) := by
      intro x
      have : (b.coord i.succ) ∘ₗ f = -(b.coord i.succ) := by
        apply b.ext
        intro l
        rw [LinearMap.comp_apply, hfb, map_smul, LinearMap.neg_apply, b.coord_apply,
          b.repr_self]
        by_cases h : l = i.succ
        · subst h
          simp [hε]
        · simp [Finsupp.single_eq_of_ne (Ne.symm h)]
      exact LinearMap.congr_fun this x
    have h := hrepr w
    rw [← hgf, hgw] at h
    have h2 : (2 : k) * b.repr w i.succ = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left (NeZero.ne 2)
  refine ⟨b.repr w 0, ?_⟩
  conv_lhs => rw [← b.sum_repr w]
  rw [Fin.sum_univ_succ, hb0]
  simp [hcoef]

end Mo458607

theorem OMA.solution : type_of% @OMA.S_mo_458607.main := by
  constructor
  · intro k V _ _ _ _ _ B hs hn h3 c c2 hc hc2 ⟨v0, hv0⟩
    constructor
    · rintro ⟨e, he⟩
      set w := (e ⟨v0, hv0⟩ : V) with hw
      have hfix : ∀ g : V ≃ₗ[k] V, (∀ x y, B (g x) (g y) = B x y) → LinearEquiv.det g = 1 →
          g v0 = v0 → g w = w := by
        intro g hg hd hgv
        exact (he g hg hd ⟨v0, hv0⟩ ⟨v0, hv0⟩ hgv.symm).symm
      obtain ⟨α, hα⟩ := Mo458607.fixed_line B hs hn h3 v0 w (by rwa [hv0]) hfix
      refine ⟨α, ?_⟩
      have h : B w w = c2 := (e ⟨v0, hv0⟩).2
      rw [hα] at h
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hv0] at h
      rw [← h]
      ring
    · rintro ⟨t, ht⟩
      have ht0 : t ≠ 0 := by
        intro h
        apply hc2
        rw [ht, h]
        ring
      have hsm : ∀ (s : k) (x : V), B (s • x) (s • x) = s ^ 2 * B x x := by
        intro s x
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        ring
      refine ⟨{ toFun := fun v => ⟨t • v.1, by rw [hsm, v.2, ht]⟩
                invFun := fun v => ⟨t⁻¹ • v.1, by
                  rw [hsm, v.2, ht]
                  field_simp⟩
                left_inv := fun v => Subtype.ext (inv_smul_smul₀ ht0 _)
                right_inv := fun v => Subtype.ext (smul_inv_smul₀ ht0 _) }, ?_⟩
      intro g _ _ v w h
      change t • (w : V) = g (t • (v : V))
      rw [h, map_smul]
  · intro k _ _ c
    constructor
    · constructor
      · rintro ⟨x, y, z, h, rfl⟩
        exact ⟨z, by linear_combination -h⟩
      · rintro ⟨d, hd⟩
        exact ⟨0, 0, d, by rw [hd]; ring, rfl⟩
    · intro d hd hcd
      refine ⟨?_, ?_⟩
      · intro h
        have h2 : (2 : k) * d = 0 := by linear_combination h
        exact hd ((mul_eq_zero.mp h2).resolve_left (NeZero.ne 2))
      · intro x y z
        constructor
        · rintro ⟨h, hy⟩
          refine ⟨hy, sq_eq_sq_iff_eq_or_eq_neg.mp ?_⟩
          rw [hy] at h
          linear_combination h + hcd
        · rintro ⟨hy, hz⟩
          refine ⟨?_, hy⟩
          rw [hy, hcd, sq_eq_sq_iff_eq_or_eq_neg.mpr hz]
          ring
