import OMAStatements.S_vertex_enumeration_polytopes

namespace OMA_vertex_enumeration_polytopes_Aux

open OMA.S_vertex_enumeration_polytopes
open Matrix

private lemma card_basisCandidate_le_one {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ)
    (b : Fin m → ℚ) (I : Finset (Fin m)) :
    (basisCandidate A b I).card ≤ 1 := by
  unfold basisCandidate
  by_cases hI : I.card = d
  · rw [dif_pos hI]
    dsimp only
    split_ifs <;> simp
  · rw [dif_neg hI]
    simp

private lemma card_enumVertices_le {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) :
    (enumVertices A b).card ≤ Nat.choose m d := by
  unfold enumVertices
  calc
    (((Finset.univ : Finset (Fin m)).powersetCard d).biUnion (basisCandidate A b)).card
      ≤ ∑ I ∈ (Finset.univ : Finset (Fin m)).powersetCard d, (basisCandidate A b I).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _I ∈ (Finset.univ : Finset (Fin m)).powersetCard d, 1 :=
        Finset.sum_le_sum fun I _ => card_basisCandidate_le_one A b I
    _ = ((Finset.univ : Finset (Fin m)).powersetCard d).card := by simp
    _ = Nat.choose m d := by simp

private lemma mulVec_cramer_sol {d : ℕ} (M : Matrix (Fin d) (Fin d) ℚ) (hdet : M.det ≠ 0)
    (y : Fin d → ℚ) :
    M.mulVec (M.det⁻¹ • M.adjugate.mulVec y) = y := by
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
    Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hdet, one_smul]

private lemma eq_cramer_sol_of_mulVec_eq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℚ) (hdet : M.det ≠ 0)
    (x y : Fin d → ℚ) (h : M.mulVec x = y) :
    x = M.det⁻¹ • M.adjugate.mulVec y := by
  have h1 : M.adjugate.mulVec y = M.det • x := by
    rw [← h, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [h1, smul_smul, inv_mul_cancel₀ hdet, one_smul]

private lemma eq_of_mulVec_eq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℚ) (hdet : M.det ≠ 0)
    (x y : Fin d → ℚ) (h : M.mulVec x = M.mulVec y) : x = y := by
  have hx := eq_cramer_sol_of_mulVec_eq M hdet x (M.mulVec x) rfl
  have hy := eq_cramer_sol_of_mulVec_eq M hdet y (M.mulVec x) h.symm
  exact hx.trans hy.symm

private lemma isVertex_of_mem_enumVertices {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ)
    (b : Fin m → ℚ) (v : Fin d → ℚ) (hv : v ∈ enumVertices A b) :
    IsVertex A b v := by
  unfold enumVertices at hv
  rw [Finset.mem_biUnion] at hv
  obtain ⟨I, _, hvI⟩ := hv
  unfold basisCandidate at hvI
  by_cases hI : I.card = d
  · rw [dif_pos hI] at hvI
    dsimp only at hvI
    split_ifs at hvI with hdet hfeas
    · rw [Finset.mem_singleton] at hvI
      let e := I.orderIsoOfFin hI
      let subA : Matrix (Fin d) (Fin d) ℚ := fun r c => A (e r).1 c
      let subB : Fin d → ℚ := fun r => b (e r).1
      have hsubAv : subA.mulVec v = subB := by
        rw [hvI]
        exact mulVec_cramer_sol subA hdet subB
      refine ⟨?_, ?_⟩
      · intro i
        rw [hvI]
        exact hfeas i
      · intro x hx y hy t ht0 ht1 hcomb
        have htight : ∀ r : Fin d, subA.mulVec x r = subB r ∧ subA.mulVec y r = subB r := by
          intro r
          have hxr : subA.mulVec x r ≤ subB r := hx (e r).1
          have hyr : subA.mulVec y r ≤ subB r := hy (e r).1
          have hvr : subA.mulVec v r = subB r := congrFun hsubAv r
          have hlin : subA.mulVec v r = t * subA.mulVec x r + (1 - t) * subA.mulVec y r := by
            rw [hcomb, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
            simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have hx_eq : subA.mulVec x r = subB r := by nlinarith
          have hy_eq : subA.mulVec y r = subB r := by nlinarith
          exact ⟨hx_eq, hy_eq⟩
        have hxv : subA.mulVec x = subA.mulVec v := by
          ext r
          rw [(htight r).1, congrFun hsubAv r]
        have hyv : subA.mulVec y = subA.mulVec v := by
          ext r
          rw [(htight r).2, congrFun hsubAv r]
        exact ⟨eq_of_mulVec_eq subA hdet x v hxv, eq_of_mulVec_eq subA hdet y v hyv⟩
    · simp at hvI
    · simp at hvI
  · rw [dif_neg hI] at hvI
    simp at hvI

private lemma tight_rows_orth_zero {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ)
    (b : Fin m → ℚ) (v : Fin d → ℚ) (hv : IsVertex A b v)
    (u : Fin d → ℚ) (hu : ∀ i : Fin m, A.mulVec v i = b i → A i ⬝ᵥ u = 0) :
    u = 0 := by
  by_contra hne
  let step : Fin m → ℚ := fun i =>
    if A.mulVec v i < b i ∧ A i ⬝ᵥ u ≠ 0 then
      (b i - A.mulVec v i) / |A i ⬝ᵥ u|
    else 1
  have hstep_pos : ∀ i : Fin m, 0 < step i := by
    intro i
    dsimp only [step]
    split_ifs with h
    · exact div_pos (sub_pos.mpr h.1) (abs_pos.mpr h.2)
    · norm_num
  let S : Finset ℚ := insert 1 (Finset.univ.image step)
  let ε : ℚ := S.min' (Finset.insert_nonempty _ _)
  have hε_pos : 0 < ε := by
    have hmem : ε ∈ S := Finset.min'_mem S _
    rw [Finset.mem_insert] at hmem
    rcases hmem with h1 | himg
    · rw [h1]; norm_num
    · rw [Finset.mem_image] at himg
      obtain ⟨i, _, hi⟩ := himg
      rw [← hi]
      exact hstep_pos i
  have hε_le : ∀ i : Fin m, ε ≤ step i := fun i =>
    Finset.min'_le S _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem step (Finset.mem_univ i)))
  have hbound : ∀ i : Fin m, ε * |A i ⬝ᵥ u| ≤ b i - A.mulVec v i := by
    intro i
    have hvi : A.mulVec v i ≤ b i := hv.1 i
    rcases eq_or_lt_of_le hvi with heq | hlt
    · have h0 : A i ⬝ᵥ u = 0 := hu i heq
      rw [h0, abs_zero, mul_zero, heq, sub_self]
    · by_cases hau : A i ⬝ᵥ u = 0
      · rw [hau, abs_zero, mul_zero]
        linarith
      · have hle : ε ≤ (b i - A.mulVec v i) / |A i ⬝ᵥ u| := by
          have := hε_le i
          dsimp only [step] at this
          rw [if_pos ⟨hlt, hau⟩] at this
          exact this
        have habs : 0 < |A i ⬝ᵥ u| := abs_pos.mpr hau
        exact (le_div_iff₀ habs).mp hle
  let x : Fin d → ℚ := v + ε • u
  let y : Fin d → ℚ := v - ε • u
  have hx : x ∈ polyhedron A b := by
    intro i
    have hmul : A.mulVec x i = A.mulVec v i + ε * (A i ⬝ᵥ u) := by
      simp [x, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec, smul_eq_mul]
    rw [hmul]
    have hb := hbound i
    have hab := le_abs_self (A i ⬝ᵥ u)
    have h1 : ε * (A i ⬝ᵥ u) ≤ ε * |A i ⬝ᵥ u| := mul_le_mul_of_nonneg_left hab hε_pos.le
    linarith
  have hy : y ∈ polyhedron A b := by
    intro i
    have hmul : A.mulVec y i = A.mulVec v i - ε * (A i ⬝ᵥ u) := by
      simp [y, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec, smul_eq_mul]
    rw [hmul]
    have hb := hbound i
    have hab := neg_le_abs (A i ⬝ᵥ u)
    have h1 : ε * -(A i ⬝ᵥ u) ≤ ε * |A i ⬝ᵥ u| := mul_le_mul_of_nonneg_left hab hε_pos.le
    linarith
  have hcomb : v = (1 / 2 : ℚ) • x + (1 - 1 / 2 : ℚ) • y := by
    ext j
    simp [x, y]
    ring
  have hxv := (hv.2 x hx y hy (1 / 2 : ℚ) (by norm_num) (by norm_num) hcomb).1
  have hεu : ε • u = 0 := by
    have : v + ε • u = v + 0 := by simpa [x] using hxv
    exact add_left_cancel this
  rcases smul_eq_zero.mp hεu with hε0 | hu0
  · exact hε_pos.ne' hε0
  · exact hne hu0

private lemma span_tight_rows_eq_top {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ)
    (b : Fin m → ℚ) (v : Fin d → ℚ) (hv : IsVertex A b v) :
    let T : Finset (Fin m) := Finset.univ.filter fun i => A.mulVec v i = b i
    Submodule.span ℚ ((fun i : Fin m => A i) '' (T : Set (Fin m))) = ⊤ := by
  intro T
  set S : Submodule ℚ (Fin d → ℚ) :=
    Submodule.span ℚ ((fun i : Fin m => A i) '' (T : Set (Fin m)))
  by_contra hne
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl S
  have hKbot : K ≠ ⊥ := by
    intro hbot
    have htop : S ⊔ ⊥ = ⊤ := hbot ▸ hK.sup_eq_top
    rw [sup_bot_eq] at htop
    exact hne htop
  obtain ⟨v₀, hv₀K, hv₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKbot
  let bK := Module.finBasis ℚ K
  have hrepr_ne : bK.repr ⟨v₀, hv₀K⟩ ≠ 0 := by
    intro h0
    have : (⟨v₀, hv₀K⟩ : K) = 0 := bK.repr.injective (by simpa using h0)
    exact hv₀ne (congrArg Subtype.val this)
  obtain ⟨j₀, hj₀⟩ : ∃ j, bK.repr ⟨v₀, hv₀K⟩ j ≠ 0 := by
    by_contra hall
    apply hrepr_ne
    ext j
    by_contra hj
    exact hall ⟨j, hj⟩
  let φ : (Fin d → ℚ) →ₗ[ℚ] ℚ :=
    (bK.coord j₀).comp (Submodule.projectionOnto K S hK.symm)
  have hφS : ∀ w ∈ S, φ w = 0 := by
    intro w hw
    simp only [φ, LinearMap.comp_apply]
    have hproj : Submodule.projectionOnto K S hK.symm w = 0 :=
      Submodule.projectionOnto_apply_right hK.symm ⟨w, hw⟩
    rw [hproj, map_zero]
  have hφv₀ : φ v₀ ≠ 0 := by
    simp only [φ, LinearMap.comp_apply]
    have hproj : Submodule.projectionOnto K S hK.symm v₀ = ⟨v₀, hv₀K⟩ :=
      Submodule.projectionOnto_apply_left hK.symm ⟨v₀, hv₀K⟩
    rw [hproj]
    exact hj₀
  let u : Fin d → ℚ := fun c => φ (Pi.single c 1)
  have hφ_dot : ∀ w : Fin d → ℚ, φ w = w ⬝ᵥ u := by
    intro w
    have hw : w = ∑ c : Fin d, w c • Pi.single c (1 : ℚ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hw]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, dotProduct, u]
  have hu0 : u = 0 := by
    refine tight_rows_orth_zero A b v hv u fun i hi => ?_
    rw [← hφ_dot (A i)]
    refine hφS (A i) (Submodule.subset_span ?_)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩
  apply hφv₀
  rw [hφ_dot v₀, hu0, dotProduct_zero]

private lemma det_ne_zero_of_linearIndependent_rows {d : ℕ} (M : Matrix (Fin d) (Fin d) ℚ)
    (hli : LinearIndependent ℚ M) : M.det ≠ 0 := by
  intro hdet
  have hdetT : Mᵀ.det = 0 := by rw [Matrix.det_transpose, hdet]
  obtain ⟨w, hwne, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
  have hsum : ∑ r : Fin d, w r • M r = 0 := by
    ext c
    have hc := congrFun hw0 c
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at hc
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hc
  have hall := (Fintype.linearIndependent_iff.mp hli) w hsum
  exact hwne (funext hall)

private lemma mem_enumVertices_of_isVertex {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ)
    (b : Fin m → ℚ) (v : Fin d → ℚ) (hv : IsVertex A b v) :
    v ∈ enumVertices A b := by
  let T : Finset (Fin m) := Finset.univ.filter fun i => A.mulVec v i = b i
  have hspan : Submodule.span ℚ ((fun i : Fin m => A i) '' (T : Set (Fin m))) = ⊤ :=
    span_tight_rows_eq_top A b v hv
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ :=
    exists_linearIndependent ℚ ((fun i : Fin m => A i) '' (T : Set (Fin m)))
  rw [hspan] at hs_span
  have hs_fin : s.Finite := (Set.Finite.image (fun i : Fin m => A i) T.finite_toSet).subset hs_sub
  let _ : Fintype s := hs_fin.fintype
  let bs : Module.Basis s ℚ (Fin d → ℚ) :=
    Module.Basis.mk hs_li (by rw [Subtype.range_coe_subtype]; exact hs_span.ge)
  have hs_card : Fintype.card s = d := by
    have hfr := Module.finrank_eq_card_basis bs
    rw [Module.finrank_fin_fun] at hfr
    exact hfr.symm
  have hchoose : ∀ x : s, ∃ i ∈ T, A i = x.1 := fun x => hs_sub x.2
  let idx : s → Fin m := fun x => Classical.choose (hchoose x)
  have hidx_mem : ∀ x : s, idx x ∈ T := fun x => (Classical.choose_spec (hchoose x)).1
  have hidx_eq : ∀ x : s, A (idx x) = x.1 := fun x => (Classical.choose_spec (hchoose x)).2
  have hidx_inj : Function.Injective idx := by
    intro x y hxy
    apply Subtype.ext
    rw [← hidx_eq x, ← hidx_eq y, hxy]
  let I : Finset (Fin m) := Finset.univ.image idx
  have hI_card : I.card = d := by
    rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, hs_card]
  have hI_sub : ∀ i ∈ I, i ∈ T := by
    intro i hi
    rw [Finset.mem_image] at hi
    obtain ⟨x, _, rfl⟩ := hi
    exact hidx_mem x
  let e := I.orderIsoOfFin hI_card
  let subA : Matrix (Fin d) (Fin d) ℚ := fun r c => A (e r).1 c
  let subB : Fin d → ℚ := fun r => b (e r).1
  have hsubA_li : LinearIndependent ℚ subA := by
    have hmem_I : ∀ r : Fin d, ∃ x : s, idx x = (e r).1 := by
      intro r
      have hr : (e r).1 ∈ I := (e r).2
      rw [Finset.mem_image] at hr
      obtain ⟨x, _, hx⟩ := hr
      exact ⟨x, hx⟩
    let σ : Fin d → s := fun r => Classical.choose (hmem_I r)
    have hσ_idx : ∀ r : Fin d, idx (σ r) = (e r).1 := fun r => Classical.choose_spec (hmem_I r)
    have hσ_inj : Function.Injective σ := by
      intro r₁ r₂ hr
      apply e.injective
      apply Subtype.ext
      rw [← hσ_idx r₁, ← hσ_idx r₂, hr]
    have hcomp : subA = (fun x : s => x.1) ∘ σ := by
      ext r c
      change A (e r).1 c = (σ r).1 c
      rw [← hσ_idx r, hidx_eq (σ r)]
    rw [hcomp]
    exact hs_li.comp σ hσ_inj
  have hdet : subA.det ≠ 0 := det_ne_zero_of_linearIndependent_rows subA hsubA_li
  have hsubAv : subA.mulVec v = subB := by
    ext r
    have hrT : (e r).1 ∈ T := hI_sub (e r).1 (e r).2
    exact (Finset.mem_filter.mp hrT).2
  have hv_eq : v = subA.det⁻¹ • subA.adjugate.mulVec subB :=
    eq_cramer_sol_of_mulVec_eq subA hdet v subB hsubAv
  unfold enumVertices
  rw [Finset.mem_biUnion]
  refine ⟨I, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hI_card⟩, ?_⟩
  unfold basisCandidate
  rw [dif_pos hI_card, if_pos hdet]
  have hfeas : ∀ i : Fin m, A.mulVec (subA.det⁻¹ • subA.adjugate.mulVec subB) i ≤ b i := by
    intro i
    rw [← hv_eq]
    exact hv.1 i
  rw [if_pos hfeas, Finset.mem_singleton]
  exact hv_eq

theorem main_proof : type_of% @OMA.S_vertex_enumeration_polytopes.main := by
  intro d m A b
  refine ⟨fun v => ⟨isVertex_of_mem_enumVertices A b v, mem_enumVertices_of_isVertex A b v⟩,
    card_enumVertices_le A b⟩

end OMA_vertex_enumeration_polytopes_Aux

theorem OMA.solution : type_of% @OMA.S_vertex_enumeration_polytopes.main :=
  OMA_vertex_enumeration_polytopes_Aux.main_proof
