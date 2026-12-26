import OMAStatements.S_mo_430344

open OMA.S_mo_430344 ContinuousLinearMap

section harmonic
variable {E₀ E₁ E₂ : Type} [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀] [CompleteSpace E₀]
  [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]

lemma closed_range_of_finite (d₀ : E₀ →L[ℂ] E₁) (d₁ : E₁ →L[ℂ] E₂) (h : ∀ x, d₁ (d₀ x) = 0)
    (hf : FiniteDimensional ℂ (LinearMap.ker (d₁ : E₁ →ₗ[ℂ] E₂) ⧸
        (LinearMap.range (d₀ : E₀ →ₗ[ℂ] E₁)).submoduleOf (LinearMap.ker (d₁ : E₁ →ₗ[ℂ] E₂)))) :
    IsClosed (Set.range d₀) := by
  set K := LinearMap.ker (d₁ : E₁ →ₗ[ℂ] E₂) with hK
  have hKc : IsClosed (K : Set E₁) := d₁.isClosed_ker
  have : CompleteSpace K := hKc.completeSpace_coe
  let N := LinearMap.ker (d₀ : E₀ →ₗ[ℂ] E₁)
  have hNc : IsClosed (N : Set E₀) := d₀.isClosed_ker
  have : CompleteSpace N := hNc.completeSpace_coe
  let f : Nᗮ →L[ℂ] K := (d₀.comp Nᗮ.subtypeL).codRestrict K fun x => h x
  have hrange : ∀ y : E₀, ∃ x : Nᗮ, d₀ x = d₀ y := by
    intro y
    obtain ⟨p, hp, z, hz, rfl⟩ := N.exists_add_mem_mem_orthogonal y
    have h1 : d₀ p = 0 := hp
    exact ⟨⟨z, hz⟩, by rw [map_add, h1, zero_add]⟩
  have hfr : LinearMap.range (f : Nᗮ →ₗ[ℂ] K) =
      (LinearMap.range (d₀ : E₀ →ₗ[ℂ] E₁)).submoduleOf K := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y, rfl⟩
    · rintro ⟨y, hy⟩
      obtain ⟨z, hz⟩ := hrange y
      exact ⟨z, Subtype.ext (hz.trans hy)⟩
  have hker : LinearMap.ker (f : Nᗮ →ₗ[ℂ] K) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have h1 : d₀ x = 0 := congrArg Subtype.val hx
    have h2 : (x : E₀) ∈ N := h1
    have h3 := Submodule.inner_right_of_mem_orthogonal h2 x.2
    exact Subtype.ext (inner_self_eq_zero.1 h3)
  obtain ⟨G, hG⟩ := Submodule.exists_isCompl (LinearMap.range (f : Nᗮ →ₗ[ℂ] K))
  have hGf : FiniteDimensional ℂ G := by
    rw [← hfr] at hf
    exact LinearEquiv.finiteDimensional (Submodule.quotientEquivOfIsCompl _ G hG)
  have hcl := closed_complemented_range_of_isCompl_of_ker_eq_bot f G hG
    (Submodule.closed_of_finiteDimensional G) hker
  have he : Set.range d₀ = Subtype.val '' ((LinearMap.range (f : Nᗮ →ₗ[ℂ] K) : Submodule ℂ K) :
      Set K) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨z, hz⟩ := hrange y
      exact ⟨f z, ⟨z, rfl⟩, hz⟩
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨z, rfl⟩
  rw [he]
  exact hKc.isClosedEmbedding_subtypeVal.isClosedMap _ hcl

lemma harmonic_iff (d₀ : E₀ →L[ℂ] E₁) (d₁ : E₁ →L[ℂ] E₂) (h : E₁) :
    d₀ (adjoint d₀ h) + adjoint d₁ (d₁ h) = 0 ↔ adjoint d₀ h = 0 ∧ d₁ h = 0 := by
  constructor
  · intro h0
    have h1 : inner ℂ (d₀ (adjoint d₀ h) + adjoint d₁ (d₁ h)) h = 0 := by rw [h0, inner_zero_left]
    rw [inner_add_left, adjoint_inner_left, ← adjoint_inner_right, inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K] at h1
    have h2 : ‖adjoint d₀ h‖ ^ 2 + ‖d₁ h‖ ^ 2 = 0 := by
      apply Complex.ofReal_injective
      push_cast
      exact h1
    have h3 := sq_nonneg ‖adjoint d₀ h‖
    have h4 := sq_nonneg ‖d₁ h‖
    exact ⟨norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith)),
      norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2, map_zero, map_zero, add_zero]

lemma harmonic_rep (d₀ : E₀ →L[ℂ] E₁) (d₁ : E₁ →L[ℂ] E₂) (h : ∀ x, d₁ (d₀ x) = 0)
    (hc : IsClosed (Set.range d₀)) (x : E₁) (hx : d₁ x = 0) :
    ∃! h, d₀ (adjoint d₀ h) + adjoint d₁ (d₁ h) = 0 ∧ ∃ y, x = h + d₀ y := by
  let R := LinearMap.range (d₀ : E₀ →ₗ[ℂ] E₁)
  have hRc : IsClosed (R : Set E₁) := hc
  have : CompleteSpace R := hRc.completeSpace_coe
  obtain ⟨p, ⟨y, hy⟩, z, hz, hxz⟩ := R.exists_add_mem_mem_orthogonal x
  change d₀ y = p at hy
  have horth : x - d₀ y ∈ Rᗮ := by
    have : x - d₀ y = z := by rw [hxz, hy]; abel
    rw [this]
    exact hz
  refine ⟨x - d₀ y, ⟨(harmonic_iff d₀ d₁ _).2 ⟨?_, by rw [map_sub, hx, h, sub_zero]⟩, y, by abel⟩,
    ?_⟩
  · refine (inner_self_eq_zero (𝕜 := ℂ)).1 ?_
    rw [adjoint_inner_right]
    exact Submodule.inner_right_of_mem_orthogonal (K := R) ⟨_, rfl⟩ horth
  · rintro h' ⟨h1, y', hy'⟩
    have h1' := ((harmonic_iff d₀ d₁ h').1 h1).1
    have h2 : h' - (x - d₀ y) = d₀ (y - y') := by
      rw [map_sub, hy']; abel
    have h3 : inner ℂ (d₀ (y - y')) (h' - (x - d₀ y)) = 0 := by
      rw [inner_sub_right, ← adjoint_inner_right, h1', inner_zero_right, zero_sub, neg_eq_zero]
      exact Submodule.inner_right_of_mem_orthogonal (K := R) ⟨_, rfl⟩ horth
    rw [← h2] at h3
    exact sub_eq_zero.1 (inner_self_eq_zero.1 h3)

end harmonic

section opposed
variable {V : Type} [AddCommGroup V] [Module ℂ V] {σ : V →ₛₗ[starRingEnd ℂ] V}

lemma mem_conj {L : Submodule ℂ V} {v : V} : v ∈ conjSub σ L ↔ σ v ∈ L := Iff.rfl

lemma conj_piece (hσ : ∀ v, σ (σ v) = v) (F : ℤ → Submodule ℂ V) (n p : ℤ) :
    conjSub σ (hodgePiece σ F n p) = hodgePiece σ F n (n - p) := by
  ext v
  simp only [hodgePiece, mem_conj, Submodule.mem_inf, hσ, sub_sub_cancel]
  exact and_comm

lemma opposed_decomp (hσ : ∀ v, σ (σ v) = v) {F : ℤ → Submodule ℂ V} (hF : IsFiltration F) {n : ℤ}
    (h : Opposed σ F n) : HodgeDecomposition σ F n := by
  obtain ⟨hanti, ⟨a, ha⟩, ⟨b, hb⟩⟩ := hF
  have hGanti : ∀ p q, p ≤ q → conjSub σ (F q) ≤ conjSub σ (F p) := fun p q hpq v hv =>
    hanti hpq hv
  have hdis : ∀ p q, n + 1 ≤ p + q → ∀ v, v ∈ F p → v ∈ conjSub σ (F q) → v = 0 := by
    intro p q hpq v h1 h2
    have := (h p).disjoint
    rw [Submodule.disjoint_def] at this
    exact this v h1 (hGanti _ _ (by omega) h2)
  -- one step of the filtration
  have hstep : ∀ p, F p ≤ hodgePiece σ F n p ⊔ F (p + 1) := by
    intro p x hx
    have hx' : x ∈ F (p + 1) ⊔ conjSub σ (F (n + 1 - (p + 1))) := by
      rw [(h (p + 1)).sup_eq_top]; trivial
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx'
    rw [show n + 1 - (p + 1) = n - p by ring] at hz
    have hzF : z ∈ F p := by
      have := (F p).sub_mem hx (hanti (by omega : p ≤ p + 1) hy)
      simpa using this
    exact Submodule.mem_sup.2 ⟨z, ⟨hzF, hz⟩, y, hy, add_comm _ _⟩
  have hF : ∀ p, F p = ⨆ r, ⨆ _ : p ≤ r, hodgePiece σ F n r := by
    intro p
    apply le_antisymm
    · have hk : ∀ k : ℕ, ∀ p, b ≤ p + k → F p ≤ ⨆ r, ⨆ _ : p ≤ r, hodgePiece σ F n r := by
        intro k
        induction k with
        | zero =>
          intro p hp
          have : F p ≤ F b := hanti (by simpa using hp)
          rw [hb] at this
          exact this.trans bot_le
        | succ k ih =>
          intro p hp
          refine (hstep p).trans (sup_le (le_iSup₂_of_le p le_rfl le_rfl) ?_)
          refine (ih (p + 1) (by push_cast at hp; omega)).trans ?_
          exact iSup₂_le fun r hr => le_iSup₂_of_le r (by omega) le_rfl
      exact hk (b - p).toNat p (by omega)
    · exact iSup₂_le fun r hr => inf_le_left.trans (hanti hr)
  refine ⟨?_, conj_piece hσ F n, hF⟩
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · rw [iSupIndep_def]
    intro i
    rw [Submodule.disjoint_def]
    intro x hx hx2
    have hle : (⨆ j, ⨆ _ : j ≠ i, hodgePiece σ F n j) ≤ F (i + 1) ⊔ conjSub σ (F (n - i + 1)) := by
      refine iSup₂_le fun j hj => ?_
      rcases lt_or_gt_of_ne hj with h1 | h1
      · exact (inf_le_right.trans (hGanti _ _ (by omega))).trans le_sup_right
      · exact (inf_le_left.trans (hanti (by omega))).trans le_sup_left
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (hle hx2)
    have hzF : z ∈ F i := by
      have := (F i).sub_mem hx.1 (hanti (by omega : i ≤ i + 1) hy)
      simpa using this
    have hz0 : z = 0 := hdis i (n - i + 1) (by omega) z hzF hz
    subst hz0
    rw [add_zero] at hx ⊢
    exact hdis (i + 1) (n - i) (by omega) y hy hx.2
  · rw [eq_top_iff, ← ha, hF a]
    exact iSup₂_le fun r _ => le_iSup _ r

lemma decomp_opposed (hσ : ∀ v, σ (σ v) = v) {F : ℤ → Submodule ℂ V} {n : ℤ}
    (h : HodgeDecomposition σ F n) : Opposed σ F n := by
  obtain ⟨hint, hconj, hF⟩ := h
  have hind := hint.submodule_iSupIndep
  have htop := hint.submodule_iSup_eq_top
  intro p
  -- the conjugate is the sum of the pieces below `p`
  have hG : conjSub σ (F (n + 1 - p)) = ⨆ r, ⨆ _ : r < p, hodgePiece σ F n r := by
    apply le_antisymm
    · have h1 : F (n + 1 - p) ≤ conjSub σ (⨆ r, ⨆ _ : r < p, hodgePiece σ F n r) := by
        rw [hF]
        refine iSup₂_le fun r hr v hv => ?_
        rw [mem_conj]
        have h2 : σ v ∈ hodgePiece σ F n (n - r) := by
          rw [← hconj, mem_conj, hσ]
          exact hv
        exact (le_iSup₂_of_le (f := fun r (_ : r < p) => hodgePiece σ F n r) (n - r) (by omega)
          le_rfl) h2
      intro v hv
      have := h1 hv
      rwa [mem_conj, hσ] at this
    · refine iSup₂_le fun r hr v hv => ?_
      rw [mem_conj, hF]
      have h2 : σ v ∈ hodgePiece σ F n (n - r) := by
        rw [← hconj, mem_conj, hσ]
        exact hv
      exact (le_iSup₂_of_le (f := fun r (_ : n + 1 - p ≤ r) => hodgePiece σ F n r) (n - r)
        (by omega) le_rfl) h2
  rw [hG]
  constructor
  · rw [hF p]
    exact hind.disjoint_biSup_biSup (s := {r | p ≤ r}) (t := {r | r < p})
      (Set.disjoint_left.2 fun r (h1 : p ≤ r) (h2 : r < p) => absurd h1 (not_le.2 h2))
  · rw [codisjoint_iff, eq_top_iff, ← htop]
    refine iSup_le fun r => ?_
    rcases le_or_gt p r with hr | hr
    · rw [hF p]
      exact (le_iSup₂_of_le (f := fun r (_ : p ≤ r) => hodgePiece σ F n r) r hr le_rfl).trans
        le_sup_left
    · exact (le_iSup₂_of_le (f := fun r (_ : r < p) => hodgePiece σ F n r) r hr le_rfl).trans
        le_sup_right

lemma finrank_conj (hσ : ∀ v, σ (σ v) = v) (L : Submodule ℂ V) :
    Module.finrank ℂ (conjSub σ L) = Module.finrank ℂ L := by
  let e : conjSub σ L ≃+ L :=
    { toFun := fun v => ⟨σ v, v.2⟩
      invFun := fun v => ⟨σ v, by rw [mem_conj, hσ]; exact v.2⟩
      left_inv := fun v => Subtype.ext (hσ v)
      right_inv := fun v => Subtype.ext (hσ v)
      map_add' := fun v w => Subtype.ext (map_add σ _ _) }
  have := rank_eq_of_equiv_equiv (starRingEnd ℂ) e (star_involutive.bijective)
    (fun r m => Subtype.ext (map_smulₛₗ σ r (m : V)))
  exact congrArg Cardinal.toNat this

lemma weight_one [FiniteDimensional ℂ V] (hσ : ∀ v, σ (σ v) = v) (F : ℤ → Submodule ℂ V)
    (hanti : Antitone F) (h0 : F 0 = ⊤) (h2 : F 2 = ⊥)
    (hd : 2 * Module.finrank ℂ (F 1) = Module.finrank ℂ V)
    (Q : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (hQ : ∀ v ∈ F 1, ∀ w ∈ F 1, Q v w = 0)
    (hp : ∀ v ∈ F 1, v ≠ 0 → 0 < (Complex.I * Q v (σ v)).re) :
    HodgeDecomposition σ F 1 := by
  refine opposed_decomp hσ ⟨hanti, ⟨0, h0⟩, ⟨2, h2⟩⟩ ?_
  have hlow : ∀ p ≤ 0, F p = ⊤ := fun p hp => eq_top_iff.2 (h0 ▸ hanti hp)
  have hhigh : ∀ p, 2 ≤ p → F p = ⊥ := fun p hp => eq_bot_iff.2 (h2 ▸ hanti hp)
  have ct : conjSub σ ⊤ = ⊤ := rfl
  have cb : conjSub σ ⊥ = ⊥ := by
    ext v
    rw [mem_conj, Submodule.mem_bot, Submodule.mem_bot]
    constructor
    · intro h
      rw [← hσ v, h, map_zero]
    · rintro rfl
      exact map_zero σ
  intro p
  rcases lt_trichotomy p 1 with h | rfl | h
  · rw [hlow p (by omega), hhigh (1 + 1 - p) (by omega), cb]
    exact isCompl_top_bot
  · rw [show (1 : ℤ) + 1 - 1 = 1 by norm_num]
    have hdisj : Disjoint (F 1) (conjSub σ (F 1)) := by
      rw [Submodule.disjoint_def]
      intro v h1 h3
      by_contra hv
      have h4 := hp v h1 hv
      rw [hQ v h1 _ h3] at h4
      simp at h4
    refine ⟨hdisj, codisjoint_iff.2 (Submodule.eq_top_of_disjoint _ _ ?_ hdisj)⟩
    rw [finrank_conj hσ]
    omega
  · rw [hhigh p (by omega), hlow (1 + 1 - p) (by omega), ct]
    exact isCompl_bot_top

end opposed

/-- Coordinatewise conjugation. -/
noncomputable def cc : (Fin 2 → ℂ) →ₛₗ[starRingEnd ℂ] (Fin 2 → ℂ) where
  toFun v i := starRingEnd ℂ (v i)
  map_add' v w := by funext i; simp
  map_smul' r v := by funext i; simp

/-- A real line as the only step of the filtration. -/
noncomputable def badF (p : ℤ) : Submodule ℂ (Fin 2 → ℂ) :=
  if p ≤ 0 then ⊤ else if p = 1 then ℂ ∙ (Pi.single 0 1 : Fin 2 → ℂ) else ⊥

lemma single_ne : (Pi.single 0 1 : Fin 2 → ℂ) ≠ 0 := by simp

lemma badF_rank (p : ℤ) : Module.finrank ℂ (badF p) =
    if p ≤ 0 then 2 else if p = 1 then 1 else 0 := by
  by_cases h1 : p ≤ 0
  · have h : badF p = ⊤ := if_pos h1
    rw [h, if_pos h1]
    simp
  · by_cases h2 : p = 1
    · have h : badF p = ℂ ∙ (Pi.single 0 1 : Fin 2 → ℂ) := (if_neg h1).trans (if_pos h2)
      rw [h, if_neg h1, if_pos h2]
      exact finrank_span_singleton single_ne
    · have h : badF p = ⊥ := (if_neg h1).trans (if_neg h2)
      rw [h, if_neg h1, if_neg h2]
      simp

theorem OMA.solution : type_of% @OMA.S_mo_430344.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro E₀ E₁ E₂ _ _ _ _ _ _ _ _ _ d₀ d₁ h hf
    have hc := closed_range_of_finite d₀ d₁ h hf
    exact ⟨hc, harmonic_iff d₀ d₁, harmonic_rep d₀ d₁ h hc⟩
  · intro V _ _ σ hσ F hF n
    exact ⟨opposed_decomp hσ hF, decomp_opposed hσ⟩
  · have hcc : ∀ v, cc (cc v) = v := fun v => by funext i; simp [cc]
    refine ⟨cc, badF, hcc, ⟨?_, ⟨0, by simp [badF]⟩, ⟨2, by simp [badF]⟩⟩, ?_, ?_⟩
    · intro p q hpq
      unfold badF
      split_ifs <;> first | exact le_rfl | exact le_top | exact bot_le | omega
    · intro p
      rw [badF_rank, badF_rank]
      split_ifs <;> omega
    · intro h
      have h1 := ((decomp_opposed hcc h) 1).disjoint
      rw [Submodule.disjoint_def] at h1
      have h2 : badF 1 = ℂ ∙ (Pi.single 0 1 : Fin 2 → ℂ) := by simp [badF]
      have h3 : cc (Pi.single 0 1) = Pi.single 0 1 := by
        funext i
        fin_cases i <;> simp [cc]
      refine single_ne (h1 _ ?_ ?_)
      · rw [h2]; exact Submodule.mem_span_singleton_self _
      · rw [mem_conj, h3, show (1 : ℤ) + 1 - 1 = 1 by norm_num, h2]
        exact Submodule.mem_span_singleton_self _
  · intro V _ _ _ σ hσ F hanti h0 h2 hd Q hQ hp
    exact weight_one hσ F hanti h0 h2 hd Q hQ hp
