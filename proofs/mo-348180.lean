import OMAStatements.S_mo_348180

open OMA.S_mo_348180

lemma V_face {X ι : Type*} (U : ι → Set X) {n : ℕ} (σ : Fin (n + 1) → ι) (k : Fin (n + 1)) :
    V U σ ⊆ V U (σ ∘ k.succAbove) :=
  fun _ hx => Set.mem_iInter.2 fun j => Set.mem_iInter.1 hx (k.succAbove j)


theorem OMA.solution : type_of% @OMA.S_mo_348180.main := by
  intro X _ _ _ ι U hU hcov n c hc
  classical
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U hU (by rw [hcov])
  have mem : ∀ (i : ι) (σ : Fin (n + 1) → ι) (x : X), x ∈ U i → x ∈ V U σ →
      x ∈ V U (Fin.cons i σ : Fin (n + 2) → ι) := by
    intro i σ x hi hx
    refine Set.mem_iInter.2 fun k => ?_
    refine Fin.cases ?_ (fun j => ?_) k
    · simpa using hi
    · simpa using Set.mem_iInter.1 hx j
  let t : (σ : Fin (n + 1) → ι) → ι → V U σ → ℝ := fun σ i x =>
    if h : x.1 ∈ U i then ρ i x.1 * c (Fin.cons i σ) ⟨x.1, mem i σ x.1 h x.2⟩ else 0
  have tzero : ∀ σ i (x : V U σ), ρ i x.1 = 0 → t σ i x = 0 := by
    intro σ i x h
    simp only [t]
    split_ifs <;> simp [h]
  have tcont : ∀ σ i, Continuous (t σ i) := by
    intro σ i
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x.1 ∈ U i
    · have hO : IsOpen {y : V U σ | y.1 ∈ U i} := (hU i).preimage continuous_subtype_val
      have hon : ContinuousOn (t σ i) {y : V U σ | y.1 ∈ U i} := by
        rw [continuousOn_iff_continuous_domRestrict]
        have e : Set.domRestrict {y : V U σ | y.1 ∈ U i} (t σ i) = fun y =>
            ρ i y.1.1 * c (Fin.cons i σ) ⟨y.1.1, mem i σ y.1.1 y.2 y.1.2⟩ := by
          funext y
          exact dif_pos y.2
        rw [e]
        exact ((ρ i).continuous.comp (continuous_subtype_val.comp continuous_subtype_val)).mul
          ((c (Fin.cons i σ)).continuous.comp
            ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))
      exact hon.continuousAt (hO.mem_nhds hx)
    · have hx' : x.1 ∉ tsupport (ρ i) := fun h => hx (hρ i h)
      have h0 : ∀ᶠ y : V U σ in nhds x, t σ i y = 0 := by
        have h1 := notMem_tsupport_iff_eventuallyEq.mp hx'
        have h2 := (continuous_subtype_val.tendsto x).eventually h1
        exact h2.mono fun y hy => tzero σ i y hy
      exact (continuousAt_const (y := (0 : ℝ))).congr (h0.mono fun y hy => hy.symm)
  have tsupp : ∀ σ, LocallyFinite fun i => Function.support (t σ i) := by
    intro σ
    refine (ρ.locallyFinite.preimage_continuous (continuous_subtype_val (p := (· ∈ V U σ)))).subset
      fun i x hx => ?_
    exact fun h => hx (tzero σ i x h)
  refine ⟨fun σ => ⟨fun x => ∑ᶠ i, t σ i x, continuous_finsum (tcont σ) (tsupp σ)⟩, fun σ x => ?_⟩
  have fin : {i | ρ i x.1 ≠ 0}.Finite := ρ.locallyFinite.point_finite x.1
  set s := fin.toFinset with hs
  have hsum : ∑ i ∈ s, ρ i x.1 = 1 := by
    rw [← ρ.sum_eq_one (Set.mem_univ x.1), finsum_eq_sum_of_support_subset]
    intro i hi
    simpa [hs] using hi
  have hb : ∀ k : Fin (n + 2), (∑ᶠ i, t (σ ∘ k.succAbove) i ⟨x.1, V_face U σ k x.2⟩) =
      ∑ i ∈ s, t (σ ∘ k.succAbove) i ⟨x.1, V_face U σ k x.2⟩ := by
    intro k
    apply finsum_eq_sum_of_support_subset
    intro i hi
    have : ρ i x.1 ≠ 0 := fun h => hi (tzero _ i _ h)
    simpa [hs] using this
  change (∑ k : Fin (n + 2), (-1) ^ (k : ℕ) *
    (∑ᶠ i, t (σ ∘ k.succAbove) i ⟨x.1, V_face U σ k x.2⟩)) = c σ x
  simp only [hb, Finset.mul_sum]
  rw [Finset.sum_comm]
  have key : ∀ i ∈ s, (∑ k : Fin (n + 2), (-1) ^ (k : ℕ) *
      t (σ ∘ k.succAbove) i ⟨x.1, V_face U σ k x.2⟩) = ρ i x.1 * c σ x := by
    intro i hi
    have hne : ρ i x.1 ≠ 0 := by simpa [hs] using hi
    have hxi : x.1 ∈ U i := hρ i (subset_tsupport _ hne)
    have hmem : x.1 ∈ V U (Fin.cons i σ : Fin (n + 3) → ι) := by
      refine Set.mem_iInter.2 fun k => ?_
      refine Fin.cases ?_ (fun j => ?_) k
      · simpa using hxi
      · simpa using Set.mem_iInter.1 x.2 j
    have ev : ∀ (τ τ' : Fin (n + 2) → ι) (_ : τ = τ') (h : x.1 ∈ V U τ) (h' : x.1 ∈ V U τ'),
        c τ ⟨x.1, h⟩ = c τ' ⟨x.1, h'⟩ := by
      rintro τ _ rfl h h'; rfl
    have z := hc (Fin.cons i σ) ⟨x.1, hmem⟩
    unfold delta at z
    rw [Fin.sum_univ_succ] at z
    have z0 : c ((Fin.cons i σ : Fin (n + 3) → ι) ∘ (0 : Fin (n + 3)).succAbove)
        ⟨x.1, V_face U _ 0 hmem⟩ = c σ x :=
      ev _ σ (by funext j; simp) _ x.2
    have zs : ∀ k : Fin (n + 2),
        c ((Fin.cons i σ : Fin (n + 3) → ι) ∘ k.succ.succAbove) ⟨x.1, V_face U _ k.succ hmem⟩ =
        c (Fin.cons i (σ ∘ k.succAbove)) ⟨x.1, mem i _ x.1 hxi (V_face U σ k x.2)⟩ := by
      intro k
      refine ev _ _ ?_ _ _
      funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp
      · simp
    simp only [z0, zs, Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ, mul_neg, mul_one,
      neg_mul, Finset.sum_neg_distrib] at z
    have z' : (∑ k : Fin (n + 2), (-1) ^ (k : ℕ) *
        c (Fin.cons i (σ ∘ k.succAbove)) ⟨x.1, mem i _ x.1 hxi (V_face U σ k x.2)⟩) = c σ x := by
      linarith
    rw [← z', Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [t, dif_pos hxi]
    ring
  rw [Finset.sum_congr rfl key, ← Finset.sum_mul, hsum, one_mul]
