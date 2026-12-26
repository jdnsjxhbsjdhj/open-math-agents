import OMAStatements.S_mo_319134

theorem key {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {M : Type*} [AddCommGroup M] (n : ℕ) (f : (Fin (n + 2) → G) → M) (σ : G → M →+ M)
    (P : Subgroup G → Prop) (Ptop : P ⊤) (Pinf : ∀ a b, P a → P b → P (a ⊓ b))
    (eq : ∀ g h, f ((g * ·) ∘ h) = σ g (f h))
    (lc : ∀ h : Fin (n + 2) → G, ∃ N, P N ∧ IsOpen (N : Set G) ∧ ∀ u, (∀ i, u i ∈ N) → f (h * u) = f h)
    (coc : ∀ h : Fin (n + 3) → G, ∑ i : Fin (n + 3), (-1 : ℤ) ^ i.val • f (i.removeNth h) = 0) :
    ∃ N, P N ∧ IsOpen (N : Set G) ∧ ∃ b : (Fin (n + 1) → G) → M, 0 < Nat.card (G ⧸ N) ∧
      (∀ g h, b (fun i => g * h i) = σ g (b h)) ∧
      (∀ h u : Fin (n + 1) → G, (∀ i, u i ∈ N) → b (h * u) = b h) ∧
      ∀ h : Fin (n + 2) → G, ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • b (i.removeNth h) = Nat.card (G ⧸ N) • f h := by
  choose N hP hO hc using lc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun h => {x : Fin (n + 2) → G | ∀ i, (h i)⁻¹ * x i ∈ N h})
    (fun h => by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i => (hO h).preimage (by fun_prop))
    fun x _ => Set.mem_iUnion.2 ⟨x, by simp⟩
  obtain ⟨w1, w3⟩ := t.inf_induction (p := fun W => P W ∧ IsOpen (W : Set G)) ⟨Ptop, isOpen_univ⟩
    (fun a ⟨h1, h2⟩ b ⟨h3, h4⟩ => ⟨Pinf a b h1 h3, h2.inter h4⟩) fun h _ => ⟨hP h, hO h⟩
  have inv : ∀ h u : Fin (n + 2) → G, (∀ i, u i ∈ t.inf N) → f (h * u) = f h := by
    intro h u hu
    obtain ⟨a, ha, hx⟩ := Set.mem_iUnion₂.1 (@ht h trivial)
    simpa [mul_assoc] using (hc a (a⁻¹ * h * u) fun i => mul_mem (hx i) (Finset.inf_le (f := N) ha (hu i))).trans
      (hc a (a⁻¹ * h) hx).symm
  have := @Fintype.ofFinite _ (Subgroup.quotient_finite_of_isOpen _ w3)
  let b : (Fin (n + 1) → G) → M := fun h => ∑ q : G ⧸ t.inf N, f (Fin.cons q.out h)
  have rep : ∀ (x y : G) (h : Fin (n + 1) → G), (x : G ⧸ t.inf N) = y → f (Fin.cons x h) = f (Fin.cons y h) := by
    intro x y h e
    rw [← inv _ (Fin.cons (x⁻¹ * y) 1) (Fin.forall_fin_succ.2 ⟨QuotientGroup.eq.1 e, fun _ => one_mem _⟩)]
    congr 1
    funext i
    cases i using Fin.cases <;> simp
  refine ⟨_, w1, w3, b, Nat.card_pos, fun g h => ?_, fun h u hu => Finset.sum_congr rfl fun q _ => ?_, fun h => ?_⟩
  · simp only [b, map_sum]
    symm
    refine Fintype.sum_equiv (MulAction.toPerm g) _ _ fun q => ?_
    rw [← eq, Fin.comp_cons]
    apply rep
    rw [QuotientGroup.out_eq']
    exact MulAction.Quotient.mk_smul_out _ g q
  · rw [← inv (Fin.cons q.out h) (Fin.cons 1 u) (Fin.forall_fin_succ.2 ⟨one_mem _, hu⟩)]
    congr 1
    funext i
    cases i using Fin.cases <;> simp
  · have step : ∀ x : G, f h = ∑ j : Fin (n + 2), (-1 : ℤ) ^ j.val • f (Fin.cons x (j.removeNth h)) := by
      intro x
      have := coc (Fin.cons x h)
      rw [Fin.sum_univ_succ] at this
      simp [pow_succ, ← Fin.cons_comp_succ_succAbove, add_neg_eq_zero] at this ⊢
      exact this
    simp only [b, Finset.smul_sum]
    rw [Finset.sum_comm]
    simp [← step]

theorem OMA.solution : type_of% @OMA.S_mo_319134.main := by
  intro G _ _ _ _ _ M _ _ isCocycle isCochain
  refine (and_iff_left_of_imp fun gen => ⟨?_, ?_⟩).2 fun n f hf => ?_
  · obtain ⟨N, hN, hO, b, hk, b1, b2, b3⟩ := key n f (DistribSMul.toAddMonoidHom M) Subgroup.Normal inferInstance
      (fun _ _ _ _ => inferInstance) hf.1 hf.2.1 hf.2.2
    exact ⟨_, b, hk, ⟨b1, fun h => ⟨N, hN, hO, b2 h⟩⟩, b3⟩
  · intro div n f hf
    obtain ⟨k, b, hk, hb, e⟩ := gen n f hf
    choose d hd hu using fun m => div k hk m
    let D : M →+ M := AddMonoidHom.mk' d fun x y => (hu _ _ (by simp only [smul_add, hd])).symm
    refine ⟨fun h => D (b h), ⟨fun g h => (congrArg D (hb.1 g h)).trans
      (hu (g • b h) (g • d (b h)) (by simp only [← smul_comm g k, hd])).symm, fun h => ?_⟩, fun h => ?_⟩
    · obtain ⟨N, a, c, r⟩ := hb.2 h
      exact ⟨N, a, c, fun u hu => congrArg D (r u hu)⟩
    · simp only [← map_zsmul, ← map_sum, e]
      exact (hu _ _ rfl).symm
  · intro K _ n f eq lc coc
    obtain ⟨N, ⟨L, hL⟩, -, b, hk, b1, b2, b3⟩ := key n f (fun g => (Units.map g.toMonoidHom).toAdditive)
      (fun N => ∃ L : FiniteGaloisIntermediateField K _, L.fixingSubgroup ≤ N) ⟨⊥, le_top⟩
      (fun a b ⟨L1, h1⟩ ⟨L2, h2⟩ => ⟨L1 ⊔ L2, IntermediateField.fixingSubgroup_sup.trans_le (inf_le_inf h1 h2)⟩)
      eq (fun h => (lc h).elim fun L hL => ⟨_, ⟨L, le_rfl⟩, L.fixingSubgroup_isOpen, hL⟩) coc
    refine ⟨_, b, hk, b1, fun h => ⟨L, fun u hu => b2 h u fun i => hL (hu i)⟩, b3, fun _ => ?_⟩
    have : Subsingleton Gal(SeparableClosure K/K) := ⟨fun x y => by
      ext z
      obtain ⟨w, rfl⟩ := IsSepClosed.algebraMap_surjective K _ z
      simp⟩
    exact Nat.card_unique (α := Quotient _)
