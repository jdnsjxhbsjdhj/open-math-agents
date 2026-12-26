import OMAStatements.S_mo_470888

open OMA.S_mo_470888

theorem OMA.solution : type_of% @OMA.S_mo_470888.main := by
  have hchar : ∀ (G : Type) [Group G] (H : Subgroup G),
      FaithfulSMul G (G ⧸ H) ↔ ∀ N : Subgroup G, N.Normal → N ≤ H → N = ⊥ := by
    intro G _ H
    constructor
    · intro hF N hN hNH
      rw [Subgroup.eq_bot_iff_forall]
      intro g hg
      have heq : ∀ x : G ⧸ H, g • x = (1 : G) • x := by
        intro x
        induction x using QuotientGroup.induction_on with
        | H a =>
          change ((g * a : G) : G ⧸ H) = ((1 * a : G) : G ⧸ H)
          rw [one_mul, QuotientGroup.eq]
          have hmem : (g * a)⁻¹ * a ∈ H := by
            have : a⁻¹ * g⁻¹ * a ∈ N := by
              simpa [mul_assoc] using hN.conj_mem g⁻¹ (N.inv_mem hg) a⁻¹
            simpa [mul_assoc] using hNH this
          exact hmem
      exact eq_of_smul_eq_smul heq
    · intro hmin
      let K : Subgroup G := (MulAction.toPermHom G (G ⧸ H)).ker
      have hKnorm : K.Normal := MonoidHom.normal_ker _
      have hKH : K ≤ H := by
        intro g hg
        have h1 : g • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := by
          have : (MulAction.toPermHom G (G ⧸ H)) g ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := by
            change ((MulAction.toPermHom G (G ⧸ H)) g) ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H)
            rw [MonoidHom.mem_ker.mp hg]
            rfl
          exact this
        change ((g * 1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) at h1
        rw [mul_one, QuotientGroup.eq] at h1
        simpa using H.inv_mem h1
      have hKbot : K = ⊥ := hmin K hKnorm hKH
      refine ⟨fun {g₁ g₂} h => ?_⟩
      have hker : g₁⁻¹ * g₂ ∈ K := by
        rw [MonoidHom.mem_ker]
        ext x
        change (g₁⁻¹ * g₂) • x = x
        rw [mul_smul, ← h x, inv_smul_smul]
      rw [hKbot, Subgroup.mem_bot] at hker
      exact inv_mul_eq_one.mp hker
  refine ⟨hchar, ?_⟩
  let G := Multiplicative (ZMod 2 × ZMod 2)
  let H : Subgroup G :=
    { carrier := {x | x.toAdd.2 = 0}
      mul_mem' := by
        intro a b ha hb
        change a.toAdd.2 + b.toAdd.2 = 0
        rw [ha, hb, add_zero]
      one_mem' := rfl
      inv_mem' := by
        intro a ha
        change -a.toAdd.2 = 0
        rw [ha, neg_zero] }
  have hHnorm : H.Normal := ⟨fun n hn g => by
    change g.toAdd.2 + n.toAdd.2 + -g.toAdd.2 = 0
    rw [hn, add_zero, add_neg_cancel]⟩
  have hHne_bot : H ≠ ⊥ := by
    intro hbot
    have hmem : Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2)) ∈ H := rfl
    rw [hbot, Subgroup.mem_bot] at hmem
    have : (1 : ZMod 2) = 0 := congrArg (fun x : G => x.toAdd.1) hmem
    exact one_ne_zero this
  have hHne_top : H ≠ ⊤ := by
    intro htop
    have hmem : Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 2)) ∈ H := by
      rw [htop]
      trivial
    exact one_ne_zero hmem
  have hnot : ¬ FaithfulSMul G (G ⧸ H) := by
    intro hF
    exact hHne_bot ((hchar G H).mp hF H hHnorm le_rfl)
  exact ⟨G, inferInstance, H, hHne_bot, hHne_top, hnot⟩
