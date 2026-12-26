import OMAStatements.S_mo_125260

open OMA.S_mo_125260

section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem refl_refl (α v : V) (h : α ≠ 0) : srefl α (srefl α v) = v := by
  have hn : inner ℝ α α ≠ (0 : ℝ) := inner_self_ne_zero.mpr h
  have key : inner ℝ α (srefl α v) = -(inner ℝ α v : ℝ) := by
    simp only [srefl, inner_sub_right, real_inner_smul_right]
    field_simp
    ring
  unfold srefl at key ⊢
  rw [key]
  have : 2 * -(inner ℝ α v : ℝ) / inner ℝ α α = -(2 * inner ℝ α v / inner ℝ α α) := by ring
  rw [this, neg_smul]
  abel

theorem refl_inner (α u v : V) (h : α ≠ 0) : inner ℝ (srefl α u) (srefl α v) = (inner ℝ u v : ℝ) := by
  have hn : inner ℝ α α ≠ (0 : ℝ) := inner_self_ne_zero.mpr h
  simp only [srefl, inner_sub_right, inner_sub_left, real_inner_smul_right, real_inner_smul_left]
  rw [real_inner_comm α u]
  field_simp
  ring

theorem refl_conj (β α v : V) (h : β ≠ 0) :
    srefl (srefl β α) v = srefl β (srefl α (srefl β v)) := by
  have h1 : inner ℝ (srefl β α) v = (inner ℝ α (srefl β v) : ℝ) := by
    conv_lhs => rw [← refl_refl β v h]
    exact refl_inner β α (srefl β v) h
  have h2 : inner ℝ (srefl β α) (srefl β α) = (inner ℝ α α : ℝ) := refl_inner β α α h
  have lin : ∀ (x y : V) (c : ℝ), srefl β (x - c • y) = srefl β x - c • srefl β y := by
    intro x y c
    simp only [srefl, inner_sub_right, real_inner_smul_right, mul_sub, sub_div, sub_smul, smul_sub, smul_smul]
    have e : 2 * (c * inner ℝ β y) / inner ℝ β β = c * (2 * inner ℝ β y / inner ℝ β β) := by ring
    rw [e]
    abel
  conv_rhs => rw [show srefl α (srefl β v) = srefl β v - (2 * inner ℝ α (srefl β v) / inner ℝ α α) • α from rfl]
  rw [lin, refl_refl β v h]
  show v - (2 * inner ℝ (srefl β α) v / inner ℝ (srefl β α) (srefl β α)) • srefl β α = _
  rw [h1, h2]

end

theorem OMA.solution : type_of% @OMA.S_mo_125260.main := by
  intro V _ _ Φ f hf hcl hint hred
  have ne0 : ∀ α ∈ Φ, α ≠ 0 := fun α hα h => hf α hα (by rw [h, map_zero])
  have nn : ∀ α ∈ Φ, (0 : ℝ) < inner ℝ α α := fun α hα => real_inner_self_pos.mpr (ne0 α hα)
  have neg : ∀ α ∈ Φ, -α ∈ Φ := by
    intro α hα
    have hn : inner ℝ α α ≠ (0 : ℝ) := (nn α hα).ne'
    have : srefl α α = -α := by
      unfold srefl
      rw [mul_div_assoc, div_self hn, mul_one, two_smul]
      abel
    exact this ▸ hcl α hα α hα
  have mem : ∀ α, α ∈ simpleRoots Φ f ↔ α ∈ Φ ∧ 0 < f α ∧
      ∀ β ∈ Φ, 0 < f β → β ≠ α → 0 < inner ℝ α β → f (srefl β α) < 0 := by
    intro α
    simp only [simpleRoots, Finset.mem_filter]
  have obtuse : ∀ α ∈ simpleRoots Φ f, ∀ β ∈ simpleRoots Φ f, α ≠ β → f α ≤ f β →
      inner ℝ α β ≤ (0 : ℝ) := by
    intro α hα β hβ hne hle
    obtain ⟨hαΦ, hfα, sα⟩ := (mem α).1 hα
    obtain ⟨hβΦ, hfβ, sβ⟩ := (mem β).1 hβ
    by_contra hcon
    have hip : (0 : ℝ) < inner ℝ α β := not_le.1 hcon
    have hip' : (0 : ℝ) < inner ℝ β α := by rwa [real_inner_comm]
    have hA := nn α hαΦ
    have hB := nn β hβΦ
    obtain ⟨c, hc⟩ := hint β hβΦ α hαΦ
    obtain ⟨d, hd⟩ := hint α hαΦ β hβΦ
    rw [real_inner_comm α β] at hc
    have hcpos : 0 < c := by
      have : (0 : ℝ) < c := by rw [← hc]; positivity
      exact_mod_cast this
    have hdpos : 0 < d := by
      have : (0 : ℝ) < d := by rw [← hd]; positivity
      exact_mod_cast this
    have hc' : 2 * inner ℝ α β = (c : ℝ) * inner ℝ β β := by
      rw [← hc]; field_simp
    have hd' : 2 * inner ℝ α β = (d : ℝ) * inner ℝ α α := by
      rw [← hd]; field_simp
    have r1 : srefl β α = α - (c : ℝ) • β := by
      unfold srefl; rw [real_inner_comm α β, hc]
    have r2 : srefl α β = β - (d : ℝ) • α := by
      unfold srefl; rw [hd]
    have s1 : f α - c * f β < 0 := by
      have := sα β hβΦ hfβ hne.symm hip
      rwa [r1, map_sub, map_smul, smul_eq_mul] at this
    have s2 : f β - d * f α < 0 := by
      have := sβ α hαΦ hfα hne hip'
      rwa [r2, map_sub, map_smul, smul_eq_mul] at this
    have cs : inner ℝ α β * inner ℝ α β < inner ℝ α α * (inner ℝ β β : ℝ) := by
      have h1 := real_inner_mul_inner_self_le α β
      rcases h1.lt_or_eq with h | h
      · exact h
      exfalso
      have hz : inner ℝ (β - (inner ℝ α β / inner ℝ α α : ℝ) • α)
          (β - (inner ℝ α β / inner ℝ α α : ℝ) • α) = (0 : ℝ) := by
        simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
        rw [real_inner_comm α β]
        field_simp
        linear_combination -h
      have hβ' : β = (inner ℝ α β / inner ℝ α α : ℝ) • α :=
        sub_eq_zero.1 (inner_self_eq_zero.1 hz)
      have := hred α hαΦ _ (hβ' ▸ hβΦ)
      rcases this with h2 | h2
      · exact hne (by rw [hβ', h2, one_smul])
      · have : (0 : ℝ) < inner ℝ α β / inner ℝ α α := div_pos hip hA
        linarith
    have hcd : c * d < 4 := by
      have : (c : ℝ) * d < 4 := by
        have e : ((c : ℝ) * d) * (inner ℝ α α * inner ℝ β β)
            = 4 * (inner ℝ α β * inner ℝ α β) := by
          linear_combination (-(2 * inner ℝ α β)) * hc' - (c : ℝ) * inner ℝ β β * hd'
        nlinarith [mul_pos hA hB]
      exact_mod_cast this
    have hd1 : d ≠ 1 := by
      intro h
      rw [h] at s2
      push_cast at s2
      linarith
    have hd2 : 2 ≤ d := by omega
    have hc1 : c = 1 := by
      by_contra h
      have : 2 ≤ c := by omega
      nlinarith
    have hd3 : d ≤ 3 := by subst hc1; omega
    subst hc1
    push_cast at hc' s1
    set A : ℝ := inner ℝ α α with hAdef
    have hB' : inner ℝ β β = (d : ℝ) * A := by linarith
    have hP : inner ℝ α β = (d : ℝ) * A / 2 := by linarith
    have hP' : inner ℝ β α = (d : ℝ) * A / 2 := by rw [real_inner_comm]; exact hP
    set γ := β - α with hγ
    have hγΦ : γ ∈ Φ := by
      have := neg _ (hcl β hβΦ α hαΦ)
      rw [r1] at this
      push_cast at this
      rwa [one_smul, neg_sub] at this
    have hfγ : 0 < f γ := by
      refine lt_of_le_of_ne ?_ (hf γ hγΦ).symm
      rw [hγ, map_sub]; linarith
    have gg : inner ℝ γ γ = A := by
      simp only [hγ, inner_sub_left, inner_sub_right]
      rw [hP, hP', hB', ← hAdef]; ring
    have bg : inner ℝ β γ = (d : ℝ) * A / 2 := by
      rw [hγ, inner_sub_right, hB', hP']; ring
    have ag : inner ℝ α γ = (d : ℝ) * A / 2 - A := by
      rw [hγ, inner_sub_right, hP, ← hAdef]
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hdpos
    have hbg : (0 : ℝ) < inner ℝ β γ := by rw [bg]; positivity
    have hγβ : γ ≠ β := by
      intro h
      exact ne0 α hαΦ (by simpa [hγ, sub_eq_self] using h)
    have rb : srefl γ β = β - (d : ℝ) • γ := by
      unfold srefl
      rw [real_inner_comm β γ, bg, gg]
      congr 2
      field_simp
    have s3 : f β - d * f γ < 0 := by
      have := sβ γ hγΦ hfγ hγβ hbg
      rwa [rb, map_sub, map_smul, smul_eq_mul] at this
    rw [hγ, map_sub] at s3
    rcases (show d = 2 ∨ d = 3 by omega) with h | h
    · subst h
      push_cast at s2 s3
      linarith
    subst h
    push_cast at s2 s3 ag hP hB' r2
    have hag : (0 : ℝ) < inner ℝ α γ := by
      rw [ag]; linarith
    have hγα : γ ≠ α := by
      intro h
      have e : β = (2 : ℝ) • α := by
        rw [two_smul]; rw [hγ, sub_eq_iff_eq_add] at h; exact h
      rcases hred α hαΦ 2 (e ▸ hβΦ) with h2 | h2 <;> norm_num at h2
    have ra : srefl γ α = α - γ := by
      unfold srefl
      rw [real_inner_comm α γ, ag, gg]
      have : 2 * (3 * A / 2 - A) / A = 1 := by field_simp; ring
      rw [this, one_smul]
    have s4 : f α - f γ < 0 := by
      have := sα γ hγΦ hfγ hγα hag
      rwa [ra, map_sub] at this
    rw [hγ, map_sub] at s4
    set δ := (3 : ℝ) • α - β with hδ
    have hδΦ : δ ∈ Φ := by
      have := neg _ (hcl α hαΦ β hβΦ)
      rw [r2] at this
      rwa [neg_sub] at this
    have hfδ : 0 < f δ := by
      refine lt_of_le_of_ne ?_ (hf δ hδΦ).symm
      rw [hδ, map_sub, map_smul, smul_eq_mul]; linarith
    have ad : inner ℝ α δ = 3 * A / 2 := by
      rw [hδ, inner_sub_right, real_inner_smul_right, hP, ← hAdef]; ring
    have dd : inner ℝ δ δ = 3 * A := by
      simp only [hδ, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
      rw [hP, hP', hB', ← hAdef]; ring
    have had : (0 : ℝ) < inner ℝ α δ := by rw [ad]; linarith
    have hδα : δ ≠ α := by
      intro h
      have e : β = (2 : ℝ) • α := by
        have : (3 : ℝ) • α - α = β := by
          rw [hδ, sub_eq_iff_eq_add] at h
          rw [h]; abel
        rw [← this, show (3 : ℝ) = 2 + 1 by norm_num, add_smul, one_smul]; abel
      rcases hred α hαΦ 2 (e ▸ hβΦ) with h2 | h2 <;> norm_num at h2
    have rd : srefl δ α = α - δ := by
      unfold srefl
      rw [real_inner_comm α δ, ad, dd]
      have : 2 * (3 * A / 2) / (3 * A) = 1 := by field_simp
      rw [this, one_smul]
    have s5 : f α - f δ < 0 := by
      have := sα δ hδΦ hfδ hδα had
      rwa [rd, map_sub] at this
    rw [hδ, map_sub, map_smul, smul_eq_mul] at s5
    linarith
  have obt : ∀ α ∈ simpleRoots Φ f, ∀ β ∈ simpleRoots Φ f, α ≠ β → inner ℝ α β ≤ (0 : ℝ) := by
    intro α hα β hβ hne
    rcases le_total (f α) (f β) with h | h
    · exact obtuse α hα β hβ hne h
    · rw [real_inner_comm]
      exact obtuse β hβ α hα hne.symm h
  have li : LinearIndependent ℝ (fun δ : simpleRoots Φ f => (δ : V)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have pos : ∀ g : simpleRoots Φ f → ℝ, (∑ i, g i • (i : V)) = 0 → ∀ i, g i ≤ 0 := by
      intro g hg
      set u : V := ∑ i, max (g i) 0 • (i : V) with hu
      have hu2 : u = ∑ i, max (-g i) 0 • (i : V) := by
        rw [← sub_eq_zero, hu, ← Finset.sum_sub_distrib, ← hg]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← sub_smul]
        congr 1
        rcases le_total (g i) 0 with h | h
        · rw [max_eq_right h, max_eq_left (by linarith : 0 ≤ -g i)]; ring
        · rw [max_eq_left h, max_eq_right (by linarith : -g i ≤ 0)]; ring
      have huu : inner ℝ u u ≤ (0 : ℝ) := by
        conv_lhs => arg 3; rw [hu2]
        rw [hu, sum_inner]
        refine Finset.sum_nonpos fun i _ => ?_
        rw [inner_sum]
        refine Finset.sum_nonpos fun j _ => ?_
        rw [real_inner_smul_left, real_inner_smul_right]
        by_cases hij : i = j
        · subst hij
          have : max (g i) 0 * max (-g i) 0 = 0 := by
            rcases le_total (g i) 0 with h | h
            · rw [max_eq_right h, zero_mul]
            · rw [max_eq_right (by linarith : -g i ≤ 0), mul_zero]
          rw [← mul_assoc, this, zero_mul]
        · have := obt i i.2 j j.2 (fun h => hij (Subtype.ext h))
          exact mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _)
            (mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _) this)
      have hu0 : u = 0 := inner_self_eq_zero.1 (le_antisymm huu real_inner_self_nonneg)
      have hfu : ∑ i : simpleRoots Φ f, max (g i) 0 * f (i : V) = 0 := by
        have := congrArg f hu0
        rw [hu, map_sum, map_zero] at this
        simpa only [map_smul, smul_eq_mul] using this
      intro i
      have hnn : ∀ j ∈ Finset.univ, 0 ≤ max (g j) 0 * f ((j : simpleRoots Φ f) : V) :=
        fun j _ => mul_nonneg (le_max_right _ _) (le_of_lt ((mem _).1 j.2).2.1)
      have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hfu i (Finset.mem_univ _)
      rcases mul_eq_zero.1 this with h | h
      · exact h ▸ le_max_left _ _
      · exact absurd h (((mem _).1 i.2).2.1).ne'
    intro i
    have h1 := pos g hg i
    have h2 := pos (fun i => -g i) (by simp only [neg_smul, Finset.sum_neg_distrib, hg, neg_zero]) i
    exact le_antisymm h1 (by linarith)
  classical
  have gen : ∀ n : ℕ, ∀ α ∈ Φ, 0 < f α → (Φ.filter fun β => 0 < f β ∧ f β < f α).card = n →
      α ∈ AddSubmonoid.closure (simpleRoots Φ f : Set V) ∧
      ∃ l : List V, (∀ δ ∈ l, δ ∈ simpleRoots Φ f) ∧ ∀ v : V, srefl α v = l.foldr srefl v := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro α hα hfα hn
      by_cases hs : α ∈ simpleRoots Φ f
      · refine ⟨AddSubmonoid.subset_closure hs, [α], ?_, fun v => rfl⟩
        simpa using hs
      rw [mem] at hs
      have : ∃ β ∈ Φ, 0 < f β ∧ β ≠ α ∧ 0 < inner ℝ α β ∧ 0 ≤ f (srefl β α) := by
        by_contra hc
        apply hs
        refine ⟨hα, hfα, fun β hβ hfβ hne hip => ?_⟩
        by_contra h
        exact hc ⟨β, hβ, hfβ, hne, hip, not_lt.1 h⟩
      obtain ⟨β, hβ, hfβ, hne, hip, hge⟩ := this
      have hγΦ : srefl β α ∈ Φ := hcl β hβ α hα
      have hfγ : 0 < f (srefl β α) := lt_of_le_of_ne hge (hf _ hγΦ).symm
      obtain ⟨c, hc⟩ := hint β hβ α hα
      have hip' : (0 : ℝ) < inner ℝ β α := by rwa [real_inner_comm]
      have hcpos : 0 < c := by
        have : (0 : ℝ) < c := by
          rw [← hc]
          exact div_pos (by linarith) (nn β hβ)
        exact_mod_cast this
      have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hcpos
      have r : srefl β α = α - (c : ℝ) • β := by
        unfold srefl; rw [hc]
      have hfr : f (srefl β α) = f α - c * f β := by
        rw [r, map_sub, map_smul, smul_eq_mul]
      have l1 : f (srefl β α) < f α := by
        rw [hfr]; nlinarith
      have l2 : f β < f α := by
        have : f β ≤ c * f β := le_mul_of_one_le_left hfβ.le hc1
        linarith
      have smaller : ∀ γ ∈ Φ, 0 < f γ → f γ < f α →
          γ ∈ AddSubmonoid.closure (simpleRoots Φ f : Set V) ∧
          ∃ l : List V, (∀ δ ∈ l, δ ∈ simpleRoots Φ f) ∧ ∀ v : V, srefl γ v = l.foldr srefl v := by
        intro γ hγ hfγ' hlt
        refine ih _ ?_ γ hγ hfγ' rfl
        rw [← hn]
        refine Finset.card_lt_card ⟨fun x hx => ?_, fun h => ?_⟩
        · simp only [Finset.mem_filter] at hx ⊢
          exact ⟨hx.1, hx.2.1, hx.2.2.trans hlt⟩
        · have := h (show γ ∈ Φ.filter fun β => 0 < f β ∧ f β < f α by
            simp only [Finset.mem_filter]; exact ⟨hγ, hfγ', hlt⟩)
          simp only [Finset.mem_filter] at this
          exact lt_irrefl _ this.2.2
      obtain ⟨m1, l, hl, el⟩ := smaller _ hγΦ hfγ l1
      obtain ⟨m2, k, hk, ek⟩ := smaller β hβ hfβ l2
      constructor
      · have e : α = srefl β α + c.toNat • β := by
          have : ((c.toNat : ℕ) : ℝ) = (c : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg hcpos.le
          rw [← Nat.cast_smul_eq_nsmul ℝ, this, r]
          abel
        rw [e]
        exact add_mem m1 (nsmul_mem m2 _)
      · refine ⟨k ++ l ++ k, ?_, fun v => ?_⟩
        · intro δ hδ
          simp only [List.mem_append] at hδ
          rcases hδ with (h | h) | h
          exacts [hk δ h, hl δ h, hk δ h]
        · have e : srefl (srefl β (srefl β α)) v = srefl β (srefl (srefl β α) (srefl β v)) :=
            refl_conj β (srefl β α) v (ne0 β hβ)
          rw [refl_refl β α (ne0 β hβ)] at e
          rw [List.foldr_append, List.foldr_append, ← ek, ← el, ← ek]
          exact e
  exact ⟨obt, li, fun α hα hfα => (gen _ α hα hfα rfl).1, fun α hα hfα => (gen _ α hα hfα rfl).2⟩
