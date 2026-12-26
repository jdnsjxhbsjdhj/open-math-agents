import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1

/-! Case 2A with fewer than five outside low-degree points. -/

section
open Finset
open scoped Classical

/-- A core subfamily admitting no coloring and pair precover of the required form. -/
abbrev E19Case2ACoreObstruction (L L3 : Finset (Finset (Fin 13))) : Prop :=
  ∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1
end

section
open Finset
open scoped Classical
open E19H3Bal6Engine
namespace E19H3Proof
set_option maxHeartbeats 800000 in

theorem close_of_k7_iso_precover (L : Finset (Finset (Fin 13)))
    (_hsize : ∀ a ∈ L, 2 ≤ a.card)
    (_hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (_hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (b₁ t_iso : Finset (Fin 13)) (_hb₁L : b₁ ∈ L) (_hb₁4 : b₁.card = 4)
    (_hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (hMcore : E19Case2ACoreObstruction L (L.filter fun b => 3 ≤ b.card))
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hc6 : ∀ A : ↑(L.filter fun b => 3 ≤ b.card), c3 A = 6 → A.1 = b₁ ∨ A.1 = t_iso)
    (N0 : Fin 7 → Finset (Finset (Fin 13)))
    (hN0_sub : ∀ c, N0 c ⊆ L.filter fun e => e.card = 2)
    (hN0_match : ∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hN0_disjB : ∀ A : ↑(L.filter fun b => 3 ≤ b.card), ∀ e ∈ N0 (c3 A), Disjoint A.1 e)
    (hN0_pdisj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂))
    (hN0_6 : N0 6 = ∅)
    (s : Fin 13)
    (hP6 : ∀ v : Fin 13, ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤ 6)
    (hP5 : ∀ v : Fin 13, v ≠ s → v ∈ b₁ ∪ t_iso →
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤ 5) :
    False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let L2 := L.filter fun e => e.card = 2
  let rem (F : Fin 7 → Finset (Finset (Fin 13))) (v : Fin 13) : ℕ :=
    ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion F).card
  let Valid (F : Fin 7 → Finset (Finset (Fin 13))) : Prop :=
    (∀ c, F c ⊆ L2) ∧
    (∀ c, ∀ e₁ ∈ F c, ∀ e₂ ∈ F c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ A : ↑L3, ∀ e ∈ F (c3 A), Disjoint A.1 e) ∧
    (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (F c₁) (F c₂)) ∧
    (∀ v : Fin 13, rem F v ≤ rem N0 v) ∧
    (∀ v : Fin 13, v ∉ b₁ ∪ t_iso → (∃ e ∈ F 6, v ∈ e) → rem F v ≤ 5)
  have hL2_le78 : L2.card ≤ 78 := by
    have hsub : L2 ⊆ (univ : Finset (Fin 13)).powersetCard 2 := fun e he =>
      mem_powersetCard.mpr ⟨subset_univ e, (mem_filter.mp he).2⟩
    exact (card_le_card hsub).trans (by rw [card_powersetCard, card_univ, Fintype.card_fin]; decide)
  have hV0 : Valid N0 := ⟨hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, fun _ => le_rfl,
    fun v _ ⟨e, he, _⟩ => by rw [hN0_6] at he; exact absurd he (notMem_empty e)⟩
  let Q (m : ℕ) : Prop := ∃ F, Valid F ∧ 78 - (Finset.univ.biUnion F).card = m
  have hQex : ∃ m, Q m := ⟨78 - (Finset.univ.biUnion N0).card, N0, hV0, rfl⟩
  obtain ⟨N, hVN, hNkey⟩ := Nat.find_spec hQex
  have hNmax : ∀ F, Valid F → (Finset.univ.biUnion F).card ≤ (Finset.univ.biUnion N).card := by
    intro F hVF
    have hF78 : (Finset.univ.biUnion F).card ≤ 78 :=
      (card_le_card (biUnion_subset.mpr fun c _ => hVF.1 c)).trans hL2_le78
    have hN78 : (Finset.univ.biUnion N).card ≤ 78 :=
      (card_le_card (biUnion_subset.mpr fun c _ => hVN.1 c)).trans hL2_le78
    have hle : 78 - (Finset.univ.biUnion N).card ≤ 78 - (Finset.univ.biUnion F).card := by
      rw [hNkey]; exact Nat.find_min' hQex ⟨F, hVF, rfl⟩
    omega
  obtain ⟨hN_sub, hN_match, hN_disjB, hN_pdisj, hN_P, hN_6⟩ := hVN
  have hrem_le6 : ∀ v : Fin 13, rem N v ≤ 6 := fun v => (hN_P v).trans (hP6 v)
  have hfree : ∀ x : Fin 13, rem N x = 6 → x ≠ s → x ∉ b₁ ∪ t_iso ∧ ∀ e' ∈ N 6, x ∉ e' := by
    intro x hx6 hxs
    have hxb : x ∉ b₁ ∪ t_iso := fun hx => by
      have := (hN_P x).trans (hP5 x hxs hx); change rem N x ≤ 5 at this; omega
    exact ⟨hxb, fun e' he' hxe' => by have := hN_6 x hxb ⟨e', he', hxe'⟩; omega⟩
  have hstar_L : ∀ e ∈ L2 \ Finset.univ.biUnion N,
      e ⊆ Finset.univ.filter (fun v : Fin 13 => rem N v = 6) → s ∈ e := by
    intro e he hesub
    by_contra hsnot
    obtain ⟨heL2, henotN⟩ := mem_sdiff.mp he
    obtain ⟨u, w, huw, rfl⟩ := card_eq_two.mp (mem_filter.mp heL2).2
    have hu6 : rem N u = 6 := (mem_filter.mp (hesub (mem_insert_self u {w}))).2
    have hw6 : rem N w = 6 := (mem_filter.mp (hesub (mem_insert_of_mem (mem_singleton_self w)))).2
    have hus : u ≠ s := fun h => hsnot (h ▸ mem_insert_self u {w})
    have hws : w ≠ s := fun h => hsnot (h ▸ mem_insert_of_mem (mem_singleton_self w))
    obtain ⟨hub, huE⟩ := hfree u hu6 hus
    obtain ⟨hwb, hwE⟩ := hfree w hw6 hws
    let N' : Fin 7 → Finset (Finset (Fin 13)) := fun c =>
      if c = 6 then insert ({u, w} : Finset (Fin 13)) (N 6) else N c
    have hbi' : Finset.univ.biUnion N' = insert ({u, w} : Finset (Fin 13)) (Finset.univ.biUnion N) := by
      ext e'; simp only [mem_biUnion, mem_univ, true_and, mem_insert, N']
      constructor
      · rintro ⟨c, hc⟩; split_ifs at hc with h
        · rcases mem_insert.mp hc with rfl | hc'
          · exact Or.inl rfl
          · exact Or.inr ⟨6, hc'⟩
        · exact Or.inr ⟨c, hc⟩
      · rintro (rfl | ⟨c, hc⟩)
        · exact ⟨6, by simp⟩
        · by_cases h : c = 6
          · subst h; exact ⟨6, by simp [hc]⟩
          · exact ⟨c, by simp [h, hc]⟩
    have hremN' : ∀ v : Fin 13, rem N' v ≤ rem N v := fun v => by
      have hsub : (L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N' ⊆
          (L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N := by
        rw [hbi']; exact sdiff_subset_sdiff Subset.rfl (subset_insert _ _)
      exact card_le_card hsub
    have hrem5 : ∀ v : Fin 13, v ∈ ({u, w} : Finset (Fin 13)) → rem N v = 6 → rem N' v ≤ 5 := by
      intro v hv hv6
      have hmem : ({u, w} : Finset (Fin 13)) ∈
          (L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N :=
        mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp heL2).1, (mem_filter.mp heL2).2, hv⟩, henotN⟩
      have heq : (L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N' =
          ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).erase {u, w} := by
        rw [hbi', sdiff_insert]
      change ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N').card ≤ 5
      rw [heq, card_erase_of_mem hmem]; change rem N v - 1 ≤ 5; omega
    have hVN' : Valid N' := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro c; dsimp only [N']; split_ifs with h
        · exact insert_subset heL2 (hN_sub 6)
        · exact hN_sub c
      · intro c e₁ h1 e₂ h2 hne; dsimp only [N'] at h1 h2; split_ifs at h1 h2 with h
        · rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
          · exact absurd rfl hne
          · exact disjoint_left.mpr fun x hx hxe => by
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl; exact huE e₂ h2' hxe; exact hwE e₂ h2' hxe
          · exact disjoint_right.mpr fun x hx hxe => by
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl; exact huE e₁ h1' hxe; exact hwE e₁ h1' hxe
          · exact hN_match 6 e₁ h1' e₂ h2' hne
        · exact hN_match c e₁ h1 e₂ h2 hne
      · intro A e' he'; dsimp only [N'] at he'; split_ifs at he' with h
        · rcases mem_insert.mp he' with rfl | he''
          · refine disjoint_right.mpr fun x hx hxA => ?_
            have hxU : x ∈ b₁ ∪ t_iso := by
              rcases hc6 A h with hA | hA
              · exact mem_union_left _ (hA ▸ hxA)
              · exact mem_union_right _ (hA ▸ hxA)
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl; exact hub hxU; exact hwb hxU
          · exact hN_disjB A e' (h ▸ he'')
        · exact hN_disjB A e' he'
      · intro c₁ c₂ hne; dsimp only [N']; split_ifs with h1 h2 h3
        · exact absurd (h1.trans h2.symm) hne
        · subst h1
          exact disjoint_insert_left.mpr
            ⟨fun h => henotN (mem_biUnion.mpr ⟨c₂, mem_univ _, h⟩), hN_pdisj 6 c₂ hne⟩
        · subst h3
          exact disjoint_insert_right.mpr
            ⟨fun h => henotN (mem_biUnion.mpr ⟨c₁, mem_univ _, h⟩), hN_pdisj c₁ 6 hne⟩
        · exact hN_pdisj c₁ c₂ hne
      · intro v; exact (hremN' v).trans (hN_P v)
      · rintro v hvb ⟨e', he', hve'⟩
        have he'' : e' ∈ insert ({u, w} : Finset (Fin 13)) (N 6) := by simpa [N'] using he'
        rcases mem_insert.mp he'' with rfl | he6
        · have hv6 : rem N v = 6 := by
            simp only [mem_insert, mem_singleton] at hve'
            rcases hve' with rfl | rfl; exact hu6; exact hw6
          exact hrem5 v hve' hv6
        · exact (hremN' v).trans (hN_6 v hvb ⟨e', he6, hve'⟩)
    have hle := hNmax N' hVN'
    rw [hbi', card_insert_of_notMem henotN] at hle; omega
  obtain ⟨M, hML, _, _, hnoMAF⟩ := hMcore
  have hM_le : ∀ v : Fin 13,
      ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ rem N v := fun v =>
    card_le_card (sdiff_subset_sdiff (filter_subset_filter _ hML) Subset.rfl)
  apply hnoMAF
  refine ⟨7, c3, N, hc3, hN_match, hN_disjB, fun v => ?_, ?_⟩
  · have := hM_le v; have := hrem_le6 v; omega
  · let TM := Finset.univ.filter fun v : Fin 13 =>
      7 + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13
    have hTM_sub : TM ⊆ Finset.univ.filter fun v : Fin 13 => rem N v = 6 := fun v hv => by
      have h13 := (mem_filter.mp hv).2; have := hM_le v; have := hrem_le6 v
      exact mem_filter.mpr ⟨mem_univ v, by omega⟩
    exact star_acyclic _ (fun e he => (mem_filter.mp (mem_sdiff.mp he).1).2) TM s fun e he heTM =>
      hstar_L e (sdiff_subset_sdiff (filter_subset_filter _ hML) Subset.rfl he) (heTM.trans hTM_sub)

lemma hall1_matching {m : ℕ} (hm : 0 < m) (G : Finset (Fin 13)) (free : Fin 13 → Finset (Fin m)) (cap : Fin m → ℕ)
    (hhall : ∀ C : Finset (Fin m), (G.filter fun v => free v ⊆ C).card ≤ ∑ c ∈ C, cap c) :
    ∃ f : Fin 13 → Fin m, (∀ v ∈ G, f v ∈ free v) ∧ ∀ c : Fin m, (G.filter fun v => f v = c).card ≤ cap c := by
  let t : ↑G → Finset (Σ c : Fin m, Fin (cap c)) := fun v => (free v.1).sigma fun c => univ
  have hall_t : ∀ U : Finset ↑G, U.card ≤ (U.biUnion t).card := by
    intro U
    let C : Finset (Fin m) := U.biUnion fun v => free v.1
    have hbi_eq : U.biUnion t = C.sigma fun c => univ := by
      ext ⟨c, k⟩
      simp only [mem_biUnion, mem_sigma, mem_univ, and_true, t, C]
    rw [hbi_eq, card_sigma]
    simp_rw [card_univ, Fintype.card_fin]
    have hsub : U.image Subtype.val ⊆ G.filter fun v => free v ⊆ C := by
      intro v hv
      obtain ⟨u, huU, rfl⟩ := mem_image.mp hv
      exact mem_filter.mpr ⟨u.2, fun c hc => mem_biUnion.mpr ⟨u, huU, hc⟩⟩
    calc U.card = (U.image Subtype.val).card := (card_image_of_injective U Subtype.val_injective).symm
      _ ≤ (G.filter fun v => free v ⊆ C).card := card_le_card hsub
      _ ≤ ∑ c ∈ C, cap c := hhall C
  obtain ⟨g, hginj, hgmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hall_t
  let f : Fin 13 → Fin m := fun v => if hv : v ∈ G then (g ⟨v, hv⟩).1 else ⟨0, hm⟩
  refine ⟨f, fun v hv => ?_, fun c => ?_⟩
  · simp only [f, dif_pos hv]
    exact (mem_sigma.mp (hgmem ⟨v, hv⟩)).1
  · let F := G.filter fun v => f v = c
    by_cases hcap0 : cap c = 0
    · have hemp : F = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro u huF
        have huG : u ∈ G := (mem_filter.mp huF).1
        have huc : (g ⟨u, huG⟩).1 = c := by
          have := (mem_filter.mp huF).2; simp only [f, dif_pos huG] at this; exact this
        have hlt := (g ⟨u, huG⟩).2.2
        have h0 : cap (g ⟨u, huG⟩).1 = 0 := huc ▸ hcap0
        omega
      change F.card ≤ cap c; rw [hemp, card_empty]; exact Nat.zero_le _
    · have hcap_pos : 0 < cap c := Nat.pos_of_ne_zero hcap0
      let idx : Fin 13 → Fin (cap c) := fun v =>
        if h : v ∈ F then
          have hvG : v ∈ G := (mem_filter.mp h).1
          have hfc : (g ⟨v, hvG⟩).1 = c := by
            have := (mem_filter.mp h).2; simp only [f, dif_pos hvG] at this; exact this
          hfc ▸ (g ⟨v, hvG⟩).2
        else ⟨0, hcap_pos⟩
      have hinj : Set.InjOn idx F := by
        intro a ha b hb hab
        have haF : a ∈ F := mem_coe.mp ha
        have hbF : b ∈ F := mem_coe.mp hb
        have haG : a ∈ G := (mem_filter.mp haF).1
        have hbG : b ∈ G := (mem_filter.mp hbF).1
        have hac : (g ⟨a, haG⟩).1 = c := by have := (mem_filter.mp haF).2; simp only [f, dif_pos haG] at this; exact this
        have hbc : (g ⟨b, hbG⟩).1 = c := by have := (mem_filter.mp hbF).2; simp only [f, dif_pos hbG] at this; exact this
        have hval : (idx a).val = (idx b).val := congrArg Fin.val hab
        dsimp only [idx] at hval; rw [dif_pos haF, dif_pos hbF] at hval
        have hcast_val : ∀ {c1 c2 : Fin m} (h : c1 = c2) (x : Fin (cap c1)), (h ▸ x).val = x.val := by
          intro c1 c2 h x; subst h; rfl
        rw [hcast_val, hcast_val] at hval
        have hgeq : g ⟨a, haG⟩ = g ⟨b, hbG⟩ := by
          cases hga : g ⟨a, haG⟩ with
          | mk ca ka =>
            cases hgb : g ⟨b, hbG⟩ with
            | mk cb kb =>
              simp only [hga] at hac
              simp only [hgb] at hbc
              rw [hga, hgb] at hval
              subst hac; subst hbc
              exact congrArg (Sigma.mk cb) (Fin.ext hval)
        exact congrArg Subtype.val (hginj hgeq)
      have hle := card_le_card_of_injOn idx (fun _ _ => mem_univ _) hinj
      rwa [card_univ, Fintype.card_fin] at hle

lemma hall1_4_of_bounds (G : Finset (Fin 13)) (free : Fin 13 → Finset (Fin 4)) (cap : Fin 4 → ℕ)
    (hfree2 : ∀ v ∈ G, 2 ≤ (free v).card)
    (hpair4 : ∀ x y : Fin 4, x ≠ y → (G.filter fun v => x ∉ free v ∧ y ∉ free v).card ≤ 4)
    (su : Fin 4 → ℕ)
    (hsu : ∀ x : Fin 4, (G.filter fun v => x ∉ free v).card ≤ su x)
    (htot : G.card ≤ cap 0 + cap 1 + cap 2 + cap 3)
    (h3 : ∀ x : Fin 4, su x ≤ (cap 0 + cap 1 + cap 2 + cap 3) - cap x)
    (h2 : ∀ x y : Fin 4, x.1 < y.1 → min 4 (su x) ≤ (cap 0 + cap 1 + cap 2 + cap 3) - cap x - cap y) :
    ∀ C : Finset (Fin 4), (G.filter fun v => free v ⊆ C).card ≤ ∑ c ∈ C, cap c := by
  intro C
  have hsum4 : ∑ c : Fin 4, cap c = cap 0 + cap 1 + cap 2 + cap 3 := by
    rw [Fin.sum_univ_four]
  have hcompl : (∑ c ∈ C, cap c) + (∑ c ∈ univ \ C, cap c) = cap 0 + cap 1 + cap 2 + cap 3 := by
    rw [← sum_union (disjoint_sdiff), union_sdiff_of_subset (subset_univ C), hsum4]
  by_cases hC0 : C.card ≤ 1
  · have hemp : G.filter (fun v => free v ⊆ C) = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro v hv
      have h2v := hfree2 v (mem_filter.mp hv).1
      have hle := card_le_card (mem_filter.mp hv).2; omega
    rw [hemp, card_empty]; exact Nat.zero_le _
  · by_cases hC4 : C.card = 4
    · have hCu : C = univ := eq_univ_of_card C (by rw [Fintype.card_fin]; exact hC4)
      rw [hCu, hsum4]; exact (card_le_card (filter_subset _ G)).trans htot
    · by_cases hC3 : C.card = 3
      · have hcomp1 : (univ \ C).card = 1 := by
          rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]; omega
        obtain ⟨x, hx⟩ := card_eq_one.mp hcomp1
        have hxnot : x ∉ C := (mem_sdiff.mp (hx.symm ▸ mem_singleton_self x)).2
        have hsub : G.filter (fun v => free v ⊆ C) ⊆ G.filter fun v => x ∉ free v := fun v hv =>
          mem_filter.mpr ⟨(mem_filter.mp hv).1, fun hxv => hxnot ((mem_filter.mp hv).2 hxv)⟩
        have hsum_c : ∑ c ∈ univ \ C, cap c = cap x := by rw [hx, sum_singleton]
        have h1 := (card_le_card hsub).trans (hsu x)
        have h2' := h3 x
        omega
      · have hC2 : C.card = 2 := by
          have : C.card ≤ 4 := (card_le_card (subset_univ C)).trans (by rw [card_univ, Fintype.card_fin])
          omega
        have hcomp2 : (univ \ C).card = 2 := by
          rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]; omega
        obtain ⟨a, b, hab, hcompeq⟩ := card_eq_two.mp hcomp2
        have hsum_c : ∑ c ∈ univ \ C, cap c = cap a + cap b := by rw [hcompeq, sum_pair hab]
        have hanot : a ∉ C := (mem_sdiff.mp (hcompeq.symm ▸ mem_insert_self a {b})).2
        have hbnot : b ∉ C := (mem_sdiff.mp (hcompeq.symm ▸ mem_insert_of_mem (mem_singleton_self b))).2
        have hsub : G.filter (fun v => free v ⊆ C) ⊆ G.filter fun v => a ∉ free v ∧ b ∉ free v := fun v hv =>
          mem_filter.mpr ⟨(mem_filter.mp hv).1,
            fun ha => hanot ((mem_filter.mp hv).2 ha), fun hb => hbnot ((mem_filter.mp hv).2 hb)⟩
        have hsub_a : G.filter (fun v => a ∉ free v ∧ b ∉ free v) ⊆ G.filter fun v => a ∉ free v :=
          fun v hv => mem_filter.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.1⟩
        have hsub_b : G.filter (fun v => a ∉ free v ∧ b ∉ free v) ⊆ G.filter fun v => b ∉ free v :=
          fun v hv => mem_filter.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.2⟩
        have hle4 := (card_le_card hsub).trans (hpair4 a b hab)
        have hlea := (card_le_card (hsub.trans hsub_a)).trans (hsu a)
        have hleb := (card_le_card (hsub.trans hsub_b)).trans (hsu b)
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
        · have h2' := h2 a b hlt; omega
        · have h2' := h2 b a hgt; omega

lemma sum_deficit_n4_one (L : Finset (Finset (Fin 13)))
    (b₁ : Finset (Fin 13)) (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (hΔ : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 4) :
    ∑ v : Fin 13, (4 - ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card) =
      48 - 3 * ((L.filter fun b => 3 ≤ b.card).erase b₁).card := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let T := L3.erase b₁
  have hb₁3 : b₁ ∈ L3 := mem_filter.mpr ⟨hb₁L, by omega⟩
  have hsum_deg : ∑ v : Fin 13, (L3.filter fun b => v ∈ b).card = 4 + 3 * T.card := by
    have h1 : ∑ v : Fin 13, (L3.filter fun b => v ∈ b).card = ∑ b ∈ L3, b.card := by
      simp_rw [card_filter]; rw [sum_comm]
      refine sum_congr rfl fun b _ => ?_; rw [← card_filter, filter_mem_eq_inter, univ_inter]
    rw [h1, ← add_sum_erase L3 (fun b => b.card) hb₁3, hb₁4]
    have hT3 : ∑ b ∈ T, b.card = ∑ _b ∈ T, 3 := sum_congr rfl fun b hb => by
      obtain ⟨hne, hbL3⟩ := mem_erase.mp hb; obtain ⟨hbL, h3⟩ := mem_filter.mp hbL3
      have hle := hb3 b hbL hne; omega
    rw [hT3, sum_const, smul_eq_mul, mul_comm]
  have h52 : ∑ v : Fin 13, (4 - (L3.filter fun b => v ∈ b).card) +
      ∑ v : Fin 13, (L3.filter fun b => v ∈ b).card = 52 := by
    rw [← sum_add_distrib]
    have h4 : ∀ v : Fin 13, (4 - (L3.filter fun b => v ∈ b).card) +
        (L3.filter fun b => v ∈ b).card = 4 := fun v => Nat.sub_add_cancel (hΔ v)
    simp_rw [h4, sum_const, card_univ, Fintype.card_fin]; decide
  change ∑ v : Fin 13, (4 - (L3.filter fun b => v ∈ b).card) = 48 - 3 * T.card
  omega

lemma b1_deficit_ge (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (b₁ : Finset (Fin 13)) (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hΔ : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 4)
    (hT12 : ((L.filter fun b => 3 ≤ b.card).erase b₁).card ≤ 12) :
    let L3 := L.filter fun b => 3 ≤ b.card
    let T := L3.erase b₁
    (T.filter fun A => Disjoint b₁ A).card + (12 - T.card) ≤
      ∑ v ∈ b₁, (4 - (L3.filter fun b => v ∈ b).card) := by
  intro L3 T
  have hT12' : T.card ≤ 12 := hT12
  have hb₁3 : b₁ ∈ L3 := mem_filter.mpr ⟨hb₁L, by omega⟩
  have hsum_T : ∑ v ∈ b₁, (T.filter fun A => v ∈ A).card ≤ (T.filter fun A => ¬ Disjoint b₁ A).card := by
    have h1 : ∑ v ∈ b₁, (T.filter fun A => v ∈ A).card = ∑ A ∈ T, (b₁ ∩ A).card := by
      simp_rw [card_filter]; rw [sum_comm]
      refine sum_congr rfl fun A _ => ?_; rw [← card_filter, filter_mem_eq_inter]
    rw [h1]
    calc ∑ A ∈ T, (b₁ ∩ A).card
        = ∑ A ∈ T.filter (fun A => ¬ Disjoint b₁ A), (b₁ ∩ A).card := by
            symm; refine sum_subset (filter_subset _ T) fun A hAT hnot => ?_
            have hdj : Disjoint b₁ A := by
              by_contra h; exact hnot (mem_filter.mpr ⟨hAT, h⟩)
            rw [Finset.disjoint_iff_inter_eq_empty.mp hdj, card_empty]
      _ ≤ ∑ _A ∈ T.filter (fun A => ¬ Disjoint b₁ A), 1 := by
            refine sum_le_sum fun A hA => ?_
            obtain ⟨hne, hAL3⟩ := mem_erase.mp (mem_filter.mp hA).1
            exact hlin b₁ hb₁L A (mem_filter.mp hAL3).1 hne.symm
      _ = (T.filter fun A => ¬ Disjoint b₁ A).card := by rw [sum_const, smul_eq_mul, mul_one]
  have hpart : (T.filter fun A => Disjoint b₁ A).card + (T.filter fun A => ¬ Disjoint b₁ A).card = T.card :=
    card_filter_add_card_filter_not _
  have hdeg_b1 : ∀ v ∈ b₁, (4 - (L3.filter fun b => v ∈ b).card) + (T.filter fun A => v ∈ A).card = 3 := by
    intro v hvb
    have h1 : (L3.filter fun b => v ∈ b).card = (T.filter fun A => v ∈ A).card + 1 := by
      have heq : T.filter (fun A => v ∈ A) = (L3.filter fun b => v ∈ b).erase b₁ := by
        ext A; simp only [T, mem_filter, mem_erase]; tauto
      rw [heq, card_erase_of_mem (mem_filter.mpr ⟨hb₁3, hvb⟩)]
      have hpos : 1 ≤ (L3.filter fun b => v ∈ b).card := card_pos.mpr ⟨b₁, mem_filter.mpr ⟨hb₁3, hvb⟩⟩
      omega
    have h4 : (L3.filter fun b => v ∈ b).card ≤ 4 := hΔ v
    omega
  have h12 : (∑ v ∈ b₁, (4 - (L3.filter fun b => v ∈ b).card)) +
      (∑ v ∈ b₁, (T.filter fun A => v ∈ A).card) = 12 := by
    rw [← sum_add_distrib, sum_congr rfl hdeg_b1, sum_const, hb₁4]; decide
  omega

lemma hall1_4_of_bounds_ex (G : Finset (Fin 13)) (free : Fin 13 → Finset (Fin 4)) (cap : Fin 4 → ℕ)
    (hfree2 : ∀ v ∈ G, 2 ≤ (free v).card)
    (su : Fin 4 → ℕ) (hsu : ∀ x : Fin 4, (G.filter fun v => x ∉ free v).card ≤ su x)
    (pub : Fin 4 → Fin 4 → ℕ)
    (hpub : ∀ x y : Fin 4, x.1 < y.1 → (G.filter fun v => x ∉ free v ∧ y ∉ free v).card ≤ pub x y)
    (htot : G.card ≤ cap 0 + cap 1 + cap 2 + cap 3)
    (h3 : ∀ x : Fin 4, su x ≤ (cap 0 + cap 1 + cap 2 + cap 3) - cap x)
    (h2 : ∀ x y : Fin 4, x.1 < y.1 → pub x y ≤ (cap 0 + cap 1 + cap 2 + cap 3) - cap x - cap y) :
    ∀ C : Finset (Fin 4), (G.filter fun v => free v ⊆ C).card ≤ ∑ c ∈ C, cap c := by
  intro C
  have hsum4 : ∑ c : Fin 4, cap c = cap 0 + cap 1 + cap 2 + cap 3 := by rw [Fin.sum_univ_four]
  have hcompl : (∑ c ∈ C, cap c) + (∑ c ∈ univ \ C, cap c) = cap 0 + cap 1 + cap 2 + cap 3 := by
    rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ C), hsum4]
  by_cases hC0 : C.card ≤ 1
  · have hemp : G.filter (fun v => free v ⊆ C) = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro v hv
      have h2v := hfree2 v (mem_filter.mp hv).1
      have hle := card_le_card (mem_filter.mp hv).2; omega
    rw [hemp, card_empty]; exact Nat.zero_le _
  · by_cases hC4 : C.card = 4
    · have hCu : C = univ := eq_univ_of_card C (by rw [Fintype.card_fin]; exact hC4)
      rw [hCu, hsum4]; exact (card_le_card (filter_subset _ G)).trans htot
    · by_cases hC3 : C.card = 3
      · have hcomp1 : (univ \ C).card = 1 := by
          rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]; omega
        obtain ⟨x, hx⟩ := card_eq_one.mp hcomp1
        have hxnot : x ∉ C := (mem_sdiff.mp (hx.symm ▸ mem_singleton_self x)).2
        have hsub : G.filter (fun v => free v ⊆ C) ⊆ G.filter fun v => x ∉ free v := fun v hv =>
          mem_filter.mpr ⟨(mem_filter.mp hv).1, fun hxv => hxnot ((mem_filter.mp hv).2 hxv)⟩
        have hsum_c : ∑ c ∈ univ \ C, cap c = cap x := by rw [hx, sum_singleton]
        have h1 := (card_le_card hsub).trans (hsu x)
        have h2' := h3 x; omega
      · have hC2 : C.card = 2 := by
          have : C.card ≤ 4 := (card_le_card (subset_univ C)).trans (by rw [card_univ, Fintype.card_fin])
          omega
        have hcomp2 : (univ \ C).card = 2 := by
          rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]; omega
        obtain ⟨a, b, hab, hcompeq⟩ := card_eq_two.mp hcomp2
        have hsum_c : ∑ c ∈ univ \ C, cap c = cap a + cap b := by rw [hcompeq, sum_pair hab]
        have hanot : a ∉ C := (mem_sdiff.mp (hcompeq.symm ▸ mem_insert_self a {b})).2
        have hbnot : b ∉ C := (mem_sdiff.mp (hcompeq.symm ▸ mem_insert_of_mem (mem_singleton_self b))).2
        have hsub : G.filter (fun v => free v ⊆ C) ⊆ G.filter fun v => a ∉ free v ∧ b ∉ free v := fun v hv =>
          mem_filter.mpr ⟨(mem_filter.mp hv).1,
            fun ha => hanot ((mem_filter.mp hv).2 ha), fun hb => hbnot ((mem_filter.mp hv).2 hb)⟩
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
        · have h1 := (card_le_card hsub).trans (hpub a b hlt)
          have h2' := h2 a b hlt; omega
        · have hsub' : G.filter (fun v => free v ⊆ C) ⊆ G.filter fun v => b ∉ free v ∧ a ∉ free v := fun v hv => by
            have := hsub hv; exact mem_filter.mpr ⟨(mem_filter.mp this).1, (mem_filter.mp this).2.2, (mem_filter.mp this).2.1⟩
          have h1 := (card_le_card hsub').trans (hpub b a hgt)
          have h2' := h2 b a hgt; omega

lemma build_precover_of_margin_counts (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (b₁ : Finset (Fin 13)) (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    {k m : ℕ} (S : Fin k → Finset (Fin 13))
    (cols : Fin m → Fin k) (hcols_inj : Function.Injective cols)
    (need : Fin 13 → ℕ)
    (A : Fin m → Finset (Fin 13))
    (hA_free : ∀ t : Fin m, ∀ v ∈ A t, v ∉ S (cols t))
    (hneed : ∀ v : Fin 13, need v ≤ (Finset.univ.filter fun t : Fin m => v ∈ A t).card)
    (margin : Fin m → Fin 13 → ℕ)
    (hmargin : ∀ t : Fin m, ∀ v ∈ A t,
      margin t v + (need v - 1 - (Finset.univ.filter fun t' : Fin m => t.1 < t'.1 ∧ v ∈ A t').card) +
        (S (cols t)).card + 2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card +
        (if v ∈ b₁ then 1 else 0) ≤ 12)
    (hcnt : ∀ t : Fin m, ∀ b : ℕ, ((A t).filter fun v => margin t v ≤ b).card ≤ b) :
    ∃ N0 : Fin k → Finset (Finset (Fin 13)),
      (∀ c, N0 c ⊆ L.filter fun e => e.card = 2) ∧
      (∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ c, ∀ e ∈ N0 c, Disjoint e (S c)) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂)) ∧
      (∀ c, (∀ t : Fin m, cols t ≠ c) → N0 c = ∅) ∧
      (∀ v : Fin 13, need v ≤
        ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N0).card) := by
  have hstair : ∀ t : Fin m, ∃ (r : ℕ) (f : Fin r → Fin 13),
      Function.Injective f ∧ A t = Finset.univ.image f ∧
      ∀ i : Fin r,
        (i.1 + 1) + min
          (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ f i ∉ S (cols t')).card
          (need (f i) - 1 - (Finset.univ.filter fun t' : Fin m => t.1 < t'.1 ∧ f i ∈ A t').card) ≤
          ((L.filter fun e => e.card = 2 ∧ f i ∈ e).filter fun e => Disjoint e (S (cols t))).card := by
    intro t
    obtain ⟨r, f, hfinj, hfimg, hfi⟩ := exists_staircase_enum (A t) (margin t) (hcnt t)
    refine ⟨r, f, hfinj, hfimg, fun i => ?_⟩
    have hvA : f i ∈ A t := hfimg ▸ mem_image_of_mem f (mem_univ i)
    have hvfree : f i ∉ S (cols t) := hA_free t (f i) hvA
    have hav := avail_lb_hit_n4_one L hsize hlin hcov b₁ hb₁L hb₁4 hb3 (S (cols t)) (f i) hvfree
    have hmg := hmargin t (f i) hvA
    have hle := hfi i
    have hmin : min
        (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ f i ∉ S (cols t')).card
        (need (f i) - 1 - (Finset.univ.filter fun t' : Fin m => t.1 < t'.1 ∧ f i ∈ A t').card) ≤
        need (f i) - 1 - (Finset.univ.filter fun t' : Fin m => t.1 < t'.1 ∧ f i ∈ A t').card :=
      Nat.min_le_right _ _
    omega
  have hstair' : ∀ t : Fin m, ∃ (r : ℕ) (f : Fin r → Fin 13),
      Function.Injective f ∧ A t = Finset.univ.image f ∧
      ∀ i : Fin r,
        (i.1 + 1) + min
          (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ f i ∉ (S ∘ cols) t').card
          (need (f i) - 1 - (Finset.univ.filter fun t' : Fin m => t.1 < t'.1 ∧ f i ∈ A t').card) ≤
          ((L.filter fun e => e.card = 2 ∧ f i ∈ e).filter fun e => Disjoint e ((S ∘ cols) t)).card := hstair
  obtain ⟨M, hsub, hmatch, hdisjS, hpdisj, hcovM⟩ :=
    build_precover_dynamic_future L (S ∘ cols) id Function.injective_id need A hneed hstair'
  let N0 : Fin k → Finset (Finset (Fin 13)) := fun c =>
    if h : ∃ t : Fin m, cols t = c then M h.choose else ∅
  have hN0_eq : ∀ t : Fin m, N0 (cols t) = M t := fun t => by
    have hex : ∃ t' : Fin m, cols t' = cols t := ⟨t, rfl⟩
    simp only [N0, dif_pos hex]
    exact congrArg M (hcols_inj hex.choose_spec)
  have hbi_eq : Finset.univ.biUnion N0 = Finset.univ.biUnion M := by
    ext e; simp only [mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨c, hc⟩; dsimp only [N0] at hc; split_ifs at hc with hex
      · exact ⟨hex.choose, hc⟩
      · exact absurd hc (notMem_empty e)
    · rintro ⟨t, ht⟩; exact ⟨cols t, by rw [hN0_eq t]; exact ht⟩
  refine ⟨N0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c; dsimp only [N0]; split_ifs with hex
    · exact hsub hex.choose
    · exact empty_subset _
  · intro c e₁ h1 e₂ h2 hne; dsimp only [N0] at h1 h2; split_ifs at h1 h2 with hex
    · exact hmatch hex.choose e₁ h1 e₂ h2 hne
    · exact absurd h1 (notMem_empty e₁)
  · intro c e he; dsimp only [N0] at he; split_ifs at he with hex
    · rw [← hex.choose_spec]; exact hdisjS hex.choose e he
    · exact absurd he (notMem_empty e)
  · intro c₁ c₂ hne; dsimp only [N0]; split_ifs with h1 h2
    · exact hpdisj h1.choose h2.choose (fun heq => hne (by rw [← h1.choose_spec, ← h2.choose_spec, heq]))
    · exact disjoint_empty_right _
    · exact disjoint_empty_left _
    · exact disjoint_empty_left _
  · intro c hnone; dsimp only [N0]; rw [dif_neg]; rintro ⟨t, ht⟩; exact hnone t ht
  · intro v; rw [hbi_eq]; exact hcovM v

def pow2 (t : ℕ) : ℕ :=
  match t with
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | 4 => 16
  | 5 => 32
  | _ => 64

def bitOn (x t : ℕ) : Bool := (x / pow2 t) % 2 == 1

def popcnt (m x : ℕ) : ℕ := (List.range m).countP fun t => bitOn x t

def futcnt (m t x : ℕ) : ℕ := (List.range m).countP fun q => decide (t < q) && bitOn x q
end E19H3Proof
end

section
open Finset
open scoped Classical
open E19H3Bal6Engine E19H3Proof 
namespace E19H3SmallCases

lemma sum_deficit_H3 (L : Finset (Finset (Fin 13)))
    (hL3 : (L.filter fun b => 3 ≤ b.card).card = 11)
    (b₁ : Finset (Fin 13)) (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (hd4 : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 4) :
    ∑ v : Fin 13, (4 - ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card) = 18 := by
  have h := sum_deficit_n4_one L b₁ hb₁L hb₁4 hb3 hd4
  have hTcard : ((L.filter fun b => 3 ≤ b.card).erase b₁).card = 10 := by
    rw [card_erase_of_mem (mem_filter.mpr ⟨hb₁L, by omega⟩), hL3]
  omega
end E19H3SmallCases
end

section
namespace E19H3Case2ATables
def forceB (x : Nat) (k : Nat → Bool) : Bool := match x with | 0 => k 0 | n + 1 => k (n + 1)
def forceN (x : Nat) (k : Nat → Nat) : Nat := match x with | 0 => k 0 | n + 1 => k (n + 1)
def b4 (x t : Nat) : Bool :=
  match t with
  | 0 => Nat.beq (Nat.mod x 2) 1
  | 1 => Nat.beq (Nat.mod (Nat.div x 2) 2) 1
  | 2 => Nat.beq (Nat.mod (Nat.div x 4) 2) 1
  | _ => Nat.beq (Nat.mod (Nat.div x 8) 2) 1
def pop4 (m : Nat) : Nat :=
  (if b4 m 0 then 1 else 0) + (if b4 m 1 then 1 else 0) + (if b4 m 2 then 1 else 0) + (if b4 m 3 then 1 else 0)
def fut4 (t m : Nat) : Nat :=
  match t with
  | 0 => (if b4 m 1 then 1 else 0) + (if b4 m 2 then 1 else 0) + (if b4 m 3 then 1 else 0)
  | 1 => (if b4 m 2 then 1 else 0) + (if b4 m 3 then 1 else 0)
  | 2 => if b4 m 3 then 1 else 0
  | _ => 0
def addMg (mg acc : Nat) : Nat :=
  match mg with
  | 0 => 16777216
  | 1 => acc + 1
  | 2 => acc + 16
  | 3 => acc + 256
  | 4 => acc + 4096
  | 5 => acc + 65536
  | _ => acc + 1048576
def capOfAcc (acc : Nat) : Nat :=
  if Nat.ble 16777216 acc then 9
  else
    forceN (Nat.mod acc 16) fun c1 =>
    if Nat.ble 2 c1 then 9 else
    forceN (c1 + Nat.mod (Nat.div acc 16) 16) fun s2 =>
    if Nat.ble 3 s2 then 9 else
    forceN (s2 + Nat.mod (Nat.div acc 256) 16) fun s3 =>
    if Nat.ble 4 s3 then 9 else
    forceN (s3 + Nat.mod (Nat.div acc 4096) 16) fun s4 =>
    if Nat.ble 5 s4 then 9 else
    forceN (s4 + Nat.mod (Nat.div acc 65536) 16) fun s5 =>
    if Nat.ble 6 s5 then 9 else
    forceN (s5 + Nat.div acc 1048576) fun s6 =>
    if Nat.ble 7 s6 then 9 else
    min 2 (min (2 - s2) (min (3 - s3) (min (4 - s4) (min (5 - s5) (6 - s6)))))

def vertsOk (w : Nat) : List (Nat × Nat × Nat) → Bool
  | [] => true
  | (_, nd, fb) :: rest =>
    forceB (Nat.mod w 16) fun m =>
    Nat.beq (pop4 m) nd && (if Nat.ble 4 fb then true else !(b4 m fb)) && vertsOk (Nat.div w 16) rest
def colAcc (t w acc : Nat) : List (Nat × Nat × Nat) → Nat
  | [] => acc
  | (f45, _, _) :: rest =>
    forceN (Nat.mod w 16) fun m =>
    let acc' := if b4 m t then addMg (1 + f45 + fut4 t m) acc else acc
    colAcc t (Nat.div w 16) acc' rest
def hall2A (c0 c1 c2 c3 kl1 bt0 bt1 bt2 bt3 sumS sl : Nat) (s2eq4 : Bool) : Bool :=
  let tot := c0 + c1 + c2 + c3
  if !(Nat.ble kl1 tot) then false
  else if Nat.beq kl1 0 then true
  else
    let m2 := min 2 sl
    let a3 := 4 + m2 - bt3
    let a2 := min (4 + m2 - bt2) a3
    let a1 := min (4 + m2 - bt1) a2
    let a0 := min (4 + m2 - bt0) a1
    let su3 := min kl1 (min (4 + sl - bt3) (min a3 sumS))
    let su2 := min kl1 (min (Nat.div (8 + sl - (bt2 + bt3)) 2) (min a2 (Nat.div sumS 2)))
    let su1 := min kl1 (min (Nat.div (12 + sl - (bt1 + bt2 + bt3)) 3) (min a1 (Nat.div sumS 3)))
    let su0 := min kl1 (min (Nat.div (16 + sl - (bt0 + bt1 + bt2 + bt3)) 4) (min a0 (Nat.div sumS 4)))
    if s2eq4 then
      if !(Nat.ble 4 kl1 && Nat.ble 4 su2 && Nat.ble 8 sumS && Nat.ble (bt2 + bt3) sl) then true
      else
        let s0 := min su0 (Nat.div (sumS - 8) 2)
        let s1 := min su1 (sumS - 8)
        let p_other := kl1 - 4
        Nat.ble s0 (tot - c0) && Nat.ble s1 (tot - c1) && Nat.ble su2 (tot - c2) && Nat.ble su3 (tot - c3) &&
        Nat.ble (min 4 (min s0 p_other)) (tot - c0 - c1) &&
        Nat.ble (min 4 (min s0 p_other)) (tot - c0 - c2) &&
        Nat.ble (min 4 (min s0 p_other)) (tot - c0 - c3) &&
        Nat.ble (min 4 (min s1 p_other)) (tot - c1 - c2) &&
        Nat.ble (min 4 (min s1 p_other)) (tot - c1 - c3) &&
        Nat.ble (min 4 su2) (tot - c2 - c3)
    else
      let s0 := min su0 3; let s1 := min su1 3; let s2 := min su2 3
      Nat.ble s0 (tot - c0) && Nat.ble s1 (tot - c1) && Nat.ble s2 (tot - c2) && Nat.ble su3 (tot - c3) &&
      Nat.ble (min 4 s0) (tot - c0 - c1) && Nat.ble (min 4 s0) (tot - c0 - c2) && Nat.ble (min 4 s0) (tot - c0 - c3) &&
      Nat.ble (min 4 s1) (tot - c1 - c2) && Nat.ble (min 4 s1) (tot - c1 - c3) && Nat.ble (min 4 s2) (tot - c2 - c3)
def checkOneW (verts : List (Nat × Nat × Nat)) (kl1 bt0 bt1 bt2 bt3 sumS sl w : Nat) (chk0 chk1 : Bool) : Bool :=
  if !(vertsOk w verts) then false
  else
    forceB (capOfAcc (colAcc 0 w 0 verts)) fun c0 =>
    if Nat.ble 3 c0 then false else
    forceB (capOfAcc (colAcc 1 w 0 verts)) fun c1 =>
    if Nat.ble 3 c1 then false else
    forceB (capOfAcc (colAcc 2 w 0 verts)) fun c2 =>
    if Nat.ble 3 c2 then false else
    forceB (capOfAcc (colAcc 3 w 0 verts)) fun c3 =>
    if Nat.ble 3 c3 then false else
    (!chk0 || hall2A c0 c1 c2 c3 kl1 bt0 bt1 bt2 bt3 sumS sl false) &&
    (!chk1 || hall2A c0 c1 c2 c3 kl1 bt0 bt1 bt2 bt3 sumS sl true)
def repV (v : Nat × Nat × Nat) : Nat → List (Nat × Nat × Nat)
  | 0 => []
  | n + 1 => v :: repV v n
def mkVerts2A (sm hd0 km b0 b1 b2 b3 hvs kb1 kb2 : Nat) : List (Nat × Nat × Nat) :=
  repV (2, 4, 4) hd0 ++ repV (1, 3, 4) km ++
  repV (2, 2, 0) b0 ++ repV (2, 2, 1) b1 ++ repV (2, 2, 2) b2 ++ repV (2, 2, 3) b3 ++
  (if Nat.beq sm 2 then [(2, 1, 4)] else []) ++
  repV (0, 2, 4) hvs ++
  (if Nat.ble 4 kb1 then [] else [(0, 2, kb1)]) ++
  (if Nat.ble 4 kb2 then [] else [(0, 2, kb2)])
def bestIn45Step (sm nh km hvs kov kl1 odLb maxOd m4 : Nat) (acc : Nat × Nat) : Nat × Nat :=
  if !(Nat.ble m4 km && Nat.ble (km - m4) 2) then acc
  else
    let m5 := km - m4
    let slRaw := 16 - odLb
    let sz4Ub := 2 + min 1 slRaw
    if !(Nat.ble (m4 + hvs + kov) sz4Ub && Nat.ble (m5 + hvs) sz4Ub) then acc
    else
      let sA5 := if Nat.ble 1 sm then 1 else 0
      let a45 := if Nat.ble 1 kov then 4 - (nh - m5 + sA5) else 0
      if !(Nat.ble (m4 + hvs + kov + a45) sz4Ub) then acc
      else
        let d2c5 := (m4 + kov + a45) - m5
        let in45 := a45 + d2c5
        if !(Nat.ble in45 kl1) then acc
        else
          let minKl0 :=
            if Nat.beq kov 0 then
              let sSl := if Nat.beq sm 0 then 0 else if Nat.beq sm 1 then 1 else 2
              let maxIn := (sz4Ub - hvs - m4) + (2 + min 1 slRaw - hvs - m5)
              if Nat.ble (maxIn + 1) kl1 then
                let lowLb := 9 - (2 * nh - km + sSl)
                if Nat.ble (kl1 + 1) lowLb then Nat.div (lowLb - kl1 + 1) 2 else 0
              else 0
            else 0
          if !(Nat.ble (odLb + 2 * minKl0) maxOd) then acc
          else
            let sl := 16 - (odLb + 2 * minKl0)
            (min acc.1 in45, max acc.2 (sl + 1))
def bestIn45 (sm nh km hvs kov kl1 odLb maxOd : Nat) : Nat × Nat :=
  bestIn45Step sm nh km hvs kov kl1 odLb maxOd 2
    (bestIn45Step sm nh km hvs kov kl1 odLb maxOd 1
      (bestIn45Step sm nh km hvs kov kl1 odLb maxOd 0 (99, 0)))
def check2AProf (sm hd0 km b0 b1 b2 b3 hvs kov kb1 kb2 kl1 sumS sl wRaw : Nat) : Bool :=
  let bt0 := b0 + (if Nat.beq kb1 0 then 1 else 0) + (if Nat.beq kb2 0 then 1 else 0)
  let bt1 := b1 + (if Nat.beq kb1 1 then 1 else 0) + (if Nat.beq kb2 1 then 1 else 0)
  let bt2 := b2 + (if Nat.beq kb1 2 then 1 else 0) + (if Nat.beq kb2 2 then 1 else 0)
  let bt3 := b3 + (if Nat.beq kb1 3 then 1 else 0) + (if Nat.beq kb2 3 then 1 else 0)
  let dOut := 4 * hd0 + 3 * (km + b0 + b1 + b2 + b3)
  let isSpec := Nat.beq sm 1 && Nat.beq dOut 0 && Nat.beq hvs 1 && Nat.beq kov 0 && Nat.beq kl1 6 && Nat.beq sl 0
  let verts := mkVerts2A sm hd0 km b0 b1 b2 b3 hvs kb1 kb2
  if Nat.ble 16777216 wRaw then
    forceB (Nat.mod wRaw 16777216) fun w0 =>
    forceB (Nat.div wRaw 16777216) fun w1 =>
    checkOneW verts kl1 bt0 bt1 bt2 bt3 sumS sl w0 (!isSpec) false &&
    checkOneW verts kl1 bt0 bt1 bt2 bt3 sumS sl w1 false true
  else
    checkOneW verts kl1 bt0 bt1 bt2 bt3 sumS sl wRaw (!isSpec) true
def walkFrom (lo : Nat) (cnt : Nat) (f : Nat → List Nat → Option (List Nat)) (ws : List Nat) : Option (List Nat) :=
  match cnt with
  | 0 => some ws
  | c + 1 => match f lo ws with | none => none | some ws' => walkFrom (lo + 1) c f ws'
def walkKb (sm hd0 km b0 b1 b2 b3 hvs kov kl1 sumS sl : Nat) (ws : List Nat) : Option (List Nat) :=
  let checkKb (kb1 kb2 : Nat) (ws : List Nat) : Option (List Nat) :=
    let bt0 := b0 + (if Nat.beq kb1 0 then 1 else 0) + (if Nat.beq kb2 0 then 1 else 0)
    let bt1 := b1 + (if Nat.beq kb1 1 then 1 else 0) + (if Nat.beq kb2 1 then 1 else 0)
    let bt2 := b2 + (if Nat.beq kb1 2 then 1 else 0) + (if Nat.beq kb2 2 then 1 else 0)
    let bt3 := b3 + (if Nat.beq kb1 3 then 1 else 0) + (if Nat.beq kb2 3 then 1 else 0)
    if !(Nat.ble ((bt0 - 4) + (bt1 - 4) + (bt2 - 4) + (bt3 - 4)) sl) then some ws
    else match ws with
      | [] => none
      | w :: rest => if check2AProf sm hd0 km b0 b1 b2 b3 hvs kov kb1 kb2 kl1 sumS sl w then some rest else none
  if Nat.beq kov 0 then checkKb 4 4 ws
  else if Nat.beq kov 1 then walkFrom 0 4 (fun c => checkKb c 4) ws
  else walkFrom 0 4 (fun c1 => walkFrom c1 (4 - c1) (fun c2 => checkKb c1 c2)) ws
def keepProfile (sm km nh : Nat) : Bool := Nat.beq nh 4 && Nat.beq sm 1 && Nat.beq km 0

def walk2A (ws : List Nat) : Option (List Nat) :=
  walkFrom 0 3 (fun sm =>
    let maxOd := if Nat.beq sm 2 then 15 else 16
    walkFrom 0 2 (fun hd0 =>
      walkFrom 0 4 (fun km ws =>
        if !(Nat.ble (4 * hd0 + 3 * km) maxOd) then some ws
        else
          let maxKh := Nat.div (maxOd - 4 * hd0 - 3 * km) 3
          walkFrom 0 (maxKh + 1) (fun b0 =>
            walkFrom 0 (maxKh - b0 + 1) (fun b1 =>
              walkFrom 0 (maxKh - b0 - b1 + 1) (fun b2 =>
                walkFrom 0 (maxKh - b0 - b1 - b2 + 1) (fun b3 =>
                  let nh := hd0 + km + b0 + b1 + b2 + b3
                  let dOut := 4 * hd0 + 3 * (km + b0 + b1 + b2 + b3)
                  fun ws =>
                  if !keepProfile sm km nh then some ws else
                  (walkFrom 0 2 (fun hvs =>
                    walkFrom 0 (3 - hvs) (fun kov ws =>
                      let kl2 := hvs + kov
                      if !(Nat.ble (dOut + 2 * kl2) maxOd) then some ws
                      else
                        let maxKl1 := Nat.div (maxOd - dOut - 2 * kl2) 2
                        walkFrom 0 (maxKl1 + 1) (fun kl1 ws =>
                          let odLb := dOut + 2 * kl2 + 2 * kl1
                          let (in45, slP1) := bestIn45 sm nh km hvs kov kl1 odLb maxOd
                          if Nat.beq in45 99 then some ws
                          else walkKb sm hd0 km b0 b1 b2 b3 hvs kov kl1 (2 * kl1 - in45) (slP1 - 1) ws
                        ) ws
                    )
                  )) ws
                )
              )
            )
          ) ws
      )
    )
  ) ws
def wit2A_0 : List Nat := [
  21299,25395,21299,807731,807731,615219,807731,807731,21299,25395,25395,807731,807731,615219,353075,807731,
  811827,21299,25395,25907,807731,807731,615219,353075,807731,811827,21299,25395,25395,807731,807731,615219,
  353075,807731,811827,37683,41779,37683,824115,824115,369459,824115,824115,13109,21301,21301,799541,799541,
  676661,414517,799541,807733,13109,21301,25397,799541,799541,676661,222005,799541,807733,13109,21301,25397,
  799541,799541,676661,222005,799541,807733,13109,37685,37685,799541,799541,693045,430901,799541,824117,13141,
  13141,25429,668501,799573,668501,222037,406357,799573,13141,13141,25429,668501,799573,668501,222037,406357,
  799573,13141,13141,37717,668501,799573,668501,430933,406357,799573,13653,13653,14677,669013,801109,669013,
  407893,669013,669013,13653,13653,42325,669013,632149,669013,238933,669013,669013,38229,38229,38229,693589,
  693589,247125,693589,693589,13110,13110,13110,799542,340790,602934,340790,340790,799542,13110,13110,21302,
  799542,340790,602934,340790,340790,799542,13110,13110,21302,799542,340790,602934,340790,340790,799542,13110,
  13110,13110,799542,340790,602934,340790,340790,799542,13142,13142,13142,406358,340822,209750,209750,209750,
  340822,13142,13142,13142,406358,340822,209750,209750,209750,340822,13142,13142,13142,406358,340822,209750,
  209750,209750,340822,13654,13654,13654,669014,603478,210262,210262,210262,210262,13654,13654,13654,669014,
  603478,210262,210262,210262,210262,38230,38230,38230,693590,628054,234838,234838,234838,234838,13158,13158,
  13158,799590,340838,602982,340838,340838,340838,13158,13158,13158,799590,340838,602982,340838,340838,340838,
  13158,13158,13158,799590,340838,602982,340838,340838,340838,13670,13670,13670,669030,603494,210278,210278]
def wit2A_1 : List Nat := [
  210278,210278,13670,13670,13670,669030,603494,210278,210278,210278,210278,38246,38246,38246,693606,628070,
  234854,234854,234854,234854,13926,13926,14950,801382,603750,603750,342630,603750,603750,13926,13926,38502,
  693862,603750,603750,235110,603750,603750,38502,38502,38502,693862,628326,235110,235110,235110,235110,42598,
  42598,42598,632422,632422,247398,632422,632422,13119,13119,340799,13119,13119,340799,13119,13119,340799,
  13119,13119,340799,13151,13151,209759,13151,13151,209759,13151,13151,209759,13663,13663,210271,13663,
  13663,210271,21855,21855,218463,13167,13167,209775,13167,13167,209775,13167,13167,209775,13679,13679,
  210287,13679,13679,210287,21871,21871,218479,13935,13935,210543,13935,13935,210543,22127,22127,218735,
  26223,26223,222831]
def wit2AList : List Nat := wit2A_0 ++ wit2A_1
def walk2AOk (ws : List Nat) : Bool := match walk2A ws with | some [] => true | _ => false
set_option maxHeartbeats 1600000 in
theorem walk2A_ok : walk2AOk wit2AList = true := by decide +kernel
end E19H3Case2ATables
end

section
open Finset
open scoped Classical
open E19H3Bal6Engine E19H3Proof E19H3Case2ATables
namespace E19H3Case2A
lemma walkFrom_sound (lo cnt : ℕ) (f : ℕ → List ℕ → Option (List ℕ)) (ws rem : List ℕ)
    (h : walkFrom lo cnt f ws = some rem) (x : ℕ) (hlo : lo ≤ x) (hhi : x < lo + cnt) :
    ∃ ws₁ ws₂, f x ws₁ = some ws₂ := by
  induction cnt generalizing lo ws with
  | zero => omega
  | succ c ih =>
    unfold walkFrom at h
    cases hf : f lo ws with
    | none => rw [hf] at h; cases h
    | some ws' =>
      rw [hf] at h
      by_cases hx : lo = x
      · subst hx; exact ⟨ws, ws', hf⟩
      · exact ih (lo + 1) ws' h (by omega) (by omega)
lemma b4_eq_bitOn (x t : ℕ) (ht : t < 4) : b4 x t = bitOn x t := by
  interval_cases t <;> unfold b4 bitOn pow2 <;> apply Bool.eq_iff_iff.mpr <;> simp [Nat.beq_eq] <;> rfl
lemma pop4_eq_popcnt (m : ℕ) : pop4 m = popcnt 4 m := by
  simp only [pop4, popcnt, List.range_succ, List.range_zero, List.countP_append,
    List.countP_cons, List.countP_nil, b4_eq_bitOn _ 0 (by omega), b4_eq_bitOn _ 1 (by omega),
    b4_eq_bitOn _ 2 (by omega), b4_eq_bitOn _ 3 (by omega)]
  cases bitOn m 0 <;> cases bitOn m 1 <;> cases bitOn m 2 <;> cases bitOn m 3 <;> rfl
lemma fut4_eq_futcnt (t m : ℕ) (ht : t < 4) : fut4 t m = futcnt 4 t m := by
  interval_cases t <;>
    simp only [fut4, futcnt, List.range_succ, List.range_zero, List.countP_append,
      List.countP_cons, List.countP_nil, b4_eq_bitOn _ 1 (by omega),
      b4_eq_bitOn _ 2 (by omega), b4_eq_bitOn _ 3 (by omega)] <;>
    (try cases bitOn m 0) <;> (try cases bitOn m 1) <;> (try cases bitOn m 2) <;> (try cases bitOn m 3) <;> rfl
lemma forceB_eq (x : ℕ) (k : ℕ → Bool) : forceB x k = k x := by
  cases x <;> rfl
lemma forceN_eq (x : ℕ) (k : ℕ → ℕ) : forceN x k = k x := by
  cases x <;> rfl

lemma vertsOk_sound {r : ℕ} (vf : Fin r → ℕ × ℕ × ℕ) (w : ℕ)
    (h : vertsOk w (List.ofFn vf) = true) :
    let assign : Fin r → ℕ := fun i => (w / 16 ^ i.1) % 16
    (∀ i : Fin r, popcnt 4 (assign i) = (vf i).2.1) ∧
    (∀ i : Fin r, (vf i).2.2 < 4 → bitOn (assign i) (vf i).2.2 = false) := by
  induction r generalizing w with
  | zero => exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ r ih =>
    rw [List.ofFn_succ, vertsOk, forceB_eq] at h
    simp only [Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨⟨hpop0, hfb0⟩, hrest⟩ := h
    have hih := ih (fun i : Fin r => vf i.succ) (w / 16) hrest
    refine ⟨fun i => ?_, fun i hlt => ?_⟩
    · cases i using Fin.cases with
      | zero =>
        simp only [Fin.val_zero, pow_zero, Nat.div_one]
        rw [← pop4_eq_popcnt]; exact hpop0
      | succ j =>
        have hdiv : w / 16 ^ j.succ.1 = (w / 16) / 16 ^ j.1 := by
          rw [Fin.val_succ, pow_succ', Nat.div_div_eq_div_mul]
        simpa only [hdiv] using hih.1 j
    · cases i using Fin.cases with
      | zero =>
        simp only [Fin.val_zero, pow_zero, Nat.div_one]
        have hnb : Nat.ble 4 (vf 0).2.2 = false := by
          cases hq : Nat.ble 4 (vf 0).2.2; rfl; exact absurd (Nat.ble_eq.mp hq) (by omega)
        rw [if_neg (by simp [hnb])] at hfb0
        rw [← b4_eq_bitOn _ _ hlt]
        have hfb0' : b4 (w % 16) (vf 0).2.2 = false := by
          have : (!b4 (w % 16) (vf 0).2.2) = true := hfb0
          simpa using this
        exact hfb0'
      | succ j =>
        have hdiv : w / 16 ^ j.succ.1 = (w / 16) / 16 ^ j.1 := by
          rw [Fin.val_succ, pow_succ', Nat.div_div_eq_div_mul]
        simpa only [hdiv] using hih.2 j hlt

lemma colAcc_eq_sum {r : ℕ} (t : ℕ) (vf : Fin r → ℕ × ℕ × ℕ) (w acc : ℕ) :
    colAcc t w acc (List.ofFn vf) = acc +
      ∑ i : Fin r,
        let m := (w / 16 ^ i.1) % 16
        if b4 m t then
          match 1 + (vf i).1 + fut4 t m with
          | 0 => 16777216
          | 1 => 1
          | 2 => 16
          | 3 => 256
          | 4 => 4096
          | 5 => 65536
          | _ => 1048576
        else 0 := by
  induction r generalizing w acc with
  | zero => simp [colAcc]
  | succ r ih =>
    rw [List.ofFn_succ, colAcc, forceN_eq, Fin.sum_univ_succ]
    dsimp only
    change colAcc t (w / 16) (if b4 (w % 16) t then addMg (1 + (vf 0).1 + fut4 t (w % 16)) acc else acc)
      (List.ofFn fun i : Fin r => vf i.succ) = _
    have hstep := ih (fun i : Fin r => vf i.succ) (w / 16)
      (if b4 (w % 16) t then addMg (1 + (vf 0).1 + fut4 t (w % 16)) acc else acc)
    rw [hstep]
    have hadd0 : (if b4 (w % 16) t then addMg (1 + (vf 0).1 + fut4 t (w % 16)) acc else acc) =
        acc + (if b4 (w % 16) t then
          match 1 + (vf 0).1 + fut4 t (w % 16) with
          | 0 => 16777216 | 1 => 1 | 2 => 16 | 3 => 256 | 4 => 4096 | 5 => 65536 | _ => 1048576
        else 0) := by
      split_ifs with hb
      · cases hmg : 1 + (vf 0).1 + fut4 t (w % 16) with
        | zero => omega
        | succ k =>
          rcases k with _ | _ | _ | _ | _ | k <;> simp [addMg]
      · simp
    rw [hadd0, add_assoc]
    congr 1; simp only [Fin.val_zero, pow_zero, Nat.div_one]
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    have hdiv : w / 16 ^ j.succ.1 = (w / 16) / 16 ^ j.1 := by
      rw [Fin.val_succ, pow_succ', Nat.div_div_eq_div_mul]
    simp only [hdiv]
lemma pack6_digits (c1 c2 c3 c4 c5 c6 : ℕ)
    (h1 : c1 < 16) (h2 : c2 < 16) (h3 : c3 < 16) (h4 : c4 < 16) (h5 : c5 < 16) (h6 : c6 < 16) :
    let acc := c1 + 16 * c2 + 256 * c3 + 4096 * c4 + 65536 * c5 + 1048576 * c6
    acc < 16777216 ∧
    acc % 16 = c1 ∧
    (acc / 16) % 16 = c2 ∧
    (acc / 256) % 16 = c3 ∧
    (acc / 4096) % 16 = c4 ∧
    (acc / 65536) % 16 = c5 ∧
    acc / 1048576 = c6 := by
  dsimp only
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : c1 + 16 * c2 + 256 * c3 + 4096 * c4 + 65536 * c5 + 1048576 * c6 =
        c1 + 16 * (c2 + 16 * c3 + 256 * c4 + 4096 * c5 + 65536 * c6) := by ring
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
  · have : c1 + 16 * c2 + 256 * c3 + 4096 * c4 + 65536 * c5 + 1048576 * c6 =
        c1 + 16 * (c2 + 16 * (c3 + 16 * c4 + 256 * c5 + 4096 * c6)) := by ring
    rw [this, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h1, zero_add,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
  · have : c1 + 16 * c2 + 256 * c3 + 4096 * c4 + 65536 * c5 + 1048576 * c6 =
        (c1 + 16 * c2) + 256 * (c3 + 16 * (c4 + 16 * c5 + 256 * c6)) := by ring
    rw [this, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h3]
  · have : c1 + 16 * c2 + 256 * c3 + 4096 * c4 + 65536 * c5 + 1048576 * c6 =
        (c1 + 16 * c2 + 256 * c3) + 4096 * (c4 + 16 * (c5 + 16 * c6)) := by ring
    rw [this, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h4]
  · have : c1 + 16 * c2 + 256 * c3 + 4096 * c4 + 65536 * c5 + 1048576 * c6 =
        (c1 + 16 * c2 + 256 * c3 + 4096 * c4) + 65536 * (c5 + 16 * c6) := by ring
    rw [this, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h5]
  · have : c1 + 16 * c2 + 256 * c3 + 4096 * c4 + 65536 * c5 + 1048576 * c6 =
        (c1 + 16 * c2 + 256 * c3 + 4096 * c4 + 65536 * c5) + 1048576 * c6 := by ring
    rw [this, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
lemma capOfAcc_pack6 (c1 c2 c3 c4 c5 c6 : ℕ)
    (h1 : c1 < 16) (h2 : c2 < 16) (h3 : c3 < 16) (h4 : c4 < 16) (h5 : c5 < 16) (h6 : c6 < 16)
    (hcap : capOfAcc (c1 + 16 * c2 + 256 * c3 + 4096 * c4 + 65536 * c5 + 1048576 * c6) ≤ 2) :
    let cap := capOfAcc (c1 + 16 * c2 + 256 * c3 + 4096 * c4 + 65536 * c5 + 1048576 * c6)
    c1 ≤ 1 ∧ c1 + c2 + cap ≤ 2 ∧ c1 + c2 + c3 + cap ≤ 3 ∧
    c1 + c2 + c3 + c4 + cap ≤ 4 ∧ c1 + c2 + c3 + c4 + c5 + cap ≤ 5 ∧
    c1 + c2 + c3 + c4 + c5 + c6 + cap ≤ 6 := by
  obtain ⟨hlt, hm1, hm2, hm3, hm4, hm5, hm6⟩ := pack6_digits c1 c2 c3 c4 c5 c6 h1 h2 h3 h4 h5 h6
  set acc := c1 + 16 * c2 + 256 * c3 + 4096 * c4 + 65536 * c5 + 1048576 * c6
  have hstep0 : capOfAcc acc =
      if Nat.ble 2 c1 then 9 else
      if Nat.ble 3 (c1 + c2) then 9 else
      if Nat.ble 4 (c1 + c2 + c3) then 9 else
      if Nat.ble 5 (c1 + c2 + c3 + c4) then 9 else
      if Nat.ble 6 (c1 + c2 + c3 + c4 + c5) then 9 else
      if Nat.ble 7 (c1 + c2 + c3 + c4 + c5 + c6) then 9 else
      min 2 (min (2 - (c1 + c2)) (min (3 - (c1 + c2 + c3))
        (min (4 - (c1 + c2 + c3 + c4)) (min (5 - (c1 + c2 + c3 + c4 + c5)) (6 - (c1 + c2 + c3 + c4 + c5 + c6)))))) := by
    unfold capOfAcc
    have hb0 : Nat.ble 16777216 acc = false := by
      cases hq : Nat.ble 16777216 acc; rfl; exact absurd (Nat.ble_eq.mp hq) (by omega)
    rw [hb0]
    change (if false = true then 9 else
      forceN (acc % 16) fun a1 =>
      if Nat.ble 2 a1 then 9 else
      forceN (a1 + (acc / 16) % 16) fun s2 =>
      if Nat.ble 3 s2 then 9 else
      forceN (s2 + (acc / 256) % 16) fun s3 =>
      if Nat.ble 4 s3 then 9 else
      forceN (s3 + (acc / 4096) % 16) fun s4 =>
      if Nat.ble 5 s4 then 9 else
      forceN (s4 + (acc / 65536) % 16) fun s5 =>
      if Nat.ble 6 s5 then 9 else
      forceN (s5 + acc / 1048576) fun s6 =>
      if Nat.ble 7 s6 then 9 else
      min 2 (min (2 - s2) (min (3 - s3) (min (4 - s4) (min (5 - s5) (6 - s6)))))) = _
    simp only [Bool.false_eq_true, ↓reduceIte, forceN_eq, hm1, hm2, hm3, hm4, hm5, hm6]
  rw [hstep0] at hcap ⊢
  by_cases h1' : Nat.ble 2 c1 = true
  · rw [if_pos h1'] at hcap; omega
  rw [if_neg h1'] at hcap ⊢
  have hs1 : c1 ≤ 1 := by
    by_contra h; exact h1' (Nat.ble_eq.mpr (by omega))
  by_cases h2' : Nat.ble 3 (c1 + c2) = true
  · rw [if_pos h2'] at hcap; omega
  rw [if_neg h2'] at hcap ⊢
  have hs2 : c1 + c2 ≤ 2 := by
    by_contra h; exact h2' (Nat.ble_eq.mpr (by omega))
  by_cases h3' : Nat.ble 4 (c1 + c2 + c3) = true
  · rw [if_pos h3'] at hcap; omega
  rw [if_neg h3'] at hcap ⊢
  have hs3 : c1 + c2 + c3 ≤ 3 := by
    by_contra h; exact h3' (Nat.ble_eq.mpr (by omega))
  by_cases h4' : Nat.ble 5 (c1 + c2 + c3 + c4) = true
  · rw [if_pos h4'] at hcap; omega
  rw [if_neg h4'] at hcap ⊢
  have hs4 : c1 + c2 + c3 + c4 ≤ 4 := by
    by_contra h; exact h4' (Nat.ble_eq.mpr (by omega))
  by_cases h5' : Nat.ble 6 (c1 + c2 + c3 + c4 + c5) = true
  · rw [if_pos h5'] at hcap; omega
  rw [if_neg h5'] at hcap ⊢
  have hs5 : c1 + c2 + c3 + c4 + c5 ≤ 5 := by
    by_contra h; exact h5' (Nat.ble_eq.mpr (by omega))
  by_cases h6' : Nat.ble 7 (c1 + c2 + c3 + c4 + c5 + c6) = true
  · rw [if_pos h6'] at hcap; omega
  rw [if_neg h6'] at hcap ⊢
  have hs6 : c1 + c2 + c3 + c4 + c5 + c6 ≤ 6 := by
    by_contra h; exact h6' (Nat.ble_eq.mpr (by omega))
  have hm2' : min 2 (min (2 - (c1 + c2)) (min (3 - (c1 + c2 + c3))
      (min (4 - (c1 + c2 + c3 + c4)) (min (5 - (c1 + c2 + c3 + c4 + c5)) (6 - (c1 + c2 + c3 + c4 + c5 + c6)))))) ≤ 2 - (c1 + c2) :=
    (Nat.min_le_right _ _).trans (Nat.min_le_left _ _)
  have hm3' : min 2 (min (2 - (c1 + c2)) (min (3 - (c1 + c2 + c3))
      (min (4 - (c1 + c2 + c3 + c4)) (min (5 - (c1 + c2 + c3 + c4 + c5)) (6 - (c1 + c2 + c3 + c4 + c5 + c6)))))) ≤ 3 - (c1 + c2 + c3) :=
    (Nat.min_le_right _ _).trans ((Nat.min_le_right _ _).trans (Nat.min_le_left _ _))
  have hm4' : min 2 (min (2 - (c1 + c2)) (min (3 - (c1 + c2 + c3))
      (min (4 - (c1 + c2 + c3 + c4)) (min (5 - (c1 + c2 + c3 + c4 + c5)) (6 - (c1 + c2 + c3 + c4 + c5 + c6)))))) ≤ 4 - (c1 + c2 + c3 + c4) :=
    (Nat.min_le_right _ _).trans ((Nat.min_le_right _ _).trans ((Nat.min_le_right _ _).trans (Nat.min_le_left _ _)))
  have hm5' : min 2 (min (2 - (c1 + c2)) (min (3 - (c1 + c2 + c3))
      (min (4 - (c1 + c2 + c3 + c4)) (min (5 - (c1 + c2 + c3 + c4 + c5)) (6 - (c1 + c2 + c3 + c4 + c5 + c6)))))) ≤ 5 - (c1 + c2 + c3 + c4 + c5) :=
    (Nat.min_le_right _ _).trans ((Nat.min_le_right _ _).trans ((Nat.min_le_right _ _).trans ((Nat.min_le_right _ _).trans (Nat.min_le_left _ _))))
  have hm6' : min 2 (min (2 - (c1 + c2)) (min (3 - (c1 + c2 + c3))
      (min (4 - (c1 + c2 + c3 + c4)) (min (5 - (c1 + c2 + c3 + c4 + c5)) (6 - (c1 + c2 + c3 + c4 + c5 + c6)))))) ≤ 6 - (c1 + c2 + c3 + c4 + c5 + c6) :=
    (Nat.min_le_right _ _).trans ((Nat.min_le_right _ _).trans ((Nat.min_le_right _ _).trans ((Nat.min_le_right _ _).trans (Nat.min_le_right _ _))))
  refine ⟨hs1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.add_comm]; exact Nat.add_le_of_le_sub hs2 hm2'
  · rw [Nat.add_comm]; exact Nat.add_le_of_le_sub hs3 hm3'
  · rw [Nat.add_comm]; exact Nat.add_le_of_le_sub hs4 hm4'
  · rw [Nat.add_comm]; exact Nat.add_le_of_le_sub hs5 hm5'
  · rw [Nat.add_comm]; exact Nat.add_le_of_le_sub hs6 hm6'

lemma capOfAcc_colAcc_sound {r : ℕ} (hr : r ≤ 6) (t : ℕ) (ht : t < 4)
    (vf : Fin r → ℕ × ℕ × ℕ) (w : ℕ)
    (hcap : capOfAcc (colAcc t w 0 (List.ofFn vf)) ≤ 2) :
    let assign : Fin r → ℕ := fun i => (w / 16 ^ i.1) % 16
    let cap := capOfAcc (colAcc t w 0 (List.ofFn vf))
    (Finset.univ.filter fun i : Fin r => bitOn (assign i) t = true ∧ 1 + (vf i).1 + futcnt 4 t (assign i) = 0).card = 0 ∧
    (Finset.univ.filter fun i : Fin r => bitOn (assign i) t = true ∧ 1 + (vf i).1 + futcnt 4 t (assign i) ≤ 1).card ≤ 1 ∧
    ∀ b : ℕ, 2 ≤ b →
      (Finset.univ.filter fun i : Fin r => bitOn (assign i) t = true ∧ 1 + (vf i).1 + futcnt 4 t (assign i) ≤ b).card + cap ≤ b := by
  intro assign cap
  let mg (i : Fin r) : ℕ := 1 + (vf i).1 + futcnt 4 t (assign i)
  have hmg_pos : ∀ i : Fin r, 1 ≤ mg i := fun i => by dsimp [mg]; omega
  let c1 := (Finset.univ.filter fun i : Fin r => bitOn (assign i) t = true ∧ mg i = 1).card
  let c2 := (Finset.univ.filter fun i : Fin r => bitOn (assign i) t = true ∧ mg i = 2).card
  let c3 := (Finset.univ.filter fun i : Fin r => bitOn (assign i) t = true ∧ mg i = 3).card
  let c4 := (Finset.univ.filter fun i : Fin r => bitOn (assign i) t = true ∧ mg i = 4).card
  let c5 := (Finset.univ.filter fun i : Fin r => bitOn (assign i) t = true ∧ mg i = 5).card
  let c6 := (Finset.univ.filter fun i : Fin r => bitOn (assign i) t = true ∧ 6 ≤ mg i).card
  have hc1_lt : c1 < 16 := (card_le_card (subset_univ _)).trans_lt (by rw [card_univ, Fintype.card_fin]; omega)
  have hc2_lt : c2 < 16 := (card_le_card (subset_univ _)).trans_lt (by rw [card_univ, Fintype.card_fin]; omega)
  have hc3_lt : c3 < 16 := (card_le_card (subset_univ _)).trans_lt (by rw [card_univ, Fintype.card_fin]; omega)
  have hc4_lt : c4 < 16 := (card_le_card (subset_univ _)).trans_lt (by rw [card_univ, Fintype.card_fin]; omega)
  have hc5_lt : c5 < 16 := (card_le_card (subset_univ _)).trans_lt (by rw [card_univ, Fintype.card_fin]; omega)
  have hc6_lt : c6 < 16 := (card_le_card (subset_univ _)).trans_lt (by rw [card_univ, Fintype.card_fin]; omega)
  have hacc : colAcc t w 0 (List.ofFn vf) = c1 + 16 * c2 + 256 * c3 + 4096 * c4 + 65536 * c5 + 1048576 * c6 := by
    rw [colAcc_eq_sum, zero_add]
    have hterm : ∀ i : Fin r,
        (if b4 (assign i) t then
          match 1 + (vf i).1 + fut4 t (assign i) with
          | 0 => 16777216 | 1 => 1 | 2 => 16 | 3 => 256 | 4 => 4096 | 5 => 65536 | _ => 1048576
        else 0) =
        (if bitOn (assign i) t = true ∧ mg i = 1 then 1 else 0) +
        (if bitOn (assign i) t = true ∧ mg i = 2 then 16 else 0) +
        (if bitOn (assign i) t = true ∧ mg i = 3 then 256 else 0) +
        (if bitOn (assign i) t = true ∧ mg i = 4 then 4096 else 0) +
        (if bitOn (assign i) t = true ∧ mg i = 5 then 65536 else 0) +
        (if bitOn (assign i) t = true ∧ 6 ≤ mg i then 1048576 else 0) := by
      intro i
      rw [b4_eq_bitOn _ t ht, fut4_eq_futcnt t _ ht]
      change (if bitOn (assign i) t then match mg i with | 0 => 16777216 | 1 => 1 | 2 => 16 | 3 => 256 | 4 => 4096 | 5 => 65536 | _ => 1048576 else 0) = _
      by_cases hb : bitOn (assign i) t = true
      · rw [if_pos hb]
        have hpos := hmg_pos i
        have hcases : mg i = 1 ∨ mg i = 2 ∨ mg i = 3 ∨ mg i = 4 ∨ mg i = 5 ∨ 6 ≤ mg i := by omega
        rcases hcases with h | h | h | h | h | h
        · simp [hb, h]
        · simp [hb, h]
        · simp [hb, h]
        · simp [hb, h]
        · simp [hb, h]
        · obtain ⟨k, hk⟩ : ∃ k, mg i = k + 6 := ⟨mg i - 6, by omega⟩
          have hm : (match k + 6 with | 0 => 16777216 | 1 => 1 | 2 => 16 | 3 => 256 | 4 => 4096 | 5 => 65536 | _ => 1048576) = 1048576 := by
            cases k <;> rfl
          rw [hk, hm]; simp [hb]
      · simp [hb]
    rw [Finset.sum_congr rfl fun i _ => hterm i]
    simp only [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    dsimp only [c1, c2, c3, c4, c5, c6]; ring
  have hcap' : capOfAcc (c1 + 16 * c2 + 256 * c3 + 4096 * c4 + 65536 * c5 + 1048576 * c6) ≤ 2 := by
    rw [← hacc]; exact hcap
  obtain ⟨hs1, hs2, hs3, hs4, hs5, hs6⟩ := capOfAcc_pack6 c1 c2 c3 c4 c5 c6 hc1_lt hc2_lt hc3_lt hc4_lt hc5_lt hc6_lt hcap'
  have hcap_eq : cap = capOfAcc (c1 + 16 * c2 + 256 * c3 + 4096 * c4 + 65536 * c5 + 1048576 * c6) := by
    simp only [cap, hacc]
  rw [← hcap_eq] at hs2 hs3 hs4 hs5 hs6
  have hle_b : ∀ k : ℕ,
      (Finset.univ.filter fun i : Fin r => bitOn (assign i) t = true ∧ mg i ≤ k).card ≤
      match k with
      | 0 => 0
      | 1 => c1
      | 2 => c1 + c2
      | 3 => c1 + c2 + c3
      | 4 => c1 + c2 + c3 + c4
      | 5 => c1 + c2 + c3 + c4 + c5
      | _ => c1 + c2 + c3 + c4 + c5 + c6 := by
    intro k
    dsimp only [c1, c2, c3, c4, c5, c6]
    rcases k with _ | _ | _ | _ | _ | _ | k
    · simp only [Finset.card_filter]; apply Nat.le_zero.mpr; apply Finset.sum_eq_zero; intro i _; have := hmg_pos i; simp; omega
    · simp only [Finset.card_filter]; refine Finset.sum_le_sum fun i _ => ?_; have := hmg_pos i; by_cases hb : bitOn (assign i) t = true <;> simp [hb] <;> split_ifs <;> omega
    · simp only [Finset.card_filter, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun i _ => ?_; have := hmg_pos i; by_cases hb : bitOn (assign i) t = true <;> simp [hb] <;> split_ifs <;> omega
    · simp only [Finset.card_filter, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun i _ => ?_; have := hmg_pos i; by_cases hb : bitOn (assign i) t = true <;> simp [hb] <;> split_ifs <;> omega
    · simp only [Finset.card_filter, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun i _ => ?_; have := hmg_pos i; by_cases hb : bitOn (assign i) t = true <;> simp [hb] <;> split_ifs <;> omega
    · simp only [Finset.card_filter, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun i _ => ?_; have := hmg_pos i; by_cases hb : bitOn (assign i) t = true <;> simp [hb] <;> split_ifs <;> omega
    · simp only [Finset.card_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have := hmg_pos i
      by_cases hb : bitOn (assign i) t = true
      · have h16 : mg i = 1 ∨ mg i = 2 ∨ mg i = 3 ∨ mg i = 4 ∨ mg i = 5 ∨ 6 ≤ mg i := by omega
        rcases h16 with hm | hm | hm | hm | hm | hm
        · simp [hb, hm]
        · simp [hb, hm]
        · simp [hb, hm]
        · simp [hb, hm]
        · simp [hb, hm]
        · simp [hb, hm]; split_ifs <;> omega
      · simp [hb]
  refine ⟨?_, ?_, ?_⟩
  · have h0 : (Finset.univ.filter fun i : Fin r => bitOn (assign i) t = true ∧ mg i ≤ 0).card ≤ 0 := hle_b 0
    have hsub : (Finset.univ.filter fun i : Fin r => bitOn (assign i) t = true ∧ 1 + (vf i).1 + futcnt 4 t (assign i) = 0) ⊆
        (Finset.univ.filter fun i : Fin r => bitOn (assign i) t = true ∧ mg i ≤ 0) :=
      fun i hi => by obtain ⟨_, hb, h0'⟩ := mem_filter.mp hi; exact mem_filter.mpr ⟨mem_univ _, hb, by dsimp [mg]; omega⟩
    exact Nat.eq_zero_of_le_zero ((card_le_card hsub).trans h0)
  · exact (hle_b 1).trans hs1
  · intro b hb2
    by_cases hb6 : b < 6
    · interval_cases b
      · exact (Nat.add_le_add_right (hle_b 2) cap).trans hs2
      · exact (Nat.add_le_add_right (hle_b 3) cap).trans hs3
      · exact (Nat.add_le_add_right (hle_b 4) cap).trans hs4
      · exact (Nat.add_le_add_right (hle_b 5) cap).trans hs5
    · obtain ⟨k, rfl⟩ : ∃ k, b = k + 6 := ⟨b - 6, by omega⟩
      have h6 : (Finset.univ.filter fun i : Fin r => bitOn (assign i) t = true ∧ mg i ≤ k + 6).card ≤
          c1 + c2 + c3 + c4 + c5 + c6 := by
        have h := hle_b (k + 6)
        have hm : (match k + 6 with | 0 => 0 | 1 => c1 | 2 => c1 + c2 | 3 => c1 + c2 + c3 | 4 => c1 + c2 + c3 + c4 | 5 => c1 + c2 + c3 + c4 + c5 | _ => c1 + c2 + c3 + c4 + c5 + c6) =
            c1 + c2 + c3 + c4 + c5 + c6 := by cases k <;> rfl
        rw [hm] at h; exact h
      exact ((Nat.add_le_add_right h6 cap).trans hs6).trans (by omega)
end E19H3Case2A
end

section
open E19H3Case2ATables 
namespace E19H3Case2AExtra

def findZMain (sm nh km hvs kov a4i a5 a0 dOut outDef maxOd : Nat) : Nat → Nat → Nat
  | _, 0 => 99
  | z, k + 1 =>
    let kl1 := a4i + a5 + (a0 - z)
    let odLb := dOut + 2 * (hvs + kov + kl1)
    let (in45, slP1) := bestIn45 sm nh km hvs kov kl1 odLb maxOd
    if !(Nat.beq in45 99) && Nat.ble in45 (a4i + a5) && Nat.ble ((16 - outDef) + 1) slP1 then z
    else findZMain sm nh km hvs kov a4i a5 a0 dOut outDef maxOd (z + 1) k
def phase1MainZ (sm sLoc hd0 m4 m5 nRest hvs a4 a5 a0 : Nat) : Nat :=
  let nh := hd0 + m4 + m5 + nRest
  let dOut := 4 * hd0 + 3 * (nh - hd0)
  let outDef := dOut + 2 * (hvs + a4 + a5 + a0)
  let maxOd := if Nat.beq sm 2 then 15 else 16
  let s5 := if Nat.ble 1 sm && !(Nat.beq sLoc 2) then 1 else 0
  let s4 := if Nat.beq sm 2 || Nat.beq sLoc 2 then 1 else 0
  if !(Nat.ble (nh - m5 + s5) 4) then 99
  else
    let rem5 := 4 - (nh - m5 + s5)
    let s4o := if Nat.beq s4 1 && Nat.beq s5 0 then 1 else 0
    if !(Nat.ble (m5 + s4o) 4 && Nat.ble (nh - m4 + s4) 5) then 99
    else
      let rem4o := min (4 - (m5 + s4o)) (5 - (nh - m4 + s4))
      let a4i := min a4 rem5
      let kov := a4 - a4i
      let rem5l := rem5 - a4i
      if !(Nat.ble a5 rem4o) then 99
      else
        let rem4l := rem4o - a5
        if !(Nat.ble a0 (rem5l + rem4l)) then 99
        else
          let rem4tot := 5 - (nh - m4 + s4) - a5
          let maxZ := min a0 (min rem5l (rem4tot - (a0 - rem5l)))
          findZMain sm nh (m4 + m5) hvs kov a4i a5 a0 dOut outDef maxOd 0 (maxZ + 1)
def scoreLt (a b : Nat × Nat × Nat × Nat × Nat) : Bool :=
  if !(Nat.beq a.1 b.1) then Nat.ble (a.1 + 1) b.1
  else if !(Nat.beq a.2.1 b.2.1) then Nat.ble (a.2.1 + 1) b.2.1
  else if !(Nat.beq a.2.2.1 b.2.2.1) then Nat.ble (a.2.2.1 + 1) b.2.2.1
  else if !(Nat.beq a.2.2.2.1 b.2.2.2.1) then Nat.ble (a.2.2.2.1 + 1) b.2.2.2.1
  else Nat.ble (a.2.2.2.2 + 1) b.2.2.2.2
def evalExtraCand (nh m4 m5 a4 a5 a0 s5e s4e : Nat) :
    Option ((Nat × Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat)) :=
  if !(Nat.ble (nh - m5 + s5e) 4) then none
  else
    let r5 := 4 - (nh - m5 + s5e)
    let s4o := if Nat.beq s4e 1 && Nat.beq s5e 0 then 1 else 0
    if !(Nat.ble (m5 + s4o) 4 && Nat.ble (nh - m4 + s4e) 5) then none
    else
      let r4o := min (4 - (m5 + s4o)) (5 - (nh - m4 + s4e))
      let a4i := min a4 r5; let k4 := a4 - a4i; let r5l := r5 - a4i
      let a5i := min a5 r4o; let k5 := a5 - a5i; let r4l := r4o - a5i
      let a0i := min a0 (r5l + r4l); let k0 := a0 - a0i
      let r4tot := 5 - (nh - m4 + s4e) - a5i
      let z := min a0i (min r5l (r4tot - (a0i - r5l)))
      some ((k0, k5, k4, 2 - (s5e + s4e), a0 - z), (s5e, s4e, k4, k5, k0, z, a4i + a5i + (a0i - z), a4i + a5i))
def pickCand (nh m4 m5 a4 a5 a0 : Nat) : List (Nat × Nat) →
    Option ((Nat × Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat)) →
    Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat
  | [], some (_, r) => r
  | [], none => (0, 0, 0, 0, 0, 0, 0, 0)
  | (s5e, s4e) :: rest, best =>
    match evalExtraCand nh m4 m5 a4 a5 a0 s5e s4e, best with
    | none, _ => pickCand nh m4 m5 a4 a5 a0 rest best
    | some cur, none => pickCand nh m4 m5 a4 a5 a0 rest (some cur)
    | some cur, some b => pickCand nh m4 m5 a4 a5 a0 rest (if scoreLt cur.1 b.1 then some cur else some b)
def phase1Extra (sm sLoc hd0 m4 m5 nRest _hvs a4 a5 a0 : Nat) : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
  let nh := hd0 + m4 + m5 + nRest
  let cands := if Nat.beq sm 0 then [(0, 0)] else if Nat.beq sm 1 then (if Nat.beq sLoc 2 then [(0, 1), (0, 0)] else [(1, 0), (0, 0)]) else [(1, 0), (0, 1), (0, 0)]
  pickCand nh m4 m5 a4 a5 a0 cands none
def vertsOk2 (w : Nat) : List (Nat × Nat × Nat × Nat) → Bool
  | [] => true
  | (_, nd, fb1, fb2) :: rest =>
    forceB (Nat.mod w 16) fun m =>
    Nat.beq (pop4 m) nd && (if Nat.ble 4 fb1 then true else !(b4 m fb1)) &&
    (if Nat.ble 4 fb2 then true else !(b4 m fb2)) && vertsOk2 (Nat.div w 16) rest
def colAcc2 (t w acc : Nat) : List (Nat × Nat × Nat × Nat) → Nat
  | [] => acc
  | (f45, _, _, _) :: rest =>
    forceN (Nat.mod w 16) fun m =>
    let acc' := if b4 m t then addMg (1 + f45 + fut4 t m) acc else acc
    colAcc2 t (Nat.div w 16) acc' rest
def checkOneW2 (verts : List (Nat × Nat × Nat × Nat)) (kl1 bt0 bt1 bt2 bt3 sumS sl w : Nat) (chk0 chk1 : Bool) : Bool :=
  if !(vertsOk2 w verts) then false
  else
    forceB (capOfAcc (colAcc2 0 w 0 verts)) fun c0 =>
    if Nat.ble 3 c0 then false else
    forceB (capOfAcc (colAcc2 1 w 0 verts)) fun c1 =>
    if Nat.ble 3 c1 then false else
    forceB (capOfAcc (colAcc2 2 w 0 verts)) fun c2 =>
    if Nat.ble 3 c2 then false else
    forceB (capOfAcc (colAcc2 3 w 0 verts)) fun c3 =>
    if Nat.ble 3 c3 then false else
    (!chk0 || hall2A c0 c1 c2 c3 kl1 bt0 bt1 bt2 bt3 sumS sl false) &&
    (!chk1 || hall2A c0 c1 c2 c3 kl1 bt0 bt1 bt2 bt3 sumS sl true)
def repV2 (v : Nat × Nat × Nat × Nat) : Nat → List (Nat × Nat × Nat × Nat)
  | 0 => []
  | n + 1 => v :: repV2 v n
def mkVertsExtra (hd0 km b0 b1 b2 b3 sf45 snd sfb hvs ov1 ov2 : Nat) : List (Nat × Nat × Nat × Nat) :=
  repV2 (2, 4, 4, 4) hd0 ++ repV2 (1, 3, 4, 4) km ++
  repV2 (2, 2, 0, 4) b0 ++ repV2 (2, 2, 1, 4) b1 ++ repV2 (2, 2, 2, 4) b2 ++ repV2 (2, 2, 3, 4) b3 ++
  (if Nat.ble 1 snd then [(sf45, snd, sfb, 4)] else []) ++
  repV2 (0, 2, 4, 4) hvs ++
  (if Nat.ble 4 ov1 then [] else [(0, 2, ov1, ov2)])
def checkExtraProf (hd0 km b0 b1 b2 b3 sf45 snd sfb hvs ov1 ov2 kl1 sumS sl wRaw : Nat) : Bool :=
  let bt0 := b0 + (if Nat.beq ov1 0 then 1 else 0) + (if Nat.beq ov2 0 then 1 else 0)
  let bt1 := b1 + (if Nat.beq ov1 1 then 1 else 0) + (if Nat.beq ov2 1 then 1 else 0)
  let bt2 := b2 + (if Nat.beq ov1 2 then 1 else 0) + (if Nat.beq ov2 2 then 1 else 0)
  let bt3 := b3 + (if Nat.beq ov1 3 then 1 else 0) + (if Nat.beq ov2 3 then 1 else 0)
  let verts := mkVertsExtra hd0 km b0 b1 b2 b3 sf45 snd sfb hvs ov1 ov2
  if Nat.ble 16777216 wRaw then
    forceB (Nat.mod wRaw 16777216) fun w0 =>
    forceB (Nat.div wRaw 16777216) fun w1 =>
    checkOneW2 verts kl1 bt0 bt1 bt2 bt3 sumS sl w0 true false &&
    checkOneW2 verts kl1 bt0 bt1 bt2 bt3 sumS sl w1 false true
  else
    checkOneW2 verts kl1 bt0 bt1 bt2 bt3 sumS sl wRaw true true
def walkExtraOv (hd0 km b0 b1 b2 b3 sf45 snd sfb hvs k45 k0 kl1 sumS sl : Nat) (ws : List Nat) : Option (List Nat) :=
  let step (ov1 ov2 : Nat) (ws : List Nat) : Option (List Nat) :=
    let bt0 := b0 + (if Nat.beq ov1 0 then 1 else 0) + (if Nat.beq ov2 0 then 1 else 0)
    let bt1 := b1 + (if Nat.beq ov1 1 then 1 else 0) + (if Nat.beq ov2 1 then 1 else 0)
    let bt2 := b2 + (if Nat.beq ov1 2 then 1 else 0) + (if Nat.beq ov2 2 then 1 else 0)
    let bt3 := b3 + (if Nat.beq ov1 3 then 1 else 0) + (if Nat.beq ov2 3 then 1 else 0)
    if !(Nat.ble ((bt0 - 4) + (bt1 - 4) + (bt2 - 4) + (bt3 - 4)) sl) then some ws
    else match ws with
      | [] => none
      | w :: rest => if checkExtraProf hd0 km b0 b1 b2 b3 sf45 snd sfb hvs ov1 ov2 kl1 sumS sl w then some rest else none
  if Nat.beq k45 1 then walkFrom 0 4 (fun c => step c 4) ws
  else if Nat.beq k0 1 then walkFrom 0 4 (fun c1 => walkFrom (c1 + 1) (3 - c1) (fun c2 => step c1 c2)) ws
  else step 4 4 ws
def walk2AExtra (ws : List Nat) : Option (List Nat) :=
  walkFrom 0 3 (fun sm =>
    let maxOd := if Nat.beq sm 2 then 15 else 16
    let slocCnt := if Nat.beq sm 1 then 3 else 1
    walkFrom 0 slocCnt (fun sLoc =>
      walkFrom 0 2 (fun hd0 =>
        walkFrom 0 3 (fun m4 =>
          walkFrom 0 3 (fun m5 ws =>
            if Nat.beq m4 2 && Nat.beq m5 2 then some ws
            else
              walkFrom 0 5 (fun nRest ws =>
                let nh := hd0 + m4 + m5 + nRest
                let dOut := 4 * hd0 + 3 * (nh - hd0)
                if !keepProfile sm (m4 + m5) nh then some ws
                else if Nat.ble 5 nh || !(Nat.ble dOut maxOd) then some ws
                else
                  walkFrom 0 2 (fun hvs =>
                    walkFrom 0 4 (fun a4 =>
                      walkFrom 0 4 (fun a5 ws =>
                        if !(Nat.ble (m4 + a4) (m5 + a5)) then some ws
                        else
                          walkFrom 0 9 (fun a0 ws =>
                            let outDef := dOut + 2 * (hvs + a4 + a5 + a0)
                            if !(Nat.ble outDef maxOd) then some ws
                            else
                              let sz4Ub := 2 + min 1 (16 - outDef)
                              let lim4 := if Nat.beq sLoc 1 then 2 else sz4Ub
                              let lim5 := if Nat.beq sLoc 2 then 2 else sz4Ub
                              if !(Nat.ble (m4 + hvs + a4) lim4 && Nat.ble (m5 + hvs + a5) lim5) then some ws
                              else if Nat.ble (phase1MainZ sm sLoc hd0 m4 m5 nRest hvs a4 a5 a0) a0 then some ws
                              else
                                let (s5e, s4e, k4, k5, k0, _, kl1, in45) := phase1Extra sm sLoc hd0 m4 m5 nRest hvs a4 a5 a0
                                let km := m4 + m5; let sl := 16 - outDef; let sumS := 2 * kl1 - in45
                                let sf45 := if Nat.beq sm 2 then s5e + s4e else 0
                                let snd := if Nat.beq sm 0 then 0 else if Nat.beq sm 1 then (if Nat.beq (s5e + s4e) 1 then 0 else 1) else 3 - (s5e + s4e)
                                let sfbCnt := if Nat.beq sm 1 && Nat.beq (s5e + s4e) 0 && Nat.beq sLoc 0 then 4 else 1
                                walkFrom 0 (nRest + 1) (fun b0 =>
                                  walkFrom 0 (nRest - b0 + 1) (fun b1 =>
                                    walkFrom 0 (nRest - b0 - b1 + 1) (fun b2 ws =>
                                      let b3 := nRest - b0 - b1 - b2
                                      if Nat.beq kl1 0 && !(Nat.ble b0 b1 && Nat.ble b1 b2 && Nat.ble b2 b3) then some ws
                                      else
                                        walkFrom 0 sfbCnt (fun sfbI =>
                                          let sfb := if Nat.beq sfbCnt 4 then sfbI else 4
                                          walkExtraOv hd0 km b0 b1 b2 b3 sf45 snd sfb hvs (k4 + k5) k0 kl1 sumS sl
                                        ) ws
                                    )
                                  )
                                ) ws
                          ) ws
                      )
                    )
                  ) ws
              ) ws
          )
        )
      )
    )
  ) ws
def wit2AExtra_0 : List Nat := [
  283443,283443,545587,283443,283443,283443,545587,283443,283443,283443,545587,283443,275253,275253,537397,275253,
  144214,78678,78678,78678,287539,287539,549683,287539,287539,287539,549683,287539,287539,287539,549683,287539,
  287539,287539,549683,287539,303923,303923,566067,303923,283445,283445,545589,283445,283445,283445,545589,283445,
  283445,283445,545589,283445,299829,299829,561973,299829,275285,275285,537429,275285,275285,275285,537429,275285,
  275285,275285,537429,275285,144725,537941,144725,144725,144725,537941,144725,144725,169301,562517,169301,169301,
  275254,275254,537398,275254,275254,275254,537398,275254,275254,275254,537398,275254,275254,275254,537398,275254,
  144214,78678,78678,78678,144214,78678,78678,78678,144214,78678,78678,78678,144726,79190,79190,79190,
  144726,79190,79190,79190,169302,103766,103766,103766,275302,78694,78694,78694,275302,78694,78694,78694,
  275302,78694,78694,78694,144742,79206,79206,79206,144742,79206,79206,79206,169318,103782,103782,103782,
  538214,79462,79462,79462,538214,79462,79462,79462,169574,104038,104038,104038,566886,108134,108134,108134,
  12866355,10769715,9724723,12866355,10769715,9724723,12673843,10577203,9594163,12866355,10769715,9724723,12870451,10773811,6837555,9725235,
  5792563,3433779,12870451,10773811,6837555,9725235,5792563,3433779,12674355,10577235,6837555,9594195,5792563,3695923,12870451,10773811,
  6382899,9725235,5399859,3433779,12870451,10773811,6841651,9725235,5793075,3433875,12870451,10773811,6841651,9725235,5793075,3433875,
  12674355,10577299,6841651,9594259,5793075,3696019,12870451,10773811,6382995,9725235,5399955,3433875,12870451,10770739,6842675,9724723,
  5794099,3434803,12870451,10770739,6842675,9724723,5794099,3434803,12675379,10578227,6842675,9595187,5794099,3696947,12870451,10770739,
  6384019,9724723,5400979,3434803,12886835,6854963,5808947,12690227,6854963,5808947,12690227,6854963,5808947,12690227,6400307,5417267]
def wit2AExtra_1 : List Nat := [
  12739381,10773301,6837045,9724725,5399349,3433269,12673845,10773301,6837045,9724725,5792565,3433269,12673845,10577205,6837045,9594165,
  5399349,3695413,12673845,10773301,6382389,9724725,5399349,3433269,12739381,10773301,6841141,9724725,5792565,3695925,12673845,10773301,
  6841141,9724725,5792565,3695925,12673845,10577205,6841141,9594165,5792565,3695925,12673845,10773301,6382485,9724725,5399445,3433365,
  12739381,10773301,6841141,9724725,5792565,3434805,12673845,10773301,6841141,9724725,5792565,3434805,12673845,10578229,6841141,9595189,
  5792565,3696949,12673845,10773301,6383925,9724725,5400885,3434805,12882741,10785589,6857525,9610037,5808949,3449653,12882741,10785589,
  6857525,9741109,5808949,3449653,12690229,10593077,6857525,9610037,5808949,3711797,12882741,10785589,6400309,9610037,5417269,3449653,
  12858261,10642261,6837141,9593685,5399445,3695445,12858261,10576725,6837141,9724821,5792661,3695445,12735381,10576725,6837141,9593685,
  5399445,3695445,12858261,10576725,6382485,9593685,5399445,3433365,12728661,10642261,6830421,9593685,5388885,3695445,12663381,10576725,
  6830421,9714261,5782101,3695445,12728661,10576725,6830421,9593685,5388885,3695445,12728661,10576725,6371925,9593685,5388885,3422805,
  12751701,10785621,6853461,9610069,5415765,3449685,12690261,10785621,6853461,9741141,5808981,3449685,12751701,10593109,6853461,9610069,
  5415765,3711829,12751701,10785621,6398805,9610069,5415765,3449685,12728661,10762581,6830421,9595221,5389397,3696981,12663893,10762581,
  6830421,9714773,5782613,3696981,12728661,10578261,6830421,9595221,5389397,3696981,12728661,10762581,6372437,9595221,5389397,3423317,
  12728661,10659157,6830421,9610581,5417301,3712341,12691797,10593621,6830421,9742677,5810517,3712341,12728661,10593621,6830421,9610581,
  5417301,3712341,12728661,10593621,6400341,9610581,5417301,3451221,10667349,6854997,3720533,10601813,6854997,3720533,10601813,6854997,
  3720533,10601813,6408533,3459413,12858166,10769206,6837046,9720630,5780278,3429174,12858166,10769206,6378294,9720630,5780278,3429174,
  12669750,10573110,6378294,9590070,5780278,3691318,12858166,10769206,6378294,9720630,5395254,3429174,12858166,10769206,6837046,9720630]
def wit2AExtra_2 : List Nat := [
  5788470,3691830,12858166,10769206,6837046,9720630,5788470,3691830,12669750,10573110,6837046,9590070,5788470,3691830,12858166,10769206,
  6378390,9720630,5395350,3429270,12858166,10769206,6837046,9720630,5788470,3430710,12858166,10769206,6837046,9720630,5788470,3430710,
  12669750,10574134,6837046,9591094,5788470,3692854,12858166,10769206,6379830,9720630,5396790,3430710,12858166,10785590,6853430,9712438,
  5804854,3445558,12858166,10588982,6853430,9712438,5804854,3445558,12686134,10588982,6853430,9605942,5804854,3707702,12858166,10588982,
  6396214,9712438,5413174,3445558,12727126,10761046,6828886,9712470,5780310,3691350,12661590,10761046,6828886,9712470,5780310,3691350,
  12661590,10572630,6828886,9589590,5780310,3691350,12661590,10761046,6378390,9712470,5395350,3429270,12727126,10761046,6828886,9712470,
  5780310,3691350,12661590,10761046,6828886,9712470,5780310,3691350,12661590,10572630,6828886,9589590,5780310,3691350,12661590,10761046,
  6371670,9712470,5388630,3422550,12727126,10761046,6828886,9712470,5780310,3445590,12661590,10761046,6828886,9712470,5780310,3445590,
  12661590,10589014,6828886,9605974,5780310,3707734,12661590,10761046,6394710,9712470,5411670,3445590,12728662,10630486,6437206,9581910,
  5388630,3683670,12663126,10564950,6371670,9714006,5781846,3683670,12663126,10564950,6371670,9581910,5388630,3683670,12663126,10564950,
  6371670,9581910,5388630,3422550,12728662,10630486,6437206,9581910,5388630,3683670,12663126,10564950,6371670,9545046,5781846,3683670,
  12663126,10564950,6371670,9581910,5388630,3683670,12663126,10564950,6371670,9581910,5388630,3253590,12753238,10655062,6461782,9606486,
  5413206,3708246,12687702,10589526,6396246,9553238,5806422,3708246,12687702,10589526,6396246,9606486,5413206,3708246,12687702,10589526,
  6396246,9606486,5413206,3261782,12858278,10769318,6837158,9712486,5780326,3691366,12661606,10572646,6378406,9712486,5780326,3691366,
  12661606,10572646,6378406,9524070,5780326,3691366,12661606,10572646,6378406,9712486,5329830,3429286,12728678,10762598,6830438,9712486,
  5780326,3691366,12661606,10572646,6371686,9712486,5780326,3691366,12661606,10572646,6371686,9524070,5780326,3691366,12661606,10572646]
def wit2AExtra_3 : List Nat := [
  6371686,9712486,5323110,3422566,12751718,10785638,6853478,9712486,5780326,3445606,12661606,10589030,6394726,9712486,5780326,3445606,
  12661606,10589030,6394726,9540454,5780326,3707750,12661606,10589030,6394726,9712486,5346150,3445606,12728678,10762598,6830438,9581926,
  5388646,3683686,12663142,10564966,6371686,9516390,5323110,3683686,12663142,10564966,6371686,9516390,5323110,3683686,12663142,10564966,
  6371686,9516390,5323110,3422566,12728678,10655078,6830438,9581926,5388646,3683686,12663142,10564966,6371686,9516390,5323110,3683686,
  12663142,10564966,6371686,9516390,5323110,3683686,12663142,10564966,6371686,9516390,5323110,3249510,12753254,10655078,6461798,9606502,
  5413222,3708262,12687718,10589542,6396262,9540966,5347686,3249510,12687718,10589542,6396262,9540966,5347686,3249510,12687718,10589542,
  6396262,9540966,5347686,3249510,12729446,10763366,6831206,9714278,5782118,3693158,12663398,10574438,6372454,9714278,5782118,3693158,
  12663398,10574438,6372454,9525862,5782118,3693158,12663398,10574438,6372454,9714278,5323878,3423334,12753510,10787430,6855270,9606758,
  5782118,3708518,12663398,10589798,6396518,9541222,5782118,3708518,12663398,10589798,6396518,9541222,5782118,3708518,12663398,10589798,
  6396518,9541222,5347942,3447398,12753510,10787430,6855270,9606758,5413478,3708518,12687974,10589798,6396518,9541222,5347942,3708518,
  12687974,10589798,6396518,9541222,5347942,3708518,12687974,10589798,6396518,9541222,5347942,3447398,9619046,5810790,3720806,9553510,
  5810790,3720806,9553510,5810790,3720806,9553510,5360230,3459686,283443,283443,545587,283443,283443,283443,545587,283443,
  283443,283443,545587,283443,283443,283443,545587,283443,299827,299827,561971,299827,275253,275253,537397,275253,
  275253,275253,537397,275253,275253,275253,537397,275253,275253,275253,537397,275253,144213,275285,144213,144213,
  144213,275285,144213,144213,144213,275285,144213,144213,144725,537941,144725,144725,144725,537941,144725,144725,
  169301,562517,169301,169301,275254,78646,78646,78646,275254,78646,78646,78646,275254,78646,78646,78646]
def wit2AExtra_4 : List Nat := [
  275254,78646,78646,78646,144214,78678,78678,78678,144214,78678,78678,78678,144214,78678,78678,78678,
  144726,79190,79190,79190,144726,79190,79190,79190,169302,103766,103766,103766,275302,78694,78694,78694,
  275302,78694,78694,78694,275302,78694,78694,78694,144742,79206,79206,79206,144742,79206,79206,79206,
  169318,103782,103782,103782,538214,79462,79462,79462,538214,79462,79462,79462,169574,104038,104038,104038,
  566886,108134,108134,108134,12866355,10769715,9724723,12866355,10769715,9724723,12673843,10577203,9594163,12866355,10769715,9724723,
  12870451,10773811,6837555,9724723,5792563,3433779,12673843,10577203,6837555,9724723,5792563,3433779,12673843,10577203,6837555,9594163,
  5792563,3695923,12673843,10577203,6382899,9724723,5399859,3433779,12870451,10773811,6841651,9724723,5792563,3695923,12673843,10577203,
  6841651,9724723,5792563,3695923,12673843,10577203,6841651,9594163,5792563,3695923,12673843,10577203,6382483,9724723,5399443,3433363,
  12870451,10770739,6838579,9724723,5792563,3434803,12673843,10770739,6838579,9724723,5792563,3434803,12673843,10578227,6838579,9595187,
  5792563,3696947,12673843,10770739,6383923,9724723,5400883,3434803,12886835,6854963,5808947,12690227,6854963,5808947,12690227,6854963,
  5808947,12690227,6400307,5417267,12739381,10773301,6837045,9593653,5399349,3433269,12673845,10576693,6837045,9724725,5792565,3433269,
  12673845,10576693,6837045,9593653,5399349,3695413,12673845,10576693,6382389,9593653,5399349,3433269,12739381,10773301,6841141,9593653,
  5792565,3695413,12673845,10576693,6841141,9724725,5792565,3695413,12673845,10576693,6841141,9593653,5792565,3695413,12673845,10576693,
  6382485,9593653,5399445,3433365,12739381,10773301,6841141,9593653,5792565,3695413,12673845,10576693,6841141,9724725,5792565,3695413,
  12673845,10576693,6841141,9593653,5792565,3695413,12673845,10576693,6383925,9593653,5400885,3434805,12751669,10785589,6853429,9610037,
  5415733,3449653,12882741,10785589,6853429,9741109,5808949,3449653,12751669,10593077,6853429,9610037,5415733,3711797,12751669,10785589]
def wit2AExtra_5 : List Nat := [
  6398773,9610037,5415733,3449653,12727189,10642261,6828949,9593685,5399445,3695445,12858261,10576725,6828949,9724821,5792661,3695445,
  12727189,10576725,6828949,9593685,5399445,3695445,12727189,10576725,6382485,9593685,5399445,3433365,12728661,10642261,6830421,9593685,
  5388885,3695445,12663381,10576725,6830421,9714261,5782101,3695445,12728661,10576725,6830421,9593685,5388885,3695445,12728661,10576725,
  6371925,9593685,5388885,3422805,12751701,10654549,6853461,9610069,5415765,3449685,12690261,10785621,6853461,9741141,5808981,3449685,
  12751701,10654549,6853461,9610069,5415765,3711829,12751701,10654549,6398805,9610069,5415765,3449685,12728661,10631509,6830421,9595221,
  5389397,3696981,12663893,10762581,6830421,9714773,5782613,3696981,12728661,10631509,6830421,9595221,5389397,3696981,12728661,10631509,
  6372437,9595221,5389397,3423317,12728661,10659157,6830421,9610581,5417301,3712341,12691797,10593621,6830421,9742677,5810517,3712341,
  12728661,10593621,6830421,9610581,5417301,3712341,12728661,10593621,6400341,9610581,5417301,3451221,10667349,6854997,3720533,10601813,
  6854997,3720533,10601813,6854997,3720533,10601813,6408533,3459413,12858166,10769206,6837046,9712438,5780278,3429174,12661558,10572598,
  6378294,9712438,5780278,3429174,12661558,10572598,6378294,9589558,5780278,3691318,12661558,10572598,6378294,9712438,5395254,3429174,
  12858166,10769206,6837046,9712438,5780278,3691318,12661558,10572598,6837046,9712438,5780278,3691318,12661558,10572598,6837046,9589558,
  5780278,3691318,12661558,10572598,6370198,9712438,5387158,3421078,12858166,10769206,6837046,9712438,5780278,3691318,12661558,10572598,
  6837046,9712438,5780278,3691318,12661558,10572598,6837046,9589558,5780278,3691318,12661558,10572598,6371638,9712438,5388598,3422518,
  12858166,10785590,6853430,9712438,5780278,3445558,12661558,10588982,6394678,9712438,5780278,3445558,12661558,10588982,6394678,9605942,
  5780278,3707702,12661558,10588982,6394678,9712438,5411638,3445558,12727126,10761046,6828886,9581398,5780310,3683158,12661590,10564438,
  6828886,9712470,5780310,3683158,12661590,10564438,6828886,9581398,5780310,3683158,12661590,10564438,6370198,9581398,5387158,3421078]
def wit2AExtra_6 : List Nat := [
  12727126,10761046,6828886,9581398,5780310,3683158,12661590,10564438,6828886,9712470,5780310,3683158,12661590,10564438,6828886,9581398,
  5780310,3683158,12661590,10564438,6371670,9581398,5388630,3422550,12727126,10761046,6828886,9581398,5780310,3683158,12661590,10564438,
  6828886,9712470,5780310,3683158,12661590,10564438,6828886,9581398,5780310,3683158,12661590,10564438,6394710,9581398,5411670,3445590,
  12728662,10630486,6437206,9581910,5388630,3683670,12663126,10564950,6371670,9714006,5781846,3683670,12663126,10564950,6371670,9581910,
  5388630,3683670,12663126,10564950,6371670,9581910,5388630,3422550,12728662,10630486,6437206,9581910,5388630,3683670,12663126,10564950,
  6371670,9545046,5781846,3683670,12663126,10564950,6371670,9581910,5388630,3683670,12663126,10564950,6371670,9581910,5388630,3253590,
  12753238,10655062,6461782,9606486,5413206,3708246,12687702,10589526,6396246,9553238,5806422,3708246,12687702,10589526,6396246,9606486,
  5413206,3708246,12687702,10589526,6396246,9606486,5413206,3261782,12858278,10769318,6837158,9712486,5780326,3691366,12661606,10572646,
  6378406,9515878,5780326,3691366,12661606,10572646,6378406,9515878,5780326,3691366,12661606,10572646,6378406,9515878,5321638,3232678,
  12728678,10762598,6830438,9712486,5780326,3691366,12661606,10572646,6371686,9515878,5780326,3691366,12661606,10572646,6371686,9515878,
  5780326,3691366,12661606,10572646,6371686,9515878,5323110,3225958,12751718,10785638,6853478,9712486,5780326,3445606,12661606,10589030,
  6394726,9515878,5780326,3248998,12661606,10589030,6394726,9515878,5780326,3248998,12661606,10589030,6394726,9515878,5346150,3248998,
  12728678,10762598,6830438,9581926,5388646,3683686,12663142,10564966,6371686,9516390,5323110,3683686,12663142,10564966,6371686,9516390,
  5323110,3683686,12663142,10564966,6371686,9516390,5323110,3225958,12728678,10655078,6830438,9581926,5388646,3683686,12663142,10564966,
  6371686,9516390,5323110,3683686,12663142,10564966,6371686,9516390,5323110,3683686,12663142,10564966,6371686,9516390,5323110,3249510,
  12753254,10655078,6461798,9606502,5413222,3708262,12687718,10589542,6396262,9540966,5347686,3249510,12687718,10589542,6396262,9540966]
def wit2AExtra_7 : List Nat := [
  5347686,3249510,12687718,10589542,6396262,9540966,5347686,3249510,12729446,10763366,6831206,9714278,5782118,3693158,12663398,10574438,
  6372454,9517670,5782118,3693158,12663398,10574438,6372454,9517670,5782118,3693158,12663398,10574438,6372454,9517670,5323878,3226726,
  12753510,10787430,6855270,9606758,5782118,3708518,12663398,10589798,6396518,9541222,5782118,3708518,12663398,10589798,6396518,9541222,
  5782118,3708518,12663398,10589798,6396518,9541222,5347942,3250790,12753510,10787430,6855270,9606758,5413478,3708518,12687974,10589798,
  6396518,9541222,5347942,3708518,12687974,10589798,6396518,9541222,5347942,3708518,12687974,10589798,6396518,9541222,5347942,3250790,
  9619046,5810790,3720806,9553510,5810790,3720806,9553510,5810790,3720806,9553510,5360230,3263078,12866355,12866355,9724723,12866355,
  12866355,9724723,12673843,12673843,10577203,12866355,12866355,9724723,12870451,9724723,9724723,5792563,12673843,12673843,9724723,5792563,
  12673843,12673843,10577203,5792563,12673843,12673843,9724723,6382899,12870451,9724723,9724723,5792563,12673843,12673843,9724723,5792563,
  12673843,12673843,10577203,5792563,12673843,12673843,9724723,6382483,12870451,9724723,9724723,5792563,12673843,12673843,9724723,5792563,
  12673843,12673843,10578227,5792563,12673843,12673843,9724723,6383923,12886835,9741107,5808947,12690227,12690227,5808947,12690227,12690227,
  5808947,12690227,12690227,6400307,12739381,9593653,9593653,6837045,10576693,12673845,10576693,6837045,10576693,12673845,10576693,6837045,
  10576693,12673845,10576693,6382389,12739381,9593653,9593653,3695413,10576693,12673845,10576693,3695413,10576693,12673845,10576693,3695413,
  10576693,12673845,10576693,6382485,12739381,9593653,9593653,3695413,10576693,12673845,10576693,3695413,10576693,12673845,10576693,3695413,
  10576693,12673845,10576693,6383925,12751669,12751669,10785589,6853429,10785589,12882741,10785589,6853429,12751669,12751669,10593077,6853429,
  12751669,12751669,10785589,6398773,10642261,9593685,9593685,3695445,10576725,12858261,10576725,3695445,10576725,9593685,10576725,3695445,
  10576725,9593685,10576725,6382485,10642261,9593685,9593685,3695445,10576725,12663381,10576725,3695445,10576725,9593685,10576725,3695445]
def wit2AExtra_8 : List Nat := [
  10576725,9593685,10576725,6371925,10654549,12751701,10654549,6853461,10785621,12690261,10785621,6853461,10654549,12751701,10654549,6853461,
  10654549,12751701,10654549,6398805,10631509,12728661,10631509,6830421,10762581,12663893,10762581,6830421,10631509,12728661,10631509,6830421,
  10631509,12728661,10631509,6372437,10659157,9610581,9610581,3712341,10593621,12691797,10593621,3712341,10593621,9610581,10593621,3712341,
  10593621,9610581,10593621,6400341,10667349,9618773,3720533,10601813,10601813,3720533,10601813,10601813,3720533,10601813,10601813,6408533,
  12858166,9712438,9712438,5780278,12661558,12661558,9712438,5780278,12661558,12661558,10572598,5780278,12661558,12661558,9712438,6378294,
  12858166,9712438,9712438,5780278,12661558,12661558,9712438,5780278,12661558,12661558,10572598,5780278,12661558,12661558,9712438,6370198,
  12858166,9712438,9712438,5780278,12661558,12661558,9712438,5780278,12661558,12661558,10572598,5780278,12661558,12661558,9712438,6371638,
  12858166,9712438,9712438,5780278,12661558,12661558,9712438,5780278,12661558,12661558,10588982,5780278,12661558,12661558,9712438,6394678,
  12727126,9581398,9581398,3683158,10564438,12661590,10564438,3683158,10564438,12661590,10564438,3683158,10564438,12661590,10564438,6370198,
  12727126,9581398,9581398,3683158,10564438,12661590,10564438,3683158,10564438,12661590,10564438,3683158,10564438,12661590,10564438,6371670,
  12727126,9581398,9581398,3683158,10564438,12661590,10564438,3683158,10564438,12661590,10564438,3683158,10564438,12661590,10564438,6394710,
  10630486,9581910,9581910,3683670,10564950,12663126,10564950,3683670,10564950,9581910,10564950,3683670,10564950,9581910,10564950,6371670,
  10630486,9581910,9581910,3683670,10564950,9545046,10564950,3683670,10564950,9581910,10564950,3683670,10564950,9581910,10564950,3253590,
  10655062,9606486,9606486,3708246,10589526,9553238,10589526,3708246,10589526,9606486,10589526,3708246,10589526,9606486,10589526,3261782,
  12858278,9712486,9712486,5780326,12661606,9515878,9515878,5780326,12661606,9515878,9515878,5780326,12661606,9515878,9515878,5321638,
  12728678,9712486,9712486,5780326,12661606,9515878,9515878,5780326,12661606,9515878,9515878,5780326,12661606,9515878,9515878,3225958]
def wit2AExtra_9 : List Nat := [
  12751718,9712486,9712486,5780326,12661606,9515878,9515878,5780326,12661606,9515878,9515878,5780326,12661606,9515878,9515878,3248998,
  12728678,9581926,9581926,3683686,10564966,9516390,9516390,3683686,10564966,9516390,9516390,3683686,10564966,9516390,9516390,3225958,
  10655078,9581926,9581926,3683686,10564966,9516390,9516390,3683686,10564966,9516390,9516390,3683686,10564966,9516390,9516390,3249510,
  10655078,9606502,9606502,3708262,10589542,9540966,3249510,3249510,10589542,9540966,3249510,3249510,10589542,9540966,3249510,3249510,
  12729446,9714278,9714278,5782118,12663398,9517670,9517670,5782118,12663398,9517670,9517670,5782118,12663398,9517670,9517670,3226726,
  12753510,9606758,9606758,3708518,10589798,9541222,9541222,3708518,10589798,9541222,9541222,3708518,10589798,9541222,9541222,3250790,
  12753510,9606758,9606758,3708518,10589798,9541222,9541222,3708518,10589798,9541222,9541222,3708518,10589798,9541222,9541222,3250790,
  9619046,9619046,3720806,9553510,9553510,3720806,9553510,9553510,3720806,9553510,9553510,3263078,12866355,12866355,9724723,12866355,
  12866355,9724723,12673843,12673843,10577203,12866355,12866355,9724723,12870451,9724723,9724723,5792563,12673843,12673843,9724723,5792563,
  12673843,12673843,10577203,5792563,12673843,12673843,9724723,6382899,12870451,9724723,9724723,5792563,12673843,12673843,9724723,5792563,
  12673843,12673843,10577203,5792563,12673843,12673843,9724723,6382483,12870451,9724723,9724723,5792563,12673843,12673843,9724723,5792563,
  12673843,12673843,10578227,5792563,12673843,12673843,9724723,6383923,12886835,9741107,5808947,12690227,12690227,5808947,12690227,12690227,
  5808947,12690227,12690227,6400307,12739381,9593653,9593653,6837045,10576693,12673845,10576693,6837045,10576693,12673845,10576693,6837045,
  10576693,12673845,10576693,6382389,12739381,9593653,9593653,3695413,10576693,12673845,10576693,3695413,10576693,12673845,10576693,3695413,
  10576693,12673845,10576693,6382485,12739381,9593653,9593653,3695413,10576693,12673845,10576693,3695413,10576693,12673845,10576693,3695413,
  10576693,12673845,10576693,6383925,12751669,12751669,10785589,6853429,10785589,12882741,10785589,6853429,12751669,12751669,10593077,6853429]
def wit2AExtra_10 : List Nat := [
  12751669,12751669,10785589,6398773,10642261,9593685,9593685,3695445,10576725,12858261,10576725,3695445,10576725,9593685,10576725,3695445,
  10576725,9593685,10576725,6382485,10642261,9593685,9593685,3695445,10576725,12663381,10576725,3695445,10576725,9593685,10576725,3695445,
  10576725,9593685,10576725,6371925,10654549,12751701,10654549,6853461,10785621,12690261,10785621,6853461,10654549,12751701,10654549,6853461,
  10654549,12751701,10654549,6398805,10631509,12728661,10631509,6830421,10762581,12663893,10762581,6830421,10631509,12728661,10631509,6830421,
  10631509,12728661,10631509,6372437,10659157,9610581,9610581,3712341,10593621,12691797,10593621,3712341,10593621,9610581,10593621,3712341,
  10593621,9610581,10593621,6400341,10667349,9618773,3720533,10601813,10601813,3720533,10601813,10601813,3720533,10601813,10601813,6408533,
  12858166,9712438,9712438,5780278,12661558,12661558,9712438,5780278,12661558,12661558,10572598,5780278,12661558,12661558,9712438,6378294,
  12858166,9712438,9712438,5780278,12661558,12661558,9712438,5780278,12661558,12661558,10572598,5780278,12661558,12661558,9712438,6370198,
  12858166,9712438,9712438,5780278,12661558,12661558,9712438,5780278,12661558,12661558,10572598,5780278,12661558,12661558,9712438,6371638,
  12858166,9712438,9712438,5780278,12661558,12661558,9712438,5780278,12661558,12661558,10588982,5780278,12661558,12661558,9712438,6394678,
  12727126,9581398,9581398,3683158,10564438,12661590,10564438,3683158,10564438,12661590,10564438,3683158,10564438,12661590,10564438,6370198,
  12727126,9581398,9581398,3683158,10564438,12661590,10564438,3683158,10564438,12661590,10564438,3683158,10564438,12661590,10564438,6371670,
  12727126,9581398,9581398,3683158,10564438,12661590,10564438,3683158,10564438,12661590,10564438,3683158,10564438,12661590,10564438,6394710,
  10630486,9581910,9581910,3683670,10564950,12663126,10564950,3683670,10564950,9581910,10564950,3683670,10564950,9581910,10564950,6371670,
  10630486,9581910,9581910,3683670,10564950,9545046,10564950,3683670,10564950,9581910,10564950,3683670,10564950,9581910,10564950,3253590,
  10655062,9606486,9606486,3708246,10589526,9553238,10589526,3708246,10589526,9606486,10589526,3708246,10589526,9606486,10589526,3261782]
def wit2AExtra_11 : List Nat := [
  12858278,9712486,9712486,5780326,12661606,9515878,9515878,5780326,12661606,9515878,9515878,5780326,12661606,9515878,9515878,5321638,
  12728678,9712486,9712486,5780326,12661606,9515878,9515878,5780326,12661606,9515878,9515878,5780326,12661606,9515878,9515878,3225958,
  12751718,9712486,9712486,5780326,12661606,9515878,9515878,5780326,12661606,9515878,9515878,5780326,12661606,9515878,9515878,3248998,
  12728678,9581926,9581926,3683686,10564966,9516390,9516390,3683686,10564966,9516390,9516390,3683686,10564966,9516390,9516390,3225958,
  10655078,9581926,9581926,3683686,10564966,9516390,9516390,3683686,10564966,9516390,9516390,3683686,10564966,9516390,9516390,3249510,
  10655078,9606502,9606502,3708262,10589542,9540966,3249510,3249510,10589542,9540966,3249510,3249510,10589542,9540966,3249510,3249510,
  12729446,9714278,9714278,5782118,12663398,9517670,9517670,5782118,12663398,9517670,9517670,5782118,12663398,9517670,9517670,3226726,
  12753510,9606758,9606758,3708518,10589798,9541222,9541222,3708518,10589798,9541222,9541222,3708518,10589798,9541222,9541222,3250790,
  12753510,9606758,9606758,3708518,10589798,9541222,9541222,3708518,10589798,9541222,9541222,3708518,10589798,9541222,9541222,3250790,
  9619046,9619046,3720806,9553510,9553510,3720806,9553510,9553510,3720806,9553510,9553510,3263078,12866355,12866355,12673843,12866355,
  12866355,12866355,12673843,12866355,12866355,12866355,12673843,12866355,12858165,12858165,12735285,12858165,5387094,6370134,6370134,6370134,
  12866355,12866355,12673843,12866355,12870451,12870451,12674355,12870451,12870451,12870451,12674355,12870451,12870451,12870451,12675379,12870451,
  9741107,12690227,12690227,12690227,12739381,12673845,12673845,12673845,12739381,12673845,12673845,12673845,12739381,12673845,12673845,12673845,
  12882741,12882741,12690229,12882741,9593685,10576725,10576725,10576725,9593685,10576725,10576725,10576725,12751701,10785621,12751701,12751701,
  12728661,10762581,12728661,12728661,9610581,10593621,10593621,10593621,9618773,10601813,10601813,10601813,12858166,12858166,12669750,12858166,
  12858166,12858166,12669750,12858166,12858166,12858166,12669750,12858166,12858166,12858166,12686134,12858166,12727126,12661590,12661590,12661590]
def wit2AExtra_12 : List Nat := [
  12727126,12661590,12661590,12661590,12727126,12661590,12661590,12661590,9581910,10564950,10564950,10564950,9581910,10564950,10564950,10564950,
  9606486,10589526,10589526,10589526,9712486,12661606,12661606,12661606,9712486,12661606,12661606,12661606,9712486,12661606,12661606,12661606,
  9581926,9516390,9516390,9516390,9581926,9516390,9516390,9516390,9606502,3249510,3249510,3249510,9714278,12663398,12663398,12663398,
  9606758,9541222,9541222,9541222,9606758,9541222,9541222,9541222,9619046,9553510,9553510,9553510,12866355,12866355,12673843,12866355,
  9724723,12673843,12673843,12673843,9724723,12673843,12673843,12673843,9724723,12673843,12673843,12673843,9741107,12690227,12690227,12690227,
  9593653,10576693,10576693,10576693,9593653,10576693,10576693,10576693,9593653,10576693,10576693,10576693,12751669,10785589,12751669,12751669,
  9593685,10576725,10576725,10576725,9593685,10576725,10576725,10576725,10654549,10785621,10654549,10654549,10631509,10762581,10631509,10631509,
  9610581,10593621,10593621,10593621,9618773,10601813,10601813,10601813,9712438,12661558,12661558,12661558,9712438,12661558,12661558,12661558,
  9712438,12661558,12661558,12661558,9712438,12661558,12661558,12661558,9581398,10564438,10564438,10564438,9581398,10564438,10564438,10564438,
  9581398,10564438,10564438,10564438,9581910,10564950,10564950,10564950,9581910,10564950,10564950,10564950,9606486,10589526,10589526,10589526,
  9712486,9515878,9515878,9515878,9712486,9515878,9515878,9515878,9712486,9515878,9515878,9515878,9581926,9516390,9516390,9516390,
  9581926,9516390,9516390,9516390,9606502,3249510,3249510,3249510,9714278,9517670,9517670,9517670,9606758,9541222,9541222,9541222,
  9606758,9541222,9541222,9541222,9619046,9553510,9553510,9553510,275263,78655,78655,78655,275263,78655,78655,78655,
  144223,78687,78687,78687,275263,275263,537407,275263,275263,275263,537407,275263,275263,275263,537407,275263,
  275263,275263,537407,275263,144223,78687,78687,78687,144223,78687,78687,78687,144223,78687,78687,78687,
  144735,79199,79199,79199,144735,79199,79199,79199,152927,87391,87391,87391,144239,78703,78703,78703]
def wit2AExtra_13 : List Nat := [
  144239,78703,78703,78703,144239,78703,78703,78703,144751,79215,79215,79215,144751,79215,79215,79215,
  152943,87407,87407,87407,145007,79471,79471,79471,145007,79471,79471,79471,153199,87663,87663,87663,
  157295,91759,91759,91759,275263,78655,78655,78655,275263,78655,78655,78655,275263,78655,78655,78655,
  275263,78655,78655,78655,144223,78687,78687,78687,144223,78687,78687,78687,144223,78687,78687,78687,
  144735,79199,79199,79199,144735,79199,79199,79199,152927,87391,87391,87391,144239,78703,78703,78703,
  144239,78703,78703,78703,144239,78703,78703,78703,144751,79215,79215,79215,144751,79215,79215,79215,
  152943,87407,87407,87407,145007,79471,79471,79471,145007,79471,79471,79471,153199,87663,87663,87663,
  157295,91759,91759,91759,9712447,12661567,12661567,12661567,9712447,12661567,12661567,12661567,5387103,6370143,6370143,6370143,
  283443,283443,283443,275253,78678,287539,287539,287539,287539,303923,283445,283445,283445,299829,275285,275285,
  275285,144725,144725,169301,275254,275254,275254,275254,78678,78678,78678,79190,79190,103766,78694,78694,
  78694,79206,79206,103782,79462,79462,104038,108134,12866355,10769715,9724723,12870451,10773811,6837555,9725235,5792563,
  3433779,12870451,10773811,6841651,9725235,5793075,3433875,12870451,10770739,6842675,9724723,5794099,3434803,12690227,6854963,5808947,
  12673845,10773301,6837045,9724725,5399349,3433269,12673845,10773301,6841141,9724725,5792565,3695925,12673845,10773301,6841141,9724725,
  5792565,3434805,12882741,10785589,6857525,9610037,5808949,3449653,12858261,10576725,6837141,9593685,5399445,3695445,12728661,10576725,
  6830421,9593685,5388885,3695445,12751701,10785621,6853461,9610069,5415765,3449685,12728661,10762581,6830421,9595221,5389397,3696981,
  12728661,10593621,6830421,9610581,5417301,3712341,10601813,6854997,3720533,12858166,10769206,6378294,9720630,5780278,3429174,12858166]
def wit2AExtra_14 : List Nat := [
  10769206,6837046,9720630,5788470,3691830,12858166,10769206,6837046,9720630,5788470,3430710,12858166,10588982,6853430,9712438,5804854,
  3445558,12661590,10761046,6828886,9712470,5780310,3691350,12661590,10761046,6828886,9712470,5780310,3691350,12661590,10761046,6828886,
  9712470,5780310,3445590,12663126,10564950,6371670,9581910,5388630,3683670,12663126,10564950,6371670,9581910,5388630,3683670,12687702,
  10589526,6396246,9606486,5413206,3708246,12661606,10572646,6378406,9712486,5780326,3691366,12661606,10572646,6371686,9712486,5780326,
  3691366,12661606,10589030,6394726,9712486,5780326,3445606,12663142,10564966,6371686,9516390,5323110,3683686,12663142,10564966,6371686,
  9516390,5323110,3683686,12687718,10589542,6396262,9540966,5347686,3249510,12663398,10574438,6372454,9714278,5782118,3693158,12663398,
  10589798,6396518,9541222,5782118,3708518,12687974,10589798,6396518,9541222,5347942,3708518,9553510,5810790,3720806,283443,283443,
  283443,283443,299827,275253,275253,275253,275253,144213,144213,144213,144725,144725,169301,78646,78646,78646,
  78646,78678,78678,78678,79190,79190,103766,78694,78694,78694,79206,79206,103782,79462,79462,104038,
  108134,12866355,10769715,9724723,12673843,10577203,6837555,9724723,5792563,3433779,12673843,10577203,6841651,9724723,5792563,3695923,
  12673843,10770739,6838579,9724723,5792563,3434803,12690227,6854963,5808947,12673845,10576693,6837045,9593653,5399349,3433269,12673845,
  10576693,6841141,9593653,5792565,3695413,12673845,10576693,6841141,9593653,5792565,3695413,12751669,10785589,6853429,9610037,5415733,
  3449653,12727189,10576725,6828949,9593685,5399445,3695445,12728661,10576725,6830421,9593685,5388885,3695445,12751701,10654549,6853461,
  9610069,5415765,3449685,12728661,10631509,6830421,9595221,5389397,3696981,12728661,10593621,6830421,9610581,5417301,3712341,10601813,
  6854997,3720533,12661558,10572598,6378294,9712438,5780278,3429174,12661558,10572598,6837046,9712438,5780278,3691318,12661558,10572598,
  6837046,9712438,5780278,3691318,12661558,10588982,6394678,9712438,5780278,3445558,12661590,10564438,6828886,9581398,5780310,3683158]
def wit2AExtra_15 : List Nat := [
  12661590,10564438,6828886,9581398,5780310,3683158,12661590,10564438,6828886,9581398,5780310,3683158,12663126,10564950,6371670,9581910,
  5388630,3683670,12663126,10564950,6371670,9581910,5388630,3683670,12687702,10589526,6396246,9606486,5413206,3708246,12661606,10572646,
  6378406,9515878,5780326,3691366,12661606,10572646,6371686,9515878,5780326,3691366,12661606,10589030,6394726,9515878,5780326,3248998,
  12663142,10564966,6371686,9516390,5323110,3683686,12663142,10564966,6371686,9516390,5323110,3683686,12687718,10589542,6396262,9540966,
  5347686,3249510,12663398,10574438,6372454,9517670,5782118,3693158,12663398,10589798,6396518,9541222,5782118,3708518,12687974,10589798,
  6396518,9541222,5347942,3708518,9553510,5810790,3720806,12866355,12866355,9724723,12673843,12673843,9724723,5792563,12673843,12673843,
  9724723,5792563,12673843,12673843,9724723,5792563,12690227,12690227,5808947,10576693,12673845,10576693,6837045,10576693,12673845,10576693,
  3695413,10576693,12673845,10576693,3695413,12751669,12751669,10785589,6853429,10576725,9593685,10576725,3695445,10576725,9593685,10576725,
  3695445,10654549,12751701,10654549,6853461,10631509,12728661,10631509,6830421,10593621,9610581,10593621,3712341,10601813,10601813,3720533,
  12661558,12661558,9712438,5780278,12661558,12661558,9712438,5780278,12661558,12661558,9712438,5780278,12661558,12661558,9712438,5780278,
  10564438,12661590,10564438,3683158,10564438,12661590,10564438,3683158,10564438,12661590,10564438,3683158,10564950,9581910,10564950,3683670,
  10564950,9581910,10564950,3683670,10589526,9606486,10589526,3708246,12661606,9515878,9515878,5780326,12661606,9515878,9515878,5780326,
  12661606,9515878,9515878,5780326,10564966,9516390,9516390,3683686,10564966,9516390,9516390,3683686,10589542,9540966,3249510,3249510,
  12663398,9517670,9517670,5782118,10589798,9541222,9541222,3708518,10589798,9541222,9541222,3708518,9553510,9553510,3720806,12866355,
  12866355,9724723,12673843,12673843,9724723,5792563,12673843,12673843,9724723,5792563,12673843,12673843,9724723,5792563,12690227,12690227,
  5808947,10576693,12673845,10576693,6837045,10576693,12673845,10576693,3695413,10576693,12673845,10576693,3695413,12751669,12751669,10785589]
def wit2AExtra_16 : List Nat := [
  6853429,10576725,9593685,10576725,3695445,10576725,9593685,10576725,3695445,10654549,12751701,10654549,6853461,10631509,12728661,10631509,
  6830421,10593621,9610581,10593621,3712341,10601813,10601813,3720533,12661558,12661558,9712438,5780278,12661558,12661558,9712438,5780278,
  12661558,12661558,9712438,5780278,12661558,12661558,9712438,5780278,10564438,12661590,10564438,3683158,10564438,12661590,10564438,3683158,
  10564438,12661590,10564438,3683158,10564950,9581910,10564950,3683670,10564950,9581910,10564950,3683670,10589526,9606486,10589526,3708246,
  12661606,9515878,9515878,5780326,12661606,9515878,9515878,5780326,12661606,9515878,9515878,5780326,10564966,9516390,9516390,3683686,
  10564966,9516390,9516390,3683686,10589542,9540966,3249510,3249510,12663398,9517670,9517670,5782118,10589798,9541222,9541222,3708518,
  10589798,9541222,9541222,3708518,9553510,9553510,3720806,12866355,12866355,12866355,12858165,6370134,12866355,12870451,12870451,12870451,
  12690227,12673845,12673845,12673845,12882741,10576725,10576725,12751701,12728661,10593621,10601813,12858166,12858166,12858166,12858166,12661590,
  12661590,12661590,10564950,10564950,10589526,12661606,12661606,12661606,9516390,9516390,3249510,12663398,9541222,9541222,9553510,12866355,
  12673843,12673843,12673843,12690227,10576693,10576693,10576693,12751669,10576725,10576725,10654549,10631509,10593621,10601813,12661558,12661558,
  12661558,12661558,10564438,10564438,10564438,10564950,10564950,10589526,9515878,9515878,9515878,9516390,9516390,3249510,9517670,9541222,
  9541222,9553510,78655,78655,78687,275263,275263,275263,275263,78687,78687,78687,79199,79199,87391,78703,
  78703,78703,79215,79215,87407,79471,79471,87663,91759,78655,78655,78655,78655,78687,78687,78687,
  79199,79199,87391,78703,78703,78703,79215,79215,87407,79471,79471,87663,91759,12661567,12661567,6370143,
  287539,287539,287539,287539,303923,283445,283445,283445,299829,275285,275285,275285,144725,144725,169301,275254,
  275254,275254,275254,78678,78678,78678,79190,79190,103766,78694,78694,78694,79206,79206,103782,79462]
def wit2AExtra_17 : List Nat := [
  79462,104038,108134,12866355,10769715,9724723,12870451,10773811,6837555,9725235,5792563,3433779,12870451,10773811,6841651,9725235,
  5793075,3433875,12870451,10770739,6842675,9724723,5794099,3434803,12690227,6854963,5808947,12673845,10773301,6837045,9724725,5399349,
  3433269,12673845,10773301,6841141,9724725,5792565,3695925,12673845,10773301,6841141,9724725,5792565,3434805,12882741,10785589,6857525,
  9610037,5808949,3449653,12858261,10576725,6837141,9593685,5399445,3695445,12728661,10576725,6830421,9593685,5388885,3695445,12751701,
  10785621,6853461,9610069,5415765,3449685,12728661,10762581,6830421,9595221,5389397,3696981,12728661,10593621,6830421,9610581,5417301,
  3712341,10601813,6854997,3720533,12858166,10769206,6378294,9720630,5780278,3429174,12858166,10769206,6837046,9720630,5788470,3691830,
  12858166,10769206,6837046,9720630,5788470,3430710,12858166,10588982,6853430,9712438,5804854,3445558,12661590,10761046,6828886,9712470,
  5780310,3691350,12661590,10761046,6828886,9712470,5780310,3691350,12661590,10761046,6828886,9712470,5780310,3445590,12663126,10564950,
  6371670,9581910,5388630,3683670,12663126,10564950,6371670,9581910,5388630,3683670,12687702,10589526,6396246,9606486,5413206,3708246,
  12661606,10572646,6378406,9712486,5780326,3691366,12661606,10572646,6371686,9712486,5780326,3691366,12661606,10589030,6394726,9712486,
  5780326,3445606,12663142,10564966,6371686,9516390,5323110,3683686,12663142,10564966,6371686,9516390,5323110,3683686,12687718,10589542,
  6396262,9540966,5347686,3249510,12663398,10574438,6372454,9714278,5782118,3693158,12663398,10589798,6396518,9541222,5782118,3708518,
  12687974,10589798,6396518,9541222,5347942,3708518,9553510,5810790,3720806,283443,283443,283443,283443,299827,275253,275253,
  275253,275253,144213,144213,144213,144725,144725,169301,78646,78646,78646,78646,78678,78678,78678,79190,
  79190,103766,78694,78694,78694,79206,79206,103782,79462,79462,104038,108134,12866355,10769715,9724723,12673843,
  10577203,6837555,9724723,5792563,3433779,12673843,10577203,6841651,9724723,5792563,3695923,12673843,10770739,6838579,9724723,5792563]
def wit2AExtra_18 : List Nat := [
  3434803,12690227,6854963,5808947,12673845,10576693,6837045,9593653,5399349,3433269,12673845,10576693,6841141,9593653,5792565,3695413,
  12673845,10576693,6841141,9593653,5792565,3695413,12751669,10785589,6853429,9610037,5415733,3449653,12727189,10576725,6828949,9593685,
  5399445,3695445,12728661,10576725,6830421,9593685,5388885,3695445,12751701,10654549,6853461,9610069,5415765,3449685,12728661,10631509,
  6830421,9595221,5389397,3696981,12728661,10593621,6830421,9610581,5417301,3712341,10601813,6854997,3720533,12661558,10572598,6378294,
  9712438,5780278,3429174,12661558,10572598,6837046,9712438,5780278,3691318,12661558,10572598,6837046,9712438,5780278,3691318,12661558,
  10588982,6394678,9712438,5780278,3445558,12661590,10564438,6828886,9581398,5780310,3683158,12661590,10564438,6828886,9581398,5780310,
  3683158,12661590,10564438,6828886,9581398,5780310,3683158,12663126,10564950,6371670,9581910,5388630,3683670,12663126,10564950,6371670,
  9581910,5388630,3683670,12687702,10589526,6396246,9606486,5413206,3708246,12661606,10572646,6378406,9515878,5780326,3691366,12661606,
  10572646,6371686,9515878,5780326,3691366,12661606,10589030,6394726,9515878,5780326,3248998,12663142,10564966,6371686,9516390,5323110,
  3683686,12663142,10564966,6371686,9516390,5323110,3683686,12687718,10589542,6396262,9540966,5347686,3249510,12663398,10574438,6372454,
  9517670,5782118,3693158,12663398,10589798,6396518,9541222,5782118,3708518,12687974,10589798,6396518,9541222,5347942,3708518,9553510,
  5810790,3720806,12866355,12866355,9724723,12673843,12673843,9724723,5792563,12673843,12673843,9724723,5792563,12673843,12673843,9724723,
  5792563,12690227,12690227,5808947,10576693,12673845,10576693,6837045,10576693,12673845,10576693,3695413,10576693,12673845,10576693,3695413,
  12751669,12751669,10785589,6853429,10576725,9593685,10576725,3695445,10576725,9593685,10576725,3695445,10654549,12751701,10654549,6853461,
  10631509,12728661,10631509,6830421,10593621,9610581,10593621,3712341,10601813,10601813,3720533,12661558,12661558,9712438,5780278,12661558,
  12661558,9712438,5780278,12661558,12661558,9712438,5780278,12661558,12661558,9712438,5780278,10564438,12661590,10564438,3683158,10564438]
def wit2AExtra_19 : List Nat := [
  12661590,10564438,3683158,10564438,12661590,10564438,3683158,10564950,9581910,10564950,3683670,10564950,9581910,10564950,3683670,10589526,
  9606486,10589526,3708246,12661606,9515878,9515878,5780326,12661606,9515878,9515878,5780326,12661606,9515878,9515878,5780326,10564966,
  9516390,9516390,3683686,10564966,9516390,9516390,3683686,10589542,9540966,3249510,3249510,12663398,9517670,9517670,5782118,10589798,
  9541222,9541222,3708518,10589798,9541222,9541222,3708518,9553510,9553510,3720806,12866355,12866355,9724723,12673843,12673843,9724723,
  5792563,12673843,12673843,9724723,5792563,12673843,12673843,9724723,5792563,12690227,12690227,5808947,10576693,12673845,10576693,6837045,
  10576693,12673845,10576693,3695413,10576693,12673845,10576693,3695413,12751669,12751669,10785589,6853429,10576725,9593685,10576725,3695445,
  10576725,9593685,10576725,3695445,10654549,12751701,10654549,6853461,10631509,12728661,10631509,6830421,10593621,9610581,10593621,3712341,
  10601813,10601813,3720533,12661558,12661558,9712438,5780278,12661558,12661558,9712438,5780278,12661558,12661558,9712438,5780278,12661558,
  12661558,9712438,5780278,10564438,12661590,10564438,3683158,10564438,12661590,10564438,3683158,10564438,12661590,10564438,3683158,10564950,
  9581910,10564950,3683670,10564950,9581910,10564950,3683670,10589526,9606486,10589526,3708246,12661606,9515878,9515878,5780326,12661606,
  9515878,9515878,5780326,12661606,9515878,9515878,5780326,10564966,9516390,9516390,3683686,10564966,9516390,9516390,3683686,10589542,
  9540966,3249510,3249510,12663398,9517670,9517670,5782118,10589798,9541222,9541222,3708518,10589798,9541222,9541222,3708518,9553510,
  9553510,3720806,12866355,12870451,12870451,12870451,12690227,12673845,12673845,12673845,12882741,10576725,10576725,12751701,12728661,10593621,
  10601813,12858166,12858166,12858166,12858166,12661590,12661590,12661590,10564950,10564950,10589526,12661606,12661606,12661606,9516390,9516390,
  3249510,12663398,9541222,9541222,9553510,12866355,12673843,12673843,12673843,12690227,10576693,10576693,10576693,12751669,10576725,10576725,
  10654549,10631509,10593621,10601813,12661558,12661558,12661558,12661558,10564438,10564438,10564438,10564950,10564950,10589526,9515878,9515878]
def wit2AExtra_20 : List Nat := [
  9515878,9516390,9516390,3249510,9517670,9541222,9541222,9553510,275263,275263,275263,275263,78687,78687,78687,79199,
  79199,87391,78703,78703,78703,79215,79215,87407,79471,79471,87663,91759,78655,78655,78655,78655,
  78687,78687,78687,79199,79199,87391,78703,78703,78703,79215,79215,87407,79471,79471,87663,91759]
def wit2AExtraList : List Nat := wit2AExtra_0 ++ wit2AExtra_1 ++ wit2AExtra_2 ++ wit2AExtra_3 ++ wit2AExtra_4 ++ wit2AExtra_5 ++ wit2AExtra_6 ++ wit2AExtra_7 ++ wit2AExtra_8 ++ wit2AExtra_9 ++ wit2AExtra_10 ++ wit2AExtra_11 ++ wit2AExtra_12 ++ wit2AExtra_13 ++ wit2AExtra_14 ++ wit2AExtra_15 ++ wit2AExtra_16 ++ wit2AExtra_17 ++ wit2AExtra_18 ++ wit2AExtra_19 ++ wit2AExtra_20
def walk2AExtraOk (ws : List Nat) : Bool := match walk2AExtra ws with | some [] => true | _ => false
set_option maxHeartbeats 1600000 in
theorem walk2AExtra_ok : walk2AExtraOk wit2AExtraList = true := by decide +kernel
end E19H3Case2AExtra
end

section
open Finset
open scoped Classical
open E19H3Bal6Engine E19H3Proof E19H3Case2ATables E19H3Case2A E19H3Case2AExtra
namespace E19H3Case2ABridge
lemma vertsOk2_sound {r : ℕ} (vf : Fin r → ℕ × ℕ × ℕ × ℕ) (w : ℕ)
    (h : vertsOk2 w (List.ofFn vf) = true) :
    let assign : Fin r → ℕ := fun i => (w / 16 ^ i.1) % 16
    (∀ i : Fin r, popcnt 4 (assign i) = (vf i).2.1) ∧
    (∀ i : Fin r, (vf i).2.2.1 < 4 → bitOn (assign i) (vf i).2.2.1 = false) ∧
    (∀ i : Fin r, (vf i).2.2.2 < 4 → bitOn (assign i) (vf i).2.2.2 = false) := by
  induction r generalizing w with
  | zero => exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ r ih =>
    rw [List.ofFn_succ, vertsOk2, forceB_eq] at h
    simp only [Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨⟨⟨hpop0, hfb1⟩, hfb2⟩, hrest⟩ := h
    have hih := ih (fun i : Fin r => vf i.succ) (w / 16) hrest
    refine ⟨fun i => ?_, fun i hlt => ?_, fun i hlt => ?_⟩
    · cases i using Fin.cases with
      | zero => simp only [Fin.val_zero, pow_zero, Nat.div_one]; rw [← pop4_eq_popcnt]; exact hpop0
      | succ j =>
        have hdiv : w / 16 ^ j.succ.1 = (w / 16) / 16 ^ j.1 := by rw [Fin.val_succ, pow_succ', Nat.div_div_eq_div_mul]
        simpa only [hdiv] using hih.1 j
    · cases i using Fin.cases with
      | zero =>
        simp only [Fin.val_zero, pow_zero, Nat.div_one]
        have hnb : Nat.ble 4 (vf 0).2.2.1 = false := by
          cases hq : Nat.ble 4 (vf 0).2.2.1; rfl; exact absurd (Nat.ble_eq.mp hq) (by omega)
        rw [if_neg (by simp [hnb])] at hfb1
        rw [← b4_eq_bitOn _ _ hlt]
        have : (!b4 (w % 16) (vf 0).2.2.1) = true := hfb1
        simpa using this
      | succ j =>
        have hdiv : w / 16 ^ j.succ.1 = (w / 16) / 16 ^ j.1 := by rw [Fin.val_succ, pow_succ', Nat.div_div_eq_div_mul]
        simpa only [hdiv] using hih.2.1 j hlt
    · cases i using Fin.cases with
      | zero =>
        simp only [Fin.val_zero, pow_zero, Nat.div_one]
        have hnb : Nat.ble 4 (vf 0).2.2.2 = false := by
          cases hq : Nat.ble 4 (vf 0).2.2.2; rfl; exact absurd (Nat.ble_eq.mp hq) (by omega)
        rw [if_neg (by simp [hnb])] at hfb2
        rw [← b4_eq_bitOn _ _ hlt]
        have : (!b4 (w % 16) (vf 0).2.2.2) = true := hfb2
        simpa using this
      | succ j =>
        have hdiv : w / 16 ^ j.succ.1 = (w / 16) / 16 ^ j.1 := by rw [Fin.val_succ, pow_succ', Nat.div_div_eq_div_mul]
        simpa only [hdiv] using hih.2.2 j hlt
lemma colAcc2_eq_colAcc (t w acc : ℕ) (l : List (ℕ × ℕ × ℕ × ℕ)) :
    colAcc2 t w acc l = colAcc t w acc (l.map fun (a, b, c, _) => (a, b, c)) := by
  induction l generalizing w acc with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨a, b, c, d⟩
    simp only [List.map_cons, colAcc2, colAcc, forceN_eq]
    exact ih _ _

lemma close_of_k7_iso_L3 (L L3 : Finset (Finset (Fin 13)))
    (hL3_eq : L3 = L.filter fun b => 3 ≤ b.card)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (b₁ t_iso : Finset (Fin 13)) (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (hMcore : E19Case2ACoreObstruction L L3)
    (c7 : ↑L3 → Fin 7)
    (hc7 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c7 A ≠ c7 B)
    (hc6 : ∀ A : ↑L3, c7 A = 6 → A.1 = b₁ ∨ A.1 = t_iso)
    (N0 : Fin 7 → Finset (Finset (Fin 13)))
    (hN0_sub : ∀ c, N0 c ⊆ L.filter fun e => e.card = 2)
    (hN0_match : ∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hN0_disjS : ∀ c, ∀ e ∈ N0 c, Disjoint e ((Finset.univ.filter fun A : ↑L3 => c7 A = c).biUnion (·.1)))
    (hN0_pdisj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂))
    (hN0_6 : N0 6 = ∅)
    (s : Fin 13)
    (hP6 : ∀ v : Fin 13, ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤ 6)
    (hP5 : ∀ v : Fin 13, v ≠ s → v ∈ b₁ ∪ t_iso →
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤ 5) : False := by
  subst hL3_eq
  refine close_of_k7_iso_precover L hsize hlin hcov b₁ t_iso hb₁L hb₁4 hb3 hMcore c7 hc7 hc6
    N0 hN0_sub hN0_match ?_ hN0_pdisj hN0_6 s hP6 hP5
  intro A e he
  refine (hN0_disjS (c7 A) e he).symm.mono_left fun x hx => Finset.mem_biUnion.mpr ⟨A, ?_, hx⟩
  simp
set_option maxHeartbeats 400000 in

lemma hall2A_sound (L1 : Finset (Fin 13)) (S : Fin 4 → Finset (Fin 13))
    (bt cap : Fin 4 → ℕ) (kl1 sumS sl : ℕ)
    (hL1_card : L1.card = kl1)
    (hS_mono : Monotone fun t : Fin 4 => (L1.filter fun v => v ∈ S t).card)
    (hS_inter : ∀ x y : Fin 4, x ≠ y → (L1.filter fun v => v ∈ S x ∧ v ∈ S y).card ≤ 4)
    (hS_d2 : ∀ v ∈ L1, (Finset.univ.filter fun t : Fin 4 => v ∈ S t).card ≤ 2)
    (hsum_s : ∑ t : Fin 4, (L1.filter fun v => v ∈ S t).card ≤ sumS)
    (hsingle : ∀ t : Fin 4, (L1.filter fun v => v ∈ S t).card + bt t ≤ 4 + min 2 sl)
    (hset : ∀ I : Finset (Fin 4), ∑ t ∈ I, ((L1.filter fun v => v ∈ S t).card + bt t) ≤ 4 * I.card + sl)
    (hhall : hall2A (cap 0) (cap 1) (cap 2) (cap 3) kl1 (bt 0) (bt 1) (bt 2) (bt 3) sumS sl
      (decide (4 ≤ (L1.filter fun v => v ∈ S 2).card)) = true) :
    ∃ f : Fin 13 → Fin 4,
      (∀ v ∈ L1, v ∉ S (f v)) ∧
      (∀ t : Fin 4, (L1.filter fun v => f v = t).card ≤ cap t) := by
  let free : Fin 13 → Finset (Fin 4) := fun v => Finset.univ.filter fun t => v ∉ S t
  have hfree_iff : ∀ v t, t ∉ free v ↔ v ∈ S t := fun v t => by simp [free]
  have hfree2 : ∀ v ∈ L1, 2 ≤ (free v).card := fun v hv => by
    have hsplit : (free v).card + (Finset.univ.filter fun t : Fin 4 => v ∈ S t).card = 4 := by
      rw [← card_union_of_disjoint (disjoint_filter.mpr fun _ _ h1 h2 => h1 h2),
        show free v ∪ (Finset.univ.filter fun t : Fin 4 => v ∈ S t) = Finset.univ by
          ext t; simp only [free, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact (em (v ∈ S t)).symm,
        card_univ, Fintype.card_fin]
    have := hS_d2 v hv; omega
  have hfilt_eq : ∀ t : Fin 4, (L1.filter fun v => t ∉ free v) = L1.filter fun v => v ∈ S t := fun t => by
    ext v; simp [free]
  have hfilt2_eq : ∀ x y : Fin 4, (L1.filter fun v => x ∉ free v ∧ y ∉ free v) =
      L1.filter fun v => v ∈ S x ∧ v ∈ S y := fun x y => by ext v; simp [free]
  let sc : Fin 4 → ℕ := fun t => (L1.filter fun v => v ∈ S t).card
  have hsc_le_kl1 : ∀ t, sc t ≤ kl1 := fun t => (card_le_card (filter_subset _ _)).trans (le_of_eq hL1_card)
  have hsc_sum_tail : ∀ x : Fin 4, (4 - x.1) * sc x ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin 4 => x ≤ t), sc t := by
    intro x
    have hcard : (Finset.univ.filter fun t : Fin 4 => x ≤ t).card = 4 - x.1 := by
      fin_cases x <;> decide
    calc (4 - x.1) * sc x = ∑ _t ∈ Finset.univ.filter (fun t : Fin 4 => x ≤ t), sc x := by
          rw [Finset.sum_const, hcard, smul_eq_mul]
      _ ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin 4 => x ≤ t), sc t :=
          Finset.sum_le_sum fun t ht => hS_mono (mem_filter.mp ht).2

  unfold hall2A at hhall
  dsimp only at hhall
  let tot := cap 0 + cap 1 + cap 2 + cap 3
  have hkl1_le_tot : kl1 ≤ tot := by
    by_contra hlt
    have hnb : Nat.ble kl1 (cap 0 + cap 1 + cap 2 + cap 3) = false := by
      cases hq : Nat.ble kl1 (cap 0 + cap 1 + cap 2 + cap 3); rfl; exact absurd (Nat.ble_eq.mp hq) (by omega)
    rw [hnb] at hhall; simp at hhall
  by_cases hkl0 : kl1 = 0
  · have hemp : L1 = ∅ := card_eq_zero.mp (hL1_card.trans hkl0)
    exact ⟨fun _ => 0, fun v hv => by rw [hemp] at hv; exact absurd hv (notMem_empty v),
      fun t => by rw [hemp]; simp⟩
  have hble_t : Nat.ble kl1 (cap 0 + cap 1 + cap 2 + cap 3) = true := Nat.ble_eq.mpr hkl1_le_tot
  have hbeq_f : Nat.beq kl1 0 = false := by cases hq : Nat.beq kl1 0; rfl; exact absurd (Nat.beq_eq.mp hq) hkl0
  rw [hble_t, hbeq_f] at hhall
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hhall
  let m2 := min 2 sl
  let a3 := 4 + m2 - bt 3
  let a2 := min (4 + m2 - bt 2) a3
  let a1 := min (4 + m2 - bt 1) a2
  let a0 := min (4 + m2 - bt 0) a1
  let su3 := min kl1 (min (4 + sl - bt 3) (min a3 sumS))
  let su2 := min kl1 (min (Nat.div (8 + sl - (bt 2 + bt 3)) 2) (min a2 (Nat.div sumS 2)))
  let su1 := min kl1 (min (Nat.div (12 + sl - (bt 1 + bt 2 + bt 3)) 3) (min a1 (Nat.div sumS 3)))
  let su0 := min kl1 (min (Nat.div (16 + sl - (bt 0 + bt 1 + bt 2 + bt 3)) 4) (min a0 (Nat.div sumS 4)))
  have hsc_le_a : sc 0 ≤ a0 ∧ sc 1 ≤ a1 ∧ sc 2 ≤ a2 ∧ sc 3 ≤ a3 := by
    have h0 := hsingle 0; have h1 := hsingle 1; have h2 := hsingle 2; have h3 := hsingle 3
    have hm01 := hS_mono (by decide : (0 : Fin 4) ≤ 1)
    have hm12 := hS_mono (by decide : (1 : Fin 4) ≤ 2)
    have hm23 := hS_mono (by decide : (2 : Fin 4) ≤ 3)
    dsimp only [sc, a0, a1, a2, a3, m2] at *
    omega
  have hI3 : sc 3 + bt 3 ≤ 4 + sl := by
    have h := hset {3}; simpa [sc] using h
  have hI2 : (sc 2 + bt 2) + (sc 3 + bt 3) ≤ 8 + sl := by
    have h := hset {2, 3}
    rw [Finset.sum_pair (by decide), Finset.card_pair (by decide)] at h; exact h
  have hI1 : (sc 1 + bt 1) + ((sc 2 + bt 2) + (sc 3 + bt 3)) ≤ 12 + sl := by
    have h := hset {1, 2, 3}
    rw [Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
      Finset.sum_pair (by decide), Finset.card_insert_of_notMem (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
      Finset.card_pair (by decide)] at h; exact h
  have hI0 : (sc 0 + bt 0) + ((sc 1 + bt 1) + ((sc 2 + bt 2) + (sc 3 + bt 3))) ≤ 16 + sl := by
    have h := hset {0, 1, 2, 3}
    rw [Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4))),
      Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
      Finset.sum_pair (by decide),
      Finset.card_insert_of_notMem (by decide : (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4))),
      Finset.card_insert_of_notMem (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
      Finset.card_pair (by decide)] at h; exact h
  have hsc_le_su : sc 0 ≤ su0 ∧ sc 1 ≤ su1 ∧ sc 2 ≤ su2 ∧ sc 3 ≤ su3 := by
    have hsum4 : sc 0 + sc 1 + sc 2 + sc 3 ≤ sumS := by
      have := hsum_s; rw [Fin.sum_univ_four] at this; exact this
    have hm01 := hS_mono (by decide : (0 : Fin 4) ≤ 1)
    have hm12 := hS_mono (by decide : (1 : Fin 4) ≤ 2)
    have hm23 := hS_mono (by decide : (2 : Fin 4) ≤ 3)
    have hk0 := hsc_le_kl1 0; have hk1 := hsc_le_kl1 1; have hk2 := hsc_le_kl1 2; have hk3 := hsc_le_kl1 3
    have hdiv : ∀ a b : ℕ, Nat.div a b = a / b := fun _ _ => rfl
    dsimp only [sc, su0, su1, su2, su3] at *
    simp only [hdiv]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

  suffices hH : ∀ C : Finset (Fin 4), (L1.filter fun v => free v ⊆ C).card ≤ ∑ c ∈ C, cap c by
    obtain ⟨f, hf_free, hf_cap⟩ := hall1_matching (by omega) L1 free cap hH
    exact ⟨f, fun v hv => (mem_filter.mp (hf_free v hv)).2, hf_cap⟩
  by_cases hs2 : 4 ≤ sc 2
  · simp only [sc, hs2, decide_true, ↓reduceIte] at hhall
    have hkl4 : 4 ≤ kl1 := hs2.trans (hsc_le_kl1 2)
    have hsu2_4 : 4 ≤ su2 := hs2.trans hsc_le_su.2.2.1
    have hsum8 : 8 ≤ sumS := by
      have hm23 := hS_mono (by decide : (2 : Fin 4) ≤ 3)
      have hsum4 : sc 0 + sc 1 + sc 2 + sc 3 ≤ sumS := by rw [← Fin.sum_univ_four]; exact hsum_s
      dsimp only [sc] at *; omega
    have hbt23 : bt 2 + bt 3 ≤ sl := by
      have hm23 := hS_mono (by decide : (2 : Fin 4) ≤ 3)
      dsimp only [sc] at *; omega
    have hguard : (Nat.ble 4 kl1 && Nat.ble 4 su2 && Nat.ble 8 sumS && Nat.ble (bt 2 + bt 3) sl) = true := by
      simp only [Bool.and_eq_true, Nat.ble_eq]; exact ⟨⟨⟨hkl4, hsu2_4⟩, hsum8⟩, hbt23⟩
    rw [if_neg (by dsimp only [su2, a2, a3, m2] at hguard; rw [hguard]; decide)] at hhall
    simp only [Bool.and_eq_true, Nat.ble_eq] at hhall
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩, hp01⟩, hp02⟩, hp03⟩, hp12⟩, hp13⟩, hp23⟩ := hhall
    let suF : Fin 4 → ℕ := fun x =>
      match x.1 with | 0 => min su0 (Nat.div (sumS - 8) 2) | 1 => min su1 (sumS - 8) | 2 => su2 | _ => su3
    let pubF : Fin 4 → Fin 4 → ℕ := fun x y =>
      if x.1 = 2 ∧ y.1 = 3 then min 4 su2 else min 4 (min (suF x) (kl1 - 4))
    have hsc_le_suF : ∀ x : Fin 4, sc x ≤ suF x := by
      have hm01 : sc 0 ≤ sc 1 := hS_mono (by decide : (0 : Fin 4) ≤ 1)
      have hm23 : sc 2 ≤ sc 3 := hS_mono (by decide : (2 : Fin 4) ≤ 3)
      have hsum4 : sc 0 + sc 1 + sc 2 + sc 3 ≤ sumS := by rw [← Fin.sum_univ_four]; exact hsum_s
      obtain ⟨hs0_le, hs1_le, hs2_le, hs3_le⟩ := hsc_le_su
      intro x; fin_cases x
      · exact le_min hs0_le (by change sc 0 ≤ (sumS - 8) / 2; omega)
      · exact le_min hs1_le (by change sc 1 ≤ sumS - 8; omega)
      · exact hs2_le
      · exact hs3_le

    have hpair_other : ∀ x y : Fin 4, x.1 < y.1 → ¬ (x.1 = 2 ∧ y.1 = 3) →
        (L1.filter fun v => v ∈ S x ∧ v ∈ S y).card ≤ kl1 - 4 := by
      intro x y hxy hne23

      have hz_ex : ∃ z : Fin 4, (z = 2 ∨ z = 3) ∧ z ≠ x ∧ z ≠ y := by
        fin_cases x <;> fin_cases y <;> simp at hxy hne23 ⊢
        all_goals first | exact ⟨2, Or.inl rfl, by decide, by decide⟩ | exact ⟨3, Or.inr rfl, by decide, by decide⟩
      obtain ⟨z, hz23, hzx, hzy⟩ := hz_ex
      have hdisj : Disjoint (L1.filter fun v => v ∈ S x ∧ v ∈ S y) (L1.filter fun v => v ∈ S z) := by
        refine disjoint_left.mpr fun v hv1 hv2 => ?_
        obtain ⟨hvL, hvx, hvy⟩ := mem_filter.mp hv1
        have hvz := (mem_filter.mp hv2).2
        have hsub : ({x, y, z} : Finset (Fin 4)) ⊆ Finset.univ.filter fun t : Fin 4 => v ∈ S t := by
          intro t ht; simp only [mem_insert, mem_singleton] at ht
          rcases ht with rfl | rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩
        have hcard3 : ({x, y, z} : Finset (Fin 4)).card = 3 := by
          rw [card_insert_of_notMem, card_pair]
          · exact hzy.symm
          · simp [Fin.ne_of_lt hxy, hzx.symm]
        have := (card_le_card hsub).trans (hS_d2 v hvL); omega
      have hle_u : ((L1.filter fun v => v ∈ S x ∧ v ∈ S y) ∪ (L1.filter fun v => v ∈ S z)).card ≤ L1.card :=
        card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
      rw [card_union_of_disjoint hdisj, hL1_card] at hle_u
      have hsz4 : 4 ≤ (L1.filter fun v => v ∈ S z).card := by
        rcases hz23 with rfl | rfl
        · exact hs2
        · exact hs2.trans (hS_mono (by decide : (2 : Fin 4) ≤ 3))
      omega
    refine hall1_4_of_bounds_ex L1 free cap hfree2 suF (fun x => by rw [hfilt_eq]; exact hsc_le_suF x)
      pubF (fun x y hxy => ?_) (hL1_card ▸ hkl1_le_tot) ?_ ?_
    · rw [hfilt2_eq]
      have h4 := hS_inter x y (Fin.ne_of_lt hxy)
      have hle_x : (L1.filter fun v => v ∈ S x ∧ v ∈ S y).card ≤ sc x :=
        card_le_card fun v hv => mem_filter.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.1⟩
      have hsu_x := hsc_le_suF x
      dsimp only [pubF]
      by_cases h23 : x.1 = 2 ∧ y.1 = 3
      · rw [if_pos h23]; have hx2 : x = 2 := Fin.ext h23.1; subst hx2; dsimp only [suF] at hsu_x; omega
      · rw [if_neg h23]; have hpo := hpair_other x y hxy h23; omega
    · intro x; fin_cases x
      · exact hb0
      · exact hb1
      · exact hb2
      · exact hb3
    · intro x y hxy; fin_cases x <;> fin_cases y
      all_goals try exact absurd hxy (by decide)
      · exact hp01
      · exact hp02
      · exact hp03
      · exact hp12
      · exact hp13
      · exact hp23
  · have hdec_f : decide (4 ≤ sc 2) = false := decide_eq_false hs2
    dsimp only [sc] at hdec_f
    rw [if_neg (by rw [hdec_f]; decide)] at hhall
    simp only [Bool.and_eq_true, Nat.ble_eq] at hhall
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩, hp01⟩, hp02⟩, hp03⟩, hp12⟩, hp13⟩, hp23⟩ := hhall
    let suF : Fin 4 → ℕ := fun x =>
      match x.1 with | 0 => min su0 3 | 1 => min su1 3 | 2 => min su2 3 | _ => su3
    have hsc_le_suF : ∀ x : Fin 4, sc x ≤ suF x := by
      have hm01 : sc 0 ≤ sc 1 := hS_mono (by decide : (0 : Fin 4) ≤ 1)
      have hm12 : sc 1 ≤ sc 2 := hS_mono (by decide : (1 : Fin 4) ≤ 2)
      obtain ⟨hs0_le, hs1_le, hs2_le, hs3_le⟩ := hsc_le_su
      intro x; fin_cases x
      · exact le_min hs0_le (by change sc 0 ≤ 3; omega)
      · exact le_min hs1_le (by change sc 1 ≤ 3; omega)
      · exact le_min hs2_le (by change sc 2 ≤ 3; omega)
      · exact hs3_le
    refine hall1_4_of_bounds L1 free cap hfree2
      (fun x y hxy => by rw [hfilt2_eq]; exact hS_inter x y hxy)
      suF (fun x => by rw [hfilt_eq]; exact hsc_le_suF x) (hL1_card ▸ hkl1_le_tot) ?_ ?_
    · intro x; fin_cases x
      · exact hb0
      · exact hb1
      · exact hb2
      · exact hb3
    · intro x y hxy; fin_cases x <;> fin_cases y
      all_goals try exact absurd hxy (by decide)
      · exact hp01
      · exact hp02
      · exact hp03
      · exact hp12
      · exact hp13
      · exact hp23

lemma isSpec_fin4_assign (L1 : Finset (Fin 13)) (S : Fin 4 → Finset (Fin 13))
    (hL1_card : L1.card = 6)
    (hS_mono : Monotone fun t : Fin 4 => (L1.filter fun v => v ∈ S t).card)
    (hs2 : (L1.filter fun v => v ∈ S 2).card ≤ 3)
    (hs3 : (L1.filter fun v => v ∈ S 3).card ≤ 4)
    (hS_d2 : ∀ v ∈ L1, (Finset.univ.filter fun t : Fin 4 => v ∈ S t).card ≤ 2) :
    ∃ (a b : Fin 4) (f : Fin 13 → Fin 4), a.1 < b.1 ∧
      (∀ v ∈ L1, v ∉ S (f v)) ∧
      (∀ t : Fin 4, (L1.filter fun v => f v = t).card ≤ if t = a ∨ t = b then 1 else 2) := by

  let P (x y : Fin 4) : Finset (Fin 13) := L1.filter fun v => v ∈ S x ∧ v ∈ S y
  have hsum_le : (P 0 1).card + (P 0 2).card + (P 0 3).card + (P 1 2).card + (P 1 3).card + (P 2 3).card ≤ 6 := by
    have hdisj : ∀ (x₁ y₁ x₂ y₂ : Fin 4), x₁.1 < y₁.1 → x₂.1 < y₂.1 → (x₁, y₁) ≠ (x₂, y₂) →
        Disjoint (P x₁ y₁) (P x₂ y₂) := fun x₁ y₁ x₂ y₂ h1 h2 hne =>
      disjoint_left.mpr fun v hv1 hv2 => by
        obtain ⟨hvL, h1x, h1y⟩ := mem_filter.mp hv1
        obtain ⟨_, h2x, h2y⟩ := mem_filter.mp hv2
        have hsub : ({x₁, y₁, x₂, y₂} : Finset (Fin 4)) ⊆ Finset.univ.filter fun t : Fin 4 => v ∈ S t := by
          intro t ht; simp only [mem_insert, mem_singleton] at ht
          rcases ht with rfl | rfl | rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩
        have h3 : 3 ≤ ({x₁, y₁, x₂, y₂} : Finset (Fin 4)).card := by
          fin_cases x₁ <;> fin_cases y₁ <;> fin_cases x₂ <;> fin_cases y₂ <;> simp at h1 h2 hne ⊢
        have := (card_le_card hsub).trans (hS_d2 v hvL); omega
    have hsub_u : P 0 1 ∪ P 0 2 ∪ P 0 3 ∪ P 1 2 ∪ P 1 3 ∪ P 2 3 ⊆ L1 := by
      simp only [union_subset_iff]
      exact ⟨⟨⟨⟨⟨filter_subset _ _, filter_subset _ _⟩, filter_subset _ _⟩, filter_subset _ _⟩, filter_subset _ _⟩, filter_subset _ _⟩
    have hcard_u := (card_le_card hsub_u).trans (le_of_eq hL1_card)
    have hd1 : Disjoint (P 0 1) (P 0 2) := hdisj 0 1 0 2 (by decide) (by decide) (by decide)
    have hd2 : Disjoint (P 0 1 ∪ P 0 2) (P 0 3) :=
      disjoint_union_left.mpr ⟨hdisj 0 1 0 3 (by decide) (by decide) (by decide), hdisj 0 2 0 3 (by decide) (by decide) (by decide)⟩
    have hd3 : Disjoint (P 0 1 ∪ P 0 2 ∪ P 0 3) (P 1 2) :=
      disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hdisj 0 1 1 2 (by decide) (by decide) (by decide), hdisj 0 2 1 2 (by decide) (by decide) (by decide)⟩, hdisj 0 3 1 2 (by decide) (by decide) (by decide)⟩
    have hd4 : Disjoint (P 0 1 ∪ P 0 2 ∪ P 0 3 ∪ P 1 2) (P 1 3) :=
      disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hdisj 0 1 1 3 (by decide) (by decide) (by decide), hdisj 0 2 1 3 (by decide) (by decide) (by decide)⟩, hdisj 0 3 1 3 (by decide) (by decide) (by decide)⟩, hdisj 1 2 1 3 (by decide) (by decide) (by decide)⟩
    have hd5 : Disjoint (P 0 1 ∪ P 0 2 ∪ P 0 3 ∪ P 1 2 ∪ P 1 3) (P 2 3) :=
      disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hdisj 0 1 2 3 (by decide) (by decide) (by decide), hdisj 0 2 2 3 (by decide) (by decide) (by decide)⟩, hdisj 0 3 2 3 (by decide) (by decide) (by decide)⟩, hdisj 1 2 2 3 (by decide) (by decide) (by decide)⟩, hdisj 1 3 2 3 (by decide) (by decide) (by decide)⟩
    rw [card_union_of_disjoint hd5, card_union_of_disjoint hd4, card_union_of_disjoint hd3,
      card_union_of_disjoint hd2, card_union_of_disjoint hd1] at hcard_u
    exact hcard_u
  have hex : ∃ c d a b : Fin 4, a.1 < b.1 ∧ c.1 < d.1 ∧ (P c d).card ≤ 2 ∧
      (∀ t : Fin 4, t = a ∨ t = b ↔ t ≠ c ∧ t ≠ d) := by
    by_cases h01 : (P 0 1).card ≤ 2
    · exact ⟨0, 1, 2, 3, by decide, by decide, h01, fun t => by fin_cases t <;> decide⟩
    by_cases h02 : (P 0 2).card ≤ 2
    · exact ⟨0, 2, 1, 3, by decide, by decide, h02, fun t => by fin_cases t <;> decide⟩
    by_cases h03 : (P 0 3).card ≤ 2
    · exact ⟨0, 3, 1, 2, by decide, by decide, h03, fun t => by fin_cases t <;> decide⟩
    by_cases h12 : (P 1 2).card ≤ 2
    · exact ⟨1, 2, 0, 3, by decide, by decide, h12, fun t => by fin_cases t <;> decide⟩
    by_cases h13 : (P 1 3).card ≤ 2
    · exact ⟨1, 3, 0, 2, by decide, by decide, h13, fun t => by fin_cases t <;> decide⟩
    exact ⟨2, 3, 0, 1, by decide, by decide, by omega, fun t => by fin_cases t <;> decide⟩
  obtain ⟨c, d, a, b, hab, hcd, hPcd, hcomp⟩ := hex
  let cap : Fin 4 → ℕ := fun t => if t = a ∨ t = b then 1 else 2
  let free : Fin 13 → Finset (Fin 4) := fun v => Finset.univ.filter fun t => v ∉ S t
  have hfree2 : ∀ v ∈ L1, 2 ≤ (free v).card := fun v hv => by
    have hsplit : (free v).card + (Finset.univ.filter fun t : Fin 4 => v ∈ S t).card = 4 := by
      rw [← card_union_of_disjoint (disjoint_filter.mpr fun _ _ h1 h2 => h1 h2),
        show free v ∪ (Finset.univ.filter fun t : Fin 4 => v ∈ S t) = Finset.univ by
          ext t; simp only [free, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact (em (v ∈ S t)).symm,
        card_univ, Fintype.card_fin]
    have := hS_d2 v hv; omega
  have htot : cap 0 + cap 1 + cap 2 + cap 3 = 6 := by
    dsimp only [cap]; fin_cases a <;> fin_cases b <;> simp at hab ⊢
  have hH : ∀ C : Finset (Fin 4), (L1.filter fun v => free v ⊆ C).card ≤ ∑ t ∈ C, cap t := by
    refine hall1_4_of_bounds_ex L1 free cap hfree2 (fun _ => 4) (fun x => ?_)
      (fun x y => if x = c ∧ y = d then 2 else 3) (fun x y hxy => ?_) (by omega)
      (fun x => by rw [htot]; dsimp only [cap]; split_ifs <;> omega)
      (fun x y hxy => ?_)
    · have hfilt : (L1.filter fun v => x ∉ free v) = L1.filter fun v => v ∈ S x := by ext v; simp [free]
      rw [hfilt]
      exact (hS_mono (show x ≤ 3 by fin_cases x <;> decide)).trans hs3
    · have hfilt2 : (L1.filter fun v => x ∉ free v ∧ y ∉ free v) = P x y := by ext v; simp [free, P]
      rw [hfilt2]
      split_ifs with hxy'
      · rw [hxy'.1, hxy'.2]; exact hPcd
      · have hx2 : x ≤ 2 := by fin_cases x <;> fin_cases y <;> simp at hxy ⊢
        have hle_x : (P x y).card ≤ (L1.filter fun v => v ∈ S x).card :=
          card_le_card fun v hv => mem_filter.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.1⟩
        exact hle_x.trans ((hS_mono hx2).trans hs2)
    · rw [htot]
      by_cases hxy' : x = c ∧ y = d
      · rw [if_pos hxy']
        have hc : ¬ (c = a ∨ c = b) := (hcomp c).not.mpr (by simp)
        have hd : ¬ (d = a ∨ d = b) := (hcomp d).not.mpr (by simp)
        rw [hxy'.1, hxy'.2]; simp only [cap, hc, hd, ↓reduceIte]; omega
      · rw [if_neg hxy']
        by_cases hx : x = a ∨ x = b <;> by_cases hy : y = a ∨ y = b
        · simp only [cap, hx, hy, ↓reduceIte]; omega
        · simp only [cap, hx, hy, ↓reduceIte]; omega
        · simp only [cap, hx, hy, ↓reduceIte]; omega
        · exfalso
          have hxc := (hcomp x).not.mp hx; have hyc := (hcomp y).not.mp hy
          simp only [not_and_or, not_not] at hxc hyc
          have : x = c ∧ y = d := by
            rcases hxc with rfl | rfl <;> rcases hyc with rfl | rfl
            · exact absurd hxy (by omega)
            · exact ⟨rfl, rfl⟩
            · exact absurd hxy (by omega)
            · exact absurd hxy (by omega)
          exact hxy' this
  obtain ⟨f, hf_free, hf_cap⟩ := hall1_matching (by omega) L1 free cap hH
  exact ⟨a, b, f, hab, fun v hv => (mem_filter.mp (hf_free v hv)).2, hf_cap⟩
private lemma card_filter_bitOn4 (m : ℕ) :
    (Finset.univ.filter fun t : Fin 4 => bitOn m t.1 = true).card = popcnt 4 m := by
  rw [Finset.card_filter, Fin.sum_univ_four, popcnt]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).1 = 3 from rfl,
    List.range_succ, List.range_zero, List.countP_append, List.countP_cons, List.countP_nil]
  split_ifs <;> omega
private lemma futcnt4_eq_card (t m : ℕ) (ht : t < 4) :
    futcnt 4 t m = (Finset.univ.filter fun t' : Fin 4 => t < t'.1 ∧ bitOn m t'.1 = true).card := by
  rw [Finset.card_filter, Fin.sum_univ_four, futcnt]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).1 = 3 from rfl,
    List.range_succ, List.range_zero, List.countP_append, List.countP_cons, List.countP_nil,
    Bool.and_eq_true, decide_eq_true_eq]
  interval_cases t <;> simp only [Nat.lt_irrefl, (by decide : ¬ 1 < 0), (by decide : ¬ 2 < 0),
    (by decide : ¬ 2 < 1), (by decide : ¬ 3 < 0), (by decide : ¬ 3 < 1), (by decide : ¬ 3 < 2),
    (by decide : 0 < 1), (by decide : 0 < 2), (by decide : 0 < 3),
    (by decide : 1 < 2), (by decide : 1 < 3), (by decide : 2 < 3),
    true_and, false_and, ↓reduceIte] <;> split_ifs <;> omega
private lemma futcnt4_lt_popcnt4 (t m : ℕ) (ht : t < 4) (hb : bitOn m t = true) :
    futcnt 4 t m + 1 ≤ popcnt 4 m := by
  rw [futcnt, popcnt]
  simp only [List.range_succ, List.range_zero, List.countP_append, List.countP_cons, List.countP_nil,
    Bool.and_eq_true, decide_eq_true_eq]
  interval_cases t <;> simp only [hb, Nat.lt_irrefl, (by decide : ¬ 1 < 0), (by decide : ¬ 2 < 0),
    (by decide : ¬ 2 < 1), (by decide : ¬ 3 < 0), (by decide : ¬ 3 < 1), (by decide : ¬ 3 < 2),
    (by decide : 0 < 1), (by decide : 0 < 2), (by decide : 0 < 3),
    (by decide : 1 < 2), (by decide : 1 < 3), (by decide : 2 < 3),
    true_and, false_and, ↓reduceIte] <;> split_ifs <;> omega
set_option maxHeartbeats 400000 in
/-- Universal Phase-2 closure for Case 2A (`k = 7`, `S_6 = b₁`, `|S_0..3| ≤ 6`, `|S_4,5| ≤ 3`).
Given:
- Phase-1 sets `A4, A5` satisfying `|A5| ≤ 4`, `|A4 \ A5| ≤ 4`, `|A4| ≤ 5`, free of `S7 4`, `S7 5`;
- Heavy vertices `vs : Fin r → Fin 13` (`r ≤ 6`, injective, disjoint from `L1`) with `f45 : Fin r → ℕ`, `nd4 : Fin r → ℕ`,
  and a `Fin 4` assignment `assign : Fin r → ℕ` (bitmask in `0..15`) with per-column `cap : Fin 4 → ℕ` (`≤ 2`)
  satisfying the `capOfAcc_colAcc_sound` staircase bounds;
- Light-1 set `L1` with `fL1 : Fin 13 → Fin 4` free of `S7 (fL1 v)` and `#{v ∈ L1 | fL1 v = t} ≤ cap t`;
- Every vertex `v` with `need v > 0` covered to `≥ need v` across `Fin 4`, `A4`, `A5`;
closes `hMcore` directly via `build_precover_of_margin_counts` + `close_of_k7_iso_L3`! -/
lemma phase2_close_case2A (L L3 : Finset (Finset (Fin 13)))
    (hL3_eq : L3 = L.filter fun b => 3 ≤ b.card)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hMcore : E19Case2ACoreObstruction L L3)
    (b₁ : Finset (Fin 13)) (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (c7 : ↑L3 → Fin 7)
    (hc7 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c7 A ≠ c7 B)
    (hc7_6 : ∀ A : ↑L3, c7 A = 6 → A.1 = b₁)
    (hS7_sz : ∀ c : Fin 6, ((Finset.univ.filter fun A : ↑L3 => c7 A = ⟨c.1, by omega⟩).biUnion (·.1)).card ≤
      if c.1 < 4 then 6 else 3)
    (s_iso : Fin 13)
    (hb1_only_s : ∀ v ∈ b₁, (L3.filter fun b => v ∈ b).card ≤ 2 → v = s_iso)
    (A4 A5 : Finset (Fin 13))
    (hA4_free : ∀ v ∈ A4, v ∉ (Finset.univ.filter fun A : ↑L3 => c7 A = 4).biUnion (·.1))
    (hA5_free : ∀ v ∈ A5, v ∉ (Finset.univ.filter fun A : ↑L3 => c7 A = 5).biUnion (·.1))
    (hA5_card : A5.card ≤ 4)
    (hA4_sdiff : (A4 \ A5).card ≤ 4)
    (hA4_card : A4.card ≤ 5)
    {r : ℕ} (vs : Fin r → Fin 13) (hvs_inj : Function.Injective vs)
    (f45 : Fin r → ℕ)
    (hf45_le : ∀ i : Fin r, f45 i ≤ (if vs i ∈ A4 then 1 else 0) + (if vs i ∈ A5 then 1 else 0))
    (assign : Fin r → ℕ)
    (hassign_free : ∀ i : Fin r, ∀ t : Fin 4, bitOn (assign i) t.1 = true →
      vs i ∉ (Finset.univ.filter fun A : ↑L3 => c7 A = ⟨t.1, by omega⟩).biUnion (·.1))
    (cap : Fin 4 → ℕ)
    (hcap_stair : ∀ t : Fin 4,
      (Finset.univ.filter fun i : Fin r => bitOn (assign i) t.1 = true ∧ 1 + f45 i + futcnt 4 t.1 (assign i) = 0).card = 0 ∧
      (Finset.univ.filter fun i : Fin r => bitOn (assign i) t.1 = true ∧ 1 + f45 i + futcnt 4 t.1 (assign i) ≤ 1).card ≤ 1 ∧
      ∀ b : ℕ, 2 ≤ b →
        (Finset.univ.filter fun i : Fin r => bitOn (assign i) t.1 = true ∧ 1 + f45 i + futcnt 4 t.1 (assign i) ≤ b).card + cap t ≤ b)
    (L1 : Finset (Fin 13))
    (hL1_disj : ∀ i : Fin r, vs i ∉ L1)
    (hL1_in45 : ∀ v ∈ L1, v ∈ A4 ∨ v ∈ A5)
    (fL1 : Fin 13 → Fin 4)
    (hfL1_free : ∀ v ∈ L1, v ∉ (Finset.univ.filter fun A : ↑L3 => c7 A = ⟨(fL1 v).1, by omega⟩).biUnion (·.1))
    (hfL1_cap : ∀ t : Fin 4, (L1.filter fun v => fL1 v = t).card ≤ cap t)
    (hneed_cov : ∀ v : Fin 13,
      let d3 := (L3.filter fun b => v ∈ b).card
      let nd := (12 - 2 * d3 - if v ∈ b₁ then 1 else 0) - (if v ≠ s_iso ∧ v ∈ b₁ then 5 else 6)
      nd ≤ (if h : ∃ i : Fin r, vs i = v then popcnt 4 (assign h.choose) else if v ∈ L1 then 1 else 0) +
        (if v ∈ A4 then 1 else 0) + (if v ∈ A5 then 1 else 0))
    (hA4_pos : ∀ v ∈ A4, 0 < (12 - 2 * (L3.filter fun b => v ∈ b).card - if v ∈ b₁ then 1 else 0) - (if v ≠ s_iso ∧ v ∈ b₁ then 5 else 6))
    (hA5_pos : ∀ v ∈ A5, 0 < (12 - 2 * (L3.filter fun b => v ∈ b).card - if v ∈ b₁ then 1 else 0) - (if v ≠ s_iso ∧ v ∈ b₁ then 5 else 6))
    (hvs_pos : ∀ i : Fin r, 0 < (12 - 2 * (L3.filter fun b => vs i ∈ b).card - if vs i ∈ b₁ then 1 else 0) - (if vs i ≠ s_iso ∧ vs i ∈ b₁ then 5 else 6))
    (hL1_need2 : ∀ v ∈ L1, 2 ≤ (12 - 2 * (L3.filter fun b => v ∈ b).card - if v ∈ b₁ then 1 else 0) - (if v ≠ s_iso ∧ v ∈ b₁ then 5 else 6))
    (hf45_need : ∀ i : Fin r, f45 i + popcnt 4 (assign i) ≤
      (12 - 2 * (L3.filter fun b => vs i ∈ b).card - if vs i ∈ b₁ then 1 else 0) - (if vs i ≠ s_iso ∧ vs i ∈ b₁ then 5 else 6))
    (hA45_need2 : ∀ v ∈ A4, v ∈ A5 → 2 ≤ (12 - 2 * (L3.filter fun b => v ∈ b).card - if v ∈ b₁ then 1 else 0) - (if v ≠ s_iso ∧ v ∈ b₁ then 5 else 6)) :
    False := by
  let d3 : Fin 13 → ℕ := fun v => (L3.filter fun b => v ∈ b).card
  let S7 : Fin 7 → Finset (Fin 13) := fun c => (Finset.univ.filter fun A : ↑L3 => c7 A = c).biUnion (·.1)
  let cols : Fin 6 → Fin 7 := fun t => ⟨t.1, by omega⟩
  have hcols_inj : Function.Injective cols := fun a b h => Fin.ext (congrArg (Fin.val : Fin 7 → ℕ) h)
  let need : Fin 13 → ℕ := fun v =>
    (12 - 2 * d3 v - if v ∈ b₁ then 1 else 0) - (if v ≠ s_iso ∧ v ∈ b₁ then 5 else 6)
  have hsum6 : ∀ v : Fin 13, 0 < need v → need v + 2 * d3 v + (if v ∈ b₁ then 1 else 0) = 6 := by
    intro v hpos
    dsimp only [need] at hpos ⊢
    by_cases hvb : v ∈ b₁
    · have hd2 : d3 v ≤ 2 := by simp only [hvb, ↓reduceIte] at hpos; split_ifs at hpos <;> omega
      have hvs : v = s_iso := hb1_only_s v hvb hd2
      simp only [hvb, hvs, ne_eq, not_true_eq_false, false_and, ↓reduceIte] at hpos ⊢; omega
    · simp only [hvb, and_false, ↓reduceIte] at hpos ⊢; omega
  let A : Fin 6 → Finset (Fin 13) := fun t =>
    if ht : t.1 < 4 then
      ((Finset.univ.filter fun i : Fin r => bitOn (assign i) t.1 = true).image vs) ∪
      (L1.filter fun v => fL1 v = ⟨t.1, ht⟩)
    else if t.1 = 4 then A4 else A5
  have hA_mem4 : ∀ (t : Fin 4) (v : Fin 13), v ∈ A ⟨t.1, by omega⟩ ↔
      (∃ i : Fin r, vs i = v ∧ bitOn (assign i) t.1 = true) ∨ (v ∈ L1 ∧ fL1 v = t) := by
    intro t v
    simp only [A, dif_pos t.2, mem_union, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro (⟨i, hb, rfl⟩ | h2); exact Or.inl ⟨i, rfl, hb⟩; exact Or.inr h2
    · rintro (⟨i, rfl, hb⟩ | h2); exact Or.inl ⟨i, hb, rfl⟩; exact Or.inr h2
  have hA_4 : A 4 = A4 := by simp [A]
  have hA_5 : A 5 = A5 := by simp [A]
  have hA_pos : ∀ t : Fin 6, ∀ v ∈ A t, 0 < need v := by
    intro t v hv
    by_cases ht : t.1 < 4
    · rw [show t = ⟨t.1, by omega⟩ from rfl] at hv
      rcases (hA_mem4 ⟨t.1, ht⟩ v).mp hv with ⟨i, rfl, _⟩ | ⟨hvL, _⟩
      · exact hvs_pos i
      · exact Nat.lt_of_lt_of_le (by omega) (hL1_need2 v hvL)
    · have ht45 : t = 4 ∨ t = 5 := by have := t.2; rcases show t.1 = 4 ∨ t.1 = 5 by omega with h | h <;> [left; right] <;> exact Fin.ext h
      rcases ht45 with rfl | rfl
      · rw [hA_4] at hv; exact hA4_pos v hv
      · rw [hA_5] at hv; exact hA5_pos v hv
  have hA_free : ∀ t : Fin 6, ∀ v ∈ A t, v ∉ S7 (cols t) := by
    intro t v hv
    by_cases ht : t.1 < 4
    · rcases (hA_mem4 ⟨t.1, ht⟩ v).mp hv with ⟨i, rfl, hbit⟩ | ⟨hvL, hf⟩
      · exact hassign_free i ⟨t.1, ht⟩ hbit
      · have hfeq : (⟨(fL1 v).1, by omega⟩ : Fin 7) = cols t := Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) hf)
        change v ∉ S7 (cols t); rw [← hfeq]; exact hfL1_free v hvL
    · have ht45 : t = 4 ∨ t = 5 := by have := t.2; rcases show t.1 = 4 ∨ t.1 = 5 by omega with h | h <;> [left; right] <;> exact Fin.ext h
      rcases ht45 with rfl | rfl
      · rw [hA_4] at hv; exact hA4_free v hv
      · rw [hA_5] at hv; exact hA5_free v hv

  have hcnt_4 : ∀ v : Fin 13,
      (Finset.univ.filter fun t : Fin 4 => v ∈ A ⟨t.1, by omega⟩).card =
        if h : ∃ i : Fin r, vs i = v then popcnt 4 (assign h.choose) else if v ∈ L1 then 1 else 0 := by
    intro v
    by_cases hex : ∃ i : Fin r, vs i = v
    · rw [dif_pos hex]
      generalize hch : hex.choose = i
      have hi : vs i = v := hch ▸ hex.choose_spec
      subst hi
      have hfilt : (Finset.univ.filter fun t : Fin 4 => vs i ∈ A ⟨t.1, by omega⟩) =
          Finset.univ.filter fun t : Fin 4 => bitOn (assign i) t.1 = true := by
        ext t; simp only [mem_filter, mem_univ, true_and, hA_mem4]
        constructor
        · rintro (⟨j, hj, hb⟩ | ⟨hL, _⟩)
          · rwa [hvs_inj hj] at hb
          · exact absurd hL (hL1_disj i)
        · intro hb; exact Or.inl ⟨i, rfl, hb⟩
      rw [hfilt]; exact card_filter_bitOn4 (assign i)
    · rw [dif_neg hex]
      by_cases hvL : v ∈ L1
      · rw [if_pos hvL]
        have hfilt : (Finset.univ.filter fun t : Fin 4 => v ∈ A ⟨t.1, by omega⟩) = {fL1 v} := by
          ext t; simp only [mem_filter, mem_univ, true_and, mem_singleton, hA_mem4]
          constructor
          · rintro (⟨i, hi, _⟩ | ⟨_, hf⟩)
            · exact absurd ⟨i, hi⟩ hex
            · exact hf.symm
          · rintro rfl; exact Or.inr ⟨hvL, rfl⟩
        rw [hfilt, card_singleton]
      · rw [if_neg hvL]
        have hfilt : (Finset.univ.filter fun t : Fin 4 => v ∈ A ⟨t.1, by omega⟩) = ∅ := by
          rw [eq_empty_iff_forall_notMem]; intro t ht
          rcases (hA_mem4 t v).mp (mem_filter.mp ht).2 with ⟨i, hi, _⟩ | ⟨hL, _⟩
          · exact hex ⟨i, hi⟩
          · exact hvL hL
        rw [hfilt, card_empty]
  have hneed : ∀ v : Fin 13, need v ≤ (Finset.univ.filter fun t : Fin 6 => v ∈ A t).card := by
    intro v
    have hsplit : (Finset.univ.filter fun t : Fin 6 => v ∈ A t).card =
        (Finset.univ.filter fun t : Fin 4 => v ∈ A ⟨t.1, by omega⟩).card +
        (if v ∈ A4 then 1 else 0) + (if v ∈ A5 then 1 else 0) := by
      simp only [Finset.card_filter, Fin.sum_univ_six, Fin.sum_univ_four, hA_4, hA_5]
      rfl
    rw [hsplit, hcnt_4 v]
    exact hneed_cov v

  let margin : Fin 6 → Fin 13 → ℕ := fun t v =>
    if ht : t.1 < 4 then
      if h : ∃ i : Fin r, vs i = v then 1 + f45 h.choose + futcnt 4 t.1 (assign h.choose)
      else 2
    else if t.1 = 4 then (if v ∈ A5 then 5 else 4)
    else 4
  have hmargin : ∀ t : Fin 6, ∀ v ∈ A t,
      margin t v + (need v - 1 - (Finset.univ.filter fun t' : Fin 6 => t.1 < t'.1 ∧ v ∈ A t').card) +
        (S7 (cols t)).card + 2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card +
        (if v ∈ b₁ then 1 else 0) ≤ 12 := by
    intro t v hv
    have hpos := hA_pos t v hv
    have h6 := hsum6 v hpos
    have hsz := hS7_sz t
    rw [← hL3_eq]
    change margin t v + (need v - 1 - (Finset.univ.filter fun t' : Fin 6 => t.1 < t'.1 ∧ v ∈ A t').card) +
      (S7 (cols t)).card + 2 * d3 v + (if v ∈ b₁ then 1 else 0) ≤ 12
    by_cases ht : t.1 < 4
    · have hsz6 : (S7 (cols t)).card ≤ 6 := by simpa [S7, cols, ht] using hsz
      have hfut_ge : (if h : ∃ i : Fin r, vs i = v then f45 h.choose + futcnt 4 t.1 (assign h.choose) else 1) ≤
          (Finset.univ.filter fun t' : Fin 6 => t.1 < t'.1 ∧ v ∈ A t').card := by

        have hfut_split : (Finset.univ.filter fun t' : Fin 6 => t.1 < t'.1 ∧ v ∈ A t').card =
            (Finset.univ.filter fun t' : Fin 4 => t.1 < t'.1 ∧ v ∈ A ⟨t'.1, by omega⟩).card +
            (if v ∈ A4 then 1 else 0) + (if v ∈ A5 then 1 else 0) := by
          simp only [Finset.card_filter, Fin.sum_univ_six, Fin.sum_univ_four, hA_4, hA_5]
          have h4lt : t.1 < (4 : Fin 6).1 := ht
          have h5lt : t.1 < (5 : Fin 6).1 := by change t.1 < 5; omega
          simp only [h4lt, h5lt, true_and]; rfl
        rw [hfut_split]
        by_cases hex : ∃ i : Fin r, vs i = v
        · rw [dif_pos hex]
          generalize hch : hex.choose = i
          have hi : vs i = v := hch ▸ hex.choose_spec
          subst hi
          have h45 := hf45_le i
          have hfut4 : futcnt 4 t.1 (assign i) =
              (Finset.univ.filter fun t' : Fin 4 => t.1 < t'.1 ∧ vs i ∈ A ⟨t'.1, by omega⟩).card := by
            have hfilt : (Finset.univ.filter fun t' : Fin 4 => t.1 < t'.1 ∧ vs i ∈ A ⟨t'.1, by omega⟩) =
                Finset.univ.filter fun t' : Fin 4 => t.1 < t'.1 ∧ bitOn (assign i) t'.1 = true := by
              ext t'; simp only [mem_filter, mem_univ, true_and, hA_mem4]
              constructor
              · rintro ⟨hlt, ⟨j, hj, hb⟩ | ⟨hL, _⟩⟩
                · exact ⟨hlt, hvs_inj hj ▸ hb⟩
                · exact absurd hL (hL1_disj i)
              · rintro ⟨hlt, hb⟩; exact ⟨hlt, Or.inl ⟨i, rfl, hb⟩⟩
            rw [hfilt]; exact futcnt4_eq_card t.1 (assign i) ht
          omega
        · rw [dif_neg hex]
          rcases (hA_mem4 ⟨t.1, ht⟩ v).mp hv with ⟨i, hi, _⟩ | ⟨hvL, _⟩
          · exact absurd ⟨i, hi⟩ hex
          · rcases hL1_in45 v hvL with h4 | h5
            · simp only [h4, ↓reduceIte]; omega
            · simp only [h5, ↓reduceIte]; omega
      have hmg_le_nd : (if h : ∃ i : Fin r, vs i = v then f45 h.choose + futcnt 4 t.1 (assign h.choose) else 1) ≤ need v - 1 := by
        by_cases hex : ∃ i : Fin r, vs i = v
        · rw [dif_pos hex]
          generalize hch : hex.choose = i
          have hi : vs i = v := hch ▸ hex.choose_spec
          subst hi
          have hbit : bitOn (assign i) t.1 = true := by
            rcases (hA_mem4 ⟨t.1, ht⟩ (vs i)).mp hv with ⟨j, hj, hb⟩ | ⟨hL, _⟩
            · rwa [hvs_inj hj] at hb
            · exact absurd hL (hL1_disj i)
          have hlt_pop : futcnt 4 t.1 (assign i) + 1 ≤ popcnt 4 (assign i) :=
            futcnt4_lt_popcnt4 t.1 (assign i) ht hbit
          have hfn := hf45_need i
          change f45 i + popcnt 4 (assign i) ≤ need (vs i) at hfn
          omega
        · rw [dif_neg hex]
          rcases (hA_mem4 ⟨t.1, ht⟩ v).mp hv with ⟨i, hi, _⟩ | ⟨hvL, _⟩
          · exact absurd ⟨i, hi⟩ hex
          · have h2 := hL1_need2 v hvL; change 2 ≤ need v at h2; omega
      simp only [margin, dif_pos ht]
      by_cases hex : ∃ i : Fin r, vs i = v <;> simp only [hex, ↓reduceDIte] at hfut_ge hmg_le_nd ⊢ <;> omega
    · have ht45 : t.1 = 4 ∨ t.1 = 5 := by have := t.2; omega
      have hsz3 : (S7 (cols t)).card ≤ 3 := by simpa [S7, cols, ht] using hsz
      rcases ht45 with h4 | h5
      · have hvA4 : v ∈ A4 := by have : t = 4 := Fin.ext h4; rwa [this, hA_4] at hv
        have hfut4 : (if v ∈ A5 then 1 else 0) ≤ (Finset.univ.filter fun t' : Fin 6 => t.1 < t'.1 ∧ v ∈ A t').card := by
          simp only [Finset.card_filter, Fin.sum_univ_six, h4, hA_5]
          have h5lt : 4 < (5 : Fin 6).1 := by decide
          simp only [h5lt, true_and]; omega
        simp only [margin, dif_neg ht, if_pos h4]
        by_cases hv5 : v ∈ A5
        · have h2 := hA45_need2 v hvA4 hv5; change 2 ≤ need v at h2
          simp only [hv5, ↓reduceIte] at hfut4 ⊢; omega
        · simp only [hv5, ↓reduceIte] at hfut4 ⊢; omega
      · simp only [margin, dif_neg ht, if_neg (by omega : ¬ t.1 = 4)]
        omega
  have hcnt : ∀ t : Fin 6, ∀ b : ℕ, ((A t).filter fun v => margin t v ≤ b).card ≤ b := by
    intro t b
    by_cases ht : t.1 < 4
    · let t4 : Fin 4 := ⟨t.1, ht⟩
      obtain ⟨h0, h1, h2⟩ := hcap_stair t4
      have hAeq : A t = ((Finset.univ.filter fun i : Fin r => bitOn (assign i) t4.1 = true).image vs) ∪
          (L1.filter fun v => fL1 v = t4) := by simp [A, ht, t4]
      have hdisj : Disjoint ((Finset.univ.filter fun i : Fin r => bitOn (assign i) t4.1 = true).image vs)
          (L1.filter fun v => fL1 v = t4) :=
        disjoint_left.mpr fun v hv1 hv2 => by
          obtain ⟨i, _, rfl⟩ := mem_image.mp hv1
          exact hL1_disj i (mem_filter.mp hv2).1
      rw [hAeq, filter_union, card_union_of_disjoint (hdisj.mono (filter_subset _ _) (filter_subset _ _))]
      have hcard_hi : (((Finset.univ.filter fun i : Fin r => bitOn (assign i) t4.1 = true).image vs).filter fun v => margin t v ≤ b).card =
          (Finset.univ.filter fun i : Fin r => bitOn (assign i) t4.1 = true ∧ 1 + f45 i + futcnt 4 t4.1 (assign i) ≤ b).card := by
        refine Finset.card_bij (fun v _ => (mem_image.mp (mem_filter.mp ‹_›).1).choose) ?_ ?_ ?_
        · intro v hv
          obtain ⟨himg, hmg⟩ := mem_filter.mp hv
          obtain ⟨hbi, hvs_eq⟩ := (mem_image.mp himg).choose_spec
          have hex : ∃ i : Fin r, vs i = v := ⟨_, hvs_eq⟩
          have hch : hex.choose = (mem_image.mp himg).choose := hvs_inj (hex.choose_spec.trans hvs_eq.symm)
          simp only [margin, dif_pos ht, dif_pos hex, hch] at hmg
          exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hbi).2, hmg⟩
        · intro v₁ hv₁ v₂ hv₂ heq
          have h1 := (mem_image.mp (mem_filter.mp hv₁).1).choose_spec.2
          have h2 := (mem_image.mp (mem_filter.mp hv₂).1).choose_spec.2
          rw [← h1, ← h2, heq]
        · intro i hi
          obtain ⟨_, hbit, hmg⟩ := mem_filter.mp hi
          have hmem : vs i ∈ ((Finset.univ.filter fun j : Fin r => bitOn (assign j) t4.1 = true).image vs).filter
              (fun v => margin t v ≤ b) := by
            refine mem_filter.mpr ⟨mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hbit⟩, rfl⟩, ?_⟩
            have hex : ∃ j : Fin r, vs j = vs i := ⟨i, rfl⟩
            have hch : hex.choose = i := hvs_inj hex.choose_spec
            simp only [margin, dif_pos ht, dif_pos hex, hch]; exact hmg
          exact ⟨vs i, hmem, hvs_inj (mem_image.mp (mem_filter.mp hmem).1).choose_spec.2⟩
      rw [hcard_hi]
      by_cases hb0 : b = 0
      · subst hb0
        have hl0 : ((L1.filter fun v => fL1 v = t4).filter fun v => margin t v ≤ 0).card = 0 := by
          rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro v hv
          obtain ⟨hv1, hmg⟩ := mem_filter.mp hv
          have hno : ¬ ∃ i : Fin r, vs i = v := fun ⟨i, hi⟩ => hL1_disj i (hi ▸ (mem_filter.mp hv1).1)
          simp only [margin, dif_pos ht, dif_neg hno] at hmg; omega
        have hsub0 : (Finset.univ.filter fun i : Fin r => bitOn (assign i) t4.1 = true ∧ 1 + f45 i + futcnt 4 t4.1 (assign i) ≤ 0) ⊆
            (Finset.univ.filter fun i : Fin r => bitOn (assign i) t4.1 = true ∧ 1 + f45 i + futcnt 4 t4.1 (assign i) = 0) :=
          fun i hi => by obtain ⟨_, hb, hle⟩ := mem_filter.mp hi; exact mem_filter.mpr ⟨mem_univ _, hb, by omega⟩
        have hh0 := Nat.eq_zero_of_le_zero ((card_le_card hsub0).trans (le_of_eq h0))
        omega
      · by_cases hb1 : b = 1
        · subst hb1
          have hl0 : ((L1.filter fun v => fL1 v = t4).filter fun v => margin t v ≤ 1).card = 0 := by
            rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro v hv
            obtain ⟨hv1, hmg⟩ := mem_filter.mp hv
            have hno : ¬ ∃ i : Fin r, vs i = v := fun ⟨i, hi⟩ => hL1_disj i (hi ▸ (mem_filter.mp hv1).1)
            simp only [margin, dif_pos ht, dif_neg hno] at hmg; omega
          omega
        · have hl_le : ((L1.filter fun v => fL1 v = t4).filter fun v => margin t v ≤ b).card ≤ cap t4 :=
            (card_le_card (filter_subset _ _)).trans (hfL1_cap t4)
          have h2b := h2 b (by omega)
          omega
    · have ht45 : t.1 = 4 ∨ t.1 = 5 := by have := t.2; omega
      rcases ht45 with h4 | h5
      · have hAt : A t = A4 := by have : t = 4 := Fin.ext h4; rw [this, hA_4]
        rw [hAt]
        by_cases hb4 : b < 4
        · have hemp : (A4.filter fun v => margin t v ≤ b) = ∅ := by
            rw [eq_empty_iff_forall_notMem]; intro v hv
            have hmg := (mem_filter.mp hv).2
            simp only [margin, dif_neg ht, if_pos h4] at hmg; split_ifs at hmg <;> omega
          rw [hemp, card_empty]; omega
        · by_cases hb4' : b = 4
          · subst hb4'
            have hsub : (A4.filter fun v => margin t v ≤ 4) ⊆ A4 \ A5 := fun v hv => by
              obtain ⟨hv4, hmg⟩ := mem_filter.mp hv
              simp only [margin, dif_neg ht, if_pos h4] at hmg
              refine mem_sdiff.mpr ⟨hv4, fun hv5 => ?_⟩
              rw [if_pos hv5] at hmg; omega
            exact (card_le_card hsub).trans hA4_sdiff
          · exact ((card_le_card (filter_subset _ _)).trans hA4_card).trans (by omega)
      · have hAt : A t = A5 := by have : t = 5 := Fin.ext h5; rw [this, hA_5]
        rw [hAt]
        by_cases hb4 : b < 4
        · have hemp : (A5.filter fun v => margin t v ≤ b) = ∅ := by
            rw [eq_empty_iff_forall_notMem]; intro v hv
            have hmg := (mem_filter.mp hv).2
            simp only [margin, dif_neg ht, if_neg (by omega : ¬ t.1 = 4)] at hmg; omega
          rw [hemp, card_empty]; omega
        · exact ((card_le_card (filter_subset _ _)).trans hA5_card).trans (by omega)
  obtain ⟨N0, hN0_sub, hN0_match, hN0_disjS, hN0_pdisj, hN0_empty, hN0_cov⟩ :=
    build_precover_of_margin_counts L hsize hlin hcov b₁ hb₁L hb₁4 hb3 S7 cols hcols_inj need A hA_free hneed margin hmargin hcnt
  have hN0_6 : N0 6 = ∅ := hN0_empty 6 (fun t h => by have := congrArg Fin.val h; dsimp [cols] at this; have := t.2; omega)
  have hrem_le : ∀ v : Fin 13,
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤
        if v ≠ s_iso ∧ v ∈ b₁ then 5 else 6 := by
    intro v
    have hdeg := deg_eq_12_n4_one L hsize hlin hcov b₁ hb₁L hb₁4 hb3 v
    rw [← hL3_eq] at hdeg
    have hcov_v := hN0_cov v
    have hsplit : ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card +
        ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N0).card =
        (L.filter fun e => e.card = 2 ∧ v ∈ e).card := card_sdiff_add_card_inter _ _
    dsimp only [need, d3] at hcov_v
    by_cases hvb : v ∈ b₁ <;> by_cases hcond : v ≠ s_iso ∧ v ∈ b₁ <;>
      simp only [hvb, hcond, ↓reduceIte] at hcov_v hdeg ⊢ <;> omega
  have hP6 : ∀ v : Fin 13, ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤ 6 := fun v => by
    have hv := hrem_le v; split_ifs at hv
    · exact hv.trans (by decide)
    · exact hv
  have hP5 : ∀ v : Fin 13, v ≠ s_iso → v ∈ b₁ ∪ b₁ →
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤ 5 := fun v hne hvu => by
    rw [union_idempotent] at hvu
    have h := hrem_le v; rwa [if_pos ⟨hne, hvu⟩] at h
  exact close_of_k7_iso_L3 L L3 hL3_eq hsize hlin hcov b₁ b₁ hb₁L hb₁4 hb3 hMcore c7 hc7
    (fun A h => Or.inl (hc7_6 A h)) N0 hN0_sub hN0_match hN0_disjS hN0_pdisj hN0_6 s_iso hP6 hP5
end E19H3Case2ABridge
end

section
open Finset
open scoped Classical
open E19H3Bal6Engine E19H3Proof  E19H3SmallCases
open E19H3Case2ATables E19H3Case2A E19H3Case2AExtra E19H3Case2ABridge
namespace E19H3Case2AMain

private lemma exists_subset_card {α : Type*} (S : Finset α) (k : ℕ) (hk : k ≤ S.card) :
    ∃ A ⊆ S, A.card = k :=
  Finset.exists_subset_card_eq hk

lemma build_phase1_sets
    (H0 H4 H5 Hrest D4 D5 D0 : Finset (Fin 13))
    (s_iso : Fin 13) (s5 s4 a4i a5i a0i z : ℕ)
    (hs5_le1 : s5 ≤ 1) (hs4_le1 : s4 ≤ 1)
    (hH_disj : Pairwise fun i j : Fin 7 => Disjoint
      (match i.1 with | 0 => H0 | 1 => H4 | 2 => H5 | 3 => Hrest | 4 => D4 | 5 => D5 | _ => D0)
      (match j.1 with | 0 => H0 | 1 => H4 | 2 => H5 | 3 => Hrest | 4 => D4 | 5 => D5 | _ => D0))
    (hs_disj : ∀ i : Fin 7, s_iso ∉ (match i.1 with | 0 => H0 | 1 => H4 | 2 => H5 | 3 => Hrest | 4 => D4 | 5 => D5 | _ => D0))
    (ha4i : a4i ≤ D4.card) (ha5i : a5i ≤ D5.card) (ha0i : a0i ≤ D0.card)
    (hrem5 : H0.card + H4.card + Hrest.card + s5 + a4i ≤ 4)
    (hrem4o : H5.card + (if s4 = 1 ∧ s5 = 0 then 1 else 0) + a5i ≤ 4)
    (hrem4t : H0.card + H5.card + Hrest.card + s4 + a5i ≤ 5)
    (ha0i_fit : a0i ≤ (4 - (H0.card + H4.card + Hrest.card + s5 + a4i)) +
      min (4 - (H5.card + (if s4 = 1 ∧ s5 = 0 then 1 else 0) + a5i))
          (5 - (H0.card + H5.card + Hrest.card + s4 + a5i)))
    (hz_le : z ≤ min a0i (min (4 - (H0.card + H4.card + Hrest.card + s5 + a4i))
      ((5 - (H0.card + H5.card + Hrest.card + s4 + a5i)) -
        (a0i - (4 - (H0.card + H4.card + Hrest.card + s5 + a4i)))))) :
    ∃ (A4 A5 L1 K4 K5 K0 D4i D5i D0b : Finset (Fin 13)),
      D4i ⊆ D4 ∧ D4i.card = a4i ∧ K4 = D4 \ D4i ∧
      D5i ⊆ D5 ∧ D5i.card = a5i ∧ K5 = D5 \ D5i ∧
      K0 ⊆ D0 ∧ K0.card = D0.card - a0i ∧
      D0b ⊆ D0 \ K0 ∧ D0b.card = z ∧
      L1 = D4i ∪ D5i ∪ ((D0 \ K0) \ D0b) ∧
      L1.card = a4i + a5i + (a0i - z) ∧
      A5.card ≤ 4 ∧ (A4 \ A5).card ≤ 4 ∧ A4.card ≤ 5 ∧
      A5 ⊆ H0 ∪ H4 ∪ Hrest ∪ (if s5 = 1 then {s_iso} else ∅) ∪ D4i ∪ (D0 \ K0) ∧
      A4 ⊆ H0 ∪ H5 ∪ Hrest ∪ (if s4 = 1 then {s_iso} else ∅) ∪ D5i ∪ (D0 \ K0) ∧
      (∀ v ∈ H0 ∪ Hrest, v ∈ A4 ∧ v ∈ A5) ∧
      (∀ v ∈ H4, v ∈ A5 ∧ v ∉ A4) ∧
      (∀ v ∈ H5, v ∈ A4 ∧ v ∉ A5) ∧
      (s5 = 1 → s_iso ∈ A5) ∧ (s4 = 1 → s_iso ∈ A4) ∧
      (s5 = 0 → s_iso ∉ A5) ∧ (s4 = 0 → s_iso ∉ A4) ∧
      (∀ v ∈ L1, v ∈ A4 ∨ v ∈ A5) ∧
      (∀ v ∈ D0b, v ∈ A4 ∧ v ∈ A5) ∧
      (∀ v ∈ K4 ∪ K5 ∪ K0, v ∉ A4 ∧ v ∉ A5) := by
  let r5l := 4 - (H0.card + H4.card + Hrest.card + s5 + a4i)
  let r4o := min (4 - (H5.card + (if s4 = 1 ∧ s5 = 0 then 1 else 0) + a5i))
      (5 - (H0.card + H5.card + Hrest.card + s4 + a5i))
  obtain ⟨D4i, hD4i_sub, hD4i_card⟩ := exists_subset_card D4 a4i ha4i
  obtain ⟨D5i, hD5i_sub, hD5i_card⟩ := exists_subset_card D5 a5i ha5i
  obtain ⟨D0i, hD0i_sub, hD0i_card⟩ := exists_subset_card D0 a0i ha0i
  obtain ⟨D0_5, hD05_sub, hD05_card⟩ := exists_subset_card D0i (min a0i r5l) (by rw [hD0i_card]; exact Nat.min_le_left _ _)
  obtain ⟨D0b, hD0b_sub, hD0b_card⟩ := exists_subset_card D0_5 z (by rw [hD05_card]; omega)
  let K4 := D4 \ D4i
  let K5 := D5 \ D5i
  let K0 := D0 \ D0i
  let D0_4o := D0i \ D0_5
  let sSet5 : Finset (Fin 13) := if s5 = 1 then {s_iso} else ∅
  let sSet4 : Finset (Fin 13) := if s4 = 1 then {s_iso} else ∅
  let A5 := H0 ∪ H4 ∪ Hrest ∪ sSet5 ∪ D4i ∪ D0_5
  let A4 := H0 ∪ H5 ∪ Hrest ∪ sSet4 ∪ D5i ∪ D0_4o ∪ D0b
  let L1 := D4i ∪ D5i ∪ (D0i \ D0b)
  have hD0_eq : D0 \ K0 = D0i := Finset.sdiff_sdiff_eq_self hD0i_sub
  have hd_pair : ∀ i j : Fin 7, i ≠ j → Disjoint
      (match i.1 with | 0 => H0 | 1 => H4 | 2 => H5 | 3 => Hrest | 4 => D4 | 5 => D5 | _ => D0)
      (match j.1 with | 0 => H0 | 1 => H4 | 2 => H5 | 3 => Hrest | 4 => D4 | 5 => D5 | _ => D0) :=
    fun i j hij => hH_disj hij
  have hD4i_D5i : Disjoint D4i D5i := (hd_pair 4 5 (by decide)).mono hD4i_sub hD5i_sub
  have hD4i_D0i : Disjoint D4i D0i := (hd_pair 4 6 (by decide)).mono hD4i_sub hD0i_sub
  have hD5i_D0i : Disjoint D5i D0i := (hd_pair 5 6 (by decide)).mono hD5i_sub hD0i_sub
  have hL1_card : L1.card = a4i + a5i + (a0i - z) := by
    have hd1 : Disjoint D4i D5i := hD4i_D5i
    have hd2 : Disjoint (D4i ∪ D5i) (D0i \ D0b) :=
      disjoint_union_left.mpr ⟨hD4i_D0i.mono_right sdiff_subset, hD5i_D0i.mono_right sdiff_subset⟩
    rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1, hD4i_card, hD5i_card,
      card_sdiff_of_subset (hD0b_sub.trans hD05_sub), hD0i_card, hD0b_card]
  have hs5_card : sSet5.card = s5 := by dsimp only [sSet5]; split_ifs with h <;> simp [h] <;> omega
  have hs4_card : sSet4.card = s4 := by dsimp only [sSet4]; split_ifs with h <;> simp [h] <;> omega
  have hA5_card : A5.card ≤ 4 := by
    have h1 : A5.card ≤ H0.card + H4.card + Hrest.card + sSet5.card + D4i.card + D0_5.card := by
      dsimp only [A5]
      calc (H0 ∪ H4 ∪ Hrest ∪ sSet5 ∪ D4i ∪ D0_5).card
          ≤ (H0 ∪ H4 ∪ Hrest ∪ sSet5 ∪ D4i).card + D0_5.card := card_union_le _ _
        _ ≤ (H0 ∪ H4 ∪ Hrest ∪ sSet5).card + D4i.card + D0_5.card := by have := card_union_le (H0 ∪ H4 ∪ Hrest ∪ sSet5) D4i; omega
        _ ≤ (H0 ∪ H4 ∪ Hrest).card + sSet5.card + D4i.card + D0_5.card := by have := card_union_le (H0 ∪ H4 ∪ Hrest) sSet5; omega
        _ ≤ (H0 ∪ H4).card + Hrest.card + sSet5.card + D4i.card + D0_5.card := by have := card_union_le (H0 ∪ H4) Hrest; omega
        _ ≤ H0.card + H4.card + Hrest.card + sSet5.card + D4i.card + D0_5.card := by have := card_union_le H0 H4; omega
    rw [hs5_card, hD4i_card, hD05_card] at h1; dsimp only [r5l] at h1; omega
  have hD04o_card : D0_4o.card = a0i - min a0i r5l := by
    rw [card_sdiff_of_subset hD05_sub, hD0i_card, hD05_card]
  have hA4_sdiff : (A4 \ A5).card ≤ 4 := by
    let sOnly : Finset (Fin 13) := if s4 = 1 ∧ s5 = 0 then {s_iso} else ∅
    have hsOnly_card : sOnly.card = if s4 = 1 ∧ s5 = 0 then 1 else 0 := by dsimp only [sOnly]; split_ifs <;> simp
    have hsub : A4 \ A5 ⊆ H5 ∪ sOnly ∪ D5i ∪ D0_4o := by
      intro v hv
      obtain ⟨hv4, hv5⟩ := mem_sdiff.mp hv
      dsimp only [A4] at hv4
      simp only [mem_union] at hv4 ⊢
      rcases hv4 with (((((h | h) | h) | h) | h) | h) | h
      · exact absurd (by simp [A5, h]) hv5
      · exact Or.inl (Or.inl (Or.inl h))
      · exact absurd (by simp [A5, h]) hv5
      · by_cases h45 : s4 = 1 ∧ s5 = 0
        · exact Or.inl (Or.inl (Or.inr (by dsimp only [sOnly]; rw [if_pos h45]; dsimp only [sSet4] at h; rw [if_pos h45.1] at h; exact h)))
        · exfalso; dsimp only [sSet4] at h; split_ifs at h with hs4'
          · have hs5' : s5 = 1 := by omega
            have hvs : v = s_iso := mem_singleton.mp h
            exact hv5 (by simp [A5, sSet5, hs5', hvs])
          · exact notMem_empty v h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
      · exact absurd (by simp [A5, hD0b_sub h]) hv5
    have h1 : (H5 ∪ sOnly ∪ D5i ∪ D0_4o).card ≤ H5.card + sOnly.card + D5i.card + D0_4o.card := by
      calc (H5 ∪ sOnly ∪ D5i ∪ D0_4o).card
          ≤ (H5 ∪ sOnly ∪ D5i).card + D0_4o.card := card_union_le _ _
        _ ≤ (H5 ∪ sOnly).card + D5i.card + D0_4o.card := by have := card_union_le (H5 ∪ sOnly) D5i; omega
        _ ≤ H5.card + sOnly.card + D5i.card + D0_4o.card := by have := card_union_le H5 sOnly; omega
    have h2 := (card_le_card hsub).trans h1
    rw [hsOnly_card, hD5i_card, hD04o_card] at h2
    dsimp only [r5l] at h2; omega
  have hA4_card : A4.card ≤ 5 := by
    have h1 : A4.card ≤ H0.card + H5.card + Hrest.card + sSet4.card + D5i.card + D0_4o.card + D0b.card := by
      dsimp only [A4]
      calc (H0 ∪ H5 ∪ Hrest ∪ sSet4 ∪ D5i ∪ D0_4o ∪ D0b).card
          ≤ (H0 ∪ H5 ∪ Hrest ∪ sSet4 ∪ D5i ∪ D0_4o).card + D0b.card := card_union_le _ _
        _ ≤ (H0 ∪ H5 ∪ Hrest ∪ sSet4 ∪ D5i).card + D0_4o.card + D0b.card := by have := card_union_le (H0 ∪ H5 ∪ Hrest ∪ sSet4 ∪ D5i) D0_4o; omega
        _ ≤ (H0 ∪ H5 ∪ Hrest ∪ sSet4).card + D5i.card + D0_4o.card + D0b.card := by have := card_union_le (H0 ∪ H5 ∪ Hrest ∪ sSet4) D5i; omega
        _ ≤ (H0 ∪ H5 ∪ Hrest).card + sSet4.card + D5i.card + D0_4o.card + D0b.card := by have := card_union_le (H0 ∪ H5 ∪ Hrest) sSet4; omega
        _ ≤ (H0 ∪ H5).card + Hrest.card + sSet4.card + D5i.card + D0_4o.card + D0b.card := by have := card_union_le (H0 ∪ H5) Hrest; omega
        _ ≤ H0.card + H5.card + Hrest.card + sSet4.card + D5i.card + D0_4o.card + D0b.card := by have := card_union_le H0 H5; omega
    rw [hs4_card, hD5i_card, hD04o_card, hD0b_card] at h1
    dsimp only [r5l] at h1; omega
  have hnot_in : ∀ (i j : Fin 7) (v : Fin 13), i ≠ j →
      v ∈ (match i.1 with | 0 => H0 | 1 => H4 | 2 => H5 | 3 => Hrest | 4 => D4 | 5 => D5 | _ => D0) →
      v ∉ (match j.1 with | 0 => H0 | 1 => H4 | 2 => H5 | 3 => Hrest | 4 => D4 | 5 => D5 | _ => D0) :=
    fun i j v hij hv => disjoint_left.mp (hd_pair i j hij) hv
  refine ⟨A4, A5, L1, K4, K5, K0, D4i, D5i, D0b, hD4i_sub, hD4i_card, rfl, hD5i_sub, hD5i_card, rfl,
    sdiff_subset, by rw [card_sdiff_of_subset hD0i_sub, hD0i_card], by rw [hD0_eq]; exact hD0b_sub.trans hD05_sub, hD0b_card,
    by rw [hD0_eq], hL1_card, hA5_card, hA4_sdiff, hA4_card, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv; dsimp only [A5] at hv; rw [hD0_eq]; simp only [mem_union] at hv ⊢
    rcases hv with ((((h | h) | h) | h) | h) | h
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr (hD05_sub h)
  · intro v hv; dsimp only [A4] at hv; rw [hD0_eq]; simp only [mem_union] at hv ⊢
    rcases hv with (((((h | h) | h) | h) | h) | h) | h
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr (mem_sdiff.mp h).1
    · exact Or.inr (hD05_sub (hD0b_sub h))
  · intro v hv; rcases mem_union.mp hv with h0 | hr
    · exact ⟨by simp [A4, h0], by simp [A5, h0]⟩
    · exact ⟨by simp [A4, hr], by simp [A5, hr]⟩
  · intro v hv; refine ⟨by simp [A5, hv], ?_⟩
    dsimp only [A4]; simp only [mem_union, not_or]
    refine ⟨⟨⟨⟨⟨⟨hnot_in 1 0 v (by decide) hv, hnot_in 1 2 v (by decide) hv⟩, hnot_in 1 3 v (by decide) hv⟩, ?_⟩,
      fun h => hnot_in 1 5 v (by decide) hv (hD5i_sub h)⟩,
      fun h => hnot_in 1 6 v (by decide) hv (hD0i_sub (mem_sdiff.mp h).1)⟩,
      fun h => hnot_in 1 6 v (by decide) hv (hD0i_sub (hD05_sub (hD0b_sub h)))⟩
    dsimp only [sSet4]; split_ifs
    · intro h; exact hs_disj 1 (mem_singleton.mp h ▸ hv)
    · exact notMem_empty v
  · intro v hv; refine ⟨by simp [A4, hv], ?_⟩
    dsimp only [A5]; simp only [mem_union, not_or]
    refine ⟨⟨⟨⟨⟨hnot_in 2 0 v (by decide) hv, hnot_in 2 1 v (by decide) hv⟩, hnot_in 2 3 v (by decide) hv⟩, ?_⟩,
      fun h => hnot_in 2 4 v (by decide) hv (hD4i_sub h)⟩,
      fun h => hnot_in 2 6 v (by decide) hv (hD0i_sub (hD05_sub h))⟩
    dsimp only [sSet5]; split_ifs
    · intro h; exact hs_disj 2 (mem_singleton.mp h ▸ hv)
    · exact notMem_empty v
  · intro h; simp [A5, sSet5, h]
  · intro h; simp [A4, sSet4, h]
  · intro h; dsimp only [A5, sSet5]; rw [if_neg (by omega)]; simp only [mem_union, not_or]
    exact ⟨⟨⟨⟨⟨hs_disj 0, hs_disj 1⟩, hs_disj 3⟩, notMem_empty _⟩, fun hm => hs_disj 4 (hD4i_sub hm)⟩,
      fun hm => hs_disj 6 (hD0i_sub (hD05_sub hm))⟩
  · intro h; dsimp only [A4, sSet4]; rw [if_neg (by omega)]; simp only [mem_union, not_or]
    exact ⟨⟨⟨⟨⟨⟨hs_disj 0, hs_disj 2⟩, hs_disj 3⟩, notMem_empty _⟩, fun hm => hs_disj 5 (hD5i_sub hm)⟩,
      fun hm => hs_disj 6 (hD0i_sub (mem_sdiff.mp hm).1)⟩, fun hm => hs_disj 6 (hD0i_sub (hD05_sub (hD0b_sub hm)))⟩
  · intro v hv; dsimp only [L1] at hv; simp only [mem_union] at hv
    rcases hv with (h4 | h5) | h0
    · exact Or.inr (by simp [A5, h4])
    · exact Or.inl (by simp [A4, h5])
    · by_cases h5' : v ∈ D0_5
      · exact Or.inr (by simp [A5, h5'])
      · exact Or.inl (by simp [A4, D0_4o, (mem_sdiff.mp h0).1, h5'])
  · intro v hv; exact ⟨by simp [A4, hv], by simp [A5, hD0b_sub hv]⟩
  · intro v hv
    simp only [mem_union] at hv
    have hnot4 : v ∉ A4 := by
      dsimp only [A4]; simp only [mem_union, not_or]
      rcases hv with (h4 | h5) | h0
      · obtain ⟨hv4, _⟩ := mem_sdiff.mp h4
        refine ⟨⟨⟨⟨⟨⟨hnot_in 4 0 v (by decide) hv4, hnot_in 4 2 v (by decide) hv4⟩, hnot_in 4 3 v (by decide) hv4⟩, ?_⟩,
          fun h => hnot_in 4 5 v (by decide) hv4 (hD5i_sub h)⟩,
          fun h => hnot_in 4 6 v (by decide) hv4 (hD0i_sub (mem_sdiff.mp h).1)⟩,
          fun h => hnot_in 4 6 v (by decide) hv4 (hD0i_sub (hD05_sub (hD0b_sub h)))⟩
        dsimp only [sSet4]; split_ifs
        · intro h; exact hs_disj 4 (mem_singleton.mp h ▸ hv4)
        · exact notMem_empty v
      · obtain ⟨hv5, hnv5⟩ := mem_sdiff.mp h5
        refine ⟨⟨⟨⟨⟨⟨hnot_in 5 0 v (by decide) hv5, hnot_in 5 2 v (by decide) hv5⟩, hnot_in 5 3 v (by decide) hv5⟩, ?_⟩,
          hnv5⟩, fun h => hnot_in 5 6 v (by decide) hv5 (hD0i_sub (mem_sdiff.mp h).1)⟩,
          fun h => hnot_in 5 6 v (by decide) hv5 (hD0i_sub (hD05_sub (hD0b_sub h)))⟩
        dsimp only [sSet4]; split_ifs
        · intro h; exact hs_disj 5 (mem_singleton.mp h ▸ hv5)
        · exact notMem_empty v
      · obtain ⟨hv0, hnv0⟩ := mem_sdiff.mp h0
        refine ⟨⟨⟨⟨⟨⟨hnot_in 6 0 v (by decide) hv0, hnot_in 6 2 v (by decide) hv0⟩, hnot_in 6 3 v (by decide) hv0⟩, ?_⟩,
          fun h => hnot_in 6 5 v (by decide) hv0 (hD5i_sub h)⟩,
          fun h => hnv0 (mem_sdiff.mp h).1⟩, fun h => hnv0 (hD05_sub (hD0b_sub h))⟩
        dsimp only [sSet4]; split_ifs
        · intro h; exact hs_disj 6 (mem_singleton.mp h ▸ hv0)
        · exact notMem_empty v
    have hnot5 : v ∉ A5 := by
      dsimp only [A5]; simp only [mem_union, not_or]
      rcases hv with (h4 | h5) | h0
      · obtain ⟨hv4, hnv4⟩ := mem_sdiff.mp h4
        refine ⟨⟨⟨⟨⟨hnot_in 4 0 v (by decide) hv4, hnot_in 4 1 v (by decide) hv4⟩, hnot_in 4 3 v (by decide) hv4⟩, ?_⟩,
          hnv4⟩, fun h => hnot_in 4 6 v (by decide) hv4 (hD0i_sub (hD05_sub h))⟩
        dsimp only [sSet5]; split_ifs
        · intro h; exact hs_disj 4 (mem_singleton.mp h ▸ hv4)
        · exact notMem_empty v
      · obtain ⟨hv5, _⟩ := mem_sdiff.mp h5
        refine ⟨⟨⟨⟨⟨hnot_in 5 0 v (by decide) hv5, hnot_in 5 1 v (by decide) hv5⟩, hnot_in 5 3 v (by decide) hv5⟩, ?_⟩,
          fun h => hnot_in 5 4 v (by decide) hv5 (hD4i_sub h)⟩,
          fun h => hnot_in 5 6 v (by decide) hv5 (hD0i_sub (hD05_sub h))⟩
        dsimp only [sSet5]; split_ifs
        · intro h; exact hs_disj 5 (mem_singleton.mp h ▸ hv5)
        · exact notMem_empty v
      · obtain ⟨hv0, hnv0⟩ := mem_sdiff.mp h0
        refine ⟨⟨⟨⟨⟨hnot_in 6 0 v (by decide) hv0, hnot_in 6 1 v (by decide) hv0⟩, hnot_in 6 3 v (by decide) hv0⟩, ?_⟩,
          fun h => hnot_in 6 4 v (by decide) hv0 (hD4i_sub h)⟩,
          fun h => hnv0 (hD05_sub h)⟩
        dsimp only [sSet5]; split_ifs
        · intro h; exact hs_disj 6 (mem_singleton.mp h ▸ hv0)
        · exact notMem_empty v
    exact ⟨hnot4, hnot5⟩
private lemma walk2A_eq_some_nil {ws : List Nat} (h : walk2AOk ws = true) : walk2A ws = some [] := by
  unfold walk2AOk at h
  cases hw : walk2A ws with
  | none => rw [hw] at h; cases h
  | some rem => cases rem with | nil => rfl | cons _ _ => rw [hw] at h; cases h
private lemma walk2AExtra_eq_some_nil {ws : List Nat} (h : walk2AExtraOk ws = true) : walk2AExtra ws = some [] := by
  unfold walk2AExtraOk at h
  cases hw : walk2AExtra ws with
  | none => rw [hw] at h; cases h
  | some rem => cases rem with | nil => rfl | cons _ _ => rw [hw] at h; cases h

lemma walk2A_lookup (sm hd0 km b0 b1 b2 b3 hvs kov kb1 kb2 kl1 sumS sl : ℕ)
    (hkeep : keepProfile sm km (hd0 + km + b0 + b1 + b2 + b3) = true)
    (hsm : sm < 3) (hhd0 : hd0 < 2) (hkm : km < 4)
    (h43 : 4 * hd0 + 3 * km ≤ (if sm = 2 then 15 else 16))
    (hb : b0 + b1 + b2 + b3 ≤ ((if sm = 2 then 15 else 16) - 4 * hd0 - 3 * km) / 3)
    (hhvs : hvs < 2) (hkov : kov < 3 - hvs)
    (hkl2 : 4 * hd0 + 3 * (km + b0 + b1 + b2 + b3) + 2 * (hvs + kov) ≤ (if sm = 2 then 15 else 16))
    (hkl1 : kl1 ≤ ((if sm = 2 then 15 else 16) - (4 * hd0 + 3 * (km + b0 + b1 + b2 + b3)) - 2 * (hvs + kov)) / 2)
    (hbest : let odLb := 4 * hd0 + 3 * (km + b0 + b1 + b2 + b3) + 2 * (hvs + kov) + 2 * kl1
      let r := bestIn45 sm (hd0 + km + b0 + b1 + b2 + b3) km hvs kov kl1 odLb (if sm = 2 then 15 else 16)
      r.1 ≠ 99 ∧ sumS = 2 * kl1 - r.1 ∧ sl = r.2 - 1)
    (hkb : (kov = 0 ∧ kb1 = 4 ∧ kb2 = 4) ∨ (kov = 1 ∧ kb1 < 4 ∧ kb2 = 4) ∨ (kov = 2 ∧ kb1 < 4 ∧ kb1 ≤ kb2 ∧ kb2 < 4))
    (hbt_sl : let bt0 := b0 + (if kb1 = 0 then 1 else 0) + (if kb2 = 0 then 1 else 0)
      let bt1 := b1 + (if kb1 = 1 then 1 else 0) + (if kb2 = 1 then 1 else 0)
      let bt2 := b2 + (if kb1 = 2 then 1 else 0) + (if kb2 = 2 then 1 else 0)
      let bt3 := b3 + (if kb1 = 3 then 1 else 0) + (if kb2 = 3 then 1 else 0)
      (bt0 - 4) + (bt1 - 4) + (bt2 - 4) + (bt3 - 4) ≤ sl) :
    ∃ w : ℕ, check2AProf sm hd0 km b0 b1 b2 b3 hvs kov kb1 kb2 kl1 sumS sl w = true := by
  have hok := walk2A_eq_some_nil walk2A_ok
  generalize wit2AList = ws0 at hok
  unfold walk2A at hok
  obtain ⟨_, _, h1⟩ := walkFrom_sound 0 3 _ _ _ hok sm (Nat.zero_le _) (by omega)
  obtain ⟨_, _, h2⟩ := walkFrom_sound 0 2 _ _ _ h1 hd0 (Nat.zero_le _) (by omega)
  obtain ⟨_, _, h3⟩ := walkFrom_sound 0 4 _ _ _ h2 km (Nat.zero_le _) (by omega)
  have hmaxOd : (if Nat.beq sm 2 then 15 else 16) = if sm = 2 then 15 else 16 := by simp [Nat.beq_eq]
  rw [hmaxOd] at h3
  have h43b : Nat.ble (4 * hd0 + 3 * km) (if sm = 2 then 15 else 16) = true := Nat.ble_eq.mpr h43
  have hdiv : ∀ a b : ℕ, Nat.div a b = a / b := fun _ _ => rfl
  simp only [h43b, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hdiv] at h3
  obtain ⟨_, _, h4⟩ := walkFrom_sound 0 _ _ _ _ h3 b0 (Nat.zero_le _) (by omega)
  obtain ⟨_, _, h5⟩ := walkFrom_sound 0 _ _ _ _ h4 b1 (Nat.zero_le _) (by omega)
  obtain ⟨_, _, h6⟩ := walkFrom_sound 0 _ _ _ _ h5 b2 (Nat.zero_le _) (by omega)
  obtain ⟨_, _, h7⟩ := walkFrom_sound 0 _ _ _ _ h6 b3 (Nat.zero_le _) (by omega)
  simp only [hkeep, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h7
  obtain ⟨_, _, h8⟩ := walkFrom_sound 0 2 _ _ _ h7 hvs (Nat.zero_le _) (by omega)
  obtain ⟨_, _, h9⟩ := walkFrom_sound 0 (3 - hvs) _ _ _ h8 kov (Nat.zero_le _) (by omega)
  have hkl2b : Nat.ble (4 * hd0 + 3 * (km + b0 + b1 + b2 + b3) + 2 * (hvs + kov)) (if sm = 2 then 15 else 16) = true :=
    Nat.ble_eq.mpr hkl2
  simp only [hkl2b, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hdiv] at h9
  obtain ⟨_, _, h10⟩ := walkFrom_sound 0 _ _ _ _ h9 kl1 (Nat.zero_le _) (by omega)
  obtain ⟨hne99, hsumS, hsl⟩ := hbest
  have hne99b : Nat.beq (bestIn45 sm (hd0 + km + b0 + b1 + b2 + b3) km hvs kov kl1
      (4 * hd0 + 3 * (km + b0 + b1 + b2 + b3) + 2 * (hvs + kov) + 2 * kl1) (if sm = 2 then 15 else 16)).1 99 = false := by
    cases hq : Nat.beq _ 99; rfl; exact absurd (Nat.beq_eq.mp hq) hne99
  simp only [hne99b, Bool.false_eq_true, ↓reduceIte] at h10
  rw [← hsumS, ← hsl] at h10
  unfold walkKb at h10
  have hstep : ∀ ws1 ws2,
      (let bt0 := b0 + (if Nat.beq kb1 0 then 1 else 0) + (if Nat.beq kb2 0 then 1 else 0)
       let bt1 := b1 + (if Nat.beq kb1 1 then 1 else 0) + (if Nat.beq kb2 1 then 1 else 0)
       let bt2 := b2 + (if Nat.beq kb1 2 then 1 else 0) + (if Nat.beq kb2 2 then 1 else 0)
       let bt3 := b3 + (if Nat.beq kb1 3 then 1 else 0) + (if Nat.beq kb2 3 then 1 else 0)
       if !(Nat.ble ((bt0 - 4) + (bt1 - 4) + (bt2 - 4) + (bt3 - 4)) sl) then some ws1
       else match ws1 with
         | [] => none
         | w :: rest => if check2AProf sm hd0 km b0 b1 b2 b3 hvs kov kb1 kb2 kl1 sumS sl w then some rest else none) = some ws2 →
      ∃ w, check2AProf sm hd0 km b0 b1 b2 b3 hvs kov kb1 kb2 kl1 sumS sl w = true := by
    intro ws1 ws2 hs
    have hble : Nat.ble (((b0 + (if Nat.beq kb1 0 then 1 else 0) + (if Nat.beq kb2 0 then 1 else 0)) - 4) +
        ((b1 + (if Nat.beq kb1 1 then 1 else 0) + (if Nat.beq kb2 1 then 1 else 0)) - 4) +
        ((b2 + (if Nat.beq kb1 2 then 1 else 0) + (if Nat.beq kb2 2 then 1 else 0)) - 4) +
        ((b3 + (if Nat.beq kb1 3 then 1 else 0) + (if Nat.beq kb2 3 then 1 else 0)) - 4)) sl = true := by
      simp only [Nat.beq_eq, Nat.ble_eq]; exact hbt_sl
    dsimp only at hs; rw [hble] at hs; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hs
    cases ws1 with
    | nil => cases hs
    | cons w rest =>
      dsimp only at hs
      cases hc : check2AProf sm hd0 km b0 b1 b2 b3 hvs kov kb1 kb2 kl1 sumS sl w
      · rw [hc] at hs; simp at hs
      · exact ⟨w, hc⟩
  rcases hkb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, h1lt, rfl⟩ | ⟨rfl, h1lt, h12, h2lt⟩
  · rw [if_pos (by decide : Nat.beq 0 0 = true)] at h10; exact hstep _ _ h10
  · rw [if_neg (by decide : ¬ (Nat.beq 1 0 = true)), if_pos (by decide : Nat.beq 1 1 = true)] at h10
    obtain ⟨_, _, h11⟩ := walkFrom_sound 0 4 _ _ _ h10 kb1 (Nat.zero_le _) (by omega)
    exact hstep _ _ h11
  · rw [if_neg (by decide : ¬ (Nat.beq 2 0 = true)), if_neg (by decide : ¬ (Nat.beq 2 1 = true))] at h10
    obtain ⟨_, _, h11⟩ := walkFrom_sound 0 4 _ _ _ h10 kb1 (Nat.zero_le _) (by omega)
    obtain ⟨_, _, h12'⟩ := walkFrom_sound kb1 (4 - kb1) _ _ _ h11 kb2 h12 (by omega)
    exact hstep _ _ h12'

lemma walk2AExtra_lookup (sm sLoc hd0 m4 m5 nRest hvs a4 a5 a0 b0 b1 b2 b3 sfb ov1 ov2 : ℕ)
    (hkeep : keepProfile sm (m4 + m5) (hd0 + m4 + m5 + nRest) = true)
    (hsm : sm < 3) (hsLoc : sLoc < if sm = 1 then 3 else 1) (hhd0 : hd0 < 2)
    (hm4 : m4 < 3) (hm5 : m5 < 3) (hnot22 : ¬ (m4 = 2 ∧ m5 = 2))
    (hnRest : nRest < 5) (hnh : hd0 + m4 + m5 + nRest < 5)
    (hdOut : 4 * hd0 + 3 * (m4 + m5 + nRest) ≤ (if sm = 2 then 15 else 16))
    (hhvs : hvs < 2) (ha4 : a4 < 4) (ha5 : a5 < 4) (hord : m4 + a4 ≤ m5 + a5)
    (ha0 : a0 < 9)
    (houtDef : 4 * hd0 + 3 * (m4 + m5 + nRest) + 2 * (hvs + a4 + a5 + a0) ≤ (if sm = 2 then 15 else 16))
    (hlim4 : m4 + hvs + a4 ≤ if sLoc = 1 then 2 else 2 + min 1 (16 - (4 * hd0 + 3 * (m4 + m5 + nRest) + 2 * (hvs + a4 + a5 + a0))))
    (hlim5 : m5 + hvs + a5 ≤ if sLoc = 2 then 2 else 2 + min 1 (16 - (4 * hd0 + 3 * (m4 + m5 + nRest) + 2 * (hvs + a4 + a5 + a0))))
    (hnotMain : ¬ phase1MainZ sm sLoc hd0 m4 m5 nRest hvs a4 a5 a0 ≤ a0)
    (hb_sum : b0 + b1 + b2 + b3 = nRest)
    (hb_mono : (phase1Extra sm sLoc hd0 m4 m5 nRest hvs a4 a5 a0).2.2.2.2.2.2.1 = 0 → b0 ≤ b1 ∧ b1 ≤ b2 ∧ b2 ≤ b3)
    (hsfb : let (s5e, s4e, _, _, _, _, _, _) := phase1Extra sm sLoc hd0 m4 m5 nRest hvs a4 a5 a0
      if sm = 1 ∧ s5e + s4e = 0 ∧ sLoc = 0 then sfb < 4 else sfb = 4)
    (hov : let (_, _, k4, k5, k0, _, _, _) := phase1Extra sm sLoc hd0 m4 m5 nRest hvs a4 a5 a0
      if k4 + k5 = 1 then ov1 < 4 ∧ ov2 = 4 else if k0 = 1 then ov1 < ov2 ∧ ov2 < 4 else ov1 = 4 ∧ ov2 = 4)
    (hbt_sl : let outDef := 4 * hd0 + 3 * (m4 + m5 + nRest) + 2 * (hvs + a4 + a5 + a0)
      let bt0 := b0 + (if ov1 = 0 then 1 else 0) + (if ov2 = 0 then 1 else 0)
      let bt1 := b1 + (if ov1 = 1 then 1 else 0) + (if ov2 = 1 then 1 else 0)
      let bt2 := b2 + (if ov1 = 2 then 1 else 0) + (if ov2 = 2 then 1 else 0)
      let bt3 := b3 + (if ov1 = 3 then 1 else 0) + (if ov2 = 3 then 1 else 0)
      (bt0 - 4) + (bt1 - 4) + (bt2 - 4) + (bt3 - 4) ≤ 16 - outDef) :
    let (s5e, s4e, _, _, _, _, kl1, in45) := phase1Extra sm sLoc hd0 m4 m5 nRest hvs a4 a5 a0
    let outDef := 4 * hd0 + 3 * (m4 + m5 + nRest) + 2 * (hvs + a4 + a5 + a0)
    let sf45 := if sm = 2 then s5e + s4e else 0
    let snd := if sm = 0 then 0 else if sm = 1 then (if s5e + s4e = 1 then 0 else 1) else 3 - (s5e + s4e)
    ∃ w : ℕ, checkExtraProf hd0 (m4 + m5) b0 b1 b2 b3 sf45 snd sfb hvs ov1 ov2 kl1 (2 * kl1 - in45) (16 - outDef) w = true := by
  have hok := walk2AExtra_eq_some_nil walk2AExtra_ok
  generalize wit2AExtraList = ws0 at hok
  unfold walk2AExtra at hok
  obtain ⟨_, _, h1⟩ := walkFrom_sound 0 3 _ _ _ hok sm (Nat.zero_le _) hsm
  have hmaxOd : (if Nat.beq sm 2 then 15 else 16) = if sm = 2 then 15 else 16 := by simp [Nat.beq_eq]
  have hslocC : (if Nat.beq sm 1 then 3 else 1) = if sm = 1 then 3 else 1 := by simp [Nat.beq_eq]
  rw [hmaxOd, hslocC] at h1
  obtain ⟨_, _, h2⟩ := walkFrom_sound 0 _ _ _ _ h1 sLoc (Nat.zero_le _) (by omega)
  obtain ⟨_, _, h3⟩ := walkFrom_sound 0 2 _ _ _ h2 hd0 (Nat.zero_le _) hhd0
  obtain ⟨_, _, h4⟩ := walkFrom_sound 0 3 _ _ _ h3 m4 (Nat.zero_le _) hm4
  obtain ⟨_, _, h5⟩ := walkFrom_sound 0 3 _ _ _ h4 m5 (Nat.zero_le _) hm5
  have hnot22b : (Nat.beq m4 2 && Nat.beq m5 2) = false := by
    cases hq : (Nat.beq m4 2 && Nat.beq m5 2); rfl
    simp only [Bool.and_eq_true, Nat.beq_eq] at hq; exact absurd hq hnot22
  rw [hnot22b] at h5; simp only [Bool.false_eq_true, ↓reduceIte] at h5
  obtain ⟨_, _, h6⟩ := walkFrom_sound 0 5 _ _ _ h5 nRest (Nat.zero_le _) hnRest
  simp only [hkeep, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h6
  have hnh_b : (Nat.ble 5 (hd0 + m4 + m5 + nRest) || !(Nat.ble (4 * hd0 + 3 * (hd0 + m4 + m5 + nRest - hd0)) (if sm = 2 then 15 else 16))) = false := by
    have h1' : Nat.ble 5 (hd0 + m4 + m5 + nRest) = false := by cases hq : Nat.ble _ _; rfl; exact absurd (Nat.ble_eq.mp hq) (by omega)
    have h2' : Nat.ble (4 * hd0 + 3 * (hd0 + m4 + m5 + nRest - hd0)) (if sm = 2 then 15 else 16) = true := Nat.ble_eq.mpr (by omega)
    rw [h1', h2']; rfl
  simp only [hnh_b, Bool.false_eq_true, ↓reduceIte] at h6
  obtain ⟨_, _, h7⟩ := walkFrom_sound 0 2 _ _ _ h6 hvs (Nat.zero_le _) hhvs
  obtain ⟨_, _, h8⟩ := walkFrom_sound 0 4 _ _ _ h7 a4 (Nat.zero_le _) ha4
  obtain ⟨_, _, h9⟩ := walkFrom_sound 0 4 _ _ _ h8 a5 (Nat.zero_le _) ha5
  have hordb : Nat.ble (m4 + a4) (m5 + a5) = true := Nat.ble_eq.mpr hord
  simp only [hordb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h9
  obtain ⟨_, _, h10⟩ := walkFrom_sound 0 9 _ _ _ h9 a0 (Nat.zero_le _) ha0
  have hdOutEq : 4 * hd0 + 3 * (hd0 + m4 + m5 + nRest - hd0) = 4 * hd0 + 3 * (m4 + m5 + nRest) := by omega
  have houtb : Nat.ble (4 * hd0 + 3 * (hd0 + m4 + m5 + nRest - hd0) + 2 * (hvs + a4 + a5 + a0)) (if sm = 2 then 15 else 16) = true :=
    Nat.ble_eq.mpr (by omega)
  simp only [houtb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h10
  have hlimb : (Nat.ble (m4 + hvs + a4) (if Nat.beq sLoc 1 then 2 else 2 + min 1 (16 - (4 * hd0 + 3 * (hd0 + m4 + m5 + nRest - hd0) + 2 * (hvs + a4 + a5 + a0)))) &&
      Nat.ble (m5 + hvs + a5) (if Nat.beq sLoc 2 then 2 else 2 + min 1 (16 - (4 * hd0 + 3 * (hd0 + m4 + m5 + nRest - hd0) + 2 * (hvs + a4 + a5 + a0))))) = true := by
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, hdOutEq]; exact ⟨hlim4, hlim5⟩
  simp only [hlimb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h10
  have hnm_b : Nat.ble (phase1MainZ sm sLoc hd0 m4 m5 nRest hvs a4 a5 a0) a0 = false := by
    cases hq : Nat.ble _ _; rfl; exact absurd (Nat.ble_eq.mp hq) hnotMain
  simp only [hnm_b, Bool.false_eq_true, ↓reduceIte] at h10
  rcases hpe : phase1Extra sm sLoc hd0 m4 m5 nRest hvs a4 a5 a0 with ⟨s5e, s4e, k4, k5, k0, ze, kl1, in45⟩
  simp only [hpe] at h10 hb_mono hsfb hov ⊢
  obtain ⟨_, _, h11⟩ := walkFrom_sound 0 (nRest + 1) _ _ _ h10 b0 (Nat.zero_le _) (by omega)
  obtain ⟨_, _, h12⟩ := walkFrom_sound 0 (nRest - b0 + 1) _ _ _ h11 b1 (Nat.zero_le _) (by omega)
  obtain ⟨_, _, h13⟩ := walkFrom_sound 0 (nRest - b0 - b1 + 1) _ _ _ h12 b2 (Nat.zero_le _) (by omega)
  have hb3eq : nRest - b0 - b1 - b2 = b3 := by omega
  rw [hb3eq] at h13
  have hmonob : (Nat.beq kl1 0 && !(Nat.ble b0 b1 && Nat.ble b1 b2 && Nat.ble b2 b3)) = false := by
    by_cases hk0 : kl1 = 0
    · obtain ⟨h01, h12', h23⟩ := hb_mono hk0
      have hb01 : Nat.ble b0 b1 = true := Nat.ble_eq.mpr h01
      have hb12 : Nat.ble b1 b2 = true := Nat.ble_eq.mpr h12'
      have hb23 : Nat.ble b2 b3 = true := Nat.ble_eq.mpr h23
      rw [hk0, hb01, hb12, hb23]; decide
    · have hf : Nat.beq kl1 0 = false := by cases hq : Nat.beq kl1 0; rfl; exact absurd (Nat.beq_eq.mp hq) hk0
      rw [hf]; rfl
  rw [hmonob] at h13; simp only [Bool.false_eq_true, ↓reduceIte] at h13
  have hsfb_eq : (if Nat.beq sm 1 && Nat.beq (s5e + s4e) 0 && Nat.beq sLoc 0 then 4 else 1) =
      if sm = 1 ∧ s5e + s4e = 0 ∧ sLoc = 0 then 4 else 1 := by
    simp only [Bool.and_eq_true, Nat.beq_eq, and_assoc]
  rw [hsfb_eq] at h13
  have hsfb_step : ∃ ws1 ws2, walkExtraOv hd0 (m4 + m5) b0 b1 b2 b3
      (if Nat.beq sm 2 then s5e + s4e else 0)
      (if Nat.beq sm 0 then 0 else if Nat.beq sm 1 then (if Nat.beq (s5e + s4e) 1 then 0 else 1) else 3 - (s5e + s4e))
      sfb hvs (k4 + k5) k0 kl1 (2 * kl1 - in45)
      (16 - (4 * hd0 + 3 * (hd0 + m4 + m5 + nRest - hd0) + 2 * (hvs + a4 + a5 + a0))) ws1 = some ws2 := by
    by_cases hcond : sm = 1 ∧ s5e + s4e = 0 ∧ sLoc = 0
    · rw [if_pos hcond] at h13 hsfb
      obtain ⟨ws1, ws2, h14⟩ := walkFrom_sound 0 4 _ _ _ h13 sfb (Nat.zero_le _) (by omega)
      rw [if_pos (by decide : Nat.beq 4 4 = true)] at h14
      exact ⟨ws1, ws2, h14⟩
    · rw [if_neg hcond] at h13 hsfb
      obtain ⟨ws1, ws2, h14⟩ := walkFrom_sound 0 1 _ _ _ h13 0 (Nat.zero_le _) (by omega)
      rw [if_neg (by decide : ¬ (Nat.beq 1 4 = true))] at h14
      rw [hsfb]; exact ⟨ws1, ws2, h14⟩
  obtain ⟨ws1, ws2, h14⟩ := hsfb_step
  simp only [Nat.beq_eq, hdOutEq] at h14
  unfold walkExtraOv at h14
  have hstep : ∀ wsA wsB,
      (let bt0 := b0 + (if Nat.beq ov1 0 then 1 else 0) + (if Nat.beq ov2 0 then 1 else 0)
       let bt1 := b1 + (if Nat.beq ov1 1 then 1 else 0) + (if Nat.beq ov2 1 then 1 else 0)
       let bt2 := b2 + (if Nat.beq ov1 2 then 1 else 0) + (if Nat.beq ov2 2 then 1 else 0)
       let bt3 := b3 + (if Nat.beq ov1 3 then 1 else 0) + (if Nat.beq ov2 3 then 1 else 0)
       if !(Nat.ble ((bt0 - 4) + (bt1 - 4) + (bt2 - 4) + (bt3 - 4)) (16 - (4 * hd0 + 3 * (m4 + m5 + nRest) + 2 * (hvs + a4 + a5 + a0)))) then some wsA
       else match wsA with
         | [] => none
         | w :: rest => if checkExtraProf hd0 (m4 + m5) b0 b1 b2 b3 (if sm = 2 then s5e + s4e else 0)
             (if sm = 0 then 0 else if sm = 1 then (if s5e + s4e = 1 then 0 else 1) else 3 - (s5e + s4e))
             sfb hvs ov1 ov2 kl1 (2 * kl1 - in45) (16 - (4 * hd0 + 3 * (m4 + m5 + nRest) + 2 * (hvs + a4 + a5 + a0))) w then some rest else none) = some wsB →
      ∃ w, checkExtraProf hd0 (m4 + m5) b0 b1 b2 b3 (if sm = 2 then s5e + s4e else 0)
        (if sm = 0 then 0 else if sm = 1 then (if s5e + s4e = 1 then 0 else 1) else 3 - (s5e + s4e))
        sfb hvs ov1 ov2 kl1 (2 * kl1 - in45) (16 - (4 * hd0 + 3 * (m4 + m5 + nRest) + 2 * (hvs + a4 + a5 + a0))) w = true := by
    intro wsA wsB hs
    have hble : Nat.ble (((b0 + (if Nat.beq ov1 0 then 1 else 0) + (if Nat.beq ov2 0 then 1 else 0)) - 4) +
        ((b1 + (if Nat.beq ov1 1 then 1 else 0) + (if Nat.beq ov2 1 then 1 else 0)) - 4) +
        ((b2 + (if Nat.beq ov1 2 then 1 else 0) + (if Nat.beq ov2 2 then 1 else 0)) - 4) +
        ((b3 + (if Nat.beq ov1 3 then 1 else 0) + (if Nat.beq ov2 3 then 1 else 0)) - 4))
        (16 - (4 * hd0 + 3 * (m4 + m5 + nRest) + 2 * (hvs + a4 + a5 + a0))) = true := by
      simp only [Nat.beq_eq, Nat.ble_eq]; exact hbt_sl
    dsimp only at hs; rw [hble] at hs; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hs
    cases wsA with
    | nil => cases hs
    | cons w rest =>
      dsimp only at hs
      cases hc : checkExtraProf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ w
      · rw [hc] at hs; simp at hs
      · exact ⟨w, hc⟩
  by_cases h45 : k4 + k5 = 1
  · rw [if_pos h45] at hov
    rcases hov with ⟨hov1, rfl⟩
    rw [if_pos (Nat.beq_eq.mpr h45)] at h14
    obtain ⟨_, _, h15⟩ := walkFrom_sound 0 4 _ _ _ h14 ov1 (Nat.zero_le _) (by omega)
    exact hstep _ _ h15
  · rw [if_neg h45] at hov
    have hf45 : Nat.beq (k4 + k5) 1 = false := by cases hq : Nat.beq _ _; rfl; exact absurd (Nat.beq_eq.mp hq) h45
    rw [hf45] at h14; simp only [Bool.false_eq_true, ↓reduceIte] at h14
    by_cases hk0' : k0 = 1
    · rw [if_pos hk0'] at hov
      rw [if_pos (Nat.beq_eq.mpr hk0')] at h14
      obtain ⟨_, _, h15⟩ := walkFrom_sound 0 4 _ _ _ h14 ov1 (Nat.zero_le _) (by omega)
      obtain ⟨_, _, h16⟩ := walkFrom_sound (ov1 + 1) (3 - ov1) _ _ _ h15 ov2 (by omega) (by omega)
      exact hstep _ _ h16
    · rw [if_neg hk0'] at hov
      rcases hov with ⟨rfl, rfl⟩
      have hfk0 : Nat.beq k0 1 = false := by cases hq : Nat.beq _ _; rfl; exact absurd (Nat.beq_eq.mp hq) hk0'
      rw [hfk0] at h14; simp only [Bool.false_eq_true, ↓reduceIte] at h14
      exact hstep _ _ h14
end E19H3Case2AMain
end

section
open Finset
open scoped Classical
open E19H3Bal6Engine E19H3Proof  E19H3SmallCases
open E19H3Case2ATables E19H3Case2A E19H3Case2AExtra E19H3Case2ABridge E19H3Case2AMain
namespace E19H3Case2ANh5
lemma findZMain_spec (sm nh km hvs kov a4i a5 a0 dOut outDef maxOd z0 k : ℕ)
    (hle : findZMain sm nh km hvs kov a4i a5 a0 dOut outDef maxOd z0 k ≤ a0)
    (ha0 : a0 < 99) :
    let z := findZMain sm nh km hvs kov a4i a5 a0 dOut outDef maxOd z0 k
    z0 ≤ z ∧ z < z0 + k ∧
    let kl1 := a4i + a5 + (a0 - z)
    let odLb := dOut + 2 * (hvs + kov + kl1)
    let r := bestIn45 sm nh km hvs kov kl1 odLb maxOd
    r.1 ≠ 99 ∧ r.1 ≤ a4i + a5 ∧ (16 - outDef) + 1 ≤ r.2 := by
  induction k generalizing z0 with
  | zero => simp [findZMain] at hle; omega
  | succ k ih =>
    unfold findZMain at hle ⊢
    dsimp only at hle ⊢
    set kl1 := a4i + a5 + (a0 - z0)
    set odLb := dOut + 2 * (hvs + kov + kl1)
    set r := bestIn45 sm nh km hvs kov kl1 odLb maxOd
    by_cases hcond : (!(Nat.beq r.1 99) && Nat.ble r.1 (a4i + a5) && Nat.ble ((16 - outDef) + 1) r.2) = true
    · rw [if_pos hcond] at hle ⊢
      simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq] at hcond
      have hne99 : r.1 ≠ 99 := fun h => by rw [h] at hcond; simp at hcond
      exact ⟨le_rfl, by omega, hne99, hcond.1.2, hcond.2⟩
    · rw [if_neg hcond] at hle ⊢
      have hres := ih (z0 + 1) hle
      exact ⟨by omega, by omega, hres.2.2⟩
lemma phase1MainZ_spec (sm sLoc hd0 m4 m5 nRest hvs a4 a5 a0 : ℕ)
    (ha0 : a0 < 99)
    (hle : phase1MainZ sm sLoc hd0 m4 m5 nRest hvs a4 a5 a0 ≤ a0) :
    let nh := hd0 + m4 + m5 + nRest
    let dOut := 4 * hd0 + 3 * (nh - hd0)
    let outDef := dOut + 2 * (hvs + a4 + a5 + a0)
    let maxOd := if sm = 2 then 15 else 16
    let s5 := if 1 ≤ sm ∧ sLoc ≠ 2 then 1 else 0
    let s4 := if sm = 2 ∨ sLoc = 2 then 1 else 0
    let rem5 := 4 - (nh - m5 + s5)
    let s4o := if s4 = 1 ∧ s5 = 0 then 1 else 0
    let rem4o := min (4 - (m5 + s4o)) (5 - (nh - m4 + s4))
    let a4i := min a4 rem5
    let kov := a4 - a4i
    let rem5l := rem5 - a4i
    let rem4l := rem4o - a5
    let rem4tot := 5 - (nh - m4 + s4) - a5
    let z := phase1MainZ sm sLoc hd0 m4 m5 nRest hvs a4 a5 a0
    let kl1 := a4i + a5 + (a0 - z)
    let odLb := dOut + 2 * (hvs + kov + kl1)
    let r := bestIn45 sm nh (m4 + m5) hvs kov kl1 odLb maxOd
    nh - m5 + s5 ≤ 4 ∧ m5 + s4o ≤ 4 ∧ nh - m4 + s4 ≤ 5 ∧
    a5 ≤ rem4o ∧ a0 ≤ rem5l + rem4l ∧
    z ≤ min a0 (min rem5l (rem4tot - (a0 - rem5l))) ∧
    r.1 ≠ 99 ∧ r.1 ≤ a4i + a5 ∧ (16 - outDef) + 1 ≤ r.2 := by
  unfold phase1MainZ at hle ⊢
  have hmaxOd : (if Nat.beq sm 2 then 15 else 16) = if sm = 2 then 15 else 16 := by simp [Nat.beq_eq]
  have hs5eq : (if Nat.ble 1 sm && !(Nat.beq sLoc 2) then 1 else 0) = if 1 ≤ sm ∧ sLoc ≠ 2 then 1 else 0 := by
    by_cases h : sLoc = 2
    · subst h; simp
    · have hf : Nat.beq sLoc 2 = false := by cases hq : Nat.beq sLoc 2; rfl; exact absurd (Nat.beq_eq.mp hq) h
      simp [h, hf, Nat.ble_eq]
  have hs4eq : (if Nat.beq sm 2 || Nat.beq sLoc 2 then 1 else 0) = if sm = 2 ∨ sLoc = 2 then 1 else 0 := by
    simp only [Bool.or_eq_true, Nat.beq_eq]
  dsimp only at hle ⊢
  rw [hmaxOd, hs5eq, hs4eq] at hle ⊢
  set nh := hd0 + m4 + m5 + nRest
  set s5 := if 1 ≤ sm ∧ sLoc ≠ 2 then 1 else 0
  set s4 := if sm = 2 ∨ sLoc = 2 then 1 else 0
  by_cases h1 : Nat.ble (nh - m5 + s5) 4 = true
  · simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hle ⊢
    have h1' : nh - m5 + s5 ≤ 4 := Nat.ble_eq.mp h1
    have hs4oeq : (if Nat.beq s4 1 && Nat.beq s5 0 then 1 else 0) = if s4 = 1 ∧ s5 = 0 then 1 else 0 := by
      simp only [Bool.and_eq_true, Nat.beq_eq]
    rw [hs4oeq] at hle ⊢
    set s4o := if s4 = 1 ∧ s5 = 0 then 1 else 0
    by_cases h2 : (Nat.ble (m5 + s4o) 4 && Nat.ble (nh - m4 + s4) 5) = true
    · simp only [h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hle ⊢
      simp only [Bool.and_eq_true, Nat.ble_eq] at h2
      set rem5 := 4 - (nh - m5 + s5)
      set rem4o := min (4 - (m5 + s4o)) (5 - (nh - m4 + s4))
      set a4i := min a4 rem5
      set rem5l := rem5 - a4i
      by_cases h3 : Nat.ble a5 rem4o = true
      · simp only [h3, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hle ⊢
        have h3' : a5 ≤ rem4o := Nat.ble_eq.mp h3
        by_cases h4 : Nat.ble a0 (rem5l + (rem4o - a5)) = true
        · simp only [h4, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hle ⊢
          have h4' : a0 ≤ rem5l + (rem4o - a5) := Nat.ble_eq.mp h4
          have hfz := findZMain_spec sm nh (m4 + m5) hvs (a4 - a4i) a4i a5 a0
            (4 * hd0 + 3 * (nh - hd0)) (4 * hd0 + 3 * (nh - hd0) + 2 * (hvs + a4 + a5 + a0))
            (if sm = 2 then 15 else 16) 0 (min a0 (min rem5l (5 - (nh - m4 + s4) - a5 - (a0 - rem5l))) + 1) hle ha0
          exact ⟨h1', h2.1, h2.2, h3', h4', by omega, hfz.2.2⟩
        · simp only [h4, Bool.not_false, ↓reduceIte] at hle; omega
      · simp only [h3, Bool.not_false, ↓reduceIte] at hle; omega
    · simp only [h2, Bool.not_false, ↓reduceIte] at hle; omega
  · simp only [h1, Bool.not_false, ↓reduceIte] at hle; omega

def checkOneExtraSpec (sm sLoc hd0 m4 m5 nRest hvs a4 a5 a0 : Nat) : Bool :=
  let maxOd := if Nat.beq sm 2 then 15 else 16
  let nh := hd0 + m4 + m5 + nRest
  let dOut := 4 * hd0 + 3 * (m4 + m5 + nRest)
  let outDef := dOut + 2 * (hvs + a4 + a5 + a0)
  let sz4Ub := 2 + min 1 (16 - outDef)
  let lim4 := if Nat.beq sLoc 1 then 2 else sz4Ub
  let lim5 := if Nat.beq sLoc 2 then 2 else sz4Ub
  if (Nat.beq m4 2 && Nat.beq m5 2) || Nat.ble 5 nh || !(Nat.ble dOut maxOd) ||
     !(Nat.ble (m4 + a4) (m5 + a5)) || !(Nat.ble outDef maxOd) ||
     !(Nat.ble (m4 + hvs + a4) lim4) || !(Nat.ble (m5 + hvs + a5) lim5) ||
     Nat.ble (phase1MainZ sm sLoc hd0 m4 m5 nRest hvs a4 a5 a0) a0 then true
  else
    let (s5e, s4e, k4, k5, k0, ze, kl1, in45) := phase1Extra sm sLoc hd0 m4 m5 nRest hvs a4 a5 a0
    let s4o := if Nat.beq s4e 1 && Nat.beq s5e 0 then 1 else 0
    let r5 := 4 - (nh - m5 + s5e)
    let r4o := min (4 - (m5 + s4o)) (5 - (nh - m4 + s4e))
    let a4i := min a4 r5; let r5l := r5 - a4i
    let a5i := min a5 r4o; let r4l := r4o - a5i
    let a0i := min a0 (r5l + r4l)
    let r4tot := 5 - (nh - m4 + s4e) - a5i
    let snd := if Nat.beq sm 0 then 0 else if Nat.beq sm 1 then (if Nat.beq (s5e + s4e) 1 then 0 else 1) else 3 - (s5e + s4e)
    Nat.ble s5e 1 && Nat.ble s4e 1 &&
    (if Nat.beq sm 0 then Nat.beq s5e 0 && Nat.beq s4e 0
     else if Nat.beq sm 1 then Nat.ble (s5e + s4e) 1 && (!(Nat.beq sLoc 1) || Nat.beq s4e 0) && (!(Nat.beq sLoc 2) || Nat.beq s5e 0)
     else true) &&
    Nat.ble (nh - m5 + s5e) 4 && Nat.ble (m5 + s4o) 4 && Nat.ble (nh - m4 + s4e) 5 &&
    Nat.beq k4 (a4 - a4i) && Nat.beq k5 (a5 - a5i) && Nat.beq k0 (a0 - a0i) &&
    Nat.ble (k4 + k5 + k0) 1 &&
    Nat.ble ze (min a0i (min r5l (r4tot - (a0i - r5l)))) &&
    Nat.beq kl1 (a4i + a5i + (a0i - ze)) && Nat.beq in45 (a4i + a5i) &&
    Nat.ble (nh + (if Nat.ble 1 snd then 1 else 0) + hvs + (k4 + k5 + k0)) 6
def allRange (n : Nat) (f : Nat → Bool) : Bool :=
  match n with
  | 0 => true
  | k + 1 => f k && allRange k f
lemma allRange_sound (n : ℕ) (f : ℕ → Bool) (h : allRange n f = true) (x : ℕ) (hx : x < n) : f x = true := by
  induction n with
  | zero => omega
  | succ k ih =>
    unfold allRange at h; simp only [Bool.and_eq_true] at h
    by_cases hxk : x = k
    · subst hxk; exact h.1
    · exact ih h.2 (by omega)
def allExtraSpecOk : Bool :=
  allRange 3 fun sm =>
  allRange (if Nat.beq sm 1 then 3 else 1) fun sLoc =>
  allRange 2 fun hd0 =>
  allRange 3 fun m4 =>
  allRange 3 fun m5 =>
  allRange 5 fun nRest =>
  allRange 2 fun hvs =>
  allRange 4 fun a4 =>
  allRange 4 fun a5 =>
  allRange 9 fun a0 =>
  checkOneExtraSpec sm sLoc hd0 m4 m5 nRest hvs a4 a5 a0
set_option maxHeartbeats 800000 in
theorem allExtraSpec_ok : allExtraSpecOk = true := by decide +kernel
end E19H3Case2ANh5
end

section
open Finset
open scoped Classical
open E19H3Bal6Engine E19H3Proof  E19H3SmallCases
open E19H3Case2ATables E19H3Case2A E19H3Case2AExtra E19H3Case2ABridge E19H3Case2AMain E19H3Case2ANh5
namespace E19H3Case2AClose
private lemma map_const_eq_repV {α : Type*} (c : ℕ × ℕ × ℕ) (l : List α) :
    l.map (fun _ => c) = repV c l.length := by
  induction l with
  | nil => rfl
  | cons _ t ih => simp [repV, ih]
private lemma list_nodup_append {α : Type*} {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hd : ∀ x ∈ l₁, x ∉ l₂) : (l₁ ++ l₂).Nodup :=
  List.nodup_append.mpr ⟨h1, h2, fun a ha b hb hab => hd a ha (hab ▸ hb)⟩
private lemma get_zip_mem {α β : Type*} (xs : List α) (ys : List β) (hlen : xs.length = ys.length)
    (i : Fin xs.length) :
    (xs.get i, ys.get ⟨i.1, hlen ▸ i.2⟩) ∈ xs.zip ys := by
  induction xs generalizing ys with
  | nil => exact Fin.elim0 i
  | cons a as ih =>
    cases ys with
    | nil => cases hlen
    | cons b bs =>
      rcases i with ⟨_ | k, hk⟩
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih bs (Nat.succ.inj hlen) ⟨k, Nat.lt_of_succ_lt_succ hk⟩)
private lemma zip_append_eq {α β : Type*} (a₁ a₂ : List α) (b₁ b₂ : List β)
    (h1 : a₁.length = b₁.length) :
    (a₁ ++ a₂).zip (b₁ ++ b₂) = a₁.zip b₁ ++ a₂.zip b₂ := by
  induction a₁ generalizing b₁ with
  | nil => cases b₁ with | nil => rfl | cons _ _ => cases h1
  | cons x xs ih =>
    cases b₁ with
    | nil => cases h1
    | cons y ys => simp [ih ys (Nat.succ.inj h1)]
private lemma mem_zip_map_const {α β : Type*} {xs : List α} {c : β} {p : α × β}
    (hp : p ∈ xs.zip (xs.map fun _ => c)) : p.1 ∈ xs ∧ p.2 = c := by
  induction xs with
  | nil => cases hp
  | cons a as ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | htail
    · exact ⟨List.mem_cons_self, rfl⟩
    · obtain ⟨h1, h2⟩ := ih htail; exact ⟨List.mem_cons_of_mem _ h1, h2⟩

lemma b1_out_def_bounds (L L3 T : Finset (Finset (Fin 13)))
    (hL3_eq : L3 = L.filter fun b => 3 ≤ b.card)
    (hL3_card : L3.card = 11)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (b₁ : Finset (Fin 13)) (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hT_eq : T = L3.erase b₁) (hT3 : ∀ A ∈ T, A.card = 3)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (hd4 : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 4) :
    let d3 : Fin 13 → ℕ := fun v => (L3.filter fun b => v ∈ b).card
    let outDef : ℕ := ∑ v ∈ Finset.univ \ b₁, (4 - d3 v)
    (T.filter fun A => Disjoint b₁ A).card + outDef ≤ 16 ∧
    outDef ≤ 16 ∧
    (∀ A ∈ T, Disjoint b₁ A → 1 ≤ 16 - outDef) ∧
    (∀ (c7 : ↑L3 → Fin 7),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c7 A ≠ c7 B) →
      (∀ A : ↑L3, c7 A = 6 ↔ A.1 = b₁) →
      (∀ t : Fin 4, (Finset.univ.filter fun A : ↑L3 => c7 A = ⟨t.1, by omega⟩).card = 2) →
      let S : Fin 4 → Finset (Fin 13) := fun t =>
        (Finset.univ.filter fun A : ↑L3 => c7 A = ⟨t.1, by omega⟩).biUnion (·.1)
      (∀ t : Fin 4, ((S t) \ b₁).card ≤ 4 + min 2 (16 - outDef)) ∧
      (∀ I : Finset (Fin 4), ∑ t ∈ I, ((S t) \ b₁).card ≤ 4 * I.card + (16 - outDef))) := by
  intro d3 outDef
  have hb₁L3 : b₁ ∈ L3 := hL3_eq.symm ▸ mem_filter.mpr ⟨hb₁L, by omega⟩
  have hT_card : T.card = 10 := by rw [hT_eq, card_erase_of_mem hb₁L3, hL3_card]
  have hsum18 : ∑ v : Fin 13, (4 - d3 v) = 18 := by
    have h := sum_deficit_H3 L (hL3_eq ▸ hL3_card) b₁ hb₁L hb₁4 hb3 (hL3_eq ▸ hd4)
    simpa [d3, hL3_eq] using h
  have hsplit : (∑ v ∈ b₁, (4 - d3 v)) + outDef = 18 := by
    dsimp only [outDef]
    rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ b₁), hsum18]
  have hb1_ge : (T.filter fun A => Disjoint b₁ A).card + 2 ≤ ∑ v ∈ b₁, (4 - d3 v) := by
    have h := b1_deficit_ge L hlin b₁ hb₁L hb₁4 (hL3_eq ▸ hd4) (by rw [← hL3_eq, ← hT_eq, hT_card]; omega)
    dsimp only at h
    rw [← hL3_eq, ← hT_eq, hT_card] at h
    simpa [d3] using h
  have hdisj_le : (T.filter fun A => Disjoint b₁ A).card + outDef ≤ 16 := by omega
  have hout_le : outDef ≤ 16 := by omega
  have h1_of_disj : ∀ A ∈ T, Disjoint b₁ A → 1 ≤ 16 - outDef := fun A hAT hdj => by
    have hpos : 1 ≤ (T.filter fun B => Disjoint b₁ B).card := card_pos.mpr ⟨A, mem_filter.mpr ⟨hAT, hdj⟩⟩
    omega
  refine ⟨hdisj_le, hout_le, h1_of_disj, ?_⟩
  intro c7 hc7 hc7_6 hc7_sz S
  have hS_bound : ∀ I : Finset (Fin 4),
      ∑ t ∈ I, ((S t) \ b₁).card ≤ 4 * I.card + min (2 * I.card) (16 - outDef) := by
    intro I

    let FT (t : Fin 4) : Finset (Finset (Fin 13)) :=
      (Finset.univ.filter fun A : ↑L3 => c7 A = ⟨t.1, by omega⟩).image (·.1)
    have hFT_sub : ∀ t : Fin 4, FT t ⊆ T := fun t A hA => by
      obtain ⟨B, hB, rfl⟩ := mem_image.mp hA
      have hne : B.1 ≠ b₁ := fun heq => by
        have h6 := (hc7_6 B).mpr heq
        have ht := (mem_filter.mp hB).2
        rw [h6] at ht
        have := congrArg Fin.val ht; dsimp at this; omega
      exact hT_eq.symm ▸ mem_erase.mpr ⟨hne, B.2⟩
    have hFT_card : ∀ t : Fin 4, (FT t).card = 2 := fun t => by
      rw [card_image_of_injective _ Subtype.coe_injective]; exact hc7_sz t
    have hFT_disj : Pairwise fun t₁ t₂ : Fin 4 => Disjoint (FT t₁) (FT t₂) := fun t₁ t₂ hne => by
      refine disjoint_left.mpr fun A h1 h2 => ?_
      obtain ⟨B₁, hB₁, rfl⟩ := mem_image.mp h1
      obtain ⟨B₂, hB₂, hEq⟩ := mem_image.mp h2
      have hB : B₁ = B₂ := Subtype.ext hEq.symm
      subst hB
      have hc1 := (mem_filter.mp hB₁).2; have hc2 := (mem_filter.mp hB₂).2
      rw [hc1] at hc2
      exact hne (Fin.ext (congrArg (Fin.val : Fin 7 → ℕ) hc2))
    have hcell : ∀ t : Fin 4, ((S t) \ b₁).card ≤ 4 + (FT t |>.filter fun A => Disjoint b₁ A).card := by
      intro t
      have hsub : (S t) \ b₁ ⊆ (FT t).biUnion (fun A => A \ b₁) := fun v hv => by
        obtain ⟨hvS, hnb⟩ := mem_sdiff.mp hv
        obtain ⟨B, hB, hvB⟩ := mem_biUnion.mp hvS
        exact mem_biUnion.mpr ⟨B.1, mem_image.mpr ⟨B, hB, rfl⟩, mem_sdiff.mpr ⟨hvB, hnb⟩⟩
      have hle1 : ((S t) \ b₁).card ≤ ∑ A ∈ FT t, (A \ b₁).card :=
        (card_le_card hsub).trans card_biUnion_le
      have hterm : ∀ A ∈ FT t, (A \ b₁).card ≤ 2 + (if Disjoint b₁ A then 1 else 0) := fun A hA => by
        have hA3 : A.card = 3 := hT3 A (hFT_sub t hA)
        by_cases hdj : Disjoint b₁ A
        · rw [if_pos hdj]; exact (card_le_card sdiff_subset).trans (by omega)
        · rw [if_neg hdj]
          obtain ⟨u, hub, huA⟩ := not_disjoint_iff.mp hdj
          have hsub' : A \ b₁ ⊆ A.erase u := fun x hx =>
            mem_erase.mpr ⟨fun hxu => (mem_sdiff.mp hx).2 (hxu ▸ hub), (mem_sdiff.mp hx).1⟩
          have hle := card_le_card hsub'
          rw [card_erase_of_mem huA, hA3] at hle; omega
      calc ((S t) \ b₁).card
          ≤ ∑ A ∈ FT t, (A \ b₁).card := hle1
        _ ≤ ∑ A ∈ FT t, (2 + if Disjoint b₁ A then 1 else 0) := sum_le_sum hterm
        _ = 2 * (FT t).card + ((FT t).filter fun A => Disjoint b₁ A).card := by
            rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm, card_filter]
        _ = 4 + ((FT t).filter fun A => Disjoint b₁ A).card := by rw [hFT_card t]
    have hsum_cells : ∑ t ∈ I, ((S t) \ b₁).card ≤
        4 * I.card + ∑ t ∈ I, ((FT t).filter fun A => Disjoint b₁ A).card := by
      calc ∑ t ∈ I, ((S t) \ b₁).card
          ≤ ∑ t ∈ I, (4 + ((FT t).filter fun A => Disjoint b₁ A).card) := sum_le_sum fun t _ => hcell t
        _ = 4 * I.card + ∑ t ∈ I, ((FT t).filter fun A => Disjoint b₁ A).card := by
            rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
    have hsum_le_2I : ∑ t ∈ I, ((FT t).filter fun A => Disjoint b₁ A).card ≤ 2 * I.card := by
      calc ∑ t ∈ I, ((FT t).filter fun A => Disjoint b₁ A).card
          ≤ ∑ t ∈ I, (FT t).card := sum_le_sum fun t _ => card_le_card (filter_subset _ _)
        _ = 2 * I.card := by simp_rw [hFT_card]; rw [sum_const, smul_eq_mul, mul_comm]
    have hsum_le_sl : ∑ t ∈ I, ((FT t).filter fun A => Disjoint b₁ A).card ≤ 16 - outDef := by
      have hpw : Set.PairwiseDisjoint (↑I : Set (Fin 4)) (fun t => (FT t).filter fun A => Disjoint b₁ A) :=
        fun t₁ _ t₂ _ hne => (hFT_disj hne).mono (filter_subset _ _) (filter_subset _ _)
      rw [← card_biUnion hpw]
      have hsub_T : I.biUnion (fun t => (FT t).filter fun A => Disjoint b₁ A) ⊆
          T.filter fun A => Disjoint b₁ A := by
        intro A hA
        obtain ⟨t, _, hAt⟩ := mem_biUnion.mp hA
        obtain ⟨hAFT, hdj⟩ := mem_filter.mp hAt
        exact mem_filter.mpr ⟨hFT_sub t hAFT, hdj⟩
      exact (card_le_card hsub_T).trans (by omega)
    have hmin : ∑ t ∈ I, ((FT t).filter fun A => Disjoint b₁ A).card ≤ min (2 * I.card) (16 - outDef) :=
      le_min hsum_le_2I hsum_le_sl
    omega
  refine ⟨fun t => ?_, fun I => (hS_bound I).trans (by omega)⟩
  have h1 := hS_bound {t}
  simpa using h1

lemma unique_fin4_of_d3_1 (L3 : Finset (Finset (Fin 13))) (b₁ : Finset (Fin 13))
    (c7 : ↑L3 → Fin 7) (hc7 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c7 A ≠ c7 B)
    (hc7_6 : ∀ A : ↑L3, c7 A = 6 ↔ A.1 = b₁)
    (t₄ t₅ : ↑L3) (hc7_4 : ∀ A : ↑L3, c7 A = 4 ↔ A = t₄) (hc7_5 : ∀ A : ↑L3, c7 A = 5 ↔ A = t₅)
    (v : Fin 13) (hv_d1 : (L3.filter fun b => v ∈ b).card = 1)
    (hnb1 : v ∉ b₁) (hnt4 : v ∉ t₄.1) (hnt5 : v ∉ t₅.1) :
    let S : Fin 4 → Finset (Fin 13) := fun t =>
      (Finset.univ.filter fun A : ↑L3 => c7 A = ⟨t.1, by omega⟩).biUnion (·.1)
    ∃ c : Fin 4, ∀ t : Fin 4, v ∈ S t ↔ t = c := by
  intro S
  obtain ⟨B, hB⟩ := card_eq_one.mp hv_d1
  have hBm : B ∈ L3.filter fun b => v ∈ b := by rw [hB]; exact mem_singleton_self B
  have hBL3 : B ∈ L3 := (mem_filter.mp hBm).1
  have hvB : v ∈ B := (mem_filter.mp hBm).2
  let B' : ↑L3 := ⟨B, hBL3⟩
  have hlt4 : (c7 B').1 < 4 := by
    have hne6 : c7 B' ≠ 6 := fun h => hnb1 ((hc7_6 B').mp h ▸ hvB)
    have hne4 : c7 B' ≠ 4 := fun h => hnt4 (congrArg Subtype.val ((hc7_4 B').mp h) ▸ hvB)
    have hne5 : c7 B' ≠ 5 := fun h => hnt5 (congrArg Subtype.val ((hc7_5 B').mp h) ▸ hvB)
    have h7 := (c7 B').2
    have hv6 : (c7 B').1 ≠ 6 := fun h => hne6 (Fin.ext h)
    have hv4 : (c7 B').1 ≠ 4 := fun h => hne4 (Fin.ext h)
    have hv5 : (c7 B').1 ≠ 5 := fun h => hne5 (Fin.ext h)
    omega
  refine ⟨⟨(c7 B').1, hlt4⟩, fun t => ⟨fun hvt => ?_, fun ht => ?_⟩⟩
  · obtain ⟨A, hA, hvA⟩ := mem_biUnion.mp hvt
    have hA_eq : A.1 = B := mem_singleton.mp (hB ▸ mem_filter.mpr ⟨A.2, hvA⟩)
    have hAB : A = B' := Subtype.ext hA_eq
    have hcA := (mem_filter.mp hA).2
    rw [hAB] at hcA
    exact Fin.ext (congrArg (Fin.val : Fin 7 → ℕ) hcA).symm
  · subst ht; exact mem_biUnion.mpr ⟨B', mem_filter.mpr ⟨mem_univ _, Fin.ext rfl⟩, hvB⟩

lemma unique_fin4_of_d3_2_one_excl (L3 : Finset (Finset (Fin 13)))
    (c7 : ↑L3 → Fin 7)
    (v : Fin 13) (hv_d2 : (L3.filter fun b => v ∈ b).card = 2)
    (X : Finset (Fin 13)) (hXL3 : X ∈ L3) (hvX : v ∈ X)
    (hX_ge4 : 4 ≤ (c7 ⟨X, hXL3⟩).1)
    (hX_excl : ∀ A : ↑L3, 4 ≤ (c7 A).1 → v ∈ A.1 → A.1 = X) :
    let S : Fin 4 → Finset (Fin 13) := fun t =>
      (Finset.univ.filter fun A : ↑L3 => c7 A = ⟨t.1, by omega⟩).biUnion (·.1)
    ∃ c : Fin 4, ∀ t : Fin 4, v ∈ S t ↔ t = c := by
  intro S
  have hcard1 : ((L3.filter fun b => v ∈ b).erase X).card = 1 := by
    rw [card_erase_of_mem (mem_filter.mpr ⟨hXL3, hvX⟩), hv_d2]
  obtain ⟨B, hB⟩ := card_eq_one.mp hcard1
  have hBm := mem_erase.mp (hB.symm ▸ mem_singleton_self B)
  have hBX : B ≠ X := hBm.1
  have hBL3 : B ∈ L3 := (mem_filter.mp hBm.2).1
  have hvB : v ∈ B := (mem_filter.mp hBm.2).2
  let B' : ↑L3 := ⟨B, hBL3⟩
  have hlt4 : (c7 B').1 < 4 := by
    by_contra hge
    exact hBX (hX_excl B' (by omega) hvB)
  refine ⟨⟨(c7 B').1, hlt4⟩, fun t => ⟨fun hvt => ?_, fun ht => ?_⟩⟩
  · obtain ⟨A, hA, hvA⟩ := mem_biUnion.mp hvt
    have hcA := (mem_filter.mp hA).2
    have hAX : A.1 ≠ X := fun heq => by
      have : A = ⟨X, hXL3⟩ := Subtype.ext heq
      rw [this] at hcA
      have := congrArg (Fin.val : Fin 7 → ℕ) hcA; dsimp at this; omega
    have hA_eq : A.1 = B := mem_singleton.mp (hB ▸ mem_erase.mpr ⟨hAX, mem_filter.mpr ⟨A.2, hvA⟩⟩)
    have hAB : A = B' := Subtype.ext hA_eq
    rw [hAB] at hcA
    exact Fin.ext (congrArg (Fin.val : Fin 7 → ℕ) hcA).symm
  · subst ht; exact mem_biUnion.mpr ⟨B', mem_filter.mpr ⟨mem_univ _, Fin.ext rfl⟩, hvB⟩

lemma two_fin4_of_d3_2_out (L3 : Finset (Finset (Fin 13))) (b₁ : Finset (Fin 13))
    (c7 : ↑L3 → Fin 7) (hc7 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c7 A ≠ c7 B)
    (hc7_6 : ∀ A : ↑L3, c7 A = 6 ↔ A.1 = b₁)
    (t₄ t₅ : ↑L3) (hc7_4 : ∀ A : ↑L3, c7 A = 4 ↔ A = t₄) (hc7_5 : ∀ A : ↑L3, c7 A = 5 ↔ A = t₅)
    (v : Fin 13) (hv_d2 : (L3.filter fun b => v ∈ b).card = 2)
    (hnb1 : v ∉ b₁) (hnt4 : v ∉ t₄.1) (hnt5 : v ∉ t₅.1) :
    let S : Fin 4 → Finset (Fin 13) := fun t =>
      (Finset.univ.filter fun A : ↑L3 => c7 A = ⟨t.1, by omega⟩).biUnion (·.1)
    ∃ c1 c2 : Fin 4, c1.1 < c2.1 ∧ ∀ t : Fin 4, v ∈ S t ↔ t = c1 ∨ t = c2 := by
  intro S
  obtain ⟨B₁, B₂, hBne, hBeq⟩ := card_eq_two.mp hv_d2
  have h1m := mem_filter.mp (hBeq.symm ▸ mem_insert_self B₁ {B₂})
  have h2m := mem_filter.mp (hBeq.symm ▸ mem_insert_of_mem (mem_singleton_self B₂))
  let A₁ : ↑L3 := ⟨B₁, h1m.1⟩
  let A₂ : ↑L3 := ⟨B₂, h2m.1⟩
  have hlt4 : ∀ A : ↑L3, v ∈ A.1 → (c7 A).1 < 4 := fun A hvA => by
    have hne6 : c7 A ≠ 6 := fun h => hnb1 ((hc7_6 A).mp h ▸ hvA)
    have hne4 : c7 A ≠ 4 := fun h => hnt4 (congrArg Subtype.val ((hc7_4 A).mp h) ▸ hvA)
    have hne5 : c7 A ≠ 5 := fun h => hnt5 (congrArg Subtype.val ((hc7_5 A).mp h) ▸ hvA)
    have h7 := (c7 A).2
    have hv6 : (c7 A).1 ≠ 6 := fun h => hne6 (Fin.ext h)
    have hv4 : (c7 A).1 ≠ 4 := fun h => hne4 (Fin.ext h)
    have hv5 : (c7 A).1 ≠ 5 := fun h => hne5 (Fin.ext h)
    omega
  have hcne : c7 A₁ ≠ c7 A₂ := hc7 A₁ A₂ (fun h => hBne (congrArg Subtype.val h)) ⟨v, mem_inter.mpr ⟨h1m.2, h2m.2⟩⟩
  let a1 : Fin 4 := ⟨(c7 A₁).1, hlt4 A₁ h1m.2⟩
  let a2 : Fin 4 := ⟨(c7 A₂).1, hlt4 A₂ h2m.2⟩
  have hane : a1 ≠ a2 := fun h => hcne (Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) h))
  have hiff : ∀ t : Fin 4, v ∈ S t ↔ t = a1 ∨ t = a2 := fun t => by
    constructor
    · intro hvt
      obtain ⟨A, hA, hvA⟩ := mem_biUnion.mp hvt
      have hmem := mem_insert.mp (hBeq ▸ mem_filter.mpr ⟨A.2, hvA⟩)
      have hcA := (mem_filter.mp hA).2
      rcases hmem with h1 | h2
      · left; have : A = A₁ := Subtype.ext h1; rw [this] at hcA; exact Fin.ext (congrArg Fin.val hcA).symm
      · right; have : A = A₂ := Subtype.ext (mem_singleton.mp h2); rw [this] at hcA; exact Fin.ext (congrArg Fin.val hcA).symm
    · rintro (rfl | rfl)
      · exact mem_biUnion.mpr ⟨A₁, mem_filter.mpr ⟨mem_univ _, Fin.ext rfl⟩, h1m.2⟩
      · exact mem_biUnion.mpr ⟨A₂, mem_filter.mpr ⟨mem_univ _, Fin.ext rfl⟩, h2m.2⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hane) with hlt | hgt
  · exact ⟨a1, a2, hlt, hiff⟩
  · exact ⟨a2, a1, hgt, fun t => (hiff t).trans or_comm⟩

lemma build_c7_perm (L L3 T : Finset (Finset (Fin 13)))
    (hL3_eq : L3 = L.filter fun b => 3 ≤ b.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (b₁ : Finset (Fin 13)) (hb₁L3 : b₁ ∈ L3)
    (hT_eq : T = L3.erase b₁) (hT3 : ∀ A ∈ T, A.card = 3)
    (c3 : ↑T → Fin 6)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hsz : ∀ c : Fin 6, (Finset.univ.filter fun A : ↑T => c3 A = c).card = if c.val < 4 then 2 else 1)
    (t₄ t₅ : ↑T) (ht4c : c3 t₄ = 4) (ht5c : c3 t₅ = 5)
    (σ : Equiv.Perm (Fin 4)) :
    let Sraw : Fin 4 → Finset (Fin 13) := fun c =>
      (Finset.univ.filter fun A : ↑T => c3 A = ⟨c.1, by omega⟩).biUnion (·.1)
    let c7 : ↑L3 → Fin 7 := fun A =>
      if hAb : A.1 = b₁ then 6
      else
        let c := c3 ⟨A.1, hT_eq.symm ▸ mem_erase.mpr ⟨hAb, A.2⟩⟩
        if hc4 : c.1 < 4 then ⟨(σ.symm ⟨c.1, hc4⟩).1, by omega⟩
        else ⟨c.1, by omega⟩
    let S : Fin 4 → Finset (Fin 13) := fun t =>
      (Finset.univ.filter fun A : ↑L3 => c7 A = ⟨t.1, by omega⟩).biUnion (·.1)
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c7 A ≠ c7 B) ∧
    (∀ A : ↑L3, c7 A = 6 ↔ A.1 = b₁) ∧
    (∀ A : ↑L3, c7 A = 4 ↔ A.1 = t₄.1) ∧
    (∀ A : ↑L3, c7 A = 5 ↔ A.1 = t₅.1) ∧
    (∀ t : Fin 4, (Finset.univ.filter fun A : ↑L3 => c7 A = ⟨t.1, by omega⟩).card = 2) ∧
    (∀ t : Fin 4, S t = Sraw (σ t)) ∧
    ((Finset.univ.filter fun A : ↑L3 => c7 A = 4).biUnion (·.1) = t₄.1) ∧
    ((Finset.univ.filter fun A : ↑L3 => c7 A = 5).biUnion (·.1) = t₅.1) ∧
    (∀ c : Fin 6, ((Finset.univ.filter fun A : ↑L3 => c7 A = ⟨c.1, by omega⟩).biUnion (·.1)).card ≤
      if c.1 < 4 then 6 else 3) ∧
    (∀ x y : Fin 4, x ≠ y → (S x ∩ S y).card ≤ 4) := by
  intro Sraw c7 S
  have hT_sub : T ⊆ L3 := hT_eq ▸ erase_subset b₁ L3
  have hne_b1 : ∀ A : ↑T, A.1 ≠ b₁ := fun A => (mem_erase.mp (show A.1 ∈ L3.erase b₁ from hT_eq ▸ A.2)).1
  have hc7_6 : ∀ A : ↑L3, c7 A = 6 ↔ A.1 = b₁ := fun A => by
    dsimp only [c7]; split_ifs with h1 h2
    · exact ⟨fun _ => h1, fun _ => rfl⟩
    · constructor
      · intro h; have := congrArg Fin.val h; dsimp at this; omega
      · intro h; exact absurd h h1
    · constructor
      · intro h; have := congrArg Fin.val h; dsimp at this
        have := (c3 ⟨A.1, hT_eq.symm ▸ mem_erase.mpr ⟨h1, A.2⟩⟩).2; omega
      · intro h; exact absurd h h1
  have hc7_prop : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c7 A ≠ c7 B := by
    intro A B hne hint heq
    by_cases hAb : A.1 = b₁
    · have hBb : B.1 = b₁ := (hc7_6 B).mp (heq.symm.trans ((hc7_6 A).mpr hAb))
      exact hne (Subtype.ext (hAb.trans hBb.symm))
    · by_cases hBb : B.1 = b₁
      · exact hAb ((hc7_6 A).mp (heq.trans ((hc7_6 B).mpr hBb)))
      · let A' : ↑T := ⟨A.1, hT_eq.symm ▸ mem_erase.mpr ⟨hAb, A.2⟩⟩
        let B' : ↑T := ⟨B.1, hT_eq.symm ▸ mem_erase.mpr ⟨hBb, B.2⟩⟩
        have hne' : A' ≠ B' := fun h => hne (Subtype.ext (congrArg (Subtype.val : ↑T → Finset (Fin 13)) h))
        have hcne : c3 A' ≠ c3 B' := hc3 A' B' hne' hint
        dsimp only [c7] at heq
        rw [dif_neg hAb, dif_neg hBb] at heq
        split_ifs at heq with h1 h2 h2
        · have hv : σ.symm ⟨(c3 A').1, h1⟩ = σ.symm ⟨(c3 B').1, h2⟩ := Fin.ext (congrArg (Fin.val : Fin 7 → ℕ) heq)
          have := σ.symm.injective hv
          exact hcne (Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) this))
        · have := congrArg (Fin.val : Fin 7 → ℕ) heq; dsimp at this; omega
        · have := congrArg (Fin.val : Fin 7 → ℕ) heq; dsimp at this; omega
        · exact hcne (Fin.ext (congrArg (Fin.val : Fin 7 → ℕ) heq))
  have hc7_4 : ∀ A : ↑L3, c7 A = 4 ↔ A.1 = t₄.1 := fun A => by
    constructor
    · intro h
      have hAb : A.1 ≠ b₁ := fun hb => by rw [(hc7_6 A).mpr hb] at h; exact absurd h (by decide)
      let A' : ↑T := ⟨A.1, hT_eq.symm ▸ mem_erase.mpr ⟨hAb, A.2⟩⟩
      dsimp only [c7] at h; rw [dif_neg hAb] at h
      split_ifs at h with hc4
      · have := congrArg (Fin.val : Fin 7 → ℕ) h; dsimp at this; omega
      · have hc4' : c3 A' = 4 := Fin.ext (congrArg (Fin.val : Fin 7 → ℕ) h)
        have hcard1 : (Finset.univ.filter fun B : ↑T => c3 B = 4).card = 1 := by simpa using hsz 4
        obtain ⟨u, hu⟩ := card_eq_one.mp hcard1
        have hA'u : A' = u := mem_singleton.mp (hu ▸ mem_filter.mpr ⟨mem_univ _, hc4'⟩)
        have ht4u : t₄ = u := mem_singleton.mp (hu ▸ mem_filter.mpr ⟨mem_univ _, ht4c⟩)
        exact congrArg Subtype.val (hA'u.trans ht4u.symm)
    · intro h
      have hAb : A.1 ≠ b₁ := h ▸ hne_b1 t₄
      have hAeq : (⟨A.1, hT_eq.symm ▸ mem_erase.mpr ⟨hAb, A.2⟩⟩ : ↑T) = t₄ := Subtype.ext h
      simp only [c7, dif_neg hAb, hAeq, ht4c, dif_neg (by decide : ¬ (4 : Fin 6).1 < 4)]; rfl
  have hc7_5 : ∀ A : ↑L3, c7 A = 5 ↔ A.1 = t₅.1 := fun A => by
    constructor
    · intro h
      have hAb : A.1 ≠ b₁ := fun hb => by rw [(hc7_6 A).mpr hb] at h; exact absurd h (by decide)
      let A' : ↑T := ⟨A.1, hT_eq.symm ▸ mem_erase.mpr ⟨hAb, A.2⟩⟩
      dsimp only [c7] at h; rw [dif_neg hAb] at h
      split_ifs at h with hc4
      · have := congrArg (Fin.val : Fin 7 → ℕ) h; dsimp at this; omega
      · have hc5' : c3 A' = 5 := Fin.ext (congrArg (Fin.val : Fin 7 → ℕ) h)
        have hcard1 : (Finset.univ.filter fun B : ↑T => c3 B = 5).card = 1 := by simpa using hsz 5
        obtain ⟨u, hu⟩ := card_eq_one.mp hcard1
        have hA'u : A' = u := mem_singleton.mp (hu ▸ mem_filter.mpr ⟨mem_univ _, hc5'⟩)
        have ht5u : t₅ = u := mem_singleton.mp (hu ▸ mem_filter.mpr ⟨mem_univ _, ht5c⟩)
        exact congrArg Subtype.val (hA'u.trans ht5u.symm)
    · intro h
      have hAb : A.1 ≠ b₁ := h ▸ hne_b1 t₅
      have hAeq : (⟨A.1, hT_eq.symm ▸ mem_erase.mpr ⟨hAb, A.2⟩⟩ : ↑T) = t₅ := Subtype.ext h
      simp only [c7, dif_neg hAb, hAeq, ht5c, dif_neg (by decide : ¬ (5 : Fin 6).1 < 4)]; rfl
  have hc7_fin4 : ∀ (A : ↑L3) (t : Fin 4), c7 A = ⟨t.1, by omega⟩ ↔
      ∃ hAb : A.1 ≠ b₁, c3 ⟨A.1, hT_eq.symm ▸ mem_erase.mpr ⟨hAb, A.2⟩⟩ = ⟨(σ t).1, by omega⟩ := by
    intro A t
    constructor
    · intro h
      have hAb : A.1 ≠ b₁ := fun hb => by rw [(hc7_6 A).mpr hb] at h; have := congrArg (Fin.val : Fin 7 → ℕ) h; dsimp at this; omega
      refine ⟨hAb, ?_⟩
      dsimp only [c7] at h; rw [dif_neg hAb] at h
      split_ifs at h with hc4
      · have hv : σ.symm ⟨(c3 ⟨A.1, _⟩).1, hc4⟩ = t := Fin.ext (congrArg (Fin.val : Fin 7 → ℕ) h)
        have hσ := congrArg σ hv; rw [Equiv.apply_symm_apply] at hσ
        exact Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) hσ)
      · have := congrArg (Fin.val : Fin 7 → ℕ) h; dsimp at this; omega
    · rintro ⟨hAb, hc⟩
      simp only [c7, dif_neg hAb, hc]
      rw [dif_pos (σ t).2]
      exact Fin.ext (by simp [Fin.eta])
  have hc7_sz4 : ∀ t : Fin 4, (Finset.univ.filter fun A : ↑L3 => c7 A = ⟨t.1, by omega⟩).card = 2 := by
    intro t
    have hbij : (Finset.univ.filter fun A : ↑L3 => c7 A = ⟨t.1, by omega⟩).card =
        (Finset.univ.filter fun A : ↑T => c3 A = ⟨(σ t).1, by omega⟩).card := by
      refine Finset.card_bij (fun A hA => ⟨A.1, hT_eq.symm ▸ mem_erase.mpr ⟨((hc7_fin4 A t).mp (mem_filter.mp hA).2).1, A.2⟩⟩) ?_ ?_ ?_
      · intro A hA; exact mem_filter.mpr ⟨mem_univ _, ((hc7_fin4 A t).mp (mem_filter.mp hA).2).2⟩
      · intro A₁ _ A₂ _ heq; exact Subtype.ext (congrArg (Subtype.val : ↑T → Finset (Fin 13)) heq)
      · intro B hB
        refine ⟨⟨B.1, hT_sub B.2⟩, mem_filter.mpr ⟨mem_univ _, (hc7_fin4 ⟨B.1, hT_sub B.2⟩ t).mpr ⟨hne_b1 B, (mem_filter.mp hB).2⟩⟩, Subtype.ext rfl⟩
    rw [hbij]; simpa [(σ t).2] using hsz ⟨(σ t).1, by omega⟩
  have hS_eq : ∀ t : Fin 4, S t = Sraw (σ t) := fun t => by
    ext v; simp only [S, Sraw, mem_biUnion, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨A, hc, hv⟩
      obtain ⟨hAb, hc3'⟩ := (hc7_fin4 A t).mp hc
      exact ⟨⟨A.1, hT_eq.symm ▸ mem_erase.mpr ⟨hAb, A.2⟩⟩, hc3', hv⟩
    · rintro ⟨B, hc3', hv⟩
      exact ⟨⟨B.1, hT_sub B.2⟩, (hc7_fin4 ⟨B.1, hT_sub B.2⟩ t).mpr ⟨hne_b1 B, hc3'⟩, hv⟩
  have hS4_eq : (Finset.univ.filter fun A : ↑L3 => c7 A = 4).biUnion (·.1) = t₄.1 := by
    ext v; simp only [mem_biUnion, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨A, h4, hv⟩; rwa [(hc7_4 A).mp h4] at hv
    · intro hv; exact ⟨⟨t₄.1, hT_sub t₄.2⟩, (hc7_4 _).mpr rfl, hv⟩
  have hS5_eq : (Finset.univ.filter fun A : ↑L3 => c7 A = 5).biUnion (·.1) = t₅.1 := by
    ext v; simp only [mem_biUnion, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨A, h5, hv⟩; rwa [(hc7_5 A).mp h5] at hv
    · intro hv; exact ⟨⟨t₅.1, hT_sub t₅.2⟩, (hc7_5 _).mpr rfl, hv⟩
  have hS7_sz : ∀ c : Fin 6, ((Finset.univ.filter fun A : ↑L3 => c7 A = ⟨c.1, by omega⟩).biUnion (·.1)).card ≤
      if c.1 < 4 then 6 else 3 := fun c => by
    by_cases hc4 : c.1 < 4
    · rw [if_pos hc4]
      calc ((Finset.univ.filter fun A : ↑L3 => c7 A = ⟨c.1, by omega⟩).biUnion (·.1)).card
          ≤ ∑ A ∈ Finset.univ.filter (fun A : ↑L3 => c7 A = ⟨c.1, by omega⟩), A.1.card := card_biUnion_le
        _ ≤ ∑ _A ∈ Finset.univ.filter (fun A : ↑L3 => c7 A = ⟨c.1, by omega⟩), 3 :=
            sum_le_sum fun A hA => by
              have hAb := ((hc7_fin4 A ⟨c.1, hc4⟩).mp (mem_filter.mp hA).2).1
              exact (hT3 A.1 (hT_eq.symm ▸ mem_erase.mpr ⟨hAb, A.2⟩)).le
        _ = 6 := by rw [sum_const, hc7_sz4 ⟨c.1, hc4⟩]; decide
    · rw [if_neg hc4]
      have h45 : c.1 = 4 ∨ c.1 = 5 := by have := c.2; omega
      rcases h45 with h4 | h5
      · have hfeq : (⟨c.1, by omega⟩ : Fin 7) = 4 := Fin.ext h4
        rw [hfeq, hS4_eq, hT3 t₄.1 t₄.2]
      · have hfeq : (⟨c.1, by omega⟩ : Fin 7) = 5 := Fin.ext h5
        rw [hfeq, hS5_eq, hT3 t₅.1 t₅.2]
  have hS_inter : ∀ x y : Fin 4, x ≠ y → (S x ∩ S y).card ≤ 4 := fun x y hxy => by
    let Fx := Finset.univ.filter fun A : ↑L3 => c7 A = ⟨x.1, by omega⟩
    let Fy := Finset.univ.filter fun A : ↑L3 => c7 A = ⟨y.1, by omega⟩
    have hsub : S x ∩ S y ⊆ (Fx ×ˢ Fy).biUnion fun p => p.1.1 ∩ p.2.1 := fun v hv => by
      obtain ⟨hvx, hvy⟩ := mem_inter.mp hv
      obtain ⟨Ax, hAx, hvAx⟩ := mem_biUnion.mp hvx
      obtain ⟨Ay, hAy, hvAy⟩ := mem_biUnion.mp hvy
      exact mem_biUnion.mpr ⟨(Ax, Ay), mem_product.mpr ⟨hAx, hAy⟩, mem_inter.mpr ⟨hvAx, hvAy⟩⟩
    calc (S x ∩ S y).card
        ≤ ∑ p ∈ Fx ×ˢ Fy, (p.1.1 ∩ p.2.1).card := (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ _p ∈ Fx ×ˢ Fy, 1 := sum_le_sum fun p hp => by
          obtain ⟨h1, h2⟩ := mem_product.mp hp
          have hne : p.1.1 ≠ p.2.1 := fun heq => by
            have hp12 : p.1 = p.2 := Subtype.ext heq
            have hc1 := (mem_filter.mp h1).2; have hc2 := (mem_filter.mp h2).2
            rw [hp12] at hc1; rw [hc1] at hc2
            exact hxy (Fin.ext (congrArg (Fin.val : Fin 7 → ℕ) hc2))
          have hL3_sub : L3 ⊆ L := fun a ha => (mem_filter.mp (show a ∈ L.filter fun b => 3 ≤ b.card from hL3_eq ▸ ha)).1
          exact hlin p.1.1 (hL3_sub p.1.2) p.2.1 (hL3_sub p.2.2) hne
      _ = 4 := by rw [sum_const, smul_eq_mul, mul_one, card_product, hc7_sz4 x, hc7_sz4 y]
  exact ⟨hc7_prop, hc7_6, hc7_4, hc7_5, hc7_sz4, hS_eq, hS4_eq, hS5_eq, hS7_sz, hS_inter⟩

lemma l1_fin4_props (L3 : Finset (Finset (Fin 13))) (b₁ : Finset (Fin 13))
    (c7 : ↑L3 → Fin 7) (hc7 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c7 A ≠ c7 B)
    (hc7_6 : ∀ A : ↑L3, c7 A = 6 ↔ A.1 = b₁)
    (t₄ t₅ : ↑L3) (hc7_4 : ∀ A : ↑L3, c7 A = 4 ↔ A.1 = t₄.1) (hc7_5 : ∀ A : ↑L3, c7 A = 5 ↔ A.1 = t₅.1)
    (D4i D5i D0i' : Finset (Fin 13))
    (hD4i : ∀ v ∈ D4i, (L3.filter fun b => v ∈ b).card = 2 ∧ v ∉ b₁ ∧ v ∈ t₄.1 ∧ v ∉ t₅.1)
    (hD5i : ∀ v ∈ D5i, (L3.filter fun b => v ∈ b).card = 2 ∧ v ∉ b₁ ∧ v ∈ t₅.1 ∧ v ∉ t₄.1)
    (hD0i : ∀ v ∈ D0i', (L3.filter fun b => v ∈ b).card = 2 ∧ v ∉ b₁ ∧ v ∉ t₄.1 ∧ v ∉ t₅.1)
    (hd45 : Disjoint D4i D5i) (hd40 : Disjoint D4i D0i') (hd50 : Disjoint D5i D0i') :
    let S : Fin 4 → Finset (Fin 13) := fun t =>
      (Finset.univ.filter fun A : ↑L3 => c7 A = ⟨t.1, by omega⟩).biUnion (·.1)
    let L1 := D4i ∪ D5i ∪ D0i'
    (∀ v ∈ L1, (Finset.univ.filter fun t : Fin 4 => v ∈ S t).card ≤ 2) ∧
    ∑ t : Fin 4, (L1.filter fun v => v ∈ S t).card = D4i.card + D5i.card + 2 * D0i'.card := by
  intro S L1
  have hcnt4 : ∀ v ∈ D4i, (Finset.univ.filter fun t : Fin 4 => v ∈ S t).card = 1 := fun v hv => by
    obtain ⟨hd2, hnb, hv4, hnt5⟩ := hD4i v hv
    have h4ge : 4 ≤ (c7 t₄).1 := by rw [(hc7_4 t₄).mpr rfl]; decide
    have hexcl : ∀ A : ↑L3, 4 ≤ (c7 A).1 → v ∈ A.1 → A.1 = t₄.1 := fun A hge hvA => by
      have h7 := (c7 A).2
      have hcases : c7 A = 4 ∨ c7 A = 5 ∨ c7 A = 6 := by
        rcases show (c7 A).1 = 4 ∨ (c7 A).1 = 5 ∨ (c7 A).1 = 6 by omega with h | h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Fin.ext h))
      rcases hcases with h4 | h5 | h6
      · exact (hc7_4 A).mp h4
      · exact absurd ((hc7_5 A).mp h5 ▸ hvA) hnt5
      · exact absurd ((hc7_6 A).mp h6 ▸ hvA) hnb
    obtain ⟨c, hc⟩ := unique_fin4_of_d3_2_one_excl L3 c7 v hd2 t₄.1 t₄.2 hv4 h4ge hexcl
    have heq : (Finset.univ.filter fun t : Fin 4 => v ∈ S t) = {c} := by
      ext t; simp only [mem_filter, mem_univ, true_and, mem_singleton]; exact hc t
    rw [heq, card_singleton]
  have hcnt5 : ∀ v ∈ D5i, (Finset.univ.filter fun t : Fin 4 => v ∈ S t).card = 1 := fun v hv => by
    obtain ⟨hd2, hnb, hv5, hnt4⟩ := hD5i v hv
    have h5ge : 4 ≤ (c7 t₅).1 := by rw [(hc7_5 t₅).mpr rfl]; decide
    have hexcl : ∀ A : ↑L3, 4 ≤ (c7 A).1 → v ∈ A.1 → A.1 = t₅.1 := fun A hge hvA => by
      have h7 := (c7 A).2
      have hcases : c7 A = 4 ∨ c7 A = 5 ∨ c7 A = 6 := by
        rcases show (c7 A).1 = 4 ∨ (c7 A).1 = 5 ∨ (c7 A).1 = 6 by omega with h | h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Fin.ext h))
      rcases hcases with h4 | h5 | h6
      · exact absurd ((hc7_4 A).mp h4 ▸ hvA) hnt4
      · exact (hc7_5 A).mp h5
      · exact absurd ((hc7_6 A).mp h6 ▸ hvA) hnb
    obtain ⟨c, hc⟩ := unique_fin4_of_d3_2_one_excl L3 c7 v hd2 t₅.1 t₅.2 hv5 h5ge hexcl
    have heq : (Finset.univ.filter fun t : Fin 4 => v ∈ S t) = {c} := by
      ext t; simp only [mem_filter, mem_univ, true_and, mem_singleton]; exact hc t
    rw [heq, card_singleton]
  have hcnt0 : ∀ v ∈ D0i', (Finset.univ.filter fun t : Fin 4 => v ∈ S t).card = 2 := fun v hv => by
    obtain ⟨hd2, hnb, hnt4, hnt5⟩ := hD0i v hv
    obtain ⟨c1, c2, hlt, hc⟩ := two_fin4_of_d3_2_out L3 b₁ c7 hc7 hc7_6 t₄ t₅
      (fun A => (hc7_4 A).trans ⟨Subtype.ext, congrArg Subtype.val⟩)
      (fun A => (hc7_5 A).trans ⟨Subtype.ext, congrArg Subtype.val⟩)
      v hd2 hnb hnt4 hnt5
    have heq : (Finset.univ.filter fun t : Fin 4 => v ∈ S t) = {c1, c2} := by
      ext t; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]; exact hc t
    rw [heq, card_pair (Fin.ne_of_lt hlt)]
  refine ⟨fun v hv => ?_, ?_⟩
  · simp only [L1, mem_union] at hv
    rcases hv with (h | h) | h
    · rw [hcnt4 v h]; omega
    · rw [hcnt5 v h]; omega
    · rw [hcnt0 v h]
  · have hswap : ∑ t : Fin 4, (L1.filter fun v => v ∈ S t).card =
        ∑ v ∈ L1, (Finset.univ.filter fun t : Fin 4 => v ∈ S t).card := by
      simp_rw [card_filter]; exact sum_comm
    rw [hswap]
    have hd1 : Disjoint (D4i ∪ D5i) D0i' := disjoint_union_left.mpr ⟨hd40, hd50⟩
    rw [sum_union hd1, sum_union hd45,
      sum_congr rfl hcnt4, sum_congr rfl hcnt5, sum_congr rfl hcnt0,
      sum_const, sum_const, sum_const, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    omega

lemma disjoint_seven_buckets (L3 : Finset (Finset (Fin 13))) (b₁ t₄ t₅ : Finset (Fin 13))
    (ht4L3 : t₄ ∈ L3) (ht5L3 : t₅ ∈ L3) (hne45 : t₄ ≠ t₅)
    (H0 H4 H5 Hrest D4 D5 D0 : Finset (Fin 13))
    (hH0 : H0 = (Finset.univ \ b₁).filter fun v => (L3.filter fun b => v ∈ b).card = 0)
    (hH4 : H4 = (t₄ \ b₁).filter fun v => (L3.filter fun b => v ∈ b).card = 1)
    (hH5 : H5 = (t₅ \ b₁).filter fun v => (L3.filter fun b => v ∈ b).card = 1)
    (hHrest : Hrest = ((Finset.univ \ b₁).filter fun v => (L3.filter fun b => v ∈ b).card = 1 ∧ v ∉ t₄ ∧ v ∉ t₅))
    (hD4 : D4 = ((t₄ \ b₁) \ t₅).filter fun v => (L3.filter fun b => v ∈ b).card = 2)
    (hD5 : D5 = ((t₅ \ b₁) \ t₄).filter fun v => (L3.filter fun b => v ∈ b).card = 2)
    (hD0 : D0 = (Finset.univ \ b₁).filter fun v => (L3.filter fun b => v ∈ b).card = 2 ∧ v ∉ t₄ ∧ v ∉ t₅) :
    Pairwise fun i j : Fin 7 => Disjoint
      (match i.1 with | 0 => H0 | 1 => H4 | 2 => H5 | 3 => Hrest | 4 => D4 | 5 => D5 | _ => D0)
      (match j.1 with | 0 => H0 | 1 => H4 | 2 => H5 | 3 => Hrest | 4 => D4 | 5 => D5 | _ => D0) := by
  let f : Fin 7 → Finset (Fin 13) := fun i =>
    match i.1 with | 0 => H0 | 1 => H4 | 2 => H5 | 3 => Hrest | 4 => D4 | 5 => D5 | _ => D0
  let tag : Fin 13 → ℕ := fun v =>
    let d := (L3.filter fun b => v ∈ b).card
    if d = 0 then 0
    else if d = 1 then (if v ∈ t₄ then 1 else if v ∈ t₅ then 2 else 3)
    else if v ∈ t₄ ∧ v ∉ t₅ then 4 else if v ∈ t₅ ∧ v ∉ t₄ then 5 else 6
  have h45 : ∀ v, (L3.filter fun b => v ∈ b).card = 1 → v ∈ t₄ → v ∉ t₅ := fun v hd hv4 hv5 => by
    have hsub : ({t₄, t₅} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b := by
      intro b hb; simp only [mem_insert, mem_singleton] at hb
      rcases hb with rfl | rfl
      · exact mem_filter.mpr ⟨ht4L3, hv4⟩
      · exact mem_filter.mpr ⟨ht5L3, hv5⟩
    have := card_le_card hsub; rw [card_pair hne45] at this; omega
  have htag : ∀ (i : Fin 7) (v : Fin 13), v ∈ f i → tag v = i.1 := by
    intro i v hv
    fin_cases i
    · change v ∈ H0 at hv; rw [hH0] at hv; have h0 := (mem_filter.mp hv).2; dsimp only [tag]; rw [h0]; rfl
    · change v ∈ H4 at hv; rw [hH4] at hv; obtain ⟨hm, h1⟩ := mem_filter.mp hv
      dsimp only [tag]; rw [h1, if_neg (by decide), if_pos rfl, if_pos (mem_sdiff.mp hm).1]
    · change v ∈ H5 at hv; rw [hH5] at hv; obtain ⟨hm, h1⟩ := mem_filter.mp hv
      have hnt4 : v ∉ t₄ := fun h4 => h45 v h1 h4 (mem_sdiff.mp hm).1
      dsimp only [tag]; rw [h1, if_neg (by decide), if_pos rfl, if_neg hnt4, if_pos (mem_sdiff.mp hm).1]
    · change v ∈ Hrest at hv; rw [hHrest] at hv; obtain ⟨_, h1, hnt4, hnt5⟩ := mem_filter.mp hv
      dsimp only [tag]; rw [h1, if_neg (by decide), if_pos rfl, if_neg hnt4, if_neg hnt5]
    · change v ∈ D4 at hv; rw [hD4] at hv; obtain ⟨hm, h2⟩ := mem_filter.mp hv
      obtain ⟨h4, hnt5⟩ := mem_sdiff.mp hm
      dsimp only [tag]; rw [h2, if_neg (by decide), if_neg (by decide), if_pos ⟨(mem_sdiff.mp h4).1, hnt5⟩]
    · change v ∈ D5 at hv; rw [hD5] at hv; obtain ⟨hm, h2⟩ := mem_filter.mp hv
      obtain ⟨h5, hnt4⟩ := mem_sdiff.mp hm
      dsimp only [tag]; rw [h2, if_neg (by decide), if_neg (by decide),
        if_neg (fun h => hnt4 h.1), if_pos ⟨(mem_sdiff.mp h5).1, hnt4⟩]
    · change v ∈ D0 at hv; rw [hD0] at hv; obtain ⟨_, h2, hnt4, hnt5⟩ := mem_filter.mp hv
      dsimp only [tag]; rw [h2, if_neg (by decide), if_neg (by decide),
        if_neg (fun h => hnt4 h.1), if_neg (fun h => hnt5 h.1)]
  intro i j hij
  refine disjoint_left.mpr fun v hi hj => hij (Fin.ext ((htag i v hi).symm.trans (htag j v hj)))
lemma disjoint_vstar_seven (L3 : Finset (Finset (Fin 13))) (b₁ t₄ t₅ : Finset (Fin 13))
    (H0 H4 H5 Hrest Vstar D4 D5 D0 : Finset (Fin 13))
    (hH0 : H0 = (Finset.univ \ b₁).filter fun v => (L3.filter fun b => v ∈ b).card = 0)
    (hH4 : H4 = (t₄ \ b₁).filter fun v => (L3.filter fun b => v ∈ b).card = 1)
    (hH5 : H5 = (t₅ \ b₁).filter fun v => (L3.filter fun b => v ∈ b).card = 1)
    (hHrest : Hrest = (Finset.univ \ b₁).filter fun v => (L3.filter fun b => v ∈ b).card = 1 ∧ v ∉ t₄ ∧ v ∉ t₅)
    (hVstar : Vstar = ((t₄ ∩ t₅) \ b₁).filter fun v => (L3.filter fun b => v ∈ b).card = 2)
    (hD4 : D4 = ((t₄ \ b₁) \ t₅).filter fun v => (L3.filter fun b => v ∈ b).card = 2)
    (hD5 : D5 = ((t₅ \ b₁) \ t₄).filter fun v => (L3.filter fun b => v ∈ b).card = 2)
    (hD0 : D0 = (Finset.univ \ b₁).filter fun v => (L3.filter fun b => v ∈ b).card = 2 ∧ v ∉ t₄ ∧ v ∉ t₅) :
    ∀ i : Fin 7, Disjoint Vstar
      (match i.1 with | 0 => H0 | 1 => H4 | 2 => H5 | 3 => Hrest | 4 => D4 | 5 => D5 | _ => D0) := by
  intro i; refine disjoint_left.mpr fun v hv1 hv2 => ?_
  rw [hVstar] at hv1
  obtain ⟨h1, hd2⟩ := mem_filter.mp hv1
  obtain ⟨h45, _⟩ := mem_sdiff.mp h1
  obtain ⟨hv4, hv5⟩ := mem_inter.mp h45
  rcases i with ⟨k, hk⟩
  match k with
  | 0 => rw [hH0] at hv2; have := (mem_filter.mp hv2).2; omega
  | 1 => rw [hH4] at hv2; have := (mem_filter.mp hv2).2; omega
  | 2 => rw [hH5] at hv2; have := (mem_filter.mp hv2).2; omega
  | 3 => rw [hHrest] at hv2; have := (mem_filter.mp hv2).2.1; omega
  | 4 => rw [hD4] at hv2; exact (mem_sdiff.mp (mem_filter.mp hv2).1).2 hv5
  | 5 => rw [hD5] at hv2; exact (mem_sdiff.mp (mem_filter.mp hv2).1).2 hv4
  | 6 => rw [hD0] at hv2; exact (mem_filter.mp hv2).2.2.1 hv4
  | k + 7 => omega
private lemma bitOn_two_pow4 (a b t : Fin 4) (hab : a.1 < b.1) :
    bitOn ((1 <<< a.1) + (1 <<< b.1)) t.1 = decide (t = a ∨ t = b) := by
  fin_cases a <;> fin_cases b <;> fin_cases t <;> simp at hab ⊢ <;> decide
private lemma popcnt4_two_pow4 (a b : Fin 4) (hab : a.1 < b.1) :
    popcnt 4 ((1 <<< a.1) + (1 <<< b.1)) = 2 := by
  fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> decide
private lemma futcnt4_two_pow4 (a b t : Fin 4) (hab : a.1 < b.1) :
    (t = a → futcnt 4 t.1 ((1 <<< a.1) + (1 <<< b.1)) = 1) ∧
    (t = b → futcnt 4 t.1 ((1 <<< a.1) + (1 <<< b.1)) = 0) := by
  fin_cases a <;> fin_cases b <;> fin_cases t <;> simp at hab ⊢ <;> decide
private def bestIn45Eq (sm nh km hvs kov kl1 odLb maxOd r1 r2 : ℕ) : Prop :=
  r1 = (bestIn45 sm nh km hvs kov kl1 odLb maxOd).1 ∧
  r2 = (bestIn45 sm nh km hvs kov kl1 odLb maxOd).2
private lemma bestIn45_congr {sm nh1 nh2 km hvs kov kl1 od1 od2 mx r1 r2 : ℕ}
    (h1 : nh1 = nh2) (h2 : od1 = od2)
    (heq : bestIn45Eq sm nh1 km hvs kov kl1 od1 mx r1 r2) :
    (bestIn45 sm nh2 km hvs kov kl1 od2 mx).1 = r1 ∧
    (bestIn45 sm nh2 km hvs kov kl1 od2 mx).2 = r2 := by
  subst h1; subst h2; exact ⟨heq.1.symm, heq.2.symm⟩
private lemma kov_lt_three_sub_hvs (sm sLoc hd0 m4 m5 nRest hvs a4 a5 a0 : ℕ)
    (hvs_le : hvs < 2) (hnh_le : hd0 + m4 + m5 + nRest < 5) (hord : m4 + a4 ≤ m5 + a5) (hlim4 : m4 + hvs + a4 ≤ 3)
    (hmax_od : 4 * hd0 + 3 * (m4 + m5 + nRest) + 2 * (hvs + a4 + a5 + a0) ≤ if sm = 2 then 15 else 16) :
    let s5 := if 1 ≤ sm ∧ sLoc ≠ 2 then 1 else 0
    let rem5 := 4 - (hd0 + m4 + m5 + nRest - m5 + s5)
    a4 - min a4 rem5 < 3 - hvs := by
  dsimp only
  by_cases hs5 : 1 ≤ sm ∧ sLoc ≠ 2
  · rw [if_pos hs5]
    by_cases hsm2 : sm = 2
    · rw [if_pos hsm2] at hmax_od; omega
    · rw [if_neg hsm2] at hmax_od; omega
  · rw [if_neg hs5]
    by_cases hsm2 : sm = 2
    · rw [if_pos hsm2] at hmax_od; omega
    · rw [if_neg hsm2] at hmax_od; omega
private lemma phase1_arith_helper (hd0 m4 m5 nRest a4 a5 a0 u5 u4 u4o ai zv : ℕ)
    (hai_rem : ai ≤ 4 - (hd0 + m4 + m5 + nRest - m5 + u5))
    (h1 : hd0 + m4 + m5 + nRest - m5 + u5 ≤ 4)
    (h2 : m5 + u4o ≤ 4)
    (h3 : hd0 + m4 + m5 + nRest - m4 + u4 ≤ 5)
    (h4a : a5 ≤ 4 - (m5 + u4o))
    (h4b : a5 ≤ 5 - (hd0 + m4 + m5 + nRest - m4 + u4))
    (h5a : a0 ≤ (4 - (hd0 + m4 + m5 + nRest - m5 + u5) - ai) + (4 - (m5 + u4o) - a5))
    (h5b : a0 ≤ (4 - (hd0 + m4 + m5 + nRest - m5 + u5) - ai) + (5 - (hd0 + m4 + m5 + nRest - m4 + u4) - a5))
    (hz0 : zv ≤ a0)
    (h6a : zv ≤ 4 - (hd0 + m4 + m5 + nRest - m5 + u5) - ai)
    (h6b : zv ≤ 5 - (hd0 + m4 + m5 + nRest - m4 + u4) - a5 - (a0 - (4 - (hd0 + m4 + m5 + nRest - m5 + u5) - ai))) :
    hd0 + m4 + nRest + u5 + ai ≤ 4 ∧
    m5 + u4o + a5 ≤ 4 ∧
    hd0 + m5 + nRest + u4 + a5 ≤ 5 ∧
    a0 ≤ (4 - (hd0 + m4 + nRest + u5 + ai)) + min (4 - (m5 + u4o + a5)) (5 - (hd0 + m5 + nRest + u4 + a5)) ∧
    zv ≤ min a0 (min (4 - (hd0 + m4 + nRest + u5 + ai))
      (5 - (hd0 + m5 + nRest + u4 + a5) - (a0 - (4 - (hd0 + m4 + nRest + u5 + ai))))) := by
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · rw [← Nat.add_min_add_left]; exact le_min (by omega) (by omega)
  · exact le_min hz0 (le_min (by omega) (by omega))
private lemma phase1MainZ_unpack (sm sLoc hd0 m4 m5 nRest hvs a4 a5 a0 : ℕ)
    (hvs_le : hvs < 2) (hnh_le : hd0 + m4 + m5 + nRest < 5) (hord : m4 + a4 ≤ m5 + a5) (hlim4 : m4 + hvs + a4 ≤ 3)
    (hmax_od : 4 * hd0 + 3 * (m4 + m5 + nRest) + 2 * (hvs + a4 + a5 + a0) ≤ if sm = 2 then 15 else 16)
    (ha0 : a0 < 99) (h : phase1MainZ sm sLoc hd0 m4 m5 nRest hvs a4 a5 a0 ≤ a0) :
    ∃ s5 s4 a4i kov z r1 r2 : ℕ,
      let kl1 := a4i + a5 + (a0 - z)
      let outDef := 4 * hd0 + 3 * (m4 + m5 + nRest) + 2 * (hvs + a4 + a5 + a0)
      let maxOd := if sm = 2 then 15 else 16
      s5 ≤ 1 ∧ s4 ≤ 1 ∧
      (s5 = 1 ↔ 1 ≤ sm ∧ sLoc ≠ 2) ∧ (s4 = 1 ↔ sm = 2 ∨ sLoc = 2) ∧
      a4i ≤ a4 ∧ kov = a4 - a4i ∧ kov < 3 - hvs ∧
      z ≤ a0 ∧
      hd0 + m4 + nRest + s5 + a4i ≤ 4 ∧
      m5 + (if s4 = 1 ∧ s5 = 0 then 1 else 0) + a5 ≤ 4 ∧
      hd0 + m5 + nRest + s4 + a5 ≤ 5 ∧
      a0 ≤ (4 - (hd0 + m4 + nRest + s5 + a4i)) +
        min (4 - (m5 + (if s4 = 1 ∧ s5 = 0 then 1 else 0) + a5)) (5 - (hd0 + m5 + nRest + s4 + a5)) ∧
      z ≤ min a0 (min (4 - (hd0 + m4 + nRest + s5 + a4i))
        (5 - (hd0 + m5 + nRest + s4 + a5) - (a0 - (4 - (hd0 + m4 + nRest + s5 + a4i))))) ∧
      r1 ≠ 99 ∧ r1 ≤ a4i + a5 ∧ 16 - outDef + 1 ≤ r2 ∧
      bestIn45Eq sm (hd0 + (m4 + m5) + nRest) (m4 + m5) hvs kov kl1
        (4 * hd0 + 3 * ((m4 + m5) + nRest) + 2 * (hvs + kov + kl1)) maxOd r1 r2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := phase1MainZ_spec sm sLoc hd0 m4 m5 nRest hvs a4 a5 a0 ha0 h
  have hkov_lt := kov_lt_three_sub_hvs sm sLoc hd0 m4 m5 nRest hvs a4 a5 a0 hvs_le hnh_le hord hlim4 hmax_od
  let s5 : ℕ := if 1 ≤ sm ∧ sLoc ≠ 2 then 1 else 0
  let s4 : ℕ := if sm = 2 ∨ sLoc = 2 then 1 else 0
  let s4o : ℕ := if s4 = 1 ∧ s5 = 0 then 1 else 0
  let a4i : ℕ := min a4 (4 - (hd0 + m4 + m5 + nRest - m5 + s5))
  let kov : ℕ := a4 - a4i
  let z : ℕ := phase1MainZ sm sLoc hd0 m4 m5 nRest hvs a4 a5 a0
  let r := bestIn45 sm (hd0 + m4 + m5 + nRest) (m4 + m5) hvs kov (a4i + a5 + (a0 - z))
    (4 * hd0 + 3 * (hd0 + m4 + m5 + nRest - hd0) + 2 * (hvs + kov + (a4i + a5 + (a0 - z))))
    (if sm = 2 then 15 else 16)
  have hnh_eq : hd0 + m4 + m5 + nRest = hd0 + (m4 + m5) + nRest := Nat.add_assoc hd0 m4 m5 ▸ rfl
  have hsub_hd0 : hd0 + m4 + m5 + nRest - hd0 = (m4 + m5) + nRest := by
    clear h h1 h2 h3 h4 h5 h6 h7 h8 h9 hkov_lt r z kov a4i s4o s4 s5; omega
  have hbeq : r = bestIn45 sm (hd0 + (m4 + m5) + nRest) (m4 + m5) hvs kov (a4i + a5 + (a0 - z))
        (4 * hd0 + 3 * ((m4 + m5) + nRest) + 2 * (hvs + kov + (a4i + a5 + (a0 - z))))
        (if sm = 2 then 15 else 16) := by
    dsimp only [r]; rw [hsub_hd0, hnh_eq]
  have hr_sl : 16 - (4 * hd0 + 3 * (m4 + m5 + nRest) + 2 * (hvs + a4 + a5 + a0)) + 1 ≤ r.2 := by
    have h9' : 16 - (4 * hd0 + 3 * (hd0 + m4 + m5 + nRest - hd0) + 2 * (hvs + a4 + a5 + a0)) + 1 ≤ r.2 := h9
    rw [hsub_hd0] at h9'; exact h9'
  have hs5_le1 : s5 ≤ 1 := by dsimp only [s5]; split_ifs <;> decide
  have hs4_le1 : s4 ≤ 1 := by dsimp only [s4]; split_ifs <;> decide
  have hs5_iff : s5 = 1 ↔ 1 ≤ sm ∧ sLoc ≠ 2 := by dsimp only [s5]; split_ifs with hc <;> simp [hc]
  have hs4_iff : s4 = 1 ↔ sm = 2 ∨ sLoc = 2 := by dsimp only [s4]; split_ifs with hc <;> simp [hc]
  obtain ⟨hp1, hp2, hp3, hp4, hp5⟩ := phase1_arith_helper hd0 m4 m5 nRest a4 a5 a0 s5 s4 s4o a4i z
    (Nat.min_le_right _ _) h1 h2 h3
    (le_trans h4 (Nat.min_le_left _ _)) (le_trans h4 (Nat.min_le_right _ _))
    (h5.trans (Nat.add_le_add_left (Nat.sub_le_sub_right (Nat.min_le_left _ _) a5) _))
    (h5.trans (Nat.add_le_add_left (Nat.sub_le_sub_right (Nat.min_le_right _ _) a5) _))
    h (le_trans (le_trans h6 (Nat.min_le_right _ _)) (Nat.min_le_left _ _))
    (le_trans (le_trans h6 (Nat.min_le_right _ _)) (Nat.min_le_right _ _))
  exact ⟨s5, s4, a4i, kov, z, r.1, r.2,
    hs5_le1, hs4_le1, hs5_iff, hs4_iff, Nat.min_le_left _ _, rfl, hkov_lt,
    h, hp1, hp2, hp3, hp4, hp5,
    h7, h8, hr_sl,
    ⟨congrArg Prod.fst hbeq, congrArg Prod.snd hbeq⟩⟩
private lemma walk2A_args_helper (sm hd0 m4 m5 nRest b0 b1 b2 b3 hvs a4 a5 a0 a4i kov z : ℕ)
    (hm4_le : m4 ≤ 2) (hm5_le : m5 ≤ 2) (hnot22 : ¬ (m4 = 2 ∧ m5 = 2))
    (ha4i_le : a4i ≤ a4) (hkov_eq : kov = a4 - a4i) (hz_le : z ≤ a0)
    (hb_sum : b0 + b1 + b2 + b3 = nRest)
    (hmax_od : 4 * hd0 + 3 * (m4 + m5 + nRest) + 2 * (hvs + a4 + a5 + a0) ≤ if sm = 2 then 15 else 16) :
    let km := m4 + m5
    let kl1 := a4i + a5 + (a0 - z)
    km < 4 ∧
    4 * hd0 + 3 * km ≤ (if sm = 2 then 15 else 16) ∧
    b0 + b1 + b2 + b3 ≤ ((if sm = 2 then 15 else 16) - 4 * hd0 - 3 * km) / 3 ∧
    4 * hd0 + 3 * (km + b0 + b1 + b2 + b3) + 2 * (hvs + kov) ≤ (if sm = 2 then 15 else 16) ∧
    kl1 ≤ ((if sm = 2 then 15 else 16) - (4 * hd0 + 3 * (km + b0 + b1 + b2 + b3)) - 2 * (hvs + kov)) / 2 ∧
    hd0 + (m4 + m5) + nRest = hd0 + km + b0 + b1 + b2 + b3 ∧
    4 * hd0 + 3 * ((m4 + m5) + nRest) + 2 * (hvs + kov + kl1) =
      4 * hd0 + 3 * (km + b0 + b1 + b2 + b3) + 2 * (hvs + kov) + 2 * kl1 := by
  dsimp only
  generalize (if sm = 2 then 15 else 16) = M at hmax_od ⊢
  refine ⟨by omega, by omega, ?_, by omega, ?_, by omega, by omega⟩
  · exact (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  · exact (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
private lemma vsLen_le6 (sm hd0 m4 m5 nRest hvs a4 a5 a0 kov : ℕ)
    (hnh : hd0 + m4 + m5 + nRest < 5) (hkov : kov < 3 - hvs) (hkov_le : kov ≤ a4)
    (hmax : 4 * hd0 + 3 * (m4 + m5 + nRest) + 2 * (hvs + a4 + a5 + a0) ≤ if sm = 2 then 15 else 16) :
    hd0 + m4 + m5 + nRest + (if sm = 2 then 1 else 0) + hvs + kov ≤ 6 := by
  split_ifs at hmax ⊢ <;> omega
set_option maxHeartbeats 2400000 in

theorem close_H3_case2A_main (L L3 T : Finset (Finset (Fin 13)))
    (hL3_eq : L3 = L.filter fun b => 3 ≤ b.card)
    (hL3_card : L3.card = 11)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hMcore : E19Case2ACoreObstruction L L3)
    (hW12 : 12 ≤ (L3.biUnion id).card)
    (b₁ : Finset (Fin 13)) (hb₁L : b₁ ∈ L) (hb₁L3 : b₁ ∈ L3) (hb₁4 : b₁.card = 4)
    (hT_eq : T = L3.erase b₁) (hT3 : ∀ A ∈ T, A.card = 3)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (hd4 : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 4)
    (c3 : ↑T → Fin 6)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hsz : ∀ c : Fin 6, (Finset.univ.filter fun A : ↑T => c3 A = c).card = if c.val < 4 then 2 else 1)
    (t₄ t₅ : ↑T) (ht4c : c3 t₄ = 4) (ht5c : c3 t₅ = 5)
    (s_iso : Fin 13) (hs_in_b1 : s_iso ∈ b₁) (sm sLoc : ℕ) (hsm_lt : sm < 3) (hsLoc_lt : sLoc < if sm = 1 then 3 else 1)
    (hb1_only_s : ∀ v ∈ b₁, (L3.filter fun b => v ∈ b).card ≤ 2 → v = s_iso)
    (hsm_spec : (sm = 0 → ∀ v ∈ b₁, 3 ≤ (L3.filter fun b => v ∈ b).card) ∧
      (sm = 1 → s_iso ∈ b₁ ∧ (L3.filter fun b => s_iso ∈ b).card = 2 ∧
        (sLoc = 1 → s_iso ∈ t₄.1 ∧ s_iso ∉ t₅.1) ∧
        (sLoc = 2 → s_iso ∈ t₅.1 ∧ s_iso ∉ t₄.1) ∧
        (sLoc = 0 → s_iso ∉ t₄.1 ∧ s_iso ∉ t₅.1)) ∧
      (sm = 2 → s_iso ∈ b₁ ∧ (L3.filter fun b => s_iso ∈ b).card = 1 ∧ s_iso ∉ t₄.1 ∧ s_iso ∉ t₅.1))
    (H0 H4 H5 Hrest Vstar D4 D5 D0 : Finset (Fin 13))
    (hH0 : H0 = (Finset.univ \ b₁).filter fun v => (L3.filter fun b => v ∈ b).card = 0)
    (hH4 : H4 = (t₄.1 \ b₁).filter fun v => (L3.filter fun b => v ∈ b).card = 1)
    (hH5 : H5 = (t₅.1 \ b₁).filter fun v => (L3.filter fun b => v ∈ b).card = 1)
    (hHrest : Hrest = ((Finset.univ \ b₁).filter fun v => (L3.filter fun b => v ∈ b).card = 1 ∧ v ∉ t₄.1 ∧ v ∉ t₅.1))
    (hVstar : Vstar = ((t₄.1 ∩ t₅.1) \ b₁).filter fun v => (L3.filter fun b => v ∈ b).card = 2)
    (hD4 : D4 = ((t₄.1 \ b₁) \ t₅.1).filter fun v => (L3.filter fun b => v ∈ b).card = 2)
    (hD5 : D5 = ((t₅.1 \ b₁) \ t₄.1).filter fun v => (L3.filter fun b => v ∈ b).card = 2)
    (hD0 : D0 = (Finset.univ \ b₁).filter fun v => (L3.filter fun b => v ∈ b).card = 2 ∧ v ∉ t₄.1 ∧ v ∉ t₅.1)
    (hhd0_le : H0.card < 2) (hm4_le : H4.card ≤ 2) (hm5_le : H5.card ≤ 2)
    (hnot22 : ¬ (H4.card = 2 ∧ H5.card = 2))
    (hnh_le : H0.card + H4.card + H5.card + Hrest.card < 5)
    (hord : H4.card + D4.card ≤ H5.card + D5.card)
    (hvs_le : Vstar.card < 2)
    (hlim4 : H4.card + Vstar.card + D4.card ≤ 3)
    (hout_def : 4 * H0.card + 3 * (H4.card + H5.card + Hrest.card) + 2 * (Vstar.card + D4.card + D5.card + D0.card) ≤
      ∑ v ∈ Finset.univ \ b₁, (4 - (L3.filter fun b => v ∈ b).card))
    (hmax_od : 4 * H0.card + 3 * (H4.card + H5.card + Hrest.card) + 2 * (Vstar.card + D4.card + D5.card + D0.card) ≤
      if sm = 2 then 15 else 16)
    (hmain : phase1MainZ sm sLoc H0.card H4.card H5.card Hrest.card Vstar.card D4.card D5.card D0.card ≤ D0.card)
    (hkeep : keepProfile sm (H4.card + H5.card) (H0.card + H4.card + H5.card + Hrest.card) = true) :
    False := by
  let d3 : Fin 13 → ℕ := fun v => (L3.filter fun b => v ∈ b).card
  let hd0 := H0.card; let m4 := H4.card; let m5 := H5.card; let nRest := Hrest.card
  let hvs := Vstar.card; let a4 := D4.card; let a5 := D5.card; let a0 := D0.card
  let nh := hd0 + m4 + m5 + nRest
  let km := m4 + m5
  let dOut := 4 * hd0 + 3 * (nh - hd0)
  let outDef := dOut + 2 * (hvs + a4 + a5 + a0)
  let maxOd := if sm = 2 then 15 else 16
  have ha0_lt99 : a0 < 99 := by
    dsimp only [a0]; have hle : D0.card ≤ (Finset.univ : Finset (Fin 13)).card := card_le_univ D0
    simp only [card_univ, Fintype.card_fin] at hle; omega
  obtain ⟨s5, s4, a4i, kov, z, r1, r2,
      hs5_le1, hs4_le1, hs5_iff, hs4_iff, ha4i_le, hkov_eq, hkov_lt, hz_le_a0,
      hp1_1, hp1_2, hp1_3, hp1_4, hp1_5, hr_ne99, hr_le, hr_sl, hbest_eq⟩ :=
    phase1MainZ_unpack sm sLoc hd0 m4 m5 nRest hvs a4 a5 a0 hvs_le hnh_le hord hlim4 hmax_od ha0_lt99 hmain
  clear hmain
  let kl1 := a4i + a5 + (a0 - z)
  let odLb := dOut + 2 * (hvs + kov + kl1)
  let r : ℕ × ℕ := (r1, r2)
  have hT_sub : T ⊆ L3 := hT_eq ▸ erase_subset b₁ L3
  have hne45 : t₄.1 ≠ t₅.1 := fun h => by
    have : t₄ = t₅ := Subtype.ext h; rw [this, ht5c] at ht4c; exact absurd ht4c (by decide)
  have hdisj7 : Pairwise fun i j : Fin 7 => Disjoint
      (match i.1 with | 0 => H0 | 1 => H4 | 2 => H5 | 3 => Hrest | 4 => D4 | 5 => D5 | _ => D0)
      (match j.1 with | 0 => H0 | 1 => H4 | 2 => H5 | 3 => Hrest | 4 => D4 | 5 => D5 | _ => D0) :=
    disjoint_seven_buckets L3 b₁ t₄.1 t₅.1 (hT_sub t₄.2) (hT_sub t₅.2) hne45
      H0 H4 H5 Hrest D4 D5 D0 hH0 hH4 hH5 hHrest hD4 hD5 hD0
  have h45_disj : Disjoint H4 H5 := hdisj7 (by decide : (1 : Fin 7) ≠ 2)
  have hs_disj7 : ∀ i : Fin 7, s_iso ∉ (match i.1 with | 0 => H0 | 1 => H4 | 2 => H5 | 3 => Hrest | 4 => D4 | 5 => D5 | _ => D0) := by
    intro i; fin_cases i <;>
      simp only [hH0, hH4, hH5, hHrest, hD4, hD5, hD0, mem_filter, mem_sdiff, hs_in_b1,
        not_true_eq_false, and_false, false_and, not_false_eq_true]
  obtain ⟨A4, A5, L1, K4, K5, K0, D4i, D5i, D0b,
      hD4i_sub, hD4i_card, hK4_eq, hD5i_sub, hD5i_card, hK5_eq,
      hK0_sub, hK0_card, hD0b_sub, hD0b_card, hL1_eq, hL1_card,
      hA5_card, hA4_sdiff, hA4_card, hA5_sub, hA4_sub,
      hH0r_45, hH4_5, hH5_4, hs5_in, hs4_in, hs5_out, hs4_out,
      hL1_45, hD0b_45, hK_out⟩ :=
    build_phase1_sets H0 H4 H5 Hrest D4 D5 D0 s_iso s5 s4 a4i a5 a0 z
      hs5_le1 hs4_le1 hdisj7 hs_disj7 ha4i_le le_rfl le_rfl
      hp1_1 hp1_2 hp1_3 hp1_4 hp1_5
  clear hp1_1 hp1_2 hp1_3 hp1_4 hp1_5
  have hK5_empty : K5 = ∅ := card_eq_zero.mp (by rw [hK5_eq, card_sdiff_of_subset hD5i_sub, hD5i_card]; omega)
  have hK0_empty : K0 = ∅ := card_eq_zero.mp (by rw [hK0_card]; omega)
  have hK4_card : K4.card = kov := by rw [hK4_eq, card_sdiff_of_subset hD4i_sub, hD4i_card, hkov_eq]

  let Sraw : Fin 4 → Finset (Fin 13) := fun c =>
    (Finset.univ.filter fun A : ↑T => c3 A = ⟨c.1, by omega⟩).biUnion (·.1)
  obtain ⟨σ, hσ_mono⟩ := exists_monotone_perm 4 fun c : Fin 4 => (L1.filter fun v => v ∈ Sraw c).card
  obtain ⟨hc7, hc7_6, hc7_4, hc7_5, hc7_sz4, hS_eq, hS4_eq, hS5_eq, hS7_sz, hS_inter⟩ :=
    build_c7_perm L L3 T hL3_eq hlin b₁ hb₁L3 hT_eq hT3 c3 hc3 hsz t₄ t₅ ht4c ht5c σ
  let c7 : ↑L3 → Fin 7 := fun A =>
    if hAb : A.1 = b₁ then 6
    else
      let c := c3 ⟨A.1, hT_eq.symm ▸ mem_erase.mpr ⟨hAb, A.2⟩⟩
      if hc4 : c.1 < 4 then ⟨(σ.symm ⟨c.1, hc4⟩).1, by omega⟩
      else ⟨c.1, by omega⟩
  let S : Fin 4 → Finset (Fin 13) := fun t =>
    (Finset.univ.filter fun A : ↑L3 => c7 A = ⟨t.1, by omega⟩).biUnion (·.1)
  have hS_mono : Monotone fun t : Fin 4 => (L1.filter fun v => v ∈ S t).card := fun a b hab => by
    have h1 := hσ_mono a b hab
    have heq1 : S a = Sraw (σ a) := hS_eq a
    have heq2 : S b = Sraw (σ b) := hS_eq b
    dsimp only; rw [heq1, heq2]; exact h1

  have hHrest_uniq : ∀ v ∈ Hrest, ∃ c : Fin 4, ∀ t : Fin 4, v ∈ S t ↔ t = c := fun v hv => by
    rw [hHrest] at hv; obtain ⟨hvb, hd1, hnt4, hnt5⟩ := mem_filter.mp hv
    exact unique_fin4_of_d3_1 L3 b₁ c7 hc7 hc7_6 ⟨t₄.1, hT_sub t₄.2⟩ ⟨t₅.1, hT_sub t₅.2⟩
      (fun A => (hc7_4 A).trans ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩)
      (fun A => (hc7_5 A).trans ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩)
      v hd1 (mem_sdiff.mp hvb).2 hnt4 hnt5
  let Hr (t : Fin 4) : Finset (Fin 13) := Hrest.filter fun v => v ∈ S t
  have hHr_disj : Pairwise fun t₁ t₂ : Fin 4 => Disjoint (Hr t₁) (Hr t₂) := fun t₁ t₂ hne =>
    disjoint_left.mpr fun v h1 h2 => by
      obtain ⟨c, hc⟩ := hHrest_uniq v (mem_filter.mp h1).1
      exact hne (((hc t₁).mp (mem_filter.mp h1).2).trans ((hc t₂).mp (mem_filter.mp h2).2).symm)
  have hHr_union : Hr 0 ∪ Hr 1 ∪ Hr 2 ∪ Hr 3 = Hrest := by
    ext v; simp only [Hr, mem_union, mem_filter]
    constructor
    · rintro (((h | h) | h) | h) <;> exact h.1
    · intro hv
      obtain ⟨c, hc⟩ := hHrest_uniq v hv
      fin_cases c
      · exact Or.inl (Or.inl (Or.inl ⟨hv, (hc 0).mpr rfl⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨hv, (hc 1).mpr rfl⟩))
      · exact Or.inl (Or.inr ⟨hv, (hc 2).mpr rfl⟩)
      · exact Or.inr ⟨hv, (hc 3).mpr rfl⟩
  have hb_sum : (Hr 0).card + (Hr 1).card + (Hr 2).card + (Hr 3).card = nRest := by
    have hd1 : Disjoint (Hr 0) (Hr 1) := hHr_disj (by decide)
    have hd2 : Disjoint (Hr 0 ∪ Hr 1) (Hr 2) := disjoint_union_left.mpr ⟨hHr_disj (by decide), hHr_disj (by decide)⟩
    have hd3 : Disjoint (Hr 0 ∪ Hr 1 ∪ Hr 2) (Hr 3) :=
      disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hHr_disj (by decide), hHr_disj (by decide)⟩, hHr_disj (by decide)⟩
    rw [← card_union_of_disjoint hd1, ← card_union_of_disjoint hd2, ← card_union_of_disjoint hd3, hHr_union]

  have hK4_uniq : ∀ v ∈ K4, ∃ c : Fin 4, ∀ t : Fin 4, v ∈ S t ↔ t = c := fun v hv => by
    have hvD4 : v ∈ D4 := by rw [hK4_eq] at hv; exact (mem_sdiff.mp hv).1
    rw [hD4] at hvD4
    obtain ⟨hm, hd2⟩ := mem_filter.mp hvD4
    obtain ⟨hm2, hnt5⟩ := mem_sdiff.mp hm
    obtain ⟨hvt4, hnb1⟩ := mem_sdiff.mp hm2
    have h4ge : 4 ≤ (c7 ⟨t₄.1, hT_sub t₄.2⟩).1 := by
      have hc4 : c7 ⟨t₄.1, hT_sub t₄.2⟩ = 4 := (hc7_4 ⟨t₄.1, hT_sub t₄.2⟩).mpr rfl
      rw [hc4]; decide
    have hexcl : ∀ A : ↑L3, 4 ≤ (c7 A).1 → v ∈ A.1 → A.1 = t₄.1 := fun A hge hvA => by
      have h7 := (c7 A).2
      rcases show (c7 A).1 = 4 ∨ (c7 A).1 = 5 ∨ (c7 A).1 = 6 by omega with h | h | h
      · exact (hc7_4 A).mp (Fin.ext h)
      · exact absurd ((hc7_5 A).mp (Fin.ext h) ▸ hvA) hnt5
      · exact absurd ((hc7_6 A).mp (Fin.ext h) ▸ hvA) hnb1
    exact unique_fin4_of_d3_2_one_excl L3 c7 v hd2 t₄.1 (hT_sub t₄.2) hvt4 h4ge hexcl

  have hK4_rep : ∃ (lK4 : List (Fin 13)) (kb1 kb2 : ℕ),
      lK4.Nodup ∧ (∀ v, v ∈ lK4 ↔ v ∈ K4) ∧
      ((kov = 0 ∧ lK4 = [] ∧ kb1 = 4 ∧ kb2 = 4) ∨
       (kov = 1 ∧ ∃ v1, lK4 = [v1] ∧ kb1 < 4 ∧ kb2 = 4 ∧ ∀ t : Fin 4, v1 ∈ S t ↔ t.1 = kb1) ∨
       (kov = 2 ∧ ∃ v1 v2, lK4 = [v1, v2] ∧ kb1 < 4 ∧ kb1 ≤ kb2 ∧ kb2 < 4 ∧
         (∀ t : Fin 4, v1 ∈ S t ↔ t.1 = kb1) ∧ (∀ t : Fin 4, v2 ∈ S t ↔ t.1 = kb2))) := by
    have hcases : kov = 0 ∨ kov = 1 ∨ kov = 2 := by omega
    rcases hcases with hk0 | hk1 | hk2
    · have hemp : K4 = ∅ := card_eq_zero.mp (hK4_card.trans hk0)
      exact ⟨[], 4, 4, List.nodup_nil, fun v => by simp [hemp], Or.inl ⟨hk0, rfl, rfl, rfl⟩⟩
    · obtain ⟨v1, hv1⟩ := card_eq_one.mp (hK4_card.trans hk1)
      obtain ⟨c1, hc1⟩ := hK4_uniq v1 (hv1.symm ▸ mem_singleton_self v1)
      refine ⟨[v1], c1.1, 4, List.nodup_singleton v1, fun v => by simp [hv1],
        Or.inr (Or.inl ⟨hk1, v1, rfl, c1.2, rfl, fun t => (hc1 t).trans ⟨congrArg Fin.val, Fin.ext⟩⟩)⟩
    · obtain ⟨v1, v2, hne12, hv12⟩ := card_eq_two.mp (hK4_card.trans hk2)
      obtain ⟨c1, hc1⟩ := hK4_uniq v1 (hv12.symm ▸ mem_insert_self v1 {v2})
      obtain ⟨c2, hc2⟩ := hK4_uniq v2 (hv12.symm ▸ mem_insert_of_mem (mem_singleton_self v2))
      by_cases hle : c1.1 ≤ c2.1
      · refine ⟨[v1, v2], c1.1, c2.1, by simp [hne12], fun v => by simp [hv12],
          Or.inr (Or.inr ⟨hk2, v1, v2, rfl, c1.2, hle, c2.2,
            fun t => (hc1 t).trans ⟨congrArg Fin.val, Fin.ext⟩,
            fun t => (hc2 t).trans ⟨congrArg Fin.val, Fin.ext⟩⟩)⟩
      · refine ⟨[v2, v1], c2.1, c1.1, by simp [hne12.symm], fun v => by simp [hv12, or_comm],
          Or.inr (Or.inr ⟨hk2, v2, v1, rfl, c2.2, by omega, c1.2,
            fun t => (hc2 t).trans ⟨congrArg Fin.val, Fin.ext⟩,
            fun t => (hc1 t).trans ⟨congrArg Fin.val, Fin.ext⟩⟩)⟩
  obtain ⟨lK4, kb1, kb2, hlK4_nd, hlK4_mem, hlK4_spec⟩ := hK4_rep

  have hD4i_p : ∀ v ∈ D4i, d3 v = 2 ∧ v ∉ b₁ ∧ v ∈ t₄.1 ∧ v ∉ t₅.1 := fun v hv => by
    have h := hD4i_sub hv; rw [hD4] at h; simp only [mem_filter, mem_sdiff] at h; exact ⟨h.2, h.1.1.2, h.1.1.1, h.1.2⟩
  have hD5i_p : ∀ v ∈ D5i, d3 v = 2 ∧ v ∉ b₁ ∧ v ∈ t₅.1 ∧ v ∉ t₄.1 := fun v hv => by
    have h := hD5i_sub hv; rw [hD5] at h; simp only [mem_filter, mem_sdiff] at h; exact ⟨h.2, h.1.1.2, h.1.1.1, h.1.2⟩
  have hD0i_p : ∀ v ∈ (D0 \ K0) \ D0b, d3 v = 2 ∧ v ∉ b₁ ∧ v ∉ t₄.1 ∧ v ∉ t₅.1 := fun v hv => by
    have h := (mem_sdiff.mp (mem_sdiff.mp hv).1).1; rw [hD0] at h; simp only [mem_filter, mem_sdiff, mem_univ, true_and] at h
    exact ⟨h.2.1, h.1, h.2.2.1, h.2.2.2⟩
  have hd45i : Disjoint D4i D5i := (hdisj7 (by decide : (4 : Fin 7) ≠ 5)).mono hD4i_sub hD5i_sub
  have hd40i : Disjoint D4i ((D0 \ K0) \ D0b) :=
    (hdisj7 (by decide : (4 : Fin 7) ≠ 6)).mono hD4i_sub (sdiff_subset.trans sdiff_subset)
  have hd50i : Disjoint D5i ((D0 \ K0) \ D0b) :=
    (hdisj7 (by decide : (5 : Fin 7) ≠ 6)).mono hD5i_sub (sdiff_subset.trans sdiff_subset)
  obtain ⟨hS_d2, hL1_sum⟩ := l1_fin4_props L3 b₁ c7 hc7 hc7_6 ⟨t₄.1, hT_sub t₄.2⟩ ⟨t₅.1, hT_sub t₅.2⟩
    hc7_4 hc7_5 D4i D5i ((D0 \ K0) \ D0b) hD4i_p hD5i_p hD0i_p hd45i hd40i hd50i
  rw [← hL1_eq] at hS_d2 hL1_sum
  have hD0'_card : ((D0 \ K0) \ D0b).card = a0 - z := by
    rw [hK0_empty, sdiff_empty, card_sdiff_of_subset (by rw [hK0_empty, sdiff_empty] at hD0b_sub; exact hD0b_sub), hD0b_card]
  have hsumS_le : ∑ t : Fin 4, (L1.filter fun v => v ∈ S t).card ≤ 2 * kl1 - r.1 := by
    have h1 : ∑ t : Fin 4, (L1.filter fun v => v ∈ S t).card = a4i + a5 + 2 * (a0 - z) := by
      rw [hL1_sum, hD4i_card, hD5i_card, hD0'_card]
    dsimp only [kl1, r]; omega
  obtain ⟨_, _, _, hS_out_bds⟩ := b1_out_def_bounds L L3 T hL3_eq hL3_card hlin b₁ hb₁L hb₁4 hT_eq hT3 hb3 hd4
  obtain ⟨hS_single_out, hS_set_out⟩ := hS_out_bds c7 hc7 hc7_6 hc7_sz4

  let bt : Fin 4 → ℕ := fun t => (Hr t).card + (if kb1 = t.1 then 1 else 0) + (if kb2 = t.1 then 1 else 0)
  have hK4_filt_card : ∀ t : Fin 4, (K4.filter fun v => v ∈ S t).card =
      (if kb1 = t.1 then 1 else 0) + (if kb2 = t.1 then 1 else 0) := fun t => by
    rcases hlK4_spec with ⟨hk0, hln, rfl, rfl⟩ | ⟨_, v1, hln, h1lt, rfl, hv1⟩ | ⟨_, v1, v2, hln, h1lt, _, h2lt, hv1, hv2⟩
    · have hemp : K4 = ∅ := card_eq_zero.mp (hK4_card.trans hk0)
      have h4 : (4 : ℕ) ≠ t.1 := by have := t.2; omega
      simp [hemp, h4]
    · have hKeq : K4 = {v1} := by ext v; rw [← hlK4_mem, hln]; simp
      have h4 : (4 : ℕ) ≠ t.1 := by have := t.2; omega
      rw [hKeq, if_neg h4, add_zero, filter_singleton]
      by_cases ht : v1 ∈ S t
      · rw [if_pos ht, card_singleton, if_pos ((hv1 t).mp ht).symm]
      · rw [if_neg ht, card_empty, if_neg (fun heq => ht ((hv1 t).mpr heq.symm))]
    · have hKeq : K4 = {v1, v2} := by ext v; rw [← hlK4_mem, hln]; simp
      have hne12 : v1 ≠ v2 := by rw [hln] at hlK4_nd; exact (List.nodup_cons.mp hlK4_nd).1.imp (fun h => h) |> fun _ => by simpa using (List.nodup_cons.mp hlK4_nd).1
      rw [hKeq, filter_insert, filter_singleton]
      by_cases h1 : v1 ∈ S t <;> by_cases h2 : v2 ∈ S t
      · rw [if_pos h1, if_pos h2, card_insert_of_notMem (by simp [hne12]), card_singleton,
          if_pos ((hv1 t).mp h1).symm, if_pos ((hv2 t).mp h2).symm]
      · rw [if_pos h1, if_neg h2, show insert v1 ∅ = ({v1} : Finset (Fin 13)) from rfl, card_singleton,
          if_pos ((hv1 t).mp h1).symm, if_neg (fun heq => h2 ((hv2 t).mpr heq.symm))]
      · rw [if_neg h1, if_pos h2, card_singleton,
          if_neg (fun heq => h1 ((hv1 t).mpr heq.symm)), if_pos ((hv2 t).mp h2).symm]
      · rw [if_neg h1, if_neg h2, card_empty,
          if_neg (fun heq => h1 ((hv1 t).mpr heq.symm)), if_neg (fun heq => h2 ((hv2 t).mpr heq.symm))]
  have hsc_bt_le : ∀ t : Fin 4, (L1.filter fun v => v ∈ S t).card + bt t ≤ ((S t) \ b₁).card := fun t => by
    have h1 : (L1.filter fun v => v ∈ S t).card + bt t =
        (L1.filter fun v => v ∈ S t).card + (Hr t).card + (K4.filter fun v => v ∈ S t).card := by
      dsimp only [bt]; rw [hK4_filt_card t]; omega
    rw [h1]
    have hd_L1_Hr : Disjoint (L1.filter fun v => v ∈ S t) (Hr t) := by
      refine disjoint_left.mpr fun v hv1 hv2 => ?_
      have hvr : v ∈ Hrest := (mem_filter.mp hv2).1
      have hvL : v ∈ L1 := (mem_filter.mp hv1).1
      rw [hL1_eq] at hvL; simp only [mem_union] at hvL
      rcases hvL with (h | h) | h
      · exact disjoint_left.mp (hdisj7 (by decide : (4 : Fin 7) ≠ 3)) (hD4i_sub h) hvr
      · exact disjoint_left.mp (hdisj7 (by decide : (5 : Fin 7) ≠ 3)) (hD5i_sub h) hvr
      · exact disjoint_left.mp (hdisj7 (by decide : (6 : Fin 7) ≠ 3)) ((mem_sdiff.mp (mem_sdiff.mp h).1).1) hvr
    have hd_L1_K4 : Disjoint (L1.filter fun v => v ∈ S t) (K4.filter fun v => v ∈ S t) := by
      refine disjoint_left.mpr fun v hv1 hv2 => ?_
      have hvK : v ∈ K4 := (mem_filter.mp hv2).1
      have hvL : v ∈ L1 := (mem_filter.mp hv1).1
      rw [hK4_eq] at hvK; rw [hL1_eq] at hvL; simp only [mem_union] at hvL
      rcases hvL with (h | h) | h
      · exact (mem_sdiff.mp hvK).2 h
      · exact disjoint_left.mp (hdisj7 (by decide : (5 : Fin 7) ≠ 4)) (hD5i_sub h) (mem_sdiff.mp hvK).1
      · exact disjoint_left.mp (hdisj7 (by decide : (6 : Fin 7) ≠ 4)) ((mem_sdiff.mp (mem_sdiff.mp h).1).1) (mem_sdiff.mp hvK).1
    have hd_Hr_K4 : Disjoint (Hr t) (K4.filter fun v => v ∈ S t) :=
      (hdisj7 (by decide : (3 : Fin 7) ≠ 4)).mono (filter_subset _ _) ((filter_subset _ _).trans (hK4_eq ▸ sdiff_subset))
    rw [← card_union_of_disjoint hd_L1_Hr, ← card_union_of_disjoint (disjoint_union_left.mpr ⟨hd_L1_K4, hd_Hr_K4⟩)]
    refine card_le_card fun v hv => ?_
    simp only [mem_union, mem_filter, Hr] at hv
    rcases hv with (⟨hvL, hvS⟩ | ⟨hvr, hvS⟩) | ⟨hvK, hvS⟩
    · refine mem_sdiff.mpr ⟨hvS, ?_⟩
      rw [hL1_eq] at hvL; simp only [mem_union] at hvL
      rcases hvL with (h | h) | h
      · exact (hD4i_p v h).2.1
      · exact (hD5i_p v h).2.1
      · exact (hD0i_p v h).2.1
    · rw [hHrest] at hvr; exact mem_sdiff.mpr ⟨hvS, (mem_sdiff.mp (mem_filter.mp hvr).1).2⟩
    · rw [hK4_eq] at hvK; have h := (mem_sdiff.mp hvK).1; rw [hD4] at h; simp only [mem_filter, mem_sdiff] at h
      exact mem_sdiff.mpr ⟨hvS, h.1.1.2⟩
  let sl := r.2 - 1
  have hsl_ge : 16 - outDef ≤ sl := by dsimp only [sl, r, outDef, dOut]; omega
  have hout_le_sum : outDef ≤ ∑ v ∈ Finset.univ \ b₁, (4 - d3 v) := by
    have heq : outDef = 4 * H0.card + 3 * (H4.card + H5.card + Hrest.card) +
        2 * (Vstar.card + D4.card + D5.card + D0.card) := by
      dsimp only [outDef, dOut, nh, hd0, m4, m5, nRest, hvs, a4, a5, a0]; omega
    rw [heq]; exact hout_def
  have hsingle : ∀ t : Fin 4, (L1.filter fun v => v ∈ S t).card + bt t ≤ 4 + min 2 sl := fun t => by
    have h1 := (hsc_bt_le t).trans (hS_single_out t)
    change (L1.filter fun v => v ∈ S t).card + bt t ≤ 4 + min 2 (16 - ∑ v ∈ Finset.univ \ b₁, (4 - d3 v)) at h1
    omega
  have hset : ∀ I : Finset (Fin 4), ∑ t ∈ I, ((L1.filter fun v => v ∈ S t).card + bt t) ≤ 4 * I.card + sl := fun I => by
    have h1 : ∑ t ∈ I, ((L1.filter fun v => v ∈ S t).card + bt t) ≤ ∑ t ∈ I, ((S t) \ b₁).card :=
      sum_le_sum fun t _ => hsc_bt_le t
    have h2 := h1.trans (hS_set_out I)
    change ∑ t ∈ I, ((L1.filter fun v => v ∈ S t).card + bt t) ≤ 4 * I.card + (16 - ∑ v ∈ Finset.univ \ b₁, (4 - d3 v)) at h2
    omega
  have hbt_sl : (bt 0 - 4) + (bt 1 - 4) + (bt 2 - 4) + (bt 3 - 4) ≤ sl := by
    let I : Finset (Fin 4) := Finset.univ.filter fun t : Fin 4 => 4 ≤ bt t
    have hsumI := hset I
    have hleI : ∑ t ∈ I, (bt t - 4) + 4 * I.card ≤ ∑ t ∈ I, ((L1.filter fun v => v ∈ S t).card + bt t) := by
      have hterm : ∀ t ∈ I, (bt t - 4) + 4 ≤ (L1.filter fun v => v ∈ S t).card + bt t := fun t ht => by
        have h4 := (mem_filter.mp ht).2; omega
      calc ∑ t ∈ I, (bt t - 4) + 4 * I.card
          = ∑ t ∈ I, ((bt t - 4) + 4) := by rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ t ∈ I, ((L1.filter fun v => v ∈ S t).card + bt t) := sum_le_sum hterm
    have heq4 : (bt 0 - 4) + (bt 1 - 4) + (bt 2 - 4) + (bt 3 - 4) = ∑ t ∈ I, (bt t - 4) := by
      have hsum4 : ∑ t : Fin 4, (bt t - 4) = (bt 0 - 4) + (bt 1 - 4) + (bt 2 - 4) + (bt 3 - 4) :=
        Fin.sum_univ_four (fun t => bt t - 4)
      rw [← hsum4]
      symm; refine sum_subset (subset_univ I) fun t _ ht => ?_
      have : ¬ 4 ≤ bt t := fun h => ht (mem_filter.mpr ⟨mem_univ _, h⟩)
      omega
    omega

  have hkb_ok : (kov = 0 ∧ kb1 = 4 ∧ kb2 = 4) ∨ (kov = 1 ∧ kb1 < 4 ∧ kb2 = 4) ∨ (kov = 2 ∧ kb1 < 4 ∧ kb1 ≤ kb2 ∧ kb2 < 4) := by
    rcases hlK4_spec with ⟨h1, _, h2, h3⟩ | ⟨h1, _, _, h2, h3, _⟩ | ⟨h1, _, _, _, h2, h3, h4, _, _⟩
    · exact Or.inl ⟨h1, h2, h3⟩
    · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
    · exact Or.inr (Or.inr ⟨h1, h2, h3, h4⟩)
  obtain ⟨hkm4, h43_w, hb_w, hkl2_w, hkl1_w, hnh_w, hod_w⟩ :=
    walk2A_args_helper sm hd0 m4 m5 nRest (Hr 0).card (Hr 1).card (Hr 2).card (Hr 3).card hvs a4 a5 a0 a4i kov z
      hm4_le hm5_le hnot22 ha4i_le hkov_eq hz_le_a0 hb_sum hmax_od
  obtain ⟨heq1, heq2⟩ := bestIn45_congr hnh_w hod_w hbest_eq
  obtain ⟨wRaw, hwRaw⟩ := walk2A_lookup sm hd0 km (Hr 0).card (Hr 1).card (Hr 2).card (Hr 3).card hvs kov kb1 kb2 kl1 (2 * kl1 - r.1) sl
    (by rw [← hnh_w]; simpa only [hd0, km, m4, m5, nRest, ← Nat.add_assoc] using hkeep) hsm_lt hhd0_le hkm4 h43_w hb_w hvs_le hkov_lt hkl2_w hkl1_w
    ⟨by rw [heq1]; exact hr_ne99, by dsimp only [r]; rw [heq1], by dsimp only [sl, r]; rw [heq2]⟩
    hkb_ok hbt_sl
  clear hbest_eq

  let isSpec : Bool := Nat.beq sm 1 && Nat.beq (4 * hd0 + 3 * (km + (Hr 0).card + (Hr 1).card + (Hr 2).card + (Hr 3).card)) 0 &&
    Nat.beq hvs 1 && Nat.beq kov 0 && Nat.beq kl1 6 && Nat.beq sl 0
  by_cases hspec_case : isSpec = true ∧ ¬ (4 ≤ (L1.filter fun v => v ∈ S 2).card)
  · -- Special 12-line min-pair handler: only Vstar = {v*} in Fin 4, kl1 = 6, s_2 <= 3, s_3 <= 4!
    obtain ⟨hsp, hns2⟩ := hspec_case
    dsimp only [isSpec] at hsp
    simp only [Bool.and_eq_true, Nat.beq_eq] at hsp
    obtain ⟨⟨⟨⟨⟨hsm1, hdOut0⟩, hhvs1⟩, hkov0⟩, hkl16⟩, hsl0⟩ := hsp
    have hH0e : H0 = ∅ := card_eq_zero.mp (by dsimp only [hd0] at *; omega)
    have hH4e : H4 = ∅ := card_eq_zero.mp (by dsimp only [km, m4] at *; omega)
    have hH5e : H5 = ∅ := card_eq_zero.mp (by dsimp only [km, m5] at *; omega)
    have hHre : Hrest = ∅ := card_eq_zero.mp (by change nRest = 0; rw [← hb_sum]; omega)
    have hK4e : K4 = ∅ := card_eq_zero.mp (hK4_card.trans hkov0)
    have hs3_le4 : (L1.filter fun v => v ∈ S 3).card ≤ 4 := by
      have := hsingle 3; rw [hsl0] at this; omega
    obtain ⟨a, b, fL1, hab, hfL1_free, hfL1_cap⟩ := isSpec_fin4_assign L1 S (hL1_card.trans hkl16)
      hS_mono (by omega) hs3_le4 hS_d2
    obtain ⟨vstar, hvstar⟩ := card_eq_one.mp hhvs1
    let vs : Fin 1 → Fin 13 := fun _ => vstar
    let assign : Fin 1 → ℕ := fun _ => (1 <<< a.1) + (1 <<< b.1)
    let cap : Fin 4 → ℕ := fun t => if t = a ∨ t = b then 1 else 2
    have hbit_vs : ∀ t : Fin 4, bitOn (assign 0) t.1 = decide (t = a ∨ t = b) := fun t =>
      bitOn_two_pow4 a b t hab
    have hpop_vs : popcnt 4 (assign 0) = 2 := popcnt4_two_pow4 a b hab
    have hfut_vs : ∀ t : Fin 4, (t = a → futcnt 4 t.1 (assign 0) = 1) ∧ (t = b → futcnt 4 t.1 (assign 0) = 0) := fun t =>
      futcnt4_two_pow4 a b t hab
    have hvstar_mem : vstar ∈ Vstar := hvstar.symm ▸ mem_singleton_self vstar
    have hvstar_p : d3 vstar = 2 ∧ vstar ∉ b₁ ∧ vstar ∈ t₄.1 ∧ vstar ∈ t₅.1 := by
      rw [hVstar] at hvstar_mem; simp at hvstar_mem
      exact ⟨hvstar_mem.2, hvstar_mem.1.2, hvstar_mem.1.1.1, hvstar_mem.1.1.2⟩
    have hvstar_free4 : ∀ t : Fin 4, vstar ∉ S t := fun t hvS => by
      obtain ⟨A, hA, hvA⟩ := mem_biUnion.mp hvS
      have hsub : ({t₄.1, t₅.1, A.1} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => vstar ∈ b := by
        intro B hB; simp only [mem_insert, mem_singleton] at hB
        rcases hB with rfl | rfl | rfl
        · exact mem_filter.mpr ⟨hT_sub t₄.2, hvstar_p.2.2.1⟩
        · exact mem_filter.mpr ⟨hT_sub t₅.2, hvstar_p.2.2.2⟩
        · exact mem_filter.mpr ⟨A.2, hvA⟩
      have hAt4 : A.1 ≠ t₄.1 := fun h => by
        have h1 : c7 A = 4 := (hc7_4 A).mpr h
        have h2 : c7 A = ⟨t.1, by omega⟩ := (mem_filter.mp hA).2
        have h3 := congrArg (Fin.val : Fin 7 → ℕ) (h2.symm.trans h1); dsimp at h3; omega
      have hAt5 : A.1 ≠ t₅.1 := fun h => by
        have h1 : c7 A = 5 := (hc7_5 A).mpr h
        have h2 : c7 A = ⟨t.1, by omega⟩ := (mem_filter.mp hA).2
        have h3 := congrArg (Fin.val : Fin 7 → ℕ) (h2.symm.trans h1); dsimp at h3; omega
      have h3 : ({t₄.1, t₅.1, A.1} : Finset (Finset (Fin 13))).card = 3 := by
        rw [card_insert_of_notMem, card_pair]
        · exact hAt5.symm
        · simp [hne45, hAt4.symm]
      have := (card_le_card hsub).trans (le_of_eq hvstar_p.1); omega
    have hA4_fr : ∀ v ∈ A4, v ∉ (Finset.univ.filter fun A : ↑L3 => c7 A = 4).biUnion (·.1) := fun v hv => by
      rw [hS4_eq]; have hm := hA4_sub hv; simp only [mem_union] at hm
      rcases hm with (((((h | h) | h) | h) | h) | h)
      · rw [hH0e] at h; exact absurd h (notMem_empty _)
      · rw [hH5e] at h; exact absurd h (notMem_empty _)
      · rw [hHre] at h; exact absurd h (notMem_empty _)
      · split_ifs at h with hs4'
        · have hv' := mem_singleton.mp h; rw [hv']
          have hloc2 : sLoc = 2 := (hs4_iff.mp hs4').resolve_left (by omega)
          exact ((hsm_spec.2.1 hsm1).2.2.2.1 hloc2).2
        · exact absurd h (notMem_empty _)
      · exact (hD5i_p v h).2.2.2
      · have h0 := (mem_sdiff.mp h).1; rw [hD0] at h0; exact (mem_filter.mp h0).2.2.1
    have hA5_fr : ∀ v ∈ A5, v ∉ (Finset.univ.filter fun A : ↑L3 => c7 A = 5).biUnion (·.1) := fun v hv => by
      rw [hS5_eq]; have hm := hA5_sub hv; simp only [mem_union] at hm
      rcases hm with (((((h | h) | h) | h) | h) | h)
      · rw [hH0e] at h; exact absurd h (notMem_empty _)
      · rw [hH4e] at h; exact absurd h (notMem_empty _)
      · rw [hHre] at h; exact absurd h (notMem_empty _)
      · split_ifs at h with hs5'
        · have hv' := mem_singleton.mp h; rw [hv']
          have hlocne2 : sLoc ≠ 2 := (hs5_iff.mp hs5').2
          have hcases : sLoc = 0 ∨ sLoc = 1 := by simp [hsm1] at hsLoc_lt; omega
          rcases hcases with h0 | h1
          · exact ((hsm_spec.2.1 hsm1).2.2.2.2 h0).2
          · exact ((hsm_spec.2.1 hsm1).2.2.1 h1).2
        · exact absurd h (notMem_empty _)
      · exact (hD4i_p v h).2.2.2
      · have h0 := (mem_sdiff.mp h).1; rw [hD0] at h0; exact (mem_filter.mp h0).2.2.2
    have hvs_notL1 : ∀ i : Fin 1, vs i ∉ L1 := fun i hvL => by
      have hvL' : vstar ∈ L1 := hvL
      rw [hL1_eq] at hvL'; simp only [mem_union] at hvL'
      rcases hvL' with (h | h) | h
      · exact (hD4i_p vstar h).2.2.2 hvstar_p.2.2.2
      · exact (hD5i_p vstar h).2.2.2 hvstar_p.2.2.1
      · exact (hD0i_p vstar h).2.2.1 hvstar_p.2.2.1
    refine phase2_close_case2A L L3 hL3_eq hsize hlin hcov hMcore b₁ hb₁L hb₁4 hb3
      c7 hc7 (fun A h => (hc7_6 A).mp h) hS7_sz s_iso hb1_only_s
      A4 A5 hA4_fr hA5_fr hA5_card hA4_sdiff hA4_card
      vs (fun i j _ => Fin.ext (by omega)) (fun _ => 0) (fun _ => Nat.zero_le _)
      assign (fun _ t _ => hvstar_free4 t) cap ?_ L1 hvs_notL1 hL1_45 fL1 hfL1_free hfL1_cap ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro t
      refine ⟨?_, ?_, ?_⟩
      · rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro i hi; simp at hi
      · exact (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
      · intro k hk
        by_cases htab : t = a ∨ t = b
        · have hcap1 : cap t = 1 := by dsimp only [cap]; rw [if_pos htab]
          have hle1 : (Finset.univ.filter fun i : Fin 1 => bitOn (assign i) t.1 = true ∧ 1 + 0 + futcnt 4 t.1 (assign i) ≤ k).card ≤ 1 :=
            (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
          omega
        · have hcap2 : cap t = 2 := by dsimp only [cap]; rw [if_neg htab]
          have h0 : (Finset.univ.filter fun i : Fin 1 => bitOn (assign i) t.1 = true ∧ 1 + 0 + futcnt 4 t.1 (assign i) ≤ k).card = 0 := by
            rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro i hi
            have hb := (mem_filter.mp hi).2.1
            rw [show i = 0 from Fin.ext (by omega), hbit_vs t] at hb
            exact htab (of_decide_eq_true hb)
          omega
    · intro v
      dsimp only
      by_cases hvb : v ∈ b₁
      · by_cases hd2v : d3 v ≤ 2
        · have hvs' : v = s_iso := hb1_only_s v hvb hd2v
          rw [hvs'] at hvb ⊢
          have hds : d3 s_iso = 2 := (hsm_spec.2.1 hsm1).2.1
          change (12 - 2 * d3 s_iso - if s_iso ∈ b₁ then 1 else 0) - (if s_iso ≠ s_iso ∧ s_iso ∈ b₁ then 5 else 6) ≤ _
          simp only [hds, hvb, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
          by_cases hloc2 : sLoc = 2
          · have h4in : s_iso ∈ A4 := hs4_in (hs4_iff.mpr (Or.inr hloc2))
            simp only [h4in, ↓reduceIte]; omega
          · have h5in : s_iso ∈ A5 := hs5_in (hs5_iff.mpr ⟨by omega, hloc2⟩)
            simp only [h5in, ↓reduceIte]; omega
        · change (12 - 2 * d3 v - if v ∈ b₁ then 1 else 0) - _ ≤ _
          simp only [hvb, ↓reduceIte]; split_ifs <;> omega
      · by_cases hd2v : d3 v ≤ 2
        · have hdv2 : d3 v = 2 := by
            have hne0 : d3 v ≠ 0 := fun h0 => by
              have : v ∈ H0 := by rw [hH0]; exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hvb⟩, h0⟩
              rw [hH0e] at this; exact notMem_empty v this
            have hne1 : d3 v ≠ 1 := fun h1 => by
              by_cases ht4v : v ∈ t₄.1
              · have : v ∈ H4 := by rw [hH4]; exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨ht4v, hvb⟩, h1⟩
                rw [hH4e] at this; exact notMem_empty v this
              · by_cases ht5v : v ∈ t₅.1
                · have : v ∈ H5 := by rw [hH5]; exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨ht5v, hvb⟩, h1⟩
                  rw [hH5e] at this; exact notMem_empty v this
                · have : v ∈ Hrest := by rw [hHrest]; exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hvb⟩, h1, ht4v, ht5v⟩
                  rw [hHre] at this; exact notMem_empty v this
            omega
          change (12 - 2 * d3 v - if v ∈ b₁ then 1 else 0) - (if v ≠ s_iso ∧ v ∈ b₁ then 5 else 6) ≤ _
          simp only [hdv2, hvb, and_false, ↓reduceIte]
          by_cases hvs_eq : v = vstar
          · rw [hvs_eq]
            have hex : ∃ i : Fin 1, vs i = vstar := ⟨0, rfl⟩
            rw [dif_pos hex, show hex.choose = 0 from Fin.ext (by omega), hpop_vs]; omega
          · have hno : ¬ ∃ i : Fin 1, vs i = v := fun ⟨_, hi⟩ => hvs_eq hi.symm
            rw [dif_neg hno]
            by_cases hvL : v ∈ L1
            · rw [if_pos hvL]; rcases hL1_45 v hvL with h4 | h5
              · simp only [h4, ↓reduceIte]; omega
              · simp only [h5, ↓reduceIte]; omega
            · have hvD0b : v ∈ D0b := by
                by_cases ht4v : v ∈ t₄.1
                · by_cases ht5v : v ∈ t₅.1
                  · have : v ∈ Vstar := by rw [hVstar]; exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_inter.mpr ⟨ht4v, ht5v⟩, hvb⟩, hdv2⟩
                    rw [hvstar] at this; exact absurd (mem_singleton.mp this) hvs_eq
                  · have hvD4 : v ∈ D4 := by rw [hD4]; exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ht4v, hvb⟩, ht5v⟩, hdv2⟩
                    by_cases h4i : v ∈ D4i
                    · exact absurd (by rw [hL1_eq]; simp [h4i]) hvL
                    · have : v ∈ K4 := by rw [hK4_eq]; exact mem_sdiff.mpr ⟨hvD4, h4i⟩
                      rw [hK4e] at this; exact absurd this (notMem_empty _)
                · by_cases ht5v : v ∈ t₅.1
                  · have hvD5 : v ∈ D5 := by rw [hD5]; exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ht5v, hvb⟩, ht4v⟩, hdv2⟩
                    by_cases h5i : v ∈ D5i
                    · exact absurd (by rw [hL1_eq]; simp [h5i]) hvL
                    · have : v ∈ K5 := by rw [hK5_eq]; exact mem_sdiff.mpr ⟨hvD5, h5i⟩
                      rw [hK5_empty] at this; exact absurd this (notMem_empty _)
                  · have hvD0 : v ∈ D0 := by rw [hD0]; exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hvb⟩, hdv2, ht4v, ht5v⟩
                    by_contra hnb
                    have : v ∈ L1 := by rw [hL1_eq, hK0_empty, sdiff_empty]; simp [hvD0, hnb]
                    exact hvL this
              obtain ⟨h4, h5⟩ := hD0b_45 v hvD0b
              simp only [h4, h5, ↓reduceIte]; omega
        · change (12 - 2 * d3 v - if v ∈ b₁ then 1 else 0) - _ ≤ _
          simp only [hvb, and_false, ↓reduceIte]; omega
    · intro v hv
      have hm := hA4_sub hv; simp only [mem_union] at hm
      rcases hm with (((((h | h) | h) | h) | h) | h)
      · rw [hH0e] at h; exact absurd h (notMem_empty _)
      · rw [hH5e] at h; exact absurd h (notMem_empty _)
      · rw [hHre] at h; exact absurd h (notMem_empty _)
      · split_ifs at h with hs4'
        · have hv' := mem_singleton.mp h; rw [hv']
          have hds := (hsm_spec.2.1 hsm1).2.1
          change 0 < (12 - 2 * d3 s_iso - if s_iso ∈ b₁ then 1 else 0) - (if s_iso ≠ s_iso ∧ s_iso ∈ b₁ then 5 else 6)
          dsimp only [d3]; simp only [hds, hs_in_b1, ne_eq, not_true_eq_false, false_and, ↓reduceIte]; omega
        · exact absurd h (notMem_empty _)
      · obtain ⟨hd2, hnb, _, _⟩ := hD5i_p v h; change 0 < (12 - 2 * d3 v - _) - _; simp only [hd2, hnb, and_false, ↓reduceIte]; omega
      · have h0 := (mem_sdiff.mp h).1; rw [hD0] at h0; obtain ⟨hvb, hd2, _, _⟩ := mem_filter.mp h0
        change 0 < (12 - 2 * d3 v - _) - _; dsimp only [d3]; simp only [hd2, (mem_sdiff.mp hvb).2, and_false, ↓reduceIte]; omega
    · intro v hv
      have hm := hA5_sub hv; simp only [mem_union] at hm
      rcases hm with (((((h | h) | h) | h) | h) | h)
      · rw [hH0e] at h; exact absurd h (notMem_empty _)
      · rw [hH4e] at h; exact absurd h (notMem_empty _)
      · rw [hHre] at h; exact absurd h (notMem_empty _)
      · split_ifs at h with hs5'
        · have hv' := mem_singleton.mp h; rw [hv']
          have hds := (hsm_spec.2.1 hsm1).2.1
          change 0 < (12 - 2 * d3 s_iso - if s_iso ∈ b₁ then 1 else 0) - (if s_iso ≠ s_iso ∧ s_iso ∈ b₁ then 5 else 6)
          dsimp only [d3]; simp only [hds, hs_in_b1, ne_eq, not_true_eq_false, false_and, ↓reduceIte]; omega
        · exact absurd h (notMem_empty _)
      · obtain ⟨hd2, hnb, _, _⟩ := hD4i_p v h; change 0 < (12 - 2 * d3 v - _) - _; simp only [hd2, hnb, and_false, ↓reduceIte]; omega
      · have h0 := (mem_sdiff.mp h).1; rw [hD0] at h0; obtain ⟨hvb, hd2, _, _⟩ := mem_filter.mp h0
        change 0 < (12 - 2 * d3 v - _) - _; dsimp only [d3]; simp only [hd2, (mem_sdiff.mp hvb).2, and_false, ↓reduceIte]; omega
    · intro i; change 0 < (12 - 2 * d3 vstar - if vstar ∈ b₁ then 1 else 0) - (if vstar ≠ s_iso ∧ vstar ∈ b₁ then 5 else 6); simp only [hvstar_p.1, hvstar_p.2.1, and_false, ↓reduceIte]; omega
    · intro v hv; rw [hL1_eq] at hv; simp only [mem_union] at hv
      rcases hv with (h | h) | h
      · obtain ⟨hd2, hnb, _, _⟩ := hD4i_p v h; change 2 ≤ (12 - 2 * d3 v - _) - _; simp only [hd2, hnb, and_false, ↓reduceIte]; omega
      · obtain ⟨hd2, hnb, _, _⟩ := hD5i_p v h; change 2 ≤ (12 - 2 * d3 v - _) - _; simp only [hd2, hnb, and_false, ↓reduceIte]; omega
      · obtain ⟨hd2, hnb, _, _⟩ := hD0i_p v h; change 2 ≤ (12 - 2 * d3 v - _) - _; simp only [hd2, hnb, and_false, ↓reduceIte]; omega
    · intro i; change 0 + popcnt 4 (assign 0) ≤ (12 - 2 * d3 vstar - if vstar ∈ b₁ then 1 else 0) - (if vstar ≠ s_iso ∧ vstar ∈ b₁ then 5 else 6); rw [hpop_vs]; simp only [hvstar_p.1, hvstar_p.2.1, and_false, ↓reduceIte]; omega
    · intro v hv4 hv5
      have hm := hA4_sub hv4; simp only [mem_union] at hm
      rcases hm with (((((h | h) | h) | h) | h) | h)
      · rw [hH0e] at h; exact absurd h (notMem_empty _)
      · rw [hH5e] at h; exact absurd h (notMem_empty _)
      · rw [hHre] at h; exact absurd h (notMem_empty _)
      · split_ifs at h with hs4'
        · have hv' := mem_singleton.mp h; rw [hv'] at hv5
          have hloc2 : sLoc = 2 := (hs4_iff.mp hs4').resolve_left (by omega)
          exact absurd hv5 (hs5_out (by by_contra hne; have := (hs5_iff.mp (by omega)).2; exact this hloc2))
        · exact absurd h (notMem_empty _)
      · obtain ⟨hd2, hnb, _, _⟩ := hD5i_p v h; change 2 ≤ (12 - 2 * d3 v - _) - _; simp only [hd2, hnb, and_false, ↓reduceIte]; omega
      · have h0 := (mem_sdiff.mp h).1; rw [hD0] at h0; obtain ⟨hvb, hd2, _, _⟩ := mem_filter.mp h0
        change 2 ≤ (12 - 2 * d3 v - _) - _; dsimp only [d3]; simp only [hd2, (mem_sdiff.mp hvb).2, and_false, ↓reduceIte]; omega
  · -- General Main case: unpack w from check2AProf and call vertsOk_sound + capOfAcc_colAcc_sound + hall2A_sound + phase2_close_case2A!
    let verts := mkVerts2A sm hd0 km (Hr 0).card (Hr 1).card (Hr 2).card (Hr 3).card hvs kb1 kb2
    let s2ge4 : Bool := decide (4 ≤ (L1.filter fun v => v ∈ S 2).card)
    have hnot_both : ¬ (isSpec = true ∧ s2ge4 = false) := fun ⟨h1, h2⟩ =>
      hspec_case ⟨h1, of_decide_eq_false h2⟩
    have hw_ex : ∃ w : ℕ, vertsOk w verts = true ∧
        capOfAcc (colAcc 0 w 0 verts) ≤ 2 ∧ capOfAcc (colAcc 1 w 0 verts) ≤ 2 ∧
        capOfAcc (colAcc 2 w 0 verts) ≤ 2 ∧ capOfAcc (colAcc 3 w 0 verts) ≤ 2 ∧
        hall2A (capOfAcc (colAcc 0 w 0 verts)) (capOfAcc (colAcc 1 w 0 verts))
          (capOfAcc (colAcc 2 w 0 verts)) (capOfAcc (colAcc 3 w 0 verts))
          kl1 (bt 0) (bt 1) (bt 2) (bt 3) (2 * kl1 - r.1) sl s2ge4 = true := by
      have hbt_eq : ∀ t : Fin 4,
          (Hr t).card + (if Nat.beq kb1 t.1 then 1 else 0) + (if Nat.beq kb2 t.1 then 1 else 0) = bt t := fun t => by
        dsimp only [bt]; simp only [Nat.beq_eq]
      have hunpack : ∀ w chk0 chk1,
          checkOneW verts kl1 (bt 0) (bt 1) (bt 2) (bt 3) (2 * kl1 - r.1) sl w chk0 chk1 = true →
          (if s2ge4 then chk1 else chk0) = true →
          vertsOk w verts = true ∧
          capOfAcc (colAcc 0 w 0 verts) ≤ 2 ∧ capOfAcc (colAcc 1 w 0 verts) ≤ 2 ∧
          capOfAcc (colAcc 2 w 0 verts) ≤ 2 ∧ capOfAcc (colAcc 3 w 0 verts) ≤ 2 ∧
          hall2A (capOfAcc (colAcc 0 w 0 verts)) (capOfAcc (colAcc 1 w 0 verts))
            (capOfAcc (colAcc 2 w 0 verts)) (capOfAcc (colAcc 3 w 0 verts))
            kl1 (bt 0) (bt 1) (bt 2) (bt 3) (2 * kl1 - r.1) sl s2ge4 = true := by
        intro w chk0 chk1 hc hchk
        unfold checkOneW at hc
        simp only [forceB_eq] at hc
        by_cases hvo : vertsOk w verts = true
        · rw [hvo] at hc; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
          by_cases hc0 : Nat.ble 3 (capOfAcc (colAcc 0 w 0 verts)) = true
          · rw [hc0] at hc; simp at hc
          · rw [Bool.eq_false_iff.mpr hc0] at hc; simp only [Bool.false_eq_true, ↓reduceIte] at hc
            by_cases hc1 : Nat.ble 3 (capOfAcc (colAcc 1 w 0 verts)) = true
            · rw [hc1] at hc; simp at hc
            · rw [Bool.eq_false_iff.mpr hc1] at hc; simp only [Bool.false_eq_true, ↓reduceIte] at hc
              by_cases hc2 : Nat.ble 3 (capOfAcc (colAcc 2 w 0 verts)) = true
              · rw [hc2] at hc; simp at hc
              · rw [Bool.eq_false_iff.mpr hc2] at hc; simp only [Bool.false_eq_true, ↓reduceIte] at hc
                by_cases hc3 : Nat.ble 3 (capOfAcc (colAcc 3 w 0 verts)) = true
                · rw [hc3] at hc; simp at hc
                · rw [Bool.eq_false_iff.mpr hc3] at hc; simp only [Bool.false_eq_true, ↓reduceIte] at hc
                  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hc
                  have hle2 : ∀ x, Nat.ble 3 x ≠ true → x ≤ 2 := fun x hx => by
                    by_contra hgt; exact hx (Nat.ble_eq.mpr (by omega))
                  refine ⟨hvo, hle2 _ hc0, hle2 _ hc1, hle2 _ hc2, hle2 _ hc3, ?_⟩
                  cases hs : s2ge4
                  · rw [hs] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
                    rcases hc.1 with hcf | hh
                    · rw [hchk] at hcf; cases hcf
                    · exact hh
                  · rw [hs] at hchk; simp only [↓reduceIte] at hchk
                    rcases hc.2 with hcf | hh
                    · rw [hchk] at hcf; cases hcf
                    · exact hh
        · rw [Bool.eq_false_iff.mpr hvo] at hc; simp at hc
      have hbt0 : (Hr 0).card + (if Nat.beq kb1 0 then 1 else 0) + (if Nat.beq kb2 0 then 1 else 0) = bt 0 := by
        dsimp only [bt]; simp only [Nat.beq_eq]; rfl
      have hbt1 : (Hr 1).card + (if Nat.beq kb1 1 then 1 else 0) + (if Nat.beq kb2 1 then 1 else 0) = bt 1 := by
        dsimp only [bt]; simp only [Nat.beq_eq]; rfl
      have hbt2 : (Hr 2).card + (if Nat.beq kb1 2 then 1 else 0) + (if Nat.beq kb2 2 then 1 else 0) = bt 2 := by
        dsimp only [bt]; simp only [Nat.beq_eq]; rfl
      have hbt3 : (Hr 3).card + (if Nat.beq kb1 3 then 1 else 0) + (if Nat.beq kb2 3 then 1 else 0) = bt 3 := by
        dsimp only [bt]; simp only [Nat.beq_eq]; rfl
      unfold check2AProf at hwRaw
      dsimp only at hwRaw
      rw [hbt0, hbt1, hbt2, hbt3] at hwRaw
      change (if Nat.ble 16777216 wRaw then
          forceB (Nat.mod wRaw 16777216) fun w0 =>
          forceB (Nat.div wRaw 16777216) fun w1 =>
          checkOneW verts kl1 (bt 0) (bt 1) (bt 2) (bt 3) (2 * kl1 - r.1) sl w0 (!isSpec) false &&
          checkOneW verts kl1 (bt 0) (bt 1) (bt 2) (bt 3) (2 * kl1 - r.1) sl w1 false true
        else checkOneW verts kl1 (bt 0) (bt 1) (bt 2) (bt 3) (2 * kl1 - r.1) sl wRaw (!isSpec) true) = true at hwRaw
      split_ifs at hwRaw with hbig
      · simp only [forceB_eq, Bool.and_eq_true] at hwRaw
        by_cases hs : s2ge4 = false
        · have hni : (!isSpec) = true := by
            cases hq : isSpec
            · rfl
            · exact absurd ⟨hq, hs⟩ hnot_both
          exact ⟨Nat.mod wRaw 16777216, hunpack _ (!isSpec) false hwRaw.1 (by rw [hs]; exact hni)⟩
        · have hs' : s2ge4 = true := Bool.eq_true_of_not_eq_false hs
          exact ⟨Nat.div wRaw 16777216, hunpack _ false true hwRaw.2 (by rw [hs']; rfl)⟩
      · by_cases hs : s2ge4 = false
        · have hni : (!isSpec) = true := by
            cases hq : isSpec
            · rfl
            · exact absurd ⟨hq, hs⟩ hnot_both
          exact ⟨wRaw, hunpack _ (!isSpec) true hwRaw (by rw [hs]; exact hni)⟩
        · have hs' : s2ge4 = true := Bool.eq_true_of_not_eq_false hs
          exact ⟨wRaw, hunpack _ (!isSpec) true hwRaw (by rw [hs']; rfl)⟩
    obtain ⟨w, hvo, hc0_le, hc1_le, hc2_le, hc3_le, hhall⟩ := hw_ex
    let cap : Fin 4 → ℕ := fun t => capOfAcc (colAcc t.1 w 0 verts)
    have hcap_eq : cap 0 = capOfAcc (colAcc 0 w 0 verts) ∧ cap 1 = capOfAcc (colAcc 1 w 0 verts) ∧
        cap 2 = capOfAcc (colAcc 2 w 0 verts) ∧ cap 3 = capOfAcc (colAcc 3 w 0 verts) := ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨fL1, hfL1_free, hfL1_cap⟩ := hall2A_sound L1 S bt cap kl1 (2 * kl1 - r.1) sl
      hL1_card hS_mono (fun x y hxy => (card_le_card fun v hv => mem_inter.mpr (mem_filter.mp hv).2).trans (hS_inter x y hxy))
      hS_d2 hsumS_le hsingle hset hhall

    let lH0 := H0.toList
    let lKm := (H4 ∪ H5).toList
    let lB0 := (Hr 0).toList
    let lB1 := (Hr 1).toList
    let lB2 := (Hr 2).toList
    let lB3 := (Hr 3).toList
    let lS : List (Fin 13) := if sm = 2 then [s_iso] else []
    let lVs := Vstar.toList
    let vsList : List (Fin 13) := lH0 ++ lKm ++ lB0 ++ lB1 ++ lB2 ++ lB3 ++ lS ++ lVs ++ lK4
    have hlKm_len : lKm.length = km := by
      rw [Finset.length_toList, card_union_of_disjoint h45_disj]
    have hspec_K4 : (lK4.map fun v => (0, 2, if v ∈ S 0 then 0 else if v ∈ S 1 then 1 else if v ∈ S 2 then 2 else 3)) =
        (if Nat.ble 4 kb1 then [] else [(0, 2, kb1)]) ++ (if Nat.ble 4 kb2 then [] else [(0, 2, kb2)]) := by
      rcases hlK4_spec with ⟨_, rfl, rfl, rfl⟩ | ⟨_, v1, rfl, h1lt, rfl, hv1⟩ | ⟨_, v1, v2, rfl, h1lt, _, h2lt, hv1, hv2⟩
      · rfl
      · have hnb1 : Nat.ble 4 kb1 = false := by cases hq : Nat.ble 4 kb1; rfl; exact absurd (Nat.ble_eq.mp hq) (by omega)
        rw [hnb1]; simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil, List.map_cons, List.map_nil]
        congr 2; have hc := hv1; interval_cases kb1 <;> simp [hc 0, hc 1, hc 2, hc 3]
      · have hnb1 : Nat.ble 4 kb1 = false := by cases hq : Nat.ble 4 kb1; rfl; exact absurd (Nat.ble_eq.mp hq) (by omega)
        have hnb2 : Nat.ble 4 kb2 = false := by cases hq : Nat.ble 4 kb2; rfl; exact absurd (Nat.ble_eq.mp hq) (by omega)
        rw [hnb1, hnb2]; simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append, List.map_cons, List.map_nil]
        congr 1
        · congr 2; interval_cases kb1 <;> simp [hv1 0, hv1 1, hv1 2, hv1 3]
        · congr 2; interval_cases kb2 <;> simp [hv2 0, hv2 1, hv2 2, hv2 3]
    have hverts_eq : verts =
        lH0.map (fun _ => (2, 4, 4)) ++ lKm.map (fun _ => (1, 3, 4)) ++
        lB0.map (fun _ => (2, 2, 0)) ++ lB1.map (fun _ => (2, 2, 1)) ++
        lB2.map (fun _ => (2, 2, 2)) ++ lB3.map (fun _ => (2, 2, 3)) ++
        lS.map (fun _ => (2, 1, 4)) ++ lVs.map (fun _ => (0, 2, 4)) ++
        lK4.map (fun v => (0, 2, if v ∈ S 0 then 0 else if v ∈ S 1 then 1 else if v ∈ S 2 then 2 else 3)) := by
      dsimp only [verts, mkVerts2A]
      have hlS_eq : lS.map (fun _ => (2, 1, 4)) = if Nat.beq sm 2 then [(2, 1, 4)] else [] := by
        dsimp only [lS]; simp only [Nat.beq_eq]; split_ifs <;> rfl
      rw [hlS_eq, map_const_eq_repV _ lH0, map_const_eq_repV _ lKm, map_const_eq_repV _ lB0,
        map_const_eq_repV _ lB1, map_const_eq_repV _ lB2, map_const_eq_repV _ lB3,
        map_const_eq_repV _ lVs, hspec_K4]
      simp only [lH0, lB0, lB1, lB2, lB3, lVs, Finset.length_toList, hlKm_len, hd0, hvs]
      simp only [List.append_assoc]
    have hlen_eq : vsList.length = verts.length := by
      rw [hverts_eq]; dsimp only [vsList]; simp only [List.length_append, List.length_map]

    have hdisj_vs_7 : ∀ i : Fin 7, Disjoint Vstar
        (match i.1 with | 0 => H0 | 1 => H4 | 2 => H5 | 3 => Hrest | 4 => D4 | 5 => D5 | _ => D0) :=
      disjoint_vstar_seven L3 b₁ t₄.1 t₅.1 H0 H4 H5 Hrest Vstar D4 D5 D0 hH0 hH4 hH5 hHrest hVstar hD4 hD5 hD0
    have hvs_nd : vsList.Nodup := by
      have hm : ∀ (X Y : Finset (Fin 13)), Disjoint X Y → ∀ x ∈ X.toList, x ∉ Y.toList := fun X Y hd x hx hy =>
        disjoint_left.mp hd (Finset.mem_toList.mp hx) (Finset.mem_toList.mp hy)
      have hnd_K4 : lK4.Nodup := hlK4_nd
      have hnd_S : lS.Nodup := by dsimp only [lS]; split_ifs <;> simp
      have hnd1 : (lH0 ++ lKm).Nodup := list_nodup_append (Finset.nodup_toList _) (Finset.nodup_toList _) fun x hx hy => by
        have h1 := Finset.mem_toList.mp hx; have h2 := Finset.mem_toList.mp hy
        rcases mem_union.mp h2 with h4 | h5
        · exact disjoint_left.mp (hdisj7 (by decide : (0 : Fin 7) ≠ 1)) h1 h4
        · exact disjoint_left.mp (hdisj7 (by decide : (0 : Fin 7) ≠ 2)) h1 h5
      have hHr_mem : ∀ (t : Fin 4) (x : Fin 13), x ∈ (Hr t).toList → x ∈ Hrest := fun t x hx =>
        (mem_filter.mp (Finset.mem_toList.mp hx)).1
      have hnot_Hr : ∀ x ∈ lH0 ++ lKm, x ∉ Hrest := fun x hx hxr => by
        dsimp only [lH0, lKm] at hx
        simp only [List.mem_append, Finset.mem_toList] at hx
        rcases hx with h0 | h45
        · exact disjoint_left.mp (hdisj7 (by decide : (0 : Fin 7) ≠ 3)) h0 hxr
        · rcases mem_union.mp h45 with h4 | h5
          · exact disjoint_left.mp (hdisj7 (by decide : (1 : Fin 7) ≠ 3)) h4 hxr
          · exact disjoint_left.mp (hdisj7 (by decide : (2 : Fin 7) ≠ 3)) h5 hxr
      have hnd2 : (lH0 ++ lKm ++ lB0).Nodup := list_nodup_append hnd1 (Finset.nodup_toList _) fun x hx hy =>
        hnot_Hr x hx (hHr_mem 0 x hy)
      have hnd3 : (lH0 ++ lKm ++ lB0 ++ lB1).Nodup := list_nodup_append hnd2 (Finset.nodup_toList _) fun x hx hy => by
        rw [List.mem_append] at hx
        rcases hx with h12 | h0
        · exact hnot_Hr x h12 (hHr_mem 1 x hy)
        · exact disjoint_left.mp (hHr_disj (by decide : (0 : Fin 4) ≠ 1)) (Finset.mem_toList.mp h0) (Finset.mem_toList.mp hy)
      have hnd4 : (lH0 ++ lKm ++ lB0 ++ lB1 ++ lB2).Nodup := list_nodup_append hnd3 (Finset.nodup_toList _) fun x hx hy => by
        rw [List.mem_append, List.mem_append] at hx
        rcases hx with (h12 | h0) | h1
        · exact hnot_Hr x h12 (hHr_mem 2 x hy)
        · exact disjoint_left.mp (hHr_disj (by decide : (0 : Fin 4) ≠ 2)) (Finset.mem_toList.mp h0) (Finset.mem_toList.mp hy)
        · exact disjoint_left.mp (hHr_disj (by decide : (1 : Fin 4) ≠ 2)) (Finset.mem_toList.mp h1) (Finset.mem_toList.mp hy)
      have hnd5 : (lH0 ++ lKm ++ lB0 ++ lB1 ++ lB2 ++ lB3).Nodup := list_nodup_append hnd4 (Finset.nodup_toList _) fun x hx hy => by
        rw [List.mem_append, List.mem_append, List.mem_append] at hx
        rcases hx with ((h12 | h0) | h1) | h2
        · exact hnot_Hr x h12 (hHr_mem 3 x hy)
        · exact disjoint_left.mp (hHr_disj (by decide : (0 : Fin 4) ≠ 3)) (Finset.mem_toList.mp h0) (Finset.mem_toList.mp hy)
        · exact disjoint_left.mp (hHr_disj (by decide : (1 : Fin 4) ≠ 3)) (Finset.mem_toList.mp h1) (Finset.mem_toList.mp hy)
        · exact disjoint_left.mp (hHr_disj (by decide : (2 : Fin 4) ≠ 3)) (Finset.mem_toList.mp h2) (Finset.mem_toList.mp hy)
      have hpre5_out : ∀ x ∈ lH0 ++ lKm ++ lB0 ++ lB1 ++ lB2 ++ lB3, x ∈ H0 ∨ x ∈ H4 ∨ x ∈ H5 ∨ x ∈ Hrest := fun x hx => by
        dsimp only [lH0, lKm, lB0, lB1, lB2, lB3] at hx
        simp only [List.mem_append, Finset.mem_toList] at hx
        rcases hx with ((((h0 | h45) | b0) | b1) | b2) | b3
        · exact Or.inl h0
        · rcases mem_union.mp h45 with h4 | h5; exact Or.inr (Or.inl h4); exact Or.inr (Or.inr (Or.inl h5))
        · exact Or.inr (Or.inr (Or.inr (mem_filter.mp b0).1))
        · exact Or.inr (Or.inr (Or.inr (mem_filter.mp b1).1))
        · exact Or.inr (Or.inr (Or.inr (mem_filter.mp b2).1))
        · exact Or.inr (Or.inr (Or.inr (mem_filter.mp b3).1))
      have hnd6 : (lH0 ++ lKm ++ lB0 ++ lB1 ++ lB2 ++ lB3 ++ lS).Nodup := list_nodup_append hnd5 hnd_S fun x hx hy => by
        have hxs : x = s_iso := by dsimp only [lS] at hy; split_ifs at hy; exact List.mem_singleton.mp hy; cases hy
        rw [hxs] at hx
        rcases hpre5_out s_iso hx with h0 | h4 | h5 | hr
        · exact hs_disj7 0 h0
        · exact hs_disj7 1 h4
        · exact hs_disj7 2 h5
        · exact hs_disj7 3 hr
      have hnd7 : (lH0 ++ lKm ++ lB0 ++ lB1 ++ lB2 ++ lB3 ++ lS ++ lVs).Nodup := list_nodup_append hnd6 (Finset.nodup_toList _) fun x hx hy => by
        have hv : x ∈ Vstar := Finset.mem_toList.mp hy
        rw [List.mem_append] at hx
        rcases hx with hpre | hxs
        · rcases hpre5_out x hpre with h0 | h4 | h5 | hr
          · exact disjoint_left.mp (hdisj_vs_7 0) hv h0
          · exact disjoint_left.mp (hdisj_vs_7 1) hv h4
          · exact disjoint_left.mp (hdisj_vs_7 2) hv h5
          · exact disjoint_left.mp (hdisj_vs_7 3) hv hr
        · have hxeq : x = s_iso := by dsimp only [lS] at hxs; split_ifs at hxs; exact List.mem_singleton.mp hxs; cases hxs
          rw [hxeq, hVstar] at hv; exact (mem_sdiff.mp (mem_filter.mp hv).1).2 hs_in_b1
      exact list_nodup_append hnd7 hnd_K4 fun x hx hy => by
        have hxk : x ∈ D4 := by have := (hlK4_mem x).mp hy; rw [hK4_eq] at this; exact (mem_sdiff.mp this).1
        rw [List.mem_append, List.mem_append] at hx
        rcases hx with (hpre | hxs) | hvsx
        · rcases hpre5_out x hpre with h0 | h4 | h5 | hr
          · exact disjoint_left.mp (hdisj7 (by decide : (0 : Fin 7) ≠ 4)) h0 hxk
          · exact disjoint_left.mp (hdisj7 (by decide : (1 : Fin 7) ≠ 4)) h4 hxk
          · exact disjoint_left.mp (hdisj7 (by decide : (2 : Fin 7) ≠ 4)) h5 hxk
          · exact disjoint_left.mp (hdisj7 (by decide : (3 : Fin 7) ≠ 4)) hr hxk
        · have hxeq : x = s_iso := by dsimp only [lS] at hxs; split_ifs at hxs; exact List.mem_singleton.mp hxs; cases hxs
          exact hs_disj7 4 (hxeq ▸ hxk)
        · exact disjoint_left.mp (hdisj_vs_7 4) (Finset.mem_toList.mp hvsx) hxk

    let vs : Fin vsList.length → Fin 13 := fun i => vsList.get i
    have hvs_inj : Function.Injective vs := List.nodup_iff_injective_get.mp hvs_nd
    let spec : Fin vsList.length → ℕ × ℕ × ℕ := fun i => verts.get ⟨i.1, hlen_eq ▸ i.2⟩
    have hspec_cases : ∀ i : Fin vsList.length,
        (vs i ∈ H0 ∧ spec i = (2, 4, 4)) ∨
        (vs i ∈ H4 ∪ H5 ∧ spec i = (1, 3, 4)) ∨
        (vs i ∈ Hr 0 ∧ spec i = (2, 2, 0)) ∨
        (vs i ∈ Hr 1 ∧ spec i = (2, 2, 1)) ∨
        (vs i ∈ Hr 2 ∧ spec i = (2, 2, 2)) ∨
        (vs i ∈ Hr 3 ∧ spec i = (2, 2, 3)) ∨
        (sm = 2 ∧ vs i = s_iso ∧ spec i = (2, 1, 4)) ∨
        (vs i ∈ Vstar ∧ spec i = (0, 2, 4)) ∨
        (vs i ∈ K4 ∧ spec i = (0, 2, if vs i ∈ S 0 then 0 else if vs i ∈ S 1 then 1 else if vs i ∈ S 2 then 2 else 3)) := by
      intro i
      have hm := get_zip_mem vsList verts hlen_eq i
      change (vs i, spec i) ∈ vsList.zip verts at hm
      rw [hverts_eq] at hm
      dsimp only [vsList] at hm
      simp only [List.append_assoc] at hm
      repeat rw [zip_append_eq _ _ _ _ (by simp only [List.length_map])] at hm
      simp only [List.mem_append] at hm
      rcases hm with h0 | hkm | hb0 | hb1 | hb2 | hb3 | hs | hvs' | hk4
      · obtain ⟨h1, h2⟩ := mem_zip_map_const h0; exact Or.inl ⟨Finset.mem_toList.mp h1, h2⟩
      · obtain ⟨h1, h2⟩ := mem_zip_map_const hkm; exact Or.inr (Or.inl ⟨Finset.mem_toList.mp h1, h2⟩)
      · obtain ⟨h1, h2⟩ := mem_zip_map_const hb0; exact Or.inr (Or.inr (Or.inl ⟨Finset.mem_toList.mp h1, h2⟩))
      · obtain ⟨h1, h2⟩ := mem_zip_map_const hb1; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Finset.mem_toList.mp h1, h2⟩)))
      · obtain ⟨h1, h2⟩ := mem_zip_map_const hb2; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Finset.mem_toList.mp h1, h2⟩))))
      · obtain ⟨h1, h2⟩ := mem_zip_map_const hb3; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Finset.mem_toList.mp h1, h2⟩)))))
      · obtain ⟨h1, h2⟩ := mem_zip_map_const hs
        dsimp only [lS] at h1; split_ifs at h1 with hsm2
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hsm2, List.mem_singleton.mp h1, h2⟩))))))
        · cases h1
      · obtain ⟨h1, h2⟩ := mem_zip_map_const hvs'; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Finset.mem_toList.mp h1, h2⟩)))))))
      · have hmk : ∀ (xs : List (Fin 13)) (f : Fin 13 → ℕ × ℕ × ℕ) (p : Fin 13 × (ℕ × ℕ × ℕ)),
            p ∈ xs.zip (xs.map f) → p.1 ∈ xs ∧ p.2 = f p.1 := fun xs f p hp => by
          induction xs with
          | nil => cases hp
          | cons a as ih =>
            simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hp
            rcases hp with rfl | ht; exact ⟨List.mem_cons_self, rfl⟩
            obtain ⟨a1, a2⟩ := ih ht; exact ⟨List.mem_cons_of_mem _ a1, a2⟩
        obtain ⟨h1, h2⟩ := hmk lK4 _ _ hk4
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(hlK4_mem _).mp h1, h2⟩)))))))
    let f45 : Fin vsList.length → ℕ := fun i => (spec i).1
    let assign : Fin vsList.length → ℕ := fun i => (w / 16 ^ i.1) % 16
    have hof_eq : List.ofFn spec = verts := by
      refine List.ext_get (by simp [hlen_eq]) fun i h1 h2 => ?_
      simp [spec, List.getElem_ofFn]
    obtain ⟨hpop_eq, hfb_ok⟩ := vertsOk_sound spec w (hof_eq.symm ▸ hvo)
    have hvsLen6 : vsList.length ≤ 6 := by
      have hlK4 : lK4.length = kov := by
        rw [← hK4_card, ← List.toFinset_card_of_nodup hlK4_nd]
        congr 1; ext x; simp [hlK4_mem]
      have hl : vsList.length = hd0 + m4 + m5 + nRest + (if sm = 2 then 1 else 0) + hvs + kov := by
        dsimp only [vsList, lH0, lB0, lB1, lB2, lB3, lS, lVs, hd0, hvs]
        simp only [List.length_append, Finset.length_toList, hlKm_len, hlK4]
        have hkm_eq : km = m4 + m5 := rfl
        have hbs := hb_sum
        split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega
      rw [hl]
      exact vsLen_le6 sm hd0 m4 m5 nRest hvs a4 a5 a0 kov hnh_le hkov_lt (hkov_eq ▸ Nat.sub_le a4 a4i) hmax_od
    have hcap_stair : ∀ t : Fin 4,
        (Finset.univ.filter fun i : Fin vsList.length => bitOn (assign i) t.1 = true ∧ 1 + f45 i + futcnt 4 t.1 (assign i) = 0).card = 0 ∧
        (Finset.univ.filter fun i : Fin vsList.length => bitOn (assign i) t.1 = true ∧ 1 + f45 i + futcnt 4 t.1 (assign i) ≤ 1).card ≤ 1 ∧
        ∀ b : ℕ, 2 ≤ b →
          (Finset.univ.filter fun i : Fin vsList.length => bitOn (assign i) t.1 = true ∧ 1 + f45 i + futcnt 4 t.1 (assign i) ≤ b).card + cap t ≤ b := by
      intro t
      have hcap_eq_t : cap t = capOfAcc (colAcc t.1 w 0 (List.ofFn spec)) := by
        dsimp only [cap]; rw [hof_eq]
      have hct : capOfAcc (colAcc t.1 w 0 (List.ofFn spec)) ≤ 2 := by
        rw [← hcap_eq_t]; fin_cases t; exact hc0_le; exact hc1_le; exact hc2_le; exact hc3_le
      have hsc := capOfAcc_colAcc_sound hvsLen6 t.1 t.2 spec w hct
      rw [← hcap_eq_t] at hsc
      exact hsc

    have hA4_fr : ∀ v ∈ A4, v ∉ (Finset.univ.filter fun A : ↑L3 => c7 A = 4).biUnion (·.1) := fun v hv => by
      rw [hS4_eq]; have hm := hA4_sub hv; simp only [mem_union] at hm
      rcases hm with (((((h | h) | h) | h) | h) | h)
      · rw [hH0] at h; intro hv4
        have hpos : 0 < (L3.filter fun b => v ∈ b).card := card_pos.mpr ⟨t₄.1, mem_filter.mpr ⟨hT_sub t₄.2, hv4⟩⟩
        have := (mem_filter.mp h).2; omega
      · rw [hH5] at h; intro hv4
        have hv5 := (mem_sdiff.mp (mem_filter.mp h).1).1
        have hd1 := (mem_filter.mp h).2
        have hsub : ({t₄.1, t₅.1} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b := by
          intro b hb; simp only [mem_insert, mem_singleton] at hb
          rcases hb with rfl | rfl
          · exact mem_filter.mpr ⟨hT_sub t₄.2, hv4⟩
          · exact mem_filter.mpr ⟨hT_sub t₅.2, hv5⟩
        have := card_le_card hsub; rw [card_pair hne45] at this; omega
      · rw [hHrest] at h; exact (mem_filter.mp h).2.2.1
      · split_ifs at h with hs4'
        · have hv' := mem_singleton.mp h; rw [hv']
          have h4c : sm = 2 ∨ sLoc = 2 := hs4_iff.mp hs4'
          rcases h4c with hsm2 | hloc2
          · exact (hsm_spec.2.2 hsm2).2.2.1
          · have hsm1 : sm = 1 := by by_contra hne; simp [hne] at hsLoc_lt; omega
            exact ((hsm_spec.2.1 hsm1).2.2.2.1 hloc2).2
        · exact absurd h (notMem_empty _)
      · exact (hD5i_p v h).2.2.2
      · have h0 := (mem_sdiff.mp h).1; rw [hD0] at h0; exact (mem_filter.mp h0).2.2.1
    have hA5_fr : ∀ v ∈ A5, v ∉ (Finset.univ.filter fun A : ↑L3 => c7 A = 5).biUnion (·.1) := fun v hv => by
      rw [hS5_eq]; have hm := hA5_sub hv; simp only [mem_union] at hm
      rcases hm with (((((h | h) | h) | h) | h) | h)
      · rw [hH0] at h; intro hv5
        have hpos : 0 < (L3.filter fun b => v ∈ b).card := card_pos.mpr ⟨t₅.1, mem_filter.mpr ⟨hT_sub t₅.2, hv5⟩⟩
        have := (mem_filter.mp h).2; omega
      · rw [hH4] at h; intro hv5
        have hv4 := (mem_sdiff.mp (mem_filter.mp h).1).1
        have hd1 := (mem_filter.mp h).2
        have hsub : ({t₄.1, t₅.1} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b := by
          intro b hb; simp only [mem_insert, mem_singleton] at hb
          rcases hb with rfl | rfl
          · exact mem_filter.mpr ⟨hT_sub t₄.2, hv4⟩
          · exact mem_filter.mpr ⟨hT_sub t₅.2, hv5⟩
        have := card_le_card hsub; rw [card_pair hne45] at this; omega
      · rw [hHrest] at h; exact (mem_filter.mp h).2.2.2
      · split_ifs at h with hs5'
        · have hv' := mem_singleton.mp h; rw [hv']
          have h5c : 1 ≤ sm ∧ sLoc ≠ 2 := hs5_iff.mp hs5'
          rcases show sm = 1 ∨ sm = 2 by omega with hsm1 | hsm2
          · rcases show sLoc = 0 ∨ sLoc = 1 by simp [hsm1] at hsLoc_lt; omega with h0 | h1
            · exact ((hsm_spec.2.1 hsm1).2.2.2.2 h0).2
            · exact ((hsm_spec.2.1 hsm1).2.2.1 h1).2
          · exact (hsm_spec.2.2 hsm2).2.2.2
        · exact absurd h (notMem_empty _)
      · exact (hD4i_p v h).2.2.2
      · have h0 := (mem_sdiff.mp h).1; rw [hD0] at h0; exact (mem_filter.mp h0).2.2.2

    refine phase2_close_case2A L L3 hL3_eq hsize hlin hcov hMcore b₁ hb₁L hb₁4 hb3
      c7 hc7 (fun A h => (hc7_6 A).mp h) hS7_sz s_iso hb1_only_s
      A4 A5 hA4_fr hA5_fr hA5_card hA4_sdiff hA4_card
      vs hvs_inj f45 ?_ assign ?_ cap hcap_stair L1 ?_ hL1_45 fL1 hfL1_free hfL1_cap ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · -- hf45_le:
      intro i; dsimp only [f45]
      rcases hspec_cases i with ⟨h, hs⟩ | ⟨h, hs⟩ | ⟨h, hs⟩ | ⟨h, hs⟩ | ⟨h, hs⟩ | ⟨h, hs⟩ | ⟨hsm2, hvs_eq, hs⟩ | ⟨_, hs⟩ | ⟨_, hs⟩
      · rw [hs]; obtain ⟨h4, h5⟩ := hH0r_45 (vs i) (mem_union_left _ h); simp [h4, h5]
      · rw [hs]; rcases mem_union.mp h with h4 | h5
        · obtain ⟨h5in, _⟩ := hH4_5 (vs i) h4; simp [h5in]
        · obtain ⟨h4in, _⟩ := hH5_4 (vs i) h5; simp [h4in]
      · rw [hs]; obtain ⟨h4, h5⟩ := hH0r_45 (vs i) (mem_union_right _ (mem_filter.mp h).1); simp [h4, h5]
      · rw [hs]; obtain ⟨h4, h5⟩ := hH0r_45 (vs i) (mem_union_right _ (mem_filter.mp h).1); simp [h4, h5]
      · rw [hs]; obtain ⟨h4, h5⟩ := hH0r_45 (vs i) (mem_union_right _ (mem_filter.mp h).1); simp [h4, h5]
      · rw [hs]; obtain ⟨h4, h5⟩ := hH0r_45 (vs i) (mem_union_right _ (mem_filter.mp h).1); simp [h4, h5]
      · rw [hs, hvs_eq]
        have hloc0 : sLoc = 0 := by simp [hsm2] at hsLoc_lt; omega
        have h4in : s_iso ∈ A4 := hs4_in (hs4_iff.mpr (Or.inl hsm2))
        have h5in : s_iso ∈ A5 := hs5_in (hs5_iff.mpr ⟨by omega, by omega⟩)
        simp [h4in, h5in]
      · rw [hs]; exact Nat.zero_le _
      · rw [hs]; exact Nat.zero_le _
    · -- hassign_free:
      intro i t hbit hvS
      change vs i ∈ S t at hvS
      rcases hspec_cases i with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, hs⟩ | ⟨h, hs⟩ | ⟨h, hs⟩ | ⟨h, hs⟩ | ⟨hsm2, hvs_eq, _⟩ | ⟨h, _⟩ | ⟨h, hs⟩
      · rw [hH0] at h
        obtain ⟨A, _, hvA⟩ := mem_biUnion.mp hvS
        have hpos : 0 < (L3.filter fun b => vs i ∈ b).card := card_pos.mpr ⟨A.1, mem_filter.mpr ⟨A.2, hvA⟩⟩
        have := (mem_filter.mp h).2; omega
      · obtain ⟨A, hA, hvA⟩ := mem_biUnion.mp hvS
        have hAt4 : A.1 ≠ t₄.1 := fun heq => by
          have h1 : c7 A = 4 := (hc7_4 A).mpr heq
          have h2 : c7 A = ⟨t.1, by omega⟩ := (mem_filter.mp hA).2
          have h3 := congrArg (Fin.val : Fin 7 → ℕ) (h2.symm.trans h1); dsimp at h3; omega
        have hAt5 : A.1 ≠ t₅.1 := fun heq => by
          have h1 : c7 A = 5 := (hc7_5 A).mpr heq
          have h2 : c7 A = ⟨t.1, by omega⟩ := (mem_filter.mp hA).2
          have h3 := congrArg (Fin.val : Fin 7 → ℕ) (h2.symm.trans h1); dsimp at h3; omega
        rcases mem_union.mp h with h4 | h5
        · rw [hH4] at h4; have hd1 := (mem_filter.mp h4).2; have hvt4 := (mem_sdiff.mp (mem_filter.mp h4).1).1
          have hsub : ({t₄.1, A.1} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => vs i ∈ b := by
            intro b hb; simp only [mem_insert, mem_singleton] at hb
            rcases hb with rfl | rfl; exact mem_filter.mpr ⟨hT_sub t₄.2, hvt4⟩; exact mem_filter.mpr ⟨A.2, hvA⟩
          have := card_le_card hsub; rw [card_pair hAt4.symm] at this; omega
        · rw [hH5] at h5; have hd1 := (mem_filter.mp h5).2; have hvt5 := (mem_sdiff.mp (mem_filter.mp h5).1).1
          have hsub : ({t₅.1, A.1} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => vs i ∈ b := by
            intro b hb; simp only [mem_insert, mem_singleton] at hb
            rcases hb with rfl | rfl; exact mem_filter.mpr ⟨hT_sub t₅.2, hvt5⟩; exact mem_filter.mpr ⟨A.2, hvA⟩
          have := card_le_card hsub; rw [card_pair hAt5.symm] at this; omega
      · obtain ⟨c, hc⟩ := hHrest_uniq (vs i) (mem_filter.mp h).1
        have ht0 : t = 0 := ((hc t).mp hvS).trans ((hc 0).mp (mem_filter.mp h).2).symm
        have hfb := hfb_ok i (by rw [hs]; decide); rw [hs] at hfb; rw [ht0] at hbit
        change bitOn ((w / 16 ^ i.1) % 16) 0 = true at hbit; rw [hbit] at hfb; cases hfb
      · obtain ⟨c, hc⟩ := hHrest_uniq (vs i) (mem_filter.mp h).1
        have ht1 : t = 1 := ((hc t).mp hvS).trans ((hc 1).mp (mem_filter.mp h).2).symm
        have hfb := hfb_ok i (by rw [hs]; decide); rw [hs] at hfb; rw [ht1] at hbit
        change bitOn ((w / 16 ^ i.1) % 16) 1 = true at hbit; rw [hbit] at hfb; cases hfb
      · obtain ⟨c, hc⟩ := hHrest_uniq (vs i) (mem_filter.mp h).1
        have ht2 : t = 2 := ((hc t).mp hvS).trans ((hc 2).mp (mem_filter.mp h).2).symm
        have hfb := hfb_ok i (by rw [hs]; decide); rw [hs] at hfb; rw [ht2] at hbit
        change bitOn ((w / 16 ^ i.1) % 16) 2 = true at hbit; rw [hbit] at hfb; cases hfb
      · obtain ⟨c, hc⟩ := hHrest_uniq (vs i) (mem_filter.mp h).1
        have ht3 : t = 3 := ((hc t).mp hvS).trans ((hc 3).mp (mem_filter.mp h).2).symm
        have hfb := hfb_ok i (by rw [hs]; decide); rw [hs] at hfb; rw [ht3] at hbit
        change bitOn ((w / 16 ^ i.1) % 16) 3 = true at hbit; rw [hbit] at hfb; cases hfb
      · rw [hvs_eq] at hvS
        obtain ⟨A, hA, hvA⟩ := mem_biUnion.mp hvS
        have hAb : A.1 ≠ b₁ := fun heq => by
          have h1 : c7 A = 6 := (hc7_6 A).mpr heq
          have h2 : c7 A = ⟨t.1, by omega⟩ := (mem_filter.mp hA).2
          have h3 := congrArg (Fin.val : Fin 7 → ℕ) (h2.symm.trans h1); dsimp at h3; omega
        have hd1 := (hsm_spec.2.2 hsm2).2.1
        have hsub : ({b₁, A.1} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => s_iso ∈ b := by
          intro b hb; simp only [mem_insert, mem_singleton] at hb
          rcases hb with rfl | rfl; exact mem_filter.mpr ⟨hb₁L3, hs_in_b1⟩; exact mem_filter.mpr ⟨A.2, hvA⟩
        have := card_le_card hsub; rw [card_pair hAb.symm] at this; omega
      · rw [hVstar] at h; obtain ⟨hm, hd2⟩ := mem_filter.mp h
        obtain ⟨hv45, _⟩ := mem_sdiff.mp hm; obtain ⟨hv4, hv5⟩ := mem_inter.mp hv45
        obtain ⟨A, hA, hvA⟩ := mem_biUnion.mp hvS
        have hAt4 : A.1 ≠ t₄.1 := fun heq => by
          have h1 : c7 A = 4 := (hc7_4 A).mpr heq
          have h2 : c7 A = ⟨t.1, by omega⟩ := (mem_filter.mp hA).2
          have h3 := congrArg (Fin.val : Fin 7 → ℕ) (h2.symm.trans h1); dsimp at h3; omega
        have hAt5 : A.1 ≠ t₅.1 := fun heq => by
          have h1 : c7 A = 5 := (hc7_5 A).mpr heq
          have h2 : c7 A = ⟨t.1, by omega⟩ := (mem_filter.mp hA).2
          have h3 := congrArg (Fin.val : Fin 7 → ℕ) (h2.symm.trans h1); dsimp at h3; omega
        have hsub : ({t₄.1, t₅.1, A.1} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => vs i ∈ b := by
          intro b hb; simp only [mem_insert, mem_singleton] at hb
          rcases hb with rfl | rfl | rfl
          · exact mem_filter.mpr ⟨hT_sub t₄.2, hv4⟩
          · exact mem_filter.mpr ⟨hT_sub t₅.2, hv5⟩
          · exact mem_filter.mpr ⟨A.2, hvA⟩
        have h3 : ({t₄.1, t₅.1, A.1} : Finset (Finset (Fin 13))).card = 3 := by
          rw [card_insert_of_notMem, card_pair]; exact hAt5.symm; simp [hne45, hAt4.symm]
        have := (card_le_card hsub).trans (le_of_eq hd2); omega
      · obtain ⟨c, hc⟩ := hK4_uniq (vs i) h
        have htc : t = c := (hc t).mp hvS
        have hval : (spec i).2.2 = t.1 := by
          rw [hs]; dsimp only
          have h0 := hc 0; have h1 := hc 1; have h2 := hc 2; have h3 := hc 3
          rw [htc]; fin_cases c <;> simp [h0, h1, h2, h3]
        have hfb := hfb_ok i (by rw [hval]; exact t.2)
        rw [hval] at hfb; change bitOn ((w / 16 ^ i.1) % 16) t.1 = true at hbit; rw [hbit] at hfb; cases hfb
    · -- hL1_disj:
      intro i hvL
      rw [hL1_eq] at hvL
      have hv_d450 : vs i ∈ D4i ∨ vs i ∈ D5i ∨ vs i ∈ D0 := by
        simp only [mem_union] at hvL
        rcases hvL with (h | h) | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (mem_sdiff.mp (mem_sdiff.mp h).1).1)
      rcases hspec_cases i with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hvs_eq, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · rcases hv_d450 with h4 | h5 | h0
        · exact disjoint_left.mp (hdisj7 (by decide : (0 : Fin 7) ≠ 4)) h (hD4i_sub h4)
        · exact disjoint_left.mp (hdisj7 (by decide : (0 : Fin 7) ≠ 5)) h (hD5i_sub h5)
        · exact disjoint_left.mp (hdisj7 (by decide : (0 : Fin 7) ≠ 6)) h h0
      · rcases mem_union.mp h with h1 | h2 <;> rcases hv_d450 with h4 | h5 | h0
        · exact disjoint_left.mp (hdisj7 (by decide : (1 : Fin 7) ≠ 4)) h1 (hD4i_sub h4)
        · exact disjoint_left.mp (hdisj7 (by decide : (1 : Fin 7) ≠ 5)) h1 (hD5i_sub h5)
        · exact disjoint_left.mp (hdisj7 (by decide : (1 : Fin 7) ≠ 6)) h1 h0
        · exact disjoint_left.mp (hdisj7 (by decide : (2 : Fin 7) ≠ 4)) h2 (hD4i_sub h4)
        · exact disjoint_left.mp (hdisj7 (by decide : (2 : Fin 7) ≠ 5)) h2 (hD5i_sub h5)
        · exact disjoint_left.mp (hdisj7 (by decide : (2 : Fin 7) ≠ 6)) h2 h0
      · have hr := (mem_filter.mp h).1; rcases hv_d450 with h4 | h5 | h0
        · exact disjoint_left.mp (hdisj7 (by decide : (3 : Fin 7) ≠ 4)) hr (hD4i_sub h4)
        · exact disjoint_left.mp (hdisj7 (by decide : (3 : Fin 7) ≠ 5)) hr (hD5i_sub h5)
        · exact disjoint_left.mp (hdisj7 (by decide : (3 : Fin 7) ≠ 6)) hr h0
      · have hr := (mem_filter.mp h).1; rcases hv_d450 with h4 | h5 | h0
        · exact disjoint_left.mp (hdisj7 (by decide : (3 : Fin 7) ≠ 4)) hr (hD4i_sub h4)
        · exact disjoint_left.mp (hdisj7 (by decide : (3 : Fin 7) ≠ 5)) hr (hD5i_sub h5)
        · exact disjoint_left.mp (hdisj7 (by decide : (3 : Fin 7) ≠ 6)) hr h0
      · have hr := (mem_filter.mp h).1; rcases hv_d450 with h4 | h5 | h0
        · exact disjoint_left.mp (hdisj7 (by decide : (3 : Fin 7) ≠ 4)) hr (hD4i_sub h4)
        · exact disjoint_left.mp (hdisj7 (by decide : (3 : Fin 7) ≠ 5)) hr (hD5i_sub h5)
        · exact disjoint_left.mp (hdisj7 (by decide : (3 : Fin 7) ≠ 6)) hr h0
      · have hr := (mem_filter.mp h).1; rcases hv_d450 with h4 | h5 | h0
        · exact disjoint_left.mp (hdisj7 (by decide : (3 : Fin 7) ≠ 4)) hr (hD4i_sub h4)
        · exact disjoint_left.mp (hdisj7 (by decide : (3 : Fin 7) ≠ 5)) hr (hD5i_sub h5)
        · exact disjoint_left.mp (hdisj7 (by decide : (3 : Fin 7) ≠ 6)) hr h0
      · rw [hvs_eq] at hv_d450; rcases hv_d450 with h4 | h5 | h0
        · exact hs_disj7 4 (hD4i_sub h4)
        · exact hs_disj7 5 (hD5i_sub h5)
        · exact hs_disj7 6 h0
      · rcases hv_d450 with h4 | h5 | h0
        · exact disjoint_left.mp (hdisj_vs_7 4) h (hD4i_sub h4)
        · exact disjoint_left.mp (hdisj_vs_7 5) h (hD5i_sub h5)
        · exact disjoint_left.mp (hdisj_vs_7 6) h h0
      · rw [hK4_eq] at h; rcases hv_d450 with h4 | h5 | h0
        · exact (mem_sdiff.mp h).2 h4
        · exact disjoint_left.mp (hdisj7 (by decide : (4 : Fin 7) ≠ 5)) (mem_sdiff.mp h).1 (hD5i_sub h5)
        · exact disjoint_left.mp (hdisj7 (by decide : (4 : Fin 7) ≠ 6)) (mem_sdiff.mp h).1 h0
    · -- hneed_cov:
      intro v; dsimp only
      have hv_in_vs : ∀ (v : Fin 13), v ∈ vsList → ∃ i : Fin vsList.length, vs i = v := fun v hv => by
        obtain ⟨i, hi⟩ := List.mem_iff_get.mp hv; exact ⟨i, hi⟩
      by_cases hvb : v ∈ b₁
      · by_cases hd2v : d3 v ≤ 2
        · have hvs' : v = s_iso := hb1_only_s v hvb hd2v
          rw [hvs'] at hvb hd2v ⊢
          rcases show sm = 0 ∨ sm = 1 ∨ sm = 2 by omega with hsm0 | hsm1 | hsm2
          · have := hsm_spec.1 hsm0 s_iso hvb; dsimp only [d3] at hd2v; omega
          · have hds := (hsm_spec.2.1 hsm1).2.1
            change (12 - 2 * d3 s_iso - if s_iso ∈ b₁ then 1 else 0) - (if s_iso ≠ s_iso ∧ s_iso ∈ b₁ then 5 else 6) ≤ _
            dsimp only [d3]; simp only [hds, hvb, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
            by_cases hloc2 : sLoc = 2
            · have h4in : s_iso ∈ A4 := hs4_in (hs4_iff.mpr (Or.inr hloc2))
              simp only [h4in, ↓reduceIte]; omega
            · have h5in : s_iso ∈ A5 := hs5_in (hs5_iff.mpr ⟨by omega, hloc2⟩)
              simp only [h5in, ↓reduceIte]; omega
          · have hds := (hsm_spec.2.2 hsm2).2.1
            have hex : ∃ i : Fin vsList.length, vs i = s_iso :=
              hv_in_vs s_iso (by dsimp only [vsList, lS]; simp [hsm2])
            rw [dif_pos hex]
            have hpop : popcnt 4 (assign hex.choose) = (spec hex.choose).2.1 := hpop_eq hex.choose
            have hnd1 : (spec hex.choose).2.1 = 1 := by
              rcases hspec_cases hex.choose with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, hs⟩ | ⟨h, _⟩ | ⟨h, _⟩
              · exact absurd (hex.choose_spec ▸ h) (hs_disj7 0)
              · rcases mem_union.mp (hex.choose_spec ▸ h) with h4 | h5
                · exact absurd h4 (hs_disj7 1)
                · exact absurd h5 (hs_disj7 2)
              · exact absurd (mem_filter.mp (hex.choose_spec ▸ h)).1 (hs_disj7 3)
              · exact absurd (mem_filter.mp (hex.choose_spec ▸ h)).1 (hs_disj7 3)
              · exact absurd (mem_filter.mp (hex.choose_spec ▸ h)).1 (hs_disj7 3)
              · exact absurd (mem_filter.mp (hex.choose_spec ▸ h)).1 (hs_disj7 3)
              · rw [hs]
              · rw [hex.choose_spec, hVstar] at h; exact absurd hvb (mem_sdiff.mp (mem_filter.mp h).1).2
              · rw [hex.choose_spec, hK4_eq] at h; exact absurd (mem_sdiff.mp h).1 (hs_disj7 4)
            have hloc0 : sLoc = 0 := by simp [hsm2] at hsLoc_lt; omega
            have h4in : s_iso ∈ A4 := hs4_in (hs4_iff.mpr (Or.inl hsm2))
            have h5in : s_iso ∈ A5 := hs5_in (hs5_iff.mpr ⟨by omega, by omega⟩)
            change (12 - 2 * d3 s_iso - if s_iso ∈ b₁ then 1 else 0) - (if s_iso ≠ s_iso ∧ s_iso ∈ b₁ then 5 else 6) ≤ _
            dsimp only [d3]; simp only [hds, hvb, ne_eq, not_true_eq_false, false_and, hpop, hnd1, h4in, h5in, ↓reduceIte]; omega
        · change (12 - 2 * d3 v - if v ∈ b₁ then 1 else 0) - _ ≤ _
          simp only [hvb, ↓reduceIte]; split_ifs <;> omega
      · by_cases hd0v : d3 v = 0
        · have hv0 : v ∈ H0 := by rw [hH0]; exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hvb⟩, hd0v⟩
          have hex := hv_in_vs v (by dsimp only [vsList, lH0]; simp [hv0])
          rw [dif_pos hex]
          have hpop : popcnt 4 (assign hex.choose) = (spec hex.choose).2.1 := hpop_eq hex.choose
          have hnd4 : (spec hex.choose).2.1 = 4 := by
            rcases hspec_cases hex.choose with ⟨_, hs⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hvs_eq, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
            · rw [hs]
            · rcases mem_union.mp (hex.choose_spec ▸ h) with h4 | h5
              · exact absurd h4 (disjoint_left.mp (hdisj7 (by decide : (0 : Fin 7) ≠ 1)) hv0)
              · exact absurd h5 (disjoint_left.mp (hdisj7 (by decide : (0 : Fin 7) ≠ 2)) hv0)
            · exact absurd (mem_filter.mp (hex.choose_spec ▸ h)).1 (disjoint_left.mp (hdisj7 (by decide : (0 : Fin 7) ≠ 3)) hv0)
            · exact absurd (mem_filter.mp (hex.choose_spec ▸ h)).1 (disjoint_left.mp (hdisj7 (by decide : (0 : Fin 7) ≠ 3)) hv0)
            · exact absurd (mem_filter.mp (hex.choose_spec ▸ h)).1 (disjoint_left.mp (hdisj7 (by decide : (0 : Fin 7) ≠ 3)) hv0)
            · exact absurd (mem_filter.mp (hex.choose_spec ▸ h)).1 (disjoint_left.mp (hdisj7 (by decide : (0 : Fin 7) ≠ 3)) hv0)
            · rw [← hex.choose_spec, hvs_eq] at hv0; exact absurd hv0 (hs_disj7 0)
            · rw [hex.choose_spec] at h; exact absurd hv0 (disjoint_left.mp (hdisj_vs_7 0) h)
            · rw [hex.choose_spec, hK4_eq] at h; exact absurd (mem_sdiff.mp h).1 (disjoint_left.mp (hdisj7 (by decide : (0 : Fin 7) ≠ 4)) hv0)
          obtain ⟨h4in, h5in⟩ := hH0r_45 v (mem_union_left _ hv0)
          change (12 - 2 * d3 v - if v ∈ b₁ then 1 else 0) - (if v ≠ s_iso ∧ v ∈ b₁ then 5 else 6) ≤ _
          simp only [hd0v, hvb, and_false, hpop, hnd4, h4in, h5in, ↓reduceIte]; omega
        · by_cases hd1v : d3 v = 1
          · by_cases ht4v : v ∈ t₄.1
            · have hv4 : v ∈ H4 := by rw [hH4]; exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨ht4v, hvb⟩, hd1v⟩
              have hex := hv_in_vs v (by dsimp only [vsList, lKm]; simp [hv4])
              rw [dif_pos hex]
              have hpop : popcnt 4 (assign hex.choose) = (spec hex.choose).2.1 := hpop_eq hex.choose
              have hnd3 : (spec hex.choose).2.1 = 3 := by
                rcases hspec_cases hex.choose with ⟨h, _⟩ | ⟨_, hs⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hvs_eq, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
                · exact absurd (hex.choose_spec ▸ h) (disjoint_left.mp (hdisj7 (by decide : (1 : Fin 7) ≠ 0)) hv4)
                · rw [hs]
                · exact absurd (mem_filter.mp (hex.choose_spec ▸ h)).1 (disjoint_left.mp (hdisj7 (by decide : (1 : Fin 7) ≠ 3)) hv4)
                · exact absurd (mem_filter.mp (hex.choose_spec ▸ h)).1 (disjoint_left.mp (hdisj7 (by decide : (1 : Fin 7) ≠ 3)) hv4)
                · exact absurd (mem_filter.mp (hex.choose_spec ▸ h)).1 (disjoint_left.mp (hdisj7 (by decide : (1 : Fin 7) ≠ 3)) hv4)
                · exact absurd (mem_filter.mp (hex.choose_spec ▸ h)).1 (disjoint_left.mp (hdisj7 (by decide : (1 : Fin 7) ≠ 3)) hv4)
                · rw [← hex.choose_spec, hvs_eq] at hv4; exact absurd hv4 (hs_disj7 1)
                · rw [hex.choose_spec] at h; exact absurd hv4 (disjoint_left.mp (hdisj_vs_7 1) h)
                · rw [hex.choose_spec, hK4_eq] at h; exact absurd (mem_sdiff.mp h).1 (disjoint_left.mp (hdisj7 (by decide : (1 : Fin 7) ≠ 4)) hv4)
              obtain ⟨h5in, _⟩ := hH4_5 v hv4
              change (12 - 2 * d3 v - if v ∈ b₁ then 1 else 0) - (if v ≠ s_iso ∧ v ∈ b₁ then 5 else 6) ≤ _
              simp only [hd1v, hvb, and_false, hpop, hnd3, h5in, ↓reduceIte]; omega
            · by_cases ht5v : v ∈ t₅.1
              · have hv5 : v ∈ H5 := by rw [hH5]; exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨ht5v, hvb⟩, hd1v⟩
                have hex := hv_in_vs v (by dsimp only [vsList, lKm]; simp [hv5])
                rw [dif_pos hex]
                have hpop : popcnt 4 (assign hex.choose) = (spec hex.choose).2.1 := hpop_eq hex.choose
                have hnd3 : (spec hex.choose).2.1 = 3 := by
                  rcases hspec_cases hex.choose with ⟨h, _⟩ | ⟨_, hs⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hvs_eq, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
                  · exact absurd (hex.choose_spec ▸ h) (disjoint_left.mp (hdisj7 (by decide : (2 : Fin 7) ≠ 0)) hv5)
                  · rw [hs]
                  · exact absurd (mem_filter.mp (hex.choose_spec ▸ h)).1 (disjoint_left.mp (hdisj7 (by decide : (2 : Fin 7) ≠ 3)) hv5)
                  · exact absurd (mem_filter.mp (hex.choose_spec ▸ h)).1 (disjoint_left.mp (hdisj7 (by decide : (2 : Fin 7) ≠ 3)) hv5)
                  · exact absurd (mem_filter.mp (hex.choose_spec ▸ h)).1 (disjoint_left.mp (hdisj7 (by decide : (2 : Fin 7) ≠ 3)) hv5)
                  · exact absurd (mem_filter.mp (hex.choose_spec ▸ h)).1 (disjoint_left.mp (hdisj7 (by decide : (2 : Fin 7) ≠ 3)) hv5)
                  · rw [← hex.choose_spec, hvs_eq] at hv5; exact absurd hv5 (hs_disj7 2)
                  · rw [hex.choose_spec] at h; exact absurd hv5 (disjoint_left.mp (hdisj_vs_7 2) h)
                  · rw [hex.choose_spec, hK4_eq] at h; exact absurd (mem_sdiff.mp h).1 (disjoint_left.mp (hdisj7 (by decide : (2 : Fin 7) ≠ 4)) hv5)
                obtain ⟨h4in, _⟩ := hH5_4 v hv5
                change (12 - 2 * d3 v - if v ∈ b₁ then 1 else 0) - (if v ≠ s_iso ∧ v ∈ b₁ then 5 else 6) ≤ _
                simp only [hd1v, hvb, and_false, hpop, hnd3, h4in, ↓reduceIte]; omega
              · have hvr : v ∈ Hrest := by rw [hHrest]; exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hvb⟩, hd1v, ht4v, ht5v⟩
                have hvr_u : v ∈ Hr 0 ∨ v ∈ Hr 1 ∨ v ∈ Hr 2 ∨ v ∈ Hr 3 := by
                  have : v ∈ Hr 0 ∪ Hr 1 ∪ Hr 2 ∪ Hr 3 := hHr_union.symm ▸ hvr
                  simpa only [mem_union, or_assoc] using this
                have hex := hv_in_vs v (by
                  dsimp only [vsList, lB0, lB1, lB2, lB3]
                  rcases hvr_u with h | h | h | h <;>
                    simp only [List.mem_append, Finset.mem_toList, h, true_or, or_true])
                rw [dif_pos hex]
                have hpop : popcnt 4 (assign hex.choose) = (spec hex.choose).2.1 := hpop_eq hex.choose
                have hnd2 : (spec hex.choose).2.1 = 2 := by
                  rcases hspec_cases hex.choose with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hs⟩ | ⟨_, hs⟩ | ⟨_, hs⟩ | ⟨_, hs⟩ | ⟨_, hvs_eq, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
                  · exact absurd (hex.choose_spec ▸ h) (disjoint_left.mp (hdisj7 (by decide : (3 : Fin 7) ≠ 0)) hvr)
                  · rcases mem_union.mp (hex.choose_spec ▸ h) with h4 | h5
                    · exact absurd h4 (disjoint_left.mp (hdisj7 (by decide : (3 : Fin 7) ≠ 1)) hvr)
                    · exact absurd h5 (disjoint_left.mp (hdisj7 (by decide : (3 : Fin 7) ≠ 2)) hvr)
                  · rw [hs]
                  · rw [hs]
                  · rw [hs]
                  · rw [hs]
                  · rw [← hex.choose_spec, hvs_eq] at hvr; exact absurd hvr (hs_disj7 3)
                  · rw [hex.choose_spec] at h; exact absurd hvr (disjoint_left.mp (hdisj_vs_7 3) h)
                  · rw [hex.choose_spec, hK4_eq] at h; exact absurd (mem_sdiff.mp h).1 (disjoint_left.mp (hdisj7 (by decide : (3 : Fin 7) ≠ 4)) hvr)
                obtain ⟨h4in, h5in⟩ := hH0r_45 v (mem_union_right _ hvr)
                change (12 - 2 * d3 v - if v ∈ b₁ then 1 else 0) - (if v ≠ s_iso ∧ v ∈ b₁ then 5 else 6) ≤ _
                simp only [hd1v, hvb, and_false, hpop, hnd2, h4in, h5in, ↓reduceIte]; omega
          · by_cases hd2v : d3 v = 2
            · change (12 - 2 * d3 v - if v ∈ b₁ then 1 else 0) - (if v ≠ s_iso ∧ v ∈ b₁ then 5 else 6) ≤ _
              simp only [hd2v, hvb, and_false, ↓reduceIte]
              by_cases hex : ∃ i : Fin vsList.length, vs i = v
              · rw [dif_pos hex]
                have hpop : popcnt 4 (assign hex.choose) = (spec hex.choose).2.1 := hpop_eq hex.choose
                have hnd2 : 2 ≤ (spec hex.choose).2.1 := by
                  dsimp only [d3] at hd2v
                  rcases hspec_cases hex.choose with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hvs_eq, _⟩ | ⟨_, hs⟩ | ⟨_, hs⟩
                  · rw [hex.choose_spec, hH0] at h; have := (mem_filter.mp h).2; omega
                  · rcases mem_union.mp (hex.choose_spec ▸ h) with h4 | h5
                    · rw [hH4] at h4; have := (mem_filter.mp h4).2; omega
                    · rw [hH5] at h5; have := (mem_filter.mp h5).2; omega
                  · rw [hex.choose_spec] at h; have := (mem_filter.mp h).1; rw [hHrest] at this; have := (mem_filter.mp this).2.1; omega
                  · rw [hex.choose_spec] at h; have := (mem_filter.mp h).1; rw [hHrest] at this; have := (mem_filter.mp this).2.1; omega
                  · rw [hex.choose_spec] at h; have := (mem_filter.mp h).1; rw [hHrest] at this; have := (mem_filter.mp this).2.1; omega
                  · rw [hex.choose_spec] at h; have := (mem_filter.mp h).1; rw [hHrest] at this; have := (mem_filter.mp this).2.1; omega
                  · rw [← hex.choose_spec, hvs_eq] at hvb; exact absurd hs_in_b1 hvb
                  · rw [hs]
                  · rw [hs]
                omega
              · rw [dif_neg hex]
                by_cases hvL : v ∈ L1
                · rw [if_pos hvL]; rcases hL1_45 v hvL with h4 | h5
                  · simp only [h4, ↓reduceIte]; omega
                  · simp only [h5, ↓reduceIte]; omega
                · have hvD0b : v ∈ D0b := by
                    by_cases ht4v : v ∈ t₄.1
                    · by_cases ht5v : v ∈ t₅.1
                      · have : v ∈ Vstar := by rw [hVstar]; exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_inter.mpr ⟨ht4v, ht5v⟩, hvb⟩, hd2v⟩
                        exact absurd (hv_in_vs v (by dsimp only [vsList, lVs]; simp [this])) hex
                      · have hvD4 : v ∈ D4 := by rw [hD4]; exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ht4v, hvb⟩, ht5v⟩, hd2v⟩
                        by_cases h4i : v ∈ D4i
                        · exact absurd (by rw [hL1_eq]; simp [h4i]) hvL
                        · have hvK : v ∈ K4 := by rw [hK4_eq]; exact mem_sdiff.mpr ⟨hvD4, h4i⟩
                          exact absurd (hv_in_vs v (by dsimp only [vsList]; simp [(hlK4_mem v).mpr hvK])) hex
                    · by_cases ht5v : v ∈ t₅.1
                      · have hvD5 : v ∈ D5 := by rw [hD5]; exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ht5v, hvb⟩, ht4v⟩, hd2v⟩
                        by_cases h5i : v ∈ D5i
                        · exact absurd (by rw [hL1_eq]; simp [h5i]) hvL
                        · have : v ∈ K5 := by rw [hK5_eq]; exact mem_sdiff.mpr ⟨hvD5, h5i⟩
                          rw [hK5_empty] at this; exact absurd this (notMem_empty _)
                      · have hvD0 : v ∈ D0 := by rw [hD0]; exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hvb⟩, hd2v, ht4v, ht5v⟩
                        by_contra hnb
                        have : v ∈ L1 := by rw [hL1_eq, hK0_empty, sdiff_empty]; simp [hvD0, hnb]
                        exact hvL this
                  obtain ⟨h4, h5⟩ := hD0b_45 v hvD0b; simp only [h4, h5, ↓reduceIte]; omega
            · change (12 - 2 * d3 v - if v ∈ b₁ then 1 else 0) - _ ≤ _
              simp only [hvb, and_false, ↓reduceIte]; omega
    · -- hA4_pos:
      intro v hv
      have hm := hA4_sub hv; simp only [mem_union] at hm
      rcases hm with (((((h | h) | h) | h) | h) | h)
      · rw [hH0] at h; obtain ⟨hvb, hd0'⟩ := mem_filter.mp h; change 0 < (12 - 2 * d3 v - _) - _; dsimp only [d3]; simp only [hd0', (mem_sdiff.mp hvb).2, and_false, ↓reduceIte]; omega
      · rw [hH5] at h; obtain ⟨hvb, hd1'⟩ := mem_filter.mp h; change 0 < (12 - 2 * d3 v - _) - _; dsimp only [d3]; simp only [hd1', (mem_sdiff.mp hvb).2, and_false, ↓reduceIte]; omega
      · rw [hHrest] at h; obtain ⟨hvb, hd1', _, _⟩ := mem_filter.mp h; change 0 < (12 - 2 * d3 v - _) - _; dsimp only [d3]; simp only [hd1', (mem_sdiff.mp hvb).2, and_false, ↓reduceIte]; omega
      · split_ifs at h with hs4'
        · have hv' := mem_singleton.mp h; rw [hv']
          have h4c : sm = 2 ∨ sLoc = 2 := hs4_iff.mp hs4'
          change 0 < (12 - 2 * d3 s_iso - if s_iso ∈ b₁ then 1 else 0) - (if s_iso ≠ s_iso ∧ s_iso ∈ b₁ then 5 else 6)
          dsimp only [d3]
          rcases h4c with hsm2 | hloc2
          · simp only [(hsm_spec.2.2 hsm2).2.1, hs_in_b1, ne_eq, not_true_eq_false, false_and, ↓reduceIte]; omega
          · have hsm1 : sm = 1 := by by_contra hne; simp [hne] at hsLoc_lt; omega
            simp only [(hsm_spec.2.1 hsm1).2.1, hs_in_b1, ne_eq, not_true_eq_false, false_and, ↓reduceIte]; omega
        · exact absurd h (notMem_empty _)
      · obtain ⟨hd2, hnb, _, _⟩ := hD5i_p v h; change 0 < (12 - 2 * d3 v - _) - _; simp only [hd2, hnb, and_false, ↓reduceIte]; omega
      · have h0 := (mem_sdiff.mp h).1; rw [hD0] at h0; obtain ⟨hvb, hd2, _, _⟩ := mem_filter.mp h0
        change 0 < (12 - 2 * d3 v - _) - _; dsimp only [d3]; simp only [hd2, (mem_sdiff.mp hvb).2, and_false, ↓reduceIte]; omega
    · -- hA5_pos:
      intro v hv
      have hm := hA5_sub hv; simp only [mem_union] at hm
      rcases hm with (((((h | h) | h) | h) | h) | h)
      · rw [hH0] at h; obtain ⟨hvb, hd0'⟩ := mem_filter.mp h; change 0 < (12 - 2 * d3 v - _) - _; dsimp only [d3]; simp only [hd0', (mem_sdiff.mp hvb).2, and_false, ↓reduceIte]; omega
      · rw [hH4] at h; obtain ⟨hvb, hd1'⟩ := mem_filter.mp h; change 0 < (12 - 2 * d3 v - _) - _; dsimp only [d3]; simp only [hd1', (mem_sdiff.mp hvb).2, and_false, ↓reduceIte]; omega
      · rw [hHrest] at h; obtain ⟨hvb, hd1', _, _⟩ := mem_filter.mp h; change 0 < (12 - 2 * d3 v - _) - _; dsimp only [d3]; simp only [hd1', (mem_sdiff.mp hvb).2, and_false, ↓reduceIte]; omega
      · split_ifs at h with hs5'
        · have hv' := mem_singleton.mp h; rw [hv']
          have h5c : 1 ≤ sm ∧ sLoc ≠ 2 := hs5_iff.mp hs5'
          change 0 < (12 - 2 * d3 s_iso - if s_iso ∈ b₁ then 1 else 0) - (if s_iso ≠ s_iso ∧ s_iso ∈ b₁ then 5 else 6)
          dsimp only [d3]
          rcases show sm = 1 ∨ sm = 2 by omega with hsm1 | hsm2
          · simp only [(hsm_spec.2.1 hsm1).2.1, hs_in_b1, ne_eq, not_true_eq_false, false_and, ↓reduceIte]; omega
          · simp only [(hsm_spec.2.2 hsm2).2.1, hs_in_b1, ne_eq, not_true_eq_false, false_and, ↓reduceIte]; omega
        · exact absurd h (notMem_empty _)
      · obtain ⟨hd2, hnb, _, _⟩ := hD4i_p v h; change 0 < (12 - 2 * d3 v - _) - _; simp only [hd2, hnb, and_false, ↓reduceIte]; omega
      · have h0 := (mem_sdiff.mp h).1; rw [hD0] at h0; obtain ⟨hvb, hd2, _, _⟩ := mem_filter.mp h0
        change 0 < (12 - 2 * d3 v - _) - _; dsimp only [d3]; simp only [hd2, (mem_sdiff.mp hvb).2, and_false, ↓reduceIte]; omega
    · -- hvs_pos:
      intro i
      rcases hspec_cases i with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨hsm2, hvs_eq, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · rw [hH0] at h; obtain ⟨hvb, hd0'⟩ := mem_filter.mp h; change 0 < (12 - 2 * d3 (vs i) - _) - _; dsimp only [d3]; simp only [hd0', (mem_sdiff.mp hvb).2, and_false, ↓reduceIte]; omega
      · rcases mem_union.mp h with h4 | h5
        · rw [hH4] at h4; obtain ⟨hvb, hd1'⟩ := mem_filter.mp h4; change 0 < (12 - 2 * d3 (vs i) - _) - _; dsimp only [d3]; simp only [hd1', (mem_sdiff.mp hvb).2, and_false, ↓reduceIte]; omega
        · rw [hH5] at h5; obtain ⟨hvb, hd1'⟩ := mem_filter.mp h5; change 0 < (12 - 2 * d3 (vs i) - _) - _; dsimp only [d3]; simp only [hd1', (mem_sdiff.mp hvb).2, and_false, ↓reduceIte]; omega
      · have hr := (mem_filter.mp h).1; rw [hHrest] at hr; obtain ⟨hvb, hd1', _, _⟩ := mem_filter.mp hr; change 0 < (12 - 2 * d3 (vs i) - _) - _; dsimp only [d3]; simp only [hd1', (mem_sdiff.mp hvb).2, and_false, ↓reduceIte]; omega
      · have hr := (mem_filter.mp h).1; rw [hHrest] at hr; obtain ⟨hvb, hd1', _, _⟩ := mem_filter.mp hr; change 0 < (12 - 2 * d3 (vs i) - _) - _; dsimp only [d3]; simp only [hd1', (mem_sdiff.mp hvb).2, and_false, ↓reduceIte]; omega
      · have hr := (mem_filter.mp h).1; rw [hHrest] at hr; obtain ⟨hvb, hd1', _, _⟩ := mem_filter.mp hr; change 0 < (12 - 2 * d3 (vs i) - _) - _; dsimp only [d3]; simp only [hd1', (mem_sdiff.mp hvb).2, and_false, ↓reduceIte]; omega
      · have hr := (mem_filter.mp h).1; rw [hHrest] at hr; obtain ⟨hvb, hd1', _, _⟩ := mem_filter.mp hr; change 0 < (12 - 2 * d3 (vs i) - _) - _; dsimp only [d3]; simp only [hd1', (mem_sdiff.mp hvb).2, and_false, ↓reduceIte]; omega
      · rw [hvs_eq]; change 0 < (12 - 2 * d3 s_iso - _) - _; dsimp only [d3]; simp only [(hsm_spec.2.2 hsm2).2.1, hs_in_b1, ne_eq, not_true_eq_false, false_and, ↓reduceIte]; omega
      · rw [hVstar] at h; obtain ⟨hvb, hd2'⟩ := mem_filter.mp h; change 0 < (12 - 2 * d3 (vs i) - _) - _; dsimp only [d3]; simp only [hd2', (mem_sdiff.mp hvb).2, and_false, ↓reduceIte]; omega
      · rw [hK4_eq] at h; have h4 := (mem_sdiff.mp h).1; rw [hD4] at h4; obtain ⟨hvb, hd2'⟩ := mem_filter.mp h4
        change 0 < (12 - 2 * d3 (vs i) - _) - _; dsimp only [d3]; simp only [hd2', (mem_sdiff.mp (mem_sdiff.mp hvb).1).2, and_false, ↓reduceIte]; omega
    · -- hL1_need2:
      intro v hv; rw [hL1_eq] at hv; simp only [mem_union] at hv
      rcases hv with (h | h) | h
      · obtain ⟨hd2, hnb, _, _⟩ := hD4i_p v h; change 2 ≤ (12 - 2 * d3 v - _) - _; simp only [hd2, hnb, and_false, ↓reduceIte]; omega
      · obtain ⟨hd2, hnb, _, _⟩ := hD5i_p v h; change 2 ≤ (12 - 2 * d3 v - _) - _; simp only [hd2, hnb, and_false, ↓reduceIte]; omega
      · obtain ⟨hd2, hnb, _, _⟩ := hD0i_p v h; change 2 ≤ (12 - 2 * d3 v - _) - _; simp only [hd2, hnb, and_false, ↓reduceIte]; omega
    · -- hf45_need:
      intro i
      rw [hpop_eq i]; dsimp only [f45]
      rcases hspec_cases i with ⟨h, hs⟩ | ⟨h, hs⟩ | ⟨h, hs⟩ | ⟨h, hs⟩ | ⟨h, hs⟩ | ⟨h, hs⟩ | ⟨hsm2, hvs_eq, hs⟩ | ⟨h, hs⟩ | ⟨h, hs⟩
      · rw [hs]; rw [hH0] at h; obtain ⟨hvb, hd0'⟩ := mem_filter.mp h; change 2 + 4 ≤ (12 - 2 * d3 (vs i) - _) - _; dsimp only [d3]; simp only [hd0', (mem_sdiff.mp hvb).2, and_false, ↓reduceIte]; omega
      · rw [hs]; rcases mem_union.mp h with h4 | h5
        · rw [hH4] at h4; obtain ⟨hvb, hd1'⟩ := mem_filter.mp h4; change 1 + 3 ≤ (12 - 2 * d3 (vs i) - _) - _; dsimp only [d3]; simp only [hd1', (mem_sdiff.mp hvb).2, and_false, ↓reduceIte]; omega
        · rw [hH5] at h5; obtain ⟨hvb, hd1'⟩ := mem_filter.mp h5; change 1 + 3 ≤ (12 - 2 * d3 (vs i) - _) - _; dsimp only [d3]; simp only [hd1', (mem_sdiff.mp hvb).2, and_false, ↓reduceIte]; omega
      · rw [hs]; have hr := (mem_filter.mp h).1; rw [hHrest] at hr; obtain ⟨hvb, hd1', _, _⟩ := mem_filter.mp hr; change 2 + 2 ≤ (12 - 2 * d3 (vs i) - _) - _; dsimp only [d3]; simp only [hd1', (mem_sdiff.mp hvb).2, and_false, ↓reduceIte]; omega
      · rw [hs]; have hr := (mem_filter.mp h).1; rw [hHrest] at hr; obtain ⟨hvb, hd1', _, _⟩ := mem_filter.mp hr; change 2 + 2 ≤ (12 - 2 * d3 (vs i) - _) - _; dsimp only [d3]; simp only [hd1', (mem_sdiff.mp hvb).2, and_false, ↓reduceIte]; omega
      · rw [hs]; have hr := (mem_filter.mp h).1; rw [hHrest] at hr; obtain ⟨hvb, hd1', _, _⟩ := mem_filter.mp hr; change 2 + 2 ≤ (12 - 2 * d3 (vs i) - _) - _; dsimp only [d3]; simp only [hd1', (mem_sdiff.mp hvb).2, and_false, ↓reduceIte]; omega
      · rw [hs]; have hr := (mem_filter.mp h).1; rw [hHrest] at hr; obtain ⟨hvb, hd1', _, _⟩ := mem_filter.mp hr; change 2 + 2 ≤ (12 - 2 * d3 (vs i) - _) - _; dsimp only [d3]; simp only [hd1', (mem_sdiff.mp hvb).2, and_false, ↓reduceIte]; omega
      · rw [hs, hvs_eq]; change 2 + 1 ≤ (12 - 2 * d3 s_iso - _) - _; dsimp only [d3]; simp only [(hsm_spec.2.2 hsm2).2.1, hs_in_b1, ne_eq, not_true_eq_false, false_and, ↓reduceIte]; omega
      · rw [hs]; rw [hVstar] at h; obtain ⟨hvb, hd2'⟩ := mem_filter.mp h; change 0 + 2 ≤ (12 - 2 * d3 (vs i) - _) - _; dsimp only [d3]; simp only [hd2', (mem_sdiff.mp hvb).2, and_false, ↓reduceIte]; omega
      · rw [hs]; rw [hK4_eq] at h; have h4 := (mem_sdiff.mp h).1; rw [hD4] at h4; obtain ⟨hvb, hd2'⟩ := mem_filter.mp h4
        change 0 + 2 ≤ (12 - 2 * d3 (vs i) - _) - _; dsimp only [d3]; simp only [hd2', (mem_sdiff.mp (mem_sdiff.mp hvb).1).2, and_false, ↓reduceIte]; omega
    · -- hA45_need2:
      intro v hv4 hv5
      have hm := hA4_sub hv4; simp only [mem_union] at hm
      rcases hm with (((((h | h) | h) | h) | h) | h)
      · rw [hH0] at h; obtain ⟨hvb, hd0'⟩ := mem_filter.mp h; change 2 ≤ (12 - 2 * d3 v - _) - _; dsimp only [d3]; simp only [hd0', (mem_sdiff.mp hvb).2, and_false, ↓reduceIte]; omega
      · rw [hH5] at h; obtain ⟨hvb, hd1'⟩ := mem_filter.mp h; change 2 ≤ (12 - 2 * d3 v - _) - _; dsimp only [d3]; simp only [hd1', (mem_sdiff.mp hvb).2, and_false, ↓reduceIte]; omega
      · rw [hHrest] at h; obtain ⟨hvb, hd1', _, _⟩ := mem_filter.mp h; change 2 ≤ (12 - 2 * d3 v - _) - _; dsimp only [d3]; simp only [hd1', (mem_sdiff.mp hvb).2, and_false, ↓reduceIte]; omega
      · split_ifs at h with hs4'
        · have hv' := mem_singleton.mp h; rw [hv'] at hv5 ⊢
          have h4c : sm = 2 ∨ sLoc = 2 := hs4_iff.mp hs4'
          rcases h4c with hsm2 | hloc2
          · change 2 ≤ (12 - 2 * d3 s_iso - _) - _; dsimp only [d3]; simp only [(hsm_spec.2.2 hsm2).2.1, hs_in_b1, ne_eq, not_true_eq_false, false_and, ↓reduceIte]; omega
          · exact absurd hv5 (hs5_out (by by_contra hne; have := (hs5_iff.mp (by omega)).2; exact this hloc2))
        · exact absurd h (notMem_empty _)
      · obtain ⟨hd2, hnb, _, _⟩ := hD5i_p v h; change 2 ≤ (12 - 2 * d3 v - _) - _; simp only [hd2, hnb, and_false, ↓reduceIte]; omega
      · have h0 := (mem_sdiff.mp h).1; rw [hD0] at h0; obtain ⟨hvb, hd2, _, _⟩ := mem_filter.mp h0
        change 2 ≤ (12 - 2 * d3 v - _) - _; dsimp only [d3]; simp only [hd2, (mem_sdiff.mp hvb).2, and_false, ↓reduceIte]; omega
end E19H3Case2AClose
end

section
open Finset
open scoped Classical
open E19H3Bal6Engine E19H3Proof  E19H3SmallCases
open E19H3Case2ATables E19H3Case2A E19H3Case2AExtra E19H3Case2ABridge E19H3Case2AMain E19H3Case2ANh5 E19H3Case2AClose
namespace E19H3Case2AFinish
private lemma map_const_eq_repV2' {α : Type*} (c : ℕ × ℕ × ℕ × ℕ) (l : List α) :
    l.map (fun _ => c) = repV2 c l.length := by
  induction l with
  | nil => rfl
  | cons _ t ih => simp [repV2, ih]
private lemma list_nodup_append' {α : Type*} {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hd : ∀ x ∈ l₁, x ∉ l₂) : (l₁ ++ l₂).Nodup :=
  List.nodup_append.mpr ⟨h1, h2, fun a ha b hb hab => hd a ha (hab ▸ hb)⟩
private lemma get_zip_mem' {α β : Type*} (xs : List α) (ys : List β) (hlen : xs.length = ys.length)
    (i : Fin xs.length) :
    (xs.get i, ys.get ⟨i.1, hlen ▸ i.2⟩) ∈ xs.zip ys := by
  induction xs generalizing ys with
  | nil => exact Fin.elim0 i
  | cons a as ih =>
    cases ys with
    | nil => cases hlen
    | cons b bs =>
      rcases i with ⟨_ | k, hk⟩
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih bs (Nat.succ.inj hlen) ⟨k, Nat.lt_of_succ_lt_succ hk⟩)
private lemma zip_append_eq' {α β : Type*} (a₁ a₂ : List α) (b₁ b₂ : List β)
    (h1 : a₁.length = b₁.length) :
    (a₁ ++ a₂).zip (b₁ ++ b₂) = a₁.zip b₁ ++ a₂.zip b₂ := by
  induction a₁ generalizing b₁ with
  | nil => cases b₁ with | nil => rfl | cons _ _ => cases h1
  | cons x xs ih =>
    cases b₁ with
    | nil => cases h1
    | cons y ys => simp [ih ys (Nat.succ.inj h1)]
private lemma mem_zip_map_const' {α β : Type*} {xs : List α} {c : β} {p : α × β}
    (hp : p ∈ xs.zip (xs.map fun _ => c)) : p.1 ∈ xs ∧ p.2 = c := by
  induction xs with
  | nil => cases hp
  | cons a as ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | htail
    · exact ⟨List.mem_cons_self, rfl⟩
    · obtain ⟨h1, h2⟩ := ih htail; exact ⟨List.mem_cons_of_mem _ h1, h2⟩
private lemma extra_p1_bounds (hd0 m4 m5 nRest a4 a5 a0 s5e s4e ze r5 r4o a4i a5i a0i : ℕ)
    (hr5 : r5 = 4 - (hd0 + m4 + m5 + nRest - m5 + s5e))
    (hr4o : r4o = min (4 - (m5 + if s4e = 1 ∧ s5e = 0 then 1 else 0)) (5 - (hd0 + m4 + m5 + nRest - m4 + s4e)))
    (ha4i : a4i = min a4 r5) (ha5i : a5i = min a5 r4o) (ha0i : a0i = min a0 ((r5 - a4i) + (r4o - a5i)))
    (hrem5 : hd0 + m4 + m5 + nRest - m5 + s5e ≤ 4)
    (hrem4o : m5 + (if s4e = 1 ∧ s5e = 0 then 1 else 0) ≤ 4)
    (hrem4t : hd0 + m4 + m5 + nRest - m4 + s4e ≤ 5)
    (hze_le : ze ≤ min a0i (min (r5 - a4i) (5 - (hd0 + m4 + m5 + nRest - m4 + s4e) - a5i - (a0i - (r5 - a4i))))) :
    a4i ≤ a4 ∧ a5i ≤ a5 ∧ a0i ≤ a0 ∧
    hd0 + m4 + nRest + s5e + a4i ≤ 4 ∧
    m5 + (if s4e = 1 ∧ s5e = 0 then 1 else 0) + a5i ≤ 4 ∧
    hd0 + m5 + nRest + s4e + a5i ≤ 5 ∧
    a0i ≤ (4 - (hd0 + m4 + nRest + s5e + a4i)) + min (4 - (m5 + (if s4e = 1 ∧ s5e = 0 then 1 else 0) + a5i)) (5 - (hd0 + m5 + nRest + s4e + a5i)) ∧
    ze ≤ min a0i (min (4 - (hd0 + m4 + nRest + s5e + a4i))
      (5 - (hd0 + m5 + nRest + s4e + a5i) - (a0i - (4 - (hd0 + m4 + nRest + s5e + a4i))))) := by
  have h1 : a4i ≤ a4 := ha4i ▸ Nat.min_le_left _ _
  have h2 : a4i ≤ r5 := ha4i ▸ Nat.min_le_right _ _
  have h3 : a5i ≤ a5 := ha5i ▸ Nat.min_le_left _ _
  have h4 : a5i ≤ r4o := ha5i ▸ Nat.min_le_right _ _
  have h4a : r4o ≤ 4 - (m5 + if s4e = 1 ∧ s5e = 0 then 1 else 0) := hr4o ▸ Nat.min_le_left _ _
  have h4b : r4o ≤ 5 - (hd0 + m4 + m5 + nRest - m4 + s4e) := hr4o ▸ Nat.min_le_right _ _
  have h5 : a0i ≤ a0 := ha0i ▸ Nat.min_le_left _ _
  have h6 : a0i ≤ (r5 - a4i) + (r4o - a5i) := ha0i ▸ Nat.min_le_right _ _
  have hz0 := le_trans hze_le (Nat.min_le_left _ _)
  have hz1 := le_trans (le_trans hze_le (Nat.min_le_right _ _)) (Nat.min_le_left _ _)
  have hz2 := le_trans (le_trans hze_le (Nat.min_le_right _ _)) (Nat.min_le_right _ _)
  clear hr4o ha4i ha5i ha0i hze_le
  refine ⟨h1, h3, h5, by omega, by omega, by omega, ?_, ?_⟩
  · rw [← Nat.add_min_add_left]; exact le_min (by omega) (by omega)
  · exact le_min hz0 (le_min (by omega) (by omega))
private lemma add_two_le_two_mul_sub (a b c : ℕ) : a + b + 2 * c ≤ 2 * (a + b + c) - (a + b) := by omega
private def p1ExtraEq (sm sLoc hd0 m4 m5 nRest hvs a4 a5 a0 s5e s4e k4 k5 k0 ze kl1 in45 : ℕ) : Prop :=
  phase1Extra sm sLoc hd0 m4 m5 nRest hvs a4 a5 a0 = (s5e, s4e, k4, k5, k0, ze, kl1, in45)
private def notMainProp (sm sLoc hd0 m4 m5 nRest hvs a4 a5 a0 : ℕ) : Prop :=
  ¬ phase1MainZ sm sLoc hd0 m4 m5 nRest hvs a4 a5 a0 ≤ a0
set_option maxHeartbeats 2400000 in

theorem close_H3_case2A_extra (L L3 T : Finset (Finset (Fin 13)))
    (hL3_eq : L3 = L.filter fun b => 3 ≤ b.card)
    (hL3_card : L3.card = 11)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hMcore : E19Case2ACoreObstruction L L3)
    (hW12 : 12 ≤ (L3.biUnion id).card)
    (b₁ : Finset (Fin 13)) (hb₁L : b₁ ∈ L) (hb₁L3 : b₁ ∈ L3) (hb₁4 : b₁.card = 4)
    (hT_eq : T = L3.erase b₁) (hT3 : ∀ A ∈ T, A.card = 3)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (hd4 : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 4)
    (c3 : ↑T → Fin 6)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hsz : ∀ c : Fin 6, (Finset.univ.filter fun A : ↑T => c3 A = c).card = if c.val < 4 then 2 else 1)
    (t₄ t₅ : ↑T) (ht4c : c3 t₄ = 4) (ht5c : c3 t₅ = 5)
    (s_iso : Fin 13) (hs_in_b1 : s_iso ∈ b₁) (sm sLoc : ℕ) (hsm_lt : sm < 3) (hsLoc_lt : sLoc < if sm = 1 then 3 else 1)
    (hb1_only_s : ∀ v ∈ b₁, (L3.filter fun b => v ∈ b).card ≤ 2 → v = s_iso)
    (hsm_spec : (sm = 0 → ∀ v ∈ b₁, 3 ≤ (L3.filter fun b => v ∈ b).card) ∧
      (sm = 1 → s_iso ∈ b₁ ∧ (L3.filter fun b => s_iso ∈ b).card = 2 ∧
        (sLoc = 1 → s_iso ∈ t₄.1 ∧ s_iso ∉ t₅.1) ∧
        (sLoc = 2 → s_iso ∈ t₅.1 ∧ s_iso ∉ t₄.1) ∧
        (sLoc = 0 → s_iso ∉ t₄.1 ∧ s_iso ∉ t₅.1)) ∧
      (sm = 2 → s_iso ∈ b₁ ∧ (L3.filter fun b => s_iso ∈ b).card = 1 ∧ s_iso ∉ t₄.1 ∧ s_iso ∉ t₅.1))
    (H0 H4 H5 Hrest Vstar D4 D5 D0 : Finset (Fin 13))
    (hH0 : H0 = (Finset.univ \ b₁).filter fun v => (L3.filter fun b => v ∈ b).card = 0)
    (hH4 : H4 = (t₄.1 \ b₁).filter fun v => (L3.filter fun b => v ∈ b).card = 1)
    (hH5 : H5 = (t₅.1 \ b₁).filter fun v => (L3.filter fun b => v ∈ b).card = 1)
    (hHrest : Hrest = ((Finset.univ \ b₁).filter fun v => (L3.filter fun b => v ∈ b).card = 1 ∧ v ∉ t₄.1 ∧ v ∉ t₅.1))
    (hVstar : Vstar = ((t₄.1 ∩ t₅.1) \ b₁).filter fun v => (L3.filter fun b => v ∈ b).card = 2)
    (hD4 : D4 = ((t₄.1 \ b₁) \ t₅.1).filter fun v => (L3.filter fun b => v ∈ b).card = 2)
    (hD5 : D5 = ((t₅.1 \ b₁) \ t₄.1).filter fun v => (L3.filter fun b => v ∈ b).card = 2)
    (hD0 : D0 = (Finset.univ \ b₁).filter fun v => (L3.filter fun b => v ∈ b).card = 2 ∧ v ∉ t₄.1 ∧ v ∉ t₅.1)
    (hhd0_le : H0.card < 2) (hm4_le : H4.card ≤ 2) (hm5_le : H5.card ≤ 2)
    (hnot22 : ¬ (H4.card = 2 ∧ H5.card = 2))
    (hnh_le : H0.card + H4.card + H5.card + Hrest.card < 5)
    (hord : H4.card + D4.card ≤ H5.card + D5.card)
    (hvs_le : Vstar.card < 2)
    (hlim4 : H4.card + Vstar.card + D4.card ≤
      if sLoc = 1 then 2 else 2 + min 1 (16 - (4 * H0.card + 3 * (H4.card + H5.card + Hrest.card) + 2 * (Vstar.card + D4.card + D5.card + D0.card))))
    (hlim5 : H5.card + Vstar.card + D5.card ≤
      if sLoc = 2 then 2 else 2 + min 1 (16 - (4 * H0.card + 3 * (H4.card + H5.card + Hrest.card) + 2 * (Vstar.card + D4.card + D5.card + D0.card))))
    (hout_def : 4 * H0.card + 3 * (H4.card + H5.card + Hrest.card) + 2 * (Vstar.card + D4.card + D5.card + D0.card) ≤
      ∑ v ∈ Finset.univ \ b₁, (4 - (L3.filter fun b => v ∈ b).card))
    (hmax_od : 4 * H0.card + 3 * (H4.card + H5.card + Hrest.card) + 2 * (Vstar.card + D4.card + D5.card + D0.card) ≤
      if sm = 2 then 15 else 16)
    (hnotMain : ¬ phase1MainZ sm sLoc H0.card H4.card H5.card Hrest.card Vstar.card D4.card D5.card D0.card ≤ D0.card)
    (hkeep : keepProfile sm (H4.card + H5.card) (H0.card + H4.card + H5.card + Hrest.card) = true) :
    False := by
  let d3 : Fin 13 → ℕ := fun v => (L3.filter fun b => v ∈ b).card
  let hd0 := H0.card; let m4 := H4.card; let m5 := H5.card; let nRest := Hrest.card
  let hvs := Vstar.card; let a4 := D4.card; let a5 := D5.card; let a0 := D0.card
  have hnotMainW : notMainProp sm sLoc hd0 m4 m5 nRest hvs a4 a5 a0 := hnotMain
  clear hnotMain
  let nh := hd0 + m4 + m5 + nRest
  let km := m4 + m5
  let dOut := 4 * hd0 + 3 * (m4 + m5 + nRest)
  let outDef := dOut + 2 * (hvs + a4 + a5 + a0)
  let sl := 16 - outDef
  have ha4_lt : a4 < 4 := by
    have : m4 + hvs + a4 ≤ 3 := hlim4.trans (by split_ifs <;> omega)
    omega
  have ha5_lt : a5 < 4 := by
    have : m5 + hvs + a5 ≤ 3 := hlim5.trans (by split_ifs <;> omega)
    omega
  have ha0_lt : a0 < 9 := by
    have : outDef ≤ 16 := hmax_od.trans (by split_ifs <;> omega)
    omega

  have hspec_ex : checkOneExtraSpec sm sLoc hd0 m4 m5 nRest hvs a4 a5 a0 = true := by
    have h0 := allExtraSpec_ok; unfold allExtraSpecOk at h0
    have h1 := allRange_sound 3 _ h0 sm hsm_lt
    have hsl_eq : (if Nat.beq sm 1 then 3 else 1) = if sm = 1 then 3 else 1 := by simp [Nat.beq_eq]
    rw [hsl_eq] at h1
    have h2 := allRange_sound _ _ h1 sLoc hsLoc_lt
    have h3 := allRange_sound 2 _ h2 hd0 hhd0_le
    have h4 := allRange_sound 3 _ h3 m4 (by omega)
    have h5 := allRange_sound 3 _ h4 m5 (by omega)
    have h6 := allRange_sound 5 _ h5 nRest (by omega)
    have h7 := allRange_sound 2 _ h6 hvs hvs_le
    have h8 := allRange_sound 4 _ h7 a4 ha4_lt
    have h9 := allRange_sound 4 _ h8 a5 ha5_lt
    exact allRange_sound 9 _ h9 a0 ha0_lt
  unfold checkOneExtraSpec at hspec_ex
  dsimp only at hspec_ex
  have hguard_f : ((Nat.beq m4 2 && Nat.beq m5 2) || Nat.ble 5 (hd0 + m4 + m5 + nRest) ||
      !(Nat.ble (4 * hd0 + 3 * (m4 + m5 + nRest)) (if Nat.beq sm 2 then 15 else 16)) ||
      !(Nat.ble (m4 + a4) (m5 + a5)) ||
      !(Nat.ble (4 * hd0 + 3 * (m4 + m5 + nRest) + 2 * (hvs + a4 + a5 + a0)) (if Nat.beq sm 2 then 15 else 16)) ||
      !(Nat.ble (m4 + hvs + a4) (if Nat.beq sLoc 1 then 2 else 2 + min 1 (16 - (4 * hd0 + 3 * (m4 + m5 + nRest) + 2 * (hvs + a4 + a5 + a0))))) ||
      !(Nat.ble (m5 + hvs + a5) (if Nat.beq sLoc 2 then 2 else 2 + min 1 (16 - (4 * hd0 + 3 * (m4 + m5 + nRest) + 2 * (hvs + a4 + a5 + a0))))) ||
      Nat.ble (phase1MainZ sm sLoc hd0 m4 m5 nRest hvs a4 a5 a0) a0) = false := by
    have h1 : (Nat.beq m4 2 && Nat.beq m5 2) = false := by
      cases hq : (Nat.beq m4 2 && Nat.beq m5 2); rfl; simp only [Bool.and_eq_true, Nat.beq_eq] at hq; exact absurd hq hnot22
    have h2 : Nat.ble 5 (hd0 + m4 + m5 + nRest) = false := by cases hq : Nat.ble _ _; rfl; exact absurd (Nat.ble_eq.mp hq) (by omega)
    have hmOd : (if Nat.beq sm 2 then 15 else 16) = if sm = 2 then 15 else 16 := by simp [Nat.beq_eq]
    have h3 : Nat.ble (4 * hd0 + 3 * (m4 + m5 + nRest)) (if Nat.beq sm 2 then 15 else 16) = true := by
      rw [hmOd]; exact Nat.ble_eq.mpr (by omega)
    have h4 : Nat.ble (m4 + a4) (m5 + a5) = true := Nat.ble_eq.mpr hord
    have h5 : Nat.ble (4 * hd0 + 3 * (m4 + m5 + nRest) + 2 * (hvs + a4 + a5 + a0)) (if Nat.beq sm 2 then 15 else 16) = true := by
      rw [hmOd]; exact Nat.ble_eq.mpr hmax_od
    have h6 : Nat.ble (m4 + hvs + a4) (if Nat.beq sLoc 1 then 2 else 2 + min 1 (16 - (4 * hd0 + 3 * (m4 + m5 + nRest) + 2 * (hvs + a4 + a5 + a0)))) = true := by
      simp only [Nat.ble_eq, Nat.beq_eq]; exact hlim4
    have h7 : Nat.ble (m5 + hvs + a5) (if Nat.beq sLoc 2 then 2 else 2 + min 1 (16 - (4 * hd0 + 3 * (m4 + m5 + nRest) + 2 * (hvs + a4 + a5 + a0)))) = true := by
      simp only [Nat.ble_eq, Nat.beq_eq]; exact hlim5
    have h8 : Nat.ble (phase1MainZ sm sLoc hd0 m4 m5 nRest hvs a4 a5 a0) a0 = false := by
      cases hq : Nat.ble _ _; rfl; exact absurd (Nat.ble_eq.mp hq) hnotMainW
    rw [h1, h2, h3, h4, h5, h6, h7, h8]; rfl
  rw [hguard_f] at hspec_ex; simp only [Bool.false_eq_true, ↓reduceIte] at hspec_ex
  rcases hpe0 : phase1Extra sm sLoc hd0 m4 m5 nRest hvs a4 a5 a0 with ⟨s5e, s4e, k4, k5, k0, ze, kl1, in45⟩
  rw [hpe0] at hspec_ex; dsimp only at hspec_ex
  have hpe : p1ExtraEq sm sLoc hd0 m4 m5 nRest hvs a4 a5 a0 s5e s4e k4 k5 k0 ze kl1 in45 := hpe0
  clear hpe0
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hspec_ex
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs5_le1, hs4_le1⟩, hsm_s45⟩, hrem5⟩, hrem4o⟩, hrem4t⟩, hk4_eq⟩, hk5_eq⟩, hk0_eq⟩, hk_le1⟩, hze_le⟩, hkl1_eq⟩, hin45_eq⟩, hlen6⟩ := hspec_ex
  obtain ⟨r5, hr5⟩ : ∃ x : ℕ, x = 4 - (nh - m5 + s5e) := ⟨_, rfl⟩
  obtain ⟨r4o, hr4o⟩ : ∃ x : ℕ, x = min (4 - (m5 + if s4e = 1 ∧ s5e = 0 then 1 else 0)) (5 - (nh - m4 + s4e)) := ⟨_, rfl⟩
  obtain ⟨a4i, ha4i⟩ : ∃ x : ℕ, x = min a4 r5 := ⟨_, rfl⟩
  obtain ⟨a5i, ha5i⟩ : ∃ x : ℕ, x = min a5 r4o := ⟨_, rfl⟩
  obtain ⟨a0i, ha0i⟩ : ∃ x : ℕ, x = min a0 ((r5 - a4i) + (r4o - a5i)) := ⟨_, rfl⟩
  rw [← hr5] at hk4_eq hk0_eq hze_le hkl1_eq hin45_eq
  rw [← hr4o] at hk5_eq hk0_eq hze_le hkl1_eq hin45_eq
  rw [← ha4i] at hk4_eq hk0_eq hze_le hkl1_eq hin45_eq
  rw [← ha5i] at hk5_eq hk0_eq hze_le hkl1_eq hin45_eq
  rw [← ha0i] at hk0_eq hze_le hkl1_eq
  let sf45 := if sm = 2 then s5e + s4e else 0
  let snd := if sm = 0 then 0 else if sm = 1 then (if s5e + s4e = 1 then 0 else 1) else 3 - (s5e + s4e)
  have hT_sub : T ⊆ L3 := hT_eq ▸ erase_subset b₁ L3
  have hne45 : t₄.1 ≠ t₅.1 := fun h => by
    have : t₄ = t₅ := Subtype.ext h; rw [this, ht5c] at ht4c; exact absurd ht4c (by decide)
  have hdisj7 : Pairwise fun i j : Fin 7 => Disjoint
      (match i.1 with | 0 => H0 | 1 => H4 | 2 => H5 | 3 => Hrest | 4 => D4 | 5 => D5 | _ => D0)
      (match j.1 with | 0 => H0 | 1 => H4 | 2 => H5 | 3 => Hrest | 4 => D4 | 5 => D5 | _ => D0) :=
    disjoint_seven_buckets L3 b₁ t₄.1 t₅.1 (hT_sub t₄.2) (hT_sub t₅.2) hne45
      H0 H4 H5 Hrest D4 D5 D0 hH0 hH4 hH5 hHrest hD4 hD5 hD0
  have h45_disj : Disjoint H4 H5 := hdisj7 (by decide : (1 : Fin 7) ≠ 2)
  have hs_disj7 : ∀ i : Fin 7, s_iso ∉ (match i.1 with | 0 => H0 | 1 => H4 | 2 => H5 | 3 => Hrest | 4 => D4 | 5 => D5 | _ => D0) := by
    intro i; fin_cases i <;> simp [hH0, hH4, hH5, hHrest, hD4, hD5, hD0, hs_in_b1]
  obtain ⟨ha4i_le, ha5i_le, ha0i_le, hp1_1, hp1_2, hp1_3, hp1_4, hp1_5⟩ :=
    extra_p1_bounds hd0 m4 m5 nRest a4 a5 a0 s5e s4e ze r5 r4o a4i a5i a0i hr5 hr4o ha4i ha5i ha0i hrem5 hrem4o hrem4t hze_le
  clear hr5 hr4o ha4i ha5i ha0i
  obtain ⟨A4, A5, L1, K4, K5, K0, D4i, D5i, D0b,
      hD4i_sub, hD4i_card, hK4_eq, hD5i_sub, hD5i_card, hK5_eq,
      hK0_sub, hK0_card, hD0b_sub, hD0b_card, hL1_eq, hL1_card,
      hA5_card, hA4_sdiff, hA4_card, hA5_sub, hA4_sub,
      hH0r_45, hH4_5, hH5_4, hs5_in, hs4_in, hs5_out, hs4_out,
      hL1_45, hD0b_45, hK_out⟩ :=
    build_phase1_sets H0 H4 H5 Hrest D4 D5 D0 s_iso s5e s4e a4i a5i a0i ze
      hs5_le1 hs4_le1 hdisj7 hs_disj7 ha4i_le ha5i_le ha0i_le
      hp1_1 hp1_2 hp1_3 hp1_4 hp1_5
  clear hp1_1 hp1_2 hp1_3 hp1_4 hp1_5
  have hK4_card : K4.card = k4 := by rw [hK4_eq, card_sdiff_of_subset hD4i_sub, hD4i_card]; exact hk4_eq.symm
  have hK5_card : K5.card = k5 := by rw [hK5_eq, card_sdiff_of_subset hD5i_sub, hD5i_card]; exact hk5_eq.symm
  have hK0_card' : K0.card = k0 := by rw [hK0_card]; exact hk0_eq.symm
  have hL1_card' : L1.card = kl1 := by rw [hL1_card]; exact hkl1_eq.symm
  clear hze_le hk4_eq hk5_eq hk0_eq hkl1_eq hrem5 hrem4o hrem4t

  let Sraw : Fin 4 → Finset (Fin 13) := fun c =>
    (Finset.univ.filter fun A : ↑T => c3 A = ⟨c.1, by omega⟩).biUnion (·.1)
  have hperm_ex : ∃ σ : Equiv.Perm (Fin 4),
      (Monotone fun t : Fin 4 => (L1.filter fun v => v ∈ Sraw (σ t)).card) ∧
      (kl1 = 0 → Monotone fun t : Fin 4 => (Hrest.filter fun v => v ∈ Sraw (σ t)).card) := by
    by_cases hk0 : kl1 = 0
    · obtain ⟨σ, hσ⟩ := exists_monotone_perm 4 fun c : Fin 4 => (Hrest.filter fun v => v ∈ Sraw c).card
      have hL1e : L1 = ∅ := card_eq_zero.mp (hL1_card'.trans hk0)
      exact ⟨σ, fun a b _ => by simp [hL1e], fun _ => hσ⟩
    · obtain ⟨σ, hσ⟩ := exists_monotone_perm 4 fun c : Fin 4 => (L1.filter fun v => v ∈ Sraw c).card
      exact ⟨σ, hσ, fun h => absurd h hk0⟩
  obtain ⟨σ, hσ_L1, hσ_Hr⟩ := hperm_ex
  obtain ⟨hc7, hc7_6, hc7_4, hc7_5, hc7_sz4, hS_eq, hS4_eq, hS5_eq, hS7_sz, hS_inter⟩ :=
    build_c7_perm L L3 T hL3_eq hlin b₁ hb₁L3 hT_eq hT3 c3 hc3 hsz t₄ t₅ ht4c ht5c σ
  let c7 : ↑L3 → Fin 7 := fun A =>
    if hAb : A.1 = b₁ then 6
    else
      let c := c3 ⟨A.1, hT_eq.symm ▸ mem_erase.mpr ⟨hAb, A.2⟩⟩
      if hc4 : c.1 < 4 then ⟨(σ.symm ⟨c.1, hc4⟩).1, by omega⟩
      else ⟨c.1, by omega⟩
  let S : Fin 4 → Finset (Fin 13) := fun t =>
    (Finset.univ.filter fun A : ↑L3 => c7 A = ⟨t.1, by omega⟩).biUnion (·.1)
  have hS_mono : Monotone fun t : Fin 4 => (L1.filter fun v => v ∈ S t).card := fun a b hab => by
    have h1 := hσ_L1 hab
    have heq1 : S a = Sraw (σ a) := hS_eq a
    have heq2 : S b = Sraw (σ b) := hS_eq b
    dsimp only; rw [heq1, heq2]; exact h1

  have hHrest_uniq : ∀ v ∈ Hrest, ∃ c : Fin 4, ∀ t : Fin 4, v ∈ S t ↔ t = c := fun v hv => by
    rw [hHrest] at hv; obtain ⟨hvb, hd1, hnt4, hnt5⟩ := mem_filter.mp hv
    exact unique_fin4_of_d3_1 L3 b₁ c7 hc7 hc7_6 ⟨t₄.1, hT_sub t₄.2⟩ ⟨t₅.1, hT_sub t₅.2⟩
      (fun A => (hc7_4 A).trans ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩)
      (fun A => (hc7_5 A).trans ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩)
      v hd1 (mem_sdiff.mp hvb).2 hnt4 hnt5
  let Hr (t : Fin 4) : Finset (Fin 13) := Hrest.filter fun v => v ∈ S t
  have hHr_disj : Pairwise fun t₁ t₂ : Fin 4 => Disjoint (Hr t₁) (Hr t₂) := fun t₁ t₂ hne =>
    disjoint_left.mpr fun v h1 h2 => by
      obtain ⟨c, hc⟩ := hHrest_uniq v (mem_filter.mp h1).1
      exact hne (((hc t₁).mp (mem_filter.mp h1).2).trans ((hc t₂).mp (mem_filter.mp h2).2).symm)
  have hHr_union : Hr 0 ∪ Hr 1 ∪ Hr 2 ∪ Hr 3 = Hrest := by
    ext v; simp only [Hr, mem_union, mem_filter]
    constructor
    · rintro (((h | h) | h) | h) <;> exact h.1
    · intro hv; obtain ⟨c, hc⟩ := hHrest_uniq v hv
      fin_cases c
      · exact Or.inl (Or.inl (Or.inl ⟨hv, (hc 0).mpr rfl⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨hv, (hc 1).mpr rfl⟩))
      · exact Or.inl (Or.inr ⟨hv, (hc 2).mpr rfl⟩)
      · exact Or.inr ⟨hv, (hc 3).mpr rfl⟩
  have hb_sum : (Hr 0).card + (Hr 1).card + (Hr 2).card + (Hr 3).card = nRest := by
    have hd1 : Disjoint (Hr 0) (Hr 1) := hHr_disj (by decide)
    have hd2 : Disjoint (Hr 0 ∪ Hr 1) (Hr 2) := disjoint_union_left.mpr ⟨hHr_disj (by decide), hHr_disj (by decide)⟩
    have hd3 : Disjoint (Hr 0 ∪ Hr 1 ∪ Hr 2) (Hr 3) :=
      disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hHr_disj (by decide), hHr_disj (by decide)⟩, hHr_disj (by decide)⟩
    rw [← card_union_of_disjoint hd1, ← card_union_of_disjoint hd2, ← card_union_of_disjoint hd3, hHr_union]
  have hb_mono : kl1 = 0 → (Hr 0).card ≤ (Hr 1).card ∧ (Hr 1).card ≤ (Hr 2).card ∧ (Hr 2).card ≤ (Hr 3).card := fun hk0 => by
    have hm := hσ_Hr hk0
    have heq : ∀ t : Fin 4, (Hr t).card = (Hrest.filter fun v => v ∈ Sraw (σ t)).card := fun t => by
      have hSt : S t = Sraw (σ t) := hS_eq t
      dsimp only [Hr]; rw [hSt]
    rw [heq 0, heq 1, heq 2, heq 3]
    exact ⟨hm (by decide : (0 : Fin 4) ≤ 1), hm (by decide : (1 : Fin 4) ≤ 2), hm (by decide : (2 : Fin 4) ≤ 3)⟩

  have hsfb_ex : ∃ sfb : ℕ,
      (if sm = 1 ∧ s5e + s4e = 0 ∧ sLoc = 0 then sfb < 4 else sfb = 4) ∧
      (1 ≤ snd → ∀ t : Fin 4, s_iso ∈ S t → t.1 = sfb) := by
    by_cases hcond : sm = 1 ∧ s5e + s4e = 0 ∧ sLoc = 0
    · have ⟨hsm1, hs54_0, hloc0⟩ := hcond
      have hds := (hsm_spec.2.1 hsm1).2.1
      have hnt45 := (hsm_spec.2.1 hsm1).2.2.2.2 hloc0
      have h6ge : 4 ≤ (c7 ⟨b₁, hb₁L3⟩).1 := by
        have h : c7 ⟨b₁, hb₁L3⟩ = 6 := (hc7_6 ⟨b₁, hb₁L3⟩).mpr rfl
        rw [h]; decide
      have hexcl : ∀ A : ↑L3, 4 ≤ (c7 A).1 → s_iso ∈ A.1 → A.1 = b₁ := fun A hge hvA => by
        have h7 := (c7 A).2
        rcases show (c7 A).1 = 4 ∨ (c7 A).1 = 5 ∨ (c7 A).1 = 6 by omega with h | h | h
        · exact absurd ((hc7_4 A).mp (Fin.ext h) ▸ hvA) hnt45.1
        · exact absurd ((hc7_5 A).mp (Fin.ext h) ▸ hvA) hnt45.2
        · exact (hc7_6 A).mp (Fin.ext h)
      obtain ⟨c, hc⟩ := unique_fin4_of_d3_2_one_excl L3 c7 s_iso hds b₁ hb₁L3 hs_in_b1 h6ge hexcl
      exact ⟨c.1, (by rw [if_pos hcond]; exact c.2), fun _ t ht => congrArg Fin.val ((hc t).mp ht)⟩
    · refine ⟨4, by rw [if_neg hcond], fun hsnd t ht => ?_⟩
      exfalso
      obtain ⟨A, hA, hvA⟩ := mem_biUnion.mp ht
      have hAb : A.1 ≠ b₁ := fun heq => by
        have h1 := (hc7_6 A).mpr heq; have h2 : c7 A = ⟨t.1, by omega⟩ := (mem_filter.mp hA).2
        have h3 := congrArg (Fin.val : Fin 7 → ℕ) (h2.symm.trans h1); dsimp at h3; omega
      rcases show sm = 0 ∨ sm = 1 ∨ sm = 2 by omega with hsm0 | hsm1 | hsm2
      · dsimp only [snd] at hsnd; simp [hsm0] at hsnd
      · have h54_0 : s5e + s4e = 0 := by
          have hle1 : s5e + s4e ≤ 1 := by simp [hsm1] at hsm_s45; exact hsm_s45.1.1
          dsimp only [snd] at hsnd; simp [hsm1] at hsnd; split_ifs at hsnd <;> omega
        have hloc_ne0 : sLoc ≠ 0 := fun h0 => hcond ⟨hsm1, h54_0, h0⟩
        have hloc12 : sLoc = 1 ∨ sLoc = 2 := by simp [hsm1] at hsLoc_lt; omega
        have hds := (hsm_spec.2.1 hsm1).2.1
        rcases hloc12 with h1 | h2
        · have hv4 := ((hsm_spec.2.1 hsm1).2.2.1 h1).1
          have hAt4 : A.1 ≠ t₄.1 := fun heq => by
            have h1 := (hc7_4 A).mpr heq; have h2 : c7 A = ⟨t.1, by omega⟩ := (mem_filter.mp hA).2
            have h3 := congrArg (Fin.val : Fin 7 → ℕ) (h2.symm.trans h1); dsimp at h3; omega
          have htb : t₄.1 ≠ b₁ := (mem_erase.mp (by rw [← hT_eq]; exact t₄.2)).1
          have hsub : ({b₁, t₄.1, A.1} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => s_iso ∈ b := by
            intro B hB; simp only [mem_insert, mem_singleton] at hB
            rcases hB with rfl | rfl | rfl
            · exact mem_filter.mpr ⟨hb₁L3, hs_in_b1⟩
            · exact mem_filter.mpr ⟨hT_sub t₄.2, hv4⟩
            · exact mem_filter.mpr ⟨A.2, hvA⟩
          have h3 : ({b₁, t₄.1, A.1} : Finset (Finset (Fin 13))).card = 3 := by
            rw [card_insert_of_notMem, card_pair]; exact hAt4.symm; simp [htb.symm, hAb.symm]
          have := (card_le_card hsub).trans (le_of_eq hds); omega
        · have hv5 := ((hsm_spec.2.1 hsm1).2.2.2.1 h2).1
          have hAt5 : A.1 ≠ t₅.1 := fun heq => by
            have h1 := (hc7_5 A).mpr heq; have h2 : c7 A = ⟨t.1, by omega⟩ := (mem_filter.mp hA).2
            have h3 := congrArg (Fin.val : Fin 7 → ℕ) (h2.symm.trans h1); dsimp at h3; omega
          have htb : t₅.1 ≠ b₁ := (mem_erase.mp (by rw [← hT_eq]; exact t₅.2)).1
          have hsub : ({b₁, t₅.1, A.1} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => s_iso ∈ b := by
            intro B hB; simp only [mem_insert, mem_singleton] at hB
            rcases hB with rfl | rfl | rfl
            · exact mem_filter.mpr ⟨hb₁L3, hs_in_b1⟩
            · exact mem_filter.mpr ⟨hT_sub t₅.2, hv5⟩
            · exact mem_filter.mpr ⟨A.2, hvA⟩
          have h3 : ({b₁, t₅.1, A.1} : Finset (Finset (Fin 13))).card = 3 := by
            rw [card_insert_of_notMem, card_pair]; exact hAt5.symm; simp [htb.symm, hAb.symm]
          have := (card_le_card hsub).trans (le_of_eq hds); omega
      · have hds := (hsm_spec.2.2 hsm2).2.1
        have hsub : ({b₁, A.1} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => s_iso ∈ b := by
          intro B hB; simp only [mem_insert, mem_singleton] at hB
          rcases hB with rfl | rfl
          · exact mem_filter.mpr ⟨hb₁L3, hs_in_b1⟩
          · exact mem_filter.mpr ⟨A.2, hvA⟩
        have := card_le_card hsub; rw [card_pair hAb.symm] at this; omega
  obtain ⟨sfb, hsfb_ok, hsfb_mem⟩ := hsfb_ex

  let Kov := K4 ∪ K5 ∪ K0
  have hdK45 : Disjoint K4 K5 := (hdisj7 (by decide : (4 : Fin 7) ≠ 5)).mono (hK4_eq ▸ sdiff_subset) (hK5_eq ▸ sdiff_subset)
  have hdK40 : Disjoint K4 K0 := (hdisj7 (by decide : (4 : Fin 7) ≠ 6)).mono (hK4_eq ▸ sdiff_subset) hK0_sub
  have hdK50 : Disjoint K5 K0 := (hdisj7 (by decide : (5 : Fin 7) ≠ 6)).mono (hK5_eq ▸ sdiff_subset) hK0_sub
  have hKov_card : Kov.card = k4 + k5 + k0 := by
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hdK40, hdK50⟩), card_union_of_disjoint hdK45, hK4_card, hK5_card, hK0_card']
  have hKov_rep : ∃ (lOv : List (Fin 13)) (ov1 ov2 : ℕ),
      lOv.Nodup ∧ (∀ v, v ∈ lOv ↔ v ∈ Kov) ∧
      (if k4 + k5 = 1 then ov1 < 4 ∧ ov2 = 4 else if k0 = 1 then ov1 < ov2 ∧ ov2 < 4 else ov1 = 4 ∧ ov2 = 4) ∧
      (∀ t : Fin 4, (Kov.filter fun v => v ∈ S t).card = (if ov1 = t.1 then 1 else 0) + (if ov2 = t.1 then 1 else 0)) ∧
      ((ov1 = 4 ∧ lOv = []) ∨ (ov1 < 4 ∧ ∃ v, lOv = [v] ∧ ∀ t : Fin 4, v ∈ S t ↔ t.1 = ov1 ∨ t.1 = ov2)) := by
    by_cases h45 : k4 + k5 = 1
    · have hk0_0 : k0 = 0 := by omega
      have hKov1 : Kov.card = 1 := by omega
      obtain ⟨v, hv⟩ := card_eq_one.mp hKov1
      have hvK : v ∈ K4 ∪ K5 := by
        have hm : v ∈ Kov := hv.symm ▸ mem_singleton_self v
        have hK0e : K0 = ∅ := card_eq_zero.mp (hK0_card'.trans hk0_0)
        simpa [Kov, hK0e] using hm
      have huniq : ∃ c : Fin 4, ∀ t : Fin 4, v ∈ S t ↔ t = c := by
        rcases mem_union.mp hvK with hv4 | hv5
        · have h := (mem_sdiff.mp (hK4_eq ▸ hv4)).1; rw [hD4] at h; simp at h
          have h4ge : 4 ≤ (c7 ⟨t₄.1, hT_sub t₄.2⟩).1 := by
            have h : c7 ⟨t₄.1, hT_sub t₄.2⟩ = 4 := (hc7_4 ⟨t₄.1, hT_sub t₄.2⟩).mpr rfl
            rw [h]; decide
          refine unique_fin4_of_d3_2_one_excl L3 c7 v h.2 t₄.1 (hT_sub t₄.2) h.1.1.1 h4ge fun A hge hvA => ?_
          have h7 := (c7 A).2
          rcases show (c7 A).1 = 4 ∨ (c7 A).1 = 5 ∨ (c7 A).1 = 6 by omega with hc | hc | hc
          · exact (hc7_4 A).mp (Fin.ext hc)
          · exact absurd ((hc7_5 A).mp (Fin.ext hc) ▸ hvA) h.1.2
          · exact absurd ((hc7_6 A).mp (Fin.ext hc) ▸ hvA) h.1.1.2
        · have h := (mem_sdiff.mp (hK5_eq ▸ hv5)).1; rw [hD5] at h; simp at h
          have h5ge : 4 ≤ (c7 ⟨t₅.1, hT_sub t₅.2⟩).1 := by
            have h : c7 ⟨t₅.1, hT_sub t₅.2⟩ = 5 := (hc7_5 ⟨t₅.1, hT_sub t₅.2⟩).mpr rfl
            rw [h]; decide
          refine unique_fin4_of_d3_2_one_excl L3 c7 v h.2 t₅.1 (hT_sub t₅.2) h.1.1.1 h5ge fun A hge hvA => ?_
          have h7 := (c7 A).2
          rcases show (c7 A).1 = 4 ∨ (c7 A).1 = 5 ∨ (c7 A).1 = 6 by omega with hc | hc | hc
          · exact absurd ((hc7_4 A).mp (Fin.ext hc) ▸ hvA) h.1.2
          · exact (hc7_5 A).mp (Fin.ext hc)
          · exact absurd ((hc7_6 A).mp (Fin.ext hc) ▸ hvA) h.1.1.2
      obtain ⟨c, hc⟩ := huniq
      refine ⟨[v], c.1, 4, List.nodup_singleton v, fun x => by simp [hv], by rw [if_pos h45]; exact ⟨c.2, rfl⟩,
        fun t => ?_, Or.inr ⟨c.2, v, rfl, fun t => ?_⟩⟩
      · have h4ne : (4 : ℕ) ≠ t.1 := by have := t.2; omega
        rw [hv, filter_singleton, if_neg h4ne, add_zero]
        by_cases ht : v ∈ S t
        · rw [if_pos ht, card_singleton, if_pos (congrArg Fin.val ((hc t).mp ht)).symm]
        · rw [if_neg ht, card_empty, if_neg (fun heq => ht ((hc t).mpr (Fin.ext heq.symm)))]
      · have h4ne : t.1 ≠ 4 := by have := t.2; omega
        exact (hc t).trans ⟨fun h => Or.inl (congrArg Fin.val h), fun h => by rcases h with h1 | h2; exact Fin.ext h1; exact absurd h2 h4ne⟩
    · by_cases hk0' : k0 = 1
      · have hKov1 : Kov.card = 1 := by omega
        obtain ⟨v, hv⟩ := card_eq_one.mp hKov1
        have hv0 : v ∈ D0 := by
          have hm : v ∈ Kov := hv.symm ▸ mem_singleton_self v
          have hK4e : K4 = ∅ := card_eq_zero.mp (by omega)
          have hK5e : K5 = ∅ := card_eq_zero.mp (by omega)
          have : v ∈ K0 := by simpa [Kov, hK4e, hK5e] using hm
          exact hK0_sub this
        rw [hD0] at hv0; obtain ⟨hvb, hd2, hnt4, hnt5⟩ := mem_filter.mp hv0
        obtain ⟨c1, c2, hlt12, hc⟩ := two_fin4_of_d3_2_out L3 b₁ c7 hc7 hc7_6 ⟨t₄.1, hT_sub t₄.2⟩ ⟨t₅.1, hT_sub t₅.2⟩
          (fun A => (hc7_4 A).trans ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩)
          (fun A => (hc7_5 A).trans ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩)
          v hd2 (mem_sdiff.mp hvb).2 hnt4 hnt5
        refine ⟨[v], c1.1, c2.1, List.nodup_singleton v, fun x => by simp [hv],
          by rw [if_neg h45, if_pos hk0']; exact ⟨hlt12, c2.2⟩,
          fun t => ?_, Or.inr ⟨c1.2, v, rfl, fun t => (hc t).trans ⟨fun h => by rcases h with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl, fun h => by rcases h with h1 | h2; exact Or.inl (Fin.ext h1); exact Or.inr (Fin.ext h2)⟩⟩⟩
        rw [hv, filter_singleton]
        by_cases h1 : c1.1 = t.1
        · have hne2 : c2.1 ≠ t.1 := by omega
          have hvt : v ∈ S t := (hc t).mpr (Or.inl (Fin.ext h1.symm))
          rw [if_pos hvt, card_singleton, if_pos h1, if_neg hne2]
        · by_cases h2 : c2.1 = t.1
          · have hvt : v ∈ S t := (hc t).mpr (Or.inr (Fin.ext h2.symm))
            rw [if_pos hvt, card_singleton, if_neg h1, if_pos h2]
          · have hnvt : v ∉ S t := fun hvt => by
              rcases (hc t).mp hvt with rfl | rfl; exact h1 rfl; exact h2 rfl
            rw [if_neg hnvt, card_empty, if_neg h1, if_neg h2]
      · have hKove : Kov = ∅ := card_eq_zero.mp (by omega)
        refine ⟨[], 4, 4, List.nodup_nil, fun x => by simp [hKove], (by rw [if_neg h45, if_neg hk0']; exact ⟨rfl, rfl⟩),
          fun t => by have h4 : (4 : ℕ) ≠ t.1 := (by have := t.2; omega); simp [hKove, h4], Or.inl ⟨rfl, rfl⟩⟩
  obtain ⟨lOv, ov1, ov2, hlOv_nd, hlOv_mem, hov_ok, hKov_filt, hlOv_spec⟩ := hKov_rep

  have hD4i_p : ∀ v ∈ D4i, d3 v = 2 ∧ v ∉ b₁ ∧ v ∈ t₄.1 ∧ v ∉ t₅.1 := fun v hv => by
    have h := hD4i_sub hv; rw [hD4] at h; simp only [mem_filter, mem_sdiff] at h; exact ⟨h.2, h.1.1.2, h.1.1.1, h.1.2⟩
  have hD5i_p : ∀ v ∈ D5i, d3 v = 2 ∧ v ∉ b₁ ∧ v ∈ t₅.1 ∧ v ∉ t₄.1 := fun v hv => by
    have h := hD5i_sub hv; rw [hD5] at h; simp only [mem_filter, mem_sdiff] at h; exact ⟨h.2, h.1.1.2, h.1.1.1, h.1.2⟩
  have hD0i_p : ∀ v ∈ (D0 \ K0) \ D0b, d3 v = 2 ∧ v ∉ b₁ ∧ v ∉ t₄.1 ∧ v ∉ t₅.1 := fun v hv => by
    have h := (mem_sdiff.mp (mem_sdiff.mp hv).1).1; rw [hD0] at h; simp only [mem_filter, mem_sdiff, mem_univ, true_and] at h
    exact ⟨h.2.1, h.1, h.2.2.1, h.2.2.2⟩
  have hd45i : Disjoint D4i D5i := (hdisj7 (by decide : (4 : Fin 7) ≠ 5)).mono hD4i_sub hD5i_sub
  have hd40i : Disjoint D4i ((D0 \ K0) \ D0b) :=
    (hdisj7 (by decide : (4 : Fin 7) ≠ 6)).mono hD4i_sub (sdiff_subset.trans sdiff_subset)
  have hd50i : Disjoint D5i ((D0 \ K0) \ D0b) :=
    (hdisj7 (by decide : (5 : Fin 7) ≠ 6)).mono hD5i_sub (sdiff_subset.trans sdiff_subset)
  obtain ⟨hS_d2, hL1_sum⟩ := l1_fin4_props L3 b₁ c7 hc7 hc7_6 ⟨t₄.1, hT_sub t₄.2⟩ ⟨t₅.1, hT_sub t₅.2⟩
    hc7_4 hc7_5 D4i D5i ((D0 \ K0) \ D0b) hD4i_p hD5i_p hD0i_p hd45i hd40i hd50i
  rw [← hL1_eq] at hS_d2 hL1_sum
  have hD0'_card : ((D0 \ K0) \ D0b).card = a0i - ze := by
    rw [card_sdiff_of_subset hD0b_sub, card_sdiff_of_subset hK0_sub, hK0_card, hD0b_card, Nat.sub_sub_self ha0i_le]
  have hsumS_le : ∑ t : Fin 4, (L1.filter fun v => v ∈ S t).card ≤ 2 * kl1 - in45 := by
    have hkl1_s : a4i + a5i + (a0i - ze) = kl1 := hL1_card.symm.trans hL1_card'
    rw [hL1_sum, hD4i_card, hD5i_card, hD0'_card, ← hkl1_s, hin45_eq]
    exact add_two_le_two_mul_sub a4i a5i (a0i - ze)
  obtain ⟨_, _, _, hS_out_bds⟩ := b1_out_def_bounds L L3 T hL3_eq hL3_card hlin b₁ hb₁L hb₁4 hT_eq hT3 hb3 hd4
  obtain ⟨hS_single_out, hS_set_out⟩ := hS_out_bds c7 hc7 hc7_6 hc7_sz4
  let bt : Fin 4 → ℕ := fun t => (Hr t).card + (if ov1 = t.1 then 1 else 0) + (if ov2 = t.1 then 1 else 0)
  have hsc_bt_le : ∀ t : Fin 4, (L1.filter fun v => v ∈ S t).card + bt t ≤ ((S t) \ b₁).card := fun t => by
    have h1 : (L1.filter fun v => v ∈ S t).card + bt t =
        (L1.filter fun v => v ∈ S t).card + (Hr t).card + (Kov.filter fun v => v ∈ S t).card := by
      dsimp only [bt]; rw [hKov_filt t]; ac_rfl
    rw [h1]
    have hd_L1_Hr : Disjoint (L1.filter fun v => v ∈ S t) (Hr t) := by
      refine disjoint_left.mpr fun v hv1 hv2 => ?_
      have hvr : v ∈ Hrest := (mem_filter.mp hv2).1
      have hvL : v ∈ L1 := (mem_filter.mp hv1).1
      rw [hL1_eq] at hvL; simp only [mem_union] at hvL
      rcases hvL with (h | h) | h
      · exact disjoint_left.mp (hdisj7 (by decide : (4 : Fin 7) ≠ 3)) (hD4i_sub h) hvr
      · exact disjoint_left.mp (hdisj7 (by decide : (5 : Fin 7) ≠ 3)) (hD5i_sub h) hvr
      · exact disjoint_left.mp (hdisj7 (by decide : (6 : Fin 7) ≠ 3)) ((mem_sdiff.mp (mem_sdiff.mp h).1).1) hvr
    have hd_L1_Kov : Disjoint (L1.filter fun v => v ∈ S t) (Kov.filter fun v => v ∈ S t) := by
      refine disjoint_left.mpr fun v hv1 hv2 => ?_
      have hvK : v ∈ Kov := (mem_filter.mp hv2).1
      have hvL : v ∈ L1 := (mem_filter.mp hv1).1
      obtain ⟨hno4, hno5⟩ := hK_out v hvK
      rcases hL1_45 v hvL with h4 | h5; exact hno4 h4; exact hno5 h5
    have hd_Hr_Kov : Disjoint (Hr t) (Kov.filter fun v => v ∈ S t) := by
      refine disjoint_left.mpr fun v hv1 hv2 => ?_
      have hvr : v ∈ Hrest := (mem_filter.mp hv1).1
      have hvK : v ∈ Kov := (mem_filter.mp hv2).1
      simp only [Kov, mem_union] at hvK
      rcases hvK with (h4 | h5) | h0
      · exact disjoint_left.mp (hdisj7 (by decide : (3 : Fin 7) ≠ 4)) hvr (mem_sdiff.mp (hK4_eq ▸ h4)).1
      · exact disjoint_left.mp (hdisj7 (by decide : (3 : Fin 7) ≠ 5)) hvr (mem_sdiff.mp (hK5_eq ▸ h5)).1
      · exact disjoint_left.mp (hdisj7 (by decide : (3 : Fin 7) ≠ 6)) hvr (hK0_sub h0)
    rw [← card_union_of_disjoint hd_L1_Hr, ← card_union_of_disjoint (disjoint_union_left.mpr ⟨hd_L1_Kov, hd_Hr_Kov⟩)]
    refine card_le_card fun v hv => ?_
    simp only [mem_union, mem_filter, Hr] at hv
    rcases hv with (⟨hvL, hvS⟩ | ⟨hvr, hvS⟩) | ⟨hvK, hvS⟩
    · refine mem_sdiff.mpr ⟨hvS, ?_⟩
      rw [hL1_eq] at hvL; simp only [mem_union] at hvL
      rcases hvL with (h | h) | h
      · exact (hD4i_p v h).2.1
      · exact (hD5i_p v h).2.1
      · exact (hD0i_p v h).2.1
    · rw [hHrest] at hvr; exact mem_sdiff.mpr ⟨hvS, (mem_sdiff.mp (mem_filter.mp hvr).1).2⟩
    · refine mem_sdiff.mpr ⟨hvS, ?_⟩
      simp only [Kov, mem_union] at hvK
      rcases hvK with (h4 | h5) | h0
      · have h := (mem_sdiff.mp (hK4_eq ▸ h4)).1; rw [hD4] at h; simp at h; exact h.1.1.2
      · have h := (mem_sdiff.mp (hK5_eq ▸ h5)).1; rw [hD5] at h; simp at h; exact h.1.1.2
      · have h := hK0_sub h0; rw [hD0] at h; exact (mem_sdiff.mp (mem_filter.mp h).1).2
  have hsingle : ∀ t : Fin 4, (L1.filter fun v => v ∈ S t).card + bt t ≤ 4 + min 2 sl := fun t => by
    have h1 := (hsc_bt_le t).trans (hS_single_out t)
    exact h1.trans (Nat.add_le_add_left (min_le_min_left 2 (Nat.sub_le_sub_left hout_def 16)) 4)
  have hset : ∀ I : Finset (Fin 4), ∑ t ∈ I, ((L1.filter fun v => v ∈ S t).card + bt t) ≤ 4 * I.card + sl := fun I => by
    have h1 : ∑ t ∈ I, ((L1.filter fun v => v ∈ S t).card + bt t) ≤ ∑ t ∈ I, ((S t) \ b₁).card :=
      sum_le_sum fun t _ => hsc_bt_le t
    exact (h1.trans (hS_set_out I)).trans (Nat.add_le_add_left (Nat.sub_le_sub_left hout_def 16) _)
  have hbt_sl : (bt 0 - 4) + (bt 1 - 4) + (bt 2 - 4) + (bt 3 - 4) ≤ sl := by
    let I : Finset (Fin 4) := Finset.univ.filter fun t : Fin 4 => 4 ≤ bt t
    have hsumI := hset I
    have hleI : ∑ t ∈ I, (bt t - 4) + 4 * I.card ≤ ∑ t ∈ I, ((L1.filter fun v => v ∈ S t).card + bt t) := by
      calc ∑ t ∈ I, (bt t - 4) + 4 * I.card
          = ∑ t ∈ I, ((bt t - 4) + 4) := by rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ t ∈ I, ((L1.filter fun v => v ∈ S t).card + bt t) := sum_le_sum fun t ht => by
            rw [Nat.sub_add_cancel (mem_filter.mp ht).2]; exact Nat.le_add_left _ _
    have heq4 : (bt 0 - 4) + (bt 1 - 4) + (bt 2 - 4) + (bt 3 - 4) = ∑ t ∈ I, (bt t - 4) := by
      have h4 : ∑ t : Fin 4, (bt t - 4) = (bt 0 - 4) + (bt 1 - 4) + (bt 2 - 4) + (bt 3 - 4) := by
        rw [Fin.sum_univ_four]
      rw [← h4]
      symm; refine sum_subset (subset_univ I) fun t _ ht => ?_
      have hlt : bt t < 4 := Nat.lt_of_not_le fun h => ht (mem_filter.mpr ⟨mem_univ _, h⟩)
      exact Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)
    have hfin : ∑ t ∈ I, (bt t - 4) + 4 * I.card ≤ sl + 4 * I.card := (hleI.trans hsumI).trans_eq (Nat.add_comm _ _)
    rw [← heq4] at hfin
    exact Nat.le_of_add_le_add_right hfin

  have hpe_eq : phase1Extra sm sLoc hd0 m4 m5 nRest hvs a4 a5 a0 = (s5e, s4e, k4, k5, k0, ze, kl1, in45) := hpe
  have hnRest_lt5 : nRest < 5 := Nat.lt_of_le_of_lt (Nat.le_add_left nRest (hd0 + m4 + m5)) hnh_le
  have hdOut_le : 4 * hd0 + 3 * (m4 + m5 + nRest) ≤ if sm = 2 then 15 else 16 :=
    le_trans (Nat.le_add_right _ _) hmax_od
  have hwRaw_ex := walk2AExtra_lookup sm sLoc hd0 m4 m5 nRest hvs a4 a5 a0
    (Hr 0).card (Hr 1).card (Hr 2).card (Hr 3).card sfb ov1 ov2
    hkeep hsm_lt hsLoc_lt hhd0_le (Nat.lt_succ_of_le hm4_le) (Nat.lt_succ_of_le hm5_le) hnot22
    hnRest_lt5 hnh_le hdOut_le
    hvs_le ha4_lt ha5_lt hord ha0_lt hmax_od hlim4 hlim5 hnotMainW hb_sum
    (by rw [hpe_eq]; exact hb_mono) (by rw [hpe_eq]; exact hsfb_ok) (by rw [hpe_eq]; exact hov_ok) hbt_sl
  rw [hpe_eq] at hwRaw_ex; dsimp only at hwRaw_ex
  clear hpe hpe_eq hnotMainW hlim4 hlim5
  obtain ⟨wRaw, hwRaw⟩ := hwRaw_ex

  let verts2 := mkVertsExtra hd0 km (Hr 0).card (Hr 1).card (Hr 2).card (Hr 3).card sf45 snd sfb hvs ov1 ov2
  let s2ge4 : Bool := decide (4 ≤ (L1.filter fun v => v ∈ S 2).card)
  have hw_ex : ∃ w : ℕ, vertsOk2 w verts2 = true ∧
      capOfAcc (colAcc2 0 w 0 verts2) ≤ 2 ∧ capOfAcc (colAcc2 1 w 0 verts2) ≤ 2 ∧
      capOfAcc (colAcc2 2 w 0 verts2) ≤ 2 ∧ capOfAcc (colAcc2 3 w 0 verts2) ≤ 2 ∧
      hall2A (capOfAcc (colAcc2 0 w 0 verts2)) (capOfAcc (colAcc2 1 w 0 verts2))
        (capOfAcc (colAcc2 2 w 0 verts2)) (capOfAcc (colAcc2 3 w 0 verts2))
        kl1 (bt 0) (bt 1) (bt 2) (bt 3) (2 * kl1 - in45) sl s2ge4 = true := by
    have hbt0 : (Hr 0).card + (if Nat.beq ov1 0 then 1 else 0) + (if Nat.beq ov2 0 then 1 else 0) = bt 0 := by
      dsimp only [bt]; simp only [Nat.beq_eq]; rfl
    have hbt1 : (Hr 1).card + (if Nat.beq ov1 1 then 1 else 0) + (if Nat.beq ov2 1 then 1 else 0) = bt 1 := by
      dsimp only [bt]; simp only [Nat.beq_eq]; rfl
    have hbt2 : (Hr 2).card + (if Nat.beq ov1 2 then 1 else 0) + (if Nat.beq ov2 2 then 1 else 0) = bt 2 := by
      dsimp only [bt]; simp only [Nat.beq_eq]; rfl
    have hbt3 : (Hr 3).card + (if Nat.beq ov1 3 then 1 else 0) + (if Nat.beq ov2 3 then 1 else 0) = bt 3 := by
      dsimp only [bt]; simp only [Nat.beq_eq]; rfl
    have hunpack : ∀ w chk0 chk1,
        checkOneW2 verts2 kl1 (bt 0) (bt 1) (bt 2) (bt 3) (2 * kl1 - in45) sl w chk0 chk1 = true →
        (if s2ge4 then chk1 else chk0) = true →
        vertsOk2 w verts2 = true ∧
        capOfAcc (colAcc2 0 w 0 verts2) ≤ 2 ∧ capOfAcc (colAcc2 1 w 0 verts2) ≤ 2 ∧
        capOfAcc (colAcc2 2 w 0 verts2) ≤ 2 ∧ capOfAcc (colAcc2 3 w 0 verts2) ≤ 2 ∧
        hall2A (capOfAcc (colAcc2 0 w 0 verts2)) (capOfAcc (colAcc2 1 w 0 verts2))
          (capOfAcc (colAcc2 2 w 0 verts2)) (capOfAcc (colAcc2 3 w 0 verts2))
          kl1 (bt 0) (bt 1) (bt 2) (bt 3) (2 * kl1 - in45) sl s2ge4 = true := by
      intro w chk0 chk1 hc hchk
      unfold checkOneW2 at hc; simp only [forceB_eq] at hc
      by_cases hvo : vertsOk2 w verts2 = true
      · rw [hvo] at hc; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
        by_cases hc0 : Nat.ble 3 (capOfAcc (colAcc2 0 w 0 verts2)) = true
        · rw [hc0] at hc; simp at hc
        · rw [Bool.eq_false_iff.mpr hc0] at hc; simp only [Bool.false_eq_true, ↓reduceIte] at hc
          by_cases hc1 : Nat.ble 3 (capOfAcc (colAcc2 1 w 0 verts2)) = true
          · rw [hc1] at hc; simp at hc
          · rw [Bool.eq_false_iff.mpr hc1] at hc; simp only [Bool.false_eq_true, ↓reduceIte] at hc
            by_cases hc2 : Nat.ble 3 (capOfAcc (colAcc2 2 w 0 verts2)) = true
            · rw [hc2] at hc; simp at hc
            · rw [Bool.eq_false_iff.mpr hc2] at hc; simp only [Bool.false_eq_true, ↓reduceIte] at hc
              by_cases hc3 : Nat.ble 3 (capOfAcc (colAcc2 3 w 0 verts2)) = true
              · rw [hc3] at hc; simp at hc
              · rw [Bool.eq_false_iff.mpr hc3] at hc; simp only [Bool.false_eq_true, ↓reduceIte] at hc
                simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hc
                have hle2 : ∀ x, Nat.ble 3 x ≠ true → x ≤ 2 := fun x hx => by
                  by_contra hgt; exact hx (Nat.ble_eq.mpr (by omega))
                refine ⟨hvo, hle2 _ hc0, hle2 _ hc1, hle2 _ hc2, hle2 _ hc3, ?_⟩
                cases hs : s2ge4
                · rw [hs] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
                  rcases hc.1 with hcf | hh; rw [hchk] at hcf; cases hcf; exact hh
                · rw [hs] at hchk; simp only [↓reduceIte] at hchk
                  rcases hc.2 with hcf | hh; rw [hchk] at hcf; cases hcf; exact hh
      · rw [Bool.eq_false_iff.mpr hvo] at hc; simp at hc
    unfold checkExtraProf at hwRaw; dsimp only at hwRaw
    rw [hbt0, hbt1, hbt2, hbt3] at hwRaw
    change (if Nat.ble 16777216 wRaw then
        forceB (Nat.mod wRaw 16777216) fun w0 =>
        forceB (Nat.div wRaw 16777216) fun w1 =>
        checkOneW2 verts2 kl1 (bt 0) (bt 1) (bt 2) (bt 3) (2 * kl1 - in45) sl w0 true false &&
        checkOneW2 verts2 kl1 (bt 0) (bt 1) (bt 2) (bt 3) (2 * kl1 - in45) sl w1 false true
      else checkOneW2 verts2 kl1 (bt 0) (bt 1) (bt 2) (bt 3) (2 * kl1 - in45) sl wRaw true true) = true at hwRaw
    split_ifs at hwRaw with hbig
    · simp only [forceB_eq, Bool.and_eq_true] at hwRaw
      by_cases hs : s2ge4 = false
      · exact ⟨Nat.mod wRaw 16777216, hunpack _ true false hwRaw.1 (by rw [hs]; rfl)⟩
      · have hs' : s2ge4 = true := Bool.eq_true_of_not_eq_false hs
        exact ⟨Nat.div wRaw 16777216, hunpack _ false true hwRaw.2 (by rw [hs']; rfl)⟩
    · by_cases hs : s2ge4 = false
      · exact ⟨wRaw, hunpack _ true true hwRaw (by rw [hs]; rfl)⟩
      · have hs' : s2ge4 = true := Bool.eq_true_of_not_eq_false hs
        exact ⟨wRaw, hunpack _ true true hwRaw (by rw [hs']; rfl)⟩
  obtain ⟨w, hvo2, hc0_le, hc1_le, hc2_le, hc3_le, hhall⟩ := hw_ex
  let cap : Fin 4 → ℕ := fun t => capOfAcc (colAcc2 t.1 w 0 verts2)
  obtain ⟨fL1, hfL1_free, hfL1_cap⟩ := hall2A_sound L1 S bt cap kl1 (2 * kl1 - in45) sl
    hL1_card' hS_mono (fun x y hxy => (card_le_card fun v hv => mem_inter.mpr (mem_filter.mp hv).2).trans (hS_inter x y hxy))
    hS_d2 hsumS_le hsingle hset hhall

  let lH0 := H0.toList
  let lKm := (H4 ∪ H5).toList
  let lB0 := (Hr 0).toList; let lB1 := (Hr 1).toList; let lB2 := (Hr 2).toList; let lB3 := (Hr 3).toList
  let lS : List (Fin 13) := if 1 ≤ snd then [s_iso] else []
  let lVs := Vstar.toList
  let vsList : List (Fin 13) := lH0 ++ lKm ++ lB0 ++ lB1 ++ lB2 ++ lB3 ++ lS ++ lVs ++ lOv
  have hlKm_len : lKm.length = km := by rw [Finset.length_toList, card_union_of_disjoint h45_disj]
  have hverts2_eq : verts2 =
      lH0.map (fun _ => (2, 4, 4, 4)) ++ lKm.map (fun _ => (1, 3, 4, 4)) ++
      lB0.map (fun _ => (2, 2, 0, 4)) ++ lB1.map (fun _ => (2, 2, 1, 4)) ++
      lB2.map (fun _ => (2, 2, 2, 4)) ++ lB3.map (fun _ => (2, 2, 3, 4)) ++
      lS.map (fun _ => (sf45, snd, sfb, 4)) ++ lVs.map (fun _ => (0, 2, 4, 4)) ++
      lOv.map (fun _ => (0, 2, ov1, ov2)) := by
    have hlS_eq : lS.map (fun _ => (sf45, snd, sfb, 4)) = if Nat.ble 1 snd then [(sf45, snd, sfb, 4)] else [] := by
      dsimp only [lS]; simp only [Nat.ble_eq]; split_ifs <;> rfl
    have hlOv_eq : lOv.map (fun _ => (0, 2, ov1, ov2)) = if Nat.ble 4 ov1 then [] else [(0, 2, ov1, ov2)] := by
      rcases hlOv_spec with ⟨rfl, rfl⟩ | ⟨hlt, v, rfl, _⟩
      · rfl
      · have hnb : Nat.ble 4 ov1 = false := by cases hq : Nat.ble 4 ov1; rfl; exact absurd (Nat.ble_eq.mp hq) (by omega)
        rw [hnb]; rfl
    dsimp only [verts2, mkVertsExtra]
    rw [hlS_eq, hlOv_eq, map_const_eq_repV2', map_const_eq_repV2', map_const_eq_repV2', map_const_eq_repV2',
      map_const_eq_repV2', map_const_eq_repV2', map_const_eq_repV2']
    simp only [lH0, lB0, lB1, lB2, lB3, lVs, Finset.length_toList, hlKm_len, hd0, hvs, List.append_assoc]
  have hlen_eq : vsList.length = verts2.length := by
    rw [hverts2_eq]; dsimp only [vsList]; simp only [List.length_append, List.length_map]

  have hdisj_vs_7 : ∀ i : Fin 7, Disjoint Vstar
      (match i.1 with | 0 => H0 | 1 => H4 | 2 => H5 | 3 => Hrest | 4 => D4 | 5 => D5 | _ => D0) :=
    disjoint_vstar_seven L3 b₁ t₄.1 t₅.1 H0 H4 H5 Hrest Vstar D4 D5 D0
      hH0 hH4 hH5 hHrest hVstar hD4 hD5 hD0
  have hvs_nd : vsList.Nodup := by
    have hnd_S : lS.Nodup := by dsimp only [lS]; split_ifs <;> simp
    have hnd1 : (lH0 ++ lKm).Nodup := list_nodup_append' (Finset.nodup_toList _) (Finset.nodup_toList _) fun x hx hy => by
      have h1 := Finset.mem_toList.mp hx; have h2 := Finset.mem_toList.mp hy
      rcases mem_union.mp h2 with h4 | h5
      · exact disjoint_left.mp (hdisj7 (by decide : (0 : Fin 7) ≠ 1)) h1 h4
      · exact disjoint_left.mp (hdisj7 (by decide : (0 : Fin 7) ≠ 2)) h1 h5
    have hnot_Hr : ∀ x ∈ lH0 ++ lKm, x ∉ Hrest := fun x hx hxr => by
      dsimp only [lH0, lKm] at hx
      simp only [List.mem_append, Finset.mem_toList] at hx
      rcases hx with h0 | h45
      · exact disjoint_left.mp (hdisj7 (by decide : (0 : Fin 7) ≠ 3)) h0 hxr
      · rcases mem_union.mp h45 with h4 | h5
        · exact disjoint_left.mp (hdisj7 (by decide : (1 : Fin 7) ≠ 3)) h4 hxr
        · exact disjoint_left.mp (hdisj7 (by decide : (2 : Fin 7) ≠ 3)) h5 hxr
    have hnd2 : (lH0 ++ lKm ++ lB0).Nodup := list_nodup_append' hnd1 (Finset.nodup_toList _) fun x hx hy =>
      hnot_Hr x hx (mem_filter.mp (Finset.mem_toList.mp hy)).1
    have hnd3 : (lH0 ++ lKm ++ lB0 ++ lB1).Nodup := list_nodup_append' hnd2 (Finset.nodup_toList _) fun x hx hy => by
      rw [List.mem_append] at hx
      rcases hx with h12 | h0
      · exact hnot_Hr x h12 (mem_filter.mp (Finset.mem_toList.mp hy)).1
      · exact disjoint_left.mp (hHr_disj (by decide : (0 : Fin 4) ≠ 1)) (Finset.mem_toList.mp h0) (Finset.mem_toList.mp hy)
    have hnd4 : (lH0 ++ lKm ++ lB0 ++ lB1 ++ lB2).Nodup := list_nodup_append' hnd3 (Finset.nodup_toList _) fun x hx hy => by
      rw [List.mem_append, List.mem_append] at hx
      rcases hx with (h12 | h0) | h1
      · exact hnot_Hr x h12 (mem_filter.mp (Finset.mem_toList.mp hy)).1
      · exact disjoint_left.mp (hHr_disj (by decide : (0 : Fin 4) ≠ 2)) (Finset.mem_toList.mp h0) (Finset.mem_toList.mp hy)
      · exact disjoint_left.mp (hHr_disj (by decide : (1 : Fin 4) ≠ 2)) (Finset.mem_toList.mp h1) (Finset.mem_toList.mp hy)
    have hnd5 : (lH0 ++ lKm ++ lB0 ++ lB1 ++ lB2 ++ lB3).Nodup := list_nodup_append' hnd4 (Finset.nodup_toList _) fun x hx hy => by
      rw [List.mem_append, List.mem_append, List.mem_append] at hx
      rcases hx with ((h12 | h0) | h1) | h2
      · exact hnot_Hr x h12 (mem_filter.mp (Finset.mem_toList.mp hy)).1
      · exact disjoint_left.mp (hHr_disj (by decide : (0 : Fin 4) ≠ 3)) (Finset.mem_toList.mp h0) (Finset.mem_toList.mp hy)
      · exact disjoint_left.mp (hHr_disj (by decide : (1 : Fin 4) ≠ 3)) (Finset.mem_toList.mp h1) (Finset.mem_toList.mp hy)
      · exact disjoint_left.mp (hHr_disj (by decide : (2 : Fin 4) ≠ 3)) (Finset.mem_toList.mp h2) (Finset.mem_toList.mp hy)
    have hpre5_out : ∀ x ∈ lH0 ++ lKm ++ lB0 ++ lB1 ++ lB2 ++ lB3, x ∈ H0 ∨ x ∈ H4 ∨ x ∈ H5 ∨ x ∈ Hrest := fun x hx => by
      dsimp only [lH0, lKm, lB0, lB1, lB2, lB3] at hx
      simp only [List.mem_append, Finset.mem_toList] at hx
      rcases hx with ((((h0 | h45) | b0) | b1) | b2) | b3
      · exact Or.inl h0
      · rcases mem_union.mp h45 with h4 | h5; exact Or.inr (Or.inl h4); exact Or.inr (Or.inr (Or.inl h5))
      · exact Or.inr (Or.inr (Or.inr (mem_filter.mp b0).1))
      · exact Or.inr (Or.inr (Or.inr (mem_filter.mp b1).1))
      · exact Or.inr (Or.inr (Or.inr (mem_filter.mp b2).1))
      · exact Or.inr (Or.inr (Or.inr (mem_filter.mp b3).1))
    have hnd6 : (lH0 ++ lKm ++ lB0 ++ lB1 ++ lB2 ++ lB3 ++ lS).Nodup := list_nodup_append' hnd5 hnd_S fun x hx hy => by
      have hxs : x = s_iso := by dsimp only [lS] at hy; split_ifs at hy; exact List.mem_singleton.mp hy; cases hy
      rw [hxs] at hx
      rcases hpre5_out s_iso hx with h0 | h4 | h5 | hr
      · exact hs_disj7 0 h0
      · exact hs_disj7 1 h4
      · exact hs_disj7 2 h5
      · exact hs_disj7 3 hr
    have hnd7 : (lH0 ++ lKm ++ lB0 ++ lB1 ++ lB2 ++ lB3 ++ lS ++ lVs).Nodup := list_nodup_append' hnd6 (Finset.nodup_toList _) fun x hx hy => by
      have hv : x ∈ Vstar := Finset.mem_toList.mp hy
      rw [List.mem_append] at hx
      rcases hx with hpre | hxs
      · rcases hpre5_out x hpre with h0 | h4 | h5 | hr
        · exact disjoint_left.mp (hdisj_vs_7 0) hv h0
        · exact disjoint_left.mp (hdisj_vs_7 1) hv h4
        · exact disjoint_left.mp (hdisj_vs_7 2) hv h5
        · exact disjoint_left.mp (hdisj_vs_7 3) hv hr
      · have hxeq : x = s_iso := by dsimp only [lS] at hxs; split_ifs at hxs; exact List.mem_singleton.mp hxs; cases hxs
        rw [hxeq, hVstar] at hv; exact (mem_sdiff.mp (mem_filter.mp hv).1).2 hs_in_b1
    exact list_nodup_append' hnd7 hlOv_nd fun x hx hy => by
      have hxk : x ∈ D4 ∨ x ∈ D5 ∨ x ∈ D0 := by
        have hm := (hlOv_mem x).mp hy; simp only [Kov, mem_union] at hm
        rcases hm with (h4 | h5) | h0
        · exact Or.inl (mem_sdiff.mp (hK4_eq ▸ h4)).1
        · exact Or.inr (Or.inl (mem_sdiff.mp (hK5_eq ▸ h5)).1)
        · exact Or.inr (Or.inr (hK0_sub h0))
      rw [List.mem_append, List.mem_append] at hx
      rcases hx with (hpre | hxs) | hvsx
      · rcases hpre5_out x hpre with h0 | h4 | h5 | hr <;> rcases hxk with d4 | d5 | d0
        · exact disjoint_left.mp (hdisj7 (by decide : (0 : Fin 7) ≠ 4)) h0 d4
        · exact disjoint_left.mp (hdisj7 (by decide : (0 : Fin 7) ≠ 5)) h0 d5
        · exact disjoint_left.mp (hdisj7 (by decide : (0 : Fin 7) ≠ 6)) h0 d0
        · exact disjoint_left.mp (hdisj7 (by decide : (1 : Fin 7) ≠ 4)) h4 d4
        · exact disjoint_left.mp (hdisj7 (by decide : (1 : Fin 7) ≠ 5)) h4 d5
        · exact disjoint_left.mp (hdisj7 (by decide : (1 : Fin 7) ≠ 6)) h4 d0
        · exact disjoint_left.mp (hdisj7 (by decide : (2 : Fin 7) ≠ 4)) h5 d4
        · exact disjoint_left.mp (hdisj7 (by decide : (2 : Fin 7) ≠ 5)) h5 d5
        · exact disjoint_left.mp (hdisj7 (by decide : (2 : Fin 7) ≠ 6)) h5 d0
        · exact disjoint_left.mp (hdisj7 (by decide : (3 : Fin 7) ≠ 4)) hr d4
        · exact disjoint_left.mp (hdisj7 (by decide : (3 : Fin 7) ≠ 5)) hr d5
        · exact disjoint_left.mp (hdisj7 (by decide : (3 : Fin 7) ≠ 6)) hr d0
      · have hxeq : x = s_iso := by dsimp only [lS] at hxs; split_ifs at hxs; exact List.mem_singleton.mp hxs; cases hxs
        rcases hxk with d4 | d5 | d0
        · exact hs_disj7 4 (hxeq ▸ d4)
        · exact hs_disj7 5 (hxeq ▸ d5)
        · exact hs_disj7 6 (hxeq ▸ d0)
      · have hv := Finset.mem_toList.mp hvsx
        rcases hxk with d4 | d5 | d0
        · exact disjoint_left.mp (hdisj_vs_7 4) hv d4
        · exact disjoint_left.mp (hdisj_vs_7 5) hv d5
        · exact disjoint_left.mp (hdisj_vs_7 6) hv d0
  let vs : Fin vsList.length → Fin 13 := fun i => vsList.get i
  have hvs_inj : Function.Injective vs := List.nodup_iff_injective_get.mp hvs_nd
  let spec : Fin vsList.length → ℕ × ℕ × ℕ × ℕ := fun i => verts2.get ⟨i.1, hlen_eq ▸ i.2⟩
  have hspec_cases : ∀ i : Fin vsList.length,
      (vs i ∈ H0 ∧ spec i = (2, 4, 4, 4)) ∨
      (vs i ∈ H4 ∪ H5 ∧ spec i = (1, 3, 4, 4)) ∨
      (vs i ∈ Hr 0 ∧ spec i = (2, 2, 0, 4)) ∨
      (vs i ∈ Hr 1 ∧ spec i = (2, 2, 1, 4)) ∨
      (vs i ∈ Hr 2 ∧ spec i = (2, 2, 2, 4)) ∨
      (vs i ∈ Hr 3 ∧ spec i = (2, 2, 3, 4)) ∨
      (1 ≤ snd ∧ vs i = s_iso ∧ spec i = (sf45, snd, sfb, 4)) ∨
      (vs i ∈ Vstar ∧ spec i = (0, 2, 4, 4)) ∨
      (vs i ∈ Kov ∧ spec i = (0, 2, ov1, ov2)) := by
    intro i
    have hm := get_zip_mem' vsList verts2 hlen_eq i
    change (vs i, spec i) ∈ vsList.zip verts2 at hm
    rw [hverts2_eq] at hm; dsimp only [vsList] at hm
    simp only [List.append_assoc] at hm
    repeat rw [zip_append_eq' _ _ _ _ (by simp only [List.length_map])] at hm
    simp only [List.mem_append] at hm
    rcases hm with h0 | hkm | hb0 | hb1 | hb2 | hb3 | hs | hvs' | hov
    · obtain ⟨h1, h2⟩ := mem_zip_map_const' h0; exact Or.inl ⟨Finset.mem_toList.mp h1, h2⟩
    · obtain ⟨h1, h2⟩ := mem_zip_map_const' hkm; exact Or.inr (Or.inl ⟨Finset.mem_toList.mp h1, h2⟩)
    · obtain ⟨h1, h2⟩ := mem_zip_map_const' hb0; exact Or.inr (Or.inr (Or.inl ⟨Finset.mem_toList.mp h1, h2⟩))
    · obtain ⟨h1, h2⟩ := mem_zip_map_const' hb1; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Finset.mem_toList.mp h1, h2⟩)))
    · obtain ⟨h1, h2⟩ := mem_zip_map_const' hb2; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Finset.mem_toList.mp h1, h2⟩))))
    · obtain ⟨h1, h2⟩ := mem_zip_map_const' hb3; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Finset.mem_toList.mp h1, h2⟩)))))
    · obtain ⟨h1, h2⟩ := mem_zip_map_const' hs
      dsimp only [lS] at h1; split_ifs at h1 with hsnd1
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hsnd1, List.mem_singleton.mp h1, h2⟩))))))
      · cases h1
    · obtain ⟨h1, h2⟩ := mem_zip_map_const' hvs'; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Finset.mem_toList.mp h1, h2⟩)))))))
    · obtain ⟨h1, h2⟩ := mem_zip_map_const' hov
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(hlOv_mem _).mp h1, h2⟩)))))))
  let f45 : Fin vsList.length → ℕ := fun i => (spec i).1
  let assign : Fin vsList.length → ℕ := fun i => (w / 16 ^ i.1) % 16
  have hof_eq : List.ofFn spec = verts2 := by
    refine List.ext_get (by simp [hlen_eq]) fun i h1 h2 => ?_
    simp [spec, List.getElem_ofFn]
  obtain ⟨hpop_eq, hfb1_ok, hfb2_ok⟩ := vertsOk2_sound spec w (hof_eq.symm ▸ hvo2)
  have hvsLen6 : vsList.length ≤ 6 := by
    have hl : vsList.length = nh + (if 1 ≤ snd then 1 else 0) + hvs + (k4 + k5 + k0) := by
      have hlOv : lOv.length = k4 + k5 + k0 := by
        rw [← hKov_card]; rw [← List.toFinset_card_of_nodup hlOv_nd]
        congr 1; ext x; simp [hlOv_mem]
      dsimp only [vsList, lH0, lB0, lB1, lB2, lB3, lS, lVs, nh, hd0, hvs]
      simp only [List.length_append, Finset.length_toList, hlKm_len, hlOv]
      have hkm_eq : km = m4 + m5 := rfl
      have hlS_len : (if 1 ≤ snd then [s_iso] else []).length = if 1 ≤ snd then 1 else 0 := by split_ifs <;> rfl
      rw [hlS_len]; omega
    have h6 : nh + (if 1 ≤ snd then 1 else 0) + hvs + (k4 + k5 + k0) ≤ 6 := hlen6
    omega
  have hcap_stair : ∀ t : Fin 4,
      (Finset.univ.filter fun i : Fin vsList.length => bitOn (assign i) t.1 = true ∧ 1 + f45 i + futcnt 4 t.1 (assign i) = 0).card = 0 ∧
      (Finset.univ.filter fun i : Fin vsList.length => bitOn (assign i) t.1 = true ∧ 1 + f45 i + futcnt 4 t.1 (assign i) ≤ 1).card ≤ 1 ∧
      ∀ b : ℕ, 2 ≤ b →
        (Finset.univ.filter fun i : Fin vsList.length => bitOn (assign i) t.1 = true ∧ 1 + f45 i + futcnt 4 t.1 (assign i) ≤ b).card + cap t ≤ b := by
    intro t
    let vf : Fin vsList.length → ℕ × ℕ × ℕ := fun i => ((spec i).1, (spec i).2.1, (spec i).2.2.1)
    have hvf_eq : List.ofFn vf = verts2.map (fun (a, b, c, _) => (a, b, c)) := by
      rw [← hof_eq, List.map_ofFn]; rfl
    have hcap_eq_t : cap t = capOfAcc (colAcc t.1 w 0 (List.ofFn vf)) := by
      dsimp only [cap]; rw [hvf_eq, colAcc2_eq_colAcc]
    have hct : capOfAcc (colAcc t.1 w 0 (List.ofFn vf)) ≤ 2 := by
      rw [← hcap_eq_t]; fin_cases t; exact hc0_le; exact hc1_le; exact hc2_le; exact hc3_le
    have hsc := capOfAcc_colAcc_sound hvsLen6 t.1 t.2 vf w hct
    rw [← hcap_eq_t] at hsc
    exact hsc

  have hA4_fr : ∀ v ∈ A4, v ∉ (Finset.univ.filter fun A : ↑L3 => c7 A = 4).biUnion (·.1) := fun v hv => by
    rw [hS4_eq]; have hm := hA4_sub hv; simp only [mem_union] at hm
    rcases hm with (((((h | h) | h) | h) | h) | h)
    · rw [hH0] at h; intro hv4
      have hpos : 0 < (L3.filter fun b => v ∈ b).card := card_pos.mpr ⟨t₄.1, mem_filter.mpr ⟨hT_sub t₄.2, hv4⟩⟩
      have := (mem_filter.mp h).2; omega
    · rw [hH5] at h; intro hv4
      have hv5 := (mem_sdiff.mp (mem_filter.mp h).1).1; have hd1 := (mem_filter.mp h).2
      have hsub : ({t₄.1, t₅.1} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b := by
        intro b hb; simp only [mem_insert, mem_singleton] at hb
        rcases hb with rfl | rfl
        · exact mem_filter.mpr ⟨hT_sub t₄.2, hv4⟩
        · exact mem_filter.mpr ⟨hT_sub t₅.2, hv5⟩
      have := card_le_card hsub; rw [card_pair hne45] at this; omega
    · rw [hHrest] at h; exact (mem_filter.mp h).2.2.1
    · split_ifs at h with hs4'
      · have hv' := mem_singleton.mp h; rw [hv']
        rcases show sm = 0 ∨ sm = 1 ∨ sm = 2 by omega with hsm0 | hsm1 | hsm2
        · simp [hsm0] at hsm_s45; omega
        · simp [hsm1] at hsm_s45
          have hloc_ne1 : sLoc ≠ 1 := fun h1 => by
            rcases hsm_s45.1.2 with hcf | h0
            · rw [h1] at hcf; exact absurd hcf (by decide)
            · omega
          rcases show sLoc = 0 ∨ sLoc = 2 by simp [hsm1] at hsLoc_lt; omega with h0 | h2
          · exact ((hsm_spec.2.1 hsm1).2.2.2.2 h0).1
          · exact ((hsm_spec.2.1 hsm1).2.2.2.1 h2).2
        · exact (hsm_spec.2.2 hsm2).2.2.1
      · exact absurd h (notMem_empty _)
    · exact (hD5i_p v h).2.2.2
    · have h0 := (mem_sdiff.mp h).1; rw [hD0] at h0; exact (mem_filter.mp h0).2.2.1
  have hA5_fr : ∀ v ∈ A5, v ∉ (Finset.univ.filter fun A : ↑L3 => c7 A = 5).biUnion (·.1) := fun v hv => by
    rw [hS5_eq]; have hm := hA5_sub hv; simp only [mem_union] at hm
    rcases hm with (((((h | h) | h) | h) | h) | h)
    · rw [hH0] at h; intro hv5
      have hpos : 0 < (L3.filter fun b => v ∈ b).card := card_pos.mpr ⟨t₅.1, mem_filter.mpr ⟨hT_sub t₅.2, hv5⟩⟩
      have := (mem_filter.mp h).2; omega
    · rw [hH4] at h; intro hv5
      have hv4 := (mem_sdiff.mp (mem_filter.mp h).1).1; have hd1 := (mem_filter.mp h).2
      have hsub : ({t₄.1, t₅.1} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b := by
        intro b hb; simp only [mem_insert, mem_singleton] at hb
        rcases hb with rfl | rfl
        · exact mem_filter.mpr ⟨hT_sub t₄.2, hv4⟩
        · exact mem_filter.mpr ⟨hT_sub t₅.2, hv5⟩
      have := card_le_card hsub; rw [card_pair hne45] at this; omega
    · rw [hHrest] at h; exact (mem_filter.mp h).2.2.2
    · split_ifs at h with hs5'
      · have hv' := mem_singleton.mp h; rw [hv']
        rcases show sm = 0 ∨ sm = 1 ∨ sm = 2 by omega with hsm0 | hsm1 | hsm2
        · simp [hsm0] at hsm_s45; omega
        · simp [hsm1] at hsm_s45
          have hloc_ne2 : sLoc ≠ 2 := fun h2 => by
            rcases hsm_s45.2 with hcf | h0
            · rw [h2] at hcf; exact absurd hcf (by decide)
            · omega
          rcases show sLoc = 0 ∨ sLoc = 1 by simp [hsm1] at hsLoc_lt; omega with h0 | h1
          · exact ((hsm_spec.2.1 hsm1).2.2.2.2 h0).2
          · exact ((hsm_spec.2.1 hsm1).2.2.1 h1).2
        · exact (hsm_spec.2.2 hsm2).2.2.2
      · exact absurd h (notMem_empty _)
    · exact (hD4i_p v h).2.2.2
    · have h0 := (mem_sdiff.mp h).1; rw [hD0] at h0; exact (mem_filter.mp h0).2.2.2

  refine phase2_close_case2A L L3 hL3_eq hsize hlin hcov hMcore b₁ hb₁L hb₁4 hb3
    c7 hc7 (fun A h => (hc7_6 A).mp h) hS7_sz s_iso hb1_only_s
    A4 A5 hA4_fr hA5_fr hA5_card hA4_sdiff hA4_card
    vs hvs_inj f45 ?_ assign ?_ cap hcap_stair L1 ?_ hL1_45 fL1 hfL1_free hfL1_cap ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- hf45_le:
    intro i; dsimp only [f45]
    rcases hspec_cases i with ⟨h, hs⟩ | ⟨h, hs⟩ | ⟨h, hs⟩ | ⟨h, hs⟩ | ⟨h, hs⟩ | ⟨h, hs⟩ | ⟨_, hvs_eq, hs⟩ | ⟨_, hs⟩ | ⟨_, hs⟩
    · rw [hs]; obtain ⟨h4, h5⟩ := hH0r_45 (vs i) (mem_union_left _ h); simp [h4, h5]
    · rw [hs]; rcases mem_union.mp h with h4 | h5
      · obtain ⟨h5in, _⟩ := hH4_5 (vs i) h4; simp [h5in]
      · obtain ⟨h4in, _⟩ := hH5_4 (vs i) h5; simp [h4in]
    · rw [hs]; obtain ⟨h4, h5⟩ := hH0r_45 (vs i) (mem_union_right _ (mem_filter.mp h).1); simp [h4, h5]
    · rw [hs]; obtain ⟨h4, h5⟩ := hH0r_45 (vs i) (mem_union_right _ (mem_filter.mp h).1); simp [h4, h5]
    · rw [hs]; obtain ⟨h4, h5⟩ := hH0r_45 (vs i) (mem_union_right _ (mem_filter.mp h).1); simp [h4, h5]
    · rw [hs]; obtain ⟨h4, h5⟩ := hH0r_45 (vs i) (mem_union_right _ (mem_filter.mp h).1); simp [h4, h5]
    · rw [hs, hvs_eq]; dsimp only [sf45]
      by_cases hsm2 : sm = 2
      · rw [if_pos hsm2]
        have h4c : s4e ≤ if s_iso ∈ A4 then 1 else 0 := by
          by_cases h : s4e = 1
          · rw [h, if_pos (hs4_in h)]
          · omega
        have h5c : s5e ≤ if s_iso ∈ A5 then 1 else 0 := by
          by_cases h : s5e = 1
          · rw [h, if_pos (hs5_in h)]
          · omega
        omega
      · rw [if_neg hsm2]; exact Nat.zero_le _
    · rw [hs]; exact Nat.zero_le _
    · rw [hs]; exact Nat.zero_le _
  · -- hassign_free:
    intro i t hbit hvS
    change vs i ∈ S t at hvS
    rcases hspec_cases i with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, hs⟩ | ⟨h, hs⟩ | ⟨h, hs⟩ | ⟨h, hs⟩ | ⟨hsnd1, hvs_eq, hs⟩ | ⟨h, _⟩ | ⟨h, hs⟩
    · rw [hH0] at h
      obtain ⟨A, _, hvA⟩ := mem_biUnion.mp hvS
      have hpos : 0 < (L3.filter fun b => vs i ∈ b).card := card_pos.mpr ⟨A.1, mem_filter.mpr ⟨A.2, hvA⟩⟩
      have := (mem_filter.mp h).2; omega
    · obtain ⟨A, hA, hvA⟩ := mem_biUnion.mp hvS
      have hAt4 : A.1 ≠ t₄.1 := fun heq => by
        have h1 : c7 A = 4 := (hc7_4 A).mpr heq; have h2 : c7 A = ⟨t.1, by omega⟩ := (mem_filter.mp hA).2
        have h3 := congrArg (Fin.val : Fin 7 → ℕ) (h2.symm.trans h1); dsimp at h3; omega
      have hAt5 : A.1 ≠ t₅.1 := fun heq => by
        have h1 : c7 A = 5 := (hc7_5 A).mpr heq; have h2 : c7 A = ⟨t.1, by omega⟩ := (mem_filter.mp hA).2
        have h3 := congrArg (Fin.val : Fin 7 → ℕ) (h2.symm.trans h1); dsimp at h3; omega
      rcases mem_union.mp h with h4 | h5
      · rw [hH4] at h4; have hd1 := (mem_filter.mp h4).2; have hvt4 := (mem_sdiff.mp (mem_filter.mp h4).1).1
        have hsub : ({t₄.1, A.1} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => vs i ∈ b := by
          intro b hb; simp only [mem_insert, mem_singleton] at hb
          rcases hb with rfl | rfl; exact mem_filter.mpr ⟨hT_sub t₄.2, hvt4⟩; exact mem_filter.mpr ⟨A.2, hvA⟩
        have := card_le_card hsub; rw [card_pair hAt4.symm] at this; omega
      · rw [hH5] at h5; have hd1 := (mem_filter.mp h5).2; have hvt5 := (mem_sdiff.mp (mem_filter.mp h5).1).1
        have hsub : ({t₅.1, A.1} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => vs i ∈ b := by
          intro b hb; simp only [mem_insert, mem_singleton] at hb
          rcases hb with rfl | rfl; exact mem_filter.mpr ⟨hT_sub t₅.2, hvt5⟩; exact mem_filter.mpr ⟨A.2, hvA⟩
        have := card_le_card hsub; rw [card_pair hAt5.symm] at this; omega
    · obtain ⟨c, hc⟩ := hHrest_uniq (vs i) (mem_filter.mp h).1
      have ht0 : t = 0 := ((hc t).mp hvS).trans ((hc 0).mp (mem_filter.mp h).2).symm
      have hfb := hfb1_ok i (by rw [hs]; decide); rw [hs] at hfb; rw [ht0] at hbit
      change bitOn ((w / 16 ^ i.1) % 16) 0 = true at hbit; rw [hbit] at hfb; cases hfb
    · obtain ⟨c, hc⟩ := hHrest_uniq (vs i) (mem_filter.mp h).1
      have ht1 : t = 1 := ((hc t).mp hvS).trans ((hc 1).mp (mem_filter.mp h).2).symm
      have hfb := hfb1_ok i (by rw [hs]; decide); rw [hs] at hfb; rw [ht1] at hbit
      change bitOn ((w / 16 ^ i.1) % 16) 1 = true at hbit; rw [hbit] at hfb; cases hfb
    · obtain ⟨c, hc⟩ := hHrest_uniq (vs i) (mem_filter.mp h).1
      have ht2 : t = 2 := ((hc t).mp hvS).trans ((hc 2).mp (mem_filter.mp h).2).symm
      have hfb := hfb1_ok i (by rw [hs]; decide); rw [hs] at hfb; rw [ht2] at hbit
      change bitOn ((w / 16 ^ i.1) % 16) 2 = true at hbit; rw [hbit] at hfb; cases hfb
    · obtain ⟨c, hc⟩ := hHrest_uniq (vs i) (mem_filter.mp h).1
      have ht3 : t = 3 := ((hc t).mp hvS).trans ((hc 3).mp (mem_filter.mp h).2).symm
      have hfb := hfb1_ok i (by rw [hs]; decide); rw [hs] at hfb; rw [ht3] at hbit
      change bitOn ((w / 16 ^ i.1) % 16) 3 = true at hbit; rw [hbit] at hfb; cases hfb
    · rw [hvs_eq] at hvS
      have hteq : t.1 = sfb := hsfb_mem hsnd1 t hvS
      have hfb := hfb1_ok i (by rw [hs]; dsimp only; omega)
      rw [hs] at hfb; dsimp only at hfb; rw [← hteq] at hfb
      change bitOn ((w / 16 ^ i.1) % 16) t.1 = true at hbit; rw [hbit] at hfb; cases hfb
    · rw [hVstar] at h; obtain ⟨hm, hd2⟩ := mem_filter.mp h
      obtain ⟨hv45, _⟩ := mem_sdiff.mp hm; obtain ⟨hv4, hv5⟩ := mem_inter.mp hv45
      obtain ⟨A, hA, hvA⟩ := mem_biUnion.mp hvS
      have hAt4 : A.1 ≠ t₄.1 := fun heq => by
        have h1 : c7 A = 4 := (hc7_4 A).mpr heq; have h2 : c7 A = ⟨t.1, by omega⟩ := (mem_filter.mp hA).2
        have h3 := congrArg (Fin.val : Fin 7 → ℕ) (h2.symm.trans h1); dsimp at h3; omega
      have hAt5 : A.1 ≠ t₅.1 := fun heq => by
        have h1 : c7 A = 5 := (hc7_5 A).mpr heq; have h2 : c7 A = ⟨t.1, by omega⟩ := (mem_filter.mp hA).2
        have h3 := congrArg (Fin.val : Fin 7 → ℕ) (h2.symm.trans h1); dsimp at h3; omega
      have hsub : ({t₄.1, t₅.1, A.1} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => vs i ∈ b := by
        intro b hb; simp only [mem_insert, mem_singleton] at hb
        rcases hb with rfl | rfl | rfl
        · exact mem_filter.mpr ⟨hT_sub t₄.2, hv4⟩
        · exact mem_filter.mpr ⟨hT_sub t₅.2, hv5⟩
        · exact mem_filter.mpr ⟨A.2, hvA⟩
      have h3 : ({t₄.1, t₅.1, A.1} : Finset (Finset (Fin 13))).card = 3 := by
        rw [card_insert_of_notMem, card_pair]; exact hAt5.symm; simp [hne45, hAt4.symm]
      have := (card_le_card hsub).trans (le_of_eq hd2); omega
    · rcases hlOv_spec with ⟨rfl, hln⟩ | ⟨hlt1, v0, hln, hv0⟩
      · have hemp : Kov = ∅ := by ext x; rw [← hlOv_mem, hln]; simp
        rw [hemp] at h; exact absurd h (notMem_empty _)
      · have hveq : vs i = v0 := by have := (hlOv_mem (vs i)).mpr h; rw [hln] at this; exact List.mem_singleton.mp this
        rw [hveq] at hvS
        rcases (hv0 t).mp hvS with ht1 | ht2
        · have hfb := hfb1_ok i (by rw [hs]; exact hlt1); rw [hs] at hfb; dsimp only at hfb; rw [← ht1] at hfb
          change bitOn ((w / 16 ^ i.1) % 16) t.1 = true at hbit; rw [hbit] at hfb; cases hfb
        · have hfb := hfb2_ok i (by rw [hs]; dsimp only; omega); rw [hs] at hfb; dsimp only at hfb; rw [← ht2] at hfb
          change bitOn ((w / 16 ^ i.1) % 16) t.1 = true at hbit; rw [hbit] at hfb; cases hfb
  · -- hL1_disj:
    intro i hvL
    rw [hL1_eq] at hvL
    have hv_d450 : vs i ∈ D4i ∨ vs i ∈ D5i ∨ vs i ∈ D0 := by
      simp only [mem_union] at hvL
      rcases hvL with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (mem_sdiff.mp (mem_sdiff.mp h).1).1)
    rcases hspec_cases i with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hvs_eq, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · rcases hv_d450 with h4 | h5 | h0
      · exact disjoint_left.mp (hdisj7 (by decide : (0 : Fin 7) ≠ 4)) h (hD4i_sub h4)
      · exact disjoint_left.mp (hdisj7 (by decide : (0 : Fin 7) ≠ 5)) h (hD5i_sub h5)
      · exact disjoint_left.mp (hdisj7 (by decide : (0 : Fin 7) ≠ 6)) h h0
    · rcases mem_union.mp h with h1 | h2 <;> rcases hv_d450 with h4 | h5 | h0
      · exact disjoint_left.mp (hdisj7 (by decide : (1 : Fin 7) ≠ 4)) h1 (hD4i_sub h4)
      · exact disjoint_left.mp (hdisj7 (by decide : (1 : Fin 7) ≠ 5)) h1 (hD5i_sub h5)
      · exact disjoint_left.mp (hdisj7 (by decide : (1 : Fin 7) ≠ 6)) h1 h0
      · exact disjoint_left.mp (hdisj7 (by decide : (2 : Fin 7) ≠ 4)) h2 (hD4i_sub h4)
      · exact disjoint_left.mp (hdisj7 (by decide : (2 : Fin 7) ≠ 5)) h2 (hD5i_sub h5)
      · exact disjoint_left.mp (hdisj7 (by decide : (2 : Fin 7) ≠ 6)) h2 h0
    · have hr := (mem_filter.mp h).1; rcases hv_d450 with h4 | h5 | h0
      · exact disjoint_left.mp (hdisj7 (by decide : (3 : Fin 7) ≠ 4)) hr (hD4i_sub h4)
      · exact disjoint_left.mp (hdisj7 (by decide : (3 : Fin 7) ≠ 5)) hr (hD5i_sub h5)
      · exact disjoint_left.mp (hdisj7 (by decide : (3 : Fin 7) ≠ 6)) hr h0
    · have hr := (mem_filter.mp h).1; rcases hv_d450 with h4 | h5 | h0
      · exact disjoint_left.mp (hdisj7 (by decide : (3 : Fin 7) ≠ 4)) hr (hD4i_sub h4)
      · exact disjoint_left.mp (hdisj7 (by decide : (3 : Fin 7) ≠ 5)) hr (hD5i_sub h5)
      · exact disjoint_left.mp (hdisj7 (by decide : (3 : Fin 7) ≠ 6)) hr h0
    · have hr := (mem_filter.mp h).1; rcases hv_d450 with h4 | h5 | h0
      · exact disjoint_left.mp (hdisj7 (by decide : (3 : Fin 7) ≠ 4)) hr (hD4i_sub h4)
      · exact disjoint_left.mp (hdisj7 (by decide : (3 : Fin 7) ≠ 5)) hr (hD5i_sub h5)
      · exact disjoint_left.mp (hdisj7 (by decide : (3 : Fin 7) ≠ 6)) hr h0
    · have hr := (mem_filter.mp h).1; rcases hv_d450 with h4 | h5 | h0
      · exact disjoint_left.mp (hdisj7 (by decide : (3 : Fin 7) ≠ 4)) hr (hD4i_sub h4)
      · exact disjoint_left.mp (hdisj7 (by decide : (3 : Fin 7) ≠ 5)) hr (hD5i_sub h5)
      · exact disjoint_left.mp (hdisj7 (by decide : (3 : Fin 7) ≠ 6)) hr h0
    · rw [hvs_eq] at hv_d450; rcases hv_d450 with h4 | h5 | h0
      · exact hs_disj7 4 (hD4i_sub h4)
      · exact hs_disj7 5 (hD5i_sub h5)
      · exact hs_disj7 6 h0
    · rcases hv_d450 with h4 | h5 | h0
      · exact disjoint_left.mp (hdisj_vs_7 4) h (hD4i_sub h4)
      · exact disjoint_left.mp (hdisj_vs_7 5) h (hD5i_sub h5)
      · exact disjoint_left.mp (hdisj_vs_7 6) h h0
    · obtain ⟨hno4, hno5⟩ := hK_out (vs i) h
      rcases hL1_45 (vs i) (hL1_eq.symm ▸ hvL) with h4 | h5; exact hno4 h4; exact hno5 h5
  · -- hneed_cov:
    intro v; dsimp only
    have hv_in_vs : ∀ (x : Fin 13), x ∈ vsList → ∃ i : Fin vsList.length, vs i = x := fun x hx => by
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp hx; exact ⟨i, hi⟩
    by_cases hvb : v ∈ b₁
    · by_cases hd2v : d3 v ≤ 2
      · have hvs' : v = s_iso := hb1_only_s v hvb hd2v
        rw [hvs'] at hvb hd2v ⊢
        rcases show sm = 0 ∨ sm = 1 ∨ sm = 2 by omega with hsm0 | hsm1 | hsm2
        · have := hsm_spec.1 hsm0 s_iso hvb; dsimp only [d3] at hd2v; omega
        · have hds := (hsm_spec.2.1 hsm1).2.1
          change (12 - 2 * d3 s_iso - if s_iso ∈ b₁ then 1 else 0) - (if s_iso ≠ s_iso ∧ s_iso ∈ b₁ then 5 else 6) ≤ _
          dsimp only [d3]; simp only [hds, hvb, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
          by_cases h54 : s5e + s4e = 1
          · rcases show s5e = 1 ∨ s4e = 1 by omega with h5 | h4
            · have h5in := hs5_in h5; simp only [h5in, ↓reduceIte]; omega
            · have h4in := hs4_in h4; simp only [h4in, ↓reduceIte]; omega
          · have hsnd1 : 1 ≤ snd := by dsimp only [snd]; simp [hsm1, h54]
            have hex := hv_in_vs s_iso (by dsimp only [vsList, lS]; simp [hsnd1])
            rw [dif_pos hex]
            have hpop : popcnt 4 (assign hex.choose) = (spec hex.choose).2.1 := hpop_eq hex.choose
            have hnd_s : (spec hex.choose).2.1 = snd := by
              rcases hspec_cases hex.choose with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, hs⟩ | ⟨h, _⟩ | ⟨h, _⟩
              · exact absurd (hex.choose_spec ▸ h) (hs_disj7 0)
              · rcases mem_union.mp (hex.choose_spec ▸ h) with h4 | h5
                · exact absurd h4 (hs_disj7 1)
                · exact absurd h5 (hs_disj7 2)
              · exact absurd (mem_filter.mp (hex.choose_spec ▸ h)).1 (hs_disj7 3)
              · exact absurd (mem_filter.mp (hex.choose_spec ▸ h)).1 (hs_disj7 3)
              · exact absurd (mem_filter.mp (hex.choose_spec ▸ h)).1 (hs_disj7 3)
              · exact absurd (mem_filter.mp (hex.choose_spec ▸ h)).1 (hs_disj7 3)
              · rw [hs]
              · rw [hex.choose_spec, hVstar] at h; exact absurd hvb (mem_sdiff.mp (mem_filter.mp h).1).2
              · rw [hex.choose_spec] at h; simp only [Kov, mem_union] at h
                rcases h with (h4 | h5) | h0
                · exact absurd (mem_sdiff.mp (hK4_eq ▸ h4)).1 (hs_disj7 4)
                · exact absurd (mem_sdiff.mp (hK5_eq ▸ h5)).1 (hs_disj7 5)
                · exact absurd (hK0_sub h0) (hs_disj7 6)
            omega
        · have hds := (hsm_spec.2.2 hsm2).2.1
          have hsnd1 : 1 ≤ snd := by dsimp only [snd]; simp [hsm2]; omega
          have hex := hv_in_vs s_iso (by dsimp only [vsList, lS]; simp [hsnd1])
          rw [dif_pos hex]
          have hpop : popcnt 4 (assign hex.choose) = (spec hex.choose).2.1 := hpop_eq hex.choose
          have hnd_s : (spec hex.choose).2.1 = 3 - (s5e + s4e) := by
            rcases hspec_cases hex.choose with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, hs⟩ | ⟨h, _⟩ | ⟨h, _⟩
            · exact absurd (hex.choose_spec ▸ h) (hs_disj7 0)
            · rcases mem_union.mp (hex.choose_spec ▸ h) with h4 | h5
              · exact absurd h4 (hs_disj7 1)
              · exact absurd h5 (hs_disj7 2)
            · exact absurd (mem_filter.mp (hex.choose_spec ▸ h)).1 (hs_disj7 3)
            · exact absurd (mem_filter.mp (hex.choose_spec ▸ h)).1 (hs_disj7 3)
            · exact absurd (mem_filter.mp (hex.choose_spec ▸ h)).1 (hs_disj7 3)
            · exact absurd (mem_filter.mp (hex.choose_spec ▸ h)).1 (hs_disj7 3)
            · rw [hs]; dsimp only [snd]; simp [hsm2]
            · rw [hex.choose_spec, hVstar] at h; exact absurd hvb (mem_sdiff.mp (mem_filter.mp h).1).2
            · rw [hex.choose_spec] at h; simp only [Kov, mem_union] at h
              rcases h with (h4 | h5) | h0
              · exact absurd (mem_sdiff.mp (hK4_eq ▸ h4)).1 (hs_disj7 4)
              · exact absurd (mem_sdiff.mp (hK5_eq ▸ h5)).1 (hs_disj7 5)
              · exact absurd (hK0_sub h0) (hs_disj7 6)
          have h4c : s4e ≤ if s_iso ∈ A4 then 1 else 0 := by
            by_cases h : s4e = 1
            · rw [h, if_pos (hs4_in h)]
            · omega
          have h5c : s5e ≤ if s_iso ∈ A5 then 1 else 0 := by
            by_cases h : s5e = 1
            · rw [h, if_pos (hs5_in h)]
            · omega
          change (12 - 2 * d3 s_iso - if s_iso ∈ b₁ then 1 else 0) - (if s_iso ≠ s_iso ∧ s_iso ∈ b₁ then 5 else 6) ≤ _
          dsimp only [d3]; simp only [hds, hvb, ne_eq, not_true_eq_false, false_and, ↓reduceIte]; omega
      · change (12 - 2 * d3 v - if v ∈ b₁ then 1 else 0) - _ ≤ _; simp only [hvb, ↓reduceIte]; split_ifs <;> omega
    · by_cases hd0v : d3 v = 0
      · have hv0 : v ∈ H0 := by rw [hH0]; exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hvb⟩, hd0v⟩
        have hex := hv_in_vs v (by dsimp only [vsList, lH0]; simp [hv0])
        rw [dif_pos hex]
        have hpop : popcnt 4 (assign hex.choose) = (spec hex.choose).2.1 := hpop_eq hex.choose
        have hnd4 : (spec hex.choose).2.1 = 4 := by
          rcases hspec_cases hex.choose with ⟨_, hs⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hvs_eq, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · rw [hs]
          · rcases mem_union.mp (hex.choose_spec ▸ h) with h4 | h5
            · exact absurd h4 (disjoint_left.mp (hdisj7 (by decide : (0 : Fin 7) ≠ 1)) hv0)
            · exact absurd h5 (disjoint_left.mp (hdisj7 (by decide : (0 : Fin 7) ≠ 2)) hv0)
          · exact absurd (mem_filter.mp (hex.choose_spec ▸ h)).1 (disjoint_left.mp (hdisj7 (by decide : (0 : Fin 7) ≠ 3)) hv0)
          · exact absurd (mem_filter.mp (hex.choose_spec ▸ h)).1 (disjoint_left.mp (hdisj7 (by decide : (0 : Fin 7) ≠ 3)) hv0)
          · exact absurd (mem_filter.mp (hex.choose_spec ▸ h)).1 (disjoint_left.mp (hdisj7 (by decide : (0 : Fin 7) ≠ 3)) hv0)
          · exact absurd (mem_filter.mp (hex.choose_spec ▸ h)).1 (disjoint_left.mp (hdisj7 (by decide : (0 : Fin 7) ≠ 3)) hv0)
          · rw [← hex.choose_spec, hvs_eq] at hv0; exact absurd hv0 (hs_disj7 0)
          · rw [hex.choose_spec] at h; exact absurd hv0 (disjoint_left.mp (hdisj_vs_7 0) h)
          · rw [hex.choose_spec] at h; simp only [Kov, mem_union] at h
            rcases h with (h4 | h5) | h0
            · exact absurd (mem_sdiff.mp (hK4_eq ▸ h4)).1 (disjoint_left.mp (hdisj7 (by decide : (0 : Fin 7) ≠ 4)) hv0)
            · exact absurd (mem_sdiff.mp (hK5_eq ▸ h5)).1 (disjoint_left.mp (hdisj7 (by decide : (0 : Fin 7) ≠ 5)) hv0)
            · exact absurd (hK0_sub h0) (disjoint_left.mp (hdisj7 (by decide : (0 : Fin 7) ≠ 6)) hv0)
        obtain ⟨h4in, h5in⟩ := hH0r_45 v (mem_union_left _ hv0)
        change (12 - 2 * d3 v - if v ∈ b₁ then 1 else 0) - (if v ≠ s_iso ∧ v ∈ b₁ then 5 else 6) ≤ _
        simp only [hd0v, hvb, and_false, hpop, hnd4, h4in, h5in, ↓reduceIte]; omega
      · by_cases hd1v : d3 v = 1
        · by_cases ht4v : v ∈ t₄.1
          · have hv4 : v ∈ H4 := by rw [hH4]; exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨ht4v, hvb⟩, hd1v⟩
            have hex := hv_in_vs v (by dsimp only [vsList, lKm]; simp [hv4])
            rw [dif_pos hex]; have hpop : popcnt 4 (assign hex.choose) = (spec hex.choose).2.1 := hpop_eq hex.choose
            have hnd3 : (spec hex.choose).2.1 = 3 := by
              rcases hspec_cases hex.choose with ⟨h, _⟩ | ⟨_, hs⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hvs_eq, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
              · exact absurd (hex.choose_spec ▸ h) (disjoint_left.mp (hdisj7 (by decide : (1 : Fin 7) ≠ 0)) hv4)
              · rw [hs]
              · exact absurd (mem_filter.mp (hex.choose_spec ▸ h)).1 (disjoint_left.mp (hdisj7 (by decide : (1 : Fin 7) ≠ 3)) hv4)
              · exact absurd (mem_filter.mp (hex.choose_spec ▸ h)).1 (disjoint_left.mp (hdisj7 (by decide : (1 : Fin 7) ≠ 3)) hv4)
              · exact absurd (mem_filter.mp (hex.choose_spec ▸ h)).1 (disjoint_left.mp (hdisj7 (by decide : (1 : Fin 7) ≠ 3)) hv4)
              · exact absurd (mem_filter.mp (hex.choose_spec ▸ h)).1 (disjoint_left.mp (hdisj7 (by decide : (1 : Fin 7) ≠ 3)) hv4)
              · rw [← hex.choose_spec, hvs_eq] at hv4; exact absurd hv4 (hs_disj7 1)
              · rw [hex.choose_spec] at h; exact absurd hv4 (disjoint_left.mp (hdisj_vs_7 1) h)
              · rw [hex.choose_spec] at h; simp only [Kov, mem_union] at h
                rcases h with (h4 | h5) | h0
                · exact absurd (mem_sdiff.mp (hK4_eq ▸ h4)).1 (disjoint_left.mp (hdisj7 (by decide : (1 : Fin 7) ≠ 4)) hv4)
                · exact absurd (mem_sdiff.mp (hK5_eq ▸ h5)).1 (disjoint_left.mp (hdisj7 (by decide : (1 : Fin 7) ≠ 5)) hv4)
                · exact absurd (hK0_sub h0) (disjoint_left.mp (hdisj7 (by decide : (1 : Fin 7) ≠ 6)) hv4)
            obtain ⟨h5in, _⟩ := hH4_5 v hv4
            change (12 - 2 * d3 v - if v ∈ b₁ then 1 else 0) - (if v ≠ s_iso ∧ v ∈ b₁ then 5 else 6) ≤ _
            simp only [hd1v, hvb, and_false, hpop, hnd3, h5in, ↓reduceIte]; omega
          · by_cases ht5v : v ∈ t₅.1
            · have hv5 : v ∈ H5 := by rw [hH5]; exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨ht5v, hvb⟩, hd1v⟩
              have hex := hv_in_vs v (by dsimp only [vsList, lKm]; simp [hv5])
              rw [dif_pos hex]; have hpop : popcnt 4 (assign hex.choose) = (spec hex.choose).2.1 := hpop_eq hex.choose
              have hnd3 : (spec hex.choose).2.1 = 3 := by
                rcases hspec_cases hex.choose with ⟨h, _⟩ | ⟨_, hs⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hvs_eq, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
                · exact absurd (hex.choose_spec ▸ h) (disjoint_left.mp (hdisj7 (by decide : (2 : Fin 7) ≠ 0)) hv5)
                · rw [hs]
                · exact absurd (mem_filter.mp (hex.choose_spec ▸ h)).1 (disjoint_left.mp (hdisj7 (by decide : (2 : Fin 7) ≠ 3)) hv5)
                · exact absurd (mem_filter.mp (hex.choose_spec ▸ h)).1 (disjoint_left.mp (hdisj7 (by decide : (2 : Fin 7) ≠ 3)) hv5)
                · exact absurd (mem_filter.mp (hex.choose_spec ▸ h)).1 (disjoint_left.mp (hdisj7 (by decide : (2 : Fin 7) ≠ 3)) hv5)
                · exact absurd (mem_filter.mp (hex.choose_spec ▸ h)).1 (disjoint_left.mp (hdisj7 (by decide : (2 : Fin 7) ≠ 3)) hv5)
                · rw [← hex.choose_spec, hvs_eq] at hv5; exact absurd hv5 (hs_disj7 2)
                · rw [hex.choose_spec] at h; exact absurd hv5 (disjoint_left.mp (hdisj_vs_7 2) h)
                · rw [hex.choose_spec] at h; simp only [Kov, mem_union] at h
                  rcases h with (h4 | h5) | h0
                  · exact absurd (mem_sdiff.mp (hK4_eq ▸ h4)).1 (disjoint_left.mp (hdisj7 (by decide : (2 : Fin 7) ≠ 4)) hv5)
                  · exact absurd (mem_sdiff.mp (hK5_eq ▸ h5)).1 (disjoint_left.mp (hdisj7 (by decide : (2 : Fin 7) ≠ 5)) hv5)
                  · exact absurd (hK0_sub h0) (disjoint_left.mp (hdisj7 (by decide : (2 : Fin 7) ≠ 6)) hv5)
              obtain ⟨h4in, _⟩ := hH5_4 v hv5
              change (12 - 2 * d3 v - if v ∈ b₁ then 1 else 0) - (if v ≠ s_iso ∧ v ∈ b₁ then 5 else 6) ≤ _
              simp only [hd1v, hvb, and_false, hpop, hnd3, h4in, ↓reduceIte]; omega
            · have hvr : v ∈ Hrest := by rw [hHrest]; exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hvb⟩, hd1v, ht4v, ht5v⟩
              have hvr_u : v ∈ Hr 0 ∨ v ∈ Hr 1 ∨ v ∈ Hr 2 ∨ v ∈ Hr 3 := by
                have : v ∈ Hr 0 ∪ Hr 1 ∪ Hr 2 ∪ Hr 3 := hHr_union.symm ▸ hvr
                simpa only [mem_union, or_assoc] using this
              have hex := hv_in_vs v (by
                dsimp only [vsList, lB0, lB1, lB2, lB3]
                rcases hvr_u with h | h | h | h <;>
                  simp only [List.mem_append, Finset.mem_toList, h, true_or, or_true])
              rw [dif_pos hex]; have hpop : popcnt 4 (assign hex.choose) = (spec hex.choose).2.1 := hpop_eq hex.choose
              have hnd2 : (spec hex.choose).2.1 = 2 := by
                rcases hspec_cases hex.choose with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hs⟩ | ⟨_, hs⟩ | ⟨_, hs⟩ | ⟨_, hs⟩ | ⟨_, hvs_eq, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
                · exact absurd (hex.choose_spec ▸ h) (disjoint_left.mp (hdisj7 (by decide : (3 : Fin 7) ≠ 0)) hvr)
                · rcases mem_union.mp (hex.choose_spec ▸ h) with h4 | h5
                  · exact absurd h4 (disjoint_left.mp (hdisj7 (by decide : (3 : Fin 7) ≠ 1)) hvr)
                  · exact absurd h5 (disjoint_left.mp (hdisj7 (by decide : (3 : Fin 7) ≠ 2)) hvr)
                · rw [hs]
                · rw [hs]
                · rw [hs]
                · rw [hs]
                · rw [← hex.choose_spec, hvs_eq] at hvr; exact absurd hvr (hs_disj7 3)
                · rw [hex.choose_spec] at h; exact absurd hvr (disjoint_left.mp (hdisj_vs_7 3) h)
                · rw [hex.choose_spec] at h; simp only [Kov, mem_union] at h
                  rcases h with (h4 | h5) | h0
                  · exact absurd (mem_sdiff.mp (hK4_eq ▸ h4)).1 (disjoint_left.mp (hdisj7 (by decide : (3 : Fin 7) ≠ 4)) hvr)
                  · exact absurd (mem_sdiff.mp (hK5_eq ▸ h5)).1 (disjoint_left.mp (hdisj7 (by decide : (3 : Fin 7) ≠ 5)) hvr)
                  · exact absurd (hK0_sub h0) (disjoint_left.mp (hdisj7 (by decide : (3 : Fin 7) ≠ 6)) hvr)
              obtain ⟨h4in, h5in⟩ := hH0r_45 v (mem_union_right _ hvr)
              change (12 - 2 * d3 v - if v ∈ b₁ then 1 else 0) - (if v ≠ s_iso ∧ v ∈ b₁ then 5 else 6) ≤ _
              simp only [hd1v, hvb, and_false, hpop, hnd2, h4in, h5in, ↓reduceIte]; omega
        · by_cases hd2v : d3 v = 2
          · change (12 - 2 * d3 v - if v ∈ b₁ then 1 else 0) - (if v ≠ s_iso ∧ v ∈ b₁ then 5 else 6) ≤ _
            simp only [hd2v, hvb, and_false, ↓reduceIte]
            by_cases hex : ∃ i : Fin vsList.length, vs i = v
            · rw [dif_pos hex]; have hpop : popcnt 4 (assign hex.choose) = (spec hex.choose).2.1 := hpop_eq hex.choose
              have hnd2 : 2 ≤ (spec hex.choose).2.1 := by
                dsimp only [d3] at hd2v
                rcases hspec_cases hex.choose with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hvs_eq, _⟩ | ⟨_, hs⟩ | ⟨_, hs⟩
                · rw [hex.choose_spec, hH0] at h; have := (mem_filter.mp h).2; omega
                · rcases mem_union.mp (hex.choose_spec ▸ h) with h4 | h5
                  · rw [hH4] at h4; have := (mem_filter.mp h4).2; omega
                  · rw [hH5] at h5; have := (mem_filter.mp h5).2; omega
                · rw [hex.choose_spec] at h; have := (mem_filter.mp h).1; rw [hHrest] at this; have := (mem_filter.mp this).2.1; omega
                · rw [hex.choose_spec] at h; have := (mem_filter.mp h).1; rw [hHrest] at this; have := (mem_filter.mp this).2.1; omega
                · rw [hex.choose_spec] at h; have := (mem_filter.mp h).1; rw [hHrest] at this; have := (mem_filter.mp this).2.1; omega
                · rw [hex.choose_spec] at h; have := (mem_filter.mp h).1; rw [hHrest] at this; have := (mem_filter.mp this).2.1; omega
                · rw [← hex.choose_spec, hvs_eq] at hvb; exact absurd hs_in_b1 hvb
                · rw [hs]
                · rw [hs]
              omega
            · rw [dif_neg hex]
              by_cases hvL : v ∈ L1
              · rw [if_pos hvL]; rcases hL1_45 v hvL with h4 | h5
                · simp only [h4, ↓reduceIte]; omega
                · simp only [h5, ↓reduceIte]; omega
              · have hvD0b : v ∈ D0b := by
                  by_cases ht4v : v ∈ t₄.1
                  · by_cases ht5v : v ∈ t₅.1
                    · have : v ∈ Vstar := by rw [hVstar]; exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_inter.mpr ⟨ht4v, ht5v⟩, hvb⟩, hd2v⟩
                      exact absurd (hv_in_vs v (by dsimp only [vsList, lVs]; simp [this])) hex
                    · have hvD4 : v ∈ D4 := by rw [hD4]; exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ht4v, hvb⟩, ht5v⟩, hd2v⟩
                      by_cases h4i : v ∈ D4i
                      · exact absurd (by rw [hL1_eq]; simp [h4i]) hvL
                      · have hvK : v ∈ Kov := mem_union_left _ (mem_union_left _ (by rw [hK4_eq]; exact mem_sdiff.mpr ⟨hvD4, h4i⟩))
                        exact absurd (hv_in_vs v (by dsimp only [vsList]; simp [(hlOv_mem v).mpr hvK])) hex
                  · by_cases ht5v : v ∈ t₅.1
                    · have hvD5 : v ∈ D5 := by rw [hD5]; exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ht5v, hvb⟩, ht4v⟩, hd2v⟩
                      by_cases h5i : v ∈ D5i
                      · exact absurd (by rw [hL1_eq]; simp [h5i]) hvL
                      · have hvK : v ∈ Kov := mem_union_left _ (mem_union_right _ (by rw [hK5_eq]; exact mem_sdiff.mpr ⟨hvD5, h5i⟩))
                        exact absurd (hv_in_vs v (by dsimp only [vsList]; simp [(hlOv_mem v).mpr hvK])) hex
                    · have hvD0 : v ∈ D0 := by rw [hD0]; exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hvb⟩, hd2v, ht4v, ht5v⟩
                      by_cases h0k : v ∈ K0
                      · have hvK : v ∈ Kov := mem_union_right _ h0k
                        exact absurd (hv_in_vs v (by dsimp only [vsList]; simp [(hlOv_mem v).mpr hvK])) hex
                      · by_contra hnb
                        have : v ∈ L1 := by rw [hL1_eq]; simp [hvD0, h0k, hnb]
                        exact hvL this
                obtain ⟨h4, h5⟩ := hD0b_45 v hvD0b; simp only [h4, h5, ↓reduceIte]; omega
          · change (12 - 2 * d3 v - if v ∈ b₁ then 1 else 0) - _ ≤ _; simp only [hvb, and_false, ↓reduceIte]; omega
  · -- hA4_pos:
    intro v hv
    have hm := hA4_sub hv; simp only [mem_union] at hm
    rcases hm with (((((h | h) | h) | h) | h) | h)
    · rw [hH0] at h; obtain ⟨hvb, hd0'⟩ := mem_filter.mp h; change 0 < (12 - 2 * d3 v - _) - _; dsimp only [d3]; simp only [hd0', (mem_sdiff.mp hvb).2, and_false, ↓reduceIte]; omega
    · rw [hH5] at h; obtain ⟨hvb, hd1'⟩ := mem_filter.mp h; change 0 < (12 - 2 * d3 v - _) - _; dsimp only [d3]; simp only [hd1', (mem_sdiff.mp hvb).2, and_false, ↓reduceIte]; omega
    · rw [hHrest] at h; obtain ⟨hvb, hd1', _, _⟩ := mem_filter.mp h; change 0 < (12 - 2 * d3 v - _) - _; dsimp only [d3]; simp only [hd1', (mem_sdiff.mp hvb).2, and_false, ↓reduceIte]; omega
    · split_ifs at h with hs4'
      · have hv' := mem_singleton.mp h; rw [hv']
        rcases show sm = 0 ∨ sm = 1 ∨ sm = 2 by omega with hsm0 | hsm1 | hsm2
        · simp [hsm0] at hsm_s45; omega
        · change 0 < (12 - 2 * d3 s_iso - _) - _; dsimp only [d3]; simp only [(hsm_spec.2.1 hsm1).2.1, hs_in_b1, ne_eq, not_true_eq_false, false_and, ↓reduceIte]; omega
        · change 0 < (12 - 2 * d3 s_iso - _) - _; dsimp only [d3]; simp only [(hsm_spec.2.2 hsm2).2.1, hs_in_b1, ne_eq, not_true_eq_false, false_and, ↓reduceIte]; omega
      · exact absurd h (notMem_empty _)
    · obtain ⟨hd2, hnb, _, _⟩ := hD5i_p v h; change 0 < (12 - 2 * d3 v - _) - _; simp only [hd2, hnb, and_false, ↓reduceIte]; omega
    · have h0 := (mem_sdiff.mp h).1; rw [hD0] at h0; obtain ⟨hvb, hd2, _, _⟩ := mem_filter.mp h0
      change 0 < (12 - 2 * d3 v - _) - _; dsimp only [d3]; simp only [hd2, (mem_sdiff.mp hvb).2, and_false, ↓reduceIte]; omega
  · -- hA5_pos:
    intro v hv
    have hm := hA5_sub hv; simp only [mem_union] at hm
    rcases hm with (((((h | h) | h) | h) | h) | h)
    · rw [hH0] at h; obtain ⟨hvb, hd0'⟩ := mem_filter.mp h; change 0 < (12 - 2 * d3 v - _) - _; dsimp only [d3]; simp only [hd0', (mem_sdiff.mp hvb).2, and_false, ↓reduceIte]; omega
    · rw [hH4] at h; obtain ⟨hvb, hd1'⟩ := mem_filter.mp h; change 0 < (12 - 2 * d3 v - _) - _; dsimp only [d3]; simp only [hd1', (mem_sdiff.mp hvb).2, and_false, ↓reduceIte]; omega
    · rw [hHrest] at h; obtain ⟨hvb, hd1', _, _⟩ := mem_filter.mp h; change 0 < (12 - 2 * d3 v - _) - _; dsimp only [d3]; simp only [hd1', (mem_sdiff.mp hvb).2, and_false, ↓reduceIte]; omega
    · split_ifs at h with hs5'
      · have hv' := mem_singleton.mp h; rw [hv']
        rcases show sm = 0 ∨ sm = 1 ∨ sm = 2 by omega with hsm0 | hsm1 | hsm2
        · simp [hsm0] at hsm_s45; omega
        · change 0 < (12 - 2 * d3 s_iso - _) - _; dsimp only [d3]; simp only [(hsm_spec.2.1 hsm1).2.1, hs_in_b1, ne_eq, not_true_eq_false, false_and, ↓reduceIte]; omega
        · change 0 < (12 - 2 * d3 s_iso - _) - _; dsimp only [d3]; simp only [(hsm_spec.2.2 hsm2).2.1, hs_in_b1, ne_eq, not_true_eq_false, false_and, ↓reduceIte]; omega
      · exact absurd h (notMem_empty _)
    · obtain ⟨hd2, hnb, _, _⟩ := hD4i_p v h; change 0 < (12 - 2 * d3 v - _) - _; simp only [hd2, hnb, and_false, ↓reduceIte]; omega
    · have h0 := (mem_sdiff.mp h).1; rw [hD0] at h0; obtain ⟨hvb, hd2, _, _⟩ := mem_filter.mp h0
      change 0 < (12 - 2 * d3 v - _) - _; dsimp only [d3]; simp only [hd2, (mem_sdiff.mp hvb).2, and_false, ↓reduceIte]; omega
  · -- hvs_pos:
    intro i
    rcases hspec_cases i with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨hsnd1, hvs_eq, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · rw [hH0] at h; obtain ⟨hvb, hd0'⟩ := mem_filter.mp h; change 0 < (12 - 2 * d3 (vs i) - _) - _; dsimp only [d3]; simp only [hd0', (mem_sdiff.mp hvb).2, and_false, ↓reduceIte]; omega
    · rcases mem_union.mp h with h4 | h5
      · rw [hH4] at h4; obtain ⟨hvb, hd1'⟩ := mem_filter.mp h4; change 0 < (12 - 2 * d3 (vs i) - _) - _; dsimp only [d3]; simp only [hd1', (mem_sdiff.mp hvb).2, and_false, ↓reduceIte]; omega
      · rw [hH5] at h5; obtain ⟨hvb, hd1'⟩ := mem_filter.mp h5; change 0 < (12 - 2 * d3 (vs i) - _) - _; dsimp only [d3]; simp only [hd1', (mem_sdiff.mp hvb).2, and_false, ↓reduceIte]; omega
    · have hr := (mem_filter.mp h).1; rw [hHrest] at hr; obtain ⟨hvb, hd1', _, _⟩ := mem_filter.mp hr; change 0 < (12 - 2 * d3 (vs i) - _) - _; dsimp only [d3]; simp only [hd1', (mem_sdiff.mp hvb).2, and_false, ↓reduceIte]; omega
    · have hr := (mem_filter.mp h).1; rw [hHrest] at hr; obtain ⟨hvb, hd1', _, _⟩ := mem_filter.mp hr; change 0 < (12 - 2 * d3 (vs i) - _) - _; dsimp only [d3]; simp only [hd1', (mem_sdiff.mp hvb).2, and_false, ↓reduceIte]; omega
    · have hr := (mem_filter.mp h).1; rw [hHrest] at hr; obtain ⟨hvb, hd1', _, _⟩ := mem_filter.mp hr; change 0 < (12 - 2 * d3 (vs i) - _) - _; dsimp only [d3]; simp only [hd1', (mem_sdiff.mp hvb).2, and_false, ↓reduceIte]; omega
    · have hr := (mem_filter.mp h).1; rw [hHrest] at hr; obtain ⟨hvb, hd1', _, _⟩ := mem_filter.mp hr; change 0 < (12 - 2 * d3 (vs i) - _) - _; dsimp only [d3]; simp only [hd1', (mem_sdiff.mp hvb).2, and_false, ↓reduceIte]; omega
    · rw [hvs_eq]
      rcases show sm = 0 ∨ sm = 1 ∨ sm = 2 by omega with hsm0 | hsm1 | hsm2
      · dsimp only [snd] at hsnd1; simp [hsm0] at hsnd1
      · change 0 < (12 - 2 * d3 s_iso - _) - _; dsimp only [d3]; simp only [(hsm_spec.2.1 hsm1).2.1, hs_in_b1, ne_eq, not_true_eq_false, false_and, ↓reduceIte]; omega
      · change 0 < (12 - 2 * d3 s_iso - _) - _; dsimp only [d3]; simp only [(hsm_spec.2.2 hsm2).2.1, hs_in_b1, ne_eq, not_true_eq_false, false_and, ↓reduceIte]; omega
    · rw [hVstar] at h; obtain ⟨hvb, hd2'⟩ := mem_filter.mp h; change 0 < (12 - 2 * d3 (vs i) - _) - _; dsimp only [d3]; simp only [hd2', (mem_sdiff.mp hvb).2, and_false, ↓reduceIte]; omega
    · simp only [Kov, mem_union] at h
      rcases h with (h4 | h5) | h0
      · have hd := (mem_sdiff.mp (hK4_eq ▸ h4)).1; rw [hD4] at hd; obtain ⟨hvb, hd2'⟩ := mem_filter.mp hd
        change 0 < (12 - 2 * d3 (vs i) - _) - _; dsimp only [d3]; simp only [hd2', (mem_sdiff.mp (mem_sdiff.mp hvb).1).2, and_false, ↓reduceIte]; omega
      · have hd := (mem_sdiff.mp (hK5_eq ▸ h5)).1; rw [hD5] at hd; obtain ⟨hvb, hd2'⟩ := mem_filter.mp hd
        change 0 < (12 - 2 * d3 (vs i) - _) - _; dsimp only [d3]; simp only [hd2', (mem_sdiff.mp (mem_sdiff.mp hvb).1).2, and_false, ↓reduceIte]; omega
      · have hd := hK0_sub h0; rw [hD0] at hd; obtain ⟨hvb, hd2', _, _⟩ := mem_filter.mp hd
        change 0 < (12 - 2 * d3 (vs i) - _) - _; dsimp only [d3]; simp only [hd2', (mem_sdiff.mp hvb).2, and_false, ↓reduceIte]; omega
  · -- hL1_need2:
    intro v hv; rw [hL1_eq] at hv; simp only [mem_union] at hv
    rcases hv with (h | h) | h
    · obtain ⟨hd2, hnb, _, _⟩ := hD4i_p v h; change 2 ≤ (12 - 2 * d3 v - _) - _; simp only [hd2, hnb, and_false, ↓reduceIte]; omega
    · obtain ⟨hd2, hnb, _, _⟩ := hD5i_p v h; change 2 ≤ (12 - 2 * d3 v - _) - _; simp only [hd2, hnb, and_false, ↓reduceIte]; omega
    · obtain ⟨hd2, hnb, _, _⟩ := hD0i_p v h; change 2 ≤ (12 - 2 * d3 v - _) - _; simp only [hd2, hnb, and_false, ↓reduceIte]; omega
  · -- hf45_need:
    intro i; rw [hpop_eq i]; dsimp only [f45]
    rcases hspec_cases i with ⟨h, hs⟩ | ⟨h, hs⟩ | ⟨h, hs⟩ | ⟨h, hs⟩ | ⟨h, hs⟩ | ⟨h, hs⟩ | ⟨hsnd1, hvs_eq, hs⟩ | ⟨h, hs⟩ | ⟨h, hs⟩
    · rw [hs]; rw [hH0] at h; obtain ⟨hvb, hd0'⟩ := mem_filter.mp h; change 2 + 4 ≤ (12 - 2 * d3 (vs i) - _) - _; dsimp only [d3]; simp only [hd0', (mem_sdiff.mp hvb).2, and_false, ↓reduceIte]; omega
    · rw [hs]; rcases mem_union.mp h with h4 | h5
      · rw [hH4] at h4; obtain ⟨hvb, hd1'⟩ := mem_filter.mp h4; change 1 + 3 ≤ (12 - 2 * d3 (vs i) - _) - _; dsimp only [d3]; simp only [hd1', (mem_sdiff.mp hvb).2, and_false, ↓reduceIte]; omega
      · rw [hH5] at h5; obtain ⟨hvb, hd1'⟩ := mem_filter.mp h5; change 1 + 3 ≤ (12 - 2 * d3 (vs i) - _) - _; dsimp only [d3]; simp only [hd1', (mem_sdiff.mp hvb).2, and_false, ↓reduceIte]; omega
    · rw [hs]; have hr := (mem_filter.mp h).1; rw [hHrest] at hr; obtain ⟨hvb, hd1', _, _⟩ := mem_filter.mp hr; change 2 + 2 ≤ (12 - 2 * d3 (vs i) - _) - _; dsimp only [d3]; simp only [hd1', (mem_sdiff.mp hvb).2, and_false, ↓reduceIte]; omega
    · rw [hs]; have hr := (mem_filter.mp h).1; rw [hHrest] at hr; obtain ⟨hvb, hd1', _, _⟩ := mem_filter.mp hr; change 2 + 2 ≤ (12 - 2 * d3 (vs i) - _) - _; dsimp only [d3]; simp only [hd1', (mem_sdiff.mp hvb).2, and_false, ↓reduceIte]; omega
    · rw [hs]; have hr := (mem_filter.mp h).1; rw [hHrest] at hr; obtain ⟨hvb, hd1', _, _⟩ := mem_filter.mp hr; change 2 + 2 ≤ (12 - 2 * d3 (vs i) - _) - _; dsimp only [d3]; simp only [hd1', (mem_sdiff.mp hvb).2, and_false, ↓reduceIte]; omega
    · rw [hs]; have hr := (mem_filter.mp h).1; rw [hHrest] at hr; obtain ⟨hvb, hd1', _, _⟩ := mem_filter.mp hr; change 2 + 2 ≤ (12 - 2 * d3 (vs i) - _) - _; dsimp only [d3]; simp only [hd1', (mem_sdiff.mp hvb).2, and_false, ↓reduceIte]; omega
    · rw [hs, hvs_eq]; dsimp only [sf45, snd] at hsnd1 ⊢
      rcases show sm = 0 ∨ sm = 1 ∨ sm = 2 by omega with hsm0 | hsm1 | hsm2
      · simp [hsm0] at hsnd1
      · change (if sm = 2 then s5e + s4e else 0) + (if sm = 0 then 0 else if sm = 1 then if s5e + s4e = 1 then 0 else 1 else 3 - (s5e + s4e)) ≤ (12 - 2 * d3 s_iso - _) - _
        dsimp only [d3]; simp only [(hsm_spec.2.1 hsm1).2.1, hs_in_b1, hsm1, ne_eq, not_true_eq_false, false_and, ↓reduceIte]; split_ifs <;> omega
      · change (if sm = 2 then s5e + s4e else 0) + (if sm = 0 then 0 else if sm = 1 then if s5e + s4e = 1 then 0 else 1 else 3 - (s5e + s4e)) ≤ (12 - 2 * d3 s_iso - _) - _
        dsimp only [d3]; simp only [(hsm_spec.2.2 hsm2).2.1, hs_in_b1, hsm2, ne_eq, not_true_eq_false, false_and, ↓reduceIte]; split_ifs <;> omega
    · rw [hs]; rw [hVstar] at h; obtain ⟨hvb, hd2'⟩ := mem_filter.mp h; change 0 + 2 ≤ (12 - 2 * d3 (vs i) - _) - _; dsimp only [d3]; simp only [hd2', (mem_sdiff.mp hvb).2, and_false, ↓reduceIte]; omega
    · rw [hs]; simp only [Kov, mem_union] at h
      rcases h with (h4 | h5) | h0
      · have hd := (mem_sdiff.mp (hK4_eq ▸ h4)).1; rw [hD4] at hd; obtain ⟨hvb, hd2'⟩ := mem_filter.mp hd
        change 0 + 2 ≤ (12 - 2 * d3 (vs i) - _) - _; dsimp only [d3]; simp only [hd2', (mem_sdiff.mp (mem_sdiff.mp hvb).1).2, and_false, ↓reduceIte]; omega
      · have hd := (mem_sdiff.mp (hK5_eq ▸ h5)).1; rw [hD5] at hd; obtain ⟨hvb, hd2'⟩ := mem_filter.mp hd
        change 0 + 2 ≤ (12 - 2 * d3 (vs i) - _) - _; dsimp only [d3]; simp only [hd2', (mem_sdiff.mp (mem_sdiff.mp hvb).1).2, and_false, ↓reduceIte]; omega
      · have hd := hK0_sub h0; rw [hD0] at hd; obtain ⟨hvb, hd2', _, _⟩ := mem_filter.mp hd
        change 0 + 2 ≤ (12 - 2 * d3 (vs i) - _) - _; dsimp only [d3]; simp only [hd2', (mem_sdiff.mp hvb).2, and_false, ↓reduceIte]; omega
  · -- hA45_need2:
    intro v hv4 hv5
    have hm := hA4_sub hv4; simp only [mem_union] at hm
    rcases hm with (((((h | h) | h) | h) | h) | h)
    · rw [hH0] at h; obtain ⟨hvb, hd0'⟩ := mem_filter.mp h; change 2 ≤ (12 - 2 * d3 v - _) - _; dsimp only [d3]; simp only [hd0', (mem_sdiff.mp hvb).2, and_false, ↓reduceIte]; omega
    · rw [hH5] at h; obtain ⟨hvb, hd1'⟩ := mem_filter.mp h; change 2 ≤ (12 - 2 * d3 v - _) - _; dsimp only [d3]; simp only [hd1', (mem_sdiff.mp hvb).2, and_false, ↓reduceIte]; omega
    · rw [hHrest] at h; obtain ⟨hvb, hd1', _, _⟩ := mem_filter.mp h; change 2 ≤ (12 - 2 * d3 v - _) - _; dsimp only [d3]; simp only [hd1', (mem_sdiff.mp hvb).2, and_false, ↓reduceIte]; omega
    · split_ifs at h with hs4'
      · have hv' := mem_singleton.mp h; rw [hv'] at hv5 ⊢
        rcases show sm = 0 ∨ sm = 1 ∨ sm = 2 by omega with hsm0 | hsm1 | hsm2
        · simp [hsm0] at hsm_s45; omega
        · simp [hsm1] at hsm_s45
          have hs5_0 : s5e = 0 := by omega
          exact absurd hv5 (hs5_out hs5_0)
        · change 2 ≤ (12 - 2 * d3 s_iso - _) - _; dsimp only [d3]; simp only [(hsm_spec.2.2 hsm2).2.1, hs_in_b1, ne_eq, not_true_eq_false, false_and, ↓reduceIte]; omega
      · exact absurd h (notMem_empty _)
    · obtain ⟨hd2, hnb, _, _⟩ := hD5i_p v h; change 2 ≤ (12 - 2 * d3 v - _) - _; simp only [hd2, hnb, and_false, ↓reduceIte]; omega
    · have h0 := (mem_sdiff.mp h).1; rw [hD0] at h0; obtain ⟨hvb, hd2, _, _⟩ := mem_filter.mp h0
      change 2 ≤ (12 - 2 * d3 v - _) - _; dsimp only [d3]; simp only [hd2, (mem_sdiff.mp hvb).2, and_false, ↓reduceIte]; omega
end E19H3Case2AFinish
end

open Finset
open scoped Classical
open E19H3Bal6Engine E19H3Proof E19H3SmallCases
open E19H3Case2ATables E19H3Case2A E19H3Case2AExtra E19H3Case2ABridge E19H3Case2AMain
open E19H3Case2ANh5 E19H3Case2AClose E19H3Case2AFinish
namespace E19H3Case2ALess

theorem close_H3_case2A_less_ord (L L3 T : Finset (Finset (Fin 13)))
    (hL3_eq : L3 = L.filter fun b => 3 ≤ b.card)
    (hL3_card : L3.card = 11)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hMcore : E19Case2ACoreObstruction L L3)
    (hW12 : 12 ≤ (L3.biUnion id).card)
    (b₁ : Finset (Fin 13)) (hb₁L : b₁ ∈ L) (hb₁L3 : b₁ ∈ L3) (hb₁4 : b₁.card = 4)
    (hT_eq : T = L3.erase b₁) (hT3 : ∀ A ∈ T, A.card = 3)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (hd4 : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 4)
    (c3 : ↑T → Fin 6)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hsz : ∀ c : Fin 6, (Finset.univ.filter fun A : ↑T => c3 A = c).card = if c.val < 4 then 2 else 1)
    (t₄ t₅ : ↑T) (ht4c : c3 t₄ = 4) (ht5c : c3 t₅ = 5)
    (hP2b1 : (b₁.filter fun v => (L3.filter fun b => v ∈ b).card ≤ 2).card ≤ 1)
    (hm4_le : ((t₄.1 \ b₁).filter fun v => (L3.filter fun b => v ∈ b).card = 1).card ≤ 2)
    (hm5_le : ((t₅.1 \ b₁).filter fun v => (L3.filter fun b => v ∈ b).card = 1).card ≤ 2)
    (hnot22 : ¬ (((t₄.1 \ b₁).filter fun v => (L3.filter fun b => v ∈ b).card = 1).card = 2 ∧
      ((t₅.1 \ b₁).filter fun v => (L3.filter fun b => v ∈ b).card = 1).card = 2))
    (hord : ((t₄.1 \ b₁).filter fun v => (L3.filter fun b => v ∈ b).card = 1).card +
      (((t₄.1 \ b₁) \ t₅.1).filter fun v => (L3.filter fun b => v ∈ b).card = 2).card ≤
      ((t₅.1 \ b₁).filter fun v => (L3.filter fun b => v ∈ b).card = 1).card +
      (((t₅.1 \ b₁) \ t₄.1).filter fun v => (L3.filter fun b => v ∈ b).card = 2).card)
    (hfive : ¬ ((Finset.univ \ b₁).filter fun v => (L3.filter fun A => v ∈ A).card ≤ 1).card = 5)
    (hn : ((Finset.univ \ b₁).filter fun v => (L3.filter fun A => v ∈ A).card ≤ 1).card = 4)
    (hp : (∃ v ∈ b₁, (L3.filter fun A => v ∈ A).card = 2) ∧ ((t₄.1 \ b₁).filter fun v => (L3.filter fun A => v ∈ A).card = 1).card +
      ((t₅.1 \ b₁).filter fun v => (L3.filter fun A => v ∈ A).card = 1).card = 0) :
    False := by
  let d3 : Fin 13 → ℕ := fun v => (L3.filter fun b => v ∈ b).card
  have hT_sub : T ⊆ L3 := hT_eq ▸ erase_subset b₁ L3
  have hne45 : t₄.1 ≠ t₅.1 := fun h => by
    have : t₄ = t₅ := Subtype.ext h; rw [this, ht5c] at ht4c; exact absurd ht4c (by decide)

  have hs_ex : ∃ (s_iso : Fin 13) (sm sLoc : ℕ), s_iso ∈ b₁ ∧ sm < 3 ∧ sLoc < (if sm = 1 then 3 else 1) ∧
      (∀ v ∈ b₁, d3 v ≤ 2 → v = s_iso) ∧
      ((sm = 0 → ∀ v ∈ b₁, 3 ≤ d3 v) ∧
       (sm = 1 → s_iso ∈ b₁ ∧ d3 s_iso = 2 ∧
         (sLoc = 1 → s_iso ∈ t₄.1 ∧ s_iso ∉ t₅.1) ∧
         (sLoc = 2 → s_iso ∈ t₅.1 ∧ s_iso ∉ t₄.1) ∧
         (sLoc = 0 → s_iso ∉ t₄.1 ∧ s_iso ∉ t₅.1)) ∧
       (sm = 2 → s_iso ∈ b₁ ∧ d3 s_iso = 1 ∧ s_iso ∉ t₄.1 ∧ s_iso ∉ t₅.1)) := by
    by_cases h0 : (b₁.filter fun v => d3 v ≤ 2).card = 0
    · obtain ⟨s0, hs0⟩ := card_pos.mp (by omega : 0 < b₁.card)
      have hemp := card_eq_zero.mp h0
      have hall3 : ∀ v ∈ b₁, 3 ≤ d3 v := fun v hv => by
        by_contra hlt
        have : v ∈ b₁.filter fun v => d3 v ≤ 2 := mem_filter.mpr ⟨hv, by omega⟩
        rw [hemp] at this; exact notMem_empty v this
      exact ⟨s0, 0, 0, hs0, by omega, by decide, fun v hv hd2 => absurd (hall3 v hv) (by omega),
        ⟨fun _ => hall3, fun h => by omega, fun h => by omega⟩⟩
    · have h1 : (b₁.filter fun v => d3 v ≤ 2).card = 1 := by dsimp only [d3] at h0 ⊢; omega
      obtain ⟨s, hs⟩ := card_eq_one.mp h1
      have hsm := mem_filter.mp (hs.symm ▸ mem_singleton_self s)
      have hsb : s ∈ b₁ := hsm.1
      have hsd2 : d3 s ≤ 2 := hsm.2
      have hsd_pos : 1 ≤ d3 s := card_pos.mpr ⟨b₁, mem_filter.mpr ⟨hb₁L3, hsb⟩⟩
      have honly : ∀ v ∈ b₁, d3 v ≤ 2 → v = s := fun v hv hd =>
        mem_singleton.mp (hs ▸ mem_filter.mpr ⟨hv, hd⟩)
      by_cases hsd1 : d3 s = 1
      · have hnt4 : s ∉ t₄.1 := fun ht4s => by
          have ht4e : t₄.1 ∈ L3.erase b₁ := by rw [← hT_eq]; exact t₄.2
          have hne : t₄.1 ≠ b₁ := (mem_erase.mp ht4e).1
          have hsub : ({b₁, t₄.1} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => s ∈ b := by
            intro b hb; simp only [mem_insert, mem_singleton] at hb
            rcases hb with rfl | rfl; exact mem_filter.mpr ⟨hb₁L3, hsb⟩; exact mem_filter.mpr ⟨hT_sub t₄.2, ht4s⟩
          have := card_le_card hsub; rw [card_pair hne.symm] at this; dsimp only [d3] at hsd1; omega
        have hnt5 : s ∉ t₅.1 := fun ht5s => by
          have ht5e : t₅.1 ∈ L3.erase b₁ := by rw [← hT_eq]; exact t₅.2
          have hne : t₅.1 ≠ b₁ := (mem_erase.mp ht5e).1
          have hsub : ({b₁, t₅.1} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => s ∈ b := by
            intro b hb; simp only [mem_insert, mem_singleton] at hb
            rcases hb with rfl | rfl; exact mem_filter.mpr ⟨hb₁L3, hsb⟩; exact mem_filter.mpr ⟨hT_sub t₅.2, ht5s⟩
          have := card_le_card hsub; rw [card_pair hne.symm] at this; dsimp only [d3] at hsd1; omega
        exact ⟨s, 2, 0, hsb, by omega, by decide, honly,
          ⟨fun h => by omega, fun h => by omega, fun _ => ⟨hsb, hsd1, hnt4, hnt5⟩⟩⟩
      · have hsd2' : d3 s = 2 := by omega
        have hnot_both : ¬ (s ∈ t₄.1 ∧ s ∈ t₅.1) := fun ⟨h4, h5⟩ => by
          have ht4e : t₄.1 ∈ L3.erase b₁ := by rw [← hT_eq]; exact t₄.2
          have ht5e : t₅.1 ∈ L3.erase b₁ := by rw [← hT_eq]; exact t₅.2
          have hne4 : t₄.1 ≠ b₁ := (mem_erase.mp ht4e).1
          have hne5 : t₅.1 ≠ b₁ := (mem_erase.mp ht5e).1
          have hsub : ({b₁, t₄.1, t₅.1} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => s ∈ b := by
            intro b hb; simp only [mem_insert, mem_singleton] at hb
            rcases hb with rfl | rfl | rfl
            · exact mem_filter.mpr ⟨hb₁L3, hsb⟩
            · exact mem_filter.mpr ⟨hT_sub t₄.2, h4⟩
            · exact mem_filter.mpr ⟨hT_sub t₅.2, h5⟩
          have h3 : ({b₁, t₄.1, t₅.1} : Finset (Finset (Fin 13))).card = 3 := by
            rw [card_insert_of_notMem, card_pair]; exact hne45; simp [hne4.symm, hne5.symm]
          have := (card_le_card hsub).trans (le_of_eq hsd2'); omega
        by_cases h4 : s ∈ t₄.1
        · exact ⟨s, 1, 1, hsb, by omega, by decide, honly,
            ⟨fun h => by omega, fun _ => ⟨hsb, hsd2', fun _ => ⟨h4, fun h5 => hnot_both ⟨h4, h5⟩⟩, fun h => by omega, fun h => by omega⟩, fun h => by omega⟩⟩
        · by_cases h5 : s ∈ t₅.1
          · exact ⟨s, 1, 2, hsb, by omega, by decide, honly,
              ⟨fun h => by omega, fun _ => ⟨hsb, hsd2', fun h => by omega, fun _ => ⟨h5, h4⟩, fun h => by omega⟩, fun h => by omega⟩⟩
          · exact ⟨s, 1, 0, hsb, by omega, by decide, honly,
              ⟨fun h => by omega, fun _ => ⟨hsb, hsd2', fun h => by omega, fun h => by omega, fun _ => ⟨h4, h5⟩⟩, fun h => by omega⟩⟩
  obtain ⟨s_iso, sm, sLoc, hs_in_b1, hsm_lt, hsLoc_lt, hb1_only_s, hsm_spec⟩ := hs_ex

  let H0 : Finset (Fin 13) := (Finset.univ \ b₁).filter fun v => d3 v = 0
  let H4 : Finset (Fin 13) := (t₄.1 \ b₁).filter fun v => d3 v = 1
  let H5 : Finset (Fin 13) := (t₅.1 \ b₁).filter fun v => d3 v = 1
  let Hrest : Finset (Fin 13) := (Finset.univ \ b₁).filter fun v => d3 v = 1 ∧ v ∉ t₄.1 ∧ v ∉ t₅.1
  let Vstar : Finset (Fin 13) := ((t₄.1 ∩ t₅.1) \ b₁).filter fun v => d3 v = 2
  let D4 : Finset (Fin 13) := ((t₄.1 \ b₁) \ t₅.1).filter fun v => d3 v = 2
  let D5 : Finset (Fin 13) := ((t₅.1 \ b₁) \ t₄.1).filter fun v => d3 v = 2
  let D0 : Finset (Fin 13) := (Finset.univ \ b₁).filter fun v => d3 v = 2 ∧ v ∉ t₄.1 ∧ v ∉ t₅.1
  have hhd0_le : H0.card < 2 := by
    have hdisj : Disjoint H0 (L3.biUnion id) := disjoint_left.mpr fun v h0 hU => by
      obtain ⟨b, hbL3, hvb⟩ := mem_biUnion.mp hU
      have hpos : 0 < d3 v := card_pos.mpr ⟨b, mem_filter.mpr ⟨hbL3, hvb⟩⟩
      have := (mem_filter.mp h0).2; omega
    have hle := card_le_card (subset_univ (H0 ∪ L3.biUnion id))
    rw [card_union_of_disjoint hdisj, card_univ, Fintype.card_fin] at hle; omega
  have hvs_le : Vstar.card < 2 := by
    have hsub : Vstar ⊆ t₄.1 ∩ t₅.1 := (filter_subset _ _).trans sdiff_subset
    have h1 := (card_le_card hsub).trans (hlin t₄.1 (mem_filter.mp (hL3_eq ▸ hT_sub t₄.2)).1 t₅.1 (mem_filter.mp (hL3_eq ▸ hT_sub t₅.2)).1 hne45)
    omega

  have hH45_disj : Disjoint H4 H5 := disjoint_left.mpr fun v hv4 hv5 => by
    have ht4v := (mem_sdiff.mp (mem_filter.mp hv4).1).1
    have ht5v := (mem_sdiff.mp (mem_filter.mp hv5).1).1
    have hd1 := (mem_filter.mp hv4).2
    have hsub : ({t₄.1, t₅.1} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b := by
      intro b hb; simp only [mem_insert, mem_singleton] at hb
      rcases hb with rfl | rfl
      · exact mem_filter.mpr ⟨hT_sub t₄.2, ht4v⟩
      · exact mem_filter.mpr ⟨hT_sub t₅.2, ht5v⟩
    have := card_le_card hsub; rw [card_pair hne45] at this; dsimp only [d3] at hd1; omega
  have hd1_eq : ((Finset.univ \ b₁).filter fun v => d3 v = 1) = H4 ∪ H5 ∪ Hrest := by
    ext v; simp only [H4, H5, Hrest, mem_union, mem_filter, mem_sdiff, mem_univ, true_and]
    constructor
    · rintro ⟨hnb, hd1⟩
      by_cases h4 : v ∈ t₄.1
      · exact Or.inl (Or.inl ⟨⟨h4, hnb⟩, hd1⟩)
      · by_cases h5 : v ∈ t₅.1
        · exact Or.inl (Or.inr ⟨⟨h5, hnb⟩, hd1⟩)
        · exact Or.inr ⟨hnb, hd1, h4, h5⟩
    · rintro ((⟨⟨_, hnb⟩, hd1⟩ | ⟨⟨_, hnb⟩, hd1⟩) | ⟨hnb, hd1, _, _⟩) <;> exact ⟨hnb, hd1⟩
  have hd1_card : ((Finset.univ \ b₁).filter fun v => d3 v = 1).card = H4.card + H5.card + Hrest.card := by
    rw [hd1_eq, card_union_of_disjoint (disjoint_union_left.mpr ⟨disjoint_left.mpr fun v h1 h2 => (mem_filter.mp h2).2.2.1 (mem_sdiff.mp (mem_filter.mp h1).1).1,
      disjoint_left.mpr fun v h1 h2 => (mem_filter.mp h2).2.2.2 (mem_sdiff.mp (mem_filter.mp h1).1).1⟩),
      card_union_of_disjoint hH45_disj]
  have hd2_eq : ((Finset.univ \ b₁).filter fun v => d3 v = 2) = Vstar ∪ D4 ∪ D5 ∪ D0 := by
    ext v; simp only [Vstar, D4, D5, D0, mem_union, mem_filter, mem_sdiff, mem_inter, mem_univ, true_and]
    constructor
    · rintro ⟨hnb, hd2⟩
      by_cases h4 : v ∈ t₄.1 <;> by_cases h5 : v ∈ t₅.1
      · exact Or.inl (Or.inl (Or.inl ⟨⟨⟨h4, h5⟩, hnb⟩, hd2⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨⟨⟨h4, hnb⟩, h5⟩, hd2⟩))
      · exact Or.inl (Or.inr ⟨⟨⟨h5, hnb⟩, h4⟩, hd2⟩)
      · exact Or.inr ⟨hnb, hd2, h4, h5⟩
    · rintro (((⟨⟨_, hnb⟩, hd2⟩ | ⟨⟨⟨_, hnb⟩, _⟩, hd2⟩) | ⟨⟨⟨_, hnb⟩, _⟩, hd2⟩) | ⟨hnb, hd2, _, _⟩) <;> exact ⟨hnb, hd2⟩
  have hd2_card : ((Finset.univ \ b₁).filter fun v => d3 v = 2).card = Vstar.card + D4.card + D5.card + D0.card := by
    rw [hd2_eq]
    have hd_vs_d4 : Disjoint Vstar D4 := disjoint_left.mpr fun v h1 h2 =>
      (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_inter.mp (mem_sdiff.mp (mem_filter.mp h1).1).1).2
    have hd_vs4_d5 : Disjoint (Vstar ∪ D4) D5 := disjoint_union_left.mpr
      ⟨disjoint_left.mpr fun v h1 h2 => (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_inter.mp (mem_sdiff.mp (mem_filter.mp h1).1).1).1,
       disjoint_left.mpr fun v h1 h2 => (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp h1).1).1).1⟩
    have hd_all_d0 : Disjoint (Vstar ∪ D4 ∪ D5) D0 := disjoint_union_left.mpr
      ⟨disjoint_union_left.mpr
        ⟨disjoint_left.mpr fun v h1 h2 => (mem_filter.mp h2).2.2.1 (mem_inter.mp (mem_sdiff.mp (mem_filter.mp h1).1).1).1,
         disjoint_left.mpr fun v h1 h2 => (mem_filter.mp h2).2.2.1 (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp h1).1).1).1⟩,
       disjoint_left.mpr fun v h1 h2 => (mem_filter.mp h2).2.2.2 (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp h1).1).1).1⟩
    rw [card_union_of_disjoint hd_all_d0, card_union_of_disjoint hd_vs4_d5, card_union_of_disjoint hd_vs_d4]

  have hout_ge : 4 * H0.card + 3 * (H4.card + H5.card + Hrest.card) + 2 * (Vstar.card + D4.card + D5.card + D0.card) ≤
      ∑ v ∈ Finset.univ \ b₁, (4 - d3 v) := by
    let F0 := H0
    let F1 := (Finset.univ \ b₁).filter fun v => d3 v = 1
    let F2 := (Finset.univ \ b₁).filter fun v => d3 v = 2
    have hd01 : Disjoint F0 F1 := disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hd012 : Disjoint (F0 ∪ F1) F2 := disjoint_union_left.mpr
      ⟨disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega,
       disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega⟩
    have hsub : F0 ∪ F1 ∪ F2 ⊆ Finset.univ \ b₁ :=
      union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
    have hle := sum_le_sum_of_subset (f := fun v => 4 - d3 v) hsub
    rw [sum_union hd012, sum_union hd01,
      sum_congr rfl (fun v hv => show 4 - d3 v = 4 by have := (mem_filter.mp hv).2; omega),
      sum_congr rfl (fun v hv => show 4 - d3 v = 3 by have := (mem_filter.mp hv).2; omega),
      sum_congr rfl (fun v hv => show 4 - d3 v = 2 by have := (mem_filter.mp hv).2; omega),
      sum_const, sum_const, sum_const, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hle
    dsimp only [F0, F1, F2] at hle; rw [hd1_card, hd2_card] at hle; omega
  obtain ⟨hdisj_le, hout_le16, h1_of_disj, _⟩ :=
    b1_out_def_bounds L L3 T hL3_eq hL3_card hlin b₁ hb₁L hb₁4 hT_eq hT3 hb3 hd4
  have hout_maxOd : ∑ v ∈ Finset.univ \ b₁, (4 - d3 v) ≤ if sm = 2 then 15 else 16 := by
    split_ifs with hsm2
    · have hsum18 : ∑ v : Fin 13, (4 - d3 v) = 18 := by
        simpa [d3, hL3_eq] using sum_deficit_H3 L (hL3_eq ▸ hL3_card) b₁ hb₁L hb₁4 hb3 (hL3_eq ▸ hd4)
      have hsplit : (∑ v ∈ b₁, (4 - d3 v)) + (∑ v ∈ Finset.univ \ b₁, (4 - d3 v)) = 18 := by
        rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ b₁), hsum18]
      have h3le : 3 ≤ ∑ v ∈ b₁, (4 - d3 v) := by
        have h1 := single_le_sum (f := fun v => 4 - d3 v) (fun _ _ => Nat.zero_le _) hs_in_b1
        have hds := (hsm_spec.2.2 hsm2).2.1; omega
      omega
    · exact hout_le16
  have hnh_le5 : H0.card + H4.card + H5.card + Hrest.card ≤ 5 := by
    have h16 : (if sm = 2 then 15 else 16) ≤ 16 := by split_ifs <;> omega
    have : 4 * H0.card + 3 * (H4.card + H5.card + Hrest.card) ≤ 16 := by
      have := hout_ge.trans (hout_maxOd.trans h16); omega
    omega

  have hnh_eq : ((Finset.univ \ b₁).filter fun v => d3 v ≤ 1).card =
      H0.card + H4.card + H5.card + Hrest.card := by
    have hsplit : ((Finset.univ \ b₁).filter fun v => d3 v ≤ 1) = H0 ∪ ((Finset.univ \ b₁).filter fun v => d3 v = 1) := by
      ext v; simp only [H0, mem_union, mem_filter]; constructor
      · rintro ⟨h1, h2⟩; rcases show d3 v = 0 ∨ d3 v = 1 by omega with h | h; exact Or.inl ⟨h1, h⟩; exact Or.inr ⟨h1, h⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨h1, by omega⟩
    have hd : Disjoint H0 ((Finset.univ \ b₁).filter fun v => d3 v = 1) :=
      disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    rw [hsplit, card_union_of_disjoint hd, hd1_card]
    omega

  have hnh5 : H0.card + H4.card + H5.card + Hrest.card ≠ 5 :=
    fun h => hfive (hnh_eq.trans h)
  have hkeep : keepProfile sm (H4.card + H5.card) (H0.card + H4.card + H5.card + Hrest.card) = true := by
    rw [← hnh_eq]
    have hsm_iff : sm = 1 ↔ ∃ v ∈ b₁, d3 v = 2 := by
      constructor
      · intro h
        exact ⟨s_iso, hs_in_b1, (hsm_spec.2.1 h).2.1⟩
      · rintro ⟨v, hv, hdv⟩
        have hne0 : sm ≠ 0 := fun h => by have := hsm_spec.1 h v hv; omega
        have hne2 : sm ≠ 2 := fun h => by
          have heq := hb1_only_s v hv (by omega)
          have hds := (hsm_spec.2.2 h).2.1
          rw [heq] at hdv
          omega
        omega
    simp only [keepProfile, Bool.and_eq_true]
    exact ⟨⟨Nat.beq_eq.mpr hn, Nat.beq_eq.mpr (hsm_iff.mpr hp.1)⟩,
      Nat.beq_eq.mpr hp.2⟩

  have hnh_lt5 : H0.card + H4.card + H5.card + Hrest.card < 5 := by omega
  have hmax_od : 4 * H0.card + 3 * (H4.card + H5.card + Hrest.card) + 2 * (Vstar.card + D4.card + D5.card + D0.card) ≤
      if sm = 2 then 15 else 16 := hout_ge.trans hout_maxOd
  have hlim4 : H4.card + Vstar.card + D4.card ≤
      if sLoc = 1 then 2 else 2 + min 1 (16 - (4 * H0.card + 3 * (H4.card + H5.card + Hrest.card) + 2 * (Vstar.card + D4.card + D5.card + D0.card))) := by
    have hsub : H4 ∪ Vstar ∪ D4 ⊆ t₄.1 \ b₁ :=
      union_subset (union_subset (filter_subset _ _) ((filter_subset _ _).trans (sdiff_subset_sdiff inter_subset_left Subset.rfl)))
        ((filter_subset _ _).trans sdiff_subset)
    have hd1 : Disjoint H4 Vstar := disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hd2 : Disjoint (H4 ∪ Vstar) D4 := disjoint_union_left.mpr
      ⟨disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega,
       disjoint_left.mpr fun v h1 h2 => (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_inter.mp (mem_sdiff.mp (mem_filter.mp h1).1).1).2⟩
    have hle_t4 : H4.card + Vstar.card + D4.card ≤ (t₄.1 \ b₁).card := by
      rw [← card_union_of_disjoint hd1, ← card_union_of_disjoint hd2]; exact card_le_card hsub
    have h3t4 : t₄.1.card = 3 := hT3 t₄.1 t₄.2
    by_cases hloc1 : sLoc = 1
    · rw [if_pos hloc1]
      have hsm1 : sm = 1 := by by_contra hne; simp [hne] at hsLoc_lt; omega
      have hs4 : s_iso ∈ t₄.1 := ((hsm_spec.2.1 hsm1).2.2.1 hloc1).1
      have hsub2 : t₄.1 \ b₁ ⊆ t₄.1.erase s_iso := fun v hv =>
        mem_erase.mpr ⟨fun hvs => (mem_sdiff.mp hv).2 (hvs ▸ hs_in_b1), (mem_sdiff.mp hv).1⟩
      have h2 := (card_le_card hsub2).trans (by rw [card_erase_of_mem hs4, h3t4])
      omega
    · rw [if_neg hloc1]
      by_cases hdj : Disjoint b₁ t₄.1
      · have h1 := h1_of_disj t₄.1 t₄.2 hdj
        have h15 : ∑ v ∈ Finset.univ \ b₁, (4 - d3 v) ≤ 15 := by dsimp only [d3] at h1 ⊢; omega
        have h15' := hout_ge.trans h15
        have h3 := (card_le_card (sdiff_subset : t₄.1 \ b₁ ⊆ t₄.1)).trans (le_of_eq h3t4)
        omega
      · obtain ⟨u, hub, hut4⟩ := not_disjoint_iff.mp hdj
        have hsub2 : t₄.1 \ b₁ ⊆ t₄.1.erase u := fun v hv =>
          mem_erase.mpr ⟨fun hvu => (mem_sdiff.mp hv).2 (hvu ▸ hub), (mem_sdiff.mp hv).1⟩
        have h2 := (card_le_card hsub2).trans (by rw [card_erase_of_mem hut4, h3t4])
        omega
  have hlim5 : H5.card + Vstar.card + D5.card ≤
      if sLoc = 2 then 2 else 2 + min 1 (16 - (4 * H0.card + 3 * (H4.card + H5.card + Hrest.card) + 2 * (Vstar.card + D4.card + D5.card + D0.card))) := by
    have hsub : H5 ∪ Vstar ∪ D5 ⊆ t₅.1 \ b₁ :=
      union_subset (union_subset (filter_subset _ _) ((filter_subset _ _).trans (sdiff_subset_sdiff inter_subset_right Subset.rfl)))
        ((filter_subset _ _).trans sdiff_subset)
    have hd1 : Disjoint H5 Vstar := disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hd2 : Disjoint (H5 ∪ Vstar) D5 := disjoint_union_left.mpr
      ⟨disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega,
       disjoint_left.mpr fun v h1 h2 => (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_inter.mp (mem_sdiff.mp (mem_filter.mp h1).1).1).1⟩
    have hle_t5 : H5.card + Vstar.card + D5.card ≤ (t₅.1 \ b₁).card := by
      rw [← card_union_of_disjoint hd1, ← card_union_of_disjoint hd2]; exact card_le_card hsub
    have h3t5 : t₅.1.card = 3 := hT3 t₅.1 t₅.2
    by_cases hloc2 : sLoc = 2
    · rw [if_pos hloc2]
      have hsm1 : sm = 1 := by by_contra hne; simp [hne] at hsLoc_lt; omega
      have hs5 : s_iso ∈ t₅.1 := ((hsm_spec.2.1 hsm1).2.2.2.1 hloc2).1
      have hsub2 : t₅.1 \ b₁ ⊆ t₅.1.erase s_iso := fun v hv =>
        mem_erase.mpr ⟨fun hvs => (mem_sdiff.mp hv).2 (hvs ▸ hs_in_b1), (mem_sdiff.mp hv).1⟩
      have h2 := (card_le_card hsub2).trans (by rw [card_erase_of_mem hs5, h3t5])
      omega
    · rw [if_neg hloc2]
      by_cases hdj : Disjoint b₁ t₅.1
      · have h1 := h1_of_disj t₅.1 t₅.2 hdj
        have h15 : ∑ v ∈ Finset.univ \ b₁, (4 - d3 v) ≤ 15 := by dsimp only [d3] at h1 ⊢; omega
        have h15' := hout_ge.trans h15
        have h3 := (card_le_card (sdiff_subset : t₅.1 \ b₁ ⊆ t₅.1)).trans (le_of_eq h3t5)
        omega
      · obtain ⟨u, hub, hut5⟩ := not_disjoint_iff.mp hdj
        have hsub2 : t₅.1 \ b₁ ⊆ t₅.1.erase u := fun v hv =>
          mem_erase.mpr ⟨fun hvu => (mem_sdiff.mp hv).2 (hvu ▸ hub), (mem_sdiff.mp hv).1⟩
        have h2 := (card_le_card hsub2).trans (by rw [card_erase_of_mem hut5, h3t5])
        omega
  by_cases hmain : phase1MainZ sm sLoc H0.card H4.card H5.card Hrest.card Vstar.card D4.card D5.card D0.card ≤ D0.card
  · exact close_H3_case2A_main L L3 T hL3_eq hL3_card hsize hlin hcov hMcore hW12
      b₁ hb₁L hb₁L3 hb₁4 hT_eq hT3 hb3 hd4 c3 hc3 hsz t₄ t₅ ht4c ht5c
      s_iso hs_in_b1 sm sLoc hsm_lt hsLoc_lt hb1_only_s hsm_spec
      H0 H4 H5 Hrest Vstar D4 D5 D0 rfl rfl rfl rfl rfl rfl rfl rfl
      hhd0_le hm4_le hm5_le hnot22 hnh_lt5 hord hvs_le (hlim4.trans (by split_ifs <;> omega))
      hout_ge hmax_od hmain hkeep
  · exact close_H3_case2A_extra L L3 T hL3_eq hL3_card hsize hlin hcov hMcore hW12
      b₁ hb₁L hb₁L3 hb₁4 hT_eq hT3 hb3 hd4 c3 hc3 hsz t₄ t₅ ht4c ht5c
      s_iso hs_in_b1 sm sLoc hsm_lt hsLoc_lt hb1_only_s hsm_spec
      H0 H4 H5 Hrest Vstar D4 D5 D0 rfl rfl rfl rfl rfl rfl rfl rfl
      hhd0_le hm4_le hm5_le hnot22 hnh_lt5 hord hvs_le hlim4 hlim5
      hout_ge hmax_od hmain hkeep

theorem close_H3_case2A_less (L L3 T : Finset (Finset (Fin 13)))
    (hL3_eq : L3 = L.filter fun b => 3 ≤ b.card)
    (hL3_card : L3.card = 11)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hMcore : E19Case2ACoreObstruction L L3)
    (hW12 : 12 ≤ (L3.biUnion id).card)
    (b₁ : Finset (Fin 13)) (hb₁L : b₁ ∈ L) (hb₁L3 : b₁ ∈ L3) (hb₁4 : b₁.card = 4)
    (hT_eq : T = L3.erase b₁) (hT3 : ∀ A ∈ T, A.card = 3)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (hd4 : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 4)
    (c3 : ↑T → Fin 6)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hsz : ∀ c : Fin 6, (Finset.univ.filter fun A : ↑T => c3 A = c).card = if c.val < 4 then 2 else 1)
    (t₄ t₅ : ↑T) (ht4c : c3 t₄ = 4) (ht5c : c3 t₅ = 5)
    (hP2b1 : (b₁.filter fun v => (L3.filter fun b => v ∈ b).card ≤ 2).card ≤ 1)
    (hm4_le : ((t₄.1 \ b₁).filter fun v => (L3.filter fun b => v ∈ b).card = 1).card ≤ 2)
    (hm5_le : ((t₅.1 \ b₁).filter fun v => (L3.filter fun b => v ∈ b).card = 1).card ≤ 2)
    (hnot22 : ¬ (((t₄.1 \ b₁).filter fun v => (L3.filter fun b => v ∈ b).card = 1).card = 2 ∧
      ((t₅.1 \ b₁).filter fun v => (L3.filter fun b => v ∈ b).card = 1).card = 2))
    (hfive : ¬ ((Finset.univ \ b₁).filter fun v => (L3.filter fun A => v ∈ A).card ≤ 1).card = 5)
    (hn : ((Finset.univ \ b₁).filter fun v => (L3.filter fun A => v ∈ A).card ≤ 1).card = 4)
    (hp : (∃ v ∈ b₁, (L3.filter fun A => v ∈ A).card = 2) ∧ ((t₄.1 \ b₁).filter fun v => (L3.filter fun A => v ∈ A).card = 1).card +
      ((t₅.1 \ b₁).filter fun v => (L3.filter fun A => v ∈ A).card = 1).card = 0) :
    False := by
  by_cases hord : ((t₄.1 \ b₁).filter fun v => (L3.filter fun b => v ∈ b).card = 1).card +
      (((t₄.1 \ b₁) \ t₅.1).filter fun v => (L3.filter fun b => v ∈ b).card = 2).card ≤
      ((t₅.1 \ b₁).filter fun v => (L3.filter fun b => v ∈ b).card = 1).card +
      (((t₅.1 \ b₁) \ t₄.1).filter fun v => (L3.filter fun b => v ∈ b).card = 2).card
  · exact close_H3_case2A_less_ord L L3 T hL3_eq hL3_card hsize hlin hcov hMcore hW12
      b₁ hb₁L hb₁L3 hb₁4 hT_eq hT3 hb3 hd4 c3 hc3 hsz t₄ t₅ ht4c ht5c hP2b1 hm4_le hm5_le hnot22 hord hfive hn hp
  · let sw : Fin 6 → Fin 6 := fun c => if c = 4 then 5 else if c = 5 then 4 else c
    have hsw_inv : ∀ c : Fin 6, sw (sw c) = c := fun c => by fin_cases c <;> decide
    have hsw_inj : Function.Injective sw := fun a b h => by have := congrArg sw h; rwa [hsw_inv, hsw_inv] at this
    refine close_H3_case2A_less_ord L L3 T hL3_eq hL3_card hsize hlin hcov hMcore hW12
      b₁ hb₁L hb₁L3 hb₁4 hT_eq hT3 hb3 hd4 (fun A => sw (c3 A))
      (fun A B hne hint => fun heq => hc3 A B hne hint (hsw_inj heq))
      (fun c => ?_) t₅ t₄ (by simp [sw, ht5c]) (by simp [sw, ht4c]) hP2b1 hm5_le hm4_le
      (fun ⟨h1, h2⟩ => hnot22 ⟨h2, h1⟩) (by omega) hfive hn (by simpa only [Nat.add_comm] using hp)
    have hfilt : (Finset.univ.filter fun A : ↑T => sw (c3 A) = c) = Finset.univ.filter fun A : ↑T => c3 A = sw c := by
      ext A; simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => by rw [← h, hsw_inv], fun h => by rw [h, hsw_inv]⟩
    rw [hfilt, hsz (sw c)]
    fin_cases c <;> decide

end E19H3Case2ALess

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro L L3 d ones hsize hlin hcov hMcore hL3 hW12 b hbL hb4 hb3 hd4
    c hc hsz t u ht hu hlow hdt hdu hnot nOutside hfive hn hp
  have hbL3 : b ∈ L3 := mem_filter.mpr ⟨hbL, by omega⟩
  have hT3 : ∀ A ∈ L3.erase b, A.card = 3 := by
    intro A hA
    obtain ⟨hne, hmem⟩ := mem_erase.mp hA
    exact le_antisymm (hb3 A (mem_filter.mp hmem).1 hne) (mem_filter.mp hmem).2
  have hfilter (z : ↑(L3.erase b)) :
      ((z.1 \ b).filter fun v => (L3.filter fun A => v ∈ A).card = 1) =
        z.1.filter fun v => (L3.filter fun A => v ∈ A).card = 1 := by
    ext v
    simp only [mem_filter, mem_sdiff]
    refine ⟨fun ⟨⟨hz, _⟩, hd⟩ => ⟨hz, hd⟩, fun ⟨hz, hd⟩ => ⟨⟨hz, ?_⟩, hd⟩⟩
    intro hvb
    have hzm := mem_erase.mp z.property
    have hz' : z.1 ∈ L3.filter (fun A => v ∈ A) := mem_filter.mpr ⟨hzm.2, hz⟩
    have hb' : b ∈ L3.filter (fun A => v ∈ A) := mem_filter.mpr ⟨hbL3, hvb⟩
    exact hzm.1 (Finset.card_le_one.mp (by omega) _ hz' _ hb')
  apply E19H3Case2ALess.close_H3_case2A_less L L3 (L3.erase b) rfl hL3 hsize hlin hcov
    hMcore hW12 b hbL hbL3 hb4 rfl hT3 hb3 hd4 c hc hsz t u ht hu hlow
  · simpa only [hfilter] using hdt
  · simpa only [hfilter] using hdu
  · simpa only [hfilter] using hnot
  · exact hfive
  · exact hn
  · simpa only [ones, hfilter] using hp
