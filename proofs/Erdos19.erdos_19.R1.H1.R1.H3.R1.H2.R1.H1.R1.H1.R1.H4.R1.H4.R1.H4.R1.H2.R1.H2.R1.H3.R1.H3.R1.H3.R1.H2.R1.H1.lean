import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1

/-! Case 2A with five low-degree points outside the four-set. -/

section
/- Engine lemmas for `BASE.R1.H2.R1.H3.R1.H3.R1.H3` (`|L_3| = 11`, sizes `[6,6,6,6,3,3]`). -/

open Finset
open scoped Classical
open E19H3Bal6Engine

namespace E19H3Proof

/-- Close `hMcore` directly at `k = 5` from a proper 5-coloring `c3` and matchings `N0` leaving
at most `8` residual pairs on `insert s_out b₁` and at most `7` outside `insert s_out b₁`. -/
theorem close_of_k5_star_precover (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (b₁ : Finset (Fin 13)) (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 5)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (N0 : Fin 5 → Finset (Finset (Fin 13)))
    (hN0_match : ∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hN0_disjB : ∀ A : ↑(L.filter fun b => 3 ≤ b.card), ∀ e ∈ N0 (c3 A), Disjoint A.1 e)
    (s_out : Fin 13)
    (hP8 : ∀ v : Fin 13,
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤ 8)
    (hP7 : ∀ v : Fin 13, v ∉ insert s_out b₁ →
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤ 7) :
    False := by
  obtain ⟨M, hML, _, _, hno⟩ := hMcore
  refine hno ⟨5, c3, N0, hc3, hN0_match, hN0_disjB, ?_, ?_⟩
  · intro v
    have hsub : (M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N0 ⊆
        (L.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N0 :=
      sdiff_subset_sdiff (filter_subset_filter _ hML) subset_rfl
    have := (card_le_card hsub).trans (hP8 v); omega
  · intro B hBT hBne
    have hBsub : B ⊆ insert s_out b₁ := fun v hv => by
      by_contra hnot
      have hvT := (mem_filter.mp (hBT hv)).2
      have hsub : (M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N0 ⊆
          (L.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N0 :=
        sdiff_subset_sdiff (filter_subset_filter _ hML) subset_rfl
      have := (card_le_card hsub).trans (hP7 v hnot); omega
    let E := (M.filter fun e => e.card = 2) \ univ.biUnion N0
    have hE2 : ∀ e ∈ E, e.card = 2 := fun e he => (mem_filter.mp (mem_sdiff.mp he).1).2
    have hstar : ∀ e ∈ E, e ⊆ insert s_out b₁ → s_out ∈ e := by
      intro e heE hesub
      by_contra hnot
      have heb1 : e ⊆ b₁ := fun x hx => by
        rcases mem_insert.mp (hesub hx) with rfl | hxb
        · exact absurd hx hnot
        · exact hxb
      have heL : e ∈ L := hML (mem_filter.mp (mem_sdiff.mp heE).1).1
      have he2 : e.card = 2 := hE2 e heE
      have hne : e ≠ b₁ := fun h => by rw [h] at he2; omega
      have hle := hlin e heL b₁ hb₁L hne
      rw [inter_eq_left.mpr heb1, he2] at hle; omega
    exact star_acyclic E hE2 (insert s_out b₁) s_out hstar B hBsub hBne

set_option maxHeartbeats 800000 in
/-- Close `hMcore` at `k = 7` when color `6` holds `b₁` and an isolated triple `t_iso`,
`N0 6 = ∅`, every vertex has `rem ≤ 6`, and every vertex in `(b₁ ∪ t_iso) \ {s}` has `rem ≤ 5`. -/
theorem close_of_k7_iso_precover (L : Finset (Finset (Fin 13)))
    (_hsize : ∀ a ∈ L, 2 ≤ a.card)
    (_hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (_hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (b₁ t_iso : Finset (Fin 13)) (_hb₁L : b₁ ∈ L) (_hb₁4 : b₁.card = 4)
    (_hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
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

/-- Ordinary Hall's Marriage Theorem for assigning each vertex `v ∈ G` to one free color `f v ∈ free v ⊆ Fin m`
respecting capacities `cap : Fin m → ℕ`. -/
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

/-- Universal `Fin 4` Hall sufficiency theorem: given sorted blocked counts `s 0 ≤ s 1 ≤ s 2 ≤ s 3`
for `G` (each vertex blocked in `≤ 2` colors of `Fin 4`) and explicit upper bounds `su : Fin 4 → ℕ`
with `s x ≤ su x` and `∀ x < y, min 4 (su x) ≤ cap_sum - cap x - cap y`, ordinary Hall holds! -/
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

/-- Linearity bound for two disjoint sets of triples in `L`. -/
lemma card_inter_color_classes_le (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (T : Finset (Finset (Fin 13))) (hTL : T ⊆ L)
    (C1 C2 : Finset (Finset (Fin 13))) (hC1 : C1 ⊆ T) (hC2 : C2 ⊆ T)
    (hdisj : Disjoint C1 C2) :
    (C1.biUnion id ∩ C2.biUnion id).card ≤ C1.card * C2.card := by
  have hsub : C1.biUnion id ∩ C2.biUnion id ⊆ (C1 ×ˢ C2).biUnion fun p => p.1 ∩ p.2 := by
    intro v hv
    obtain ⟨hv1, hv2⟩ := mem_inter.mp hv
    obtain ⟨A, hA, hvA⟩ := mem_biUnion.mp hv1
    obtain ⟨B, hB, hvB⟩ := mem_biUnion.mp hv2
    exact mem_biUnion.mpr ⟨(A, B), mem_product.mpr ⟨hA, hB⟩, mem_inter.mpr ⟨hvA, hvB⟩⟩
  calc (C1.biUnion id ∩ C2.biUnion id).card
      ≤ ((C1 ×ˢ C2).biUnion fun p => p.1 ∩ p.2).card := card_le_card hsub
    _ ≤ ∑ p ∈ C1 ×ˢ C2, (p.1 ∩ p.2).card := card_biUnion_le
    _ ≤ ∑ _p ∈ C1 ×ˢ C2, 1 := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨hp1, hp2⟩ := mem_product.mp hp
        exact hlin p.1 (hTL (hC1 hp1)) p.2 (hTL (hC2 hp2)) (fun h => disjoint_left.mp hdisj hp1 (h ▸ hp2))
    _ = C1.card * C2.card := by rw [sum_const, smul_eq_mul, mul_one, card_product]

/-- Sum of deficits `∑ v, (4 - d3 v) = 48 - 3 * T.card`. -/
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

/-- Deficit inside `b₁` is at least `12 - |T| + |{A ∈ T | Disjoint b₁ A}|` by linearity. -/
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

/-- If every `v ∈ G` has at least `2` free colors in `Fin 4`, then vertices blocked in both `x` and `y`
are disjoint from vertices blocked in any third color `z ∉ {x, y}`. -/
lemma card_pair_add_third_le (G : Finset (Fin 13)) (free : Fin 13 → Finset (Fin 4))
    (hfree2 : ∀ v ∈ G, 2 ≤ (free v).card)
    (x y z : Fin 4) (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) :
    (G.filter fun v => x ∉ free v ∧ y ∉ free v).card + (G.filter fun v => z ∉ free v).card ≤ G.card := by
  have hdisj : Disjoint (G.filter fun v => x ∉ free v ∧ y ∉ free v) (G.filter fun v => z ∉ free v) := by
    rw [disjoint_left]; intro v hv1 hv2
    obtain ⟨hvG, hnx, hny⟩ := mem_filter.mp hv1
    have hnz : z ∉ free v := (mem_filter.mp hv2).2
    have hsub : free v ⊆ univ \ ({x, y, z} : Finset (Fin 4)) := fun c hc => by
      refine mem_sdiff.mpr ⟨mem_univ c, fun hmem => ?_⟩
      simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact hnx hc
      · exact hny hc
      · exact hnz hc
    have h3 : ({x, y, z} : Finset (Fin 4)).card = 3 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [hzy.symm]
      · simp [hxy, hzx.symm]
    have hle := card_le_card hsub
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, h3] at hle
    have h2 := hfree2 v hvG
    omega
  rw [← card_union_of_disjoint hdisj]
  exact card_le_card (union_subset (filter_subset _ G) (filter_subset _ G))

/-- Extended `Fin 4` Hall sufficiency theorem allowing custom pair upper bounds `pub x y`. -/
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

/-- `Fin 3` Hall sufficiency theorem from singleton-free counts `q` and blocked counts `s`. -/
lemma hall1_3_of_bounds (G : Finset (Fin 13)) (free : Fin 13 → Finset (Fin 3)) (cap : Fin 3 → ℕ)
    (hfree1 : ∀ v ∈ G, (free v).Nonempty)
    (hq : ∀ t : Fin 3, (G.filter fun v => free v ⊆ {t}).card ≤ cap t)
    (hs : ∀ t : Fin 3, (G.filter fun v => t ∉ free v).card ≤ (cap 0 + cap 1 + cap 2) - cap t)
    (htot : G.card ≤ cap 0 + cap 1 + cap 2) :
    ∀ C : Finset (Fin 3), (G.filter fun v => free v ⊆ C).card ≤ ∑ c ∈ C, cap c := by
  intro C
  have hsum3 : ∑ c : Fin 3, cap c = cap 0 + cap 1 + cap 2 := by rw [Fin.sum_univ_three]
  have hcompl : (∑ c ∈ C, cap c) + (∑ c ∈ univ \ C, cap c) = cap 0 + cap 1 + cap 2 := by
    rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ C), hsum3]
  by_cases hC0 : C.card = 0
  · have hemp : G.filter (fun v => free v ⊆ C) = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro v hv
      obtain ⟨c, hc⟩ := hfree1 v (mem_filter.mp hv).1
      have hmem := (mem_filter.mp hv).2 hc
      rw [card_eq_zero.mp hC0] at hmem; exact notMem_empty c hmem
    rw [hemp, card_empty]; exact Nat.zero_le _
  · by_cases hC1 : C.card = 1
    · obtain ⟨t, rfl⟩ := card_eq_one.mp hC1
      rw [sum_singleton]; exact hq t
    · by_cases hC3 : C.card = 3
      · have hCu : C = univ := eq_univ_of_card C (by rw [Fintype.card_fin]; exact hC3)
        rw [hCu, hsum3]; exact (card_le_card (filter_subset _ G)).trans htot
      · have hC2 : C.card = 2 := by
          have : C.card ≤ 3 := (card_le_card (subset_univ C)).trans (by rw [card_univ, Fintype.card_fin])
          omega
        have hcomp1 : (univ \ C).card = 1 := by
          rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]; omega
        obtain ⟨x, hx⟩ := card_eq_one.mp hcomp1
        have hxnot : x ∉ C := (mem_sdiff.mp (hx.symm ▸ mem_singleton_self x)).2
        have hsub : G.filter (fun v => free v ⊆ C) ⊆ G.filter fun v => x ∉ free v := fun v hv =>
          mem_filter.mpr ⟨(mem_filter.mp hv).1, fun hxv => hxnot ((mem_filter.mp hv).2 hxv)⟩
        have hsum_c : ∑ c ∈ univ \ C, cap c = cap x := by rw [hx, sum_singleton]
        have h1 := (card_le_card hsub).trans (hs x); omega

/-- Exact size of `(C.biUnion id) \ b₁` for a pairwise-disjoint set `C` of triples in `L \ {b₁}`. -/
lemma card_biUnion_sdiff_b1 (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (b₁ : Finset (Fin 13)) (hb₁L : b₁ ∈ L)
    (C : Finset (Finset (Fin 13)))
    (hC_sub : ∀ A ∈ C, A ∈ L ∧ A ≠ b₁ ∧ A.card = 3)
    (hC_disj : ∀ A ∈ C, ∀ B ∈ C, A ≠ B → Disjoint A B) :
    (C.biUnion id \ b₁).card = 2 * C.card + (C.filter fun A => Disjoint b₁ A).card := by
  have heq : C.biUnion id \ b₁ = C.biUnion fun A => A \ b₁ := by
    ext v; simp only [mem_sdiff, mem_biUnion, id_eq]; tauto
  rw [heq, card_biUnion (fun A hA B hB hne => (hC_disj A hA B hB hne).mono sdiff_subset sdiff_subset)]
  have hterm : ∀ A ∈ C, (A \ b₁).card = 2 + if Disjoint b₁ A then 1 else 0 := by
    intro A hA
    obtain ⟨hAL, hAne, hA3⟩ := hC_sub A hA
    have hcard : (A \ b₁).card + (A ∩ b₁).card = 3 := by rw [card_sdiff_add_card_inter, hA3]
    have hle1 : (A ∩ b₁).card ≤ 1 := hlin A hAL b₁ hb₁L hAne
    split_ifs with hdj
    · have : A ∩ b₁ = ∅ := by rw [inter_comm]; exact disjoint_iff_inter_eq_empty.mp hdj
      rw [this, card_empty] at hcard; omega
    · have hne : (b₁ ∩ A).Nonempty := by
        rw [nonempty_iff_ne_empty]; intro he; exact hdj (disjoint_iff_inter_eq_empty.mpr he)
      have hpos : 0 < (A ∩ b₁).card := by rw [inter_comm]; exact card_pos.mpr hne
      omega
  rw [sum_congr rfl hterm, sum_add_distrib, sum_const, smul_eq_mul, mul_comm C.card 2, ← card_filter]

/-- Generic wrapper around `build_precover_dynamic_future` + `exists_staircase_enum` + `avail_lb_hit_n4_one`.
Also guarantees `N0 c = ∅` for every color `c` outside the range of `cols`. -/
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

/-- Fast power of `2` for small bit indices `t < 6`. -/
def pow2 (t : ℕ) : ℕ :=
  match t with
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | 4 => 16
  | 5 => 32
  | _ => 64

/-- Bit `t` of natural number `x` is set (uses GMP kernel primitives `div`/`mod`). -/
def bitOn (x t : ℕ) : Bool := (x / pow2 t) % 2 == 1

/-- Number of bits `< m` set in `x`. -/
def popcnt (m x : ℕ) : ℕ := (List.range m).countP fun t => bitOn x t

/-- Number of bits `q` with `t < q < m` set in `x`. -/
def futcnt (m t x : ℕ) : ℕ := (List.range m).countP fun q => decide (t < q) && bitOn x q

lemma popcnt_eq_card (m x : ℕ) :
    popcnt m x = (Finset.univ.filter fun t : Fin m => bitOn x t.1 = true).card := by
  unfold popcnt
  rw [List.countP_eq_length_filter]
  have hnodup : (List.range m).Nodup := List.nodup_range
  have h1 : ((List.range m).filter fun t => bitOn x t).length =
      ((List.range m).filter fun t => bitOn x t).toFinset.card :=
    (List.toFinset_card_of_nodup (hnodup.filter _)).symm
  rw [h1]
  refine Finset.card_bij (fun a ha => ⟨a, by
    rw [List.mem_toFinset, List.mem_filter, List.mem_range] at ha; exact ha.1⟩) ?_ ?_ ?_
  · intro a ha
    rw [List.mem_toFinset, List.mem_filter, List.mem_range] at ha
    exact mem_filter.mpr ⟨mem_univ _, ha.2⟩
  · intro a₁ _ a₂ _ h; exact congrArg Fin.val h
  · intro b hb
    refine ⟨b.1, ?_, Fin.ext rfl⟩
    rw [List.mem_toFinset, List.mem_filter, List.mem_range]
    exact ⟨b.2, (mem_filter.mp hb).2⟩

lemma futcnt_eq_card (m t x : ℕ) :
    futcnt m t x = (Finset.univ.filter fun q : Fin m => t < q.1 ∧ bitOn x q.1 = true).card := by
  unfold futcnt
  rw [List.countP_eq_length_filter]
  have hnodup : (List.range m).Nodup := List.nodup_range
  have h1 : ((List.range m).filter fun q => decide (t < q) && bitOn x q).length =
      ((List.range m).filter fun q => decide (t < q) && bitOn x q).toFinset.card :=
    (List.toFinset_card_of_nodup (hnodup.filter _)).symm
  rw [h1]
  refine Finset.card_bij (fun a ha => ⟨a, by
    rw [List.mem_toFinset, List.mem_filter, List.mem_range] at ha; exact ha.1⟩) ?_ ?_ ?_
  · intro a ha
    rw [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at ha
    exact mem_filter.mpr ⟨mem_univ _, ha.2⟩
  · intro a₁ _ a₂ _ h; exact congrArg Fin.val h
  · intro b hb
    refine ⟨b.1, ?_, Fin.ext rfl⟩
    rw [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨b.2, (mem_filter.mp hb).2⟩

/-- Combine `hi` vertices (with staircase margins leaving `cap_lo` residual capacity for margin-`2` vertices)
and a disjoint set `lo` of margin-`2` vertices of size `≤ cap_lo` into one valid staircase column. -/
lemma staircase_union_lo (Hi Lo : Finset (Fin 13)) (hdisj : Disjoint Hi Lo)
    (margin : Fin 13 → ℕ) (cap_lo : ℕ)
    (hlo_card : Lo.card ≤ cap_lo)
    (hlo_m2 : ∀ v ∈ Lo, 2 ≤ margin v)
    (hhi_0 : (Hi.filter fun v => margin v ≤ 0).card = 0)
    (hhi_1 : (Hi.filter fun v => margin v ≤ 1).card ≤ 1)
    (hhi_ge2 : ∀ b : ℕ, 2 ≤ b → (Hi.filter fun v => margin v ≤ b).card + cap_lo ≤ b) :
    ∀ b : ℕ, ((Hi ∪ Lo).filter fun v => margin v ≤ b).card ≤ b := by
  intro b
  rw [filter_union, card_union_of_disjoint (hdisj.mono (filter_subset _ _) (filter_subset _ _))]
  by_cases hb0 : b = 0
  · subst hb0
    have hlo0 : (Lo.filter fun v => margin v ≤ 0) = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro v hv
      have := hlo_m2 v (mem_filter.mp hv).1; have := (mem_filter.mp hv).2; omega
    rw [hhi_0, hlo0, card_empty]
  · by_cases hb1 : b = 1
    · subst hb1
      have hlo1 : (Lo.filter fun v => margin v ≤ 1) = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro v hv
        have := hlo_m2 v (mem_filter.mp hv).1; have := (mem_filter.mp hv).2; omega
      rw [hlo1, card_empty, add_zero]; exact hhi_1
    · have hb2 : 2 ≤ b := by omega
      have hlo_le : (Lo.filter fun v => margin v ≤ b).card ≤ cap_lo :=
        (card_le_card (filter_subset _ Lo)).trans hlo_card
      have := hhi_ge2 b hb2
      omega

/-- Soundness of bitmask-list schedule for `Fin r → Fin 13`: builds `N0` directly via
`build_precover_of_margin_counts`. -/
lemma build_precover_of_bitmask_fin (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (b₁ : Finset (Fin 13)) (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    {k m r : ℕ} (S : Fin k → Finset (Fin 13))
    (cols : Fin m → Fin k) (hcols_inj : Function.Injective cols)
    (sz : Fin m → ℕ) (hsz : ∀ t : Fin m, (S (cols t)).card ≤ sz t)
    (need : Fin 13 → ℕ)
    (vs : Fin r → Fin 13) (hvs_inj : Function.Injective vs)
    (hcov_need : ∀ v : Fin 13, 0 < need v → ∃ i : Fin r, vs i = v)
    (deg2_lb : Fin r → ℕ)
    (hdeg2 : ∀ i : Fin r, deg2_lb i + 2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => vs i ∈ b).card +
      (if vs i ∈ b₁ then 1 else 0) ≤ 12)
    (assign : Fin r → ℕ)
    (hfree : ∀ i : Fin r, ∀ t : Fin m, bitOn (assign i) t.1 = true → vs i ∉ S (cols t))
    (hneed_ok : ∀ i : Fin r, need (vs i) ≤ popcnt m (assign i))
    (hpos : ∀ i : Fin r, ∀ t : Fin m, bitOn (assign i) t.1 = true →
      sz t + (need (vs i) - 1 - futcnt m t.1 (assign i)) + 1 ≤ deg2_lb i)
    (hcnt : ∀ t : Fin m, ∀ b : ℕ, b < 14 →
      (Finset.univ.filter fun i : Fin r =>
        bitOn (assign i) t.1 = true ∧
        deg2_lb i - sz t - (need (vs i) - 1 - futcnt m t.1 (assign i)) ≤ b).card ≤ b) :
    ∃ N0 : Fin k → Finset (Finset (Fin 13)),
      (∀ c, N0 c ⊆ L.filter fun e => e.card = 2) ∧
      (∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ c, ∀ e ∈ N0 c, Disjoint e (S c)) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂)) ∧
      (∀ c, (∀ t : Fin m, cols t ≠ c) → N0 c = ∅) ∧
      (∀ v : Fin 13, need v ≤
        ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N0).card) := by
  let A : Fin m → Finset (Fin 13) := fun t =>
    (Finset.univ.filter fun i : Fin r => bitOn (assign i) t.1 = true).image vs
  have hmemA : ∀ (t : Fin m) (i : Fin r), vs i ∈ A t ↔ bitOn (assign i) t.1 = true := by
    intro t i
    simp only [A, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, hji⟩; rw [← hvs_inj hji]; exact hj
    · intro hi; exact ⟨i, hi, rfl⟩
  let margin : Fin m → Fin 13 → ℕ := fun t v =>
    if h : ∃ i : Fin r, vs i = v then
      deg2_lb h.choose - sz t - (need (vs h.choose) - 1 - futcnt m t.1 (assign h.choose))
    else 1
  have hmargin_eq : ∀ (t : Fin m) (i : Fin r),
      margin t (vs i) = deg2_lb i - sz t - (need (vs i) - 1 - futcnt m t.1 (assign i)) := by
    intro t i
    have hex : ∃ j : Fin r, vs j = vs i := ⟨i, rfl⟩
    simp only [margin, dif_pos hex]
    have hch : hex.choose = i := hvs_inj hex.choose_spec
    rw [hch]
  refine build_precover_of_margin_counts L hsize hlin hcov b₁ hb₁L hb₁4 hb3 S cols hcols_inj need A ?_ ?_ margin ?_ ?_
  · intro t v hv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    exact hfree i t (mem_filter.mp hi).2
  · intro v
    by_cases h0 : need v = 0
    · rw [h0]; exact Nat.zero_le _
    · obtain ⟨i, rfl⟩ := hcov_need v (by omega)
      have heq : (Finset.univ.filter fun t : Fin m => vs i ∈ A t) =
          (Finset.univ.filter fun t : Fin m => bitOn (assign i) t.1 = true) := by
        ext t; simp only [mem_filter, mem_univ, true_and, hmemA]
      rw [heq, ← popcnt_eq_card]
      exact hneed_ok i
  · intro t v hv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    have hbit : bitOn (assign i) t.1 = true := (mem_filter.mp hi).2
    have hfut : (Finset.univ.filter fun t' : Fin m => t.1 < t'.1 ∧ vs i ∈ A t').card =
        futcnt m t.1 (assign i) := by
      rw [futcnt_eq_card]
      congr 1; ext t'; simp only [mem_filter, mem_univ, true_and, hmemA]
    rw [hmargin_eq t i, hfut]
    have hp := hpos i t hbit
    have hd := hdeg2 i
    have hs := hsz t
    omega
  · intro t b
    by_cases hb14 : b < 14
    · have hcard : ((A t).filter fun v => margin t v ≤ b).card =
          (Finset.univ.filter fun i : Fin r =>
            bitOn (assign i) t.1 = true ∧
            deg2_lb i - sz t - (need (vs i) - 1 - futcnt m t.1 (assign i)) ≤ b).card := by
        refine Finset.card_bij (fun v hv => by
          have hvA : v ∈ A t := (mem_filter.mp hv).1
          exact (mem_image.mp hvA).choose) ?_ ?_ ?_
        · intro v hv
          have hvA : v ∈ A t := (mem_filter.mp hv).1
          have hmb : margin t v ≤ b := (mem_filter.mp hv).2
          have hspec := (mem_image.mp hvA).choose_spec
          refine mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hspec.1).2, ?_⟩
          rw [← hspec.2, hmargin_eq] at hmb; exact hmb
        · intro v₁ hv₁ v₂ hv₂ heq
          have h1 := (mem_image.mp (mem_filter.mp hv₁).1).choose_spec.2
          have h2 := (mem_image.mp (mem_filter.mp hv₂).1).choose_spec.2
          rw [← h1, ← h2, heq]
        · intro i hi
          obtain ⟨hbit, hle⟩ := (mem_filter.mp hi).2
          refine ⟨vs i, mem_filter.mpr ⟨(hmemA t i).mpr hbit, by rw [hmargin_eq]; exact hle⟩, ?_⟩
          exact hvs_inj (mem_image.mp ((hmemA t i).mpr hbit)).choose_spec.2
      rw [hcard]
      exact hcnt t b hb14
    · have h13 : ((A t).filter fun v => margin t v ≤ b).card ≤ 13 :=
        (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
      omega

end E19H3Proof
end

section
/- Blazing-fast verified witness lists for H3 Cases 1a, 1b, 0, and 4. -/

open Finset E19H3Proof

namespace E19H3SmallTables

def bOn (x t : ℕ) : Bool := Nat.beq (Nat.mod (Nat.div x (pow2 t)) 2) 1

def popM (m x : ℕ) : ℕ :=
  (if bOn x 0 then 1 else 0) + (if bOn x 1 then 1 else 0) +
  (if bOn x 2 then 1 else 0) + (if bOn x 3 then 1 else 0) +
  (if Nat.ble 5 m && bOn x 4 then 1 else 0) + (if Nat.ble 6 m && bOn x 5 then 1 else 0)

def futM (m t x : ℕ) : ℕ :=
  (if Nat.ble 1 m && Nat.ble (t + 1) 0 && bOn x 0 then 1 else 0) +
  (if Nat.ble 2 m && Nat.ble (t + 1) 1 && bOn x 1 then 1 else 0) +
  (if Nat.ble 3 m && Nat.ble (t + 1) 2 && bOn x 2 then 1 else 0) +
  (if Nat.ble 4 m && Nat.ble (t + 1) 3 && bOn x 3 then 1 else 0) +
  (if Nat.ble 5 m && Nat.ble (t + 1) 4 && bOn x 4 then 1 else 0) +
  (if Nat.ble 6 m && Nat.ble (t + 1) 5 && bOn x 5 then 1 else 0)

def checkOneVert (m : ℕ) (sz0 sz1 sz2 sz3 sz4 sz5 deg2 mask need x : ℕ) : Bool :=
  Nat.ble need (popM m x) &&
  (!bOn x 0 || (!bOn mask 0 && Nat.ble (sz0 + (need - 1 - futM m 0 x) + 1) deg2)) &&
  (!bOn x 1 || (!bOn mask 1 && Nat.ble (sz1 + (need - 1 - futM m 1 x) + 1) deg2)) &&
  (!bOn x 2 || (!bOn mask 2 && Nat.ble (sz2 + (need - 1 - futM m 2 x) + 1) deg2)) &&
  (!bOn x 3 || (!bOn mask 3 && Nat.ble (sz3 + (need - 1 - futM m 3 x) + 1) deg2)) &&
  (Nat.ble m 4 || !bOn x 4 || (!bOn mask 4 && Nat.ble (sz4 + (need - 1 - futM m 4 x) + 1) deg2)) &&
  (Nat.ble m 5 || !bOn x 5 || (!bOn mask 5 && Nat.ble (sz5 + (need - 1 - futM m 5 x) + 1) deg2))

def checkVerts (m sz0 sz1 sz2 sz3 sz4 sz5 : ℕ) : List (ℕ × ℕ × ℕ) → List ℕ → Bool
  | [], [] => true
  | (d, (msk, nd)) :: vs, x :: xs => checkOneVert m sz0 sz1 sz2 sz3 sz4 sz5 d msk nd x && checkVerts m sz0 sz1 sz2 sz3 sz4 sz5 vs xs
  | _, _ => false

def cntLe (m t szt b : ℕ) : List (ℕ × ℕ × ℕ) → List ℕ → ℕ
  | (d, (_, nd)) :: vs, x :: xs =>
    (if bOn x t && Nat.ble (d - szt - (nd - 1 - futM m t x)) b then 1 else 0) + cntLe m t szt b vs xs
  | _, _ => 0

def checkCol (m t szt : ℕ) (vs : List (ℕ × ℕ × ℕ)) (xs : List ℕ) : Bool :=
  Nat.ble (cntLe m t szt 0 vs xs) 0 && Nat.ble (cntLe m t szt 1 vs xs) 1 &&
  Nat.ble (cntLe m t szt 2 vs xs) 2 && Nat.ble (cntLe m t szt 3 vs xs) 3 &&
  Nat.ble (cntLe m t szt 4 vs xs) 4 && Nat.ble (cntLe m t szt 5 vs xs) 5 &&
  Nat.ble (cntLe m t szt 6 vs xs) 6 && Nat.ble (cntLe m t szt 7 vs xs) 7

def checkFast (m sz0 sz1 sz2 sz3 sz4 sz5 : ℕ) (vs : List (ℕ × ℕ × ℕ)) (xs : List ℕ) : Bool :=
  checkVerts m sz0 sz1 sz2 sz3 sz4 sz5 vs xs &&
  checkCol m 0 sz0 vs xs && checkCol m 1 sz1 vs xs && checkCol m 2 sz2 vs xs && checkCol m 3 sz3 vs xs &&
  (Nat.ble m 4 || checkCol m 4 sz4 vs xs) && (Nat.ble m 5 || checkCol m 5 sz5 vs xs)

def zipAll {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => f a b && zipAll f as bs
  | _, _ => false

def c1Type (i : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  match i with
  | 0 => (0, 0, 0, 4)
  | 1 => (1, 1, 16, 3)
  | 2 => (0, 1, 1, 3)
  | 3 => (0, 1, 2, 3)
  | 4 => (0, 1, 4, 3)
  | 5 => (0, 1, 8, 3)
  | 6 => (0, 2, 3, 2)
  | 7 => (0, 2, 5, 2)
  | 8 => (0, 2, 9, 2)
  | 9 => (0, 2, 6, 2)
  | 10 => (0, 2, 10, 2)
  | 11 => (0, 2, 12, 2)
  | _ => (0, 2, 0, 2)

def findS1 (idx : ℕ) : List ℕ → ℕ × ℕ
  | [] => (99, 99)
  | x :: xs =>
    let (ib, d, _, _) := c1Type x
    let (r0, r1) := findS1 (idx + 1) xs
    (if Nat.beq ib 0 && Nat.beq d 0 then idx else r0, if Nat.beq ib 0 && Nat.beq d 1 then idx else r1)

def remap1a (pid m : ℕ) : ℕ :=
  if Nat.beq pid 0 then m
  else (if bOn m 1 then 1 else 0) + (if bOn m 0 then 2 else 0) +
       (if bOn m 3 then 4 else 0) + (if bOn m 2 then 8 else 0) + (if bOn m 4 then 16 else 0)

def buildC1Verts (is1b : Bool) (pid : ℕ) (cfg : List ℕ) : List (ℕ × ℕ × ℕ) :=
  let (r0, r1) := findS1 4 cfg
  let sIdx := if Nat.ble r0 10 then r0 else if Nat.ble r1 10 then r1 else 0
  let mk (i deg2 m nd : ℕ) : ℕ × ℕ × ℕ := (deg2, if is1b then m else remap1a pid m, if Nat.beq i sIdx then nd - 1 else nd)
  let rec go (i : ℕ) : List ℕ → List (ℕ × ℕ × ℕ)
    | [] => []
    | x :: xs =>
      let (ib, d, m, _) := c1Type x
      let deg2 := 12 - 2*d - ib
      mk i deg2 m (deg2 - (if Nat.beq ib 1 then 8 else 7)) :: go (i + 1) xs
  let b2m := if is1b then 1 else 2
  [mk 0 10 1 3, mk 1 10 1 3, mk 2 10 b2m 3, mk 3 10 b2m 3] ++ go 4 cfg

def genC1B (a b : ℕ) : ℕ → List (List ℕ)
  | 0 => []
  | fuel + 1 =>
    let (iba, da, _, dfa) := c1Type a
    let (ibb, db', _, dfb) := c1Type b
    let rest := genC1B a (b + 1) fuel
    if Nat.ble (dfa + dfb) 6 && Nat.ble ((if Nat.beq iba 1 then 0 else dfa) + (if Nat.beq ibb 1 then 0 else dfb)) 4 &&
       Nat.ble ((if Nat.beq da 0 then 1 else 0) + (if Nat.beq db' 0 then 1 else 0)) 1 then [a, b] :: rest else rest

def genC1A (a : ℕ) : ℕ → List (List ℕ)
  | 0 => []
  | fuel + 1 => genC1B a a (12 - a) ++ genC1A (a + 1) fuel

def allC1 : List (List ℕ) :=
  [[], [0], [1], [2], [3], [4], [5], [6], [7], [8], [9], [10], [11]] ++ genC1A 0 12
def witC1aList : List (ℕ × List ℕ) :=
  [
    (0,[6,28,13,28]), (0,[14,28,21,28,27]), (0,[6,28,21,28,8]), (0,[14,28,21,28,24]),
    (0,[14,28,21,28,24]), (0,[14,28,21,28,24]), (0,[22,28,25,28,20]), (0,[6,28,13,28,16]),
    (0,[6,28,13,28,16]), (0,[6,28,13,28,16]), (0,[6,28,13,28,16]), (0,[6,28,13,28,16]),
    (0,[6,28,13,28,16]), (0,[18,28,21,28,4,8]), (0,[22,28,21,28,8,24]), (0,[22,28,21,28,8,24]),
    (0,[22,28,21,28,8,24]), (1,[21,28,22,28,8,24]), (0,[6,28,21,28,8,16]), (0,[6,28,21,28,8,16]),
    (0,[6,28,21,28,8,16]), (0,[6,28,21,28,8,16]), (0,[6,28,21,28,8,16]), (0,[6,28,21,28,8,16]),
    (0,[6,28,13,28,16,16]), (0,[6,28,13,28,16,16]), (0,[6,28,13,28,16,16]), (0,[6,28,13,28,16,16]),
    (0,[6,28,13,28,16,16]), (0,[6,28,13,28,16,16]), (0,[6,28,13,28,16,16]), (0,[6,28,13,28,16,16]),
    (0,[6,28,13,28,16,16]), (0,[6,28,13,28,16,16]), (0,[6,28,13,28,16,16]), (0,[6,28,13,28,16,16]),
    (0,[6,28,13,28,16,16]), (0,[6,28,13,28,16,16]), (0,[6,28,13,28,16,16]), (0,[6,28,13,28,16,16]),
    (0,[6,28,13,28,16,16]), (0,[6,28,13,28,16,16]), (0,[6,28,13,28,16,16]), (0,[6,28,13,28,16,16]),
    (0,[6,28,13,28,16,16])
  ]
def witC1bList : List (ℕ × List ℕ) :=
  [
    (0,[6,14,14,26]), (0,[14,14,22,26,30]), (0,[6,14,14,28,2]), (0,[14,14,22,26,20]),
    (0,[14,14,22,26,20]), (0,[14,14,22,26,24]), (0,[14,14,22,26,20]), (0,[6,14,14,26,16]),
    (0,[6,14,14,26,16]), (0,[6,14,14,26,16]), (0,[6,14,14,26,16]), (0,[6,14,14,26,16]),
    (0,[6,14,14,26,16]), (0,[6,14,22,28,2,8]), (0,[14,14,22,28,2,24]), (0,[14,14,22,28,2,24]),
    (0,[14,14,22,28,2,24]), (0,[14,22,22,26,8,20]), (0,[6,14,14,28,2,16]), (0,[6,14,14,28,2,16]),
    (0,[6,14,14,28,2,16]), (0,[6,14,14,28,2,16]), (0,[6,14,14,28,2,16]), (0,[6,14,14,28,2,16]),
    (0,[6,14,14,26,16,16]), (0,[6,14,14,26,16,16]), (0,[6,14,14,26,16,16]), (0,[6,14,14,26,16,16]),
    (0,[6,14,14,26,16,16]), (0,[6,14,14,26,16,16]), (0,[6,14,14,26,16,16]), (0,[6,14,14,26,16,16]),
    (0,[6,14,14,26,16,16]), (0,[6,14,14,26,16,16]), (0,[6,14,14,26,16,16]), (0,[6,14,14,26,16,16]),
    (0,[6,14,14,26,16,16]), (0,[6,14,14,26,16,16]), (0,[6,14,14,26,16,16]), (0,[6,14,14,26,16,16]),
    (0,[6,14,14,26,16,16]), (0,[6,14,14,26,16,16]), (0,[6,14,14,26,16,16]), (0,[6,14,14,26,16,16]),
    (0,[6,14,14,26,16,16])
  ]

def checkC1a (cfg : List ℕ) (w : ℕ × List ℕ) : Bool :=
  checkFast 5 9 9 6 6 4 0 (buildC1Verts false w.1 cfg) w.2
def checkC1b (cfg : List ℕ) (w : ℕ × List ℕ) : Bool :=
  checkFast 5 12 6 6 6 4 0 (buildC1Verts true 0 cfg) w.2

theorem allC1a_ok : zipAll checkC1a allC1 witC1aList = true := by decide +kernel
theorem allC1b_ok : zipAll checkC1b allC1 witC1bList = true := by decide +kernel

def c0Type (i : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  match i with
  | 0 => (0, 0, 0, 4)
  | 1 => (1, 1, 0, 3)
  | 2 => (0, 1, 1, 3)
  | 3 => (0, 1, 2, 3)
  | 4 => (0, 1, 4, 3)
  | 5 => (0, 1, 8, 3)
  | 6 => (0, 1, 16, 3)
  | 7 => (1, 2, 1, 2)
  | 8 => (1, 2, 2, 2)
  | 9 => (1, 2, 4, 2)
  | 10 => (1, 2, 8, 2)
  | 11 => (1, 2, 16, 2)
  | 12 => (0, 2, 3, 2)
  | 13 => (0, 2, 5, 2)
  | 14 => (0, 2, 9, 2)
  | 15 => (0, 2, 17, 2)
  | 16 => (0, 2, 6, 2)
  | 17 => (0, 2, 10, 2)
  | 18 => (0, 2, 18, 2)
  | 19 => (0, 2, 12, 2)
  | 20 => (0, 2, 20, 2)
  | 21 => (0, 2, 24, 2)
  | _ => (0, 2, 0, 2)

def remapC0 (pid m : ℕ) : ℕ :=
  if Nat.beq pid 0 then m
  else (if bOn m 3 then 1 else 0) + (if bOn m 2 then 2 else 0) +
       (if bOn m 1 then 4 else 0) + (if bOn m 0 then 8 else 0) + (if bOn m 4 then 16 else 0) + (if bOn m 5 then 32 else 0)

def findB1D1 (idx : ℕ) : List ℕ → ℕ
  | [] => 99
  | x :: xs => let (ib, d, _, _) := c0Type x; if Nat.beq ib 1 && Nat.beq d 1 then idx else findB1D1 (idx + 1) xs

def buildC0Verts (pid : ℕ) (cfg : List ℕ) : List (ℕ × ℕ × ℕ) :=
  let sIdx := findB1D1 0 cfg
  let hasS := Nat.ble sIdx 10
  let rec go (i : ℕ) : List ℕ → List (ℕ × ℕ × ℕ)
    | [] => []
    | x :: xs =>
      let (ib, d, m, _) := c0Type x
      (12 - 2*d - ib, remapC0 pid m, (6 - 2*d) - (if hasS && Nat.beq i sIdx then 1 else 0)) :: go (i + 1) xs
  [(10, 0, if hasS then 5 else 4), (10, 0, 5), (10, 0, 5)] ++ go 0 cfg

def cntBitC0 (t : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => (if bOn (c0Type x).2.2.1 t then 1 else 0) + cntBitC0 t xs

def canonC0 (cfg : List ℕ) : Bool :=
  let c0 := cntBitC0 0 cfg; let c1 := cntBitC0 1 cfg; let c2 := cntBitC0 2 cfg; let c3 := cntBitC0 3 cfg
  Nat.ble c0 c1 && Nat.ble c1 c2 && Nat.ble c2 c3

def genC0Step (next : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List (List ℕ)) (x td od nb nd0 nd1c4 : ℕ) : ℕ → List (List ℕ)
  | 0 => []
  | fuel + 1 =>
    let (ib, deg, m, df) := c0Type x
    let ntd := td + df
    let nod := od + if Nat.beq ib 1 then 0 else df
    let nnb := nb + ib
    let nnd0 := nd0 + if Nat.beq deg 0 then 1 else 0
    let nnd1c4 := nd1c4 + if Nat.beq ib 0 && Nat.beq deg 1 && bOn m 4 then 1 else 0
    let rest := genC0Step next (x + 1) td od nb nd0 nd1c4 fuel
    if Nat.ble ntd 9 && Nat.ble nod 6 && Nat.ble nnb 1 && Nat.ble nnd0 1 && Nat.ble nnd1c4 1 then
      (next x ntd nod nnb nnd0 nnd1c4).map (x :: ·) ++ rest
    else rest

def genC0_0 (_ _ _ _ _ _ : ℕ) : List (List ℕ) := [[]]
def genC0_1 (s td od nb nd0 nd1c4 : ℕ) : List (List ℕ) := [] :: genC0Step genC0_0 s td od nb nd0 nd1c4 (22 - s)
def genC0_2 (s td od nb nd0 nd1c4 : ℕ) : List (List ℕ) := [] :: genC0Step genC0_1 s td od nb nd0 nd1c4 (22 - s)
def genC0_3 (s td od nb nd0 nd1c4 : ℕ) : List (List ℕ) := [] :: genC0Step genC0_2 s td od nb nd0 nd1c4 (22 - s)
def genC0_4 (s td od nb nd0 nd1c4 : ℕ) : List (List ℕ) := [] :: genC0Step genC0_3 s td od nb nd0 nd1c4 (22 - s)

def allC0 : List (List ℕ) := (genC0_4 0 0 0 0 0 0).filter canonC0
def witC0List : List (ℕ × List ℕ) :=
  [
    (0,[51,55,61]), (0,[51,55,61,63]), (0,[62,61,55,63,19]), (0,[62,61,55,63,19,3]),
    (0,[62,61,55,63,19,3]), (0,[51,55,61,63,17,34]), (0,[51,55,61,63,17,36]), (0,[51,55,61,63,17,6]),
    (0,[51,55,61,63,17]), (0,[51,55,61,63,17,40]), (0,[51,55,61,63,17,34]), (0,[51,55,61,63,17,10]),
    (0,[51,55,61,63,17,6]), (0,[51,55,61,63,33]), (0,[51,55,61,63,33,18]), (0,[51,55,61,63,33,6]),
    (0,[51,55,61,63,3]), (0,[51,55,61,63,3]), (0,[62,61,55,19]), (0,[62,61,55,19,57,34]),
    (1,[62,59,55,35,53,60]), (0,[62,61,55,19,58,33]), (0,[62,61,55,19,57,34]), (0,[62,61,55,19,51]),
    (1,[61,59,55,35,54,60]), (1,[62,59,55,49,60,39]), (0,[62,61,55,35,51,48]), (0,[62,61,55,35,51,48]),
    (0,[62,61,55,49,51,34]), (0,[62,61,55,49,51,34]), (0,[62,59,55,49,39]), (0,[62,59,55,49,39,48]),
    (0,[62,59,55,56,39,33]), (0,[62,61,55,19,48,3]), (0,[62,61,55,19,48,33,34]), (0,[62,61,55,19,48,33,34]),
    (0,[62,61,55,19,48,33,34]), (0,[62,61,55,19,34,33]), (0,[62,61,55,19,34,33,48]), (0,[62,61,55,19,34,48,33]),
    (0,[62,61,55,19,48,33,34]), (0,[62,61,55,19,34,33]), (0,[62,61,55,19,34,33,48]), (0,[62,61,55,19,34,48,33]),
    (0,[62,61,55,19,34,33,48]), (0,[62,61,55,19,34,48,33]), (0,[62,61,55,19,34,33,48]), (0,[62,61,55,19,48,33,34]),
    (0,[62,61,55,19,34,48,33]), (0,[62,61,55,19,34,33,48]), (0,[62,61,55,19,34,48,33]), (0,[62,61,55,19,34,33,48]),
    (0,[62,61,55,19,33,48,34]), (0,[62,61,55,19,33,48,34]), (0,[62,61,55,19,33,34]), (0,[62,61,55,19,48,33,34]),
    (0,[62,61,55,19,33,34]), (0,[62,61,55,19,33,34,48]), (0,[62,61,55,19,33,48,34]), (0,[62,61,55,19,33,48,34]),
    (0,[62,61,55,19,33,34]), (0,[62,61,55,19,48,33,34]), (0,[62,61,55,19,33,34]), (0,[62,61,55,19,33,34,48]),
    (0,[62,61,55,19,33,48,34]), (0,[62,61,55,49,33,34,34]), (0,[62,61,55,19,3]), (0,[62,61,55,19,3,48]),
    (0,[62,61,55,19,33,34,48]), (0,[62,61,55,19,33,48,34]), (0,[62,61,55,19,48,33,34]), (0,[62,61,55,19,33,34]),
    (0,[62,61,55,19,48,33,34]), (0,[62,61,55,19,33,34]), (0,[62,61,55,49,33,34,34]), (0,[62,61,55,19,3]),
    (0,[62,61,55,19,33,34]), (0,[62,61,55,49,33,34,34]), (0,[51,55,61,30,17,34]), (0,[51,55,61,30,18,33]),
    (0,[51,55,61,30,18,33]), (0,[51,55,61,29,58,34]), (0,[51,55,61,57,54,34]), (0,[51,55,61,29,34,48]),
    (0,[51,55,61,29,34,48]), (0,[51,55,61,29,48,34]), (0,[51,55,61,29,34,48]), (0,[51,55,61,29,34,48]),
    (0,[51,55,61,29,48,34]), (0,[51,55,61,29,34,48]), (0,[51,55,61,29,18]), (0,[51,55,61,27,54]),
    (0,[51,55,61,43,54,48]), (0,[51,55,61,43,54,48]), (0,[51,55,61,51,54,40]), (0,[51,55,61,51,46,48]),
    (0,[51,55,61,27,36,48]), (0,[51,55,61,27,36,48]), (0,[51,55,61,27,48,36]), (0,[51,55,61,27,20]),
    (0,[51,55,61,27,36,48]), (0,[51,55,61,27,36,48]), (0,[51,55,61,27,48,36]), (0,[51,55,61,27,36,48]),
    (0,[51,55,61,27,48,36]), (0,[51,55,61,27,36,48]), (0,[51,55,61,51,40,36]), (0,[51,55,61,27,20]),
    (0,[51,55,61,27,36]), (0,[51,55,61,23]), (0,[51,55,61,51,54]), (0,[51,55,61,51,54,40]),
    (1,[51,55,61,30,60,34]), (0,[51,55,61,51,54,40]), (0,[51,55,61,51,46]), (0,[51,55,61,51,46,48]),
    (0,[51,55,61,51,46,48]), (1,[51,55,61,58,39,40]), (0,[51,55,61,23,40,48]), (0,[51,55,61,23,40,48]),
    (0,[51,55,61,23,40,48]), (0,[51,55,61,23,48,40]), (0,[51,55,61,23,24]), (0,[51,55,61,23,40,48]),
    (0,[51,55,61,23,40,48]), (0,[51,55,61,23,48,40]), (0,[51,55,61,23,40,48]), (0,[51,55,61,51,24,36]),
    (0,[51,55,61,23,48]), (0,[51,55,61,23,48,40]), (0,[51,55,61,39,48,48]), (0,[51,55,61,23,48,40]),
    (0,[51,55,61,51,48,36]), (0,[51,55,61,23,40]), (0,[51,55,61,23,40,48]), (0,[51,55,61,23,40,48]),
    (0,[51,55,61,51,36,40]), (0,[51,55,61,51,40,36]), (0,[51,55,61,23,24]), (0,[51,55,61,23,48]),
    (0,[51,55,61,23,40]), (0,[51,55,61,51,36]), (0,[51,55,61,15]), (0,[51,55,61,15,48,48]),
    (0,[51,55,61,15,48,48]), (0,[51,55,61,43,48,36]), (0,[51,55,61,15,48]), (0,[51,55,61,15,48,48]),
    (0,[51,55,61,15,48,48]), (0,[51,55,61,39,48,40]), (0,[51,55,61,43,48,36]), (0,[51,55,61,39,40]),
    (0,[51,55,61,39,40,48]), (0,[51,55,61,46,33,34]), (0,[51,55,61,15,48]), (0,[51,55,61,43,36]),
    (0,[51,55,61,18,9,36,48]), (0,[51,55,61,18,9,48,36]), (0,[51,55,61,18,9,36]), (0,[51,55,61,18,24,33,36]),
    (0,[51,55,61,18,5,48]), (0,[51,55,61,18,36,33,48]), (0,[51,55,61,18,5,48,40]), (0,[51,55,61,18,33,48,36]),
    (0,[51,55,61,18,5,40]), (0,[51,55,61,18,17,40,36]), (0,[51,55,61,18,5,48]), (0,[51,55,61,18,12,33,48]),
    (0,[51,55,61,18,9,48,36]), (0,[51,55,61,18,33,40,36]), (0,[51,55,61,17,12,34,48]), (0,[51,55,61,17,10,36,48]),
    (0,[51,55,61,17,10,48,36]), (0,[51,55,61,17,10,36]), (0,[51,55,61,17,24,34,36]), (0,[51,55,61,17,6,40,48]),
    (0,[51,55,61,17,6,48]), (0,[51,55,61,17,36,34,48]), (0,[51,55,61,17,6,48,40]), (0,[51,55,61,17,34,48,36]),
    (0,[51,55,61,17,6,40]), (0,[51,55,61,17,18,40,36]), (0,[51,55,61,17,6,48]), (0,[51,55,61,17,12,34,48]),
    (0,[51,55,61,17,10,48,36]), (0,[51,55,61,17,34,40,36]), (0,[51,55,61,17,24,34,36]), (0,[51,55,61,17,36,34,48]),
    (0,[51,55,61,17,20,34,40]), (0,[51,55,61,17,12,34,48]), (0,[51,55,61,17,18]), (0,[51,55,61,17,34,48]),
    (0,[51,55,61,20,33,34,48]), (0,[51,55,61,17,34,48,36]), (0,[51,55,61,17,18,40,36]), (0,[51,55,61,17,18,36]),
    (0,[51,55,61,17,48,34,36]), (0,[51,55,61,17,10,36]), (0,[51,55,61,17,40,34,36]), (0,[51,55,61,17,12,48,34]),
    (0,[51,55,61,17,12,48,34]), (0,[51,55,61,17,12,34]), (0,[51,55,61,17,24,34,36]), (0,[51,55,61,17,10,36,48]),
    (0,[51,55,61,17,10,48,36]), (0,[51,55,61,17,6,40,48]), (0,[51,55,61,17,18,40,36]), (0,[51,55,61,17,6,48]),
    (0,[51,55,61,17,34,36,48]), (0,[51,55,61,17,6,48,40]), (0,[51,55,61,17,34,48,36]), (0,[51,55,61,17,6,40]),
    (0,[51,55,61,17,6,40,48]), (0,[51,55,61,17,18,40,36]), (0,[51,55,61,17,6,48]), (0,[51,55,61,17,10,36,48]),
    (0,[51,55,61,17,10,48,36]), (0,[51,55,61,17,34,40,36]), (0,[51,55,61,17,24,36,34]), (0,[51,55,61,17,24,34,36]),
    (0,[51,55,61,17,20]), (0,[51,55,61,17,36,48,34]), (0,[51,55,61,17,36,48,10]), (0,[51,55,61,17,20,40,34]),
    (0,[51,55,61,17,20,34]), (0,[51,55,61,17,36,34,48]), (0,[51,55,61,17,36,48,34]), (0,[51,55,61,17,20,40,34]),
    (0,[51,55,61,17,20,34]), (0,[51,55,61,17,48,34,36]), (0,[51,55,61,17,12,48,34]), (0,[51,55,61,17,12,34]),
    (0,[51,55,61,17,40,34,36]), (0,[51,55,61,17,34,48,36]), (0,[51,55,61,17,18,36]), (0,[51,55,61,17,48,34,36]),
    (0,[51,55,61,17,40,34,36]), (0,[51,55,61,17,6]), (0,[51,55,61,17,34,36]), (0,[51,55,61,24,33,34,36]),
    (0,[51,55,61,17]), (0,[51,55,61,17,12,48,34]), (0,[51,55,61,17,12,18]), (0,[51,55,61,17,12,34,48]),
    (0,[51,55,61,17,12,48,34]), (0,[51,55,61,17,12,48,34]), (0,[51,55,61,17,12,34]), (0,[51,55,61,17,20,40,34]),
    (0,[51,55,61,17,10,48,36]), (0,[51,55,61,17,10,48,36]), (0,[51,55,61,17,10,20]), (0,[51,55,61,17,10,36,48]),
    (0,[51,55,61,17,18,36,40]), (0,[51,55,61,17,10,48,36]), (0,[51,55,61,17,10,36]), (0,[51,55,61,17,10,36,48]),
    (0,[51,55,61,17,18,40,36]), (0,[51,55,61,17,6,24]), (0,[51,55,61,17,6,40,48]), (0,[51,55,61,17,6,40,48]),
    (0,[51,55,61,17,6,48,40]), (0,[51,55,61,17,18,40,36]), (0,[51,55,61,17,34,36,48]), (0,[51,55,61,17,6,48,40]),
    (0,[51,55,61,17,6,40,48]), (0,[51,55,61,17,18,36,40]), (0,[51,55,61,17,6,24]), (0,[51,55,61,17,6,40,48]),
    (0,[51,55,61,17,10,48,36]), (0,[51,55,61,17,10,36,48]), (0,[51,55,61,17,6,48,40]), (0,[51,55,61,17,6,40,48]),
    (0,[51,55,61,17,34,36,40]), (0,[51,55,61,17,24]), (0,[51,55,61,17,40,48,6]), (0,[51,55,61,17,24,36,34]),
    (0,[51,55,61,17,24,36,34]), (0,[51,55,61,17,24,36,34]), (0,[51,55,61,17,24,34]), (0,[51,55,61,17,40,34,48]),
    (0,[51,55,61,17,24,34,36]), (0,[51,55,61,17,24,34,36]), (0,[51,55,61,17,24,6]), (0,[51,55,61,17,24,34,36]),
    (0,[51,55,61,17,20,34]), (0,[51,55,61,17,36,34,48]), (0,[51,55,61,17,20,34,40]), (0,[51,55,61,17,36,48,34]),
    (0,[51,55,61,17,20,10]), (0,[51,55,61,17,20,34,40]), (0,[51,55,61,17,20,40,34]), (0,[51,55,61,17,12,18]),
    (0,[51,55,61,17,12,34,48]), (0,[51,55,61,17,12,48,34]), (0,[51,55,61,17,12,48,34]), (0,[51,55,61,17,12,34]),
    (0,[51,55,61,17,36,40,34]), (0,[51,55,61,17,18]), (0,[51,55,61,17,34,48]), (0,[51,55,61,20,33,34,48]),
    (0,[51,55,61,17,34,48,40]), (0,[51,55,61,17,34,48,36]), (0,[51,55,61,17,18,40]), (0,[51,55,61,17,18,40,36]),
    (0,[51,55,61,17,18,36]), (0,[51,55,61,17,48,34,36]), (0,[51,55,61,17,10]), (0,[51,55,61,17,34,40,36]),
    (0,[51,55,61,17,10,36]), (0,[51,55,61,17,40,34,36]), (0,[51,55,61,17,6]), (0,[51,55,61,17,34,36]),
    (0,[51,55,61,48,33,34,36]), (0,[51,55,61,33]), (0,[51,55,61,33,12,18]), (0,[51,55,61,33,12,18,48]),
    (0,[51,55,61,33,12,48,34]), (0,[51,55,61,33,20,40,34]), (0,[51,55,61,33,10,20]), (0,[51,55,61,33,10,20,48]),
    (0,[51,55,61,33,10,48,36]), (0,[51,55,61,33,18,40,36]), (0,[51,55,61,33,6,24]), (0,[51,55,61,33,6,24,48]),
    (0,[51,55,61,33,18,24,36]), (0,[51,55,61,33,6,48,48]), (0,[51,55,61,33,6,48,40]), (0,[51,55,61,33,6,40,48]),
    (0,[51,55,61,33,18,36,40]), (0,[51,55,61,33,10,48,36]), (0,[51,55,61,33,6,48,48]), (0,[51,55,61,33,6,48,40]),
    (0,[51,55,61,33,6,40,48]), (0,[51,55,61,33,24,20,34]), (0,[51,55,61,33,24,18,36]), (0,[51,55,61,33,24,6]),
    (0,[51,55,61,33,24,34,36]), (0,[51,55,61,33,20,18]), (0,[51,55,61,33,20,34,48]), (0,[51,55,61,33,20,18,40]),
    (0,[51,55,61,33,20,48,34]), (0,[51,55,61,33,20,10]), (0,[51,55,61,33,20,40,34]), (0,[51,55,61,33,12,18]),
    (0,[51,55,61,33,12,18,48]), (0,[51,55,61,33,12,48,34]), (0,[51,55,61,33,36,40,34]), (0,[51,55,61,33,18]),
    (0,[51,55,61,33,18,48]), (0,[51,55,61,33,34,48,48]), (0,[51,55,61,33,18,48,36]), (0,[51,55,61,33,18,40,36]),
    (0,[51,55,61,33,18,36]), (0,[51,55,61,33,48,34,36]), (0,[51,55,61,33,10,36]), (0,[51,55,61,33,40,34,36]),
    (0,[51,55,61,33,6]), (0,[51,55,61,33,34,36]), (0,[51,55,61,40,33,34,36]), (0,[51,55,61,12,3]),
    (0,[51,55,61,12,3,48]), (0,[51,55,61,12,17,34]), (0,[51,55,61,12,33,34]), (0,[51,55,61,10,5]),
    (0,[51,55,61,10,5,48]), (0,[51,55,61,10,17,36]), (0,[51,55,61,10,33,36]), (0,[51,55,61,6,9]),
    (0,[51,55,61,6,9,48]), (0,[51,55,61,6,24,33]), (0,[51,55,61,6,17,48]), (0,[51,55,61,6,17,40]),
    (0,[51,55,61,6,9,48]), (0,[51,55,61,6,33,40]), (0,[51,55,61,6,24,33]), (0,[51,55,61,6,17,48]),
    (0,[51,55,61,6,17,40]), (0,[51,55,61,6,9,48]), (0,[51,55,61,9,20,18]), (0,[51,55,61,9,18,36]),
    (0,[51,55,61,9,6]), (0,[51,55,61,9,34,36]), (0,[51,55,61,5,18]), (0,[51,55,61,5,18,48]),
    (0,[51,55,61,5,18,40]), (0,[51,55,61,5,48,34]), (0,[51,55,61,5,10]), (0,[51,55,61,5,40,34]),
    (0,[51,55,61,5,18]), (0,[51,55,61,5,18,48]), (0,[51,55,61,5,48,34]), (0,[51,55,61,5,40,34]),
    (0,[51,55,61,3]), (0,[51,55,61,3,48]), (0,[51,55,61,3,48,48]), (0,[51,55,61,3,48,36]),
    (0,[51,55,61,3,40,36]), (0,[51,55,61,3,36]), (0,[51,55,61,17,34,36]), (0,[51,55,61,3,36]),
    (0,[51,55,61,9,34,36]), (0,[51,55,61,3]), (0,[51,55,61,3,36]), (0,[51,55,61,33,34,36])
  ]

def checkC0 (cfg : List ℕ) (w : ℕ × List ℕ) : Bool :=
  checkFast 6 6 6 6 6 3 0 (buildC0Verts w.1 cfg) w.2

set_option maxHeartbeats 800000 in
theorem allC0_ok : zipAll checkC0 allC0 witC0List = true := by decide +kernel

def c4Type (i : ℕ) : ℕ × ℕ × ℕ :=
  match i with
  | 0 => (0, 0, 4)
  | 1 => (1, 1, 3)
  | 2 => (1, 2, 3)
  | 3 => (1, 4, 3)
  | 4 => (1, 8, 3)
  | 5 => (1, 32, 3)
  | 6 => (2, 3, 2)
  | 7 => (2, 5, 2)
  | 8 => (2, 9, 2)
  | 9 => (2, 33, 2)
  | 10 => (2, 6, 2)
  | 11 => (2, 10, 2)
  | 12 => (2, 34, 2)
  | 13 => (2, 12, 2)
  | 14 => (2, 36, 2)
  | 15 => (2, 40, 2)
  | _ => (2, 0, 2)

def remapC4 (pid m : ℕ) : ℕ :=
  if Nat.beq pid 0 then m
  else (if bOn m 0 then 1 else 0) + (if bOn m 3 then 2 else 0) +
       (if bOn m 2 then 4 else 0) + (if bOn m 1 then 8 else 0) + (if bOn m 4 then 16 else 0) + (if bOn m 5 then 32 else 0)

def keyC4 (d m : ℕ) : ℕ := d * 4 + (if bOn m 5 then 0 else 2) + (if bOn m 0 then 0 else 1)

def findS4 (bestIdx bestKey i : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => bestIdx
  | (d, m) :: rest =>
    let k := keyC4 d m
    if Nat.ble (k + 1) bestKey then findS4 i k (i + 1) rest else findS4 bestIdx bestKey (i + 1) rest

def buildC4Verts (pid nb1 : ℕ) (cfg : List ℕ) : List (ℕ × ℕ × ℕ) :=
  let outs : List (ℕ × ℕ) := (1, 1) :: (1, 1) :: (cfg.map fun i => let (d, m, _) := c4Type i; (d, m))
  let sIdx := findS4 0 (keyC4 1 1) 0 outs
  let rec goB1 : ℕ → List (ℕ × ℕ × ℕ)
    | 0 => []
    | n + 1 => (9, 16, 2) :: goB1 n
  let rec goOut (i : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ × ℕ)
    | [] => []
    | (d, m) :: rest => (12 - 2*d, remapC4 pid m, (6 - 2*d) - (if Nat.beq i sIdx then 1 else 0)) :: goOut (i + 1) rest
  goB1 nb1 ++ goOut 0 outs

def cntBitC4 (t : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => (if bOn (c4Type x).2.1 t then 1 else 0) + cntBitC4 t xs

def canonC4 (cfg : List ℕ) : Bool :=
  let c1 := cntBitC4 1 cfg; let c2 := cntBitC4 2 cfg; let c3 := cntBitC4 3 cfg
  Nat.ble c1 c2 && Nat.ble c2 c3

def genC4Step (maxExt : ℕ) (next : ℕ → ℕ → ℕ → ℕ → ℕ → List (List ℕ)) (x ed nd0 nd1c5 c5 : ℕ) : ℕ → List (List ℕ)
  | 0 => []
  | fuel + 1 =>
    let (deg, m, df) := c4Type x
    let ned := ed + df
    let nnd0 := nd0 + if Nat.beq deg 0 then 1 else 0
    let nnd1c5 := nd1c5 + if Nat.beq deg 1 && bOn m 5 then 1 else 0
    let nc5 := c5 + if bOn m 5 then 1 else 0
    let rest := genC4Step maxExt next (x + 1) ed nd0 nd1c5 c5 fuel
    if Nat.ble ned maxExt && Nat.ble nnd0 1 && Nat.ble nnd1c5 1 && Nat.ble nc5 3 then
      (next x ned nnd0 nnd1c5 nc5).map (x :: ·) ++ rest
    else rest

def genC4_0 (_ _ _ _ _ : ℕ) : List (List ℕ) := [[]]
def genC4_1 (maxExt s ed nd0 nd1c5 c5 : ℕ) : List (List ℕ) := [] :: genC4Step maxExt genC4_0 s ed nd0 nd1c5 c5 (16 - s)
def genC4_2 (maxExt s ed nd0 nd1c5 c5 : ℕ) : List (List ℕ) := [] :: genC4Step maxExt (genC4_1 maxExt) s ed nd0 nd1c5 c5 (16 - s)
def genC4_3 (maxExt s ed nd0 nd1c5 c5 : ℕ) : List (List ℕ) := [] :: genC4Step maxExt (genC4_2 maxExt) s ed nd0 nd1c5 c5 (16 - s)
def genC4_4 (maxExt s ed nd0 nd1c5 c5 : ℕ) : List (List ℕ) := [] :: genC4Step maxExt (genC4_3 maxExt) s ed nd0 nd1c5 c5 (16 - s)

def allC4 : List (ℕ × List ℕ) :=
  ((genC4_4 8 0 0 0 0 0).filter canonC4).map (fun c => (0, c)) ++
  ((genC4_4 7 0 0 0 0 0).filter canonC4).map (fun c => (1, c)) ++
  ((genC4_4 6 0 0 0 0 0).filter canonC4).map (fun c => (2, c)) ++
  ((genC4_4 3 0 0 0 0 0).filter canonC4).map (fun c => (3, c))
def witC4List : List (ℕ × List ℕ) :=
  [
    (0,[14,30]), (0,[30,30,31]), (0,[30,30,31,54]), (0,[30,30,31,23]),
    (0,[30,30,31,23]), (0,[30,30,31,20,34]), (0,[30,30,31,18,6]), (0,[30,30,31,18,36]),
    (0,[30,30,31,18,6]), (0,[30,30,31,6]), (0,[30,30,31,6,18]), (0,[30,30,31,6,18]),
    (0,[30,30,31,6,48]), (0,[30,30,31,6,18]), (0,[30,30,31,6,18]), (0,[30,30,31,6,18]),
    (0,[30,30,31,6]), (0,[30,30,31,6,18]), (0,[30,30,31,6,18]), (0,[30,30,31,6,18]),
    (0,[30,30,31,48,6]), (0,[30,30,31,20,34]), (0,[30,30,31,36,18]), (0,[30,30,31,20,34]),
    (0,[30,30,31,18]), (0,[30,30,31,18,34]), (0,[30,30,31,18,6]), (0,[30,30,31,18,6]),
    (0,[30,30,31,6]), (0,[30,30,31,6,18]), (0,[14,30,54]), (0,[14,30,54,58]),
    (0,[14,30,54,58,48]), (0,[14,30,54,60,18]), (0,[14,30,54,58,48]), (0,[14,30,54,60,18]),
    (0,[14,30,54,57,18]), (0,[14,30,54,51,48]), (0,[14,30,54,51,48]), (0,[14,30,54,57,18]),
    (0,[14,30,54,51]), (0,[14,30,54,51,48]), (0,[14,30,54,51,48]), (0,[14,30,58,51,20]),
    (0,[14,30,54,51,48]), (0,[14,30,54,51,48]), (0,[14,30,58,53,18]), (0,[14,30,58,51,20]),
    (0,[30,30,54,19]), (0,[30,30,54,25,34]), (0,[30,30,60,7,18]), (0,[30,30,54,25,34]),
    (0,[30,30,60,7,18]), (0,[14,30,54,48,18]), (0,[14,30,54,18,48]), (0,[14,30,54,18,48]),
    (0,[14,30,54,48,18]), (0,[14,30,54,18]), (0,[14,30,54,18,48]), (0,[14,30,54,48,18]),
    (0,[14,30,54,18,48]), (0,[14,30,54,18,48]), (0,[14,30,54,48,18]), (0,[14,30,54,48,18]),
    (0,[14,30,54,18]), (0,[14,30,58,18,20]), (0,[14,30,54,18,48]), (0,[14,30,58,18,20]),
    (0,[14,30,54,48,18]), (0,[14,30,54,48,18]), (0,[14,30,54,48,18]), (0,[14,30,58,20,18]),
    (0,[14,30,54,18]), (0,[14,30,54,18,48]), (0,[14,30,54,48,18]), (0,[14,30,58,18,20]),
    (0,[14,30,54,18]), (0,[14,30,58,18,20]), (0,[14,30,53,58,18]), (0,[14,30,53,58,18]),
    (0,[14,30,57,54,18]), (0,[14,30,57,54,18]), (0,[14,30,57,54,18]), (0,[30,30,53,26,34]),
    (0,[14,30,53,18,18]), (0,[14,30,53,18,18]), (0,[14,30,53,18,18]), (0,[14,30,53,18,18]),
    (0,[14,30,53,18,18]), (0,[14,30,53,18]), (0,[14,30,53,18,18]), (0,[14,30,53,18,18]),
    (0,[14,30,53,18,18]), (0,[14,30,51,54]), (0,[14,30,51,54,48]), (0,[14,30,51,54,48]),
    (0,[14,30,57,54,18]), (0,[14,30,51,54,48]), (0,[14,30,58,51,20]), (0,[14,30,51,54,48]),
    (0,[14,30,57,54,18]), (0,[30,30,51,26,36]), (0,[30,30,51,26,36]), (0,[30,30,51,28,6]),
    (0,[14,30,51,20,18]), (0,[14,30,51,20,18]), (0,[14,30,51,6]), (0,[14,30,51,6,48]),
    (0,[14,30,51,18,20]), (0,[14,30,51,6,48]), (0,[14,30,51,18,20]), (0,[14,30,51,6,48]),
    (0,[14,30,51,18,20]), (0,[14,30,51,6,48]), (0,[14,30,51,18,20]), (0,[14,30,51,20]),
    (0,[14,30,51,20,18]), (0,[14,30,51,20,18]), (0,[14,30,51,20,18]), (0,[14,30,51,18,20]),
    (0,[14,30,51,6]), (0,[14,30,51,18,20]), (0,[14,30,23]), (0,[14,30,51,54]),
    (0,[14,30,51,54,48]), (0,[14,30,51,54,48]), (0,[14,54,51,54,24]), (0,[14,30,51,54,48]),
    (0,[14,30,51,54,48]), (0,[14,54,51,54,24]), (0,[14,58,51,54,20]), (0,[30,30,23,26]),
    (0,[30,30,23,28,34]), (0,[30,30,23,28,34]), (0,[30,30,39,28,18]), (0,[30,30,39,26,48]),
    (0,[30,30,23,28,34]), (0,[30,30,39,28,18]), (0,[30,30,39,28,18]), (0,[14,30,23,48,18]),
    (0,[14,30,23,48,18]), (0,[14,30,23,48,18]), (0,[14,30,23,18]), (0,[14,30,23,18,48]),
    (0,[14,30,23,48,18]), (0,[14,30,23,18,48]), (0,[14,30,51,18,20]), (0,[14,30,23,18,48]),
    (0,[14,30,23,48,18]), (0,[14,30,23,18]), (0,[14,30,23,18,48]), (0,[14,30,23,48,18]),
    (0,[14,30,23,18,48]), (0,[14,30,23,18,48]), (0,[14,30,23,48,18]), (0,[14,30,23,48,18]),
    (0,[14,30,23,18]), (0,[14,30,51,18,20]), (0,[14,30,23,18,48]), (0,[14,30,23,18,48]),
    (0,[14,30,51,20,18]), (0,[14,30,51,18,20]), (0,[14,30,23,48]), (0,[14,30,23,48,18]),
    (0,[14,30,23,48,18]), (0,[14,30,23,48,18]), (0,[14,30,23,48,18]), (0,[14,30,51,20,18]),
    (0,[14,30,51,20,18]), (0,[14,30,23,18]), (0,[14,30,23,18,48]), (0,[14,30,23,48,18]),
    (0,[14,30,23,48,18]), (0,[14,30,23,18]), (0,[14,30,51,18,20]), (0,[14,30,23,18]),
    (0,[14,30,51,18,20]), (0,[30,30,7]), (0,[30,30,7,48,18]), (0,[30,30,7,18,48]),
    (0,[30,30,7,18,48]), (0,[30,30,7,48,18]), (0,[30,30,7,18]), (0,[30,30,7,18,48]),
    (0,[30,30,7,48,18]), (0,[30,30,7,18,48]), (0,[30,30,7,18,48]), (0,[30,30,7,48,18]),
    (0,[30,30,7,48,18]), (0,[30,30,7,18]), (0,[30,30,25,6,18]), (0,[30,30,7,18,48]),
    (0,[30,30,25,6,18]), (0,[30,30,7,48,18]), (0,[30,30,7,48,18]), (0,[30,30,7,48,18]),
    (0,[30,30,19,20,34]), (0,[30,30,7,18]), (0,[30,30,7,18,48]), (0,[30,30,7,48,18]),
    (0,[30,30,25,18,6]), (0,[30,30,7,18]), (0,[30,30,25,6,18]), (0,[14,30,20,48,18,34]),
    (0,[14,30,20,18,34]), (0,[14,30,20,18,34,48]), (0,[14,30,20,34,48,18]), (0,[14,30,20,18,34,48]),
    (0,[14,30,20,34,48,18]), (0,[14,30,36,48,18,18]), (0,[14,30,20,18,48,34]), (0,[14,30,20,34,48,18]),
    (0,[14,30,20,34,18]), (0,[14,30,36,48,18,18]), (0,[14,30,20,18,34,48]), (0,[14,30,20,34,48,18]),
    (0,[14,30,20,34,18,48]), (0,[14,30,36,48,18,18]), (0,[14,30,20,18,48,34]), (0,[14,30,20,18,34]),
    (0,[14,30,20,18,34,48]), (0,[14,30,20,34,48,18]), (0,[14,30,20,34,48,18]), (0,[14,30,20,34,18]),
    (0,[14,30,36,48,18,18]), (0,[14,30,36,18,18,48]), (0,[14,30,20,18,34]), (0,[14,30,20,18,34,48]),
    (0,[14,30,36,18,48,18]), (0,[14,46,48,18,18,20]), (0,[14,30,20,48,34,18]), (0,[14,30,20,48,18,34]),
    (0,[14,30,20,48,34,18]), (0,[14,30,48,20,18,34]), (0,[14,30,20,18]), (0,[14,30,20,18,34]),
    (0,[14,30,20,18,34,48]), (0,[14,30,20,34,48,18]), (0,[14,30,36,48,18,18]), (0,[14,30,20,34,18]),
    (0,[14,30,36,48,18,18]), (0,[14,30,36,18,18]), (0,[14,46,48,18,18,20]), (0,[14,30,18,18,36,48]),
    (0,[14,30,18,18,36,48]), (0,[14,30,18,34,48,20]), (0,[14,30,18,18,36,48]), (0,[14,30,18,34,48,20]),
    (0,[14,30,34,48,18,20]), (0,[14,30,18,6]), (0,[14,30,18,6,48]), (0,[14,30,18,6,48,48]),
    (0,[14,30,18,34,48,20]), (0,[14,30,18,6,48,48]), (0,[14,30,18,6,48,48]), (0,[14,30,18,34,48,20]),
    (0,[14,30,18,6,48,48]), (0,[14,30,18,36,48,18]), (0,[14,30,18,34,48,20]), (0,[14,30,18,34,20]),
    (0,[14,30,34,48,18,20]), (0,[14,30,18,34,20,48]), (0,[14,30,34,48,18,20]), (0,[14,30,18,34,20,48]),
    (0,[14,30,34,48,18,20]), (0,[14,30,18,6,48,48]), (0,[14,30,18,34,48,20]), (0,[14,30,18,6,48]),
    (0,[14,30,18,6,48,48]), (0,[14,30,18,36,48,18]), (0,[14,30,18,34,48,20]), (0,[14,30,18,34,20]),
    (0,[14,30,18,34,20,48]), (0,[14,30,34,48,20,18]), (0,[14,30,18,6,48]), (0,[14,30,18,6,48,48]),
    (0,[14,30,18,34,48,20]), (0,[14,30,34,48,18,20]), (0,[14,30,18,34,20]), (0,[14,30,34,48,18,20]),
    (0,[14,30,34,18,20,48]), (0,[14,46,48,18,18,20]), (0,[14,30,18,6,48]), (0,[14,30,18,6,48,48]),
    (0,[14,30,34,18,48,20]), (0,[14,46,48,18,20,18]), (0,[14,30,34,18,48,20]), (0,[14,30,34,18,20]),
    (0,[14,46,48,18,18,20]), (0,[14,30,18,48,36,18]), (0,[14,30,34,48,18,20]), (0,[14,30,18,20]),
    (0,[14,30,18,20,48,34]), (0,[14,30,18,36,48,18]), (0,[14,30,18,48,20,34]), (0,[14,30,18,20,34]),
    (0,[14,30,18,20,34,48]), (0,[14,30,18,36,48,18]), (0,[14,30,34,48,18,20]), (0,[14,30,18,36,18]),
    (0,[14,30,34,48,18,20]), (0,[14,30,34,20,48,18]), (0,[14,30,34,20,18]), (0,[14,46,48,20,18,18]),
    (0,[14,30,18,34,48,20]), (0,[14,30,18,34,20]), (0,[14,30,34,48,18,20]), (0,[14,46,48,18,18,20]),
    (0,[14,30,18,6]), (0,[14,30,34,18,20]), (0,[14,46,48,18,18,20]), (0,[14,30,6]),
    (0,[14,30,6,18]), (0,[14,30,6,18,48]), (0,[14,30,6,18,48,48]), (0,[14,30,6,48,48,18]),
    (0,[14,30,6,18,48,48]), (0,[14,30,6,18,48,48]), (0,[14,30,6,48,48,18]), (0,[14,30,6,48,48,18]),
    (0,[14,30,6,48,18]), (0,[14,30,34,48,18,20]), (0,[14,30,6,48,18,48]), (0,[14,30,6,48,18,48]),
    (0,[14,30,34,48,20,18]), (0,[14,30,34,48,18,20]), (0,[14,30,6,18,48]), (0,[14,30,6,18,48,48]),
    (0,[14,30,6,18,48,48]), (0,[14,30,6,48,48,18]), (0,[14,30,6,48,48,18]), (0,[14,30,6,18,48,48]),
    (0,[14,30,6,48,48,18]), (0,[14,30,18,34,20,48]), (0,[14,30,34,48,20,18]), (0,[14,30,6,18,48]),
    (0,[14,30,6,18,48,48]), (0,[14,30,6,48,48,18]), (0,[14,30,6,48,48,18]), (0,[14,30,6,48,18]),
    (0,[14,30,36,48,18,18]), (0,[14,30,34,48,18,20]), (0,[14,30,6,48,18]), (0,[14,30,34,48,18,20]),
    (0,[14,30,6,18]), (0,[14,30,34,18,20]), (0,[14,46,48,18,18,20]), (0,[14,30,34,18,20,48]),
    (0,[14,30,34,18,20,48]), (0,[14,46,48,18,20,18]), (0,[14,46,48,18,18,20]), (0,[14,30,6,18,48]),
    (0,[14,30,6,18,48,48]), (0,[14,30,34,18,48,20]), (0,[14,30,6,18,48,48]), (0,[14,30,34,20,48,18]),
    (0,[14,30,34,18,20,48]), (0,[14,46,48,18,20,18]), (0,[14,30,6,18,48]), (0,[14,30,6,18,48,48]),
    (0,[14,30,34,20,48,18]), (0,[14,30,34,18,48,20]), (0,[14,30,34,20,18]), (0,[14,46,48,18,18,20]),
    (0,[14,30,34,18,20]), (0,[14,46,48,18,18,20]), (0,[14,30,6,48]), (0,[14,30,6,48,48,18]),
    (0,[14,30,6,48,48,18]), (0,[14,30,6,48,48,18]), (0,[14,30,18,48,20,34]), (0,[14,30,6,48,18]),
    (0,[14,30,6,48,18,48]), (0,[14,30,6,48,48,18]), (0,[14,30,34,48,18,20]), (0,[14,30,6,48,18]),
    (0,[14,30,34,48,18,20]), (0,[14,30,6,48,18]), (0,[14,30,6,48,18,48]), (0,[14,30,6,48,48,18]),
    (0,[14,30,6,48,48,18]), (0,[14,30,6,48,18]), (0,[14,30,36,48,18,18]), (0,[14,30,34,48,18,20]),
    (0,[14,30,18,20,34]), (0,[14,30,18,20,34,48]), (0,[14,30,34,20,48,18]), (0,[14,30,34,20,48,18]),
    (0,[14,30,34,20,18]), (0,[14,46,48,20,18,18]), (0,[14,30,6,18]), (0,[14,30,6,18,48]),
    (0,[14,30,6,18,48,48]), (0,[14,30,6,48,48,18]), (0,[14,30,6,48,48,18]), (0,[14,30,6,48,18]),
    (0,[14,30,34,48,18,20]), (0,[14,30,6,48,18]), (0,[14,30,34,48,18,20]), (0,[14,30,6,18]),
    (0,[14,46,48,18,18,20]), (0,[14,30,34,18,20]), (0,[14,46,48,18,18,20]), (0,[14,30,6,18]),
    (0,[14,30,34,18,20]), (0,[14,46,48,18,18,20]), (0,[14,30,6]), (0,[14,30,6,18]),
    (0,[14,46,18,18,20]), (0,[14,46,18,18,20,48]), (0,[14,46,18,18,48,20]), (0,[14,30,6,18,48,48]),
    (0,[14,46,18,20,48,18]), (0,[14,46,18,18,20,48]), (0,[14,30,6,18,48]), (0,[14,30,6,18,48,48]),
    (0,[14,46,18,18,48,20]), (0,[14,46,18,18,20]), (0,[14,30,6,48,48,18]), (0,[14,30,6,48,48,18]),
    (0,[14,30,6,48,18]), (0,[14,46,18,48,18,20]), (0,[14,30,6,48,18]), (0,[14,30,6,48,18,48]),
    (0,[14,30,6,48,48,18]), (0,[14,30,6,48,48,18]), (0,[14,30,6,48,18]), (0,[14,46,18,48,18,20]),
    (0,[14,30,18,20,34]), (0,[14,30,18,20,34,48]), (0,[14,46,18,20,48,18]), (0,[14,30,6,18]),
    (0,[14,30,6,18,48]), (0,[14,30,6,18,48,48]), (0,[14,30,6,48,48,18]), (0,[14,46,18,48,18,20]),
    (0,[14,30,6,48,18]), (0,[14,46,18,48,18,20]), (0,[14,46,18,18,20]), (0,[14,30,6,18]),
    (0,[14,46,18,18,20]), (0,[14,30,48,48,6,18]), (0,[14,30,48,20,18]), (0,[14,30,48,20,18,34]),
    (0,[14,30,48,20,34,18]), (0,[14,30,48,36,18,18]), (0,[14,30,48,20,34,18]), (0,[14,30,48,18,34,20]),
    (0,[14,30,48,18,6]), (0,[14,30,48,34,18,20]), (0,[14,46,48,18,18,20]), (0,[14,30,48,6]),
    (0,[14,30,48,6,18]), (0,[14,46,48,18,18,20]), (0,[14,30,20,48,18,34]), (0,[14,30,20,48,34,18]),
    (0,[14,30,36,48,18,18]), (0,[14,30,48,20,18,34]), (0,[14,30,48,20,34,18]), (0,[14,30,20,18]),
    (0,[14,30,20,18,34]), (0,[14,30,20,18,34,48]), (0,[14,30,20,34,48,18]), (0,[14,30,20,34,48,18]),
    (0,[14,30,20,34,18]), (0,[14,30,36,48,18,18]), (0,[14,30,20,34,18]), (0,[14,30,36,48,18,18]),
    (0,[14,30,20,18]), (0,[14,46,48,18,18,20]), (0,[14,30,36,18,18]), (0,[14,46,48,18,18,20]),
    (0,[14,54,20,24,18,34]), (0,[14,30,20,18]), (0,[14,30,20,18,34]), (0,[14,30,20,18,34,48]),
    (0,[14,30,20,34,48,18]), (0,[14,46,20,48,18,18]), (0,[14,30,20,34,18]), (0,[14,46,20,48,18,18]),
    (0,[14,46,20,18,18]), (0,[14,30,18]), (0,[14,30,18,18]), (0,[14,30,18,18,48]),
    (0,[14,30,18,34,48,48]), (0,[14,30,18,34,48,20]), (0,[14,30,34,48,18,20]), (0,[14,30,18,34,20]),
    (0,[14,30,34,48,18,20]), (0,[14,30,34,18,20]), (0,[14,46,48,18,18,20]), (0,[14,30,18,6]),
    (0,[14,30,34,18,20]), (0,[14,46,48,18,18,20]), (0,[14,30,18,6]), (0,[14,46,18,18,20]),
    (0,[14,30,6]), (0,[14,30,6,18]), (0,[14,46,18,18,20]), (0,[6,14,30]),
    (0,[6,30,30,31]), (0,[6,30,30,55,58]), (0,[6,30,30,31,51]), (0,[6,30,54,31,27]),
    (0,[6,30,30,31,18]), (0,[6,30,30,31,18]), (0,[6,30,30,31,18]), (0,[6,30,30,31,18]),
    (0,[6,14,30,58]), (0,[6,14,54,58,60]), (0,[6,14,30,60,51]), (0,[6,30,30,60,19]),
    (0,[6,14,30,58,48,48]), (0,[6,14,30,58,48,48]), (0,[6,14,30,58,48,48]), (0,[6,14,30,60,48,18]),
    (0,[6,14,30,58,48]), (0,[6,14,30,58,48,48]), (0,[6,14,30,60,48,18]), (0,[6,14,30,58,48,48]),
    (0,[6,14,30,58,48,48]), (0,[6,14,30,60,48,18]), (0,[6,14,30,60,48,18]), (0,[6,14,30,60,18]),
    (0,[6,14,54,60,18,24]), (0,[6,14,30,60,18,48]), (0,[6,14,54,60,24,18]), (0,[6,14,30,60,48,18]),
    (0,[6,14,30,58,48,48]), (0,[6,14,30,60,48,18]), (0,[6,14,54,58,24,48]), (0,[6,14,30,58,48]),
    (0,[6,14,30,58,48,48]), (0,[6,14,30,60,48,18]), (0,[6,14,54,60,24,18]), (0,[6,14,30,60,18]),
    (0,[6,14,58,60,18,20]), (0,[6,14,30,57,18,48]), (0,[6,14,30,57,48,18]), (0,[6,14,30,57,18,48]),
    (0,[6,14,30,57,48,18]), (0,[6,14,30,57,18,48]), (0,[6,14,30,57,18]), (0,[6,14,30,57,18,48]),
    (0,[6,14,30,57,48,18]), (0,[6,14,54,57,24,18]), (0,[6,14,58,57,54]), (0,[6,14,30,51,48,48]),
    (0,[6,14,30,57,48,18]), (0,[6,14,30,51,48]), (0,[6,14,30,51,48,48]), (0,[6,14,30,57,48,18]),
    (0,[6,14,30,51,48,48]), (0,[6,14,54,51,48,24]), (0,[6,14,30,51,48,48]), (0,[6,14,30,57,48,18]),
    (0,[6,14,30,57,18,48]), (0,[6,14,54,57,24,18]), (0,[6,14,30,51,48]), (0,[6,14,30,51,48,48]),
    (0,[6,14,30,57,48,18]), (0,[6,14,54,57,24,18]), (0,[6,14,30,57,48,18]), (0,[6,14,30,57,18]),
    (0,[6,14,58,57,18,20]), (0,[6,14,30,51]), (0,[6,14,60,51,54]), (0,[6,30,30,51,28]),
    (0,[6,14,30,51,48,48]), (0,[6,14,30,51,48,48]), (0,[6,14,54,51,48,24]), (0,[6,14,30,51,48]),
    (0,[6,14,30,51,48,48]), (0,[6,14,54,51,48,24]), (0,[6,14,30,51,48,48]), (0,[6,14,54,51,48,24]),
    (0,[6,14,30,51,48,48]), (0,[6,14,58,51,24,20]), (0,[6,14,30,51,48]), (0,[6,14,30,51,48,48]),
    (0,[6,14,54,51,48,24]), (0,[6,14,30,51,48,48]), (0,[6,14,30,51,48,48]), (0,[6,14,54,51,48,24]),
    (0,[6,14,58,51,48,20]), (0,[6,14,54,51,24]), (0,[6,14,58,51,20,24]), (0,[6,14,54,51,24,48]),
    (0,[6,14,54,51,24,48]), (0,[6,14,58,51,20,24]), (0,[6,14,58,51,24,20]), (0,[6,14,30,51,48]),
    (0,[6,14,30,51,48,48]), (0,[6,14,58,51,24,20]), (0,[6,14,30,51,48,48]), (0,[6,14,54,51,48,24]),
    (0,[6,14,54,51,24,48]), (0,[6,14,58,51,20,24]), (0,[6,14,30,51,48]), (0,[6,14,30,51,48,48]),
    (0,[6,14,54,51,48,24]), (0,[6,14,58,51,48,20]), (0,[6,14,54,51,24]), (0,[6,14,58,51,24,20]),
    (0,[6,14,58,51,20]), (0,[6,14,60,51,18,20]), (0,[6,30,30,19]), (0,[6,30,30,25,48,34]),
    (0,[6,30,30,25,34,48]), (0,[6,30,30,25,34,48]), (0,[6,30,46,25,48,18]), (0,[6,30,30,19,48]),
    (0,[6,30,30,25,34,48]), (0,[6,30,46,25,48,18]), (0,[6,30,30,25,34,48]), (0,[6,30,30,25,34,48]),
    (0,[6,30,46,25,48,18]), (0,[6,30,46,25,48,18]), (0,[6,30,30,25,18]), (0,[6,30,60,7,18,24]),
    (0,[6,30,46,25,18,48]), (0,[6,30,60,7,24,18]), (0,[6,30,46,25,48,18]), (0,[6,30,30,25,48,34]),
    (0,[6,30,46,25,48,18]), (0,[6,30,54,25,24,34]), (0,[6,30,30,19,48]), (0,[6,30,30,25,34,48]),
    (0,[6,30,46,25,48,18]), (0,[6,30,60,7,24,18]), (0,[6,30,30,25,18]), (0,[6,30,60,11,18,20]),
    (0,[6,14,30,48,18,48]), (0,[6,14,30,48,48,18]), (0,[6,14,30,48,18,48]), (0,[6,14,30,48,48,18]),
    (0,[6,14,30,48,18,48]), (0,[6,14,30,48,18]), (0,[6,14,30,48,18,48]), (0,[6,14,30,48,48,18]),
    (0,[6,14,54,48,24,18]), (0,[6,14,30,18,48]), (0,[6,14,30,18,48,48]), (0,[6,14,30,48,48,18]),
    (0,[6,14,30,18,48,48]), (0,[6,14,54,18,48,24]), (0,[6,14,30,18,48,48]), (0,[6,14,30,48,48,18]),
    (0,[6,14,30,48,18,48]), (0,[6,14,54,48,24,18]), (0,[6,14,30,18,48]), (0,[6,14,30,18,48,48]),
    (0,[6,14,30,48,48,18]), (0,[6,14,54,48,24,18]), (0,[6,14,30,48,48,18]), (0,[6,14,30,48,18]),
    (0,[6,14,58,24,18,20]), (0,[6,14,30,18]), (0,[6,14,30,18,48]), (0,[6,14,30,18,48,48]),
    (0,[6,14,30,48,48,18]), (0,[6,14,30,18,48,48]), (0,[6,14,30,18,48,48]), (0,[6,14,30,48,48,18]),
    (0,[6,14,30,48,48,18]), (0,[6,14,30,48,18]), (0,[6,14,54,48,18,24]), (0,[6,14,30,48,18,48]),
    (0,[6,14,30,48,18,48]), (0,[6,14,54,48,18,24]), (0,[6,14,54,48,24,18]), (0,[6,14,30,18,48]),
    (0,[6,14,30,18,48,48]), (0,[6,14,30,48,48,18]), (0,[6,14,30,18,48,48]), (0,[6,14,30,48,48,18]),
    (0,[6,14,54,18,24,48]), (0,[6,14,54,48,24,18]), (0,[6,14,30,18,48]), (0,[6,14,30,18,48,48]),
    (0,[6,14,30,48,48,18]), (0,[6,14,30,48,48,18]), (0,[6,14,30,48,18]), (0,[6,14,54,48,24,18]),
    (0,[6,14,30,48,18]), (0,[6,14,58,48,18,20]), (0,[6,14,30,18]), (0,[6,14,54,18,24]),
    (0,[6,14,58,18,20,24]), (0,[6,14,54,18,24,48]), (0,[6,14,58,18,24,20]), (0,[6,14,54,24,48,18]),
    (0,[6,14,30,18,48,48]), (0,[6,14,54,18,48,24]), (0,[6,14,54,18,24,48]), (0,[6,14,30,18,48]),
    (0,[6,14,30,18,48,48]), (0,[6,14,54,24,48,18]), (0,[6,14,58,18,24,20]), (0,[6,14,54,24,18]),
    (0,[6,14,58,24,18,20]), (0,[6,14,30,48,48,18]), (0,[6,14,30,48,48,18]), (0,[6,14,30,48,18]),
    (0,[6,14,58,24,18,20]), (0,[6,14,30,48,18]), (0,[6,14,30,48,18,48]), (0,[6,14,30,48,48,18]),
    (0,[6,14,30,48,48,18]), (0,[6,14,30,48,18]), (0,[6,14,54,48,24,18]), (0,[6,14,54,24,18]),
    (0,[6,14,54,24,18,48]), (0,[6,14,54,24,48,18]), (0,[6,14,58,20,24,18]), (0,[6,14,30,18]),
    (0,[6,14,30,18,48]), (0,[6,14,30,18,48,48]), (0,[6,14,30,48,48,18]), (0,[6,14,54,48,24,18]),
    (0,[6,14,30,48,18]), (0,[6,14,58,48,18,20]), (0,[6,14,54,24,18]), (0,[6,14,58,24,18,20]),
    (0,[6,14,30,18]), (0,[6,14,58,18,20]), (0,[6,14,60,18,18,20]), (0,[6,6,14,58]),
    (0,[6,6,30,58,31]), (0,[6,6,30,58,31,48]), (0,[6,6,30,58,55,24]), (0,[6,6,30,58,31,48]),
    (0,[6,6,30,60,59,18]), (0,[6,6,14,58,60]), (0,[6,6,50,58,60,60]), (0,[6,6,26,58,60,53]),
    (0,[6,6,54,58,60,25]), (0,[6,6,14,58,60,48]), (0,[6,6,22,58,60,24]), (0,[6,6,14,58,60,48]),
    (0,[6,6,26,60,60,18]), (0,[6,6,14,58,57,48]), (0,[6,6,26,60,57,54]), (0,[6,6,14,58,57,48]),
    (0,[6,6,14,58,57,48]), (0,[6,6,14,60,57,18]), (0,[6,6,14,60,51]), (0,[6,6,56,60,51,54]),
    (0,[6,6,58,58,53,28]), (0,[6,6,14,60,51,24]), (0,[6,6,14,60,51,48]), (0,[6,6,14,60,51,24]),
    (0,[6,6,14,60,51,24]), (0,[6,6,14,60,51,48]), (0,[6,6,14,60,51,24]), (0,[6,6,26,60,53,18]),
    (0,[6,6,30,58,25]), (0,[6,6,30,58,25,48]), (0,[6,6,30,60,19,24]), (0,[6,6,30,58,25,48]),
    (0,[6,6,30,60,25,18]), (0,[6,6,14,58,24,48,48]), (0,[6,6,14,60,24,48,18]), (0,[6,6,14,58,24,48,48]),
    (0,[6,6,14,58,48,48,24]), (0,[6,6,14,58,48,24,48]), (0,[6,6,14,58,24,48]), (0,[6,6,14,58,24,48,48]),
    (0,[6,6,14,60,24,48,18]), (0,[6,6,14,60,48,24,18]), (0,[6,6,14,58,24,48]), (0,[6,6,14,58,24,48,48]),
    (0,[6,6,14,58,48,48,24]), (0,[6,6,14,58,24,48,48]), (0,[6,6,14,58,48,48,24]), (0,[6,6,14,58,24,48,48]),
    (0,[6,6,14,60,24,48,18]), (0,[6,6,14,58,48,24,48]), (0,[6,6,14,60,48,24,18]), (0,[6,6,14,58,24,48]),
    (0,[6,6,14,58,24,48,48]), (0,[6,6,14,60,24,48,18]), (0,[6,6,14,60,48,24,18]), (0,[6,6,14,60,24,48,18]),
    (0,[6,6,14,60,24,18]), (0,[6,10,14,60,48,18,20]), (0,[6,6,14,58,48]), (0,[6,6,14,58,48,48]),
    (0,[6,6,14,58,48,48,48]), (0,[6,6,14,58,48,48,24]), (0,[6,6,14,58,48,48,24]), (0,[6,6,14,58,48,48,48]),
    (0,[6,6,14,58,48,48,24]), (0,[6,6,14,60,48,48,18]), (0,[6,6,14,58,48,24]), (0,[6,6,14,60,48,18,24]),
    (0,[6,6,14,58,48,24,48]), (0,[6,6,14,58,48,24,48]), (0,[6,6,14,60,48,18,24]), (0,[6,6,14,60,48,24,18]),
    (0,[6,6,14,58,48,24]), (0,[6,6,14,58,48,24,48]), (0,[6,6,14,60,48,24,18]), (0,[6,6,14,58,48,48,48]),
    (0,[6,6,14,58,48,48,24]), (0,[6,6,14,58,48,24,48]), (0,[6,6,14,60,48,24,18]), (0,[6,6,14,58,48,48]),
    (0,[6,6,14,58,48,48,48]), (0,[6,6,14,58,48,48,24]), (0,[6,6,14,60,48,48,18]), (0,[6,6,14,58,48,24]),
    (0,[6,6,14,60,48,24,18]), (0,[6,6,14,60,48,18]), (0,[6,10,14,60,48,18,20]), (0,[6,6,14,58,24]),
    (0,[6,6,14,60,18,24]), (0,[6,6,38,60,18,24,24]), (0,[6,6,14,60,18,24,48]), (0,[6,6,38,60,24,24,18]),
    (0,[6,6,14,60,24,48,18]), (0,[6,6,14,58,24,48,48]), (0,[6,6,14,60,18,48,24]), (0,[6,6,14,60,18,24,48]),
    (0,[6,6,14,58,24,48]), (0,[6,6,14,58,24,48,48]), (0,[6,6,14,60,24,48,18]), (0,[6,6,38,60,24,24,18]),
    (0,[6,6,14,60,24,18]), (0,[6,10,38,60,24,18,20]), (0,[6,6,14,58,24,48,48]), (0,[6,6,14,60,24,48,18]),
    (0,[6,6,14,60,24,18]), (0,[6,10,14,60,48,18,20]), (0,[6,6,14,58,48,48]), (0,[6,6,14,58,48,48,48]),
    (0,[6,6,14,58,48,48,24]), (0,[6,6,14,60,48,48,18]), (0,[6,6,14,58,48,24]), (0,[6,6,14,60,48,24,18]),
    (0,[6,6,14,58,24,48]), (0,[6,6,14,58,24,48,48]), (0,[6,6,14,60,24,48,18]), (0,[6,6,38,60,24,24,18]),
    (0,[6,6,14,58,48]), (0,[6,6,14,58,48,48]), (0,[6,6,14,58,48,48,48]), (0,[6,6,14,60,48,48,18]),
    (0,[6,6,14,60,48,24,18]), (0,[6,6,14,60,48,18]), (0,[6,10,14,60,48,18,20]), (0,[6,6,14,60,24,18]),
    (0,[6,10,38,60,24,18,20]), (0,[6,6,14,60,18]), (0,[6,10,14,60,18,20]), (0,[6,12,42,60,18,18,20]),
    (0,[6,6,10,14,60]), (0,[6,6,10,50,60,60]), (0,[6,6,10,26,60,53]), (0,[6,6,10,54,60,25]),
    (0,[6,6,10,14,60,48]), (0,[6,6,10,22,60,24]), (0,[6,6,10,14,60,48]), (0,[6,6,12,26,60,18])
  ]

def checkC4 (p : ℕ × List ℕ) (w : ℕ × List ℕ) : Bool :=
  checkFast 6 9 6 6 6 4 3 (buildC4Verts w.1 p.1 p.2) w.2

set_option maxHeartbeats 1200000 in
theorem allC4_ok : zipAll checkC4 allC4 witC4List = true := by decide +kernel

end E19H3SmallTables
end

section
/- Soundness bridge and complete Lean proofs for H3 Cases 1, 0, and 4. -/

open Finset
open scoped Classical
open E19H3Bal6Engine E19H3Proof E19H3SmallTables

namespace E19H3SmallCases

lemma zipAll_exists {α β : Type} (f : α → β → Bool) (as : List α) (bs : List β)
    (h : zipAll f as bs = true) {a : α} (ha : a ∈ as) : ∃ b, f a b = true := by
  induction as generalizing bs with
  | nil => cases ha
  | cons x xs ih =>
    cases bs with
    | nil => simp [zipAll] at h
    | cons y ys =>
      simp only [zipAll, Bool.and_eq_true] at h
      rcases List.mem_cons.mp ha with rfl | hmem
      · exact ⟨y, h.1⟩
      · exact ih ys h.2 hmem

lemma bOn_eq_bitOn (x t : ℕ) : bOn x t = bitOn x t := by
  unfold bOn bitOn
  apply Bool.eq_iff_iff.mpr
  simp [Nat.beq_eq]; rfl

lemma popM_eq_popcnt (m x : ℕ) (hm5 : m = 5 ∨ m = 6) : popM m x = popcnt m x := by
  rcases hm5 with rfl | rfl <;>
    simp [popM, popcnt, List.range_succ, List.countP_cons, List.countP_nil, bOn_eq_bitOn, Nat.ble] <;> omega

lemma futM_eq_futcnt (m t x : ℕ) (hm5 : m = 5 ∨ m = 6) (ht : t < m) : futM m t x = futcnt m t x := by
  rcases hm5 with rfl | rfl
  · interval_cases t <;> simp [futM, futcnt, List.range_succ, List.countP_cons, List.countP_nil, bOn_eq_bitOn, Nat.ble] <;> omega
  · interval_cases t <;> simp [futM, futcnt, List.range_succ, List.countP_cons, List.countP_nil, bOn_eq_bitOn, Nat.ble] <;> omega

lemma checkVerts_len {m sz0 sz1 sz2 sz3 sz4 sz5 : ℕ} (vs : List (ℕ × ℕ × ℕ)) (xs : List ℕ)
    (h : checkVerts m sz0 sz1 sz2 sz3 sz4 sz5 vs xs = true) : xs.length = vs.length := by
  induction vs generalizing xs with
  | nil => cases xs <;> simp [checkVerts] at h ⊢
  | cons v vs ih =>
    cases xs with
    | nil => simp [checkVerts] at h
    | cons x xs =>
      simp only [checkVerts, Bool.and_eq_true] at h
      simp [ih xs h.2]

lemma checkVerts_get {m sz0 sz1 sz2 sz3 sz4 sz5 : ℕ} (vs : List (ℕ × ℕ × ℕ)) (xs : List ℕ)
    (h : checkVerts m sz0 sz1 sz2 sz3 sz4 sz5 vs xs = true) (i : ℕ) (hi : i < vs.length) :
    let v := vs[i]
    checkOneVert m sz0 sz1 sz2 sz3 sz4 sz5 v.1 v.2.1 v.2.2 (xs.getD i 0) = true := by
  induction vs generalizing xs i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons v vs ih =>
    cases xs with
    | nil => simp [checkVerts] at h
    | cons x xs =>
      simp only [checkVerts, Bool.and_eq_true] at h
      cases i with
      | zero => exact h.1
      | succ i => exact ih xs h.2 i (Nat.lt_of_succ_lt_succ hi)

lemma cntLe_eq_card {r m t szt b : ℕ} (vf : Fin r → ℕ × ℕ × ℕ) (xs : List ℕ) (hlen : xs.length = r) :
    cntLe m t szt b (List.ofFn vf) xs =
      (Finset.univ.filter fun i : Fin r =>
        bOn (xs.getD i.1 0) t = true ∧ (vf i).1 - szt - ((vf i).2.2 - 1 - futM m t (xs.getD i.1 0)) ≤ b).card := by
  induction r generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [cntLe]
    | cons _ _ => simp at hlen
  | succ r ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [List.ofFn_succ, cntLe]
      have hih := ih (fun i : Fin r => vf i.succ) xs hlen
      rw [hih]
      have hcard : (Finset.univ.filter fun i : Fin (r + 1) =>
          bOn ((x :: xs).getD i.1 0) t = true ∧
          (vf i).1 - szt - ((vf i).2.2 - 1 - futM m t ((x :: xs).getD i.1 0)) ≤ b).card =
        (if bOn x t = true ∧ (vf 0).1 - szt - ((vf 0).2.2 - 1 - futM m t x) ≤ b then 1 else 0) +
        (Finset.univ.filter fun i : Fin r =>
          bOn (xs.getD i.1 0) t = true ∧
          (vf i.succ).1 - szt - ((vf i.succ).2.2 - 1 - futM m t (xs.getD i.1 0)) ≤ b).card := by
        rw [Fin.card_filter_univ_succ]
        simp only [Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ]
        split_ifs <;> omega
      rw [hcard]
      congr 1
      by_cases h1 : bOn x t = true <;> by_cases h2 : (vf 0).1 - szt - ((vf 0).2.2 - 1 - futM m t x) ≤ b <;>
        simp [h1, h2, Nat.ble_eq]

/-- Bridge from `checkFast = true` to all hypotheses of `build_precover_of_bitmask_fin`. -/
lemma checkFast_sound {m r : ℕ} (hm5 : m = 5 ∨ m = 6) (hr : r ≤ 8)
    (sz : Fin m → ℕ) (sz0 sz1 sz2 sz3 sz4 sz5 : ℕ)
    (hsz0 : sz ⟨0, by omega⟩ = sz0) (hsz1 : sz ⟨1, by omega⟩ = sz1)
    (hsz2 : sz ⟨2, by omega⟩ = sz2) (hsz3 : sz ⟨3, by omega⟩ = sz3)
    (hsz4 : sz ⟨4, by omega⟩ = sz4) (hsz5 : ∀ h : 5 < m, sz ⟨5, h⟩ = sz5)
    (deg2_lb mask need_r : Fin r → ℕ) (xs : List ℕ)
    (hchk : checkFast m sz0 sz1 sz2 sz3 sz4 sz5 (List.ofFn fun i : Fin r => (deg2_lb i, mask i, need_r i)) xs = true) :
    let assign : Fin r → ℕ := fun i => xs.getD i.1 0
    (∀ i : Fin r, need_r i ≤ popcnt m (assign i)) ∧
    (∀ i : Fin r, ∀ t : Fin m, bitOn (assign i) t.1 = true →
      bitOn (mask i) t.1 = false ∧
      sz t + (need_r i - 1 - futcnt m t.1 (assign i)) + 1 ≤ deg2_lb i) ∧
    (∀ t : Fin m, ∀ b : ℕ, b < 14 →
      (Finset.univ.filter fun i : Fin r =>
        bitOn (assign i) t.1 = true ∧
        deg2_lb i - sz t - (need_r i - 1 - futcnt m t.1 (assign i)) ≤ b).card ≤ b) := by
  intro assign
  unfold checkFast at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨hv, hc0⟩, hc1⟩, hc2⟩, hc3⟩, hc4⟩, hc5⟩ := hchk
  have hlen : xs.length = r := by
    have := checkVerts_len _ _ hv; simpa using this
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have hi := checkVerts_get _ _ hv i.1 (by simp)
    simp only [List.getElem_ofFn, checkOneVert, Bool.and_eq_true] at hi
    rw [← popM_eq_popcnt m (assign i) hm5]
    exact Nat.ble_eq.mp hi.1.1.1.1.1.1
  · intro i t hbit
    have hi := checkVerts_get _ _ hv i.1 (by simp)
    simp only [List.getElem_ofFn, checkOneVert, Bool.and_eq_true] at hi
    rw [← bOn_eq_bitOn] at hbit
    rw [← bOn_eq_bitOn, ← futM_eq_futcnt m t.1 (assign i) hm5 t.2]
    have hbit' : bOn (xs[i.1]?.getD 0) t.1 = true := by simpa [assign] using hbit
    have ht_cases : t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 2 ∨ t.1 = 3 ∨ t.1 = 4 ∨ (t.1 = 5 ∧ 5 < m) := by omega
    rcases ht_cases with h0 | h1 | h2 | h3 | h4 | ⟨h5, hm6⟩
    · have hteq : t = ⟨0, by omega⟩ := Fin.ext h0; rw [hteq, hsz0]; rw [h0] at hbit'
      have h := hi.1.1.1.1.1.2; simp [assign, hbit', Nat.ble_eq] at h ⊢; exact h
    · have hteq : t = ⟨1, by omega⟩ := Fin.ext h1; rw [hteq, hsz1]; rw [h1] at hbit'
      have h := hi.1.1.1.1.2; simp [assign, hbit', Nat.ble_eq] at h ⊢; exact h
    · have hteq : t = ⟨2, by omega⟩ := Fin.ext h2; rw [hteq, hsz2]; rw [h2] at hbit'
      have h := hi.1.1.1.2; simp [assign, hbit', Nat.ble_eq] at h ⊢; exact h
    · have hteq : t = ⟨3, by omega⟩ := Fin.ext h3; rw [hteq, hsz3]; rw [h3] at hbit'
      have h := hi.1.1.2; simp [assign, hbit', Nat.ble_eq] at h ⊢; exact h
    · have hteq : t = ⟨4, by omega⟩ := Fin.ext h4; rw [hteq, hsz4]; rw [h4] at hbit'
      have h := hi.1.2; have hnb : Nat.ble m 4 = false := by rcases hm5 with rfl | rfl <;> decide
      simp [assign, hnb, hbit', Nat.ble_eq] at h ⊢; exact h
    · have hteq : t = ⟨5, hm6⟩ := Fin.ext h5; rw [hteq, hsz5 hm6]; rw [h5] at hbit'
      have h := hi.2; have hnb : Nat.ble m 5 = false := by rcases hm5 with rfl | rfl <;> first | omega | decide
      simp [assign, hnb, hbit', Nat.ble_eq] at h ⊢; exact h
  · intro t b _
    by_cases hb8 : b < 8
    · have hcol : checkCol m t.1 (sz t) (List.ofFn fun i : Fin r => (deg2_lb i, mask i, need_r i)) xs = true := by
        have ht_cases : t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 2 ∨ t.1 = 3 ∨ t.1 = 4 ∨ (t.1 = 5 ∧ 5 < m) := by omega
        rcases ht_cases with h0 | h1 | h2 | h3 | h4 | ⟨h5, hm6⟩
        · have hteq : t = ⟨0, by omega⟩ := Fin.ext h0; rw [hteq, hsz0]; exact hc0
        · have hteq : t = ⟨1, by omega⟩ := Fin.ext h1; rw [hteq, hsz1]; exact hc1
        · have hteq : t = ⟨2, by omega⟩ := Fin.ext h2; rw [hteq, hsz2]; exact hc2
        · have hteq : t = ⟨3, by omega⟩ := Fin.ext h3; rw [hteq, hsz3]; exact hc3
        · have hteq : t = ⟨4, by omega⟩ := Fin.ext h4; rw [hteq, hsz4]
          have hnb : Nat.ble m 4 = false := by rcases hm5 with rfl | rfl <;> decide
          simpa [hnb] using hc4
        · have hteq : t = ⟨5, hm6⟩ := Fin.ext h5; rw [hteq, hsz5 hm6]
          have hnb : Nat.ble m 5 = false := by rcases hm5 with rfl | rfl <;> first | omega | decide
          simpa [hnb] using hc5
      have hcnt_le : cntLe m t.1 (sz t) b (List.ofFn fun i : Fin r => (deg2_lb i, mask i, need_r i)) xs ≤ b := by
        unfold checkCol at hcol
        simp only [Bool.and_eq_true, Nat.ble_eq] at hcol
        interval_cases b
        · exact hcol.1.1.1.1.1.1.1
        · exact hcol.1.1.1.1.1.1.2
        · exact hcol.1.1.1.1.1.2
        · exact hcol.1.1.1.1.2
        · exact hcol.1.1.1.2
        · exact hcol.1.1.2
        · exact hcol.1.2
        · exact hcol.2
      rw [cntLe_eq_card _ _ hlen] at hcnt_le
      convert hcnt_le using 2
      ext i; simp only [assign, mem_filter, mem_univ, true_and, bOn_eq_bitOn, futM_eq_futcnt m t.1 _ hm5 t.2]
    · have hle : (Finset.univ.filter fun i : Fin r =>
          bitOn (assign i) t.1 = true ∧
          deg2_lb i - sz t - (need_r i - 1 - futcnt m t.1 (assign i)) ≤ b).card ≤ r :=
        (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
      omega

lemma mem_genC1B (a b fuel x : ℕ) (hbx : b ≤ x) (hx : x < b + fuel)
    (hcond :
      let (iba, da, _, dfa) := c1Type a
      let (ibb, db', _, dfb) := c1Type x
      dfa + dfb ≤ 6 ∧ (if iba = 1 then 0 else dfa) + (if ibb = 1 then 0 else dfb) ≤ 4 ∧
      (if da = 0 then 1 else 0) + (if db' = 0 then 1 else 0) ≤ 1) :
    [a, x] ∈ genC1B a b fuel := by
  induction fuel generalizing b with
  | zero => omega
  | succ fuel ih =>
    unfold genC1B
    by_cases hbx' : b = x
    · subst hbx'
      have hif : (Nat.ble ((c1Type a).2.2.2 + (c1Type b).2.2.2) 6 &&
          Nat.ble ((if Nat.beq (c1Type a).1 1 then 0 else (c1Type a).2.2.2) +
            (if Nat.beq (c1Type b).1 1 then 0 else (c1Type b).2.2.2)) 4 &&
          Nat.ble ((if Nat.beq (c1Type a).2.1 0 then 1 else 0) +
            (if Nat.beq (c1Type b).2.1 0 then 1 else 0)) 1) = true := by
        simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
        exact ⟨⟨hcond.1, hcond.2.1⟩, hcond.2.2⟩
      dsimp only
      rw [if_pos hif]
      exact List.mem_cons_self
    · have hmem := ih (b + 1) (by omega) (by omega)
      dsimp only; split_ifs <;> first | exact List.mem_cons_of_mem _ hmem | exact hmem

lemma mem_genC1A (a fuel x y : ℕ) (hax : a ≤ x) (hx : x < a + fuel) (hxy : x ≤ y) (hy : y < 12)
    (hcond :
      let (iba, da, _, dfa) := c1Type x
      let (ibb, db', _, dfb) := c1Type y
      dfa + dfb ≤ 6 ∧ (if iba = 1 then 0 else dfa) + (if ibb = 1 then 0 else dfb) ≤ 4 ∧
      (if da = 0 then 1 else 0) + (if db' = 0 then 1 else 0) ≤ 1) :
    [x, y] ∈ genC1A a fuel := by
  induction fuel generalizing a with
  | zero => omega
  | succ fuel ih =>
    unfold genC1A
    rw [List.mem_append]
    by_cases hax' : a = x
    · subst hax'
      exact Or.inl (mem_genC1B a a (12 - a) y hxy (by omega) hcond)
    · exact Or.inr (ih (a + 1) (by omega) (by omega))

lemma mem_allC1 (cfg : List ℕ) (hlen : cfg.length ≤ 2) (hsort : cfg.Pairwise (· ≤ ·))
    (hlt : ∀ x ∈ cfg, x < 12)
    (htd : (cfg.map fun x => (c1Type x).2.2.2).sum ≤ 6)
    (hod : (cfg.map fun x => if (c1Type x).1 = 1 then 0 else (c1Type x).2.2.2).sum ≤ 4)
    (hd0 : (cfg.map fun x => if (c1Type x).2.1 = 0 then 1 else 0).sum ≤ 1) :
    cfg ∈ allC1 := by
  rcases cfg with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
  · decide
  · have ha : a < 12 := hlt a List.mem_cons_self
    interval_cases a <;> decide
  · unfold allC1
    rw [List.mem_append]
    refine Or.inr (mem_genC1A 0 12 a b (Nat.zero_le _) (hlt a List.mem_cons_self)
      ((List.pairwise_cons.mp hsort).1 b List.mem_cons_self)
      (hlt b (List.mem_cons_of_mem _ List.mem_cons_self)) ?_)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at htd hod hd0
    exact ⟨htd, hod, hd0⟩
  · simp at hlen

lemma mem_genC0Step (next : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List (List ℕ))
    (x td od nb nd0 nd1c4 fuel a : ℕ) (tail : List ℕ)
    (hxa : x ≤ a) (ha : a < x + fuel)
    (hcond :
      let (ib, deg, m, df) := c0Type a
      td + df ≤ 9 ∧ od + (if ib = 1 then 0 else df) ≤ 6 ∧ nb + ib ≤ 1 ∧
      nd0 + (if deg = 0 then 1 else 0) ≤ 1 ∧ nd1c4 + (if ib = 0 ∧ deg = 1 ∧ bOn m 4 = true then 1 else 0) ≤ 1)
    (htail :
      let (ib, deg, m, df) := c0Type a
      tail ∈ next a (td + df) (od + if ib = 1 then 0 else df) (nb + ib)
        (nd0 + if deg = 0 then 1 else 0) (nd1c4 + if ib = 0 ∧ deg = 1 ∧ bOn m 4 = true then 1 else 0)) :
    a :: tail ∈ genC0Step next x td od nb nd0 nd1c4 fuel := by
  induction fuel generalizing x with
  | zero => omega
  | succ fuel ih =>
    unfold genC0Step
    by_cases hxa' : x = a
    · subst hxa'
      have hif : (Nat.ble (td + (c0Type x).2.2.2) 9 &&
          Nat.ble (od + if Nat.beq (c0Type x).1 1 then 0 else (c0Type x).2.2.2) 6 &&
          Nat.ble (nb + (c0Type x).1) 1 &&
          Nat.ble (nd0 + if Nat.beq (c0Type x).2.1 0 then 1 else 0) 1 &&
          Nat.ble (nd1c4 + if Nat.beq (c0Type x).1 0 && Nat.beq (c0Type x).2.1 1 && bOn (c0Type x).2.2.1 4 then 1 else 0) 1) = true := by
        simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
        obtain ⟨h1, h2, h3, h4, h5⟩ := hcond
        refine ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ?_⟩
        simp only [and_assoc] at h5 ⊢
        exact h5
      dsimp only
      rw [if_pos hif, List.mem_append]
      refine Or.inl (List.mem_map.mpr ⟨tail, ?_, rfl⟩)
      simpa only [Nat.beq_eq, Bool.and_eq_true, and_assoc] using htail
    · have hmem := ih (x + 1) (by omega) (by omega)
      dsimp only; split_ifs <;> first | exact List.mem_append_right _ hmem | exact hmem

lemma mem_genC4Step (maxExt : ℕ) (next : ℕ → ℕ → ℕ → ℕ → ℕ → List (List ℕ))
    (x ed nd0 nd1c5 c5 fuel a : ℕ) (tail : List ℕ)
    (hxa : x ≤ a) (ha : a < x + fuel)
    (hcond :
      let (deg, m, df) := c4Type a
      ed + df ≤ maxExt ∧ nd0 + (if deg = 0 then 1 else 0) ≤ 1 ∧
      nd1c5 + (if deg = 1 ∧ bOn m 5 = true then 1 else 0) ≤ 1 ∧
      c5 + (if bOn m 5 = true then 1 else 0) ≤ 3)
    (htail :
      let (deg, m, df) := c4Type a
      tail ∈ next a (ed + df) (nd0 + if deg = 0 then 1 else 0)
        (nd1c5 + if deg = 1 ∧ bOn m 5 = true then 1 else 0)
        (c5 + if bOn m 5 = true then 1 else 0)) :
    a :: tail ∈ genC4Step maxExt next x ed nd0 nd1c5 c5 fuel := by
  induction fuel generalizing x with
  | zero => omega
  | succ fuel ih =>
    unfold genC4Step
    by_cases hxa' : x = a
    · subst hxa'
      have hif : (Nat.ble (ed + (c4Type x).2.2) maxExt &&
          Nat.ble (nd0 + if Nat.beq (c4Type x).1 0 then 1 else 0) 1 &&
          Nat.ble (nd1c5 + if Nat.beq (c4Type x).1 1 && bOn (c4Type x).2.1 5 then 1 else 0) 1 &&
          Nat.ble (c5 + if bOn (c4Type x).2.1 5 then 1 else 0) 3) = true := by
        simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
        obtain ⟨h1, h2, h3, h4⟩ := hcond
        exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      dsimp only
      rw [if_pos hif, List.mem_append]
      refine Or.inl (List.mem_map.mpr ⟨tail, ?_, rfl⟩)
      simpa only [Nat.beq_eq, Bool.and_eq_true] using htail
    · have hmem := ih (x + 1) (by omega) (by omega)
      dsimp only; split_ifs <;> first | exact List.mem_append_right _ hmem | exact hmem

/-- Bitmask of color classes containing `v` for `m` classes. -/
def maskOf {m : ℕ} (S : Fin m → Finset (Fin 13)) (v : Fin 13) : ℕ :=
  ∑ t : Fin m, if v ∈ S t then pow2 t.1 else 0

lemma pow2_eq_two_pow (t : ℕ) (ht : t ≤ 6) : pow2 t = 2 ^ t := by
  interval_cases t <;> rfl

lemma maskOf_eq_sum_two_pow {m : ℕ} (hm : m ≤ 6) (S : Fin m → Finset (Fin 13)) (v : Fin 13) :
    maskOf S v = ∑ t : Fin m, if v ∈ S t then 2 ^ t.1 else 0 := by
  unfold maskOf
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [pow2_eq_two_pow t.1 (by omega)]

lemma sum_two_pow_lt {m : ℕ} (P : ℕ → Prop) [DecidablePred P] :
    (∑ i ∈ Finset.range m, if P i then 2 ^ i else 0) < 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    split_ifs <;> omega

lemma bitOn_sum_two_pow (m : ℕ) (hm : m ≤ 6) (P : ℕ → Prop) [DecidablePred P] (t : ℕ) (ht : t < m) :
    bitOn (∑ i ∈ Finset.range m, if P i then 2 ^ i else 0) t = decide (P t) := by
  have hpow : pow2 t = 2 ^ t := pow2_eq_two_pow t (by omega)
  have hsplit : Finset.range m =
      Finset.range t ∪ ({t} ∪ (Finset.Ico (t + 1) m)) := by
    ext i; simp only [mem_range, mem_union, mem_singleton, mem_Ico]; omega
  have hd1 : Disjoint (Finset.range t) ({t} ∪ Finset.Ico (t + 1) m) := by
    rw [Finset.disjoint_left]; intro i hi h2
    simp only [mem_range] at hi; simp only [mem_union, mem_singleton, mem_Ico] at h2; omega
  have hd2 : Disjoint ({t} : Finset ℕ) (Finset.Ico (t + 1) m) := by
    rw [Finset.disjoint_left]; intro i hi h2
    simp only [mem_singleton] at hi; simp only [mem_Ico] at h2; omega
  have hsum : (∑ i ∈ Finset.range m, if P i then 2 ^ i else 0) =
      (∑ i ∈ Finset.range t, if P i then 2 ^ i else 0) +
      (if P t then 2 ^ t else 0) +
      (∑ i ∈ Finset.Ico (t + 1) m, if P i then 2 ^ i else 0) := by
    rw [hsplit, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton, add_assoc]
  have hhi_dvd : 2 ^ (t + 1) ∣ ∑ i ∈ Finset.Ico (t + 1) m, if P i then 2 ^ i else 0 := by
    refine Finset.dvd_sum fun i hi => ?_
    split_ifs
    · exact Nat.pow_dvd_pow 2 (mem_Ico.mp hi).1
    · exact dvd_zero _
  obtain ⟨q, hq⟩ := hhi_dvd
  have hlo : (∑ i ∈ Finset.range t, if P i then 2 ^ i else 0) < 2 ^ t := sum_two_pow_lt P
  unfold bitOn
  rw [hpow, hsum, hq, pow_succ]
  have hpos : 0 < 2 ^ t := Nat.two_pow_pos t
  split_ifs with hPt
  · have hval : (∑ i ∈ Finset.range t, if P i then 2 ^ i else 0) + 2 ^ t + 2 ^ t * 2 * q =
        (∑ i ∈ Finset.range t, if P i then 2 ^ i else 0) + 2 ^ t * (1 + 2 * q) := by ring
    rw [hval, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlo, zero_add]
    simp [Nat.add_mul_mod_self_left, hPt]
  · have hval : (∑ i ∈ Finset.range t, if P i then 2 ^ i else 0) + 0 + 2 ^ t * 2 * q =
        (∑ i ∈ Finset.range t, if P i then 2 ^ i else 0) + 2 ^ t * (2 * q) := by ring
    rw [hval, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlo, zero_add]
    simp [hPt]

lemma bitOn_maskOf {m : ℕ} (hm : m ≤ 6) (S : Fin m → Finset (Fin 13)) (v : Fin 13) (t : Fin m) :
    bitOn (maskOf S v) t.1 = decide (v ∈ S t) := by
  rw [maskOf_eq_sum_two_pow hm]
  have hsum : (∑ i : Fin m, if v ∈ S i then 2 ^ i.1 else 0) =
      ∑ i ∈ Finset.range m, if h : i < m then (if v ∈ S ⟨i, h⟩ then 2 ^ i else 0) else 0 := by
    symm
    refine Finset.sum_bij (fun (i : ℕ) (hi : i ∈ Finset.range m) => (⟨i, mem_range.mp hi⟩ : Fin m))
      (fun _ _ => mem_univ _) (fun _ _ _ _ h => congrArg Fin.val h)
      (fun j _ => ⟨j.1, mem_range.mpr j.2, rfl⟩) (fun i hi => by simp [mem_range.mp hi])
  have hsum2 : (∑ i ∈ Finset.range m, if h : i < m then (if v ∈ S ⟨i, h⟩ then 2 ^ i else 0) else 0) =
      ∑ i ∈ Finset.range m, if (∃ h : i < m, v ∈ S ⟨i, h⟩) then 2 ^ i else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i < m <;> simp [h]
  rw [hsum, hsum2, bitOn_sum_two_pow m hm _ t.1 t.2]
  simp [t.2]

private lemma bitOn_5bits (b0 b1 b2 b3 b4 : Bool) (t : Fin 5) :
    bitOn ((if b0 then 1 else 0) + (if b1 then 2 else 0) +
      (if b2 then 4 else 0) + (if b3 then 8 else 0) + (if b4 then 16 else 0)) t.1 =
      match t.1 with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | _ => b4 := by
  fin_cases t <;> cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> rfl

private lemma bitOn_6bits (b0 b1 b2 b3 b4 b5 : Bool) (t : Fin 6) :
    bitOn ((if b0 then 1 else 0) + (if b1 then 2 else 0) +
      (if b2 then 4 else 0) + (if b3 then 8 else 0) +
      (if b4 then 16 else 0) + (if b5 then 32 else 0)) t.1 =
      match t.1 with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | _ => b5 := by
  fin_cases t <;> cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl

lemma bitOn_remap1a (pid m : ℕ) (t : Fin 5) :
    bitOn (remap1a pid m) t.1 = bitOn m (if pid = 0 then t.1 else
      match t.1 with | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | _ => 4) := by
  by_cases hp : pid = 0
  · subst hp; simp [remap1a]
  · have hbeq : Nat.beq pid 0 = false := by
      cases hq : Nat.beq pid 0; rfl; exact absurd (Nat.eq_of_beq_eq_true hq) hp
    simp only [remap1a, hbeq, Bool.false_eq_true, ↓reduceIte, hp]
    rw [bitOn_5bits]
    fin_cases t <;> simp [bOn_eq_bitOn]

lemma bitOn_remapC0 (pid m : ℕ) (t : Fin 6) :
    bitOn (remapC0 pid m) t.1 = bitOn m (if pid = 0 then t.1 else
      match t.1 with | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0 | 4 => 4 | _ => 5) := by
  by_cases hp : pid = 0
  · subst hp; simp [remapC0]
  · have hbeq : Nat.beq pid 0 = false := by
      cases hq : Nat.beq pid 0; rfl; exact absurd (Nat.eq_of_beq_eq_true hq) hp
    simp only [remapC0, hbeq, Bool.false_eq_true, ↓reduceIte, hp]
    rw [bitOn_6bits]
    fin_cases t <;> simp [bOn_eq_bitOn]

lemma bitOn_remapC4 (pid m : ℕ) (t : Fin 6) :
    bitOn (remapC4 pid m) t.1 = bitOn m (if pid = 0 then t.1 else
      match t.1 with | 0 => 0 | 1 => 3 | 2 => 2 | 3 => 1 | 4 => 4 | _ => 5) := by
  by_cases hp : pid = 0
  · subst hp; simp [remapC4]
  · have hbeq : Nat.beq pid 0 = false := by
      cases hq : Nat.beq pid 0; rfl; exact absurd (Nat.eq_of_beq_eq_true hq) hp
    simp only [remapC4, hbeq, Bool.false_eq_true, ↓reduceIte, hp]
    rw [bitOn_6bits]
    fin_cases t <;> simp [bOn_eq_bitOn]

/-- A singleton triple `t ∈ T` (with `4 ≤ (c3 t).1`) having `≥ 2` degree-1 vertices intersects at most `3`
other blocks of `L3`, so it is disjoint from at least one color class in `Fin 4`. -/
lemma exists_disj_col4_of_d1_ge2 (L3 T : Finset (Finset (Fin 13)))
    (hT_sub : T ⊆ L3)
    (hT3 : ∀ A ∈ T, A.card = 3)
    (hd4 : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 4)
    (c3 : ↑T → Fin 6)
    (t : ↑T)
    (ht_c : 4 ≤ (c3 t).1)
    (ht_d1 : 2 ≤ (t.1.filter fun v => (L3.filter fun b => v ∈ b).card = 1).card) :
    ∃ c : Fin 4, ∀ A : ↑T,
      c3 A = ⟨c.1, by omega⟩ → Disjoint t.1 A.1 := by
  let d3 (v : Fin 13) := (L3.filter fun b => v ∈ b).card
  have ht3 : t.1.card = 3 := hT3 t.1 t.2
  have htL3 : t.1 ∈ L3 := hT_sub t.2
  let D1 := t.1.filter fun v => d3 v = 1
  have hD1 : 2 ≤ D1.card := ht_d1
  let NonD1 := t.1 \ D1
  have hNonD1_le : NonD1.card ≤ 1 := by
    have hcard : D1.card + NonD1.card = t.1.card := by
      rw [← card_union_of_disjoint disjoint_sdiff, union_sdiff_of_subset (filter_subset _ _)]
    omega
  let HitC : Finset (Fin 4) := Finset.univ.filter fun c : Fin 4 =>
    ∃ A : ↑T, c3 A = ⟨c.1, by omega⟩ ∧ (t.1 ∩ A.1).Nonempty
  have hHit_lt : HitC.card < 4 := by
    by_cases hne : NonD1.Nonempty
    · obtain ⟨w, hw⟩ := hne
      have hNonD1_eq : NonD1 = {w} := by
        have h1 : NonD1.card = 1 := by have := card_pos.mpr ⟨w, hw⟩; omega
        obtain ⟨u, hu⟩ := card_eq_one.mp h1
        rw [hu] at hw; rw [hu, mem_singleton.mp hw]
      have hw_hit : ∀ c ∈ HitC, ∃ A : ↑T, A.1 ∈ (L3.filter fun b => w ∈ b).erase t.1 ∧ c3 A = ⟨c.1, by omega⟩ := by
        intro c hc
        obtain ⟨A, hAc, ⟨v, hv⟩⟩ := (mem_filter.mp hc).2
        obtain ⟨hvt, hvA⟩ := mem_inter.mp hv
        have hAt_ne : A ≠ t := fun h => by rw [h] at hAc; have := congrArg Fin.val hAc; dsimp at this; omega
        have hA1_ne : A.1 ≠ t.1 := fun h => hAt_ne (Subtype.ext h)
        have hv_notD1 : v ∉ D1 := fun hvD => by
          have hd1 : d3 v = 1 := (mem_filter.mp hvD).2
          have h2 : 2 ≤ (L3.filter fun b => v ∈ b).card := by
            have hsub : ({t.1, A.1} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b := by
              intro b hb; simp only [mem_insert, mem_singleton] at hb
              rcases hb with rfl | rfl
              · exact mem_filter.mpr ⟨htL3, hvt⟩
              · exact mem_filter.mpr ⟨hT_sub A.2, hvA⟩
            have hle := card_le_card hsub
            rw [card_pair hA1_ne.symm] at hle; exact hle
          change (L3.filter fun b => v ∈ b).card = 1 at hd1; omega
        have hvw : v = w := by
          have hvN : v ∈ NonD1 := mem_sdiff.mpr ⟨hvt, hv_notD1⟩
          rw [hNonD1_eq] at hvN; exact mem_singleton.mp hvN
        refine ⟨A, mem_erase.mpr ⟨hA1_ne, mem_filter.mpr ⟨hT_sub A.2, hvw ▸ hvA⟩⟩, hAc⟩
      let f : Fin 4 → Finset (Fin 13) := fun c => if hc : c ∈ HitC then (hw_hit c hc).choose.1 else ∅
      have hf_mem : ∀ c ∈ HitC, f c ∈ (L3.filter fun b => w ∈ b).erase t.1 := fun c hc => by
        simp only [f, dif_pos hc]; exact (hw_hit c hc).choose_spec.1
      have hf_inj : Set.InjOn f HitC := by
        intro c₁ hc₁ c₂ hc₂ hfeq
        have hc₁' : c₁ ∈ HitC := mem_coe.mp hc₁
        have hc₂' : c₂ ∈ HitC := mem_coe.mp hc₂
        simp only [f, dif_pos hc₁', dif_pos hc₂'] at hfeq
        have hAeq : (hw_hit c₁ hc₁').choose = (hw_hit c₂ hc₂').choose := Subtype.ext hfeq
        have h1 := (hw_hit c₁ hc₁').choose_spec.2
        have h2 := (hw_hit c₂ hc₂').choose_spec.2
        rw [hAeq] at h1
        exact Fin.ext (congrArg (Fin.val : Fin 6 → ℕ) (h1.symm.trans h2))
      have hcard_le := card_le_card_of_injOn f hf_mem hf_inj
      have hwt : w ∈ t.1 := (mem_sdiff.mp hw).1
      have herase : ((L3.filter fun b => w ∈ b).erase t.1).card = (L3.filter fun b => w ∈ b).card - 1 :=
        card_erase_of_mem (mem_filter.mpr ⟨htL3, hwt⟩)
      have h4 : (L3.filter fun b => w ∈ b).card ≤ 4 := hd4 w
      omega
    · have hemp : HitC = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro c hc
        obtain ⟨A, hAc, ⟨v, hv⟩⟩ := (mem_filter.mp hc).2
        obtain ⟨hvt, hvA⟩ := mem_inter.mp hv
        have hAt_ne : A ≠ t := fun h => by rw [h] at hAc; have := congrArg Fin.val hAc; dsimp at this; omega
        have hvD1 : v ∈ D1 := by
          by_contra hnot; exact hne ⟨v, mem_sdiff.mpr ⟨hvt, hnot⟩⟩
        have hd1 : d3 v = 1 := (mem_filter.mp hvD1).2
        have h2 : 2 ≤ (L3.filter fun b => v ∈ b).card := by
          have hsub : ({t.1, A.1} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b := by
            intro b hb; simp only [mem_insert, mem_singleton] at hb
            rcases hb with rfl | rfl
            · exact mem_filter.mpr ⟨htL3, hvt⟩
            · exact mem_filter.mpr ⟨hT_sub A.2, hvA⟩
          have hle := card_le_card hsub
          rw [card_pair (fun h => hAt_ne (Subtype.ext h.symm))] at hle; exact hle
        change (L3.filter fun b => v ∈ b).card = 1 at hd1; omega
      rw [hemp, card_empty]; omega
  have hne : (Finset.univ \ HitC).Nonempty := by
    rw [← card_pos, card_sdiff, inter_univ, card_univ, Fintype.card_fin]; omega
  obtain ⟨c, hc⟩ := hne
  refine ⟨c, fun A hAc => ?_⟩
  rw [Finset.disjoint_iff_inter_eq_empty]
  by_contra hne_int
  have hmem : c ∈ HitC := mem_filter.mpr ⟨mem_univ c, A, hAc, nonempty_iff_ne_empty.mpr hne_int⟩
  exact (mem_sdiff.mp hc).2 hmem

/-- When two singleton triples `t₄, t₅` (in colors `4, 5`) both have `≥ 2` degree-1 vertices AND intersect,
their unique common vertex `w` hits at most `2` blocks of `L3 \ {t₄, t₅}`, leaving `≥ 2` distinct colors
in `Fin 4` disjoint from both `t₄` and `t₅`. -/
lemma exists_two_disj_col4_of_inter (L3 T : Finset (Finset (Fin 13)))
    (hT_sub : T ⊆ L3)
    (hT3 : ∀ A ∈ T, A.card = 3)
    (hd4 : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 4)
    (c3 : ↑T → Fin 6)
    (t₄ t₅ : ↑T)
    (h4c : c3 t₄ = 4) (h5c : c3 t₅ = 5)
    (h4d1 : 2 ≤ (t₄.1.filter fun v => (L3.filter fun b => v ∈ b).card = 1).card)
    (h5d1 : 2 ≤ (t₅.1.filter fun v => (L3.filter fun b => v ∈ b).card = 1).card)
    (hinter : (t₄.1 ∩ t₅.1).Nonempty) :
    ∃ c₁ c₂ : Fin 4, c₁ ≠ c₂ ∧
      (∀ A, c3 A = ⟨c₁.1, by omega⟩ → Disjoint t₄.1 A.1) ∧
      (∀ A, c3 A = ⟨c₂.1, by omega⟩ → Disjoint t₅.1 A.1) := by
  let d3 (v : Fin 13) := (L3.filter fun b => v ∈ b).card
  obtain ⟨w, hw⟩ := hinter
  obtain ⟨hw4, hw5⟩ := mem_inter.mp hw
  have ht4L3 : t₄.1 ∈ L3 := hT_sub t₄.2
  have ht5L3 : t₅.1 ∈ L3 := hT_sub t₅.2
  have hne45 : t₄.1 ≠ t₅.1 := fun h => by
    have : t₄ = t₅ := Subtype.ext h; rw [this, h5c] at h4c; exact absurd h4c (by decide)
  have hw_ge2 : 2 ≤ d3 w := by
    have hsub : ({t₄.1, t₅.1} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => w ∈ b := by
      intro b hb; simp only [mem_insert, mem_singleton] at hb
      rcases hb with rfl | rfl
      · exact mem_filter.mpr ⟨ht4L3, hw4⟩
      · exact mem_filter.mpr ⟨ht5L3, hw5⟩
    have := card_le_card hsub; rw [card_pair hne45] at this; exact this
  have huniq : ∀ (t : ↑T), w ∈ t.1 → 2 ≤ (t.1.filter fun v => d3 v = 1).card →
      ∀ v ∈ t.1, d3 v ≠ 1 → v = w := by
    intro t hwt hd1t v hvt hvd1
    have ht3 : t.1.card = 3 := hT3 t.1 t.2
    let D1 := t.1.filter fun x => d3 x = 1
    have hD1 : 2 ≤ D1.card := hd1t
    have hNon_le : (t.1 \ D1).card ≤ 1 := by
      have : D1.card + (t.1 \ D1).card = t.1.card := by
        rw [← card_union_of_disjoint disjoint_sdiff, union_sdiff_of_subset (filter_subset _ _)]
      omega
    have hw_mem : w ∈ t.1 \ D1 := mem_sdiff.mpr ⟨hwt, fun h => by have := (mem_filter.mp h).2; omega⟩
    have hv_mem : v ∈ t.1 \ D1 := mem_sdiff.mpr ⟨hvt, fun h => hvd1 (mem_filter.mp h).2⟩
    have h1 : (t.1 \ D1).card = 1 := by have := card_pos.mpr ⟨w, hw_mem⟩; omega
    obtain ⟨u, hu⟩ := card_eq_one.mp h1
    rw [hu] at hw_mem hv_mem; rw [mem_singleton.mp hv_mem, mem_singleton.mp hw_mem]
  let HitC : Finset (Fin 4) := Finset.univ.filter fun c : Fin 4 =>
    ∃ A : ↑T, c3 A = ⟨c.1, by omega⟩ ∧ w ∈ A.1
  have hHit_le2 : HitC.card ≤ 2 := by
    let Bw := ((L3.filter fun b => w ∈ b).erase t₄.1).erase t₅.1
    have hmem : ∀ c ∈ HitC, ∃ A : ↑T, A.1 ∈ Bw ∧ c3 A = ⟨c.1, by omega⟩ := by
      intro c hc
      obtain ⟨A, hAc, hwA⟩ := (mem_filter.mp hc).2
      have hA4 : A.1 ≠ t₄.1 := fun h => by
        have : A = t₄ := Subtype.ext h; rw [this, h4c] at hAc; have := congrArg Fin.val hAc; dsimp at this; omega
      have hA5 : A.1 ≠ t₅.1 := fun h => by
        have : A = t₅ := Subtype.ext h; rw [this, h5c] at hAc; have := congrArg Fin.val hAc; dsimp at this; omega
      exact ⟨A, mem_erase.mpr ⟨hA5, mem_erase.mpr ⟨hA4, mem_filter.mpr ⟨hT_sub A.2, hwA⟩⟩⟩, hAc⟩
    let f : Fin 4 → Finset (Fin 13) := fun c => if hc : c ∈ HitC then (hmem c hc).choose.1 else ∅
    have hf_mem : ∀ c ∈ HitC, f c ∈ Bw := fun c hc => by simp only [f, dif_pos hc]; exact (hmem c hc).choose_spec.1
    have hf_inj : Set.InjOn f HitC := by
      intro c₁ hc₁ c₂ hc₂ hfeq
      have hc₁' : c₁ ∈ HitC := mem_coe.mp hc₁
      have hc₂' : c₂ ∈ HitC := mem_coe.mp hc₂
      simp only [f, dif_pos hc₁', dif_pos hc₂'] at hfeq
      have hAeq : (hmem c₁ hc₁').choose = (hmem c₂ hc₂').choose := Subtype.ext hfeq
      have h1 := (hmem c₁ hc₁').choose_spec.2
      have h2 := (hmem c₂ hc₂').choose_spec.2
      rw [hAeq] at h1; exact Fin.ext (congrArg (Fin.val : Fin 6 → ℕ) (h1.symm.trans h2))
    have hcard_le := card_le_card_of_injOn f hf_mem hf_inj
    have hBw : Bw.card = (L3.filter fun b => w ∈ b).card - 2 := by
      have hm4 : t₄.1 ∈ L3.filter fun b => w ∈ b := mem_filter.mpr ⟨ht4L3, hw4⟩
      have hm5 : t₅.1 ∈ (L3.filter fun b => w ∈ b).erase t₄.1 :=
        mem_erase.mpr ⟨hne45.symm, mem_filter.mpr ⟨ht5L3, hw5⟩⟩
      rw [card_erase_of_mem hm5, card_erase_of_mem hm4]; omega
    have h4 : (L3.filter fun b => w ∈ b).card ≤ 4 := hd4 w
    omega
  have hcomp_ge2 : 2 ≤ (Finset.univ \ HitC).card := by
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]; omega
  obtain ⟨c₁, hc₁, c₂, hc₂, hne12⟩ := one_lt_card.mp (by omega : 1 < (Finset.univ \ HitC).card)
  have hdisj_of : ∀ (t : ↑T) (htc : 4 ≤ (c3 t).1) (hwt : w ∈ t.1) (hd1t : 2 ≤ (t.1.filter fun v => d3 v = 1).card)
      (c : Fin 4), c ∉ HitC → ∀ A : ↑T, c3 A = ⟨c.1, by omega⟩ → Disjoint t.1 A.1 := by
    intro t htc hwt hd1t c hcnot A hAc
    rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra hne
    obtain ⟨v, hv⟩ := nonempty_iff_ne_empty.mpr hne
    obtain ⟨hvt, hvA⟩ := mem_inter.mp hv
    have hAt : A.1 ≠ t.1 := fun h => by
      have : A = t := Subtype.ext h; rw [this] at hAc; have := congrArg Fin.val hAc; dsimp at this; omega
    have hv_ne1 : d3 v ≠ 1 := fun h1 => by
      have hsub : ({t.1, A.1} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b := by
        intro b hb; simp only [mem_insert, mem_singleton] at hb
        rcases hb with rfl | rfl
        · exact mem_filter.mpr ⟨hT_sub t.2, hvt⟩
        · exact mem_filter.mpr ⟨hT_sub A.2, hvA⟩
      have := card_le_card hsub; rw [card_pair hAt.symm] at this; change (L3.filter fun b => v ∈ b).card = 1 at h1; omega
    have hvw : v = w := huniq t hwt hd1t v hvt hv_ne1
    exact hcnot (mem_filter.mpr ⟨mem_univ c, A, hAc, hvw ▸ hvA⟩)
  exact ⟨c₁, c₂, hne12,
    hdisj_of t₄ (by rw [h4c]; decide) hw4 h4d1 c₁ (mem_sdiff.mp hc₁).2,
    hdisj_of t₅ (by rw [h5c]; decide) hw5 h5d1 c₂ (mem_sdiff.mp hc₂).2⟩

/-- Given any `U : Finset (Fin 13)` and key `f : Fin 13 → ℕ`, produces a sorted enumeration `vs : Fin U.card → Fin 13`. -/
lemma exists_sorted_enum (U : Finset (Fin 13)) (f : Fin 13 → ℕ) :
    ∃ vs : Fin U.card → Fin 13, Function.Injective vs ∧ (∀ i, vs i ∈ U) ∧
      (∀ u ∈ U, ∃ i, vs i = u) ∧ (List.ofFn fun i => f (vs i)).Pairwise (· ≤ ·) := by
  let e0 : Fin U.card ≃ ↑U := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
  obtain ⟨p, hp⟩ := exists_monotone_perm U.card (fun i => f (e0 i).1)
  refine ⟨fun i => (e0 (p i)).1, ?_, fun i => (e0 (p i)).2, ?_, ?_⟩
  · intro i j hij; exact p.injective (e0.injective (Subtype.ext hij))
  · intro u hu; refine ⟨p.symm (e0.symm ⟨u, hu⟩), by simp⟩
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_ofFn]
    exact hp ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩ (Fin.le_def.mpr (Nat.le_of_lt hij))

/-- Bijection between color classes containing `v` and blocks in `L3` containing `v` for a proper coloring of `L3`. -/
lemma card_colors_eq_d3 {k : ℕ} (L3 : Finset (Finset (Fin 13))) (c3 : ↑L3 → Fin k)
    (hc3 : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) (v : Fin 13) :
    let S : Fin k → Finset (Fin 13) := fun c => (Finset.univ.filter fun A : ↑L3 => c3 A = c).biUnion (·.1)
    (Finset.univ.filter fun c : Fin k => v ∈ S c).card = (L3.filter fun b => v ∈ b).card := by
  intro S
  refine Finset.card_bij (fun (c : Fin k) (hc : c ∈ Finset.univ.filter fun c => v ∈ S c) =>
      ((mem_biUnion.mp (mem_filter.mp hc).2).choose).1) ?_ ?_ ?_
  · intro c hc
    have hspec := (mem_biUnion.mp (mem_filter.mp hc).2).choose_spec
    exact mem_filter.mpr ⟨((mem_biUnion.mp (mem_filter.mp hc).2).choose).2, hspec.2⟩
  · intro c₁ hc₁ c₂ hc₂ heq
    have h1 := (mem_biUnion.mp (mem_filter.mp hc₁).2).choose_spec
    have h2 := (mem_biUnion.mp (mem_filter.mp hc₂).2).choose_spec
    have hAeq : (mem_biUnion.mp (mem_filter.mp hc₁).2).choose =
        (mem_biUnion.mp (mem_filter.mp hc₂).2).choose := Subtype.ext heq
    have hc1 := (mem_filter.mp h1.1).2
    have hc2 := (mem_filter.mp h2.1).2
    rw [hAeq] at hc1; exact hc1.symm.trans hc2
  · intro b hb
    obtain ⟨hbL3, hvb⟩ := mem_filter.mp hb
    let A : ↑L3 := ⟨b, hbL3⟩
    have hmemS : v ∈ S (c3 A) :=
      mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_univ A, rfl⟩, hvb⟩
    have hfilt : c3 A ∈ Finset.univ.filter (fun c : Fin k => v ∈ S c) :=
      mem_filter.mpr ⟨mem_univ _, hmemS⟩
    refine ⟨c3 A, hfilt, ?_⟩
    have hspec := (mem_biUnion.mp (mem_filter.mp hfilt).2).choose_spec
    set B := (mem_biUnion.mp (mem_filter.mp hfilt).2).choose
    by_contra hne
    have hAB : B ≠ A := fun h => hne (congrArg Subtype.val h)
    exact hc3 B A hAB ⟨v, mem_inter.mpr ⟨hspec.2, hvb⟩⟩ (mem_filter.mp hspec.1).2

/-- Size of a color class union under a proper coloring of `L3`. -/
lemma card_color_union_le {k : ℕ} (L3 : Finset (Finset (Fin 13))) (c3 : ↑L3 → Fin k)
    (c : Fin k) :
    ((Finset.univ.filter fun A : ↑L3 => c3 A = c).biUnion (·.1)).card ≤
      ∑ A ∈ Finset.univ.filter fun A : ↑L3 => c3 A = c, A.1.card :=
  Finset.card_biUnion_le

/-- Sum of `(4 - d3 v)` over `Fin 13` for `L3.card = 11` with one 4-block `b₁` is `18`. -/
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

/-- Helper: `findS1` returns `r0` or `r1` either `= 99` or `< idx + cfg.length` with `ib = 0`. -/
lemma findS1_spec (idx : ℕ) (cfg : List ℕ) :
    let (r0, r1) := findS1 idx cfg
    (r0 = 99 ∨ (idx ≤ r0 ∧ r0 < idx + cfg.length ∧ (c1Type (cfg.getD (r0 - idx) 0)).1 = 0)) ∧
    (r1 = 99 ∨ (idx ≤ r1 ∧ r1 < idx + cfg.length ∧ (c1Type (cfg.getD (r1 - idx) 0)).1 = 0)) := by
  induction cfg generalizing idx with
  | nil => simp [findS1]
  | cons x xs ih =>
    simp only [findS1]
    have hih := ih (idx + 1)
    rcases hih with ⟨h0, h1⟩
    constructor
    · by_cases hx : Nat.beq (c1Type x).1 0 && Nat.beq (c1Type x).2.1 0
      · rw [if_pos hx]; right
        simp only [Bool.and_eq_true, Nat.beq_eq] at hx
        refine ⟨le_rfl, by simp, by simp [hx.1]⟩
      · rw [if_neg hx]
        rcases h0 with h99 | ⟨hge, hlt, hib⟩
        · exact Or.inl h99
        · right; refine ⟨by omega, by simp; omega, ?_⟩
          have hsub : (findS1 (idx + 1) xs).1 - idx = ((findS1 (idx + 1) xs).1 - (idx + 1)) + 1 := by omega
          rw [hsub, List.getD_cons_succ]; exact hib
    · by_cases hx : Nat.beq (c1Type x).1 0 && Nat.beq (c1Type x).2.1 1
      · rw [if_pos hx]; right
        simp only [Bool.and_eq_true, Nat.beq_eq] at hx
        refine ⟨le_rfl, by simp, by simp [hx.1]⟩
      · rw [if_neg hx]
        rcases h1 with h99 | ⟨hge, hlt, hib⟩
        · exact Or.inl h99
        · right; refine ⟨by omega, by simp; omega, ?_⟩
          have hsub : (findS1 (idx + 1) xs).2 - idx = ((findS1 (idx + 1) xs).2 - (idx + 1)) + 1 := by omega
          rw [hsub, List.getD_cons_succ]; exact hib

/-- `buildC1Verts.go` equals `List.ofFn` on `Fin u`. -/
lemma buildC1Verts_go_eq {u : ℕ} (mk : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ) (base : ℕ) (enc : Fin u → ℕ) :
    buildC1Verts.go mk base (List.ofFn enc) =
      List.ofFn fun i : Fin u =>
        let (ib, d, m, _) := c1Type (enc i)
        let deg2 := 12 - 2 * d - ib
        mk (base + i.1) deg2 m (deg2 - (if Nat.beq ib 1 then 8 else 7)) := by
  induction u generalizing base with
  | zero => simp [buildC1Verts.go]
  | succ u ih =>
    rw [List.ofFn_succ, List.ofFn_succ, buildC1Verts.go, ih (base + 1) (fun i : Fin u => enc i.succ)]
    refine congrArg₂ List.cons rfl (congrArg List.ofFn (funext fun i => ?_))
    have h : base + 1 + i.1 = base + i.succ.1 := by simp only [Fin.val_succ]; omega
    simp only [h]

lemma maskOf_eq_zero {m : ℕ} (S : Fin m → Finset (Fin 13)) (v : Fin 13)
    (h0 : Finset.univ.filter (fun c : Fin m => v ∈ S c) = ∅) : maskOf S v = 0 := by
  unfold maskOf; rw [← Finset.sum_filter, h0, Finset.sum_empty]

lemma maskOf_eq_pow2 {m : ℕ} (S : Fin m → Finset (Fin 13)) (v : Fin 13) (c : Fin m)
    (h1 : Finset.univ.filter (fun t : Fin m => v ∈ S t) = {c}) : maskOf S v = pow2 c.1 := by
  unfold maskOf; rw [← Finset.sum_filter, h1, Finset.sum_singleton]

lemma maskOf_eq_add_pow2 {m : ℕ} (S : Fin m → Finset (Fin 13)) (v : Fin 13) (c d : Fin m) (hcd : c ≠ d)
    (h2 : Finset.univ.filter (fun t : Fin m => v ∈ S t) = {c, d}) : maskOf S v = pow2 c.1 + pow2 d.1 := by
  unfold maskOf; rw [← Finset.sum_filter, h2, Finset.sum_pair hcd]

private lemma c1_enc_d1 (c : Fin 5) (hc : c ≠ 4) :
    let m := pow2 c.1
    let idx := match m with | 1 => 2 | 2 => 3 | 4 => 4 | 8 => 5 | _ => 2
    idx < 12 ∧ c1Type idx = (0, 1, m, 3) := by
  fin_cases c <;> first | exact absurd rfl hc | decide

private lemma c1_enc_d2 (c d : Fin 5) (hcd : c ≠ d) (hc : c ≠ 4) (hd : d ≠ 4) :
    let m := pow2 c.1 + pow2 d.1
    let idx := match m with | 3 => 6 | 5 => 7 | 9 => 8 | 6 => 9 | 10 => 10 | 12 => 11 | _ => 6
    idx < 12 ∧ c1Type idx = (0, 2, m, 2) := by
  fin_cases c <;> fin_cases d <;> first | exact absurd rfl hcd | exact absurd rfl hc | exact absurd rfl hd | decide

/-- Factor out the Case 1 recoloring (`t₄, t₅` into `Fin 4`, `b₁ ↦ 4`) so `c5` stays opaque in `close_H3_case1`. -/
lemma exists_case1_coloring (L3 T : Finset (Finset (Fin 13)))
    (b₁ : Finset (Fin 13)) (hb₁L3 : b₁ ∈ L3) (hb₁4 : b₁.card = 4)
    (hT_eq : T = L3.erase b₁)
    (hT3 : ∀ A ∈ T, A.card = 3)
    (hd4 : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 4)
    (c3 : ↑T → Fin 6)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hsz : ∀ c : Fin 6, (Finset.univ.filter fun A : ↑T => c3 A = c).card =
      if c.val < 4 then 2 else 1)
    (t₄ t₅ : ↑T)
    (ht4c : c3 t₄ = 4) (ht5c : c3 t₅ = 5)
    (hd1_4 : 2 ≤ (t₄.1.filter fun v => (L3.filter fun b => v ∈ b).card = 1).card)
    (hd1_5 : 2 ≤ (t₅.1.filter fun v => (L3.filter fun b => v ∈ b).card = 1).card) :
    ∃ (is1b : Bool) (c5 : ↑L3 → Fin 5),
      (∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c5 A ≠ c5 B) ∧
      (∀ A : ↑L3, c5 A = 4 ↔ A.1 = b₁) ∧
      c5 ⟨t₄.1, erase_subset b₁ L3 (hT_eq ▸ t₄.2)⟩ = 0 ∧
      c5 ⟨t₅.1, erase_subset b₁ L3 (hT_eq ▸ t₅.2)⟩ = (if is1b then 0 else 1) ∧
      (∀ c : Fin 5, ((Finset.univ.filter fun A : ↑L3 => c5 A = c).biUnion (·.1)).card ≤
        match c.1 with | 0 => if is1b then 12 else 9 | 1 => if is1b then 6 else 9 | 2 => 6 | 3 => 6 | _ => 4) := by
  have hT_sub : T ⊆ L3 := by rw [hT_eq]; exact erase_subset b₁ L3
  have hmemT : ∀ {A : ↑L3}, A.1 ≠ b₁ → A.1 ∈ T := fun {A} hne => by
    rw [hT_eq]; exact mem_erase.mpr ⟨hne, A.2⟩
  have hne_b1 : ∀ A : ↑T, A.1 ≠ b₁ := fun A => (mem_erase.mp (by rw [← hT_eq]; exact A.2)).1
  have hrecol : ∃ c₁ c₂ : Fin 4,
      (∀ A : ↑T, c3 A = ⟨c₁.1, by omega⟩ → Disjoint t₄.1 A.1) ∧
      (∀ A : ↑T, c3 A = ⟨c₂.1, by omega⟩ → Disjoint t₅.1 A.1) ∧
      (c₁ = c₂ → Disjoint t₄.1 t₅.1) := by
    by_cases hinter : (t₄.1 ∩ t₅.1).Nonempty
    · obtain ⟨c₁, c₂, hne, h1, h2⟩ := exists_two_disj_col4_of_inter L3 T hT_sub hT3 hd4 c3 t₄ t₅ ht4c ht5c hd1_4 hd1_5 hinter
      exact ⟨c₁, c₂, h1, h2, fun h => absurd h hne⟩
    · obtain ⟨c₁, h1⟩ := exists_disj_col4_of_d1_ge2 L3 T hT_sub hT3 hd4 c3 t₄ (by rw [ht4c]; decide) hd1_4
      obtain ⟨c₂, h2⟩ := exists_disj_col4_of_d1_ge2 L3 T hT_sub hT3 hd4 c3 t₅ (by rw [ht5c]; decide) hd1_5
      exact ⟨c₁, c₂, h1, h2, fun _ => Finset.disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hinter)⟩
  obtain ⟨c₁, c₂, hc1_disj, hc2_disj, hc12_disj⟩ := hrecol
  have hperm4 : ∃ σ : Fin 4 ≃ Fin 4, σ c₁ = 0 ∧ (c₁ ≠ c₂ → σ c₂ = 1) := by
    by_cases h12 : c₁ = c₂
    · refine ⟨Equiv.swap c₁ 0, by simp, fun h => absurd h12 h⟩
    · let σ₁ := Equiv.swap c₁ (0 : Fin 4)
      have hne0 : σ₁ c₂ ≠ 0 := by intro h; exact h12 (σ₁.injective (by simp [σ₁, h]))
      refine ⟨σ₁.trans (Equiv.swap (σ₁ c₂) 1), ?_, fun _ => by simp⟩
      simp only [Equiv.trans_apply, σ₁, Equiv.swap_apply_left]
      exact Equiv.swap_apply_of_ne_of_ne hne0.symm (by decide)
  obtain ⟨σ, hσ1, hσ2⟩ := hperm4
  let is1b : Bool := decide (c₁ = c₂)
  have ht4_uniq : ∀ A : ↑T, c3 A = 4 → A = t₄ := fun A hA => by
    have h1 : (Finset.univ.filter fun B : ↑T => c3 B = 4).card = 1 := by simpa using hsz 4
    have ht4m : t₄ ∈ Finset.univ.filter fun B : ↑T => c3 B = 4 := mem_filter.mpr ⟨mem_univ _, ht4c⟩
    have hAm : A ∈ Finset.univ.filter fun B : ↑T => c3 B = 4 := mem_filter.mpr ⟨mem_univ _, hA⟩
    obtain ⟨u, hu⟩ := card_eq_one.mp h1
    rw [hu] at ht4m hAm; rw [mem_singleton.mp hAm, mem_singleton.mp ht4m]
  have ht5_uniq : ∀ A : ↑T, c3 A = 5 → A = t₅ := fun A hA => by
    have h1 : (Finset.univ.filter fun B : ↑T => c3 B = 5).card = 1 := by simpa using hsz 5
    have ht5m : t₅ ∈ Finset.univ.filter fun B : ↑T => c3 B = 5 := mem_filter.mpr ⟨mem_univ _, ht5c⟩
    have hAm : A ∈ Finset.univ.filter fun B : ↑T => c3 B = 5 := mem_filter.mpr ⟨mem_univ _, hA⟩
    obtain ⟨u, hu⟩ := card_eq_one.mp h1
    rw [hu] at ht5m hAm; rw [mem_singleton.mp hAm, mem_singleton.mp ht5m]
  let c5 : ↑L3 → Fin 5 := fun A =>
    if hA : A.1 = b₁ then 4
    else
      let AT : ↑T := ⟨A.1, hmemT hA⟩
      let col := c3 AT
      if hlt : col.1 < 4 then ⟨(σ ⟨col.1, hlt⟩).1, by omega⟩
      else if col = 4 then 0
      else if c₁ = c₂ then 0 else 1
  refine ⟨is1b, c5, ?_, ?_, ?_, ?_, ?_⟩
  · intro A B hAB hinter heq
    have hdisj : Disjoint A.1 B.1 → False := fun hd =>
      not_nonempty_iff_eq_empty.mpr (Finset.disjoint_iff_inter_eq_empty.mp hd) hinter
    by_cases hAb : A.1 = b₁ <;> by_cases hBb : B.1 = b₁
    · exact hAB (Subtype.ext (hAb.trans hBb.symm))
    · simp only [c5, dif_pos hAb, dif_neg hBb] at heq
      split_ifs at heq <;> (have hv := congrArg (Fin.val : Fin 5 → ℕ) heq; dsimp at hv; omega)
    · simp only [c5, dif_neg hAb, dif_pos hBb] at heq
      split_ifs at heq <;> (have hv := congrArg (Fin.val : Fin 5 → ℕ) heq; dsimp at hv; omega)
    · let AT : ↑T := ⟨A.1, hmemT hAb⟩
      let BT : ↑T := ⟨B.1, hmemT hBb⟩
      have hABT : AT ≠ BT := fun h => hAB (Subtype.ext (congrArg (Subtype.val : ↑T → Finset (Fin 13)) h))
      have hne3 : c3 AT ≠ c3 BT := hc3 AT BT hABT hinter
      simp only [c5, dif_neg hAb, dif_neg hBb] at heq
      change (if hlt : (c3 AT).1 < 4 then (⟨(σ ⟨(c3 AT).1, hlt⟩).1, by omega⟩ : Fin 5)
        else if c3 AT = 4 then 0 else if c₁ = c₂ then 0 else 1) =
        (if hlt : (c3 BT).1 < 4 then (⟨(σ ⟨(c3 BT).1, hlt⟩).1, by omega⟩ : Fin 5)
        else if c3 BT = 4 then 0 else if c₁ = c₂ then 0 else 1) at heq
      by_cases ha4 : (c3 AT).1 < 4 <;> by_cases hb4 : (c3 BT).1 < 4
      · simp only [dif_pos ha4, dif_pos hb4] at heq
        have hσeq : σ ⟨(c3 AT).1, ha4⟩ = σ ⟨(c3 BT).1, hb4⟩ := Fin.ext (congrArg (Fin.val : Fin 5 → ℕ) heq)
        exact hne3 (Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) (σ.injective hσeq)))
      · simp only [dif_pos ha4, dif_neg hb4] at heq
        by_cases hB4 : c3 BT = 4
        · rw [if_pos hB4] at heq
          have hσeq : σ ⟨(c3 AT).1, ha4⟩ = σ c₁ := by rw [hσ1]; exact Fin.ext (congrArg (Fin.val : Fin 5 → ℕ) heq)
          have hAc1 : c3 AT = ⟨c₁.1, by omega⟩ := Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) (σ.injective hσeq))
          exact hdisj ((hc1_disj AT hAc1).symm.mono_right (by rw [← ht4_uniq BT hB4]))
        · rw [if_neg hB4] at heq
          have hB5 : c3 BT = 5 := Fin.ext (by have := (c3 BT).2; have : (c3 BT).1 ≠ 4 := fun h => hB4 (Fin.ext h); omega)
          by_cases h12 : c₁ = c₂
          · rw [if_pos h12] at heq
            have hσeq : σ ⟨(c3 AT).1, ha4⟩ = σ c₂ := by rw [← h12, hσ1]; exact Fin.ext (congrArg (Fin.val : Fin 5 → ℕ) heq)
            have hAc2 : c3 AT = ⟨c₂.1, by omega⟩ := Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) (σ.injective hσeq))
            exact hdisj ((hc2_disj AT hAc2).symm.mono_right (by rw [← ht5_uniq BT hB5]))
          · rw [if_neg h12] at heq
            have hσeq : σ ⟨(c3 AT).1, ha4⟩ = σ c₂ := by rw [hσ2 h12]; exact Fin.ext (congrArg (Fin.val : Fin 5 → ℕ) heq)
            have hAc2 : c3 AT = ⟨c₂.1, by omega⟩ := Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) (σ.injective hσeq))
            exact hdisj ((hc2_disj AT hAc2).symm.mono_right (by rw [← ht5_uniq BT hB5]))
      · simp only [dif_neg ha4, dif_pos hb4] at heq
        by_cases hA4 : c3 AT = 4
        · rw [if_pos hA4] at heq
          have hσeq : σ ⟨(c3 BT).1, hb4⟩ = σ c₁ := by rw [hσ1]; exact Fin.ext (congrArg (Fin.val : Fin 5 → ℕ) heq.symm)
          have hBc1 : c3 BT = ⟨c₁.1, by omega⟩ := Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) (σ.injective hσeq))
          exact hdisj ((hc1_disj BT hBc1).mono_left (by rw [← ht4_uniq AT hA4]))
        · rw [if_neg hA4] at heq
          have hA5 : c3 AT = 5 := Fin.ext (by have := (c3 AT).2; have : (c3 AT).1 ≠ 4 := fun h => hA4 (Fin.ext h); omega)
          by_cases h12 : c₁ = c₂
          · rw [if_pos h12] at heq
            have hσeq : σ ⟨(c3 BT).1, hb4⟩ = σ c₂ := by rw [← h12, hσ1]; exact Fin.ext (congrArg (Fin.val : Fin 5 → ℕ) heq.symm)
            have hBc2 : c3 BT = ⟨c₂.1, by omega⟩ := Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) (σ.injective hσeq))
            exact hdisj ((hc2_disj BT hBc2).mono_left (by rw [← ht5_uniq AT hA5]))
          · rw [if_neg h12] at heq
            have hσeq : σ ⟨(c3 BT).1, hb4⟩ = σ c₂ := by rw [hσ2 h12]; exact Fin.ext (congrArg (Fin.val : Fin 5 → ℕ) heq.symm)
            have hBc2 : c3 BT = ⟨c₂.1, by omega⟩ := Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) (σ.injective hσeq))
            exact hdisj ((hc2_disj BT hBc2).mono_left (by rw [← ht5_uniq AT hA5]))
      · simp only [dif_neg ha4, dif_neg hb4] at heq
        have hA45 : c3 AT = 4 ∨ c3 AT = 5 := by have := (c3 AT).2; omega
        have hB45 : c3 BT = 4 ∨ c3 BT = 5 := by have := (c3 BT).2; omega
        rcases hA45 with hA4 | hA5 <;> rcases hB45 with hB4 | hB5
        · exact hne3 (hA4.trans hB4.symm)
        · rw [if_pos hA4, if_neg (by rw [hB5]; decide)] at heq
          by_cases h12 : c₁ = c₂
          · exact hdisj ((hc12_disj h12).mono (by rw [← ht4_uniq AT hA4]) (by rw [← ht5_uniq BT hB5]))
          · rw [if_neg h12] at heq; exact absurd heq (by decide)
        · rw [if_neg (by rw [hA5]; decide), if_pos hB4] at heq
          by_cases h12 : c₁ = c₂
          · exact hdisj ((hc12_disj h12).symm.mono (by rw [← ht5_uniq AT hA5]) (by rw [← ht4_uniq BT hB4]))
          · rw [if_neg h12] at heq; exact absurd heq (by decide)
        · exact hne3 (hA5.trans hB5.symm)
  · intro A; constructor
    · intro hcA; by_contra hAb
      simp only [c5, dif_neg hAb] at hcA
      split_ifs at hcA <;> (have hv := congrArg (Fin.val : Fin 5 → ℕ) hcA; dsimp at hv; omega)
    · intro hAb; simp only [c5, dif_pos hAb]
  · have hne : t₄.1 ≠ b₁ := hne_b1 t₄
    simp only [c5, dif_neg hne]
    let t4' : ↑T := ⟨t₄.1, hmemT (A := ⟨t₄.1, hT_sub t₄.2⟩) hne⟩
    have heq : t4' = t₄ := Subtype.ext rfl
    change (if hlt : (c3 t4').1 < 4 then _ else if c3 t4' = 4 then 0 else _) = 0
    simp only [heq, ht4c]; simp
  · have hne : t₅.1 ≠ b₁ := hne_b1 t₅
    simp only [c5, dif_neg hne]
    let t5' : ↑T := ⟨t₅.1, hmemT (A := ⟨t₅.1, hT_sub t₅.2⟩) hne⟩
    have heq : t5' = t₅ := Subtype.ext rfl
    change (if hlt : (c3 t5').1 < 4 then _ else if c3 t5' = 4 then 0 else _) = _
    simp only [heq, ht5c]
    by_cases h12 : c₁ = c₂ <;> simp [is1b, h12]
  · intro c
    have hle := card_color_union_le L3 c5 c
    by_cases hc4 : c = 4
    · subst hc4
      have hsub : Finset.univ.filter (fun A : ↑L3 => c5 A = 4) ⊆ {⟨b₁, hb₁L3⟩} := by
        intro A hA; rw [mem_singleton]; have hcA := (mem_filter.mp hA).2
        by_contra hne; have hAb : A.1 ≠ b₁ := fun h => hne (Subtype.ext h)
        simp only [c5, dif_neg hAb] at hcA
        split_ifs at hcA <;> (have hv := congrArg (Fin.val : Fin 5 → ℕ) hcA; dsimp at hv; omega)
      exact hle.trans ((sum_le_sum_of_subset hsub).trans (by simp [hb₁4]))
    · have hc_lt4 : c.1 < 4 := by omega
      have hall3 : ∀ A ∈ Finset.univ.filter (fun A : ↑L3 => c5 A = c), A.1.card = 3 := by
        intro A hA; have hcA := (mem_filter.mp hA).2
        have hAb : A.1 ≠ b₁ := fun h => hc4 (by simp only [c5, dif_pos h] at hcA; exact hcA.symm)
        exact hT3 A.1 (hmemT hAb)
      have hsum3 : (∑ A ∈ Finset.univ.filter (fun A : ↑L3 => c5 A = c), A.1.card) =
          3 * (Finset.univ.filter fun A : ↑L3 => c5 A = c).card := by
        rw [Finset.sum_congr rfl hall3, Finset.sum_const, smul_eq_mul, mul_comm]
      let c0 : Fin 4 := σ.symm ⟨c.1, hc_lt4⟩
      have hcnt : (Finset.univ.filter fun A : ↑L3 => c5 A = c).card ≤
          2 + (if c.1 = 0 then 1 else 0) + (if (c₁ = c₂ ∧ c.1 = 0) ∨ (c₁ ≠ c₂ ∧ c.1 = 1) then 1 else 0) := by
        let F0 : Finset ↑T := Finset.univ.filter fun AT : ↑T => c3 AT = ⟨c0.1, by omega⟩
        let Extra : Finset ↑T := (if c.1 = 0 then {t₄} else ∅) ∪
          (if (c₁ = c₂ ∧ c.1 = 0) ∨ (c₁ ≠ c₂ ∧ c.1 = 1) then {t₅} else ∅)
        let G : Finset ↑T := F0 ∪ Extra
        have hmap : (Finset.univ.filter fun A : ↑L3 => c5 A = c).card ≤ G.card := by
          refine card_le_card_of_injOn (fun A : ↑L3 => if h : A.1 = b₁ then t₄ else ⟨A.1, hmemT h⟩) ?_ ?_
          · intro A hA; have hcA := (mem_filter.mp hA).2
            have hAb : A.1 ≠ b₁ := fun h => hc4 (by simp only [c5, dif_pos h] at hcA; exact hcA.symm)
            simp only [dif_neg hAb]
            let AT : ↑T := ⟨A.1, hmemT hAb⟩
            simp only [c5, dif_neg hAb] at hcA
            change (if hlt : (c3 AT).1 < 4 then (⟨(σ ⟨(c3 AT).1, hlt⟩).1, by omega⟩ : Fin 5)
              else if c3 AT = 4 then 0 else if c₁ = c₂ then 0 else 1) = c at hcA
            by_cases hlt : (c3 AT).1 < 4
            · rw [dif_pos hlt] at hcA
              have hσeq : σ ⟨(c3 AT).1, hlt⟩ = ⟨c.1, hc_lt4⟩ := Fin.ext (congrArg (Fin.val : Fin 5 → ℕ) hcA)
              have hATc : c3 AT = ⟨c0.1, by omega⟩ := by
                have := congrArg σ.symm hσeq; simp only [Equiv.symm_apply_apply] at this
                exact Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) this)
              exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hATc⟩)
            · rw [dif_neg hlt] at hcA
              by_cases h4 : c3 AT = 4
              · rw [if_pos h4] at hcA
                have hc0' : c.1 = 0 := (congrArg (Fin.val : Fin 5 → ℕ) hcA).symm
                exact mem_union_right _ (mem_union_left _ (by rw [if_pos hc0']; exact mem_singleton.mpr (ht4_uniq AT h4)))
              · rw [if_neg h4] at hcA
                have h5 : c3 AT = 5 := Fin.ext (by have := (c3 AT).2; have : (c3 AT).1 ≠ 4 := fun h => h4 (Fin.ext h); omega)
                by_cases h12 : c₁ = c₂
                · rw [if_pos h12] at hcA
                  have hc0' : c.1 = 0 := (congrArg (Fin.val : Fin 5 → ℕ) hcA).symm
                  exact mem_union_right _ (mem_union_right _ (by rw [if_pos (Or.inl ⟨h12, hc0'⟩)]; exact mem_singleton.mpr (ht5_uniq AT h5)))
                · rw [if_neg h12] at hcA
                  have hc1' : c.1 = 1 := (congrArg (Fin.val : Fin 5 → ℕ) hcA).symm
                  exact mem_union_right _ (mem_union_right _ (by rw [if_pos (Or.inr ⟨h12, hc1'⟩)]; exact mem_singleton.mpr (ht5_uniq AT h5)))
          · intro A hA B hB heq
            have hA' := mem_coe.mp hA; have hB' := mem_coe.mp hB
            have hAb : A.1 ≠ b₁ := fun h => hc4 (by have := (mem_filter.mp hA').2; simp only [c5, dif_pos h] at this; exact this.symm)
            have hBb : B.1 ≠ b₁ := fun h => hc4 (by have := (mem_filter.mp hB').2; simp only [c5, dif_pos h] at this; exact this.symm)
            simp only [dif_neg hAb, dif_neg hBb] at heq
            exact Subtype.ext (congrArg (Subtype.val : ↑T → Finset (Fin 13)) heq)
        have hF0 : F0.card = 2 := by simpa [F0] using hsz ⟨c0.1, by omega⟩
        have hG : G.card ≤ F0.card + Extra.card := card_union_le _ _
        have hE : Extra.card ≤ (if c.1 = 0 then 1 else 0) + (if (c₁ = c₂ ∧ c.1 = 0) ∨ (c₁ ≠ c₂ ∧ c.1 = 1) then 1 else 0) :=
          (card_union_le _ _).trans (add_le_add (by split_ifs <;> simp) (by split_ifs <;> simp))
        omega
      have hS5_le : ((Finset.univ.filter fun A : ↑L3 => c5 A = c).biUnion (·.1)).card ≤
          3 * (2 + (if c.1 = 0 then 1 else 0) + (if (c₁ = c₂ ∧ c.1 = 0) ∨ (c₁ ≠ c₂ ∧ c.1 = 1) then 1 else 0)) := by
        calc _ ≤ _ := hle
          _ = 3 * (Finset.univ.filter fun A : ↑L3 => c5 A = c).card := hsum3
          _ ≤ _ := Nat.mul_le_mul_left 3 hcnt
      fin_cases c <;> try exact absurd rfl hc4
      all_goals by_cases h12 : c₁ = c₂ <;> simp [is1b, h12] at hS5_le ⊢ <;> omega

lemma buildC1Verts_ofFn (is1b : Bool) (pid : ℕ) {n : ℕ} (f : Fin n → ℕ) :
    let r01 := findS1 4 (List.ofFn f)
    let sIdx := if Nat.ble r01.1 10 then r01.1 else if Nat.ble r01.2 10 then r01.2 else 0
    let mk := fun i deg2 m nd => (deg2, if is1b then m else remap1a pid m, if Nat.beq i sIdx then nd - 1 else nd)
    buildC1Verts is1b pid (List.ofFn f) =
      [mk 0 10 1 3, mk 1 10 1 3, mk 2 10 (if is1b then 1 else 2) 3, mk 3 10 (if is1b then 1 else 2) 3] ++
        (List.ofFn fun i : Fin n =>
          let (ib, d, m, _) := c1Type (f i)
          let deg2 := 12 - 2 * d - ib
          mk (4 + i.1) deg2 m (deg2 - if Nat.beq ib 1 then 8 else 7)) := by
  intro r01 sIdx mk
  unfold buildC1Verts
  exact congrArg ([mk 0 10 1 3, mk 1 10 1 3, mk 2 10 (if is1b then 1 else 2) 3, mk 3 10 (if is1b then 1 else 2) 3] ++ ·)
    (buildC1Verts_go_eq mk 4 f)

end E19H3SmallCases
end

section
/- Kernel-verified witness table for H3 Case 2A (`|P2 ∩ b₁| ≤ 1`, `d1_4, d1_5 ≤ 2`, 5,143 profiles). -/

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

/-- Check popcount and forbidden-color bit for `verts : List (Nat × Nat × Nat)` (`(f45, nd, forbCol)`, `forbCol=4` means none). -/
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
                  walkFrom 0 2 (fun hvs =>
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
                  )
                )
              )
            )
          ) ws
      )
    )
  ) ws

def wit2A_0 : List Nat := [
  0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 5, 12, 12, 3, 3,
  3, 3, 3, 3, 3, 51, 51, 51, 83, 195, 51, 51, 51, 51, 83, 51,
  819, 819, 1331, 3123, 819, 819, 1331, 1331, 21299, 49971, 50483, 21299, 25395, 21299, 807731, 807731,
  615219, 807731, 807731, 414515, 3, 3, 3, 3, 3, 3, 3, 51, 51, 51, 83, 195,
  51, 51, 51, 51, 83, 51, 819, 819, 1331, 3123, 819, 819, 1331, 1587, 21299, 49971,
  50483, 21299, 25395, 25395, 807731, 807731, 615219, 353075, 807731, 811827, 414515, 51, 51, 51, 51, 147,
  51, 819, 819, 1331, 3123, 819, 819, 1331, 1587, 21299, 49971, 50483, 21299, 25395, 25907, 807731,
  807731, 615219, 353075, 807731, 811827, 414515, 819, 819, 2355, 2355, 21299, 49971, 51507, 21299, 25395, 25395,
  807731, 807731, 615219, 353075, 807731, 811827, 414515, 37683, 41779, 37683, 824115, 824115, 369459, 824115, 824115, 430899,
  693043, 5, 5, 5, 5, 5, 5, 5, 53, 53, 53, 85, 197, 53, 53, 53,
  53, 53, 53, 821, 821, 821, 1333, 821, 821, 821, 1333, 13109, 21301, 49973, 13109, 21301,
  21301, 799541, 799541, 676661, 414517, 799541, 807733, 406325, 53, 53, 53, 53, 53, 53, 821, 821,
  821, 1333, 821, 821, 821, 1333, 13109, 21301, 49973, 13109, 21301, 25397, 799541, 799541, 676661, 222005,
  799541, 807733, 406325, 821, 821, 821, 2357, 13109, 21301, 49973, 13109, 21301, 25397, 799541, 799541, 676661,
  222005, 799541, 807733, 406325, 13109, 37685, 37685, 799541, 799541, 693045, 430901, 799541, 824117, 406325, 668469, 85,
  85, 85, 85, 85, 85, 853, 853, 853, 1621, 853, 853, 853, 853, 13141, 13141, 25429
]
def wit2A_1 : List Nat := [
  13141, 13141, 25429, 668501, 799573, 668501, 222037, 406357, 799573, 406357, 853, 853, 853, 853, 13141, 13141,
  25429, 13141, 13141, 25429, 668501, 799573, 668501, 222037, 406357, 799573, 406357, 13141, 13141, 37717, 668501, 799573,
  668501, 430933, 406357, 799573, 406357, 668501, 1365, 1365, 1365, 2389, 13653, 13653, 42325, 13653, 13653, 14677,
  669013, 801109, 669013, 407893, 669013, 669013, 407893, 13653, 13653, 42325, 669013, 632149, 669013, 238933, 669013, 669013,
  238933, 669013, 38229, 38229, 38229, 693589, 693589, 247125, 693589, 693589, 247125, 693589, 824661, 6, 6, 6,
  6, 6, 6, 6, 54, 54, 54, 86, 198, 54, 54, 54, 54, 54, 54, 822,
  822, 822, 1334, 822, 822, 822, 822, 13110, 13110, 21302, 13110, 13110, 13110, 799542, 340790, 602934,
  340790, 340790, 799542, 340790, 54, 54, 54, 54, 54, 54, 822, 822, 822, 1334, 822, 822,
  822, 822, 13110, 13110, 21302, 13110, 13110, 21302, 799542, 340790, 602934, 340790, 340790, 799542, 340790, 822,
  822, 822, 822, 13110, 13110, 21302, 13110, 13110, 21302, 799542, 340790, 602934, 340790, 340790, 799542, 340790,
  13110, 13110, 13110, 799542, 340790, 602934, 340790, 340790, 799542, 340790, 602934, 86, 86, 86, 86, 86,
  86, 854, 854, 854, 1622, 854, 854, 854, 854, 13142, 13142, 13142, 13142, 13142, 13142, 406358,
  340822, 209750, 209750, 209750, 340822, 209750, 854, 854, 854, 854, 13142, 13142, 13142, 13142, 13142, 13142,
  406358, 340822, 209750, 209750, 209750, 340822, 209750, 13142, 13142, 13142, 406358, 340822, 209750, 209750, 209750, 340822,
  209750, 209750, 1366, 1366, 1366, 1366, 13654, 13654, 13654, 13654, 13654, 13654, 669014, 603478, 210262, 210262,
  210262, 210262, 210262, 13654, 13654, 13654, 669014, 603478, 210262, 210262, 210262, 210262, 210262, 210262, 38230, 38230
]
def wit2A_2 : List Nat := [
  38230, 693590, 628054, 234838, 234838, 234838, 234838, 234838, 234838, 628054, 102, 102, 102, 102, 102, 102,
  870, 870, 870, 1638, 870, 870, 870, 870, 13158, 13158, 21350, 13158, 13158, 13158, 799590, 340838,
  602982, 340838, 340838, 340838, 340838, 870, 870, 870, 870, 13158, 13158, 21350, 13158, 13158, 13158, 799590,
  340838, 602982, 340838, 340838, 340838, 340838, 13158, 13158, 13158, 799590, 340838, 602982, 340838, 340838, 340838, 340838,
  602982, 1382, 1382, 1382, 1382, 13670, 13670, 13670, 13670, 13670, 13670, 669030, 603494, 210278, 210278, 210278,
  210278, 210278, 13670, 13670, 13670, 669030, 603494, 210278, 210278, 210278, 210278, 210278, 210278, 38246, 38246, 38246,
  693606, 628070, 234854, 234854, 234854, 234854, 234854, 234854, 628070, 1638, 1638, 1638, 1638, 13926, 13926, 38502,
  13926, 13926, 14950, 801382, 603750, 603750, 342630, 603750, 603750, 342630, 13926, 13926, 38502, 693862, 603750, 603750,
  235110, 603750, 603750, 235110, 603750, 38502, 38502, 38502, 693862, 628326, 235110, 235110, 235110, 235110, 235110, 235110,
  628326, 42598, 42598, 42598, 632422, 632422, 247398, 632422, 632422, 247398, 632422, 632422, 829030, 7, 7, 7,
  7, 7, 7, 55, 55, 55, 103, 55, 55, 55, 55, 87, 823, 823, 1335, 3127,
  823, 823, 1335, 1591, 21303, 49975, 50487, 21303, 25399, 25399, 807735, 811831, 414519, 55, 55, 55,
  55, 151, 823, 823, 1335, 3127, 823, 823, 1335, 1591, 21303, 49975, 50487, 21303, 25399, 25911,
  807735, 811831, 414519, 823, 823, 2359, 2615, 21303, 49975, 51511, 21303, 25399, 26935, 807735, 811831, 414519,
  37687, 41783, 41783, 824119, 828215, 430903, 693047, 87, 87, 87, 87, 87, 855, 855, 855, 1623,
  855, 855, 855, 1623, 13143, 21335, 50007, 13143, 21335, 25431, 799575, 615255, 406359, 855, 855, 855
]
def wit2A_3 : List Nat := [
  2391, 13143, 21335, 50007, 13143, 21335, 25431, 799575, 615255, 406359, 13143, 37719, 41815, 799575, 824151, 406359,
  668503, 1367, 1367, 1367, 2391, 13655, 13655, 42327, 13655, 13655, 26967, 669015, 801111, 407895, 13655, 13655,
  42327, 669015, 693591, 238935, 669015, 38231, 38231, 50519, 693591, 693591, 247127, 693591, 824663, 103, 103, 103,
  103, 103, 871, 871, 871, 1639, 871, 871, 871, 871, 13159, 13159, 21351, 13159, 13159, 21351,
  340839, 799591, 340839, 871, 871, 871, 871, 13159, 13159, 21351, 13159, 13159, 21351, 340839, 799591, 340839,
  13159, 13159, 37735, 340839, 799591, 340839, 602983, 1383, 1383, 1383, 1383, 13671, 13671, 13671, 13671, 13671,
  13671, 210279, 603495, 210279, 13671, 13671, 13671, 210279, 603495, 210279, 210279, 38247, 38247, 38247, 234855, 234855,
  234855, 234855, 628071, 1639, 1639, 1639, 1639, 13927, 13927, 38503, 13927, 13927, 14951, 603751, 603751, 342631,
  13927, 13927, 38503, 603751, 603751, 235111, 603751, 38503, 38503, 38503, 235111, 235111, 235111, 235111, 628327, 42599,
  42599, 50791, 632423, 632423, 247399, 632423, 632423, 829031, 119, 119, 119, 119, 215, 887, 887, 2423,
  887, 887, 1399, 1655, 37751, 38263, 38519, 21367, 25463, 26039, 615287, 414647, 887, 887, 2423, 2679,
  37751, 39287, 39543, 21367, 25463, 26999, 615287, 407927, 37751, 41847, 43383, 631671, 430967, 693111, 1399, 1399,
  1399, 3191, 13687, 38263, 40055, 13687, 22903, 26999, 678263, 407927, 13687, 38263, 42359, 693623, 238967, 669047,
  38263, 38263, 50551, 693623, 247159, 693623, 824695, 1655, 1655, 1655, 1655, 13943, 13943, 38519, 13943, 13943,
  23159, 603767, 342647, 13943, 13943, 38519, 603767, 235127, 603767, 38519, 38519, 38519, 235127, 235127, 235127, 628343,
  42615, 42615, 50807, 632439, 247415, 632439, 632439, 829047, 2935, 2935, 3447, 3703, 39799, 40311, 23415, 27511
]
def wit2A_4 : List Nat := [
  617335, 416695, 39799, 43895, 633719, 433015, 695159, 23415, 52087, 641911, 433015, 678775, 809847, 27511, 27511, 617335,
  371575, 617335, 617335, 813943, 15, 15, 15, 15, 15, 15, 63, 63, 63, 95, 207, 63,
  63, 63, 63, 63, 831, 831, 831, 1343, 831, 831, 831, 831, 13119, 13119, 21311, 13119,
  13119, 340799, 340799, 63, 63, 63, 63, 63, 831, 831, 831, 1343, 831, 831, 831, 831,
  13119, 13119, 21311, 13119, 13119, 340799, 340799, 831, 831, 831, 831, 13119, 13119, 21311, 13119, 13119,
  340799, 340799, 13119, 13119, 340799, 340799, 602943, 95, 95, 95, 95, 95, 863, 863, 863, 1375,
  863, 863, 863, 863, 13151, 13151, 13151, 13151, 13151, 209759, 209759, 863, 863, 863, 863, 13151,
  13151, 13151, 13151, 13151, 209759, 209759, 13151, 13151, 209759, 209759, 209759, 1375, 1375, 1375, 1375, 13663,
  13663, 13663, 13663, 13663, 210271, 210271, 13663, 13663, 210271, 210271, 210271, 21855, 21855, 218463, 218463, 218463,
  611679, 111, 111, 111, 111, 111, 879, 879, 879, 1391, 879, 879, 879, 879, 13167, 13167,
  13167, 13167, 13167, 209775, 209775, 879, 879, 879, 879, 13167, 13167, 13167, 13167, 13167, 209775, 209775,
  13167, 13167, 209775, 209775, 209775, 1391, 1391, 1391, 1391, 13679, 13679, 13679, 13679, 13679, 210287, 210287,
  13679, 13679, 210287, 210287, 210287, 21871, 21871, 218479, 218479, 218479, 611695, 1647, 1647, 1647, 1647, 13935,
  13935, 13935, 13935, 13935, 210543, 210543, 13935, 13935, 210543, 210543, 210543, 22127, 22127, 218735, 218735, 218735,
  611951, 26223, 26223, 222831, 222831, 222831, 616047, 681583, 127, 127, 127, 127, 127, 895, 895, 895,
  1663, 895, 895, 895, 895, 13183, 13183, 13183, 13183, 340863, 340863, 895, 895, 895, 895, 13183
]
def wit2A_5 : List Nat := [
  13183, 13183, 13183, 340863, 340863, 13183, 13183, 340863, 340863, 603007, 1407, 1407, 1407, 1407, 13695, 13695,
  13695, 13695, 210303, 210303, 13695, 13695, 210303, 210303, 210303, 21887, 21887, 218495, 218495, 218495, 611711, 1663,
  1663, 1663, 1663, 13951, 13951, 13951, 13951, 210559, 210559, 13951, 13951, 210559, 210559, 210559, 22143, 22143,
  218751, 218751, 218751, 611967, 26239, 26239, 222847, 222847, 222847, 616063, 681599, 1919, 1919, 1919, 14207, 14207,
  14207, 14207, 604031, 341887, 14207, 14207, 604031, 341887, 604031, 22399, 22399, 219007, 219007, 219007, 612223, 26495,
  26495, 223103, 223103, 223103, 616319, 681855, 46975, 46975, 636799, 374655, 636799, 374655, 440191, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 3, 3, 3, 5, 12, 12, 12, 3, 3, 3,
  3, 3, 3, 3, 99, 83, 51, 51, 51, 51, 51, 83, 195, 51, 51, 51,
  51, 83, 51, 1587, 1331, 819, 819, 1587, 1331, 2355, 819, 819, 819, 1331, 3123, 1331,
  819, 819, 1331, 1331, 49971, 21299, 37683, 21299, 49971, 49971, 38195, 21811, 21299, 49971, 50483, 800051,
  800051, 677171, 431411, 21299, 25395, 21299, 807731, 807731, 615219, 807731, 807731, 414515, 3, 3, 3, 3,
  3, 3, 3, 163, 147, 147, 51, 51, 51, 51, 83, 195, 51, 51, 51, 51,
  83, 51, 1587, 1331, 819, 819, 1587, 1331, 2355, 1331, 819, 819, 1331, 3123, 3123, 819,
  819, 1331, 1587, 49971, 21299, 37683, 21299, 49971, 49971, 38195, 21811, 21299, 49971, 50483, 800051, 800051,
  677171, 431411, 21299, 25395, 25395, 807731, 807731, 615219, 353075, 807731, 811827, 414515, 51, 51, 51, 51,
  147, 51, 1587, 1331, 819, 819, 2611, 2355, 2355, 1331, 819, 819, 1331, 3123, 2355, 819
]
def wit2A_6 : List Nat := [
  819, 1331, 1587, 49971, 21299, 37683, 21299, 49971, 49971, 38195, 21811, 21299, 49971, 50483, 800051, 800051,
  677171, 431411, 21299, 25395, 25907, 807731, 807731, 615219, 353075, 807731, 811827, 414515, 819, 819, 2355, 2355,
  49971, 21299, 37683, 21299, 49971, 49971, 39219, 22835, 21299, 49971, 51507, 801075, 801075, 678195, 432435, 21299,
  25395, 25395, 807731, 807731, 615219, 353075, 807731, 811827, 414515, 37683, 41779, 37683, 824115, 824115, 369459, 824115,
  824115, 430899, 693043, 5, 5, 5, 5, 5, 5, 5, 165, 149, 149, 53, 53, 53,
  53, 85, 197, 53, 53, 53, 53, 53, 53, 1589, 1333, 821, 821, 1589, 1333, 821,
  821, 821, 821, 821, 1333, 1333, 821, 821, 821, 1333, 25397, 21301, 13109, 13109, 25397, 21301,
  37685, 21301, 13109, 21301, 49973, 799541, 799541, 676661, 430901, 13109, 21301, 21301, 799541, 799541, 676661, 414517,
  799541, 807733, 406325, 53, 53, 53, 53, 53, 53, 1589, 1333, 821, 821, 1589, 1333, 821,
  821, 821, 821, 821, 1333, 1333, 821, 821, 821, 1333, 25397, 21301, 13109, 13109, 25397, 21301,
  37685, 21301, 13109, 21301, 49973, 799541, 799541, 676661, 430901, 13109, 21301, 25397, 799541, 799541, 676661, 222005,
  799541, 807733, 406325, 821, 821, 821, 2357, 25397, 21301, 13109, 13109, 25397, 21301, 37685, 21301, 13109,
  21301, 49973, 799541, 799541, 676661, 430901, 13109, 21301, 25397, 799541, 799541, 676661, 222005, 799541, 807733, 406325,
  13109, 37685, 37685, 799541, 799541, 693045, 430901, 799541, 824117, 406325, 668469, 85, 85, 85, 85, 85,
  85, 1621, 1365, 853, 853, 2645, 2389, 2389, 853, 853, 853, 853, 1621, 3221, 853, 853,
  853, 853, 25429, 21333, 13141, 13141, 25429, 37717, 13141, 13141, 13141, 13141, 25429, 668501, 799573, 668501
]
def wit2A_7 : List Nat := [
  430933, 13141, 13141, 25429, 668501, 799573, 668501, 222037, 406357, 799573, 406357, 853, 853, 853, 853, 25429,
  21333, 13141, 13141, 25429, 37717, 13141, 13141, 13141, 13141, 25429, 668501, 799573, 668501, 430933, 13141, 13141,
  25429, 668501, 799573, 668501, 222037, 406357, 799573, 406357, 13141, 13141, 37717, 668501, 799573, 668501, 430933, 406357,
  799573, 406357, 668501, 1365, 1365, 1365, 2389, 42325, 38229, 13653, 13653, 42325, 39253, 42325, 14677, 13653,
  13653, 42325, 670037, 801109, 670037, 432469, 13653, 13653, 14677, 669013, 801109, 669013, 407893, 669013, 669013, 407893,
  13653, 13653, 42325, 669013, 632149, 669013, 238933, 669013, 669013, 238933, 669013, 38229, 38229, 38229, 693589, 693589,
  247125, 693589, 693589, 247125, 693589, 824661, 6, 6, 6, 6, 6, 6, 6, 166, 150, 150,
  54, 54, 54, 54, 86, 198, 54, 54, 54, 54, 54, 54, 1590, 1334, 822, 822,
  1590, 1334, 822, 822, 822, 822, 822, 1334, 1334, 822, 822, 822, 822, 25398, 21302, 13110,
  13110, 25398, 21302, 13110, 13110, 13110, 13110, 21302, 799542, 340790, 602934, 340790, 13110, 13110, 13110, 799542,
  340790, 602934, 340790, 340790, 799542, 340790, 54, 54, 54, 54, 54, 54, 1590, 1334, 822, 822,
  1590, 1334, 822, 822, 822, 822, 822, 1334, 1334, 822, 822, 822, 822, 25398, 21302, 13110,
  13110, 25398, 21302, 13110, 13110, 13110, 13110, 21302, 799542, 340790, 602934, 340790, 13110, 13110, 21302, 799542,
  340790, 602934, 340790, 340790, 799542, 340790, 822, 822, 822, 822, 25398, 21302, 13110, 13110, 25398, 21302,
  13110, 13110, 13110, 13110, 21302, 799542, 340790, 602934, 340790, 13110, 13110, 21302, 799542, 340790, 602934, 340790,
  340790, 799542, 340790, 13110, 13110, 13110, 799542, 340790, 602934, 340790, 340790, 799542, 340790, 602934, 86, 86
]
def wit2A_8 : List Nat := [
  86, 86, 86, 86, 1622, 1366, 854, 854, 2646, 2390, 2390, 854, 854, 854, 854, 1622,
  3222, 854, 854, 854, 854, 25430, 21334, 13142, 13142, 25430, 21334, 13142, 13142, 13142, 13142, 13142,
  406358, 340822, 602966, 340822, 13142, 13142, 13142, 406358, 340822, 209750, 209750, 209750, 340822, 209750, 854, 854,
  854, 854, 25430, 21334, 13142, 13142, 25430, 21334, 13142, 13142, 13142, 13142, 13142, 406358, 340822, 602966,
  340822, 13142, 13142, 13142, 406358, 340822, 209750, 209750, 209750, 340822, 209750, 13142, 13142, 13142, 406358, 340822,
  209750, 209750, 209750, 340822, 209750, 209750, 1366, 1366, 1366, 1366, 42326, 38230, 13654, 13654, 42326, 38230,
  13654, 13654, 13654, 13654, 13654, 669014, 603478, 603478, 234838, 13654, 13654, 13654, 669014, 603478, 210262, 210262,
  210262, 210262, 210262, 13654, 13654, 13654, 669014, 603478, 210262, 210262, 210262, 210262, 210262, 210262, 38230, 38230,
  38230, 693590, 628054, 234838, 234838, 234838, 234838, 234838, 234838, 628054, 102, 102, 102, 102, 102, 102,
  1638, 1382, 870, 870, 2662, 2406, 2406, 870, 870, 870, 870, 1638, 3238, 870, 870, 870,
  870, 25446, 21350, 13158, 13158, 25446, 21350, 13158, 13158, 13158, 13158, 21350, 799590, 602982, 602982, 234342,
  13158, 13158, 13158, 799590, 340838, 602982, 340838, 340838, 340838, 340838, 870, 870, 870, 870, 25446, 21350,
  13158, 13158, 25446, 21350, 13158, 13158, 13158, 13158, 21350, 799590, 602982, 602982, 234342, 13158, 13158, 13158,
  799590, 340838, 602982, 340838, 340838, 340838, 340838, 13158, 13158, 13158, 799590, 340838, 602982, 340838, 340838, 340838,
  340838, 602982, 1382, 1382, 1382, 1382, 42342, 38246, 13670, 13670, 42342, 38246, 13670, 13670, 13670, 13670,
  13670, 669030, 603494, 603494, 234854, 13670, 13670, 13670, 669030, 603494, 210278, 210278, 210278, 210278, 210278, 13670
]
def wit2A_9 : List Nat := [
  13670, 13670, 669030, 603494, 210278, 210278, 210278, 210278, 210278, 210278, 38246, 38246, 38246, 693606, 628070, 234854,
  234854, 234854, 234854, 234854, 234854, 628070, 1638, 1638, 1638, 1638, 42598, 38502, 13926, 13926, 42598, 38502,
  38502, 14950, 13926, 13926, 38502, 801382, 604774, 604774, 236134, 13926, 13926, 14950, 801382, 603750, 603750, 342630,
  603750, 603750, 342630, 13926, 13926, 38502, 693862, 603750, 603750, 235110, 603750, 603750, 235110, 603750, 38502, 38502,
  38502, 693862, 628326, 235110, 235110, 235110, 235110, 235110, 235110, 628326, 42598, 42598, 42598, 632422, 632422, 247398,
  632422, 632422, 247398, 632422, 632422, 829030, 7, 7, 7, 7, 7, 7, 55, 55, 55, 103,
  55, 55, 55, 55, 87, 55, 823, 823, 1335, 3127, 823, 823, 1335, 1591, 42295, 38199,
  38199, 13879, 21303, 49975, 50487, 21303, 25399, 25399, 807735, 807735, 615223, 353079, 811831, 811831, 615735, 353079,
  807735, 811831, 12935995, 12935995, 10839355, 6054715, 414519, 55, 55, 55, 55, 151, 55, 823, 823, 1335,
  3127, 823, 823, 1335, 1591, 42295, 38199, 38199, 13879, 21303, 49975, 50487, 21303, 25399, 25911, 807735,
  807735, 615223, 353079, 811831, 811831, 615735, 353175, 807735, 811831, 12805015, 12805015, 10838935, 6906775, 414519, 823, 823,
  2359, 2615, 43319, 39223, 39223, 14903, 21303, 49975, 51511, 21303, 25399, 26935, 807735, 807735, 615223, 353079,
  811831, 811831, 616759, 354615, 807735, 811831, 12806455, 12806455, 10840375, 6908215, 414519, 37687, 41783, 41783, 824119, 824119,
  631607, 369463, 828215, 828215, 631607, 370999, 824119, 828215, 12822839, 12822839, 10856759, 6924599, 430903, 693047, 87, 87,
  87, 87, 87, 87, 855, 855, 855, 1623, 855, 855, 855, 1623, 41815, 37719, 37719, 13911,
  13143, 21335, 50007, 13143, 21335, 25431, 799575, 799575, 676695, 222039, 680791, 615255, 615255, 353175, 799575, 615255
]
def wit2A_10 : List Nat := [
  12805015, 12805015, 10838935, 6906775, 406359, 855, 855, 855, 2391, 41815, 37719, 37719, 14679, 13143, 21335, 50007,
  13143, 21335, 25431, 799575, 799575, 676695, 222039, 680791, 615255, 615255, 223575, 799575, 615255, 10709335, 12794455, 10709335,
  3828055, 406359, 13143, 37719, 41815, 799575, 799575, 693079, 430935, 824151, 824151, 631639, 369495, 799575, 824151, 12821335,
  12821335, 10855255, 6923095, 406359, 668503, 1367, 1367, 1367, 2391, 42327, 38231, 38231, 14679, 13655, 13655, 42327,
  13655, 13655, 26967, 669015, 801111, 669015, 407895, 801111, 801111, 678231, 223575, 669015, 801111, 10709335, 12794967, 10709335,
  3828055, 407895, 13655, 13655, 42327, 669015, 632151, 669015, 238935, 693591, 632151, 693591, 238935, 669015, 693591, 10724695,
  12822871, 10724695, 3843415, 238935, 669015, 38231, 38231, 50519, 693591, 640343, 693591, 247127, 693591, 640343, 693591, 247127,
  693591, 693591, 10732887, 12831063, 10732887, 3851607, 247127, 693591, 824663, 103, 103, 103, 103, 103, 103, 871,
  871, 871, 1639, 871, 871, 871, 871, 25447, 21351, 13159, 13159, 13159, 13159, 21351, 13159, 13159,
  21351, 799591, 340839, 602983, 340839, 799591, 799591, 611175, 349095, 340839, 799591, 12800935, 12800935, 10834855, 6902695, 340839,
  871, 871, 871, 871, 25447, 21351, 13159, 13159, 13159, 13159, 21351, 13159, 13159, 21351, 799591, 340839,
  602983, 340839, 799591, 799591, 611175, 342375, 340839, 799591, 12794215, 12794215, 10828135, 6895975, 340839, 13159, 13159, 37735,
  799591, 340839, 602983, 340839, 799591, 799591, 627559, 365415, 340839, 799591, 12817255, 12817255, 10851175, 6919015, 340839, 602983,
  1383, 1383, 1383, 1383, 42343, 38247, 13671, 13671, 13671, 13671, 13671, 13671, 13671, 13671, 669031, 603495,
  210279, 210279, 669031, 603495, 603495, 342375, 210279, 603495, 12794215, 12794215, 10828135, 6895975, 210279, 13671, 13671, 13671,
  669031, 603495, 210279, 210279, 669031, 603495, 603495, 234855, 210279, 603495, 10720615, 9676135, 10720615, 3839335, 210279, 210279
]
def wit2A_11 : List Nat := [
  38247, 38247, 38247, 693607, 628071, 234855, 234855, 693607, 628071, 234855, 234855, 234855, 234855, 10720615, 9684327, 10720615,
  3839335, 234855, 234855, 628071, 1639, 1639, 1639, 1639, 42599, 38503, 38503, 14951, 13927, 13927, 38503, 13927,
  13927, 14951, 801383, 603751, 603751, 342631, 801383, 603751, 603751, 342631, 603751, 603751, 12794983, 9779815, 9779815, 5847655,
  342631, 13927, 13927, 38503, 693863, 603751, 603751, 235111, 693863, 603751, 603751, 235111, 603751, 603751, 12819047, 9672295,
  9672295, 3774055, 235111, 603751, 38503, 38503, 38503, 693863, 628327, 235111, 235111, 693863, 628327, 235111, 235111, 235111,
  235111, 12819047, 9672295, 9672295, 3774055, 235111, 235111, 628327, 42599, 42599, 50791, 706151, 632423, 632423, 247399, 706151,
  632423, 632423, 247399, 632423, 632423, 12831335, 9684583, 9684583, 3786343, 247399, 632423, 632423, 829031, 119, 119, 119,
  119, 215, 887, 887, 2423, 887, 887, 1399, 1655, 37751, 38263, 38519, 21367, 25463, 26039, 811959,
  615351, 615351, 353211, 615287, 414647, 887, 887, 2423, 2679, 37751, 39287, 39543, 21367, 25463, 26999, 682359,
  616823, 616823, 223671, 615287, 407927, 37751, 41847, 43383, 698743, 633207, 633207, 240055, 631671, 430967, 693111, 1399,
  1399, 1399, 3191, 13687, 38263, 40055, 13687, 22903, 26999, 682359, 616823, 616823, 224375, 678263, 407927, 13687,
  38263, 42359, 697719, 632183, 632183, 240759, 693623, 238967, 669047, 38263, 38263, 50551, 705911, 640375, 640375, 248951,
  693623, 247159, 693623, 824695, 1655, 1655, 1655, 1655, 13943, 13943, 38519, 13943, 13943, 23159, 678519, 612983,
  612983, 224375, 603767, 342647, 13943, 13943, 38519, 693879, 628343, 628343, 240759, 603767, 235127, 603767, 38519, 38519,
  38519, 693879, 628343, 628343, 247415, 235127, 235127, 235127, 628343, 42615, 42615, 50807, 706167, 632439, 632439, 247415,
  632439, 247415, 632439, 632439, 829047, 2935, 2935, 3447, 3703, 39799, 40311, 23415, 27511, 617335, 416695, 39799
]
def wit2A_12 : List Nat := [
  43895, 633719, 433015, 695159, 23415, 52087, 641911, 433015, 678775, 809847, 27511, 27511, 617335, 371575, 617335, 617335,
  813943, 15, 15, 15, 15, 15, 15, 15, 63, 63, 63, 95, 207, 63, 63, 63,
  63, 63, 1599, 1343, 831, 831, 831, 831, 831, 1343, 831, 831, 831, 831, 25407, 21311,
  13119, 13119, 25407, 21311, 13119, 13119, 13119, 13119, 21311, 799551, 340799, 602943, 340799, 13119, 13119, 340799,
  340799, 63, 63, 63, 63, 63, 1599, 1343, 831, 831, 831, 831, 831, 1343, 831, 831,
  831, 831, 25407, 21311, 13119, 13119, 25407, 21311, 13119, 13119, 13119, 13119, 21311, 799551, 340799, 602943,
  340799, 13119, 13119, 340799, 340799, 831, 831, 831, 831, 25407, 21311, 13119, 13119, 25407, 21311, 13119,
  13119, 13119, 13119, 21311, 799551, 340799, 602943, 340799, 13119, 13119, 340799, 340799, 13119, 13119, 340799, 340799,
  602943, 95, 95, 95, 95, 95, 1631, 1375, 863, 863, 863, 863, 863, 1375, 863, 863,
  863, 863, 25439, 21343, 13151, 13151, 25439, 21343, 13151, 13151, 13151, 13151, 13151, 406367, 340831, 602975,
  340831, 13151, 13151, 209759, 209759, 863, 863, 863, 863, 25439, 21343, 13151, 13151, 25439, 21343, 13151,
  13151, 13151, 13151, 13151, 406367, 340831, 602975, 340831, 13151, 13151, 209759, 209759, 13151, 13151, 209759, 209759,
  209759, 1375, 1375, 1375, 1375, 25951, 21855, 13663, 13663, 25951, 21855, 13663, 13663, 13663, 13663, 13663,
  406879, 341343, 603487, 341343, 13663, 13663, 210271, 210271, 13663, 13663, 210271, 210271, 210271, 21855, 21855, 218463,
  218463, 218463, 611679, 111, 111, 111, 111, 111, 1647, 1391, 879, 879, 879, 879, 879, 1391,
  879, 879, 879, 879, 25455, 21359, 13167, 13167, 25455, 21359, 13167, 13167, 13167, 13167, 13167, 406383
]
def wit2A_13 : List Nat := [
  340847, 602991, 340847, 13167, 13167, 209775, 209775, 879, 879, 879, 879, 25455, 21359, 13167, 13167, 25455,
  21359, 13167, 13167, 13167, 13167, 13167, 406383, 340847, 602991, 340847, 13167, 13167, 209775, 209775, 13167, 13167,
  209775, 209775, 209775, 1391, 1391, 1391, 1391, 25967, 21871, 13679, 13679, 25967, 21871, 13679, 13679, 13679,
  13679, 13679, 406895, 341359, 603503, 341359, 13679, 13679, 210287, 210287, 13679, 13679, 210287, 210287, 210287, 21871,
  21871, 218479, 218479, 218479, 611695, 1647, 1647, 1647, 1647, 26223, 22127, 13935, 13935, 26223, 22127, 13935,
  13935, 13935, 13935, 13935, 407151, 341615, 603759, 341615, 13935, 13935, 210543, 210543, 13935, 13935, 210543, 210543,
  210543, 22127, 22127, 218735, 218735, 218735, 611951, 26223, 26223, 222831, 222831, 222831, 616047, 681583, 127, 127,
  127, 127, 127, 895, 895, 895, 1663, 895, 895, 895, 895, 25471, 21375, 13183, 13183, 13183,
  13183, 13183, 13183, 799615, 340863, 603007, 340863, 340863, 340863, 895, 895, 895, 895, 25471, 21375, 13183,
  13183, 13183, 13183, 13183, 13183, 799615, 340863, 603007, 340863, 340863, 340863, 13183, 13183, 799615, 340863, 603007,
  340863, 340863, 340863, 603007, 1407, 1407, 1407, 1407, 25983, 21887, 13695, 13695, 13695, 13695, 13695, 13695,
  406911, 341375, 210303, 210303, 210303, 210303, 13695, 13695, 406911, 341375, 210303, 210303, 210303, 210303, 210303, 21887,
  21887, 677247, 611711, 218495, 218495, 218495, 218495, 218495, 611711, 1663, 1663, 1663, 1663, 26239, 22143, 13951,
  13951, 13951, 13951, 13951, 13951, 407167, 341631, 210559, 210559, 210559, 210559, 13951, 13951, 407167, 341631, 210559,
  210559, 210559, 210559, 210559, 22143, 22143, 677503, 611967, 218751, 218751, 218751, 218751, 218751, 611967, 26239, 26239,
  681599, 616063, 222847, 222847, 222847, 222847, 222847, 616063, 681599, 1919, 1919, 1919, 14207, 14207, 14207, 14207
]
def wit2A_14 : List Nat := [
  604031, 341887, 14207, 14207, 604031, 341887, 604031, 22399, 22399, 219007, 219007, 219007, 612223, 26495, 26495, 223103,
  223103, 223103, 616319, 681855, 46975, 46975, 636799, 374655, 636799, 374655, 440191, 1, 1, 1, 1, 1,
  1, 1, 1, 49, 49, 49, 81, 193, 193, 19, 19, 19, 19, 19, 19, 19,
  1555, 1299, 787, 787, 787, 787, 787, 1299, 3091, 3091, 307, 307, 307, 1075, 1107, 41267,
  37171, 37171, 13363, 12595, 20787, 49459, 50227, 4915, 17203, 17715, 17715, 791347, 791347, 607027, 344883, 803635,
  803635, 607539, 410931, 791347, 803635, 804147, 12813619, 12813619, 10847539, 6915379, 283443, 287539, 12866355, 4608819, 19, 19,
  19, 19, 19, 19, 19, 2579, 2323, 2323, 787, 787, 787, 787, 1299, 3091, 3091, 307,
  307, 307, 1075, 1107, 41267, 37171, 37171, 13363, 12595, 20787, 49459, 50227, 4915, 17203, 17715, 17971,
  791347, 791347, 607027, 344883, 803635, 803635, 607539, 361779, 791347, 803635, 804147, 12813619, 12813619, 10847539, 6915379, 283443,
  287539, 12866355, 4608819, 307, 307, 307, 1075, 1171, 41267, 37171, 37171, 13363, 12595, 20787, 49459, 50227,
  4915, 17203, 17715, 17971, 791347, 791347, 607027, 344883, 803635, 803635, 607539, 361779, 791347, 803635, 804147, 12813619,
  12813619, 10847539, 6915379, 283443, 287539, 12866355, 4608819, 4915, 17203, 18739, 18739, 791347, 791347, 607027, 344883, 803635,
  803635, 608563, 346419, 791347, 803635, 805171, 12798259, 12798259, 10832179, 6900019, 283443, 287539, 12866355, 4608819, 299827, 303923,
  12882739, 4625203, 4887347, 21, 21, 21, 21, 21, 21, 21, 2581, 2325, 2325, 789, 789, 789,
  789, 1301, 3093, 3093, 309, 309, 309, 309, 1077, 24885, 20789, 12597, 12597, 12597, 12597, 20789,
  49461, 4917, 4917, 17205, 34101, 398133, 791349, 660277, 398133, 791349, 791349, 607029, 361269, 398133, 791349, 803637
]
def wit2A_15 : List Nat := [
  12813109, 12813109, 10847029, 6914869, 275253, 283445, 12858165, 4600629, 309, 309, 309, 309, 1077, 24885, 20789, 12597,
  12597, 12597, 12597, 20789, 49461, 4917, 4917, 17205, 34101, 398133, 791349, 660277, 398133, 791349, 791349, 607029,
  361269, 398133, 791349, 803637, 12813109, 12813109, 10847029, 6914869, 275253, 283445, 12858165, 4600629, 4917, 4917, 17205, 18741,
  398133, 791349, 660277, 398133, 791349, 791349, 607029, 361269, 398133, 791349, 803637, 12813109, 12813109, 10847029, 6914869, 275253,
  283445, 12858165, 4600629, 275253, 299829, 12858165, 4600629, 4862773, 341, 341, 341, 341, 597, 41301, 37205, 37205,
  12885, 12629, 12629, 24917, 25173, 4949, 4949, 4949, 33621, 398165, 791381, 660309, 398165, 660309, 598869, 660309,
  230229, 398165, 398165, 795477, 10715989, 12813141, 10715989, 6914901, 144213, 275285, 12727125, 2503509, 4949, 4949, 4949, 33621,
  398165, 791381, 660309, 398165, 660309, 598869, 660309, 230229, 398165, 398165, 795477, 10715989, 12813141, 10715989, 6914901, 144213,
  275285, 12727125, 2503509, 144213, 275285, 12727125, 2503509, 2765653, 5461, 5461, 9557, 10581, 660821, 599381, 660821, 206165,
  664917, 600405, 664917, 207189, 660821, 660821, 664917, 10692949, 12790101, 10692949, 6891861, 144725, 144725, 10630485, 2505045, 144725,
  144725, 10630485, 2336085, 2766165, 169301, 169301, 10655061, 2344277, 2790741, 2921813, 22, 22, 22, 22, 22, 22,
  22, 2582, 2326, 2326, 790, 790, 790, 790, 1302, 3094, 3094, 310, 310, 310, 310, 310,
  24886, 20790, 12598, 12598, 12598, 12598, 12598, 20790, 4918, 4918, 4918, 17206, 398134, 332598, 201526, 201526,
  398134, 332598, 594742, 332598, 201526, 332598, 791350, 12784438, 12784438, 10818358, 6886198, 78646, 275254, 12661558, 4535094, 310,
  310, 310, 310, 310, 24886, 20790, 12598, 12598, 12598, 12598, 12598, 20790, 4918, 4918, 4918, 17206,
  398134, 332598, 201526, 201526, 398134, 332598, 594742, 332598, 201526, 332598, 791350, 12784438, 12784438, 10818358, 6886198, 78646
]
def wit2A_16 : List Nat := [
  275254, 12661558, 4535094, 4918, 4918, 4918, 17206, 398134, 332598, 201526, 201526, 398134, 332598, 594742, 332598, 201526,
  332598, 791350, 12784438, 12784438, 10818358, 6886198, 78646, 275254, 12661558, 4535094, 78646, 275254, 12661558, 4535094, 4797238, 342,
  342, 342, 342, 342, 24918, 20822, 12630, 12630, 12630, 12630, 12630, 24918, 4950, 4950, 4950, 4950,
  398166, 332630, 201558, 201558, 398166, 594774, 201558, 201558, 201558, 201558, 398166, 10687318, 12784470, 10687318, 6886230, 78678,
  78678, 6370134, 4404054, 4950, 4950, 4950, 4950, 398166, 332630, 201558, 201558, 398166, 594774, 201558, 201558, 201558,
  201558, 398166, 10687318, 12784470, 10687318, 6886230, 78678, 78678, 6370134, 4404054, 78678, 78678, 6370134, 4404054, 4404054, 5462,
  5462, 5462, 9558, 660822, 595286, 202070, 202070, 660822, 599382, 660822, 206166, 202070, 202070, 660822, 10691926, 9643350,
  9643350, 3745110, 79190, 79190, 10564950, 2307414, 79190, 79190, 10564950, 2307414, 2307414, 103766, 103766, 10589526, 2331990, 2331990,
  2725206, 358, 358, 358, 358, 358, 24934, 20838, 12646, 12646, 12646, 12646, 12646, 24934, 4966, 4966,
  4966, 4966, 398182, 332646, 201574, 201574, 398182, 332646, 201574, 201574, 201574, 201574, 332646, 12784486, 9638758, 9638758,
  3740518, 78694, 78694, 5321574, 1389414, 4966, 4966, 4966, 4966, 398182, 332646, 201574, 201574, 398182, 332646, 201574,
  201574, 201574, 201574, 332646, 12784486, 9638758, 9638758, 3740518, 78694, 78694, 5321574, 1389414, 78694, 78694, 5321574, 1389414,
  1651558, 5478, 5478, 5478, 5478, 660838, 595302, 202086, 202086, 660838, 595302, 202086, 202086, 202086, 202086, 202086,
  10687846, 9639270, 9639270, 3741030, 79206, 79206, 3224934, 1258854, 79206, 79206, 3224934, 1258854, 1258854, 103782, 103782, 3249510,
  1283430, 1283430, 1676646, 5734, 5734, 5734, 5734, 661094, 595558, 202342, 202342, 661094, 595558, 595558, 203366, 202342,
  202342, 595558, 12786278, 9640550, 9640550, 3742310, 79462, 79462, 9516646, 1391206, 79462, 79462, 9516646, 1283686, 1652326, 104038
]
def wit2A_17 : List Nat := [
  104038, 3249766, 1283686, 1283686, 1676902, 108134, 108134, 9545318, 1295974, 1680998, 1680998, 1877606, 23, 23, 23, 23,
  23, 23, 23, 791, 791, 791, 1559, 51925485847, 311, 311, 311, 1079, 1111, 12599, 20791, 49463,
  50231, 4919, 17207, 17719, 17975, 689463, 623927, 623927, 230967, 791351, 803639, 820535, 283447, 287543, 13128503, 13128503,
  9724727, 5792567, 13128503, 8803127, 311, 311, 311, 1079, 1175, 12599, 20791, 49463, 50231, 4919, 17207, 17719,
  17975, 689463, 623927, 623927, 230967, 791351, 803639, 820535, 283447, 287543, 13128503, 13128503, 9724727, 5792567, 13128503, 8803127,
  4919, 17207, 18743, 18999, 674103, 608567, 608567, 215607, 791351, 803639, 805175, 283447, 287543, 13128503, 13128503, 9724727,
  5792567, 13128503, 8803127, 299831, 303927, 12882743, 12882743, 9741111, 5546807, 12882743, 4625207, 4887351, 343, 343, 343, 343,
  1111, 12631, 12631, 24919, 49751, 4951, 4951, 17239, 9815, 688983, 623447, 623447, 230999, 398167, 791383, 820055,
  275287, 545623, 13120343, 13120343, 11031383, 3695447, 13120343, 8794967, 4951, 4951, 17239, 35159, 688983, 623447, 623447, 231767,
  398167, 791383, 820055, 275287, 545623, 13120343, 13120343, 11031383, 3695447, 13120343, 8794967, 275287, 299863, 13120343, 13120343, 10785623,
  6853463, 13120343, 8794967, 4862807, 5463, 5463, 9559, 35159, 689495, 623959, 623959, 231767, 660823, 660823, 689495, 144727,
  537943, 11023703, 12728663, 11023703, 6830423, 11023703, 2505047, 144727, 537943, 11023703, 9610583, 11023703, 3319127, 11023703, 2336087, 2766167,
  169303, 169303, 10655063, 9618775, 10655063, 3327319, 10655063, 2344279, 2790743, 2921815, 359, 359, 359, 359, 359, 12647,
  12647, 12647, 24935, 4967, 4967, 4967, 17255, 660327, 594791, 594791, 230247, 201575, 332647, 791399, 78695, 275303,
  12661607, 12661607, 9712487, 5780327, 12661607, 8729447, 4967, 4967, 4967, 17255, 660327, 594791, 594791, 230247, 201575, 332647,
  791399, 78695, 275303, 12661607, 12661607, 9712487, 5780327, 12661607, 8729447, 78695, 275303, 12661607, 12661607, 9712487, 5780327, 12661607
]
def wit2A_18 : List Nat := [
  8729447, 4797287, 5479, 5479, 5479, 9575, 660839, 595303, 595303, 230759, 202087, 202087, 660839, 79207, 79207, 10564967,
  9581927, 10564967, 3683687, 10564967, 8598887, 79207, 79207, 10564967, 9581927, 10564967, 3683687, 10564967, 8598887, 8598887, 103783, 103783,
  10589543, 9606503, 10589543, 3315047, 10589543, 2332007, 2332007, 2725223, 5735, 5735, 5735, 5735, 661095, 595559, 595559, 203367,
  202343, 202343, 595559, 79463, 79463, 12663399, 9516647, 9516647, 5323367, 9516647, 1391207, 79463, 79463, 10589799, 9516647, 9516647,
  3249767, 9516647, 1283687, 1652327, 104039, 104039, 10589799, 9541223, 3249767, 3249767, 3249767, 1283687, 1283687, 1676903, 108135, 108135,
  10602087, 9545319, 9545319, 3262055, 9545319, 1295975, 1680999, 1680999, 1877607, 375, 375, 375, 1143, 2263, 12663, 37239,
  38007, 4983, 17271, 34167, 34423, 607095, 623991, 624247, 545655, 549751, 9986935, 8803255, 4983, 17271, 18807, 19063,
  607095, 608631, 608887, 545655, 549751, 9986935, 8796535, 299895, 303991, 9741175, 8819575, 4887415, 5495, 5495, 34167, 19575,
  660855, 623991, 609399, 537975, 547191, 11032951, 8796535, 537975, 562551, 11048311, 8627575, 9057655, 169335, 562551, 11048311, 8635767,
  2790775, 2921847, 5751, 5751, 5751, 34423, 202359, 595575, 624247, 79479, 538231, 9975415, 8731255, 79479, 538231, 9975415,
  8623735, 8992375, 104055, 104055, 10589815, 8623735, 8623735, 2725495, 108151, 108151, 9545335, 1295991, 1681015, 1681015, 1877623, 7031,
  19319, 36215, 36471, 609143, 626039, 547703, 551799, 9988983, 8805303, 301943, 306039, 9743223, 8821623, 4889463, 547703, 314231,
  9751415, 8821623, 9067383, 9198455, 93047, 551799, 9988983, 8760183, 9005943, 9005943, 1862519, 31, 31, 31, 31, 31,
  31, 799, 799, 799, 1311, 3103, 319, 319, 319, 319, 319, 24895, 20799, 12607, 12607, 12607,
  12607, 12607, 20799, 4927, 4927, 4927, 398143, 332607, 201535, 201535, 201535, 332607, 78655, 275263, 12661567, 319,
  319, 319, 319, 319, 24895, 20799, 12607, 12607, 12607, 12607, 12607, 20799, 4927, 4927, 4927, 398143
]
def wit2A_19 : List Nat := [
  332607, 201535, 201535, 201535, 332607, 78655, 275263, 12661567, 4927, 4927, 4927, 398143, 332607, 201535, 201535, 201535,
  332607, 78655, 275263, 12661567, 78655, 275263, 12661567, 351, 351, 351, 351, 351, 24927, 20831, 12639, 12639,
  12639, 12639, 12639, 20831, 4959, 4959, 4959, 398175, 332639, 201567, 201567, 201567, 201567, 78687, 78687, 6370143,
  4959, 4959, 4959, 398175, 332639, 201567, 201567, 201567, 201567, 78687, 78687, 6370143, 78687, 78687, 6370143, 5471,
  5471, 5471, 398687, 333151, 202079, 202079, 202079, 202079, 79199, 79199, 6370655, 79199, 79199, 6370655, 87391, 87391,
  10573151, 367, 367, 367, 367, 367, 24943, 20847, 12655, 12655, 12655, 12655, 12655, 20847, 4975, 4975,
  4975, 398191, 332655, 201583, 201583, 201583, 201583, 78703, 78703, 3224431, 4975, 4975, 4975, 398191, 332655, 201583,
  201583, 201583, 201583, 78703, 78703, 3224431, 78703, 78703, 3224431, 5487, 5487, 5487, 398703, 333167, 202095, 202095,
  202095, 202095, 79215, 79215, 3224943, 79215, 79215, 3224943, 87407, 87407, 3233135, 5743, 5743, 5743, 398959, 333423,
  202351, 202351, 202351, 202351, 79471, 79471, 3225199, 79471, 79471, 3225199, 87663, 87663, 3233391, 91759, 91759, 3237487,
  383, 383, 383, 383, 383, 12671, 12671, 12671, 24959, 4991, 4991, 4991, 201599, 332671, 78719, 275327,
  12661631, 12661631, 9712511, 5518207, 12661631, 4991, 4991, 4991, 201599, 332671, 78719, 275327, 12661631, 12661631, 9712511, 5518207,
  12661631, 78719, 275327, 12661631, 12661631, 9712511, 5518207, 12661631, 5503, 5503, 5503, 202111, 202111, 79231, 79231, 6370687,
  12662143, 10564991, 6370687, 6370687, 79231, 79231, 6370687, 12662143, 10564991, 6370687, 6370687, 87423, 87423, 10573183, 9590143, 10573183,
  3298687, 10573183, 5759, 5759, 5759, 202367, 202367, 79487, 79487, 6370943, 5322367, 3225215, 3225215, 3225215, 79487, 79487,
  6370943, 5322367, 3225215, 3225215, 3225215, 87679, 87679, 10573439, 9524863, 3233407, 3233407, 3233407, 91775, 91775, 10577535, 9528959
]
def wit2A_20 : List Nat := [
  3237503, 3237503, 3237503, 6015, 6015, 6015, 202623, 595839, 79743, 276351, 9713535, 79743, 276351, 9713535, 87935, 87935,
  10573695, 92031, 92031, 3237759, 112511, 309119, 9746303
]
def wit2AList : List Nat := wit2A_0 ++ wit2A_1 ++ wit2A_2 ++ wit2A_3 ++ wit2A_4 ++ wit2A_5 ++ wit2A_6 ++ wit2A_7 ++ wit2A_8 ++ wit2A_9 ++ wit2A_10 ++ wit2A_11 ++ wit2A_12 ++ wit2A_13 ++ wit2A_14 ++ wit2A_15 ++ wit2A_16 ++ wit2A_17 ++ wit2A_18 ++ wit2A_19 ++ wit2A_20

def walk2AOk (ws : List Nat) : Bool := match walk2A ws with | some [] => true | _ => false
set_option maxHeartbeats 1600000 in
theorem walk2A_ok : walk2AOk wit2AList = true := by decide +kernel

end E19H3Case2ATables
end

section
/- Soundness bridge and complete proof of H3 Case 2A (`|P2 ∩ b₁| ≤ 1 ∧ d1_4 ≤ 2 ∧ d1_5 ≤ 2`). -/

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

/-- Extract per-vertex `popcnt` and forbidden-color validity from `vertsOk`. -/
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

/-- Exact decoding of base-16 packed margin accumulator `colAcc`: for `r ≤ 6` vertices,
each digit `0..5` holds the exact count of vertices with margin `1..5` (and digit `5` holds `≥ 6`). -/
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

/-- Soundness of `capOfAcc (colAcc t w 0 (List.ofFn vf))`: if `r ≤ 6` and `capOfAcc ≤ 2`,
gives exact staircase bounds `#(mg ≤ 0) = 0`, `#(mg ≤ 1) ≤ 1`, and `∀ b ≥ 2, #(mg ≤ b) + cap ≤ b`. -/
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
/- Kernel-verified extra tables for H3 Case 2A (`nh = 5` and `nh ≤ 4` overflow/extra tuples). -/

open E19H3Case2ATables E19H3SmallTables

namespace E19H3Case2AExtra

def remapNh5 (pid m : Nat) : Nat :=
  match pid with
  | 0 => m
  | 1 => (if bOn m 0 then 1 else 0) + (if bOn m 1 then 2 else 0) + (if bOn m 2 then 4 else 0) +
         (if bOn m 4 then 8 else 0) + (if bOn m 5 then 16 else 0) + (if bOn m 3 then 32 else 0)
  | 2 => (if bOn m 0 then 1 else 0) + (if bOn m 1 then 2 else 0) + (if bOn m 2 then 4 else 0) +
         (if bOn m 5 then 8 else 0) + (if bOn m 4 then 16 else 0) + (if bOn m 3 then 32 else 0)
  | _ => (if bOn m 0 then 1 else 0) + (if bOn m 1 then 2 else 0) + (if bOn m 2 then 4 else 0) +
         (if bOn m 3 then 8 else 0) + (if bOn m 5 then 16 else 0) + (if bOn m 4 then 32 else 0)

def repT (v : Nat × Nat × Nat) : Nat → List (Nat × Nat × Nat)
  | 0 => []
  | n + 1 => v :: repT v n

def mkNh5Verts (sm hd0 b0 b1 b2 b3 m4 m5 sc pid : Nat) : List (Nat × Nat × Nat) :=
  let raw :=
    repT (12, 0, 6) hd0 ++ repT (10, 1, 4) b0 ++ repT (10, 2, 4) b1 ++ repT (10, 4, 4) b2 ++
    repT (10, 8, 4) b3 ++ repT (10, 16, 4) m4 ++ repT (10, 32, 4) m5 ++
    (if Nat.beq sm 1 then [(7, match sc with | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16 | _ => 32, 1)]
     else if Nat.beq sm 2 then [(9, 0, 3)] else [])
  raw.map fun (d2, m, nd) => (d2, remapNh5 pid m, nd)

def checkNh5 (sm hd0 b0 b1 b2 b3 m4 m5 sc pid : Nat) (xs : List Nat) : Bool :=
  let verts := mkNh5Verts sm hd0 b0 b1 b2 b3 m4 m5 sc pid
  match pid with
  | 0 => checkFast 6 6 6 6 6 3 3 verts xs
  | 1 => checkFast 6 6 6 6 3 3 6 verts xs
  | 2 => checkFast 6 6 6 6 3 3 6 verts xs
  | _ => checkFast 6 6 6 6 6 3 3 verts xs

def walkFromP (lo cnt : Nat) (f : Nat → List (Nat × List Nat) → Option (List (Nat × List Nat)))
    (ws : List (Nat × List Nat)) : Option (List (Nat × List Nat)) :=
  match cnt with
  | 0 => some ws
  | c + 1 => match f lo ws with | none => none | some ws' => walkFromP (lo + 1) c f ws'

def walkNh5 (ws : List (Nat × List Nat)) : Option (List (Nat × List Nat)) :=
  walkFromP 0 3 (fun sm =>
    let hd0Cnt := if Nat.beq sm 2 then 1 else 2
    let scCnt := if Nat.beq sm 1 then 6 else 1
    walkFromP 0 hd0Cnt (fun hd0 =>
      let n1 := 5 - hd0
      walkFromP 0 (n1 + 1) (fun b0 =>
        walkFromP b0 (if Nat.ble (b0 + b0) n1 then n1 - b0 - b0 + 1 else 0) (fun b1 =>
          walkFromP b1 (if Nat.ble (b0 + b1 + b1) n1 then n1 - b0 - b1 - b1 + 1 else 0) (fun b2 =>
            walkFromP b2 (if Nat.ble (b0 + b1 + b2 + b2) n1 then n1 - b0 - b1 - b2 - b2 + 1 else 0) (fun b3 ws =>
              let km := n1 - (b0 + b1 + b2 + b3)
              if !(Nat.ble km 3) then some ws
              else
                walkFromP 0 (min 2 km + 1) (fun m4 ws =>
                  let m5 := km - m4
                  if !(Nat.ble m5 2) || (Nat.beq m4 2 && Nat.beq m5 2) then some ws
                  else
                    walkFromP 0 scCnt (fun scI ws =>
                      let sc := if Nat.beq sm 1 then scI else 6
                      if Nat.beq sm 1 && Nat.beq hd0 0 && Nat.beq b3 5 && Nat.beq sc 3 then some ws
                      else match ws with
                        | [] => none
                        | (pid, xs) :: rest => if checkNh5 sm hd0 b0 b1 b2 b3 m4 m5 sc pid xs then some rest else none
                    ) ws
                ) ws
            )
          )
        )
      )
    )
  ) ws

def witNh5_0 : List (Nat × List Nat) := [
  (0, [51, 51, 39, 29, 30]),
  (0, [51, 51, 39, 45, 30]),
  (0, [23, 51, 51, 29, 30]),
  (0, [23, 51, 51, 45, 30]),
  (0, [23, 51, 51, 45, 46]),
  (0, [23, 51, 51, 53, 30]),
  (0, [23, 51, 51, 53, 46]),
  (0, [23, 51, 51, 53, 54]),
  (0, [51, 51, 39, 29, 30]),
  (0, [51, 51, 39, 45, 30]),
  (0, [27, 51, 53, 23, 30]),
  (0, [27, 51, 53, 39, 30]),
  (0, [27, 51, 53, 39, 46]),
  (0, [27, 23, 51, 53, 30]),
  (0, [27, 23, 51, 53, 46]),
  (0, [27, 23, 51, 53, 54]),
  (0, [27, 27, 53, 54, 23]),
  (0, [27, 27, 53, 54, 39]),
  (0, [27, 27, 23, 53, 54]),
  (0, [29, 51, 51, 23, 30]),
  (0, [29, 51, 51, 39, 30]),
  (0, [29, 51, 51, 39, 46]),
  (0, [29, 27, 51, 54, 23]),
  (0, [29, 27, 51, 54, 39]),
  (0, [29, 27, 23, 51, 54]),
  (0, [29, 27, 51, 23, 54]),
  (0, [30, 29, 51, 51, 23]),
  (0, [30, 29, 51, 51, 39]),
  (0, [30, 29, 51, 23, 51]),
  (0, [63, 23, 39, 27, 29]),
  (0, [63, 23, 39, 43, 29]),
  (0, [63, 23, 23, 27, 29]),
  (0, [63, 23, 23, 43, 29]),
  (0, [63, 23, 23, 43, 45]),
  (0, [63, 23, 23, 51, 29]),
  (0, [63, 23, 23, 51, 45]),
  (0, [63, 23, 23, 51, 53]),
  (0, [63, 27, 23, 23, 29]),
  (0, [63, 27, 23, 39, 29]),
  (0, [63, 27, 23, 39, 45]),
  (0, [63, 27, 23, 23, 29]),
  (0, [63, 27, 23, 23, 45]),
  (0, [63, 27, 23, 23, 53]),
  (0, [63, 27, 27, 23, 53]),
  (0, [63, 29, 27, 23, 23]),
  (0, [63, 29, 27, 23, 39]),
  (0, [63, 29, 27, 23, 23]),
  (0, [63, 30, 29, 51, 23]),
  (0, [51, 51, 39, 29, 30, 16]),
  (0, [51, 51, 39, 29, 30, 16]),
  (0, [51, 51, 39, 29, 30, 16]),
  (0, [51, 51, 39, 29, 30, 16]),
  (0, [51, 51, 39, 29, 30, 32]),
  (0, [51, 51, 39, 29, 30, 16]),
  (0, [51, 51, 39, 45, 30, 16]),
  (0, [51, 51, 39, 45, 30, 16]),
  (0, [51, 51, 39, 45, 30, 16]),
  (0, [51, 51, 39, 45, 30, 16]),
  (3, [51, 51, 23, 29, 46, 16]),
  (0, [51, 51, 39, 45, 30, 16]),
  (0, [23, 51, 51, 29, 30, 32]),
  (0, [23, 51, 51, 29, 30, 32]),
  (0, [23, 51, 51, 29, 30, 32]),
  (0, [23, 51, 51, 29, 30, 32])
]
def witNh5_1 : List (Nat × List Nat) := [
  (0, [23, 51, 51, 29, 30, 32]),
  (0, [39, 51, 51, 29, 30, 16]),
  (0, [23, 51, 51, 45, 30, 16]),
  (0, [23, 51, 51, 45, 30, 16]),
  (0, [23, 51, 51, 45, 30, 16]),
  (0, [23, 51, 51, 45, 30, 16]),
  (0, [23, 51, 51, 45, 30, 32]),
  (0, [23, 51, 51, 45, 30, 16]),
  (0, [23, 51, 51, 45, 46, 16]),
  (0, [23, 51, 51, 45, 46, 16]),
  (0, [23, 51, 51, 45, 46, 16]),
  (0, [23, 51, 51, 45, 46, 16]),
  (3, [39, 51, 51, 29, 30, 16]),
  (0, [23, 51, 51, 45, 46, 16]),
  (0, [23, 51, 51, 53, 30, 8]),
  (0, [23, 51, 51, 53, 30, 8]),
  (0, [23, 51, 51, 53, 30, 8]),
  (0, [23, 51, 51, 53, 30, 32]),
  (0, [23, 51, 51, 53, 30, 8]),
  (0, [23, 51, 51, 53, 30, 8]),
  (0, [23, 51, 51, 53, 46, 8]),
  (0, [23, 51, 51, 53, 46, 8]),
  (0, [23, 51, 51, 53, 46, 8]),
  (0, [23, 51, 51, 53, 46, 16]),
  (0, [23, 51, 51, 53, 46, 8]),
  (0, [23, 51, 51, 53, 46, 8]),
  (0, [23, 51, 51, 53, 54, 8]),
  (0, [23, 51, 51, 53, 54, 8]),
  (0, [23, 51, 51, 53, 54, 8]),
  (0, [23, 51, 51, 53, 54, 8]),
  (0, [23, 51, 51, 53, 54, 8]),
  (0, [51, 51, 39, 29, 30, 16]),
  (0, [51, 51, 39, 29, 30, 16]),
  (0, [51, 51, 39, 29, 30, 16]),
  (0, [51, 51, 39, 29, 30, 16]),
  (0, [51, 51, 39, 29, 30, 32]),
  (0, [51, 51, 39, 29, 30, 16]),
  (0, [51, 51, 39, 45, 30, 16]),
  (0, [51, 51, 39, 45, 30, 16]),
  (0, [51, 51, 39, 45, 30, 16]),
  (0, [51, 51, 39, 45, 30, 16]),
  (0, [57, 23, 39, 43, 30, 32]),
  (0, [51, 51, 39, 45, 30, 16]),
  (0, [27, 51, 53, 23, 30, 32]),
  (0, [27, 51, 53, 23, 30, 32]),
  (0, [27, 51, 53, 23, 30, 32]),
  (0, [27, 51, 53, 23, 30, 32]),
  (0, [27, 51, 53, 23, 30, 32]),
  (0, [43, 51, 53, 23, 30, 16]),
  (0, [27, 51, 53, 39, 30, 16]),
  (0, [27, 51, 53, 39, 30, 16]),
  (0, [27, 51, 53, 39, 30, 16]),
  (0, [27, 51, 53, 39, 30, 16]),
  (0, [27, 51, 53, 39, 30, 32]),
  (0, [27, 51, 53, 39, 30, 16]),
  (0, [27, 51, 53, 39, 46, 16]),
  (0, [27, 51, 53, 39, 46, 16]),
  (0, [27, 51, 53, 39, 46, 16]),
  (0, [27, 51, 53, 39, 46, 16]),
  (0, [57, 23, 23, 43, 46, 32]),
  (0, [27, 51, 53, 39, 46, 16]),
  (0, [27, 23, 51, 53, 30, 32]),
  (0, [27, 23, 51, 53, 30, 32]),
  (0, [27, 23, 51, 53, 30, 32])
]
def witNh5_2 : List (Nat × List Nat) := [
  (0, [27, 23, 51, 53, 30, 32]),
  (0, [27, 23, 51, 53, 30, 32]),
  (0, [27, 39, 51, 53, 30, 16]),
  (0, [27, 23, 51, 53, 46, 16]),
  (0, [27, 23, 51, 53, 46, 16]),
  (0, [27, 23, 51, 53, 46, 16]),
  (0, [27, 23, 51, 53, 46, 16]),
  (0, [27, 23, 51, 53, 46, 32]),
  (0, [27, 23, 51, 53, 46, 16]),
  (0, [27, 23, 51, 53, 54, 8]),
  (0, [27, 23, 51, 53, 54, 8]),
  (0, [27, 23, 51, 53, 54, 8]),
  (0, [27, 23, 51, 53, 54, 32]),
  (0, [27, 23, 51, 53, 54, 8]),
  (0, [27, 23, 51, 53, 54, 8]),
  (0, [27, 27, 53, 54, 23, 32]),
  (0, [27, 27, 53, 54, 23, 32]),
  (0, [27, 27, 53, 54, 23, 32]),
  (0, [27, 27, 53, 54, 23, 32]),
  (0, [27, 27, 53, 54, 23, 32]),
  (0, [27, 43, 53, 54, 23, 16]),
  (0, [27, 27, 53, 54, 39, 16]),
  (0, [27, 27, 53, 54, 39, 16]),
  (0, [27, 27, 53, 54, 39, 16]),
  (0, [27, 27, 53, 54, 39, 16]),
  (0, [27, 27, 53, 54, 39, 32]),
  (0, [27, 27, 53, 54, 39, 16]),
  (0, [27, 27, 23, 53, 54, 32]),
  (0, [27, 27, 23, 53, 54, 32]),
  (0, [27, 27, 23, 53, 54, 32]),
  (0, [27, 27, 23, 53, 54, 32]),
  (0, [27, 27, 23, 53, 54, 32]),
  (0, [27, 27, 39, 53, 54, 16]),
  (0, [29, 51, 51, 23, 30, 32]),
  (0, [29, 51, 51, 23, 30, 32]),
  (0, [29, 51, 51, 23, 30, 32]),
  (0, [29, 51, 51, 23, 30, 32]),
  (0, [29, 51, 51, 23, 30, 32]),
  (0, [29, 57, 51, 23, 30, 2]),
  (0, [29, 51, 51, 39, 30, 16]),
  (0, [29, 51, 51, 39, 30, 16]),
  (0, [29, 51, 51, 39, 30, 16]),
  (0, [29, 51, 51, 39, 30, 16]),
  (0, [29, 51, 51, 39, 30, 32]),
  (0, [29, 51, 51, 39, 30, 16]),
  (0, [29, 51, 51, 39, 46, 16]),
  (0, [29, 51, 51, 39, 46, 16]),
  (0, [29, 51, 51, 39, 46, 16]),
  (0, [29, 51, 51, 39, 46, 16]),
  (0, [29, 57, 51, 39, 46, 2]),
  (0, [29, 51, 51, 39, 46, 16]),
  (0, [29, 27, 51, 54, 23, 32]),
  (0, [29, 27, 51, 54, 23, 32]),
  (0, [29, 27, 51, 54, 23, 32]),
  (0, [29, 27, 51, 54, 23, 32]),
  (0, [29, 27, 51, 54, 23, 32]),
  (0, [29, 43, 51, 54, 23, 16]),
  (0, [29, 27, 51, 54, 39, 16]),
  (0, [29, 27, 51, 54, 39, 16]),
  (0, [29, 27, 51, 54, 39, 16]),
  (0, [29, 27, 51, 54, 39, 16]),
  (0, [29, 27, 51, 54, 39, 32]),
  (0, [29, 27, 51, 54, 39, 16]),
  (0, [29, 27, 23, 51, 54, 32])
]
def witNh5_3 : List (Nat × List Nat) := [
  (0, [29, 27, 23, 51, 54, 32]),
  (0, [29, 27, 23, 51, 54, 32]),
  (0, [29, 27, 23, 51, 54, 32]),
  (0, [29, 27, 23, 51, 54, 32]),
  (0, [29, 27, 39, 51, 54, 16]),
  (0, [29, 27, 51, 23, 54, 32]),
  (0, [29, 27, 51, 23, 54, 32]),
  (0, [29, 27, 51, 23, 54, 32]),
  (0, [29, 27, 51, 23, 54, 32]),
  (0, [29, 27, 51, 23, 54, 32]),
  (0, [29, 27, 51, 39, 54, 16]),
  (0, [30, 29, 51, 51, 23, 32]),
  (0, [30, 29, 51, 51, 23, 32]),
  (0, [30, 29, 51, 51, 23, 32]),
  (0, [30, 29, 51, 51, 23, 32]),
  (0, [30, 29, 51, 51, 23, 32]),
  (0, [30, 29, 57, 51, 23, 2]),
  (0, [30, 29, 51, 51, 39, 16]),
  (0, [30, 29, 51, 51, 39, 16]),
  (0, [30, 29, 51, 51, 39, 16]),
  (0, [30, 29, 51, 51, 39, 16]),
  (0, [30, 29, 51, 51, 39, 32]),
  (0, [30, 29, 51, 51, 39, 16]),
  (0, [30, 29, 51, 23, 51, 32]),
  (0, [30, 29, 51, 23, 51, 32]),
  (0, [30, 29, 51, 23, 51, 32]),
  (0, [30, 29, 51, 23, 51, 32]),
  (0, [30, 29, 51, 23, 51, 32]),
  (0, [30, 29, 51, 39, 51, 16]),
  (0, [63, 23, 39, 27, 29, 16]),
  (0, [63, 23, 39, 27, 29, 16]),
  (0, [63, 23, 39, 27, 29, 16]),
  (0, [63, 23, 39, 27, 29, 16]),
  (0, [63, 23, 39, 27, 29, 32]),
  (0, [63, 23, 39, 27, 29, 16]),
  (0, [63, 23, 39, 43, 29, 16]),
  (0, [63, 23, 39, 43, 29, 16]),
  (0, [63, 23, 39, 43, 29, 16]),
  (0, [63, 23, 39, 43, 29, 16]),
  (0, [63, 23, 39, 43, 29, 32]),
  (0, [63, 23, 39, 43, 29, 16]),
  (0, [63, 23, 23, 27, 29, 32]),
  (0, [63, 23, 23, 27, 29, 32]),
  (0, [63, 23, 23, 27, 29, 32]),
  (0, [63, 23, 23, 27, 29, 32]),
  (0, [63, 23, 23, 27, 29, 32]),
  (0, [63, 23, 23, 27, 30, 1]),
  (0, [63, 23, 23, 43, 29, 16]),
  (0, [63, 23, 23, 43, 29, 16]),
  (0, [63, 23, 23, 43, 29, 16]),
  (0, [63, 23, 23, 43, 29, 16]),
  (0, [63, 23, 23, 43, 29, 32]),
  (0, [63, 23, 23, 43, 29, 16]),
  (0, [63, 23, 23, 43, 45, 16]),
  (0, [63, 23, 23, 43, 45, 16]),
  (0, [63, 23, 23, 43, 45, 16]),
  (0, [63, 23, 23, 43, 45, 16]),
  (0, [63, 23, 23, 43, 45, 32]),
  (0, [63, 23, 23, 43, 45, 16]),
  (0, [63, 23, 23, 51, 29, 8]),
  (0, [63, 23, 23, 51, 29, 8]),
  (0, [63, 23, 23, 51, 29, 8]),
  (0, [63, 23, 23, 51, 29, 32]),
  (0, [63, 23, 23, 51, 29, 8])
]
def witNh5_4 : List (Nat × List Nat) := [
  (0, [63, 23, 23, 51, 29, 8]),
  (0, [63, 23, 23, 51, 45, 8]),
  (0, [63, 23, 23, 51, 45, 8]),
  (0, [63, 23, 23, 51, 45, 8]),
  (0, [63, 23, 23, 51, 45, 16]),
  (0, [63, 23, 23, 51, 45, 8]),
  (0, [63, 23, 23, 51, 45, 8]),
  (0, [63, 23, 23, 51, 53, 8]),
  (0, [63, 23, 23, 51, 53, 8]),
  (0, [63, 23, 23, 51, 53, 8]),
  (0, [63, 23, 23, 51, 53, 32]),
  (0, [63, 23, 23, 51, 53, 8]),
  (0, [63, 23, 23, 51, 53, 8]),
  (0, [63, 27, 23, 23, 29, 32]),
  (0, [63, 27, 23, 23, 29, 32]),
  (0, [63, 27, 23, 23, 29, 32]),
  (0, [63, 27, 23, 23, 29, 32]),
  (0, [63, 27, 23, 23, 29, 32]),
  (0, [63, 27, 23, 23, 30, 1]),
  (0, [63, 27, 23, 39, 29, 16]),
  (0, [63, 27, 23, 39, 29, 16]),
  (0, [63, 27, 23, 39, 29, 16]),
  (0, [63, 27, 23, 39, 29, 16]),
  (0, [63, 27, 23, 39, 29, 32]),
  (0, [63, 27, 23, 39, 29, 16]),
  (0, [63, 27, 23, 39, 45, 16]),
  (0, [63, 27, 23, 39, 45, 16]),
  (0, [63, 27, 23, 39, 45, 16]),
  (0, [63, 27, 23, 39, 45, 16]),
  (0, [63, 27, 23, 39, 45, 32]),
  (0, [63, 27, 23, 39, 45, 16]),
  (0, [63, 27, 23, 23, 29, 32]),
  (0, [63, 27, 23, 23, 29, 32]),
  (0, [63, 27, 23, 23, 29, 32]),
  (0, [63, 27, 23, 23, 29, 32]),
  (0, [63, 27, 23, 23, 29, 32]),
  (0, [63, 27, 23, 23, 30, 1]),
  (0, [63, 27, 23, 23, 45, 16]),
  (0, [63, 27, 23, 23, 45, 16]),
  (0, [63, 27, 23, 23, 45, 16]),
  (0, [63, 27, 23, 23, 45, 16]),
  (0, [63, 27, 23, 23, 45, 32]),
  (0, [63, 27, 23, 23, 45, 16]),
  (0, [63, 27, 23, 23, 53, 8]),
  (0, [63, 27, 23, 23, 53, 8]),
  (0, [63, 27, 23, 23, 53, 8]),
  (0, [63, 27, 23, 23, 53, 32]),
  (0, [63, 27, 23, 23, 53, 8]),
  (0, [63, 27, 23, 23, 53, 8]),
  (0, [63, 27, 27, 23, 53, 4]),
  (0, [63, 27, 27, 23, 53, 4]),
  (0, [63, 27, 27, 23, 53, 32]),
  (0, [63, 27, 27, 23, 53, 4]),
  (0, [63, 27, 27, 23, 53, 4]),
  (0, [63, 27, 27, 23, 53, 4]),
  (0, [63, 29, 27, 23, 23, 32]),
  (0, [63, 29, 27, 23, 23, 32]),
  (0, [63, 29, 27, 23, 23, 32]),
  (0, [63, 29, 27, 23, 23, 32]),
  (0, [63, 29, 27, 23, 23, 32]),
  (0, [63, 29, 27, 39, 23, 16]),
  (0, [63, 29, 27, 23, 39, 16]),
  (0, [63, 29, 27, 23, 39, 16]),
  (0, [63, 29, 27, 23, 39, 16])
]
def witNh5_5 : List (Nat × List Nat) := [
  (0, [63, 29, 27, 23, 39, 16]),
  (0, [63, 29, 27, 23, 39, 32]),
  (0, [63, 29, 27, 23, 39, 16]),
  (0, [63, 29, 27, 23, 23, 32]),
  (0, [63, 29, 27, 23, 23, 32]),
  (0, [63, 29, 27, 23, 23, 32]),
  (0, [63, 29, 27, 23, 23, 32]),
  (0, [63, 29, 27, 23, 23, 32]),
  (0, [63, 29, 27, 23, 39, 16]),
  (0, [63, 30, 29, 51, 23, 2]),
  (0, [63, 30, 29, 51, 23, 1]),
  (0, [63, 30, 29, 51, 23, 1]),
  (0, [63, 30, 29, 51, 23, 1]),
  (0, [63, 30, 29, 51, 23, 1]),
  (0, [63, 30, 29, 51, 23, 1]),
  (0, [51, 51, 39, 29, 30, 56]),
  (3, [51, 51, 23, 29, 46, 56]),
  (0, [39, 51, 51, 29, 30, 56]),
  (0, [23, 51, 51, 45, 30, 56]),
  (3, [39, 51, 51, 29, 30, 56]),
  (1, [27, 27, 29, 30, 15, 56]),
  (2, [27, 27, 29, 30, 15, 56]),
  (1, [15, 27, 27, 29, 30, 56]),
  (0, [51, 51, 39, 29, 30, 56]),
  (3, [51, 51, 23, 29, 46, 56]),
  (0, [43, 51, 53, 23, 30, 56]),
  (0, [27, 51, 53, 39, 30, 56]),
  (3, [43, 51, 53, 23, 30, 56]),
  (0, [27, 39, 51, 53, 30, 56]),
  (0, [27, 23, 51, 53, 46, 56]),
  (1, [27, 15, 27, 29, 30, 56]),
  (0, [27, 43, 53, 54, 23, 56]),
  (0, [27, 27, 53, 54, 39, 56]),
  (0, [27, 27, 39, 53, 54, 56]),
  (0, [45, 51, 51, 23, 30, 56]),
  (0, [29, 51, 51, 39, 30, 56]),
  (0, [60, 27, 23, 39, 46, 49]),
  (0, [29, 43, 51, 54, 23, 56]),
  (0, [29, 27, 51, 54, 39, 56]),
  (0, [29, 27, 39, 51, 54, 56]),
  (0, [29, 27, 51, 39, 54, 56]),
  (0, [30, 45, 51, 51, 23, 56]),
  (0, [30, 29, 51, 51, 39, 56]),
  (0, [30, 29, 51, 39, 51, 56])
]
def witNh5List : List (Nat × List Nat) := witNh5_0 ++ witNh5_1 ++ witNh5_2 ++ witNh5_3 ++ witNh5_4 ++ witNh5_5
def walkNh5Ok (ws : List (Nat × List Nat)) : Bool := match walkNh5 ws with | some [] => true | _ => false
set_option maxHeartbeats 1600000 in
theorem walkNh5_ok : walkNh5Ok witNh5List = true := by decide +kernel

theorem nh5_exceptional_ok :
    checkFast 6 6 6 6 4 6 6 [(10, 16, 3), (10, 16, 4), (10, 32, 4), (10, 32, 4), (10, 32, 4)] [41, 43, 15, 15, 30] = true := by
  decide

/-- Return first `z ≤ a0` accepted by `bestIn45`, or `99` if Phase 1 main does not apply. -/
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
                if Nat.ble 5 nh || !(Nat.ble dOut maxOd) then some ws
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
  49971, 49971, 38195, 21811, 49971, 49971, 38195, 21811, 49971, 49971, 38195, 21811, 49971, 49971, 39219, 22835,
  25397, 21301, 37685, 21301, 25397, 21301, 37685, 21301, 25397, 21301, 37685, 21301, 25429, 21333, 13141, 13141,
  25429, 21333, 13141, 13141, 42325, 38229, 38229, 14677, 25398, 21302, 13110, 13110, 25398, 21302, 13110, 13110,
  25398, 21302, 13110, 13110, 25430, 21334, 13142, 13142, 25430, 21334, 13142, 13142, 42326, 38230, 13654, 13654,
  25446, 21350, 13158, 13158, 25446, 21350, 13158, 13158, 42342, 38246, 13670, 13670, 42598, 38502, 38502, 14950,
  807731, 677171, 615219, 811827, 681267, 415027, 615731, 353075, 222515, 811827, 681267, 419123, 615731, 353587, 222611, 811827,
  678195, 420147, 615219, 354611, 223539, 824115, 432435, 369459, 807733, 680757, 414517, 615221, 353077, 222005, 807733, 680757,
  418613, 615221, 353077, 222517, 807733, 680757, 418613, 615221, 353077, 223541, 824117, 693045, 434997, 631605, 369461, 238389,
  799573, 676693, 414613, 615253, 353173, 222037, 799573, 676693, 407893, 615253, 342613, 222037, 799573, 693077, 430933, 631637,
  369493, 238421, 801109, 669013, 407893, 616789, 343125, 223573, 801109, 669013, 407893, 632149, 371029, 238933, 693589, 432469,
  247125, 799542, 676662, 414518, 611126, 340790, 217910, 799542, 676662, 414518, 611126, 348982, 218422, 799542, 676662, 414518,
  611126, 348982, 219446, 799542, 693046, 430902, 602934, 365366, 234294, 799574, 668502, 406358, 602966, 340822, 217942, 799574,
  668502, 406358, 602966, 340822, 217942, 799574, 668502, 406358, 602966, 340822, 234326, 801110, 669014, 407894, 603478, 342358,
  210262, 801110, 669014, 407894, 603478, 342358, 210262, 825686, 693590, 432470, 628054, 366934, 234838, 799590, 676710, 414630,
  602982, 340838, 217958, 799590, 676710, 407910, 602982, 340838, 217958, 799590, 693094, 430950, 602982, 340838, 234342, 801126,
  669030, 407910, 603494, 342374, 210278, 801126, 669030, 407910, 603494, 342374, 210278, 825702, 693606, 432486, 628070, 366950
]
def wit2AExtra_1 : List Nat := [
  234854, 801382, 678502, 408678, 603750, 342630, 219750, 801382, 693862, 432742, 603750, 342630, 235110, 825958, 693862, 432742,
  628326, 367206, 235110, 632422, 371302, 247398, 807731, 677171, 615219, 807731, 677171, 415027, 615219, 353075, 222515, 807731,
  677171, 419123, 615219, 353075, 222515, 807731, 678195, 416051, 615219, 353075, 223539, 824115, 432435, 369459, 799541, 676661,
  414517, 615221, 353077, 222005, 799541, 676661, 418613, 615221, 353077, 222005, 799541, 676661, 418613, 615221, 353077, 222005,
  799541, 693045, 430901, 631605, 369461, 238389, 799573, 668501, 406421, 615253, 353173, 222037, 799573, 668501, 407893, 615253,
  342613, 222037, 799573, 668501, 430933, 631637, 369493, 238421, 801109, 669013, 407893, 616789, 343125, 223573, 801109, 669013,
  407893, 632149, 371029, 238933, 693589, 432469, 247125, 799542, 676662, 414518, 602934, 340790, 217910, 799542, 676662, 414518,
  602934, 340790, 217910, 799542, 676662, 414518, 602934, 340790, 217910, 799542, 693046, 430902, 602934, 340790, 234294, 799574,
  668502, 406358, 602966, 340822, 209750, 799574, 668502, 406358, 602966, 340822, 209750, 799574, 668502, 406358, 602966, 340822,
  209750, 801110, 669014, 407894, 603478, 342358, 210262, 801110, 669014, 407894, 603478, 342358, 210262, 825686, 693590, 432470,
  628054, 366934, 234838, 799590, 676710, 414630, 602982, 340838, 217958, 799590, 676710, 407910, 602982, 340838, 217958, 799590,
  693094, 430950, 602982, 340838, 234342, 801126, 669030, 407910, 603494, 342374, 210278, 801126, 669030, 407910, 603494, 342374,
  210278, 825702, 693606, 432486, 628070, 366950, 234854, 801382, 678502, 408678, 603750, 342630, 219750, 801382, 693862, 432742,
  603750, 342630, 235110, 825958, 693862, 432742, 628326, 367206, 235110, 632422, 371302, 247398, 807731, 807731, 615219, 807731,
  807731, 615219, 353075, 807731, 807731, 615219, 353075, 807731, 807731, 615219, 353075, 824115, 824115, 369459, 799541, 799541,
  676661, 414517, 799541, 799541, 676661, 222005, 799541, 799541, 676661, 222005, 799541, 799541, 693045, 430901, 668501, 799573
]
def wit2AExtra_2 : List Nat := [
  668501, 222037, 668501, 799573, 668501, 222037, 668501, 799573, 668501, 430933, 669013, 801109, 669013, 407893, 669013, 632149,
  669013, 238933, 693589, 693589, 247125, 799542, 340790, 602934, 340790, 799542, 340790, 602934, 340790, 799542, 340790, 602934,
  340790, 799542, 340790, 602934, 340790, 406358, 340822, 209750, 209750, 406358, 340822, 209750, 209750, 406358, 340822, 209750,
  209750, 669014, 603478, 210262, 210262, 669014, 603478, 210262, 210262, 693590, 628054, 234838, 234838, 799590, 340838, 602982,
  340838, 799590, 340838, 602982, 340838, 799590, 340838, 602982, 340838, 669030, 603494, 210278, 210278, 669030, 603494, 210278,
  210278, 693606, 628070, 234854, 234854, 801382, 603750, 603750, 342630, 693862, 603750, 603750, 235110, 693862, 628326, 235110,
  235110, 632422, 632422, 247398, 4, 4, 8, 4, 4, 4, 8, 4, 4, 4, 8, 4,
  4, 4, 8, 4, 4, 4, 8, 4, 4, 4, 8, 4, 0, 9, 83, 147,
  149, 150, 563, 307, 307, 307, 1075, 1075, 2099, 1075, 563, 307, 307, 307, 565, 309,
  309, 309, 565, 309, 309, 309, 1109, 1109, 2133, 1109, 566, 310, 310, 310, 566, 310,
  310, 310, 2134, 2134, 2134, 1174, 2150, 2150, 2150, 1190, 563, 307, 307, 307, 1075, 1075,
  2099, 1075, 563, 307, 307, 307, 565, 309, 309, 309, 565, 309, 309, 309, 1109, 1109,
  2133, 1109, 566, 310, 310, 310, 566, 310, 310, 310, 2134, 2134, 2134, 1174, 2150, 2150,
  2150, 1190, 563, 307, 307, 307, 1075, 1075, 2099, 1075, 563, 307, 307, 307, 565, 309,
  309, 309, 565, 309, 309, 309, 1109, 1109, 2133, 1109, 566, 310, 310, 310, 566, 310,
  310, 310, 1110, 1110, 2134, 1110, 1126, 1126, 2150, 1126, 563, 307, 307, 307, 1075, 1075
]
def wit2AExtra_3 : List Nat := [
  2099, 1075, 563, 307, 307, 307, 565, 309, 309, 309, 565, 309, 309, 309, 1109, 1109,
  2133, 1109, 566, 310, 310, 310, 566, 310, 310, 310, 1110, 1110, 2134, 1110, 1126, 1126,
  2150, 1126, 563, 307, 307, 307, 1075, 1075, 2099, 1075, 563, 307, 307, 307, 565, 309,
  309, 309, 565, 309, 309, 309, 597, 341, 341, 341, 566, 310, 310, 310, 566, 310,
  310, 310, 598, 342, 342, 342, 614, 358, 358, 358, 17715, 17715, 34099, 17715, 17971, 17971,
  34355, 17971, 17971, 17971, 34355, 17971, 18739, 18739, 35123, 18739, 34101, 34101, 34101, 5685, 34101, 34101,
  34101, 5685, 18741, 18741, 35125, 18741, 33621, 33621, 33621, 9813, 33621, 33621, 33621, 6741, 35157, 35157,
  35157, 7253, 17206, 17206, 33590, 17206, 17206, 17206, 33590, 17206, 17206, 17206, 33590, 17206, 9046, 4950,
  4950, 4950, 9046, 4950, 4950, 4950, 9558, 34134, 9558, 9558, 17254, 17254, 33638, 17254, 17254, 17254,
  33638, 17254, 9574, 34150, 9574, 9574, 34406, 34406, 34406, 19046, 17715, 17715, 34099, 17715, 17715, 17715,
  34099, 17715, 17715, 17715, 34099, 17715, 18739, 18739, 35123, 18739, 17205, 17205, 33589, 17205, 17205, 17205,
  33589, 17205, 17205, 17205, 33589, 17205, 9045, 4949, 4949, 4949, 9045, 4949, 4949, 4949, 34133, 34133,
  34133, 6485, 9014, 4918, 4918, 4918, 9014, 4918, 4918, 4918, 9014, 4918, 4918, 4918, 9046, 4950,
  4950, 4950, 9046, 4950, 4950, 4950, 9558, 5462, 5462, 5462, 9062, 4966, 4966, 4966, 9062, 4966,
  4966, 4966, 9574, 5478, 5478, 5478, 34406, 34406, 34406, 6758, 17715, 17715, 34099, 17715, 17715, 17715,
  34099, 17715, 17715, 17715, 34099, 17715, 18739, 18739, 35123, 18739, 17205, 17205, 33589, 17205, 17205, 17205
]
def wit2AExtra_4 : List Nat := [
  33589, 17205, 17205, 17205, 33589, 17205, 9045, 4949, 4949, 4949, 9045, 4949, 4949, 4949, 34133, 34133,
  34133, 6485, 9014, 4918, 4918, 4918, 9014, 4918, 4918, 4918, 9014, 4918, 4918, 4918, 9046, 4950,
  4950, 4950, 9046, 4950, 4950, 4950, 9558, 5462, 5462, 5462, 9062, 4966, 4966, 4966, 9062, 4966,
  4966, 4966, 9574, 5478, 5478, 5478, 34406, 34406, 34406, 6758, 49971, 49971, 38195, 21811, 49971, 49971,
  38195, 21811, 49971, 49971, 38195, 21811, 49971, 49971, 39219, 22835, 25397, 21301, 37685, 21301, 25397, 21301,
  37685, 21301, 25397, 21301, 37685, 21301, 25429, 21333, 13141, 13141, 25429, 21333, 13141, 13141, 42325, 38229,
  38229, 14677, 25398, 21302, 13110, 13110, 25398, 21302, 13110, 13110, 25398, 21302, 13110, 13110, 25430, 21334,
  13142, 13142, 25430, 21334, 13142, 13142, 42326, 38230, 13654, 13654, 25446, 21350, 13158, 13158, 25446, 21350,
  13158, 13158, 42342, 38246, 13670, 13670, 42598, 38502, 38502, 14950, 283443, 283443, 545587, 283443, 283443, 283443,
  545587, 283443, 283443, 283443, 545587, 283443, 275253, 275253, 537397, 275253, 144214, 78678, 78678, 78678, 287539, 287539,
  549683, 287539, 287539, 287539, 549683, 287539, 287539, 287539, 549683, 287539, 287539, 287539, 549683, 287539, 303923, 303923,
  566067, 303923, 283445, 283445, 545589, 283445, 283445, 283445, 545589, 283445, 283445, 283445, 545589, 283445, 299829, 299829,
  561973, 299829, 275285, 275285, 537429, 275285, 275285, 275285, 537429, 275285, 275285, 275285, 537429, 275285, 144725, 537941,
  144725, 144725, 144725, 537941, 144725, 144725, 169301, 562517, 169301, 169301, 275254, 275254, 537398, 275254, 275254, 275254,
  537398, 275254, 275254, 275254, 537398, 275254, 275254, 275254, 537398, 275254, 144214, 78678, 78678, 78678, 144214, 78678,
  78678, 78678, 144214, 78678, 78678, 78678, 144726, 79190, 79190, 79190, 144726, 79190, 79190, 79190, 169302, 103766
]
def wit2AExtra_5 : List Nat := [
  103766, 103766, 275302, 78694, 78694, 78694, 275302, 78694, 78694, 78694, 275302, 78694, 78694, 78694, 144742, 79206,
  79206, 79206, 144742, 79206, 79206, 79206, 169318, 103782, 103782, 103782, 538214, 79462, 79462, 79462, 538214, 79462,
  79462, 79462, 169574, 104038, 104038, 104038, 566886, 108134, 108134, 108134, 12866355, 10769715, 9724723, 12866355, 10769715, 9724723,
  12673843, 10577203, 9594163, 12866355, 10769715, 9724723, 12870451, 10773811, 6837555, 9725235, 5792563, 3433779, 12870451, 10773811, 6837555, 9725235,
  5792563, 3433779, 12674355, 10577235, 6837555, 9594195, 5792563, 3695923, 12870451, 10773811, 6382899, 9725235, 5399859, 3433779, 12870451, 10773811,
  6841651, 9725235, 5793075, 3433875, 12870451, 10773811, 6841651, 9725235, 5793075, 3433875, 12674355, 10577299, 6841651, 9594259, 5793075, 3696019,
  12870451, 10773811, 6382995, 9725235, 5399955, 3433875, 12870451, 10770739, 6842675, 9724723, 5794099, 3434803, 12870451, 10770739, 6842675, 9724723,
  5794099, 3434803, 12675379, 10578227, 6842675, 9595187, 5794099, 3696947, 12870451, 10770739, 6384019, 9724723, 5400979, 3434803, 12886835, 6854963,
  5808947, 12690227, 6854963, 5808947, 12690227, 6854963, 5808947, 12690227, 6400307, 5417267, 12739381, 10773301, 6837045, 9724725, 5399349, 3433269,
  12673845, 10773301, 6837045, 9724725, 5792565, 3433269, 12673845, 10577205, 6837045, 9594165, 5399349, 3695413, 12673845, 10773301, 6382389, 9724725,
  5399349, 3433269, 12739381, 10773301, 6841141, 9724725, 5792565, 3695925, 12673845, 10773301, 6841141, 9724725, 5792565, 3695925, 12673845, 10577205,
  6841141, 9594165, 5792565, 3695925, 12673845, 10773301, 6382485, 9724725, 5399445, 3433365, 12739381, 10773301, 6841141, 9724725, 5792565, 3434805,
  12673845, 10773301, 6841141, 9724725, 5792565, 3434805, 12673845, 10578229, 6841141, 9595189, 5792565, 3696949, 12673845, 10773301, 6383925, 9724725,
  5400885, 3434805, 12882741, 10785589, 6857525, 9610037, 5808949, 3449653, 12882741, 10785589, 6857525, 9741109, 5808949, 3449653, 12690229, 10593077,
  6857525, 9610037, 5808949, 3711797, 12882741, 10785589, 6400309, 9610037, 5417269, 3449653, 12858261, 10642261, 6837141, 9593685, 5399445, 3695445,
  12858261, 10576725, 6837141, 9724821, 5792661, 3695445, 12735381, 10576725, 6837141, 9593685, 5399445, 3695445, 12858261, 10576725, 6382485, 9593685
]
def wit2AExtra_6 : List Nat := [
  5399445, 3433365, 12728661, 10642261, 6830421, 9593685, 5388885, 3695445, 12663381, 10576725, 6830421, 9714261, 5782101, 3695445, 12728661, 10576725,
  6830421, 9593685, 5388885, 3695445, 12728661, 10576725, 6371925, 9593685, 5388885, 3422805, 12751701, 10785621, 6853461, 9610069, 5415765, 3449685,
  12690261, 10785621, 6853461, 9741141, 5808981, 3449685, 12751701, 10593109, 6853461, 9610069, 5415765, 3711829, 12751701, 10785621, 6398805, 9610069,
  5415765, 3449685, 12728661, 10762581, 6830421, 9595221, 5389397, 3696981, 12663893, 10762581, 6830421, 9714773, 5782613, 3696981, 12728661, 10578261,
  6830421, 9595221, 5389397, 3696981, 12728661, 10762581, 6372437, 9595221, 5389397, 3423317, 12728661, 10659157, 6830421, 9610581, 5417301, 3712341,
  12691797, 10593621, 6830421, 9742677, 5810517, 3712341, 12728661, 10593621, 6830421, 9610581, 5417301, 3712341, 12728661, 10593621, 6400341, 9610581,
  5417301, 3451221, 10667349, 6854997, 3720533, 10601813, 6854997, 3720533, 10601813, 6854997, 3720533, 10601813, 6408533, 3459413, 12858166, 10769206,
  6837046, 9720630, 5780278, 3429174, 12858166, 10769206, 6378294, 9720630, 5780278, 3429174, 12669750, 10573110, 6378294, 9590070, 5780278, 3691318,
  12858166, 10769206, 6378294, 9720630, 5395254, 3429174, 12858166, 10769206, 6837046, 9720630, 5788470, 3691830, 12858166, 10769206, 6837046, 9720630,
  5788470, 3691830, 12669750, 10573110, 6837046, 9590070, 5788470, 3691830, 12858166, 10769206, 6378390, 9720630, 5395350, 3429270, 12858166, 10769206,
  6837046, 9720630, 5788470, 3430710, 12858166, 10769206, 6837046, 9720630, 5788470, 3430710, 12669750, 10574134, 6837046, 9591094, 5788470, 3692854,
  12858166, 10769206, 6379830, 9720630, 5396790, 3430710, 12858166, 10785590, 6853430, 9712438, 5804854, 3445558, 12858166, 10588982, 6853430, 9712438,
  5804854, 3445558, 12686134, 10588982, 6853430, 9605942, 5804854, 3707702, 12858166, 10588982, 6396214, 9712438, 5413174, 3445558, 12727126, 10761046,
  6828886, 9712470, 5780310, 3691350, 12661590, 10761046, 6828886, 9712470, 5780310, 3691350, 12661590, 10572630, 6828886, 9589590, 5780310, 3691350,
  12661590, 10761046, 6378390, 9712470, 5395350, 3429270, 12727126, 10761046, 6828886, 9712470, 5780310, 3691350, 12661590, 10761046, 6828886, 9712470,
  5780310, 3691350, 12661590, 10572630, 6828886, 9589590, 5780310, 3691350, 12661590, 10761046, 6371670, 9712470, 5388630, 3422550, 12727126, 10761046
]
def wit2AExtra_7 : List Nat := [
  6828886, 9712470, 5780310, 3445590, 12661590, 10761046, 6828886, 9712470, 5780310, 3445590, 12661590, 10589014, 6828886, 9605974, 5780310, 3707734,
  12661590, 10761046, 6394710, 9712470, 5411670, 3445590, 12728662, 10630486, 6437206, 9581910, 5388630, 3683670, 12663126, 10564950, 6371670, 9714006,
  5781846, 3683670, 12663126, 10564950, 6371670, 9581910, 5388630, 3683670, 12663126, 10564950, 6371670, 9581910, 5388630, 3422550, 12728662, 10630486,
  6437206, 9581910, 5388630, 3683670, 12663126, 10564950, 6371670, 9545046, 5781846, 3683670, 12663126, 10564950, 6371670, 9581910, 5388630, 3683670,
  12663126, 10564950, 6371670, 9581910, 5388630, 3253590, 12753238, 10655062, 6461782, 9606486, 5413206, 3708246, 12687702, 10589526, 6396246, 9553238,
  5806422, 3708246, 12687702, 10589526, 6396246, 9606486, 5413206, 3708246, 12687702, 10589526, 6396246, 9606486, 5413206, 3261782, 12858278, 10769318,
  6837158, 9712486, 5780326, 3691366, 12661606, 10572646, 6378406, 9712486, 5780326, 3691366, 12661606, 10572646, 6378406, 9524070, 5780326, 3691366,
  12661606, 10572646, 6378406, 9712486, 5329830, 3429286, 12728678, 10762598, 6830438, 9712486, 5780326, 3691366, 12661606, 10572646, 6371686, 9712486,
  5780326, 3691366, 12661606, 10572646, 6371686, 9524070, 5780326, 3691366, 12661606, 10572646, 6371686, 9712486, 5323110, 3422566, 12751718, 10785638,
  6853478, 9712486, 5780326, 3445606, 12661606, 10589030, 6394726, 9712486, 5780326, 3445606, 12661606, 10589030, 6394726, 9540454, 5780326, 3707750,
  12661606, 10589030, 6394726, 9712486, 5346150, 3445606, 12728678, 10762598, 6830438, 9581926, 5388646, 3683686, 12663142, 10564966, 6371686, 9516390,
  5323110, 3683686, 12663142, 10564966, 6371686, 9516390, 5323110, 3683686, 12663142, 10564966, 6371686, 9516390, 5323110, 3422566, 12728678, 10655078,
  6830438, 9581926, 5388646, 3683686, 12663142, 10564966, 6371686, 9516390, 5323110, 3683686, 12663142, 10564966, 6371686, 9516390, 5323110, 3683686,
  12663142, 10564966, 6371686, 9516390, 5323110, 3249510, 12753254, 10655078, 6461798, 9606502, 5413222, 3708262, 12687718, 10589542, 6396262, 9540966,
  5347686, 3249510, 12687718, 10589542, 6396262, 9540966, 5347686, 3249510, 12687718, 10589542, 6396262, 9540966, 5347686, 3249510, 12729446, 10763366,
  6831206, 9714278, 5782118, 3693158, 12663398, 10574438, 6372454, 9714278, 5782118, 3693158, 12663398, 10574438, 6372454, 9525862, 5782118, 3693158
]
def wit2AExtra_8 : List Nat := [
  12663398, 10574438, 6372454, 9714278, 5323878, 3423334, 12753510, 10787430, 6855270, 9606758, 5782118, 3708518, 12663398, 10589798, 6396518, 9541222,
  5782118, 3708518, 12663398, 10589798, 6396518, 9541222, 5782118, 3708518, 12663398, 10589798, 6396518, 9541222, 5347942, 3447398, 12753510, 10787430,
  6855270, 9606758, 5413478, 3708518, 12687974, 10589798, 6396518, 9541222, 5347942, 3708518, 12687974, 10589798, 6396518, 9541222, 5347942, 3708518,
  12687974, 10589798, 6396518, 9541222, 5347942, 3447398, 9619046, 5810790, 3720806, 9553510, 5810790, 3720806, 9553510, 5810790, 3720806, 9553510,
  5360230, 3459686, 283443, 283443, 545587, 283443, 283443, 283443, 545587, 283443, 283443, 283443, 545587, 283443, 283443, 283443,
  545587, 283443, 299827, 299827, 561971, 299827, 275253, 275253, 537397, 275253, 275253, 275253, 537397, 275253, 275253, 275253,
  537397, 275253, 275253, 275253, 537397, 275253, 144213, 275285, 144213, 144213, 144213, 275285, 144213, 144213, 144213, 275285,
  144213, 144213, 144725, 537941, 144725, 144725, 144725, 537941, 144725, 144725, 169301, 562517, 169301, 169301, 275254, 78646,
  78646, 78646, 275254, 78646, 78646, 78646, 275254, 78646, 78646, 78646, 275254, 78646, 78646, 78646, 144214, 78678,
  78678, 78678, 144214, 78678, 78678, 78678, 144214, 78678, 78678, 78678, 144726, 79190, 79190, 79190, 144726, 79190,
  79190, 79190, 169302, 103766, 103766, 103766, 275302, 78694, 78694, 78694, 275302, 78694, 78694, 78694, 275302, 78694,
  78694, 78694, 144742, 79206, 79206, 79206, 144742, 79206, 79206, 79206, 169318, 103782, 103782, 103782, 538214, 79462,
  79462, 79462, 538214, 79462, 79462, 79462, 169574, 104038, 104038, 104038, 566886, 108134, 108134, 108134, 12866355, 10769715,
  9724723, 12866355, 10769715, 9724723, 12673843, 10577203, 9594163, 12866355, 10769715, 9724723, 12870451, 10773811, 6837555, 9724723, 5792563, 3433779,
  12673843, 10577203, 6837555, 9724723, 5792563, 3433779, 12673843, 10577203, 6837555, 9594163, 5792563, 3695923, 12673843, 10577203, 6382899, 9724723,
  5399859, 3433779, 12870451, 10773811, 6841651, 9724723, 5792563, 3695923, 12673843, 10577203, 6841651, 9724723, 5792563, 3695923, 12673843, 10577203
]
def wit2AExtra_9 : List Nat := [
  6841651, 9594163, 5792563, 3695923, 12673843, 10577203, 6382483, 9724723, 5399443, 3433363, 12870451, 10770739, 6838579, 9724723, 5792563, 3434803,
  12673843, 10770739, 6838579, 9724723, 5792563, 3434803, 12673843, 10578227, 6838579, 9595187, 5792563, 3696947, 12673843, 10770739, 6383923, 9724723,
  5400883, 3434803, 12886835, 6854963, 5808947, 12690227, 6854963, 5808947, 12690227, 6854963, 5808947, 12690227, 6400307, 5417267, 12739381, 10773301,
  6837045, 9593653, 5399349, 3433269, 12673845, 10576693, 6837045, 9724725, 5792565, 3433269, 12673845, 10576693, 6837045, 9593653, 5399349, 3695413,
  12673845, 10576693, 6382389, 9593653, 5399349, 3433269, 12739381, 10773301, 6841141, 9593653, 5792565, 3695413, 12673845, 10576693, 6841141, 9724725,
  5792565, 3695413, 12673845, 10576693, 6841141, 9593653, 5792565, 3695413, 12673845, 10576693, 6382485, 9593653, 5399445, 3433365, 12739381, 10773301,
  6841141, 9593653, 5792565, 3695413, 12673845, 10576693, 6841141, 9724725, 5792565, 3695413, 12673845, 10576693, 6841141, 9593653, 5792565, 3695413,
  12673845, 10576693, 6383925, 9593653, 5400885, 3434805, 12751669, 10785589, 6853429, 9610037, 5415733, 3449653, 12882741, 10785589, 6853429, 9741109,
  5808949, 3449653, 12751669, 10593077, 6853429, 9610037, 5415733, 3711797, 12751669, 10785589, 6398773, 9610037, 5415733, 3449653, 12727189, 10642261,
  6828949, 9593685, 5399445, 3695445, 12858261, 10576725, 6828949, 9724821, 5792661, 3695445, 12727189, 10576725, 6828949, 9593685, 5399445, 3695445,
  12727189, 10576725, 6382485, 9593685, 5399445, 3433365, 12728661, 10642261, 6830421, 9593685, 5388885, 3695445, 12663381, 10576725, 6830421, 9714261,
  5782101, 3695445, 12728661, 10576725, 6830421, 9593685, 5388885, 3695445, 12728661, 10576725, 6371925, 9593685, 5388885, 3422805, 12751701, 10654549,
  6853461, 9610069, 5415765, 3449685, 12690261, 10785621, 6853461, 9741141, 5808981, 3449685, 12751701, 10654549, 6853461, 9610069, 5415765, 3711829,
  12751701, 10654549, 6398805, 9610069, 5415765, 3449685, 12728661, 10631509, 6830421, 9595221, 5389397, 3696981, 12663893, 10762581, 6830421, 9714773,
  5782613, 3696981, 12728661, 10631509, 6830421, 9595221, 5389397, 3696981, 12728661, 10631509, 6372437, 9595221, 5389397, 3423317, 12728661, 10659157,
  6830421, 9610581, 5417301, 3712341, 12691797, 10593621, 6830421, 9742677, 5810517, 3712341, 12728661, 10593621, 6830421, 9610581, 5417301, 3712341
]
def wit2AExtra_10 : List Nat := [
  12728661, 10593621, 6400341, 9610581, 5417301, 3451221, 10667349, 6854997, 3720533, 10601813, 6854997, 3720533, 10601813, 6854997, 3720533, 10601813,
  6408533, 3459413, 12858166, 10769206, 6837046, 9712438, 5780278, 3429174, 12661558, 10572598, 6378294, 9712438, 5780278, 3429174, 12661558, 10572598,
  6378294, 9589558, 5780278, 3691318, 12661558, 10572598, 6378294, 9712438, 5395254, 3429174, 12858166, 10769206, 6837046, 9712438, 5780278, 3691318,
  12661558, 10572598, 6837046, 9712438, 5780278, 3691318, 12661558, 10572598, 6837046, 9589558, 5780278, 3691318, 12661558, 10572598, 6370198, 9712438,
  5387158, 3421078, 12858166, 10769206, 6837046, 9712438, 5780278, 3691318, 12661558, 10572598, 6837046, 9712438, 5780278, 3691318, 12661558, 10572598,
  6837046, 9589558, 5780278, 3691318, 12661558, 10572598, 6371638, 9712438, 5388598, 3422518, 12858166, 10785590, 6853430, 9712438, 5780278, 3445558,
  12661558, 10588982, 6394678, 9712438, 5780278, 3445558, 12661558, 10588982, 6394678, 9605942, 5780278, 3707702, 12661558, 10588982, 6394678, 9712438,
  5411638, 3445558, 12727126, 10761046, 6828886, 9581398, 5780310, 3683158, 12661590, 10564438, 6828886, 9712470, 5780310, 3683158, 12661590, 10564438,
  6828886, 9581398, 5780310, 3683158, 12661590, 10564438, 6370198, 9581398, 5387158, 3421078, 12727126, 10761046, 6828886, 9581398, 5780310, 3683158,
  12661590, 10564438, 6828886, 9712470, 5780310, 3683158, 12661590, 10564438, 6828886, 9581398, 5780310, 3683158, 12661590, 10564438, 6371670, 9581398,
  5388630, 3422550, 12727126, 10761046, 6828886, 9581398, 5780310, 3683158, 12661590, 10564438, 6828886, 9712470, 5780310, 3683158, 12661590, 10564438,
  6828886, 9581398, 5780310, 3683158, 12661590, 10564438, 6394710, 9581398, 5411670, 3445590, 12728662, 10630486, 6437206, 9581910, 5388630, 3683670,
  12663126, 10564950, 6371670, 9714006, 5781846, 3683670, 12663126, 10564950, 6371670, 9581910, 5388630, 3683670, 12663126, 10564950, 6371670, 9581910,
  5388630, 3422550, 12728662, 10630486, 6437206, 9581910, 5388630, 3683670, 12663126, 10564950, 6371670, 9545046, 5781846, 3683670, 12663126, 10564950,
  6371670, 9581910, 5388630, 3683670, 12663126, 10564950, 6371670, 9581910, 5388630, 3253590, 12753238, 10655062, 6461782, 9606486, 5413206, 3708246,
  12687702, 10589526, 6396246, 9553238, 5806422, 3708246, 12687702, 10589526, 6396246, 9606486, 5413206, 3708246, 12687702, 10589526, 6396246, 9606486
]
def wit2AExtra_11 : List Nat := [
  5413206, 3261782, 12858278, 10769318, 6837158, 9712486, 5780326, 3691366, 12661606, 10572646, 6378406, 9515878, 5780326, 3691366, 12661606, 10572646,
  6378406, 9515878, 5780326, 3691366, 12661606, 10572646, 6378406, 9515878, 5321638, 3232678, 12728678, 10762598, 6830438, 9712486, 5780326, 3691366,
  12661606, 10572646, 6371686, 9515878, 5780326, 3691366, 12661606, 10572646, 6371686, 9515878, 5780326, 3691366, 12661606, 10572646, 6371686, 9515878,
  5323110, 3225958, 12751718, 10785638, 6853478, 9712486, 5780326, 3445606, 12661606, 10589030, 6394726, 9515878, 5780326, 3248998, 12661606, 10589030,
  6394726, 9515878, 5780326, 3248998, 12661606, 10589030, 6394726, 9515878, 5346150, 3248998, 12728678, 10762598, 6830438, 9581926, 5388646, 3683686,
  12663142, 10564966, 6371686, 9516390, 5323110, 3683686, 12663142, 10564966, 6371686, 9516390, 5323110, 3683686, 12663142, 10564966, 6371686, 9516390,
  5323110, 3225958, 12728678, 10655078, 6830438, 9581926, 5388646, 3683686, 12663142, 10564966, 6371686, 9516390, 5323110, 3683686, 12663142, 10564966,
  6371686, 9516390, 5323110, 3683686, 12663142, 10564966, 6371686, 9516390, 5323110, 3249510, 12753254, 10655078, 6461798, 9606502, 5413222, 3708262,
  12687718, 10589542, 6396262, 9540966, 5347686, 3249510, 12687718, 10589542, 6396262, 9540966, 5347686, 3249510, 12687718, 10589542, 6396262, 9540966,
  5347686, 3249510, 12729446, 10763366, 6831206, 9714278, 5782118, 3693158, 12663398, 10574438, 6372454, 9517670, 5782118, 3693158, 12663398, 10574438,
  6372454, 9517670, 5782118, 3693158, 12663398, 10574438, 6372454, 9517670, 5323878, 3226726, 12753510, 10787430, 6855270, 9606758, 5782118, 3708518,
  12663398, 10589798, 6396518, 9541222, 5782118, 3708518, 12663398, 10589798, 6396518, 9541222, 5782118, 3708518, 12663398, 10589798, 6396518, 9541222,
  5347942, 3250790, 12753510, 10787430, 6855270, 9606758, 5413478, 3708518, 12687974, 10589798, 6396518, 9541222, 5347942, 3708518, 12687974, 10589798,
  6396518, 9541222, 5347942, 3708518, 12687974, 10589798, 6396518, 9541222, 5347942, 3250790, 9619046, 5810790, 3720806, 9553510, 5810790, 3720806,
  9553510, 5810790, 3720806, 9553510, 5360230, 3263078, 12866355, 12866355, 9724723, 12866355, 12866355, 9724723, 12673843, 12673843, 10577203, 12866355,
  12866355, 9724723, 12870451, 9724723, 9724723, 5792563, 12673843, 12673843, 9724723, 5792563, 12673843, 12673843, 10577203, 5792563, 12673843, 12673843
]
def wit2AExtra_12 : List Nat := [
  9724723, 6382899, 12870451, 9724723, 9724723, 5792563, 12673843, 12673843, 9724723, 5792563, 12673843, 12673843, 10577203, 5792563, 12673843, 12673843,
  9724723, 6382483, 12870451, 9724723, 9724723, 5792563, 12673843, 12673843, 9724723, 5792563, 12673843, 12673843, 10578227, 5792563, 12673843, 12673843,
  9724723, 6383923, 12886835, 9741107, 5808947, 12690227, 12690227, 5808947, 12690227, 12690227, 5808947, 12690227, 12690227, 6400307, 12739381, 9593653,
  9593653, 6837045, 10576693, 12673845, 10576693, 6837045, 10576693, 12673845, 10576693, 6837045, 10576693, 12673845, 10576693, 6382389, 12739381, 9593653,
  9593653, 3695413, 10576693, 12673845, 10576693, 3695413, 10576693, 12673845, 10576693, 3695413, 10576693, 12673845, 10576693, 6382485, 12739381, 9593653,
  9593653, 3695413, 10576693, 12673845, 10576693, 3695413, 10576693, 12673845, 10576693, 3695413, 10576693, 12673845, 10576693, 6383925, 12751669, 12751669,
  10785589, 6853429, 10785589, 12882741, 10785589, 6853429, 12751669, 12751669, 10593077, 6853429, 12751669, 12751669, 10785589, 6398773, 10642261, 9593685,
  9593685, 3695445, 10576725, 12858261, 10576725, 3695445, 10576725, 9593685, 10576725, 3695445, 10576725, 9593685, 10576725, 6382485, 10642261, 9593685,
  9593685, 3695445, 10576725, 12663381, 10576725, 3695445, 10576725, 9593685, 10576725, 3695445, 10576725, 9593685, 10576725, 6371925, 10654549, 12751701,
  10654549, 6853461, 10785621, 12690261, 10785621, 6853461, 10654549, 12751701, 10654549, 6853461, 10654549, 12751701, 10654549, 6398805, 10631509, 12728661,
  10631509, 6830421, 10762581, 12663893, 10762581, 6830421, 10631509, 12728661, 10631509, 6830421, 10631509, 12728661, 10631509, 6372437, 10659157, 9610581,
  9610581, 3712341, 10593621, 12691797, 10593621, 3712341, 10593621, 9610581, 10593621, 3712341, 10593621, 9610581, 10593621, 6400341, 10667349, 9618773,
  3720533, 10601813, 10601813, 3720533, 10601813, 10601813, 3720533, 10601813, 10601813, 6408533, 12858166, 9712438, 9712438, 5780278, 12661558, 12661558,
  9712438, 5780278, 12661558, 12661558, 10572598, 5780278, 12661558, 12661558, 9712438, 6378294, 12858166, 9712438, 9712438, 5780278, 12661558, 12661558,
  9712438, 5780278, 12661558, 12661558, 10572598, 5780278, 12661558, 12661558, 9712438, 6370198, 12858166, 9712438, 9712438, 5780278, 12661558, 12661558,
  9712438, 5780278, 12661558, 12661558, 10572598, 5780278, 12661558, 12661558, 9712438, 6371638, 12858166, 9712438, 9712438, 5780278, 12661558, 12661558
]
def wit2AExtra_13 : List Nat := [
  9712438, 5780278, 12661558, 12661558, 10588982, 5780278, 12661558, 12661558, 9712438, 6394678, 12727126, 9581398, 9581398, 3683158, 10564438, 12661590,
  10564438, 3683158, 10564438, 12661590, 10564438, 3683158, 10564438, 12661590, 10564438, 6370198, 12727126, 9581398, 9581398, 3683158, 10564438, 12661590,
  10564438, 3683158, 10564438, 12661590, 10564438, 3683158, 10564438, 12661590, 10564438, 6371670, 12727126, 9581398, 9581398, 3683158, 10564438, 12661590,
  10564438, 3683158, 10564438, 12661590, 10564438, 3683158, 10564438, 12661590, 10564438, 6394710, 10630486, 9581910, 9581910, 3683670, 10564950, 12663126,
  10564950, 3683670, 10564950, 9581910, 10564950, 3683670, 10564950, 9581910, 10564950, 6371670, 10630486, 9581910, 9581910, 3683670, 10564950, 9545046,
  10564950, 3683670, 10564950, 9581910, 10564950, 3683670, 10564950, 9581910, 10564950, 3253590, 10655062, 9606486, 9606486, 3708246, 10589526, 9553238,
  10589526, 3708246, 10589526, 9606486, 10589526, 3708246, 10589526, 9606486, 10589526, 3261782, 12858278, 9712486, 9712486, 5780326, 12661606, 9515878,
  9515878, 5780326, 12661606, 9515878, 9515878, 5780326, 12661606, 9515878, 9515878, 5321638, 12728678, 9712486, 9712486, 5780326, 12661606, 9515878,
  9515878, 5780326, 12661606, 9515878, 9515878, 5780326, 12661606, 9515878, 9515878, 3225958, 12751718, 9712486, 9712486, 5780326, 12661606, 9515878,
  9515878, 5780326, 12661606, 9515878, 9515878, 5780326, 12661606, 9515878, 9515878, 3248998, 12728678, 9581926, 9581926, 3683686, 10564966, 9516390,
  9516390, 3683686, 10564966, 9516390, 9516390, 3683686, 10564966, 9516390, 9516390, 3225958, 10655078, 9581926, 9581926, 3683686, 10564966, 9516390,
  9516390, 3683686, 10564966, 9516390, 9516390, 3683686, 10564966, 9516390, 9516390, 3249510, 10655078, 9606502, 9606502, 3708262, 10589542, 9540966,
  3249510, 3249510, 10589542, 9540966, 3249510, 3249510, 10589542, 9540966, 3249510, 3249510, 12729446, 9714278, 9714278, 5782118, 12663398, 9517670,
  9517670, 5782118, 12663398, 9517670, 9517670, 5782118, 12663398, 9517670, 9517670, 3226726, 12753510, 9606758, 9606758, 3708518, 10589798, 9541222,
  9541222, 3708518, 10589798, 9541222, 9541222, 3708518, 10589798, 9541222, 9541222, 3250790, 12753510, 9606758, 9606758, 3708518, 10589798, 9541222,
  9541222, 3708518, 10589798, 9541222, 9541222, 3708518, 10589798, 9541222, 9541222, 3250790, 9619046, 9619046, 3720806, 9553510, 9553510, 3720806
]
def wit2AExtra_14 : List Nat := [
  9553510, 9553510, 3720806, 9553510, 9553510, 3263078, 12866355, 12866355, 9724723, 12866355, 12866355, 9724723, 12673843, 12673843, 10577203, 12866355,
  12866355, 9724723, 12870451, 9724723, 9724723, 5792563, 12673843, 12673843, 9724723, 5792563, 12673843, 12673843, 10577203, 5792563, 12673843, 12673843,
  9724723, 6382899, 12870451, 9724723, 9724723, 5792563, 12673843, 12673843, 9724723, 5792563, 12673843, 12673843, 10577203, 5792563, 12673843, 12673843,
  9724723, 6382483, 12870451, 9724723, 9724723, 5792563, 12673843, 12673843, 9724723, 5792563, 12673843, 12673843, 10578227, 5792563, 12673843, 12673843,
  9724723, 6383923, 12886835, 9741107, 5808947, 12690227, 12690227, 5808947, 12690227, 12690227, 5808947, 12690227, 12690227, 6400307, 12739381, 9593653,
  9593653, 6837045, 10576693, 12673845, 10576693, 6837045, 10576693, 12673845, 10576693, 6837045, 10576693, 12673845, 10576693, 6382389, 12739381, 9593653,
  9593653, 3695413, 10576693, 12673845, 10576693, 3695413, 10576693, 12673845, 10576693, 3695413, 10576693, 12673845, 10576693, 6382485, 12739381, 9593653,
  9593653, 3695413, 10576693, 12673845, 10576693, 3695413, 10576693, 12673845, 10576693, 3695413, 10576693, 12673845, 10576693, 6383925, 12751669, 12751669,
  10785589, 6853429, 10785589, 12882741, 10785589, 6853429, 12751669, 12751669, 10593077, 6853429, 12751669, 12751669, 10785589, 6398773, 10642261, 9593685,
  9593685, 3695445, 10576725, 12858261, 10576725, 3695445, 10576725, 9593685, 10576725, 3695445, 10576725, 9593685, 10576725, 6382485, 10642261, 9593685,
  9593685, 3695445, 10576725, 12663381, 10576725, 3695445, 10576725, 9593685, 10576725, 3695445, 10576725, 9593685, 10576725, 6371925, 10654549, 12751701,
  10654549, 6853461, 10785621, 12690261, 10785621, 6853461, 10654549, 12751701, 10654549, 6853461, 10654549, 12751701, 10654549, 6398805, 10631509, 12728661,
  10631509, 6830421, 10762581, 12663893, 10762581, 6830421, 10631509, 12728661, 10631509, 6830421, 10631509, 12728661, 10631509, 6372437, 10659157, 9610581,
  9610581, 3712341, 10593621, 12691797, 10593621, 3712341, 10593621, 9610581, 10593621, 3712341, 10593621, 9610581, 10593621, 6400341, 10667349, 9618773,
  3720533, 10601813, 10601813, 3720533, 10601813, 10601813, 3720533, 10601813, 10601813, 6408533, 12858166, 9712438, 9712438, 5780278, 12661558, 12661558,
  9712438, 5780278, 12661558, 12661558, 10572598, 5780278, 12661558, 12661558, 9712438, 6378294, 12858166, 9712438, 9712438, 5780278, 12661558, 12661558
]
def wit2AExtra_15 : List Nat := [
  9712438, 5780278, 12661558, 12661558, 10572598, 5780278, 12661558, 12661558, 9712438, 6370198, 12858166, 9712438, 9712438, 5780278, 12661558, 12661558,
  9712438, 5780278, 12661558, 12661558, 10572598, 5780278, 12661558, 12661558, 9712438, 6371638, 12858166, 9712438, 9712438, 5780278, 12661558, 12661558,
  9712438, 5780278, 12661558, 12661558, 10588982, 5780278, 12661558, 12661558, 9712438, 6394678, 12727126, 9581398, 9581398, 3683158, 10564438, 12661590,
  10564438, 3683158, 10564438, 12661590, 10564438, 3683158, 10564438, 12661590, 10564438, 6370198, 12727126, 9581398, 9581398, 3683158, 10564438, 12661590,
  10564438, 3683158, 10564438, 12661590, 10564438, 3683158, 10564438, 12661590, 10564438, 6371670, 12727126, 9581398, 9581398, 3683158, 10564438, 12661590,
  10564438, 3683158, 10564438, 12661590, 10564438, 3683158, 10564438, 12661590, 10564438, 6394710, 10630486, 9581910, 9581910, 3683670, 10564950, 12663126,
  10564950, 3683670, 10564950, 9581910, 10564950, 3683670, 10564950, 9581910, 10564950, 6371670, 10630486, 9581910, 9581910, 3683670, 10564950, 9545046,
  10564950, 3683670, 10564950, 9581910, 10564950, 3683670, 10564950, 9581910, 10564950, 3253590, 10655062, 9606486, 9606486, 3708246, 10589526, 9553238,
  10589526, 3708246, 10589526, 9606486, 10589526, 3708246, 10589526, 9606486, 10589526, 3261782, 12858278, 9712486, 9712486, 5780326, 12661606, 9515878,
  9515878, 5780326, 12661606, 9515878, 9515878, 5780326, 12661606, 9515878, 9515878, 5321638, 12728678, 9712486, 9712486, 5780326, 12661606, 9515878,
  9515878, 5780326, 12661606, 9515878, 9515878, 5780326, 12661606, 9515878, 9515878, 3225958, 12751718, 9712486, 9712486, 5780326, 12661606, 9515878,
  9515878, 5780326, 12661606, 9515878, 9515878, 5780326, 12661606, 9515878, 9515878, 3248998, 12728678, 9581926, 9581926, 3683686, 10564966, 9516390,
  9516390, 3683686, 10564966, 9516390, 9516390, 3683686, 10564966, 9516390, 9516390, 3225958, 10655078, 9581926, 9581926, 3683686, 10564966, 9516390,
  9516390, 3683686, 10564966, 9516390, 9516390, 3683686, 10564966, 9516390, 9516390, 3249510, 10655078, 9606502, 9606502, 3708262, 10589542, 9540966,
  3249510, 3249510, 10589542, 9540966, 3249510, 3249510, 10589542, 9540966, 3249510, 3249510, 12729446, 9714278, 9714278, 5782118, 12663398, 9517670,
  9517670, 5782118, 12663398, 9517670, 9517670, 5782118, 12663398, 9517670, 9517670, 3226726, 12753510, 9606758, 9606758, 3708518, 10589798, 9541222
]
def wit2AExtra_16 : List Nat := [
  9541222, 3708518, 10589798, 9541222, 9541222, 3708518, 10589798, 9541222, 9541222, 3250790, 12753510, 9606758, 9606758, 3708518, 10589798, 9541222,
  9541222, 3708518, 10589798, 9541222, 9541222, 3708518, 10589798, 9541222, 9541222, 3250790, 9619046, 9619046, 3720806, 9553510, 9553510, 3720806,
  9553510, 9553510, 3720806, 9553510, 9553510, 3263078, 12866355, 12866355, 12673843, 12866355, 12866355, 12866355, 12673843, 12866355, 12866355, 12866355,
  12673843, 12866355, 12858165, 12858165, 12735285, 12858165, 5387094, 6370134, 6370134, 6370134, 12866355, 12866355, 12673843, 12866355, 12870451, 12870451,
  12674355, 12870451, 12870451, 12870451, 12674355, 12870451, 12870451, 12870451, 12675379, 12870451, 9741107, 12690227, 12690227, 12690227, 12739381, 12673845,
  12673845, 12673845, 12739381, 12673845, 12673845, 12673845, 12739381, 12673845, 12673845, 12673845, 12882741, 12882741, 12690229, 12882741, 9593685, 10576725,
  10576725, 10576725, 9593685, 10576725, 10576725, 10576725, 12751701, 10785621, 12751701, 12751701, 12728661, 10762581, 12728661, 12728661, 9610581, 10593621,
  10593621, 10593621, 9618773, 10601813, 10601813, 10601813, 12858166, 12858166, 12669750, 12858166, 12858166, 12858166, 12669750, 12858166, 12858166, 12858166,
  12669750, 12858166, 12858166, 12858166, 12686134, 12858166, 12727126, 12661590, 12661590, 12661590, 12727126, 12661590, 12661590, 12661590, 12727126, 12661590,
  12661590, 12661590, 9581910, 10564950, 10564950, 10564950, 9581910, 10564950, 10564950, 10564950, 9606486, 10589526, 10589526, 10589526, 9712486, 12661606,
  12661606, 12661606, 9712486, 12661606, 12661606, 12661606, 9712486, 12661606, 12661606, 12661606, 9581926, 9516390, 9516390, 9516390, 9581926, 9516390,
  9516390, 9516390, 9606502, 3249510, 3249510, 3249510, 9714278, 12663398, 12663398, 12663398, 9606758, 9541222, 9541222, 9541222, 9606758, 9541222,
  9541222, 9541222, 9619046, 9553510, 9553510, 9553510, 12866355, 12866355, 12673843, 12866355, 9724723, 12673843, 12673843, 12673843, 9724723, 12673843,
  12673843, 12673843, 9724723, 12673843, 12673843, 12673843, 9741107, 12690227, 12690227, 12690227, 9593653, 10576693, 10576693, 10576693, 9593653, 10576693,
  10576693, 10576693, 9593653, 10576693, 10576693, 10576693, 12751669, 10785589, 12751669, 12751669, 9593685, 10576725, 10576725, 10576725, 9593685, 10576725,
  10576725, 10576725, 10654549, 10785621, 10654549, 10654549, 10631509, 10762581, 10631509, 10631509, 9610581, 10593621, 10593621, 10593621, 9618773, 10601813
]
def wit2AExtra_17 : List Nat := [
  10601813, 10601813, 9712438, 12661558, 12661558, 12661558, 9712438, 12661558, 12661558, 12661558, 9712438, 12661558, 12661558, 12661558, 9712438, 12661558,
  12661558, 12661558, 9581398, 10564438, 10564438, 10564438, 9581398, 10564438, 10564438, 10564438, 9581398, 10564438, 10564438, 10564438, 9581910, 10564950,
  10564950, 10564950, 9581910, 10564950, 10564950, 10564950, 9606486, 10589526, 10589526, 10589526, 9712486, 9515878, 9515878, 9515878, 9712486, 9515878,
  9515878, 9515878, 9712486, 9515878, 9515878, 9515878, 9581926, 9516390, 9516390, 9516390, 9581926, 9516390, 9516390, 9516390, 9606502, 3249510,
  3249510, 3249510, 9714278, 9517670, 9517670, 9517670, 9606758, 9541222, 9541222, 9541222, 9606758, 9541222, 9541222, 9541222, 9619046, 9553510,
  9553510, 9553510, 7, 151, 549687, 549687, 549687, 287547, 550199, 550199, 550199, 287639, 289079, 289079, 551223, 289079,
  566071, 566071, 566071, 108855, 549719, 549719, 549719, 287639, 549719, 549719, 549719, 158039, 303959, 303959, 566103, 303959,
  158039, 551255, 158039, 158039, 173399, 566615, 173399, 173399, 181591, 574807, 181591, 181591, 545639, 545639, 545639, 283559,
  545639, 545639, 545639, 276839, 299879, 299879, 562023, 299879, 537959, 537959, 537959, 276839, 537959, 537959, 537959, 169319,
  169319, 562535, 169319, 169319, 539239, 539239, 539239, 88679, 562791, 104039, 104039, 104039, 562791, 104039, 104039, 104039,
  575079, 116327, 116327, 116327, 287543, 287543, 549687, 287543, 549687, 549687, 549687, 91031, 549687, 549687, 549687, 92471,
  566071, 566071, 566071, 108855, 549719, 549719, 549719, 91031, 549719, 549719, 549719, 158039, 562007, 562007, 562007, 107351,
  538967, 538967, 538967, 158039, 173399, 566615, 173399, 173399, 181591, 574807, 181591, 181591, 537447, 537447, 537447, 86951,
  537447, 537447, 537447, 80231, 537447, 537447, 537447, 103271, 537959, 537959, 537959, 80231, 537959, 537959, 537959, 169319,
  169319, 562535, 169319, 169319, 538215, 538215, 538215, 80487, 538215, 538215, 538215, 104039, 169575, 104039, 104039, 104039,
  566887, 566887, 566887, 116327, 7, 151, 545591, 545591, 545591, 90935, 545591, 545591, 545591, 90935, 545591, 545591
]
def wit2AExtra_18 : List Nat := [
  545591, 90935, 561975, 561975, 561975, 107319, 537431, 537431, 537431, 90967, 537431, 537431, 537431, 90967, 537431, 537431,
  537431, 168791, 537943, 537943, 537943, 145751, 537943, 537943, 537943, 169303, 169303, 562519, 169303, 169303, 275303, 78695,
  78695, 78695, 275303, 78695, 78695, 78695, 275303, 78695, 78695, 78695, 144743, 79207, 79207, 79207, 144743, 79207,
  79207, 79207, 169319, 103783, 103783, 103783, 538215, 79463, 79463, 79463, 538215, 79463, 79463, 79463, 169575, 104039,
  104039, 104039, 566887, 108135, 108135, 108135, 287543, 287543, 549687, 287543, 549687, 549687, 549687, 91031, 549687, 549687,
  549687, 92471, 566071, 566071, 566071, 108855, 549719, 549719, 549719, 91031, 549719, 549719, 549719, 158039, 562007, 562007,
  562007, 107351, 538967, 538967, 538967, 158039, 173399, 566615, 173399, 173399, 181591, 574807, 181591, 181591, 537447, 537447,
  537447, 86951, 537447, 537447, 537447, 80231, 537447, 537447, 537447, 103271, 537959, 537959, 537959, 80231, 537959, 537959,
  537959, 169319, 169319, 562535, 169319, 169319, 538215, 538215, 538215, 80487, 538215, 538215, 538215, 104039, 169575, 104039,
  104039, 104039, 566887, 566887, 566887, 116327, 287543, 287543, 549687, 287543, 549687, 549687, 549687, 91031, 549687, 549687,
  549687, 92471, 566071, 566071, 566071, 108855, 549719, 549719, 549719, 91031, 549719, 549719, 549719, 92503, 562007, 562007,
  562007, 107351, 538967, 538967, 538967, 92503, 562519, 562519, 562519, 107863, 562519, 562519, 562519, 116055, 537447, 537447,
  537447, 86951, 537447, 537447, 537447, 80231, 537447, 537447, 537447, 103271, 537959, 537959, 537959, 80231, 537959, 537959,
  537959, 103783, 169319, 103783, 103783, 103783, 538215, 538215, 538215, 80487, 538215, 538215, 538215, 104039, 169575, 104039,
  104039, 104039, 566887, 566887, 566887, 116327, 9724731, 12673851, 12673851, 12673851, 9593751, 10576791, 10576791, 10576791, 9595191, 10578231,
  10578231, 10578231, 9611575, 10594615, 10594615, 10594615, 9593751, 10576791, 10576791, 10576791, 9595223, 10578263, 10578263, 10578263, 9610071, 10593111
]
def wit2AExtra_19 : List Nat := [
  10593111, 10593111, 9595223, 10578263, 10578263, 10578263, 9610583, 10593623, 10593623, 10593623, 9618775, 10601815, 10601815, 10601815, 9589671, 10572711,
  10572711, 10572711, 9582951, 10565991, 10565991, 10565991, 9605991, 10589031, 10589031, 10589031, 9582951, 10565991, 10565991, 10565991, 9606503, 10589543,
  10589543, 10589543, 9606503, 10589543, 10589543, 10589543, 9714279, 9517671, 9517671, 9517671, 9606759, 9541223, 9541223, 9541223, 9606759, 9541223,
  9541223, 9541223, 9619047, 9553511, 9553511, 9553511, 811959, 616823, 633207, 616823, 632183, 640375, 612983, 628343, 628343, 632439,
  27575, 44407, 52599, 44407, 549815, 549815, 549815, 287675, 551287, 551287, 551287, 92599, 567671, 567671, 567671, 108983,
  551287, 551287, 551287, 93303, 566647, 566647, 566647, 109687, 574839, 574839, 574839, 117879, 547447, 547447, 547447, 93303,
  562807, 562807, 562807, 109687, 562807, 562807, 562807, 116343, 566903, 566903, 566903, 116343, 27575, 44407, 52599, 44407,
  9023, 4927, 4927, 4927, 17215, 17215, 33599, 17215, 9023, 4927, 4927, 4927, 9055, 4959, 4959, 4959,
  9055, 4959, 4959, 4959, 9567, 5471, 5471, 5471, 9071, 4975, 4975, 4975, 9071, 4975, 4975, 4975,
  9583, 5487, 5487, 5487, 9839, 5743, 5743, 5743, 9023, 4927, 4927, 4927, 9023, 4927, 4927, 4927,
  9023, 4927, 4927, 4927, 9055, 4959, 4959, 4959, 9055, 4959, 4959, 4959, 9567, 5471, 5471, 5471,
  9071, 4975, 4975, 4975, 9071, 4975, 4975, 4975, 9583, 5487, 5487, 5487, 9839, 5743, 5743, 5743,
  9023, 4927, 4927, 4927, 9023, 4927, 4927, 4927, 9023, 4927, 4927, 4927, 9055, 4959, 4959, 4959,
  9055, 4959, 4959, 4959, 9567, 5471, 5471, 5471, 9071, 4975, 4975, 4975, 9071, 4975, 4975, 4975,
  9583, 5487, 5487, 5487, 9839, 5743, 5743, 5743, 275263, 78655, 78655, 78655, 275263, 78655, 78655, 78655,
  144223, 78687, 78687, 78687, 275263, 275263, 537407, 275263, 275263, 275263, 537407, 275263, 275263, 275263, 537407, 275263
]
def wit2AExtra_20 : List Nat := [
  275263, 275263, 537407, 275263, 144223, 78687, 78687, 78687, 144223, 78687, 78687, 78687, 144223, 78687, 78687, 78687,
  144735, 79199, 79199, 79199, 144735, 79199, 79199, 79199, 152927, 87391, 87391, 87391, 144239, 78703, 78703, 78703,
  144239, 78703, 78703, 78703, 144239, 78703, 78703, 78703, 144751, 79215, 79215, 79215, 144751, 79215, 79215, 79215,
  152943, 87407, 87407, 87407, 145007, 79471, 79471, 79471, 145007, 79471, 79471, 79471, 153199, 87663, 87663, 87663,
  157295, 91759, 91759, 91759, 275263, 78655, 78655, 78655, 275263, 78655, 78655, 78655, 275263, 78655, 78655, 78655,
  275263, 78655, 78655, 78655, 144223, 78687, 78687, 78687, 144223, 78687, 78687, 78687, 144223, 78687, 78687, 78687,
  144735, 79199, 79199, 79199, 144735, 79199, 79199, 79199, 152927, 87391, 87391, 87391, 144239, 78703, 78703, 78703,
  144239, 78703, 78703, 78703, 144239, 78703, 78703, 78703, 144751, 79215, 79215, 79215, 144751, 79215, 79215, 79215,
  152943, 87407, 87407, 87407, 145007, 79471, 79471, 79471, 145007, 79471, 79471, 79471, 153199, 87663, 87663, 87663,
  157295, 91759, 91759, 91759, 9712447, 12661567, 12661567, 12661567, 9712447, 12661567, 12661567, 12661567, 5387103, 6370143, 6370143, 6370143,
  13183, 13183, 13695, 13951, 1919, 13183, 13183, 13695, 13951, 275327, 78719, 78719, 78719, 275327, 78719, 78719,
  78719, 275327, 78719, 78719, 78719, 144767, 79231, 79231, 79231, 144767, 79231, 79231, 79231, 152959, 87423, 87423,
  87423, 145023, 79487, 79487, 79487, 145023, 79487, 79487, 79487, 153215, 87679, 87679, 87679, 157311, 91775, 91775,
  91775, 1919, 1919, 4, 4, 4, 4, 4, 4, 307, 1075, 307, 309, 309, 1109, 310,
  310, 2134, 2150, 307, 1075, 307, 309, 309, 1109, 310, 310, 2134, 2150, 307, 1075, 307,
  309, 309, 1109, 310, 310, 1110, 1126, 307, 1075, 307, 309, 309, 1109, 310, 310, 1110
]
def wit2AExtra_21 : List Nat := [
  1126, 307, 1075, 307, 309, 309, 341, 310, 310, 342, 358, 17715, 17971, 17971, 18739, 34101,
  34101, 18741, 33621, 33621, 35157, 17206, 17206, 17206, 4950, 4950, 9558, 17254, 17254, 9574, 34406, 17715,
  17715, 17715, 18739, 17205, 17205, 17205, 4949, 4949, 34133, 4918, 4918, 4918, 4950, 4950, 5462, 4966,
  4966, 5478, 34406, 17715, 17715, 17715, 18739, 17205, 17205, 17205, 4949, 4949, 34133, 4918, 4918, 4918,
  4950, 4950, 5462, 4966, 4966, 5478, 34406, 49971, 49971, 38195, 21811, 49971, 49971, 38195, 21811, 49971,
  49971, 38195, 21811, 49971, 49971, 39219, 22835, 25397, 21301, 37685, 21301, 25397, 21301, 37685, 21301, 25397,
  21301, 37685, 21301, 25429, 21333, 13141, 13141, 25429, 21333, 13141, 13141, 42325, 38229, 38229, 14677, 25398,
  21302, 13110, 13110, 25398, 21302, 13110, 13110, 25398, 21302, 13110, 13110, 25430, 21334, 13142, 13142, 25430,
  21334, 13142, 13142, 42326, 38230, 13654, 13654, 25446, 21350, 13158, 13158, 25446, 21350, 13158, 13158, 42342,
  38246, 13670, 13670, 42598, 38502, 38502, 14950, 283443, 283443, 283443, 275253, 78678, 287539, 287539, 287539, 287539,
  303923, 283445, 283445, 283445, 299829, 275285, 275285, 275285, 144725, 144725, 169301, 275254, 275254, 275254, 275254, 78678,
  78678, 78678, 79190, 79190, 103766, 78694, 78694, 78694, 79206, 79206, 103782, 79462, 79462, 104038, 108134, 12866355,
  10769715, 9724723, 12870451, 10773811, 6837555, 9725235, 5792563, 3433779, 12870451, 10773811, 6841651, 9725235, 5793075, 3433875, 12870451, 10770739,
  6842675, 9724723, 5794099, 3434803, 12690227, 6854963, 5808947, 12673845, 10773301, 6837045, 9724725, 5399349, 3433269, 12673845, 10773301, 6841141,
  9724725, 5792565, 3695925, 12673845, 10773301, 6841141, 9724725, 5792565, 3434805, 12882741, 10785589, 6857525, 9610037, 5808949, 3449653, 12858261,
  10576725, 6837141, 9593685, 5399445, 3695445, 12728661, 10576725, 6830421, 9593685, 5388885, 3695445, 12751701, 10785621, 6853461, 9610069, 5415765
]
def wit2AExtra_22 : List Nat := [
  3449685, 12728661, 10762581, 6830421, 9595221, 5389397, 3696981, 12728661, 10593621, 6830421, 9610581, 5417301, 3712341, 10601813, 6854997, 3720533,
  12858166, 10769206, 6378294, 9720630, 5780278, 3429174, 12858166, 10769206, 6837046, 9720630, 5788470, 3691830, 12858166, 10769206, 6837046, 9720630,
  5788470, 3430710, 12858166, 10588982, 6853430, 9712438, 5804854, 3445558, 12661590, 10761046, 6828886, 9712470, 5780310, 3691350, 12661590, 10761046,
  6828886, 9712470, 5780310, 3691350, 12661590, 10761046, 6828886, 9712470, 5780310, 3445590, 12663126, 10564950, 6371670, 9581910, 5388630, 3683670,
  12663126, 10564950, 6371670, 9581910, 5388630, 3683670, 12687702, 10589526, 6396246, 9606486, 5413206, 3708246, 12661606, 10572646, 6378406, 9712486,
  5780326, 3691366, 12661606, 10572646, 6371686, 9712486, 5780326, 3691366, 12661606, 10589030, 6394726, 9712486, 5780326, 3445606, 12663142, 10564966,
  6371686, 9516390, 5323110, 3683686, 12663142, 10564966, 6371686, 9516390, 5323110, 3683686, 12687718, 10589542, 6396262, 9540966, 5347686, 3249510,
  12663398, 10574438, 6372454, 9714278, 5782118, 3693158, 12663398, 10589798, 6396518, 9541222, 5782118, 3708518, 12687974, 10589798, 6396518, 9541222,
  5347942, 3708518, 9553510, 5810790, 3720806, 283443, 283443, 283443, 283443, 299827, 275253, 275253, 275253, 275253, 144213, 144213,
  144213, 144725, 144725, 169301, 78646, 78646, 78646, 78646, 78678, 78678, 78678, 79190, 79190, 103766, 78694, 78694,
  78694, 79206, 79206, 103782, 79462, 79462, 104038, 108134, 12866355, 10769715, 9724723, 12673843, 10577203, 6837555, 9724723, 5792563,
  3433779, 12673843, 10577203, 6841651, 9724723, 5792563, 3695923, 12673843, 10770739, 6838579, 9724723, 5792563, 3434803, 12690227, 6854963, 5808947,
  12673845, 10576693, 6837045, 9593653, 5399349, 3433269, 12673845, 10576693, 6841141, 9593653, 5792565, 3695413, 12673845, 10576693, 6841141, 9593653,
  5792565, 3695413, 12751669, 10785589, 6853429, 9610037, 5415733, 3449653, 12727189, 10576725, 6828949, 9593685, 5399445, 3695445, 12728661, 10576725,
  6830421, 9593685, 5388885, 3695445, 12751701, 10654549, 6853461, 9610069, 5415765, 3449685, 12728661, 10631509, 6830421, 9595221, 5389397, 3696981,
  12728661, 10593621, 6830421, 9610581, 5417301, 3712341, 10601813, 6854997, 3720533, 12661558, 10572598, 6378294, 9712438, 5780278, 3429174, 12661558
]
def wit2AExtra_23 : List Nat := [
  10572598, 6837046, 9712438, 5780278, 3691318, 12661558, 10572598, 6837046, 9712438, 5780278, 3691318, 12661558, 10588982, 6394678, 9712438, 5780278,
  3445558, 12661590, 10564438, 6828886, 9581398, 5780310, 3683158, 12661590, 10564438, 6828886, 9581398, 5780310, 3683158, 12661590, 10564438, 6828886,
  9581398, 5780310, 3683158, 12663126, 10564950, 6371670, 9581910, 5388630, 3683670, 12663126, 10564950, 6371670, 9581910, 5388630, 3683670, 12687702,
  10589526, 6396246, 9606486, 5413206, 3708246, 12661606, 10572646, 6378406, 9515878, 5780326, 3691366, 12661606, 10572646, 6371686, 9515878, 5780326,
  3691366, 12661606, 10589030, 6394726, 9515878, 5780326, 3248998, 12663142, 10564966, 6371686, 9516390, 5323110, 3683686, 12663142, 10564966, 6371686,
  9516390, 5323110, 3683686, 12687718, 10589542, 6396262, 9540966, 5347686, 3249510, 12663398, 10574438, 6372454, 9517670, 5782118, 3693158, 12663398,
  10589798, 6396518, 9541222, 5782118, 3708518, 12687974, 10589798, 6396518, 9541222, 5347942, 3708518, 9553510, 5810790, 3720806, 12866355, 12866355,
  9724723, 12673843, 12673843, 9724723, 5792563, 12673843, 12673843, 9724723, 5792563, 12673843, 12673843, 9724723, 5792563, 12690227, 12690227, 5808947,
  10576693, 12673845, 10576693, 6837045, 10576693, 12673845, 10576693, 3695413, 10576693, 12673845, 10576693, 3695413, 12751669, 12751669, 10785589, 6853429,
  10576725, 9593685, 10576725, 3695445, 10576725, 9593685, 10576725, 3695445, 10654549, 12751701, 10654549, 6853461, 10631509, 12728661, 10631509, 6830421,
  10593621, 9610581, 10593621, 3712341, 10601813, 10601813, 3720533, 12661558, 12661558, 9712438, 5780278, 12661558, 12661558, 9712438, 5780278, 12661558,
  12661558, 9712438, 5780278, 12661558, 12661558, 9712438, 5780278, 10564438, 12661590, 10564438, 3683158, 10564438, 12661590, 10564438, 3683158, 10564438,
  12661590, 10564438, 3683158, 10564950, 9581910, 10564950, 3683670, 10564950, 9581910, 10564950, 3683670, 10589526, 9606486, 10589526, 3708246, 12661606,
  9515878, 9515878, 5780326, 12661606, 9515878, 9515878, 5780326, 12661606, 9515878, 9515878, 5780326, 10564966, 9516390, 9516390, 3683686, 10564966,
  9516390, 9516390, 3683686, 10589542, 9540966, 3249510, 3249510, 12663398, 9517670, 9517670, 5782118, 10589798, 9541222, 9541222, 3708518, 10589798,
  9541222, 9541222, 3708518, 9553510, 9553510, 3720806, 12866355, 12866355, 9724723, 12673843, 12673843, 9724723, 5792563, 12673843, 12673843, 9724723
]
def wit2AExtra_24 : List Nat := [
  5792563, 12673843, 12673843, 9724723, 5792563, 12690227, 12690227, 5808947, 10576693, 12673845, 10576693, 6837045, 10576693, 12673845, 10576693, 3695413,
  10576693, 12673845, 10576693, 3695413, 12751669, 12751669, 10785589, 6853429, 10576725, 9593685, 10576725, 3695445, 10576725, 9593685, 10576725, 3695445,
  10654549, 12751701, 10654549, 6853461, 10631509, 12728661, 10631509, 6830421, 10593621, 9610581, 10593621, 3712341, 10601813, 10601813, 3720533, 12661558,
  12661558, 9712438, 5780278, 12661558, 12661558, 9712438, 5780278, 12661558, 12661558, 9712438, 5780278, 12661558, 12661558, 9712438, 5780278, 10564438,
  12661590, 10564438, 3683158, 10564438, 12661590, 10564438, 3683158, 10564438, 12661590, 10564438, 3683158, 10564950, 9581910, 10564950, 3683670, 10564950,
  9581910, 10564950, 3683670, 10589526, 9606486, 10589526, 3708246, 12661606, 9515878, 9515878, 5780326, 12661606, 9515878, 9515878, 5780326, 12661606,
  9515878, 9515878, 5780326, 10564966, 9516390, 9516390, 3683686, 10564966, 9516390, 9516390, 3683686, 10589542, 9540966, 3249510, 3249510, 12663398,
  9517670, 9517670, 5782118, 10589798, 9541222, 9541222, 3708518, 10589798, 9541222, 9541222, 3708518, 9553510, 9553510, 3720806, 12866355, 12866355,
  12866355, 12858165, 6370134, 12866355, 12870451, 12870451, 12870451, 12690227, 12673845, 12673845, 12673845, 12882741, 10576725, 10576725, 12751701, 12728661,
  10593621, 10601813, 12858166, 12858166, 12858166, 12858166, 12661590, 12661590, 12661590, 10564950, 10564950, 10589526, 12661606, 12661606, 12661606, 9516390,
  9516390, 3249510, 12663398, 9541222, 9541222, 9553510, 12866355, 12673843, 12673843, 12673843, 12690227, 10576693, 10576693, 10576693, 12751669, 10576725,
  10576725, 10654549, 10631509, 10593621, 10601813, 12661558, 12661558, 12661558, 12661558, 10564438, 10564438, 10564438, 10564950, 10564950, 10589526, 9515878,
  9515878, 9515878, 9516390, 9516390, 3249510, 9517670, 9541222, 9541222, 9553510, 549687, 550199, 289079, 566071, 549719, 549719, 303959,
  158039, 173399, 181591, 545639, 545639, 299879, 537959, 537959, 169319, 539239, 104039, 104039, 116327, 287543, 549687, 549687,
  566071, 549719, 549719, 562007, 538967, 173399, 181591, 537447, 537447, 537447, 537959, 537959, 169319, 538215, 538215, 104039,
  566887, 545591, 545591, 545591, 561975, 537431, 537431, 537431, 537943, 537943, 169303, 78695, 78695, 78695, 79207, 79207
]
def wit2AExtra_25 : List Nat := [
  103783, 79463, 79463, 104039, 108135, 287543, 549687, 549687, 566071, 549719, 549719, 562007, 538967, 173399, 181591, 537447,
  537447, 537447, 537959, 537959, 169319, 538215, 538215, 104039, 566887, 287543, 549687, 549687, 566071, 549719, 549719, 562007,
  538967, 562519, 562519, 537447, 537447, 537447, 537959, 537959, 103783, 538215, 538215, 104039, 566887, 12673851, 10576791, 10578231,
  10594615, 10576791, 10578263, 10593111, 10578263, 10593623, 10601815, 10572711, 10565991, 10589031, 10565991, 10589543, 10589543, 9517671, 9541223, 9541223,
  9553511, 811959, 616823, 633207, 616823, 632183, 640375, 612983, 628343, 628343, 632439, 27575, 44407, 52599, 44407, 549815,
  551287, 567671, 551287, 566647, 574839, 547447, 562807, 562807, 566903, 27575, 44407, 52599, 44407, 4927, 17215, 4927,
  4959, 4959, 5471, 4975, 4975, 5487, 5743, 4927, 4927, 4927, 4959, 4959, 5471, 4975, 4975, 5487,
  5743, 4927, 4927, 4927, 4959, 4959, 5471, 4975, 4975, 5487, 5743, 78655, 78655, 78687, 275263, 275263,
  275263, 275263, 78687, 78687, 78687, 79199, 79199, 87391, 78703, 78703, 78703, 79215, 79215, 87407, 79471, 79471,
  87663, 91759, 78655, 78655, 78655, 78655, 78687, 78687, 78687, 79199, 79199, 87391, 78703, 78703, 78703, 79215,
  79215, 87407, 79471, 79471, 87663, 91759, 12661567, 12661567, 6370143, 13183, 13183, 13695, 13951, 1919, 13183, 13183,
  13695, 13951, 78719, 78719, 78719, 79231, 79231, 87423, 79487, 79487, 87679, 91775, 1919, 1919, 4, 4,
  4, 4, 4, 4, 307, 1075, 307, 309, 309, 1109, 310, 310, 2134, 2150, 307, 1075,
  307, 309, 309, 1109, 310, 310, 2134, 2150, 307, 1075, 307, 309, 309, 1109, 310, 310,
  1110, 1126, 307, 1075, 307, 309, 309, 1109, 310, 310, 1110, 1126, 307, 1075, 307, 309,
  309, 341, 310, 310, 342, 358, 307, 1075, 307, 309, 309, 341, 310, 310, 342, 358
]
def wit2AExtra_26 : List Nat := [
  17715, 17971, 17971, 18739, 34101, 34101, 18741, 33621, 33621, 35157, 17206, 17206, 17206, 4950, 4950, 9558,
  17254, 17254, 9574, 34406, 17715, 17715, 17715, 18739, 17205, 17205, 17205, 4949, 4949, 34133, 4918, 4918,
  4918, 4950, 4950, 5462, 4966, 4966, 5478, 34406, 17203, 17203, 17203, 17203, 4917, 4917, 4917, 4949,
  4949, 5461, 4918, 4918, 4918, 4950, 4950, 5462, 4966, 4966, 5478, 5734, 17715, 17715, 17715, 18739,
  17205, 17205, 17205, 4949, 4949, 34133, 4918, 4918, 4918, 4950, 4950, 5462, 4966, 4966, 5478, 34406,
  17715, 17715, 17715, 18739, 17205, 17205, 17205, 4949, 4949, 34133, 4918, 4918, 4918, 4950, 4950, 5462,
  4966, 4966, 5478, 34406, 17203, 33587, 33587, 33587, 4917, 4917, 4917, 4949, 4949, 34133, 4918, 4918,
  4918, 4950, 4950, 5462, 4966, 4966, 5478, 34406, 287539, 287539, 287539, 287539, 303923, 283445, 283445, 283445,
  299829, 275285, 275285, 275285, 144725, 144725, 169301, 275254, 275254, 275254, 275254, 78678, 78678, 78678, 79190, 79190,
  103766, 78694, 78694, 78694, 79206, 79206, 103782, 79462, 79462, 104038, 108134, 12866355, 10769715, 9724723, 12870451, 10773811,
  6837555, 9725235, 5792563, 3433779, 12870451, 10773811, 6841651, 9725235, 5793075, 3433875, 12870451, 10770739, 6842675, 9724723, 5794099, 3434803,
  12690227, 6854963, 5808947, 12673845, 10773301, 6837045, 9724725, 5399349, 3433269, 12673845, 10773301, 6841141, 9724725, 5792565, 3695925, 12673845,
  10773301, 6841141, 9724725, 5792565, 3434805, 12882741, 10785589, 6857525, 9610037, 5808949, 3449653, 12858261, 10576725, 6837141, 9593685, 5399445,
  3695445, 12728661, 10576725, 6830421, 9593685, 5388885, 3695445, 12751701, 10785621, 6853461, 9610069, 5415765, 3449685, 12728661, 10762581, 6830421,
  9595221, 5389397, 3696981, 12728661, 10593621, 6830421, 9610581, 5417301, 3712341, 10601813, 6854997, 3720533, 12858166, 10769206, 6378294, 9720630,
  5780278, 3429174, 12858166, 10769206, 6837046, 9720630, 5788470, 3691830, 12858166, 10769206, 6837046, 9720630, 5788470, 3430710, 12858166, 10588982
]
def wit2AExtra_27 : List Nat := [
  6853430, 9712438, 5804854, 3445558, 12661590, 10761046, 6828886, 9712470, 5780310, 3691350, 12661590, 10761046, 6828886, 9712470, 5780310, 3691350,
  12661590, 10761046, 6828886, 9712470, 5780310, 3445590, 12663126, 10564950, 6371670, 9581910, 5388630, 3683670, 12663126, 10564950, 6371670, 9581910,
  5388630, 3683670, 12687702, 10589526, 6396246, 9606486, 5413206, 3708246, 12661606, 10572646, 6378406, 9712486, 5780326, 3691366, 12661606, 10572646,
  6371686, 9712486, 5780326, 3691366, 12661606, 10589030, 6394726, 9712486, 5780326, 3445606, 12663142, 10564966, 6371686, 9516390, 5323110, 3683686,
  12663142, 10564966, 6371686, 9516390, 5323110, 3683686, 12687718, 10589542, 6396262, 9540966, 5347686, 3249510, 12663398, 10574438, 6372454, 9714278,
  5782118, 3693158, 12663398, 10589798, 6396518, 9541222, 5782118, 3708518, 12687974, 10589798, 6396518, 9541222, 5347942, 3708518, 9553510, 5810790,
  3720806, 283443, 283443, 283443, 283443, 299827, 275253, 275253, 275253, 275253, 144213, 144213, 144213, 144725, 144725, 169301,
  78646, 78646, 78646, 78646, 78678, 78678, 78678, 79190, 79190, 103766, 78694, 78694, 78694, 79206, 79206, 103782,
  79462, 79462, 104038, 108134, 12866355, 10769715, 9724723, 12673843, 10577203, 6837555, 9724723, 5792563, 3433779, 12673843, 10577203, 6841651,
  9724723, 5792563, 3695923, 12673843, 10770739, 6838579, 9724723, 5792563, 3434803, 12690227, 6854963, 5808947, 12673845, 10576693, 6837045, 9593653,
  5399349, 3433269, 12673845, 10576693, 6841141, 9593653, 5792565, 3695413, 12673845, 10576693, 6841141, 9593653, 5792565, 3695413, 12751669, 10785589,
  6853429, 9610037, 5415733, 3449653, 12727189, 10576725, 6828949, 9593685, 5399445, 3695445, 12728661, 10576725, 6830421, 9593685, 5388885, 3695445,
  12751701, 10654549, 6853461, 9610069, 5415765, 3449685, 12728661, 10631509, 6830421, 9595221, 5389397, 3696981, 12728661, 10593621, 6830421, 9610581,
  5417301, 3712341, 10601813, 6854997, 3720533, 12661558, 10572598, 6378294, 9712438, 5780278, 3429174, 12661558, 10572598, 6837046, 9712438, 5780278,
  3691318, 12661558, 10572598, 6837046, 9712438, 5780278, 3691318, 12661558, 10588982, 6394678, 9712438, 5780278, 3445558, 12661590, 10564438, 6828886,
  9581398, 5780310, 3683158, 12661590, 10564438, 6828886, 9581398, 5780310, 3683158, 12661590, 10564438, 6828886, 9581398, 5780310, 3683158, 12663126
]
def wit2AExtra_28 : List Nat := [
  10564950, 6371670, 9581910, 5388630, 3683670, 12663126, 10564950, 6371670, 9581910, 5388630, 3683670, 12687702, 10589526, 6396246, 9606486, 5413206,
  3708246, 12661606, 10572646, 6378406, 9515878, 5780326, 3691366, 12661606, 10572646, 6371686, 9515878, 5780326, 3691366, 12661606, 10589030, 6394726,
  9515878, 5780326, 3248998, 12663142, 10564966, 6371686, 9516390, 5323110, 3683686, 12663142, 10564966, 6371686, 9516390, 5323110, 3683686, 12687718,
  10589542, 6396262, 9540966, 5347686, 3249510, 12663398, 10574438, 6372454, 9517670, 5782118, 3693158, 12663398, 10589798, 6396518, 9541222, 5782118,
  3708518, 12687974, 10589798, 6396518, 9541222, 5347942, 3708518, 9553510, 5810790, 3720806, 12866355, 12866355, 9724723, 12673843, 12673843, 9724723,
  5792563, 12673843, 12673843, 9724723, 5792563, 12673843, 12673843, 9724723, 5792563, 12690227, 12690227, 5808947, 10576693, 12673845, 10576693, 6837045,
  10576693, 12673845, 10576693, 3695413, 10576693, 12673845, 10576693, 3695413, 12751669, 12751669, 10785589, 6853429, 10576725, 9593685, 10576725, 3695445,
  10576725, 9593685, 10576725, 3695445, 10654549, 12751701, 10654549, 6853461, 10631509, 12728661, 10631509, 6830421, 10593621, 9610581, 10593621, 3712341,
  10601813, 10601813, 3720533, 12661558, 12661558, 9712438, 5780278, 12661558, 12661558, 9712438, 5780278, 12661558, 12661558, 9712438, 5780278, 12661558,
  12661558, 9712438, 5780278, 10564438, 12661590, 10564438, 3683158, 10564438, 12661590, 10564438, 3683158, 10564438, 12661590, 10564438, 3683158, 10564950,
  9581910, 10564950, 3683670, 10564950, 9581910, 10564950, 3683670, 10589526, 9606486, 10589526, 3708246, 12661606, 9515878, 9515878, 5780326, 12661606,
  9515878, 9515878, 5780326, 12661606, 9515878, 9515878, 5780326, 10564966, 9516390, 9516390, 3683686, 10564966, 9516390, 9516390, 3683686, 10589542,
  9540966, 3249510, 3249510, 12663398, 9517670, 9517670, 5782118, 10589798, 9541222, 9541222, 3708518, 10589798, 9541222, 9541222, 3708518, 9553510,
  9553510, 3720806, 12866355, 12866355, 9724723, 12673843, 12673843, 9724723, 5792563, 12673843, 12673843, 9724723, 5792563, 12673843, 12673843, 9724723,
  5792563, 12690227, 12690227, 5808947, 10576693, 12673845, 10576693, 6837045, 10576693, 12673845, 10576693, 3695413, 10576693, 12673845, 10576693, 3695413,
  12751669, 12751669, 10785589, 6853429, 10576725, 9593685, 10576725, 3695445, 10576725, 9593685, 10576725, 3695445, 10654549, 12751701, 10654549, 6853461
]
def wit2AExtra_29 : List Nat := [
  10631509, 12728661, 10631509, 6830421, 10593621, 9610581, 10593621, 3712341, 10601813, 10601813, 3720533, 12661558, 12661558, 9712438, 5780278, 12661558,
  12661558, 9712438, 5780278, 12661558, 12661558, 9712438, 5780278, 12661558, 12661558, 9712438, 5780278, 10564438, 12661590, 10564438, 3683158, 10564438,
  12661590, 10564438, 3683158, 10564438, 12661590, 10564438, 3683158, 10564950, 9581910, 10564950, 3683670, 10564950, 9581910, 10564950, 3683670, 10589526,
  9606486, 10589526, 3708246, 12661606, 9515878, 9515878, 5780326, 12661606, 9515878, 9515878, 5780326, 12661606, 9515878, 9515878, 5780326, 10564966,
  9516390, 9516390, 3683686, 10564966, 9516390, 9516390, 3683686, 10589542, 9540966, 3249510, 3249510, 12663398, 9517670, 9517670, 5782118, 10589798,
  9541222, 9541222, 3708518, 10589798, 9541222, 9541222, 3708518, 9553510, 9553510, 3720806, 12866355, 12870451, 12870451, 12870451, 12690227, 12673845,
  12673845, 12673845, 12882741, 10576725, 10576725, 12751701, 12728661, 10593621, 10601813, 12858166, 12858166, 12858166, 12858166, 12661590, 12661590, 12661590,
  10564950, 10564950, 10589526, 12661606, 12661606, 12661606, 9516390, 9516390, 3249510, 12663398, 9541222, 9541222, 9553510, 12866355, 12673843, 12673843,
  12673843, 12690227, 10576693, 10576693, 10576693, 12751669, 10576725, 10576725, 10654549, 10631509, 10593621, 10601813, 12661558, 12661558, 12661558, 12661558,
  10564438, 10564438, 10564438, 10564950, 10564950, 10589526, 9515878, 9515878, 9515878, 9516390, 9516390, 3249510, 9517670, 9541222, 9541222, 9553510,
  549687, 550199, 289079, 566071, 549719, 549719, 303959, 158039, 173399, 181591, 545639, 545639, 299879, 537959, 537959, 169319,
  539239, 104039, 104039, 116327, 545591, 545591, 545591, 561975, 537431, 537431, 537431, 537943, 537943, 169303, 78695, 78695,
  78695, 79207, 79207, 103783, 79463, 79463, 104039, 108135, 287543, 549687, 549687, 566071, 549719, 549719, 562007, 538967,
  173399, 181591, 537447, 537447, 537447, 537959, 537959, 169319, 538215, 538215, 104039, 566887, 287543, 549687, 549687, 566071,
  549719, 549719, 562007, 538967, 173399, 181591, 537447, 537447, 537447, 537959, 537959, 169319, 538215, 538215, 104039, 566887,
  287543, 549687, 549687, 566071, 549719, 549719, 562007, 538967, 562519, 562519, 537447, 537447, 537447, 537959, 537959, 103783
]
def wit2AExtra_30 : List Nat := [
  538215, 538215, 104039, 566887, 287543, 549687, 549687, 566071, 549719, 549719, 562007, 538967, 173399, 181591, 537447, 537447,
  537447, 537959, 537959, 169319, 538215, 538215, 104039, 566887, 287543, 549687, 549687, 566071, 549719, 549719, 562007, 538967,
  562519, 562519, 537447, 537447, 537447, 537959, 537959, 103783, 538215, 538215, 104039, 566887, 4927, 17215, 4927, 4959,
  4959, 5471, 4975, 4975, 5487, 5743, 4927, 4927, 4927, 4959, 4959, 5471, 4975, 4975, 5487, 5743,
  4927, 4927, 4927, 4959, 4959, 5471, 4975, 4975, 5487, 5743, 4927, 4927, 4927, 4959, 4959, 5471,
  4975, 4975, 5487, 5743, 4927, 4927, 4927, 4959, 4959, 5471, 4975, 4975, 5487, 5743, 4927, 4927,
  4927, 4959, 4959, 5471, 4975, 4975, 5487, 5743, 275263, 275263, 275263, 275263, 78687, 78687, 78687, 79199,
  79199, 87391, 78703, 78703, 78703, 79215, 79215, 87407, 79471, 79471, 87663, 91759, 78655, 78655, 78655, 78655,
  78687, 78687, 78687, 79199, 79199, 87391, 78703, 78703, 78703, 79215, 79215, 87407, 79471, 79471, 87663, 91759,
  78719, 78719, 78719, 79231, 79231, 87423, 79487, 79487, 87679, 91775, 83, 83, 85, 86, 83, 83,
  85, 86, 83, 83, 85, 86, 83, 83, 85, 86, 83, 83, 85, 86, 83, 83,
  85, 86, 83, 83, 85, 86, 83, 83, 85, 86, 51, 51, 53, 54, 3155, 3155,
  3219, 3125, 3125, 1621, 1334, 1334, 1366, 1382, 3123, 3123, 3123, 1333, 1333, 1621, 822, 822,
  854, 870, 3123, 3123, 3123, 1333, 1333, 1621, 822, 822, 854, 870, 819, 819, 819, 821,
  821, 853, 822, 822, 854, 870, 2355, 2355, 2355, 821, 821, 1621, 822, 822, 854, 870,
  3123, 3123, 3123, 1333, 1333, 1621, 822, 822, 854, 870, 2355, 2355, 2355, 821, 821, 1621
]
def wit2AExtra_31 : List Nat := [
  822, 822, 854, 870, 2355, 2355, 2355, 821, 821, 1621, 822, 822, 854, 870, 50483, 50483,
  50483, 51507, 49973, 49973, 49973, 25429, 25429, 42325, 21302, 21302, 21302, 13142, 13142, 13654, 13158, 13158,
  13670, 38502, 54835, 58963, 54931, 55859, 58933, 58933, 55861, 59029, 59989, 60501, 58678, 58678, 55606, 58198,
  58198, 59734, 54118, 54118, 46438, 55910, 49971, 49971, 49971, 49971, 21301, 21301, 21301, 13141, 13141, 42325,
  13110, 13110, 13110, 13142, 13142, 13654, 13158, 13158, 13670, 13926, 54835, 54835, 54835, 55859, 46645, 46645,
  55605, 54165, 59733, 59733, 54070, 54070, 54070, 45910, 45910, 47446, 45926, 45926, 46438, 47718, 49971, 49971,
  49971, 49971, 21301, 21301, 21301, 13141, 13141, 38229, 13110, 13110, 13110, 13142, 13142, 13654, 13158, 13158,
  13670, 13926, 54835, 54835, 54835, 55859, 46645, 46645, 55605, 54165, 59733, 59733, 54070, 54070, 54070, 45910,
  45910, 47446, 45926, 45926, 46438, 47718, 836403, 836403, 640307, 378163, 836403, 836403, 640307, 366131, 836403, 836403,
  640307, 366131, 836403, 836403, 641331, 379187, 824117, 824117, 639797, 235061, 824117, 824117, 639797, 235061, 824117, 824117,
  639797, 432437, 693077, 824149, 693077, 239189, 693077, 824149, 693077, 239957, 697685, 632149, 632149, 239957, 799542, 799542,
  611126, 365366, 799542, 799542, 611126, 365366, 799542, 799542, 611126, 365366, 668502, 602966, 602966, 234326, 668502, 602966,
  602966, 234326, 693590, 628054, 628054, 238934, 799590, 602982, 602982, 234342, 799590, 602982, 602982, 234342, 669030, 603494,
  603494, 234854, 693862, 628326, 628326, 236134, 54835, 54835, 54835, 55859, 46645, 46645, 55605, 54165, 59733, 59733,
  54070, 54070, 54070, 45910, 45910, 47446, 45926, 45926, 46438, 47718, 54579, 46643, 46643, 47667, 46645, 46645,
  47413, 45973, 59733, 59733, 45878, 45878, 45878, 45910, 45910, 47446, 45926, 45926, 46438, 47718, 808499, 808499
]
def wit2AExtra_32 : List Nat := [
  808499, 837939, 800309, 800309, 813365, 239189, 682325, 682325, 807734, 807734, 807734, 799574, 799574, 238934, 611174, 611174,
  603494, 612966, 836403, 836403, 836403, 836403, 828213, 828213, 828213, 697173, 697173, 697685, 799542, 799542, 799542, 602966,
  602966, 693590, 602982, 602982, 603494, 628326, 836403, 836403, 836403, 836403, 824117, 824117, 824117, 693077, 693077, 632149,
  799542, 799542, 799542, 602966, 602966, 628054, 602982, 602982, 603494, 628326, 807731, 807731, 807731, 799541, 209750, 877875,
  877875, 877875, 878899, 895283, 877365, 877365, 877365, 893749, 746325, 746325, 955221, 932181, 763221, 771413, 873270, 873270,
  873270, 889654, 865110, 865110, 865110, 734550, 734550, 759126, 865126, 865126, 865126, 734566, 734566, 759142, 866918, 759398,
  759398, 771686, 877363, 877363, 877363, 877363, 893747, 746293, 746293, 746293, 955189, 746325, 746325, 955221, 932181, 763221,
  771413, 865078, 865078, 865078, 865078, 734038, 734038, 734038, 734550, 734550, 759126, 865126, 865126, 865126, 734566, 734566,
  759142, 866918, 759398, 759398, 771686, 13390643, 13390643, 13390643, 13382453, 12792662, 50743, 50743, 51767, 42583, 27223, 27735,
  50023, 50023, 42343, 38503, 38455, 38455, 51511, 38487, 39255, 39255, 37735, 37735, 38247, 38503, 49975, 49975,
  49975, 37719, 37719, 38231, 13159, 13159, 13671, 13927, 38455, 38455, 51511, 38487, 39255, 39255, 37735, 37735,
  38247, 38503, 38455, 38455, 51511, 38487, 39255, 39255, 37735, 37735, 38247, 38503, 38455, 38455, 51511, 38487,
  39255, 39255, 37735, 37735, 38247, 38503, 38455, 38455, 51511, 38487, 39255, 39255, 37735, 37735, 38247, 38503,
  811831, 811831, 811831, 828215, 615255, 615255, 824151, 801111, 693591, 693591, 799591, 799591, 799591, 603495, 603495, 234855,
  603751, 603751, 235111, 632423, 615223, 615223, 615223, 824119, 615255, 615255, 693079, 670039, 693591, 693591, 602983, 602983,
  602983, 603495, 603495, 234855, 603751, 603751, 235111, 632423, 615351, 616823, 828279, 616823, 632183, 640375, 801399, 628343
]
def wit2AExtra_33 : List Nat := [
  628343, 632439, 38455, 38455, 51511, 38487, 39255, 39255, 37735, 37735, 38247, 38503, 38455, 38455, 51511, 38487,
  39255, 39255, 37735, 37735, 38247, 38503, 38455, 38455, 51511, 38487, 39255, 39255, 37735, 37735, 38247, 38503,
  615223, 615223, 615223, 824119, 615255, 615255, 693079, 670039, 693591, 693591, 602983, 602983, 602983, 603495, 603495, 234855,
  603751, 603751, 235111, 632423, 1343, 1343, 1375, 1391, 831, 831, 863, 879, 831, 831, 863, 879,
  831, 831, 863, 879, 831, 831, 863, 879, 831, 831, 863, 879, 831, 831, 863, 879,
  831, 831, 863, 879, 21311, 21311, 21311, 13151, 13151, 13663, 13167, 13167, 13679, 13935, 13119, 13119,
  13119, 13151, 13151, 13663, 13167, 13167, 13679, 13935, 13119, 13119, 13119, 13151, 13151, 13663, 13167, 13167,
  13679, 13935, 340799, 340799, 209759, 873279, 873279, 873279, 889663, 865119, 865119, 865119, 472415, 472415, 742751, 471919,
  471919, 471919, 472431, 472431, 742767, 472687, 472687, 743023, 747119, 865087, 865087, 865087, 865087, 471903, 471903, 471903,
  472415, 472415, 742751, 471919, 471919, 471919, 472431, 472431, 742767, 472687, 472687, 743023, 747119, 12923711, 12923711, 12792671,
  13183, 13183, 13695, 13951, 799615, 799615, 799615, 341375, 341375, 218495, 210559, 210559, 218751, 222847, 603007, 603007,
  603007, 210303, 210303, 218495, 210559, 210559, 218751, 222847, 800639, 800639, 612223, 223103, 603007, 603007, 603007, 210303,
  210303, 218495, 210559, 210559, 218751, 222847
]
def wit2AExtraList : List Nat := wit2AExtra_0 ++ wit2AExtra_1 ++ wit2AExtra_2 ++ wit2AExtra_3 ++ wit2AExtra_4 ++ wit2AExtra_5 ++ wit2AExtra_6 ++ wit2AExtra_7 ++ wit2AExtra_8 ++ wit2AExtra_9 ++ wit2AExtra_10 ++ wit2AExtra_11 ++ wit2AExtra_12 ++ wit2AExtra_13 ++ wit2AExtra_14 ++ wit2AExtra_15 ++ wit2AExtra_16 ++ wit2AExtra_17 ++ wit2AExtra_18 ++ wit2AExtra_19 ++ wit2AExtra_20 ++ wit2AExtra_21 ++ wit2AExtra_22 ++ wit2AExtra_23 ++ wit2AExtra_24 ++ wit2AExtra_25 ++ wit2AExtra_26 ++ wit2AExtra_27 ++ wit2AExtra_28 ++ wit2AExtra_29 ++ wit2AExtra_30 ++ wit2AExtra_31 ++ wit2AExtra_32 ++ wit2AExtra_33
def walk2AExtraOk (ws : List Nat) : Bool := match walk2AExtra ws with | some [] => true | _ => false
set_option maxHeartbeats 1600000 in
theorem walk2AExtra_ok : walk2AExtraOk wit2AExtraList = true := by decide +kernel

end E19H3Case2AExtra
end

section
/- Reusable Phase-2 soundness bridge for Case 2A (`vertsOk2`, `hall2A`, `isSpec`, `phase2_close_case2A`). -/

open Finset
open scoped Classical
open E19H3Bal6Engine E19H3Proof E19H3Case2ATables E19H3Case2A E19H3Case2AExtra

namespace E19H3Case2ABridge

lemma walkFromP_sound (lo cnt : ℕ)
    (f : ℕ → List (ℕ × List ℕ) → Option (List (ℕ × List ℕ)))
    (ws rem : List (ℕ × List ℕ))
    (h : walkFromP lo cnt f ws = some rem) (x : ℕ) (hlo : lo ≤ x) (hhi : x < lo + cnt) :
    ∃ ws₁ ws₂, f x ws₁ = some ws₂ := by
  induction cnt generalizing lo ws with
  | zero => omega
  | succ c ih =>
    unfold walkFromP at h
    cases hf : f lo ws with
    | none => rw [hf] at h; cases h
    | some ws' =>
      rw [hf] at h
      by_cases hx : lo = x
      · subst hx; exact ⟨ws, ws', hf⟩
      · exact ih (lo + 1) ws' h (by omega) (by omega)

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

/-- Clean `k = 7` iso-precover wrapper avoiding `Fintype` mismatch on `↑(L.filter ...)`. -/
lemma close_of_k7_iso_L3 (L L3 : Finset (Finset (Fin 13)))
    (hL3_eq : L3 = L.filter fun b => 3 ≤ b.card)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (b₁ t_iso : Finset (Fin 13)) (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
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
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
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

/-- Clean `k = 6` star-precover wrapper avoiding `Fintype` mismatch on `↑(L.filter ...)`. -/
lemma close_of_k6_star_L3 (L L3 : Finset (Finset (Fin 13)))
    (hL3_eq : L3 = L.filter fun b => 3 ≤ b.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (b₁ : Finset (Fin 13)) (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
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
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (c6 : ↑L3 → Fin 6)
    (hc6 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c6 A ≠ c6 B)
    (N0 : Fin 6 → Finset (Finset (Fin 13)))
    (hN0_match : ∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hN0_disjS : ∀ c, ∀ e ∈ N0 c, Disjoint e ((Finset.univ.filter fun A : ↑L3 => c6 A = c).biUnion (·.1)))
    (s_out : Fin 13)
    (hP7 : ∀ v : Fin 13, ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤ 7)
    (hP6 : ∀ v : Fin 13, v ∉ insert s_out b₁ →
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤ 6) : False := by
  subst hL3_eq
  refine close_of_k6_star_precover L hlin b₁ hb₁L hb₁4 hMcore c6 hc6 N0 hN0_match ?_ s_out hP7 hP6
  intro A e he
  refine (hN0_disjS (c6 A) e he).symm.mono_left fun x hx => Finset.mem_biUnion.mpr ⟨A, ?_, hx⟩
  simp

set_option maxHeartbeats 400000 in
/-- Soundness of `hall2A`: produces a `Fin 4` color assignment for `L1` respecting `S` and `cap`. -/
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
  -- Extract tot >= kl1 from hall2A:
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
  -- Apply hall1_matching via hall1_4_of_bounds_ex:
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
    -- Pair bound for {x,y} != {2,3}: every v in S x ∩ S y ∩ L1 is disjoint from S z for z != x,y (since d3<=2 in Fin 4)!
    have hpair_other : ∀ x y : Fin 4, x.1 < y.1 → ¬ (x.1 = 2 ∧ y.1 = 3) →
        (L1.filter fun v => v ∈ S x ∧ v ∈ S y).card ≤ kl1 - 4 := by
      intro x y hxy hne23
      -- Pick z ∈ {2, 3} \ {x, y}!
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

/-- Special 12-line min-pair handler for `isSpec` (`kl1 = 6, s_2 ≤ 3, s_3 ≤ 4`, `v*` only heavy vertex in `Fin 4`). -/
lemma isSpec_fin4_assign (L1 : Finset (Fin 13)) (S : Fin 4 → Finset (Fin 13))
    (hL1_card : L1.card = 6)
    (hS_mono : Monotone fun t : Fin 4 => (L1.filter fun v => v ∈ S t).card)
    (hs2 : (L1.filter fun v => v ∈ S 2).card ≤ 3)
    (hs3 : (L1.filter fun v => v ∈ S 3).card ≤ 4)
    (hS_d2 : ∀ v ∈ L1, (Finset.univ.filter fun t : Fin 4 => v ∈ S t).card ≤ 2) :
    ∃ (a b : Fin 4) (f : Fin 13 → Fin 4), a.1 < b.1 ∧
      (∀ v ∈ L1, v ∉ S (f v)) ∧
      (∀ t : Fin 4, (L1.filter fun v => f v = t).card ≤ if t = a ∨ t = b then 1 else 2) := by
  -- Pigeonhole on the 6 pairs in Fin 4: sum of pair counts <= |L1| = 6, so some pair {c, d} has count <= 1 <= 2!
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
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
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
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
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
  -- Count occurrences in Fin 6:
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
  -- Define margin function matching exact staircase bounds:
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
        -- Split future columns into {t' < 4 : t < t'} and {4, 5}:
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
open E19H3Bal6Engine E19H3Proof E19H3SmallTables E19H3SmallCases
open E19H3Case2ATables E19H3Case2A E19H3Case2AExtra E19H3Case2ABridge
namespace E19H3Case2AMain
private lemma walkNh5_eq_some_nil {ws : List (Nat × List Nat)} (h : walkNh5Ok ws = true) : walkNh5 ws = some [] := by
  unfold walkNh5Ok at h
  cases hw : walkNh5 ws with
  | none => rw [hw] at h; cases h
  | some rem => cases rem with | nil => rfl | cons _ _ => rw [hw] at h; cases h
/-- Helper: extract `(pid, xs)` check from `walkNh5_ok`. -/
lemma walkNh5_lookup (sm hd0 b0 b1 b2 b3 m4 m5 sc : ℕ)
    (hsm : sm < 3) (hhd0 : hd0 < if sm = 2 then 1 else 2)
    (hmono : b0 ≤ b1 ∧ b1 ≤ b2 ∧ b2 ≤ b3)
    (hsum : b0 + b1 + b2 + b3 + m4 + m5 = 5 - hd0)
    (hm4 : m4 ≤ 2) (hm5 : m5 ≤ 2) (hnot22 : ¬ (m4 = 2 ∧ m5 = 2))
    (hsc : if sm = 1 then sc < 6 else sc = 6)
    (hnotEx : ¬ (sm = 1 ∧ hd0 = 0 ∧ b3 = 5 ∧ sc = 3)) :
    ∃ pid xs, checkNh5 sm hd0 b0 b1 b2 b3 m4 m5 sc pid xs = true := by
  have hok := walkNh5_eq_some_nil walkNh5_ok
  generalize witNh5List = ws0 at hok
  unfold walkNh5 at hok
  obtain ⟨_, _, h1⟩ := walkFromP_sound 0 3 _ _ _ hok sm (Nat.zero_le _) hsm
  have hh0 : (if Nat.beq sm 2 then 1 else 2) = if sm = 2 then 1 else 2 := by simp [Nat.beq_eq]
  have hs0 : (if Nat.beq sm 1 then 6 else 1) = if sm = 1 then 6 else 1 := by simp [Nat.beq_eq]
  rw [hh0, hs0] at h1
  obtain ⟨_, _, h2⟩ := walkFromP_sound 0 _ _ _ _ h1 hd0 (Nat.zero_le _) (by omega)
  obtain ⟨_, _, h3⟩ := walkFromP_sound 0 (5 - hd0 + 1) _ _ _ h2 b0 (Nat.zero_le _) (by omega)
  have hble1 : Nat.ble (b0 + b0) (5 - hd0) = true := Nat.ble_eq.mpr (by omega)
  rw [hble1] at h3; simp only [↓reduceIte] at h3
  obtain ⟨_, _, h4⟩ := walkFromP_sound b0 (5 - hd0 - b0 - b0 + 1) _ _ _ h3 b1 hmono.1 (by omega)
  have hble2 : Nat.ble (b0 + b1 + b1) (5 - hd0) = true := Nat.ble_eq.mpr (by omega)
  rw [hble2] at h4; simp only [↓reduceIte] at h4
  obtain ⟨_, _, h5⟩ := walkFromP_sound b1 (5 - hd0 - b0 - b1 - b1 + 1) _ _ _ h4 b2 hmono.2.1 (by omega)
  have hble3 : Nat.ble (b0 + b1 + b2 + b2) (5 - hd0) = true := Nat.ble_eq.mpr (by omega)
  rw [hble3] at h5; simp only [↓reduceIte] at h5
  obtain ⟨_, _, h6⟩ := walkFromP_sound b2 (5 - hd0 - b0 - b1 - b2 - b2 + 1) _ _ _ h5 b3 hmono.2.2 (by omega)
  have hkm : 5 - hd0 - (b0 + b1 + b2 + b3) = m4 + m5 := by omega
  have hkm3 : Nat.ble (5 - hd0 - (b0 + b1 + b2 + b3)) 3 = true := Nat.ble_eq.mpr (by omega)
  rw [hkm3] at h6
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hkm] at h6
  obtain ⟨_, _, h7⟩ := walkFromP_sound 0 (min 2 (m4 + m5) + 1) _ _ _ h6 m4 (Nat.zero_le _) (by omega)
  have hm5eq : m4 + m5 - m4 = m5 := by omega
  rw [hm5eq] at h7
  have hguard : (!(Nat.ble m5 2) || (Nat.beq m4 2 && Nat.beq m5 2)) = false := by
    have h1' : Nat.ble m5 2 = true := Nat.ble_eq.mpr hm5
    have h2' : (Nat.beq m4 2 && Nat.beq m5 2) = false := by
      cases hq : (Nat.beq m4 2 && Nat.beq m5 2); rfl
      simp only [Bool.and_eq_true, Nat.beq_eq] at hq; exact absurd hq hnot22
    rw [h1', h2']; rfl
  rw [hguard] at h7; simp only [Bool.false_eq_true, ↓reduceIte] at h7
  have hsc_step : ∃ ws1 ws2,
      (if Nat.beq sm 1 && Nat.beq hd0 0 && Nat.beq b3 5 && Nat.beq sc 3 then some ws1
       else match ws1 with
         | [] => none
         | (pid, xs) :: rest => if checkNh5 sm hd0 b0 b1 b2 b3 m4 m5 sc pid xs then some rest else none) = some ws2 := by
    by_cases h1s : sm = 1
    · rw [if_pos h1s] at h7 hsc
      obtain ⟨ws1, ws2, h8⟩ := walkFromP_sound 0 6 _ _ _ h7 sc (Nat.zero_le _) (by omega)
      rw [if_pos (Nat.beq_eq.mpr h1s)] at h8
      exact ⟨ws1, ws2, h8⟩
    · rw [if_neg h1s] at h7 hsc
      obtain ⟨ws1, ws2, h8⟩ := walkFromP_sound 0 1 _ _ _ h7 0 (Nat.zero_le _) (by omega)
      have hf : Nat.beq sm 1 = false := by cases hq : Nat.beq sm 1; rfl; exact absurd (Nat.beq_eq.mp hq) h1s
      have hinner : (if Nat.beq sm 1 = true then 0 else 6) = 6 := by rw [hf]; decide
      rw [hinner] at h8
      rw [hsc]; exact ⟨ws1, ws2, h8⟩
  obtain ⟨ws1, ws2, h8⟩ := hsc_step
  have hne_ex : (Nat.beq sm 1 && Nat.beq hd0 0 && Nat.beq b3 5 && Nat.beq sc 3) = false := by
    cases hq : (Nat.beq sm 1 && Nat.beq hd0 0 && Nat.beq b3 5 && Nat.beq sc 3); rfl
    simp only [Bool.and_eq_true, Nat.beq_eq] at hq
    exact absurd ⟨hq.1.1.1, hq.1.1.2, hq.1.2, hq.2⟩ hnotEx
  rw [hne_ex] at h8; simp only [Bool.false_eq_true, ↓reduceIte] at h8
  cases ws1 with
  | nil => cases h8
  | cons p rest =>
    rcases p with ⟨pid, xs⟩
    dsimp only at h8
    cases hc : checkNh5 sm hd0 b0 b1 b2 b3 m4 m5 sc pid xs
    · rw [hc] at h8; simp at h8
    · exact ⟨pid, xs, hc⟩
end E19H3Case2AMain
end

section
/- Specs for `phase1MainZ`/`phase1Extra` and complete proof of Case 2A `nh = 5` (`close_H3_case2A_nh5`). -/

open Finset
open scoped Classical
open E19H3Bal6Engine E19H3Proof E19H3SmallTables E19H3SmallCases
open E19H3Case2ATables E19H3Case2A E19H3Case2AExtra E19H3Case2ABridge E19H3Case2AMain

namespace E19H3Case2ANh5
private def scBit (sc : ℕ) : ℕ :=
  match sc with | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16 | _ => 32

private def nh5Col (pid t : ℕ) : ℕ :=
  match pid with
  | 0 => t
  | 1 => match t with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 5 | _ => 3
  | 2 => match t with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 5 | 4 => 4 | _ => 3
  | _ => match t with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 5 | _ => 4

private lemma nh5Col_lt (pid : ℕ) (t : Fin 6) : nh5Col pid t.1 < 6 := by
  rcases pid with _ | _ | _ | pid <;> fin_cases t <;> simp [nh5Col]

private lemma nh5Col_inj (pid : ℕ) (a b : Fin 6) (h : nh5Col pid a.1 = nh5Col pid b.1) : a = b := by
  rcases pid with _ | _ | _ | pid <;> fin_cases a <;> fin_cases b <;> simp [nh5Col] at h ⊢

lemma bitOn_remapNh5 (pid m : ℕ) (t : Fin 6) :
    bitOn (remapNh5 pid m) t.1 = bitOn m (nh5Col pid t.1) := by
  have h1 : ∀ a b c d e f : Bool,
      (if a then 1 else 0) + (if b then 2 else 0) + (if c then 4 else 0) +
      (if d then 8 else 0) + (if e then 16 else 0) + (if f then 32 else 0) < 64 := by
    intro a b c d e f; cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide
  rcases pid with _ | _ | _ | pid
  · rfl
  · unfold remapNh5 nh5Col; fin_cases t <;> simp only [bOn_eq_bitOn] <;>
      cases bitOn m 0 <;> cases bitOn m 1 <;> cases bitOn m 2 <;>
      cases bitOn m 3 <;> cases bitOn m 4 <;> cases bitOn m 5 <;> decide
  · unfold remapNh5 nh5Col; fin_cases t <;> simp only [bOn_eq_bitOn] <;>
      cases bitOn m 0 <;> cases bitOn m 1 <;> cases bitOn m 2 <;>
      cases bitOn m 3 <;> cases bitOn m 4 <;> cases bitOn m 5 <;> decide
  · unfold remapNh5 nh5Col; fin_cases t <;> simp only [bOn_eq_bitOn] <;>
      cases bitOn m 0 <;> cases bitOn m 1 <;> cases bitOn m 2 <;>
      cases bitOn m 3 <;> cases bitOn m 4 <;> cases bitOn m 5 <;> decide

set_option maxHeartbeats 800000 in
/-- Close the `nh = 5` subcase of Case 2A (`d2_out = ∅`) via `walkNh5_ok` (364 configs) and
the 1 exceptional `k = 6` recolor (`nh5_exceptional_ok`). -/
theorem close_H3_case2A_nh5 (L L3 T : Finset (Finset (Fin 13)))
    (hL3_eq : L3 = L.filter fun b => 3 ≤ b.card)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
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
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (hW12 : 12 ≤ (L3.biUnion id).card)
    (b₁ : Finset (Fin 13)) (hb₁L : b₁ ∈ L) (hb₁L3 : b₁ ∈ L3) (hb₁4 : b₁.card = 4)
    (hT_eq : T = L3.erase b₁) (hT3 : ∀ A ∈ T, A.card = 3)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (hd4 : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 4)
    (c3 : ↑T → Fin 6)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hsz : ∀ c : Fin 6, (Finset.univ.filter fun A : ↑T => c3 A = c).card = if c.val < 4 then 2 else 1)
    (t₄ t₅ : ↑T) (ht4c : c3 t₄ = 4) (ht5c : c3 t₅ = 5)
    (s_iso : Fin 13) (sm : ℕ) (hsm_lt : sm < 3)
    (hb1_only_s : ∀ v ∈ b₁, (L3.filter fun b => v ∈ b).card ≤ 2 → v = s_iso)
    (hsm_spec : (sm = 0 → ∀ v ∈ b₁, 3 ≤ (L3.filter fun b => v ∈ b).card) ∧
      (sm = 1 → s_iso ∈ b₁ ∧ (L3.filter fun b => s_iso ∈ b).card = 2) ∧
      (sm = 2 → s_iso ∈ b₁ ∧ (L3.filter fun b => s_iso ∈ b).card = 1))
    (hnh5 : ((Finset.univ \ b₁).filter fun v => (L3.filter fun b => v ∈ b).card ≤ 1).card = 5)
    (hd2_empty : ((Finset.univ \ b₁).filter fun v => (L3.filter fun b => v ∈ b).card = 2) = ∅)
    (hm4_le : ((t₄.1 \ b₁).filter fun v => (L3.filter fun b => v ∈ b).card = 1).card ≤ 2)
    (hm5_le : ((t₅.1 \ b₁).filter fun v => (L3.filter fun b => v ∈ b).card = 1).card ≤ 2)
    (hnot22 : ¬ (((t₄.1 \ b₁).filter fun v => (L3.filter fun b => v ∈ b).card = 1).card = 2 ∧
      ((t₅.1 \ b₁).filter fun v => (L3.filter fun b => v ∈ b).card = 1).card = 2))
    (hsm2_hd0 : sm = 2 → (Finset.univ.filter fun v : Fin 13 => (L3.filter fun b => v ∈ b).card = 0).card = 0) :
    False := by
  let d3 : Fin 13 → ℕ := fun v => (L3.filter fun b => v ∈ b).card
  have hT_sub : T ⊆ L3 := hT_eq ▸ erase_subset b₁ L3
  have hne_b1 : ∀ A : ↑T, A.1 ≠ b₁ := fun A => (mem_erase.mp (by rw [← hT_eq]; exact A.2)).1
  have hmemT : ∀ {A : ↑L3}, A.1 ≠ b₁ → A.1 ∈ T := fun {A} h => hT_eq.symm ▸ mem_erase.mpr ⟨h, A.2⟩
  have hd0_le1 : (Finset.univ.filter fun v : Fin 13 => d3 v = 0).card ≤ 1 := by
    have hdisj : Disjoint (Finset.univ.filter fun v : Fin 13 => d3 v = 0) (L3.biUnion id) :=
      disjoint_left.mpr fun v h0 hU => by
        obtain ⟨b, hbL3, hvb⟩ := mem_biUnion.mp hU
        have hpos : 0 < d3 v := card_pos.mpr ⟨b, mem_filter.mpr ⟨hbL3, hvb⟩⟩
        have := (mem_filter.mp h0).2; omega
    have hle := card_le_card (subset_univ ((Finset.univ.filter fun v : Fin 13 => d3 v = 0) ∪ L3.biUnion id))
    rw [card_union_of_disjoint hdisj, card_univ, Fintype.card_fin] at hle; omega
  -- Sort Fin 4 colors by count of d1_out vertices in each color class:
  let Sraw : Fin 4 → Finset (Fin 13) := fun c => (Finset.univ.filter fun A : ↑T => c3 A = ⟨c.1, by omega⟩).biUnion (·.1)
  let H1 : Finset (Fin 13) := (Finset.univ \ b₁).filter fun v => d3 v = 1
  obtain ⟨σ, hσ_mono⟩ := exists_monotone_perm 4 (fun c : Fin 4 => (H1.filter fun v => v ∈ Sraw c).card)
  -- Build 7-coloring c7 of L3 (colors 0..3 permuted by σ, 4=t4, 5=t5, 6=b1):
  let c7 : ↑L3 → Fin 7 := fun A =>
    if hAb : A.1 = b₁ then 6
    else
      let col := c3 ⟨A.1, hmemT hAb⟩
      if hlt : col.1 < 4 then ⟨(σ.symm ⟨col.1, hlt⟩).1, by omega⟩
      else ⟨col.1, by omega⟩
  have hc7_proper : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c7 A ≠ c7 B := by
    intro A B hAB hinter heq
    by_cases hA : A.1 = b₁ <;> by_cases hB : B.1 = b₁
    · exact hAB (Subtype.ext (hA.trans hB.symm))
    · simp only [c7, dif_pos hA, dif_neg hB] at heq
      split_ifs at heq with hlt
      · have := congrArg (Fin.val : Fin 7 → ℕ) heq; dsimp at this; omega
      · have := congrArg (Fin.val : Fin 7 → ℕ) heq; dsimp at this; have := (c3 ⟨B.1, hmemT hB⟩).2; omega
    · simp only [c7, dif_neg hA, dif_pos hB] at heq
      split_ifs at heq with hlt
      · have := congrArg (Fin.val : Fin 7 → ℕ) heq; dsimp at this; omega
      · have := congrArg (Fin.val : Fin 7 → ℕ) heq; dsimp at this; have := (c3 ⟨A.1, hmemT hA⟩).2; omega
    · have hne3 : c3 ⟨A.1, hmemT hA⟩ ≠ c3 ⟨B.1, hmemT hB⟩ :=
        hc3 ⟨A.1, hmemT hA⟩ ⟨B.1, hmemT hB⟩ (fun h => hAB (Subtype.ext (congrArg (Subtype.val : ↑T → Finset (Fin 13)) h))) hinter
      simp only [c7, dif_neg hA, dif_neg hB] at heq
      by_cases ha4 : (c3 ⟨A.1, hmemT hA⟩).1 < 4 <;> by_cases hb4 : (c3 ⟨B.1, hmemT hB⟩).1 < 4
      · simp only [dif_pos ha4, dif_pos hb4] at heq
        have hσ : σ.symm ⟨(c3 ⟨A.1, hmemT hA⟩).1, ha4⟩ = σ.symm ⟨(c3 ⟨B.1, hmemT hB⟩).1, hb4⟩ :=
          Fin.ext (congrArg (Fin.val : Fin 7 → ℕ) heq)
        exact hne3 (Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) (σ.symm.injective hσ)))
      · simp only [dif_pos ha4, dif_neg hb4] at heq
        have := congrArg (Fin.val : Fin 7 → ℕ) heq; dsimp at this; omega
      · simp only [dif_neg ha4, dif_pos hb4] at heq
        have := congrArg (Fin.val : Fin 7 → ℕ) heq; dsimp at this; omega
      · simp only [dif_neg ha4, dif_neg hb4] at heq
        exact hne3 (Fin.ext (congrArg (Fin.val : Fin 7 → ℕ) heq))
  let S7 : Fin 7 → Finset (Fin 13) := fun c => (Finset.univ.filter fun A : ↑L3 => c7 A = c).biUnion (·.1)
  let S6 : Fin 6 → Finset (Fin 13) := fun c => S7 ⟨c.1, by omega⟩
  have hS_eq4 : ∀ c : Fin 4, S6 ⟨c.1, by omega⟩ = Sraw (σ c) := fun c => by
    ext v; simp only [S6, S7, Sraw, mem_biUnion, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨A, hcA, hvA⟩
      by_cases hAb : A.1 = b₁
      · simp only [c7, dif_pos hAb] at hcA; have := congrArg (Fin.val : Fin 7 → ℕ) hcA; dsimp at this; omega
      · simp only [c7, dif_neg hAb] at hcA
        by_cases hlt : (c3 ⟨A.1, hmemT hAb⟩).1 < 4
        · simp only [dif_pos hlt] at hcA
          have hσ : σ.symm ⟨(c3 ⟨A.1, hmemT hAb⟩).1, hlt⟩ = c := Fin.ext (congrArg (Fin.val : Fin 7 → ℕ) hcA)
          refine ⟨⟨A.1, hmemT hAb⟩, Fin.ext ?_, hvA⟩
          have := Equiv.symm_apply_eq σ |>.mp hσ; exact congrArg (Fin.val : Fin 4 → ℕ) this
        · simp only [dif_neg hlt] at hcA; have := congrArg (Fin.val : Fin 7 → ℕ) hcA; dsimp at this; omega
    · rintro ⟨A, hcA, hvA⟩
      let A' : ↑L3 := ⟨A.1, hT_sub A.2⟩
      refine ⟨A', ?_, hvA⟩
      have hAb : A'.1 ≠ b₁ := hne_b1 A
      simp only [c7, dif_neg hAb]
      have hce : c3 ⟨A'.1, hmemT hAb⟩ = ⟨(σ c).1, by omega⟩ := by convert hcA
      have hlt : (c3 ⟨A'.1, hmemT hAb⟩).1 < 4 := by rw [hce]; exact (σ c).2
      simp only [dif_pos hlt]
      apply Fin.ext; dsimp
      have : (⟨(c3 ⟨A'.1, hmemT hAb⟩).1, hlt⟩ : Fin 4) = σ c :=
        Fin.ext (congrArg (Fin.val : Fin 6 → ℕ) hce)
      rw [this, Equiv.symm_apply_apply]
  have ht4_uniq : ∀ A : ↑T, c3 A = 4 → A = t₄ := fun A hA => by
    have h1 : (Finset.univ.filter fun B : ↑T => c3 B = 4).card = 1 := by simpa using hsz 4
    obtain ⟨u, hu⟩ := card_eq_one.mp h1
    have h1m : t₄ ∈ ({u} : Finset ↑T) := hu ▸ mem_filter.mpr ⟨mem_univ _, ht4c⟩
    have h2m : A ∈ ({u} : Finset ↑T) := hu ▸ mem_filter.mpr ⟨mem_univ _, hA⟩
    rw [mem_singleton.mp h2m, mem_singleton.mp h1m]
  have ht5_uniq : ∀ A : ↑T, c3 A = 5 → A = t₅ := fun A hA => by
    have h1 : (Finset.univ.filter fun B : ↑T => c3 B = 5).card = 1 := by simpa using hsz 5
    obtain ⟨u, hu⟩ := card_eq_one.mp h1
    have h1m : t₅ ∈ ({u} : Finset ↑T) := hu ▸ mem_filter.mpr ⟨mem_univ _, ht5c⟩
    have h2m : A ∈ ({u} : Finset ↑T) := hu ▸ mem_filter.mpr ⟨mem_univ _, hA⟩
    rw [mem_singleton.mp h2m, mem_singleton.mp h1m]
  have hS_4 : S6 4 = t₄.1 := by
    ext v; simp only [S6, S7, mem_biUnion, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨A, hcA, hvA⟩
      by_cases hAb : A.1 = b₁
      · simp only [c7, dif_pos hAb] at hcA; have := congrArg (Fin.val : Fin 7 → ℕ) hcA; dsimp at this; omega
      · simp only [c7, dif_neg hAb] at hcA
        by_cases hlt : (c3 ⟨A.1, hmemT hAb⟩).1 < 4
        · simp only [dif_pos hlt] at hcA; have := congrArg (Fin.val : Fin 7 → ℕ) hcA; dsimp at this; omega
        · simp only [dif_neg hlt] at hcA
          have h4 : c3 ⟨A.1, hmemT hAb⟩ = 4 := Fin.ext (congrArg (Fin.val : Fin 7 → ℕ) hcA)
          rwa [congrArg Subtype.val (ht4_uniq _ h4)] at hvA
    · intro hv; refine ⟨⟨t₄.1, hT_sub t₄.2⟩, ?_, hv⟩
      have hne := hne_b1 t₄
      simp only [c7, dif_neg hne]
      have h4 : c3 ⟨t₄.1, hmemT (A := ⟨t₄.1, hT_sub t₄.2⟩) hne⟩ = 4 := by convert ht4c
      simp only [h4]; rw [dif_neg (by decide : ¬ (4 : Fin 6).1 < 4)]
  have hS_5 : S6 5 = t₅.1 := by
    ext v; simp only [S6, S7, mem_biUnion, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨A, hcA, hvA⟩
      by_cases hAb : A.1 = b₁
      · simp only [c7, dif_pos hAb] at hcA; have := congrArg (Fin.val : Fin 7 → ℕ) hcA; dsimp at this; omega
      · simp only [c7, dif_neg hAb] at hcA
        by_cases hlt : (c3 ⟨A.1, hmemT hAb⟩).1 < 4
        · simp only [dif_pos hlt] at hcA; have := congrArg (Fin.val : Fin 7 → ℕ) hcA; dsimp at this; omega
        · simp only [dif_neg hlt] at hcA
          have h5 : c3 ⟨A.1, hmemT hAb⟩ = 5 := Fin.ext (congrArg (Fin.val : Fin 7 → ℕ) hcA)
          rwa [congrArg Subtype.val (ht5_uniq _ h5)] at hvA
    · intro hv; refine ⟨⟨t₅.1, hT_sub t₅.2⟩, ?_, hv⟩
      have hne := hne_b1 t₅
      simp only [c7, dif_neg hne]
      have h5 : c3 ⟨t₅.1, hmemT (A := ⟨t₅.1, hT_sub t₅.2⟩) hne⟩ = 5 := by convert ht5c
      simp only [h5]; rw [dif_neg (by decide : ¬ (5 : Fin 6).1 < 4)]
  have hS6_sz : ∀ c : Fin 6, (S6 c).card ≤ if c.1 < 4 then 6 else 3 := by
    intro c
    by_cases hc4 : c.1 < 4
    · rw [if_pos hc4, show c = ⟨(⟨c.1, hc4⟩ : Fin 4).1, by omega⟩ from rfl, hS_eq4 ⟨c.1, hc4⟩]
      have hcard2 : (Finset.univ.filter fun A : ↑T => c3 A = ⟨(σ ⟨c.1, hc4⟩).1, by omega⟩).card = 2 := by
        simpa [(σ ⟨c.1, hc4⟩).2] using hsz ⟨(σ ⟨c.1, hc4⟩).1, by omega⟩
      calc (Sraw (σ ⟨c.1, hc4⟩)).card
          ≤ ∑ A ∈ Finset.univ.filter (fun A : ↑T => c3 A = ⟨(σ ⟨c.1, hc4⟩).1, by omega⟩), A.1.card := card_biUnion_le
        _ ≤ ∑ _A ∈ Finset.univ.filter (fun A : ↑T => c3 A = ⟨(σ ⟨c.1, hc4⟩).1, by omega⟩), 3 :=
            sum_le_sum fun A _ => (hT3 A.1 A.2).le
        _ = 6 := by rw [sum_const, hcard2]; decide
    · rw [if_neg hc4]
      have h45 : c = 4 ∨ c = 5 := by have := c.2; rcases show c.1 = 4 ∨ c.1 = 5 by omega with h | h <;> [left; right] <;> exact Fin.ext h
      rcases h45 with rfl | rfl
      · rw [hS_4]; exact le_of_eq (hT3 t₄.1 t₄.2)
      · rw [hS_5]; exact le_of_eq (hT3 t₅.1 t₅.2)
  have hc7_6 : ∀ A : ↑L3, c7 A = 6 → A.1 = b₁ := by
    intro A hc6; by_contra hAb; simp only [c7, dif_neg hAb] at hc6
    split_ifs at hc6 with hlt
    · have := congrArg (Fin.val : Fin 7 → ℕ) hc6; dsimp at this; omega
    · have := congrArg (Fin.val : Fin 7 → ℕ) hc6; dsimp at this; have := (c3 ⟨A.1, hmemT hAb⟩).2; omega
  -- Partition the 5 high-out vertices into H0 and C_0..C_5:
  let H0 : Finset (Fin 13) := (Finset.univ \ b₁).filter fun v => d3 v = 0
  let C : Fin 6 → Finset (Fin 13) := fun c => H1.filter fun v => v ∈ S6 c
  have hH0_eq : H0 = Finset.univ.filter fun v => d3 v = 0 := by
    ext v; simp only [H0, mem_filter, mem_sdiff, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h0 => ⟨fun hvb => by
      have : 1 ≤ d3 v := card_pos.mpr ⟨b₁, mem_filter.mpr ⟨hb₁L3, hvb⟩⟩; omega, h0⟩⟩
  have hH1_uniq : ∀ v ∈ H1, ∃! c : Fin 6, v ∈ S6 c := by
    intro v hv
    have hvnb : v ∉ b₁ := (mem_sdiff.mp (mem_filter.mp hv).1).2
    have hd1 : d3 v = 1 := (mem_filter.mp hv).2
    have hcols : (Finset.univ.filter fun c : Fin 7 => v ∈ S7 c).card = 1 := by
      rw [card_colors_eq_d3 L3 c7 hc7_proper v]; exact hd1
    obtain ⟨c, hc⟩ := card_eq_one.mp hcols
    have hc_ne6 : c ≠ 6 := by
      rintro rfl
      have h6m : (6 : Fin 7) ∈ Finset.univ.filter fun t : Fin 7 => v ∈ S7 t := by rw [hc]; exact mem_singleton_self _
      obtain ⟨A, hA6, hvA⟩ := mem_biUnion.mp (mem_filter.mp h6m).2
      exact hvnb (hc7_6 A (mem_filter.mp hA6).2 ▸ hvA)
    have hlt6 : c.1 < 6 := by have := c.2; have : c.1 ≠ 6 := fun h => hc_ne6 (Fin.ext h); omega
    refine ⟨⟨c.1, hlt6⟩, ?_, ?_⟩
    · have hm : c ∈ Finset.univ.filter fun t : Fin 7 => v ∈ S7 t := by rw [hc]; exact mem_singleton_self _
      exact (mem_filter.mp hm).2
    · intro c' hc'
      have hm : (⟨c'.1, by omega⟩ : Fin 7) ∈ ({c} : Finset (Fin 7)) := hc ▸ mem_filter.mpr ⟨mem_univ _, hc'⟩
      exact Fin.ext (congrArg (Fin.val : Fin 7 → ℕ) (mem_singleton.mp hm))
  have hC_disj : ∀ a b : Fin 6, a ≠ b → Disjoint (C a) (C b) := fun a b hab =>
    disjoint_left.mpr fun v ha hb => by
      obtain ⟨hv1, hva⟩ := mem_filter.mp ha
      obtain ⟨_, hvb⟩ := mem_filter.mp hb
      obtain ⟨c, _, huniq⟩ := hH1_uniq v hv1
      exact hab ((huniq a hva).trans (huniq b hvb).symm)
  have hH1_biU : H1 = Finset.univ.biUnion C := by
    ext v; simp only [C, mem_biUnion, mem_filter, mem_univ, true_and]
    constructor
    · intro hv; obtain ⟨c, hc, _⟩ := hH1_uniq v hv; exact ⟨c, hv, hc⟩
    · rintro ⟨_, hv, _⟩; exact hv
  have hH1_card : H1.card = ∑ c : Fin 6, (C c).card := by
    rw [hH1_biU, card_biUnion (fun a _ b _ hab => hC_disj a b hab)]
  have h5split : H0.card + H1.card = 5 := by
    have hd : Disjoint H0 H1 := disjoint_filter.mpr fun _ _ h0 h1 => by omega
    have hu : H0 ∪ H1 = (Finset.univ \ b₁).filter fun v => d3 v ≤ 1 := by
      ext v; simp only [H0, H1, mem_union, mem_filter]; constructor
      · rintro (⟨h, h0⟩ | ⟨h, h1⟩) <;> exact ⟨h, by omega⟩
      · rintro ⟨h, hle⟩; rcases show d3 v = 0 ∨ d3 v = 1 by omega with h0 | h1 <;> [left; right] <;> exact ⟨h, by assumption⟩
    rw [← card_union_of_disjoint hd, hu]; exact hnh5
  have hhd0_lt : H0.card < if sm = 2 then 1 else 2 := by
    split_ifs with h2
    · rw [hH0_eq]; have := hsm2_hd0 h2; dsimp only [d3] at *; omega
    · rw [hH0_eq]; omega
  have hb_mono : (C 0).card ≤ (C 1).card ∧ (C 1).card ≤ (C 2).card ∧ (C 2).card ≤ (C 3).card := by
    have hCeq : ∀ j : Fin 4, (C ⟨j.1, by omega⟩).card = (H1.filter fun v => v ∈ Sraw (σ j)).card := fun j => by
      simp only [C, hS_eq4 j]
    exact ⟨by change (C ⟨(0 : Fin 4).1, by omega⟩).card ≤ (C ⟨(1 : Fin 4).1, by omega⟩).card; rw [hCeq 0, hCeq 1]; exact hσ_mono 0 1 (by decide),
           by change (C ⟨(1 : Fin 4).1, by omega⟩).card ≤ (C ⟨(2 : Fin 4).1, by omega⟩).card; rw [hCeq 1, hCeq 2]; exact hσ_mono 1 2 (by decide),
           by change (C ⟨(2 : Fin 4).1, by omega⟩).card ≤ (C ⟨(3 : Fin 4).1, by omega⟩).card; rw [hCeq 2, hCeq 3]; exact hσ_mono 2 3 (by decide)⟩
  have hC4_eq : (C 4).card = ((t₄.1 \ b₁).filter fun v => d3 v = 1).card :=
    congrArg Finset.card (by
      ext v; simp only [C, H1, hS_4, mem_filter, mem_sdiff, mem_univ, true_and]
      exact ⟨fun ⟨⟨hnb, hd⟩, ht⟩ => ⟨⟨ht, hnb⟩, hd⟩, fun ⟨⟨ht, hnb⟩, hd⟩ => ⟨⟨hnb, hd⟩, ht⟩⟩)
  have hC5_eq : (C 5).card = ((t₅.1 \ b₁).filter fun v => d3 v = 1).card :=
    congrArg Finset.card (by
      ext v; simp only [C, H1, hS_5, mem_filter, mem_sdiff, mem_univ, true_and]
      exact ⟨fun ⟨⟨hnb, hd⟩, ht⟩ => ⟨⟨ht, hnb⟩, hd⟩, fun ⟨⟨ht, hnb⟩, hd⟩ => ⟨⟨hnb, hd⟩, ht⟩⟩)
  -- Find sc (color 0..5 containing s_iso when sm = 1, else 6):
  have hsc_ex : ∃ sc : ℕ, (if sm = 1 then sc < 6 ∧ (∀ c : Fin 6, s_iso ∈ S6 c ↔ c.1 = sc) else sc = 6) := by
    by_cases h1 : sm = 1
    · obtain ⟨hsb, hsd2⟩ := hsm_spec.2.1 h1
      have hcols : (Finset.univ.filter fun c : Fin 7 => s_iso ∈ S7 c).card = 2 := by
        rw [card_colors_eq_d3 L3 c7 hc7_proper s_iso]; exact hsd2
      have h6in : (6 : Fin 7) ∈ Finset.univ.filter fun c : Fin 7 => s_iso ∈ S7 c :=
        mem_filter.mpr ⟨mem_univ _, mem_biUnion.mpr ⟨⟨b₁, hb₁L3⟩, mem_filter.mpr ⟨mem_univ _, by simp [c7]⟩, hsb⟩⟩
      have her : ((Finset.univ.filter fun c : Fin 7 => s_iso ∈ S7 c).erase 6).card = 1 := by
        rw [card_erase_of_mem h6in, hcols]
      obtain ⟨c, hc⟩ := card_eq_one.mp her
      have hc_ne6 : c ≠ 6 := (mem_erase.mp (hc ▸ mem_singleton_self c)).1
      have hlt6 : c.1 < 6 := by have := c.2; have : c.1 ≠ 6 := fun h => hc_ne6 (Fin.ext h); omega
      refine ⟨c.1, ?_⟩
      rw [if_pos h1]; refine ⟨hlt6, fun c' => ?_⟩
      constructor
      · intro hc'
        have hm : (⟨c'.1, by omega⟩ : Fin 7) ∈ ({c} : Finset (Fin 7)) := by
          rw [← hc]; exact mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, mem_filter.mpr ⟨mem_univ _, hc'⟩⟩
        exact congrArg Fin.val (mem_singleton.mp hm)
      · intro heq
        have hce : (⟨c'.1, by omega⟩ : Fin 7) = c := Fin.ext heq
        have hm : c ∈ Finset.univ.filter fun t : Fin 7 => s_iso ∈ S7 t :=
          (mem_erase.mp (hc ▸ mem_singleton_self c)).2
        change s_iso ∈ S7 ⟨c'.1, by omega⟩
        rw [hce]; exact (mem_filter.mp hm).2
    · exact ⟨6, by rw [if_neg h1]⟩
  obtain ⟨sc, hsc_spec⟩ := hsc_ex
  -- Split exceptional config (sm = 1 ∧ H0.card = 0 ∧ (C 3).card = 5 ∧ sc = 3) vs 364 normal configs!
  by_cases hex : sm = 1 ∧ H0.card = 0 ∧ (C 3).card = 5 ∧ sc = 3
  · obtain ⟨hsm1, hH0_0, hC3_5, hsc3⟩ := hex
    obtain ⟨hsb1, hsd2⟩ := hsm_spec.2.1 hsm1
    rw [if_pos hsm1] at hsc_spec
    have hs_in3 : s_iso ∈ S6 3 := (hsc_spec.2 3).mpr hsc3.symm
    -- S6 3 = Sraw (σ 3) is the union of TWO triples t_a, t_b in T!
    let c3_orig : Fin 6 := ⟨(σ 3).1, by omega⟩
    have hcard_c3 : (Finset.univ.filter fun A : ↑T => c3 A = c3_orig).card = 2 := by
      have := hsz c3_orig; simp only [c3_orig, (σ 3).2, ↓reduceIte] at this; exact this
    obtain ⟨ta0, tb0, htab_ne, htab_set⟩ := card_eq_two.mp hcard_c3
    have hS3_union : S6 3 = ta0.1 ∪ tb0.1 := by
      rw [show (3 : Fin 6) = ⟨(3 : Fin 4).1, by omega⟩ from rfl, hS_eq4 3]
      dsimp only [Sraw]; rw [htab_set, biUnion_insert, singleton_biUnion]
    have htab_disj : Disjoint ta0.1 tb0.1 := by
      by_contra hnd; rw [not_disjoint_iff] at hnd
      obtain ⟨w, hw1, hw2⟩ := hnd
      have ha : c3 ta0 = c3_orig :=
        (mem_filter.mp (show ta0 ∈ Finset.univ.filter (fun A : ↑T => c3 A = c3_orig) by
          rw [htab_set]; exact mem_insert_self _ _)).2
      have hb : c3 tb0 = c3_orig :=
        (mem_filter.mp (show tb0 ∈ Finset.univ.filter (fun A : ↑T => c3 A = c3_orig) by
          rw [htab_set]; exact mem_insert_of_mem (mem_singleton_self _))).2
      exact hc3 ta0 tb0 htab_ne ⟨w, mem_inter.mpr ⟨hw1, hw2⟩⟩ (ha.trans hb.symm)
    -- Swap so s_iso ∈ ta:
    have hs_ab : s_iso ∈ ta0.1 ∨ s_iso ∈ tb0.1 := mem_union.mp (hS3_union ▸ hs_in3)
    obtain ⟨ta, tb, htab_ne', htab_set', htab_disj', hS3_u, hs_ta⟩ :
        ∃ ta tb : ↑T, ta ≠ tb ∧ (Finset.univ.filter fun A : ↑T => c3 A = c3_orig) = {ta, tb} ∧
          Disjoint ta.1 tb.1 ∧ S6 3 = ta.1 ∪ tb.1 ∧ s_iso ∈ ta.1 := by
      rcases hs_ab with h | h
      · exact ⟨ta0, tb0, htab_ne, htab_set, htab_disj, hS3_union, h⟩
      · exact ⟨tb0, ta0, htab_ne.symm, by rw [htab_set, pair_comm], htab_disj.symm, by rw [hS3_union, union_comm], h⟩
    -- ta ∪ tb has size 6 and contains s_iso + C 3 (size 5, disjoint from b1 so s_iso ∉ C 3)!
    have hC3_sub : C 3 ⊆ ta.1 ∪ tb.1 := by rw [← hS3_u]; exact fun v hv => (mem_filter.mp hv).2
    have hs_notC3 : s_iso ∉ C 3 := fun h => (mem_sdiff.mp (mem_filter.mp (mem_filter.mp h).1).1).2 hsb1
    have hS3_eq_ins : ta.1 ∪ tb.1 = insert s_iso (C 3) := by
      apply Finset.eq_of_subset_of_card_le
      · intro v hv
        by_contra hnot
        have hsub : insert s_iso (C 3) ⊆ ta.1 ∪ tb.1 := insert_subset (mem_union_left _ hs_ta) hC3_sub
        have hle := card_le_card (insert_subset hv hsub)
        rw [card_insert_of_notMem hnot, card_insert_of_notMem hs_notC3, hC3_5,
          card_union_of_disjoint htab_disj', hT3 ta.1 ta.2, hT3 tb.1 tb.2] at hle; omega
      · rw [card_insert_of_notMem hs_notC3, hC3_5, card_union_of_disjoint htab_disj', hT3 ta.1 ta.2, hT3 tb.1 tb.2]
    -- Every vertex of ta \ {s_iso} and tb is in C 3 (so has d3 = 1 -> ONLY in ta or tb)!
    have hta_d1 : ∀ v ∈ ta.1.erase s_iso, v ∈ C 3 ∧ d3 v = 1 := fun v hv => by
      obtain ⟨hne, hvta⟩ := mem_erase.mp hv
      have hm : v ∈ insert s_iso (C 3) := hS3_eq_ins ▸ mem_union_left _ hvta
      have hC : v ∈ C 3 := (mem_insert.mp hm).resolve_left hne
      exact ⟨hC, (mem_filter.mp (mem_filter.mp hC).1).2⟩
    have htb_d1 : ∀ v ∈ tb.1, v ∈ C 3 ∧ d3 v = 1 := fun v hv => by
      have hne : v ≠ s_iso := fun h => disjoint_left.mp htab_disj' hs_ta (h ▸ hv)
      have hm : v ∈ insert s_iso (C 3) := hS3_eq_ins ▸ mem_union_right _ hv
      have hC : v ∈ C 3 := (mem_insert.mp hm).resolve_left hne
      exact ⟨hC, (mem_filter.mp (mem_filter.mp hC).1).2⟩
    have huniq_d1 : ∀ v : Fin 13, d3 v = 1 → ∀ A B : ↑L3, v ∈ A.1 → v ∈ B.1 → A = B := fun v hd1 A B hvA hvB => by
      by_contra hne
      have hsub : ({A.1, B.1} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b := by
        intro b hb; simp only [mem_insert, mem_singleton] at hb
        rcases hb with rfl | rfl
        · exact mem_filter.mpr ⟨A.2, hvA⟩
        · exact mem_filter.mpr ⟨B.2, hvB⟩
      have := card_le_card hsub; rw [card_pair (fun h => hne (Subtype.ext h))] at this; change (L3.filter fun b => v ∈ b).card = 1 at hd1; omega
    -- Also s_iso has d3 = 2 and lies in b₁ and ta, so s_iso lies in NO other block of L3!
    have hs_only_b1_ta : ∀ A : ↑L3, s_iso ∈ A.1 → A.1 = b₁ ∨ A.1 = ta.1 := fun A hvA => by
      by_contra hnot; rw [not_or] at hnot
      have hsub : ({b₁, ta.1, A.1} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => s_iso ∈ b := by
        intro b hb; simp only [mem_insert, mem_singleton] at hb
        rcases hb with rfl | rfl | rfl
        · exact mem_filter.mpr ⟨hb₁L3, hsb1⟩
        · exact mem_filter.mpr ⟨hT_sub ta.2, hs_ta⟩
        · exact mem_filter.mpr ⟨A.2, hvA⟩
      have h3 : ({b₁, ta.1, A.1} : Finset (Finset (Fin 13))).card = 3 := by
        rw [card_insert_of_notMem, card_pair (Ne.symm hnot.2)]
        simp [(hne_b1 ta).symm, Ne.symm hnot.1]
      have := card_le_card hsub; rw [h3] at this; change (L3.filter fun b => s_iso ∈ b).card = 2 at hsd2; omega
    -- Recolor: ta ↦ 4, tb ↦ 5, b₁ ↦ 3, all other blocks keep c7 (which is in {0,1,2,4,5})!
    let c6r : ↑L3 → Fin 6 := fun A =>
      if hAb : A.1 = b₁ then 3
      else if A.1 = ta.1 then 4
      else if A.1 = tb.1 then 5
      else ⟨(c7 A).1, by
        have hlt7 := (c7 A).2
        have hne6 : (c7 A).1 ≠ 6 := fun h => hAb (hc7_6 A (Fin.ext h))
        omega⟩
    have hc6r_ne3 : ∀ A : ↑L3, c6r A = 3 ↔ A.1 = b₁ := fun A => by
      by_cases hAb : A.1 = b₁
      · simp only [c6r, dif_pos hAb, hAb]
      · by_cases hAta : A.1 = ta.1
        · simp only [c6r, dif_neg hAb, if_pos hAta, hAb, iff_false]; decide
        · by_cases hAtb : A.1 = tb.1
          · simp only [c6r, dif_neg hAb, if_neg hAta, if_pos hAtb, hAb, iff_false]; decide
          · simp only [c6r, dif_neg hAb, if_neg hAta, if_neg hAtb, hAb, iff_false]
            intro h3
            have hc7_3 : c7 A = 3 := Fin.ext (congrArg (Fin.val : Fin 6 → ℕ) h3)
            have hAT : c3 ⟨A.1, hmemT hAb⟩ = c3_orig := by
              simp only [c7, dif_neg hAb] at hc7_3
              by_cases hlt : (c3 ⟨A.1, hmemT hAb⟩).1 < 4
              · simp only [dif_pos hlt] at hc7_3
                have hσ : σ.symm ⟨(c3 ⟨A.1, hmemT hAb⟩).1, hlt⟩ = 3 := Fin.ext (congrArg (Fin.val : Fin 7 → ℕ) hc7_3)
                have hσ' := (Equiv.symm_apply_eq σ).mp hσ
                exact Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) hσ')
              · simp only [dif_neg hlt] at hc7_3; have := congrArg (Fin.val : Fin 7 → ℕ) hc7_3; dsimp at this; omega
            have hm : (⟨A.1, hmemT hAb⟩ : ↑T) ∈ ({ta, tb} : Finset ↑T) := htab_set' ▸ mem_filter.mpr ⟨mem_univ _, hAT⟩
            simp only [mem_insert, mem_singleton] at hm
            rcases hm with h | h
            · exact hAta (congrArg Subtype.val h)
            · exact hAtb (congrArg Subtype.val h)
    have hc6r_proper : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c6r A ≠ c6r B := by
      intro A B hAB ⟨v, hv⟩ heq
      obtain ⟨hvA, hvB⟩ := mem_inter.mp hv
      by_cases hAb : A.1 = b₁ <;> by_cases hBb : B.1 = b₁
      · exact hAB (Subtype.ext (hAb.trans hBb.symm))
      · exact hBb ((hc6r_ne3 B).mp (heq.symm.trans ((hc6r_ne3 A).mpr hAb)))
      · exact hAb ((hc6r_ne3 A).mp (heq.trans ((hc6r_ne3 B).mpr hBb)))
      · by_cases hAta : A.1 = ta.1
        · by_cases hBta : B.1 = ta.1
          · exact hAB (Subtype.ext (hAta.trans hBta.symm))
          · by_cases hvs : v = s_iso
            · rcases hs_only_b1_ta B (hvs ▸ hvB) with h | h
              · exact hBb h
              · exact hBta h
            · have hd1 := (hta_d1 v (mem_erase.mpr ⟨hvs, hAta ▸ hvA⟩)).2
              exact hAB (huniq_d1 v hd1 A B hvA hvB)
        · by_cases hBta : B.1 = ta.1
          · by_cases hvs : v = s_iso
            · rcases hs_only_b1_ta A (hvs ▸ hvA) with h | h
              · exact hAb h
              · exact hAta h
            · have hd1 := (hta_d1 v (mem_erase.mpr ⟨hvs, hBta ▸ hvB⟩)).2
              exact hAB (huniq_d1 v hd1 A B hvA hvB)
          · by_cases hAtb : A.1 = tb.1
            · exact hAB (huniq_d1 v (htb_d1 v (hAtb ▸ hvA)).2 A B hvA hvB)
            · by_cases hBtb : B.1 = tb.1
              · exact hAB (huniq_d1 v (htb_d1 v (hBtb ▸ hvB)).2 A B hvA hvB)
              · simp only [c6r, dif_neg hAb, dif_neg hBb, if_neg hAta, if_neg hBta, if_neg hAtb, if_neg hBtb] at heq
                exact hc7_proper A B hAB ⟨v, hv⟩ (Fin.ext (congrArg (Fin.val : Fin 6 → ℕ) heq))
    let S6r : Fin 6 → Finset (Fin 13) := fun c => (Finset.univ.filter fun A : ↑L3 => c6r A = c).biUnion (·.1)
    let szr : Fin 6 → ℕ := fun c => if c.1 = 3 then 4 else 6
    have hS6r_sz : ∀ c : Fin 6, (S6r c).card ≤ szr c := by
      intro c
      have hcases : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 := by fin_cases c <;> simp
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
      · have hsub : S6r 0 ⊆ S6 0 := fun v hv => by
          obtain ⟨A, hcA, hvA⟩ := mem_biUnion.mp hv
          have hc0 := (mem_filter.mp hcA).2
          have hAb : A.1 ≠ b₁ := fun h => by simp only [c6r, dif_pos h] at hc0; exact absurd hc0 (by decide)
          have hAta : A.1 ≠ ta.1 := fun h => by simp only [c6r, dif_neg hAb, if_pos h] at hc0; exact absurd hc0 (by decide)
          have hAtb : A.1 ≠ tb.1 := fun h => by simp only [c6r, dif_neg hAb, if_neg hAta, if_pos h] at hc0; exact absurd hc0 (by decide)
          simp only [c6r, dif_neg hAb, if_neg hAta, if_neg hAtb] at hc0
          exact mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_univ _, Fin.ext (congrArg (Fin.val : Fin 6 → ℕ) hc0)⟩, hvA⟩
        exact (card_le_card hsub).trans (by have := hS6_sz 0; simpa [szr] using this)
      · have hsub : S6r 1 ⊆ S6 1 := fun v hv => by
          obtain ⟨A, hcA, hvA⟩ := mem_biUnion.mp hv
          have hc1 := (mem_filter.mp hcA).2
          have hAb : A.1 ≠ b₁ := fun h => by simp only [c6r, dif_pos h] at hc1; exact absurd hc1 (by decide)
          have hAta : A.1 ≠ ta.1 := fun h => by simp only [c6r, dif_neg hAb, if_pos h] at hc1; exact absurd hc1 (by decide)
          have hAtb : A.1 ≠ tb.1 := fun h => by simp only [c6r, dif_neg hAb, if_neg hAta, if_pos h] at hc1; exact absurd hc1 (by decide)
          simp only [c6r, dif_neg hAb, if_neg hAta, if_neg hAtb] at hc1
          exact mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_univ _, Fin.ext (congrArg (Fin.val : Fin 6 → ℕ) hc1)⟩, hvA⟩
        exact (card_le_card hsub).trans (by have := hS6_sz 1; simpa [szr] using this)
      · have hsub : S6r 2 ⊆ S6 2 := fun v hv => by
          obtain ⟨A, hcA, hvA⟩ := mem_biUnion.mp hv
          have hc2 := (mem_filter.mp hcA).2
          have hAb : A.1 ≠ b₁ := fun h => by simp only [c6r, dif_pos h] at hc2; exact absurd hc2 (by decide)
          have hAta : A.1 ≠ ta.1 := fun h => by simp only [c6r, dif_neg hAb, if_pos h] at hc2; exact absurd hc2 (by decide)
          have hAtb : A.1 ≠ tb.1 := fun h => by simp only [c6r, dif_neg hAb, if_neg hAta, if_pos h] at hc2; exact absurd hc2 (by decide)
          simp only [c6r, dif_neg hAb, if_neg hAta, if_neg hAtb] at hc2
          exact mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_univ _, Fin.ext (congrArg (Fin.val : Fin 6 → ℕ) hc2)⟩, hvA⟩
        exact (card_le_card hsub).trans (by have := hS6_sz 2; simpa [szr] using this)
      · have hsub : S6r 3 ⊆ b₁ := fun v hv => by
          obtain ⟨A, hcA, hvA⟩ := mem_biUnion.mp hv
          rwa [← (hc6r_ne3 A).mp (mem_filter.mp hcA).2]
        exact (card_le_card hsub).trans (le_of_eq hb₁4)
      · have hsub : S6r 4 ⊆ ta.1 ∪ S6 4 := fun v hv => by
          obtain ⟨A, hcA, hvA⟩ := mem_biUnion.mp hv
          have hc4 := (mem_filter.mp hcA).2
          by_cases hAta : A.1 = ta.1
          · exact mem_union_left _ (hAta ▸ hvA)
          · have hAb : A.1 ≠ b₁ := fun h => by simp only [c6r, dif_pos h] at hc4; exact absurd hc4 (by decide)
            have hAtb : A.1 ≠ tb.1 := fun h => by simp only [c6r, dif_neg hAb, if_neg hAta, if_pos h] at hc4; exact absurd hc4 (by decide)
            simp only [c6r, dif_neg hAb, if_neg hAta, if_neg hAtb] at hc4
            exact mem_union_right _ (mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_univ _, Fin.ext (congrArg (Fin.val : Fin 6 → ℕ) hc4)⟩, hvA⟩)
        have hle := (card_le_card hsub).trans (card_union_le ta.1 (S6 4))
        have h4sz : (S6 4).card ≤ 3 := by simpa using hS6_sz 4
        rw [hT3 ta.1 ta.2] at hle; change (S6r 4).card ≤ 6; omega
      · have hsub : S6r 5 ⊆ tb.1 ∪ S6 5 := fun v hv => by
          obtain ⟨A, hcA, hvA⟩ := mem_biUnion.mp hv
          have hc5 := (mem_filter.mp hcA).2
          by_cases hAtb : A.1 = tb.1
          · exact mem_union_left _ (hAtb ▸ hvA)
          · have hAb : A.1 ≠ b₁ := fun h => by simp only [c6r, dif_pos h] at hc5; exact absurd hc5 (by decide)
            have hAta : A.1 ≠ ta.1 := fun h => by simp only [c6r, dif_neg hAb, if_pos h] at hc5; exact absurd hc5 (by decide)
            simp only [c6r, dif_neg hAb, if_neg hAta, if_neg hAtb] at hc5
            exact mem_union_right _ (mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_univ _, Fin.ext (congrArg (Fin.val : Fin 6 → ℕ) hc5)⟩, hvA⟩)
        have hle := (card_le_card hsub).trans (card_union_le tb.1 (S6 5))
        have h5sz : (S6 5).card ≤ 3 := by simpa using hS6_sz 5
        rw [hT3 tb.1 tb.2] at hle; change (S6r 5).card ≤ 6; omega
    -- Enumerate the 5 vertices: 2 in ta \ {s_iso} and 3 in tb!
    have hta_er : (ta.1.erase s_iso).card = 2 := by rw [card_erase_of_mem hs_ta, hT3 ta.1 ta.2]
    obtain ⟨u0, u1, hu01, hta_eq⟩ := card_eq_two.mp hta_er
    obtain ⟨w0, w1, w2, hw01, hw02, hw12, htb_eq⟩ := card_eq_three.mp (hT3 tb.1 tb.2)
    let vs5 : Fin 5 → Fin 13 := fun i => match i.1 with | 0 => u0 | 1 => u1 | 2 => w0 | 3 => w1 | _ => w2
    have hu_in_ta : u0 ∈ ta.1.erase s_iso ∧ u1 ∈ ta.1.erase s_iso := by rw [hta_eq]; simp
    have hw_in_tb : w0 ∈ tb.1 ∧ w1 ∈ tb.1 ∧ w2 ∈ tb.1 := by rw [htb_eq]; simp
    have hvs5_inj : Function.Injective vs5 := by
      intro i j hij
      have hdisj_uw : ∀ x ∈ ta.1.erase s_iso, ∀ y ∈ tb.1, x ≠ y := fun x hx y hy h =>
        disjoint_left.mp htab_disj' (mem_erase.mp hx).2 (h ▸ hy)
      fin_cases i <;> fin_cases j <;> simp only [vs5] at hij ⊢
      all_goals
        first
        | rfl
        | exact absurd hij hu01 | exact absurd hij.symm hu01
        | exact absurd hij hw01 | exact absurd hij.symm hw01
        | exact absurd hij hw02 | exact absurd hij.symm hw02
        | exact absurd hij hw12 | exact absurd hij.symm hw12
        | exact absurd hij (hdisj_uw _ hu_in_ta.1 _ hw_in_tb.1)
        | exact absurd hij (hdisj_uw _ hu_in_ta.1 _ hw_in_tb.2.1)
        | exact absurd hij (hdisj_uw _ hu_in_ta.1 _ hw_in_tb.2.2)
        | exact absurd hij (hdisj_uw _ hu_in_ta.2 _ hw_in_tb.1)
        | exact absurd hij (hdisj_uw _ hu_in_ta.2 _ hw_in_tb.2.1)
        | exact absurd hij (hdisj_uw _ hu_in_ta.2 _ hw_in_tb.2.2)
        | exact absurd hij.symm (hdisj_uw _ hu_in_ta.1 _ hw_in_tb.1)
        | exact absurd hij.symm (hdisj_uw _ hu_in_ta.1 _ hw_in_tb.2.1)
        | exact absurd hij.symm (hdisj_uw _ hu_in_ta.1 _ hw_in_tb.2.2)
        | exact absurd hij.symm (hdisj_uw _ hu_in_ta.2 _ hw_in_tb.1)
        | exact absurd hij.symm (hdisj_uw _ hu_in_ta.2 _ hw_in_tb.2.1)
        | exact absurd hij.symm (hdisj_uw _ hu_in_ta.2 _ hw_in_tb.2.2)
    let need5 : Fin 13 → ℕ := fun v =>
      (12 - 2 * d3 v - if v ∈ b₁ then 1 else 0) - (if v ∈ insert u0 b₁ then 7 else 6)
    have hC3_all_H1 : C 3 = H1 := by
      apply Finset.eq_of_subset_of_card_le (filter_subset _ _)
      rw [hC3_5]; omega
    have hcov5 : ∀ v : Fin 13, 0 < need5 v → ∃ i : Fin 5, vs5 i = v := by
      intro v hv
      by_cases hvb : v ∈ b₁
      · have hle2 : d3 v ≤ 2 := by simp only [need5, hvb, mem_insert, or_true, ↓reduceIte] at hv; omega
        have hvs := hb1_only_s v hvb hle2
        subst hvs; dsimp only [need5, d3] at hv; simp only [hvb, mem_insert, or_true, ↓reduceIte, hsd2] at hv; omega
      · have hle2 : d3 v ≤ 2 := by
          simp only [need5, hvb, mem_insert, or_false, ↓reduceIte] at hv; split_ifs at hv <;> omega
        have hne0 : d3 v ≠ 0 := fun h0 => by
          have : v ∈ H0 := mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hvb⟩, h0⟩
          have := card_pos.mpr ⟨v, this⟩; omega
        have hne2 : d3 v ≠ 2 := fun h2 => by
          have : v ∈ (Finset.univ \ b₁).filter fun x => d3 x = 2 := mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hvb⟩, h2⟩
          rw [hd2_empty] at this; exact notMem_empty v this
        have hvC3 : v ∈ C 3 := hC3_all_H1 ▸ mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hvb⟩, by omega⟩
        have hv_u : v ∈ ta.1 ∪ tb.1 := hC3_sub hvC3
        rcases mem_union.mp hv_u with hta | htb
        · have hne_s : v ≠ s_iso := fun h => hvb (h ▸ hsb1)
          have hm : v ∈ ({u0, u1} : Finset (Fin 13)) := hta_eq ▸ mem_erase.mpr ⟨hne_s, hta⟩
          simp only [mem_insert, mem_singleton] at hm
          rcases hm with rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
        · have hm : v ∈ ({w0, w1, w2} : Finset (Fin 13)) := htb_eq ▸ htb
          simp only [mem_insert, mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩
          · exact ⟨4, rfl⟩
    let deg2_5 : Fin 5 → ℕ := fun _ => 10
    let mask_5 : Fin 5 → ℕ := fun i => if i.1 < 2 then 16 else 32
    have hchk5 : checkFast 6 6 6 6 4 6 6 (List.ofFn fun i : Fin 5 => (deg2_5 i, mask_5 i, need5 (vs5 i)))
        [41, 43, 15, 15, 30] = true := by
      have hlist : (List.ofFn fun i : Fin 5 => (deg2_5 i, mask_5 i, need5 (vs5 i))) =
          [(10, 16, 3), (10, 16, 4), (10, 32, 4), (10, 32, 4), (10, 32, 4)] := by
        have hnotb : ∀ i : Fin 5, vs5 i ∉ b₁ ∧ d3 (vs5 i) = 1 := fun i => by
          fin_cases i
          · have h := hta_d1 u0 hu_in_ta.1; exact ⟨(mem_sdiff.mp (mem_filter.mp (mem_filter.mp h.1).1).1).2, h.2⟩
          · have h := hta_d1 u1 hu_in_ta.2; exact ⟨(mem_sdiff.mp (mem_filter.mp (mem_filter.mp h.1).1).1).2, h.2⟩
          · have h := htb_d1 w0 hw_in_tb.1; exact ⟨(mem_sdiff.mp (mem_filter.mp (mem_filter.mp h.1).1).1).2, h.2⟩
          · have h := htb_d1 w1 hw_in_tb.2.1; exact ⟨(mem_sdiff.mp (mem_filter.mp (mem_filter.mp h.1).1).1).2, h.2⟩
          · have h := htb_d1 w2 hw_in_tb.2.2; exact ⟨(mem_sdiff.mp (mem_filter.mp (mem_filter.mp h.1).1).1).2, h.2⟩
        have hne1 : u1 ≠ u0 := hvs5_inj.ne (by decide : (1 : Fin 5) ≠ 0)
        have hne2 : w0 ≠ u0 := hvs5_inj.ne (by decide : (2 : Fin 5) ≠ 0)
        have hne3 : w1 ≠ u0 := hvs5_inj.ne (by decide : (3 : Fin 5) ≠ 0)
        have hne4 : w2 ≠ u0 := hvs5_inj.ne (by decide : (4 : Fin 5) ≠ 0)
        rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
        have h0 : u0 ∉ b₁ ∧ d3 u0 = 1 := hnotb 0
        have h1 : u1 ∉ b₁ ∧ d3 u1 = 1 := hnotb 1
        have h2 : w0 ∉ b₁ ∧ d3 w0 = 1 := hnotb 2
        have h3 : w1 ∉ b₁ ∧ d3 w1 = 1 := hnotb 3
        have h4 : w2 ∉ b₁ ∧ d3 w2 = 1 := hnotb 4
        simp only [deg2_5, mask_5, need5, vs5, Fin.val_zero, Fin.val_succ, mem_insert,
          h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2,
          hne1, hne2, hne3, hne4, true_or, or_false, ↓reduceIte]
        rfl
      rw [hlist]; exact nh5_exceptional_ok
    obtain ⟨hneed_ok, hfree_pos, hcnt⟩ := checkFast_sound (Or.inr rfl) (by omega) szr 6 6 6 4 6 6
      rfl rfl rfl rfl rfl (fun _ => rfl) deg2_5 mask_5 (fun i => need5 (vs5 i)) [41, 43, 15, 15, 30] hchk5
    have hfree5 : ∀ i : Fin 5, ∀ t : Fin 6, bitOn (([41, 43, 15, 15, 30] : List ℕ).getD i.1 0) t.1 = true → vs5 i ∉ S6r t := by
      intro i t hbit
      have hm := (hfree_pos i t hbit).1
      intro hmem
      obtain ⟨A, hcA, hvA⟩ := mem_biUnion.mp hmem
      have hct := (mem_filter.mp hcA).2
      fin_cases i
      · have hAeq : A = ⟨ta.1, hT_sub ta.2⟩ := huniq_d1 u0 (hta_d1 u0 hu_in_ta.1).2 A _ hvA (mem_erase.mp hu_in_ta.1).2
        rw [hAeq] at hct; simp only [c6r, dif_neg (hne_b1 ta), ↓reduceIte] at hct
        rw [← hct] at hm; exact absurd hm (by decide)
      · have hAeq : A = ⟨ta.1, hT_sub ta.2⟩ := huniq_d1 u1 (hta_d1 u1 hu_in_ta.2).2 A _ hvA (mem_erase.mp hu_in_ta.2).2
        rw [hAeq] at hct; simp only [c6r, dif_neg (hne_b1 ta), ↓reduceIte] at hct
        rw [← hct] at hm; exact absurd hm (by decide)
      · have hAeq : A = ⟨tb.1, hT_sub tb.2⟩ := huniq_d1 w0 (htb_d1 w0 hw_in_tb.1).2 A _ hvA hw_in_tb.1
        rw [hAeq] at hct; simp only [c6r, dif_neg (hne_b1 tb), if_neg (fun h => htab_ne' (Subtype.ext h).symm), ↓reduceIte] at hct
        rw [← hct] at hm; exact absurd hm (by decide)
      · have hAeq : A = ⟨tb.1, hT_sub tb.2⟩ := huniq_d1 w1 (htb_d1 w1 hw_in_tb.2.1).2 A _ hvA hw_in_tb.2.1
        rw [hAeq] at hct; simp only [c6r, dif_neg (hne_b1 tb), if_neg (fun h => htab_ne' (Subtype.ext h).symm), ↓reduceIte] at hct
        rw [← hct] at hm; exact absurd hm (by decide)
      · have hAeq : A = ⟨tb.1, hT_sub tb.2⟩ := huniq_d1 w2 (htb_d1 w2 hw_in_tb.2.2).2 A _ hvA hw_in_tb.2.2
        rw [hAeq] at hct; simp only [c6r, dif_neg (hne_b1 tb), if_neg (fun h => htab_ne' (Subtype.ext h).symm), ↓reduceIte] at hct
        rw [← hct] at hm; exact absurd hm (by decide)
    obtain ⟨N0, _, hN0_match, hN0_disjS, _, _, hN0_cov⟩ :=
      build_precover_of_bitmask_fin L hsize hlin hcov b₁ hb₁L hb₁4 hb3 S6r id Function.injective_id szr hS6r_sz
        need5 vs5 hvs5_inj hcov5 deg2_5
        (fun i => by
          have hnotb : vs5 i ∉ b₁ ∧ d3 (vs5 i) = 1 := by
            fin_cases i
            · have h := hta_d1 u0 hu_in_ta.1; exact ⟨(mem_sdiff.mp (mem_filter.mp (mem_filter.mp h.1).1).1).2, h.2⟩
            · have h := hta_d1 u1 hu_in_ta.2; exact ⟨(mem_sdiff.mp (mem_filter.mp (mem_filter.mp h.1).1).1).2, h.2⟩
            · have h := htb_d1 w0 hw_in_tb.1; exact ⟨(mem_sdiff.mp (mem_filter.mp (mem_filter.mp h.1).1).1).2, h.2⟩
            · have h := htb_d1 w1 hw_in_tb.2.1; exact ⟨(mem_sdiff.mp (mem_filter.mp (mem_filter.mp h.1).1).1).2, h.2⟩
            · have h := htb_d1 w2 hw_in_tb.2.2; exact ⟨(mem_sdiff.mp (mem_filter.mp (mem_filter.mp h.1).1).1).2, h.2⟩
          rw [← hL3_eq]; dsimp only [deg2_5]; change 10 + 2 * d3 (vs5 i) + (if vs5 i ∈ b₁ then 1 else 0) ≤ 12
          simp [hnotb.1, hnotb.2])
        (fun i => ([41, 43, 15, 15, 30] : List ℕ).getD i.1 0) hfree5 hneed_ok (fun i t hb => (hfree_pos i t hb).2) hcnt
    have hrem_le : ∀ v : Fin 13,
        ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤
          if v ∈ insert u0 b₁ then 7 else 6 := by
      intro v
      have hdeg := deg_eq_12_n4_one L hsize hlin hcov b₁ hb₁L hb₁4 hb3 v
      rw [← hL3_eq] at hdeg
      have hcov_v := hN0_cov v
      have hsplit : ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card +
          ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N0).card =
          (L.filter fun e => e.card = 2 ∧ v ∈ e).card := card_sdiff_add_card_inter _ _
      dsimp only [need5, d3] at hcov_v
      by_cases hvb : v ∈ b₁ <;> by_cases hins : v ∈ insert u0 b₁ <;>
        simp only [hvb, hins, ↓reduceIte] at hcov_v hdeg ⊢ <;> omega
    exact close_of_k6_star_L3 L L3 hL3_eq hlin b₁ hb₁L hb₁4 hMcore c6r hc6r_proper N0 hN0_match hN0_disjS u0
      (fun v => by have hv := hrem_le v; split_ifs at hv <;> omega)
      (fun v hv => by have h := hrem_le v; rwa [if_neg hv] at h)
  · -- Normal nh = 5 (364 configs via walkNh5_lookup)!
    have hsum6 : (C 0).card + (C 1).card + (C 2).card + (C 3).card + (C 4).card + (C 5).card = 5 - H0.card := by
      have := hH1_card; rw [Fin.sum_univ_six] at this; omega
    obtain ⟨pid, xs, hchk⟩ := walkNh5_lookup sm H0.card (C 0).card (C 1).card (C 2).card (C 3).card (C 4).card (C 5).card sc
      hsm_lt hhd0_lt hb_mono hsum6
      (by rw [hC4_eq]; exact hm4_le) (by rw [hC5_eq]; exact hm5_le) (by rw [hC4_eq, hC5_eq]; exact hnot22)
      (by by_cases h1 : sm = 1 <;> simp only [h1, ↓reduceIte] at hsc_spec ⊢; exact hsc_spec.1; exact hsc_spec) hex
    -- Enumerate H0, C 0..C 5, and optional s_iso (if sm >= 1) in exact mkNh5Verts order:
    let sSet : Finset (Fin 13) := if 1 ≤ sm then {s_iso} else ∅
    have hsSet_card : sSet.card = if 1 ≤ sm then 1 else 0 := by dsimp only [sSet]; split_ifs <;> simp
    let Uall : Finset (Fin 13) := H0 ∪ H1 ∪ sSet
    let idxOf (v : Fin 13) : ℕ :=
      if v ∈ H0 then 0
      else if v ∈ C 0 then 1 else if v ∈ C 1 then 2 else if v ∈ C 2 then 3
      else if v ∈ C 3 then 4 else if v ∈ C 4 then 5 else if v ∈ C 5 then 6 else 7
    obtain ⟨vs, hvs_inj, hvs_mem, hvs_surj, hvs_sort⟩ := exists_sorted_enum Uall idxOf
    -- Compute counts & match mkNh5Verts!
    have hdisj_H0_H1 : Disjoint H0 H1 := disjoint_filter.mpr fun _ _ h0 h1 => by omega
    have hdisj_s : Disjoint (H0 ∪ H1) sSet := disjoint_right.mpr fun v hv hU => by
      dsimp only [sSet] at hv; split_ifs at hv with h1
      · rw [mem_singleton.mp hv] at hU
        have hsb : s_iso ∈ b₁ := by
          rcases show sm = 1 ∨ sm = 2 by omega with h | h
          · exact (hsm_spec.2.1 h).1
          · exact (hsm_spec.2.2 h).1
        rcases mem_union.mp hU with h0 | h1'
        · exact (mem_sdiff.mp (mem_filter.mp h0).1).2 hsb
        · exact (mem_sdiff.mp (mem_filter.mp h1').1).2 hsb
      · exact notMem_empty v hv
    have hUall_card : Uall.card = 5 + (if 1 ≤ sm then 1 else 0) := by
      dsimp only [Uall]
      rw [card_union_of_disjoint hdisj_s, card_union_of_disjoint hdisj_H0_H1, h5split, hsSet_card]
    let cols : Fin 6 → Fin 7 := fun t => ⟨nh5Col pid t.1, by have := nh5Col_lt pid t; omega⟩
    have hcols_inj : Function.Injective cols := fun a b h => nh5Col_inj pid a b (congrArg Fin.val h)
    let sz : Fin 6 → ℕ := fun t =>
      match pid with
      | 0 => if t.1 < 4 then 6 else 3
      | 1 => if t.1 = 3 ∨ t.1 = 4 then 3 else 6
      | 2 => if t.1 = 3 ∨ t.1 = 4 then 3 else 6
      | _ => if t.1 < 4 then 6 else 3
    have hsz_le : ∀ t : Fin 6, (S7 (cols t)).card ≤ sz t := fun t => by
      have h6 := hS6_sz ⟨nh5Col pid t.1, nh5Col_lt pid t⟩
      have heq : S7 (cols t) = S6 ⟨nh5Col pid t.1, nh5Col_lt pid t⟩ := rfl
      rw [heq]
      refine h6.trans (le_of_eq ?_)
      rcases pid with _ | _ | _ | pid <;> fin_cases t <;> simp [nh5Col, sz]
    let need : Fin 13 → ℕ := fun v =>
      (12 - 2 * d3 v - if v ∈ b₁ then 1 else 0) - (if v ≠ s_iso ∧ v ∈ b₁ then 5 else 6)
    let deg2_lb : Fin Uall.card → ℕ := fun i => 12 - 2 * d3 (vs i) - if vs i ∈ b₁ then 1 else 0
    let mask_r : Fin Uall.card → ℕ := fun i => remapNh5 pid (maskOf S6 (vs i))
    -- Match mkNh5Verts to List.ofFn (deg2_lb, mask_r, need (vs i)) via sorted idxOf!
    have hidx_spec : ∀ v ∈ Uall,
        (idxOf v = 0 ↔ v ∈ H0) ∧
        (idxOf v = 1 ↔ v ∈ C 0) ∧ (idxOf v = 2 ↔ v ∈ C 1) ∧ (idxOf v = 3 ↔ v ∈ C 2) ∧
        (idxOf v = 4 ↔ v ∈ C 3) ∧ (idxOf v = 5 ↔ v ∈ C 4) ∧ (idxOf v = 6 ↔ v ∈ C 5) ∧
        (idxOf v = 7 ↔ v ∈ sSet) := by
      intro v hv
      have h0_C : ∀ c : Fin 6, v ∈ H0 → v ∉ C c := fun c h0 hC =>
        disjoint_left.mp hdisj_H0_H1 h0 (mem_filter.mp hC).1
      have hC_C : ∀ a b : Fin 6, a ≠ b → v ∈ C a → v ∉ C b := fun a b hab ha hb =>
        disjoint_left.mp (hC_disj a b hab) ha hb
      have hs_not0 : v ∈ sSet → v ∉ H0 := fun hs h0 => disjoint_left.mp hdisj_s (mem_union_left _ h0) hs
      have hs_notC : ∀ c : Fin 6, v ∈ sSet → v ∉ C c := fun c hs hC =>
        disjoint_left.mp hdisj_s (mem_union_right _ (mem_filter.mp hC).1) hs
      have hcases : v ∈ H0 ∨ v ∈ C 0 ∨ v ∈ C 1 ∨ v ∈ C 2 ∨ v ∈ C 3 ∨ v ∈ C 4 ∨ v ∈ C 5 ∨ v ∈ sSet := by
        dsimp only [Uall] at hv; simp only [mem_union] at hv
        rcases hv with (h0 | h1) | hs
        · exact Or.inl h0
        · rw [hH1_biU] at h1; obtain ⟨c, _, hc⟩ := mem_biUnion.mp h1
          have hc6 : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 := by fin_cases c <;> simp
          rcases hc6 with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hc]
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hs))))))
      rcases hcases with h | h | h | h | h | h | h | h
      · simp [idxOf, h, h0_C, disjoint_left.mp hdisj_s (mem_union_left _ h)]
      · have hnot0 : v ∉ H0 := fun h0 => h0_C 0 h0 h
        simp [idxOf, h, hnot0, hC_C 0 1 (by decide) h, hC_C 0 2 (by decide) h,
          hC_C 0 3 (by decide) h, hC_C 0 4 (by decide) h, hC_C 0 5 (by decide) h,
          disjoint_left.mp hdisj_s (mem_union_right _ (mem_filter.mp h).1)]
      · have hnot0 : v ∉ H0 := fun h0 => h0_C 1 h0 h
        simp [idxOf, h, hnot0, hC_C 1 0 (by decide) h, hC_C 1 2 (by decide) h,
          hC_C 1 3 (by decide) h, hC_C 1 4 (by decide) h, hC_C 1 5 (by decide) h,
          disjoint_left.mp hdisj_s (mem_union_right _ (mem_filter.mp h).1)]
      · have hnot0 : v ∉ H0 := fun h0 => h0_C 2 h0 h
        simp [idxOf, h, hnot0, hC_C 2 0 (by decide) h, hC_C 2 1 (by decide) h,
          hC_C 2 3 (by decide) h, hC_C 2 4 (by decide) h, hC_C 2 5 (by decide) h,
          disjoint_left.mp hdisj_s (mem_union_right _ (mem_filter.mp h).1)]
      · have hnot0 : v ∉ H0 := fun h0 => h0_C 3 h0 h
        simp [idxOf, h, hnot0, hC_C 3 0 (by decide) h, hC_C 3 1 (by decide) h,
          hC_C 3 2 (by decide) h, hC_C 3 4 (by decide) h, hC_C 3 5 (by decide) h,
          disjoint_left.mp hdisj_s (mem_union_right _ (mem_filter.mp h).1)]
      · have hnot0 : v ∉ H0 := fun h0 => h0_C 4 h0 h
        simp [idxOf, h, hnot0, hC_C 4 0 (by decide) h, hC_C 4 1 (by decide) h,
          hC_C 4 2 (by decide) h, hC_C 4 3 (by decide) h, hC_C 4 5 (by decide) h,
          disjoint_left.mp hdisj_s (mem_union_right _ (mem_filter.mp h).1)]
      · have hnot0 : v ∉ H0 := fun h0 => h0_C 5 h0 h
        simp [idxOf, h, hnot0, hC_C 5 0 (by decide) h, hC_C 5 1 (by decide) h,
          hC_C 5 2 (by decide) h, hC_C 5 3 (by decide) h, hC_C 5 4 (by decide) h,
          disjoint_left.mp hdisj_s (mem_union_right _ (mem_filter.mp h).1)]
      · simp [idxOf, h, hs_not0 h, hs_notC 0 h, hs_notC 1 h, hs_notC 2 h, hs_notC 3 h, hs_notC 4 h, hs_notC 5 h]
    -- Count of idxOf = k in List.ofFn (fun i => idxOf (vs i)) equals cardinality of each bucket:
    have hcount_idx : ∀ k : ℕ, (List.ofFn fun i : Fin Uall.card => idxOf (vs i)).count k =
        match k with
        | 0 => H0.card | 1 => (C 0).card | 2 => (C 1).card | 3 => (C 2).card
        | 4 => (C 3).card | 5 => (C 4).card | 6 => (C 5).card | 7 => sSet.card | _ => 0 := by
      intro k
      have hcnt_f : (List.ofFn fun i : Fin Uall.card => idxOf (vs i)).count k =
          (Finset.univ.filter fun i : Fin Uall.card => idxOf (vs i) = k).card := by
        have h : ∀ (n : ℕ) (f : Fin n → ℕ),
            (List.ofFn f).count k = (Finset.univ.filter fun i : Fin n => f i = k).card := by
          intro n f; induction n with
          | zero => simp
          | succ n ih =>
            rw [List.ofFn_succ, List.count_cons, ih (fun i => f i.succ)]
            conv_rhs => rw [Finset.card_filter, Fin.sum_univ_succ, ← Finset.card_filter]
            by_cases h0 : f 0 = k <;> simp [h0] <;> omega
        exact h Uall.card (fun i => idxOf (vs i))
      rw [hcnt_f]
      have hbij : ∀ (S : Finset (Fin 13)), S ⊆ Uall → (∀ v ∈ Uall, idxOf v = k ↔ v ∈ S) →
          (Finset.univ.filter fun i : Fin Uall.card => idxOf (vs i) = k).card = S.card := fun S hSU hiff =>
        Finset.card_bij (fun i _ => vs i)
          (fun i hi => (hiff (vs i) (hvs_mem i)).mp (mem_filter.mp hi).2)
          (fun _ _ _ _ h => hvs_inj h)
          (fun v hv => let ⟨i, hi⟩ := hvs_surj v (hSU hv); ⟨i, mem_filter.mpr ⟨mem_univ _, (hiff v (hSU hv)).mpr hv |> (hi ▸ ·)⟩, hi⟩)
      have hCsub : ∀ c : Fin 6, C c ⊆ Uall := fun c => (filter_subset _ _).trans (subset_union_right.trans subset_union_left)
      rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k
      · exact hbij H0 (subset_union_left.trans subset_union_left) (fun v hv => (hidx_spec v hv).1)
      · exact hbij (C 0) (hCsub 0) (fun v hv => (hidx_spec v hv).2.1)
      · exact hbij (C 1) (hCsub 1) (fun v hv => (hidx_spec v hv).2.2.1)
      · exact hbij (C 2) (hCsub 2) (fun v hv => (hidx_spec v hv).2.2.2.1)
      · exact hbij (C 3) (hCsub 3) (fun v hv => (hidx_spec v hv).2.2.2.2.1)
      · exact hbij (C 4) (hCsub 4) (fun v hv => (hidx_spec v hv).2.2.2.2.2.1)
      · exact hbij (C 5) (hCsub 5) (fun v hv => (hidx_spec v hv).2.2.2.2.2.2.1)
      · exact hbij sSet subset_union_right (fun v hv => (hidx_spec v hv).2.2.2.2.2.2.2)
      · change (Finset.univ.filter fun i : Fin Uall.card => idxOf (vs i) = k + 8).card = 0
        rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro i hi
        have heq := (mem_filter.mp hi).2
        have hlt8 : idxOf (vs i) < 8 := by dsimp only [idxOf]; repeat (split_ifs <;> try omega)
        omega
    -- Two sorted lists of Nat with the same count of every element are equal (List.Perm.eq_of_pairwise)!
    have hidx_list : (List.ofFn fun i : Fin Uall.card => idxOf (vs i)) =
        List.replicate H0.card 0 ++ List.replicate (C 0).card 1 ++ List.replicate (C 1).card 2 ++
        List.replicate (C 2).card 3 ++ List.replicate (C 3).card 4 ++ List.replicate (C 4).card 5 ++
        List.replicate (C 5).card 6 ++ List.replicate sSet.card 7 := by
      have hperm : (List.ofFn fun i : Fin Uall.card => idxOf (vs i)).Perm
          (List.replicate H0.card 0 ++ List.replicate (C 0).card 1 ++ List.replicate (C 1).card 2 ++
           List.replicate (C 2).card 3 ++ List.replicate (C 3).card 4 ++ List.replicate (C 4).card 5 ++
           List.replicate (C 5).card 6 ++ List.replicate sSet.card 7) := by
        rw [List.perm_iff_count]; intro k
        rw [hcount_idx k]
        simp only [List.count_append, List.count_replicate]
        rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;> simp
      have hsort_rhs : List.Pairwise (· ≤ ·)
          (List.replicate H0.card 0 ++ List.replicate (C 0).card 1 ++ List.replicate (C 1).card 2 ++
           List.replicate (C 2).card 3 ++ List.replicate (C 3).card 4 ++ List.replicate (C 4).card 5 ++
           List.replicate (C 5).card 6 ++ List.replicate sSet.card 7) := by
        repeat (rw [List.pairwise_append]; refine ⟨?_, ?_, ?_⟩)
        all_goals first
          | exact List.pairwise_replicate.mpr (Or.inr le_rfl)
          | (intro x hx y hy; simp only [List.mem_append, List.mem_replicate] at hx hy; omega)
      exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hvs_sort hsort_rhs
    -- Map each bucket index 0..7 to its exact (deg2, mask, need) triple:
    let tripleOfIdx (k : ℕ) : ℕ × ℕ × ℕ :=
      match k with
      | 0 => (12, 0, 6) | 1 => (10, 1, 4) | 2 => (10, 2, 4) | 3 => (10, 4, 4)
      | 4 => (10, 8, 4) | 5 => (10, 16, 4) | 6 => (10, 32, 4)
      | _ => if sm = 1 then (7, scBit sc, 1) else (9, 0, 3)
    have hrepT : ∀ (v : ℕ × ℕ × ℕ) (n : ℕ), repT v n = List.replicate n v := fun v n => by
      induction n with | zero => rfl | succ k ih => simp [repT, List.replicate_succ, ih]
    have hmk_eq : mkNh5Verts sm H0.card (C 0).card (C 1).card (C 2).card (C 3).card (C 4).card (C 5).card sc pid =
        List.ofFn fun i : Fin Uall.card => (deg2_lb i, mask_r i, need (vs i)) := by
      have hmap_idx : (List.ofFn fun i : Fin Uall.card => (deg2_lb i, mask_r i, need (vs i))) =
          ((List.ofFn fun i : Fin Uall.card => idxOf (vs i)).map tripleOfIdx).map fun (d2, m, nd) => (d2, remapNh5 pid m, nd) := by
        rw [List.map_map, List.map_ofFn]
        refine congrArg List.ofFn (funext fun i => ?_)
        dsimp only [Function.comp_apply]
        have hsp := hidx_spec (vs i) (hvs_mem i)
        have hlt8 : idxOf (vs i) < 8 := by dsimp only [idxOf]; repeat (split_ifs <;> try omega)
        have hval_cases : idxOf (vs i) = 0 ∨ idxOf (vs i) = 1 ∨ idxOf (vs i) = 2 ∨ idxOf (vs i) = 3 ∨
            idxOf (vs i) = 4 ∨ idxOf (vs i) = 5 ∨ idxOf (vs i) = 6 ∨ idxOf (vs i) = 7 := by omega
        have hC_triple : ∀ (c : Fin 6), vs i ∈ C c →
            (deg2_lb i, mask_r i, need (vs i)) = (10, remapNh5 pid (pow2 c.1), 4) := fun c hvc => by
          have hv1 := (mem_filter.mp hvc).1
          have hvnb : vs i ∉ b₁ := (mem_sdiff.mp (mem_filter.mp hv1).1).2
          have hd1 : d3 (vs i) = 1 := (mem_filter.mp hv1).2
          have hfil : Finset.univ.filter (fun t : Fin 6 => vs i ∈ S6 t) = {c} := by
            ext t; simp only [mem_filter, mem_univ, true_and, mem_singleton]
            obtain ⟨c0, hc0, huniq⟩ := hH1_uniq (vs i) hv1
            exact ⟨fun ht => (huniq t ht).trans (huniq c (mem_filter.mp hvc).2).symm, fun h => h ▸ (mem_filter.mp hvc).2⟩
          have hm : maskOf S6 (vs i) = pow2 c.1 := maskOf_eq_pow2 S6 (vs i) c hfil
          simp only [deg2_lb, mask_r, need, hvnb, hd1, hm, and_false, ↓reduceIte]
        rcases hval_cases with hk | hk | hk | hk | hk | hk | hk | hk
        · rw [hk]; have h0 := hsp.1.mp hk
          have hvnb : vs i ∉ b₁ := (mem_sdiff.mp (mem_filter.mp h0).1).2
          have hd0 : d3 (vs i) = 0 := (mem_filter.mp h0).2
          have hfil : Finset.univ.filter (fun t : Fin 6 => vs i ∈ S6 t) = ∅ := by
            rw [eq_empty_iff_forall_notMem]; intro t ht
            obtain ⟨A, _, hvA⟩ := mem_biUnion.mp (mem_filter.mp ht).2
            have : 0 < d3 (vs i) := card_pos.mpr ⟨A.1, mem_filter.mpr ⟨A.2, hvA⟩⟩; omega
          simp only [tripleOfIdx, deg2_lb, mask_r, need, hvnb, hd0, and_false, ↓reduceIte,
            maskOf_eq_zero S6 (vs i) hfil]
        · rw [hk]; exact hC_triple 0 (hsp.2.1.mp hk)
        · rw [hk]; exact hC_triple 1 (hsp.2.2.1.mp hk)
        · rw [hk]; exact hC_triple 2 (hsp.2.2.2.1.mp hk)
        · rw [hk]; exact hC_triple 3 (hsp.2.2.2.2.1.mp hk)
        · rw [hk]; exact hC_triple 4 (hsp.2.2.2.2.2.1.mp hk)
        · rw [hk]; exact hC_triple 5 (hsp.2.2.2.2.2.2.1.mp hk)
        · rw [hk]; have hs := hsp.2.2.2.2.2.2.2.mp hk
          dsimp only [sSet] at hs; split_ifs at hs with h1
          · have hvs_s : vs i = s_iso := mem_singleton.mp hs
            by_cases hsm1 : sm = 1
            · obtain ⟨hsb, hsd2⟩ := hsm_spec.2.1 hsm1
              rw [if_pos hsm1] at hsc_spec
              have hfil : Finset.univ.filter (fun t : Fin 6 => s_iso ∈ S6 t) = {⟨sc, hsc_spec.1⟩} := by
                ext t; simp only [mem_filter, mem_univ, true_and, mem_singleton, hsc_spec.2 t]
                exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
              have hm : maskOf S6 s_iso = pow2 sc := maskOf_eq_pow2 S6 s_iso ⟨sc, hsc_spec.1⟩ hfil
              have hpow : pow2 sc = scBit sc := by
                have := hsc_spec.1; interval_cases sc <;> rfl
              simp only [tripleOfIdx, deg2_lb, mask_r, need, d3, hvs_s, hsm1, hsb, hsd2, hm, hpow,
                ne_eq, not_true_eq_false, false_and, ↓reduceIte]
            · have hsm2 : sm = 2 := by omega
              obtain ⟨hsb, hsd1⟩ := hsm_spec.2.2 hsm2
              have hfil : Finset.univ.filter (fun t : Fin 6 => s_iso ∈ S6 t) = ∅ := by
                rw [eq_empty_iff_forall_notMem]; intro t ht
                obtain ⟨A, hcA, hvA⟩ := mem_biUnion.mp (mem_filter.mp ht).2
                have hne : A.1 ≠ b₁ := fun h => by
                  have := (mem_filter.mp hcA).2; simp only [c7, dif_pos h] at this
                  have := congrArg (Fin.val : Fin 7 → ℕ) this; dsimp at this; omega
                have hsub : ({b₁, A.1} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => s_iso ∈ b := by
                  intro b hb; simp only [mem_insert, mem_singleton] at hb
                  rcases hb with rfl | rfl; exact mem_filter.mpr ⟨hb₁L3, hsb⟩; exact mem_filter.mpr ⟨A.2, hvA⟩
                have := card_le_card hsub; rw [card_pair (Ne.symm hne)] at this; change (L3.filter fun b => s_iso ∈ b).card = 1 at hsd1; omega
              simp only [tripleOfIdx, deg2_lb, mask_r, need, d3, hvs_s, hsm1, hsb, hsd1,
                maskOf_eq_zero S6 s_iso hfil, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
          · exact absurd hs (notMem_empty _)
      rw [hmap_idx, hidx_list]
      unfold mkNh5Verts; dsimp only
      refine congrArg (List.map fun (x : ℕ × ℕ × ℕ) => (x.1, remapNh5 pid x.2.1, x.2.2)) ?_
      simp only [hrepT, List.map_append, List.map_replicate, tripleOfIdx, hsSet_card]
      rcases show sm = 0 ∨ sm = 1 ∨ sm = 2 by omega with h | h | h
      · subst h; rfl
      · subst h; rfl
      · subst h; rfl
    -- Apply checkFast_sound and build_precover_of_bitmask_fin:
    have hchk' : checkFast 6 (sz 0) (sz 1) (sz 2) (sz 3) (sz 4) (sz 5)
        (List.ofFn fun i : Fin Uall.card => (deg2_lb i, mask_r i, need (vs i))) xs = true := by
      unfold checkNh5 at hchk; rw [hmk_eq] at hchk
      rcases pid with _ | _ | _ | pid <;> exact hchk
    obtain ⟨hneed_ok, hfree_pos, hcnt⟩ := checkFast_sound (Or.inr rfl)
      (by rw [hUall_card]; split_ifs <;> omega) sz
      (sz 0) (sz 1) (sz 2) (sz 3) (sz 4) (sz 5) rfl rfl rfl rfl rfl (fun _ => rfl)
      deg2_lb mask_r (fun i => need (vs i)) xs hchk'
    have hcov_need : ∀ v : Fin 13, 0 < need v → ∃ i : Fin Uall.card, vs i = v := by
      intro v hv
      by_cases hvb : v ∈ b₁
      · have hle2 : d3 v ≤ 2 := by simp only [need, hvb, ↓reduceIte] at hv; split_ifs at hv <;> omega
        have hvs := hb1_only_s v hvb hle2
        subst hvs
        have h1 : 1 ≤ sm := by
          by_contra h0; have hsm0 : sm = 0 := by omega
          have := hsm_spec.1 hsm0 v hvb; dsimp only [d3] at hle2; omega
        have hmem : v ∈ Uall := mem_union_right _ (by simp [sSet, h1])
        exact hvs_surj v hmem
      · have hle2 : d3 v ≤ 2 := by simp only [need, hvb, and_false, ↓reduceIte] at hv; omega
        have hne2 : d3 v ≠ 2 := fun h2 => by
          have : v ∈ (Finset.univ \ b₁).filter fun x => d3 x = 2 := mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hvb⟩, h2⟩
          rw [hd2_empty] at this; exact notMem_empty v this
        have hmem : v ∈ Uall := by
          rcases show d3 v = 0 ∨ d3 v = 1 by omega with h0 | h1
          · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hvb⟩, h0⟩))
          · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hvb⟩, h1⟩))
        exact hvs_surj v hmem
    have hfree : ∀ i : Fin Uall.card, ∀ t : Fin 6, bitOn (xs.getD i.1 0) t.1 = true → vs i ∉ S7 (cols t) := by
      intro i t hbit
      have hm := (hfree_pos i t hbit).1
      dsimp only [mask_r] at hm
      rw [bitOn_remapNh5] at hm
      have hbm := bitOn_maskOf (by omega) S6 (vs i) ⟨nh5Col pid t.1, nh5Col_lt pid t⟩
      rw [hbm] at hm
      simpa [S6, cols] using hm
    obtain ⟨N0, hN0_sub, hN0_match, hN0_disjS, hN0_pdisj, hN0_empty, hN0_cov⟩ :=
      build_precover_of_bitmask_fin L hsize hlin hcov b₁ hb₁L hb₁4 hb3 S7 cols hcols_inj sz hsz_le
        need vs hvs_inj hcov_need deg2_lb
        (fun i => by
          have h4 := hd4 (vs i); dsimp only [deg2_lb, d3]; rw [← hL3_eq]
          by_cases hvb : vs i ∈ b₁ <;> simp [hvb] <;> omega)
        (fun i => xs.getD i.1 0) hfree hneed_ok (fun i t hb => (hfree_pos i t hb).2) hcnt
    have hN0_6 : N0 6 = ∅ := hN0_empty 6 (fun t h => by
      have hlt := nh5Col_lt pid t
      have hv : nh5Col pid t.1 = 6 := congrArg Fin.val h
      omega)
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
    exact close_of_k7_iso_L3 L L3 hL3_eq hsize hlin hcov b₁ b₁ hb₁L hb₁4 hb3 hMcore c7 hc7_proper
      (fun A h => Or.inl (hc7_6 A h)) N0 hN0_sub hN0_match hN0_disjS hN0_pdisj hN0_6 s_iso
      (fun v => by have hv := hrem_le v; split_ifs at hv <;> omega)
      (fun v hne hvu => by rw [union_idempotent] at hvu; have h := hrem_le v; rwa [if_pos ⟨hne, hvu⟩] at h)

end E19H3Case2ANh5
end

section
/- Complete closure of H3 Case 2A (`|P2 ∩ b₁| ≤ 1 ∧ d1_4 ≤ 2 ∧ d1_5 ≤ 2 ∧ ¬(d1_4 = 2 ∧ d1_5 = 2)`). -/

open Finset
open scoped Classical
open E19H3Bal6Engine E19H3Proof E19H3SmallTables E19H3SmallCases
open E19H3Case2ATables E19H3Case2A E19H3Case2AExtra E19H3Case2ABridge E19H3Case2AMain E19H3Case2ANh5

namespace E19H3Case2AClose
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
    -- Count disjoint triples in I:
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

end E19H3Case2AClose
end

open Finset
open scoped Classical
open E19H3Bal6Engine E19H3Proof E19H3SmallTables E19H3SmallCases
open E19H3Case2ATables E19H3Case2A E19H3Case2AExtra E19H3Case2ABridge E19H3Case2AMain E19H3Case2ANh5 E19H3Case2AClose

namespace E19H3Case2AFive

theorem close_H3_case2A_five_ord (L L3 T : Finset (Finset (Fin 13)))
    (hL3_eq : L3 = L.filter fun b => 3 ≤ b.card)
    (hL3_card : L3.card = 11)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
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
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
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
    (hfive : ((Finset.univ \ b₁).filter fun v => (L3.filter fun A => v ∈ A).card ≤ 1).card = 5) :
    False := by
  let d3 : Fin 13 → ℕ := fun v => (L3.filter fun b => v ∈ b).card
  have hT_sub : T ⊆ L3 := hT_eq ▸ erase_subset b₁ L3
  have hne45 : t₄.1 ≠ t₅.1 := fun h => by
    have : t₄ = t₅ := Subtype.ext h; rw [this, ht5c] at ht4c; exact absurd ht4c (by decide)
  -- Identify (s_iso ∈ b₁, sm, sLoc):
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
  -- Define partition of P2 \ b₁:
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
  -- Partition of d3=1 and d3=2 outside b₁:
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
  -- Exact outDef lower bound:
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
  have hnh5 : H0.card + H4.card + H5.card + Hrest.card = 5 := by
    have hsplit : ((Finset.univ \ b₁).filter fun v => d3 v ≤ 1) = H0 ∪ ((Finset.univ \ b₁).filter fun v => d3 v = 1) := by
      ext v; simp only [H0, mem_union, mem_filter]; constructor
      · rintro ⟨h1, h2⟩; rcases show d3 v = 0 ∨ d3 v = 1 by omega with h | h; exact Or.inl ⟨h1, h⟩; exact Or.inr ⟨h1, h⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨h1, by omega⟩
    have hd : Disjoint H0 ((Finset.univ \ b₁).filter fun v => d3 v = 1) :=
      disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    rw [hsplit, card_union_of_disjoint hd, hd1_card] at hfive
    omega
  have hd2_empty : ((Finset.univ \ b₁).filter fun v => d3 v = 2) = ∅ := by
    rw [← card_eq_zero, hd2_card]
    have h16 : (if sm = 2 then 15 else 16) ≤ 16 := by split_ifs <;> omega
    have := hout_ge.trans (hout_maxOd.trans h16); omega
  have hsm2_hd0 : sm = 2 → (Finset.univ.filter fun v : Fin 13 => d3 v = 0).card = 0 := fun hsm2 => by
    have hH0_0 : H0.card = 0 := by
      have := hout_ge.trans hout_maxOd; rw [if_pos hsm2] at this; omega
    have hsub : (Finset.univ.filter fun v : Fin 13 => d3 v = 0) ⊆ H0 := fun v hv => by
      have hd0' := (mem_filter.mp hv).2
      have hnb : v ∉ b₁ := fun hvb => by have : 0 < d3 v := card_pos.mpr ⟨b₁, mem_filter.mpr ⟨hb₁L3, hvb⟩⟩; omega
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hnb⟩, hd0'⟩
    exact Nat.eq_zero_of_le_zero ((card_le_card hsub).trans (le_of_eq hH0_0))
  exact close_H3_case2A_nh5 L L3 T hL3_eq hsize hlin hcov hMcore hW12 b₁ hb₁L hb₁L3 hb₁4 hT_eq hT3 hb3 hd4
    c3 hc3 hsz t₄ t₅ ht4c ht5c s_iso sm hsm_lt hb1_only_s
    ⟨hsm_spec.1, fun h1 => ⟨(hsm_spec.2.1 h1).1, (hsm_spec.2.1 h1).2.1⟩, fun h2 => ⟨(hsm_spec.2.2 h2).1, (hsm_spec.2.2 h2).2.1⟩⟩
    hfive hd2_empty hm4_le hm5_le hnot22 hsm2_hd0

theorem close_H3_case2A_five (L L3 T : Finset (Finset (Fin 13)))
    (hL3_eq : L3 = L.filter fun b => 3 ≤ b.card)
    (hL3_card : L3.card = 11)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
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
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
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
    (hfive : ((Finset.univ \ b₁).filter fun v => (L3.filter fun A => v ∈ A).card ≤ 1).card = 5) :
    False := by
  by_cases hord : ((t₄.1 \ b₁).filter fun v => (L3.filter fun b => v ∈ b).card = 1).card +
      (((t₄.1 \ b₁) \ t₅.1).filter fun v => (L3.filter fun b => v ∈ b).card = 2).card ≤
      ((t₅.1 \ b₁).filter fun v => (L3.filter fun b => v ∈ b).card = 1).card +
      (((t₅.1 \ b₁) \ t₄.1).filter fun v => (L3.filter fun b => v ∈ b).card = 2).card
  · exact close_H3_case2A_five_ord L L3 T hL3_eq hL3_card hsize hlin hcov hMcore hW12
      b₁ hb₁L hb₁L3 hb₁4 hT_eq hT3 hb3 hd4 c3 hc3 hsz t₄ t₅ ht4c ht5c hP2b1 hm4_le hm5_le hnot22 hord hfive
  · let sw : Fin 6 → Fin 6 := fun c => if c = 4 then 5 else if c = 5 then 4 else c
    have hsw_inv : ∀ c : Fin 6, sw (sw c) = c := fun c => by fin_cases c <;> decide
    have hsw_inj : Function.Injective sw := fun a b h => by have := congrArg sw h; rwa [hsw_inv, hsw_inv] at this
    refine close_H3_case2A_five_ord L L3 T hL3_eq hL3_card hsize hlin hcov hMcore hW12
      b₁ hb₁L hb₁L3 hb₁4 hT_eq hT3 hb3 hd4 (fun A => sw (c3 A))
      (fun A B hne hint => fun heq => hc3 A B hne hint (hsw_inj heq))
      (fun c => ?_) t₅ t₄ (by simp [sw, ht5c]) (by simp [sw, ht4c]) hP2b1 hm5_le hm4_le
      (fun ⟨h1, h2⟩ => hnot22 ⟨h2, h1⟩) (by omega) hfive
    have hfilt : (Finset.univ.filter fun A : ↑T => sw (c3 A) = c) = Finset.univ.filter fun A : ↑T => c3 A = sw c := by
      ext A; simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => by rw [← h, hsw_inv], fun h => by rw [h, hsw_inv]⟩
    rw [hfilt, hsz (sw c)]
    fin_cases c <;> decide


end E19H3Case2AFive

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro L L3 d ones hsize hlin hcov hMcore hL3 hW12 b hbL hb4 hb3 hd4
    c hc hsz t u ht hu hlow hdt hdu hnot hfive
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
  apply E19H3Case2AFive.close_H3_case2A_five L L3 (L3.erase b) rfl hL3 hsize hlin hcov
    hMcore hW12 b hbL hbL3 hb4 rfl hT3 hb3 hd4 c hc hsz t u ht hu hlow
  · simpa only [hfilter] using hdt
  · simpa only [hfilter] using hdu
  · simpa only [hfilter] using hnot
  · exact hfive
