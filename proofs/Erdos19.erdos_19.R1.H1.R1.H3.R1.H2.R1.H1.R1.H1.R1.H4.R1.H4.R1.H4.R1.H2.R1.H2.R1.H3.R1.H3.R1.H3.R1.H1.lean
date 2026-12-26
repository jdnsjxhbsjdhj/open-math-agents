import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1

/-! High degree-one counts in the singleton colors. -/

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
/- Proof of H3 Case 0 (`|P2 ∩ b₁| ≤ 1 ∧ d1_4 = 3 ∧ d1_5 ≤ 1`) via `allC0_ok` and `close_of_k7_iso_precover`. -/

open Finset
open scoped Classical
open E19H3Bal6Engine E19H3Proof E19H3SmallTables E19H3SmallCases

namespace E19H3Case0

private lemma c0_enc_b1_d2 (c : Fin 6) (hc : c ≠ 5) :
    let m := pow2 c.1
    let idx := match m with | 1 => 7 | 2 => 8 | 4 => 9 | 8 => 10 | 16 => 11 | _ => 7
    idx < 22 ∧ c0Type idx = (1, 2, m, 2) := by
  fin_cases c <;> first | exact absurd rfl hc | decide

private lemma c0_enc_out_d1 (c : Fin 6) (hc : c ≠ 5) :
    let m := pow2 c.1
    let idx := match m with | 1 => 2 | 2 => 3 | 4 => 4 | 8 => 5 | 16 => 6 | _ => 2
    idx < 22 ∧ c0Type idx = (0, 1, m, 3) := by
  fin_cases c <;> first | exact absurd rfl hc | decide

private lemma c0_enc_out_d2 (c d : Fin 6) (hcd : c ≠ d) (hc : c ≠ 5) (hd : d ≠ 5) :
    let m := pow2 c.1 + pow2 d.1
    let idx := match m with
      | 3 => 12 | 5 => 13 | 9 => 14 | 17 => 15 | 6 => 16
      | 10 => 17 | 18 => 18 | 12 => 19 | 20 => 20 | 24 => 21 | _ => 12
    idx < 22 ∧ c0Type idx = (0, 2, m, 2) := by
  fin_cases c <;> fin_cases d <;>
    first | exact absurd rfl hcd | exact absurd rfl hc | exact absurd rfl hd | decide

private lemma findB1D1_spec (i : ℕ) (xs : List ℕ) :
    (findB1D1 i xs = 99 ∧ ∀ k < xs.length, ¬ ((c0Type (xs.getD k 0)).1 = 1 ∧ (c0Type (xs.getD k 0)).2.1 = 1)) ∨
    (i ≤ findB1D1 i xs ∧ findB1D1 i xs < i + xs.length ∧
      (c0Type (xs.getD (findB1D1 i xs - i) 0)).1 = 1 ∧
      (c0Type (xs.getD (findB1D1 i xs - i) 0)).2.1 = 1) := by
  induction xs generalizing i with
  | nil => left; exact ⟨rfl, fun _ hk => by simp at hk⟩
  | cons x xs ih =>
    unfold findB1D1
    by_cases h11 : (c0Type x).1 = 1 ∧ (c0Type x).2.1 = 1
    · have hb : (Nat.beq (c0Type x).1 1 && Nat.beq (c0Type x).2.1 1) = true := by
        simp [h11]
      dsimp only; rw [if_pos hb]
      right; refine ⟨le_rfl, by simp, ?_, ?_⟩
      · simpa using h11.1
      · simpa using h11.2
    · have hb : (Nat.beq (c0Type x).1 1 && Nat.beq (c0Type x).2.1 1) = false := by
        cases hq : (Nat.beq (c0Type x).1 1 && Nat.beq (c0Type x).2.1 1)
        · rfl
        · exfalso; simp only [Bool.and_eq_true, Nat.beq_eq] at hq; exact h11 hq
      dsimp only; rw [if_neg (by simp [hb])]
      rcases ih (i + 1) with ⟨h99, hall⟩ | ⟨hle, hlt, h1, h2⟩
      · left; refine ⟨h99, fun k hk => ?_⟩
        cases k with
        | zero => simpa using h11
        | succ k' => exact hall k' (by simpa using hk)
      · right
        have hsub : findB1D1 (i + 1) xs - i = (findB1D1 (i + 1) xs - (i + 1)) + 1 := by omega
        refine ⟨by omega, by simp; omega, ?_, ?_⟩
        · rw [hsub]; simpa using h1
        · rw [hsub]; simpa using h2

private lemma buildC0Verts_go_eq (pid : ℕ) (sIdx : ℕ) (hasS : Bool) (start : ℕ) {n : ℕ} (f : Fin n → ℕ) :
    buildC0Verts.go pid sIdx hasS start (List.ofFn f) =
      List.ofFn fun i : Fin n =>
        let (ib, d, m, _) := c0Type (f i)
        (12 - 2 * d - ib, remapC0 pid m, (6 - 2 * d) - (if hasS && Nat.beq (start + i.1) sIdx then 1 else 0)) := by
  induction n generalizing start with
  | zero => simp [buildC0Verts.go]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, buildC0Verts.go]
    refine congrArg₂ List.cons ?_ ?_
    · have h0 : start + (0 : Fin (n + 1)).1 = start := Nat.add_zero start
      change (let (ib, d, m, _) := c0Type (f 0); (12 - 2 * d - ib, remapC0 pid m, (6 - 2 * d) - (if hasS && Nat.beq start sIdx then 1 else 0))) =
        (let (ib, d, m, _) := c0Type (f 0); (12 - 2 * d - ib, remapC0 pid m, (6 - 2 * d) - (if hasS && Nat.beq (start + (0 : Fin (n + 1)).1) sIdx then 1 else 0)))
      rw [h0]
    · rw [ih (start + 1) (fun i => f i.succ)]
      congr 1; funext i; dsimp only; rw [Fin.val_succ]
      have hadd : start + 1 + i.1 = start + (i.1 + 1) := by omega
      rw [hadd]

private lemma buildC0Verts_ofFn' (pid : ℕ) {n : ℕ} (f : Fin n → ℕ)
    (sIdx : ℕ) (hsIdx : sIdx = findB1D1 0 (List.ofFn f))
    (hasS : Bool) (hhasS : hasS = Nat.ble sIdx 10) :
    buildC0Verts pid (List.ofFn f) =
      [(10, 0, if hasS then 5 else 4), (10, 0, 5), (10, 0, 5)] ++
        (List.ofFn fun i : Fin n =>
          let (ib, d, m, _) := c0Type (f i)
          (12 - 2 * d - ib, remapC0 pid m, (6 - 2 * d) - (if hasS && Nat.beq i.1 sIdx then 1 else 0))) := by
  subst hhasS; subst hsIdx
  unfold buildC0Verts
  refine congrArg ([(10, 0, if Nat.ble (findB1D1 0 (List.ofFn f)) 10 then 5 else 4), (10, 0, 5), (10, 0, 5)] ++ ·) ?_
  simpa using buildC0Verts_go_eq pid (findB1D1 0 (List.ofFn f)) (Nat.ble (findB1D1 0 (List.ofFn f)) 10) 0 f

private lemma cntBitC0_ofFn (t : ℕ) {n : ℕ} (f : Fin n → ℕ) :
    cntBitC0 t (List.ofFn f) = (Finset.univ.filter fun i : Fin n => bOn (c0Type (f i)).2.2.1 t = true).card := by
  induction n with
  | zero => simp [cntBitC0]
  | succ n ih =>
    rw [List.ofFn_succ, cntBitC0, ih]
    conv_rhs => rw [Finset.card_filter, Fin.sum_univ_succ, ← Finset.card_filter]

private lemma mem_genC0_4 (cfg : List ℕ) (hlen : cfg.length ≤ 4) (hsort : cfg.Pairwise (· ≤ ·))
    (hlt : ∀ x ∈ cfg, x < 22)
    (htd : (cfg.map fun x => (c0Type x).2.2.2).sum ≤ 9)
    (hod : (cfg.map fun x => if (c0Type x).1 = 1 then 0 else (c0Type x).2.2.2).sum ≤ 6)
    (hnb : (cfg.map fun x => (c0Type x).1).sum ≤ 1)
    (hd0 : (cfg.map fun x => if (c0Type x).2.1 = 0 then 1 else 0).sum ≤ 1)
    (hd1c4 : (cfg.map fun x => if (c0Type x).1 = 0 ∧ (c0Type x).2.1 = 1 ∧ bOn (c0Type x).2.2.1 4 = true then 1 else 0).sum ≤ 1) :
    cfg ∈ genC0_4 0 0 0 0 0 0 := by
  rcases cfg with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩
  · exact List.mem_cons_self
  · rcases hca : c0Type a with ⟨iba, da, ma, dfa⟩
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hca] at htd hod hnb hd0 hd1c4
    exact List.mem_cons_of_mem _ (mem_genC0Step genC0_3 0 0 0 0 0 0 22 a [] (Nat.zero_le _) (hlt a List.mem_cons_self)
      (by simp only [hca]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩) (by simp only [hca]; exact List.mem_cons_self))
  · rcases hca : c0Type a with ⟨iba, da, ma, dfa⟩
    rcases hcb : c0Type b with ⟨ibb, db, mb, dfb⟩
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hca, hcb] at htd hod hnb hd0 hd1c4
    have hab : a ≤ b := (List.pairwise_cons.mp hsort).1 b List.mem_cons_self
    have ha : a < 22 := hlt a List.mem_cons_self
    have hb : b < 22 := hlt b (List.mem_cons_of_mem _ List.mem_cons_self)
    refine List.mem_cons_of_mem _ (mem_genC0Step genC0_3 0 0 0 0 0 0 22 a [b] (Nat.zero_le _) ha
      (by simp only [hca]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩) ?_)
    simp only [hca]
    exact List.mem_cons_of_mem _ (mem_genC0Step genC0_2 a _ _ _ _ _ (22 - a) b [] hab (by omega)
      (by simp only [hcb]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩) (by simp only [hcb]; exact List.mem_cons_self))
  · rcases hca : c0Type a with ⟨iba, da, ma, dfa⟩
    rcases hcb : c0Type b with ⟨ibb, db, mb, dfb⟩
    rcases hcc : c0Type c with ⟨ibc, dc, mc, dfc⟩
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hca, hcb, hcc] at htd hod hnb hd0 hd1c4
    obtain ⟨habc, hbc⟩ := List.pairwise_cons.mp hsort
    have hab : a ≤ b := habc b List.mem_cons_self
    have hbc' : b ≤ c := (List.pairwise_cons.mp hbc).1 c List.mem_cons_self
    have ha : a < 22 := hlt a List.mem_cons_self
    have hb : b < 22 := hlt b (List.mem_cons_of_mem _ List.mem_cons_self)
    have hc : c < 22 := hlt c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    refine List.mem_cons_of_mem _ (mem_genC0Step genC0_3 0 0 0 0 0 0 22 a [b, c] (Nat.zero_le _) ha
      (by simp only [hca]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩) ?_)
    simp only [hca]
    refine List.mem_cons_of_mem _ (mem_genC0Step genC0_2 a _ _ _ _ _ (22 - a) b [c] hab (by omega)
      (by simp only [hcb]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩) ?_)
    simp only [hcb]
    exact List.mem_cons_of_mem _ (mem_genC0Step genC0_1 b _ _ _ _ _ (22 - b) c [] hbc' (by omega)
      (by simp only [hcc]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩) (by simp only [hcc]; exact List.mem_cons_self))
  · rcases hca : c0Type a with ⟨iba, da, ma, dfa⟩
    rcases hcb : c0Type b with ⟨ibb, db, mb, dfb⟩
    rcases hcc : c0Type c with ⟨ibc, dc, mc, dfc⟩
    rcases hcd0 : c0Type d with ⟨ibd, dd, md, dfd⟩
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hca, hcb, hcc, hcd0] at htd hod hnb hd0 hd1c4
    obtain ⟨habcd, hbcd⟩ := List.pairwise_cons.mp hsort
    obtain ⟨hbc', hcd⟩ := List.pairwise_cons.mp hbcd
    have hab : a ≤ b := habcd b List.mem_cons_self
    have hbc : b ≤ c := hbc' c List.mem_cons_self
    have hcd' : c ≤ d := (List.pairwise_cons.mp hcd).1 d List.mem_cons_self
    have ha : a < 22 := hlt a List.mem_cons_self
    have hb : b < 22 := hlt b (List.mem_cons_of_mem _ List.mem_cons_self)
    have hc : c < 22 := hlt c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hd : d < 22 := hlt d (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    refine List.mem_cons_of_mem _ (mem_genC0Step genC0_3 0 0 0 0 0 0 22 a [b, c, d] (Nat.zero_le _) ha
      (by simp only [hca]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩) ?_)
    simp only [hca]
    refine List.mem_cons_of_mem _ (mem_genC0Step genC0_2 a _ _ _ _ _ (22 - a) b [c, d] hab (by omega)
      (by simp only [hcb]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩) ?_)
    simp only [hcb]
    refine List.mem_cons_of_mem _ (mem_genC0Step genC0_1 b _ _ _ _ _ (22 - b) c [d] hbc (by omega)
      (by simp only [hcc]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩) ?_)
    simp only [hcc]
    exact List.mem_cons_of_mem _ (mem_genC0Step genC0_0 c _ _ _ _ _ (22 - c) d [] hcd' (by omega)
      (by simp only [hcd0]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩) (by simp only [hcd0]; exact List.mem_cons_self))
  · simp at hlen; omega

/-- Factor out Case 0's 7-coloring (`0..3` sorted on `Fin 4`, `4 = t₅`, `5 = ∅`, `6 = {b₁, t₄}`). -/
lemma exists_case0_coloring (L3 T : Finset (Finset (Fin 13)))
    (b₁ : Finset (Fin 13)) (hb₁L3 : b₁ ∈ L3) (hT_eq : T = L3.erase b₁)
    (hT3 : ∀ A ∈ T, A.card = 3)
    (c3 : ↑T → Fin 6)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hsz : ∀ c : Fin 6, (Finset.univ.filter fun A : ↑T => c3 A = c).card =
      if c.val < 4 then 2 else 1)
    (t₄ t₅ : ↑T) (ht4c : c3 t₄ = 4) (ht5c : c3 t₅ = 5)
    (ht4_disj : Disjoint t₄.1 b₁)
    (U : Finset (Fin 13)) :
    ∃ c7 : ↑L3 → Fin 7,
      (∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c7 A ≠ c7 B) ∧
      (∀ A : ↑L3, c7 A = 6 ↔ A.1 = b₁ ∨ A.1 = t₄.1) ∧
      (∀ A : ↑L3, c7 A ≠ 5) ∧
      (∀ A : ↑L3, c7 A = 4 ↔ A.1 = t₅.1) ∧
      (∀ c : Fin 6, ((Finset.univ.filter fun A : ↑L3 => c7 A = ⟨c.1, by omega⟩).biUnion (·.1)).card ≤
        match c.1 with | 4 => 3 | 5 => 0 | _ => 6) ∧
      Monotone (fun c : Fin 4 =>
        (U.filter fun v => v ∈ (Finset.univ.filter fun A : ↑L3 => c7 A = ⟨c.1, by omega⟩).biUnion (·.1)).card) := by
  have hmemT : ∀ {A : ↑L3}, A.1 ≠ b₁ → A.1 ∈ T := fun {A} hne => by
    rw [hT_eq]; exact mem_erase.mpr ⟨hne, A.2⟩
  have hne_b1 : ∀ A : ↑T, A.1 ≠ b₁ := fun A => (mem_erase.mp (by rw [← hT_eq]; exact A.2)).1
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
  let Sraw : Fin 4 → Finset (Fin 13) := fun c =>
    (Finset.univ.filter fun A : ↑T => c3 A = ⟨c.1, by omega⟩).biUnion (·.1)
  obtain ⟨σ, hσ_mono⟩ := exists_monotone_perm 4 (fun c : Fin 4 => (U.filter fun v => v ∈ Sraw c).card)
  let c7 : ↑L3 → Fin 7 := fun A =>
    if hAb : A.1 = b₁ then 6
    else
      let AT : ↑T := ⟨A.1, hmemT hAb⟩
      let col := c3 AT
      if hlt : col.1 < 4 then ⟨(σ.symm ⟨col.1, hlt⟩).1, by omega⟩
      else if col = 4 then 6
      else 4
  have hS_eq4 : ∀ c : Fin 4,
      (Finset.univ.filter fun A : ↑L3 => c7 A = ⟨c.1, by omega⟩).biUnion (·.1) = Sraw (σ c) := by
    intro c; ext v
    simp only [Sraw, mem_biUnion, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨A, hcA, hvA⟩
      by_cases hAb : A.1 = b₁
      · simp only [c7, dif_pos hAb] at hcA; have := congrArg Fin.val hcA; dsimp at this; omega
      · simp only [c7, dif_neg hAb] at hcA
        by_cases hlt : (c3 ⟨A.1, hmemT hAb⟩).1 < 4
        · simp only [dif_pos hlt] at hcA
          have hσ : σ.symm ⟨(c3 ⟨A.1, hmemT hAb⟩).1, hlt⟩ = c := Fin.ext (congrArg (Fin.val : Fin 7 → ℕ) hcA)
          have heq : (⟨(c3 ⟨A.1, hmemT hAb⟩).1, hlt⟩ : Fin 4) = σ c := (Equiv.symm_apply_eq σ).mp hσ
          exact ⟨⟨A.1, hmemT hAb⟩, Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) heq), hvA⟩
        · simp only [dif_neg hlt] at hcA
          split_ifs at hcA <;> (have := congrArg (Fin.val : Fin 7 → ℕ) hcA; dsimp at this; omega)
    · rintro ⟨AT, hAT, hvA⟩
      have hAb : AT.1 ≠ b₁ := hne_b1 AT
      have hlt : (c3 AT).1 < 4 := by rw [hAT]; exact (σ c).2
      refine ⟨⟨AT.1, (hT_eq ▸ AT.2 |> erase_subset b₁ L3)⟩, ?_, hvA⟩
      simp only [c7, dif_neg hAb, dif_pos hlt]
      have h4 : (⟨(c3 AT).1, hlt⟩ : Fin 4) = σ c := Fin.ext (congrArg (Fin.val : Fin 6 → ℕ) hAT)
      exact Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) ((Equiv.symm_apply_eq σ).mpr h4))
  refine ⟨c7, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A B hAB hinter heq
    by_cases hAb : A.1 = b₁ <;> by_cases hBb : B.1 = b₁
    · exact hAB (Subtype.ext (hAb.trans hBb.symm))
    · simp only [c7, dif_pos hAb, dif_neg hBb] at heq
      by_cases hlt : (c3 ⟨B.1, hmemT hBb⟩).1 < 4
      · simp only [dif_pos hlt] at heq; have := congrArg Fin.val heq; dsimp at this; omega
      · simp only [dif_neg hlt] at heq
        split_ifs at heq with h4
        · have hBt4 : B.1 = t₄.1 := congrArg Subtype.val (ht4_uniq ⟨B.1, hmemT hBb⟩ h4)
          rw [hAb, hBt4] at hinter
          exact not_nonempty_iff_eq_empty.mpr (Finset.disjoint_iff_inter_eq_empty.mp ht4_disj.symm) hinter
        · have := congrArg Fin.val heq; dsimp at this; omega
    · simp only [c7, dif_neg hAb, dif_pos hBb] at heq
      by_cases hlt : (c3 ⟨A.1, hmemT hAb⟩).1 < 4
      · simp only [dif_pos hlt] at heq; have := congrArg Fin.val heq; dsimp at this; omega
      · simp only [dif_neg hlt] at heq
        split_ifs at heq with h4
        · have hAt4 : A.1 = t₄.1 := congrArg Subtype.val (ht4_uniq ⟨A.1, hmemT hAb⟩ h4)
          rw [hAt4, hBb] at hinter
          exact not_nonempty_iff_eq_empty.mpr (Finset.disjoint_iff_inter_eq_empty.mp ht4_disj) hinter
        · have := congrArg Fin.val heq; dsimp at this; omega
    · let AT : ↑T := ⟨A.1, hmemT hAb⟩
      let BT : ↑T := ⟨B.1, hmemT hBb⟩
      have hne3 : c3 AT ≠ c3 BT := hc3 AT BT (fun h => hAB (Subtype.ext (congrArg (Subtype.val : ↑T → Finset (Fin 13)) h))) hinter
      simp only [c7, dif_neg hAb, dif_neg hBb] at heq
      change (if hlt : (c3 AT).1 < 4 then (⟨(σ.symm ⟨(c3 AT).1, hlt⟩).1, by omega⟩ : Fin 7) else if c3 AT = 4 then 6 else 4) =
        (if hlt : (c3 BT).1 < 4 then (⟨(σ.symm ⟨(c3 BT).1, hlt⟩).1, by omega⟩ : Fin 7) else if c3 BT = 4 then 6 else 4) at heq
      by_cases ha4 : (c3 AT).1 < 4 <;> by_cases hb4 : (c3 BT).1 < 4
      · simp only [dif_pos ha4, dif_pos hb4] at heq
        have hσ : σ.symm ⟨(c3 AT).1, ha4⟩ = σ.symm ⟨(c3 BT).1, hb4⟩ := Fin.ext (congrArg (Fin.val : Fin 7 → ℕ) heq)
        exact hne3 (Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) (σ.symm.injective hσ)))
      · simp only [dif_pos ha4, dif_neg hb4] at heq
        split_ifs at heq <;> (have := congrArg (Fin.val : Fin 7 → ℕ) heq; dsimp at this; omega)
      · simp only [dif_neg ha4, dif_pos hb4] at heq
        split_ifs at heq <;> (have := congrArg (Fin.val : Fin 7 → ℕ) heq; dsimp at this; omega)
      · simp only [dif_neg ha4, dif_neg hb4] at heq
        have ha45 : c3 AT = 4 ∨ c3 AT = 5 := by have := (c3 AT).2; rcases show (c3 AT).1 = 4 ∨ (c3 AT).1 = 5 by omega with h | h <;> [left; right] <;> exact Fin.ext h
        have hb45 : c3 BT = 4 ∨ c3 BT = 5 := by have := (c3 BT).2; rcases show (c3 BT).1 = 4 ∨ (c3 BT).1 = 5 by omega with h | h <;> [left; right] <;> exact Fin.ext h
        rcases ha45 with hA | hA <;> rcases hb45 with hB | hB
        · exact hne3 (hA.trans hB.symm)
        · rw [hA, hB] at heq; exact absurd heq (by decide)
        · rw [hA, hB] at heq; exact absurd heq (by decide)
        · exact hne3 (hA.trans hB.symm)
  · intro A
    by_cases hAb : A.1 = b₁
    · simp [c7, hAb]
    · simp only [c7, dif_neg hAb, hAb, false_or]
      by_cases hlt : (c3 ⟨A.1, hmemT hAb⟩).1 < 4
      · simp only [dif_pos hlt]
        constructor
        · intro h; have := congrArg Fin.val h; dsimp at this; omega
        · intro h; have hAT : (⟨A.1, hmemT hAb⟩ : ↑T) = t₄ := Subtype.ext h
          rw [hAT, ht4c] at hlt; omega
      · simp only [dif_neg hlt]
        split_ifs with h4
        · exact ⟨fun _ => congrArg Subtype.val (ht4_uniq _ h4), fun _ => rfl⟩
        · constructor
          · intro h; exact absurd h (by decide)
          · intro h; have hAT : (⟨A.1, hmemT hAb⟩ : ↑T) = t₄ := Subtype.ext h
            exact absurd (hAT ▸ ht4c) h4
  · intro A h5
    by_cases hAb : A.1 = b₁
    · simp only [c7, dif_pos hAb] at h5; exact absurd h5 (by decide)
    · simp only [c7, dif_neg hAb] at h5
      by_cases hlt : (c3 ⟨A.1, hmemT hAb⟩).1 < 4
      · simp only [dif_pos hlt] at h5; have := congrArg Fin.val h5; dsimp at this; omega
      · simp only [dif_neg hlt] at h5
        split_ifs at h5 <;> exact absurd h5 (by decide)
  · intro A
    by_cases hAb : A.1 = b₁
    · simp only [c7, dif_pos hAb]
      exact ⟨fun h => absurd h (by decide), fun h => absurd (hAb.symm.trans h) (hne_b1 t₄ |> fun _ => (hne_b1 t₅).symm)⟩
    · simp only [c7, dif_neg hAb]
      by_cases hlt : (c3 ⟨A.1, hmemT hAb⟩).1 < 4
      · simp only [dif_pos hlt]
        constructor
        · intro h; have := congrArg Fin.val h; dsimp at this; omega
        · intro h; have hAT : (⟨A.1, hmemT hAb⟩ : ↑T) = t₅ := Subtype.ext h
          rw [hAT, ht5c] at hlt; omega
      · simp only [dif_neg hlt]
        split_ifs with h4
        · constructor
          · intro h; exact absurd h (by decide)
          · intro h; have hAT : (⟨A.1, hmemT hAb⟩ : ↑T) = t₅ := Subtype.ext h
            rw [hAT, ht5c] at h4; exact absurd h4 (by decide)
        · have h5 : c3 ⟨A.1, hmemT hAb⟩ = 5 := by
            have hlt6 := (c3 ⟨A.1, hmemT hAb⟩).2
            have hne4 : (c3 ⟨A.1, hmemT hAb⟩).1 ≠ 4 := fun hv => h4 (Fin.ext hv)
            exact Fin.ext (by omega)
          exact ⟨fun _ => congrArg Subtype.val (ht5_uniq _ h5), fun _ => rfl⟩
  · intro c
    by_cases hc4 : c.1 < 4
    · have hle : ((Finset.univ.filter fun A : ↑L3 => c7 A = ⟨c.1, by omega⟩).biUnion (·.1)).card ≤ 6 := by
        rw [hS_eq4 ⟨c.1, hc4⟩]; dsimp only [Sraw]
        calc ((Finset.univ.filter fun A : ↑T => c3 A = ⟨(σ ⟨c.1, hc4⟩).1, by omega⟩).biUnion (·.1)).card
            ≤ ∑ A ∈ Finset.univ.filter (fun A : ↑T => c3 A = ⟨(σ ⟨c.1, hc4⟩).1, by omega⟩), A.1.card := card_biUnion_le
          _ = 3 * (Finset.univ.filter fun A : ↑T => c3 A = ⟨(σ ⟨c.1, hc4⟩).1, by omega⟩).card := by
              rw [Finset.sum_congr rfl fun A _ => hT3 A.1 A.2, Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ 6 := by have h := hsz ⟨(σ ⟨c.1, hc4⟩).1, by omega⟩; simp only [(σ ⟨c.1, hc4⟩).2, ↓reduceIte] at h; omega
      have hmatch : (match c.1 with | 4 => 3 | 5 => 0 | _ => 6) = 6 := by
        have := c.2; rcases show c.1 = 0 ∨ c.1 = 1 ∨ c.1 = 2 ∨ c.1 = 3 by omega with h | h | h | h <;> (rw [h]; rfl)
      rw [hmatch]; exact hle
    · have hc45 : c.1 = 4 ∨ c.1 = 5 := by have := c.2; omega
      rcases hc45 with h4 | h5
      · have hceq : (⟨c.1, by omega⟩ : Fin 7) = 4 := Fin.ext h4
        rw [hceq, h4]
        have hsub : (Finset.univ.filter fun A : ↑L3 => c7 A = 4).biUnion (·.1) ⊆ t₅.1 := by
          intro v hv; obtain ⟨A, hcA, hvA⟩ := mem_biUnion.mp hv
          have hc4' : c7 A = 4 := (mem_filter.mp hcA).2
          by_cases hAb : A.1 = b₁
          · simp only [c7, dif_pos hAb] at hc4'; exact absurd hc4' (by decide)
          · simp only [c7, dif_neg hAb] at hc4'
            by_cases hlt : (c3 ⟨A.1, hmemT hAb⟩).1 < 4
            · simp only [dif_pos hlt] at hc4'; have := congrArg (Fin.val : Fin 7 → ℕ) hc4'; dsimp at this; omega
            · simp only [dif_neg hlt] at hc4'
              split_ifs at hc4' with h4''
              · exact absurd hc4' (by decide)
              · have h5' : c3 ⟨A.1, hmemT hAb⟩ = 5 := by
                  have hlt6 := (c3 ⟨A.1, hmemT hAb⟩).2
                  exact Fin.ext (by have : (c3 ⟨A.1, hmemT hAb⟩).1 ≠ 4 := fun hv => h4'' (Fin.ext hv); omega)
                rw [congrArg Subtype.val (ht5_uniq _ h5')] at hvA; exact hvA
        exact (card_le_card hsub).trans (le_of_eq (hT3 t₅.1 t₅.2))
      · have hceq : (⟨c.1, by omega⟩ : Fin 7) = 5 := Fin.ext h5
        rw [hceq, h5]
        have hemp : (Finset.univ.filter fun A : ↑L3 => c7 A = 5) = ∅ := by
          rw [eq_empty_iff_forall_notMem]; intro A hA
          have hc5 : c7 A = 5 := (mem_filter.mp hA).2
          by_cases hAb : A.1 = b₁
          · simp only [c7, dif_pos hAb] at hc5; exact absurd hc5 (by decide)
          · simp only [c7, dif_neg hAb] at hc5
            by_cases hlt : (c3 ⟨A.1, hmemT hAb⟩).1 < 4
            · simp only [dif_pos hlt] at hc5; have := congrArg (Fin.val : Fin 7 → ℕ) hc5; dsimp at this; omega
            · simp only [dif_neg hlt] at hc5; split_ifs at hc5 <;> exact absurd hc5 (by decide)
        rw [hemp]; simp
  · intro i j hij
    simpa only [hS_eq4 i, hS_eq4 j] using hσ_mono i j hij

set_option maxHeartbeats 800000 in
/-- Close Case 0 (`|P2 ∩ b₁| ≤ 1 ∧ d1_4 = 3 ∧ d1_5 ≤ 1`) via `allC0_ok` and `close_of_k7_iso_precover`. -/
theorem close_H3_case0_le1 (L L3 T : Finset (Finset (Fin 13)))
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
    (hL3 : L3.card = 11)
    (hW12 : 12 ≤ (L3.biUnion id).card)
    (b₁ : Finset (Fin 13)) (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hT_eq : T = L3.erase b₁)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (hd4 : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 4)
    (c3 : ↑T → Fin 6)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hsz : ∀ c : Fin 6, (Finset.univ.filter fun A : ↑T => c3 A = c).card =
      if c.val < 4 then 2 else 1)
    (t₄ t₅ : ↑T) (ht4c : c3 t₄ = 4) (ht5c : c3 t₅ = 5)
    (hb1_le1 : (b₁.filter fun v => (L3.filter fun b => v ∈ b).card ≤ 2).card ≤ 1)
    (hd1_4 : 3 ≤ (t₄.1.filter fun v => (L3.filter fun b => v ∈ b).card = 1).card)
    (hd1_5 : (t₅.1.filter fun v => (L3.filter fun b => v ∈ b).card = 1).card ≤ 1) :
    False := by
  let d3 (v : Fin 13) := (L3.filter fun b => v ∈ b).card
  have hb₁L3 : b₁ ∈ L3 := by rw [hL3_eq]; exact mem_filter.mpr ⟨hb₁L, by omega⟩
  have hT_sub : T ⊆ L3 := by rw [hT_eq]; exact erase_subset b₁ L3
  have hTcard : T.card = 10 := by rw [hT_eq, card_erase_of_mem hb₁L3, hL3]
  have hT3 : ∀ A ∈ T, A.card = 3 := fun A hA => by
    rw [hT_eq] at hA; obtain ⟨hne, hL3A⟩ := mem_erase.mp hA
    rw [hL3_eq] at hL3A; obtain ⟨hLA, h3A⟩ := mem_filter.mp hL3A
    have := hb3 A hLA hne; omega
  have hne_b1 : ∀ A : ↑T, A.1 ≠ b₁ := fun A => (mem_erase.mp (by rw [← hT_eq]; exact A.2)).1
  have ht4_card : t₄.1.card = 3 := hT3 t₄.1 t₄.2
  have ht4_all1 : ∀ v ∈ t₄.1, d3 v = 1 := by
    have hfilt : t₄.1.filter (fun v => d3 v = 1) = t₄.1 :=
      eq_of_subset_of_card_le (filter_subset _ _) (by change 3 ≤ (t₄.1.filter fun v => d3 v = 1).card at hd1_4; omega)
    intro v hv; rw [← hfilt] at hv; exact (mem_filter.mp hv).2
  have ht4_uniq : ∀ v ∈ t₄.1, ∀ B : ↑L3, v ∈ B.1 → B.1 = t₄.1 := by
    intro v hv B hvB
    by_contra hne
    have hsub : ({t₄.1, B.1} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b := by
      intro b hb; simp only [mem_insert, mem_singleton] at hb
      rcases hb with rfl | rfl
      · exact mem_filter.mpr ⟨hT_sub t₄.2, hv⟩
      · exact mem_filter.mpr ⟨B.2, hvB⟩
    have := card_le_card hsub; rw [card_pair (Ne.symm hne)] at this
    have h1 := ht4_all1 v hv; change (L3.filter fun b => v ∈ b).card = 1 at h1; omega
  have ht4_disj_b1 : Disjoint t₄.1 b₁ := disjoint_left.mpr fun v hv hvb =>
    hne_b1 t₄ (ht4_uniq v hv ⟨b₁, hb₁L3⟩ hvb).symm
  have hsum_def : ∑ v : Fin 13, (4 - d3 v) = 18 := by
    have h := sum_deficit_H3 L (by rwa [← hL3_eq]) b₁ hb₁L hb₁4 hb3 (by simpa [← hL3_eq] using hd4)
    simpa [d3, hL3_eq] using h
  have hb1_def : 3 ≤ ∑ v ∈ b₁, (4 - d3 v) := by
    have h := b1_deficit_ge L hlin b₁ hb₁L hb₁4 (by simpa [← hL3_eq] using hd4) (by rw [← hL3_eq, ← hT_eq]; omega)
    dsimp only at h; rw [← hL3_eq, ← hT_eq] at h
    have ht4m : t₄.1 ∈ T.filter fun A => Disjoint b₁ A := mem_filter.mpr ⟨t₄.2, ht4_disj_b1.symm⟩
    have hpos : 1 ≤ (T.filter fun A => Disjoint b₁ A).card := card_pos.mpr ⟨t₄.1, ht4m⟩
    change (T.filter fun A => Disjoint b₁ A).card + (12 - T.card) ≤ ∑ v ∈ b₁, (4 - d3 v) at h
    omega
  have hd0_le1 : (Finset.univ.filter fun v : Fin 13 => d3 v = 0).card ≤ 1 := by
    have hcomp : Finset.univ.filter (fun v : Fin 13 => d3 v = 0) ⊆ Finset.univ \ L3.biUnion id := by
      intro v hv; rw [mem_sdiff]; refine ⟨mem_univ v, fun hmem => ?_⟩
      obtain ⟨b, hbL3, hvb⟩ := mem_biUnion.mp hmem
      have hpos : 0 < d3 v := card_pos.mpr ⟨b, mem_filter.mpr ⟨hbL3, hvb⟩⟩
      have := (mem_filter.mp hv).2; omega
    have hle := card_le_card hcomp
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin] at hle; omega
  obtain ⟨a₁, a₂, a₃, ha12, ha13, ha23, ht4_eq⟩ := card_eq_three.mp ht4_card
  let U : Finset (Fin 13) := (Finset.univ \ t₄.1).filter fun v => d3 v ≤ 2
  obtain ⟨c7, hc7_proper, hc7_6, hc7_ne5, hc7_4, hS6_sz, hS6_mono⟩ :=
    exists_case0_coloring L3 T b₁ hb₁L3 hT_eq hT3 c3 hc3 hsz t₄ t₅ ht4c ht5c ht4_disj_b1 U
  let S7 : Fin 7 → Finset (Fin 13) := fun c => (Finset.univ.filter fun A : ↑L3 => c7 A = c).biUnion (·.1)
  let S6 : Fin 6 → Finset (Fin 13) := fun c => S7 ⟨c.1, by omega⟩
  have hS6_empty5 : S6 5 = ∅ := by
    rw [eq_empty_iff_forall_notMem]; intro v hv
    obtain ⟨A, hcA, _⟩ := mem_biUnion.mp hv
    exact hc7_ne5 A (mem_filter.mp hcA).2
  have hS7_6 : ∀ v : Fin 13, v ∈ S7 6 ↔ v ∈ b₁ ∨ v ∈ t₄.1 := by
    intro v; simp only [S7, mem_biUnion, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨A, hcA, hvA⟩; rcases (hc7_6 A).mp hcA with h | h <;> rw [h] at hvA <;> [left; right] <;> exact hvA
    · rintro (hb | ht)
      · exact ⟨⟨b₁, hb₁L3⟩, (hc7_6 _).mpr (Or.inl rfl), hb⟩
      · exact ⟨⟨t₄.1, hT_sub t₄.2⟩, (hc7_6 _).mpr (Or.inr rfl), ht⟩
  have hS6_4 : ∀ v : Fin 13, v ∈ S6 4 ↔ v ∈ t₅.1 := by
    intro v; simp only [S6, S7, mem_biUnion, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨A, hcA, hvA⟩; rw [(hc7_4 A).mp hcA] at hvA; exact hvA
    · intro hv; exact ⟨⟨t₅.1, hT_sub t₅.2⟩, (hc7_4 _).mpr rfl, hv⟩
  have ht4_def : ∑ v ∈ t₄.1, (4 - d3 v) = 9 := by
    rw [Finset.sum_congr rfl (fun v hv => show 4 - d3 v = 3 by have := ht4_all1 v hv; omega), Finset.sum_const, ht4_card]; rfl
  have hU_td : ∑ v ∈ U, (4 - d3 v) ≤ 9 := by
    have hdisj : Disjoint t₄.1 U := disjoint_left.mpr fun v hv hU => (mem_sdiff.mp (mem_filter.mp hU).1).2 hv
    have hle := Finset.sum_le_sum_of_subset (f := fun v => 4 - d3 v) (subset_univ (t₄.1 ∪ U))
    rw [Finset.sum_union hdisj, ht4_def, hsum_def] at hle; omega
  have hU_od : ∑ v ∈ U, (if v ∈ b₁ then 0 else 4 - d3 v) ≤ 6 := by
    have hsub : t₄.1 ∪ (U \ b₁) ⊆ Finset.univ \ b₁ := by
      intro v hv; rw [mem_sdiff]; refine ⟨mem_univ v, ?_⟩
      rcases mem_union.mp hv with ht | hUb
      · exact disjoint_left.mp ht4_disj_b1 ht
      · exact (mem_sdiff.mp hUb).2
    have hdisj : Disjoint t₄.1 (U \ b₁) := disjoint_left.mpr fun v hv hUb =>
      (mem_sdiff.mp (mem_filter.mp (mem_sdiff.mp hUb).1).1).2 hv
    have hle := Finset.sum_le_sum_of_subset (f := fun v => 4 - d3 v) hsub
    rw [Finset.sum_union hdisj, ht4_def] at hle
    have hcomp : ∑ v ∈ Finset.univ \ b₁, (4 - d3 v) + ∑ v ∈ b₁, (4 - d3 v) = 18 := by
      rw [← Finset.sum_union disjoint_sdiff_self_left, sdiff_union_of_subset (subset_univ b₁), hsum_def]
    have hsum_ub : ∑ v ∈ U, (if v ∈ b₁ then 0 else 4 - d3 v) = ∑ v ∈ U \ b₁, (4 - d3 v) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]; congr 1; ext v; simp [mem_sdiff, mem_filter]
    omega
  have hU_card_le4 : U.card ≤ 4 := by
    have h2 : 2 * U.card ≤ ∑ v ∈ U, (4 - d3 v) := by
      have hge : ∀ v ∈ U, 2 ≤ 4 - d3 v := fun v hv => by have := (mem_filter.mp hv).2; omega
      calc 2 * U.card = ∑ _v ∈ U, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ U, (4 - d3 v) := Finset.sum_le_sum hge
    omega
  -- Encode each v ∈ U into c0Type index 0..21:
  let enc0 (v : Fin 13) : ℕ :=
    if v ∈ b₁ then
      if d3 v = 1 then 1
      else match maskOf S6 v with | 1 => 7 | 2 => 8 | 4 => 9 | 8 => 10 | 16 => 11 | _ => 7
    else if d3 v = 0 then 0
    else if d3 v = 1 then
      match maskOf S6 v with | 1 => 2 | 2 => 3 | 4 => 4 | 8 => 5 | 16 => 6 | _ => 2
    else
      match maskOf S6 v with
      | 3 => 12 | 5 => 13 | 9 => 14 | 17 => 15 | 6 => 16
      | 10 => 17 | 18 => 18 | 12 => 19 | 20 => 20 | 24 => 21 | _ => 12
  have henc0_spec : ∀ v ∈ U,
      enc0 v < 22 ∧ c0Type (enc0 v) = (if v ∈ b₁ then 1 else 0, d3 v, maskOf S6 v, 4 - d3 v) := by
    intro v hv
    have hvnt4 : v ∉ t₄.1 := (mem_sdiff.mp (mem_filter.mp hv).1).2
    have hle2 : d3 v ≤ 2 := (mem_filter.mp hv).2
    have hcols7 : (Finset.univ.filter fun c : Fin 7 => v ∈ S7 c).card = d3 v :=
      card_colors_eq_d3 L3 c7 hc7_proper v
    have hnot5 : v ∉ S6 5 := by rw [hS6_empty5]; exact notMem_empty v
    have hcols6 : (Finset.univ.filter fun c : Fin 6 => v ∈ S6 c).card + (if v ∈ b₁ then 1 else 0) = d3 v := by
      have h6mem : v ∈ S7 6 ↔ v ∈ b₁ := by rw [hS7_6]; simp [hvnt4]
      have hsplit : (Finset.univ.filter fun c : Fin 7 => v ∈ S7 c).card =
          (Finset.univ.filter fun c : Fin 6 => v ∈ S6 c).card + (if v ∈ S7 6 then 1 else 0) := by
        rw [Finset.card_filter, Fin.sum_univ_castSucc, ← Finset.card_filter]; rfl
      rw [hsplit] at hcols7; simp only [h6mem] at hcols7; exact hcols7
    by_cases hvb : v ∈ b₁
    · have hd1ge : 1 ≤ d3 v := card_pos.mpr ⟨b₁, mem_filter.mpr ⟨hb₁L3, hvb⟩⟩
      have hd12 : d3 v = 1 ∨ d3 v = 2 := by omega
      rcases hd12 with h1 | h2
      · have hf : Finset.univ.filter (fun c : Fin 6 => v ∈ S6 c) = ∅ :=
          card_eq_zero.mp (by simp only [hvb, ↓reduceIte] at hcols6; omega)
        have hm : maskOf S6 v = 0 := maskOf_eq_zero S6 v hf
        simp [enc0, hvb, h1, hm, c0Type]
      · have hcard1 : (Finset.univ.filter fun c : Fin 6 => v ∈ S6 c).card = 1 := by
          simp only [hvb, ↓reduceIte] at hcols6; omega
        obtain ⟨c, hc⟩ := card_eq_one.mp hcard1
        have hc5 : c ≠ 5 := fun h => hnot5 (mem_filter.mp (show (5 : Fin 6) ∈ Finset.univ.filter fun t => v ∈ S6 t by rw [hc, h]; exact mem_singleton_self _)).2
        have hm : maskOf S6 v = pow2 c.1 := maskOf_eq_pow2 S6 v c hc
        simpa [enc0, hvb, h2, hm] using c0_enc_b1_d2 c hc5
    · have hcard6 : (Finset.univ.filter fun c : Fin 6 => v ∈ S6 c).card = d3 v := by
        simp only [hvb, ↓reduceIte, add_zero] at hcols6; exact hcols6
      have hd012 : d3 v = 0 ∨ d3 v = 1 ∨ d3 v = 2 := by omega
      rcases hd012 with h0 | h1 | h2
      · have hf : Finset.univ.filter (fun c : Fin 6 => v ∈ S6 c) = ∅ := card_eq_zero.mp (by omega)
        have hm : maskOf S6 v = 0 := maskOf_eq_zero S6 v hf
        simp [enc0, hvb, h0, hm, c0Type]
      · obtain ⟨c, hc⟩ := card_eq_one.mp (by omega : (Finset.univ.filter fun c : Fin 6 => v ∈ S6 c).card = 1)
        have hc5 : c ≠ 5 := fun h => hnot5 (mem_filter.mp (show (5 : Fin 6) ∈ Finset.univ.filter fun t => v ∈ S6 t by rw [hc, h]; exact mem_singleton_self _)).2
        have hm : maskOf S6 v = pow2 c.1 := maskOf_eq_pow2 S6 v c hc
        simpa [enc0, hvb, h1, hm] using c0_enc_out_d1 c hc5
      · obtain ⟨c, d, hcd, hset⟩ := card_eq_two.mp (by omega : (Finset.univ.filter fun c : Fin 6 => v ∈ S6 c).card = 2)
        have hc5 : c ≠ 5 := fun h => hnot5 (mem_filter.mp (show (5 : Fin 6) ∈ Finset.univ.filter fun t => v ∈ S6 t by rw [hset, h]; simp)).2
        have hd5 : d ≠ 5 := fun h => hnot5 (mem_filter.mp (show (5 : Fin 6) ∈ Finset.univ.filter fun t => v ∈ S6 t by rw [hset, h]; simp)).2
        have hm : maskOf S6 v = pow2 c.1 + pow2 d.1 := maskOf_eq_add_pow2 S6 v c d hcd hset
        simpa [enc0, hvb, h2, hm] using c0_enc_out_d2 c d hcd hc5 hd5
  -- Sort U by enc0:
  obtain ⟨vsU, hvsU_inj, hvsU_mem, hvsU_surj, hvsU_sort⟩ := exists_sorted_enum U enc0
  let cfg : List ℕ := List.ofFn fun i : Fin U.card => enc0 (vsU i)
  have hcfg_mem : cfg ∈ allC0 := by
    unfold allC0; rw [List.mem_filter]
    refine ⟨mem_genC0_4 cfg (by simp [cfg]; exact hU_card_le4) hvsU_sort
      (fun x hx => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; exact (henc0_spec (vsU i) (hvsU_mem i)).1)
      ?_ ?_ ?_ ?_ ?_, ?_⟩
    · have hmap : (cfg.map fun x => (c0Type x).2.2.2).sum = ∑ i : Fin U.card, (4 - d3 (vsU i)) := by
        simp only [cfg, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
        exact Finset.sum_congr rfl fun i _ => by rw [(henc0_spec (vsU i) (hvsU_mem i)).2]
      have hbij : ∑ i : Fin U.card, (4 - d3 (vsU i)) = ∑ v ∈ U, (4 - d3 v) :=
        Finset.sum_bij (fun i _ => vsU i) (fun i _ => hvsU_mem i) (fun _ _ _ _ h => hvsU_inj h)
          (fun v hv => let ⟨i, hi⟩ := hvsU_surj v hv; ⟨i, mem_univ i, hi⟩) (fun _ _ => rfl)
      rw [hmap, hbij]; exact hU_td
    · have hmap : (cfg.map fun x => if (c0Type x).1 = 1 then 0 else (c0Type x).2.2.2).sum =
          ∑ i : Fin U.card, (if vsU i ∈ b₁ then 0 else 4 - d3 (vsU i)) := by
        simp only [cfg, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [(henc0_spec (vsU i) (hvsU_mem i)).2]
        by_cases h : vsU i ∈ b₁ <;> simp [h]
      have hbij : ∑ i : Fin U.card, (if vsU i ∈ b₁ then 0 else 4 - d3 (vsU i)) =
          ∑ v ∈ U, (if v ∈ b₁ then 0 else 4 - d3 v) :=
        Finset.sum_bij (fun i _ => vsU i) (fun i _ => hvsU_mem i) (fun _ _ _ _ h => hvsU_inj h)
          (fun v hv => let ⟨i, hi⟩ := hvsU_surj v hv; ⟨i, mem_univ i, hi⟩) (fun _ _ => rfl)
      rw [hmap, hbij]; exact hU_od
    · have hmap : (cfg.map fun x => (c0Type x).1).sum =
          (Finset.univ.filter fun i : Fin U.card => vsU i ∈ b₁).card := by
        simp only [cfg, List.map_ofFn, List.sum_ofFn, Function.comp_apply, Finset.card_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [(henc0_spec (vsU i) (hvsU_mem i)).2]
      rw [hmap]
      have hle : (Finset.univ.filter fun i : Fin U.card => vsU i ∈ b₁).card ≤
          (b₁.filter fun v => d3 v ≤ 2).card :=
        card_le_card_of_injOn vsU (fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).2, (mem_filter.mp (hvsU_mem i)).2⟩)
          (fun _ _ _ _ h => hvsU_inj h)
      exact hle.trans hb1_le1
    · have hmap : (cfg.map fun x => if (c0Type x).2.1 = 0 then 1 else 0).sum =
          (Finset.univ.filter fun i : Fin U.card => d3 (vsU i) = 0).card := by
        simp only [cfg, List.map_ofFn, List.sum_ofFn, Function.comp_apply, Finset.card_filter]
        exact Finset.sum_congr rfl fun i _ => by rw [(henc0_spec (vsU i) (hvsU_mem i)).2]
      rw [hmap]
      have hle : (Finset.univ.filter fun i : Fin U.card => d3 (vsU i) = 0).card ≤
          (Finset.univ.filter fun v : Fin 13 => d3 v = 0).card :=
        card_le_card_of_injOn vsU (fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩)
          (fun _ _ _ _ h => hvsU_inj h)
      exact hle.trans hd0_le1
    · have hmap : (cfg.map fun x => if (c0Type x).1 = 0 ∧ (c0Type x).2.1 = 1 ∧ bOn (c0Type x).2.2.1 4 = true then 1 else 0).sum =
          (Finset.univ.filter fun i : Fin U.card => vsU i ∉ b₁ ∧ d3 (vsU i) = 1 ∧ vsU i ∈ t₅.1).card := by
        simp only [cfg, List.map_ofFn, List.sum_ofFn, Function.comp_apply, Finset.card_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h4bit : bitOn (maskOf S6 (vsU i)) 4 = decide (vsU i ∈ t₅.1) := by
          have := bitOn_maskOf (by omega) S6 (vsU i) 4
          simpa [hS6_4] using this
        rw [(henc0_spec (vsU i) (hvsU_mem i)).2, bOn_eq_bitOn, h4bit]
        by_cases hb : vsU i ∈ b₁ <;> simp [hb]
      rw [hmap]
      have hle : (Finset.univ.filter fun i : Fin U.card => vsU i ∉ b₁ ∧ d3 (vsU i) = 1 ∧ vsU i ∈ t₅.1).card ≤
          (t₅.1.filter fun v => d3 v = 1).card :=
        card_le_card_of_injOn vsU (fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).2.2.2, (mem_filter.mp hi).2.2.1⟩)
          (fun _ _ _ _ h => hvsU_inj h)
      exact hle.trans hd1_5
    · -- canonC0 cfg = true from hS6_mono!
      have hcnt : ∀ (c : ℕ) (hc : c < 4), cntBitC0 c cfg = (U.filter fun v => v ∈ S6 ⟨c, by omega⟩).card := by
        intro c hc
        rw [cntBitC0_ofFn]
        refine Finset.card_bij (fun i _ => vsU i) ?_ (fun _ _ _ _ h => hvsU_inj h) ?_
        · intro i hi
          have hbit := (mem_filter.mp hi).2
          rw [(henc0_spec (vsU i) (hvsU_mem i)).2, bOn_eq_bitOn,
            bitOn_maskOf (by omega) S6 (vsU i) ⟨c, by omega⟩, decide_eq_true_eq] at hbit
          exact mem_filter.mpr ⟨hvsU_mem i, hbit⟩
        · intro v hv
          obtain ⟨hvU, hvS⟩ := mem_filter.mp hv
          obtain ⟨i, rfl⟩ := hvsU_surj v hvU
          refine ⟨i, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
          rw [(henc0_spec (vsU i) hvU).2, bOn_eq_bitOn,
            bitOn_maskOf (by omega) S6 (vsU i) ⟨c, by omega⟩, decide_eq_true_eq]
          exact hvS
      unfold canonC0
      have hU_eq : ∀ c : Fin 4, (U.filter fun v => v ∈ S6 ⟨c.1, by omega⟩).card =
          (U.filter fun v => v ∈ (Finset.univ.filter fun A : ↑L3 => c7 A = ⟨c.1, by omega⟩).biUnion (·.1)).card :=
        fun c => congrArg Finset.card (by ext v; simp only [mem_filter, S6, S7])
      have h01 : cntBitC0 0 cfg ≤ cntBitC0 1 cfg := by
        rw [hcnt 0 (by omega), hcnt 1 (by omega)]; exact (hU_eq 0).trans_le ((hS6_mono (by decide : (0 : Fin 4) ≤ 1)).trans (hU_eq 1).symm.le)
      have h12 : cntBitC0 1 cfg ≤ cntBitC0 2 cfg := by
        rw [hcnt 1 (by omega), hcnt 2 (by omega)]; exact (hU_eq 1).trans_le ((hS6_mono (by decide : (1 : Fin 4) ≤ 2)).trans (hU_eq 2).symm.le)
      have h23 : cntBitC0 2 cfg ≤ cntBitC0 3 cfg := by
        rw [hcnt 2 (by omega), hcnt 3 (by omega)]; exact (hU_eq 2).trans_le ((hS6_mono (by decide : (2 : Fin 4) ≤ 3)).trans (hU_eq 3).symm.le)
      simp only [Bool.and_eq_true, Nat.ble_eq]
      exact ⟨⟨h01, h12⟩, h23⟩
  -- Extract witness (pid, xs) from allC0_ok:
  obtain ⟨w, hw⟩ := zipAll_exists checkC0 allC0 witC0List allC0_ok hcfg_mem
  obtain ⟨pid, xs⟩ := w
  change checkFast 6 6 6 6 6 3 0 (buildC0Verts pid cfg) xs = true at hw
  -- Build Fin (3 + U.card) enumeration:
  let r : ℕ := 3 + U.card
  let vs : Fin r → Fin 13 := fun i =>
    if h0 : i.1 = 0 then a₁
    else if h1 : i.1 = 1 then a₂
    else if h2 : i.1 = 2 then a₃
    else vsU ⟨i.1 - 3, by omega⟩
  have hvs_inj : Function.Injective vs := by
    intro i j hij
    have hnotT4 : ∀ k : Fin U.card, vsU k ∉ t₄.1 := fun k => (mem_sdiff.mp (mem_filter.mp (hvsU_mem k)).1).2
    have ha1m : a₁ ∈ t₄.1 := by rw [ht4_eq]; simp
    have ha2m : a₂ ∈ t₄.1 := by rw [ht4_eq]; simp
    have ha3m : a₃ ∈ t₄.1 := by rw [ht4_eq]; simp
    by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0
    · exact Fin.ext (by omega)
    · simp only [vs, dif_pos hi0, dif_neg hj0] at hij
      split_ifs at hij
      · exact absurd hij ha12
      · exact absurd hij ha13
      · exact absurd (hij ▸ ha1m) (hnotT4 _)
    · simp only [vs, dif_neg hi0, dif_pos hj0] at hij
      split_ifs at hij
      · exact absurd hij.symm ha12
      · exact absurd hij.symm ha13
      · exact absurd (hij.symm ▸ ha1m) (hnotT4 _)
    · by_cases hi1 : i.1 = 1 <;> by_cases hj1 : j.1 = 1
      · exact Fin.ext (by omega)
      · simp only [vs, dif_neg hi0, dif_neg hj0, dif_pos hi1, dif_neg hj1] at hij
        split_ifs at hij
        · exact absurd hij ha23
        · exact absurd (hij ▸ ha2m) (hnotT4 _)
      · simp only [vs, dif_neg hi0, dif_neg hj0, dif_neg hi1, dif_pos hj1] at hij
        split_ifs at hij
        · exact absurd hij.symm ha23
        · exact absurd (hij.symm ▸ ha2m) (hnotT4 _)
      · by_cases hi2 : i.1 = 2 <;> by_cases hj2 : j.1 = 2
        · exact Fin.ext (by omega)
        · simp only [vs, dif_neg hi0, dif_neg hj0, dif_neg hi1, dif_neg hj1, dif_pos hi2, dif_neg hj2] at hij
          exact absurd (hij ▸ ha3m) (hnotT4 _)
        · simp only [vs, dif_neg hi0, dif_neg hj0, dif_neg hi1, dif_neg hj1, dif_neg hi2, dif_pos hj2] at hij
          exact absurd (hij.symm ▸ ha3m) (hnotT4 _)
        · simp only [vs, dif_neg hi0, dif_neg hj0, dif_neg hi1, dif_neg hj1, dif_neg hi2, dif_neg hj2] at hij
          have hval := congrArg (Fin.val : Fin U.card → ℕ) (hvsU_inj hij); dsimp at hval; exact Fin.ext (by omega)
  -- Opaque sIdx, hasS, and s_iso:
  obtain ⟨sIdx, hsIdx_eq⟩ : ∃ x, x = findB1D1 0 cfg := ⟨_, rfl⟩
  obtain ⟨hasS, hhasS_eq⟩ : ∃ b, b = Nat.ble sIdx 10 := ⟨_, rfl⟩
  have hfind := findB1D1_spec 0 cfg
  rw [← hsIdx_eq] at hfind
  have hsIdx_iff : ∀ k : Fin U.card, (hasS = true ∧ k.1 = sIdx) ↔ (vsU k ∈ b₁ ∧ d3 (vsU k) = 1) := by
    intro k
    have hspec_k := (henc0_spec (vsU k) (hvsU_mem k)).2
    have hget_k : cfg.getD k.1 0 = enc0 (vsU k) := by simp [cfg, List.getD_eq_getElem?_getD, k.2]
    rcases hfind with ⟨h99, hall⟩ | ⟨_, hlt, h1, h2⟩
    · have hf : hasS = false := by rw [hhasS_eq, h99]; decide
      constructor
      · rintro ⟨ht, _⟩; rw [hf] at ht; exact absurd ht (by decide)
      · rintro ⟨hvb, hd1⟩
        exfalso; apply hall k.1 (by simp [cfg])
        rw [hget_k, hspec_k]; simp [hvb, hd1]
    · have hltU : sIdx < U.card := by simp [cfg] at hlt; omega
      have ht : hasS = true := by rw [hhasS_eq]; exact Nat.ble_eq.mpr (by omega)
      have hget_s : cfg.getD sIdx 0 = enc0 (vsU ⟨sIdx, hltU⟩) := by simp [cfg, List.getD_eq_getElem?_getD, hltU]
      have hspec_s := (henc0_spec (vsU ⟨sIdx, hltU⟩) (hvsU_mem ⟨sIdx, hltU⟩)).2
      rw [Nat.sub_zero, hget_s, hspec_s] at h1 h2
      have hsb1 : vsU ⟨sIdx, hltU⟩ ∈ b₁ := by by_contra h; simp [h] at h1
      have hsd1 : d3 (vsU ⟨sIdx, hltU⟩) = 1 := h2
      constructor
      · rintro ⟨_, hk⟩
        have hkeq : k = ⟨sIdx, hltU⟩ := Fin.ext hk
        rw [hkeq]; exact ⟨hsb1, hsd1⟩
      · rintro ⟨hvb, _⟩
        refine ⟨ht, ?_⟩
        have heq_v : vsU k = vsU ⟨sIdx, hltU⟩ := by
          by_contra hne
          have hsub : ({vsU k, vsU ⟨sIdx, hltU⟩} : Finset (Fin 13)) ⊆ b₁.filter fun v => d3 v ≤ 2 := by
            intro x hx; simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact mem_filter.mpr ⟨hvb, (mem_filter.mp (hvsU_mem k)).2⟩
            · exact mem_filter.mpr ⟨hsb1, (mem_filter.mp (hvsU_mem ⟨sIdx, hltU⟩)).2⟩
          have := card_le_card hsub; rw [card_pair hne] at this
          change (b₁.filter fun v => d3 v ≤ 2).card ≤ 1 at hb1_le1; omega
        exact congrArg Fin.val (hvsU_inj heq_v)
  have hs_idx_lt : (if hasS then 3 + sIdx else 0) < r := by
    cases hb : hasS
    · simp [r]
    · rcases hfind with ⟨h99, _⟩ | ⟨_, hlt, _, _⟩
      · rw [hhasS_eq, h99] at hb; exact absurd hb (by decide)
      · simp [cfg] at hlt; simp [r]; omega
  obtain ⟨s_iso, hs_iso_eq⟩ : ∃ v, v = vs ⟨if hasS then 3 + sIdx else 0, hs_idx_lt⟩ := ⟨_, rfl⟩
  -- Define cols : Fin 6 → Fin 7 matching remapC0:
  let cols : Fin 6 → Fin 7 := fun t =>
    if pid = 0 then ⟨t.1, by omega⟩
    else match t.1 with | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0 | 4 => 4 | _ => 5
  have hcols_inj : Function.Injective cols := by
    intro a b hab
    by_cases hp : pid = 0 <;> fin_cases a <;> fin_cases b <;> simp [cols, hp] at hab ⊢
  let sz : Fin 6 → ℕ := fun t => match t.1 with | 4 => 3 | 5 => 0 | _ => 6
  have hsz_le : ∀ t : Fin 6, (S7 (cols t)).card ≤ sz t := fun t => by
    by_cases hp : pid = 0 <;> fin_cases t <;> simp only [cols, sz, hp, ↓reduceIte]
    all_goals first | exact hS6_sz 0 | exact hS6_sz 1 | exact hS6_sz 2 | exact hS6_sz 3 | exact hS6_sz 4 | exact hS6_sz 5
  let need : Fin 13 → ℕ := fun v =>
    (12 - 2 * d3 v - if v ∈ b₁ then 1 else 0) - (if v ≠ s_iso ∧ v ∈ b₁ ∪ t₄.1 then 5 else 6)
  let deg2_lb : Fin r → ℕ := fun i => 12 - 2 * d3 (vs i) - if vs i ∈ b₁ then 1 else 0
  let mask_r : Fin r → ℕ := fun i => remapC0 pid (maskOf S6 (vs i))
  have hmask_t4 : ∀ v ∈ t₄.1, maskOf S6 v = 0 := fun v hv => by
    have hf : Finset.univ.filter (fun t : Fin 6 => v ∈ S6 t) = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro t ht
      obtain ⟨A, hcA, hvA⟩ := mem_biUnion.mp (mem_filter.mp ht).2
      have hAt4 : A.1 = t₄.1 := ht4_uniq v hv A hvA
      have hc6 : c7 A = 6 := (hc7_6 A).mpr (Or.inr hAt4)
      have hct : c7 A = ⟨t.1, by omega⟩ := (mem_filter.mp hcA).2
      rw [hc6] at hct; have := congrArg Fin.val hct; dsimp at this; omega
    exact maskOf_eq_zero S6 v hf
  have hremap0 : remapC0 pid 0 = 0 := by by_cases hp : pid = 0 <;> simp [remapC0, hp, bOn, pow2]
  -- Match buildC0Verts pid cfg to List.ofFn:
  have hbuild_eq : buildC0Verts pid cfg = List.ofFn fun i : Fin r => (deg2_lb i, mask_r i, need (vs i)) := by
    rw [buildC0Verts_ofFn' pid (fun i : Fin U.card => enc0 (vsU i)) sIdx hsIdx_eq hasS hhasS_eq]
    apply List.ext_getElem
    · rw [List.length_append, List.length_ofFn, List.length_ofFn]; show 3 + U.card = r; omega
    · intro i hi1 hi2
      have hir : i < r := by rw [List.length_ofFn] at hi2; exact hi2
      rw [List.getElem_ofFn]
      have hvs_eq : vs ⟨i, hir⟩ = s_iso ↔ i = (if hasS then 3 + sIdx else 0) := by
        rw [hs_iso_eq]
        constructor
        · intro h; exact congrArg (Fin.val : Fin r → ℕ) (hvs_inj h)
        · intro h; exact congrArg vs (Fin.ext h)
      by_cases hi3 : i < 3
      · rw [List.getElem_append_left (show i < [(10, 0, if hasS then 5 else 4), (10, 0, 5), (10, 0, 5)].length by exact hi3)]
        interval_cases i
        · have ha1m : a₁ ∈ t₄.1 := by rw [ht4_eq]; simp
          have ha1nb : a₁ ∉ b₁ := disjoint_left.mp ht4_disj_b1 ha1m
          have ha1d : d3 a₁ = 1 := ht4_all1 a₁ ha1m
          have h0s : a₁ = s_iso ↔ hasS = false := by
            have h0 := hvs_eq; simp only [vs, ↓reduceDIte] at h0; rw [h0]
            cases hasS <;> simp <;> omega
          simp only [List.getElem_cons_zero, deg2_lb, mask_r, need, vs, ↓reduceDIte,
            ha1d, ha1nb, ↓reduceIte, hmask_t4 a₁ ha1m, hremap0, mem_union, ha1m, or_true, ne_eq, h0s]
          cases hasS <;> decide
        · have ha2m : a₂ ∈ t₄.1 := by rw [ht4_eq]; simp
          have ha2nb : a₂ ∉ b₁ := disjoint_left.mp ht4_disj_b1 ha2m
          have ha2d : d3 a₂ = 1 := ht4_all1 a₂ ha2m
          have h1ns : a₂ ≠ s_iso := by
            have h1 := hvs_eq; simp only [vs, (by decide : ¬ (1 = 0)), ↓reduceDIte] at h1
            intro heq; have := h1.mp heq; cases hasS <;> simp at this <;> omega
          simp only [List.getElem_cons_succ, List.getElem_cons_zero, deg2_lb, mask_r, need, vs,
            (by decide : ¬ (1 = 0)), ↓reduceDIte, ha2d, ha2nb, ↓reduceIte, hmask_t4 a₂ ha2m, hremap0,
            mem_union, ha2m, or_true, h1ns, ne_eq, not_false_eq_true, and_self]
        · have ha3m : a₃ ∈ t₄.1 := by rw [ht4_eq]; simp
          have ha3nb : a₃ ∉ b₁ := disjoint_left.mp ht4_disj_b1 ha3m
          have ha3d : d3 a₃ = 1 := ht4_all1 a₃ ha3m
          have h2ns : a₃ ≠ s_iso := by
            have h2 := hvs_eq; simp only [vs, (by decide : ¬ (2 = 0)), (by decide : ¬ (2 = 1)), ↓reduceDIte] at h2
            intro heq; have := h2.mp heq; cases hasS <;> simp at this <;> omega
          simp only [List.getElem_cons_succ, List.getElem_cons_zero, deg2_lb, mask_r, need, vs,
            (by decide : ¬ (2 = 0)), (by decide : ¬ (2 = 1)), ↓reduceDIte, ha3d, ha3nb, ↓reduceIte,
            hmask_t4 a₃ ha3m, hremap0, mem_union, ha3m, or_true, h2ns, ne_eq, not_false_eq_true, and_self]
      · rw [List.getElem_append_right (show [(10, 0, if hasS then 5 else 4), (10, 0, 5), (10, 0, 5)].length ≤ i by show 3 ≤ i; omega)]
        have hlen3 : [(10, 0, if hasS then 5 else 4), (10, 0, 5), (10, 0, 5)].length = 3 := rfl
        simp only [hlen3, List.getElem_ofFn]
        have h0 : i ≠ 0 := by omega
        have h1' : i ≠ 1 := by omega
        have h2' : i ≠ 2 := by omega
        have hspec := (henc0_spec (vsU ⟨i - 3, by omega⟩) (hvsU_mem ⟨i - 3, by omega⟩)).2
        have hvnt4 : vsU ⟨i - 3, by omega⟩ ∉ t₄.1 := (mem_sdiff.mp (mem_filter.mp (hvsU_mem ⟨i - 3, by omega⟩)).1).2
        have hle2 : d3 (vsU ⟨i - 3, by omega⟩) ≤ 2 := (mem_filter.mp (hvsU_mem ⟨i - 3, by omega⟩)).2
        have hvs_eq' : vsU ⟨i - 3, by omega⟩ = s_iso ↔ (hasS = true ∧ i - 3 = sIdx) := by
          have h' := hvs_eq
          simp only [vs, dif_neg h0, dif_neg h1', dif_neg h2'] at h'
          rw [h']; cases hasS <;> simp <;> omega
        simp only [deg2_lb, mask_r, need, vs, dif_neg h0, dif_neg h1', dif_neg h2',
          hspec, mem_union, hvnt4, or_false, ne_eq, hvs_eq', Bool.and_eq_true, Nat.beq_eq]
        by_cases hvb : vsU ⟨i - 3, by omega⟩ ∈ b₁
        · simp only [hvb, ↓reduceIte, and_true]
          by_cases hks : hasS = true ∧ i - 3 = sIdx
          · have hd1 : d3 (vsU ⟨i - 3, by omega⟩) = 1 := ((hsIdx_iff ⟨i - 3, by omega⟩).mp hks).2
            rw [if_pos hks, if_neg (not_not.mpr hks)]
            refine Prod.ext rfl (Prod.ext rfl ?_); dsimp; omega
          · have hnd1 : d3 (vsU ⟨i - 3, by omega⟩) ≠ 1 := fun hd1 => hks ((hsIdx_iff ⟨i - 3, by omega⟩).mpr ⟨hvb, hd1⟩)
            have hd1ge : 1 ≤ d3 (vsU ⟨i - 3, by omega⟩) := card_pos.mpr ⟨b₁, mem_filter.mpr ⟨hb₁L3, hvb⟩⟩
            rw [if_neg hks, if_pos hks]
            refine Prod.ext rfl (Prod.ext rfl ?_); dsimp; omega
        · have hnks : ¬ (hasS = true ∧ i - 3 = sIdx) := fun h => hvb ((hsIdx_iff ⟨i - 3, by omega⟩).mp h).1
          simp only [hvb, ↓reduceIte, and_false]
          rw [if_neg hnks]
          refine Prod.ext rfl (Prod.ext rfl ?_); dsimp; omega
  rw [hbuild_eq] at hw
  obtain ⟨hneed_ok, hfree_pos, hcnt⟩ := checkFast_sound (Or.inr rfl) (by omega) sz 6 6 6 6 3 0 rfl rfl rfl rfl rfl (fun _ => rfl)
    deg2_lb mask_r (fun i => need (vs i)) xs hw
  have hcov_need : ∀ v : Fin 13, 0 < need v → ∃ i : Fin r, vs i = v := by
    intro v hv
    by_cases hvt : v ∈ t₄.1
    · rw [ht4_eq] at hvt; simp only [mem_insert, mem_singleton] at hvt
      rcases hvt with rfl | rfl | rfl
      · exact ⟨⟨0, by omega⟩, by simp only [vs, ↓reduceDIte]⟩
      · exact ⟨⟨1, by omega⟩, by simp only [vs, dif_neg (by decide : ¬ (1 = 0)), ↓reduceDIte]⟩
      · exact ⟨⟨2, by omega⟩, by simp only [vs, dif_neg (by decide : ¬ (2 = 0)), dif_neg (by decide : ¬ (2 = 1)), ↓reduceDIte]⟩
    · have hvU : v ∈ U := by
        refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ v, hvt⟩, ?_⟩
        show d3 v ≤ 2
        dsimp only [need] at hv
        by_cases hvb : v ∈ b₁ <;>
          simp only [hvb, mem_union, hvt, or_false, and_false, ↓reduceIte] at hv <;> (try split_ifs at hv) <;> omega
      obtain ⟨k, hk⟩ := hvsU_surj v hvU
      refine ⟨⟨3 + k.1, Nat.add_lt_add_left k.2 3⟩, ?_⟩
      have h0' : 3 + k.1 ≠ 0 := by omega
      have h1' : 3 + k.1 ≠ 1 := by omega
      have h2' : 3 + k.1 ≠ 2 := by omega
      simp only [vs, dif_neg h0', dif_neg h1', dif_neg h2']
      have hk_eq : (⟨3 + k.1 - 3, by omega⟩ : Fin U.card) = k := Fin.ext (by dsimp; omega)
      rw [hk_eq, hk]
  have hfree : ∀ i : Fin r, ∀ t : Fin 6, bitOn (xs.getD i.1 0) t.1 = true → vs i ∉ S7 (cols t) := by
    intro i t hbit
    have hm := (hfree_pos i t hbit).1
    dsimp only [mask_r] at hm
    rw [bitOn_remapC0] at hm
    have hcols_val : (cols t).1 = if pid = 0 then t.1 else match t.1 with | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0 | 4 => 4 | _ => 5 := by
      by_cases hp : pid = 0 <;> fin_cases t <;> simp [cols, hp]
    have hlt6 : (cols t).1 < 6 := by rw [hcols_val]; by_cases hp : pid = 0 <;> fin_cases t <;> simp [hp]
    have hbit_eq : bitOn (maskOf S6 (vs i)) (cols t).1 = decide (vs i ∈ S7 (cols t)) := by
      have := bitOn_maskOf (by omega) S6 (vs i) ⟨(cols t).1, hlt6⟩
      simpa [S6] using this
    have hm' : bitOn (maskOf S6 (vs i)) (cols t).1 = false := by rwa [hcols_val]
    rw [hbit_eq] at hm'
    simpa using hm'
  obtain ⟨N0, hN0_sub, hN0_match, hN0_disjS, hN0_pdisj, hN0_empty, hN0_cov⟩ :=
    build_precover_of_bitmask_fin L hsize hlin hcov b₁ hb₁L hb₁4 hb3 S7 cols hcols_inj sz hsz_le
      need vs hvs_inj hcov_need deg2_lb
      (fun i => by
        have h4 := hd4 (vs i)
        dsimp only [deg2_lb, d3]; rw [← hL3_eq]
        by_cases hvb : vs i ∈ b₁ <;> simp [hvb] <;> omega)
      (fun i => xs.getD i.1 0) hfree hneed_ok (fun i t hb => (hfree_pos i t hb).2) hcnt
  have hN0_6 : N0 6 = ∅ := hN0_empty 6 (fun t h => by
    by_cases hp : pid = 0 <;> fin_cases t <;> simp [cols, hp] at h)
  have hrem_le : ∀ v : Fin 13,
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤
        if v ≠ s_iso ∧ v ∈ b₁ ∪ t₄.1 then 5 else 6 := by
    intro v
    have hdeg := deg_eq_12_n4_one L hsize hlin hcov b₁ hb₁L hb₁4 hb3 v
    have h4 := hd4 v; rw [← hL3_eq] at hdeg
    have hcov_v := hN0_cov v
    have hsplit : ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card +
        ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N0).card =
        (L.filter fun e => e.card = 2 ∧ v ∈ e).card :=
      card_sdiff_add_card_inter _ _
    dsimp only [need, d3] at hcov_v
    by_cases hvb : v ∈ b₁ <;> by_cases hcond : v ≠ s_iso ∧ v ∈ b₁ ∪ t₄.1 <;>
      simp only [hvb, hcond, ↓reduceIte] at hcov_v hdeg ⊢ <;> omega
  let c7' : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7 := fun A => c7 ⟨A.1, hL3_eq.symm ▸ A.2⟩
  have hc7'_proper : ∀ A B : ↑(L.filter fun b => 3 ≤ b.card), A ≠ B → (A.1 ∩ B.1).Nonempty → c7' A ≠ c7' B :=
    fun A B hAB hinter => hc7_proper ⟨A.1, hL3_eq.symm ▸ A.2⟩ ⟨B.1, hL3_eq.symm ▸ B.2⟩
      (fun h => hAB (Subtype.ext (congrArg (Subtype.val : ↑L3 → Finset (Fin 13)) h))) hinter
  have hc7'_6 : ∀ A : ↑(L.filter fun b => 3 ≤ b.card), c7' A = 6 → A.1 = b₁ ∨ A.1 = t₄.1 :=
    fun A => (hc7_6 ⟨A.1, hL3_eq.symm ▸ A.2⟩).mp
  have hN0_disjA : ∀ A : ↑(L.filter fun b => 3 ≤ b.card), ∀ e ∈ N0 (c7' A), Disjoint A.1 e := fun A e he =>
    (hN0_disjS (c7' A) e he).symm.mono_left fun x hx => Finset.mem_biUnion.mpr ⟨⟨A.1, hL3_eq.symm ▸ A.2⟩, by simp [c7'], hx⟩
  have hP6 : ∀ v : Fin 13, ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤ 6 := fun v => by
    have hv := hrem_le v; split_ifs at hv
    · exact hv.trans (by decide)
    · exact hv
  have hP5 : ∀ v : Fin 13, v ≠ s_iso → v ∈ b₁ ∪ t₄.1 →
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤ 5 := fun v hvs hvu => by
    have h := hrem_le v; rwa [if_pos ⟨hvs, hvu⟩] at h
  exact close_of_k7_iso_precover L hsize hlin hcov b₁ t₄.1 hb₁L hb₁4 hb3 (hL3_eq ▸ hMcore) c7'
    hc7'_proper hc7'_6 N0 hN0_sub hN0_match hN0_disjA hN0_pdisj hN0_6 s_iso hP6 hP5

end E19H3Case0
end

section
/- Proof of H3 Case 1 (`2 ≤ d1_4 ∧ 2 ≤ d1_5`) via `allC1a_ok`/`allC1b_ok` and `k = 5` star precover. -/

open Finset
open scoped Classical
open E19H3Bal6Engine E19H3Proof E19H3SmallTables E19H3SmallCases

namespace E19H3SmallCases

private lemma c1_enc_d1' (c : Fin 5) (hc : c ≠ 4) :
    let m := pow2 c.1
    let idx := match m with | 1 => 2 | 2 => 3 | 4 => 4 | 8 => 5 | _ => 2
    idx < 12 ∧ c1Type idx = (0, 1, m, 3) := by
  fin_cases c <;> first | exact absurd rfl hc | decide

private lemma c1_enc_d2' (c d : Fin 5) (hcd : c ≠ d) (hc : c ≠ 4) (hd : d ≠ 4) :
    let m := pow2 c.1 + pow2 d.1
    let idx := match m with | 3 => 6 | 5 => 7 | 9 => 8 | 6 => 9 | 10 => 10 | 12 => 11 | _ => 6
    idx < 12 ∧ c1Type idx = (0, 2, m, 2) := by
  fin_cases c <;> fin_cases d <;> first | exact absurd rfl hcd | exact absurd rfl hc | exact absurd rfl hd | decide

private lemma buildC1Verts_ofFn' (is1b : Bool) (pid : ℕ) {n : ℕ} (f : Fin n → ℕ)
    (r01 : ℕ × ℕ) (hr01 : r01 = findS1 4 (List.ofFn f))
    (sIdx : ℕ) (hsIdx : sIdx = if Nat.ble r01.1 10 then r01.1 else if Nat.ble r01.2 10 then r01.2 else 0) :
    let mk (i deg2 m nd : ℕ) : ℕ × ℕ × ℕ := (deg2, if is1b then m else remap1a pid m, if Nat.beq i sIdx then nd - 1 else nd)
    buildC1Verts is1b pid (List.ofFn f) =
      [mk 0 10 1 3, mk 1 10 1 3, mk 2 10 (if is1b then 1 else 2) 3, mk 3 10 (if is1b then 1 else 2) 3] ++
        (List.ofFn fun i : Fin n =>
          let (ib, d, m, _) := c1Type (f i)
          let deg2 := 12 - 2 * d - ib
          mk (4 + i.1) deg2 m (deg2 - if Nat.beq ib 1 then 8 else 7)) := by
  subst hsIdx; subst hr01; exact buildC1Verts_ofFn is1b pid f

private lemma close_of_k5_star_L3 (L L3 : Finset (Finset (Fin 13)))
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
    (c5 : ↑L3 → Fin 5)
    (hc5 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c5 A ≠ c5 B)
    (N0 : Fin 5 → Finset (Finset (Fin 13)))
    (hN0_match : ∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hN0_disjS : ∀ c, ∀ e ∈ N0 c, Disjoint e ((Finset.univ.filter fun A : ↑L3 => c5 A = c).biUnion (·.1)))
    (s_out : Fin 13)
    (hP8 : ∀ v : Fin 13, ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤ 8)
    (hP7 : ∀ v : Fin 13, v ∉ insert s_out b₁ →
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤ 7) : False := by
  subst hL3_eq
  refine close_of_k5_star_precover L hlin b₁ hb₁L hb₁4 hMcore c5 hc5 N0 hN0_match ?_ s_out hP8 hP7
  intro A e he
  refine (hN0_disjS (c5 A) e he).symm.mono_left fun x hx => Finset.mem_biUnion.mpr ⟨A, ?_, hx⟩
  simp

set_option maxHeartbeats 800000 in
/-- Close Case 1 (`2 ≤ d1_4 ∧ 2 ≤ d1_5`) via recoloring `t₄, t₅` into `Fin 4` and `k = 5` star precover (`allC1a_ok`/`allC1b_ok`). -/
theorem close_H3_case1 (L L3 T : Finset (Finset (Fin 13)))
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
    (hL3 : L3.card = 11)
    (hW12 : 12 ≤ (L3.biUnion id).card)
    (b₁ : Finset (Fin 13)) (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hT_eq : T = L3.erase b₁)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (hd4 : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 4)
    (c3 : ↑T → Fin 6)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hsz : ∀ c : Fin 6, (Finset.univ.filter fun A : ↑T => c3 A = c).card =
      if c.val < 4 then 2 else 1)
    (t₄ t₅ : ↑T)
    (ht4c : c3 t₄ = 4) (ht5c : c3 t₅ = 5)
    (hd1_4 : 2 ≤ (t₄.1.filter fun v => (L3.filter fun b => v ∈ b).card = 1).card)
    (hd1_5 : 2 ≤ (t₅.1.filter fun v => (L3.filter fun b => v ∈ b).card = 1).card) :
    False := by
  let d3 (v : Fin 13) := (L3.filter fun b => v ∈ b).card
  have hb₁L3 : b₁ ∈ L3 := by rw [hL3_eq]; exact mem_filter.mpr ⟨hb₁L, by omega⟩
  have hT_sub : T ⊆ L3 := by rw [hT_eq]; exact erase_subset b₁ L3
  have hTcard : T.card = 10 := by rw [hT_eq, card_erase_of_mem hb₁L3, hL3]
  have hT3 : ∀ A ∈ T, A.card = 3 := fun A hA => by
    rw [hT_eq] at hA; obtain ⟨hne, hL3A⟩ := mem_erase.mp hA
    rw [hL3_eq] at hL3A; obtain ⟨hLA, h3A⟩ := mem_filter.mp hL3A
    have := hb3 A hLA hne; omega
  have hsum_def : ∑ v : Fin 13, (4 - d3 v) = 18 := by
    have h := sum_deficit_H3 L (by rwa [← hL3_eq]) b₁ hb₁L hb₁4 hb3 (by simpa [← hL3_eq] using hd4)
    simpa [d3, hL3_eq] using h
  have hb1_def : 2 ≤ ∑ v ∈ b₁, (4 - d3 v) := by
    have h := b1_deficit_ge L hlin b₁ hb₁L hb₁4 (by simpa [← hL3_eq] using hd4) (by rw [← hL3_eq, ← hT_eq]; omega)
    dsimp only at h; rw [← hL3_eq, ← hT_eq] at h
    change (T.filter fun A => Disjoint b₁ A).card + (12 - T.card) ≤ ∑ v ∈ b₁, (4 - d3 v) at h
    omega
  have hne_b1 : ∀ A : ↑T, A.1 ≠ b₁ := fun A => (mem_erase.mp (by rw [← hT_eq]; exact A.2)).1
  have hd0_le1 : (Finset.univ.filter fun v : Fin 13 => d3 v = 0).card ≤ 1 := by
    have hcomp : Finset.univ.filter (fun v : Fin 13 => d3 v = 0) ⊆ Finset.univ \ L3.biUnion id := by
      intro v hv; rw [mem_sdiff]; refine ⟨mem_univ v, fun hmem => ?_⟩
      obtain ⟨b, hbL3, hvb⟩ := mem_biUnion.mp hmem
      have hpos : 0 < d3 v := card_pos.mpr ⟨b, mem_filter.mpr ⟨hbL3, hvb⟩⟩
      have := (mem_filter.mp hv).2; omega
    have hle := card_le_card hcomp
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin] at hle; omega
  obtain ⟨is1b, c5, hc5_proper, hc5_b1, hc5_t4, hc5_t5, hS5_sz⟩ :=
    exists_case1_coloring L3 T b₁ hb₁L3 hb₁4 hT_eq hT3 hd4 c3 hc3 hsz t₄ t₅ ht4c ht5c hd1_4 hd1_5
  let S5 : Fin 5 → Finset (Fin 13) := fun c => (Finset.univ.filter fun A : ↑L3 => c5 A = c).biUnion (·.1)
  -- Pick 2 distinct degree-1 vertices from t₄ and 2 from t₅:
  obtain ⟨a₁, ha1, a₂, ha2, ha12⟩ := one_lt_card.mp (by change 2 ≤ (t₄.1.filter fun v => d3 v = 1).card at hd1_4; omega : 1 < (t₄.1.filter fun v => d3 v = 1).card)
  obtain ⟨b₁', hb1', b₂', hb2', hb12'⟩ := one_lt_card.mp (by change 2 ≤ (t₅.1.filter fun v => d3 v = 1).card at hd1_5; omega : 1 < (t₅.1.filter fun v => d3 v = 1).card)
  have hmem_d1 : ∀ (t : ↑T) (v : Fin 13), v ∈ t.1.filter (fun v => d3 v = 1) →
      v ∈ t.1 ∧ d3 v = 1 ∧ v ∉ b₁ ∧ ∀ B : ↑L3, v ∈ B.1 → B.1 = t.1 := by
    intro t v hv
    obtain ⟨hvt, hd1⟩ := mem_filter.mp hv
    have huniq : ∀ B : ↑L3, v ∈ B.1 → B.1 = t.1 := fun B hvB => by
      by_contra hne
      have hsub : ({t.1, B.1} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b := by
        intro b hb; simp only [mem_insert, mem_singleton] at hb
        rcases hb with rfl | rfl
        · exact mem_filter.mpr ⟨hT_sub t.2, hvt⟩
        · exact mem_filter.mpr ⟨B.2, hvB⟩
      have := card_le_card hsub; rw [card_pair (Ne.symm hne)] at this; change (L3.filter fun b => v ∈ b).card = 1 at hd1; omega
    have hnotb1 : v ∉ b₁ := fun hvb => by
      have := huniq ⟨b₁, hb₁L3⟩ hvb; exact hne_b1 t this.symm
    exact ⟨hvt, hd1, hnotb1, huniq⟩
  have hA1 := hmem_d1 t₄ a₁ ha1
  have hA2 := hmem_d1 t₄ a₂ ha2
  have hB1 := hmem_d1 t₅ b₁' hb1'
  have hB2 := hmem_d1 t₅ b₂' hb2'
  have ht45_ne : t₄.1 ≠ t₅.1 := fun h => by
    have : t₄ = t₅ := Subtype.ext h; rw [this, ht5c] at ht4c; exact absurd ht4c (by decide)
  have hdisj_ab : ∀ x ∈ ({a₁, a₂} : Finset (Fin 13)), ∀ y ∈ ({b₁', b₂'} : Finset (Fin 13)), x ≠ y := by
    intro x hx y hy hxy; subst hxy
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact ht45_ne ((hA1.2.2.2 ⟨t₅.1, hT_sub t₅.2⟩ hB1.1).symm)
    · exact ht45_ne ((hA1.2.2.2 ⟨t₅.1, hT_sub t₅.2⟩ hB2.1).symm)
    · exact ht45_ne ((hA2.2.2.2 ⟨t₅.1, hT_sub t₅.2⟩ hB1.1).symm)
    · exact ht45_ne ((hA2.2.2.2 ⟨t₅.1, hT_sub t₅.2⟩ hB2.1).symm)
  let Fixed : Finset (Fin 13) := {a₁, a₂, b₁', b₂'}
  have hFixed_card : Fixed.card = 4 := by
    have h1 : a₁ ∉ ({a₂, b₁', b₂'} : Finset (Fin 13)) := by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨ha12, hdisj_ab a₁ (by simp) b₁' (by simp), hdisj_ab a₁ (by simp) b₂' (by simp)⟩
    have h2 : a₂ ∉ ({b₁', b₂'} : Finset (Fin 13)) := by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hdisj_ab a₂ (by simp) b₁' (by simp), hdisj_ab a₂ (by simp) b₂' (by simp)⟩
    have h3 : b₁' ∉ ({b₂'} : Finset (Fin 13)) := by simp [hb12']
    rw [card_insert_of_notMem h1, card_insert_of_notMem h2, card_insert_of_notMem h3, card_singleton]
  have hFixed_def : ∑ v ∈ Fixed, (4 - d3 v) = 12 := by
    have hval : ∀ v ∈ Fixed, 4 - d3 v = 3 := fun v hv => by
      simp only [Fixed, mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> omega
    rw [Finset.sum_congr rfl hval, Finset.sum_const, hFixed_card]; rfl
  have hFixed_disj_b1 : Disjoint Fixed b₁ := by
    rw [Finset.disjoint_left]; intro v hv
    simp only [Fixed, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact hA1.2.2.1
    · exact hA2.2.2.1
    · exact hB1.2.2.1
    · exact hB2.2.2.1
  -- Remaining active vertices U: those outside Fixed that need ≥ 1 edge in k = 5 precover.
  let U : Finset (Fin 13) := (Finset.univ \ Fixed).filter fun v =>
    (v ∈ b₁ ∧ d3 v = 1) ∨ (v ∉ b₁ ∧ d3 v ≤ 2)
  have hU_td : ∑ v ∈ U, (4 - d3 v) ≤ 6 := by
    have hsub : Fixed ∪ U ⊆ Finset.univ := subset_univ _
    have hdisj : Disjoint Fixed U := disjoint_left.mpr fun v hv hU => (mem_sdiff.mp (mem_filter.mp hU).1).2 hv
    have hle := Finset.sum_le_sum_of_subset (f := fun v => 4 - d3 v) hsub
    rw [Finset.sum_union hdisj, hFixed_def, hsum_def] at hle; omega
  have hU_od : ∑ v ∈ U, (if v ∈ b₁ then 0 else 4 - d3 v) ≤ 4 := by
    have hsub : Fixed ∪ (U \ b₁) ⊆ Finset.univ \ b₁ := by
      intro v hv; rw [mem_sdiff]; refine ⟨mem_univ v, ?_⟩
      rcases mem_union.mp hv with hF | hUb
      · exact Finset.disjoint_left.mp hFixed_disj_b1 hF
      · exact (mem_sdiff.mp hUb).2
    have hdisj : Disjoint Fixed (U \ b₁) := disjoint_left.mpr fun v hv hUb =>
      (mem_sdiff.mp (mem_filter.mp (mem_sdiff.mp hUb).1).1).2 hv
    have hle := Finset.sum_le_sum_of_subset (f := fun v => 4 - d3 v) hsub
    rw [Finset.sum_union hdisj, hFixed_def] at hle
    have hcomp : ∑ v ∈ Finset.univ \ b₁, (4 - d3 v) + ∑ v ∈ b₁, (4 - d3 v) = 18 := by
      rw [← Finset.sum_union disjoint_sdiff_self_left, sdiff_union_of_subset (subset_univ b₁), hsum_def]
    have hsum_ub : ∑ v ∈ U, (if v ∈ b₁ then 0 else 4 - d3 v) = ∑ v ∈ U \ b₁, (4 - d3 v) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]; congr 1; ext v; simp [mem_sdiff, mem_filter]
    omega
  have hU_card_le2 : U.card ≤ 2 := by
    by_contra hgt
    have hge3 : 3 ≤ U.card := by omega
    have hge2 : ∀ v ∈ U, 2 ≤ 4 - d3 v := fun v hv => by
      rcases (mem_filter.mp hv).2 with ⟨_, h1⟩ | ⟨_, h2⟩ <;> omega
    have hsum_ge : 2 * U.card ≤ ∑ v ∈ U, (4 - d3 v) := by
      calc 2 * U.card = ∑ _v ∈ U, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ U, (4 - d3 v) := Finset.sum_le_sum hge2
    have hU3 : U.card = 3 := by omega
    have hall_eq2 : ∀ v ∈ U, 4 - d3 v = 2 := by
      intro v hv; by_contra hne
      have hge3v : 3 ≤ 4 - d3 v := by have := hge2 v hv; omega
      have hsum_er : 2 * (U.erase v).card ≤ ∑ w ∈ U.erase v, (4 - d3 w) := by
        calc 2 * (U.erase v).card = ∑ _w ∈ U.erase v, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ w ∈ U.erase v, (4 - d3 w) := Finset.sum_le_sum fun w hw => hge2 w (mem_of_mem_erase hw)
      have hsplit : ∑ w ∈ U, (4 - d3 w) = (4 - d3 v) + ∑ w ∈ U.erase v, (4 - d3 w) :=
        (Finset.add_sum_erase U _ hv).symm
      rw [card_erase_of_mem hv] at hsum_er; omega
    have hall_out : ∀ v ∈ U, v ∉ b₁ := fun v hv hvb => by
      have h2 := hall_eq2 v hv
      rcases (mem_filter.mp hv).2 with ⟨_, h1⟩ | ⟨hnb, _⟩
      · omega
      · exact hnb hvb
    have hod_eq : ∑ v ∈ U, (if v ∈ b₁ then 0 else 4 - d3 v) = ∑ v ∈ U, (4 - d3 v) :=
      Finset.sum_congr rfl fun v hv => by rw [if_neg (hall_out v hv)]
    omega
  -- Encode each v ∈ U into c1Type index 0..11!
  let enc1 (v : Fin 13) : ℕ :=
    if v ∈ b₁ then 1
    else if d3 v = 0 then 0
    else if d3 v = 1 then
      match maskOf S5 v with | 1 => 2 | 2 => 3 | 4 => 4 | 8 => 5 | _ => 2
    else
      match maskOf S5 v with | 3 => 6 | 5 => 7 | 9 => 8 | 6 => 9 | 10 => 10 | 12 => 11 | _ => 6
  have henc1_spec : ∀ v ∈ U,
      enc1 v < 12 ∧
      c1Type (enc1 v) = (if v ∈ b₁ then 1 else 0, d3 v, maskOf S5 v, 4 - d3 v) := by
    intro v hv
    have hcols : (Finset.univ.filter fun c : Fin 5 => v ∈ S5 c).card = (L3.filter fun b => v ∈ b).card :=
      card_colors_eq_d3 L3 c5 hc5_proper v
    have hS4 : v ∈ S5 4 ↔ v ∈ b₁ := by
      simp only [S5, mem_biUnion, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨A, hcA, hvA⟩; rw [(hc5_b1 A).mp hcA] at hvA; exact hvA
      · intro hvb; exact ⟨⟨b₁, hb₁L3⟩, (hc5_b1 ⟨b₁, hb₁L3⟩).mpr rfl, hvb⟩
    have hm_bit : ∀ t : Fin 5, bitOn (maskOf S5 v) t.1 = decide (v ∈ S5 t) := fun t =>
      bitOn_maskOf (by omega) S5 v t
    rcases (mem_filter.mp hv).2 with ⟨hvb, hd1⟩ | ⟨hnb, hd2⟩
    · have hno_lt4 : ∀ t : Fin 5, t ≠ 4 → v ∉ S5 t := by
        intro t ht hvt
        have h2 : 2 ≤ (Finset.univ.filter fun c : Fin 5 => v ∈ S5 c).card := by
          have hsub : ({t, 4} : Finset (Fin 5)) ⊆ Finset.univ.filter fun c => v ∈ S5 c := by
            intro c hc; simp only [mem_insert, mem_singleton] at hc
            rcases hc with rfl | rfl
            · exact mem_filter.mpr ⟨mem_univ _, hvt⟩
            · exact mem_filter.mpr ⟨mem_univ _, hS4.mpr hvb⟩
          have := card_le_card hsub; rw [card_pair ht] at this; exact this
        change (L3.filter fun b => v ∈ b).card = 1 at hd1; omega
      have hmask : maskOf S5 v = 16 := by
        have hf : Finset.univ.filter (fun t : Fin 5 => v ∈ S5 t) = {4} := by
          ext t; simp only [mem_filter, mem_univ, true_and, mem_singleton]
          constructor
          · intro hvt; by_contra hne; exact hno_lt4 t hne hvt
          · rintro rfl; exact hS4.mpr hvb
        rw [maskOf_eq_pow2 S5 v 4 hf]; rfl
      simp [enc1, hvb, hd1, hmask, c1Type]
    · have hnot4 : v ∉ S5 4 := fun h => hnb (hS4.mp h)
      have hdeg_cases : d3 v = 0 ∨ d3 v = 1 ∨ d3 v = 2 := by omega
      rcases hdeg_cases with h0 | h1 | h2
      · have hf : Finset.univ.filter (fun t : Fin 5 => v ∈ S5 t) = ∅ :=
          card_eq_zero.mp (by change (L3.filter fun b => v ∈ b).card = 0 at h0; omega)
        have hmask : maskOf S5 v = 0 := maskOf_eq_zero S5 v hf
        simp [enc1, hnb, h0, hmask, c1Type]
      · have hcard1 : (Finset.univ.filter fun c : Fin 5 => v ∈ S5 c).card = 1 := by
          change (L3.filter fun b => v ∈ b).card = 1 at h1; omega
        obtain ⟨c, hc⟩ := card_eq_one.mp hcard1
        have hc_ne4 : c ≠ 4 := fun h => by
          have : (4 : Fin 5) ∈ Finset.univ.filter (fun t : Fin 5 => v ∈ S5 t) := by rw [hc, h]; exact mem_singleton_self _
          exact hnot4 (mem_filter.mp this).2
        have hmask : maskOf S5 v = pow2 c.1 := maskOf_eq_pow2 S5 v c hc
        have hres := c1_enc_d1' c hc_ne4
        simpa [enc1, hnb, h1, hmask] using hres
      · have hcard2 : (Finset.univ.filter fun c : Fin 5 => v ∈ S5 c).card = 2 := by
          change (L3.filter fun b => v ∈ b).card = 2 at h2; omega
        obtain ⟨c, d, hcd, hset⟩ := card_eq_two.mp hcard2
        have hc4 : c ≠ 4 := fun h => by
          have : (4 : Fin 5) ∈ Finset.univ.filter (fun t : Fin 5 => v ∈ S5 t) := by rw [hset, h]; simp
          exact hnot4 (mem_filter.mp this).2
        have hd4' : d ≠ 4 := fun h => by
          have : (4 : Fin 5) ∈ Finset.univ.filter (fun t : Fin 5 => v ∈ S5 t) := by rw [hset, h]; simp
          exact hnot4 (mem_filter.mp this).2
        have hmask : maskOf S5 v = pow2 c.1 + pow2 d.1 := maskOf_eq_add_pow2 S5 v c d hcd hset
        have hres := c1_enc_d2' c d hcd hc4 hd4'
        simpa [enc1, hnb, h2, hmask] using hres
  -- Sort U by enc1 to get cfg ∈ allC1:
  obtain ⟨vsU, hvsU_inj, hvsU_mem, hvsU_surj, hvsU_sort⟩ := exists_sorted_enum U enc1
  let cfg : List ℕ := List.ofFn fun i : Fin U.card => enc1 (vsU i)
  have hcfg_mem : cfg ∈ allC1 := by
    refine mem_allC1 cfg (by simp [cfg]; exact hU_card_le2) hvsU_sort ?_ ?_ ?_ ?_
    · intro x hx; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; exact (henc1_spec (vsU i) (hvsU_mem i)).1
    · have hmap : (cfg.map fun x => (c1Type x).2.2.2).sum = ∑ i : Fin U.card, (4 - d3 (vsU i)) := by
        simp only [cfg, List.map_ofFn, List.sum_ofFn]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h := (henc1_spec (vsU i) (hvsU_mem i)).2; simp [h]
      rw [hmap]
      have hbij : ∑ i : Fin U.card, (4 - d3 (vsU i)) = ∑ v ∈ U, (4 - d3 v) :=
        Finset.sum_bij (fun i _ => vsU i) (fun i _ => hvsU_mem i) (fun _ _ _ _ h => hvsU_inj h)
          (fun v hv => let ⟨i, hi⟩ := hvsU_surj v hv; ⟨i, mem_univ i, hi⟩) (fun _ _ => rfl)
      omega
    · have hmap : (cfg.map fun x => if (c1Type x).1 = 1 then 0 else (c1Type x).2.2.2).sum =
          ∑ i : Fin U.card, (if vsU i ∈ b₁ then 0 else 4 - d3 (vsU i)) := by
        simp only [cfg, List.map_ofFn, List.sum_ofFn]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h := (henc1_spec (vsU i) (hvsU_mem i)).2
        by_cases hb : vsU i ∈ b₁ <;> simp [h, hb]
      rw [hmap]
      have hbij : ∑ i : Fin U.card, (if vsU i ∈ b₁ then 0 else 4 - d3 (vsU i)) =
          ∑ v ∈ U, (if v ∈ b₁ then 0 else 4 - d3 v) :=
        Finset.sum_bij (fun i _ => vsU i) (fun i _ => hvsU_mem i) (fun _ _ _ _ h => hvsU_inj h)
          (fun v hv => let ⟨i, hi⟩ := hvsU_surj v hv; ⟨i, mem_univ i, hi⟩) (fun _ _ => rfl)
      omega
    · have hmap : (cfg.map fun x => if (c1Type x).2.1 = 0 then 1 else 0).sum =
          (Finset.univ.filter fun i : Fin U.card => d3 (vsU i) = 0).card := by
        simp only [cfg, List.map_ofFn, List.sum_ofFn, Finset.card_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h := (henc1_spec (vsU i) (hvsU_mem i)).2; simp [h]
      rw [hmap]
      have hle : (Finset.univ.filter fun i : Fin U.card => d3 (vsU i) = 0).card ≤
          (Finset.univ.filter fun v : Fin 13 => d3 v = 0).card :=
        card_le_card_of_injOn vsU (fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩)
          (fun _ _ _ _ h => hvsU_inj h)
      omega
  -- Extract witness (pid, xs) from allC1a_ok or allC1b_ok:
  have hwit : ∃ (pid : ℕ) (xs : List ℕ),
      checkFast 5 (if is1b then 12 else 9) (if is1b then 6 else 9) 6 6 4 0 (buildC1Verts is1b pid cfg) xs = true := by
    cases h1b : is1b
    · obtain ⟨w, hw⟩ := zipAll_exists checkC1a allC1 witC1aList allC1a_ok hcfg_mem
      exact ⟨w.1, w.2, by simpa [checkC1a, h1b] using hw⟩
    · obtain ⟨w, hw⟩ := zipAll_exists checkC1b allC1 witC1bList allC1b_ok hcfg_mem
      exact ⟨0, w.2, by simpa [checkC1b, h1b] using hw⟩
  obtain ⟨pid, xs, hchk⟩ := hwit
  -- Combine Fixed (4 vertices) + U (U.card vertices) into Fin (4 + U.card) → Fin 13:
  let r := 4 + U.card
  let vs : Fin r → Fin 13 := fun i =>
    if h0 : i.1 = 0 then a₁
    else if h1 : i.1 = 1 then a₂
    else if h2 : i.1 = 2 then b₁'
    else if h3 : i.1 = 3 then b₂'
    else vsU ⟨i.1 - 4, by omega⟩
  have hvs_inj : Function.Injective vs := by
    intro i j hij
    have hnotF : ∀ k : Fin U.card, vsU k ∉ Fixed := fun k => (mem_sdiff.mp (mem_filter.mp (hvsU_mem k)).1).2
    by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0
    · exact Fin.ext (by omega)
    · simp only [vs, dif_pos hi0, dif_neg hj0] at hij
      split_ifs at hij
      · exact absurd hij ha12
      · exact absurd hij (hdisj_ab a₁ (by simp) b₁' (by simp))
      · exact absurd hij (hdisj_ab a₁ (by simp) b₂' (by simp))
      · exact absurd (hij ▸ (by simp [Fixed] : a₁ ∈ Fixed)) (hnotF _)
    · simp only [vs, dif_neg hi0, dif_pos hj0] at hij
      split_ifs at hij
      · exact absurd hij.symm ha12
      · exact absurd hij.symm (hdisj_ab a₁ (by simp) b₁' (by simp))
      · exact absurd hij.symm (hdisj_ab a₁ (by simp) b₂' (by simp))
      · exact absurd (hij.symm ▸ (by simp [Fixed] : a₁ ∈ Fixed)) (hnotF _)
    · by_cases hi1 : i.1 = 1 <;> by_cases hj1 : j.1 = 1
      · exact Fin.ext (by omega)
      · simp only [vs, dif_neg hi0, dif_neg hj0, dif_pos hi1, dif_neg hj1] at hij
        split_ifs at hij
        · exact absurd hij (hdisj_ab a₂ (by simp) b₁' (by simp))
        · exact absurd hij (hdisj_ab a₂ (by simp) b₂' (by simp))
        · exact absurd (hij ▸ (by simp [Fixed] : a₂ ∈ Fixed)) (hnotF _)
      · simp only [vs, dif_neg hi0, dif_neg hj0, dif_neg hi1, dif_pos hj1] at hij
        split_ifs at hij
        · exact absurd hij.symm (hdisj_ab a₂ (by simp) b₁' (by simp))
        · exact absurd hij.symm (hdisj_ab a₂ (by simp) b₂' (by simp))
        · exact absurd (hij.symm ▸ (by simp [Fixed] : a₂ ∈ Fixed)) (hnotF _)
      · by_cases hi2 : i.1 = 2 <;> by_cases hj2 : j.1 = 2
        · exact Fin.ext (by omega)
        · simp only [vs, dif_neg hi0, dif_neg hj0, dif_neg hi1, dif_neg hj1, dif_pos hi2, dif_neg hj2] at hij
          split_ifs at hij
          · exact absurd hij hb12'
          · exact absurd (hij ▸ (by simp [Fixed] : b₁' ∈ Fixed)) (hnotF _)
        · simp only [vs, dif_neg hi0, dif_neg hj0, dif_neg hi1, dif_neg hj1, dif_neg hi2, dif_pos hj2] at hij
          split_ifs at hij
          · exact absurd hij.symm hb12'
          · exact absurd (hij.symm ▸ (by simp [Fixed] : b₁' ∈ Fixed)) (hnotF _)
        · by_cases hi3 : i.1 = 3 <;> by_cases hj3 : j.1 = 3
          · exact Fin.ext (by omega)
          · simp only [vs, dif_neg hi0, dif_neg hj0, dif_neg hi1, dif_neg hj1, dif_neg hi2, dif_neg hj2, dif_pos hi3, dif_neg hj3] at hij
            exact absurd (hij ▸ (by simp [Fixed] : b₂' ∈ Fixed)) (hnotF _)
          · simp only [vs, dif_neg hi0, dif_neg hj0, dif_neg hi1, dif_neg hj1, dif_neg hi2, dif_neg hj2, dif_neg hi3, dif_pos hj3] at hij
            exact absurd (hij.symm ▸ (by simp [Fixed] : b₂' ∈ Fixed)) (hnotF _)
          · simp only [vs, dif_neg hi0, dif_neg hj0, dif_neg hi1, dif_neg hj1, dif_neg hi2, dif_neg hj2, dif_neg hi3, dif_neg hj3] at hij
            have hval := congrArg (Fin.val : Fin U.card → ℕ) (hvsU_inj hij); dsimp at hval; exact Fin.ext (by omega)
  -- Identify sIdx and s_out (opaque fvars so whnf never unfolds findS1/cfg):
  obtain ⟨r01, hr01_eq⟩ : ∃ p, p = findS1 4 cfg := ⟨_, rfl⟩
  obtain ⟨sIdx, hsIdx_eq⟩ : ∃ x, x = (if Nat.ble r01.1 10 then r01.1 else if Nat.ble r01.2 10 then r01.2 else 0) := ⟨_, rfl⟩
  have hsIdx_lt : sIdx < r := by
    have hsp := findS1_spec 4 cfg
    rw [← hr01_eq] at hsp
    have hlen : cfg.length = U.card := by simp [cfg]
    rw [hsIdx_eq]
    split_ifs with h1 h2
    · rcases hsp.1 with h99 | ⟨_, hlt, _⟩
      · rw [h99] at h1; exact absurd h1 (by decide)
      · omega
    · rcases hsp.2 with h99 | ⟨_, hlt, _⟩
      · rw [h99] at h2; exact absurd h2 (by decide)
      · omega
    · omega
  obtain ⟨s_out, hs_out_eq⟩ : ∃ v, v = vs ⟨sIdx, hsIdx_lt⟩ := ⟨_, rfl⟩
  have hs_notb1 : s_out ∉ b₁ := by
    have hsp := findS1_spec 4 cfg
    rw [← hr01_eq] at hsp
    have hget_out : ∀ k (hk : 4 ≤ k) (hlt : k < 4 + cfg.length),
        (c1Type (cfg.getD (k - 4) 0)).1 = 0 → vs ⟨k, by simp [cfg] at hlt; omega⟩ ∉ b₁ := by
      intro k hk hlt hib
      have h0 : k ≠ 0 := by omega
      have h1' : k ≠ 1 := by omega
      have h2' : k ≠ 2 := by omega
      have h3' : k ≠ 3 := by omega
      simp only [vs, dif_neg h0, dif_neg h1', dif_neg h2', dif_neg h3']
      have hkU : k - 4 < U.card := by simp [cfg] at hlt; omega
      have hget : cfg.getD (k - 4) 0 = enc1 (vsU ⟨k - 4, hkU⟩) := by
        simp [cfg, List.getD_eq_getElem?_getD, hkU]
      rw [hget, (henc1_spec _ (hvsU_mem _)).2] at hib
      intro hmem; simp [hmem] at hib
    rw [hs_out_eq]
    by_cases h1 : Nat.ble r01.1 10 = true
    · rcases hsp.1 with h99 | ⟨hge, hlt, hib⟩
      · rw [h99] at h1; exact absurd h1 (by decide)
      · have hs : sIdx = r01.1 := by simp [hsIdx_eq, h1]
        have hveq : vs ⟨sIdx, hsIdx_lt⟩ = vs ⟨r01.1, by simp [cfg] at hlt; omega⟩ := congrArg vs (Fin.ext hs)
        rw [hveq]; exact hget_out r01.1 hge hlt hib
    · by_cases h2 : Nat.ble r01.2 10 = true
      · rcases hsp.2 with h99 | ⟨hge, hlt, hib⟩
        · rw [h99] at h2; exact absurd h2 (by decide)
        · have hs : sIdx = r01.2 := by simp [hsIdx_eq, h1, h2]
          have hveq : vs ⟨sIdx, hsIdx_lt⟩ = vs ⟨r01.2, by simp [cfg] at hlt; omega⟩ := congrArg vs (Fin.ext hs)
          rw [hveq]; exact hget_out r01.2 hge hlt hib
      · have hs : sIdx = 0 := by simp [hsIdx_eq, h1, h2]
        have hveq : vs ⟨sIdx, hsIdx_lt⟩ = vs ⟨0, by omega⟩ := congrArg vs (Fin.ext hs)
        rw [hveq]; simpa [vs] using hA1.2.2.1
  -- Define column permutation cols : Fin 5 → Fin 5 matching remap1a:
  let cols : Fin 5 → Fin 5 := fun t =>
    if is1b || pid == 0 then t
    else match t.1 with | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | _ => 4
  have hcols_inj : Function.Injective cols := by
    intro a b hab
    cases h1b : is1b <;> by_cases hp : pid = 0 <;>
      fin_cases a <;> fin_cases b <;> simp [cols, h1b, hp] at hab ⊢
  let sz : Fin 5 → ℕ := fun t =>
    match t.1 with | 0 => if is1b then 12 else 9 | 1 => if is1b then 6 else 9 | 2 => 6 | 3 => 6 | _ => 4
  have hsz_le : ∀ t : Fin 5, (S5 (cols t)).card ≤ sz t := fun t => by
    have h := hS5_sz (cols t)
    fin_cases t <;> cases h1b : is1b <;> by_cases hp : pid = 0 <;> simp [cols, sz, h1b, hp] at h ⊢ <;> exact h
  -- Define need : Fin 13 → ℕ matching close_of_k5_star_precover:
  let need : Fin 13 → ℕ := fun v =>
    (12 - 2 * d3 v - if v ∈ b₁ then 1 else 0) - (if v ∈ insert s_out b₁ then 8 else 7)
  let deg2_lb : Fin r → ℕ := fun i => 12 - 2 * d3 (vs i) - if vs i ∈ b₁ then 1 else 0
  let mask_r : Fin r → ℕ := fun i => if is1b then maskOf S5 (vs i) else remap1a pid (maskOf S5 (vs i))
  -- Show buildC1Verts is1b pid cfg = List.ofFn (fun i => (deg2_lb i, mask_r i, need (vs i))):
  have hmask_a : ∀ v, (v ∈ t₄.1 ∧ d3 v = 1 ∧ v ∉ b₁ ∧ ∀ B : ↑L3, v ∈ B.1 → B.1 = t₄.1) →
      maskOf S5 v = 1 := fun v hv => by
    have hf : Finset.univ.filter (fun t : Fin 5 => v ∈ S5 t) = {0} := by
      ext t; simp only [mem_filter, mem_univ, true_and, mem_singleton, S5, mem_biUnion]
      constructor
      · rintro ⟨B, hcB, hvB⟩
        have hBeq : B = ⟨t₄.1, hT_sub t₄.2⟩ := Subtype.ext (hv.2.2.2 B hvB)
        rw [hBeq] at hcB; exact hcB.symm.trans hc5_t4
      · rintro rfl; exact ⟨⟨t₄.1, hT_sub t₄.2⟩, hc5_t4, hv.1⟩
    rw [maskOf_eq_pow2 S5 v 0 hf]; rfl
  have hmask_a1 := hmask_a a₁ hA1
  have hmask_a2 := hmask_a a₂ hA2
  have hmask_b : ∀ v, (v ∈ t₅.1 ∧ d3 v = 1 ∧ v ∉ b₁ ∧ ∀ B : ↑L3, v ∈ B.1 → B.1 = t₅.1) →
      maskOf S5 v = if is1b then 1 else 2 := fun v hv => by
    have hf : Finset.univ.filter (fun t : Fin 5 => v ∈ S5 t) = {if is1b then 0 else 1} := by
      ext t; simp only [mem_filter, mem_univ, true_and, mem_singleton, S5, mem_biUnion]
      constructor
      · rintro ⟨B, hcB, hvB⟩
        have hBeq : B = ⟨t₅.1, hT_sub t₅.2⟩ := Subtype.ext (hv.2.2.2 B hvB)
        rw [hBeq] at hcB; exact hcB.symm.trans hc5_t5
      · rintro rfl; exact ⟨⟨t₅.1, hT_sub t₅.2⟩, hc5_t5, hv.1⟩
    rw [maskOf_eq_pow2 S5 v (if is1b then 0 else 1) hf]
    cases is1b <;> rfl
  have hmask_b1' := hmask_b b₁' hB1
  have hmask_b2' := hmask_b b₂' hB2
  have hbuild_eq : buildC1Verts is1b pid cfg = List.ofFn fun i : Fin r => (deg2_lb i, mask_r i, need (vs i)) := by
    let mk (i deg2 m nd : ℕ) : ℕ × ℕ × ℕ := (deg2, if is1b then m else remap1a pid m, if Nat.beq i sIdx then nd - 1 else nd)
    have hdef : buildC1Verts is1b pid cfg =
        [mk 0 10 1 3, mk 1 10 1 3, mk 2 10 (if is1b then 1 else 2) 3, mk 3 10 (if is1b then 1 else 2) 3] ++
          List.ofFn fun i : Fin U.card =>
            let (ib, d, m, _) := c1Type (enc1 (vsU i))
            let deg2 := 12 - 2 * d - ib
            mk (4 + i.1) deg2 m (deg2 - if Nat.beq ib 1 then 8 else 7) :=
      buildC1Verts_ofFn' is1b pid (fun i : Fin U.card => enc1 (vsU i)) r01 hr01_eq sIdx hsIdx_eq
    rw [hdef]
    apply List.ext_getElem
    · rw [List.length_append, List.length_ofFn, List.length_ofFn]; show 4 + U.card = r; omega
    · intro i hi1 hi2
      have hir : i < r := by rw [List.length_ofFn] at hi2; exact hi2
      rw [List.getElem_ofFn]
      have hvs_eq : vs ⟨i, hir⟩ = s_out ↔ i = sIdx := by
        rw [hs_out_eq]
        constructor
        · intro h; exact congrArg (Fin.val : Fin r → ℕ) (hvs_inj h)
        · intro h; exact congrArg vs (Fin.ext h)
      by_cases hi4 : i < 4
      · rw [List.getElem_append_left (show i < [mk 0 10 1 3, mk 1 10 1 3, mk 2 10 (if is1b then 1 else 2) 3, mk 3 10 (if is1b then 1 else 2) 3].length by exact hi4)]
        interval_cases i
        · have h0s : a₁ = s_out ↔ 0 = sIdx := by simpa [vs] using hvs_eq
          simp only [List.getElem_cons_zero, mk, deg2_lb, mask_r, need, vs, ↓reduceDIte,
            hA1.2.1, hA1.2.2.1, ↓reduceIte, hmask_a1, mem_insert, h0s, Nat.beq_eq]
          by_cases hs : sIdx = 0
          · rw [hs]; simp
          · simp [Ne.symm hs]
        · have h1s : a₂ = s_out ↔ 1 = sIdx := by simpa [vs] using hvs_eq
          simp only [List.getElem_cons_succ, List.getElem_cons_zero, mk, deg2_lb, mask_r, need, vs,
            (by decide : ¬ (1 = 0)), ↓reduceDIte, hA2.2.1, hA2.2.2.1, ↓reduceIte, hmask_a2, mem_insert, h1s, Nat.beq_eq]
          by_cases hs : sIdx = 1
          · rw [hs]; simp
          · simp [Ne.symm hs]
        · have h2s : b₁' = s_out ↔ 2 = sIdx := by simpa [vs] using hvs_eq
          simp only [List.getElem_cons_succ, List.getElem_cons_zero, mk, deg2_lb, mask_r, need, vs,
            (by decide : ¬ (2 = 0)), (by decide : ¬ (2 = 1)), ↓reduceDIte, hB1.2.1, hB1.2.2.1, ↓reduceIte,
            hmask_b1', mem_insert, h2s, Nat.beq_eq]
          by_cases hs : sIdx = 2
          · rw [hs]; simp
          · simp [Ne.symm hs]
        · have h3s : b₂' = s_out ↔ 3 = sIdx := by simpa [vs] using hvs_eq
          simp only [List.getElem_cons_succ, List.getElem_cons_zero, mk, deg2_lb, mask_r, need, vs,
            (by decide : ¬ (3 = 0)), (by decide : ¬ (3 = 1)), (by decide : ¬ (3 = 2)), ↓reduceDIte,
            hB2.2.1, hB2.2.2.1, ↓reduceIte, hmask_b2', mem_insert, h3s, Nat.beq_eq]
          by_cases hs : sIdx = 3
          · rw [hs]; simp
          · simp [Ne.symm hs]
      · rw [List.getElem_append_right (show [mk 0 10 1 3, mk 1 10 1 3, mk 2 10 (if is1b then 1 else 2) 3, mk 3 10 (if is1b then 1 else 2) 3].length ≤ i by show 4 ≤ i; omega)]
        simp only [List.length_cons, List.length_nil, List.getElem_ofFn, mk]
        have h0 : i ≠ 0 := by omega
        have h1' : i ≠ 1 := by omega
        have h2' : i ≠ 2 := by omega
        have h3' : i ≠ 3 := by omega
        have hspec := (henc1_spec (vsU ⟨i - 4, by omega⟩) (hvsU_mem _)).2
        have h4add : 4 + (i - 4) = i := by omega
        have hvs_eq' : vsU ⟨i - 4, by omega⟩ = s_out ↔ i = sIdx := by
          simpa [vs, dif_neg h0, dif_neg h1', dif_neg h2', dif_neg h3'] using hvs_eq
        simp only [deg2_lb, mask_r, need, vs, dif_neg h0, dif_neg h1', dif_neg h2', dif_neg h3',
          hspec, h4add, mem_insert, hvs_eq', Nat.beq_eq]
        by_cases hvb : vsU ⟨i - 4, by omega⟩ ∈ b₁
        · have hns : i ≠ sIdx := fun h => hs_notb1 (hvs_eq'.mpr h ▸ hvb)
          simp [hvb, hns]
        · have hle2 : d3 (vsU ⟨i - 4, by omega⟩) ≤ 2 := by
            rcases (mem_filter.mp (hvsU_mem ⟨i - 4, by omega⟩)).2 with ⟨hb, _⟩ | ⟨_, h2⟩
            · exact absurd hb hvb
            · exact h2
          simp only [hvb, ↓reduceIte, (by decide : ¬ (0 = 1)), Nat.sub_zero]
          by_cases hs : i = sIdx
          · simp only [hs, ↓reduceIte, true_or]
            refine Prod.ext rfl (Prod.ext rfl ?_); dsimp; omega
          · simp only [hs, ↓reduceIte, false_or]
  rw [hbuild_eq] at hchk
  obtain ⟨hneed_ok, hfree_pos, hcnt⟩ := checkFast_sound (Or.inl rfl) (by omega) sz
    (if is1b then 12 else 9) (if is1b then 6 else 9) 6 6 4 0 rfl rfl rfl rfl rfl (by omega)
    deg2_lb mask_r (fun i => need (vs i)) xs hchk
  -- Apply build_precover_of_bitmask_fin:
  have hcov_need : ∀ v : Fin 13, 0 < need v → ∃ i : Fin r, vs i = v := by
    intro v hv
    by_cases hvF : v ∈ Fixed
    · simp only [Fixed, mem_insert, mem_singleton] at hvF
      rcases hvF with rfl | rfl | rfl | rfl
      · exact ⟨⟨0, by omega⟩, by simp only [vs, ↓reduceDIte]⟩
      · exact ⟨⟨1, by omega⟩, by simp only [vs, dif_neg (by decide : ¬ (1 = 0)), ↓reduceDIte]⟩
      · exact ⟨⟨2, by omega⟩, by simp only [vs, dif_neg (by decide : ¬ (2 = 0)), dif_neg (by decide : ¬ (2 = 1)), ↓reduceDIte]⟩
      · exact ⟨⟨3, by omega⟩, by simp only [vs, dif_neg (by decide : ¬ (3 = 0)), dif_neg (by decide : ¬ (3 = 1)), dif_neg (by decide : ¬ (3 = 2)), ↓reduceDIte]⟩
    · have hvU : v ∈ U := by
        refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ v, hvF⟩, ?_⟩
        by_cases hvb : v ∈ b₁
        · left; refine ⟨hvb, ?_⟩
          have hd1ge : 1 ≤ d3 v := card_pos.mpr ⟨b₁, mem_filter.mpr ⟨hb₁L3, hvb⟩⟩
          simp only [need, hvb, mem_insert, or_true, ↓reduceIte] at hv; omega
        · right; refine ⟨hvb, ?_⟩
          simp only [need, hvb, mem_insert, or_false, ↓reduceIte] at hv
          split_ifs at hv <;> omega
      obtain ⟨k, hk⟩ := hvsU_surj v hvU
      refine ⟨⟨4 + k.1, Nat.add_lt_add_left k.2 4⟩, ?_⟩
      have h0' : 4 + k.1 ≠ 0 := by omega
      have h1' : 4 + k.1 ≠ 1 := by omega
      have h2' : 4 + k.1 ≠ 2 := by omega
      have h3' : 4 + k.1 ≠ 3 := by omega
      simp only [vs, dif_neg h0', dif_neg h1', dif_neg h2', dif_neg h3']
      have hk_eq : (⟨4 + k.1 - 4, by omega⟩ : Fin U.card) = k := Fin.ext (by dsimp; omega)
      rw [hk_eq, hk]
  have hfree : ∀ i : Fin r, ∀ t : Fin 5, bitOn (xs.getD i.1 0) t.1 = true → vs i ∉ S5 (cols t) := by
    intro i t hbit
    have hm := (hfree_pos i t hbit).1
    have hbit_eq : bitOn (mask_r i) t.1 = bitOn (maskOf S5 (vs i)) (cols t).1 := by
      dsimp only [mask_r, cols]
      cases h1b : is1b
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or, bitOn_remap1a]
        by_cases hp : pid = 0 <;> simp [hp]
        · fin_cases t <;> rfl
      · simp
    rw [hbit_eq, bitOn_maskOf (by omega) S5 (vs i) (cols t)] at hm
    simpa using hm
  obtain ⟨N0, _, hN0_match, hN0_disjS, _, _, hN0_cov⟩ :=
    build_precover_of_bitmask_fin L hsize hlin hcov b₁ hb₁L hb₁4 hb3 S5 cols hcols_inj sz hsz_le
      need vs hvs_inj hcov_need deg2_lb
      (fun i => by
        have h4 := hd4 (vs i)
        dsimp only [deg2_lb, d3]; rw [← hL3_eq]
        by_cases hvb : vs i ∈ b₁ <;> simp [hvb] <;> omega)
      (fun i => xs.getD i.1 0) hfree hneed_ok (fun i t hb => (hfree_pos i t hb).2) hcnt
  -- Close via close_of_k5_star_precover!
  have hrem_le : ∀ v : Fin 13,
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤
        if v ∈ insert s_out b₁ then 8 else 7 := by
    intro v
    have hdeg := deg_eq_12_n4_one L hsize hlin hcov b₁ hb₁L hb₁4 hb3 v
    have h4 := hd4 v
    rw [← hL3_eq] at hdeg
    have hcov_v := hN0_cov v
    have hsplit : ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card +
        ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N0).card =
        (L.filter fun e => e.card = 2 ∧ v ∈ e).card :=
      card_sdiff_add_card_inter _ _
    dsimp only [need, d3] at hcov_v
    by_cases hvb : v ∈ b₁
    · have hins : v ∈ insert s_out b₁ := mem_insert_of_mem hvb
      simp only [hvb, hins, ↓reduceIte] at hcov_v hdeg ⊢; omega
    · by_cases hvs : v = s_out
      · have hins : v ∈ insert s_out b₁ := hvs ▸ mem_insert_self s_out b₁
        simp only [hvb, hins, ↓reduceIte] at hcov_v hdeg ⊢; omega
      · have hins : v ∉ insert s_out b₁ := fun h => by rcases mem_insert.mp h with rfl | hb; exact hvs rfl; exact hvb hb
        simp only [hvb, hins, ↓reduceIte] at hcov_v hdeg ⊢; omega
  have hP8 : ∀ v : Fin 13, ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤ 8 := fun v => by
    have hv := hrem_le v; split_ifs at hv
    · exact hv
    · exact hv.trans (by decide)
  have hP7 : ∀ v : Fin 13, v ∉ insert s_out b₁ →
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤ 7 := fun v hv => by
    have h := hrem_le v; rwa [if_neg hv] at h
  exact close_of_k5_star_L3 L L3 hL3_eq hlin b₁ hb₁L hb₁4 hMcore c5 hc5_proper N0 hN0_match hN0_disjS s_out hP8 hP7

end E19H3SmallCases
end

section
/- Proof of H3 Case 4 (`2 ≤ |P2 ∩ b₁| ∧ 2 ≤ d1_4 ∧ d1_5 ≤ 1`) via `allC4_ok` and `close_of_k6_star_precover`. -/

open Finset
open scoped Classical
open E19H3Bal6Engine E19H3Proof E19H3SmallTables E19H3SmallCases

namespace E19H3Case4

private lemma c4_enc_d1 (c : Fin 6) (hc : c ≠ 4) :
    let m := pow2 c.1
    let idx := match m with | 1 => 1 | 2 => 2 | 4 => 3 | 8 => 4 | 32 => 5 | _ => 1
    idx < 16 ∧ c4Type idx = (1, m, 3) := by
  fin_cases c <;> first | exact absurd rfl hc | decide

private lemma c4_enc_d2 (c d : Fin 6) (hcd : c ≠ d) (hc : c ≠ 4) (hd : d ≠ 4) :
    let m := pow2 c.1 + pow2 d.1
    let idx := match m with
      | 3 => 6 | 5 => 7 | 9 => 8 | 33 => 9 | 6 => 10
      | 10 => 11 | 34 => 12 | 12 => 13 | 36 => 14 | 40 => 15 | _ => 6
    idx < 16 ∧ c4Type idx = (2, m, 2) := by
  fin_cases c <;> fin_cases d <;>
    first | exact absurd rfl hcd | exact absurd rfl hc | exact absurd rfl hd | decide

private lemma findS4_lt (bestIdx bestKey i : ℕ) (xs : List (ℕ × ℕ)) (hb : bestIdx < i + xs.length) :
    findS4 bestIdx bestKey i xs < i + xs.length := by
  induction xs generalizing bestIdx bestKey i with
  | nil => simpa [findS4] using hb
  | cons p xs ih =>
    unfold findS4
    dsimp only
    split_ifs
    · exact lt_of_lt_of_le (ih i (keyC4 p.1 p.2) (i + 1) (by omega)) (by simp; omega)
    · exact lt_of_lt_of_le (ih bestIdx bestKey (i + 1) (by simp at hb; omega)) (by simp; omega)

private lemma buildC4Verts_goB1_eq (n : ℕ) :
    buildC4Verts.goB1 n = List.ofFn fun _ : Fin n => (9, 16, 2) := by
  induction n with
  | zero => simp [buildC4Verts.goB1]
  | succ n ih => rw [buildC4Verts.goB1, List.ofFn_succ, ih]

private lemma buildC4Verts_goOut_eq (pid sIdx start : ℕ) {n : ℕ} (f : Fin n → ℕ × ℕ) :
    buildC4Verts.goOut pid sIdx start (List.ofFn f) =
      List.ofFn fun i : Fin n =>
        let (d, m) := f i
        (12 - 2 * d, remapC4 pid m, (6 - 2 * d) - (if Nat.beq (start + i.1) sIdx then 1 else 0)) := by
  induction n generalizing start with
  | zero => simp [buildC4Verts.goOut]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, buildC4Verts.goOut]
    refine congrArg₂ List.cons (by simp) ?_
    rw [ih (start + 1) (fun i => f i.succ)]
    congr 1; funext i
    simp only [Fin.val_succ]
    have hadd : start + 1 + i.1 = start + (i.1 + 1) := by omega
    rw [hadd]

private lemma buildC4Verts_ofFn' (pid nb1 : ℕ) {n : ℕ} (f : Fin n → ℕ)
    (outs : List (ℕ × ℕ)) (houts : outs = (1, 1) :: (1, 1) :: ((List.ofFn f).map fun i => let (d, m, _) := c4Type i; (d, m)))
    (sIdx : ℕ) (hsIdx : sIdx = findS4 0 (keyC4 1 1) 0 outs) :
    buildC4Verts pid nb1 (List.ofFn f) =
      (List.ofFn fun _ : Fin nb1 => (9, 16, 2)) ++
        (List.ofFn fun i : Fin (2 + n) =>
          let dm : ℕ × ℕ := if h0 : i.1 = 0 then (1, 1) else if h1 : i.1 = 1 then (1, 1)
            else let (d, m, _) := c4Type (f ⟨i.1 - 2, by omega⟩); (d, m)
          (12 - 2 * dm.1, remapC4 pid dm.2, (6 - 2 * dm.1) - (if Nat.beq i.1 sIdx then 1 else 0))) := by
  subst hsIdx; subst houts
  unfold buildC4Verts
  rw [buildC4Verts_goB1_eq nb1]
  congr 1
  have hof : (1, 1) :: (1, 1) :: ((List.ofFn f).map fun i => let (d, m, _) := c4Type i; (d, m)) =
      List.ofFn fun i : Fin (2 + n) =>
        if h0 : i.1 = 0 then (1, 1) else if h1 : i.1 = 1 then (1, 1)
        else let (d, m, _) := c4Type (f ⟨i.1 - 2, by omega⟩); (d, m) := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      rw [List.getElem_ofFn]
      by_cases h0 : i = 0
      · subst h0; simp
      · by_cases h1 : i = 1
        · subst h1; simp
        · obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
          simp [h0, h1]
  rw [hof]
  simpa using buildC4Verts_goOut_eq pid (findS4 0 (keyC4 1 1) 0 _) 0
    (fun i : Fin (2 + n) =>
      if h0 : i.1 = 0 then (1, 1) else if h1 : i.1 = 1 then (1, 1)
      else let (d, m, _) := c4Type (f ⟨i.1 - 2, by omega⟩); (d, m))

private lemma cntBitC4_ofFn (t : ℕ) {n : ℕ} (f : Fin n → ℕ) :
    cntBitC4 t (List.ofFn f) = (Finset.univ.filter fun i : Fin n => bOn (c4Type (f i)).2.1 t = true).card := by
  induction n with
  | zero => simp [cntBitC4]
  | succ n ih =>
    rw [List.ofFn_succ, cntBitC4, ih]
    conv_rhs => rw [Finset.card_filter, Fin.sum_univ_succ, ← Finset.card_filter]

private lemma mem_genC4_4 (maxExt : ℕ) (cfg : List ℕ) (hlen : cfg.length ≤ 4) (hsort : cfg.Pairwise (· ≤ ·))
    (hlt : ∀ x ∈ cfg, x < 16)
    (hed : (cfg.map fun x => (c4Type x).2.2).sum ≤ maxExt)
    (hd0 : (cfg.map fun x => if (c4Type x).1 = 0 then 1 else 0).sum ≤ 1)
    (hd1c5 : (cfg.map fun x => if (c4Type x).1 = 1 ∧ bOn (c4Type x).2.1 5 = true then 1 else 0).sum ≤ 1)
    (hc5 : (cfg.map fun x => if bOn (c4Type x).2.1 5 = true then 1 else 0).sum ≤ 3) :
    cfg ∈ genC4_4 maxExt 0 0 0 0 0 := by
  rcases cfg with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩
  · exact List.mem_cons_self
  · rcases hca : c4Type a with ⟨da, ma, dfa⟩
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hca] at hed hd0 hd1c5 hc5
    exact List.mem_cons_of_mem _ (mem_genC4Step maxExt (genC4_3 maxExt) 0 0 0 0 0 16 a [] (Nat.zero_le _) (hlt a List.mem_cons_self)
      (by simp only [hca]; exact ⟨by omega, by omega, by omega, by omega⟩) (by simp only [hca]; exact List.mem_cons_self))
  · rcases hca : c4Type a with ⟨da, ma, dfa⟩
    rcases hcb : c4Type b with ⟨db, mb, dfb⟩
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hca, hcb] at hed hd0 hd1c5 hc5
    have hab : a ≤ b := (List.pairwise_cons.mp hsort).1 b List.mem_cons_self
    have ha : a < 16 := hlt a List.mem_cons_self
    have hb : b < 16 := hlt b (List.mem_cons_of_mem _ List.mem_cons_self)
    refine List.mem_cons_of_mem _ (mem_genC4Step maxExt (genC4_3 maxExt) 0 0 0 0 0 16 a [b] (Nat.zero_le _) ha
      (by simp only [hca]; exact ⟨by omega, by omega, by omega, by omega⟩) ?_)
    simp only [hca]
    exact List.mem_cons_of_mem _ (mem_genC4Step maxExt (genC4_2 maxExt) a (0 + dfa) (0 + if da = 0 then 1 else 0)
      (0 + if da = 1 ∧ bOn ma 5 = true then 1 else 0) (0 + if bOn ma 5 = true then 1 else 0) (16 - a) b [] hab (by omega)
      (by simp only [hcb]; exact ⟨by omega, by omega, by omega, by omega⟩) (by simp only [hcb]; exact List.mem_cons_self))
  · rcases hca : c4Type a with ⟨da, ma, dfa⟩
    rcases hcb : c4Type b with ⟨db, mb, dfb⟩
    rcases hcc : c4Type c with ⟨dc, mc, dfc⟩
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hca, hcb, hcc] at hed hd0 hd1c5 hc5
    obtain ⟨habc, hbc⟩ := List.pairwise_cons.mp hsort
    have hab : a ≤ b := habc b List.mem_cons_self
    have hbc' : b ≤ c := (List.pairwise_cons.mp hbc).1 c List.mem_cons_self
    have ha : a < 16 := hlt a List.mem_cons_self
    have hb : b < 16 := hlt b (List.mem_cons_of_mem _ List.mem_cons_self)
    have hc : c < 16 := hlt c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    refine List.mem_cons_of_mem _ (mem_genC4Step maxExt (genC4_3 maxExt) 0 0 0 0 0 16 a [b, c] (Nat.zero_le _) ha
      (by simp only [hca]; exact ⟨by omega, by omega, by omega, by omega⟩) ?_)
    simp only [hca]
    refine List.mem_cons_of_mem _ (mem_genC4Step maxExt (genC4_2 maxExt) a (0 + dfa) (0 + if da = 0 then 1 else 0)
      (0 + if da = 1 ∧ bOn ma 5 = true then 1 else 0) (0 + if bOn ma 5 = true then 1 else 0) (16 - a) b [c] hab (by omega)
      (by simp only [hcb]; exact ⟨by omega, by omega, by omega, by omega⟩) ?_)
    simp only [hcb]
    exact List.mem_cons_of_mem _ (mem_genC4Step maxExt (genC4_1 maxExt) b (0 + dfa + dfb)
      ((0 + if da = 0 then 1 else 0) + if db = 0 then 1 else 0)
      ((0 + if da = 1 ∧ bOn ma 5 = true then 1 else 0) + if db = 1 ∧ bOn mb 5 = true then 1 else 0)
      ((0 + if bOn ma 5 = true then 1 else 0) + if bOn mb 5 = true then 1 else 0) (16 - b) c [] hbc' (by omega)
      (by simp only [hcc]; exact ⟨by omega, by omega, by omega, by omega⟩) (by simp only [hcc]; exact List.mem_cons_self))
  · rcases hca : c4Type a with ⟨da, ma, dfa⟩
    rcases hcb : c4Type b with ⟨db, mb, dfb⟩
    rcases hcc : c4Type c with ⟨dc, mc, dfc⟩
    rcases hcd0 : c4Type d with ⟨dd, md, dfd⟩
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hca, hcb, hcc, hcd0] at hed hd0 hd1c5 hc5
    obtain ⟨habcd, hbcd⟩ := List.pairwise_cons.mp hsort
    obtain ⟨hbc', hcd⟩ := List.pairwise_cons.mp hbcd
    have hab : a ≤ b := habcd b List.mem_cons_self
    have hbc : b ≤ c := hbc' c List.mem_cons_self
    have hcd' : c ≤ d := (List.pairwise_cons.mp hcd).1 d List.mem_cons_self
    have ha : a < 16 := hlt a List.mem_cons_self
    have hb : b < 16 := hlt b (List.mem_cons_of_mem _ List.mem_cons_self)
    have hc : c < 16 := hlt c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hd : d < 16 := hlt d (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    refine List.mem_cons_of_mem _ (mem_genC4Step maxExt (genC4_3 maxExt) 0 0 0 0 0 16 a [b, c, d] (Nat.zero_le _) ha
      (by simp only [hca]; exact ⟨by omega, by omega, by omega, by omega⟩) ?_)
    simp only [hca]
    refine List.mem_cons_of_mem _ (mem_genC4Step maxExt (genC4_2 maxExt) a (0 + dfa) (0 + if da = 0 then 1 else 0)
      (0 + if da = 1 ∧ bOn ma 5 = true then 1 else 0) (0 + if bOn ma 5 = true then 1 else 0) (16 - a) b [c, d] hab (by omega)
      (by simp only [hcb]; exact ⟨by omega, by omega, by omega, by omega⟩) ?_)
    simp only [hcb]
    refine List.mem_cons_of_mem _ (mem_genC4Step maxExt (genC4_1 maxExt) b (0 + dfa + dfb)
      ((0 + if da = 0 then 1 else 0) + if db = 0 then 1 else 0)
      ((0 + if da = 1 ∧ bOn ma 5 = true then 1 else 0) + if db = 1 ∧ bOn mb 5 = true then 1 else 0)
      ((0 + if bOn ma 5 = true then 1 else 0) + if bOn mb 5 = true then 1 else 0) (16 - b) c [d] hbc (by omega)
      (by simp only [hcc]; exact ⟨by omega, by omega, by omega, by omega⟩) ?_)
    simp only [hcc]
    exact List.mem_cons_of_mem _ (mem_genC4Step maxExt genC4_0 c (0 + dfa + dfb + dfc)
      (((0 + if da = 0 then 1 else 0) + if db = 0 then 1 else 0) + if dc = 0 then 1 else 0)
      (((0 + if da = 1 ∧ bOn ma 5 = true then 1 else 0) + if db = 1 ∧ bOn mb 5 = true then 1 else 0) + if dc = 1 ∧ bOn mc 5 = true then 1 else 0)
      (((0 + if bOn ma 5 = true then 1 else 0) + if bOn mb 5 = true then 1 else 0) + if bOn mc 5 = true then 1 else 0) (16 - c) d [] hcd' (by omega)
      (by simp only [hcd0]; exact ⟨by omega, by omega, by omega, by omega⟩) (by simp only [hcd0]; exact List.mem_cons_self))
  · simp at hlen; omega

private lemma nb1_4_ok :
    checkFast 6 9 6 6 6 4 3 (buildC4Verts 0 4 []) [6, 6, 10, 12, 50, 60] = true := by
  decide

/-- Factor out Case 4's 6-coloring (`t₄` merged into `0`, `1..3` sorted on `U`, `4 = b₁`, `5 = t₅`). -/
lemma exists_case4_coloring (L3 T : Finset (Finset (Fin 13)))
    (b₁ : Finset (Fin 13)) (hb₁L3 : b₁ ∈ L3) (hb₁4 : b₁.card = 4)
    (hT_eq : T = L3.erase b₁)
    (hT3 : ∀ A ∈ T, A.card = 3)
    (hd4 : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 4)
    (c3 : ↑T → Fin 6)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hsz : ∀ c : Fin 6, (Finset.univ.filter fun A : ↑T => c3 A = c).card =
      if c.val < 4 then 2 else 1)
    (t₄ t₅ : ↑T) (ht4c : c3 t₄ = 4) (ht5c : c3 t₅ = 5)
    (hd1_4 : 2 ≤ (t₄.1.filter fun v => (L3.filter fun b => v ∈ b).card = 1).card)
    (U : Finset (Fin 13)) :
    ∃ c6 : ↑L3 → Fin 6,
      (∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c6 A ≠ c6 B) ∧
      (∀ A : ↑L3, c6 A = 4 ↔ A.1 = b₁) ∧
      (∀ A : ↑L3, c6 A = 5 ↔ A.1 = t₅.1) ∧
      c6 ⟨t₄.1, erase_subset b₁ L3 (hT_eq ▸ t₄.2)⟩ = 0 ∧
      (∀ c : Fin 6, ((Finset.univ.filter fun A : ↑L3 => c6 A = c).biUnion (·.1)).card ≤
        match c.1 with | 0 => 9 | 4 => 4 | 5 => 3 | _ => 6) ∧
      Monotone (fun j : Fin 3 =>
        (U.filter fun v => v ∈ (Finset.univ.filter fun A : ↑L3 => c6 A = ⟨j.1 + 1, by omega⟩).biUnion (·.1)).card) := by
  have hT_sub : T ⊆ L3 := by rw [hT_eq]; exact erase_subset b₁ L3
  have hmemT : ∀ {A : ↑L3}, A.1 ≠ b₁ → A.1 ∈ T := fun {A} hne => by
    rw [hT_eq]; exact mem_erase.mpr ⟨hne, A.2⟩
  have hne_b1 : ∀ A : ↑T, A.1 ≠ b₁ := fun A => (mem_erase.mp (by rw [← hT_eq]; exact A.2)).1
  obtain ⟨c₁, hc1_disj⟩ := exists_disj_col4_of_d1_ge2 L3 T hT_sub hT3 hd4 c3 t₄ (by rw [ht4c]; decide) hd1_4
  let swap0 : Fin 4 ≃ Fin 4 := Equiv.swap c₁ 0
  let Sraw : Fin 3 → Finset (Fin 13) := fun j =>
    (Finset.univ.filter fun A : ↑T => c3 A = ⟨(swap0.symm ⟨j.1 + 1, by omega⟩).1, by omega⟩).biUnion (·.1)
  obtain ⟨σ3, hσ3_mono⟩ := exists_monotone_perm 3 (fun j : Fin 3 => (U.filter fun v => v ∈ Sraw j).card)
  let τ : Fin 4 ≃ Fin 4 :=
    swap0.trans
      { toFun := fun x => if hx : x.1 = 0 then 0 else ⟨(σ3.symm ⟨x.1 - 1, by omega⟩).1 + 1, by omega⟩
        invFun := fun y => if hy : y.1 = 0 then 0 else ⟨(σ3 ⟨y.1 - 1, by omega⟩).1 + 1, by omega⟩
        left_inv := fun x => by
          by_cases hx : x.1 = 0
          · simp [hx]; exact Fin.ext hx.symm
          · simp only [dif_neg hx]
            have hne0 : (σ3.symm ⟨x.1 - 1, by omega⟩).1 + 1 ≠ 0 := by omega
            simp only [dif_neg hne0]
            apply Fin.ext; dsimp
            rw [Equiv.apply_symm_apply]; dsimp; omega
        right_inv := fun y => by
          by_cases hy : y.1 = 0
          · simp [hy]; exact Fin.ext hy.symm
          · simp only [dif_neg hy]
            have hne0 : (σ3 ⟨y.1 - 1, by omega⟩).1 + 1 ≠ 0 := by omega
            simp only [dif_neg hne0]
            apply Fin.ext; dsimp
            rw [Equiv.symm_apply_apply]; dsimp; omega }
  have hτ_c1 : τ c₁ = 0 := by simp [τ, swap0]
  have hτ_inv_succ : ∀ j : Fin 3, τ.symm ⟨j.1 + 1, by omega⟩ = swap0.symm ⟨(σ3 j).1 + 1, by omega⟩ := by
    intro j; simp [τ]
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
  let c6 : ↑L3 → Fin 6 := fun A =>
    if hAb : A.1 = b₁ then 4
    else
      let AT : ↑T := ⟨A.1, hmemT hAb⟩
      let col := c3 AT
      if hlt : col.1 < 4 then ⟨(τ ⟨col.1, hlt⟩).1, by omega⟩
      else if col = 4 then 0
      else 5
  have hS_eq3 : ∀ j : Fin 3,
      (Finset.univ.filter fun A : ↑L3 => c6 A = ⟨j.1 + 1, by omega⟩).biUnion (·.1) = Sraw (σ3 j) := by
    intro j; ext v
    simp only [Sraw, mem_biUnion, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨A, hcA, hvA⟩
      by_cases hAb : A.1 = b₁
      · simp only [c6, dif_pos hAb] at hcA; have := congrArg Fin.val hcA; dsimp at this; omega
      · simp only [c6, dif_neg hAb] at hcA
        by_cases hlt : (c3 ⟨A.1, hmemT hAb⟩).1 < 4
        · simp only [dif_pos hlt] at hcA
          have hτeq : τ ⟨(c3 ⟨A.1, hmemT hAb⟩).1, hlt⟩ = ⟨j.1 + 1, by omega⟩ := Fin.ext (congrArg (Fin.val : Fin 6 → ℕ) hcA)
          have hinv : (⟨(c3 ⟨A.1, hmemT hAb⟩).1, hlt⟩ : Fin 4) = τ.symm ⟨j.1 + 1, by omega⟩ := (Equiv.eq_symm_apply τ).mpr hτeq
          rw [hτ_inv_succ j] at hinv
          exact ⟨⟨A.1, hmemT hAb⟩, Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) hinv), hvA⟩
        · simp only [dif_neg hlt] at hcA
          split_ifs at hcA <;> (have := congrArg (Fin.val : Fin 6 → ℕ) hcA; dsimp at this; omega)
    · rintro ⟨AT, hAT, hvA⟩
      have hAb : AT.1 ≠ b₁ := hne_b1 AT
      have hlt : (c3 AT).1 < 4 := by rw [hAT]; exact (swap0.symm ⟨(σ3 j).1 + 1, by omega⟩).2
      refine ⟨⟨AT.1, hT_sub AT.2⟩, ?_, hvA⟩
      simp only [c6, dif_neg hAb, dif_pos hlt]
      have h4 : (⟨(c3 AT).1, hlt⟩ : Fin 4) = τ.symm ⟨j.1 + 1, by omega⟩ := by
        rw [hτ_inv_succ j]; exact Fin.ext (congrArg (Fin.val : Fin 6 → ℕ) hAT)
      exact Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) ((Equiv.apply_eq_iff_eq_symm_apply τ).mpr h4))
  refine ⟨c6, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A B hAB hinter heq
    have hdisj : Disjoint A.1 B.1 → False := fun hd =>
      not_nonempty_iff_eq_empty.mpr (Finset.disjoint_iff_inter_eq_empty.mp hd) hinter
    by_cases hAb : A.1 = b₁ <;> by_cases hBb : B.1 = b₁
    · exact hAB (Subtype.ext (hAb.trans hBb.symm))
    · simp only [c6, dif_pos hAb, dif_neg hBb] at heq
      split_ifs at heq <;> (have := congrArg Fin.val heq; dsimp at this; omega)
    · simp only [c6, dif_neg hAb, dif_pos hBb] at heq
      split_ifs at heq <;> (have := congrArg Fin.val heq; dsimp at this; omega)
    · let AT : ↑T := ⟨A.1, hmemT hAb⟩
      let BT : ↑T := ⟨B.1, hmemT hBb⟩
      have hne3 : c3 AT ≠ c3 BT := hc3 AT BT (fun h => hAB (Subtype.ext (congrArg (Subtype.val : ↑T → Finset (Fin 13)) h))) hinter
      simp only [c6, dif_neg hAb, dif_neg hBb] at heq
      change (if hlt : (c3 AT).1 < 4 then (⟨(τ ⟨(c3 AT).1, hlt⟩).1, by omega⟩ : Fin 6) else if c3 AT = 4 then 0 else 5) =
        (if hlt : (c3 BT).1 < 4 then (⟨(τ ⟨(c3 BT).1, hlt⟩).1, by omega⟩ : Fin 6) else if c3 BT = 4 then 0 else 5) at heq
      by_cases ha4 : (c3 AT).1 < 4 <;> by_cases hb4 : (c3 BT).1 < 4
      · simp only [dif_pos ha4, dif_pos hb4] at heq
        have hτ : τ ⟨(c3 AT).1, ha4⟩ = τ ⟨(c3 BT).1, hb4⟩ := Fin.ext (congrArg (Fin.val : Fin 6 → ℕ) heq)
        exact hne3 (Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) (τ.injective hτ)))
      · simp only [dif_pos ha4, dif_neg hb4] at heq
        split_ifs at heq with hB4
        · have hτ0 : τ ⟨(c3 AT).1, ha4⟩ = τ c₁ := by rw [hτ_c1]; exact Fin.ext (congrArg (Fin.val : Fin 6 → ℕ) heq)
          have hAc1 : c3 AT = ⟨c₁.1, by omega⟩ := Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) (τ.injective hτ0))
          have hBt4 : B.1 = t₄.1 := congrArg (Subtype.val : ↑T → Finset (Fin 13)) (ht4_uniq BT hB4)
          exact hdisj (hBt4 ▸ (hc1_disj AT hAc1).symm)
        · have := congrArg (Fin.val : Fin 6 → ℕ) heq; dsimp at this; omega
      · simp only [dif_neg ha4, dif_pos hb4] at heq
        split_ifs at heq with hA4
        · have hτ0 : τ ⟨(c3 BT).1, hb4⟩ = τ c₁ := by rw [hτ_c1]; exact Fin.ext (congrArg (Fin.val : Fin 6 → ℕ) heq).symm
          have hBc1 : c3 BT = ⟨c₁.1, by omega⟩ := Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) (τ.injective hτ0))
          have hAt4 : A.1 = t₄.1 := congrArg (Subtype.val : ↑T → Finset (Fin 13)) (ht4_uniq AT hA4)
          exact hdisj (hAt4 ▸ (hc1_disj BT hBc1))
        · have := congrArg (Fin.val : Fin 6 → ℕ) heq; dsimp at this; omega
      · simp only [dif_neg ha4, dif_neg hb4] at heq
        have ha45 : c3 AT = 4 ∨ c3 AT = 5 := by have := (c3 AT).2; rcases show (c3 AT).1 = 4 ∨ (c3 AT).1 = 5 by omega with h | h <;> [left; right] <;> exact Fin.ext h
        have hb45 : c3 BT = 4 ∨ c3 BT = 5 := by have := (c3 BT).2; rcases show (c3 BT).1 = 4 ∨ (c3 BT).1 = 5 by omega with h | h <;> [left; right] <;> exact Fin.ext h
        rcases ha45 with hA | hA <;> rcases hb45 with hB | hB
        · exact hne3 (hA.trans hB.symm)
        · rw [hA, hB] at heq; exact absurd heq (by decide)
        · rw [hA, hB] at heq; exact absurd heq (by decide)
        · exact hne3 (hA.trans hB.symm)
  · intro A
    by_cases hAb : A.1 = b₁
    · simp [c6, hAb]
    · simp only [c6, dif_neg hAb, hAb, iff_false]
      split_ifs <;> intro h <;> (have := congrArg Fin.val h; dsimp at this; omega)
  · intro A
    by_cases hAb : A.1 = b₁
    · simp only [c6, dif_pos hAb]
      exact ⟨fun h => absurd h (by decide), fun h => absurd (hAb.symm.trans h) (hne_b1 t₅).symm⟩
    · simp only [c6, dif_neg hAb]
      by_cases hlt : (c3 ⟨A.1, hmemT hAb⟩).1 < 4
      · simp only [dif_pos hlt]
        exact ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega,
          fun h => by have hAT : (⟨A.1, hmemT hAb⟩ : ↑T) = t₅ := Subtype.ext h; rw [hAT, ht5c] at hlt; omega⟩
      · simp only [dif_neg hlt]
        split_ifs with h4
        · exact ⟨fun h => absurd h (by decide),
            fun h => by have hAT : (⟨A.1, hmemT hAb⟩ : ↑T) = t₅ := Subtype.ext h; rw [hAT, ht5c] at h4; exact absurd h4 (by decide)⟩
        · have h5 : c3 ⟨A.1, hmemT hAb⟩ = 5 := by
            have := (c3 ⟨A.1, hmemT hAb⟩).2; exact Fin.ext (by have : (c3 ⟨A.1, hmemT hAb⟩).1 ≠ 4 := fun hv => h4 (Fin.ext hv); omega)
          exact ⟨fun _ => congrArg Subtype.val (ht5_uniq _ h5), fun _ => rfl⟩
  · have hne : t₄.1 ≠ b₁ := hne_b1 t₄
    simp only [c6, dif_neg hne]
    have h4 : c3 ⟨t₄.1, hmemT (A := ⟨t₄.1, hT_sub t₄.2⟩) hne⟩ = 4 := by convert ht4c
    simp [h4]
  · intro c
    have hcase : c.1 = 0 ∨ (1 ≤ c.1 ∧ c.1 ≤ 3) ∨ c.1 = 4 ∨ c.1 = 5 := by have := c.2; omega
    rcases hcase with h0 | ⟨h1, h3⟩ | h4 | h5
    · have hceq : c = 0 := Fin.ext h0; rw [hceq]
      -- c = 0: at most 3 triples (2 from c₁ + t₄) -> card ≤ 9
      have hcard : (Finset.univ.filter fun A : ↑L3 => c6 A = 0).card ≤ 3 := by
        have hsub : (Finset.univ.filter fun A : ↑L3 => c6 A = 0) ⊆
            insert ⟨t₄.1, hT_sub t₄.2⟩
              ((Finset.univ.filter fun B : ↑T => c3 B = ⟨c₁.1, by omega⟩).image fun B => ⟨B.1, hT_sub B.2⟩) := by
          intro A hA
          have hc0 : c6 A = 0 := (mem_filter.mp hA).2
          by_cases hAb : A.1 = b₁
          · simp only [c6, dif_pos hAb] at hc0; exact absurd hc0 (by decide)
          · simp only [c6, dif_neg hAb] at hc0
            by_cases hlt : (c3 ⟨A.1, hmemT hAb⟩).1 < 4
            · simp only [dif_pos hlt] at hc0
              have hτ0 : τ ⟨(c3 ⟨A.1, hmemT hAb⟩).1, hlt⟩ = τ c₁ := by rw [hτ_c1]; exact Fin.ext (congrArg (Fin.val : Fin 6 → ℕ) hc0)
              have hAc1 : c3 ⟨A.1, hmemT hAb⟩ = ⟨c₁.1, by omega⟩ := Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) (τ.injective hτ0))
              exact mem_insert_of_mem (mem_image.mpr ⟨⟨A.1, hmemT hAb⟩, mem_filter.mpr ⟨mem_univ _, hAc1⟩, Subtype.ext rfl⟩)
            · simp only [dif_neg hlt] at hc0
              split_ifs at hc0 with h4
              · exact mem_insert_self _ _ |> fun hm => by
                  have hEq : A = ⟨t₄.1, hT_sub t₄.2⟩ := Subtype.ext (congrArg (Subtype.val : ↑T → Finset (Fin 13)) (ht4_uniq _ h4))
                  rwa [hEq]
              · exact absurd hc0 (by decide)
        calc (Finset.univ.filter fun A : ↑L3 => c6 A = 0).card
            ≤ (insert ⟨t₄.1, hT_sub t₄.2⟩ ((Finset.univ.filter fun B : ↑T => c3 B = ⟨c₁.1, by omega⟩).image fun B => ⟨B.1, hT_sub B.2⟩)).card := card_le_card hsub
          _ ≤ 1 + (Finset.univ.filter fun B : ↑T => c3 B = ⟨c₁.1, by omega⟩).card := (card_insert_le _ _).trans (by have := card_image_le (f := fun B : ↑T => (⟨B.1, hT_sub B.2⟩ : ↑L3)) (s := Finset.univ.filter fun B : ↑T => c3 B = ⟨c₁.1, by omega⟩); omega)
          _ = 3 := by have h := hsz ⟨c₁.1, by omega⟩; simp only [c₁.2, ↓reduceIte] at h; omega
      calc ((Finset.univ.filter fun A : ↑L3 => c6 A = 0).biUnion (·.1)).card
          ≤ ∑ A ∈ Finset.univ.filter (fun A : ↑L3 => c6 A = 0), A.1.card := card_biUnion_le
        _ = 3 * (Finset.univ.filter fun A : ↑L3 => c6 A = 0).card := by
            have h3 : ∀ A ∈ Finset.univ.filter (fun A : ↑L3 => c6 A = 0), A.1.card = 3 := fun A hA => by
              have hne : A.1 ≠ b₁ := fun h => by
                have hc0 := (mem_filter.mp hA).2; simp only [c6, dif_pos h] at hc0; exact absurd hc0 (by decide)
              exact hT3 A.1 (hmemT hne)
            rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ 9 := by omega
    · have hceq : c = ⟨c.1 - 1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hle : ((Finset.univ.filter fun A : ↑L3 => c6 A = c).biUnion (·.1)).card ≤ 6 := by
        rw [hceq, hS_eq3 ⟨c.1 - 1, by omega⟩]; dsimp only [Sraw]
        calc ((Finset.univ.filter fun A : ↑T => c3 A = ⟨(swap0.symm ⟨(σ3 ⟨c.1 - 1, by omega⟩).1 + 1, by omega⟩).1, by omega⟩).biUnion (·.1)).card
            ≤ ∑ A ∈ Finset.univ.filter (fun A : ↑T => c3 A = ⟨(swap0.symm ⟨(σ3 ⟨c.1 - 1, by omega⟩).1 + 1, by omega⟩).1, by omega⟩), A.1.card := card_biUnion_le
          _ = 3 * (Finset.univ.filter fun A : ↑T => c3 A = ⟨(swap0.symm ⟨(σ3 ⟨c.1 - 1, by omega⟩).1 + 1, by omega⟩).1, by omega⟩).card := by
              rw [Finset.sum_congr rfl fun A _ => hT3 A.1 A.2, Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ 6 := by have h := hsz ⟨(swap0.symm ⟨(σ3 ⟨c.1 - 1, by omega⟩).1 + 1, by omega⟩).1, by omega⟩; simp only [(swap0.symm _).2, ↓reduceIte] at h; omega
      have hmatch : (match c.1 with | 0 => 9 | 4 => 4 | 5 => 3 | _ => 6) = 6 := by
        rcases show c.1 = 1 ∨ c.1 = 2 ∨ c.1 = 3 by omega with h | h | h <;> (rw [h]; rfl)
      rw [hmatch]; exact hle
    · have hceq : c = 4 := Fin.ext h4; rw [hceq]
      have hsub : (Finset.univ.filter fun A : ↑L3 => c6 A = 4).biUnion (·.1) ⊆ b₁ := by
        intro v hv; obtain ⟨A, hcA, hvA⟩ := mem_biUnion.mp hv
        have hc4 : c6 A = 4 := (mem_filter.mp hcA).2
        by_cases hAb : A.1 = b₁
        · rwa [hAb] at hvA
        · simp only [c6, dif_neg hAb] at hc4; split_ifs at hc4 <;> (have := congrArg Fin.val hc4; dsimp at this; omega)
      exact (card_le_card hsub).trans (le_of_eq hb₁4)
    · have hceq : c = 5 := Fin.ext h5; rw [hceq]
      have hsub : (Finset.univ.filter fun A : ↑L3 => c6 A = 5).biUnion (·.1) ⊆ t₅.1 := by
        intro v hv; obtain ⟨A, hcA, hvA⟩ := mem_biUnion.mp hv
        have hc5 : c6 A = 5 := (mem_filter.mp hcA).2
        by_cases hAb : A.1 = b₁
        · simp only [c6, dif_pos hAb] at hc5; exact absurd hc5 (by decide)
        · simp only [c6, dif_neg hAb] at hc5
          by_cases hlt : (c3 ⟨A.1, hmemT hAb⟩).1 < 4
          · simp only [dif_pos hlt] at hc5; have := congrArg Fin.val hc5; dsimp at this; omega
          · simp only [dif_neg hlt] at hc5
            split_ifs at hc5 with h4
            · exact absurd hc5 (by decide)
            · have h5 : c3 ⟨A.1, hmemT hAb⟩ = 5 := by
                have := (c3 ⟨A.1, hmemT hAb⟩).2; exact Fin.ext (by have : (c3 ⟨A.1, hmemT hAb⟩).1 ≠ 4 := fun hv => h4 (Fin.ext hv); omega)
              rwa [congrArg Subtype.val (ht5_uniq _ h5)] at hvA
      exact (card_le_card hsub).trans (le_of_eq (hT3 t₅.1 t₅.2))
  · intro i j hij
    simpa only [hS_eq3 i, hS_eq3 j] using hσ3_mono i j hij

set_option maxHeartbeats 800000 in
/-- Close Case 4 (`2 ≤ |P2 ∩ b₁| ∧ 2 ≤ d1_4 ∧ d1_5 ≤ 1`) via `allC4_ok` (`nb1 ≤ 3`) and `nb1_4_ok` (`nb1 = 4`). -/
theorem close_H3_case4_nb2_recolor (L L3 T : Finset (Finset (Fin 13)))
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
    (hL3 : L3.card = 11)
    (hW12 : 12 ≤ (L3.biUnion id).card)
    (b₁ : Finset (Fin 13)) (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hT_eq : T = L3.erase b₁)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (hd4 : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 4)
    (c3 : ↑T → Fin 6)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hsz : ∀ c : Fin 6, (Finset.univ.filter fun A : ↑T => c3 A = c).card =
      if c.val < 4 then 2 else 1)
    (t₄ t₅ : ↑T) (ht4c : c3 t₄ = 4) (ht5c : c3 t₅ = 5)
    (hb1_ge2 : 2 ≤ (b₁.filter fun v => (L3.filter fun b => v ∈ b).card ≤ 2).card)
    (hd1_4 : 2 ≤ (t₄.1.filter fun v => (L3.filter fun b => v ∈ b).card = 1).card)
    (hd1_5 : (t₅.1.filter fun v => (L3.filter fun b => v ∈ b).card = 1).card ≤ 1) :
    False := by
  let d3 (v : Fin 13) := (L3.filter fun b => v ∈ b).card
  have hb₁L3 : b₁ ∈ L3 := by rw [hL3_eq]; exact mem_filter.mpr ⟨hb₁L, by omega⟩
  have hT_sub : T ⊆ L3 := by rw [hT_eq]; exact erase_subset b₁ L3
  have hT3 : ∀ A ∈ T, A.card = 3 := fun A hA => by
    rw [hT_eq] at hA; obtain ⟨hne, hL3A⟩ := mem_erase.mp hA
    rw [hL3_eq] at hL3A; obtain ⟨hLA, h3A⟩ := mem_filter.mp hL3A
    have := hb3 A hLA hne; omega
  have hne_b1 : ∀ A : ↑T, A.1 ≠ b₁ := fun A => (mem_erase.mp (by rw [← hT_eq]; exact A.2)).1
  have hsum_def : ∑ v : Fin 13, (4 - d3 v) = 18 := by
    have h := sum_deficit_H3 L (by rwa [← hL3_eq]) b₁ hb₁L hb₁4 hb3 (by simpa [← hL3_eq] using hd4)
    simpa [d3, hL3_eq] using h
  have hd0_le1 : (Finset.univ.filter fun v : Fin 13 => d3 v = 0).card ≤ 1 := by
    have hcomp : Finset.univ.filter (fun v : Fin 13 => d3 v = 0) ⊆ Finset.univ \ L3.biUnion id := by
      intro v hv; rw [mem_sdiff]; refine ⟨mem_univ v, fun hmem => ?_⟩
      obtain ⟨b, hbL3, hvb⟩ := mem_biUnion.mp hmem
      have hpos : 0 < d3 v := card_pos.mpr ⟨b, mem_filter.mpr ⟨hbL3, hvb⟩⟩
      have := (mem_filter.mp hv).2; omega
    have hle := card_le_card hcomp
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin] at hle; omega
  -- Pick a₁ ≠ a₂ ∈ t₄ with d3 = 1:
  obtain ⟨a₁, ha1, a₂, ha2, ha12⟩ := one_lt_card.mp (by change 2 ≤ (t₄.1.filter fun v => d3 v = 1).card at hd1_4; omega : 1 < (t₄.1.filter fun v => d3 v = 1).card)
  have hA_prop : ∀ v, v ∈ t₄.1.filter (fun v => d3 v = 1) → v ∈ t₄.1 ∧ d3 v = 1 ∧ v ∉ b₁ ∧ ∀ B : ↑L3, v ∈ B.1 → B.1 = t₄.1 := by
    intro v hv
    obtain ⟨hvt, hd1⟩ := mem_filter.mp hv
    have huniq : ∀ B : ↑L3, v ∈ B.1 → B.1 = t₄.1 := fun B hvB => by
      by_contra hne
      have hsub : ({t₄.1, B.1} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b := by
        intro b hb; simp only [mem_insert, mem_singleton] at hb
        rcases hb with rfl | rfl
        · exact mem_filter.mpr ⟨hT_sub t₄.2, hvt⟩
        · exact mem_filter.mpr ⟨B.2, hvB⟩
      have := card_le_card hsub; rw [card_pair (Ne.symm hne)] at this; change (L3.filter fun b => v ∈ b).card = 1 at hd1; omega
    exact ⟨hvt, hd1, fun hvb => hne_b1 t₄ (huniq ⟨b₁, hb₁L3⟩ hvb).symm, huniq⟩
  have hA1 := hA_prop a₁ ha1
  have hA2 := hA_prop a₂ ha2
  let B1d1 : Finset (Fin 13) := b₁.filter fun v => d3 v = 1
  let nb1 : ℕ := B1d1.card
  have hnb1_le4 : nb1 ≤ 4 := (card_le_card (filter_subset _ b₁)).trans (le_of_eq hb₁4)
  let U : Finset (Fin 13) := (Finset.univ \ (b₁ ∪ {a₁, a₂})).filter fun v => d3 v ≤ 2
  obtain ⟨c6, hc6_proper, hc6_4, hc6_5, hc6_t4, hS6_sz, hS6_mono⟩ :=
    exists_case4_coloring L3 T b₁ hb₁L3 hb₁4 hT_eq hT3 hd4 c3 hc3 hsz t₄ t₅ ht4c ht5c hd1_4 U
  let S6 : Fin 6 → Finset (Fin 13) := fun c => (Finset.univ.filter fun A : ↑L3 => c6 A = c).biUnion (·.1)
  have hS6_4 : ∀ v : Fin 13, v ∈ S6 4 ↔ v ∈ b₁ := by
    intro v; simp only [S6, mem_biUnion, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨A, hcA, hvA⟩ => (hc6_4 A).mp hcA ▸ hvA, fun hb => ⟨⟨b₁, hb₁L3⟩, (hc6_4 _).mpr rfl, hb⟩⟩
  have hS6_5 : ∀ v : Fin 13, v ∈ S6 5 ↔ v ∈ t₅.1 := by
    intro v; simp only [S6, mem_biUnion, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨A, hcA, hvA⟩ => (hc6_5 A).mp hcA ▸ hvA, fun ht => ⟨⟨t₅.1, hT_sub t₅.2⟩, (hc6_5 _).mpr rfl, ht⟩⟩
  -- Deficit lower bound on b₁ in terms of nb1:
  have hb1_def_lb : (if nb1 = 0 then 4 else if nb1 = 1 then 5 else 3 * nb1) ≤ ∑ v ∈ b₁, (4 - d3 v) := by
    have hP2sub : b₁.filter (fun v => d3 v ≤ 2) ⊆ b₁ := filter_subset _ _
    have hB1sub : B1d1 ⊆ b₁.filter fun v => d3 v ≤ 2 := fun v hv =>
      mem_filter.mpr ⟨(mem_filter.mp hv).1, by have := (mem_filter.mp hv).2; omega⟩
    have hsum_split : ∑ v ∈ b₁.filter (fun v => d3 v ≤ 2), (4 - d3 v) =
        3 * nb1 + 2 * ((b₁.filter fun v => d3 v ≤ 2) \ B1d1).card := by
      have hu : B1d1 ∪ ((b₁.filter fun v => d3 v ≤ 2) \ B1d1) = b₁.filter fun v => d3 v ≤ 2 :=
        union_sdiff_of_subset hB1sub
      conv_lhs => rw [← hu]
      rw [Finset.sum_union disjoint_sdiff_self_right]
      have h1 : ∑ v ∈ B1d1, (4 - d3 v) = 3 * nb1 := by
        rw [Finset.sum_congr rfl (fun v hv => show 4 - d3 v = 3 by have := (mem_filter.mp hv).2; omega), Finset.sum_const, smul_eq_mul, mul_comm]
      have h2 : ∑ v ∈ (b₁.filter fun v => d3 v ≤ 2) \ B1d1, (4 - d3 v) =
          2 * ((b₁.filter fun v => d3 v ≤ 2) \ B1d1).card := by
        have hv2 : ∀ v ∈ (b₁.filter fun v => d3 v ≤ 2) \ B1d1, 4 - d3 v = 2 := fun v hv => by
          obtain ⟨h1', h2'⟩ := mem_sdiff.mp hv
          have hvb := (mem_filter.mp h1').1
          have hle2 := (mem_filter.mp h1').2
          have hd1ge : 1 ≤ d3 v := card_pos.mpr ⟨b₁, mem_filter.mpr ⟨hb₁L3, hvb⟩⟩
          have hne1 : d3 v ≠ 1 := fun h => h2' (mem_filter.mpr ⟨hvb, h⟩)
          omega
        rw [Finset.sum_congr rfl hv2, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [h1, h2]
    have hle_b1 : ∑ v ∈ b₁.filter (fun v => d3 v ≤ 2), (4 - d3 v) ≤ ∑ v ∈ b₁, (4 - d3 v) :=
      Finset.sum_le_sum_of_subset hP2sub
    have hcard_sdiff : ((b₁.filter fun v => d3 v ≤ 2) \ B1d1).card + nb1 = (b₁.filter fun v => d3 v ≤ 2).card := by
      rw [card_sdiff_add_card_eq_card hB1sub]
    change 2 ≤ (b₁.filter fun v => d3 v ≤ 2).card at hb1_ge2
    split_ifs <;> omega
  -- Upper bound on U deficit:
  have hU_ed : ∑ v ∈ U, (4 - d3 v) ≤ 12 - (if nb1 = 0 then 4 else if nb1 = 1 then 5 else 3 * nb1) := by
    have hdisj1 : Disjoint b₁ ({a₁, a₂} : Finset (Fin 13)) := disjoint_right.mpr fun v hv => by
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl; exact hA1.2.2.1; exact hA2.2.2.1
    have hdisj2 : Disjoint (b₁ ∪ {a₁, a₂}) U := disjoint_left.mpr fun v hv hU => (mem_sdiff.mp (mem_filter.mp hU).1).2 hv
    have hle := Finset.sum_le_sum_of_subset (f := fun v => 4 - d3 v) (subset_univ ((b₁ ∪ {a₁, a₂}) ∪ U))
    rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_pair ha12, hsum_def] at hle
    have h1 : 4 - d3 a₁ = 3 := by omega
    have h2 : 4 - d3 a₂ = 3 := by omega
    omega
  have hU_2card : 2 * U.card ≤ ∑ v ∈ U, (4 - d3 v) := by
    calc 2 * U.card = ∑ _v ∈ U, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ U, (4 - d3 v) := Finset.sum_le_sum fun v hv => by have := (mem_filter.mp hv).2; omega
  have hU_card_le4 : U.card ≤ 4 := by
    split_ifs at hU_ed <;> omega
  -- Encode U into c4Type 0..15:
  let enc4 (v : Fin 13) : ℕ :=
    if d3 v = 0 then 0
    else if d3 v = 1 then
      match maskOf S6 v with | 1 => 1 | 2 => 2 | 4 => 3 | 8 => 4 | 32 => 5 | _ => 1
    else
      match maskOf S6 v with
      | 3 => 6 | 5 => 7 | 9 => 8 | 33 => 9 | 6 => 10
      | 10 => 11 | 34 => 12 | 12 => 13 | 36 => 14 | 40 => 15 | _ => 6
  have henc4_spec : ∀ v ∈ U, enc4 v < 16 ∧ c4Type (enc4 v) = (d3 v, maskOf S6 v, 4 - d3 v) := by
    intro v hv
    have hvnb : v ∉ b₁ := fun hb => (mem_sdiff.mp (mem_filter.mp hv).1).2 (mem_union_left _ hb)
    have hle2 : d3 v ≤ 2 := (mem_filter.mp hv).2
    have hcols : (Finset.univ.filter fun c : Fin 6 => v ∈ S6 c).card = d3 v :=
      card_colors_eq_d3 L3 c6 hc6_proper v
    have hnot4 : v ∉ S6 4 := fun h => hvnb ((hS6_4 v).mp h)
    have hd012 : d3 v = 0 ∨ d3 v = 1 ∨ d3 v = 2 := by omega
    rcases hd012 with h0 | h1 | h2
    · have hf : Finset.univ.filter (fun c : Fin 6 => v ∈ S6 c) = ∅ := card_eq_zero.mp (by omega)
      have hm : maskOf S6 v = 0 := maskOf_eq_zero S6 v hf
      simp [enc4, h0, hm, c4Type]
    · obtain ⟨c, hc⟩ := card_eq_one.mp (by omega : (Finset.univ.filter fun c : Fin 6 => v ∈ S6 c).card = 1)
      have hc4 : c ≠ 4 := fun h => hnot4 (mem_filter.mp (show (4 : Fin 6) ∈ Finset.univ.filter fun t => v ∈ S6 t by rw [hc, h]; exact mem_singleton_self _)).2
      have hm : maskOf S6 v = pow2 c.1 := maskOf_eq_pow2 S6 v c hc
      simpa [enc4, h1, hm] using c4_enc_d1 c hc4
    · obtain ⟨c, d, hcd, hset⟩ := card_eq_two.mp (by omega : (Finset.univ.filter fun c : Fin 6 => v ∈ S6 c).card = 2)
      have hc4 : c ≠ 4 := fun h => hnot4 (mem_filter.mp (show (4 : Fin 6) ∈ Finset.univ.filter fun t => v ∈ S6 t by rw [hset, h]; simp)).2
      have hd4' : d ≠ 4 := fun h => hnot4 (mem_filter.mp (show (4 : Fin 6) ∈ Finset.univ.filter fun t => v ∈ S6 t by rw [hset, h]; simp)).2
      have hm : maskOf S6 v = pow2 c.1 + pow2 d.1 := maskOf_eq_add_pow2 S6 v c d hcd hset
      simpa [enc4, h2, hm] using c4_enc_d2 c d hcd hc4 hd4'
  -- Sort U by enc4:
  obtain ⟨vsU, hvsU_inj, hvsU_mem, hvsU_surj, hvsU_sort⟩ := exists_sorted_enum U enc4
  let cfg : List ℕ := List.ofFn fun i : Fin U.card => enc4 (vsU i)
  -- Obtain witness (pid, xs) from allC4_ok (nb1 ≤ 3) or nb1_4_ok (nb1 = 4):
  have hwit : ∃ (pid : ℕ) (xs : List ℕ), checkFast 6 9 6 6 6 4 3 (buildC4Verts pid nb1 cfg) xs = true := by
    by_cases h4 : nb1 = 4
    · have hU0 : U.card = 0 := by
        have h2 : 2 * U.card ≤ ∑ v ∈ U, (4 - d3 v) := by
          calc 2 * U.card = ∑ _v ∈ U, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ v ∈ U, (4 - d3 v) := Finset.sum_le_sum fun v hv => by have := (mem_filter.mp hv).2; omega
        simp only [h4, (by decide : ¬ (4 = 0)), (by decide : ¬ (4 = 1)), ↓reduceIte] at hU_ed; omega
      have hcfg0 : cfg = [] := by simp [cfg, hU0]
      exact ⟨0, [6, 6, 10, 12, 50, 60], by rw [h4, hcfg0]; exact nb1_4_ok⟩
    · have hnb3 : nb1 ≤ 3 := by omega
      have hcanon : canonC4 cfg = true := by
        have hcnt : ∀ (j : ℕ) (hj : j < 3), cntBitC4 (j + 1) cfg = (U.filter fun v => v ∈ S6 ⟨j + 1, by omega⟩).card := by
          intro j hj
          rw [cntBitC4_ofFn]
          refine Finset.card_bij (fun i _ => vsU i) ?_ (fun _ _ _ _ h => hvsU_inj h) ?_
          · intro i hi
            have hbit := (mem_filter.mp hi).2
            rw [(henc4_spec (vsU i) (hvsU_mem i)).2, bOn_eq_bitOn,
              bitOn_maskOf (by omega) S6 (vsU i) ⟨j + 1, by omega⟩, decide_eq_true_eq] at hbit
            exact mem_filter.mpr ⟨hvsU_mem i, hbit⟩
          · intro v hv
            obtain ⟨hvU, hvS⟩ := mem_filter.mp hv
            obtain ⟨i, rfl⟩ := hvsU_surj v hvU
            refine ⟨i, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
            rw [(henc4_spec (vsU i) hvU).2, bOn_eq_bitOn,
              bitOn_maskOf (by omega) S6 (vsU i) ⟨j + 1, by omega⟩, decide_eq_true_eq]
            exact hvS
        unfold canonC4
        have hU_eq : ∀ j : Fin 3, (U.filter fun v => v ∈ S6 ⟨j.1 + 1, by omega⟩).card =
            (U.filter fun v => v ∈ (Finset.univ.filter fun A : ↑L3 => c6 A = ⟨j.1 + 1, by omega⟩).biUnion (·.1)).card :=
          fun j => congrArg Finset.card (by ext v; simp only [mem_filter, S6])
        have h12 : cntBitC4 1 cfg ≤ cntBitC4 2 cfg := by
          rw [hcnt 0 (by omega), hcnt 1 (by omega)]; exact (hU_eq 0).trans_le ((hS6_mono (by decide : (0 : Fin 3) ≤ 1)).trans (hU_eq 1).symm.le)
        have h23 : cntBitC4 2 cfg ≤ cntBitC4 3 cfg := by
          rw [hcnt 1 (by omega), hcnt 2 (by omega)]; exact (hU_eq 1).trans_le ((hS6_mono (by decide : (1 : Fin 3) ≤ 2)).trans (hU_eq 2).symm.le)
        simp only [Bool.and_eq_true, Nat.ble_eq]
        exact ⟨h12, h23⟩
      have hmem_gen : ∀ maxExt, ∑ v ∈ U, (4 - d3 v) ≤ maxExt → cfg ∈ genC4_4 maxExt 0 0 0 0 0 := fun maxExt hmax => by
        refine mem_genC4_4 maxExt cfg (by simp [cfg]; exact hU_card_le4) hvsU_sort
          (fun x hx => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; exact (henc4_spec (vsU i) (hvsU_mem i)).1)
          ?_ ?_ ?_ ?_
        · have hmap : (cfg.map fun x => (c4Type x).2.2).sum = ∑ i : Fin U.card, (4 - d3 (vsU i)) := by
            simp only [cfg, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
            exact Finset.sum_congr rfl fun i _ => by rw [(henc4_spec (vsU i) (hvsU_mem i)).2]
          have hbij : ∑ i : Fin U.card, (4 - d3 (vsU i)) = ∑ v ∈ U, (4 - d3 v) :=
            Finset.sum_bij (fun i _ => vsU i) (fun i _ => hvsU_mem i) (fun _ _ _ _ h => hvsU_inj h)
              (fun v hv => let ⟨i, hi⟩ := hvsU_surj v hv; ⟨i, mem_univ i, hi⟩) (fun _ _ => rfl)
          rw [hmap, hbij]; exact hmax
        · have hmap : (cfg.map fun x => if (c4Type x).1 = 0 then 1 else 0).sum =
              (Finset.univ.filter fun i : Fin U.card => d3 (vsU i) = 0).card := by
            simp only [cfg, List.map_ofFn, List.sum_ofFn, Function.comp_apply, Finset.card_filter]
            exact Finset.sum_congr rfl fun i _ => by rw [(henc4_spec (vsU i) (hvsU_mem i)).2]
          rw [hmap]
          exact (card_le_card_of_injOn vsU (fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩)
            (fun _ _ _ _ h => hvsU_inj h)).trans hd0_le1
        · have hmap : (cfg.map fun x => if (c4Type x).1 = 1 ∧ bOn (c4Type x).2.1 5 = true then 1 else 0).sum =
              (Finset.univ.filter fun i : Fin U.card => d3 (vsU i) = 1 ∧ vsU i ∈ t₅.1).card := by
            simp only [cfg, List.map_ofFn, List.sum_ofFn, Function.comp_apply, Finset.card_filter]
            refine Finset.sum_congr rfl fun i _ => ?_
            have h5bit : bitOn (maskOf S6 (vsU i)) 5 = decide (vsU i ∈ t₅.1) := by
              have := bitOn_maskOf (by omega) S6 (vsU i) 5
              simpa [hS6_5] using this
            rw [(henc4_spec (vsU i) (hvsU_mem i)).2, bOn_eq_bitOn, h5bit]; simp
          rw [hmap]
          exact (card_le_card_of_injOn vsU (fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).2.2, (mem_filter.mp hi).2.1⟩)
            (fun _ _ _ _ h => hvsU_inj h)).trans hd1_5
        · have hmap : (cfg.map fun x => if bOn (c4Type x).2.1 5 = true then 1 else 0).sum =
              (Finset.univ.filter fun i : Fin U.card => vsU i ∈ t₅.1).card := by
            simp only [cfg, List.map_ofFn, List.sum_ofFn, Function.comp_apply, Finset.card_filter]
            refine Finset.sum_congr rfl fun i _ => ?_
            have h5bit : bitOn (maskOf S6 (vsU i)) 5 = decide (vsU i ∈ t₅.1) := by
              have := bitOn_maskOf (by omega) S6 (vsU i) 5
              simpa [hS6_5] using this
            rw [(henc4_spec (vsU i) (hvsU_mem i)).2, bOn_eq_bitOn, h5bit]; simp
          rw [hmap]
          exact (card_le_card_of_injOn vsU (fun i hi => (mem_filter.mp hi).2)
            (fun _ _ _ _ h => hvsU_inj h)).trans (le_of_eq (hT3 t₅.1 t₅.2))
      have hpair_mem : (nb1, cfg) ∈ allC4 := by
        unfold allC4
        interval_cases hnb : nb1
        · simp only [hnb, ↓reduceIte] at hU_ed
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_map.mpr ⟨cfg, List.mem_filter.mpr ⟨hmem_gen 8 (by omega), hcanon⟩, rfl⟩)))
        · simp only [hnb, (by decide : ¬ (1 = 0)), ↓reduceIte] at hU_ed
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
            (List.mem_map.mpr ⟨cfg, List.mem_filter.mpr ⟨hmem_gen 7 (by omega), hcanon⟩, rfl⟩)))
        · simp only [hnb, (by decide : ¬ (2 = 0)), (by decide : ¬ (2 = 1)), ↓reduceIte] at hU_ed
          exact List.mem_append_left _ (List.mem_append_right _
            (List.mem_map.mpr ⟨cfg, List.mem_filter.mpr ⟨hmem_gen 6 (by omega), hcanon⟩, rfl⟩))
        · simp only [hnb, (by decide : ¬ (3 = 0)), (by decide : ¬ (3 = 1)), ↓reduceIte] at hU_ed
          exact List.mem_append_right _
            (List.mem_map.mpr ⟨cfg, List.mem_filter.mpr ⟨hmem_gen 3 (by omega), hcanon⟩, rfl⟩)
      obtain ⟨w, hw⟩ := zipAll_exists checkC4 allC4 witC4List allC4_ok hpair_mem
      exact ⟨w.1, w.2, hw⟩
  obtain ⟨pid, xs, hchk⟩ := hwit
  -- Enumerate B1d1:
  obtain ⟨vsB, hvsB_inj, hvsB_mem, hvsB_surj, _⟩ := exists_sorted_enum B1d1 (fun _ => 0)
  let r : ℕ := nb1 + (2 + U.card)
  let vs : Fin r → Fin 13 := fun i =>
    if hlt : i.1 < nb1 then vsB ⟨i.1, hlt⟩
    else if h0 : i.1 - nb1 = 0 then a₁
    else if h1 : i.1 - nb1 = 1 then a₂
    else vsU ⟨i.1 - nb1 - 2, by omega⟩
  have hvs_inj : Function.Injective vs := by
    intro i j hij
    have hB_in : ∀ k : Fin nb1, vsB k ∈ b₁ := fun k => (mem_filter.mp (hvsB_mem k)).1
    have hU_out : ∀ k : Fin U.card, vsU k ∉ b₁ ∧ vsU k ≠ a₁ ∧ vsU k ≠ a₂ := fun k => by
      have h := (mem_sdiff.mp (mem_filter.mp (hvsU_mem k)).1).2
      simp only [mem_union, mem_insert, mem_singleton, not_or] at h
      exact ⟨h.1, h.2.1, h.2.2⟩
    by_cases hi : i.1 < nb1 <;> by_cases hj : j.1 < nb1
    · simp only [vs, dif_pos hi, dif_pos hj] at hij
      have := congrArg Fin.val (hvsB_inj hij); dsimp at this; exact Fin.ext this
    · simp only [vs, dif_pos hi, dif_neg hj] at hij
      split_ifs at hij
      · exact absurd (hij ▸ hB_in ⟨i.1, hi⟩) hA1.2.2.1
      · exact absurd (hij ▸ hB_in ⟨i.1, hi⟩) hA2.2.2.1
      · exact absurd (hij ▸ hB_in ⟨i.1, hi⟩) (hU_out _).1
    · simp only [vs, dif_neg hi, dif_pos hj] at hij
      split_ifs at hij
      · exact absurd (hij.symm ▸ hB_in ⟨j.1, hj⟩) hA1.2.2.1
      · exact absurd (hij.symm ▸ hB_in ⟨j.1, hj⟩) hA2.2.2.1
      · exact absurd (hij.symm ▸ hB_in ⟨j.1, hj⟩) (hU_out _).1
    · simp only [vs, dif_neg hi, dif_neg hj] at hij
      by_cases hi0 : i.1 - nb1 = 0 <;> by_cases hj0 : j.1 - nb1 = 0
      · exact Fin.ext (by omega)
      · simp only [dif_pos hi0, dif_neg hj0] at hij
        split_ifs at hij
        · exact absurd hij ha12
        · exact absurd hij.symm (hU_out _).2.1
      · simp only [dif_neg hi0, dif_pos hj0] at hij
        split_ifs at hij
        · exact absurd hij.symm ha12
        · exact absurd hij (hU_out _).2.1
      · by_cases hi1 : i.1 - nb1 = 1 <;> by_cases hj1 : j.1 - nb1 = 1
        · exact Fin.ext (by omega)
        · simp only [dif_neg hi0, dif_neg hj0, dif_pos hi1, dif_neg hj1] at hij
          exact absurd hij.symm (hU_out _).2.2
        · simp only [dif_neg hi0, dif_neg hj0, dif_neg hi1, dif_pos hj1] at hij
          exact absurd hij (hU_out _).2.2
        · simp only [dif_neg hi0, dif_neg hj0, dif_neg hi1, dif_neg hj1] at hij
          have := congrArg Fin.val (hvsU_inj hij); dsimp at this; exact Fin.ext (by omega)
  -- Opaque outs, sIdx, s_out:
  obtain ⟨outs, houts_eq⟩ : ∃ l, l = (1, 1) :: (1, 1) :: (cfg.map fun i => let (d, m, _) := c4Type i; (d, m)) := ⟨_, rfl⟩
  obtain ⟨sIdx, hsIdx_eq⟩ : ∃ x, x = findS4 0 (keyC4 1 1) 0 outs := ⟨_, rfl⟩
  have houts_len : outs.length = 2 + U.card := by simp [houts_eq, cfg]; omega
  have hsIdx_lt : sIdx < 2 + U.card := by
    rw [hsIdx_eq, ← houts_len]
    have h0 := findS4_lt 0 (keyC4 1 1) 0 outs (by rw [zero_add, houts_len]; omega)
    simpa using h0
  obtain ⟨s_out, hs_out_eq⟩ : ∃ v, v = vs ⟨nb1 + sIdx, by omega⟩ := ⟨_, rfl⟩
  have hs_notb1 : s_out ∉ b₁ := by
    rw [hs_out_eq]
    have hge : ¬ (nb1 + sIdx < nb1) := by omega
    simp only [vs, dif_neg hge]
    split_ifs
    · exact hA1.2.2.1
    · exact hA2.2.2.1
    · exact fun hb => (mem_sdiff.mp (mem_filter.mp (hvsU_mem _)).1).2 (mem_union_left _ hb)
  -- Define cols : Fin 6 → Fin 6 matching remapC4:
  let cols : Fin 6 → Fin 6 := fun t =>
    if pid = 0 then t
    else match t.1 with | 0 => 0 | 1 => 3 | 2 => 2 | 3 => 1 | 4 => 4 | _ => 5
  have hcols_inj : Function.Injective cols := by
    intro a b hab
    by_cases hp : pid = 0 <;> fin_cases a <;> fin_cases b <;> simp [cols, hp] at hab ⊢
  let sz : Fin 6 → ℕ := fun t => match t.1 with | 0 => 9 | 4 => 4 | 5 => 3 | _ => 6
  have hsz_le : ∀ t : Fin 6, (S6 (cols t)).card ≤ sz t := fun t => by
    have h := hS6_sz (cols t)
    by_cases hp : pid = 0 <;> fin_cases t <;> simp [cols, sz, hp] at h ⊢ <;> exact h
  let need : Fin 13 → ℕ := fun v =>
    (12 - 2 * d3 v - if v ∈ b₁ then 1 else 0) - (if v ∈ insert s_out b₁ then 7 else 6)
  let deg2_lb : Fin r → ℕ := fun i => 12 - 2 * d3 (vs i) - if vs i ∈ b₁ then 1 else 0
  let mask_r : Fin r → ℕ := fun i => remapC4 pid (maskOf S6 (vs i))
  have hmask_b1d1 : ∀ v ∈ B1d1, maskOf S6 v = 16 := fun v hv => by
    obtain ⟨hvb, hd1⟩ := mem_filter.mp hv
    have hcols : (Finset.univ.filter fun c : Fin 6 => v ∈ S6 c).card = 1 := by
      rw [card_colors_eq_d3 L3 c6 hc6_proper v]; exact hd1
    have hf : Finset.univ.filter (fun c : Fin 6 => v ∈ S6 c) = {4} := by
      obtain ⟨c, hc⟩ := card_eq_one.mp hcols
      have h4m : (4 : Fin 6) ∈ ({c} : Finset (Fin 6)) := hc ▸ mem_filter.mpr ⟨mem_univ _, (hS6_4 v).mpr hvb⟩
      rw [hc, (mem_singleton.mp h4m).symm]
    rw [maskOf_eq_pow2 S6 v 4 hf]; rfl
  have hmask_a : ∀ v, (v ∈ t₄.1 ∧ d3 v = 1 ∧ v ∉ b₁ ∧ ∀ B : ↑L3, v ∈ B.1 → B.1 = t₄.1) → maskOf S6 v = 1 := fun v hv => by
    have hf : Finset.univ.filter (fun c : Fin 6 => v ∈ S6 c) = {0} := by
      ext c; simp only [mem_filter, mem_univ, true_and, mem_singleton, S6, mem_biUnion]
      constructor
      · rintro ⟨B, hcB, hvB⟩
        have hBeq : B = ⟨t₄.1, hT_sub t₄.2⟩ := Subtype.ext (hv.2.2.2 B hvB)
        rw [hBeq] at hcB; exact hcB.symm.trans hc6_t4
      · rintro rfl; exact ⟨⟨t₄.1, hT_sub t₄.2⟩, hc6_t4, hv.1⟩
    rw [maskOf_eq_pow2 S6 v 0 hf]; rfl
  have hremap16 : remapC4 pid 16 = 16 := by by_cases hp : pid = 0 <;> simp [remapC4, hp, bOn, pow2]
  have hbuild_eq : buildC4Verts pid nb1 cfg = List.ofFn fun i : Fin r => (deg2_lb i, mask_r i, need (vs i)) := by
    rw [buildC4Verts_ofFn' pid nb1 (fun i : Fin U.card => enc4 (vsU i)) outs houts_eq sIdx hsIdx_eq]
    apply List.ext_getElem
    · rw [List.length_append, List.length_ofFn, List.length_ofFn, List.length_ofFn]
    · intro i hi1 hi2
      have hir : i < r := by rw [List.length_ofFn] at hi2; exact hi2
      rw [List.getElem_ofFn]
      have hvs_eq : vs ⟨i, hir⟩ = s_out ↔ i = nb1 + sIdx := by
        rw [hs_out_eq]
        constructor
        · intro h; exact congrArg (Fin.val : Fin r → ℕ) (hvs_inj h)
        · intro h; exact congrArg vs (Fin.ext h)
      by_cases hiB : i < nb1
      · rw [List.getElem_append_left (by rw [List.length_ofFn]; exact hiB), List.getElem_ofFn]
        have hvb : vsB ⟨i, hiB⟩ ∈ b₁ := (mem_filter.mp (hvsB_mem ⟨i, hiB⟩)).1
        have hd1 : d3 (vsB ⟨i, hiB⟩) = 1 := (mem_filter.mp (hvsB_mem ⟨i, hiB⟩)).2
        have hm : maskOf S6 (vsB ⟨i, hiB⟩) = 16 := hmask_b1d1 _ (hvsB_mem ⟨i, hiB⟩)
        simp only [deg2_lb, mask_r, need, vs, dif_pos hiB, hvb, hd1, hm, hremap16, mem_insert, or_true, ↓reduceIte]
      · rw [List.getElem_append_right (by rw [List.length_ofFn]; omega)]
        simp only [List.length_ofFn, List.getElem_ofFn]
        have hEqS : (i - nb1 = sIdx) ↔ (i = nb1 + sIdx) := by omega
        by_cases h0 : i - nb1 = 0
        · have h0s : a₁ = s_out ↔ 0 = sIdx := by
            have := hvs_eq; simp only [vs, dif_neg hiB, dif_pos h0] at this; rw [this]; omega
          simp only [deg2_lb, mask_r, need, vs, dif_neg hiB, dif_pos h0,
            hA1.2.1, hA1.2.2.1, ↓reduceIte, hmask_a a₁ hA1, mem_insert, h0s, Nat.beq_eq]
          by_cases hs : sIdx = 0
          · simp only [h0, hs, ↓reduceIte, true_or]
          · simp only [h0, Ne.symm hs, ↓reduceIte, false_or]
        · by_cases h1 : i - nb1 = 1
          · have h1s : a₂ = s_out ↔ 1 = sIdx := by
              have := hvs_eq; simp only [vs, dif_neg hiB, dif_neg h0, dif_pos h1] at this; rw [this]; omega
            simp only [deg2_lb, mask_r, need, vs, dif_neg hiB, dif_neg h0, dif_pos h1,
              hA2.2.1, hA2.2.2.1, ↓reduceIte, hmask_a a₂ hA2, mem_insert, h1s, Nat.beq_eq]
            by_cases hs : sIdx = 1
            · simp only [h1, hs, ↓reduceIte, true_or]
            · simp only [h1, Ne.symm hs, ↓reduceIte, false_or]
          · have hspec := (henc4_spec (vsU ⟨i - nb1 - 2, by omega⟩) (hvsU_mem ⟨i - nb1 - 2, by omega⟩)).2
            have hvnb : vsU ⟨i - nb1 - 2, by omega⟩ ∉ b₁ := fun hb => (mem_sdiff.mp (mem_filter.mp (hvsU_mem ⟨i - nb1 - 2, by omega⟩)).1).2 (mem_union_left _ hb)
            have hle2 : d3 (vsU ⟨i - nb1 - 2, by omega⟩) ≤ 2 := (mem_filter.mp (hvsU_mem ⟨i - nb1 - 2, by omega⟩)).2
            have hks : vsU ⟨i - nb1 - 2, by omega⟩ = s_out ↔ i - nb1 = sIdx := by
              have := hvs_eq; simp only [vs, dif_neg hiB, dif_neg h0, dif_neg h1] at this
              exact this.trans hEqS.symm
            simp only [deg2_lb, mask_r, need, vs, dif_neg hiB, dif_neg h0, dif_neg h1,
              hspec, hvnb, ↓reduceIte, mem_insert, hks, or_false, Nat.beq_eq]
            by_cases hs : i - nb1 = sIdx
            · simp only [hs, ↓reduceIte]; congr 1; congr 1; omega
            · simp only [hs, ↓reduceIte]; congr 1; congr 1; omega
  rw [hbuild_eq] at hchk
  have hr_le8 : r ≤ 8 := by dsimp only [r]; split_ifs at hU_ed <;> omega
  obtain ⟨hneed_ok, hfree_pos, hcnt⟩ := checkFast_sound (Or.inr rfl) hr_le8 sz 9 6 6 6 4 3 rfl rfl rfl rfl rfl (fun _ => rfl)
    deg2_lb mask_r (fun i => need (vs i)) xs hchk
  have hcov_need : ∀ v : Fin 13, 0 < need v → ∃ i : Fin r, vs i = v := by
    intro v hv
    by_cases hvb : v ∈ b₁
    · have hd1 : d3 v = 1 := by
        have h1 : 1 ≤ d3 v := card_pos.mpr ⟨b₁, mem_filter.mpr ⟨hb₁L3, hvb⟩⟩
        simp only [need, hvb, mem_insert, or_true, ↓reduceIte] at hv; omega
      obtain ⟨k, hk⟩ := hvsB_surj v (mem_filter.mpr ⟨hvb, hd1⟩)
      refine ⟨⟨k.1, by omega⟩, ?_⟩
      have hlt : k.1 < nb1 := k.2
      simp only [vs, dif_pos hlt]; exact hk
    · by_cases ha : v = a₁
      · subst ha
        refine ⟨⟨nb1, by omega⟩, ?_⟩
        simp only [vs, dif_neg (Nat.lt_irrefl nb1), dif_pos (Nat.sub_self nb1)]
      · by_cases ha' : v = a₂
        · subst ha'
          refine ⟨⟨nb1 + 1, by omega⟩, ?_⟩
          have h1 : ¬ (nb1 + 1 < nb1) := by omega
          have h2 : nb1 + 1 - nb1 ≠ 0 := by omega
          have h3 : nb1 + 1 - nb1 = 1 := by omega
          simp only [vs, dif_neg h1, dif_neg h2, dif_pos h3]
        · have hvU : v ∈ U := by
            refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ v, by simp [hvb, ha, ha']⟩, ?_⟩
            show d3 v ≤ 2
            simp only [need, hvb, mem_insert, or_false, ↓reduceIte] at hv
            split_ifs at hv <;> omega
          obtain ⟨k, hk⟩ := hvsU_surj v hvU
          refine ⟨⟨nb1 + 2 + k.1, by omega⟩, ?_⟩
          have hge : ¬ (nb1 + 2 + k.1 < nb1) := by omega
          have h0 : nb1 + 2 + k.1 - nb1 ≠ 0 := by omega
          have h1 : nb1 + 2 + k.1 - nb1 ≠ 1 := by omega
          simp only [vs, dif_neg hge, dif_neg h0, dif_neg h1]
          have hk_eq : (⟨nb1 + 2 + k.1 - nb1 - 2, by omega⟩ : Fin U.card) = k := Fin.ext (by dsimp; omega)
          rw [hk_eq, hk]
  have hfree : ∀ i : Fin r, ∀ t : Fin 6, bitOn (xs.getD i.1 0) t.1 = true → vs i ∉ S6 (cols t) := by
    intro i t hbit
    have hm := (hfree_pos i t hbit).1
    dsimp only [mask_r] at hm
    rw [bitOn_remapC4] at hm
    have hcols_val : (cols t).1 = if pid = 0 then t.1 else match t.1 with | 0 => 0 | 1 => 3 | 2 => 2 | 3 => 1 | 4 => 4 | _ => 5 := by
      by_cases hp : pid = 0 <;> fin_cases t <;> simp [cols, hp]
    have hm' : bitOn (maskOf S6 (vs i)) (cols t).1 = false := by rwa [hcols_val]
    rw [bitOn_maskOf (by omega) S6 (vs i) (cols t)] at hm'
    simpa using hm'
  obtain ⟨N0, _, hN0_match, hN0_disjS, _, _, hN0_cov⟩ :=
    build_precover_of_bitmask_fin L hsize hlin hcov b₁ hb₁L hb₁4 hb3 S6 cols hcols_inj sz hsz_le
      need vs hvs_inj hcov_need deg2_lb
      (fun i => by
        have h4 := hd4 (vs i)
        dsimp only [deg2_lb, d3]; rw [← hL3_eq]
        by_cases hvb : vs i ∈ b₁ <;> simp [hvb] <;> omega)
      (fun i => xs.getD i.1 0) hfree hneed_ok (fun i t hb => (hfree_pos i t hb).2) hcnt
  have hrem_le : ∀ v : Fin 13,
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤
        if v ∈ insert s_out b₁ then 7 else 6 := by
    intro v
    have hdeg := deg_eq_12_n4_one L hsize hlin hcov b₁ hb₁L hb₁4 hb3 v
    have h4 := hd4 v; rw [← hL3_eq] at hdeg
    have hcov_v := hN0_cov v
    have hsplit : ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card +
        ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N0).card =
        (L.filter fun e => e.card = 2 ∧ v ∈ e).card :=
      card_sdiff_add_card_inter _ _
    dsimp only [need, d3] at hcov_v
    by_cases hvb : v ∈ b₁
    · have hins : v ∈ insert s_out b₁ := mem_insert_of_mem hvb
      simp only [hvb, hins, ↓reduceIte] at hcov_v hdeg ⊢; omega
    · by_cases hvs : v = s_out
      · have hins : v ∈ insert s_out b₁ := hvs ▸ mem_insert_self s_out b₁
        simp only [hvb, hins, ↓reduceIte] at hcov_v hdeg ⊢; omega
      · have hins : v ∉ insert s_out b₁ := fun h => by rcases mem_insert.mp h with rfl | hb; exact hvs rfl; exact hvb hb
        simp only [hvb, hins, ↓reduceIte] at hcov_v hdeg ⊢; omega
  let c6' : ↑(L.filter fun b => 3 ≤ b.card) → Fin 6 := fun A => c6 ⟨A.1, hL3_eq.symm ▸ A.2⟩
  have hc6'_proper : ∀ A B : ↑(L.filter fun b => 3 ≤ b.card), A ≠ B → (A.1 ∩ B.1).Nonempty → c6' A ≠ c6' B :=
    fun A B hAB hinter => hc6_proper ⟨A.1, hL3_eq.symm ▸ A.2⟩ ⟨B.1, hL3_eq.symm ▸ B.2⟩
      (fun h => hAB (Subtype.ext (congrArg (Subtype.val : ↑L3 → Finset (Fin 13)) h))) hinter
  have hN0_disjA : ∀ A : ↑(L.filter fun b => 3 ≤ b.card), ∀ e ∈ N0 (c6' A), Disjoint A.1 e := fun A e he =>
    (hN0_disjS (c6' A) e he).symm.mono_left fun x hx => Finset.mem_biUnion.mpr ⟨⟨A.1, hL3_eq.symm ▸ A.2⟩, by simp [c6'], hx⟩
  have hP7 : ∀ v : Fin 13, ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤ 7 := fun v => by
    have hv := hrem_le v; split_ifs at hv
    · exact hv
    · exact hv.trans (by decide)
  have hP6 : ∀ v : Fin 13, v ∉ insert s_out b₁ →
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤ 6 := fun v hv => by
    have h := hrem_le v; rwa [if_neg hv] at h
  exact close_of_k6_star_precover L hlin b₁ hb₁L hb₁4 (hL3_eq ▸ hMcore) c6' hc6'_proper N0 hN0_match hN0_disjA s_out hP7 hP6

end E19H3Case4
end

open Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro L L3 d ones hsize hlin hcov hMcore hL3 hW12 b hbL hb4 hb3 hd4
    c hc hsz t u ht hu hcases
  let sw : Fin 6 → Fin 6 := fun i => if i = 4 then 5 else if i = 5 then 4 else i
  have hinv : ∀ i, sw (sw i) = i := fun i => by fin_cases i <;> decide
  have hinj : Function.Injective sw := fun a b h => by
    have he := congrArg sw h
    rwa [hinv, hinv] at he
  have hc' : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → sw (c A) ≠ sw (c B) :=
    fun A B hne hint he => hc A B hne hint (hinj he)
  have hsz' : ∀ i : Fin 6,
      (univ.filter fun A : ↑(L3.erase b) => sw (c A) = i).card =
        if i.val < 4 then 2 else 1 := by
    intro i
    have he : (univ.filter fun A : ↑(L3.erase b) => sw (c A) = i) =
        univ.filter fun A : ↑(L3.erase b) => c A = sw i := by
      ext A
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => by rw [← h, hinv], fun h => by rw [h, hinv]⟩
    rw [he, hsz (sw i)]
    fin_cases i <;> decide
  have hu' : sw (c u) = 4 := by simp [sw, hu]
  have ht' : sw (c t) = 5 := by simp [sw, ht]
  let m := (t.1.filter fun v => (L3.filter fun A => v ∈ A).card = 1).card
  let n := (u.1.filter fun v => (L3.filter fun A => v ∈ A).card = 1).card
  change (_ ≤ 1 ∧ ¬ (m ≤ 2 ∧ n ≤ 2 ∧ ¬ (m = 2 ∧ n = 2))) ∨
    (2 ≤ _ ∧ ¬ (m ≤ 1 ∧ n ≤ 1)) at hcases
  by_cases hm : 2 ≤ m
  · by_cases hn : 2 ≤ n
    · exact E19H3SmallCases.close_H3_case1 L L3 (L3.erase b) rfl hsize hlin hcov
        hMcore hL3 hW12 b hbL hb4 rfl hb3 hd4 c hc hsz t u ht hu hm hn
    · rcases hcases with ⟨hlo, h⟩ | ⟨hhi, _⟩
      · exact E19H3Case0.close_H3_case0_le1 L L3 (L3.erase b) rfl hsize hlin hcov
          hMcore hL3 hW12 b hbL hb4 rfl hb3 hd4 c hc hsz t u ht hu hlo (by omega) (by omega)
      · exact E19H3Case4.close_H3_case4_nb2_recolor L L3 (L3.erase b) rfl hsize hlin hcov
          hMcore hL3 hW12 b hbL hb4 rfl hb3 hd4 c hc hsz t u ht hu hhi hm (by omega)
  · rcases hcases with ⟨hlo, h⟩ | ⟨hhi, h⟩
    · exact E19H3Case0.close_H3_case0_le1 L L3 (L3.erase b) rfl hsize hlin hcov
        hMcore hL3 hW12 b hbL hb4 rfl hb3 hd4 (fun A => sw (c A)) hc' hsz' u t hu' ht'
        hlo (by omega) (by omega)
    · exact E19H3Case4.close_H3_case4_nb2_recolor L L3 (L3.erase b) rfl hsize hlin hcov
        hMcore hL3 hW12 b hbL hb4 rfl hb3 hd4 (fun A => sw (c A)) hc' hsz' u t hu' ht'
        hhi (by omega) (by omega)
