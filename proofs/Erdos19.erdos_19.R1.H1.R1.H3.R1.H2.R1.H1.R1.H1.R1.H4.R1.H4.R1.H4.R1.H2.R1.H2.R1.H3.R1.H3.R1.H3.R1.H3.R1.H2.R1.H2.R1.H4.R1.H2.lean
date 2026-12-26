import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1

/-! The Case 5 profiles with three degree-one points on the four-set. -/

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
open Finset
open scoped Classical
open E19H3Bal6Engine E19H3Proof E19H3SmallCases
namespace E19H3Case2AClose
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


end E19H3Case2AClose
end
section
/- Incidence bounds for the Case 5 profile and its two low-degree partitions. -/

open Finset
open scoped Classical
open E19H3SmallCases

namespace E19H3Case5Incidence

theorem low_degree_budget (L : Finset (Finset (Fin 13)))
    (hcard : (L.filter fun a => 3 ≤ a.card).card = 11)
    (b : Finset (Fin 13)) (hb : b ∈ L) (hb4 : b.card = 4)
    (hb3 : ∀ a ∈ L, a ≠ b → a.card ≤ 3)
    (h4 : ∀ v : Fin 13, ((L.filter fun a => 3 ≤ a.card).filter fun a => v ∈ a).card ≤ 4)
    (hW : 12 ≤ ((L.filter fun a => 3 ≤ a.card).biUnion id).card) :
    let d := fun v : Fin 13 => ((L.filter fun a => 3 ≤ a.card).filter fun a => v ∈ a).card
    let n1 := (b.filter fun v => d v = 1).card
    let n2 := (b.filter fun v => d v = 2).card
    let q0 := ((univ \ b).filter fun v => d v = 0).card
    let q1 := ((univ \ b).filter fun v => d v = 1).card
    n1 + n2 = (b.filter fun v => d v ≤ 2).card ∧
    n1 + n2 ≤ 4 ∧ q0 < 2 ∧ 4 * q0 + 3 * q1 ≤ 18 - 3 * n1 - 2 * n2 := by
  intro d n1 n2 q0 q1
  have hpos (v : Fin 13) (hv : v ∈ b) : 0 < d v :=
    card_pos.mpr ⟨b, mem_filter.mpr ⟨mem_filter.mpr ⟨hb, by omega⟩, hv⟩⟩
  have hu : (b.filter fun v => d v = 1) ∪ (b.filter fun v => d v = 2) =
      b.filter fun v => d v ≤ 2 := by
    ext v
    simp only [mem_union, mem_filter]
    constructor
    · rintro (⟨hv, hd⟩ | ⟨hv, hd⟩) <;> exact ⟨hv, by omega⟩
    · rintro ⟨hv, hd⟩
      have hp := hpos v hv
      have : d v = 1 ∨ d v = 2 := by omega
      exact this.elim (fun h => Or.inl ⟨hv, h⟩) (fun h => Or.inr ⟨hv, h⟩)
  have hdj : Disjoint (b.filter fun v => d v = 1) (b.filter fun v => d v = 2) :=
    disjoint_left.mpr fun _ ha he => by
      have := (mem_filter.mp ha).2
      have := (mem_filter.mp he).2
      omega
  have heq : n1 + n2 = (b.filter fun v => d v ≤ 2).card := by
    rw [← hu, card_union_of_disjoint hdj]
  have hn : n1 + n2 ≤ 4 := heq.trans_le ((card_le_card (filter_subset _ _)).trans (le_of_eq hb4))
  have hdisj : Disjoint ((univ \ b).filter fun v => d v = 0)
      ((L.filter fun a => 3 ≤ a.card).biUnion id) := by
    refine disjoint_left.mpr fun v hv hw => ?_
    obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hw
    have hd : 0 < d v := card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, hva⟩⟩
    have := (mem_filter.mp hv).2
    omega
  have hq := card_le_card (subset_univ (((univ \ b).filter fun v => d v = 0) ∪
    ((L.filter fun a => 3 ≤ a.card).biUnion id)))
  rw [card_union_of_disjoint hdisj, card_univ, Fintype.card_fin] at hq
  have hq0 : q0 < 2 := by dsimp [q0]; omega
  refine ⟨heq, hn, hq0, ?_⟩
  have hsum := sum_deficit_H3 L hcard b hb hb4 hb3 h4
  have hb_budget :
      3 * n1 + 2 * n2 ≤ ∑ v ∈ b, (4 - d v) := by
    have hle := sum_le_sum_of_subset
      (f := fun v => 4 - d v) (show (b.filter fun v => d v = 1) ∪
        (b.filter fun v => d v = 2) ⊆ b from union_subset (filter_subset _ _) (filter_subset _ _))
    rw [sum_union hdj,
      sum_congr rfl (fun v hv => show 4 - d v = 3 by have := (mem_filter.mp hv).2; omega),
      sum_congr rfl (fun v hv => show 4 - d v = 2 by have := (mem_filter.mp hv).2; omega),
      sum_const, sum_const, smul_eq_mul, smul_eq_mul] at hle
    simpa only [n1, n2, Nat.mul_comm] using hle
  have hq_budget :
      4 * q0 + 3 * q1 ≤ ∑ v ∈ univ \ b, (4 - d v) := by
    have hj : Disjoint ((univ \ b).filter fun v => d v = 0)
        ((univ \ b).filter fun v => d v = 1) :=
      disjoint_left.mpr fun _ ha he => by
        have := (mem_filter.mp ha).2
        have := (mem_filter.mp he).2
        omega
    have hle := sum_le_sum_of_subset
      (f := fun v => 4 - d v) (show ((univ \ b).filter fun v => d v = 0) ∪
        ((univ \ b).filter fun v => d v = 1) ⊆ univ \ b from
          union_subset (filter_subset _ _) (filter_subset _ _))
    rw [sum_union hj,
      sum_congr rfl (fun v hv => show 4 - d v = 4 by have := (mem_filter.mp hv).2; omega),
      sum_congr rfl (fun v hv => show 4 - d v = 3 by have := (mem_filter.mp hv).2; omega),
      sum_const, sum_const, smul_eq_mul, smul_eq_mul] at hle
    simpa only [q0, q1, Nat.mul_comm] using hle
  change (∑ v : Fin 13, (4 - d v)) = 18 at hsum
  have hsplit := sum_sdiff (subset_univ b) (f := fun v => 4 - d v)
  omega

theorem regular_color_count (L3 : Finset (Finset (Fin 13)))
    (c : ↑L3 → Fin 7) (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (b : Finset (Fin 13)) (v : Fin 13)
    (h6 : (univ.filter fun A : ↑L3 => c A = 6).biUnion (·.1) = b) :
    let S := fun t : Fin 7 => (univ.filter fun A : ↑L3 => c A = t).biUnion (·.1)
    (univ.filter fun t : Fin 6 => v ∈ S ⟨t.val, by omega⟩).card +
      (if v ∈ b then 1 else 0) = (L3.filter fun a => v ∈ a).card := by
  intro S
  let I := univ.filter fun t : Fin 7 => v ∈ S t
  let J := univ.filter fun t : Fin 6 => v ∈ S ⟨t.val, by omega⟩
  have hcard : I.card = (L3.filter fun a => v ∈ a).card := card_colors_eq_d3 L3 c hc v
  have hJ : J.card = (I.erase 6).card := by
    refine card_bij (fun t _ => (⟨t.val, by omega⟩ : Fin 7)) ?_ ?_ ?_
    · intro t ht
      refine mem_erase.mpr ⟨fun he => ?_, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2⟩⟩
      have := congrArg Fin.val he
      have := t.isLt
      simp at *
      omega
    · intro x _ y _ he
      exact Fin.ext (congrArg (Fin.val : Fin 7 → ℕ) he)
    · intro t ht
      obtain ⟨hne, hmem⟩ := mem_erase.mp ht
      have hlt : t.val < 6 := by
        have h := t.isLt
        have hn : t.val ≠ 6 := fun he => hne (Fin.ext he)
        omega
      exact ⟨⟨t.val, hlt⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hmem).2⟩, Fin.ext rfl⟩
  change J.card + (if v ∈ b then 1 else 0) = _
  have hmem6 : (6 : Fin 7) ∈ I ↔ v ∈ b := by
    change (6 : Fin 7) ∈ univ.filter (fun t => v ∈ S t) ↔ v ∈ b
    have hSb : S 6 = b := h6
    simp [hSb]
  rw [hJ, ← hcard]
  by_cases hv : v ∈ b
  · have hmem := hmem6.mpr hv
    rw [if_pos hv, card_erase_of_mem hmem]
    have := card_pos.mpr ⟨6, hmem⟩
    omega
  · rw [if_neg hv, add_zero, erase_eq_of_notMem (fun h => hv (hmem6.mp h))]

end E19H3Case5Incidence
end
section
/- Partition active Case 5 points by their location and unique regular color. -/

open Finset
open scoped Classical
open E19H3Case5Incidence

namespace E19H3Case5Buckets

inductive Bucket where
  | nearOne
  | nearTwo (color : Fin 6)
  | farZero
  | farOne (color : Fin 6)
  deriving DecidableEq

def bucketSet (b : Finset (Fin 13)) (d : Fin 13 → ℕ)
    (S : Fin 6 → Finset (Fin 13)) : Bucket → Finset (Fin 13)
  | .nearOne => b.filter fun v => d v = 1
  | .nearTwo t => b.filter fun v => d v = 2 ∧ v ∈ S t
  | .farZero => (univ \ b).filter fun v => d v = 0
  | .farOne t => (univ \ b).filter fun v => d v = 1 ∧ v ∈ S t

theorem regular_membership_unique (b : Finset (Fin 13)) (d : Fin 13 → ℕ)
    (S : Fin 6 → Finset (Fin 13))
    (hd : ∀ v, (univ.filter fun t : Fin 6 => v ∈ S t).card +
      (if v ∈ b then 1 else 0) = d v)
    {v : Fin 13}
    (hv : (v ∈ b ∧ d v = 2) ∨ (v ∉ b ∧ d v = 1)) :
    ∃! t, v ∈ S t := by
  have h := hd v
  have hcard : (univ.filter fun t : Fin 6 => v ∈ S t).card = 1 := by
    rcases hv with ⟨hb, hv⟩ | ⟨hb, hv⟩
    · simp only [if_pos hb, hv] at h
      omega
    · simpa only [if_neg hb, add_zero, hv] using h
  obtain ⟨t, ht⟩ := card_eq_one.mp hcard
  have hm : t ∈ univ.filter fun t : Fin 6 => v ∈ S t :=
    ht.symm ▸ mem_singleton_self t
  refine ⟨t, (mem_filter.mp hm).2, ?_⟩
  intro t' ht'
  exact mem_singleton.mp (ht ▸ mem_filter.mpr ⟨mem_univ t', ht'⟩)

theorem bucketSet_disjoint (b : Finset (Fin 13)) (d : Fin 13 → ℕ)
    (S : Fin 6 → Finset (Fin 13))
    (hd : ∀ v, (univ.filter fun t : Fin 6 => v ∈ S t).card +
      (if v ∈ b then 1 else 0) = d v) :
    Pairwise (fun a a' => Disjoint (bucketSet b d S a) (bucketSet b d S a')) := by
  intro a a' hne
  refine disjoint_left.mpr fun v hv hv' => ?_
  have hn (t t' : Fin 6) (h : (v ∈ b ∧ d v = 2) ∨ (v ∉ b ∧ d v = 1))
      (ht : v ∈ S t) (ht' : v ∈ S t') : t = t' := by
    obtain ⟨u, _, hu⟩ := regular_membership_unique b d S hd h
    exact (hu t ht).trans (hu t' ht').symm
  cases a <;> cases a' <;>
    simp only [bucketSet, mem_filter, mem_sdiff, mem_univ, true_and] at hv hv' <;>
    first
    | exact hne rfl
    | omega
    | exact hv.1 hv'.1
    | exact hv'.1 hv.1
    | skip
  case nearTwo.nearTwo t t' =>
    exact hne (congrArg Bucket.nearTwo (hn t t' (Or.inl ⟨hv.1, hv.2.1⟩) hv.2.2 hv'.2.2))
  case farOne.farOne t t' =>
    exact hne (congrArg Bucket.farOne (hn t t' (Or.inr ⟨hv.1, hv.2.1⟩) hv.2.2 hv'.2.2))

theorem has_bucket (b : Finset (Fin 13)) (d : Fin 13 → ℕ)
    (S : Fin 6 → Finset (Fin 13))
    (hd : ∀ v, (univ.filter fun t : Fin 6 => v ∈ S t).card +
      (if v ∈ b then 1 else 0) = d v)
    (hout : ∀ v, v ∉ b → d v ≠ 2) (v : Fin 13) (hv : d v ≤ 2) :
    ∃ a, v ∈ bucketSet b d S a := by
  by_cases hb : v ∈ b
  · have h := hd v
    rw [if_pos hb] at h
    rcases show d v = 1 ∨ d v = 2 by omega with h1 | h2
    · exact ⟨.nearOne, mem_filter.mpr ⟨hb, h1⟩⟩
    · obtain ⟨t, ht, _⟩ := regular_membership_unique b d S hd (Or.inl ⟨hb, h2⟩)
      exact ⟨.nearTwo t, mem_filter.mpr ⟨hb, h2, ht⟩⟩
  · have hn := hout v hb
    have hdj : v ∈ univ \ b := mem_sdiff.mpr ⟨mem_univ v, hb⟩
    rcases show d v = 0 ∨ d v = 1 by omega with h0 | h1
    · exact ⟨.farZero, mem_filter.mpr ⟨hdj, h0⟩⟩
    · obtain ⟨t, ht, _⟩ := regular_membership_unique b d S hd (Or.inr ⟨hb, h1⟩)
      exact ⟨.farOne t, mem_filter.mpr ⟨hdj, h1, ht⟩⟩

def order : List Bucket :=
  [.nearOne, .nearTwo 4, .nearTwo 5, .nearTwo 0, .nearTwo 1, .nearTwo 2, .nearTwo 3,
   .farZero, .farOne 4, .farOne 5, .farOne 0, .farOne 1, .farOne 2, .farOne 3]

theorem mem_order (a : Bucket) : a ∈ order := by
  cases a with
  | nearOne | farZero => decide
  | nearTwo c | farOne c => fin_cases c <;> decide

noncomputable def orderedPoints (b : Finset (Fin 13)) (d : Fin 13 → ℕ)
    (S : Fin 6 → Finset (Fin 13)) : List (Fin 13) :=
  order.flatMap (fun a => (bucketSet b d S a).toList)

theorem orderedPoints_nodup (b : Finset (Fin 13)) (d : Fin 13 → ℕ)
    (S : Fin 6 → Finset (Fin 13))
    (hd : ∀ v, (univ.filter fun t : Fin 6 => v ∈ S t).card +
      (if v ∈ b then 1 else 0) = d v) :
    (orderedPoints b d S).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro a _
    exact nodup_toList _
  · have hnd : order.Nodup := by decide
    exact hnd.imp fun {a a'} hne v ha ha' =>
      disjoint_left.mp (bucketSet_disjoint b d S hd hne) (mem_toList.mp ha) (mem_toList.mp ha')

theorem mem_orderedPoints (b : Finset (Fin 13)) (d : Fin 13 → ℕ)
    (S : Fin 6 → Finset (Fin 13))
    (hd : ∀ v, (univ.filter fun t : Fin 6 => v ∈ S t).card +
      (if v ∈ b then 1 else 0) = d v)
    (hout : ∀ v, v ∉ b → d v ≠ 2) (v : Fin 13) :
    v ∈ orderedPoints b d S ↔ d v ≤ 2 := by
  simp only [orderedPoints, List.mem_flatMap, mem_toList]
  constructor
  · rintro ⟨a, _, ha⟩
    cases a <;> simp only [bucketSet, mem_filter] at ha <;> omega
  · intro hv
    obtain ⟨a, ha⟩ := has_bucket b d S hd hout v hv
    exact ⟨a, mem_order a, ha⟩

end E19H3Case5Buckets
end
section
/- Relate the cardinalities of the active color buckets to the deficit budget. -/

open Finset
open scoped Classical
open E19H3Case5Buckets

namespace E19H3Case5Counts

private theorem color_partition (U : Finset (Fin 13)) (S : Fin 6 → Finset (Fin 13))
    (hunique : ∀ v ∈ U, ∃! t, v ∈ S t) :
    U.card = ∑ t : Fin 6, (U.filter fun v => v ∈ S t).card := by
  let I := fun t : Fin 6 => U.filter fun v => v ∈ S t
  have he : univ.biUnion I = U := by
    ext v
    simp only [mem_biUnion, mem_univ, true_and, I, mem_filter]
    constructor
    · rintro ⟨t, hv, _⟩
      exact hv
    · intro hv
      obtain ⟨t, ht, _⟩ := hunique v hv
      exact ⟨t, hv, ht⟩
  have hdj : ((univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint I := by
    intro x _ y _ hne
    refine disjoint_left.mpr fun v hv hv' => ?_
    obtain ⟨u, _, hu⟩ := hunique v (mem_filter.mp hv).1
    exact hne ((hu x (mem_filter.mp hv).2).trans (hu y (mem_filter.mp hv').2).symm)
  calc
    U.card = (univ.biUnion I).card := congrArg card he.symm
    _ = ∑ t : Fin 6, (I t).card := card_biUnion hdj

theorem near_two_card (b : Finset (Fin 13)) (d : Fin 13 → ℕ)
    (S : Fin 6 → Finset (Fin 13))
    (hd : ∀ v, (univ.filter fun t : Fin 6 => v ∈ S t).card +
      (if v ∈ b then 1 else 0) = d v) :
    (b.filter fun v => d v = 2).card = ∑ t : Fin 6, (bucketSet b d S (.nearTwo t)).card := by
  rw [color_partition _ S
    (fun v hv => regular_membership_unique b d S hd (Or.inl (mem_filter.mp hv)))]
  apply sum_congr rfl
  intro t _
  rw [filter_filter]
  rfl

theorem far_one_card (b : Finset (Fin 13)) (d : Fin 13 → ℕ)
    (S : Fin 6 → Finset (Fin 13))
    (hd : ∀ v, (univ.filter fun t : Fin 6 => v ∈ S t).card +
      (if v ∈ b then 1 else 0) = d v) :
    ((univ \ b).filter fun v => d v = 1).card =
      ∑ t : Fin 6, (bucketSet b d S (.farOne t)).card := by
  rw [color_partition _ S (fun v hv =>
    regular_membership_unique b d S hd (Or.inr ⟨(mem_sdiff.mp (mem_filter.mp hv).1).2, (mem_filter.mp hv).2⟩))]
  apply sum_congr rfl
  intro t _
  rw [filter_filter]
  rfl

theorem near_one_two_length (b : Finset (Fin 13)) (d : Fin 13 → ℕ)
    (S : Fin 6 → Finset (Fin 13))
    (hd : ∀ v, (univ.filter fun t : Fin 6 => v ∈ S t).card +
      (if v ∈ b then 1 else 0) = d v) :
    (order.take 7 |>.flatMap fun a => (bucketSet b d S a).toList).length =
      (b.filter fun v => d v = 1).card + (b.filter fun v => d v = 2).card := by
  rw [near_two_card b d S hd]
  simp [order, bucketSet, Fin.sum_univ_succ]
  omega

theorem ordered_points_length (b : Finset (Fin 13)) (d : Fin 13 → ℕ)
    (S : Fin 6 → Finset (Fin 13))
    (hd : ∀ v, (univ.filter fun t : Fin 6 => v ∈ S t).card +
      (if v ∈ b then 1 else 0) = d v) :
    (orderedPoints b d S).length =
      (b.filter fun v => d v = 1).card + (b.filter fun v => d v = 2).card +
      ((univ \ b).filter fun v => d v = 0).card + ((univ \ b).filter fun v => d v = 1).card := by
  rw [near_two_card b d S hd, far_one_card b d S hd]
  simp [orderedPoints, order, bucketSet, Fin.sum_univ_succ]
  omega

end E19H3Case5Counts
end
section
/- Checked schedules for Case 5 when every point outside the four-set has degree other than two. -/

namespace E19H3Case5Schedules

open E19H3SmallTables

abbrev Vertex := Nat × Nat × Nat

def sortedColors (lo : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => ((List.range 4).drop lo).flatMap fun c =>
      (sortedColors c n).map (c :: ·)

def vertices (nb1 nb4 nb5 hd0 m4 m5 b0 b1 b2 b3 : Nat) (colors : List Nat) :
    List Vertex :=
  let otherPairs := colors.map fun c => (7, 2 ^ c, 2)
  let onFour :=
    if 1 ≤ nb1 then
      (9, 0, 3) :: (List.replicate (nb1 - 1) (9, 0, 4) ++
        List.replicate nb4 (7, 16, 2) ++ List.replicate nb5 (7, 32, 2) ++ otherPairs)
    else if 1 ≤ nb4 then
      (7, 16, 1) :: (List.replicate nb5 (7, 32, 2) ++ otherPairs)
    else if 1 ≤ nb5 then
      (7, 32, 1) :: otherPairs
    else
      match colors with
      | c :: cs => (7, 2 ^ c, 1) :: (cs.map fun d => (7, 2 ^ d, 2))
      | [] => []
  onFour ++ List.replicate hd0 (12, 0, 6) ++
    List.replicate m4 (10, 16, 4) ++ List.replicate m5 (10, 32, 4) ++
    List.replicate b0 (10, 1, 4) ++ List.replicate b1 (10, 2, 4) ++
    List.replicate b2 (10, 4, 4) ++ List.replicate b3 (10, 8, 4)

def profiles (nb1 nb2 : Nat) : List (List Vertex) := do
  let nb4 ← List.range (min 2 (nb2 + 1))
  let nb5 ← List.range (min 2 (nb2 - nb4 + 1))
  let hd0 ← List.range 2
  let m4 ← List.range 2
  let m5 ← List.range 2
  let budget := 18 - 3 * nb1 - 2 * nb2
  if budget < 4 * hd0 + 3 * (m4 + m5) then [] else do
    let nRest ← List.range ((budget - 4 * hd0 - 3 * (m4 + m5)) / 3 + 1)
    let b0 ← List.range (nRest + 1)
    let b1 ← (List.range (nRest - b0 + 1)).drop b0
    let b2 ← (List.range (nRest - b0 - b1 + 1)).drop b1
    let b3 := nRest - b0 - b1 - b2
    if b3 < b2 then [] else do
      let colors ← sortedColors 0 (nb2 - nb4 - nb5)
      if (List.range 4).any (fun c => 2 < colors.count c) then [] else
        pure (vertices nb1 nb4 nb5 hd0 m4 m5 b0 b1 b2 b3 colors)

def decode : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, x => (x % 64) :: decode n (x / 64)

def swapMask (m : Nat) : Nat :=
  m % 8 + 8 * ((m / 16) % 2) + 16 * ((m / 8) % 2) + 32 * ((m / 32) % 2)

def checkProfile (p : List Vertex) (w : Nat) : Bool :=
  let masks := decode p.length (w / 2)
  if w % 2 = 0 then checkFast 6 6 6 6 6 3 3 p masks
  else checkFast 6 6 6 6 3 6 3 (p.map fun (d, f, n) => (d, swapMask f, n)) masks


private theorem mem_range_drop {lo n x : Nat} (hlo : lo ≤ x) (hhi : x < n) :
    x ∈ (List.range n).drop lo := by
  apply List.mem_drop_iff_getElem.mpr
  refine ⟨x - lo, by simp; omega, ?_⟩
  rw [List.getElem_range]
  omega

theorem sortedColors_complete (lo : Nat) (colors : List Nat)
    (hsorted : colors.Pairwise (· ≤ ·))
    (hbound : ∀ c ∈ colors, lo ≤ c ∧ c < 4) :
    colors ∈ sortedColors lo colors.length := by
  induction colors generalizing lo with
  | nil => simp [sortedColors]
  | cons c cs ih =>
    have hc := hbound c (List.mem_cons_self ..)
    rcases List.pairwise_cons.mp hsorted with ⟨hcs, hsorted'⟩
    simp only [List.length_cons, sortedColors, List.mem_flatMap, List.mem_map]
    refine ⟨c, mem_range_drop hc.1 hc.2, cs, ih c hsorted' ?_, rfl⟩
    intro d hd
    exact ⟨hcs d hd, (hbound d (List.mem_cons_of_mem c hd)).2⟩

theorem profiles_complete (nb1 nb2 nb4 nb5 hd0 m4 m5 b0 b1 b2 b3 : Nat)
    (colors : List Nat)
    (hnb4 : nb4 < 2) (hnb5 : nb5 < 2) (hnb : nb4 + nb5 ≤ nb2)
    (h0 : hd0 < 2) (hm4 : m4 < 2) (hm5 : m5 < 2)
    (hbudget : 4 * hd0 + 3 * (m4 + m5 + b0 + b1 + b2 + b3) ≤ 18 - 3 * nb1 - 2 * nb2)
    (hb01 : b0 ≤ b1) (hb12 : b1 ≤ b2) (hb23 : b2 ≤ b3)
    (hlen : colors.length = nb2 - nb4 - nb5)
    (hsorted : colors.Pairwise (· ≤ ·)) (hcolors : ∀ k ∈ colors, k < 4)
    (hcap : ∀ c < 4, colors.count c ≤ 2) :
    vertices nb1 nb4 nb5 hd0 m4 m5 b0 b1 b2 b3 colors ∈ profiles nb1 nb2 := by
  let n := b0 + b1 + b2 + b3
  let B := 18 - 3 * nb1 - 2 * nb2
  let used := 4 * hd0 + 3 * (m4 + m5)
  have hu : ¬ B < used := by dsimp [B, used]; omega
  have hrest : n < (B - used) / 3 + 1 := by dsimp [n, B, used]; omega
  have hb4r : nb4 < min 2 (nb2 + 1) := lt_min hnb4 (by omega)
  have hb5r : nb5 < min 2 (nb2 - nb4 + 1) := lt_min hnb5 (by omega)
  have hcs := sortedColors_complete 0 colors hsorted (fun c hc => ⟨Nat.zero_le c, hcolors c hc⟩)
  rw [hlen] at hcs
  have hn0 : b0 < n + 1 := by dsimp [n]; omega
  have hn1 : b1 < n - b0 + 1 := by dsimp [n]; omega
  have hn2 : b2 < n - b0 - b1 + 1 := by dsimp [n]; omega
  have hn3 : n - b0 - b1 - b2 = b3 := by dsimp [n]; omega
  have hcap' : (List.range 4).any (fun c => decide (2 < colors.count c)) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨c, hc, hgt⟩ := List.any_eq_true.mp h
    have := hcap c (List.mem_range.mp hc)
    have := of_decide_eq_true hgt
    omega
  simp only [profiles, List.bind_eq_flatMap, List.mem_flatMap]
  refine ⟨nb4, List.mem_range.mpr hb4r, nb5, List.mem_range.mpr hb5r,
    hd0, List.mem_range.mpr h0, m4, List.mem_range.mpr hm4, m5, List.mem_range.mpr hm5, ?_⟩
  simp only [show ¬ 18 - 3 * nb1 - 2 * nb2 < 4 * hd0 + 3 * (m4 + m5) from hu,
    if_false, List.mem_flatMap]
  refine ⟨n, List.mem_range.mpr (by simpa only [B, used, Nat.sub_sub, Nat.add_assoc] using hrest), b0, List.mem_range.mpr hn0,
    b1, mem_range_drop hb01 hn1, b2, mem_range_drop hb12 hn2, ?_⟩
  have hn3' : ¬ b3 < b2 := by omega
  simp only [hn3, hn3', if_false, List.mem_flatMap]
  refine ⟨colors, hcs, ?_⟩
  simp [hcap']

open E19H3Proof

private theorem bitOn_swapMask_bounded :
    ∀ (m : Fin 64) (t : Fin 6),
      bitOn (swapMask m.val) t.val = bitOn m.val ((Equiv.swap (3 : Fin 6) 4) t).val := by
  decide +kernel

theorem bitOn_swapMask (m : ℕ) (hm : m < 64) (t : Fin 6) :
    bitOn (swapMask m) t.val = bitOn m ((Equiv.swap (3 : Fin 6) 4) t).val :=
  bitOn_swapMask_bounded ⟨m, hm⟩ t

end E19H3Case5Schedules
end
section
/- Turn a checked six-color pair schedule into a closure for the seven-color precover case. -/

open Finset
open scoped Classical
open E19H3Bal6Engine E19H3Proof E19H3SmallCases E19H3SmallTables

namespace E19H3Case5ScheduleBridge


/-- The available pair degree at a point, computed from its large blocks. -/
noncomputable def available (L : Finset (Finset (Fin 13))) (b : Finset (Fin 13)) (v : Fin 13) : ℕ :=
  12 - 2 * ((L.filter fun a => 3 ≤ a.card).filter fun a => v ∈ a).card -
    (if v ∈ b then 1 else 0)

noncomputable def needed (L : Finset (Finset (Fin 13))) (b : Finset (Fin 13))
    (s v : Fin 13) : ℕ :=
  available L b v - (if v ∈ b ∧ v ≠ s then 5 else 6)

theorem close_of_checked_schedule (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (b : Finset (Fin 13)) (hb : b ∈ L) (hb4 : b.card = 4)
    (hb3 : ∀ a ∈ L, a ≠ b → a.card ≤ 3)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun a => 3 ≤ a.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun a' => (a ∩ a').Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun a => 3 ≤ a.card) → Fin k)
          (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (c : ↑(L.filter fun a => 3 ≤ a.card) → Fin 7)
    (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hc6 : ∀ A, c A = 6 → A.1 = b)
    (P : Fin 6 ≃ Fin 6)
    (S : Fin 7 → Finset (Fin 13))
    (hS : ∀ A, A.1 ⊆ S (c A))
    (cols : Fin 6 → Fin 7)
    (hcols : ∀ t, (cols t).val = (P t).val)
    (sz : Fin 6 → ℕ) (hsz : ∀ t, (S (cols t)).card ≤ sz t)
    (s : Fin 13)
    {r : ℕ} (hr : r ≤ 8) (vs : Fin r → Fin 13) (hinj : Function.Injective vs)
    (hneed : ∀ v, 0 < needed L b s v → ∃ i, vs i = v)
    (masks : Fin r → ℕ)
    (hmasks : ∀ i t, bitOn (masks i) t.val = true ↔ vs i ∈ S (cols t))
    (xs : List ℕ)
    (hchk : checkFast 6 (sz 0) (sz 1) (sz 2) (sz 3) (sz 4) (sz 5)
      (List.ofFn fun i => (available L b (vs i),
        masks i, needed L b s (vs i))) xs = true) :
    False := by
  have hcols_inj : Function.Injective cols := fun a a' he =>
    P.injective (Fin.ext (by rw [← hcols a, ← hcols a', he]))
  let need := needed L b s
  let deg := fun i => available L b (vs i)
  obtain ⟨hneed_ok, hbit, hcnt⟩ := checkFast_sound (m := 6) (Or.inr rfl) hr sz
    (sz 0) (sz 1) (sz 2) (sz 3) (sz 4) (sz 5) rfl rfl rfl rfl rfl (fun _ => rfl)
    deg masks (fun i => need (vs i)) xs hchk
  have hdeg (v : Fin 13) := deg_eq_12_n4_one L hsize hlin hcov b hb hb4 hb3 v
  have hdeg_le (i : Fin r) : deg i +
      2 * ((L.filter fun a => 3 ≤ a.card).filter fun a => vs i ∈ a).card +
      (if vs i ∈ b then 1 else 0) ≤ 12 := by
    have h := hdeg (vs i)
    dsimp only [deg, available]
    split_ifs at h ⊢ <;> omega
  have hfree (i : Fin r) (t : Fin 6) (ht : bitOn (xs.getD i.val 0) t.val = true) :
      vs i ∉ S (cols t) := by
    intro hmem
    have hf := (hbit i t ht).1
    rw [(hmasks i t).mpr hmem] at hf
    contradiction
  obtain ⟨N, hsub, hmatch, havoid, hpdisj, hunused, hcover⟩ :=
    build_precover_of_bitmask_fin L hsize hlin hcov b hb hb4 hb3 S cols hcols_inj sz hsz
      need vs hinj hneed deg hdeg_le (fun i => xs.getD i.val 0)
      hfree hneed_ok (fun i t ht => (hbit i t ht).2) hcnt
  have h6 : N 6 = ∅ := hunused 6 fun t ht => by
    have hl := (P t).isLt
    have he := hcols t
    rw [ht] at he
    simp at he
    omega
  have hrem (v : Fin 13) :
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤
        if v ∈ b ∧ v ≠ s then 5 else 6 := by
    have hp := hcover v
    have h12 := hdeg v
    have hsplit := card_sdiff_add_card_inter
      (L.filter fun e => e.card = 2 ∧ v ∈ e) (univ.biUnion N)
    dsimp only [need, needed, available] at hp
    split_ifs at hp h12 ⊢ <;> omega
  refine close_of_k7_beta_precover L hsize hlin hcov b hb hb4 hb3 hMcore c hc hc6 N
    hsub hmatch (fun A e he => (havoid (c A) e he).symm.mono_left (hS A))
    hpdisj h6 s ?_ ?_
  · intro v _
    have hr' := hrem v
    split_ifs at hr' <;> omega
  · intro v _ hne hvb
    simpa only [if_pos (And.intro hvb hne)] using hrem v

end E19H3Case5ScheduleBridge
end
section
/- Compute the schedule rows of the ordered active points. -/

open Finset
open scoped Classical
open E19H3Proof E19H3SmallCases E19H3Case5Buckets E19H3Case5Schedules

namespace E19H3Case5Rows

noncomputable def baseRow (b : Finset (Fin 13)) (d : Fin 13 → ℕ)
    (S : Fin 6 → Finset (Fin 13)) (v : Fin 13) : Vertex :=
  let av := 12 - 2 * d v - (if v ∈ b then 1 else 0)
  (av, maskOf S v, av - if v ∈ b then 5 else 6)

def bucketRow : Bucket → Vertex
  | .nearOne => (9, 0, 4)
  | .nearTwo t => (7, 2 ^ t.val, 2)
  | .farZero => (12, 0, 6)
  | .farOne t => (10, 2 ^ t.val, 4)

def lowerNeed (row : Vertex) : Vertex := (row.1, row.2.1, row.2.2 - 1)

theorem baseRow_of_bucket (b : Finset (Fin 13)) (d : Fin 13 → ℕ)
    (S : Fin 6 → Finset (Fin 13))
    (hd : ∀ v, (univ.filter fun t : Fin 6 => v ∈ S t).card +
      (if v ∈ b then 1 else 0) = d v)
    (a : Bucket) (v : Fin 13) (hv : v ∈ bucketSet b d S a) :
    baseRow b d S v = bucketRow a := by
  have hmask0 (hz : (univ.filter fun t : Fin 6 => v ∈ S t).card = 0) :
      maskOf S v = 0 := maskOf_eq_zero S v (card_eq_zero.mp hz)
  have hmask1 (t : Fin 6) (hv : (v ∈ b ∧ d v = 2) ∨ (v ∉ b ∧ d v = 1))
      (ht : v ∈ S t) : maskOf S v = 2 ^ t.val := by
    obtain ⟨u, hu, huniq⟩ := regular_membership_unique b d S hd hv
    have hut : u = t := (huniq t ht).symm
    have he : (univ.filter fun c : Fin 6 => v ∈ S c) = {t} := by
      ext c
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun hc => (huniq c hc).trans hut, fun h => h ▸ ht⟩
    rw [maskOf_eq_pow2 S v t he, pow2_eq_two_pow t.val (by omega)]
  cases a with
  | nearOne =>
    obtain ⟨hb, h1⟩ := mem_filter.mp hv
    have hh := hd v
    rw [if_pos hb, h1] at hh
    simp [baseRow, bucketRow, hb, h1, hmask0 (by omega)]
  | nearTwo t =>
    obtain ⟨hb, h2, ht⟩ := mem_filter.mp hv
    simp [baseRow, bucketRow, hb, h2, hmask1 t (Or.inl ⟨hb, h2⟩) ht]
  | farZero =>
    obtain ⟨hn, h0⟩ := mem_filter.mp hv
    have hb := (mem_sdiff.mp hn).2
    have hh := hd v
    rw [if_neg hb, h0] at hh
    simp [baseRow, bucketRow, hb, h0, hmask0 (by omega)]
  | farOne t =>
    obtain ⟨hn, h1, ht⟩ := mem_filter.mp hv
    have hb := (mem_sdiff.mp hn).2
    simp [baseRow, bucketRow, hb, h1, hmask1 t (Or.inr ⟨hb, h1⟩) ht]

theorem ordered_baseRows (b : Finset (Fin 13)) (d : Fin 13 → ℕ)
    (S : Fin 6 → Finset (Fin 13))
    (hd : ∀ v, (univ.filter fun t : Fin 6 => v ∈ S t).card +
      (if v ∈ b then 1 else 0) = d v) :
    (orderedPoints b d S).map (baseRow b d S) =
      order.flatMap (fun a => List.replicate (bucketSet b d S a).card (bucketRow a)) := by
  rw [orderedPoints, List.map_flatMap]
  apply List.flatMap_congr
  intro a _
  rw [List.map_congr_left (g := fun _ => bucketRow a)
    (fun v hv => baseRow_of_bucket b d S hd a v (mem_toList.mp hv))]
  simp

theorem map_selected (b : Finset (Fin 13)) (d : Fin 13 → ℕ)
    (S : Fin 6 → Finset (Fin 13))
    (s : Fin 13) (tail : List (Fin 13)) (hs : s ∈ b) (hnot : s ∉ tail) :
    (s :: tail).map (fun v =>
      let av := 12 - 2 * d v - (if v ∈ b then 1 else 0)
      (av, maskOf S v, av - if v ∈ b ∧ v ≠ s then 5 else 6)) =
      ((s :: tail).map (baseRow b d S)).modifyHead lowerNeed := by
  simp only [List.map_cons, List.modifyHead_cons]
  congr 1
  · simp [baseRow, lowerNeed, hs, Nat.sub_sub]
  · apply List.map_congr_left
    intro v hv
    have hne : v ≠ s := fun he => hnot (he ▸ hv)
    by_cases hvb : v ∈ b <;> simp [baseRow, hvb, hne]

theorem vertices_eq_lower_head (n1 n4 n5 z m4 m5 b0 b1 b2 b3 : ℕ) (cs : List ℕ)
    (h4 : n4 < 2) (h5 : n5 < 2) :
    vertices n1 n4 n5 z m4 m5 b0 b1 b2 b3 cs =
      (List.replicate n1 (9, 0, 4) ++ List.replicate n4 (7, 16, 2) ++
        List.replicate n5 (7, 32, 2) ++ cs.map (fun t => (7, 2 ^ t, 2))).modifyHead lowerNeed ++
      List.replicate z (12, 0, 6) ++ List.replicate m4 (10, 16, 4) ++
      List.replicate m5 (10, 32, 4) ++ List.replicate b0 (10, 1, 4) ++
      List.replicate b1 (10, 2, 4) ++ List.replicate b2 (10, 4, 4) ++
      List.replicate b3 (10, 8, 4) := by
  cases n1 with
  | succ n =>
    simp [vertices, lowerNeed, List.replicate_succ, List.append_assoc]
  | zero =>
    interval_cases n4 <;> interval_cases n5 <;> cases cs <;>
      simp [vertices, lowerNeed, List.replicate_succ, List.append_assoc]

end E19H3Case5Rows
end
section
/- Geometry constraints for the Case 5 schedules with outside degree-two points. -/

open Finset
open scoped Classical
open E19H3Proof E19H3SmallCases

namespace E19H3Case5FarTwo

theorem two_regular_colors (b : Finset (Fin 13)) (d : Fin 13 → ℕ)
    (S : Fin 6 → Finset (Fin 13))
    (hd : ∀ v, (univ.filter fun t : Fin 6 => v ∈ S t).card +
      (if v ∈ b then 1 else 0) = d v)
    (v : Fin 13) (hb : v ∉ b) (hv : d v = 2) :
    ∃ a b : Fin 6, a < b ∧ (univ.filter fun t : Fin 6 => v ∈ S t) = {a,b} ∧
      maskOf S v = 2 ^ a.val + 2 ^ b.val := by
  have h : (univ.filter fun t : Fin 6 => v ∈ S t).card = 2 := by
    simpa only [if_neg hb, add_zero, hv] using hd v
  obtain ⟨a,b,hab,he⟩ := card_eq_two.mp h
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact ⟨a,b,hlt,he,by
      rw [maskOf_eq_add_pow2 S v a b hab he, pow2_eq_two_pow a.val (by omega),
        pow2_eq_two_pow b.val (by omega)]⟩
  · have he' : (univ.filter fun t : Fin 6 => v ∈ S t) = {b,a} :=
      he.trans (pair_comm _ _)
    exact ⟨b,a,hgt,he',by
      rw [maskOf_eq_add_pow2 S v b a hab.symm he', pow2_eq_two_pow a.val (by omega),
        pow2_eq_two_pow b.val (by omega)]⟩

theorem support_intersection_bound {α β : Type*} [DecidableEq β]
    (F G : Finset α) (points : α → Finset β)
    (hlin : ∀ A ∈ F, ∀ B ∈ G, (points A ∩ points B).card ≤ 1) :
    (F.biUnion points ∩ G.biUnion points).card ≤ F.card * G.card := by
  have he : F.biUnion points ∩ G.biUnion points =
      F.biUnion (fun A => G.biUnion fun B => points A ∩ points B) := by
    ext v
    simp only [mem_biUnion, mem_inter]
    constructor
    · rintro ⟨⟨A,hA,hvA⟩, B,hB,hvB⟩
      exact ⟨A,hA,B,hB,hvA,hvB⟩
    · rintro ⟨A,hA,B,hB,hvA,hvB⟩
      exact ⟨⟨A,hA,hvA⟩, B,hB,hvB⟩
  rw [he]
  apply card_biUnion_le_card_mul
  intro A hA
  have h := card_biUnion_le_card_mul G (fun B => points A ∩ points B) 1 (hlin A hA)
  simpa only [mul_one] using h

theorem exact_color_supports (T : Finset (Finset (Fin 13))) (c : ↑T → Fin 6)
    (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (htriple : ∀ A ∈ T, A.card = 3) (i : Fin 6)
    (hsz : (univ.filter fun A : ↑T => c A = i).card = if i.val < 4 then 2 else 1) :
    ((univ.filter fun A : ↑T => c A = i).biUnion (·.1)).card =
      if i.val < 4 then 6 else 3 := by
  let F := univ.filter fun A : ↑T => c A = i
  have hdj : (F : Set ↑T).PairwiseDisjoint (fun A : ↑T => A.1) := by
    intro A hA B hB hne
    apply disjoint_iff_inter_eq_empty.mpr
    apply not_nonempty_iff_eq_empty.mp
    intro hi
    exact hc A B hne hi ((mem_filter.mp hA).2.trans (mem_filter.mp hB).2.symm)
  change (F.biUnion (·.1)).card = _
  rw [card_biUnion hdj, sum_congr rfl (fun A _ => htriple A.1 A.2), sum_const, smul_eq_mul]
  change F.card = _ at hsz
  rw [hsz]
  split_ifs <;> decide


theorem color_pair_capacity (L T : Finset (Finset (Fin 13))) (hT : T ⊆ L)
    (hlin : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    (c : ↑T → Fin 6) (i j : Fin 6) (hij : i ≠ j)
    (hsz : ∀ k : Fin 6, (univ.filter fun A : ↑T => c A = k).card = if k.val < 4 then 2 else 1) :
    let support := fun k : Fin 6 => (univ.filter fun A : ↑T => c A = k).biUnion (·.1)
    (support i ∩ support j).card ≤
      (if i.val < 4 then 2 else 1) * (if j.val < 4 then 2 else 1) := by
  intro support
  let F := univ.filter fun A : ↑T => c A = i
  let G := univ.filter fun A : ↑T => c A = j
  have hc := support_intersection_bound F G Subtype.val (by
    intro A ha B hb
    apply hlin A.1 (hT A.2) B.1 (hT B.2)
    intro he
    have hAB : A = B := Subtype.ext he
    exact hij (((mem_filter.mp ha).2).symm.trans (hAB ▸ (mem_filter.mp hb).2)))
  change (support i ∩ support j).card ≤ F.card * G.card at hc
  rw [hsz i, hsz j] at hc
  exact hc

private theorem deficit_by_degree (U : Finset (Fin 13)) (d : Fin 13 → ℕ)
    (h4 : ∀ v, d v ≤ 4) :
    (∑ v ∈ U, (4 - d v)) = 4 * (U.filter fun v => d v = 0).card +
      3 * (U.filter fun v => d v = 1).card + 2 * (U.filter fun v => d v = 2).card +
      (U.filter fun v => d v = 3).card := by
  have hmaps (v : Fin 13) (_ : v ∈ U) : d v ∈ range 5 := mem_range.mpr (Nat.lt_succ_of_le (h4 v))
  have h := (sum_fiberwise_of_maps_to' hmaps (fun j => 4 - j)).symm
  simpa [Finset.sum_range_succ, Finset.sum_const, smul_eq_mul, Nat.mul_comm] using h

theorem exact_deficit_budget (L : Finset (Finset (Fin 13)))
    (hcard : (L.filter fun a => 3 ≤ a.card).card = 11)
    (b : Finset (Fin 13)) (hb : b ∈ L) (hb4 : b.card = 4)
    (hb3 : ∀ a ∈ L, a ≠ b → a.card ≤ 3)
    (h4 : ∀ v : Fin 13, ((L.filter fun a => 3 ≤ a.card).filter fun a => v ∈ a).card ≤ 4) :
    let d := fun v : Fin 13 => ((L.filter fun a => 3 ≤ a.card).filter fun a => v ∈ a).card
    let n := fun k => (b.filter fun v => d v = k).card
    let q := fun k => ((univ \ b).filter fun v => d v = k).card
    3 * n 1 + 2 * n 2 + 4 * q 0 + 3 * q 1 + 2 * q 2 + (n 3 + q 3) = 18 := by
  intro d n q
  have h0 : b.filter (fun v => d v = 0) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨hv, heq⟩ := mem_filter.mp hv
    have hpos : 0 < d v := card_pos.mpr ⟨b, mem_filter.mpr ⟨mem_filter.mpr ⟨hb, by omega⟩, hv⟩⟩
    omega
  have hi := deficit_by_degree b d h4
  have ho := deficit_by_degree (univ \ b) d h4
  have hsplit := sum_sdiff (subset_univ b) (f := fun v => 4 - d v)
  have htotal : (∑ v : Fin 13, (4 - d v)) = 18 := sum_deficit_H3 L hcard b hb hb4 hb3 h4
  rw [ho, hi, h0, card_empty, mul_zero, zero_add, htotal] at hsplit
  change 4 * q 0 + 3 * q 1 + 2 * q 2 + q 3 + (3 * n 1 + 2 * n 2 + n 3) = 18 at hsplit
  omega


open E19H3Case5Buckets E19H3Case5Rows

noncomputable def farTwoPoints (b : Finset (Fin 13)) (d : Fin 13 → ℕ)
    (S : Fin 6 → Finset (Fin 13)) : List (Fin 13) :=
  (((univ \ b).filter fun v => d v = 2).toList).mergeSort (fun v w => decide (maskOf S v ≤ maskOf S w))

theorem mem_farTwoPoints (b : Finset (Fin 13)) (d : Fin 13 → ℕ)
    (S : Fin 6 → Finset (Fin 13)) (v : Fin 13) :
    v ∈ farTwoPoints b d S ↔ v ∉ b ∧ d v = 2 := by
  simp [farTwoPoints, List.mem_mergeSort]

noncomputable def activePoints (b : Finset (Fin 13)) (d : Fin 13 → ℕ)
    (S : Fin 6 → Finset (Fin 13)) : List (Fin 13) :=
  orderedPoints b d S ++ farTwoPoints b d S

theorem activePoints_nodup (b : Finset (Fin 13)) (d : Fin 13 → ℕ)
    (S : Fin 6 → Finset (Fin 13))
    (hd : ∀ v, (univ.filter fun t : Fin 6 => v ∈ S t).card +
      (if v ∈ b then 1 else 0) = d v) :
    (activePoints b d S).Nodup := by
  have hfar : (farTwoPoints b d S).Nodup := (nodup_toList _).mergeSort
  refine List.nodup_append.mpr ⟨orderedPoints_nodup b d S hd, hfar, ?_⟩
  intro v hnear w hfar hEq
  subst w
  obtain ⟨hb, hdv⟩ := (mem_farTwoPoints b d S v).mp hfar
  simp only [orderedPoints, List.mem_flatMap, mem_toList] at hnear
  obtain ⟨a, _, ha⟩ := hnear
  cases a <;> simp only [bucketSet, mem_filter] at ha
  · exact hb ha.1
  · exact hb ha.1
  · omega
  · omega

theorem mem_activePoints (b : Finset (Fin 13)) (d : Fin 13 → ℕ)
    (S : Fin 6 → Finset (Fin 13))
    (hd : ∀ v, (univ.filter fun t : Fin 6 => v ∈ S t).card +
      (if v ∈ b then 1 else 0) = d v)
    (v : Fin 13) : v ∈ activePoints b d S ↔ d v ≤ 2 := by
  simp only [activePoints, List.mem_append, mem_farTwoPoints]
  constructor
  · rintro (hnear | ⟨_, heq⟩)
    · simp only [orderedPoints, List.mem_flatMap, mem_toList] at hnear
      obtain ⟨a, _, ha⟩ := hnear
      cases a <;> simp only [bucketSet, mem_filter] at ha <;> omega
    · omega
  · intro hv
    by_cases hfar : v ∉ b ∧ d v = 2
    · exact Or.inr hfar
    · apply Or.inl
      have hmem (a : Bucket) (ha : v ∈ bucketSet b d S a) : v ∈ orderedPoints b d S :=
        List.mem_flatMap.mpr ⟨a, mem_order a, mem_toList.mpr ha⟩
      by_cases hb : v ∈ b
      · have hpos := hd v
        rw [if_pos hb] at hpos
        rcases show d v = 1 ∨ d v = 2 by omega with h1 | h2
        · exact hmem .nearOne (mem_filter.mpr ⟨hb, h1⟩)
        · obtain ⟨t, ht, _⟩ := regular_membership_unique b d S hd (Or.inl ⟨hb, h2⟩)
          exact hmem (.nearTwo t) (mem_filter.mpr ⟨hb, h2, ht⟩)
      · have hout := mem_sdiff.mpr ⟨mem_univ v, hb⟩
        have hne : d v ≠ 2 := fun he => hfar ⟨hb, he⟩
        rcases show d v = 0 ∨ d v = 1 by omega with h0 | h1
        · exact hmem .farZero (mem_filter.mpr ⟨hout, h0⟩)
        · obtain ⟨t, ht, _⟩ := regular_membership_unique b d S hd (Or.inr ⟨hb, h1⟩)
          exact hmem (.farOne t) (mem_filter.mpr ⟨hout, h1, ht⟩)

theorem map_farTwoPoints (b : Finset (Fin 13)) (d : Fin 13 → ℕ)
    (S : Fin 6 → Finset (Fin 13)) :
    (farTwoPoints b d S).map (baseRow b d S) =
      (farTwoPoints b d S).map (fun v => (8, maskOf S v, 2)) := by
  apply List.map_congr_left
  intro v hv
  obtain ⟨hb, heq⟩ := (mem_farTwoPoints b d S v).mp hv
  simp [baseRow, hb, heq]


theorem low_degree_color_capacity (b : Finset (Fin 13)) (d : Fin 13 → ℕ)
    (S : Fin 6 → Finset (Fin 13)) (t : Fin 6) :
    (bucketSet b d S (.nearTwo t)).card + (bucketSet b d S (.farOne t)).card +
      ((S t \ b).filter fun v => d v = 2).card ≤ (S t).card := by
  let a := bucketSet b d S (.nearTwo t)
  let o := bucketSet b d S (.farOne t)
  let q := (S t \ b).filter fun v => d v = 2
  have ha (v : Fin 13) (hv : v ∈ a) : v ∈ b ∧ v ∈ S t :=
    ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.2⟩
  have ho (v : Fin 13) (hv : v ∈ o) : v ∉ b ∧ d v = 1 ∧ v ∈ S t :=
    ⟨(mem_sdiff.mp (mem_filter.mp hv).1).2, (mem_filter.mp hv).2⟩
  have hq (v : Fin 13) (hv : v ∈ q) : v ∈ S t ∧ v ∉ b ∧ d v = 2 :=
    ⟨(mem_sdiff.mp (mem_filter.mp hv).1).1, (mem_sdiff.mp (mem_filter.mp hv).1).2,
      (mem_filter.mp hv).2⟩
  have hao : Disjoint a o := disjoint_left.mpr fun v hva hvo => (ho v hvo).1 (ha v hva).1
  have hqao : Disjoint (a ∪ o) q := by
    refine disjoint_left.mpr fun v hv hqv => ?_
    rcases mem_union.mp hv with hva | hvo
    · exact (hq v hqv).2.1 (ha v hva).1
    · have := (ho v hvo).2.1
      have := (hq v hqv).2.2
      omega
  have hsub : (a ∪ o) ∪ q ⊆ S t :=
    union_subset (union_subset (fun v hv => (ha v hv).2) (fun v hv => (ho v hv).2.2))
      (fun v hv => (hq v hv).1)
  have h := card_le_card hsub
  rwa [card_union_of_disjoint hqao, card_union_of_disjoint hao] at h

end E19H3Case5FarTwo
end
section
/- Checked schedules for four degree-one points on the four-set and one degree-two point outside. -/

open E19H3Case5Schedules E19H3SmallCases E19H3SmallTables

namespace E19H3Case5TightOne

def swapSingletonMasks (m : Nat) : Nat :=
  m % 16 + 16 * ((m / 32) % 2) + 32 * ((m / 16) % 2)

def nearRows : List Vertex := [(9, 0, 3), (9, 0, 4), (9, 0, 4), (9, 0, 4)]

def farOtherRows : List (List Vertex) :=
  [[], [(12, 0, 6)], [(10, 1, 4)], [(10, 2, 4)], [(10, 4, 4)], [(10, 8, 4)],
   [(10, 16, 4)], [(10, 32, 4)]]

def farTwoMasks : List Nat := [3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48]

def profiles : List (List Vertex) :=
  farOtherRows.flatMap fun far => farTwoMasks.map fun m => nearRows ++ far ++ [(8, m, 2)]

def checkSchedule (p : List Vertex) (w : Nat) : Bool :=
  let ms := decode p.length (w / 2)
  let adjusted := if w % 2 = 0 then p else p.map fun (d, f, n) => (d, swapSingletonMasks f, n)
  checkFast 6 6 6 6 6 3 3 adjusted ms

def witnesses : List Nat := [
  432958436, 365865956, 330722232, 231648740, 196505016, 131312616, 231648740, 196505016, 131312616, 131312616, 231648740, 196505016,
  131312616, 131312616, 131312616, 27914038244, 23619087332, 21470014392, 15029153252, 12880080312, 8587029480, 15029153252, 12880080312, 8587029480,
  8587029480, 15029153252, 12880080312, 8587029480, 8587029480, 8587029480, 26804648420, 22509697508, 20362718192, 13921860068, 11772784112, 7479929840,
  13921860068, 11772784112, 7479929840, 7479929840, 13921860068, 11772784112, 7479929840, 7479929840, 7479929840, 26771093988, 22476143076, 20329163760,
  13888305636, 11739229680, 7446375408, 13888305636, 11739229680, 7446375408, 7446375408, 13888305636, 11739229680, 7446375408, 7446375408, 7446375408,
  26703985128, 22409034216, 20262074856, 13821196776, 11675269608, 7380315120, 13821196776, 11675269608, 7380315120, 7380315120, 13821196776, 11675269608,
  7380315120, 7380315120, 7380315120, 26571864552, 22276913640, 20130982896, 13687011816, 11541048816, 7246130160, 13687011816, 11541048816, 7246130160,
  7246130160, 13687011816, 11541048816, 7246130160, 7246130160, 7246130160, 43483298280, 39188347368, 37042416624, 39188347368, 11272616432, 6977665520,
  39188347369, 11272616432, 6977665520, 6977665520, 39188347368, 11272616432, 6977665520, 6977665520, 6977665520, 43483298280, 39188347368, 37042416624,
  39188347368, 11272616432, 6977665520, 13687011816, 11272616432, 6977665520, 6977665520, 39188347368, 11272616432, 6977665520, 6977665520, 6977665520]

set_option maxHeartbeats 1600000 in
theorem witnesses_ok : zipAll checkSchedule profiles witnesses = true := by decide +kernel

theorem witness_exists (p : List Vertex) (hp : p ∈ profiles) :
    ∃ w, checkSchedule p w = true :=
  zipAll_exists checkSchedule profiles witnesses witnesses_ok hp

theorem two_color_mask_mem :
    ∀ a b : Fin 6, a < b → 2 ^ a.val + 2 ^ b.val ∈ farTwoMasks := by decide +kernel

theorem single_color_row_mem :
    ∀ a : Fin 6, [(10, 2 ^ a.val, 4)] ∈ farOtherRows := by decide +kernel

end E19H3Case5TightOne
end
section
/- Profiles with one outside degree-two point satisfying the color support capacities. -/

open E19H3Case5Schedules E19H3SmallCases E19H3SmallTables E19H3Case5TightOne

namespace E19H3Case5OneProfiles

def outsideDeficit (nearCount : Nat) (p : List Vertex) : Nat :=
  ((p.drop nearCount).map fun (av, _, _) => (av - 4) / 2).sum

def fitsSupport (p : List Vertex) : Bool :=
  (List.range 6).all fun c =>
    Nat.ble (p.countP fun (_, m, _) => bOn m c) (if c < 4 then 6 else 3)

def profilesOne (n1 n2 : Nat) : List (List Vertex) :=
  (E19H3Case5Schedules.profiles n1 n2).flatMap fun p =>
    if 2 + outsideDeficit (n1 + n2) p ≤ 18 - 3 * n1 - 2 * n2 then
      (farTwoMasks.map fun m => p ++ [(8, m, 2)]).filter fitsSupport
    else []

theorem mem_profilesOne (n1 n2 : Nat) (p : List Vertex) (m : Nat)
    (hp : p ∈ E19H3Case5Schedules.profiles n1 n2)
    (hd : 2 + outsideDeficit (n1 + n2) p ≤ 18 - 3 * n1 - 2 * n2)
    (hm : m ∈ farTwoMasks) (hfit : fitsSupport (p ++ [(8, m, 2)]) = true) :
    p ++ [(8, m, 2)] ∈ profilesOne n1 n2 := by
  refine List.mem_flatMap.mpr ⟨p, hp, ?_⟩
  rw [if_pos hd]
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨m, hm, rfl⟩, hfit⟩


def swapFirstPairMasks (m : Nat) : Nat :=
  m - m % 4 + 2 * (m % 2) + (m / 2) % 2

def checkOneSchedule (p : List Vertex) (w : Nat) : Bool :=
  let permuteMask := if w % 3 = 1 then swapFirstPairMasks
    else if w % 3 = 2 then swapSingletonMasks else id
  checkFast 6 6 6 6 6 3 3
    (p.map fun (d, f, n) => (d, permuteMask f, n))
    (decode p.length (w / 3))

end E19H3Case5OneProfiles
end
section
/- Extend the Case 5 profile enumeration to several outside degree-two points. -/

open E19H3SmallTables E19H3Case5Schedules E19H3Case5TightOne E19H3Case5OneProfiles

namespace E19H3Case5ManyProfiles

def orderedMasks (minMask : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | count + 1 =>
    (farTwoMasks.filter fun m => minMask ≤ m).flatMap fun m =>
      (orderedMasks m count).map (m :: ·)

theorem mem_orderedMasks (ms : List Nat) (minMask : Nat)
    (hmem : ∀ m ∈ ms, m ∈ farTwoMasks)
    (hmin : ∀ m ∈ ms, minMask ≤ m)
    (horder : ms.Pairwise (· ≤ ·)) : ms ∈ orderedMasks minMask ms.length := by
  induction ms generalizing minMask with
  | nil => simp [orderedMasks]
  | cons m tail ih =>
    obtain ⟨hle, htail⟩ := List.pairwise_cons.mp horder
    apply List.mem_flatMap.mpr
    refine ⟨m, List.mem_filter.mpr ⟨hmem m (by simp), ?_⟩, ?_⟩
    · simpa using hmin m (by simp)
    · exact List.mem_map.mpr ⟨tail, ih m (fun n hn => hmem n (List.mem_cons_of_mem _ hn)) hle htail, rfl⟩

def profilesMany (n1 n2 count : Nat) : List (List Vertex) :=
  (E19H3Case5Schedules.profiles n1 n2).flatMap fun p =>
    if 2 * count + outsideDeficit (n1 + n2) p ≤ 18 - 3 * n1 - 2 * n2 then
      ((orderedMasks 0 count).map fun ms => p ++ ms.map (fun m => (8, m, 2))).filter fitsSupport
    else []

theorem mem_profilesMany (n1 n2 count : Nat) (p : List Vertex) (ms : List Nat)
    (hp : p ∈ E19H3Case5Schedules.profiles n1 n2)
    (hd : 2 * count + outsideDeficit (n1 + n2) p ≤ 18 - 3 * n1 - 2 * n2)
    (hm : ms ∈ orderedMasks 0 count)
    (hfit : fitsSupport (p ++ ms.map (fun m => (8, m, 2))) = true) :
    p ++ ms.map (fun m => (8, m, 2)) ∈ profilesMany n1 n2 count := by
  refine List.mem_flatMap.mpr ⟨p, hp, ?_⟩
  rw [if_pos hd]
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨ms, hm, rfl⟩, hfit⟩

end E19H3Case5ManyProfiles
end
section
/- Realize a bounded Case 5 schedule profile as an enumeration of actual points. -/

open Finset
open scoped Classical
open E19H3Case5FarTwo E19H3Case5OneProfiles E19H3Case5TightOne E19H3SmallTables E19H3Proof
open E19H3SmallCases E19H3Case5Buckets E19H3Case5Schedules E19H3Case5Rows E19H3Case5Counts

open E19H3Case5ManyProfiles

namespace E19H3Case5ManyRealize

theorem realize (L : Finset (Finset (Fin 13))) (b : Finset (Fin 13))
    (S : Fin 6 → Finset (Fin 13))
    (d : Fin 13 → ℕ) (hd_eq : d = fun v => ((L.filter fun a => 3 ≤ a.card).filter fun a => v ∈ a).card)
    (hd : ∀ v, (univ.filter fun t : Fin 6 => v ∈ S t).card +
      (if v ∈ b then 1 else 0) = d v)
    (hsupport : ∀ t : Fin 6, (S t).card ≤ if t.val < 4 then 6 else 3)
    (hlo : 2 ≤ (b.filter fun v => d v = 1).card + (b.filter fun v => d v = 2).card)
    (hzero : ((univ \ b).filter fun v => d v = 0).card < 2)
    (hbudget : 2 * ((univ \ b).filter fun v => d v = 2).card + 4 * ((univ \ b).filter fun v => d v = 0).card +
      3 * ((univ \ b).filter fun v => d v = 1).card ≤
      18 - 3 * (b.filter fun v => d v = 1).card - 2 * (b.filter fun v => d v = 2).card)
    (hnear : ∀ t : Fin 6, (bucketSet b d S (.nearTwo t)).card ≤ if t.val < 4 then 2 else 1)
    (hfar : ∀ t : Fin 6, 4 ≤ t.val → (bucketSet b d S (.farOne t)).card ≤ 1)
    (hmono : ∀ i j : Fin 6, i.val < 4 → j.val < 4 → i ≤ j →
      (bucketSet b d S (.farOne i)).card ≤ (bucketSet b d S (.farOne j)).card) :
    ∃ (s : Fin 13) (r : ℕ) (vs : Fin r → Fin 13),
      Function.Injective vs ∧
      (∀ v, 0 < E19H3Case5ScheduleBridge.needed L b s v → ∃ i, vs i = v) ∧
      (List.ofFn fun i => (E19H3Case5ScheduleBridge.available L b (vs i),
        maskOf S (vs i), E19H3Case5ScheduleBridge.needed L b s (vs i))) ∈
        profilesMany (b.filter fun v => d v = 1).card (b.filter fun v => d v = 2).card
          ((univ \ b).filter fun v => d v = 2).card := by
  let n1 := (b.filter fun v => d v = 1).card
  let n2 := (b.filter fun v => d v = 2).card
  let q2 := ((univ \ b).filter fun v => d v = 2).card
  let z := ((univ \ b).filter fun v => d v = 0).card
  let near (t : Fin 6) := (bucketSet b d S (.nearTwo t)).card
  let far (t : Fin 6) := (bucketSet b d S (.farOne t)).card
  let cs : List ℕ := List.replicate (near 0) 0 ++ List.replicate (near 1) 1 ++
    List.replicate (near 2) 2 ++ List.replicate (near 3) 3
  have hlen : cs.length = n2 - near 4 - near 5 := by
    have hn := near_two_card b d S hd
    change n2 = ∑ t : Fin 6, near t at hn
    simp [Fin.sum_univ_succ] at hn
    simp only [cs, List.length_append, List.length_replicate]
    omega
  have hnear4 : near 4 < 2 := by have := hnear 4; norm_num at this; exact Nat.lt_succ_of_le this
  have hnear5 : near 5 < 2 := by have := hnear 5; norm_num at this; exact Nat.lt_succ_of_le this
  have hnear45 : near 4 + near 5 ≤ n2 := by
    have hn := near_two_card b d S hd
    change n2 = ∑ t : Fin 6, near t at hn
    simp [Fin.sum_univ_succ] at hn
    omega
  have hfar4 : far 4 < 2 := Nat.lt_succ_of_le (hfar 4 (by decide))
  have hfar5 : far 5 < 2 := Nat.lt_succ_of_le (hfar 5 (by decide))
  have hsum := far_one_card b d S hd
  change ((univ \ b).filter fun v => d v = 1).card = ∑ t : Fin 6, far t at hsum
  simp [Fin.sum_univ_succ] at hsum
  have hbud : 4 * z + 3 * (far 4 + far 5 + far 0 + far 1 + far 2 + far 3) ≤
      18 - 3 * n1 - 2 * n2 := by
    change 2 * q2 + 4 * z + 3 * ((univ \ b).filter fun v => d v = 1).card ≤ 18 - 3 * n1 - 2 * n2 at hbudget
    omega
  have hsorted : cs.Pairwise (· ≤ ·) := by
    simp [cs, List.pairwise_append, List.mem_replicate] <;> omega
  have hmem (i : ℕ) (hi : i ∈ cs) : i < 4 := by
    simp [cs, List.mem_replicate] at hi
    omega
  have hcap (i : ℕ) (hi : i < 4) : cs.count i ≤ 2 := by
    interval_cases i
    all_goals
      simp [cs, List.count_append, List.count_replicate]
      first
      | exact hnear 0
      | exact hnear 1
      | exact hnear 2
      | exact hnear 3
  let nearPts := (order.take 7).flatMap fun a => (bucketSet b d S a).toList
  let farPts := (order.drop 7).flatMap fun a => (bucketSet b d S a).toList
  let pts := orderedPoints b d S
  have hpts : pts = nearPts ++ farPts := by
    dsimp [pts, orderedPoints, nearPts, farPts]
    rw [← List.flatMap_append, List.take_append_drop]
  have hnpts : nearPts.length = n1 + n2 := near_one_two_length b d S hd
  have hnne : nearPts ≠ [] := by
    intro h
    rw [h] at hnpts
    change 2 ≤ n1+n2 at hlo
    simp at hnpts
    omega
  obtain ⟨s, next, hs⟩ := List.exists_cons_of_ne_nil hnne
  have hsb : s ∈ b := by
    have hm : s ∈ nearPts := by rw [hs]; simp
    obtain ⟨a, ha, hv⟩ := List.mem_flatMap.mp hm
    simp [order] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (mem_filter.mp (mem_toList.mp hv)).1
  have hpts' : pts = s :: (next ++ farPts) := by simp [hpts, hs]
  have hnd : pts.Nodup := orderedPoints_nodup b d S hd
  have hnot : s ∉ next ++ farPts := by
    rw [hpts'] at hnd
    exact (List.nodup_cons.mp hnd).1

  let far2 := farTwoPoints b d S
  let ms := far2.map (maskOf S)
  have hlenFar2 : far2.length = q2 := by simp [far2, farTwoPoints, q2]
  have hsortedFar2 : ms.Pairwise (· ≤ ·) := by
    have he := List.pairwise_mergeSort
      (le := fun v w : Fin 13 => decide (maskOf S v ≤ maskOf S w))
      (fun a b c hab hbc => decide_eq_true ((of_decide_eq_true hab).trans (of_decide_eq_true hbc)))
      (fun a b => by simpa using (le_total (maskOf S a) (maskOf S b)))
      (((univ \ b).filter fun v => d v = 2).toList)
    simpa [ms, far2, farTwoPoints, List.pairwise_map] using he
  have hM (m : ℕ) (hm : m ∈ ms) : m ∈ farTwoMasks := by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hm
    obtain ⟨hvb, hvd⟩ := (mem_farTwoPoints b d S v).mp hv
    obtain ⟨a, t, hat, _, hmask⟩ := two_regular_colors b d S hd v hvb hvd
    rw [hmask]
    exact two_color_mask_mem a t hat
  have hordered : ms ∈ orderedMasks 0 q2 := by
    have hm := mem_orderedMasks ms 0 hM (fun m _ => Nat.zero_le m) hsortedFar2
    have hlenMs : ms.length = q2 := by simpa only [ms, List.length_map] using hlenFar2
    simpa only [hlenMs] using hm
  let full := activePoints b d S
  have hfullNodup : full.Nodup := activePoints_nodup b d S hd
  let r := full.length
  let vs : Fin r → Fin 13 := full.get
  refine ⟨s, r, vs, List.nodup_iff_injective_get.mp hfullNodup, ?_, ?_⟩
  · intro v hv
    have hvd : d v ≤ 2 := by
      dsimp only [E19H3Case5ScheduleBridge.needed, E19H3Case5ScheduleBridge.available] at hv
      rw [← show d v = _ from congrFun hd_eq v] at hv
      by_cases h : v ∈ b ∧ v ≠ s
      · rw [if_pos h, if_pos h.1] at hv
        omega
      · rw [if_neg h] at hv
        omega
    have hvp : v ∈ full := (mem_activePoints b d S hd v).mpr hvd
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hvp
    exact ⟨⟨j, hj⟩, he⟩
  · have hnearRows : nearPts.map (baseRow b d S) =
        List.replicate n1 (9, 0, 4) ++ List.replicate (near 4) (7, 16, 2) ++
        List.replicate (near 5) (7, 32, 2) ++ cs.map (fun t => (7, 2 ^ t, 2)) := by
      have hreplace : ∀ a,
          ((bucketSet b d S a).toList.map (baseRow b d S)) =
            List.replicate (bucketSet b d S a).card (bucketRow a) := by
        intro a
        rw [List.map_congr_left (g := fun _ => bucketRow a)
          (fun v hv => baseRow_of_bucket b d S hd a v (mem_toList.mp hv))]
        simp
      simp [nearPts, order, hreplace, cs, near, n1, bucketRow, List.map_replicate,
        List.append_assoc] <;> rfl
    have hfarRows : farPts.map (baseRow b d S) =
        List.replicate z (12, 0, 6) ++ List.replicate (far 4) (10, 16, 4) ++
        List.replicate (far 5) (10, 32, 4) ++ List.replicate (far 0) (10, 1, 4) ++
        List.replicate (far 1) (10, 2, 4) ++ List.replicate (far 2) (10, 4, 4) ++
        List.replicate (far 3) (10, 8, 4) := by
      have hreplace : ∀ a,
          ((bucketSet b d S a).toList.map (baseRow b d S)) =
            List.replicate (bucketSet b d S a).card (bucketRow a) := by
        intro a
        rw [List.map_congr_left (g := fun _ => bucketRow a)
          (fun v hv => baseRow_of_bucket b d S hd a v (mem_toList.mp hv))]
        simp
      simp [farPts, order, hreplace, far, z, bucketRow, List.append_assoc] <;> rfl
    have hmod :
        (pts.map (baseRow b d S)).modifyHead lowerNeed =
          (nearPts.map (baseRow b d S)).modifyHead lowerNeed ++ farPts.map (baseRow b d S) := by
      simp [hpts, hs]
    let f (v : Fin 13) := (E19H3Case5ScheduleBridge.available L b v, maskOf S v,
      E19H3Case5ScheduleBridge.needed L b s v)
    let p := vertices n1 (near 4) (near 5) z (far 4) (far 5) (far 0) (far 1) (far 2) (far 3) cs
    have hshape : pts.map f = p := by
      have hf : f = fun v =>
          let av := 12 - 2 * d v - (if v ∈ b then 1 else 0)
          (av, maskOf S v, av - if v ∈ b ∧ v ≠ s then 5 else 6) := by
        funext v
        dsimp only [f, E19H3Case5ScheduleBridge.available, E19H3Case5ScheduleBridge.needed]
        rw [congrFun hd_eq v]
      rw [hf]
      unfold p
      rw [hpts', map_selected b d S s _ hsb hnot, ← hpts', hmod, hnearRows, hfarRows,
        vertices_eq_lower_head _ _ _ _ _ _ _ _ _ _ _ hnear4 hnear5]
      simp only [List.append_assoc]
    have hp : p ∈ E19H3Case5Schedules.profiles n1 n2 := by
      exact profiles_complete n1 n2 (near 4) (near 5) z (far 4) (far 5) (far 0) (far 1)
        (far 2) (far 3) cs hnear4 hnear5 hnear45 hzero hfar4 hfar5 hbud
        (hmono 0 1 (by decide) (by decide) (by decide))
        (hmono 1 2 (by decide) (by decide) (by decide))
        (hmono 2 3 (by decide) (by decide) (by decide)) hlen hsorted hmem hcap
    have hfar2Row (v : Fin 13) (hv : v ∈ far2) : f v = (8, maskOf S v, 2) := by
      obtain ⟨hvb, hvd⟩ := (mem_farTwoPoints b d S v).mp hv
      simp [f, E19H3Case5ScheduleBridge.available, E19H3Case5ScheduleBridge.needed,
        ← congrFun hd_eq v, hvb, hvd]
    have hfar2Map : far2.map f = ms.map (fun m => (8, m, 2)) := by
      rw [List.map_map]
      exact List.map_congr_left (fun v hv => hfar2Row v hv)
    have hlist : (List.ofFn (f ∘ full.get)) = full.map f := by
      rw [← List.map_ofFn, List.ofFn_get]
    have hfullRows : full.map f = p ++ ms.map (fun m => (8, m, 2)) := by
      change (pts ++ far2).map f = _
      rw [List.map_append, hshape, hfar2Map]
    have hfilter : fitsSupport (full.map f) = true := by
      apply List.all_eq_true.mpr
      intro j hj
      have hj6 : j < 6 := List.mem_range.mp hj
      let t : Fin 6 := ⟨j, hj6⟩
      have hts : j = t.val := rfl
      have hcard : (full.toFinset.filter fun v => v ∈ S t).card ≤ (S t).card :=
        card_le_card fun v hv => (mem_filter.mp hv).2
      rw [hfullNodup.card_eq_countP] at hcard
      have hm (v : Fin 13) : bOn (maskOf S v) j = decide (v ∈ S t) := by
        rw [bOn_eq_bitOn, hts, bitOn_maskOf (by omega : 6 ≤ 6) S v t]
      change Nat.ble ((full.map f).countP fun (_, m, _) => bOn m j)
        (if j < 4 then 6 else 3) = true
      rw [List.countP_map]
      have he : (fun v => bOn (f v).2.1 j) = fun v => decide (v ∈ S t) := funext hm
      simp only [Function.comp_def, he]
      exact Nat.ble_eq.mpr (hcard.trans (hsupport t))
    have hcost : outsideDeficit (n1 + n2) p =
        4 * z + 3 * (far 4 + far 5 + far 0 + far 1 + far 2 + far 3) := by
      have he : p = (nearPts.map (baseRow b d S)).modifyHead lowerNeed ++
          farPts.map (baseRow b d S) := by
        rw [hnearRows, hfarRows]
        unfold p
        rw [vertices_eq_lower_head _ _ _ _ _ _ _ _ _ _ _ hnear4 hnear5]
        simp only [List.append_assoc]
      have hlenNear : ((nearPts.map (baseRow b d S)).modifyHead lowerNeed).length = n1 + n2 := by
        simp [hnpts]
      unfold outsideDeficit
      rw [he, List.drop_left' hlenNear, hfarRows]
      simp [List.map_append, List.map_replicate, List.sum_append, List.sum_replicate,
        smul_eq_mul, Nat.mul_comm]
      omega
    have hbud2 : 2 * q2 + outsideDeficit (n1 + n2) p ≤ 18 - 3 * n1 - 2 * n2 := by
      rw [hcost]
      omega
    change List.ofFn (f ∘ full.get) ∈ profilesMany n1 n2 q2
    rw [hlist, hfullRows]
    exact mem_profilesMany n1 n2 q2 p ms hp hbud2 hordered (hfullRows ▸ hfilter)

end E19H3Case5ManyRealize
end
section
/- Schedule checker and soundness for all active points of a Case 5 profile. -/

open Finset
open scoped Classical
open E19H3Bal6Engine E19H3Proof E19H3SmallCases E19H3SmallTables E19H3Case5ScheduleBridge

namespace E19H3Case5WideSchedule

def checkColAll (m t szt : ℕ) (vs : List (ℕ × ℕ × ℕ)) (xs : List ℕ) : Bool :=
  (List.range 14).all (fun b => Nat.ble (cntLe m t szt b vs xs) b)

def checkFastAll (m sz0 sz1 sz2 sz3 sz4 sz5 : ℕ) (vs : List (ℕ × ℕ × ℕ)) (xs : List ℕ) : Bool :=
  checkVerts m sz0 sz1 sz2 sz3 sz4 sz5 vs xs &&
  checkColAll m 0 sz0 vs xs && checkColAll m 1 sz1 vs xs && checkColAll m 2 sz2 vs xs && checkColAll m 3 sz3 vs xs &&
  (Nat.ble m 4 || checkColAll m 4 sz4 vs xs) && (Nat.ble m 5 || checkColAll m 5 sz5 vs xs)

private theorem cntLe_le_rows (m t st bound : ℕ)
    (vs : List (ℕ × ℕ × ℕ)) (xs : List ℕ) :
    cntLe m t st bound vs xs ≤ vs.length := by
  induction vs generalizing xs with
  | nil => simp [cntLe]
  | cons v vs ih =>
    cases xs with
    | nil => simp [cntLe]
    | cons x xs =>
      obtain ⟨a, b, c⟩ := v
      have h := ih xs
      simp only [cntLe, List.length_cons]
      split_ifs <;> omega

private theorem checkColAll_of_checkCol (m t sz : ℕ)
    (vs : List (ℕ × ℕ × ℕ)) (xs : List ℕ) (hn : vs.length ≤ 8)
    (h : checkCol m t sz vs xs = true) : checkColAll m t sz vs xs = true := by
  apply List.all_eq_true.mpr
  intro b hb
  apply Nat.ble_eq.mpr
  by_cases h8 : b < 8
  · unfold checkCol at h
    simp only [Bool.and_eq_true, Nat.ble_eq] at h
    interval_cases b
    · exact h.1.1.1.1.1.1.1
    · exact h.1.1.1.1.1.1.2
    · exact h.1.1.1.1.1.2
    · exact h.1.1.1.1.2
    · exact h.1.1.1.2
    · exact h.1.1.2
    · exact h.1.2
    · exact h.2
  · exact (cntLe_le_rows m t sz b vs xs).trans (hn.trans (Nat.le_of_not_gt h8))

theorem checkFastAll_of_checkFast (m a b c d e f : ℕ)
    (vs : List (ℕ × ℕ × ℕ)) (xs : List ℕ) (hn : vs.length ≤ 8)
    (h : checkFast m a b c d e f vs xs = true) : checkFastAll m a b c d e f vs xs = true := by
  unfold checkFast at h
  unfold checkFastAll
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨hV, hA⟩, hB⟩, hC⟩, hD⟩, hE⟩, hF⟩ := h
  refine ⟨⟨⟨⟨⟨⟨hV, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact checkColAll_of_checkCol m 0 a vs xs hn hA
  · exact checkColAll_of_checkCol m 1 b vs xs hn hB
  · exact checkColAll_of_checkCol m 2 c vs xs hn hC
  · exact checkColAll_of_checkCol m 3 d vs xs hn hD
  · exact hE.imp_right (checkColAll_of_checkCol m 4 e vs xs hn)
  · exact hF.imp_right (checkColAll_of_checkCol m 5 f vs xs hn)

lemma checkFastAll_sound {m r : ℕ} (hm5 : m = 5 ∨ m = 6)
    (sz : Fin m → ℕ) (sz0 sz1 sz2 sz3 sz4 sz5 : ℕ)
    (hsz0 : sz ⟨0, by omega⟩ = sz0) (hsz1 : sz ⟨1, by omega⟩ = sz1)
    (hsz2 : sz ⟨2, by omega⟩ = sz2) (hsz3 : sz ⟨3, by omega⟩ = sz3)
    (hsz4 : sz ⟨4, by omega⟩ = sz4) (hsz5 : ∀ h : 5 < m, sz ⟨5, h⟩ = sz5)
    (deg2_lb mask need_r : Fin r → ℕ) (xs : List ℕ)
    (hchk : checkFastAll m sz0 sz1 sz2 sz3 sz4 sz5 (List.ofFn fun i : Fin r => (deg2_lb i, mask i, need_r i)) xs = true) :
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
  unfold checkFastAll at hchk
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
  · intro t b hb
    have hcol : checkColAll m t.1 (sz t) (List.ofFn fun i : Fin r => (deg2_lb i, mask i, need_r i)) xs = true := by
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
    have hcnt_le : cntLe m t.1 (sz t) b
        (List.ofFn fun i : Fin r => (deg2_lb i, mask i, need_r i)) xs ≤ b := by
      exact Nat.ble_eq.mp (List.all_eq_true.mp hcol b (List.mem_range.mpr hb))
    rw [cntLe_eq_card _ _ hlen] at hcnt_le
    convert hcnt_le using 2
    ext i; simp only [assign, mem_filter, mem_univ, true_and, bOn_eq_bitOn, futM_eq_futcnt m t.1 _ hm5 t.2]

theorem close_of_checked_schedule_all (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (b : Finset (Fin 13)) (hb : b ∈ L) (hb4 : b.card = 4)
    (hb3 : ∀ a ∈ L, a ≠ b → a.card ≤ 3)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun a => 3 ≤ a.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun a' => (a ∩ a').Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun a => 3 ≤ a.card) → Fin k)
          (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (c : ↑(L.filter fun a => 3 ≤ a.card) → Fin 7)
    (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hc6 : ∀ A, c A = 6 → A.1 = b)
    (P : Fin 6 ≃ Fin 6)
    (S : Fin 7 → Finset (Fin 13))
    (hS : ∀ A, A.1 ⊆ S (c A))
    (cols : Fin 6 → Fin 7)
    (hcols : ∀ t, (cols t).val = (P t).val)
    (sz : Fin 6 → ℕ) (hsz : ∀ t, (S (cols t)).card ≤ sz t)
    (s : Fin 13)
    {r : ℕ} (vs : Fin r → Fin 13) (hinj : Function.Injective vs)
    (hneed : ∀ v, 0 < needed L b s v → ∃ i, vs i = v)
    (masks : Fin r → ℕ)
    (hmasks : ∀ i t, bitOn (masks i) t.val = true ↔ vs i ∈ S (cols t))
    (xs : List ℕ)
    (hchk : checkFastAll 6 (sz 0) (sz 1) (sz 2) (sz 3) (sz 4) (sz 5)
      (List.ofFn fun i => (available L b (vs i),
        masks i, needed L b s (vs i))) xs = true) :
    False := by
  have hcols_inj : Function.Injective cols := fun a a' he =>
    P.injective (Fin.ext (by rw [← hcols a, ← hcols a', he]))
  let need := needed L b s
  let deg := fun i => available L b (vs i)
  obtain ⟨hneed_ok, hbit, hcnt⟩ := checkFastAll_sound (m := 6) (Or.inr rfl) sz
    (sz 0) (sz 1) (sz 2) (sz 3) (sz 4) (sz 5) rfl rfl rfl rfl rfl (fun _ => rfl)
    deg masks (fun i => need (vs i)) xs hchk
  have hdeg (v : Fin 13) := deg_eq_12_n4_one L hsize hlin hcov b hb hb4 hb3 v
  have hdeg_le (i : Fin r) : deg i +
      2 * ((L.filter fun a => 3 ≤ a.card).filter fun a => vs i ∈ a).card +
      (if vs i ∈ b then 1 else 0) ≤ 12 := by
    have h := hdeg (vs i)
    dsimp only [deg, available]
    split_ifs at h ⊢ <;> omega
  have hfree (i : Fin r) (t : Fin 6) (ht : bitOn (xs.getD i.val 0) t.val = true) :
      vs i ∉ S (cols t) := by
    intro hmem
    have hf := (hbit i t ht).1
    rw [(hmasks i t).mpr hmem] at hf
    contradiction
  obtain ⟨N, hsub, hmatch, havoid, hpdisj, hunused, hcover⟩ :=
    build_precover_of_bitmask_fin L hsize hlin hcov b hb hb4 hb3 S cols hcols_inj sz hsz
      need vs hinj hneed deg hdeg_le (fun i => xs.getD i.val 0)
      hfree hneed_ok (fun i t ht => (hbit i t ht).2) hcnt
  have h6 : N 6 = ∅ := hunused 6 fun t ht => by
    have hl := (P t).isLt
    have he := hcols t
    rw [ht] at he
    simp at he
    omega
  have hrem (v : Fin 13) :
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤
        if v ∈ b ∧ v ≠ s then 5 else 6 := by
    have hp := hcover v
    have h12 := hdeg v
    have hsplit := card_sdiff_add_card_inter
      (L.filter fun e => e.card = 2 ∧ v ∈ e) (univ.biUnion N)
    dsimp only [need, needed, available] at hp
    split_ifs at hp h12 ⊢ <;> omega
  refine close_of_k7_beta_precover L hsize hlin hcov b hb hb4 hb3 hMcore c hc hc6 N
    hsub hmatch (fun A e he => (havoid (c A) e he).symm.mono_left (hS A))
    hpdisj h6 s ?_ ?_
  · intro v _
    have hr' := hrem v
    split_ifs at hr' <;> omega
  · intro v _ hne hvb
    simpa only [if_pos (And.intro hvb hne)] using hrem v


noncomputable def neededSix (L : Finset (Finset (Fin 13))) (b : Finset (Fin 13))
    (s v : Fin 13) : ℕ :=
  available L b v - (if v ∈ insert s b then 7 else 6)

theorem close_of_checked_six_schedule (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (b : Finset (Fin 13)) (hb : b ∈ L) (hb4 : b.card = 4)
    (hb3 : ∀ a ∈ L, a ≠ b → a.card ≤ 3)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun a => 3 ≤ a.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun a' => (a ∩ a').Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun a => 3 ≤ a.card) → Fin k)
          (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (c : ↑(L.filter fun a => 3 ≤ a.card) → Fin 6)
    (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (S : Fin 6 → Finset (Fin 13))
    (hS : ∀ A, A.1 ⊆ S (c A))
    (cols : Fin 6 ≃ Fin 6)
    (sz : Fin 6 → ℕ) (hsz : ∀ t, (S (cols t)).card ≤ sz t)
    (s : Fin 13)
    {r : ℕ} (vs : Fin r → Fin 13) (hinj : Function.Injective vs)
    (hneed : ∀ v, 0 < neededSix L b s v → ∃ i, vs i = v)
    (masks : Fin r → ℕ)
    (hmasks : ∀ i t, bitOn (masks i) t.val = true ↔ vs i ∈ S (cols t))
    (xs : List ℕ)
    (hchk : checkFastAll 6 (sz 0) (sz 1) (sz 2) (sz 3) (sz 4) (sz 5)
      (List.ofFn fun i => (available L b (vs i),
        masks i, neededSix L b s (vs i))) xs = true) :
    False := by
  let need := neededSix L b s
  let deg := fun i => available L b (vs i)
  obtain ⟨hneed_ok, hbit, hcnt⟩ := checkFastAll_sound (m := 6) (Or.inr rfl) sz
    (sz 0) (sz 1) (sz 2) (sz 3) (sz 4) (sz 5) rfl rfl rfl rfl rfl (fun _ => rfl)
    deg masks (fun i => need (vs i)) xs hchk
  have hdeg (v : Fin 13) := deg_eq_12_n4_one L hsize hlin hcov b hb hb4 hb3 v
  have hdeg_le (i : Fin r) : deg i +
      2 * ((L.filter fun a => 3 ≤ a.card).filter fun a => vs i ∈ a).card +
      (if vs i ∈ b then 1 else 0) ≤ 12 := by
    have h := hdeg (vs i)
    dsimp only [deg, available]
    split_ifs at h ⊢ <;> omega
  have hfree (i : Fin r) (t : Fin 6) (ht : bitOn (xs.getD i.val 0) t.val = true) :
      vs i ∉ S (cols t) := by
    intro hmem
    have hf := (hbit i t ht).1
    rw [(hmasks i t).mpr hmem] at hf
    contradiction
  obtain ⟨N, _, hmatch, havoid, _, _, hcover⟩ :=
    build_precover_of_bitmask_fin L hsize hlin hcov b hb hb4 hb3 S cols cols.injective sz hsz
      need vs hinj hneed deg hdeg_le (fun i => xs.getD i.val 0)
      hfree hneed_ok (fun i t ht => (hbit i t ht).2) hcnt
  have hrem (v : Fin 13) :
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤
        if v ∈ insert s b then 7 else 6 := by
    have hp := hcover v
    have h12 := hdeg v
    have hsplit := card_sdiff_add_card_inter
      (L.filter fun e => e.card = 2 ∧ v ∈ e) (univ.biUnion N)
    dsimp only [need, neededSix, available] at hp
    split_ifs at hp h12 ⊢ <;> omega
  refine close_of_k6_star_precover L hlin b hb hb4 hMcore c hc N hmatch
    (fun A e he => (havoid (c A) e he).symm.mono_left (hS A)) s ?_ ?_
  · intro v
    have hv := hrem v
    split_ifs at hv <;> omega
  · intro v hv
    simpa only [if_neg hv] using hrem v

end E19H3Case5WideSchedule
end
section
/- A finite witness gives a color order and the pair demands in that order. -/

open Finset
open scoped Classical
open E19H3Proof E19H3SmallCases E19H3Case5Schedules E19H3Case5WideSchedule
open E19H3Case5ScheduleBridge

namespace E19H3Case5ManyWitness

def orderDigit (code j : Nat) : Nat := (code / 6 ^ j) % 6

def orderAt (code : Nat) (t : Fin 6) : Fin 6 :=
  ⟨orderDigit code t.val, Nat.mod_lt _ (by decide)⟩

def orderValid (code : Nat) : Bool :=
  (List.range 6).all fun i => (List.range 6).all fun j =>
    decide (i = j ∨ orderDigit code i ≠ orderDigit code j)

theorem orderAt_injective (code : Nat) (h : orderValid code = true) :
    Function.Injective (orderAt code) := by
  intro i j he
  have h1 := List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)
  have h2 := List.all_eq_true.mp h1 j.val (List.mem_range.mpr j.isLt)
  have hval : orderDigit code i.val = orderDigit code j.val := congrArg Fin.val he
  exact Fin.ext ((of_decide_eq_true h2).resolve_right (fun hn => hn hval))

def permutedMask (code mask : Nat) : Nat :=
  ∑ j ∈ range 6, if bitOn mask (orderDigit code j) = true then 2 ^ j else 0

theorem bitOn_permutedMask (code mask : Nat) (t : Fin 6) :
    bitOn (permutedMask code mask) t.val = bitOn mask (orderAt code t).val := by
  unfold permutedMask
  rw [bitOn_sum_two_pow 6 (by decide) _ t.val t.isLt]
  simp [orderAt]

def colorSize (j : Nat) : Nat := if j < 4 then 6 else 3

def reorderedRows (code : Nat) (p : List Vertex) : List Vertex :=
  p.map fun (a, m, d) => (a, permutedMask code m, d)

def checkOrdered (code : Nat) (p : List Vertex) (xs : List Nat) : Bool :=
  checkFastAll 6
    (colorSize (orderDigit code 0)) (colorSize (orderDigit code 1))
    (colorSize (orderDigit code 2)) (colorSize (orderDigit code 3))
    (colorSize (orderDigit code 4)) (colorSize (orderDigit code 5))
    (reorderedRows code p) xs

def checkManySchedule (p : List Vertex) (w : Nat) : Bool :=
  let code := w % 46656
  let xs := decode p.length (w / 46656)
  if code = 44790 then checkFastAll 6 6 6 6 6 3 3 p xs
  else orderValid code && checkOrdered code p xs

theorem close_of_many_profile_witness (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (b : Finset (Fin 13)) (hb : b ∈ L) (hb4 : b.card = 4)
    (hb3 : ∀ a ∈ L, a ≠ b → a.card ≤ 3)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun a => 3 ≤ a.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun a' => (a ∩ a').Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun a => 3 ≤ a.card) → Fin k)
          (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (c : ↑(L.filter fun a => 3 ≤ a.card) → Fin 7)
    (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hc6 : ∀ A, c A = 6 → A.1 = b)
    (S : Fin 7 → Finset (Fin 13))
    (hS : ∀ A, A.1 ⊆ S (c A))
    (hsz : ∀ t : Fin 6, (S ⟨t.val, by omega⟩).card ≤ if t.val < 4 then 6 else 3)
    (s : Fin 13)
    {r : ℕ} (vs : Fin r → Fin 13) (hinj : Function.Injective vs)
    (hneed : ∀ v, 0 < needed L b s v → ∃ i, vs i = v)
    (w : Nat)
    (hchk : checkManySchedule (List.ofFn fun i =>
      (available L b (vs i),
       maskOf (fun t : Fin 6 => S ⟨t.val, by omega⟩) (vs i),
       needed L b s (vs i))) w = true) :
    False := by
  let mask := fun i : Fin r => maskOf (fun t : Fin 6 => S ⟨t.val, by omega⟩) (vs i)
  let code := w % 46656
  let xs := decode r (w / 46656)
  have hmask (i : Fin r) (t : Fin 6) :
      bitOn (mask i) t.val = true ↔ vs i ∈ S t.castSucc := by
    dsimp [mask]
    rw [bitOn_maskOf (by decide)]
    exact ⟨of_decide_eq_true, decide_eq_true⟩
  by_cases hcode : code = 44790
  · let sz (t : Fin 6) := colorSize t.val
    have hc' : checkFastAll 6 (sz 0) (sz 1) (sz 2) (sz 3) (sz 4) (sz 5)
        (List.ofFn fun i => (available L b (vs i), mask i, needed L b s (vs i))) xs = true := by
      change checkFastAll 6 6 6 6 6 3 3 _ _ = true
      simpa only [checkManySchedule, ← show code = w % 46656 from rfl,
        if_pos hcode, List.length_ofFn, xs, mask] using hchk
    exact close_of_checked_schedule_all L hsize hlin hcov b hb hb4 hb3 hMcore c hc hc6
      (Equiv.refl _) S hS Fin.castSucc (fun _ => rfl) sz hsz s vs hinj hneed mask hmask xs hc'
  · have hc' : (orderValid code && checkOrdered code
        (List.ofFn fun i => (available L b (vs i), mask i, needed L b s (vs i))) xs) = true := by
      simpa only [checkManySchedule, ← show code = w % 46656 from rfl,
        if_neg hcode, List.length_ofFn, xs, mask] using hchk
    rw [Bool.and_eq_true_eq_eq_true_and_eq_true] at hc'
    obtain ⟨hvalid, hcheck⟩ := hc'
    let P := Equiv.ofBijective (orderAt code) (Finite.injective_iff_bijective.mp (orderAt_injective code hvalid))
    let sz (t : Fin 6) := colorSize (P t).val
    let mask' (i : Fin r) := permutedMask code (mask i)
    have hm (i : Fin r) (t : Fin 6) : bitOn (mask' i) t.val = true ↔ vs i ∈ S (P t).castSucc := by
      rw [show mask' i = permutedMask code (mask i) from rfl, bitOn_permutedMask]
      exact hmask i (P t)
    have hcheck' : checkFastAll 6 (sz 0) (sz 1) (sz 2) (sz 3) (sz 4) (sz 5)
        (List.ofFn fun i => (available L b (vs i), mask' i, needed L b s (vs i))) xs = true := by
      have h0 : (0 : Fin 6).val = 0 := rfl
      have h1 : (1 : Fin 6).val = 1 := rfl
      have h2 : (2 : Fin 6).val = 2 := rfl
      have h3 : (3 : Fin 6).val = 3 := rfl
      have h4 : (4 : Fin 6).val = 4 := rfl
      have h5 : (5 : Fin 6).val = 5 := rfl
      simpa only [checkOrdered, reorderedRows, List.map_ofFn, Function.comp_def, sz,
        P, Equiv.ofBijective_apply, orderAt, mask', h0, h1, h2, h3, h4, h5] using hcheck
    exact close_of_checked_schedule_all L hsize hlin hcov b hb hb4 hb3 hMcore c hc hc6
      P S hS (fun t => (P t).castSucc) (fun _ => rfl) sz (fun t => hsz (P t))
      s vs hinj hneed mask' hm xs hcheck'

end E19H3Case5ManyWitness
end
section
/- Close the Case 5 branch from a checked schedule for each outside degree-two profile. -/

open Finset
open scoped Classical
open E19H3Bal6Engine E19H3Proof E19H3SmallCases E19H3Case2AClose
open E19H3Case5Incidence E19H3Case5Buckets E19H3Case5FarTwo
open E19H3Case5ManyProfiles E19H3Case5ManyWitness E19H3Case5ScheduleBridge

namespace E19H3Case5ManyClose

set_option maxHeartbeats 1200000 in
theorem close_given_tables : ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  let d := fun v => (L3.filter fun b => v ∈ b).card
  let ones := fun (s : Finset (Fin 13)) => (s.filter fun v => d v = 1).card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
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
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  L3.card = 11 →
  12 ≤ (L3.biUnion id).card →
  ∀ b₁ ∈ L, b₁.card = 4 → (∀ b ∈ L, b ≠ b₁ → b.card ≤ 3) →
  (∀ v : Fin 13, d v ≤ 4) →
  ∀ (c3 : ↑(L3.erase b₁) → Fin 6),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    (∀ c : Fin 6, (Finset.univ.filter fun A : ↑(L3.erase b₁) => c3 A = c).card =
      if c.val < 4 then 2 else 1) →
  ∀ (t₄ t₅ : ↑(L3.erase b₁)), c3 t₄ = 4 → c3 t₅ = 5 →
  2 ≤ (b₁.filter fun v => d v ≤ 2).card →
  ones t₄.1 ≤ 1 →
  ones t₅.1 ≤ 1 →
  (∀ i : Fin 6, i.val < 4 →
    (b₁ ∩ ((Finset.univ.filter fun A : ↑(L3.erase b₁) => c3 A = i).biUnion (·.1))).card ≤ 2) →
  (∀ p ∈ profilesMany (b₁.filter fun v => d v = 1).card (b₁.filter fun v => d v = 2).card
      ((univ \ b₁).filter fun v => d v = 2).card,
    ∃ w, checkManySchedule p w = true) → False := by
  intro L L3 d ones hsize hlin hcov hMcore hL3 hW b hb hb4 hb3 hd4
    c hc hsz t u ht hu hlow hdt hdu hmeet lookup
  let T := L3.erase b
  have hbL3 : b ∈ L3 := mem_filter.mpr ⟨hb, by omega⟩
  have htriple : ∀ A ∈ T, A.card = 3 := by
    intro A hA
    obtain ⟨hne, hmem⟩ := mem_erase.mp hA
    exact le_antisymm (hb3 A (mem_filter.mp hmem).1 hne) (mem_filter.mp hmem).2
  let R (i : Fin 4) := (univ.filter fun A : ↑T => c A = ⟨i.val, by omega⟩).biUnion (·.1)
  let V := (univ \ b).filter fun v => d v = 1
  obtain ⟨σ, hσ⟩ := exists_monotone_perm 4 (fun i => (V.filter fun v => v ∈ R i).card)
  let c7 (A : ↑L3) : Fin 7 :=
    if hA : A.1 = b then 6
    else
      let i := c ⟨A.1, mem_erase.mpr ⟨hA, A.2⟩⟩
      if hi : i.val < 4 then ⟨(σ.symm ⟨i.val, hi⟩).val, by omega⟩
      else ⟨i.val, by omega⟩
  let S7 (i : Fin 7) := (univ.filter fun A : ↑L3 => c7 A = i).biUnion (·.1)
  let S (i : Fin 6) := S7 ⟨i.val, by omega⟩
  obtain ⟨hc7, hc6, hct, hcu, _, hbig, hS4, hS5, hcap, _⟩ :=
    build_c7_perm L L3 T rfl hlin b hbL3 rfl htriple c hc hsz t u ht hu σ
  change (∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c7 A ≠ c7 B) at hc7
  change (∀ A : ↑L3, c7 A = 6 ↔ A.1 = b) at hc6
  change (∀ i : Fin 4, S ⟨i.val, by omega⟩ = R (σ i)) at hbig
  change S 4 = t.1 at hS4
  change S 5 = u.1 at hS5
  have h6 : S7 6 = b := by
    ext v
    constructor
    · intro hv
      obtain ⟨A, hA, hvA⟩ := mem_biUnion.mp hv
      rwa [(hc6 A).mp (mem_filter.mp hA).2] at hvA
    · intro hv
      let B : ↑L3 := ⟨b, hbL3⟩
      exact mem_biUnion.mpr ⟨B, mem_filter.mpr ⟨mem_univ B, (hc6 B).mpr rfl⟩, hv⟩
  have hd (v : Fin 13) : (univ.filter fun i : Fin 6 => v ∈ S i).card +
      (if v ∈ b then 1 else 0) = d v :=
    regular_color_count L3 c7 hc7 b v h6
  have hn (i : Fin 6) : (bucketSet b d S (.nearTwo i)).card ≤ if i.val < 4 then 2 else 1 := by
    have hsub : bucketSet b d S (.nearTwo i) ⊆ b ∩ S i := by
      intro v hv
      exact mem_inter.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.2⟩
    apply (card_le_card hsub).trans
    by_cases hi : i.val < 4
    · rw [if_pos hi, show S i = R (σ ⟨i.val, hi⟩) from hbig ⟨i.val, hi⟩]
      exact hmeet ⟨(σ ⟨i.val, hi⟩).val, by omega⟩ (σ ⟨i.val, hi⟩).isLt
    · rw [if_neg hi]
      have h45 : i = 4 ∨ i = 5 := by
        have hb := i.isLt
        rcases show i.val = 4 ∨ i.val = 5 by omega with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      rcases h45 with rfl | rfl
      · rw [hS4]
        exact hlin b hb t.1 (mem_filter.mp (mem_erase.mp t.2).2).1 (mem_erase.mp t.2).1.symm
      · rw [hS5]
        exact hlin b hb u.1 (mem_filter.mp (mem_erase.mp u.2).2).1 (mem_erase.mp u.2).1.symm
  have hf (i : Fin 6) (hi : 4 ≤ i.val) : (bucketSet b d S (.farOne i)).card ≤ 1 := by
    have hle : (bucketSet b d S (.farOne i)).card ≤ ((S i).filter fun v => d v = 1).card :=
      card_le_card fun v hv => mem_filter.mpr ⟨(mem_filter.mp hv).2.2, (mem_filter.mp hv).2.1⟩
    refine hle.trans ?_
    have h45 : i = 4 ∨ i = 5 := by
      have hb := i.isLt
      rcases show i.val = 4 ∨ i.val = 5 by omega with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases h45 with rfl | rfl
    · rw [hS4]
      exact hdt
    · rw [hS5]
      exact hdu
  have hmono (i j : Fin 6) (hi : i.val < 4) (hj : j.val < 4) (hij : i ≤ j) :
      (bucketSet b d S (.farOne i)).card ≤ (bucketSet b d S (.farOne j)).card := by
    change ((univ \ b).filter fun v => d v = 1 ∧ v ∈ S i).card ≤
      ((univ \ b).filter fun v => d v = 1 ∧ v ∈ S j).card
    rw [← filter_filter, ← filter_filter, hbig ⟨i.val, hi⟩, hbig ⟨j.val, hj⟩]
    exact hσ ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
  obtain ⟨heq, _, hz, _⟩ := low_degree_budget L hL3 b hb hb4 hb3 hd4 hW
  have hlo : 2 ≤ (b.filter fun v => d v = 1).card + (b.filter fun v => d v = 2).card :=
    hlow.trans heq.ge
  have hbudget := exact_deficit_budget L hL3 b hb hb4 hb3 hd4
  let n := fun j => (b.filter fun v => d v = j).card
  let q := fun j => ((univ \ b).filter fun v => d v = j).card
  change 3 * n 1 + 2 * n 2 + 4 * q 0 + 3 * q 1 + 2 * q 2 + (n 3 + q 3) = 18 at hbudget
  have hbud : 2 * q 2 + 4 * q 0 + 3 * q 1 ≤ 18 - 3 * n 1 - 2 * n 2 := by omega
  obtain ⟨s, r, vs, hinj, hneed, hprof⟩ :=
    E19H3Case5ManyRealize.realize L b S d rfl hd hcap hlo hz hbud hn hf hmono
  obtain ⟨w, hw⟩ := lookup _ hprof
  apply close_of_many_profile_witness L hsize hlin hcov b hb hb4 hb3 hMcore c7 hc7
    (fun A => (hc6 A).mp) S7 (fun A v hv => mem_biUnion.mpr
      ⟨A, mem_filter.mpr ⟨mem_univ _, rfl⟩, hv⟩) hcap s vs hinj hneed w
  exact hw

end E19H3Case5ManyClose
end
section
/- Check each color by sorting its margins once and comparing them with their ranks. -/

open E19H3SmallTables E19H3Case5Schedules E19H3Case5WideSchedule

namespace E19H3Case5ManyWitness

def assignedMargins (t size : ℕ) : List Vertex → List ℕ → List ℕ
  | (a, _, need) :: rows, x :: xs =>
    let tail := assignedMargins t size rows xs
    if bOn x t then (a - size - (need - 1 - futM 6 t x)) :: tail else tail
  | _, _ => []

private theorem count_assignedMargins (t size bound : ℕ) (rows : List Vertex) (xs : List ℕ) :
    (assignedMargins t size rows xs).countP (fun m => Nat.ble m bound) =
      cntLe 6 t size bound rows xs := by
  induction rows generalizing xs with
  | nil => cases xs <;> rfl
  | cons row rows ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      obtain ⟨a, mask, need⟩ := row
      cases h : bOn x t <;> simp [assignedMargins, cntLe, h, ih, List.countP_cons, Nat.add_comm]

def checkRanks (rank : ℕ) : List ℕ → Bool
  | [] => true
  | n :: tail => Nat.ble rank n && checkRanks (rank + 1) tail

private theorem count_eq_zero_of_gt (bound : ℕ) (xs : List ℕ)
    (h : ∀ n ∈ xs, bound < n) :
    xs.countP (fun n => Nat.ble n bound) = 0 := by
  induction xs with
  | nil => rfl
  | cons n xs ih =>
    have hn := h n (by simp)
    have ht := ih (fun m hm => h m (List.mem_cons_of_mem _ hm))
    simp [Nat.ble_eq, not_le.mpr hn, ht]

private theorem count_of_rank (bound rank : ℕ) (xs : List ℕ)
    (hsorted : xs.Pairwise (· ≤ ·)) (hcheck : checkRanks rank xs = true) :
    xs.countP (fun n => Nat.ble n bound) ≤ bound + 1 - rank := by
  induction xs generalizing rank with
  | nil => simp
  | cons n xs ih =>
    obtain ⟨hne, hsorted'⟩ := List.pairwise_cons.mp hsorted
    simp only [checkRanks, Bool.and_eq_true, Nat.ble_eq] at hcheck
    obtain ⟨hrank, htail⟩ := hcheck
    by_cases hn : n ≤ bound
    · have hrest := ih (rank + 1) hsorted' htail
      simp only [List.countP_cons, Nat.ble_eq, if_pos hn]
      omega
    · exact (count_eq_zero_of_gt bound (n :: xs) (by
        intro m hm
        rcases List.mem_cons.mp hm with rfl | hm
        · omega
        · exact (Nat.lt_of_not_ge hn).trans_le (hne _ hm))).symm ▸ Nat.zero_le _

def insertMargin (n : ℕ) : List ℕ → List ℕ
  | [] => [n]
  | m :: xs =>
    if Nat.ble n m then n :: m :: xs else m :: insertMargin n xs

def sortMargins : List ℕ → List ℕ
  | [] => []
  | n :: xs => insertMargin n (sortMargins xs)

private theorem insertMargin_perm (n : ℕ) (xs : List ℕ) :
    (insertMargin n xs).Perm (n :: xs) := by
  induction xs with
  | nil => rfl
  | cons m xs ih =>
    unfold insertMargin
    split
    · rfl
    · exact (List.Perm.cons m ih).trans (List.Perm.swap n m xs)

private theorem insertMargin_pairwise (n : ℕ) (xs : List ℕ) (h : xs.Pairwise (· ≤ ·)) :
    (insertMargin n xs).Pairwise (· ≤ ·) := by
  induction xs with
  | nil => simp [insertMargin]
  | cons m xs ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp h
    unfold insertMargin
    split_ifs with hnm
    · refine List.pairwise_cons.mpr ⟨?_, h⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.ble_eq.mp hnm
      · exact (Nat.ble_eq.mp hnm).trans (hhead x hx)
    · refine List.pairwise_cons.mpr ⟨?_, ih htail⟩
      intro x hx
      rcases List.mem_cons.mp ((insertMargin_perm n xs).mem_iff.mp hx) with he | hx
      · rw [he]
        have hmn : ¬ n ≤ m := fun hn => hnm (Nat.ble_eq.mpr hn)
        exact (Nat.lt_of_not_ge hmn).le
      · exact hhead x hx

private theorem sortMargins_perm (xs : List ℕ) : (sortMargins xs).Perm xs := by
  induction xs with
  | nil => rfl
  | cons n xs ih => exact (insertMargin_perm n (sortMargins xs)).trans (List.Perm.cons n ih)

private theorem sortMargins_pairwise (xs : List ℕ) : (sortMargins xs).Pairwise (· ≤ ·) := by
  induction xs with
  | nil => simp [sortMargins]
  | cons n xs ih => exact insertMargin_pairwise n (sortMargins xs) ih

def checkColorRanks (t size : ℕ) (rows : List Vertex) (xs : List ℕ) : Bool :=
  checkRanks 1 (sortMargins (assignedMargins t size rows xs))

theorem checkColAll_of_rank (t size : ℕ) (rows : List Vertex) (xs : List ℕ)
    (h : checkColorRanks t size rows xs = true) : checkColAll 6 t size rows xs = true := by
  apply List.all_eq_true.mpr
  intro bound _
  apply Nat.ble_eq.mpr
  let margins := assignedMargins t size rows xs
  let ordered := sortMargins margins
  have hsort : ordered.Pairwise (· ≤ ·) := sortMargins_pairwise margins
  have hcount := count_of_rank bound 1 ordered hsort h
  have hperm := sortMargins_perm margins
  have hcounts := hperm.countP_eq (fun n => Nat.ble n bound)
  change ordered.countP (fun n => Nat.ble n bound) = margins.countP (fun n => Nat.ble n bound) at hcounts
  rw [hcounts, count_assignedMargins] at hcount
  omega

def checkFastRanks (a b c d e f : ℕ) (p : List Vertex) (xs : List ℕ) : Bool :=
  checkVerts 6 a b c d e f p xs &&
    checkColorRanks 0 a p xs && checkColorRanks 1 b p xs && checkColorRanks 2 c p xs &&
    checkColorRanks 3 d p xs && checkColorRanks 4 e p xs && checkColorRanks 5 f p xs

theorem checkFastAll_of_ranks (a b c d e f : ℕ) (p : List Vertex) (xs : List ℕ)
    (h : checkFastRanks a b c d e f p xs = true) :
    checkFastAll 6 a b c d e f p xs = true := by
  unfold checkFastRanks at h
  unfold checkFastAll
  simp only [Bool.and_eq_true, Bool.or_eq_true,
    show Nat.ble 6 4 = false by rfl, show Nat.ble 6 5 = false by rfl,
    Bool.false_eq_true, false_or] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨hv, ha⟩, hb⟩, hc⟩, hd⟩, he⟩, hf⟩ := h
  exact ⟨⟨⟨⟨⟨⟨hv, checkColAll_of_rank _ _ _ _ ha⟩, checkColAll_of_rank _ _ _ _ hb⟩,
    checkColAll_of_rank _ _ _ _ hc⟩, checkColAll_of_rank _ _ _ _ hd⟩,
    checkColAll_of_rank _ _ _ _ he⟩, checkColAll_of_rank _ _ _ _ hf⟩

def checkOrderedRanks (code : Nat) (p : List Vertex) (xs : List Nat) : Bool :=
  checkFastRanks
    (colorSize (orderDigit code 0)) (colorSize (orderDigit code 1))
    (colorSize (orderDigit code 2)) (colorSize (orderDigit code 3))
    (colorSize (orderDigit code 4)) (colorSize (orderDigit code 5))
    (reorderedRows code p) xs

def checkManyScheduleRanks (p : List Vertex) (w : Nat) : Bool :=
  let code := w % 46656
  let xs := decode p.length (w / 46656)
  if code = 44790 then checkFastRanks 6 6 6 6 3 3 p xs
  else orderValid code && checkOrderedRanks code p xs

theorem checkManySchedule_of_ranks (p : List Vertex) (w : Nat)
    (h : checkManyScheduleRanks p w = true) : checkManySchedule p w = true := by
  unfold checkManyScheduleRanks at h
  unfold checkManySchedule
  dsimp only at h ⊢
  by_cases hcode : w % 46656 = 44790
  · simp only [if_pos hcode] at h ⊢
    exact checkFastAll_of_ranks 6 6 6 6 3 3 _ _ h
  · simp only [if_neg hcode, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, checkFastAll_of_ranks _ _ _ _ _ _ _ _ h.2⟩

end E19H3Case5ManyWitness
end
section
open E19H3SmallTables E19H3Case5ManyProfiles E19H3Case5ManyWitness

namespace E19H3Case5ThreeNear12

def witnesses_0 : List Nat :=
[1011554262401334, 911361271292214, 861264683218806, 310570200547638, 260106784339830, 159938248439670, 310570200547638, 260106784339830, 159938248439670, 159938248439670, 310570200547638, 260106784339830,
 159938248439670, 159938248439670, 159938248439670, 909820216893750, 859698492433782, 309004690940214, 258541274732406, 158372738832246, 309004690940214, 258541274732406, 158372738832246, 158372738832246,
 309004690940214, 258541274732406, 158372738832246, 158372738832246, 158372738832246, 858915836260854, 307855015483254, 257757936635382, 157589400735222, 307855015483254, 257757936635382, 157589400735222,
 157589400735222, 307855015483254, 257757936635382, 157589400735222, 157589400735222, 157589400735222, 906738108096822, 856568154396534, 155290630035318, 506259653943606, 455796237735798, 155290630035318,
 155290630035318, 506259653943606, 455796237735798, 155290630035318, 155290630035318, 155290630035318, 855784817046006, 154507291938294, 505109978486646, 455012899638774, 154507291938294, 154507291938294,
 505109978486646, 455012899638774, 154507291938294, 154507291938294, 154507291938294, 854243762647542, 303231852287862, 253134773439990, 453471845240310, 253134773439990, 303231852287862, 253134773439990,
 453471845240310, 253134773439990, 253134773439990, 506259653943606, 455796237735798, 155290630035318, 155290630035318, 506259653943606, 455796237735798, 155290630035318, 155290630035318, 155290630035318,
 455012899638774, 154507291938294, 154507291938294, 505109978486646, 455012899638774, 154507291938294, 154507291938294, 154507291938294, 453471845240310, 253134773439990, 303231852287862, 253134773439990,
 453471845240310, 253134773439990, 253134773439990, 253134773439990, 303231852287862, 253134773439990, 453471845240310, 253134773439990, 253134773439990, 506259653943606, 455796237735798, 155290630035318,
 155290630035318, 155290630035318, 455012899638774, 154507291938294, 154507291938294, 154507291938294, 453471845240310, 253134773439990, 253134773439990, 253134773439990, 253134773439990, 253134773439990,
 1011540884866422, 911348951168886, 861252643731318, 310191052289910, 260094744852342, 159901664257014, 310191052289910, 260094744852342, 159901664257014, 159901664257014, 310191052289910, 260094744852342,
 159901664257014, 159901664257014, 159901664257014, 909782760383862, 859686363460086, 308625542682486, 258528463834614, 158335472725494, 308625542682486, 258528463834614, 158335472725494, 158335472725494,
 308625542682486, 258528463834614, 158335472725494, 158335472725494, 158335472725494, 858940380956022, 307842204585462, 258124854255990, 157589400735222, 307842204585462, 258124854255990, 157589400735222,
 157589400735222, 307842204585462, 258124854255990, 157589400735222, 157589400735222, 157589400735222, 906652422346614, 856555344245238, 155205135434742, 505880505685878, 455783426838006, 155205135434742,
 155205135434742, 505880505685878, 455783426838006, 155205135434742, 155205135434742, 155205135434742, 855858272159094, 154507291938294, 505097167588854, 455379817259382, 154507291938294, 154507291938294,
 505097167588854, 455379817259382, 154507291938294, 154507291938294, 154507291938294, 854243762647542, 303146357687286, 253134773439990, 453471845240310, 253134773439990, 303146357687286, 253134773439990,
 453471845240310, 253134773439990, 253134773439990, 505880505685878, 455783426838006, 155205135434742, 155205135434742, 505880505685878, 455783426838006, 155205135434742, 155205135434742, 155205135434742,
 455379817259382, 154507291938294, 154507291938294, 505097167588854, 455379817259382, 154507291938294, 154507291938294, 154507291938294, 453471845240310, 253134773439990, 303146357687286, 253134773439990,
 453471845240310, 253134773439990, 253134773439990, 253134773439990, 303146357687286, 253134773439990, 453471845240310, 253134773439990, 253134773439990, 505880505685878, 455783426838006, 155205135434742,
 155205135434742, 155205135434742, 455379817259382, 154507291938294, 154507291938294, 154507291938294, 453471845240310, 253134773439990, 253134773439990, 253134773439990, 253134773439990, 253134773439990,
 1011540884866422, 911348951168886, 861252643731318, 310191052289910, 260094744852342, 159901664257014, 310191052289910, 260094744852342, 159901664257014, 159901664257014, 310191052289910, 260094744852342,
 159901664257014, 159901664257014, 159901664257014, 909782760383862]

def witnesses_1 : List Nat :=
[859686363460086, 308625542682486, 258528463834614, 158335472725494, 308625542682486, 258528463834614, 158335472725494, 158335472725494, 308625542682486, 258528463834614, 158335472725494, 158335472725494,
 158335472725494, 858915836260854, 307842204585462, 257757936635382, 157931773660662, 307842204585462, 257757936635382, 157931773660662, 157931773660662, 307842204585462, 257757936635382, 157931773660662,
 157931773660662, 157931773660662, 906652422346614, 856555344245238, 155205135434742, 505880505685878, 455783426838006, 155205135434742, 155205135434742, 505880505685878, 455783426838006, 155205135434742,
 155205135434742, 155205135434742, 855784817046006, 154507291938294, 505097167588854, 455012899638774, 154507291938294, 154507291938294, 505097167588854, 455012899638774, 154507291938294, 154507291938294,
 154507291938294, 854292673065462, 303146357687286, 253134773439990, 453814218165750, 253134773439990, 303146357687286, 253134773439990, 453814218165750, 253134773439990, 253134773439990, 505880505685878,
 455783426838006, 155205135434742, 155205135434742, 505880505685878, 455783426838006, 155205135434742, 155205135434742, 155205135434742, 455012899638774, 154507291938294, 154507291938294, 505097167588854,
 455012899638774, 154507291938294, 154507291938294, 154507291938294, 453814218165750, 253134773439990, 303146357687286, 253134773439990, 453814218165750, 253134773439990, 253134773439990, 253134773439990,
 303146357687286, 253134773439990, 453814218165750, 253134773439990, 253134773439990, 505880505685878, 455783426838006, 155205135434742, 155205135434742, 155205135434742, 455012899638774, 154507291938294,
 154507291938294, 154507291938294, 453814218165750, 253134773439990, 253134773439990, 253134773439990, 253134773439990, 253134773439990, 1011540884866422, 911348951168886, 861252643731318, 310191052289910,
 260094744852342, 159901664257014, 310191052289910, 260094744852342, 159901664257014, 159901664257014, 310191052289910, 260094744852342, 159901664257014, 159901664257014, 159901664257014, 909782760383862,
 859686363460086, 308625542682486, 258528463834614, 158335472725494, 308625542682486, 258528463834614, 158335472725494, 158335472725494, 308625542682486, 258528463834614, 158335472725494, 158335472725494,
 158335472725494, 858915836260854, 307842204585462, 257757936635382, 157589400735222, 307842204585462, 257757936635382, 157589400735222, 157589400735222, 307842204585462, 257757936635382, 157589400735222,
 157589400735222, 157589400735222, 906652422346614, 856555344245238, 155205135434742, 505880505685878, 455783426838006, 155205135434742, 155205135434742, 505880505685878, 455783426838006, 155205135434742,
 155205135434742, 155205135434742, 855784817046006, 154800754445814, 505097167588854, 455012899638774, 154800754445814, 154800754445814, 505097167588854, 455012899638774, 154800754445814, 154800754445814,
 154800754445814, 854243762647542, 303146357687286, 253428235947510, 453471845240310, 253428235947510, 303146357687286, 253428235947510, 453471845240310, 253428235947510, 253428235947510, 505880505685878,
 455783426838006, 155205135434742, 155205135434742, 505880505685878, 455783426838006, 155205135434742, 155205135434742, 155205135434742, 455012899638774, 154800754445814, 154800754445814, 505097167588854,
 455012899638774, 154800754445814, 154800754445814, 154800754445814, 453471845240310, 253428235947510, 303146357687286, 253428235947510, 453471845240310, 253428235947510, 253428235947510, 253428235947510,
 303146357687286, 253428235947510, 453471845240310, 253428235947510, 253428235947510, 505880505685878, 455783426838006, 155205135434742, 155205135434742, 155205135434742, 455012899638774, 154800754445814,
 154800754445814, 154800754445814, 453471845240310, 253428235947510, 253428235947510, 253428235947510, 253428235947510, 253428235947510, 77567796680418289, 55124566671975409, 55124578711462902, 55124566671975409,
 55124578711462902, 10238287247401974, 106423185488045041, 106423197527532534, 10238287247401974, 10238287247401974, 55124566671975409, 55124578711462902, 10238287247401974, 10238287247401974, 10238287247401974, 54974313868125169,
 55024385720353782, 16500349756072945, 16550446063510518, 10138094256292854, 16500349756072945, 16550446063510518, 10138094256292854, 10138094256292854, 16500349756072945, 16550446063510518, 10138094256292854, 10138094256292854,
 10138094256292854, 54974094064057590, 19706525471564790, 16499983220751606]

def witnesses_2 : List Nat :=
[10087655868742902, 19706525471564790, 16499983220751606, 10087655868742902, 10087655868742902, 19706525471564790, 16499983220751606, 10087655868742902, 10087655868742902, 10087655868742902, 54773976796324849, 54823999738135542,
 9937708274074614, 29124667388290033, 29174763695727606, 9937708274074614, 9937708274074614, 29124667388290033, 29174763695727606, 9937708274074614, 9937708274074614, 9937708274074614, 54773708081839350, 9887318796942582,
 32330843103781878, 29124300852968694, 9887318796942582, 9887318796942582, 32330843103781878, 29124300852968694, 9887318796942582, 9887318796942582, 9887318796942582, 54673539545939190, 19405946498237430, 16199477613051126,
 29024132317068534, 16199477613051126, 19405946498237430, 16199477613051126, 29024132317068534, 16199477613051126, 16199477613051126, 29124667388290033, 29174763695727606, 9937708274074614, 9937708274074614, 29124667388290033,
 29174763695727606, 9937708274074614, 9937708274074614, 9937708274074614, 29124300852968694, 9887318796942582, 9887318796942582, 32330843103781878, 29124300852968694, 9887318796942582, 9887318796942582, 9887318796942582,
 29024132317068534, 16199477613051126, 19405946498237430, 16199477613051126, 29024132317068534, 16199477613051126, 16199477613051126, 16199477613051126, 19405946498237430, 16199477613051126, 29024132317068534, 16199477613051126,
 16199477613051126, 29124667388290033, 29174763695727606, 9937708274074614, 9937708274074614, 9937708274074614, 29124300852968694, 9887318796942582, 9887318796942582, 9887318796942582, 29024132317068534, 16199477613051126,
 16199477613051126, 16199477613051126, 16199477613051126, 16199477613051126, 77567796680418294, 58330742387467254, 55124566671975414, 58330742387467254, 55124566671975414, 10237908672593142, 109629361203536886, 106423185488045046,
 10237908672593142, 10237908672593142, 58330742387467254, 55124566671975414, 10237908672593142, 10237908672593142, 10237908672593142, 58230549396358134, 55024178332007670, 58230549396358134, 16550067488701686, 10137715681484022,
 109529168212427766, 16550067488701686, 10137715681484022, 10137715681484022, 58230549396358134, 16550067488701686, 10137715681484022, 10137715681484022, 10137715681484022, 54974313868125174, 19706146896755958, 16500349756072950,
 10087655868742902, 19706146896755958, 16500349756072950, 10087655868742902, 10087655868742902, 19706146896755958, 16500349756072950, 10087655868742902, 10087655868742902, 10087655868742902, 58030163414139894, 54823792349789430,
 9937329699265782, 109328782230209526, 29174385120918774, 9937329699265782, 9937329699265782, 58030163414139894, 29174385120918774, 9937329699265782, 9937329699265782, 9937329699265782, 54773976796324854, 9887318796942582,
 32330464528973046, 29124667388290038, 9887318796942582, 9887318796942582, 32330464528973046, 29124667388290038, 9887318796942582, 9887318796942582, 9887318796942582, 54673539545939190, 19405567923428598, 16199477613051126,
 29024132317068534, 16199477613051126, 19405567923428598, 16199477613051126, 29024132317068534, 16199477613051126, 16199477613051126, 109328782230209526, 29174385120918774, 9937329699265782, 9937329699265782, 58030163414139894,
 29174385120918774, 9937329699265782, 9937329699265782, 9937329699265782, 29124667388290038, 9887318796942582, 9887318796942582, 32330464528973046, 29124667388290038, 9887318796942582, 9887318796942582, 9887318796942582,
 29024132317068534, 16199477613051126, 19405567923428598, 16199477613051126, 29024132317068534, 16199477613051126, 16199477613051126, 16199477613051126, 19405567923428598, 16199477613051126, 29024132317068534, 16199477613051126,
 16199477613051126, 58030163414139894, 29174385120918774, 9937329699265782, 9937329699265782, 9937329699265782, 29124667388290038, 9887318796942582, 9887318796942582, 9887318796942582, 29024132317068534, 16199477613051126,
 16199477613051126, 16199477613051126, 16199477613051126, 16199477613051126, 77567796680418294, 58330742387467254, 55124566671975414, 58330742387467254, 55124566671975414, 10237908672593142, 109629361203536886, 106423185488045046,
 10237908672593142, 10237908672593142, 58330742387467254, 55124566671975414, 10237908672593142, 10237908672593142, 10237908672593142, 58230549396358134, 55024178332007670, 58230549396358134, 16550067488701686, 10137715681484022,
 109529168212427766, 16550067488701686, 10137715681484022, 10137715681484022, 58230549396358134, 16550067488701686, 10137715681484022, 10137715681484022, 10137715681484022, 54974094064057590, 19706146896755958, 16499983220751606,
 10087998241668342, 19706146896755958, 16499983220751606, 10087998241668342, 10087998241668342, 19706146896755958, 16499983220751606, 10087998241668342, 10087998241668342, 10087998241668342, 58030163414139894, 54823792349789430,
 9937329699265782, 109328782230209526, 29174385120918774, 9937329699265782]

def witnesses_3 : List Nat :=
[9937329699265782, 58030163414139894, 29174385120918774, 9937329699265782, 9937329699265782, 9937329699265782, 54773708081839350, 9887318796942582, 32330464528973046, 29124300852968694, 9887318796942582, 9887318796942582,
 32330464528973046, 29124300852968694, 9887318796942582, 9887318796942582, 9887318796942582, 54673588456357110, 19405567923428598, 16199477613051126, 29024474689993974, 16199477613051126, 19405567923428598, 16199477613051126,
 29024474689993974, 16199477613051126, 16199477613051126, 109328782230209526, 29174385120918774, 9937329699265782, 9937329699265782, 58030163414139894, 29174385120918774, 9937329699265782, 9937329699265782, 9937329699265782,
 29124300852968694, 9887318796942582, 9887318796942582, 32330464528973046, 29124300852968694, 9887318796942582, 9887318796942582, 9887318796942582, 29024474689993974, 16199477613051126, 19405567923428598, 16199477613051126,
 29024474689993974, 16199477613051126, 16199477613051126, 16199477613051126, 19405567923428598, 16199477613051126, 29024474689993974, 16199477613051126, 16199477613051126, 58030163414139894, 29174385120918774, 9937329699265782,
 9937329699265782, 9937329699265782, 29124300852968694, 9887318796942582, 9887318796942582, 9887318796942582, 29024474689993974, 16199477613051126, 16199477613051126, 16199477613051126, 16199477613051126, 16199477613051126,
 77567796680418294, 58330742387467254, 55124566671975414, 58330742387467254, 55124566671975414, 10237908672593142, 109629361203536886, 106423185488045046, 10237908672593142, 10237908672593142, 58330742387467254, 55124566671975414,
 10237908672593142, 10237908672593142, 10237908672593142, 58230549396358134, 55024178332007670, 58230549396358134, 16550067488701686, 10137715681484022, 109529168212427766, 16550067488701686, 10137715681484022, 10137715681484022,
 58230549396358134, 16550067488701686, 10137715681484022, 10137715681484022, 10137715681484022, 54974094064057590, 19706146896755958, 16499983220751606, 10087655868742902, 19706146896755958, 16499983220751606, 10087655868742902,
 10087655868742902, 19706146896755958, 16499983220751606, 10087655868742902, 10087655868742902, 10087655868742902, 58030163414139894, 54823792349789430, 9937329699265782, 109328782230209526, 29174385120918774, 9937329699265782,
 9937329699265782, 58030163414139894, 29174385120918774, 9937329699265782, 9937329699265782, 9937329699265782, 54773708081839350, 9887612259450102, 32330464528973046, 29124300852968694, 9887612259450102, 9887612259450102,
 32330464528973046, 29124300852968694, 9887612259450102, 9887612259450102, 9887612259450102, 54673539545939190, 19405567923428598, 16199771075558646, 29024132317068534, 16199771075558646, 19405567923428598, 16199771075558646,
 29024132317068534, 16199771075558646, 16199771075558646, 109328782230209526, 29174385120918774, 9937329699265782, 9937329699265782, 58030163414139894, 29174385120918774, 9937329699265782, 9937329699265782, 9937329699265782,
 29124300852968694, 9887612259450102, 9887612259450102, 32330464528973046, 29124300852968694, 9887612259450102, 9887612259450102, 9887612259450102, 29024132317068534, 16199771075558646, 19405567923428598, 16199771075558646,
 29024132317068534, 16199771075558646, 16199771075558646, 16199771075558646, 19405567923428598, 16199771075558646, 29024132317068534, 16199771075558646, 16199771075558646, 58030163414139894, 29174385120918774, 9937329699265782,
 9937329699265782, 9937329699265782, 29124300852968694, 9887612259450102, 9887612259450102, 9887612259450102, 29024132317068534, 16199771075558646, 16199771075558646, 16199771075558646, 16199771075558646, 16199771075558646,
 77962306606425073, 55519076597982193, 55519088637469686, 55519076597982193, 55519088637469686, 10632797173408758, 106817695414051825, 106817707453539318, 10632797173408758, 10632797173408758, 55519076597982193, 55519088637469686,
 10632797173408758, 10632797173408758, 10632797173408758, 55368823794131953, 55418895646360566, 16894859682079729, 16944955989517302, 10532604182299638, 16894859682079729, 16944955989517302, 10532604182299638, 10532604182299638,
 16894859682079729, 16944955989517302, 10532604182299638, 10532604182299638, 10532604182299638, 55368603990064374, 20101035397571574, 16894493146758390, 10482165794749686, 20101035397571574, 16894493146758390, 10482165794749686,
 10482165794749686, 20101035397571574, 16894493146758390, 10482165794749686, 10482165794749686, 10482165794749686, 54767812578730993, 54817908886168566, 54817908886168566, 16894859682079729, 16944955989517302, 10532604182299638,
 10532604182299638, 54767812578730993, 54817908886168566, 54817908886168566, 54817908886168566, 10532604182299638, 54767446043409654, 9881350268796150, 20101035397571574, 106066260548926710, 9881350268796150, 9881350268796150,
 57973988294222838, 54767446043409654, 9881350268796150, 9881350268796150]

def witnesses_4 : List Nat :=
[9881350268796150, 54667277507509494, 20101035397571574, 16193509084904694, 105966092013026550, 16193509084904694, 57873795303113718, 16193509084904694, 54667277507509494, 16193509084904694, 16193509084904694, 29124667388290033,
 29174763695727606, 9937708274074614, 9937708274074614, 54767812578730993, 54817908886168566, 54817908886168566, 54817908886168566, 9937708274074614, 106066260548926710, 9881350268796150, 9881350268796150, 57973988294222838,
 54767446043409654, 9881350268796150, 9881350268796150, 9881350268796150, 105966092013026550, 16193509084904694, 57873795303113718, 16193509084904694, 54667277507509494, 16193509084904694, 16193509084904694, 16193509084904694,
 57873795303113718, 16193509084904694, 54667277507509494, 16193509084904694, 16193509084904694, 54767812578730993, 54817908886168566, 54817908886168566, 54817908886168566, 10532604182299638, 54767446043409654, 9881350268796150,
 9881350268796150, 9881350268796150, 54667277507509494, 16193509084904694, 16193509084904694, 16193509084904694, 16193509084904694, 16193509084904694, 77962306606425078, 58725252313474038, 55519076597982198, 58725252313474038,
 55519076597982198, 10632418598599926, 110023871129543670, 106817695414051830, 10632418598599926, 10632418598599926, 58725252313474038, 55519076597982198, 10632418598599926, 10632418598599926, 10632418598599926, 58625059322364918,
 55418688258014454, 58625059322364918, 16944577414708470, 10532225607490806, 109923678138434550, 16944577414708470, 10532225607490806, 10532225607490806, 58625059322364918, 16944577414708470, 10532225607490806, 10532225607490806,
 10532225607490806, 55368823794131958, 20100656822762742, 16894859682079734, 10482165794749686, 20100656822762742, 16894859682079734, 10482165794749686, 10482165794749686, 20100656822762742, 16894859682079734, 10482165794749686,
 10482165794749686, 10482165794749686, 154208982842303478, 54817530311359734, 54817530311359734, 109923678138434550, 106116344816876790, 106116344816876790, 106116344816876790, 58625059322364918, 54817530311359734, 54817530311359734,
 54817530311359734, 10532225607490806, 54767812578730998, 9881350268796150, 109272424224931062, 16894859682079734, 9881350268796150, 9881350268796150, 57973609719414006, 54767812578730998, 9881350268796150, 9881350268796150,
 9881350268796150, 54667277507509494, 109172231233821942, 16193509084904694, 105966092013026550, 16193509084904694, 57873416728304886, 16193509084904694, 54667277507509494, 16193509084904694, 16193509084904694, 109328782230209526,
 106116344816876790, 106116344816876790, 106116344816876790, 59426407609566198, 54817530311359734, 54817530311359734, 54817530311359734, 11333769584139510, 29124667388290038, 9881350268796150, 9881350268796150, 57973609719414006,
 54767812578730998, 9881350268796150, 9881350268796150, 9881350268796150, 105966092013026550, 16193509084904694, 57873416728304886, 16193509084904694, 54667277507509494, 16193509084904694, 16193509084904694, 16193509084904694,
 57873416728304886, 16193509084904694, 54667277507509494, 16193509084904694, 16193509084904694, 58625059322364918, 54817530311359734, 54817530311359734, 54817530311359734, 10532225607490806, 54767812578730998, 9881350268796150,
 9881350268796150, 9881350268796150, 54667277507509494, 16193509084904694, 16193509084904694, 16193509084904694, 16193509084904694, 16193509084904694, 77962306606425078, 58725252313474038, 55519076597982198, 58725252313474038,
 55519076597982198, 10632418598599926, 110023871129543670, 106817695414051830, 10632418598599926, 10632418598599926, 58725252313474038, 55519076597982198, 10632418598599926, 10632418598599926, 10632418598599926, 58625059322364918,
 55418688258014454, 58625059322364918, 16944577414708470, 10532225607490806, 109923678138434550, 16944577414708470, 10532225607490806, 10532225607490806, 58625059322364918, 16944577414708470, 10532225607490806, 10532225607490806,
 10532225607490806, 55368603990064374, 20100656822762742, 16894493146758390, 10482508167675126, 20100656822762742, 16894493146758390, 10482508167675126, 10482508167675126, 20100656822762742, 16894493146758390, 10482508167675126,
 10482508167675126, 10482508167675126, 154208982842303478, 54817530311359734, 54817530311359734, 109923678138434550, 106116344816876790, 106116344816876790, 106116344816876790, 58625059322364918, 54817530311359734, 54817530311359734,
 54817530311359734, 10532225607490806, 54767446043409654, 9881350268796150, 109272424224931062, 106066260548926710, 9881350268796150, 9881350268796150, 57973609719414006, 54767446043409654, 9881350268796150, 9881350268796150,
 9881350268796150, 54667619880434934, 109172231233821942, 16193509084904694, 105966434385951990, 16193509084904694, 57873416728304886, 16193509084904694, 54667619880434934, 16193509084904694, 16193509084904694, 109328782230209526,
 106116344816876790, 106116344816876790, 106116344816876790, 59426407609566198]

def witnesses_5 : List Nat :=
[54817530311359734, 54817530311359734, 54817530311359734, 11333769584139510, 106066260548926710, 9881350268796150, 9881350268796150, 57973609719414006, 54767446043409654, 9881350268796150, 9881350268796150, 9881350268796150,
 105966434385951990, 16193509084904694, 57873416728304886, 16193509084904694, 54667619880434934, 16193509084904694, 16193509084904694, 16193509084904694, 57873416728304886, 16193509084904694, 54667619880434934, 16193509084904694,
 16193509084904694, 58625059322364918, 54817530311359734, 54817530311359734, 54817530311359734, 10532225607490806, 54767446043409654, 9881350268796150, 9881350268796150, 9881350268796150, 54667619880434934, 16193509084904694,
 16193509084904694, 16193509084904694, 16193509084904694, 16193509084904694, 77962306606425078, 58725252313474038, 55519076597982198, 58725252313474038, 55519076597982198, 10632418598599926, 110023871129543670, 106817695414051830,
 10632418598599926, 10632418598599926, 58725252313474038, 55519076597982198, 10632418598599926, 10632418598599926, 10632418598599926, 58625059322364918, 55418688258014454, 58625059322364918, 16944577414708470, 10532225607490806,
 109923678138434550, 16944577414708470, 10532225607490806, 10532225607490806, 58625059322364918, 16944577414708470, 10532225607490806, 10532225607490806, 10532225607490806, 55368603990064374, 20100656822762742, 16894493146758390,
 10482165794749686, 20100656822762742, 16894493146758390, 10482165794749686, 10482165794749686, 20100656822762742, 16894493146758390, 10482165794749686, 10482165794749686, 10482165794749686, 154208982842303478, 54817530311359734,
 54817530311359734, 109923678138434550, 106116344816876790, 106116344816876790, 106116344816876790, 58625059322364918, 54817530311359734, 54817530311359734, 54817530311359734, 10532225607490806, 54767446043409654, 9881350268796150,
 109272424224931062, 106066260548926710, 9881350268796150, 9881350268796150, 57973609719414006, 54767446043409654, 9881350268796150, 9881350268796150, 9881350268796150, 54667277507509494, 109172231233821942, 16193509084904694,
 105966092013026550, 16193509084904694, 57873416728304886, 16193509084904694, 54667277507509494, 16193509084904694, 16193509084904694, 109328782230209526, 106116344816876790, 106116344816876790, 106116344816876790, 59426407609566198,
 54817530311359734, 54817530311359734, 54817530311359734, 11333769584139510, 106066260548926710, 9881350268796150, 9881350268796150, 57973609719414006, 54767446043409654, 9881350268796150, 9881350268796150, 9881350268796150,
 105966092013026550, 16193509084904694, 57873416728304886, 16193509084904694, 54667277507509494, 16193509084904694, 16193509084904694, 16193509084904694, 57873416728304886, 16193509084904694, 54667277507509494, 16193509084904694,
 16193509084904694, 58625059322364918, 54817530311359734, 54817530311359734, 54817530311359734, 10532225607490806, 54767446043409654, 9881350268796150, 9881350268796150, 9881350268796150, 54667277507509494, 16193509084904694,
 16193509084904694, 16193509084904694, 16193509084904694, 16193509084904694, 77962306606425073, 55519076597982193, 55519088637469686, 55519076597982193, 55519088637469686, 10632797173408758, 106817695414051825, 106817707453539318,
 10632797173408758, 10632797173408758, 55519076597982193, 55519088637469686, 10632797173408758, 10632797173408758, 10632797173408758, 55368823794131953, 55418895646360566, 16894859682079729, 16944955989517302, 10532604182299638,
 16894859682079729, 16944955989517302, 10532604182299638, 10532604182299638, 16894859682079729, 16944955989517302, 10532604182299638, 10532604182299638, 10532604182299638, 55368603990064374, 20101035397571574, 16894493146758390,
 10482165794749686, 20101035397571574, 16894493146758390, 10482165794749686, 10482165794749686, 20101035397571574, 16894493146758390, 10482165794749686, 10482165794749686, 10482165794749686, 54767812578730993, 54817908886168566,
 54817908886168566, 16894859682079729, 16944955989517302, 10532604182299638, 10532604182299638, 54767812578730993, 54817908886168566, 54817908886168566, 54817908886168566, 10532604182299638, 54767446043409654, 9881350268796150,
 20101035397571574, 106066260548926710, 9881350268796150, 9881350268796150, 57973988294222838, 54767446043409654, 9881350268796150, 9881350268796150, 9881350268796150, 54667277507509494, 20101035397571574, 16193509084904694,
 105966092013026550, 16193509084904694, 57873795303113718, 16193509084904694, 54667277507509494, 16193509084904694, 16193509084904694, 54767812578724513, 54817908886162086, 54817908886162086, 54817908886162086, 54767812578730993,
 54817908886168566, 54817908886168566, 54817908886168566, 10532604182293158, 106066260548926710, 9881350268796150, 9881350268796150, 57973988294222838, 54767446043409654, 9881350268796150, 9881350268796150, 9881350268796150,
 105966092013026550, 16193509084904694, 57873795303113718, 16193509084904694]

def witnesses_6 : List Nat :=
[54667277507509494, 16193509084904694, 16193509084904694, 16193509084904694, 57873795303113718, 16193509084904694, 54667277507509494, 16193509084904694, 16193509084904694, 54767812578730993, 54817908886168566, 54817908886168566,
 54817908886168566, 10532604182299638, 54767446043409654, 9881350268796150, 9881350268796150, 9881350268796150, 54667277507509494, 16193509084904694, 16193509084904694, 16193509084904694, 16193509084904694, 16193509084904694,
 77962306606425078, 58725252313474038, 55519076597982198, 58725252313474038, 55519076597982198, 10632418598599926, 110023871129543670, 106817695414051830, 10632418598599926, 10632418598599926, 58725252313474038, 55519076597982198,
 10632418598599926, 10632418598599926, 10632418598599926, 58625059322364918, 55418688258014454, 58625059322364918, 16944577414708470, 10532225607490806, 109923678138434550, 16944577414708470, 10532225607490806, 10532225607490806,
 58625059322364918, 16944577414708470, 10532225607490806, 10532225607490806, 10532225607490806, 55368823794131958, 20100656822762742, 16894859682079734, 10482165794749686, 20100656822762742, 16894859682079734, 10482165794749686,
 10482165794749686, 20100656822762742, 16894859682079734, 10482165794749686, 10482165794749686, 10482165794749686, 154208982842303478, 54817530311359734, 54817530311359734, 109923678138434550, 106116344816876790, 106116344816876790,
 106116344816876790, 58625059322364918, 54817530311359734, 54817530311359734, 54817530311359734, 10532225607490806, 54767812578730998, 9881350268796150, 109272424224931062, 16894859682079734, 9881350268796150, 9881350268796150,
 57973609719414006, 54767812578730998, 9881350268796150, 9881350268796150, 9881350268796150, 54667277507509494, 109172231233821942, 16193509084904694, 105966092013026550, 16193509084904694, 57873416728304886, 16193509084904694,
 54667277507509494, 16193509084904694, 16193509084904694, 58625059322358438, 106116344816876790, 106116344816876790, 106116344816876790, 59426407609566198, 54817530311359734, 54817530311359734, 54817530311359734, 11333769584139510,
 54767812578724518, 9881350268796150, 9881350268796150, 57973609719414006, 54767812578730998, 9881350268796150, 9881350268796150, 9881350268796150, 105966092013026550, 16193509084904694, 57873416728304886, 16193509084904694,
 54667277507509494, 16193509084904694, 16193509084904694, 16193509084904694, 57873416728304886, 16193509084904694, 54667277507509494, 16193509084904694, 16193509084904694, 58625059322364918, 54817530311359734, 54817530311359734,
 54817530311359734, 10532225607490806, 54767812578730998, 9881350268796150, 9881350268796150, 9881350268796150, 54667277507509494, 16193509084904694, 16193509084904694, 16193509084904694, 16193509084904694, 16193509084904694,
 77962306606425078, 58725252313474038, 55519076597982198, 58725252313474038, 55519076597982198, 10632418598599926, 110023871129543670, 106817695414051830, 10632418598599926, 10632418598599926, 58725252313474038, 55519076597982198,
 10632418598599926, 10632418598599926, 10632418598599926, 58625059322364918, 55418688258014454, 58625059322364918, 16944577414708470, 10532225607490806, 109923678138434550, 16944577414708470, 10532225607490806, 10532225607490806,
 58625059322364918, 16944577414708470, 10532225607490806, 10532225607490806, 10532225607490806, 55368603990064374, 20100656822762742, 16894493146758390, 10482508167675126, 20100656822762742, 16894493146758390, 10482508167675126,
 10482508167675126, 20100656822762742, 16894493146758390, 10482508167675126, 10482508167675126, 10482508167675126, 154208982842303478, 54817530311359734, 54817530311359734, 109923678138434550, 106116344816876790, 106116344816876790,
 106116344816876790, 58625059322364918, 54817530311359734, 54817530311359734, 54817530311359734, 10532225607490806, 54767446043409654, 9881350268796150, 109272424224931062, 106066260548926710, 9881350268796150, 9881350268796150,
 57973609719414006, 54767446043409654, 9881350268796150, 9881350268796150, 9881350268796150, 54667619880434934, 109172231233821942, 16193509084904694, 105966434385951990, 16193509084904694, 57873416728304886, 16193509084904694,
 54667619880434934, 16193509084904694, 16193509084904694, 58625059322358438, 106116344816876790, 106116344816876790, 106116344816876790, 59426407609566198, 54817530311359734, 54817530311359734, 54817530311359734, 11333769584139510,
 106066260548926710, 9881350268796150, 9881350268796150, 57973609719414006, 54767446043409654, 9881350268796150, 9881350268796150, 9881350268796150, 105966434385951990, 16193509084904694, 57873416728304886, 16193509084904694,
 54667619880434934, 16193509084904694, 16193509084904694, 16193509084904694, 57873416728304886, 16193509084904694, 54667619880434934, 16193509084904694, 16193509084904694, 58625059322364918, 54817530311359734, 54817530311359734,
 54817530311359734, 10532225607490806, 54767446043409654, 9881350268796150]

def witnesses_7 : List Nat :=
[9881350268796150, 9881350268796150, 54667619880434934, 16193509084904694, 16193509084904694, 16193509084904694, 16193509084904694, 16193509084904694, 77962306606425078, 58725252313474038, 55519076597982198, 58725252313474038,
 55519076597982198, 10632418598599926, 110023871129543670, 106817695414051830, 10632418598599926, 10632418598599926, 58725252313474038, 55519076597982198, 10632418598599926, 10632418598599926, 10632418598599926, 58625059322364918,
 55418688258014454, 58625059322364918, 16944577414708470, 10532225607490806, 109923678138434550, 16944577414708470, 10532225607490806, 10532225607490806, 58625059322364918, 16944577414708470, 10532225607490806, 10532225607490806,
 10532225607490806, 55368603990064374, 20100656822762742, 16894493146758390, 10482165794749686, 20100656822762742, 16894493146758390, 10482165794749686, 10482165794749686, 20100656822762742, 16894493146758390, 10482165794749686,
 10482165794749686, 10482165794749686, 154208982842303478, 54817530311359734, 54817530311359734, 109923678138434550, 106116344816876790, 106116344816876790, 106116344816876790, 58625059322364918, 54817530311359734, 54817530311359734,
 54817530311359734, 10532225607490806, 54767446043409654, 9881350268796150, 109272424224931062, 106066260548926710, 9881350268796150, 9881350268796150, 57973609719414006, 54767446043409654, 9881350268796150, 9881350268796150,
 9881350268796150, 54667277507509494, 109172231233821942, 16193509084904694, 105966092013026550, 16193509084904694, 57873416728304886, 16193509084904694, 54667277507509494, 16193509084904694, 16193509084904694, 58625059322358438,
 106116344816876790, 106116344816876790, 106116344816876790, 59426407609566198, 54817530311359734, 54817530311359734, 54817530311359734, 11333769584139510, 106066260548926710, 9881350268796150, 9881350268796150, 57973609719414006,
 54767446043409654, 9881350268796150, 9881350268796150, 9881350268796150, 105966092013026550, 16193509084904694, 57873416728304886, 16193509084904694, 54667277507509494, 16193509084904694, 16193509084904694, 16193509084904694,
 57873416728304886, 16193509084904694, 54667277507509494, 16193509084904694, 16193509084904694, 58625059322364918, 54817530311359734, 54817530311359734, 54817530311359734, 10532225607490806, 54767446043409654, 9881350268796150,
 9881350268796150, 9881350268796150, 54667277507509494, 16193509084904694, 16193509084904694, 16193509084904694, 16193509084904694, 16193509084904694, 1011540884866422, 911348951168886, 861252643731318, 310191052289910,
 260094744852342, 159901664257014, 310191052289910, 260094744852342, 159901664257014, 159901664257014, 310191052289910, 260094744852342, 159901664257014, 159901664257014, 159901664257014, 909782760383862,
 859686363460086, 308625542682486, 258528463834614, 158335472725494, 308625542682486, 258528463834614, 158335472725494, 158335472725494, 308625542682486, 258528463834614, 158335472725494, 158335472725494,
 158335472725494, 1209579095734134, 307842204585462, 1009193865983862, 909000104210934, 307842204585462, 1810737842632566, 1710544080113142, 307842204585462, 307842204585462, 1009193865983862, 909000104210934,
 307842204585462, 307842204585462, 906652422346614, 856555344245238, 155205135434742, 505880505685878, 455783426838006, 155205135434742, 155205135434742, 505880505685878, 455783426838006, 155205135434742,
 155205135434742, 155205135434742, 1006062846769014, 905869084996086, 505097167588854, 605290930108278, 505097167588854, 1707413060898294, 505097167588854, 605290930108278, 505097167588854, 905869084996086,
 505097167588854, 904303575388662, 303146357687286, 603725331014646, 503531657981430, 303146357687286, 303146357687286, 603725331014646, 503531657981430, 303146357687286, 303146357687286, 505880505685878,
 455783426838006, 155205135434742, 155205135434742, 505880505685878, 455783426838006, 155205135434742, 155205135434742, 155205135434742, 605290930108278, 505097167588854, 1707413060898294, 505097167588854,
 605290930108278, 505097167588854, 905869084996086, 505097167588854, 503531657981430, 303146357687286, 303146357687286, 603725331014646, 503531657981430, 303146357687286, 303146357687286, 303146357687286,
 303146357687286, 603725331014646, 503531657981430, 303146357687286, 303146357687286, 505880505685878, 455783426838006, 155205135434742, 155205135434742, 155205135434742, 605290930108278, 505097167588854,
 905869084996086, 505097167588854, 503531657981430, 303146357687286, 303146357687286, 303146357687286, 303146357687286, 303146357687286, 128866415496487926, 109629361203536886, 106423185488045046, 109629361203536886,
 106423185488045046, 10237908672593142, 109629361203536886, 106423185488045046]

def witnesses_8 : List Nat :=
[10237908672593142, 10237908672593142, 33883455410234358, 30677279694742518, 10237908672593142, 10237908672593142, 10237908672593142, 109529168212427766, 55024178332007670, 109529168212427766, 16550067488701686, 10137715681484022,
 109529168212427766, 16550067488701686, 10137715681484022, 10137715681484022, 20958558804689910, 16550067488701686, 10137715681484022, 10137715681484022, 10137715681484022, 128716126574175222, 19706146896755958, 115891423712207862,
 58180257740061942, 19706146896755958, 115891423712207862, 109479072197803254, 19706146896755958, 19706146896755958, 40145517918905334, 58180257740061942, 19706146896755958, 19706146896755958, 109328782230209526, 54823792349789430,
 9937329699265782, 109328782230209526, 29174385120918774, 9937329699265782, 9937329699265782, 20958558804689910, 29174385120918774, 9937329699265782, 9937329699265782, 9937329699265782, 154165148573295606, 57979871757843702,
 32330464528973046, 128515741344424950, 32330464528973046, 109278686215585014, 32330464528973046, 40145517918905334, 32330464528973046, 57979871757843702, 32330464528973046, 57879678766734582, 19405567923428598, 38642623345081590,
 32230271537863926, 19405567923428598, 19405567923428598, 38642623345081590, 32230271537863926, 19405567923428598, 19405567923428598, 109328782230209526, 29174385120918774, 9937329699265782, 9937329699265782, 20958558804689910,
 29174385120918774, 9937329699265782, 9937329699265782, 9937329699265782, 128515741344424950, 32330464528973046, 109278686215585014, 32330464528973046, 40145517918905334, 32330464528973046, 57979871757843702, 32330464528973046,
 32230271537863926, 19405567923428598, 19405567923428598, 38642623345081590, 32230271537863926, 19405567923428598, 19405567923428598, 19405567923428598, 19405567923428598, 38642623345081590, 32230271537863926, 19405567923428598,
 19405567923428598, 58042491849327606, 29174385120918774, 9937329699265782, 9937329699265782, 9937329699265782, 77229450963543030, 32330464528973046, 57979871757843702, 32330464528973046, 32230271537863926, 19405567923428598,
 19405567923428598, 19405567923428598, 19405567923428598, 19405567923428598, 129260925422494710, 110023871129543670, 106817695414051830, 110023871129543670, 106817695414051830, 10632418598599926, 110023871129543670, 106817695414051830,
 10632418598599926, 10632418598599926, 59526600600675318, 56320424885183478, 10632418598599926, 10632418598599926, 10632418598599926, 109923678138434550, 55418688258014454, 109923678138434550, 16944577414708470, 10532225607490806,
 109923678138434550, 16944577414708470, 10532225607490806, 10532225607490806, 59426407609566198, 16944577414708470, 10532225607490806, 10532225607490806, 10532225607490806, 129110636500182006, 20100656822762742, 116285933638214646,
 58574767666068726, 20100656822762742, 116285933638214646, 109873582123810038, 20100656822762742, 20100656822762742, 65788663109346294, 58574767666068726, 20100656822762742, 20100656822762742, 154208982842303478, 54817530311359734,
 54817530311359734, 109923678138434550, 106116344816876790, 106116344816876790, 106116344816876790, 59426407609566198, 54817530311359734, 54817530311359734, 54817530311359734, 10532225607490806, 154158886534865910, 57973609719414006,
 109272424224931062, 116285933638214646, 109272424224931062, 109272424224931062, 57973609719414006, 65788663109346294, 57973609719414006, 57973609719414006, 20100656822762742, 57873416728304886, 109172231233821942, 115584583041039606,
 109172231233821942, 109172231233821942, 57873416728304886, 64285768535522550, 57873416728304886, 57873416728304886, 20100656822762742, 109328782230209526, 106116344816876790, 106116344816876790, 106116344816876790, 59426407609566198,
 54817530311359734, 54817530311359734, 54817530311359734, 11333769584139510, 128515741344424950, 109272424224931062, 109272424224931062, 57973609719414006, 65788663109346294, 57973609719414006, 57973609719414006, 20902200799411446,
 109172231233821942, 109172231233821942, 57873416728304886, 64285768535522550, 57873416728304886, 57873416728304886, 20902200799411446, 109172231233821942, 57873416728304886, 64285768535522550, 57873416728304886, 57873416728304886,
 20902200799411446, 129260925422494710, 110023871129543670, 106817695414051830, 110023871129543670, 106817695414051830, 10632418598599926, 110023871129543670, 106817695414051830, 10632418598599926, 10632418598599926, 59526600600675318,
 56320424885183478, 10632418598599926, 10632418598599926, 10632418598599926, 109923678138434550, 55418688258014454, 109923678138434550, 16944577414708470, 10532225607490806, 109923678138434550, 16944577414708470, 10532225607490806,
 10532225607490806, 59426407609566198, 16944577414708470, 10532225607490806, 10532225607490806, 10532225607490806, 129110636500182006, 20100656822762742, 116285933638214646, 58574767666068726, 20100656822762742, 116285933638214646,
 109873582123810038, 20100656822762742, 20100656822762742, 65788663109346294]

def witnesses_9 : List Nat :=
[58574767666068726, 20100656822762742, 20100656822762742, 154208982842303478, 54817530311359734, 54817530311359734, 109923678138434550, 106116344816876790, 106116344816876790, 106116344816876790, 59426407609566198, 54817530311359734,
 54817530311359734, 54817530311359734, 10532225607490806, 154158886534865910, 57973609719414006, 109272424224931062, 116285933638214646, 109272424224931062, 109272424224931062, 57973609719414006, 65788663109346294, 57973609719414006,
 57973609719414006, 20100656822762742, 57873416728304886, 109172231233821942, 115584583041039606, 109172231233821942, 109172231233821942, 57873416728304886, 64285768535522550, 57873416728304886, 57873416728304886, 20100656822762742,
 58625059322358438, 106116344816876790, 106116344816876790, 106116344816876790, 59426407609566198, 54817530311359734, 54817530311359734, 54817530311359734, 11333769584139510, 106066260548926710, 109272424224931062, 109272424224931062,
 57973609719414006, 65788663109346294, 57973609719414006, 57973609719414006, 20902200799411446, 109172231233821942, 109172231233821942, 57873416728304886, 64285768535522550, 57873416728304886, 57873416728304886, 20902200799411446,
 109172231233821942, 57873416728304886, 64285768535522550, 57873416728304886, 57873416728304886, 20902200799411446, 58042491849327606, 54817530311359734, 54817530311359734, 54817530311359734, 10532225607490806, 77229450963543030,
 57973609719414006, 57973609719414006, 20100656822762742, 57873416728304886, 57873416728304886, 20100656822762742, 57873416728304886, 20100656822762742, 19418092048063734, 1011736573567350, 911544640616310, 861448333178742,
 310386741737334, 260290434299766, 160097353704438, 310386741737334, 260290434299766, 160097353704438, 160097353704438, 310386741737334, 260290434299766, 160097353704438, 160097353704438, 160097353704438,
 909978449084790, 859882052161014, 308821232129910, 258724153282038, 158531162172918, 308821232129910, 258724153282038, 158531162172918, 158531162172918, 308821232129910, 258724153282038, 158531162172918,
 158531162172918, 158531162172918, 1209774785181558, 308037894032886, 1009389555431286, 909195792911862, 308037894032886, 1810933532079990, 1710739769560566, 308037894032886, 308037894032886, 1009389555431286,
 909195792911862, 308037894032886, 308037894032886, 906848111794038, 856751032946166, 155400824882166, 506076195133302, 455979116285430, 155400824882166, 155400824882166, 506076195133302, 455979116285430,
 155400824882166, 155400824882166, 155400824882166, 1006258536216438, 906064773697014, 505292857036278, 605486619555702, 505292857036278, 1707608750345718, 505292857036278, 605486619555702, 505292857036278,
 906064773697014, 505292857036278, 904499264089590, 303342047134710, 603921020462070, 503727347428854, 303342047134710, 303342047134710, 603921020462070, 503727347428854, 303342047134710, 303342047134710,
 506076195133302, 455979116285430, 155400824882166, 155400824882166, 506076195133302, 455979116285430, 155400824882166, 155400824882166, 155400824882166, 605486619555702, 505292857036278, 1707608750345718,
 505292857036278, 605486619555702, 505292857036278, 906064773697014, 505292857036278, 503727347428854, 303342047134710, 303342047134710, 603921020462070, 503727347428854, 303342047134710, 303342047134710,
 303342047134710, 303342047134710, 603921020462070, 503727347428854, 303342047134710, 303342047134710, 506076195133302, 455979116285430, 155400824882166, 155400824882166, 155400824882166, 605486619555702,
 505292857036278, 906064773697014, 505292857036278, 503727347428854, 303342047134710, 303342047134710, 303342047134710, 303342047134710, 303342047134710, 77567796680418294, 58330742387467254, 55124566671975414,
 58330742387467254, 55124566671975414, 10238104362040566, 33082107123033078, 29875931407541238, 10238104362040566, 10238104362040566, 58330742387467254, 55124566671975414, 10238104362040566, 10238104362040566, 10238104362040566,
 58230549396358134, 55024373973679350, 58230549396358134, 16550263178149110, 10137911370931446, 20157210517488630, 16550263178149110, 10137911370931446, 10137911370931446, 58230549396358134, 16550263178149110, 10137911370931446,
 10137911370931446, 10137911370931446, 77417507758105590, 19706342586203382, 64592804896138230, 58180453381733622, 19706342586203382, 39344169631704054, 109479267887250678, 19706342586203382, 19706342586203382, 64592804896138230,
 58180453381733622, 19706342586203382, 19706342586203382, 58030163414139894, 54823987991461110, 9937525388713206, 20157210517488630, 29174580810366198, 9937525388713206, 9937525388713206, 58030163414139894, 29174580810366198,
 9937525388713206, 9937525388713206, 9937525388713206, 154165344214967286]

def witnesses_10 : List Nat :=
[57980067399515382, 32330660218420470, 39344169631704054, 32330660218420470, 109278881905032438, 32330660218420470, 77217122528355318, 32330660218420470, 57980067399515382, 32330660218420470, 57879874408406262, 19405763612876022,
 38642819034529014, 32230467227311350, 19405763612876022, 19405763612876022, 38642819034529014, 32230467227311350, 19405763612876022, 19405763612876022, 58042491849321126, 29174580810366198, 9937525388713206, 9937525388713206,
 58030163414139894, 29174580810366198, 9937525388713206, 9937525388713206, 9937525388713206, 29124496542416118, 32330660218420470, 109278881905032438, 32330660218420470, 77217122528355318, 32330660218420470, 57980067399515382,
 32330660218420470, 32230467227311350, 19405763612876022, 19405763612876022, 38642819034529014, 32230467227311350, 19405763612876022, 19405763612876022, 19405763612876022, 19405763612876022, 38642819034529014, 32230467227311350,
 19405763612876022, 19405763612876022, 58030163414139894, 29174580810366198, 9937525388713206, 9937525388713206, 9937525388713206, 77217122528355318, 32330660218420470, 57980067399515382, 32330660218420470, 32230467227311350,
 19405763612876022, 19405763612876022, 19405763612876022, 19405763612876022, 19405763612876022, 77962306606425078, 58725252313474038, 55519076597982198, 58725252313474038, 55519076597982198, 10632614288047350, 33082107123033078,
 29875931407541238, 10632614288047350, 10632614288047350, 58725252313474038, 55519076597982198, 10632614288047350, 10632614288047350, 10632614288047350, 58625059322364918, 55418883899686134, 58625059322364918, 16944773104155894,
 10532421296938230, 20157210517488630, 16944773104155894, 10532421296938230, 10532421296938230, 58625059322364918, 16944773104155894, 10532421296938230, 10532421296938230, 10532421296938230, 77812017684112374, 20100852512210166,
 64987314822145014, 58574963307740406, 20100852512210166, 39344169631704054, 109873777813257462, 20100852512210166, 20100852512210166, 64987314822145014, 58574963307740406, 20100852512210166, 20100852512210166, 58625059322364918,
 54817726000807158, 54817726000807158, 20157210517488630, 16944773104155894, 10532421296938230, 10532421296938230, 58625059322364918, 54817726000807158, 54817726000807158, 54817726000807158, 10532421296938230, 64987314822145014,
 57973805408861430, 20100852512210166, 39344169631704054, 109873777813257462, 20100852512210166, 57973805408861430, 64987314822145014, 57973805408861430, 57973805408861430, 20100852512210166, 57873612417752310, 20100852512210166,
 16944773104155894, 109873777813257462, 20100852512210166, 57873612417752310, 64285964224969974, 57873612417752310, 57873612417752310, 20100852512210166, 58042491849321126, 29174580810366198, 9937525388713206, 9937525388713206,
 58030163414139894, 54817726000807158, 54817726000807158, 54817726000807158, 9937525388713206, 29124496542416118, 32330660218420470, 109278881905032438, 57973805408861430, 77217122528355318, 57973805408861430, 57973805408861430,
 32330660218420470, 32230467227311350, 19405763612876022, 57873612417752310, 64285964224969974, 57873612417752310, 57873612417752310, 19405763612876022, 19405763612876022, 57873612417752310, 64285964224969974, 57873612417752310,
 57873612417752310, 19405763612876022, 58625059322364918, 54817726000807158, 54817726000807158, 54817726000807158, 10532421296938230, 64987314822145014, 57973805408861430, 57973805408861430, 20100852512210166, 57873612417752310,
 57873612417752310, 20100852512210166, 57873612417752310, 20100852512210166, 19405763612876022, 77962306606425078, 58725252313474038, 55519076597982198, 58725252313474038, 55519076597982198, 10632614288047350, 59526600600668838,
 56320424885176998, 10632614288047350, 10632614288047350, 58725252313474038, 55519076597982198, 10632614288047350, 10632614288047350, 10632614288047350, 58625059322364918, 55418883899686134, 58625059322364918, 16944773104155894,
 10532421296938230, 59426407609559718, 16944773104155894, 10532421296938230, 10532421296938230, 58625059322364918, 16944773104155894, 10532421296938230, 10532421296938230, 10532421296938230, 77812017684112374, 20100852512210166,
 64987314822145014, 58574963307740406, 20100852512210166, 16894688836205814, 109873777813257462, 20100852512210166, 20100852512210166, 64987314822145014, 58574963307740406, 20100852512210166, 20100852512210166, 58625059322364918,
 54817726000807158, 54817726000807158, 59426407609559718, 16944773104155894, 10532421296938230, 10532421296938230, 58625059322364918, 54817726000807158, 54817726000807158, 54817726000807158, 10532421296938230, 64987314822145014,
 57973805408861430, 20100852512210166, 16894688836205814, 109873777813257462, 20100852512210166, 57973805408861430, 64987314822145014, 57973805408861430, 57973805408861430, 20100852512210166, 57873612417752310, 20100852512210166,
 16944773104155894, 109873777813257462, 20100852512210166, 57873612417752310]

def witnesses_11 : List Nat :=
[64285964224969974, 57873612417752310, 57873612417752310, 20100852512210166, 109923678138428070, 54817726000807158, 54817726000807158, 54817726000807158, 57973805408861430, 54767641732857078, 57973805408861430, 57973805408861430,
 57873612417752310, 64285964224969974, 57873612417752310, 57873612417752310, 57873612417752310, 64285964224969974, 57873612417752310, 57873612417752310, 58625059322364918, 54817726000807158, 54817726000807158, 54817726000807158,
 10532421296938230, 64987314822145014, 57973805408861430, 57973805408861430, 20100852512210166, 57873612417752310, 57873612417752310, 20100852512210166, 57873612417752310, 20100852512210166]

def witnesses : List Nat := witnesses_0 ++ witnesses_1 ++ witnesses_2 ++ witnesses_3 ++ witnesses_4 ++ witnesses_5 ++ witnesses_6 ++ witnesses_7 ++ witnesses_8 ++ witnesses_9 ++ witnesses_10 ++ witnesses_11

set_option maxHeartbeats 3200000 in
theorem witnesses_ok : zipAll checkManyScheduleRanks (profilesMany 3 1 2) witnesses = true :=
  by decide +kernel

end E19H3Case5ThreeNear12
end
section
open E19H3SmallTables E19H3Case5ManyProfiles E19H3Case5ManyWitness

namespace E19H3Case5ThreeNear13

def witnesses_0 : List Nat :=
[77959958332962673, 55516728324519793, 55516740364007286, 55516728324519793, 55516740364007286, 10630448899946358, 106815347140589425, 106815359180076918, 10630448899946358, 10630448899946358, 55516728324519793, 55516740364007286,
 10630448899946358, 10630448899946358, 10630448899946358, 55366475520669553, 55416547372898166, 16892511408617329, 16942607716054902, 10530255908837238, 16892511408617329, 16942607716054902, 10530255908837238, 10530255908837238,
 16892511408617329, 16942607716054902, 10530255908837238, 10530255908837238, 10530255908837238, 55366255334302710, 20098687124109174, 16892144490996726, 10479817138988022, 20098687124109174, 16892144490996726, 10479817138988022,
 10479817138988022, 20098687124109174, 16892144490996726, 10479817138988022, 10479817138988022, 10479817138988022, 54765464305268593, 54815560612706166, 54815560612706166, 16892511408617329, 16942607716054902, 10530255908837238,
 10530255908837238, 54765464305268593, 54815560612706166, 54815560612706166, 54815560612706166, 10530255908837238, 54765097387647990, 9879001613034486, 20098687124109174, 106063911893165046, 9879001613034486, 9879001613034486,
 57971640020760438, 54765097387647990, 9879001613034486, 9879001613034486, 9879001613034486, 54664928851747830, 20098687124109174, 16191160429143030, 105963743357264886, 16191160429143030, 57871447029651318, 16191160429143030,
 54664928851747830, 16191160429143030, 16191160429143030, 29122319114827633, 29172415422265206, 9935360000612214, 9935360000612214, 54765464305268593, 54815560612706166, 54815560612706166, 54815560612706166, 9935360000612214,
 106063911893165046, 9879001613034486, 9879001613034486, 57971640020760438, 54765097387647990, 9879001613034486, 9879001613034486, 9879001613034486, 105963743357264886, 16191160429143030, 57871447029651318, 16191160429143030,
 54664928851747830, 16191160429143030, 16191160429143030, 16191160429143030, 57871447029651318, 16191160429143030, 54664928851747830, 16191160429143030, 16191160429143030, 54765464305268593, 54815560612706166, 54815560612706166,
 54815560612706166, 10530255908837238, 54765097387647990, 9879001613034486, 9879001613034486, 9879001613034486, 54664928851747830, 16191160429143030, 16191160429143030, 16191160429143030, 16191160429143030, 16191160429143030,
 77807357829052273, 55415006318499702, 64982654967084913, 16941042206447478, 55415006318499702, 116281273783154545, 16941042206447478, 106713625134569334, 16941042206447478, 64982654967084913, 16941042206447478, 55415006318499702,
 16941042206447478, 16941042206447478, 55364884785189366, 20097121614501750, 16890578981389302, 10478251629380598, 20097121614501750, 16890578981389302, 10478251629380598, 10478251629380598, 20097121614501750, 16890578981389302,
 10478251629380598, 10478251629380598, 10478251629380598, 64381643751683953, 54813995103098742, 54813995103098742, 116281273783154545, 16941042206447478, 106713625134569334, 16941042206447478, 64381643751683953, 54813995103098742,
 54813995103098742, 54813995103098742, 16941042206447478, 54763531878040566, 9877436103427062, 20097121614501750, 106062346383557622, 9877436103427062, 9877436103427062, 57970074511153014, 54763531878040566, 9877436103427062,
 9877436103427062, 9877436103427062, 54663363342140406, 20097121614501750, 16189594919535606, 105962177847657462, 16189594919535606, 64282233327261558, 16189594919535606, 54663363342140406, 16189594919535606, 16189594919535606,
 38738498561242993, 29170849912657782, 29170849912657782, 106118778136762230, 64381643751683953, 54813995103098742, 54813995103098742, 54813995103098742, 29170849912657782, 106062346383557622, 9877436103427062, 9877436103427062,
 57970074511153014, 54763531878040566, 9877436103427062, 9877436103427062, 9877436103427062, 105962177847657462, 16189594919535606, 64282233327261558, 16189594919535606, 54663363342140406, 16189594919535606, 16189594919535606,
 16189594919535606, 64282233327261558, 16189594919535606, 54663363342140406, 16189594919535606, 16189594919535606, 64381643751683953, 54813995103098742, 54813995103098742, 54813995103098742, 16941042206447478, 54763531878040566,
 9877436103427062, 9877436103427062, 9877436103427062, 54663363342140406, 16189594919535606, 16189594919535606, 16189594919535606, 16189594919535606, 16189594919535606, 77807137642685430, 20095972130194422, 64982434780718070,
 58570277933994486, 20095972130194422, 116281249238459382, 109868896750064118, 20095972130194422, 20095972130194422, 64982434780718070, 58570277933994486, 20095972130194422, 20095972130194422, 58019388251903862, 54812845618791414,
 9926749844177910, 20146435355252598, 106111660124308470, 9926749844177910, 9926749844177910, 58019388251903862, 54812845618791414, 9926749844177910, 9926749844177910, 9926749844177910, 64381276834063350, 57968925026845686,
 109267739532362742, 115680091339580406, 109267739532362742, 109267739532362742]

def witnesses_1 : List Nat :=
[57968925026845686, 64381276834063350, 57968925026845686, 57968925026845686, 20095972130194422, 57868756490945526, 19394988068340726, 115579922803680246, 109167570996462582, 19394988068340726, 19394988068340726, 64281108298163190,
 57868756490945526, 19394988068340726, 19394988068340726, 32376243061462902, 106111660124308470, 9926749844177910, 9926749844177910, 58019388251903862, 54812845618791414, 9926749844177910, 9926749844177910, 9926749844177910,
 115680091339580406, 109267739532362742, 109267739532362742, 57968925026845686, 64381276834063350, 57968925026845686, 57968925026845686, 20897516106843126, 109167570996462582, 19394988068340726, 19394988068340726, 64281108298163190,
 57868756490945526, 19394988068340726, 19394988068340726, 19394988068340726, 19394988068340726, 64281108298163190, 57868756490945526, 19394988068340726, 19394988068340726, 58019388251903862, 54812845618791414, 9926749844177910,
 9926749844177910, 9926749844177910, 64381276834063350, 57968925026845686, 57968925026845686, 20095972130194422, 57868756490945526, 19394988068340726, 19394988068340726, 19394988068340726, 19394988068340726, 19394988068340726,
 64979572858287985, 55411924209702774, 55411924209702774, 39330263450253169, 29762614801667958, 29762614801667958, 106710543025772406, 39330263450253169, 29762614801667958, 29762614801667958, 55411924209702774, 29762614801667958,
 55361558805480438, 10475169520583670, 32918694209722230, 29712151576609782, 10475169520583670, 10475169520583670, 32918694209722230, 29712151576609782, 10475169520583670, 10475169520583670, 10475169520583670, 54660281233343478,
 32918694209722230, 29011167514756086, 29011167514756086, 105959095738860534, 64279102308046710, 29011167514756086, 29011167514756086, 54660281233343478, 29011167514756086, 38738498561242993, 29170849912657782, 29170849912657782,
 106118778136762230, 64578898714687345, 55011250066102134, 55011250066102134, 55011250066102134, 29170849912657782, 106259601346561014, 10074691066430454, 10074691066430454, 58167329474156406, 54960786841043958, 10074691066430454,
 10074691066430454, 10074691066430454, 29011167514756086, 105959095738860534, 64279102308046710, 29011167514756086, 29011167514756086, 54660281233343478, 29011167514756086, 105959095738860534, 64279102308046710, 29011167514756086,
 29011167514756086, 54660281233343478, 29011167514756086, 64578898714687345, 55011250066102134, 55011250066102134, 55011250066102134, 29762614801667958, 54960786841043958, 10074691066430454, 10074691066430454, 10074691066430454,
 29011167514756086, 54660281233343478, 29011167514756086, 54660281233343478, 29011167514756086, 29011167514756086, 64979303761503222, 58566951954285558, 32917544725414902, 39329896532632566, 32917544725414902, 109865766412026870,
 32917544725414902, 39329896532632566, 32917544725414902, 58566951954285558, 32917544725414902, 57865674382148598, 32216560663561206, 38628912470778870, 32216560663561206, 109164488887665654, 32216560663561206, 38628912470778870,
 32216560663561206, 57865674382148598, 32216560663561206, 32376243061462902, 106308915087311862, 10124004807181302, 10124004807181302, 58216643214907254, 55010100581794806, 10124004807181302, 10124004807181302, 10124004807181302,
 115877346302583798, 109464994495366134, 109464994495366134, 58166179989849078, 64578531797066742, 58166179989849078, 58166179989849078, 10224197798290422, 32216560663561206, 109164488887665654, 32216560663561206, 38628912470778870,
 32216560663561206, 57865674382148598, 32216560663561206, 109164488887665654, 32216560663561206, 38628912470778870, 32216560663561206, 57865674382148598, 32216560663561206, 58216643214907254, 55010100581794806, 10124004807181302,
 10124004807181302, 10124004807181302, 64578531797066742, 58166179989849078, 58166179989849078, 10224197798290422, 32216560663561206, 57865674382148598, 32216560663561206, 57865674382148598, 32216560663561206, 32216560663561206,
 58565410899887094, 20091348966999030, 39328355478234102, 32916003671016438, 20091348966999030, 20091348966999030, 39328355478234102, 32916003671016438, 20091348966999030, 20091348966999030, 32376243061462902, 29159108737008630,
 29159108737008630, 106107036961113078, 64427043530299254, 29159108737008630, 29159108737008630, 54808222455596022, 29159108737008630, 38727539952280566, 32315188145062902, 109263116369167350, 32315188145062902, 38727539952280566,
 32315188145062902, 57964301863650294, 32315188145062902, 109463453440967670, 19690870512845814, 19690870512845814, 64576990742668278, 58164638935450614, 19690870512845814, 19690870512845814, 109263116369167350, 32315188145062902,
 38727539952280566, 32315188145062902, 57964301863650294, 32315188145062902, 64427043530299254, 29159108737008630, 29159108737008630, 54808222455596022, 29159108737008630, 38727539952280566, 32315188145062902, 57964301863650294,
 32315188145062902, 58164638935450614, 19690870512845814, 19690870512845814]

def witnesses_2 : List Nat :=
[57964301863650294, 32315188145062902, 32315188145062902, 64578898714680865, 55011250066095654, 55011250066095654, 55011250066095654, 64578898714687345, 55011250066102134, 55011250066102134, 55011250066102134, 29762614801661478,
 106259601346561014, 10074691066430454, 10074691066430454, 58167329474156406, 54960786841043958, 10074691066430454, 10074691066430454, 10074691066430454, 29011167514756086, 105959095738860534, 64279102308046710, 29011167514756086,
 29011167514756086, 54660281233343478, 29011167514756086, 105959095738860534, 64279102308046710, 29011167514756086, 29011167514756086, 54660281233343478, 29011167514756086, 64578898714687345, 55011250066102134, 55011250066102134,
 55011250066102134, 29762614801667958, 54960786841043958, 10074691066430454, 10074691066430454, 10074691066430454, 29011167514756086, 54660281233343478, 29011167514756086, 54660281233343478, 29011167514756086, 29011167514756086,
 115877346302583798, 109464994495366134, 109464994495366134, 58166179989849078, 64578531797066742, 58166179989849078, 58166179989849078, 10224197798290422, 32216560663561206, 109164488887665654, 32216560663561206, 38628912470778870,
 32216560663561206, 57865674382148598, 32216560663561206, 109164488887665654, 32216560663561206, 38628912470778870, 32216560663561206, 57865674382148598, 32216560663561206, 58216643214907254, 55010100581794806, 10124004807181302,
 10124004807181302, 10124004807181302, 64578531797066742, 58166179989849078, 58166179989849078, 10224197798290422, 32216560663561206, 57865674382148598, 32216560663561206, 57865674382148598, 32216560663561206, 32216560663561206,
 109463453440967670, 19690870512845814, 19690870512845814, 64576990742668278, 58164638935450614, 19690870512845814, 19690870512845814, 109263116369167350, 32315188145062902, 38727539952280566, 32315188145062902, 57964301863650294,
 32315188145062902, 64427043530299254, 29159108737008630, 29159108737008630, 54808222455596022, 29159108737008630, 38727539952280566, 32315188145062902, 57964301863650294, 32315188145062902, 58164638935450614, 19690870512845814,
 19690870512845814, 57964301863650294, 32315188145062902, 32315188145062902, 109263116369167350, 32315188145062902, 38727539952280566, 32315188145062902, 57964301863650294, 32315188145062902, 64427043530299254, 29159108737008630,
 29159108737008630, 54808222455596022, 29159108737008630, 38727539952280566, 32315188145062902, 57964301863650294, 32315188145062902, 58164638935450614, 19690870512845814, 19690870512845814, 57964301863650294, 32315188145062902,
 32315188145062902, 64578898714687345, 55011250066102134, 55011250066102134, 55011250066102134, 29762614801667958, 54960786841043958, 10074691066430454, 10074691066430454, 10074691066430454, 29011167514756086, 54660281233343478,
 29011167514756086, 54660281233343478, 29011167514756086, 29011167514756086, 64578531797066742, 58166179989849078, 58166179989849078, 10224197798290422, 32216560663561206, 57865674382148598, 32216560663561206, 57865674382148598,
 32216560663561206, 32216560663561206, 58164638935450614, 19690870512845814, 19690870512845814, 57964301863650294, 32315188145062902, 32315188145062902, 57964301863650294, 32315188145062902, 32315188145062902, 32315188145062902,
 77959958332962678, 58722904040011638, 55516728324519798, 58722904040011638, 55516728324519798, 10630069942838262, 110021522856081270, 106815347140589430, 10630069942838262, 10630069942838262, 58722904040011638, 55516728324519798,
 10630069942838262, 10630069942838262, 10630069942838262, 58622711048902518, 55416339602252790, 58622711048902518, 16942228758946806, 10529876951729142, 109921329864972150, 16942228758946806, 10529876951729142, 10529876951729142,
 58622711048902518, 16942228758946806, 10529876951729142, 10529876951729142, 10529876951729142, 55366475520669558, 20098308167001078, 16892511408617334, 10479817138988022, 20098308167001078, 16892511408617334, 10479817138988022,
 10479817138988022, 20098308167001078, 16892511408617334, 10479817138988022, 10479817138988022, 10479817138988022, 154206634568841078, 54815181655598070, 54815181655598070, 109921329864972150, 106113996161115126, 106113996161115126,
 106113996161115126, 58622711048902518, 54815181655598070, 54815181655598070, 54815181655598070, 10529876951729142, 54765464305268598, 9879001613034486, 109270075569169398, 16892511408617334, 9879001613034486, 9879001613034486,
 57971261063652342, 54765464305268598, 9879001613034486, 9879001613034486, 9879001613034486, 54664928851747830, 109169882578060278, 16191160429143030, 105963743357264886, 16191160429143030, 57871068072543222, 16191160429143030,
 54664928851747830, 16191160429143030, 16191160429143030, 109326433956747126, 106113996161115126, 106113996161115126, 106113996161115126, 59424059336103798, 54815181655598070, 54815181655598070, 54815181655598070, 11331420928377846,
 29122319114827638, 9879001613034486, 9879001613034486, 57971261063652342]

def witnesses_3 : List Nat :=
[54765464305268598, 9879001613034486, 9879001613034486, 9879001613034486, 105963743357264886, 16191160429143030, 57871068072543222, 16191160429143030, 54664928851747830, 16191160429143030, 16191160429143030, 16191160429143030,
 57871068072543222, 16191160429143030, 54664928851747830, 16191160429143030, 16191160429143030, 58622711048902518, 54815181655598070, 54815181655598070, 54815181655598070, 10529876951729142, 54765464305268598, 9879001613034486,
 9879001613034486, 9879001613034486, 54664928851747830, 16191160429143030, 16191160429143030, 16191160429143030, 16191160429143030, 16191160429143030, 77858200208480118, 55414969053139446, 65033497346512758, 16940663249339382,
 55414969053139446, 116332116162582390, 16940663249339382, 106713587869209078, 16940663249339382, 65033497346512758, 16940663249339382, 55414969053139446, 16940663249339382, 16940663249339382, 55364909240398326, 20096742657393654,
 16890945128346102, 10478251629380598, 20096742657393654, 16890945128346102, 10478251629380598, 10478251629380598, 20096742657393654, 16890945128346102, 10478251629380598, 10478251629380598, 10478251629380598, 154205069059233654,
 54813616145990646, 54813616145990646, 116332116162582390, 106112430651507702, 106112430651507702, 106112430651507702, 65033497346512758, 54813616145990646, 54813616145990646, 54813616145990646, 16940663249339382, 54763898024997366,
 9877436103427062, 109268510059561974, 106062712529767926, 9877436103427062, 9877436103427062, 57969695554044918, 54763898024997366, 9877436103427062, 9877436103427062, 9877436103427062, 54663363342140406, 115580668875670518,
 16189594919535606, 105962177847657462, 16189594919535606, 64281854370153462, 16189594919535606, 54663363342140406, 16189594919535606, 16189594919535606, 115737220254357366, 106112430651507702, 106112430651507702, 106112430651507702,
 65834845633714038, 54813616145990646, 54813616145990646, 54813616145990646, 17742207225988086, 106062712529767926, 9877436103427062, 9877436103427062, 57969695554044918, 54763898024997366, 9877436103427062, 9877436103427062,
 9877436103427062, 105962177847657462, 16189594919535606, 64281854370153462, 16189594919535606, 54663363342140406, 16189594919535606, 16189594919535606, 16189594919535606, 64281854370153462, 16189594919535606, 54663363342140406,
 16189594919535606, 16189594919535606, 65033497346512758, 54813616145990646, 54813616145990646, 54813616145990646, 16940663249339382, 54763898024997366, 9877436103427062, 9877436103427062, 9877436103427062, 54663363342140406,
 16189594919535606, 16189594919535606, 16189594919535606, 16189594919535606, 16189594919535606, 77807357829052278, 20096338277151222, 64982654967084918, 58570302389203446, 20096338277151222, 116281273783154550, 109868921205273078,
 20096338277151222, 20096338277151222, 64982654967084918, 58570302389203446, 20096338277151222, 20096338277151222, 58019009294795766, 54813211765748214, 9926749844177910, 109317823800312822, 106112026270518774, 9926749844177910,
 9926749844177910, 58019009294795766, 54813211765748214, 9926749844177910, 9926749844177910, 9926749844177910, 64381643751683958, 57969291173802486, 109268105678573046, 116281273783154550, 109268105678573046, 109268105678573046,
 57969291173802486, 64381643751683958, 57969291173802486, 57969291173802486, 20096338277151222, 57868756490945526, 19394988068340726, 115579922803680246, 109167570996462582, 19394988068340726, 19394988068340726, 64281108298163190,
 57868756490945526, 19394988068340726, 19394988068340726, 109317823800312822, 106112026270518774, 9926749844177910, 9926749844177910, 58019009294795766, 54813211765748214, 9926749844177910, 9926749844177910, 9926749844177910,
 38738498561242998, 109268105678573046, 109268105678573046, 57969291173802486, 64381643751683958, 57969291173802486, 57969291173802486, 20897882253053430, 109167570996462582, 19394988068340726, 19394988068340726, 64281108298163190,
 57868756490945526, 19394988068340726, 19394988068340726, 19394988068340726, 19394988068340726, 64281108298163190, 57868756490945526, 19394988068340726, 19394988068340726, 58019009294795766, 54813211765748214, 9926749844177910,
 9926749844177910, 9926749844177910, 64381643751683958, 57969291173802486, 57969291173802486, 20096338277151222, 57868756490945526, 19394988068340726, 19394988068340726, 19394988068340726, 19394988068340726, 19394988068340726,
 65030366327297910, 55411643073430518, 55411643073430518, 116328985143367542, 29762235844559862, 29762235844559862, 106710457531171830, 65030366327297910, 29762235844559862, 29762235844559862, 55411643073430518, 29762235844559862,
 55361827131601398, 10475169520583670, 32918315252614134, 29712517723566582, 10475169520583670, 10475169520583670, 32918315252614134, 29712517723566582, 10475169520583670, 10475169520583670, 10475169520583670, 54660281233343478,
 115577537856455670, 29011167514756086, 29011167514756086, 105959095738860534]

def witnesses_4 : List Nat :=
[64278723350938614, 29011167514756086, 29011167514756086, 54660281233343478, 29011167514756086, 115737220254357366, 106309685614511094, 106309685614511094, 106309685614511094, 65831714614499190, 55010871108994038, 55010871108994038,
 55010871108994038, 30563779821208566, 106259967492771318, 10074691066430454, 10074691066430454, 58166950517048310, 54961152988000758, 10074691066430454, 10074691066430454, 10074691066430454, 29011167514756086, 105959095738860534,
 64278723350938614, 29011167514756086, 29011167514756086, 54660281233343478, 29011167514756086, 105959095738860534, 64278723350938614, 29011167514756086, 29011167514756086, 54660281233343478, 29011167514756086, 65030366327297910,
 55010871108994038, 55010871108994038, 55010871108994038, 29762235844559862, 54961152988000758, 10074691066430454, 10074691066430454, 10074691066430454, 29011167514756086, 54660281233343478, 29011167514756086, 54660281233343478,
 29011167514756086, 29011167514756086, 64979572858287990, 58567220280406518, 32917910872371702, 39330263450253174, 32917910872371702, 109865839096476150, 32917910872371702, 39330263450253174, 32917910872371702, 58567220280406518,
 32917910872371702, 57865674382148598, 32216560663561206, 38628912470778870, 32216560663561206, 109164488887665654, 32216560663561206, 38628912470778870, 32216560663561206, 57865674382148598, 32216560663561206, 109515078763316214,
 106309281233522166, 10124004807181302, 10124004807181302, 58216264257799158, 55010466728751606, 10124004807181302, 10124004807181302, 10124004807181302, 38738498561242998, 109465360641576438, 109465360641576438, 58166546136805878,
 64578898714687350, 58166546136805878, 58166546136805878, 10224197798290422, 32216560663561206, 109164488887665654, 32216560663561206, 38628912470778870, 32216560663561206, 57865674382148598, 32216560663561206, 109164488887665654,
 32216560663561206, 38628912470778870, 32216560663561206, 57865674382148598, 32216560663561206, 58216264257799158, 55010466728751606, 10124004807181302, 10124004807181302, 10124004807181302, 64578898714687350, 58166546136805878,
 58166546136805878, 10224197798290422, 32216560663561206, 57865674382148598, 32216560663561206, 57865674382148598, 32216560663561206, 32216560663561206, 58565410899887094, 20091348966999030, 39328355478234102, 32916003671016438,
 20091348966999030, 20091348966999030, 39328355478234102, 32916003671016438, 20091348966999030, 20091348966999030, 115725479078708214, 29159108737008630, 29159108737008630, 106107036961113078, 64426664573191158, 29159108737008630,
 29159108737008630, 54808222455596022, 29159108737008630, 38727539952280566, 32315188145062902, 109263116369167350, 32315188145062902, 38727539952280566, 32315188145062902, 57964301863650294, 32315188145062902, 109463453440967670,
 19690870512845814, 19690870512845814, 64576990742668278, 58164638935450614, 19690870512845814, 19690870512845814, 109263116369167350, 32315188145062902, 38727539952280566, 32315188145062902, 57964301863650294, 32315188145062902,
 64426664573191158, 29159108737008630, 29159108737008630, 54808222455596022, 29159108737008630, 38727539952280566, 32315188145062902, 57964301863650294, 32315188145062902, 58164638935450614, 19690870512845814, 19690870512845814,
 57964301863650294, 32315188145062902, 32315188145062902, 65030366327291430, 106309685614511094, 106309685614511094, 106309685614511094, 65831714614499190, 55010871108994038, 55010871108994038, 55010871108994038, 30563779821208566,
 106259967492771318, 10074691066430454, 10074691066430454, 58166950517048310, 54961152988000758, 10074691066430454, 10074691066430454, 10074691066430454, 29011167514756086, 105959095738860534, 64278723350938614, 29011167514756086,
 29011167514756086, 54660281233343478, 29011167514756086, 105959095738860534, 64278723350938614, 29011167514756086, 29011167514756086, 54660281233343478, 29011167514756086, 65030366327297910, 55010871108994038, 55010871108994038,
 55010871108994038, 29762235844559862, 54961152988000758, 10074691066430454, 10074691066430454, 10074691066430454, 29011167514756086, 54660281233343478, 29011167514756086, 54660281233343478, 29011167514756086, 29011167514756086,
 64578898714680870, 109465360641576438, 109465360641576438, 58166546136805878, 64578898714687350, 58166546136805878, 58166546136805878, 10224197798290422, 32216560663561206, 109164488887665654, 32216560663561206, 38628912470778870,
 32216560663561206, 57865674382148598, 32216560663561206, 109164488887665654, 32216560663561206, 38628912470778870, 32216560663561206, 57865674382148598, 32216560663561206, 58216264257799158, 55010466728751606, 10124004807181302,
 10124004807181302, 10124004807181302, 64578898714687350, 58166546136805878, 58166546136805878, 10224197798290422, 32216560663561206, 57865674382148598, 32216560663561206, 57865674382148598, 32216560663561206, 32216560663561206,
 109463453440967670, 19690870512845814, 19690870512845814, 64576990742668278]

def witnesses_5 : List Nat :=
[58164638935450614, 19690870512845814, 19690870512845814, 109263116369167350, 32315188145062902, 38727539952280566, 32315188145062902, 57964301863650294, 32315188145062902, 64426664573191158, 29159108737008630, 29159108737008630,
 54808222455596022, 29159108737008630, 38727539952280566, 32315188145062902, 57964301863650294, 32315188145062902, 58164638935450614, 19690870512845814, 19690870512845814, 57964301863650294, 32315188145062902, 32315188145062902,
 109263116369167350, 32315188145062902, 38727539952280566, 32315188145062902, 57964301863650294, 32315188145062902, 64426664573191158, 29159108737008630, 29159108737008630, 54808222455596022, 29159108737008630, 38727539952280566,
 32315188145062902, 57964301863650294, 32315188145062902, 58164638935450614, 19690870512845814, 19690870512845814, 57964301863650294, 32315188145062902, 32315188145062902, 65030366327297910, 55010871108994038, 55010871108994038,
 55010871108994038, 29762235844559862, 54961152988000758, 10074691066430454, 10074691066430454, 10074691066430454, 29011167514756086, 54660281233343478, 29011167514756086, 54660281233343478, 29011167514756086, 29011167514756086,
 64578898714687350, 58166546136805878, 58166546136805878, 10224197798290422, 32216560663561206, 57865674382148598, 32216560663561206, 57865674382148598, 32216560663561206, 32216560663561206, 58164638935450614, 19690870512845814,
 19690870512845814, 57964301863650294, 32315188145062902, 32315188145062902, 57964301863650294, 32315188145062902, 32315188145062902, 32315188145062902, 77959958332962678, 58722904040011638, 55516728324519798, 58722904040011638,
 55516728324519798, 10630069942838262, 110021522856081270, 106815347140589430, 10630069942838262, 10630069942838262, 58722904040011638, 55516728324519798, 10630069942838262, 10630069942838262, 10630069942838262, 58622711048902518,
 55416339602252790, 58622711048902518, 16942228758946806, 10529876951729142, 109921329864972150, 16942228758946806, 10529876951729142, 10529876951729142, 58622711048902518, 16942228758946806, 10529876951729142, 10529876951729142,
 10529876951729142, 55366255334302710, 20098308167001078, 16892144490996726, 10480159511913462, 20098308167001078, 16892144490996726, 10480159511913462, 10480159511913462, 20098308167001078, 16892144490996726, 10480159511913462,
 10480159511913462, 10480159511913462, 154206634568841078, 54815181655598070, 54815181655598070, 109921329864972150, 106113996161115126, 106113996161115126, 106113996161115126, 58622711048902518, 54815181655598070, 54815181655598070,
 54815181655598070, 10529876951729142, 54765097387647990, 9879001613034486, 109270075569169398, 106063911893165046, 9879001613034486, 9879001613034486, 57971261063652342, 54765097387647990, 9879001613034486, 9879001613034486,
 9879001613034486, 54665271224673270, 109169882578060278, 16191160429143030, 105964085730190326, 16191160429143030, 57871068072543222, 16191160429143030, 54665271224673270, 16191160429143030, 16191160429143030, 109326433956747126,
 106113996161115126, 106113996161115126, 106113996161115126, 59424059336103798, 54815181655598070, 54815181655598070, 54815181655598070, 11331420928377846, 106063911893165046, 9879001613034486, 9879001613034486, 57971261063652342,
 54765097387647990, 9879001613034486, 9879001613034486, 9879001613034486, 105964085730190326, 16191160429143030, 57871068072543222, 16191160429143030, 54665271224673270, 16191160429143030, 16191160429143030, 16191160429143030,
 57871068072543222, 16191160429143030, 54665271224673270, 16191160429143030, 16191160429143030, 58622711048902518, 54815181655598070, 54815181655598070, 54815181655598070, 10529876951729142, 54765097387647990, 9879001613034486,
 9879001613034486, 9879001613034486, 54665271224673270, 16191160429143030, 16191160429143030, 16191160429143030, 16191160429143030, 16191160429143030, 77858200208480118, 55414969053139446, 65033497346512758, 16940663249339382,
 55414969053139446, 116332116162582390, 16940663249339382, 106713587869209078, 16940663249339382, 65033497346512758, 16940663249339382, 55414969053139446, 16940663249339382, 16940663249339382, 55364884785189366, 20096742657393654,
 16890578981389302, 10478593321128438, 20096742657393654, 16890578981389302, 10478593321128438, 10478593321128438, 20096742657393654, 16890578981389302, 10478593321128438, 10478593321128438, 10478593321128438, 154205069059233654,
 54813616145990646, 54813616145990646, 116332116162582390, 106112430651507702, 106112430651507702, 106112430651507702, 65033497346512758, 54813616145990646, 54813616145990646, 54813616145990646, 16940663249339382, 54763531878040566,
 9877436103427062, 109268510059561974, 106062346383557622, 9877436103427062, 9877436103427062, 57969695554044918, 54763531878040566, 9877436103427062, 9877436103427062, 9877436103427062, 54663705033888246, 115580668875670518,
 16189594919535606, 105962519538658806, 16189594919535606, 64281854370153462]

def witnesses_6 : List Nat :=
[16189594919535606, 54663705033888246, 16189594919535606, 16189594919535606, 115737220254357366, 106112430651507702, 106112430651507702, 106112430651507702, 65834845633714038, 54813616145990646, 54813616145990646, 54813616145990646,
 17742207225988086, 106062346383557622, 9877436103427062, 9877436103427062, 57969695554044918, 54763531878040566, 9877436103427062, 9877436103427062, 9877436103427062, 105962519538658806, 16189594919535606, 64281854370153462,
 16189594919535606, 54663705033888246, 16189594919535606, 16189594919535606, 16189594919535606, 64281854370153462, 16189594919535606, 54663705033888246, 16189594919535606, 16189594919535606, 65033497346512758, 54813616145990646,
 54813616145990646, 54813616145990646, 16940663249339382, 54763531878040566, 9877436103427062, 9877436103427062, 9877436103427062, 54663705033888246, 16189594919535606, 16189594919535606, 16189594919535606, 16189594919535606,
 16189594919535606, 77807137642685430, 20095972130194422, 64982434780718070, 58570277933994486, 20095972130194422, 116281249238459382, 109868896750064118, 20095972130194422, 20095972130194422, 64982434780718070, 58570277933994486,
 20095972130194422, 20095972130194422, 58019009294795766, 54812845618791414, 9926749844177910, 109317823800312822, 106111660124308470, 9926749844177910, 9926749844177910, 58019009294795766, 54812845618791414, 9926749844177910,
 9926749844177910, 9926749844177910, 64381276834063350, 57968925026845686, 109267739532362742, 115680091339580406, 109267739532362742, 109267739532362742, 57968925026845686, 64381276834063350, 57968925026845686, 57968925026845686,
 20095972130194422, 57869098182693366, 19394988068340726, 115580265176605686, 109167912687463926, 19394988068340726, 19394988068340726, 64281450671088630, 57869098182693366, 19394988068340726, 19394988068340726, 109317823800312822,
 106111660124308470, 9926749844177910, 9926749844177910, 58019009294795766, 54812845618791414, 9926749844177910, 9926749844177910, 9926749844177910, 115680091339580406, 109267739532362742, 109267739532362742, 57968925026845686,
 64381276834063350, 57968925026845686, 57968925026845686, 20897516106843126, 109167912687463926, 19394988068340726, 19394988068340726, 64281450671088630, 57869098182693366, 19394988068340726, 19394988068340726, 19394988068340726,
 19394988068340726, 64281450671088630, 57869098182693366, 19394988068340726, 19394988068340726, 58019009294795766, 54812845618791414, 9926749844177910, 9926749844177910, 9926749844177910, 64381276834063350, 57968925026845686,
 57968925026845686, 20095972130194422, 57869098182693366, 19394988068340726, 19394988068340726, 19394988068340726, 19394988068340726, 19394988068340726, 65030366327297910, 55411643073430518, 55411643073430518, 116328985143367542,
 29762235844559862, 29762235844559862, 106710457531171830, 65030366327297910, 29762235844559862, 29762235844559862, 55411643073430518, 29762235844559862, 55361558805480438, 10475169520583670, 32918315252614134, 29712151576609782,
 10475169520583670, 10475169520583670, 32918315252614134, 29712151576609782, 10475169520583670, 10475169520583670, 10475169520583670, 54660281233343478, 115577537856455670, 29011167514756086, 29011167514756086, 105959095738860534,
 64278723350938614, 29011167514756086, 29011167514756086, 54660281233343478, 29011167514756086, 115737220254357366, 106309685614511094, 106309685614511094, 106309685614511094, 65831714614499190, 55010871108994038, 55010871108994038,
 55010871108994038, 30563779821208566, 106259601346561014, 10074691066430454, 10074691066430454, 58166950517048310, 54960786841043958, 10074691066430454, 10074691066430454, 10074691066430454, 29011167514756086, 105959095738860534,
 64278723350938614, 29011167514756086, 29011167514756086, 54660281233343478, 29011167514756086, 105959095738860534, 64278723350938614, 29011167514756086, 29011167514756086, 54660281233343478, 29011167514756086, 65030366327297910,
 55010871108994038, 55010871108994038, 55010871108994038, 29762235844559862, 54960786841043958, 10074691066430454, 10074691066430454, 10074691066430454, 29011167514756086, 54660281233343478, 29011167514756086, 54660281233343478,
 29011167514756086, 29011167514756086, 64979303761503222, 58566951954285558, 32917544725414902, 39329896532632566, 32917544725414902, 109865766412026870, 32917544725414902, 39329896532632566, 32917544725414902, 58566951954285558,
 32917544725414902, 57865674382148598, 32216560663561206, 38628912470778870, 32216560663561206, 109164488887665654, 32216560663561206, 38628912470778870, 32216560663561206, 57865674382148598, 32216560663561206, 109515078763316214,
 106308915087311862, 10124004807181302, 10124004807181302, 58216264257799158, 55010100581794806, 10124004807181302, 10124004807181302, 10124004807181302, 115877346302583798, 109464994495366134, 109464994495366134, 58166179989849078,
 64578531797066742, 58166179989849078, 58166179989849078, 10224197798290422]

def witnesses_7 : List Nat :=
[32216560663561206, 109164488887665654, 32216560663561206, 38628912470778870, 32216560663561206, 57865674382148598, 32216560663561206, 109164488887665654, 32216560663561206, 38628912470778870, 32216560663561206, 57865674382148598,
 32216560663561206, 58216264257799158, 55010100581794806, 10124004807181302, 10124004807181302, 10124004807181302, 64578531797066742, 58166179989849078, 58166179989849078, 10224197798290422, 32216560663561206, 57865674382148598,
 32216560663561206, 57865674382148598, 32216560663561206, 32216560663561206, 58565654770799094, 20091348966999030, 39328697851159542, 32916345362764278, 20091348966999030, 20091348966999030, 39328697851159542, 32916345362764278,
 20091348966999030, 20091348966999030, 115725479078708214, 29159108737008630, 29159108737008630, 106107036961113078, 64426664573191158, 29159108737008630, 29159108737008630, 54808222455596022, 29159108737008630, 38727539952280566,
 32315188145062902, 109263116369167350, 32315188145062902, 38727539952280566, 32315188145062902, 57964301863650294, 32315188145062902, 109463795131969014, 19690870512845814, 19690870512845814, 64577333115593718, 58164980627198454,
 19690870512845814, 19690870512845814, 109263116369167350, 32315188145062902, 38727539952280566, 32315188145062902, 57964301863650294, 32315188145062902, 64426664573191158, 29159108737008630, 29159108737008630, 54808222455596022,
 29159108737008630, 38727539952280566, 32315188145062902, 57964301863650294, 32315188145062902, 58164980627198454, 19690870512845814, 19690870512845814, 57964301863650294, 32315188145062902, 32315188145062902, 65030366327291430,
 106309685614511094, 106309685614511094, 106309685614511094, 65831714614499190, 55010871108994038, 55010871108994038, 55010871108994038, 30563779821208566, 106259601346561014, 10074691066430454, 10074691066430454, 58166950517048310,
 54960786841043958, 10074691066430454, 10074691066430454, 10074691066430454, 29011167514756086, 105959095738860534, 64278723350938614, 29011167514756086, 29011167514756086, 54660281233343478, 29011167514756086, 105959095738860534,
 64278723350938614, 29011167514756086, 29011167514756086, 54660281233343478, 29011167514756086, 65030366327297910, 55010871108994038, 55010871108994038, 55010871108994038, 29762235844559862, 54960786841043958, 10074691066430454,
 10074691066430454, 10074691066430454, 29011167514756086, 54660281233343478, 29011167514756086, 54660281233343478, 29011167514756086, 29011167514756086, 115877346302583798, 109464994495366134, 109464994495366134, 58166179989849078,
 64578531797066742, 58166179989849078, 58166179989849078, 10224197798290422, 32216560663561206, 109164488887665654, 32216560663561206, 38628912470778870, 32216560663561206, 57865674382148598, 32216560663561206, 109164488887665654,
 32216560663561206, 38628912470778870, 32216560663561206, 57865674382148598, 32216560663561206, 58216264257799158, 55010100581794806, 10124004807181302, 10124004807181302, 10124004807181302, 64578531797066742, 58166179989849078,
 58166179989849078, 10224197798290422, 32216560663561206, 57865674382148598, 32216560663561206, 57865674382148598, 32216560663561206, 32216560663561206, 109463795131969014, 19690870512845814, 19690870512845814, 64577333115593718,
 58164980627198454, 19690870512845814, 19690870512845814, 109263116369167350, 32315188145062902, 38727539952280566, 32315188145062902, 57964301863650294, 32315188145062902, 64426664573191158, 29159108737008630, 29159108737008630,
 54808222455596022, 29159108737008630, 38727539952280566, 32315188145062902, 57964301863650294, 32315188145062902, 58164980627198454, 19690870512845814, 19690870512845814, 57964301863650294, 32315188145062902, 32315188145062902,
 109263116369167350, 32315188145062902, 38727539952280566, 32315188145062902, 57964301863650294, 32315188145062902, 64426664573191158, 29159108737008630, 29159108737008630, 54808222455596022, 29159108737008630, 38727539952280566,
 32315188145062902, 57964301863650294, 32315188145062902, 58164980627198454, 19690870512845814, 19690870512845814, 57964301863650294, 32315188145062902, 32315188145062902, 65030366327297910, 55010871108994038, 55010871108994038,
 55010871108994038, 29762235844559862, 54960786841043958, 10074691066430454, 10074691066430454, 10074691066430454, 29011167514756086, 54660281233343478, 29011167514756086, 54660281233343478, 29011167514756086, 29011167514756086,
 64578531797066742, 58166179989849078, 58166179989849078, 10224197798290422, 32216560663561206, 57865674382148598, 32216560663561206, 57865674382148598, 32216560663561206, 32216560663561206, 58164980627198454, 19690870512845814,
 19690870512845814, 57964301863650294, 32315188145062902, 32315188145062902, 57964301863650294, 32315188145062902, 32315188145062902, 32315188145062902, 77959958332962678, 58722904040011638, 55516728324519798, 58722904040011638,
 55516728324519798, 10630069942838262, 110021522856081270, 106815347140589430]

def witnesses_8 : List Nat :=
[10630069942838262, 10630069942838262, 58722904040011638, 55516728324519798, 10630069942838262, 10630069942838262, 10630069942838262, 58622711048902518, 55416339602252790, 58622711048902518, 16942228758946806, 10529876951729142,
 109921329864972150, 16942228758946806, 10529876951729142, 10529876951729142, 58622711048902518, 16942228758946806, 10529876951729142, 10529876951729142, 10529876951729142, 55366255334302710, 20098308167001078, 16892144490996726,
 10479817138988022, 20098308167001078, 16892144490996726, 10479817138988022, 10479817138988022, 20098308167001078, 16892144490996726, 10479817138988022, 10479817138988022, 10479817138988022, 154206634568841078, 54815181655598070,
 54815181655598070, 109921329864972150, 106113996161115126, 106113996161115126, 106113996161115126, 58622711048902518, 54815181655598070, 54815181655598070, 54815181655598070, 10529876951729142, 54765097387647990, 9879001613034486,
 109270075569169398, 106063911893165046, 9879001613034486, 9879001613034486, 57971261063652342, 54765097387647990, 9879001613034486, 9879001613034486, 9879001613034486, 54664928851747830, 109169882578060278, 16191160429143030,
 105963743357264886, 16191160429143030, 57871068072543222, 16191160429143030, 54664928851747830, 16191160429143030, 16191160429143030, 109326433956747126, 106113996161115126, 106113996161115126, 106113996161115126, 59424059336103798,
 54815181655598070, 54815181655598070, 54815181655598070, 11331420928377846, 106063911893165046, 9879001613034486, 9879001613034486, 57971261063652342, 54765097387647990, 9879001613034486, 9879001613034486, 9879001613034486,
 105963743357264886, 16191160429143030, 57871068072543222, 16191160429143030, 54664928851747830, 16191160429143030, 16191160429143030, 16191160429143030, 57871068072543222, 16191160429143030, 54664928851747830, 16191160429143030,
 16191160429143030, 58622711048902518, 54815181655598070, 54815181655598070, 54815181655598070, 10529876951729142, 54765097387647990, 9879001613034486, 9879001613034486, 9879001613034486, 54664928851747830, 16191160429143030,
 16191160429143030, 16191160429143030, 16191160429143030, 16191160429143030, 77858200208480118, 55414969053139446, 65033497346512758, 16940663249339382, 55414969053139446, 116332116162582390, 16940663249339382, 106713587869209078,
 16940663249339382, 65033497346512758, 16940663249339382, 55414969053139446, 16940663249339382, 16940663249339382, 55364884785189366, 20096742657393654, 16890578981389302, 10478251629380598, 20096742657393654, 16890578981389302,
 10478251629380598, 10478251629380598, 20096742657393654, 16890578981389302, 10478251629380598, 10478251629380598, 10478251629380598, 154205069059233654, 54813616145990646, 54813616145990646, 116332116162582390, 106112430651507702,
 106112430651507702, 106112430651507702, 65033497346512758, 54813616145990646, 54813616145990646, 54813616145990646, 16940663249339382, 54763531878040566, 9877436103427062, 109268510059561974, 106062346383557622, 9877436103427062,
 9877436103427062, 57969695554044918, 54763531878040566, 9877436103427062, 9877436103427062, 9877436103427062, 54663363342140406, 115580668875670518, 16189594919535606, 105962177847657462, 16189594919535606, 64281854370153462,
 16189594919535606, 54663363342140406, 16189594919535606, 16189594919535606, 115737220254357366, 106112430651507702, 106112430651507702, 106112430651507702, 65834845633714038, 54813616145990646, 54813616145990646, 54813616145990646,
 17742207225988086, 106062346383557622, 9877436103427062, 9877436103427062, 57969695554044918, 54763531878040566, 9877436103427062, 9877436103427062, 9877436103427062, 105962177847657462, 16189594919535606, 64281854370153462,
 16189594919535606, 54663363342140406, 16189594919535606, 16189594919535606, 16189594919535606, 64281854370153462, 16189594919535606, 54663363342140406, 16189594919535606, 16189594919535606, 65033497346512758, 54813616145990646,
 54813616145990646, 54813616145990646, 16940663249339382, 54763531878040566, 9877436103427062, 9877436103427062, 9877436103427062, 54663363342140406, 16189594919535606, 16189594919535606, 16189594919535606, 16189594919535606,
 16189594919535606, 77807137642685430, 20095972130194422, 64982434780718070, 58570277933994486, 20095972130194422, 116281249238459382, 109868896750064118, 20095972130194422, 20095972130194422, 64982434780718070, 58570277933994486,
 20095972130194422, 20095972130194422, 58019009294795766, 54812845618791414, 9926749844177910, 109317823800312822, 106111660124308470, 9926749844177910, 9926749844177910, 58019009294795766, 54812845618791414, 9926749844177910,
 9926749844177910, 9926749844177910, 64381276834063350, 57968925026845686, 109267739532362742, 115680091339580406, 109267739532362742, 109267739532362742, 57968925026845686, 64381276834063350, 57968925026845686, 57968925026845686,
 20095972130194422, 57868756490945526, 19394988068340726, 115579922803680246]

def witnesses_9 : List Nat :=
[109167570996462582, 19394988068340726, 19394988068340726, 64281108298163190, 57868756490945526, 19394988068340726, 19394988068340726, 109317823800312822, 106111660124308470, 9926749844177910, 9926749844177910, 58019009294795766,
 54812845618791414, 9926749844177910, 9926749844177910, 9926749844177910, 115680091339580406, 109267739532362742, 109267739532362742, 57968925026845686, 64381276834063350, 57968925026845686, 57968925026845686, 20897516106843126,
 109167570996462582, 19394988068340726, 19394988068340726, 64281108298163190, 57868756490945526, 19394988068340726, 19394988068340726, 19394988068340726, 19394988068340726, 64281108298163190, 57868756490945526, 19394988068340726,
 19394988068340726, 58019009294795766, 54812845618791414, 9926749844177910, 9926749844177910, 9926749844177910, 64381276834063350, 57968925026845686, 57968925026845686, 20095972130194422, 57868756490945526, 19394988068340726,
 19394988068340726, 19394988068340726, 19394988068340726, 19394988068340726, 65030366327297910, 55411643073430518, 55411643073430518, 116328985143367542, 29762235844559862, 29762235844559862, 106710457531171830, 65030366327297910,
 29762235844559862, 29762235844559862, 55411643073430518, 29762235844559862, 55361558805480438, 10475462983091190, 32918315252614134, 29712151576609782, 10475462983091190, 10475462983091190, 32918315252614134, 29712151576609782,
 10475462983091190, 10475462983091190, 10475462983091190, 54660574695850998, 115577537856455670, 29011167514756086, 29011167514756086, 105959389201368054, 64278723350938614, 29011167514756086, 29011167514756086, 54660574695850998,
 29011167514756086, 115737220254357366, 106309685614511094, 106309685614511094, 106309685614511094, 65831714614499190, 55010871108994038, 55010871108994038, 55010871108994038, 30563779821208566, 106259601346561014, 10074691066430454,
 10074691066430454, 58166950517048310, 54960786841043958, 10074691066430454, 10074691066430454, 10074691066430454, 29011167514756086, 105959389201368054, 64278723350938614, 29011167514756086, 29011167514756086, 54660574695850998,
 29011167514756086, 105959389201368054, 64278723350938614, 29011167514756086, 29011167514756086, 54660574695850998, 29011167514756086, 65030366327297910, 55010871108994038, 55010871108994038, 55010871108994038, 29762235844559862,
 54960786841043958, 10074691066430454, 10074691066430454, 10074691066430454, 29011167514756086, 54660574695850998, 29011167514756086, 54660574695850998, 29011167514756086, 29011167514756086, 64979303761503222, 58566951954285558,
 32917544725414902, 39329896532632566, 32917544725414902, 109865766412026870, 32917544725414902, 39329896532632566, 32917544725414902, 58566951954285558, 32917544725414902, 57865967844656118, 32216560663561206, 38628912470778870,
 32216560663561206, 109164782350173174, 32216560663561206, 38628912470778870, 32216560663561206, 57865967844656118, 32216560663561206, 109515078763316214, 106308915087311862, 10124004807181302, 10124004807181302, 58216264257799158,
 55010100581794806, 10124004807181302, 10124004807181302, 10124004807181302, 115877346302583798, 109464994495366134, 109464994495366134, 58166179989849078, 64578531797066742, 58166179989849078, 58166179989849078, 10224197798290422,
 32216560663561206, 109164782350173174, 32216560663561206, 38628912470778870, 32216560663561206, 57865967844656118, 32216560663561206, 109164782350173174, 32216560663561206, 38628912470778870, 32216560663561206, 57865967844656118,
 32216560663561206, 58216264257799158, 55010100581794806, 10124004807181302, 10124004807181302, 10124004807181302, 64578531797066742, 58166179989849078, 58166179989849078, 10224197798290422, 32216560663561206, 57865967844656118,
 32216560663561206, 57865967844656118, 32216560663561206, 32216560663561206, 58565410899887094, 20091642429506550, 39328355478234102, 32916003671016438, 20091642429506550, 20091642429506550, 39328355478234102, 32916003671016438,
 20091642429506550, 20091642429506550, 115725479078708214, 29159108737008630, 29159108737008630, 106107330423620598, 64426664573191158, 29159108737008630, 29159108737008630, 54808515918103542, 29159108737008630, 38727539952280566,
 32315188145062902, 109263409831674870, 32315188145062902, 38727539952280566, 32315188145062902, 57964595326157814, 32315188145062902, 109463453440967670, 19690870512845814, 19690870512845814, 64576990742668278, 58164638935450614,
 19690870512845814, 19690870512845814, 109263409831674870, 32315188145062902, 38727539952280566, 32315188145062902, 57964595326157814, 32315188145062902, 64426664573191158, 29159108737008630, 29159108737008630, 54808515918103542,
 29159108737008630, 38727539952280566, 32315188145062902, 57964595326157814, 32315188145062902, 58164638935450614, 19690870512845814, 19690870512845814, 57964595326157814, 32315188145062902, 32315188145062902, 65030366327291430,
 106309685614511094, 106309685614511094, 106309685614511094, 65831714614499190]

def witnesses_10 : List Nat :=
[55010871108994038, 55010871108994038, 55010871108994038, 30563779821208566, 106259601346561014, 10074691066430454, 10074691066430454, 58166950517048310, 54960786841043958, 10074691066430454, 10074691066430454, 10074691066430454,
 29011167514756086, 105959389201368054, 64278723350938614, 29011167514756086, 29011167514756086, 54660574695850998, 29011167514756086, 105959389201368054, 64278723350938614, 29011167514756086, 29011167514756086, 54660574695850998,
 29011167514756086, 65030366327297910, 55010871108994038, 55010871108994038, 55010871108994038, 29762235844559862, 54960786841043958, 10074691066430454, 10074691066430454, 10074691066430454, 29011167514756086, 54660574695850998,
 29011167514756086, 54660574695850998, 29011167514756086, 29011167514756086, 115877346302583798, 109464994495366134, 109464994495366134, 58166179989849078, 64578531797066742, 58166179989849078, 58166179989849078, 10224197798290422,
 32216560663561206, 109164782350173174, 32216560663561206, 38628912470778870, 32216560663561206, 57865967844656118, 32216560663561206, 109164782350173174, 32216560663561206, 38628912470778870, 32216560663561206, 57865967844656118,
 32216560663561206, 58216264257799158, 55010100581794806, 10124004807181302, 10124004807181302, 10124004807181302, 64578531797066742, 58166179989849078, 58166179989849078, 10224197798290422, 32216560663561206, 57865967844656118,
 32216560663561206, 57865967844656118, 32216560663561206, 32216560663561206, 109463453440967670, 19690870512845814, 19690870512845814, 64576990742668278, 58164638935450614, 19690870512845814, 19690870512845814, 109263409831674870,
 32315188145062902, 38727539952280566, 32315188145062902, 57964595326157814, 32315188145062902, 64426664573191158, 29159108737008630, 29159108737008630, 54808515918103542, 29159108737008630, 38727539952280566, 32315188145062902,
 57964595326157814, 32315188145062902, 58164638935450614, 19690870512845814, 19690870512845814, 57964595326157814, 32315188145062902, 32315188145062902, 109263409831674870, 32315188145062902, 38727539952280566, 32315188145062902,
 57964595326157814, 32315188145062902, 64426664573191158, 29159108737008630, 29159108737008630, 54808515918103542, 29159108737008630, 38727539952280566, 32315188145062902, 57964595326157814, 32315188145062902, 58164638935450614,
 19690870512845814, 19690870512845814, 57964595326157814, 32315188145062902, 32315188145062902, 65030366327297910, 55010871108994038, 55010871108994038, 55010871108994038, 29762235844559862, 54960786841043958, 10074691066430454,
 10074691066430454, 10074691066430454, 29011167514756086, 54660574695850998, 29011167514756086, 54660574695850998, 29011167514756086, 29011167514756086, 64578531797066742, 58166179989849078, 58166179989849078, 10224197798290422,
 32216560663561206, 57865967844656118, 32216560663561206, 57865967844656118, 32216560663561206, 32216560663561206, 58164638935450614, 19690870512845814, 19690870512845814, 57964595326157814, 32315188145062902, 32315188145062902,
 57964595326157814, 32315188145062902, 32315188145062902, 32315188145062902, 129258577149032310, 110021522856081270, 106815347140589430, 110021522856081270, 106815347140589430, 10630069942838262, 110021522856081270, 106815347140589430,
 10630069942838262, 10630069942838262, 59524252327212918, 56318076611721078, 10630069942838262, 10630069942838262, 10630069942838262, 109921329864972150, 55416339602252790, 109921329864972150, 16942228758946806, 10529876951729142,
 109921329864972150, 16942228758946806, 10529876951729142, 10529876951729142, 59424059336103798, 16942228758946806, 10529876951729142, 10529876951729142, 10529876951729142, 129108288226719606, 20098308167001078, 116283585364752246,
 58572419010307062, 20098308167001078, 116283585364752246, 109871233468048374, 20098308167001078, 20098308167001078, 65786314835883894, 58572419010307062, 20098308167001078, 20098308167001078, 154206634568841078, 54815181655598070,
 54815181655598070, 109921329864972150, 106113996161115126, 106113996161115126, 106113996161115126, 59424059336103798, 54815181655598070, 54815181655598070, 54815181655598070, 10529876951729142, 154156538261403510, 57971261063652342,
 109270075569169398, 116283585364752246, 109270075569169398, 109270075569169398, 57971261063652342, 65786314835883894, 57971261063652342, 57971261063652342, 20098308167001078, 57871068072543222, 109169882578060278, 115582234385277942,
 109169882578060278, 109169882578060278, 57871068072543222, 64283419879760886, 57871068072543222, 57871068072543222, 20098308167001078, 109326433956747126, 106113996161115126, 106113996161115126, 106113996161115126, 59424059336103798,
 54815181655598070, 54815181655598070, 54815181655598070, 11331420928377846, 128513393070962550, 109270075569169398, 109270075569169398, 57971261063652342, 65786314835883894, 57971261063652342, 57971261063652342, 20899852143649782,
 109169882578060278, 109169882578060278, 57871068072543222, 64283419879760886]

def witnesses_11 : List Nat :=
[57871068072543222, 57871068072543222, 20899852143649782, 109169882578060278, 57871068072543222, 64283419879760886, 57871068072543222, 57871068072543222, 20899852143649782, 58040143575865206, 54815181655598070, 54815181655598070,
 54815181655598070, 10529876951729142, 77227102690080630, 57971261063652342, 57971261063652342, 20098308167001078, 57871068072543222, 57871068072543222, 20098308167001078, 57871068072543222, 20098308167001078, 19403219267666934,
 129156819024549750, 106713587869209078, 116332116162582390, 16940663249339382, 106713587869209078, 116332116162582390, 16940663249339382, 106713587869209078, 16940663249339382, 65834845633714038, 16940663249339382, 10828889662981110,
 16940663249339382, 16940663249339382, 77807908169884662, 20096742657393654, 64983205307917302, 109869667277263350, 20096742657393654, 116282019765658614, 109869667277263350, 20096742657393654, 20096742657393654, 64983205307917302,
 77807908169884662, 20096742657393654, 20096742657393654, 154205069059233654, 54813616145990646, 54813616145990646, 116332116162582390, 106112430651507702, 106112430651507702, 106112430651507702, 65834845633714038, 54813616145990646,
 54813616145990646, 54813616145990646, 16940663249339382, 64382047361262582, 57969695554044918, 109268510059561974, 115680861866779638, 109268510059561974, 109268510059561974, 57969695554044918, 64382047361262582, 57969695554044918,
 57969695554044918, 20096742657393654, 154054778989276662, 115580668875670518, 115580668875670518, 128405371737637878, 115580668875670518, 64281854370153462, 64281854370153462, 77106557232120822, 64281854370153462, 20096742657393654,
 115737220254357366, 106112430651507702, 106112430651507702, 106112430651507702, 65834845633714038, 54813616145990646, 54813616145990646, 54813616145990646, 17742207225988086, 115680861866779638, 109268510059561974, 109268510059561974,
 57969695554044918, 64382047361262582, 57969695554044918, 57969695554044918, 20898286634042358, 128405371737637878, 115580668875670518, 64281854370153462, 64281854370153462, 77106557232120822, 64281854370153462, 20898286634042358,
 115580668875670518, 64281854370153462, 64281854370153462, 77106557232120822, 64281854370153462, 20898286634042358, 64450929873475446, 54813616145990646, 54813616145990646, 54813616145990646, 16940663249339382, 64382047361262582,
 57969695554044918, 57969695554044918, 20096742657393654, 77106557232120822, 64281854370153462, 20096742657393654, 64281854370153462, 20096742657393654, 38638709179712502, 155106022660061046, 20446634619003894, 116631911816755062,
 58920745462309878, 20446634619003894, 116631911816755062, 110219559920051190, 20446634619003894, 20446634619003894, 66134641287886710, 58920745462309878, 20446634619003894, 20446634619003894, 58019009294795766, 64431361102013430,
 58019009294795766, 109317823800312822, 115730175607530486, 109317823800312822, 109317823800312822, 58019009294795766, 64431361102013430, 58019009294795766, 58019009294795766, 20146056398144502, 116431526587004790, 58720360232559606,
 20246249389253622, 116431526587004790, 110019174690300918, 20246249389253622, 20246249389253622, 65934256058136438, 58720360232559606, 20246249389253622, 20246249389253622, 109918981018014198, 20146056398144502, 116331333506409462,
 109918981018014198, 20146056398144502, 20146056398144502, 65032519048668150, 77857221910635510, 20146056398144502, 20146056398144502, 109317823800312822, 115730175607530486, 109317823800312822, 109317823800312822, 58019009294795766,
 64431361102013430, 58019009294795766, 58019009294795766, 20947600374793206, 116037016660998006, 110820718666949622, 21047793365902326, 21047793365902326, 65934256058136438, 59521904161432566, 21047793365902326, 21047793365902326,
 110720524993916406, 20947600374793206, 20947600374793206, 65834062977541110, 59421710489145846, 20947600374793206, 20947600374793206, 109317823800312822, 58019009294795766, 64431361102013430, 58019009294795766, 58019009294795766,
 20947600374793206, 58019009294795766, 64431361102013430, 58019009294795766, 58019009294795766, 20146056398144502, 64750726280116086, 58720360232559606, 20246249389253622, 20246249389253622, 77857221910635510, 20146056398144502,
 20146056398144502, 58019009294795766, 20146056398144502, 32375864104354806, 116328985143367542, 55411643073430518, 55411643073430518, 116328985143367542, 29762235844559862, 29762235844559862, 106710457531171830, 65831714614499190,
 29762235844559862, 29762235844559862, 55411643073430518, 29762235844559862, 64980074288702454, 58567722481484790, 32918315252614134, 39330667059831798, 32918315252614134, 109866536939226102, 32918315252614134, 39330667059831798,
 32918315252614134, 58567722481484790, 32918315252614134, 154051648651985910, 115577537856455670, 115577537856455670, 128402241470890998, 115577537856455670, 64278723350938614, 64278723350938614, 77103426965373942, 64278723350938614,
 32918315252614134, 115737220254357366, 106309685614511094, 106309685614511094]

def witnesses_12 : List Nat :=
[106309685614511094, 65831714614499190, 55010871108994038, 55010871108994038, 55010871108994038, 30563779821208566, 115878116829783030, 109465765022565366, 109465765022565366, 58166950517048310, 64579302324265974, 58166950517048310,
 58166950517048310, 33719859229262838, 128402241470890998, 115577537856455670, 64278723350938614, 64278723350938614, 77103426965373942, 64278723350938614, 33719859229262838, 115577537856455670, 64278723350938614, 64278723350938614,
 77103426965373942, 64278723350938614, 33719859229262838, 64450929873475446, 55010871108994038, 55010871108994038, 55010871108994038, 29762235844559862, 64579302324265974, 58166950517048310, 58166950517048310, 32918315252614134,
 77103426965373942, 64278723350938614, 32918315252614134, 64278723350938614, 32918315252614134, 38638709179712502, 154902506411095926, 58717229213344758, 33067821984474102, 129253099182225270, 33067821984474102, 110016043671086070,
 33067821984474102, 78755828653356918, 33067821984474102, 58717229213344758, 33067821984474102, 58617036222235638, 32967628993364982, 39379980800582646, 32967628993364982, 109915850679976950, 32967628993364982, 39379980800582646,
 32967628993364982, 58617036222235638, 32967628993364982, 109515078763316214, 115927430570533878, 109515078763316214, 109515078763316214, 58216264257799158, 64628616065016822, 58216264257799158, 58216264257799158, 33769172970013686,
 116037016660998006, 109615271754425334, 109615271754425334, 58316457248908278, 78755828653356918, 58316457248908278, 58316457248908278, 33869365961122806, 109515078763316214, 109515078763316214, 58216264257799158, 64628616065016822,
 58216264257799158, 58216264257799158, 33769172970013686, 110717394656625654, 33769172970013686, 40181524777231350, 33769172970013686, 59418580151108598, 33769172970013686, 58216264257799158, 64628616065016822, 58216264257799158,
 58216264257799158, 32967628993364982, 64750726280116086, 58316457248908278, 58316457248908278, 33067821984474102, 58216264257799158, 58216264257799158, 32967628993364982, 58617036222235638, 32967628993364982, 32375864104354806,
 154800747091939830, 39378415290975222, 39378415290975222, 129151339839554550, 116326636977587190, 39378415290975222, 39378415290975222, 77852525381813238, 65027822519845878, 39378415290975222, 115725479078708214, 115725479078708214,
 128550182693143542, 115725479078708214, 64426664573191158, 64426664573191158, 77251368187626486, 64426664573191158, 40179959267623926, 116026058052035574, 109613706244817910, 109613706244817910, 58314891739300854, 64727243546518518,
 58314891739300854, 58314891739300854, 21043096837080054, 128750567922893814, 115925865060926454, 64627050555409398, 64627050555409398, 77451753417376758, 64627050555409398, 40179959267623926, 115725479078708214, 64426664573191158,
 64426664573191158, 77251368187626486, 64426664573191158, 40179959267623926, 64426664573191158, 64426664573191158, 77251368187626486, 64426664573191158, 39378415290975222, 64727243546518518, 58314891739300854, 58314891739300854,
 20241552860431350, 77451753417376758, 64627050555409398, 39378415290975222, 64426664573191158, 39378415290975222, 32375864104354806, 65030366327291430, 106309685614511094, 106309685614511094, 106309685614511094, 65831714614499190,
 55010871108994038, 55010871108994038, 55010871108994038, 30563779821208566, 115878116829783030, 109465765022565366, 109465765022565366, 58166950517048310, 64579302324265974, 58166950517048310, 58166950517048310, 33719859229262838,
 128402241470890998, 115577537856455670, 64278723350938614, 64278723350938614, 77103426965373942, 64278723350938614, 33719859229262838, 115577537856455670, 64278723350938614, 64278723350938614, 77103426965373942, 64278723350938614,
 33719859229262838, 64450929873475446, 55010871108994038, 55010871108994038, 55010871108994038, 29762235844559862, 64579302324265974, 58166950517048310, 58166950517048310, 32918315252614134, 77103426965373942, 64278723350938614,
 32918315252614134, 64278723350938614, 32918315252614134, 38651233304347638, 115877346302583798, 109615271754425334, 109615271754425334, 58316457248908278, 78755828653356918, 58316457248908278, 58316457248908278, 33869365961122806,
 109515078763316214, 109515078763316214, 58216264257799158, 64628616065016822, 58216264257799158, 58216264257799158, 33769172970013686, 110717394656625654, 33769172970013686, 40181524777231350, 33769172970013686, 59418580151108598,
 33769172970013686, 58216264257799158, 64628616065016822, 58216264257799158, 58216264257799158, 32967628993364982, 64750726280116086, 58316457248908278, 58316457248908278, 33067821984474102, 58216264257799158, 58216264257799158,
 32967628993364982, 58617036222235638, 32967628993364982, 32388388228989942, 128750567922893814, 115925865060926454, 64627050555409398, 64627050555409398, 77451753417376758, 64627050555409398, 40179959267623926, 115725479078708214,
 64426664573191158, 64426664573191158, 77251368187626486, 64426664573191158]

def witnesses_13 : List Nat :=
[40179959267623926, 64426664573191158, 64426664573191158, 77251368187626486, 64426664573191158, 39378415290975222, 64727243546518518, 58314891739300854, 58314891739300854, 20241552860431350, 77451753417376758, 64627050555409398,
 39378415290975222, 64426664573191158, 39378415290975222, 32388388228989942, 115725479078708214, 64426664573191158, 64426664573191158, 77251368187626486, 64426664573191158, 40179959267623926, 64426664573191158, 64426664573191158,
 77251368187626486, 64426664573191158, 39378415290975222, 64727243546518518, 58314891739300854, 58314891739300854, 20241552860431350, 77451753417376758, 64627050555409398, 39378415290975222, 64426664573191158, 39378415290975222,
 32388388228989942, 77959958332962678, 58722904040011638, 55516728324519798, 58722904040011638, 55516728324519798, 10630265632285686, 33079758849570678, 29873583134078838, 10630265632285686, 10630265632285686, 58722904040011638,
 55516728324519798, 10630265632285686, 10630265632285686, 10630265632285686, 58622711048902518, 55416535243924470, 58622711048902518, 16942424448394230, 10530072641176566, 20154862244026230, 16942424448394230, 10530072641176566,
 10530072641176566, 58622711048902518, 16942424448394230, 10530072641176566, 10530072641176566, 10530072641176566, 77809669410649974, 20098503856448502, 64984966548682614, 58572614651978742, 20098503856448502, 39341821358241654,
 109871429157495798, 20098503856448502, 20098503856448502, 64984966548682614, 58572614651978742, 20098503856448502, 20098503856448502, 58622711048902518, 54815377345045494, 54815377345045494, 20154862244026230, 16942424448394230,
 10530072641176566, 10530072641176566, 58622711048902518, 54815377345045494, 54815377345045494, 54815377345045494, 10530072641176566, 64984966548682614, 57971456753099766, 20098503856448502, 39341821358241654, 109871429157495798,
 20098503856448502, 57971456753099766, 64984966548682614, 57971456753099766, 57971456753099766, 20098503856448502, 57871263761990646, 20098503856448502, 16942424448394230, 109871429157495798, 20098503856448502, 57871263761990646,
 64283615569208310, 57871263761990646, 57871263761990646, 20098503856448502, 58040143575858726, 29172232154604534, 9935176732951542, 9935176732951542, 58027815140677494, 54815377345045494, 54815377345045494, 54815377345045494,
 9935176732951542, 29122147886654454, 32328311562658806, 109276533249270774, 57971456753099766, 77214774254892918, 57971456753099766, 57971456753099766, 32328311562658806, 32228118571549686, 19403414957114358, 57871263761990646,
 64283615569208310, 57871263761990646, 57871263761990646, 19403414957114358, 19403414957114358, 57871263761990646, 64283615569208310, 57871263761990646, 57871263761990646, 19403414957114358, 58622711048902518, 54815377345045494,
 54815377345045494, 54815377345045494, 10530072641176566, 64984966548682614, 57971456753099766, 57971456753099766, 20098503856448502, 57871263761990646, 57871263761990646, 20098503856448502, 57871263761990646, 20098503856448502,
 19403414957114358, 77858200208480118, 55414969053139446, 65033497346512758, 16940858938786806, 55414969053139446, 39390352156071798, 16940858938786806, 106713783557910006, 16940858938786806, 65033497346512758, 16940858938786806,
 55414969053139446, 16940858938786806, 16940858938786806, 77808103811556342, 20096938346841078, 64983400949588982, 58571048461193718, 20096938346841078, 116282215455106038, 109869862965964278, 20096938346841078, 20096938346841078,
 64983400949588982, 58571048461193718, 20096938346841078, 20096938346841078, 65033497346512758, 54813811835438070, 54813811835438070, 39390352156071798, 16940858938786806, 106713783557910006, 16940858938786806, 65033497346512758,
 54813811835438070, 54813811835438070, 54813811835438070, 16940858938786806, 64382243050710006, 57969891243492342, 20096938346841078, 116282215455106038, 109869862965964278, 20096938346841078, 57969891243492342, 64382243050710006,
 57969891243492342, 57969891243492342, 20096938346841078, 154054974678724086, 20096938346841078, 116282215455106038, 109869862965964278, 20096938346841078, 64282050059600886, 64282050059600886, 77106752921568246, 64282050059600886,
 20096938346841078, 64450929873468966, 29170666644997110, 29170666644997110, 106118888331609078, 64438601438287734, 54813811835438070, 54813811835438070, 54813811835438070, 29170666644997110, 38739097860269046, 32326746053051382,
 109274967739663350, 57969891243492342, 64382243050710006, 57969891243492342, 57969891243492342, 32326746053051382, 128411829417739254, 115587126555771894, 64282050059600886, 64282050059600886, 77106752921568246, 64282050059600886,
 38638904869159926, 115587126555771894, 64282050059600886, 64282050059600886, 77106752921568246, 64282050059600886, 38638904869159926, 65033497346512758, 54813811835438070, 54813811835438070, 54813811835438070, 16940858938786806,
 64382243050710006, 57969891243492342, 57969891243492342, 20096938346841078]

def witnesses_14 : List Nat :=
[77106752921568246, 64282050059600886, 20096938346841078, 64282050059600886, 20096938346841078, 38638904869159926, 155106218301732726, 20446830308451318, 65333293000685430, 58920941103981558, 20446830308451318, 39690147810244470,
 110219755609498614, 20446830308451318, 20446830308451318, 65333293000685430, 58920941103981558, 20446830308451318, 20446830308451318, 58019204984243190, 64431556791460854, 58019204984243190, 20146252087591926, 116331529195856886,
 109919176706715126, 20146252087591926, 58019204984243190, 64431556791460854, 58019204984243190, 58019204984243190, 20146252087591926, 65132907770935158, 58720555874231286, 20246445078701046, 39489762580494198, 110019370379748342,
 20246445078701046, 20246445078701046, 65132907770935158, 58720555874231286, 20246445078701046, 20246445078701046, 58620362201944566, 20146252087591926, 116331529195856886, 109919176706715126, 20146252087591926, 20146252087591926,
 65032714690339830, 58620362201944566, 20146252087591926, 20146252087591926, 32376059793802230, 38788411601019894, 32376059793802230, 109324281480414198, 58019204984243190, 64431556791460854, 58019204984243190, 58019204984243190,
 32376059793802230, 38738327333069814, 109624860453741558, 19851935152694262, 59522099850879990, 64738397844928374, 59522099850879990, 59522099850879990, 19851935152694262, 109524666780708342, 19751742161585142, 59421906177846774,
 65834258666988534, 59421906177846774, 59421906177846774, 19751742161585142, 109324281480414198, 58019204984243190, 64431556791460854, 58019204984243190, 58019204984243190, 32376059793802230, 58019204984243190, 64431556791460854,
 58019204984243190, 58019204984243190, 20146252087591926, 65132907770935158, 58720555874231286, 20246445078701046, 20246445078701046, 58620362201944566, 20146252087591926, 20146252087591926, 58019204984243190, 20146252087591926,
 32376059793802230, 65030366327297910, 55411838715102198, 55411838715102198, 39390352156071798, 29762431534007286, 29762431534007286, 106710653220619254, 65030366327297910, 29762431534007286, 29762431534007286, 55411838715102198,
 29762431534007286, 64980269930374134, 58567918123156470, 32918510942061558, 39330862749279222, 32918510942061558, 109866732628673526, 32918510942061558, 39330862749279222, 32918510942061558, 58567918123156470, 32918510942061558,
 154051844341433334, 32918510942061558, 39330862749279222, 32918510942061558, 109866732628673526, 64278919040386038, 64278919040386038, 77103622654821366, 64278919040386038, 32918510942061558, 64450929873468966, 29170666644997110,
 29170666644997110, 106118888331609078, 64438601438287734, 55011066798441462, 55011066798441462, 55011066798441462, 29170666644997110, 38739097860269046, 32326746053051382, 109274967739663350, 58167146206495734, 64579498013713398,
 58167146206495734, 58167146206495734, 32326746053051382, 128411829417739254, 115587126555771894, 64278919040386038, 64278919040386038, 77103622654821366, 64278919040386038, 38638904869159926, 115587126555771894, 64278919040386038,
 64278919040386038, 77103622654821366, 64278919040386038, 38638904869159926, 65030366327297910, 55011066798441462, 55011066798441462, 55011066798441462, 29762431534007286, 64579498013713398, 58167146206495734, 58167146206495734,
 32918510942061558, 77103622654821366, 64278919040386038, 32918510942061558, 64278919040386038, 32918510942061558, 38638904869159926, 154902702052767606, 58717424855016438, 33068017673921526, 39489762580494198, 33068017673921526,
 110016239360533494, 33068017673921526, 77954480366155638, 33068017673921526, 58717424855016438, 33068017673921526, 58617231863907318, 32967824682812406, 39380176490030070, 32967824682812406, 109916046369424374, 32967824682812406,
 39380176490030070, 32967824682812406, 58617231863907318, 32967824682812406, 32376059793802230, 38788411601019894, 32376059793802230, 109324281480414198, 58216459947246582, 64628811754464246, 58216459947246582, 58216459947246582,
 32376059793802230, 38738327333069814, 109624860453741558, 19851935152694262, 58316652938355702, 64738397844928374, 58316652938355702, 58316652938355702, 19851935152694262, 109524666780708342, 19751742161585142, 58216459947246582,
 64628811754464246, 58216459947246582, 58216459947246582, 19751742161585142, 109324281480414198, 59418775840556022, 65831127647773686, 59418775840556022, 59418775840556022, 32376059793802230, 58216459947246582, 64628811754464246,
 58216459947246582, 58216459947246582, 32967824682812406, 77954480366155638, 58316652938355702, 58316652938355702, 33068017673921526, 58216459947246582, 58216459947246582, 32967824682812406, 58617231863907318, 32967824682812406,
 32376059793802230, 154800942780640758, 39378610980422646, 39378610980422646, 129151535529001974, 116326832667034614, 39378610980422646, 39378610980422646, 77852721023484918, 65028018161517558, 39378610980422646, 32376059793802230,
 38788411601019894, 32376059793802230, 109324281480414198, 64426860262638582]

def witnesses_15 : List Nat :=
[64426860262638582, 77251563877073910, 64426860262638582, 32376059793802230, 38739097860269046, 109624860453741558, 19851935152694262, 58315087428748278, 64727439235965942, 58315087428748278, 58315087428748278, 19851935152694262,
 109524666780708342, 19751742161585142, 64627246244856822, 64627246244856822, 77451949106824182, 64627246244856822, 19751742161585142, 109324281480414198, 64426860262638582, 64426860262638582, 77251563877073910, 64426860262638582,
 32376059793802230, 64426860262638582, 64426860262638582, 77251563877073910, 64426860262638582, 39378610980422646, 64727439235965942, 58315087428748278, 58315087428748278, 20241748549878774, 77451949106824182, 64627246244856822,
 39378610980422646, 64426860262638582, 39378610980422646, 32376059793802230, 116328985143361062, 55011066798441462, 55011066798441462, 55011066798441462, 58167146206495734, 64579498013713398, 58167146206495734, 58167146206495734,
 64278919040386038, 64278919040386038, 77103622654821366, 64278919040386038, 64278919040386038, 64278919040386038, 77103622654821366, 64278919040386038, 65030366327297910, 55011066798441462, 55011066798441462, 55011066798441462,
 29762431534007286, 64579498013713398, 58167146206495734, 58167146206495734, 32918510942061558, 77103622654821366, 64278919040386038, 32918510942061558, 64278919040386038, 32918510942061558, 58316652938355702, 64578727486514166,
 58316652938355702, 58316652938355702, 58216459947246582, 64628811754464246, 58216459947246582, 58216459947246582, 59418775840556022, 65831127647773686, 59418775840556022, 59418775840556022, 58216459947246582, 64628811754464246,
 58216459947246582, 58216459947246582, 32967824682812406, 77954480366155638, 58316652938355702, 58316652938355702, 33068017673921526, 58216459947246582, 58216459947246582, 32967824682812406, 58617231863907318, 32967824682812406,
 64627246244856822, 64627246244856822, 77451949106824182, 64627246244856822, 64426860262638582, 64426860262638582, 77251563877073910, 64426860262638582, 64426860262638582, 64426860262638582, 77251563877073910, 64426860262638582,
 39378610980422646, 64727439235965942, 58315087428748278, 58315087428748278, 20241748549878774, 77451949106824182, 64627246244856822, 39378610980422646, 64426860262638582, 39378610980422646, 64426860262638582, 64426860262638582,
 77251563877073910, 64426860262638582, 64426860262638582, 64426860262638582, 77251563877073910, 64426860262638582, 39378610980422646, 64727439235965942, 58315087428748278, 58315087428748278, 20241748549878774, 77451949106824182,
 64627246244856822, 39378610980422646, 64426860262638582, 39378610980422646, 65030366327297910, 55011066798441462, 55011066798441462, 55011066798441462, 29762431534007286, 64579498013713398, 58167146206495734, 58167146206495734,
 32918510942061558, 77103622654821366, 64278919040386038, 32918510942061558, 64278919040386038, 32918510942061558, 38638904869159926, 77954480366155638, 58316652938355702, 58316652938355702, 33068017673921526, 58216459947246582,
 58216459947246582, 32967824682812406, 58617231863907318, 32967824682812406, 32376059793802230, 77451949106824182, 64627246244856822, 39378610980422646, 64426860262638582, 39378610980422646, 32376059793802230, 64426860262638582,
 39378610980422646, 32376059793802230]

def witnesses : List Nat := witnesses_0 ++ witnesses_1 ++ witnesses_2 ++ witnesses_3 ++ witnesses_4 ++ witnesses_5 ++ witnesses_6 ++ witnesses_7 ++ witnesses_8 ++ witnesses_9 ++ witnesses_10 ++ witnesses_11 ++ witnesses_12 ++ witnesses_13 ++ witnesses_14 ++ witnesses_15

set_option maxHeartbeats 3200000 in
theorem witnesses_ok : zipAll checkManyScheduleRanks (profilesMany 3 1 3) witnesses = true :=
  by decide +kernel

end E19H3Case5ThreeNear13
end

open Finset
open scoped Classical
open E19H3SmallCases E19H3Case5ManyProfiles E19H3Case5ManyWitness E19H3Case5FarTwo

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro L L3 d ones hsize hlin hcov hMcore hL3 hW b hb hb4 hb3 hd4 c hc hsz t u ht hu hlow hdt hdu hmeet hout hnear q n1 n2 hq hn1 hn2
  have hbudget := exact_deficit_budget L hL3 b hb hb4 hb3 hd4
  change 3 * n1 + 2 * n2 + _ + _ + 2 * q + _ = 18 at hbudget
  have hqhi : q ≤ 3 := by omega
  refine E19H3Case5ManyClose.close_given_tables L hsize hlin hcov hMcore hL3 hW b hb hb4 hb3 hd4
    c hc hsz t u ht hu hlow hdt hdu hmeet ?_
  intro p hp
  change p ∈ profilesMany n1 n2 q at hp
  rw [hn1, hn2] at hp
  rcases show q = 2 ∨ q = 3 by omega with h2 | h3
  · rw [h2] at hp
    obtain ⟨w, hw⟩ := zipAll_exists checkManyScheduleRanks _ _ E19H3Case5ThreeNear12.witnesses_ok hp
    exact ⟨w, checkManySchedule_of_ranks _ _ hw⟩
  · rw [h3] at hp
    obtain ⟨w, hw⟩ := zipAll_exists checkManyScheduleRanks _ _ E19H3Case5ThreeNear13.witnesses_ok hp
    exact ⟨w, checkManySchedule_of_ranks _ _ hw⟩
