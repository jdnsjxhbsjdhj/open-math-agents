import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1
import Mathlib.Data.Nat.BitIndices

/-! Normalized and checked seven-color schedule witnesses. -/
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
private def pow2 (t : ℕ) : ℕ :=
  match t with
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | 4 => 16
  | 5 => 32
  | _ => 64

/-- Bit `t` of natural number `x` is set (uses GMP kernel primitives `div`/`mod`). -/
private def bitOn (x t : ℕ) : Bool := (x / pow2 t) % 2 == 1

/-- Number of bits `< m` set in `x`. -/
private def popcnt (m x : ℕ) : ℕ := (List.range m).countP fun t => bitOn x t

/-- Number of bits `q` with `t < q < m` set in `x`. -/
private def futcnt (m t x : ℕ) : ℕ := (List.range m).countP fun q => decide (t < q) && bitOn x q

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

private def bOn (x t : ℕ) : Bool := Nat.beq (Nat.mod (Nat.div x (pow2 t)) 2) 1

private def popM (m x : ℕ) : ℕ :=
  (if bOn x 0 then 1 else 0) + (if bOn x 1 then 1 else 0) +
  (if bOn x 2 then 1 else 0) + (if bOn x 3 then 1 else 0) +
  (if Nat.ble 5 m && bOn x 4 then 1 else 0) + (if Nat.ble 6 m && bOn x 5 then 1 else 0)

private def futM (m t x : ℕ) : ℕ :=
  (if Nat.ble 1 m && Nat.ble (t + 1) 0 && bOn x 0 then 1 else 0) +
  (if Nat.ble 2 m && Nat.ble (t + 1) 1 && bOn x 1 then 1 else 0) +
  (if Nat.ble 3 m && Nat.ble (t + 1) 2 && bOn x 2 then 1 else 0) +
  (if Nat.ble 4 m && Nat.ble (t + 1) 3 && bOn x 3 then 1 else 0) +
  (if Nat.ble 5 m && Nat.ble (t + 1) 4 && bOn x 4 then 1 else 0) +
  (if Nat.ble 6 m && Nat.ble (t + 1) 5 && bOn x 5 then 1 else 0)

private def checkOneVert (m : ℕ) (sz0 sz1 sz2 sz3 sz4 sz5 deg2 mask need x : ℕ) : Bool :=
  Nat.ble need (popM m x) &&
  (!bOn x 0 || (!bOn mask 0 && Nat.ble (sz0 + (need - 1 - futM m 0 x) + 1) deg2)) &&
  (!bOn x 1 || (!bOn mask 1 && Nat.ble (sz1 + (need - 1 - futM m 1 x) + 1) deg2)) &&
  (!bOn x 2 || (!bOn mask 2 && Nat.ble (sz2 + (need - 1 - futM m 2 x) + 1) deg2)) &&
  (!bOn x 3 || (!bOn mask 3 && Nat.ble (sz3 + (need - 1 - futM m 3 x) + 1) deg2)) &&
  (Nat.ble m 4 || !bOn x 4 || (!bOn mask 4 && Nat.ble (sz4 + (need - 1 - futM m 4 x) + 1) deg2)) &&
  (Nat.ble m 5 || !bOn x 5 || (!bOn mask 5 && Nat.ble (sz5 + (need - 1 - futM m 5 x) + 1) deg2))

private def checkVerts (m sz0 sz1 sz2 sz3 sz4 sz5 : ℕ) : List (ℕ × ℕ × ℕ) → List ℕ → Bool
  | [], [] => true
  | (d, (msk, nd)) :: vs, x :: xs => checkOneVert m sz0 sz1 sz2 sz3 sz4 sz5 d msk nd x && checkVerts m sz0 sz1 sz2 sz3 sz4 sz5 vs xs
  | _, _ => false

private def cntLe (m t szt b : ℕ) : List (ℕ × ℕ × ℕ) → List ℕ → ℕ
  | (d, (_, nd)) :: vs, x :: xs =>
    (if bOn x t && Nat.ble (d - szt - (nd - 1 - futM m t x)) b then 1 else 0) + cntLe m t szt b vs xs
  | _, _ => 0

private def checkCol (m t szt : ℕ) (vs : List (ℕ × ℕ × ℕ)) (xs : List ℕ) : Bool :=
  Nat.ble (cntLe m t szt 0 vs xs) 0 && Nat.ble (cntLe m t szt 1 vs xs) 1 &&
  Nat.ble (cntLe m t szt 2 vs xs) 2 && Nat.ble (cntLe m t szt 3 vs xs) 3 &&
  Nat.ble (cntLe m t szt 4 vs xs) 4 && Nat.ble (cntLe m t szt 5 vs xs) 5 &&
  Nat.ble (cntLe m t szt 6 vs xs) 6 && Nat.ble (cntLe m t szt 7 vs xs) 7

private def checkFast (m sz0 sz1 sz2 sz3 sz4 sz5 : ℕ) (vs : List (ℕ × ℕ × ℕ)) (xs : List ℕ) : Bool :=
  checkVerts m sz0 sz1 sz2 sz3 sz4 sz5 vs xs &&
  checkCol m 0 sz0 vs xs && checkCol m 1 sz1 vs xs && checkCol m 2 sz2 vs xs && checkCol m 3 sz3 vs xs &&
  (Nat.ble m 4 || checkCol m 4 sz4 vs xs) && (Nat.ble m 5 || checkCol m 5 sz5 vs xs)

private def zipAll {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => f a b && zipAll f as bs
  | _, _ => false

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

private def maskOf {m : ℕ} (S : Fin m → Finset (Fin 13)) (v : Fin 13) : ℕ :=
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

lemma maskOf_eq_zero {m : ℕ} (S : Fin m → Finset (Fin 13)) (v : Fin 13)
    (h0 : Finset.univ.filter (fun c : Fin m => v ∈ S c) = ∅) : maskOf S v = 0 := by
  unfold maskOf; rw [← Finset.sum_filter, h0, Finset.sum_empty]

lemma maskOf_eq_pow2 {m : ℕ} (S : Fin m → Finset (Fin 13)) (v : Fin 13) (c : Fin m)
    (h1 : Finset.univ.filter (fun t : Fin m => v ∈ S t) = {c}) : maskOf S v = pow2 c.1 := by
  unfold maskOf; rw [← Finset.sum_filter, h1, Finset.sum_singleton]

lemma maskOf_eq_add_pow2 {m : ℕ} (S : Fin m → Finset (Fin 13)) (v : Fin 13) (c d : Fin m) (hcd : c ≠ d)
    (h2 : Finset.univ.filter (fun t : Fin m => v ∈ S t) = {c, d}) : maskOf S v = pow2 c.1 + pow2 d.1 := by
  unfold maskOf; rw [← Finset.sum_filter, h2, Finset.sum_pair hcd]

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

private inductive Bucket where
  | nearOne
  | nearTwo (color : Fin 6)
  | farZero
  | farOne (color : Fin 6)
  deriving DecidableEq

private def bucketSet (b : Finset (Fin 13)) (d : Fin 13 → ℕ)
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

private def order : List Bucket :=
  [.nearOne, .nearTwo 4, .nearTwo 5, .nearTwo 0, .nearTwo 1, .nearTwo 2, .nearTwo 3,
   .farZero, .farOne 4, .farOne 5, .farOne 0, .farOne 1, .farOne 2, .farOne 3]

theorem mem_order (a : Bucket) : a ∈ order := by
  cases a with
  | nearOne | farZero => decide
  | nearTwo c | farOne c => fin_cases c <;> decide

private noncomputable def orderedPoints (b : Finset (Fin 13)) (d : Fin 13 → ℕ)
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

private abbrev Vertex := Nat × Nat × Nat

private def sortedColors (lo : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => ((List.range 4).drop lo).flatMap fun c =>
      (sortedColors c n).map (c :: ·)

private def vertices (nb1 nb4 nb5 hd0 m4 m5 b0 b1 b2 b3 : Nat) (colors : List Nat) :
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

private def profiles (nb1 nb2 : Nat) : List (List Vertex) := do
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

private def decode : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, x => (x % 64) :: decode n (x / 64)

private def swapMask (m : Nat) : Nat :=
  m % 8 + 8 * ((m / 16) % 2) + 16 * ((m / 8) % 2) + 32 * ((m / 32) % 2)

private def checkProfile (p : List Vertex) (w : Nat) : Bool :=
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
private noncomputable def available (L : Finset (Finset (Fin 13))) (b : Finset (Fin 13)) (v : Fin 13) : ℕ :=
  12 - 2 * ((L.filter fun a => 3 ≤ a.card).filter fun a => v ∈ a).card -
    (if v ∈ b then 1 else 0)

private noncomputable def needed (L : Finset (Finset (Fin 13))) (b : Finset (Fin 13))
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

private noncomputable def baseRow (b : Finset (Fin 13)) (d : Fin 13 → ℕ)
    (S : Fin 6 → Finset (Fin 13)) (v : Fin 13) : Vertex :=
  let av := 12 - 2 * d v - (if v ∈ b then 1 else 0)
  (av, maskOf S v, av - if v ∈ b then 5 else 6)

private def bucketRow : Bucket → Vertex
  | .nearOne => (9, 0, 4)
  | .nearTwo t => (7, 2 ^ t.val, 2)
  | .farZero => (12, 0, 6)
  | .farOne t => (10, 2 ^ t.val, 4)

private def lowerNeed (row : Vertex) : Vertex := (row.1, row.2.1, row.2.2 - 1)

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

private noncomputable def farTwoPoints (b : Finset (Fin 13)) (d : Fin 13 → ℕ)
    (S : Fin 6 → Finset (Fin 13)) : List (Fin 13) :=
  (((univ \ b).filter fun v => d v = 2).toList).mergeSort (fun v w => decide (maskOf S v ≤ maskOf S w))

theorem mem_farTwoPoints (b : Finset (Fin 13)) (d : Fin 13 → ℕ)
    (S : Fin 6 → Finset (Fin 13)) (v : Fin 13) :
    v ∈ farTwoPoints b d S ↔ v ∉ b ∧ d v = 2 := by
  simp [farTwoPoints, List.mem_mergeSort]

private noncomputable def activePoints (b : Finset (Fin 13)) (d : Fin 13 → ℕ)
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

private def swapSingletonMasks (m : Nat) : Nat :=
  m % 16 + 16 * ((m / 32) % 2) + 32 * ((m / 16) % 2)

private def nearRows : List Vertex := [(9, 0, 3), (9, 0, 4), (9, 0, 4), (9, 0, 4)]

private def farOtherRows : List (List Vertex) :=
  [[], [(12, 0, 6)], [(10, 1, 4)], [(10, 2, 4)], [(10, 4, 4)], [(10, 8, 4)],
   [(10, 16, 4)], [(10, 32, 4)]]

private def farTwoMasks : List Nat := [3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48]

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

private def outsideDeficit (nearCount : Nat) (p : List Vertex) : Nat :=
  ((p.drop nearCount).map fun (av, _, _) => (av - 4) / 2).sum

private def fitsSupport (p : List Vertex) : Bool :=
  (List.range 6).all fun c =>
    Nat.ble (p.countP fun (_, m, _) => bOn m c) (if c < 4 then 6 else 3)

private def profilesOne (n1 n2 : Nat) : List (List Vertex) :=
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


private def swapFirstPairMasks (m : Nat) : Nat :=
  m - m % 4 + 2 * (m % 2) + (m / 2) % 2

private def checkOneSchedule (p : List Vertex) (w : Nat) : Bool :=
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

private def orderedMasks (minMask : Nat) : Nat → List (List Nat)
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

private def profilesMany (n1 n2 count : Nat) : List (List Vertex) :=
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

private def checkColAll (m t szt : ℕ) (vs : List (ℕ × ℕ × ℕ)) (xs : List ℕ) : Bool :=
  (List.range 14).all (fun b => Nat.ble (cntLe m t szt b vs xs) b)

private def checkFastAll (m sz0 sz1 sz2 sz3 sz4 sz5 : ℕ) (vs : List (ℕ × ℕ × ℕ)) (xs : List ℕ) : Bool :=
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


private noncomputable def neededSix (L : Finset (Finset (Fin 13))) (b : Finset (Fin 13))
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

private def orderDigit (code j : Nat) : Nat := (code / 6 ^ j) % 6

private def orderAt (code : Nat) (t : Fin 6) : Fin 6 :=
  ⟨orderDigit code t.val, Nat.mod_lt _ (by decide)⟩

private def orderValid (code : Nat) : Bool :=
  (List.range 6).all fun i => (List.range 6).all fun j =>
    decide (i = j ∨ orderDigit code i ≠ orderDigit code j)

theorem orderAt_injective (code : Nat) (h : orderValid code = true) :
    Function.Injective (orderAt code) := by
  intro i j he
  have h1 := List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)
  have h2 := List.all_eq_true.mp h1 j.val (List.mem_range.mpr j.isLt)
  have hval : orderDigit code i.val = orderDigit code j.val := congrArg Fin.val he
  exact Fin.ext ((of_decide_eq_true h2).resolve_right (fun hn => hn hval))

private def permutedMask (code mask : Nat) : Nat :=
  ∑ j ∈ range 6, if bitOn mask (orderDigit code j) = true then 2 ^ j else 0

theorem bitOn_permutedMask (code mask : Nat) (t : Fin 6) :
    bitOn (permutedMask code mask) t.val = bitOn mask (orderAt code t).val := by
  unfold permutedMask
  rw [bitOn_sum_two_pow 6 (by decide) _ t.val t.isLt]
  simp [orderAt]

private def colorSize (j : Nat) : Nat := if j < 4 then 6 else 3

private def reorderedRows (code : Nat) (p : List Vertex) : List Vertex :=
  p.map fun (a, m, d) => (a, permutedMask code m, d)

private def checkOrdered (code : Nat) (p : List Vertex) (xs : List Nat) : Bool :=
  checkFastAll 6
    (colorSize (orderDigit code 0)) (colorSize (orderDigit code 1))
    (colorSize (orderDigit code 2)) (colorSize (orderDigit code 3))
    (colorSize (orderDigit code 4)) (colorSize (orderDigit code 5))
    (reorderedRows code p) xs

private def checkManySchedule (p : List Vertex) (w : Nat) : Bool :=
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
/- A pair of color supports needs enough points outside the active profile. -/

open Finset
open scoped Classical

namespace E19H3Case5SupportUnion

theorem support_union_bound (A S T : Finset (Fin 13)) (maxOverlap : ℕ)
    (hoverlap : (S ∩ T).card ≤ maxOverlap) :
    S.card + T.card ≤ (A.filter fun v => v ∈ S ∨ v ∈ T).card +
      (13 - A.card) + maxOverlap := by
  have hfilter : A.filter (fun v => v ∈ S ∨ v ∈ T) = (S ∪ T) ∩ A := by
    ext v
    simp only [mem_filter, mem_inter, mem_union]
    exact and_comm
  have hsubset : (S ∪ T) \ A ⊆ univ \ A := sdiff_subset_sdiff (subset_univ _) subset_rfl
  have hleft := card_le_card hsubset
  rw [card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_fin] at hleft
  have hsplit := card_sdiff_add_card_inter (S ∪ T) A
  have hunion := card_union_add_card_inter S T
  rw [hfilter]
  omega

theorem singleton_support_union_bound
    (A S T : Finset (Fin 13)) (hS : S.card = 3) (hT : T.card = 3)
    (hoverlap : (S ∩ T).card ≤ 1) :
    5 ≤ (A.filter fun v => v ∈ S ∨ v ∈ T).card + (13 - A.card) := by
  have h := support_union_bound A S T 1 hoverlap
  omega

end E19H3Case5SupportUnion
end
section
/- Necessary bounds on each pair of color supports in an observed profile. -/

open Finset
open scoped Classical
open E19H3SmallCases E19H3SmallTables E19H3Case5Schedules E19H3Case5ManyWitness
open E19H3Case5SupportUnion E19H3Case5ManyProfiles

namespace E19H3Case5ProfileGeometry

private def blockCount (i : Nat) : Nat := if i < 4 then 2 else 1

private def colorColumn (i : Nat) : List Vertex → Nat
  | [] => 0
  | (_,m,_) :: p => Nat.bit (bOn m i) (colorColumn i p)

private def countColumn : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, m => (if m.bodd then 1 else 0) + countColumn n m.div2

theorem common_columns (p : List Vertex) (i j : Nat) :
    countColumn p.length (colorColumn i p &&& colorColumn j p) =
      p.countP (fun (_,m,_) => bOn m i && bOn m j) := by
  induction p with
  | nil => rfl
  | cons v p ih =>
    obtain ⟨a,m,d⟩ := v
    simp only [List.length_cons, colorColumn, countColumn, Nat.land_bit, Nat.bodd_bit, Nat.div2_bit, ih,
      List.countP_cons]
    split_ifs <;> omega

theorem joined_columns (p : List Vertex) (i j : Nat) :
    countColumn p.length (colorColumn i p ||| colorColumn j p) =
      p.countP (fun (_,m,_) => bOn m i || bOn m j) := by
  induction p with
  | nil => rfl
  | cons v p ih =>
    obtain ⟨a,m,d⟩ := v
    simp only [List.length_cons, colorColumn, countColumn, Nat.lor_bit, Nat.bodd_bit, Nat.div2_bit, ih,
      List.countP_cons]
    split_ifs <;> omega

private def fitsPairGeometry (p : List Vertex) : Bool :=
  (List.range 6).all fun i =>
    (List.range 6).all fun j =>
      if i < j then
        let cap := blockCount i * blockCount j
        Nat.ble (countColumn p.length (colorColumn i p &&& colorColumn j p)) cap &&
          Nat.ble (colorSize i + colorSize j)
            (countColumn p.length (colorColumn i p ||| colorColumn j p) + (13 - p.length) + cap)
      else true

private theorem countP_ofFn_congr {α β : Type} {r : Nat}
    (f : Fin r → α) (g : Fin r → β) (p : α → Bool) (q : β → Bool)
    (h : ∀ k, p (f k) = q (g k)) :
    (List.ofFn f).countP p = (List.ofFn g).countP q := by
  have hm : (List.ofFn f).map p = (List.ofFn g).map q := by
    rw [List.map_ofFn, List.map_ofFn]
    exact congrArg List.ofFn (funext h)
  have hc := congrArg (List.countP id) hm
  simpa only [List.countP_map, Function.comp_def, id_eq] using hc

theorem fitsPairGeometry_of_points {r : Nat} (S : Fin 6 → Finset (Fin 13))
    (vs : Fin r → Fin 13) (hinj : Function.Injective vs)
    (a d : Fin r → Nat)
    (hsize : ∀ i, (S i).card = colorSize i.val)
    (hcap : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ blockCount i.val * blockCount j.val) :
    fitsPairGeometry (List.ofFn fun i => (a i, maskOf S (vs i), d i)) = true := by
  let points := List.ofFn vs
  let A := points.toFinset
  have hnd : points.Nodup := List.nodup_ofFn.mpr hinj
  have hAlen : A.card = r := by
    simpa [A, points] using List.toFinset_card_of_nodup hnd
  apply List.all_eq_true.mpr
  intro i hi
  apply List.all_eq_true.mpr
  intro j hj
  by_cases hij : i < j
  · rw [if_pos hij]
    let it : Fin 6 := ⟨i, List.mem_range.mp hi⟩
    let jt : Fin 6 := ⟨j, List.mem_range.mp hj⟩
    have hne : it ≠ jt := fun h => (Nat.ne_of_lt hij) (congrArg Fin.val h)
    have hbit (v : Fin 13) (k : Fin 6) :
        bOn (maskOf S v) k.val = decide (v ∈ S k) := by
      rw [bOn_eq_bitOn, bitOn_maskOf (by decide)]
    have hboth : ((List.ofFn fun k => (a k, maskOf S (vs k), d k)).countP
        fun (_, mask, _) => bOn mask i && bOn mask j) =
        (A.filter fun v => v ∈ S it ∩ S jt).card := by
      rw [hnd.card_eq_countP]
      apply countP_ofFn_congr
      intro k
      change (bOn (maskOf S (vs k)) it.val && bOn (maskOf S (vs k)) jt.val) =
        decide (vs k ∈ S it ∩ S jt)
      rw [hbit, hbit]
      simp only [mem_inter, Bool.decide_and]
    have heither : ((List.ofFn fun k => (a k, maskOf S (vs k), d k)).countP
        fun (_, mask, _) => bOn mask i || bOn mask j) =
        (A.filter fun v => v ∈ S it ∨ v ∈ S jt).card := by
      rw [hnd.card_eq_countP]
      apply countP_ofFn_congr
      intro k
      change (bOn (maskOf S (vs k)) it.val || bOn (maskOf S (vs k)) jt.val) =
        decide (vs k ∈ S it ∨ vs k ∈ S jt)
      rw [hbit, hbit, Bool.decide_or]
    have hoverlap := hcap it jt hne
    simp only [common_columns, joined_columns, Bool.and_eq_true, Nat.ble_eq]
    constructor
    · rw [hboth]
      exact (card_le_card fun _ hv => (mem_filter.mp hv).2).trans hoverlap
    · rw [heither, List.length_ofFn, ← hAlen, ← hsize it, ← hsize jt]
      exact support_union_bound A (S it) (S jt) _ hoverlap
  · exact if_neg hij

private def geometricProfiles (n1 n2 count : Nat) : List (List Vertex) :=
  (profilesMany n1 n2 count).filter fitsPairGeometry

end E19H3Case5ProfileGeometry
end
section
/- Order paired colors by three incidence counts before enumerating schedules. -/

open Finset
open scoped Classical
open E19H3Proof E19H3SmallCases E19H3SmallTables E19H3Case5Schedules
open E19H3Case5ScheduleBridge E19H3Case5ProfileGeometry
open E19H3Case5ManyProfiles E19H3Case5OneProfiles

namespace E19H3Case5ProfileOrder

private def rowKey (p : List Vertex) (i : Nat) : Nat :=
  256 * (p.countP fun (a,m,_) => (a == 10) && bOn m i) +
    16 * (p.countP fun (a,m,_) => (a == 7) && bOn m i) +
    (p.countP fun (a,m,_) => (a == 8) && bOn m i)

private def fitsOrder (p : List Vertex) : Bool :=
  (List.range 3).all fun i => Nat.ble (rowKey p i) (rowKey p (i+1))

private noncomputable def pointKey (a : Fin 13 → Nat) (S : Finset (Fin 13)) : Nat :=
  256 * (S.filter fun v => a v = 10).card +
    16 * (S.filter fun v => a v = 7).card +
    (S.filter fun v => a v = 8).card

private theorem card_le_thirteen (X : Finset (Fin 13)) : X.card ≤ 13 := by
  simpa only [card_univ, Fintype.card_fin] using card_le_card (subset_univ X)

theorem first_count_le_of_key_le (a : Fin 13 → Nat) (S T : Finset (Fin 13))
    (h : pointKey a S ≤ pointKey a T) :
    (S.filter fun v => a v = 10).card ≤ (T.filter fun v => a v = 10).card := by
  unfold pointKey at h
  have h7 := card_le_thirteen (T.filter fun v => a v = 7)
  have h8 := card_le_thirteen (T.filter fun v => a v = 8)
  omega

theorem available_ten_iff (L : Finset (Finset (Fin 13))) (b : Finset (Fin 13))
    (v : Fin 13) : available L b v = 10 ↔
      v ∉ b ∧ ((L.filter fun c => 3 ≤ c.card).filter fun c => v ∈ c).card = 1 := by
  let d := ((L.filter fun c => 3 ≤ c.card).filter fun c => v ∈ c).card
  change 12 - 2 * d - (if v ∈ b then 1 else 0) = 10 ↔ v ∉ b ∧ d = 1
  by_cases h : v ∈ b
  · rw [if_pos h]
    constructor
    · intro he
      have hd : d ≤ 5 := by omega
      interval_cases d <;> omega
    · exact fun hd => False.elim (hd.1 h)
  · rw [if_neg h, Nat.sub_zero]
    simp only [h, not_false_eq_true, true_and]
    omega

theorem rowKey_eq_pointKey {r : Nat} (vs : Fin r → Fin 13)
    (hinj : Function.Injective vs) (S : Fin 6 → Finset (Fin 13))
    (a : Fin 13 → Nat) (d : Fin r → Nat)
    (hc : ∀ v, 7 ≤ a v → ∃ j, vs j = v) (i : Fin 6) :
    rowKey (List.ofFn fun j => (a (vs j),maskOf S (vs j),d j)) i.val = pointKey a (S i) := by
  let V := (List.ofFn vs).toFinset
  have hnd : (List.ofFn vs).Nodup := List.nodup_ofFn.mpr hinj
  have he (k : Nat) (hk : 7 ≤ k) :
      ((List.ofFn fun j => (a (vs j),maskOf S (vs j),d j)).countP
        fun (x,m,_) => (x == k) && bOn m i.val) =
      ((S i).filter fun v => a v = k).card := by
    have hV : (V.filter fun v => a v = k ∧ v ∈ S i) =
        (S i).filter fun v => a v = k := by
      ext v
      simp only [mem_filter]
      refine ⟨fun h => ⟨h.2.2,h.2.1⟩, fun h => ⟨?_,h.2,h.1⟩⟩
      obtain ⟨j,hj⟩ := hc v (h.2 ▸ hk)
      exact List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨j,hj⟩)
    rw [← hV, hnd.card_eq_countP]
    have hm :
        (List.ofFn fun j => (a (vs j),maskOf S (vs j),d j)).map
          (fun (x,m,_) => (x == k) && bOn m i.val) =
        (List.ofFn vs).map (fun v => decide (a v = k ∧ v ∈ S i)) := by
      rw [List.map_ofFn,List.map_ofFn]
      apply congrArg List.ofFn
      funext j
      simp only [Function.comp_apply, bOn_eq_bitOn, bitOn_maskOf (by decide : 6 ≤ 6),
        Bool.beq_eq_decide_eq, Bool.decide_and]
    have hh := congrArg (List.countP id) hm
    simpa only [List.countP_map, Function.comp_def, id_eq] using hh
  unfold rowKey pointKey
  rw [he 10 (by decide), he 7 (by decide), he 8 (by decide)]

theorem fitsOrder_of_points {r : Nat} (vs : Fin r → Fin 13)
    (hinj : Function.Injective vs) (S : Fin 6 → Finset (Fin 13))
    (a : Fin 13 → Nat) (d : Fin r → Nat)
    (hc : ∀ v, 7 ≤ a v → ∃ j, vs j = v)
    (hmono : ∀ i j : Fin 4, i ≤ j → pointKey a (S ⟨i.val,by omega⟩) ≤
      pointKey a (S ⟨j.val,by omega⟩)) :
    fitsOrder (List.ofFn fun j => (a (vs j),maskOf S (vs j),d j)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have hi' := List.mem_range.mp hi
  let x : Fin 4 := ⟨i,by omega⟩
  let y : Fin 4 := ⟨i+1,by omega⟩
  apply Nat.ble_eq.mpr
  change rowKey _ (⟨i,by omega⟩ : Fin 6).val ≤ rowKey _ (⟨i+1,by omega⟩ : Fin 6).val
  rw [rowKey_eq_pointKey vs hinj S a d hc, rowKey_eq_pointKey vs hinj S a d hc]
  exact hmono x y (by change i ≤ i+1; omega)

private def baseKey (p : List Vertex) (i : Nat) : Nat :=
  16 * (p.countP fun (a,m,_) => (a == 10) && bOn m i) +
    (p.countP fun (a,m,_) => (a == 7) && bOn m i)

private def fitsBase (p : List Vertex) : Bool :=
  (List.range 3).all fun i => Nat.ble (baseKey p i) (baseKey p (i+1))

theorem fitsBase_of_fitsOrder (p : List Vertex) (hlen : p.length ≤ 13)
    (h : fitsOrder p = true) : fitsBase p = true := by
  have hf (i : Nat) : rowKey p i = 16 * baseKey p i +
      (p.countP fun (a,m,_) => (a == 8) && bOn m i) := by
    unfold rowKey baseKey
    omega
  apply List.all_eq_true.mpr
  intro i hi
  apply Nat.ble_eq.mpr
  have hmono := Nat.ble_eq.mp (List.all_eq_true.mp h i hi)
  rw [hf, hf] at hmono
  have hRight : (p.countP fun (a,m,_) => (a == 8) && bOn m (i+1)) ≤ 13 :=
    List.countP_le_length.trans hlen
  omega

theorem baseKey_append_outside_two (p : List Vertex) (ms : List Nat) (i : Nat) :
    baseKey (p ++ ms.map (fun m => (8,m,2))) i = baseKey p i := by
  simp [baseKey, List.countP_append, List.countP_map, Function.comp_def]

private def orderedProfiles (n1 n2 count : Nat) : List (List Vertex) :=
  (((E19H3Case5Schedules.profiles n1 n2).filter fitsBase).flatMap fun p =>
    if 2 * count + outsideDeficit (n1 + n2) p ≤ 18 - 3 * n1 - 2 * n2 then
      ((orderedMasks 0 count).map fun ms => p ++ ms.map (fun m => (8,m,2))).filter fitsSupport
    else []).filter fun p => fitsOrder p && fitsPairGeometry p

theorem mem_orderedProfiles (n1 n2 count : Nat) (p : List Vertex)
    (hp : p ∈ profilesMany n1 n2 count) (hlen : p.length ≤ 13)
    (ho : fitsOrder p = true) (hg : fitsPairGeometry p = true) :
    p ∈ orderedProfiles n1 n2 count := by
  refine List.mem_filter.mpr ⟨?_, Bool.and_eq_true_iff.mpr ⟨ho,hg⟩⟩
  unfold profilesMany at hp
  obtain ⟨base,hbase,hrest⟩ := List.mem_flatMap.mp hp
  refine List.mem_flatMap.mpr ⟨base,List.mem_filter.mpr ⟨hbase,?_⟩,hrest⟩
  have hb := fitsBase_of_fitsOrder p hlen ho
  split at hrest
  · obtain ⟨ms,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hrest).1
    simpa only [fitsBase, baseKey_append_outside_two] using hb
  · simp at hrest

/-- The ordered profiles whose first outside degree-two mask is fixed. -/
private def orderedPrefixProfiles (n1 n2 count first : Nat) : List (List Vertex) :=
  (((E19H3Case5Schedules.profiles n1 n2).filter fitsBase).flatMap fun p =>
    if 2 * (count + 1) + outsideDeficit (n1 + n2) p ≤ 18 - 3 * n1 - 2 * n2 then
      ((orderedMasks first count).map fun ms => p ++ (first :: ms).map (fun m => (8,m,2))).filter fitsSupport
    else []).filter fun p => fitsOrder p && fitsPairGeometry p

theorem mem_orderedPrefixProfiles (n1 n2 count : Nat) (p : List Vertex)
    (hp : p ∈ orderedProfiles n1 n2 (count+1)) :
    ∃ first ∈ E19H3Case5TightOne.farTwoMasks, p ∈ orderedPrefixProfiles n1 n2 count first := by
  obtain ⟨hp, hchecked⟩ := List.mem_filter.mp hp
  obtain ⟨base, hb, hp⟩ := List.mem_flatMap.mp hp
  split at hp
  next h =>
    obtain ⟨hp, hsupport⟩ := List.mem_filter.mp hp
    obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp hp
    obtain ⟨first, hfirst, hms⟩ := List.mem_flatMap.mp hms
    obtain ⟨tail, htail, rfl⟩ := List.mem_map.mp hms
    refine ⟨first, (List.mem_filter.mp hfirst).1, List.mem_filter.mpr ⟨?_,hchecked⟩⟩
    apply List.mem_flatMap.mpr
    refine ⟨base, hb, ?_⟩
    rw [if_pos h]
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨tail,htail,rfl⟩,hsupport⟩
  next => simp at hp

end E19H3Case5ProfileOrder
end
section
/- Close the Case 5 branch from a checked schedule for each outside degree-two profile. -/

open Finset
open scoped Classical
open E19H3Bal6Engine E19H3Proof E19H3SmallCases E19H3Case2AClose
open E19H3Case5Incidence E19H3Case5Buckets E19H3Case5FarTwo
open E19H3Case5ManyProfiles E19H3Case5ManyWitness E19H3Case5ScheduleBridge

open E19H3Case5ProfileOrder E19H3Case5ProfileGeometry

namespace E19H3Case5GeometryCloseOrdered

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
  (∀ p ∈ orderedProfiles (b₁.filter fun v => d v = 1).card (b₁.filter fun v => d v = 2).card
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
  obtain ⟨σ, hσ⟩ := exists_monotone_perm 4 (fun i => pointKey (available L b) (R i))
  let c7 (A : ↑L3) : Fin 7 :=
    if hA : A.1 = b then 6
    else
      let i := c ⟨A.1, mem_erase.mpr ⟨hA, A.2⟩⟩
      if hi : i.val < 4 then ⟨(σ.symm ⟨i.val, hi⟩).val, by omega⟩
      else ⟨i.val, by omega⟩
  let S7 (i : Fin 7) := (univ.filter fun A : ↑L3 => c7 A = i).biUnion (·.1)
  let S (i : Fin 6) := S7 ⟨i.val, by omega⟩
  obtain ⟨hc7, hc6, hct, hcu, hpairs, hbig, hS4, hS5, hcap, _⟩ :=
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
    have hbuck (k : Fin 6) : bucketSet b d S (.farOne k) =
        (S k).filter fun v => available L b v = 10 := by
      ext v
      rw [mem_filter, available_ten_iff]
      change (v ∈ ((univ \ b).filter fun v => d v = 1 ∧ v ∈ S k)) ↔
        v ∈ S k ∧ v ∉ b ∧ d v = 1
      simp only [mem_filter, mem_sdiff, mem_univ, true_and]
      tauto
    rw [hbuck, hbuck, show S i = R (σ ⟨i.val, hi⟩) from hbig ⟨i.val, hi⟩,
      show S j = R (σ ⟨j.val, hj⟩) from hbig ⟨j.val, hj⟩]
    exact first_count_le_of_key_le _ _ _ (hσ ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij)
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
  have horder := fitsOrder_of_points vs hinj S (available L b) (needed L b s ∘ vs)
    (fun v hv => hneed v (by unfold needed; split_ifs <;> omega))
    (fun i j hij => by rw [hbig i, hbig j]; exact hσ i j hij)
  let F (i : Fin 6) := univ.filter fun A : ↑L3 => c7 A = i.castSucc
  have hS (i : Fin 6) : S i = (F i).biUnion (·.1) := rfl
  have hFs (i : Fin 6) : (F i).card = blockCount i.val := by
    by_cases hi : i.val < 4
    · rw [blockCount, if_pos hi]
      exact hpairs ⟨i.val, hi⟩
    · have hi' : i = 4 ∨ i = 5 := by
        have hbnd := i.isLt
        rcases show i.val = 4 ∨ i.val = 5 by omega with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      rcases hi' with rfl | rfl
      · let B : ↑L3 := ⟨t.1, (mem_erase.mp t.2).2⟩
        have hEq : F 4 = {B} := by
          ext A
          simp only [F, mem_filter, mem_univ, true_and, mem_singleton]
          change (c7 A = 4 ↔ A = B)
          exact (hct A).trans ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
        rw [hEq, card_singleton]
        rfl
      · let B : ↑L3 := ⟨u.1, (mem_erase.mp u.2).2⟩
        have hEq : F 5 = {B} := by
          ext A
          simp only [F, mem_filter, mem_univ, true_and, mem_singleton]
          change (c7 A = 5 ↔ A = B)
          exact (hcu A).trans ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
        rw [hEq, card_singleton]
        rfl
  have hExact (i : Fin 6) : (S i).card = colorSize i.val := by
    have hdj : ((F i : Finset ↑L3) : Set ↑L3).PairwiseDisjoint (fun A => A.1) := by
      intro A hA B hB hne
      apply disjoint_iff_inter_eq_empty.mpr
      apply not_nonempty_iff_eq_empty.mp
      intro hint
      exact hc7 A B hne hint ((mem_filter.mp hA).2.trans (mem_filter.mp hB).2.symm)
    have htr (A : ↑L3) (hA : A ∈ F i) : A.1.card = 3 := by
      apply htriple
      refine mem_erase.mpr ⟨?_, A.2⟩
      intro he
      have co := ((hc6 A).mpr he).symm.trans (mem_filter.mp hA).2
      have hh := congrArg Fin.val co
      have hbnd := i.isLt
      change 6 = i.val at hh
      omega
    rw [hS i, card_biUnion hdj, sum_congr rfl htr, sum_const, smul_eq_mul, hFs i]
    unfold blockCount colorSize
    split_ifs <;> decide
  have hBound (i j : Fin 6) (hne : i ≠ j) :
      (S i ∩ S j).card ≤ blockCount i.val * blockCount j.val := by
    rw [hS i, hS j, ← hFs i, ← hFs j]
    apply support_intersection_bound
    intro A hA B hB
    have hAi := (mem_filter.mp hA).2
    have hBj := (mem_filter.mp hB).2
    exact hlin _ (mem_filter.mp A.2).1 _ (mem_filter.mp B.2).1 (fun he => by
      have he' : A = B := Subtype.ext he
      rw [he'] at hAi
      exact hne (Fin.ext (congrArg (Fin.val : Fin 7 → Nat) (hAi.symm.trans hBj))))
  have hgeom := fitsPairGeometry_of_points S vs hinj (available L b ∘ vs) (needed L b s ∘ vs)
    hExact hBound
  obtain ⟨w, hw⟩ := lookup _ (mem_orderedProfiles _ _ _ _ hprof (by simpa only [List.length_ofFn, Fintype.card_fin] using Fintype.card_le_of_injective vs hinj) horder hgeom)
  apply close_of_many_profile_witness L hsize hlin hcov b hb hb4 hb3 hMcore c7 hc7
    (fun A => (hc6 A).mp) S7 (fun A v hv => mem_biUnion.mpr
      ⟨A, mem_filter.mpr ⟨mem_univ _, rfl⟩, hv⟩) hcap s vs hinj hneed w
  exact hw

end E19H3Case5GeometryCloseOrdered
end
section
/- Check each color by sorting its margins once and comparing them with their ranks. -/

open E19H3SmallTables E19H3Case5Schedules E19H3Case5WideSchedule

namespace E19H3Case5ManyWitness

private def assignedMargins (t size : ℕ) : List Vertex → List ℕ → List ℕ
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

private def checkRanks (rank : ℕ) : List ℕ → Bool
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

private def insertMargin (n : ℕ) : List ℕ → List ℕ
  | [] => [n]
  | m :: xs =>
    if Nat.ble n m then n :: m :: xs else m :: insertMargin n xs

private def sortMargins : List ℕ → List ℕ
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

private def checkColorRanks (t size : ℕ) (rows : List Vertex) (xs : List ℕ) : Bool :=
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

private def checkFastRanks (a b c d e f : ℕ) (p : List Vertex) (xs : List ℕ) : Bool :=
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

private def checkOrderedRanks (code : Nat) (p : List Vertex) (xs : List Nat) : Bool :=
  checkFastRanks
    (colorSize (orderDigit code 0)) (colorSize (orderDigit code 1))
    (colorSize (orderDigit code 2)) (colorSize (orderDigit code 3))
    (colorSize (orderDigit code 4)) (colorSize (orderDigit code 5))
    (reorderedRows code p) xs

private def checkManyScheduleRanks (p : List Vertex) (w : Nat) : Bool :=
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
/- Reuse a checked rank schedule for profiles with the same demand and compatible color masks. -/

open E19H3Proof E19H3SmallTables E19H3SmallCases E19H3Case5Schedules E19H3Case5WideSchedule

namespace E19H3Case5ManyWitness

private def eraseMasks (p : List Vertex) : List Vertex :=
  p.map fun (a, _, d) => (a, 0, d)

private def compatibleMasks (p : List Vertex) (xs : List Nat) : Bool :=
  zipAll (fun (_, m, _) x => (m &&& x) == 0) p xs

private theorem bOn_eq_testBit (m t : Nat) (ht : t ≤ 6) : bOn m t = m.testBit t := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rw [bOn_eq_bitOn]
  unfold bitOn
  rw [pow2_eq_two_pow t ht]
  exact Bool.beq_eq_decide_eq (m / 2 ^ t % 2 : Nat) 1

private theorem compat_literal (m x : Nat) (h : m &&& x = 0) (t : Nat) (ht : t ≤ 6) (b : Bool) :
    (!bOn x t || (!bOn m t && b)) = (!bOn x t || b) := by
  have hbit := congrArg (fun n => n.testBit t) h
  rw [Nat.testBit_land, ← bOn_eq_testBit m t ht, ← bOn_eq_testBit x t ht] at hbit
  simp only [Nat.zero_testBit] at hbit
  cases hx : bOn x t <;> simp_all

private theorem checkVerts_restore (a b c d e f : Nat) (p : List Vertex) (xs : List Nat)
    (hrank : checkVerts 6 a b c d e f (eraseMasks p) xs = true)
    (hmask : compatibleMasks p xs = true) :
    checkVerts 6 a b c d e f p xs = true := by
  induction p generalizing xs with
  | nil => simpa [eraseMasks] using hrank
  | cons row p ih =>
    cases xs with
    | nil =>
      obtain ⟨x, m, n⟩ := row
      simp [eraseMasks, checkVerts] at hrank
    | cons s xs =>
      obtain ⟨x, m, n⟩ := row
      simp only [eraseMasks, List.map_cons, checkVerts, Bool.and_eq_true] at hrank ⊢
      simp only [compatibleMasks, zipAll, Bool.and_eq_true, Nat.beq_eq_true_eq] at hmask
      refine ⟨?_, ih xs hrank.2 hmask.2⟩
      have hh (i : Nat) (hi : i ≤ 6) (z : Bool) :=
        compat_literal m s hmask.1 i hi z
      simpa only [checkOneVert, hh 0 (by decide), hh 1 (by decide), hh 2 (by decide),
        hh 3 (by decide), hh 4 (by decide), hh 5 (by decide),
        show bOn 0 0 = false by rfl, show bOn 0 1 = false by rfl,
        show bOn 0 2 = false by rfl, show bOn 0 3 = false by rfl,
        show bOn 0 4 = false by rfl, show bOn 0 5 = false by rfl,
        Bool.not_false, Bool.true_and, show Nat.ble 6 4 = false by rfl,
        show Nat.ble 6 5 = false by rfl, Bool.false_or] using hrank.1

private theorem assignedMargins_erase (t sz : Nat) (p : List Vertex) (xs : List Nat) :
    assignedMargins t sz (eraseMasks p) xs = assignedMargins t sz p xs := by
  induction p generalizing xs with
  | nil => cases xs <;> rfl
  | cons row p ih =>
    obtain ⟨a, m, d⟩ := row
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [eraseMasks, List.map_cons, assignedMargins]
      rw [show p.map (fun (a, _, d) => (a, 0, d)) = eraseMasks p from rfl, ih]

private theorem checkFastRanks_restore (a b c d e f : Nat) (p : List Vertex) (xs : List Nat)
    (hrank : checkFastRanks a b c d e f (eraseMasks p) xs = true)
    (hmask : compatibleMasks p xs = true) :
    checkFastRanks a b c d e f p xs = true := by
  simp only [checkFastRanks, checkColorRanks, assignedMargins_erase, Bool.and_eq_true] at hrank ⊢
  obtain ⟨⟨⟨⟨⟨⟨hv, ha⟩, hb⟩, hc⟩, hd⟩, he⟩, hf⟩ := hrank
  exact ⟨⟨⟨⟨⟨⟨checkVerts_restore a b c d e f p xs hv hmask, ha⟩, hb⟩, hc⟩, hd⟩, he⟩, hf⟩

private def compatibleSchedule (p : List Vertex) (w : Nat) : Bool :=
  let code := w % 46656
  compatibleMasks (if code = 44790 then p else reorderedRows code p) (decode p.length (w / 46656))

theorem schedule_of_template (p : List Vertex) (w : Nat)
    (hrank : checkManyScheduleRanks (eraseMasks p) w = true)
    (hmask : compatibleSchedule p w = true) : checkManySchedule p w = true := by
  apply checkManySchedule_of_ranks
  have hz (code : Nat) : permutedMask code 0 = 0 := by
    simp only [permutedMask]
    apply Finset.sum_eq_zero
    intro j hj
    simp [bitOn]
  have he (code : Nat) :
      reorderedRows code (eraseMasks p) = eraseMasks (reorderedRows code p) := by
    simp only [reorderedRows, eraseMasks, List.map_map, Function.comp_def]
    apply List.map_congr_left
    rintro ⟨a, m, d⟩ h
    simp [hz]
  unfold compatibleSchedule at hmask
  unfold checkManyScheduleRanks at hrank ⊢
  have hl : (eraseMasks p).length = p.length := by simp [eraseMasks]
  dsimp only at hrank ⊢ hmask
  rw [hl] at hrank
  by_cases hc : w % 46656 = 44790
  · simp only [if_pos hc] at hrank
    simp only [if_pos hc] at hmask ⊢
    exact checkFastRanks_restore 6 6 6 6 3 3 _ _ hrank hmask
  · simp only [if_neg hc,
      Bool.and_eq_true, checkOrderedRanks] at hrank
    simp only [if_neg hc] at hmask
    simp only [if_neg hc, Bool.and_eq_true, checkOrderedRanks]
    have h := hrank.2
    rw [he] at h
    exact ⟨hrank.1, checkFastRanks_restore _ _ _ _ _ _ _ _ h hmask⟩

private structure ScheduleTemplate where
  shape : List Vertex
  witness : Nat

private def templateValid (t : ScheduleTemplate) : Bool :=
  checkManyScheduleRanks t.shape t.witness

private def forbiddenCode : List Vertex → Nat
  | [] => 0
  | (_, m, _) :: p => m ||| (forbiddenCode p <<< 6)

private theorem land_digit_zero (m tail z : Nat) (h : (m ||| (tail <<< 6)) &&& z = 0) :
    m &&& (z % 64) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hz := congrArg (fun n => n.testBit i) h
  rw [Nat.testBit_land, Nat.testBit_or, Nat.zero_testBit] at hz
  rw [Nat.testBit_land, show 64 = 2^6 by decide, Nat.testBit_mod_two_pow, Nat.zero_testBit]
  cases hm : m.testBit i <;> cases ht : z.testBit i <;> simp_all

private theorem land_tail_zero (m tail z : Nat) (h : (m ||| (tail <<< 6)) &&& z = 0) :
    tail &&& (z / 64) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hz := congrArg (fun n => n.testBit (i+6)) h
  rw [Nat.testBit_land, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.zero_testBit] at hz
  simp only [show i + 6 ≥ 6 by omega, decide_true, Bool.true_and, Nat.add_sub_cancel] at hz
  rw [Nat.testBit_land, show 64 = 2^6 by decide, Nat.testBit_div_two_pow, Nat.zero_testBit]
  cases hm : tail.testBit i <;> cases ht : z.testBit (i+6) <;> simp_all

theorem compatibleMasks_of_packed (p : List Vertex) (z : Nat)
    (h : forbiddenCode p &&& z = 0) : compatibleMasks p (decode p.length z) = true := by
  induction p generalizing z with
  | nil => rfl
  | cons v p ih =>
    obtain ⟨a, m, d⟩ := v
    change (m ||| (forbiddenCode p <<< 6)) &&& z = 0 at h
    simp only [compatibleMasks, List.length_cons, decode, zipAll, Bool.and_eq_true,
      Nat.beq_eq_true_eq]
    exact ⟨land_digit_zero _ _ _ h, ih _ (land_tail_zero _ _ _ h)⟩

private def compatibleSchedulePacked (p : List Vertex) (w : Nat) : Bool :=
  if w % 46656 = 44790 then (forbiddenCode p &&& (w / 46656)) == 0
  else compatibleSchedule p w

theorem compatibleSchedule_of_packed (p : List Vertex) (w : Nat)
    (h : compatibleSchedulePacked p w = true) : compatibleSchedule p w = true := by
  by_cases hc : w % 46656 = 44790
  · simp only [compatibleSchedulePacked, if_pos hc, Nat.beq_eq_true_eq] at h
    simpa only [compatibleSchedule, if_pos hc] using compatibleMasks_of_packed p (w / 46656) h
  · simpa only [compatibleSchedulePacked, if_neg hc] using h

private def templateFits (p : List Vertex) (t : ScheduleTemplate) : Bool :=
  (eraseMasks p == t.shape) && compatibleSchedulePacked p t.witness

private def poolValid : Lean.RArray ScheduleTemplate → Bool
  | .leaf t => templateValid t
  | .branch _ left right => poolValid left && poolValid right

private theorem templateValid_of_get (pool : Lean.RArray ScheduleTemplate) (i : Nat)
    (h : poolValid pool = true) : templateValid (pool.get i) = true := by
  induction pool with
  | leaf t => exact h
  | branch pivot left right ihl ihr =>
    simp only [poolValid, Bool.and_eq_true] at h
    change templateValid ((pivot.ble i).rec (left.get i) (right.get i)) = true
    cases hp : pivot.ble i
    · exact ihl h.1
    · exact ihr h.2

private noncomputable def poolFits (pool : Lean.RArray ScheduleTemplate) (p : List Vertex) (i : Nat) : Bool :=
  templateFits p (pool.get i)

theorem schedule_of_pool_entry (pool : Lean.RArray ScheduleTemplate) (p : List Vertex) (i : Nat)
    (hpool : poolValid pool = true) (hfit : poolFits pool p i = true) :
    ∃ w, checkManySchedule p w = true := by
  let t := pool.get i
  have hrank := templateValid_of_get pool i hpool
  simp only [poolFits, templateFits, Bool.and_eq_true] at hfit
  obtain ⟨hshape, hmask⟩ := hfit
  have hshape' : eraseMasks p = t.shape := beq_iff_eq.mp hshape
  refine ⟨t.witness, schedule_of_template p t.witness ?_ (compatibleSchedule_of_packed _ _ hmask)⟩
  rw [hshape']
  exact hrank

theorem schedule_of_pool (pool : Lean.RArray ScheduleTemplate) (ps : List (List Vertex))
    (indices : List Nat) (hpool : poolValid pool = true)
    (hcheck : zipAll (poolFits pool) ps indices = true)
    (p : List Vertex) (hp : p ∈ ps) : ∃ w, checkManySchedule p w = true := by
  obtain ⟨i, hi⟩ := E19H3SmallCases.zipAll_exists _ _ _ hcheck hp
  exact schedule_of_pool_entry pool p i hpool hi

end E19H3Case5ManyWitness
end

section
/- Use direct incidence counts in the ordered Case 5 profile tables. -/

open E19H3Proof E19H3SmallTables E19H3SmallCases E19H3Case5Schedules
open E19H3Case5ProfileGeometry E19H3Case5ProfileOrder E19H3Case5ManyWitness
open E19H3Case5ManyProfiles E19H3Case5OneProfiles

namespace E19H3Case5FiniteFast

private theorem bit (m i : Nat) (hi : i ≤ 6) : bOn m i = m.testBit i := by
  rw [bOn_eq_bitOn,bitOn,pow2_eq_two_pow i hi,← Nat.shiftRight_eq_div_pow,
    Bool.beq_eq_decide_eq,Nat.decide_shiftRight_mod_two_eq_one]

private def countSide (p : List Vertex) (i : Nat) (which : Nat → Bool) : Nat :=
  p.countP fun (a,m,_) => which a && m.testBit i

private def key (p : List Vertex) (i : Nat) : Nat :=
  256*countSide p i (· == 10) + 16*countSide p i (· == 7) + countSide p i (· == 8)

private def fastOrder (p : List Vertex) : Bool :=
  (List.range 3).all fun i => Nat.ble (key p i) (key p (i+1))

private def fastSupport (p : List Vertex) : Bool :=
  (List.range 6).all fun i => Nat.ble (p.countP fun (_,m,_) => m.testBit i) (colorSize i)

private def fastPair (p : List Vertex) : Bool :=
  (List.range 6).all fun i =>
    (List.range 6).all fun j =>
      if i < j then
        let cap := blockCount i * blockCount j
        Nat.ble (p.countP (fun (_,m,_) => m.testBit i && m.testBit j)) cap &&
          Nat.ble (colorSize i + colorSize j)
            (p.countP (fun (_,m,_) => m.testBit i || m.testBit j) + (13 - p.length) + cap)
      else true

theorem order_eq (p : List Vertex) : fitsOrder p = fastOrder p := by
  unfold fitsOrder fastOrder
  rw [show List.range 3 = [0,1,2] from rfl]
  simp only [List.all_cons,List.all_nil,Bool.and_true,rowKey,key,countSide,
    show (0+1 : Nat) = 1 from rfl,show (1+1 : Nat) = 2 from rfl,show (2+1 : Nat) = 3 from rfl,
    bit _ 0 (by decide),bit _ 1 (by decide),bit _ 2 (by decide),bit _ 3 (by decide)]

theorem support_eq (p : List Vertex) : fitsSupport p = fastSupport p := by
  unfold fitsSupport fastSupport colorSize
  rw [show List.range 6 = [0,1,2,3,4,5] from rfl]
  simp only [List.all_cons,List.all_nil,Bool.and_true,bit _ 0 (by decide),bit _ 1 (by decide),
    bit _ 2 (by decide),bit _ 3 (by decide),bit _ 4 (by decide),bit _ 5 (by decide)]

theorem pair_eq (p : List Vertex) : fitsPairGeometry p = fastPair p := by
  unfold fitsPairGeometry fastPair
  simp only [common_columns,joined_columns]
  rw [show List.range 6 = [0,1,2,3,4,5] from rfl]
  simp only [List.all_cons,List.all_nil,Bool.and_true,bit _ 0 (by decide),bit _ 1 (by decide),
    bit _ 2 (by decide),bit _ 3 (by decide),bit _ 4 (by decide),bit _ 5 (by decide)]

private def fastProfiles (n1 n2 count : Nat) : List (List Vertex) :=
  (((E19H3Case5Schedules.profiles n1 n2).filter fitsBase).flatMap fun p =>
    if 2 * count + outsideDeficit (n1 + n2) p ≤ 18 - 3 * n1 - 2 * n2 then
      ((orderedMasks 0 count).map fun ms => p ++ ms.map (fun m => (8,m,2))).filter fastSupport
    else []).filter fun p => fastOrder p && fastPair p

private def fastPrefixProfiles (n1 n2 count first : Nat) : List (List Vertex) :=
  (((E19H3Case5Schedules.profiles n1 n2).filter fitsBase).flatMap fun p =>
    if 2 * (count + 1) + outsideDeficit (n1 + n2) p ≤ 18 - 3 * n1 - 2 * n2 then
      ((orderedMasks first count).map fun ms => p ++ (first :: ms).map (fun m => (8,m,2))).filter fastSupport
    else []).filter fun p => fastOrder p && fastPair p

theorem profiles_eq (n1 n2 count : Nat) :
    orderedProfiles n1 n2 count = fastProfiles n1 n2 count := by
  simp only [orderedProfiles,fastProfiles,order_eq,pair_eq,
    show fitsSupport = fastSupport from funext support_eq]

theorem prefix_eq (n1 n2 count first : Nat) :
    orderedPrefixProfiles n1 n2 count first = fastPrefixProfiles n1 n2 count first := by
  simp only [orderedPrefixProfiles,fastPrefixProfiles,order_eq,pair_eq,
    show fitsSupport = fastSupport from funext support_eq]

end E19H3Case5FiniteFast
end
section
/- Skip partial Case 5 profiles that cannot complete the paired-color order. -/

open E19H3Case5Schedules E19H3Case5TightOne E19H3Case5ManyProfiles
open E19H3Case5ProfileOrder E19H3Case5FiniteFast
open E19H3Case5OneProfiles (outsideDeficit)

namespace E19H3Case5OrderPrune

private def accepted (p : List Vertex) : Bool := (fastOrder p && fastPair p) && fastSupport p

private def row (m : Nat) : Vertex := (8,m,2)

private def canFinish (p : List Vertex) (rest : Nat) : Bool :=
  (List.range 3).all fun i => (List.range 4).all fun j =>
    if i < j then Nat.ble (key p i) (key p j + rest) else true

private theorem key_append (p : List Vertex) (ms : List Nat) (i : Nat) :
    key (p ++ ms.map row) i =
      key p i + ms.countP (fun m => m.testBit i) := by
  simp only [key,countSide,List.countP_append,List.countP_map,Function.comp_def,row]
  simp only [show (8 == 10 : Bool) = false from rfl,
    show (8 == 7 : Bool) = false from rfl,show (8 == 8 : Bool) = true from rfl,
    Bool.false_and,Bool.true_and,List.countP_false,Function.const_apply,Nat.add_zero]
  omega

private theorem ordered_le (p : List Vertex) (i j : Nat) (hij : i ≤ j) (hj : j < 4)
    (h : fastOrder p = true) : key p i ≤ key p j := by
  induction j with
  | zero =>
    have he : i = 0 := by omega
    simp [he]
  | succ j ih =>
    by_cases he : i = j + 1
    · simp [he]
    · have hj' : j ∈ List.range 3 := List.mem_range.mpr (by omega)
      exact (ih (by omega) (by omega)).trans (Nat.ble_eq.mp (List.all_eq_true.mp h j hj'))

private theorem canFinish_of_fits (p : List Vertex) (ms : List Nat)
    (hf : accepted (p ++ ms.map row) = true) :
    canFinish p ms.length = true := by
  have ho := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hf).1).1
  apply List.all_eq_true.mpr
  intro i _
  apply List.all_eq_true.mpr
  intro j hj
  by_cases hij : i < j
  · rw [if_pos hij,Nat.ble_eq]
    have hh := ordered_le (p ++ ms.map row) i j hij.le (List.mem_range.mp hj) ho
    rw [key_append,key_append] at hh
    have hcount := List.countP_le_length (p := fun m => m.testBit j) (l := ms)
    omega
  · simp [hij]

private theorem ordered_length (lo n : Nat) {xs : List Nat}
    (h : xs ∈ orderedMasks lo n) : xs.length = n := by
  induction n generalizing lo xs with
  | zero =>
    simp only [orderedMasks,List.mem_singleton] at h
    simp [h]
  | succ n ih =>
    obtain ⟨m,_,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨ms,hms,rfl⟩ := List.mem_map.mp hm
    simp [ih m hms]

private def bounded : Nat → Nat → List Vertex → List (List Nat)
  | 0, _, _ => [[]]
  | n+1, lo, p =>
    (farTwoMasks.filter fun m => lo ≤ m).flatMap fun m =>
      let next := p ++ [row m]
      if canFinish next n then (bounded n m next).map (m :: ·) else []

private theorem bounded_eq (n lo : Nat) (p : List Vertex) :
    (orderedMasks lo n).filter (fun ms => accepted (p ++ ms.map row)) =
      (bounded n lo p).filter (fun ms => accepted (p ++ ms.map row)) := by
  induction n generalizing lo p with
  | zero => rfl
  | succ n ih =>
    simp only [orderedMasks,bounded,List.filter_flatMap]
    apply List.flatMap_congr
    intro m _
    by_cases hm : canFinish (p ++ [row m]) n = true
    · simp only [if_pos hm,List.filter_map,Function.comp_def,List.map_cons]
      exact congrArg (List.map (m :: ·)) (by
        simpa only [List.append_assoc,List.singleton_append] using ih m (p ++ [row m]))
    · simp only [if_neg hm,List.filter_nil,List.filter_map]
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro ms hms
      obtain ⟨tail,htail,_⟩ := List.mem_map.mp hms
      obtain ⟨ht,hfit⟩ := List.mem_filter.mp htail
      change accepted (p ++ (m :: tail).map row) = true at hfit
      have hfit' : accepted ((p ++ [row m]) ++ tail.map row) = true := by
        simpa only [List.append_assoc,List.singleton_append,List.map_cons] using hfit
      exact hm ((ordered_length _ _ ht) ▸ canFinish_of_fits _ _ hfit')

private def prunedPrefix (n1 n2 count first : Nat) : List (List Vertex) :=
  ((E19H3Case5Schedules.profiles n1 n2).filter fitsBase).flatMap fun p =>
    if 2 * (count + 1) + outsideDeficit (n1 + n2) p ≤ 18 - 3 * n1 - 2 * n2 then
      let pre := p ++ [row first]
      ((bounded count first pre).map fun ms => pre ++ ms.map row).filter accepted
    else []

theorem prefix_eq (n1 n2 count first : Nat) :
    orderedPrefixProfiles n1 n2 count first = prunedPrefix n1 n2 count first := by
  rw [E19H3Case5FiniteFast.prefix_eq]
  unfold fastPrefixProfiles prunedPrefix
  simp only [List.filter_flatMap]
  apply List.flatMap_congr
  intro p _
  split
  · simp only [List.filter_filter,List.filter_map,Function.comp_def]
    have hrow (ms : List Nat) : p ++ (first :: ms).map (fun m => (8,m,2)) =
        (p ++ [row first]) ++ ms.map row := by
      simp only [List.map_cons,List.append_assoc,List.singleton_append]
      rfl
    simp only [hrow]
    exact congrArg (List.map (fun ms => (p ++ [row first]) ++ ms.map row))
      (bounded_eq count first (p ++ [row first]))
  · simp

private def prunedSecond (n1 n2 count first second : Nat) : List (List Vertex) :=
  ((E19H3Case5Schedules.profiles n1 n2).filter fitsBase).flatMap fun p =>
    if 2 * (count + 2) + outsideDeficit (n1 + n2) p ≤ 18 - 3 * n1 - 2 * n2 ∧ first ≤ second then
      let pre := p ++ [row first,row second]
      if canFinish pre count then
        ((bounded count second pre).map fun ms => pre ++ ms.map row).filter accepted
      else []
    else []

theorem mem_prunedSecond (n1 n2 count first : Nat) (p : List Vertex)
    (hp : p ∈ orderedPrefixProfiles n1 n2 (count+1) first) :
    ∃ second ∈ farTwoMasks, p ∈ prunedSecond n1 n2 count first second := by
  rw [prefix_eq] at hp
  obtain ⟨q,hq,hp⟩ := List.mem_flatMap.mp hp
  split at hp
  next hbound =>
    obtain ⟨hp,hfit⟩ := List.mem_filter.mp hp
    obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp hp
    change xs ∈ (farTwoMasks.filter fun m => first ≤ m).flatMap (fun m =>
      if canFinish ((q ++ [row first]) ++ [row m]) count then
        (bounded count m ((q ++ [row first]) ++ [row m])).map (m :: ·) else []) at hxs
    obtain ⟨second,hsecond,ht⟩ := List.mem_flatMap.mp hxs
    obtain ⟨hmask,horder⟩ := List.mem_filter.mp hsecond
    split at ht
    next hcan =>
      obtain ⟨ys,hys,rfl⟩ := List.mem_map.mp ht
      refine ⟨second,hmask,List.mem_flatMap.mpr ⟨q,hq,?_⟩⟩
      have hguard : 2 * (count+2) + outsideDeficit (n1+n2) q ≤ 18-3*n1-2*n2 ∧ first ≤ second :=
        ⟨hbound,of_decide_eq_true horder⟩
      simp only [hguard,if_true]
      have hpreeq : q ++ [row first,row second] = (q ++ [row first]) ++ [row second] := by
        rw [List.append_assoc]
        rfl
      rw [hpreeq,if_pos hcan]
      refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨ys,hys,?_⟩,hfit⟩
      simp [List.map_cons,List.append_assoc]
    · simp at ht
  · simp at hp

end E19H3Case5OrderPrune
end

/-! Count bits with four table reads for masks of at most sixteen bits. -/

namespace E19PackedMaskPop

private def nibble (n : Nat) : Nat := (0x8da691691448 >>> (3 * (n % 16))) % 8

private theorem nibble_eq (n : Nat) (h : n < 16) : nibble n = n.bitIndices.length := by
  have fixed : ∀ i : Fin 16, nibble i.val = i.val.bitIndices.length := by decide +kernel
  exact fixed ⟨n,h⟩

private theorem half (n : Nat) : n.bitIndices.length = (n / 2).bitIndices.length + n % 2 := by
  have hn := Nat.bit_decide_mod_two_eq_one_shiftRight_one n
  rw [Nat.shiftRight_eq_div_pow,show 2^1 = 2 from rfl] at hn
  conv_lhs => rw [← hn]
  by_cases he : n % 2 = 1
  · simp only [he,decide_true,Nat.bitIndices_bit_true,List.length_cons,List.length_map]
  · have hz : n % 2 = 0 := by omega
    rw [decide_eq_false he,hz,Nat.bitIndices_bit_false,List.length_map,Nat.add_zero]

private theorem split (k n : Nat) : n.bitIndices.length =
    (n % 2^k).bitIndices.length + (n / 2^k).bitIndices.length := by
  induction k generalizing n with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [pow_succ',half n,half (n % (2 * 2^k)),Nat.mod_mul_right_div_self,
      Nat.mod_mod_of_dvd n (dvd_mul_right 2 (2^k)),← Nat.div_div_eq_div_mul,ih (n/2)]
    omega

private def count (n : Nat) : Nat :=
  if n < 65536 then nibble n + nibble (n / 16) + nibble (n / 256) + nibble (n / 4096)
  else n.bitIndices.length

theorem count_eq (n : Nat) : count n = n.bitIndices.length := by
  unfold count
  split
  next hn =>
    have key (m : Nat) : nibble m = (m % 16).bitIndices.length := by
      rw [← nibble_eq _ (Nat.mod_lt _ (by decide : 0 < 16))]
      simp only [nibble,Nat.mod_mod]
    have first := split 4 n
    have second := split 4 (n / 16)
    have third := split 4 (n / 256)
    simp only [show (2^4 : Nat) = 16 from rfl,Nat.div_div_eq_div_mul] at first second third
    norm_num at first second third
    have last : n / 4096 < 16 := by omega
    rw [key n,key (n/16),key (n/256),nibble_eq _ last]
    omega
  · rfl

end E19PackedMaskPop

/-! Verify Case 5 pair incidence with six packed columns. -/

open E19H3Case5Schedules E19H3Case5ManyProfiles E19H3Case5OneProfiles
open E19H3Case5ProfileGeometry E19H3Case5ProfileOrder E19H3Case5ManyWitness
open E19H3Case5FiniteFast E19H3Case5OrderPrune

namespace E19H3Case5PackedGeometry

private def pack (f : Vertex → Bool) : List Vertex → Nat
  | [] => 0
  | a :: rest => Nat.bit (f a) (pack f rest)

private def pop (n : Nat) : Nat := E19PackedMaskPop.count n

private theorem pack_pop (f : Vertex → Bool) (p : List Vertex) :
    pop (pack f p) = p.countP f := by
  induction p with
  | nil => simp [pack,pop,E19PackedMaskPop.count_eq,Nat.bitIndices_zero]
  | cons a p ih =>
    have hh : (pack f p).bitIndices.length = p.countP f := by
      simpa only [pop,E19PackedMaskPop.count_eq] using ih
    cases h : f a <;> simp [pop,E19PackedMaskPop.count_eq,pack,h,Nat.bitIndices_bit_true,
      Nat.bitIndices_bit_false,hh]

private theorem pack_and (p : List Vertex) (f g : Vertex → Bool) :
    pack f p &&& pack g p = pack (fun a => f a && g a) p := by
  induction p with
  | nil => simp [pack]
  | cons a p ih => simp only [pack,Nat.land_bit,ih]

private theorem count_union (p : List Vertex) (f g : Vertex → Bool) :
    p.countP (fun x => f x || g x) =
      p.countP f + p.countP g - p.countP (fun x => f x && g x) := by
  suffices h : p.countP (fun x => f x || g x) + p.countP (fun x => f x && g x) =
      p.countP f + p.countP g by omega
  induction p with
  | nil => rfl
  | cons a l ih =>
    cases hf : f a <;> cases hg : g a <;>
      simp [List.countP_cons,hf,hg] <;> omega

private def col (p : List Vertex) (i : Nat) : Nat := pack (fun (_,m,_) => m.testBit i) p

private def force (n : Nat) (next : Nat → Bool) : Bool :=
  match n with
  | 0 => next 0
  | n+1 => next (n+1)

private theorem force_eq (n : Nat) (next : Nat → Bool) : force n next = next n := by
  cases n <;> rfl

private def withCols (p : List Vertex) (next : List Nat → Bool) : Bool :=
  force (col p 0) fun a =>
  force (col p 1) fun b =>
  force (col p 2) fun c =>
  force (col p 3) fun d =>
  force (col p 4) fun e =>
  force (col p 5) fun f =>
    next [a,b,c,d,e,f]

private def withCounts : List Nat → (List Nat → Bool) → Bool
  | [], next => next []
  | c :: rest, next => force (pop c) fun n => withCounts rest fun ns => next (n :: ns)

private theorem withCounts_eq (cols : List Nat) (next : List Nat → Bool) :
    withCounts cols next = next (cols.map pop) := by
  induction cols generalizing next with
  | nil => rfl
  | cons c rest ih => simp only [withCounts,force_eq,ih,List.map_cons]

private def budgetList (cols : List Nat) (free : Nat) : Bool := withCounts cols fun counts =>
  ((List.range 6).all fun i => (List.range 6).all fun j =>
    if i < j then
      let a := cols.getD i 0
      let b := cols.getD j 0
      let cap := blockCount i * blockCount j
      force (pop (a &&& b)) fun shared =>
        Nat.ble shared cap &&
          Nat.ble (colorSize i + colorSize j) (counts.getD i 0 + counts.getD j 0 - shared + free + cap)
    else true) &&
  ((List.range 6).all fun i => Nat.ble (counts.getD i 0) (colorSize i))

private def packedBudget (p : List Vertex) (free : Nat) : Bool :=
  withCols p fun cols => budgetList cols free

private def countBudget (p : List Vertex) (free : Nat) : Bool :=
  ((List.range 6).all fun i => (List.range 6).all fun j =>
    if i < j then
      let cap := blockCount i * blockCount j
      Nat.ble (p.countP (fun (_,m,_) => m.testBit i && m.testBit j)) cap &&
        Nat.ble (colorSize i + colorSize j)
          (p.countP (fun (_,m,_) => m.testBit i || m.testBit j) + free + cap)
    else true) && fastSupport p

private theorem budget_eq (p : List Vertex) (free : Nat) :
    packedBudget p free = countBudget p free := by
  let cols := (List.range 6).map (col p)
  have get (i : Nat) (hi : i ∈ List.range 6) : cols.getD i 0 = col p i := by
    have hb : i < (List.range 6).length := by simpa using List.mem_range.mp hi
    have hc : i < cols.length := by simpa only [cols,List.length_map] using hb
    rw [← List.getElem_eq_getD (h := hc)]
    simp [cols]
  have getCount (i : Nat) (hi : i ∈ List.range 6) : (cols.map pop).getD i 0 = pop (col p i) := by
    have hb : i < cols.length := by simpa [cols] using List.mem_range.mp hi
    have hc : i < (cols.map pop).length := by simpa only [List.length_map] using hb
    rw [← List.getElem_eq_getD (h := hc),List.getElem_map,List.getElem_eq_getD (h := hb),get i hi]
  have all (f g : Nat → Bool) (h : ∀ i ∈ List.range 6, f i = g i) :
      (List.range 6).all f = (List.range 6).all g := by
    apply Bool.eq_iff_iff.mpr
    rw [List.all_eq_true,List.all_eq_true]
    exact ⟨fun hf i hi => h i hi ▸ hf i hi, fun hg i hi => (h i hi).symm ▸ hg i hi⟩
  unfold packedBudget withCols budgetList countBudget fastSupport
  simp only [force_eq,withCounts_eq]
  refine congrArg₂ (· && ·) ?_ ?_
  · apply all
    intro i hi
    apply all
    intro j hj
    by_cases h : i < j
    · change (if i < j then
        Nat.ble (pop (cols.getD i 0 &&& cols.getD j 0)) (blockCount i * blockCount j) &&
        Nat.ble (colorSize i + colorSize j)
          ((cols.map pop).getD i 0 + (cols.map pop).getD j 0 -
            pop (cols.getD i 0 &&& cols.getD j 0) + free + blockCount i * blockCount j)
        else true) = _
      simp only [h,if_true,get i hi,get j hj,getCount i hi,getCount j hj,col,pack_and,pack_pop,count_union]
    · simp [h]
  · apply all
    intro i hi
    change Nat.ble ((cols.map pop).getD i 0) (colorSize i) = _
    rw [getCount i hi,col,pack_pop]

private def packedGeometry (p : List Vertex) : Bool := packedBudget p (13 - p.length)

theorem geometry_eq (p : List Vertex) : packedGeometry p = (fastPair p && fastSupport p) :=
  budget_eq p _

private def accept (p : List Vertex) : Bool := fastOrder p && packedGeometry p

theorem accept_eq (p : List Vertex) : accept p = accepted p := by
  simp only [accept,geometry_eq,accepted,Bool.and_assoc]

private def prunedPrefix (n1 n2 count first : Nat) : List (List Vertex) :=
  ((E19H3Case5Schedules.profiles n1 n2).filter fitsBase).flatMap fun p =>
    if 2 * (count + 1) + outsideDeficit (n1 + n2) p ≤ 18 - 3 * n1 - 2 * n2 then
      let pre := p ++ [row first]
      ((bounded count first pre).map fun ms => pre ++ ms.map row).filter accept
    else []

theorem prefix_eq (n1 n2 count first : Nat) :
    orderedPrefixProfiles n1 n2 count first = prunedPrefix n1 n2 count first := by
  rw [E19H3Case5OrderPrune.prefix_eq]
  simp only [E19H3Case5OrderPrune.prunedPrefix,prunedPrefix,
    show accept = accepted from funext accept_eq]

private def room (p : List Vertex) (rest : Nat) : Bool :=
  packedBudget p (rest + (13 - (p.length + rest)))

private theorem room_of_accepted (p : List Vertex) (ms : List Nat)
    (h : accepted (p ++ ms.map row) = true) : room p ms.length = true := by
  rw [room,budget_eq]
  obtain ⟨hpair,hsupp⟩ := Bool.and_eq_true_iff.mp h
  have hpair := (Bool.and_eq_true_iff.mp hpair).2
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply List.all_eq_true.mpr
    intro i hi
    apply List.all_eq_true.mpr
    intro j hj
    by_cases hlt : i < j
    · have hp := List.all_eq_true.mp (List.all_eq_true.mp hpair i hi) j hj
      have hcount := List.countP_le_length
        (p := fun (_,m,_) => m.testBit i || m.testBit j) (l := ms.map row)
      simp only [List.length_map] at hcount
      simp only [hlt,if_true,Bool.and_eq_true_iff,Nat.ble_eq,List.countP_append,
        List.length_append,List.length_map] at hp ⊢
      constructor <;> omega
    · simp [hlt]
  · apply List.all_eq_true.mpr
    intro i hi
    have hs := List.all_eq_true.mp hsupp i hi
    simp only [Nat.ble_eq,List.countP_append] at hs ⊢
    omega

private theorem bounded_length (lo count : Nat) (p : List Vertex) (xs : List Nat)
    (h : xs ∈ bounded count lo p) : xs.length = count := by
  induction count generalizing lo p xs with
  | zero =>
    simp only [bounded,List.mem_singleton] at h
    simp [h]
  | succ count ih =>
    simp only [bounded] at h
    obtain ⟨m,_,hm⟩ := List.mem_flatMap.mp h
    split at hm
    next _ =>
      obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp hm
      simp [ih m (p ++ [row m]) ys hy]
    · simp at hm

private def clipped : Nat → Nat → List Vertex → List (List Nat)
  | 0, _, _ => [[]]
  | n+1, lo, p =>
    (E19H3Case5TightOne.farTwoMasks.filter fun m => lo ≤ m).flatMap fun m =>
      let next := p ++ [row m]
      if canFinish next n && room next n then (clipped n m next).map (m :: ·) else []

private theorem clipped_eq (n lo : Nat) (p : List Vertex) :
    (bounded n lo p).filter (fun ms => accepted (p ++ ms.map row)) =
      (clipped n lo p).filter (fun ms => accepted (p ++ ms.map row)) := by
  induction n generalizing lo p with
  | zero => rfl
  | succ n ih =>
    simp only [bounded,clipped,List.filter_flatMap]
    apply List.flatMap_congr
    intro m _
    by_cases hc : canFinish (p ++ [row m]) n = true
    · by_cases hr : room (p ++ [row m]) n = true
      · simp only [hc,hr,Bool.true_and,if_true,List.filter_map,Function.comp_def,List.map_cons]
        exact congrArg (List.map (m :: ·)) (by
          simpa only [List.append_assoc,List.singleton_append] using ih m (p ++ [row m]))
      · simp only [hc,hr,Bool.true_and,if_true,if_false,List.filter_nil,List.filter_map]
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro ms hms
        obtain ⟨tail,htail,_⟩ := List.mem_map.mp hms
        obtain ⟨ht,hfit⟩ := List.mem_filter.mp htail
        change accepted (p ++ (m :: tail).map row) = true at hfit
        have hfit' : accepted ((p ++ [row m]) ++ tail.map row) = true := by
          simpa only [List.append_assoc,List.singleton_append,List.map_cons] using hfit
        exact hr ((bounded_length _ _ _ _ ht) ▸ room_of_accepted _ _ hfit')
    · simp [Bool.eq_false_iff.mpr hc]

private def clippedPrefix (n1 n2 count first : Nat) : List (List Vertex) :=
  ((E19H3Case5Schedules.profiles n1 n2).filter fitsBase).flatMap fun p =>
    if 2 * (count + 1) + outsideDeficit (n1 + n2) p ≤ 18 - 3 * n1 - 2 * n2 then
      let pre := p ++ [row first]
      ((clipped count first pre).map fun ms => pre ++ ms.map row).filter accept
    else []

theorem clipped_prefix_eq (n1 n2 count first : Nat) :
    orderedPrefixProfiles n1 n2 count first = clippedPrefix n1 n2 count first := by
  rw [E19H3Case5OrderPrune.prefix_eq]
  unfold E19H3Case5OrderPrune.prunedPrefix clippedPrefix
  simp only [show accept = accepted from funext accept_eq]
  apply List.flatMap_congr
  intro p _
  split
  · simp only [List.filter_map,Function.comp_def,clipped_eq]
  · rfl

private def clippedSecond (n1 n2 count first second : Nat) : List (List Vertex) :=
  ((E19H3Case5Schedules.profiles n1 n2).filter fitsBase).flatMap fun p =>
    if 2 * (count + 2) + outsideDeficit (n1 + n2) p ≤ 18 - 3 * n1 - 2 * n2 ∧ first ≤ second then
      let pre := p ++ [row first,row second]
      if canFinish pre count then
        ((clipped count second pre).map fun ms => pre ++ ms.map row).filter accept
      else []
    else []

theorem clipped_second_eq (n1 n2 count first second : Nat) :
    prunedSecond n1 n2 count first second = clippedSecond n1 n2 count first second := by
  unfold prunedSecond clippedSecond
  simp only [show accept = accepted from funext accept_eq]
  apply List.flatMap_congr
  intro p _
  split
  · split
    · simp only [List.filter_map,Function.comp_def,clipped_eq]
    · rfl
  · rfl

private structure Keys where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

private def keys (p : List Vertex) : Keys := ⟨key p 0,key p 1,key p 2,key p 3⟩

private def push (k : Keys) (m : Nat) : Keys :=
  ⟨k.a + (m.testBit 0).toNat,k.b + (m.testBit 1).toNat,
    k.c + (m.testBit 2).toNat,k.d + (m.testBit 3).toNat⟩

private theorem keys_push (p : List Vertex) (m : Nat) :
    keys (p ++ [row m]) = push (keys p) m := by
  have hk (i : Nat) : key (p ++ [row m]) i = key p i + (m.testBit i).toNat := by
    cases h : m.testBit i <;> simp [key,countSide,List.countP_append,row,h,Bool.toNat,Nat.add_assoc]
  simp only [keys,push,hk]

private def keyRoom (k : Keys) (n : Nat) : Bool :=
  Nat.ble k.a (k.b+n) && Nat.ble k.a (k.c+n) && Nat.ble k.a (k.d+n) &&
    Nat.ble k.b (k.c+n) && Nat.ble k.b (k.d+n) && Nat.ble k.c (k.d+n)

private theorem keyRoom_eq (p : List Vertex) (n : Nat) : keyRoom (keys p) n = canFinish p n := by
  unfold keyRoom keys canFinish
  rw [show List.range 3 = [0,1,2] from rfl,show List.range 4 = [0,1,2,3] from rfl]
  simp [Bool.and_assoc]

private def clipKeys : Nat → Nat → List Vertex → Keys → List (List Nat)
  | 0, _, _, _ => [[]]
  | n+1, lo, p, k =>
    (E19H3Case5TightOne.farTwoMasks.filter fun m => lo ≤ m).flatMap fun m =>
      let next := p ++ [row m]
      let k' := push k m
      if keyRoom k' n && room next n then (clipKeys n m next k').map (m :: ·) else []

private theorem clipKeys_eq (n lo : Nat) (p : List Vertex) :
    clipKeys n lo p (keys p) = clipped n lo p := by
  induction n generalizing lo p with
  | zero => rfl
  | succ n ih =>
    simp only [clipKeys,clipped]
    apply List.flatMap_congr
    intro m _
    rw [← keys_push,keyRoom_eq,ih]

private def keyedPrefix (n1 n2 count first : Nat) : List (List Vertex) :=
  ((E19H3Case5Schedules.profiles n1 n2).filter fitsBase).flatMap fun p =>
    if 2 * (count + 1) + outsideDeficit (n1 + n2) p ≤ 18 - 3 * n1 - 2 * n2 then
      let pre := p ++ [row first]
      ((clipKeys count first pre (keys pre)).map fun ms => pre ++ ms.map row).filter accept
    else []

theorem keyed_prefix_eq (n1 n2 count first : Nat) :
    clippedPrefix n1 n2 count first = keyedPrefix n1 n2 count first := by
  simp only [clippedPrefix,keyedPrefix,clipKeys_eq]

private def keyedSecond (n1 n2 count first second : Nat) : List (List Vertex) :=
  ((E19H3Case5Schedules.profiles n1 n2).filter fitsBase).flatMap fun p =>
    if 2 * (count + 2) + outsideDeficit (n1 + n2) p ≤ 18 - 3 * n1 - 2 * n2 ∧ first ≤ second then
      let pre := p ++ [row first,row second]
      if canFinish pre count then
        ((clipKeys count second pre (keys pre)).map fun ms => pre ++ ms.map row).filter accept
      else []
    else []

theorem keyed_second_eq (n1 n2 count first second : Nat) :
    clippedSecond n1 n2 count first second = keyedSecond n1 n2 count first second := by
  simp only [clippedSecond,keyedSecond,clipKeys_eq]

private theorem pack_snoc (f : Vertex → Bool) (p : List Vertex) (x : Vertex) :
    pack f (p ++ [x]) = pack f p + ((f x).toNat <<< p.length) := by
  induction p with
  | nil => cases hx : f x <;> simp [pack,hx,Bool.toNat,Nat.bit,Nat.shiftLeft_eq]
  | cons a p ih =>
    simp only [List.cons_append,pack,ih,List.length_cons,Nat.shiftLeft_eq,pow_succ]
    cases h : f a <;> simp [h,Nat.bit] <;> ring

private def columns (p : List Vertex) : List Nat := (List.range 6).map (col p)

private def pushColumns (cols : List Nat) (len m : Nat) : List Nat :=
  (List.range 6).map fun i => cols.getD i 0 + ((m.testBit i).toNat <<< len)

private theorem columns_push (p : List Vertex) (m : Nat) :
    columns (p ++ [row m]) = pushColumns (columns p) p.length m := by
  unfold pushColumns
  apply List.map_congr_left
  intro i hi
  have hb : i < (List.range 6).length := by simpa using List.mem_range.mp hi
  have hc : i < (columns p).length := by simpa only [columns,List.length_map] using hb
  rw [← List.getElem_eq_getD (h := hc)]
  simp [columns,col,pack_snoc,row]

private theorem budget_columns (p : List Vertex) (free : Nat) :
    packedBudget p free = budgetList (columns p) free := by
  simp only [packedBudget,withCols,force_eq,columns,show List.range 6 = [0,1,2,3,4,5] from rfl,
    List.map_cons,List.map_nil]

private def clipState : Nat → Nat → Keys → List Nat → Nat → List (List Nat)
  | 0, _, _, _, _ => [[]]
  | n+1, lo, k, cols, len =>
    (E19H3Case5TightOne.farTwoMasks.filter fun m => lo ≤ m).flatMap fun m =>
      let k' := push k m
      let cols' := pushColumns cols len m
      let len' := len+1
      if keyRoom k' n && budgetList cols' (n + (13 - (len'+n))) then
        (clipState n m k' cols' len').map (m :: ·)
      else []

private theorem clipState_eq (n lo : Nat) (p : List Vertex) :
    clipState n lo (keys p) (columns p) p.length = clipKeys n lo p (keys p) := by
  induction n generalizing lo p with
  | zero => rfl
  | succ n ih =>
    simp only [clipState,clipKeys]
    apply List.flatMap_congr
    intro m _
    have hl : (p ++ [row m]).length = p.length + 1 := by simp
    rw [← keys_push,← columns_push,← hl,← budget_columns,ih]
    rfl

private def cachedPrefix (n1 n2 count first : Nat) : List (List Vertex) :=
  ((E19H3Case5Schedules.profiles n1 n2).filter fitsBase).flatMap fun p =>
    if 2 * (count + 1) + outsideDeficit (n1 + n2) p ≤ 18 - 3 * n1 - 2 * n2 then
      let pre := p ++ [row first]
      ((clipState count first (keys pre) (columns pre) pre.length).map
        fun ms => pre ++ ms.map row).filter accept
    else []

theorem cached_prefix_eq (n1 n2 count first : Nat) :
    keyedPrefix n1 n2 count first = cachedPrefix n1 n2 count first := by
  simp only [keyedPrefix,cachedPrefix,clipState_eq]

private def cachedSecond (n1 n2 count first second : Nat) : List (List Vertex) :=
  ((E19H3Case5Schedules.profiles n1 n2).filter fitsBase).flatMap fun p =>
    if 2 * (count + 2) + outsideDeficit (n1 + n2) p ≤ 18 - 3 * n1 - 2 * n2 ∧ first ≤ second then
      let pre := p ++ [row first,row second]
      if canFinish pre count then
        ((clipState count second (keys pre) (columns pre) pre.length).map
          fun ms => pre ++ ms.map row).filter accept
      else []
    else []

theorem cached_second_eq (n1 n2 count first second : Nat) :
    keyedSecond n1 n2 count first second = cachedSecond n1 n2 count first second := by
  simp only [keyedSecond,cachedSecond,clipState_eq]

private theorem fold_flatMap {α β σ : Type} (f : α → List β) (g : σ → β → Option σ)
    (xs : List α) (s : σ) :
    (xs.flatMap f).foldlM g s = xs.foldlM (fun t x => (f x).foldlM g t) s := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih => simp only [List.flatMap_cons,List.foldlM_append,List.foldlM_cons,ih]

private def foldState {σ : Type} :
    Nat → Nat → Keys → List Nat → Nat → (σ → List Nat → Option σ) → σ → Option σ
  | 0, _, _, _, _, f, s => f s []
  | n+1, lo, k, cols, len, f, s =>
    (E19H3Case5TightOne.farTwoMasks.filter fun m => lo ≤ m).foldlM (fun z m =>
      let k' := push k m
      let cols' := pushColumns cols len m
      let len' := len+1
      if keyRoom k' n && budgetList cols' (n + (13 - (len'+n))) then
        foldState n m k' cols' len' (fun t ms => f t (m :: ms)) z
      else some z) s

private theorem fold_state_eq {σ : Type} (n lo : Nat) (ks : Keys) (cols : List Nat)
    (len : Nat) (f : σ → List Nat → Option σ) (s : σ) :
    foldState n lo ks cols len f s = (clipState n lo ks cols len).foldlM f s := by
  induction n generalizing lo ks cols len f s with
  | zero => simp [foldState,clipState]
  | succ n ih =>
    simp only [foldState,clipState,fold_flatMap]
    congr 1
    funext z m
    split <;> simp [*,ih,List.foldlM_map]

private def consume (fits : List Vertex → Nat → Bool) (z : List Nat) (p : List Vertex) : Option (List Nat) :=
  match z with
  | [] => none
  | i :: is => if fits p i then some is else none

private theorem consume_sound (fits : List Vertex → Nat → Bool)
    (ps : List (List Vertex)) (codes : List Nat)
    (h : ps.foldlM (consume fits) codes = some []) :
    E19H3SmallTables.zipAll fits ps codes = true := by
  induction ps generalizing codes with
  | nil =>
    change some codes = some [] at h
    cases h
    rfl
  | cons p ps ih =>
    cases codes with
    | nil => simp [consume] at h
    | cons i is =>
      by_cases hi : fits p i = true
      · have hp : ps.foldlM (consume fits) is = some [] := by simpa [consume,hi] using h
        simp [E19H3SmallTables.zipAll,hi,ih is hp]
      · simp [consume,Bool.eq_false_iff.mpr hi] at h

private def streamPrefix (fits : List Vertex → Nat → Bool) (n1 n2 count first : Nat)
    (codes : List Nat) : Option (List Nat) :=
  ((E19H3Case5Schedules.profiles n1 n2).filter fitsBase).foldlM (fun z p =>
    if 2 * (count + 1) + outsideDeficit (n1 + n2) p ≤ 18 - 3 * n1 - 2 * n2 then
      let pre := p ++ [row first]
      foldState count first (keys pre) (columns pre) pre.length (fun t ms =>
        let actual := pre ++ ms.map row
        if accept actual then consume fits t actual else some t) z
    else some z) codes

private def streamSecond (fits : List Vertex → Nat → Bool) (n1 n2 count first second : Nat)
    (codes : List Nat) : Option (List Nat) :=
  ((E19H3Case5Schedules.profiles n1 n2).filter fitsBase).foldlM (fun z p =>
    if 2 * (count + 2) + outsideDeficit (n1 + n2) p ≤ 18 - 3 * n1 - 2 * n2 ∧ first ≤ second then
      let pre := p ++ [row first,row second]
      if canFinish pre count then
        foldState count second (keys pre) (columns pre) pre.length (fun t ms =>
          let actual := pre ++ ms.map row
          if accept actual then consume fits t actual else some t) z
      else some z
    else some z) codes

theorem stream_prefix (fits : List Vertex → Nat → Bool) (n1 n2 count first : Nat) (codes : List Nat)
    (h : streamPrefix fits n1 n2 count first codes = some []) :
    E19H3SmallTables.zipAll fits (cachedPrefix n1 n2 count first) codes = true := by
  have he : (cachedPrefix n1 n2 count first).foldlM (consume fits) codes =
      streamPrefix fits n1 n2 count first codes := by
    unfold cachedPrefix streamPrefix
    rw [fold_flatMap]
    congr 1
    funext z p
    split
    · simp only [fold_state_eq,List.foldlM_filter,List.foldlM_map]
      rfl
    · rfl
  exact consume_sound _ _ _ (he.trans h)

theorem stream_second (fits : List Vertex → Nat → Bool) (n1 n2 count first second : Nat)
    (codes : List Nat) (h : streamSecond fits n1 n2 count first second codes = some []) :
    E19H3SmallTables.zipAll fits (cachedSecond n1 n2 count first second) codes = true := by
  have he : (cachedSecond n1 n2 count first second).foldlM (consume fits) codes =
      streamSecond fits n1 n2 count first second codes := by
    unfold cachedSecond streamSecond
    rw [fold_flatMap]
    congr 1
    funext z p
    split
    · dsimp only
      split
      · simp only [fold_state_eq,List.foldlM_filter,List.foldlM_map]
        rfl
      · rfl
    · rfl
  exact consume_sound _ _ _ (he.trans h)

private def cachedThird (n1 n2 count first second third : Nat) : List (List Vertex) :=
  ((E19H3Case5Schedules.profiles n1 n2).filter fitsBase).flatMap fun p =>
    if 2 * (count + 3) + outsideDeficit (n1 + n2) p ≤ 18 - 3 * n1 - 2 * n2 ∧
        first ≤ second ∧ second ≤ third then
      let before := p ++ [row first,row second]
      let pre := before ++ [row third]
      if canFinish before (count+1) then
        ((clipState count third (keys pre) (columns pre) pre.length).map
          fun ms => pre ++ ms.map row).filter accept
      else []
    else []

theorem mem_cachedThird (n1 n2 count first second : Nat) (p : List Vertex)
    (hp : p ∈ cachedSecond n1 n2 (count+1) first second) :
    ∃ third ∈ E19H3Case5TightOne.farTwoMasks, p ∈ cachedThird n1 n2 count first second third := by
  obtain ⟨q,hq,hp⟩ := List.mem_flatMap.mp hp
  split at hp
  next hbound =>
    dsimp only at hp
    split at hp
    next hcan =>
      obtain ⟨hm,hfit⟩ := List.mem_filter.mp hp
      obtain ⟨ys,hys,rfl⟩ := List.mem_map.mp hm
      simp only [clipState] at hys
      obtain ⟨third,ht,hys⟩ := List.mem_flatMap.mp hys
      obtain ⟨ht,hord⟩ := List.mem_filter.mp ht
      split at hys
      next _ =>
        obtain ⟨zs,hzs,rfl⟩ := List.mem_map.mp hys
        refine ⟨third,ht,List.mem_flatMap.mpr ⟨q,hq,?_⟩⟩
        have hguard : 2 * (count + 3) + outsideDeficit (n1 + n2) q ≤ 18 - 3 * n1 - 2 * n2 ∧
            first ≤ second ∧ second ≤ third := ⟨by omega,hbound.2,of_decide_eq_true hord⟩
        simp only [hguard,if_true,hcan]
        apply List.mem_filter.mpr
        refine ⟨List.mem_map.mpr ⟨zs,?_,?_⟩,hfit⟩
        · rw [keys_push,columns_push,show ((q ++ [row first,row second]) ++ [row third]).length =
            (q ++ [row first,row second]).length + 1 by simp]
          exact hzs
        · simp [List.map_cons,List.append_assoc]
      · simp at hys
    · simp at hp
  · simp at hp

private def streamThird (fits : List Vertex → Nat → Bool) (n1 n2 count first second third : Nat)
    (codes : List Nat) : Option (List Nat) :=
  ((E19H3Case5Schedules.profiles n1 n2).filter fitsBase).foldlM (fun z p =>
    if 2 * (count + 3) + outsideDeficit (n1 + n2) p ≤ 18 - 3 * n1 - 2 * n2 ∧
        first ≤ second ∧ second ≤ third then
      let before := p ++ [row first,row second]
      let pre := before ++ [row third]
      if canFinish before (count+1) then
        foldState count third (keys pre) (columns pre) pre.length (fun t ms =>
          let actual := pre ++ ms.map row
          if accept actual then consume fits t actual else some t) z
      else some z
    else some z) codes

theorem stream_third (fits : List Vertex → Nat → Bool) (n1 n2 count first second third : Nat)
    (codes : List Nat) (h : streamThird fits n1 n2 count first second third codes = some []) :
    E19H3SmallTables.zipAll fits (cachedThird n1 n2 count first second third) codes = true := by
  have he : (cachedThird n1 n2 count first second third).foldlM (consume fits) codes =
      streamThird fits n1 n2 count first second third codes := by
    unfold cachedThird streamThird
    rw [fold_flatMap]
    congr 1
    funext z p
    split
    · dsimp only
      split
      · simp only [fold_state_eq,List.foldlM_filter,List.foldlM_map]
        rfl
      · rfl
    · rfl
  exact consume_sound _ _ _ (he.trans h)

end E19H3Case5PackedGeometry
open E19H3Case5Schedules E19H3Case5ManyWitness E19H3Case5ProfileOrder

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1

private def profiles (g m k : Nat) : List (List Vertex) :=
  if k = 0 then E19H3Case5PackedGeometry.cachedPrefix (g / 100) (g / 10 % 10) (g % 10 - 1) m
  else E19H3Case5PackedGeometry.cachedSecond (g / 100) (g / 10 % 10) (g % 10 - 2) m k

private def Certificate (key : Nat × Nat × Nat) : Prop :=
  ∀ p ∈ profiles key.1 key.2.1 key.2.2, ∃ w, checkManySchedule p w = true

private def Need (group : List (Nat × Nat × Nat)) : Prop := ∀ key ∈ group, Certificate key

private def group1 : List (Nat × Nat × Nat) := [(115, 3, 10), (115, 3, 12), (115, 3, 17), (115, 3, 20), (115, 5, 6), (115, 5, 9), (115, 5, 24), (115, 6, 10), (115, 10, 0), (115, 12, 0), (115, 18, 0), (125, 3, 17), (125, 20, 0), (205, 3, 0), (205, 5, 0), (215, 12, 0)]
theorem group1_eq : group1 = [(115, 3, 10), (115, 3, 12), (115, 3, 17), (115, 3, 20), (115, 5, 6), (115, 5, 9), (115, 5, 24), (115, 6, 10), (115, 10, 0), (115, 12, 0), (115, 18, 0), (125, 3, 17), (125, 20, 0), (205, 3, 0), (205, 5, 0), (215, 12, 0)] := rfl

private def group2 : List (Nat × Nat × Nat) := [(115, 3, 3), (115, 3, 9), (115, 5, 5), (115, 5, 18), (115, 6, 20), (115, 6, 24), (115, 9, 0), (115, 17, 0), (115, 24, 0), (125, 3, 9), (125, 3, 10), (125, 3, 20), (125, 5, 0), (125, 10, 0), (205, 17, 0), (205, 24, 0), (215, 5, 0), (215, 9, 0)]
theorem group2_eq : group2 = [(115, 3, 3), (115, 3, 9), (115, 5, 5), (115, 5, 18), (115, 6, 20), (115, 6, 24), (115, 9, 0), (115, 17, 0), (115, 24, 0), (125, 3, 9), (125, 3, 10), (125, 3, 20), (125, 5, 0), (125, 10, 0), (205, 17, 0), (205, 24, 0), (215, 5, 0), (215, 9, 0)] := rfl

private def group3 : List (Nat × Nat × Nat) := [(115, 3, 24), (115, 3, 33), (115, 3, 34), (115, 3, 36), (115, 3, 40), (115, 3, 48), (115, 5, 3), (115, 5, 17), (115, 5, 33), (115, 5, 34), (115, 5, 36), (115, 5, 40), (115, 5, 48), (115, 6, 3), (115, 6, 5), (115, 6, 6), (115, 6, 9), (115, 6, 17), (115, 6, 33), (115, 6, 34), (115, 6, 36), (115, 6, 40), (115, 6, 48), (115, 33, 0), (115, 34, 0), (115, 36, 0), (115, 40, 0), (115, 48, 0), (125, 3, 6), (125, 3, 18), (125, 3, 33), (125, 3, 34), (125, 3, 36), (125, 3, 40), (125, 3, 48), (125, 6, 0), (125, 12, 0), (125, 18, 0), (125, 24, 0), (125, 33, 0), (125, 34, 0), (125, 36, 0), (125, 40, 0), (125, 48, 0), (205, 6, 0), (205, 10, 0), (205, 12, 0), (205, 20, 0), (205, 33, 0), (205, 34, 0), (205, 36, 0), (205, 40, 0), (205, 48, 0), (215, 3, 0), (215, 6, 0), (215, 10, 0), (215, 17, 0), (215, 18, 0), (215, 20, 0), (215, 24, 0), (215, 33, 0), (215, 34, 0), (215, 36, 0), (215, 40, 0), (215, 48, 0)]
theorem group3_eq : group3 = [(115, 3, 24), (115, 3, 33), (115, 3, 34), (115, 3, 36), (115, 3, 40), (115, 3, 48), (115, 5, 3), (115, 5, 17), (115, 5, 33), (115, 5, 34), (115, 5, 36), (115, 5, 40), (115, 5, 48), (115, 6, 3), (115, 6, 5), (115, 6, 6), (115, 6, 9), (115, 6, 17), (115, 6, 33), (115, 6, 34), (115, 6, 36), (115, 6, 40), (115, 6, 48), (115, 33, 0), (115, 34, 0), (115, 36, 0), (115, 40, 0), (115, 48, 0), (125, 3, 6), (125, 3, 18), (125, 3, 33), (125, 3, 34), (125, 3, 36), (125, 3, 40), (125, 3, 48), (125, 6, 0), (125, 12, 0), (125, 18, 0), (125, 24, 0), (125, 33, 0), (125, 34, 0), (125, 36, 0), (125, 40, 0), (125, 48, 0), (205, 6, 0), (205, 10, 0), (205, 12, 0), (205, 20, 0), (205, 33, 0), (205, 34, 0), (205, 36, 0), (205, 40, 0), (205, 48, 0), (215, 3, 0), (215, 6, 0), (215, 10, 0), (215, 17, 0), (215, 18, 0), (215, 20, 0), (215, 24, 0), (215, 33, 0), (215, 34, 0), (215, 36, 0), (215, 40, 0), (215, 48, 0)] := rfl

private def group4 : List (Nat × Nat × Nat) := [(115, 3, 5), (115, 3, 6), (115, 3, 18), (115, 5, 10), (115, 5, 12), (115, 5, 20), (115, 6, 12), (115, 6, 18), (115, 20, 0), (125, 3, 3), (125, 3, 5), (125, 3, 12), (125, 3, 24), (125, 9, 0), (125, 17, 0), (205, 9, 0), (205, 18, 0)]
theorem group4_eq : group4 = [(115, 3, 5), (115, 3, 6), (115, 3, 18), (115, 5, 10), (115, 5, 12), (115, 5, 20), (115, 6, 12), (115, 6, 18), (115, 20, 0), (125, 3, 3), (125, 3, 5), (125, 3, 12), (125, 3, 24), (125, 9, 0), (125, 17, 0), (205, 9, 0), (205, 18, 0)] := rfl

private theorem cover205 (h1 : Need group1) (h2 : Need group2)
    (h3 : Need group3) (h4 : Need group4)
    (p : List Vertex) (hp : p ∈ orderedProfiles 2 0 5) :
    ∃ w, checkManySchedule p w = true := by
  obtain ⟨m,hm,hp⟩ := mem_orderedPrefixProfiles 2 0 4 p hp
  simp only [E19H3Case5TightOne.farTwoMasks,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at hp
    have covered := h1 (205,3,0) (by decide)
    change ∀ pp ∈ profiles 205 3 0, ∃ w, checkManySchedule pp w = true at covered
    simp only [profiles,if_pos rfl,show (205 / 100 : Nat) = 2 from rfl,
      show (205 / 10 % 10 : Nat) = 0 from rfl,
      show (205 % 10 - 1 : Nat) = 4 from rfl] at covered
    exact covered p hp
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at hp
    have covered := h1 (205,5,0) (by decide)
    change ∀ pp ∈ profiles 205 5 0, ∃ w, checkManySchedule pp w = true at covered
    simp only [profiles,if_pos rfl,show (205 / 100 : Nat) = 2 from rfl,
      show (205 / 10 % 10 : Nat) = 0 from rfl,
      show (205 % 10 - 1 : Nat) = 4 from rfl] at covered
    exact covered p hp
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at hp
    have covered := h3 (205,6,0) (by decide)
    change ∀ pp ∈ profiles 205 6 0, ∃ w, checkManySchedule pp w = true at covered
    simp only [profiles,if_pos rfl,show (205 / 100 : Nat) = 2 from rfl,
      show (205 / 10 % 10 : Nat) = 0 from rfl,
      show (205 % 10 - 1 : Nat) = 4 from rfl] at covered
    exact covered p hp
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at hp
    have covered := h4 (205,9,0) (by decide)
    change ∀ pp ∈ profiles 205 9 0, ∃ w, checkManySchedule pp w = true at covered
    simp only [profiles,if_pos rfl,show (205 / 100 : Nat) = 2 from rfl,
      show (205 / 10 % 10 : Nat) = 0 from rfl,
      show (205 % 10 - 1 : Nat) = 4 from rfl] at covered
    exact covered p hp
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at hp
    have covered := h3 (205,10,0) (by decide)
    change ∀ pp ∈ profiles 205 10 0, ∃ w, checkManySchedule pp w = true at covered
    simp only [profiles,if_pos rfl,show (205 / 100 : Nat) = 2 from rfl,
      show (205 / 10 % 10 : Nat) = 0 from rfl,
      show (205 % 10 - 1 : Nat) = 4 from rfl] at covered
    exact covered p hp
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at hp
    have covered := h3 (205,12,0) (by decide)
    change ∀ pp ∈ profiles 205 12 0, ∃ w, checkManySchedule pp w = true at covered
    simp only [profiles,if_pos rfl,show (205 / 100 : Nat) = 2 from rfl,
      show (205 / 10 % 10 : Nat) = 0 from rfl,
      show (205 % 10 - 1 : Nat) = 4 from rfl] at covered
    exact covered p hp
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at hp
    have covered := h2 (205,17,0) (by decide)
    change ∀ pp ∈ profiles 205 17 0, ∃ w, checkManySchedule pp w = true at covered
    simp only [profiles,if_pos rfl,show (205 / 100 : Nat) = 2 from rfl,
      show (205 / 10 % 10 : Nat) = 0 from rfl,
      show (205 % 10 - 1 : Nat) = 4 from rfl] at covered
    exact covered p hp
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at hp
    have covered := h4 (205,18,0) (by decide)
    change ∀ pp ∈ profiles 205 18 0, ∃ w, checkManySchedule pp w = true at covered
    simp only [profiles,if_pos rfl,show (205 / 100 : Nat) = 2 from rfl,
      show (205 / 10 % 10 : Nat) = 0 from rfl,
      show (205 % 10 - 1 : Nat) = 4 from rfl] at covered
    exact covered p hp
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at hp
    have covered := h3 (205,20,0) (by decide)
    change ∀ pp ∈ profiles 205 20 0, ∃ w, checkManySchedule pp w = true at covered
    simp only [profiles,if_pos rfl,show (205 / 100 : Nat) = 2 from rfl,
      show (205 / 10 % 10 : Nat) = 0 from rfl,
      show (205 % 10 - 1 : Nat) = 4 from rfl] at covered
    exact covered p hp
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at hp
    have covered := h2 (205,24,0) (by decide)
    change ∀ pp ∈ profiles 205 24 0, ∃ w, checkManySchedule pp w = true at covered
    simp only [profiles,if_pos rfl,show (205 / 100 : Nat) = 2 from rfl,
      show (205 / 10 % 10 : Nat) = 0 from rfl,
      show (205 % 10 - 1 : Nat) = 4 from rfl] at covered
    exact covered p hp
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at hp
    have covered := h3 (205,33,0) (by decide)
    change ∀ pp ∈ profiles 205 33 0, ∃ w, checkManySchedule pp w = true at covered
    simp only [profiles,if_pos rfl,show (205 / 100 : Nat) = 2 from rfl,
      show (205 / 10 % 10 : Nat) = 0 from rfl,
      show (205 % 10 - 1 : Nat) = 4 from rfl] at covered
    exact covered p hp
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at hp
    have covered := h3 (205,34,0) (by decide)
    change ∀ pp ∈ profiles 205 34 0, ∃ w, checkManySchedule pp w = true at covered
    simp only [profiles,if_pos rfl,show (205 / 100 : Nat) = 2 from rfl,
      show (205 / 10 % 10 : Nat) = 0 from rfl,
      show (205 % 10 - 1 : Nat) = 4 from rfl] at covered
    exact covered p hp
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at hp
    have covered := h3 (205,36,0) (by decide)
    change ∀ pp ∈ profiles 205 36 0, ∃ w, checkManySchedule pp w = true at covered
    simp only [profiles,if_pos rfl,show (205 / 100 : Nat) = 2 from rfl,
      show (205 / 10 % 10 : Nat) = 0 from rfl,
      show (205 % 10 - 1 : Nat) = 4 from rfl] at covered
    exact covered p hp
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at hp
    have covered := h3 (205,40,0) (by decide)
    change ∀ pp ∈ profiles 205 40 0, ∃ w, checkManySchedule pp w = true at covered
    simp only [profiles,if_pos rfl,show (205 / 100 : Nat) = 2 from rfl,
      show (205 / 10 % 10 : Nat) = 0 from rfl,
      show (205 % 10 - 1 : Nat) = 4 from rfl] at covered
    exact covered p hp
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at hp
    have covered := h3 (205,48,0) (by decide)
    change ∀ pp ∈ profiles 205 48 0, ∃ w, checkManySchedule pp w = true at covered
    simp only [profiles,if_pos rfl,show (205 / 100 : Nat) = 2 from rfl,
      show (205 / 10 % 10 : Nat) = 0 from rfl,
      show (205 % 10 - 1 : Nat) = 4 from rfl] at covered
    exact covered p hp

private theorem cover215 (h1 : Need group1) (h2 : Need group2)
    (h3 : Need group3) (h4 : Need group4)
    (p : List Vertex) (hp : p ∈ orderedProfiles 2 1 5) :
    ∃ w, checkManySchedule p w = true := by
  obtain ⟨m,hm,hp⟩ := mem_orderedPrefixProfiles 2 1 4 p hp
  simp only [E19H3Case5TightOne.farTwoMasks,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at hp
    have covered := h3 (215,3,0) (by decide)
    change ∀ pp ∈ profiles 215 3 0, ∃ w, checkManySchedule pp w = true at covered
    simp only [profiles,if_pos rfl,show (215 / 100 : Nat) = 2 from rfl,
      show (215 / 10 % 10 : Nat) = 1 from rfl,
      show (215 % 10 - 1 : Nat) = 4 from rfl] at covered
    exact covered p hp
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at hp
    have covered := h2 (215,5,0) (by decide)
    change ∀ pp ∈ profiles 215 5 0, ∃ w, checkManySchedule pp w = true at covered
    simp only [profiles,if_pos rfl,show (215 / 100 : Nat) = 2 from rfl,
      show (215 / 10 % 10 : Nat) = 1 from rfl,
      show (215 % 10 - 1 : Nat) = 4 from rfl] at covered
    exact covered p hp
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at hp
    have covered := h3 (215,6,0) (by decide)
    change ∀ pp ∈ profiles 215 6 0, ∃ w, checkManySchedule pp w = true at covered
    simp only [profiles,if_pos rfl,show (215 / 100 : Nat) = 2 from rfl,
      show (215 / 10 % 10 : Nat) = 1 from rfl,
      show (215 % 10 - 1 : Nat) = 4 from rfl] at covered
    exact covered p hp
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at hp
    have covered := h2 (215,9,0) (by decide)
    change ∀ pp ∈ profiles 215 9 0, ∃ w, checkManySchedule pp w = true at covered
    simp only [profiles,if_pos rfl,show (215 / 100 : Nat) = 2 from rfl,
      show (215 / 10 % 10 : Nat) = 1 from rfl,
      show (215 % 10 - 1 : Nat) = 4 from rfl] at covered
    exact covered p hp
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at hp
    have covered := h3 (215,10,0) (by decide)
    change ∀ pp ∈ profiles 215 10 0, ∃ w, checkManySchedule pp w = true at covered
    simp only [profiles,if_pos rfl,show (215 / 100 : Nat) = 2 from rfl,
      show (215 / 10 % 10 : Nat) = 1 from rfl,
      show (215 % 10 - 1 : Nat) = 4 from rfl] at covered
    exact covered p hp
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at hp
    have covered := h1 (215,12,0) (by decide)
    change ∀ pp ∈ profiles 215 12 0, ∃ w, checkManySchedule pp w = true at covered
    simp only [profiles,if_pos rfl,show (215 / 100 : Nat) = 2 from rfl,
      show (215 / 10 % 10 : Nat) = 1 from rfl,
      show (215 % 10 - 1 : Nat) = 4 from rfl] at covered
    exact covered p hp
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at hp
    have covered := h3 (215,17,0) (by decide)
    change ∀ pp ∈ profiles 215 17 0, ∃ w, checkManySchedule pp w = true at covered
    simp only [profiles,if_pos rfl,show (215 / 100 : Nat) = 2 from rfl,
      show (215 / 10 % 10 : Nat) = 1 from rfl,
      show (215 % 10 - 1 : Nat) = 4 from rfl] at covered
    exact covered p hp
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at hp
    have covered := h3 (215,18,0) (by decide)
    change ∀ pp ∈ profiles 215 18 0, ∃ w, checkManySchedule pp w = true at covered
    simp only [profiles,if_pos rfl,show (215 / 100 : Nat) = 2 from rfl,
      show (215 / 10 % 10 : Nat) = 1 from rfl,
      show (215 % 10 - 1 : Nat) = 4 from rfl] at covered
    exact covered p hp
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at hp
    have covered := h3 (215,20,0) (by decide)
    change ∀ pp ∈ profiles 215 20 0, ∃ w, checkManySchedule pp w = true at covered
    simp only [profiles,if_pos rfl,show (215 / 100 : Nat) = 2 from rfl,
      show (215 / 10 % 10 : Nat) = 1 from rfl,
      show (215 % 10 - 1 : Nat) = 4 from rfl] at covered
    exact covered p hp
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at hp
    have covered := h3 (215,24,0) (by decide)
    change ∀ pp ∈ profiles 215 24 0, ∃ w, checkManySchedule pp w = true at covered
    simp only [profiles,if_pos rfl,show (215 / 100 : Nat) = 2 from rfl,
      show (215 / 10 % 10 : Nat) = 1 from rfl,
      show (215 % 10 - 1 : Nat) = 4 from rfl] at covered
    exact covered p hp
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at hp
    have covered := h3 (215,33,0) (by decide)
    change ∀ pp ∈ profiles 215 33 0, ∃ w, checkManySchedule pp w = true at covered
    simp only [profiles,if_pos rfl,show (215 / 100 : Nat) = 2 from rfl,
      show (215 / 10 % 10 : Nat) = 1 from rfl,
      show (215 % 10 - 1 : Nat) = 4 from rfl] at covered
    exact covered p hp
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at hp
    have covered := h3 (215,34,0) (by decide)
    change ∀ pp ∈ profiles 215 34 0, ∃ w, checkManySchedule pp w = true at covered
    simp only [profiles,if_pos rfl,show (215 / 100 : Nat) = 2 from rfl,
      show (215 / 10 % 10 : Nat) = 1 from rfl,
      show (215 % 10 - 1 : Nat) = 4 from rfl] at covered
    exact covered p hp
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at hp
    have covered := h3 (215,36,0) (by decide)
    change ∀ pp ∈ profiles 215 36 0, ∃ w, checkManySchedule pp w = true at covered
    simp only [profiles,if_pos rfl,show (215 / 100 : Nat) = 2 from rfl,
      show (215 / 10 % 10 : Nat) = 1 from rfl,
      show (215 % 10 - 1 : Nat) = 4 from rfl] at covered
    exact covered p hp
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at hp
    have covered := h3 (215,40,0) (by decide)
    change ∀ pp ∈ profiles 215 40 0, ∃ w, checkManySchedule pp w = true at covered
    simp only [profiles,if_pos rfl,show (215 / 100 : Nat) = 2 from rfl,
      show (215 / 10 % 10 : Nat) = 1 from rfl,
      show (215 % 10 - 1 : Nat) = 4 from rfl] at covered
    exact covered p hp
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at hp
    have covered := h3 (215,48,0) (by decide)
    change ∀ pp ∈ profiles 215 48 0, ∃ w, checkManySchedule pp w = true at covered
    simp only [profiles,if_pos rfl,show (215 / 100 : Nat) = 2 from rfl,
      show (215 / 10 % 10 : Nat) = 1 from rfl,
      show (215 % 10 - 1 : Nat) = 4 from rfl] at covered
    exact covered p hp

private theorem cover115 (h1 : Need group1) (h2 : Need group2)
    (h3 : Need group3) (h4 : Need group4)
    (p : List Vertex) (hp : p ∈ orderedProfiles 1 1 5) :
    ∃ w, checkManySchedule p w = true := by
  obtain ⟨m,hm,hp⟩ := mem_orderedPrefixProfiles 1 1 4 p hp
  simp only [E19H3Case5TightOne.farTwoMasks,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl

  · obtain ⟨k,hk,hp⟩ := E19H3Case5OrderPrune.mem_prunedSecond 1 1 3 3 p hp
    rw [E19H3Case5PackedGeometry.clipped_second_eq,E19H3Case5PackedGeometry.keyed_second_eq,
      E19H3Case5PackedGeometry.cached_second_eq] at hp
    simp only [E19H3Case5TightOne.farTwoMasks,List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have covered := h2 (115,3,3) (by decide)
      change ∀ pp ∈ profiles 115 3 3, ∃ w, checkManySchedule pp w = true at covered
      simp only [profiles,show ¬ (3 : Nat) = 0 by decide,if_false,
        show (115 / 100 : Nat) = 1 from rfl,
        show (115 / 10 % 10 : Nat) = 1 from rfl,
        show (115 % 10 - 2 : Nat) = 3 from rfl] at covered
      exact covered p hp
    · have covered := h4 (115,3,5) (by decide)
      change ∀ pp ∈ profiles 115 3 5, ∃ w, checkManySchedule pp w = true at covered
      simp only [profiles,show ¬ (5 : Nat) = 0 by decide,if_false,
        show (115 / 100 : Nat) = 1 from rfl,
        show (115 / 10 % 10 : Nat) = 1 from rfl,
        show (115 % 10 - 2 : Nat) = 3 from rfl] at covered
      exact covered p hp
    · have covered := h4 (115,3,6) (by decide)
      change ∀ pp ∈ profiles 115 3 6, ∃ w, checkManySchedule pp w = true at covered
      simp only [profiles,show ¬ (6 : Nat) = 0 by decide,if_false,
        show (115 / 100 : Nat) = 1 from rfl,
        show (115 / 10 % 10 : Nat) = 1 from rfl,
        show (115 % 10 - 2 : Nat) = 3 from rfl] at covered
      exact covered p hp
    · have covered := h2 (115,3,9) (by decide)
      change ∀ pp ∈ profiles 115 3 9, ∃ w, checkManySchedule pp w = true at covered
      simp only [profiles,show ¬ (9 : Nat) = 0 by decide,if_false,
        show (115 / 100 : Nat) = 1 from rfl,
        show (115 / 10 % 10 : Nat) = 1 from rfl,
        show (115 % 10 - 2 : Nat) = 3 from rfl] at covered
      exact covered p hp
    · have covered := h1 (115,3,10) (by decide)
      change ∀ pp ∈ profiles 115 3 10, ∃ w, checkManySchedule pp w = true at covered
      simp only [profiles,show ¬ (10 : Nat) = 0 by decide,if_false,
        show (115 / 100 : Nat) = 1 from rfl,
        show (115 / 10 % 10 : Nat) = 1 from rfl,
        show (115 % 10 - 2 : Nat) = 3 from rfl] at covered
      exact covered p hp
    · have covered := h1 (115,3,12) (by decide)
      change ∀ pp ∈ profiles 115 3 12, ∃ w, checkManySchedule pp w = true at covered
      simp only [profiles,show ¬ (12 : Nat) = 0 by decide,if_false,
        show (115 / 100 : Nat) = 1 from rfl,
        show (115 / 10 % 10 : Nat) = 1 from rfl,
        show (115 % 10 - 2 : Nat) = 3 from rfl] at covered
      exact covered p hp
    · have covered := h1 (115,3,17) (by decide)
      change ∀ pp ∈ profiles 115 3 17, ∃ w, checkManySchedule pp w = true at covered
      simp only [profiles,show ¬ (17 : Nat) = 0 by decide,if_false,
        show (115 / 100 : Nat) = 1 from rfl,
        show (115 / 10 % 10 : Nat) = 1 from rfl,
        show (115 % 10 - 2 : Nat) = 3 from rfl] at covered
      exact covered p hp
    · have covered := h4 (115,3,18) (by decide)
      change ∀ pp ∈ profiles 115 3 18, ∃ w, checkManySchedule pp w = true at covered
      simp only [profiles,show ¬ (18 : Nat) = 0 by decide,if_false,
        show (115 / 100 : Nat) = 1 from rfl,
        show (115 / 10 % 10 : Nat) = 1 from rfl,
        show (115 % 10 - 2 : Nat) = 3 from rfl] at covered
      exact covered p hp
    · have covered := h1 (115,3,20) (by decide)
      change ∀ pp ∈ profiles 115 3 20, ∃ w, checkManySchedule pp w = true at covered
      simp only [profiles,show ¬ (20 : Nat) = 0 by decide,if_false,
        show (115 / 100 : Nat) = 1 from rfl,
        show (115 / 10 % 10 : Nat) = 1 from rfl,
        show (115 % 10 - 2 : Nat) = 3 from rfl] at covered
      exact covered p hp
    · have covered := h3 (115,3,24) (by decide)
      change ∀ pp ∈ profiles 115 3 24, ∃ w, checkManySchedule pp w = true at covered
      simp only [profiles,show ¬ (24 : Nat) = 0 by decide,if_false,
        show (115 / 100 : Nat) = 1 from rfl,
        show (115 / 10 % 10 : Nat) = 1 from rfl,
        show (115 % 10 - 2 : Nat) = 3 from rfl] at covered
      exact covered p hp
    · have covered := h3 (115,3,33) (by decide)
      change ∀ pp ∈ profiles 115 3 33, ∃ w, checkManySchedule pp w = true at covered
      simp only [profiles,show ¬ (33 : Nat) = 0 by decide,if_false,
        show (115 / 100 : Nat) = 1 from rfl,
        show (115 / 10 % 10 : Nat) = 1 from rfl,
        show (115 % 10 - 2 : Nat) = 3 from rfl] at covered
      exact covered p hp
    · have covered := h3 (115,3,34) (by decide)
      change ∀ pp ∈ profiles 115 3 34, ∃ w, checkManySchedule pp w = true at covered
      simp only [profiles,show ¬ (34 : Nat) = 0 by decide,if_false,
        show (115 / 100 : Nat) = 1 from rfl,
        show (115 / 10 % 10 : Nat) = 1 from rfl,
        show (115 % 10 - 2 : Nat) = 3 from rfl] at covered
      exact covered p hp
    · have covered := h3 (115,3,36) (by decide)
      change ∀ pp ∈ profiles 115 3 36, ∃ w, checkManySchedule pp w = true at covered
      simp only [profiles,show ¬ (36 : Nat) = 0 by decide,if_false,
        show (115 / 100 : Nat) = 1 from rfl,
        show (115 / 10 % 10 : Nat) = 1 from rfl,
        show (115 % 10 - 2 : Nat) = 3 from rfl] at covered
      exact covered p hp
    · have covered := h3 (115,3,40) (by decide)
      change ∀ pp ∈ profiles 115 3 40, ∃ w, checkManySchedule pp w = true at covered
      simp only [profiles,show ¬ (40 : Nat) = 0 by decide,if_false,
        show (115 / 100 : Nat) = 1 from rfl,
        show (115 / 10 % 10 : Nat) = 1 from rfl,
        show (115 % 10 - 2 : Nat) = 3 from rfl] at covered
      exact covered p hp
    · have covered := h3 (115,3,48) (by decide)
      change ∀ pp ∈ profiles 115 3 48, ∃ w, checkManySchedule pp w = true at covered
      simp only [profiles,show ¬ (48 : Nat) = 0 by decide,if_false,
        show (115 / 100 : Nat) = 1 from rfl,
        show (115 / 10 % 10 : Nat) = 1 from rfl,
        show (115 % 10 - 2 : Nat) = 3 from rfl] at covered
      exact covered p hp

  · obtain ⟨k,hk,hp⟩ := E19H3Case5OrderPrune.mem_prunedSecond 1 1 3 5 p hp
    rw [E19H3Case5PackedGeometry.clipped_second_eq,E19H3Case5PackedGeometry.keyed_second_eq,
      E19H3Case5PackedGeometry.cached_second_eq] at hp
    simp only [E19H3Case5TightOne.farTwoMasks,List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have covered := h3 (115,5,3) (by decide)
      change ∀ pp ∈ profiles 115 5 3, ∃ w, checkManySchedule pp w = true at covered
      simp only [profiles,show ¬ (3 : Nat) = 0 by decide,if_false,
        show (115 / 100 : Nat) = 1 from rfl,
        show (115 / 10 % 10 : Nat) = 1 from rfl,
        show (115 % 10 - 2 : Nat) = 3 from rfl] at covered
      exact covered p hp
    · have covered := h2 (115,5,5) (by decide)
      change ∀ pp ∈ profiles 115 5 5, ∃ w, checkManySchedule pp w = true at covered
      simp only [profiles,show ¬ (5 : Nat) = 0 by decide,if_false,
        show (115 / 100 : Nat) = 1 from rfl,
        show (115 / 10 % 10 : Nat) = 1 from rfl,
        show (115 % 10 - 2 : Nat) = 3 from rfl] at covered
      exact covered p hp
    · have covered := h1 (115,5,6) (by decide)
      change ∀ pp ∈ profiles 115 5 6, ∃ w, checkManySchedule pp w = true at covered
      simp only [profiles,show ¬ (6 : Nat) = 0 by decide,if_false,
        show (115 / 100 : Nat) = 1 from rfl,
        show (115 / 10 % 10 : Nat) = 1 from rfl,
        show (115 % 10 - 2 : Nat) = 3 from rfl] at covered
      exact covered p hp
    · have covered := h1 (115,5,9) (by decide)
      change ∀ pp ∈ profiles 115 5 9, ∃ w, checkManySchedule pp w = true at covered
      simp only [profiles,show ¬ (9 : Nat) = 0 by decide,if_false,
        show (115 / 100 : Nat) = 1 from rfl,
        show (115 / 10 % 10 : Nat) = 1 from rfl,
        show (115 % 10 - 2 : Nat) = 3 from rfl] at covered
      exact covered p hp
    · have covered := h4 (115,5,10) (by decide)
      change ∀ pp ∈ profiles 115 5 10, ∃ w, checkManySchedule pp w = true at covered
      simp only [profiles,show ¬ (10 : Nat) = 0 by decide,if_false,
        show (115 / 100 : Nat) = 1 from rfl,
        show (115 / 10 % 10 : Nat) = 1 from rfl,
        show (115 % 10 - 2 : Nat) = 3 from rfl] at covered
      exact covered p hp
    · have covered := h4 (115,5,12) (by decide)
      change ∀ pp ∈ profiles 115 5 12, ∃ w, checkManySchedule pp w = true at covered
      simp only [profiles,show ¬ (12 : Nat) = 0 by decide,if_false,
        show (115 / 100 : Nat) = 1 from rfl,
        show (115 / 10 % 10 : Nat) = 1 from rfl,
        show (115 % 10 - 2 : Nat) = 3 from rfl] at covered
      exact covered p hp
    · have covered := h3 (115,5,17) (by decide)
      change ∀ pp ∈ profiles 115 5 17, ∃ w, checkManySchedule pp w = true at covered
      simp only [profiles,show ¬ (17 : Nat) = 0 by decide,if_false,
        show (115 / 100 : Nat) = 1 from rfl,
        show (115 / 10 % 10 : Nat) = 1 from rfl,
        show (115 % 10 - 2 : Nat) = 3 from rfl] at covered
      exact covered p hp
    · have covered := h2 (115,5,18) (by decide)
      change ∀ pp ∈ profiles 115 5 18, ∃ w, checkManySchedule pp w = true at covered
      simp only [profiles,show ¬ (18 : Nat) = 0 by decide,if_false,
        show (115 / 100 : Nat) = 1 from rfl,
        show (115 / 10 % 10 : Nat) = 1 from rfl,
        show (115 % 10 - 2 : Nat) = 3 from rfl] at covered
      exact covered p hp
    · have covered := h4 (115,5,20) (by decide)
      change ∀ pp ∈ profiles 115 5 20, ∃ w, checkManySchedule pp w = true at covered
      simp only [profiles,show ¬ (20 : Nat) = 0 by decide,if_false,
        show (115 / 100 : Nat) = 1 from rfl,
        show (115 / 10 % 10 : Nat) = 1 from rfl,
        show (115 % 10 - 2 : Nat) = 3 from rfl] at covered
      exact covered p hp
    · have covered := h1 (115,5,24) (by decide)
      change ∀ pp ∈ profiles 115 5 24, ∃ w, checkManySchedule pp w = true at covered
      simp only [profiles,show ¬ (24 : Nat) = 0 by decide,if_false,
        show (115 / 100 : Nat) = 1 from rfl,
        show (115 / 10 % 10 : Nat) = 1 from rfl,
        show (115 % 10 - 2 : Nat) = 3 from rfl] at covered
      exact covered p hp
    · have covered := h3 (115,5,33) (by decide)
      change ∀ pp ∈ profiles 115 5 33, ∃ w, checkManySchedule pp w = true at covered
      simp only [profiles,show ¬ (33 : Nat) = 0 by decide,if_false,
        show (115 / 100 : Nat) = 1 from rfl,
        show (115 / 10 % 10 : Nat) = 1 from rfl,
        show (115 % 10 - 2 : Nat) = 3 from rfl] at covered
      exact covered p hp
    · have covered := h3 (115,5,34) (by decide)
      change ∀ pp ∈ profiles 115 5 34, ∃ w, checkManySchedule pp w = true at covered
      simp only [profiles,show ¬ (34 : Nat) = 0 by decide,if_false,
        show (115 / 100 : Nat) = 1 from rfl,
        show (115 / 10 % 10 : Nat) = 1 from rfl,
        show (115 % 10 - 2 : Nat) = 3 from rfl] at covered
      exact covered p hp
    · have covered := h3 (115,5,36) (by decide)
      change ∀ pp ∈ profiles 115 5 36, ∃ w, checkManySchedule pp w = true at covered
      simp only [profiles,show ¬ (36 : Nat) = 0 by decide,if_false,
        show (115 / 100 : Nat) = 1 from rfl,
        show (115 / 10 % 10 : Nat) = 1 from rfl,
        show (115 % 10 - 2 : Nat) = 3 from rfl] at covered
      exact covered p hp
    · have covered := h3 (115,5,40) (by decide)
      change ∀ pp ∈ profiles 115 5 40, ∃ w, checkManySchedule pp w = true at covered
      simp only [profiles,show ¬ (40 : Nat) = 0 by decide,if_false,
        show (115 / 100 : Nat) = 1 from rfl,
        show (115 / 10 % 10 : Nat) = 1 from rfl,
        show (115 % 10 - 2 : Nat) = 3 from rfl] at covered
      exact covered p hp
    · have covered := h3 (115,5,48) (by decide)
      change ∀ pp ∈ profiles 115 5 48, ∃ w, checkManySchedule pp w = true at covered
      simp only [profiles,show ¬ (48 : Nat) = 0 by decide,if_false,
        show (115 / 100 : Nat) = 1 from rfl,
        show (115 / 10 % 10 : Nat) = 1 from rfl,
        show (115 % 10 - 2 : Nat) = 3 from rfl] at covered
      exact covered p hp

  · obtain ⟨k,hk,hp⟩ := E19H3Case5OrderPrune.mem_prunedSecond 1 1 3 6 p hp
    rw [E19H3Case5PackedGeometry.clipped_second_eq,E19H3Case5PackedGeometry.keyed_second_eq,
      E19H3Case5PackedGeometry.cached_second_eq] at hp
    simp only [E19H3Case5TightOne.farTwoMasks,List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have covered := h3 (115,6,3) (by decide)
      change ∀ pp ∈ profiles 115 6 3, ∃ w, checkManySchedule pp w = true at covered
      simp only [profiles,show ¬ (3 : Nat) = 0 by decide,if_false,
        show (115 / 100 : Nat) = 1 from rfl,
        show (115 / 10 % 10 : Nat) = 1 from rfl,
        show (115 % 10 - 2 : Nat) = 3 from rfl] at covered
      exact covered p hp
    · have covered := h3 (115,6,5) (by decide)
      change ∀ pp ∈ profiles 115 6 5, ∃ w, checkManySchedule pp w = true at covered
      simp only [profiles,show ¬ (5 : Nat) = 0 by decide,if_false,
        show (115 / 100 : Nat) = 1 from rfl,
        show (115 / 10 % 10 : Nat) = 1 from rfl,
        show (115 % 10 - 2 : Nat) = 3 from rfl] at covered
      exact covered p hp
    · have covered := h3 (115,6,6) (by decide)
      change ∀ pp ∈ profiles 115 6 6, ∃ w, checkManySchedule pp w = true at covered
      simp only [profiles,show ¬ (6 : Nat) = 0 by decide,if_false,
        show (115 / 100 : Nat) = 1 from rfl,
        show (115 / 10 % 10 : Nat) = 1 from rfl,
        show (115 % 10 - 2 : Nat) = 3 from rfl] at covered
      exact covered p hp
    · have covered := h3 (115,6,9) (by decide)
      change ∀ pp ∈ profiles 115 6 9, ∃ w, checkManySchedule pp w = true at covered
      simp only [profiles,show ¬ (9 : Nat) = 0 by decide,if_false,
        show (115 / 100 : Nat) = 1 from rfl,
        show (115 / 10 % 10 : Nat) = 1 from rfl,
        show (115 % 10 - 2 : Nat) = 3 from rfl] at covered
      exact covered p hp
    · have covered := h1 (115,6,10) (by decide)
      change ∀ pp ∈ profiles 115 6 10, ∃ w, checkManySchedule pp w = true at covered
      simp only [profiles,show ¬ (10 : Nat) = 0 by decide,if_false,
        show (115 / 100 : Nat) = 1 from rfl,
        show (115 / 10 % 10 : Nat) = 1 from rfl,
        show (115 % 10 - 2 : Nat) = 3 from rfl] at covered
      exact covered p hp
    · have covered := h4 (115,6,12) (by decide)
      change ∀ pp ∈ profiles 115 6 12, ∃ w, checkManySchedule pp w = true at covered
      simp only [profiles,show ¬ (12 : Nat) = 0 by decide,if_false,
        show (115 / 100 : Nat) = 1 from rfl,
        show (115 / 10 % 10 : Nat) = 1 from rfl,
        show (115 % 10 - 2 : Nat) = 3 from rfl] at covered
      exact covered p hp
    · have covered := h3 (115,6,17) (by decide)
      change ∀ pp ∈ profiles 115 6 17, ∃ w, checkManySchedule pp w = true at covered
      simp only [profiles,show ¬ (17 : Nat) = 0 by decide,if_false,
        show (115 / 100 : Nat) = 1 from rfl,
        show (115 / 10 % 10 : Nat) = 1 from rfl,
        show (115 % 10 - 2 : Nat) = 3 from rfl] at covered
      exact covered p hp
    · have covered := h4 (115,6,18) (by decide)
      change ∀ pp ∈ profiles 115 6 18, ∃ w, checkManySchedule pp w = true at covered
      simp only [profiles,show ¬ (18 : Nat) = 0 by decide,if_false,
        show (115 / 100 : Nat) = 1 from rfl,
        show (115 / 10 % 10 : Nat) = 1 from rfl,
        show (115 % 10 - 2 : Nat) = 3 from rfl] at covered
      exact covered p hp
    · have covered := h2 (115,6,20) (by decide)
      change ∀ pp ∈ profiles 115 6 20, ∃ w, checkManySchedule pp w = true at covered
      simp only [profiles,show ¬ (20 : Nat) = 0 by decide,if_false,
        show (115 / 100 : Nat) = 1 from rfl,
        show (115 / 10 % 10 : Nat) = 1 from rfl,
        show (115 % 10 - 2 : Nat) = 3 from rfl] at covered
      exact covered p hp
    · have covered := h2 (115,6,24) (by decide)
      change ∀ pp ∈ profiles 115 6 24, ∃ w, checkManySchedule pp w = true at covered
      simp only [profiles,show ¬ (24 : Nat) = 0 by decide,if_false,
        show (115 / 100 : Nat) = 1 from rfl,
        show (115 / 10 % 10 : Nat) = 1 from rfl,
        show (115 % 10 - 2 : Nat) = 3 from rfl] at covered
      exact covered p hp
    · have covered := h3 (115,6,33) (by decide)
      change ∀ pp ∈ profiles 115 6 33, ∃ w, checkManySchedule pp w = true at covered
      simp only [profiles,show ¬ (33 : Nat) = 0 by decide,if_false,
        show (115 / 100 : Nat) = 1 from rfl,
        show (115 / 10 % 10 : Nat) = 1 from rfl,
        show (115 % 10 - 2 : Nat) = 3 from rfl] at covered
      exact covered p hp
    · have covered := h3 (115,6,34) (by decide)
      change ∀ pp ∈ profiles 115 6 34, ∃ w, checkManySchedule pp w = true at covered
      simp only [profiles,show ¬ (34 : Nat) = 0 by decide,if_false,
        show (115 / 100 : Nat) = 1 from rfl,
        show (115 / 10 % 10 : Nat) = 1 from rfl,
        show (115 % 10 - 2 : Nat) = 3 from rfl] at covered
      exact covered p hp
    · have covered := h3 (115,6,36) (by decide)
      change ∀ pp ∈ profiles 115 6 36, ∃ w, checkManySchedule pp w = true at covered
      simp only [profiles,show ¬ (36 : Nat) = 0 by decide,if_false,
        show (115 / 100 : Nat) = 1 from rfl,
        show (115 / 10 % 10 : Nat) = 1 from rfl,
        show (115 % 10 - 2 : Nat) = 3 from rfl] at covered
      exact covered p hp
    · have covered := h3 (115,6,40) (by decide)
      change ∀ pp ∈ profiles 115 6 40, ∃ w, checkManySchedule pp w = true at covered
      simp only [profiles,show ¬ (40 : Nat) = 0 by decide,if_false,
        show (115 / 100 : Nat) = 1 from rfl,
        show (115 / 10 % 10 : Nat) = 1 from rfl,
        show (115 % 10 - 2 : Nat) = 3 from rfl] at covered
      exact covered p hp
    · have covered := h3 (115,6,48) (by decide)
      change ∀ pp ∈ profiles 115 6 48, ∃ w, checkManySchedule pp w = true at covered
      simp only [profiles,show ¬ (48 : Nat) = 0 by decide,if_false,
        show (115 / 100 : Nat) = 1 from rfl,
        show (115 / 10 % 10 : Nat) = 1 from rfl,
        show (115 % 10 - 2 : Nat) = 3 from rfl] at covered
      exact covered p hp
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at hp
    have covered := h2 (115,9,0) (by decide)
    change ∀ pp ∈ profiles 115 9 0, ∃ w, checkManySchedule pp w = true at covered
    simp only [profiles,if_pos rfl,show (115 / 100 : Nat) = 1 from rfl,
      show (115 / 10 % 10 : Nat) = 1 from rfl,
      show (115 % 10 - 1 : Nat) = 4 from rfl] at covered
    exact covered p hp
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at hp
    have covered := h1 (115,10,0) (by decide)
    change ∀ pp ∈ profiles 115 10 0, ∃ w, checkManySchedule pp w = true at covered
    simp only [profiles,if_pos rfl,show (115 / 100 : Nat) = 1 from rfl,
      show (115 / 10 % 10 : Nat) = 1 from rfl,
      show (115 % 10 - 1 : Nat) = 4 from rfl] at covered
    exact covered p hp
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at hp
    have covered := h1 (115,12,0) (by decide)
    change ∀ pp ∈ profiles 115 12 0, ∃ w, checkManySchedule pp w = true at covered
    simp only [profiles,if_pos rfl,show (115 / 100 : Nat) = 1 from rfl,
      show (115 / 10 % 10 : Nat) = 1 from rfl,
      show (115 % 10 - 1 : Nat) = 4 from rfl] at covered
    exact covered p hp
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at hp
    have covered := h2 (115,17,0) (by decide)
    change ∀ pp ∈ profiles 115 17 0, ∃ w, checkManySchedule pp w = true at covered
    simp only [profiles,if_pos rfl,show (115 / 100 : Nat) = 1 from rfl,
      show (115 / 10 % 10 : Nat) = 1 from rfl,
      show (115 % 10 - 1 : Nat) = 4 from rfl] at covered
    exact covered p hp
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at hp
    have covered := h1 (115,18,0) (by decide)
    change ∀ pp ∈ profiles 115 18 0, ∃ w, checkManySchedule pp w = true at covered
    simp only [profiles,if_pos rfl,show (115 / 100 : Nat) = 1 from rfl,
      show (115 / 10 % 10 : Nat) = 1 from rfl,
      show (115 % 10 - 1 : Nat) = 4 from rfl] at covered
    exact covered p hp
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at hp
    have covered := h4 (115,20,0) (by decide)
    change ∀ pp ∈ profiles 115 20 0, ∃ w, checkManySchedule pp w = true at covered
    simp only [profiles,if_pos rfl,show (115 / 100 : Nat) = 1 from rfl,
      show (115 / 10 % 10 : Nat) = 1 from rfl,
      show (115 % 10 - 1 : Nat) = 4 from rfl] at covered
    exact covered p hp
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at hp
    have covered := h2 (115,24,0) (by decide)
    change ∀ pp ∈ profiles 115 24 0, ∃ w, checkManySchedule pp w = true at covered
    simp only [profiles,if_pos rfl,show (115 / 100 : Nat) = 1 from rfl,
      show (115 / 10 % 10 : Nat) = 1 from rfl,
      show (115 % 10 - 1 : Nat) = 4 from rfl] at covered
    exact covered p hp
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at hp
    have covered := h3 (115,33,0) (by decide)
    change ∀ pp ∈ profiles 115 33 0, ∃ w, checkManySchedule pp w = true at covered
    simp only [profiles,if_pos rfl,show (115 / 100 : Nat) = 1 from rfl,
      show (115 / 10 % 10 : Nat) = 1 from rfl,
      show (115 % 10 - 1 : Nat) = 4 from rfl] at covered
    exact covered p hp
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at hp
    have covered := h3 (115,34,0) (by decide)
    change ∀ pp ∈ profiles 115 34 0, ∃ w, checkManySchedule pp w = true at covered
    simp only [profiles,if_pos rfl,show (115 / 100 : Nat) = 1 from rfl,
      show (115 / 10 % 10 : Nat) = 1 from rfl,
      show (115 % 10 - 1 : Nat) = 4 from rfl] at covered
    exact covered p hp
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at hp
    have covered := h3 (115,36,0) (by decide)
    change ∀ pp ∈ profiles 115 36 0, ∃ w, checkManySchedule pp w = true at covered
    simp only [profiles,if_pos rfl,show (115 / 100 : Nat) = 1 from rfl,
      show (115 / 10 % 10 : Nat) = 1 from rfl,
      show (115 % 10 - 1 : Nat) = 4 from rfl] at covered
    exact covered p hp
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at hp
    have covered := h3 (115,40,0) (by decide)
    change ∀ pp ∈ profiles 115 40 0, ∃ w, checkManySchedule pp w = true at covered
    simp only [profiles,if_pos rfl,show (115 / 100 : Nat) = 1 from rfl,
      show (115 / 10 % 10 : Nat) = 1 from rfl,
      show (115 % 10 - 1 : Nat) = 4 from rfl] at covered
    exact covered p hp
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at hp
    have covered := h3 (115,48,0) (by decide)
    change ∀ pp ∈ profiles 115 48 0, ∃ w, checkManySchedule pp w = true at covered
    simp only [profiles,if_pos rfl,show (115 / 100 : Nat) = 1 from rfl,
      show (115 / 10 % 10 : Nat) = 1 from rfl,
      show (115 % 10 - 1 : Nat) = 4 from rfl] at covered
    exact covered p hp

private theorem cover125 (h1 : Need group1) (h2 : Need group2)
    (h3 : Need group3) (h4 : Need group4)
    (p : List Vertex) (hp : p ∈ orderedProfiles 1 2 5) :
    ∃ w, checkManySchedule p w = true := by
  obtain ⟨m,hm,hp⟩ := mem_orderedPrefixProfiles 1 2 4 p hp
  simp only [E19H3Case5TightOne.farTwoMasks,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl

  · obtain ⟨k,hk,hp⟩ := E19H3Case5OrderPrune.mem_prunedSecond 1 2 3 3 p hp
    rw [E19H3Case5PackedGeometry.clipped_second_eq,E19H3Case5PackedGeometry.keyed_second_eq,
      E19H3Case5PackedGeometry.cached_second_eq] at hp
    simp only [E19H3Case5TightOne.farTwoMasks,List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have covered := h4 (125,3,3) (by decide)
      change ∀ pp ∈ profiles 125 3 3, ∃ w, checkManySchedule pp w = true at covered
      simp only [profiles,show ¬ (3 : Nat) = 0 by decide,if_false,
        show (125 / 100 : Nat) = 1 from rfl,
        show (125 / 10 % 10 : Nat) = 2 from rfl,
        show (125 % 10 - 2 : Nat) = 3 from rfl] at covered
      exact covered p hp
    · have covered := h4 (125,3,5) (by decide)
      change ∀ pp ∈ profiles 125 3 5, ∃ w, checkManySchedule pp w = true at covered
      simp only [profiles,show ¬ (5 : Nat) = 0 by decide,if_false,
        show (125 / 100 : Nat) = 1 from rfl,
        show (125 / 10 % 10 : Nat) = 2 from rfl,
        show (125 % 10 - 2 : Nat) = 3 from rfl] at covered
      exact covered p hp
    · have covered := h3 (125,3,6) (by decide)
      change ∀ pp ∈ profiles 125 3 6, ∃ w, checkManySchedule pp w = true at covered
      simp only [profiles,show ¬ (6 : Nat) = 0 by decide,if_false,
        show (125 / 100 : Nat) = 1 from rfl,
        show (125 / 10 % 10 : Nat) = 2 from rfl,
        show (125 % 10 - 2 : Nat) = 3 from rfl] at covered
      exact covered p hp
    · have covered := h2 (125,3,9) (by decide)
      change ∀ pp ∈ profiles 125 3 9, ∃ w, checkManySchedule pp w = true at covered
      simp only [profiles,show ¬ (9 : Nat) = 0 by decide,if_false,
        show (125 / 100 : Nat) = 1 from rfl,
        show (125 / 10 % 10 : Nat) = 2 from rfl,
        show (125 % 10 - 2 : Nat) = 3 from rfl] at covered
      exact covered p hp
    · have covered := h2 (125,3,10) (by decide)
      change ∀ pp ∈ profiles 125 3 10, ∃ w, checkManySchedule pp w = true at covered
      simp only [profiles,show ¬ (10 : Nat) = 0 by decide,if_false,
        show (125 / 100 : Nat) = 1 from rfl,
        show (125 / 10 % 10 : Nat) = 2 from rfl,
        show (125 % 10 - 2 : Nat) = 3 from rfl] at covered
      exact covered p hp
    · have covered := h4 (125,3,12) (by decide)
      change ∀ pp ∈ profiles 125 3 12, ∃ w, checkManySchedule pp w = true at covered
      simp only [profiles,show ¬ (12 : Nat) = 0 by decide,if_false,
        show (125 / 100 : Nat) = 1 from rfl,
        show (125 / 10 % 10 : Nat) = 2 from rfl,
        show (125 % 10 - 2 : Nat) = 3 from rfl] at covered
      exact covered p hp
    · have covered := h1 (125,3,17) (by decide)
      change ∀ pp ∈ profiles 125 3 17, ∃ w, checkManySchedule pp w = true at covered
      simp only [profiles,show ¬ (17 : Nat) = 0 by decide,if_false,
        show (125 / 100 : Nat) = 1 from rfl,
        show (125 / 10 % 10 : Nat) = 2 from rfl,
        show (125 % 10 - 2 : Nat) = 3 from rfl] at covered
      exact covered p hp
    · have covered := h3 (125,3,18) (by decide)
      change ∀ pp ∈ profiles 125 3 18, ∃ w, checkManySchedule pp w = true at covered
      simp only [profiles,show ¬ (18 : Nat) = 0 by decide,if_false,
        show (125 / 100 : Nat) = 1 from rfl,
        show (125 / 10 % 10 : Nat) = 2 from rfl,
        show (125 % 10 - 2 : Nat) = 3 from rfl] at covered
      exact covered p hp
    · have covered := h2 (125,3,20) (by decide)
      change ∀ pp ∈ profiles 125 3 20, ∃ w, checkManySchedule pp w = true at covered
      simp only [profiles,show ¬ (20 : Nat) = 0 by decide,if_false,
        show (125 / 100 : Nat) = 1 from rfl,
        show (125 / 10 % 10 : Nat) = 2 from rfl,
        show (125 % 10 - 2 : Nat) = 3 from rfl] at covered
      exact covered p hp
    · have covered := h4 (125,3,24) (by decide)
      change ∀ pp ∈ profiles 125 3 24, ∃ w, checkManySchedule pp w = true at covered
      simp only [profiles,show ¬ (24 : Nat) = 0 by decide,if_false,
        show (125 / 100 : Nat) = 1 from rfl,
        show (125 / 10 % 10 : Nat) = 2 from rfl,
        show (125 % 10 - 2 : Nat) = 3 from rfl] at covered
      exact covered p hp
    · have covered := h3 (125,3,33) (by decide)
      change ∀ pp ∈ profiles 125 3 33, ∃ w, checkManySchedule pp w = true at covered
      simp only [profiles,show ¬ (33 : Nat) = 0 by decide,if_false,
        show (125 / 100 : Nat) = 1 from rfl,
        show (125 / 10 % 10 : Nat) = 2 from rfl,
        show (125 % 10 - 2 : Nat) = 3 from rfl] at covered
      exact covered p hp
    · have covered := h3 (125,3,34) (by decide)
      change ∀ pp ∈ profiles 125 3 34, ∃ w, checkManySchedule pp w = true at covered
      simp only [profiles,show ¬ (34 : Nat) = 0 by decide,if_false,
        show (125 / 100 : Nat) = 1 from rfl,
        show (125 / 10 % 10 : Nat) = 2 from rfl,
        show (125 % 10 - 2 : Nat) = 3 from rfl] at covered
      exact covered p hp
    · have covered := h3 (125,3,36) (by decide)
      change ∀ pp ∈ profiles 125 3 36, ∃ w, checkManySchedule pp w = true at covered
      simp only [profiles,show ¬ (36 : Nat) = 0 by decide,if_false,
        show (125 / 100 : Nat) = 1 from rfl,
        show (125 / 10 % 10 : Nat) = 2 from rfl,
        show (125 % 10 - 2 : Nat) = 3 from rfl] at covered
      exact covered p hp
    · have covered := h3 (125,3,40) (by decide)
      change ∀ pp ∈ profiles 125 3 40, ∃ w, checkManySchedule pp w = true at covered
      simp only [profiles,show ¬ (40 : Nat) = 0 by decide,if_false,
        show (125 / 100 : Nat) = 1 from rfl,
        show (125 / 10 % 10 : Nat) = 2 from rfl,
        show (125 % 10 - 2 : Nat) = 3 from rfl] at covered
      exact covered p hp
    · have covered := h3 (125,3,48) (by decide)
      change ∀ pp ∈ profiles 125 3 48, ∃ w, checkManySchedule pp w = true at covered
      simp only [profiles,show ¬ (48 : Nat) = 0 by decide,if_false,
        show (125 / 100 : Nat) = 1 from rfl,
        show (125 / 10 % 10 : Nat) = 2 from rfl,
        show (125 % 10 - 2 : Nat) = 3 from rfl] at covered
      exact covered p hp
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at hp
    have covered := h2 (125,5,0) (by decide)
    change ∀ pp ∈ profiles 125 5 0, ∃ w, checkManySchedule pp w = true at covered
    simp only [profiles,if_pos rfl,show (125 / 100 : Nat) = 1 from rfl,
      show (125 / 10 % 10 : Nat) = 2 from rfl,
      show (125 % 10 - 1 : Nat) = 4 from rfl] at covered
    exact covered p hp
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at hp
    have covered := h3 (125,6,0) (by decide)
    change ∀ pp ∈ profiles 125 6 0, ∃ w, checkManySchedule pp w = true at covered
    simp only [profiles,if_pos rfl,show (125 / 100 : Nat) = 1 from rfl,
      show (125 / 10 % 10 : Nat) = 2 from rfl,
      show (125 % 10 - 1 : Nat) = 4 from rfl] at covered
    exact covered p hp
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at hp
    have covered := h4 (125,9,0) (by decide)
    change ∀ pp ∈ profiles 125 9 0, ∃ w, checkManySchedule pp w = true at covered
    simp only [profiles,if_pos rfl,show (125 / 100 : Nat) = 1 from rfl,
      show (125 / 10 % 10 : Nat) = 2 from rfl,
      show (125 % 10 - 1 : Nat) = 4 from rfl] at covered
    exact covered p hp
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at hp
    have covered := h2 (125,10,0) (by decide)
    change ∀ pp ∈ profiles 125 10 0, ∃ w, checkManySchedule pp w = true at covered
    simp only [profiles,if_pos rfl,show (125 / 100 : Nat) = 1 from rfl,
      show (125 / 10 % 10 : Nat) = 2 from rfl,
      show (125 % 10 - 1 : Nat) = 4 from rfl] at covered
    exact covered p hp
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at hp
    have covered := h3 (125,12,0) (by decide)
    change ∀ pp ∈ profiles 125 12 0, ∃ w, checkManySchedule pp w = true at covered
    simp only [profiles,if_pos rfl,show (125 / 100 : Nat) = 1 from rfl,
      show (125 / 10 % 10 : Nat) = 2 from rfl,
      show (125 % 10 - 1 : Nat) = 4 from rfl] at covered
    exact covered p hp
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at hp
    have covered := h4 (125,17,0) (by decide)
    change ∀ pp ∈ profiles 125 17 0, ∃ w, checkManySchedule pp w = true at covered
    simp only [profiles,if_pos rfl,show (125 / 100 : Nat) = 1 from rfl,
      show (125 / 10 % 10 : Nat) = 2 from rfl,
      show (125 % 10 - 1 : Nat) = 4 from rfl] at covered
    exact covered p hp
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at hp
    have covered := h3 (125,18,0) (by decide)
    change ∀ pp ∈ profiles 125 18 0, ∃ w, checkManySchedule pp w = true at covered
    simp only [profiles,if_pos rfl,show (125 / 100 : Nat) = 1 from rfl,
      show (125 / 10 % 10 : Nat) = 2 from rfl,
      show (125 % 10 - 1 : Nat) = 4 from rfl] at covered
    exact covered p hp
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at hp
    have covered := h1 (125,20,0) (by decide)
    change ∀ pp ∈ profiles 125 20 0, ∃ w, checkManySchedule pp w = true at covered
    simp only [profiles,if_pos rfl,show (125 / 100 : Nat) = 1 from rfl,
      show (125 / 10 % 10 : Nat) = 2 from rfl,
      show (125 % 10 - 1 : Nat) = 4 from rfl] at covered
    exact covered p hp
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at hp
    have covered := h3 (125,24,0) (by decide)
    change ∀ pp ∈ profiles 125 24 0, ∃ w, checkManySchedule pp w = true at covered
    simp only [profiles,if_pos rfl,show (125 / 100 : Nat) = 1 from rfl,
      show (125 / 10 % 10 : Nat) = 2 from rfl,
      show (125 % 10 - 1 : Nat) = 4 from rfl] at covered
    exact covered p hp
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at hp
    have covered := h3 (125,33,0) (by decide)
    change ∀ pp ∈ profiles 125 33 0, ∃ w, checkManySchedule pp w = true at covered
    simp only [profiles,if_pos rfl,show (125 / 100 : Nat) = 1 from rfl,
      show (125 / 10 % 10 : Nat) = 2 from rfl,
      show (125 % 10 - 1 : Nat) = 4 from rfl] at covered
    exact covered p hp
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at hp
    have covered := h3 (125,34,0) (by decide)
    change ∀ pp ∈ profiles 125 34 0, ∃ w, checkManySchedule pp w = true at covered
    simp only [profiles,if_pos rfl,show (125 / 100 : Nat) = 1 from rfl,
      show (125 / 10 % 10 : Nat) = 2 from rfl,
      show (125 % 10 - 1 : Nat) = 4 from rfl] at covered
    exact covered p hp
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at hp
    have covered := h3 (125,36,0) (by decide)
    change ∀ pp ∈ profiles 125 36 0, ∃ w, checkManySchedule pp w = true at covered
    simp only [profiles,if_pos rfl,show (125 / 100 : Nat) = 1 from rfl,
      show (125 / 10 % 10 : Nat) = 2 from rfl,
      show (125 % 10 - 1 : Nat) = 4 from rfl] at covered
    exact covered p hp
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at hp
    have covered := h3 (125,40,0) (by decide)
    change ∀ pp ∈ profiles 125 40 0, ∃ w, checkManySchedule pp w = true at covered
    simp only [profiles,if_pos rfl,show (125 / 100 : Nat) = 1 from rfl,
      show (125 / 10 % 10 : Nat) = 2 from rfl,
      show (125 % 10 - 1 : Nat) = 4 from rfl] at covered
    exact covered p hp
  · rw [E19H3Case5PackedGeometry.clipped_prefix_eq,
      E19H3Case5PackedGeometry.keyed_prefix_eq,E19H3Case5PackedGeometry.cached_prefix_eq] at hp
    have covered := h3 (125,48,0) (by decide)
    change ∀ pp ∈ profiles 125 48 0, ∃ w, checkManySchedule pp w = true at covered
    simp only [profiles,if_pos rfl,show (125 / 100 : Nat) = 1 from rfl,
      show (125 / 10 % 10 : Nat) = 2 from rfl,
      show (125 % 10 - 1 : Nat) = 4 from rfl] at covered
    exact covered p hp

def H1 : Prop := Need group1

def H2 : Prop := Need group2

def H3 : Prop := Need group3

def H4 : Prop := Need group4


open Finset
open scoped Classical
open E19H3Case5ManyWitness E19H3Case5ProfileOrder

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4 L L3 d ones hsize hlin hcov hMcore hL3 hW b hb hb4 hb3 hd4 c hc hsz t u ht hu hlow hdt hdu hmeet hout hnear q n1 hq hn1 hlarge hfive hbad5 hbad6 hq5 hpositive
  refine E19H3Case5GeometryCloseOrdered.close_given_tables L hsize hlin hcov hMcore hL3 hW b hb hb4 hb3 hd4
    c hc hsz t u ht hu hlow hdt hdu hmeet ?_

  let n2 := (b.filter fun v => d v = 2).card
  obtain ⟨heq, _, _, _⟩ := E19H3Case5Incidence.low_degree_budget L hL3 b hb hb4 hb3 hd4 hW
  have hge := hlow.trans heq.ge
  change 2 ≤ n1+n2 at hge
  have hdis : Disjoint (b.filter fun v => d v = 1) (b.filter fun v => d v = 2) := by
    refine disjoint_left.mpr fun v hv hw => ?_
    have h := (mem_filter.mp hv).2.symm.trans (mem_filter.mp hw).2
    omega
  have hsub : b.filter (fun v => d v = 1) ∪ b.filter (fun v => d v = 2) ⊆ b :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have hle := card_le_card hsub
  rw [card_union_of_disjoint hdis, hb4] at hle
  change n1+n2 ≤ 4 at hle
  have hbud := E19H3Case5FarTwo.exact_deficit_budget L hL3 b hb hb4 hb3 hd4
  let n := fun j => (b.filter fun v => d v = j).card
  let m := fun j => ((univ \ b).filter fun v => d v = j).card
  change 3*n1 + 2*n2 + 4*m 0 + 3*m 1 + 2*q + (n 3 + m 3) = 18 at hbud
  change ∀ p ∈ orderedProfiles n1 n2 q, ∃ w, checkManySchedule p w = true
  rcases show (n1 = 2 ∧ n2 = 0 ∧ q = 5) ∨ (n1 = 2 ∧ n2 = 1 ∧ q = 5) ∨ (n1 = 1 ∧ n2 = 1 ∧ q = 5) ∨ (n1 = 1 ∧ n2 = 2 ∧ q = 5) by omega with ⟨ha',hb'',hc'⟩ | ⟨ha',hb'',hc'⟩ | ⟨ha',hb'',hc'⟩ | ⟨ha',hb'',hc'⟩
  · rw [ha',hb'',hc']
    exact cover205 h1 h2 h3 h4
  · rw [ha',hb'',hc']
    exact cover215 h1 h2 h3 h4
  · rw [ha',hb'',hc']
    exact cover115 h1 h2 h3 h4
  · rw [ha',hb'',hc']
    exact cover125 h1 h2 h3 h4

theorem certificate_spec : ∃ C : (Nat × Nat × Nat) → Prop, ∀ k, C k = Certificate k :=
  ⟨Certificate,fun _ => rfl⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1

namespace E19Case5Ordered.W205
open E19H3Case5Schedules E19H3Case5ManyWitness E19H3SmallCases E19H3SmallTables E19H3Case5ProfileOrder

private def shape0 : List Vertex := [(9, 0, 3), (9, 0, 4), (8, 0, 2), (8, 0, 2), (8, 0, 2), (8, 0, 2), (8, 0, 2)]

private noncomputable def dictionary : Lean.RArray ScheduleTemplate := .branch 90 (.branch 45 (.branch 22 (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf ⟨shape0, 10533818653562742⟩) (.leaf ⟨shape0, 110665760627054454⟩)) (.branch 3 (.leaf ⟨shape0, 59366946121537398⟩) (.branch 4 (.leaf ⟨shape0, 115586151631902582⟩) (.leaf ⟨shape0, 64287337126385526⟩)))) (.branch 8 (.branch 6 (.leaf ⟨shape0, 59368487175935862⟩) (.branch 7 (.leaf ⟨shape0, 12027296055121782⟩) (.leaf ⟨shape0, 117078087979063158⟩))) (.branch 9 (.leaf ⟨shape0, 65779273473546102⟩) (.branch 10 (.leaf ⟨shape0, 64977729496897398⟩) (.leaf ⟨shape0, 58567713726486390⟩))))) (.branch 16 (.branch 13 (.branch 12 (.leaf ⟨shape0, 12028066582321014⟩) (.leaf ⟨shape0, 110668072208652150⟩)) (.branch 14 (.leaf ⟨shape0, 59369257703135094⟩) (.branch 15 (.leaf ⟨shape0, 58617027467237238⟩) (.leaf ⟨shape0, 20953853658224502⟩)))) (.branch 19 (.branch 17 (.leaf ⟨shape0, 65027813764847478⟩) (.branch 18 (.leaf ⟨shape0, 20152309681575798⟩) (.leaf ⟨shape0, 117128172247013238⟩))) (.branch 20 (.leaf ⟨shape0, 65829357741496182⟩) (.branch 21 (.leaf ⟨shape0, 78654061355931510⟩) (.leaf ⟨shape0, 110667301681452918⟩)))))) (.branch 33 (.branch 27 (.branch 24 (.branch 23 (.leaf ⟨shape0, 58565402144888694⟩) (.leaf ⟨shape0, 11359444662835062⟩)) (.branch 25 (.leaf ⟨shape0, 20927851422898038⟩) (.branch 26 (.leaf ⟨shape0, 58738966454163318⟩) (.leaf ⟨shape0, 20126307446249334⟩)))) (.branch 30 (.branch 28 (.leaf ⟨shape0, 154752220001862006⟩) (.branch 29 (.leaf ⟨shape0, 17046338620446582⟩) (.leaf ⟨shape0, 117079653112436598⟩))) (.branch 31 (.leaf ⟨shape0, 65780838606919542⟩) (.branch 32 (.leaf ⟨shape0, 154752990529061238⟩) (.leaf ⟨shape0, 17047109147645814⟩))))) (.branch 39 (.branch 36 (.branch 34 (.leaf ⟨shape0, 117080423639635830⟩) (.branch 35 (.leaf ⟨shape0, 65781609134118774⟩) (.leaf ⟨shape0, 58717220082112374⟩))) (.branch 37 (.leaf ⟨shape0, 117129737380386678⟩) (.branch 38 (.leaf ⟨shape0, 65830922874869622⟩) (.leaf ⟨shape0, 21066570397734774⟩)))) (.branch 42 (.branch 40 (.leaf ⟨shape0, 20265026421086070⟩) (.branch 41 (.leaf ⟨shape0, 129913603053262710⟩) (.leaf ⟨shape0, 78614788547745654⟩))) (.branch 43 (.leaf ⟨shape0, 77813244571096950⟩) (.branch 44 (.leaf ⟨shape0, 12060795247133046⟩) (.leaf ⟨shape0, 65051149349246838⟩))))))) (.branch 67 (.branch 56 (.branch 50 (.branch 47 (.branch 46 (.leaf ⟨shape0, 78677396940330870⟩) (.leaf ⟨shape0, 11660023259928438⟩)) (.branch 48 (.leaf ⟨shape0, 20465412403304310⟩) (.branch 49 (.leaf ⟨shape0, 117138983706777462⟩) (.leaf ⟨shape0, 65038625224611702⟩)))) (.branch 53 (.branch 51 (.leaf ⟨shape0, 65952861861795702⟩) (.branch 52 (.leaf ⟨shape0, 65151317885146998⟩) (.leaf ⟨shape0, 65852693325895542⟩))) (.branch 54 (.leaf ⟨shape0, 65138793760511862⟩) (.branch 55 (.leaf ⟨shape0, 58738990533138294⟩) (.leaf ⟨shape0, 58718002648799094⟩))))) (.branch 61 (.branch 58 (.branch 57 (.leaf ⟨shape0, 21067352964421494⟩) (.leaf ⟨shape0, 20154657381635958⟩)) (.branch 59 (.leaf ⟨shape0, 20265808987772790⟩) (.branch 60 (.leaf ⟨shape0, 11459649317197686⟩) (.leaf ⟨shape0, 116288138028865398⟩)))) (.branch 64 (.branch 62 (.leaf ⟨shape0, 64989323523348342⟩) (.branch 63 (.leaf ⟨shape0, 65790867499997046⟩) (.leaf ⟨shape0, 10858491322767222⟩))) (.branch 65 (.leaf ⟨shape0, 12060807286620534⟩) (.branch 66 (.leaf ⟨shape0, 117138995746264950⟩) (.leaf ⟨shape0, 65051161388734326⟩)))))) (.branch 78 (.branch 72 (.branch 69 (.branch 68 (.leaf ⟨shape0, 65852705365383030⟩) (.leaf ⟨shape0, 11660035299415926⟩)) (.branch 70 (.leaf ⟨shape0, 58739002572625782⟩) (.branch 71 (.leaf ⟨shape0, 21066582437222262⟩) (.leaf ⟨shape0, 20265038460573558⟩)))) (.branch 75 (.branch 73 (.leaf ⟨shape0, 117129749419874166⟩) (.branch 74 (.leaf ⟨shape0, 78677408979818358⟩) (.leaf ⟨shape0, 20465424442791798⟩))) (.branch 76 (.leaf ⟨shape0, 65038637264099190⟩) (.branch 77 (.leaf ⟨shape0, 20252514335938422⟩) (.leaf ⟨shape0, 21655986809209206⟩))))) (.branch 84 (.branch 81 (.branch 79 (.leaf ⟨shape0, 65051931915933558⟩) (.branch 80 (.leaf ⟨shape0, 65853475892582262⟩) (.leaf ⟨shape0, 78678179507017590⟩))) (.branch 82 (.leaf ⟨shape0, 20968725482919798⟩) (.branch 83 (.leaf ⟨shape0, 20167181506271094⟩) (.leaf ⟨shape0, 20253284863137654⟩)))) (.branch 87 (.branch 85 (.leaf ⟨shape0, 65953644428482422⟩) (.branch 86 (.leaf ⟨shape0, 65152100451833718⟩) (.leaf ⟨shape0, 65039407791298422⟩))) (.branch 88 (.leaf ⟨shape0, 65040948845696886⟩) (.branch 89 (.leaf ⟨shape0, 154811696527959414⟩) (.leaf ⟨shape0, 129162289275574134⟩)))))))) (.branch 135 (.branch 112 (.branch 101 (.branch 95 (.branch 92 (.branch 91 (.leaf ⟨shape0, 77863474817832822⟩) (.leaf ⟨shape0, 128761517358913398⟩)) (.branch 93 (.leaf ⟨shape0, 77462702853396342⟩) (.branch 94 (.leaf ⟨shape0, 40203432075810678⟩) (.leaf ⟨shape0, 117139129708331382⟩)))) (.branch 98 (.branch 96 (.leaf ⟨shape0, 65051295351547254⟩) (.branch 97 (.leaf ⟨shape0, 130253453706073974⟩) (.leaf ⟨shape0, 78754253218338678⟩))) (.branch 99 (.leaf ⟨shape0, 65840315203560822⟩) (.branch 100 (.leaf ⟨shape0, 33089924972500854⟩) (.leaf ⟨shape0, 65328391609472886⟩))))) (.branch 106 (.branch 103 (.branch 102 (.leaf ⟨shape0, 39389559663974262⟩) (.leaf ⟨shape0, 129957571261568886⟩)) (.branch 104 (.leaf ⟨shape0, 78658756756051830⟩) (.branch 105 (.leaf ⟨shape0, 77857212779403126⟩) (.leaf ⟨shape0, 117132867647133558⟩)))) (.branch 109 (.branch 107 (.leaf ⟨shape0, 65834053141616502⟩) (.branch 108 (.leaf ⟨shape0, 39402083788609398⟩) (.leaf ⟨shape0, 78153095223908214⟩))) (.branch 110 (.leaf ⟨shape0, 65032509164967798⟩) (.branch 111 (.leaf ⟨shape0, 117428750091638646⟩) (.leaf ⟨shape0, 66129935586121590⟩)))))) (.branch 123 (.branch 117 (.branch 114 (.branch 113 (.leaf ⟨shape0, 40164905715849078⟩) (.leaf ⟨shape0, 110820708831025014⟩)) (.branch 115 (.leaf ⟨shape0, 78777564723763062⟩) (.branch 116 (.leaf ⟨shape0, 78163882604697462⟩) (.leaf ⟨shape0, 64993982805006198⟩)))) (.branch 120 (.branch 118 (.leaf ⟨shape0, 65852741483845494⟩) (.branch 119 (.leaf ⟨shape0, 78677445098280822⟩) (.leaf ⟨shape0, 65051197507196790⟩))) (.branch 121 (.leaf ⟨shape0, 77875901121632118⟩) (.branch 122 (.leaf ⟨shape0, 65038673382561654⟩) (.leaf ⟨shape0, 65351703114897270⟩))))) (.branch 129 (.branch 126 (.branch 124 (.leaf ⟨shape0, 40204214642497398⟩) (.branch 125 (.leaf ⟨shape0, 128762299925600118⟩) (.leaf ⟨shape0, 77476009544718198⟩))) (.branch 127 (.leaf ⟨shape0, 64638781805647734⟩) (.branch 128 (.leaf ⟨shape0, 78665801313392502⟩) (.leaf ⟨shape0, 39390342230660982⟩)))) (.branch 132 (.branch 130 (.leaf ⟨shape0, 33793428344887158⟩) (.branch 131 (.leaf ⟨shape0, 65834835708303222⟩) (.leaf ⟨shape0, 78659539322738550⟩))) (.branch 133 (.leaf ⟨shape0, 65033291731654518⟩) (.branch 134 (.leaf ⟨shape0, 39402670665848694⟩) (.leaf ⟨shape0, 32979360243603318⟩))))))) (.branch 158 (.branch 146 (.branch 140 (.branch 137 (.branch 136 (.leaf ⟨shape0, 33902843207178102⟩) (.leaf ⟨shape0, 117440320039114614⟩)) (.branch 138 (.leaf ⟨shape0, 78778347290449782⟩) (.branch 139 (.leaf ⟨shape0, 66141505533597558⟩) (.leaf ⟨shape0, 65352485681583990⟩)))) (.branch 143 (.branch 141 (.leaf ⟨shape0, 33090511849740150⟩) (.branch 142 (.leaf ⟨shape0, 110821491397711734⟩) (.leaf ⟨shape0, 117133650213820278⟩))) (.branch 144 (.leaf ⟨shape0, 58941699383973750⟩) (.branch 145 (.leaf ⟨shape0, 59743243360622454⟩) (.leaf ⟨shape0, 39402095828096886⟩))))) (.branch 152 (.branch 149 (.branch 147 (.leaf ⟨shape0, 58929175259338614⟩) (.branch 148 (.leaf ⟨shape0, 65852753523332982⟩) (.leaf ⟨shape0, 78677457137768310⟩))) (.branch 150 (.leaf ⟨shape0, 65051209546684278⟩) (.branch 151 (.leaf ⟨shape0, 77875913161119606⟩) (.leaf ⟨shape0, 65038685422049142⟩)))) (.branch 155 (.branch 153 (.leaf ⟨shape0, 39389571703461750⟩) (.branch 154 (.leaf ⟨shape0, 65853524050532214⟩) (.leaf ⟨shape0, 78678227664967542⟩))) (.branch 156 (.leaf ⟨shape0, 65051980073883510⟩) (.branch 157 (.leaf ⟨shape0, 77876683688318838⟩) (.leaf ⟨shape0, 65039455949248374⟩)))))) (.branch 169 (.branch 163 (.branch 160 (.branch 159 (.leaf ⟨shape0, 40304407257372534⟩) (.leaf ⟨shape0, 39502288442972022⟩)) (.branch 161 (.leaf ⟨shape0, 117431097791698806⟩) (.branch 162 (.leaf ⟨shape0, 59524242025568118⟩) (.leaf ⟨shape0, 39503058970171254⟩)))) (.branch 166 (.branch 164 (.leaf ⟨shape0, 58722698048919414⟩) (.branch 165 (.leaf ⟨shape0, 33893620959762294⟩) (.leaf ⟨shape0, 65836400841676662⟩))) (.branch 167 (.leaf ⟨shape0, 39490534845536118⟩) (.branch 168 (.leaf ⟨shape0, 39489764318336886⟩) (.leaf ⟨shape0, 65808087024752502⟩))))) (.branch 175 (.branch 172 (.branch 170 (.leaf ⟨shape0, 78777600842225526⟩) (.branch 171 (.leaf ⟨shape0, 65006543048103798⟩) (.leaf ⟨shape0, 77976056865576822⟩))) (.branch 173 (.leaf ⟨shape0, 65351739233359734⟩) (.branch 174 (.leaf ⟨shape0, 64994018923468662⟩) (.leaf ⟨shape0, 59743267439597430⟩)))) (.branch 178 (.branch 176 (.leaf ⟨shape0, 78679743887923062⟩) (.branch 177 (.leaf ⟨shape0, 58941723462948726⟩) (.leaf ⟨shape0, 78778371369424758⟩))) (.branch 179 (.leaf ⟨shape0, 65152172688758646⟩) (.branch 180 (.leaf ⟨shape0, 58929199338313590⟩) (.leaf ⟨shape0, 58728862266513270⟩))))))))

private def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, code => code % 256 :: unpack n (code / 256)

set_option maxHeartbeats 5000000 in
theorem dictionary_ok : poolValid dictionary = true := by decide +kernel

private noncomputable def verified (m k : Nat) (pieces : List (Nat × Nat)) : Bool :=
  let codes := pieces.flatMap fun (n,code) => unpack n code
  (if k = 0 then E19H3Case5PackedGeometry.streamPrefix (poolFits dictionary) 2 0 4 m codes
    else E19H3Case5PackedGeometry.streamSecond (poolFits dictionary) 2 0 3 m k codes) == some []

theorem verifyStream (m k : Nat) (pieces : List (Nat × Nat)) (h : verified m k pieces = true) :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.Certificate (205,m,k) := by
  intro p hp
  unfold verified at h
  change p ∈ OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.profiles 205 m k at hp
  by_cases hk : k = 0
  · simp only [hk,if_pos rfl] at h
    simp only [OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.profiles,hk,if_pos rfl,
      show (205 / 100 : Nat) = 2 from rfl,
      show (205 / 10 % 10 : Nat) = 0 from rfl,
      show (205 % 10 - 1 : Nat) = 4 from rfl] at hp
    exact schedule_of_pool _ _ _ dictionary_ok
      (E19H3Case5PackedGeometry.stream_prefix _ _ _ _ _ _ (beq_iff_eq.mp h)) p hp
  · simp only [hk,if_false] at h
    simp only [OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.profiles,hk,if_false,
      show (205 / 100 : Nat) = 2 from rfl,
      show (205 / 10 % 10 : Nat) = 0 from rfl,
      show (205 % 10 - 2 : Nat) = 3 from rfl] at hp
    exact schedule_of_pool _ _ _ dictionary_ok
      (E19H3Case5PackedGeometry.stream_second _ _ _ _ _ _ _ (beq_iff_eq.mp h)) p hp


theorem verify (m k : Nat) (codes : List (Nat × Nat))
    (h : zipAll (poolFits dictionary) (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.profiles 205 m k)
        (codes.flatMap fun (n,code) => unpack n code) = true) :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.Certificate (205,m,k) := by
  intro p hp
  exact schedule_of_pool _ _ _ dictionary_ok h p hp

end E19Case5Ordered.W205

namespace E19Case5Ordered.W215
open E19H3Case5Schedules E19H3Case5ManyWitness E19H3SmallCases E19H3SmallTables E19H3Case5ProfileOrder

private def shape0 : List Vertex := [(9, 0, 3), (9, 0, 4), (7, 0, 2), (8, 0, 2), (8, 0, 2), (8, 0, 2), (8, 0, 2), (8, 0, 2)]

private noncomputable def dictionary : Lean.RArray ScheduleTemplate := .branch 104 (.branch 52 (.branch 26 (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf ⟨shape0, 6826866050707052406⟩) (.branch 2 (.leaf ⟨shape0, 3800185898383005558⟩) (.leaf ⟨shape0, 6987124752213694326⟩))) (.branch 4 (.leaf ⟨shape0, 6826864485573678966⟩) (.branch 5 (.leaf ⟨shape0, 3800184333249632118⟩) (.leaf ⟨shape0, 1287343968749180790⟩)))) (.branch 9 (.branch 7 (.leaf ⟨shape0, 7092926985691551606⟩) (.branch 8 (.leaf ⟨shape0, 8317686181998827382⟩) (.leaf ⟨shape0, 5035363597622384502⟩))) (.branch 11 (.branch 10 (.leaf ⟨shape0, 1337841239278049142⟩) (.leaf ⟨shape0, 3748296887179499382⟩)) (.branch 12 (.leaf ⟨shape0, 3759318110934226806⟩) (.leaf ⟨shape0, 7005759181999921014⟩))))) (.branch 19 (.branch 16 (.branch 14 (.leaf ⟨shape0, 4214582565546055542⟩) (.branch 15 (.leaf ⟨shape0, 2158021211228559222⟩) (.leaf ⟨shape0, 1286554948897167222⟩))) (.branch 17 (.leaf ⟨shape0, 3803389726398437238⟩) (.branch 18 (.leaf ⟨shape0, 6996740931660109686⟩) (.leaf ⟨shape0, 1290549361897985910⟩)))) (.branch 22 (.branch 20 (.leaf ⟨shape0, 3748346200920250230⟩) (.branch 21 (.leaf ⟨shape0, 2158070524969310070⟩) (.leaf ⟨shape0, 7496954463663249270⟩))) (.branch 24 (.branch 23 (.leaf ⟨shape0, 5035412911363135350⟩) (.leaf ⟨shape0, 4214631879286806390⟩)) (.branch 25 (.leaf ⟨shape0, 1286604262637918070⟩) (.leaf ⟨shape0, 1341046632426854262⟩)))))) (.branch 39 (.branch 32 (.branch 29 (.branch 27 (.leaf ⟨shape0, 3809100729525294966⟩) (.branch 28 (.leaf ⟨shape0, 4984126620982253430⟩) (.leaf ⟨shape0, 7005808495740671862⟩))) (.branch 30 (.leaf ⟨shape0, 1287393282489931638⟩) (.branch 31 (.leaf ⟨shape0, 3799774268305790838⟩) (.leaf ⟨shape0, 5030645237446956918⟩)))) (.branch 35 (.branch 33 (.leaf ⟨shape0, 5033850630595762038⟩) (.branch 34 (.leaf ⟨shape0, 4210574824832587638⟩) (.leaf ⟨shape0, 9904743234932663670⟩))) (.branch 37 (.branch 36 (.leaf ⟨shape0, 7442400138680162166⟩) (.leaf ⟨shape0, 1155089188129019766⟩)) (.branch 38 (.leaf ⟨shape0, 8324098509350836086⟩) (.leaf ⟨shape0, 4942384477794146166⟩))))) (.branch 45 (.branch 42 (.branch 40 (.leaf ⟨shape0, 1091767213985716086⟩) (.branch 41 (.leaf ⟨shape0, 4209973669143336822⟩) (.leaf ⟨shape0, 1360283663393298294⟩))) (.branch 43 (.leaf ⟨shape0, 4213780217981392758⟩) (.branch 44 (.leaf ⟨shape0, 3759304783221577590⟩) (.leaf ⟨shape0, 8227912455319394166⟩)))) (.branch 48 (.branch 46 (.leaf ⟨shape0, 1296961689249994614⟩) (.branch 47 (.leaf ⟨shape0, 4945589870942951286⟩) (.leaf ⟨shape0, 1385933070645683574⟩))) (.branch 50 (.branch 49 (.leaf ⟨shape0, 1347458959778862966⟩) (.leaf ⟨shape0, 9913809917849720694⟩)) (.branch 51 (.leaf ⟨shape0, 8224756375911339894⟩) (.leaf ⟨shape0, 1386884898206078838⟩))))))) (.branch 78 (.branch 65 (.branch 58 (.branch 55 (.branch 53 (.leaf ⟨shape0, 4942433791534897014⟩) (.branch 54 (.leaf ⟨shape0, 2568461016552265590⟩) (.leaf ⟨shape0, 4214732047822706550⟩))) (.branch 56 (.leaf ⟨shape0, 7426418670159353718⟩) (.branch 57 (.leaf ⟨shape0, 4220242665719814006⟩) (.leaf ⟨shape0, 1091027507874453366⟩)))) (.branch 61 (.branch 59 (.leaf ⟨shape0, 3809200898061195126⟩) (.branch 60 (.leaf ⟨shape0, 5033960094368470902⟩) (.leaf ⟨shape0, 1309786392864429942⟩))) (.branch 63 (.branch 62 (.leaf ⟨shape0, 7416198987323627382⟩) (.leaf ⟨shape0, 4221044206638815094⟩)) (.branch 64 (.leaf ⟨shape0, 4169757916257933174⟩) (.leaf ⟨shape0, 1091816527726466934⟩))))) (.branch 71 (.branch 68 (.branch 66 (.leaf ⟨shape0, 4163282947452524406⟩) (.branch 67 (.leaf ⟨shape0, 8236930705659205494⟩) (.leaf ⟨shape0, 5030945791965075318⟩))) (.branch 69 (.leaf ⟨shape0, 4979468410838783862⟩) (.branch 70 (.leaf ⟨shape0, 8236980019399956342⟩) (.leaf ⟨shape0, 4984054588728612726⟩)))) (.branch 74 (.branch 72 (.leaf ⟨shape0, 4213370153037551478⟩) (.branch 73 (.leaf ⟨shape0, 4979517724579534710⟩) (.leaf ⟨shape0, 4990489634593511286⟩))) (.branch 76 (.branch 75 (.leaf ⟨shape0, 1341397271212922742⟩) (.leaf ⟨shape0, 3757964691948263286⟩)) (.branch 77 (.leaf ⟨shape0, 2167689015997323126⟩) (.leaf ⟨shape0, 4945639955210901366⟩)))))) (.branch 91 (.branch 84 (.branch 81 (.branch 79 (.leaf ⟨shape0, 2571667180228269942⟩) (.branch 80 (.leaf ⟨shape0, 4213830302249342838⟩) (.leaf ⟨shape0, 1347509044046813046⟩))) (.branch 82 (.leaf ⟨shape0, 1309836477132380022⟩) (.branch 83 (.leaf ⟨shape0, 4213229146560092022⟩) (.leaf ⟨shape0, 3811346419007969142⟩)))) (.branch 87 (.branch 85 (.leaf ⟨shape0, 8323547533492967286⟩) (.branch 86 (.leaf ⟨shape0, 2572270683617580918⟩) (.leaf ⟨shape0, 4979518495106733942⟩))) (.branch 89 (.branch 88 (.leaf ⟨shape0, 1342601929539016566⟩) (.leaf ⟨shape0, 8317836434802677622⟩)) (.branch 90 (.leaf ⟨shape0, 5034712309507233654⟩) (.leaf ⟨shape0, 4984227560045352822⟩))))) (.branch 97 (.branch 94 (.branch 92 (.leaf ⟨shape0, 1291303118091147126⟩) (.branch 93 (.leaf ⟨shape0, 1347459730306062198⟩) (.leaf ⟨shape0, 4163347900487522166⟩))) (.branch 95 (.leaf ⟨shape0, 682118740095620982⟩) (.branch 96 (.leaf ⟨shape0, 5040423408197523318⟩) (.leaf ⟨shape0, 4214634190868404086⟩)))) (.branch 100 (.branch 98 (.leaf ⟨shape0, 5034151955641079670⟩) (.branch 99 (.leaf ⟨shape0, 4214732818349905782⟩) (.leaf ⟨shape0, 4163434006902036342⟩))) (.branch 102 (.branch 101 (.leaf ⟨shape0, 3759296162948536182⟩) (.leaf ⟨shape0, 3822078129207072630⟩)) (.branch 103 (.leaf ⟨shape0, 1309047457280366454⟩) (.leaf ⟨shape0, 4232467079735629686⟩)))))))) (.branch 156 (.branch 130 (.branch 117 (.branch 110 (.branch 107 (.branch 105 (.leaf ⟨shape0, 1290699614701836150⟩) (.branch 106 (.leaf ⟨shape0, 4168957145866131318⟩) (.leaf ⟨shape0, 5030995876233025398⟩))) (.branch 108 (.leaf ⟨shape0, 4213370923564750710⟩) (.branch 109 (.leaf ⟨shape0, 4163446527969023862⟩) (.leaf ⟨shape0, 4958414525646968694⟩)))) (.branch 113 (.branch 111 (.leaf ⟨shape0, 3733655329339692918⟩) (.branch 112 (.leaf ⟨shape0, 4233067320423831414⟩) (.leaf ⟨shape0, 4990526378356856694⟩))) (.branch 115 (.branch 114 (.leaf ⟨shape0, 4982924225327339382⟩) (.leaf ⟨shape0, 4984227511134934902⟩)) (.branch 116 (.leaf ⟨shape0, 4990539669951043446⟩) (.leaf ⟨shape0, 4989738129032042358⟩))))) (.branch 123 (.branch 120 (.branch 118 (.leaf ⟨shape0, 4945740074836383606⟩) (.branch 119 (.leaf ⟨shape0, 4990467637697402742⟩) (.leaf ⟨shape0, 4984204792622045046⟩))) (.branch 121 (.leaf ⟨shape0, 4990516951438153590⟩) (.branch 122 (.leaf ⟨shape0, 4989136166697129846⟩) (.leaf ⟨shape0, 7130799938588202870⟩)))) (.branch 126 (.branch 124 (.leaf ⟨shape0, 1386735415929427830⟩) (.branch 125 (.leaf ⟨shape0, 7496905149922498422⟩) (.leaf ⟨shape0, 4163296275165173622⟩))) (.branch 128 (.branch 127 (.leaf ⟨shape0, 3810604401315108726⟩) (.leaf ⟨shape0, 7130849252328953718⟩)) (.branch 129 (.leaf ⟨shape0, 1386784729670178678⟩) (.leaf ⟨shape0, 4163345588905924470⟩)))))) (.branch 143 (.branch 136 (.branch 133 (.branch 131 (.leaf ⟨shape0, 4984077307241502582⟩) (.branch 132 (.leaf ⟨shape0, 8317735495739578230⟩) (.leaf ⟨shape0, 9965059415556839286⟩))) (.branch 134 (.leaf ⟨shape0, 9965108729297590134⟩) (.branch 135 (.leaf ⟨shape0, 7503366791015257974⟩) (.leaf ⟨shape0, 7497054632199149430⟩)))) (.branch 139 (.branch 137 (.leaf ⟨shape0, 4163445757441824630⟩) (.branch 138 (.leaf ⟨shape0, 7541782195060168566⟩) (.leaf ⟨shape0, 5032899451639240566⟩))) (.branch 141 (.branch 140 (.leaf ⟨shape0, 7131541185753864054⟩) (.leaf ⟨shape0, 7541831508800919414⟩)) (.branch 142 (.leaf ⟨shape0, 7130854694929766262⟩) (.leaf ⟨shape0, 7496956775244846966⟩))))) (.branch 149 (.branch 146 (.branch 144 (.leaf ⟨shape0, 7503367561542457206⟩) (.branch 145 (.leaf ⟨shape0, 1291315639158134646⟩) (.leaf ⟨shape0, 7105202254502516598⟩))) (.branch 147 (.leaf ⟨shape0, 5035415222944733046⟩) (.branch 148 (.leaf ⟨shape0, 4984128932563851126⟩) (.leaf ⟨shape0, 7515591205031073654⟩)))) (.branch 152 (.branch 150 (.leaf ⟨shape0, 4221044977166014326⟩) (.branch 151 (.leaf ⟨shape0, 8317835615365060470⟩) (.leaf ⟨shape0, 5035513030988617590⟩))) (.branch 154 (.branch 153 (.leaf ⟨shape0, 7541840852971660662⟩) (.leaf ⟨shape0, 8324147774181169014⟩)) (.branch 155 (.leaf ⟨shape0, 5041825189804726134⟩) (.leaf ⟨shape0, 4233868861342832502⟩))))))) (.branch 182 (.branch 169 (.branch 162 (.branch 159 (.branch 157 (.leaf ⟨shape0, 8317737758410758006⟩) (.branch 158 (.leaf ⟨shape0, 5035415174034315126⟩) (.leaf ⟨shape0, 8324148544708368246⟩))) (.branch 160 (.leaf ⟨shape0, 4233869631870031734⟩) (.branch 161 (.leaf ⟨shape0, 5041825960331925366⟩) (.leaf ⟨shape0, 5035513801515816822⟩)))) (.branch 165 (.branch 163 (.leaf ⟨shape0, 7397864473210214262⟩) (.branch 164 (.leaf ⟨shape0, 3759305589867239286⟩) (.leaf ⟨shape0, 1385933875010426742⟩))) (.branch 167 (.branch 166 (.leaf ⟨shape0, 7419957029066594166⟩) (.leaf ⟨shape0, 4163283754098186102⟩)) (.branch 168 (.leaf ⟨shape0, 7015978864835647350⟩) (.leaf ⟨shape0, 4210574848911562614⟩))))) (.branch 175 (.branch 172 (.branch 170 (.leaf ⟨shape0, 3847725127033509750⟩) (.branch 171 (.leaf ⟨shape0, 1385983188751177590⟩) (.leaf ⟨shape0, 7420006342807345014⟩))) (.branch 173 (.leaf ⟨shape0, 4213830338367805302⟩) (.branch 174 (.leaf ⟨shape0, 5034611370444134262⟩) (.leaf ⟨shape0, 4163333067838936950⟩)))) (.branch 178 (.branch 176 (.leaf ⟨shape0, 7032009647097206646⟩) (.branch 177 (.leaf ⟨shape0, 8240738061142923126⟩) (.leaf ⟨shape0, 3750429116532086646⟩))) (.branch 180 (.branch 179 (.leaf ⟨shape0, 8227962671269238646⟩) (.leaf ⟨shape0, 3753634509680891766⟩)) (.branch 181 (.leaf ⟨shape0, 1386083357287077750⟩) (.leaf ⟨shape0, 4169745395190945654⟩)))))) (.branch 195 (.branch 188 (.branch 185 (.branch 183 (.leaf ⟨shape0, 7420106511343245174⟩) (.branch 184 (.leaf ⟨shape0, 8272799697902966646⟩) (.leaf ⟨shape0, 4981600640191371126⟩))) (.branch 186 (.leaf ⟨shape0, 8247150388494931830⟩) (.branch 187 (.leaf ⟨shape0, 5031355856908916598⟩) (.leaf ⟨shape0, 3848417060458420086⟩)))) (.branch 191 (.branch 189 (.leaf ⟨shape0, 3847730569634322294⟩) (.branch 190 (.leaf ⟨shape0, 3760047607560099702⟩) (.leaf ⟨shape0, 8272849782170916726⟩))) (.branch 193 (.branch 192 (.leaf ⟨shape0, 8228063610332338038⟩) (.leaf ⟨shape0, 4213931277430904694⟩)) (.branch 194 (.leaf ⟨shape0, 4220243436247013238⟩) (.leaf ⟨shape0, 5034012621899913078⟩))))) (.branch 201 (.branch 198 (.branch 196 (.leaf ⟨shape0, 4163335379420534646⟩) (.branch 197 (.leaf ⟨shape0, 4984116411496863606⟩) (.leaf ⟨shape0, 4162546359568521078⟩))) (.branch 199 (.leaf ⟨shape0, 4169746165718144886⟩) (.branch 200 (.leaf ⟨shape0, 4984214219540748150⟩) (.leaf ⟨shape0, 5034711490069616502⟩)))) (.branch 204 (.branch 202 (.leaf ⟨shape0, 2617154663500044150⟩) (.branch 203 (.leaf ⟨shape0, 5041023648885725046⟩) (.leaf ⟨shape0, 5034613633115314038⟩))) (.branch 206 (.branch 205 (.leaf ⟨shape0, 4984116362586445686⟩) (.leaf ⟨shape0, 5041024419412924278⟩)) (.branch 207 (.leaf ⟨shape0, 4990527148884055926⟩) (.leaf ⟨shape0, 4984214990067947382⟩))))))))

private def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, code => code % 256 :: unpack n (code / 256)

set_option maxHeartbeats 5000000 in
theorem dictionary_ok : poolValid dictionary = true := by decide +kernel

private noncomputable def verified (m k : Nat) (pieces : List (Nat × Nat)) : Bool :=
  let codes := pieces.flatMap fun (n,code) => unpack n code
  (if k = 0 then E19H3Case5PackedGeometry.streamPrefix (poolFits dictionary) 2 1 4 m codes
    else E19H3Case5PackedGeometry.streamSecond (poolFits dictionary) 2 1 3 m k codes) == some []

theorem verifyStream (m k : Nat) (pieces : List (Nat × Nat)) (h : verified m k pieces = true) :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.Certificate (215,m,k) := by
  intro p hp
  unfold verified at h
  change p ∈ OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.profiles 215 m k at hp
  by_cases hk : k = 0
  · simp only [hk,if_pos rfl] at h
    simp only [OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.profiles,hk,if_pos rfl,
      show (215 / 100 : Nat) = 2 from rfl,
      show (215 / 10 % 10 : Nat) = 1 from rfl,
      show (215 % 10 - 1 : Nat) = 4 from rfl] at hp
    exact schedule_of_pool _ _ _ dictionary_ok
      (E19H3Case5PackedGeometry.stream_prefix _ _ _ _ _ _ (beq_iff_eq.mp h)) p hp
  · simp only [hk,if_false] at h
    simp only [OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.profiles,hk,if_false,
      show (215 / 100 : Nat) = 2 from rfl,
      show (215 / 10 % 10 : Nat) = 1 from rfl,
      show (215 % 10 - 2 : Nat) = 3 from rfl] at hp
    exact schedule_of_pool _ _ _ dictionary_ok
      (E19H3Case5PackedGeometry.stream_second _ _ _ _ _ _ _ (beq_iff_eq.mp h)) p hp


theorem verify (m k : Nat) (codes : List (Nat × Nat))
    (h : zipAll (poolFits dictionary) (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.profiles 215 m k)
        (codes.flatMap fun (n,code) => unpack n code) = true) :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.Certificate (215,m,k) := by
  intro p hp
  exact schedule_of_pool _ _ _ dictionary_ok h p hp

end E19Case5Ordered.W215

namespace E19Case5Ordered.W115
open E19H3Case5Schedules E19H3Case5ManyWitness E19H3SmallCases E19H3SmallTables E19H3Case5ProfileOrder

private def shape0 : List Vertex := [(9, 0, 3), (7, 0, 2), (8, 0, 2), (8, 0, 2), (8, 0, 2), (8, 0, 2), (8, 0, 2)]
private def shape1 : List Vertex := [(9, 0, 3), (7, 0, 2), (10, 0, 4), (8, 0, 2), (8, 0, 2), (8, 0, 2), (8, 0, 2), (8, 0, 2)]

private noncomputable def dictionary : Lean.RArray ScheduleTemplate := .branch 478 (.branch 239 (.branch 119 (.branch 59 (.branch 29 (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf ⟨shape0, 12037496294738742⟩) (.branch 2 (.leaf ⟨shape0, 11347886726806326⟩) (.leaf ⟨shape0, 10533818626268982⟩))) (.branch 5 (.branch 4 (.leaf ⟨shape0, 58916077515186486⟩) (.leaf ⟨shape0, 10546342750157622⟩)) (.branch 6 (.leaf ⟨shape0, 55370943080832822⟩) (.leaf ⟨shape0, 16896832237526838⟩)))) (.branch 10 (.branch 8 (.leaf ⟨shape0, 77813391663048246⟩) (.branch 9 (.leaf ⟨shape0, 58576336229637942⟩) (.leaf ⟨shape0, 20903769362234166⟩))) (.branch 12 (.branch 11 (.leaf ⟨shape0, 109875150687379254⟩) (.leaf ⟨shape0, 109273992787753782⟩)) (.branch 13 (.leaf ⟨shape0, 128410855147753782⟩) (.leaf ⟨shape0, 77112040642236726⟩))))) (.branch 21 (.branch 17 (.branch 15 (.leaf ⟨shape0, 57975178282983222⟩) (.branch 16 (.leaf ⟨shape0, 20102225386331958⟩) (.leaf ⟨shape0, 11626524039876918⟩))) (.branch 19 (.branch 18 (.leaf ⟨shape0, 10824980063228214⟩) (.leaf ⟨shape0, 78754266523836726⟩)) (.branch 20 (.leaf ⟨shape0, 78655639042335030⟩) (.leaf ⟨shape0, 66129948843843894⟩)))) (.branch 25 (.branch 23 (.branch 22 (.leaf ⟨shape0, 77201275113869622⟩) (.leaf ⟨shape0, 17235766360838454⟩)) (.branch 24 (.leaf ⟨shape0, 58926999482672694⟩) (.leaf ⟨shape0, 110225813940414006⟩))) (.branch 27 (.branch 26 (.leaf ⟨shape0, 58626420497588022⟩) (.leaf ⟨shape0, 110726778931231542⟩)) (.branch 28 (.leaf ⟨shape0, 20978119029099318⟩) (.leaf ⟨shape0, 59427964426460982⟩)))))) (.branch 44 (.branch 36 (.branch 32 (.branch 30 (.leaf ⟨shape0, 20164833778170678⟩) (.branch 31 (.leaf ⟨shape0, 109927583219740470⟩) (.leaf ⟨shape0, 78656409569534262⟩))) (.branch 34 (.branch 33 (.leaf ⟨shape0, 11627294567076150⟩) (.leaf ⟨shape0, 10825750590427446⟩)) (.branch 35 (.leaf ⟨shape0, 117139913541028662⟩) (.leaf ⟨shape0, 65853623160146742⟩)))) (.branch 40 (.branch 38 (.branch 37 (.leaf ⟨shape0, 78654061257347382⟩) (.leaf ⟨shape0, 110816013402864438⟩)) (.branch 39 (.leaf ⟨shape0, 59517198897347382⟩) (.leaf ⟨shape0, 58715654921445174⟩))) (.branch 42 (.branch 41 (.leaf ⟨shape0, 110717385921362742⟩) (.leaf ⟨shape0, 59418571415845686⟩)) (.branch 43 (.leaf ⟨shape0, 58617027439943478⟩) (.leaf ⟨shape0, 117152437617888054⟩))))) (.branch 51 (.branch 47 (.branch 45 (.leaf ⟨shape0, 20966377754819382⟩) (.branch 46 (.leaf ⟨shape0, 77852517280698678⟩) (.leaf ⟨shape0, 20453671311122742⟩))) (.branch 49 (.branch 48 (.leaf ⟨shape0, 20152309654282038⟩) (.leaf ⟨shape0, 78654097987936566⟩)) (.branch 50 (.leaf ⟨shape0, 65352486899818806⟩) (.leaf ⟨shape0, 77976804579811638⟩)))) (.branch 55 (.branch 53 (.branch 52 (.leaf ⟨shape0, 77124418083393846⟩) (.leaf ⟨shape0, 77802286329270582⟩)) (.branch 54 (.leaf ⟨shape0, 58926864895975734⟩) (.leaf ⟨shape0, 59741703524458806⟩))) (.branch 57 (.branch 56 (.leaf ⟨shape0, 77125188610593078⟩) (.leaf ⟨shape0, 58940159595585846⟩)) (.branch 58 (.leaf ⟨shape0, 10847521041453366⟩) (.leaf ⟨shape0, 10834996916818230⟩))))))) (.branch 89 (.branch 74 (.branch 66 (.branch 62 (.branch 60 (.leaf ⟨shape0, 65852669218880310⟩) (.branch 61 (.leaf ⟨shape0, 20465241542267190⟩) (.leaf ⟨shape0, 58929176525349174⟩))) (.branch 64 (.branch 63 (.leaf ⟨shape0, 20452717417632054⟩) (.leaf ⟨shape0, 77813391286814262⟩)) (.branch 65 (.leaf ⟨shape0, 65790231589494582⟩) (.leaf ⟨shape0, 154761612997314102⟩)))) (.branch 70 (.branch 68 (.branch 67 (.leaf ⟨shape0, 129112205744555574⟩) (.leaf ⟨shape0, 17246724587128374⟩)) (.branch 69 (.leaf ⟨shape0, 128511047844930102⟩) (.leaf ⟨shape0, 21066655892382006⟩))) (.branch 72 (.branch 71 (.leaf ⟨shape0, 77212233340159542⟩) (.leaf ⟨shape0, 20265111963509046⟩)) (.branch 73 (.leaf ⟨shape0, 78605542205071926⟩) (.leaf ⟨shape0, 129904356710588982⟩))))) (.branch 81 (.branch 77 (.branch 75 (.leaf ⟨shape0, 77803998229169718⟩) (.branch 76 (.leaf ⟨shape0, 17058862717041462⟩) (.leaf ⟨shape0, 155112276250535478⟩))) (.branch 79 (.branch 78 (.leaf ⟨shape0, 20465608076468790⟩) (.leaf ⟨shape0, 65339350913656374⟩)) (.branch 80 (.leaf ⟨shape0, 58926999106438710⟩) (.leaf ⟨shape0, 116638165371397686⟩)))) (.branch 85 (.branch 83 (.branch 82 (.leaf ⟨shape0, 110225813564180022⟩) (.leaf ⟨shape0, 65038771928571702⟩)) (.branch 84 (.leaf ⟨shape0, 59528157041336118⟩) (.leaf ⟨shape0, 129963833988407862⟩))) (.branch 87 (.branch 86 (.leaf ⟨shape0, 78677543607525942⟩) (.leaf ⟨shape0, 110826971546106678⟩)) (.branch 88 (.leaf ⟨shape0, 154811697265264182⟩) (.leaf ⟨shape0, 21679469626274358⟩)))))) (.branch 104 (.branch 96 (.branch 92 (.branch 90 (.leaf ⟨shape0, 21266956363670070⟩) (.branch 91 (.leaf ⟨shape0, 58728961376874294⟩) (.leaf ⟨shape0, 129905127237788214⟩))) (.branch 94 (.branch 93 (.leaf ⟨shape0, 21078311691750198⟩) (.leaf ⟨shape0, 65855188293520182⟩)) (.branch 95 (.leaf ⟨shape0, 78756602136633654⟩) (.leaf ⟨shape0, 65152271751343926⟩)))) (.branch 100 (.branch 98 (.branch 97 (.leaf ⟨shape0, 17047109120352054⟩) (.leaf ⟨shape0, 117428750745522486⟩)) (.branch 99 (.leaf ⟨shape0, 65953815775021878⟩) (.leaf ⟨shape0, 21072049582776630⟩))) (.branch 102 (.branch 101 (.leaf ⟨shape0, 77804768756368950⟩) (.leaf ⟨shape0, 20270505653903670⟩)) (.branch 103 (.leaf ⟨shape0, 110817578536237878⟩) (.leaf ⟨shape0, 59518764030720822⟩))))) (.branch 111 (.branch 107 (.branch 105 (.leaf ⟨shape0, 129954440978539062⟩) (.branch 106 (.leaf ⟨shape0, 77875999631623734⟩) (.leaf ⟨shape0, 58717220054818614⟩))) (.branch 109 (.branch 108 (.leaf ⟨shape0, 77952709895573814⟩) (.leaf ⟨shape0, 20453083951833654⟩)) (.branch 110 (.leaf ⟨shape0, 20257981529268534⟩) (.leaf ⟨shape0, 77825768679449142⟩)))) (.branch 115 (.branch 113 (.branch 112 (.leaf ⟨shape0, 58941724681183542⟩) (.leaf ⟨shape0, 111042083163349302⟩)) (.branch 114 (.leaf ⟨shape0, 10651831211823414⟩) (.leaf ⟨shape0, 77976021400998198⟩))) (.branch 117 (.branch 116 (.leaf ⟨shape0, 17051634439196982⟩) (.leaf ⟨shape0, 78627312656097846⟩)) (.branch 118 (.leaf ⟨shape0, 77963533959176502⟩) (.leaf ⟨shape0, 78679745153933622⟩)))))))) (.branch 179 (.branch 149 (.branch 134 (.branch 126 (.branch 122 (.branch 120 (.leaf ⟨shape0, 65858172510937398⟩) (.branch 121 (.leaf ⟨shape0, 78628083183297078⟩) (.leaf ⟨shape0, 65056628534288694⟩))) (.branch 124 (.branch 123 (.leaf ⟨shape0, 77826539206648374⟩) (.leaf ⟨shape0, 58929200604324150⟩)) (.branch 125 (.leaf ⟨shape0, 10639307087188278⟩) (.leaf ⟨shape0, 65952861833755446⟩)))) (.branch 130 (.branch 128 (.branch 127 (.leaf ⟨shape0, 77815556054110518⟩) (.leaf ⟨shape0, 21660683251204662⟩)) (.branch 129 (.leaf ⟨shape0, 20157788385314358⟩) (.leaf ⟨shape0, 58030741281965622⟩))) (.branch 132 (.branch 131 (.leaf ⟨shape0, 109329555786736182⟩) (.leaf ⟨shape0, 20959332361216566⟩)) (.branch 133 (.leaf ⟨shape0, 58718088143446326⟩) (.leaf ⟨shape0, 129955223545225782⟩))))) (.branch 141 (.branch 137 (.branch 135 (.leaf ⟨shape0, 20968725454879542⟩) (.branch 136 (.leaf ⟨shape0, 77275624298684982⟩) (.leaf ⟨shape0, 65853622548020022⟩))) (.branch 139 (.branch 138 (.leaf ⟨shape0, 110818361102924598⟩) (.leaf ⟨shape0, 59430312126521142⟩)) (.branch 140 (.leaf ⟨shape0, 59528939608022838⟩) (.leaf ⟨shape0, 20466390643155510⟩)))) (.branch 145 (.branch 143 (.branch 142 (.leaf ⟨shape0, 77854865063806518⟩) (.leaf ⟨shape0, 20265894530195766⟩)) (.branch 144 (.leaf ⟨shape0, 109326424755764022⟩) (.leaf ⟨shape0, 58040134374882102⟩))) (.branch 147 (.branch 146 (.leaf ⟨shape0, 20154742924058934⟩) (.leaf ⟨shape0, 21655986794046006⟩)) (.branch 148 (.leaf ⟨shape0, 21067438459068726⟩) (.leaf ⟨shape0, 128561914679566902⟩)))))) (.branch 164 (.branch 156 (.branch 152 (.branch 150 (.leaf ⟨shape0, 78665802050324022⟩) (.branch 151 (.leaf ⟨shape0, 21255214805721654⟩) (.leaf ⟨shape0, 59519546597407542⟩))) (.branch 154 (.branch 153 (.leaf ⟨shape0, 78656409039708726⟩) (.leaf ⟨shape0, 20167181478230838⟩)) (.branch 155 (.leaf ⟨shape0, 111430343065406262⟩) (.leaf ⟨shape0, 78756809865568566⟩)))) (.branch 160 (.branch 158 (.branch 157 (.leaf ⟨shape0, 117139949611715382⟩) (.leaf ⟨shape0, 65052310943632182⟩)) (.branch 159 (.leaf ⟨shape0, 111042095202836790⟩) (.leaf ⟨shape0, 65853854920280886⟩))) (.branch 162 (.branch 161 (.leaf ⟨shape0, 58918620952469814⟩) (.leaf ⟨shape0, 20978155195337526⟩)) (.branch 163 (.leaf ⟨shape0, 78677408963535414⟩) (.leaf ⟨shape0, 58941736720671030⟩))))) (.branch 171 (.branch 167 (.branch 165 (.leaf ⟨shape0, 20465620115956278⟩) (.branch 166 (.leaf ⟨shape0, 12060807271457334⟩) (.leaf ⟨shape0, 130064675055804726⟩))) (.branch 169 (.branch 168 (.leaf ⟨shape0, 21078323683461942⟩) (.leaf ⟨shape0, 65953827814509366⟩)) (.branch 170 (.leaf ⟨shape0, 11660035283132982⟩) (.leaf ⟨shape0, 77826551246135862⟩)))) (.branch 175 (.branch 173 (.branch 172 (.leaf ⟨shape0, 20176611170913078⟩) (.leaf ⟨shape0, 20971893086363958⟩)) (.branch 174 (.leaf ⟨shape0, 20270517693391158⟩) (.leaf ⟨shape0, 10836574089679158⟩))) (.branch 177 (.branch 176 (.leaf ⟨shape0, 65041327921171254⟩) (.leaf ⟨shape0, 65039786866772790⟩)) (.branch 178 (.leaf ⟨shape0, 20157825032855862⟩) (.leaf ⟨shape0, 20257993568756022⟩))))))) (.branch 209 (.branch 194 (.branch 186 (.branch 182 (.branch 180 (.leaf ⟨shape0, 78678179490734646⟩) (.branch 181 (.leaf ⟨shape0, 78656641329668406⟩) (.leaf ⟨shape0, 59442689566931766⟩))) (.branch 184 (.branch 183 (.leaf ⟨shape0, 58641145590283062⟩) (.leaf ⟨shape0, 58739773071784758⟩)) (.branch 185 (.leaf ⟨shape0, 77876635514085942⟩) (.leaf ⟨shape0, 20170349157490998⟩)))) (.branch 190 (.branch 188 (.branch 187 (.leaf ⟨shape0, 21072061622264118⟩) (.leaf ⟨shape0, 77976803967684918⟩)) (.branch 189 (.leaf ⟨shape0, 59542858102831926⟩) (.leaf ⟨shape0, 65855200333007670⟩))) (.branch 192 (.branch 191 (.leaf ⟨shape0, 78679720462831926⟩) (.leaf ⟨shape0, 77277202001371446⟩)) (.branch 193 (.leaf ⟨shape0, 58741314126183222⟩) (.leaf ⟨shape0, 77878176486183222⟩))))) (.branch 201 (.branch 197 (.branch 195 (.leaf ⟨shape0, 77954886833180982⟩) (.branch 196 (.leaf ⟨shape0, 65330948256702774⟩) (.leaf ⟨shape0, 11650642190962998⟩))) (.branch 199 (.branch 198 (.leaf ⟨shape0, 10651843251310902⟩) (.leaf ⟨shape0, 20453095991321142⟩)) (.branch 200 (.leaf ⟨shape0, 10639319126675766⟩) (.leaf ⟨shape0, 20266004649179958⟩)))) (.branch 205 (.branch 203 (.branch 202 (.leaf ⟨shape0, 20453866518520374⟩) (.leaf ⟨shape0, 20253480524544822⟩)) (.branch 204 (.leaf ⟨shape0, 65953644400442166⟩) (.leaf ⟨shape0, 77865652361548086⟩))) (.branch 207 (.branch 206 (.leaf ⟨shape0, 20257810154688822⟩) (.leaf ⟨shape0, 154811696583340086⟩)) (.branch 208 (.leaf ⟨shape0, 129162289330581558⟩) (.leaf ⟨shape0, 78665018801713206⟩)))))) (.branch 224 (.branch 216 (.branch 212 (.branch 210 (.leaf ⟨shape0, 34094007407747382⟩) (.branch 211 (.leaf ⟨shape0, 33280135043686710⟩) (.leaf ⟨shape0, 40215173322050358⟩))) (.branch 214 (.branch 213 (.leaf ⟨shape0, 117163395128101686⟩) (.leaf ⟨shape0, 65864580622584630⟩)) (.branch 215 (.leaf ⟨shape0, 130265194964070966⟩) (.leaf ⟨shape0, 78778518636989238⟩)))) (.branch 220 (.branch 218 (.branch 217 (.leaf ⟨shape0, 78177360654316086⟩) (.leaf ⟨shape0, 65352656981094198⟩)) (.branch 219 (.leaf ⟨shape0, 39703445418156342⟩) (.leaf ⟨shape0, 65063036598906678⟩))) (.branch 222 (.branch 221 (.leaf ⟨shape0, 39413629393177398⟩) (.leaf ⟨shape0, 33292463431098678⟩)) (.branch 223 (.leaf ⟨shape0, 117157133018008374⟩) (.leaf ⟨shape0, 65858318512491318⟩))))) (.branch 231 (.branch 227 (.branch 225 (.leaf ⟨shape0, 78658756739768886⟩) (.branch 226 (.leaf ⟨shape0, 40208911260852534⟩) (.leaf ⟨shape0, 65056774583618358⟩))) (.branch 229 (.branch 228 (.leaf ⟨shape0, 39407367331979574⟩) (.leaf ⟨shape0, 65044250459729718⟩)) (.branch 230 (.leaf ⟨shape0, 39395038896791862⟩) (.leaf ⟨shape0, 117440491337878326⟩)))) (.branch 235 (.branch 233 (.branch 232 (.leaf ⟨shape0, 66141676833107766⟩) (.leaf ⟨shape0, 40492269628498230⟩)) (.branch 234 (.leaf ⟨shape0, 78661104969654582⟩) (.leaf ⟨shape0, 78677445081997878⟩))) (.branch 237 (.branch 236 (.leaf ⟨shape0, 10846822751179062⟩) (.leaf ⟨shape0, 65858220668887350⟩)) (.branch 238 (.leaf ⟨shape0, 78778420745609526⟩) (.leaf ⟨shape0, 10651879369773366⟩))))))))) (.branch 358 (.branch 298 (.branch 268 (.branch 253 (.branch 246 (.branch 242 (.branch 240 (.leaf ⟨shape0, 39407562973651254⟩) (.branch 241 (.leaf ⟨shape0, 65044152615379254⟩) (.leaf ⟨shape0, 65352559136743734⟩))) (.branch 244 (.branch 243 (.leaf ⟨shape0, 78178754942935350⟩) (.leaf ⟨shape0, 65344658223079734⟩)) (.branch 245 (.leaf ⟨shape0, 40204214614457142⟩) (.leaf ⟨shape0, 34092478392836406⟩)))) (.branch 249 (.branch 247 (.leaf ⟨shape0, 77476046176723254⟩) (.branch 248 (.leaf ⟨shape0, 59729361520586550⟩) (.leaf ⟨shape0, 78665837968912182⟩))) (.branch 251 (.branch 250 (.leaf ⟨shape0, 33290934416187702⟩) (.leaf ⟨shape0, 59723099458642230⟩)) (.branch 252 (.leaf ⟨shape0, 78659575906967862⟩) (.leaf ⟨shape0, 58921555529769270⟩))))) (.branch 260 (.branch 256 (.branch 254 (.leaf ⟨shape0, 33278410339328310⟩) (.branch 255 (.leaf ⟨shape0, 128862505045729590⟩) (.leaf ⟨shape0, 117440503377365814⟩))) (.branch 258 (.branch 257 (.leaf ⟨shape0, 77576410354295094⟩) (.leaf ⟨shape0, 66141688919624502⟩)) (.branch 259 (.leaf ⟨shape0, 40492281620209974⟩) (.leaf ⟨shape0, 65352669020581686⟩)))) (.branch 264 (.branch 262 (.branch 261 (.leaf ⟨shape0, 39703457457643830⟩) (.leaf ⟨shape0, 34094019447234870⟩)) (.branch 263 (.leaf ⟨shape0, 117157145057495862⟩) (.leaf ⟨shape0, 65858330551978806⟩))) (.branch 266 (.branch 265 (.leaf ⟨shape0, 78778530628700982⟩) (.leaf ⟨shape0, 58922913170100534⟩)) (.branch 267 (.leaf ⟨shape0, 65334078571225398⟩) (.leaf ⟨shape0, 65056786576076598⟩)))))) (.branch 283 (.branch 275 (.branch 271 (.branch 269 (.leaf ⟨shape0, 39407379371467062⟩) (.branch 270 (.leaf ⟨shape0, 78661116961366326⟩) (.leaf ⟨shape0, 39395050936279350⟩))) (.branch 273 (.branch 272 (.leaf ⟨shape0, 65044262499217206⟩) (.leaf ⟨shape0, 78677457121485366⟩)) (.branch 274 (.leaf ⟨shape0, 77859768721940790⟩) (.leaf ⟨shape0, 78678264249196854⟩)))) (.branch 279 (.branch 277 (.branch 276 (.leaf ⟨shape0, 65858232708374838⟩) (.leaf ⟨shape0, 58940243824222518⟩)) (.branch 278 (.leaf ⟨shape0, 65056688731726134⟩) (.leaf ⟨shape0, 39407575013138742⟩))) (.branch 281 (.branch 280 (.leaf ⟨shape0, 65044164654866742⟩) (.leaf ⟨shape0, 59741787800871222⟩)) (.branch 282 (.leaf ⟨shape0, 10847605317865782⟩) (.leaf ⟨shape0, 10835081193230646⟩))))) (.branch 290 (.branch 286 (.branch 284 (.leaf ⟨shape0, 65352571176231222⟩) (.branch 285 (.leaf ⟨shape0, 116061283769715510⟩) (.leaf ⟨shape0, 64762469311974198⟩))) (.branch 288 (.branch 287 (.leaf ⟨shape0, 40506370878218550⟩) (.leaf ⟨shape0, 128853099432022326⟩)) (.branch 289 (.leaf ⟨shape0, 117435806449541430⟩) (.leaf ⟨shape0, 78761309624017206⟩)))) (.branch 294 (.branch 292 (.branch 291 (.leaf ⟨shape0, 66136991944024374⟩) (.leaf ⟨shape0, 39705022591017270⟩)) (.branch 293 (.leaf ⟨shape0, 58722698021625654⟩) (.leaf ⟨shape0, 65335448015151414⟩))) (.branch 296 (.branch 295 (.leaf ⟨shape0, 39507767628013878⟩) (.leaf ⟨shape0, 39495243551154486⟩)) (.branch 297 (.leaf ⟨shape0, 59743352934244662⟩) (.leaf ⟨shape0, 78679829382570294⟩))))))) (.branch 328 (.branch 313 (.branch 305 (.branch 301 (.branch 299 (.leaf ⟨shape0, 65808086996712246⟩) (.branch 300 (.leaf ⟨shape0, 58941808957595958⟩) (.leaf ⟨shape0, 65156881346601270⟩))) (.branch 303 (.branch 302 (.leaf ⟨shape0, 78778456864071990⟩) (.leaf ⟨shape0, 65352595302981942⟩)) (.branch 304 (.leaf ⟨shape0, 77976912935199030⟩) (.leaf ⟨shape0, 58929284880736566⟩)))) (.branch 309 (.branch 307 (.branch 306 (.leaf ⟨shape0, 39395075015254326⟩) (.leaf ⟨shape0, 65144357269741878⟩)) (.branch 308 (.leaf ⟨shape0, 33292316183269686⟩) (.leaf ⟨shape0, 66135267523334454⟩))) (.branch 311 (.branch 310 (.leaf ⟨shape0, 39703481536618806⟩) (.leaf ⟨shape0, 58728862239219510⟩)) (.branch 312 (.leaf ⟨shape0, 78166266936762678⟩) (.leaf ⟨shape0, 65344694341542198⟩))))) (.branch 320 (.branch 316 (.branch 314 (.leaf ⟨shape1, 771905786914548150⟩) (.branch 315 (.leaf ⟨shape1, 3548454122073434550⟩) (.leaf ⟨shape1, 3750443204188907958⟩))) (.branch 318 (.branch 317 (.leaf ⟨shape1, 3596546760627567030⟩) (.leaf ⟨shape1, 723813148407444918⟩)) (.branch 319 (.leaf ⟨shape1, 6783485611871647158⟩) (.leaf ⟨shape1, 675338523963760950⟩)))) (.branch 324 (.branch 322 (.branch 321 (.leaf ⟨shape1, 6878167994025095478⟩) (.leaf ⟨shape1, 694275000412086582⟩)) (.branch 323 (.leaf ⟨shape1, 3800189027243307318⟩) (.leaf ⟨shape1, 3547702674598965558⟩))) (.branch 326 (.branch 325 (.leaf ⟨shape1, 726637338421502262⟩) (.leaf ⟨shape1, 6926210536124823990⟩)) (.branch 327 (.leaf ⟨shape1, 7032014341090881846⟩) (.leaf ⟨shape1, 3599001489056706870⟩)))))) (.branch 343 (.branch 335 (.branch 331 (.branch 329 (.leaf ⟨shape1, 672514333902674358⟩) (.branch 330 (.leaf ⟨shape1, 727019324270649654⟩) (.leaf ⟨shape1, 675733033841991990⟩))) (.branch 333 (.branch 332 (.leaf ⟨shape1, 6880622722543161654⟩) (.leaf ⟨shape1, 3544546595190911286⟩)) (.branch 334 (.leaf ⟨shape1, 745573814869827894⟩) (.leaf ⟨shape1, 3499660132540387638⟩)))) (.branch 339 (.branch 337 (.branch 336 (.leaf ⟨shape1, 3800990571172180278⟩) (.leaf ⟨shape1, 3749691756714438966⟩)) (.branch 338 (.leaf ⟨shape1, 674536979987112246⟩) (.leaf ⟨shape1, 3772142815587737910⟩))) (.branch 341 (.branch 340 (.leaf ⟨shape1, 8317686183085678902⟩) (.leaf ⟨shape1, 5035363598709236022⟩)) (.branch 342 (.leaf ⟨shape1, 8314480007134294326⟩) (.leaf ⟨shape1, 5032157422757851446⟩))))) (.branch 350 (.branch 346 (.branch 344 (.leaf ⟨shape1, 671319845516251446⟩) (.branch 345 (.leaf ⟨shape1, 4980858608300110134⟩) (.leaf ⟨shape1, 694213945349280054⟩))) (.branch 348 (.branch 347 (.leaf ⟨shape1, 3595840713191120694⟩) (.leaf ⟨shape1, 723407679873782070⟩)) (.branch 349 (.leaf ⟨shape1, 3800998398838537014⟩) (.leaf ⟨shape1, 3804203791987342134⟩)))) (.branch 354 (.branch 352 (.branch 351 (.leaf ⟨shape1, 8317685400283099446⟩) (.leaf ⟨shape1, 5035362815906656566⟩)) (.branch 353 (.leaf ⟨shape1, 8317735496826429750⟩) (.leaf ⟨shape1, 4984126622021329206⟩))) (.branch 356 (.branch 355 (.leaf ⟨shape1, 8315330864851693878⟩) (.leaf ⟨shape1, 4980118902188847414⟩)) (.branch 357 (.leaf ⟨shape1, 5035412912449986870⟩) (.leaf ⟨shape1, 5032206736498602294⟩)))))))) (.branch 418 (.branch 388 (.branch 373 (.branch 365 (.branch 361 (.branch 359 (.leaf ⟨shape1, 3752904977482571574⟩) (.branch 360 (.leaf ⟨shape1, 693461715113382198⟩) (.leaf ⟨shape1, 771901090368089910⟩))) (.branch 363 (.branch 362 (.leaf ⟨shape1, 746251683163480374⟩) (.leaf ⟨shape1, 723808451860986678⟩)) (.branch 364 (.leaf ⟨shape1, 672509637356216118⟩) (.leaf ⟨shape1, 4980908704795664694⟩)))) (.branch 369 (.branch 367 (.branch 366 (.leaf ⟨shape1, 4984077308328354102⟩) (.leaf ⟨shape1, 675715030505021238⟩)) (.branch 368 (.leaf ⟨shape1, 727013845009791798⟩) (.leaf ⟨shape1, 3823428323213816118⟩))) (.branch 371 (.branch 370 (.leaf ⟨shape1, 4980907922040860982⟩) (.leaf ⟨shape1, 4984064001448915254⟩)) (.branch 372 (.leaf ⟨shape1, 3772129508756074806⟩) (.leaf ⟨shape1, 5035376122786095414⟩))))) (.branch 380 (.branch 376 (.branch 374 (.leaf ⟨shape1, 672121389492900150⟩) (.branch 375 (.leaf ⟨shape1, 3565444662702018870⟩) (.leaf ⟨shape1, 5035425436526846262⟩))) (.branch 378 (.branch 377 (.leaf ⟨shape1, 694263259090030902⟩) (.leaf ⟨shape1, 674525238665056566⟩)) (.branch 379 (.leaf ⟨shape1, 4233832121676210486⟩) (.leaf ⟨shape1, 9978485278192277046⟩)))) (.branch 384 (.branch 382 (.branch 381 (.leaf ⟨shape1, 1339398897921302838⟩) (.leaf ⟨shape1, 7541791589227432758⟩)) (.branch 383 (.leaf ⟨shape1, 9965660574566084406⟩) (.leaf ⟨shape1, 8324900054366560566⟩))) (.branch 386 (.branch 385 (.leaf ⟨shape1, 4942384473001595190⟩) (.leaf ⟨shape1, 4259469004803960630⟩)) (.branch 387 (.leaf ⟨shape1, 1309810653518569782⟩) (.leaf ⟨shape1, 1155964306452783414⟩)))))) (.branch 403 (.branch 395 (.branch 391 (.branch 389 (.leaf ⟨shape1, 1155890727313117494⟩) (.branch 390 (.leaf ⟨shape1, 1103802892955586870⟩) (.leaf ⟨shape1, 4214932434844000566⟩))) (.branch 393 (.branch 392 (.leaf ⟨shape1, 7093276854989496630⟩) (.leaf ⟨shape1, 7497255019220443446⟩)) (.branch 394 (.leaf ⟨shape1, 1387486057262353206⟩) (.leaf ⟨shape1, 4990476328800923958⟩)))) (.branch 399 (.branch 397 (.branch 396 (.leaf ⟨shape1, 1361836650010714422⟩) (.leaf ⟨shape1, 5040973599329792310⟩)) (.branch 398 (.leaf ⟨shape1, 1286904812363485494⟩) (.leaf ⟨shape1, 7541840902921154358⟩))) (.branch 401 (.branch 400 (.leaf ⟨shape1, 7131550579874098998⟩) (.leaf ⟨shape1, 4990538949421113654⟩)) (.branch 402 (.leaf ⟨shape1, 5035513080985887030⟩) (.leaf ⟨shape1, 7106702716598362422⟩))))) (.branch 410 (.branch 406 (.branch 404 (.leaf ⟨shape1, 3823578588245270838⟩) (.branch 405 (.leaf ⟨shape1, 3565594144978669878⟩) (.leaf ⟨shape1, 1104665491947266358⟩))) (.branch 408 (.branch 407 (.leaf ⟨shape1, 8317835665362329910⟩) (.leaf ⟨shape1, 1288100083463561526⟩)) (.branch 409 (.leaf ⟨shape1, 1338992646721016118⟩) (.leaf ⟨shape1, 3759655456155312438⟩)))) (.branch 414 (.branch 412 (.branch 411 (.leaf ⟨shape1, 1287693832215499062⟩) (.leaf ⟨shape1, 1180738590588854070⟩)) (.branch 413 (.leaf ⟨shape1, 4989688091703714102⟩) (.leaf ⟨shape1, 3772292297864388918⟩))) (.branch 416 (.branch 415 (.leaf ⟨shape1, 5041788450138104118⟩) (.leaf ⟨shape1, 4990489635632587062⟩)) (.branch 417 (.leaf ⟨shape1, 1104604436932235574⟩) (.leaf ⟨shape1, 5035525605062746422⟩))))))) (.branch 448 (.branch 433 (.branch 425 (.branch 421 (.branch 419 (.leaf ⟨shape1, 3823418905748738358⟩) (.branch 420 (.leaf ⟨shape1, 4984226790605005110⟩) (.leaf ⟨shape1, 1309798912196514102⟩))) (.branch 423 (.branch 422 (.leaf ⟨shape1, 5032197319033524534⟩) (.leaf ⟨shape1, 3771490753935515958⟩)) (.branch 424 (.leaf ⟨shape1, 1290924261338194230⟩) (.leaf ⟨shape1, 1342605061597307190⟩)))) (.branch 429 (.branch 427 (.branch 426 (.leaf ⟨shape1, 4214637322974470454⟩) (.leaf ⟨shape1, 7093783287048839478⟩)) (.branch 428 (.leaf ⟨shape1, 8317134302196961590⟩) (.leaf ⟨shape1, 4945639950418350390⟩))) (.branch 431 (.branch 430 (.leaf ⟨shape1, 4989737393216860470⟩) (.leaf ⟨shape1, 1385983150121082678⟩)) (.branch 432 (.leaf ⟨shape1, 1361159552244261174⟩) (.leaf ⟨shape1, 1309059193809871158⟩))))) (.branch 440 (.branch 436 (.branch 434 (.leaf ⟨shape1, 1291306247139565878⟩) (.branch 435 (.leaf ⟨shape1, 3715175232525246774⟩) (.leaf ⟨shape1, 1342198810397020470⟩))) (.branch 438 (.branch 437 (.leaf ⟨shape1, 1309860737738744118⟩) (.leaf ⟨shape1, 1290110976039489846⟩)) (.branch 439 (.leaf ⟨shape1, 10004175376619695926⟩) (.leaf ⟨shape1, 3849820530960894774⟩)))) (.branch 444 (.branch 442 (.branch 441 (.leaf ⟨shape1, 8324950138634510646⟩) (.leaf ⟨shape1, 1339394189235419958⟩)) (.branch 443 (.leaf ⟨shape1, 5041838534406054198⟩) (.leaf ⟨shape1, 8319229744707412278⟩))) (.branch 446 (.branch 445 (.leaf ⟨shape1, 5035526375589945654⟩) (.leaf ⟨shape1, 4990539719900537142⟩)) (.branch 447 (.leaf ⟨shape1, 3772194440957862198⟩) (.leaf ⟨shape1, 1361837420490137910⟩)))))) (.branch 463 (.branch 455 (.branch 451 (.branch 449 (.leaf ⟨shape1, 3823579358820245814⟩) (.branch 450 (.leaf ⟨shape1, 5032899440450711862⟩) (.leaf ⟨shape1, 4984227561132204342⟩))) (.branch 453 (.branch 452 (.leaf ⟨shape1, 1309799682723713334⟩) (.leaf ⟨shape1, 1288095374730649398⟩)) (.branch 454 (.leaf ⟨shape1, 5035415224031584566⟩) (.leaf ⟨shape1, 1338993417248215350⟩)))) (.branch 459 (.branch 457 (.branch 456 (.leaf ⟨shape1, 1103852977223536950⟩) (.leaf ⟨shape1, 3771392896981213494⟩)) (.branch 458 (.leaf ⟨shape1, 1286905582890684726⟩) (.leaf ⟨shape1, 1342599582384225078⟩))) (.branch 461 (.branch 460 (.leaf ⟨shape1, 3772279761559925046⟩) (.leaf ⟨shape1, 1291300767879454518⟩)) (.branch 462 (.leaf ⟨shape1, 5041825227526615350⟩) (.leaf ⟨shape1, 4984214254252765494⟩))))) (.branch 470 (.branch 466 (.branch 464 (.leaf ⟨shape1, 3823591882897105206⟩) (.branch 465 (.leaf ⟨shape1, 1287707126867333430⟩) (.leaf ⟨shape1, 3801327120419557686⟩))) (.branch 468 (.branch 467 (.leaf ⟨shape1, 3753233699062845750⟩) (.leaf ⟨shape1, 4984128933602926902⟩)) (.branch 469 (.leaf ⟨shape1, 1309848996464464182⟩) (.leaf ⟨shape1, 9904743183487098678⟩)))) (.branch 474 (.branch 472 (.branch 471 (.leaf ⟨shape1, 2001519573754765110⟩) (.leaf ⟨shape1, 1976671710479028534⟩)) (.branch 473 (.leaf ⟨shape1, 4955209127705612598⟩) (.leaf ⟨shape1, 3617432230655037750⟩))) (.branch 476 (.branch 475 (.leaf ⟨shape1, 5031355805463351606⟩) (.leaf ⟨shape1, 1925385420098146614⟩)) (.branch 477 (.leaf ⟨shape1, 3617031458690601270⟩) (.leaf ⟨shape1, 5030955033498915126⟩)))))))))) (.branch 717 (.branch 597 (.branch 537 (.branch 507 (.branch 492 (.branch 485 (.branch 481 (.branch 479 (.leaf ⟨shape1, 3565745168309719350⟩) (.branch 480 (.leaf ⟨shape1, 1924583876121497910⟩) (.leaf ⟨shape1, 8267939503845437238⟩))) (.branch 483 (.branch 482 (.leaf ⟨shape1, 5034561198612156726⟩) (.leaf ⟨shape1, 2206714049019043638⟩)) (.branch 484 (.leaf ⟨shape1, 2181866185743307062⟩) (.leaf ⟨shape1, 3822626705919316278⟩)))) (.branch 488 (.branch 486 (.leaf ⟨shape1, 5003300983504941366⟩) (.branch 487 (.leaf ⟨shape1, 2130579895362425142⟩) (.leaf ⟨shape1, 1976721024219779382⟩))) (.branch 490 (.branch 489 (.leaf ⟨shape1, 5054649894458237238⟩) (.leaf ⟨shape1, 3823778925317071158⟩)) (.branch 491 (.leaf ⟨shape1, 5035713418057687350⟩) (.leaf ⟨shape1, 3565794482050470198⟩))))) (.branch 499 (.branch 495 (.branch 493 (.leaf ⟨shape1, 1925422209714262326⟩) (.branch 494 (.leaf ⟨shape1, 3770939643573997878⟩) (.leaf ⟨shape1, 1924633189862248758⟩))) (.branch 497 (.branch 496 (.leaf ⟨shape1, 2129778351385776438⟩) (.leaf ⟨shape1, 3618227512593256758⟩)) (.branch 498 (.leaf ⟨shape1, 5032151087401570614⟩) (.leaf ⟨shape1, 5035356480550375734⟩)))) (.branch 503 (.branch 501 (.branch 500 (.leaf ⟨shape1, 3823421987857535286⟩) (.leaf ⟨shape1, 4984057666044858678⟩)) (.branch 502 (.leaf ⟨shape1, 3727994407969152822⟩) (.leaf ⟨shape1, 2181916270011257142⟩))) (.branch 505 (.branch 504 (.leaf ⟨shape1, 4958488870521282870⟩) (.leaf ⟨shape1, 2130629979630375222⟩)) (.branch 506 (.leaf ⟨shape1, 3727593635981201718⟩) (.leaf ⟨shape1, 5034234776362361142⟩)))))) (.branch 522 (.branch 514 (.branch 510 (.branch 508 (.leaf ⟨shape1, 3770989727841947958⟩) (.branch 509 (.leaf ⟨shape1, 2129828435653726518⟩) (.leaf ⟨shape1, 8337774793338528054⟩))) (.branch 512 (.branch 511 (.leaf ⟨shape1, 5054650665033212214⟩) (.leaf ⟨shape1, 3822276018222829878⟩)) (.branch 513 (.leaf ⟨shape1, 5035726712661745974⟩) (.leaf ⟨shape1, 2130580665889624374⟩)))) (.branch 518 (.branch 516 (.branch 515 (.leaf ⟨shape1, 4984427898204004662⟩) (.leaf ⟨shape1, 3565795252577669430⟩)) (.branch 517 (.leaf ⟨shape1, 5054663189110071606⟩) (.leaf ⟨shape1, 3618277596861206838⟩))) (.branch 520 (.branch 519 (.leaf ⟨shape1, 1925435504366096694⟩) (.leaf ⟨shape1, 3823422758384734518⟩)) (.branch 521 (.leaf ⟨shape1, 3772123943879217462⟩) (.leaf ⟨shape1, 4984132015711723830⟩))))) (.branch 529 (.branch 525 (.branch 523 (.leaf ⟨shape1, 1924633960389447990⟩) (.branch 524 (.leaf ⟨shape1, 2129779121912975670⟩) (.leaf ⟨shape1, 3753236781171642678⟩))) (.branch 527 (.branch 526 (.leaf ⟨shape1, 5002562047920877878⟩) (.leaf ⟨shape1, 5054763357645971766⟩)) (.branch 528 (.leaf ⟨shape1, 4990840225556013366⟩) (.leaf ⟨shape1, 3618575020360110390⟩)))) (.branch 533 (.branch 531 (.branch 530 (.leaf ⟨shape1, 5035728253716144438⟩) (.leaf ⟨shape1, 3567276205854593334⟩)) (.branch 532 (.leaf ⟨shape1, 2540971157472579894⟩) (.leaf ⟨shape1, 5003365915706728758⟩))) (.branch 535 (.branch 534 (.leaf ⟨shape1, 5002564371730080054⟩) (.leaf ⟨shape1, 2540169613495931190⟩)) (.branch 536 (.leaf ⟨shape1, 4984429439210627382⟩) (.leaf ⟨shape1, 3772470681118871862⟩))))))) (.branch 567 (.branch 552 (.branch 544 (.branch 540 (.branch 538 (.leaf ⟨shape1, 2130730148166275382⟩) (.branch 539 (.leaf ⟨shape1, 4181380219424903478⟩) (.leaf ⟨shape1, 2540218927236682038⟩))) (.branch 542 (.branch 541 (.leaf ⟨shape1, 5031355854373769526⟩) (.leaf ⟨shape1, 9904743232397516598⟩)) (.branch 543 (.leaf ⟨shape1, 8362572621268489782⟩) (.leaf ⟨shape1, 5034561247522574646⟩)))) (.branch 548 (.branch 546 (.branch 545 (.leaf ⟨shape1, 5034611331790524726⟩) (.leaf ⟨shape1, 3804346999879639350⟩)) (.branch 547 (.leaf ⟨shape1, 5035427748108443958⟩) (.leaf ⟨shape1, 771901186683989814⟩))) (.branch 550 (.branch 549 (.leaf ⟨shape1, 5035413008718111030⟩) (.leaf ⟨shape1, 4935984766090121526⟩)) (.branch 551 (.leaf ⟨shape1, 9904743328713416502⟩) (.leaf ⟨shape1, 8266386657686049078⟩))))) (.branch 559 (.branch 555 (.branch 553 (.leaf ⟨shape1, 5034561343838474550⟩) (.branch 554 (.leaf ⟨shape1, 4942433883058245942⟩) (.leaf ⟨shape1, 8324147824178438454⟩))) (.branch 557 (.branch 556 (.leaf ⟨shape1, 4990489731948486966⟩) (.leaf ⟨shape1, 4182582717227344182⟩)) (.branch 558 (.leaf ⟨shape1, 6998299360878338358⟩) (.leaf ⟨shape1, 7496959907303137590⟩)))) (.branch 563 (.branch 561 (.branch 560 (.leaf ⟨shape1, 7132944755629886262⟩) (.leaf ⟨shape1, 8317737904723927350⟩)) (.branch 562 (.leaf ⟨shape1, 3772293164707488054⟩) (.leaf ⟨shape1, 8317735593094553910⟩))) (.branch 565 (.branch 564 (.leaf ⟨shape1, 8324098606753587510⟩) (.leaf ⟨shape1, 4945640046734250294⟩)) (.branch 566 (.leaf ⟨shape1, 1360358104631288118⟩) (.leaf ⟨shape1, 5041826106597318966⟩)))))) (.branch 582 (.branch 574 (.branch 570 (.branch 568 (.leaf ⟨shape1, 4984064097764815158⟩) (.branch 569 (.leaf ⟨shape1, 3772194537225986358⟩) (.leaf ⟨shape1, 5035430830217240886⟩))) (.branch 572 (.branch 571 (.leaf ⟨shape1, 1155940137369768246⟩) (.leaf ⟨shape1, 3823578684561170742⟩)) (.branch 573 (.leaf ⟨shape1, 3770739402818097462⟩) (.leaf ⟨shape1, 722310349768528182⟩)))) (.branch 578 (.branch 576 (.branch 575 (.leaf ⟨shape1, 3800189123559207222⟩) (.leaf ⟨shape1, 6987127974756258102⟩)) (.branch 577 (.leaf ⟨shape1, 3704805390379815222⟩) (.leaf ⟨shape1, 6826869275883254070⟩))) (.branch 580 (.branch 579 (.leaf ⟨shape1, 5031406071640432950⟩) (.leaf ⟨shape1, 8317686279401578806⟩)) (.branch 581 (.leaf ⟨shape1, 7105751786660962614⟩) (.leaf ⟨shape1, 722606232213033270⟩))))) (.branch 589 (.branch 585 (.branch 583 (.leaf ⟨shape1, 3772130387826778422⟩) (.branch 584 (.leaf ⟨shape1, 693412497688531254⟩) (.leaf ⟨shape1, 672108961684164918⟩))) (.branch 587 (.branch 586 (.leaf ⟨shape1, 744698788069413174⟩) (.leaf ⟨shape1, 3823429202284519734⟩)) (.branch 588 (.leaf ⟨shape1, 7036768125412470582⟩) (.leaf ⟨shape1, 725811625361838390⟩)))) (.branch 593 (.branch 591 (.branch 590 (.leaf ⟨shape1, 3822626875600843062⟩) (.leaf ⟨shape1, 3772179701567529270⟩)) (.branch 592 (.leaf ⟨shape1, 693461811429282102⟩) (.leaf ⟨shape1, 7105801100401713462⟩))) (.branch 595 (.branch 594 (.leaf ⟨shape1, 744748101810164022⟩) (.leaf ⟨shape1, 3823478516025270582⟩)) (.branch 596 (.leaf ⟨shape1, 694250831281295670⟩) (.leaf ⟨shape1, 3772142911903637814⟩)))))))) (.branch 657 (.branch 627 (.branch 612 (.branch 604 (.branch 600 (.branch 598 (.leaf ⟨shape1, 3772192225644388662⟩) (.branch 599 (.leaf ⟨shape1, 4982573726975037750⟩) (.leaf ⟨shape1, 1180738686904753974⟩))) (.branch 602 (.branch 601 (.leaf ⟨shape1, 5031355950689669430⟩) (.leaf ⟨shape1, 1155089279652368694⟩)) (.branch 603 (.leaf ⟨shape1, 1104592009123500342⟩) (.leaf ⟨shape1, 5030754792743014710⟩)))) (.branch 608 (.branch 606 (.branch 605 (.leaf ⟨shape1, 4979468502362132790⟩) (.leaf ⟨shape1, 1387486153531223862⟩)) (.branch 607 (.leaf ⟨shape1, 9869474611018915638⟩) (.leaf ⟨shape1, 4990476425116823862⟩))) (.branch 610 (.branch 609 (.leaf ⟨shape1, 1360283754916647222⟩) (.leaf ⟨shape1, 1338191199060267318⟩)) (.branch 611 (.leaf ⟨shape1, 1309786484387778870⟩) (.leaf ⟨shape1, 1287693928531398966⟩))))) (.branch 619 (.branch 615 (.branch 613 (.leaf ⟨shape1, 3848426547884683062⟩) (.branch 614 (.leaf ⟨shape1, 7131550676189998902⟩) (.leaf ⟨shape1, 7541840999237054262⟩))) (.branch 617 (.branch 616 (.leaf ⟨shape1, 5035513177254011190⟩) (.leaf ⟨shape1, 7105901268937613622⟩)) (.branch 618 (.leaf ⟨shape1, 1103852303012237622⟩) (.leaf ⟨shape1, 3565594241294569782⟩)))) (.branch 623 (.branch 621 (.branch 620 (.leaf ⟨shape1, 1290900092207403318⟩) (.leaf ⟨shape1, 1341397362736271670⟩)) (.branch 622 (.leaf ⟨shape1, 3847730663979426102⟩) (.leaf ⟨shape1, 7130854792284741942⟩))) (.branch 625 (.branch 624 (.leaf ⟨shape1, 4984214350568665398⟩) (.leaf ⟨shape1, 1385983246436982582⟩)) (.branch 626 (.leaf ⟨shape1, 7086664201359646518⟩) (.leaf ⟨shape1, 3770789487086047542⟩)))))) (.branch 642 (.branch 634 (.branch 630 (.branch 628 (.leaf ⟨shape1, 5034711621097533750⟩) (.branch 629 (.leaf ⟨shape1, 1309059290125771062⟩) (.leaf ⟨shape1, 1361135383161246006⟩))) (.branch 632 (.branch 631 (.leaf ⟨shape1, 5035513947828986166⟩) (.leaf ⟨shape1, 746242349738922294⟩)) (.branch 633 (.leaf ⟨shape1, 1387486924058423094⟩) (.leaf ⟨shape1, 8319229841023312182⟩)))) (.branch 638 (.branch 636 (.branch 635 (.leaf ⟨shape1, 694943535233405238⟩) (.leaf ⟨shape1, 5035415320299708726⟩)) (.branch 637 (.leaf ⟨shape1, 4182583487754543414⟩) (.leaf ⟨shape1, 3823419772591837494⟩))) (.branch 640 (.branch 639 (.leaf ⟨shape1, 3771392993297113398⟩) (.leaf ⟨shape1, 3770740173345296694⟩)) (.branch 641 (.leaf ⟨shape1, 1309860834054644022⟩) (.leaf ⟨shape1, 4181781943825670454⟩))))) (.branch 649 (.branch 645 (.branch 643 (.leaf ⟨shape0, 12037496246962998⟩) (.branch 644 (.leaf ⟨shape0, 111016435997352246⟩) (.leaf ⟨shape0, 59717621491835190⟩))) (.branch 647 (.branch 646 (.leaf ⟨shape0, 78654097940160822⟩) (.leaf ⟨shape0, 117139142966053686⟩)) (.branch 648 (.leaf ⟨shape0, 65840328461283126⟩) (.leaf ⟨shape0, 64292816311427382⟩)))) (.branch 653 (.branch 651 (.branch 650 (.leaf ⟨shape0, 21655216747776822⟩) (.leaf ⟨shape0, 111017977051750710⟩)) (.branch 652 (.leaf ⟨shape0, 58917618569584950⟩) (.leaf ⟨shape0, 117428763349360950⟩))) (.branch 655 (.branch 654 (.leaf ⟨shape0, 65328404867195190⟩) (.leaf ⟨shape0, 77263100656099638⟩)) (.branch 656 (.leaf ⟨shape0, 65052079136468790⟩) (.leaf ⟨shape0, 20176575052450614⟩))))))) (.branch 687 (.branch 672 (.branch 664 (.branch 660 (.branch 658 (.leaf ⟨shape0, 65853623112370998⟩) (.branch 659 (.leaf ⟨shape0, 21255215287771446⟩) (.leaf ⟨shape0, 59719162546233654⟩))) (.branch 662 (.branch 661 (.leaf ⟨shape0, 78655638994559286⟩) (.leaf ⟨shape0, 20265111915733302⟩)) (.branch 663 (.leaf ⟨shape0, 110027775834615606⟩) (.leaf ⟨shape0, 21256780421144886⟩)))) (.branch 668 (.branch 666 (.branch 665 (.leaf ⟨shape0, 130063892441342262⟩) (.leaf ⟨shape0, 78755831609434422⟩)) (.branch 667 (.leaf ⟨shape0, 20467760569131318⟩) (.leaf ⟨shape0, 21078311643974454⟩))) (.branch 670 (.branch 669 (.leaf ⟨shape0, 65840315857444662⟩) (.leaf ⟨shape0, 20276767667325750⟩)) (.branch 671 (.leaf ⟨shape0, 65062890595486518⟩) (.leaf ⟨shape0, 20270505606127926⟩))))) (.branch 679 (.branch 675 (.branch 673 (.leaf ⟨shape0, 78679745106157878⟩) (.branch 674 (.leaf ⟨shape0, 78629624155394358⟩) (.leaf ⟨shape0, 65354052033192246⟩))) (.branch 677 (.branch 676 (.leaf ⟨shape0, 20154742876283190⟩) (.leaf ⟨shape0, 20265894482420022⟩)) (.branch 678 (.leaf ⟨shape0, 20978155147561782⟩) (.leaf ⟨shape0, 78679757145645366⟩)))) (.branch 683 (.branch 681 (.branch 680 (.leaf ⟨shape0, 156315240241967670⟩) (.leaf ⟨shape0, 77275660899197238⟩)) (.branch 682 (.leaf ⟨shape0, 20466231554220342⟩) (.leaf ⟨shape0, 20270517645615414⟩))) (.branch 685 (.branch 684 (.leaf ⟨shape0, 109927619338202934⟩) (.leaf ⟨shape0, 20170349109715254⟩)) (.branch 686 (.leaf ⟨shape0, 20276779706813238⟩) (.leaf ⟨shape0, 20467772608618806⟩)))))) (.branch 702 (.branch 694 (.branch 690 (.branch 688 (.leaf ⟨shape0, 154814044765450038⟩) (.branch 689 (.leaf ⟨shape0, 129164637512691510⟩) (.leaf ⟨shape0, 78667366983823158⟩))) (.branch 692 (.branch 691 (.leaf ⟨shape0, 156315374204780598⟩) (.leaf ⟨shape0, 130665966952022070⟩)) (.branch 693 (.leaf ⟨shape0, 117163395080325942⟩) (.leaf ⟨shape0, 79367152446505014⟩)))) (.branch 698 (.branch 696 (.branch 695 (.leaf ⟨shape0, 78778518589213494⟩) (.leaf ⟨shape0, 78966380459300406⟩)) (.branch 697 (.leaf ⟨shape0, 65864580574808886⟩) (.leaf ⟨shape0, 78177360607286838⟩))) (.branch 700 (.branch 699 (.leaf ⟨shape0, 39413629345401654⟩) (.leaf ⟨shape0, 65056774536589110⟩)) (.branch 701 (.leaf ⟨shape0, 40492269580722486⟩) (.leaf ⟨shape0, 78661104921878838⟩))))) (.branch 709 (.branch 705 (.branch 703 (.leaf ⟨shape0, 65056676692238646⟩) (.branch 704 (.leaf ⟨shape0, 77878249287459126⟩) (.leaf ⟨shape0, 78178754895159606⟩))) (.branch 707 (.branch 706 (.leaf ⟨shape0, 34480726255405878⟩) (.leaf ⟨shape0, 111428948013681462⟩)) (.branch 708 (.leaf ⟨shape0, 111028176025357110⟩) (.leaf ⟨shape0, 111021913964159286⟩)))) (.branch 713 (.branch 711 (.branch 710 (.leaf ⟨shape0, 58921555481993526⟩) (.leaf ⟨shape0, 40893053607414582⟩)) (.branch 712 (.leaf ⟨shape0, 66141688872595254⟩) (.leaf ⟨shape0, 40208923300340022⟩))) (.branch 715 (.branch 714 (.leaf ⟨shape0, 33292475470586166⟩) (.leaf ⟨shape0, 78778432785097014⟩)) (.branch 716 (.leaf ⟨shape0, 64762469264198454⟩) (.leaf ⟨shape0, 78761309576241462⟩))))))))) (.branch 836 (.branch 776 (.branch 746 (.branch 731 (.branch 724 (.branch 720 (.branch 718 (.leaf ⟨shape0, 65335447967375670⟩) (.branch 719 (.leaf ⟨shape0, 65958425323249974⟩) (.leaf ⟨shape0, 65352595255206198⟩))) (.branch 722 (.branch 721 (.leaf ⟨shape1, 727019324222873910⟩) (.leaf ⟨shape1, 694275000364310838⟩)) (.branch 723 (.leaf ⟨shape1, 675338523915985206⟩) (.leaf ⟨shape1, 1309810653470794038⟩)))) (.branch 727 (.branch 725 (.leaf ⟨shape1, 3810954270613053750⟩) (.branch 726 (.leaf ⟨shape1, 1387085285227372854⟩) (.leaf ⟨shape1, 7131750965868074550⟩))) (.branch 729 (.branch 728 (.leaf ⟨shape1, 1361836649962938678⟩) (.leaf ⟨shape1, 1288112607540420918⟩)) (.branch 730 (.leaf ⟨shape1, 5041825239754219830⟩) (.leaf ⟨shape1, 8317835665314554166⟩))))) (.branch 738 (.branch 734 (.branch 732 (.leaf ⟨shape1, 8324147824130662710⟩) (.branch 733 (.leaf ⟨shape1, 4990538949373337910⟩) (.leaf ⟨shape1, 7086669584256082230⟩))) (.branch 736 (.branch 735 (.leaf ⟨shape1, 3759372868314865974⟩) (.leaf ⟨shape1, 1387486827742523190⟩)) (.branch 737 (.leaf ⟨shape1, 3772293068391588150⟩) (.leaf ⟨shape1, 1310551130109255990⟩)))) (.branch 742 (.branch 740 (.branch 739 (.leaf ⟨shape1, 7106703487125561654⟩) (.leaf ⟨shape1, 7106604859644059958⟩)) (.branch 741 (.leaf ⟨shape1, 1290924261290418486⟩) (.leaf ⟨shape1, 8242290096593051958⟩))) (.branch 744 (.branch 743 (.leaf ⟨shape1, 5036114189997862710⟩) (.leaf ⟨shape1, 8336972478834680118⟩)) (.branch 745 (.leaf ⟨shape1, 7106903053670162742⟩) (.leaf ⟨shape1, 3772492634936189238⟩)))))) (.branch 761 (.branch 753 (.branch 749 (.branch 747 (.leaf ⟨shape1, 5035713418009911606⟩) (.branch 748 (.leaf ⟨shape1, 5003363604077355318⟩) (.leaf ⟨shape1, 8240811454897725750⟩))) (.branch 751 (.branch 750 (.leaf ⟨shape1, 8317358904667676982⟩) (.leaf ⟨shape1, 4984427898156228918⟩)) (.branch 752 (.leaf ⟨shape1, 5003364374604554550⟩) (.leaf ⟨shape1, 8337874961874428214⟩)))) (.branch 757 (.branch 755 (.branch 754 (.leaf ⟨shape1, 4990840225508237622⟩) (.leaf ⟨shape1, 7132944755582110518⟩)) (.branch 756 (.leaf ⟨shape1, 7516191591984668982⟩) (.leaf ⟨shape1, 7083659230804582710⟩))) (.branch 759 (.branch 758 (.leaf ⟨shape1, 3801336646428139830⟩) (.leaf ⟨shape1, 3750050356047257910⟩)) (.branch 760 (.leaf ⟨shape1, 5035363694977360182⟩) (.leaf ⟨shape1, 771204532251533622⟩))))) (.branch 768 (.branch 764 (.branch 762 (.leaf ⟨shape1, 8317686279353803062⟩) (.branch 763 (.leaf ⟨shape1, 10003533623778635574⟩) (.leaf ⟨shape1, 3772292394180288822⟩))) (.branch 766 (.branch 765 (.leaf ⟨shape1, 8316023677347307830⟩) (.leaf ⟨shape1, 5032899548994216246⟩)) (.branch 767 (.leaf ⟨shape1, 4259518414860611382⟩) (.leaf ⟨shape1, 4233869007608226102⟩)))) (.branch 772 (.branch 770 (.branch 769 (.leaf ⟨shape1, 4214637419242594614⟩) (.leaf ⟨shape1, 5035513947781210422⟩)) (.branch 771 (.leaf ⟨shape1, 7107295348330471734⟩) (.leaf ⟨shape1, 3824171219977380150⟩))) (.branch 774 (.branch 773 (.leaf ⟨shape1, 1360358104583512374⟩) (.leaf ⟨shape1, 8317737904676151606⟩)) (.branch 775 (.leaf ⟨shape1, 3823480827606868278⟩) (.leaf ⟨shape1, 4233869778135425334⟩))))))) (.branch 806 (.branch 791 (.branch 783 (.branch 779 (.branch 777 (.leaf ⟨shape0, 111016436045127990⟩) (.branch 778 (.leaf ⟨shape0, 59717621539610934⟩) (.leaf ⟨shape0, 58916077562962230⟩))) (.branch 781 (.branch 780 (.leaf ⟨shape0, 117139143013829430⟩) (.leaf ⟨shape0, 65840328508312374⟩)) (.branch 782 (.leaf ⟨shape0, 21655216795552566⟩) (.leaf ⟨shape0, 59719162594009398⟩)))) (.branch 787 (.branch 785 (.branch 784 (.leaf ⟨shape0, 117428763397136694⟩) (.leaf ⟨shape0, 66129948891619638⟩)) (.branch 786 (.leaf ⟨shape0, 58628768761999158⟩) (.leaf ⟨shape0, 20176575100226358⟩))) (.branch 789 (.branch 788 (.leaf ⟨shape0, 20978119076875062⟩) (.leaf ⟨shape0, 65052079183498038⟩)) (.branch 790 (.leaf ⟨shape0, 129963699874242870⟩) (.leaf ⟨shape0, 21255215335547190⟩))))) (.branch 798 (.branch 794 (.branch 792 (.leaf ⟨shape0, 20453671358898486⟩) (.branch 793 (.leaf ⟨shape0, 58917618617360694⟩) (.leaf ⟨shape0, 65328404914970934⟩))) (.branch 796 (.branch 795 (.leaf ⟨shape0, 154902509437717302⟩) (.leaf ⟨shape0, 117430328530510134⟩)) (.branch 797 (.leaf ⟨shape0, 66131514024993078⟩) (.leaf ⟨shape0, 78755831657210166⟩)))) (.branch 802 (.branch 800 (.branch 799 (.leaf ⟨shape0, 21679469674050102⟩) (.leaf ⟨shape0, 20252587838873910⟩)) (.branch 801 (.leaf ⟨shape0, 130063892489118006⟩) (.leaf ⟨shape0, 18451388780120886⟩))) (.branch 804 (.branch 803 (.leaf ⟨shape0, 66140760351383862⟩) (.leaf ⟨shape0, 111430331073694518⟩)) (.branch 805 (.leaf ⟨shape0, 117163249125428022⟩) (.leaf ⟨shape0, 111029559086489910⟩)))))) (.branch 821 (.branch 813 (.branch 809 (.branch 807 (.leaf ⟨shape0, 21256780468920630⟩) (.branch 808 (.leaf ⟨shape0, 20467760616907062⟩) (.leaf ⟨shape0, 156315228250255926⟩))) (.branch 811 (.branch 810 (.leaf ⟨shape0, 65864434619910966⟩) (.leaf ⟨shape0, 78765848510800182⟩)) (.branch 812 (.leaf ⟨shape0, 20276767715101494⟩) (.leaf ⟨shape0, 58941724728959286⟩)))) (.branch 817 (.branch 815 (.branch 814 (.leaf ⟨shape0, 65354052080967990⟩) (.leaf ⟨shape0, 65056628582064438⟩)) (.branch 816 (.leaf ⟨shape0, 65044104457429302⟩) (.leaf ⟨shape0, 65144272993329462⟩))) (.branch 819 (.branch 818 (.leaf ⟨shape0, 58718088191222070⟩) (.leaf ⟨shape0, 21054914382209334⟩)) (.branch 820 (.leaf ⟨shape0, 65831790983979318⟩) (.leaf ⟨shape0, 60131528607664950⟩))))) (.branch 828 (.branch 824 (.branch 822 (.leaf ⟨shape0, 129966047574303030⟩) (.branch 823 (.leaf ⟨shape0, 59719969239671094⟩) (.leaf ⟨shape0, 20467772656394550⟩))) (.branch 826 (.branch 825 (.leaf ⟨shape0, 156315240289743414⟩) (.leaf ⟨shape0, 116338405682842422⟩)) (.branch 827 (.leaf ⟨shape0, 21078323731237686⟩) (.leaf ⟨shape0, 77275660946972982⟩)))) (.branch 832 (.branch 830 (.branch 829 (.leaf ⟨shape0, 20276779754588982⟩) (.leaf ⟨shape0, 58628804880461622⟩)) (.branch 831 (.leaf ⟨shape0, 20176611218688822⟩) (.leaf ⟨shape0, 65853659278609206⟩))) (.branch 834 (.branch 833 (.leaf ⟨shape0, 20466231601996086⟩) (.leaf ⟨shape0, 65052310991407926⟩)) (.branch 835 (.leaf ⟨shape0, 65330948304478518⟩) (.leaf ⟨shape0, 154814044812479286⟩)))))))) (.branch 896 (.branch 866 (.branch 851 (.branch 843 (.branch 839 (.branch 837 (.leaf ⟨shape0, 129164637559720758⟩) (.branch 838 (.leaf ⟨shape0, 77865823054950198⟩) (.leaf ⟨shape0, 128763865572516150⟩))) (.branch 841 (.branch 840 (.leaf ⟨shape0, 77465051066999094⟩) (.leaf ⟨shape0, 156315374252556342⟩)) (.branch 842 (.leaf ⟨shape0, 130665966999797814⟩) (.leaf ⟨shape0, 79367152494280758⟩)))) (.branch 847 (.branch 845 (.branch 844 (.leaf ⟨shape0, 130265195011846710⟩) (.leaf ⟨shape0, 78966380506329654⟩)) (.branch 846 (.leaf ⟨shape0, 40215173369826102⟩) (.leaf ⟨shape0, 65352657028123446⟩))) (.branch 849 (.branch 848 (.leaf ⟨shape0, 39703249776484662⟩) (.leaf ⟨shape0, 65063036645935926⟩)) (.branch 850 (.leaf ⟨shape0, 33292463478874422⟩) (.leaf ⟨shape0, 65858318560267062⟩))))) (.branch 858 (.branch 854 (.branch 852 (.leaf ⟨shape0, 117440491385654070⟩) (.branch 853 (.leaf ⟨shape0, 66141676880137014⟩) (.leaf ⟨shape0, 78783043956580662⟩))) (.branch 856 (.branch 855 (.leaf ⟨shape0, 65352559184519478⟩) (.leaf ⟨shape0, 65056676740014390⟩)) (.branch 857 (.leaf ⟨shape0, 77878249335234870⟩) (.leaf ⟨shape0, 34480726303181622⟩)))) (.branch 862 (.branch 860 (.branch 859 (.leaf ⟨shape0, 60130133555940150⟩) (.leaf ⟨shape0, 34079954315977014⟩)) (.branch 861 (.leaf ⟨shape0, 59729361567615798⟩) (.leaf ⟨shape0, 78665838015941430⟩))) (.branch 864 (.branch 863 (.leaf ⟨shape0, 58927817591713590⟩) (.leaf ⟨shape0, 59723099506417974⟩)) (.branch 865 (.leaf ⟨shape0, 78659575954743606⟩) (.leaf ⟨shape0, 33290934463963446⟩)))))) (.branch 881 (.branch 873 (.branch 869 (.branch 867 (.leaf ⟨shape0, 40893053655190326⟩) (.branch 868 (.leaf ⟨shape0, 40492281667985718⟩) (.leaf ⟨shape0, 128862505093505334⟩))) (.branch 871 (.branch 870 (.leaf ⟨shape0, 117440503425141558⟩) (.leaf ⟨shape0, 77576410402070838⟩)) (.branch 872 (.leaf ⟨shape0, 78778530676476726⟩) (.leaf ⟨shape0, 65352669067610934⟩)))) (.branch 877 (.branch 875 (.branch 874 (.leaf ⟨shape0, 39703261815972150⟩) (.leaf ⟨shape0, 65858330599754550⟩)) (.branch 876 (.leaf ⟨shape0, 65056786623105846⟩) (.leaf ⟨shape0, 78661117009142070⟩))) (.branch 879 (.branch 878 (.leaf ⟨shape0, 58923096584167734⟩) (.leaf ⟨shape0, 65056688779501878⟩)) (.branch 880 (.leaf ⟨shape0, 58940243871998262⟩) (.leaf ⟨shape0, 58927719747363126⟩))))) (.branch 888 (.branch 884 (.branch 882 (.leaf ⟨shape0, 65352571224006966⟩) (.branch 883 (.leaf ⟨shape0, 116061283817491254⟩) (.leaf ⟨shape0, 66136991991800118⟩))) (.branch 886 (.branch 885 (.leaf ⟨shape0, 39704826949345590⟩) (.leaf ⟨shape0, 65354136357380406⟩)) (.branch 887 (.leaf ⟨shape0, 65156881394377014⟩) (.leaf ⟨shape0, 58941809005371702⟩)))) (.branch 892 (.branch 890 (.branch 889 (.leaf ⟨shape0, 65044188733841718⟩) (.leaf ⟨shape0, 78178791061397814⟩)) (.branch 891 (.leaf ⟨shape1, 675720509765132598⟩) (.leaf ⟨shape1, 3823429106016395574⟩))) (.branch 894 (.branch 893 (.leaf ⟨shape1, 3823478419757146422⟩) (.leaf ⟨shape1, 771901090415119158⟩)) (.branch 895 (.leaf ⟨shape1, 3772142815635513654⟩) (.leaf ⟨shape1, 3771341271658864950⟩))))))) (.branch 926 (.branch 911 (.branch 903 (.branch 899 (.branch 897 (.leaf ⟨shape1, 4984126622069104950⟩) (.branch 898 (.leaf ⟨shape1, 8324098510437687606⟩) (.leaf ⟨shape1, 1339398897969078582⟩))) (.branch 901 (.branch 900 (.leaf ⟨shape1, 5041775926061244726⟩) (.leaf ⟨shape1, 4233819597599351094⟩)) (.branch 902 (.leaf ⟨shape1, 4990489635680362806⟩) (.leaf ⟨shape1, 7445956204762702134⟩)))) (.branch 907 (.branch 905 (.branch 904 (.leaf ⟨shape1, 7041978040531755318⟩) (.leaf ⟨shape1, 3848426451568783158⟩)) (.branch 906 (.leaf ⟨shape1, 3823578588293046582⟩) (.leaf ⟨shape1, 1104665491995042102⟩))) (.branch 909 (.branch 908 (.leaf ⟨shape1, 5041825239801995574⟩) (.leaf ⟨shape1, 1103863948018393398⟩)) (.branch 910 (.leaf ⟨shape1, 4233868911340101942⟩) (.leaf ⟨shape1, 4181781076982571318⟩))))) (.branch 918 (.branch 914 (.branch 912 (.leaf ⟨shape1, 1360358008315388214⟩) (.branch 913 (.leaf ⟨shape1, 3810659158743523638⟩) (.leaf ⟨shape1, 8324148594705637686⟩))) (.branch 916 (.branch 915 (.leaf ⟨shape1, 8317836435889529142⟩) (.leaf ⟨shape1, 1387486827789552438⟩)) (.branch 917 (.leaf ⟨shape1, 1361837420537913654⟩) (.leaf ⟨shape1, 5035513851513086262⟩)))) (.branch 922 (.branch 920 (.branch 919 (.leaf ⟨shape1, 3771491524462715190⟩) (.leaf ⟨shape1, 1310538606032396598⟩)) (.branch 921 (.leaf ⟨shape1, 3823480731338744118⟩) (.leaf ⟨shape1, 4182583391486419254⟩))) (.branch 924 (.branch 923 (.leaf ⟨shape1, 1309860737786519862⟩) (.leaf ⟨shape1, 3772293068439363894⟩)) (.branch 925 (.leaf ⟨shape1, 3771691091007316278⟩) (.leaf ⟨shape1, 3823778925364846902⟩)))))) (.branch 941 (.branch 933 (.branch 929 (.branch 927 (.leaf ⟨shape1, 4957687326592409910⟩) (.branch 928 (.leaf ⟨shape1, 3772179519658398006⟩) (.leaf ⟨shape1, 5003364374652330294⟩))) (.branch 931 (.branch 930 (.leaf ⟨shape1, 4983626354227355958⟩) (.leaf ⟨shape1, 4984132015759499574⟩)) (.branch 932 (.leaf ⟨shape1, 5054750833569112374⟩) (.leaf ⟨shape1, 5002662999211581750⟩)))) (.branch 937 (.branch 935 (.branch 934 (.leaf ⟨shape1, 4984429439258403126⟩) (.leaf ⟨shape1, 771901186731019062⟩)) (.branch 936 (.leaf ⟨shape1, 1387486924105452342⟩) (.leaf ⟨shape1, 7105901268985389366⟩))) (.branch 939 (.branch 938 (.leaf ⟨shape1, 7105801100449489206⟩) (.leaf ⟨shape1, 5034562151048487222⟩)) (.branch 940 (.leaf ⟨shape1, 3750037831970398518⟩) (.leaf ⟨shape1, 770402988322660662⟩))))) (.branch 948 (.branch 944 (.branch 942 (.leaf ⟨shape1, 3822676972096397622⟩) (.branch 943 (.leaf ⟨shape1, 5031405288885629238⟩) (.leaf ⟨shape1, 7131450507701127990⟩))) (.branch 946 (.branch 945 (.leaf ⟨shape1, 1387486153578253110⟩) (.leaf ⟨shape1, 3822777140632297782⟩)) (.branch 947 (.leaf ⟨shape1, 5041023792141246774⟩) (.leaf ⟨shape1, 3772279870103429430⟩)))) (.branch 952 (.branch 950 (.branch 949 (.leaf ⟨shape1, 8263181264537243958⟩) (.leaf ⟨shape1, 4981600734536474934⟩)) (.branch 951 (.leaf ⟨shape1, 3849820627276794678⟩) (.leaf ⟨shape1, 3824171220025155894⟩))) (.branch 954 (.branch 953 (.leaf ⟨shape1, 3772280640630628662⟩) (.leaf ⟨shape1, 5034613776370835766⟩)) (.branch 955 (.leaf ⟨shape1, 3772182013149126966⟩) (.leaf ⟨shape1, 3771402239623504182⟩))))))))))

private def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, code => code % 1024 :: unpack n (code / 1024)

set_option maxHeartbeats 5000000 in
theorem dictionary_ok : poolValid dictionary = true := by decide +kernel

private noncomputable def verified (m k : Nat) (pieces : List (Nat × Nat)) : Bool :=
  let codes := pieces.flatMap fun (n,code) => unpack n code
  (if k = 0 then E19H3Case5PackedGeometry.streamPrefix (poolFits dictionary) 1 1 4 m codes
    else E19H3Case5PackedGeometry.streamSecond (poolFits dictionary) 1 1 3 m k codes) == some []

theorem verifyStream (m k : Nat) (pieces : List (Nat × Nat)) (h : verified m k pieces = true) :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.Certificate (115,m,k) := by
  intro p hp
  unfold verified at h
  change p ∈ OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.profiles 115 m k at hp
  by_cases hk : k = 0
  · simp only [hk,if_pos rfl] at h
    simp only [OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.profiles,hk,if_pos rfl,
      show (115 / 100 : Nat) = 1 from rfl,
      show (115 / 10 % 10 : Nat) = 1 from rfl,
      show (115 % 10 - 1 : Nat) = 4 from rfl] at hp
    exact schedule_of_pool _ _ _ dictionary_ok
      (E19H3Case5PackedGeometry.stream_prefix _ _ _ _ _ _ (beq_iff_eq.mp h)) p hp
  · simp only [hk,if_false] at h
    simp only [OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.profiles,hk,if_false,
      show (115 / 100 : Nat) = 1 from rfl,
      show (115 / 10 % 10 : Nat) = 1 from rfl,
      show (115 % 10 - 2 : Nat) = 3 from rfl] at hp
    exact schedule_of_pool _ _ _ dictionary_ok
      (E19H3Case5PackedGeometry.stream_second _ _ _ _ _ _ _ (beq_iff_eq.mp h)) p hp


theorem verify (m k : Nat) (codes : List (Nat × Nat))
    (h : zipAll (poolFits dictionary) (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.profiles 115 m k)
        (codes.flatMap fun (n,code) => unpack n code) = true) :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.Certificate (115,m,k) := by
  intro p hp
  exact schedule_of_pool _ _ _ dictionary_ok h p hp

end E19Case5Ordered.W115

namespace E19Case5Ordered.W125
open E19H3Case5Schedules E19H3Case5ManyWitness E19H3SmallCases E19H3SmallTables E19H3Case5ProfileOrder

private def shape0 : List Vertex := [(9, 0, 3), (7, 0, 2), (7, 0, 2), (8, 0, 2), (8, 0, 2), (8, 0, 2), (8, 0, 2), (8, 0, 2)]

private noncomputable def dictionary : Lean.RArray ScheduleTemplate := .branch 247 (.branch 123 (.branch 61 (.branch 30 (.branch 15 (.branch 7 (.branch 3 (.branch 1 (.leaf ⟨shape0, 770700344695990710⟩) (.branch 2 (.leaf ⟨shape0, 3547248677180088630⟩) (.leaf ⟨shape0, 3749237759295562038⟩))) (.branch 5 (.branch 4 (.leaf ⟨shape0, 3595341318456785334⟩) (.leaf ⟨shape0, 722607706189633974⟩)) (.branch 6 (.leaf ⟨shape0, 6827166632304359862⟩) (.leaf ⟨shape0, 674515067546575158⟩)))) (.branch 11 (.branch 9 (.branch 8 (.leaf ⟨shape0, 3595040739465822006⟩) (.leaf ⟨shape0, 8263232856742043958⟩)) (.branch 10 (.leaf ⟨shape0, 671809856669802294⟩) (.leaf ⟨shape0, 3598196818873876278⟩))) (.branch 13 (.branch 12 (.leaf ⟨shape0, 726264750582627126⟩) (.leaf ⟨shape0, 6830022132721450806⟩)) (.branch 14 (.leaf ⟨shape0, 3800987444918222646⟩) (.leaf ⟨shape0, 7083310029294665526⟩))))) (.branch 22 (.branch 18 (.branch 16 (.leaf ⟨shape0, 694202991517145526⟩) (.branch 17 (.leaf ⟨shape0, 723108671174572854⟩) (.leaf ⟨shape0, 770349669298772406⟩))) (.branch 20 (.branch 19 (.leaf ⟨shape0, 5031357449121479094⟩) (.leaf ⟨shape0, 744700262046013878⟩)) (.branch 21 (.leaf ⟨shape0, 674965936077856566⟩) (.leaf ⟨shape0, 6880619596288457526⟩)))) (.branch 26 (.branch 24 (.branch 23 (.leaf ⟨shape0, 8313780226536060342⟩) (.leaf ⟨shape0, 4982563459540656438⟩)) (.branch 25 (.leaf ⟨shape0, 4980860178592610742⟩) (.leaf ⟨shape0, 3499657006286430006⟩))) (.branch 28 (.branch 27 (.leaf ⟨shape0, 4935973715942087094⟩) (.leaf ⟨shape0, 1182291605503740726⟩)) (.branch 29 (.leaf ⟨shape0, 1338642783226657590⟩) (.leaf ⟨shape0, 1287694644119478582⟩)))))) (.branch 45 (.branch 37 (.branch 33 (.branch 31 (.leaf ⟨shape0, 8314630295719190838⟩) (.branch 32 (.leaf ⟨shape0, 3594438016009559862⟩) (.leaf ⟨shape0, 4980107163303354678⟩))) (.branch 35 (.branch 34 (.leaf ⟨shape0, 3809802863190568758⟩) (.leaf ⟨shape0, 8324098533943353654⟩)) (.branch 36 (.leaf ⟨shape0, 5030754725576290614⟩) (.leaf ⟨shape0, 9907949432183025462⟩)))) (.branch 41 (.branch 39 (.branch 38 (.leaf ⟨shape0, 5034562054159278390⟩) (.leaf ⟨shape0, 4182520806599500086⟩)) (.branch 40 (.leaf ⟨shape0, 1309787199975858486⟩) (.leaf ⟨shape0, 1287343968721887030⟩))) (.branch 43 (.branch 42 (.leaf ⟨shape0, 3770727594329317686⟩) (.leaf ⟨shape0, 1286893100190605622⟩)) (.branch 44 (.leaf ⟨shape0, 1387486080768019254⟩) (.leaf ⟨shape0, 9869474543852191542⟩))))) (.branch 53 (.branch 49 (.branch 47 (.branch 46 (.leaf ⟨shape0, 3803740401768735030⟩) (.leaf ⟨shape0, 4214631885138168630⟩)) (.branch 48 (.leaf ⟨shape0, 8317735496253120822⟩) (.leaf ⟨shape0, 4258716798121504566⟩))) (.branch 51 (.branch 50 (.leaf ⟨shape0, 7092976305236635446⟩) (.leaf ⟨shape0, 1338692096967408438⟩)) (.branch 52 (.leaf ⟨shape0, 8313928167670133046⟩) (.leaf ⟨shape0, 4979505224859300150⟩)))) (.branch 57 (.branch 55 (.branch 54 (.leaf ⟨shape0, 3804341562091113270⟩) (.leaf ⟨shape0, 5030804039317041462⟩)) (.branch 56 (.leaf ⟨shape0, 4945639991795130678⟩) (.leaf ⟨shape0, 692848037783834934⟩))) (.branch 59 (.branch 58 (.leaf ⟨shape0, 1287393282462637878⟩) (.leaf ⟨shape0, 1361085231726571830⟩)) (.branch 60 (.leaf ⟨shape0, 8317084247078187318⟩) (.leaf ⟨shape0, 4944788351370703158⟩))))))) (.branch 92 (.branch 76 (.branch 68 (.branch 64 (.branch 62 (.leaf ⟨shape0, 5040973628567894454⟩) (.branch 63 (.leaf ⟨shape0, 1341848176375462710⟩) (.leaf ⟨shape0, 1290549361870692150⟩))) (.branch 66 (.branch 65 (.leaf ⟨shape0, 1308984873292181814⟩) (.leaf ⟨shape0, 5033960118725095734⟩)) (.branch 67 (.leaf ⟨shape0, 3770726811574513974⟩) (.leaf ⟨shape0, 1290098493339410742⟩)))) (.branch 72 (.branch 70 (.branch 69 (.leaf ⟨shape0, 3544532510369701686⟩) (.leaf ⟨shape0, 7105150537140150582⟩)) (.branch 71 (.leaf ⟨shape0, 4115541793736106294⟩) (.leaf ⟨shape0, 671297933075714358⟩))) (.branch 74 (.branch 73 (.leaf ⟨shape0, 5035353427590754614⟩) (.leaf ⟨shape0, 4984054613085237558⟩)) (.branch 75 (.leaf ⟨shape0, 5041023719331012918⟩) (.leaf ⟨shape0, 3800976486397999926⟩))))) (.branch 84 (.branch 80 (.branch 78 (.branch 77 (.leaf ⟨shape0, 5032148034441949494⟩) (.leaf ⟨shape0, 3772120903147200822⟩)) (.branch 79 (.leaf ⟨shape0, 672099477052363062⟩) (.leaf ⟨shape0, 694192032908742966⟩))) (.branch 82 (.branch 81 (.leaf ⟨shape0, 3804181879546805046⟩) (.leaf ⟨shape0, 3772120120392397110⟩)) (.branch 83 (.leaf ⟨shape0, 694241346649493814⟩) (.leaf ⟨shape0, 693439802672845110⟩)))) (.branch 88 (.branch 86 (.branch 85 (.leaf ⟨shape0, 674503326224519478⟩) (.leaf ⟨shape0, 4990515495878402358⟩)) (.branch 87 (.leaf ⟨shape0, 3565570691483734326⟩) (.leaf ⟨shape0, 1308973914724929846⟩))) (.branch 90 (.branch 89 (.leaf ⟨shape0, 1143066028463192886⟩) (.leaf ⟨shape0, 9914361759535034166⟩)) (.branch 91 (.leaf ⟨shape0, 1091767213958422326⟩) (.leaf ⟨shape0, 4221044212443148086⟩)))))) (.branch 107 (.branch 99 (.branch 95 (.branch 93 (.leaf ⟨shape0, 3810753889443121974⟩) (.branch 94 (.leaf ⟨shape0, 7504869686089747254⟩) (.leaf ⟨shape0, 1349011951113014070⟩))) (.branch 97 (.branch 96 (.leaf ⟨shape0, 4990526427733041462⟩) (.leaf ⟨shape0, 5035513080412578102⟩)) (.branch 98 (.leaf ⟨shape0, 1297713136655272758⟩) (.leaf ⟨shape0, 1297312364620292406⟩)))) (.branch 103 (.branch 101 (.branch 100 (.leaf ⟨shape0, 1309936682252509494⟩) (.leaf ⟨shape0, 8324098509816602934⟩)) (.branch 102 (.leaf ⟨shape0, 4990477113992290614⟩) (.leaf ⟨shape0, 7541791588654123830⟩))) (.branch 105 (.branch 104 (.leaf ⟨shape0, 4160068163476184886⟩) (.leaf ⟨shape0, 5040373228831908150⟩)) (.branch 106 (.leaf ⟨shape0, 4232416900370014518⟩) (.leaf ⟨shape0, 1091316345427140918⟩))))) (.branch 115 (.branch 111 (.branch 109 (.branch 108 (.leaf ⟨shape0, 8318637208717893942⟩) (.leaf ⟨shape0, 1386083360033763126⟩)) (.branch 110 (.leaf ⟨shape0, 1361235496758026550⟩) (.leaf ⟨shape0, 4990478676115792182⟩))) (.branch 113 (.branch 112 (.leaf ⟨shape0, 7515590342463856950⟩) (.leaf ⟨shape0, 4989123728114917686⟩)) (.branch 114 (.leaf ⟨shape0, 693539971208745270⟩) (.leaf ⟨shape0, 4233810209235673398⟩)))) (.branch 119 (.branch 117 (.branch 116 (.leaf ⟨shape0, 5041766537697567030⟩) (.leaf ⟨shape0, 4181709850801283382⟩)) (.branch 118 (.leaf ⟨shape0, 5035503692622209334⟩) (.leaf ⟨shape0, 694341515185393974⟩))) (.branch 121 (.branch 120 (.leaf ⟨shape0, 4984204878116692278⟩) (.leaf ⟨shape0, 4989814120485429558⟩)) (.branch 122 (.leaf ⟨shape0, 4213234625792909622⟩) (.leaf ⟨shape0, 3715175237301514806⟩)))))))) (.branch 185 (.branch 154 (.branch 138 (.branch 130 (.branch 126 (.branch 124 (.leaf ⟨shape0, 8317134306973229622⟩) (.branch 125 (.leaf ⟨shape0, 6998299365606830646⟩) (.leaf ⟨shape0, 1296222753638637366⟩))) (.branch 128 (.branch 127 (.leaf ⟨shape0, 3809256461514187062⟩) (.leaf ⟨shape0, 1341202364415746358⟩)) (.branch 129 (.leaf ⟨shape0, 3759360346674569526⟩) (.leaf ⟨shape0, 10004275568708291382⟩)))) (.branch 134 (.branch 132 (.branch 131 (.leaf ⟨shape0, 8323547441452949814⟩) (.leaf ⟨shape0, 1387488392349616950⟩)) (.branch 133 (.leaf ⟨shape0, 5041926202370761014⟩) (.leaf ⟨shape0, 8317827047525851446⟩))) (.branch 136 (.branch 135 (.leaf ⟨shape0, 5035504463149408566⟩) (.leaf ⟨shape0, 1361838985097978166⟩)) (.branch 137 (.leaf ⟨shape0, 4945654827501363510⟩) (.leaf ⟨shape0, 4989137022718976310⟩))))) (.branch 146 (.branch 142 (.branch 140 (.branch 139 (.leaf ⟨shape0, 3770791743776301366⟩) (.leaf ⟨shape0, 1309838825345982774⟩)) (.branch 141 (.leaf ⟨shape0, 4214732824201268022⟩) (.leaf ⟨shape0, 1348261274254670646⟩))) (.branch 144 (.branch 143 (.leaf ⟨shape0, 4945740930858230070⟩) (.leaf ⟨shape0, 3772271155951051062⟩)) (.branch 145 (.leaf ⟨shape0, 1309937452827484470⟩) (.leaf ⟨shape0, 682118740067580726⟩)))) (.branch 150 (.branch 148 (.branch 147 (.leaf ⟨shape0, 8324148594132328758⟩) (.leaf ⟨shape0, 5041827574889259318⟩)) (.branch 149 (.leaf ⟨shape0, 1361137639803724086⟩) (.leaf ⟨shape0, 1361236267285225782⟩))) (.branch 152 (.branch 151 (.leaf ⟨shape0, 681717968080376118⟩) (.leaf ⟨shape0, 680916424103727414⟩)) (.branch 153 (.leaf ⟨shape0, 1309135126096032054⟩) (.leaf ⟨shape0, 1348310587995421494⟩)))))) (.branch 169 (.branch 161 (.branch 157 (.branch 155 (.leaf ⟨shape0, 1290699614674542390⟩) (.branch 156 (.leaf ⟨shape0, 4984204865889087798⟩) (.leaf ⟨shape0, 4989123715887313206⟩))) (.branch 159 (.branch 158 (.leaf ⟨shape0, 3823569970456568118⟩) (.leaf ⟨shape0, 4214573141656959798⟩)) (.branch 160 (.leaf ⟨shape0, 694342285712593206⟩) (.leaf ⟨shape0, 3753033317845884726⟩)))) (.branch 165 (.branch 163 (.branch 162 (.leaf ⟨shape0, 1297024297614539574⟩) (.leaf ⟨shape0, 9904743188264486454⟩)) (.branch 164 (.leaf ⟨shape0, 8263181124087940662⟩) (.leaf ⟨shape0, 4989675520588648758⟩))) (.branch 167 (.branch 166 (.leaf ⟨shape0, 2569814257975524150⟩) (.leaf ⟨shape0, 8237531716859070006⟩)) (.branch 168 (.leaf ⟨shape0, 4964026116181532982⟩) (.leaf ⟨shape0, 4134428100394540854⟩))))) (.branch 177 (.branch 173 (.branch 171 (.branch 170 (.leaf ⟨shape0, 2518515443470753590⟩) (.leaf ⟨shape0, 8314079166628274742⟩)) (.branch 172 (.leaf ⟨shape0, 5030955038275929654⟩) (.leaf ⟨shape0, 4989274751445967158⟩))) (.branch 175 (.branch 174 (.leaf ⟨shape0, 2540157130795852086⟩) (.leaf ⟨shape0, 2618657555516885814⟩)) (.branch 176 (.leaf ⟨shape0, 5034561203389171254⟩) (.leaf ⟨shape0, 8317835621169393462⟩)))) (.branch 181 (.branch 179 (.branch 178 (.leaf ⟨shape0, 4958564815035048246⟩) (.leaf ⟨shape0, 4213780171301084982⟩)) (.branch 180 (.leaf ⟨shape0, 2593008148265247030⟩) (.leaf ⟨shape0, 4965578319145410870⟩))) (.branch 183 (.branch 182 (.leaf ⟨shape0, 2540156348041048374⟩) (.leaf ⟨shape0, 4964876973851156790⟩)) (.branch 184 (.leaf ⟨shape0, 4232315875713683766⟩) (.leaf ⟨shape0, 744447357897052470⟩))))))) (.branch 216 (.branch 200 (.branch 192 (.branch 188 (.branch 186 (.leaf ⟨shape0, 5034310720876126518⟩) (.branch 187 (.leaf ⟨shape0, 693148543391535414⟩) (.leaf ⟨shape0, 3822376228183286070⟩))) (.branch 190 (.branch 189 (.leaf ⟨shape0, 5034160431424734774⟩) (.leaf ⟨shape0, 4181017061255942454⟩)) (.branch 191 (.leaf ⟨shape0, 2539454997103284534⟩) (.leaf ⟨shape0, 7493347448280939318⟩)))) (.branch 196 (.branch 194 (.branch 193 (.leaf ⟨shape0, 5002638775189446966⟩) (.leaf ⟨shape0, 4211370060089752374⟩)) (.branch 195 (.leaf ⟨shape0, 5032151092177838646⟩) (.leaf ⟨shape0, 4160071245584981814⟩))) (.branch 198 (.branch 197 (.leaf ⟨shape0, 694196656071938358⟩) (.leaf ⟨shape0, 693395112095289654⟩)) (.branch 199 (.leaf ⟨shape0, 5035356485326643766⟩) (.leaf ⟨shape0, 4214575453238557494⟩))))) (.branch 208 (.branch 204 (.branch 202 (.branch 201 (.leaf ⟨shape0, 4163276638733786934⟩) (.leaf ⟨shape0, 4181762246650831158⟩)) (.branch 203 (.leaf ⟨shape0, 693543053317542198⟩) (.leaf ⟨shape0, 4957763258878570806⟩))) (.branch 206 (.branch 205 (.leaf ⟨shape0, 2169091571161332534⟩) (.leaf ⟨shape0, 4958464609899382326⟩)) (.branch 207 (.leaf ⟨shape0, 2521770920887508790⟩) (.leaf ⟨shape0, 4137683577811296054⟩)))) (.branch 212 (.branch 210 (.branch 209 (.leaf ⟨shape0, 2573069735392279350⟩) (.leaf ⟨shape0, 4983011894143004982⟩)) (.branch 211 (.leaf ⟨shape0, 2540206432308998454⟩) (.leaf ⟨shape0, 5054750857074778422⟩))) (.branch 214 (.branch 213 (.leaf ⟨shape0, 3809451319373651766⟩) (.leaf ⟨shape0, 2130706694671339830⟩)) (.branch 215 (.leaf ⟨shape0, 3771066442882912566⟩) (.leaf ⟨shape0, 2540195473741746486⟩)))))) (.branch 231 (.branch 223 (.branch 219 (.branch 217 (.leaf ⟨shape0, 4211420144357702454⟩) (.branch 218 (.leaf ⟨shape0, 5032201176445788726⟩) (.leaf ⟨shape0, 5035507545258205494⟩))) (.branch 221 (.branch 220 (.leaf ⟨shape0, 4990520889568796982⟩) (.leaf ⟨shape0, 694246740339888438⟩)) (.branch 222 (.leaf ⟨shape0, 3810598059534809910⟩) (.leaf ⟨shape0, 4214576223765756726⟩)))) (.branch 227 (.branch 225 (.branch 224 (.leaf ⟨shape0, 4984208730752688438⟩) (.leaf ⟨shape0, 694345367821390134⟩)) (.branch 226 (.leaf ⟨shape0, 4989719345639924022⟩) (.leaf ⟨shape0, 693445196363239734⟩))) (.branch 229 (.branch 228 (.leaf ⟨shape0, 693543823844741430⟩) (.leaf ⟨shape0, 3753036399954681654⟩)) (.branch 230 (.leaf ⟨shape0, 4984110103271186742⟩) (.leaf ⟨shape0, 4983308559342313782⟩))))) (.branch 239 (.branch 235 (.branch 233 (.branch 232 (.leaf ⟨shape0, 4964977912914256182⟩) (.leaf ⟨shape0, 5054741445205434678⟩)) (.branch 234 (.leaf ⟨shape0, 4990522430623195446⟩) (.leaf ⟨shape0, 4964818230417723702⟩))) (.branch 237 (.branch 236 (.leaf ⟨shape0, 4232607807749132598⟩) (.leaf ⟨shape0, 5035509086312603958⟩)) (.branch 238 (.leaf ⟨shape0, 4181308993243615542⟩) (.leaf ⟨shape0, 2540949245032042806⟩)))) (.branch 243 (.branch 241 (.branch 240 (.leaf ⟨shape0, 4989819514175824182⟩) (.leaf ⟨shape0, 2540147701055394102⟩)) (.branch 242 (.leaf ⟨shape0, 3771067983937311030⟩) (.leaf ⟨shape0, 4984210271807086902⟩))) (.branch 245 (.branch 244 (.leaf ⟨shape0, 2130708235725738294⟩) (.leaf ⟨shape0, 2540197014796144950⟩)) (.branch 246 (.leaf ⟨shape0, 4980057066807800118⟩) (.leaf ⟨shape0, 693399881989738806⟩))))))))) (.branch 370 (.branch 308 (.branch 277 (.branch 262 (.branch 254 (.branch 250 (.branch 248 (.leaf ⟨shape0, 7032009649327316790⟩) (.branch 249 (.leaf ⟨shape0, 8317686182464594230⟩) (.leaf ⟨shape0, 4990477138071265590⟩))) (.branch 252 (.branch 251 (.leaf ⟨shape0, 6997091607030407478⟩) (.leaf ⟨shape0, 3770626618583404854⟩)) (.branch 253 (.leaf ⟨shape0, 5031355859150784054⟩) (.leaf ⟨shape0, 1181089270763460150⟩)))) (.branch 258 (.branch 256 (.branch 255 (.leaf ⟨shape0, 9904743237174904374⟩) (.leaf ⟨shape0, 8362572620695180854⟩)) (.branch 257 (.leaf ⟨shape0, 1180893575631282486⟩) (.leaf ⟨shape0, 8323497357184999734⟩))) (.branch 260 (.branch 259 (.leaf ⟨shape0, 4989675570063417654⟩) (.leaf ⟨shape0, 1386283746027738678⟩)) (.branch 261 (.leaf ⟨shape0, 4213780220211502902⟩) (.leaf ⟨shape0, 3809802055980556086⟩))))) (.branch 269 (.branch 265 (.branch 263 (.leaf ⟨shape0, 7093276854416187702⟩) (.branch 264 (.leaf ⟨shape0, 4984063981770720822⟩) (.leaf ⟨shape0, 5034561252299589174⟩))) (.branch 267 (.branch 266 (.leaf ⟨shape0, 1360283663377761846⟩) (.leaf ⟨shape0, 1309786392848893494⟩)) (.branch 268 (.leaf ⟨shape0, 7093878017748437814⟩) (.leaf ⟨shape0, 4989073631619363126⟩)))) (.branch 273 (.branch 271 (.branch 270 (.leaf ⟨shape0, 4233868910766793014⟩) (.leaf ⟨shape0, 693549364266389814⟩)) (.branch 272 (.leaf ⟨shape0, 4990467723192049974⟩) (.leaf ⟨shape0, 4989666179263177014⟩))) (.branch 275 (.branch 274 (.leaf ⟨shape0, 4211416291721706294⟩) (.leaf ⟨shape0, 4990517036980576566⟩)) (.branch 276 (.leaf ⟨shape0, 4169684342922600246⟩) (.leaf ⟨shape0, 1296510808463814966⟩)))))) (.branch 292 (.branch 284 (.branch 280 (.branch 278 (.leaf ⟨shape0, 1341397271197386294⟩) (.branch 279 (.leaf ⟨shape0, 5034010178620884534⟩) (.leaf ⟨shape0, 1347514523231854902⟩))) (.branch 282 (.branch 281 (.leaf ⟨shape0, 1361135291621614134⟩) (.leaf ⟨shape0, 3714568600060223286⟩)) (.branch 283 (.leaf ⟨shape0, 4124864402367390006⟩) (.leaf ⟨shape0, 4233871246427365686⟩)))) (.branch 288 (.branch 286 (.branch 285 (.leaf ⟨shape0, 4990528760383742262⟩) (.leaf ⟨shape0, 693540741735944502⟩)) (.branch 287 (.leaf ⟨shape0, 4169746168512606006⟩) (.leaf ⟨shape0, 4163347906338884406⟩))) (.branch 290 (.branch 289 (.leaf ⟨shape0, 1309047457264830006⟩) (.leaf ⟨shape0, 4169734427190550326⟩)) (.branch 291 (.leaf ⟨shape0, 9904793355784843062⟩) (.leaf ⟨shape0, 8263231291608670518⟩))))) (.branch 300 (.branch 296 (.branch 294 (.branch 293 (.leaf ⟨shape0, 7054452878323884342⟩) (.leaf ⟨shape0, 7092926991495884598⟩)) (.branch 295 (.leaf ⟨shape0, 9859856798896168758⟩) (.leaf ⟨shape0, 5034562057169150262⟩))) (.branch 298 (.branch 297 (.leaf ⟨shape0, 5040974408600133942⟩) (.leaf ⟨shape0, 1361086014481375542⟩)) (.branch 299 (.leaf ⟨shape0, 1338191914648346934⟩) (.leaf ⟨shape0, 1385933877757112118⟩)))) (.branch 304 (.branch 302 (.branch 301 (.leaf ⟨shape0, 4984064786640281910⟩) (.leaf ⟨shape0, 1385933095002308406⟩)) (.branch 303 (.leaf ⟨shape0, 7035565715616309558⟩) (.leaf ⟨shape0, 7086664146420526902⟩))) (.branch 306 (.branch 305 (.leaf ⟨shape0, 1385983191497862966⟩) (.leaf ⟨shape0, 1361135328222126390⟩)) (.branch 307 (.leaf ⟨shape0, 4984114100381032758⟩) (.leaf ⟨shape0, 1309836513716609334⟩))))))) (.branch 339 (.branch 323 (.branch 315 (.branch 311 (.branch 309 (.leaf ⟨shape0, 7496954469467582262⟩) (.branch 310 (.leaf ⟨shape0, 5041023722340884790⟩) (.leaf ⟨shape0, 4214631885091139382⟩))) (.branch 313 (.branch 312 (.leaf ⟨shape0, 9927186466171098678⟩) (.leaf ⟨shape0, 9914361762544906038⟩)) (.branch 314 (.leaf ⟨shape0, 1142615159884882230⟩) (.leaf ⟨shape0, 5040974384521158966⟩)))) (.branch 319 (.branch 317 (.branch 316 (.leaf ⟨shape0, 4233018056059265334⟩) (.leaf ⟨shape0, 1092117889356013878⟩)) (.branch 318 (.leaf ⟨shape0, 4258066307622399798⟩) (.leaf ⟨shape0, 4214130893351690550⟩))) (.branch 321 (.branch 320 (.leaf ⟨shape0, 7497255018647134518⟩) (.leaf ⟨shape0, 3810152729120743734⟩)) (.branch 322 (.leaf ⟨shape0, 7131750965294765622⟩) (.leaf ⟨shape0, 5034711539445801270⟩))))) (.branch 331 (.branch 327 (.branch 325 (.branch 324 (.leaf ⟨shape0, 5040422542572658998⟩) (.leaf ⟨shape0, 5041123890876784950⟩)) (.branch 326 (.leaf ⟨shape0, 4945740160331030838⟩) (.leaf ⟨shape0, 7541840902347845430⟩))) (.branch 329 (.branch 328 (.leaf ⟨shape0, 8324147823557353782⟩) (.leaf ⟨shape0, 5040272253085995318⟩)) (.branch 330 (.leaf ⟨shape0, 4232315924624101686⟩) (.leaf ⟨shape0, 1297713136608243510⟩)))) (.branch 335 (.branch 333 (.branch 332 (.leaf ⟨shape0, 4214732053627039542⟩) (.leaf ⟨shape0, 4990517036932800822⟩)) (.branch 334 (.leaf ⟨shape0, 3715175237254485558⟩) (.leaf ⟨shape0, 7092380589867278646⟩))) (.branch 337 (.branch 336 (.leaf ⟨shape0, 7496358754098225462⟩) (.leaf ⟨shape0, 7130854700745110070⟩)) (.branch 338 (.leaf ⟨shape0, 7407186986696057142⟩) (.leaf ⟨shape0, 4213835781434384694⟩)))))) (.branch 354 (.branch 346 (.branch 342 (.branch 340 (.leaf ⟨shape0, 1297017252702986550⟩) (.branch 341 (.leaf ⟨shape0, 4213234625745133878⟩) (.leaf ⟨shape0, 4124864402319614262⟩))) (.branch 344 (.branch 343 (.leaf ⟨shape0, 7131541962084649782⟩) (.leaf ⟨shape0, 1386084130560962358⟩)) (.branch 345 (.leaf ⟨shape0, 1309937452779708726⟩) (.leaf ⟨shape0, 7496956781049179958⟩)))) (.branch 350 (.branch 348 (.branch 347 (.leaf ⟨shape0, 8324139206341959990⟩) (.leaf ⟨shape0, 5041024468789109046⟩)) (.branch 349 (.leaf ⟨shape0, 4214634196672737078⟩) (.leaf ⟨shape0, 1309838825298207030⟩))) (.branch 352 (.branch 351 (.leaf ⟨shape0, 8227964887753171254⟩) (.leaf ⟨shape0, 7105202162462499126⟩)) (.branch 353 (.leaf ⟨shape0, 3822078034109407542⟩) (.leaf ⟨shape0, 7503367567346790198⟩))))) (.branch 362 (.branch 358 (.branch 356 (.branch 355 (.leaf ⟨shape0, 5040423313099858230⟩) (.leaf ⟨shape0, 4214732824154238774⟩)) (.branch 357 (.leaf ⟨shape0, 4990527198260240694⟩) (.leaf ⟨shape0, 4182561478998106422⟩))) (.branch 360 (.branch 359 (.leaf ⟨shape0, 4163347906291855158⟩) (.leaf ⟨shape0, 2617154666246729526⟩)) (.branch 361 (.leaf ⟨shape0, 8247199558227599670⟩) (.leaf ⟨shape0, 7105500356488601910⟩)))) (.branch 366 (.branch 364 (.branch 363 (.leaf ⟨shape0, 5054739133623836982⟩) (.leaf ⟨shape0, 4990816001486102838⟩)) (.branch 365 (.leaf ⟨shape0, 2181117078992986422⟩) (.leaf ⟨shape0, 4958466958080745782⟩))) (.branch 368 (.branch 367 (.leaf ⟨shape0, 8317336992227139894⟩) (.leaf ⟨shape0, 2591506029521543478⟩)) (.branch 369 (.leaf ⟨shape0, 4964877744378356022⟩) (.leaf ⟨shape0, 8323747778524750134⟩)))))))) (.branch 432 (.branch 401 (.branch 385 (.branch 377 (.branch 373 (.branch 371 (.leaf ⟨shape0, 4958565585562247478⟩) (.branch 372 (.leaf ⟨shape0, 5035408917776703798⟩) (.leaf ⟨shape0, 8323847947060650294⟩))) (.branch 375 (.branch 374 (.leaf ⟨shape0, 4990818313067700534⟩) (.leaf ⟨shape0, 1360284470552502582⟩)) (.branch 376 (.leaf ⟨shape0, 1338191914696122678⟩) (.leaf ⟨shape0, 3822026408834834742⟩)))) (.branch 381 (.branch 379 (.branch 378 (.leaf ⟨shape0, 5033960901527675190⟩) (.leaf ⟨shape0, 1309787200023634230⟩)) (.branch 380 (.leaf ⟨shape0, 4232316731881890102⟩) (.leaf ⟨shape0, 5040273060343783734⟩))) (.branch 383 (.branch 382 (.leaf ⟨shape0, 4979355718127440182⟩) (.leaf ⟨shape0, 3803389728628547382⟩)) (.branch 384 (.leaf ⟨shape0, 6997091607078183222⟩) (.leaf ⟨shape0, 1360333784293253430⟩))))) (.branch 393 (.branch 389 (.branch 387 (.branch 386 (.leaf ⟨shape0, 1309836513764385078⟩) (.leaf ⟨shape0, 3822075722575585590⟩)) (.branch 388 (.leaf ⟨shape0, 3772120903194976566⟩) (.leaf ⟨shape0, 3771319359218327862⟩))) (.branch 391 (.branch 390 (.leaf ⟨shape0, 4984104709628567862⟩) (.leaf ⟨shape0, 4980096989748310326⟩)) (.branch 392 (.leaf ⟨shape0, 4990515495926178102⟩) (.leaf ⟨shape0, 4989713951949529398⟩)))) (.branch 397 (.branch 395 (.branch 394 (.leaf ⟨shape0, 4233018053049393462⟩) (.leaf ⟨shape0, 1181089270810489398⟩)) (.branch 396 (.leaf ⟨shape0, 8324098509864378678⟩) (.leaf ⟨shape0, 1142615159932657974⟩))) (.branch 399 (.branch 398 (.leaf ⟨shape0, 5040373228879683894⟩) (.leaf ⟨shape0, 4232416900417790262⟩)) (.branch 400 (.leaf ⟨shape0, 4989074414374166838⟩) (.leaf ⟨shape0, 4169696084244655926⟩)))))) (.branch 416 (.branch 408 (.branch 404 (.branch 402 (.leaf ⟨shape0, 1386283746074767926⟩) (.branch 403 (.leaf ⟨shape0, 680925046634172726⟩) (.leaf ⟨shape0, 1349011951160789814⟩))) (.branch 406 (.branch 405 (.leaf ⟨shape0, 4162832078893949238⟩) (.leaf ⟨shape0, 8324147823605129526⟩)) (.branch 407 (.leaf ⟨shape0, 7541941095009749814⟩) (.leaf ⟨shape0, 8228062744755249462⟩)))) (.branch 412 (.branch 410 (.branch 409 (.leaf ⟨shape0, 1360433952829153590⟩) (.leaf ⟨shape0, 4988973438628254006⟩)) (.branch 411 (.leaf ⟨shape0, 4182670288876151094⟩) (.leaf ⟨shape0, 1309936682300285238⟩))) (.branch 414 (.branch 413 (.leaf ⟨shape0, 4214732053674068790⟩) (.leaf ⟨shape0, 4221044212490177334⟩)) (.branch 415 (.leaf ⟨shape0, 4169745397985406774⟩) (.leaf ⟨shape0, 4990467723239825718⟩))))) (.branch 424 (.branch 420 (.branch 418 (.branch 417 (.leaf ⟨shape0, 4984204878164468022⟩) (.leaf ⟨shape0, 4989715493003927862⟩)) (.branch 419 (.leaf ⟨shape0, 7092981742546657590⟩) (.leaf ⟨shape0, 1385988634157462070⟩))) (.branch 422 (.branch 421 (.leaf ⟨shape0, 3847730572439794230⟩) (.leaf ⟨shape0, 1347514523279630646⟩)) (.branch 423 (.leaf ⟨shape0, 1296215708774113590⟩) (.leaf ⟨shape0, 3809256461561962806⟩)))) (.branch 428 (.branch 426 (.branch 425 (.leaf ⟨shape0, 4161935811287392566⟩) (.leaf ⟨shape0, 7541843238055447350⟩)) (.branch 427 (.leaf ⟨shape0, 5079589376179773750⟩) (.leaf ⟨shape0, 8324248786747203894⟩))) (.branch 430 (.branch 429 (.leaf ⟨shape0, 3822768426527695158⟩) (.leaf ⟨shape0, 3772271155998826806⟩)) (.branch 431 (.leaf ⟨shape0, 3771469612022178102⟩) (.leaf ⟨shape0, 3822078034157183286⟩))))))) (.branch 463 (.branch 447 (.branch 439 (.branch 435 (.branch 433 (.leaf ⟨shape0, 4221044983017376566⟩) (.branch 434 (.leaf ⟨shape0, 4990627387865243958⟩) (.leaf ⟨shape0, 4182561479045882166⟩))) (.branch 437 (.branch 436 (.leaf ⟨shape0, 4181180694304858422⟩) (.leaf ⟨shape0, 5003451272042062134⟩)) (.branch 438 (.leaf ⟨shape0, 4232666551230341430⟩) (.leaf ⟨shape0, 4989273968691163446⟩)))) (.branch 443 (.branch 441 (.branch 440 (.leaf ⟨shape0, 4957763271106175286⟩) (.leaf ⟨shape0, 4964075417694679350⟩)) (.branch 442 (.leaf ⟨shape0, 5034212863921824054⟩) (.leaf ⟨shape0, 5003353415087759670⟩))) (.branch 445 (.branch 444 (.leaf ⟨shape0, 4990827724937044278⟩) (.leaf ⟨shape0, 4984208730800464182⟩)) (.branch 446 (.leaf ⟨shape0, 4990520889616572726⟩) (.leaf ⟨shape0, 4983407186823815478⟩))))) (.branch 455 (.branch 451 (.branch 449 (.branch 448 (.leaf ⟨shape0, 4984110103318962486⟩) (.leaf ⟨shape0, 5040723818755334454⟩)) (.branch 450 (.leaf ⟨shape0, 4989425004249817398⟩) (.leaf ⟨shape0, 4990818313115476278⟩))) (.branch 453 (.branch 452 (.leaf ⟨shape0, 4990522430670971190⟩) (.leaf ⟨shape0, 4984210271854862646⟩)) (.branch 454 (.leaf ⟨shape0, 4989720886694322486⟩) (.leaf ⟨shape0, 7494049649625080118⟩)))) (.branch 459 (.branch 457 (.branch 456 (.leaf ⟨shape0, 4210925521271988534⟩) (.leaf ⟨shape0, 4160428250743120182⟩)) (.branch 458 (.leaf ⟨shape0, 7516142205481460022⟩) (.leaf ⟨shape0, 4233018077128368438⟩))) (.branch 461 (.branch 460 (.leaf ⟨shape0, 9908098938538651446⟩) (.leaf ⟨shape0, 7516191519222210870⟩)) (.branch 462 (.leaf ⟨shape0, 4233067390869119286⟩) (.leaf ⟨shape0, 4182570120340250934⟩)))))) (.branch 478 (.branch 470 (.branch 466 (.branch 464 (.leaf ⟨shape0, 4981600661726241078⟩) (.branch 465 (.leaf ⟨shape0, 5032899476231758134⟩) (.leaf ⟨shape0, 4984806054875046198⟩))) (.branch 468 (.branch 467 (.leaf ⟨shape0, 9914511265890660150⟩) (.leaf ⟨shape0, 4233167559405019446⟩)) (.branch 469 (.leaf ⟨shape0, 4258667460301778742⟩) (.leaf ⟨shape0, 5040974381511287094⟩)))) (.branch 474 (.branch 472 (.branch 471 (.leaf ⟨shape0, 10003535092069829430⟩) (.leaf ⟨shape0, 8361973027894403382⟩)) (.branch 473 (.leaf ⟨shape0, 7543334403875408694⟩) (.leaf ⟨shape0, 4258716774042529590⟩))) (.branch 476 (.branch 475 (.leaf ⟨shape0, 7541245211105239350⟩) (.leaf ⟨shape0, 4258121082752147766⟩)) (.branch 477 (.leaf ⟨shape0, 8362713504532865334⟩) (.leaf ⟨shape0, 1310540170592461110⟩))))) (.branch 486 (.branch 482 (.branch 480 (.branch 479 (.leaf ⟨shape0, 4258719109703102262⟩) (.leaf ⟨shape0, 4182572431921848630⟩)) (.branch 481 (.leaf ⟨shape0, 4233969873908867382⟩) (.leaf ⟨shape0, 4182671059403350326⟩))) (.branch 484 (.branch 483 (.leaf ⟨shape0, 10004284142352953142⟩) (.leaf ⟨shape0, 8362722078175660854⟩)) (.branch 485 (.leaf ⟨shape0, 5079597949823315766⟩) (.leaf ⟨shape0, 8337072670924022070⟩)))) (.branch 490 (.branch 488 (.branch 487 (.leaf ⟨shape0, 5053948542570930486⟩) (.leaf ⟨shape0, 8248702447498502454⟩)) (.branch 489 (.leaf ⟨shape0, 8362624221221358390⟩) (.leaf ⟨shape0, 5079500092869013302⟩))) (.branch 492 (.branch 491 (.leaf ⟨shape0, 8336974813969719606⟩) (.leaf ⟨shape0, 5053850685616628022⟩)) (.branch 493 (.leaf ⟨shape0, 8248703218025701686⟩) (.leaf ⟨shape0, 4965579089672610102⟩)))))))))

private def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, code => code % 512 :: unpack n (code / 512)

set_option maxHeartbeats 5000000 in
theorem dictionary_ok : poolValid dictionary = true := by decide +kernel

private noncomputable def verified (m k : Nat) (pieces : List (Nat × Nat)) : Bool :=
  let codes := pieces.flatMap fun (n,code) => unpack n code
  (if k = 0 then E19H3Case5PackedGeometry.streamPrefix (poolFits dictionary) 1 2 4 m codes
    else E19H3Case5PackedGeometry.streamSecond (poolFits dictionary) 1 2 3 m k codes) == some []

theorem verifyStream (m k : Nat) (pieces : List (Nat × Nat)) (h : verified m k pieces = true) :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.Certificate (125,m,k) := by
  intro p hp
  unfold verified at h
  change p ∈ OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.profiles 125 m k at hp
  by_cases hk : k = 0
  · simp only [hk,if_pos rfl] at h
    simp only [OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.profiles,hk,if_pos rfl,
      show (125 / 100 : Nat) = 1 from rfl,
      show (125 / 10 % 10 : Nat) = 2 from rfl,
      show (125 % 10 - 1 : Nat) = 4 from rfl] at hp
    exact schedule_of_pool _ _ _ dictionary_ok
      (E19H3Case5PackedGeometry.stream_prefix _ _ _ _ _ _ (beq_iff_eq.mp h)) p hp
  · simp only [hk,if_false] at h
    simp only [OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.profiles,hk,if_false,
      show (125 / 100 : Nat) = 1 from rfl,
      show (125 / 10 % 10 : Nat) = 2 from rfl,
      show (125 % 10 - 2 : Nat) = 3 from rfl] at hp
    exact schedule_of_pool _ _ _ dictionary_ok
      (E19H3Case5PackedGeometry.stream_second _ _ _ _ _ _ _ (beq_iff_eq.mp h)) p hp


theorem verify (m k : Nat) (codes : List (Nat × Nat))
    (h : zipAll (poolFits dictionary) (OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.profiles 125 m k)
        (codes.flatMap fun (n,code) => unpack n code) = true) :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.Certificate (125,m,k) := by
  intro p hp
  exact schedule_of_pool _ _ _ dictionary_ok h p hp

end E19Case5Ordered.W125
