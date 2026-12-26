import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Data.Finset.Powerset

/-! Isolated-point case with checked twelve-block schedules. -/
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
lemma build_precover_of_margin_counts_meeting (L : Finset (Finset (Fin 13)))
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
`build_precover_of_margin_counts_meeting`. -/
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
  refine build_precover_of_margin_counts_meeting L hsize hlin hcov b₁ hb₁L hb₁4 hb3 S cols hcols_inj need A ?_ ?_ margin ?_ ?_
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
lemma card_colors_eq_d3_meeting {k : ℕ} (L3 : Finset (Finset (Fin 13))) (c3 : ↑L3 → Fin k)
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
  have hcard : I.card = (L3.filter fun a => v ∈ a).card := card_colors_eq_d3_meeting L3 c hc v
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

def blockCount (i : Nat) : Nat := if i < 4 then 2 else 1

def colorColumn (i : Nat) : List Vertex → Nat
  | [] => 0
  | (_,m,_) :: p => Nat.bit (bOn m i) (colorColumn i p)

def countColumn : Nat → Nat → Nat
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

def fitsPairGeometry (p : List Vertex) : Bool :=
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

def geometricProfiles (n1 n2 count : Nat) : List (List Vertex) :=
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

def rowKey (p : List Vertex) (i : Nat) : Nat :=
  256 * (p.countP fun (a,m,_) => (a == 10) && bOn m i) +
    16 * (p.countP fun (a,m,_) => (a == 7) && bOn m i) +
    (p.countP fun (a,m,_) => (a == 8) && bOn m i)

def fitsOrder (p : List Vertex) : Bool :=
  (List.range 3).all fun i => Nat.ble (rowKey p i) (rowKey p (i+1))

noncomputable def pointKey (a : Fin 13 → Nat) (S : Finset (Fin 13)) : Nat :=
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

def baseKey (p : List Vertex) (i : Nat) : Nat :=
  16 * (p.countP fun (a,m,_) => (a == 10) && bOn m i) +
    (p.countP fun (a,m,_) => (a == 7) && bOn m i)

def fitsBase (p : List Vertex) : Bool :=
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

def orderedProfiles (n1 n2 count : Nat) : List (List Vertex) :=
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
def orderedPrefixProfiles (n1 n2 count first : Nat) : List (List Vertex) :=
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
/- Low-degree profiles for the twelve-large-block branch. -/

open Finset
open scoped Classical
open E19H3Proof E19H3Bal6Engine E19H3SmallCases E19H3SmallTables
open E19H3Case5Schedules E19H3Case5FarTwo E19H3Case5Buckets E19H3Case5Rows
open E19H3Case5TightOne E19H3Case5ScheduleBridge

namespace E19TwelveProfiles

def oneMasks : List Nat := [1, 2, 4, 8, 16, 32]

def orderedFrom (ms : List Nat) (lo : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (ms.filter fun m => lo ≤ m).flatMap fun m =>
      (orderedFrom ms m n).map (m :: ·)

theorem mem_orderedFrom (source ms : List Nat) (lo : Nat)
    (hm : ∀ m ∈ ms, m ∈ source) (hlo : ∀ m ∈ ms, lo ≤ m)
    (hs : ms.Pairwise (· ≤ ·)) : ms ∈ orderedFrom source lo ms.length := by
  induction ms generalizing lo with
  | nil => simp [orderedFrom]
  | cons m ms ih =>
    obtain ⟨hlo', hs'⟩ := List.pairwise_cons.mp hs
    apply List.mem_flatMap.mpr
    refine ⟨m, List.mem_filter.mpr ⟨hm m (by simp), ?_⟩, ?_⟩
    · simpa using hlo m (by simp)
    · exact List.mem_map.mpr ⟨ms, ih m (fun k hk => hm k (by simp [hk])) hlo' hs', rfl⟩

def makeProfile (a z : Nat) (bs rs qs : List Nat) : List Vertex :=
  List.replicate a (9, 0, 4) ++ List.replicate z (12, 0, 6) ++
    bs.map (fun m => (7,m,2)) ++ rs.map (fun m => (10,m,4)) ++ qs.map (fun m => (8,m,2))

def rawProfiles (z a b r q : Nat) : List (List Vertex) := do
  let bs ← orderedFrom oneMasks 0 b
  let rs ← orderedFrom oneMasks 0 r
  let qs ← orderedFrom farTwoMasks 0 q
  pure (makeProfile a z bs rs qs)

def rawPrefixProfiles (z a b r q first : Nat) : List (List Vertex) := do
  let bs ← orderedFrom oneMasks 0 b
  let rs ← orderedFrom oneMasks 0 r
  let qs ← orderedFrom farTwoMasks first q
  pure (makeProfile a z bs rs (first :: qs))

theorem mem_rawPrefixProfiles (z a b r q : Nat) (p : List Vertex)
    (hp : p ∈ rawProfiles z a b r (q+1)) :
    ∃ m ∈ farTwoMasks, p ∈ rawPrefixProfiles z a b r q m := by
  obtain ⟨bs,hbs,hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨rs,hrs,hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨qs,hqs,hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨m,hm,hqs⟩ := List.mem_flatMap.mp hqs
  obtain ⟨tail,htail,rfl⟩ := List.mem_map.mp hqs
  exact ⟨m,(List.mem_filter.mp hm).1,
    List.mem_flatMap.mpr ⟨bs,hbs,List.mem_flatMap.mpr ⟨rs,hrs,List.mem_flatMap.mpr ⟨tail,htail,hp⟩⟩⟩⟩

noncomputable def orderedClass (X : Finset (Fin 13)) (S : Fin 6 → Finset (Fin 13)) :
    List (Fin 13) :=
  X.toList.mergeSort (fun v w => decide (maskOf S v ≤ maskOf S w))

theorem mem_orderedClass (X : Finset (Fin 13)) (S : Fin 6 → Finset (Fin 13)) (v : Fin 13) :
    v ∈ orderedClass X S ↔ v ∈ X := by simp [orderedClass, List.mem_mergeSort]

theorem orderedClass_length (X : Finset (Fin 13)) (S : Fin 6 → Finset (Fin 13)) :
    (orderedClass X S).length = X.card := by simp [orderedClass]

theorem orderedClass_nodup (X : Finset (Fin 13)) (S : Fin 6 → Finset (Fin 13)) :
    (orderedClass X S).Nodup := (nodup_toList _).mergeSort

theorem orderedClass_masks (X : Finset (Fin 13)) (S : Fin 6 → Finset (Fin 13)) :
    ((orderedClass X S).map (maskOf S)).Pairwise (· ≤ ·) := by
  apply List.pairwise_map.mpr
  have h := List.pairwise_mergeSort
    (le := fun v w => decide (maskOf S v ≤ maskOf S w))
    (fun a b c hab hbc => decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
    (fun a b => by
      rw [Bool.or_eq_true]
      exact (le_total _ _).imp decide_eq_true decide_eq_true) X.toList
  exact h.imp fun h => of_decide_eq_true h

private theorem one_color_mem : ∀ i : Fin 6, 2 ^ i.val ∈ oneMasks := by decide +kernel

theorem mask_mem_of_one (S : Fin 6 → Finset (Fin 13)) (v : Fin 13)
    (h : (univ.filter fun i : Fin 6 => v ∈ S i).card = 1) : maskOf S v ∈ oneMasks := by
  obtain ⟨i, hi⟩ := card_eq_one.mp h
  have hm : maskOf S v = 2 ^ i.val := by
    unfold maskOf
    rw [← Finset.sum_filter, hi, sum_singleton, pow2_eq_two_pow _ (by omega)]
  rw [hm]
  exact one_color_mem i

theorem mask_mem_of_two (S : Fin 6 → Finset (Fin 13)) (v : Fin 13)
    (h : (univ.filter fun i : Fin 6 => v ∈ S i).card = 2) : maskOf S v ∈ farTwoMasks := by
  obtain ⟨i, j, hne, he⟩ := card_eq_two.mp h
  have hm : maskOf S v = 2 ^ i.val + 2 ^ j.val := by
    unfold maskOf
    rw [← Finset.sum_filter, he, sum_pair hne, pow2_eq_two_pow i.val (by omega), pow2_eq_two_pow j.val (by omega)]
  rw [hm]
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact two_color_mask_mem i j hlt
  · rw [Nat.add_comm]
    exact two_color_mask_mem j i hlt

private theorem deficit_by_degree (U : Finset (Fin 13)) (d : Fin 13 → ℕ)
    (h4 : ∀ v, d v ≤ 4) :
    (∑ v ∈ U, (4 - d v)) = 4 * (U.filter fun v => d v = 0).card +
      3 * (U.filter fun v => d v = 1).card + 2 * (U.filter fun v => d v = 2).card +
      (U.filter fun v => d v = 3).card := by
  have hmaps (v : Fin 13) (_ : v ∈ U) : d v ∈ range 5 := mem_range.mpr (Nat.lt_succ_of_le (h4 v))
  have h := (sum_fiberwise_of_maps_to' hmaps (fun j => 4 - j)).symm
  simpa [Finset.sum_range_succ, Finset.sum_const, smul_eq_mul, Nat.mul_comm] using h

theorem exact_budget (L : Finset (Finset (Fin 13)))
    (hcard : (L.filter fun a => 3 ≤ a.card).card = 12)
    (b : Finset (Fin 13)) (hb : b ∈ L) (hb4 : b.card = 4)
    (hb3 : ∀ a ∈ L, a ≠ b → a.card ≤ 3)
    (h4 : ∀ v : Fin 13, ((L.filter fun a => 3 ≤ a.card).filter fun a => v ∈ a).card ≤ 4) :
    let d := fun v : Fin 13 => ((L.filter fun a => 3 ≤ a.card).filter fun a => v ∈ a).card
    let n := fun k => (b.filter fun v => d v = k).card
    let q := fun k => ((univ \ b).filter fun v => d v = k).card
    3 * n 1 + 2 * n 2 + 4 * q 0 + 3 * q 1 + 2 * q 2 + (n 3 + q 3) = 15 := by
  intro d n q
  have hbL3 : b ∈ L.filter (fun a => 3 ≤ a.card) := mem_filter.mpr ⟨hb, by omega⟩
  have h0 : b.filter (fun v => d v = 0) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨hv, heq⟩ := mem_filter.mp hv
    have hpos : 0 < d v := card_pos.mpr ⟨b, mem_filter.mpr ⟨hbL3, hv⟩⟩
    omega
  have hi := deficit_by_degree b d h4
  have ho := deficit_by_degree (univ \ b) d h4
  have hsplit := sum_sdiff (subset_univ b) (f := fun v => 4 - d v)
  have htotal := sum_deficit_n4_one L b hb hb4 hb3 h4
  rw [card_erase_of_mem hbL3, hcard] at htotal
  change (∑ v : Fin 13, (4 - d v)) = 15 at htotal
  rw [ho, hi, h0, card_empty, mul_zero, zero_add, htotal] at hsplit
  change 4 * q 0 + 3 * q 1 + 2 * q 2 + q 3 + (3 * n 1 + 2 * n 2 + n 3) = 15 at hsplit
  omega

theorem degree_counts (U : Finset (Fin 13)) (d : Fin 13 → ℕ) (h4 : ∀ v, d v ≤ 4) :
    let n (k : ℕ) := (U.filter fun v => d v = k).card
    n 0 + n 1 + n 2 + n 3 + n 4 = U.card := by
  have hmaps (v : Fin 13) (_ : v ∈ U) : d v ∈ range 5 :=
    mem_range.mpr (Nat.lt_succ_of_le (h4 v))
  have h := (sum_fiberwise_of_maps_to' hmaps (fun _ => (1 : ℕ)))
  simpa [Finset.sum_range_succ, Finset.sum_const, smul_eq_mul] using h

theorem group_bounds (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcard : (L.filter fun a => 3 ≤ a.card).card = 12)
    (hW : 12 ≤ ((L.filter fun a => 3 ≤ a.card).biUnion id).card)
    (b : Finset (Fin 13)) (hb : b ∈ L) (hb4 : b.card = 4)
    (hb3 : ∀ a ∈ L, a ≠ b → a.card ≤ 3)
    (h4 : ∀ v : Fin 13, ((L.filter fun a => 3 ≤ a.card).filter fun a => v ∈ a).card ≤ 4)
    (t : Finset (Fin 13)) (ht : t ∈ (L.filter fun a => 3 ≤ a.card).erase b)
    (meet : Bool) (hdis : meet = false → Disjoint b t) :
    let d := fun v : Fin 13 => ((L.filter fun a => 3 ≤ a.card).filter fun a => v ∈ a).card
    let n := fun k => (b.filter fun v => d v = k).card
    let q := fun k => ((univ \ b).filter fun v => d v = k).card
    q 0 ≤ 1 ∧ n 1 + n 2 ≤ 4 ∧
    4*q 0 + 3*q 1 + 2*q 2 + max (3*n 1+2*n 2) (if meet then 1 else 2) ≤ 15 ∧
    15 ≤ 3*n 1 + 2*n 2 + 4*q 0 + 3*q 1 + 2*q 2 + (13 - (n 1+n 2+q 0+q 1+q 2)) := by
  intro d n q
  let L3 := L.filter fun a => 3 ≤ a.card
  let T := L3.erase b
  let W := L3.biUnion id
  have hbL3 : b ∈ L3 := mem_filter.mpr ⟨hb,by omega⟩
  have hT : T.card = 11 := by
    rw [show T = L3.erase b from rfl, card_erase_of_mem hbL3, hcard]
  have he0 : b.filter (fun v => d v = 0) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨hvb, hva⟩ := mem_filter.mp hv
    have hp : 0 < d v := card_pos.mpr ⟨b,mem_filter.mpr ⟨hbL3,hvb⟩⟩
    omega
  have hn0 : n 0 = 0 := by change (b.filter _).card = 0; rw [he0,card_empty]
  have hncard := degree_counts b d h4
  change n 0+n 1+n 2+n 3+n 4 = b.card at hncard
  have hqcard := degree_counts (univ \ b) d h4
  change q 0+q 1+q 2+q 3+q 4 = (univ \ b).card at hqcard
  rw [card_sdiff,inter_univ,card_univ,Fintype.card_fin,hb4] at hqcard
  have hwd : Disjoint ((univ \ b).filter fun v => d v = 0) W := by
    refine disjoint_left.mpr fun v hv hw => ?_
    obtain ⟨A,hA,hvA⟩ := mem_biUnion.mp hw
    have hp : 0 < d v := card_pos.mpr ⟨A,mem_filter.mpr ⟨hA,hvA⟩⟩
    have := (mem_filter.mp hv).2
    omega
  have hw13 := card_le_card (subset_univ (((univ \ b).filter fun v => d v = 0) ∪ W))
  rw [card_union_of_disjoint hwd,card_univ,Fintype.card_fin] at hw13
  change q 0+W.card ≤ 13 at hw13
  change 12 ≤ W.card at hW
  have hbmin := b1_deficit_ge L hlin b hb hb4 h4 (by change T.card ≤ 12; omega)
  change (T.filter fun A => Disjoint b A).card + (12-T.card) ≤ ∑ v ∈ b, (4-d v) at hbmin
  have hnear : (if meet then 1 else 2) ≤ 3*n 1+2*n 2+n 3 := by
    rw [deficit_by_degree b d h4] at hbmin
    change (T.filter fun A => Disjoint b A).card + (12-T.card) ≤
      4*n 0+3*n 1+2*n 2+n 3 at hbmin
    cases h : meet
    · have hpos : 0 < (T.filter fun A => Disjoint b A).card :=
        card_pos.mpr ⟨t,mem_filter.mpr ⟨ht,hdis h⟩⟩
      simp only [Bool.false_eq_true, if_false]
      omega
    · simp only [if_true]
      omega
  have hbudget := exact_budget L hcard b hb hb4 hb3 h4
  change 3*n 1+2*n 2+4*q 0+3*q 1+2*q 2+(n 3+q 3) = 15 at hbudget
  exact ⟨by omega, by omega, by omega, by omega⟩

def isolatedSingleton (p : List Vertex) : Bool :=
  p.any (fun (a,_,_) => a == 12) &&
    ((p.countP fun (a,m,_) => (a == 10) && bOn m 5) == 3)

end E19TwelveProfiles
end
section
/- Keep the singleton color fixed while ordering the five paired colors. -/

open Finset
open scoped Classical
open E19H3Case5ProfileOrder E19H3Case5ScheduleBridge E19H3Case5FarTwo E19H3Bal6Engine

namespace E19TwelveColor

def extendPerm (σ : Equiv.Perm (Fin 5)) : Equiv.Perm (Fin 6) :=
  let e := finSuccEquiv' (Fin.last 5)
  e.trans ((Equiv.optionCongr σ).trans e.symm)

theorem extendPerm_last (σ : Equiv.Perm (Fin 5)) : extendPerm σ 5 = 5 := by
  change extendPerm σ (Fin.last 5) = Fin.last 5
  simp [extendPerm]

theorem extendPerm_castSucc (σ : Equiv.Perm (Fin 5)) (i : Fin 5) :
    extendPerm σ i.castSucc = (σ i).castSucc := by
  unfold extendPerm
  simp only [Equiv.trans_apply]
  rw [finSuccEquiv'_below (show i.castSucc < Fin.last 5 from i.isLt)]
  change (finSuccEquiv' (Fin.last 5)).symm (some (σ i)) = (σ i).castSucc
  exact finSuccEquiv'_symm_some_below (show (σ i).castSucc < Fin.last 5 from (σ i).isLt)

noncomputable def colorSize (i : Fin 6) : ℕ := if i.val < 5 then 6 else 3

noncomputable def colorCount (i : Fin 6) : ℕ := if i.val < 5 then 2 else 1

theorem ordered_color (T : Finset (Finset (Fin 13))) (a : Fin 13 → ℕ)
    (c : ↑T → Fin 6)
    (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hsize : ∀ i : Fin 6, (univ.filter fun A : ↑T => c A = i).card = colorCount i)
    (t : ↑T) (ht : c t = 5) :
    ∃ C : ↑T → Fin 6,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → C A ≠ C B) ∧
      (∀ i : Fin 6, (univ.filter fun A : ↑T => C A = i).card = colorCount i) ∧
      C t = 5 ∧
      let S (i : Fin 6) := (univ.filter fun A : ↑T => C A = i).biUnion (·.1)
      ∀ i j : Fin 5, i ≤ j → pointKey a (S i.castSucc) ≤ pointKey a (S j.castSucc) := by
  let S (i : Fin 6) := (univ.filter fun A : ↑T => c A = i).biUnion (·.1)
  obtain ⟨σ, hσ⟩ := exists_monotone_perm 5 (fun i => pointKey a (S i.castSucc))
  let P := extendPerm σ
  let C := P.symm ∘ c
  have hf (i : Fin 6) : (univ.filter fun A : ↑T => C A = i) =
      (univ.filter fun A : ↑T => c A = P i) := by
    ext A
    simp [C, Equiv.symm_apply_eq]
  have hcP (i : Fin 6) : colorCount (P i) = colorCount i := by
    by_cases hi : i.val < 5
    · let j : Fin 5 := ⟨i.val,hi⟩
      have he : i = j.castSucc := Fin.ext rfl
      rw [he, show P j.castSucc = (σ j).castSucc from extendPerm_castSucc σ j]
      simp [colorCount, j.isLt, (σ j).isLt]
    · have hi' : i = 5 := Fin.ext (by have := i.isLt; omega)
      subst i
      rw [show P 5 = 5 from extendPerm_last σ]
  refine ⟨C, fun A B hne h => fun he => hc A B hne h (P.symm.injective he), ?_, ?_, ?_⟩
  · intro i
    rw [hf, hsize, hcP]
  · exact (Equiv.symm_apply_eq P).mpr (ht.trans (extendPerm_last σ).symm)
  · intro S' i j hij
    change pointKey a ((univ.filter fun A : ↑T => C A = i.castSucc).biUnion (·.1)) ≤
      pointKey a ((univ.filter fun A : ↑T => C A = j.castSucc).biUnion (·.1))
    rw [hf, hf, show P i.castSucc = (σ i).castSucc from extendPerm_castSucc σ i,
      show P j.castSucc = (σ j).castSucc from extendPerm_castSucc σ j]
    exact hσ i j hij

theorem support_geometry (L T : Finset (Finset (Fin 13)))
    (hsub : T ⊆ L) (hthree : ∀ a ∈ T, a.card = 3)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (c : ↑T → Fin 6)
    (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hsize : ∀ i : Fin 6, (univ.filter fun A : ↑T => c A = i).card = colorCount i)
    (t : ↑T) (ht : c t = 5) :
    let S (i : Fin 6) := (univ.filter fun A : ↑T => c A = i).biUnion (·.1)
    (∀ i, (S i).card = colorSize i) ∧ S 5 = t.1 ∧
      (∀ i j, i ≠ j → (S i ∩ S j).card ≤ colorCount i * colorCount j) := by
  intro S
  let F (i : Fin 6) := univ.filter fun A : ↑T => c A = i
  have hS (i : Fin 6) : S i = (F i).biUnion (·.1) := rfl
  have hcard (i : Fin 6) : (F i).card = colorCount i := hsize i
  refine ⟨?_,?_,?_⟩
  · intro i
    have hp : (F i : Set ↑T).PairwiseDisjoint (fun A => A.1) := by
      intro A hA B hB hne
      apply Finset.disjoint_iff_inter_eq_empty.mpr
      by_contra he
      exact hc A B hne (Finset.nonempty_iff_ne_empty.mpr he)
        ((mem_filter.mp hA).2.trans (mem_filter.mp hB).2.symm)
    rw [hS, card_biUnion hp]
    simp_rw [show ∀ A : ↑T, A.1.card = 3 from fun A => hthree A.1 A.2]
    rw [sum_const, smul_eq_mul, hcard]
    unfold colorCount colorSize
    split_ifs <;> rfl
  · have hsingle : F 5 = {t} :=
      (card_eq_one.mp (by simpa [colorCount] using hcard 5)).elim fun A he => by
        have hmem : t ∈ F 5 := mem_filter.mpr ⟨mem_univ _, ht⟩
        have hEq := mem_singleton.mp (he ▸ hmem)
        simpa [hEq] using he
    rw [hS, hsingle, singleton_biUnion]
  · intro i j hne
    rw [hS, hS, ← hcard, ← hcard]
    apply support_intersection_bound
    intro A hA B hB
    apply hlin A.1 (hsub A.2) B.1 (hsub B.2)
    intro he
    have hh : A = B := Subtype.ext he
    exact hne ((mem_filter.mp hA).2.symm.trans (hh ▸ (mem_filter.mp hB).2))

theorem lift_color_with_map (L3 : Finset (Finset (Fin 13))) (b : Finset (Fin 13))
    (hb : b ∈ L3) (c : ↑(L3.erase b) → Fin 6)
    (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) :
    ∃ C : ↑L3 → Fin 7,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → C A ≠ C B) ∧
      (∀ A, C A = 6 ↔ A.1 = b) ∧
      ((univ.filter fun A : ↑L3 => C A = 6).biUnion (·.1) = b) ∧
      (∀ i : Fin 6, (univ.filter fun A : ↑L3 => C A = i.castSucc).biUnion (·.1) =
        (univ.filter fun A : ↑(L3.erase b) => c A = i).biUnion (·.1)) ∧
    ∀ A : ↑(L3.erase b), C ⟨A.1,(mem_erase.mp A.2).2⟩ = (c A).castSucc := by
  let T := L3.erase b
  let embed (A : ↑L3) (h : A.1 ≠ b) : ↑T := ⟨A.1, mem_erase.mpr ⟨h, A.2⟩⟩
  let C (A : ↑L3) : Fin 7 :=
    if h : A.1 = b then 6 else (c (embed A h)).castSucc
  have hC6 (A : ↑L3) : C A = 6 ↔ A.1 = b := by
    by_cases h : A.1 = b
    · simp [C, h]
    · simp only [C, dif_neg h, h, iff_false]
      intro he
      have hh := congrArg Fin.val he
      change (c (embed A h)).val = 6 at hh
      have := (c (embed A h)).isLt
      omega
  have hC (A B : ↑L3) (hne : A ≠ B) (hint : (A.1 ∩ B.1).Nonempty) : C A ≠ C B := by
    intro he
    by_cases ha : A.1 = b
    · have hb' : B.1 = b := (hC6 B).mp (he ▸ (hC6 A).mpr ha)
      exact hne (Subtype.ext (ha.trans hb'.symm))
    · by_cases hb' : B.1 = b
      · exact ha ((hC6 A).mp (he.symm ▸ (hC6 B).mpr hb'))
      · have hcol : c (embed A ha) = c (embed B hb') := by
          apply Fin.ext
          simpa only [C, dif_neg ha, dif_neg hb', Fin.val_castSucc] using congrArg Fin.val he
        exact hc _ _ (fun h => hne (Subtype.ext (congrArg (fun X : ↑T => X.1) h))) hint hcol
  let S (i : Fin 7) := (univ.filter fun A : ↑L3 => C A = i).biUnion (·.1)
  let R (i : Fin 6) := (univ.filter fun A : ↑T => c A = i).biUnion (·.1)
  have hS (i : Fin 6) : S i.castSucc = R i := by
    ext v
    constructor
    · intro hv
      obtain ⟨A, hA, hv⟩ := mem_biUnion.mp hv
      have he := (mem_filter.mp hA).2
      have hAne : A.1 ≠ b := by
        intro ha
        have hh : 6 = i.val := congrArg Fin.val (((hC6 A).mpr ha).symm.trans he)
        have := i.isLt
        omega
      have hcol : c (embed A hAne) = i := by
        apply Fin.ext
        simpa only [C, dif_neg hAne, Fin.val_castSucc] using congrArg Fin.val he
      exact mem_biUnion.mpr ⟨embed A hAne, mem_filter.mpr ⟨mem_univ _, hcol⟩, hv⟩
    · intro hv
      obtain ⟨A, hA, hv⟩ := mem_biUnion.mp hv
      obtain ⟨ha, hAL⟩ := mem_erase.mp A.2
      let B : ↑L3 := ⟨A.1, hAL⟩
      have hC_B : C B = i.castSucc := by
        have hh : B.1 ≠ b := ha
        rw [show C B = (c (embed B hh)).castSucc by simp [C, hh]]
        exact congrArg Fin.castSucc (show c (embed B hh) = i from (mem_filter.mp hA).2)
      exact mem_biUnion.mpr ⟨B, mem_filter.mpr ⟨mem_univ _, hC_B⟩, hv⟩
  refine ⟨C,hC,hC6,?_,hS,?_⟩
  · ext v
    constructor
    · intro hv
      obtain ⟨A,hA,ha⟩ := mem_biUnion.mp hv
      exact (hC6 A).mp (mem_filter.mp hA).2 ▸ ha
    · intro hv
      let A : ↑L3 := ⟨b,hb⟩
      exact mem_biUnion.mpr ⟨A,mem_filter.mpr ⟨mem_univ _,(hC6 A).mpr rfl⟩,hv⟩
  · intro A
    have hn : A.1 ≠ b := (mem_erase.mp A.2).1
    simp [C,hn,embed]

theorem lift_color (L3 : Finset (Finset (Fin 13))) (b : Finset (Fin 13))
    (hb : b ∈ L3) (c : ↑(L3.erase b) → Fin 6)
    (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) :
    ∃ C : ↑L3 → Fin 7,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → C A ≠ C B) ∧
      (∀ A, C A = 6 ↔ A.1 = b) ∧
      ((univ.filter fun A : ↑L3 => C A = 6).biUnion (·.1) = b) ∧
      ∀ i : Fin 6, (univ.filter fun A : ↑L3 => C A = i.castSucc).biUnion (·.1) =
        (univ.filter fun A : ↑(L3.erase b) => c A = i).biUnion (·.1) := by
  obtain ⟨C,hC,hC6,h6,hS,_⟩ := lift_color_with_map L3 b hb c hc
  exact ⟨C,hC,hC6,h6,hS⟩

end E19TwelveColor
end
section
/- Necessary pairwise and near-support bounds for twelve-block profiles. -/

open Finset
open scoped Classical
open E19H3Proof E19H3SmallCases E19H3SmallTables E19H3Case5Schedules
open E19H3Case5ProfileOrder E19H3Case5ProfileGeometry E19H3Case5SupportUnion

namespace E19TwelveGeometry

def sizeAt (i : Nat) : Nat := if i < 5 then 6 else 3
def countAt (i : Nat) : Nat := if i < 5 then 2 else 1

def fitsPairGeometry (p : List Vertex) : Bool :=
  (List.range 6).all fun i =>
    (List.range 6).all fun j =>
      if i < j then
        let cap := countAt i * countAt j
        Nat.ble (countColumn p.length (colorColumn i p &&& colorColumn j p)) cap &&
          Nat.ble (sizeAt i + sizeAt j)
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
    (hsize : ∀ i, (S i).card = sizeAt i.val)
    (hcap : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ countAt i.val * countAt j.val) :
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

def fitsRegularOrder (p : List Vertex) : Bool :=
  (List.range 4).all fun i => Nat.ble (rowKey p i) (rowKey p (i+1))

def fitsSingleGeometry (meet : Bool) (p : List Vertex) : Bool :=
  (List.range 6).all fun i =>
    let n := p.countP (fun (_,m,_) => bOn m i)
    let near := p.countP (fun (a,m,_) => ((a == 9) || (a == 7)) && bOn m i)
    Nat.ble n (sizeAt i) && Nat.ble (sizeAt i) (n + (13-p.length)) &&
      Nat.ble near (if i < 5 then 2 else if meet then 1 else 0)

def fits (meet : Bool) (p : List Vertex) : Bool :=
  fitsRegularOrder p && fitsSingleGeometry meet p && fitsPairGeometry p

theorem fits_regular_of_points {r : Nat} (vs : Fin r → Fin 13)
    (hinj : Function.Injective vs) (S : Fin 6 → Finset (Fin 13)) (a : Fin 13 → Nat)
    (d : Fin r → Nat) (hc : ∀ v, 7 ≤ a v → ∃ j, vs j = v)
    (hmono : ∀ i j : Fin 5, i ≤ j → pointKey a (S i.castSucc) ≤ pointKey a (S j.castSucc)) :
    fitsRegularOrder (List.ofFn fun j => (a (vs j),maskOf S (vs j),d j)) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have hi' := List.mem_range.mp hi
  let x : Fin 5 := ⟨i,by omega⟩
  let y : Fin 5 := ⟨i+1,by omega⟩
  apply Nat.ble_eq.mpr
  change rowKey _ x.castSucc.val ≤ rowKey _ y.castSucc.val
  rw [rowKey_eq_pointKey vs hinj S a d hc, rowKey_eq_pointKey vs hinj S a d hc]
  exact hmono x y (by change i ≤ i+1; omega)

theorem fits_single_of_points {r : Nat} (vs : Fin r → Fin 13)
    (hinj : Function.Injective vs) (S : Fin 6 → Finset (Fin 13)) (a d : Fin r → Nat)
    (b : Finset (Fin 13)) (meet : Bool)
    (ha : ∀ i, a i = 9 ∨ a i = 7 ↔ vs i ∈ b)
    (hsize : ∀ i, (S i).card = sizeAt i.val)
    (hnear : ∀ i, (b ∩ S i).card ≤ if i.val < 5 then 2 else if meet then 1 else 0) :
    fitsSingleGeometry meet (List.ofFn fun j => (a j, maskOf S (vs j), d j)) = true := by
  let points := List.ofFn vs
  let A := points.toFinset
  have hnd : points.Nodup := List.nodup_ofFn.mpr hinj
  have hAlen : A.card = r := by simpa [A,points] using List.toFinset_card_of_nodup hnd
  apply List.all_eq_true.mpr
  intro i hi
  let it : Fin 6 := ⟨i, List.mem_range.mp hi⟩
  have hbit (v : Fin 13) : bOn (maskOf S v) i = decide (v ∈ S it) := by
    rw [bOn_eq_bitOn]
    exact bitOn_maskOf (by decide : 6 ≤ 6) S v it
  have hn : ((List.ofFn fun j => (a j, maskOf S (vs j), d j)).countP
      fun (_,m,_) => bOn m i) = (A.filter fun v => v ∈ S it).card := by
    rw [hnd.card_eq_countP]
    exact countP_ofFn_congr _ _ _ _ (fun j => hbit (vs j))
  have hclose : ((List.ofFn fun j => (a j, maskOf S (vs j), d j)).countP
      fun (u,m,_) => ((u == 9) || (u == 7)) && bOn m i) =
      (A.filter fun v => v ∈ b ∩ S it).card := by
    rw [hnd.card_eq_countP]
    apply countP_ofFn_congr
    intro j
    change ((a j == 9 || a j == 7) && bOn (maskOf S (vs j)) i) =
      decide (vs j ∈ b ∩ S it)
    simp only [hbit, mem_inter, Bool.decide_and]
    congr 1
    simp only [Bool.beq_eq_decide_eq, ← Bool.decide_or]
    exact Bool.decide_congr (ha j)
  simp only [hn,hclose,List.length_ofFn,Bool.and_eq_true,Nat.ble_eq]
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [← hsize it]
    exact card_le_card (fun v hv => (mem_filter.mp hv).2)
  · rw [← hsize it, ← hAlen]
    have hbnd := support_union_bound A (S it) (∅ : Finset (Fin 13)) 0 (by simp)
    simpa using hbnd
  · exact (card_le_card (fun v hv => (mem_filter.mp hv).2)).trans (hnear it)

end E19TwelveGeometry
end
section
/- Realize the finite profile using all low-degree points. -/

open Finset
open scoped Classical
open E19H3Proof E19H3SmallCases E19H3Case5Schedules E19H3Case5Rows
open E19H3Case5TightOne E19TwelveProfiles

namespace E19TwelveRealize

set_option maxHeartbeats 1500000 in
theorem realize (b : Finset (Fin 13)) (d : Fin 13 → ℕ) (S : Fin 6 → Finset (Fin 13))
    (hd : ∀ v, (univ.filter fun t : Fin 6 => v ∈ S t).card +
      (if v ∈ b then 1 else 0) = d v) :
    ∃ vs : List (Fin 13), vs.Nodup ∧ (∀ v, v ∈ vs ↔ d v ≤ 2) ∧
      vs.map (baseRow b d S) ∈ rawProfiles (((univ \ b).filter fun v => d v = 0).card)
        ((b.filter fun v => d v = 1).card) ((b.filter fun v => d v = 2).card)
        (((univ \ b).filter fun v => d v = 1).card) (((univ \ b).filter fun v => d v = 2).card) := by
  let A := b.filter fun v => d v = 1
  let Z := (univ \ b).filter fun v => d v = 0
  let B := b.filter fun v => d v = 2
  let R := (univ \ b).filter fun v => d v = 1
  let Q := (univ \ b).filter fun v => d v = 2
  let X : Fin 5 → Finset (Fin 13) := ![A,Z,B,R,Q]
  let keys : List (Fin 5) := [0,1,2,3,4]
  let pts (X : Finset (Fin 13)) := orderedClass X S
  let vs := keys.flatMap fun i => pts (X i)
  have he : vs = pts A ++ pts Z ++ pts B ++ pts R ++ pts Q := by
    simp [vs, keys, X, List.append_assoc]
  refine ⟨vs, ?_, ?_, ?_⟩
  · apply List.nodup_flatMap.mpr
    constructor
    · exact fun i _ => orderedClass_nodup (X i) S
    · have hk : keys.Nodup := by decide
      apply hk.imp
      intro i j hij v hi hj
      have hi' := (mem_orderedClass (X i) S v).mp hi
      have hj' := (mem_orderedClass (X j) S v).mp hj
      fin_cases i <;> fin_cases j <;>
        simp_all [X, A, Z, B, R, Q] <;> omega
  · intro v
    rw [he]
    simp only [List.mem_append, pts, mem_orderedClass, A, Z, B, R, Q,
      mem_filter, mem_sdiff, mem_univ, true_and]
    by_cases hv : v ∈ b
    · have hh := hd v
      rw [if_pos hv] at hh
      simp [hv]
      omega
    · simp [hv]
      omega
  · let masks (Y : Finset (Fin 13)) := (pts Y).map (maskOf S)
    have hlen (Y : Finset (Fin 13)) : (masks Y).length = Y.card := by
      simp [masks, pts, orderedClass_length]
    have hord (Y : Finset (Fin 13)) := orderedClass_masks Y S
    have hmA (v : Fin 13) (hv : v ∈ pts A) : baseRow b d S v = (9,0,4) := by
      obtain ⟨hvb, hvd⟩ := mem_filter.mp ((mem_orderedClass A S v).mp hv)
      have hh := hd v
      rw [if_pos hvb, hvd] at hh
      have hm := maskOf_eq_zero S v (card_eq_zero.mp (show (univ.filter fun t : Fin 6 => v ∈ S t).card = 0 by omega))
      simp [baseRow, hvb, hvd, hm]
    have hmZ (v : Fin 13) (hv : v ∈ pts Z) : baseRow b d S v = (12,0,6) := by
      obtain ⟨hvb, hvd⟩ := mem_filter.mp ((mem_orderedClass Z S v).mp hv)
      have hvb' := (mem_sdiff.mp hvb).2
      have hh := hd v
      rw [if_neg hvb', hvd, add_zero] at hh
      simp [baseRow, hvb', hvd, maskOf_eq_zero S v (card_eq_zero.mp hh)]
    have hB (v : Fin 13) (hv : v ∈ pts B) : v ∈ b ∧ d v = 2 :=
      mem_filter.mp ((mem_orderedClass B S v).mp hv)
    have hR (v : Fin 13) (hv : v ∈ pts R) : v ∉ b ∧ d v = 1 := by
      obtain ⟨hvb, hvd⟩ := mem_filter.mp ((mem_orderedClass R S v).mp hv)
      exact ⟨(mem_sdiff.mp hvb).2,hvd⟩
    have hQ (v : Fin 13) (hv : v ∈ pts Q) : v ∉ b ∧ d v = 2 := by
      obtain ⟨hvb, hvd⟩ := mem_filter.mp ((mem_orderedClass Q S v).mp hv)
      exact ⟨(mem_sdiff.mp hvb).2,hvd⟩
    have hmB : (pts B).map (baseRow b d S) = (masks B).map (fun m => (7,m,2)) := by
      simp only [masks, List.map_map]
      apply List.map_congr_left
      intro v hv
      obtain ⟨hvb,hvd⟩ := hB v hv
      simp [baseRow,hvb,hvd]
    have hmR : (pts R).map (baseRow b d S) = (masks R).map (fun m => (10,m,4)) := by
      simp only [masks, List.map_map]
      apply List.map_congr_left
      intro v hv
      obtain ⟨hvb,hvd⟩ := hR v hv
      simp [baseRow,hvb,hvd]
    have hmQ : (pts Q).map (baseRow b d S) = (masks Q).map (fun m => (8,m,2)) := by
      simp only [masks, List.map_map]
      apply List.map_congr_left
      intro v hv
      obtain ⟨hvb,hvd⟩ := hQ v hv
      simp [baseRow,hvb,hvd]
    have hMA : (pts A).map (baseRow b d S) = List.replicate A.card (9,0,4) := by
      rw [← orderedClass_length A S, ← List.map_const]
      exact List.map_congr_left hmA
    have hMZ : (pts Z).map (baseRow b d S) = List.replicate Z.card (12,0,6) := by
      rw [← orderedClass_length Z S, ← List.map_const]
      exact List.map_congr_left hmZ
    have hm1 (Y : Finset (Fin 13)) (hY : ∀ v ∈ pts Y,
        (univ.filter fun i : Fin 6 => v ∈ S i).card = 1) :
        masks Y ∈ orderedFrom oneMasks 0 Y.card := by
      rw [← hlen Y]
      apply mem_orderedFrom _ _ _ _ (fun _ _ => Nat.zero_le _) (hord Y)
      intro m hm
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
      exact mask_mem_of_one S v (hY v hv)
    have hbs := hm1 B fun v hv => by
      obtain ⟨hvb,hvd⟩ := hB v hv
      have hh := hd v
      rw [if_pos hvb,hvd] at hh
      omega
    have hrs := hm1 R fun v hv => by
      obtain ⟨hvb,hvd⟩ := hR v hv
      simpa [hvb,hvd] using hd v
    have hqs : masks Q ∈ orderedFrom farTwoMasks 0 Q.card := by
      rw [← hlen Q]
      apply mem_orderedFrom _ _ _ _ (fun _ _ => Nat.zero_le _) (hord Q)
      intro m hm
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
      obtain ⟨hvb,hvd⟩ := hQ v hv
      exact mask_mem_of_two S v (by simpa [hvb,hvd] using hd v)
    change vs.map (baseRow b d S) ∈ rawProfiles Z.card A.card B.card R.card Q.card
    rw [he, List.map_append, List.map_append, List.map_append, List.map_append, hMA, hMZ, hmB, hmR, hmQ]
    have hmake : makeProfile A.card Z.card (masks B) (masks R) (masks Q) ∈
        rawProfiles Z.card A.card B.card R.card Q.card :=
      List.mem_flatMap.mpr ⟨_,hbs,List.mem_flatMap.mpr ⟨_,hrs,List.mem_flatMap.mpr ⟨_,hqs,by simp⟩⟩⟩
    simpa only [makeProfile,List.append_assoc] using hmake

end E19TwelveRealize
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
/- Merge two disjoint supports of a seven-color large-block coloring. -/

open Finset
open scoped Classical

namespace E19H3Case5Merge

def mergeLastTwo (c : Fin 7) : Fin 6 := ⟨min c.val 5, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

private theorem merge_collision :
    ∀ i j : Fin 7, mergeLastTwo i = mergeLastTwo j ↔
      i = j ∨ (i = 5 ∧ j = 6) ∨ (i = 6 ∧ j = 5) := by decide +kernel

private theorem merge_fiber :
    ∀ (i : Fin 7) (j : Fin 6), mergeLastTwo i = j ↔
      i = j.castSucc ∨ (j = 5 ∧ i = 6) := by decide +kernel

noncomputable def support {k : ℕ} (L3 : Finset (Finset (Fin 13)))
    (c : ↑L3 → Fin k) (i : Fin k) : Finset (Fin 13) :=
  (univ.filter fun A : ↑L3 => c A = i).biUnion (·.1)

theorem merge_proper (L3 : Finset (Finset (Fin 13))) (c : ↑L3 → Fin 7)
    (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hdis : Disjoint (support L3 c 5) (support L3 c 6)) :
    ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → mergeLastTwo (c A) ≠ mergeLastTwo (c B) := by
  intro A B hne hint heq
  obtain ⟨v, hv⟩ := hint
  obtain ⟨hvA, hvB⟩ := mem_inter.mp hv
  have hs (X : ↑L3) (i : Fin 7) (hi : c X = i) (hv : v ∈ X.1) : v ∈ support L3 c i :=
    mem_biUnion.mpr ⟨X, mem_filter.mpr ⟨mem_univ X, hi⟩, hv⟩
  rcases (merge_collision _ _).mp heq with h | ⟨hA, hB⟩ | ⟨hA, hB⟩
  · exact hc A B hne ⟨v, hv⟩ h
  · exact disjoint_left.mp hdis (hs A 5 hA hvA) (hs B 6 hB hvB)
  · exact disjoint_left.mp hdis (hs B 5 hB hvB) (hs A 6 hA hvA)

theorem support_merge (L3 : Finset (Finset (Fin 13))) (c : ↑L3 → Fin 7) (i : Fin 6) :
    support L3 (mergeLastTwo ∘ c) i =
      if i = 5 then support L3 c i.castSucc ∪ support L3 c 6 else support L3 c i.castSucc := by
  ext v
  by_cases hi : i = 5
  · rw [if_pos hi]
    simp only [support, mem_biUnion, mem_filter, mem_univ, true_and, Function.comp_apply,
      merge_fiber, hi, true_and, mem_union]
    constructor
    · rintro ⟨A, h | h, hv⟩
      · exact Or.inl ⟨A, h, hv⟩
      · exact Or.inr ⟨A, h, hv⟩
    · rintro (⟨A, h, hv⟩ | ⟨A, h, hv⟩)
      · exact ⟨A, Or.inl h, hv⟩
      · exact ⟨A, Or.inr h, hv⟩
  · simp [support, merge_fiber, hi]

theorem support_merge_size (L3 : Finset (Finset (Fin 13))) (c : ↑L3 → Fin 7)
    (hdis : Disjoint (support L3 c 5) (support L3 c 6)) (i : Fin 6) :
    (support L3 (mergeLastTwo ∘ c) i).card =
      (support L3 c i.castSucc).card + if i = 5 then (support L3 c 6).card else 0 := by
  rw [support_merge]
  by_cases hi : i = 5
  · subst i
    rw [if_pos rfl, if_pos rfl]
    change (support L3 c 5 ∪ support L3 c 6).card =
      (support L3 c 5).card + (support L3 c 6).card
    exact card_union_of_disjoint hdis
  · simp only [if_neg hi, Nat.add_zero]

end E19H3Case5Merge
end
section
/- Check and realize six-color or seven-color pair schedules. -/

open Finset
open scoped Classical
open E19H3Proof E19H3SmallCases E19H3SmallTables E19H3Case5Schedules
open E19H3Case5ScheduleBridge E19H3Case5WideSchedule E19H3Case5ManyWitness E19H3Case5Merge

namespace E19TwelveWitness

def nearRow (a : Nat) : Bool := (a == 9) || (a == 7)

def demand (six : Bool) (s i a : Nat) : Nat :=
  a - (if six then if nearRow a || s == i then 7 else 6
       else if nearRow a && s != i then 5 else 6)

def budget (six : Bool) (c : Nat) : Nat := if c < 5 then 6 else if six then 7 else 3

def permute (order mask : Nat) : Nat :=
  if order == 44790 then mask else permutedMask order mask

def validOrder (order : Nat) : Bool := (order == 44790) || orderValid order

private theorem order_id : ∀ i : Fin 6, orderAt 44790 i = i := by decide +kernel

private theorem bitOn_permute (order mask : Nat) (i : Fin 6) :
    bitOn (permute order mask) i.val = bitOn mask (orderAt order i).val := by
  unfold permute
  split
  · rename_i h
    rw [beq_iff_eq.mp h, order_id]
  · exact bitOn_permutedMask order mask i

private theorem order_of_validOrder (order : Nat) (h : validOrder order = true) :
    orderValid order = true := by
  simp only [validOrder, Bool.or_eq_true] at h
  rcases h with he | ho
  · rw [beq_iff_eq.mp he]
    decide
  · exact ho

def rows (six : Bool) (s order : Nat) (p : List Vertex) : List Vertex :=
  List.ofFn fun i : Fin p.length =>
    let (a,m,_) := p[i.val]
    (a, permute order (m ||| (if six && nearRow a then 32 else 0)),
       demand six s i.val a)

def witnessOK (six : Bool) (s order pack : Nat) (p : List Vertex) : Bool :=
  validOrder order &&
    checkFastRanks (budget six (orderDigit order 0)) (budget six (orderDigit order 1))
      (budget six (orderDigit order 2)) (budget six (orderDigit order 3))
      (budget six (orderDigit order 4)) (budget six (orderDigit order 5))
      (rows six s order p) (decode p.length pack)

set_option maxHeartbeats 1500000 in
theorem close_of_witness (L : Finset (Finset (Fin 13)))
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
    (h6 : support (L.filter fun a => 3 ≤ a.card) c 6 = b)
    (hcap : ∀ i : Fin 6, (support (L.filter fun a => 3 ≤ a.card) c i.castSucc).card ≤ budget false i.val)
    (six : Bool)
    (hdis : six = true → Disjoint b (support (L.filter fun a => 3 ≤ a.card) c 5))
    {r : ℕ} (vs : Fin r → Fin 13) (hinj : Function.Injective vs)
    (hlow : ∀ v, 7 ≤ available L b v → ∃ i, vs i = v)
    (hnear : ∀ i, nearRow (available L b (vs i)) = true ↔ vs i ∈ b)
    (s order pack : Nat)
    (demandBase : Fin r → Nat) (p : List Vertex)
    (hp : p = List.ofFn fun i => (available L b (vs i),
      maskOf (fun t : Fin 6 => support (L.filter fun a => 3 ≤ a.card) c t.castSucc) (vs i), demandBase i))
    (hcheck : witnessOK six s order pack p = true) :
    False := by
  let L3 := L.filter fun a => 3 ≤ a.card
  let S (i : Fin 7) := support L3 c i
  let R (i : Fin 6) := S i.castSucc
  let a (i : Fin r) := available L b (vs i)
  let xs := decode r pack
  obtain ⟨horder, hcheck⟩ := Bool.and_eq_true_iff.mp hcheck
  let P := Equiv.ofBijective (orderAt order) (Finite.injective_iff_bijective.mp (orderAt_injective order (order_of_validOrder order horder)))
  let sz (i : Fin 6) := budget six (P i).val
  have hoption : ∃ v : Fin 13, ∀ i, (vs i = v ↔ i.val = s) ∨
      ((six = true ↔ v ∈ b) ∧ s ≥ r) := by
    by_cases hs : s < r
    · let i : Fin r := ⟨s,hs⟩
      exact ⟨vs i, fun j => Or.inl ⟨fun he => congrArg Fin.val (hinj he),
        fun he => congrArg vs (Fin.ext he)⟩⟩
    · by_cases h : six = true
      · obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0 < b.card)
        exact ⟨v, fun _ => Or.inr ⟨⟨fun _ => hv, fun _ => h⟩, by omega⟩⟩
      · have hcard : 0 < (univ \ b).card := by
          rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hb4]
          decide
        obtain ⟨v,hv⟩ := card_pos.mp hcard
        exact ⟨v, fun _ => Or.inr ⟨⟨fun he => False.elim (h he),
          fun he => False.elim ((mem_sdiff.mp hv).2 he)⟩, by omega⟩⟩
  obtain ⟨v, hv⟩ := hoption
  have hnear0 (i : Fin r) : nearRow (a i) = decide (vs i ∈ b) := by
    by_cases hb' : vs i ∈ b
    · rw [decide_eq_true hb']
      exact (hnear i).mpr hb'
    · rw [decide_eq_false hb']
      exact Bool.eq_false_iff.mpr (fun he => hb' ((hnear i).mp he))
  have hdem (i : Fin r) :
      demand six s i.val (a i) =
        if six then neededSix L b v (vs i) else needed L b v (vs i) := by
    rcases hv i with he | ⟨hs,hsr⟩
    · have hi : s = i.val ↔ vs i = v := eq_comm.trans he.symm
      cases six <;> simp [demand, needed, neededSix, a, hnear0, hi, mem_insert, or_comm]
    · have hi : s ≠ i.val := by have := i.isLt; omega
      cases six
      · have hnv : v ∉ b := fun h => Bool.false_ne_true (hs.mpr h)
        by_cases h : vs i ∈ b
        · have hne : vs i ≠ v := fun he => hnv (he ▸ h)
          simp [demand, needed, a, hnear0, hi, h, hne]
        · simp [demand, needed, a, hnear0, hi, h]
      · have hvb : v ∈ b := hs.mp rfl
        have he : insert v b = b := insert_eq_of_mem hvb
        simp [demand, neededSix, a, hnear0, hi, he]
  let cmask (i : Fin r) := maskOf R (vs i) ||| (if six && nearRow (a i) then 32 else 0)
  let m (i : Fin r) := permute order (cmask i)
  have hr : rows six s order p = List.ofFn fun i => (a i, m i,
      if six then neededSix L b v (vs i) else needed L b v (vs i)) := by
    subst p
    simp only [rows, List.length_ofFn]
    congr 1
    funext i
    simp only [List.getElem_ofFn]
    change (a i, m i, demand six s i.val (a i)) = _
    rw [hdem]
  have hchecked : checkFastAll 6 (sz 0) (sz 1) (sz 2) (sz 3) (sz 4) (sz 5)
      (List.ofFn fun i => (a i, m i, if six then neededSix L b v (vs i) else needed L b v (vs i)))
      xs = true := by
    have h' := checkFastAll_of_ranks _ _ _ _ _ _ _ _ hcheck
    rw [hr, hp, List.length_ofFn] at h'
    exact h'
  have hmask (i : Fin r) (j : Fin 6) :
      bitOn (m i) j.val = true ↔ vs i ∈ R (P j) ∨
        (six = true ∧ P j = 5 ∧ vs i ∈ b) := by
    show bitOn (permute order (cmask i)) j.val = true ↔ _
    rw [bitOn_permute]
    have he (u : Nat) (t : Fin 6) : bitOn u t.val = u.testBit t.val := by
      unfold bitOn
      rw [Nat.testBit_eq_decide_div_mod_eq, pow2_eq_two_pow _ (by have := t.isLt; omega)]
      exact Bool.beq_eq_decide_eq _ _
    change bitOn (cmask i) (P j).val = true ↔ _
    rw [he]
    unfold cmask
    rw [Nat.testBit_or, ← he, bitOn_maskOf (by decide)]
    have h32 : (32 : Nat).testBit (P j).val = decide (P j = 5) := by
      generalize P j = k
      fin_cases k <;> decide
    by_cases hb' : vs i ∈ b <;> cases six <;>
      simp [hnear0, hb', h32, and_comm]
  have hS (A : ↑L3) : A.1 ⊆ S (c A) := fun x hx =>
    mem_biUnion.mpr ⟨A,mem_filter.mpr ⟨mem_univ _,rfl⟩,hx⟩
  cases hsix : six
  · have hm (i : Fin r) (j : Fin 6) :
        bitOn (m i) j.val = true ↔ vs i ∈ S ((P j).castSucc) := by
      simpa [hsix] using hmask i j
    have hv' (x : Fin 13) (hx : 0 < needed L b v x) : ∃ i, vs i = x := by
      apply hlow
      unfold needed at hx
      by_cases hb' : x ∈ b
      · change 7 ≤ 12 - 2 * ((L.filter fun a => 3 ≤ a.card).filter fun a => x ∈ a).card - (if x ∈ b then 1 else 0)
        rw [if_pos hb']
        unfold available at hx
        rw [if_pos hb'] at hx
        split_ifs at hx <;> omega
      · have hn : ¬ (x ∈ b ∧ x ≠ v) := fun h => hb' h.1
        rw [if_neg hn] at hx
        omega
    have hs (i : Fin 6) : (S ((P i).castSucc)).card ≤ sz i := by
      simpa [S, L3, sz, hsix] using hcap (P i)
    exact close_of_checked_schedule_all L hsize hlin hcov b hb hb4 hb3 hMcore c hc hc6
      P S hS (fun i => (P i).castSucc) (fun _ => rfl) sz hs
      v vs hinj hv' m hm xs (by simpa [hsix] using hchecked)
  · let S6 := support L3 (mergeLastTwo ∘ c)
    have hd : Disjoint (S 5) (S 6) := by
      change S 6 = b at h6
      rw [h6]
      exact (hdis hsix).symm
    have hS6 (A : ↑L3) : A.1 ⊆ S6 (mergeLastTwo (c A)) := fun x hx =>
      mem_biUnion.mpr ⟨A,mem_filter.mpr ⟨mem_univ _,rfl⟩,hx⟩
    have hm (i : Fin r) (j : Fin 6) : bitOn (m i) j.val = true ↔ vs i ∈ S6 (P j) := by
      rw [show S6 (P j) = _ from support_merge L3 c (P j)]
      by_cases hj : P j = 5 <;> simpa [hsix, hj, ← h6, R, S, mem_union] using hmask i j
    have hsz (i : Fin 6) : (S6 (P i)).card ≤ sz i := by
      rw [show (S6 (P i)).card = _ from support_merge_size L3 c hd (P i)]
      have hbnd := hcap (P i)
      by_cases h' : (P i).val < 5
      · have hn : P i ≠ 5 := fun he => by rw [he] at h'; exact (by decide : ¬ (5 : Fin 6).val < 5) h'
        simpa [budget, sz, hsix, h', hn] using hbnd
      · have he : P i = 5 := Fin.ext (by have := (P i).isLt; omega)
        have h6' : (support L3 c 6).card = 4 := by
          change (support (L.filter fun a => 3 ≤ a.card) c 6).card = 4
          rw [h6, hb4]
        rw [he] at hbnd ⊢
        simp only [if_pos rfl, h6']
        have hbnd' : (support L3 c 5).card ≤ 3 := hbnd
        simpa [sz, he, hsix, budget] using Nat.add_le_add_right hbnd' 4
    have hv' (x : Fin 13) (hx : 0 < neededSix L b v x) : ∃ i, vs i = x := by
      apply hlow
      unfold neededSix at hx
      split_ifs at hx <;> omega
    exact close_of_checked_six_schedule L hsize hlin hcov b hb hb4 hb3 hMcore
      (mergeLastTwo ∘ c) (merge_proper L3 c hc hd) S6 hS6 P sz hsz v vs hinj hv' m hm xs
      (by simpa [hsix] using hchecked)

end E19TwelveWitness
end
section
/- Exclude an isolated point together with a triple of degree-one points. -/

open Finset
open scoped Classical
open E19H3Bal6Engine

namespace E19TwelveIsolatedSingleton

set_option maxHeartbeats 1000000 in
theorem impossible (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (b : Finset (Fin 13)) (hb : b ∈ L) (hb4 : b.card = 4)
    (hb3 : ∀ a ∈ L, a ≠ b → a.card ≤ 3)
    (hcard : (L.filter fun a => 3 ≤ a.card).card = 12)
    (t : Finset (Fin 13)) (ht : t ∈ L) (ht3 : t.card = 3)
    (s : Fin 13) (hs : ((L.filter fun a => 3 ≤ a.card).filter fun a => s ∈ a).card = 0)
    (htd : ∀ v ∈ t, ((L.filter fun a => 3 ≤ a.card).filter fun a => v ∈ a).card = 1) : False := by
  let L3 := L.filter fun a => 3 ≤ a.card
  let D (v : Fin 13) := L3.filter fun a => v ∈ a
  let X := insert s t
  let W := univ \ X
  let R := L3.erase t
  have hbL3 : b ∈ L3 := mem_filter.mpr ⟨hb, by omega⟩
  have htL3 : t ∈ L3 := mem_filter.mpr ⟨ht, by omega⟩
  have hbt : b ≠ t := by
    intro he
    rw [he, ht3] at hb4
    omega
  have hbR : b ∈ R := mem_erase.mpr ⟨hbt,hbL3⟩
  have hnone : D s = ∅ := card_eq_zero.mp hs
  have hsing (v : Fin 13) (hv : v ∈ t) : D v = {t} := by
    obtain ⟨a, ha⟩ := card_eq_one.mp (htd v hv)
    have hmem : t ∈ D v := mem_filter.mpr ⟨htL3,hv⟩
    have he : t = a := mem_singleton.mp (ha ▸ hmem)
    exact ha.trans (congrArg singleton he.symm)
  have hst : s ∉ t := by
    intro hv
    exact notMem_empty t (hnone ▸ mem_filter.mpr ⟨htL3,hv⟩)
  have hX : X.card = 4 := by rw [card_insert_of_notMem hst, ht3]
  have hW : W.card = 9 := by
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hX]
  have hsub (A : Finset (Fin 13)) (hA : A ∈ R) : A ⊆ W := by
    intro v hv
    obtain ⟨hne,hA3⟩ := mem_erase.mp hA
    apply mem_sdiff.mpr
    refine ⟨mem_univ _, ?_⟩
    intro hx
    rcases mem_insert.mp hx with rfl | hvt
    · exact notMem_empty A (hnone ▸ mem_filter.mpr ⟨hA3,hv⟩)
    · exact hne (mem_singleton.mp (hsing v hvt ▸ mem_filter.mpr ⟨hA3,hv⟩))
  let P (A : Finset (Fin 13)) := A.powersetCard 2
  let U := R.biUnion P
  have hUP : U ⊆ W.powersetCard 2 := by
    intro e he
    obtain ⟨A,hA,he⟩ := mem_biUnion.mp he
    obtain ⟨hsub',he2⟩ := mem_powersetCard.mp he
    exact mem_powersetCard.mpr ⟨hsub'.trans (hsub A hA), he2⟩
  have hdis : (R : Set (Finset (Fin 13))).PairwiseDisjoint P := by
    intro A hA B hB hne
    refine disjoint_left.mpr fun e heA heB => ?_
    obtain ⟨h1,he2⟩ := mem_powersetCard.mp heA
    obtain ⟨h2,_⟩ := mem_powersetCard.mp heB
    have hle := (card_le_card (subset_inter h1 h2)).trans
      (hlin A (mem_filter.mp (mem_erase.mp hA).2).1 B (mem_filter.mp (mem_erase.mp hB).2).1 hne)
    omega
  have hU : U.card = 36 := by
    rw [show U = R.biUnion P from rfl, card_biUnion hdis]
    simp_rw [show ∀ A : Finset (Fin 13), (P A).card = A.card.choose 2 from fun A => card_powersetCard 2 A]
    rw [← add_sum_erase R (fun A => A.card.choose 2) hbR, hb4]
    have hconst : ∑ A ∈ R.erase b, A.card.choose 2 = ∑ _A ∈ R.erase b, 3 := by
      apply sum_congr rfl
      intro A hA
      obtain ⟨hne,hAR⟩ := mem_erase.mp hA
      obtain ⟨_,hA3⟩ := mem_erase.mp hAR
      obtain ⟨hAL,hge⟩ := mem_filter.mp hA3
      rw [show A.card = 3 by have := hb3 A hAL hne; omega]
      decide
    rw [hconst, sum_const, smul_eq_mul, card_erase_of_mem hbR]
    change Nat.choose 4 2 + (L3.erase t).card.pred * 3 = 36
    rw [card_erase_of_mem htL3, show L3.card = 12 from hcard]
    decide
  have hPU : U = W.powersetCard 2 := by
    apply eq_of_subset_of_card_le hUP
    rw [hU, card_powersetCard, hW]
    decide
  have hnoPair (e : Finset (Fin 13)) (he : e ∈ L) (he2 : e.card = 2) : ¬ e ⊆ W := by
    intro heW
    obtain ⟨A,hA,heA⟩ := mem_biUnion.mp (hPU.symm ▸ mem_powersetCard.mpr ⟨heW,he2⟩)
    have hA3 := (mem_filter.mp (mem_erase.mp hA).2).2
    have hne : e ≠ A := by
      intro heq
      rw [← heq, he2] at hA3
      omega
    have hle := hlin e he A (mem_filter.mp (mem_erase.mp hA).2).1 hne
    rw [inter_eq_left.mpr (mem_powersetCard.mp heA).1, he2] at hle
    omega
  obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0 < b.card)
  have hvW : v ∈ W := hsub b hbR hv
  have hvX : v ∉ X := (mem_sdiff.mp hvW).2
  let F := L.filter fun e => e.card = 2 ∧ v ∈ e
  let f (e : Finset (Fin 13)) := e.erase v
  have hUF : F.biUnion f = X := by
    ext w
    constructor
    · intro hw
      obtain ⟨e,he,hwe⟩ := mem_biUnion.mp hw
      obtain ⟨heL,he2,hve⟩ := mem_filter.mp he
      obtain ⟨hwv,hwe⟩ := mem_erase.mp hwe
      have heq : {v,w} = e := by
        apply eq_of_subset_of_card_le (insert_subset hve (singleton_subset_iff.mpr hwe))
        rw [he2, card_pair hwv.symm]
      by_contra hwX
      have hwW : w ∈ W := mem_sdiff.mpr ⟨mem_univ _, hwX⟩
      exact hnoPair e heL he2 (heq ▸ insert_subset hvW (singleton_subset_iff.mpr hwW))
    · intro hw
      have hne : v ≠ w := fun he => hvX (he ▸ hw)
      obtain ⟨e,he,hve,hwe⟩ := hcov v w hne
      have he2 : e.card = 2 := by
        have hl := hsize e he
        by_contra hn
        have he3 : e ∈ L3 := mem_filter.mpr ⟨he, by omega⟩
        rcases mem_insert.mp hw with rfl | hw
        · exact notMem_empty e (hnone ▸ mem_filter.mpr ⟨he3,hwe⟩)
        · have het : e = t := mem_singleton.mp (hsing w hw ▸ mem_filter.mpr ⟨he3,hwe⟩)
          exact hvX (mem_insert_of_mem (het ▸ hve))
      exact mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨he,he2,hve⟩, mem_erase.mpr ⟨hne.symm,hwe⟩⟩
  have hdisF : (F : Set (Finset (Fin 13))).PairwiseDisjoint f := by
    intro e he a ha hne
    refine disjoint_left.mpr fun w hw hwa => ?_
    obtain ⟨heL,_,hve⟩ := mem_filter.mp he
    obtain ⟨haL,_,hva⟩ := mem_filter.mp ha
    obtain ⟨hwv,hwe⟩ := mem_erase.mp hw
    have hs : ({v,w} : Finset (Fin 13)) ⊆ e ∩ a :=
      insert_subset (mem_inter.mpr ⟨hve,hva⟩) (singleton_subset_iff.mpr
        (mem_inter.mpr ⟨hwe,(mem_erase.mp hwa).2⟩))
    have hh := (card_le_card hs).trans (hlin e heL a haL hne)
    rw [card_pair hwv.symm] at hh
    omega
  have hF4 : F.card = 4 := by
    have hc := card_biUnion hdisF
    rw [hUF, hX] at hc
    have hsum : ∑ e ∈ F, (f e).card = ∑ _e ∈ F, 1 := by
      apply sum_congr rfl
      intro e he
      obtain ⟨_,he2,hve⟩ := mem_filter.mp he
      rw [show f e = e.erase v from rfl, card_erase_of_mem hve, he2]
    rw [hsum,sum_const,smul_eq_mul,mul_one] at hc
    exact hc.symm
  have hdeg := deg_eq_12_n4_one L hsize hlin hcov b hb hb4 hb3 v
  change F.card + 2 * (D v).card + (if v ∈ b then 1 else 0) = 12 at hdeg
  rw [hF4, if_pos hv] at hdeg
  omega

end E19TwelveIsolatedSingleton
end
section
/- Apply checked numerical schedules to a twelve-block coloring. -/

open Finset
open scoped Classical
open E19H3Bal6Engine E19H3Proof E19H3SmallTables E19H3SmallCases
open E19H3Case5Schedules E19H3Case5ScheduleBridge E19H3Case5Rows E19H3Case5Incidence
open E19H3Case5Merge E19TwelveProfiles E19TwelveColor E19TwelveGeometry E19TwelveWitness

namespace E19TwelveClose

set_option maxHeartbeats 2000000 in
theorem close_given_tables : ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  let d := fun v => (L3.filter fun b => v ∈ b).card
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
  L3.card = 12 →
  ∀ b ∈ L, b.card = 4 → (∀ A ∈ L, A ≠ b → A.card ≤ 3) →
  ∀ (c : ↑(L3.erase b) → Fin 6),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) →
    (∀ i : Fin 6, (Finset.univ.filter fun A : ↑(L3.erase b) => c A = i).card =
       if i.val < 5 then 2 else 1) →
  ∀ (t : ↑(L3.erase b)), c t = 5 →
  ∀ meet : Bool, (meet = false → Disjoint b t.1) →
  (∀ p ∈ rawProfiles (((univ \ b).filter fun v => d v = 0).card)
      ((b.filter fun v => d v = 1).card) ((b.filter fun v => d v = 2).card)
      (((univ \ b).filter fun v => d v = 1).card) (((univ \ b).filter fun v => d v = 2).card),
    fits meet p = true → isolatedSingleton p = true ∨
      ∃ (six : Bool) (s order pack : Nat), (six = true → meet = false) ∧
        witnessOK six s order pack p = true) → False := by
  intro L L3 d hsize hlin hcov hMcore hcard b hb hb4 hb3 c hc hsz t ht meet hdis lookup
  let T := L3.erase b
  let av := available L b
  have hbL3 : b ∈ L3 := mem_filter.mpr ⟨hb, by omega⟩
  have hthree (A : Finset (Fin 13)) (hA : A ∈ T) : A.card = 3 := by
    obtain ⟨hne,hA3⟩ := mem_erase.mp hA
    obtain ⟨hAL,hle⟩ := mem_filter.mp hA3
    exact le_antisymm (hb3 A hAL hne) hle
  have hTsub : T ⊆ L := (erase_subset _ _).trans (filter_subset _ _)
  obtain ⟨c, hc, hsz, ht, horder⟩ := ordered_color T av c hc hsz t ht
  let S (i : Fin 6) := (univ.filter fun A : ↑T => c A = i).biUnion (·.1)
  obtain ⟨hsizeS, htS, hpair⟩ := support_geometry L T hTsub hthree hlin c hc hsz t ht
  change S 5 = t.1 at htS
  obtain ⟨C, hC, hCb, h6, hS⟩ := lift_color L3 b hbL3 c hc
  have hsupport (i : Fin 6) : support L3 C i.castSucc = S i := hS i
  have hd (v : Fin 13) : (univ.filter fun t : Fin 6 => v ∈ S t).card +
      (if v ∈ b then 1 else 0) = d v := by
    have he := regular_color_count L3 C hC b v h6
    change ((univ.filter fun i : Fin 6 => v ∈ support L3 C i.castSucc).card +
      (if v ∈ b then 1 else 0) = d v) at he
    simpa only [hsupport] using he
  obtain ⟨ps, hnd, hps, hp⟩ := E19TwelveRealize.realize b d S hd
  let vs : Fin ps.length → Fin 13 := fun i => ps[i.val]
  have hvs : List.ofFn vs = ps := List.ofFn_getElem
  have hinj : Function.Injective vs := List.nodup_ofFn.mp (hvs.symm ▸ hnd)
  have hlow (v : Fin 13) (hv : 7 ≤ av v) : ∃ i, vs i = v := by
    have hv' : d v ≤ 2 := by
      change 7 ≤ 12-2*d v-(if v ∈ b then 1 else 0) at hv
      split_ifs at hv <;> omega
    exact List.mem_ofFn.mp (hvs.symm ▸ (hps v).mpr hv')
  have hav (i : Fin ps.length) : av (vs i) = 9 ∨ av (vs i) = 7 ↔ vs i ∈ b := by
    let v := vs i
    have hmem : v ∈ ps := List.getElem_mem i.isLt
    have hd2 := (hps v).mp hmem
    change 12-2*d v-(if v ∈ b then 1 else 0) = 9 ∨
      12-2*d v-(if v ∈ b then 1 else 0) = 7 ↔ v ∈ b
    by_cases hv : v ∈ b
    · have hh := hd v
      rw [if_pos hv] at hh
      simp [hv]
      omega
    · simp [hv]
      omega
  have hnear (i : Fin 6) : (b ∩ S i).card ≤ if i.val < 5 then 2 else if meet then 1 else 0 := by
    by_cases hi : i.val < 5
    · rw [if_pos hi]
      let F := univ.filter fun A : ↑T => c A = i
      have he : b ∩ S i = F.biUnion (fun A => b ∩ A.1) := by
        ext v
        simp only [S,F,mem_inter,mem_biUnion]
        tauto
      rw [he]
      have hh := card_biUnion_le_card_mul F (fun A => b ∩ A.1) 1
        (fun A _ => hlin b hb A.1 (hTsub A.2) (mem_erase.mp A.2).1.symm)
      rw [show F.card = E19TwelveColor.colorCount i from hsz i] at hh
      simpa [E19TwelveColor.colorCount,hi] using hh
    · have he : i = 5 := Fin.ext (by have := i.isLt; omega)
      subst i
      rw [htS, if_neg (by decide)]
      cases h : meet
      · simp [disjoint_iff_inter_eq_empty.mp (hdis h)]
      · simpa using hlin b hb t.1 (hTsub t.2) (mem_erase.mp t.2).1.symm
  let D (i : Fin ps.length) := av (vs i) - (if vs i ∈ b then 5 else 6)
  let p := ps.map (baseRow b d S)
  have he : p = List.ofFn fun i => (av (vs i), maskOf S (vs i), D i) := by
    change ps.map (baseRow b d S) = List.ofFn (baseRow b d S ∘ vs)
    rw [← List.map_ofFn, hvs]
  have hf : fits meet p = true := by
    rw [he]
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨fits_regular_of_points vs hinj S av D hlow horder,
        fits_single_of_points vs hinj S (av ∘ vs) D b meet hav hsizeS hnear⟩,
      fitsPairGeometry_of_points S vs hinj (av ∘ vs) D hsizeS hpair⟩
  rcases lookup p hp hf with hiso | ⟨six,s,order,pack,hsix,hcheck⟩
  · obtain ⟨hs0,ht1⟩ := Bool.and_eq_true_iff.mp hiso
    obtain ⟨row,hrow,h12⟩ := List.any_eq_true.mp hs0
    rw [he] at hrow
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hrow
    have hs : d (vs i) = 0 := by
      change (av (vs i) == 12) = true at h12
      have h12 := beq_iff_eq.mp h12
      change 12-2*d (vs i)-(if vs i ∈ b then 1 else 0) = 12 at h12
      split_ifs at h12 <;> omega
    let V := ps.toFinset
    have hV : (List.ofFn vs).toFinset = V := by rw [hvs]
    have hcnt :
        (p.countP fun (a,m,_) => (a == 10) && bOn m 5) =
        (V.filter fun v => v ∈ t.1 ∧ d v = 1).card := by
      rw [he, ← hV, (List.nodup_ofFn.mpr hinj).card_eq_countP]
      have hfun : (List.ofFn fun i => (av (vs i), maskOf S (vs i), D i)).map
          (fun (a,m,_) => (a == 10) && bOn m 5) =
          (List.ofFn vs).map (fun v => decide (v ∈ t.1 ∧ d v = 1)) := by
        rw [List.map_ofFn,List.map_ofFn]
        congr 1
        funext j
        have hbit : bOn (maskOf S (vs j)) 5 = decide (vs j ∈ t.1) := by
          rw [bOn_eq_bitOn]
          change bitOn (maskOf S (vs j)) (5 : Fin 6).val = _
          rw [bitOn_maskOf (by decide), htS]
        simp only [Function.comp_apply,hbit,Bool.beq_eq_decide_eq,← Bool.decide_and]
        apply Bool.decide_congr
        rw [E19H3Case5ProfileOrder.available_ten_iff]
        constructor
        · tauto
        · rintro ⟨hvt,hvd⟩
          have hh := hd (vs j)
          have hp' : 0 < (univ.filter fun k : Fin 6 => vs j ∈ S k).card :=
            card_pos.mpr ⟨5,mem_filter.mpr ⟨mem_univ _,htS.symm ▸ hvt⟩⟩
          refine ⟨⟨fun hvb => ?_,hvd⟩,hvt⟩
          rw [if_pos hvb,hvd] at hh
          omega
      simpa only [List.countP_map, Function.comp_def, id_eq] using congrArg (List.countP id) hfun
    have ht3 := hthree t.1 t.2
    have hfull : V.filter (fun v => v ∈ t.1 ∧ d v = 1) = t.1 :=
      eq_of_subset_of_card_le (fun v hv => (mem_filter.mp hv).2.1)
        (by rw [← hcnt, beq_iff_eq.mp ht1, ht3])
    exact E19TwelveIsolatedSingleton.impossible L hsize hlin hcov b hb hb4 hb3 hcard t.1
      (hTsub t.2) ht3 (vs i) hs (fun v hv => (mem_filter.mp (hfull.symm ▸ hv)).2.2)
  · have hcap (i : Fin 6) : (support L3 C i.castSucc).card ≤ budget false i.val := by
      rw [hsupport, hsizeS]
      simp [E19TwelveColor.colorSize,budget]
    have hmerge (hs : six = true) : Disjoint b (support L3 C 5) := by
      change Disjoint b (support L3 C ((5 : Fin 6).castSucc))
      rw [hsupport, htS]
      exact hdis (hsix hs)
    apply close_of_witness L hsize hlin hcov b hb hb4 hb3 hMcore C hC
      (fun A h => (hCb A).mp h) h6 hcap six hmerge vs hinj hlow
      (fun i => by simpa [nearRow] using hav i) s order pack D p _ hcheck
    change p = List.ofFn (fun i => (av (vs i),
      maskOf (fun j : Fin 6 => support L3 C j.castSucc) (vs i), D i))
    rw [show (fun j : Fin 6 => support L3 C j.castSucc) = S from funext hsupport]
    exact he

end E19TwelveClose
end
section
/- Exclude meeting-singleton profiles that exceed outside support capacity. -/

open Finset
open scoped Classical
open E19H3Proof

namespace E19TwelveMeetingGeometry

theorem singletonOutside (b t : Finset (Fin 13)) (ht : t.card = 3)
    (hmeet : ¬ Disjoint b t) :
    (t \ b).card ≤ 2 := by
  obtain ⟨v,hvb,hvt⟩ := not_disjoint_iff.mp hmeet
  have hsub : t \ b ⊆ t.erase v := by
    intro x hx
    obtain ⟨hxt,hxb⟩ := mem_sdiff.mp hx
    exact mem_erase.mpr ⟨fun h => hxb (h.symm ▸ hvb),hxt⟩
  exact (card_le_card hsub).trans (by rw [card_erase_of_mem hvt,ht])

theorem sevenOutsideMeet (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcard : (L.filter fun a => 3 ≤ a.card).card = 12)
    (b : Finset (Fin 13)) (hb : b ∈ L) (hb4 : b.card = 4)
    (hb3 : ∀ a ∈ L, a ≠ b → a.card ≤ 3)
    (h4 : ∀ v : Fin 13, ((L.filter fun a => 3 ≤ a.card).filter fun a => v ∈ a).card ≤ 4)
    (hq : ((univ \ b).filter fun v =>
      ((L.filter fun a => 3 ≤ a.card).filter fun a => v ∈ a).card = 2).card = 7) :
    ∀ A ∈ (L.filter fun a => 3 ≤ a.card).erase b, ¬ Disjoint b A := by
  let L3 := L.filter fun a => 3 ≤ a.card
  let T := L3.erase b
  let d (v : Fin 13) := (L3.filter fun A => v ∈ A).card
  let Q := (univ \ b).filter fun v => d v = 2
  have hbL3 : b ∈ L3 := mem_filter.mpr ⟨hb,by omega⟩
  have hT : T.card = 11 := by
    rw [show T = L3.erase b from rfl,card_erase_of_mem hbL3,hcard]
  have htotal := sum_deficit_n4_one L b hb hb4 hb3 h4
  change (∑ v : Fin 13, (4-d v)) = 48-3*T.card at htotal
  rw [hT] at htotal
  have hsplit := sum_sdiff (subset_univ b) (f := fun v => 4-d v)
  have hqle := sum_le_sum_of_subset (f := fun v => 4-d v)
    (show Q ⊆ univ \ b from filter_subset _ _)
  have hqsum : ∑ v ∈ Q, (4-d v) = 14 := by
    trans ∑ _v ∈ Q, 2
    · apply sum_congr rfl
      intro v hv
      rw [(mem_filter.mp hv).2]
    · rw [sum_const,smul_eq_mul,show Q.card = 7 from hq]
  rw [hqsum] at hqle
  have hbeg := b1_deficit_ge L hlin b hb hb4 h4 (by change T.card ≤ 12; omega)
  change (T.filter fun A => Disjoint b A).card + (12-T.card) ≤
    ∑ v ∈ b, (4-d v) at hbeg
  intro A hA hd
  have hpos : 0 < (T.filter fun A => Disjoint b A).card := card_pos.mpr
    ⟨A,mem_filter.mpr ⟨hA,hd⟩⟩
  omega

theorem outsideDeficitMeet (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcard : (L.filter fun a => 3 ≤ a.card).card = 12)
    (b : Finset (Fin 13)) (hb : b ∈ L) (hb4 : b.card = 4)
    (hb3 : ∀ a ∈ L, a ≠ b → a.card ≤ 3)
    (h4 : ∀ v : Fin 13, ((L.filter fun a => 3 ≤ a.card).filter fun a => v ∈ a).card ≤ 4)
    (hout : 14 ≤ ∑ v ∈ ((univ : Finset (Fin 13)) \ b),
      (4 - ((L.filter fun a => 3 ≤ a.card).filter fun a => v ∈ a).card)) :
    ∀ A ∈ (L.filter fun a => 3 ≤ a.card).erase b, ¬ Disjoint b A := by
  let L3 := L.filter fun a => 3 ≤ a.card
  let T := L3.erase b
  let d (v : Fin 13) := (L3.filter fun A => v ∈ A).card
  have hbL3 : b ∈ L3 := mem_filter.mpr ⟨hb,by omega⟩
  have hT : T.card = 11 := by
    rw [show T = L3.erase b from rfl,card_erase_of_mem hbL3,hcard]
  have htotal := sum_deficit_n4_one L b hb hb4 hb3 h4
  change (∑ v : Fin 13, (4-d v)) = 48-3*T.card at htotal
  rw [hT] at htotal
  have hsplit := sum_sdiff (subset_univ b) (f := fun v => 4-d v)
  change 14 ≤ ∑ v ∈ ((univ : Finset (Fin 13)) \ b), (4-d v) at hout
  have hbeg := b1_deficit_ge L hlin b hb hb4 h4 (by change T.card ≤ 12; omega)
  change (T.filter fun A => Disjoint b A).card + (12-T.card) ≤
    ∑ v ∈ b, (4-d v) at hbeg
  intro A hA hd
  have hpos : 0 < (T.filter fun A => Disjoint b A).card := card_pos.mpr
    ⟨A,mem_filter.mpr ⟨hA,hd⟩⟩
  omega

theorem pairedOutside (T : Finset (Finset (Fin 13))) (b : Finset (Fin 13))
    (hT : ∀ A ∈ T, A.card = 3 ∧ ¬ Disjoint b A) :
    ((T.biUnion id) \ b).card ≤ 2*T.card := by
  have he : (T.biUnion id) \ b = T.biUnion (fun A => A \ b) := by
    ext v
    simp only [mem_sdiff,mem_biUnion,id_eq]
    tauto
  rw [he, Nat.mul_comm]
  apply card_biUnion_le_card_mul
  intro A hA
  obtain ⟨hA3,hmeet⟩ := hT A hA
  exact singletonOutside b A hA3 hmeet

end E19TwelveMeetingGeometry
end
section
/- A meeting singleton can contain at most two observed outside points. -/

open Finset
open scoped Classical
open E19H3Proof E19H3SmallCases E19H3SmallTables E19H3Case5Schedules
open E19TwelveGeometry E19TwelveMeetingGeometry

namespace E19TwelveMeetingFit

def fitsMeet (p : List Vertex) : Bool :=
  fits true p &&
    Nat.ble (p.countP fun (a,m,_) => !((a == 9) || (a == 7)) && bOn m 5) 2

set_option maxHeartbeats 700000 in
theorem fits_meet_of_points {r : Nat} (b t : Finset (Fin 13))
    (S : Fin 6 → Finset (Fin 13)) (vs : Fin r → Fin 13) (hinj : Function.Injective vs)
    (a d : Fin r → Nat) (hnear : ∀ i, a i = 9 ∨ a i = 7 ↔ vs i ∈ b)
    (ht : S 5 = t) (ht3 : t.card = 3) (hmeet : ¬ Disjoint b t)
    (hfit : fits true (List.ofFn fun i => (a i,maskOf S (vs i),d i)) = true) :
    fitsMeet (List.ofFn fun i => (a i,maskOf S (vs i),d i)) = true := by
  refine Bool.and_eq_true_iff.mpr ⟨hfit,Nat.ble_eq.mpr ?_⟩
  let V := (List.ofFn vs).toFinset
  have hc : (List.ofFn fun i => (a i,maskOf S (vs i),d i)).countP
      (fun (n,m,_) => !((n == 9) || (n == 7)) && bOn m 5) =
        (V.filter fun v => v ∈ t \ b).card := by
    rw [show V = (List.ofFn vs).toFinset from rfl,(List.nodup_ofFn.mpr hinj).card_eq_countP]
    have hm : (List.ofFn (fun i => (a i,maskOf S (vs i),d i))).map
        (fun (n,m,_) => !((n == 9) || (n == 7)) && bOn m 5) =
        (List.ofFn vs).map (fun v => decide (v ∈ t \ b)) := by
      rw [List.map_ofFn,List.map_ofFn]
      congr 1
      funext i
      have hbit : bOn (maskOf S (vs i)) 5 = decide (vs i ∈ t) := by
        rw [bOn_eq_bitOn]
        exact (bitOn_maskOf (by decide) S (vs i) 5).trans (by rw [ht])
      simp only [Function.comp_apply,hbit,Bool.beq_eq_decide_eq,← Bool.decide_or,hnear i,
        mem_sdiff]
      by_cases hv : vs i ∈ b <;> simp [hv]
    simpa only [List.countP_map,Function.comp_def,id_eq] using congrArg (List.countP id) hm
  rw [hc]
  exact (card_le_card (fun _ h => (mem_filter.mp h).2)).trans (singletonOutside b t ht3 hmeet)

end E19TwelveMeetingFit
end
section
/- Use direct incidence counts for the finite meeting-profile checks. -/

open E19H3Proof E19H3SmallTables E19H3SmallCases E19H3Case5Schedules
open E19H3Case5ProfileGeometry E19H3Case5ProfileOrder
open E19TwelveGeometry E19TwelveMeetingFit

namespace E19TwelveMeetingFast

theorem bOn_eq_testBit (m i : Nat) (hi : i ≤ 6) : bOn m i = m.testBit i := by
  rw [bOn_eq_bitOn,bitOn,pow2_eq_two_pow i hi,← Nat.shiftRight_eq_div_pow,
    Bool.beq_eq_decide_eq,Nat.decide_shiftRight_mod_two_eq_one]

def countSide (p : List Vertex) (i : Nat) (which : Nat → Bool) : Nat :=
  p.countP fun (a,m,_) => which a && m.testBit i

def rowKeyFast (p : List Vertex) (i : Nat) : Nat :=
  256 * countSide p i (· == 10) + 16 * countSide p i (· == 7) + countSide p i (· == 8)

def fitsOrderFast (p : List Vertex) : Bool :=
  (List.range 4).all fun i => Nat.ble (rowKeyFast p i) (rowKeyFast p (i+1))

def fitsSingleFast (p : List Vertex) : Bool :=
  (List.range 6).all fun i =>
    let n := p.countP (fun (_,m,_) => m.testBit i)
    let near := countSide p i (fun a => a == 9 || a == 7)
    Nat.ble n (sizeAt i) && Nat.ble (sizeAt i) (n + (13-p.length)) &&
      Nat.ble near (if i < 5 then 2 else 1)

def fitsPairFast (p : List Vertex) : Bool :=
  (List.range 6).all fun i =>
    (List.range 6).all fun j =>
      if i < j then
        let cap := countAt i * countAt j
        Nat.ble (p.countP (fun (_,m,_) => m.testBit i && m.testBit j)) cap &&
          Nat.ble (sizeAt i + sizeAt j)
            (p.countP (fun (_,m,_) => m.testBit i || m.testBit j) + (13-p.length) + cap)
      else true

def fitsFast (p : List Vertex) : Bool :=
  fitsOrderFast p && fitsSingleFast p && fitsPairFast p &&
    Nat.ble (countSide p 5 (fun a => !(a == 9 || a == 7))) 2

theorem fits_eq (p : List Vertex) : fitsMeet p = fitsFast p := by
  unfold fitsMeet fits fitsFast fitsRegularOrder fitsOrderFast
    fitsSingleGeometry fitsSingleFast E19TwelveGeometry.fitsPairGeometry fitsPairFast
  rw [show List.range 4 = [0,1,2,3] from rfl, show List.range 6 = [0,1,2,3,4,5] from rfl]
  simp only [List.all_cons,List.all_nil,Bool.and_true,rowKey,rowKeyFast,countSide,if_true,
    common_columns,joined_columns,show (0+1 : Nat) = 1 from rfl,
    show (1+1 : Nat) = 2 from rfl,show (2+1 : Nat) = 3 from rfl,
    show (3+1 : Nat) = 4 from rfl,
    bOn_eq_testBit _ 0 (by decide),bOn_eq_testBit _ 1 (by decide),
    bOn_eq_testBit _ 2 (by decide),bOn_eq_testBit _ 3 (by decide),
    bOn_eq_testBit _ 4 (by decide),bOn_eq_testBit _ 5 (by decide)]

end E19TwelveMeetingFast
end
section
/- Skip partial profiles whose paired-color order cannot be completed. -/

open E19H3SmallTables E19H3Case5Schedules E19H3Case5ProfileOrder E19H3Case5TightOne
open E19TwelveProfiles E19TwelveGeometry E19TwelveMeetingFit E19TwelveMeetingFast

namespace E19TwelveMeetingTrim

def partialFits (p : List Vertex) (q : Nat) : Bool :=
  (List.range 4).all fun i => Nat.ble (rowKey p i) (rowKey p (i+1) + q)

theorem key_extend (a z : Nat) (bs rs qs : List Nat) (i : Nat) :
    rowKey (makeProfile a z bs rs qs) i =
      rowKey (makeProfile a z bs rs []) i + qs.countP (fun m => bOn m i) := by
  have he : makeProfile a z bs rs qs = makeProfile a z bs rs [] ++ qs.map (fun m => (8,m,2)) := by
    simp [makeProfile]
  rw [he]
  simp only [rowKey,List.countP_append,List.countP_map,Function.comp_def,Nat.reduceBEq,
    Bool.false_and,Bool.true_and,List.countP_false,Function.const_apply,add_zero,add_assoc]

theorem partial_of_full (a z : Nat) (bs rs qs : List Nat)
    (h : fitsMeet (makeProfile a z bs rs qs) = true) :
    partialFits (makeProfile a z bs rs []) qs.length = true := by
  have hfit : fits true (makeProfile a z bs rs qs) = true := (Bool.and_eq_true_iff.mp h).1
  have horder : fitsRegularOrder (makeProfile a z bs rs qs) = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hfit).1).1
  apply List.all_eq_true.mpr
  intro i hi
  have hh := Nat.ble_eq.mp (List.all_eq_true.mp horder i hi)
  rw [key_extend a z bs rs qs i,key_extend a z bs rs qs (i+1)] at hh
  have hl := List.countP_le_length (p := fun m => bOn m (i+1)) (l := qs)
  exact Nat.ble_eq.mpr (by omega)

def raw (z a b r : Nat) (Q : List (List Nat)) : List (List Vertex) := do
  let bs ← orderedFrom oneMasks 0 b
  let rs ← orderedFrom oneMasks 0 r
  let qs ← Q
  pure (makeProfile a z bs rs qs)

private theorem flat_single {α β : Type} (f : α → β) (L : List α) :
    L.flatMap (fun x => [f x]) = L.map f :=
  List.flatMap_pure_eq_map f L

def trimmed (z a b r q : Nat) (Q : List (List Nat)) : List (List Vertex) :=
  (orderedFrom oneMasks 0 b).flatMap fun bs =>
    (orderedFrom oneMasks 0 r).flatMap fun rs =>
      if partialFits (makeProfile a z bs rs []) q then
        (Q.map (makeProfile a z bs rs)).filter fitsFast
      else []

theorem trimmed_eq (z a b r q : Nat) (Q : List (List Nat)) (hQ : ∀ qs ∈ Q, qs.length = q) :
    (raw z a b r Q).filter fitsMeet = trimmed z a b r q Q := by
  unfold raw trimmed
  simp only [List.bind_eq_flatMap,List.pure_def,flat_single,List.filter_flatMap]
  apply List.flatMap_congr
  intro bs _
  apply List.flatMap_congr
  intro rs _
  by_cases h : partialFits (makeProfile a z bs rs []) q = true
  · simp only [if_pos h,show fitsMeet = fitsFast from funext fits_eq]
  · rw [if_neg h]
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p hp
    obtain ⟨hp,hf⟩ := List.mem_filter.mp hp
    obtain ⟨qs,hqs,rfl⟩ := List.mem_map.mp hp
    exact h ((hQ qs hqs) ▸ partial_of_full a z bs rs qs hf)

theorem ordered_length (ms : List Nat) (lo n : Nat) {xs : List Nat}
    (hx : xs ∈ orderedFrom ms lo n) : xs.length = n := by
  induction n generalizing lo xs with
  | zero =>
    simp only [orderedFrom,List.mem_singleton] at hx
    simp [hx]
  | succ n ih =>
    obtain ⟨m,_,hm⟩ := List.mem_flatMap.mp hx
    obtain ⟨ys,hys,rfl⟩ := List.mem_map.mp hm
    simp [ih m hys]

theorem raw_trim (z a b r q : Nat) :
    (rawProfiles z a b r q).filter fitsMeet =
      trimmed z a b r q (orderedFrom farTwoMasks 0 q) :=
  trimmed_eq _ _ _ _ _ _ (fun _ => ordered_length _ _ _)

theorem prefix_trim (z a b r q m : Nat) :
    (rawPrefixProfiles z a b r q m).filter fitsMeet =
      trimmed z a b r (q+1) ((orderedFrom farTwoMasks m q).map (m :: ·)) := by
  have he : rawPrefixProfiles z a b r q m =
      raw z a b r ((orderedFrom farTwoMasks m q).map (m :: ·)) := by
    simp [rawPrefixProfiles,raw,List.map_map,Function.comp_def,flat_single]
  rw [he]
  apply trimmed_eq
  intro L hL
  obtain ⟨ys,hys,rfl⟩ := List.mem_map.mp hL
  simp [ordered_length _ _ _ hys]

end E19TwelveMeetingTrim
end
section
/- Skip impossible column orders in the disjoint twelve-block profile tables. -/

open E19H3SmallTables E19H3Case5Schedules E19H3Case5ProfileOrder E19H3Case5TightOne
open E19TwelveProfiles E19TwelveGeometry E19TwelveMeetingFast E19TwelveMeetingTrim

namespace E19TwelveDisjointTrim

def fitsSingleFast (p : List Vertex) : Bool :=
  (List.range 6).all fun i =>
    let n := p.countP (fun (_,m,_) => m.testBit i)
    let near := countSide p i (fun a => a == 9 || a == 7)
    Nat.ble n (sizeAt i) && Nat.ble (sizeAt i) (n + (13-p.length)) &&
      Nat.ble near (if i < 5 then 2 else 0)

def fitsFast (p : List Vertex) : Bool :=
  fitsOrderFast p && fitsSingleFast p && fitsPairFast p

theorem disjoint_eq (p : List Vertex) : fits false p = fitsFast p := by
  unfold fits fitsFast fitsRegularOrder fitsOrderFast
    fitsSingleGeometry fitsSingleFast E19TwelveGeometry.fitsPairGeometry fitsPairFast
  rw [show List.range 4 = [0,1,2,3] from rfl, show List.range 6 = [0,1,2,3,4,5] from rfl]
  simp only [List.all_cons,List.all_nil,Bool.and_true,rowKey,rowKeyFast,countSide,Bool.false_eq_true,if_false,
    E19H3Case5ProfileGeometry.common_columns,E19H3Case5ProfileGeometry.joined_columns,
    show (0+1 : Nat) = 1 from rfl,show (1+1 : Nat) = 2 from rfl,
    show (2+1 : Nat) = 3 from rfl,show (3+1 : Nat) = 4 from rfl,
    bOn_eq_testBit _ 0 (by decide),bOn_eq_testBit _ 1 (by decide),
    bOn_eq_testBit _ 2 (by decide),bOn_eq_testBit _ 3 (by decide),
    bOn_eq_testBit _ 4 (by decide),bOn_eq_testBit _ 5 (by decide)]

theorem partial_of_disjoint (a z : Nat) (bs rs qs : List Nat)
    (h : fits false (makeProfile a z bs rs qs) = true) :
    partialFits (makeProfile a z bs rs []) qs.length = true := by
  have horder : fitsRegularOrder (makeProfile a z bs rs qs) = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
  apply List.all_eq_true.mpr
  intro i hi
  have hh := Nat.ble_eq.mp (List.all_eq_true.mp horder i hi)
  rw [key_extend a z bs rs qs i,key_extend a z bs rs qs (i+1)] at hh
  have hl := List.countP_le_length (p := fun m => bOn m (i+1)) (l := qs)
  exact Nat.ble_eq.mpr (by omega)

def trimmed (z a b r q : Nat) (Q : List (List Nat)) : List (List Vertex) :=
  (orderedFrom oneMasks 0 b).flatMap fun bs =>
    (orderedFrom oneMasks 0 r).flatMap fun rs =>
      if partialFits (makeProfile a z bs rs []) q then
        (Q.map (makeProfile a z bs rs)).filter fitsFast
      else []

private theorem flat_single {α β : Type} (f : α → β) (L : List α) :
    L.flatMap (fun x => [f x]) = L.map f := List.flatMap_pure_eq_map f L

theorem trimmed_eq (z a b r q : Nat) (Q : List (List Nat)) (hQ : ∀ qs ∈ Q, qs.length = q) :
    (raw z a b r Q).filter (fits false) = trimmed z a b r q Q := by
  unfold raw trimmed
  simp only [List.bind_eq_flatMap,List.pure_def,flat_single,List.filter_flatMap]
  apply List.flatMap_congr
  intro bs _
  apply List.flatMap_congr
  intro rs _
  by_cases h : partialFits (makeProfile a z bs rs []) q = true
  · simp only [if_pos h,show fits false = fitsFast from funext disjoint_eq]
  · rw [if_neg h]
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p hp
    obtain ⟨hp,hf⟩ := List.mem_filter.mp hp
    obtain ⟨qs,hqs,rfl⟩ := List.mem_map.mp hp
    exact h ((hQ qs hqs) ▸ partial_of_disjoint a z bs rs qs hf)

theorem raw_trim (z a b r q : Nat) :
    (rawProfiles z a b r q).filter (fits false) =
      trimmed z a b r q (orderedFrom farTwoMasks 0 q) :=
  trimmed_eq _ _ _ _ _ _ (fun _ => ordered_length _ _ _)

theorem prefix_trim (z a b r q m : Nat) :
    (rawPrefixProfiles z a b r q m).filter (fits false) =
      trimmed z a b r (q+1) ((orderedFrom farTwoMasks m q).map (m :: ·)) := by
  have he : rawPrefixProfiles z a b r q m =
      raw z a b r ((orderedFrom farTwoMasks m q).map (m :: ·)) := by
    simp [rawPrefixProfiles,raw,List.map_map,Function.comp_def,flat_single]
  rw [he]
  apply trimmed_eq
  intro L hL
  obtain ⟨ys,hys,rfl⟩ := List.mem_map.mp hL
  simp [ordered_length _ _ _ hys]

end E19TwelveDisjointTrim
end


/- Kernel-checked schedule tables for twelve large blocks. -/

open E19H3Case5Schedules E19H3SmallCases E19H3SmallTables E19H3Case5TightOne
open E19TwelveProfiles E19TwelveGeometry E19TwelveWitness

namespace E19TwelveTables

def verified (meet : Bool) (p : List Vertex) (w : Nat) : Bool :=
  if w % 3 = 2 then isolatedSingleton p
  else
    let six := (w % 3 == 1)
    (!six || !meet) &&
      witnessOK six (w / 3 % 16) (w / 48 % 46656) (w / (48*46656)) p

def profiles (meet : Bool) (z a b r q : Nat) : List (List Vertex) :=
  (rawProfiles z a b r q).filter (fits meet)

theorem exists_verified (meet : Bool) (p : List Vertex) (w : Nat)
    (h : verified meet p w = true) : isolatedSingleton p = true ∨
      ∃ (six : Bool) (s order pack : Nat), (six = true → meet = false) ∧
        witnessOK six s order pack p = true := by
  unfold verified at h
  split at h
  · exact Or.inl h
  · obtain ⟨hmode,hw⟩ := Bool.and_eq_true_iff.mp h
    refine Or.inr ⟨_,_,_,_,?_ ,hw⟩
    intro hsix
    cases meet <;> simpa [hsix] using hmode

namespace Table00006

namespace Prefix3
def book : Lean.RArray Nat := (Lean.RArray.branch 2 (Lean.RArray.branch 1 (Lean.RArray.leaf 0x1b44043492ef1907a06b583d778c956b052724bbc6433b1ff8b72de320d400701616f190df77771bd778c86fc2f51b6bbc65382b3a7b35de3219df234b7aef190defd42c1d778ca4de629c6ebbc642b376e6c42de3266e2a57f786f190bd4b32e60378c86d100c9de1bc641e8124b980de3255ac138f786f1906979aacb0b78ca70121d0781bc642b33469f80de321bdfa74b206f1949bcc4b250378c86f77417301bc653827bdc640de3266c07988036f190739e3c401b78c83c7999952dbc649a42273006de3219dd4501616f1907901ea9d5b78ca4de61d29adbc6433c26c4982de32) (Lean.RArray.leaf 0x16fed6ffadef190c081b7fd6f78ca71ea579437bc64367802268ade321adf5d8b32ef1927995e89cc778c9a3488c0e63bc6527157a2731de3266c1033c92ef193468efde7c778c93e5d8ef3e3bc6527dec779f1de3219dade0fd2ef190790268c1c778c839cf5c20e3bc641f0a6e1071de3293ef95ed98ef1933608117bc378c9a3477abf79bc649f2ec55fbcde3293ef62afde6f190739c95a3f378c83e13cad1f9bc6527dea333bcde3219dace4b456f193379ddbd99778c83d033d5305bc643588dd19cade321add869cd2ef190da223bd99778c86fbb9961ebbc653828466db5de32)) (Lean.RArray.branch 3 (Lean.RArray.leaf 0x34767cf2b37f1915920806667f8c86949a03333fc64564cee83443e321add7f41196f190df76fa08cb78c95ef08deccbbc6538277e6fb2de323476844e6cff1926a93f4e69778c86fbb9a734bbc64af77cc395bde321b3ddf3cccff1926a60b2f367f8c93551562ccbbc646752ea2824ee322b267763ce1f190df76fb1a2b78c86763dd7395bc6433ba79b9cade329c13e61cadef192bdede8586f78c9a3d13bec37bc65382b7a161bde3266e2a68c92ef19347a05da36f78c960898ed1b7bc6538f4c768dbde3219dd4567e56f190da20953d6f78c86f7edc3eb7bc6527e03d2a1bde32) (Lean.RArray.leaf 0x19cc15a58b3fc645644638566fe32)))
def readWitness (i : Nat) : Nat :=
  ((book.get (i / 32)) >>> (57 * (i % 32))) % (2 ^ 57)
def encoded : List (Nat × Nat) := [(64,0x50a94a84e89325488d121428501f3c74b15380cd9a305cc98065cb15284c892224078b143860b1a0c60b1400189101c30508080830608080), (64,0x95213a24d25da2332a4c88e7e31f8d162338704bc28301fbe7af13a24ce5da232e9cb86e7db3568ccbb164bd8b05e4c8ad5c456ac56a9529), (53,0x5ebd4f0a26f2705fbd76e5b448a3dab326c57a48eb22ab524cba6de9227345d38a09d3cf453a6a7988d12643264cb)]
def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | j+1, code => readWitness (code % 128) :: unpack j (code / 128)
def data : List Nat := encoded.flatMap fun (n,code) => unpack n code
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem check : zipAll (verified false)
    ((rawPrefixProfiles 0 0 0 0 5 3).filter (fits false)) data = true := by
  rw [E19TwelveDisjointTrim.prefix_trim]
  decide +kernel
end Prefix3

namespace Prefix5
def book : Lean.RArray Nat := (Lean.RArray.branch 1 (Lean.RArray.leaf 0x33a975141277190acaa8bfa1a18c8cec5dd05ffcc6435ff5681ee863266f4442b10c3190e08857e4fa18c83d0560127d0c642f979ea93e863216b2308cc343190d7fd94e58618c870444961630c642dfea278e1863217cbd6b058c3192ae7204e38618ca70df24f5e30c642b28999b2e86321b44d02b10c3190e088d71ac618c8704ba51ae30c65382b3ec071863217cd6a5818c3194e024538cc618ca70d93cdae30c64cdc65c5eac863216ff502f5643190be5c92e4f218c95738fe3d590c641a5f7c127e8632159892093f43190be6b4a57f218ca70122591f90c642b3772b17e8632) (Lean.RArray.branch 2 (Lean.RArray.leaf 0x9c7b1e94ebc3190736067ba1a18c8cec5dd8eafcc64382216c646863215944464c343190713dc9e61a18c8566227930d0c653827cc4a2d86321b01898b10c3192aefaac588618c95ef6f44ddb0c64d1e89e06ed86329c15bd1376c3193371979e38618c9a3d02ef35b0c64b044c779ad86329c7a63bcd6c3190acc4937e1a18ca4fc07a75db0c642b2abc390286320e31191816c31907a13c8c0b618c839d17ee05b0c641f0b7f702d86329c7a95ed76c319347a0557de218c960898abef10c6538f4c55f7886320d30cf582943190accd1ac14a18c86042bfabf90c6538f4a333788632) (Lean.RArray.leaf 0xcea5052c15a63233ad31c29153191a4c547948a98c8cebc4032ab4c64367ccfd955a6321c110b40f743192bef27bd88618ca70d7acdedd0c646931609c95a63255dd7e9cb0c3190e08894e58618c95eef98945b0c64abae2cbc95a6329c36121c8bc3192beff48575e18c9a3d35eabaf0c65386fd215d7863268f40dd70bc3192c1132eb85e18ca71e9975c2f0c642f9af21f178632)))
def readWitness (i : Nat) : Nat :=
  ((book.get (i / 32)) >>> (57 * (i % 32))) % (2 ^ 57)
def encoded : List (Nat × Nat) := [(64,0xa983a64a911a1408d121407cf1d383cd9a3260495125cb0f2a54a89284c90b1438890063c70c0634604062c50012203860a080840608080), (64,0x8b11914870a0c07e7cf3e7a3de3b74e4b0f3655a3470d599e1e6da376c35ab466c893128c582f58b952252a96a9509d62256a93a9509c408), (61,0x51a342a0f65168d01e3d945a74a8d03a7078f653e7349b32416963e54968e240f68d9ab33cf87c57679c961e6cac58b1e3446e3c6c6)]
def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | j+1, code => readWitness (code % 128) :: unpack j (code / 128)
def data : List Nat := encoded.flatMap fun (n,code) => unpack n code
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem check : zipAll (verified false)
    ((rawPrefixProfiles 0 0 0 0 5 5).filter (fits false)) data = true := by
  rw [E19TwelveDisjointTrim.prefix_trim]
  decide +kernel
end Prefix5

namespace Prefix6
def book : Lean.RArray Nat := (Lean.RArray.branch 2 (Lean.RArray.branch 1 (Lean.RArray.leaf 0x93f01ea1ab2d190ced6f0e38168c8677c8d6060b4641e84f238965a329c7a95f1ab2d1907188c8e25968c839d17ef12cb4641f0b7f78965a329c7a52ab0b2d1919d4ba8a093b8c8676b45fcc8b46467637732ddba321affef98e62d19337a229e2fd68c83d056457b8b46438229ea91c5a321af7b08cb22d190d7ffb7a4fd68c86d1344f17eb4643822ad608f5a3255df569c5fad194e0a567c03d68ca70d941201eb46538284cd58f5a3219d9cccd862d1906a06a0497168c870457ced1eb46433bc24125c5a321c12ea5807ad194e0ad038c3d68c86784e562b8b465381962208f5a32) (Lean.RArray.leaf 0x57bdbe24c5ad194e0adf1262d68c9a3d1405316b464b04550298b5a329c7aa814c5ad1949f80fd762d68c83507956060b46438ac61f00f5a329c7a96fec5ad1949f7cc90c2d68c8cec6eeee6b746438229f76245a3219d9c464b22d190cef04f259168c86bfeca8394b464382224b91a5a329c13e6294b2d190da26817a2968c99bd110bd14b4643603131e8a5a3255df558f452d190e0974a576968c95ef6f45eacb464d1e89e0f565a329c15bd17ab2d19337197a052968c95739028294b4642dfea2814a5a3268f40bc10b2d192c1131e085968ca71e98f042cb46433bc24df645a32)) (Lean.RArray.branch 3 (Lean.RArray.leaf 0x55ddc2f49fad190e08ab7a4fd68c95ef0a9f416b464675aec35007a32347749fa803d1919d788086f9e8c86cf99fc37cf46438229f31cc5a3257de4f7f452d194e1b17c7d3168c8d262c149fcf464abbafd41ca5a321c1112a0e52d192bddf314a5968c9575c5989fcf4643688955e3f5a3266f3beaf1fad19347a29177d568c95ef700fbeab465382b807df55a329c3656747aad192beff50e1d568ca70dfa870eab464d1e9b178755a32582330bc3aad194e3d985e1d568c8704be43deab46538f63f4c755a320e6c514f322d190713feca59168ca7050a9f416b46436031538bf5a32) (Lean.RArray.leaf 0x33ad75fd1157191a6ee776fcde8c99d4b1bb7e6f464676376f7ffee3266c10563652d191ad92846742e8c95f7942317eb464afbcace8f55a3233af111df9bd190d9f347efcde8c8d1dd4558e6f464abaeb56c737a32)))
def readWitness (i : Nat) : Nat :=
  ((book.get (i / 32)) >>> (57 * (i % 32))) % (2 ^ 57)
def encoded : List (Nat × Nat) := [(64,0x4a8d2234484f203874c9c3e64c1b3c74d1c3664c1b3464c172c54a131a4881120246091e3868c183048b060828a12203840c141040608080), (64,0x643869218f5ec17ef8a8d24f600b06fdebe1af5e3b3c801ba3ae41b770ddb162a55aae68cd9b262b96b050a17a94e5572d50b15aa52a13a6), (64,0xa2b942b529cb152b0da8d1a35a0e192244b665590ea13c64e9d2e6cc665590e1a48648912e54980341ca91246c88f19045891621586359c2), (64,0x1a4b3489172de3c788a131a3468d1a4ac659122456bf925e3c4346927b8700ebe36f5d7b06e5bb564a135cb9358aea2b55a2c6a2ea74942f), (13,0x6bc78f163c7ab4e8d0373a6)]
def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | j+1, code => readWitness (code % 128) :: unpack j (code / 128)
def data : List Nat := encoded.flatMap fun (n,code) => unpack n code
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem check : zipAll (verified false)
    ((rawPrefixProfiles 0 0 0 0 5 6).filter (fits false)) data = true := by
  rw [E19TwelveDisjointTrim.prefix_trim]
  decide +kernel
end Prefix6

namespace Prefix9
def book : Lean.RArray Nat := (Lean.RArray.branch 1 (Lean.RArray.leaf 0x337e3cdc7eeb191ac7f32c0a358c8ce004f2b7bac646900bb1598d6323591bd46746b194e0ad1d2ba358c83e1b054d13ac6538f8427a68d63234dd0112deeb191a72a3bd66358c99d68fdeb31ac645a51d28ce8d6320f86c47a946b194e3d46caba358c99d67f0d0b1ac646becc7dfa8d6326727873c2c6b191493587bea358cab465f55b51ac646700469628d6322d6c2fe6746b1956c887ee9a358c8d7da9cd9d1ac655b214e6ce8d632ad2443a6746b1933acfd9388f58c8d7d98b8ae7ac64ce4f0c5e23d6322926afeab9eb19568cbe24dcf58cab5168a8ae7ac655a265b5573d632) (Lean.RArray.branch 2 (Lean.RArray.leaf 0x33af100caad3190d9f33f655698c8cec5fa74e5cc6468fd0d38d8d6325621d69c6c6b191ac7f34e36358c95eef98d7a1ac653827cc6bd0d63255ac1b046c6b1926dd6cc566358c8d646f62b31ac64af7b7a4890d6329c15bd24486b190d9ecf0c65698c9588eb62b31ac64d1e89e2890d6325822a714486b194e3d538a24358ca7012ba111dac6458b5a05598d63267389c2acc6b19347af48553b58c96091042a9dac64d2725f554ed6329c7c410aa76b19349c32eb63b58cab641975b1dac646bece54e8ed632ad911e94a76b1919bcfbae3f758c8cdef392b7bac641cdbd055bdd632) (Lean.RArray.leaf 0x33a9414b05698c936e40a71b1ac64d1e824388ed63234dd0408cad31933982c5c65698c8ceb4e4792b4c646931609c95a632)))
def readWitness (i : Nat) : Nat :=
  ((book.get (i / 32)) >>> (57 * (i % 32))) % (2 ^ 57)
def encoded : List (Nat × Nat) := [(64,0x4eb15aa16a542722453264a31224468d0a24280f963c74e162a6ca1b3464c172c54a092624911203c70d182458a14244070c182840608080), (64,0x7d18b1560fdf168a5623f7f0e11656c20c07ef9ebc2cecaba72c1c1c6ed9ab460cd92b62c17ae428501654890a03e58f1d3858a9b54a96a9), (3,0xf9fbf)]
def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | j+1, code => readWitness (code % 128) :: unpack j (code / 128)
def data : List Nat := encoded.flatMap fun (n,code) => unpack n code
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem check : zipAll (verified false)
    ((rawPrefixProfiles 0 0 0 0 5 9).filter (fits false)) data = true := by
  rw [E19TwelveDisjointTrim.prefix_trim]
  decide +kernel
end Prefix9

namespace Prefix10
def book : Lean.RArray Nat := (Lean.RArray.branch 2 (Lean.RArray.branch 1 (Lean.RArray.leaf 0x35902ab00355194e0ae2421b2a8c8b16b44f06d5464d1ebd437ecaa325824421bf655194e3e210dfb2a8c9a4e4c2efd954655b226177ecaa322d6c3faf36551919c011a7a46a8c8d7dadbfcd954655b223f4becaa32337bcf5c2dd5190736f49e16ea8c8ce005370b754646900bd3836aa323591be57c355194e0ad25b61aa8c8d3740890b7546469ca911836aa32675a408c1b55191694752be1aa8c83e1b09924f546538f51d4d86aa3267389d3c1b551916b6187be1aa8cab4aa4d5b0d546455ea46afa7aa3235f6a847c355195692225be1aa8cab517a01f0d54655a477c5506aa32) (Lean.RArray.leaf 0x347e86a0a0d5191a72a3bf806a8c958875a82835464ceb47efe01aa32358fe6a0a0d5192bddf31d0e6a8ca704f98e87354646900bb1e01aa3255ac1b08a0d51926dd6cc7806a8c8d646f63c035464af7b7a50f9aa329c15bd287cd5190d9ecf0e7f9e8c99ce270bc035464ac475b1e01aa3268f44f187cd5192c11538c3e6a8ca71ea9c61f354646763777735ba322af0d17eedd5190736b15776ea8c8abd45bfbb7546457eac17db6aa322c5a4aaedb5519339c0b576daa8c8b41b01ea0d5464d1a7807d6caa324f99443eb6551949f8a21f5b2a8c8cde8eed1b7546466fd0268dbaa32)) (Lean.RArray.branch 3 (Lean.RArray.leaf 0x33b1bb996edd191a3f61cc50ea8c8d6408e62875465386ca04cc8ba3233ad7d7639bd191a3ba8ab1cde8c8cec70bd4a1746468fd95e8b6aa324db946f45b55191ac8157a2daa8c95ef0aa375d5464d1e8ace86caa329c142a8dd755192bdee2421b2a8c86cf789c2e6f464ce613a21737a3233af111df9bd190d9f347efcde8c958886bd16d54649a42362257aa325623ae9c1b55191ac8df4e0daa8c95ef6f8d65d5464d1e8a04b2eaa329c15be359755191a6e82067f9e8c99cc162f3fcf464675a7244fe7a323498b0527f3d1919d788086f9e8c86cf99fc37cf4646762fd42dbba32) (Lean.RArray.leaf 0x19d6bb0d401e8c8d3773bb7e6f464cea58ddbf37a32)))
def readWitness (i : Nat) : Nat :=
  ((book.get (i / 32)) >>> (57 * (i % 32))) % (2 ^ 57)
def encoded : List (Nat × Nat) := [(64,0x4030f91203058f3870f1b347439c0c6cc9a1664c982c58b942c54a94284c90c224060b1e2878e122068c162818906203860a101820608080), (64,0x8d15f315f121c28301fbe7af1dba5ee5c376cd5a2f66c98b05eb969326b1093264900c1830f901e70e1e56a93a9509d3254890f234484992), (63,0x13e8e1198a7cf9d3e7e1c17ef0c0e2c60bbb2245cb76a7cf9d66c4d195c64d175aad4a9529b7a47a8d00f3e70c9a2e410992e549911e142)]
def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | j+1, code => readWitness (code % 128) :: unpack j (code / 128)
def data : List Nat := encoded.flatMap fun (n,code) => unpack n code
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem check : zipAll (verified false)
    ((rawPrefixProfiles 0 0 0 0 5 10).filter (fits false)) data = true := by
  rw [E19TwelveDisjointTrim.prefix_trim]
  decide +kernel
end Prefix10

namespace Prefix12
def book : Lean.RArray Nat := (Lean.RArray.branch 1 (Lean.RArray.leaf 0x56129ac2fea919347af48ba2548c96091045d12a46538f8822e89523233ad395c4ba91919d7882555d48c8d377386aaea4646762fdb897523234e54aaeb929191ad92b57f0948c8cecd572aaea4646900c17d7252322c5ad35eb92919339c4faf5c948c8d64701e984a465382b4db2c2523293f0197961291919cefdae05d48c8d3762b502ea464674481b817523234a28a9bf929191a72e89dfc948c8b4a3b1e984a4646b67d4af4252329c37d0b6a129190e2ba23d30948ca71f091c484a464ceb59277f25232ad91131121291919d9b2a570948c8d7dcc3de84a4655a8ce16f425232) (Lean.RArray.branch 2 (Lean.RArray.leaf 0x1b3de270b9bd192b1151d21c948c99d690abae4a464d1e8acf93e523255df5d043929192b11d85f5c948c8d64702fae4a464af7b89193e523268d3c0471f29194e0ae2464f948c99d4a0a68fcf464d1e9af90b55232564402a07ea91919d69c913f9e8c8d262c149fcf464675e2021be7a321b3e67f0df3d1919d8bf50b6ee8c8d282ca81faa46469cba05dbd523256118da87ea91933ad64176f548c8d6c84a81faa464afbc2473f5523268f41228e4a9194e1b091cfd548c8d28a263b7aa464ab9c8e10fd52325645d98edea9191ad9f4c76f548c95eb2ba4392a46538095d21c95232) (Lean.RArray.leaf 0x19d6bb0d401e8c8d3773bb7e6f464cea58ddbf37a3233b1bb996edd191a5077cc3fd48c8d6c93e61fea464d1e9b1aaea52329c365026645d1919d6bebb1cde8c8d1dd4558e6f464675e223bf37a321b3e68fdf9bd1919d8e17a942e8c8d283dbd0e4a464ac888de872523235b256f43929192bef2b46da948ca70d95a36d4a46456482681737a32)))
def readWitness (i : Nat) : Nat :=
  ((book.get (i / 32)) >>> (57 * (i % 32))) % (2 ^ 57)
def encoded : List (Nat × Nat) := [(64,0x4c952234484f203e78e9c3428d9a3464c172e5cb1422448902a5099222248900c3c70d142060b1410409101c305021808508041820200080), (64,0x9b3264b95264488f1a2be1510544090e13c78f20bb70da03f2ef9ebc28edd3970ddb3060bdaac54d182f58cd52764c582f5cb562b54a5427), (31,0x1223d11522447a3405040812644994a4488f22451a13e70a2410504)]
def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | j+1, code => readWitness (code % 128) :: unpack j (code / 128)
def data : List Nat := encoded.flatMap fun (n,code) => unpack n code
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem check : zipAll (verified false)
    ((rawPrefixProfiles 0 0 0 0 5 12).filter (fits false)) data = true := by
  rw [E19TwelveDisjointTrim.prefix_trim]
  decide +kernel
end Prefix12

namespace Prefix17
def book : Lean.RArray Nat := (Lean.RArray.leaf 0x19cc162e32b4c64367ccfd955a6324db8fb40b2eb1933ad1fbd66358c936e40a71b1ac64d1e824388ed63233af100caad3192aeb878148a98c86cf678632b4c6469ca8ef598d6325621cf40b2eb19339c4e1566358c8ceb4e4792b4c646931609c95a63255d7165e4ad31919d8bf4f25698c8d1fa1a71b1ac64ab547974a5d6325621d69c6c6b191ac7f34e36358c95eef98d7a1ac64d1e89e2890d6329c13e635e86b192ad60d8236358c95ef6f49121ac65382b7a4890d632)
def readWitness (i : Nat) : Nat :=
  ((book.get (i / 32)) >>> (57 * (i % 32))) % (2 ^ 57)
def encoded : List (Nat × Nat) := [(37,0x18c66d39cb10bd88bad2739460f711ac5a928398a418820)]
def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | j+1, code => readWitness (code % 32) :: unpack j (code / 32)
def data : List Nat := encoded.flatMap fun (n,code) => unpack n code
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem check : zipAll (verified false)
    ((rawPrefixProfiles 0 0 0 0 5 17).filter (fits false)) data = true := by
  rw [E19TwelveDisjointTrim.prefix_trim]
  decide +kernel
end Prefix17

namespace Prefix18
def book : Lean.RArray Nat := (Lean.RArray.branch 1 (Lean.RArray.leaf 0x68f4508c1b551919d6bb0d401e8c8d1dd27ea00f464675e223bf37a3255d7535a803d190d9f347efcde8c8cec6ee6a00f46468fd873143aa3255ddbb98e62d191a72a4460daa8c958884e62875464ceb4811836aa3235902398a1d5192bde11cc50ea8ca70d8be3e98b46468eea2ac737a324d4ce36639bd191a3f657a2daa8c956aa04490754649b728de8b6aa3235902af45b55192bde1546ebaa8c9a3d159d0d954653828551baeaa321b3de270b9bd19339c4e9e0daa8c9575d6ad8e6f464ac4435e8b6aa3268f4502597551926908d8895ea8c95ef6f8d65d5465382b7c6b2eaa32) (Lean.RArray.leaf 0x673058bcff3d191a6ee776fcde8c99cc27442e6f4643689a278bf5a32))
def readWitness (i : Nat) : Nat :=
  ((book.get (i / 32)) >>> (57 * (i % 32))) % (2 ^ 57)
def encoded : List (Nat × Nat) := [(56,0x71c1c78e26a15a01947de75c6da71c6da6585d65545955134830d140f14e34c10b2892481c61440c2040)]
def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | j+1, code => readWitness (code % 64) :: unpack j (code / 64)
def data : List Nat := encoded.flatMap fun (n,code) => unpack n code
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem check : zipAll (verified false)
    ((rawPrefixProfiles 0 0 0 0 5 18).filter (fits false)) data = true := by
  rw [E19TwelveDisjointTrim.prefix_trim]
  decide +kernel
end Prefix18

namespace Prefix20
def data : List Nat := [
  59085219418493490, 58183485884617266, 58183485884617266, 48563775858496050, 29778771212128818, 15336890059422258, 15336890059422258, 43516162318826034, 29095423728908850, 59085222858347058, 58183485884617266, 58183485884617266, 15350979645889074, 29778771212128818,
  58165873901533746, 15336890059422258, 29761159229045298, 58165286976518706, 15336890059422258, 15336890059422258, 29095423728908850, 29095423728908850]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem check : zipAll (verified false)
    ((rawPrefixProfiles 0 0 0 0 5 20).filter (fits false)) data = true := by
  rw [E19TwelveDisjointTrim.prefix_trim]
  decide +kernel
end Prefix20

namespace Prefix24
def data : List Nat := [
  58183485884617266, 58165873901533746, 58090160574593586, 15336890059422258]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem check : zipAll (verified false)
    ((rawPrefixProfiles 0 0 0 0 5 24).filter (fits false)) data = true := by
  rw [E19TwelveDisjointTrim.prefix_trim]
  decide +kernel
end Prefix24

namespace Prefix33
def data : List Nat := []
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem check : zipAll (verified false)
    ((rawPrefixProfiles 0 0 0 0 5 33).filter (fits false)) data = true := by
  rw [E19TwelveDisjointTrim.prefix_trim]
  decide +kernel
end Prefix33

namespace Prefix34
def data : List Nat := []
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem check : zipAll (verified false)
    ((rawPrefixProfiles 0 0 0 0 5 34).filter (fits false)) data = true := by
  rw [E19TwelveDisjointTrim.prefix_trim]
  decide +kernel
end Prefix34

namespace Prefix36
def data : List Nat := []
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem check : zipAll (verified false)
    ((rawPrefixProfiles 0 0 0 0 5 36).filter (fits false)) data = true := by
  rw [E19TwelveDisjointTrim.prefix_trim]
  decide +kernel
end Prefix36

namespace Prefix40
def data : List Nat := []
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem check : zipAll (verified false)
    ((rawPrefixProfiles 0 0 0 0 5 40).filter (fits false)) data = true := by
  rw [E19TwelveDisjointTrim.prefix_trim]
  decide +kernel
end Prefix40

namespace Prefix48
def data : List Nat := []
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem check : zipAll (verified false)
    ((rawPrefixProfiles 0 0 0 0 5 48).filter (fits false)) data = true := by
  rw [E19TwelveDisjointTrim.prefix_trim]
  decide +kernel
end Prefix48

theorem checkPrefix (m : Nat) (hm : m ∈ farTwoMasks) :
    ∃ is, zipAll (verified false)
      ((rawPrefixProfiles 0 0 0 0 5 m).filter (fits false)) is = true := by
  simp only [farTwoMasks,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, Prefix3.check⟩
  · exact ⟨_, Prefix5.check⟩
  · exact ⟨_, Prefix6.check⟩
  · exact ⟨_, Prefix9.check⟩
  · exact ⟨_, Prefix10.check⟩
  · exact ⟨_, Prefix12.check⟩
  · exact ⟨_, Prefix17.check⟩
  · exact ⟨_, Prefix18.check⟩
  · exact ⟨_, Prefix20.check⟩
  · exact ⟨_, Prefix24.check⟩
  · exact ⟨_, Prefix33.check⟩
  · exact ⟨_, Prefix34.check⟩
  · exact ⟨_, Prefix36.check⟩
  · exact ⟨_, Prefix40.check⟩
  · exact ⟨_, Prefix48.check⟩

theorem witness (p : List Vertex) (hp : p ∈ rawProfiles 0 0 0 0 6) (hf : fits false p = true) :
    isolatedSingleton p = true ∨
      ∃ (six : Bool) (s order pack : Nat), (six = true → false = false) ∧
        witnessOK six s order pack p = true := by
  obtain ⟨m,hm,hp⟩ := mem_rawPrefixProfiles 0 0 0 0 5 p hp
  obtain ⟨is,hcheck⟩ := checkPrefix m hm
  obtain ⟨w,hw⟩ := zipAll_exists _ _ _ hcheck (List.mem_filter.mpr ⟨hp,hf⟩)
  exact exists_verified false p w hw
end Table00006

namespace Table00106

namespace Prefix3
def book : Lean.RArray Nat := (Lean.RArray.branch 3 (Lean.RArray.branch 1 (Lean.RArray.leaf 0x57bd9dc1fe18f46b235878558d91e8d4abc37878d8a3d1aa6a60f83a6147a350e73d78c9c18f46a1e81beb2b431e8d4383bb6727063d1aa69091ce4e0c7a350f204d584418f46b22f246b08831e8d4678519b6c863d1a8d70c034890c7a354d5678691218f46a1cef0ad2b831e8d46fcb8092e863d1a87a2469b0d0c7a359c17c01b7a18f46a1f11ca4a0831e8d64fcd10299063d1a8e6f2baa5d0c7a351898d8661a18f46b3a066e96f431e8d6b864dce99063d1ae7aadf79bd72fe35100dda88da18f46b5a43d9408831e8d73d5815b8e863d1a8806ef5ea20c7a35947018154418f46b9a89017a8831e8d645ecf6351063d1ae7a6f20aa20c7a35) (Lean.RArray.branch 2 (Lean.RArray.leaf 0x337bde15ab28f46a368826582231e8d46b395e504463d1aaad611ca088c7a351bdfb74fb918f46b3408469f7231e8d46d20113dc463d1a8e2cb2058c8c7a3593f346249918f46a2f5366b2b431e8d651e0e5b8e863d1ad70c9caa4c8c7a350f226358da18f46b5a5b84493231e8d64e3308f8e863d1a9a3b467ba6147a351add8f45b218f46a9aa50e8b6431e8d46fbbbc056863d1ace05f658ad0c7a3555ae3dc91118f46a37c3a3097231e8d66818f612e463d1a8e6f0d2e5c8c7a35cf3d9b14b918f46b28e141797231e8d46cf77df360a3d1ab36081be4f0c7a354d4c169e7828f46a36888f767c31e8d5a3d0bec7f863d1aa6aa2ae59f0c7a35) (Lean.RArray.leaf 0x1c55b73b7398f46a56484022cb51e8d46d115dff2e63d1a8d6fb6c7e5cc7a354d54658fcb98f46a37e19a96e731e8d646b1952dce63d1a8d6835bd390c7a3555ae377a7218f46a36900ab91731e8d46f872cd86863d1ac9bdd6a7cd0c7a351c5965183398f46b27e68e636731e8d4737850386863d1aca3bfb13cd0c7a35ae193a61b398f46a201cc22c3431e8d6b4b70cc6ce63d1ae7aae113cd0c7a354d567fc4cb98f46a37e5cf00e731e8d646b9fe01ce63d1a8e6f2f5839cc7a359470e5107398f46b9e9d6220e731e8d46949a13360a3d1ab37153664f0c7a3568d205d4be18f46a9e653fc97c31e8d45eb584d86863d1ace3f2200ec8c7a35))) (Lean.RArray.branch 5 (Lean.RArray.branch 4 (Lean.RArray.leaf 0x4f9772b47718f46b38e4e12f7231e8d59b10e60e4463d1a87c479ee3b8c7a354f9b63d7d718f46ad1abbfafae31e8d64fcd4b075c63d1ad696e760eb8c7a35367f5708a420f46a201b2bc98bfeb8d5a7055c1f5c63d1ace7d883052ffae35ae1945f1d718f46b9e7993298bfeb8d4ac90413360a3d1aaaeba9be8e407a3566f3bbbb3e18f46a68ed091cf051e8d5569063d9e0a3d1a8d6ec36e6f0c7a354d527edcde18f46a6b0fc91acd91e8d55ecf92337863d1ace06483d85907a351b4404749e18f46ad1a3851c3c31e8d556b053727863d1aa790c57b0f0c7a359a03fb3c26c8f46a5644838e9851e8d55690857d30a3d1a959343a31d647a35) (Lean.RArray.leaf 0x66f7795c8b98f46a6b27c1cb7d41e8d43d12339701fd71ace0bdfe5903fae354f9b64e4f198f46ad1abc1c9e331e8d64fcd4f3bc663d1ad696e7e778cc7a35367f5815bea0f46a39bbe64f15feb8d5a7056053c663d1ace819b7d903fae35ae1946fef198f46acf7832853747d6d59b0226327063d1ab469198418cc7a35ad25ed883198f46b9e9bbf2100feb8d59cc15b58e0a3d1ab3603e77af0c7a354f9789d4be18f46b27d2432a8d91e8d4b14a6636aca3d1ab3715ac2088c7a3593e7f947b918f46acdccc6c1a231e8d6b873cf3a5c63d1a9a6e886ed5947a351b3daaedab28f46acd8224682231e8d5a347bad1dc63d1a8e2ab973dc8c7a35)) (Lean.RArray.branch 6 (Lean.RArray.leaf 0x2c52ce1cd828f46a5a0d3fca8d91e8d53533afc6a803d1a8d293c08b2d47a3557bdcd0fa698f46ad1a5775f4d31e8d53e60febe9a63d1ab47a2f7fd34c7a355822b6ffa698f46a38b2e79f4d31e8d5609993719a63d1ace3f29e3334c7a3568f80cdc6698f46b5a9ff78ccd31e8d5a7055bec1d97f1ad70ca2f283b2fe3567309a1cd828f46a35bebb967c31e8d4d646770a1b23d1a8d9ece1b1c147a354f97468e1e18f46b27d1bc9d4d91e8d5575d8d06a803d1a96296ef0b2d47a351b3def4165a8f46acde796ff9731e8d4677c8f3f7863d1aa799668c18cc7a354f97b7083198f46b27d07b36e731e8d4ced5e5756283d1a8cf09b2c657fae35) (Lean.RArray.leaf 0x19cc162f7e0c3d1a8d9f347f79587a35675ac8becdb0f46a9a99c6ce6561e8d5591119dc36c3d1ab47a5f8ee6d87a351b3de271b2b0f46ace71398eb161e8d5575d6adccac3d1aab110d3fcc587a3568f4367658b0f46aabbeac70dd61e8d55ef6921962c3d1aab53ff832a30fb35))))
def readWitness (i : Nat) : Nat :=
  ((book.get (i / 32)) >>> (63 * (i % 32))) % (2 ^ 63)
def encoded : List (Nat × Nat) := [(64,0xc0c36353405333231302f2e2d2d2c2b2a29282627262524232221201f1e1d1c1b1b1a1918171716151413121111100f0e0d0c0c0b0a09080706050403020100), (64,0x1054535251510b504f4c4e4d4c4b4a49484746454423222123224320421e3f1c3e3e363d3c3b3b3a394138403f1c3e3e1a3d3c3b3b3a15141339111133313837), (64,0x301c5e61602f2e5d5d5d2d2d1a2d2c5b5a595c5b5a5a5914135656111141110f535353530c0a5d335f5f0c0c0c3535055e1c5d5d1a5c5b5a5a59155857565555), (64,0x3e81807f873939867a7a7c7b7b797975858483823e3e81807f7e39397d7a7c7b7a797877767574737271702522226f216e6d6c6b226a69216823676665646362), (64,0x905fa3a2a1a1a056561256569f9e9d9a9a9c539b9a9a999b99539b9a99989796959595949393939291908f908f8e8d45442221258c22438b8a8983883e3e813e), (64,0x56869fb3b6b5b3b3b4b2b3b2b1b02525af2471232522226f21ae2022ad1f211eac246766abaa5e5ea9a7a8a75d5d91a690a55c5b5d5d5d5aa4909059a35f5d5d), (64,0xbf4471232522226f2171232522226f43ae2022be42431eac4467666766abaa5e5ebdbca8a75d5d88a6b85db8a55c5b5c5c5b5abbbaba59b95a5d5db85fb7a256), (16,0xcdcccbcac9c8c7c6c5c4c3c2c1c04545)]
def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | j+1, code => readWitness (code % 256) :: unpack j (code / 256)
def data : List Nat := encoded.flatMap fun (n,code) => unpack n code
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem check : zipAll (verified false)
    ((rawPrefixProfiles 0 0 1 0 5 3).filter (fits false)) data = true := by
  rw [E19TwelveDisjointTrim.prefix_trim]
  decide +kernel
end Prefix3

namespace Prefix5
def book : Lean.RArray Nat := (Lean.RArray.branch 4 (Lean.RArray.branch 2 (Lean.RArray.branch 1 (Lean.RArray.leaf 0x57bd9fe49becf46b346e78554939e8d4ce78285623f3d1aaaeb8f8394fe7a3516ff6033eeecf46a2f97beb26fd9e8d45af0664fbbb3d1aaae727c9f7767a3517cd794f96ecf46b344c9e9f2dd9e8d4ced5e1a5e273d1a8d81d63477f67a3555e17868efecf46a2e050f06ddd9e8d4705430925fb3d1a87a247ac5bf67a359c17c23e17ecf46a3027ce7e2dd9e8d671f91891dbb3d1a8e6f70024bf67a3517ad6358b7ecf46b9ead1c3c2fd9e8d440398ce2dfb3d1ad70ce1023b767a359478c21e17ecf46aaba0d391ddd9e8d45f3e4e125bb3d1acd1434c24b767a351899676496ecf46b39f741792dd9e8d7359cd5925bb3d1ae7b84c5e4b767a35) (Lean.RArray.leaf 0x1b01998fa96cf46aabbecb1f52d9e8d4704be52d45b3d1acd1bb2a5a8b67a3533a4637ad89cf46a2d7c5af49fd9e8d557418de93fb3d1a8da403bf94b67a3517cf8d35f7ecf46b380d5a9eefd9e8d471659ceb45b3d1ace3f2398c8b67a3518996115f7ecf46b3a05ec4eefd9e8d73d15e4bddfb3d1ad70ce188c8b67a35cf77ee2777ecf46aabbb0e8b1fd9e8d470446c04dfb3d1ace170c589bf67a3555e17fc4a96cf46a382a2700a2d9e8d668e5fe0145b3d1a8e6f73b028b67a359cfbe510516cf46b9ee1ba20a2d9e8d46cf9a0b2d7f3d1ab37197be3df67a3555d7169e55fcf46a3689a0d637d9e8d5a3d0c7526fb3d1aaaefaae58df67a35)) (Lean.RArray.branch 3 (Lean.RArray.leaf 0x33af104cb5fcf46a9a99b85a3901e8d4cec6eef02c83d1a8cef0136067fae3566f4446b1becf46a6b645f659641e8d47043ad6b33fd71ab47a5c30edf67a359c0c45baccff5c6a6931611cabf9e8d5571913d957f3d1a8d7fd96e5df67a3555dd7edcbbecf46a6b54211a8939e8d55f584232efb3d1ace06483d85907a3516ff517c7becf46ad1e7dd1bf7d9e8d557390371efb3d1aabd6457afdf67a359a26273c049cf46b3873d836afd9e8d4ceb5071ca7f3d1a9a4c5c7b94fe7a3555c64d5f29fcf46a67630e8c3139e8d46bfeed163fb3d1a87a0b4049bf67a351cde1630b7ecf46b3a0672dc2fd9e8d4cebc80450df3d1a8da27017d4b67a35) (Lean.RArray.leaf 0x675282d615fcf46acdc551de77d9e8d46c06272c6fb3d1ab46947424df67a354f9812849becf46b27d3548a4939e8d59b998da4e7b3d1a9a6eccc6c47e7a3516f8f7f588fcf46acdc67c67ddd9e8d5a3d06ad153b3d1a8c085ff7cb767a35582272b454ecf46b38e5f28f2dd9e8d59b99960dbbb3d1ad6a7fd60da767a3569c115e3d4ecf46b5c32099ba9d9e8d59b10e62fe7b3d1ab47c05ebda767a35582663d7b4ecf46ad1899a17a9d9e8d671f94b06d3b3d1ad68e5dfaea767a352df4dfb8a420f46ad383bf6f69d9e8d440397ee297fd71ad70ce750da767a35cd4501b8a5ff5c6a675aec7a3901e8d4d1dd28747203d1aaaeba9be8e407a35))) (Lean.RArray.branch 6 (Lean.RArray.branch 5 (Lean.RArray.leaf 0x67bc19429ba3eb6aabaec6835401e8d46cf6abd84ff3d1a9a6eeef0a1be7a351b3e77f1437cf46acd822478f3d9e8d59bd150bea5b3d1a99d9b2c8190e7a351b44133479ecf46aaf7b9a301ed9e8d671c9c28087b3d1ab47a2f8407b67a351c563feb516cf46ab0456e101ed9e8d671ccf66d45b3d1a95953dc00c507a3519e139801a7f5c6a1cef0f17f3d9e8d59bddedfca5b3d1a968471843f507a350f226308807f5c6a9f36ce0f1ed9e8d64fcd57c63db3d1a96fa2d1c3f507a35100dda38807f5c6ad382b46f1ed9e8d651c04e4201fd71ad70ca490c7b67a35cf4ddf90807f5c6ad1abc60f1ed9e8d6b4b747c63db3d1ac8bd9c84403fae35) (Lean.RArray.leaf 0x33b17edd449cf46aafbf9383b7d9e8d4d6467f949273d1a8b7c749f0afe7a355822468dfbecf46b38e7bc9d0939e8d4ceb61806a803d1a9a3bacf0d5007a354d4cebf1aa00f46a676397013141e8d4677848c269fd71ab3715ac63cf67a3535903308fea0f46a1e81be1200feb8d6702fb18401fd71ab4695ddc07b67a354f983fb80f6cf46a676af2bab141e8d46784d9632bfd71a8da4022becf67a3566f77857d9ecf46a6b27c1cb7d41e8d43d12339701fd71ace0bdfe5903fae351c59641381ecf46ab04cc9c99ed9e8d671f94f3b3db3d1ab47c067267b67a35ad4ffbcecf6cf46a39bbe64f15feb8d6740cdbec81fd71a9b3fac0adf507a35)) (Lean.RArray.branch 7 (Lean.RArray.leaf 0x33af111ef2b0f46aabaea6b6f261e8d46cf9a3fbcac3d1a9a72a40bac587a351b44d0d86eb0f46aceb4802eb161e8d5a3d0c907bac3d1a9a3ba8ab99587a354d4ce36732b0f46a68fd94ff3161e8d557770a42bac3d1aa6dca33fcc587a35347a73e99461f66aaf6961e15d61e8d5a3d0d9d962c3d1aab519fed5530fb3555d75ab732b0f46aac4434ff3161e8d5a348326462c3d1aa6aa2c2d97587a354f32a6a918b0f46a9c3a025228c3ecd55f7fe43e11b3d1ab47a73d7c2367a3558233faf846cf46a6b6c19ba6741e8d469ebf5756283d1acd4ffe6e99d07a351b3d9e58d5fcf46acea58c396bf9e8d59b04167cefb3d1a99d69caf2afe7a35) (Lean.RArray.leaf 0x6752829b3830f46a9a99b816f261e8d4d39742fb36c3d1ab3ad645f66d87a35))))
def readWitness (i : Nat) : Nat :=
  ((book.get (i / 32)) >>> (63 * (i % 32))) % (2 ^ 63)
def encoded : List (Nat × Nat) := [(64,0x3109302f2e2d2c2b2a292b2a292827262524232221201f1e1d1c1b1b1a1918171716120b0e0d151413121111100f0e0d0c0c0b07080a09080706050403020100), (64,0x2d2c3e3d3c3f3e3d3d3c1413383811110b110f353535354342381035350c0c0c07070a411c40401a3f3e3d3d3c383735343b3a39383737103635343333333230), (64,0x61605f5e255d5d5c2222225b5a59585857535150565554532252512150234f4e4d4c4b481c452e402d2d1a2c3e3d3c13114a49481c414746452e4040402d2d44), (64,0x807f2524257e7d21227c7b7a7877761b1b75747372796c707877761918751b1b757473721212716c6b0e6b6c69706f6e12126d6c0e6b6a696867656665646362), (64,0x409a9994983f3e973f3e3d9694943c929540409493929190908f38388e38388d8c8b828280358a8282898a89358a828981888786868685848484836d82818281), (64,0x94b13f3e3f3d96943c983f3e4040403d96b0b03caf93404094939291aeaeadacacac79abaaa9a4a4a8a6a5a7a6a4a4a5a3a4a3a0a2a0a1a09f41419e9d9c9b40), (64,0x56235f2325bf54532222225b525158585020be1e5f232522225b217d2020bd1f211ebc244d4e4f4ebbbab9b8419e4141b79b9c9bb6b6b540404040b499b3b294), (64,0x5f2325bf54532222225b5251212150201f1e7d2022bd1f7c1ebc244f4ebbba41b79b404076c83f3e403dc9c83cc793c5c6c5c45f5f60c32525c22222c12458c0), (51,0xdddde3e0dfe2dde1dbe0d9dfdedddcdbdad9d8d7d6d5d4d3d2d1d0cfcecdcccbca5f5f5e252525c22222242458232258c05623)]
def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | j+1, code => readWitness (code % 256) :: unpack j (code / 256)
def data : List Nat := encoded.flatMap fun (n,code) => unpack n code
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem check : zipAll (verified false)
    ((rawPrefixProfiles 0 0 1 0 5 5).filter (fits false)) data = true := by
  rw [E19TwelveDisjointTrim.prefix_trim]
  decide +kernel
end Prefix5

namespace Prefix6
def book : Lean.RArray Nat := (Lean.RArray.branch 3 (Lean.RArray.branch 1 (Lean.RArray.leaf 0x1befbc0926d6f46a9aacf739fdade8d646b9ed629b5bd1a99d6c30f8c737a35347759ff18e6f46aabaec6be31cde8d4cec72e781e1bd1a8d6f2e26bf6b7a354f4be5fd7ed6f46b346b96b24dade8d46bfffe75fb5bd1aabdfe1c9df6b7a3593aeef4f66d6f46a39bcb5114dade8d4ced5e5eb1e1bd1a8d81d6bd1f6b7a3555e1797a3ed6f46a35c30739fdade8d4705434d79b5bd1aa7ab77c9df6b7a351bf2e358a6d6f46b382f869ecdade8d4737b84579b5bd1aac559d61df6b7a359d033a7f66d6f46b9ead1e5ecdade8d540830dcefb5bd1aca3c6197b36b7a35cf78327f66d6f46aabbb973afdade8d470457d649b5bd1ace065cdc936b7a35) (Lean.RArray.branch 2 (Lean.RArray.leaf 0x68d5e30bc3d6f46b38fca7a607ade8d6b4b747d70f5bd1a9b3f89e102107a3569c1e0c903d6f46a201b2bc98bfeb8d6b8673ecc0f5bd1ae6a21bf262ffae3533ad763d1c80f46a68ee943a3901e8d4cebc4578139bd1aaaeba9be8e407a351b3e693e04e6f46a676377781641e8d4677809b033fd71ab37a22be356b7a3535b22fb2cb20f46a3821d6b599feb8d4d1dd4659139bd1aaaebad7b22737a351afff734aad6f46aabbb866955ade8d46d1345f1ab5bd1a9ac458ca99c37a3557b4b194aad6f46ad1e865cbd5ade8d670b7c211ac83d1aaaefab6e356b7a3557bda0f5ead6f46b346e7a77e70de8d55ed2e7f5fb5bd1aa6a9aa26bf6b7a35) (Lean.RArray.leaf 0x1c55b74810d6f46ab0456e1887ade8d671ccf67e175bd1a99dabc281f107a35159bb9845fff5c6acdeef706bbade8d4d64f7f629083d1a87a245ec52ffae359a0635d8a5ff5c6a9f36ce1787ade8d64fcd57d70f5bd1a9b3fab8452107a359cfb1060a5ff5c6b9e7993298bfeb8d7351406e297fd71a8d9f3bfabbf37a352b163e34de20f46a36033327bbade8d5a3d17c310f5bd1a8da27019eeeb7a3568d2bbbc43d6f46a9f307f7887ade8d47158ffbe175bd1a958cb2c22f107a35ad4ffbd303d6f46ad382b47787ade8d6b86524970f5bd1a8da403c1aeeb7a352af7398ce920f46ad1f019d207ade8d471659cfc175bd1aac13327481eb7a35))) (Lean.RArray.branch 5 (Lean.RArray.branch 4 (Lean.RArray.leaf 0x1b018adc6ad6f46ad1a51f2bd5ade8d53e604e57ab5bd1ac9f4d5ab39c37a3533ad41adef80f46a693171bbdf01e8d4cec61cb37883d1a8acc491a6fffae35358feeb54420f46a1e81356a8bfeb8d66feb599517fd71a8cf09b2c657fae351b48056928d6f46a6748c6c33c41e8d59bdde5a4a35bd1ace0354e7b2ffae351c596524d0d6f46a39bbe64f15feb8d6740bca9d97fd71ab3de0ca14dd1f5b533af201577e6f46aabae3ddbdf01e8d46cf7bd380b9bd1a9a6eeef2bbf37a352af4123d6920f46acde8a867bbade8d4cecd96519a1bd1a8da22bc6346b7a3555df6593ddd6f46a3825f29f0bade8d55ef734710f5bd1acd1bb2a7c2eb7a35) (Lean.RArray.leaf 0x2b28659cf186f46a35bedb38d1ade8d535519671a35bd1ab4655cf6346b7a351bf0cd5810d6f46b2358cab021ade8d64fa0f6a0435bd1a99dabcaeac507a353593e0e5bea0f46a1e8919cb80feb8d6ad3de493435bd1a9b3fac0adf507a3566f3cb8c68d6f46b5697969021ade8d4b7d168e1fa83d1ab3a9639702737a352af405a02b20f46a675afb6c89cde8d535338e99139bd1a99d8e19a99c37a3568ecd72c6ad6f46b381920f61641e8d4ac904e03139bd1a8d9ef15862737a3568caad4f2ad6f46a35bec1fe55ade8d46d112bbcab5bd1a8df853af59c37a354d5458ff2ad6f46acde77dde55ade8d646b0fd7ace1bd1a958b17beb5907a35)) (Lean.RArray.branch 6 (Lean.RArray.leaf 0x347e862bde30f46aabbafc79e861e8d536e408af78c3d1a9a3d17caecf0fb3557d60fecf430f46aad893daddfc3ecd5575c598de0c3d1aab10eb15ef187a3568f435693e30f46aab583527bc61e8d55ef68de4f8c3d1aab53fefc9cf0fb354d4cdc2d1c80f46a67416b09bc41e8d5a3b3978f775bd1a9adb066e99d07a351a7afd5d58a0f46b353ff9ba6741e8d4d3773cb8139bd1a9ac8d07b39c37a3558228ae5ead6f46b38e8454ce70de8d4ceb61806a803d1a9a3bacf0d5007a352b24201e02e6f46aabaec6835401e8d4b14b77b80b9bd1a99d8e5c04c507a3519de12309a7f5c6a562b6b1ad241e8d4d640cc23fa83d1a87a06f84803fae35) (Lean.RArray.leaf 0x69bb9ddde561e8d59d4b1bbbcac3d1aa6a66e05bc987a3534e5d0becdb0f46aceb5917d9b61e8d4cebc447bcac3d1a8d9f347f79587a3534e5481758b0f46a3689a1b0dd61e8d59d69005d62c3d1ab47a1920f7587a353477515732b0f46aabaeb56e6561e8d4d1fb29fe62c3d1aaaeee14857587a3556221a7f98b0f46a68f4e7d328c3ecd55ed2c3c2bac3d1ab47a1b3b2c587a3533af1011d830f46aabaea6b6f261e8d46cf99fc760c3d1a9a72a3851f187a351b44cfcb5430f46aceb47e147c61e8d5a3d2df0850c3d1a9a4c5829bc187a35))))
def readWitness (i : Nat) : Nat :=
  ((book.get (i / 32)) >>> (63 * (i % 32))) % (2 ^ 63)
def encoded : List (Nat × Nat) := [(64,0x11701000201161502010100100f100f0d0d140d0a0d130d0a12070e0c0b0a09090904040611100f0e0d0d0c0a0b0a0909080707060504030201020100010000), (64,0x323231292929302f2e26262a272d2c2b2a29282726252423221b1a1502150201012101201f0201000d181702010e1e0b0b0b0b1d1c1b1a1b1a19150218150201), (64,0x3f553d543a4646465345454552433f3d3f3d5150504f4e4e4d4c4c4b494a4944444842404140423e4746454444434241403f3e3d3c3a3b3a3938373634353433), (64,0x423e474247546e546d546c6b6b6a6968504c4c67664d654e63644e6362614d4d605e5f4c4c4d495e5d5c5c5b44444844445a59583f3f5741563f3f5556554156), (64,0x6b6b6a5068507979784c4c4c4c4f6677764d4d754e634e62614d60654e634c4c4c62614b4b604a494c4c4d495e5d5c5c7473737372715958424270403e6f4042), (64,0x93929191913535348833339029298f80268e2d2c358d338c2b2a2929293028278b8b8a242422892c88858582878683858483828133807f26297e7d7c7b7a6b6a), (64,0x9c9e9d64649b9b939b9e9d9b9f9e9d6464649b9b9c9b9a5f995f5f999898737373717197967171716f6f6f6f6f6f716f6f95959494946764935f6493935f5f5f), (64,0x29298f30268e2d2c352c338c2b2a2929293028278b8b2424352c33292930267f2424ac2326222926abaaa9a8a7a7a7a669a569a4a4a36464a264649393a1a09c), (64,0x293028272626252423227f2429ac237e222926abaa6b6ba6504c4cb24c4c66b1b14e634c4c62626662494e634c6262b160495dafb0b0afafae35353488ad3390), (64,0xb7bab9b8b7b6b5b43535b33335353433ad33902929802929303026268d2c29298b8b8e2d2c892c888c2b2a858585822827878783838e2d2c358d338c2b2a2929), (48,0xd4d4dad4d9d6d6d5d8d5c6d4d7d2d7d2d6d0d0d5c6d4d3d2d1d0cfcecdcccbcac9c8c7c6c5c4c3c2c1c0b9bfbebdbcbb)]
def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | j+1, code => readWitness (code % 256) :: unpack j (code / 256)
def data : List Nat := encoded.flatMap fun (n,code) => unpack n code
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem check : zipAll (verified false)
    ((rawPrefixProfiles 0 0 1 0 5 6).filter (fits false)) data = true := by
  rw [E19TwelveDisjointTrim.prefix_trim]
  decide +kernel
end Prefix6

namespace Prefix9
def book : Lean.RArray Nat := (Lean.RArray.branch 3 (Lean.RArray.branch 1 (Lean.RArray.leaf 0x3677184d32e9b8eab156aef57cd0b881a6e4501b9bcd71ace81ab9b33342e20ae1113c28ef35c6b9eabc4250cd0b8819d4a0b5857f3d1ab3982c7c6afe7a35675a3fbad794f46ab0451c33af29e8d59ce271ab5e53d1ab4694964ebca7a35ad242645249cf46acea5231b11f9e8d6b516ca9d4a53d1ab39832cb09fe7a35675a0b2baa94f46a6bece5cea529e8d59c9e58ceaa53d1a94935ff7a94a7a35ad133daf5294f46acebbf89e1529e8d4d7e9902aca53d1ad5dafe05594a7a3569b910df97735c6b5c2221367ee6b8d59caaf60caa53d1a9494f39f694a7a35ab82bd3ed294f46acd886caf2ee6b8d6ac70d84cfdcd71ae7a2caf555f42e20) (Lean.RArray.branch 2 (Lean.RArray.leaf 0xf88e4133f735c6a5adec8267b29e8d671f90ff4bbcd71a9afd328be68a7a35abb5fd17cd14f46a6cfde67072d371d5a703cc995dcd71ad70c7970ffb9ae35cf55deeb36e85c4069ba21cc27f9e8d46cf6abd84ff3d1ab38fc9f709fe7a3534e5577f6514f46aac477b1eca29e8d59cdf7cd0d653d1ab3ad27bfb28a7a352d28f94b0d14f46a1f0da2afbb29e8d4b5adcbbf7653d1a9afb5b9d868a7a359c744efb0d14f46b5b10e13fbb29e8d59ce2b0bd9453d1a96b61ff5868a7a35ad2453ab0d14f46a58bc0efdca29e8d439de1dfb9bcd71ab39de9bf728a7a3566c4397ee6f35c6a1f11ce751de6b8d4b5bd9cea3453d1ad5c9e99d468a7a35) (Lean.RArray.leaf 0x1b3e77f1437cf46acea5abc286f9e8d4cecd9640c872c3a99c011c81974dc7555dd87293cd05c401ce8c05ecde6b8d4d7b9c360cba6e3aabddf793af342e2068ec18d766f35c6b3827ddc60cd0b880ce008f3dde53d1a9a4036c7b28a7a3555ac238f66f35c6a9b75d31eca29e8d43d09e52c3bcd71a9ac8e6a5868a7a359a04234b0ef35c6a58b5c05eca29e8d64fa75eac3453d1ad6a2fb7d868a7a3533b57869789cb0ea67046cd2f2d371d55785e1327341710339de82bcaca7a3534e9055c2514f46a1cef08af2ee6b8d59d77f5709453d1a9afd22212974dc7557bfe04abe685c40d1efd8830de6b8d6705f801999a171056ca2204feca7a35))) (Lean.RArray.branch 5 (Lean.RArray.branch 4 (Lean.RArray.leaf 0x55aa3cdc79735c6aac43adb8ef29e8d4d6a842351273d1aabd167463cb9ae359a1c668d467b5c6a6766ab974939e8d4d201772b5e53d1aaad60da23bca7a354dbad9cad794f46a6b679384c939e8d55ef690a75e53d1ab47ae4e0cbca7a359a373c2aa49cf46ab04843832f29e8d671d07dca1b23d1a9a6e82246afe7a351b3d9e58d5fcf46ace3f0ea1abf9e8d4d3951eeb5e53d1aab11d6e56bca7a3568f43619d794f46a6bed13aa4939e8d671d086549273d1ab3acfe3a1bca7a3558224ad33794f46ace4f0ef86f29e8d5a305f76cde53d1ad68988ab424e7a3533af2011437cb0ea69ba21b2889371d4cebc80450df3d1a8acaaf0f0aedae35) (Lean.RArray.leaf 0x2c5ad06ad794f46a5ad8250a4939e8d53e605b275e53d1ac9f4d522924e7a3568f3f2d33794f46b5a8b0c9d0939e8d4676b78459e1d71ab47a0d53a0f9ae3557acb70f41f35c6ad1ebf21e8029e8d56091443d0053d1ab49c9fd7a00a7a351b4803cca2875c6ad1f0179543e6b8d560998f2a87cd71a9afd39e7a00a7a359c7e52b4a1f35c6b576c179e8029e8d73a931468039e59ae75378328185f5b515955180d7db5c6a1ce8a0d5b2e6b8d5a3cfad6665cd71a99d69caf2afe7a353498b08e55fcf46a675e20996bf9e8d5575c5a7957f3d1a8d9eefbe6c147a351b3e682cb5fcf46acea58c396bf9e8d4cec5fb751273d1a9a3f436e3bca7a35)) (Lean.RArray.branch 6 (Lean.RArray.leaf 0x1b44d0d86eb0f46ace71398eb161e8d5a3d0c907bac3d1a99d6bebb99587a353477515732b0f46a675e223de561e8d5575d6adccac3d1a8d9f347f79587a3533ad6c1cd661f66a68fd94ff3161e8d557770a42bac3d1a9a72a40bac587a3556221a7f98b0f46aceb4802eb161e8d4d1e9cfa65187d9aabda587857587a3556a33fdaaa61f66a6900bc4eb161e8d5577d58e1bac3d1aa6dd6d13ac587a35347c07915461f66aaf7b490cb161e8d5a3d0d9d962c3d1aab53ff832a30fb351b3de271b2b0f46ace702c743161e8d53662c12862c3d1ab469064c8c587a354f97909918b0f46a9d03d63228c3ecd536e40b71de53d1a9ac8cff2924e7a35) (Lean.RArray.leaf 0x19cc162f7e0c3d1aa6a66e05bc987a356752829b3830f46a9a99c6ce6561e8d4d39742fb36c3d1aab22233b86d87a35675ac8becdb0f46ad1e97e3b9b61e8d5575d4d6de4c3d1ab3982b51e1987a35))))
def readWitness (i : Nat) : Nat :=
  ((book.get (i / 32)) >>> (63 * (i % 32))) % (2 ^ 63)
def encoded : List (Nat × Nat) := [(64,0x2e2d2c2b2a292827262524242321222121222021201f1e1d1d1c1b1b1a1917181716151413120f0f0e0c110a0908100f0e0d0c0b0a0904080706050403020100), (64,0x2c2b4e3229292f282e28284d27302c284c4b4a494746484746454544434242413c3f3e3c3d403c3f3e3c3d3b3c3b3a1e39391c38383736353429333231302f2c), (64,0x1776757474737271706f6e156d6c176b6a161669186867666564636261616036355f5f105e5d5c5b335a29305958575655545333323352303050512f504f2c2e), (64,0x2895944d289594944d4d30944c479345459290909145908f8e8e8d8c86868b706f186d8a158988878686858483838281807f6d7e15177d7c6b7b7a79786c6d77), (64,0x7d7c6b7b7a79786c6d7717a0756b6b7316699f6c15149e9d149c196868679b9a6161995f5f5f5f125e335a303098335230965554534e324e524e29509796964f), (64,0xb7b6b5b4b3b2b1b0a9afaeadacabaaa9a8a7a6a5a4a3a286868b838318196d8a1789868685838383826da117176b777488878686856f83838281807f6d7e1517), (36,0xb8b8c9c3babac8b8b8c7c5bfc3bdbac6b8c5c4c3c2babac1a7a7c0b4bfbebdbcbbbab9b8)]
def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | j+1, code => readWitness (code % 256) :: unpack j (code / 256)
def data : List Nat := encoded.flatMap fun (n,code) => unpack n code
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem check : zipAll (verified false)
    ((rawPrefixProfiles 0 0 1 0 5 9).filter (fits false)) data = true := by
  rw [E19TwelveDisjointTrim.prefix_trim]
  decide +kernel
end Prefix9

namespace Prefix10
def book : Lean.RArray Nat := (Lean.RArray.branch 3 (Lean.RArray.branch 1 (Lean.RArray.leaf 0x1b3def4e02e6f46ace6153dc05cde8d439cf5e30997571ab464f672132eae352b28659cf186f46a57eadb3848fde8d534848e70997571a879026abe72eae3568cbcb4c247ef46a58b4af1848fde8d53662f67091fbd1a968366abe63f7a354f914f4c247ef46b27d29e0f98fde8d6b48f2c1f31fbd1a99dabcbd63c358753382377ac853b8ea58bc0ad1c8fde8d439de15a3997571a9ac9e0301429dc7557bfe15c0d525c40d1ab809c8cbab8d59cef45a391fbd1a87c47292472eae352d6f65248c7ef46b27e68813dcbab8d6ae4f449231fbd1a9b3f9bc81429dc7569c1377e465d5c6b5c326e73dcbab8d59ce08e3091fbd1a96b5dba3e63f7a35) (Lean.RArray.branch 2 (Lean.RArray.leaf 0x675dfd60597ef46a6bf4ca3802fde8d671f94f17c37571ad5dafe8e00bf7a35cea4c51a00e7966b9d4de0ca0617d6d4cebc4578139bd1aaaebad7b22737a351b3ddf7cd828f46a69bb9e5c09cde8d46cf9a4f8139bd1ab3a9639702737a3556221b34667ef46a6766adb9e70de8d4d2017b7099fbd1a8cef8da2b3647a351c12d13bf386f46aaf7b4a764cfde8d46cf78ac3139bd1ab3984ea862737a3534e548cc267ef46aac475db84cfde8d59d69033099fbd1ab47a1b95933f7a3535f68ae67386f46ab0451e564cfde8d671d08a99ce1bd1ab39c4ebe133f7a3568d293db267ef46b5a484eace70de8d4ac9080780b9bd1a96296ef701737a35) (Lean.RArray.leaf 0x93e9ab567386f46b5a8b954ce70de8d4cebc8055df9bd1a8ced6f08b3c3ae3534dddde577e6f46a367cefeaefcde8d59d4b5795df9bd1a873a3019cdaeae3568f45eff30dd5c6a58b5c06732fde8d59ce2b0ce65fbd1aa7c8ebf9ccbf7a3533b365946686f46a6900db2732fde8d556b08e4e6d7571aab11dec9ccbf7a3534e55783997ef46a9b75d32732fde8d59d693e0e65fbd1aabdee687986eae352d28f94f417ef46a6b239a9e82fde8d668108d3d0d7571aac0e27a1ccbf7a352d6c3fef417ef46b38e89dfe82fde8d4d7dadcfd05fbd1ad6a2fb7fa0bf7a3534e90560597ef46a36900799450eb8d5a3e0336fc37571aac13326df86eae35))) (Lean.RArray.branch 4 (Lean.RArray.leaf 0x570ce7e939e1f66ace60adac7051e8d4676b46031b1571a873a28be142eae3568f42fb1885d5c6a9a99c74c89cde8d536e51cd199fbd1a959209c062737a352c52d150c4e6f46a5650b1ff670de8d4afd583fb99fbd1a962d2577733f7a354d98b0fee67ef46ace702dddccfde8d46fc29d7ace1bd1aa79953aef33f7a3568d20d4de67ef46a9f2f229bccfde8d4ceb5f6d9139bd1a9a3ba8cb22737a3533b1c3353386f46a68fd9668ccfde8d556aa04d1a17571a9ac458ca99c37a3557b3e48c685d5c6b345af91a6acab8d536eb6b7099fbd1a9ac8d07b39c37a359a373d3bf386f46a58b5a2f84cfde8d4b5b04e59ce1bd1aa7cc0bed933f7a35) (Lean.RArray.branch 5 (Lean.RArray.leaf 0x68f4367658b0f46aabaea6b6f261e8d4d3741037e0c3d1ab3982c5efc187a351b44cfcb5430f46ad1e96f842861e8d4ceb4e48de0c3d1a9a4c5829bc187a3533af1011d830f46aabae2cc6f061e8d46cf99fc760c3d1a99d693e48df0fb35347e862bde30f46aabbafc79e861e8d4d3951c28f8c3d1aab10eb15ef187a35675a3f0a3e30f46a68f45f2bb3c3ecd55f583fb3d0c3d1aab624f6b77f0fb3534805d1a3e30f46aab583527bc61e8d536eb6468f8c3d1a9a3e03421cf0fb3557bda3793e30f46ad1eb9221fc61e8d55a9ff7e4e787d9a8d9ecf0efc187a3567389bba3e30f46aac475a347c61e8d5a3d0d5a4f8c3d1aac1146b49f187a35) (Lean.RArray.leaf 0x69bb9ddde561e8d59d4b1bbbcac3d1a8da2686c37587a3568f43241eeb0f46a9a99c6ce6561e8d4d39742fb36c3d1aab22233b86d87a35675ac8becdb0f46ad1e97e3b9b61e8d46cf789c6cac3d1ab3984e88d9587a3567389cc758b0f46a675e223de561e8d5575d6adccac3d1a8d9f347f79587a3534e5481758b0f46aac4434ff3161e8d59d69005d62c3d1a9a402f13ac587a3555df56386eb0f46aac475c4eb161e8d4d1f01e455187d9aabded2432c587a35))))
def readWitness (i : Nat) : Nat :=
  ((book.get (i / 32)) >>> (63 * (i % 32))) % (2 ^ 63)
def encoded : List (Nat × Nat) := [(64,0x1c1b1a19161516161501011418141400131700151416150101140013000012110011100f0e0e0d09090c0b0a0a07080709070707080707060505040302010000), (64,0x3e3e403f3e3d3c3c3b3a2d2d2c24393938373635342b332429283231302a2b2a292f2e2828262d2d2c242b2a29282726262524232221211f201f1e1e161d0101), (64,0x4d4f504d4a4a535251565056565055554a4c4b4a47544a47475352514f504f4e4d4d4a4c4b4a494548454645484745464445444343423f3f41413e3e3e403f3e), (64,0x2d3535346b6a692b332429686728663231302a2b6529642e2828632625622a24236160235f2926285e5d5d5a5d5d5c5b5a5b5a59594f584d4f584d4d57574f4e), (64,0x397d36352c34292b7c297b39397a35393938353635342b79292b3329292828652a28287878382d772d2c743372726f7675307374737271706f6f6e6d6c393938), (64,0xb1b0afaeaeadadacabaaa9a8a7a6a59fa4a3a2a1a09f97979e9d849c919b839a999897969594939291908f8e8d818c8b8a898887868584838281807f35357e39), (25,0x9cb6a8acafa8a8aaaa9eb6a8b5afb1b4afb3aab2aaa9a8b1b0)]
def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | j+1, code => readWitness (code % 256) :: unpack j (code / 256)
def data : List Nat := encoded.flatMap fun (n,code) => unpack n code
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem check : zipAll (verified false)
    ((rawPrefixProfiles 0 0 1 0 5 10).filter (fits false)) data = true := by
  rw [E19TwelveDisjointTrim.prefix_trim]
  decide +kernel
end Prefix10

namespace Prefix12
def book : Lean.RArray Nat := (Lean.RArray.branch 2 (Lean.RArray.branch 1 (Lean.RArray.leaf 0x564447344452f46ad1e97fb608a5e8d4cecd5b73ce1bd1a9a51456e02297a3555df5d444452f46aac4761fd88a5e8d4d39745f0114bd1aab22ed6e02297a353591a0f67386f46aafbfa27608a5e8d5a3d733d6114bd1acd1b9e9df9c37a352d6c13967386f46ab04849eb08a5e8d64fa6ad59ce1bd1ab3ad64be02297a35693913958452f46b5a8b954ce70de8d4d3777795df9bd1a8d9f3bfabbf37a356752d5e577e6f46a69cbc066eea5e8d55917a64ddd4bd1ab3ad6c19bba97a3535b3f94f1f52f46ab039afe6eea5e8d4d7dcffbc7d4bd1ace3a6bd78fa97a35ad467faf1f52f46acebbfab7e53ff8d4d7e9945e6a7ff1ad5dafe8bcd4ffe35) (Lean.RArray.leaf 0x347c068439e1f66aaf7b46f27c61e8d5a3d0d5a4f8c3d1aab53fefc9cf0fb355623ad1a3e30f46ad1a524327c61e8d53e605864f8c3d1aa741384c9cf0fb35675282d615fcf46a69bb9e5c09cde8d46949ae03139bd1a959209c062737a3555d75af644e6f46a58a5a2a189cde8d46cf78ac3139bd1ab3984ea862737a3534e54aeec452f46aceb485dd88a5e8d536eb73fb114bd1ab47a1ca6e2297a352b2858ffb386f46a6900c1fd88a5e8d4b16b4e7b114bd1ab39c4fcf62297a351bf0a75eb386f46aaf7b4ebb88a5e8d5a34a57f7114bd1aa7cc0cfee2297a3533af115e04e6f46a9a99c74c89cde8d46cf9a4f8139bd1ab3a9639702737a35)) (Lean.RArray.branch 3 (Lean.RArray.leaf 0x1b3de271b2b0f46a58b494743161e8d5588869fe62c3d1ab39c0b1d0c587a352bf5604a18b0f46a9aa8b0b65d61e8d53662c12862c3d1a95f884da0a30fb354f32a6a918b0f46ad1a419323161e8d53533702de4c3d1ab3a9414d9c187a351b44cfcb5430f46ad1e96f842861e8d536e408af78c3d1a99d69c91bc187a353498b0537830f46a675e2023b061e8d5575c598de0c3d1a8d9f33f8ec187a3533ad27c91be1f66a68fd0c57bc61e8d55775f8f3d0c3d1a9a72a3851f187a355621d62bde30f46aceb47e147c61e8d4d1e8be576787d9aabeb07f67a187a3556c49ed6efe1f66a6900ba347c61e8d556b06a4f78c3d1aa6dd6c8d1f187a35) (Lean.RArray.leaf 0xceb5917d9b61e8d5575d4d6de4c3d1a9a6ee77779587a356752c6eef2b0f46a3689a1b0dd61e8d5a3d0c907bac3d1aa6a671b399587a3533af111ef2b0f46a367cd1fde561e8d536e519fe62c3d1a9a72a40bac587a35675a401758b0f46ad1e86cecb161e8d4ac904d06cac3d1aaaebad5b99587a35)))
def readWitness (i : Nat) : Nat :=
  ((book.get (i / 32)) >>> (63 * (i % 32))) % (2 ^ 63)
def encoded : List (Nat × Nat) := [(64,0x42850a0327c8103c60a9d386cd193040b962a54a12224c90f224078e183460b102050910284880e1c2860a14509101c2860a101820204080), (64,0x870a0c07ef9ebc76e9cb84285bb64281010208509020d1a226ad1a3362c98b05e7d72f3eb972c58b4d2c58ad51b34a4d284e992a5488d1a2), (64,0xd99b5e3c9ab1e9cfa33e0cd932e4bb8f162c382fdebb72b5bb566c57ad3a7559932a48a71a94e9b324518cf684f9d3664b95264478d1623d), (17,0x54d99b5eecd9b666d7bb766cd9f3ed)]
def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | j+1, code => readWitness (code % 128) :: unpack j (code / 128)
def data : List Nat := encoded.flatMap fun (n,code) => unpack n code
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem check : zipAll (verified false)
    ((rawPrefixProfiles 0 0 1 0 5 12).filter (fits false)) data = true := by
  rw [E19TwelveDisjointTrim.prefix_trim]
  decide +kernel
end Prefix12

namespace Prefix17
def book : Lean.RArray Nat := (Lean.RArray.leaf 0x367cd1fde55ebed59cc162f7e0bd7dab3ad645f66d7afb51b3e682cb5fb5f6aceb47f75af26bed4cebc40328ce27100d3a4a265afdafb533af104cb5fb5f6a69ba0891abf6bed47361788e45e031a9a72a3dd6bc9afb567389c6ad7935f6b9baf7ae69a4018d4ceb4e4790ce27100d9ecf2c6afcc37533af2011437b5f6a39b72a6f3dec67d59cef4dfb94461ba9a72abbfb289afb5cea4c8675a9e33eb9baf9a6fb54018d59ce271ab5e461bae752a77a4d4f19f5)
def readWitness (i : Nat) : Nat :=
  ((book.get (i / 32)) >>> (63 * (i % 32))) % (2 ^ 63)
def encoded : List (Nat × Nat) := [(33,0x16b569183e6d6494720a307b9ac5a928398a418820)]
def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | j+1, code => readWitness (code % 32) :: unpack j (code / 32)
def data : List Nat := encoded.flatMap fun (n,code) => unpack n code
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem check : zipAll (verified false)
    ((rawPrefixProfiles 0 0 1 0 5 17).filter (fits false)) data = true := by
  rw [E19TwelveDisjointTrim.prefix_trim]
  decide +kernel
end Prefix17

namespace Prefix18
def data : List Nat := [
  7445122160349420021, 3718933970574754677, 7411465532287026741, 1597981572496011189, 1554322478031089589, 3718933970574815157, 981487130724446133, 7416274777801033269, 7416274777801033269, 1905774441183227829, 1905774441183227829, 1862115346718306229, 1862115346718306229, 7416266687265441333,
  3723668089686896565, 1905766350647635893, 1039257954369472053, 3723668089686896565, 1904714328191446965, 1862107256182714293, 953156386663083957, 1862107118586383904, 981561101335572405, 3723742827815350197, 3717807842063265717, 1904714192747212725, 981560965891338165, 3717770278862303157]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem check : zipAll (verified false)
    ((rawPrefixProfiles 0 0 1 0 5 18).filter (fits false)) data = true := by
  rw [E19TwelveDisjointTrim.prefix_trim]
  decide +kernel
end Prefix18

namespace Prefix20
def data : List Nat := [
  3723743234148052917, 3723743234148052917, 1904714328191446965, 981561101335572405, 3723742827815350197, 3722615931786473397, 1904714192747212725, 981560965891338165, 3722578368585510837]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem check : zipAll (verified false)
    ((rawPrefixProfiles 0 0 1 0 5 20).filter (fits false)) data = true := by
  rw [E19TwelveDisjointTrim.prefix_trim]
  decide +kernel
end Prefix20

namespace Prefix24
def data : List Nat := [
  1904722418726978421]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem check : zipAll (verified false)
    ((rawPrefixProfiles 0 0 1 0 5 24).filter (fits false)) data = true := by
  rw [E19TwelveDisjointTrim.prefix_trim]
  decide +kernel
end Prefix24

namespace Prefix33
def data : List Nat := []
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem check : zipAll (verified false)
    ((rawPrefixProfiles 0 0 1 0 5 33).filter (fits false)) data = true := by
  rw [E19TwelveDisjointTrim.prefix_trim]
  decide +kernel
end Prefix33

namespace Prefix34
def data : List Nat := []
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem check : zipAll (verified false)
    ((rawPrefixProfiles 0 0 1 0 5 34).filter (fits false)) data = true := by
  rw [E19TwelveDisjointTrim.prefix_trim]
  decide +kernel
end Prefix34

namespace Prefix36
def data : List Nat := []
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem check : zipAll (verified false)
    ((rawPrefixProfiles 0 0 1 0 5 36).filter (fits false)) data = true := by
  rw [E19TwelveDisjointTrim.prefix_trim]
  decide +kernel
end Prefix36

namespace Prefix40
def data : List Nat := []
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem check : zipAll (verified false)
    ((rawPrefixProfiles 0 0 1 0 5 40).filter (fits false)) data = true := by
  rw [E19TwelveDisjointTrim.prefix_trim]
  decide +kernel
end Prefix40

namespace Prefix48
def data : List Nat := []
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem check : zipAll (verified false)
    ((rawPrefixProfiles 0 0 1 0 5 48).filter (fits false)) data = true := by
  rw [E19TwelveDisjointTrim.prefix_trim]
  decide +kernel
end Prefix48

theorem checkPrefix (m : Nat) (hm : m ∈ farTwoMasks) :
    ∃ is, zipAll (verified false)
      ((rawPrefixProfiles 0 0 1 0 5 m).filter (fits false)) is = true := by
  simp only [farTwoMasks,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, Prefix3.check⟩
  · exact ⟨_, Prefix5.check⟩
  · exact ⟨_, Prefix6.check⟩
  · exact ⟨_, Prefix9.check⟩
  · exact ⟨_, Prefix10.check⟩
  · exact ⟨_, Prefix12.check⟩
  · exact ⟨_, Prefix17.check⟩
  · exact ⟨_, Prefix18.check⟩
  · exact ⟨_, Prefix20.check⟩
  · exact ⟨_, Prefix24.check⟩
  · exact ⟨_, Prefix33.check⟩
  · exact ⟨_, Prefix34.check⟩
  · exact ⟨_, Prefix36.check⟩
  · exact ⟨_, Prefix40.check⟩
  · exact ⟨_, Prefix48.check⟩

theorem witness (p : List Vertex) (hp : p ∈ rawProfiles 0 0 1 0 6) (hf : fits false p = true) :
    isolatedSingleton p = true ∨
      ∃ (six : Bool) (s order pack : Nat), (six = true → false = false) ∧
        witnessOK six s order pack p = true := by
  obtain ⟨m,hm,hp⟩ := mem_rawPrefixProfiles 0 0 1 0 5 p hp
  obtain ⟨is,hcheck⟩ := checkPrefix m hm
  obtain ⟨w,hw⟩ := zipAll_exists _ _ _ hcheck (List.mem_filter.mpr ⟨hp,hf⟩)
  exact exists_verified false p w hw
end Table00106

namespace Table01006

namespace Prefix3
def book : Lean.RArray Nat := (Lean.RArray.branch 1 (Lean.RArray.leaf 0x19dd4545b65e744036888ef65fbce8806fbbbb8dd6eed100d6faec597ef3a201bf0bd46d7de7441382b3a7b2fbce8806d1010d23f79d100d67244e47ef3a201bdfa85837de744126f314e36fbce8806785193f36eed10337152bfbaaf3a2017a9665cbd5e74401e8124b97abce88156b04e3dd579d104e0243a0eeaf3a201b440327755e7440359c8f1eeabce8806f7e9d2c7579d1049bcc4b24eaf3a20159bc654133bb4403598e1422abce8806f774172f579d104dfd67065eaf3a2066c07988005e74401e3cccca90bce88134844e600179d100739e3c4002f3a200e0edd98005e74401e407aa750bce8824de61d29a179d100cf09b348b2f3a20) (Lean.RArray.branch 2 (Lean.RArray.leaf 0x582263b46ade744037bf6e1f55bce8824fc07a542b79d100c081b7fd56f3a209c7a95e50ade7440367bbe7993dce8813ccaf44e5779d1034691181caef3a2066c1033c8fde7440d1a3bf79ebbce8813e5d8ef3d779d1049f7a304dbef3a2019df238fcfde74401e409a306bbce8803e14dc20d779d1049f7caf6caef3a2066c1022f755e7440d1a3bd5fb6bce8813e5d8abf6d79d1049f7a27e4eaf3a200f84f2b47b5e744127dea333b6bce880ac90403327b9d103379ddbd97ef3a200f40cf54be5e744068ed089cd3dce8806b761a733f79d100df7732c3bef3a209c0be40877de74401e81ad60efbce88156b052723f79d10159120d4b3e5da20) (Lean.RArray.leaf 0x19cc15a58a7b9d1026a60b2f34f73a204d54558b2fde7441271546e63d1ce8806949a03327b9d102bdede85856f3a2068f44efb0ade744127153ec0afbce8819b8a9a323f79d10347a05da356f3a20)))
def readWitness (i : Nat) : Nat :=
  ((book.get (i / 32)) >>> (63 * (i % 32))) % (2 ^ 63)
def encoded : List (Nat × Nat) := [(64,0x543d5aa52794274c94f2448911994484b96407cf1d3470d9a3260b962a507931e4888d183c70d203c70d182c509101c2060a080840608080), (64,0x527944352794433878dc4870a099806603f68a599c7cf4f3c76e949e50e0e1e36e5c1a6e65b3568a599e64c0f3160507ae5e3d72d583c7ab), (15,0x1262c1907a1ba6f20f388ee6345)]
def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | j+1, code => readWitness (code % 128) :: unpack j (code / 128)
def data : List Nat := encoded.flatMap fun (n,code) => unpack n code
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem check : zipAll (verified false)
    ((rawPrefixProfiles 0 1 0 0 5 3).filter (fits false)) data = true := by
  rw [E19TwelveDisjointTrim.prefix_trim]
  decide +kernel
end Prefix3

namespace Prefix5
def book : Lean.RArray Nat := (Lean.RArray.branch 1 (Lean.RArray.leaf 0x1affab40f4327440cde888561b64e88070442bf270c9d1007a0ac024e193a2017cbcf549c327441386bd5e6b864e880d262c1391f09d100d7fd94e56d93a201c11125855b274402f97ad60ab64e88157390271b6c9d104e1be49ebad93a2033ad41a9459fb4402b31249b2864e8806d1340ac36c9d100e088d71a9c7da201b01898b0db274403825d28d6b64e88270567d80d6c9d100b7fa89e36d93a2016bc0a9c6db274402f9ad4b02b64e882701229c656c9d104e1708042ad93a2066e32e2f533274402f9724b93664e8815738fe3d4cc9d100b7fa817a9993a2016bc098f533274402f9ad295f664e88270122591ecc9d100acddcce8a193a20) (Lean.RArray.branch 2 (Lean.RArray.leaf 0x55d7165e47c27441382b46e5f8c4e8815f7fa42ba2c9d10347a6bd574593a2068f40dd708b27440b044cbae1164e8805f35e43e22c9d104e3d8f4a74593a201b3e67eca7c27440675a723c8f84e8805662279300c9d102aefaac586d93a2057bdbd1373b27440d1e89e06e764e8819b8cbcf1b6c9d10347a05de69d93a20582263bcd3b2744138f48c132b64e880566249bef83ed1049f80f4eb9d93a201599a39c7e3274401e84f2302764e8803e16fee04ec9d104e3d4af6b9d93a2068f40aafb9327440b044c55f7264e88271e913f1ecc9d100c0857f57d993a209c7a5199b9327440675a63851c84e880cebc40329f09d1019d8bba0be713a20) (Lean.RArray.leaf 0x33a9414b03e13a2055dd7e9cadb274406b1fcc4b38c4e8815eef98944ec9d104e1707f359313a20)))
def readWitness (i : Nat) : Nat :=
  ((book.get (i / 32)) >>> (63 * (i % 32))) % (2 ^ 63)
def encoded : List (Nat × Nat) := [(64,0xa9c2274c94224460c22446890a03e44f1d386cd171064c112e5cb881858a8a1240a13244480d1e3868c1628480101c2060a080840608080), (64,0x2239ebc1ac463b74b9cb842dc8b642d4c113c5d93210cca21227990f68399b21ac4ab018c17ae42b552b22a961152a10ab1ea941152a0387), (47,0xde23142dc89162f10b722458b232fcc43230a0b280fc8b268cdf216e45e3642d4c113c5de3c10f468f)]
def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | j+1, code => readWitness (code % 128) :: unpack j (code / 128)
def data : List Nat := encoded.flatMap fun (n,code) => unpack n code
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem check : zipAll (verified false)
    ((rawPrefixProfiles 0 1 0 0 5 5).filter (fits false)) data = true := by
  rw [E19TwelveDisjointTrim.prefix_trim]
  decide +kernel
end Prefix5

namespace Prefix6
def book : Lean.RArray Nat := (Lean.RArray.branch 1 (Lean.RArray.leaf 0x93f01ea1a81c7440675e2021b858e880677c8e71b471d100d80c4c7a10e3a200f42791c481c74403689a05e8438e88271ea57c6a071d100b5e0550510e3a2016ff5140a21c74401f0b7f789038e88271e94aac2071d1019d6bb0d3e963a2033af111df6ac744067637732d798e8806bffbe638c71d10337a229e2e4e3a200f415915eb1c744038229ea91638e880d1dd4558dab1d100d7ffb7a4e4e3a201c1156b0449c7441381962208938e881577d5a717271d104d1bab2c024e3a2033ad86013489b44033bc249b0638e8806d1344f17271d100e08af9da13cda201b018a9c5c9c74403825d4b00938e882705681c61271d100cf09cce818e3a20) (Lean.RArray.branch 2 (Lean.RArray.leaf 0x57dfea1c379c7440d1e9b1786f38e881608cc2f0de71d100e097c87bbce3a209c7b1fa6379c744069bb9ddbed58e880ceb5f5d8dab1d102bdedf12614e3a2068f45014c29c7440b04550298538e88271ea29861271d100e2b187c024e3a209c7a96fec29c7440367ccfe1b858e880ceb4e489f0b1d100cef04f2578e3a201affb2a0e21c7440382224b91438e88270b840322871d104e1be4a0d50e3a2066f4442f421c7440abbeab1e8438e880704ba52ba871d102bdede8bd40e3a2068f44f07a81c7441382b3ec8d438e8819b8cbd028871d102ae72050510e3a2068f40bc1081c7440b044c7821038e88271e918372871d100cef0937d67cda20) (Lean.RArray.leaf 0x19d4b1bb7dab1d100d9f347efb563a2055d75ab636ac7440abbb85e93938e880d640a9f62d31d102bde153e814e3a203498b0527c2c7440abbafd41c438e880d63f98a74331d102bddf314a40e3a209c2e0feae6cc7440abae2cc4f858e88270568ddcc331d10159209a05b563a201b444aaf1c9c7440cde77d5e3938e881a3d148bbde71d102bdee01f7bce3a20)))
def readWitness (i : Nat) : Nat :=
  ((book.get (i / 32)) >>> (63 * (i % 32))) % (2 ^ 63)
def encoded : List (Nat × Nat) := [(64,0x52a13a64a91197468909e406ce9a367cd163278e9c3664d163260b962a50992221480e1e3858d181458b162848202104070c142010608080), (64,0xaf9eb578f1d937415c93603029016ddbb8261483706241386e042b76cd49a0047428266d199e646989e60bcd2b5c9d3ad50b0f1a569ce2a), (64,0x1b3c64e0b366373cc8d1a4a9e5c65f28d49909e3c6349d5288a4c9ba0a15f3e731180c87085c18301c93603029016f9f0a7e0418504fdf01), (21,0x507545290264e8050a142907cf89d00a14837)]
def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | j+1, code => readWitness (code % 128) :: unpack j (code / 128)
def data : List Nat := encoded.flatMap fun (n,code) => unpack n code
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem check : zipAll (verified false)
    ((rawPrefixProfiles 0 1 0 0 5 6).filter (fits false)) data = true := by
  rw [E19TwelveDisjointTrim.prefix_trim]
  decide +kernel
end Prefix6

namespace Prefix9
def book : Lean.RArray Nat := (Lean.RArray.branch 1 (Lean.RArray.leaf 0x337e3cdc7bda74406b1fccb022b4e880ce004f2b6f69d101a402ec564ad3a203591bd46715a7441382b474ae2b4e8803e1b054d0769d104e3e109e98ad3a2034dd0408c7c2744069ca8ef592b4e8819d68fdeb2569d10169474a338ad3a200f86c47a915a744138f51b2ae2b4e8819d67f0d0a569d101afb31f7e8ad3a206727873c295a7440524d61efa2b4e882b465f55b4569d1019c011c7b4ad3a202d6c2fe6715a74415b221fba62b4e880d7da9cd9c569d1056c431e148ad3a20ad2443a6715a7440ceb3f64e1db4e880d7d98b8adb69d103393c317876d3a202926afeab6da74415a32f8936db4e882b5168a8adb69d10568996d55b6d3a20) (Lean.RArray.branch 2 (Lean.RArray.leaf 0x68f4121c445a7440ce60b1718f84e880d262c1391f09d1019d8bf4e9b313a20347e869c695a7440ac43ad38d2b4e880d63f98967189d102bddf31af2ad3a209c2e0fe6b2627440ab583608d2b4e88136eb662b2569d101ac8de89fe313a2057bdbd24455a7441382b46e5f8c4e8806cf678631f09d102b11d6c564ad3a2068f44f14455a7440b0454e288ab4e88271ea358bf189d10162d681564ad3a2067389c2ac95a7440d1ebd21548b4e8816091042a9169d10349c97d5522d3a2093f01645715a7440d270cbad88b4e882b52fc93b4569d101afb3953a22d3a20ad911e94a45a7440675a723c8f84e880cebc40329f09d100d9f33f653e13a20) (Lean.RArray.leaf 0x19d4a0a581f09d1026dc814e34ad3a20)))
def readWitness (i : Nat) : Nat :=
  ((book.get (i / 32)) >>> (63 * (i % 32))) % (2 ^ 63)
def encoded : List (Nat × Nat) := [(64,0x24b15aa16a542722453264a31224468d0a24280f963c74e162a6ca1b3464c172c54a092624911203c70d182458a14244070c182840608080), (64,0x4104b155e850168055fa1425df1656bd13d4281e3b2ce8ab970bdb9c6cd5a335ec98ab60bd72d428501654890a03e58f1d3858a9b54a8d29), (3,0x810a1)]
def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | j+1, code => readWitness (code % 128) :: unpack j (code / 128)
def data : List Nat := encoded.flatMap fun (n,code) => unpack n code
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem check : zipAll (verified false)
    ((rawPrefixProfiles 0 1 0 0 5 9).filter (fits false)) data = true := by
  rw [E19TwelveDisjointTrim.prefix_trim]
  decide +kernel
end Prefix9

namespace Prefix10
def book : Lean.RArray Nat := (Lean.RArray.branch 1 (Lean.RArray.leaf 0x1b3e68fdf6ac744066fd0268d588e880d640aac00111d104e0ad25b60223a202c5ad13c18447440d1ebd437e688e8816091086fcd11d1049f80bab60223a20693930bbf34474415a986d4d8088e880b5b0febccd11d1019c011c9cee23a2035f6b6ff334474415b223f4be688e880cebc4477dab1d101a6ee776fb563a20338014dc2ac474406900bd383088e880d646f95f0111d100d9ef1385b563a2034e5488c18447440ceb481183088e880b4a3a95f0111d1007c3613248623a209c7a8ea6c0447440ce713a783088e880b5b0c3df0111d10569549ab60223a202af5239c28c474406bed508f8088e882b49112df0111d1056a2f403e0223a20) (Lean.RArray.branch 2 (Lean.RArray.leaf 0x33af1010dc2c7440367ccfe1b858e880cec5fa85ab31d101a3f43504ee23a2034e5477efdc47440ac43ad413b88e8819d68fdfbf711d101ac7f314e8663a2057bbe63a19c47441385c1fd5cd98e880d201763bf711d102ad60d844ee23a204dbad98efdc474406b237a306198e8815ef6f4a1e711d104e0ad1bb98663a201b3d9e1cfc2c7440ce71385dfb88e881588eb63bf711d10347a278c3ce23a205822a71879c4744138f51ace6198e880ac904d02dab1d10162968885b563a202af516feeac4744057eac17db088e880b1692abb6111d10339c0b576c223a202d06c07a80447440d1a7807d6688e8813e6510facd11d1019d6bebb1b563a20) (Lean.RArray.leaf 0x19d4b1bb7dab1d1026dca37a2c223a2068f4567433447440ce613a216d58e88158886bd16111d1026908d8894623a205623ae9c184474406b237c4a9698e8815ef6f8d65111d10347a2812ca223a2034dd040cfc2c7440ce60b179f858e880ceb4e489f0b1d101a4c58293e163a20)))
def readWitness (i : Nat) : Nat :=
  ((book.get (i / 32)) >>> (63 * (i % 32))) % (2 ^ 63)
def encoded : List (Nat × Nat) := [(64,0x44890a0227cf0b3a3c70b1434d1a386439b0c682992e605172e58a15284c992244480b1e3858a1a24688182c50904201070c142030408080), (64,0x19283113e2e48a883a4478d1623f7f0e13b5cb20c07ef9ebc76e9cb86eb1b3568cd93158c17ae5ab15aa2244890162cd1a52a12a74c95223), (20,0x207c891213450b15108913e2e60b922a5cb)]
def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | j+1, code => readWitness (code % 128) :: unpack j (code / 128)
def data : List Nat := encoded.flatMap fun (n,code) => unpack n code
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem check : zipAll (verified false)
    ((rawPrefixProfiles 0 1 0 0 5 10).filter (fits false)) data = true := by
  rw [E19TwelveDisjointTrim.prefix_trim]
  decide +kernel
end Prefix10

namespace Prefix12
def book : Lean.RArray Nat := (Lean.RArray.branch 1 (Lean.RArray.leaf 0x34a2898edb987440ab9c8e10f730e8815917663b6e61d101ac8de8c18663a2057acae90e1987441382b46ee6198e881584a6b0bee61d10347af48ba0cc3a20582441174198744127e02c2e6198e880ac904d02dab1d10162968885b563a2034e54aaeb61874406766ab955130e880d20182fad861d10162d69af5b0c3a2067389f5eb61874406b2380f4bc30e880cebc4477dab1d100d9f347efb563a2033a240dc0898744069451537ec30e880d39744efd861d101694763d2f0c3a2035b3ea579e187441386fa16d3c30e880715d11e97861d104e3e12388f0c3a20675ac93bf61874415b2226223c30e880d7dcc3de7861d1056a3385bcf0c3a20) (Lean.RArray.leaf 0x1a6ee776fb563a206752c6edf6ac7440d1e9b1aae430e88159111bd0d861d100d9ef1385b563a205622a3a436187440ceb4855d6c30e881a3d159f27061d102aefae821b0c3a205623b0beb61874405a0d80901698e8815ef712327061d103469e0238e0c3a206752829a3c2c7440d1e9af90af30e88159100a81ee61d1019d69c913e163a203498b0527c2c7440675e2021b858e8806cf99fc370b1d1019d8bf50b5663a2034a0b2a07b98744069cba05db730e881584636a1ee61d1033ad64176dcc3a20358fe629d0cc7440afbc2473ef30e881a3d048a38661d104e1707f573663a20))
def readWitness (i : Nat) : Nat :=
  ((book.get (i / 32)) >>> (63 * (i % 32))) % (2 ^ 63)
def encoded : List (Nat × Nat) := [(64,0x86caeaa689e69648e28607de75c6d86996175955544d338e49140f38838534c2472ca2431c81c61440450440c1081040), (49,0x3c33cec30cc34df3b0c90fa34d309e49e43d755784f7db5474cf2c70aaaa6f9a4baaa66b64)]
def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | j+1, code => readWitness (code % 64) :: unpack j (code / 64)
def data : List Nat := encoded.flatMap fun (n,code) => unpack n code
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem check : zipAll (verified false)
    ((rawPrefixProfiles 0 1 0 0 5 12).filter (fits false)) data = true := by
  rw [E19TwelveDisjointTrim.prefix_trim]
  decide +kernel
end Prefix12

namespace Prefix17
def book : Lean.RArray Nat := (Lean.RArray.leaf 0xce60b1718f84e880d9f33f653e13a209b71f6815fb4e8833ad1fbd64ad3a209b720538d2b4e88347a090e222d3a20675e20194f84e882aeb878147213a20367b3c318f84e881a72a3bd64ad3a20ac439e815fb4e88339c4e1564ad3a20675a723c8f84e881a4c582723e13a20abae2cbc8f84e8819d693e16f2c7b2068fd0d38d2b4e882ad51e5d27ed3a20ac43ad38d2b4e881a3d17e108a87b20af77cc6bcab4e88347a278a22ad3a20ad4c5f3fcaa1ec82ad60d8234ad3a20af7b7a488ab4e882b54034722a87b20)
def readWitness (i : Nat) : Nat :=
  ((book.get (i / 32)) >>> (62 * (i % 32))) % (2 ^ 62)
def encoded : List (Nat × Nat) := [(37,0x18c66d39cb10bd88bad2739460f711ac5a928398a418820)]
def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | j+1, code => readWitness (code % 32) :: unpack j (code / 32)
def data : List Nat := encoded.flatMap fun (n,code) => unpack n code
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem check : zipAll (verified false)
    ((rawPrefixProfiles 0 1 0 0 5 17).filter (fits false)) data = true := by
  rw [E19TwelveDisjointTrim.prefix_trim]
  decide +kernel
end Prefix17

namespace Prefix18
def data : List Nat := [
  3161209294614051360, 2778876587832130080, 3781378898296715808, 3103276436612594208, 3092756175932242464, 3718933833016556064, 981486993166187040, 3781382365669112352, 3781382365669112352, 3103276436612594208, 2800292813439384096, 3092756175932242464, 2785038433646950944, 3781378898296715808,
  3723667952128637472, 3103272391344798240, 1905766213089376800, 3723667952128637472, 981560963777313312, 3092752130664446496, 1862107118624455200, 1862107118624455200, 981560963777313312, 3723667952128637472, 3717807839949240864, 981560963777313312, 1904714190633187872, 3717770276748278304]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem check : zipAll (verified false)
    ((rawPrefixProfiles 0 1 0 0 5 18).filter (fits false)) data = true := by
  rw [E19TwelveDisjointTrim.prefix_trim]
  decide +kernel
end Prefix18

namespace Prefix20
def data : List Nat := [
  3723743096589793824, 3723743096589793824, 981560963777313312, 981560963777313312, 3723743096589793824, 3722615929672448544, 981560963777313312, 1904714190633187872, 3722578366471485984]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem check : zipAll (verified false)
    ((rawPrefixProfiles 0 1 0 0 5 20).filter (fits false)) data = true := by
  rw [E19TwelveDisjointTrim.prefix_trim]
  decide +kernel
end Prefix20

namespace Prefix24
def data : List Nat := [
  3722615929672448544]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem check : zipAll (verified false)
    ((rawPrefixProfiles 0 1 0 0 5 24).filter (fits false)) data = true := by
  rw [E19TwelveDisjointTrim.prefix_trim]
  decide +kernel
end Prefix24

namespace Prefix33
def data : List Nat := []
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem check : zipAll (verified false)
    ((rawPrefixProfiles 0 1 0 0 5 33).filter (fits false)) data = true := by
  rw [E19TwelveDisjointTrim.prefix_trim]
  decide +kernel
end Prefix33

namespace Prefix34
def data : List Nat := []
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem check : zipAll (verified false)
    ((rawPrefixProfiles 0 1 0 0 5 34).filter (fits false)) data = true := by
  rw [E19TwelveDisjointTrim.prefix_trim]
  decide +kernel
end Prefix34

namespace Prefix36
def data : List Nat := []
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem check : zipAll (verified false)
    ((rawPrefixProfiles 0 1 0 0 5 36).filter (fits false)) data = true := by
  rw [E19TwelveDisjointTrim.prefix_trim]
  decide +kernel
end Prefix36

namespace Prefix40
def data : List Nat := []
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem check : zipAll (verified false)
    ((rawPrefixProfiles 0 1 0 0 5 40).filter (fits false)) data = true := by
  rw [E19TwelveDisjointTrim.prefix_trim]
  decide +kernel
end Prefix40

namespace Prefix48
def data : List Nat := []
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem check : zipAll (verified false)
    ((rawPrefixProfiles 0 1 0 0 5 48).filter (fits false)) data = true := by
  rw [E19TwelveDisjointTrim.prefix_trim]
  decide +kernel
end Prefix48

theorem checkPrefix (m : Nat) (hm : m ∈ farTwoMasks) :
    ∃ is, zipAll (verified false)
      ((rawPrefixProfiles 0 1 0 0 5 m).filter (fits false)) is = true := by
  simp only [farTwoMasks,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, Prefix3.check⟩
  · exact ⟨_, Prefix5.check⟩
  · exact ⟨_, Prefix6.check⟩
  · exact ⟨_, Prefix9.check⟩
  · exact ⟨_, Prefix10.check⟩
  · exact ⟨_, Prefix12.check⟩
  · exact ⟨_, Prefix17.check⟩
  · exact ⟨_, Prefix18.check⟩
  · exact ⟨_, Prefix20.check⟩
  · exact ⟨_, Prefix24.check⟩
  · exact ⟨_, Prefix33.check⟩
  · exact ⟨_, Prefix34.check⟩
  · exact ⟨_, Prefix36.check⟩
  · exact ⟨_, Prefix40.check⟩
  · exact ⟨_, Prefix48.check⟩

theorem witness (p : List Vertex) (hp : p ∈ rawProfiles 0 1 0 0 6) (hf : fits false p = true) :
    isolatedSingleton p = true ∨
      ∃ (six : Bool) (s order pack : Nat), (six = true → false = false) ∧
        witnessOK six s order pack p = true := by
  obtain ⟨m,hm,hp⟩ := mem_rawPrefixProfiles 0 1 0 0 5 p hp
  obtain ⟨is,hcheck⟩ := checkPrefix m hm
  obtain ⟨w,hw⟩ := zipAll_exists _ _ _ hcheck (List.mem_filter.mpr ⟨hp,hf⟩)
  exact exists_verified false p w hw
end Table01006

def groupKeys : List (Nat × Nat × Nat × Nat) := [(0, 0, 0, 6), (0, 1, 0, 6), (1, 0, 0, 6)]

set_option maxHeartbeats 3000000 in
theorem finite_group_allowed : ∀ (ai bi : Fin 5) (ri qi : Fin 8),
    let a := ai.val
    let b := bi.val
    let r := ri.val
    let q := qi.val
    a+b ≤ 4 →
    4*0 + 3*r + 2*q + max (3*a+2*b) 2 ≤ 15 →
    15 ≤ 3*a+2*b+4*0+3*r+2*q+(13-(a+b+0+r+q)) →
    0 < r + q → 6 ≤ q →
    (a,b,r,q) ∈ groupKeys := by decide +kernel

theorem group_allowed (a b r q : Nat) (hn : a+b ≤ 4)
    (hupper : 4*0 + 3*r + 2*q + max (3*a+2*b) 2 ≤ 15)
    (hlower : 15 ≤ 3*a+2*b+4*0+3*r+2*q+(13-(a+b+0+r+q)))
    (hlo : 0 < r + q) (hq : 6 ≤ q) :
    (a,b,r,q) ∈ groupKeys := by
  have hmin : 2 ≤ max (3*a+2*b) 2 := le_max_right _ _
  exact finite_group_allowed ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨r,by omega⟩ ⟨q,by omega⟩
    hn hupper hlower hlo hq

set_option maxHeartbeats 2000000 in
theorem by_group (a b r q : Nat) (hg : (a,b,r,q) ∈ groupKeys) (p : List Vertex)
    (hp : p ∈ rawProfiles 0 a b r q) (hf : fits false p = true) :
    isolatedSingleton p = true ∨
      ∃ (six : Bool) (s order pack : Nat), (six = true → false = false) ∧
        witnessOK six s order pack p = true := by
  simp only [groupKeys, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hg
  rcases hg with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · exact Table00006.witness p hp hf
  · exact Table00106.witness p hp hf
  · exact Table01006.witness p hp hf

end E19TwelveTables

open Finset
open scoped Classical
open E19TwelveProfiles E19TwelveGeometry E19TwelveWitness E19TwelveTables

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro L L3 d hsize hlin hcov hcore hcard hW b hb hb4 hb3 h4 c hc hsz t ht hdis hpos hlow hqgroup
  let N := fun j => (b.filter fun v => d v = j).card
  let Q := fun j => ((univ \ b).filter fun v => d v = j).card
  obtain ⟨hz, hnear, hupper, hlower⟩ := group_bounds L hlin hcard hW b hb hb4 hb3 h4 t.1 t.2 false (fun _ => hdis)
  change Q 0 ≤ 1 at hz
  change N 1 + N 2 ≤ 4 at hnear
  change 4*Q 0 + 3*Q 1 + 2*Q 2 + max (3*N 1+2*N 2) 2 ≤ 15 at hupper
  change 15 ≤ 3*N 1 + 2*N 2 + 4*Q 0 + 3*Q 1 + 2*Q 2 + (13-(N 1+N 2+Q 0+Q 1+Q 2)) at hlower

  have hs : Q 0 = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr
    fun v hv => (Nat.ne_of_gt (hpos v (mem_sdiff.mp (mem_filter.mp hv).1).2)) (mem_filter.mp hv).2)
  rw [hs] at hupper hlower
  obtain ⟨v,hvb,hv⟩ := hlow
  have hsum : 0 < Q 1 + Q 2 := by
    rcases show d v = 1 ∨ d v = 2 by have := hpos v hvb; omega with hd | hd
    · have hp : 0 < Q 1 := card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hvb⟩,hd⟩⟩
      omega
    · have hp : 0 < Q 2 := card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hvb⟩,hd⟩⟩
      omega

  have hg := group_allowed (N 1) (N 2) (Q 1) (Q 2) hnear hupper hlower hsum hqgroup
  refine E19TwelveClose.close_given_tables L hsize hlin hcov hcore hcard b hb hb4 hb3 c hc hsz t ht false
    (fun _ => hdis) ?_
  intro p hp hf
  change p ∈ rawProfiles (Q 0) (N 1) (N 2) (Q 1) (Q 2) at hp
  rw [hs] at hp
  exact by_group _ _ _ _ hg p hp hf
