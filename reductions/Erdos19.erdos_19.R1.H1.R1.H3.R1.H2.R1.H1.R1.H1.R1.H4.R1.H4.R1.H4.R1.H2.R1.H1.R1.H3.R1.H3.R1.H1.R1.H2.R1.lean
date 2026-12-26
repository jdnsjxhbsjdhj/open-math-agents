import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R1.H2.R1`

Splits `|L_3| = 12`, `Δ_3 = 4`, `[6,6,6,6,6,3,3]`, `|P| = 6` by `n_3 = |{v | d_3(v) = 3}|` into
`H1` (`n_3 = 0`), `H2` (`n_3 = 1`), `H3` (`n_3 = 2`), and `H4` (`3 ≤ n_3`), and exports shared
pure lemmas in `E19H1P6Shared` (`close_of_k7_exact_sched_T2_n3_zero`, `close_of_k7_exact_sched_T2_shared`,
`no_seven_Q_triples_with_disjoint_pair`, `two_triples_of_card6`, `single_triple_of_card3`, etc.).
-/

namespace E19H1P6Shared

open Finset E19BatchAEngine E19H1Infra E19H1Closers1
open scoped Classical

lemma avail_lb_hit (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (Sc : Finset (Fin 13)) (v : Fin 13) (hv_not : v ∉ Sc) :
    12 + (univ.filter fun u => u ∈ Sc ∧ ∃ B ∈ L.filter (fun b => 3 ≤ b.card), v ∈ B ∧ u ∈ B).card ≤
      (L.filter fun e => e.card = 2 ∧ v ∈ e ∧ Disjoint e Sc).card +
        Sc.card + 2 * ((L.filter (fun b => 3 ≤ b.card)).filter fun b => v ∈ b).card := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let T3 := L3.filter fun b => v ∈ b
  let N3 := (T3.biUnion id).erase v
  let G2 := L.filter fun e => e.card = 2 ∧ v ∈ e ∧ Disjoint e Sc
  have hc3 : ∀ b ∈ L3, b.card = 3 := fun b hb => by
    have := hb3 b (mem_filter.mp hb).1; have := (mem_filter.mp hb).2; omega
  have hN3_card : N3.card = 2 * T3.card := by
    have heq : N3 = T3.biUnion fun b => b.erase v := by
      ext x; simp only [N3, T3, mem_erase, mem_biUnion, id_eq, mem_filter]
      constructor
      · rintro ⟨hxv, b, hb, hxb⟩; exact ⟨b, hb, hxv, hxb⟩
      · rintro ⟨b, hb, hxv, hxb⟩; exact ⟨hxv, b, hb, hxb⟩
    rw [heq, card_biUnion]
    · rw [sum_congr rfl (fun b hb => by
        rw [card_erase_of_mem (mem_filter.mp hb).2, hc3 b (mem_filter.mp hb).1]),
        sum_const, smul_eq_mul, mul_comm]
    · intro a ha b hb hab
      rw [Function.onFun, disjoint_left]
      intro x hxa hxb
      have hxv := (mem_erase.mp hxa).1
      have h2 : ({v, x} : Finset (Fin 13)) ⊆ a ∩ b := by
        intro y hy; simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩
        · exact mem_inter.mpr ⟨(mem_erase.mp hxa).2, (mem_erase.mp hxb).2⟩
      have hc2 := card_le_card h2; rw [card_pair hxv.symm] at hc2
      have := hlin a (mem_filter.mp (mem_filter.mp ha).1).1 b (mem_filter.mp (mem_filter.mp hb).1).1 hab
      omega
  have hU_sub : (univ.erase v) \ (N3 ∪ Sc) ⊆ G2.biUnion (fun e => e.erase v) := by
    intro w hw
    have hwv : w ≠ v := (mem_erase.mp (mem_sdiff.mp hw).1).1
    have hw_notN : w ∉ N3 := fun h => (mem_sdiff.mp hw).2 (mem_union_left _ h)
    have hw_notS : w ∉ Sc := fun h => (mem_sdiff.mp hw).2 (mem_union_right _ h)
    obtain ⟨e, heL, hve, hwe⟩ := hcov v w hwv.symm
    have he2 : e.card = 2 := by
      have hle := hb3 e heL
      by_contra hne2
      have hge3 : 3 ≤ e.card := by
        have h2 : ({v, w} : Finset (Fin 13)) ⊆ e := by
          intro y hy; simp only [mem_insert, mem_singleton] at hy
          rcases hy with rfl | rfl; exact hve; exact hwe
        have := card_le_card h2; rw [card_pair hwv.symm] at this; omega
      exact hw_notN (mem_erase.mpr ⟨hwv, mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨mem_filter.mpr ⟨heL, hge3⟩, hve⟩, hwe⟩⟩)
    have he_pair : e = {v, w} := by
      have hsub : ({v, w} : Finset (Fin 13)) ⊆ e := by
        intro y hy; simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl; exact hve; exact hwe
      exact (eq_of_subset_of_card_le hsub (by rw [card_pair hwv.symm, he2])).symm
    have hdisj_e : Disjoint e Sc := by
      rw [he_pair, disjoint_left]; intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl; exact hv_not; exact hw_notS
    exact mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨heL, he2, hve, hdisj_e⟩, mem_erase.mpr ⟨hwv, hwe⟩⟩
  have hG2_le : (G2.biUnion (fun e => e.erase v)).card ≤ G2.card := by
    calc (G2.biUnion fun e => e.erase v).card
        ≤ ∑ e ∈ G2, (e.erase v).card := card_biUnion_le
      _ = ∑ _e ∈ G2, 1 := sum_congr rfl fun e he => by
          have h := (mem_filter.mp he).2; rw [card_erase_of_mem h.2.1, h.1]
      _ = G2.card := by rw [sum_const, smul_eq_mul, mul_one]
  have hsub_u : N3 ∪ Sc ⊆ univ.erase v := by
    intro x hx; refine mem_erase.mpr ⟨?_, mem_univ _⟩
    rcases mem_union.mp hx with h1 | h2
    · exact (mem_erase.mp h1).1
    · exact fun heq => hv_not (heq ▸ h2)
  have hdiff : ((univ.erase v) \ (N3 ∪ Sc)).card = 12 - (N3 ∪ Sc).card := by
    rw [card_sdiff_of_subset hsub_u, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
  have hle12 : (N3 ∪ Sc).card ≤ 12 := by
    calc (N3 ∪ Sc).card ≤ (univ.erase v).card := card_le_card hsub_u
      _ = 12 := by rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
  have hunion : (N3 ∪ Sc).card + (N3 ∩ Sc).card = N3.card + Sc.card := card_union_add_card_inter N3 Sc
  have hle2 : 12 - (N3 ∪ Sc).card ≤ G2.card := by rw [← hdiff]; exact (card_le_card hU_sub).trans hG2_le
  have hhit_eq : (univ.filter fun u => u ∈ Sc ∧ ∃ B ∈ L.filter (fun b => 3 ≤ b.card), v ∈ B ∧ u ∈ B) = N3 ∩ Sc := by
    ext u
    simp only [N3, T3, L3, mem_filter, mem_univ, true_and, mem_inter, mem_erase, mem_biUnion, id_eq]
    constructor
    · rintro ⟨huS, B, ⟨hBL, hB3⟩, hvB, huB⟩
      exact ⟨⟨fun h => hv_not (h ▸ huS), B, ⟨⟨hBL, hB3⟩, hvB⟩, huB⟩, huS⟩
    · rintro ⟨⟨_, B, ⟨⟨hBL, hB3⟩, hvB⟩, huB⟩, huS⟩
      exact ⟨huS, B, ⟨hBL, hB3⟩, hvB, huB⟩
  rw [hhit_eq]
  change 12 + (N3 ∩ Sc).card ≤ G2.card + Sc.card + 2 * T3.card
  omega

lemma close_of_k7_exact_sched_T2_n3_zero (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (hn3_zero : (univ.filter fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 3).card = 0)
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
    (S : Fin 7 → Finset (Fin 13))
    (hS_cov : ∀ A : ↑(L.filter fun b => 3 ≤ b.card), A.1 ⊆ S (c3 A))
    {m : ℕ} (cols : Fin m → Fin 7) (hcols_inj : Function.Injective cols)
    (s1 s2 : Fin 13)
    (A : Fin m → Finset (Fin 13))
    (hneed_eq : ∀ v : Fin 13,
      let d3v := ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card
      let needv := if d3v ≤ 2 then 7 - 2 * d3v - (if v = s1 ∨ v = s2 then 1 else 0) else 0
      (Finset.univ.filter fun t : Fin m => v ∈ A t).card = needv)
    (score : Fin m → Fin 13 → ℕ)
    (hscore_le : ∀ t : Fin m, ∀ v ∈ A t,
      score t v + (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ v ∈ A t').card ≤
        ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S (cols t))).card)
    (hscore_cnt : ∀ t : Fin m, ∀ b : ℕ, ((A t).filter fun v => score t v ≤ b).card ≤ b) :
    False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let d3 : Fin 13 → ℕ := fun v => (L3.filter fun b => v ∈ b).card
  let need : Fin 13 → ℕ := fun v => if d3 v ≤ 2 then 7 - 2 * d3 v - (if v = s1 ∨ v = s2 then 1 else 0) else 0
  obtain ⟨N0, hN0_sub, hN0_match, hN0_disjS, _, hN0_cov⟩ :=
    build_precover_dynamic_future L S cols hcols_inj need A
      (fun v => le_of_eq (hneed_eq v).symm)
      (fun t => by
        obtain ⟨r, f, hfinj, hfimg, hfi⟩ := exists_staircase_enum (A t) (score t) (hscore_cnt t)
        refine ⟨r, f, hfinj, hfimg, fun i => ?_⟩
        have hfi_mem : f i ∈ A t := hfimg ▸ mem_image_of_mem f (mem_univ i)
        have hpf := pf_eq_need_sub_one_sub_fut A need (f i) (hneed_eq (f i)) t hfi_mem
        have hmin_le : min (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ f i ∉ S (cols t')).card
            (need (f i) - 1 - (Finset.univ.filter fun t' : Fin m => t.1 < t'.1 ∧ f i ∈ A t').card) ≤
            (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ f i ∈ A t').card := by
          rw [hpf]; exact min_le_right _ _
        have h1 := hfi i
        have h2 := hscore_le t (f i) hfi_mem
        omega)
  obtain ⟨M, hML, _, _, hnoMAF⟩ := hMcore
  have hM_le : ∀ v : Fin 13,
      ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N0).card ≤
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N0).card := fun v =>
    card_le_card (sdiff_subset_sdiff (filter_subset_filter _ hML) Subset.rfl)
  have hrem_v : ∀ v : Fin 13,
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N0).card ≤
        if v = s1 ∨ v = s2 then 6 else 5 := by
    intro v
    have h12 := deg_eq_12_n4_zero L hsize hlin hcov hb3 v
    have hsp := card_inter_add_card_sdiff (L.filter fun e => e.card = 2 ∧ v ∈ e) (univ.biUnion N0)
    have hcv := hN0_cov v
    change (L.filter fun e => e.card = 2 ∧ v ∈ e).card + 2 * d3 v = 12 at h12
    by_cases hv : d3 v ≤ 2
    · dsimp only [need] at hcv; rw [if_pos hv] at hcv
      split_ifs at hcv ⊢ <;> omega
    · have hne3 : d3 v ≠ 3 := fun h3 => by
        have hpos : 0 < (univ.filter fun u : Fin 13 => d3 u = 3).card :=
          card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, h3⟩⟩
        change (univ.filter fun u : Fin 13 => d3 u = 3).card = 0 at hn3_zero
        omega
      have hge4 : 4 ≤ d3 v := by omega
      split_ifs <;> omega
  apply hnoMAF
  refine ⟨7, c3, N0, hc3, hN0_match,
    fun B e he => (hN0_disjS (c3 B) e he).symm.mono_left (hS_cov B), ?_, ?_⟩
  · intro v; have := hM_le v; have := hrem_v v; split_ifs at this <;> omega
  · let T := univ.filter fun v : Fin 13 =>
      7 + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N0).card = 13
    have hT_sub : T ⊆ {s1, s2} := by
      intro v hv
      have h13 := (mem_filter.mp hv).2
      have hm := hM_le v; have hr := hrem_v v
      by_cases hs : v = s1 ∨ v = s2
      · simp only [mem_insert, mem_singleton]; exact hs
      · rw [if_neg hs] at hr; omega
    have hT_le2 : T.card ≤ 2 := (card_le_card hT_sub).trans card_le_two
    intro B hBT ⟨x, hxB⟩
    refine ⟨x, hxB, ?_⟩
    have hB_le2 : B.card ≤ 2 := (card_le_card hBT).trans hT_le2
    have hsub1 : (((M.filter fun e => e.card = 2) \ univ.biUnion N0).filter fun e => x ∈ e ∧ e ⊆ B) ⊆ {B} := by
      intro e he
      have he2 : e.card = 2 := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp he).1).1).2
      have heB : e ⊆ B := (mem_filter.mp he).2.2
      exact mem_singleton.mpr (eq_of_subset_of_card_le heB (by omega))
    exact (card_le_card hsub1).trans (by simp)

lemma close_of_k7_exact_sched_T2_shared (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (hn3_le1 : (univ.filter fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 3).card ≤ 1)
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
    (S : Fin 7 → Finset (Fin 13))
    (hS_cov : ∀ A : ↑(L.filter fun b => 3 ≤ b.card), A.1 ⊆ S (c3 A))
    {m : ℕ} (cols : Fin m → Fin 7) (hcols_inj : Function.Injective cols)
    (s1 s2 : Fin 13)
    (hshared : ∃ t ∈ L.filter (fun b => 3 ≤ b.card), s1 ∈ t ∧ s2 ∈ t)
    (A : Fin m → Finset (Fin 13))
    (hneed_eq : ∀ v : Fin 13,
      let d3v := ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card
      let needv := if d3v ≤ 2 then 7 - 2 * d3v - (if v = s1 ∨ v = s2 then 1 else 0) else 0
      (Finset.univ.filter fun t : Fin m => v ∈ A t).card = needv)
    (score : Fin m → Fin 13 → ℕ)
    (hscore_le : ∀ t : Fin m, ∀ v ∈ A t,
      score t v + (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ v ∈ A t').card ≤
        ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S (cols t))).card)
    (hscore_cnt : ∀ t : Fin m, ∀ b : ℕ, ((A t).filter fun v => score t v ≤ b).card ≤ b) :
    False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let d3 : Fin 13 → ℕ := fun v => (L3.filter fun b => v ∈ b).card
  let need : Fin 13 → ℕ := fun v => if d3 v ≤ 2 then 7 - 2 * d3 v - (if v = s1 ∨ v = s2 then 1 else 0) else 0
  obtain ⟨N0, hN0_sub, hN0_match, hN0_disjS, _, hN0_cov⟩ :=
    build_precover_dynamic_future L S cols hcols_inj need A
      (fun v => le_of_eq (hneed_eq v).symm)
      (fun t => by
        obtain ⟨r, f, hfinj, hfimg, hfi⟩ := exists_staircase_enum (A t) (score t) (hscore_cnt t)
        refine ⟨r, f, hfinj, hfimg, fun i => ?_⟩
        have hfi_mem : f i ∈ A t := hfimg ▸ mem_image_of_mem f (mem_univ i)
        have hpf := pf_eq_need_sub_one_sub_fut A need (f i) (hneed_eq (f i)) t hfi_mem
        have hmin_le : min (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ f i ∉ S (cols t')).card
            (need (f i) - 1 - (Finset.univ.filter fun t' : Fin m => t.1 < t'.1 ∧ f i ∈ A t').card) ≤
            (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ f i ∈ A t').card := by
          rw [hpf]; exact min_le_right _ _
        have h1 := hfi i
        have h2 := hscore_le t (f i) hfi_mem
        omega)
  obtain ⟨M, hML, _, _, hnoMAF⟩ := hMcore
  have hM_le : ∀ v : Fin 13,
      ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N0).card ≤
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N0).card := fun v =>
    card_le_card (sdiff_subset_sdiff (filter_subset_filter _ hML) Subset.rfl)
  let Q3 := univ.filter fun v : Fin 13 => d3 v = 3
  have hrem_v : ∀ v : Fin 13,
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N0).card ≤
        if v = s1 ∨ v = s2 ∨ d3 v = 3 then 6 else 5 := by
    intro v
    have h12 := deg_eq_12_n4_zero L hsize hlin hcov hb3 v
    have hsp := card_inter_add_card_sdiff (L.filter fun e => e.card = 2 ∧ v ∈ e) (univ.biUnion N0)
    have hcv := hN0_cov v
    change (L.filter fun e => e.card = 2 ∧ v ∈ e).card + 2 * d3 v = 12 at h12
    by_cases hv : d3 v ≤ 2
    · dsimp only [need] at hcv; rw [if_pos hv] at hcv
      split_ifs at hcv ⊢ <;> omega
    · split_ifs <;> omega
  obtain ⟨t0, ht0L3, hs1t0, hs2t0⟩ := hshared
  have hno_pair : ∀ e ∈ L, e.card = 2 → ¬ (s1 ∈ e ∧ s2 ∈ e ∧ s1 ≠ s2) := by
    rintro e heL he2 ⟨hs1e, hs2e, hne⟩
    have hne_et : e ≠ t0 := fun h => by have := (mem_filter.mp ht0L3).2; rw [← h, he2] at this; omega
    have hsub : ({s1, s2} : Finset (Fin 13)) ⊆ e ∩ t0 :=
      insert_subset (mem_inter.mpr ⟨hs1e, hs1t0⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hs2e, hs2t0⟩))
    have h2 := card_le_card hsub; rw [card_pair hne] at h2
    have := hlin e heL t0 (mem_filter.mp ht0L3).1 hne_et; omega
  apply hnoMAF
  refine ⟨7, c3, N0, hc3, hN0_match,
    fun B e he => (hN0_disjS (c3 B) e he).symm.mono_left (hS_cov B), ?_, ?_⟩
  · intro v; have := hM_le v; have := hrem_v v; split_ifs at this <;> omega
  · let T := univ.filter fun v : Fin 13 =>
      7 + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N0).card = 13
    have hT_sub : ∀ v ∈ T, v = s1 ∨ v = s2 ∨ v ∈ Q3 := by
      intro v hv
      have h13 := (mem_filter.mp hv).2
      have hm := hM_le v; have hr := hrem_v v
      by_cases hc : v = s1 ∨ v = s2 ∨ d3 v = 3
      · rcases hc with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (mem_filter.mpr ⟨mem_univ _, h⟩))
      · rw [if_neg hc] at hr; omega
    intro B hBT ⟨y, hyB⟩
    rcases Q3.eq_empty_or_nonempty with hQ0 | ⟨q0, hq0⟩
    · have hB_le2 : B.card ≤ 2 := by
        have hsub : B ⊆ {s1, s2} := fun v hv => by
          rcases hT_sub v (hBT hv) with h | h | h
          · exact mem_insert.mpr (Or.inl h)
          · exact mem_insert.mpr (Or.inr (mem_singleton.mpr h))
          · rw [hQ0] at h; exact absurd h (notMem_empty _)
        exact (card_le_card hsub).trans card_le_two
      refine ⟨y, hyB, ?_⟩
      have hsub1 : (((M.filter fun e => e.card = 2) \ univ.biUnion N0).filter fun e => y ∈ e ∧ e ⊆ B) ⊆ {B} := by
        intro e he
        have he2 : e.card = 2 := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp he).1).1).2
        exact mem_singleton.mpr (eq_of_subset_of_card_le (mem_filter.mp he).2.2 (by omega))
      exact (card_le_card hsub1).trans (by simp)
    · have hQ3_eq : ∀ v ∈ Q3, v = q0 := fun v hv => by
        by_contra hne
        have hsub : ({v, q0} : Finset (Fin 13)) ⊆ Q3 := insert_subset hv (singleton_subset_iff.mpr hq0)
        have h2 := card_le_card hsub; rw [card_pair hne] at h2
        change Q3.card ≤ 1 at hn3_le1; omega
      by_cases hex : ∃ x ∈ B, x ≠ q0
      · obtain ⟨x, hxB, hxq⟩ := hex
        refine ⟨x, hxB, ?_⟩
        have hsub : (((M.filter fun e => e.card = 2) \ univ.biUnion N0).filter fun e => x ∈ e ∧ e ⊆ B) ⊆ {{x, q0}} := by
          intro e he
          obtain ⟨heM, hxe, heB⟩ := mem_filter.mp he
          obtain ⟨heL2, _⟩ := mem_sdiff.mp heM
          obtain ⟨heM', he2⟩ := mem_filter.mp heL2
          obtain ⟨u, w, huw, rfl⟩ := card_eq_two.mp he2
          have huB : u ∈ B := heB (mem_insert_self u {w})
          have hwB : w ∈ B := heB (mem_insert_of_mem (mem_singleton_self w))
          have hq_in : q0 ∈ ({u, w} : Finset (Fin 13)) := by
            by_contra hqnot
            have hu12 : u = s1 ∨ u = s2 := by
              rcases hT_sub u (hBT huB) with h | h | h
              · exact Or.inl h
              · exact Or.inr h
              · exact absurd (hQ3_eq u h ▸ mem_insert_self u {w}) hqnot
            have hw12 : w = s1 ∨ w = s2 := by
              rcases hT_sub w (hBT hwB) with h | h | h
              · exact Or.inl h
              · exact Or.inr h
              · exact absurd (hQ3_eq w h ▸ mem_insert_of_mem (mem_singleton_self w)) hqnot
            rcases hu12 with rfl | rfl <;> rcases hw12 with rfl | rfl
            · exact huw rfl
            · exact hno_pair {u, w} (hML heM') (card_pair huw) ⟨mem_insert_self _ _, mem_insert_of_mem (mem_singleton_self _), huw⟩
            · exact hno_pair {u, w} (hML heM') (card_pair huw) ⟨mem_insert_of_mem (mem_singleton_self _), mem_insert_self _ _, huw.symm⟩
            · exact huw rfl
          exact mem_singleton.mpr (eq_of_subset_of_card_le
            (insert_subset hxe (singleton_subset_iff.mpr hq_in))
            (by rw [card_pair hxq, card_pair huw])).symm
        exact (card_le_card hsub).trans (by simp)
      · push Not at hex
        refine ⟨y, hyB, ?_⟩
        have hB1 : B.card ≤ 1 :=
          (card_le_card (show B ⊆ {q0} from fun z hz => mem_singleton.mpr (hex z hz))).trans (by simp)
        have h0 : (((M.filter fun e => e.card = 2) \ univ.biUnion N0).filter fun e => y ∈ e ∧ e ⊆ B).card = 0 := by
          rw [card_eq_zero, eq_empty_iff_forall_notMem]
          intro e he
          have he2 : e.card = 2 := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp he).1).1).2
          have := (card_le_card (mem_filter.mp he).2.2).trans hB1; omega
        omega

set_option maxHeartbeats 1600000 in
lemma sort_fin_perm (n : ℕ) (f : Fin n → ℕ) :
    ∃ τ : Fin n → Fin n, Function.Injective τ ∧ ∀ i j : Fin n, i ≤ j → f (τ i) ≤ f (τ j) := by
  let l := (List.finRange n).mergeSort (fun a b => decide (f a ≤ f b))
  have hl_perm : l.Perm (List.finRange n) := List.mergeSort_perm _ _
  have hl_len : l.length = n := by rw [hl_perm.length_eq, List.length_finRange]
  have hl_nd : l.Nodup := hl_perm.nodup_iff.mpr (List.nodup_finRange n)
  have hl_sorted : l.Pairwise (fun a b => f a ≤ f b) := by
    have hpw := List.pairwise_mergeSort (le := fun a b : Fin n => decide (f a ≤ f b))
      (fun a b c hab hbc => decide_eq_true ((of_decide_eq_true hab).trans (of_decide_eq_true hbc)))
      (fun a b => by
        by_cases h : f a ≤ f b
        · exact (Bool.or_eq_true _ _).mpr (Or.inl (decide_eq_true h))
        · exact (Bool.or_eq_true _ _).mpr (Or.inr (decide_eq_true (by omega))))
      (List.finRange n)
    exact hpw.imp (fun h => of_decide_eq_true h)
  let τ : Fin n → Fin n := fun i => l.get ⟨i.1, by omega⟩
  refine ⟨τ, ?_, ?_⟩
  · intro i j hij
    have := (List.nodup_iff_injective_get.mp hl_nd) hij
    exact Fin.ext (Fin.mk.inj this)
  · intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_get.mp hl_sorted ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ hlt

lemma S_inter_single_le (L L3 : Finset (Finset (Fin 13))) (hL3 : L3 ⊆ L)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (c3 : ↑L3 → Fin 7) (S : Fin 7 → Finset (Fin 13))
    (hS : ∀ c v, v ∈ S c ↔ ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1)
    (c : Fin 7) (T : ↑L3) (hct : c3 T ≠ c) :
    (S c ∩ T.1).card ≤ (L3.attach.filter fun A => c3 A = c).card := by
  let Cs : Finset ↑L3 := L3.attach.filter fun A => c3 A = c
  have hsub : S c ∩ T.1 ⊆ Cs.biUnion (fun A => A.1 ∩ T.1) := by
    intro v hv
    obtain ⟨hvS, hvt⟩ := mem_inter.mp hv
    obtain ⟨A, hAc, hvA⟩ := (hS c v).mp hvS
    exact mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, hAc⟩, mem_inter.mpr ⟨hvA, hvt⟩⟩
  have h1 : ∀ A ∈ Cs, (A.1 ∩ T.1).card ≤ 1 := by
    intro A hA
    have hAc : c3 A = c := (mem_filter.mp hA).2
    have hne : A.1 ≠ T.1 := fun heq => hct (by have : T = A := Subtype.ext heq.symm; rw [this, hAc])
    exact hlin A.1 (hL3 A.2) T.1 (hL3 T.2) hne
  calc (S c ∩ T.1).card
      ≤ (Cs.biUnion (fun A => A.1 ∩ T.1)).card := card_le_card hsub
    _ ≤ ∑ A ∈ Cs, (A.1 ∩ T.1).card := card_biUnion_le
    _ ≤ ∑ _A ∈ Cs, 1 := sum_le_sum h1
    _ = Cs.card := by simp

lemma col_class_card (L3 : Finset (Finset (Fin 13)))
    (h3 : ∀ b ∈ L3, b.card = 3)
    (c3 : ↑L3 → Fin 7) (S : Fin 7 → Finset (Fin 13))
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hS : ∀ c v, v ∈ S c ↔ ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1)
    (c : Fin 7) :
    (S c).card = 3 * (L3.attach.filter fun A => c3 A = c).card := by
  let Cs : Finset ↑L3 := L3.attach.filter fun A => c3 A = c
  have hEq : S c = Cs.biUnion (fun A => A.1) := by
    ext v; simp only [hS c v, mem_biUnion, Cs, mem_filter, mem_attach, true_and]
  rw [hEq, card_biUnion]
  · rw [sum_congr rfl (fun A _ => h3 A.1 A.2), sum_const, smul_eq_mul, mul_comm]
  · intro A hA B hB hAB
    refine disjoint_left.mpr fun v hvA hvB => ?_
    exact hc3 A B hAB ⟨v, mem_inter.mpr ⟨hvA, hvB⟩⟩ ((mem_filter.mp hA).2.trans (mem_filter.mp hB).2.symm)

lemma single_triple_of_card3 (L3 : Finset (Finset (Fin 13)))
    (h3 : ∀ b ∈ L3, b.card = 3)
    (c3 : ↑L3 → Fin 7) (S : Fin 7 → Finset (Fin 13))
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hS : ∀ c v, v ∈ S c ↔ ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1)
    (c : Fin 7) (hSc : (S c).card = 3) :
    ∃ A : ↑L3, c3 A = c ∧ S c = A.1 := by
  let Cs : Finset ↑L3 := L3.attach.filter fun A => c3 A = c
  have hcc : Cs.card = 1 := by have h := col_class_card L3 h3 c3 S hc3 hS c; dsimp only [Cs]; omega
  obtain ⟨A, hAeq⟩ := card_eq_one.mp hcc
  have hAmem : A ∈ Cs := by rw [hAeq]; exact mem_singleton_self A
  have hAc : c3 A = c := (mem_filter.mp hAmem).2
  refine ⟨A, hAc, ?_⟩
  ext v; rw [hS c v]
  constructor
  · rintro ⟨B, hBc, hvB⟩
    have hBmem : B ∈ Cs := mem_filter.mpr ⟨mem_attach _ _, hBc⟩
    rw [hAeq, mem_singleton] at hBmem; exact hBmem ▸ hvB
  · intro hvA; exact ⟨A, hAc, hvA⟩

lemma two_triples_of_card6 (L3 : Finset (Finset (Fin 13)))
    (h3 : ∀ b ∈ L3, b.card = 3)
    (c3 : ↑L3 → Fin 7) (S : Fin 7 → Finset (Fin 13))
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hS : ∀ c v, v ∈ S c ↔ ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1)
    (c : Fin 7) (hSc : (S c).card = 6) :
    ∃ A B : ↑L3, A ≠ B ∧ c3 A = c ∧ c3 B = c ∧ Disjoint A.1 B.1 ∧ S c = A.1 ∪ B.1 := by
  let Cs : Finset ↑L3 := L3.attach.filter fun A => c3 A = c
  have hcc : Cs.card = 2 := by have h := col_class_card L3 h3 c3 S hc3 hS c; dsimp only [Cs]; omega
  obtain ⟨A, B, hAB, hEq⟩ := card_eq_two.mp hcc
  have hAmem : A ∈ Cs := by rw [hEq]; exact mem_insert_self A {B}
  have hBmem : B ∈ Cs := by rw [hEq]; exact mem_insert_of_mem (mem_singleton_self B)
  have hAc : c3 A = c := (mem_filter.mp hAmem).2
  have hBc : c3 B = c := (mem_filter.mp hBmem).2
  have hdisj : Disjoint A.1 B.1 := disjoint_left.mpr fun v hvA hvB =>
    hc3 A B hAB ⟨v, mem_inter.mpr ⟨hvA, hvB⟩⟩ (hAc.trans hBc.symm)
  refine ⟨A, B, hAB, hAc, hBc, hdisj, ?_⟩
  ext v; rw [hS c v, mem_union]
  constructor
  · rintro ⟨C, hCc, hvC⟩
    have hCmem : C ∈ Cs := mem_filter.mpr ⟨mem_attach _ _, hCc⟩
    rw [hEq, mem_insert, mem_singleton] at hCmem
    rcases hCmem with rfl | rfl; exact Or.inl hvC; exact Or.inr hvC
  · rintro (hvA | hvB)
    · exact ⟨A, hAc, hvA⟩
    · exact ⟨B, hBc, hvB⟩

lemma q_pairs_bound (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (Q : Finset (Fin 13)) :
    2 * ∑ t ∈ L.filter (fun b => 3 ≤ b.card), (t ∩ Q).card * ((t ∩ Q).card - 1) / 2 ≤ Q.card * (Q.card - 1) := by
  let L3 := L.filter (fun b => 3 ≤ b.card)
  let f : Finset (Fin 13) → Finset (Finset (Fin 13)) := fun t => (t ∩ Q).powersetCard 2
  have hdisj : (L3 : Set (Finset (Fin 13))).PairwiseDisjoint f := by
    intro t1 ht1 t2 ht2 hne
    refine disjoint_left.mpr fun e he1 he2 => ?_
    obtain ⟨hsub1, hc1⟩ := mem_powersetCard.mp he1
    obtain ⟨hsub2, _⟩ := mem_powersetCard.mp he2
    have hle := hlin t1 (mem_filter.mp ht1).1 t2 (mem_filter.mp ht2).1 hne
    have hsub : e ⊆ t1 ∩ t2 := subset_inter (hsub1.trans inter_subset_left) (hsub2.trans inter_subset_left)
    have := card_le_card hsub; omega
  have hsubQ : L3.biUnion f ⊆ Q.powersetCard 2 := by
    intro e he
    obtain ⟨t, _, het⟩ := mem_biUnion.mp he
    obtain ⟨hsub, hc⟩ := mem_powersetCard.mp het
    exact mem_powersetCard.mpr ⟨hsub.trans inter_subset_right, hc⟩
  have hcard_le : (L3.biUnion f).card ≤ (Q.powersetCard 2).card := card_le_card hsubQ
  rw [card_biUnion hdisj, card_powersetCard] at hcard_le
  have hterm : ∀ t ∈ L3, (f t).card = (t ∩ Q).card * ((t ∩ Q).card - 1) / 2 := fun t _ => by
    dsimp only [f]; rw [card_powersetCard, Nat.choose_two_right]
  rw [sum_congr rfl hterm, Nat.choose_two_right] at hcard_le
  have heven : 2 ∣ Q.card * (Q.card - 1) := Nat.even_mul_pred_self Q.card |>.two_dvd
  change 2 * ∑ t ∈ L3, (t ∩ Q).card * ((t ∩ Q).card - 1) / 2 ≤ Q.card * (Q.card - 1)
  omega

lemma q_triples_bound (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (Q : Finset (Fin 13)) :
    3 * (L.filter fun b => 3 ≤ b.card ∧ b ⊆ Q).card ≤ Q.card * ((Q.card - 1) / 2) := by
  let TQ := L.filter fun b => 3 ≤ b.card ∧ b ⊆ Q
  have hsum : ∑ t ∈ TQ, t.card = ∑ q ∈ Q, (TQ.filter fun t => q ∈ t).card := by
    calc ∑ t ∈ TQ, t.card
        = ∑ t ∈ TQ, ∑ q ∈ Q, if q ∈ t then 1 else 0 := by
          refine sum_congr rfl fun t ht => ?_
          rw [sum_boole, Nat.cast_id]
          have hsub : t ⊆ Q := (mem_filter.mp ht).2.2
          have : Q.filter (fun q => q ∈ t) = t := by ext q; simp; exact fun h => hsub h
          rw [this]
      _ = ∑ q ∈ Q, ∑ t ∈ TQ, if q ∈ t then 1 else 0 := sum_comm
      _ = ∑ q ∈ Q, (TQ.filter fun t => q ∈ t).card := sum_congr rfl fun q _ => by rw [sum_boole, Nat.cast_id]
  have h3t : ∑ t ∈ TQ, t.card = 3 * TQ.card := by
    have h : ∀ t ∈ TQ, t.card = 3 := fun t ht => by
      have h1 := (mem_filter.mp ht).2.1; have h2 := hb3 t (mem_filter.mp ht).1; omega
    rw [sum_congr rfl h, sum_const, smul_eq_mul, mul_comm]
  have hdegQ : ∀ q ∈ Q, (TQ.filter fun t => q ∈ t).card ≤ (Q.card - 1) / 2 := by
    intro q hq
    let Tq := TQ.filter fun t => q ∈ t
    have hdisj : (Tq : Set (Finset (Fin 13))).PairwiseDisjoint (fun t => t.erase q) := by
      intro t1 ht1 t2 ht2 hne
      refine disjoint_left.mpr fun x hx1 hx2 => ?_
      have hxne : x ≠ q := (mem_erase.mp hx1).1
      have hsub : ({q, x} : Finset (Fin 13)) ⊆ t1 ∩ t2 :=
        insert_subset (mem_inter.mpr ⟨(mem_filter.mp ht1).2, (mem_filter.mp ht2).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hx1).2, (mem_erase.mp hx2).2⟩))
      have hle := hlin t1 (mem_filter.mp (mem_filter.mp ht1).1).1 t2 (mem_filter.mp (mem_filter.mp ht2).1).1 hne
      have h2 := card_le_card hsub; rw [card_pair hxne.symm] at h2; omega
    have hsub : Tq.biUnion (fun t => t.erase q) ⊆ Q.erase q := by
      intro x hx; obtain ⟨t, ht, hxt⟩ := mem_biUnion.mp hx
      exact mem_erase.mpr ⟨(mem_erase.mp hxt).1, (mem_filter.mp (mem_filter.mp ht).1).2.2 (mem_erase.mp hxt).2⟩
    have hle := card_le_card hsub
    rw [card_biUnion hdisj, card_erase_of_mem hq] at hle
    have h2 : ∀ t ∈ Tq, (t.erase q).card = 2 := fun t ht => by
      have h1 := (mem_filter.mp (mem_filter.mp ht).1).2.1
      have h2 := hb3 t (mem_filter.mp (mem_filter.mp ht).1).1
      rw [card_erase_of_mem (mem_filter.mp ht).2]; omega
    rw [sum_congr rfl h2, sum_const, smul_eq_mul] at hle
    change Tq.card ≤ (Q.card - 1) / 2; omega
  calc 3 * TQ.card = ∑ q ∈ Q, (TQ.filter fun t => q ∈ t).card := h3t.symm.trans hsum
    _ ≤ ∑ _q ∈ Q, (Q.card - 1) / 2 := sum_le_sum hdegQ
    _ = Q.card * ((Q.card - 1) / 2) := by rw [sum_const, smul_eq_mul]

/-- Seven triples on 7 points form a Fano plane and cannot contain two disjoint triples. -/
lemma no_seven_Q_triples_with_disjoint_pair (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (Q : Finset (Fin 13)) (hQ7 : Q.card = 7)
    (A B : Finset (Fin 13))
    (hA : A ∈ L.filter fun b => 3 ≤ b.card ∧ b ⊆ Q)
    (hB : B ∈ L.filter fun b => 3 ≤ b.card ∧ b ⊆ Q)
    (hdisj : Disjoint A B) :
    (L.filter fun b => 3 ≤ b.card ∧ b ⊆ Q).card ≤ 6 := by
  let TQ := L.filter fun b => 3 ≤ b.card ∧ b ⊆ Q
  have hle7 : TQ.card ≤ 7 := by
    have h := q_triples_bound L hlin hb3 Q
    rw [hQ7] at h
    change 3 * TQ.card ≤ _ at h
    omega
  by_contra hgt6
  change ¬ TQ.card ≤ 6 at hgt6
  have h7 : TQ.card = 7 := by omega
  have h3t : ∀ t ∈ TQ, t.card = 3 := fun t ht => by
    have h1 := (mem_filter.mp ht).2.1; have h2 := hb3 t (mem_filter.mp ht).1; omega
  have hdeg_le3 : ∀ q ∈ Q, (TQ.filter fun t => q ∈ t).card ≤ 3 := by
    intro q hq
    let Tq := TQ.filter fun t => q ∈ t
    have hpw : (Tq : Set (Finset (Fin 13))).PairwiseDisjoint (fun t => t.erase q) := by
      intro t1 ht1 t2 ht2 hne
      refine disjoint_left.mpr fun x hx1 hx2 => ?_
      have hxne : x ≠ q := (mem_erase.mp hx1).1
      have hsub : ({q, x} : Finset (Fin 13)) ⊆ t1 ∩ t2 :=
        insert_subset (mem_inter.mpr ⟨(mem_filter.mp ht1).2, (mem_filter.mp ht2).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hx1).2, (mem_erase.mp hx2).2⟩))
      have hle := hlin t1 (mem_filter.mp (mem_filter.mp ht1).1).1 t2 (mem_filter.mp (mem_filter.mp ht2).1).1 hne
      have h2 := card_le_card hsub; rw [card_pair hxne.symm] at h2; omega
    have hsub : Tq.biUnion (fun t => t.erase q) ⊆ Q.erase q := by
      intro x hx; obtain ⟨t, ht, hxt⟩ := mem_biUnion.mp hx
      exact mem_erase.mpr ⟨(mem_erase.mp hxt).1, (mem_filter.mp (mem_filter.mp ht).1).2.2 (mem_erase.mp hxt).2⟩
    have hle := card_le_card hsub
    rw [card_biUnion hpw, card_erase_of_mem hq, hQ7] at hle
    have h2 : ∀ t ∈ Tq, (t.erase q).card = 2 := fun t ht => by
      rw [card_erase_of_mem (mem_filter.mp ht).2, h3t t (mem_filter.mp ht).1]
    rw [sum_congr rfl h2, sum_const, smul_eq_mul] at hle
    change Tq.card ≤ 3; omega
  have hsum21 : ∑ q ∈ Q, (TQ.filter fun t => q ∈ t).card = 21 := by
    have h1 : ∑ t ∈ TQ, t.card = ∑ q ∈ Q, (TQ.filter fun t => q ∈ t).card := by
      calc ∑ t ∈ TQ, t.card
          = ∑ t ∈ TQ, ∑ q ∈ Q, if q ∈ t then 1 else 0 := sum_congr rfl fun t ht => by
              rw [sum_boole, Nat.cast_id]
              have : Q.filter (fun q => q ∈ t) = t := by ext q; simp; exact fun h => (mem_filter.mp ht).2.2 h
              rw [this]
        _ = ∑ q ∈ Q, ∑ t ∈ TQ, if q ∈ t then 1 else 0 := sum_comm
        _ = ∑ q ∈ Q, (TQ.filter fun t => q ∈ t).card := sum_congr rfl fun q _ => by rw [sum_boole, Nat.cast_id]
    rw [← h1, sum_congr rfl h3t, sum_const, smul_eq_mul, h7]
  have hdeg_eq3 : ∀ q ∈ Q, (TQ.filter fun t => q ∈ t).card = 3 := by
    intro q hq
    have hle := hdeg_le3 q hq
    by_contra hne
    have hlt : (TQ.filter fun t => q ∈ t).card ≤ 2 := by omega
    have hrest : ∑ r ∈ Q.erase q, (TQ.filter fun t => r ∈ t).card ≤ 18 := by
      calc ∑ r ∈ Q.erase q, (TQ.filter fun t => r ∈ t).card
          ≤ ∑ _r ∈ Q.erase q, 3 := sum_le_sum fun r hr => hdeg_le3 r (mem_of_mem_erase hr)
        _ = 18 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hq, hQ7]
    have hsp := add_sum_erase Q (fun r => (TQ.filter fun t => r ∈ t).card) hq
    omega
  have hA3 : A.card = 3 := h3t A hA
  have hBneA : B ≠ A := fun heq => by
    subst heq
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < B.card)
    exact disjoint_left.mp hdisj hx hx
  let M_A := A.biUnion fun q => (TQ.filter fun t => q ∈ t).erase A
  have hpw_A : (A : Set (Fin 13)).PairwiseDisjoint (fun q => (TQ.filter fun t => q ∈ t).erase A) := by
    intro q1 hq1 q2 hq2 hne
    refine disjoint_left.mpr fun t ht1 ht2 => ?_
    have htne : t ≠ A := (mem_erase.mp ht1).1
    have hsub : ({q1, q2} : Finset (Fin 13)) ⊆ t ∩ A :=
      insert_subset (mem_inter.mpr ⟨(mem_filter.mp (mem_erase.mp ht1).2).2, hq1⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp (mem_erase.mp ht2).2).2, hq2⟩))
    have h2 := card_le_card hsub; rw [card_pair hne] at h2
    have := hlin t (mem_filter.mp (mem_filter.mp (mem_erase.mp ht1).2).1).1 A (mem_filter.mp hA).1 htne
    omega
  have hMA_card : M_A.card = 6 := by
    rw [card_biUnion hpw_A]
    have hterm : ∀ q ∈ A, ((TQ.filter fun t => q ∈ t).erase A).card = 2 := fun q hq => by
      rw [card_erase_of_mem (mem_filter.mpr ⟨hA, hq⟩), hdeg_eq3 q ((mem_filter.mp hA).2.2 hq)]
    rw [sum_congr rfl hterm, sum_const, smul_eq_mul, hA3]
  have hMA_sub : M_A ⊆ (TQ.erase A).erase B := by
    intro t ht
    obtain ⟨q, hqA, hqt⟩ := mem_biUnion.mp ht
    have htneA : t ≠ A := (mem_erase.mp hqt).1
    have htTQ : t ∈ TQ := (mem_filter.mp (mem_erase.mp hqt).2).1
    have hqt' : q ∈ t := (mem_filter.mp (mem_erase.mp hqt).2).2
    have htneB : t ≠ B := fun heq => disjoint_left.mp hdisj hqA (heq ▸ hqt')
    exact mem_erase.mpr ⟨htneB, mem_erase.mpr ⟨htneA, htTQ⟩⟩
  have hle5 := card_le_card hMA_sub
  rw [card_erase_of_mem (mem_erase.mpr ⟨hBneA, hB⟩), card_erase_of_mem hA, h7] at hle5
  omega

lemma q_colors_ge3
    (L3 : Finset (Finset (Fin 13)))
    (c3 : ↑L3 → Fin 7) (S : Fin 7 → Finset (Fin 13))
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hS : ∀ c v, v ∈ S c ↔ ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1)
    (σ : Fin 7 → Fin 7) (hσ_inj : Function.Injective σ)
    (q : Fin 13) (hdq : 3 ≤ (L3.filter fun b => q ∈ b).card) :
    3 ≤ (univ.filter fun c : Fin 7 => q ∈ S (σ c)).card := by
  let Tq : Finset ↑L3 := L3.attach.filter fun A => q ∈ A.1
  have hTq_eq : Tq.card = (L3.filter fun b => q ∈ b).card := by
    refine card_bij (fun A _ => A.1) ?_ ?_ ?_
    · intro A hA; exact mem_filter.mpr ⟨A.2, (mem_filter.mp hA).2⟩
    · intro A _ B _ h; exact Subtype.ext h
    · intro b hb; exact ⟨⟨b, (mem_filter.mp hb).1⟩, mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hb).2⟩, rfl⟩
  have hσ_surj : Function.Surjective σ := Finite.injective_iff_surjective.mp hσ_inj
  let σinv : Fin 7 → Fin 7 := fun y => (hσ_surj y).choose
  have hσinv : ∀ y, σ (σinv y) = y := fun y => (hσ_surj y).choose_spec
  have hcard_le : Tq.card ≤ (univ.filter fun c : Fin 7 => q ∈ S (σ c)).card := by
    refine card_le_card_of_injOn (fun A => σinv (c3 A)) ?_ ?_
    · intro A hA
      exact mem_filter.mpr ⟨mem_univ _, by rw [hσinv]; exact (hS (c3 A) q).mpr ⟨A, rfl, (mem_filter.mp hA).2⟩⟩
    · intro A hA B hB heq
      dsimp only at heq
      have hcEq : c3 A = c3 B := by rw [← hσinv (c3 A), ← hσinv (c3 B), heq]
      by_contra hne
      exact hc3 A B hne ⟨q, mem_inter.mpr ⟨(mem_filter.mp hA).2, (mem_filter.mp hB).2⟩⟩ hcEq
  omega

lemma q_two_big_colors_of_not_small
    (L3 : Finset (Finset (Fin 13)))
    (c3 : ↑L3 → Fin 7) (S : Fin 7 → Finset (Fin 13))
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hS : ∀ c v, v ∈ S c ↔ ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1)
    (σ : Fin 7 → Fin 7) (hσ_inj : Function.Injective σ)
    (q : Fin 13) (hdq : 3 ≤ (L3.filter fun b => q ∈ b).card)
    (c_excl : Fin 7)
    (hnot5 : c_excl = 5 ∨ q ∉ S (σ 5)) (hnot6 : c_excl = 6 ∨ q ∉ S (σ 6)) :
    ∃ c1 c2 : Fin 5, c1 < c2 ∧ c1.1 ≠ c_excl.1 ∧ c2.1 ≠ c_excl.1 ∧
      q ∈ S (σ ⟨c1.1, by omega⟩) ∧ q ∈ S (σ ⟨c2.1, by omega⟩) := by
  let Cq : Finset (Fin 7) := univ.filter fun c : Fin 7 => q ∈ S (σ c)
  have hCq_ge3 : 3 ≤ Cq.card := q_colors_ge3 L3 c3 S hc3 hS σ hσ_inj q hdq
  let Bq : Finset (Fin 5) := univ.filter fun c : Fin 5 => c.1 ≠ c_excl.1 ∧ q ∈ S (σ ⟨c.1, by omega⟩)
  have hBq_ge2 : 2 ≤ Bq.card := by
    have hsub : Cq.erase c_excl ⊆ Bq.image (fun c : Fin 5 => (⟨c.1, by omega⟩ : Fin 7)) := by
      intro c hc
      obtain ⟨hne, hmem⟩ := mem_erase.mp hc
      have hqS := (mem_filter.mp hmem).2
      have hc_lt5 : c.1 < 5 := by
        by_contra hge
        have h56 : c = 5 ∨ c = 6 := by
          have := c.2; rcases Nat.eq_or_lt_of_le (show 5 ≤ c.1 by omega) with h5 | h6
          · exact Or.inl (Fin.ext h5.symm)
          · exact Or.inr (Fin.ext (by omega))
        rcases h56 with rfl | rfl
        · rcases hnot5 with h | h; exact hne h.symm; exact h hqS
        · rcases hnot6 with h | h; exact hne h.symm; exact h hqS
      exact mem_image.mpr ⟨⟨c.1, hc_lt5⟩, mem_filter.mpr ⟨mem_univ _, fun h => hne (Fin.ext h), hqS⟩, Fin.ext rfl⟩
    have hle := card_le_card hsub
    have himg : (Bq.image (fun c : Fin 5 => (⟨c.1, by omega⟩ : Fin 7))).card ≤ Bq.card := card_image_le
    have her : Cq.card - 1 ≤ (Cq.erase c_excl).card := pred_card_le_card_erase
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < Bq.card)
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact ⟨a, b, hlt, (mem_filter.mp ha).2.1, (mem_filter.mp hb).2.1, (mem_filter.mp ha).2.2, (mem_filter.mp hb).2.2⟩
  · exact ⟨b, a, hgt, (mem_filter.mp hb).2.1, (mem_filter.mp ha).2.1, (mem_filter.mp hb).2.2, (mem_filter.mp ha).2.2⟩

lemma q_one_big_color
    (L3 : Finset (Finset (Fin 13)))
    (c3 : ↑L3 → Fin 7) (S : Fin 7 → Finset (Fin 13))
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hS : ∀ c v, v ∈ S c ↔ ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1)
    (σ : Fin 7 → Fin 7) (hσ_inj : Function.Injective σ)
    (q : Fin 13) (hdq : 3 ≤ (L3.filter fun b => q ∈ b).card) :
    ∃ cb : Fin 5, q ∈ S (σ ⟨cb.1, by omega⟩) := by
  let Cq : Finset (Fin 7) := univ.filter fun c : Fin 7 => q ∈ S (σ c)
  have hCq_ge3 : 3 ≤ Cq.card := q_colors_ge3 L3 c3 S hc3 hS σ hσ_inj q hdq
  have hsub : ¬ Cq ⊆ {(5 : Fin 7), (6 : Fin 7)} := fun h => by
    have := (card_le_card h).trans card_le_two; omega
  rw [Finset.not_subset] at hsub
  obtain ⟨c, hcCq, hcnot⟩ := hsub
  simp only [mem_insert, mem_singleton, not_or] at hcnot
  have hlt5 : c.1 < 5 := by
    have := c.2
    have h5 : c.1 ≠ 5 := fun h => hcnot.1 (Fin.ext h)
    have h6 : c.1 ≠ 6 := fun h => hcnot.2 (Fin.ext h)
    omega
  exact ⟨⟨c.1, hlt5⟩, (mem_filter.mp hcCq).2⟩

lemma hit_ge_one_of_common_triple
    (L : Finset (Finset (Fin 13)))
    (S_c : Finset (Fin 13)) (v q : Fin 13)
    (t : Finset (Fin 13)) (ht : t ∈ L.filter (fun b => 3 ≤ b.card))
    (hvt : v ∈ t) (hqt : q ∈ t) (hqS : q ∈ S_c) :
    1 ≤ (univ.filter fun u => u ∈ S_c ∧ ∃ B ∈ L.filter (fun b => 3 ≤ b.card), v ∈ B ∧ u ∈ B).card := by
  exact Finset.card_pos.mpr ⟨q, by simp only [mem_filter, mem_univ, true_and]; exact ⟨hqS, t, mem_filter.mp ht, hvt, hqt⟩⟩

lemma fin6_match (ks : Fin 6 → ℕ) (i : Fin 6) :
    (match i.1 with | 0 => ks 0 | 1 => ks 1 | 2 => ks 2 | 3 => ks 3 | 4 => ks 4 | _ => ks 5) = ks i := by
  fin_cases i <;> rfl


end E19H1P6Shared

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1

open Finset
open scoped Classical

/-- H1: `|L_3| = 12`, `Δ_3 = 4`, `[6,6,6,6,6,3,3]`, `|P| = 6`, `n_3 = 0`. -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  let d3 := fun v : Fin 13 => (L3.filter fun b => v ∈ b).card
  let P := univ.filter fun v : Fin 13 => d3 v ≤ 2
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∀ b ∈ L, b.card ≤ 3) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  L3.card = 12 →
  (∃ v : Fin 13, d3 v = 4) →
  (∀ v : Fin 13, d3 v ≤ 4) →
  P.card = 6 →
  (univ.filter fun v : Fin 13 => d3 v = 3).card = 0 →
  (∃ (c3 : ↑L3 → Fin 7) (S : Fin 7 → Finset (Fin 13)),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    (∀ c v, v ∈ S c ↔ ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1) ∧
    (∀ c : Fin 7, (S c).card = if c.1 < 5 then 6 else 3)) →
  False

/-- H2: `|L_3| = 12`, `Δ_3 = 4`, `[6,6,6,6,6,3,3]`, `|P| = 6`, `n_3 = 1`. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  let d3 := fun v : Fin 13 => (L3.filter fun b => v ∈ b).card
  let P := univ.filter fun v : Fin 13 => d3 v ≤ 2
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∀ b ∈ L, b.card ≤ 3) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  L3.card = 12 →
  (∃ v : Fin 13, d3 v = 4) →
  (∀ v : Fin 13, d3 v ≤ 4) →
  P.card = 6 →
  (univ.filter fun v : Fin 13 => d3 v = 3).card = 1 →
  (∃ (c3 : ↑L3 → Fin 7) (S : Fin 7 → Finset (Fin 13)),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    (∀ c v, v ∈ S c ↔ ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1) ∧
    (∀ c : Fin 7, (S c).card = if c.1 < 5 then 6 else 3)) →
  False

/-- H3: `|L_3| = 12`, `Δ_3 = 4`, `[6,6,6,6,6,3,3]`, `|P| = 6`, `n_3 = 2`. -/
def H3 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  let d3 := fun v : Fin 13 => (L3.filter fun b => v ∈ b).card
  let P := univ.filter fun v : Fin 13 => d3 v ≤ 2
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∀ b ∈ L, b.card ≤ 3) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  L3.card = 12 →
  (∃ v : Fin 13, d3 v = 4) →
  (∀ v : Fin 13, d3 v ≤ 4) →
  P.card = 6 →
  (univ.filter fun v : Fin 13 => d3 v = 3).card = 2 →
  (∃ (c3 : ↑L3 → Fin 7) (S : Fin 7 → Finset (Fin 13)),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    (∀ c v, v ∈ S c ↔ ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1) ∧
    (∀ c : Fin 7, (S c).card = if c.1 < 5 then 6 else 3)) →
  False

/-- H4: `|L_3| = 12`, `Δ_3 = 4`, `[6,6,6,6,6,3,3]`, `|P| = 6`, `3 ≤ n_3`. -/
def H4 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  let d3 := fun v : Fin 13 => (L3.filter fun b => v ∈ b).card
  let P := univ.filter fun v : Fin 13 => d3 v ≤ 2
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∀ b ∈ L, b.card ≤ 3) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  L3.card = 12 →
  (∃ v : Fin 13, d3 v = 4) →
  (∀ v : Fin 13, d3 v ≤ 4) →
  P.card = 6 →
  3 ≤ (univ.filter fun v : Fin 13 => d3 v = 3).card →
  (∃ (c3 : ↑L3 → Fin 7) (S : Fin 7 → Finset (Fin 13)),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    (∀ c v, v ∈ S c ↔ ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1) ∧
    (∀ c : Fin 7, (S c).card = if c.1 < 5 then 6 else 3)) →
  False

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 L L3 d3 P hsize hlin hcov hb3 hMcore h12 hmax4 hd4 hP6 hcol
  let n3 := (univ.filter fun v : Fin 13 => d3 v = 3).card
  by_cases hn0 : n3 = 0
  · exact h1 L hsize hlin hcov hb3 hMcore h12 hmax4 hd4 hP6 hn0 hcol
  · by_cases hn1 : n3 = 1
    · exact h2 L hsize hlin hcov hb3 hMcore h12 hmax4 hd4 hP6 hn1 hcol
    · by_cases hn2 : n3 = 2
      · exact h3 L hsize hlin hcov hb3 hMcore h12 hmax4 hd4 hP6 hn2 hcol
      · exact h4 L hsize hlin hcov hb3 hMcore h12 hmax4 hd4 hP6 (by change 3 ≤ n3; omega) hcol

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
