import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1

/-! Close the high-degree singleton-intersection case for twelve large blocks. -/

open Finset
open scoped Classical
open E19H3Bal6Engine

namespace E19H3SmallCases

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

end E19H3SmallCases

namespace E19H3Proof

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

end E19H3Proof

/- A seven-color precover for the high-degree twelve-block case. -/

open Finset
open scoped Classical
open E19H3Bal6Engine E19H3Proof E19H3SmallCases

namespace E19TwelveHigh

set_option maxHeartbeats 1200000 in
theorem close_high_degree (L : Finset (Finset (Fin 13)))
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
    (hc6 : ∀ A, c A = 6 ↔ A.1 = b)
    (s : Fin 13) (hs : s ∈ b)
    (h5 : ∀ v ∈ b, v ≠ s →
      v ∉ (univ.filter fun A : ↑(L.filter fun a => 3 ≤ a.card) => c A = 5).biUnion (·.1))
    (hcap : ∀ i : Fin 7, i.val < 6 →
      ((univ.filter fun A : ↑(L.filter fun a => 3 ≤ a.card) => c A = i).biUnion (·.1)).card ≤
        if i.val < 5 then 6 else 3)
    (hdegree : ∀ v : Fin 13, (if v ∈ b then 2 else 3) ≤
      ((L.filter fun a => 3 ≤ a.card).filter fun a => v ∈ a).card) : False := by
  let L3 := L.filter fun a => 3 ≤ a.card
  let d (v : Fin 13) := (L3.filter fun a => v ∈ a).card
  let S (i : Fin 7) := (univ.filter fun A : ↑L3 => c A = i).biUnion (·.1)
  let G := b.filter fun v => d v = 2
  let lift (i : Fin 5) : Fin 7 := ⟨i.val, by omega⟩
  have hlift : Function.Injective lift := fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 7 → ℕ) h)
  have hG : G.card ≤ 4 := (card_le_card (filter_subset _ _)).trans (le_of_eq hb4)
  let B : ↑L3 := ⟨b, mem_filter.mpr ⟨hb, by omega⟩⟩
  have hB6 : c B = 6 := (hc6 B).mpr rfl
  let free (v : ↑G) := univ.filter fun i : Fin 5 => v.1 ∉ S (lift i)
  have hfree (v : ↑G) : 4 ≤ (free v).card := by
    let used := univ.filter fun i : Fin 7 => v.1 ∈ S i
    let blocked := univ.filter fun i : Fin 5 => v.1 ∈ S (lift i)
    have h6 : (6 : Fin 7) ∈ used := mem_filter.mpr ⟨mem_univ _, mem_biUnion.mpr
      ⟨B, mem_filter.mpr ⟨mem_univ _, hB6⟩, (mem_filter.mp v.2).1⟩⟩
    have hused : used.card = 2 := (card_colors_eq_d3 L3 c hc v.1).trans (mem_filter.mp v.2).2
    have hsub : blocked.image lift ⊆ used.erase 6 := by
      intro i hi
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
      refine mem_erase.mpr ⟨?_, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩⟩
      intro he
      have hj6 : j.val = 6 := congrArg Fin.val he
      have := j.isLt
      omega
    have hle := card_le_card hsub
    rw [card_image_of_injective _ hlift, card_erase_of_mem h6, hused] at hle
    have he : free v = univ \ blocked := by ext i; simp [free, blocked]
    rw [he, card_sdiff, inter_univ, card_univ, Fintype.card_fin]
    omega
  have hHall (U : Finset ↑G) : U.card ≤ (U.biUnion free).card := by
    by_cases he : U.Nonempty
    · obtain ⟨v, hv⟩ := he
      have hsub : free v ⊆ U.biUnion free := fun i hi => mem_biUnion.mpr ⟨v, hv, hi⟩
      have hU : U.card ≤ G.card := (card_le_card (subset_univ U)).trans_eq (by simp)
      exact hU.trans (hG.trans ((hfree v).trans (card_le_card hsub)))
    · simp [not_nonempty_iff_eq_empty.mp he]
  obtain ⟨f, hfinj, hfreeF⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective free).mp hHall
  let A (i : Fin 6) : Finset (Fin 13) :=
    if i.val < 5 then (univ.filter fun v : ↑G => (f v).val = i.val).image Subtype.val
    else G.erase s
  let cols (i : Fin 6) : Fin 7 := i.castSucc
  let need (v : Fin 13) := if v ∈ G then (if v = s then 1 else 2) else 0
  have hA (i : Fin 6) (v : Fin 13) (hv : v ∈ A i) : v ∈ G ∧ v ∉ S (cols i) := by
    by_cases hi : i.val < 5
    · simp only [A, if_pos hi] at hv
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
      have he : lift (f u) = cols i := Fin.ext (mem_filter.mp hu).2
      exact ⟨u.2, he ▸ (mem_filter.mp (hfreeF u)).2⟩
    · have hi5 : i = 5 := Fin.ext (by have := i.isLt; omega)
      subst i
      have hmem : v ∈ G.erase s := by simpa [A] using hv
      have hvg := (mem_erase.mp hmem).2
      exact ⟨hvg, h5 v (mem_filter.mp hvg).1 (mem_erase.mp hmem).1⟩
  have h5A : A 5 = G.erase s := by simp [A]
  have hneed (v : Fin 13) : need v ≤ (univ.filter fun t : Fin 6 => v ∈ A t).card := by
    by_cases hv : v ∈ G
    · let u : ↑G := ⟨v, hv⟩
      let i : Fin 6 := ⟨(f u).val, by omega⟩
      have hi : i.val < 5 := (f u).isLt
      have hm : v ∈ A i := by
        unfold A
        rw [if_pos hi]
        exact mem_image.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
      have hif : i ∈ univ.filter fun t : Fin 6 => v ∈ A t := mem_filter.mpr ⟨mem_univ _, hm⟩
      by_cases hvs : v = s
      · simp only [need, if_pos hv, if_pos hvs]
        exact card_pos.mpr ⟨i, hif⟩
      · simp only [need, if_pos hv, if_neg hvs]
        have h5f : (5 : Fin 6) ∈ univ.filter fun t : Fin 6 => v ∈ A t := by
          exact mem_filter.mpr ⟨mem_univ _, by rw [h5A]; exact mem_erase.mpr ⟨hvs, hv⟩⟩
        have hsub : ({i, 5} : Finset (Fin 6)) ⊆ univ.filter fun t : Fin 6 => v ∈ A t :=
          insert_subset hif (singleton_subset_iff.mpr h5f)
        have hle := card_le_card hsub
        have hne : i ≠ 5 := fun h => by rw [h] at hi; exact (by decide : ¬ (5 : Fin 6).val < 5) hi
        simpa only [card_pair hne] using hle
    · simp [need, hv]
  let margin (i : Fin 6) (_ : Fin 13) := if i.val < 5 then 1 else 3
  have hcnt (i : Fin 6) (q : ℕ) : ((A i).filter fun v => margin i v ≤ q).card ≤ q := by
    by_cases hi : i.val < 5
    · have hcard : (A i).card ≤ 1 := by
        unfold A
        rw [if_pos hi]
        apply card_le_one.mpr
        intro u hu v hv
        obtain ⟨u', hu', rfl⟩ := mem_image.mp hu
        obtain ⟨v', hv', rfl⟩ := mem_image.mp hv
        exact congrArg Subtype.val (hfinj (Fin.ext ((mem_filter.mp hu').2.trans (mem_filter.mp hv').2.symm)))
      by_cases hq : 1 ≤ q
      · exact (card_le_card (filter_subset _ _)).trans (hcard.trans hq)
      · simp [margin, hi, hq]
    · have hi5 : i = 5 := Fin.ext (by have := i.isLt; omega)
      subst i
      have hcard : (A 5).card ≤ 3 := by
        rw [h5A]
        have hsub : G.erase s ⊆ b.erase s := erase_subset_erase s (filter_subset _ _)
        have h := card_le_card hsub
        rw [card_erase_of_mem hs, hb4] at h
        exact h
      by_cases hq : 3 ≤ q
      · exact (card_le_card (filter_subset _ _)).trans (hcard.trans hq)
      · simp [margin, hq]
  have hmargin (i : Fin 6) (v : Fin 13) (hv : v ∈ A i) :
      margin i v + (need v - 1 -
        (univ.filter fun j : Fin 6 => i.val < j.val ∧ v ∈ A j).card) +
        (S (cols i)).card + 2 * d v + (if v ∈ b then 1 else 0) ≤ 12 := by
    obtain ⟨hvG, _⟩ := hA i v hv
    have hvd := (mem_filter.mp hvG).2
    have hvb := (mem_filter.mp hvG).1
    have hcap' : (S (cols i)).card ≤ if i.val < 5 then 6 else 3 := hcap (cols i) i.isLt
    rw [hvd, if_pos hvb]
    by_cases hi : i.val < 5
    · rw [if_pos hi] at hcap'
      have hp : need v - 1 -
          (univ.filter fun j : Fin 6 => i.val < j.val ∧ v ∈ A j).card = 0 := by
        by_cases he : v = s
        · simp only [need, if_pos hvG, if_pos he, Nat.sub_self, Nat.zero_sub]
        · have h5mem : (5 : Fin 6) ∈ univ.filter fun j : Fin 6 => i.val < j.val ∧ v ∈ A j :=
            mem_filter.mpr ⟨mem_univ _, hi, by rw [h5A]; exact mem_erase.mpr ⟨he, hvG⟩⟩
          have hh := card_pos.mpr ⟨5, h5mem⟩
          simp only [need, if_pos hvG, if_neg he]
          omega
      simp only [margin, if_pos hi, hp]
      omega
    · rw [if_neg hi] at hcap'
      have hn : need v ≤ 2 := by dsimp [need]; split_ifs <;> omega
      simp only [margin, if_neg hi]
      omega
  obtain ⟨N, hsub, hmatch, havoid, hpdisj, hunused, hcover⟩ :=
    build_precover_of_margin_counts L hsize hlin hcov b hb hb4 hb3 S cols
      (fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 7 → ℕ) h)) need A
      (fun i v hv => (hA i v hv).2) hneed margin hmargin hcnt
  have h6 : N 6 = ∅ := hunused 6 fun i he => by
    have hh : i.val = 6 := congrArg Fin.val he
    have hi := i.isLt
    omega
  have hcontain (X : ↑L3) : X.1 ⊆ S (c X) := fun v hv =>
    mem_biUnion.mpr ⟨X, mem_filter.mpr ⟨mem_univ _, rfl⟩, hv⟩
  have hrem (v : Fin 13) (hv : d v ≤ 2) :
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤
        if v = s then 6 else 5 := by
    have hpos := hdegree v
    have hvb : v ∈ b := by
      by_contra h
      rw [if_neg h] at hpos
      change 3 ≤ d v at hpos
      omega
    have hvd : d v = 2 := by rw [if_pos hvb] at hpos; change 2 ≤ d v at hpos; omega
    have hvG : v ∈ G := mem_filter.mpr ⟨hvb, hvd⟩
    have hp := hcover v
    have hdegP := deg_eq_12_n4_one L hsize hlin hcov b hb hb4 hb3 v
    change (L.filter fun e => e.card = 2 ∧ v ∈ e).card + 2 * d v +
      (if v ∈ b then 1 else 0) = 12 at hdegP
    have hsplit := card_sdiff_add_card_inter
      (L.filter fun e => e.card = 2 ∧ v ∈ e) (univ.biUnion N)
    rw [hvd, if_pos hvb] at hdegP
    simp only [need, if_pos hvG] at hp
    split_ifs at hp ⊢ <;> omega
  refine close_of_k7_beta_precover L hsize hlin hcov b hb hb4 hb3 hMcore c hc
    (fun X => (hc6 X).mp) N hsub hmatch
    (fun X e he => (havoid (c X) e he).symm.mono_left (hcontain X)) hpdisj h6 s ?_ ?_
  · intro v hv
    have h := hrem v hv
    split_ifs at h <;> omega
  · intro v hv hvs _
    simpa only [if_neg hvs] using hrem v hv

end E19TwelveHigh

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1

open Finset
open scoped Classical

def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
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
  12 ≤ (L3.biUnion id).card →
  ∀ b₁ ∈ L, b₁.card = 4 → (∀ b ∈ L, b ≠ b₁ → b.card ≤ 3) →
  (∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 4) →
  ∀ (c : ↑(L3.erase b₁) → Fin 6),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) →
    (∀ i : Fin 6, (Finset.univ.filter fun A : ↑(L3.erase b₁) => c A = i).card =
      if i.val < 5 then 2 else 1) →
  ∀ t : ↑(L3.erase b₁), c t = 5 →
  ¬ Disjoint b₁ t.1 → (∃ v ∈ b₁, d v < 2) → False

def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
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
  12 ≤ (L3.biUnion id).card →
  ∀ b₁ ∈ L, b₁.card = 4 → (∀ b ∈ L, b ≠ b₁ → b.card ≤ 3) →
  (∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 4) →
  ∀ (c : ↑(L3.erase b₁) → Fin 6),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) →
    (∀ i : Fin 6, (Finset.univ.filter fun A : ↑(L3.erase b₁) => c A = i).card =
      if i.val < 5 then 2 else 1) →
  ∀ t : ↑(L3.erase b₁), c t = 5 →
  ¬ Disjoint b₁ t.1 → (∀ v ∈ b₁, 2 ≤ d v) → (∃ v, v ∉ b₁ ∧ d v < 3) → False

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 L L3 d hsize hlin hcov hMcore hL3 hW b hb hb4 hb3 hd4
    c hc hsz t ht hmeet
  by_cases hinside : ∃ v ∈ b, d v < 2
  · exact h1 L hsize hlin hcov hMcore hL3 hW b hb hb4 hb3 hd4 c hc hsz t ht hmeet hinside
  have hminInside (v : Fin 13) (hv : v ∈ b) : 2 ≤ d v :=
    Nat.le_of_not_gt fun hh => hinside ⟨v, hv, hh⟩
  by_cases hout : ∃ v, v ∉ b ∧ d v < 3
  · exact h2 L hsize hlin hcov hMcore hL3 hW b hb hb4 hb3 hd4 c hc hsz t ht hmeet hminInside hout
  have hdegree (v : Fin 13) : (if v ∈ b then 2 else 3) ≤ d v := by
    by_cases hv : v ∈ b
    · simpa only [if_pos hv] using hminInside v hv
    · rw [if_neg hv]
      exact Nat.le_of_not_gt fun hh => hout ⟨v, hv, hh⟩
  obtain ⟨s, hs, hst⟩ := not_disjoint_iff.mp hmeet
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
  have htSupport : S 5 = t.1 := by
    change S ((5 : Fin 6).castSucc) = t.1
    rw [hS]
    have hcard : (univ.filter fun A : ↑T => c A = 5).card ≤ 1 := by
      have h := hsz 5
      norm_num at h ⊢
      exact h.le
    ext v
    constructor
    · intro hv
      obtain ⟨A, hA, hvA⟩ := mem_biUnion.mp hv
      have he := card_le_one.mp hcard A hA t (mem_filter.mpr ⟨mem_univ _, ht⟩)
      simpa only [he] using hvA
    · intro hv
      exact mem_biUnion.mpr ⟨t, mem_filter.mpr ⟨mem_univ _, ht⟩, hv⟩
  have havoid (v : Fin 13) (hv : v ∈ b) (hvs : v ≠ s) : v ∉ S 5 := by
    rw [htSupport]
    intro hvt
    have hsub : ({v, s} : Finset (Fin 13)) ⊆ b ∩ t.1 :=
      insert_subset (mem_inter.mpr ⟨hv, hvt⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hs, hst⟩))
    have hle := (card_le_card hsub).trans
      (hlin b hb t.1 (mem_filter.mp (mem_erase.mp t.2).2).1 (mem_erase.mp t.2).1.symm)
    rw [card_pair hvs] at hle
    omega
  have hcap (i : Fin 7) (hi : i.val < 6) : (S i).card ≤ if i.val < 5 then 6 else 3 := by
    let j : Fin 6 := ⟨i.val, hi⟩
    have he : j.castSucc = i := Fin.ext rfl
    rw [← he, hS]
    have hle := card_biUnion_le_card_mul (univ.filter fun A : ↑T => c A = j)
      (fun A => A.1) 3 (fun A _ => hb3 A.1
        (mem_filter.mp (mem_erase.mp A.2).2).1 (mem_erase.mp A.2).1)
    rw [hsz j] at hle
    change (R j).card ≤ if j.val < 5 then 6 else 3
    change (R j).card ≤ (if j.val < 5 then 2 else 1) * 3 at hle
    split_ifs at hle ⊢ <;> omega
  exact E19TwelveHigh.close_high_degree L hsize hlin hcov b hb hb4 hb3 hMcore
    C hC hC6 s hs havoid hcap hdegree

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
