import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1

/-! Close the twelve-block singleton-disjoint case when the outside points all have degree at least three. -/

open Finset
open scoped Classical
open E19H3Bal6Engine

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

/- A six-color precover when all low-degree points of the twelve-block case are on the four-set. -/

open Finset
open scoped Classical
open E19H3Bal6Engine E19H3Proof

namespace E19TwelveInside

set_option maxHeartbeats 1000000 in
theorem close_inside_degree_one (L : Finset (Finset (Fin 13)))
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
    (hc5 : ∀ A, A.1 = b → c A = 5)
    (hcap : ∀ i : Fin 6, i.val < 5 →
      ((univ.filter fun A : ↑(L.filter fun a => 3 ≤ a.card) => c A = i).biUnion (·.1)).card ≤ 6)
    (hout : ∀ v : Fin 13, v ∉ b →
      3 ≤ ((L.filter fun a => 3 ≤ a.card).filter fun a => v ∈ a).card) : False := by
  let L3 := L.filter fun a => 3 ≤ a.card
  let d (v : Fin 13) := (L3.filter fun a => v ∈ a).card
  let S (i : Fin 6) := (univ.filter fun A : ↑L3 => c A = i).biUnion (·.1)
  let G := b.filter fun v => d v = 1
  let B : ↑L3 := ⟨b, mem_filter.mpr ⟨hb, by omega⟩⟩
  have hG : G.card ≤ 4 := (card_le_card (filter_subset _ _)).trans (le_of_eq hb4)
  let f : ↑G ≃ Fin G.card := Fintype.equivFinOfCardEq (Fintype.card_coe G)
  let cols (i : Fin 5) : Fin 6 := i.castSucc
  let F (i : Fin 5) := univ.filter fun v : ↑G => (f v).val = i.val ∨ (f v).val + 1 = i.val
  let A (i : Fin 5) : Finset (Fin 13) := (F i).image Subtype.val
  let need (v : Fin 13) := if v ∈ G then 2 else 0
  have hA_free (i : Fin 5) (v : Fin 13) (hv : v ∈ A i) : v ∉ S (cols i) := by
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
    intro h
    obtain ⟨X, hX, hvX⟩ := mem_biUnion.mp h
    have hvb := (mem_filter.mp u.2).1
    have hdv : d u.1 = 1 := (mem_filter.mp u.2).2
    have hXb : X.1 ≠ b := by
      intro he
      have hj := congrArg Fin.val ((hc5 X he).symm.trans (mem_filter.mp hX).2)
      change 5 = i.val at hj
      have := i.isLt
      omega
    have hsub : ({b, X.1} : Finset (Finset (Fin 13))) ⊆ L3.filter (fun a => u.1 ∈ a) :=
      insert_subset (mem_filter.mpr ⟨B.2, hvb⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨X.2, hvX⟩))
    have hh := card_le_card hsub
    rw [card_pair hXb.symm] at hh
    change 2 ≤ d u.1 at hh
    omega
  have hneed (v : Fin 13) : need v ≤ (univ.filter fun i : Fin 5 => v ∈ A i).card := by
    by_cases hv : v ∈ G
    · let u : ↑G := ⟨v, hv⟩
      have hu : (f u).val < 4 := (f u).isLt.trans_le hG
      let i : Fin 5 := ⟨(f u).val, by omega⟩
      let j : Fin 5 := ⟨(f u).val + 1, by omega⟩
      have hmemI : v ∈ A i := mem_image.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩, rfl⟩
      have hmemJ : v ∈ A j := mem_image.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, Or.inr rfl⟩, rfl⟩
      have hsub : ({i,j} : Finset (Fin 5)) ⊆ univ.filter fun t : Fin 5 => v ∈ A t :=
        insert_subset (mem_filter.mpr ⟨mem_univ _, hmemI⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hmemJ⟩))
      have h := card_le_card hsub
      have hne : i ≠ j := by
        intro he
        have hh := congrArg (Fin.val : Fin 5 → ℕ) he
        change (f u).val = (f u).val + 1 at hh
        omega
      simpa only [need, if_pos hv, card_pair hne] using h
    · simp [need, hv]
  have hA_card (i : Fin 5) : (A i).card ≤ 2 := by
    let X := univ.filter fun v : ↑G => (f v).val = i.val
    let Y := univ.filter fun v : ↑G => (f v).val + 1 = i.val
    have hX : X.card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      exact f.injective (Fin.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm))
    have hY : Y.card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      apply f.injective
      apply Fin.ext
      have hx' := (mem_filter.mp hx).2
      have hy' := (mem_filter.mp hy).2
      omega
    have hsub : F i ⊆ X ∪ Y := by
      intro v hv
      rcases (mem_filter.mp hv).2 with h | h
      · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _, h⟩))
      · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _, h⟩))
    exact ((card_image_le.trans (card_le_card hsub)).trans (card_union_le X Y)).trans (Nat.add_le_add hX hY)
  let margin (_ : Fin 5) (_ : Fin 13) := 2
  have hm (i : Fin 5) (v : Fin 13) (hv : v ∈ A i) :
      margin i v + (need v - 1 -
        (univ.filter fun j : Fin 5 => i.val < j.val ∧ v ∈ A j).card) +
        (S (cols i)).card + 2 * d v + (if v ∈ b then 1 else 0) ≤ 12 := by
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
    obtain ⟨hvb, hdv⟩ := mem_filter.mp u.2
    have hcap' : (S (cols i)).card ≤ 6 := hcap (cols i) i.isLt
    simp only [margin, need, if_pos u.2, hdv, if_pos hvb]
    omega
  have hcnt (i : Fin 5) (q : ℕ) : ((A i).filter fun v => margin i v ≤ q).card ≤ q := by
    by_cases hq : 2 ≤ q
    · exact (card_le_card (filter_subset _ _)).trans ((hA_card i).trans hq)
    · simp [margin, hq]
  obtain ⟨N, _, hmatch, havoid, _, _, hcover⟩ :=
    build_precover_of_margin_counts L hsize hlin hcov b hb hb4 hb3 S cols
      (fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 6 → ℕ) h)) need A hA_free hneed margin hm hcnt
  have hcontain (X : ↑L3) : X.1 ⊆ S (c X) := fun v hv =>
    mem_biUnion.mpr ⟨X, mem_filter.mpr ⟨mem_univ _, rfl⟩, hv⟩
  have hrem (v : Fin 13) :
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤
        if v ∈ b then 7 else 6 := by
    have hp := hcover v
    have hdegP := deg_eq_12_n4_one L hsize hlin hcov b hb hb4 hb3 v
    change (L.filter fun e => e.card = 2 ∧ v ∈ e).card + 2 * d v +
      (if v ∈ b then 1 else 0) = 12 at hdegP
    have hsplit := card_sdiff_add_card_inter
      (L.filter fun e => e.card = 2 ∧ v ∈ e) (univ.biUnion N)
    by_cases hvb : v ∈ b
    · rw [if_pos hvb] at hdegP ⊢
      have hpos : 0 < d v := card_pos.mpr ⟨b, mem_filter.mpr ⟨B.2, hvb⟩⟩
      by_cases hdv : d v = 1
      · have hvG : v ∈ G := mem_filter.mpr ⟨hvb, hdv⟩
        simp only [need, if_pos hvG] at hp
        omega
      · omega
    · rw [if_neg hvb] at hdegP ⊢
      have hh : 3 ≤ d v := hout v hvb
      omega
  refine close_of_k6_star_precover L hlin b hb hb4 hMcore c hc N hmatch
    (fun X e he => (havoid (c X) e he).symm.mono_left (hcontain X)) (0 : Fin 13) ?_ ?_
  · intro v
    have h := hrem v
    split_ifs at h <;> omega
  · intro v hv
    have h : v ∉ b := fun hb => hv (mem_insert_of_mem hb)
    simpa only [if_neg h] using hrem v

end E19TwelveInside

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1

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
  Disjoint b₁ t.1 → (∃ v, v ∉ b₁ ∧ d v = 0) → False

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
  Disjoint b₁ t.1 → (∀ v, v ∉ b₁ → 0 < d v) → (∃ v, v ∉ b₁ ∧ d v ≤ 2) → False

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 L L3 d hsize hlin hcov hMcore hL3 hW b hb hb4 hb3 hd4
    c hc hsz t ht hdis hlow
  by_cases hzero : ∃ v, v ∉ b ∧ d v = 0
  · exact h1 L hsize hlin hcov hMcore hL3 hW b hb hb4 hb3 hd4 c hc hsz t ht hdis hzero
  have hpos (v : Fin 13) (hv : v ∉ b) : 0 < d v :=
    Nat.pos_of_ne_zero fun hh => hzero ⟨v, hv, hh⟩
  by_cases hout : ∃ v, v ∉ b ∧ d v ≤ 2
  · exact h2 L hsize hlin hcov hMcore hL3 hW b hb hb4 hb3 hd4 c hc hsz t ht hdis hpos hout
  have hdout (v : Fin 13) (hv : v ∉ b) : 3 ≤ d v :=
    Nat.le_of_not_gt fun hh => hout ⟨v, hv, by omega⟩
  have h5 : (univ.filter fun A : ↑(L3.erase b) => c A = 5).card ≤ 1 := by
    simpa using (hsz 5).le
  have huniq (A : ↑(L3.erase b)) (ha : c A = 5) : A = t :=
    card_le_one.mp h5 A (mem_filter.mpr ⟨mem_univ _, ha⟩) t (mem_filter.mpr ⟨mem_univ _, ht⟩)
  let embed (A : ↑L3) (ha : A.1 ≠ b) : ↑(L3.erase b) := ⟨A.1, mem_erase.mpr ⟨ha, A.2⟩⟩
  let col (A : ↑L3) : Fin 6 := if ha : A.1 = b then 5 else c (embed A ha)
  have hproper (A B : ↑L3) (hne : A ≠ B) (hint : (A.1 ∩ B.1).Nonempty) : col A ≠ col B := by
    intro he
    by_cases ha : A.1 = b
    · have hb' : B.1 ≠ b := fun h => hne (Subtype.ext (ha.trans h.symm))
      have hcB : c (embed B hb') = 5 := by simpa only [col, dif_pos ha, dif_neg hb'] using he.symm
      have heq : B.1 = t.1 := congrArg Subtype.val (huniq _ hcB)
      rw [ha, heq, disjoint_iff_inter_eq_empty.mp hdis] at hint
      exact not_nonempty_empty hint
    · by_cases hb' : B.1 = b
      · have hcA : c (embed A ha) = 5 := by simpa only [col, dif_neg ha, dif_pos hb'] using he
        have heq : A.1 = t.1 := congrArg Subtype.val (huniq _ hcA)
        rw [heq, hb', disjoint_iff_inter_eq_empty.mp hdis.symm] at hint
        exact not_nonempty_empty hint
      · exact hc _ _ (fun heq => hne (Subtype.ext (congrArg (fun X : ↑(L3.erase b) => X.1) heq))) hint
          (by simpa only [col, dif_neg ha, dif_neg hb'] using he)
  have hcol5 (A : ↑L3) (h : A.1 = b) : col A = 5 := by simp [col, h]
  let S (i : Fin 6) := (univ.filter fun A : ↑L3 => col A = i).biUnion (·.1)
  let R (i : Fin 6) := (univ.filter fun A : ↑(L3.erase b) => c A = i).biUnion (·.1)
  have hS (i : Fin 6) (hi : i.val < 5) : S i = R i := by
    ext v
    constructor
    · intro hv
      obtain ⟨A, hA, hv⟩ := mem_biUnion.mp hv
      have he := (mem_filter.mp hA).2
      have hAne : A.1 ≠ b := by
        intro ha
        have hh : 5 = i.val := congrArg Fin.val ((hcol5 A ha).symm.trans he)
        omega
      have hcol : c (embed A hAne) = i := by simpa only [col, dif_neg hAne] using he
      exact mem_biUnion.mpr ⟨embed A hAne, mem_filter.mpr ⟨mem_univ _, hcol⟩, hv⟩
    · intro hv
      obtain ⟨A, hA, hv⟩ := mem_biUnion.mp hv
      obtain ⟨ha, hAL⟩ := mem_erase.mp A.2
      let B : ↑L3 := ⟨A.1, hAL⟩
      have hcol : col B = i := by
        have hh : B.1 ≠ b := ha
        simpa only [col, dif_neg hh] using (mem_filter.mp hA).2
      exact mem_biUnion.mpr ⟨B, mem_filter.mpr ⟨mem_univ _, hcol⟩, hv⟩
  have hcap (i : Fin 6) (hi : i.val < 5) : (S i).card ≤ 6 := by
    rw [hS i hi]
    have hle := card_biUnion_le_card_mul (univ.filter fun A : ↑(L3.erase b) => c A = i)
      (fun A => A.1) 3 (fun A _ => hb3 A.1
        (mem_filter.mp (mem_erase.mp A.2).2).1 (mem_erase.mp A.2).1)
    rw [hsz i, if_pos hi] at hle
    exact hle
  exact E19TwelveInside.close_inside_degree_one L hsize hlin hcov b hb hb4 hb3 hMcore
    col hproper hcol5 hcap hdout

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
