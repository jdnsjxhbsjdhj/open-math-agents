import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1`

Splits `|L_3| = 13`, `Δ_3 = 4`, `n_0 ≤ 2`, `[6,6,6,6,6,6,3]` `7`-coloring into:
- `H1`: finite 5-slot `k = 7` schedule theorem (non-merge `|P \ S_6| ≤ 4` and `|P| = 5, S_6 ∩ P = ∅, ∑ hit(v, 6) ≥ 2`);
- `H2`: finite 5-slot `k = 6` merge schedule theorem (`|P| ≤ 5`, merged size-9 color contains `≥ 1` vertex of `P`);
- `H3`: remaining small slice (`|P| = 6`, or `|P| = 5 ∧ S_6 ∩ P = ∅ ∧ ∑ hit(v, 6) ≤ 1`).

Also proves directly the two single-orbit geometric exceptions (`4` degree-1 vertices in the same
big color, and the `2 × 2` grid in the `k = 6` merge branch) using `hit ≥ 1`.
-/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1

open Finset
open scoped Classical

/-- H1: finite 5-slot `k = 7` big-round schedule theorem on `Fin 6` (2,430 sorted tuples). -/
def H1 : Prop := ∀ (df in6 u : Fin 5 → ℕ),
  (∀ i j : Fin 5, i ≤ j → 128 * df j + 64 * in6 j + u j ≤ 128 * df i + 64 * in6 i + u i) →
  (∀ i : Fin 5, (df i = 0 ∧ in6 i = 0 ∧ u i = 0) ∨
    ((df i = 2 ∨ df i = 3 ∨ df i = 4) ∧ in6 i ≤ 1 ∧ (df i = 4 → in6 i = 0) ∧ u i < 64 ∧
      (univ.filter fun t : Fin 6 => (u i).testBit t.val = true).card = 4 - df i - in6 i)) →
  (1 ≤ ∑ i : Fin 5, df i ∧ ∑ i : Fin 5, df i ≤ 13) →
  (univ.filter fun i : Fin 5 => df i = 4).card ≤ 2 →
  (univ.filter fun i : Fin 5 => in6 i = 1).card ≤ 1 →
  (∀ r : Fin 5,
    (∑ i : Fin 5, if (u i).testBit r.val = true then (if df i = 3 then 4 else if df i = 2 then 1 else 0) else 0) ≤
    (∑ i : Fin 5, if (u i).testBit (r.val + 1) = true then (if df i = 3 then 4 else if df i = 2 then 1 else 0) else 0)) →
  (univ.filter fun i : Fin 5 => df i = 3 ∧ in6 i = 0 ∧ u i = 32).card ≤ 3 →
  (univ.filter fun i : Fin 5 => df i = 2 ∧ in6 i = 0 ∧ u i = 48).card ≤ 4 →
  let ok (s : Fin 5) : Prop := ∃ (rev : Bool) (a : Fin 5 → ℕ),
    (∀ i : Fin 5, ∀ t : Fin 6, (a i).testBit t.val = true →
      (u i).testBit (if rev then 5 - t.val else t.val) = false ∧ 0 < df i) ∧
    (∀ i : Fin 5, (univ.filter fun t : Fin 6 => (a i).testBit t.val = true).card =
      if 0 < df i then 2 * df i - 2 + in6 i - (if i = s then 1 else 0) else 0) ∧
    (∀ t : Fin 6, ∀ b : Fin 5, (univ.filter fun i : Fin 5 =>
      (a i).testBit t.val = true ∧
      1 + (if i = s then 1 else 0) +
        (univ.filter fun t' : Fin 6 => t < t' ∧ (a i).testBit t'.val = true).card ≤ b.val).card ≤ b.val)
  if (univ.filter fun i : Fin 5 => 0 < df i ∧ in6 i = 0).card ≤ 4 then
    ∃ s : Fin 5, 0 < df s ∧
      ((univ.filter fun i : Fin 5 => 0 < df i ∧ in6 i = 0).card = 4 → in6 s = 0) ∧ ok s
  else if (univ.filter fun i : Fin 5 => df i = 3).card = 3 then
    ∀ s : Fin 5, df s = 3 → ok s
  else
    ∃ sbad : Fin 5, ∀ s : Fin 5, s ≠ sbad → ok s

/-- H2: finite 5-slot `k = 6` `[9,6,6,6,6,6]` merge schedule theorem (2,277 sorted tuples). -/
def H2 : Prop := ∀ (df in0 u : Fin 5 → ℕ),
  (∀ i j : Fin 5, i ≤ j → 64 * df j + 32 * in0 j + u j ≤ 64 * df i + 32 * in0 i + u i) →
  (∀ i : Fin 5, (df i = 0 ∧ in0 i = 0 ∧ u i = 0) ∨
    ((df i = 2 ∨ df i = 3 ∨ df i = 4) ∧ in0 i ≤ 1 ∧ (df i = 4 → in0 i = 0) ∧ u i < 32 ∧
      (univ.filter fun t : Fin 5 => (u i).testBit t.val = true).card = 4 - df i - in0 i)) →
  (1 ≤ ∑ i : Fin 5, df i ∧ ∑ i : Fin 5, df i ≤ 13) →
  (univ.filter fun i : Fin 5 => df i = 4).card ≤ 2 →
  (1 ≤ (univ.filter fun i : Fin 5 => in0 i = 1).card ∨ df 4 = 0) →
  (∀ r : Fin 4,
    (∑ i : Fin 5, if (u i).testBit r.val = true then (if df i = 3 then 4 else if df i = 2 then 1 else 0) else 0) ≤
    (∑ i : Fin 5, if (u i).testBit (r.val + 1) = true then (if df i = 3 then 4 else if df i = 2 then 1 else 0) else 0)) →
  (univ.filter fun i : Fin 5 => df i = 3 ∧ in0 i = 0 ∧ u i = 16).card ≤ 3 →
  ¬ ((univ.filter fun i : Fin 5 => df i = 2 ∧ in0 i = 0 ∧ u i = 24).card = 4 ∧
     (univ.filter fun i : Fin 5 => df i = 2 ∧ in0 i = 1 ∧ u i = 16).card = 1) →
  ∃ (rev : Bool) (t2 : Finset (Fin 5)) (a : Fin 5 → ℕ),
    t2.card ≤ 2 ∧
    (∀ i : Fin 5, df i = 4 → i ∈ t2) ∧
    (∀ i : Fin 5, ∀ t : Fin 6, (a i).testBit t.val = true → 0 < df i ∧
      (if t.val = 0 then in0 i = 0 else (u i).testBit (if rev then 5 - t.val else t.val - 1) = false)) ∧
    (∀ i : Fin 5, (univ.filter fun t : Fin 6 => (a i).testBit t.val = true).card =
      if 0 < df i then 2 * df i - 2 - (if i ∈ t2 then 1 else 0) else 0) ∧
    (∀ t : Fin 6, ∀ b : Fin 5, (univ.filter fun i : Fin 5 =>
      (a i).testBit t.val = true ∧
      (let base := 1 + if i ∈ t2 then 1 else 0
       let fut := (univ.filter fun t' : Fin 6 => t < t' ∧ (a i).testBit t'.val = true).card
       (if t.val = 0 then base + fut - 3 else base + fut) ≤ b.val)).card ≤ b.val)

/-- H3: remaining slice of `|L_3| = 13`, `Δ_3 = 4`, `n_0 ≤ 2` (`|P| = 6`, or `|P| = 5 ∧ S_6 ∩ P = ∅ ∧ ∑ hit(v,6) ≤ 1`). -/
def H3 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  let P := univ.filter fun v : Fin 13 => (L3.filter fun b => v ∈ b).card ≤ 2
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
  L3.card = 13 →
  (∃ v : Fin 13, (L3.filter fun b => v ∈ b).card = 4) →
  (∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 4) →
  (univ.filter fun v : Fin 13 => (L3.filter fun b => v ∈ b).card = 0).card ≤ 2 →
  (∃ (c3 : ↑L3 → Fin 7) (S : Fin 7 → Finset (Fin 13)),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    (∀ c v, v ∈ S c ↔ ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1) ∧
    (∀ c : Fin 7, (S c).card = if c.1 < 6 then 6 else 3) ∧
    (P.card = 6 ∨ (P.card = 5 ∧ Disjoint (S 6) P ∧
      (∑ v ∈ P, (((L3.filter fun b => v ∈ b).biUnion fun b => b.erase v) ∩ S 6).card) ≤ 1))) →
  False

section

open E19BatchAEngine E19H1Infra E19H1Closers1

private lemma card3_of_L3 (L : Finset (Finset (Fin 13))) (hb3 : ∀ b ∈ L, b.card ≤ 3) :
    ∀ b ∈ L.filter (fun b => 3 ≤ b.card), b.card = 3 := fun b hb => by
  have h1 := (mem_filter.mp hb).1
  have h2 := (mem_filter.mp hb).2
  have h3 := hb3 b h1
  omega

private lemma sum_d3_eq_39 (L : Finset (Finset (Fin 13))) (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (hL13 : (L.filter fun b => 3 ≤ b.card).card = 13) :
    ∑ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 39 := by
  let L3 := L.filter fun b => 3 ≤ b.card
  have hc3 := card3_of_L3 L hb3
  calc ∑ v : Fin 13, (L3.filter fun b => v ∈ b).card
      = ∑ v : Fin 13, ∑ b ∈ L3, if v ∈ b then 1 else 0 := by
          refine sum_congr rfl fun v _ => by rw [card_filter]
    _ = ∑ b ∈ L3, ∑ v : Fin 13, if v ∈ b then 1 else 0 := sum_comm
    _ = ∑ b ∈ L3, b.card := sum_congr rfl fun b _ => by
          rw [← card_filter]; congr 1; ext v; simp
    _ = ∑ _b ∈ L3, 3 := sum_congr rfl fun b hb => hc3 b hb
    _ = 39 := by rw [sum_const, smul_eq_mul, hL13]

private lemma sum_def_eq_13 (L : Finset (Finset (Fin 13))) (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (hL13 : (L.filter fun b => 3 ≤ b.card).card = 13)
    (hd4 : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 4) :
    ∑ v : Fin 13, (4 - ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card) = 13 := by
  have hsum := sum_d3_eq_39 L hb3 hL13
  have hadd : ∑ v : Fin 13, (4 - ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card) +
      ∑ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card =
      ∑ _v : Fin 13, 4 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun v _ => by have := hd4 v; omega
  rw [hsum, sum_const, smul_eq_mul, card_univ, Fintype.card_fin] at hadd; omega

private lemma avail_lb_hit (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (Sc : Finset (Fin 13)) (v : Fin 13) (hvnot : v ∉ Sc) :
    let L3 := L.filter fun b => 3 ≤ b.card
    let N3v := (L3.filter fun b => v ∈ b).biUnion fun b => b.erase v
    12 + (N3v ∩ Sc).card - 2 * (L3.filter fun b => v ∈ b).card - Sc.card ≤
      ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e Sc).card := by
  intro L3 N3v
  let Ev := L.filter fun e => e.card = 2 ∧ v ∈ e
  have h12 := deg_eq_12_n4_zero L hsize hlin hcov hb3 v
  have hEv_card : Ev.card + 2 * (L3.filter fun b => v ∈ b).card = 12 := h12
  let Ebad := Ev.filter fun e => ¬ Disjoint e Sc
  have hsplit : (Ev.filter fun e => Disjoint e Sc).card + Ebad.card = Ev.card :=
    card_filter_add_card_filter_not _
  have hbad_le : Ebad.card ≤ (Sc \ N3v).card := by
    have hmap : ∀ e ∈ Ebad, ∃ w ∈ Sc \ N3v, e = {v, w} := by
      intro e he
      have heEv : e ∈ Ev := (mem_filter.mp he).1
      have heL : e ∈ L := (mem_filter.mp heEv).1
      have he2 : e.card = 2 := (mem_filter.mp heEv).2.1
      have hve : v ∈ e := (mem_filter.mp heEv).2.2
      obtain ⟨w, hwe, hwSc⟩ := not_disjoint_iff.mp (mem_filter.mp he).2
      have hwne : w ≠ v := fun h => hvnot (h ▸ hwSc)
      have heq : e = {v, w} := (eq_of_subset_of_card_le
        (insert_subset hve (singleton_subset_iff.mpr hwe))
        (by rw [card_pair hwne.symm, he2])).symm
      have hwnotN : w ∉ N3v := by
        intro hwN
        obtain ⟨b, hb, hwb⟩ := mem_biUnion.mp hwN
        have hbL3 : b ∈ L3 := (mem_filter.mp hb).1
        have hbL : b ∈ L := (mem_filter.mp hbL3).1
        have hvb : v ∈ b := (mem_filter.mp hb).2
        have hwb' : w ∈ b := (mem_erase.mp hwb).2
        have hneb : e ≠ b := fun h => by
          have := (mem_filter.mp hbL3).2; rw [← h, he2] at this; omega
        have hsub : ({v, w} : Finset (Fin 13)) ⊆ e ∩ b :=
          insert_subset (mem_inter.mpr ⟨hve, hvb⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwe, hwb'⟩))
        have hle := (card_le_card hsub).trans (hlin e heL b hbL hneb)
        rw [card_pair hwne.symm] at hle; omega
      exact ⟨w, mem_sdiff.mpr ⟨hwSc, hwnotN⟩, heq⟩
    refine card_le_card_of_injOn (fun e => if h : e ∈ Ebad then (hmap e h).choose else v)
      (fun e he => by
        have he' : e ∈ Ebad := mem_coe.mp he
        dsimp only; rw [dif_pos he']; exact mem_coe.mpr (hmap e he').choose_spec.1)
      (fun e1 h1 e2 h2 heq => by
        have h1' : e1 ∈ Ebad := mem_coe.mp h1
        have h2' : e2 ∈ Ebad := mem_coe.mp h2
        dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
        rw [(hmap e1 h1').choose_spec.2, (hmap e2 h2').choose_spec.2, heq])
  have hsdiff : (Sc \ N3v).card + (N3v ∩ Sc).card = Sc.card := by
    rw [inter_comm, add_comm]; exact card_inter_add_card_sdiff Sc N3v
  change 12 + (N3v ∩ Sc).card - 2 * (L3.filter fun b => v ∈ b).card - Sc.card ≤
    (Ev.filter fun e => Disjoint e Sc).card
  omega

private lemma color_class_blocks_card {L3 : Finset (Finset (Fin 13))}
    (hc3_card : ∀ b ∈ L3, b.card = 3)
    {k : ℕ} (c3 : ↑L3 → Fin k)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (S : Fin k → Finset (Fin 13))
    (hS : ∀ c v, v ∈ S c ↔ ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1)
    (c : Fin k) :
    (S c).card = 3 * (univ.filter fun A : ↑L3 => c3 A = c).card := by
  let Fc := univ.filter fun A : ↑L3 => c3 A = c
  have hEq : S c = Fc.biUnion fun A => A.1 := by
    ext v; simp only [hS c v, mem_biUnion, Fc, mem_filter, mem_univ, true_and]
  have hpw : (Fc : Set ↑L3).PairwiseDisjoint (fun A => A.1) := by
    intro A hA B hB hne
    refine disjoint_iff_inter_eq_empty.mpr ?_
    by_contra hne_i
    exact hc3 A B hne (nonempty_iff_ne_empty.mpr hne_i)
      ((mem_filter.mp hA).2.trans (mem_filter.mp hB).2.symm)
  rw [hEq, card_biUnion hpw]
  calc ∑ A ∈ Fc, A.1.card = ∑ _A ∈ Fc, 3 := sum_congr rfl fun A _ => hc3_card A.1 A.2
    _ = 3 * Fc.card := by rw [sum_const, smul_eq_mul, mul_comm]

private lemma colors_of_v_card {L3 : Finset (Finset (Fin 13))}
    {k : ℕ} (c3 : ↑L3 → Fin k)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (S : Fin k → Finset (Fin 13))
    (hS : ∀ c v, v ∈ S c ↔ ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1)
    (v : Fin 13) :
    (univ.filter fun c : Fin k => v ∈ S c).card = (L3.filter fun b => v ∈ b).card := by
  let Cv := univ.filter fun c : Fin k => v ∈ S c
  let Bv := univ.filter fun A : ↑L3 => v ∈ A.1
  have himg : Bv.image c3 = Cv := by
    ext c; simp only [mem_image, Bv, Cv, mem_filter, mem_univ, true_and, hS c v]
    exact ⟨fun ⟨A, hvA, hA⟩ => ⟨A, hA, hvA⟩, fun ⟨A, hA, hvA⟩ => ⟨A, hvA, hA⟩⟩
  have hinj : Set.InjOn c3 (Bv : Set ↑L3) := fun A hA B hB hEq => by
    by_contra hne
    exact hc3 A B hne ⟨v, mem_inter.mpr ⟨(mem_filter.mp hA).2, (mem_filter.mp hB).2⟩⟩ hEq
  have h1 : Cv.card = Bv.card := by rw [← himg, card_image_of_injOn hinj]
  have h2 : Bv.card = (L3.filter fun b => v ∈ b).card := by
    refine card_bij (fun A _ => A.1) (fun A hA => mem_filter.mpr ⟨A.2, (mem_filter.mp hA).2⟩)
      (fun A1 _ A2 _ h => Subtype.ext h) (fun b hb => ⟨⟨b, (mem_filter.mp hb).1⟩,
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hb).2⟩, rfl⟩)
  exact h1.trans h2

private lemma inter_big_card_le_4 {L : Finset (Finset (Fin 13))}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    {k : ℕ} (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (S : Fin k → Finset (Fin 13))
    (hS : ∀ c v, v ∈ S c ↔ ∃ A : ↑(L.filter fun b => 3 ≤ b.card), c3 A = c ∧ v ∈ A.1)
    {c₁ c₂ : Fin k} (hne : c₁ ≠ c₂) (hc1 : (S c₁).card = 6) (hc2 : (S c₂).card = 6) :
    (S c₁ ∩ S c₂).card ≤ 4 := by
  let L3 := L.filter fun b => 3 ≤ b.card
  have hc3_card := card3_of_L3 L hb3
  let F1 := univ.filter fun A : ↑L3 => c3 A = c₁
  let F2 := univ.filter fun B : ↑L3 => c3 B = c₂
  have hF1 : F1.card = 2 := by
    have h := color_class_blocks_card hc3_card c3 hc3 S hS c₁
    change (S c₁).card = 3 * F1.card at h; omega
  have hF2 : F2.card = 2 := by
    have h := color_class_blocks_card hc3_card c3 hc3 S hS c₂
    change (S c₂).card = 3 * F2.card at h; omega
  have hsub : S c₁ ∩ S c₂ ⊆ (F1 ×ˢ F2).biUnion fun p => p.1.1 ∩ p.2.1 := by
    intro v hv
    obtain ⟨hv1, hv2⟩ := mem_inter.mp hv
    obtain ⟨A, hAc, hvA⟩ := (hS c₁ v).mp hv1
    obtain ⟨B, hBc, hvB⟩ := (hS c₂ v).mp hv2
    exact mem_biUnion.mpr ⟨(A, B), mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hAc⟩,
      mem_filter.mpr ⟨mem_univ _, hBc⟩⟩, mem_inter.mpr ⟨hvA, hvB⟩⟩
  calc (S c₁ ∩ S c₂).card
      ≤ ((F1 ×ˢ F2).biUnion fun p => p.1.1 ∩ p.2.1).card := card_le_card hsub
    _ ≤ ∑ p ∈ F1 ×ˢ F2, (p.1.1 ∩ p.2.1).card := card_biUnion_le
    _ ≤ ∑ _p ∈ F1 ×ˢ F2, 1 := sum_le_sum fun p hp => by
          have h1 := (mem_filter.mp (mem_product.mp hp).1).2
          have h2 := (mem_filter.mp (mem_product.mp hp).2).2
          have hneAB : p.1.1 ≠ p.2.1 := fun h => hne (h1.symm.trans ((congrArg c3 (Subtype.ext h)).trans h2))
          exact hlin p.1.1 (mem_filter.mp p.1.2).1 p.2.1 (mem_filter.mp p.2.2).1 hneAB
    _ = 4 := by rw [sum_const, smul_eq_mul, card_product, hF1, hF2]

private lemma card_S6_eq_single {L3 : Finset (Finset (Fin 13))}
    (hc3_card : ∀ b ∈ L3, b.card = 3)
    (c3 : ↑L3 → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (S : Fin 7 → Finset (Fin 13))
    (hS : ∀ c v, v ∈ S c ↔ ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1)
    (hS6 : (S 6).card = 3) :
    ∃ B6 : ↑L3, c3 B6 = 6 ∧ S 6 = B6.1 := by
  have h1 : (univ.filter fun A : ↑L3 => c3 A = 6).card = 1 := by
    have := color_class_blocks_card hc3_card c3 hc3 S hS 6; omega
  obtain ⟨B6, hB6⟩ := card_eq_one.mp h1
  have hB6_mem : B6 ∈ univ.filter fun A : ↑L3 => c3 A = 6 := by rw [hB6]; exact mem_singleton_self _
  refine ⟨B6, (mem_filter.mp hB6_mem).2, ?_⟩
  ext v; rw [hS 6 v]
  constructor
  · rintro ⟨A, hA, hvA⟩
    have hAm : A ∈ univ.filter fun A : ↑L3 => c3 A = 6 := mem_filter.mpr ⟨mem_univ _, hA⟩
    rw [hB6, mem_singleton] at hAm; exact hAm ▸ hvA
  · intro hv; exact ⟨B6, (mem_filter.mp hB6_mem).2, hv⟩

private lemma good6_of_all_inter {L : Finset (Finset (Fin 13))}
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (hd4 : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 4)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (S : Fin 7 → Finset (Fin 13))
    (hS : ∀ c v, v ∈ S c ↔ ∃ A : ↑(L.filter fun b => 3 ≤ b.card), c3 A = c ∧ v ∈ A.1)
    (hS6 : (S 6).card = 3)
    (hall : ∀ c : Fin 6, (S 6 ∩ S c.castSucc).Nonempty) :
    let L3 := L.filter fun b => 3 ≤ b.card
    let P := univ.filter fun v : Fin 13 => (L3.filter fun b => v ∈ b).card ≤ 2
    (S 6 ∩ P).card ≤ 1 ∧
      ∀ v ∈ S 6 ∩ P, ∀ c : Fin 6, v ∉ S c.castSucc →
        1 ≤ (((L3.filter fun b => v ∈ b).biUnion fun b => b.erase v) ∩ S c.castSucc).card := by
  intro L3 P
  have hc3_card := card3_of_L3 L hb3
  obtain ⟨B6, hB6c, hS6eq⟩ := card_S6_eq_single hc3_card c3 hc3 S hS hS6
  constructor
  · have hsum_ge6 : 6 ≤ ∑ u ∈ S 6, ((L3.filter fun b => u ∈ b).card - 1) := by
      have hsub : (univ : Finset (Fin 6)) ⊆ (S 6).biUnion fun u =>
          univ.filter fun c : Fin 6 => u ∈ S c.castSucc := by
        intro c _
        obtain ⟨u, hu⟩ := hall c
        exact mem_biUnion.mpr ⟨u, (mem_inter.mp hu).1, mem_filter.mpr ⟨mem_univ _, (mem_inter.mp hu).2⟩⟩
      have h6 : 6 ≤ ∑ u ∈ S 6, (univ.filter fun c : Fin 6 => u ∈ S c.castSucc).card := by
        calc 6 = (univ : Finset (Fin 6)).card := by simp
          _ ≤ ((S 6).biUnion fun u => univ.filter fun c : Fin 6 => u ∈ S c.castSucc).card :=
              card_le_card hsub
          _ ≤ _ := card_biUnion_le
      refine h6.trans (sum_le_sum fun u hu => ?_)
      have hcu := colors_of_v_card c3 hc3 S hS u
      have h6in : (6 : Fin 7) ∈ univ.filter fun c : Fin 7 => u ∈ S c := mem_filter.mpr ⟨mem_univ _, hu⟩
      have hinj : (univ.filter fun c : Fin 6 => u ∈ S c.castSucc).card ≤
          ((univ.filter fun c : Fin 7 => u ∈ S c).erase 6).card := by
        refine card_le_card_of_injOn Fin.castSucc
          (fun c hc => mem_coe.mpr (mem_erase.mpr ⟨Fin.castSucc_ne_last c,
            mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_coe.mp hc)).2⟩⟩))
          (fun _ _ _ _ h => Fin.castSucc_injective 6 h)
      rw [card_erase_of_mem h6in, hcu] at hinj
      exact hinj
    have hsum_le : ∑ u ∈ S 6, ((L3.filter fun b => u ∈ b).card - 1) ≤
        1 * (S 6 ∩ P).card + 3 * (S 6 \ P).card := by
      have hdisj : Disjoint (S 6 ∩ P) (S 6 \ P) := disjoint_left.mpr fun x h1 h2 =>
        (mem_sdiff.mp h2).2 (mem_inter.mp h1).2
      have hu : S 6 = (S 6 ∩ P) ∪ (S 6 \ P) := by ext x; simp; tauto
      conv_lhs => rw [hu]
      rw [sum_union hdisj]
      have h1 : ∑ u ∈ S 6 ∩ P, ((L3.filter fun b => u ∈ b).card - 1) ≤ 1 * (S 6 ∩ P).card := by
        calc _ ≤ ∑ _u ∈ S 6 ∩ P, 1 := sum_le_sum fun u hu => by
                have := (mem_filter.mp (mem_inter.mp hu).2).2; omega
          _ = 1 * (S 6 ∩ P).card := by rw [sum_const, smul_eq_mul, mul_comm]
      have h2 : ∑ u ∈ S 6 \ P, ((L3.filter fun b => u ∈ b).card - 1) ≤ 3 * (S 6 \ P).card := by
        calc _ ≤ ∑ _u ∈ S 6 \ P, 3 := sum_le_sum fun u _ => by
                have : (L3.filter fun b => u ∈ b).card ≤ 4 := hd4 u; omega
          _ = 3 * (S 6 \ P).card := by rw [sum_const, smul_eq_mul, mul_comm]
      omega
    have hsp := card_inter_add_card_sdiff (S 6) P
    omega
  · intro v hv c hvnot
    obtain ⟨w, hw⟩ := hall c
    have hw6 : w ∈ S 6 := (mem_inter.mp hw).1
    have hwc : w ∈ S c.castSucc := (mem_inter.mp hw).2
    have hwne : w ≠ v := fun h => hvnot (h ▸ hwc)
    have hv6 : v ∈ S 6 := (mem_inter.mp hv).1
    rw [hS6eq] at hw6 hv6
    exact card_pos.mpr ⟨w, mem_inter.mpr ⟨mem_biUnion.mpr ⟨B6.1, mem_filter.mpr ⟨B6.2, hv6⟩,
      mem_erase.mpr ⟨hwne, hw6⟩⟩, hwc⟩⟩

private lemma testBit_add_two_mul (b : Bool) (m k : ℕ) :
    ((if b then 1 else 0) + 2 * m).testBit k =
      match k with | 0 => b | k' + 1 => m.testBit k' := by
  cases k with
  | zero => cases b <;> simp [Nat.testBit_zero]
  | succ k' =>
    rw [Nat.testBit_succ]
    cases b <;> simp [show (1 + 2 * m) / 2 = m by omega]

set_option maxHeartbeats 800000 in
/-- Direct closer for the single `H1` exception: 4 `d3 = 1` vertices all in the same big color `c0`. -/
private lemma close_4d1_same_color (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (hL13 : (L.filter fun b => 3 ≤ b.card).card = 13)
    (hd4 : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 4)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (S : Fin 7 → Finset (Fin 13))
    (hS : ∀ c v, v ∈ S c ↔ ∃ A : ↑(L.filter fun b => 3 ≤ b.card), c3 A = c ∧ v ∈ A.1)
    (hScard : ∀ c : Fin 7, (S c).card = if c.1 < 6 then 6 else 3)
    (c0 : Fin 6)
    (h4d1 : (univ.filter fun v : Fin 13 =>
      ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 1 ∧ v ∈ S c0.castSucc).card = 4) :
    False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let d3 : Fin 13 → ℕ := fun v => (L3.filter fun b => v ∈ b).card
  let P := univ.filter fun v : Fin 13 => d3 v ≤ 2
  let Q4 := univ.filter fun v : Fin 13 => d3 v = 1 ∧ v ∈ S c0.castSucc
  have hQ4sub : Q4 ⊆ P := fun v hv => mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hv).2.1; omega⟩
  have hdef13 := sum_def_eq_13 L hb3 hL13 hd4
  have hQ4sum : ∑ v ∈ Q4, (4 - d3 v) = 12 := by
    calc _ = ∑ _v ∈ Q4, 3 := sum_congr rfl fun v hv => by have := (mem_filter.mp hv).2.1; omega
      _ = 12 := by rw [sum_const, smul_eq_mul, h4d1]
  have hcomp_sum : ∑ v ∈ univ \ Q4, (4 - d3 v) = 1 := by
    have hsp : ∑ v ∈ Q4, (4 - d3 v) + ∑ v ∈ univ \ Q4, (4 - d3 v) = ∑ v : Fin 13, (4 - d3 v) := by
      rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset (subset_univ Q4)]
    have h13 : ∑ v : Fin 13, (4 - d3 v) = 13 := hdef13
    omega
  have hPQ4 : P = Q4 := by
    symm
    apply eq_of_subset_of_card_le hQ4sub
    have hrem : 2 * (P \ Q4).card ≤ ∑ v ∈ univ \ Q4, (4 - d3 v) := by
      calc 2 * (P \ Q4).card = ∑ _v ∈ P \ Q4, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ P \ Q4, (4 - d3 v) := sum_le_sum fun v hv => by
              have := (mem_filter.mp (mem_sdiff.mp hv).1).2; omega
        _ ≤ ∑ v ∈ univ \ Q4, (4 - d3 v) := sum_le_sum_of_subset (sdiff_subset_sdiff (subset_univ P) (Subset.refl _))
    have hsp := card_sdiff_add_card_eq_card hQ4sub
    omega
  -- S c0.castSucc \ Q4 has 2 vertices, and sum of (4 - d3) outside Q4 is 1, so some q ∈ S c0 \ Q4 has d3 q = 4!
  have hQ4S : Q4 ⊆ S c0.castSucc := fun v hv => (mem_filter.mp hv).2.2
  have hSc0 : (S c0.castSucc).card = 6 := by rw [hScard c0.castSucc]; exact if_pos c0.2
  have hrem2 : (S c0.castSucc \ Q4).card = 2 := by
    have hq4c : Q4.card = 4 := h4d1
    have := card_sdiff_add_card_eq_card hQ4S; omega
  have hex_q4 : ∃ q ∈ S c0.castSucc \ Q4, d3 q = 4 := by
    by_contra hno
    push Not at hno
    have hge2 : 2 ≤ ∑ v ∈ S c0.castSucc \ Q4, (4 - d3 v) := by
      calc 2 = ∑ _v ∈ S c0.castSucc \ Q4, 1 := by rw [sum_const, smul_eq_mul, hrem2]
        _ ≤ _ := sum_le_sum fun v hv => by
              have h4 : d3 v ≤ 4 := hd4 v; have := hno v hv; omega
    have hle1 : ∑ v ∈ S c0.castSucc \ Q4, (4 - d3 v) ≤ 1 := by
      calc _ ≤ ∑ v ∈ univ \ Q4, (4 - d3 v) :=
            sum_le_sum_of_subset (sdiff_subset_sdiff (subset_univ _) (Subset.refl _))
        _ = 1 := hcomp_sum
    omega
  obtain ⟨q, hqS, hd3q4⟩ := hex_q4
  obtain ⟨Aq, hAqc, hqAq⟩ := (hS c0.castSucc q).mp (mem_sdiff.mp hqS).1
  -- Aq has size 3, and S c0.castSucc has 2 triples (Aq and the other triple); since |Q4| = 4 > 3, Aq meets Q4!
  have hex_v4 : ∃ v4 ∈ Aq.1, v4 ∈ Q4 := by
    by_contra hno
    push Not at hno
    have hdisj : Disjoint Q4 Aq.1 := disjoint_left.mpr fun x hxQ hxA => hno x hxA hxQ
    have hsub : Q4 ∪ Aq.1 ⊆ S c0.castSucc := union_subset hQ4S (fun x hx => (hS c0.castSucc x).mpr ⟨Aq, hAqc, hx⟩)
    have hle := card_le_card hsub
    rw [card_union_of_disjoint hdisj, h4d1, card3_of_L3 L hb3 Aq.1 Aq.2, hSc0] at hle; omega
  obtain ⟨v4, hv4Aq, hv4Q⟩ := hex_v4
  have hqne4 : q ≠ v4 := fun h => (mem_sdiff.mp hqS).2 (h ▸ hv4Q)
  -- Since d3 q = 4, q is in 4 colors of Fin 7, so at least 2 distinct big colors ca ≠ cb in Fin 6 \ {c0}!
  have hcq : (univ.filter fun c : Fin 7 => q ∈ S c).card = 4 := by
    rw [colors_of_v_card c3 hc3 S hS q]; exact hd3q4
  have hrem_ge2 : 2 ≤ ((univ.filter fun c : Fin 7 => q ∈ S c) \ {c0.castSucc, 6}).card := by
    have h1 := card_sdiff_add_card_inter (univ.filter fun c : Fin 7 => q ∈ S c) {c0.castSucc, 6}
    have h2 : ((univ.filter fun c : Fin 7 => q ∈ S c) ∩ {c0.castSucc, 6}).card ≤ 2 :=
      (card_le_card inter_subset_right).trans card_le_two
    omega
  obtain ⟨c7a, hc7a, c7b, hc7b, hcab7⟩ := one_lt_card.mp (by omega : 1 < ((univ.filter fun c : Fin 7 => q ∈ S c) \ {c0.castSucc, 6}).card)
  have hparse : ∀ c7 ∈ (univ.filter fun c : Fin 7 => q ∈ S c) \ {c0.castSucc, 6},
      ∃ c6 : Fin 6, c6.castSucc = c7 ∧ c6 ≠ c0 ∧ q ∈ S c6.castSucc := by
    intro c7 hc7
    have hq7 : q ∈ S c7 := (mem_filter.mp (mem_sdiff.mp hc7).1).2
    have hne := (mem_sdiff.mp hc7).2
    simp only [mem_insert, mem_singleton, not_or] at hne
    have hlt : c7.1 < 6 := by have := c7.2; have hne6 : c7.1 ≠ 6 := fun h => hne.2 (Fin.ext h); omega
    refine ⟨⟨c7.1, hlt⟩, Fin.ext rfl, fun h => hne.1 (by rw [← h]; rfl), hq7⟩
  obtain ⟨ca, hca_eq, hca_ne0, hqca⟩ := hparse c7a hc7a
  obtain ⟨cb, hcb_eq, hcb_ne0, hqcb⟩ := hparse c7b hc7b
  have hcab : ca ≠ cb := fun h => hcab7 (hca_eq.symm.trans ((congrArg Fin.castSucc h).trans hcb_eq))
  have hhit_a : 1 ≤ (((L3.filter fun b => v4 ∈ b).biUnion fun b => b.erase v4) ∩ S ca.castSucc).card :=
    card_pos.mpr ⟨q, mem_inter.mpr ⟨mem_biUnion.mpr ⟨Aq.1, mem_filter.mpr ⟨Aq.2, hv4Aq⟩, mem_erase.mpr ⟨hqne4, hqAq⟩⟩, hqca⟩⟩
  have hhit_b : 1 ≤ (((L3.filter fun b => v4 ∈ b).biUnion fun b => b.erase v4) ∩ S cb.castSucc).card :=
    card_pos.mpr ⟨q, mem_inter.mpr ⟨mem_biUnion.mpr ⟨Aq.1, mem_filter.mpr ⟨Aq.2, hv4Aq⟩, mem_erase.mpr ⟨hqne4, hqAq⟩⟩, hqcb⟩⟩
  have hQ3 : (Q4.erase v4).card = 3 := by rw [card_erase_of_mem hv4Q, h4d1]
  obtain ⟨v1, v2, v3, hv12, hv13, hv23, hQ3eq⟩ := card_eq_three.mp hQ3
  have hmem3 : ∀ x ∈ ({v1, v2, v3} : Finset (Fin 13)), x ∈ Q4 ∧ x ≠ v4 := fun x hx => by
    rw [← hQ3eq] at hx; exact ⟨(mem_erase.mp hx).2, (mem_erase.mp hx).1⟩
  have hv1Q := (hmem3 v1 (by simp)).1; have hv14 := (hmem3 v1 (by simp)).2
  have hv2Q := (hmem3 v2 (by simp)).1; have hv24 := (hmem3 v2 (by simp)).2
  have hv3Q := (hmem3 v3 (by simp)).1; have hv34 := (hmem3 v3 (by simp)).2
  have hQ4eq : Q4 = {v1, v2, v3, v4} := by
    rw [← insert_erase hv4Q, hQ3eq]; ext x; simp [or_comm, or_left_comm, or_assoc]
  have hnotSc : ∀ v ∈ Q4, ∀ c : Fin 7, c ≠ c0.castSucc → v ∉ S c := by
    intro v hvQ c hcne hvSc
    have h1 : (univ.filter fun c' : Fin 7 => v ∈ S c').card = 1 := by
      rw [colors_of_v_card c3 hc3 S hS v]; exact (mem_filter.mp hvQ).2.1
    have hsub : ({c0.castSucc, c} : Finset (Fin 7)) ⊆ univ.filter fun c' : Fin 7 => v ∈ S c' :=
      insert_subset (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hvQ).2.2⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hvSc⟩))
    have hle := card_le_card hsub
    rw [card_pair hcne.symm, h1] at hle; omega
  let R3 := (univ : Finset (Fin 6)) \ {c0, ca, cb}
  have hR3 : R3.card = 3 := by
    have h3 : ({c0, ca, cb} : Finset (Fin 6)).card = 3 := by
      rw [card_insert_of_notMem (by simp [hca_ne0.symm, hcb_ne0.symm]), card_pair hcab]
    have h1 := card_sdiff_add_card_eq_card (subset_univ ({c0, ca, cb} : Finset (Fin 6)))
    rw [h3, card_univ, Fintype.card_fin] at h1
    change R3.card + 3 = 6 at h1; omega
  obtain ⟨eR, heR_inj, heR_mem⟩ : ∃ f : Fin 3 → Fin 6, Function.Injective f ∧ ∀ i, f i ∈ R3 := by
    have hbij := R3.equivFinOfCardEq hR3
    exact ⟨fun i => (hbij.symm i).1, fun a b h => hbij.symm.injective (Subtype.ext h),
      fun i => (hbij.symm i).2⟩
  have hR_ne : ∀ i : Fin 3, eR i ≠ c0 ∧ eR i ≠ ca ∧ eR i ≠ cb := fun i => by
    have h := (mem_sdiff.mp (heR_mem i)).2
    simp only [mem_insert, mem_singleton, not_or] at h; exact h
  let cols : Fin 7 → Fin 7 := fun t =>
    match t.1 with
    | 0 => c0.castSucc
    | 1 => (eR 0).castSucc
    | 2 => (eR 1).castSucc
    | 3 => (eR 2).castSucc
    | 4 => ca.castSucc
    | 5 => cb.castSucc
    | _ => 6
  have hcols_inj : Function.Injective cols := by
    have hL : ([c0.castSucc, (eR 0).castSucc, (eR 1).castSucc, (eR 2).castSucc, ca.castSucc, cb.castSucc, (6 : Fin 7)]).Nodup := by
      have h01 : eR 0 ≠ eR 1 := fun h => by have := heR_inj h; simp at this
      have h02 : eR 0 ≠ eR 2 := fun h => by have := heR_inj h; simp at this
      have h12 : eR 1 ≠ eR 2 := fun h => by have := heR_inj h; simp at this
      have hc_inj : ∀ x y : Fin 6, (x.castSucc : Fin 7) = y.castSucc ↔ x = y := fun x y =>
        ⟨fun h => Fin.castSucc_injective 6 h, congrArg Fin.castSucc⟩
      have hne6 : ∀ x : Fin 6, (x.castSucc : Fin 7) ≠ 6 := Fin.castSucc_ne_last
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
        and_true, hc_inj, hne6, not_false_eq_true]
      exact ⟨⟨(hR_ne 0).1.symm, (hR_ne 1).1.symm, (hR_ne 2).1.symm, hca_ne0.symm, hcb_ne0.symm⟩,
        ⟨h01, h02, (hR_ne 0).2.1, (hR_ne 0).2.2⟩,
        ⟨h12, (hR_ne 1).2.1, (hR_ne 1).2.2⟩,
        ⟨(hR_ne 2).2.1, (hR_ne 2).2.2⟩, hcab⟩
    intro a b hab
    have hget : ∀ t : Fin 7,
        ([c0.castSucc, (eR 0).castSucc, (eR 1).castSucc, (eR 2).castSucc, ca.castSucc, cb.castSucc, (6 : Fin 7)]).get ⟨t.1, by simp⟩ = cols t := by
      intro t; fin_cases t <;> rfl
    have hinj := List.nodup_iff_injective_get.mp hL
    have heq := hinj (a₁ := ⟨a.1, by simp⟩) (a₂ := ⟨b.1, by simp⟩) (by rw [hget a, hget b]; exact hab)
    exact Fin.ext (Fin.mk.inj heq)
  -- Schedule: v1=s:{1,2,3,6}, v2:{1,2,3,4,6}, v3:{1,2,4,5,6}, v4:{1,3,4,5,6}
  let A : Fin 7 → Finset (Fin 13) := fun t =>
    match t.1 with
    | 0 => ∅
    | 1 => {v1, v2, v3, v4}
    | 2 => {v1, v2, v3}
    | 3 => {v1, v2, v4}
    | 4 => {v2, v3, v4}
    | 5 => {v3, v4}
    | _ => {v1, v2, v3, v4}
  let score : Fin 7 → Fin 13 → ℕ := fun t v =>
    match t.1 with
    | 0 => 0
    | 1 => 4
    | 2 => 3
    | 3 => if v = v4 then 3 else 2
    | 4 => if v = v4 then 3 else if v = v3 then 2 else 1
    | 5 => if v = v4 then 2 else 1
    | _ => if v = v1 then 4 else 3
  have hcnt_v : ∀ v : Fin 13,
      (univ.filter fun t : Fin 7 => v ∈ A t).card =
        if v = v1 then 4 else if v = v2 ∨ v = v3 ∨ v = v4 then 5 else 0 := by
    intro v
    rw [card_filter, Fin.sum_univ_seven]
    simp only [A, Fin.val_zero, Fin.val_one, Fin.val_two, notMem_empty, mem_insert, mem_singleton]
    by_cases h1 : v = v1
    · subst h1; simp [hv12, hv13, hv14]
    · by_cases h2 : v = v2
      · subst h2; simp [h1, hv23, hv24]
      · by_cases h3 : v = v3
        · subst h3; simp [h1, h2, hv34]
        · by_cases h4 : v = v4
          · subst h4; simp [h1, h2, h3]
          · simp [h1, h2, h3, h4]
  refine close_of_k7_exact_sched L hsize hlin hcov hb3 hMcore c3 hc3 S
    (fun A v hv => (hS (c3 A) v).mpr ⟨A, rfl, hv⟩) cols hcols_inj v1 A ?_ score ?_ ?_
  · intro v
    rw [hcnt_v v]
    by_cases hvP : v ∈ P
    · have hvQ : v ∈ Q4 := hPQ4 ▸ hvP
      have hd1 : d3 v = 1 := (mem_filter.mp hvQ).2.1
      rw [hQ4eq] at hvQ
      change (if v = v1 then 4 else if v = v2 ∨ v = v3 ∨ v = v4 then 5 else 0) =
        if d3 v ≤ 2 then 7 - 2 * d3 v - (if v = v1 then 1 else 0) else 0
      simp only [mem_insert, mem_singleton] at hvQ
      rcases hvQ with rfl | rfl | rfl | rfl <;>
        simp [hd1, hv12, hv13, hv14, hv12.symm, hv13.symm, hv14.symm]
    · have hd3_ge : 3 ≤ d3 v := by
        have := mt (fun h => mem_filter.mpr ⟨mem_univ v, h⟩) hvP; omega
      have hne1 : v ≠ v1 := fun h => hvP (hPQ4 ▸ h ▸ hv1Q)
      have hne2 : v ≠ v2 := fun h => hvP (hPQ4 ▸ h ▸ hv2Q)
      have hne3 : v ≠ v3 := fun h => hvP (hPQ4 ▸ h ▸ hv3Q)
      have hne4 : v ≠ v4 := fun h => hvP (hPQ4 ▸ h ▸ hv4Q)
      change (if v = v1 then 4 else if v = v2 ∨ v = v3 ∨ v = v4 then 5 else 0) =
        if d3 v ≤ 2 then 7 - 2 * d3 v - (if v = v1 then 1 else 0) else 0
      simp [hne1, hne2, hne3, hne4, show ¬ d3 v ≤ 2 by omega]
  · intro t v hvt
    have hcols_ne0 : ∀ t : Fin 7, t.1 ≠ 0 → cols t ≠ c0.castSucc := fun t ht0 hEq =>
      ht0 (congrArg Fin.val (hcols_inj (a₁ := t) (a₂ := 0) hEq))
    have hSc : ∀ t : Fin 7, t.1 ≠ 0 → (S (cols t)).card = if t.1 < 6 then 6 else 3 := by
      intro t ht0
      have hbig : ∀ x : Fin 6, (S x.castSucc).card = 6 := fun x => by rw [hScard]; exact if_pos x.2
      rcases t with ⟨t, ht7⟩
      interval_cases t
      · exact absurd rfl ht0
      · simpa [cols] using hbig (eR 0)
      · simpa [cols] using hbig (eR 1)
      · simpa [cols] using hbig (eR 2)
      · simpa [cols] using hbig ca
      · simpa [cols] using hbig cb
      · simp [cols, hScard]
    have hpast : ∀ t : Fin 7,
        (univ.filter fun t' : Fin 7 => t'.1 < t.1 ∧ v ∈ A t').card =
          ∑ t' : Fin 7, if t'.1 < t.1 ∧ v ∈ A t' then 1 else 0 := fun t => card_filter _ _
    dsimp only [L3] at hhit_a hhit_b
    rcases t with ⟨t, ht7⟩
    interval_cases t
    · simp [A] at hvt
    · have hvQ : v ∈ Q4 := by
        simp only [A, mem_insert, mem_singleton] at hvt
        rcases hvt with rfl | rfl | rfl | rfl <;> assumption
      have hd1 : ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 1 := (mem_filter.mp hvQ).2.1
      have hlb := avail_lb_general L hsize hlin hcov hb3 (S (cols 1)) v
        (hnotSc v hvQ _ (hcols_ne0 1 (by decide)))
      rw [hSc 1 (by decide), if_pos (by decide), hd1] at hlb
      rw [hpast ⟨1, by decide⟩, Fin.sum_univ_seven]
      simp only [A, score, Fin.val_zero, Fin.val_one, Fin.val_two, notMem_empty, and_false, ↓reduceIte] at hvt ⊢
      change 4 + _ ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S (cols 1))).card; simp; omega
    · have hvQ : v ∈ Q4 := by
        simp only [A, mem_insert, mem_singleton] at hvt
        rcases hvt with rfl | rfl | rfl <;> assumption
      have hd1 : ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 1 := (mem_filter.mp hvQ).2.1
      have hlb := avail_lb_general L hsize hlin hcov hb3 (S (cols 2)) v
        (hnotSc v hvQ _ (hcols_ne0 2 (by decide)))
      rw [hSc 2 (by decide), if_pos (by decide), hd1] at hlb
      rw [hpast ⟨2, by decide⟩, Fin.sum_univ_seven]
      simp only [A, score, mem_insert, mem_singleton, notMem_empty] at hvt ⊢
      change _ ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S (cols 2))).card
      rcases hvt with h | h | h <;> rw [h] at hlb ⊢ <;> simp [hv12, hv13, hv14, hv23, hv24, hv34] <;> omega
    · have hvQ : v ∈ Q4 := by
        simp only [A, mem_insert, mem_singleton] at hvt
        rcases hvt with rfl | rfl | rfl <;> assumption
      have hd1 : ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 1 := (mem_filter.mp hvQ).2.1
      have hlb := avail_lb_general L hsize hlin hcov hb3 (S (cols 3)) v
        (hnotSc v hvQ _ (hcols_ne0 3 (by decide)))
      rw [hSc 3 (by decide), if_pos (by decide), hd1] at hlb
      rw [hpast ⟨3, by decide⟩, Fin.sum_univ_seven]
      simp only [A, score, mem_insert, mem_singleton, notMem_empty] at hvt ⊢
      change _ ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S (cols 3))).card
      rcases hvt with h | h | h <;> rw [h] at hlb ⊢ <;>
        simp [hv12, hv13, hv14, hv23, hv24, hv34, hv14.symm, hv24.symm, hv34.symm] <;> omega
    · have hvQ : v ∈ Q4 := by
        simp only [A, mem_insert, mem_singleton] at hvt
        rcases hvt with rfl | rfl | rfl <;> assumption
      have hd1 : ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 1 := (mem_filter.mp hvQ).2.1
      have hlb := avail_lb_hit L hsize hlin hcov hb3 (S (cols 4)) v
        (hnotSc v hvQ _ (hcols_ne0 4 (by decide)))
      dsimp only at hlb
      rw [hSc 4 (by decide), if_pos (by decide), hd1] at hlb
      rw [hpast ⟨4, by decide⟩, Fin.sum_univ_seven]
      simp only [A, score, mem_insert, mem_singleton, notMem_empty] at hvt ⊢
      change _ ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S (cols 4))).card
      rcases hvt with h | h | h
      · rw [h] at hlb ⊢; simp [hv12, hv13, hv14, hv23, hv24, hv34, hv12.symm]; omega
      · rw [h] at hlb ⊢; simp [hv12, hv13, hv14, hv23, hv24, hv34, hv13.symm, hv23.symm]; omega
      · rw [h] at hlb ⊢
        have h4eq : cols 4 = ca.castSucc := rfl
        rw [h4eq] at hlb ⊢
        simp [hv12, hv13, hv14, hv23, hv24, hv34, hv14.symm, hv24.symm, hv34.symm]; omega
    · have hvQ : v ∈ Q4 := by
        simp only [A, mem_insert, mem_singleton] at hvt
        rcases hvt with rfl | rfl <;> assumption
      have hd1 : ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 1 := (mem_filter.mp hvQ).2.1
      have hlb := avail_lb_hit L hsize hlin hcov hb3 (S (cols 5)) v
        (hnotSc v hvQ _ (hcols_ne0 5 (by decide)))
      dsimp only at hlb
      rw [hSc 5 (by decide), if_pos (by decide), hd1] at hlb
      rw [hpast ⟨5, by decide⟩, Fin.sum_univ_seven]
      simp only [A, score, mem_insert, mem_singleton, notMem_empty] at hvt ⊢
      change _ ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S (cols 5))).card
      rcases hvt with h | h
      · rw [h] at hlb ⊢; simp [hv12, hv13, hv14, hv23, hv24, hv34, hv13.symm, hv23.symm]; omega
      · rw [h] at hlb ⊢
        have h5eq : cols 5 = cb.castSucc := rfl
        rw [h5eq] at hlb ⊢
        simp [hv12, hv13, hv14, hv23, hv24, hv34, hv14.symm, hv24.symm, hv34.symm]; omega
    · have hvQ : v ∈ Q4 := by
        simp only [A, mem_insert, mem_singleton] at hvt
        rcases hvt with rfl | rfl | rfl | rfl <;> assumption
      have hd1 : ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 1 := (mem_filter.mp hvQ).2.1
      have hlb := avail_lb_general L hsize hlin hcov hb3 (S (cols 6)) v
        (hnotSc v hvQ _ (hcols_ne0 6 (by decide)))
      rw [hSc 6 (by decide), if_neg (by decide), hd1] at hlb
      rw [hpast ⟨6, by decide⟩, Fin.sum_univ_seven]
      simp only [A, score, mem_insert, mem_singleton, notMem_empty] at hvt ⊢
      change _ ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S (cols 6))).card
      rcases hvt with h | h | h | h <;> rw [h] at hlb ⊢ <;>
        simp [hv12, hv13, hv14, hv23, hv24, hv34, hv12.symm, hv13.symm, hv14.symm, hv23.symm, hv24.symm, hv34.symm] <;> omega
  · intro t b
    have hcard3 : ∀ x y z : Fin 13, ({x, y, z} : Finset (Fin 13)).card ≤ 3 := fun x y z =>
      (card_insert_le x {y, z}).trans (by have := card_le_two (a := y) (b := z); omega)
    have hcard4 : ∀ w x y z : Fin 13, ({w, x, y, z} : Finset (Fin 13)).card ≤ 4 := fun w x y z =>
      (card_insert_le w {x, y, z}).trans (by have := hcard3 x y z; omega)
    rcases t with ⟨t, ht7⟩
    interval_cases t <;> simp only [A, score]
    · simp
    · calc ((({v1, v2, v3, v4} : Finset (Fin 13)).filter fun _ => 4 ≤ b)).card
          ≤ if 4 ≤ b then 4 else 0 := by
            split_ifs with h
            · exact (card_le_card (filter_subset _ _)).trans (hcard4 _ _ _ _)
            · simp [h]
        _ ≤ b := by split_ifs <;> omega
    · calc ((({v1, v2, v3} : Finset (Fin 13)).filter fun _ => 3 ≤ b)).card
          ≤ if 3 ≤ b then 3 else 0 := by
            split_ifs with h
            · exact (card_le_card (filter_subset _ _)).trans (hcard3 _ _ _)
            · simp [h]
        _ ≤ b := by split_ifs <;> omega
    · by_cases hb : b < 3
      · have hsub : (({v1, v2, v4} : Finset (Fin 13)).filter fun v => (if v = v4 then 3 else 2) ≤ b) ⊆
            if 2 ≤ b then {v1, v2} else ∅ := by
          intro x hx; have h1 := (mem_filter.mp hx).1; have h2 := (mem_filter.mp hx).2
          simp only [mem_insert, mem_singleton] at h1
          rcases h1 with rfl | rfl | rfl
          · simp [hv14] at h2; rw [if_pos h2]; simp
          · simp [hv24] at h2; rw [if_pos h2]; simp
          · simp at h2; omega
        exact (card_le_card hsub).trans (by split_ifs <;> [exact card_le_two.trans (by omega); simp])
      · exact (card_le_card (filter_subset _ _)).trans ((hcard3 _ _ _).trans (by omega))
    · by_cases hb : b = 0
      · subst hb; rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
        intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> simp [hv24, hv23, hv34]
      · by_cases hb1 : b = 1
        · subst hb1
          have hsub : (({v2, v3, v4} : Finset (Fin 13)).filter fun v =>
              (if v = v4 then 3 else if v = v3 then 2 else 1) ≤ 1) ⊆ {v2} := by
            intro x hx; have h1 := (mem_filter.mp hx).1; have h2 := (mem_filter.mp hx).2
            simp only [mem_insert, mem_singleton] at h1
            rcases h1 with rfl | rfl | rfl
            · simp
            · simp [hv34] at h2
            · simp at h2
          exact (card_le_card hsub).trans (by simp)
        · by_cases hb2 : b = 2
          · subst hb2
            have hsub : (({v2, v3, v4} : Finset (Fin 13)).filter fun v =>
                (if v = v4 then 3 else if v = v3 then 2 else 1) ≤ 2) ⊆ {v2, v3} := by
              intro x hx; have h1 := (mem_filter.mp hx).1; have h2 := (mem_filter.mp hx).2
              simp only [mem_insert, mem_singleton] at h1
              rcases h1 with rfl | rfl | rfl <;> [simp; simp; simp at h2]
            exact (card_le_card hsub).trans card_le_two
          · exact (card_le_card (filter_subset _ _)).trans ((hcard3 _ _ _).trans (by omega))
    · by_cases hb : b = 0
      · subst hb; rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
        intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> simp [hv34]
      · by_cases hb1 : b = 1
        · subst hb1
          have hsub : (({v3, v4} : Finset (Fin 13)).filter fun v => (if v = v4 then 2 else 1) ≤ 1) ⊆ {v3} := by
            intro x hx; have h1 := (mem_filter.mp hx).1; have h2 := (mem_filter.mp hx).2
            simp only [mem_insert, mem_singleton] at h1
            rcases h1 with rfl | rfl <;> [simp; simp at h2]
          exact (card_le_card hsub).trans (by simp)
        · exact (card_le_card (filter_subset _ _)).trans (card_le_two.trans (by omega))
    · by_cases hb : b < 4
      · have hsub : (({v1, v2, v3, v4} : Finset (Fin 13)).filter fun v => (if v = v1 then 4 else 3) ≤ b) ⊆
            if 3 ≤ b then {v2, v3, v4} else ∅ := by
          intro x hx; have h1 := (mem_filter.mp hx).1; have h2 := (mem_filter.mp hx).2
          simp only [mem_insert, mem_singleton] at h1
          rcases h1 with rfl | rfl | rfl | rfl
          · simp at h2; omega
          · simp [hv12.symm] at h2; rw [if_pos h2]; simp
          · simp [hv13.symm] at h2; rw [if_pos h2]; simp
          · simp [hv14.symm] at h2; rw [if_pos h2]; simp
        exact (card_le_card hsub).trans (by
          split_ifs with h3
          · exact (hcard3 _ _ _).trans h3
          · simp)
      · exact (card_le_card (filter_subset _ _)).trans ((hcard4 _ _ _ _).trans (by omega))

set_option maxHeartbeats 800000 in
/-- Direct closer for the single `H2` exception: `2 × 2` grid in `k = 6 [9,6,6,6,6,6]` merge. -/
private lemma close_2x2_merge (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (c6 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 6)
    (hc6 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c6 A ≠ c6 B)
    (S6 : Fin 6 → Finset (Fin 13))
    (hS6 : ∀ c v, v ∈ S6 c ↔ ∃ A : ↑(L.filter fun b => 3 ≤ b.card), c6 A = c ∧ v ∈ A.1)
    (hS6card : ∀ c : Fin 6, (S6 c).card = if c.1 = 0 then 9 else 6)
    (hP5 : (univ.filter fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2).card = 5)
    (c4 c5 : Fin 6) (hc4_pos : c4 ≠ 0) (hc5_pos : c5 ≠ 0) (hc45 : c4 ≠ c5)
    (hQ4 : (univ.filter fun v : Fin 13 =>
      ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 2 ∧ v ∈ S6 c4 ∧ v ∈ S6 c5).card = 4)
    (hv5_ex : ∃ v5 : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v5 ∈ b).card = 2 ∧
      v5 ∈ S6 0 ∧ v5 ∈ S6 c5) :
    False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let d3 : Fin 13 → ℕ := fun v => (L3.filter fun b => v ∈ b).card
  let P := univ.filter fun v : Fin 13 => d3 v ≤ 2
  let Q4 := univ.filter fun v : Fin 13 => d3 v = 2 ∧ v ∈ S6 c4 ∧ v ∈ S6 c5
  obtain ⟨v5, hd3v5, hv5_0, hv5_c5⟩ := hv5_ex
  have hQ4subP : Q4 ⊆ P := fun v hv => mem_filter.mpr ⟨mem_univ _, by have := (mem_filter.mp hv).2.1; omega⟩
  have hv5P : v5 ∈ P := mem_filter.mpr ⟨mem_univ _, by change d3 v5 ≤ 2; have : d3 v5 = 2 := hd3v5; omega⟩
  -- v5 has d3 = 2 and is in S6 0 and S6 c5, so v5 ∉ S6 c4, hence v5 ∉ Q4
  have hv5not_c : ∀ c : Fin 6, c ≠ 0 → c ≠ c5 → v5 ∉ S6 c := by
    intro c hc0 hcc5 hv5c
    have h2 : (univ.filter fun c' : Fin 6 => v5 ∈ S6 c').card = 2 := by
      rw [colors_of_v_card c6 hc6 S6 hS6 v5]; exact hd3v5
    have hsub : ({0, c5, c} : Finset (Fin 6)) ⊆ univ.filter fun c' : Fin 6 => v5 ∈ S6 c' :=
      insert_subset (mem_filter.mpr ⟨mem_univ _, hv5_0⟩)
        (insert_subset (mem_filter.mpr ⟨mem_univ _, hv5_c5⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hv5c⟩)))
    have hle := card_le_card hsub
    rw [card_insert_of_notMem (by simp [hc5_pos.symm, hc0.symm]), card_pair hcc5.symm, h2] at hle; omega
  have hv5notQ4 : v5 ∉ Q4 := fun h => hv5not_c c4 hc4_pos hc45 (mem_filter.mp h).2.2.1
  have hPeq : P = insert v5 Q4 := by
    symm
    apply eq_of_subset_of_card_le (insert_subset hv5P hQ4subP)
    rw [card_insert_of_notMem hv5notQ4]
    have hq4c : Q4.card = 4 := hQ4
    have hp5c : P.card = 5 := hP5
    omega
  -- S6 c4 ∩ S6 c5 = Q4 since |S6 c4 ∩ S6 c5| ≤ 4 and Q4 ⊆ S6 c4 ∩ S6 c5 has card 4
  have hSc4 : (S6 c4).card = 6 := by rw [hS6card c4, if_neg (by intro h; exact hc4_pos (Fin.ext h))]
  have hSc5 : (S6 c5).card = 6 := by rw [hS6card c5, if_neg (by intro h; exact hc5_pos (Fin.ext h))]
  have hQ4inter : Q4 ⊆ S6 c4 ∩ S6 c5 := fun v hv => mem_inter.mpr (mem_filter.mp hv).2.2
  have hinter_eq : S6 c4 ∩ S6 c5 = Q4 :=
    (eq_of_subset_of_card_le hQ4inter
      ((inter_big_card_le_4 hlin hb3 c6 hc6 S6 hS6 hc45 hSc4 hSc5).trans (le_of_eq hQ4.symm))).symm
  -- S6 c4 has 2 triples; each meets S6 c5 in ≤ 2 points, and total is 4, so each meets Q4 in 2 points!
  let F4 := univ.filter fun A : ↑L3 => c6 A = c4
  have hF4card : F4.card = 2 := by
    have h := color_class_blocks_card (card3_of_L3 L hb3) c6 hc6 S6 hS6 c4
    change (S6 c4).card = 3 * F4.card at h; omega
  have hrem4 : (S6 c4 \ Q4).card = 2 := by
    have hq4c : Q4.card = 4 := hQ4
    have := card_sdiff_add_card_eq_card (hQ4inter.trans inter_subset_left); omega
  obtain ⟨x1, hx1⟩ := card_pos.mp (by omega : 0 < (S6 c4 \ Q4).card)
  have hx1_c4 : x1 ∈ S6 c4 := (mem_sdiff.mp hx1).1
  have hx1_notQ4 : x1 ∉ Q4 := (mem_sdiff.mp hx1).2
  have hx1_notc5 : x1 ∉ S6 c5 := fun h => hx1_notQ4 (hinter_eq ▸ mem_inter.mpr ⟨hx1_c4, h⟩)
  have hx1_notP : x1 ∉ P := by
    rw [hPeq, mem_insert, not_or]; exact ⟨fun h => hv5not_c c4 hc4_pos hc45 (h ▸ hx1_c4), hx1_notQ4⟩
  have hd3x1 : 3 ≤ d3 x1 := by
    have := mt (fun h => mem_filter.mpr ⟨mem_univ x1, h⟩) hx1_notP; omega
  obtain ⟨A1, hA1c, hx1A1⟩ := (hS6 c4 x1).mp hx1_c4
  have hA1_cap : (A1.1 ∩ Q4).card = 2 := by
    have hF5 : (univ.filter fun B : ↑L3 => c6 B = c5).card = 2 := by
      have h := color_class_blocks_card (card3_of_L3 L hb3) c6 hc6 S6 hS6 c5
      change (S6 c5).card = 3 * (univ.filter fun B : ↑L3 => c6 B = c5).card at h; omega
    have hA_le2 : ∀ A ∈ F4, (A.1 ∩ Q4).card ≤ 2 := fun A hA => by
      have hsub : A.1 ∩ Q4 ⊆ (univ.filter fun B : ↑L3 => c6 B = c5).biUnion fun B => A.1 ∩ B.1 := by
        intro v hv
        obtain ⟨hvA, hvQ⟩ := mem_inter.mp hv
        obtain ⟨B, hBc, hvB⟩ := (hS6 c5 v).mp (mem_filter.mp hvQ).2.2.2
        exact mem_biUnion.mpr ⟨B, mem_filter.mpr ⟨mem_univ _, hBc⟩, mem_inter.mpr ⟨hvA, hvB⟩⟩
      calc (A.1 ∩ Q4).card ≤ ((univ.filter fun B : ↑L3 => c6 B = c5).biUnion fun B => A.1 ∩ B.1).card :=
              card_le_card hsub
        _ ≤ ∑ B ∈ univ.filter fun B : ↑L3 => c6 B = c5, (A.1 ∩ B.1).card := card_biUnion_le
        _ ≤ ∑ _B ∈ univ.filter fun B : ↑L3 => c6 B = c5, 1 := sum_le_sum fun B hB => by
              have hne : A.1 ≠ B.1 := fun h => hc45 ((mem_filter.mp hA).2.symm.trans ((congrArg c6 (Subtype.ext h)).trans (mem_filter.mp hB).2))
              exact hlin A.1 (mem_filter.mp A.2).1 B.1 (mem_filter.mp B.2).1 hne
        _ = 2 := by rw [sum_const, smul_eq_mul, hF5]
    have hsum4 : ∑ A ∈ F4, (A.1 ∩ Q4).card = 4 := by
      have hpw : (F4 : Set ↑L3).PairwiseDisjoint (fun A => A.1 ∩ Q4) := fun A hA B hB hne =>
        disjoint_iff_inter_eq_empty.mpr (by
          by_contra hne_i; obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.mpr hne_i
          exact hc6 A B hne ⟨y, mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hy).1).1,
            (mem_inter.mp (mem_inter.mp hy).2).1⟩⟩ ((mem_filter.mp hA).2.trans (mem_filter.mp hB).2.symm))
      have heq : F4.biUnion (fun A => A.1 ∩ Q4) = Q4 := by
        ext y; simp only [mem_biUnion, mem_inter, F4, mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨_, _, _, hyQ⟩ => hyQ, fun hyQ => by
          obtain ⟨A, hAc, hyA⟩ := (hS6 c4 y).mp (mem_filter.mp hyQ).2.2.1
          exact ⟨A, hAc, hyA, hyQ⟩⟩
      rw [← card_biUnion hpw, heq, hQ4]
    have hA1F4 : A1 ∈ F4 := mem_filter.mpr ⟨mem_univ _, hA1c⟩
    have hF4_er : (F4.erase A1).card = 1 := by rw [card_erase_of_mem hA1F4, hF4card]
    obtain ⟨A2, hA2eq⟩ := card_eq_one.mp hF4_er
    have hA2F4 : A2 ∈ F4 := (mem_erase.mp (hA2eq ▸ mem_singleton_self A2)).2
    have hsum_sp : (A1.1 ∩ Q4).card + (A2.1 ∩ Q4).card = 4 := by
      have hsp := add_sum_erase F4 (fun A : ↑L3 => (A.1 ∩ Q4).card) hA1F4
      rw [hA2eq, sum_singleton] at hsp
      exact hsp.trans hsum4
    have h1 := hA_le2 A1 hA1F4; have h2 := hA_le2 A2 hA2F4; omega
  obtain ⟨v1, v2, hv12, hA1Q⟩ := card_eq_two.mp hA1_cap
  have hv1_A1Q : v1 ∈ A1.1 ∩ Q4 := by rw [hA1Q]; simp
  have hv2_A1Q : v2 ∈ A1.1 ∩ Q4 := by rw [hA1Q]; simp
  have hv1Q : v1 ∈ Q4 := (mem_inter.mp hv1_A1Q).2
  have hv2Q : v2 ∈ Q4 := (mem_inter.mp hv2_A1Q).2
  have hQ2 : (Q4 \ {v1, v2}).card = 2 := by
    have hsub : ({v1, v2} : Finset (Fin 13)) ⊆ Q4 := insert_subset hv1Q (singleton_subset_iff.mpr hv2Q)
    have h1 := card_sdiff_add_card_eq_card hsub
    rw [card_pair hv12, hQ4] at h1; omega
  obtain ⟨v3, v4, hv34, hQ2eq⟩ := card_eq_two.mp hQ2
  have hmem34 : ∀ x ∈ ({v3, v4} : Finset (Fin 13)), x ∈ Q4 ∧ x ≠ v1 ∧ x ≠ v2 := fun x hx => by
    rw [← hQ2eq] at hx
    have h2 := (mem_sdiff.mp hx).2; simp only [mem_insert, mem_singleton, not_or] at h2
    exact ⟨(mem_sdiff.mp hx).1, h2.1, h2.2⟩
  have hv3Q := (hmem34 v3 (by simp)).1; have hv31 := (hmem34 v3 (by simp)).2.1; have hv32 := (hmem34 v3 (by simp)).2.2
  have hv4Q := (hmem34 v4 (by simp)).1; have hv41 := (hmem34 v4 (by simp)).2.1; have hv42 := (hmem34 v4 (by simp)).2.2
  have hv51 : v5 ≠ v1 := fun h => hv5notQ4 (h ▸ hv1Q)
  have hv52 : v5 ≠ v2 := fun h => hv5notQ4 (h ▸ hv2Q)
  have hv53 : v5 ≠ v3 := fun h => hv5notQ4 (h ▸ hv3Q)
  have hv54 : v5 ≠ v4 := fun h => hv5notQ4 (h ▸ hv4Q)
  have hQ4eq : Q4 = {v1, v2, v3, v4} := by
    have hsub : ({v1, v2} : Finset (Fin 13)) ⊆ Q4 := insert_subset hv1Q (singleton_subset_iff.mpr hv2Q)
    rw [← union_sdiff_of_subset hsub, hQ2eq]; ext x; simp; tauto
  -- x1 is in ≥ 3 colors of Fin 6, and x1 ∉ S6 c5, so x1 ∈ S6 cstar for some cstar ∉ {0, c4, c5}!
  have hcx1 : (univ.filter fun c : Fin 6 => x1 ∈ S6 c).card = d3 x1 := colors_of_v_card c6 hc6 S6 hS6 x1
  have hrem_x1 : 0 < ((univ.filter fun c : Fin 6 => x1 ∈ S6 c) \ {0, c4}).card := by
    have h1 := card_sdiff_add_card_inter (univ.filter fun c : Fin 6 => x1 ∈ S6 c) {0, c4}
    have h2 : ((univ.filter fun c : Fin 6 => x1 ∈ S6 c) ∩ {0, c4}).card ≤ 2 :=
      (card_le_card inter_subset_right).trans card_le_two
    omega
  obtain ⟨cstar, hcstar⟩ := card_pos.mp hrem_x1
  have hx1_cs : x1 ∈ S6 cstar := (mem_filter.mp (mem_sdiff.mp hcstar).1).2
  have hcs_ne04 : cstar ≠ 0 ∧ cstar ≠ c4 := by
    have h := (mem_sdiff.mp hcstar).2; simp only [mem_insert, mem_singleton, not_or] at h; exact h
  have hcs_ne5 : cstar ≠ c5 := fun h => hx1_notc5 (h ▸ hx1_cs)
  have hhit1 : 1 ≤ (((L3.filter fun b => v1 ∈ b).biUnion fun b => b.erase v1) ∩ S6 cstar).card :=
    card_pos.mpr ⟨x1, mem_inter.mpr ⟨mem_biUnion.mpr ⟨A1.1, mem_filter.mpr ⟨A1.2, (mem_inter.mp hv1_A1Q).1⟩,
      mem_erase.mpr ⟨fun h => hx1_notQ4 (h ▸ hv1Q), hx1A1⟩⟩, hx1_cs⟩⟩
  have hhit2 : 1 ≤ (((L3.filter fun b => v2 ∈ b).biUnion fun b => b.erase v2) ∩ S6 cstar).card :=
    card_pos.mpr ⟨x1, mem_inter.mpr ⟨mem_biUnion.mpr ⟨A1.1, mem_filter.mpr ⟨A1.2, (mem_inter.mp hv2_A1Q).1⟩,
      mem_erase.mpr ⟨fun h => hx1_notQ4 (h ▸ hv2Q), hx1A1⟩⟩, hx1_cs⟩⟩
  have hQ4not : ∀ v ∈ Q4, ∀ c : Fin 6, c ≠ c4 → c ≠ c5 → v ∉ S6 c := by
    intro v hvQ c hc4' hc5' hvc
    have h2 : (univ.filter fun c' : Fin 6 => v ∈ S6 c').card = 2 := by
      rw [colors_of_v_card c6 hc6 S6 hS6 v]; exact (mem_filter.mp hvQ).2.1
    have hsub : ({c4, c5, c} : Finset (Fin 6)) ⊆ univ.filter fun c' : Fin 6 => v ∈ S6 c' :=
      insert_subset (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hvQ).2.2.1⟩)
        (insert_subset (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hvQ).2.2.2⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hvc⟩)))
    have hle := card_le_card hsub
    rw [card_insert_of_notMem (by simp [hc45, hc4'.symm]), card_pair hc5'.symm, h2] at hle; omega
  let R2 := (univ : Finset (Fin 6)) \ {0, cstar, c4, c5}
  have hR2 : R2.card = 2 := by
    have h4c : ({0, cstar, c4, c5} : Finset (Fin 6)).card = 4 := by
      rw [card_insert_of_notMem (by simp [hcs_ne04.1.symm, hc4_pos.symm, hc5_pos.symm]),
        card_insert_of_notMem (by simp [hcs_ne04.2, hcs_ne5]), card_pair hc45]
    have h1 := card_sdiff_add_card_eq_card (subset_univ ({0, cstar, c4, c5} : Finset (Fin 6)))
    rw [h4c, card_univ, Fintype.card_fin] at h1
    change R2.card + 4 = 6 at h1; omega
  obtain ⟨ca, cb, hcab, hR2eq⟩ := card_eq_two.mp hR2
  have hmemR2 : ∀ c ∈ ({ca, cb} : Finset (Fin 6)), c ≠ 0 ∧ c ≠ cstar ∧ c ≠ c4 ∧ c ≠ c5 := fun c hc => by
    rw [← hR2eq] at hc; have h := (mem_sdiff.mp hc).2
    simp only [mem_insert, mem_singleton, not_or] at h; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  have hca_ne := hmemR2 ca (by simp); have hcb_ne := hmemR2 cb (by simp)
  let cols : Fin 6 → Fin 6 := fun t =>
    match t.1 with
    | 0 => 0
    | 1 => ca
    | 2 => cb
    | 3 => cstar
    | 4 => c4
    | _ => c5
  have hcols_inj : Function.Injective cols := by
    have hL : ([(0 : Fin 6), ca, cb, cstar, c4, c5]).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
        not_false_eq_true, and_true]
      exact ⟨⟨hca_ne.1.symm, hcb_ne.1.symm, hcs_ne04.1.symm, hc4_pos.symm, hc5_pos.symm⟩,
        ⟨hcab, hca_ne.2.1, hca_ne.2.2.1, hca_ne.2.2.2⟩,
        ⟨hcb_ne.2.1, hcb_ne.2.2.1, hcb_ne.2.2.2⟩,
        ⟨hcs_ne04.2, hcs_ne5⟩, hc45⟩
    intro a b hab
    have hget : ∀ t : Fin 6, ([(0 : Fin 6), ca, cb, cstar, c4, c5]).get ⟨t.1, by simp⟩ = cols t := by
      intro t; fin_cases t <;> rfl
    have hinj := List.nodup_iff_injective_get.mp hL
    have heq := hinj (a₁ := ⟨a.1, by simp⟩) (a₂ := ⟨b.1, by simp⟩) (by rw [hget a, hget b]; exact hab)
    exact Fin.ext (Fin.mk.inj heq)
  -- Schedule: tight2 = {v1, v2}; v1:{3}, v2:{3}, v3:{1,2}, v4:{1,3}, v5:{2,4}
  let A : Fin 6 → Finset (Fin 13) := fun t =>
    match t.1 with
    | 0 => ∅
    | 1 => {v3, v4}
    | 2 => {v3, v5}
    | 3 => {v4, v1, v2}
    | 4 => {v5}
    | _ => ∅
  let score : Fin 6 → Fin 13 → ℕ := fun t v =>
    match t.1 with
    | 0 => 0
    | 1 => 2
    | 2 => if v = v5 then 2 else 1
    | 3 => if v = v4 then 1 else 3
    | 4 => 1
    | _ => 0
  have hcnt_v : ∀ v : Fin 13,
      (univ.filter fun t : Fin 6 => v ∈ A t).card =
        if v = v1 ∨ v = v2 then 1 else if v = v3 ∨ v = v4 ∨ v = v5 then 2 else 0 := by
    intro v
    rw [card_filter, Fin.sum_univ_six]
    simp only [A, Fin.val_zero, Fin.val_one, Fin.val_two, notMem_empty, mem_insert, mem_singleton]
    by_cases h1 : v = v1
    · subst h1; simp [hv31.symm, hv41.symm, hv51.symm]
    · by_cases h2 : v = v2
      · subst h2; simp [h1, hv32.symm, hv42.symm, hv52.symm]
      · by_cases h3 : v = v3
        · subst h3; simp [h1, h2, hv34, hv53.symm]
        · by_cases h4 : v = v4
          · subst h4; simp [h1, h2, h3, hv54.symm]
          · by_cases h5 : v = v5
            · subst h5; simp [h1, h2, h3, h4]
            · simp [h1, h2, h3, h4, h5]
  refine close_of_k6_exact_sched L hsize hlin hcov hb3 hMcore c6 hc6 S6
    (fun A v hv => (hS6 (c6 A) v).mpr ⟨A, rfl, hv⟩) cols hcols_inj {v1, v2} card_le_two A ?_ score ?_ ?_
  · intro v
    rw [hcnt_v v]
    by_cases hvP : v ∈ P
    · rw [hPeq, hQ4eq] at hvP
      have hd2 : d3 v = 2 := by
        simp only [mem_insert, mem_singleton] at hvP
        rcases hvP with rfl | rfl | rfl | rfl | rfl
        · exact hd3v5
        · exact (mem_filter.mp hv1Q).2.1
        · exact (mem_filter.mp hv2Q).2.1
        · exact (mem_filter.mp hv3Q).2.1
        · exact (mem_filter.mp hv4Q).2.1
      change (if v = v1 ∨ v = v2 then 1 else if v = v3 ∨ v = v4 ∨ v = v5 then 2 else 0) =
        if d3 v ≤ 2 then 6 - 2 * d3 v - (if v ∈ ({v1, v2} : Finset (Fin 13)) then 1 else 0) else 0
      simp only [mem_insert, mem_singleton] at hvP ⊢
      rcases hvP with rfl | rfl | rfl | rfl | rfl <;>
        simp [hd2, hv12, hv31, hv32, hv41, hv42, hv51, hv52, hv34, hv53, hv54]
    · have hd3_ge : 3 ≤ d3 v := by
        have := mt (fun h => mem_filter.mpr ⟨mem_univ v, h⟩) hvP; omega
      have hne1 : v ≠ v1 := fun h => hvP (h ▸ hQ4subP hv1Q)
      have hne2 : v ≠ v2 := fun h => hvP (h ▸ hQ4subP hv2Q)
      have hne3 : v ≠ v3 := fun h => hvP (h ▸ hQ4subP hv3Q)
      have hne4 : v ≠ v4 := fun h => hvP (h ▸ hQ4subP hv4Q)
      have hne5 : v ≠ v5 := fun h => hvP (h ▸ hv5P)
      change (if v = v1 ∨ v = v2 then 1 else if v = v3 ∨ v = v4 ∨ v = v5 then 2 else 0) =
        if d3 v ≤ 2 then 6 - 2 * d3 v - (if v ∈ ({v1, v2} : Finset (Fin 13)) then 1 else 0) else 0
      simp [hne1, hne2, hne3, hne4, hne5, show ¬ d3 v ≤ 2 by omega]
  · intro t v hvt
    have hpast : ∀ t : Fin 6,
        (univ.filter fun t' : Fin 6 => t'.1 < t.1 ∧ v ∈ A t').card =
          ∑ t' : Fin 6, if t'.1 < t.1 ∧ v ∈ A t' then 1 else 0 := fun t => card_filter _ _
    have hSc : ∀ c : Fin 6, c ≠ 0 → (S6 c).card = 6 := fun c hc => by
      rw [hS6card c, if_neg (by intro h; exact hc (Fin.ext h))]
    rcases t with ⟨t, ht6⟩
    interval_cases t
    · simp [A] at hvt
    · rw [hpast ⟨1, by decide⟩, Fin.sum_univ_six]
      simp only [A, score, cols, Fin.val_zero, Fin.val_one, Fin.val_two, mem_insert, mem_singleton,
        notMem_empty] at hvt ⊢
      rcases hvt with h | h <;> rw [h]
      · have hlb := avail_lb_general L hsize hlin hcov hb3 (S6 ca) v3 (hQ4not v3 hv3Q ca hca_ne.2.2.1 hca_ne.2.2.2)
        have hd : ((L.filter fun b => 3 ≤ b.card).filter fun b => v3 ∈ b).card = 2 := (mem_filter.mp hv3Q).2.1
        rw [hSc ca hca_ne.1, hd] at hlb; simp; omega
      · have hlb := avail_lb_general L hsize hlin hcov hb3 (S6 ca) v4 (hQ4not v4 hv4Q ca hca_ne.2.2.1 hca_ne.2.2.2)
        have hd : ((L.filter fun b => 3 ≤ b.card).filter fun b => v4 ∈ b).card = 2 := (mem_filter.mp hv4Q).2.1
        rw [hSc ca hca_ne.1, hd] at hlb; simp; omega
    · rw [hpast ⟨2, by decide⟩, Fin.sum_univ_six]
      simp only [A, score, cols, Fin.val_zero, Fin.val_one, Fin.val_two, mem_insert, mem_singleton,
        notMem_empty] at hvt ⊢
      rcases hvt with h | h <;> rw [h]
      · have hlb := avail_lb_general L hsize hlin hcov hb3 (S6 cb) v3 (hQ4not v3 hv3Q cb hcb_ne.2.2.1 hcb_ne.2.2.2)
        have hd : ((L.filter fun b => 3 ≤ b.card).filter fun b => v3 ∈ b).card = 2 := (mem_filter.mp hv3Q).2.1
        rw [hSc cb hcb_ne.1, hd] at hlb; simp [hv53.symm, hv34]; omega
      · have hlb := avail_lb_general L hsize hlin hcov hb3 (S6 cb) v5 (hv5not_c cb hcb_ne.1 hcb_ne.2.2.2)
        rw [hSc cb hcb_ne.1, hd3v5] at hlb; simp [hv53, hv54]; omega
    · rw [hpast ⟨3, by decide⟩, Fin.sum_univ_six]
      simp only [A, score, cols, Fin.val_zero, Fin.val_one, Fin.val_two, mem_insert, mem_singleton,
        notMem_empty] at hvt ⊢
      rcases hvt with h | h | h <;> rw [h]
      · have hlb := avail_lb_general L hsize hlin hcov hb3 (S6 cstar) v4 (hQ4not v4 hv4Q cstar hcs_ne04.2 hcs_ne5)
        have hd : ((L.filter fun b => 3 ≤ b.card).filter fun b => v4 ∈ b).card = 2 := (mem_filter.mp hv4Q).2.1
        rw [hSc cstar hcs_ne04.1, hd] at hlb; simp [hv34.symm, hv54.symm]; omega
      · have hlb := avail_lb_hit L hsize hlin hcov hb3 (S6 cstar) v1 (hQ4not v1 hv1Q cstar hcs_ne04.2 hcs_ne5)
        dsimp only at hlb; dsimp only [L3] at hhit1
        have hd : ((L.filter fun b => 3 ≤ b.card).filter fun b => v1 ∈ b).card = 2 := (mem_filter.mp hv1Q).2.1
        rw [hSc cstar hcs_ne04.1, hd] at hlb; simp [hv41.symm, hv31.symm, hv51.symm]; omega
      · have hlb := avail_lb_hit L hsize hlin hcov hb3 (S6 cstar) v2 (hQ4not v2 hv2Q cstar hcs_ne04.2 hcs_ne5)
        dsimp only at hlb; dsimp only [L3] at hhit2
        have hd : ((L.filter fun b => 3 ≤ b.card).filter fun b => v2 ∈ b).card = 2 := (mem_filter.mp hv2Q).2.1
        rw [hSc cstar hcs_ne04.1, hd] at hlb; simp [hv42.symm, hv32.symm, hv52.symm]; omega
    · rw [hpast ⟨4, by decide⟩, Fin.sum_univ_six]
      simp only [A, score, cols, Fin.val_zero, Fin.val_one, Fin.val_two, mem_insert, mem_singleton,
        notMem_empty] at hvt ⊢
      rw [hvt]
      have hlb := avail_lb_general L hsize hlin hcov hb3 (S6 c4) v5 (hv5not_c c4 hc4_pos hc45)
      rw [hSc c4 hc4_pos, hd3v5] at hlb; simp [hv51, hv52, hv53, hv54]; omega
    · simp [A] at hvt
  · intro t b
    rcases t with ⟨t, ht6⟩
    interval_cases t <;> simp only [A, score]
    · simp
    · calc ((({v3, v4} : Finset (Fin 13)).filter fun _ => 2 ≤ b)).card
          ≤ if 2 ≤ b then 2 else 0 := by
            split_ifs with h
            · exact (card_le_card (filter_subset _ _)).trans card_le_two
            · simp [h]
        _ ≤ b := by split_ifs <;> omega
    · by_cases hb : b = 0
      · subst hb; rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
        intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> simp [hv53.symm]
      · by_cases hb1 : b = 1
        · subst hb1
          have hsub : (({v3, v5} : Finset (Fin 13)).filter fun v => (if v = v5 then 2 else 1) ≤ 1) ⊆ {v3} := by
            intro x hx; have h1 := (mem_filter.mp hx).1; have h2 := (mem_filter.mp hx).2
            simp only [mem_insert, mem_singleton] at h1
            rcases h1 with rfl | rfl <;> [simp; simp at h2]
          exact (card_le_card hsub).trans (by simp)
        · exact (card_le_card (filter_subset _ _)).trans (card_le_two.trans (by omega))
    · by_cases hb : b = 0
      · subst hb; rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
        intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> simp [hv41.symm, hv42.symm]
      · by_cases hb3' : b < 3
        · have hsub : (({v4, v1, v2} : Finset (Fin 13)).filter fun v => (if v = v4 then 1 else 3) ≤ b) ⊆ {v4} := by
            intro x hx; have h1 := (mem_filter.mp hx).1; have h2 := (mem_filter.mp hx).2
            simp only [mem_insert, mem_singleton] at h1
            rcases h1 with rfl | rfl | rfl
            · simp
            · simp [hv41.symm] at h2; omega
            · simp [hv42.symm] at h2; omega
          exact (card_le_card hsub).trans (by simp; omega)
        · exact (card_le_card (filter_subset _ _)).trans (by
            have h1 : ({v4, v1, v2} : Finset (Fin 13)).card ≤ ({v1, v2} : Finset (Fin 13)).card + 1 := card_insert_le _ _
            have h2 : ({v1, v2} : Finset (Fin 13)).card ≤ 2 := card_le_two
            omega)
    · by_cases hb : b = 0
      · subst hb; simp
      · exact (card_le_card (filter_subset _ _)).trans (by simp; omega)
    · simp

private lemma embed_P_le5 (P : Finset (Fin 13)) (hP : P.card ≤ 5) :
    ∃ (slotV : Fin 5 → Option (Fin 13)),
      (∀ i j, ∀ v, slotV i = some v → slotV j = some v → i = j) ∧
      (∀ v, v ∈ P ↔ ∃ i : Fin 5, slotV i = some v) := by
  have hbij := P.equivFinOfCardEq rfl
  refine ⟨fun i => if h : i.1 < P.card then some (hbij.symm ⟨i.1, h⟩).1 else none, ?_, ?_⟩
  · intro i j v hi hj
    dsimp only at hi hj
    split_ifs at hi with h1
    split_ifs at hj with h2
    have hEq : (hbij.symm ⟨i.1, h1⟩).1 = (hbij.symm ⟨j.1, h2⟩).1 :=
      (Option.some.inj hi).trans (Option.some.inj hj).symm
    have hidx := hbij.symm.injective (Subtype.ext hEq)
    exact Fin.ext (Fin.mk.inj hidx)
  · intro v
    constructor
    · intro hv
      let k := hbij ⟨v, hv⟩
      refine ⟨⟨k.1, lt_of_lt_of_le k.2 hP⟩, ?_⟩
      simp only [k.2, ↓reduceDIte]
      have : hbij.symm ⟨k.1, k.2⟩ = ⟨v, hv⟩ := hbij.symm_apply_apply ⟨v, hv⟩
      exact congrArg (fun x : ↑P => some x.1) this
    · rintro ⟨i, hi⟩
      dsimp only at hi
      split_ifs at hi with h1
      rw [← Option.some.inj hi]; exact (hbij.symm ⟨i.1, h1⟩).2

private def mkMask6 (f : Fin 6 → Bool) : ℕ :=
  (if f 0 then 1 else 0) + 2 * ((if f 1 then 1 else 0) + 2 * ((if f 2 then 1 else 0) +
    2 * ((if f 3 then 1 else 0) + 2 * ((if f 4 then 1 else 0) + 2 * (if f 5 then 1 else 0)))))

private lemma mkMask6_lt (f : Fin 6 → Bool) : mkMask6 f < 64 := by
  unfold mkMask6
  have h0 : (if f 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have h1 : (if f 1 then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have h2 : (if f 2 then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have h3 : (if f 3 then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have h4 : (if f 4 then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have h5 : (if f 5 then 1 else 0) ≤ 1 := by split_ifs <;> omega
  omega

private lemma mkMask6_bit (f : Fin 6 → Bool) (t : Fin 6) : (mkMask6 f).testBit t.val = f t := by
  have h0 : ∀ b : Bool, ((if b then 1 else 0) : ℕ).testBit 0 = b := by decide
  unfold mkMask6
  fin_cases t <;> simp only [Fin.mk_zero, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
    Fin.val_mk, testBit_add_two_mul, h0] <;> rfl

private def mkMask5 (f : Fin 5 → Bool) : ℕ :=
  (if f 0 then 1 else 0) + 2 * ((if f 1 then 1 else 0) + 2 * ((if f 2 then 1 else 0) +
    2 * ((if f 3 then 1 else 0) + 2 * (if f 4 then 1 else 0))))

private lemma mkMask5_lt (f : Fin 5 → Bool) : mkMask5 f < 32 := by
  unfold mkMask5
  have h0 : (if f 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have h1 : (if f 1 then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have h2 : (if f 2 then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have h3 : (if f 3 then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have h4 : (if f 4 then 1 else 0) ≤ 1 := by split_ifs <;> omega
  omega

private lemma mkMask5_bit (f : Fin 5 → Bool) (t : Fin 5) : (mkMask5 f).testBit t.val = f t := by
  have h0 : ∀ b : Bool, ((if b then 1 else 0) : ℕ).testBit 0 = b := by decide
  unfold mkMask5
  fin_cases t <;> simp only [Fin.mk_zero, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
    Fin.val_mk, testBit_add_two_mul, h0] <;> rfl

private lemma N3_card_eq (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3) (v : Fin 13) :
    let L3 := L.filter fun b => 3 ≤ b.card
    ((L3.filter fun b => v ∈ b).biUnion fun b => b.erase v).card = 2 * (L3.filter fun b => v ∈ b).card := by
  intro L3
  have hpw : ((L3.filter fun b => v ∈ b) : Set (Finset (Fin 13))).PairwiseDisjoint (fun b => b.erase v) := by
    intro b1 hb1 b2 hb2 hne
    refine disjoint_left.mpr fun x hx1 hx2 => ?_
    have hv1 : v ∈ b1 := (mem_filter.mp hb1).2
    have hv2 : v ∈ b2 := (mem_filter.mp hb2).2
    have hxv : x ≠ v := (mem_erase.mp hx1).1
    have hsub : ({v, x} : Finset (Fin 13)) ⊆ b1 ∩ b2 :=
      insert_subset (mem_inter.mpr ⟨hv1, hv2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hx1).2, (mem_erase.mp hx2).2⟩))
    have hle := (card_le_card hsub).trans
      (hlin b1 (mem_filter.mp (mem_filter.mp hb1).1).1 b2 (mem_filter.mp (mem_filter.mp hb2).1).1 hne)
    rw [card_pair hxv.symm] at hle; omega
  rw [card_biUnion hpw]
  calc ∑ b ∈ L3.filter fun b => v ∈ b, (b.erase v).card
      = ∑ _b ∈ L3.filter fun b => v ∈ b, 2 := sum_congr rfl fun b hb => by
          rw [card_erase_of_mem (mem_filter.mp hb).2, card3_of_L3 L hb3 b (mem_filter.mp hb).1]
    _ = 2 * (L3.filter fun b => v ∈ b).card := by rw [sum_const, smul_eq_mul, mul_comm]

private lemma hit_sum_symm (L3 : Finset (Finset (Fin 13))) (A B : Finset (Fin 13)) :
    ∑ v ∈ A, (((L3.filter fun b => v ∈ b).biUnion fun b => b.erase v) ∩ B).card =
    ∑ x ∈ B, (((L3.filter fun b => x ∈ b).biUnion fun b => b.erase x) ∩ A).card := by
  let N3 : Fin 13 → Finset (Fin 13) := fun v => (L3.filter fun b => v ∈ b).biUnion fun b => b.erase v
  have hsym : ∀ v x : Fin 13, x ∈ N3 v ↔ v ∈ N3 x := fun v x => by
    simp only [N3, mem_biUnion, mem_filter, mem_erase]
    constructor
    · rintro ⟨b, ⟨hb, hvb⟩, hxv, hxb⟩; exact ⟨b, ⟨hb, hxb⟩, hxv.symm, hvb⟩
    · rintro ⟨b, ⟨hb, hxb⟩, hvx, hvb⟩; exact ⟨b, ⟨hb, hvb⟩, hvx.symm, hxb⟩
  calc ∑ v ∈ A, (N3 v ∩ B).card
      = ∑ v ∈ A, ∑ x ∈ B, if x ∈ N3 v then 1 else 0 := sum_congr rfl fun v _ => by
          rw [inter_comm, ← filter_mem_eq_inter, card_filter]
    _ = ∑ x ∈ B, ∑ v ∈ A, if x ∈ N3 v then 1 else 0 := sum_comm
    _ = ∑ x ∈ B, ∑ v ∈ A, if v ∈ N3 x then 1 else 0 := sum_congr rfl fun x _ =>
          sum_congr rfl fun v _ => by simp only [hsym v x]
    _ = ∑ x ∈ B, (N3 x ∩ A).card := sum_congr rfl fun x _ => by
          rw [inter_comm, ← filter_mem_eq_inter, card_filter]

set_option maxHeartbeats 800000 in
private lemma close_from_k7_ok (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (S : Fin 7 → Finset (Fin 13))
    (hS : ∀ c v, v ∈ S c ↔ ∃ A : ↑(L.filter fun b => 3 ≤ b.card), c3 A = c ∧ v ∈ A.1)
    (hScard : ∀ c : Fin 7, (S c).card = if c.1 < 6 then 6 else 3)
    (hS6_hit : ∀ v ∈ S 6 ∩ (univ.filter fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2),
      ∀ c : Fin 6, v ∉ S c.castSucc →
        1 ≤ ((((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).biUnion fun b => b.erase v) ∩ S c.castSucc).card)
    (σ : Equiv.Perm (Fin 6))
    (slotV : Fin 5 → Option (Fin 13))
    (hslot_inj : ∀ i j : Fin 5, ∀ v : Fin 13, slotV i = some v → slotV j = some v → i = j)
    (hslot_mem : ∀ v : Fin 13,
      v ∈ (univ.filter fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2) ↔
      ∃ i : Fin 5, slotV i = some v)
    (df in6 u : Fin 5 → ℕ)
    (hdf_eq : ∀ i : Fin 5, df i = match slotV i with
      | none => 0 | some v => 4 - ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card)
    (hin6_eq : ∀ i : Fin 5, in6 i = match slotV i with
      | none => 0 | some v => if v ∈ S 6 then 1 else 0)
    (hu_bit : ∀ i : Fin 5, ∀ v : Fin 13, slotV i = some v → ∀ r : Fin 6,
      (u i).testBit r.val = decide (v ∈ S (σ r).castSucc))
    (s : Fin 5) (vs : Fin 13) (hvs : slotV s = some vs)
    (rev : Bool) (a : Fin 5 → ℕ)
    (ha_disj : ∀ i : Fin 5, ∀ t : Fin 6, (a i).testBit t.val = true →
      (u i).testBit (if rev then 5 - t.val else t.val) = false ∧ 0 < df i)
    (ha_cnt : ∀ i : Fin 5, (univ.filter fun t : Fin 6 => (a i).testBit t.val = true).card =
      if 0 < df i then 2 * df i - 2 + in6 i - (if i = s then 1 else 0) else 0)
    (ha_stair : ∀ t : Fin 6, ∀ b : Fin 5, (univ.filter fun i : Fin 5 =>
      (a i).testBit t.val = true ∧
      1 + (if i = s then 1 else 0) +
        (univ.filter fun t' : Fin 6 => t < t' ∧ (a i).testBit t'.val = true).card ≤ b.val).card ≤ b.val)
    (hA6_stair : ∀ b : ℕ, (((univ.filter fun v : Fin 13 =>
      ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2) \ S 6).filter fun v =>
      3 + (if v = vs then 1 else 0) +
        ((((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).biUnion fun b => b.erase v) ∩ S 6).card ≤ b).card ≤ b) :
    False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let d3 : Fin 13 → ℕ := fun v => (L3.filter fun b => v ∈ b).card
  let P := univ.filter fun v : Fin 13 => d3 v ≤ 2
  let cols : Fin 7 → Fin 7 := fun t =>
    if ht : t.1 < 6 then (σ ⟨if rev then 5 - t.1 else t.1, by split_ifs <;> omega⟩).castSucc else 6
  have hcols_inj : Function.Injective cols := by
    intro x y hxy
    by_cases hx : x.1 < 6 <;> by_cases hy : y.1 < 6
    · simp only [cols, hx, hy, ↓reduceDIte] at hxy
      have h1 := σ.injective (Fin.castSucc_injective 6 hxy)
      have h2 := Fin.mk.inj h1
      cases rev <;> simp at h2 <;> exact Fin.ext (by omega)
    · simp only [cols, hx, hy, ↓reduceDIte] at hxy
      exact absurd hxy (Fin.castSucc_ne_last _)
    · simp only [cols, hx, hy, ↓reduceDIte] at hxy
      exact absurd hxy.symm (Fin.castSucc_ne_last _)
    · exact Fin.ext (by omega)
  let A : Fin 7 → Finset (Fin 13) := fun t =>
    if ht : t.1 < 6 then
      univ.filter fun v : Fin 13 => ∃ i : Fin 5, slotV i = some v ∧ (a i).testBit t.1 = true
    else P \ S 6
  let score : Fin 7 → Fin 13 → ℕ := fun t v =>
    if ht : t.1 < 6 then
      if h : ∃ i : Fin 5, slotV i = some v then
        let i := h.choose
        1 + (if i = s then 1 else 0) +
          (univ.filter fun t' : Fin 6 => (⟨t.1, ht⟩ : Fin 6) < t' ∧ (a i).testBit t'.val = true).card
      else 0
    else 3 + (if v = vs then 1 else 0) +
      (((L3.filter fun b => v ∈ b).biUnion fun b => b.erase v) ∩ S 6).card
  have hmemA_big : ∀ (t : Fin 7) (ht : t.1 < 6) (i : Fin 5) (v : Fin 13),
      slotV i = some v → (v ∈ A t ↔ (a i).testBit t.1 = true) := fun t ht i v hiv => by
    simp only [A, ht, ↓reduceDIte, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨j, hjv, hbit⟩ => by rw [hslot_inj i j v hiv hjv]; exact hbit, fun h => ⟨i, hiv, h⟩⟩
  have hneed_eq : ∀ v : Fin 13,
      (univ.filter fun t : Fin 7 => v ∈ A t).card =
        if d3 v ≤ 2 then 7 - 2 * d3 v - (if v = vs then 1 else 0) else 0 := by
    intro v
    by_cases hvP : v ∈ P
    · obtain ⟨i, hiv⟩ := (hslot_mem v).mp hvP
      have hd3v : d3 v ≤ 2 := (mem_filter.mp hvP).2
      have hdfv : df i = 4 - d3 v := by rw [hdf_eq i, hiv]
      have hin6v : in6 i = if v ∈ S 6 then 1 else 0 := by rw [hin6_eq i, hiv]
      have hsplit : (univ.filter fun t : Fin 7 => v ∈ A t).card =
          (univ.filter fun t : Fin 6 => (a i).testBit t.val = true).card +
          (if v ∈ P \ S 6 then 1 else 0) := by
        have hdisj : Disjoint (univ.filter fun t : Fin 7 => t.1 < 6 ∧ v ∈ A t)
            (univ.filter fun t : Fin 7 => t = 6 ∧ v ∈ A t) :=
          disjoint_left.mpr fun t h1 h2 => by have := (mem_filter.mp h1).2.1; have := (mem_filter.mp h2).2.1; subst this; simp at *
        have hu : (univ.filter fun t : Fin 7 => v ∈ A t) =
            (univ.filter fun t : Fin 7 => t.1 < 6 ∧ v ∈ A t) ∪
            (univ.filter fun t : Fin 7 => t = 6 ∧ v ∈ A t) := by
          ext t; simp only [mem_union, mem_filter, mem_univ, true_and]
          constructor
          · intro hvA; by_cases ht : t.1 < 6
            · exact Or.inl ⟨ht, hvA⟩
            · exact Or.inr ⟨Fin.ext (by omega), hvA⟩
          · rintro (⟨_, hvA⟩ | ⟨_, hvA⟩) <;> exact hvA
        rw [hu, card_union_of_disjoint hdisj]
        congr 1
        · refine card_bij (fun t ht => ⟨t.1, (mem_filter.mp ht).2.1⟩) ?_ ?_ ?_
          · intro t ht; exact mem_filter.mpr ⟨mem_univ _, (hmemA_big t (mem_filter.mp ht).2.1 i v hiv).mp (mem_filter.mp ht).2.2⟩
          · intro t1 _ t2 _ h; exact Fin.ext (Fin.mk.inj h)
          · intro t ht; exact ⟨t.castSucc, mem_filter.mpr ⟨mem_univ _, t.2, (hmemA_big t.castSucc t.2 i v hiv).mpr (mem_filter.mp ht).2⟩, Fin.ext rfl⟩
        · by_cases hv6 : v ∈ P \ S 6
          · rw [if_pos hv6]
            have h1 : (univ.filter fun t : Fin 7 => t = 6 ∧ v ∈ A t) = {6} := by
              ext t; simp only [mem_filter, mem_univ, true_and, mem_singleton]
              exact ⟨fun h => h.1, fun h => ⟨h, by subst h; simp [A, hv6]⟩⟩
            rw [h1, card_singleton]
          · rw [if_neg hv6]
            have h0 : (univ.filter fun t : Fin 7 => t = 6 ∧ v ∈ A t) = ∅ := by
              ext t; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
              rintro ⟨rfl, h⟩; exact hv6 (by simpa [A] using h)
            rw [h0, card_empty]
      rw [hsplit, ha_cnt i]
      have his : (i = s) ↔ (v = vs) :=
        ⟨fun h => Option.some.inj (hiv.symm.trans (h ▸ hvs)), fun h => hslot_inj i s v hiv (h ▸ hvs)⟩
      rw [if_pos (by omega : 0 < df i), if_pos hd3v, hdfv, hin6v]
      have hin_iff : v ∈ P \ S 6 ↔ v ∉ S 6 := by simp [hvP]
      simp only [his, hin_iff]
      split_ifs <;> omega
    · have hd3_gt : ¬ d3 v ≤ 2 := fun h => hvP (mem_filter.mpr ⟨mem_univ _, h⟩)
      rw [if_neg hd3_gt]
      rw [card_eq_zero, filter_eq_empty_iff]
      intro t _ hvt
      by_cases ht : t.1 < 6
      · simp only [A, ht, ↓reduceDIte, mem_filter, mem_univ, true_and] at hvt
        obtain ⟨i, hiv, _⟩ := hvt; exact hvP ((hslot_mem v).mpr ⟨i, hiv⟩)
      · simp only [A, ht, ↓reduceDIte, mem_sdiff] at hvt; exact hvP hvt.1
  refine close_of_k7_exact_sched L hsize hlin hcov hb3 hMcore c3 hc3 S
    (fun A v hv => (hS (c3 A) v).mpr ⟨A, rfl, hv⟩) cols hcols_inj vs A hneed_eq score ?_ ?_
  · intro t v hvt
    by_cases ht : t.1 < 6
    · have hvt' := hvt
      simp only [A, ht, ↓reduceDIte, mem_filter, mem_univ, true_and] at hvt'
      obtain ⟨i, hiv, hbit⟩ := hvt'
      have hvP : v ∈ P := (hslot_mem v).mpr ⟨i, hiv⟩
      have hd3v : d3 v ≤ 2 := (mem_filter.mp hvP).2
      have hhex : ∃ j : Fin 5, slotV j = some v := ⟨i, hiv⟩
      have hch : hhex.choose = i := hslot_inj hhex.choose i v hhex.choose_spec hiv
      have hsc_eq : score t v = 1 + (if i = s then 1 else 0) +
          (univ.filter fun t' : Fin 6 => (⟨t.1, ht⟩ : Fin 6) < t' ∧ (a i).testBit t'.val = true).card := by
        simp only [score, ht, ↓reduceDIte, hhex, hch]
      have hpf := pf_eq_need_sub_one_sub_fut A
        (fun x => if d3 x ≤ 2 then 7 - 2 * d3 x - (if x = vs then 1 else 0) else 0) v (hneed_eq v) t hvt
      rw [if_pos hd3v] at hpf
      have hfut_lt : (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ v ∈ A t').card <
          7 - 2 * d3 v - (if v = vs then 1 else 0) := by
        have h1 : (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ v ∈ A t').card <
            (univ.filter fun t' : Fin 7 => v ∈ A t').card :=
          card_lt_card ((ssubset_iff_of_subset fun t' ht' =>
            mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht').2.2⟩).mpr
            ⟨t, mem_filter.mpr ⟨mem_univ _, hvt⟩, fun h => by have := (mem_filter.mp h).2.1; omega⟩)
        rw [hneed_eq v, if_pos hd3v] at h1; exact h1
      have hfut_eq : (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ v ∈ A t').card =
          (univ.filter fun t' : Fin 6 => (⟨t.1, ht⟩ : Fin 6) < t' ∧ (a i).testBit t'.val = true).card +
          (if v ∈ P \ S 6 then 1 else 0) := by
        have hdisj : Disjoint (univ.filter fun t' : Fin 7 => t'.1 < 6 ∧ t.1 < t'.1 ∧ v ∈ A t')
            (univ.filter fun t' : Fin 7 => t' = 6 ∧ t.1 < t'.1 ∧ v ∈ A t') :=
          disjoint_left.mpr fun t' h1 h2 => by have := (mem_filter.mp h1).2.1; have := (mem_filter.mp h2).2.1; subst this; simp at *
        have hu : (univ.filter fun t' : Fin 7 => t.1 < t'.1 ∧ v ∈ A t') =
            (univ.filter fun t' : Fin 7 => t'.1 < 6 ∧ t.1 < t'.1 ∧ v ∈ A t') ∪
            (univ.filter fun t' : Fin 7 => t' = 6 ∧ t.1 < t'.1 ∧ v ∈ A t') := by
          ext t'; simp only [mem_union, mem_filter, mem_univ, true_and]
          constructor
          · intro h; by_cases ht' : t'.1 < 6
            · exact Or.inl ⟨ht', h⟩
            · exact Or.inr ⟨Fin.ext (by omega), h⟩
          · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
        rw [hu, card_union_of_disjoint hdisj]
        congr 1
        · refine card_bij (fun t' ht' => ⟨t'.1, (mem_filter.mp ht').2.1⟩) ?_ ?_ ?_
          · intro t' ht'; have h := (mem_filter.mp ht').2
            exact mem_filter.mpr ⟨mem_univ _, h.2.1, (hmemA_big t' h.1 i v hiv).mp h.2.2⟩
          · intro t1 _ t2 _ h; exact Fin.ext (Fin.mk.inj h)
          · intro t' ht'; have h := (mem_filter.mp ht').2
            exact ⟨t'.castSucc, mem_filter.mpr ⟨mem_univ _, t'.2, h.1, (hmemA_big t'.castSucc t'.2 i v hiv).mpr h.2⟩, Fin.ext rfl⟩
        · by_cases hv6 : v ∈ P \ S 6
          · rw [if_pos hv6]
            have h1 : (univ.filter fun t' : Fin 7 => t' = 6 ∧ t.1 < t'.1 ∧ v ∈ A t') = {6} := by
              ext t'; simp only [mem_filter, mem_univ, true_and, mem_singleton]
              exact ⟨fun h => h.1, fun h => ⟨h, by subst h; simp; omega, by subst h; simp [A, hv6]⟩⟩
            rw [h1, card_singleton]
          · rw [if_neg hv6]
            have h0 : (univ.filter fun t' : Fin 7 => t' = 6 ∧ t.1 < t'.1 ∧ v ∈ A t') = ∅ := by
              ext t'; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
              rintro ⟨rfl, _, h⟩; exact hv6 (by simpa [A] using h)
            rw [h0, card_empty]
      let r : Fin 6 := ⟨if rev then 5 - t.1 else t.1, by split_ifs <;> omega⟩
      have hcols_t : cols t = (σ r).castSucc := by simp only [cols, ht, ↓reduceDIte, r]
      have hvnotS : v ∉ S (σ r).castSucc := by
        have hfb := (ha_disj i ⟨t.1, ht⟩ hbit).1
        have hbu := hu_bit i v hiv r
        change (u i).testBit r.val = false at hfb
        rw [hbu] at hfb; exact of_decide_eq_false hfb
      have hSc6 : (S (σ r).castSucc).card = 6 := by rw [hScard]; exact if_pos (σ r).2
      have his : (i = s) ↔ (v = vs) :=
        ⟨fun h => Option.some.inj (hiv.symm.trans (h ▸ hvs)), fun h => hslot_inj i s v hiv (h ▸ hvs)⟩
      rw [hcols_t, hsc_eq]
      by_cases hvS6 : v ∈ S 6
      · have hhit := hS6_hit v (mem_inter.mpr ⟨hvS6, hvP⟩) (σ r) hvnotS
        have hlb := avail_lb_hit L hsize hlin hcov hb3 (S (σ r).castSucc) v hvnotS
        dsimp only [d3, L3] at hlb hpf hd3v hhit hfut_lt
        rw [hSc6] at hlb
        have hnot6 : v ∉ P \ S 6 := fun h => (mem_sdiff.mp h).2 hvS6
        rw [if_neg hnot6] at hfut_eq
        simp only [his] at *; split_ifs at * <;> omega
      · have hlb := avail_lb_general L hsize hlin hcov hb3 (S (σ r).castSucc) v hvnotS
        dsimp only [d3, L3] at hlb hpf hd3v hfut_lt
        rw [hSc6] at hlb
        have hin6' : v ∈ P \ S 6 := mem_sdiff.mpr ⟨hvP, hvS6⟩
        rw [if_pos hin6'] at hfut_eq
        simp only [his] at *; split_ifs at * <;> omega
    · have ht6 : t = 6 := Fin.ext (by omega)
      subst ht6
      have hvP : v ∈ P := (mem_sdiff.mp (by simpa [A] using hvt)).1
      have hvnot6 : v ∉ S 6 := (mem_sdiff.mp (by simpa [A] using hvt)).2
      have hd3v : d3 v ≤ 2 := (mem_filter.mp hvP).2
      have hpf := pf_eq_need_sub_one_sub_fut A
        (fun x => if d3 x ≤ 2 then 7 - 2 * d3 x - (if x = vs then 1 else 0) else 0) v (hneed_eq v) 6 hvt
      rw [if_pos hd3v] at hpf
      have hfut0 : (univ.filter fun t' : Fin 7 => (6 : Fin 7).1 < t'.1 ∧ v ∈ A t').card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]; intro t' _ h; have := t'.2; simp at h; omega
      have hlb := avail_lb_hit L hsize hlin hcov hb3 (S 6) v hvnot6
      dsimp only [d3, L3] at hlb hpf hd3v
      have hS6c : (S 6).card = 3 := by rw [hScard]; simp
      rw [hS6c] at hlb
      simp only [cols, score, show ¬ (6 : Fin 7).1 < 6 by decide, ↓reduceDIte, L3]
      split_ifs at * <;> omega
  · intro t b
    by_cases ht : t.1 < 6
    · by_cases hb5 : b < 5
      · have hcard_le : ((A t).filter fun v => score t v ≤ b).card ≤
            (univ.filter fun i : Fin 5 => (a i).testBit t.1 = true ∧
              1 + (if i = s then 1 else 0) +
                (univ.filter fun t' : Fin 6 => (⟨t.1, ht⟩ : Fin 6) < t' ∧ (a i).testBit t'.val = true).card ≤ b).card := by
          refine card_le_card_of_injOn (fun v => if h : ∃ i : Fin 5, slotV i = some v then h.choose else 0) ?_ ?_
          · intro v hv
            have hv1 := (mem_filter.mp (mem_coe.mp hv)).1
            have hv2 := (mem_filter.mp (mem_coe.mp hv)).2
            simp only [A, ht, ↓reduceDIte, mem_filter, mem_univ, true_and] at hv1
            obtain ⟨i, hiv, hbit⟩ := hv1
            have hhex : ∃ j : Fin 5, slotV j = some v := ⟨i, hiv⟩
            have hch : hhex.choose = i := hslot_inj hhex.choose i v hhex.choose_spec hiv
            simp only [hhex, ↓reduceDIte, hch, mem_coe, mem_filter, mem_univ, true_and]
            simp only [score, ht, ↓reduceDIte, hhex, hch] at hv2
            exact ⟨hbit, hv2⟩
          · intro v1 hv1 v2 hv2 heq
            have h1 := (mem_filter.mp (mem_coe.mp hv1)).1
            have h2 := (mem_filter.mp (mem_coe.mp hv2)).1
            simp only [A, ht, ↓reduceDIte, mem_filter, mem_univ, true_and] at h1 h2
            obtain ⟨i1, hi1, _⟩ := h1; obtain ⟨i2, hi2, _⟩ := h2
            have hex1 : ∃ j : Fin 5, slotV j = some v1 := ⟨i1, hi1⟩
            have hex2 : ∃ j : Fin 5, slotV j = some v2 := ⟨i2, hi2⟩
            simp only [hex1, hex2, ↓reduceDIte] at heq
            have hch1 := hex1.choose_spec; have hch2 := hex2.choose_spec
            rw [heq] at hch1; exact Option.some.inj (hch1.symm.trans hch2)
        exact hcard_le.trans (ha_stair ⟨t.1, ht⟩ ⟨b, hb5⟩)
      · have hle5 : ((A t).filter fun v => score t v ≤ b).card ≤ 5 := by
          have hsub : ((A t).filter fun v => score t v ≤ b) ⊆ P := fun v hv => by
            have hv1 := (mem_filter.mp hv).1
            simp only [A, ht, ↓reduceDIte, mem_filter, mem_univ, true_and] at hv1
            obtain ⟨i, hiv, _⟩ := hv1; exact (hslot_mem v).mpr ⟨i, hiv⟩
          have hP5 : P.card ≤ 5 := by
            have := card_le_card_of_injOn (fun v => if h : ∃ i : Fin 5, slotV i = some v then h.choose else 0)
              (fun _ _ => mem_coe.mpr (mem_univ _)) (fun v1 hv1 v2 hv2 heq => by
                have hex1 := (hslot_mem v1).mp (mem_coe.mp hv1)
                have hex2 := (hslot_mem v2).mp (mem_coe.mp hv2)
                simp only [hex1, hex2, ↓reduceDIte] at heq
                have h1 := hex1.choose_spec; rw [heq] at h1
                exact Option.some.inj (h1.symm.trans hex2.choose_spec))
            simpa using this
          exact (card_le_card hsub).trans hP5
        omega
    · have ht6 : t = 6 := Fin.ext (by omega)
      subst ht6
      simpa only [A, score, show ¬ (6 : Fin 7).1 < 6 by decide, ↓reduceDIte] using hA6_stair b

set_option maxHeartbeats 800000 in
private lemma close_from_k6_ok (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (c6 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 6)
    (hc6 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c6 A ≠ c6 B)
    (S6 : Fin 6 → Finset (Fin 13))
    (hS6 : ∀ c v, v ∈ S6 c ↔ ∃ A : ↑(L.filter fun b => 3 ≤ b.card), c6 A = c ∧ v ∈ A.1)
    (hS6card : ∀ c : Fin 6, (S6 c).card = if c.1 = 0 then 9 else 6)
    (σ5 : Equiv.Perm (Fin 5))
    (slotV : Fin 5 → Option (Fin 13))
    (hslot_inj : ∀ i j : Fin 5, ∀ v : Fin 13, slotV i = some v → slotV j = some v → i = j)
    (hslot_mem : ∀ v : Fin 13,
      v ∈ (univ.filter fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2) ↔
      ∃ i : Fin 5, slotV i = some v)
    (df in0 u : Fin 5 → ℕ)
    (hdf_eq : ∀ i : Fin 5, df i = match slotV i with
      | none => 0 | some v => 4 - ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card)
    (hin0_eq : ∀ i : Fin 5, in0 i = match slotV i with
      | none => 0 | some v => if v ∈ S6 0 then 1 else 0)
    (hu_bit : ∀ i : Fin 5, ∀ v : Fin 13, slotV i = some v → ∀ r : Fin 5,
      (u i).testBit r.val = decide (v ∈ S6 (σ5 r).succ))
    (rev : Bool) (t2 : Finset (Fin 5)) (a : Fin 5 → ℕ)
    (ht2_le : t2.card ≤ 2)
    (ha_disj : ∀ i : Fin 5, ∀ t : Fin 6, (a i).testBit t.val = true → 0 < df i ∧
      (if t.val = 0 then in0 i = 0 else (u i).testBit (if rev then 5 - t.val else t.val - 1) = false))
    (ha_cnt : ∀ i : Fin 5, (univ.filter fun t : Fin 6 => (a i).testBit t.val = true).card =
      if 0 < df i then 2 * df i - 2 - (if i ∈ t2 then 1 else 0) else 0)
    (ha_stair : ∀ t : Fin 6, ∀ b : Fin 5, (univ.filter fun i : Fin 5 =>
      (a i).testBit t.val = true ∧
      (let base := 1 + if i ∈ t2 then 1 else 0
       let fut := (univ.filter fun t' : Fin 6 => t < t' ∧ (a i).testBit t'.val = true).card
       (if t.val = 0 then base + fut - 3 else base + fut) ≤ b.val)).card ≤ b.val) :
    False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let d3 : Fin 13 → ℕ := fun v => (L3.filter fun b => v ∈ b).card
  let P := univ.filter fun v : Fin 13 => d3 v ≤ 2
  let cols : Fin 6 → Fin 6 := fun t =>
    if ht : t.1 = 0 then 0 else (σ5 ⟨if rev then 5 - t.1 else t.1 - 1, by split_ifs <;> omega⟩).succ
  have hcols_inj : Function.Injective cols := by
    intro x y hxy
    by_cases hx : x.1 = 0 <;> by_cases hy : y.1 = 0
    · exact Fin.ext (hx.trans hy.symm)
    · simp only [cols, hx, hy, ↓reduceDIte] at hxy; exact absurd hxy.symm (Fin.succ_ne_zero _)
    · simp only [cols, hx, hy, ↓reduceDIte] at hxy; exact absurd hxy (Fin.succ_ne_zero _)
    · simp only [cols, hx, hy, ↓reduceDIte] at hxy
      have h1 := σ5.injective (Fin.succ_injective 5 hxy)
      have h2 := Fin.mk.inj h1
      cases rev <;> simp at h2 <;> exact Fin.ext (by omega)
  let tight2 : Finset (Fin 13) := t2.biUnion fun i => match slotV i with | none => ∅ | some v => {v}
  have htight2_le : tight2.card ≤ 2 := by
    let g : Fin 5 → Finset (Fin 13) := fun i => match slotV i with | none => ∅ | some v => {v}
    calc tight2.card ≤ ∑ i ∈ t2, (g i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ t2, 1 := sum_le_sum fun i _ => by dsimp only [g]; cases slotV i <;> simp
      _ = t2.card := by simp
      _ ≤ 2 := ht2_le
  have hmem_t2 : ∀ (i : Fin 5) (v : Fin 13), slotV i = some v → (v ∈ tight2 ↔ i ∈ t2) := fun i v hiv => by
    simp only [tight2, mem_biUnion]
    constructor
    · rintro ⟨j, hjt, hvj⟩
      cases hj : slotV j with
      | none => rw [hj] at hvj; simp at hvj
      | some w =>
        rw [hj, mem_singleton] at hvj
        rw [hslot_inj i j v hiv (hvj ▸ hj)]; exact hjt
    · intro hit; exact ⟨i, hit, by rw [hiv]; simp⟩
  let A : Fin 6 → Finset (Fin 13) := fun t =>
    univ.filter fun v : Fin 13 => ∃ i : Fin 5, slotV i = some v ∧ (a i).testBit t.1 = true
  let score : Fin 6 → Fin 13 → ℕ := fun t v =>
    if h : ∃ i : Fin 5, slotV i = some v then
      let i := h.choose
      let base := 1 + if i ∈ t2 then 1 else 0
      let fut := (univ.filter fun t' : Fin 6 => t < t' ∧ (a i).testBit t'.val = true).card
      if t.1 = 0 then base + fut - 3 else base + fut
    else 0
  have hmemA : ∀ (t : Fin 6) (i : Fin 5) (v : Fin 13),
      slotV i = some v → (v ∈ A t ↔ (a i).testBit t.1 = true) := fun t i v hiv => by
    simp only [A, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨j, hjv, hbit⟩ => by rw [hslot_inj i j v hiv hjv]; exact hbit, fun h => ⟨i, hiv, h⟩⟩
  have hneed_eq : ∀ v : Fin 13,
      (univ.filter fun t : Fin 6 => v ∈ A t).card =
        if d3 v ≤ 2 then 6 - 2 * d3 v - (if v ∈ tight2 then 1 else 0) else 0 := by
    intro v
    by_cases hvP : v ∈ P
    · obtain ⟨i, hiv⟩ := (hslot_mem v).mp hvP
      have hd3v : d3 v ≤ 2 := (mem_filter.mp hvP).2
      have hdfv : df i = 4 - d3 v := by rw [hdf_eq i, hiv]
      have hfilt : (univ.filter fun t : Fin 6 => v ∈ A t) = univ.filter fun t : Fin 6 => (a i).testBit t.1 = true := by
        ext t; simp only [mem_filter, mem_univ, true_and, hmemA t i v hiv]
      rw [hfilt, ha_cnt i, if_pos (by omega : 0 < df i), if_pos hd3v, hdfv]
      simp only [hmem_t2 i v hiv]
      split_ifs <;> omega
    · have hd3_gt : ¬ d3 v ≤ 2 := fun h => hvP (mem_filter.mpr ⟨mem_univ _, h⟩)
      rw [if_neg hd3_gt, card_eq_zero, filter_eq_empty_iff]
      intro t _ hvt
      simp only [A, mem_filter, mem_univ, true_and] at hvt
      obtain ⟨i, hiv, _⟩ := hvt; exact hvP ((hslot_mem v).mpr ⟨i, hiv⟩)
  refine close_of_k6_exact_sched L hsize hlin hcov hb3 hMcore c6 hc6 S6
    (fun A v hv => (hS6 (c6 A) v).mpr ⟨A, rfl, hv⟩) cols hcols_inj tight2 htight2_le A hneed_eq score ?_ ?_
  · intro t v hvt
    have hvt' := hvt
    simp only [A, mem_filter, mem_univ, true_and] at hvt'
    obtain ⟨i, hiv, hbit⟩ := hvt'
    have hvP : v ∈ P := (hslot_mem v).mpr ⟨i, hiv⟩
    have hd3v : d3 v ≤ 2 := (mem_filter.mp hvP).2
    have hhex : ∃ j : Fin 5, slotV j = some v := ⟨i, hiv⟩
    have hch : hhex.choose = i := hslot_inj hhex.choose i v hhex.choose_spec hiv
    have hpf := pf_eq_need_sub_one_sub_fut A
      (fun x => if d3 x ≤ 2 then 6 - 2 * d3 x - (if x ∈ tight2 then 1 else 0) else 0) v (hneed_eq v) t hvt
    simp only [if_pos hd3v, hmem_t2 i v hiv] at hpf
    have hfut_lt : (univ.filter fun t' : Fin 6 => t.1 < t'.1 ∧ v ∈ A t').card <
        6 - 2 * d3 v - (if i ∈ t2 then 1 else 0) := by
      have h1 : (univ.filter fun t' : Fin 6 => t.1 < t'.1 ∧ v ∈ A t').card <
          (univ.filter fun t' : Fin 6 => v ∈ A t').card :=
        card_lt_card ((ssubset_iff_of_subset fun t' ht' =>
          mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht').2.2⟩).mpr
          ⟨t, mem_filter.mpr ⟨mem_univ _, hvt⟩, fun h => by have := (mem_filter.mp h).2.1; omega⟩)
      rw [hneed_eq v] at h1; simp only [if_pos hd3v, hmem_t2 i v hiv] at h1; exact h1
    have hfut_eq : (univ.filter fun t' : Fin 6 => t.1 < t'.1 ∧ v ∈ A t').card =
        (univ.filter fun t' : Fin 6 => t < t' ∧ (a i).testBit t'.1 = true).card := by
      congr 1; ext t'; simp only [mem_filter, mem_univ, true_and, hmemA t' i v hiv, Fin.lt_def]
    rw [hfut_eq] at hpf hfut_lt
    by_cases ht0 : t.1 = 0
    · have hpast0 : (univ.filter fun t' : Fin 6 => t'.1 < t.1 ∧ v ∈ A t').card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]; intro t' _ h; omega
      have hin00 : in0 i = 0 := by simpa [ht0] using (ha_disj i t hbit).2
      have hvnot0 : v ∉ S6 0 := by
        rw [hin0_eq i, hiv] at hin00; dsimp only at hin00; intro h; rw [if_pos h] at hin00; omega
      have hlb := avail_lb_general L hsize hlin hcov hb3 (S6 0) v hvnot0
      dsimp only [d3, L3] at hlb hpf hd3v hfut_lt
      have hS0 : (S6 0).card = 9 := by rw [hS6card 0]; simp
      rw [hS0] at hlb
      rw [hpast0] at hpf ⊢
      simp only [cols, score, ht0, ↓reduceDIte, ↓reduceIte, hhex, hch]
      split_ifs at * <;> omega
    · let r : Fin 5 := ⟨if rev then 5 - t.1 else t.1 - 1, by split_ifs <;> omega⟩
      have hcols_t : cols t = (σ5 r).succ := by simp only [cols, ht0, ↓reduceDIte, r]
      have hvnotS : v ∉ S6 (σ5 r).succ := by
        have hfb := (ha_disj i t hbit).2
        simp only [ht0, ↓reduceIte] at hfb
        have hbu := hu_bit i v hiv r
        change (u i).testBit r.val = false at hfb
        rw [hbu] at hfb; exact of_decide_eq_false hfb
      have hlb := avail_lb_general L hsize hlin hcov hb3 (S6 (σ5 r).succ) v hvnotS
      dsimp only [d3, L3] at hlb hpf hd3v hfut_lt
      have hSc6 : (S6 (σ5 r).succ).card = 6 := by rw [hS6card]; simp
      rw [hSc6] at hlb
      rw [hcols_t]
      simp only [score, ht0, ↓reduceIte, hhex, ↓reduceDIte, hch]
      split_ifs at * <;> omega
  · intro t b
    by_cases hb5 : b < 5
    · have hcard_le : ((A t).filter fun v => score t v ≤ b).card ≤
          (univ.filter fun i : Fin 5 => (a i).testBit t.1 = true ∧
            (let base := 1 + if i ∈ t2 then 1 else 0
             let fut := (univ.filter fun t' : Fin 6 => t < t' ∧ (a i).testBit t'.1 = true).card
             (if t.1 = 0 then base + fut - 3 else base + fut) ≤ b)).card := by
        refine card_le_card_of_injOn (fun v => if h : ∃ i : Fin 5, slotV i = some v then h.choose else 0) ?_ ?_
        · intro v hv
          have hv1 := (mem_filter.mp (mem_coe.mp hv)).1
          have hv2 := (mem_filter.mp (mem_coe.mp hv)).2
          simp only [A, mem_filter, mem_univ, true_and] at hv1
          obtain ⟨i, hiv, hbit⟩ := hv1
          have hhex : ∃ j : Fin 5, slotV j = some v := ⟨i, hiv⟩
          have hch : hhex.choose = i := hslot_inj hhex.choose i v hhex.choose_spec hiv
          simp only [hhex, ↓reduceDIte, hch, mem_coe, mem_filter, mem_univ, true_and]
          simp only [score, hhex, ↓reduceDIte, hch] at hv2
          exact ⟨hbit, hv2⟩
        · intro v1 hv1 v2 hv2 heq
          have h1 := (mem_filter.mp (mem_coe.mp hv1)).1
          have h2 := (mem_filter.mp (mem_coe.mp hv2)).1
          simp only [A, mem_filter, mem_univ, true_and] at h1 h2
          obtain ⟨i1, hi1, _⟩ := h1; obtain ⟨i2, hi2, _⟩ := h2
          have hex1 : ∃ j : Fin 5, slotV j = some v1 := ⟨i1, hi1⟩
          have hex2 : ∃ j : Fin 5, slotV j = some v2 := ⟨i2, hi2⟩
          simp only [hex1, hex2, ↓reduceDIte] at heq
          have hch1 := hex1.choose_spec; have hch2 := hex2.choose_spec
          rw [heq] at hch1; exact Option.some.inj (hch1.symm.trans hch2)
      exact hcard_le.trans (ha_stair t ⟨b, hb5⟩)
    · have hle5 : ((A t).filter fun v => score t v ≤ b).card ≤ 5 := by
        have hsub : ((A t).filter fun v => score t v ≤ b) ⊆ P := fun v hv => by
          have hv1 := (mem_filter.mp hv).1
          simp only [A, mem_filter, mem_univ, true_and] at hv1
          obtain ⟨i, hiv, _⟩ := hv1; exact (hslot_mem v).mpr ⟨i, hiv⟩
        have hP5 : P.card ≤ 5 := by
          have := card_le_card_of_injOn (fun v => if h : ∃ i : Fin 5, slotV i = some v then h.choose else 0)
            (fun _ _ => mem_coe.mpr (mem_univ _)) (fun v1 hv1 v2 hv2 heq => by
              have hex1 := (hslot_mem v1).mp (mem_coe.mp hv1)
              have hex2 := (hslot_mem v2).mp (mem_coe.mp hv2)
              simp only [hex1, hex2, ↓reduceDIte] at heq
              have h1 := hex1.choose_spec; rw [heq] at h1
              exact Option.some.inj (h1.symm.trans hex2.choose_spec))
          simpa using this
        exact (card_le_card hsub).trans hP5
      omega

set_option maxHeartbeats 1000000 in
private lemma main_branchA (hH1 : H1) (hH3 : H3)
    (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (hL13 : (L.filter fun b => 3 ≤ b.card).card = 13)
    (hd4_ex : ∃ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 4)
    (hd4 : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 4)
    (hn0_le2 : (univ.filter fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 0).card ≤ 2)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (S : Fin 7 → Finset (Fin 13))
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hS : ∀ c v, v ∈ S c ↔ ∃ A : ↑(L.filter fun b => 3 ≤ b.card), c3 A = c ∧ v ∈ A.1)
    (hScard : ∀ c : Fin 7, (S c).card = if c.1 < 6 then 6 else 3)
    (hP_ge1 : 1 ≤ (univ.filter fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2).card)
    (hP_le5 : (univ.filter fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2).card ≤ 5)
    (hall : ∀ c : Fin 6, (S 6 ∩ S c.castSucc).Nonempty) : False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let d3 : Fin 13 → ℕ := fun v => (L3.filter fun b => v ∈ b).card
  let P := univ.filter fun v : Fin 13 => d3 v ≤ 2
  have hP_ge1' : 1 ≤ P.card := hP_ge1
  have hP_le5' : P.card ≤ 5 := hP_le5
  have hdef13 : ∑ v : Fin 13, (4 - d3 v) = 13 := sum_def_eq_13 L hb3 hL13 hd4
  obtain ⟨slotV0, hslot0_inj, hslot0_mem⟩ := embed_P_le5 P hP_le5
  have hS6_card : (S 6).card = 3 := by rw [hScard]; simp
  have hgood := good6_of_all_inter hb3 hd4 c3 hc3 S hS hS6_card hall
  dsimp only at hgood
  obtain ⟨hS6P_le1, hS6_hit⟩ := hgood
  let hit6 : Fin 13 → ℕ := fun v => (((L3.filter fun b => v ∈ b).biUnion fun b => b.erase v) ∩ S 6).card
  by_cases hA0 : P.card = 5 ∧ Disjoint (S 6) P ∧ (∑ v ∈ P, hit6 v) ≤ 1
  · exact hH3 L hsize hlin hcov hb3 hMcore hL13 hd4_ex hd4 hn0_le2
      ⟨c3, S, hc3, hS, hScard, Or.inr hA0⟩
  -- Sort Fin 6 by round weight
  let rwc : Fin 6 → ℕ := fun c =>
    ∑ v ∈ P, if v ∈ S c.castSucc then (if d3 v = 1 then 4 else if d3 v = 2 then 1 else 0) else 0
  obtain ⟨σ, hσ_mono⟩ := exists_monotone_perm 6 rwc
  let df0 : Fin 5 → ℕ := fun i => match slotV0 i with | none => 0 | some v => 4 - d3 v
  let in60 : Fin 5 → ℕ := fun i => match slotV0 i with | none => 0 | some v => if v ∈ S 6 then 1 else 0
  let u0 : Fin 5 → ℕ := fun i => match slotV0 i with
    | none => 0 | some v => mkMask6 (fun r => decide (v ∈ S (σ r).castSucc))
  let code0 : Fin 5 → ℕ := fun i => 128 * df0 i + 64 * in60 i + u0 i
  obtain ⟨π, hπ_anti⟩ := exists_antitone_perm 5 code0
  let slotV : Fin 5 → Option (Fin 13) := fun i => slotV0 (π i)
  let df : Fin 5 → ℕ := fun i => df0 (π i)
  let in6 : Fin 5 → ℕ := fun i => in60 (π i)
  let u : Fin 5 → ℕ := fun i => u0 (π i)
  have hslot_inj : ∀ i j : Fin 5, ∀ v : Fin 13, slotV i = some v → slotV j = some v → i = j :=
    fun i j v hi hj => π.injective (hslot0_inj (π i) (π j) v hi hj)
  have hslot_mem : ∀ v : Fin 13, v ∈ P ↔ ∃ i : Fin 5, slotV i = some v := fun v =>
    (hslot0_mem v).trans ⟨fun ⟨i, hi⟩ => ⟨π.symm i, by simp [slotV, hi]⟩, fun ⟨i, hi⟩ => ⟨π i, hi⟩⟩
  have hu_bit : ∀ i : Fin 5, ∀ v : Fin 13, slotV i = some v → ∀ r : Fin 6,
      (u i).testBit r.val = decide (v ∈ S (σ r).castSucc) := fun i v hiv r => by
    simp only [u, u0, show slotV0 (π i) = some v from hiv, mkMask6_bit]
  have hsum_P : ∀ f : Fin 13 → ℕ, (∑ i : Fin 5, match slotV i with | none => 0 | some v => f v) = ∑ v ∈ P, f v := by
    intro f
    have h1 : (∑ i : Fin 5, match slotV i with | none => 0 | some v => f v) =
        ∑ i ∈ univ.filter (fun i : Fin 5 => (slotV i).isSome), match slotV i with | none => 0 | some v => f v := by
      rw [← sum_filter_add_sum_filter_not univ (fun i : Fin 5 => (slotV i).isSome)]
      have h0 : ∑ i ∈ univ.filter (fun i : Fin 5 => ¬ (slotV i).isSome),
          (match slotV i with | none => 0 | some v => f v) = 0 :=
        sum_eq_zero fun i hi => by
          have hn := (mem_filter.mp hi).2
          cases h : slotV i with | none => rfl | some v => simp [h] at hn
      rw [h0, add_zero]
    rw [h1]
    refine sum_bij (fun i hi => Option.get (slotV i) (mem_filter.mp hi).2) ?_ ?_ ?_ ?_
    · intro i hi; exact (hslot_mem _).mpr ⟨i, (Option.some_get _).symm⟩
    · intro i1 hi1 i2 hi2 heq
      exact hslot_inj i1 i2 _ (Option.some_get _).symm ((Option.some_get _).symm.trans (congrArg some heq.symm))
    · intro v hv; obtain ⟨i, hiv⟩ := (hslot_mem v).mp hv
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, by simp [hiv]⟩, by simp [hiv]⟩
    · intro i hi
      have hs := Option.some_get (mem_filter.mp hi).2
      conv_lhs => rw [← hs]
  have hcard_P : ∀ (Q : Fin 13 → Prop) [DecidablePred Q],
      (univ.filter fun i : Fin 5 => match slotV i with | none => False | some v => Q v).card =
      (P.filter fun v => Q v).card := fun Q _ => by
    have := hsum_P (fun v => if Q v then 1 else 0)
    rw [← card_filter] at this
    rw [← this, card_filter]
    refine sum_congr rfl fun i _ => by cases slotV i <;> simp
  -- Exclude 4 d3=1 in S (σ 5)
  have hno_4d1 : (univ.filter fun i : Fin 5 => df i = 3 ∧ in6 i = 0 ∧ u i = 32).card ≤ 3 := by
    by_contra hgt
    have hge4 : 4 ≤ (univ.filter fun v : Fin 13 => d3 v = 1 ∧ v ∈ S (σ 5).castSucc).card := by
      have h1 : (univ.filter fun i : Fin 5 => df i = 3 ∧ in6 i = 0 ∧ u i = 32).card ≤
          (univ.filter fun v : Fin 13 => d3 v = 1 ∧ v ∈ S (σ 5).castSucc).card := by
        refine card_le_card_of_injOn (fun i => match slotV i with | none => 0 | some v => v) ?_ ?_
        · intro i hi
          have h := (mem_filter.mp (mem_coe.mp hi)).2
          cases hv : slotV i with
          | none => simp [df, df0, show slotV0 (π i) = none from hv] at h
          | some v =>
            have hvP : v ∈ P := (hslot_mem v).mpr ⟨i, hv⟩
            have hd3v : d3 v ≤ 2 := (mem_filter.mp hvP).2
            have hdf3 : 4 - d3 v = 3 := by simpa [df, df0, show slotV0 (π i) = some v from hv] using h.1
            have hbit5 : (u i).testBit (5 : Fin 6).val = true := by rw [h.2.2]; decide
            rw [hu_bit i v hv 5] at hbit5
            simp only [hv]; exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, by omega, of_decide_eq_true hbit5⟩)
        · intro i1 hi1 i2 hi2 heq
          have h1 := (mem_filter.mp (mem_coe.mp hi1)).2
          have h2 := (mem_filter.mp (mem_coe.mp hi2)).2
          cases hv1 : slotV i1 with
          | none => simp [df, df0, show slotV0 (π i1) = none from hv1] at h1
          | some v1 =>
            cases hv2 : slotV i2 with
            | none => simp [df, df0, show slotV0 (π i2) = none from hv2] at h2
            | some v2 =>
              simp only [hv1, hv2] at heq
              exact hslot_inj i1 i2 v1 hv1 (heq ▸ hv2)
      omega
    have hle4 : (univ.filter fun v : Fin 13 => d3 v = 1 ∧ v ∈ S (σ 5).castSucc).card ≤ 4 := by
      have h1 : 3 * (univ.filter fun v : Fin 13 => d3 v = 1 ∧ v ∈ S (σ 5).castSucc).card ≤
          ∑ v ∈ univ.filter (fun v : Fin 13 => d3 v = 1 ∧ v ∈ S (σ 5).castSucc), (4 - d3 v) := by
        calc _ = ∑ _v ∈ _, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ _ := sum_le_sum fun v hv => by have := (mem_filter.mp hv).2.1; omega
      have h2 := sum_le_sum_of_subset (f := fun v => 4 - d3 v) (subset_univ (univ.filter fun v : Fin 13 => d3 v = 1 ∧ v ∈ S (σ 5).castSucc))
      omega
    exact close_4d1_same_color L hsize hlin hcov hb3 hMcore hL13 hd4 c3 hc3 S hS hScard (σ 5) (by change (univ.filter fun v : Fin 13 => d3 v = 1 ∧ v ∈ S (σ 5).castSucc).card = 4; omega)
  -- Exclude 5 slots with df=2, in6=0, u=48 (impossible since |S (σ 4) ∩ S (σ 5)| ≤ 4)
  have hno_5d2 : (univ.filter fun i : Fin 5 => df i = 2 ∧ in6 i = 0 ∧ u i = 48).card ≤ 4 := by
    by_contra hgt
    have h5 : (univ.filter fun i : Fin 5 => df i = 2 ∧ in6 i = 0 ∧ u i = 48).card ≤ (S (σ 4).castSucc ∩ S (σ 5).castSucc).card := by
      refine card_le_card_of_injOn (fun i => match slotV i with | none => 0 | some v => v) ?_ ?_
      · intro i hi
        have h := (mem_filter.mp (mem_coe.mp hi)).2
        cases hv : slotV i with
        | none => simp [df, df0, show slotV0 (π i) = none from hv] at h
        | some v =>
          have hb4 : (u i).testBit (4 : Fin 6).val = true := by rw [h.2.2]; decide
          have hb5 : (u i).testBit (5 : Fin 6).val = true := by rw [h.2.2]; decide
          rw [hu_bit i v hv 4] at hb4; rw [hu_bit i v hv 5] at hb5
          simp only [hv]; exact mem_coe.mpr (mem_inter.mpr ⟨of_decide_eq_true hb4, of_decide_eq_true hb5⟩)
      · intro i1 hi1 i2 hi2 heq
        have h1 := (mem_filter.mp (mem_coe.mp hi1)).2
        have h2 := (mem_filter.mp (mem_coe.mp hi2)).2
        cases hv1 : slotV i1 with
        | none => simp [df, df0, show slotV0 (π i1) = none from hv1] at h1
        | some v1 =>
          cases hv2 : slotV i2 with
          | none => simp [df, df0, show slotV0 (π i2) = none from hv2] at h2
          | some v2 =>
            simp only [hv1, hv2] at heq; exact hslot_inj i1 i2 v1 hv1 (heq ▸ hv2)
    have hne45 : (σ 4).castSucc ≠ (σ 5).castSucc := fun h => by
      have := σ.injective (Fin.castSucc_injective 6 h); simp at this
    have hle4 := inter_big_card_le_4 hlin hb3 c3 hc3 S hS hne45
      (by rw [hScard]; exact if_pos (σ 4).2) (by rw [hScard]; exact if_pos (σ 5).2)
    omega
  -- Call hH1
  have hH1_res := hH1 df in6 u
    (fun i j hij => hπ_anti i j hij)
    (fun i => by
      cases hv : slotV i with
      | none =>
        left; simp [df, df0, in6, in60, u, u0, show slotV0 (π i) = none from hv]
      | some v =>
        right
        have hvP : v ∈ P := (hslot_mem v).mpr ⟨i, hv⟩
        have hd3v : d3 v ≤ 2 := (mem_filter.mp hvP).2
        have hdfv : df i = 4 - d3 v := by simp [df, df0, show slotV0 (π i) = some v from hv]
        have hin6v : in6 i = if v ∈ S 6 then 1 else 0 := by simp [in6, in60, show slotV0 (π i) = some v from hv]
        have huv : u i = mkMask6 (fun r => decide (v ∈ S (σ r).castSucc)) := by
          simp [u, u0, show slotV0 (π i) = some v from hv]
        refine ⟨by omega, by rw [hin6v]; split_ifs <;> omega, fun h4 => ?_, by rw [huv]; exact mkMask6_lt _, ?_⟩
        · have hd0 : d3 v = 0 := by omega
          have hvnot6 : v ∉ S 6 := fun hv6 => by
            obtain ⟨A, _, hvA⟩ := (hS 6 v).mp hv6
            have hpos : 0 < d3 v := card_pos.mpr ⟨A.1, mem_filter.mpr ⟨A.2, hvA⟩⟩
            omega
          rw [hin6v, if_neg hvnot6]
        · have hpop : (univ.filter fun t : Fin 6 => (u i).testBit t.val = true).card =
              (univ.filter fun c : Fin 6 => v ∈ S c.castSucc).card := by
            refine card_bij (fun t _ => σ t) ?_ ?_ ?_
            · intro t ht; have hb := (mem_filter.mp ht).2
              rw [hu_bit i v hv t] at hb; exact mem_filter.mpr ⟨mem_univ _, of_decide_eq_true hb⟩
            · intro _ _ _ _ h; exact σ.injective h
            · intro c hc; refine ⟨σ.symm c, mem_filter.mpr ⟨mem_univ _, ?_⟩, σ.apply_symm_apply c⟩
              rw [hu_bit i v hv (σ.symm c), σ.apply_symm_apply c]
              exact decide_eq_true (mem_filter.mp hc).2
          have htot := colors_of_v_card c3 hc3 S hS v
          have hsp : (univ.filter fun c : Fin 6 => v ∈ S c.castSucc).card + (if v ∈ S 6 then 1 else 0) =
              (univ.filter fun c : Fin 7 => v ∈ S c).card := by
            have hdisj : Disjoint (univ.filter fun c : Fin 7 => c.1 < 6 ∧ v ∈ S c)
                (univ.filter fun c : Fin 7 => c = 6 ∧ v ∈ S c) :=
              disjoint_left.mpr fun c h1 h2 => by have := (mem_filter.mp h1).2.1; have := (mem_filter.mp h2).2.1; subst this; simp at *
            have hu : (univ.filter fun c : Fin 7 => v ∈ S c) =
                (univ.filter fun c : Fin 7 => c.1 < 6 ∧ v ∈ S c) ∪
                (univ.filter fun c : Fin 7 => c = 6 ∧ v ∈ S c) := by
              ext c; simp only [mem_union, mem_filter, mem_univ, true_and]
              constructor
              · intro h; by_cases hc : c.1 < 6; exact Or.inl ⟨hc, h⟩; exact Or.inr ⟨Fin.ext (by omega), h⟩
              · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
            rw [hu, card_union_of_disjoint hdisj]; congr 1
            · refine card_bij (fun c _ => c.castSucc) ?_ ?_ ?_
              · intro c hc; exact mem_filter.mpr ⟨mem_univ _, c.2, (mem_filter.mp hc).2⟩
              · intro _ _ _ _ h; exact Fin.castSucc_injective 6 h
              · intro c hc; exact ⟨⟨c.1, (mem_filter.mp hc).2.1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2.2⟩, Fin.ext rfl⟩
            · by_cases hv6 : v ∈ S 6
              · rw [if_pos hv6]; symm; rw [card_eq_one]; exact ⟨6, by ext c; simp only [mem_filter, mem_univ, true_and, mem_singleton]; exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hv6⟩⟩⟩
              · rw [if_neg hv6]; symm; rw [card_eq_zero, filter_eq_empty_iff]; rintro c _ ⟨rfl, h⟩; exact hv6 h
          rw [hpop]; change _ = d3 v at htot; omega)
    (by
      have hsum_eq : ∑ i : Fin 5, df i = ∑ v ∈ P, (4 - d3 v) := hsum_P (fun v => 4 - d3 v)
      rw [hsum_eq]
      constructor
      · obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < P.card)
        have h1 : 2 ≤ 4 - d3 v := by have := (mem_filter.mp hv).2; omega
        have h2 := single_le_sum (f := fun x => 4 - d3 x) (fun _ _ => Nat.zero_le _) hv
        omega
      · exact (sum_le_sum_of_subset (subset_univ P)).trans (le_of_eq hdef13))
    (by
      have h1 : (univ.filter fun i : Fin 5 => df i = 4).card = (P.filter fun v => d3 v = 0).card := by
        rw [← hcard_P (fun v => d3 v = 0)]; congr 1; ext i
        simp only [mem_filter, mem_univ, true_and, df, df0]
        cases hv : slotV i with
        | none => simp [show slotV0 (π i) = none from hv]
        | some v =>
          have hd := (mem_filter.mp ((hslot_mem v).mpr ⟨i, hv⟩)).2
          simp [show slotV0 (π i) = some v from hv]; omega
      rw [h1]
      exact (card_le_card (fun v hv => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩)).trans hn0_le2)
    (by
      have h1 : (univ.filter fun i : Fin 5 => in6 i = 1).card = (S 6 ∩ P).card := by
        have h2 := hcard_P (fun v => v ∈ S 6)
        have heq : (P.filter fun v => v ∈ S 6) = S 6 ∩ P := by ext x; simp [and_comm]
        rw [← heq, ← h2]; congr 1; ext i
        simp only [mem_filter, mem_univ, true_and, in6, in60]
        cases hv : slotV i with
        | none => simp [show slotV0 (π i) = none from hv]
        | some v => simp [show slotV0 (π i) = some v from hv]
      rw [h1]; exact hS6P_le1)
    (fun r => by
      have hrw : ∀ t : Fin 6,
          (∑ i : Fin 5, if (u i).testBit t.val = true then (if df i = 3 then 4 else if df i = 2 then 1 else 0) else 0) =
          rwc (σ t) := fun t => by
        dsimp only [rwc]
        rw [← hsum_P (fun v => if v ∈ S (σ t).castSucc then (if d3 v = 1 then 4 else if d3 v = 2 then 1 else 0) else 0)]
        refine sum_congr rfl fun i _ => ?_
        cases hv : slotV i with
        | none => simp [u, u0, df, df0, show slotV0 (π i) = none from hv]
        | some v =>
          have hd := (mem_filter.mp ((hslot_mem v).mpr ⟨i, hv⟩)).2
          rw [hu_bit i v hv t]
          simp only [decide_eq_true_eq, df, df0, show slotV0 (π i) = some v from hv]
          split_ifs <;> omega
      simpa only [Fin.val_castSucc, Fin.val_succ] using
        (hrw r.castSucc).symm ▸ (hrw r.succ).symm ▸ hσ_mono r.castSucc r.succ (Fin.castSucc_le_succ r))
    hno_4d1 hno_5d2
  -- Count of slots with 0 < df i ∧ in6 i = 0 equals (P \ S 6).card
  have hcnt_not6 : (univ.filter fun i : Fin 5 => 0 < df i ∧ in6 i = 0).card = (P \ S 6).card := by
    have h2 := hcard_P (fun v => v ∉ S 6)
    have heq : (P.filter fun v => v ∉ S 6) = P \ S 6 := by ext x; simp [mem_sdiff]
    rw [← heq, ← h2]; congr 1; ext i
    simp only [mem_filter, mem_univ, true_and, df, df0, in6, in60]
    cases hv : slotV i with
    | none => simp [show slotV0 (π i) = none from hv]
    | some v =>
      have hd := (mem_filter.mp ((hslot_mem v).mpr ⟨i, hv⟩)).2
      simp [show slotV0 (π i) = some v from hv]; omega
  dsimp only at hH1_res
  by_cases hM1 : (univ.filter fun i : Fin 5 => 0 < df i ∧ in6 i = 0).card ≤ 4
  · rw [if_pos hM1] at hH1_res
    obtain ⟨s, hs_pos, hs_in6, rev, a, ha_disj, ha_cnt, ha_stair⟩ := hH1_res
    cases hvs : slotV s with
    | none => simp [df, df0, show slotV0 (π s) = none from hvs] at hs_pos
    | some vs =>
      refine close_from_k7_ok L hsize hlin hcov hb3 hMcore c3 hc3 S hS hScard hS6_hit σ slotV hslot_inj
        hslot_mem df in6 u (fun i => rfl) (fun i => rfl) hu_bit s vs hvs rev a ha_disj ha_cnt ha_stair ?_
      intro b
      have hPnot6_le4 : (P \ S 6).card ≤ 4 := by rw [← hcnt_not6]; exact hM1
      by_cases hb3' : b < 3
      · have h0 : ((P \ S 6).filter fun v => 3 + (if v = vs then 1 else 0) + hit6 v ≤ b) = ∅ := by
          rw [filter_eq_empty_iff]; intro v _; omega
        rw [h0, card_empty]; omega
      · by_cases hb4 : 4 ≤ b
        · exact (card_le_card (filter_subset _ _)).trans (by change (P \ S 6).card ≤ b; omega)
        · have hb_eq3 : b = 3 := by omega
          subst hb_eq3
          by_cases h4 : (P \ S 6).card = 4
          · have hin6s0 : in6 s = 0 := hs_in6 (by omega)
            have hvs_not6 : vs ∉ S 6 := by
              simp only [in6, in60, show slotV0 (π s) = some vs from hvs] at hin6s0
              intro h; rw [if_pos h] at hin6s0; omega
            have hvs_mem : vs ∈ P \ S 6 := mem_sdiff.mpr ⟨(hslot_mem vs).mpr ⟨s, hvs⟩, hvs_not6⟩
            have hsub : ((P \ S 6).filter fun v => 3 + (if v = vs then 1 else 0) + hit6 v ≤ 3) ⊆ (P \ S 6).erase vs :=
              fun v hv => mem_erase.mpr ⟨fun h => by have := (mem_filter.mp hv).2; subst h; simp at this; omega, (mem_filter.mp hv).1⟩
            exact (card_le_card hsub).trans (by rw [card_erase_of_mem hvs_mem, h4])
          · exact (card_le_card (filter_subset _ _)).trans (by change (P \ S 6).card ≤ 3; omega)
  · -- (P \ S 6).card = 5, so P.card = 5 and Disjoint (S 6) P
    rw [if_neg hM1] at hH1_res
    have hPnot6_5 : (P \ S 6).card = 5 := by
      have := card_le_card (sdiff_subset (s := P) (t := S 6)); omega
    have hP5 : P.card = 5 := by have := card_le_card (sdiff_subset (s := P) (t := S 6)); omega
    have hdisj6 : Disjoint (S 6) P := by
      have hsp := card_sdiff_add_card_inter P (S 6)
      have h0 : (P ∩ S 6).card = 0 := by omega
      exact disjoint_iff_inter_eq_empty.mpr (by rw [inter_comm]; exact card_eq_zero.mp h0)
    have hP_sdiff : P \ S 6 = P := sdiff_eq_left.mpr hdisj6.symm
    have hslot_some : ∀ i : Fin 5, ∃ v : Fin 13, slotV i = some v := fun i => by
      by_contra hnone
      have hni : slotV i = none := by cases h : slotV i with | none => rfl | some v => exact absurd ⟨v, h⟩ hnone
      have hle4 : P.card ≤ 4 := by
        have := card_le_card_of_injOn (fun v => if h : ∃ j : Fin 5, slotV j = some v then h.choose else 0)
          (fun v hv => by
            have hex := (hslot_mem v).mp (mem_coe.mp hv)
            simp only [hex, ↓reduceDIte, mem_coe]
            exact mem_erase.mpr ⟨fun h => by have := hex.choose_spec; rw [h, hni] at this; simp at this, mem_univ _⟩)
          (fun v1 hv1 v2 hv2 heq => by
            have hex1 := (hslot_mem v1).mp (mem_coe.mp hv1)
            have hex2 := (hslot_mem v2).mp (mem_coe.mp hv2)
            simp only [hex1, hex2, ↓reduceDIte] at heq
            have h1 := hex1.choose_spec; rw [heq] at h1
            exact Option.some.inj (h1.symm.trans hex2.choose_spec))
        rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] at this; exact this
      omega
    -- Helper for A 6 staircase when ∃ vs, vu ∈ P, vs ≠ vu, and one has score ≥ 5, the other ≥ 4
    have hstair_pair : ∀ vs vu : Fin 13, vs ∈ P → vu ∈ P → vs ≠ vu →
        ((5 ≤ 3 + 1 + hit6 vs ∧ 4 ≤ 3 + hit6 vu) ∨ (4 ≤ 3 + 1 + hit6 vs ∧ 5 ≤ 3 + hit6 vu)) →
        ∀ b : ℕ, ((P \ S 6).filter fun v => 3 + (if v = vs then 1 else 0) + hit6 v ≤ b).card ≤ b := by
      intro vs vu hvsP hvuP hne hscores b
      rw [hP_sdiff]
      by_cases hb3' : b < 3
      · have h0 : (P.filter fun v => 3 + (if v = vs then 1 else 0) + hit6 v ≤ b) = ∅ := by
          rw [filter_eq_empty_iff]; intro v _; omega
        rw [h0, card_empty]; omega
      · by_cases hb5 : 5 ≤ b
        · exact (card_le_card (filter_subset _ _)).trans (by omega)
        · by_cases hb3eq : b = 3
          · subst hb3eq
            have hsub : (P.filter fun v => 3 + (if v = vs then 1 else 0) + hit6 v ≤ 3) ⊆ P \ {vs, vu} := by
              intro v hv; refine mem_sdiff.mpr ⟨(mem_filter.mp hv).1, ?_⟩
              simp only [mem_insert, mem_singleton, not_or]
              have h2 := (mem_filter.mp hv).2
              exact ⟨fun h => by subst h; simp at h2; omega, fun h => by subst h; simp [hne.symm] at h2; rcases hscores with ⟨_, ha⟩ | ⟨_, ha⟩ <;> omega⟩
            have hcard_sdiff : (P \ {vs, vu}).card = 3 := by
              have h1 := card_sdiff_add_card_eq_card (insert_subset hvsP (singleton_subset_iff.mpr hvuP))
              rw [card_pair hne, hP5] at h1; omega
            exact (card_le_card hsub).trans (le_of_eq hcard_sdiff)
          · have hb4eq : b = 4 := by omega
            subst hb4eq
            rcases hscores with ⟨hs5, _⟩ | ⟨_, hu5⟩
            · have hsub : (P.filter fun v => 3 + (if v = vs then 1 else 0) + hit6 v ≤ 4) ⊆ P.erase vs :=
                fun v hv => mem_erase.mpr ⟨fun h => by have := (mem_filter.mp hv).2; subst h; simp at this; omega, (mem_filter.mp hv).1⟩
              exact (card_le_card hsub).trans (by rw [card_erase_of_mem hvsP, hP5])
            · have hsub : (P.filter fun v => 3 + (if v = vs then 1 else 0) + hit6 v ≤ 4) ⊆ P.erase vu :=
                fun v hv => mem_erase.mpr ⟨fun h => by have := (mem_filter.mp hv).2; subst h; simp [hne.symm] at this; omega, (mem_filter.mp hv).1⟩
              exact (card_le_card hsub).trans (by rw [card_erase_of_mem hvuP, hP5])
    by_cases hM2a : (univ.filter fun i : Fin 5 => df i = 3).card = 3
    · -- Mode 2a: 3 slots with df=3 (d3=1) and 2 slots with df=2 (d3=2) => all x ∉ P have d3=4 => ∑ hit6 ≥ 3
      rw [if_pos hM2a] at hH1_res
      have hP_sum13 : ∑ v ∈ P, (4 - d3 v) = 13 := by
        have h1 : (P.filter fun v => d3 v = 1).card = 3 := by
          rw [← hcard_P (fun v => d3 v = 1)]
          have heq : (univ.filter fun i : Fin 5 => df i = 3) =
              univ.filter fun i : Fin 5 => match slotV i with | none => False | some v => d3 v = 1 := by
            ext i; simp only [mem_filter, mem_univ, true_and, df, df0]
            cases hv : slotV i with
            | none => simp [show slotV0 (π i) = none from hv]
            | some v =>
              have hd := (mem_filter.mp ((hslot_mem v).mpr ⟨i, hv⟩)).2
              simp [show slotV0 (π i) = some v from hv]; omega
          rw [← heq]; exact hM2a
        have h2 : 13 ≤ ∑ v ∈ P, (4 - d3 v) := by
          have hu : P = (P.filter fun v => d3 v = 1) ∪ (P \ (P.filter fun v => d3 v = 1)) :=
            (union_sdiff_of_subset (filter_subset _ _)).symm
          have hrem_card : (P \ (P.filter fun v => d3 v = 1)).card = 2 := by
            have := card_sdiff_add_card_eq_card (filter_subset (fun v => d3 v = 1) P); omega
          conv_rhs => rw [hu]
          rw [sum_union disjoint_sdiff_self_right]
          have ha : ∑ v ∈ P.filter fun v => d3 v = 1, (4 - d3 v) = 9 := by
            calc _ = ∑ _v ∈ _, 3 := sum_congr rfl fun v hv => by have := (mem_filter.mp hv).2; omega
              _ = 9 := by rw [sum_const, smul_eq_mul, h1]
          have hb : 4 ≤ ∑ v ∈ P \ (P.filter fun v => d3 v = 1), (4 - d3 v) := by
            calc 4 = ∑ _v ∈ P \ (P.filter fun v => d3 v = 1), 2 := by rw [sum_const, smul_eq_mul, hrem_card]
              _ ≤ _ := sum_le_sum fun v hv => by have := (mem_filter.mp (mem_sdiff.mp hv).1).2; omega
          omega
        have h3 : ∑ v ∈ P, (4 - d3 v) ≤ 13 := (sum_le_sum_of_subset (subset_univ P)).trans (le_of_eq hdef13)
        omega
      have hout_d4 : ∀ x : Fin 13, x ∉ P → d3 x = 4 := by
        intro x hx
        have h0 : ∑ v ∈ univ \ P, (4 - d3 v) = 0 := by
          have hsp : ∑ v ∈ P, (4 - d3 v) + ∑ v ∈ univ \ P, (4 - d3 v) = ∑ v : Fin 13, (4 - d3 v) := by
            rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset (subset_univ P)]
          omega
        have hx0 := (sum_eq_zero_iff.mp h0) x (mem_sdiff.mpr ⟨mem_univ _, hx⟩)
        have h4 : d3 x ≤ 4 := hd4 x; omega
      have hhit_ge3 : 3 ≤ ∑ v ∈ P, hit6 v := by
        rw [hit_sum_symm L3 P (S 6)]
        calc 3 = ∑ _x ∈ S 6, 1 := by rw [sum_const, smul_eq_mul, hS6_card]
          _ ≤ ∑ x ∈ S 6, (((L3.filter fun b => x ∈ b).biUnion fun b => b.erase x) ∩ P).card :=
              sum_le_sum fun x hx => by
                let N3x := (L3.filter fun b => x ∈ b).biUnion fun b => b.erase x
                have hxnotP : x ∉ P := disjoint_left.mp hdisj6 hx
                have hd3x : d3 x = 4 := hout_d4 x hxnotP
                have hN8 : N3x.card = 8 := by rw [N3_card_eq L hlin hb3 x]; change 2 * d3 x = 8; omega
                have hxnotN : x ∉ N3x := by simp [N3x]
                have hsub : N3x \ P ⊆ (univ \ P).erase x := fun y hy =>
                  mem_erase.mpr ⟨fun h => hxnotN (h ▸ (mem_sdiff.mp hy).1),
                    mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hy).2⟩⟩
                have hle7 : (N3x \ P).card ≤ 7 := by
                  have h1 := card_le_card hsub
                  have h2 : ((univ \ P).erase x).card = 7 := by
                    have h3 := card_sdiff_add_card_eq_card (subset_univ P)
                    rw [card_univ, Fintype.card_fin, hP5] at h3
                    rw [card_erase_of_mem (mem_sdiff.mpr ⟨mem_univ _, hxnotP⟩)]; omega
                  omega
                have hsp := card_sdiff_add_card_inter N3x P; change 1 ≤ (N3x ∩ P).card; omega
      by_cases hex_d1_hit : ∃ i : Fin 5, df i = 3 ∧ 1 ≤ match slotV i with | none => 0 | some v => hit6 v
      · obtain ⟨s, hs3, hshit⟩ := hex_d1_hit
        obtain ⟨vs, hvs⟩ := hslot_some s
        rw [hvs] at hshit; dsimp only at hshit
        have hvsP : vs ∈ P := (hslot_mem vs).mpr ⟨s, hvs⟩
        have hd1vs : d3 vs = 1 := by
          have hd := (mem_filter.mp hvsP).2
          have : 4 - d3 vs = 3 := by simpa [df, df0, show slotV0 (π s) = some vs from hvs] using hs3
          omega
        have hhit_le2 : hit6 vs ≤ 2 := by
          have h1 := card_le_card (inter_subset_left (s₁ := (L3.filter fun b => vs ∈ b).biUnion fun b => b.erase vs) (s₂ := S 6))
          have hN2 := N3_card_eq L hlin hb3 vs; dsimp only at hN2
          change ((L3.filter fun b => vs ∈ b).biUnion fun b => b.erase vs).card = 2 * d3 vs at hN2
          change (((L3.filter fun b => vs ∈ b).biUnion fun b => b.erase vs) ∩ S 6).card ≤ 2; omega
        have hrem_pos : 1 ≤ ∑ v ∈ P.erase vs, hit6 v := by
          have := add_sum_erase P hit6 hvsP; omega
        obtain ⟨vu, hvu_er, hvuhit⟩ : ∃ vu ∈ P.erase vs, 1 ≤ hit6 vu := by
          by_contra hno; push Not at hno
          have h0 : ∑ v ∈ P.erase vs, hit6 v = 0 := sum_eq_zero fun v hv => by have := hno v hv; omega
          omega
        obtain ⟨rev, a, ha_disj, ha_cnt, ha_stair⟩ := hH1_res s hs3
        exact close_from_k7_ok L hsize hlin hcov hb3 hMcore c3 hc3 S hS hScard hS6_hit σ slotV hslot_inj
          hslot_mem df in6 u (fun i => rfl) (fun i => rfl) hu_bit s vs hvs rev a ha_disj ha_cnt ha_stair
          (hstair_pair vs vu hvsP (mem_erase.mp hvu_er).2 (mem_erase.mp hvu_er).1.symm (Or.inl ⟨by omega, by omega⟩))
      · push Not at hex_d1_hit
        -- All df=3 slots have hit6 = 0, so the 2 non-df=3 vertices in P have sum hit6 ≥ 3 ⇒ ∃ vu with hit6 ≥ 2!
        have hQ2_card : (P.filter fun v => d3 v ≠ 1).card = 2 := by
          have h1 : (P.filter fun v => d3 v = 1).card = 3 := by
            rw [← hcard_P (fun v => d3 v = 1)]
            have heq : (univ.filter fun i : Fin 5 => df i = 3) =
                univ.filter fun i : Fin 5 => match slotV i with | none => False | some v => d3 v = 1 := by
              ext i; simp only [mem_filter, mem_univ, true_and, df, df0]
              cases hv : slotV i with
              | none => simp [show slotV0 (π i) = none from hv]
              | some v =>
                have hd := (mem_filter.mp ((hslot_mem v).mpr ⟨i, hv⟩)).2
                simp [show slotV0 (π i) = some v from hv]; omega
            rw [← heq]; exact hM2a
          have hsp := card_filter_add_card_filter_not (s := P) (fun v => d3 v = 1)
          change (P.filter fun v => d3 v = 1).card + (P.filter fun v => d3 v ≠ 1).card = P.card at hsp; omega
        have hQ2_sum : 3 ≤ ∑ v ∈ P.filter fun v => d3 v ≠ 1, hit6 v := by
          have hsp := sum_filter_add_sum_filter_not P (fun v => d3 v = 1) hit6
          have h0 : ∑ v ∈ P.filter fun v => d3 v = 1, hit6 v = 0 := sum_eq_zero fun v hv => by
            obtain ⟨i, hiv⟩ := (hslot_mem v).mp (mem_filter.mp hv).1
            have hd1 := (mem_filter.mp hv).2
            have h3 : df i = 3 := by simp [df, df0, show slotV0 (π i) = some v from hiv, hd1]
            have hlt := hex_d1_hit i h3; rw [hiv] at hlt; dsimp only at hlt; omega
          change (∑ v ∈ P.filter fun v => d3 v = 1, hit6 v) + (∑ v ∈ P.filter fun v => d3 v ≠ 1, hit6 v) = ∑ v ∈ P, hit6 v at hsp; omega
        obtain ⟨vu, hvuQ2, hvuhit2⟩ : ∃ vu ∈ P.filter fun v => d3 v ≠ 1, 2 ≤ hit6 vu := by
          by_contra hno; push Not at hno
          have hle2 : ∑ v ∈ P.filter fun v => d3 v ≠ 1, hit6 v ≤ 2 := by
            calc _ ≤ ∑ _v ∈ P.filter fun v => d3 v ≠ 1, 1 := sum_le_sum fun v hv => by have := hno v hv; omega
              _ = 2 := by rw [sum_const, smul_eq_mul, hQ2_card]
          omega
        obtain ⟨s, hs_mem⟩ := card_pos.mp (by omega : 0 < (univ.filter fun i : Fin 5 => df i = 3).card)
        have hs3 : df s = 3 := (mem_filter.mp hs_mem).2
        obtain ⟨vs, hvs⟩ := hslot_some s
        have hvsP : vs ∈ P := (hslot_mem vs).mpr ⟨s, hvs⟩
        have hd1vs : d3 vs = 1 := by
          have hd := (mem_filter.mp hvsP).2
          have : 4 - d3 vs = 3 := by simpa [df, df0, show slotV0 (π s) = some vs from hvs] using hs3
          omega
        have hne : vs ≠ vu := fun h => (mem_filter.mp hvuQ2).2 (h ▸ hd1vs)
        obtain ⟨rev, a, ha_disj, ha_cnt, ha_stair⟩ := hH1_res s hs3
        exact close_from_k7_ok L hsize hlin hcov hb3 hMcore c3 hc3 S hS hScard hS6_hit σ slotV hslot_inj
          hslot_mem df in6 u (fun i => rfl) (fun i => rfl) hu_bit s vs hvs rev a ha_disj ha_cnt ha_stair
          (hstair_pair vs vu hvsP (mem_filter.mp hvuQ2).1 hne (Or.inr ⟨by omega, by omega⟩))
    · -- Mode 2b: ∑ v ∈ P, hit6 v ≥ 2 and ∃ sbad, ∀ s ≠ sbad, ok s
      rw [if_neg hM2a] at hH1_res
      obtain ⟨sbad, hsbad⟩ := hH1_res
      have hsum_ge2 : 2 ≤ ∑ v ∈ P, hit6 v := by
        by_contra hlt; exact hA0 ⟨hP5, hdisj6, by omega⟩
      by_cases hex2 : ∃ vu ∈ P, 2 ≤ hit6 vu
      · obtain ⟨vu, hvuP, hvu2⟩ := hex2
        obtain ⟨iu, hiu⟩ := (hslot_mem vu).mp hvuP
        have hrem : 0 < ((univ : Finset (Fin 5)) \ {sbad, iu}).card := by
          have h1 := card_sdiff_add_card_eq_card (subset_univ ({sbad, iu} : Finset (Fin 5)))
          have h2 : ({sbad, iu} : Finset (Fin 5)).card ≤ 2 := card_le_two
          rw [card_univ, Fintype.card_fin] at h1; omega
        obtain ⟨s, hs_mem⟩ := card_pos.mp hrem
        have hs_ne : s ≠ sbad ∧ s ≠ iu := by
          have h := (mem_sdiff.mp hs_mem).2; simp only [mem_insert, mem_singleton, not_or] at h; exact h
        obtain ⟨vs, hvs⟩ := hslot_some s
        have hvsP : vs ∈ P := (hslot_mem vs).mpr ⟨s, hvs⟩
        have hne : vs ≠ vu := fun h => hs_ne.2 (hslot_inj s iu vs hvs (h ▸ hiu))
        obtain ⟨rev, a, ha_disj, ha_cnt, ha_stair⟩ := hsbad s hs_ne.1
        exact close_from_k7_ok L hsize hlin hcov hb3 hMcore c3 hc3 S hS hScard hS6_hit σ slotV hslot_inj
          hslot_mem df in6 u (fun i => rfl) (fun i => rfl) hu_bit s vs hvs rev a ha_disj ha_cnt ha_stair
          (hstair_pair vs vu hvsP hvuP hne (Or.inr ⟨by omega, by omega⟩))
      · push Not at hex2
        have hge2_cnt : 2 ≤ (P.filter fun v => 1 ≤ hit6 v).card := by
          have hsp := sum_filter_add_sum_filter_not P (fun v => 1 ≤ hit6 v) hit6
          have h0 : ∑ v ∈ P.filter fun v => ¬ 1 ≤ hit6 v, hit6 v = 0 :=
            sum_eq_zero fun v hv => by have := (mem_filter.mp hv).2; omega
          have hle : ∑ v ∈ P.filter fun v => 1 ≤ hit6 v, hit6 v ≤ (P.filter fun v => 1 ≤ hit6 v).card := by
            calc _ ≤ ∑ _v ∈ P.filter fun v => 1 ≤ hit6 v, 1 := sum_le_sum fun v hv => by have := hex2 v (mem_filter.mp hv).1; omega
              _ = _ := by simp
          omega
        obtain ⟨v1, hv1, v2, hv2, hv12⟩ := one_lt_card.mp (by omega : 1 < (P.filter fun v => 1 ≤ hit6 v).card)
        obtain ⟨i1, hi1⟩ := (hslot_mem v1).mp (mem_filter.mp hv1).1
        obtain ⟨i2, hi2⟩ := (hslot_mem v2).mp (mem_filter.mp hv2).1
        have hi12 : i1 ≠ i2 := fun h => hv12 (Option.some.inj (hi1.symm.trans (h ▸ hi2)))
        by_cases h1bad : i1 ≠ sbad
        · obtain ⟨rev, a, ha_disj, ha_cnt, ha_stair⟩ := hsbad i1 h1bad
          exact close_from_k7_ok L hsize hlin hcov hb3 hMcore c3 hc3 S hS hScard hS6_hit σ slotV hslot_inj
            hslot_mem df in6 u (fun i => rfl) (fun i => rfl) hu_bit i1 v1 hi1 rev a ha_disj ha_cnt ha_stair
            (hstair_pair v1 v2 (mem_filter.mp hv1).1 (mem_filter.mp hv2).1 hv12
              (Or.inl ⟨by have := (mem_filter.mp hv1).2; omega, by have := (mem_filter.mp hv2).2; omega⟩))
        · have h2bad : i2 ≠ sbad := fun h => hi12 (by push Not at h1bad; exact h1bad.trans h.symm)
          obtain ⟨rev, a, ha_disj, ha_cnt, ha_stair⟩ := hsbad i2 h2bad
          exact close_from_k7_ok L hsize hlin hcov hb3 hMcore c3 hc3 S hS hScard hS6_hit σ slotV hslot_inj
            hslot_mem df in6 u (fun i => rfl) (fun i => rfl) hu_bit i2 v2 hi2 rev a ha_disj ha_cnt ha_stair
            (hstair_pair v2 v1 (mem_filter.mp hv2).1 (mem_filter.mp hv1).1 hv12.symm
              (Or.inl ⟨by have := (mem_filter.mp hv2).2; omega, by have := (mem_filter.mp hv1).2; omega⟩))

set_option maxHeartbeats 1000000 in
private lemma main_branchB (hH2 : H2)
    (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (hL13 : (L.filter fun b => 3 ≤ b.card).card = 13)
    (hd4_ex : ∃ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 4)
    (hd4 : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 4)
    (hn0_le2 : (univ.filter fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 0).card ≤ 2)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (S : Fin 7 → Finset (Fin 13))
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hS : ∀ c v, v ∈ S c ↔ ∃ A : ↑(L.filter fun b => 3 ≤ b.card), c3 A = c ∧ v ∈ A.1)
    (hScard : ∀ c : Fin 7, (S c).card = if c.1 < 6 then 6 else 3)
    (hP_ge1 : 1 ≤ (univ.filter fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2).card)
    (hP_le5 : (univ.filter fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2).card ≤ 5)
    (hall : ¬ ∀ c : Fin 6, (S 6 ∩ S c.castSucc).Nonempty) : False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let d3 : Fin 13 → ℕ := fun v => (L3.filter fun b => v ∈ b).card
  let P := univ.filter fun v : Fin 13 => d3 v ≤ 2
  have hP_ge1' : 1 ≤ P.card := hP_ge1
  have hP_le5' : P.card ≤ 5 := hP_le5
  have hdef13 : ∑ v : Fin 13, (4 - d3 v) = 13 := sum_def_eq_13 L hb3 hL13 hd4
  obtain ⟨slotV0, hslot0_inj, hslot0_mem⟩ := embed_P_le5 P hP_le5
  have hS6_card : (S 6).card = 3 := by rw [hScard]; simp
  push Not at hall
  obtain ⟨c0, hc0_empty⟩ := hall
  have hc0_disj : Disjoint (S 6) (S c0.castSucc) := disjoint_iff_inter_eq_empty.mpr hc0_empty
  -- Reindex Fin 6 \ {c0} as Fin 5 using equivFinOfCardEq
  have hrem5 : ((univ : Finset (Fin 6)).erase c0).card = 5 := by
    rw [card_erase_of_mem (mem_univ c0), card_univ, Fintype.card_fin]
  let e5 := ((univ : Finset (Fin 6)).erase c0).equivFinOfCardEq hrem5
  let oldC : Fin 5 → Fin 6 := fun r => (e5.symm r).1
  have holdC_inj : Function.Injective oldC := fun a b h => e5.symm.injective (Subtype.ext h)
  have holdC_ne : ∀ r : Fin 5, oldC r ≠ c0 := fun r => (mem_erase.mp (e5.symm r).2).1
  let mapC : Fin 7 → Fin 6 := fun c =>
    if hc6' : c = 6 then 0
    else if hc0' : c = c0.castSucc then 0
    else (e5 ⟨⟨c.1, by have := c.2; have : c.1 ≠ 6 := fun h => hc6' (Fin.ext h); omega⟩,
      mem_erase.mpr ⟨fun h => hc0' (Fin.ext (by simpa using congrArg Fin.val h)), mem_univ _⟩⟩).succ
  let c6 : ↑L3 → Fin 6 := fun A => mapC (c3 A)
  have hc6_map_inv : ∀ r : Fin 5, mapC (oldC r).castSucc = r.succ := fun r => by
    dsimp only [mapC]
    rw [dif_neg (show (oldC r).castSucc ≠ 6 from Fin.castSucc_ne_last (oldC r))]
    have hne : (oldC r).castSucc ≠ c0.castSucc := fun h => holdC_ne r (Fin.castSucc_injective 6 h)
    rw [dif_neg hne]
    congr 1
    have : (⟨oldC r, mem_erase.mpr ⟨holdC_ne r, mem_univ _⟩⟩ : ↑((univ : Finset (Fin 6)).erase c0)) = e5.symm r := rfl
    exact (congrArg e5 this).trans (e5.apply_symm_apply r)
  have hc6_zero : ∀ c : Fin 7, mapC c = 0 ↔ c = 6 ∨ c = c0.castSucc := fun c => by
    simp only [mapC]
    split_ifs with h1 h2
    · simp [h1]
    · simp [h2]
    · simp [h1, h2, Fin.succ_ne_zero]
  have hc6_succ : ∀ (c : Fin 7) (r : Fin 5), mapC c = r.succ ↔ c = (oldC r).castSucc := fun c r => by
    constructor
    · intro h
      by_cases h1 : c = 6
      · rw [(hc6_zero c).mpr (Or.inl h1)] at h; exact absurd h.symm (Fin.succ_ne_zero r)
      · by_cases h2 : c = c0.castSucc
        · rw [(hc6_zero c).mpr (Or.inr h2)] at h; exact absurd h.symm (Fin.succ_ne_zero r)
        · simp only [mapC, h1, h2, ↓reduceDIte] at h
          have he := Fin.succ_injective 5 h
          have he2 : (⟨⟨c.1, by have := c.2; have : c.1 ≠ 6 := fun h => h1 (Fin.ext h); omega⟩,
              mem_erase.mpr ⟨fun h => h2 (Fin.ext (by simpa using congrArg Fin.val h)), mem_univ _⟩⟩ :
              ↑((univ : Finset (Fin 6)).erase c0)) = e5.symm r := by
            rw [← he, e5.symm_apply_apply]
          exact Fin.ext (by simpa [oldC] using congrArg (fun x : ↑((univ : Finset (Fin 6)).erase c0) => x.1.1) he2)
    · intro h; rw [h, hc6_map_inv r]
  have hc6_prop : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c6 A ≠ c6 B := by
    intro A B hne hinter heq
    have hne3 := hc3 A B hne hinter
    cases hc : c6 A using Fin.cases with
    | zero =>
      have hA := (hc6_zero (c3 A)).mp hc
      have hB := (hc6_zero (c3 B)).mp (heq.symm.trans hc)
      obtain ⟨x, hx⟩ := hinter
      have hxA : x ∈ S (c3 A) := (hS (c3 A) x).mpr ⟨A, rfl, (mem_inter.mp hx).1⟩
      have hxB : x ∈ S (c3 B) := (hS (c3 B) x).mpr ⟨B, rfl, (mem_inter.mp hx).2⟩
      rcases hA with hA6 | hA0 <;> rcases hB with hB6 | hB0
      · exact hne3 (hA6.trans hB6.symm)
      · rw [hA6] at hxA; rw [hB0] at hxB; exact disjoint_left.mp hc0_disj hxA hxB
      · rw [hA0] at hxA; rw [hB6] at hxB; exact disjoint_left.mp hc0_disj hxB hxA
      · exact hne3 (hA0.trans hB0.symm)
    | succ r =>
      have hA := (hc6_succ (c3 A) r).mp hc
      have hB := (hc6_succ (c3 B) r).mp (heq.symm.trans hc)
      exact hne3 (hA.trans hB.symm)
  let S6 : Fin 6 → Finset (Fin 13) := fun c =>
    Fin.cases (S 6 ∪ S c0.castSucc) (fun r => S (oldC r).castSucc) c
  have hS6 : ∀ c v, v ∈ S6 c ↔ ∃ A : ↑L3, c6 A = c ∧ v ∈ A.1 := fun c v => by
    cases c using Fin.cases with
    | zero =>
      simp only [S6, Fin.cases_zero, mem_union, hS]
      constructor
      · rintro (⟨A, hA, hvA⟩ | ⟨A, hA, hvA⟩)
        · exact ⟨A, (hc6_zero (c3 A)).mpr (Or.inl hA), hvA⟩
        · exact ⟨A, (hc6_zero (c3 A)).mpr (Or.inr hA), hvA⟩
      · rintro ⟨A, hA, hvA⟩
        rcases (hc6_zero (c3 A)).mp hA with h6 | h0
        · exact Or.inl ⟨A, h6, hvA⟩
        · exact Or.inr ⟨A, h0, hvA⟩
    | succ r =>
      simp only [S6, Fin.cases_succ, hS]
      exact ⟨fun ⟨A, hA, hvA⟩ => ⟨A, (hc6_succ (c3 A) r).mpr hA, hvA⟩,
        fun ⟨A, hA, hvA⟩ => ⟨A, (hc6_succ (c3 A) r).mp hA, hvA⟩⟩
  have hS6card : ∀ c : Fin 6, (S6 c).card = if c.1 = 0 then 9 else 6 := fun c => by
    cases c using Fin.cases with
    | zero =>
      simp only [S6, Fin.cases_zero, Fin.val_zero, ↓reduceIte, card_union_of_disjoint hc0_disj,
        hS6_card, hScard c0.castSucc, Fin.val_castSucc, c0.2]
    | succ r =>
      simp only [S6, Fin.cases_succ, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, hScard,
        Fin.val_castSucc, (oldC r).2]
  -- Sort Fin 5 (the 5 unmerged big colors) by round weight
  let rwc5 : Fin 5 → ℕ := fun r =>
    ∑ v ∈ P, if v ∈ S6 r.succ then (if d3 v = 1 then 4 else if d3 v = 2 then 1 else 0) else 0
  obtain ⟨σ5, hσ5_mono⟩ := exists_monotone_perm 5 rwc5
  let df0 : Fin 5 → ℕ := fun i => match slotV0 i with | none => 0 | some v => 4 - d3 v
  let in00 : Fin 5 → ℕ := fun i => match slotV0 i with | none => 0 | some v => if v ∈ S6 0 then 1 else 0
  let u0 : Fin 5 → ℕ := fun i => match slotV0 i with
    | none => 0 | some v => mkMask5 (fun r => decide (v ∈ S6 (σ5 r).succ))
  let code0 : Fin 5 → ℕ := fun i => 64 * df0 i + 32 * in00 i + u0 i
  obtain ⟨π, hπ_anti⟩ := exists_antitone_perm 5 code0
  let slotV : Fin 5 → Option (Fin 13) := fun i => slotV0 (π i)
  let df : Fin 5 → ℕ := fun i => df0 (π i)
  let in0 : Fin 5 → ℕ := fun i => in00 (π i)
  let u : Fin 5 → ℕ := fun i => u0 (π i)
  have hslot_inj : ∀ i j : Fin 5, ∀ v : Fin 13, slotV i = some v → slotV j = some v → i = j :=
    fun i j v hi hj => π.injective (hslot0_inj (π i) (π j) v hi hj)
  have hslot_mem : ∀ v : Fin 13, v ∈ P ↔ ∃ i : Fin 5, slotV i = some v := fun v =>
    (hslot0_mem v).trans ⟨fun ⟨i, hi⟩ => ⟨π.symm i, by simp [slotV, hi]⟩, fun ⟨i, hi⟩ => ⟨π i, hi⟩⟩
  have hu_bit : ∀ i : Fin 5, ∀ v : Fin 13, slotV i = some v → ∀ r : Fin 5,
      (u i).testBit r.val = decide (v ∈ S6 (σ5 r).succ) := fun i v hiv r => by
    simp only [u, u0, show slotV0 (π i) = some v from hiv, mkMask5_bit]
  have hsum_P : ∀ f : Fin 13 → ℕ, (∑ i : Fin 5, match slotV i with | none => 0 | some v => f v) = ∑ v ∈ P, f v := by
    intro f
    have h1 : (∑ i : Fin 5, match slotV i with | none => 0 | some v => f v) =
        ∑ i ∈ univ.filter (fun i : Fin 5 => (slotV i).isSome), match slotV i with | none => 0 | some v => f v := by
      rw [← sum_filter_add_sum_filter_not univ (fun i : Fin 5 => (slotV i).isSome)]
      have h0 : ∑ i ∈ univ.filter (fun i : Fin 5 => ¬ (slotV i).isSome),
          (match slotV i with | none => 0 | some v => f v) = 0 :=
        sum_eq_zero fun i hi => by
          have hn := (mem_filter.mp hi).2
          cases h : slotV i with | none => rfl | some v => simp [h] at hn
      rw [h0, add_zero]
    rw [h1]
    refine sum_bij (fun i hi => Option.get (slotV i) (mem_filter.mp hi).2) ?_ ?_ ?_ ?_
    · intro i hi; exact (hslot_mem _).mpr ⟨i, (Option.some_get _).symm⟩
    · intro i1 hi1 i2 hi2 heq
      exact hslot_inj i1 i2 _ (Option.some_get _).symm ((Option.some_get _).symm.trans (congrArg some heq.symm))
    · intro v hv; obtain ⟨i, hiv⟩ := (hslot_mem v).mp hv
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, by simp [hiv]⟩, by simp [hiv]⟩
    · intro i hi
      have hs := Option.some_get (mem_filter.mp hi).2
      conv_lhs => rw [← hs]
  have hcard_P : ∀ (Q : Fin 13 → Prop) [DecidablePred Q],
      (univ.filter fun i : Fin 5 => match slotV i with | none => False | some v => Q v).card =
      (P.filter fun v => Q v).card := fun Q _ => by
    have := hsum_P (fun v => if Q v then 1 else 0)
    rw [← card_filter] at this
    rw [← this, card_filter]
    refine sum_congr rfl fun i _ => by cases slotV i <;> simp
  -- Exclude 4 d3=1 in S (oldC (σ5 4))
  have hno_4d1 : (univ.filter fun i : Fin 5 => df i = 3 ∧ in0 i = 0 ∧ u i = 16).card ≤ 3 := by
    by_contra hgt
    have hge4 : 4 ≤ (univ.filter fun v : Fin 13 => d3 v = 1 ∧ v ∈ S (oldC (σ5 4)).castSucc).card := by
      have h1 : (univ.filter fun i : Fin 5 => df i = 3 ∧ in0 i = 0 ∧ u i = 16).card ≤
          (univ.filter fun v : Fin 13 => d3 v = 1 ∧ v ∈ S (oldC (σ5 4)).castSucc).card := by
        refine card_le_card_of_injOn (fun i => match slotV i with | none => 0 | some v => v) ?_ ?_
        · intro i hi
          have h := (mem_filter.mp (mem_coe.mp hi)).2
          cases hv : slotV i with
          | none => simp [df, df0, show slotV0 (π i) = none from hv] at h
          | some v =>
            have hvP : v ∈ P := (hslot_mem v).mpr ⟨i, hv⟩
            have hd3v : d3 v ≤ 2 := (mem_filter.mp hvP).2
            have hdf3 : 4 - d3 v = 3 := by simpa [df, df0, show slotV0 (π i) = some v from hv] using h.1
            have hbit4 : (u i).testBit (4 : Fin 5).val = true := by rw [h.2.2]; decide
            rw [hu_bit i v hv 4] at hbit4
            simp only [hv]; exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, by omega, by simpa [S6] using of_decide_eq_true hbit4⟩)
        · intro i1 hi1 i2 hi2 heq
          have h1 := (mem_filter.mp (mem_coe.mp hi1)).2
          have h2 := (mem_filter.mp (mem_coe.mp hi2)).2
          cases hv1 : slotV i1 with
          | none => simp [df, df0, show slotV0 (π i1) = none from hv1] at h1
          | some v1 =>
            cases hv2 : slotV i2 with
            | none => simp [df, df0, show slotV0 (π i2) = none from hv2] at h2
            | some v2 =>
              simp only [hv1, hv2] at heq; exact hslot_inj i1 i2 v1 hv1 (heq ▸ hv2)
      omega
    have hle4 : (univ.filter fun v : Fin 13 => d3 v = 1 ∧ v ∈ S (oldC (σ5 4)).castSucc).card ≤ 4 := by
      have h1 : 3 * (univ.filter fun v : Fin 13 => d3 v = 1 ∧ v ∈ S (oldC (σ5 4)).castSucc).card ≤
          ∑ v ∈ univ.filter (fun v : Fin 13 => d3 v = 1 ∧ v ∈ S (oldC (σ5 4)).castSucc), (4 - d3 v) := by
        calc _ = ∑ _v ∈ _, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ _ := sum_le_sum fun v hv => by have := (mem_filter.mp hv).2.1; omega
      have h2 := sum_le_sum_of_subset (f := fun v => 4 - d3 v) (subset_univ (univ.filter fun v : Fin 13 => d3 v = 1 ∧ v ∈ S (oldC (σ5 4)).castSucc))
      omega
    exact close_4d1_same_color L hsize hlin hcov hb3 hMcore hL13 hd4 c3 hc3 S hS hScard (oldC (σ5 4)) (by change (univ.filter fun v : Fin 13 => d3 v = 1 ∧ v ∈ S (oldC (σ5 4)).castSucc).card = 4; omega)
  -- Exclude 2x2 grid: 4 slots (df=2, in0=0, u=24) + 1 slot (df=2, in0=1, u=16)
  have hno_2x2 : ¬ ((univ.filter fun i : Fin 5 => df i = 2 ∧ in0 i = 0 ∧ u i = 24).card = 4 ∧
      (univ.filter fun i : Fin 5 => df i = 2 ∧ in0 i = 1 ∧ u i = 16).card = 1) := by
    rintro ⟨h4, h1⟩
    have hP5 : P.card = 5 := by
      have hdisj : Disjoint (univ.filter fun i : Fin 5 => df i = 2 ∧ in0 i = 0 ∧ u i = 24)
          (univ.filter fun i : Fin 5 => df i = 2 ∧ in0 i = 1 ∧ u i = 16) :=
        disjoint_left.mpr fun i ha hb => by have := (mem_filter.mp ha).2.2.1; have := (mem_filter.mp hb).2.2.1; omega
      have h5 : ((univ.filter fun i : Fin 5 => df i = 2 ∧ in0 i = 0 ∧ u i = 24) ∪
          (univ.filter fun i : Fin 5 => df i = 2 ∧ in0 i = 1 ∧ u i = 16)).card = 5 := by
        rw [card_union_of_disjoint hdisj, h4, h1]
      have hle : 5 ≤ P.card := by
        rw [← h5]
        refine card_le_card_of_injOn (fun i => match slotV i with | none => 0 | some v => v) ?_ ?_
        · intro i hi
          have h : df i = 2 := by
            rcases mem_union.mp (mem_coe.mp hi) with ha | hb
            · exact (mem_filter.mp ha).2.1
            · exact (mem_filter.mp hb).2.1
          cases hv : slotV i with
          | none => simp [df, df0, show slotV0 (π i) = none from hv] at h
          | some v => simp only [hv]; exact mem_coe.mpr ((hslot_mem v).mpr ⟨i, hv⟩)
        · intro i1 hi1 i2 hi2 heq
          have h_1 : df i1 = 2 := by rcases mem_union.mp (mem_coe.mp hi1) with ha | hb; exact (mem_filter.mp ha).2.1; exact (mem_filter.mp hb).2.1
          have h_2 : df i2 = 2 := by rcases mem_union.mp (mem_coe.mp hi2) with ha | hb; exact (mem_filter.mp ha).2.1; exact (mem_filter.mp hb).2.1
          cases hv1 : slotV i1 with
          | none => simp [df, df0, show slotV0 (π i1) = none from hv1] at h_1
          | some v1 =>
            cases hv2 : slotV i2 with
            | none => simp [df, df0, show slotV0 (π i2) = none from hv2] at h_2
            | some v2 => simp only [hv1, hv2] at heq; exact hslot_inj i1 i2 v1 hv1 (heq ▸ hv2)
      omega
    let c4 : Fin 6 := (σ5 3).succ
    let c5 : Fin 6 := (σ5 4).succ
    have hc45 : c4 ≠ c5 := fun h => by have := σ5.injective (Fin.succ_injective 5 h); simp at this
    have hQ4ge : 4 ≤ (univ.filter fun v : Fin 13 => d3 v = 2 ∧ v ∈ S6 c4 ∧ v ∈ S6 c5).card := by
      rw [← h4]
      refine card_le_card_of_injOn (fun i => match slotV i with | none => 0 | some v => v) ?_ ?_
      · intro i hi
        have h := (mem_filter.mp (mem_coe.mp hi)).2
        cases hv : slotV i with
        | none => simp [df, df0, show slotV0 (π i) = none from hv] at h
        | some v =>
          have hd := (mem_filter.mp ((hslot_mem v).mpr ⟨i, hv⟩)).2
          have hdf2 : 4 - d3 v = 2 := by simpa [df, df0, show slotV0 (π i) = some v from hv] using h.1
          have hb3' : (u i).testBit (3 : Fin 5).val = true := by rw [h.2.2]; decide
          have hb4' : (u i).testBit (4 : Fin 5).val = true := by rw [h.2.2]; decide
          rw [hu_bit i v hv 3] at hb3'; rw [hu_bit i v hv 4] at hb4'
          simp only [hv]; exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, by omega, of_decide_eq_true hb3', of_decide_eq_true hb4'⟩)
      · intro i1 hi1 i2 hi2 heq
        have h_1 := (mem_filter.mp (mem_coe.mp hi1)).2
        have h_2 := (mem_filter.mp (mem_coe.mp hi2)).2
        cases hv1 : slotV i1 with
        | none => simp [df, df0, show slotV0 (π i1) = none from hv1] at h_1
        | some v1 =>
          cases hv2 : slotV i2 with
          | none => simp [df, df0, show slotV0 (π i2) = none from hv2] at h_2
          | some v2 => simp only [hv1, hv2] at heq; exact hslot_inj i1 i2 v1 hv1 (heq ▸ hv2)
    have hQ4le : (univ.filter fun v : Fin 13 => d3 v = 2 ∧ v ∈ S6 c4 ∧ v ∈ S6 c5).card ≤ 4 :=
      (card_le_card (fun v hv => mem_inter.mpr (mem_filter.mp hv).2.2)).trans
        (inter_big_card_le_4 hlin hb3 c6 hc6_prop S6 hS6 hc45 (by rw [hS6card]; simp [c4]) (by rw [hS6card]; simp [c5]))
    obtain ⟨i5, hi5⟩ := card_pos.mp (by omega : 0 < (univ.filter fun i : Fin 5 => df i = 2 ∧ in0 i = 1 ∧ u i = 16).card)
    have h5p := (mem_filter.mp hi5).2
    cases hv5 : slotV i5 with
    | none => simp [df, df0, show slotV0 (π i5) = none from hv5] at h5p
    | some v5 =>
      have hd5 := (mem_filter.mp ((hslot_mem v5).mpr ⟨i5, hv5⟩)).2
      have hdf5 : 4 - d3 v5 = 2 := by simpa [df, df0, show slotV0 (π i5) = some v5 from hv5] using h5p.1
      have hv5_0 : v5 ∈ S6 0 := by
        have hin := h5p.2.1; simp only [in0, in00, show slotV0 (π i5) = some v5 from hv5] at hin
        by_contra hnot; rw [if_neg hnot] at hin; omega
      have hb4' : (u i5).testBit (4 : Fin 5).val = true := by rw [h5p.2.2]; decide
      rw [hu_bit i5 v5 hv5 4] at hb4'
      exact close_2x2_merge L hsize hlin hcov hb3 hMcore c6 hc6_prop S6 hS6 hS6card hP5 c4 c5
        (Fin.succ_ne_zero _) (Fin.succ_ne_zero _) hc45
        (by change (univ.filter fun v : Fin 13 => d3 v = 2 ∧ v ∈ S6 c4 ∧ v ∈ S6 c5).card = 4; omega)
        ⟨v5, by change d3 v5 = 2; omega, hv5_0, of_decide_eq_true hb4'⟩
  -- Call hH2
  obtain ⟨rev, t2, a, ht2_le, _, ha_disj, ha_cnt, ha_stair⟩ := hH2 df in0 u
    (fun i j hij => hπ_anti i j hij)
    (fun i => by
      cases hv : slotV i with
      | none => left; simp [df, df0, in0, in00, u, u0, show slotV0 (π i) = none from hv]
      | some v =>
        right
        have hvP : v ∈ P := (hslot_mem v).mpr ⟨i, hv⟩
        have hd3v : d3 v ≤ 2 := (mem_filter.mp hvP).2
        have hdfv : df i = 4 - d3 v := by simp [df, df0, show slotV0 (π i) = some v from hv]
        have hin0v : in0 i = if v ∈ S6 0 then 1 else 0 := by simp [in0, in00, show slotV0 (π i) = some v from hv]
        have huv : u i = mkMask5 (fun r => decide (v ∈ S6 (σ5 r).succ)) := by
          simp [u, u0, show slotV0 (π i) = some v from hv]
        refine ⟨by omega, by rw [hin0v]; split_ifs <;> omega, fun h4 => ?_, by rw [huv]; exact mkMask5_lt _, ?_⟩
        · have hd0 : d3 v = 0 := by omega
          have hvnot0 : v ∉ S6 0 := fun hv0 => by
            obtain ⟨A, _, hvA⟩ := (hS6 0 v).mp hv0
            have hpos : 0 < d3 v := card_pos.mpr ⟨A.1, mem_filter.mpr ⟨A.2, hvA⟩⟩
            omega
          rw [hin0v, if_neg hvnot0]
        · have hpop : (univ.filter fun t : Fin 5 => (u i).testBit t.val = true).card =
              (univ.filter fun r : Fin 5 => v ∈ S6 r.succ).card := by
            refine card_bij (fun t _ => σ5 t) ?_ ?_ ?_
            · intro t ht; have hb := (mem_filter.mp ht).2
              rw [hu_bit i v hv t] at hb; exact mem_filter.mpr ⟨mem_univ _, of_decide_eq_true hb⟩
            · intro _ _ _ _ h; exact σ5.injective h
            · intro r hr; refine ⟨σ5.symm r, mem_filter.mpr ⟨mem_univ _, ?_⟩, σ5.apply_symm_apply r⟩
              rw [hu_bit i v hv (σ5.symm r), σ5.apply_symm_apply r]
              exact decide_eq_true (mem_filter.mp hr).2
          have htot := colors_of_v_card c6 hc6_prop S6 hS6 v
          have hsp : (univ.filter fun r : Fin 5 => v ∈ S6 r.succ).card + (if v ∈ S6 0 then 1 else 0) =
              (univ.filter fun c : Fin 6 => v ∈ S6 c).card := by
            have hdisj : Disjoint (univ.filter fun c : Fin 6 => c ≠ 0 ∧ v ∈ S6 c)
                (univ.filter fun c : Fin 6 => c = 0 ∧ v ∈ S6 c) :=
              disjoint_left.mpr fun c h1 h2 => (mem_filter.mp h1).2.1 (mem_filter.mp h2).2.1
            have hu : (univ.filter fun c : Fin 6 => v ∈ S6 c) =
                (univ.filter fun c : Fin 6 => c ≠ 0 ∧ v ∈ S6 c) ∪
                (univ.filter fun c : Fin 6 => c = 0 ∧ v ∈ S6 c) := by
              ext c; simp only [mem_union, mem_filter, mem_univ, true_and]; by_cases hc : c = 0 <;> simp [hc]
            rw [hu, card_union_of_disjoint hdisj]; congr 1
            · refine card_bij (fun r _ => r.succ) ?_ ?_ ?_
              · intro r hr; exact mem_filter.mpr ⟨mem_univ _, Fin.succ_ne_zero r, (mem_filter.mp hr).2⟩
              · intro _ _ _ _ h; exact Fin.succ_injective 5 h
              · intro c hc; cases c using Fin.cases with
                | zero => exact absurd rfl (mem_filter.mp hc).2.1
                | succ r => exact ⟨r, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2.2⟩, rfl⟩
            · by_cases hv0 : v ∈ S6 0
              · rw [if_pos hv0]; symm; rw [card_eq_one]; exact ⟨0, by ext c; simp only [mem_filter, mem_univ, true_and, mem_singleton]; exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hv0⟩⟩⟩
              · rw [if_neg hv0]; symm; rw [card_eq_zero, filter_eq_empty_iff]; rintro c _ ⟨rfl, h⟩; exact hv0 h
          rw [hpop]; change _ = d3 v at htot; omega)
    (by
      have hsum_eq : ∑ i : Fin 5, df i = ∑ v ∈ P, (4 - d3 v) := hsum_P (fun v => 4 - d3 v)
      rw [hsum_eq]
      constructor
      · obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < P.card)
        have h1 : 2 ≤ 4 - d3 v := by have := (mem_filter.mp hv).2; omega
        have h2 := single_le_sum (f := fun x => 4 - d3 x) (fun _ _ => Nat.zero_le _) hv
        omega
      · exact (sum_le_sum_of_subset (subset_univ P)).trans (le_of_eq hdef13))
    (by
      have h1 : (univ.filter fun i : Fin 5 => df i = 4).card = (P.filter fun v => d3 v = 0).card := by
        rw [← hcard_P (fun v => d3 v = 0)]; congr 1; ext i
        simp only [mem_filter, mem_univ, true_and, df, df0]
        cases hv : slotV i with
        | none => simp [show slotV0 (π i) = none from hv]
        | some v =>
          have hd := (mem_filter.mp ((hslot_mem v).mpr ⟨i, hv⟩)).2
          simp [show slotV0 (π i) = some v from hv]; omega
      rw [h1]
      exact (card_le_card (fun v hv => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩)).trans hn0_le2)
    (by
      by_cases hne : (S6 0 ∩ P).Nonempty
      · left
        have h1 : (univ.filter fun i : Fin 5 => in0 i = 1).card = (S6 0 ∩ P).card := by
          have h2 := hcard_P (fun v => v ∈ S6 0)
          have heq : (P.filter fun v => v ∈ S6 0) = S6 0 ∩ P := by ext x; simp [and_comm]
          rw [← heq, ← h2]; congr 1; ext i
          simp only [mem_filter, mem_univ, true_and, in0, in00]
          cases hv : slotV i with
          | none => simp [show slotV0 (π i) = none from hv]
          | some v => simp [show slotV0 (π i) = some v from hv]
        rw [h1]; exact card_pos.mpr hne
      · right
        -- S6 0 ∩ P = ∅ ⇒ P ⊆ univ \ S6 0 (card 4) ⇒ P.card ≤ 4 ⇒ some slot has none ⇒ df 4 = 0!
        have hP_le4 : P.card ≤ 4 := by
          have hsub : P ⊆ univ \ S6 0 := fun v hv => mem_sdiff.mpr ⟨mem_univ _, fun hv0 => hne ⟨v, mem_inter.mpr ⟨hv0, hv⟩⟩⟩
          have h1 := card_le_card hsub
          have h2 := card_sdiff_add_card_eq_card (subset_univ (S6 0))
          have hS0 : (S6 0).card = 9 := by rw [hS6card 0]; simp
          rw [card_univ, Fintype.card_fin, hS0] at h2; omega
        have hex_zero : ∃ j : Fin 5, df j = 0 := by
          by_contra hall_pos; push Not at hall_pos
          have h5 : 5 ≤ P.card := by
            have := card_le_card_of_injOn (s := (univ : Finset (Fin 5))) (t := P)
              (fun i : Fin 5 => match slotV i with | none => 0 | some v => v)
              (fun i _ => by
                cases hv : slotV i with
                | none => exact absurd (by simp [df, df0, show slotV0 (π i) = none from hv]) (hall_pos i)
                | some v => simp only [hv]; exact mem_coe.mpr ((hslot_mem v).mpr ⟨i, hv⟩))
              (fun i1 _ i2 _ heq => by
                cases hv1 : slotV i1 with
                | none => exact absurd (by simp [df, df0, show slotV0 (π i1) = none from hv1]) (hall_pos i1)
                | some v1 =>
                  cases hv2 : slotV i2 with
                  | none => exact absurd (by simp [df, df0, show slotV0 (π i2) = none from hv2]) (hall_pos i2)
                  | some v2 => simp only [hv1, hv2] at heq; exact hslot_inj i1 i2 v1 hv1 (heq ▸ hv2))
            simpa using this
          omega
        obtain ⟨j, hj0⟩ := hex_zero
        have hanti := hπ_anti j 4 (by omega)
        have hcodej : code0 (π j) = 0 := by
          cases hv : slotV j with
          | none => simp [code0, df0, in00, u0, show slotV0 (π j) = none from hv]
          | some v =>
            have hd := (mem_filter.mp ((hslot_mem v).mpr ⟨j, hv⟩)).2
            have : 4 - d3 v = 0 := by simpa [df, df0, show slotV0 (π j) = some v from hv] using hj0
            omega
        change 64 * df 4 + 32 * in0 4 + u 4 ≤ code0 (π j) at hanti
        omega)
    (fun r => by
      have hrw : ∀ t : Fin 5,
          (∑ i : Fin 5, if (u i).testBit t.val = true then (if df i = 3 then 4 else if df i = 2 then 1 else 0) else 0) =
          rwc5 (σ5 t) := fun t => by
        dsimp only [rwc5]
        rw [← hsum_P (fun v => if v ∈ S6 (σ5 t).succ then (if d3 v = 1 then 4 else if d3 v = 2 then 1 else 0) else 0)]
        refine sum_congr rfl fun i _ => ?_
        cases hv : slotV i with
        | none => simp [u, u0, df, df0, show slotV0 (π i) = none from hv]
        | some v =>
          have hd := (mem_filter.mp ((hslot_mem v).mpr ⟨i, hv⟩)).2
          rw [hu_bit i v hv t]
          simp only [decide_eq_true_eq, df, df0, show slotV0 (π i) = some v from hv]
          split_ifs <;> omega
      simpa only [Fin.val_castSucc, Fin.val_succ] using
        (hrw r.castSucc).symm ▸ (hrw r.succ).symm ▸ hσ5_mono r.castSucc r.succ (Fin.castSucc_le_succ r))
    hno_4d1 hno_2x2
  exact close_from_k6_ok L hsize hlin hcov hb3 hMcore c6 hc6_prop S6 hS6 hS6card σ5 slotV hslot_inj
    hslot_mem df in0 u (fun i => rfl) (fun i => rfl) hu_bit rev t2 a ht2_le ha_disj ha_cnt ha_stair

theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro hH1 hH2 hH3 L L3 hsize hlin hcov hb3 hMcore hL13 hd4_ex hd4 hn0_le2 ⟨c3, S, hc3, hS, hScard⟩
  let d3 : Fin 13 → ℕ := fun v => (L3.filter fun b => v ∈ b).card
  let P := univ.filter fun v : Fin 13 => d3 v ≤ 2
  have hdef13 : ∑ v : Fin 13, (4 - d3 v) = 13 := sum_def_eq_13 L hb3 hL13 hd4
  have hP_le6 : P.card ≤ 6 := by
    have h1 : 2 * P.card ≤ ∑ v ∈ P, (4 - d3 v) := by
      calc 2 * P.card = ∑ _v ∈ P, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := sum_le_sum fun v hv => by have := (mem_filter.mp hv).2; omega
    have h2 : ∑ v ∈ P, (4 - d3 v) ≤ ∑ v : Fin 13, (4 - d3 v) := sum_le_sum_of_subset (subset_univ P)
    omega
  by_cases hP0 : P.card = 0
  · refine close_of_k7_exact_sched L hsize hlin hcov hb3 hMcore c3 hc3 S
      (fun A v hv => (hS (c3 A) v).mpr ⟨A, rfl, hv⟩) id Function.injective_id 0 (fun _ => ∅) ?_
      (fun _ _ => 0) (fun _ _ h => by simp at h) (fun _ _ => by simp)
    intro v
    have hvnotP : v ∉ P := by rw [card_eq_zero.mp hP0]; simp
    have hgt : ¬ d3 v ≤ 2 := fun h => hvnotP (mem_filter.mpr ⟨mem_univ _, h⟩)
    simp only [notMem_empty, filter_false, card_empty]
    change 0 = if d3 v ≤ 2 then _ else 0
    rw [if_neg hgt]
  by_cases hP6 : P.card = 6
  · exact hH3 L hsize hlin hcov hb3 hMcore hL13 hd4_ex hd4 hn0_le2 ⟨c3, S, hc3, hS, hScard, Or.inl hP6⟩
  have hP_ge1 : 1 ≤ P.card := by omega
  have hP_le5 : P.card ≤ 5 := by omega
  by_cases hall : ∀ c : Fin 6, (S 6 ∩ S c.castSucc).Nonempty
  · exact main_branchA hH1 hH3 L hsize hlin hcov hb3 hMcore hL13 hd4_ex hd4 hn0_le2 c3 S hc3 hS hScard hP_ge1 hP_le5 hall
  · exact main_branchB hH2 L hsize hlin hcov hb3 hMcore hL13 hd4_ex hd4 hn0_le2 c3 S hc3 hS hScard hP_ge1 hP_le5 hall
end

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
