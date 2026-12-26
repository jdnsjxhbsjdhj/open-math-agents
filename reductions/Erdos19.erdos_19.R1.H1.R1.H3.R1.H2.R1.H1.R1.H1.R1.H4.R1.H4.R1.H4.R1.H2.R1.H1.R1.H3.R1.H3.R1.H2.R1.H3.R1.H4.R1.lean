import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H3.R1.H4.R1`

Splits `H2.R1.H3.R1.H4` (`|P| = 6`, `S 6` meets every big color, `Disjoint (S 6) P`)
into three disjoint branches with pre-proved `e_PP`, `h`, and per-vertex `hit` bounds:
- `H1`: `A2` (`∃ v0 ∈ P, d3 v0 = 1 ∧ ∀ v ∈ P \ {v0}, d3 v = 2`, `e_PP ≤ 4`, `∑ h ≥ 6`);
- `H2`: `A1 ∧ (∃ v ∈ P, h_v = 2)` (`∀ v ∈ P, d3 v = 2`, `e_PP ≤ 6`, `∑ h ≥ 4`);
- `H3`: `A1 ∧ (∀ v ∈ P, h_v ≤ 1)` (`∀ v ∈ P, d3 v = 2`, `e_PP ≤ 6`, `∑ h ≥ 4`).
-/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1

open Finset
open scoped Classical

/-- H1: `A2` branch (`d3 = (1,2,2,2,2,2)` on `P`, `e_PP ≤ 4`, `∑ h ≥ 6`, `∀ v ∈ P, ∑ hit ≥ 2`). -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  let d3 := fun v : Fin 13 => (L3.filter fun b => v ∈ b).card
  let P := univ.filter fun v : Fin 13 => d3 v ≤ 2
  let N3 := fun v : Fin 13 => ((L3.filter fun b => v ∈ b).biUnion id).erase v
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
  L3.card = 13 → (∃ v, d3 v = 4) → (∀ v, d3 v ≤ 4) → (univ.filter fun v => d3 v = 0).card ≤ 2 →
  (∃ (c3 : ↑L3 → Fin 7) (S : Fin 7 → Finset (Fin 13)),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    (∀ c v, v ∈ S c ↔ ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1) ∧
    (∀ c : Fin 7, (S c).card = if c.1 < 6 then 6 else 3) ∧
    P.card = 6 ∧ (∀ c : Fin 6, (S 6 ∩ S c.castSucc).Nonempty) ∧ Disjoint (S 6) P ∧
    (∃ v0 ∈ P, d3 v0 = 1 ∧ ∀ v ∈ P, v ≠ v0 → d3 v = 2) ∧
    (∑ c : Fin 6, (let k := (P ∩ S c.castSucc).card; if k ≤ 2 then 0 else if k = 3 then 1 else if k = 4 then 2 else 4) ≤ 4) ∧
    (6 ≤ ∑ v ∈ P, (N3 v ∩ S 6).card) ∧ (∀ v ∈ P, (N3 v ∩ S 6).card ≤ d3 v) ∧
    (∀ v ∈ P, 2 ≤ ∑ c ∈ univ.filter (fun c : Fin 6 => v ∉ S c.castSucc), (N3 v ∩ S c.castSucc).card)) →
  False

/-- H2: `A1` with `max h = 2` (`d3 = 2` on `P`, `e_PP ≤ 6`, `∑ h ≥ 4`, `∃ v ∈ P, h_v = 2`). -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  let d3 := fun v : Fin 13 => (L3.filter fun b => v ∈ b).card
  let P := univ.filter fun v : Fin 13 => d3 v ≤ 2
  let N3 := fun v : Fin 13 => ((L3.filter fun b => v ∈ b).biUnion id).erase v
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
  L3.card = 13 → (∃ v, d3 v = 4) → (∀ v, d3 v ≤ 4) → (univ.filter fun v => d3 v = 0).card ≤ 2 →
  (∃ (c3 : ↑L3 → Fin 7) (S : Fin 7 → Finset (Fin 13)),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    (∀ c v, v ∈ S c ↔ ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1) ∧
    (∀ c : Fin 7, (S c).card = if c.1 < 6 then 6 else 3) ∧
    P.card = 6 ∧ (∀ c : Fin 6, (S 6 ∩ S c.castSucc).Nonempty) ∧ Disjoint (S 6) P ∧
    (∀ v ∈ P, d3 v = 2) ∧
    (∑ c : Fin 6, (let k := (P ∩ S c.castSucc).card; if k ≤ 2 then 0 else if k = 3 then 1 else if k = 4 then 2 else 4) ≤ 6) ∧
    (4 ≤ ∑ v ∈ P, (N3 v ∩ S 6).card) ∧ (∀ v ∈ P, (N3 v ∩ S 6).card ≤ 2) ∧
    (∃ v ∈ P, (N3 v ∩ S 6).card = 2) ∧
    (∀ v ∈ P, 2 ≤ ∑ c ∈ univ.filter (fun c : Fin 6 => v ∉ S c.castSucc), (N3 v ∩ S c.castSucc).card)) →
  False

/-- H3: `A1` with `max h ≤ 1` (`d3 = 2` on `P`, `e_PP ≤ 6`, `∑ h ≥ 4`, `∀ v ∈ P, h_v ≤ 1`). -/
def H3 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  let d3 := fun v : Fin 13 => (L3.filter fun b => v ∈ b).card
  let P := univ.filter fun v : Fin 13 => d3 v ≤ 2
  let N3 := fun v : Fin 13 => ((L3.filter fun b => v ∈ b).biUnion id).erase v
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
  L3.card = 13 → (∃ v, d3 v = 4) → (∀ v, d3 v ≤ 4) → (univ.filter fun v => d3 v = 0).card ≤ 2 →
  (∃ (c3 : ↑L3 → Fin 7) (S : Fin 7 → Finset (Fin 13)),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    (∀ c v, v ∈ S c ↔ ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1) ∧
    (∀ c : Fin 7, (S c).card = if c.1 < 6 then 6 else 3) ∧
    P.card = 6 ∧ (∀ c : Fin 6, (S 6 ∩ S c.castSucc).Nonempty) ∧ Disjoint (S 6) P ∧
    (∀ v ∈ P, d3 v = 2) ∧
    (∑ c : Fin 6, (let k := (P ∩ S c.castSucc).card; if k ≤ 2 then 0 else if k = 3 then 1 else if k = 4 then 2 else 4) ≤ 6) ∧
    (4 ≤ ∑ v ∈ P, (N3 v ∩ S 6).card) ∧ (∀ v ∈ P, (N3 v ∩ S 6).card ≤ 1) ∧
    (∀ v ∈ P, 2 ≤ ∑ c ∈ univ.filter (fun c : Fin 6 => v ∉ S c.castSucc), (N3 v ∩ S c.castSucc).card)) →
  False

section

private lemma card3_of_L3 (L : Finset (Finset (Fin 13))) (hb3 : ∀ b ∈ L, b.card ≤ 3) :
    ∀ b ∈ L.filter (fun b => 3 ≤ b.card), b.card = 3 := fun b hb => by
  have h1 := (mem_filter.mp hb).1
  have h2 := (mem_filter.mp hb).2
  have h3 := hb3 b h1
  omega

private lemma sum_deg_eq_39 (L3 : Finset (Finset (Fin 13)))
    (hc3 : ∀ b ∈ L3, b.card = 3) (hL13 : L3.card = 13) :
    ∑ v : Fin 13, (L3.filter fun b => v ∈ b).card = 39 := by
  have h1 : ∑ v : Fin 13, (L3.filter fun b => v ∈ b).card = ∑ b ∈ L3, b.card := by
    simp only [card_filter]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [← card_filter]
    congr 1; ext v; simp
  rw [h1, sum_congr rfl (fun b hb => hc3 b hb), sum_const, hL13]; decide

private lemma color_class_triples (L3 : Finset (Finset (Fin 13)))
    (hc3_card : ∀ b ∈ L3, b.card = 3)
    (c3 : ↑L3 → Fin 7) (S : Fin 7 → Finset (Fin 13))
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hS : ∀ c v, v ∈ S c ↔ ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1)
    (hScard : ∀ c : Fin 7, (S c).card = if c.1 < 6 then 6 else 3) :
    (∀ c : Fin 6, ∃ A B : ↑L3, A ≠ B ∧ c3 A = c.castSucc ∧ c3 B = c.castSucc ∧
      Disjoint A.1 B.1 ∧ S c.castSucc = A.1 ∪ B.1) ∧
    (∃ T6 : ↑L3, c3 T6 = 6 ∧ S 6 = T6.1) := by
  have hS_eq : ∀ c : Fin 7, S c = (L3.attach.filter fun A => c3 A = c).biUnion (fun A => A.1) := by
    intro c; ext v; simp only [hS, mem_biUnion, mem_filter, mem_attach, true_and]
  have hdisj : ∀ c : Fin 7, Set.PairwiseDisjoint (↑(L3.attach.filter fun A => c3 A = c)) (fun A : ↑L3 => A.1) := by
    intro c A hA B hB hne
    rw [Function.onFun, disjoint_iff_inter_eq_empty]
    by_contra hne'
    exact hc3 A B hne (nonempty_iff_ne_empty.mpr hne') ((mem_filter.mp hA).2.trans (mem_filter.mp hB).2.symm)
  have hcard_cls : ∀ c : Fin 7, (L3.attach.filter fun A => c3 A = c).card = if c.1 < 6 then 2 else 1 := by
    intro c
    have h1 := hScard c
    rw [hS_eq c, card_biUnion (hdisj c)] at h1
    have h2 : ∑ A ∈ L3.attach.filter (fun A => c3 A = c), A.1.card =
        3 * (L3.attach.filter fun A => c3 A = c).card := by
      rw [sum_congr rfl (fun A _ => hc3_card A.1 A.2), sum_const, smul_eq_mul, mul_comm]
    rw [h2] at h1; split_ifs at h1 ⊢ <;> omega
  constructor
  · intro c
    have hc2 : (L3.attach.filter fun A => c3 A = c.castSucc).card = 2 := by
      have := hcard_cls c.castSucc; simp [c.2] at this; exact this
    obtain ⟨A, B, hne, hpair⟩ := card_eq_two.mp hc2
    have hAm : A ∈ L3.attach.filter (fun A => c3 A = c.castSucc) := by rw [hpair]; simp
    have hBm : B ∈ L3.attach.filter (fun A => c3 A = c.castSucc) := by rw [hpair]; simp
    have hAc : c3 A = c.castSucc := (mem_filter.mp hAm).2
    have hBc : c3 B = c.castSucc := (mem_filter.mp hBm).2
    have hABd : Disjoint A.1 B.1 := by
      rw [disjoint_iff_inter_eq_empty]; by_contra h
      exact hc3 A B hne (nonempty_iff_ne_empty.mpr h) (hAc.trans hBc.symm)
    refine ⟨A, B, hne, hAc, hBc, hABd, ?_⟩
    rw [hS_eq c.castSucc, hpair, biUnion_insert, singleton_biUnion]
  · have hc1 : (L3.attach.filter fun A => c3 A = 6).card = 1 := by
      have := hcard_cls 6; simp at this; exact this
    obtain ⟨T6, hsing⟩ := card_eq_one.mp hc1
    have hTm : T6 ∈ L3.attach.filter (fun A => c3 A = 6) := by rw [hsing]; simp
    have hTc : c3 T6 = 6 := (mem_filter.mp hTm).2
    refine ⟨T6, hTc, ?_⟩
    rw [hS_eq 6, hsing, singleton_biUnion]

private lemma N3_card_eq_two_mul_d3 (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3) (v : Fin 13) :
    let L3 := L.filter fun b => 3 ≤ b.card
    (((L3.filter fun b => v ∈ b).biUnion id).erase v).card =
      2 * (L3.filter fun b => v ∈ b).card := by
  intro L3
  have hc3 := card3_of_L3 L hb3
  have hsub : ((L3.filter fun b => v ∈ b).biUnion id).erase v =
      (L3.filter fun b => v ∈ b).biUnion (fun b => b.erase v) := by
    ext x; simp only [mem_erase, mem_biUnion, id_eq, mem_filter]
    constructor
    · rintro ⟨hxv, b, hb, hxb⟩; exact ⟨b, hb, hxv, hxb⟩
    · rintro ⟨b, hb, hxv, hxb⟩; exact ⟨hxv, b, hb, hxb⟩
  rw [hsub, card_biUnion]
  · rw [sum_congr rfl (fun b hb => by
      have h1 := (mem_filter.mp hb).1; have h2 := (mem_filter.mp hb).2
      rw [card_erase_of_mem h2, hc3 b h1]), sum_const, smul_eq_mul, mul_comm]
  · intro a ha b hb hab
    rw [Function.onFun, disjoint_left]
    intro x hxa hxb
    have hxv := (mem_erase.mp hxa).1
    have hva := (mem_filter.mp ha).2; have hvb := (mem_filter.mp hb).2
    have hxa' := (mem_erase.mp hxa).2; have hxb' := (mem_erase.mp hxb).2
    have h2 : ({v, x} : Finset (Fin 13)) ⊆ a ∩ b := by
      intro y hy; simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact mem_inter.mpr ⟨hva, hvb⟩
      · exact mem_inter.mpr ⟨hxa', hxb'⟩
    have hc2 := card_le_card h2
    rw [card_pair hxv.symm] at hc2
    have hle1 := hlin a (mem_filter.mp (mem_filter.mp ha).1).1 b (mem_filter.mp (mem_filter.mp hb).1).1 hab
    omega

private lemma epp_sum_bound (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (L3 : Finset (Finset (Fin 13))) (hL3 : L3 = L.filter fun b => 3 ≤ b.card)
    (P : Finset (Fin 13)) (hP6 : P.card = 6) :
    ∑ b ∈ L3, (b ∩ P).card * ((b ∩ P).card - 1) + 2 * ∑ x ∈ Pᶜ, (L3.filter fun b => x ∈ b).card ≤
      42 + 2 * ∑ v ∈ P, (L3.filter fun b => v ∈ b).card := by
  have hc3 : ∀ b ∈ L3, b.card = 3 := by rw [hL3]; exact card3_of_L3 L hb3
  have hPc7 : Pᶜ.card = 7 := by rw [card_compl, Fintype.card_fin, hP6]
  have h_sum_P : ∑ b ∈ L3, (b ∩ P).card = ∑ v ∈ P, (L3.filter fun b => v ∈ b).card := by
    simp only [card_filter]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [← card_filter]; congr 1; ext v; simp [and_comm]
  have h_sum_H : ∑ b ∈ L3, (b ∩ Pᶜ).card = ∑ x ∈ Pᶜ, (L3.filter fun b => x ∈ b).card := by
    simp only [card_filter]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [← card_filter]; congr 1; ext v; simp [and_comm]
  have h_pt : ∀ b ∈ L3,
      (b ∩ P).card * ((b ∩ P).card - 1) + 2 * (b ∩ Pᶜ).card =
      (b ∩ Pᶜ).card * ((b ∩ Pᶜ).card - 1) + 2 * (b ∩ P).card := by
    intro b hb
    have hsplit : (b ∩ P).card + (b ∩ Pᶜ).card = 3 := by
      have hu : (b ∩ P) ∪ (b ∩ Pᶜ) = b := by
        ext x; simp only [mem_union, mem_inter, mem_compl]; tauto
      have hd : Disjoint (b ∩ P) (b ∩ Pᶜ) := disjoint_left.mpr fun x h1 h2 =>
        (mem_compl.mp (mem_inter.mp h2).2) (mem_inter.mp h1).2
      rw [← card_union_of_disjoint hd, hu, hc3 b hb]
    rcases (show (b ∩ P).card = 0 ∨ (b ∩ P).card = 1 ∨ (b ∩ P).card = 2 ∨ (b ∩ P).card = 3 by omega) with
      h | h | h | h
    · have h' : (b ∩ Pᶜ).card = 3 := by omega
      rw [h, h']
    · have h' : (b ∩ Pᶜ).card = 2 := by omega
      rw [h, h']
    · have h' : (b ∩ Pᶜ).card = 1 := by omega
      rw [h, h']
    · have h' : (b ∩ Pᶜ).card = 0 := by omega
      rw [h, h']
  have h_sum_eq : ∑ b ∈ L3, (b ∩ P).card * ((b ∩ P).card - 1) + 2 * ∑ b ∈ L3, (b ∩ Pᶜ).card =
      ∑ b ∈ L3, (b ∩ Pᶜ).card * ((b ∩ Pᶜ).card - 1) + 2 * ∑ b ∈ L3, (b ∩ P).card := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl h_pt
  have h_off : ∑ b ∈ L3, (b ∩ Pᶜ).card * ((b ∩ Pᶜ).card - 1) ≤ 42 := by
    have hcard_off : ∀ b ∈ L3, (b ∩ Pᶜ).offDiag.card = (b ∩ Pᶜ).card * ((b ∩ Pᶜ).card - 1) := by
      intro b _; rw [offDiag_card, Nat.mul_sub_left_distrib, mul_one]
    rw [← sum_congr rfl hcard_off]
    have hdisj : Set.PairwiseDisjoint (↑L3) (fun b => (b ∩ Pᶜ).offDiag) := by
      intro a ha b hb hab
      rw [Function.onFun, disjoint_left]
      intro p hpa hpb
      have h1 := mem_offDiag.mp hpa; have h2 := mem_offDiag.mp hpb
      have hsub : ({p.1, p.2} : Finset (Fin 13)) ⊆ a ∩ b := by
        intro y hy; simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact mem_inter.mpr ⟨(mem_inter.mp h1.1).1, (mem_inter.mp h2.1).1⟩
        · exact mem_inter.mpr ⟨(mem_inter.mp h1.2.1).1, (mem_inter.mp h2.2.1).1⟩
      have hc2 := card_le_card hsub
      rw [card_pair h1.2.2] at hc2
      have haL : a ∈ L := by rw [hL3] at ha; exact (mem_filter.mp ha).1
      have hbL : b ∈ L := by rw [hL3] at hb; exact (mem_filter.mp hb).1
      have := hlin a haL b hbL hab; omega
    rw [← card_biUnion hdisj]
    have hsub : L3.biUnion (fun b => (b ∩ Pᶜ).offDiag) ⊆ Pᶜ.offDiag := by
      intro p hp
      obtain ⟨b, _, hpb⟩ := mem_biUnion.mp hp
      have h := mem_offDiag.mp hpb
      exact mem_offDiag.mpr ⟨(mem_inter.mp h.1).2, (mem_inter.mp h.2.1).2, h.2.2⟩
    calc (L3.biUnion fun b => (b ∩ Pᶜ).offDiag).card
        ≤ Pᶜ.offDiag.card := card_le_card hsub
      _ = 42 := by rw [offDiag_card, hPc7]
  rw [← h_sum_P, ← h_sum_H]; omega

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H4 := by
  intro hH1 hH2 hH3 L L3 P hsize hlin hcov hb3 hMcore hL13 hd4_ex hd4 hn0_le2
    ⟨c3, S, hc3, hS, hScard, hP6, hall, hdisj6⟩
  have hc3_card : ∀ b ∈ L3, b.card = 3 := card3_of_L3 L hb3
  let d3 : Fin 13 → ℕ := fun v => (L3.filter fun b => v ∈ b).card
  let N3 : Fin 13 → Finset (Fin 13) := fun v => ((L3.filter fun b => v ∈ b).biUnion id).erase v
  have hPc7 : Pᶜ.card = 7 := by rw [card_compl, Fintype.card_fin, hP6]
  have hd_P : ∀ v ∈ P, d3 v ≤ 2 := fun v hv => (mem_filter.mp hv).2
  have hd_H : ∀ x ∈ Pᶜ, 3 ≤ d3 x ∧ d3 x ≤ 4 := fun x hx => by
    have hnot : ¬ d3 x ≤ 2 := fun h => (mem_compl.mp hx) (mem_filter.mpr ⟨mem_univ _, h⟩)
    exact ⟨by omega, hd4 x⟩
  have hsum_all : ∑ v ∈ P, d3 v + ∑ x ∈ Pᶜ, d3 x = 39 := by
    rw [sum_add_sum_compl, sum_deg_eq_39 L3 hc3_card hL13]
  have hsum_P_le : ∑ v ∈ P, d3 v ≤ 12 := by
    calc ∑ v ∈ P, d3 v ≤ ∑ _v ∈ P, 2 := sum_le_sum hd_P
      _ = 12 := by rw [sum_const, smul_eq_mul, hP6]
  have hsum_H_le : ∑ x ∈ Pᶜ, d3 x ≤ 28 := by
    calc ∑ x ∈ Pᶜ, d3 x ≤ ∑ _x ∈ Pᶜ, 4 := sum_le_sum (fun x hx => (hd_H x hx).2)
      _ = 28 := by rw [sum_const, smul_eq_mul, hPc7]
  obtain ⟨hbig_cls, T6, hT6c, hT6S⟩ := color_class_triples L3 hc3_card c3 S hc3 hS hScard
  -- 1. e_PP bound
  have hepp_raw := epp_sum_bound L hlin hb3 L3 rfl P hP6
  have hepp_col : 2 * ∑ c : Fin 6, (let k := (P ∩ S c.castSucc).card;
      if k ≤ 2 then 0 else if k = 3 then 1 else if k = 4 then 2 else 4) ≤
      ∑ b ∈ L3, (b ∩ P).card * ((b ∩ P).card - 1) := by
    rw [mul_sum]
    have h_f : ∀ c : Fin 6, 2 * (let k := (P ∩ S c.castSucc).card;
        if k ≤ 2 then 0 else if k = 3 then 1 else if k = 4 then 2 else 4) ≤
        ∑ b ∈ L3.filter (fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c.castSucc),
          (b ∩ P).card * ((b ∩ P).card - 1) := by
      intro c
      obtain ⟨A, B, hne, hAc, hBc, hABd, hSAB⟩ := hbig_cls c
      have hfilt : L3.filter (fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c.castSucc) = {A.1, B.1} := by
        ext b; simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hb, _, hcb⟩
          have hv : b.Nonempty := card_pos.mp (by rw [hc3_card b hb]; omega)
          obtain ⟨x, hx⟩ := hv
          have hxS : x ∈ S c.castSucc := (hS c.castSucc x).mpr ⟨⟨b, hb⟩, hcb, hx⟩
          rw [hSAB, mem_union] at hxS
          rcases hxS with hxA | hxB
          · left; by_contra hba
            exact hc3 ⟨b, hb⟩ A (fun h => hba (congrArg Subtype.val h)) ⟨x, mem_inter.mpr ⟨hx, hxA⟩⟩ (hcb.trans hAc.symm)
          · right; by_contra hbb
            exact hc3 ⟨b, hb⟩ B (fun h => hbb (congrArg Subtype.val h)) ⟨x, mem_inter.mpr ⟨hx, hxB⟩⟩ (hcb.trans hBc.symm)
        · rintro (rfl | rfl)
          · exact ⟨A.2, A.2, hAc⟩
          · exact ⟨B.2, B.2, hBc⟩
      have hne1 : A.1 ≠ B.1 := fun h => hne (Subtype.ext h)
      rw [hfilt, sum_pair hne1]
      have hk : (P ∩ S c.castSucc).card = (A.1 ∩ P).card + (B.1 ∩ P).card := by
        have hu : P ∩ S c.castSucc = (A.1 ∩ P) ∪ (B.1 ∩ P) := by
          rw [hSAB]; ext x; simp only [mem_inter, mem_union]; tauto
        have hd : Disjoint (A.1 ∩ P) (B.1 ∩ P) := disjoint_left.mpr fun x h1 h2 =>
          disjoint_left.mp hABd (mem_inter.mp h1).1 (mem_inter.mp h2).1
        rw [hu, card_union_of_disjoint hd]
      have ha3 : (A.1 ∩ P).card ≤ 3 := by calc (A.1 ∩ P).card ≤ A.1.card := card_le_card inter_subset_left
                                             _ = 3 := hc3_card A.1 A.2
      have hb3' : (B.1 ∩ P).card ≤ 3 := by calc (B.1 ∩ P).card ≤ B.1.card := card_le_card inter_subset_left
                                              _ = 3 := hc3_card B.1 B.2
      dsimp only; rw [hk]
      rcases (show (A.1 ∩ P).card = 0 ∨ (A.1 ∩ P).card = 1 ∨ (A.1 ∩ P).card = 2 ∨ (A.1 ∩ P).card = 3 by omega) with
        ha | ha | ha | ha <;>
      rcases (show (B.1 ∩ P).card = 0 ∨ (B.1 ∩ P).card = 1 ∨ (B.1 ∩ P).card = 2 ∨ (B.1 ∩ P).card = 3 by omega) with
        hb | hb | hb | hb <;> simp [ha, hb]
    calc ∑ c : Fin 6, 2 * (let k := (P ∩ S c.castSucc).card;
          if k ≤ 2 then 0 else if k = 3 then 1 else if k = 4 then 2 else 4)
        ≤ ∑ c : Fin 6, ∑ b ∈ L3.filter (fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c.castSucc),
            (b ∩ P).card * ((b ∩ P).card - 1) := sum_le_sum fun c _ => h_f c
      _ = ∑ b ∈ univ.biUnion (fun c : Fin 6 => L3.filter (fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c.castSucc)),
            (b ∩ P).card * ((b ∩ P).card - 1) := by
          rw [sum_biUnion]
          intro c1 _ c2 _ hne
          rw [Function.onFun, disjoint_left]
          intro b h1 h2
          obtain ⟨_, hb1, hc1⟩ := mem_filter.mp h1
          obtain ⟨_, _, hc2⟩ := mem_filter.mp h2
          exact hne (Fin.castSucc_inj.mp (hc1.symm.trans hc2))
      _ ≤ ∑ b ∈ L3, (b ∩ P).card * ((b ∩ P).card - 1) :=
          sum_le_sum_of_subset (biUnion_subset.mpr fun _ _ => filter_subset _ _)
  -- 2. h_v <= d3 v for all v in P
  have hh_le_d3 : ∀ v ∈ P, (N3 v ∩ S 6).card ≤ d3 v := by
    intro v hv
    have hv_not_T6 : v ∉ T6.1 := fun h => disjoint_left.mp hdisj6 (hT6S ▸ h) hv
    have hex : ∀ x ∈ N3 v ∩ S 6, ∃ b ∈ L3.filter (fun b => v ∈ b), x ∈ b := by
      intro x hx
      have hxN := (mem_inter.mp hx).1
      obtain ⟨b, hb, hxb⟩ := mem_biUnion.mp (mem_erase.mp hxN).2
      exact ⟨b, hb, hxb⟩
    choose f hf_mem hxf using hex
    refine card_le_card_of_injOn (fun x => if h : x ∈ N3 v ∩ S 6 then f x h else ∅) ?_ ?_
    · intro x hx
      have hx' : x ∈ N3 v ∩ S 6 := mem_coe.mp hx
      simp only [hx', ↓reduceDIte]; exact mem_coe.mpr (hf_mem x hx')
    · intro x1 hx1 x2 hx2 heq
      have hx1' : x1 ∈ N3 v ∩ S 6 := mem_coe.mp hx1
      have hx2' : x2 ∈ N3 v ∩ S 6 := mem_coe.mp hx2
      simp only [hx1', hx2', ↓reduceDIte] at heq
      by_contra hne
      have hx1T : x1 ∈ T6.1 := hT6S ▸ (mem_inter.mp hx1').2
      have hx2T : x2 ∈ T6.1 := hT6S ▸ (mem_inter.mp hx2').2
      have hb1L : f x1 hx1' ∈ L := (mem_filter.mp (mem_filter.mp (hf_mem x1 hx1')).1).1
      have hT6L : T6.1 ∈ L := (mem_filter.mp T6.2).1
      have hb1_ne_T6 : f x1 hx1' ≠ T6.1 := fun h => hv_not_T6 (h ▸ (mem_filter.mp (hf_mem x1 hx1')).2)
      have hsub : ({x1, x2} : Finset (Fin 13)) ⊆ f x1 hx1' ∩ T6.1 := by
        intro y hy; simp only [mem_insert, mem_singleton] at hy
        rcases hy with hy1 | hy2
        · rw [hy1]; exact mem_inter.mpr ⟨hxf x1 hx1', hx1T⟩
        · rw [hy2]; exact mem_inter.mpr ⟨heq ▸ hxf x2 hx2', hx2T⟩
      have hc2 := card_le_card hsub
      rw [card_pair hne] at hc2
      have := hlin (f x1 hx1') hb1L T6.1 hT6L hb1_ne_T6; omega
  -- 3. Sum of h_v over P >= 2 * (sum_{x in S 6} d3 x) - 18
  have hsum_h_lb : 2 * (∑ x ∈ S 6, d3 x) ≤ ∑ v ∈ P, (N3 v ∩ S 6).card + 18 := by
    have hsymm : ∀ v x : Fin 13, x ∈ N3 v ↔ v ∈ N3 x := by
      intro v x; simp only [N3, mem_erase, mem_biUnion, id_eq, mem_filter]
      constructor
      · rintro ⟨hxv, b, ⟨hb, hvb⟩, hxb⟩; exact ⟨hxv.symm, b, ⟨hb, hxb⟩, hvb⟩
      · rintro ⟨hvx, b, ⟨hb, hxb⟩, hvb⟩; exact ⟨hvx.symm, b, ⟨hb, hvb⟩, hxb⟩
    have hcomm : ∑ v ∈ P, (N3 v ∩ S 6).card = ∑ x ∈ S 6, (N3 x ∩ P).card := by
      simp only [card_eq_sum_ones]
      have h1 : ∀ v, ∑ _x ∈ N3 v ∩ S 6, 1 = ∑ x ∈ S 6, if x ∈ N3 v then 1 else 0 := fun v => by
        rw [← sum_filter]; congr 1; ext x; simp [and_comm]
      have h2 : ∀ x, ∑ _v ∈ N3 x ∩ P, 1 = ∑ v ∈ P, if v ∈ N3 x then 1 else 0 := fun x => by
        rw [← sum_filter]; congr 1; ext v; simp [and_comm]
      simp only [h1, h2]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun x _ => sum_congr rfl fun v _ => by simp only [hsymm]
    rw [hcomm]
    have hT6_sub : S 6 ⊆ Pᶜ := fun x hx => mem_compl.mpr (disjoint_left.mp hdisj6 hx)
    have hPc_diff : (Pᶜ \ S 6).card = 4 := by
      rw [card_sdiff_of_subset hT6_sub, hPc7, hScard 6]; decide
    have hper_x : ∀ x ∈ S 6, 2 * d3 x ≤ (N3 x ∩ P).card + 6 := by
      intro x hx
      have hN_card : (N3 x).card = 2 * d3 x := N3_card_eq_two_mul_d3 L hlin hb3 x
      have hxT : x ∈ T6.1 := hT6S ▸ hx
      have hT6e_sub : T6.1.erase x ⊆ N3 x := by
        intro y hy
        have h1 := mem_erase.mp hy
        exact mem_erase.mpr ⟨h1.1, mem_biUnion.mpr ⟨T6.1, mem_filter.mpr ⟨T6.2, hxT⟩, h1.2⟩⟩
      have hN_sub : N3 x ⊆ (N3 x ∩ P) ∪ (Pᶜ \ S 6) ∪ T6.1.erase x := by
        intro y hy
        by_cases hyP : y ∈ P
        · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hy, hyP⟩))
        · by_cases hyS : y ∈ S 6
          · exact mem_union_right _ (mem_erase.mpr ⟨(mem_erase.mp hy).1, hT6S ▸ hyS⟩)
          · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨mem_compl.mpr hyP, hyS⟩))
      have hT6e_card : (T6.1.erase x).card = 2 := by rw [card_erase_of_mem hxT, hc3_card T6.1 T6.2]
      have hle := card_le_card hN_sub
      have h1 := card_union_le ((N3 x ∩ P) ∪ (Pᶜ \ S 6)) (T6.1.erase x)
      have h2 := card_union_le (N3 x ∩ P) (Pᶜ \ S 6)
      omega
    have hsum_x := sum_le_sum hper_x
    rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, hScard 6] at hsum_x
    simpa using hsum_x
  -- 4. Universal hit bound: helper showing |{c : Fin 7 | x in S c}| = d3 x
  have hcol_cnt : ∀ x : Fin 13, (univ.filter fun c : Fin 7 => x ∈ S c).card = d3 x := by
    intro x
    have h1 : ∀ b ∈ L3.filter (fun b => x ∈ b), ∃ hb : b ∈ L3, True := fun b hb => ⟨(mem_filter.mp hb).1, trivial⟩
    refine card_bij (fun c hc => ((hS c x).mp (mem_filter.mp hc).2).choose.1) ?_ ?_ ?_
    · intro c hc
      have hspec := ((hS c x).mp (mem_filter.mp hc).2).choose_spec
      exact mem_filter.mpr ⟨((hS c x).mp (mem_filter.mp hc).2).choose.2, hspec.2⟩
    · intro c1 hc1 c2 hc2 heq
      have hs1 := ((hS c1 x).mp (mem_filter.mp hc1).2).choose_spec
      have hs2 := ((hS c2 x).mp (mem_filter.mp hc2).2).choose_spec
      have hsub : ((hS c1 x).mp (mem_filter.mp hc1).2).choose = ((hS c2 x).mp (mem_filter.mp hc2).2).choose :=
        Subtype.ext heq
      rw [← hs1.1, ← hs2.1, hsub]
    · intro b hb
      have hbL := (mem_filter.mp hb).1; have hxb := (mem_filter.mp hb).2
      let A : ↑L3 := ⟨b, hbL⟩
      have hxS : x ∈ S (c3 A) := (hS (c3 A) x).mpr ⟨A, rfl, hxb⟩
      refine ⟨c3 A, mem_filter.mpr ⟨mem_univ _, hxS⟩, ?_⟩
      set B := ((hS (c3 A) x).mp hxS).choose
      have hBs := ((hS (c3 A) x).mp hxS).choose_spec
      by_contra hne
      exact hc3 B A (fun h => hne (congrArg Subtype.val h)) ⟨x, mem_inter.mpr ⟨hBs.2, hxb⟩⟩ hBs.1
  -- Double-count hit(v, c) over c < 6 with v not in S c (takes the per-vertex d3 - 1_{S 6} lower bound)
  have hhit_of_lb : ∀ v ∈ P,
      2 + d3 v * (2 + (d3 v - 1)) + ∑ x ∈ N3 v, (if x ∈ S 6 then 1 else 0) ≤ ∑ x ∈ N3 v, d3 x →
      2 ≤ ∑ c ∈ univ.filter (fun c : Fin 6 => v ∉ S c.castSucc),
        (N3 v ∩ S c.castSucc).card := by
    intro v hv hlb
    have hv_not6 : v ∉ S 6 := fun h => disjoint_left.mp hdisj6 h hv
    have hcomm : ∑ c ∈ univ.filter (fun c : Fin 6 => v ∉ S c.castSucc), (N3 v ∩ S c.castSucc).card =
        ∑ x ∈ N3 v, (univ.filter fun c : Fin 6 => v ∉ S c.castSucc ∧ x ∈ S c.castSucc).card := by
      simp only [card_eq_sum_ones]
      have h1 : ∀ c : Fin 6, ∑ _x ∈ N3 v ∩ S c.castSucc, 1 = ∑ x ∈ N3 v, if x ∈ S c.castSucc then 1 else 0 := fun c => by
        rw [← sum_filter, filter_mem_eq_inter]
      have h2 : ∀ x, ∑ _c ∈ univ.filter (fun c : Fin 6 => v ∉ S c.castSucc ∧ x ∈ S c.castSucc), 1 =
          ∑ c ∈ univ.filter (fun c : Fin 6 => v ∉ S c.castSucc), if x ∈ S c.castSucc then 1 else 0 := fun x => by
        rw [← sum_filter]; congr 1; ext c; simp
      simp only [h1, h2]
      exact Finset.sum_comm
    rw [hcomm]
    have hdecomp : ∀ x : Fin 13,
        (univ.filter fun c : Fin 6 => v ∉ S c.castSucc ∧ x ∈ S c.castSucc).card +
        (univ.filter fun c : Fin 6 => v ∈ S c.castSucc ∧ x ∈ S c.castSucc).card +
        (if x ∈ S 6 then 1 else 0) = d3 x := by
      intro x
      rw [← hcol_cnt x]
      have hsplit7 : (univ.filter fun c : Fin 7 => x ∈ S c) =
          ((univ.filter fun c : Fin 6 => x ∈ S c.castSucc).map Fin.castSuccEmb) ∪
          (if x ∈ S 6 then {6} else ∅) := by
        ext c; simp only [mem_filter, mem_univ, true_and, mem_union, mem_map, Fin.castSuccEmb_apply]
        by_cases hc6 : c = 6
        · subst hc6; constructor
          · intro h; right; simp [h]
          · rintro (⟨a, _, ha⟩ | h)
            · exact absurd (congrArg Fin.val ha) (by have := a.2; simp; omega)
            · split_ifs at h with hx; exact hx; simp at h
        · have hlt : c.1 < 6 := by
            have := c.2
            have hne : c.1 ≠ 6 := fun h => hc6 (Fin.ext h)
            omega
          constructor
          · intro h; left; exact ⟨⟨c.1, hlt⟩, h, Fin.ext rfl⟩
          · rintro (⟨a, ha, rfl⟩ | h); exact ha
            split_ifs at h <;> simp_all
      have hdisj7 : Disjoint ((univ.filter fun c : Fin 6 => x ∈ S c.castSucc).map Fin.castSuccEmb)
          (if x ∈ S 6 then {6} else ∅) := disjoint_left.mpr fun c h1 h2 => by
        obtain ⟨a, _, rfl⟩ := mem_map.mp h1
        split_ifs at h2 with hx
        · exact absurd (congrArg Fin.val (mem_singleton.mp h2)) (by have := a.2; simp; omega)
        · simp at h2
      have hpart6 : (univ.filter fun c : Fin 6 => x ∈ S c.castSucc).card =
          (univ.filter fun c : Fin 6 => v ∉ S c.castSucc ∧ x ∈ S c.castSucc).card +
          (univ.filter fun c : Fin 6 => v ∈ S c.castSucc ∧ x ∈ S c.castSucc).card := by
        rw [← card_union_of_disjoint (disjoint_left.mpr fun c h1 h2 =>
          (mem_filter.mp h1).2.1 (mem_filter.mp h2).2.1)]
        congr 1; ext c; simp only [mem_union, mem_filter, mem_univ, true_and]; tauto
      rw [hsplit7, card_union_of_disjoint hdisj7, card_map, hpart6]
      split_ifs <;> simp
    have hsum_decomp := sum_congr rfl (fun x (_ : x ∈ N3 v) => hdecomp x)
    simp only [sum_add_distrib] at hsum_decomp
    have hmid_swap : ∑ x ∈ N3 v, (univ.filter fun c : Fin 6 => v ∈ S c.castSucc ∧ x ∈ S c.castSucc).card =
        ∑ c ∈ univ.filter (fun c : Fin 6 => v ∈ S c.castSucc), (N3 v ∩ S c.castSucc).card := by
      simp only [card_eq_sum_ones]
      have h1 : ∀ x, ∑ _c ∈ univ.filter (fun c : Fin 6 => v ∈ S c.castSucc ∧ x ∈ S c.castSucc), 1 =
          ∑ c ∈ univ.filter (fun c : Fin 6 => v ∈ S c.castSucc), if x ∈ S c.castSucc then 1 else 0 := fun x => by
        rw [← sum_filter]; congr 1; ext c; simp
      have h2 : ∀ c : Fin 6, ∑ _x ∈ N3 v ∩ S c.castSucc, 1 = ∑ x ∈ N3 v, if x ∈ S c.castSucc then 1 else 0 := fun c => by
        rw [← sum_filter, filter_mem_eq_inter]
      simp only [h1, h2]
      exact Finset.sum_comm
    have hmid_per_c : ∀ c ∈ univ.filter (fun c : Fin 6 => v ∈ S c.castSucc),
        (N3 v ∩ S c.castSucc).card ≤ 2 + (d3 v - 1) := by
      intro c hc
      have hvSc : v ∈ S c.castSucc := (mem_filter.mp hc).2
      obtain ⟨A, B, hne, hAc, hBc, hABd, hSAB⟩ := hbig_cls c
      have hAB_case : ∃ T1 T2 : ↑L3, v ∈ T1.1 ∧ v ∉ T2.1 ∧ Disjoint T1.1 T2.1 ∧ S c.castSucc = T1.1 ∪ T2.1 := by
        rw [hSAB, mem_union] at hvSc
        rcases hvSc with hvA | hvB
        · exact ⟨A, B, hvA, fun h => disjoint_left.mp hABd hvA h, hABd, hSAB⟩
        · exact ⟨B, A, hvB, fun h => disjoint_left.mp hABd h hvB, hABd.symm, by rw [hSAB, union_comm]⟩
      obtain ⟨T1, T2, hvT1, hvnotT2, hT12, hST⟩ := hAB_case
      have hsub : N3 v ∩ S c.castSucc ⊆ T1.1.erase v ∪ (N3 v ∩ T2.1) := by
        intro x hx; rw [hST] at hx
        rcases mem_union.mp (mem_inter.mp hx).2 with hx1 | hx2
        · exact mem_union_left _ (mem_erase.mpr ⟨(mem_erase.mp (mem_inter.mp hx).1).1, hx1⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp hx).1, hx2⟩)
      have hT1e : (T1.1.erase v).card = 2 := by rw [card_erase_of_mem hvT1, hc3_card T1.1 T1.2]
      have hT2_le : (N3 v ∩ T2.1).card ≤ d3 v - 1 := by
        have hT1_in : T1.1 ∈ L3.filter (fun b => v ∈ b) := mem_filter.mpr ⟨T1.2, hvT1⟩
        have hex : ∀ x ∈ N3 v ∩ T2.1, ∃ b ∈ (L3.filter fun b => v ∈ b).erase T1.1, x ∈ b := by
          intro x hx
          obtain ⟨b, hb, hxb⟩ := mem_biUnion.mp (mem_erase.mp (mem_inter.mp hx).1).2
          have hb_ne : b ≠ T1.1 := fun h => disjoint_left.mp hT12 (h ▸ hxb) (mem_inter.mp hx).2
          exact ⟨b, mem_erase.mpr ⟨hb_ne, hb⟩, hxb⟩
        choose f hf_mem hxf using hex
        have hinj := card_le_card_of_injOn (fun x => if h : x ∈ N3 v ∩ T2.1 then f x h else ∅)
          (fun x hx => by
            have hx' : x ∈ N3 v ∩ T2.1 := mem_coe.mp hx
            simp only [hx', ↓reduceDIte]; exact mem_coe.mpr (hf_mem x hx'))
          (fun x1 hx1 x2 hx2 heq => by
            have hx1' : x1 ∈ N3 v ∩ T2.1 := mem_coe.mp hx1
            have hx2' : x2 ∈ N3 v ∩ T2.1 := mem_coe.mp hx2
            simp only [hx1', hx2', ↓reduceDIte] at heq
            by_contra hne
            have hb1L : f x1 hx1' ∈ L := (mem_filter.mp (mem_filter.mp (mem_erase.mp (hf_mem x1 hx1')).2).1).1
            have hT2L : T2.1 ∈ L := (mem_filter.mp T2.2).1
            have hb1_ne_T2 : f x1 hx1' ≠ T2.1 := fun h => hvnotT2 (h ▸ (mem_filter.mp (mem_erase.mp (hf_mem x1 hx1')).2).2)
            have hsub2 : ({x1, x2} : Finset (Fin 13)) ⊆ f x1 hx1' ∩ T2.1 := by
              intro y hy; simp only [mem_insert, mem_singleton] at hy
              rcases hy with hy1 | hy2
              · rw [hy1]; exact mem_inter.mpr ⟨hxf x1 hx1', (mem_inter.mp hx1').2⟩
              · rw [hy2]; exact mem_inter.mpr ⟨heq ▸ hxf x2 hx2', (mem_inter.mp hx2').2⟩
            have hc2 := card_le_card hsub2
            rw [card_pair hne] at hc2
            have := hlin (f x1 hx1') hb1L T2.1 hT2L hb1_ne_T2; omega)
        rw [card_erase_of_mem hT1_in] at hinj
        exact hinj
      calc (N3 v ∩ S c.castSucc).card
          ≤ (T1.1.erase v ∪ (N3 v ∩ T2.1)).card := card_le_card hsub
        _ ≤ (T1.1.erase v).card + (N3 v ∩ T2.1).card := card_union_le _ _
        _ ≤ 2 + (d3 v - 1) := by omega
    have hcnt6 : (univ.filter fun c : Fin 6 => v ∈ S c.castSucc).card = d3 v := by
      have h1 := hcol_cnt v
      have heq : (univ.filter fun c : Fin 7 => v ∈ S c) =
          (univ.filter fun c : Fin 6 => v ∈ S c.castSucc).map Fin.castSuccEmb := by
        ext c; simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castSuccEmb_apply]
        constructor
        · intro hvS
          have hne6 : c.1 ≠ 6 := fun h => hv_not6 ((Fin.ext h : c = 6) ▸ hvS)
          have hlt : c.1 < 6 := by have := c.2; omega
          exact ⟨⟨c.1, hlt⟩, hvS, Fin.ext rfl⟩
        · rintro ⟨a, ha, rfl⟩; exact ha
      rw [heq, card_map] at h1; exact h1
    have hmid_le : ∑ c ∈ univ.filter (fun c : Fin 6 => v ∈ S c.castSucc), (N3 v ∩ S c.castSucc).card ≤
        d3 v * (2 + (d3 v - 1)) := by
      calc ∑ c ∈ univ.filter (fun c : Fin 6 => v ∈ S c.castSucc), (N3 v ∩ S c.castSucc).card
          ≤ ∑ _c ∈ univ.filter (fun c : Fin 6 => v ∈ S c.castSucc), (2 + (d3 v - 1)) := sum_le_sum hmid_per_c
        _ = d3 v * (2 + (d3 v - 1)) := by rw [sum_const, smul_eq_mul, hcnt6]
    rw [hmid_swap] at hsum_decomp
    have hgoal_eq : ∑ x ∈ N3 v, (univ.filter fun c : Fin 6 => v ∉ S c.castSucc ∧ x ∈ S c.castSucc).card +
        ∑ c ∈ univ.filter (fun c : Fin 6 => v ∈ S c.castSucc), (N3 v ∩ S c.castSucc).card +
        ∑ x ∈ N3 v, (if x ∈ S 6 then 1 else 0) = ∑ x ∈ N3 v, d3 x := hsum_decomp
    omega
  -- 5. Case split on ∑_{v in P} d3 v = 11 (A2 -> H1) vs 12 (A1 -> H2 or H3)
  by_cases hA2 : ∑ v ∈ P, d3 v = 11
  · have hsum_H28 : ∑ x ∈ Pᶜ, d3 x = 28 := by omega
    have hd_H4 : ∀ x ∈ Pᶜ, d3 x = 4 := by
      intro x hx; by_contra hne
      have hlt : d3 x ≤ 3 := by have := (hd_H x hx).2; omega
      have hle : ∑ y ∈ Pᶜ, d3 y ≤ 27 := by
        calc ∑ y ∈ Pᶜ, d3 y = d3 x + ∑ y ∈ Pᶜ.erase x, d3 y := (add_sum_erase Pᶜ d3 hx).symm
          _ ≤ 3 + ∑ _y ∈ Pᶜ.erase x, 4 := Nat.add_le_add hlt (sum_le_sum fun y hy => (hd_H y (mem_erase.mp hy).2).2)
          _ = 27 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hx, hPc7]
      omega
    have hex_v0 : ∃ v0 ∈ P, d3 v0 = 1 ∧ ∀ v ∈ P, v ≠ v0 → d3 v = 2 := by
      have hex1 : ∃ v0 ∈ P, d3 v0 < 2 := by
        by_contra hall2; push Not at hall2
        have hge : 12 ≤ ∑ v ∈ P, d3 v := by
          calc 12 = ∑ _v ∈ P, 2 := by rw [sum_const, smul_eq_mul, hP6]
            _ ≤ ∑ v ∈ P, d3 v := sum_le_sum hall2
        omega
      obtain ⟨v0, hv0P, hv0lt⟩ := hex1
      have hrest_le : ∑ v ∈ P.erase v0, d3 v ≤ 10 := by
        calc ∑ v ∈ P.erase v0, d3 v ≤ ∑ _v ∈ P.erase v0, 2 := sum_le_sum fun v hv => hd_P v (mem_erase.mp hv).2
          _ = 10 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hv0P, hP6]
      have hadd := add_sum_erase P d3 hv0P
      have hv0_eq1 : d3 v0 = 1 := by omega
      have hrest_eq10 : ∑ v ∈ P.erase v0, d3 v = 10 := by omega
      refine ⟨v0, hv0P, hv0_eq1, fun v hv hne => ?_⟩
      by_contra hne2
      have hlt : d3 v ≤ 1 := by have := hd_P v hv; omega
      have hmem : v ∈ P.erase v0 := mem_erase.mpr ⟨hne, hv⟩
      have hle9 : ∑ u ∈ P.erase v0, d3 u ≤ 9 := by
        calc ∑ u ∈ P.erase v0, d3 u = d3 v + ∑ u ∈ (P.erase v0).erase v, d3 u := (add_sum_erase _ d3 hmem).symm
          _ ≤ 1 + ∑ _u ∈ (P.erase v0).erase v, 2 := Nat.add_le_add hlt (sum_le_sum fun u hu => hd_P u (mem_erase.mp (mem_erase.mp hu).2).2)
          _ = 9 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hmem, card_erase_of_mem hv0P, hP6]
      omega
    obtain ⟨v0, hv0P, hv0_d1, hv_rest2⟩ := hex_v0
    have hhit_A2 : ∀ v ∈ P, 2 ≤ ∑ c ∈ univ.filter (fun c : Fin 6 => v ∉ S c.castSucc),
        (N3 v ∩ S c.castSucc).card := by
      intro v hv
      refine hhit_of_lb v hv ?_
      have hNcard : (N3 v).card = 2 * d3 v := N3_card_eq_two_mul_d3 L hlin hb3 v
      by_cases hvv0 : v = v0
      · subst hvv0
        have hper : ∀ x ∈ N3 v, 2 + (if x ∈ S 6 then 1 else 0) ≤ d3 x := by
          intro x hx
          have hxv : x ≠ v := (mem_erase.mp hx).1
          by_cases hxP : x ∈ P
          · have hxnot6 : x ∉ S 6 := fun h => disjoint_left.mp hdisj6 h hxP
            rw [if_neg hxnot6, hv_rest2 x hxP hxv]
          · have hx4 := hd_H4 x (mem_compl.mpr hxP)
            split_ifs <;> omega
        have hsum := sum_le_sum hper
        rw [sum_add_distrib, sum_const, smul_eq_mul, hNcard, hv0_d1] at hsum
        rw [hv0_d1]; omega
      · have hdv2 : d3 v = 2 := hv_rest2 v hv hvv0
        -- Show ∃ y ∈ N3 v, y ∈ Pᶜ (else both triples through v lie in P, giving ∑ ePP ≥ 12 > 8!)
        have hexH : ∃ y ∈ N3 v, y ∈ Pᶜ := by
          by_contra hnoH; push Not at hnoH
          have hsubP : ∀ b ∈ L3.filter (fun b => v ∈ b), b ⊆ P := by
            intro b hb x hxb
            by_cases hxv : x = v
            · exact hxv ▸ hv
            · exact of_not_not (mem_compl.not.mp (hnoH x (mem_erase.mpr ⟨hxv, mem_biUnion.mpr ⟨b, hb, hxb⟩⟩)))
          have hge12 : 12 ≤ ∑ b ∈ L3, (b ∩ P).card * ((b ∩ P).card - 1) := by
            calc 12 = ∑ _b ∈ L3.filter (fun b => v ∈ b), 6 := by
                    rw [sum_const, smul_eq_mul]; change 12 = d3 v * 6; rw [hdv2]
              _ = ∑ b ∈ L3.filter (fun b => v ∈ b), (b ∩ P).card * ((b ∩ P).card - 1) := sum_congr rfl fun b hb => by
                  have hbp : b ∩ P = b := inter_eq_left.mpr (hsubP b hb)
                  rw [hbp, hc3_card b (mem_filter.mp hb).1]
              _ ≤ ∑ b ∈ L3, (b ∩ P).card * ((b ∩ P).card - 1) := sum_le_sum_of_subset (filter_subset _ _)
          dsimp only [d3] at hA2 hsum_H28; omega
        obtain ⟨yH, hyH_N, hyH_Pc⟩ := hexH
        have hyH_lb : 3 + (if yH ∈ S 6 then 1 else 0) ≤ d3 yH := by
          have := hd_H4 yH hyH_Pc; split_ifs <;> omega
        have hper : ∀ x ∈ (N3 v).erase yH,
            (if x = v0 then 1 else 2) + (if x ∈ S 6 then 1 else 0) ≤ d3 x := by
          intro x hx
          by_cases hxv0 : x = v0
          · have hnot6 : v0 ∉ S 6 := fun h => disjoint_left.mp hdisj6 h hv0P
            rw [if_pos hxv0, hxv0, if_neg hnot6, hv0_d1]
          · rw [if_neg hxv0]
            by_cases hxP : x ∈ P
            · have hnot6 : x ∉ S 6 := fun h => disjoint_left.mp hdisj6 h hxP
              rw [if_neg hnot6, hv_rest2 x hxP hxv0]
            · have := hd_H4 x (mem_compl.mpr hxP); split_ifs <;> omega
        have hsum_er := sum_le_sum hper
        rw [sum_add_distrib] at hsum_er
        have hsum_12 : 5 ≤ ∑ x ∈ (N3 v).erase yH, (if x = v0 then 1 else 2) := by
          have hcard_er : ((N3 v).erase yH).card = 3 := by rw [card_erase_of_mem hyH_N, hNcard, hdv2]
          by_cases hv0_in : v0 ∈ (N3 v).erase yH
          · rw [← add_sum_erase _ _ hv0_in, if_pos rfl]
            have hrest : ∑ x ∈ ((N3 v).erase yH).erase v0, (if x = v0 then 1 else 2) = 4 := by
              rw [sum_congr rfl (fun x hx => if_neg (mem_erase.mp hx).1), sum_const, smul_eq_mul,
                  card_erase_of_mem hv0_in, hcard_er]
            omega
          · have hrest : ∑ x ∈ (N3 v).erase yH, (if x = v0 then 1 else 2) = 6 := by
              rw [sum_congr rfl (fun x hx => if_neg (by rintro rfl; exact hv0_in hx)), sum_const, smul_eq_mul, hcard_er]
            omega
        have hadd1 := add_sum_erase (N3 v) d3 hyH_N
        have hadd2 := add_sum_erase (N3 v) (fun x => if x ∈ S 6 then 1 else 0) hyH_N
        rw [hdv2]; omega
    have hsum_S6 : ∑ x ∈ S 6, d3 x = 12 := by
      rw [sum_congr rfl (fun x hx => hd_H4 x (mem_compl.mpr (disjoint_left.mp hdisj6 hx))),
          sum_const, smul_eq_mul, hScard 6]; decide
    have hepp_A2 : ∑ c : Fin 6, (let k := (P ∩ S c.castSucc).card;
        if k ≤ 2 then 0 else if k = 3 then 1 else if k = 4 then 2 else 4) ≤ 4 := by
      dsimp only [d3] at hA2 hsum_H28; omega
    have hsum_h_A2 : 6 ≤ ∑ v ∈ P, (N3 v ∩ S 6).card := by omega
    exact hH1 L hsize hlin hcov hb3 hMcore hL13 hd4_ex hd4 hn0_le2
      ⟨c3, S, hc3, hS, hScard, hP6, hall, hdisj6, ⟨v0, hv0P, hv0_d1, hv_rest2⟩,
        hepp_A2, hsum_h_A2, hh_le_d3, hhit_A2⟩
  · have hsum_P12 : ∑ v ∈ P, d3 v = 12 := by omega
    have hsum_H27 : ∑ x ∈ Pᶜ, d3 x = 27 := by omega
    have hd_P2 : ∀ v ∈ P, d3 v = 2 := by
      intro v hv; by_contra hne
      have hlt : d3 v ≤ 1 := by have := hd_P v hv; omega
      have hle11 : ∑ u ∈ P, d3 u ≤ 11 := by
        calc ∑ u ∈ P, d3 u = d3 v + ∑ u ∈ P.erase v, d3 u := (add_sum_erase P d3 hv).symm
          _ ≤ 1 + ∑ _u ∈ P.erase v, 2 := Nat.add_le_add hlt (sum_le_sum fun u hu => hd_P u (mem_erase.mp hu).2)
          _ = 11 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hv, hP6]
      omega
    have hhit_A1 : ∀ v ∈ P, 2 ≤ ∑ c ∈ univ.filter (fun c : Fin 6 => v ∉ S c.castSucc),
        (N3 v ∩ S c.castSucc).card := by
      intro v hv
      refine hhit_of_lb v hv ?_
      have hdv2 : d3 v = 2 := hd_P2 v hv
      have hNcard : (N3 v).card = 4 := by
        have := N3_card_eq_two_mul_d3 L hlin hb3 v
        change (N3 v).card = 2 * d3 v at this
        rw [this, hdv2]
      have hper : ∀ x ∈ N3 v, 2 + (if x ∈ S 6 then 1 else 0) ≤ d3 x := by
        intro x _
        by_cases hxP : x ∈ P
        · have hnot6 : x ∉ S 6 := fun h => disjoint_left.mp hdisj6 h hxP
          rw [if_neg hnot6, hd_P2 x hxP]
        · have := (hd_H x (mem_compl.mpr hxP)).1; split_ifs <;> omega
      have hsum := sum_le_sum hper
      rw [sum_add_distrib, sum_const, smul_eq_mul, hNcard] at hsum
      rw [hdv2]; omega
    have hsum_S6_ge11 : 11 ≤ ∑ x ∈ S 6, d3 x := by
      have hS6_sub : S 6 ⊆ Pᶜ := fun x hx => mem_compl.mpr (disjoint_left.mp hdisj6 hx)
      have hcompl_le : ∑ x ∈ Pᶜ \ S 6, d3 x ≤ 16 := by
        calc ∑ x ∈ Pᶜ \ S 6, d3 x ≤ ∑ _x ∈ Pᶜ \ S 6, 4 := sum_le_sum fun x hx => (hd_H x (mem_sdiff.mp hx).1).2
          _ = 16 := by rw [sum_const, smul_eq_mul, card_sdiff_of_subset hS6_sub, hPc7, hScard 6]; decide
      have hadd := sum_sdiff hS6_sub (f := d3)
      omega
    have hepp_A1 : ∑ c : Fin 6, (let k := (P ∩ S c.castSucc).card;
        if k ≤ 2 then 0 else if k = 3 then 1 else if k = 4 then 2 else 4) ≤ 6 := by
      dsimp only [d3] at hsum_P12 hsum_H27; omega
    have hsum_h_A1 : 4 ≤ ∑ v ∈ P, (N3 v ∩ S 6).card := by omega
    have hh_le2 : ∀ v ∈ P, (N3 v ∩ S 6).card ≤ 2 := fun v hv => (hh_le_d3 v hv).trans (le_of_eq (hd_P2 v hv))
    by_cases hex2 : ∃ v ∈ P, (N3 v ∩ S 6).card = 2
    · exact hH2 L hsize hlin hcov hb3 hMcore hL13 hd4_ex hd4 hn0_le2
        ⟨c3, S, hc3, hS, hScard, hP6, hall, hdisj6, hd_P2,
          hepp_A1, hsum_h_A1, hh_le2, hex2, hhit_A1⟩
    · have hh_le1 : ∀ v ∈ P, (N3 v ∩ S 6).card ≤ 1 := fun v hv => by
        have h1 := hh_le2 v hv
        have h2 : (N3 v ∩ S 6).card ≠ 2 := fun h => hex2 ⟨v, hv, h⟩
        omega
      exact hH3 L hsize hlin hcov hb3 hMcore hL13 hd4_ex hd4 hn0_le2
        ⟨c3, S, hc3, hS, hScard, hP6, hall, hdisj6, hd_P2,
          hepp_A1, hsum_h_A1, hh_le1, hhit_A1⟩

end

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1
