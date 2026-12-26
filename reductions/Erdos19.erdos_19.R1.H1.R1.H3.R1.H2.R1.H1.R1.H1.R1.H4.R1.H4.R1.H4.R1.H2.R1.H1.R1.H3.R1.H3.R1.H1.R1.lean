import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R1`

Splits `|L_3| = 12`, `Δ_3 = 4`, `[6,6,6,6,6,3,3]` `7`-coloring:
- Closes `n_0 = 4` (unique profile `(4,0,0,0,9)`) directly via explicit 7-round matchings leaving
  tight set `⊆ {z_1, z_3}` (`|T| ≤ 2`).
- Splits `n_0 ≤ 3` by `|P|` (`P = {v | d_3(v) ≤ 2}`):
  - `H1`: `|P| ≤ 5` and `n_0 ≤ 3`;
  - `H2`: `|P| = 6`;
  - `H3`: `7 ≤ |P|`.
-/

namespace E19H1R1Helpers

open Finset E19BatchAEngine
open scoped Classical

private lemma sum_d3_eq_36 (L : Finset (Finset (Fin 13)))
    (hb3 : ∀ b ∈ L, b.card ≤ 3)
    (h12 : (L.filter fun b => 3 ≤ b.card).card = 12) :
    ∑ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 36 := by
  let L3 := L.filter fun b => 3 ≤ b.card
  calc ∑ v : Fin 13, (L3.filter fun b => v ∈ b).card
      = ∑ v : Fin 13, ∑ b ∈ L3, if v ∈ b then 1 else 0 :=
          sum_congr rfl fun v _ => card_filter _ _
    _ = ∑ b ∈ L3, ∑ v : Fin 13, if v ∈ b then 1 else 0 := sum_comm
    _ = ∑ b ∈ L3, b.card := sum_congr rfl fun b _ => by
          rw [← card_filter]; congr 1; ext v; simp
    _ = ∑ _b ∈ L3, 3 := sum_congr rfl fun b hb => by
          have h1 := (mem_filter.mp hb).2
          have h2 := hb3 b (mem_filter.mp hb).1
          omega
    _ = 36 := by rw [sum_const, smul_eq_mul, h12]

private lemma pair_mem_of_d3_zero (L : Finset (Finset (Fin 13)))
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (u w : Fin 13) (huw : u ≠ w)
    (hu0 : ((L.filter fun b => 3 ≤ b.card).filter fun b => u ∈ b).card = 0) :
    ({u, w} : Finset (Fin 13)) ∈ L := by
  obtain ⟨e, heL, hue, hwe⟩ := hcov u w huw
  have he2 : e.card ≤ 2 := by
    by_contra h3
    have hmem : e ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => u ∈ b :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨heL, by omega⟩, hue⟩
    have := card_pos.mpr ⟨e, hmem⟩
    omega
  have hsub : ({u, w} : Finset (Fin 13)) ⊆ e :=
    insert_subset hue (singleton_subset_iff.mpr hwe)
  have heq : ({u, w} : Finset (Fin 13)) = e :=
    eq_of_subset_of_card_le hsub (by rw [card_pair huw]; exact he2)
  rw [heq]; exact heL

set_option maxHeartbeats 1600000 in
lemma close_n0_ge4 (L : Finset (Finset (Fin 13)))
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
    (h12 : (L.filter fun b => 3 ≤ b.card).card = 12)
    (hd4 : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 4)
    (hn0 : 4 ≤ (univ.filter fun v : Fin 13 => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 0).card)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (S : Fin 7 → Finset (Fin 13))
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hS : ∀ c v, v ∈ S c ↔ ∃ A : ↑(L.filter fun b => 3 ≤ b.card), c3 A = c ∧ v ∈ A.1)
    (hScard : ∀ c : Fin 7, (S c).card = if c.1 < 5 then 6 else 3) :
    False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let d3 : Fin 13 → ℕ := fun v => (L3.filter fun b => v ∈ b).card
  let Z0 := univ.filter fun v : Fin 13 => d3 v = 0
  let Q := univ \ Z0
  have hsum36 : ∑ v : Fin 13, d3 v = 36 := sum_d3_eq_36 L hb3 h12
  have hsumQ : ∑ v ∈ Q, d3 v = 36 := by
    have hs := sum_sdiff (subset_univ Z0) (f := d3)
    have hZ0sum : ∑ v ∈ Z0, d3 v = 0 := sum_eq_zero fun v hv => (mem_filter.mp hv).2
    rw [hZ0sum, add_zero] at hs
    exact hs.trans hsum36
  have hQcard_le : Q.card ≤ 9 := by
    have hn0' : 4 ≤ Z0.card := hn0
    have := card_sdiff_add_card_inter (univ : Finset (Fin 13)) Z0
    rw [inter_eq_right.mpr (subset_univ Z0), card_univ, Fintype.card_fin] at this
    change Q.card + Z0.card = 13 at this
    omega
  have hsumQ_le : ∑ v ∈ Q, d3 v ≤ 4 * Q.card := by
    calc ∑ v ∈ Q, d3 v ≤ ∑ _v ∈ Q, 4 := sum_le_sum fun v _ => hd4 v
      _ = 4 * Q.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hQcard : Q.card = 9 := by omega
  have hZ0card : Z0.card = 4 := by
    have := card_sdiff_add_card_inter (univ : Finset (Fin 13)) Z0
    rw [inter_eq_right.mpr (subset_univ Z0), card_univ, Fintype.card_fin] at this
    change Q.card + Z0.card = 13 at this
    omega
  have hQd4 : ∀ v ∈ Q, d3 v = 4 := by
    intro v hv
    by_contra hne
    have hlt : d3 v ≤ 3 := by have hdv : d3 v ≤ 4 := hd4 v; omega
    have hs := sum_erase_add Q d3 hv
    have hrest : ∑ w ∈ Q.erase v, d3 w ≤ 4 * (Q.erase v).card := by
      calc ∑ w ∈ Q.erase v, d3 w ≤ ∑ _w ∈ Q.erase v, 4 := sum_le_sum fun w _ => hd4 w
        _ = 4 * (Q.erase v).card := by rw [sum_const, smul_eq_mul, mul_comm]
    rw [card_erase_of_mem hv, hQcard] at hrest
    omega
  have hS_sub_Q : ∀ c : Fin 7, S c ⊆ Q := by
    intro c v hv
    obtain ⟨A, _, hvA⟩ := (hS c v).mp hv
    refine mem_sdiff.mpr ⟨mem_univ v, fun hvZ => ?_⟩
    have h0 := (mem_filter.mp hvZ).2
    have hpos : 0 < d3 v := card_pos.mpr ⟨A.1, mem_filter.mpr ⟨A.2, hvA⟩⟩
    omega
  let e4 := Z0.equivFinOfCardEq hZ0card
  let z : Fin 4 → Fin 13 := fun i => (e4.symm i).1
  have hz_inj : Function.Injective z := fun i j hij => e4.symm.injective (Subtype.ext hij)
  have hz_mem : ∀ i : Fin 4, z i ∈ Z0 := fun i => (e4.symm i).2
  have hz_d0 : ∀ i : Fin 4, d3 (z i) = 0 := fun i => (mem_filter.mp (hz_mem i)).2
  have hz_ne_Q : ∀ (i : Fin 4) (q : Fin 13), q ∈ Q → z i ≠ q := fun i q hq h =>
    (mem_sdiff.mp hq).2 (h ▸ hz_mem i)
  have hpair_z : ∀ (i : Fin 4) (w : Fin 13), z i ≠ w → ({z i, w} : Finset (Fin 13)) ∈ L :=
    fun i w hne => pair_mem_of_d3_zero L hcov (z i) w hne (hz_d0 i)
  have hU_card : ∀ c : Fin 7, (Q \ S c).card = if c.1 < 5 then 3 else 6 := fun c => by
    rw [card_sdiff_of_subset (hS_sub_Q c), hQcard, hScard c]
    split_ifs <;> omega
  -- Enumerate Q \ S 3 (size 3)
  have hU3_card : (Q \ S 3).card = 3 := by simpa using hU_card 3
  let eU3 := (Q \ S 3).equivFinOfCardEq hU3_card
  let u3 : Fin 3 → Fin 13 := fun i => (eU3.symm i).1
  have hu3_inj : Function.Injective u3 := fun i j hij => eU3.symm.injective (Subtype.ext hij)
  have hu3_mem : ∀ i : Fin 3, u3 i ∈ Q \ S 3 := fun i => (eU3.symm i).2
  have hu3_Q : ∀ i : Fin 3, u3 i ∈ Q := fun i => (mem_sdiff.mp (hu3_mem i)).1
  have hu3_nS : ∀ i : Fin 3, u3 i ∉ S 3 := fun i => (mem_sdiff.mp (hu3_mem i)).2
  -- Build explicit matching on Q \ S 4 (size 3) for z 0, z 2, z 3 avoiding N 3:
  -- z 0 avoids u3 0; z 2 avoids u3 2; z 3 avoids nothing.
  have hU4_card : (Q \ S 4).card = 3 := by simpa using hU_card 4
  have hU4_pick : ∃ w0 w2 w3 : Fin 13,
      w0 ∈ Q \ S 4 ∧ w2 ∈ Q \ S 4 ∧ w3 ∈ Q \ S 4 ∧
      w0 ≠ w2 ∧ w0 ≠ w3 ∧ w2 ≠ w3 ∧ w0 ≠ u3 0 ∧ w2 ≠ u3 2 := by
    let U4 := Q \ S 4
    have hU4c : U4.card = 3 := hU4_card
    have h0_ne : (U4.erase (u3 0)).Nonempty := by
      have : 2 ≤ (U4.erase (u3 0)).card := by
        by_cases hm : u3 0 ∈ U4
        · rw [card_erase_of_mem hm]; omega
        · rw [erase_eq_of_notMem hm]; omega
      exact card_pos.mp (by omega)
    have hex_w0 : ∃ w0 ∈ U4, w0 ≠ u3 0 ∧ (u3 2 ∈ U4 → w0 = u3 2) := by
      by_cases h2in : u3 2 ∈ U4
      · exact ⟨u3 2, h2in, fun h => absurd (hu3_inj h) (by decide), fun _ => rfl⟩
      · obtain ⟨w0, hw0⟩ := h0_ne
        exact ⟨w0, (mem_erase.mp hw0).2, (mem_erase.mp hw0).1, fun h => absurd h h2in⟩
    obtain ⟨w0, hw0U, hw0_ne0, hw0_u2⟩ := hex_w0
    have hrem2_card : (U4.erase w0).card = 2 := by rw [card_erase_of_mem hw0U]; omega
    obtain ⟨w2, w3, hw23, hrem2_eq⟩ := card_eq_two.mp hrem2_card
    have hw2_mem : w2 ∈ U4.erase w0 := by rw [hrem2_eq]; exact mem_insert_self _ _
    have hw3_mem : w3 ∈ U4.erase w0 := by rw [hrem2_eq]; exact mem_insert_of_mem (mem_singleton_self _)
    have hw2_ne2 : w2 ≠ u3 2 := by
      intro heq
      have h2in : u3 2 ∈ U4 := heq ▸ (mem_erase.mp hw2_mem).2
      have h0eq : w0 = u3 2 := hw0_u2 h2in
      exact (mem_erase.mp hw2_mem).1 (heq.trans h0eq.symm)
    exact ⟨w0, w2, w3, hw0U, (mem_erase.mp hw2_mem).2, (mem_erase.mp hw3_mem).2,
      (mem_erase.mp hw2_mem).1.symm, (mem_erase.mp hw3_mem).1.symm, hw23, hw0_ne0, hw2_ne2⟩
  obtain ⟨w0, w2, w3, hw0U, hw2U, hw3U, hw02, hw03, hw23, hw0_ne0, hw2_ne2⟩ := hU4_pick
  -- Helper: pick an element of A \ B when B.card < A.card
  have hpick : ∀ (A B : Finset (Fin 13)), B.card < A.card → ∃ x ∈ A, x ∉ B := fun A B hlt => by
    have hpos : 0 < (A \ B).card := by
      have := card_sdiff_add_card_inter A B
      have := card_le_card (inter_subset_right (s₁ := A) (s₂ := B))
      omega
    obtain ⟨x, hx⟩ := card_pos.mp hpos
    exact ⟨x, (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
  -- Pick a0, a1, a2, a3 ∈ Q \ S 5 (size 6) avoiding N 3 and N 4
  have hU5_card : (Q \ S 5).card = 6 := by simpa using hU_card 5
  obtain ⟨a0, ha0U, ha0B⟩ := hpick (Q \ S 5) {u3 0, w0} (by
    have := card_le_card (Subset.rfl : ({u3 0, w0} : Finset (Fin 13)) ⊆ {u3 0, w0})
    have : ({u3 0, w0} : Finset (Fin 13)).card ≤ 2 := card_insert_le _ _ |>.trans (by simp)
    omega)
  obtain ⟨a2, ha2U, ha2B⟩ := hpick (Q \ S 5) {u3 2, w2, a0} (by
    have : ({u3 2, w2, a0} : Finset (Fin 13)).card ≤ 3 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1)
    omega)
  obtain ⟨a1, ha1U, ha1B⟩ := hpick (Q \ S 5) {u3 1, a0, a2} (by
    have : ({u3 1, a0, a2} : Finset (Fin 13)).card ≤ 3 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1)
    omega)
  obtain ⟨a3, ha3U, ha3B⟩ := hpick (Q \ S 5) {w3, a0, a1, a2} (by
    have : ({w3, a0, a1, a2} : Finset (Fin 13)).card ≤ 4 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right
        ((card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1)) 1)
    omega)
  -- Pick b0, b1, b2, b3 ∈ Q \ S 6 (size 6) avoiding N 3, N 4, N 5
  have hU6_card : (Q \ S 6).card = 6 := by simpa using hU_card 6
  obtain ⟨b0, hb0U, hb0B⟩ := hpick (Q \ S 6) {u3 0, w0, a0} (by
    have : ({u3 0, w0, a0} : Finset (Fin 13)).card ≤ 3 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1)
    omega)
  obtain ⟨b2, hb2U, hb2B⟩ := hpick (Q \ S 6) {u3 2, w2, a2, b0} (by
    have : ({u3 2, w2, a2, b0} : Finset (Fin 13)).card ≤ 4 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right
        ((card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1)) 1)
    omega)
  obtain ⟨b1, hb1U, hb1B⟩ := hpick (Q \ S 6) {u3 1, a1, b0, b2} (by
    have : ({u3 1, a1, b0, b2} : Finset (Fin 13)).card ≤ 4 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right
        ((card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1)) 1)
    omega)
  obtain ⟨b3, hb3U, hb3B⟩ := hpick (Q \ S 6) {w3, a3, b0, b1, b2} (by
    have : ({w3, a3, b0, b1, b2} : Finset (Fin 13)).card ≤ 5 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right
        ((card_insert_le _ _).trans (Nat.add_le_add_right
          ((card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1)) 1)) 1)
    omega)
  simp only [mem_insert, mem_singleton, not_or] at ha0B ha2B ha1B ha3B hb0B hb2B hb1B hb3B
  let N : Fin 7 → Finset (Finset (Fin 13)) := fun c =>
    match c.1 with
    | 0 => {{z 0, z 1}, {z 2, z 3}}
    | 1 => {{z 0, z 2}, {z 1, z 3}}
    | 2 => {{z 0, z 3}, {z 1, z 2}}
    | 3 => {{z 0, u3 0}, {z 1, u3 1}, {z 2, u3 2}}
    | 4 => {{z 0, w0}, {z 2, w2}, {z 3, w3}}
    | 5 => {{z 0, a0}, {z 1, a1}, {z 2, a2}, {z 3, a3}}
    | _ => {{z 0, b0}, {z 1, b1}, {z 2, b2}, {z 3, b3}}
  -- Verify disjointness of pairs within each N c
  have hpair_disj : ∀ (p1 p2 q1 q2 : Fin 13), p1 ≠ q1 → p1 ≠ q2 → p2 ≠ q1 → p2 ≠ q2 →
      Disjoint ({p1, p2} : Finset (Fin 13)) {q1, q2} := fun p1 p2 q1 q2 h1 h2 h3 h4 =>
    disjoint_left.mpr fun x hx1 hx2 => by
      simp only [mem_insert, mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
      · exact h1 h
      · exact h2 h
      · exact h3 h
      · exact h4 h
  have hz01 : z 0 ≠ z 1 := fun h => absurd (hz_inj h) (by decide)
  have hz02 : z 0 ≠ z 2 := fun h => absurd (hz_inj h) (by decide)
  have hz03 : z 0 ≠ z 3 := fun h => absurd (hz_inj h) (by decide)
  have hz12 : z 1 ≠ z 2 := fun h => absurd (hz_inj h) (by decide)
  have hz13 : z 1 ≠ z 3 := fun h => absurd (hz_inj h) (by decide)
  have hz23 : z 2 ≠ z 3 := fun h => absurd (hz_inj h) (by decide)
  have hu3_01 : u3 0 ≠ u3 1 := fun h => absurd (hu3_inj h) (by decide)
  have hu3_02 : u3 0 ≠ u3 2 := fun h => absurd (hu3_inj h) (by decide)
  have hu3_12 : u3 1 ≠ u3 2 := fun h => absurd (hu3_inj h) (by decide)
  have hN_match : ∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂ := by
    intro c e₁ h1 e₂ h2 hne
    fin_cases c <;> simp only [N, mem_insert, mem_singleton] at h1 h2
    · rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact absurd rfl hne
      · exact hpair_disj _ _ _ _ hz02 hz03 hz12 hz13
      · exact hpair_disj _ _ _ _ hz02.symm hz12.symm hz03.symm hz13.symm
      · exact absurd rfl hne
    · rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact absurd rfl hne
      · exact hpair_disj _ _ _ _ hz01 hz03 hz12.symm hz23
      · exact hpair_disj _ _ _ _ hz01.symm hz12 hz03.symm hz23.symm
      · exact absurd rfl hne
    · rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact absurd rfl hne
      · exact hpair_disj _ _ _ _ hz01 hz02 hz13.symm hz23.symm
      · exact hpair_disj _ _ _ _ hz01.symm hz13 hz02.symm hz23
      · exact absurd rfl hne
    · rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
      · exact absurd rfl hne
      · exact hpair_disj _ _ _ _ hz01 (hz_ne_Q 0 _ (hu3_Q 1)) (hz_ne_Q 1 _ (hu3_Q 0)).symm hu3_01
      · exact hpair_disj _ _ _ _ hz02 (hz_ne_Q 0 _ (hu3_Q 2)) (hz_ne_Q 2 _ (hu3_Q 0)).symm hu3_02
      · exact hpair_disj _ _ _ _ hz01.symm (hz_ne_Q 1 _ (hu3_Q 0)) (hz_ne_Q 0 _ (hu3_Q 1)).symm hu3_01.symm
      · exact absurd rfl hne
      · exact hpair_disj _ _ _ _ hz12 (hz_ne_Q 1 _ (hu3_Q 2)) (hz_ne_Q 2 _ (hu3_Q 1)).symm hu3_12
      · exact hpair_disj _ _ _ _ hz02.symm (hz_ne_Q 2 _ (hu3_Q 0)) (hz_ne_Q 0 _ (hu3_Q 2)).symm hu3_02.symm
      · exact hpair_disj _ _ _ _ hz12.symm (hz_ne_Q 2 _ (hu3_Q 1)) (hz_ne_Q 1 _ (hu3_Q 2)).symm hu3_12.symm
      · exact absurd rfl hne
    · rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
      · exact absurd rfl hne
      · exact hpair_disj _ _ _ _ hz02 (hz_ne_Q 0 _ (mem_sdiff.mp hw2U).1) (hz_ne_Q 2 _ (mem_sdiff.mp hw0U).1).symm hw02
      · exact hpair_disj _ _ _ _ hz03 (hz_ne_Q 0 _ (mem_sdiff.mp hw3U).1) (hz_ne_Q 3 _ (mem_sdiff.mp hw0U).1).symm hw03
      · exact hpair_disj _ _ _ _ hz02.symm (hz_ne_Q 2 _ (mem_sdiff.mp hw0U).1) (hz_ne_Q 0 _ (mem_sdiff.mp hw2U).1).symm hw02.symm
      · exact absurd rfl hne
      · exact hpair_disj _ _ _ _ hz23 (hz_ne_Q 2 _ (mem_sdiff.mp hw3U).1) (hz_ne_Q 3 _ (mem_sdiff.mp hw2U).1).symm hw23
      · exact hpair_disj _ _ _ _ hz03.symm (hz_ne_Q 3 _ (mem_sdiff.mp hw0U).1) (hz_ne_Q 0 _ (mem_sdiff.mp hw3U).1).symm hw03.symm
      · exact hpair_disj _ _ _ _ hz23.symm (hz_ne_Q 3 _ (mem_sdiff.mp hw2U).1) (hz_ne_Q 2 _ (mem_sdiff.mp hw3U).1).symm hw23.symm
      · exact absurd rfl hne
    · rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl
      · exact absurd rfl hne
      · exact hpair_disj _ _ _ _ hz01 (hz_ne_Q 0 _ (mem_sdiff.mp ha1U).1) (hz_ne_Q 1 _ (mem_sdiff.mp ha0U).1).symm (Ne.symm ha1B.2.1)
      · exact hpair_disj _ _ _ _ hz02 (hz_ne_Q 0 _ (mem_sdiff.mp ha2U).1) (hz_ne_Q 2 _ (mem_sdiff.mp ha0U).1).symm (Ne.symm ha2B.2.2)
      · exact hpair_disj _ _ _ _ hz03 (hz_ne_Q 0 _ (mem_sdiff.mp ha3U).1) (hz_ne_Q 3 _ (mem_sdiff.mp ha0U).1).symm (Ne.symm ha3B.2.1)
      · exact hpair_disj _ _ _ _ hz01.symm (hz_ne_Q 1 _ (mem_sdiff.mp ha0U).1) (hz_ne_Q 0 _ (mem_sdiff.mp ha1U).1).symm ha1B.2.1
      · exact absurd rfl hne
      · exact hpair_disj _ _ _ _ hz12 (hz_ne_Q 1 _ (mem_sdiff.mp ha2U).1) (hz_ne_Q 2 _ (mem_sdiff.mp ha1U).1).symm ha1B.2.2
      · exact hpair_disj _ _ _ _ hz13 (hz_ne_Q 1 _ (mem_sdiff.mp ha3U).1) (hz_ne_Q 3 _ (mem_sdiff.mp ha1U).1).symm (Ne.symm ha3B.2.2.1)
      · exact hpair_disj _ _ _ _ hz02.symm (hz_ne_Q 2 _ (mem_sdiff.mp ha0U).1) (hz_ne_Q 0 _ (mem_sdiff.mp ha2U).1).symm ha2B.2.2
      · exact hpair_disj _ _ _ _ hz12.symm (hz_ne_Q 2 _ (mem_sdiff.mp ha1U).1) (hz_ne_Q 1 _ (mem_sdiff.mp ha2U).1).symm (Ne.symm ha1B.2.2)
      · exact absurd rfl hne
      · exact hpair_disj _ _ _ _ hz23 (hz_ne_Q 2 _ (mem_sdiff.mp ha3U).1) (hz_ne_Q 3 _ (mem_sdiff.mp ha2U).1).symm (Ne.symm ha3B.2.2.2)
      · exact hpair_disj _ _ _ _ hz03.symm (hz_ne_Q 3 _ (mem_sdiff.mp ha0U).1) (hz_ne_Q 0 _ (mem_sdiff.mp ha3U).1).symm ha3B.2.1
      · exact hpair_disj _ _ _ _ hz13.symm (hz_ne_Q 3 _ (mem_sdiff.mp ha1U).1) (hz_ne_Q 1 _ (mem_sdiff.mp ha3U).1).symm ha3B.2.2.1
      · exact hpair_disj _ _ _ _ hz23.symm (hz_ne_Q 3 _ (mem_sdiff.mp ha2U).1) (hz_ne_Q 2 _ (mem_sdiff.mp ha3U).1).symm ha3B.2.2.2
      · exact absurd rfl hne
    · rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl
      · exact absurd rfl hne
      · exact hpair_disj _ _ _ _ hz01 (hz_ne_Q 0 _ (mem_sdiff.mp hb1U).1) (hz_ne_Q 1 _ (mem_sdiff.mp hb0U).1).symm (Ne.symm hb1B.2.2.1)
      · exact hpair_disj _ _ _ _ hz02 (hz_ne_Q 0 _ (mem_sdiff.mp hb2U).1) (hz_ne_Q 2 _ (mem_sdiff.mp hb0U).1).symm (Ne.symm hb2B.2.2.2)
      · exact hpair_disj _ _ _ _ hz03 (hz_ne_Q 0 _ (mem_sdiff.mp hb3U).1) (hz_ne_Q 3 _ (mem_sdiff.mp hb0U).1).symm (Ne.symm hb3B.2.2.1)
      · exact hpair_disj _ _ _ _ hz01.symm (hz_ne_Q 1 _ (mem_sdiff.mp hb0U).1) (hz_ne_Q 0 _ (mem_sdiff.mp hb1U).1).symm hb1B.2.2.1
      · exact absurd rfl hne
      · exact hpair_disj _ _ _ _ hz12 (hz_ne_Q 1 _ (mem_sdiff.mp hb2U).1) (hz_ne_Q 2 _ (mem_sdiff.mp hb1U).1).symm hb1B.2.2.2
      · exact hpair_disj _ _ _ _ hz13 (hz_ne_Q 1 _ (mem_sdiff.mp hb3U).1) (hz_ne_Q 3 _ (mem_sdiff.mp hb1U).1).symm (Ne.symm hb3B.2.2.2.1)
      · exact hpair_disj _ _ _ _ hz02.symm (hz_ne_Q 2 _ (mem_sdiff.mp hb0U).1) (hz_ne_Q 0 _ (mem_sdiff.mp hb2U).1).symm hb2B.2.2.2
      · exact hpair_disj _ _ _ _ hz12.symm (hz_ne_Q 2 _ (mem_sdiff.mp hb1U).1) (hz_ne_Q 1 _ (mem_sdiff.mp hb2U).1).symm (Ne.symm hb1B.2.2.2)
      · exact absurd rfl hne
      · exact hpair_disj _ _ _ _ hz23 (hz_ne_Q 2 _ (mem_sdiff.mp hb3U).1) (hz_ne_Q 3 _ (mem_sdiff.mp hb2U).1).symm (Ne.symm hb3B.2.2.2.2)
      · exact hpair_disj _ _ _ _ hz03.symm (hz_ne_Q 3 _ (mem_sdiff.mp hb0U).1) (hz_ne_Q 0 _ (mem_sdiff.mp hb3U).1).symm hb3B.2.2.1
      · exact hpair_disj _ _ _ _ hz13.symm (hz_ne_Q 3 _ (mem_sdiff.mp hb1U).1) (hz_ne_Q 1 _ (mem_sdiff.mp hb3U).1).symm hb3B.2.2.2.1
      · exact hpair_disj _ _ _ _ hz23.symm (hz_ne_Q 3 _ (mem_sdiff.mp hb2U).1) (hz_ne_Q 2 _ (mem_sdiff.mp hb3U).1).symm hb3B.2.2.2.2
      · exact absurd rfl hne
  have hN_disjA : ∀ A : ↑L3, ∀ e ∈ N (c3 A), Disjoint A.1 e := by
    intro A e he
    have hAS : A.1 ⊆ S (c3 A) := fun v hv => (hS (c3 A) v).mpr ⟨A, rfl, hv⟩
    refine disjoint_left.mpr fun v hvA hve => ?_
    have hvS : v ∈ S (c3 A) := hAS hvA
    have hvQ : v ∈ Q := hS_sub_Q (c3 A) hvS
    have hnotZ : ∀ i : Fin 4, v ≠ z i := fun i h => (hz_ne_Q i v hvQ) h.symm
    generalize hc : c3 A = c at he hvS
    fin_cases c <;> simp only [N, mem_insert, mem_singleton] at he
    · rcases he with rfl | rfl <;> simp only [mem_insert, mem_singleton] at hve
      · rcases hve with rfl | rfl; exact hnotZ 0 rfl; exact hnotZ 1 rfl
      · rcases hve with rfl | rfl; exact hnotZ 2 rfl; exact hnotZ 3 rfl
    · rcases he with rfl | rfl <;> simp only [mem_insert, mem_singleton] at hve
      · rcases hve with rfl | rfl; exact hnotZ 0 rfl; exact hnotZ 2 rfl
      · rcases hve with rfl | rfl; exact hnotZ 1 rfl; exact hnotZ 3 rfl
    · rcases he with rfl | rfl <;> simp only [mem_insert, mem_singleton] at hve
      · rcases hve with rfl | rfl; exact hnotZ 0 rfl; exact hnotZ 3 rfl
      · rcases hve with rfl | rfl; exact hnotZ 1 rfl; exact hnotZ 2 rfl
    · rcases he with rfl | rfl | rfl <;> simp only [mem_insert, mem_singleton] at hve
      · rcases hve with rfl | rfl; exact hnotZ 0 rfl; exact hu3_nS 0 hvS
      · rcases hve with rfl | rfl; exact hnotZ 1 rfl; exact hu3_nS 1 hvS
      · rcases hve with rfl | rfl; exact hnotZ 2 rfl; exact hu3_nS 2 hvS
    · rcases he with rfl | rfl | rfl <;> simp only [mem_insert, mem_singleton] at hve
      · rcases hve with rfl | rfl; exact hnotZ 0 rfl; exact (mem_sdiff.mp hw0U).2 hvS
      · rcases hve with rfl | rfl; exact hnotZ 2 rfl; exact (mem_sdiff.mp hw2U).2 hvS
      · rcases hve with rfl | rfl; exact hnotZ 3 rfl; exact (mem_sdiff.mp hw3U).2 hvS
    · rcases he with rfl | rfl | rfl | rfl <;> simp only [mem_insert, mem_singleton] at hve
      · rcases hve with rfl | rfl; exact hnotZ 0 rfl; exact (mem_sdiff.mp ha0U).2 hvS
      · rcases hve with rfl | rfl; exact hnotZ 1 rfl; exact (mem_sdiff.mp ha1U).2 hvS
      · rcases hve with rfl | rfl; exact hnotZ 2 rfl; exact (mem_sdiff.mp ha2U).2 hvS
      · rcases hve with rfl | rfl; exact hnotZ 3 rfl; exact (mem_sdiff.mp ha3U).2 hvS
    · rcases he with rfl | rfl | rfl | rfl <;> simp only [mem_insert, mem_singleton] at hve
      · rcases hve with rfl | rfl; exact hnotZ 0 rfl; exact (mem_sdiff.mp hb0U).2 hvS
      · rcases hve with rfl | rfl; exact hnotZ 1 rfl; exact (mem_sdiff.mp hb1U).2 hvS
      · rcases hve with rfl | rfl; exact hnotZ 2 rfl; exact (mem_sdiff.mp hb2U).2 hvS
      · rcases hve with rfl | rfl; exact hnotZ 3 rfl; exact (mem_sdiff.mp hb3U).2 hvS
  -- Helper to bound remaining pairs at z i using a Finset of distinct neighbors W_i
  have hrem_z : ∀ (i : Fin 4) (W : Finset (Fin 13)),
      (∀ w ∈ W, z i ≠ w ∧ ({z i, w} : Finset (Fin 13)) ∈ univ.biUnion N) →
      ((L.filter fun e => e.card = 2 ∧ z i ∈ e) \ univ.biUnion N).card ≤ 12 - W.card := by
    intro i W hW
    let Ezi := L.filter fun e => e.card = 2 ∧ z i ∈ e
    have hE12 : Ezi.card = 12 := by
      have h := deg_eq_12_n4_zero L hsize hlin hcov hb3 (z i)
      have hz0 := hz_d0 i
      change Ezi.card + 2 * d3 (z i) = 12 at h
      omega
    let imgW := W.image fun w => ({z i, w} : Finset (Fin 13))
    have hsub : imgW ⊆ Ezi ∩ univ.biUnion N := by
      intro e he
      obtain ⟨w, hwW, rfl⟩ := mem_image.mp he
      obtain ⟨hne, hmemU⟩ := hW w hwW
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨hpair_z i w hne, card_pair hne, mem_insert_self _ _⟩, hmemU⟩
    have hinj : Set.InjOn (fun w => ({z i, w} : Finset (Fin 13))) (W : Set (Fin 13)) := by
      intro x hx y hy heq
      dsimp only at heq
      have hxin : x ∈ ({z i, y} : Finset (Fin 13)) := heq ▸ mem_insert_of_mem (mem_singleton_self x)
      simp only [mem_insert, mem_singleton] at hxin
      rcases hxin with hxz | hxy
      · exact absurd hxz.symm (hW x (mem_coe.mp hx)).1
      · exact hxy
    have hcard_img : imgW.card = W.card := card_image_of_injOn hinj
    have hle : W.card ≤ (Ezi ∩ univ.biUnion N).card := hcard_img ▸ card_le_card hsub
    have hsp := card_sdiff_add_card_inter Ezi (univ.biUnion N)
    change (Ezi \ univ.biUnion N).card ≤ 12 - W.card
    omega
  have hmemU : ∀ (c : Fin 7) (e : Finset (Fin 13)), e ∈ N c → e ∈ univ.biUnion N :=
    fun c e he => mem_biUnion.mpr ⟨c, mem_univ c, he⟩
  have hpair_comm : ∀ x y : Fin 13, ({x, y} : Finset (Fin 13)) = {y, x} := fun x y => pair_comm x y
  have hrem_z0 : ((L.filter fun e => e.card = 2 ∧ z 0 ∈ e) \ univ.biUnion N).card ≤ 5 := by
    let W : Finset (Fin 13) := {z 1, z 2, z 3, u3 0, w0, a0, b0}
    have hW7 : W.card = 7 := by
      have hnot0 : z 1 ∉ ({z 2, z 3, u3 0, w0, a0, b0} : Finset (Fin 13)) := by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hz12, hz13, hz_ne_Q 1 _ (hu3_Q 0), hz_ne_Q 1 _ (mem_sdiff.mp hw0U).1,
          hz_ne_Q 1 _ (mem_sdiff.mp ha0U).1, hz_ne_Q 1 _ (mem_sdiff.mp hb0U).1⟩
      have hnot1 : z 2 ∉ ({z 3, u3 0, w0, a0, b0} : Finset (Fin 13)) := by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hz23, hz_ne_Q 2 _ (hu3_Q 0), hz_ne_Q 2 _ (mem_sdiff.mp hw0U).1,
          hz_ne_Q 2 _ (mem_sdiff.mp ha0U).1, hz_ne_Q 2 _ (mem_sdiff.mp hb0U).1⟩
      have hnot2 : z 3 ∉ ({u3 0, w0, a0, b0} : Finset (Fin 13)) := by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hz_ne_Q 3 _ (hu3_Q 0), hz_ne_Q 3 _ (mem_sdiff.mp hw0U).1,
          hz_ne_Q 3 _ (mem_sdiff.mp ha0U).1, hz_ne_Q 3 _ (mem_sdiff.mp hb0U).1⟩
      have hnot3 : u3 0 ∉ ({w0, a0, b0} : Finset (Fin 13)) := by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hw0_ne0.symm, Ne.symm ha0B.1, Ne.symm hb0B.1⟩
      have hnot4 : w0 ∉ ({a0, b0} : Finset (Fin 13)) := by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨Ne.symm ha0B.2, Ne.symm hb0B.2.1⟩
      have hnot5 : a0 ∉ ({b0} : Finset (Fin 13)) := by
        simp only [mem_singleton]; exact Ne.symm hb0B.2.2
      simp only [W, card_insert_of_notMem hnot0, card_insert_of_notMem hnot1,
        card_insert_of_notMem hnot2, card_insert_of_notMem hnot3, card_insert_of_notMem hnot4,
        card_insert_of_notMem hnot5, card_singleton]
    have hle := hrem_z 0 W (fun w hw => by
      simp only [W, mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨hz01, hmemU 0 _ (by simp [N])⟩
      · exact ⟨hz02, hmemU 1 _ (by simp [N])⟩
      · exact ⟨hz03, hmemU 2 _ (by simp [N])⟩
      · exact ⟨hz_ne_Q 0 _ (hu3_Q 0), hmemU 3 _ (by simp [N])⟩
      · exact ⟨hz_ne_Q 0 _ (mem_sdiff.mp hw0U).1, hmemU 4 _ (by simp [N])⟩
      · exact ⟨hz_ne_Q 0 _ (mem_sdiff.mp ha0U).1, hmemU 5 _ (by simp [N])⟩
      · exact ⟨hz_ne_Q 0 _ (mem_sdiff.mp hb0U).1, hmemU 6 _ (by simp [N])⟩)
    omega
  have hrem_z2 : ((L.filter fun e => e.card = 2 ∧ z 2 ∈ e) \ univ.biUnion N).card ≤ 5 := by
    let W : Finset (Fin 13) := {z 0, z 1, z 3, u3 2, w2, a2, b2}
    have hW7 : W.card = 7 := by
      have hnot0 : z 0 ∉ ({z 1, z 3, u3 2, w2, a2, b2} : Finset (Fin 13)) := by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hz01, hz03, hz_ne_Q 0 _ (hu3_Q 2), hz_ne_Q 0 _ (mem_sdiff.mp hw2U).1,
          hz_ne_Q 0 _ (mem_sdiff.mp ha2U).1, hz_ne_Q 0 _ (mem_sdiff.mp hb2U).1⟩
      have hnot1 : z 1 ∉ ({z 3, u3 2, w2, a2, b2} : Finset (Fin 13)) := by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hz13, hz_ne_Q 1 _ (hu3_Q 2), hz_ne_Q 1 _ (mem_sdiff.mp hw2U).1,
          hz_ne_Q 1 _ (mem_sdiff.mp ha2U).1, hz_ne_Q 1 _ (mem_sdiff.mp hb2U).1⟩
      have hnot2 : z 3 ∉ ({u3 2, w2, a2, b2} : Finset (Fin 13)) := by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hz_ne_Q 3 _ (hu3_Q 2), hz_ne_Q 3 _ (mem_sdiff.mp hw2U).1,
          hz_ne_Q 3 _ (mem_sdiff.mp ha2U).1, hz_ne_Q 3 _ (mem_sdiff.mp hb2U).1⟩
      have hnot3 : u3 2 ∉ ({w2, a2, b2} : Finset (Fin 13)) := by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hw2_ne2.symm, Ne.symm ha2B.1, Ne.symm hb2B.1⟩
      have hnot4 : w2 ∉ ({a2, b2} : Finset (Fin 13)) := by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨Ne.symm ha2B.2.1, Ne.symm hb2B.2.1⟩
      have hnot5 : a2 ∉ ({b2} : Finset (Fin 13)) := by
        simp only [mem_singleton]; exact Ne.symm hb2B.2.2.1
      simp only [W, card_insert_of_notMem hnot0, card_insert_of_notMem hnot1,
        card_insert_of_notMem hnot2, card_insert_of_notMem hnot3, card_insert_of_notMem hnot4,
        card_insert_of_notMem hnot5, card_singleton]
    have hle := hrem_z 2 W (fun w hw => by
      simp only [W, mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨hz02.symm, by rw [hpair_comm]; exact hmemU 1 _ (by simp [N])⟩
      · exact ⟨hz12.symm, by rw [hpair_comm]; exact hmemU 2 _ (by simp [N])⟩
      · exact ⟨hz23, hmemU 0 _ (by simp [N])⟩
      · exact ⟨hz_ne_Q 2 _ (hu3_Q 2), hmemU 3 _ (by simp [N])⟩
      · exact ⟨hz_ne_Q 2 _ (mem_sdiff.mp hw2U).1, hmemU 4 _ (by simp [N])⟩
      · exact ⟨hz_ne_Q 2 _ (mem_sdiff.mp ha2U).1, hmemU 5 _ (by simp [N])⟩
      · exact ⟨hz_ne_Q 2 _ (mem_sdiff.mp hb2U).1, hmemU 6 _ (by simp [N])⟩)
    omega
  have hrem_z1 : ((L.filter fun e => e.card = 2 ∧ z 1 ∈ e) \ univ.biUnion N).card ≤ 6 := by
    let W : Finset (Fin 13) := {z 0, z 2, z 3, u3 1, a1, b1}
    have hW6 : W.card = 6 := by
      have hnot0 : z 0 ∉ ({z 2, z 3, u3 1, a1, b1} : Finset (Fin 13)) := by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hz02, hz03, hz_ne_Q 0 _ (hu3_Q 1), hz_ne_Q 0 _ (mem_sdiff.mp ha1U).1,
          hz_ne_Q 0 _ (mem_sdiff.mp hb1U).1⟩
      have hnot1 : z 2 ∉ ({z 3, u3 1, a1, b1} : Finset (Fin 13)) := by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hz23, hz_ne_Q 2 _ (hu3_Q 1), hz_ne_Q 2 _ (mem_sdiff.mp ha1U).1,
          hz_ne_Q 2 _ (mem_sdiff.mp hb1U).1⟩
      have hnot2 : z 3 ∉ ({u3 1, a1, b1} : Finset (Fin 13)) := by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hz_ne_Q 3 _ (hu3_Q 1), hz_ne_Q 3 _ (mem_sdiff.mp ha1U).1,
          hz_ne_Q 3 _ (mem_sdiff.mp hb1U).1⟩
      have hnot3 : u3 1 ∉ ({a1, b1} : Finset (Fin 13)) := by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨Ne.symm ha1B.1, Ne.symm hb1B.1⟩
      have hnot4 : a1 ∉ ({b1} : Finset (Fin 13)) := by
        simp only [mem_singleton]; exact Ne.symm hb1B.2.1
      simp only [W, card_insert_of_notMem hnot0, card_insert_of_notMem hnot1,
        card_insert_of_notMem hnot2, card_insert_of_notMem hnot3, card_insert_of_notMem hnot4,
        card_singleton]
    have hle := hrem_z 1 W (fun w hw => by
      simp only [W, mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨hz01.symm, by rw [hpair_comm]; exact hmemU 0 _ (by simp [N])⟩
      · exact ⟨hz12, hmemU 2 _ (by simp [N])⟩
      · exact ⟨hz13, hmemU 1 _ (by simp [N])⟩
      · exact ⟨hz_ne_Q 1 _ (hu3_Q 1), hmemU 3 _ (by simp [N])⟩
      · exact ⟨hz_ne_Q 1 _ (mem_sdiff.mp ha1U).1, hmemU 5 _ (by simp [N])⟩
      · exact ⟨hz_ne_Q 1 _ (mem_sdiff.mp hb1U).1, hmemU 6 _ (by simp [N])⟩)
    omega
  have hrem_z3 : ((L.filter fun e => e.card = 2 ∧ z 3 ∈ e) \ univ.biUnion N).card ≤ 6 := by
    let W : Finset (Fin 13) := {z 0, z 1, z 2, w3, a3, b3}
    have hW6 : W.card = 6 := by
      have hnot0 : z 0 ∉ ({z 1, z 2, w3, a3, b3} : Finset (Fin 13)) := by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hz01, hz02, hz_ne_Q 0 _ (mem_sdiff.mp hw3U).1, hz_ne_Q 0 _ (mem_sdiff.mp ha3U).1,
          hz_ne_Q 0 _ (mem_sdiff.mp hb3U).1⟩
      have hnot1 : z 1 ∉ ({z 2, w3, a3, b3} : Finset (Fin 13)) := by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hz12, hz_ne_Q 1 _ (mem_sdiff.mp hw3U).1, hz_ne_Q 1 _ (mem_sdiff.mp ha3U).1,
          hz_ne_Q 1 _ (mem_sdiff.mp hb3U).1⟩
      have hnot2 : z 2 ∉ ({w3, a3, b3} : Finset (Fin 13)) := by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hz_ne_Q 2 _ (mem_sdiff.mp hw3U).1, hz_ne_Q 2 _ (mem_sdiff.mp ha3U).1,
          hz_ne_Q 2 _ (mem_sdiff.mp hb3U).1⟩
      have hnot3 : w3 ∉ ({a3, b3} : Finset (Fin 13)) := by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨Ne.symm ha3B.1, Ne.symm hb3B.1⟩
      have hnot4 : a3 ∉ ({b3} : Finset (Fin 13)) := by
        simp only [mem_singleton]; exact Ne.symm hb3B.2.1
      simp only [W, card_insert_of_notMem hnot0, card_insert_of_notMem hnot1,
        card_insert_of_notMem hnot2, card_insert_of_notMem hnot3, card_insert_of_notMem hnot4,
        card_singleton]
    have hle := hrem_z 3 W (fun w hw => by
      simp only [W, mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨hz03.symm, by rw [hpair_comm]; exact hmemU 2 _ (by simp [N])⟩
      · exact ⟨hz13.symm, by rw [hpair_comm]; exact hmemU 1 _ (by simp [N])⟩
      · exact ⟨hz23.symm, by rw [hpair_comm]; exact hmemU 0 _ (by simp [N])⟩
      · exact ⟨hz_ne_Q 3 _ (mem_sdiff.mp hw3U).1, hmemU 4 _ (by simp [N])⟩
      · exact ⟨hz_ne_Q 3 _ (mem_sdiff.mp ha3U).1, hmemU 5 _ (by simp [N])⟩
      · exact ⟨hz_ne_Q 3 _ (mem_sdiff.mp hb3U).1, hmemU 6 _ (by simp [N])⟩)
    omega
  obtain ⟨M, hML, _, _, hnoMAF⟩ := hMcore
  have hM_le : ∀ v : Fin 13,
      ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card := fun v =>
    card_le_card (sdiff_subset_sdiff (filter_subset_filter _ hML) Subset.rfl)
  have hrem_Q : ∀ v ∈ Q, ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤ 4 := by
    intro v hvQ
    have h12' := deg_eq_12_n4_zero L hsize hlin hcov hb3 v
    have hd4v := hQd4 v hvQ
    have hsub : ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤
        (L.filter fun e => e.card = 2 ∧ v ∈ e).card := card_le_card sdiff_subset
    change (L.filter fun e => e.card = 2 ∧ v ∈ e).card + 2 * d3 v = 12 at h12'
    omega
  have hZ0_eq : ∀ v ∈ Z0, v = z 0 ∨ v = z 1 ∨ v = z 2 ∨ v = z 3 := by
    intro v hv
    have hveq : v = z (e4 ⟨v, hv⟩) := by simp [z]
    have h4 : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
    rcases h4 (e4 ⟨v, hv⟩) with h | h | h | h <;> rw [hveq, h] <;> simp
  apply hnoMAF
  refine ⟨7, c3, N, hc3, hN_match, hN_disjA, ?_, ?_⟩
  · intro v
    have hm := hM_le v
    by_cases hvZ : v ∈ Z0
    · rcases hZ0_eq v hvZ with rfl | rfl | rfl | rfl <;> omega
    · have hvQ : v ∈ Q := mem_sdiff.mpr ⟨mem_univ v, hvZ⟩
      have := hrem_Q v hvQ; omega
  · let T := univ.filter fun v : Fin 13 =>
      7 + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card = 13
    have hT_sub : T ⊆ {z 1, z 3} := by
      intro v hv
      have h13 := (mem_filter.mp hv).2
      have hm := hM_le v
      by_cases hvZ : v ∈ Z0
      · rcases hZ0_eq v hvZ with rfl | rfl | rfl | rfl
        · omega
        · exact mem_insert_self _ _
        · omega
        · exact mem_insert_of_mem (mem_singleton_self _)
      · have hvQ : v ∈ Q := mem_sdiff.mpr ⟨mem_univ v, hvZ⟩
        have := hrem_Q v hvQ; omega
    have hT_le2 : T.card ≤ 2 := (card_le_card hT_sub).trans (by rw [card_pair hz13])
    intro B hBT ⟨x, hxB⟩
    refine ⟨x, hxB, ?_⟩
    have hB_le2 : B.card ≤ 2 := (card_le_card hBT).trans hT_le2
    have hsub1 : (((M.filter fun e => e.card = 2) \ univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B) ⊆ {B} := by
      intro e he
      have he2 : e.card = 2 := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp he).1).1).2
      have heB : e ⊆ B := (mem_filter.mp he).2.2
      exact mem_singleton.mpr (eq_of_subset_of_card_le heB (by omega))
    exact (card_le_card hsub1).trans (by simp)

end E19H1R1Helpers

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1

open Finset E19BatchAEngine
open scoped Classical

/-- H1: `|L_3| = 12`, `Δ_3 = 4`, `[6,6,6,6,6,3,3]`, `n_0 ≤ 3`, `|P| ≤ 5`. -/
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
  (univ.filter fun v : Fin 13 => d3 v = 0).card ≤ 3 →
  P.card ≤ 5 →
  (∃ (c3 : ↑L3 → Fin 7) (S : Fin 7 → Finset (Fin 13)),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    (∀ c v, v ∈ S c ↔ ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1) ∧
    (∀ c : Fin 7, (S c).card = if c.1 < 5 then 6 else 3)) →
  False

/-- H2: `|L_3| = 12`, `Δ_3 = 4`, `[6,6,6,6,6,3,3]`, `|P| = 6`. -/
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
  (∃ (c3 : ↑L3 → Fin 7) (S : Fin 7 → Finset (Fin 13)),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    (∀ c v, v ∈ S c ↔ ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1) ∧
    (∀ c : Fin 7, (S c).card = if c.1 < 5 then 6 else 3)) →
  False

/-- H3: `|L_3| = 12`, `Δ_3 = 4`, `[6,6,6,6,6,3,3]`, `7 ≤ |P|`. -/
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
  7 ≤ P.card →
  (∃ (c3 : ↑L3 → Fin 7) (S : Fin 7 → Finset (Fin 13)),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    (∀ c v, v ∈ S c ↔ ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1) ∧
    (∀ c : Fin 7, (S c).card = if c.1 < 5 then 6 else 3)) →
  False

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro h1 h2 h3 L L3 hsize hlin hcov hb3 hMcore h12 hmax4 hd4 hcol
  let d3 : Fin 13 → ℕ := fun v => (L3.filter fun b => v ∈ b).card
  let P := univ.filter fun v : Fin 13 => d3 v ≤ 2
  by_cases hn0 : 4 ≤ (univ.filter fun v : Fin 13 => d3 v = 0).card
  · obtain ⟨c3, S, hc3, hS, hScard⟩ := hcol
    exact E19H1R1Helpers.close_n0_ge4 L hsize hlin hcov hb3 hMcore h12 hd4 hn0 c3 S hc3 hS hScard
  · have hn0_le3 : (univ.filter fun v : Fin 13 => d3 v = 0).card ≤ 3 := by omega
    by_cases hP5 : P.card ≤ 5
    · exact h1 L hsize hlin hcov hb3 hMcore h12 hmax4 hd4 hn0_le3 hP5 hcol
    · by_cases hP6 : P.card = 6
      · exact h2 L hsize hlin hcov hb3 hMcore h12 hmax4 hd4 hP6 hcol
      · have hP7 : 7 ≤ P.card := by omega
        exact h3 L hsize hlin hcov hb3 hMcore h12 hmax4 hd4 hP7 hcol

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
