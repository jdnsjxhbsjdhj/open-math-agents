import OMAReductions.R_oeis_a372032_R1

/-!
# Comparing two adjacent blocks of labels

For the greedy sequence of Rémy Sigrist, take a power of two B. Compare
the number of parents in [4B,5B) seen by index N with the number of
labels in [5B,6B) seen by index 2N+1. If the first count is larger
even after dropping rows with a small left child, all of [B,2B) must
have appeared by index 2(N-g)+1, where g is the positive difference
of those counts. This implication is unconditional.

The two estimates below concern only counts and sizes at finite times.
They do not require an entire block of parents to have appeared.
The conclusion gives a bound on the first occurrence, so the premise
about distant translates in the given step is unnecessary.

Statement by Sudharsan Rajendiran. The parent reduction is by @er3s56.
-/

-- Credit: @flash631
namespace OMA.R_oeis_a372032_R1_H3_R1

open OMA.S_oeis_a372032
open OMA.R_oeis_a372032_R1 (prefix_facts same_entry positive_injective)

/-- At some cutoff up to 6B, parents in the first block outnumber
all labels in the adjacent block through the end of that row. -/
def H1 : Prop := ∀ e : ℕ, 4 ≤ e →
  let B := 2 ^ e
  ∃ N : ℕ, N ≤ 6 * B ∧
    ((terms N).toFinset.filter (fun y => y / B = 5)).card <
      ((Finset.Icc 1 N).filter (fun i => a i / B = 4)).card

/-- A parent from the first block does not take a small left child
in the first 6B rows. -/
def H2 : Prop := ∀ e : ℕ, 4 ≤ e →
  let B := 2 ^ e
  ∀ i : ℕ, 1 ≤ i → i ≤ 6 * B → a i / B = 4 → 2 * B ≤ a (2 * i)

lemma extend_prefix {m k N : ℕ} (hk : k ≤ N) (h : m ∈ terms k) : m ∈ terms N := by
  induction N, hk using Nat.le_induction with
  | base => exact h
  | succ j _ ih =>
    change m ∈ terms j ++ _
    exact List.mem_append_left _ ih

-- Credit: @longvvy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/proofs/oeis-a372032.R1.H2.lean#L7-L20 (via LTS Wiki)
private lemma choose_eq_a_even (k : ℕ) :
    a (2 * k + 2) = choose (terms k) (k + 1) := by
  have hlen : (terms k).length = 2 * k + 1 := (prefix_facts k).1
  have hlen1 : (terms (k + 1)).length = 2 * (k + 1) + 1 := (prefix_facts (k + 1)).1
  have hidx : 2 * k + 1 < (terms (k + 1)).length := by omega
  have hle : k + 1 ≤ 2 * k + 2 := by omega
  change (terms (2 * k + 2)).getD (2 * k + 1) 0 = choose (terms k) (k + 1)
  rw [same_entry hle hidx]
  have hstep : terms (k + 1) = terms k ++ [choose (terms k) (k + 1),
      op (choose (terms k) (k + 1)) ((terms k).getD k 0)] := rfl
  rw [hstep, List.getD_eq_getElem _ 0 (by simpa [hstep] using hidx)]
  have hlen' : (terms k).length ≤ 2 * k + 1 := by omega
  rw [List.getElem_append_right hlen']
  simp [hlen]

-- Credit: @longvvy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/proofs/oeis-a372032.R1.H2.lean#L22-L30 (via LTS Wiki)
private lemma getD_terms_eq_a (k i : ℕ) (hi : i < (terms k).length) :
    (terms k).getD i 0 = a (i + 1) := by
  have hlen : (terms k).length = 2 * k + 1 := (prefix_facts k).1
  have hlen_i : (terms (i + 1)).length = 2 * (i + 1) + 1 := (prefix_facts (i + 1)).1
  have hii : i < (terms (i + 1)).length := by omega
  change (terms k).getD i 0 = (terms (i + 1)).getD i 0
  rcases le_or_gt k (i + 1) with hki | hik
  · exact (same_entry hki hi).symm
  · exact same_entry hik.le hii

lemma position_bound {m N : ℕ} (h : m ∈ terms N) :
    ∃ n : ℕ, n + 1 ≤ 2 * N + 1 ∧ a (n + 1) = m := by
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp h
  refine ⟨n, ?_, ?_⟩
  · rw [(prefix_facts N).1] at hn
    omega
  · rw [← getD_terms_eq_a N n hn, List.getD_eq_getElem _ 0 hn]

/-- If a row has passed a still missing value, the positive partner
for that value must have been used before that row. -/
lemma used_partner {m i N : ℕ} (hm : 0 < m) (hi : 1 ≤ i) (hiN : i ≤ N + 1)
    (absent : m ∉ terms N) (hleft : m < a (2 * i)) (hp : 0 < m ^^^ a i) :
    m ^^^ a i ∈ terms N := by
  obtain _ | k := i
  · omega
  have hm0 : m ∉ terms k := fun h => absent (extend_prefix (by omega) h)
  have ha : (terms k).getD k 0 = a (k + 1) := by
    apply getD_terms_eq_a
    rw [(prefix_facts k).1]
    omega
  have hd : m ^^^ a (k + 1) ≠ m := by
    intro h
    have h0 : a (k + 1) = 0 := by
      calc
        a (k + 1) = m ^^^ (m ^^^ a (k + 1)) := by simp
        _ = 0 := by rw [h, Nat.xor_self]
    have hpos : 1 ≤ a (k + 1) := positive_injective.1 hi
    omega
  apply extend_prefix (show k ≤ N by omega)
  by_contra free
  apply hleft.not_ge
  rw [show 2 * (k + 1) = 2 * k + 2 by omega, choose_eq_a_even]
  apply Nat.sInf_le
  simp only [Set.mem_ofPred_eq, Nat.add_sub_cancel, op, ha]
  exact ⟨hm, hm0, hp, free, hd⟩

/-- A positive count gap g saves g rows. At most g-1 retained rows
can lie after row N-g+1. If m were absent after row N-g, the others
would give too many distinct partners already present by then. -/
theorem cover_block {e m N : ℕ} (hl : 2 ^ e ≤ m) (hu : m < 2 * 2 ^ e) :
    let T := (terms N).toFinset.filter (fun y => y / 2 ^ e = 5)
    let P := (Finset.Icc 1 N).filter (fun i => a i / 2 ^ e = 4 ∧ 2 * 2 ^ e ≤ a (2 * i))
    T.card < P.card → m ∈ terms (N - (P.card - T.card)) := by
  intro T P gap
  let K := N - (P.card - T.card)
  have early : T.card < (P.filter (fun i => i ≤ K + 1)).card := by
    have tail : (P.filter (fun i => ¬i ≤ K + 1)).card ≤ N - (K + 1) := by
      rw [← Nat.card_Ioc]
      apply Finset.card_le_card
      intro i hi
      obtain ⟨hip, hlt⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_Ioc.mpr ⟨lt_of_not_ge hlt,
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hip).1).2⟩
    have split := Finset.card_filter_add_card_filter_not (s := P) (fun i => i ≤ K + 1)
    omega
  have hb : 0 < 2 ^ e := by positivity
  have h1 : 1 ≤ m / 2 ^ e := (Nat.le_div_iff_mul_le hb).2 (by simpa using hl)
  have h2 : m / 2 ^ e < 2 := (Nat.div_lt_iff_lt_mul hb).2 hu
  have hq : m / 2 ^ e = 1 := by omega
  by_contra absent
  apply early.not_ge
  apply Finset.card_le_card_of_injOn (fun i => m ^^^ a i)
  · intro i hi
    obtain ⟨hiP, hiK⟩ := Finset.mem_filter.mp hi
    obtain ⟨hir, heq, hleft⟩ := Finset.mem_filter.mp hiP
    have hip := (Finset.mem_Icc.mp hir).1
    have hy : (m ^^^ a i) / 2 ^ e = 5 := by
      rw [Nat.xor_div_two_pow, heq, hq]
      rfl
    have hp : 0 < m ^^^ a i := by
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz, Nat.zero_div] at hy
      contradiction
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
      (extend_prefix (Nat.sub_le N _) (used_partner (hb.trans_le hl) hip hiK absent
        (hu.trans_le hleft) hp)), hy⟩
  · intro i hi j hj he
    have hiP := (Finset.mem_filter.mp hi).1
    have hip := (Finset.mem_Icc.mp (Finset.mem_filter.mp hiP).1).1
    have hjP := (Finset.mem_filter.mp hj).1
    have hjp := (Finset.mem_Icc.mp (Finset.mem_filter.mp hjP).1).1
    exact positive_injective.2 hip hjp (Nat.xor_right_inj.mp he)

/-- Certify a single greedy step using only tests on a finite list.
For every smaller positive number it suffices to exhibit a used endpoint. -/
lemma certify_row {k b : ℕ} {L : List ℕ} (h : terms k = L)
    (ok : 0 < b ∧ b ∉ L ∧ 0 < op b (L.getD k 0) ∧ op b (L.getD k 0) ∉ L ∧
      op b (L.getD k 0) ≠ b)
    (minimal : ∀ x ∈ Finset.range b, x = 0 ∨ x ∈ L ∨ op x (L.getD k 0) ∈ L) :
    terms (k + 1) = L ++ [b, op b (L.getD k 0)] := by
  have hc : choose L (k + 1) = b := by
    let S := {x : ℕ | 0 < x ∧ x ∉ L ∧ 0 < op x (L.getD k 0) ∧
      op x (L.getD k 0) ∉ L ∧ op x (L.getD k 0) ≠ x}
    change sInf S = b
    have hb : b ∈ S := ok
    refine le_antisymm (Nat.sInf_le hb) (le_of_not_gt ?_)
    intro hlt
    have hs := Nat.sInf_mem (s := S) ⟨b, hb⟩
    rcases minimal _ (Finset.mem_range.mpr hlt) with hz | hm | hp
    · exact hs.1.ne' hz
    · exact hs.2.1 hm
    · exact hs.2.2.2.1 hp
  change terms k ++ [choose (terms k) (k + 1),
    op (choose (terms k) (k + 1)) ((terms k).getD k 0)] = _
  rw [h, hc]

theorem first_fifteen {m : ℕ} (hm : 0 < m) (hu : m < 16) : m ∈ terms 7 := by
  have h0 : terms 0 = [1] := rfl
  have h1 : terms 1 = [1, 2, 3] := certify_row (b := 2) h0 (by decide) (by decide)
  have h2 : terms 2 = [1, 2, 3, 4, 6] := certify_row (b := 4) h1 (by decide) (by decide)
  have h3 : terms 3 = [1, 2, 3, 4, 6, 8, 11] :=
    certify_row (b := 8) h2 (by decide) (by decide)
  have h4 : terms 4 = [1, 2, 3, 4, 6, 8, 11, 9, 13] :=
    certify_row (b := 9) h3 (by decide) (by decide)
  have h5 : terms 5 = [1, 2, 3, 4, 6, 8, 11, 9, 13, 10, 12] :=
    certify_row (b := 10) h4 (by decide) (by decide)
  have h6 : terms 6 = [1, 2, 3, 4, 6, 8, 11, 9, 13, 10, 12, 7, 15] :=
    certify_row (b := 7) h5 (by decide) (by decide)
  have h7 : terms 7 = [1, 2, 3, 4, 6, 8, 11, 9, 13, 10, 12, 7, 15, 5, 14] :=
    certify_row (b := 5) h6 (by decide) (by decide)
  have h : ∀ j ∈ Finset.Icc 1 15, j ∈ terms 7 := by rw [h7]; decide
  exact h m (Finset.mem_Icc.mpr ⟨hm, by omega⟩)

/-- Conditional linear bound on the index, including the small values. -/
theorem by_index (counts : H1) (left : H2) {m : ℕ} (hm : 0 < m) :
    ∃ n : ℕ, n + 1 ≤ 12 * m - 1 ∧ a (n + 1) = m := by
  by_cases small : m < 16
  · by_cases one : m = 1
    · subst m
      exact position_bound (N := 5) (extend_prefix (k := 0) (by decide) (by simp [terms]))
    obtain ⟨n, hn, he⟩ := position_bound (first_fifteen hm small)
    exact ⟨n, by omega, he⟩
  let e := Nat.log 2 m
  have he : 4 ≤ e := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hm.ne').2
    (show 16 ≤ m by omega)
  have hl : 2 ^ e ≤ m := Nat.pow_log_le_self 2 hm.ne'
  have hu : m < 2 * 2 ^ e := by
    rw [Nat.mul_comm, ← Nat.pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) m
  obtain ⟨N, hN, gap⟩ := counts e he
  let T := (terms N).toFinset.filter (fun y => y / 2 ^ e = 5)
  let P := (Finset.Icc 1 N).filter (fun i => a i / 2 ^ e = 4 ∧ 2 * 2 ^ e ≤ a (2 * i))
  have hg : T.card < P.card := by
    apply gap.trans_le
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hir, hq⟩ := Finset.mem_filter.mp hi
    obtain ⟨hp, hiN⟩ := Finset.mem_Icc.mp hir
    exact Finset.mem_filter.mpr ⟨hir, hq, left e he i hp (hiN.trans hN) hq⟩
  have hit := cover_block (N := N) hl hu hg
  have hrow : N - (P.card - T.card) < 6 * m := by omega
  obtain ⟨n, hn, ha⟩ := position_bound (N := N - (P.card - T.card)) hit
  exact ⟨n, by omega, ha⟩

theorem main : H1 → H2 → OMA.R_oeis_a372032_R1.H3 := by
  intro counts left m hm _
  obtain ⟨n, _, h⟩ := by_index counts left hm
  exact ⟨n, h⟩

end OMA.R_oeis_a372032_R1_H3_R1
