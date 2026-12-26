import OMAReductions.R_oeis_a330005_R1_H3_R1

namespace X330005
open OMA.S_oeis_a330005

def loopB (p : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, i => i
  | f + 1, i => if p i then loopB p f (i + 1) else i

theorem loopB_eq (p : ℕ → Bool) : ∀ f i, (∀ j < i, p j = true) →
    loopB p f i = i + ∑ k ∈ Finset.range f, if (∀ j ≤ i + k, p j = true) then 1 else 0 := by
  intro f
  induction f with
  | zero => intro i _; simp [loopB]
  | succ f ih =>
    intro i hi
    by_cases hp : p i = true
    · have hi' : ∀ j < i + 1, p j = true := by
        intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
        · exact hi j h
        · subst h; exact hp
      rw [loopB, if_pos hp, ih (i + 1) hi', Finset.sum_range_succ']
      have h0 : (∀ j ≤ i + 0, p j = true) := by
        intro j hj; exact hi' j (by omega)
      rw [if_pos h0]
      have e : ∀ k, i + 1 + k = i + (k + 1) := by intro k; omega
      simp only [e]
    · rw [loopB, if_neg hp]
      have : ∀ k ∈ Finset.range (f + 1),
          (if (∀ j ≤ i + k, p j = true) then 1 else 0) = 0 := by
        intro k _; rw [if_neg]; intro h; exact hp (h i (by omega))
      rw [Finset.sum_eq_zero this]; simp

theorem card_chain (N : ℕ) (p : ℕ → Bool) :
    ((Finset.Icc 1 N).filter (fun k => ∀ i < k, p i = true)).card = loopB p N 0 := by
  have hI : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := by ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [loopB_eq p N 0 (by simp), zero_add, Finset.card_filter, hI,
    Finset.sum_Ico_eq_sum_range]
  simp only [Nat.succ_sub_one, zero_add]
  apply Finset.sum_congr rfl
  intro k _
  have : (∀ i < 1 + k, p i = true) ↔ (∀ j ≤ k, p j = true) := by
    constructor
    · intro h j hj; exact h j (by omega)
    · intro h j hj; exact h j (by omega)
  simp only [this]

theorem ews_iff (v : List ℕ) (L : ℕ) : EndsWithSquare v L ↔
    (1 ≤ L ∧ 2 * L ≤ v.reverse.length ∧ v.reverse.take L <+: v.reverse.drop L ∧
      ¬ IsProperPower (v.reverse.take L).reverse ∧ ¬ v.reverse.take L <+: v.reverse.drop (2 * L)) := by
  unfold EndsWithSquare
  simp only [List.rtake_eq_reverse_take_reverse, List.rdrop_eq_reverse_drop_reverse,
    List.reverse_suffix, List.length_reverse]

def fastP (r : List ℕ) (N L i : ℕ) : Bool :=
  decide (1 ≤ L) && decide (2 * L * (i + 1) ≤ N) &&
    ((r.drop (2 * L * i)).take L).isPrefixOf ((r.drop (2 * L * i)).drop L) &&
    !decide (IsProperPower ((r.drop (2 * L * i)).take L).reverse) &&
    !(((r.drop (2 * L * i)).take L).isPrefixOf ((r.drop (2 * L * i)).drop (2 * L)))

theorem fastP_iff (w : List ℕ) (L i : ℕ) :
    fastP w.reverse w.length L i = true ↔ EndsWithSquare (w.rdrop (2 * L * i)) L := by
  rw [ews_iff]
  have e : (w.rdrop (2 * L * i)).reverse = w.reverse.drop (2 * L * i) := by
    rw [List.rdrop_eq_reverse_drop_reverse, List.reverse_reverse]
  rw [e]
  simp only [fastP, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, List.isPrefixOf_iff_prefix, List.length_drop, List.length_reverse]
  have h2 : 2 * L * (i + 1) = 2 * L * i + 2 * L := by ring
  rw [h2]
  constructor
  · rintro ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩
    refine ⟨a, by omega, c, d, ?_⟩
    intro h; rw [← List.isPrefixOf_iff_prefix] at h; simp_all
  · rintro ⟨a, b, c, d, e⟩
    refine ⟨⟨⟨⟨a, by omega⟩, c⟩, d⟩, ?_⟩
    cases hh : (List.take L (List.drop (2 * L * i) w.reverse)).isPrefixOf
      (List.drop (2 * L) (List.drop (2 * L * i) w.reverse))
    · rfl
    · exact absurd (List.isPrefixOf_iff_prefix.1 hh) e

def nextFast (w : List ℕ) : ℕ :=
  ∑ L ∈ Finset.Icc 1 w.length, loopB (fastP w.reverse w.length L) w.length 0

theorem next_eq (w : List ℕ) : next w = nextFast w := by
  unfold next nextFast
  rw [Finset.card_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro L _
  rw [← card_chain, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro k _
  have : EndsWithChain w L k ↔ ∀ i < k, fastP w.reverse w.length L i = true := by
    unfold EndsWithChain
    simp only [fastP_iff]
  simp only [this]

end X330005
namespace X330005
open OMA.S_oeis_a330005
def T : List ℕ := [0, 0, 1, 0, 0, 1, 1, 2, 0, 0, 1, 0, 0, 1, 1, 2, 1, 0, 0, 1, 0, 0, 2, 0, 0, 1, 0, 0, 1, 1, 2, 0, 0, 1, 0, 0, 1, 1, 3, 0, 0, 1, 0, 0, 1, 1, 2, 0, 0, 1, 0, 0, 1, 1, 2, 1, 0, 0, 1, 0, 0, 2, 0, 0, 1, 0, 0, 1, 1, 2, 0, 0, 1, 0, 0, 1, 1, 3, 1, 0, 0, 1, 0, 0, 2, 0, 0, 1, 0, 0, 1, 1, 2, 0, 0, 1, 0, 0, 1, 1, 3, 1, 1, 1, 0, 0, 1, 0, 0, 2, 0, 0, 1, 0, 0, 1, 1, 2, 0, 0, 1, 0, 0, 1, 1, 3, 0, 0, 1, 0, 0, 1, 1, 2, 0, 0, 1, 0, 0, 1, 1, 2, 1, 0, 0, 1, 0, 0, 2, 0, 0, 1, 0, 0, 1, 1, 2, 0, 0, 1, 0, 0, 1, 1, 3, 0, 0, 1, 0, 0, 1, 1, 2, 0, 0, 1, 0, 0, 1, 1, 2, 2, 3, 0, 0, 1, 0, 0, 1, 1, 2, 0, 0, 1, 0, 0, 1, 1, 2, 1, 0, 0, 1, 0, 0, 2, 0, 0, 1, 0, 0, 1, 1, 2, 0, 0, 1, 0, 0, 1, 1, 3, 0, 0, 1, 0, 0, 1, 1, 2, 0, 0, 1, 0, 0, 1, 1, 2, 1, 0, 0, 1, 0, 0, 2, 0, 0, 1, 0, 0, 1, 1, 2, 0, 0, 1, 0, 0, 1, 1, 4, 0, 0, 1, 0, 0, 1, 1, 2, 0, 0, 1, 0, 0, 1, 1, 2, 1, 0, 0, 1, 0, 0, 2, 0, 0, 1, 0, 0, 1, 1, 2, 0, 0, 1, 0, 0, 1, 1, 3, 0]
theorem stepT_0 : ∀ k, 0 ≤ k → k < 25 → T.take (k + 2) = T.take (k + 1) ++ [nextFast (T.take (k + 1))] := by
  decide +kernel
theorem stepT_25 : ∀ k, 25 ≤ k → k < 50 → T.take (k + 2) = T.take (k + 1) ++ [nextFast (T.take (k + 1))] := by
  decide +kernel
theorem stepT_50 : ∀ k, 50 ≤ k → k < 75 → T.take (k + 2) = T.take (k + 1) ++ [nextFast (T.take (k + 1))] := by
  decide +kernel
theorem stepT_75 : ∀ k, 75 ≤ k → k < 100 → T.take (k + 2) = T.take (k + 1) ++ [nextFast (T.take (k + 1))] := by
  decide +kernel
theorem stepT_100 : ∀ k, 100 ≤ k → k < 125 → T.take (k + 2) = T.take (k + 1) ++ [nextFast (T.take (k + 1))] := by
  decide +kernel
theorem stepT_125 : ∀ k, 125 ≤ k → k < 150 → T.take (k + 2) = T.take (k + 1) ++ [nextFast (T.take (k + 1))] := by
  decide +kernel
theorem stepT_150 : ∀ k, 150 ≤ k → k < 175 → T.take (k + 2) = T.take (k + 1) ++ [nextFast (T.take (k + 1))] := by
  decide +kernel
theorem stepT_175 : ∀ k, 175 ≤ k → k < 200 → T.take (k + 2) = T.take (k + 1) ++ [nextFast (T.take (k + 1))] := by
  decide +kernel
theorem stepT_200 : ∀ k, 200 ≤ k → k < 225 → T.take (k + 2) = T.take (k + 1) ++ [nextFast (T.take (k + 1))] := by
  decide +kernel
theorem stepT_225 : ∀ k, 225 ≤ k → k < 250 → T.take (k + 2) = T.take (k + 1) ++ [nextFast (T.take (k + 1))] := by
  decide +kernel
theorem stepT_250 : ∀ k, 250 ≤ k → k < 275 → T.take (k + 2) = T.take (k + 1) ++ [nextFast (T.take (k + 1))] := by
  decide +kernel
theorem stepT_275 : ∀ k, 275 ≤ k → k < 300 → T.take (k + 2) = T.take (k + 1) ++ [nextFast (T.take (k + 1))] := by
  decide +kernel
theorem stepT (k : ℕ) (hk : k < 300) : T.take (k + 2) = T.take (k + 1) ++ [nextFast (T.take (k + 1))] := by
  by_cases h0 : k < 25
  · exact stepT_0 k (by omega) h0
  by_cases h25 : k < 50
  · exact stepT_25 k (by omega) h25
  by_cases h50 : k < 75
  · exact stepT_50 k (by omega) h50
  by_cases h75 : k < 100
  · exact stepT_75 k (by omega) h75
  by_cases h100 : k < 125
  · exact stepT_100 k (by omega) h100
  by_cases h125 : k < 150
  · exact stepT_125 k (by omega) h125
  by_cases h150 : k < 175
  · exact stepT_150 k (by omega) h150
  by_cases h175 : k < 200
  · exact stepT_175 k (by omega) h175
  by_cases h200 : k < 225
  · exact stepT_200 k (by omega) h200
  by_cases h225 : k < 250
  · exact stepT_225 k (by omega) h225
  by_cases h250 : k < 275
  · exact stepT_250 k (by omega) h250
  by_cases h275 : k < 300
  · exact stepT_275 k (by omega) h275
  omega
theorem termsT : ∀ k, k ≤ 300 → terms (k + 1) = T.take (k + 1)
  | 0, _ => rfl
  | k + 1, h => by
    rw [show terms (k + 1 + 1) = terms (k + 1) ++ [next (terms (k + 1))] from rfl,
      termsT k (by omega), next_eq, ← stepT k (by omega)]
def W (v : ℕ) : ℕ := [1, 1, 3, 8, 39].getD v 0
theorem finT : ∀ m, m < 300 → 1 ≤ W ((T.take (m + 2)).getLast?.getD 0) ∧ W ((T.take (m + 2)).getLast?.getD 0) < m + 2 ∧
    (T.take (m + 2)).getLast?.getD 0 ≤ (T.take (W ((T.take (m + 2)).getLast?.getD 0))).getLast?.getD 0 + 1 := by
  decide +kernel
end X330005

open OMA.S_oeis_a330005 in
theorem OMA.solution : OMA.R_oeis_a330005_R1_H3_R1.H1 := by
  intro n h1 h2
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨hw1, hw2, hw3⟩ := X330005.finT m (by omega)
  refine ⟨X330005.W ((X330005.T.take (m + 2)).getLast?.getD 0), hw1, hw2, ?_⟩
  have ha : a (m + 2) = (X330005.T.take (m + 2)).getLast?.getD 0 := by
    unfold a; rw [X330005.termsT (m + 1) (by omega)]
  have hb : ∀ j, 1 ≤ j → j ≤ 301 → a j = (X330005.T.take j).getLast?.getD 0 := by
    intro j hj1 hj2
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    unfold a; rw [X330005.termsT j' (by omega)]
  rw [ha, hb _ hw1 (by omega)]
  exact hw3
