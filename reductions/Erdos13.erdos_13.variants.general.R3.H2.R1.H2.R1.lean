import OMAReductions.R_Erdos13_erdos_13_variants_general_R3_H2_R1

namespace OMA.R_Erdos13_erdos_13_variants_general_R3_H2_R1_H2_R1

open Finset

/-- Dense interval sumset lemma. For two summands use reflection and count
the holes. For further summands translate the previous interval by the
elements of B, whose consecutive gaps are at most h+1. -/
def H1 : Prop :=
  ∀ r u L h : ℕ, 2 ≤ r → 4 * h ≤ L →
    ∀ B ⊆ Icc u (u + L), B.card + h = L + 1 →
    ∀ s ∈ Icc (r * (u + h)) (r * (u + L - h)),
      ∃ b : Fin r → ℕ, (∀ i, b i ∈ B) ∧ ∑ i, b i = s

/-- Stability at a strict record of the excess over aligned prefixes.
Every nonempty terminal string of blocks has more elements than blocks.
For sufficiently large excess the top interval must then be nearly full. -/
def H2 : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∃ K : ℕ, ∀ L : ℕ, ∀ A ⊆ Icc 1 ((r + 1) * L),
    (∀ a ∈ A, ∀ b : Fin r → ℕ, (∀ i, b i ∈ A) → (∀ i, a < b i) →
      ¬ (a ∣ ∑ i, b i)) →
    L + K < A.card →
    (∀ m < L, L - m < (A.filter fun x => (r + 1) * m < x).card) →
    (2 * r + 3) * (L + 1 - (A.filter fun x => r * L ≤ x).card) ≤ L

theorem main : H1 → H2 → OMA.R_Erdos13_erdos_13_variants_general_R3_H2_R1.H2 := by
  intro sums stability r hr
  obtain ⟨K, hk⟩ := stability r hr
  have bound : ∀ L : ℕ, ∀ A ⊆ Icc 1 ((r + 1) * L),
      (∀ a ∈ A, ∀ b : Fin r → ℕ, (∀ i, b i ∈ A) → (∀ i, a < b i) →
        ¬ (a ∣ ∑ i, b i)) → A.card ≤ L + K + 1 := by
    intro L
    induction L using Nat.strong_induction_on with
    | h L ih =>
      intro A sub free
      by_contra! big
      have recd : ∀ m < L, L - m < (A.filter fun x => (r + 1) * m < x).card := by
        intro m hm
        have small := ih m hm (A.filter fun x => ¬ (r + 1) * m < x)
          (fun x hx => mem_Icc.mpr ⟨(mem_Icc.mp (sub (mem_filter.mp hx).1)).1,
            le_of_not_gt (mem_filter.mp hx).2⟩)
          (fun a ha b hb => free a (mem_filter.mp ha).1 b fun i => (mem_filter.mp (hb i)).1)
        have := card_filter_add_card_filter_not (s := A) (fun x => (r + 1) * m < x)
        omega
      let B := A.filter fun x => r * L ≤ x
      let h := L + 1 - B.card
      have dense : (2 * r + 3) * h ≤ L := hk L A sub free (by omega) recd
      have hh : 4 * h ≤ L := le_trans (Nat.mul_le_mul_right h (by omega)) dense
      have bs : B ⊆ Icc (r * L) (r * L + L) := by
        intro x hx
        obtain ⟨ha, hl⟩ := mem_filter.mp hx
        exact mem_Icc.mpr ⟨hl, by simpa [add_mul] using (mem_Icc.mp (sub ha)).2⟩
      have bc : B.card + h = L + 1 := by
        have := card_le_card bs
        rw [Nat.card_Icc] at this
        unfold h
        omega
      let lo := r * (r * L + h)
      let hi := r * (r * L + L - h)
      have eqhi : hi + r * h = (r + 1) * (r * L) := by
        unfold hi
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
        ring
      have width : lo + lo ≤ hi + lo := by
        have : lo ≤ hi := Nat.mul_le_mul_left r (by omega)
        omega
      have span : lo ≤ (r + 1) * (hi - lo) := by
        rw [Nat.mul_sub]
        apply Nat.le_sub_of_add_le
        have e := congrArg (fun x => (r + 1) * x) eqhi
        unfold lo
        nlinarith only [e, Nat.mul_le_mul_left r dense]
      have tail : (A.filter fun x => ¬ r * L ≤ x) ⊆ Ico (r * L - h) (r * L) := by
        intro a ha
        obtain ⟨ha, ht⟩ := mem_filter.mp ha
        refine mem_Ico.mpr ⟨?_, by omega⟩
        by_contra! low
        have pos := (mem_Icc.mp (sub ha)).1
        have avoid : ∀ s ∈ Icc lo hi, ¬ a ∣ s := by
          intro s hs
          obtain ⟨b, hb, eb⟩ := sums r _ _ _ (by omega) hh B bs bc s hs
          rw [← eb]
          exact free a ha b (fun i => (mem_filter.mp (hb i)).1)
            fun i => lt_of_lt_of_le (by omega : a < r * L) (mem_filter.mp (hb i)).2
        by_cases large : lo ≤ (r + 1) * a
        · have p := Nat.mul_le_mul_left (r + 1) (show a + h ≤ r * L by omega)
          rw [Nat.mul_add, Nat.add_mul r 1 h, one_mul] at p
          exact avoid _ (mem_Icc.mpr ⟨large, by omega⟩) (dvd_mul_left a _)
        · have short : a ≤ hi - lo := by
            by_contra! bad
            exact large (span.trans (Nat.mul_le_mul_left _ bad.le))
          have rem := Nat.mod_lt lo (show 0 < a by omega)
          have div := Nat.mod_add_div lo a
          apply avoid (a * (lo / a + 1)) _ (dvd_mul_right _ _)
          rw [Nat.mul_add, mul_one]
          exact mem_Icc.mpr ⟨by omega, by omega⟩
      have ct := card_le_card tail
      rw [Nat.card_Ico] at ct
      have partition := card_filter_add_card_filter_not (s := A) (fun x => r * L ≤ x)
      unfold B at bc
      omega
  refine ⟨(K : ℝ) + 2, ?_⟩
  intro N A sub free
  have h := bound (N / (r + 1) + 1) A (by
    intro a ha
    obtain ⟨p, q⟩ := mem_Icc.mp (sub ha)
    exact mem_Icc.mpr ⟨p, q.trans (by
      rw [Nat.mul_add, mul_one]
      have := Nat.mod_add_div N (r + 1)
      have := Nat.mod_lt N (show 0 < r + 1 by omega)
      omega)⟩) free
  have d : ((N / (r + 1) : ℕ) : ℝ) ≤ (N : ℝ) / (r + 1) := by
    apply (le_div_iff₀ (by positivity)).2
    exact_mod_cast Nat.div_mul_le_self N (r + 1)
  push_cast at d
  have c : (A.card : ℝ) ≤ ((N / (r + 1) : ℕ) : ℝ) + 1 + K + 1 := by exact_mod_cast h
  linarith

end OMA.R_Erdos13_erdos_13_variants_general_R3_H2_R1_H2_R1
