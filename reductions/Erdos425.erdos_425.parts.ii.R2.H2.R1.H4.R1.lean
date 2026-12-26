import OMAReductions.R_Erdos425_erdos_425_parts_ii_R2_H2_R1

namespace OMA.R_Erdos425_erdos_425_parts_ii_R2_H2_R1_H4_R1

open Finset Erdos425 OMA.R_Erdos425_erdos_425_parts_ii_R4

/-- A graph estimate in terms of the numbers of distinct factors on each side. -/
def H1 : Prop :=
  ∀ r : ℕ, 4 ≤ r → ∀ P : ℝ, 1 ≤ P → ∀ A X Y : Finset ℕ,
    RProductsDistinct r A →
    (X.card : ℝ) ≤ 2 * P ^ (r - 1) → (Y.card : ℝ) ≤ 2 * P ^ (r + 1) →
    (∀ a ∈ A, ∃ f : ℕ, f ∣ a ∧ a / f ∈ X ∧ f ∈ Y) →
    (A.card : ℝ) ≤ (2 * r + 10) * P ^ (r + 1)

theorem sparse_bound : H1 := by
  intro r hr P hP A X Y hR hx hy hf
  by_cases h : A.card < 2 * r
  · have ha : (A.card : ℝ) ≤ 2 * r := by exact_mod_cast h.le
    exact (show (A.card : ℝ) ≤ 2 * r + 10 by linarith).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hP))
  obtain ⟨c, hc, hc'⟩ := layer_arith r (by omega) P hP
  choose! f hF using hf
  have hb := rpd_layer (c := c) (f := f) (X := X) (Y := Y)
    (by omega) (le_of_not_gt h) hR hF ((Nat.le_floor hx).trans_lt hc)
  have hb' : (A.card : ℝ) ≤ (c : ℝ) * X.card + Y.card := by exact_mod_cast hb
  have hm := (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg c)).trans hc'
  have hp : 0 ≤ P := by linarith
  linarith [show 0 ≤ (r : ℝ) * P ^ (r + 1) by positivity]

/-- Residual tail with every square divisor leaving a large quotient. -/
def H2 : Prop :=
  ∀ r : ℕ, 4 ≤ r → ∃ C : ℝ, 0 < C ∧
    H2Transfer.ResidualPred r (fun N a =>
      ¬ Squarefree a ∧ 8 ≤ (a / H2Transfer.grande a).primeFactorsList.length ∧
      ∀ d : ℕ, d * d ∣ a → (N : ℝ) ^ H2Transfer.alpha r < ((a / (d * d) : ℕ) : ℝ)) C

lemma pool_card (t u : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ u) (hut : u ≤ t) :
    (((Icc 1 ⌊t⌋₊ ∪ (Icc 1 ⌊u⌋₊).image (fun d : ℕ => d * d))).card : ℝ) ≤ 2 * t := by
  have h : ((Icc 1 ⌊t⌋₊ ∪ (Icc 1 ⌊u⌋₊).image (fun d : ℕ => d * d))).card ≤ ⌊t⌋₊ + ⌊u⌋₊ := by
    refine (card_union_le _ _).trans ?_
    exact (add_le_add le_rfl card_image_le).trans (by simp [Nat.card_Icc])
  have h' : (((Icc 1 ⌊t⌋₊ ∪ (Icc 1 ⌊u⌋₊).image (fun d : ℕ => d * d))).card : ℝ) ≤ (⌊t⌋₊ : ℝ) + (⌊u⌋₊ : ℝ) := by exact_mod_cast h
  linarith [Nat.floor_le ht, Nat.floor_le hu]

lemma cover {r a d : ℕ} {P : ℝ} (hr : 4 ≤ r) (hP : 1 ≤ P)
    (ha : 1 ≤ a) (hn : (a : ℝ) ≤ P ^ (2 * r)) (hd : d * d ∣ a)
    (hq : ((a / (d * d) : ℕ) : ℝ) ≤ P ^ (r + 1)) :
    ∃ f : ℕ, f ∣ a ∧ a / f ∈ (Icc 1 ⌊(P ^ (r - 1))⌋₊ ∪ (Icc 1 ⌊(P ^ (r - 1))⌋₊).image (fun d : ℕ => d * d)) ∧
      f ∈ (Icc 1 ⌊(P ^ (r + 1))⌋₊ ∪ (Icc 1 ⌊(P ^ r)⌋₊).image (fun d : ℕ => d * d)) := by
  have hd0 := Nat.pos_of_dvd_of_pos hd ha
  have hd1 : 1 ≤ d := Nat.pos_of_mul_pos_left hd0
  have hq0 := Nat.div_pos (Nat.le_of_dvd ha hd) hd0
  by_cases h : (d : ℝ) ≤ P ^ (r - 1)
  · refine ⟨a / (d*d), Nat.div_dvd_of_dvd hd, ?_, mem_union_left _ (mem_Icc.mpr ⟨hq0, Nat.le_floor hq⟩)⟩
    rw [Nat.div_div_self hd (by omega)]
    exact mem_union_right _ (mem_image.mpr ⟨d, mem_Icc.mpr ⟨hd1, Nat.le_floor h⟩, rfl⟩)
  have hp : 0 < P := by linarith
  have hdd : (d : ℝ) * d ≤ P ^ (2*r) := by
    exact le_trans (by exact_mod_cast Nat.le_of_dvd ha hd) hn
  rw [mul_comm 2, pow_mul, sq] at hdd
  have hd' : (d : ℝ) ≤ P ^ r := by nlinarith [show 0 ≤ P ^ r by positivity]
  refine ⟨d*d, hd, mem_union_left _ (mem_Icc.mpr ⟨hq0, Nat.le_floor ?_⟩),
    mem_union_right _ (mem_image.mpr ⟨d, mem_Icc.mpr ⟨hd1, Nat.le_floor hd'⟩, rfl⟩)⟩
  by_contra! hbig
  have hpow : P ^ (2*r) ≤ P ^ (r-1) * (P ^ (r-1) * P ^ (r-1)) := by
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_right₀ hP (by omega)
  have hl := mul_lt_mul_of_pos_left (mul_self_lt_mul_self (by positivity) (lt_of_not_ge h))
    (show 0 < P ^ (r-1) by positivity)
  have he : ((a / (d*d) : ℕ) : ℝ) * ((d : ℝ) * d) = a := by
    exact_mod_cast Nat.div_mul_cancel hd
  exact (hn.trans hpow).not_gt (hl.trans_le (by rw [← he]; exact mul_le_mul_of_nonneg_right hbig.le (by positivity)))

theorem main : H1 → H2 → OMA.R_Erdos425_erdos_425_parts_ii_R2_H2_R1.H4 := by
  classical
  intro graph tail r hr
  obtain ⟨C, hc, ht⟩ := tail r hr
  refine ⟨2 * r + 10 + C, by positivity, ?_⟩
  intro N A hA hR hs
  by_cases hn : 1 ≤ N
  · obtain ⟨P, hp, hy, _, he⟩ := exps r N (by omega) hn
    change (N : ℝ) ^ H2Transfer.alpha r = _ at hy
    let Q := fun a : ℕ => ∀ d : ℕ, d*d ∣ a →
      (N : ℝ) ^ H2Transfer.alpha r < ((a / (d*d) : ℕ) : ℝ)
    have hb := ht N (A.filter Q) ((filter_subset _ _).trans hA)
      (rpd_sub (filter_subset _ _) hR) (by
        intro a ha
        obtain ⟨ha, hq⟩ := mem_filter.mp ha
        exact ⟨(hs a ha).1, (hs a ha).2.1, (hs a ha).2.2, hq⟩)
    have hp0 : 0 < P := by linarith
    have hg := graph r hr P hp (A.filter fun a => ¬ Q a)
      ((Icc 1 ⌊(P ^ (r - 1))⌋₊ ∪ (Icc 1 ⌊(P ^ (r - 1))⌋₊).image (fun d : ℕ => d * d))) ((Icc 1 ⌊(P ^ (r + 1))⌋₊ ∪ (Icc 1 ⌊(P ^ r)⌋₊).image (fun d : ℕ => d * d)))
      (rpd_sub (filter_subset _ _) hR)
      (pool_card _ _ (by positivity) (by positivity) le_rfl)
      (pool_card _ _ (by positivity) (by positivity) (pow_le_pow_right₀ hp (by omega))) (by
        intro a ha
        obtain ⟨ha, hq⟩ := mem_filter.mp ha
        unfold Q at hq
        push Not at hq
        obtain ⟨d, hd, hq⟩ := hq
        obtain ⟨ha1, ha2⟩ := mem_Icc.mp (hA ha)
        rw [hy] at hq
        exact cover hr hp ha1 (by rw [← he]; exact_mod_cast ha2) hd hq)
    rw [hy] at hb ⊢
    rw [← card_filter_add_card_filter_not (s := A) Q, Nat.cast_add, add_mul]
    exact (add_le_add hb hg).trans_eq (add_comm _ _)
  · have hem : A = ∅ := eq_empty_of_forall_notMem fun a ha => by
      have := mem_Icc.mp (hA ha)
      omega
    rw [hem, card_empty, Nat.cast_zero]
    positivity

end OMA.R_Erdos425_erdos_425_parts_ii_R2_H2_R1_H4_R1
