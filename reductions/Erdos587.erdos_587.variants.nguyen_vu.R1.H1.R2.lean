import OMAReductions.R_Erdos587_erdos_587_variants_nguyen_vu_R1
import Mathlib

/-! Split by the size of the weight `p`: the sparse range `p ^ 3 ≤ N`, the dense
range `N < p ^ 3 ≤ N ^ 2` (where `|B| ≥ N ^ (1/3)` exceeds the square root of the
length `N / p`), and the trivial range `N ^ 2 < p ^ 3`, closed here because then
`|B| ≤ N / p < N ^ (1/3)`. -/

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos587_erdos_587_variants_nguyen_vu_R1_H1_R2

open scoped BigOperators

/-- Sparse range: small weights, `p ^ 3 ≤ N`. -/
def H1 : Prop :=
  ∃ᵉ (D > 0) (C > 0), ∀ᶠ N : ℕ in Filter.atTop,
    ∀ p : ℕ, 0 < p → p * p * p ≤ N → ∀ B : Finset ℕ, B ⊆ Finset.Icc 1 (N / p) →
      (∀ d : ℕ, 2 ≤ d → B.card ≤ 2 * (N.log2 + 1) * (B.filter (fun b => ¬ d ∣ b)).card) →
      (∀ a k d : ℕ, 0 < k → 0 < d → 16 * N ≤ k * k * k →
        ¬ (Finset.Icc a (a + 2 * k)).image (fun b => d * b) ⊆ B) →
      (∀ S ⊆ B, S.Nonempty → ∀ z : ℕ, (∑ b ∈ S, b) ≠ p * (z * z)) →
      (B.card : ℝ) ≤ C * Real.nthRoot 3 N * (N : ℝ).log ^ D

/-- Dense range: medium weights, `N < p ^ 3 ≤ N ^ 2`. -/
def H2 : Prop :=
  ∃ᵉ (D > 0) (C > 0), ∀ᶠ N : ℕ in Filter.atTop,
    ∀ p : ℕ, 0 < p → N < p * p * p → p * p * p ≤ N * N →
      ∀ B : Finset ℕ, B ⊆ Finset.Icc 1 (N / p) →
      (∀ d : ℕ, 2 ≤ d → B.card ≤ 2 * (N.log2 + 1) * (B.filter (fun b => ¬ d ∣ b)).card) →
      (∀ a k d : ℕ, 0 < k → 0 < d → 16 * N ≤ k * k * k →
        ¬ (Finset.Icc a (a + 2 * k)).image (fun b => d * b) ⊆ B) →
      (∀ S ⊆ B, S.Nonempty → ∀ z : ℕ, (∑ b ∈ S, b) ≠ p * (z * z)) →
      (B.card : ℝ) ≤ C * Real.nthRoot 3 N * (N : ℝ).log ^ D

lemma le_cbrt (x : ℝ) (N : ℕ) (_hx : 0 ≤ x) (h : x ^ 3 ≤ (N : ℝ)) :
    x ≤ Real.nthRoot 3 N := by
  have hr : 0 ≤ Real.nthRoot 3 (N : ℝ) := by
    rw [Real.nthRoot_of_nonneg (Nat.cast_nonneg N)]
    exact Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hp : Real.nthRoot 3 (N : ℝ) ^ 3 = N := Real.pow_nthRoot _ (Or.inr (by decide))
  by_contra hlt
  rw [not_le] at hlt
  have : Real.nthRoot 3 (N : ℝ) ^ 3 < x ^ 3 := pow_lt_pow_left₀ hlt hr (by norm_num)
  linarith

lemma large_card (N p q : ℕ) (_hp : 0 < p) (hN : 0 < N) (hq : q * p ≤ N)
    (hs : N * N < p * p * p) : q * q * q ≤ N := by
  have h3 : (q * p) * (q * p) * (q * p) ≤ N * N * N :=
    Nat.mul_le_mul (Nat.mul_le_mul hq hq) hq
  have h4 : N * (N * N) < N * (p * p * p) := Nat.mul_lt_mul_of_pos_left hs hN
  have h5 : (q * q * q) * (p * p * p) < N * (p * p * p) := by
    calc (q * q * q) * (p * p * p) = (q * p) * (q * p) * (q * p) := by ring
      _ ≤ N * N * N := h3
      _ = N * (N * N) := by ring
      _ < N * (p * p * p) := h4
  exact (Nat.lt_of_mul_lt_mul_right h5).le

theorem main : H1 → H2 → OMA.R_Erdos587_erdos_587_variants_nguyen_vu_R1.H1 := by
  rintro ⟨D1, hD1, C1, hC1, h1⟩ ⟨D2, hD2, C2, hC2, h2⟩
  refine ⟨max D1 D2, lt_max_of_lt_left hD1, C1 + C2 + 1, by linarith, ?_⟩
  filter_upwards [h1, h2, Filter.eventually_ge_atTop 3] with N hN1 hN2 hN3
  intro p hp B hB hrob hnol hw
  have hN3r : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  have hexp : Real.exp 1 ≤ N := by
    have := Real.exp_one_lt_d9
    linarith
  have hL : 1 ≤ Real.log N := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hexp
  have hr : 0 ≤ Real.nthRoot 3 (N : ℝ) := by
    rw [Real.nthRoot_of_nonneg (Nat.cast_nonneg N)]
    exact Real.rpow_nonneg (Nat.cast_nonneg N) _
  set r := Real.nthRoot 3 (N : ℝ) with hrdef
  set L := Real.log (N : ℝ) with hLdef
  have hLD1 : L ^ D1 ≤ L ^ (max D1 D2) := pow_le_pow_right₀ hL (le_max_left _ _)
  have hLD2 : L ^ D2 ≤ L ^ (max D1 D2) := pow_le_pow_right₀ hL (le_max_right _ _)
  have hLD : 1 ≤ L ^ (max D1 D2) := one_le_pow₀ hL
  have hrL : 0 ≤ r * L ^ (max D1 D2) := mul_nonneg hr (by linarith)
  have hcomb : ∀ C' : ℝ, ∀ D' : ℕ, 0 < C' → C' ≤ C1 + C2 + 1 → L ^ D' ≤ L ^ (max D1 D2) →
      C' * r * L ^ D' ≤ (C1 + C2 + 1) * r * L ^ (max D1 D2) := by
    intro C' D' hC' hCle hLle
    have e1 : C' * r * L ^ D' ≤ C' * (r * L ^ (max D1 D2)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLle hr) hC'.le
    have e2 : C' * (r * L ^ (max D1 D2)) ≤ (C1 + C2 + 1) * (r * L ^ (max D1 D2)) :=
      mul_le_mul_of_nonneg_right hCle hrL
    calc C' * r * L ^ D' ≤ _ := e1
      _ ≤ _ := e2
      _ = _ := by ring
  rcases le_or_gt (p * p * p) N with hs | hs
  · exact (hN1 p hp hs B hB hrob hnol hw).trans (hcomb C1 D1 hC1 (by linarith) hLD1)
  rcases le_or_gt (p * p * p) (N * N) with hm | hm
  · exact (hN2 p hp hs hm B hB hrob hnol hw).trans (hcomb C2 D2 hC2 (by linarith) hLD2)
  have hcard : B.card ≤ N / p := by
    have := Finset.card_le_card hB
    simpa using this
  have hq : N / p * p ≤ N := Nat.div_mul_le_self N p
  have hcube : B.card * B.card * B.card ≤ N := by
    have := large_card N p (N / p) hp (by omega) hq hm
    exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul hcard hcard) hcard) this
  have hcubeR : (B.card : ℝ) ^ 3 ≤ (N : ℝ) := by
    have : ((B.card * B.card * B.card : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hcube
    push_cast at this
    nlinarith [this]
  have hle : (B.card : ℝ) ≤ r := le_cbrt _ N (Nat.cast_nonneg _) hcubeR
  have hone : r ≤ (C1 + C2 + 1) * r * L ^ (max D1 D2) := by
    have hC : (1 : ℝ) ≤ C1 + C2 + 1 := by linarith
    have : (1 : ℝ) * r * 1 ≤ (C1 + C2 + 1) * r * L ^ (max D1 D2) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hC hr) hLD (by norm_num)
        (mul_nonneg (by linarith) hr)
    simpa using this
  exact hle.trans hone

end OMA.R_Erdos587_erdos_587_variants_nguyen_vu_R1_H1_R2
