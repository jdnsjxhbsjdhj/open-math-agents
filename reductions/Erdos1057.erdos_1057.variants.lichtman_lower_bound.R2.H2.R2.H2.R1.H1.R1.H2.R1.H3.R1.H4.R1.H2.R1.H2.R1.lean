import OMAReductions.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open Filter Real Finset
open scoped BigOperators Classical

namespace OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1

private abbrev Quad := ℕ × ℕ × ℕ × ℕ

private def modulus (u : Quad) : ℕ := u.1 * u.2.1 * u.2.2.1 * u.2.2.2

private noncomputable def smallDivisor (L : ℝ) (q : ℕ) : ℕ :=
  (insert 1 (q.divisors.filter (· ≤ ⌊L⌋₊))).max' (by simp)

private noncomputable def projected (n q d : ℕ) : ℝ :=
  if n.Coprime q ∧ n ≡ 1 [MOD d] then (d.totient : ℝ) / (q.totient : ℝ) else 0

private noncomputable def smoothSlice (x a b α : ℝ) : Finset ℕ :=
  let z₀ := ⌊x ^ ((1 : ℝ) / log (log x) ^ 3)⌋₊
  let y₁ := ⌊x ^ ((1 : ℝ) / (4 * log (log x)))⌋₊
  (Ioc ⌊a * x ^ α⌋₊ ⌊b * x ^ α⌋₊).filter
    (fun n => (∏ p ∈ n.primeFactors.filter (· ≤ z₀), p ^ n.factorization p) < y₁)

private noncomputable def fineDiscrepancy (L : ℝ) (n : ℕ) (u : Quad) : ℝ :=
  (if n ≡ 1 [MOD modulus u] then (1 : ℝ) else 0) -
    projected n (modulus u) (smallDivisor L (modulus u))

private noncomputable def moduli (x r₁ r₂ s₁ s₂ t₁ t₂ m₁ m₂ : ℝ) (rough : Bool) : Finset Quad :=
  let I := smoothSlice x
  let Im0 := I m₁ m₂ (293 / 625)
  let Im := if rough then Im0.filter (fun m => ∃ q ∈ m.primeFactors, ⌊x ^ (0.2844 : ℝ)⌋₊ < q) else Im0
  I r₁ r₂ (1249 / 40000) ×ˢ (I s₁ s₂ (1247 / 80000) ×ˢ (I t₁ t₂ (1247 / 80000) ×ˢ Im))


private def siegelBound (x : ℝ) (B A' N N' : ℕ) (β : ℕ → ℝ) : Prop :=
  ∀ d r k : ℕ, 1 ≤ d → (d : ℝ) ≤ log x ^ B → Nat.Coprime r d → 1 ≤ k → (k : ℝ) ≤ 2 * x →
  |(∑ b ∈ (Ioc N N').filter (fun b => b ≡ r [MOD d] ∧ Nat.Coprime b k), β b) -
  ((1 : ℝ) / (Nat.totient d : ℝ)) *
  (∑ b ∈ (Ioc N N').filter (fun b => Nat.Coprime b (d * k)), β b)| ≤
  (k.divisors.card : ℝ) * (N' : ℝ) / log x ^ A'

private theorem slice_mem_bounds {x a b e : ℝ} {n : ℕ}
    (hx : 0 ≤ x) (ha : 1 ≤ a) (hb : b ≤ 9 / 8)
    (hab : a ≤ b) (hn : n ∈ smoothSlice x a b e) :
    x ^ e < (n : ℝ) ∧ (n : ℝ) ≤ (9 / 8 : ℝ) * x ^ e := by
  rcases mem_Ioc.mp (mem_filter.mp hn).1 with ⟨hl, hu⟩
  have hp := rpow_nonneg hx e
  refine ⟨?_, ?_⟩
  · exact (le_mul_of_one_le_left hp ha).trans_lt (Nat.lt_of_floor_lt hl)
  · exact (Nat.cast_le.mpr hu).trans ((Nat.floor_le (mul_nonneg (by linarith) hp)).trans
      (mul_le_mul_of_nonneg_right hb hp))

private theorem slice_card {x a b e : ℝ} (hx : 0 ≤ x) (ha : 1 ≤ a)
    (hb : b ≤ 9 / 8) (hab : a ≤ b) : ((smoothSlice x a b e).card : ℝ) ≤ (9 / 8 : ℝ) * x ^ e := by
  have hs : smoothSlice x a b e ⊆ Ioc 0 ⌊(9 / 8 : ℝ) * x ^ e⌋₊ := by
    intro n hn
    obtain ⟨hl, hu⟩ := slice_mem_bounds hx ha hb hab hn
    exact mem_Ioc.mpr ⟨by exact_mod_cast (rpow_nonneg hx e).trans_lt hl,
      Nat.le_floor hu⟩
  have h : ((smoothSlice x a b e).card : ℝ) ≤ ((Ioc 0 ⌊(9 / 8 : ℝ) * x ^ e⌋₊).card : ℝ) :=
    Nat.cast_le.mpr (card_le_card hs)
  simp only [Nat.card_Ioc, Nat.sub_zero] at h
  exact h.trans (Nat.floor_le (by positivity))

private theorem moduli_geometry {x r₁ r₂ s₁ s₂ t₁ t₂ m₁ m₂ : ℝ}
    (hx : 1 ≤ x) (hr₁ : 1 ≤ r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂ : r₂ ≤ 9 / 8)
    (hs₁ : 1 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) (hs₂ : s₂ ≤ 9 / 8) (ht₁ : 1 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ 9 / 8)
    (hm₁ : 1 ≤ m₁) (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ 9 / 8) (rough : Bool) :
    let box := moduli x r₁ r₂ s₁ s₂ t₁ t₂ m₁ m₂ rough
    (box.card : ℝ) ≤ 2 * x ^ (3 / 5 : ℝ) ∧
      ∀ u ∈ box, x ^ (332 / 625 : ℝ) < (modulus u : ℝ) := by
  have hx0 : 0 ≤ x := by linarith
  have hx' : 0 < x := by linarith
  let R := smoothSlice x r₁ r₂ (1249 / 40000)
  let S := smoothSlice x s₁ s₂ (1247 / 80000)
  let T := smoothSlice x t₁ t₂ (1247 / 80000)
  let U := smoothSlice x m₁ m₂ (293 / 625)
  let U' := if rough then U.filter (fun m => ∃ q ∈ m.primeFactors, ⌊x ^ (0.2844 : ℝ)⌋₊ < q) else U
  have hu' : U' ⊆ U := by
    dsimp [U']
    split_ifs
    · exact filter_subset _ _
    · exact Subset.rfl
  change ((R ×ˢ (S ×ˢ (T ×ˢ U'))).card : ℝ) ≤ _ ∧
    ∀ u ∈ R ×ˢ (S ×ˢ (T ×ˢ U')), _ < _
  have hp : x ^ (1249 / 40000 : ℝ) * (x ^ (1247 / 80000 : ℝ) *
      (x ^ (1247 / 80000 : ℝ) * x ^ (293 / 625 : ℝ))) = x ^ (332 / 625 : ℝ) := by
    rw [← rpow_add hx', ← rpow_add hx', ← rpow_add hx']
    congr 1
    norm_num
  constructor
  · simp only [card_product, Nat.cast_mul]
    calc
      _ ≤ ((9 / 8 : ℝ) * x ^ (1249 / 40000 : ℝ)) *
          (((9 / 8 : ℝ) * x ^ (1247 / 80000 : ℝ)) *
          (((9 / 8 : ℝ) * x ^ (1247 / 80000 : ℝ)) *
            ((9 / 8 : ℝ) * x ^ (293 / 625 : ℝ)))) := by
        gcongr
        · exact slice_card hx0 hr₁ hr₂ hr₁₂
        · exact slice_card hx0 hs₁ hs₂ hs₁₂
        · exact slice_card hx0 ht₁ ht₂ ht₁₂
        · exact (show (U'.card : ℝ) ≤ (U.card : ℝ) from Nat.cast_le.mpr (card_le_card hu')).trans (slice_card hx0 hm₁ hm₂ hm₁₂)
      _ = (9 / 8 : ℝ) ^ 4 * x ^ (332 / 625 : ℝ) := by rw [← hp]; ring
      _ ≤ 2 * x ^ (3 / 5 : ℝ) := by
        exact mul_le_mul (by norm_num) (rpow_le_rpow_of_exponent_le hx (by norm_num))
          (rpow_nonneg hx0 _) (by norm_num)
  · intro u hu
    simp only [mem_product] at hu
    obtain ⟨hr, hs, ht, hm⟩ := hu
    rw [← hp]
    simp only [modulus, Nat.cast_mul, mul_assoc]
    have hR := (slice_mem_bounds hx0 hr₁ hr₂ hr₁₂ hr).1
    have hS := (slice_mem_bounds hx0 hs₁ hs₂ hs₁₂ hs).1
    have hT := (slice_mem_bounds hx0 ht₁ ht₂ ht₁₂ ht).1
    have hU := (slice_mem_bounds hx0 hm₁ hm₂ hm₁₂ (hu' hm)).1
    gcongr

private theorem left_endpoint_bound {x : ℝ} {M' N N' : ℕ}
    (hx : 1 ≤ x) (hN : x ^ (293 / 625 + 1 / 100000 : ℝ) ≤ (N : ℝ))
    (hNN' : N ≤ N') (hprod : ((M' * N' : ℕ) : ℝ) ≤ 2 * x) :
    (M' : ℝ) ≤ 2 * x ^ (3 / 5 : ℝ) := by
  have hx' : 0 < x := by linarith
  have hn : x ^ (2 / 5 : ℝ) ≤ (N' : ℝ) :=
    (rpow_le_rpow_of_exponent_le hx (by norm_num)).trans
      (hN.trans (Nat.cast_le.mpr hNN'))
  have hp : x ^ (3 / 5 : ℝ) * x ^ (2 / 5 : ℝ) = x := by
    rw [← rpow_add hx', show (3 / 5 + 2 / 5 : ℝ) = 1 by norm_num, rpow_one]
  have hm := mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg M')
  rw [Nat.cast_mul] at hprod
  have h : (M' : ℝ) * x ^ (2 / 5 : ℝ) ≤ (2 * x ^ (3 / 5 : ℝ)) * x ^ (2 / 5 : ℝ) := by
    rw [mul_assoc, hp]
    exact hm.trans hprod
  exact le_of_mul_le_mul_right h (rpow_pos_of_pos hx' _)

private noncomputable def cell (L : ℝ) (β : ℕ → ℝ) (a : ℕ) (v : Quad × ℕ) : ℝ :=
  β v.2 * fineDiscrepancy L (a * v.2) v.1

private noncomputable def diagonal {ι : Type*} (K : Finset ℕ) (V : Finset ι)
    (f : ℕ → ι → ℝ) : ℝ :=
  ∑ a ∈ K, ∑ v ∈ V, f a v ^ 2

private noncomputable def offDiagonal {ι : Type*} (K : Finset ℕ) (V : Finset ι)
    (f : ℕ → ι → ℝ) : ℝ :=
  ∑ a ∈ K, ∑ v ∈ V, ∑ w ∈ V.erase v, f a v * f a w

private theorem square_decomposition {ι : Type*} (K : Finset ℕ) (V : Finset ι)
    (f : ℕ → ι → ℝ) :
    (∑ a ∈ K, (∑ v ∈ V, f a v) ^ 2) = diagonal K V f + offDiagonal K V f := by
  unfold diagonal offDiagonal
  rw [← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [pow_two, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun v hv => ?_
  rw [mul_sum, ← sum_erase_add _ _ hv]
  ring

private theorem weighted_square_bound {ι : Type*} (K : Finset ℕ) (V : Finset ι)
    (f : ℕ → ι → ℝ) (α : ℕ → ℝ) (hα : ∀ a ∈ K, |α a| ≤ 1) :
    (∑ a ∈ K, α a * ∑ v ∈ V, f a v) ^ 2 ≤
      (K.card : ℝ) * (diagonal K V f + offDiagonal K V f) := by
  rw [← square_decomposition]
  refine (sum_mul_sq_le_sq_mul_sq K α (fun a => ∑ v ∈ V, f a v)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
  calc
    _ ≤ ∑ a ∈ K, (1 : ℝ) := sum_le_sum fun a ha => by
      have h := abs_le.mp (hα a ha)
      nlinarith [mul_nonneg (sub_nonneg.mpr h.2) ((show 0 ≤ 1 + α a by linarith [h.1]))]
    _ = K.card := by simp

-- The diagonal bound is uniform in the shape of the box.
def H1 : Prop :=
  ∀ (A B : ℕ), ∀ᶠ x : ℝ in atTop,
    ∀ (box : Finset Quad) (M M' N N' : ℕ) (β : ℕ → ℝ),
      (box.card : ℝ) ≤ 2 * x ^ (3 / 5 : ℝ) →
      (M' : ℝ) ≤ 2 * x ^ (3 / 5 : ℝ) →
      (N' : ℝ) ≤ 2 * x ^ (1 / 2 : ℝ) →
      (∀ u ∈ box, 2 * x ^ (1 / 2 : ℝ) < (modulus u : ℝ)) →
      (∀ b ∈ Ioc N N', |β b| ≤ 1) →
      (card (Ioc M M') : ℝ) *
        diagonal (Ioc M M') (box ×ˢ Ioc N N') (cell (log x ^ B) β) ≤
        (x / log x ^ (A + 1)) ^ 2

-- This signed correlation retains only distinct index pairs.

def H2 : Prop :=
  ∀ r₁ r₂ s₁ s₂ t₁ t₂ m₁ m₂ : ℝ,
    1 ≤ r₁ → r₁ < r₂ → r₂ ≤ 9 / 8 → 1 ≤ s₁ → s₁ < s₂ → s₂ ≤ 9 / 8 →
    1 ≤ t₁ → t₁ < t₂ → t₂ ≤ 9 / 8 → 1 ≤ m₁ → m₁ < m₂ → m₂ ≤ 9 / 8 →
    ∀ (rough : Bool) (A : ℕ), ∃ B A' : ℕ, A + B + 20 ≤ A' ∧ ∀ᶠ x : ℝ in atTop,
      let box := moduli x r₁ r₂ s₁ s₂ t₁ t₂ m₁ m₂ rough
      ∀ (M M' N N' : ℕ) (β : ℕ → ℝ),
        x ^ (3 / 7 - 1 / 500 : ℝ) ≤ (M : ℝ) → M ≤ M' → M' ≤ 2 * M →
        x ^ (293 / 625 + 1 / 100000 : ℝ) ≤ (N : ℝ) → (N : ℝ) ≤ x ^ ((1 : ℝ) / 2) →
        N ≤ N' → N' ≤ 2 * N → x / log x ^ (A + 20) < ((M' * N' : ℕ) : ℝ) → ((M' * N' : ℕ) : ℝ) ≤ 2 * x →
        (∀ b ∈ Ioc N N', |β b| ≤ 1) →
        siegelBound x B A' N N' β →
        (card (Ioc M M') : ℝ) *
          offDiagonal (Ioc M M') (box ×ˢ Ioc N N') (cell (log x ^ B) β) ≤
          (x / log x ^ (A + 1)) ^ 2

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1.H2 := by
  intro hdiag hoff
  intro r₁ r₂ s₁ s₂ t₁ t₂ m₁ m₂ hr₁ hr₁₂ hr₂ hs₁ hs₁₂ hs₂ ht₁ ht₁₂ ht₂ hm₁ hm₁₂ hm₂ rough A
  obtain ⟨B, A', hA', hcor⟩ :=
    hoff r₁ r₂ s₁ s₂ t₁ t₂ m₁ m₂ hr₁ hr₁₂ hr₂ hs₁ hs₁₂ hs₂ ht₁ ht₁₂ ht₂ hm₁ hm₁₂ hm₂ rough A
  refine ⟨B, A', hA', ?_⟩
  have hpow : ∀ᶠ x : ℝ in atTop, 2 ≤ x ^ (39 / 1250 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop 2
  filter_upwards [hdiag A B, hcor, eventually_ge_atTop (1 : ℝ), hpow,
    tendsto_log_atTop.eventually_ge_atTop 2] with x hd hc hx hp hlog
  let box := moduli x r₁ r₂ s₁ s₂ t₁ t₂ m₁ m₂ rough
  dsimp only
  intro M M' N N' α β hM hMM' hM'2M hN hNhalf hNN' hN'2N hprodlo hprodhi hα hβ hsw
  let K := Ioc M M'
  let V := box ×ˢ Ioc N N'
  let f := cell (log x ^ B) β
  change |∑ u ∈ box, ∑ a ∈ K, α a *
    ∑ b ∈ Ioc N N', f a (u, b)| ≤ x / log x ^ A
  have hsum : (∑ u ∈ box, ∑ a ∈ K, α a * ∑ b ∈ Ioc N N', f a (u, b)) =
      ∑ a ∈ K, α a * ∑ v ∈ V, f a v := by
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [show V = box ×ˢ Ioc N N' from rfl, sum_product]
    simp_rw [mul_sum]
  rw [hsum]
  obtain ⟨hbox, hq⟩ := moduli_geometry hx hr₁ hr₁₂.le hr₂ hs₁ hs₁₂.le hs₂ ht₁ ht₁₂.le ht₂ hm₁ hm₁₂.le hm₂ rough
  have hx' : 0 < x := by linarith
  have hq' : ∀ u ∈ box, 2 * x ^ (1 / 2 : ℝ) < (modulus u : ℝ) := by
    intro u hu
    refine lt_of_le_of_lt ?_ (hq u hu)
    rw [show (332 / 625 : ℝ) = 39 / 1250 + 1 / 2 by norm_num, rpow_add hx']
    gcongr
  have hMp := left_endpoint_bound hx hN hNN' hprodhi
  have hNp : (N' : ℝ) ≤ 2 * x ^ (1 / 2 : ℝ) := by
    have h : (N' : ℝ) ≤ ((2 * N : ℕ) : ℝ) := Nat.cast_le.mpr hN'2N
    push_cast at h
    linarith
  have hd' := hd box M M' N N' β hbox hMp hNp hq' hβ
  have hc' := hc M M' N N' β hM hMM' hM'2M hN hNhalf hNN' hN'2N hprodlo hprodhi hβ hsw
  have hw := weighted_square_bound K V f α hα
  change (K.card : ℝ) * diagonal K V f ≤ _ at hd'
  change (K.card : ℝ) * offDiagonal K V f ≤ _ at hc'
  rw [mul_add] at hw
  have hb : 0 ≤ x / log x ^ A := by positivity
  have hscale : 2 * (x / log x ^ (A + 1)) ^ 2 ≤ (x / log x ^ A) ^ 2 := by
    have hl : 0 < log x := by linarith
    have he : x / log x ^ (A + 1) = (x / log x ^ A) / log x := by
      rw [pow_succ, div_div]
    rw [he, div_pow]
    calc
      _ = (2 * (x / log x ^ A) ^ 2) / log x ^ 2 := by ring
      _ ≤ _ := (div_le_iff₀ (sq_pos_of_pos hl)).mpr (by
        nlinarith [mul_nonneg (sq_nonneg (x / log x ^ A)) (show 0 ≤ log x ^ 2 - 2 by nlinarith)])
  exact abs_le_of_sq_le_sq (hw.trans ((add_le_add hd' hc').trans (by linarith only [hscale]))) hb

end OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1
