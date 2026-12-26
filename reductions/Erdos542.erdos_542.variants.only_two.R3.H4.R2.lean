import OMAReductions.R_Erdos542_erdos_542_variants_only_two_R3
import Mathlib

/-!
# Reduction for the large-denominator case of Erdős 542

H1 handles the finite range. For the tail, combine the two rough-number
windows of H2 by backward summation, then use the resulting estimate to
pay for the discrepancy in H3. The backward summation-by-parts and
rough-number tail strategy is motivated by He and Yang, Proposition 6
and §3.5 (Zenodo 10.5281/zenodo.25392123). The leaf proofs use elementary
estimates and kernel-checked certificates, with no appeal to the prime
number theorem or external numerical tables.
-/

open scoped BigOperators Classical

namespace OMA.R_Erdos542_erdos_542_variants_only_two_R3_H4_R2

/-- Finite-band bridge covering `250000 < n ≤ 42000000000`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (A : Finset ℕ), 250000 < n → n ≤ 42000000000 → n ∈ A →
    Erdos542.IsLcmFree n A → (∀ a ∈ A, 29 ≤ a) → (∃ a ∈ A, 1001 * a ≤ n) →
    (∑ a ∈ A, (1 : ℝ) / a) ≤ 1

/-- Elementary two-window rough-number and prime bounds for `t ≥ 20`. -/
def H2 : Prop :=
  ∃ (f : ℝ → ℝ) (ρ₀ I₀ : ℝ),
    0 < ρ₀ ∧ I₀ < 1 ∧ (313 / 1000 : ℝ) ≤ Real.log 4 * ρ₀ * (1 - I₀) ∧
    (∀ s : ℝ, 1 ≤ s → 0 ≤ f s) ∧
    (∀ s₁ s₂ : ℝ, 1 ≤ s₁ → s₁ ≤ s₂ → f s₂ ≤ f s₁) ∧
    f 1 ≤ 1 ∧
    (∀ (k : ℕ) (x : Fin (k + 1) → ℝ), StrictMono x → x 0 = 1 →
      (∑ i : Fin k, f (x i.succ) * (x i.succ - x i.castSucc)) ≤ I₀) ∧
    (∀ t : ℝ, 20 ≤ t →
      ρ₀ ≤ t * (∏ p ∈ (Finset.Icc 1 ⌊Real.exp t⌋₊).filter Nat.Prime, (1 - (1 : ℝ) / p)) ∧
      (126 / 100 : ℝ) ≤ t * (∑ p ∈ (Finset.Ioc ⌊Real.exp t⌋₊ ⌊4 * Real.exp t⌋₊).filter Nat.Prime, (1 : ℝ) / p) ∧
      ∀ s : ℝ, 1 ≤ s →
        (∑ m ∈ (Finset.Ioc ⌊Real.exp (s * t) / 4⌋₊ ⌊Real.exp (s * t)⌋₊).filter
            (fun m => 2 ≤ m ∧ ∀ p : ℕ, p.Prime → p ∣ m → Real.exp t < (p : ℝ)), (1 : ℝ) / m) /
          (Real.log 4 * ∏ p ∈ (Finset.Icc 1 ⌊Real.exp t⌋₊).filter Nat.Prime, (1 - (1 : ℝ) / p)) - 1
          ≤ f s - (3 / 100 : ℝ) * Real.exp (-(20 * (s - 1))) ∧
        -(2 * f s) ≤
        (∑ m ∈ (Finset.Ioc ⌊Real.exp (s * t + Real.log 4) / 4⌋₊ ⌊Real.exp (s * t + Real.log 4)⌋₊).filter
            (fun m => 2 ≤ m ∧ ∀ p : ℕ, p.Prime → p ∣ m → Real.exp t < (p : ℝ)), (1 : ℝ) / m) /
          (Real.log 4 * ∏ p ∈ (Finset.Icc 1 ⌊Real.exp t⌋₊).filter Nat.Prime, (1 - (1 : ℝ) / p)) - 1)

/-- Periodic mod-420 divisor cover with coprime buffer on `4 ≤ q < 16` and uniform discrepancy. -/
def H3 : Prop :=
  ∃ (W : ℕ → ℕ → ℝ) (ε : ℝ),
    (∀ d q : ℕ, 0 ≤ W d q) ∧
    (349939 / 1000000000 : ℝ) < ε ∧ ε < (349940 / 1000000000 : ℝ) ∧
    (∀ d : ℕ, d ∣ 420 → ∀ x : ℕ, 2 ≤ x →
      1 ≤ ∑ j ∈ Finset.Icc 1 (x / 2), W (Nat.gcd (d * j) 420) (x / j) / (j : ℝ)) ∧
    (∀ q : ℕ, 4 ≤ q → q < 16 →
      (22405 / 1000000 : ℝ) ≤ W 1 q ∧
      1 + (22405 / 1000000 : ℝ) ≤
        ∑ j ∈ Finset.Icc 1 (q / 2), W (Nat.gcd j 420) (q / j) / (j : ℝ)) ∧
    (∀ x : ℕ, 2 ≤ x →
      |(∑ j ∈ Finset.Icc 1 (x / 2), W (Nat.gcd j 420) (x / j) / (j : ℝ)) - (1 + ε)| ≤
        2942 / (x : ℝ))

open Finset

-- Peel off the least remaining scale, grouping coincident roots.
-- The terminal mass 2 is charged against the hypothesis 3 ≤ L(w).
set_option maxHeartbeats 900000 in
private lemma partition_bound (f : ℝ → ℝ) (z : ℕ → ℝ) (ℓ w : ℝ)
    (hf : ∀ s, 1 ≤ s → 0 ≤ f s)
    (hanti : ∀ x y, 1 ≤ x → x ≤ y → f y ≤ f x)
    (hw : 3 ≤ ℓ * w) (B : Finset ℕ) (b : ℝ)
    (hb : 1 ≤ b) (hbw : b < w)
    (hz : ∀ a ∈ B, b < z a ∧ z a < w)
    (hD : ∀ a ∈ B, 1 - (∑ i ∈ B with z a < z i, (1 : ℝ) / i) ≤ ℓ * z a) :
    ∃ (k : ℕ) (x : Fin (k + 1) → ℝ), StrictMono x ∧ x 0 = b ∧
      (∑ a ∈ B, f (z a) / a) + 2 * f w ≤
        f b * max (ℓ * b - (1 - ∑ a ∈ B, (1 : ℝ) / a)) 0 +
        ℓ * ∑ i : Fin k, f (x i.succ) * (x i.succ - x i.castSucc) := by
  induction B using Finset.strongInductionOn generalizing b with
  | _ B ih =>
    have first (y : ℝ) (hy : b ≤ y) (d : ℝ) :
        f y * (ℓ * b - d) ≤ f b * max (ℓ * b - d) 0 :=
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (hf y (hb.trans hy))).trans
        (mul_le_mul_of_nonneg_right (hanti b y hb hy) (le_max_right _ _))
    by_cases hB : B.Nonempty
    · obtain ⟨a, ha, hmin⟩ := B.exists_min_image (fun i => z i) hB
      have hy := hz a ha
      let C := B.filter fun i => z a < z i
      have hC : C ⊂ B := filter_ssubset.mpr ⟨a, ha, lt_irrefl _⟩
      have nextD (j : ℕ) (hj : j ∈ C) :
          1 - (∑ i ∈ C with z j < z i, (1 : ℝ) / i) ≤ ℓ * z j := by
        obtain ⟨hjB, hjz⟩ := mem_filter.mp hj
        have he : C.filter (fun i => z j < z i) = B.filter (fun i => z j < z i) := by
          ext i
          simp only [C, mem_filter]
          exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,hjz.trans h.2⟩,h.2⟩⟩
        rw [he]
        exact hD j hjB
      obtain ⟨k, x, hx, hx0, htail⟩ := ih C hC (z a) (hb.trans hy.1.le) hy.2
        (fun i hi => ⟨(mem_filter.mp hi).2, (hz i (hC.1 hi)).2⟩) nextD
      rw [max_eq_left (sub_nonneg.mpr (hD a ha))] at htail
      have he : (∑ i ∈ B, f (z i) / i) - f (z a) * (∑ i ∈ B, (1 : ℝ) / i) =
          (∑ i ∈ C, f (z i) / i) - f (z a) * (∑ i ∈ C, (1 : ℝ) / i) := by
        rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
        apply Eq.symm
        apply sum_subset hC.1
        intro i hi hn
        have hzi := (hmin i hi).eq_or_lt.resolve_right (fun h => hn (mem_filter.mpr ⟨hi,h⟩))
        change z a = z i at hzi
        rw [← hzi]
        ring
      refine ⟨k+1, Fin.cons b x, Fin.strictMono_iff_lt_succ.mpr ?_, Fin.cons_zero .., ?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => simpa [hx0] using hy.1
        | succ j => simpa only [Fin.castSucc_succ, Fin.cons_succ] using
            (Fin.strictMono_iff_lt_succ.mp hx j)
      · rw [Fin.sum_univ_succ]
        simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, Fin.castSucc_succ, hx0]
        linarith only [he, htail, first (z a) hy.1.le (1 - ∑ i ∈ B, (1 : ℝ) / i)]
    · rw [not_nonempty_iff_eq_empty.mp hB]
      refine ⟨1, Fin.cons b (fun _ => w), Fin.strictMono_iff_lt_succ.mpr ?_, Fin.cons_zero .., ?_⟩
      · intro i
        rw [Fin.eq_zero i]
        exact hbw
      · simp only [sum_empty, zero_add, sub_zero, Fin.sum_univ_one, Fin.castSucc_zero,
          Fin.cons_zero, Fin.cons_succ]
        linarith only [first w hbw.le 1, mul_le_mul_of_nonneg_left hw (hf w (hb.trans hbw.le))]

-- Descend through the sets of roots above each threshold. At the bottom
-- retain half the exponential saving to pay for the discrepancy of the cover.
set_option maxHeartbeats 1500000 in
private lemma backward (f : ℝ → ℝ) (z : ℕ → ℝ) (A : Finset ℕ) (K w I : ℝ)
    (hf : ∀ s, 1 ≤ s → 0 ≤ f s)
    (hanti : ∀ x y, 1 ≤ x → x ≤ y → f y ≤ f x) (hf1 : f 1 ≤ 1)
    (hriem : ∀ (k : ℕ) (x : Fin (k + 1) → ℝ), StrictMono x → x 0 = 1 →
      (∑ i : Fin k, f (x i.succ) * (x i.succ - x i.castSucc)) ≤ I)
    (hK : 0 ≤ K) (hw : 20 < w) (hwK : 3 ≤ K * w)
    (hz : ∀ a ∈ A, 20 < z a ∧ z a < w)
    (step : ∀ t : ℝ, 20 ≤ t → t < w →
      let B := A.filter (fun a => t < z a)
      1 - (∑ a ∈ B, (1 : ℝ) / a) +
          (∑ a ∈ B, 3 / 100 * Real.exp (-(20 * (z a / t - 1))) / a) ≤
        K * t * (1 - I) + (∑ a ∈ B, f (z a / t) / a) + 2 * f (w / t)) :
    1 - (∑ a ∈ A, (1 : ℝ) / a) +
        (∑ a ∈ A, 3 / 100 * Real.exp (-(20 * (z a / 20 - 1))) / a) / 2 ≤ K * 20 := by
  have bound (B : Finset ℕ) (t : ℝ) (ht : 20 ≤ t) (htw : t < w)
      (he : B = A.filter (fun a => t < z a)) :
      1 - (∑ a ∈ B, (1 : ℝ) / a) +
        (∑ a ∈ B, 3 / 100 * Real.exp (-(20 * (z a / t - 1))) / a) / 2 ≤ K * t := by
    induction B using Finset.strongInductionOn generalizing t with
    | _ B ih =>
      have ht0 : 0 < t := by linarith
      have hb (a : ℕ) (ha : a ∈ B) : a ∈ A ∧ t < z a := mem_filter.mp (he ▸ ha)
      have hd (a : ℕ) (ha : a ∈ B) :
          1 - (∑ i ∈ B with z a / t < z i / t, (1 : ℝ) / i) ≤ K * t * (z a / t) := by
        obtain ⟨haA, hta⟩ := hb a ha
        let C := B.filter fun i => z a / t < z i / t
        have hC : C ⊂ B := filter_ssubset.mpr ⟨a,ha,lt_irrefl _⟩
        have hc : C = A.filter (fun i => z a < z i) := by
          ext i
          simp only [C, he, mem_filter, div_lt_div_iff_of_pos_right ht0]
          exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,hta.trans h.2⟩,h.2⟩⟩
        have h := ih C hC (z a) (hz a haA).1.le (hz a haA).2 hc
        rw [show K * t * (z a / t) = K * z a by field_simp]
        exact le_trans (le_add_of_nonneg_right (div_nonneg
          (sum_nonneg fun i _ => by positivity) (by norm_num))) h
      obtain ⟨k,x,hx,hx0,hpart⟩ := partition_bound f (fun i => z i / t) (K*t) (w/t)
        hf hanti (by rw [show K * t * (w / t) = K * w by field_simp]; exact hwK)
        B 1 le_rfl ((one_lt_div ht0).mpr htw)
        (fun i hi => ⟨(one_lt_div ht0).mpr (hb i hi).2,
          (div_lt_div_iff_of_pos_right ht0).mpr (hz i (hb i hi).1).2⟩) hd
      rw [mul_one] at hpart
      have hsum := mul_le_mul_of_nonneg_left (hriem k x hx hx0) (mul_nonneg hK ht0.le)
      have hs := step t ht htw
      dsimp only at hs
      rw [← he] at hs
      let d := 1 - (∑ a ∈ B, (1 : ℝ) / a)
      let R := ∑ a ∈ B, 3 / 100 * Real.exp (-(20 * (z a / t - 1))) / a
      have hR : 0 ≤ R := sum_nonneg fun i _ => by positivity
      have hh : d + R ≤ K*t + max (K*t - d) 0 := by
        have hm := mul_le_mul_of_nonneg_right hf1 (le_max_right (K*t - d) 0)
        dsimp only [d, R] at *
        linarith only [hm, hs, hpart, hsum]
      change d + R / 2 ≤ K*t
      rcases max_choice (K*t - d) 0 with h|h <;> rw [h] at hh <;> linarith only [hh, hR]
  exact bound A 20 le_rfl hw (filter_true_of_mem (fun a ha => (hz a ha).1)).symm

private lemma exp_twenty : 200000000 ≤ Real.exp 20 ∧ Real.exp 20 < 5250000000 := by
  have h := abs_le.mp (Real.exp_bound (x := 1) (by norm_num) (n := 5) (by decide))
  norm_num [sum_range_succ, Nat.factorial] at h
  have e : Real.exp 20 = Real.exp 1 ^ 20 := by
    rw [show (20 : ℝ) = ↑(20 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
  rw [e]
  constructor
  · calc
      _ ≤ (2.65 : ℝ) ^ 20 := by norm_num
      _ ≤ _ := by gcongr; linarith
  · calc
      _ ≤ (3 : ℝ) ^ 20 := by gcongr; linarith
      _ < _ := by norm_num

private lemma log_window {n : ℝ} (hn : 42000000000 < n) :
    20 < Real.log (n / 8) ∧ Real.log (n / 8) ≤ n / 800000000 := by
  have hn0 : 0 < n := by linarith
  have he := Real.exp_pos 20
  constructor
  · exact (Real.lt_log_iff_exp_lt (by positivity)).mpr (by linarith [exp_twenty.2])
  · have h := Real.log_le_sub_one_of_pos (show 0 < n / 8 / Real.exp 20 by positivity)
    rw [Real.log_div (by positivity) he.ne', Real.log_exp] at h
    have h' := div_le_div_of_nonneg_left (show 0 ≤ n / 8 by positivity)
      (by norm_num) exp_twenty.1
    linarith

-- Packing the disjoint multiples. The weight on a selected point of J
-- comes from its whole block. An unselected point pays for itself.
set_option maxHeartbeats 2200000 in
private lemma packing (n : ℕ) (A J D : Finset ℕ) (hn : 0 < n)
    (hA : Erdos542.IsLcmFree n A)
    (hJ : ∀ m ∈ J, m ∈ Ioc (n / 8) (n / 2) ∧ Nat.gcd m 420 = 1 ∧
      ∀ a ∈ A, a ∣ m → a = m)
    (hD : D ⊆ A) (hd : ∀ a ∈ D, Nat.gcd a 420 = 1 ∧ 8*a ≤ n) (h3 : H3) :
    ∃ ε : ℝ, 349939 / 1000000000 < ε ∧ ε < 349940 / 1000000000 ∧
      (∑ a ∈ A, (1 : ℝ) / a) + 22405 / 1000000 * (∑ m ∈ J, (1 : ℝ) / m) +
        ε * (∑ a ∈ D, (1 : ℝ) / a) - (∑ _a ∈ D, (2000 : ℝ) / n) ≤
        1 + ε + 1471 / n := by
  obtain ⟨W, ε, hW, hlo, hhi, cover, buf, disc⟩ := h3
  refine ⟨ε, hlo, hhi, ?_⟩
  let c : ℝ := 22405 / 1000000
  let q (a : ℕ) := 2*n / a
  let wt (m : ℕ) := W (Nat.gcd m 420) (q m) / (m : ℝ)
  let M (a : ℕ) := (Icc 1 (n/a)).image (fun j => a*j)
  have hq (m : ℕ) (hm : m ∈ J) : 4 ≤ q m ∧ q m < 16 := by
    have h := mem_Ioc.mp (hJ m hm).1
    have hm0 : 0 < m := by omega
    exact ⟨(Nat.le_div_iff_mul_le hm0).mpr (by omega),
      (Nat.div_lt_iff_lt_mul hm0).mpr (by omega)⟩
  have hM (a : ℕ) (ha : a ∈ A) (m : ℕ) (hm : m ∈ M a) :
      m ∈ Icc 1 n ∧ a ∣ m := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
    have h := mem_Icc.mp (hA.1 ha)
    obtain ⟨hj1,hj2⟩ := mem_Icc.mp hj
    exact ⟨mem_Icc.mpr ⟨Nat.mul_pos h.1 hj1, by
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le h.1).mp hj2⟩, dvd_mul_right _ _⟩
  have disj : (A : Set ℕ).PairwiseDisjoint M := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro m hma hmb
    obtain ⟨hm,da⟩ := hM a ha m hma
    obtain ⟨hm1,hm2⟩ := mem_Icc.mp hm
    exact (hA.2 ha hb hab).not_ge
      ((Nat.le_of_dvd hm1 (Nat.lcm_dvd da (hM b hb m hmb).2)).trans hm2)
  have outside : Disjoint (A.biUnion M) (J \ A) := by
    apply Finset.disjoint_left.mpr
    intro m hm h
    obtain ⟨a,ha,ham⟩ := mem_biUnion.mp hm
    obtain ⟨hj,hna⟩ := mem_sdiff.mp h
    exact hna ((hJ m hj).2.2 a ha (hM a ha m ham).2 ▸ ha)
  have sub : A.biUnion M ∪ (J \ A) ⊆ Icc 1 n := by
    intro m hm
    rcases mem_union.mp hm with h|h
    · obtain ⟨a,ha,ham⟩ := mem_biUnion.mp h
      exact (hM a ha m ham).1
    · have := mem_Ioc.mp (hJ m (mem_sdiff.mp h).1).1
      exact mem_Icc.mpr (by omega)
  have total := sum_le_sum_of_subset_of_nonneg (f := wt) sub
    (fun m _ _ => div_nonneg (hW _ _) (Nat.cast_nonneg _))
  rw [sum_union outside, sum_biUnion disj] at total
  have top : (∑ m ∈ Icc 1 n, wt m) ≤ 1 + ε + 1471 / n := by
    have h := (abs_le.mp (disc (2*n) (by omega))).2
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2), Nat.cast_mul, Nat.cast_ofNat] at h
    change (∑ m ∈ Icc 1 n, wt m) - (1 + ε) ≤ 2942 / (2 * (n : ℝ)) at h
    rw [show (2942 : ℝ) / (2*n) = 1471 / n by ring] at h
    linarith only [h]
  have hout : (∑ m ∈ J \ A, c * (1 / (m : ℝ))) ≤ ∑ m ∈ J \ A, wt m := by
    apply sum_le_sum
    intro m hm
    have hj := (mem_sdiff.mp hm).1
    unfold wt
    rw [(hJ m hj).2.1, ← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right (buf _ (hq m hj).1 (hq m hj).2).1 (Nat.cast_nonneg _)
  have blocks : (∑ a ∈ A, ((1 : ℝ) / a + (if a ∈ J then c * (1 / a) else 0) +
        (if a ∈ D then ε * (1 / a) - 2000 / n else 0))) ≤ ∑ a ∈ A, ∑ m ∈ M a, wt m := by
    apply sum_le_sum
    intro a ha
    obtain ⟨ha1,han⟩ := mem_Icc.mp (hA.1 ha)
    have ha0 : 0 < a := ha1
    have har : 0 < (a : ℝ) := by exact_mod_cast ha0
    have hq2 : 2 ≤ q a := (Nat.le_div_iff_mul_le ha0).mpr (by omega)
    have formula : (∑ m ∈ M a, wt m) =
        (∑ j ∈ Icc 1 (q a / 2), W (Nat.gcd (Nat.gcd a 420 * j) 420) (q a / j) / (j : ℝ)) / a := by
      have half : q a / 2 = n / a := by
        unfold q
        rw [Nat.div_div_eq_div_mul, mul_comm a, ← Nat.div_div_eq_div_mul,
          Nat.mul_div_cancel_left n (by decide : 0 < 2)]
      unfold M
      rw [sum_image (fun i _ j _ h => Nat.eq_of_mul_eq_mul_left ha0 h), half,
        div_eq_mul_inv, sum_mul]
      apply sum_congr rfl
      intro j _
      have hg : Nat.gcd (Nat.gcd a 420 * j) 420 = Nat.gcd (a*j) 420 := by
        rw [← Nat.gcd_mul_right, Nat.gcd_assoc, Nat.gcd_eq_right (dvd_mul_right _ _)]
      unfold wt q
      rw [hg, Nat.div_div_eq_div_mul, Nat.cast_mul]
      ring
    rw [formula]
    by_cases hj : a ∈ J
    · have hna : a ∉ D := by
        intro h
        have := (hd a h).2
        have := mem_Ioc.mp (hJ a hj).1
        omega
      rw [if_pos hj, if_neg hna, (hJ a hj).2.1]
      simp only [one_mul]
      apply le_trans (b := (1+c)/a) (by apply le_of_eq; ring)
      exact div_le_div_of_nonneg_right (buf _ (hq a hj).1 (hq a hj).2).2 har.le
    rw [if_neg hj, add_zero]
    by_cases h : a ∈ D
    · rw [if_pos h, (hd a h).1]
      simp only [one_mul]
      have hdsc := (abs_le.mp (disc (q a) hq2)).1
      have hq0 : 0 < (q a : ℝ) := by exact_mod_cast (by omega : 0 < q a)
      have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
      have err : (2942 : ℝ) / q a / a ≤ 2000 / n := by
        have hmul : 3*n ≤ 2*(q a * a) := by
          have hlt : 2*n < q a * a + a := Nat.lt_div_mul_add ha0
          have := (hd a h).2
          omega
        have hreal : (3 : ℝ)*n ≤ 2*((q a : ℝ)*a) := by exact_mod_cast hmul
        field_simp
        linarith only [hreal,hn0]
      have hlow := div_le_div_of_nonneg_right hdsc har.le
      simp only [div_eq_mul_inv] at hlow err ⊢
      linarith only [hlow,err]
    · rw [if_neg h, add_zero]
      exact div_le_div_of_nonneg_right (cover _ (Nat.gcd_dvd_right _ _) _ hq2) har.le
  rw [sum_add_distrib, sum_add_distrib, sum_ite_mem, sum_ite_mem,
    inter_eq_right.mpr hD, sum_sub_distrib, ← mul_sum, ← mul_sum] at blocks
  rw [← mul_sum] at hout
  have hj : (∑ m ∈ J \ A, (1 : ℝ) / m) + (∑ m ∈ A ∩ J, (1 : ℝ) / m) =
      ∑ m ∈ J, (1 : ℝ) / m := by
    rw [inter_comm, ← sum_union (disjoint_sdiff_inter _ _), sdiff_union_inter]
  unfold c at blocks hout
  linarith only [blocks, hout, total, top, congrArg (fun x : ℝ => 22405 / 1000000 * x) hj]

private lemma window_eq (n : ℕ) (w : ℝ) (h : Real.exp w = n / 8) :
    Ioc ⌊Real.exp w⌋₊ ⌊4 * Real.exp w⌋₊ = Ioc (n / 8) (n / 2) := by
  ext m
  rw [mem_Ioc, mem_Ioc, Nat.floor_lt (Real.exp_pos w).le, Nat.le_floor_iff (by positivity),
    h, Nat.div_lt_iff_lt_mul (by decide : 0 < 8), Nat.le_div_iff_mul_le (by decide : 0 < 2),
    div_lt_iff₀ (by norm_num), show 4 * ((n : ℝ)/8) = n/2 by ring, le_div_iff₀ (by norm_num)]
  norm_cast

-- A rough number outside J has a proper selected divisor. Summing over
-- all witnesses is an upper bound, so this step needs no uniqueness.
set_option maxHeartbeats 1200000 in
private lemma rough_cover (n : ℕ) (A J B : Finset ℕ) (z : ℕ → ℝ) (t : ℝ)
    (ht : 20 ≤ t) (ha : ∀ a ∈ A, 29 ≤ a)
    (he : ∀ a ∈ A, Real.exp (z a) = n / (2 * (a : ℝ)))
    (hJ : ∀ m ∈ Ioc (n/8) (n/2), Nat.gcd m 420 = 1 → (∀ a ∈ A, a ∣ m → a = m) → m ∈ J)
    (hB : ∀ a ∈ A, Nat.gcd a 420 = 1 → t < z a → a ∈ B) :
    let P := fun m : ℕ => 2 ≤ m ∧ ∀ p : ℕ, p.Prime → p ∣ m → Real.exp t < (p : ℝ)
    (∑ m ∈ Ioc (n/8) (n/2) with P m, (1 : ℝ) / m) ≤ (∑ m ∈ J, (1 : ℝ) / m) +
      ∑ a ∈ B, (∑ j ∈ Ioc ⌊Real.exp (z a) / 4⌋₊ ⌊Real.exp (z a)⌋₊ with P j, (1 : ℝ) / j) / a := by
  intro P
  let Q (a : ℕ) := (Ioc ⌊Real.exp (z a) / 4⌋₊ ⌊Real.exp (z a)⌋₊).filter P
  let g (x : Sigma (fun _ : ℕ => ℕ)) := x.1 * x.2
  let T := (B.sigma Q).image g
  have sub : (Ioc (n/8) (n/2)).filter P ⊆ J ∪ T := by
    intro m hm
    obtain ⟨hwin,hm2,hr⟩ := mem_filter.mp hm
    have cop (a : ℕ) (d : a ∣ m) : Nat.gcd a 420 = 1 := by
      apply Nat.coprime_of_dvd
      intro p hp hpa hp420
      have he' := exp_twenty.1.trans (Real.exp_le_exp.mpr ht)
      have hp' : (p : ℝ) ≤ 420 := by exact_mod_cast Nat.le_of_dvd (by decide : 0 < 420) hp420
      exact (hr p hp (hpa.trans d)).not_ge (by linarith)
    by_cases hfree : ∀ a ∈ A, a ∣ m → a = m
    · exact mem_union_left _ (hJ m hwin (cop m dvd_rfl) hfree)
    push Not at hfree
    obtain ⟨a,haA,d,ne⟩ := hfree
    have hc := cop a d
    obtain ⟨q,rfl⟩ := d
    have ha0 : 0 < a := by have := ha a haA; omega
    have hq : 2 ≤ q := by
      by_contra! h
      rcases (by omega : q = 0 ∨ q = 1) with rfl|rfl
      · simp at hm2
      · simp at ne
    have hqr : ∀ p : ℕ, p.Prime → p ∣ q → Real.exp t < (p : ℝ) :=
      fun p hp dp => hr p hp (dp.trans (dvd_mul_left _ _))
    have hbounds : Real.exp (z a) / 4 < (q : ℝ) ∧ (q : ℝ) ≤ Real.exp (z a) := by
      obtain ⟨hl,hu⟩ := mem_Ioc.mp hwin
      have hl' : (n : ℝ) < a * (q : ℝ) * 8 := by
        exact_mod_cast (Nat.div_lt_iff_lt_mul (by decide : 0 < 8)).mp hl
      have hu' : (a : ℝ) * q * 2 ≤ n := by
        exact_mod_cast (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp hu
      rw [he a haA, div_lt_iff₀ (by norm_num), div_lt_iff₀ (by positivity),
        le_div_iff₀ (by positivity)]
      constructor <;> linarith only [hl',hu']
    obtain ⟨p,hp,dp⟩ := Nat.exists_prime_and_dvd (by omega : q ≠ 1)
    have hpq : (p : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd (by omega : 0 < q) dp
    have hza := Real.exp_lt_exp.mp ((hqr p hp dp).trans_le (hpq.trans hbounds.2))
    refine mem_union_right _ (mem_image.mpr ⟨⟨a,q⟩, mem_sigma.mpr ⟨hB a haA hc hza, ?_⟩, rfl⟩)
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt (by positivity)).mpr hbounds.1,
      (Nat.le_floor_iff (by positivity)).mpr hbounds.2⟩, hq, hqr⟩
  apply le_trans (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => by positivity))
  have hu : (∑ m ∈ J ∪ T, (1 : ℝ) / m) ≤ (∑ m ∈ J, (1 : ℝ) / m) + ∑ m ∈ T, (1 : ℝ) / m := by
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)
  apply le_trans hu
  apply add_le_add_right
  unfold T
  apply le_trans (sum_image_le_of_nonneg (fun _ _ => by positivity))
  rw [sum_sigma]
  apply le_of_eq
  apply sum_congr rfl
  intro a _
  rw [div_eq_mul_inv _ (a : ℝ), sum_mul]
  apply sum_congr rfl
  intro i _
  simp only [g, Nat.cast_mul]
  ring

-- Use the fixed slope U / 0.313. The Mertens and integral bounds
-- imply U / V ≤ K t (1 - I) directly, without enlarging I.
set_option maxHeartbeats 1900000 in
private lemma tail (n : ℕ) (A J D : Finset ℕ) (z : ℕ → ℝ) (w : ℝ)
    (ha : ∀ a ∈ A, 29 ≤ a) (hw : 20 < w) (hew : Real.exp w = n / 8)
    (he : ∀ a ∈ A, Real.exp (z a) = n / (2 * (a : ℝ)))
    (hJ : ∀ m ∈ Ioc (n/8) (n/2), Nat.gcd m 420 = 1 → (∀ a ∈ A, a ∣ m → a = m) → m ∈ J)
    (hD : ∀ a ∈ A, Nat.gcd a 420 = 1 → 20 < z a → a ∈ D)
    (hz : ∀ a ∈ D, 20 < z a ∧ z a < w) (h2 : H2) :
    let U := ∑ m ∈ J, (1 : ℝ) / m
    126 / 100 ≤ w * U ∧
    1 - (∑ a ∈ D, (1 : ℝ) / a) +
        (∑ a ∈ D, 3 / 100 * Real.exp (-(20 * (z a / 20 - 1))) / a) / 2 ≤
      U / (313 / 1000) * 20 := by
  intro U
  obtain ⟨f,ρ,I,hρ,hI,hc,hf,hanti,hf1,hr,H⟩ := h2
  have hw0 : 0 < w := by linarith
  have hu : 0 ≤ U := sum_nonneg fun _ _ => by positivity
  have prime : 126 / 100 ≤ w * U := by
    apply le_trans (H w hw.le).2.1
    apply mul_le_mul_of_nonneg_left _ hw0.le
    rw [window_eq n w hew]
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
    intro p hp
    obtain ⟨hm,hp⟩ := mem_filter.mp hp
    apply hJ p hm
    · apply hp.coprime_iff_not_dvd.mpr
      intro hd
      have hp420 : (p : ℝ) ≤ 420 := by exact_mod_cast Nat.le_of_dvd (by decide : 0 < 420) hd
      have hmem := (mem_Ioc.mp ((window_eq n w hew).symm ▸ hm :
        p ∈ Ioc ⌊Real.exp w⌋₊ ⌊4 * Real.exp w⌋₊)).1
      have hpw := (Nat.floor_lt (Real.exp_pos w).le).mp hmem
      linarith only [hp420,hpw,exp_twenty.1,Real.exp_le_exp.mpr hw.le]
    · intro a haA hd
      exact ((Nat.dvd_prime hp).mp hd).resolve_left (by have := ha a haA; omega)
  refine ⟨prime, backward f z D _ w I hf hanti hf1 hr (by positivity) hw ?_ hz ?_⟩
  · linarith only [prime]
  intro t ht htw B
  have ht0 : 0 < t := by linarith
  let P := fun m : ℕ => 2 ≤ m ∧ ∀ p : ℕ, p.Prime → p ∣ m → Real.exp t < (p : ℝ)
  let S := ∑ m ∈ Ioc (n/8) (n/2) with P m, (1 : ℝ) / m
  let Q (a : ℕ) := ∑ j ∈ Ioc ⌊Real.exp (z a) / 4⌋₊ ⌊Real.exp (z a)⌋₊ with P j, (1 : ℝ) / j
  let V := Real.log 4 * ∏ p ∈ (Icc 1 ⌊Real.exp t⌋₊).filter Nat.Prime, (1 - (1 : ℝ) / p)
  obtain ⟨hprod,_,bounds⟩ := H t ht
  have hlog : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hV : Real.log 4 * ρ ≤ t * V := by
    unfold V
    rw [mul_left_comm t]
    exact mul_le_mul_of_nonneg_left hprod hlog.le
  have hV0 : 0 < V := pos_of_mul_pos_right ((mul_pos hlog hρ).trans_le hV) ht0.le
  have norm : U / V ≤ U / (313 / 1000) * t * (1 - I) := by
    have h := hc.trans (mul_le_mul_of_nonneg_right hV (sub_nonneg.mpr hI.le))
    field_simp
    linarith only [mul_le_mul_of_nonneg_left h hu]
  have low : -(2 * f (w/t)) ≤ S / V - 1 := by
    have h := (bounds (w/t) ((one_le_div ht0).mpr htw.le)).2
    rw [div_mul_cancel₀ _ ht0.ne', Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 4),
      mul_div_cancel_right₀ _ (by norm_num : (4 : ℝ) ≠ 0), mul_comm (Real.exp w),
      window_eq n w hew] at h
    exact h
  have cover : S ≤ U + ∑ a ∈ B, Q a / a :=
    rough_cover n A J B z t ht ha he hJ
      (fun a haA hcop hta => mem_filter.mpr ⟨hD a haA hcop (ht.trans_lt hta), hta⟩)
  have up : (∑ a ∈ B, Q a / a) / V ≤
      (∑ a ∈ B, (1 : ℝ) / a) + (∑ a ∈ B, f (z a / t) / a) -
      ∑ a ∈ B, 3 / 100 * Real.exp (-(20 * (z a / t - 1))) / a := by
    rw [div_eq_mul_inv, sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_le_sum
    intro a haB
    have h := (bounds (z a/t) ((one_le_div ht0).mpr (mem_filter.mp haB).2.le)).1
    rw [div_mul_cancel₀ _ ht0.ne'] at h
    change Q a / V - 1 ≤ f (z a / t) - 3 / 100 * Real.exp (-(20 * (z a / t - 1))) at h
    have h' := div_le_div_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) a)
    simp only [div_eq_mul_inv] at h' ⊢
    linarith only [h']
  have h := div_le_div_of_nonneg_right cover hV0.le
  rw [add_div] at h
  linarith only [h,low,norm,up]

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos542_erdos_542_variants_only_two_R3.H4 := by
  intro h1 h2 h3 n A hn hnA hA ha hsmall
  rcases le_or_gt n 42000000000 with h|h
  · exact h1 n A hn h hnA hA ha hsmall
  have hn0 : 0 < n := by omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn0
  let w := Real.log (n / (8 : ℝ))
  let z (a : ℕ) := Real.log (n / (2 * (a : ℝ)))
  let J := (Ioc (n/8) (n/2)).filter (fun m =>
    Nat.gcd m 420 = 1 ∧ ∀ a ∈ A, a ∣ m → a = m)
  let D := A.filter (fun a => Nat.gcd a 420 = 1 ∧ 20 < z a)
  let U := ∑ m ∈ J, (1 : ℝ) / m
  have hw : 20 < w ∧ w ≤ n / 800000000 := log_window (by exact_mod_cast h)
  have hew : Real.exp w = n / 8 := Real.exp_log (by positivity)
  have hapos (a : ℕ) (haA : a ∈ A) : 0 < (a : ℝ) := by
    have := ha a haA
    exact_mod_cast (show 0 < a by omega)
  have he (a : ℕ) (haA : a ∈ A) : Real.exp (z a) = n / (2 * (a : ℝ)) := by
    have := hapos a haA
    exact Real.exp_log (by positivity)
  have hz (a : ℕ) (had : a ∈ D) : 20 < z a ∧ z a < w := by
    obtain ⟨haA,_,hza⟩ := mem_filter.mp had
    refine ⟨hza, Real.exp_lt_exp.mp ?_⟩
    rw [hew,he a haA]
    have h29 : (29 : ℝ) ≤ a := by exact_mod_cast ha a haA
    exact div_lt_div_of_pos_left hnR (by norm_num) (by linarith)
  have hd (a : ℕ) (had : a ∈ D) : Nat.gcd a 420 = 1 ∧ 8*a ≤ n := by
    obtain ⟨haA,hc,hza⟩ := mem_filter.mp had
    have h4 : (4 : ℝ) < Real.exp 20 := by linarith only [exp_twenty.1]
    have hr := h4.trans (Real.exp_lt_exp.mpr hza)
    rw [he a haA, lt_div_iff₀ (mul_pos (by norm_num) (hapos a haA))] at hr
    exact ⟨hc, by exact_mod_cast (show (8 : ℝ)*a ≤ n by linarith only [hr])⟩
  obtain ⟨ε,hlo,hhi,hpack⟩ := packing n A J D hn0 hA
    (fun _ hm => mem_filter.mp hm) (filter_subset _ _) hd h3
  obtain ⟨hprime,hbound⟩ := tail n A J D z w ha hw.1 hew he
    (fun _ hm hc hf => mem_filter.mpr ⟨hm,hc,hf⟩)
    (fun _ hm hc hf => mem_filter.mpr ⟨hm,hc,hf⟩) hz h2
  have he0 : 0 < ε := by linarith
  have hu : 0 ≤ U := sum_nonneg fun _ _ => by positivity
  -- At t = 20 the saved term pays a constant amount per active root.
  have reserve : (∑ _a ∈ D, (2000 : ℝ) / n) ≤ ε / 2 *
      ∑ a ∈ D, 3 / 100 * Real.exp (-(20 * (z a / 20 - 1))) / a := by
    have hcoef : 2000 ≤ ε * (3 / 100) * Real.exp 20 := by
      have hmul := mul_le_mul hlo.le exp_twenty.1 (by norm_num) he0.le
      linarith only [hmul]
    rw [mul_sum]
    apply sum_le_sum
    intro a had
    have haA := (mem_filter.mp had).1
    have ha0 := hapos a haA
    rw [show -(20 * (z a / 20 - 1)) = 20 - z a by ring, Real.exp_sub, he a haA]
    apply le_trans (div_le_div_of_nonneg_right hcoef hnR.le)
    apply le_of_eq
    field_simp
  have budget : 1471 / (n : ℝ) ≤ 44 / 1000000 * U := by
    apply (div_le_iff₀ hnR).mpr
    linarith only [hprime,mul_le_mul_of_nonneg_right hw.2 hu]
  have margin : 20 * ε / (313/1000) + 44 / 1000000 ≤ 22405 / 1000000 := by
    linarith only [hhi]
  have cost := mul_le_mul_of_nonneg_right margin hu
  have saved := mul_le_mul_of_nonneg_left hbound he0.le
  unfold U at cost budget
  linarith only [hpack,reserve,budget,cost,saved]

end OMA.R_Erdos542_erdos_542_variants_only_two_R3_H4_R2
