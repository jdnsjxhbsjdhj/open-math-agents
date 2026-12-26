import OMAReductions.R_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1
import Mathlib

/-!
Elementary proof of the fourth-root emptiness hypothesis H1 for smoothly-covered
non-squarefree intervals, following Filaseta's second-difference method.

Any interval (v, v + H] of non-squarefree integers with v < N, H^3 < 256 * N, and
2^72 * N <= H^4 yields at least H / 5 distinct witness primes p in (H / 4, 16 * sqrt(v / H)]
whose cofactors q = u / p^2 are pairwise distinct. On each dyadic block [P, 2*P),
covering by subintervals of length L = (1/2) * (P^4 / v)^(1/3) forces every triple of
witness primes in a subinterval to have vanishing integer second divided difference of q(p),
yielding a subinterval count bound whose dyadic sum is strictly below H / 5.
-/
-- Credit: @bigdegenenergy

namespace OMA.P_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H1

open Filter Finset Classical
open scoped Topology BigOperators

/-- Number of multiples of `d` in `(v, v + H]` is at most `H / d + 1`. -/
private lemma multiples_card_le (v H d : ℕ) (hd : 0 < d) :
    ((Ioc v (v + H)).filter (fun u => d ∣ u)).card ≤ H / d + 1 := by
  let f : ℕ → ℕ := fun u => (u - (v + 1)) / d
  have hmaps : ∀ u ∈ (Ioc v (v + H)).filter (fun u => d ∣ u), f u ∈ range (H / d + 1) := by
    intro u hu
    rw [mem_filter, mem_Ioc] at hu
    rw [mem_range]
    have hle : u - (v + 1) ≤ H := by omega
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hle)
  have hinj : Set.InjOn f ((Ioc v (v + H)).filter (fun u => d ∣ u)) := by
    intro u₁ hu₁ u₂ hu₂ heq
    rw [mem_coe, mem_filter, mem_Ioc] at hu₁ hu₂
    obtain ⟨a, rfl⟩ := hu₁.2
    obtain ⟨b, rfl⟩ := hu₂.2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hab : a + 1 ≤ b := by
        by_contra h
        have hba : b ≤ a := by omega
        have : d * b ≤ d * a := Nat.mul_le_mul_left d hba
        omega
      have hstep : d * a - (v + 1) + d ≤ d * b - (v + 1) := by
        have hmul : d * a + d ≤ d * b := by
          calc
            d * a + d = d * (a + 1) := by ring
            _ ≤ d * b := Nat.mul_le_mul_left d hab
        omega
      have hdiv : (d * a - (v + 1)) / d + 1 ≤ (d * b - (v + 1)) / d := by
        calc
          (d * a - (v + 1)) / d + 1 = (d * a - (v + 1) + d) / d := by
            rw [Nat.add_div_right _ hd]
          _ ≤ (d * b - (v + 1)) / d := Nat.div_le_div_right hstep
      dsimp only [f] at heq
      omega
    · have hba : b + 1 ≤ a := by
        by_contra h
        have hab : a ≤ b := by omega
        have : d * a ≤ d * b := Nat.mul_le_mul_left d hab
        omega
      have hstep : d * b - (v + 1) + d ≤ d * a - (v + 1) := by
        have hmul : d * b + d ≤ d * a := by
          calc
            d * b + d = d * (b + 1) := by ring
            _ ≤ d * a := Nat.mul_le_mul_left d hba
        omega
      have hdiv : (d * b - (v + 1)) / d + 1 ≤ (d * a - (v + 1)) / d := by
        calc
          (d * b - (v + 1)) / d + 1 = (d * b - (v + 1) + d) / d := by
            rw [Nat.add_div_right _ hd]
          _ ≤ (d * a - (v + 1)) / d := Nat.div_le_div_right hstep
      dsimp only [f] at heq
      omega
  calc
    ((Ioc v (v + H)).filter (fun u => d ∣ u)).card
        ≤ (range (H / d + 1)).card := Finset.card_le_card_of_injOn f hmaps hinj
    _ = H / d + 1 := Finset.card_range _

/-- Telescoping upper bound for sums of reciprocals of odd squares starting at 9. -/
private lemma sum_inv_sq_odd_le (n : ℕ) :
    ∑ i ∈ range n, (1 : ℝ) / ((2 * (i + 4) + 1 : ℕ) : ℝ) ^ 2 ≤
      1 / 14 - 1 / (2 * ((2 * (n + 3) + 1 : ℕ) : ℝ)) := by
  induction n with
  | zero =>
    norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hpos1 : (0 : ℝ) < (2 * (k + 3) + 1 : ℕ) := by positivity
    have hpos2 : (0 : ℝ) < (2 * (k + 4) + 1 : ℕ) := by positivity
    have hstep :
        (1 : ℝ) / ((2 * (k + 4) + 1 : ℕ) : ℝ) ^ 2 ≤
          1 / (2 * ((2 * (k + 3) + 1 : ℕ) : ℝ)) -
            1 / (2 * ((2 * (k + 4) + 1 : ℕ) : ℝ)) := by
      have hdiff :
          1 / (2 * ((2 * (k + 3) + 1 : ℕ) : ℝ)) -
            1 / (2 * ((2 * (k + 4) + 1 : ℕ) : ℝ)) =
            1 / (((2 * (k + 3) + 1 : ℕ) : ℝ) * ((2 * (k + 4) + 1 : ℕ) : ℝ)) := by
        push_cast
        field_simp
        ring
      rw [hdiff]
      apply one_div_le_one_div_of_le (mul_pos hpos1 hpos2)
      rw [sq]
      apply mul_le_mul_of_nonneg_right _ hpos2.le
      exact_mod_cast (show 2 * (k + 3) + 1 ≤ 2 * (k + 4) + 1 by omega)
    linarith only [ih, hstep]

/-- Elementary upper bound `sum_{p <= B} 1 / p^2 <= 1 / 2`. -/
private lemma sum_inv_sq_primes_le (B : ℕ) :
    ∑ p ∈ (range (B + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / 2 := by
  let S1 : Finset ℕ := {2, 3, 5, 7}
  let S2 : Finset ℕ := (range B).image (fun i => 2 * (i + 4) + 1)
  have hsub : (range (B + 1)).filter Nat.Prime ⊆ S1 ∪ S2 := by
    intro p hp
    rw [mem_filter, mem_range] at hp
    rw [mem_union]
    by_cases h2 : p = 2
    · left; simp [S1, h2]
    by_cases h3 : p = 3
    · left; simp [S1, h3]
    by_cases h5 : p = 5
    · left; simp [S1, h5]
    by_cases h7 : p = 7
    · left; simp [S1, h7]
    right
    rw [mem_image]
    have hp2 : 2 ≤ p := hp.2.two_le
    have hodd : p % 2 = 1 := by
      rcases hp.2.eq_two_or_odd with rfl | h
      · exact absurd rfl h2
      · exact h
    have hge9 : 9 ≤ p := by
      by_contra hlt
      have : p = 4 ∨ p = 6 ∨ p = 8 := by omega
      rcases this with rfl | rfl | rfl <;> omega
    refine ⟨(p - 9) / 2, mem_range.mpr (by omega), ?_⟩
    omega
  have h1 :
      ∑ p ∈ (range (B + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 ≤
        ∑ p ∈ S1 ∪ S2, (1 : ℝ) / (p : ℝ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have h2 :
      ∑ p ∈ S1 ∪ S2, (1 : ℝ) / (p : ℝ) ^ 2 ≤
        ∑ p ∈ S1, (1 : ℝ) / (p : ℝ) ^ 2 + ∑ p ∈ S2, (1 : ℝ) / (p : ℝ) ^ 2 := by
    have hui := Finset.sum_union_inter (s₁ := S1) (s₂ := S2) (f := fun p : ℕ => (1 : ℝ) / (p : ℝ) ^ 2)
    have hnn : 0 ≤ ∑ p ∈ S1 ∩ S2, (1 : ℝ) / (p : ℝ) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    linarith only [hui, hnn]
  have hS1 : ∑ p ∈ S1, (1 : ℝ) / (p : ℝ) ^ 2 = 1 / 4 + 1 / 9 + 1 / 25 + 1 / 49 := by
    simp only [S1]
    norm_num
  have hS2 : ∑ p ∈ S2, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / 14 := by
    have himg :
        ∑ p ∈ S2, (1 : ℝ) / (p : ℝ) ^ 2 =
          ∑ i ∈ range B, (1 : ℝ) / ((2 * (i + 4) + 1 : ℕ) : ℝ) ^ 2 := by
      apply Finset.sum_image
      intro a _ b _ hab
      dsimp only at hab
      omega
    rw [himg]
    have hodd := sum_inv_sq_odd_le B
    have hpos : (0 : ℝ) ≤ 1 / (2 * ((2 * (B + 3) + 1 : ℕ) : ℝ)) := by positivity
    linarith only [hodd, hpos]
  linarith only [h1, h2, hS1, hS2]

/-- Crude prime counting bound `pi(B) <= B / 2 + 2` via odd integers. -/
private lemma card_primes_le (B : ℕ) :
    ((range (B + 1)).filter Nat.Prime).card ≤ B / 2 + 2 := by
  let S : Finset ℕ := insert 2 ((range (B / 2 + 1)).image (fun i => 2 * i + 1))
  have hsub : (range (B + 1)).filter Nat.Prime ⊆ S := by
    intro p hp
    rw [mem_filter, mem_range] at hp
    rw [mem_insert]
    rcases hp.2.eq_two_or_odd with rfl | hodd
    · left; rfl
    · right
      rw [mem_image]
      refine ⟨p / 2, mem_range.mpr (by omega), by omega⟩
  calc
    ((range (B + 1)).filter Nat.Prime).card ≤ S.card := Finset.card_le_card hsub
    _ ≤ ((range (B / 2 + 1)).image (fun i => 2 * i + 1)).card + 1 := Finset.card_insert_le _ _
    _ ≤ (range (B / 2 + 1)).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
    _ = B / 2 + 2 := by rw [Finset.card_range]

/-- At most `(3/4) * H` elements of `(v, v + H]` are divisible by `p^2` for a prime `p <= H / 4`. -/
private lemma card_small_primes_covered (v H : ℕ) (hH : 16 ≤ H) :
    (((Ioc v (v + H)).filter
      (fun u => ∃ p : ℕ, p.Prime ∧ p ≤ H / 4 ∧ p ^ 2 ∣ u)).card : ℝ) ≤
        (3 / 4 : ℝ) * (H : ℝ) := by
  let Pset := (range (H / 4 + 1)).filter Nat.Prime
  let small := (Ioc v (v + H)).filter (fun u => ∃ p : ℕ, p.Prime ∧ p ≤ H / 4 ∧ p ^ 2 ∣ u)
  have hsub : small ⊆ Pset.biUnion (fun p => (Ioc v (v + H)).filter (fun u => p ^ 2 ∣ u)) := by
    intro u hu
    rw [mem_filter] at hu
    obtain ⟨huI, p, hp, hple, hdvd⟩ := hu
    rw [mem_biUnion]
    exact ⟨p, mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩, mem_filter.mpr ⟨huI, hdvd⟩⟩
  have hcard : small.card ≤ ∑ p ∈ Pset, (H / p ^ 2 + 1) := by
    calc
      small.card ≤ (Pset.biUnion (fun p => (Ioc v (v + H)).filter (fun u => p ^ 2 ∣ u))).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ p ∈ Pset, ((Ioc v (v + H)).filter (fun u => p ^ 2 ∣ u)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ p ∈ Pset, (H / p ^ 2 + 1) := by
        apply Finset.sum_le_sum
        intro p hp
        have hp_pos : 0 < p ^ 2 := pow_pos (mem_filter.mp hp).2.pos 2
        exact multiples_card_le v H (p ^ 2) hp_pos
  have hreal : (small.card : ℝ) ≤ ∑ p ∈ Pset, ((H : ℝ) / (p : ℝ) ^ 2 + 1) := by
    have hc : (small.card : ℝ) ≤ ∑ p ∈ Pset, ((H / p ^ 2 + 1 : ℕ) : ℝ) := by
      exact_mod_cast hcard
    refine hc.trans (Finset.sum_le_sum fun p hp => ?_)
    push_cast
    have hdiv : ((H / p ^ 2 : ℕ) : ℝ) ≤ (H : ℝ) / (p : ℝ) ^ 2 := by
      have hp_pos : (0 : ℝ) < (p : ℝ) ^ 2 := by
        have := (mem_filter.mp hp).2.pos
        positivity
      rw [le_div_iff₀ hp_pos]
      exact_mod_cast Nat.div_mul_le_self H (p ^ 2)
    linarith only [hdiv]
  have hsum :
      ∑ p ∈ Pset, ((H : ℝ) / (p : ℝ) ^ 2 + 1) =
        (H : ℝ) * (∑ p ∈ Pset, (1 : ℝ) / (p : ℝ) ^ 2) + (Pset.card : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hinv := sum_inv_sq_primes_le (H / 4)
  have hcnt : (Pset.card : ℝ) ≤ (H : ℝ) / 8 + 2 := by
    have hc := card_primes_le (H / 4)
    have hcr : (Pset.card : ℝ) ≤ ((H / 4 / 2 + 2 : ℕ) : ℝ) := by exact_mod_cast hc
    have h8 : ((H / 4 / 2 : ℕ) : ℝ) ≤ (H : ℝ) / 8 := by
      rw [Nat.div_div_eq_div_mul]
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
      exact_mod_cast Nat.div_mul_le_self H 8
    push_cast at hcr
    linarith only [hcr, h8]
  have hH16 : (16 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hH0 : (0 : ℝ) ≤ (H : ℝ) := by linarith only [hH16]
  have hmul : (H : ℝ) * (∑ p ∈ Pset, (1 : ℝ) / (p : ℝ) ^ 2) ≤ (H : ℝ) * (1 / 2) :=
    mul_le_mul_of_nonneg_left hinv hH0
  linarith only [hreal, hsum, hcnt, hH16, hmul]

/-- Exact polynomial identity for the second divided difference of `v / p^2`. -/
private lemma second_diff_identity {p₁ p₂ p₃ v : ℝ}
    (h1 : p₁ ≠ 0) (h2 : p₂ ≠ 0) (h3 : p₃ ≠ 0) :
    (p₂ - p₁) * (v / p₃ ^ 2 - v / p₂ ^ 2) - (p₃ - p₂) * (v / p₂ ^ 2 - v / p₁ ^ 2) =
      v * (p₂ - p₁) * (p₃ - p₂) * (p₃ - p₁) * (p₁ * p₂ + p₂ * p₃ + p₃ * p₁) /
        (p₁ ^ 2 * p₂ ^ 2 * p₃ ^ 2) := by
  field_simp
  ring

/-- Strictly increasing functions on `Fin r` grow by at least the index gap. -/
private lemma strictMono_fin_add_le {r : ℕ} {f : Fin r → ℕ} (hf : StrictMono f)
    {i j : Fin r} (hij : i ≤ j) : f i + (j.val - i.val) ≤ f j := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
  have h : ∀ (d : ℕ) (h1 : i.val + d < r), f i + d ≤ f ⟨i.val + d, h1⟩ := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro h1
      have hlt : f ⟨i.val + d, by omega⟩ < f ⟨i.val + d + 1, h1⟩ :=
        hf (show (⟨i.val + d, by omega⟩ : Fin r) < ⟨i.val + d + 1, h1⟩ by simp [Fin.lt_def])
      have heq : (⟨i.val + d + 1, h1⟩ : Fin r) = ⟨i.val + (d + 1), h1⟩ := by
        apply Fin.ext
        dsimp only
        omega
      rw [heq] at hlt
      have := ih (by omega)
      omega
  have h1 : i.val + d < r := by omega
  have h2 := h d h1
  have hfin : (⟨i.val + d, h1⟩ : Fin r) = j := Fin.ext hd.symm
  rw [hfin] at h2
  omega

/-- Elementary geometric sum bound for ratio `0 <= r < 1`. -/
private lemma geom_sum_le_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ j ∈ range n, r ^ j ≤ 1 / (1 - r) := by
  have hsum : (1 - r) * ∑ j ∈ range n, r ^ j = 1 - r ^ n := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hpos : 0 < 1 - r := sub_pos.mpr hr1
  have hrn : 0 ≤ r ^ n := pow_nonneg hr0 n
  rw [le_div_iff₀ hpos, mul_comm]
  linarith only [hsum, hrn]

/-- Elementary geometric sum bound for ratio `r > 1`. -/
private lemma geom_sum_gt_one {r : ℝ} (hr1 : 1 < r) {J : ℕ} (hJ : 1 ≤ J) :
    ∑ j ∈ range J, r ^ j ≤ r ^ (J - 1) * (1 / (1 - r⁻¹)) := by
  have hr0 : 0 < r := by linarith only [hr1]
  have hinv0 : 0 ≤ r⁻¹ := inv_nonneg.mpr hr0.le
  have hinv1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr1
  have hrew : ∑ j ∈ range J, r ^ j = r ^ (J - 1) * ∑ i ∈ range J, (r⁻¹) ^ i := by
    rw [Finset.mul_sum, ← Finset.sum_range_reflect (fun i => r ^ (J - 1) * (r⁻¹) ^ i) J]
    apply Finset.sum_congr rfl
    intro j hj
    have hlt : j < J := mem_range.mp hj
    have hexp : J - 1 - j + j = J - 1 := by omega
    rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero _ hr0.ne'), ← pow_add, add_comm, hexp]
  rw [hrew]
  exact mul_le_mul_of_nonneg_left (geom_sum_le_of_lt_one hinv0 hinv1 J) (pow_nonneg hr0.le _)

/-- Triple gap bound from vanishing integer second divided difference. -/
private lemma triple_gap_prod_le {v H : ℕ} (hH : 100 ≤ H)
    (hv : (H : ℝ) ^ 3 / 100 ≤ (v : ℝ))
    {P : ℝ} (hP : (H : ℝ) / 4 ≤ P)
    {p1 p2 p3 q1 q2 q3 : ℕ}
    (hp12 : p1 < p2) (hp23 : p2 < p3)
    (hp1_lo : P ≤ (p1 : ℝ)) (hp1_hi : (p1 : ℝ) ≤ 2 * P)
    (hp2_lo : P ≤ (p2 : ℝ)) (hp2_hi : (p2 : ℝ) ≤ 2 * P)
    (hp3_lo : P ≤ (p3 : ℝ)) (hp3_hi : (p3 : ℝ) ≤ 2 * P)
    (hspan : (p3 : ℝ) - (p1 : ℝ) ≤ (1 / 2 : ℝ) * (P ^ 4 / (v : ℝ)) ^ (1 / 3 : ℝ))
    (hu1_lo : (v : ℝ) < (p1 : ℝ) ^ 2 * (q1 : ℝ)) (hu1_hi : (p1 : ℝ) ^ 2 * (q1 : ℝ) ≤ (v : ℝ) + (H : ℝ))
    (hu2_lo : (v : ℝ) < (p2 : ℝ) ^ 2 * (q2 : ℝ)) (hu2_hi : (p2 : ℝ) ^ 2 * (q2 : ℝ) ≤ (v : ℝ) + (H : ℝ))
    (hu3_lo : (v : ℝ) < (p3 : ℝ) ^ 2 * (q3 : ℝ)) (hu3_hi : (p3 : ℝ) ^ 2 * (q3 : ℝ) ≤ (v : ℝ) + (H : ℝ)) :
    ((p2 : ℝ) - (p1 : ℝ)) * ((p3 : ℝ) - (p2 : ℝ)) ≤
      (64 / 3 : ℝ) * ((H : ℝ) / (v : ℝ)) * P ^ 2 := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by positivity
  have hH100 : (100 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hvpos : (0 : ℝ) < (v : ℝ) := by
    have : (0 : ℝ) < (H : ℝ) ^ 3 / 100 := by positivity
    linarith only [hv, this]
  have hPpos : (0 : ℝ) < P := by linarith only [hP, hHpos]
  have hP25 : (25 : ℝ) ≤ P := by linarith only [hP, hH100]
  let L : ℝ := (1 / 2 : ℝ) * (P ^ 4 / (v : ℝ)) ^ (1 / 3 : ℝ)
  have hL3 : L ^ 3 = (1 / 8 : ℝ) * (P ^ 4 / (v : ℝ)) := by
    dsimp only [L]
    rw [mul_pow]
    have hbase : 0 ≤ P ^ 4 / (v : ℝ) := by positivity
    have hcube : ((P ^ 4 / (v : ℝ)) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = P ^ 4 / (v : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hbase]
      norm_num
    rw [hcube]
    norm_num
  let Δ1 : ℝ := (p2 : ℝ) - (p1 : ℝ)
  let Δ2 : ℝ := (p3 : ℝ) - (p2 : ℝ)
  let Δ : ℝ := (p3 : ℝ) - (p1 : ℝ)
  have hΔ_eq : Δ = Δ1 + Δ2 := by dsimp only [Δ, Δ1, Δ2]; ring
  have hΔ1_pos : 0 < Δ1 := by
    have : (p1 : ℝ) < (p2 : ℝ) := by exact_mod_cast hp12
    dsimp only [Δ1]; linarith only [this]
  have hΔ2_pos : 0 < Δ2 := by
    have : (p2 : ℝ) < (p3 : ℝ) := by exact_mod_cast hp23
    dsimp only [Δ2]; linarith only [this]
  have hΔ_pos : 0 < Δ := by linarith only [hΔ_eq, hΔ1_pos, hΔ2_pos]
  have hΔ_le_L : Δ ≤ L := hspan
  let D : ℤ := ((p2 : ℤ) - (p1 : ℤ)) * ((q3 : ℤ) - (q2 : ℤ)) -
    ((p3 : ℤ) - (p2 : ℤ)) * ((q2 : ℤ) - (q1 : ℤ))
  let δ1 : ℝ := ((p1 : ℝ) ^ 2 * (q1 : ℝ) - (v : ℝ)) / (p1 : ℝ) ^ 2
  let δ2 : ℝ := ((p2 : ℝ) ^ 2 * (q2 : ℝ) - (v : ℝ)) / (p2 : ℝ) ^ 2
  let δ3 : ℝ := ((p3 : ℝ) ^ 2 * (q3 : ℝ) - (v : ℝ)) / (p3 : ℝ) ^ 2
  have hp1_pos : (0 : ℝ) < (p1 : ℝ) := by linarith only [hp1_lo, hPpos]
  have hp2_pos : (0 : ℝ) < (p2 : ℝ) := by linarith only [hp2_lo, hPpos]
  have hp3_pos : (0 : ℝ) < (p3 : ℝ) := by linarith only [hp3_lo, hPpos]
  have hq1_eq : (q1 : ℝ) = (v : ℝ) / (p1 : ℝ) ^ 2 + δ1 := by
    dsimp only [δ1]; field_simp; ring
  have hq2_eq : (q2 : ℝ) = (v : ℝ) / (p2 : ℝ) ^ 2 + δ2 := by
    dsimp only [δ2]; field_simp; ring
  have hq3_eq : (q3 : ℝ) = (v : ℝ) / (p3 : ℝ) ^ 2 + δ3 := by
    dsimp only [δ3]; field_simp; ring
  have hδ1_lo : 0 ≤ δ1 := div_nonneg (by linarith only [hu1_lo]) (by positivity)
  have hδ2_lo : 0 ≤ δ2 := div_nonneg (by linarith only [hu2_lo]) (by positivity)
  have hδ3_lo : 0 ≤ δ3 := div_nonneg (by linarith only [hu3_lo]) (by positivity)
  have hδ1_hi : δ1 ≤ (H : ℝ) / P ^ 2 :=
    (div_le_div_of_nonneg_right (by linarith only [hu1_hi]) (by positivity)).trans
      (div_le_div_of_nonneg_left hHpos.le (by positivity) (pow_le_pow_left₀ hPpos.le hp1_lo 2))
  have hδ2_hi : δ2 ≤ (H : ℝ) / P ^ 2 :=
    (div_le_div_of_nonneg_right (by linarith only [hu2_hi]) (by positivity)).trans
      (div_le_div_of_nonneg_left hHpos.le (by positivity) (pow_le_pow_left₀ hPpos.le hp2_lo 2))
  have hδ3_hi : δ3 ≤ (H : ℝ) / P ^ 2 :=
    (div_le_div_of_nonneg_right (by linarith only [hu3_hi]) (by positivity)).trans
      (div_le_div_of_nonneg_left hHpos.le (by positivity) (pow_le_pow_left₀ hPpos.le hp3_lo 2))
  let M : ℝ := (v : ℝ) * Δ1 * Δ2 * Δ *
    ((p1 : ℝ) * (p2 : ℝ) + (p2 : ℝ) * (p3 : ℝ) + (p3 : ℝ) * (p1 : ℝ)) /
      ((p1 : ℝ) ^ 2 * (p2 : ℝ) ^ 2 * (p3 : ℝ) ^ 2)
  let E : ℝ := Δ1 * δ3 + Δ2 * δ1 - Δ * δ2
  have hD_eq : (D : ℝ) = M + E := by
    have hD_cast : (D : ℝ) = Δ1 * ((q3 : ℝ) - (q2 : ℝ)) - Δ2 * ((q2 : ℝ) - (q1 : ℝ)) := by
      dsimp only [D, Δ1, Δ2]
      push_cast
      ring
    rw [hD_cast, hq1_eq, hq2_eq, hq3_eq]
    have hid := second_diff_identity hp1_pos.ne' hp2_pos.ne' hp3_pos.ne' (v := (v : ℝ))
    have hstep :
        Δ1 * ((v : ℝ) / (p3 : ℝ) ^ 2 + δ3 - ((v : ℝ) / (p2 : ℝ) ^ 2 + δ2)) -
          Δ2 * ((v : ℝ) / (p2 : ℝ) ^ 2 + δ2 - ((v : ℝ) / (p1 : ℝ) ^ 2 + δ1)) =
        ((p2 : ℝ) - (p1 : ℝ)) * ((v : ℝ) / (p3 : ℝ) ^ 2 - (v : ℝ) / (p2 : ℝ) ^ 2) -
          ((p3 : ℝ) - (p2 : ℝ)) * ((v : ℝ) / (p2 : ℝ) ^ 2 - (v : ℝ) / (p1 : ℝ) ^ 2) + E := by
      dsimp only [Δ1, Δ2, Δ, E]
      ring
    rw [hstep, hid]
  have hnum_lo : 3 * P ^ 2 ≤ (p1 : ℝ) * (p2 : ℝ) + (p2 : ℝ) * (p3 : ℝ) + (p3 : ℝ) * (p1 : ℝ) := by
    nlinarith only [hp1_lo, hp2_lo, hp3_lo, hPpos]
  have hnum_hi : (p1 : ℝ) * (p2 : ℝ) + (p2 : ℝ) * (p3 : ℝ) + (p3 : ℝ) * (p1 : ℝ) ≤ 12 * P ^ 2 := by
    nlinarith only [hp1_hi, hp2_hi, hp3_hi, hp1_pos, hp2_pos, hp3_pos]
  have hden_lo : P ^ 6 ≤ (p1 : ℝ) ^ 2 * (p2 : ℝ) ^ 2 * (p3 : ℝ) ^ 2 := by
    have ha : P ^ 2 ≤ (p1 : ℝ) ^ 2 := pow_le_pow_left₀ hPpos.le hp1_lo 2
    have hb : P ^ 2 ≤ (p2 : ℝ) ^ 2 := pow_le_pow_left₀ hPpos.le hp2_lo 2
    have hc : P ^ 2 ≤ (p3 : ℝ) ^ 2 := pow_le_pow_left₀ hPpos.le hp3_lo 2
    calc
      P ^ 6 = P ^ 2 * P ^ 2 * P ^ 2 := by ring
      _ ≤ (p1 : ℝ) ^ 2 * (p2 : ℝ) ^ 2 * (p3 : ℝ) ^ 2 :=
        mul_le_mul (mul_le_mul ha hb (by positivity) (by positivity)) hc (by positivity) (by positivity)
  have hden_hi : (p1 : ℝ) ^ 2 * (p2 : ℝ) ^ 2 * (p3 : ℝ) ^ 2 ≤ 64 * P ^ 6 := by
    have ha : (p1 : ℝ) ^ 2 ≤ (2 * P) ^ 2 := pow_le_pow_left₀ hp1_pos.le hp1_hi 2
    have hb : (p2 : ℝ) ^ 2 ≤ (2 * P) ^ 2 := pow_le_pow_left₀ hp2_pos.le hp2_hi 2
    have hc : (p3 : ℝ) ^ 2 ≤ (2 * P) ^ 2 := pow_le_pow_left₀ hp3_pos.le hp3_hi 2
    calc
      (p1 : ℝ) ^ 2 * (p2 : ℝ) ^ 2 * (p3 : ℝ) ^ 2
          ≤ (2 * P) ^ 2 * (2 * P) ^ 2 * (2 * P) ^ 2 :=
            mul_le_mul (mul_le_mul ha hb (by positivity) (by positivity)) hc (by positivity) (by positivity)
      _ = 64 * P ^ 6 := by ring
  have hM_lo : (3 * (v : ℝ) / (64 * P ^ 4)) * (Δ1 * Δ2 * Δ) ≤ M := by
    dsimp only [M]
    have hcoeff : 0 ≤ (v : ℝ) * Δ1 * Δ2 * Δ := by positivity
    calc
      (3 * (v : ℝ) / (64 * P ^ 4)) * (Δ1 * Δ2 * Δ)
          = ((v : ℝ) * Δ1 * Δ2 * Δ * (3 * P ^ 2)) / (64 * P ^ 6) := by field_simp
      _ ≤ ((v : ℝ) * Δ1 * Δ2 * Δ * ((p1 : ℝ) * (p2 : ℝ) + (p2 : ℝ) * (p3 : ℝ) + (p3 : ℝ) * (p1 : ℝ))) /
            (64 * P ^ 6) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum_lo hcoeff) (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hden_hi
  have hM_hi : M ≤ 3 / 8 := by
    have h12 : M ≤ (12 * (v : ℝ) / P ^ 4) * (Δ1 * Δ2 * Δ) := by
      dsimp only [M]
      have hcoeff : 0 ≤ (v : ℝ) * Δ1 * Δ2 * Δ := by positivity
      calc
        M ≤ ((v : ℝ) * Δ1 * Δ2 * Δ * (12 * P ^ 2)) / ((p1 : ℝ) ^ 2 * (p2 : ℝ) ^ 2 * (p3 : ℝ) ^ 2) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum_hi hcoeff) (by positivity)
        _ ≤ ((v : ℝ) * Δ1 * Δ2 * Δ * (12 * P ^ 2)) / P ^ 6 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_lo
        _ = (12 * (v : ℝ) / P ^ 4) * (Δ1 * Δ2 * Δ) := by field_simp
    have ham : Δ1 * Δ2 * Δ ≤ L ^ 3 / 4 := by
      have hsq : 4 * (Δ1 * Δ2) ≤ Δ ^ 2 := by
        rw [hΔ_eq]
        nlinarith only [sq_nonneg (Δ1 - Δ2)]
      have hcube : Δ ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ hΔ_pos.le hΔ_le_L 3
      have hmul : 4 * (Δ1 * Δ2 * Δ) ≤ Δ ^ 3 := by
        have := mul_le_mul_of_nonneg_right hsq hΔ_pos.le
        linarith only [this, show Δ ^ 2 * Δ = Δ ^ 3 by ring]
      linarith only [hmul, hcube]
    calc
      M ≤ (12 * (v : ℝ) / P ^ 4) * (Δ1 * Δ2 * Δ) := h12
      _ ≤ (12 * (v : ℝ) / P ^ 4) * (L ^ 3 / 4) :=
          mul_le_mul_of_nonneg_left ham (by positivity)
      _ = 3 / 8 := by
          rw [hL3]
          field_simp
          ring
  have hM_nonneg : 0 ≤ M := by
    have : (0 : ℝ) ≤ (3 * (v : ℝ) / (64 * P ^ 4)) * (Δ1 * Δ2 * Δ) := by positivity
    linarith only [hM_lo, this]
  have hE_abs : |E| ≤ Δ * ((H : ℝ) / P ^ 2) := by
    rw [abs_le]
    dsimp only [E]
    constructor
    · have h1e : 0 ≤ Δ1 * δ3 := mul_nonneg hΔ1_pos.le hδ3_lo
      have h2e : 0 ≤ Δ2 * δ1 := mul_nonneg hΔ2_pos.le hδ1_lo
      have h3e : Δ * δ2 ≤ Δ * ((H : ℝ) / P ^ 2) := mul_le_mul_of_nonneg_left hδ2_hi hΔ_pos.le
      linarith only [h1e, h2e, h3e]
    · have h1e : Δ1 * δ3 ≤ Δ1 * ((H : ℝ) / P ^ 2) := mul_le_mul_of_nonneg_left hδ3_hi hΔ1_pos.le
      have h2e : Δ2 * δ1 ≤ Δ2 * ((H : ℝ) / P ^ 2) := mul_le_mul_of_nonneg_left hδ1_hi hΔ2_pos.le
      have h3e : 0 ≤ Δ * δ2 := mul_nonneg hΔ_pos.le hδ2_lo
      rw [hΔ_eq]
      linarith only [h1e, h2e, h3e]
  have hLH_lt : L * ((H : ℝ) / P ^ 2) < 1 / 2 := by
    have hcube : (L * ((H : ℝ) / P ^ 2)) ^ 3 < (1 / 2 : ℝ) ^ 3 := by
      have hcalc : (L * ((H : ℝ) / P ^ 2)) ^ 3 = (H : ℝ) ^ 3 / (8 * (v : ℝ) * P ^ 2) := by
        rw [mul_pow, hL3]
        field_simp
      rw [hcalc, div_lt_iff₀ (by positivity)]
      have hPsq : (625 : ℝ) ≤ P ^ 2 := by nlinarith only [hP25]
      have hv100 : (H : ℝ) ^ 3 ≤ 100 * (v : ℝ) := by linarith only [hv]
      have hmul : 100 * (v : ℝ) < (v : ℝ) * P ^ 2 := by nlinarith only [hvpos, hPsq]
      linarith only [hv100, hmul, show (1 / 2 : ℝ) ^ 3 * (8 * (v : ℝ) * P ^ 2) = (v : ℝ) * P ^ 2 by ring]
    by_contra hge
    have hge' : (1 / 2 : ℝ) ≤ L * ((H : ℝ) / P ^ 2) := not_lt.mp hge
    have : (1 / 2 : ℝ) ^ 3 ≤ (L * ((H : ℝ) / P ^ 2)) ^ 3 := pow_le_pow_left₀ (by positivity) hge' 3
    linarith only [hcube, this]
  have hD_lt_one : |(D : ℝ)| < 1 := by
    have hΔL : Δ * ((H : ℝ) / P ^ 2) ≤ L * ((H : ℝ) / P ^ 2) :=
      mul_le_mul_of_nonneg_right hΔ_le_L (by positivity)
    have habs : |(D : ℝ)| ≤ M + |E| := by
      calc
        |(D : ℝ)| = |M + E| := by rw [hD_eq]
        _ ≤ |M| + |E| := abs_add_le M E
        _ = M + |E| := by rw [abs_of_nonneg hM_nonneg]
    linarith only [habs, hM_hi, hE_abs, hΔL, hLH_lt]
  have hD_zero : D = 0 := by
    have habs_int : |D| < 1 := by
      have : ((|D| : ℤ) : ℝ) < 1 := by simpa [Int.cast_abs] using hD_lt_one
      exact_mod_cast this
    rw [abs_lt] at habs_int
    omega
  have hM_le_E : M ≤ Δ * ((H : ℝ) / P ^ 2) := by
    have hME : M + E = 0 := by
      rw [← hD_eq, hD_zero]
      simp
    have hE_ge : -E ≤ |E| := neg_le_abs E
    linarith only [hME, hE_ge, hE_abs]
  have hstep : (3 * (v : ℝ) / (64 * P ^ 4)) * (Δ1 * Δ2 * Δ) ≤ Δ * ((H : ℝ) / P ^ 2) :=
    hM_lo.trans hM_le_E
  have hcancel : (3 * (v : ℝ) / (64 * P ^ 4)) * (Δ1 * Δ2) ≤ (H : ℝ) / P ^ 2 := by
    have : ((3 * (v : ℝ) / (64 * P ^ 4)) * (Δ1 * Δ2)) * Δ ≤ ((H : ℝ) / P ^ 2) * Δ := by
      linarith only [hstep]
    exact le_of_mul_le_mul_right this hΔ_pos
  have hmul := mul_le_mul_of_nonneg_left hcancel
    (show (0 : ℝ) ≤ 64 * P ^ 4 / (3 * (v : ℝ)) by positivity)
  have hleft : (64 * P ^ 4 / (3 * (v : ℝ))) * ((3 * (v : ℝ) / (64 * P ^ 4)) * (Δ1 * Δ2)) = Δ1 * Δ2 := by
    field_simp
  have hright : (64 * P ^ 4 / (3 * (v : ℝ))) * ((H : ℝ) / P ^ 2) =
      (64 / 3 : ℝ) * ((H : ℝ) / (v : ℝ)) * P ^ 2 := by
    field_simp
  linarith only [hmul, hleft, hright]

/-- Filaseta second-difference bound on the number of witness primes in a short subinterval. -/
private lemma subinterval_card_bound {v H : ℕ} (hH : 100 ≤ H)
    (hv : (H : ℝ) ^ 3 / 100 ≤ (v : ℝ))
    {P a : ℝ} (hP : (H : ℝ) / 4 ≤ P)
    {B : Finset ℕ} {q : ℕ → ℕ}
    (hB : ∀ p ∈ B,
      P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P ∧
      a ≤ (p : ℝ) ∧ (p : ℝ) ≤ a + (1 / 2 : ℝ) * (P ^ 4 / (v : ℝ)) ^ (1 / 3 : ℝ) ∧
      (v : ℝ) < (p : ℝ) ^ 2 * (q p : ℝ) ∧ (p : ℝ) ^ 2 * (q p : ℝ) ≤ (v : ℝ) + (H : ℝ)) :
    (B.card : ℝ) ≤ 2 + 10 * Real.sqrt ((H : ℝ) / (v : ℝ)) * P := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by positivity
  have hvpos : (0 : ℝ) < (v : ℝ) := by
    have : (0 : ℝ) < (H : ℝ) ^ 3 / 100 := by positivity
    linarith only [hv, this]
  have hPpos : (0 : ℝ) < P := by linarith only [hP, hHpos]
  by_cases hsmall : B.card ≤ 2
  · have h2 : (B.card : ℝ) ≤ 2 := by exact_mod_cast hsmall
    have hnonneg : (0 : ℝ) ≤ 10 * Real.sqrt ((H : ℝ) / (v : ℝ)) * P := by positivity
    linarith only [h2, hnonneg]
  have h3 : 3 ≤ B.card := by omega
  let r := B.card
  let e : Fin r ↪o ℕ := B.orderEmbOfFin rfl
  let m' := (r - 1) / 2
  let i1 : Fin r := ⟨0, by omega⟩
  let i2 : Fin r := ⟨m', by omega⟩
  let i3 : Fin r := ⟨r - 1, by omega⟩
  let p1 : ℕ := e i1
  let p2 : ℕ := e i2
  let p3 : ℕ := e i3
  have h1 := hB p1 (B.orderEmbOfFin_mem rfl i1)
  have h2 := hB p2 (B.orderEmbOfFin_mem rfl i2)
  have h3b := hB p3 (B.orderEmbOfFin_mem rfl i3)
  have hd1_nat : p1 + m' ≤ p2 := by
    simpa [i1, i2] using strictMono_fin_add_le e.strictMono (show i1 ≤ i2 by simp [i1, i2, Fin.le_def])
  have hd2_nat : p2 + (r - 1 - m') ≤ p3 := by
    simpa [i2, i3] using strictMono_fin_add_le e.strictMono (show i2 ≤ i3 by simp [i2, i3, Fin.le_def]; omega)
  have hp12 : p1 < p2 := by omega
  have hp23 : p2 < p3 := by omega
  have hspan : (p3 : ℝ) - (p1 : ℝ) ≤ (1 / 2 : ℝ) * (P ^ 4 / (v : ℝ)) ^ (1 / 3 : ℝ) := by
    linarith only [h1.2.2.1, h3b.2.2.2.1]
  have hprod := triple_gap_prod_le hH hv hP hp12 hp23
    h1.1 h1.2.1 h2.1 h2.2.1 h3b.1 h3b.2.1 hspan
    h1.2.2.2.2.1 h1.2.2.2.2.2 h2.2.2.2.2.1 h2.2.2.2.2.2 h3b.2.2.2.2.1 h3b.2.2.2.2.2
  have hΔ1_ge : (m' : ℝ) ≤ (p2 : ℝ) - (p1 : ℝ) := by
    have : (p1 : ℝ) + (m' : ℝ) ≤ (p2 : ℝ) := by exact_mod_cast hd1_nat
    linarith only [this]
  have hΔ2_ge : (m' : ℝ) ≤ (p3 : ℝ) - (p2 : ℝ) := by
    have hstep : p2 + m' ≤ p3 := by omega
    have : (p2 : ℝ) + (m' : ℝ) ≤ (p3 : ℝ) := by exact_mod_cast hstep
    linarith only [this]
  have hr_le : (r : ℝ) - 2 ≤ 2 * (m' : ℝ) := by
    have hnat : r - 2 ≤ 2 * m' := by omega
    have hreal : ((r - 2 : ℕ) : ℝ) ≤ 2 * (m' : ℝ) := by exact_mod_cast hnat
    have hcast : ((r - 2 : ℕ) : ℝ) = (r : ℝ) - 2 := Nat.cast_sub (by omega)
    linarith only [hreal, hcast]
  have hr_nonneg : 0 ≤ (r : ℝ) - 2 := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 2 ≤ r by omega)
    linarith only [this]
  have hm_nonneg : (0 : ℝ) ≤ (m' : ℝ) := by positivity
  have hm_sq : (m' : ℝ) ^ 2 ≤ ((p2 : ℝ) - (p1 : ℝ)) * ((p3 : ℝ) - (p2 : ℝ)) := by
    nlinarith only [hΔ1_ge, hΔ2_ge, hm_nonneg]
  have hsqrt_sq : (10 * Real.sqrt ((H : ℝ) / (v : ℝ)) * P) ^ 2 = 100 * ((H : ℝ) / (v : ℝ)) * P ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hnonneg : (0 : ℝ) ≤ ((H : ℝ) / (v : ℝ)) * P ^ 2 := by positivity
  have hr_sq : ((r : ℝ) - 2) ^ 2 ≤ (10 * Real.sqrt ((H : ℝ) / (v : ℝ)) * P) ^ 2 := by
    rw [hsqrt_sq]
    have h4 : ((r : ℝ) - 2) ^ 2 ≤ 4 * (m' : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ hr_nonneg hr_le 2
      linarith only [this, show (2 * (m' : ℝ)) ^ 2 = 4 * (m' : ℝ) ^ 2 by ring]
    linarith only [h4, hm_sq, hprod, hnonneg]
  have hrhs_nonneg : 0 ≤ 10 * Real.sqrt ((H : ℝ) / (v : ℝ)) * P := by positivity
  have hroot : (r : ℝ) - 2 ≤ 10 * Real.sqrt ((H : ℝ) / (v : ℝ)) * P := by
    nlinarith only [hr_sq, hr_nonneg, hrhs_nonneg]
  linarith only [hroot]

/-- Dyadic block bound by covering `[P, 2*P)` with subintervals of length `L`. -/
private lemma dyadic_block_card_bound {v H : ℕ} (hH : 100 ≤ H)
    (hv : (H : ℝ) ^ 3 / 100 ≤ (v : ℝ))
    {P : ℝ} (hP : (H : ℝ) / 4 ≤ P)
    {B : Finset ℕ} {q : ℕ → ℕ}
    (hB : ∀ p ∈ B,
      P ≤ (p : ℝ) ∧ (p : ℝ) < 2 * P ∧
      (v : ℝ) < (p : ℝ) ^ 2 * (q p : ℝ) ∧ (p : ℝ) ^ 2 * (q p : ℝ) ≤ (v : ℝ) + (H : ℝ)) :
    (B.card : ℝ) ≤
      (1 + 2 * ((v : ℝ) / P) ^ (1 / 3 : ℝ)) * (2 + 10 * Real.sqrt ((H : ℝ) / (v : ℝ)) * P) := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by positivity
  have hvpos : (0 : ℝ) < (v : ℝ) := by
    have : (0 : ℝ) < (H : ℝ) ^ 3 / 100 := by positivity
    linarith only [hv, this]
  have hPpos : (0 : ℝ) < P := by linarith only [hP, hHpos]
  let L : ℝ := (1 / 2 : ℝ) * (P ^ 4 / (v : ℝ)) ^ (1 / 3 : ℝ)
  have hLpos : 0 < L := by positivity
  let K : ℕ := ⌊P / L⌋₊ + 1
  let sub : ℕ → Finset ℕ := fun s =>
    B.filter (fun p => P + (s : ℝ) * L ≤ (p : ℝ) ∧ (p : ℝ) ≤ P + ((s : ℝ) + 1) * L)
  have hcover : B ⊆ (range K).biUnion sub := by
    intro p hp
    have hpb := hB p hp
    let s : ℕ := ⌊((p : ℝ) - P) / L⌋₊
    have hs_lt : s < K := by
      dsimp only [s, K]
      have hlt : ((p : ℝ) - P) / L < P / L :=
        div_lt_div_of_pos_right (by linarith only [hpb.2.1]) hLpos
      have hle : ⌊((p : ℝ) - P) / L⌋₊ ≤ ⌊P / L⌋₊ := Nat.floor_mono hlt.le
      omega
    rw [mem_biUnion]
    refine ⟨s, mem_range.mpr hs_lt, mem_filter.mpr ⟨hp, ?_, ?_⟩⟩
    · have hfl : (s : ℝ) ≤ ((p : ℝ) - P) / L := Nat.floor_le (div_nonneg (by linarith only [hpb.1]) hLpos.le)
      have hmul : (s : ℝ) * L ≤ (p : ℝ) - P := (le_div_iff₀ hLpos).mp hfl
      linarith only [hmul]
    · have hfl : ((p : ℝ) - P) / L < (s : ℝ) + 1 := Nat.lt_floor_add_one _
      have hmul : (p : ℝ) - P < ((s : ℝ) + 1) * L := (div_lt_iff₀ hLpos).mp hfl
      linarith only [hmul]
  have hcard_le : (B.card : ℝ) ≤ ∑ s ∈ range K, ((sub s).card : ℝ) := by
    have hnat : B.card ≤ ∑ s ∈ range K, (sub s).card :=
      (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    exact_mod_cast hnat
  have hterm : ∀ s ∈ range K, ((sub s).card : ℝ) ≤ 2 + 10 * Real.sqrt ((H : ℝ) / (v : ℝ)) * P := by
    intro s _
    apply subinterval_card_bound hH hv hP (a := P + (s : ℝ) * L) (q := q)
    intro p hp
    rw [mem_filter] at hp
    have hpb := hB p hp.1
    refine ⟨hpb.1, hpb.2.1.le, hp.2.1, ?_, hpb.2.2.1, hpb.2.2.2⟩
    dsimp only [L] at hp ⊢
    linarith only [hp.2.2]
  have hsum_le : ∑ s ∈ range K, ((sub s).card : ℝ) ≤
      (K : ℝ) * (2 + 10 * Real.sqrt ((H : ℝ) / (v : ℝ)) * P) := by
    calc
      ∑ s ∈ range K, ((sub s).card : ℝ)
          ≤ ∑ _s ∈ range K, (2 + 10 * Real.sqrt ((H : ℝ) / (v : ℝ)) * P) := Finset.sum_le_sum hterm
      _ = (K : ℝ) * (2 + 10 * Real.sqrt ((H : ℝ) / (v : ℝ)) * P) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hK_le : (K : ℝ) ≤ 1 + 2 * ((v : ℝ) / P) ^ (1 / 3 : ℝ) := by
    have hfl : (⌊P / L⌋₊ : ℝ) ≤ P / L := Nat.floor_le (by positivity)
    have hPL : P / L = 2 * ((v : ℝ) / P) ^ (1 / 3 : ℝ) := by
      dsimp only [L]
      have h1 : (P ^ 4 / (v : ℝ)) ^ (1 / 3 : ℝ) * ((v : ℝ) / P) ^ (1 / 3 : ℝ) = P := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        have hsimp : (P ^ 4 / (v : ℝ)) * ((v : ℝ) / P) = P ^ 3 := by field_simp
        rw [hsimp, ← Real.rpow_natCast P 3, ← Real.rpow_mul hPpos.le]
        norm_num
      rw [div_eq_iff (by positivity)]
      linarith only [h1]
    dsimp only [K]
    push_cast
    linarith only [hfl, hPL]
  exact hcard_le.trans (hsum_le.trans (mul_le_mul_of_nonneg_right hK_le (by positivity)))

/-- Helper power inequalities for the dyadic geometric sums. -/
private lemma two_rpow_neg_third_le : (2 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 4 / 5 := by
  have hcube : ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ (3 : ℕ) ≤ (4 / 5 : ℝ) ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) hcube

private lemma two_rpow_neg_two_thirds_le : (2 : ℝ) ^ (-(2 / 3 : ℝ)) ≤ 2 / 3 := by
  have hcube : ((2 : ℝ) ^ (-(2 / 3 : ℝ))) ^ (3 : ℕ) ≤ (2 / 3 : ℝ) ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) hcube

private lemma sixteen_rpow_two_thirds_le : (16 : ℝ) ^ (2 / 3 : ℝ) ≤ 8 := by
  have hcube : ((16 : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) ≤ (8 : ℝ) ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 16)]
    norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) hcube

/-- Dyadic sum bound: a set `B` of witness primes in `(H/4, 16 * sqrt(v/H)]` has size `< H / 5`. -/
private lemma witness_primes_card_lt {v H : ℕ}
    (hH_gt : 2 ^ 64 < H)
    (hv_lo : (H : ℝ) ^ 3 / 100 ≤ (v : ℝ))
    (hv_hi : (v : ℝ) ≤ (H : ℝ) ^ 4 / (2 : ℝ) ^ 72)
    {B : Finset ℕ} {qB : ℕ → ℕ}
    (hB_prop : ∀ x ∈ B,
      (H : ℝ) / 4 < (x : ℝ) ∧ (x : ℝ) ≤ 16 * Real.sqrt ((v : ℝ) / (H : ℝ)) ∧
      (v : ℝ) < (x : ℝ) ^ 2 * (qB x : ℝ) ∧ (x : ℝ) ^ 2 * (qB x : ℝ) ≤ (v : ℝ) + (H : ℝ)) :
    (B.card : ℝ) < (1 / 5 : ℝ) * (H : ℝ) := by
  have hH100 : 100 ≤ H := by
    have : 100 ≤ 2 ^ 64 := by decide
    omega
  have hH64 : (2 : ℝ) ^ 64 ≤ (H : ℝ) := by exact_mod_cast hH_gt.le
  have hHpos : (0 : ℝ) < (H : ℝ) := by positivity
  have hvpos : (0 : ℝ) < (v : ℝ) := by
    have : (0 : ℝ) < (H : ℝ) ^ 3 / 100 := by positivity
    linarith only [hv_lo, this]
  let P0 : ℝ := (H : ℝ) / 4
  let Pmax : ℝ := 16 * Real.sqrt ((v : ℝ) / (H : ℝ))
  have hP0_pos : 0 < P0 := by positivity
  have hexJ : ∃ n : ℕ, Pmax < (2 : ℝ) ^ n * P0 := by
    obtain ⟨n, hn⟩ := exists_nat_gt (Pmax / P0)
    refine ⟨n, ?_⟩
    have hlt : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
    exact (div_lt_iff₀ hP0_pos).mp (hn.trans hlt)
  let J : ℕ := Nat.find hexJ
  have hJ_spec : Pmax < (2 : ℝ) ^ J * P0 := Nat.find_spec hexJ
  by_cases hJ0 : J = 0
  · rw [hJ0, pow_zero, one_mul] at hJ_spec
    have hB_empty : B = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have hxb := hB_prop x hx
      dsimp only [P0, Pmax] at hJ_spec
      linarith only [hxb.1, hxb.2.1, hJ_spec]
    rw [hB_empty, Finset.card_empty, Nat.cast_zero]
    positivity
  have hJ_pos : 1 ≤ J := by omega
  have hJ_min : (2 : ℝ) ^ (J - 1) * P0 ≤ Pmax := by
    have hlt : J - 1 < J := by omega
    exact le_of_not_gt (Nat.find_min hexJ hlt)
  let block : ℕ → Finset ℕ := fun j =>
    B.filter (fun x => (2 : ℝ) ^ j * P0 ≤ (x : ℝ) ∧ (x : ℝ) < (2 : ℝ) ^ (j + 1) * P0)
  have hB_cover : B ⊆ (range J).biUnion block := by
    intro x hx
    have hxb := hB_prop x hx
    have hex : ∃ j : ℕ, (x : ℝ) < (2 : ℝ) ^ (j + 1) * P0 :=
      ⟨J - 1, by
        have hJj : J - 1 + 1 = J := by omega
        rw [hJj]
        dsimp only [Pmax] at hJ_spec
        linarith only [hxb.2.1, hJ_spec]⟩
    let j := Nat.find hex
    have hj_hi : (x : ℝ) < (2 : ℝ) ^ (j + 1) * P0 := Nat.find_spec hex
    have hj_lt : j < J := by
      by_contra hge
      have hJj : J - 1 + 1 = J := by omega
      have hsat : (x : ℝ) < (2 : ℝ) ^ ((J - 1) + 1) * P0 := by
        rw [hJj]
        dsimp only [Pmax] at hJ_spec
        linarith only [hxb.2.1, hJ_spec]
      have hj_le : j ≤ J - 1 := Nat.find_min' hex hsat
      omega
    have hj_lo : (2 : ℝ) ^ j * P0 ≤ (x : ℝ) := by
      by_cases hj0 : j = 0
      · rw [hj0, pow_zero, one_mul]
        exact hxb.1.le
      · have hpred : j - 1 < j := by omega
        have hmin : (2 : ℝ) ^ (j - 1 + 1) * P0 ≤ (x : ℝ) := le_of_not_gt (Nat.find_min hex hpred)
        have hadd : j - 1 + 1 = j := by omega
        rwa [hadd] at hmin
    rw [mem_biUnion]
    exact ⟨j, mem_range.mpr hj_lt, mem_filter.mpr ⟨hx, hj_lo, hj_hi⟩⟩
  have hB_sum : (B.card : ℝ) ≤ ∑ j ∈ range J, ((block j).card : ℝ) := by
    have hnat : B.card ≤ ∑ j ∈ range J, (block j).card :=
      (Finset.card_le_card hB_cover).trans Finset.card_biUnion_le
    exact_mod_cast hnat
  have hblock_le : ∀ j ∈ range J,
      ((block j).card : ℝ) ≤
        2 + 10 * Real.sqrt ((H : ℝ) / (v : ℝ)) * ((2 : ℝ) ^ j * P0) +
          4 * ((v : ℝ) / P0) ^ (1 / 3 : ℝ) * ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ j +
          20 * ((v : ℝ) ^ (-(1 / 6 : ℝ)) * (H : ℝ) ^ (1 / 2 : ℝ) * P0 ^ (2 / 3 : ℝ)) *
            ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ j := by
    intro j _
    set Pj : ℝ := (2 : ℝ) ^ j * P0
    have hPj_ge : (H : ℝ) / 4 ≤ Pj := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      dsimp only [Pj, P0]
      nlinarith only [h1, hHpos]
    have hPj_pos : 0 < Pj := by linarith only [hPj_ge, hHpos]
    have hdy := dyadic_block_card_bound hH100 hv_lo hPj_ge (B := block j) (q := qB) (by
      intro x hx
      rw [mem_filter] at hx
      have hxb := hB_prop x hx.1
      refine ⟨hx.2.1, ?_, hxb.2.2.1, hxb.2.2.2⟩
      have h2eq : (2 : ℝ) ^ (j + 1) * P0 = 2 * Pj := by dsimp only [Pj]; rw [pow_succ]; ring
      linarith only [hx.2.2, h2eq])
    have hterm3 : ((v : ℝ) / Pj) ^ (1 / 3 : ℝ) =
        ((v : ℝ) / P0) ^ (1 / 3 : ℝ) * ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ j := by
      dsimp only [Pj]
      have hdiv : (v : ℝ) / ((2 : ℝ) ^ j * P0) = ((v : ℝ) / P0) * ((2 : ℝ) ^ j)⁻¹ := by
        field_simp
      rw [hdiv, Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
        ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    have hterm4 :
        ((v : ℝ) / Pj) ^ (1 / 3 : ℝ) * Real.sqrt ((H : ℝ) / (v : ℝ)) * Pj =
          ((v : ℝ) ^ (-(1 / 6 : ℝ)) * (H : ℝ) ^ (1 / 2 : ℝ) * P0 ^ (2 / 3 : ℝ)) *
            ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ j := by
      rw [Real.sqrt_eq_rpow, Real.div_rpow hvpos.le hPj_pos.le, Real.div_rpow hHpos.le hvpos.le]
      have hv_comb : (v : ℝ) ^ (1 / 3 : ℝ) / (v : ℝ) ^ (1 / 2 : ℝ) = (v : ℝ) ^ (-(1 / 6 : ℝ)) := by
        rw [← Real.rpow_sub hvpos]
        norm_num
      have hP_comb : Pj / Pj ^ (1 / 3 : ℝ) = Pj ^ (2 / 3 : ℝ) := by
        rw [div_eq_iff (by positivity), ← Real.rpow_add hPj_pos,
          show (2 / 3 : ℝ) + 1 / 3 = 1 by norm_num, Real.rpow_one]
      have hPj_split : Pj ^ (2 / 3 : ℝ) = P0 ^ (2 / 3 : ℝ) * ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ j := by
        dsimp only [Pj]
        rw [Real.mul_rpow (by positivity) hP0_pos.le, mul_comm]
        congr 1
        rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      calc
        (v : ℝ) ^ (1 / 3 : ℝ) / Pj ^ (1 / 3 : ℝ) * ((H : ℝ) ^ (1 / 2 : ℝ) / (v : ℝ) ^ (1 / 2 : ℝ)) * Pj
            = ((v : ℝ) ^ (1 / 3 : ℝ) / (v : ℝ) ^ (1 / 2 : ℝ)) * (H : ℝ) ^ (1 / 2 : ℝ) *
                (Pj / Pj ^ (1 / 3 : ℝ)) := by ring
        _ = (v : ℝ) ^ (-(1 / 6 : ℝ)) * (H : ℝ) ^ (1 / 2 : ℝ) * Pj ^ (2 / 3 : ℝ) := by
            rw [hv_comb, hP_comb]
        _ = ((v : ℝ) ^ (-(1 / 6 : ℝ)) * (H : ℝ) ^ (1 / 2 : ℝ) * P0 ^ (2 / 3 : ℝ)) *
              ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ j := by rw [hPj_split]; ring
    have hexpand :
        (1 + 2 * ((v : ℝ) / Pj) ^ (1 / 3 : ℝ)) * (2 + 10 * Real.sqrt ((H : ℝ) / (v : ℝ)) * Pj) =
          2 + 10 * Real.sqrt ((H : ℝ) / (v : ℝ)) * Pj +
            4 * ((v : ℝ) / Pj) ^ (1 / 3 : ℝ) +
            20 * (((v : ℝ) / Pj) ^ (1 / 3 : ℝ) * Real.sqrt ((H : ℝ) / (v : ℝ)) * Pj) := by ring
    rw [hexpand, hterm4, hterm3] at hdy
    linarith only [hdy]
  have hsum4 :
      ∑ j ∈ range J, ((block j).card : ℝ) ≤
        (∑ _j ∈ range J, (2 : ℝ)) +
        (∑ j ∈ range J, 10 * Real.sqrt ((H : ℝ) / (v : ℝ)) * ((2 : ℝ) ^ j * P0)) +
        (∑ j ∈ range J, 4 * ((v : ℝ) / P0) ^ (1 / 3 : ℝ) * ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ j) +
        (∑ j ∈ range J, 20 * ((v : ℝ) ^ (-(1 / 6 : ℝ)) * (H : ℝ) ^ (1 / 2 : ℝ) * P0 ^ (2 / 3 : ℝ)) *
          ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ j) := by
    calc
      ∑ j ∈ range J, ((block j).card : ℝ)
          ≤ ∑ j ∈ range J, (2 + 10 * Real.sqrt ((H : ℝ) / (v : ℝ)) * ((2 : ℝ) ^ j * P0) +
              4 * ((v : ℝ) / P0) ^ (1 / 3 : ℝ) * ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ j +
              20 * ((v : ℝ) ^ (-(1 / 6 : ℝ)) * (H : ℝ) ^ (1 / 2 : ℝ) * P0 ^ (2 / 3 : ℝ)) *
                ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ j) := Finset.sum_le_sum hblock_le
      _ = _ := by simp only [Finset.sum_add_distrib]
  have hv72 : (v : ℝ) * (2 : ℝ) ^ 72 ≤ (H : ℝ) ^ 4 :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ 72)).mp hv_hi
  -- Term 1
  have hT1 : ∑ _j ∈ range J, (2 : ℝ) ≤ (1 / 1000 : ℝ) * (H : ℝ) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h2J : (2 : ℝ) ^ (J - 1) ≤ Real.sqrt (H : ℝ) := by
      have h2 : (v : ℝ) / (H : ℝ) ≤ (H : ℝ) ^ 3 / (2 : ℝ) ^ 72 := by
        rw [div_le_div_iff₀ hHpos (by positivity)]
        nlinarith only [hv72]
      have h3 : Real.sqrt ((v : ℝ) / (H : ℝ)) ≤ Real.sqrt (H : ℝ) * (H : ℝ) / (2 : ℝ) ^ 36 := by
        have hsq : (v : ℝ) / (H : ℝ) ≤ (Real.sqrt (H : ℝ) * (H : ℝ) / (2 : ℝ) ^ 36) ^ 2 := by
          have hrw : (Real.sqrt (H : ℝ) * (H : ℝ) / (2 : ℝ) ^ 36) ^ 2 = (H : ℝ) ^ 3 / (2 : ℝ) ^ 72 := by
            rw [div_pow, mul_pow, Real.sq_sqrt hHpos.le]
            ring
          linarith only [h2, hrw]
        calc
          Real.sqrt ((v : ℝ) / (H : ℝ)) ≤ Real.sqrt ((Real.sqrt (H : ℝ) * (H : ℝ) / (2 : ℝ) ^ 36) ^ 2) :=
            Real.sqrt_le_sqrt hsq
          _ = Real.sqrt (H : ℝ) * (H : ℝ) / (2 : ℝ) ^ 36 := Real.sqrt_sq (by positivity)
      have h4 : (2 : ℝ) ^ (J - 1) * ((H : ℝ) / 4) ≤ 16 * (Real.sqrt (H : ℝ) * (H : ℝ) / (2 : ℝ) ^ 36) := by
        dsimp only [P0, Pmax] at hJ_min
        linarith only [hJ_min, h3]
      have h5 : (2 : ℝ) ^ (J - 1) * (H : ℝ) ≤ (64 / (2 : ℝ) ^ 36 * Real.sqrt (H : ℝ)) * (H : ℝ) := by
        linarith only [h4]
      have h6 : (2 : ℝ) ^ (J - 1) ≤ (64 / (2 : ℝ) ^ 36) * Real.sqrt (H : ℝ) :=
        le_of_mul_le_mul_right h5 hHpos
      have h7 : (64 / (2 : ℝ) ^ 36 : ℝ) ≤ 1 := by norm_num
      have h8 := mul_le_mul_of_nonneg_right h7 (Real.sqrt_nonneg (H : ℝ))
      linarith only [h6, h8]
    have hJ_le : (J : ℝ) ≤ 1 + Real.sqrt (H : ℝ) := by
      have hlt : ((J - 1 : ℕ) : ℝ) < (2 : ℝ) ^ (J - 1) := by exact_mod_cast Nat.lt_two_pow_self
      have hcast : ((J - 1 : ℕ) : ℝ) = (J : ℝ) - 1 := by
        simpa using Nat.cast_sub (R := ℝ) hJ_pos
      linarith only [hlt, hcast, h2J]
    have hsqrt_le : Real.sqrt (H : ℝ) ≤ (H : ℝ) / (2 : ℝ) ^ 32 := by
      have hsq : (H : ℝ) ≤ ((H : ℝ) / (2 : ℝ) ^ 32) ^ 2 := by
        rw [div_pow, le_div_iff₀ (by positivity)]
        have : ((2 : ℝ) ^ 32) ^ 2 = (2 : ℝ) ^ 64 := by ring
        nlinarith only [hH64, hHpos, this]
      calc
        Real.sqrt (H : ℝ) ≤ Real.sqrt (((H : ℝ) / (2 : ℝ) ^ 32) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = (H : ℝ) / (2 : ℝ) ^ 32 := Real.sqrt_sq (by positivity)
    linarith only [hJ_le, hsqrt_le, hH64]
  -- Term 2
  have hT2 : ∑ j ∈ range J, 10 * Real.sqrt ((H : ℝ) / (v : ℝ)) * ((2 : ℝ) ^ j * P0) ≤
      (1 / 1000 : ℝ) * (H : ℝ) := by
    have hfactor :
        ∑ j ∈ range J, 10 * Real.sqrt ((H : ℝ) / (v : ℝ)) * ((2 : ℝ) ^ j * P0) =
          10 * Real.sqrt ((H : ℝ) / (v : ℝ)) * P0 * ∑ j ∈ range J, (2 : ℝ) ^ j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hfactor]
    have hgeom : ∑ j ∈ range J, (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (J - 1) * 2 := by
      have h := geom_sum_gt_one (r := (2 : ℝ)) (by norm_num) hJ_pos
      have hinv : (1 : ℝ) / (1 - (2 : ℝ)⁻¹) = 2 := by norm_num
      rwa [hinv] at h
    have hprod : Real.sqrt ((H : ℝ) / (v : ℝ)) * Real.sqrt ((v : ℝ) / (H : ℝ)) = 1 := by
      rw [← Real.sqrt_mul (by positivity)]
      have : (H : ℝ) / (v : ℝ) * ((v : ℝ) / (H : ℝ)) = 1 := by field_simp
      rw [this, Real.sqrt_one]
    have h320 :
        10 * Real.sqrt ((H : ℝ) / (v : ℝ)) * P0 * ∑ j ∈ range J, (2 : ℝ) ^ j ≤ 320 := by
      calc
        10 * Real.sqrt ((H : ℝ) / (v : ℝ)) * P0 * ∑ j ∈ range J, (2 : ℝ) ^ j
            ≤ 10 * Real.sqrt ((H : ℝ) / (v : ℝ)) * P0 * ((2 : ℝ) ^ (J - 1) * 2) :=
              mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = 20 * Real.sqrt ((H : ℝ) / (v : ℝ)) * ((2 : ℝ) ^ (J - 1) * P0) := by ring
        _ ≤ 20 * Real.sqrt ((H : ℝ) / (v : ℝ)) * (16 * Real.sqrt ((v : ℝ) / (H : ℝ))) :=
              mul_le_mul_of_nonneg_left hJ_min (by positivity)
        _ = 320 * (Real.sqrt ((H : ℝ) / (v : ℝ)) * Real.sqrt ((v : ℝ) / (H : ℝ))) := by ring
        _ = 320 := by rw [hprod, mul_one]
    linarith only [h320, hH64]
  -- Term 3
  have hT3 :
      ∑ j ∈ range J, 4 * ((v : ℝ) / P0) ^ (1 / 3 : ℝ) * ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ j ≤
        (1 / 1000 : ℝ) * (H : ℝ) := by
    rw [← Finset.mul_sum]
    have hgeom : ∑ j ∈ range J, ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ j ≤ 5 := by
      have h1 : ∑ j ∈ range J, ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ j ≤ ∑ j ∈ range J, (4 / 5 : ℝ) ^ j := by
        apply Finset.sum_le_sum
        intro j _
        exact pow_le_pow_left₀ (by positivity) two_rpow_neg_third_le j
      have h2 := geom_sum_le_of_lt_one (r := (4 / 5 : ℝ)) (by norm_num) (by norm_num) J
      have h5 : (1 : ℝ) / (1 - (4 / 5 : ℝ)) = 5 := by norm_num
      linarith only [h1, h2, h5]
    have hrpow : ((v : ℝ) / P0) ^ (1 / 3 : ℝ) ≤ 2 * (H : ℝ) / (2 : ℝ) ^ 24 := by
      have hle : (v : ℝ) / P0 ≤ (2 * (H : ℝ) / (2 : ℝ) ^ 24) ^ (3 : ℕ) := by
        dsimp only [P0]
        rw [div_pow, mul_pow]
        have h72 : ((2 : ℝ) ^ 24) ^ 3 = (2 : ℝ) ^ 72 := by ring
        rw [h72, div_le_div_iff₀ (by positivity) (by positivity)]
        have h4 : (v : ℝ) * (2 : ℝ) ^ 72 ≤ (H : ℝ) ^ 4 := hv72
        have hpos4 : (0 : ℝ) ≤ (H : ℝ) ^ 4 := by positivity
        nlinarith only [h4, hpos4]
      calc
        ((v : ℝ) / P0) ^ (1 / 3 : ℝ) ≤ ((2 * (H : ℝ) / (2 : ℝ) ^ 24) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hle (by positivity)
        _ = 2 * (H : ℝ) / (2 : ℝ) ^ 24 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
    have hmul :
        4 * ((v : ℝ) / P0) ^ (1 / 3 : ℝ) * ∑ j ∈ range J, ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ j ≤
          4 * (2 * (H : ℝ) / (2 : ℝ) ^ 24) * 5 := by
      calc
        4 * ((v : ℝ) / P0) ^ (1 / 3 : ℝ) * ∑ j ∈ range J, ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ j
            ≤ 4 * ((v : ℝ) / P0) ^ (1 / 3 : ℝ) * 5 :=
              mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ ≤ 4 * (2 * (H : ℝ) / (2 : ℝ) ^ 24) * 5 := by linarith only [hrpow]
    linarith only [hmul, hHpos]
  -- Term 4
  have hT4 :
      ∑ j ∈ range J,
          20 * ((v : ℝ) ^ (-(1 / 6 : ℝ)) * (H : ℝ) ^ (1 / 2 : ℝ) * P0 ^ (2 / 3 : ℝ)) *
            ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ j ≤ (1 / 8 : ℝ) * (H : ℝ) := by
    rw [← Finset.mul_sum]
    have hr1 : (1 : ℝ) < (2 : ℝ) ^ (2 / 3 : ℝ) :=
      Real.one_lt_rpow (by norm_num) (by norm_num)
    have hgeom : ∑ j ∈ range J, ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ j ≤
        ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ (J - 1) * 3 := by
      have hg := geom_sum_gt_one hr1 hJ_pos
      have hinv_eq : ((2 : ℝ) ^ (2 / 3 : ℝ))⁻¹ = (2 : ℝ) ^ (-(2 / 3 : ℝ)) := by
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      have hinv_le : ((2 : ℝ) ^ (2 / 3 : ℝ))⁻¹ ≤ 2 / 3 := by
        rw [hinv_eq]
        exact two_rpow_neg_two_thirds_le
      have hfrac : 1 / (1 - ((2 : ℝ) ^ (2 / 3 : ℝ))⁻¹) ≤ 3 := by
        have hpos : 0 < 1 - ((2 : ℝ) ^ (2 / 3 : ℝ))⁻¹ := by linarith only [hinv_le]
        rw [div_le_iff₀ hpos]
        linarith only [hinv_le]
      exact hg.trans (mul_le_mul_of_nonneg_left hfrac (by positivity))
    have hPtop : P0 ^ (2 / 3 : ℝ) * ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ (J - 1) =
        ((2 : ℝ) ^ (J - 1) * P0) ^ (2 / 3 : ℝ) := by
      rw [Real.mul_rpow (by positivity) hP0_pos.le, mul_comm]
      congr 1
      rw [← Real.rpow_natCast (2 : ℝ) (J - 1), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    have hPmax_rpow : ((2 : ℝ) ^ (J - 1) * P0) ^ (2 / 3 : ℝ) ≤
        8 * ((v : ℝ) ^ (1 / 3 : ℝ) * (H : ℝ) ^ (-(1 / 3 : ℝ))) := by
      have h1 : ((2 : ℝ) ^ (J - 1) * P0) ^ (2 / 3 : ℝ) ≤ Pmax ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hJ_min (by positivity)
      have h2 : Pmax ^ (2 / 3 : ℝ) =
          (16 : ℝ) ^ (2 / 3 : ℝ) * ((v : ℝ) ^ (1 / 3 : ℝ) * (H : ℝ) ^ (-(1 / 3 : ℝ))) := by
        dsimp only [Pmax]
        rw [Real.mul_rpow (by positivity) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
          ← Real.rpow_mul (by positivity), show (1 / 2 : ℝ) * (2 / 3 : ℝ) = 1 / 3 by norm_num,
          Real.div_rpow hvpos.le hHpos.le]
        congr 1
        rw [div_eq_mul_inv, ← Real.rpow_neg hHpos.le]
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right sixteen_rpow_two_thirds_le (by positivity))
    have hvH_comb :
        (v : ℝ) ^ (-(1 / 6 : ℝ)) * (H : ℝ) ^ (1 / 2 : ℝ) *
          ((v : ℝ) ^ (1 / 3 : ℝ) * (H : ℝ) ^ (-(1 / 3 : ℝ))) = ((v : ℝ) * (H : ℝ)) ^ (1 / 6 : ℝ) := by
      have hv1 : (v : ℝ) ^ (-(1 / 6 : ℝ)) * (v : ℝ) ^ (1 / 3 : ℝ) = (v : ℝ) ^ (1 / 6 : ℝ) := by
        rw [← Real.rpow_add hvpos]; norm_num
      have hH1 : (H : ℝ) ^ (1 / 2 : ℝ) * (H : ℝ) ^ (-(1 / 3 : ℝ)) = (H : ℝ) ^ (1 / 6 : ℝ) := by
        rw [← Real.rpow_add hHpos]; norm_num
      rw [Real.mul_rpow hvpos.le hHpos.le]
      calc
        (v : ℝ) ^ (-(1 / 6 : ℝ)) * (H : ℝ) ^ (1 / 2 : ℝ) *
            ((v : ℝ) ^ (1 / 3 : ℝ) * (H : ℝ) ^ (-(1 / 3 : ℝ)))
            = ((v : ℝ) ^ (-(1 / 6 : ℝ)) * (v : ℝ) ^ (1 / 3 : ℝ)) *
              ((H : ℝ) ^ (1 / 2 : ℝ) * (H : ℝ) ^ (-(1 / 3 : ℝ))) := by ring
        _ = (v : ℝ) ^ (1 / 6 : ℝ) * (H : ℝ) ^ (1 / 6 : ℝ) := by rw [hv1, hH1]
    have hvH_le : ((v : ℝ) * (H : ℝ)) ^ (1 / 6 : ℝ) ≤ (H : ℝ) / (2 : ℝ) ^ 12 := by
      have h6 : (v : ℝ) * (H : ℝ) ≤ ((H : ℝ) / (2 : ℝ) ^ 12) ^ (6 : ℕ) := by
        rw [div_pow]
        have h72 : ((2 : ℝ) ^ 12) ^ 6 = (2 : ℝ) ^ 72 := by ring
        rw [h72, le_div_iff₀ (by positivity)]
        have hH1 : (1 : ℝ) ≤ (H : ℝ) := by linarith only [hH64]
        have h5 : (v : ℝ) * (H : ℝ) * (2 : ℝ) ^ 72 ≤ (H : ℝ) ^ 5 := by
          have := mul_le_mul_of_nonneg_right hv72 hHpos.le
          linarith only [this, show (v : ℝ) * (2 : ℝ) ^ 72 * (H : ℝ) = (v : ℝ) * (H : ℝ) * (2 : ℝ) ^ 72 by ring,
            show (H : ℝ) ^ 4 * (H : ℝ) = (H : ℝ) ^ 5 by ring]
        have h56 : (H : ℝ) ^ 5 ≤ (H : ℝ) ^ 6 := by
          have := mul_le_mul_of_nonneg_left hH1 (show (0 : ℝ) ≤ (H : ℝ) ^ 5 by positivity)
          linarith only [this, show (H : ℝ) ^ 5 * (H : ℝ) = (H : ℝ) ^ 6 by ring]
        linarith only [h5, h56]
      calc
        ((v : ℝ) * (H : ℝ)) ^ (1 / 6 : ℝ) ≤ (((H : ℝ) / (2 : ℝ) ^ 12) ^ (6 : ℕ)) ^ (1 / 6 : ℝ) :=
          Real.rpow_le_rpow (by positivity) h6 (by positivity)
        _ = (H : ℝ) / (2 : ℝ) ^ 12 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
    calc
      20 * ((v : ℝ) ^ (-(1 / 6 : ℝ)) * (H : ℝ) ^ (1 / 2 : ℝ) * P0 ^ (2 / 3 : ℝ)) *
          ∑ j ∈ range J, ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ j
          ≤ 20 * ((v : ℝ) ^ (-(1 / 6 : ℝ)) * (H : ℝ) ^ (1 / 2 : ℝ) * P0 ^ (2 / 3 : ℝ)) *
              (((2 : ℝ) ^ (2 / 3 : ℝ)) ^ (J - 1) * 3) :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 60 * ((v : ℝ) ^ (-(1 / 6 : ℝ)) * (H : ℝ) ^ (1 / 2 : ℝ)) *
            (P0 ^ (2 / 3 : ℝ) * ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ (J - 1)) := by ring
      _ = 60 * ((v : ℝ) ^ (-(1 / 6 : ℝ)) * (H : ℝ) ^ (1 / 2 : ℝ)) *
            ((2 : ℝ) ^ (J - 1) * P0) ^ (2 / 3 : ℝ) := by rw [hPtop]
      _ ≤ 60 * ((v : ℝ) ^ (-(1 / 6 : ℝ)) * (H : ℝ) ^ (1 / 2 : ℝ)) *
            (8 * ((v : ℝ) ^ (1 / 3 : ℝ) * (H : ℝ) ^ (-(1 / 3 : ℝ)))) :=
            mul_le_mul_of_nonneg_left hPmax_rpow (by positivity)
      _ = 480 * ((v : ℝ) ^ (-(1 / 6 : ℝ)) * (H : ℝ) ^ (1 / 2 : ℝ) *
            ((v : ℝ) ^ (1 / 3 : ℝ) * (H : ℝ) ^ (-(1 / 3 : ℝ)))) := by ring
      _ = 480 * ((v : ℝ) * (H : ℝ)) ^ (1 / 6 : ℝ) := by rw [hvH_comb]
      _ ≤ 480 * ((H : ℝ) / (2 : ℝ) ^ 12) := by linarith only [hvH_le]
      _ ≤ (1 / 8 : ℝ) * (H : ℝ) := by linarith only [hHpos]
  linarith only [hB_sum, hsum4, hT1, hT2, hT3, hT4, hHpos]

/-- Core contradiction: no interval `(v, v + H]` with `v < N`, `H^3 < 256 * N`, and
`2^72 * N <= H^4` can consist entirely of non-squarefree integers. -/
private lemma no_non_squarefree_interval {v H N : ℕ}
    (hvN : v < N) (hcube : H ^ 3 < 256 * N) (hfourth : 2 ^ 72 * N ≤ H ^ 4)
    (hcov : ∀ u ∈ Ioc v (v + H), ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ u) : False := by
  have hH_gt : 2 ^ 64 < H := by
    have hNpos : 0 < N := by omega
    by_contra hle
    have hHle : H ≤ 2 ^ 64 := by omega
    have hmul : H ^ 4 ≤ 2 ^ 64 * H ^ 3 := by
      calc
        H ^ 4 = H * H ^ 3 := by ring
        _ ≤ 2 ^ 64 * H ^ 3 := Nat.mul_le_mul_right _ hHle
    have hlt : 2 ^ 64 * H ^ 3 < 2 ^ 64 * (256 * N) :=
      Nat.mul_lt_mul_of_pos_left hcube (by positivity)
    have h72 : 2 ^ 64 * (256 * N) = 2 ^ 72 * N := by ring
    omega
  have hH100 : 100 ≤ H := by
    have : 100 ≤ 2 ^ 64 := by decide
    omega
  have hH16 : 16 ≤ H := by omega
  have hHpos : (0 : ℝ) < (H : ℝ) := by positivity
  -- Step 1: Remove elements covered by small primes p <= H / 4
  let smallPred : ℕ → Prop := fun u => ∃ p : ℕ, p.Prime ∧ p ≤ H / 4 ∧ p ^ 2 ∣ u
  let S : Finset ℕ := (Ioc v (v + H)).filter (fun u => ¬ smallPred u)
  let small : Finset ℕ := (Ioc v (v + H)).filter smallPred
  have hsplit : small.card + S.card = H := by
    have h1 := Finset.card_filter_add_card_filter_not (s := Ioc v (v + H)) (p := smallPred)
    rw [Nat.card_Ioc, Nat.add_sub_cancel_left] at h1
    exact h1
  have hS_card : (H : ℝ) / 4 ≤ (S.card : ℝ) := by
    have hsm := card_small_primes_covered v H hH16
    have hsum : (small.card : ℝ) + (S.card : ℝ) = (H : ℝ) := by exact_mod_cast hsplit
    linarith only [hsm, hsum]
  -- Choose witness prime p(u) > H / 4 and cofactor q(u) = u / p(u)^2 for u ∈ S
  have hbig : ∀ u ∈ S, ∃ p : ℕ, p.Prime ∧ H / 4 < p ∧ p ^ 2 ∣ u := by
    intro u hu
    rw [mem_filter] at hu
    obtain ⟨p, hp, hdvd⟩ := hcov u hu.1
    refine ⟨p, hp, ?_, hdvd⟩
    by_contra hle
    exact hu.2 ⟨p, hp, by omega, hdvd⟩
  let p : ℕ → ℕ := fun u => if hu : u ∈ S then Classical.choose (hbig u hu) else 0
  let q : ℕ → ℕ := fun u => u / (p u) ^ 2
  have hp_spec : ∀ u ∈ S, (p u).Prime ∧ H / 4 < p u ∧ (p u) ^ 2 ∣ u := by
    intro u hu
    simpa [p, hu] using Classical.choose_spec (hbig u hu)
  have hu_eq : ∀ u ∈ S, u = (p u) ^ 2 * q u := by
    intro u hu
    exact (Nat.mul_div_cancel' (hp_spec u hu).2.2).symm
  have hq_pos : ∀ u ∈ S, 1 ≤ q u := by
    intro u hu
    have hu_pos : 0 < u := by
      have := (mem_Ioc.mp (mem_filter.mp hu).1).1
      omega
    have heq := hu_eq u hu
    by_contra h0
    have : q u = 0 := by omega
    rw [this, mul_zero] at heq
    omega
  have hp_inj : Set.InjOn p S := by
    intro u1 hu1 u2 hu2 heq
    rw [mem_coe] at hu1 hu2
    have h1 := hp_spec u1 hu1
    have h2 := hp_spec u2 hu2
    have hI1 := mem_Ioc.mp (mem_filter.mp hu1).1
    have hI2 := mem_Ioc.mp (mem_filter.mp hu2).1
    have hd1 : (p u1) ^ 2 ∣ u1 := h1.2.2
    have hd2 : (p u1) ^ 2 ∣ u2 := by rw [heq]; exact h2.2.2
    have hp_sq_gt : H < (p u1) ^ 2 := by
      have h4 : H < 4 * p u1 := by omega
      have hp4 : 4 < p u1 := by omega
      nlinarith only [h4, hp4]
    obtain ⟨a, ha⟩ := hd1
    obtain ⟨b, hb⟩ := hd2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hab : a + 1 ≤ b := by
        by_contra h
        have hba : b ≤ a := by omega
        have : (p u1) ^ 2 * b ≤ (p u1) ^ 2 * a := Nat.mul_le_mul_left _ hba
        omega
      have : u1 + (p u1) ^ 2 ≤ u2 := by
        have := Nat.mul_le_mul_left ((p u1) ^ 2) hab
        nlinarith only [ha, hb, this]
      omega
    · have hba : b + 1 ≤ a := by
        by_contra h
        have hab : a ≤ b := by omega
        have : (p u1) ^ 2 * a ≤ (p u1) ^ 2 * b := Nat.mul_le_mul_left _ hab
        omega
      have : u2 + (p u1) ^ 2 ≤ u1 := by
        have := Nat.mul_le_mul_left ((p u1) ^ 2) hba
        nlinarith only [ha, hb, this]
      omega
  have hq_inj : Set.InjOn q S := by
    intro u1 hu1 u2 hu2 heq
    rw [mem_coe] at hu1 hu2
    have h1 := hp_spec u1 hu1
    have h2 := hp_spec u2 hu2
    have hI1 := mem_Ioc.mp (mem_filter.mp hu1).1
    have hI2 := mem_Ioc.mp (mem_filter.mp hu2).1
    have hq1 := hq_pos u1 hu1
    have hu1_eq := hu_eq u1 hu1
    have hu2_eq := hu_eq u2 hu2
    by_contra hne
    have hpne : p u1 ≠ p u2 := by
      intro hp_eq
      rw [hu1_eq, hu2_eq, hp_eq, heq] at hne
      exact hne rfl
    have hodd1 : p u1 % 2 = 1 := by
      rcases h1.1.eq_two_or_odd with h2eq | hodd
      · omega
      · exact hodd
    have hodd2 : p u2 % 2 = 1 := by
      rcases h2.1.eq_two_or_odd with h2eq | hodd
      · omega
      · exact hodd
    rcases lt_or_gt_of_ne hpne with hlt | hgt
    · have hgap : p u1 + 2 ≤ p u2 := by omega
      have hsq : (p u1) ^ 2 + (4 * p u1 + 4) ≤ (p u2) ^ 2 := by nlinarith only [hgap]
      have hmul : (p u1) ^ 2 * q u1 + (4 * p u1 + 4) * q u1 ≤ (p u2) ^ 2 * q u2 := by
        rw [← heq, ← Nat.add_mul]
        exact Nat.mul_le_mul_right (q u1) hsq
      have hstep : 4 * p u1 + 4 ≤ (4 * p u1 + 4) * q u1 := Nat.le_mul_of_pos_right _ hq1
      omega
    · have hgap : p u2 + 2 ≤ p u1 := by omega
      have hsq : (p u2) ^ 2 + (4 * p u2 + 4) ≤ (p u1) ^ 2 := by nlinarith only [hgap]
      have hmul : (p u2) ^ 2 * q u2 + (4 * p u2 + 4) * q u2 ≤ (p u1) ^ 2 * q u1 := by
        rw [heq, ← Nat.add_mul]
        exact Nat.mul_le_mul_right (q u2) hsq
      have hq2 : 1 ≤ q u2 := by omega
      have hstep : 4 * p u2 + 4 ≤ (4 * p u2 + 4) * q u2 := Nat.le_mul_of_pos_right _ hq2
      omega
  -- Step 2: Cube-root lower bound v >= H^3 / 100
  have hv_lo : (H : ℝ) ^ 3 / 100 ≤ (v : ℝ) := by
    let Qmax := (v + H) / (H / 4 + 1) ^ 2
    have hmaps : ∀ u ∈ S, q u ∈ Icc 1 Qmax := by
      intro u hu
      rw [mem_Icc]
      refine ⟨hq_pos u hu, ?_⟩
      have h1 := hp_spec u hu
      have hI := mem_Ioc.mp (mem_filter.mp hu).1
      have hmul : (H / 4 + 1) ^ 2 * q u ≤ v + H := by
        have hpge : (H / 4 + 1) ^ 2 ≤ (p u) ^ 2 := Nat.pow_le_pow_left h1.2.1 2
        calc
          (H / 4 + 1) ^ 2 * q u ≤ (p u) ^ 2 * q u := Nat.mul_le_mul_right _ hpge
          _ = u := (hu_eq u hu).symm
          _ ≤ v + H := hI.2
      exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [mul_comm]; exact hmul)
    have hSc : S.card ≤ Qmax := by
      calc
        S.card ≤ (Icc 1 Qmax).card := Finset.card_le_card_of_injOn q hmaps hq_inj
        _ = Qmax := by simp
    have hQreal : (Qmax : ℝ) ≤ 16 * ((v : ℝ) + (H : ℝ)) / (H : ℝ) ^ 2 := by
      have hdiv : (Qmax : ℝ) ≤ ((v + H : ℕ) : ℝ) / ((H / 4 + 1 : ℕ) : ℝ) ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self (v + H) ((H / 4 + 1) ^ 2)
      have hden : (H : ℝ) / 4 ≤ ((H / 4 + 1 : ℕ) : ℝ) := by
        have hnat : H ≤ 4 * (H / 4 + 1) := by omega
        have : (H : ℝ) ≤ 4 * ((H / 4 + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith only [this]
      have hden_sq : (H : ℝ) ^ 2 / 16 ≤ ((H / 4 + 1 : ℕ) : ℝ) ^ 2 := by
        nlinarith only [hden, hHpos]
      calc
        (Qmax : ℝ) ≤ ((v : ℝ) + (H : ℝ)) / ((H / 4 + 1 : ℕ) : ℝ) ^ 2 := by
          simpa [Nat.cast_add] using hdiv
        _ ≤ ((v : ℝ) + (H : ℝ)) / ((H : ℝ) ^ 2 / 16) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_sq
        _ = 16 * ((v : ℝ) + (H : ℝ)) / (H : ℝ) ^ 2 := by field_simp
    have hSc_real : (H : ℝ) / 4 ≤ 16 * ((v : ℝ) + (H : ℝ)) / (H : ℝ) ^ 2 :=
      hS_card.trans ((by exact_mod_cast hSc : (S.card : ℝ) ≤ (Qmax : ℝ)).trans hQreal)
    have h64 : (H : ℝ) ^ 3 ≤ 64 * ((v : ℝ) + (H : ℝ)) := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < (H : ℝ) ^ 2)).mp hSc_real
      linarith only [this, show (H : ℝ) / 4 * (H : ℝ) ^ 2 = (H : ℝ) ^ 3 / 4 by ring]
    have hH100_r : (100 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH100
    have hHsq : (10000 : ℝ) ≤ (H : ℝ) ^ 2 := by nlinarith only [hH100_r]
    have h64H : 64 * (H : ℝ) ≤ (H : ℝ) ^ 3 / 4 := by nlinarith only [hHsq, hHpos]
    linarith only [h64, h64H]
  have hvpos : (0 : ℝ) < (v : ℝ) := by
    have : (0 : ℝ) < (H : ℝ) ^ 3 / 100 := by positivity
    linarith only [hv_lo, this]
  have hv_le_H4 : (v : ℝ) ≤ (H : ℝ) ^ 4 / (2 : ℝ) ^ 72 := by
    have hvN_r : (v : ℝ) ≤ (N : ℝ) := by exact_mod_cast hvN.le
    have h4_r : (2 : ℝ) ^ 72 * (N : ℝ) ≤ (H : ℝ) ^ 4 := by exact_mod_cast hfourth
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [hvN_r, h4_r]
  -- Step 3: Remove very large primes p(u) > 16 * sqrt(v / H)
  let Pmax : ℝ := 16 * Real.sqrt ((v : ℝ) / (H : ℝ))
  let Smid : Finset ℕ := S.filter (fun u => (p u : ℝ) ≤ Pmax)
  let Slarge : Finset ℕ := S.filter (fun u => ¬ ((p u : ℝ) ≤ Pmax))
  have hSlarge_card : (Slarge.card : ℝ) ≤ (H : ℝ) / 128 := by
    have hmaps : ∀ u ∈ Slarge, q u ∈ Icc 1 (H / 128) := by
      intro u hu
      rw [mem_filter] at hu
      rw [mem_Icc]
      refine ⟨hq_pos u hu.1, ?_⟩
      have hpgt : Pmax < (p u : ℝ) := lt_of_not_ge hu.2
      have hpsq : 256 * ((v : ℝ) / (H : ℝ)) < (p u : ℝ) ^ 2 := by
        have hPmax_nn : 0 ≤ Pmax := by positivity
        have hsq : Pmax ^ 2 < (p u : ℝ) ^ 2 := by nlinarith only [hpgt, hPmax_nn]
        have hPmax_sq : Pmax ^ 2 = 256 * ((v : ℝ) / (H : ℝ)) := by
          dsimp only [Pmax]
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          norm_num
        linarith only [hsq, hPmax_sq]
      have hu_le : (u : ℝ) ≤ 2 * (v : ℝ) := by
        have hI := mem_Ioc.mp (mem_filter.mp hu.1).1
        have hu_r : (u : ℝ) ≤ (v : ℝ) + (H : ℝ) := by exact_mod_cast hI.2
        have hH100_r : (100 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH100
        have hHsq : (100 : ℝ) ≤ (H : ℝ) ^ 2 := by nlinarith only [hH100_r]
        have hHv : (H : ℝ) ≤ (v : ℝ) := by nlinarith only [hv_lo, hHsq, hHpos]
        linarith only [hu_r, hHv]
      have hq_lt : (q u : ℝ) * 128 < (H : ℝ) := by
        have hu_fac : (u : ℝ) = (p u : ℝ) ^ 2 * (q u : ℝ) := by exact_mod_cast hu_eq u hu.1
        have hqpos_r : (0 : ℝ) < (q u : ℝ) := by
          have := hq_pos u hu.1
          positivity
        have h1 : 256 * ((v : ℝ) / (H : ℝ)) * (q u : ℝ) < 2 * (v : ℝ) := by
          nlinarith only [hpsq, hqpos_r, hu_fac, hu_le]
        have h2 : (256 * (q u : ℝ) / (H : ℝ)) * (v : ℝ) < 2 * (v : ℝ) := by
          have : 256 * ((v : ℝ) / (H : ℝ)) * (q u : ℝ) = (256 * (q u : ℝ) / (H : ℝ)) * (v : ℝ) := by
            field_simp
          linarith only [h1, this]
        have h3 : 256 * (q u : ℝ) / (H : ℝ) < 2 := lt_of_mul_lt_mul_right h2 hvpos.le
        have h4 : 256 * (q u : ℝ) < 2 * (H : ℝ) := (div_lt_iff₀ hHpos).mp h3
        linarith only [h4]
      have hnat : q u * 128 < H := by exact_mod_cast hq_lt
      omega
    have hinj : Set.InjOn q Slarge := hq_inj.mono (by intro u hu; exact (mem_filter.mp hu).1)
    have hnat : Slarge.card ≤ H / 128 := by
      calc
        Slarge.card ≤ (Icc 1 (H / 128)).card := Finset.card_le_card_of_injOn q hmaps hinj
        _ = H / 128 := by simp
    have h1 : (Slarge.card : ℝ) ≤ ((H / 128 : ℕ) : ℝ) := by exact_mod_cast hnat
    have h2 : ((H / 128 : ℕ) : ℝ) ≤ (H : ℝ) / 128 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 128)]
      exact_mod_cast Nat.div_mul_le_self H 128
    linarith only [h1, h2]
  have hSmid_card : (1 / 5 : ℝ) * (H : ℝ) ≤ (Smid.card : ℝ) := by
    have hsp := Finset.card_filter_add_card_filter_not (s := S) (p := fun u => (p u : ℝ) ≤ Pmax)
    have hsp_r : (Smid.card : ℝ) + (Slarge.card : ℝ) = (S.card : ℝ) := by exact_mod_cast hsp
    linarith only [hsp_r, hS_card, hSlarge_card, hHpos]
  -- Step 4: Transfer Smid to its image B of witness primes in (H/4, Pmax]
  let B : Finset ℕ := Smid.image p
  have hB_card : B.card = Smid.card :=
    Finset.card_image_of_injOn (hp_inj.mono (by intro u hu; exact (mem_filter.mp hu).1))
  have hB_pre : ∀ x ∈ B, ∃ u ∈ Smid, p u = x := fun x hx => mem_image.mp hx
  let qB : ℕ → ℕ := fun x => if hx : x ∈ B then q (Classical.choose (hB_pre x hx)) else 0
  have hB_prop : ∀ x ∈ B,
      (H : ℝ) / 4 < (x : ℝ) ∧ (x : ℝ) ≤ Pmax ∧
      (v : ℝ) < (x : ℝ) ^ 2 * (qB x : ℝ) ∧ (x : ℝ) ^ 2 * (qB x : ℝ) ≤ (v : ℝ) + (H : ℝ) := by
    intro x hx
    have hspec := Classical.choose_spec (hB_pre x hx)
    set u := Classical.choose (hB_pre x hx)
    have huS : u ∈ S := (mem_filter.mp hspec.1).1
    have hpu : p u = x := hspec.2
    have hqB_eq : qB x = q u := by simp [qB, hx, u]
    have h1 := hp_spec u huS
    have hI := mem_Ioc.mp (mem_filter.mp huS).1
    have hu_fac : (u : ℝ) = (x : ℝ) ^ 2 * (qB x : ℝ) := by
      rw [hqB_eq, ← hpu]
      exact_mod_cast hu_eq u huS
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hnat : H < 4 * x := by rw [← hpu]; omega
      have hreal : (H : ℝ) < 4 * (x : ℝ) := by exact_mod_cast hnat
      linarith only [hreal]
    · rw [← hpu]
      exact (mem_filter.mp hspec.1).2
    · rw [← hu_fac]
      exact_mod_cast hI.1
    · rw [← hu_fac]
      exact_mod_cast hI.2
  have hB_lt := witness_primes_card_lt hH_gt hv_lo hv_le_H4 hB_prop
  have hB_ge : (1 / 5 : ℝ) * (H : ℝ) ≤ (B.card : ℝ) := by
    have : (B.card : ℝ) = (Smid.card : ℝ) := by exact_mod_cast hB_card
    linarith only [this, hSmid_card]
  linarith only [hB_lt, hB_ge]

end OMA.P_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1.H1 := by
  intro m hm
  apply Filter.Eventually.of_forall
  intro x k _ hcube hfourth
  dsimp only
  rw [Finset.eq_empty_iff_forall_notMem]
  intro v hv
  have hv' : v ∈ Finset.range (2 * ⌊x⌋₊ + 5) ∧
      ∀ j ∈ Finset.Ioo 0 (2 ^ k / 2),
        ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ v + j ∧ p < (2 ^ (k + 1)) ^ m * (Nat.log 2 p + 1) := by
    simpa only [Finset.mem_filter] using hv
  obtain ⟨hv_range, hv_pred⟩ := hv'
  have hv_lt : v < 2 * ⌊x⌋₊ + 5 := Finset.mem_range.mp hv_range
  set H : ℕ := 2 ^ k / 2 - 1
  set N : ℕ := 2 * ⌊x⌋₊ + 5
  have hH_pos : 0 < H := by
    by_contra h0
    have hH0 : H = 0 := by omega
    rw [hH0] at hfourth
    have : 0 < 2 ^ 72 * N := by positivity
    omega
  have hcov : ∀ u ∈ Finset.Ioc v (v + H), ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ u := by
    intro u hu
    rw [Finset.mem_Ioc] at hu
    have hj_mem : u - v ∈ Finset.Ioo 0 (2 ^ k / 2) := by
      rw [Finset.mem_Ioo]
      omega
    obtain ⟨p, hp, hdvd, _⟩ := hv_pred (u - v) hj_mem
    have hadd : v + (u - v) = u := by omega
    rw [hadd] at hdvd
    exact ⟨p, hp, hdvd⟩
  exact OMA.P_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H1.no_non_squarefree_interval
    hv_lt hcube hfourth hcov
