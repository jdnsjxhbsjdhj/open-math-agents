import OMAStatements.S_algebraic_limit_cycles_reversible_networks
import Mathlib

namespace OMA.S_algebraic_limit_cycles_reversible_networks

open scoped BigOperators

/-! ### Part 1: Harnack Oval-Bound Function `M(n)` -/

lemma even_mul_pred_mul_sub_two (n : ℕ) : Even ((n - 1) * (n - 2)) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · cases k with
    | zero => exact ⟨0, by simp⟩
    | succ k =>
      refine ⟨(2 * k + 1) * k, ?_⟩
      have h1 : k + 1 + (k + 1) - 1 = 2 * k + 1 := by omega
      have h2 : k + 1 + (k + 1) - 2 = 2 * k := by omega
      rw [h1, h2]
      ring
  · cases k with
    | zero => exact ⟨0, by simp⟩
    | succ k =>
      refine ⟨(k + 1) * (2 * k + 1), ?_⟩
      have h1 : 2 * (k + 1) + 1 - 1 = 2 * k + 2 := by omega
      have h2 : 2 * (k + 1) + 1 - 2 = 2 * k + 1 := by omega
      rw [h1, h2]
      ring

lemma two_mul_harnackM (n : ℕ) (_hn : 1 ≤ n) :
    2 * harnackM n = (n - 1) * (n - 2) + if Even n then 2 else 0 := by
  unfold harnackM
  rcases even_mul_pred_mul_sub_two n with ⟨m, hm⟩
  have hdiv : (n - 1) * (n - 2) / 2 = m := by omega
  split_ifs <;> omega

lemma harnackM_step_le (n : ℕ) (hn : 1 ≤ n) : harnackM n ≤ harnackM (n + 1) := by
  have h1 := two_mul_harnackM n hn
  have h2 := two_mul_harnackM (n + 1) (by omega)
  by_cases h1n : n = 1
  · subst h1n; decide
  · by_cases h2n : n = 2
    · subst h2n; decide
    · have h1n' : 1 ≤ n := by omega
      have h2n' : 2 ≤ n := by omega
      have hdiff : (n - 1) * (n - 2) + 2 * (n - 1) = n * (n - 1) := by
        zify [h1n', h2n']
        ring
      have hsub2 : n + 1 - 2 = n - 1 := by omega
      rw [hsub2] at h2
      by_cases he : Even n
      · have hne : ¬ Even (n + 1) := by rw [Nat.even_add_one]; exact not_not.mpr he
        simp only [he, hne, ↓reduceIte, Nat.add_sub_cancel] at h1 h2
        omega
      · have he1 : Even (n + 1) := by rw [Nat.even_add_one]; exact he
        simp only [he, he1, ↓reduceIte, Nat.add_sub_cancel] at h1 h2
        omega

lemma harnackM_mono (n m : ℕ) (hn : 1 ≤ n) (hnm : n ≤ m) : harnackM n ≤ harnackM m := by
  induction hnm with
  | refl => exact le_rfl
  | @step k hnk ih => exact le_trans ih (harnackM_step_le k (le_trans hn hnk))

lemma harnackM_strict_step (n : ℕ) (hn : 3 ≤ n) : harnackM n < harnackM (n + 1) := by
  have h1 := two_mul_harnackM n (by omega)
  have h2 := two_mul_harnackM (n + 1) (by omega)
  have h1n' : 1 ≤ n := by omega
  have h2n' : 2 ≤ n := by omega
  have hdiff : (n - 1) * (n - 2) + 2 * (n - 1) = n * (n - 1) := by
    zify [h1n', h2n']
    ring
  have hsub2 : n + 1 - 2 = n - 1 := by omega
  rw [hsub2] at h2
  by_cases he : Even n
  · have hne : ¬ Even (n + 1) := by rw [Nat.even_add_one]; exact not_not.mpr he
    simp only [he, hne, ↓reduceIte, Nat.add_sub_cancel] at h1 h2
    omega
  · have he1 : Even (n + 1) := by rw [Nat.even_add_one]; exact he
    simp only [he, he1, ↓reduceIte, Nat.add_sub_cancel] at h1 h2
    omega

lemma part1_harnack :
    (harnackM 1 = 0 ∧ harnackM 2 = 1 ∧ harnackM 3 = 1 ∧ harnackM 4 = 4) ∧
    (∀ n, 1 ≤ n → 2 * harnackM n = (n - 1) * (n - 2) + if Even n then 2 else 0) ∧
    (∀ n m, 1 ≤ n → n ≤ m → harnackM n ≤ harnackM m) ∧
    (∀ n, 3 ≤ n → harnackM n < harnackM (n + 1)) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, two_mul_harnackM, harnackM_mono, harnackM_strict_step⟩
  · decide
  · decide
  · decide
  · decide

/-! ### Part 2: Exact Cross-Stencil Mass-Action Realizability & Boundary Repulsion -/

lemma mem_simplexFinset {m : ℕ} {p : ℕ × ℕ} :
    p ∈ simplexFinset m ↔ p.1 + p.2 ≤ m := by
  simp only [simplexFinset, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product,
    Finset.mem_range]
  constructor
  · intro h; exact h.2
  · intro h; exact ⟨⟨by omega, by omega⟩, h⟩

def coeffP {n : ℕ} (net : CrossStencilNetwork n) (a b : ℕ) : ℝ :=
  (if a + b ≤ n - 1 then net.kfX a b else 0) -
  (if 1 ≤ a ∧ a + b ≤ n then net.kbX (a - 1) b else 0)

def coeffQ {n : ℕ} (net : CrossStencilNetwork n) (a b : ℕ) : ℝ :=
  (if a + b ≤ n - 1 then net.kfY a b else 0) -
  (if 1 ≤ b ∧ a + b ≤ n then net.kbY a (b - 1) else 0)

lemma netP_eq_evalPoly_coeffP {n : ℕ} (hn : 1 ≤ n) (net : CrossStencilNetwork n) (x y : ℝ) :
    netP net x y = evalPoly n (coeffP net) x y := by
  unfold netP evalPoly coeffP
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  congr 1
  · symm
    rw [← Finset.sum_subset (s₁ := simplexFinset (n - 1)) (s₂ := simplexFinset n)]
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [mem_simplexFinset] at hp
      simp [hp]
    · intro p hp
      rw [mem_simplexFinset] at hp ⊢
      omega
    · intro p _ hp
      rw [mem_simplexFinset] at hp
      simp [hp]
  · trans ∑ q ∈ (simplexFinset n).filter (fun q => 1 ≤ q.1),
        (if 1 ≤ q.1 ∧ q.1 + q.2 ≤ n then net.kbX (q.1 - 1) q.2 else 0) * x ^ q.1 * y ^ q.2
    · refine Finset.sum_nbij' (fun p => (p.1 + 1, p.2)) (fun q => (q.1 - 1, q.2)) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter, mem_simplexFinset]
        rw [mem_simplexFinset] at hp
        exact ⟨by omega, by omega⟩
      · intro q hq
        rw [Finset.mem_filter, mem_simplexFinset] at hq
        rw [mem_simplexFinset]
        omega
      · intro p _
        ext <;> dsimp <;> omega
      · intro q hq
        rw [Finset.mem_filter] at hq
        ext <;> dsimp <;> omega
      · intro p hp
        rw [mem_simplexFinset] at hp
        have hcond : 1 ≤ p.1 + 1 ∧ p.1 + 1 + p.2 ≤ n := ⟨by omega, by omega⟩
        simp [hcond]
    · refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro q hq hqf
      rw [Finset.mem_filter] at hqf
      have hnot : ¬ (1 ≤ q.1) := fun h1 => hqf ⟨hq, h1⟩
      simp [hnot]

lemma netQ_eq_evalPoly_coeffQ {n : ℕ} (hn : 1 ≤ n) (net : CrossStencilNetwork n) (x y : ℝ) :
    netQ net x y = evalPoly n (coeffQ net) x y := by
  unfold netQ evalPoly coeffQ
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  congr 1
  · symm
    rw [← Finset.sum_subset (s₁ := simplexFinset (n - 1)) (s₂ := simplexFinset n)]
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [mem_simplexFinset] at hp
      simp [hp]
    · intro p hp
      rw [mem_simplexFinset] at hp ⊢
      omega
    · intro p _ hp
      rw [mem_simplexFinset] at hp
      simp [hp]
  · trans ∑ q ∈ (simplexFinset n).filter (fun q => 1 ≤ q.2),
        (if 1 ≤ q.2 ∧ q.1 + q.2 ≤ n then net.kbY q.1 (q.2 - 1) else 0) * x ^ q.1 * y ^ q.2
    · refine Finset.sum_nbij' (fun p => (p.1, p.2 + 1)) (fun q => (q.1, q.2 - 1)) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter, mem_simplexFinset]
        rw [mem_simplexFinset] at hp
        exact ⟨by omega, by omega⟩
      · intro q hq
        rw [Finset.mem_filter, mem_simplexFinset] at hq
        rw [mem_simplexFinset]
        omega
      · intro p _
        ext <;> dsimp <;> omega
      · intro q hq
        rw [Finset.mem_filter] at hq
        ext <;> dsimp <;> omega
      · intro p hp
        rw [mem_simplexFinset] at hp
        have hcond : 1 ≤ p.2 + 1 ∧ p.1 + (p.2 + 1) ≤ n := ⟨by omega, by omega⟩
        simp [hcond]
    · refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro q hq hqf
      rw [Finset.mem_filter] at hqf
      have hnot : ¬ (1 ≤ q.2) := fun h1 => hqf ⟨hq, h1⟩
      simp [hnot]

lemma isCrossStencilCoeffs_coeff {n : ℕ} (hn : 1 ≤ n) (net : CrossStencilNetwork n) :
    IsCrossStencilCoeffs n (coeffP net) (coeffQ net) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold coeffP
    rw [if_neg (by omega), if_neg (by omega), sub_zero]
  · intro b hb
    unfold coeffP
    have h1 : 0 + b ≤ n - 1 := by omega
    have h2 : ¬ (1 ≤ 0 ∧ 0 + b ≤ n) := by omega
    simp only [h1, h2, ↓reduceIte, sub_zero]
    exact net.kfX_pos 0 b h1
  · intro a b ha hab
    unfold coeffP
    have h1 : ¬ (a + b ≤ n - 1) := by omega
    have h2 : 1 ≤ a ∧ a + b ≤ n := ⟨ha, by omega⟩
    simp only [h1, h2, and_self, ↓reduceIte, zero_sub, Left.neg_neg_iff]
    exact net.kbX_pos (a - 1) b (by omega)
  · unfold coeffQ
    rw [if_neg (by omega), if_neg (by omega), sub_zero]
  · intro a ha
    unfold coeffQ
    have h1 : a + 0 ≤ n - 1 := by omega
    have h2 : ¬ (1 ≤ 0 ∧ a + 0 ≤ n) := by omega
    simp only [h1, h2, ↓reduceIte, sub_zero]
    exact net.kfY_pos a 0 h1
  · intro a b hb hab
    unfold coeffQ
    have h1 : ¬ (a + b ≤ n - 1) := by omega
    have h2 : 1 ≤ b ∧ a + b ≤ n := ⟨hb, by omega⟩
    simp only [h1, h2, and_self, ↓reduceIte, zero_sub, Left.neg_neg_iff]
    exact net.kbY_pos a (b - 1) (by omega)

lemma netP_boundary_pos {n : ℕ} (hn : 1 ≤ n) (net : CrossStencilNetwork n) (y : ℝ) (hy : 0 ≤ y) :
    0 < netP net 0 y := by
  unfold netP
  have hmem : (0, 0) ∈ simplexFinset (n - 1) := by
    rw [mem_simplexFinset]; omega
  rw [← Finset.add_sum_erase _ _ hmem]
  have h0 : 0 < net.kfX 0 0 * (0 : ℝ) ^ 0 * y ^ 0 - net.kbX 0 0 * (0 : ℝ) ^ (0 + 1) * y ^ 0 := by
    simp only [pow_zero, mul_one, zero_add, pow_one, mul_zero, zero_mul, sub_zero]
    exact net.kfX_pos 0 0 (by omega)
  have hrest : 0 ≤ ∑ p ∈ (simplexFinset (n - 1)).erase (0, 0),
      (net.kfX p.1 p.2 * (0 : ℝ) ^ p.1 * y ^ p.2 -
        net.kbX p.1 p.2 * (0 : ℝ) ^ (p.1 + 1) * y ^ p.2) := by
    refine Finset.sum_nonneg fun p hp => ?_
    have hpmem : p.1 + p.2 ≤ n - 1 := by
      rw [← mem_simplexFinset]; exact Finset.mem_of_mem_erase hp
    have hpow : (0 : ℝ) ^ (p.1 + 1) = 0 := zero_pow (Nat.succ_ne_zero p.1)
    rw [hpow]
    simp only [mul_zero, zero_mul, sub_zero]
    rcases Nat.eq_zero_or_pos p.1 with h0p | hposp
    · rw [h0p, pow_zero, mul_one]
      exact mul_nonneg (le_of_lt (net.kfX_pos 0 p.2 (by omega))) (pow_nonneg hy p.2)
    · rw [zero_pow (Nat.ne_of_gt hposp)]
      simp
  dsimp only
  linarith

lemma netQ_boundary_pos {n : ℕ} (hn : 1 ≤ n) (net : CrossStencilNetwork n) (x : ℝ) (hx : 0 ≤ x) :
    0 < netQ net x 0 := by
  unfold netQ
  have hmem : (0, 0) ∈ simplexFinset (n - 1) := by
    rw [mem_simplexFinset]; omega
  rw [← Finset.add_sum_erase _ _ hmem]
  have h0 : 0 < net.kfY 0 0 * x ^ 0 * (0 : ℝ) ^ 0 - net.kbY 0 0 * x ^ 0 * (0 : ℝ) ^ (0 + 1) := by
    simp only [pow_zero, mul_one, zero_add, pow_one, mul_zero, sub_zero]
    exact net.kfY_pos 0 0 (by omega)
  have hrest : 0 ≤ ∑ p ∈ (simplexFinset (n - 1)).erase (0, 0),
      (net.kfY p.1 p.2 * x ^ p.1 * (0 : ℝ) ^ p.2 -
        net.kbY p.1 p.2 * x ^ p.1 * (0 : ℝ) ^ (p.2 + 1)) := by
    refine Finset.sum_nonneg fun p hp => ?_
    have hpmem : p.1 + p.2 ≤ n - 1 := by
      rw [← mem_simplexFinset]; exact Finset.mem_of_mem_erase hp
    have hpow : (0 : ℝ) ^ (p.2 + 1) = 0 := zero_pow (Nat.succ_ne_zero p.2)
    rw [hpow]
    simp only [mul_zero, sub_zero]
    rcases Nat.eq_zero_or_pos p.2 with h0p | hposp
    · rw [h0p, pow_zero, mul_one]
      exact mul_nonneg (le_of_lt (net.kfY_pos p.1 0 (by omega))) (pow_nonneg hx p.1)
    · rw [zero_pow (Nat.ne_of_gt hposp)]
      simp
  dsimp only
  linarith

noncomputable def constructNetwork (n : ℕ) (hn : 1 ≤ n) (p q : ℕ → ℕ → ℝ)
    (hcs : IsCrossStencilCoeffs n p q) : CrossStencilNetwork n :=
  let kbX_fn : ℕ → ℕ → ℝ := fun i j =>
    if i + 1 + j = n then -p (i + 1) j else max (-p (i + 1) j) 0 + 1
  let kfX_fn : ℕ → ℕ → ℝ := fun i j =>
    if i = 0 then p 0 j else p i j + kbX_fn (i - 1) j
  let kbY_fn : ℕ → ℕ → ℝ := fun i j =>
    if i + (j + 1) = n then -q i (j + 1) else max (-q i (j + 1)) 0 + 1
  let kfY_fn : ℕ → ℕ → ℝ := fun i j =>
    if j = 0 then q i 0 else q i j + kbY_fn i (j - 1)
  { kfX := kfX_fn
    kbX := kbX_fn
    kfY := kfY_fn
    kbY := kbY_fn
    kfX_pos := by
      intro i j hij
      dsimp only [kfX_fn, kbX_fn]
      split_ifs with hi htop
      · exact hcs.2.1 j (by omega)
      · omega
      · have hle : -p i j ≤ max (-p i j) 0 := le_max_left _ _
        have hsub : i - 1 + 1 = i := by omega
        rw [hsub]
        linarith
    kbX_pos := by
      intro i j hij
      dsimp only [kbX_fn]
      split_ifs with htop
      · have hneg := hcs.2.2.1 (i + 1) j (by omega) htop
        linarith
      · have h0 : (0 : ℝ) ≤ max (-p (i + 1) j) 0 := le_max_right _ _
        linarith
    kfY_pos := by
      intro i j hij
      dsimp only [kfY_fn, kbY_fn]
      split_ifs with hj htop
      · exact hcs.2.2.2.2.1 i (by omega)
      · omega
      · have hle : -q i j ≤ max (-q i j) 0 := le_max_left _ _
        have hsub : j - 1 + 1 = j := by omega
        rw [hsub]
        linarith
    kbY_pos := by
      intro i j hij
      dsimp only [kbY_fn]
      split_ifs with htop
      · have hneg := hcs.2.2.2.2.2 i (j + 1) (by omega) htop
        linarith
      · have h0 : (0 : ℝ) ≤ max (-q i (j + 1)) 0 := le_max_right _ _
        linarith }

lemma exists_network_of_isCrossStencilCoeffs (n : ℕ) (hn : 1 ≤ n)
    (p q : ℕ → ℕ → ℝ) (hcs : IsCrossStencilCoeffs n p q) :
    ∃ net : CrossStencilNetwork n,
      (∀ x y, netP net x y = evalPoly n p x y) ∧
      (∀ x y, netQ net x y = evalPoly n q x y) := by
  refine ⟨constructNetwork n hn p q hcs, ?_, ?_⟩
  · intro x y
    rw [netP_eq_evalPoly_coeffP hn]
    unfold evalPoly
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [mem_simplexFinset] at hr
    congr 2
    unfold coeffP constructNetwork
    dsimp only
    rcases r with ⟨a, b⟩
    dsimp only at hr ⊢
    by_cases ha : a = 0
    · subst ha
      by_cases hb : b = n
      · subst hb
        rw [if_neg (by omega), if_neg (by omega)]
        simpa using hcs.1.symm
      · rw [if_pos (by omega), if_pos rfl, if_neg (by omega)]
        ring
    · have ha_sub : a - 1 + 1 = a := by omega
      by_cases htop : a + b = n
      · rw [if_neg (by omega), if_pos ⟨by omega, hr⟩, if_pos (by omega)]
        rw [ha_sub]
        ring
      · have h1 : a + b ≤ n - 1 := by omega
        have h2 : 1 ≤ a ∧ a + b ≤ n := ⟨by omega, hr⟩
        simp only [h1, ha, h2, and_self, ↓reduceIte]
        ring
  · intro x y
    rw [netQ_eq_evalPoly_coeffQ hn]
    unfold evalPoly
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [mem_simplexFinset] at hr
    congr 2
    unfold coeffQ constructNetwork
    dsimp only
    rcases r with ⟨a, b⟩
    dsimp only at hr ⊢
    by_cases hb : b = 0
    · subst hb
      by_cases ha : a = n
      · subst ha
        rw [if_neg (by omega), if_neg (by omega)]
        simpa using hcs.2.2.2.1.symm
      · rw [if_pos (by omega), if_pos rfl, if_neg (by omega)]
        ring
    · have hb_sub : b - 1 + 1 = b := by omega
      by_cases htop : a + b = n
      · rw [if_neg (by omega), if_pos ⟨by omega, hr⟩, if_pos (by omega)]
        rw [hb_sub]
        ring
      · have h1 : a + b ≤ n - 1 := by omega
        have h2 : 1 ≤ b ∧ a + b ≤ n := ⟨by omega, hr⟩
        simp only [h1, hb, h2, and_self, ↓reduceIte]
        ring

lemma part2_realizability :
    ∀ n, 1 ≤ n →
      (∀ net : CrossStencilNetwork n,
        (∃ p q : ℕ → ℕ → ℝ,
          IsCrossStencilCoeffs n p q ∧
          (∀ x y, netP net x y = evalPoly n p x y) ∧
          (∀ x y, netQ net x y = evalPoly n q x y)) ∧
        (∀ y, 0 ≤ y → 0 < netP net 0 y) ∧
        (∀ x, 0 ≤ x → 0 < netQ net x 0)) ∧
      (∀ p q : ℕ → ℕ → ℝ, IsCrossStencilCoeffs n p q →
        ∃ net : CrossStencilNetwork n,
          (∀ x y, netP net x y = evalPoly n p x y) ∧
          (∀ x y, netQ net x y = evalPoly n q x y)) := by
  intro n hn
  refine ⟨?_, exists_network_of_isCrossStencilCoeffs n hn⟩
  intro net
  exact ⟨⟨coeffP net, coeffQ net, isCrossStencilCoeffs_coeff hn net,
      netP_eq_evalPoly_coeffP hn net, netQ_eq_evalPoly_coeffQ hn net⟩,
    netP_boundary_pos hn net, netQ_boundary_pos hn net⟩

/-! ### Part 3: Explicit Degree-5 Isolated Algebraic Limit Cycle in `{x > 0, y > 0}` -/

def h5 (x y : ℝ) : ℝ :=
  5 * (x - 6) ^ 2 - 6 * (x - 6) * (y - 6) + 5 * (y - 6) ^ 2 - 16

def hx5 (x y : ℝ) : ℝ := 10 * (x - 6) - 6 * (y - 6)

def hy5 (x y : ℝ) : ℝ := 10 * (y - 6) - 6 * (x - 6)

def U5 (x y : ℝ) : ℝ :=
  2 * x ^ 3 + 3 * x ^ 2 * y + 2 * x * y ^ 2 + 8000 * x * hx5 x y - (y ^ 2 + 6 * y + 5)

def V5 (x y : ℝ) : ℝ :=
  2 * y ^ 3 + 3 * x * y ^ 2 + 2 * x ^ 2 * y + 8000 * y * hy5 x y - (x ^ 2 + 6 * x + 5)

def g5 (x y : ℝ) : ℝ :=
  U5 x y * hx5 x y + V5 x y * hy5 x y

def p5Coeffs : ℕ → ℕ → ℝ
  | 0, 0 => 616
  | 0, 1 => 658
  | 0, 2 => 9
  | 0, 3 => 6
  | 0, 4 => 5
  | 0, 5 => 0
  | 1, 0 => 24575874
  | 1, 1 => 1535826
  | 1, 2 => -192316
  | 1, 3 => 240042
  | 1, 4 => -10
  | 2, 0 => -14847975
  | 2, 1 => -384354
  | 2, 2 => -687875
  | 2, 3 => -3
  | 3, 0 => 2879744
  | 3, 1 => 720120
  | 3, 2 => -2
  | 4, 0 => -399952
  | 4, 1 => -3
  | 5, 0 => -10
  | _, _ => 0

def q5Coeffs : ℕ → ℕ → ℝ
  | 0, 0 => 664
  | 0, 1 => 24575886
  | 0, 2 => -14847975
  | 0, 3 => 2879744
  | 0, 4 => -399952
  | 0, 5 => -10
  | 1, 0 => 638
  | 1, 1 => 1535826
  | 1, 2 => -384354
  | 1, 3 => 720120
  | 1, 4 => -3
  | 2, 0 => 9
  | 2, 1 => -192316
  | 2, 2 => -687875
  | 2, 3 => -2
  | 3, 0 => 6
  | 3, 1 => 240042
  | 3, 2 => -3
  | 4, 0 => 5
  | 4, 1 => -10
  | 5, 0 => 0
  | _, _ => 0

lemma isCrossStencilCoeffs_pq5 : IsCrossStencilCoeffs 5 p5Coeffs q5Coeffs := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · intro b hb
    interval_cases b <;> norm_num [p5Coeffs]
  · intro a b ha hab
    have ha5 : a ≤ 5 := by omega
    interval_cases a
    · have hb : b = 4 := by omega
      subst hb; norm_num [p5Coeffs]
    · have hb : b = 3 := by omega
      subst hb; norm_num [p5Coeffs]
    · have hb : b = 2 := by omega
      subst hb; norm_num [p5Coeffs]
    · have hb : b = 1 := by omega
      subst hb; norm_num [p5Coeffs]
    · have hb : b = 0 := by omega
      subst hb; norm_num [p5Coeffs]
  · rfl
  · intro a ha
    interval_cases a <;> norm_num [q5Coeffs]
  · intro a b hb hab
    have hb5 : b ≤ 5 := by omega
    interval_cases b
    · have ha : a = 4 := by omega
      subst ha; norm_num [q5Coeffs]
    · have ha : a = 3 := by omega
      subst ha; norm_num [q5Coeffs]
    · have ha : a = 2 := by omega
      subst ha; norm_num [q5Coeffs]
    · have ha : a = 1 := by omega
      subst ha; norm_num [q5Coeffs]
    · have ha : a = 0 := by omega
      subst ha; norm_num [q5Coeffs]

lemma simplexFinset_five :
    simplexFinset 5 =
      {(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5),
       (1, 0), (1, 1), (1, 2), (1, 3), (1, 4),
       (2, 0), (2, 1), (2, 2), (2, 3),
       (3, 0), (3, 1), (3, 2),
       (4, 0), (4, 1),
       (5, 0)} := by
  decide

lemma evalPoly_p5_eq (x y : ℝ) :
    evalPoly 5 p5Coeffs x y = hy5 x y - U5 x y * h5 x y := by
  simp only [evalPoly, simplexFinset_five]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [p5Coeffs, hy5, U5, hx5, h5]
  ring

lemma evalPoly_q5_eq (x y : ℝ) :
    evalPoly 5 q5Coeffs x y = -hx5 x y - V5 x y * h5 x y := by
  simp only [evalPoly, simplexFinset_five]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [q5Coeffs, hx5, V5, hy5, h5]
  ring

lemma g5_pos_on_annulus (x y : ℝ) (habs : |h5 x y| < 8) : 0 < g5 x y := by
  set u := x - 6
  set v := y - 6
  have hh_eq : h5 x y = (u + v) ^ 2 + 4 * (u - v) ^ 2 - 16 := by
    unfold h5; dsimp only [u, v]; ring
  have hlo : 8 < (u + v) ^ 2 + 4 * (u - v) ^ 2 := by
    have := (abs_lt.mp habs).1; linarith
  have hhi : (u + v) ^ 2 + 4 * (u - v) ^ 2 < 24 := by
    have := (abs_lt.mp habs).2; linarith
  have huv_sum : (u + v) ^ 2 < 25 := by nlinarith [sq_nonneg (u - v)]
  have huv_diff : (u - v) ^ 2 < 9 := by nlinarith [sq_nonneg (u + v)]
  have huv_sum_bd : -5 < u + v ∧ u + v < 5 := by
    constructor <;> nlinarith
  have huv_diff_bd : -3 < u - v ∧ u - v < 3 := by
    constructor <;> nlinarith
  have hu_bd : -4 < u ∧ u < 4 := by constructor <;> linarith
  have hv_bd : -4 < v ∧ v < 4 := by constructor <;> linarith
  have hx_bd : 2 < x ∧ x < 10 := by constructor <;> linarith
  have hy_bd : 2 < y ∧ y < 10 := by constructor <;> linarith
  have hgrad_sq : 64 < hx5 x y ^ 2 + hy5 x y ^ 2 := by
    have hid : hx5 x y ^ 2 + hy5 x y ^ 2 = 8 * (u + v) ^ 2 + 128 * (u - v) ^ 2 := by
      unfold hx5 hy5; dsimp only [u, v]; ring
    nlinarith [sq_nonneg (u - v)]
  have hmain_pos : 128 < x * hx5 x y ^ 2 + y * hy5 x y ^ 2 := by
    nlinarith [sq_nonneg (hx5 x y), sq_nonneg (hy5 x y)]
  have hhx_abs : |hx5 x y| ≤ 64 := by
    rw [abs_le]
    have : hx5 x y = 10 * u - 6 * v := rfl
    constructor <;> linarith
  have hhy_abs : |hy5 x y| ≤ 64 := by
    rw [abs_le]
    have : hy5 x y = 10 * v - 6 * u := rfl
    constructor <;> linarith
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hx10 : x ≤ 10 := le_of_lt hx_bd.2
  have hy10 : y ≤ 10 := le_of_lt hy_bd.2
  have hx2 : x ^ 2 ≤ 100 := by
    calc x ^ 2 ≤ 10 ^ 2 := pow_le_pow_left₀ hx0 hx10 2
      _ = 100 := by norm_num
  have hy2 : y ^ 2 ≤ 100 := by
    calc y ^ 2 ≤ 10 ^ 2 := pow_le_pow_left₀ hy0 hy10 2
      _ = 100 := by norm_num
  have hx3 : x ^ 3 ≤ 1000 := by
    calc x ^ 3 ≤ 10 ^ 3 := pow_le_pow_left₀ hx0 hx10 3
      _ = 1000 := by norm_num
  have hy3 : y ^ 3 ≤ 1000 := by
    calc y ^ 3 ≤ 10 ^ 3 := pow_le_pow_left₀ hy0 hy10 3
      _ = 1000 := by norm_num
  have hx2y : x ^ 2 * y ≤ 1000 := by
    calc x ^ 2 * y ≤ 100 * 10 := mul_le_mul hx2 hy10 hy0 (by norm_num)
      _ = 1000 := by norm_num
  have hxy2 : x * y ^ 2 ≤ 1000 := by
    calc x * y ^ 2 ≤ 10 * 100 := mul_le_mul hx10 hy2 (sq_nonneg y) (by norm_num)
      _ = 1000 := by norm_num
  set A0 := 2 * x ^ 3 + 3 * x ^ 2 * y + 2 * x * y ^ 2 - (y ^ 2 + 6 * y + 5)
  set B0 := 2 * y ^ 3 + 3 * x * y ^ 2 + 2 * x ^ 2 * y - (x ^ 2 + 6 * x + 5)
  have hA0_abs : |A0| ≤ 7200 := by
    rw [abs_le]
    have hpos1 : 0 ≤ 2 * x ^ 3 + 3 * x ^ 2 * y + 2 * x * y ^ 2 := by positivity
    have hpos2 : 0 ≤ y ^ 2 + 6 * y + 5 := by positivity
    constructor <;> linarith
  have hB0_abs : |B0| ≤ 7200 := by
    rw [abs_le]
    have hpos1 : 0 ≤ 2 * y ^ 3 + 3 * x * y ^ 2 + 2 * x ^ 2 * y := by positivity
    have hpos2 : 0 ≤ x ^ 2 + 6 * x + 5 := by positivity
    constructor <;> linarith
  have hA0_prod : -460800 ≤ A0 * hx5 x y := by
    have := neg_abs_le (A0 * hx5 x y)
    rw [abs_mul] at this
    have hmul : |A0| * |hx5 x y| ≤ 7200 * 64 :=
      mul_le_mul hA0_abs hhx_abs (abs_nonneg _) (by norm_num)
    linarith
  have hB0_prod : -460800 ≤ B0 * hy5 x y := by
    have := neg_abs_le (B0 * hy5 x y)
    rw [abs_mul] at this
    have hmul : |B0| * |hy5 x y| ≤ 7200 * 64 :=
      mul_le_mul hB0_abs hhy_abs (abs_nonneg _) (by norm_num)
    linarith
  have hg_split : g5 x y = 8000 * (x * hx5 x y ^ 2 + y * hy5 x y ^ 2) +
      A0 * hx5 x y + B0 * hy5 x y := by
    unfold g5 U5 V5
    dsimp only [A0, B0]
    ring
  linarith

lemma antitone_periodic_const {φ : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hanti : Antitone φ) (hper : ∀ t, φ (t + T) = φ t) :
    ∀ t, φ t = φ 0 := by
  have hper_nat : ∀ n : ℕ, ∀ t : ℝ, φ (t + n * T) = φ t := by
    intro n
    induction n with
    | zero => intro t; simp
    | succ n ih =>
      intro t
      have harg : t + ((n + 1 : ℕ) : ℝ) * T = (t + n * T) + T := by push_cast; ring
      rw [harg, hper, ih]
  have hper_neg : ∀ n : ℕ, φ (-(n : ℝ) * T) = φ 0 := by
    intro n
    have h := hper_nat n (-(n : ℝ) * T)
    have h0 : -(n : ℝ) * T + (n : ℝ) * T = 0 := by ring
    rw [h0] at h
    exact h.symm
  intro t
  obtain ⟨n, hn⟩ := exists_nat_gt (|t| / T)
  have hnT : |t| < (n : ℝ) * T := (div_lt_iff₀ hT).mp hn
  have hle1 : -(n : ℝ) * T ≤ t := by linarith [(abs_lt.mp hnT).1]
  have hle2 : t ≤ (n : ℝ) * T := by linarith [(abs_lt.mp hnT).2]
  have h1 : φ ((n : ℝ) * T) ≤ φ t := hanti hle2
  have h2 : φ t ≤ φ (-(n : ℝ) * T) := hanti hle1
  have h3 : φ ((n : ℝ) * T) = φ 0 := by
    simpa using hper_nat n 0
  rw [h3] at h1
  rw [hper_neg n] at h2
  linarith

lemma part3_limit_cycle :
    ∃ (net : CrossStencilNetwork 5) (h : ℝ → ℝ → ℝ) (x y : ℝ → ℝ) (T : ℝ),
      0 < T ∧
      (∀ a b, h a b = 5 * (a - 6) ^ 2 - 6 * (a - 6) * (b - 6) + 5 * (b - 6) ^ 2 - 16) ∧
      (∀ t, 0 < x t ∧ 0 < y t) ∧
      (∀ t, x (t + T) = x t ∧ y (t + T) = y t) ∧
      (∃ t₁ t₂, x t₁ ≠ x t₂) ∧
      (∀ t, HasDerivAt x (netP net (x t) (y t)) t ∧ HasDerivAt y (netQ net (x t) (y t)) t) ∧
      (∀ t, h (x t) (y t) = 0) ∧
      (∀ (u v : ℝ → ℝ) (T' : ℝ), 0 < T' →
        (∀ t, u (t + T') = u t ∧ v (t + T') = v t) →
        (∀ t, HasDerivAt u (netP net (u t) (v t)) t ∧ HasDerivAt v (netQ net (u t) (v t)) t) →
        (∀ t, |h (u t) (v t)| < 8) →
        ∀ t, h (u t) (v t) = 0) := by
  obtain ⟨net, hP, hQ⟩ := exists_network_of_isCrossStencilCoeffs 5 (by norm_num) p5Coeffs q5Coeffs
    isCrossStencilCoeffs_pq5
  let x : ℝ → ℝ := fun t => 6 + 2 * Real.cos (8 * t) + Real.sin (8 * t)
  let y : ℝ → ℝ := fun t => 6 + 2 * Real.cos (8 * t) - Real.sin (8 * t)
  refine ⟨net, h5, x, y, Real.pi / 4, by positivity, fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Positivity in `{x > 0, y > 0}`
    intro t
    have hc := Real.neg_one_le_cos (8 * t)
    have hs1 := Real.neg_one_le_sin (8 * t)
    have hs2 := Real.sin_le_one (8 * t)
    constructor <;> dsimp only [x, y] <;> linarith
  · -- Periodicity with `T = π / 4`
    intro t
    have harg : 8 * (t + Real.pi / 4) = 8 * t + 2 * Real.pi := by ring
    dsimp only [x, y]
    rw [harg, Real.cos_add_two_pi, Real.sin_add_two_pi]
    exact ⟨rfl, rfl⟩
  · -- Non-constancy
    refine ⟨0, Real.pi / 8, ?_⟩
    dsimp only [x]
    have h1 : 8 * (0 : ℝ) = 0 := by ring
    have h2 : 8 * (Real.pi / 8) = Real.pi := by ring
    rw [h1, h2, Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi]
    norm_num
  · -- Exact mass-action ODE solution
    intro t
    have h8 : HasDerivAt (fun s : ℝ => 8 * s) 8 t := by
      simpa using (hasDerivAt_id t).const_mul (8 : ℝ)
    have hcos : HasDerivAt (fun s => Real.cos (8 * s)) (-Real.sin (8 * t) * 8) t :=
      (Real.hasDerivAt_cos (8 * t)).comp t h8
    have hsin : HasDerivAt (fun s => Real.sin (8 * s)) (Real.cos (8 * t) * 8) t :=
      (Real.hasDerivAt_sin (8 * t)).comp t h8
    have hh0 : h5 (x t) (y t) = 0 := by
      unfold h5
      dsimp only [x, y]
      have htrig := Real.cos_sq_add_sin_sq (8 * t)
      nlinarith
    constructor
    · have hdx : HasDerivAt x (0 + 2 * (-Real.sin (8 * t) * 8) + Real.cos (8 * t) * 8) t :=
        ((hasDerivAt_const t (6 : ℝ)).add (hcos.const_mul 2)).add hsin
      have hval : 0 + 2 * (-Real.sin (8 * t) * 8) + Real.cos (8 * t) * 8 = netP net (x t) (y t) := by
        rw [hP, evalPoly_p5_eq, hh0, mul_zero, sub_zero]
        unfold hy5
        dsimp only [x, y]
        ring
      rwa [hval] at hdx
    · have hdy : HasDerivAt y (0 + 2 * (-Real.sin (8 * t) * 8) - Real.cos (8 * t) * 8) t :=
        ((hasDerivAt_const t (6 : ℝ)).add (hcos.const_mul 2)).sub hsin
      have hval : 0 + 2 * (-Real.sin (8 * t) * 8) - Real.cos (8 * t) * 8 = netQ net (x t) (y t) := by
        rw [hQ, evalPoly_q5_eq, hh0, mul_zero, sub_zero]
        unfold hx5
        dsimp only [x, y]
        ring
      rwa [hval] at hdy
  · -- Algebraic invariance `h(x(t), y(t)) = 0`
    intro t
    unfold h5
    dsimp only [x, y]
    have htrig := Real.cos_sq_add_sin_sq (8 * t)
    nlinarith
  · -- Strict annular isolation among all periodic solutions
    intro u v T' hT' hper hode hann
    let ψ : ℝ → ℝ := fun t => h5 (u t) (v t)
    let φ : ℝ → ℝ := fun t => (ψ t) ^ 2
    have hderiv_ψ : ∀ t, HasDerivAt ψ (-g5 (u t) (v t) * ψ t) t := by
      intro t
      have hdu := (hode t).1
      have hdv := (hode t).2
      have hdu6 : HasDerivAt (fun s => u s - 6) (netP net (u t) (v t)) t := by
        simpa using hdu.sub_const (6 : ℝ)
      have hdv6 : HasDerivAt (fun s => v s - 6) (netQ net (u t) (v t)) t := by
        simpa using hdv.sub_const (6 : ℝ)
      have h1 : HasDerivAt (fun s => 5 * (u s - 6) ^ 2)
          (5 * (2 * (u t - 6) ^ (2 - 1) * netP net (u t) (v t))) t :=
        (hdu6.pow 2).const_mul 5
      have h2 : HasDerivAt (fun s => 6 * (u s - 6) * (v s - 6))
          (6 * netP net (u t) (v t) * (v t - 6) + 6 * (u t - 6) * netQ net (u t) (v t)) t :=
        (hdu6.const_mul 6).mul hdv6
      have h3 : HasDerivAt (fun s => 5 * (v s - 6) ^ 2)
          (5 * (2 * (v t - 6) ^ (2 - 1) * netQ net (u t) (v t))) t :=
        (hdv6.pow 2).const_mul 5
      have hψ_raw : HasDerivAt ψ
          (5 * (2 * (u t - 6) ^ (2 - 1) * netP net (u t) (v t)) -
            (6 * netP net (u t) (v t) * (v t - 6) + 6 * (u t - 6) * netQ net (u t) (v t)) +
            5 * (2 * (v t - 6) ^ (2 - 1) * netQ net (u t) (v t))) t :=
        ((h1.sub h2).add h3).sub_const 16
      have hlie :
          5 * (2 * (u t - 6) ^ (2 - 1) * netP net (u t) (v t)) -
            (6 * netP net (u t) (v t) * (v t - 6) + 6 * (u t - 6) * netQ net (u t) (v t)) +
            5 * (2 * (v t - 6) ^ (2 - 1) * netQ net (u t) (v t)) =
          -g5 (u t) (v t) * ψ t := by
        rw [hP, hQ, evalPoly_p5_eq, evalPoly_q5_eq]
        dsimp only [ψ]
        unfold g5 hx5 hy5
        ring
      rwa [hlie] at hψ_raw
    have hderiv_φ : ∀ t, HasDerivAt φ (-2 * g5 (u t) (v t) * φ t) t := by
      intro t
      have h : HasDerivAt φ (↑2 * (ψ t) ^ (2 - 1) * (-g5 (u t) (v t) * ψ t)) t :=
        (hderiv_ψ t).pow 2
      have heq : ↑2 * (ψ t) ^ (2 - 1) * (-g5 (u t) (v t) * ψ t) =
          -2 * g5 (u t) (v t) * φ t := by
        dsimp only [φ]
        push_cast
        ring
      rwa [heq] at h
    have hanti : Antitone φ := by
      refine antitone_of_deriv_nonpos (fun t => (hderiv_φ t).differentiableAt) ?_
      intro t
      rw [(hderiv_φ t).deriv]
      have hg : 0 < g5 (u t) (v t) := g5_pos_on_annulus (u t) (v t) (hann t)
      have hφ : 0 ≤ φ t := sq_nonneg (ψ t)
      nlinarith
    have hper_φ : ∀ t, φ (t + T') = φ t := by
      intro t
      dsimp only [φ, ψ]
      rw [(hper t).1, (hper t).2]
    have hconst : ∀ t, φ t = φ 0 := antitone_periodic_const hT' hanti hper_φ
    intro t
    have hzero_deriv : HasDerivAt φ 0 t := by
      have hc : HasDerivAt (fun _ : ℝ => φ 0) 0 t := hasDerivAt_const t (φ 0)
      have hfun : (fun _ : ℝ => φ 0) = φ := funext (fun s => (hconst s).symm)
      rwa [hfun] at hc
    have heq0 : -2 * g5 (u t) (v t) * φ t = 0 := (hderiv_φ t).unique hzero_deriv
    have hg : 0 < g5 (u t) (v t) := g5_pos_on_annulus (u t) (v t) (hann t)
    have hφ0 : φ t = 0 := by nlinarith
    exact sq_eq_zero_iff.mp hφ0

theorem main_proof :
    ((harnackM 1 = 0 ∧ harnackM 2 = 1 ∧ harnackM 3 = 1 ∧ harnackM 4 = 4) ∧
      (∀ n, 1 ≤ n → 2 * harnackM n = (n - 1) * (n - 2) + if Even n then 2 else 0) ∧
      (∀ n m, 1 ≤ n → n ≤ m → harnackM n ≤ harnackM m) ∧
      (∀ n, 3 ≤ n → harnackM n < harnackM (n + 1))) ∧
    (∀ n, 1 ≤ n →
      (∀ net : CrossStencilNetwork n,
        (∃ p q : ℕ → ℕ → ℝ,
          IsCrossStencilCoeffs n p q ∧
          (∀ x y, netP net x y = evalPoly n p x y) ∧
          (∀ x y, netQ net x y = evalPoly n q x y)) ∧
        (∀ y, 0 ≤ y → 0 < netP net 0 y) ∧
        (∀ x, 0 ≤ x → 0 < netQ net x 0)) ∧
      (∀ p q : ℕ → ℕ → ℝ, IsCrossStencilCoeffs n p q →
        ∃ net : CrossStencilNetwork n,
          (∀ x y, netP net x y = evalPoly n p x y) ∧
          (∀ x y, netQ net x y = evalPoly n q x y))) ∧
    (∃ (net : CrossStencilNetwork 5) (h : ℝ → ℝ → ℝ) (x y : ℝ → ℝ) (T : ℝ),
      0 < T ∧
      (∀ a b, h a b = 5 * (a - 6) ^ 2 - 6 * (a - 6) * (b - 6) + 5 * (b - 6) ^ 2 - 16) ∧
      (∀ t, 0 < x t ∧ 0 < y t) ∧
      (∀ t, x (t + T) = x t ∧ y (t + T) = y t) ∧
      (∃ t₁ t₂, x t₁ ≠ x t₂) ∧
      (∀ t, HasDerivAt x (netP net (x t) (y t)) t ∧ HasDerivAt y (netQ net (x t) (y t)) t) ∧
      (∀ t, h (x t) (y t) = 0) ∧
      (∀ (u v : ℝ → ℝ) (T' : ℝ), 0 < T' →
        (∀ t, u (t + T') = u t ∧ v (t + T') = v t) →
        (∀ t, HasDerivAt u (netP net (u t) (v t)) t ∧ HasDerivAt v (netQ net (u t) (v t)) t) →
        (∀ t, |h (u t) (v t)| < 8) →
        ∀ t, h (u t) (v t) = 0)) :=
  ⟨part1_harnack, part2_realizability, part3_limit_cycle⟩

end OMA.S_algebraic_limit_cycles_reversible_networks

theorem OMA.solution :
    type_of% @OMA.S_algebraic_limit_cycles_reversible_networks.main :=
  OMA.S_algebraic_limit_cycles_reversible_networks.main_proof
