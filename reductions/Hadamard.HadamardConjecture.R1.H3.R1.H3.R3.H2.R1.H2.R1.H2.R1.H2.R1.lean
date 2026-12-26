import OMAReductions.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R3_H2_R1_H2_R1_H2_R1

-- Reduction Hadamard.HadamardConjecture.R1.H3.R1.H3.R3.H2.R1.H2.R1.H2.R1.H2.R1 of step Hadamard.HadamardConjecture.R1.H3.R1.H3.R3.H2.R1.H2.R1.H2.R1.H2
-- Credit: @oskarssarns

namespace OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R3_H2_R1_H2_R1_H2_R1_H2_R1

/- Factor constructions for the composite indices in the punctured-code
problem. The only necessary inputs are a cyclic T-sequence and a
Williamson quadruple. In particular we use periodic cancellation, so
there is no coprimality assumption and no need to test individual rows
of the final matrix. An elementary Golay recursion supplies unbounded T
lengths. The two tables also yield 6305 distinct products.

The numeric witnesses are from Hadamard Matrix Explorer v78. The kernel
checks every symmetry and every cyclic correlation below. The masks use
the least significant bit for the first position. -/
-- Source: https://math74.com/Hadamard/Data/T-sequences.txt
-- Source: https://math74.com/Hadamard/Data/Williamson.txt
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/355355
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/370444
-- Related list formulation of the Cooper-Wallis construction
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ff9d8c375407f31a7f73bfcb738b4f2a47116d3c/reductions/oeis-a007299.R1.H1.R1.lean#L506-L734 (via LTS Wiki)

open Matrix Finset
open scoped Matrix
open OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R3_H2_R1_H2_R1_H2_R1
/- Multiples of 3 allow either factor of length 3, so that a single
new sequence of the complementary length will suffice on that branch. -/
def H1 : Prop :=
  ∀ k : ℕ, 500 ≤ k → ¬ k.Prime →
    ¬ IsPrimePow (4 * k - 1) → ¬ IsPrimePow (2 * k - 1) →
    (¬ ∃ q : ℕ, IsPrimePow q ∧ IsPrimePow (q + 2) ∧ q % 4 = 1 ∧ 4 * k = (q + 1) ^ 2) →
    (¬ ∃ q t : ℕ, IsPrimePow q ∧ q % 4 = 3 ∧ 4 * k = q ^ t * (q + 1)) →
    (¬ ∃ q : ℕ, IsPrimePow q ∧ Odd q ∧
      (Nat.Prime (q ^ 2 + q + 1) ∨ IsPrimePow (2 * (q ^ 2 + q + 1) + 1)) ∧ k = q ^ 2 + q + 1) →
    (¬ ∃ m : ℕ, ¬ 8 ∣ m ∧ 4 * k = 2 * (5 * 9 ^ m + 1)) → k ≠ 643 →
    k % 4 = 3 → 3 ∣ k →
    ¬ (∃ t w : ℕ, k = t*w ∧
      (t ∈ ({3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31,
        33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61,
        63, 65, 67, 69, 71, 73, 75, 77, 79, 81, 83, 85, 87, 89, 91,
        93, 95, 99, 101, 105, 107, 111, 113, 115, 117, 119, 123, 125, 129, 131,
        133, 135, 137, 141, 143, 145, 147, 153, 155, 159, 161, 165, 169, 171, 175,
        177, 183, 185, 189, 195, 209, 257, 401, 513, 641, 1281, 1353, 1601, 2049, 2081} : Finset ℕ) ∨ ∃ r : ℕ, t = 2^(r+1) + 1) ∧
      w ∈ ({3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31,
        33, 37, 39, 41, 43, 45, 49, 51, 55, 57, 61, 63, 69, 75, 79,
        85, 87, 91, 97, 99, 115, 117, 121, 129, 135, 139, 141, 145, 147, 157,
        159, 169, 175, 177, 181, 187, 195, 199, 205, 225, 229, 231, 255, 261, 265,
        285, 289, 297, 301, 307, 309, 313, 327, 331, 337, 339, 355, 365, 367, 379,
        381, 405, 415, 441, 469, 481, 499, 505, 531, 549, 559, 591, 615, 619, 645,
        649, 651, 661, 717, 727, 741, 745, 801, 805, 807, 811} : Finset ℕ)) →
    ∃ c : Fin (4 * k - 1) → Fin (4 * k - 1) → Bool,
      ∀ i j, i ≠ j → 2 * k ≤ (Finset.univ.filter fun x => c i x ≠ c j x).card

def H2 : Prop :=
  ∀ k : ℕ, 500 ≤ k → ¬ k.Prime →
    ¬ IsPrimePow (4 * k - 1) → ¬ IsPrimePow (2 * k - 1) →
    (¬ ∃ q : ℕ, IsPrimePow q ∧ IsPrimePow (q + 2) ∧ q % 4 = 1 ∧ 4 * k = (q + 1) ^ 2) →
    (¬ ∃ q t : ℕ, IsPrimePow q ∧ q % 4 = 3 ∧ 4 * k = q ^ t * (q + 1)) →
    (¬ ∃ q : ℕ, IsPrimePow q ∧ Odd q ∧
      (Nat.Prime (q ^ 2 + q + 1) ∨ IsPrimePow (2 * (q ^ 2 + q + 1) + 1)) ∧ k = q ^ 2 + q + 1) →
    (¬ ∃ m : ℕ, ¬ 8 ∣ m ∧ 4 * k = 2 * (5 * 9 ^ m + 1)) → k ≠ 643 →
    k % 4 = 3 → ¬ 3 ∣ k →
    ¬ (∃ t w : ℕ, k = t*w ∧
      (t ∈ ({3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31,
        33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61,
        63, 65, 67, 69, 71, 73, 75, 77, 79, 81, 83, 85, 87, 89, 91,
        93, 95, 99, 101, 105, 107, 111, 113, 115, 117, 119, 123, 125, 129, 131,
        133, 135, 137, 141, 143, 145, 147, 153, 155, 159, 161, 165, 169, 171, 175,
        177, 183, 185, 189, 195, 209, 257, 401, 513, 641, 1281, 1353, 1601, 2049, 2081} : Finset ℕ) ∨ ∃ r : ℕ, t = 2^(r+1) + 1) ∧
      w ∈ ({3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31,
        33, 37, 39, 41, 43, 45, 49, 51, 55, 57, 61, 63, 69, 75, 79,
        85, 87, 91, 97, 99, 115, 117, 121, 129, 135, 139, 141, 145, 147, 157,
        159, 169, 175, 177, 181, 187, 195, 199, 205, 225, 229, 231, 255, 261, 265,
        285, 289, 297, 301, 307, 309, 313, 327, 331, 337, 339, 355, 365, 367, 379,
        381, 405, 415, 441, 469, 481, 499, 505, 531, 549, 559, 591, 615, 619, 645,
        649, 651, 661, 717, 727, 741, 745, 801, 805, 807, 811} : Finset ℕ)) →
    ∃ c : Fin (4 * k - 1) → Fin (4 * k - 1) → Bool,
      ∀ i j, i ≠ j → 2 * k ≤ (Finset.univ.filter fun x => c i x ≠ c j x).card

/- A T-sequence is stored by its active index a and sign v at every
position. The four signed permutations below are left multiplication
by a quaternion. Symmetry of W makes distinct columns cancel at every
shift. This construction also works for factors with a common divisor. -/
set_option maxHeartbeats 1500000 in
theorem combine {t w : ℕ} [NeZero t] [NeZero w]
    (ht : ∃ (a : Fin t → Fin 4) (v : Fin t → ℤ),
      (∀ x, v x = 1 ∨ v x = -1) ∧
      ∀ s : Fin t, s ≠ 0 →
        (∑ x, if a x = a (x+s) then v x * v (x+s) else 0) = 0)
    (hw : ∃ W : Fin 4 → Fin w → ℤ,
      (∀ i x, W i x = 1 ∨ W i x = -1) ∧ (∀ i x, W i (-x) = W i x) ∧
      ∀ s : Fin w, s ≠ 0 → (∑ i, ∑ x, W i x * W i (x+s)) = 0) :
    ∃ M, Hadamard.IsHadamard' (n := 4 * (t * w)) M := by
  obtain ⟨a, v, sv, cancel⟩ := ht
  obtain ⟨W, sw, sym, ac⟩ := hw
  let L : Fin 4 → Fin 4 → Fin w → ℤ :=
    ![![W 0, -W 1, -W 2, -W 3],
      ![W 1, W 0, -W 3, W 2],
      ![W 2, W 3, W 0, -W 1],
      ![W 3, -W 2, W 1, W 0]]
  have cross (i j : Fin 4) (d : Fin w) :
      ∑ y, W j y * W i (y+d) = ∑ y, W i y * W j (y+d) := by
    refine Fintype.sum_equiv ((Equiv.addRight d).trans (Equiv.neg _)) _ _ (fun y => ?_)
    simp only [Equiv.trans_apply, Equiv.coe_addRight, Equiv.neg_apply,
      show ∀ y : Fin w, -(y+d) + d = -y by intro y; abel, sym]
    ring
  have prod (i j : Fin 4) (d : Fin w) :
      (∑ k, ∑ y, L k i y * L k j (y+d)) =
      if i = j then (∑ k, ∑ y, W k y * W k (y+d)) else 0 := by
    simp only [Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;>
      simp only [L, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Pi.neg_apply,
        neg_mul, mul_neg, neg_neg, sum_neg_distrib, Fin.reduceEq, ↓reduceIte] <;>
      (try simp only [cross 0 1, cross 0 2, cross 0 3, cross 1 2, cross 1 3, cross 2 3]) <;> ring
  let F (i : Fin 4) (z : Fin t × Fin w) := v z.1 * L i (a z.1) z.2
  have sign (i z) : F i z = 1 ∨ F i z = -1 := by
    obtain ⟨x,y⟩ := z
    have hs (r l : Fin 4) : L r l y = 1 ∨ L r l y = -1 := by
      have h₀ := sw 0 y
      have h₁ := sw 1 y
      have h₂ := sw 2 y
      have h₃ := sw 3 y
      fin_cases r <;> fin_cases l <;> simp [L] <;> omega
    change v x * L i (a x) y = 1 ∨ v x * L i (a x) y = -1
    rcases sv x with h | h <;> rcases hs i (a x) with g | g <;> simp [h,g]
  have zero (s : Fin t × Fin w) (hs : s ≠ 0) :
      (∑ i, ∑ z, F i z * F i (z + s)) = 0 := by
    obtain ⟨u,d⟩ := s
    simp only [Fintype.sum_prod_type, Prod.mk_add_mk, F]
    rw [Finset.sum_comm]
    have aux (x : Fin t) :
        (∑ i, ∑ y, v x * L i (a x) y * (v (x+u) * L i (a (x+u)) (y+d))) =
          (if a x = a (x+u) then v x * v (x+u) else 0) *
          (∑ k, ∑ y, W k y * W k (y+d)) := by
      simp only [mul_mul_mul_comm (v x) _ (v (x+u)), ← mul_sum, prod]
      split <;> simp
    simp only [aux, ← sum_mul]
    by_cases h : u = 0
    · have hd : d ≠ 0 := fun h' => hs (Prod.ext h h')
      rw [ac d hd, mul_zero]
    · rw [cancel u h, zero_mul]
  have card : Fintype.card (Fin t × Fin w) = t * w := by simp
  rw [← card, ← Nat.add_zero (Fintype.card _)]
  refine four_blocks false (F 0) (F 1) (F 2) (F 3)
    (fun z => ⟨sign 0 z, sign 1 z, sign 2 z, sign 3 z⟩) ?_ (by simp)
  intro s hs
  simpa only [Fin.sum_univ_four, Bool.false_eq_true, if_false] using zero s hs

/- The two sums in a Golay pair add to zero at each nonzero displacement.
Quantifying over all weights F lets us specialize to cyclic shifts later,
without having to reindex sums over truncated intervals. -/
theorem golay (r : ℕ) : ∃ a b : Fin (2^r) → ℤ,
    (∀ i, (a i = 1 ∨ a i = -1) ∧ (b i = 1 ∨ b i = -1)) ∧ ∀ F : ℤ → ℤ,
    (∑ i, ∑ j, (a i * a j + b i * b j) * F ((i.val : ℤ) - j.val)) =
      2 * (2:ℤ)^r * F 0 := by
  induction r with
  | zero =>
    refine ⟨fun _ => 1, fun _ => 1, by simp, ?_⟩
    intro F
    simp
  | succ r ih =>
    obtain ⟨a, b, pm, h⟩ := ih
    rw [pow_succ (2:ℕ), Nat.mul_two]
    let c : Fin (2^r + 2^r) → ℤ := Fin.addCases (motive := fun _ => ℤ) a b
    let d : Fin (2^r + 2^r) → ℤ := Fin.addCases (motive := fun _ => ℤ) a (-b)
    refine ⟨c, d, ?_, ?_⟩
    · intro i
      cases i using Fin.addCases with
      | left i => simp [c, d, (pm i).1]
      | right i =>
        simp only [c, d, Fin.addCases_right, Pi.neg_apply]
        rcases (pm i).2 with hi | hi <;> simp [hi]
    · intro F
      simp only [c, d, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, Pi.neg_apply,
        Fin.val_castAdd, Fin.val_natAdd, Nat.cast_add, add_sub_add_left_eq_sub, neg_mul,
        mul_neg, neg_neg, add_neg_cancel, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
      have h' := h F
      simp only [add_mul, sum_add_distrib] at h' ⊢
      rw [pow_succ]
      linear_combination 2 * h'

/- Put the two sequences on disjoint intervals and use a third
label for the last position. -/
theorem pair_T {g : ℕ} (a b : Fin g → ℤ)
    (pm : ∀ i, (a i = 1 ∨ a i = -1) ∧ (b i = 1 ∨ b i = -1))
    (h : ∀ F : ℤ → ℤ, F 0 = 0 →
      (∑ i, ∑ j, (a i * a j + b i * b j) * F ((i.val : ℤ) - j.val)) = 0) :
    ∃ (a : Fin (g + g + 1) → Fin 4) (v : Fin (g + g + 1) → ℤ),
      (∀ x, v x = 1 ∨ v x = -1) ∧
      ∀ s : Fin (g + g + 1), s ≠ 0 →
        (∑ x, if a x = a (x+s) then v x * v (x+s) else 0) = 0 := by
  let lab : Fin (g + g + 1) → Fin 4 := Fin.addCases (motive := fun _ => Fin 4)
      (Fin.addCases (motive := fun _ => Fin 4) (fun _ : Fin g => 0) (fun _ : Fin g => 1))
      (fun _ : Fin 1 => 2)
  let v : Fin (g + g + 1) → ℤ := Fin.addCases (motive := fun _ => ℤ)
      (Fin.addCases (motive := fun _ => ℤ) a b) (fun _ : Fin 1 => 1)
  refine ⟨lab, v, ?_, ?_⟩
  · intro x
    cases x using Fin.addCases with
    | left i =>
      cases i using Fin.addCases with
      | left i => simpa [v] using (pm i).1
      | right i => simpa only [v, Fin.addCases_left, Fin.addCases_right] using (pm i).2
    | right i => simp [v]
  intro d hd
  let F (z : ℤ) : ℤ := if z = -(d.val:ℤ) ∨ z = ((g + g + 1:ℕ):ℤ) - d.val then 1 else 0
  have Fzero : F 0 = 0 := by
    have := Fin.val_ne_zero_iff.mpr hd
    unfold F
    split <;> omega
  have delta (x y : Fin (g + g + 1)) :
      F ((x.val : ℤ) - y.val) = if x+d = y then 1 else 0 := by
    unfold F
    simp only [Fin.ext_iff, Fin.val_add_eq_ite]
    split_ifs <;> omega
  have transform (x : Fin (g + g + 1)) :
      (if lab x = lab (x+d) then v x * v (x+d) else 0) =
      ∑ y, (if lab x = lab y then v x * v y else 0) * F ((x.val : ℤ) - y.val) := by
    simp only [delta, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]
  rw [sum_congr rfl (fun x _ => transform x)]
  simp only [Fin.sum_univ_add, lab, v, Fin.addCases_left, Fin.addCases_right,
    Fin.val_castAdd, Fin.val_natAdd, Nat.cast_add, add_sub_add_left_eq_sub,
    Fin.reduceEq, ↓reduceIte, Fin.sum_univ_one, Fzero, sub_self, mul_zero,
    zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  have h' := h F Fzero
  simp only [add_mul, sum_add_distrib] at h'
  exact h'

section Packing

variable {n : ℕ} (B : ℤ)

/-- Reduction modulo B^n - 1 makes the exponents cyclic. -/
theorem cyclic_pow (x y : Fin n) :
    B ^ x.val * B ^ y.val ≡ B ^ (x + y).val [ZMOD B ^ n - 1] := by
  rw [← pow_add, Fin.val_add]
  by_cases h : x.val + y.val < n
  · rw [Nat.mod_eq_of_lt h]
  rw [Nat.mod_eq_sub_mod (by omega : n ≤ x.val + y.val),
    Nat.mod_eq_of_lt (by omega : x.val + y.val - n < n)]
  have step : B ^ n ≡ 1 [ZMOD B ^ n - 1] := by
    symm
    rw [Int.modEq_iff_dvd]
  have z := step.mul_right (B ^ (x.val + y.val - n))
  rwa [← pow_add, one_mul, show n + (x.val + y.val - n) = x.val + y.val by omega] at z

/-- All the cyclic correlations of a sequence occur in one product. -/
theorem cyclic_product [NeZero n] (f : Fin n → ℤ) :
    (∑ x, f x * B ^ (-x).val) * (∑ y, f y * B ^ y.val) ≡
      ∑ s, (∑ x, f x * f (x + s)) * B ^ s.val [ZMOD B ^ n - 1] := by
  simp only [sum_mul]
  rw [Finset.sum_comm (f := fun s x : Fin n => f x * f (x + s) * B ^ s.val)]
  apply Int.ModEq.sum
  intro x _
  rw [mul_sum, ← Equiv.sum_comp (Equiv.addLeft x)]
  apply Int.ModEq.sum
  intro s _
  rw [Equiv.coe_addLeft, mul_mul_mul_comm]
  have h := (cyclic_pow B (-x) (x + s)).mul_left (f x * f (x + s))
  rwa [neg_add_cancel_left] at h

/-- If the digit magnitudes are strictly below B-1, no nonzero signed
digit vector can represent zero modulo B^n - 1. Rotate each digit into
the units place and use the geometric sum to exclude wraparound. -/
theorem cyclic_unique [NeZero n] (hB : 2 ≤ B) (a : Fin n → ℤ)
    (bound : ∀ i, |a i| ≤ B - 2)
    (zero : (∑ x, a x * B ^ x.val) ≡ 0 [ZMOD B ^ n - 1]) (d : Fin n) :
    a d = 0 := by
  have rot : (∑ x, a (d + x) * B ^ x.val) ≡ 0 [ZMOD B ^ n - 1] := by
    have z := zero.mul_right (B ^ (-d).val)
    rw [zero_mul, sum_mul, ← Equiv.sum_comp (Equiv.addLeft d)] at z
    refine Int.ModEq.trans ?_ z
    apply Int.ModEq.sum
    intro x _
    rw [Equiv.coe_addLeft, mul_assoc]
    have h := (cyclic_pow B (d + x) (-d)).mul_left (a (d + x))
    rw [show d + x + -d = x by abel] at h
    exact h.symm
  have nonneg : 0 ≤ B := by omega
  have strict : |∑ x, a (d + x) * B ^ x.val| < B ^ n - 1 := by
    calc
      _ ≤ ∑ x, |a (d + x) * B ^ x.val| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ x : Fin n, B ^ x.val * (B - 2) := by
        refine sum_le_sum fun x _ => ?_
        rw [abs_mul, abs_of_nonneg (pow_nonneg nonneg _), mul_comm]
        exact mul_le_mul_of_nonneg_left (bound _) (pow_nonneg nonneg _)
      _ = (∑ i ∈ range n, B ^ i) * (B - 2) := by
        rw [← sum_mul, Fin.sum_univ_eq_sum_range (fun i => B ^ i)]
      _ < (∑ i ∈ range n, B ^ i) * (B - 1) :=
        mul_lt_mul_of_pos_left (by omega) (geom_sum_pos nonneg (NeZero.ne n))
      _ = _ := geom_sum_mul _ _
  have van := Int.eq_zero_of_abs_lt_dvd (Int.modEq_zero_iff_dvd.mp rot) strict
  have tail : B ∣ ∑ x ∈ univ.erase (0 : Fin n), a (d + x) * B ^ x.val := by
    refine dvd_sum fun x hx => dvd_mul_of_dvd_right (dvd_pow_self _ ?_) _
    exact Fin.val_ne_zero_iff.mpr (mem_erase.mp hx).1
  rw [← sum_erase_add _ _ (mem_univ (0 : Fin n)), add_zero, Fin.val_zero,
    pow_zero, mul_one] at van
  have div : B ∣ a d := by
    rw [show a d = -(∑ x ∈ univ.erase (0 : Fin n), a (d + x) * B ^ x.val) by linarith]
    exact dvd_neg.mpr tail
  exact Int.eq_zero_of_abs_lt_dvd div (by have := bound d; omega)

/-- Certify all shifts together by packing a signed sequence and its reversal.
The size condition ensures that the difference of two coefficients fits. -/
theorem packed_correlations [NeZero n] (size : 8 * (n : ℤ) + 2 ≤ B)
    (f : Fin 4 → Fin n → ℤ) (pm : ∀ i x, |f i x| ≤ 1)
    (t : Fin n → ℤ) (small : ∀ s, |t s| ≤ 4 * (n : ℤ))
    (test : (∑ i, (∑ x, f i x * B ^ (-x).val) * (∑ x, f i x * B ^ x.val)) %
      (B ^ n - 1) = (∑ s, t s * B ^ s.val) % (B ^ n - 1)) (s : Fin n) :
    (∑ i, ∑ x, f i x * f i (x + s)) = t s := by
  let c (u : Fin n) := ∑ i, ∑ x, f i x * f i (x + u)
  have hc (u : Fin n) : |c u| ≤ 4 * (n : ℤ) := by
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    calc
      _ ≤ ∑ _ : Fin 4, ∑ _ : Fin n, (1 : ℤ) := by
        refine sum_le_sum fun i _ => le_trans (abs_sum_le_sum_abs _ _) ?_
        refine sum_le_sum fun x _ => ?_
        rw [abs_mul]
        exact mul_le_one₀ (pm i x) (abs_nonneg _) (pm i (x + u))
      _ = _ := by simp
  have cmp : (∑ u, c u * B ^ u.val) ≡ ∑ u, t u * B ^ u.val [ZMOD B ^ n - 1] := by
    have eq (u : Fin n) : c u * B ^ u.val =
        ∑ i, (∑ x, f i x * f i (x + u)) * B ^ u.val := sum_mul _ _ _
    simp only [eq]
    rw [Finset.sum_comm]
    exact (Int.ModEq.sum (fun i _ => cyclic_product B (f i))).symm.trans test
  apply sub_eq_zero.mp
  refine cyclic_unique B (by omega) (fun u => c u - t u) ?_ ?_ s
  · intro u
    refine le_trans (abs_sub _ _) ?_
    have ht := small u
    have hd := hc u
    omega
  · simp only [sub_mul, sum_sub_distrib]
    simpa using cmp.sub (Int.ModEq.refl (∑ u, t u * B ^ u.val))

end Packing

/-- Three masks suffice for T data. Two select the active index and
the last gives the sign. -/
theorem T_test {t : ℕ} [NeZero t] (small : 8 * t + 2 ≤ 32768) (hi lo bits : ℕ)
    (test : let a (x : Fin t) : Fin 4 := Fin.ofNat 4
              ((if hi.testBit x.val then 2 else 0) + (if lo.testBit x.val then 1 else 0))
            let v (x : Fin t) : ℤ := if bits.testBit x.val then -1 else 1
            let f (i : Fin 4) (x : Fin t) := if a x = i then v x else 0
            (∑ i, (∑ x, f i x * (32768:ℤ)^(-x).val) * (∑ x, f i x * (32768:ℤ)^x.val)) %
              ((32768:ℤ)^t - 1) = (t:ℤ) % ((32768:ℤ)^t - 1)) :
    ∃ (a : Fin t → Fin 4) (v : Fin t → ℤ),
      (∀ x, v x = 1 ∨ v x = -1) ∧
      ∀ s : Fin t, s ≠ 0 →
        (∑ x, if a x = a (x+s) then v x * v (x+s) else 0) = 0 := by
  let a (x : Fin t) : Fin 4 := Fin.ofNat 4
    ((if hi.testBit x.val then 2 else 0) + (if lo.testBit x.val then 1 else 0))
  let v (x : Fin t) : ℤ := if bits.testBit x.val then -1 else 1
  let f (i : Fin 4) (x : Fin t) := if a x = i then v x else 0
  have pm (x) : v x = 1 ∨ v x = -1 := by unfold v; split <;> simp
  have one (i x) : |f i x| ≤ 1 := by
    unfold f
    split
    · rcases pm x with h | h <;> simp [h]
    · simp
  refine ⟨a, v, pm, ?_⟩
  intro s hs
  have pack := packed_correlations 32768 (by omega) f one
    (fun u => if u = 0 then (t:ℤ) else 0)
    (by intro u; split <;> simp; omega)
    (by
      simp only [ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true, Fin.val_zero, pow_zero, mul_one]
      exact test) s
  rw [if_neg hs, Finset.sum_comm] at pack
  refine Eq.trans ?_ pack
  refine sum_congr rfl fun x _ => ?_
  simp only [f, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
  by_cases h : a x = a (x+s)
  · simp [h]
  · simp only [if_neg h, if_neg (Ne.symm h), mul_zero]

theorem W_test {w : ℕ} [NeZero w] (small : 8 * w + 2 ≤ 32768) (b : Fin 4 → ℕ)
    (even : ∀ i x, (b i).testBit (-x : Fin w).val = (b i).testBit x.val)
    (test : let f (i : Fin 4) (x : Fin w) : ℤ := if (b i).testBit x.val then -1 else 1
            (∑ i, (∑ x, f i x * (32768:ℤ)^(-x).val) * (∑ x, f i x * (32768:ℤ)^x.val)) %
              ((32768:ℤ)^w - 1) = (4 * (w:ℤ)) % ((32768:ℤ)^w - 1)) :
    ∃ W : Fin 4 → Fin w → ℤ,
      (∀ i x, W i x = 1 ∨ W i x = -1) ∧ (∀ i x, W i (-x) = W i x) ∧
      ∀ s : Fin w, s ≠ 0 → (∑ i, ∑ x, W i x * W i (x+s)) = 0 := by
  let f (i : Fin 4) (x : Fin w) : ℤ := if (b i).testBit x.val then -1 else 1
  have pm (i x) : f i x = 1 ∨ f i x = -1 := by unfold f; split <;> simp
  refine ⟨f, pm, fun i x => by simp only [f, even], ?_⟩
  intro s hs
  have one (i x) : |f i x| ≤ 1 := by rcases pm i x with h | h <;> simp [h]
  have pack := packed_correlations 32768 (by omega) f one
    (fun u => if u = 0 then 4 * (w:ℤ) else 0)
    (by intro u; split <;> simp)
    (by
      simp only [ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true, Fin.val_zero, pow_zero, mul_one]
      exact test) s
  simpa only [if_neg hs] using pack

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
theorem tTable {t : ℕ} [NeZero t]
    (h : t ∈ ({3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31,
      33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61,
      63, 65, 67, 69, 71, 73, 75, 77, 79, 81, 83, 85, 87, 89, 91,
      93, 95, 99, 101, 105, 107, 111, 113, 115, 117, 119, 123, 125, 129, 131,
      133, 135, 137, 141, 143, 145, 147, 153, 155, 159, 161, 165, 169, 171, 175,
      177, 183, 185, 189, 195, 209, 257, 401, 513, 641, 1281, 1353, 1601, 2049, 2081} : Finset ℕ)) :
    ∃ (a : Fin t → Fin 4) (v : Fin t → ℤ),
      (∀ x, v x = 1 ∨ v x = -1) ∧
      ∀ s : Fin t, s ≠ 0 →
        (∑ x, if a x = a (x+s) then v x * v (x+s) else 0) = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact T_test (t := 3) (by decide)
      0x4
      0x2
      0x0 (by decide +kernel)
  · exact T_test (t := 5) (by decide)
      0x18
      0x4
      0x10 (by decide +kernel)
  · exact T_test (t := 7) (by decide)
      0x50
      0x68
      0x4 (by decide +kernel)
  · exact T_test (t := 9) (by decide)
      0x1e0
      0x1a
      0x82 (by decide +kernel)
  · exact T_test (t := 11) (by decide)
      0x780
      0x170
      0x406 (by decide +kernel)
  · exact T_test (t := 13) (by decide)
      0x1f80
      0xf6a
      0x1c20 (by decide +kernel)
  · exact T_test (t := 15) (by decide)
      0x7f00
      0x1c80
      0x4830 (by decide +kernel)
  · exact T_test (t := 17) (by decide)
      0x1f800
      0xa7c0
      0x16508 (by decide +kernel)
  · exact T_test (t := 19) (by decide)
      0x7fc00
      0x1b2b4
      0x2e180 (by decide +kernel)
  · exact T_test (t := 21) (by decide)
      0x100000
      0xffc00
      0xa31a0 (by decide +kernel)
  · exact T_test (t := 23) (by decide)
      0x7f8000
      0x2a7f00
      0x405c34 (by decide +kernel)
  · exact T_test (t := 25) (by decide)
      0x1ffe000
      0xc1ca6
      0x12b8e00 (by decide +kernel)
  · exact T_test (t := 27) (by decide)
      0x7ffc000
      0x228a000
      0x6bcdf46 (by decide +kernel)
  · exact T_test (t := 29) (by decide)
      0x1ff80000
      0x2b7fc00
      0x120451b8 (by decide +kernel)
  · exact T_test (t := 31) (by decide)
      0x7fff0000
      0x2aaa8000
      0x75837b3a (by decide +kernel)
  · exact T_test (t := 33) (by decide)
      0x100000000
      0xffff0000
      0x4748b848 (by decide +kernel)
  · exact T_test (t := 35) (by decide)
      0x7ff800000
      0x2e27ff000
      0x4404b83b4 (by decide +kernel)
  · exact T_test (t := 37) (by decide)
      0x1ffff80000
      0xba5d40000
      0x1efc1be65a (by decide +kernel)
  · exact T_test (t := 39) (by decide)
      0x1fc001fff
      0x5a2526e937
      0x1a501289dc (by decide +kernel)
  · exact T_test (t := 41) (by decide)
      0x1fff8000000
      0x6597ffc000
      0x15002741e32 (by decide +kernel)
  · exact T_test (t := 43) (by decide)
      0x7ffffe00000
      0x4b5ad0c0e06
      0x16405633812 (by decide +kernel)
  · exact T_test (t := 45) (by decide)
      0x1fffff800000
      0x25fa46aaaaa
      0x9c43432087a (by decide +kernel)
  · exact T_test (t := 47) (by decide)
      0x7fff80000000
      0x138d7fff0000
      0x5900273068fa (by decide +kernel)
  · exact T_test (t := 49) (by decide)
      0x1454574e9d457
      0x86bd7b09ebd7
      0xa788e0cb8081 (by decide +kernel)
  · exact T_test (t := 51) (by decide)
      0x7fffffc000000
      0x2aaaaaa000000
      0x6bccd00a432e0 (by decide +kernel)
  · exact T_test (t := 53) (by decide)
      0x1ffff800000000
      0x50f57fffc0000
      0x1610027c518dd2 (by decide +kernel)
  · exact T_test (t := 55) (by decide)
      0x32fa60b3e982c
      0x7f20580b01602c
      0x107da84ac8a114 (by decide +kernel)
  · exact T_test (t := 57) (by decide)
      0xffc00007ffff
      0x1ef0c420e7841cf
      0x88e1464bc08b48 (by decide +kernel)
  · exact T_test (t := 59) (by decide)
      0x7ffff8000000000
      0x162e57ffff00000
      0x474005b3b852cf8 (by decide +kernel)
  · exact T_test (t := 61) (by decide)
      0x1fffffff80000000
      0x6acf3566aaaaaaa
      0xddd8d5e308a4316 (by decide +kernel)
  · exact T_test (t := 63) (by decide)
      0x7fffffff00000000
      0x976b748ac85a134
      0x1c2fb44c47f48c2c (by decide +kernel)
  · exact T_test (t := 65) (by decide)
      0x1fffff80000000000
      0x18ce77ffffc00000
      0x13f84c2f3921f753e (by decide +kernel)
  · exact T_test (t := 67) (by decide)
      0x7fffffffc00000000
      0x3492a925a5e3871e8
      0x742980860c979ea50 (by decide +kernel)
  · exact T_test (t := 69) (by decide)
      0x1ffffffff800000000
      0x4cd99b326aaaaaaaa
      0xd499e59e3bc0e1222 (by decide +kernel)
  · exact T_test (t := 71) (by decide)
      0x7fffff800000000000
      0x2fc7027fffff000000
      0x46aac055810c391f24 (by decide +kernel)
  · exact T_test (t := 73) (by decide)
      0x1ffffffffe000000000
      0x5f25293e9aaaaaaaaa
      0x8e0881fa8f8f066512 (by decide +kernel)
  · exact T_test (t := 75) (by decide)
      0x7ffffffffc000000000
      0x13335599922a5d2e950
      0x2b45ef3b1df04938e4 (by decide +kernel)
  · exact T_test (t := 77) (by decide)
      0x1fffffffff8000000000
      0xa752f4ae56aaaaaaaaa
      0xd053b53c338d154edc2 (by decide +kernel)
  · exact T_test (t := 79) (by decide)
      0x7fffffffff0000000000
      0xf17bef478aebe667d74
      0x1eba293300508acb62cc (by decide +kernel)
  · exact T_test (t := 81) (by decide)
      0x1fffffffffe0000000000
      0x10000000000
      0x19d4bf9d340315a0ce9a0 (by decide +kernel)
  · exact T_test (t := 83) (by decide)
      0x7ffffff80000000000000
      0x19656597ffffff0000000
      0x521da0c52171305ce9b00 (by decide +kernel)
  · exact T_test (t := 85) (by decide)
      0x18f83e0f83e0f83e0f83e0
      0x1e21084210842108421084
      0x962210621efba17045d70 (by decide +kernel)
  · exact T_test (t := 87) (by decide)
      0x1998d8df333ec6c66609c9
      0x7ffe0003ffffffe0000000
      0x3029c12b935419c36520ce (by decide +kernel)
  · exact T_test (t := 89) (by decide)
      0x1fffffff800000000000000
      0x2943d6b7ffffffc0000000
      0x170e16f25952c4613c37400 (by decide +kernel)
  · exact T_test (t := 91) (by decide)
      0x7e03ffe000fff8003ffe000
      0x25dad6e948b645b22d6e948
      0x4076c460944ca58513460eb (by decide +kernel)
  · exact T_test (t := 93) (by decide)
      0x1fffc0003fffffff80000000
      0x15555fffd5550000aaaa0001
      0x835a131706bd1901f28a320 (by decide +kernel)
  · exact T_test (t := 95) (by decide)
      0x7fc00ffffe00003ffff80000
      0x557fe55400aa80155002aa00
      0x284652f931a0d9f404c68098 (by decide +kernel)
  · exact T_test (t := 99) (by decide)
      0x7fff80003fffffffe00000000
      0x7a17d55502f43555417a1aaaa
      0x2d101276c63db1d49ce0d8ea (by decide +kernel)
  · exact T_test (t := 101) (by decide)
      0x1ffffffff80000000000000000
      0xff5175007fffffffc00000000
      0x16772f514127aec721b52c1ee8 (by decide +kernel)
  · exact T_test (t := 105) (by decide)
      0x1ffff00003ffffffff800000000
      0x1b7dbe2d1890493a5c1209274b8
      0x19b010abf59d6d0d814c51a1b0 (by decide +kernel)
  · exact T_test (t := 107) (by decide)
      0x7ffffffff800000000000000000
      0x20ea9aa3e7ffffffff000000000
      0x42d444790692eddce037c5851a8 (by decide +kernel)
  · exact T_test (t := 111) (by decide)
      0x7fffe00003ffffffffe000000000
      0x7108f5555077b8d55543bdc6aaaa
      0x6894064d6c0f779cd49f843ce6a (by decide +kernel)
  · exact T_test (t := 113) (by decide)
      0x1fffffffff8000000000000000000
      0x2749c6d1b7ffffffffc000000000
      0x153d4ee24a3370f194018722b6c02 (by decide +kernel)
  · exact T_test (t := 115) (by decide)
      0x7ff000fffffe000003fffff800000
      0x653ffe3590006b2000d64001ac800
      0x1ea0b39de9a0c42cbd882683104d0 (by decide +kernel)
  · exact T_test (t := 117) (by decide)
      0x1ffffc00003fffffffff8000000000
      0x1a5d2fffff8b45a40000168b480000
      0x622cc54b647fe38da54700381b4a8 (by decide +kernel)
  · exact T_test (t := 119) (by decide)
      0x7fffffffff80000000000000000000
      0x1c0d34d3f17fffffffff0000000000
      0x4fd33d54182902c45e687440cc725a (by decide +kernel)
  · exact T_test (t := 123) (by decide)
      0x7ffff800003fffffffffe0000000000
      0x79fe7d55550300c35555418061aaaaa
      0x18bc10844b6c850d877449bd78c3ba2 (by decide +kernel)
  · exact T_test (t := 125) (by decide)
      0x1ffffffffff800000000000000000000
      0xad4de84d4a7fffffffffc0000000000
      0x15d4c39845a4ceda7e95408db631e150 (by decide +kernel)
  · exact T_test (t := 129) (by decide)
      0x1fffff000003ffffffffff80000000000
      0x1d5557e2fd18555513a05c0aaaa2740b8
      0x44f1438205f09626ea2521ed3b1d44a4 (by decide +kernel)
  · exact T_test (t := 131) (by decide)
      0x7ffffffffff8000000000000000000000
      0x3f457d057407ffffffffff00000000000
      0x579c79aaff220aa53cbccc4c8709406fc (by decide +kernel)
  · exact T_test (t := 133) (by decide)
      0x1ff003ffff80000ffffe00003ffff80000
      0x155ff955002aa00553ff5580155002aa00
      0x15ee6b404c680982facf0a260be4c68367 (by decide +kernel)
  · exact T_test (t := 135) (by decide)
      0x7ffffe000003ffffffffffe00000000000
      0x76816f5555504bf48d5555425fa46aaaaa
      0x27674168a36c77976410f49c43432087a (by decide +kernel)
  · exact T_test (t := 137) (by decide)
      0x1fffffffffff80000000000000000000000
      0x707cbc2c1f17ffffffffffc00000000000
      0x17cab360a1ac52c32232ee014eb635b0700 (by decide +kernel)
  · exact T_test (t := 141) (by decide)
      0x1fffffc000003fffffffffff800000000000
      0x1d2aa5fbb0dd85aab4489e440b5568913c88
      0x3fd328396aeee9eb7a6337c22c2904c66f8 (by decide +kernel)
  · exact T_test (t := 143) (by decide)
      0x7fffffffffffffffe0fc0000000000000000
      0x541abf506afd41abf57eafa9fabea7eafa9f
      0x605390714fb9c5c118dce4277c6e9dcfba48 (by decide +kernel)
  · exact T_test (t := 145) (by decide)
      0x1fff8000fffffff80000003ffffffe0000000
      0x1dfbd55410235550811aaa8408d5542046aaa
      0x4790eada0cd8092f993fb57cc6024be63012 (by decide +kernel)
  · exact T_test (t := 147) (by decide)
      0x7fffff8000003fffffffffffe000000000000
      0x7a1217d5555502f6f4355555417b7a1aaaaaa
      0x28d8d0655cb6b3f23d86ff34a606e0c37f9a (by decide +kernel)
  · exact T_test (t := 153) (by decide)
      0x1ffffff0000003ffffffffffff8000000000000
      0x1555555ffffff95555550000002aaaaaa000000
      0xaf3341074c254a1997e5219706bccd00a432e0 (by decide +kernel)
  · exact T_test (t := 155) (by decide)
      0x7fff0000fffffffe00000003fffffff80000000
      0x5555fffe55550000aaaa000155540002aaa8000
      0x20d6098bc1aea3207ca2b9bcf9428c81f285190 (by decide +kernel)
  · exact T_test (t := 159) (by decide)
      0x7fffffe0000003ffffffffffffe0000000000000
      0x670f0e75555550c7878cd55555463c3c66aaaaaa
      0x893c2c2de0516999cfb77d4b84b331823bea5c2 (by decide +kernel)
  · exact T_test (t := 161) (by decide)
      0x1ffc003fffff800000fffffe000003fffff800000
      0x194fff8d64001ac800358fff94e000d64001ac800
      0x1857d31882683104d09de65eaf134277a68310b2f (by decide +kernel)
  · exact T_test (t := 165) (by decide)
      0x1ffffffc0000003fffffffffffff80000000000000
      0x1c81409f3a815c86fd7ec58afd460dfafd8b15fa8c
      0xf22bd45f762452d6ce39c220b25a526383844164 (by decide +kernel)
  · exact T_test (t := 169) (by decide)
      0x1fffffffffffffffffff81fc0000000000000000000
      0x1fabfcafeaff2bfabfcafe57f2a015fca8057f2a015
      0xf0985142261bb0897913d76144f5d7aebd761baf22 (by decide +kernel)
  · exact T_test (t := 171) (by decide)
      0x7ffffff80000003fffffffffffffe00000000000000
      0x767339bd55555504c6632355555542633191aaaaaaa
      0x6e3af907b822368d2121d91148b4b96f6f0c88a45a (by decide +kernel)
  · exact T_test (t := 175) (by decide)
      0x7fffc0000ffffffffe000000003ffffffff800000000
      0x6df6f8b4624124e97048249d2e090493a5c1209274b8
      0x66c042afd675b436053149793ca628d0d814c51a1b0 (by decide +kernel)
  · exact T_test (t := 177) (by decide)
      0x1fffffff00000003ffffffffffffff800000000000000
      0x15555555fffffff9555555500000002aaaaaaa0000000
      0xae1da411d4cc094a3c4b7e481995c6b87690090332b8 (by decide +kernel)
  · exact T_test (t := 183) (by decide)
      0x7ffffffe00000003ffffffffffffffe000000000000000
      0x654c32a755555550d59e6acd55555546acf3566aaaaaaa
      0x41fa3b47b2e08b6444e5436114862cddd8d5e308a4316 (by decide +kernel)
  · exact T_test (t := 185) (by decide)
      0x1ffff80000fffffffff8000000003ffffffffe000000000
      0x1c423d55541dee355550ef71aaaa877b8d55543bdc6aaaa
      0x1a2501935b03dde73527e110c6553f0879cd49f843ce6a (by decide +kernel)
  · exact T_test (t := 189) (by decide)
      0x1fffffffc00000003fffffffffffffff8000000000000000
      0x1da2522df4de97b284bb5ba45642d09a0976b748ac85a134
      0x4181355062d23b5f1e825d9a3fa46161c2fb44c47f48c2c (by decide +kernel)
  · exact T_test (t := 195) (by decide)
      0x7fffffff800000003fffffffffffffffe0000000000000000
      0x7cc2d0cfd5555555019e97983555555540cf4bcc1aaaaaaaa
      0x4b63ea10114e61f6ecee5c3dad327dd48988d1e0d6993eea (by decide +kernel)
  · exact T_test (t := 209) (by decide)
      0x1fffffffffffffffffffffffffe00000000000000000000000000
      0x100000000000000000000000000
      0x1ce82c873a0b21ce95378c5ab2018be9bf9d059018b564062d590 (by decide +kernel)
  · exact T_test (t := 257) (by decide)
      0x1fffffffffffffffffffffffffffffffe00000000000000000000000000000000
      0x100000000000000000000000000000000
      0x1716f7091716e8f6f716f70908e917090474847b74748b848b8b7b8484748b848 (by decide +kernel)
  · exact T_test (t := 401) (by decide)
      0x1fffffffffffffffffffffffffffffffffffffffffffffffffe00000000000000000000000000000000000000000000000000
      0x100000000000000000000000000000000000000000000000000
      0x195e566a6566a6566a1a995e57826087de0982609826087d9f6caf2b350d4350d43532b350d4c13043ecfbc10fbc10fbc1304 (by decide +kernel)
  · exact T_test (t := 513) (by decide)
      0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000
      0x10000000000000000000000000000000000000000000000000000000000000000
      0x8e908f6e8e9170908e908f6f716e8f6e8e908f6e8e917091716f70908e917090b8b7b848b8b747b7b8b7b8484748b848474847b74748b848b8b7b8484748b848 (by decide +kernel)
  · exact T_test (t := 641) (by decide)
      0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000000000000000000000000000000000000000000000000000000000000000000000000000000
      0x100000000000000000000000000000000000000000000000000000000000000000000000000000000
      0x182609821f7826087de0982609821f67d9f7821f795e57959a995e566a6566a1a86a65795e566a656c10fbc1304c10fb3ecfbc10fbc13043ef04c1304cacd4caf2bcacd4350d43532b350d4cacd4350d4 (by decide +kernel)
  · exact T_test (t := 1281) (by decide)
      0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
      0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
      0x182609821f7826087de0982609821f67d9f7821f782609821f7826087de087d9f67de09826087de0995e57959a995e566a65795e57959a86a1a9959a86a1a86a6566a1a9959a995e57959a86a1a9959a83ef043ecfb3ef04c13043ef043ecfbc10fb3ecfb3ef043ecfb3ef04c1304c10fbc13043ef04c13043532b350d43532bcaf2b3532b350d4cacd4350d4cacd4caf2bcacd4350d43532b350d4cacd4350d4 (by decide +kernel)
  · exact T_test (t := 1353) (by decide)
      0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
      0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
      0x1ce82c873a0b21ce82c873a0b20317d37f3a0b21ce82c80c5f4de317d37f3a0b20317d37f3a0b20316ac873a0b20316ac80c5ab21ce95378c5ab21ce9537f3a54dfce95378c5ab20316ac873a54dfce9537f3a54dee7416439d0590e74164062fa6f18be9bf9d0590e7416439d059018be9bf9d059018be9bc62fa6f18b564062fa6f18b56439d2a6f18b56439d2a6fe74a9bc62d59018b56439d2a6f18b564062d59018b564062d590 (by decide +kernel)
  · exact T_test (t := 1601) (by decide)
      0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
      0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
      0x195e566a6566a6566a1a995e57826087de087de087d9f78260995e566a6566a6566a1a995e567d9f7821f7821f7826087d9f795e566a65795e5795e566a1a9826087de0982609826087d9f66a1a9959a86a1a86a1a995e57826087de0982609826087d9f6caf2b350d4350d43532b350d4c13043ecfb3ecfb3ef043ecfbcaf2b350d4350d43532b350d43ecfbc1304c1304c10fbc1304caf2b350d4cacd4cacd4caf2bc13043ecfbc10fbc10fbc1304350d4caf2b3532b3532b350d4c13043ecfbc10fbc10fbc1304 (by decide +kernel)
  · exact T_test (t := 2049) (by decide)
      0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
      0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
      0x8e908f6e8e9170908e908f6f716e8f6e8e908f6e8e917091716f70908e9170908e908f6e8e9170908e908f6f716e8f6f716f7091716e8f6e8e908f6f716e8f6e8e908f6e8e9170908e908f6f716e8f6e8e908f6e8e917091716f70908e917091716f7091716e8f6f716f70908e9170908e908f6e8e917091716f70908e917090b8b7b848b8b747b7b8b7b8484748b848b8b7b848b8b747b7474847b7b8b747b7b8b7b848b8b747b7b8b7b8484748b848474847b74748b848b8b7b8484748b848474847b74748b848474847b7b8b747b7474847b74748b848b8b7b8484748b848b8b7b848b8b747b7b8b7b8484748b848474847b74748b848b8b7b8484748b848 (by decide +kernel)
  · exact T_test (t := 2081) (by decide)
      0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
      0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
      0x1ce82c873a0b20317d37f3a0b20317d37f3a0b20317d378c5f4dfce82c873a0b21ce9537f3a54de316ac873a54de316ac873a54de316ac80c5ab21ce9537f3a54dfce82c873a0b20317d37f3a0b21ce82c873a0b21ce82c873a0b20317d378c5f4de316ac80c5ab21ce95378c5ab20316ac80c5ab20316ac80c5ab21ce9537f3a54dee7416439d059018be9bc62fa6f18be9bc62fa6f18be9bf9d059018be9bc62fa6fe74a9bf9d2a6f18b564062d59018b564062d59018b56439d2a6f18b564062d590e7416439d059018be9bc62fa6fe74164062fa6fe74164062fa6fe7416439d059018b564062d590e74a9bf9d2a6f18b56439d2a6f18b56439d2a6f18b564062d590 (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
theorem wTable {w : ℕ} [NeZero w]
    (h : w ∈ ({3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31,
      33, 37, 39, 41, 43, 45, 49, 51, 55, 57, 61, 63, 69, 75, 79,
      85, 87, 91, 97, 99, 115, 117, 121, 129, 135, 139, 141, 145, 147, 157,
      159, 169, 175, 177, 181, 187, 195, 199, 205, 225, 229, 231, 255, 261, 265,
      285, 289, 297, 301, 307, 309, 313, 327, 331, 337, 339, 355, 365, 367, 379,
      381, 405, 415, 441, 469, 481, 499, 505, 531, 549, 559, 591, 615, 619, 645,
      649, 651, 661, 717, 727, 741, 745, 801, 805, 807, 811} : Finset ℕ)) :
    ∃ W : Fin 4 → Fin w → ℤ,
      (∀ i x, W i x = 1 ∨ W i x = -1) ∧ (∀ i x, W i (-x) = W i x) ∧
      ∀ s : Fin w, s ≠ 0 → (∑ i, ∑ x, W i x * W i (x+s)) = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact W_test (w := 3) (by decide)
      ![0x0,
        0x6,
        0x6,
        0x6]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 5) (by decide)
      ![0xc,
        0x12,
        0x1e,
        0x1e]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 7) (by decide)
      ![0x18,
        0x18,
        0x24,
        0x5a]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 9) (by decide)
      ![0x30,
        0xb4,
        0xb4,
        0x1ce]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 11) (by decide)
      ![0xf0,
        0x462,
        0x59a,
        0x6f6]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 13) (by decide)
      ![0x2d0,
        0xedc,
        0xedc,
        0x1d2e]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 15) (by decide)
      ![0x5a0,
        0x2bd4,
        0x324c,
        0x63c6]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 17) (by decide)
      ![0x1ce0,
        0x4cc8,
        0xf4bc,
        0x15b6a]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 19) (by decide)
      ![0x39c0,
        0x1d9b8,
        0x3a95c,
        0x5b6da]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 21) (by decide)
      ![0x19e60,
        0x5a168,
        0x68c58,
        0x1d4cae]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 23) (by decide)
      ![0x4e720,
        0x465a62,
        0x583c1a,
        0x657ea6]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 25) (by decide)
      ![0xeb5c0,
        0x58cc68,
        0xb28534,
        0x11b0362]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 27) (by decide)
      ![0x34f2c0,
        0x2ec6374,
        0x32a054c,
        0x60d6b06]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 29) (by decide)
      ![0x74cb80,
        0x38b3470,
        0x8ed2dc4,
        0x14ed2dca]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 31) (by decide)
      ![0x2dc3b40,
        0x6753cae6,
        0x6753cae6,
        0x7d23c4be]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 33) (by decide)
      ![0xa8fc540,
        0xa5e31e94,
        0xc8b4b44c,
        0x198279066]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 37) (by decide)
      ![0x17cf3cfa0,
        0x18bef3df46,
        0x1aa761b956,
        0x1c9a9e564e]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 39) (by decide)
      ![0x1afb3cdf58,
        0x1975bdae98,
        0xecf5af370,
        0x72be247d4e]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 41) (by decide)
      ![0x34267990b0,
        0x34267990b0,
        0x4abe31f548,
        0x1b541ce0ab6]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 43) (by decide)
      ![0x4f4c932f20,
        0x1cd53fcab38,
        0x285b198da14,
        0x4f85108a1f2]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 45) (by decide)
      ![0x764152a09b8,
        0x764152a09b9,
        0xd67821079ac,
        0xd67821079ac]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 49) (by decide)
      ![0x25c8e49c4e90,
        0x25c8e49c4e90,
        0x1e868a314585e,
        0x17975ceba7a0]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 51) (by decide)
      ![0x7128c1983148e,
        0x7128c1983148f,
        0x37a2836c145ed,
        0x37a2836c145ed]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 55) (by decide)
      ![0x5a9a08c310595a,
        0x5a9a08c310595b,
        0x1e4cf500af3278,
        0x1e4cf500af3278]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 57) (by decide)
      ![0x1cb089d02e4434e,
        0x1cb089d02e4434f,
        0x151b4e0841cb62b,
        0x151b4e0841cb62b]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 61) (by decide)
      ![0xd9a86fbf7d8566c,
        0xd9a86fbf7d8566c,
        0x1d439a5c0e9670ae,
        0x2bc65a3f1698f50]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 63) (by decide)
      ![0x2326d28ff14b64c4,
        0x2326d28ff14b64c5,
        0x942ee381c774290,
        0x942ee381c774290]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 69) (by decide)
      ![0x6daf11d002e23d6d8,
        0x19250ee2ffd1dc2926,
        0xb3bf2b1d2e353f734,
        0xb3bf2b1d2e353f734]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 75) (by decide)
      ![0x2c8b393d000bc9cd134,
        0x5374c6c2fff43632eca,
        0x3812c568ef716a3481c,
        0x3812c568ef716a3481c]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 79) (by decide)
      ![0x5e82ee2c300c3477417a,
        0x217d11d3cff3cb88be84,
        0x188b5396c81369cad118,
        0x188b5396c81369cad118]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 85) (by decide)
      ![0x1127e6158580686a19f922,
        0xed819ea7a7f9795e606dc,
        0x13cfa22612ad5219117cf2,
        0x13cfa22612ad5219117cf2]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 87) (by decide)
      ![0x7a45d2f26300c64f4ba25e,
        0x5ba2d0d9cff39b0b45da0,
        0x75277d9ea1c38579bee4ae,
        0x75277d9ea1c38579bee4ae]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 91) (by decide)
      ![0x571662349f000f92c4668ea,
        0x28e99dcb60fff06d3b99714,
        0x39bd2df2e5402a74fb4bd9c,
        0x39bd2df2e5402a74fb4bd9c]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 97) (by decide)
      ![0x6e70b351da00016e2b3439d8,
        0x6e70b351da00016e2b3439d9,
        0x87d1d35f32d4ad33eb2e2f84,
        0x87d1d35f32d4ad33eb2e2f84]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 99) (by decide)
      ![0x381e66c6aa48012556366781c,
        0x47e1993955b7fedaa9c9987e2,
        0x24b86b3d40ef6f702bcd61d24,
        0x24b86b3d40ef6f702bcd61d24]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 115) (by decide)
      ![0x7ce73682b03d68916bc0d416ce73e,
        0x7ce73682b03d68916bc0d416ce73f,
        0x11bef0eac8bcdd6bb3d13570f7d89,
        0x11bef0eac8bcdd6bb3d13570f7d89]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 117) (by decide)
      ![0x15e9883ab738da6d96c73b570465ea,
        0x15e9883ab738da6d96c73b570465eb,
        0x12ba6361fb805812068077e1b19752,
        0x12ba6361fb805812068077e1b19752]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 121) (by decide)
      ![0x152ce02889dbe4afd49f6e44501cd2a,
        0x152ce02889dbe4afd49f6e44501cd2b,
        0x164fb5cf4c63e5e01e9f18cbceb7c9a,
        0x164fb5cf4c63e5e01e9f18cbceb7c9a]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 129) (by decide)
      ![0x574de1900cb814f4bca074c0261ecba8,
        0x574de1900cb814f4bca074c0261ecba9,
        0x18d2242762bd74c77b8cbaf51b90912c7,
        0x18d2242762bd74c77b8cbaf51b90912c7]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 135) (by decide)
      ![0x7af2e8c279d2ce4566a2734b9e43174f5e,
        0x7af2e8c279d2ce4566a2734b9e43174f5f,
        0x71b817224817f565a6afe81244e81d8e1,
        0x71b817224817f565a6afe81244e81d8e1]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 139) (by decide)
      ![0x8b4282c3bf91725c63a4e89fdc34142d10,
        0x8b4282c3bf91725c63a4e89fdc34142d11,
        0x5b2da9c7533c01dbb9ddb803ccae395b4da,
        0x5b2da9c7533c01dbb9ddb803ccae395b4da]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 141) (by decide)
      ![0x1ef61bb3b8a2976853f285ba514773761bde,
        0x1ef61bb3b8a2976853f285ba514773761bdf,
        0x68ed78b66517c2ce1cd0fa299b47adc580,
        0x68ed78b66517c2ce1cd0fa299b47adc580]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 145) (by decide)
      ![0x160979d2c433855137b7b22a87308d2e7a41a,
        0x160979d2c433855137b7b22a87308d2e7a41b,
        0x1f3dbb12ead84f028fcfc503c86d5d2376f3e,
        0x1f3dbb12ead84f028fcfc503c86d5d2376f3e]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 147) (by decide)
      ![0x6a4b04e8eef619f93060c9f986f771720d256,
        0x6a4b04e8eef619f93060c9f986f771720d257,
        0x66ba063955a77b43ebfd7c2dee5aa9c605d66,
        0x66ba063955a77b43ebfd7c2dee5aa9c605d66]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 157) (by decide)
      ![0x257c218954c649a0efdefdc16498caa4610fa90,
        0x257c218954c649a0efdefdc16498caa4610fa91,
        0xa9e833d0a316dcd8681e0586ceda3142f305e54,
        0xa9e833d0a316dcd8681e0586ceda3142f305e54]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 159) (by decide)
      ![0x503c222f2ce3a997ac481235e995c734f4443c0a,
        0x503c222f2ce3a997ac481235e995c734f4443c0b,
        0x566b4fc6cef741036c2bd436c082ef7363f2d66b,
        0x566b4fc6cef741036c2bd436c082ef7363f2d66b]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 169) (by decide)
      ![0x1605953498423b85185fafd7e86287710864b2a681a,
        0x1605953498423b85185fafd7e86287710864b2a681b,
        0x1e47c58889bec94f0a31685a3143ca4df644468f89e,
        0x1e47c58889bec94f0a31685a3143ca4df644468f89e]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 175) (by decide)
      ![0x6ea3bf5b9704c3c98a5d5bdaba5193c320e9dafdc576,
        0x6ea3bf5b9704c3c98a5d5bdaba5193c320e9dafdc577,
        0x6cafd03edac0ccaf3b1c218438dcf533035b7c0bf536,
        0x6cafd03edac0ccaf3b1c218438dcf533035b7c0bf536]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 177) (by decide)
      ![0x6bb4be3c46ca989e44bc30f489e4654d88f1f4b7580,
        0x6bb4be3c46ca989e44bc30f489e4654d88f1f4b7581,
        0x38c04636434affa8b22d532ad13457fd4b09b1880c70,
        0x38c04636434affa8b22d532ad13457fd4b09b1880c70]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 181) (by decide)
      ![0x795b7dd60ac6cc401f1c65e98e3e008cd8d41aefb6a78,
        0x795b7dd60ac6cc401f1c65e98e3e008cd8d41aefb6a79,
        0x14076f16991a45daab09c21210e43556e896265a3db80b,
        0x14076f16991a45daab09c21210e43556e896265a3db80b]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 187) (by decide)
      ![0x4681ecab886df72dccc9f5d6baf9333b4efb611d5378162,
        0x4681ecab886df72dccc9f5d6baf9333b4efb611d5378163,
        0x2191b582dd5bf6850c741c3fc382e30a16fdabb41ad8984,
        0x2191b582dd5bf6850c741c3fc382e30a16fdabb41ad8984]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 195) (by decide)
      ![0x2d8d7519107e6fd46be613e1687c867d62bf67e0898aeb1b4,
        0x2d8d7519107e6fd46be613e1687c867d62bf67e0898aeb1b5,
        0x38308d9e929df6bdcb4547ed9b7e2a2d3bd6fb94979b10c1c,
        0x38308d9e929df6bdcb4547ed9b7e2a2d3bd6fb94979b10c1c]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 199) (by decide)
      ![0x7968a6a772dd80b6c8a1f0e224470f85136d01bb4ee565169e,
        0x7968a6a772dd80b6c8a1f0e224470f85136d01bb4ee565169f,
        0x1fb5fc2ade10c18edeaecca399c533757b7183087b543fadf9,
        0x1fb5fc2ade10c18edeaecca399c533757b7183087b543fadf9]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 205) (by decide)
      ![0x1af7bf0989bda0f130cbe6b8ea15c759f4c323c16f64643f7bd6,
        0x1af7bf0989bda0f130cbe6b8ea15c759f4c323c16f64643f7bd7,
        0x1bf1179053ad2747ab982364a92549b1067578b92d72827a23f7,
        0x1bf1179053ad2747ab982364a92549b1067578b92d72827a23f7]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 225) (by decide)
      ![0x840ccb4ade4c1baa3c2b86c10bf4bf420d8750f15760c9ed4b4cc084,
        0x840ccb4ade4c1baa3c2b86c10bf4bf420d8750f15760c9ed4b4cc085,
        0x1816baf34117c62486e33af9d6ee49ddae7d731d84918fa20b3d75a06,
        0x1816baf34117c62486e33af9d6ee49ddae7d731d84918fa20b3d75a06]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 229) (by decide)
      ![0x1a60550cedac4b7c3d4c5f0144f973a7c8a03e8caf0fb48d6dcc2a8196,
        0x1a60550cedac4b7c3d4c5f0144f973a7c8a03e8caf0fb48d6dcc2a8197,
        0x1f9edde8234bb3ad148ed91b8e3ac0d71c7626dc4a2d7374b105eede7f,
        0x1f9edde8234bb3ad148ed91b8e3ac0d71c7626dc4a2d7374b105eede7f]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 231) (by decide)
      ![0x605669e3958423e977d515b7b658bd1a6deda8abee97c421a9c7966a06,
        0x605669e3958423e977d515b7b658bd1a6deda8abee97c421a9c7966a07,
        0x213be1bdcd89f10a193aec335fcfa5f3facc375c98508f91b3bd87dc85,
        0x213be1bdcd89f10a193aec335fcfa5f3facc375c98508f91b3bd87dc85]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 255) (by decide)
      ![0x63ce6446509782f074d8417b6482954ff2a94126de821b2e0f41e90a622673c6,
        0x63ce6446509782f074d8417b6482954ff2a94126de821b2e0f41e90a622673c7,
        0x388f6dda1a90cb73aaddf84c5461c0166803862a321fbb55ced309585bb6f11d,
        0x388f6dda1a90cb73aaddf84c5461c0166803862a321fbb55ced309585bb6f11d]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 261) (by decide)
      ![0x17987fdb9f902c9d8a94bf34f6534388ccc470b29bcb3f4a546e4d027e76ff867a,
        0x17987fdb9f902c9d8a94bf34f6534388ccc470b29bcb3f4a546e4d027e76ff867b,
        0x1aa5a3eec3ea4410deb2628d75c3f974738ba7f0ebac51935ec20895f0ddf16956,
        0x1aa5a3eec3ea4410deb2628d75c3f974738ba7f0ebac51935ec20895f0ddf16956]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 265) (by decide)
      ![0x1ab2b98ffdc92d0395e026512a27e5971863a69f915229901ea702d24effc675356,
        0x1ab2b98ffdc92d0395e026512a27e5971863a69f915229901ea702d24effc675357,
        0x1bb8b340c41ee818f8f2191acb5485a2c48d1684ab4d62613c7c605de08c0b34777,
        0x1bb8b340c41ee818f8f2191acb5485a2c48d1684ab4d62613c7c605de08c0b34777]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 285) (by decide)
      ![0x1206f141d23bfded66706b1ba6752ef5641ede09abdd2b9976358399adeff712e0a3d812,
        0x1206f141d23bfded66706b1ba6752ef5641ede09abdd2b9976358399adeff712e0a3d813,
        0x1ae6bab6f80217d347a916268c38591d82ce1cd06e26870c591a2578b2fa1007db5759d6,
        0x1ae6bab6f80217d347a916268c38591d82ce1cd06e26870c591a2578b2fa1007db5759d6]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 289) (by decide)
      ![0xd8094b747fd271b43cfe0994a981063a88a8544571820654a641fcf0b6392ff8bb4a406c,
        0xd8094b747fd271b43cfe0994a981063a88a8544571820654a641fcf0b6392ff8bb4a406d,
        0x19c61b9eca183a19b60fe9bb50858aac76ea495db8d546842b765fc1b66170614de7618e6,
        0x19c61b9eca183a19b60fe9bb50858aac76ea495db8d546842b765fc1b66170614de7618e6]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 297) (by decide)
      ![0x3f045a6465fc08973d758b828ac2d3cdbf9dcee7f6cf2d0d450746baf3a440fe98996883f0,
        0x3f045a6465fc08973d758b828ac2d3cdbf9dcee7f6cf2d0d450746baf3a440fe98996883f1,
        0xdf6cc636ac8f7ba2c80e3d4688fd6bd2eb4e49cb5d2f5afc458af1c04d177bc4d5b18cdbec,
        0xdf6cc636ac8f7ba2c80e3d4688fd6bd2eb4e49cb5d2f5afc458af1c04d177bc4d5b18cdbec]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 301) (by decide)
      ![0x1b02632c741a9025dd8ecb785a567d4850cd161a2cc284af9a9687b4dc6ee902560b8d319036,
        0x1b02632c741a9025dd8ecb785a567d4850cd161a2cc284af9a9687b4dc6ee902560b8d319037,
        0x1c56bd11de3e776b277880407967d14726e0ab3541d938a2f9a7808047b935bb9f1ee22f5a8f,
        0x1c56bd11de3e776b277880407967d14726e0ab3541d938a2f9a7808047b935bb9f1ee22f5a8f]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 307) (by decide)
      ![0x4d34f8ca0dc97fc09dd7963f1e80c736ab63936c9c6d56ce30178fc69ebb903fe93b0531f2cb2,
        0x4d34f8ca0dc97fc09dd7963f1e80c736ab63936c9c6d56ce30178fc69ebb903fe93b0531f2cb3,
        0x69dfd2b2a45e4755684130245f3978b14c6748012e6328d1e9cfa240c8216aae27a254d4bfb97,
        0x69dfd2b2a45e4755684130245f3978b14c6748012e6328d1e9cfa240c8216aae27a254d4bfb97]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 309) (by decide)
      ![0x15844d2fb1127713c3b1e5ed933e39ff82a8572d3a85507fe71f326de9e370f23b92237d2c886a,
        0x15844d2fb1127713c3b1e5ed933e39ff82a8572d3a85507fe71f326de9e370f23b92237d2c886b,
        0x1197ad877f753ca40cbad9ee7a954f593e03621211b01f26bcaa579de6d74c094f2bbfb86d7a62,
        0x1197ad877f753ca40cbad9ee7a954f593e03621211b01f26bcaa579de6d74c094f2bbfb86d7a62]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 313) (by decide)
      ![0x1d4bf8f83d020c2efd86315b2029ac292a9c4e3031c8e55250d650136a3186fdd0c102f07c7f4ae,
        0x1d4bf8f83d020c2efd86315b2029ac292a9c4e3031c8e55250d650136a3186fdd0c102f07c7f4af,
        0x13433794365c50a23f63ebc45b56e999916d82502906da26665dab688f5f1bf11428e9b0a7b30b3,
        0x13433794365c50a23f63ebc45b56e999916d82502906da26665dab688f5f1bf11428e9b0a7b30b3]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 327) (by decide)
      ![0x6e211f2274f2d8aaf0fdac19184fe47256194202994042986a4e27f2189835bf0f551b4f2e44f88476,
        0x6e211f2274f2d8aaf0fdac19184fe47256194202994042986a4e27f2189835bf0f551b4f2e44f88477,
        0x1a14528dba10fb6fe2ec0c036b12ce3d662a32eac3574c5466bc7348d6c0303747f6df085db14a2859,
        0x1a14528dba10fb6fe2ec0c036b12ce3d662a32eac3574c5466bc7348d6c0303747f6df085db14a2859]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 331) (by decide)
      ![0x4fa33b7b77d138845a43504c38f2bd33c582e9007fe009741a3ccbd4f1c320ac25a211c8beededcc5f2,
        0x4fa33b7b77d138845a43504c38f2bd33c582e9007fe009741a3ccbd4f1c320ac25a211c8beededcc5f3,
        0x72d4631346d35561d3a32c680e4a747d888817ea49257e81111be2e52701634c5cb86aacb62c8c62b4f,
        0x72d4631346d35561d3a32c680e4a747d888817ea49257e81111be2e52701634c5cb86aacb62c8c62b4f]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 337) (by decide)
      ![0x12b67eea5e682bc611fad8a087452e6ed33d17e751022b9fa2f32dd9d28b84146d7e218f5059e95df9b52,
        0x12b67eea5e682bc611fad8a087452e6ed33d17e751022b9fa2f32dd9d28b84146d7e218f5059e95df9b53,
        0x3f61a2926419c02250ba7e2960f9c511f676969d8cc6e5a5b9be228e7c1a51f97429100e609925161bf1,
        0x3f61a2926419c02250ba7e2960f9c511f676969d8cc6e5a5b9be228e7c1a51f97429100e609925161bf1]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 339) (by decide)
      ![0x4b5f8bfaa73c0feb250bbd718f9a4f1d944242d57999eab424229b8f259f18ebdd0a4d7f03ce55fd1fad2,
        0x4b5f8bfaa73c0feb250bbd718f9a4f1d944242d57999eab424229b8f259f18ebdd0a4d7f03ce55fd1fad3,
        0x71fa23a1b274b265bec287235defbcdc89aa624b801d24655913b3df7bac4e1437da64d2e4d85c45f8e0,
        0x71fa23a1b274b265bec287235defbcdc89aa624b801d24655913b3df7bac4e1437da64d2e4d85c45f8e0]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 355) (by decide)
      ![0x50ad07532ec7b6092aa6be2306d5e58e2f2c2181b213fc84d818434f471a7ab60c47d6554906de374cae0b50a,
        0x50ad07532ec7b6092aa6be2306d5e58e2f2c2181b213fc84d818434f471a7ab60c47d6554906de374cae0b50b,
        0x5ebc7e815332aec25cee6fcba4c6f6f30ebc00349d230c4b92c003d70cf6f6325d3f6773a43754cca817e3d7b,
        0x5ebc7e815332aec25cee6fcba4c6f6f30ebc00349d230c4b92c003d70cf6f6325d3f6773a43754cca817e3d7b]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 365) (by decide)
      ![0x11db20a3752f9cf3f30fb1aa88ab1fd429053b2e4652d122d2989d3728250afe354455637c33f3ce7d2bb14136e2,
        0x11db20a3752f9cf3f30fb1aa88ab1fd429053b2e4652d122d2989d3728250afe354455637c33f3ce7d2bb14136e3,
        0xb827c8a6337b4903ccbc697ba06523476f8763c0a4d00002c940f1b87db8b1298177a58f4cf024b7b31944f9075,
        0xb827c8a6337b4903ccbc697ba06523476f8763c0a4d00002c940f1b87db8b1298177a58f4cf024b7b31944f9075]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 367) (by decide)
      ![0x2c1172543f63c2e9c021237f4c716fa75b4fc8cdf285cc33a14fb313f2dae5f68e32fec484039743c6fc2a4e8834,
        0x2c1172543f63c2e9c021237f4c716fa75b4fc8cdf285cc33a14fb313f2dae5f68e32fec484039743c6fc2a4e8835,
        0x4c4107cabb34e694f38bfbda8fa0b46aeeb7495c6cf668166f363a92ed77562d05f15bdfd1cf29672cdd53e08233,
        0x4c4107cabb34e694f38bfbda8fa0b46aeeb7495c6cf668166f363a92ed77562d05f15bdfd1cf29672cdd53e08233]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 379) (by decide)
      ![0x4fc0b3a2dd722373469fbdffd1382d26c168f338ea4a4f666f252571ccf168364b41c8bffbdf962cec44ebb45cd03f2,
        0x4fc0b3a2dd722373469fbdffd1382d26c168f338ea4a4f666f252571ccf168364b41c8bffbdf962cec44ebb45cd03f3,
        0x771d16f7c69da516c0494ecaa57c8143f1c708ae0ab667108e66d507510e38fc2813ea55372920368a5b963ef68b8ef,
        0x771d16f7c69da516c0494ecaa57c8143f1c708ae0ab667108e66d507510e38fc2813ea55372920368a5b963ef68b8ef]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 381) (by decide)
      ![0x75d7811972de69167b81e0a1495f29b01710034e1a9bbbccf776561cb0023a03653ea4a141e0779a259ed3a6207aeb8,
        0x75d7811972de69167b81e0a1495f29b01710034e1a9bbbccf776561cb0023a03653ea4a141e0779a259ed3a6207aeb9,
        0x1192cc8247cb9d031a45868ab1c8554ad6777e407725ecbc0f4de93b809fbb9ad4aa84e354586896302e74f8904cd263,
        0x1192cc8247cb9d031a45868ab1c8554ad6777e407725ecbc0f4de93b809fbb9ad4aa84e354586896302e74f8904cd263]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 405) (by decide)
      ![0x585be662768c5b7aee94e7e15dd24dabf1a38dae3fc3ce4280c0509cf0ff1d6c7163f56c92eea1f9ca5dd7b68c5b9199f6868,
        0x585be662768c5b7aee94e7e15dd24dabf1a38dae3fc3ce4280c0509cf0ff1d6c7163f56c92eea1f9ca5dd7b68c5b9199f6869,
        0x1e00eadf278cbf6da8a35eb7db2382c1885d14dcca50776a8cc0cc55bb8294ceca2e8460d07136fb5eb1456dbf4c793ed5c01f,
        0x1e00eadf278cbf6da8a35eb7db2382c1885d14dcca50776a8cc0cc55bb8294ceca2e8460d07136fb5eb1456dbf4c793ed5c01f]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 415) (by decide)
      ![0x4a84fba6ba4567452ee756ad3d00a88c1327e1c1d9b7bcba42fbdf425d3ded9b8387e4c8311500bcb56ae774a2e6a25d65df2152,
        0x4a84fba6ba4567452ee756ad3d00a88c1327e1c1d9b7bcba42fbdf425d3ded9b8387e4c8311500bcb56ae774a2e6a25d65df2153,
        0x72790bf6c75b07af3b2ffb4222b18e678aeda1cf1e63616809ba5d901686c678f385b751e6718d4442dff4dcf5e0dae36fd09e4f,
        0x72790bf6c75b07af3b2ffb4222b18e678aeda1cf1e63616809ba5d901686c678f385b751e6718d4442dff4dcf5e0dae36fd09e4f]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 441) (by decide)
      ![0x9392d48c07b20ea0dedf8971d4c641d67c0b3e19bde6914a9e598a014669e54a259ef661f340f9ae098cae3a47edec15c13780c4ad2724,
        0x9392d48c07b20ea0dedf8971d4c641d67c0b3e19bde6914a9e598a014669e54a259ef661f340f9ae098cae3a47edec15c13780c4ad2725,
        0x1a086eef570fb1cb2183a5276b1a66c50eba29fc7e808ac8b95484084084aa744d4405f8fe5175c28d99635b929706134e37c3abddd8416,
        0x1a086eef570fb1cb2183a5276b1a66c50eba29fc7e808ac8b95484084084aa744d4405f8fe5175c28d99635b929706134e37c3abddd8416]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 469) (by decide)
      ![0x1deb0548c0f7cf7b93afc905cab0119432764b2187340e2928896e15f92d27ea1da445251c0b3861349b930a620354e824fd7277bcfbc0c4a835ee,
        0x1deb0548c0f7cf7b93afc905cab0119432764b2187340e2928896e15f92d27ea1da445251c0b3861349b930a620354e824fd7277bcfbc0c4a835ef,
        0xa6a43930f27917fb935831eff8862bba4745a93a2fda6ae0fa399d18b52b462e6717c1d596fd172568b897751847fde306b277fa2793c32709594,
        0xa6a43930f27917fb935831eff8862bba4745a93a2fda6ae0fa399d18b52b462e6717c1d596fd172568b897751847fde306b277fa2793c32709594]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 481) (by decide)
      ![0x1ca3589a3c88715240c456847fe6e46bde3eb09c9e5f6c33eb0cac598be8305f4668d4c35f30dbe9e4e435f1ef589d9ff885a88c092a3844f1646b14e,
        0x1ca3589a3c88715240c456847fe6e46bde3eb09c9e5f6c33eb0cac598be8305f4668d4c35f30dbe9e4e435f1ef589d9ff885a88c092a3844f1646b14f,
        0xa36edbab8844fb19b210f368697bb4a557a2ac3f87915661f79bfe9e9d0482e5e5ff67be19aa2787f0d517aa94b77a585b3c2136637c8847576ddb14,
        0xa36edbab8844fb19b210f368697bb4a557a2ac3f87915661f79bfe9e9d0482e5e5ff67be19aa2787f0d517aa94b77a585b3c2136637c8847576ddb14]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 499) (by decide)
      ![0x27a34266327fa5bdd4a51d24bbffc070e72980888336d47e275e8f12a2c38d0b1c34548f17ae47e2b6cc1110194e70e03ffdd24b8a52bbda5fe4c6642c5e4,
        0x27a34266327fa5bdd4a51d24bbffc070e72980888336d47e275e8f12a2c38d0b1c34548f17ae47e2b6cc1110194e70e03ffdd24b8a52bbda5fe4c6642c5e5,
        0x7ab615a8be5b5a39022f88a3e84e19d3c3229f955936f73259cd3ee99e57ee077ea79977cb39a4cef6c9aa9f944c3cb987217c511f4409c5ada7d15a86d5f,
        0x7ab615a8be5b5a39022f88a3e84e19d3c3229f955936f73259cd3ee99e57ee077ea79977cb39a4cef6c9aa9f944c3cb987217c511f4409c5ada7d15a86d5f]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 505) (by decide)
      ![0x137dcf437b14fba89f2fceac4542c18f38c782da73f2e4e7e25e4b88225dad448ad6e9104749e91f9c9d3f396d078c73c60d0a88d5cfd3e4577ca37b0bcefb2,
        0x137dcf437b14fba89f2fceac4542c18f38c782da73f2e4e7e25e4b88225dad448ad6e9104749e91f9c9d3f396d078c73c60d0a88d5cfd3e4577ca37b0bcefb3,
        0x7da88c3df340492d41d9fb5532017009bc8745459362bcad4bcf1b9d6c9cf400bce4dae763cf4ad4f51b268a8b84f6403a0132ab7e6e0ad2480b3ef0c456f9,
        0x7da88c3df340492d41d9fb5532017009bc8745459362bcad4bcf1b9d6c9cf400bce4dae763cf4ad4f51b268a8b84f6403a0132ab7e6e0ad2480b3ef0c456f9]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 531) (by decide)
      ![0x7871abd8cd66216da76d8355202f567640cf524c4fb4cd16e3d841941e6aaeacfef7f3575567829821bc768b32df2324af3026e6af404aac1b6e5b68466b31bd58e1e,
        0x7871abd8cd66216da76d8355202f567640cf524c4fb4cd16e3d841941e6aaeacfef7f3575567829821bc768b32df2324af3026e6af404aac1b6e5b68466b31bd58e1f,
        0x1c8b0e9e1bf66678ac7fbff4fa276188bd1e57d601ef96421785b1aa295cb9e2d204b479d3a94558da1e84269f7806bea78bd1186e45f2ffdfe351e666fd87970d139,
        0x1c8b0e9e1bf66678ac7fbff4fa276188bd1e57d601ef96421785b1aa295cb9e2d204b479d3a94558da1e84269f7806bea78bd1186e45f2ffdfe351e666fd87970d139]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 549) (by decide)
      ![0x25defcb2972b6b9ee7fd4264cc9e7c3131891741c0fdd27b85c144eb482ac97ca4eccdc94fa4d504b5c8a0e87792efc0e0ba2463230f9e4cc990aff9de75b53a534fdee90,
        0x25defcb2972b6b9ee7fd4264cc9e7c3131891741c0fdd27b85c144eb482ac97ca4eccdc94fa4d504b5c8a0e87792efc0e0ba2463230f9e4cc990aff9de75b53a534fdee91,
        0x14dfa2dbad4fdc2a98c23a0b4237fcc83532291bfaa9e9e75e4b41c71e6285f0d7c6f3d8fac3e8519e38e0b49eb9e5e557f625132b04cffb10b41710c6550efcad76d17ecb,
        0x14dfa2dbad4fdc2a98c23a0b4237fcc83532291bfaa9e9e75e4b41c71e6285f0d7c6f3d8fac3e8519e38e0b49eb9e5e557f625132b04cffb10b41710c6550efcad76d17ecb]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 559) (by decide)
      ![0x4132344fe86f7d2a0f3fa5f08bc2959005c5c51fceec122c39c59d792bb67ede77a9699695ee7b7e6dd49eb9a39c34483773f8a3a3a009a943d10fa5fcf054bef617f22c4c82,
        0x4132344fe86f7d2a0f3fa5f08bc2959005c5c51fceec122c39c59d792bb67ede77a9699695ee7b7e6dd49eb9a39c34483773f8a3a3a009a943d10fa5fcf054bef617f22c4c83,
        0x4471d328dfa3c4a207bc1be6e364e8eb5bac4a68a652c86e6c284157338a92d1a67f4002fe658b4951ccea82143676134a65165235dad71726c767d83de04523c5fb14cb8e23,
        0x4471d328dfa3c4a207bc1be6e364e8eb5bac4a68a652c86e6c284157338a92d1a67f4002fe658b4951ccea82143676134a65165235dad71726c767d83de04523c5fb14cb8e23]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 591) (by decide)
      ![0x77bb9254cfa9b86bd3fd8fab51d268623ca44c71743bcb0a76eacff0aec22cc3e52691f2e0074f8964a7c33443750ff3576e50d3dc2e8e32253c46164b8ad5f1bfcbd61d95f32a49ddee,
        0x77bb9254cfa9b86bd3fd8fab51d268623ca44c71743bcb0a76eacff0aec22cc3e52691f2e0074f8964a7c33443750ff3576e50d3dc2e8e32253c46164b8ad5f1bfcbd61d95f32a49ddef,
        0x57d4d34caee94ef1402637e7f1916ef406d672b4c65020c89e1c97ba172ce8b0e14be37fb00dfec7d2870d1734e85de9387913040a632d4e6b602f76898fe7ec64028f72977532cb2bea,
        0x57d4d34caee94ef1402637e7f1916ef406d672b4c65020c89e1c97ba172ce8b0e14be37fb00dfec7d2870d1734e85de9387913040a632d4e6b602f76898fe7ec64028f72977532cb2bea]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 615) (by decide)
      ![0x7b750a970de7f8c8aca253c02ac3b2647a8e621336a58d9f2fad3db640d28d900d1dceada29bbdd945b573b8b009b14b026dbcb5f4f9b1a56cc846715e264dc35403ca4535131fe7b0e950aede,
        0x7b750a970de7f8c8aca253c02ac3b2647a8e621336a58d9f2fad3db640d28d900d1dceada29bbdd945b573b8b009b14b026dbcb5f4f9b1a56cc846715e264dc35403ca4535131fe7b0e950aedf,
        0xf4c277de0ff811cd7f30f6b54aebbcc5830b9f93afb4f5c3941f37a2ac6b8b90cad8f906c9400293609f1b5309d1d63545ecf829c3af2df5c9f9d0c1a33dd752ad6f0cfeb3881ff07bee432f1,
        0xf4c277de0ff811cd7f30f6b54aebbcc5830b9f93afb4f5c3941f37a2ac6b8b90cad8f906c9400293609f1b5309d1d63545ecf829c3af2df5c9f9d0c1a33dd752ad6f0cfeb3881ff07bee432f1]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 619) (by decide)
      ![0x5ce1b93f429fd0976e238187f3df4a4c5c369ba09e2934d7950db6bef7ccdddc420d19744f16a6568f22e98b0423bbb33ef7d6db0a9eb2c947905d96c3a3252fbcfe181c476e90bf942fc9d873a,
        0x5ce1b93f429fd0976e238187f3df4a4c5c369ba09e2934d7950db6bef7ccdddc420d19744f16a6568f22e98b0423bbb33ef7d6db0a9eb2c947905d96c3a3252fbcfe181c476e90bf942fc9d873b,
        0x7006a2b637160ba54b9f37ce710090e64e12aa712bc2312ae8968d64efe5409bad2f0efbc8bcf9f3d13df70f4b5d902a7f726b16917548c43d48e5548726709008e73ecf9d2a5d068ec6d45600f,
        0x7006a2b637160ba54b9f37ce710090e64e12aa712bc2312ae8968d64efe5409bad2f0efbc8bcf9f3d13df70f4b5d902a7f726b16917548c43d48e5548726709008e73ecf9d2a5d068ec6d45600f]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 645) (by decide)
      ![0x14b5ccd49e8572058ab7d212d4113ba79f3c9e3445f8630398d3ac8b11c412f3cbc575f8bddb4d93d2f26cb6ef47eba8f4f3d208e2344d72c6703187e88b1e4f3e7977220ad212fb546813a85e4acceb4a,
        0x14b5ccd49e8572058ab7d212d4113ba79f3c9e3445f8630398d3ac8b11c412f3cbc575f8bddb4d93d2f26cb6ef47eba8f4f3d208e2344d72c6703187e88b1e4f3e7977220ad212fb546813a85e4acceb4b,
        0xd1e6f033fb24dc4ae122ac5ff1b4056bce4145f74b1640301e53966241f18958f101688c12babbbb377757520c45a023c6a463e0919a729e03009a34bbe8a09cf5a80b63fe8d5121d48ec937f303d9e2d,
        0xd1e6f033fb24dc4ae122ac5ff1b4056bce4145f74b1640301e53966241f18958f101688c12babbbb377757520c45a023c6a463e0919a729e03009a34bbe8a09cf5a80b63fe8d5121d48ec937f303d9e2d]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 649) (by decide)
      ![0x5c7f06cc5767ef5595722fa527b43296e3093caa632cf6dd156312f483efde89d3c8e79f271d19685a62e393e79c4f2e45efdf04bd231aa2edbcd31954f2431da530b79297d13aa6abdf9ba8cd83f8e80,
        0x5c7f06cc5767ef5595722fa527b43296e3093caa632cf6dd156312f483efde89d3c8e79f271d19685a62e393e79c4f2e45efdf04bd231aa2edbcd31954f2431da530b79297d13aa6abdf9ba8cd83f8e81,
        0x164afa9487c850d9b060899750f50cf4235d3ad9bcde2276568e43b1bf77fb61ff5042470fae8561861a85d7c389082bfe1b7fbbf63709c5a9b911ecf66d72eb10bcc2bc2ba64418366c284f84a57d49a0,
        0x164afa9487c850d9b060899750f50cf4235d3ad9bcde2276568e43b1bf77fb61ff5042470fae8561861a85d7c389082bfe1b7fbbf63709c5a9b911ecf66d72eb10bcc2bc2ba64418366c284f84a57d49a0]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 651) (by decide)
      ![0x645cd0d9fc833e876d22430a7ecbd1be904e5d1715ceba78f5aed3f8d311eaf460b7743a4ac62c686f6163463525c2eed062f5788cb1fcb75af1e5d73a8e8ba72097d8bd37e50c244b6e17cc13f9b0b3a26,
        0x645cd0d9fc833e876d22430a7ecbd1be904e5d1715ceba78f5aed3f8d311eaf460b7743a4ac62c686f6163463525c2eed062f5788cb1fcb75af1e5d73a8e8ba72097d8bd37e50c244b6e17cc13f9b0b3a27,
        0x26d639a099904508ee0348fcb1554142dd096471619ffee770687f15efd891492919281e7ddc32a5b9da54c3bbe7814989492891bf7a8fe160ee77ff9868e2690bb4282aa8d3f12c07710a20999059c6b65,
        0x26d639a099904508ee0348fcb1554142dd096471619ffee770687f15efd891492919281e7ddc32a5b9da54c3bbe7814989492891bf7a8fe160ee77ff9868e2690bb4282aa8d3f12c07710a20999059c6b65]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 661) (by decide)
      ![0x1786083138b62ab26a4ac40211bab901f1cdaeeeb7c443e05dc6346d0dbda0ccb3c915f8d9e4ae1a1a4096161d49e6c7ea24f34cc16f6c2d8b18ee81f088fb5ddd6ce3e02757621008d49593551b472304187a,
        0x1786083138b62ab26a4ac40211bab901f1cdaeeeb7c443e05dc6346d0dbda0ccb3c915f8d9e4ae1a1a4096161d49e6c7ea24f34cc16f6c2d8b18ee81f088fb5ddd6ce3e02757621008d49593551b472304187b,
        0x4ebc1707e8952bdf0cad7f3fae6519b63350768d0732d7358508821ab3e3a4a1f58c2af325fd06f648049bd82fe933d50c6be14971f3561044286b3ad3382c5b82b31b66299d7f3fad4c3ef52a45f83a0f5c9,
        0x4ebc1707e8952bdf0cad7f3fae6519b63350768d0732d7358508821ab3e3a4a1f58c2af325fd06f648049bd82fe933d50c6be14971f3561044286b3ad3382c5b82b31b66299d7f3fad4c3ef52a45f83a0f5c9]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 717) (by decide)
      ![0x329204ae0ba57baa443d73ca6e8e25e6d79522afa631b1f4d589f51579f2681d2286ffe88dc063e4948f99ba9e57667c4a49f180ec45ffd8512e0593e7aa2be46acbe363197d512a7ad9e91c5d94f3af089577a9741d4812530,
        0x329204ae0ba57baa443d73ca6e8e25e6d79522afa631b1f4d589f51579f2681d2286ffe88dc063e4948f99ba9e57667c4a49f180ec45ffd8512e0593e7aa2be46acbe363197d512a7ad9e91c5d94f3af089577a9741d4812531,
        0x17f7383aff8ec72ce8b7d25ac84f100dd9b978de94e912ca74fe7cb1e881e291a2ad34c1987fbcda53bcce20740b811ccf7296cf7f8660cb2d516251e045e34f9fcb94d225ca5ec7a766ec023c84d692fb45cd38dc7fd7073bfb,
        0x17f7383aff8ec72ce8b7d25ac84f100dd9b978de94e912ca74fe7cb1e881e291a2ad34c1987fbcda53bcce20740b811ccf7296cf7f8660cb2d516251e045e34f9fcb94d225ca5ec7a766ec023c84d692fb45cd38dc7fd7073bfb]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 727) (by decide)
      ![0x4a8170e52c8b26790faa67f7cd631fdc0717d8096aaf3b83cb6694228887e8dee2c052a0bb5da4818a0ed448499992122b70518125badd054a03477b17e111442966d3c1dcf556901be8e03bf8c6b3efe655f09e64d134a70e8152,
        0x4a8170e52c8b26790faa67f7cd631fdc0717d8096aaf3b83cb6694228887e8dee2c052a0bb5da4818a0ed448499992122b70518125badd054a03477b17e111442966d3c1dcf556901be8e03bf8c6b3efe655f09e64d134a70e8153,
        0x72cd1bb313d683431e08188e78e6b637df0b2ac1d92d1112bf6edb82b990f4de8758feb8859a4d5e5ac59c0571818ea039a35a7ab259a11d7f1ae17b2f099d41db76fd4888b49b8354d0fbec6d671e71181078c2c16bc8cdd8b34f,
        0x72cd1bb313d683431e08188e78e6b637df0b2ac1d92d1112bf6edb82b990f4de8758feb8859a4d5e5ac59c0571818ea039a35a7ab259a11d7f1ae17b2f099d41db76fd4888b49b8354d0fbec6d671e71181078c2c16bc8cdd8b34f]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 741) (by decide)
      ![0x4f6f1e07ddc6c79447603b9246541869de680033a752b1773faa80f04213ea749f244e456dbb4b0a6c4d78b4fbc330f7cb47ac8d9434b76da89c893e4b95f21083c0557f3ba352b97300059ee5860a98927701b88a78d8eef81e3dbc8,
        0x4f6f1e07ddc6c79447603b9246541869de680033a752b1773faa80f04213ea749f244e456dbb4b0a6c4d78b4fbc330f7cb47ac8d9434b76da89c893e4b95f21083c0557f3ba352b97300059ee5860a98927701b88a78d8eef81e3dbc9,
        0x210c4d37f534e7d92b6b9818b94c3b80b608de55638b43ec5c7f895d975d9bd5af2ab479cdacd97f465015eb3d1e1e2f35ea0298bfa6cd6ce78b553d6af66eba6ea47f8e8df0b471aa9ec41b40770ca7460675b526f9cb2bfb2c8c210,
        0x210c4d37f534e7d92b6b9818b94c3b80b608de55638b43ec5c7f895d975d9bd5af2ab479cdacd97f465015eb3d1e1e2f35ea0298bfa6cd6ce78b553d6af66eba6ea47f8e8df0b471aa9ec41b40770ca7460675b526f9cb2bfb2c8c210]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 745) (by decide)
      ![0x1a002dd2d0931cd5cd77ad441d0b17428beebdbcc55dbac1e82462b7dc8d4e40f6426dfd7863d91f459b39fd32c3649b0d32fe73668be26f187afed909bc09cac4efb518905e0d76ea8cf6f5df450ba342e08ad7baceace3242d2ed0016,
        0x1a002dd2d0931cd5cd77ad441d0b17428beebdbcc55dbac1e82462b7dc8d4e40f6426dfd7863d91f459b39fd32c3649b0d32fe73668be26f187afed909bc09cac4efb518905e0d76ea8cf6f5df450ba342e08ad7baceace3242d2ed0017,
        0x1dcb16b97d9cf2a2ed7f13c790da3da51ca67092bf15699b852130a3b08fa6aace5cd3907af27efe34383bf46e00986401d8bf7070b1fdf93d78272ce9cd5597c43714321287665aa3f5243994e296f16c278f23fadd153ce6fa75a34ef,
        0x1dcb16b97d9cf2a2ed7f13c790da3da51ca67092bf15699b852130a3b08fa6aace5cd3907af27efe34383bf46e00986401d8bf7070b1fdf93d78272ce9cd5597c43714321287665aa3f5243994e296f16c278f23fadd153ce6fa75a34ef]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 801) (by decide)
      ![0x7756ccf90967884fe129d6bd0be70e0286048e3543015f67e165fa06167371d65f056004a28d9d1348bce4f0b4455f35b12cd236b3ea88b43c9cf44b22e6c514801a83e9ae3b39a1817e9a1f9bea030ab1c4818501c39f42f5ae521fc8479a427ccdabb8,
        0x7756ccf90967884fe129d6bd0be70e0286048e3543015f67e165fa06167371d65f056004a28d9d1348bce4f0b4455f35b12cd236b3ea88b43c9cf44b22e6c514801a83e9ae3b39a1817e9a1f9bea030ab1c4818501c39f42f5ae521fc8479a427ccdabb9,
        0xd40a87be845bf22cc041f6d682052490e6853b771e98df0e6c4e455ec3f5cad758388eddadeae334d9acf7932a621c5764d02c9ba8e1195327bcd66cb31d5ed6edc4706bad4ebf0dea89c8d9c3ec65e3bb72859c24928105adbe080cd13f6885f78540ac,
        0xd40a87be845bf22cc041f6d682052490e6853b771e98df0e6c4e455ec3f5cad758388eddadeae334d9acf7932a621c5764d02c9ba8e1195327bcd66cb31d5ed6edc4706bad4ebf0dea89c8d9c3ec65e3bb72859c24928105adbe080cd13f6885f78540ac]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 805) (by decide)
      ![0xe48034a8ac4a20ee2d71a07045c625d658fa7fbb9e294265cf3280e1ad10b365e6037ab6bc7a1f4a28bdd856d06e9221319bf66321125d82da86ef4514be178f5b57b019e9b3422d61c0533ce990a51e777f97c69ae918e8838163ad1dc1148d454b0049c,
        0xe48034a8ac4a20ee2d71a07045c625d658fa7fbb9e294265cf3280e1ad10b365e6037ab6bc7a1f4a28bdd856d06e9221319bf66321125d82da86ef4514be178f5b57b019e9b3422d61c0533ce990a51e777f97c69ae918e8838163ad1dc1148d454b0049d,
        0x8be20dc99a3dcd838c7133a6d1201b8005fe4e22bc95b2b2a767fd4d210f52ac7a795f65d3a8313378715bf41f2d3dcac8612184d4ef2d3e0bf6a387b3230572e9bea7978d52bc212caff9b953536a4f511c9fe800760122d973238c706cef1664ec11f45,
        0x8be20dc99a3dcd838c7133a6d1201b8005fe4e22bc95b2b2a767fd4d210f52ac7a795f65d3a8313378715bf41f2d3dcac8612184d4ef2d3e0bf6a387b3230572e9bea7978d52bc212caff9b953536a4f511c9fe800760122d973238c706cef1664ec11f45]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 807) (by decide)
      ![0x2b5bba12ffe121322d4046c1c34a7d8e5ea8dd5da0e22986fbaa790d9394c32d997285e4af88e41610cb7e3c98445e18042fc3f420187a22193c7ed308682711f527a14e99b4c329c9b09e55df61944705babb157a71be52c3836202b44c8487ff485ddad4,
        0x2b5bba12ffe121322d4046c1c34a7d8e5ea8dd5da0e22986fbaa790d9394c32d997285e4af88e41610cb7e3c98445e18042fc3f420187a22193c7ed308682711f527a14e99b4c329c9b09e55df61944705babb157a71be52c3836202b44c8487ff485ddad5,
        0x58aa46579ff9b25913e28ba83c28e518fb24279cab9489b4fc363b78b5ede57d5cb12972033850971f3b0acd01159c91f60442206f8939a880b350dcf8e90a1cc04e948d3abea7b7ad1edc6c3f2d9129d539e424df18a7143c15d147c89a4d9ff9ea62551b,
        0x58aa46579ff9b25913e28ba83c28e518fb24279cab9489b4fc363b78b5ede57d5cb12972033850971f3b0acd01159c91f60442206f8939a880b350dcf8e90a1cc04e948d3abea7b7ad1edc6c3f2d9129d539e424df18a7143c15d147c89a4d9ff9ea62551b]
      (by decide +kernel) (by decide +kernel)
  · exact W_test (w := 811) (by decide)
      ![0x5516e854e0399b45870ef5b6af35861afb992f557c9a0948fbf18b3b3b5a9b6a0089a4a75ce9dc19fc67371e51bc240a4b1a2f458d250243d8a78ece63f983b973ae525910056d95adcdcd18fdf1290593eaaf499df5861acf56daf70e1a2d99c072a1768aa,
        0x5516e854e0399b45870ef5b6af35861afb992f557c9a0948fbf18b3b3b5a9b6a0089a4a75ce9dc19fc67371e51bc240a4b1a2f458d250243d8a78ece63f983b973ae525910056d95adcdcd18fdf1290593eaaf499df5861acf56daf70e1a2d99c072a1768ab,
        0x54f62ee473f46fd67d7e9e945382f5adf15401f799c9070bc8812f2a96e1c5f45f9ba4cfb64b307963959b8de0011760cedf909fb7306e88007b1d9a9c69e0cd26df325d9fa2fa3876954f48113d0e09399ef802a8fb5af41ca29797ebe6bf62fce27746f2b,
        0x54f62ee473f46fd67d7e9e945382f5adf15401f799c9070bc8812f2a96e1c5f45f9ba4cfb64b307963959b8de0011760cedf909fb7306e88007b1d9a9c69e0cd26df325d9fa2fa3876954f48113d0e09399ef802a8fb5af41ca29797ebe6bf62fce27746f2b]
      (by decide +kernel) (by decide +kernel)

/-- Sufficient factorization criterion. The factors need not be coprime. -/
theorem from_factors {k t w : ℕ} (hk : 0 < k) (e : k = t*w)
    (ht : (t ∈ ({3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31,
        33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61,
        63, 65, 67, 69, 71, 73, 75, 77, 79, 81, 83, 85, 87, 89, 91,
        93, 95, 99, 101, 105, 107, 111, 113, 115, 117, 119, 123, 125, 129, 131,
        133, 135, 137, 141, 143, 145, 147, 153, 155, 159, 161, 165, 169, 171, 175,
        177, 183, 185, 189, 195, 209, 257, 401, 513, 641, 1281, 1353, 1601, 2049, 2081} : Finset ℕ) ∨ ∃ r : ℕ, t = 2^(r+1) + 1))
    (hw : w ∈ ({3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31,
        33, 37, 39, 41, 43, 45, 49, 51, 55, 57, 61, 63, 69, 75, 79,
        85, 87, 91, 97, 99, 115, 117, 121, 129, 135, 139, 141, 145, 147, 157,
        159, 169, 175, 177, 181, 187, 195, 199, 205, 225, 229, 231, 255, 261, 265,
        285, 289, 297, 301, 307, 309, 313, 327, 331, 337, 339, 355, 365, 367, 379,
        381, 405, 415, 441, 469, 481, 499, 505, 531, 549, 559, 591, 615, 619, 645,
        649, 651, 661, 717, 727, 741, 745, 801, 805, 807, 811} : Finset ℕ)) :
    ∃ M, Hadamard.IsHadamard' (n := 4 * k) M := by
  have : NeZero t := ⟨by rintro rfl; simp at e; omega⟩
  have : NeZero w := ⟨by rintro rfl; simp at e; omega⟩
  subst k
  apply combine _ (wTable hw)
  rcases ht with ht | ⟨r, hr⟩
  · exact tTable ht
  · rw [pow_succ, Nat.mul_two] at hr
    subst t
    obtain ⟨a, b, pm, h⟩ := golay r
    exact pair_T a b pm (fun F hF => by rw [h, hF, mul_zero])

/- The two prime-power exclusions already suffice for this interval. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem below_five_hundred :
    ∀ i : Fin 500, 251 ≤ i.val → ¬ i.val.Prime → i.val % 4 = 3 →
      ¬ IsPrimePow (4 * i.val - 1) → ¬ IsPrimePow (2 * i.val - 1) →
      i.val ∈ ({259, 267, 275, 287, 295, 299, 303, 319, 335, 343,
        391, 403, 423, 435, 451, 455, 459, 475} : Finset ℕ) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem early_matrix {k : ℕ} (lo : 251 ≤ k) (hi : k < 500) (hc : ¬ k.Prime)
    (hm : k % 4 = 3) (h4 : ¬ IsPrimePow (4 * k - 1)) (h2 : ¬ IsPrimePow (2 * k - 1)) :
    ∃ M, Hadamard.IsHadamard' (n := 4 * k) M := by
  have h := below_five_hundred ⟨k, hi⟩ lo hc hm h4 h2
  change k ∈ ({259, 267, 275, 287, 295, 299, 303, 319, 335, 343,
      391, 403, 423, 435, 451, 455, 459, 475} : Finset ℕ) at h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact from_factors (t := 7) (w := 37) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact from_factors (t := 89) (w := 3) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact from_factors (t := 5) (w := 55) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact from_factors (t := 7) (w := 41) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact from_factors (t := 59) (w := 5) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact from_factors (t := 13) (w := 23) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact from_factors (t := 101) (w := 3) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact from_factors (t := 11) (w := 29) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact from_factors (t := 67) (w := 5) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact from_factors (t := 7) (w := 49) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact from_factors (t := 17) (w := 23) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact from_factors (t := 13) (w := 31) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact from_factors (t := 47) (w := 9) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact from_factors (t := 15) (w := 29) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact from_factors (t := 11) (w := 41) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact from_factors (t := 65) (w := 7) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact from_factors (t := 9) (w := 51) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)
  · exact from_factors (t := 19) (w := 25) (by decide) rfl
      (Or.inl (by decide +kernel)) (by decide +kernel)

/-- Normalize on one coordinate, discard this coordinate and any one column.
Every retained pair differs in exactly 2k positions. -/
theorem puncture {k : ℕ} (hk : 0 < k) (H : ∃ M, Hadamard.IsHadamard' (n := 4 * k) M) :
    ∃ c : Fin (4 * k - 1) → Fin (4 * k - 1) → Bool, ∀ i j, i ≠ j →
      2 * k ≤ (univ.filter fun x => c i x ≠ c j x).card := by
  classical
  obtain ⟨M, h⟩ := H
  let e := Fintype.equivOfCardEq (α := Option (Fin (4 * k - 1))) (β := Fin (4 * k))
    (by rw [Fintype.card_option, Fintype.card_fin, Fintype.card_fin]; omega)
  let a := fun i : Fin (4 * k - 1) => e (some i)
  let f := fun (i : Fin (4 * k - 1)) (x : Fin (4 * k)) => M (e none) (a i) * M x (a i)
  have pm (i x) : f i x = 1 ∨ f i x = -1 := by
    have hu := h.1 (e none) (a i)
    have hv := h.1 x (a i)
    simp only [mem_insert, mem_singleton] at hu hv
    rcases hu with hu | hu <;> rcases hv with hv | hv <;> norm_num [f, hu, hv]
  have first (i) : f i (e none) = 1 := by
    have hu := h.1 (e none) (a i)
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with hu | hu <;> norm_num [f, hu]
  let c := fun i x => decide (f i (a x) = 1)
  refine ⟨c, ?_⟩
  intro i j hij
  have ne : a i ≠ a j := fun H => hij (Option.some.inj (e.injective H))
  have raw : ∑ x, M x (a i) * M x (a j) = 0 := by
    simpa [Matrix.mul_apply, Matrix.natCast_apply, ne] using congrFun (congrFun h.2 (a i)) (a j)
  have dot : ∑ x, f i x * f j x = 0 := by
    simp only [f, mul_mul_mul_comm (M (e none) (a i)) _ (M (e none) (a j)), ← mul_sum,
      raw, mul_zero]
  rw [← Equiv.sum_comp e, Fintype.sum_option, first, first, one_mul] at dot
  have term (x) : (if c i x ≠ c j x then (1:ℝ) else 0) * 2 =
      1 - f i (a x) * f j (a x) := by
    rcases pm i (a x) with u | u <;> rcases pm j (a x) with v | v <;> norm_num [c, u, v]
  have card : ((univ.filter fun x => c i x ≠ c j x).card : ℝ) * 2 = (4 * k : ℕ) := by
    rw [natCast_card_filter, sum_mul, sum_congr rfl (fun x _ => term x), sum_sub_distrib]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [Nat.cast_sub (by omega : 1 ≤ 4 * k), Nat.cast_one]
    change 1 + ∑ x, f i (a x) * f j (a x) = 0 at dot
    linarith
  have eq : (univ.filter fun x => c i x ≠ c j x).card * 2 = 4 * k := by exact_mod_cast card
  omega

theorem main : H1 → H2 → OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R3_H2_R1_H2_R1_H2_R1.H2 := by
  intro h₁ h₂ k lo hc h4 h2 hq ht hodd h9 h643 hm
  have hk : 0 < k := by omega
  by_cases hi : k < 500
  · exact puncture hk (early_matrix lo hi hc hm h4 h2)
  by_cases prod : (∃ t w : ℕ, k = t*w ∧
      (t ∈ ({3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31,
        33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61,
        63, 65, 67, 69, 71, 73, 75, 77, 79, 81, 83, 85, 87, 89, 91,
        93, 95, 99, 101, 105, 107, 111, 113, 115, 117, 119, 123, 125, 129, 131,
        133, 135, 137, 141, 143, 145, 147, 153, 155, 159, 161, 165, 169, 171, 175,
        177, 183, 185, 189, 195, 209, 257, 401, 513, 641, 1281, 1353, 1601, 2049, 2081} : Finset ℕ) ∨ ∃ r : ℕ, t = 2^(r+1) + 1) ∧
      w ∈ ({3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31,
        33, 37, 39, 41, 43, 45, 49, 51, 55, 57, 61, 63, 69, 75, 79,
        85, 87, 91, 97, 99, 115, 117, 121, 129, 135, 139, 141, 145, 147, 157,
        159, 169, 175, 177, 181, 187, 195, 199, 205, 225, 229, 231, 255, 261, 265,
        285, 289, 297, 301, 307, 309, 313, 327, 331, 337, 339, 355, 365, 367, 379,
        381, 405, 415, 441, 469, 481, 499, 505, 531, 549, 559, 591, 615, 619, 645,
        649, 651, 661, 717, 727, 741, 745, 801, 805, 807, 811} : Finset ℕ))
  · obtain ⟨t, w, e, hT, hW⟩ := prod
    exact puncture hk (from_factors hk e hT hW)
  by_cases h3 : 3 ∣ k
  · exact h₁ k (by omega) hc h4 h2 hq ht hodd h9 h643 hm h3 prod
  · exact h₂ k (by omega) hc h4 h2 hq ht hodd h9 h643 hm h3 prod

end OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R3_H2_R1_H2_R1_H2_R1_H2_R1
