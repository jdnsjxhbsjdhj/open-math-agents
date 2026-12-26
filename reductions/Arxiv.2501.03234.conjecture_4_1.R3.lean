import FormalConjectures.Arxiv.«2501.03234».ArithmeticSumS
import Mathlib

/-
# An exact difference of two product counts for the arithmetic theta sum

Author: Ethan
Credit: @Ethant35

For an odd prime p let U and V partition the odd least residues according
as their inverses are odd or even. Write μ(z) = [z ∈ U] - [-z ∈ U].
For D equal to U or V, Q(D) counts ordered pairs from D whose product is
in U, minus those whose product is in -U.

The unconditional identity below is S(p) = 2 * (Q(U) - Q(V)).
Inverting a row turns a product into a quotient. Transposing the two
variables averages its sign with the sign of its inverse. The resulting
weight is μ. Inversion permutes U, and negated inversion permutes V.
The two mixed rectangles cancel exactly by commutativity.

The finite premise is identical to the already verified R1.H1.
The other premises are separate estimates on the two product counts.
They do not use the theta sum, its floor functions, or one another.
The target refers to Conjecture 4.1 of arXiv:2501.03234v1.

For numerical evidence, cyclic autocorrelation via a primitive root and
rounded FFTs gave both bounds at all primes in [100000,135000] and 584
sampled primes between 135000 and a million. The FFT agreed with direct
integer enumeration at all primes from 7 through 5200. These checks are
not used as proofs. The two estimates for large primes remain conjectural.
-/

open Finset

namespace OMA.R_Arxiv_2501_03234_conjecture_4_1_R3

-- Credit: @rickmanelius for the finite range, proved in the merged R1.H1 file.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/reductions/Arxiv.2501.03234.conjecture_4_1.R1.lean#L34-L35 (via LTS Wiki)
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5 < p → p < 100000 → (p : ℤ) < Arxiv.«2501.03234».S p

/-- Products of two elements of the inverse-stable part. -/
def H2 : Prop := ∀ (p : ℕ) [Fact p.Prime], 100000 ≤ p →
  let U := (univ : Finset (ZMod p)).filter fun x => Odd x.val ∧ Odd (x⁻¹).val
  let μ := fun z : ZMod p =>
    (if z ∈ U then (1 : ℤ) else 0) - (if -z ∈ U then 1 else 0)
  (p : ℤ) < ∑ x ∈ U, ∑ y ∈ U, μ (x * y)

/-- Products of two elements of the part stable under negated inversion. -/
def H3 : Prop := ∀ (p : ℕ) [Fact p.Prime], 100000 ≤ p →
  let U := (univ : Finset (ZMod p)).filter fun x => Odd x.val ∧ Odd (x⁻¹).val
  let V := (univ : Finset (ZMod p)).filter fun x => Odd x.val ∧ ¬ Odd (x⁻¹).val
  let μ := fun z : ZMod p =>
    (if z ∈ U then (1 : ℤ) else 0) - (if -z ∈ U then 1 else 0)
  2 * (∑ x ∈ V, ∑ y ∈ V, μ (x * y)) ≤ (p : ℤ)

section
variable {p : ℕ} [Fact p.Prime]

-- Credit: @connoranderson and @ordinarybob for the correlation lemmas.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/146410 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/reductions/Arxiv.2501.03234.conjecture_4_1.R1.H2.R1.lean#L491-L496 (via LTS Wiki)
private theorem nonzero_cast {a : ℕ} (ha : a ∈ Ico 1 p) : (a : ZMod p) ≠ 0 := by
  intro equal
  obtain ⟨pos, lt⟩ := mem_Ico.mp ha
  have value := congrArg ZMod.val equal
  rw [ZMod.val_natCast_of_lt lt, ZMod.val_zero] at value
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/reductions/Arxiv.2501.03234.conjecture_4_1.R1.H2.R1.lean#L498-L510 (via LTS Wiki)
private theorem interval_sum (f : ZMod p → ℤ) (zero : f 0 = 0) :
    ∑ a ∈ Ico 1 p, f (a : ZMod p) = ∑ x : ZMod p, f x := by
  have covered : (Ico 1 p).image (fun a : ℕ => (a : ZMod p)) = univ.erase 0 := by
    ext x
    simp only [mem_image, mem_erase, mem_univ, and_true]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact nonzero_cast ha
    · intro hx; exact ⟨x.val, mem_Ico.mpr ⟨ZMod.val_pos.mpr hx, x.val_lt⟩, ZMod.natCast_zmod_val x⟩
  have injective : ∀ ⦃a : ℕ⦄, a ∈ Ico 1 p → ∀ ⦃b : ℕ⦄, b ∈ Ico 1 p →
      (a : ZMod p) = (b : ZMod p) → a = b := by
    intro a ha b hb equal
    simpa only [ZMod.val_natCast_of_lt (mem_Ico.mp ha).2, ZMod.val_natCast_of_lt (mem_Ico.mp hb).2] using congrArg ZMod.val equal
  rw [← sum_erase_add univ f (mem_univ 0), zero, add_zero, ← covered, sum_image injective]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/reductions/Arxiv.2501.03234.conjecture_4_1.R1.H2.R1.lean#L512-L517 (via LTS Wiki)
private theorem odd_neg (odd : Odd p) {x : ZMod p} (hx : x ≠ 0) : Odd (-x).val ↔ ¬ Odd x.val := by
  have : NeZero x := ⟨hx⟩
  rw [ZMod.val_neg_of_ne_zero]
  have bound := x.val_lt
  simp only [Nat.odd_iff] at odd ⊢
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/reductions/Arxiv.2501.03234.conjecture_4_1.R1.H2.R1.lean#L519-L527 (via LTS Wiki)
private theorem weight_neg (odd : Odd p) (w : ZMod p → ℤ)
    (coeff : ∀ x, w x = if x = 0 then 0 else (-1)^x.val) (x : ZMod p) : w (-x) = - w x := by
  by_cases hx : x = 0
  · simp [hx, coeff]
  have : NeZero x := ⟨hx⟩
  rw [coeff, coeff, if_neg (neg_ne_zero.mpr hx), if_neg hx, ZMod.val_neg_of_ne_zero]
  have powers : (-1 : ℤ)^(p-x.val) * (-1)^x.val = -1 := by
    rw [← pow_add, Nat.sub_add_cancel x.val_lt.le, odd.neg_one_pow]
  rcases neg_one_pow_eq_or ℤ x.val with h | h <;> rw [h] at powers ⊢ <;> linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/reductions/Arxiv.2501.03234.conjecture_4_1.R1.H2.R1.lean#L529-L535 (via LTS Wiki)
private theorem floor_sign {modulus : ℕ} (odd : Odd modulus) (a j : ℕ) :
    (-1 : ℤ)^(a*j/modulus) = (-1)^(a*j) * (-1)^(a*j%modulus) := by
  have product : (-1 : ℤ)^(a*j%modulus) * (-1)^(a*j/modulus) = (-1)^(a*j) := calc
    _ = (-1 : ℤ)^(a*j%modulus) * ((-1 : ℤ)^modulus)^(a*j/modulus) := by rw [odd.neg_one_pow]
    _ = _ := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  rw [← product]
  rcases neg_one_pow_eq_or ℤ (a*j%modulus) with h | h <;> rw [h] <;> ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/reductions/Arxiv.2501.03234.conjecture_4_1.R1.H2.R1.lean#L537-L549 (via LTS Wiki)
private theorem summand (odd : Odd p) (w : ZMod p → ℤ)
    (coeff : ∀ x, w x = if x = 0 then 0 else (-1)^x.val)
    {a j : ℕ} (ha : a ∈ Ico 1 p) (hj : j ∈ Ico 1 p) :
    (-1 : ℤ)^(j+1+⌊(a*j : ℚ)/p⌋₊) =
      if Odd a then -w ((a : ZMod p)*j) else -(w j * w ((a : ZMod p)*j)) := by
  have nz := mul_ne_zero (nonzero_cast ha) (nonzero_cast hj)
  have floorEq : ⌊(a*j : ℚ)/p⌋₊ = a*j/p := by rw [← Nat.cast_mul, Nat.floor_div_eq_div]
  rw [floorEq, pow_add, pow_succ, floor_sign odd, pow_mul, coeff, coeff,
    if_neg nz, if_neg (nonzero_cast hj), ZMod.val_natCast_of_lt (mem_Ico.mp hj).2, ← Nat.cast_mul, ZMod.val_natCast]
  by_cases parity : Odd a
  · rw [if_pos parity, parity.neg_one_pow]
    rcases neg_one_pow_eq_or ℤ j with h | h <;> rw [h] <;> ring
  · rw [if_neg parity, (Nat.not_odd_iff_even.mp parity).neg_one_pow, one_pow]; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/reductions/Arxiv.2501.03234.conjecture_4_1.R1.H2.R1.lean#L551-L554 (via LTS Wiki)
private theorem corr_neg (w row : ZMod p → ℤ) (neg : ∀ x, w (-x) = -w x)
    (corr : ∀ a, row a = ∑ x : ZMod p, w x * w (a*x)) (a : ZMod p) : row (-a) = -row a := by
  rw [corr, corr]
  simp_rw [neg_mul, neg, mul_neg, sum_neg_distrib]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/reductions/Arxiv.2501.03234.conjecture_4_1.R1.H2.R1.lean#L556-L565 (via LTS Wiki)
private theorem corr_inv (w row : ZMod p → ℤ)
    (corr : ∀ a, row a = ∑ x : ZMod p, w x * w (a*x)) (a : ZMod p) : row a⁻¹ = row a := by
  by_cases ha : a = 0
  · simp [ha]
  rw [corr, corr]
  symm
  apply Fintype.sum_equiv (Equiv.mulLeft₀ a ha)
  intro x
  change w x * w (a*x) = w (a*x) * w (a⁻¹*(a*x))
  rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul, mul_comm]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/reductions/Arxiv.2501.03234.conjecture_4_1.R1.H2.R1.lean#L567-L607 (via LTS Wiki)
private theorem theta_bridge (odd : Odd p) (w row : ZMod p → ℤ)
    (coeff : ∀ x, w x = if x = 0 then 0 else (-1)^x.val)
    (corr : ∀ a, row a = ∑ x : ZMod p, w x * w (a*x)) :
    Arxiv.«2501.03234».S p = ∑ a : ZMod p, if Odd a.val then row a else 0 := by
  classical
  have zero : w 0 = 0 := by simp [coeff]
  have neg := weight_neg odd w coeff
  have total : ∑ x : ZMod p, w x = 0 := by
    have reindex := (neg_involutive : Function.Involutive (fun x : ZMod p => -x)).bijective.sum_comp w
    simp_rw [neg, sum_neg_distrib] at reindex
    omega
  let contribution (a : ZMod p) : ℤ := if Odd a.val ∨ a = 0 then 0 else -row a
  unfold Arxiv.«2501.03234».S
  calc
    _ = ∑ a ∈ Ico 1 p, contribution (a : ZMod p) := by
      apply sum_congr rfl
      intro a ha
      have nza := nonzero_cast ha
      have av := ZMod.val_natCast_of_lt (mem_Ico.mp ha).2
      unfold Arxiv.«2501.03234».S'
      by_cases parity : Odd a
      · calc
          _ = ∑ j ∈ Ico 1 p, -w ((a : ZMod p)*j) := sum_congr rfl fun j hj => by rw [summand odd w coeff ha hj, if_pos parity]
          _ = ∑ x : ZMod p, -w ((a : ZMod p)*x) := interval_sum (fun x => -w ((a : ZMod p)*x)) (by simp [zero])
          _ = contribution a := by
            have perm := Equiv.sum_comp (Equiv.mulLeft₀ (a : ZMod p) nza) w
            change ∑ x : ZMod p, w ((a : ZMod p)*x) = ∑ x : ZMod p, w x at perm
            simp [contribution, av, parity, sum_neg_distrib, perm, total]
      · calc
          _ = ∑ j ∈ Ico 1 p, -(w j * w ((a : ZMod p)*j)) := sum_congr rfl fun j hj => by rw [summand odd w coeff ha hj, if_neg parity]
          _ = ∑ x : ZMod p, -(w x * w ((a : ZMod p)*x)) := interval_sum (fun x => -(w x * w ((a : ZMod p)*x))) (by simp [zero])
          _ = contribution a := by simp [contribution, av, parity, nza, corr, sum_neg_distrib]
    _ = ∑ a : ZMod p, contribution a := interval_sum _ (by simp [contribution])
    _ = _ := by
      apply Fintype.sum_equiv (Equiv.neg (ZMod p))
      intro a
      change contribution a = if Odd (-a).val then row (-a) else 0
      by_cases ha : a = 0
      · simp [ha, contribution]
      simp only [odd_neg odd ha, corr_neg w row neg corr]
      by_cases parity : Odd a.val <;> simp [contribution, parity, ha]

/-- Odd representatives give exactly half the correlation, with the sign reversed. -/
private theorem odd_inputs (odd : Odd p) (w : ZMod p → ℤ)
    (coeff : ∀ x, w x = if x = 0 then 0 else (-1)^x.val) (a : ZMod p) :
    (∑ x : ZMod p, w x * w (a*x)) =
      2 * ∑ x ∈ (univ : Finset (ZMod p)).filter (fun x => Odd x.val), -w (a*x) := by
  have zero : w 0 = 0 := by simp [coeff]
  have total : ∑ x : ZMod p, w (a*x) = 0 := by
    have h := Equiv.sum_comp (Equiv.neg (ZMod p)) (fun x => w (a*x))
    change ∑ x : ZMod p, w (a * -x) = ∑ x : ZMod p, w (a*x) at h
    simp_rw [mul_neg, weight_neg odd w coeff, sum_neg_distrib] at h
    omega
  have each (x : ZMod p) :
      w x * w (a*x) = 2 * (if Odd x.val then -w (a*x) else 0) + w (a*x) := by
    by_cases hz : x = 0
    · simp [hz, zero]
    nth_rw 1 [coeff x]
    rw [if_neg hz]
    by_cases ho : Odd x.val
    · rw [if_pos ho, ho.neg_one_pow]
      ring
    · rw [if_neg ho, (Nat.not_odd_iff_even.mp ho).neg_one_pow]
      ring
  simp_rw [each]
  rw [sum_add_distrib, ← mul_sum, total, add_zero, sum_filter]

private theorem signs (odd : Odd p) (w : ZMod p → ℤ)
    (coeff : ∀ x, w x = if x = 0 then 0 else (-1)^x.val) (z : ZMod p) :
    let U := (univ : Finset (ZMod p)).filter fun x => Odd x.val ∧ Odd (x⁻¹).val
    (-w z + -w z⁻¹) = 2 * ((if z ∈ U then (1 : ℤ) else 0) -
      (if -z ∈ U then 1 else 0)) := by
  dsimp only
  by_cases hz : z = 0
  · simp [hz, coeff]
  rw [coeff z, coeff z⁻¹, if_neg hz, if_neg (inv_ne_zero hz)]
  simp only [mem_filter, mem_univ, true_and, inv_neg, odd_neg odd hz,
    odd_neg odd (inv_ne_zero hz)]
  have parity (n : ℕ) : (-1 : ℤ)^n = if Odd n then -1 else 1 := by
    by_cases h : Odd n
    · rw [if_pos h, h.neg_one_pow]
    · rw [if_neg h, (Nat.not_odd_iff_even.mp h).neg_one_pow]
  rw [parity, parity]
  by_cases ha : Odd z.val <;> by_cases hb : Odd (z⁻¹).val <;> simp [ha, hb]

/-- Average over a quotient and its reciprocal by transposing the square. -/
private theorem transpose_square (O : Finset (ZMod p)) (w μ : ZMod p → ℤ)
    (sign : ∀ z, -w z + -w z⁻¹ = 2 * μ z) :
    2 * (∑ x ∈ O, ∑ y ∈ O, -w (x⁻¹*y)) =
    2 * (∑ x ∈ O, ∑ y ∈ O, μ (x⁻¹*y)) := by
  have swap : (∑ x ∈ O, ∑ y ∈ O, -w (x⁻¹*y)) =
      ∑ x ∈ O, ∑ y ∈ O, -w (y⁻¹*x) := sum_comm
  calc
    _ = ∑ x ∈ O, ∑ y ∈ O, (-w (x⁻¹*y) + -w (y⁻¹*x)) := by
      simp only [sum_add_distrib, two_mul]
      exact congrArg (fun y => (∑ x ∈ O, ∑ z ∈ O, -w (x⁻¹*z)) + y) swap
    _ = _ := by
      simp only [mul_sum]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      simpa only [mul_inv_rev, inv_inv] using sign (x⁻¹*y)

private theorem permute {α : Type} (D : Finset α) (g : α → α)
    (inv : Function.Involutive g) (closed : ∀ x ∈ D, g x ∈ D)
    (F : α → ℤ) :
    (∑ x ∈ D, F (g x)) = ∑ x ∈ D, F x := by
  apply Finset.sum_bij (fun x _ => g x)
  · exact closed
  · exact fun _ _ _ _ h => inv.injective h
  · exact fun y hy => ⟨g y, closed y hy, inv y⟩
  · exact fun _ _ => rfl

/-- Commutativity cancels the two rectangular sums left after inversion. -/
private theorem square_split (O U V : Finset (ZMod p))
    (cover : O = U ∪ V) (disj : Disjoint U V)
    (hu : ∀ x ∈ U, x⁻¹ ∈ U) (hv : ∀ x ∈ V, -x⁻¹ ∈ V)
    (μ : ZMod p → ℤ) (hμ : ∀ z, μ (-z) = -μ z) :
    (∑ x ∈ O, ∑ y ∈ O, μ (x⁻¹*y)) =
      (∑ x ∈ U, ∑ y ∈ U, μ (x*y)) - (∑ x ∈ V, ∑ y ∈ V, μ (x*y)) := by
  let F := fun z => ∑ y ∈ O, μ (z*y)
  have neg (z : ZMod p) : F (-z) = -F z := by
    simp only [F, neg_mul, hμ, sum_neg_distrib]
  have invU : (∑ x ∈ U, F x⁻¹) = ∑ x ∈ U, F x :=
    permute U (fun x => x⁻¹) inv_involutive hu F
  have invV : (∑ x ∈ V, F x⁻¹) = -(∑ x ∈ V, F x) := by
    have aux := permute V (fun x => -x⁻¹) (by intro x; simp) hv F
    simp only [neg, sum_neg_distrib] at aux
    exact neg_eq_iff_eq_neg.mp aux
  have cross : (∑ x ∈ V, ∑ y ∈ U, μ (x*y)) =
      ∑ x ∈ U, ∑ y ∈ V, μ (x*y) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    rw [mul_comm]
  calc
    _ = (∑ x ∈ U, F x⁻¹) + ∑ x ∈ V, F x⁻¹ := by
      change (∑ x ∈ O, F x⁻¹) = _
      rw [cover, sum_union disj]
    _ = _ := by
      rw [invU, invV]
      simp only [F, cover, sum_union disj, sum_add_distrib, cross]
      ring

private theorem odd_partition (odd : Odd p) :
    let O := (univ : Finset (ZMod p)).filter fun x => Odd x.val
    let U := (univ : Finset (ZMod p)).filter fun x => Odd x.val ∧ Odd (x⁻¹).val
    let V := (univ : Finset (ZMod p)).filter fun x => Odd x.val ∧ ¬ Odd (x⁻¹).val
    O = U ∪ V ∧ Disjoint U V ∧ (∀ x ∈ U, x⁻¹ ∈ U) ∧ (∀ x ∈ V, -x⁻¹ ∈ V) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext x
    simp only [mem_union, mem_filter, mem_univ, true_and]
    tauto
  · rw [Finset.disjoint_left]
    intro x hx hy
    exact (mem_filter.mp hy).2.2 (mem_filter.mp hx).2.2
  · intro x hx
    obtain ⟨_, ho, hi⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_univ _, hi, by simpa only [inv_inv] using ho⟩
  · intro x hx
    obtain ⟨_, ho, hi⟩ := mem_filter.mp hx
    have hz : x ≠ 0 := by intro eq; simp [eq] at ho
    apply mem_filter.mpr
    refine ⟨mem_univ _, (odd_neg odd (inv_ne_zero hz)).mpr hi, ?_⟩
    rw [inv_neg, inv_inv, odd_neg odd hz]
    exact not_not.mpr ho

/-- Exact signed product counts over disjoint sets of odd representatives. -/
theorem product_counts (odd : Odd p) :
    let U := (univ : Finset (ZMod p)).filter fun x => Odd x.val ∧ Odd (x⁻¹).val
    let V := (univ : Finset (ZMod p)).filter fun x => Odd x.val ∧ ¬ Odd (x⁻¹).val
    let μ := fun z : ZMod p =>
      (if z ∈ U then (1 : ℤ) else 0) - (if -z ∈ U then 1 else 0)
    Arxiv.«2501.03234».S p =
      2 * ((∑ x ∈ U, ∑ y ∈ U, μ (x*y)) - (∑ x ∈ V, ∑ y ∈ V, μ (x*y))) := by
  intro U V μ
  let O := (univ : Finset (ZMod p)).filter fun x => Odd x.val
  let w := fun x : ZMod p => if x = 0 then (0 : ℤ) else (-1)^x.val
  let row := fun a : ZMod p => ∑ x : ZMod p, w x * w (a*x)
  have neg : ∀ z, μ (-z) = -μ z := by
    intro z
    dsimp only [μ]
    rw [neg_neg, neg_sub]
  obtain ⟨cover, disj, hu, hv⟩ := odd_partition odd
  calc
    Arxiv.«2501.03234».S p = ∑ x ∈ O, row x := by
      rw [show O = (univ : Finset (ZMod p)).filter (fun x => Odd x.val) from rfl,
        sum_filter]
      exact theta_bridge odd w row (fun _ => rfl) (fun _ => rfl)
    _ = ∑ x ∈ O, 2 * ∑ y ∈ O, -w (x⁻¹*y) := by
      apply sum_congr rfl
      intro x _
      rw [← corr_inv w row (fun _ => rfl) x]
      exact odd_inputs odd w (fun _ => rfl) x⁻¹
    _ = 2 * (∑ x ∈ O, ∑ y ∈ O, μ (x⁻¹*y)) := by
      rw [← mul_sum]
      exact transpose_square O w μ (signs odd w (fun _ => rfl))
    _ = _ := by rw [square_split O U V cover disj hu hv μ neg]

end

theorem main : H1 → H2 → H3 → type_of% @Arxiv.«2501.03234».conjecture_4_1 := by
  intro small stable flipped p hp odd gt
  by_cases h : p < 100000
  · exact small p hp gt h
  have : Fact p.Prime := ⟨hp⟩
  have low := stable p (by omega)
  have high := flipped p (by omega)
  have eqn := product_counts odd
  dsimp only at low high eqn
  omega

end OMA.R_Arxiv_2501_03234_conjecture_4_1_R3
