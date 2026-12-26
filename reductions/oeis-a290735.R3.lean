import OMAStatements.S_oeis_a290735
import Mathlib

/-!
# A290735: finite transfer and local cancellation

The finite transfer approach follows the ideas in the desk notes of
@wzwzwz9394 and @sashaMSU. Each term of the new signed count is a
triple (k,t,S). The extra tag k accounts for the weight of a nonempty
set; it also gives n+1 copies of the empty set. All coefficient
calculations use finite polynomials or finite sums of formal series.
-/

-- Credit: @erubboli
namespace OMA.R_oeis_a290735_R3
open OMA.S_oeis_a290735 PowerSeries Finset
open scoped Classical

/-- A finite signed-subset formula for Andrews' first sequence. -/
def H1 : Prop := ∀ n : ℕ,
    let T := (range (n+1) ×ˢ (range (n+1) ×ˢ (range n).powerset)).filter fun p =>
      p.1 ≤ p.2.1 ∧ p.2.2 ⊆ Ico p.1 p.2.1 ∧ p.2.1 + (∑ i ∈ p.2.2, (2*i+1)) = n
    a n = ∑ p ∈ T, (-1:ℚ)^p.2.2.card

/-- A local matching problem. Only pairs changing at most three odd
parts are allowed. Reserve one specified empty-set copy for positivity. -/
def H2 : Prop := ∀ n : ℕ,
    let T := (range (n+1) ×ˢ (range (n+1) ×ˢ (range n).powerset)).filter fun p =>
      p.1 ≤ p.2.1 ∧ p.2.2 ⊆ Ico p.1 p.2.1 ∧ p.2.1 + (∑ i ∈ p.2.2, (2*i+1)) = n
    let P := (T.filter fun p => Even p.2.2.card).erase (n,n,∅)
    let N := T.filter fun p => Odd p.2.2.card
    ∃ w : (ℕ × ℕ × Finset ℕ) → (ℕ × ℕ × Finset ℕ) → ℕ,
      (∀ p ∈ N, (∑ q ∈ P with (p.2.2 \ q.2.2).card + (q.2.2 \ p.2.2).card ≤ 3, w p q) = 1) ∧
      (∀ q ∈ P, (∑ p ∈ N with (p.2.2 \ q.2.2).card + (q.2.2 \ p.2.2).card ≤ 3, w p q) ≤ 1)

section Transfer

lemma geom_step (W : ℕ → ℕ → PowerSeries ℚ)
    (hw : ∀ m k, W m k = X^((2*m+1)*k) * ((1-X^(2*m+1)) * term m))
    (m k : ℕ) :
    W m k = X^((2*m+1)*k) * term m - X^((2*m+1)*(k+1)) * term m := by
  rw [hw, mul_add, mul_one, pow_add]
  ring

lemma row_sum (W : ℕ → ℕ → PowerSeries ℚ)
    (hw : ∀ m k, W m k = X^((2*m+1)*k) * ((1-X^(2*m+1)) * term m))
    (m n : ℕ) : (∑ k ∈ range (n+1), coeff n (W m k)) = coeff n (term m) := by
  let F := fun k : ℕ => coeff n ((X : PowerSeries ℚ)^((2*m+1)*k) * term m)
  have high : F (n+1) = 0 := by
    unfold F
    rw [coeff_X_pow_mul', if_neg (by nlinarith)]
  have eq (k : ℕ) : coeff n (W m k) = -(F (k+1) - F k) := by
    rw [geom_step W hw, map_sub]
    unfold F
    ring
  simp_rw [eq]
  rw [sum_neg_distrib, sum_range_sub, high]
  simp [F]

lemma entry_cancel (W : ℕ → ℕ → PowerSeries ℚ)
    (hw : ∀ m k, W m k = X^((2*m+1)*k) * ((1-X^(2*m+1)) * term m))
    (m k : ℕ) :
    (1 - X^(2*m+1)) * W m k * (∏ i ∈ range m, (1-X^(2*i+1))) =
      (-1)^m * X^((2*m+1)*k + m*(m+1)) := by
  have hu : constantCoeff (den m) ≠ 0 := by
    simp [den, map_prod]
  rw [hw,term,pow_add]
  calc
    _ = (-1)^m * (X^((2*m+1)*k) * X^(m*(m+1))) * ((den m)⁻¹ * den m) := by
      unfold den
      rw [prod_range_succ]
      ring
    _ = _ := by rw [PowerSeries.inv_mul_cancel _ hu, mul_one, ← pow_add]

lemma cancel_succ (W : ℕ → ℕ → PowerSeries ℚ)
    (hw : ∀ m k, W m k = X^((2*m+1)*k) * ((1-X^(2*m+1)) * term m))
    (m k : ℕ) : (1 - X^(2*(m+1)+1)) * W (m+1) k =
    -(X^(2*k+1) * W m (k+1)) := by
  let P := ∏ i ∈ range (m+1), (1-(X : PowerSeries ℚ)^(2*i+1))
  have nz : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => by
    intro hz
    have := congrArg (constantCoeff (R := ℚ)) hz
    simp at this)
  apply mul_right_cancel₀ nz
  have h : W m (k+1) * P = (-1)^m * X^((2*m+1)*(k+1) + m*(m+1)) := by
    unfold P
    rw [prod_range_succ, ← entry_cancel W hw]
    ring
  rw [show (1 - X^(2*(m+1)+1)) * W (m+1) k * P = _ from entry_cancel W hw (m+1) k,
    neg_mul, mul_assoc _ (W m (k+1)), h, mul_left_comm (X^(2*k+1)), ← pow_add,
    show 2*k+1 + ((2*m+1)*(k+1) + m*(m+1)) = (2*(m+1)+1)*k + (m+1)*(m+1+1) by ring,
    pow_succ (-1:PowerSeries ℚ)]
  ring

lemma col_step (W : ℕ → ℕ → PowerSeries ℚ)
    (hw : ∀ m k, W m k = X^((2*m+1)*k) * ((1-X^(2*m+1)) * term m))
    (n k : ℕ) :
    (∑ m ∈ range (n+1), W m k) - (1-X^(2*k+1)) * (∑ m ∈ range (n+1), W m (k+1)) =
      X^k + X^(2*k+1)*W n (k+1) := by
  have diff (m : ℕ) : W m k - W m (k+1) = (1-X^(2*m+1))* W m k := by
    rw [hw, hw, mul_add (2*m+1), mul_one, pow_add]
    ring
  have base := entry_cancel W hw 0 k
  simp only [range_zero,prod_empty,mul_one, mul_zero, zero_add, one_mul, add_zero, pow_zero] at base
  have eq : (∑ m ∈ range (n+1), W m k) - (∑ m ∈ range (n+1), W m (k+1)) =
      -(X^(2*k+1) * ∑ m ∈ range n, W m (k+1)) + X^k := by
    rw [← sum_sub_distrib, sum_range_succ']
    simp_rw [diff, cancel_succ W hw]
    rw [base,sum_neg_distrib,← mul_sum]
  rw [sub_mul,one_mul, ← sub_add, eq, sum_range_succ (fun m => W m (k+1)) n]
  ring

lemma transfer_column (W : ℕ → ℕ → PowerSeries ℚ)
    (hw : ∀ m k, W m k = X^((2*m+1)*k) * ((1-X^(2*m+1)) * term m))
    (n k : ℕ) (hk : k ≤ n) :
    (∑ m ∈ range (n+1), coeff n (W m k)) =
    ∑ t ∈ Ico k (n+1), coeff n ((X:PowerSeries ℚ)^t *
      ∏ i ∈ Ico k t, (1-X^(2*i+1))) := by
  let P := fun t => ∏ i ∈ Ico k t, (1-(X:PowerSeries ℚ)^(2*i+1))
  let U := fun t => ∑ m ∈ range (n+1), W m t
  let F := fun t => coeff n (P t * U t)
  have atEnd : F (n+1) = 0 := by
    unfold F U
    rw [mul_sum,map_sum]
    apply sum_eq_zero
    intro m _
    rw [hw, mul_left_comm, coeff_X_pow_mul', if_neg (by nlinarith)]
  have atStart : F k = ∑ m ∈ range (n+1), coeff n (W m k) := by
    simp [F,P,U,map_sum]
  have step (t : ℕ) (ht : k ≤ t) : F (t+1) - F t = -coeff n (X^t * P t) := by
    have recP : P (t+1) = P t * (1-X^(2*t+1)) := prod_Ico_succ_top ht _
    have err : coeff n ((P t * X^(2*t+1))*W n (t+1)) = 0 := by
      rw [hw, mul_left_comm, coeff_X_pow_mul', if_neg (by nlinarith)]
    have recU : U t - (1-X^(2*t+1)) * U (t+1) = X^t + X^(2*t+1)*W n (t+1) :=
      col_step W hw n t
    have sub : P t * U t - P (t+1) * U (t+1) = X^t * P t + (P t * X^(2*t+1))*W n (t+1) := by
      rw [recP,mul_assoc,← mul_sub,recU]
      ring
    unfold F
    rw [← neg_sub, ← map_sub, sub, map_add, err, add_zero]
  have tel := Finset.sum_Ico_sub F (show k ≤ n+1 by omega)
  rw [Finset.sum_congr rfl (fun t ht => step t (mem_Ico.mp ht).1), sum_neg_distrib,
    atEnd,zero_sub,neg_inj] at tel
  exact atStart.symm.trans tel.symm

end Transfer

-- Adapted to arbitrary finite intervals from the following signed expansion.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ab2f37d1206daa8fafc81f8c2af5d9bc07463272/reductions/oeis-a290735.R2.lean#L65-L72 (via LTS Wiki)
-- Credit: @a458312
lemma expand_signed (s : Finset ℕ) :
    (∏ i ∈ s, (1 - (X : PowerSeries ℚ)^(2*i+1))) =
      ∑ S ∈ s.powerset, C ((-1 : ℚ)^S.card) * X^(∑ i ∈ S, (2*i+1)) := by
  simp only [sub_eq_add_neg,prod_one_add]
  apply sum_congr rfl
  intro S _
  simp only [map_pow,map_neg,map_one,← neg_one_mul (X^(_ : ℕ) : PowerSeries ℚ)]
  rw [prod_mul_distrib, prod_const, prod_pow_eq_pow_sum]

lemma interval_sum (n k t : ℕ) (ht : t ≤ n) :
    coeff n ((X:PowerSeries ℚ)^t * ∏ i ∈ Ico k t, (1-X^(2*i+1))) =
    ∑ S ∈ (range n).powerset, if S ⊆ Ico k t ∧ t + (∑ i ∈ S, (2*i+1)) = n then
      (-1:ℚ)^S.card else 0 := by
  rw [expand_signed, mul_sum, map_sum]
  have eq : (Ico k t).powerset = (range n).powerset.filter (· ⊆ Ico k t) := by
    ext S
    rw [mem_filter,mem_powerset,mem_powerset]
    exact ⟨fun h => ⟨fun i hi => mem_range.mpr ((mem_Ico.mp (h hi)).2.trans_le ht),h⟩, And.right⟩
  rw [eq,sum_filter]
  apply sum_congr rfl
  intro S _
  rw [mul_left_comm,← pow_add,coeff_C_mul,coeff_X_pow]
  by_cases h : S ⊆ Ico k t <;> simp [h,eq_comm]

lemma signed_formula : H1 := by
  intro n T
  let W := fun m k : ℕ => (X:PowerSeries ℚ)^((2*m+1)*k) * ((1-X^(2*m+1)) * term m)
  have hw (m k : ℕ) : W m k = X^((2*m+1)*k) * ((1-X^(2*m+1)) * term m) := rfl
  unfold a T
  rw [map_sum,sum_filter,sum_product]
  simp_rw [← row_sum W hw _ n]
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  rw [transfer_column W hw n k (by simpa using hk),sum_product]
  have eq : Ico k (n+1) = (range (n+1)).filter (k ≤ ·) := by
    ext t
    simp [and_comm]
  rw [eq,sum_filter]
  apply sum_congr rfl
  intro t ht
  rw [interval_sum _ _ _ (by simpa using ht)]
  by_cases le : k ≤ t <;> simp [le]

lemma capacity {α : Type} (N P : Finset α) (link : α → α → Prop) [DecidableRel link]
    (w : α → α → ℕ)
    (rows : ∀ p ∈ N, (∑ q ∈ P with link p q, w p q) = 1)
    (cols : ∀ q ∈ P, (∑ p ∈ N with link p q, w p q) ≤ 1) : N.card ≤ P.card := by
  calc
    N.card = ∑ _p ∈ N, 1 := by simp
    _ = ∑ p ∈ N, ∑ q ∈ P, if link p q then w p q else 0 := by
      apply sum_congr rfl
      intro p hp
      rw [← sum_filter, rows p hp]
    _ = ∑ q ∈ P, ∑ p ∈ N, if link p q then w p q else 0 := sum_comm
    _ ≤ ∑ _q ∈ P, 1 := by
      apply sum_le_sum
      intro q hq
      rw [← sum_filter]
      exact cols q hq
    _ = P.card := by simp

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a290735.main := by
  intro formula matching n
  let T := (range (n+1) ×ˢ (range (n+1) ×ˢ (range n).powerset)).filter fun p =>
    p.1 ≤ p.2.1 ∧ p.2.2 ⊆ Ico p.1 p.2.1 ∧ p.2.1 + (∑ i ∈ p.2.2, (2*i+1)) = n
  let P := T.filter fun p => Even p.2.2.card
  let N := T.filter fun p => Odd p.2.2.card
  let z : ℕ × ℕ × Finset ℕ := (n,n,∅)
  have reserve : z ∈ P := by simp [z,P,T]
  obtain ⟨w,rows,cols⟩ := matching n
  let link := fun p q : ℕ × ℕ × Finset ℕ =>
    (p.2.2 \ q.2.2).card + (q.2.2 \ p.2.2).card ≤ 3
  have bound := capacity N (P.erase z) link w rows cols
  have strict : N.card < P.card := by have := card_erase_add_one reserve; omega
  rw [formula n]
  change 0 < ∑ p ∈ T, (-1:ℚ)^p.2.2.card
  have sign (p : ℕ × ℕ × Finset ℕ) : (-1:ℚ)^p.2.2.card =
      (if Even p.2.2.card then 1 else 0) - (if Odd p.2.2.card then 1 else 0) := by
    by_cases h : Odd p.2.2.card
    · simp [h, h.neg_one_pow, Nat.not_even_iff_odd.mpr h]
    · have e := Nat.not_odd_iff_even.mp h
      simp [h,e,e.neg_one_pow]
  simp_rw [sign]
  rw [sum_sub_distrib,sum_boole,sum_boole,sub_pos]
  exact_mod_cast strict

end OMA.R_oeis_a290735_R3
