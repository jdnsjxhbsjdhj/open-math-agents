import OMAStatements.S_mo_331117
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic

-- Credit: @pankajarm

open OMA.S_mo_331117
open scoped BigOperators

namespace OMA.P_mo_331117

noncomputable def cut (n : Nat) (p : PowerSeries Int) : ChowPn n :=
  fun i => PowerSeries.coeff i.val p

def extend {n : Nat} (a : ChowPn n) : PowerSeries Int :=
  PowerSeries.mk fun i => if h : i < n + 1 then a ⟨i, h⟩ else 0

@[simp] theorem cut_extend {n : Nat} (a : ChowPn n) : cut n (extend a) = a := by
  funext i
  simp only [cut, extend, PowerSeries.coeff_mk, dif_pos i.isLt]

theorem finSum_eq {k : Nat} (f : Fin k → Int) : finSum f = ∑ i, f i := by
  induction k with
  | zero => simp [finSum]
  | succ k ih => rw [finSum, ih, Fin.sum_univ_castSucc]; rfl

@[simp] theorem cut_one (n : Nat) : cut n 1 = chowOne n := by
  funext i
  simp [cut, chowOne]

@[simp] theorem cut_add (n : Nat) (p q : PowerSeries Int) :
    cut n (p + q) = chowAdd (cut n p) (cut n q) := by
  funext i
  simp [cut, chowAdd]

@[simp] theorem cut_neg (n : Nat) (p : PowerSeries Int) :
    cut n (-p) = chowNeg (cut n p) := by
  funext i
  simp [cut, chowNeg]

@[simp] theorem cut_mul (n : Nat) (p q : PowerSeries Int) :
    cut n (p * q) = chowMul (cut n p) (cut n q) := by
  funext i
  simp only [cut, PowerSeries.coeff_mul, chowMul, finSum_eq]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j k => PowerSeries.coeff j p * PowerSeries.coeff k q) i.val,
    ← Fin.sum_univ_eq_sum_range]

@[simp] theorem cut_pow (n : Nat) (p : PowerSeries Int) (k : Nat) :
    cut n (p ^ k) = chowPow (cut n p) k := by
  induction k with
  | zero => simp [chowPow]
  | succ k ih => simp [pow_succ, chowPow, ih]

theorem cut_geom (n : Nat) (p : PowerSeries Int) :
    cut n (∑ k ∈ Finset.range (n + 1), (-p) ^ k) = chowInvOnePlus (cut n p) := by
  funext i
  change PowerSeries.coeff i.val (∑ k ∈ Finset.range (n + 1), (-p) ^ k) = _
  rw [chowInvOnePlus, finSum_eq, map_sum, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  change cut n ((-p) ^ k.val) i = _
  simp

theorem chowInv_spec {n : Nat} (a : ChowPn n) (ha : a ⟨0, Nat.succ_pos n⟩ = 0) :
    chowMul (chowAdd (chowOne n) a) (chowInvOnePlus a) = chowOne n := by
  let p := extend a
  have hp : (-p).constantCoeff = 0 := by
    rw [map_neg, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, neg_eq_zero]
    simpa only [p, extend, PowerSeries.coeff_mk, dif_pos (Nat.succ_pos n)] using ha
  have hgeom := geom_sum_mul_neg (-p) (n + 1)
  rw [sub_neg_eq_add, mul_comm] at hgeom
  have hc : cut n (1 - (-p) ^ (n + 1)) = chowOne n := by
    funext i
    have hz := PowerSeries.coeff_of_lt_order i.val
      (lt_of_lt_of_le (by exact_mod_cast i.isLt)
        (PowerSeries.le_order_pow_of_constantCoeff_eq_zero (n + 1) hp))
    simp [cut, map_sub, hz, chowOne]
  simpa [cut_geom, p] using (congrArg (cut n) hgeom).trans hc

theorem point_class : chernFultonPoint = ptClassP2 1 := by
  funext i
  fin_cases i <;> rfl

theorem exceptional_push : blPushforward (chernFultonDivBlP2 blE) = ptClassP2 2 := by
  funext i
  fin_cases i <;> rfl

theorem point_distinct : ptClassP2 2 ≠ ptClassP2 1 := by
  intro h
  have h2 := congrFun h (2 : Fin 3)
  change (2 : Int) = 1 at h2
  omega

@[simp] theorem mul_coeff_0 {n : Nat} (a b : ChowPn n) :
    chowMul a b ⟨0, by omega⟩ = a ⟨0, by omega⟩ * b ⟨0, by omega⟩ := by
  change 0 + a ⟨0, by omega⟩ * b ⟨0, by omega⟩ = _
  rw [zero_add]

@[simp] theorem mul_coeff_1 {n : Nat} (a b : ChowPn n) (h : 1 < n + 1) :
    chowMul a b ⟨1, by omega⟩ = a ⟨0, by omega⟩ * b ⟨1, by omega⟩ + a ⟨1, by omega⟩ * b ⟨0, by omega⟩ := by
  change 0 + a ⟨0, by omega⟩ * b ⟨1, by omega⟩ + a ⟨1, by omega⟩ * b ⟨0, by omega⟩ = _
  rw [zero_add]

@[simp] theorem mul_coeff_2 {n : Nat} (a b : ChowPn n) (h : 2 < n + 1) :
    chowMul a b ⟨2, by omega⟩ = a ⟨0, by omega⟩ * b ⟨2, by omega⟩ + a ⟨1, by omega⟩ * b ⟨1, by omega⟩ + a ⟨2, by omega⟩ * b ⟨0, by omega⟩ := by
  change 0 + a ⟨0, by omega⟩ * b ⟨2, by omega⟩ + a ⟨1, by omega⟩ * b ⟨1, by omega⟩ + a ⟨2, by omega⟩ * b ⟨0, by omega⟩ = _
  rw [zero_add]

@[simp] theorem mul_coeff_3 {n : Nat} (a b : ChowPn n) (h : 3 < n + 1) :
    chowMul a b ⟨3, by omega⟩ = a ⟨0, by omega⟩ * b ⟨3, by omega⟩ + a ⟨1, by omega⟩ * b ⟨2, by omega⟩ + a ⟨2, by omega⟩ * b ⟨1, by omega⟩ + a ⟨3, by omega⟩ * b ⟨0, by omega⟩ := by
  change 0 + a ⟨0, by omega⟩ * b ⟨3, by omega⟩ + a ⟨1, by omega⟩ * b ⟨2, by omega⟩ + a ⟨2, by omega⟩ * b ⟨1, by omega⟩ + a ⟨3, by omega⟩ * b ⟨0, by omega⟩ = _
  rw [zero_add]

@[simp] theorem mul_at_zero {n : Nat} (a b : ChowPn n) :
    chowMul a b 0 = a 0 * b 0 :=
  mul_coeff_0 a b

@[simp] theorem mul_at_2_1 (a b : ChowPn 2) :
    chowMul a b 1 = a 0 * b 1 + a 1 * b 0 :=
  mul_coeff_1 a b (by decide)

@[simp] theorem mul_at_2_2 (a b : ChowPn 2) :
    chowMul a b 2 = a 0 * b 2 + a 1 * b 1 + a 2 * b 0 :=
  mul_coeff_2 a b (by decide)

@[simp] theorem mul_at_3_1 (a b : ChowPn 3) :
    chowMul a b 1 = a 0 * b 1 + a 1 * b 0 :=
  mul_coeff_1 a b (by decide)

@[simp] theorem mul_at_3_2 (a b : ChowPn 3) :
    chowMul a b 2 = a 0 * b 2 + a 1 * b 1 + a 2 * b 0 :=
  mul_coeff_2 a b (by decide)

@[simp] theorem mul_at_3_3 (a b : ChowPn 3) :
    chowMul a b 3 = a 0 * b 3 + a 1 * b 2 + a 2 * b 1 + a 3 * b 0 :=
  mul_coeff_3 a b (by decide)

theorem curve_diff (d r : Int) :
    chowSub (blPushforward (chernFultonDivBlP2 (reducedTotalTransform d r)))
      (chernFultonHypersurface 2 d) = ptClassP2 ((r - 1) * (r - 2)) := by
  funext i
  fin_cases i <;>
    norm_num [chowSub, blPushforward, chernFultonDivBlP2, reducedTotalTransform, blMul,
      blInvOnePlus, blAdd, blSub, blOne, chernTBlP2, chernFultonHypersurface,
      chernTPn, chowInvOnePlus, chowPow, finSum, chowSmul, chowNeg, chowAdd,
      chowOne, chowH, ptClassP2] <;> ring

theorem complement_diff (d r : Int) :
    chowSub (blPushforward (blSub chernTBlP2 (chernFultonDivBlP2 (reducedTotalTransform d r))))
      (chowSub (chernTPn 2) (chernFultonHypersurface 2 d)) =
      ptClassP2 (1 - (r - 1) * (r - 2)) := by
  funext i
  fin_cases i <;>
    norm_num [chowSub, blPushforward, chernFultonDivBlP2, reducedTotalTransform, blMul,
      blInvOnePlus, blAdd, blSub, blOne, chernTBlP2, chernFultonHypersurface,
      chernTPn, chowInvOnePlus, chowPow, finSum, chowSmul, chowNeg, chowAdd,
      chowOne, chowH, ptClassP2] <;> ring

end OMA.P_mo_331117

open OMA.P_mo_331117

theorem OMA.solution : type_of% @OMA.S_mo_331117.main := by
  refine ⟨?_, ?_, ⟨point_class, ?_⟩, ?_, ⟨rfl, exceptional_push, ?_⟩, ?_⟩
  · intro n a b c
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, chowInv_spec a⟩
    · funext i; exact add_assoc _ _ _
    · funext i; exact add_comm _ _
    · funext i; exact zero_add _
    · funext i; exact neg_add_cancel _
    · simpa using congrArg (cut n) (mul_assoc (extend a) (extend b) (extend c))
    · simpa using congrArg (cut n) (mul_comm (extend a) (extend b))
    · simpa only [cut_mul, cut_one, cut_extend] using congrArg (cut n) (one_mul (extend a))
    · simpa using congrArg (cut n) (mul_add (extend a) (extend b) (extend c))
  · intro d
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      norm_num [chernFultonHypersurface, chernTPn, chowInvOnePlus, chowPow,
        finSum, chowSmul, chowNeg, chowAdd, chowOne, chowH, mul_coeff_0, mul_coeff_1,
        mul_coeff_2, mul_coeff_3] <;>
      (try simp [chowSmul, chowNeg, chowAdd, chowOne, chowH]) <;> ring
  · rw [exceptional_push, point_class]
    exact point_distinct
  · rintro ⟨x0, xH, xE, xp⟩ ⟨y0, yH, yE, yp⟩ ⟨z0, zH, zE, zp⟩ a b
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      first
      | intro h; change x0 = 0 at h; subst x0
      | funext i; fin_cases i
      | skip
    all_goals
      simp [blAdd, blNeg, blZero, blOne, blMul, blInvOnePlus, blSub, blPullback,
        blPushforward, chowAdd, chowMul, finSum] <;> (repeat' constructor) <;> ring
  · rw [exceptional_push]
    exact point_distinct
  · intro d r
    have he : blPushforward (chernFultonDivBlP2 (reducedTotalTransform d r)) =
        chernFultonHypersurface 2 d ↔ r = 1 ∨ r = 2 := by
      constructor
      · intro h
        have h2 := congrFun (curve_diff d r) (2 : Fin 3)
        rw [h] at h2
        simp [chowSub, ptClassP2] at h2
        rcases h2 with h1 | h2
        · left; omega
        · right; omega
      · intro h
        funext i
        have hi := congrFun (curve_diff d r) i
        have hz : (r - 1) * (r - 2) = 0 := by rcases h with h | h <;> simp [h]
        simp [chowSub, ptClassP2, hz] at hi
        omega
    refine ⟨curve_diff d r, he, ?_, complement_diff d r, ?_⟩
    · intro hr h
      have := he.mp h
      omega
    · intro h
      have h2 := congrFun (complement_diff d r) (2 : Fin 3)
      rw [h] at h2
      simp [chowSub, ptClassP2] at h2
      have hp : (r - 1) * (r - 2) = 1 := by omega
      have := Int.mul_eq_one_iff_eq_one_or_neg_one.mp hp
      omega
