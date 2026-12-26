import OMAStatements.S_toroidal_queen_domination_number
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The domination number of the queen graph on the 23 × 23 torus is 12

We prove `OMA.S_toroidal_queen_domination_number.gamma 23 = 12` in six steps:

1. Exhibit a 12-queen dominating set on `(ℤ / 23ℤ)²` (invariant under negation) and
   verify that it attacks all 529 squares.
2. Suppose for contradiction that a dominating set `D` of size `≤ 11` exists.
   Working over `𝔽₂₃`, power sums force all four projections `R, C, A, B` (rows,
   columns, difference diagonals, sum diagonals) to have size 11.
3. Centre `D` so all four projections have sum 0. Using the exact coefficient of
   `x²² y²²` in `w(x, y) · P_R(x) P_C(y) P_A(x - y) P_B(x + y)` for symmetric and
   even-in-`x`/even-in-`y` weights `w` at each degree `d = 2, …, 11`, strong
   induction forces `P_R = P_C`, `P_A = P_B`, and all odd coefficients to vanish.
4. Hence `R = C = -R`, `A = B = -A`, and `0 ∈ R ∩ A`. The missing lines are two
   symmetric 12-element sets `±U` and `±V` determined by 6-subsets `U, V ⊆ {1, …, 11}`.
5. The parallelogram identity `(x - y)² + (x + y)² = 2(x² + y²)` relates their
   sums of squares: `∑_{v ∈ V} v² = 2 ∑_{u ∈ U} u²` in `𝔽₂₃`.
6. Scaling `(U, V)` into one of the 42 orbits under `𝔽₂₃ˣ / {±1}`, we verify
   exhaustively via a kernel-checked certificate over all 846 compatible pairs
   that every pair admits an uncovered square `(a, b) ∈ U × U` with
   `norm(a - b), norm(a + b) ∈ V`.
-/

namespace ToroidalQueens23

open OMA.S_toroidal_queen_domination_number
open scoped BigOperators
open Polynomial

instance : Fact (Nat.Prime 23) := ⟨by decide⟩

/-! ### Part 1: Explicit 12-queen dominating set -/

private def cover12List : List (ℕ × ℕ) :=
  [(5, 2), (18, 21), (2, 4), (21, 19), (10, 16), (13, 7),
   (7, 14), (16, 9), (9, 0), (14, 0), (0, 11), (0, 12)]

private def cover12 : Finset (ZMod 23 × ZMod 23) :=
  (cover12List.map fun p => ((p.1 : ZMod 23), (p.2 : ZMod 23))).toFinset

private def attacksNat (q p : ℕ × ℕ) : Bool :=
  (q.1 % 23 == p.1 % 23) ||
  (q.2 % 23 == p.2 % 23) ||
  ((q.1 + 23 - q.2) % 23 == (p.1 + 23 - p.2) % 23) ||
  ((q.1 + q.2) % 23 == (p.1 + p.2) % 23)

private def cover12Check : Bool :=
  (List.range 23).all fun x =>
    (List.range 23).all fun y =>
      cover12List.any fun q => attacksNat q (x, y)

private theorem cover12Check_eq_true : cover12Check = true := by decide

private theorem cover12_card : cover12.card = 12 := by decide

private theorem cover12_dominates : IsDominating 23 cover12 := by
  intro ⟨x, y⟩
  have h := cover12Check_eq_true
  simp only [cover12Check, List.all_eq_true, List.mem_range, List.any_eq_true] at h
  obtain ⟨q, hqmem, hqatt⟩ := h x.val x.val_lt y.val y.val_lt
  refine ⟨((q.1 : ZMod 23), (q.2 : ZMod 23)), ?_, ?_⟩
  · simp only [cover12, List.mem_toFinset, List.mem_map]
    exact ⟨q, hqmem, rfl⟩
  · simp only [attacksNat, Bool.or_eq_true, beq_iff_eq] at hqatt
    unfold Attacks
    have hx : (x.val : ZMod 23) = x := ZMod.natCast_zmod_val x
    have hy : (y.val : ZMod 23) = y := ZMod.natCast_zmod_val y
    have cast_eq (a b : ℕ) (hab : a % 23 = b % 23) : (a : ZMod 23) = (b : ZMod 23) := by
      rw [← ZMod.natCast_mod a 23, ← ZMod.natCast_mod b 23, hab]
    have cast_sub (a b : ℕ) (hb : b < 23) :
        ((a + 23 - b : ℕ) : ZMod 23) = (a : ZMod 23) - (b : ZMod 23) := by
      have hle : b ≤ a + 23 := by omega
      rw [Nat.cast_sub hle, Nat.cast_add]
      have h23 : ((23 : ℕ) : ZMod 23) = 0 := by decide
      rw [h23, add_zero]
    have q2lt : q.2 < 23 := by
      simp [cover12List] at hqmem
      rcases hqmem with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> omega
    rcases hqatt with ((h1 | h2) | h3) | h4
    · left; simpa [hx] using cast_eq q.1 x.val h1
    · right; left; simpa [hy] using cast_eq q.2 y.val h2
    · right; right; left
      have := cast_eq (q.1 + 23 - q.2) (x.val + 23 - y.val) h3
      rw [cast_sub q.1 q.2 q2lt, cast_sub x.val y.val y.val_lt, hx, hy] at this
      exact this
    · right; right; right
      have := cast_eq (q.1 + q.2) (x.val + y.val) h4
      rw [Nat.cast_add, Nat.cast_add, hx, hy] at this
      exact this

/-! ### Part 2: Power sums and exact `x²² y²²` coefficient over `𝔽₂₃` -/

private theorem sum_pow_eq (m : ℕ) (hm : m ≤ 44) :
    ∑ x : ZMod 23, x ^ m = if m = 22 ∨ m = 44 then (-1 : ZMod 23) else 0 := by
  by_cases h0 : m = 0
  · subst h0; simp [ZMod.card]; decide
  · by_cases h22 : m = 22 ∨ m = 44
    · rw [if_pos h22]
      have hterm : ∀ x : ZMod 23, x ^ m = if x = 0 then 0 else 1 := by
        intro x
        by_cases hx : x = 0
        · simp [hx, h0]
        · simp only [hx, if_false]
          rcases h22 with rfl | rfl
          · exact ZMod.pow_card_sub_one_eq_one hx
          · calc x ^ 44 = (x ^ 22) ^ 2 := by ring
              _ = 1 ^ 2 := by rw [ZMod.pow_card_sub_one_eq_one hx]
              _ = 1 := by ring
      simp_rw [hterm]
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : (Finset.univ.filter (fun x : ZMod 23 => ¬x = 0)).card = 22 := by decide
      rw [hcard]; decide
    · rw [if_neg h22]
      have h5pow : (5 : ZMod 23) ^ m ≠ 1 := by
        have hord : ∀ k : Fin 45, k.val ≠ 0 → k.val ≠ 22 → k.val ≠ 44 →
            (5 : ZMod 23) ^ k.val ≠ 1 := by decide
        exact hord ⟨m, by omega⟩ h0 (fun h => h22 (Or.inl h)) (fun h => h22 (Or.inr h))
      have h5ne : (5 : ZMod 23) ≠ 0 := by decide
      have hmul : (5 : ZMod 23) ^ m * ∑ x : ZMod 23, x ^ m = ∑ x : ZMod 23, x ^ m := by
        rw [Finset.mul_sum]
        conv_lhs =>
          arg 2; ext x
          rw [← mul_pow]
        exact Fintype.sum_equiv (Equiv.mulLeft₀ (5 : ZMod 23) h5ne) _ _ (fun _ => rfl)
      have hsub : ((5 : ZMod 23) ^ m - 1) * ∑ x : ZMod 23, x ^ m = 0 := by
        linear_combination hmul
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr h5pow)

private theorem sum_swap4 {α : Type*} (s : Finset α) (f : ZMod 23 → ZMod 23 → α → ZMod 23) :
    ∑ x : ZMod 23, ∑ y : ZMod 23, ∑ a ∈ s, f x y a =
      ∑ a ∈ s, ∑ x : ZMod 23, ∑ y : ZMod 23, f x y a := by
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := s)]

private theorem mul_four_sums {s1 s2 s3 s4 : Finset ℕ}
    (f1 f2 f3 f4 : ℕ → ZMod 23) :
    (∑ i ∈ s1, f1 i) * (∑ j ∈ s2, f2 j) * (∑ k ∈ s3, f3 k) * (∑ l ∈ s4, f4 l) =
      ∑ i ∈ s1, ∑ j ∈ s2, ∑ k ∈ s3, ∑ l ∈ s4, f1 i * f2 j * f3 k * f4 l := by
  have h1 : (∑ i ∈ s1, f1 i) * (∑ j ∈ s2, f2 j) = ∑ i ∈ s1, ∑ j ∈ s2, f1 i * f2 j := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
  have h2 : (∑ k ∈ s3, f3 k) * (∑ l ∈ s4, f4 l) = ∑ k ∈ s3, ∑ l ∈ s4, f3 k * f4 l := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
  rw [mul_assoc ((∑ i ∈ s1, f1 i) * (∑ j ∈ s2, f2 j)), h1, h2, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => by ring

/-- Exact coefficient of `x²² y²²` in `x^a y^b (x - y)^c (x + y)^d` over `𝔽₂₃`. -/
private def c22 (a b c d : ℕ) : ZMod 23 :=
  if a + b + c + d = 44 ∧ b ≤ 22 then
    ∑ i ∈ Finset.range (c + 1),
      if i ≤ 22 - b then
        (Nat.choose c i : ZMod 23) * (-1 : ZMod 23) ^ i * (Nat.choose d (22 - b - i) : ZMod 23)
      else 0
  else 0

private theorem sum_monomial_eq (a b c d : ℕ) (hdeg : a + b + c + d ≤ 44) :
    ∑ x : ZMod 23, ∑ y : ZMod 23, x ^ a * y ^ b * (x - y) ^ c * (x + y) ^ d = c22 a b c d := by
  have expand_one (x y : ZMod 23) :
      x ^ a * y ^ b * (x - y) ^ c * (x + y) ^ d =
        ∑ i ∈ Finset.range (c + 1), ∑ j ∈ Finset.range (d + 1),
          ((Nat.choose c i : ZMod 23) * (-1 : ZMod 23) ^ i * (Nat.choose d j : ZMod 23)) *
            (x ^ (a + (c - i) + (d - j)) * y ^ (b + i + j)) := by
    have hsub : (x - y) ^ c = ∑ i ∈ Finset.range (c + 1),
        (-1 : ZMod 23) ^ i * (Nat.choose c i : ZMod 23) * x ^ (c - i) * y ^ i := by
      rw [sub_eq_add_neg, add_comm, add_pow]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [neg_eq_neg_one_mul, mul_pow]; ring
    have hadd : (x + y) ^ d = ∑ j ∈ Finset.range (d + 1),
        (Nat.choose d j : ZMod 23) * x ^ (d - j) * y ^ j := by
      rw [add_comm, add_pow]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hsub, hadd, mul_assoc (x ^ a * y ^ b), Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add, pow_add, pow_add, pow_add]; ring
  simp_rw [expand_one]
  calc ∑ x : ZMod 23, ∑ y : ZMod 23, ∑ i ∈ Finset.range (c + 1), ∑ j ∈ Finset.range (d + 1),
          ((Nat.choose c i : ZMod 23) * (-1 : ZMod 23) ^ i * (Nat.choose d j : ZMod 23)) *
            (x ^ (a + (c - i) + (d - j)) * y ^ (b + i + j))
      = ∑ i ∈ Finset.range (c + 1), ∑ j ∈ Finset.range (d + 1),
          ((Nat.choose c i : ZMod 23) * (-1 : ZMod 23) ^ i * (Nat.choose d j : ZMod 23)) *
            ((∑ x : ZMod 23, x ^ (a + (c - i) + (d - j))) * (∑ y : ZMod 23, y ^ (b + i + j))) := by
        rw [sum_swap4]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [sum_swap4]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
    _ = c22 a b c d := by
        unfold c22
        split_ifs with hcond
        · rcases hcond with ⟨h44, hb⟩
          refine Finset.sum_congr rfl fun i hi => ?_
          have hil : i ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hterm (j : ℕ) (hj : j ∈ Finset.range (d + 1)) :
              (∑ x : ZMod 23, x ^ (a + (c - i) + (d - j))) * (∑ y : ZMod 23, y ^ (b + i + j)) =
                if j = 22 - b - i ∧ i ≤ 22 - b then 1 else 0 := by
            have hjl : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rw [sum_pow_eq _ (by omega), sum_pow_eq _ (by omega)]
            by_cases hx : a + (c - i) + (d - j) = 22 ∨ a + (c - i) + (d - j) = 44
            · by_cases hy : b + i + j = 22 ∨ b + i + j = 44
              · rw [if_pos hx, if_pos hy, if_pos ⟨by omega, by omega⟩]; ring
              · rw [if_pos hx, if_neg hy, if_neg (by omega)]; ring
            · rw [if_neg hx, zero_mul, if_neg (by omega)]
          calc ∑ j ∈ Finset.range (d + 1),
                  ((Nat.choose c i : ZMod 23) * (-1 : ZMod 23) ^ i * (Nat.choose d j : ZMod 23)) *
                    ((∑ x : ZMod 23, x ^ (a + (c - i) + (d - j))) * (∑ y : ZMod 23, y ^ (b + i + j)))
              = ∑ j ∈ Finset.range (d + 1),
                  if j = 22 - b - i ∧ i ≤ 22 - b then
                    (Nat.choose c i : ZMod 23) * (-1 : ZMod 23) ^ i * (Nat.choose d j : ZMod 23)
                  else 0 := by
                refine Finset.sum_congr rfl fun j hj => ?_
                rw [hterm j hj]; split_ifs <;> ring
            _ = if i ≤ 22 - b then
                  (Nat.choose c i : ZMod 23) * (-1 : ZMod 23) ^ i * (Nat.choose d (22 - b - i) : ZMod 23)
                else 0 := by
              by_cases hile : i ≤ 22 - b
              · rw [if_pos hile]
                simp_rw [hile, and_true]
                rw [Finset.sum_ite_eq' (Finset.range (d + 1)) (22 - b - i)]
                split_ifs with hmem
                · rfl
                · have hgt : d < 22 - b - i := by have := Finset.mem_range.not.mp hmem; omega
                  simp [Nat.choose_eq_zero_of_lt hgt]
              · rw [if_neg hile]
                simp_rw [hile, and_false, if_false, Finset.sum_const_zero]
        · refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
          have hil : i ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hjl : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [sum_pow_eq _ (by omega), sum_pow_eq _ (by omega)]
          split_ifs with hx hy
          · exfalso; apply hcond; omega
          · ring
          · ring
          · ring

/-! ### Part 3: Line polynomials and exact size 11 for all four projections -/

private noncomputable def linePoly (S : Finset (ZMod 23)) : Polynomial (ZMod 23) :=
  ∏ s ∈ S, (X - C s)

private theorem linePoly_eval (S : Finset (ZMod 23)) (t : ZMod 23) :
    (linePoly S).eval t = ∏ s ∈ S, (t - s) := by
  simp [linePoly, Polynomial.eval_prod]

private theorem linePoly_natDegree (S : Finset (ZMod 23)) :
    (linePoly S).natDegree = S.card := by
  simp [linePoly, Polynomial.natDegree_prod_of_monic S (fun s => X - C s) (fun s _ => monic_X_sub_C s)]

private theorem linePoly_monic (S : Finset (ZMod 23)) : (linePoly S).Monic :=
  monic_prod_of_monic S (fun s => X - C s) (fun s _ => monic_X_sub_C s)

private theorem linePoly_eval_zero_of_mem {S : Finset (ZMod 23)} {t : ZMod 23} (ht : t ∈ S) :
    (linePoly S).eval t = 0 := by
  rw [linePoly_eval]; exact Finset.prod_eq_zero ht (sub_self t)

private theorem mem_of_linePoly_eval_zero {S : Finset (ZMod 23)} {t : ZMod 23}
    (ht : (linePoly S).eval t = 0) : t ∈ S := by
  rw [linePoly_eval] at ht
  obtain ⟨s, hs, hsub⟩ := Finset.prod_eq_zero_iff.mp ht
  rwa [sub_eq_zero.mp hsub]

private theorem linePoly_eval_eq_sum12 (S : Finset (ZMod 23)) (hcard : S.card = 11) (t : ZMod 23) :
    (linePoly S).eval t = ∑ i ∈ Finset.range 12, (linePoly S).coeff (11 - i) * t ^ (11 - i) := by
  rw [Polynomial.eval_eq_sum_range' (n := 12) (by rw [linePoly_natDegree, hcard]; norm_num)]
  exact (Finset.sum_range_reflect (fun k => (linePoly S).coeff k * t ^ k) 12).symm

private theorem linePoly_coeff_11 (S : Finset (ZMod 23)) (hcard : S.card = 11) :
    (linePoly S).coeff 11 = 1 := by
  have := (linePoly_monic S).leadingCoeff
  rw [Polynomial.leadingCoeff, linePoly_natDegree S, hcard] at this
  exact this

private theorem linePoly_coeff_10 (S : Finset (ZMod 23)) (hcard : S.card = 11) :
    (linePoly S).coeff 10 = - ∑ s ∈ S, s := by
  have h : ∀ T : Finset (ZMod 23), 1 ≤ T.card →
      (linePoly T).coeff (T.card - 1) = - ∑ s ∈ T, s := by
    intro T
    induction T using Finset.cons_induction with
    | empty => intro h; simp at h
    | cons a s ha ih =>
      intro _
      rw [linePoly, Finset.prod_cons, ← linePoly, Finset.card_cons]
      have hsub : (s.card + 1) - 1 = s.card := by omega
      rw [hsub, sub_mul, coeff_sub, coeff_C_mul]
      by_cases hs : s.card = 0
      · have hse : s = ∅ := Finset.card_eq_zero.mp hs
        subst hse; simp [linePoly]
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hs
        rw [hm, coeff_X_mul]
        have ih' := ih (by omega)
        rw [hm, Nat.succ_sub_one] at ih'
        rw [ih']
        have hlead : (linePoly s).coeff s.card = 1 := by
          have := (linePoly_monic s).leadingCoeff
          rw [Polynomial.leadingCoeff, linePoly_natDegree s] at this
          exact this
        rw [hm] at hlead
        rw [hlead, Finset.sum_cons]; ring
  simpa [hcard] using h S (by omega)

private theorem sum_weighted_prod_eq_c22
    (R C A B : Finset (ZMod 23)) (p q : ℕ)
    (hdeg : p + q + R.card + C.card + A.card + B.card ≤ 44) :
    ∑ x : ZMod 23, ∑ y : ZMod 23,
      x ^ p * y ^ q *
        ((linePoly R).eval x * (linePoly C).eval y *
         (linePoly A).eval (x - y) * (linePoly B).eval (x + y)) =
      c22 (p + R.card) (q + C.card) A.card B.card := by
  have expand_poly (S : Finset (ZMod 23)) (t : ZMod 23) :
      (linePoly S).eval t = ∑ i ∈ Finset.range (S.card + 1), (linePoly S).coeff i * t ^ i :=
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (le_of_eq (linePoly_natDegree S))) t
  simp_rw [expand_poly]
  have hprod (x y : ZMod 23) :
      x ^ p * y ^ q *
        ((∑ i ∈ Finset.range (R.card + 1), (linePoly R).coeff i * x ^ i) *
         (∑ j ∈ Finset.range (C.card + 1), (linePoly C).coeff j * y ^ j) *
         (∑ k ∈ Finset.range (A.card + 1), (linePoly A).coeff k * (x - y) ^ k) *
         (∑ l ∈ Finset.range (B.card + 1), (linePoly B).coeff l * (x + y) ^ l)) =
      ∑ i ∈ Finset.range (R.card + 1), ∑ j ∈ Finset.range (C.card + 1),
      ∑ k ∈ Finset.range (A.card + 1), ∑ l ∈ Finset.range (B.card + 1),
        ((linePoly R).coeff i * (linePoly C).coeff j *
         (linePoly A).coeff k * (linePoly B).coeff l) *
          (x ^ (p + i) * y ^ (q + j) * (x - y) ^ k * (x + y) ^ l) := by
    rw [mul_four_sums, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [pow_add, pow_add]; ring
  simp_rw [hprod]
  rw [sum_swap4]
  have hlead (S : Finset (ZMod 23)) : (linePoly S).coeff S.card = 1 := by
    have := (linePoly_monic S).leadingCoeff
    rw [Polynomial.leadingCoeff, linePoly_natDegree S] at this
    exact this
  trans (∑ i ∈ Finset.range (R.card + 1),
      if i = R.card then c22 (p + R.card) (q + C.card) A.card B.card else 0)
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ R.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [sum_swap4]
    trans (∑ j ∈ Finset.range (C.card + 1),
        if i = R.card ∧ j = C.card then c22 (p + R.card) (q + C.card) A.card B.card else 0)
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hj_le : j ≤ C.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [sum_swap4]
      trans (∑ k ∈ Finset.range (A.card + 1),
          if i = R.card ∧ j = C.card ∧ k = A.card then
            c22 (p + R.card) (q + C.card) A.card B.card else 0)
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hk_le : k ≤ A.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [sum_swap4]
        trans (∑ l ∈ Finset.range (B.card + 1),
            if i = R.card ∧ j = C.card ∧ k = A.card ∧ l = B.card then
              c22 (p + R.card) (q + C.card) A.card B.card else 0)
        · refine Finset.sum_congr rfl fun l hl => ?_
          have hl_le : l ≤ B.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
          have hpull : ∑ x : ZMod 23, ∑ y : ZMod 23,
              ((linePoly R).coeff i * (linePoly C).coeff j *
               (linePoly A).coeff k * (linePoly B).coeff l) *
                (x ^ (p + i) * y ^ (q + j) * (x - y) ^ k * (x + y) ^ l) =
              ((linePoly R).coeff i * (linePoly C).coeff j *
               (linePoly A).coeff k * (linePoly B).coeff l) *
              ∑ x : ZMod 23, ∑ y : ZMod 23,
                x ^ (p + i) * y ^ (q + j) * (x - y) ^ k * (x + y) ^ l := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
          rw [hpull, sum_monomial_eq _ _ _ _ (by omega)]
          split_ifs with htop
          · rcases htop with ⟨rfl, rfl, rfl, rfl⟩
            rw [hlead R, hlead C, hlead A, hlead B]; ring
          · have hlt : (p + i) + (q + j) + k + l ≠ 44 := by omega
            simp [c22, hlt]
        · by_cases h3 : i = R.card ∧ j = C.card ∧ k = A.card
          · rcases h3 with ⟨rfl, rfl, rfl⟩
            simp [Finset.sum_ite_eq', Finset.mem_range]
          · rw [if_neg h3]
            exact Finset.sum_eq_zero fun l _ => if_neg (fun h => h3 ⟨h.1, h.2.1, h.2.2.1⟩)
      · by_cases h2 : i = R.card ∧ j = C.card
        · rcases h2 with ⟨rfl, rfl⟩
          simp [Finset.sum_ite_eq', Finset.mem_range]
        · rw [if_neg h2]
          exact Finset.sum_eq_zero fun k _ => if_neg (fun h => h2 ⟨h.1, h.2.1⟩)
    · by_cases h1 : i = R.card
      · subst h1
        simp [Finset.sum_ite_eq', Finset.mem_range]
      · simp [h1]
  · simp [Finset.sum_ite_eq', Finset.mem_range]

private theorem exists_superset_card {S : Finset (ZMod 23)} {k : ℕ}
    (hlo : S.card ≤ k) (hhi : k ≤ 23) :
    ∃ T : Finset (ZMod 23), S ⊆ T ∧ T.card = k :=
  Finset.exists_superset_card_eq hlo (by simpa [ZMod.card] using hhi)

private theorem prod_zero_of_dominating
    {D : Finset (ZMod 23 × ZMod 23)} (hD : IsDominating 23 D)
    {R C A B : Finset (ZMod 23)}
    (hR : D.image Prod.fst ⊆ R)
    (hC : D.image Prod.snd ⊆ C)
    (hA : D.image (fun p => p.1 - p.2) ⊆ A)
    (hB : D.image (fun p => p.1 + p.2) ⊆ B)
    (x y : ZMod 23) :
    (linePoly R).eval x * (linePoly C).eval y *
    (linePoly A).eval (x - y) * (linePoly B).eval (x + y) = 0 := by
  obtain ⟨q, hq, hatt⟩ := hD (x, y)
  rcases hatt with h1 | h2 | h3 | h4
  · simp [linePoly_eval_zero_of_mem (hR (Finset.mem_image.mpr ⟨q, hq, h1⟩))]
  · simp [linePoly_eval_zero_of_mem (hC (Finset.mem_image.mpr ⟨q, hq, h2⟩))]
  · simp [linePoly_eval_zero_of_mem (hA (Finset.mem_image.mpr ⟨q, hq, h3⟩))]
  · simp [linePoly_eval_zero_of_mem (hB (Finset.mem_image.mpr ⟨q, hq, h4⟩))]

private theorem proj_cards_eq_11
    {D : Finset (ZMod 23 × ZMod 23)} (hD : IsDominating 23 D) (hcard : D.card ≤ 11) :
    (D.image Prod.fst).card = 11 ∧
    (D.image Prod.snd).card = 11 ∧
    (D.image (fun p => p.1 - p.2)).card = 11 ∧
    (D.image (fun p => p.1 + p.2)).card = 11 := by
  set R := D.image Prod.fst
  set C := D.image Prod.snd
  set A := D.image (fun p => p.1 - p.2)
  set B := D.image (fun p => p.1 + p.2)
  have hRle : R.card ≤ 11 := le_trans Finset.card_image_le hcard
  have hCle : C.card ≤ 11 := le_trans Finset.card_image_le hcard
  have hAle : A.card ≤ 11 := le_trans Finset.card_image_le hcard
  have hBle : B.card ≤ 11 := le_trans Finset.card_image_le hcard
  have hReq : R.card = 11 := by
    by_contra hne
    obtain ⟨R', hRR', hR'c⟩ := exists_superset_card (show R.card ≤ 10 by omega) (by omega)
    obtain ⟨C', hCC', hC'c⟩ := exists_superset_card hCle (by omega)
    obtain ⟨A', hAA', hA'c⟩ := exists_superset_card hAle (by omega)
    obtain ⟨B', hBB', hB'c⟩ := exists_superset_card hBle (by omega)
    have h0 : ∑ x : ZMod 23, ∑ y : ZMod 23,
        x ^ 0 * y ^ 1 * ((linePoly R').eval x * (linePoly C').eval y *
          (linePoly A').eval (x - y) * (linePoly B').eval (x + y)) = 0 :=
      Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by
        rw [prod_zero_of_dominating hD hRR' hCC' hAA' hBB' x y, mul_zero]
    rw [sum_weighted_prod_eq_c22 R' C' A' B' 0 1 (by omega), hR'c, hC'c, hA'c, hB'c] at h0
    exact (by decide : c22 10 12 11 11 ≠ 0) h0
  have hCeq : C.card = 11 := by
    by_contra hne
    obtain ⟨R', hRR', hR'c⟩ := exists_superset_card hRle (by omega)
    obtain ⟨C', hCC', hC'c⟩ := exists_superset_card (show C.card ≤ 10 by omega) (by omega)
    obtain ⟨A', hAA', hA'c⟩ := exists_superset_card hAle (by omega)
    obtain ⟨B', hBB', hB'c⟩ := exists_superset_card hBle (by omega)
    have h0 : ∑ x : ZMod 23, ∑ y : ZMod 23,
        x ^ 1 * y ^ 0 * ((linePoly R').eval x * (linePoly C').eval y *
          (linePoly A').eval (x - y) * (linePoly B').eval (x + y)) = 0 :=
      Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by
        rw [prod_zero_of_dominating hD hRR' hCC' hAA' hBB' x y, mul_zero]
    rw [sum_weighted_prod_eq_c22 R' C' A' B' 1 0 (by omega), hR'c, hC'c, hA'c, hB'c] at h0
    exact (by decide : c22 12 10 11 11 ≠ 0) h0
  have hAeq : A.card = 11 := by
    by_contra hne
    obtain ⟨R', hRR', hR'c⟩ := exists_superset_card hRle (by omega)
    obtain ⟨C', hCC', hC'c⟩ := exists_superset_card hCle (by omega)
    obtain ⟨A', hAA', hA'c⟩ := exists_superset_card (show A.card ≤ 10 by omega) (by omega)
    obtain ⟨B', hBB', hB'c⟩ := exists_superset_card hBle (by omega)
    have h0 : ∑ x : ZMod 23, ∑ y : ZMod 23,
        x ^ 1 * y ^ 0 * ((linePoly R').eval x * (linePoly C').eval y *
          (linePoly A').eval (x - y) * (linePoly B').eval (x + y)) = 0 :=
      Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by
        rw [prod_zero_of_dominating hD hRR' hCC' hAA' hBB' x y, mul_zero]
    rw [sum_weighted_prod_eq_c22 R' C' A' B' 1 0 (by omega), hR'c, hC'c, hA'c, hB'c] at h0
    exact (by decide : c22 12 11 10 11 ≠ 0) h0
  have hBeq : B.card = 11 := by
    by_contra hne
    obtain ⟨R', hRR', hR'c⟩ := exists_superset_card hRle (by omega)
    obtain ⟨C', hCC', hC'c⟩ := exists_superset_card hCle (by omega)
    obtain ⟨A', hAA', hA'c⟩ := exists_superset_card hAle (by omega)
    obtain ⟨B', hBB', hB'c⟩ := exists_superset_card (show B.card ≤ 10 by omega) (by omega)
    have h0 : ∑ x : ZMod 23, ∑ y : ZMod 23,
        x ^ 0 * y ^ 1 * ((linePoly R').eval x * (linePoly C').eval y *
          (linePoly A').eval (x - y) * (linePoly B').eval (x + y)) = 0 :=
      Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by
        rw [prod_zero_of_dominating hD hRR' hCC' hAA' hBB' x y, mul_zero]
    rw [sum_weighted_prod_eq_c22 R' C' A' B' 0 1 (by omega), hR'c, hC'c, hA'c, hB'c] at h0
    exact (by decide : c22 11 12 11 10 ≠ 0) h0
  exact ⟨hReq, hCeq, hAeq, hBeq⟩

/-! ### Part 4: Symmetry induction forcing `R = C = -R` and `A = B = -A` -/

private theorem even_coeff_ok (d : Fin 12) (hd : 2 ≤ d.val) (hev : d.val % 2 = 0) :
    let rS := c22 (1 + (11 - d.val)) ((d.val - 1) + 11) 11 11 +
              c22 ((d.val - 1) + (11 - d.val)) (1 + 11) 11 11
    let cS := c22 (1 + 11) ((d.val - 1) + (11 - d.val)) 11 11 +
              c22 ((d.val - 1) + 11) (1 + (11 - d.val)) 11 11
    let aS := c22 (1 + 11) ((d.val - 1) + 11) (11 - d.val) 11 +
              c22 ((d.val - 1) + 11) (1 + 11) (11 - d.val) 11
    let bS := c22 (1 + 11) ((d.val - 1) + 11) 11 (11 - d.val) +
              c22 ((d.val - 1) + 11) (1 + 11) 11 (11 - d.val)
    let rY := c22 (11 - d.val) (d.val + 11) 11 11
    let cY := c22 11 (d.val + (11 - d.val)) 11 11
    let aY := c22 11 (d.val + 11) (11 - d.val) 11
    let bY := c22 11 (d.val + 11) 11 (11 - d.val)
    rS ≠ 0 ∧ rS + cS = 0 ∧ aS = 0 ∧ bS = 0 ∧
    rY = 0 ∧ cY = 0 ∧ aY ≠ 0 ∧ aY + bY = 0 := by
  decide +revert

private theorem odd_coeff_ok (d : Fin 12) (hd : 3 ≤ d.val) (hodd : d.val % 2 = 1) :
    let r1 := c22 ((d.val - 1) + (11 - d.val)) (1 + 11) 11 11
    let c1 := c22 ((d.val - 1) + 11) (1 + (11 - d.val)) 11 11
    let a1 := c22 ((d.val - 1) + 11) (1 + 11) (11 - d.val) 11
    let b1 := c22 ((d.val - 1) + 11) (1 + 11) 11 (11 - d.val)
    let r2 := c22 (11 - d.val) (d.val + 11) 11 11
    let c2 := c22 11 (d.val + (11 - d.val)) 11 11
    let a2 := c22 11 (d.val + 11) (11 - d.val) 11
    let b2 := c22 11 (d.val + 11) 11 (11 - d.val)
    let r3 := c22 (1 + (11 - d.val)) ((d.val - 1) + 11) 11 11
    let c3 := c22 (1 + 11) ((d.val - 1) + (11 - d.val)) 11 11
    let a3 := c22 (1 + 11) ((d.val - 1) + 11) (11 - d.val) 11
    let b3 := c22 (1 + 11) ((d.val - 1) + 11) 11 (11 - d.val)
    let r4 := c22 (d.val + (11 - d.val)) 11 11 11
    let c4 := c22 (d.val + 11) (11 - d.val) 11 11
    let a4 := c22 (d.val + 11) 11 (11 - d.val) 11
    let b4 := c22 (d.val + 11) 11 11 (11 - d.val)
    c1 = 0 ∧ c2 = 0 ∧ a1 = b1 ∧ a2 = b2 ∧ r1 * a2 - r2 * a1 ≠ 0 ∧
    r3 = 0 ∧ r4 = 0 ∧ a3 + b3 = 0 ∧ a4 + b4 = 0 ∧ c3 * a4 - c4 * a3 ≠ 0 := by
  decide +revert

private theorem poly_symmetry_step
    (cR cC cA cB : ℕ → ZMod 23)
    (h0R : cR 0 = 1) (h0C : cC 0 = 1) (h0A : cA 0 = 1) (h0B : cB 0 = 1)
    (h1R : cR 1 = 0) (h1C : cC 1 = 0) (h1A : cA 1 = 0) (h1B : cB 1 = 0)
    (hvan : ∀ x y : ZMod 23,
      (∑ i ∈ Finset.range 12, cR i * x ^ (11 - i)) *
      (∑ j ∈ Finset.range 12, cC j * y ^ (11 - j)) *
      (∑ k ∈ Finset.range 12, cA k * (x - y) ^ (11 - k)) *
      (∑ l ∈ Finset.range 12, cB l * (x + y) ^ (11 - l)) = 0) :
    ∀ d : ℕ, 1 ≤ d → d ≤ 11 →
      (if d % 2 = 0 then cR d = cC d ∧ cA d = cB d
       else cR d = 0 ∧ cC d = 0 ∧ cA d = 0 ∧ cB d = 0) := by
  let coefTerm (p q i j k l : ℕ) : ZMod 23 :=
    (cR i * cC j * cA k * cB l) * c22 (p + (11 - i)) (q + (11 - j)) (11 - k) (11 - l)
  let degEq (p q d : ℕ) : ZMod 23 :=
    cR d * c22 (p + (11 - d)) (q + 11) 11 11 +
    cC d * c22 (p + 11) (q + (11 - d)) 11 11 +
    cA d * c22 (p + 11) (q + 11) (11 - d) 11 +
    cB d * c22 (p + 11) (q + 11) 11 (11 - d)
  have key_diff (p q d : ℕ) (hpq : p + q = d) (hd1 : 1 ≤ d) (hd11 : d ≤ 11) :
      (∑ x : ZMod 23, ∑ y : ZMod 23, x ^ p * y ^ q *
        ((∑ i ∈ Finset.range d, cR i * x ^ (11 - i)) *
         (∑ j ∈ Finset.range d, cC j * y ^ (11 - j)) *
         (∑ k ∈ Finset.range d, cA k * (x - y) ^ (11 - k)) *
         (∑ l ∈ Finset.range d, cB l * (x + y) ^ (11 - l)))) + degEq p q d = 0 := by
    have hexpand (n : ℕ) (x y : ZMod 23) :
        x ^ p * y ^ q *
          ((∑ i ∈ Finset.range n, cR i * x ^ (11 - i)) *
           (∑ j ∈ Finset.range n, cC j * y ^ (11 - j)) *
           (∑ k ∈ Finset.range n, cA k * (x - y) ^ (11 - k)) *
           (∑ l ∈ Finset.range n, cB l * (x + y) ^ (11 - l))) =
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n,
          (cR i * cC j * cA k * cB l) *
            (x ^ (p + (11 - i)) * y ^ (q + (11 - j)) * (x - y) ^ (11 - k) * (x + y) ^ (11 - l)) := by
      rw [mul_four_sums, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [pow_add, pow_add]; ring
    let rawTerm (x y : ZMod 23) (i j k l : ℕ) : ZMod 23 :=
      (cR i * cC j * cA k * cB l) *
        (x ^ (p + (11 - i)) * y ^ (q + (11 - j)) * (x - y) ^ (11 - k) * (x + y) ^ (11 - l))
    have hpoint (x y : ZMod 23) :
        x ^ p * y ^ q *
          ((∑ i ∈ Finset.range d, cR i * x ^ (11 - i)) *
           (∑ j ∈ Finset.range d, cC j * y ^ (11 - j)) *
           (∑ k ∈ Finset.range d, cA k * (x - y) ^ (11 - k)) *
           (∑ l ∈ Finset.range d, cB l * (x + y) ^ (11 - l))) +
        (∑ i ∈ Finset.range 12, ∑ j ∈ Finset.range 12,
         ∑ k ∈ Finset.range 12, ∑ l ∈ Finset.range 12,
           if i < d ∧ j < d ∧ k < d ∧ l < d then (0 : ZMod 23) else rawTerm x y i j k l) = 0 := by
      have hfilt (f : ℕ → ZMod 23) : ∑ i ∈ Finset.range d, f i =
          ∑ i ∈ Finset.range 12, if i < d then f i else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (by ext a; simp; omega) (fun _ _ => rfl)
      have hpart_ite : ∑ i ∈ Finset.range d, ∑ j ∈ Finset.range d,
          ∑ k ∈ Finset.range d, ∑ l ∈ Finset.range d, rawTerm x y i j k l =
          ∑ i ∈ Finset.range 12, ∑ j ∈ Finset.range 12,
          ∑ k ∈ Finset.range 12, ∑ l ∈ Finset.range 12,
            if i < d ∧ j < d ∧ k < d ∧ l < d then rawTerm x y i j k l else 0 := by
        rw [hfilt]; refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i < d
        · simp only [hi, if_true, true_and]
          rw [hfilt]; refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j < d
          · simp only [hj, if_true, true_and]
            rw [hfilt]; refine Finset.sum_congr rfl fun k _ => ?_
            by_cases hk : k < d
            · simp only [hk, if_true, true_and]; exact hfilt _
            · simp [hk]
          · simp [hj]
        · simp [hi]
      rw [hexpand d x y]
      change (∑ i ∈ Finset.range d, ∑ j ∈ Finset.range d,
        ∑ k ∈ Finset.range d, ∑ l ∈ Finset.range d, rawTerm x y i j k l) + _ = 0
      rw [hpart_ite, ← Finset.sum_add_distrib]
      have hvanxy : ∑ i ∈ Finset.range 12, ∑ j ∈ Finset.range 12,
          ∑ k ∈ Finset.range 12, ∑ l ∈ Finset.range 12, rawTerm x y i j k l = 0 := by
        rw [← hexpand 12 x y, hvan x y, mul_zero]
      trans (∑ i ∈ Finset.range 12, ∑ j ∈ Finset.range 12,
          ∑ k ∈ Finset.range 12, ∑ l ∈ Finset.range 12, rawTerm x y i j k l)
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun l _ => ?_
        split_ifs <;> ring
      · exact hvanxy
    have hsum_rem :
        ∑ x : ZMod 23, ∑ y : ZMod 23,
          ∑ i ∈ Finset.range 12, ∑ j ∈ Finset.range 12,
          ∑ k ∈ Finset.range 12, ∑ l ∈ Finset.range 12,
            (if i < d ∧ j < d ∧ k < d ∧ l < d then (0 : ZMod 23) else rawTerm x y i j k l) =
        ∑ i ∈ Finset.range 12, ∑ j ∈ Finset.range 12,
        ∑ k ∈ Finset.range 12, ∑ l ∈ Finset.range 12,
          (if i < d ∧ j < d ∧ k < d ∧ l < d then (0 : ZMod 23) else coefTerm p q i j k l) := by
      rw [sum_swap4]; refine Finset.sum_congr rfl fun i hi => ?_
      rw [sum_swap4]; refine Finset.sum_congr rfl fun j hj => ?_
      rw [sum_swap4]; refine Finset.sum_congr rfl fun k hk => ?_
      rw [sum_swap4]; refine Finset.sum_congr rfl fun l hl => ?_
      have h1 := Finset.mem_range.mp hi; have h2 := Finset.mem_range.mp hj
      have h3 := Finset.mem_range.mp hk; have h4 := Finset.mem_range.mp hl
      by_cases hlt4 : i < d ∧ j < d ∧ k < d ∧ l < d
      · simp [hlt4]
      · simp only [hlt4, ↓reduceIte, rawTerm, coefTerm]
        have hpull : ∑ x : ZMod 23, ∑ y : ZMod 23,
            (cR i * cC j * cA k * cB l) *
              (x ^ (p + (11 - i)) * y ^ (q + (11 - j)) * (x - y) ^ (11 - k) * (x + y) ^ (11 - l)) =
            (cR i * cC j * cA k * cB l) *
            ∑ x : ZMod 23, ∑ y : ZMod 23,
              x ^ (p + (11 - i)) * y ^ (q + (11 - j)) * (x - y) ^ (11 - k) * (x + y) ^ (11 - l) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
        rw [hpull]
        exact congrArg _ (sum_monomial_eq _ _ _ _ (by omega))
    have hrem : ∑ i ∈ Finset.range 12, ∑ j ∈ Finset.range 12,
        ∑ k ∈ Finset.range 12, ∑ l ∈ Finset.range 12,
          (if i < d ∧ j < d ∧ k < d ∧ l < d then (0 : ZMod 23) else coefTerm p q i j k l) =
        degEq p q d := by
      have hdmem : d ∈ Finset.range 12 := Finset.mem_range.mpr (by omega)
      have h0mem : 0 ∈ Finset.range 12 := Finset.mem_range.mpr (by omega)
      have hdne0 : d ≠ 0 := by omega
      have hsingle (i j k l : ℕ) (hi : i < 12) (hj : j < 12) (hk : k < 12) (hl : l < 12) :
          (if i < d ∧ j < d ∧ k < d ∧ l < d then (0 : ZMod 23) else coefTerm p q i j k l) =
          (if i = d ∧ j = 0 ∧ k = 0 ∧ l = 0 then cR d * c22 (p + (11 - d)) (q + 11) 11 11 else 0) +
          (if i = 0 ∧ j = d ∧ k = 0 ∧ l = 0 then cC d * c22 (p + 11) (q + (11 - d)) 11 11 else 0) +
          (if i = 0 ∧ j = 0 ∧ k = d ∧ l = 0 then cA d * c22 (p + 11) (q + 11) (11 - d) 11 else 0) +
          (if i = 0 ∧ j = 0 ∧ k = 0 ∧ l = d then cB d * c22 (p + 11) (q + 11) 11 (11 - d) else 0) := by
        by_cases hlt4 : i < d ∧ j < d ∧ k < d ∧ l < d
        · rw [if_pos hlt4]
          simp [show ¬(i = d ∧ j = 0 ∧ k = 0 ∧ l = 0) by omega,
                show ¬(i = 0 ∧ j = d ∧ k = 0 ∧ l = 0) by omega,
                show ¬(i = 0 ∧ j = 0 ∧ k = d ∧ l = 0) by omega,
                show ¬(i = 0 ∧ j = 0 ∧ k = 0 ∧ l = d) by omega]
        · rw [if_neg hlt4]
          by_cases hgt : d < i + j + k + l
          · have hne44 : (p + (11 - i)) + (q + (11 - j)) + (11 - k) + (11 - l) ≠ 44 := by omega
            simp [coefTerm, c22, hne44,
              show ¬(i = d ∧ j = 0 ∧ k = 0 ∧ l = 0) by omega,
              show ¬(i = 0 ∧ j = d ∧ k = 0 ∧ l = 0) by omega,
              show ¬(i = 0 ∧ j = 0 ∧ k = d ∧ l = 0) by omega,
              show ¬(i = 0 ∧ j = 0 ∧ k = 0 ∧ l = d) by omega]
          · have hcase : (i = d ∧ j = 0 ∧ k = 0 ∧ l = 0) ∨ (i = 0 ∧ j = d ∧ k = 0 ∧ l = 0) ∨
                         (i = 0 ∧ j = 0 ∧ k = d ∧ l = 0) ∨ (i = 0 ∧ j = 0 ∧ k = 0 ∧ l = d) := by omega
            rcases hcase with ⟨hi0, hjd, hk0, hl0⟩ | ⟨hi0, hjd, hk0, hl0⟩ |
                              ⟨hi0, hj0, hkd, hl0⟩ | ⟨hi0, hj0, hk0, hld⟩
            · simp [coefTerm, hi0, hjd, hk0, hl0, hdne0, hdne0.symm, h0C, h0A, h0B]
            · simp [coefTerm, hi0, hjd, hk0, hl0, hdne0, hdne0.symm, h0R, h0A, h0B]
            · simp [coefTerm, hi0, hj0, hkd, hl0, hdne0, hdne0.symm, h0R, h0C, h0B]
            · simp [coefTerm, hi0, hj0, hk0, hld, hdne0, hdne0.symm, h0R, h0C, h0A]
      have hsing (a b c e : ℕ) (ha : a ∈ Finset.range 12) (hb : b ∈ Finset.range 12)
          (hc : c ∈ Finset.range 12) (he : e ∈ Finset.range 12) (v : ZMod 23) :
          ∑ i ∈ Finset.range 12, ∑ j ∈ Finset.range 12,
          ∑ k ∈ Finset.range 12, ∑ l ∈ Finset.range 12,
            (if i = a ∧ j = b ∧ k = c ∧ l = e then v else 0) = v := by
        have : ∀ x ∈ Finset.range 12,
            ∑ j ∈ Finset.range 12, ∑ k ∈ Finset.range 12, ∑ l ∈ Finset.range 12,
              (if x = a ∧ j = b ∧ k = c ∧ l = e then v else 0) = if x = a then v else 0 := by
          intro x _
          by_cases hx : x = a
          · subst hx; simp only [true_and, ↓reduceIte]
            have : ∀ y ∈ Finset.range 12,
                ∑ k ∈ Finset.range 12, ∑ l ∈ Finset.range 12,
                  (if y = b ∧ k = c ∧ l = e then v else 0) = if y = b then v else 0 := by
              intro y _
              by_cases hy : y = b
              · subst hy; simp only [true_and, ↓reduceIte]
                have : ∀ z ∈ Finset.range 12,
                    ∑ l ∈ Finset.range 12, (if z = c ∧ l = e then v else 0) = if z = c then v else 0 := by
                  intro z _
                  by_cases hz : z = c
                  · subst hz; simp [Finset.sum_ite_eq', he]
                  · simp [hz]
                rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']; simp [hc]
              · simp [hy]
            rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']; simp [hb]
          · simp [hx]
        rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']; simp [ha]
      calc _ = ∑ i ∈ Finset.range 12, ∑ j ∈ Finset.range 12, ∑ k ∈ Finset.range 12, ∑ l ∈ Finset.range 12,
            ((if i = d ∧ j = 0 ∧ k = 0 ∧ l = 0 then cR d * c22 (p + (11 - d)) (q + 11) 11 11 else 0) +
             (if i = 0 ∧ j = d ∧ k = 0 ∧ l = 0 then cC d * c22 (p + 11) (q + (11 - d)) 11 11 else 0) +
             (if i = 0 ∧ j = 0 ∧ k = d ∧ l = 0 then cA d * c22 (p + 11) (q + 11) (11 - d) 11 else 0) +
             (if i = 0 ∧ j = 0 ∧ k = 0 ∧ l = d then cB d * c22 (p + 11) (q + 11) 11 (11 - d) else 0)) :=
          Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj =>
            Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun l hl =>
              hsingle i j k l (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
                (Finset.mem_range.mp hk) (Finset.mem_range.mp hl)
        _ = degEq p q d := by
          simp_rw [Finset.sum_add_distrib]
          rw [hsing d 0 0 0 hdmem h0mem h0mem h0mem,
              hsing 0 d 0 0 h0mem hdmem h0mem h0mem,
              hsing 0 0 d 0 h0mem h0mem hdmem h0mem,
              hsing 0 0 0 d h0mem h0mem h0mem hdmem]
    have htotal : (∑ x : ZMod 23, ∑ y : ZMod 23,
        (x ^ p * y ^ q *
          ((∑ i ∈ Finset.range d, cR i * x ^ (11 - i)) *
           (∑ j ∈ Finset.range d, cC j * y ^ (11 - j)) *
           (∑ k ∈ Finset.range d, cA k * (x - y) ^ (11 - k)) *
           (∑ l ∈ Finset.range d, cB l * (x + y) ^ (11 - l))) +
         ∑ i ∈ Finset.range 12, ∑ j ∈ Finset.range 12,
         ∑ k ∈ Finset.range 12, ∑ l ∈ Finset.range 12,
           if i < d ∧ j < d ∧ k < d ∧ l < d then (0 : ZMod 23) else rawTerm x y i j k l)) = 0 :=
      Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => hpoint x y
    simp_rw [Finset.sum_add_distrib] at htotal
    rw [hsum_rem, hrem] at htotal
    exact htotal
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro hd1 hd11
    by_cases h1 : d = 1
    · subst h1; simp [h1R, h1C, h1A, h1B]
    · have ih' : ∀ m < d, if m % 2 = 0 then cR m = cC m ∧ cA m = cB m
                          else cR m = 0 ∧ cC m = 0 ∧ cA m = 0 ∧ cB m = 0 := by
        intro m hm
        by_cases hm0 : m = 0
        · subst hm0; simp [h0R, h0C, h0A, h0B]
        · exact ih m hm (by omega) (by omega)
      let Q1 (t : ZMod 23) : ZMod 23 := ∑ i ∈ Finset.range d, cR i * t ^ (11 - i)
      let Q2 (t : ZMod 23) : ZMod 23 := ∑ k ∈ Finset.range d, cA k * t ^ (11 - k)
      let H (x y : ZMod 23) : ZMod 23 := Q1 x * Q1 y * Q2 (x - y) * Q2 (x + y)
      have hQ1_eq (t : ZMod 23) : ∑ j ∈ Finset.range d, cC j * t ^ (11 - j) = Q1 t :=
        Finset.sum_congr rfl fun j hj => by
          have h := ih' j (Finset.mem_range.mp hj)
          split_ifs at h
          · rw [h.1]
          · rw [h.1, h.2.1]
      have hQ2_eq (t : ZMod 23) : ∑ l ∈ Finset.range d, cB l * t ^ (11 - l) = Q2 t :=
        Finset.sum_congr rfl fun l hl => by
          have h := ih' l (Finset.mem_range.mp hl)
          split_ifs at h
          · rw [h.2]
          · rw [h.2.2.1, h.2.2.2]
      have hQ1_odd (t : ZMod 23) : Q1 (-t) = -Q1 t := by
        unfold Q1; rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi_lt : i < d := Finset.mem_range.mp hi
        have h := ih' i hi_lt
        split_ifs at h with hev
        · have hpow : (-t) ^ (11 - i) = -(t ^ (11 - i)) := by
            rw [neg_eq_neg_one_mul, mul_pow, Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))]; ring
          rw [hpow]; ring
        · simp [h.1]
      have hQ2_odd (t : ZMod 23) : Q2 (-t) = -Q2 t := by
        unfold Q2; rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk_lt : k < d := Finset.mem_range.mp hk
        have h := ih' k hk_lt
        split_ifs at h with hev
        · have hpow : (-t) ^ (11 - k) = -(t ^ (11 - k)) := by
            rw [neg_eq_neg_one_mul, mul_pow, Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))]; ring
          rw [hpow]; ring
        · simp [h.2.2.1]
      have hH_swap (x y : ZMod 23) : H y x = -H x y := by
        unfold H; rw [show y - x = -(x - y) by ring, hQ2_odd, add_comm y x]; ring
      have hH_neg_y (x y : ZMod 23) : H x (-y) = -H x y := by
        unfold H; rw [hQ1_odd y, show x - -y = x + y by ring, show x + -y = x - y by ring]; ring
      have hH_neg_x (x y : ZMod 23) : H (-x) y = -H x y := by
        unfold H
        rw [hQ1_odd x, show -x - y = -(x + y) by ring, show -x + y = -(x - y) by ring,
            hQ2_odd, hQ2_odd]; ring
      have hH_rw (p q : ℕ) (x y : ZMod 23) :
          x ^ p * y ^ q *
            ((∑ i ∈ Finset.range d, cR i * x ^ (11 - i)) *
             (∑ j ∈ Finset.range d, cC j * y ^ (11 - j)) *
             (∑ k ∈ Finset.range d, cA k * (x - y) ^ (11 - k)) *
             (∑ l ∈ Finset.range d, cB l * (x + y) ^ (11 - l))) =
          x ^ p * y ^ q * H x y := by
        rw [hQ1_eq y, hQ2_eq (x + y)]
      have kill_even_x (p q : ℕ) (hp : p % 2 = 0) :
          ∑ x : ZMod 23, ∑ y : ZMod 23, x ^ p * y ^ q * H x y = 0 := by
        have hneg : ∑ x : ZMod 23, ∑ y : ZMod 23, x ^ p * y ^ q * H x y =
            - ∑ x : ZMod 23, ∑ y : ZMod 23, x ^ p * y ^ q * H x y := by
          conv_lhs => rw [← Fintype.sum_equiv (Equiv.neg (ZMod 23)) _ _ (fun _ => rfl)]
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun y _ => ?_
          simp only [Equiv.neg_apply, Even.neg_pow (Nat.even_iff.mpr hp) x, hH_neg_x]; ring
        have h2 : (2 : ZMod 23) * ∑ x : ZMod 23, ∑ y : ZMod 23, x ^ p * y ^ q * H x y = 0 := by
          linear_combination hneg
        exact (mul_eq_zero.mp h2).resolve_left (by decide)
      have kill_even_y (p q : ℕ) (hq : q % 2 = 0) :
          ∑ x : ZMod 23, ∑ y : ZMod 23, x ^ p * y ^ q * H x y = 0 := by
        have hneg : ∑ x : ZMod 23, ∑ y : ZMod 23, x ^ p * y ^ q * H x y =
            - ∑ x : ZMod 23, ∑ y : ZMod 23, x ^ p * y ^ q * H x y := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          conv_lhs => rw [← Fintype.sum_equiv (Equiv.neg (ZMod 23)) _ _ (fun _ => rfl)]
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun y _ => ?_
          simp only [Equiv.neg_apply, Even.neg_pow (Nat.even_iff.mpr hq) y, hH_neg_y]; ring
        have h2 : (2 : ZMod 23) * ∑ x : ZMod 23, ∑ y : ZMod 23, x ^ p * y ^ q * H x y = 0 := by
          linear_combination hneg
        exact (mul_eq_zero.mp h2).resolve_left (by decide)
      have kill_sym (p q : ℕ) :
          (∑ x : ZMod 23, ∑ y : ZMod 23, x ^ p * y ^ q * H x y) +
          (∑ x : ZMod 23, ∑ y : ZMod 23, x ^ q * y ^ p * H x y) = 0 := by
        have hneg : ∑ x : ZMod 23, ∑ y : ZMod 23, x ^ q * y ^ p * H x y =
            - ∑ x : ZMod 23, ∑ y : ZMod 23, x ^ p * y ^ q * H x y := by
          rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [hH_swap x y]; ring
        rw [hneg, add_neg_cancel]
      have hd2 : 2 ≤ d := by omega
      by_cases hev : d % 2 = 0
      · rw [if_pos hev]
        obtain ⟨hrS, hrcS, haS, hbS, hrY, hcY, haY, habY⟩ :=
          even_coeff_ok ⟨d, by omega⟩ hd2 hev
        have e1 := key_diff 1 (d - 1) d (by omega) hd1 hd11
        have e2 := key_diff (d - 1) 1 d (by omega) hd1 hd11
        have eS : degEq 1 (d - 1) d + degEq (d - 1) 1 d = 0 := by
          have hs := kill_sym 1 (d - 1)
          simp_rw [hH_rw] at e1 e2
          linear_combination e1 + e2 - hs
        have eY : degEq 0 d d = 0 := by
          have hy := key_diff 0 d d (by omega) hd1 hd11
          simp_rw [hH_rw] at hy
          rw [kill_even_y 0 d hev, zero_add] at hy
          exact hy
        constructor
        · have hrc : (c22 (1 + (11 - d)) ((d - 1) + 11) 11 11 +
                      c22 ((d - 1) + (11 - d)) (1 + 11) 11 11) * (cR d - cC d) = 0 := by
            unfold degEq at eS
            linear_combination eS - cC d * hrcS - cA d * haS - cB d * hbS
          exact sub_eq_zero.mp ((mul_eq_zero.mp hrc).resolve_left hrS)
        · have hab : c22 11 (d + 11) (11 - d) 11 * (cA d - cB d) = 0 := by
            unfold degEq at eY
            simp only [zero_add] at eY
            linear_combination eY - cR d * hrY - cC d * hcY - cB d * habY
          exact sub_eq_zero.mp ((mul_eq_zero.mp hab).resolve_left haY)
      · rw [if_neg hev]
        have hd3 : 3 ≤ d := by omega
        have hdodd : d % 2 = 1 := by omega
        obtain ⟨hc1, hc2, hab1, hab2, hdetR, hr3, hr4, hab3, hab4, hdetC⟩ :=
          odd_coeff_ok ⟨d, by omega⟩ hd3 hdodd
        have hRa : degEq (d - 1) 1 d = 0 := by
          have h := key_diff (d - 1) 1 d (by omega) hd1 hd11
          simp_rw [hH_rw] at h; rw [kill_even_x (d - 1) 1 (by omega), zero_add] at h; exact h
        have hRb : degEq 0 d d = 0 := by
          have h := key_diff 0 d d (by omega) hd1 hd11
          simp_rw [hH_rw] at h; rw [kill_even_x 0 d (by omega), zero_add] at h; exact h
        have hCa : degEq 1 (d - 1) d = 0 := by
          have h := key_diff 1 (d - 1) d (by omega) hd1 hd11
          simp_rw [hH_rw] at h; rw [kill_even_y 1 (d - 1) (by omega), zero_add] at h; exact h
        have hCb : degEq d 0 d = 0 := by
          have h := key_diff d 0 d (by omega) hd1 hd11
          simp_rw [hH_rw] at h; rw [kill_even_y d 0 (by omega), zero_add] at h; exact h
        have eRa : c22 ((d - 1) + (11 - d)) (1 + 11) 11 11 * cR d +
                   c22 ((d - 1) + 11) (1 + 11) (11 - d) 11 * (cA d + cB d) = 0 := by
          unfold degEq at hRa; linear_combination hRa - cC d * hc1 - cB d * hab1.symm
        have eRb : c22 (11 - d) (d + 11) 11 11 * cR d +
                   c22 11 (d + 11) (11 - d) 11 * (cA d + cB d) = 0 := by
          unfold degEq at hRb; simp only [zero_add] at hRb
          linear_combination hRb - cC d * hc2 - cB d * hab2.symm
        have eCa : c22 (1 + 11) ((d - 1) + (11 - d)) 11 11 * cC d +
                   c22 (1 + 11) ((d - 1) + 11) (11 - d) 11 * (cA d - cB d) = 0 := by
          unfold degEq at hCa; linear_combination hCa - cR d * hr3 - cB d * hab3
        have eCb : c22 (d + 11) (11 - d) 11 11 * cC d +
                   c22 (d + 11) 11 (11 - d) 11 * (cA d - cB d) = 0 := by
          unfold degEq at hCb; simp only [zero_add] at hCb
          linear_combination hCb - cR d * hr4 - cB d * hab4
        have solve2 (u v a1 b1 a2 b2 : ZMod 23) (hd : a1 * b2 - a2 * b1 ≠ 0)
            (h1 : a1 * u + b1 * v = 0) (h2 : a2 * u + b2 * v = 0) : u = 0 ∧ v = 0 :=
          ⟨(mul_eq_zero.mp (by linear_combination b2 * h1 - b1 * h2)).resolve_left hd,
           (mul_eq_zero.mp (by linear_combination -a2 * h1 + a1 * h2)).resolve_left hd⟩
        obtain ⟨hRd0, hApB⟩ := solve2 _ _ _ _ _ _ hdetR eRa eRb
        obtain ⟨hCd0, hAmB⟩ := solve2 _ _ _ _ _ _ hdetC eCa eCb
        have hAd0 : cA d = 0 :=
          (mul_eq_zero.mp (show (2 : ZMod 23) * cA d = 0 by linear_combination hApB + hAmB)).resolve_left (by decide)
        have hBd0 : cB d = 0 := by linear_combination hApB - hAd0
        exact ⟨hRd0, hCd0, hAd0, hBd0⟩

/-! ### Part 6: Kernel-checked certificate over the 42 orbits (846 compatible pairs) -/

private def norm23 (x : Nat) : Nat :=
  let r := x % 23
  if r > 11 then 23 - r else r

private def sumSq23Mask (m : Nat) : Nat :=
  (List.range 11).foldl (fun acc i =>
    let k := i + 1
    if m.testBit k then (acc + k * k) % 23 else acc) 0

private def scaleMask (s m : Nat) : Nat :=
  (List.range 11).foldl (fun acc i =>
    let k := i + 1
    if m.testBit k then acc ||| (1 <<< norm23 (s * k)) else acc) 0

private def masksBySS : Nat → List Nat
  | 0 => [222, 490, 700, 814, 858, 1268, 1382, 1738, 1904, 1926, 2482, 2532, 2618, 2668, 2900, 3186, 3228, 3342, 3496, 3730, 3780, 3864]
  | 1 => [252, 366, 754, 888, 910, 1478, 1614, 1768, 1956, 2000, 2170, 2358, 2714, 2764, 3238, 3282, 3372, 3416, 3606, 3760, 3874]
  | 2 => [462, 630, 940, 984, 1458, 1508, 1594, 1644, 1876, 2222, 2266, 2454, 2590, 2744, 2858, 3158, 3312, 3426, 3468, 3636, 3970]
  | 3 => [442, 492, 726, 860, 994, 1146, 1334, 1690, 1740, 2142, 2296, 2410, 2484, 2620, 2954, 3188, 3522, 3658, 3732, 3846, 4000]
  | 4 => [318, 756, 870, 1198, 1242, 1430, 1566, 1720, 1834, 2172, 2506, 2674, 2716, 2830, 2984, 3284, 3398, 3552, 3688, 3876, 3920]
  | 5 => [414, 966, 1118, 1272, 1386, 1460, 1596, 1930, 2268, 2382, 2536, 2726, 2770, 2860, 2904, 3378, 3428, 3784, 3972]
  | 6 => [444, 946, 996, 1148, 1482, 1650, 1692, 1806, 1960, 2278, 2362, 2412, 2646, 2800, 2914, 2956, 3242, 3474, 3524, 3610, 3660]
  | 7 => [498, 634, 822, 1244, 1358, 1512, 1702, 1746, 1836, 1880, 2458, 2508, 2676, 3010, 3118, 3162, 3350, 3504, 3640]
  | 8 => [374, 686, 730, 918, 1254, 1338, 1388, 1622, 1776, 1890, 1932, 2334, 2488, 2772, 2886, 3040, 3192, 3214, 3380, 3736, 3850]
  | 9 => [238, 470, 606, 760, 874, 948, 1434, 1484, 1652, 1986, 2230, 2364, 2866, 2916, 3244, 3288, 3402, 3476, 3612, 3746, 3880]
  | 10 => [500, 636, 970, 1310, 1464, 1748, 1862, 2016, 2418, 2460, 2730, 2962, 3012, 3164, 3298, 3432, 3622, 3666, 3976]
  | 11 => [732, 846, 1000, 1206, 1340, 1842, 1892, 2282, 2470, 2514, 2606, 2650, 2838, 2992, 3174, 3528, 3696, 3718, 3852]
  | 12 => [190, 742, 826, 876, 1394, 1436, 1706, 1938, 1988, 2158, 2390, 2544, 2680, 2702, 2868, 3270, 3354, 3404, 3748, 3792, 3906]
  | 13 => [378, 922, 972, 1258, 1446, 1490, 1582, 1626, 1814, 1968, 2254, 2420, 2732, 2776, 2890, 2964, 3250, 3300, 3384, 3668, 3936]
  | 14 => [430, 474, 798, 952, 1134, 1366, 1520, 1656, 1678, 1844, 2234, 2284, 2516, 2652, 2786, 2920, 3126, 3480, 4032]
  | 15 => [350, 504, 694, 828, 1230, 1396, 1708, 1752, 1866, 1940, 2110, 2662, 3016, 3222, 3356, 3490, 3626, 3858, 3908]
  | 16 => [246, 380, 882, 924, 1210, 1260, 1492, 1628, 1762, 1896, 2206, 2474, 2758, 2842, 2892, 3178, 3252, 3366, 3410, 3722, 3888]
  | 17 => [476, 746, 934, 978, 1086, 1638, 1992, 2236, 2350, 2394, 2738, 2788, 2872, 3274, 3440, 3462, 3598, 3752, 3984]
  | 18 => [486, 622, 854, 1008, 1182, 1450, 1734, 1818, 1868, 2290, 2424, 2446, 2614, 2968, 3150, 3304, 3492, 3536, 3628, 3672, 3860]
  | 19 => [718, 884, 1212, 1326, 1370, 1714, 1764, 1848, 2166, 2476, 2520, 2710, 2844, 2978, 3130, 3180, 3412, 3682, 3724]
  | 20 => [698, 748, 980, 1266, 1400, 1422, 1590, 1944, 2262, 2396, 2530, 2666, 2740, 2854, 2898, 3226, 3276, 3778, 3912]
  | 21 => [250, 438, 574, 1142, 1452, 1496, 1686, 1820, 1954, 2292, 2406, 2762, 2928, 2950, 3102, 3256, 3370, 3654, 3808]
  | 22 => [126, 670, 938, 1238, 1372, 1506, 1642, 1716, 1830, 1874, 2502, 2638, 2792, 2980, 3024, 3132, 3466, 3634, 3684]
  | _ => []

private def orbitReps : List Nat :=
  [126, 190, 222, 238, 318, 350, 366, 414, 430, 574, 606, 622, 670, 718, 798, 814, 1086, 1118, 1134, 1182, 1198, 1206, 1254, 1310, 1358, 1566, 1582, 1614, 1806, 1862, 2110, 2142, 2206, 2222, 2230, 2254, 2334, 2350, 2382, 2590, 2606, 2830]

private def orbitWitnesses : List (Nat × List (Nat × Nat × Nat)) := [
  (126, [(250,1,2), (438,1,3), (574,1,2), (1142,1,3), (1452,1,4), (1496,1,5), (1686,1,3), (1820,1,3), (1954,1,6), (2292,1,3), (2406,2,3), (2762,1,2), (2928,1,5), (2950,3,4), (3102,1,2), (3256,1,4), (3370,1,2), (3654,2,4), (3808,1,6)]),
  (190, [(252,1,3), (366,1,2), (754,1,5), (888,1,4), (910,1,2), (1478,1,7), (1614,1,2), (1768,1,4), (1956,2,7), (2000,1,5), (2170,1,2), (2358,1,3), (2714,1,2), (2764,2,4), (3238,2,3), (3282,1,5), (3372,1,4), (3416,1,5), (3606,1,3), (3760,2,7), (3874,2,3)]),
  (222, [(222,1,2), (490,1,2), (700,1,3), (814,1,2), (858,1,2), (1268,1,3), (1382,1,7), (1738,1,2), (1904,1,7), (1926,3,4), (2482,1,6), (2532,1,6), (2618,1,2), (2668,1,4), (2900,1,3), (3186,2,3), (3228,1,3), (3342,1,2), (3496,1,4), (3730,3,4), (3780,2,4), (3864,2,6)]),
  (238, [(486,1,6), (622,1,2), (854,1,3), (1008,1,5), (1182,1,2), (1450,1,2), (1734,6,7), (1818,1,2), (1868,1,7), (2290,1,5), (2424,1,5), (2446,1,2), (2614,1,3), (2968,2,5), (3150,1,2), (3304,1,6), (3492,1,6), (3536,1,5), (3628,2,7), (3672,1,5), (3860,1,3)]),
  (318, [(374,1,3), (686,1,2), (730,1,2), (918,1,3), (1254,2,3), (1338,1,2), (1388,1,4), (1622,1,3), (1776,1,5), (1890,2,3), (1932,1,8), (2334,1,2), (2488,1,4), (2772,1,3), (2886,2,4), (3040,1,8), (3192,1,4), (3214,1,2), (3380,1,3), (3736,1,8), (3850,1,2)]),
  (350, [(498,1,6), (634,1,2), (822,1,3), (1244,1,3), (1358,1,2), (1512,1,4), (1702,1,6), (1746,1,8), (1836,1,4), (1880,2,6), (2458,1,2), (2508,2,4), (2676,1,3), (3010,1,8), (3118,1,2), (3162,1,2), (3350,1,3), (3504,1,6), (3640,1,4)]),
  (366, [(462,1,2), (630,1,3), (940,1,6), (984,1,5), (1458,1,6), (1508,1,6), (1594,1,2), (1644,2,8), (1876,1,3), (2222,1,2), (2266,1,2), (2454,1,3), (2590,1,2), (2744,1,6), (2858,1,2), (3158,1,3), (3312,1,5), (3426,2,3), (3468,2,5), (3636,1,3), (3970,1,8)]),
  (414, [(500,1,3), (636,1,3), (970,1,2), (1310,1,2), (1464,1,4), (1748,1,3), (1862,1,7), (2016,1,7), (2418,1,7), (2460,1,3), (2730,1,2), (2962,1,8), (3012,1,7), (3164,1,3), (3298,2,3), (3432,1,4), (3622,2,3), (3666,2,8), (3976,1,8)]),
  (430, [(414,1,2), (966,1,7), (1118,1,2), (1272,1,5), (1386,1,2), (1460,1,3), (1596,1,3), (1930,1,2), (2268,1,3), (2382,1,2), (2536,1,7), (2726,1,8), (2770,1,5), (2860,2,7), (2904,1,5), (3378,2,3), (3428,1,7), (3784,1,8), (3972,1,8)]),
  (574, [(718,1,2), (884,1,3), (1212,1,3), (1326,1,2), (1370,1,2), (1714,2,3), (1764,2,4), (1848,1,4), (2166,1,3), (2476,1,4), (2520,1,5), (2710,1,3), (2844,1,3), (2978,2,3), (3130,1,2), (3180,1,4), (3412,1,3), (3682,2,3), (3724,2,5)]),
  (606, [(486,1,6), (622,1,2), (854,1,3), (1008,1,6), (1182,1,2), (1450,1,2), (1734,2,4), (1818,1,2), (1868,1,9), (2290,1,6), (2424,1,4), (2446,1,2), (2614,1,3), (2968,2,6), (3150,1,2), (3304,1,4), (3492,1,6), (3536,1,9), (3628,1,4), (3672,3,6), (3860,1,3)]),
  (622, [(378,1,2), (922,1,2), (972,2,5), (1258,1,2), (1446,1,6), (1490,1,5), (1582,1,2), (1626,1,2), (1814,1,3), (1968,1,6), (2254,1,2), (2420,1,3), (2732,1,6), (2776,1,5), (2890,1,2), (2964,1,3), (3250,1,6), (3300,1,6), (3384,1,9), (3668,1,3), (3936,1,9)]),
  (670, [(250,1,2), (438,1,3), (574,1,2), (1142,1,3), (1452,1,4), (1496,1,7), (1686,1,3), (1820,1,3), (1954,1,9), (2292,1,3), (2406,1,7), (2762,1,2), (2928,1,7), (2950,2,9), (3102,1,2), (3256,1,4), (3370,1,2), (3654,2,4), (3808,2,7)]),
  (718, [(350,1,2), (504,1,6), (694,1,3), (828,1,3), (1230,1,2), (1396,1,3), (1708,1,6), (1752,3,6), (1866,1,2), (1940,1,3), (2110,1,2), (2662,2,3), (3016,1,7), (3222,1,3), (3356,1,3), (3490,1,6), (3626,1,2), (3858,1,9), (3908,1,7)]),
  (798, [(414,1,2), (966,1,8), (1118,1,2), (1272,1,4), (1386,1,2), (1460,1,3), (1596,1,3), (1930,1,2), (2268,1,3), (2382,1,2), (2536,1,4), (2726,1,8), (2770,1,8), (2860,1,4), (2904,3,9), (3378,1,9), (3428,1,9), (3784,1,8), (3972,1,8)]),
  (814, [(222,1,2), (490,1,2), (700,1,3), (814,1,2), (858,1,2), (1268,1,3), (1382,1,9), (1738,1,2), (1904,1,5), (1926,1,8), (2482,2,3), (2532,2,9), (2618,1,2), (2668,3,8), (2900,1,3), (3186,1,5), (3228,1,3), (3342,1,2), (3496,1,9), (3730,1,8), (3780,1,8), (3864,1,9)]),
  (1086, [(732,1,3), (846,1,2), (1000,1,4), (1206,1,3), (1340,1,3), (1842,2,3), (1892,2,4), (2282,1,2), (2470,2,3), (2514,1,5), (2606,1,2), (2650,1,2), (2838,1,3), (2992,1,10), (3174,2,3), (3528,2,5), (3696,1,5), (3718,1,10), (3852,1,10)]),
  (1118, [(500,1,3), (636,1,3), (970,1,2), (1310,1,2), (1464,1,4), (1748,1,3), (1862,2,4), (2016,1,6), (2418,2,3), (2460,1,3), (2730,1,2), (2962,1,10), (3012,1,10), (3164,1,3), (3298,1,6), (3432,1,4), (3622,1,10), (3666,1,10), (3976,1,10)]),
  (1134, [(414,1,2), (966,3,5), (1118,1,2), (1272,1,5), (1386,1,2), (1460,1,3), (1596,1,3), (1930,1,2), (2268,1,3), (2382,1,2), (2536,1,6), (2726,1,6), (2770,1,5), (2860,1,10), (2904,1,5), (3378,2,3), (3428,2,10), (3784,1,10), (3972,1,10)]),
  (1182, [(378,1,2), (922,1,2), (972,1,7), (1258,1,2), (1446,2,3), (1490,1,7), (1582,1,2), (1626,1,2), (1814,1,3), (1968,2,7), (2254,1,2), (2420,1,3), (2732,1,4), (2776,1,10), (2890,1,2), (2964,1,3), (3250,2,3), (3300,2,4), (3384,1,4), (3668,1,3), (3936,1,7)]),
  (1198, [(374,1,3), (686,1,2), (730,1,2), (918,1,3), (1254,2,3), (1338,1,2), (1388,1,7), (1622,1,3), (1776,1,5), (1890,1,7), (1932,2,5), (2334,1,2), (2488,2,5), (2772,1,3), (2886,1,7), (3040,1,7), (3192,1,5), (3214,1,2), (3380,1,3), (3736,1,10), (3850,1,2)]),
  (1206, [(126,1,2), (670,1,2), (938,1,2), (1238,1,5), (1372,1,5), (1506,1,7), (1642,1,2), (1716,2,7), (1830,2,7), (1874,1,5), (2502,1,7), (2638,1,2), (2792,1,4), (2980,1,10), (3024,1,5), (3132,1,4), (3466,1,2), (3634,1,10), (3684,1,10)]),
  (1254, [(246,1,5), (380,1,5), (882,1,5), (924,2,5), (1210,1,2), (1260,1,6), (1492,1,5), (1628,1,5), (1762,1,6), (1896,1,7), (2206,1,2), (2474,1,2), (2758,1,10), (2842,1,2), (2892,1,7), (3178,1,2), (3252,1,6), (3366,2,10), (3410,1,5), (3722,1,2), (3888,1,10)]),
  (1310, [(698,1,2), (748,1,4), (980,1,3), (1266,2,3), (1400,1,4), (1422,1,2), (1590,1,3), (1944,1,8), (2262,1,3), (2396,1,3), (2530,2,3), (2666,1,2), (2740,1,3), (2854,1,10), (2898,1,10), (3226,1,2), (3276,2,4), (3778,1,8), (3912,1,10)]),
  (1358, [(430,1,2), (474,1,2), (798,1,2), (952,1,6), (1134,1,2), (1366,1,3), (1520,1,6), (1656,2,8), (1678,1,2), (1844,1,3), (2234,1,2), (2284,1,6), (2516,1,3), (2652,1,3), (2786,1,6), (2920,1,10), (3126,1,3), (3480,2,6), (4032,1,8)]),
  (1566, [(374,1,3), (686,1,2), (730,1,2), (918,1,3), (1254,2,3), (1338,1,2), (1388,1,4), (1622,1,3), (1776,3,10), (1890,1,9), (1932,1,9), (2334,1,2), (2488,1,4), (2772,1,3), (2886,1,10), (3040,1,10), (3192,1,4), (3214,1,2), (3380,1,3), (3736,1,10), (3850,1,2)]),
  (1582, [(442,1,2), (492,2,5), (726,1,3), (860,1,3), (994,2,3), (1146,1,2), (1334,1,3), (1690,1,2), (1740,2,5), (2142,1,2), (2296,1,5), (2410,1,2), (2484,1,3), (2620,1,3), (2954,1,2), (3188,1,3), (3522,1,9), (3658,1,2), (3732,1,3), (3846,1,9), (4000,1,9)]),
  (1614, [(462,1,2), (630,1,3), (940,1,6), (984,2,6), (1458,1,6), (1508,1,6), (1594,1,2), (1644,3,6), (1876,1,3), (2222,1,2), (2266,1,2), (2454,1,3), (2590,1,2), (2744,1,6), (2858,1,2), (3158,1,3), (3312,1,6), (3426,1,9), (3468,1,9), (3636,1,3), (3970,1,9)]),
  (1806, [(190,1,2), (742,1,8), (826,1,2), (876,8,10), (1394,1,9), (1436,1,3), (1706,1,2), (1938,1,8), (1988,1,8), (2158,1,2), (2390,1,3), (2544,2,9), (2680,1,10), (2702,1,2), (2868,1,3), (3270,2,8), (3354,1,2), (3404,1,9), (3748,1,8), (3792,1,8), (3906,1,9)]),
  (1862, [(698,1,2), (748,1,6), (980,1,8), (1266,1,6), (1400,1,9), (1422,1,2), (1590,6,8), (1944,1,8), (2262,2,9), (2396,2,6), (2530,1,6), (2666,1,2), (2740,1,6), (2854,1,10), (2898,1,10), (3226,1,2), (3276,2,8), (3778,1,8), (3912,1,9)]),
  (2110, [(498,1,5), (634,1,2), (822,1,3), (1244,1,3), (1358,1,2), (1512,1,4), (1702,2,3), (1746,1,5), (1836,1,4), (1880,1,5), (2458,1,2), (2508,2,4), (2676,1,3), (3010,3,4), (3118,1,2), (3162,1,2), (3350,1,3), (3504,1,11), (3640,1,4)]),
  (2142, [(444,1,3), (946,1,6), (996,1,6), (1148,1,3), (1482,1,2), (1650,2,3), (1692,1,3), (1806,1,2), (1960,1,4), (2278,1,6), (2362,1,2), (2412,1,4), (2646,1,3), (2800,1,6), (2914,2,3), (2956,3,6), (3242,1,2), (3474,1,11), (3524,1,11), (3610,1,2), (3660,1,11)]),
  (2206, [(238,1,2), (470,1,3), (606,1,2), (760,1,4), (874,1,2), (948,1,3), (1434,1,2), (1484,1,7), (1652,1,3), (1986,1,7), (2230,1,3), (2364,1,3), (2866,2,3), (2916,1,7), (3244,1,4), (3288,1,11), (3402,1,2), (3476,1,3), (3612,1,3), (3746,1,11), (3880,1,4)]),
  (2222, [(318,1,2), (756,1,3), (870,1,7), (1198,1,2), (1242,1,2), (1430,1,3), (1566,1,2), (1720,2,5), (1834,1,2), (2172,1,3), (2506,1,2), (2674,1,5), (2716,1,3), (2830,1,2), (2984,2,5), (3284,1,3), (3398,1,7), (3552,1,7), (3688,1,11), (3876,1,11), (3920,1,5)]),
  (2230, [(486,1,7), (622,1,2), (854,1,5), (1008,1,5), (1182,1,2), (1450,1,2), (1734,2,4), (1818,1,2), (1868,1,7), (2290,1,5), (2424,1,4), (2446,1,2), (2614,2,7), (2968,2,5), (3150,1,2), (3304,1,4), (3492,1,11), (3536,1,5), (3628,1,4), (3672,1,5), (3860,1,11)]),
  (2254, [(442,1,2), (492,1,6), (726,1,3), (860,1,3), (994,1,6), (1146,1,2), (1334,1,3), (1690,1,2), (1740,2,11), (2142,1,2), (2296,1,6), (2410,1,2), (2484,1,3), (2620,1,3), (2954,1,2), (3188,1,3), (3522,1,7), (3658,1,2), (3732,1,3), (3846,1,11), (4000,1,6)]),
  (2334, [(246,1,3), (380,1,3), (882,2,3), (924,1,3), (1210,1,2), (1260,1,4), (1492,1,3), (1628,1,3), (1762,1,8), (1896,1,4), (2206,1,2), (2474,1,2), (2758,1,8), (2842,1,2), (2892,2,4), (3178,1,2), (3252,1,3), (3366,1,11), (3410,1,11), (3722,1,2), (3888,1,11)]),
  (2350, [(732,1,3), (846,1,2), (1000,1,8), (1206,1,3), (1340,1,3), (1842,2,3), (1892,2,8), (2282,1,2), (2470,2,3), (2514,1,5), (2606,1,2), (2650,1,2), (2838,1,3), (2992,1,8), (3174,1,11), (3528,1,11), (3696,1,5), (3718,1,8), (3852,1,11)]),
  (2382, [(500,1,3), (636,1,3), (970,1,2), (1310,1,2), (1464,1,6), (1748,1,3), (1862,2,8), (2016,1,6), (2418,2,3), (2460,1,3), (2730,1,2), (2962,1,8), (3012,1,8), (3164,1,3), (3298,1,6), (3432,1,11), (3622,1,11), (3666,1,11), (3976,1,8)]),
  (2590, [(318,1,2), (756,1,3), (870,2,3), (1198,1,2), (1242,1,2), (1430,1,3), (1566,1,2), (1720,1,4), (1834,1,2), (2172,1,3), (2506,1,2), (2674,2,3), (2716,1,3), (2830,1,2), (2984,1,4), (3284,1,3), (3398,1,9), (3552,1,9), (3688,1,4), (3876,1,9), (3920,1,9)]),
  (2606, [(126,1,2), (670,1,2), (938,1,2), (1238,1,3), (1372,1,3), (1506,1,9), (1642,1,2), (1716,1,3), (1830,1,9), (1874,1,5), (2502,2,9), (2638,1,2), (2792,2,5), (2980,2,9), (3024,1,5), (3132,1,3), (3466,1,2), (3634,1,11), (3684,1,11)]),
  (2830, [(374,1,3), (686,1,2), (730,1,2), (918,1,3), (1254,2,3), (1338,1,2), (1388,1,9), (1622,1,3), (1776,1,8), (1890,1,9), (1932,1,8), (2334,1,2), (2488,2,9), (2772,1,3), (2886,3,9), (3040,1,8), (3192,1,11), (3214,1,2), (3380,1,3), (3736,1,8), (3850,1,2)]),
]

private def checkWitness (um vm a b : Nat) : Bool :=
  (1 ≤ a) && (a ≤ 11) && (1 ≤ b) && (b ≤ 11) &&
  um.testBit a && um.testBit b &&
  vm.testBit (norm23 (a + 23 - b)) &&
  vm.testBit (norm23 (a + b))

private def checkCovered (um : Nat) : List Nat → List (Nat × Nat × Nat) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | vm :: vrest, (wm, a, b) :: wrest =>
    if vm == wm then
      checkWitness um wm a b && checkCovered um vrest wrest
    else if wm < vm then
      checkCovered um (vm :: vrest) wrest
    else
      false

private def checkOrbit (um : Nat) (ws : List (Nat × Nat × Nat)) : Bool :=
  checkCovered um (masksBySS ((2 * sumSq23Mask um) % 23)) ws

private def checkAllOrbits : Bool :=
  orbitWitnesses.all fun (um, ws) => checkOrbit um ws

private theorem checkAllOrbits_eq_true : checkAllOrbits = true := by decide

-- Check scaling into orbitReps per bucket (each bucket has ≤ 22 items -> instant!)
private def bucketScalesOk (r : Nat) : Bool :=
  (masksBySS r).all fun um =>
    (List.range 11).any fun i =>
      orbitReps.contains (scaleMask (i + 1) um)

private theorem all_bucketScalesOk : (List.range 23).all bucketScalesOk = true := by decide

private def bucketClosedOk (r : Nat) : Bool :=
  (masksBySS r).all fun m =>
    (List.range 11).all fun j =>
      let ms := scaleMask (j + 1) m
      let ss := ((j + 1) * (j + 1) * r) % 23
      (masksBySS ss).contains ms

private theorem all_bucketClosedOk : (List.range 23).all bucketClosedOk = true := by decide

private def bucketSumSqOk (r : Nat) : Bool :=
  (masksBySS r).all fun m => sumSq23Mask m == r

private theorem all_bucketSumSqOk : (List.range 23).all bucketSumSqOk = true := by decide

private def allMasks6 : List Nat :=
  (List.range 23).flatMap masksBySS

private theorem mem_allMasks6_of_bucket {r m : Nat} (hr : r < 23) (hm : m ∈ masksBySS r) :
    m ∈ allMasks6 :=
  List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr, hm⟩

private def genMasks : Nat → Nat → List Nat
  | 0, _ => [0]
  | _, 0 => []
  | k + 1, n + 1 =>
    genMasks (k + 1) n ++ (genMasks k n).map (· ||| (1 <<< (n + 1)))

private def popcount1 : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, m => popcount1 n m + (if m.testBit (n + 1) then 1 else 0)

private theorem popcount1_eq_len (n m : Nat) :
    popcount1 n m = ((List.range n).filter (fun i => m.testBit (i + 1))).length := by
  induction n with
  | zero => simp [popcount1]
  | succ n ih =>
    rw [popcount1, ih, List.range_succ, List.filter_append, List.length_append]
    by_cases h : m.testBit (n + 1) = true
    · simp [h]
    · simp [Bool.eq_false_iff.mpr h]

private theorem testBit_one_of_pos {k : Nat} (hk : 0 < k) : Nat.testBit 1 k = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have h1 : 1 < 2 ^ k := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk)
  simp [Nat.div_eq_of_lt h1]

private theorem lt_two_pow_of_testBit_zero (n m : Nat) (hm : m < 2 ^ (n + 2))
    (h : m.testBit (n + 1) = false) : m < 2 ^ (n + 1) := by
  by_contra hge
  have hle : 2 ^ (n + 1) ≤ m := Nat.le_of_not_lt hge
  have hlt2 : m < 2 * 2 ^ (n + 1) := by simpa [pow_succ, mul_comm] using hm
  have hbit : m.testBit (n + 1) = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hd : m / 2 ^ (n + 1) = 1 := Nat.div_eq_of_lt_le (by simpa using hle) hlt2
    simp [hd]
  rw [h] at hbit; cases hbit

private theorem xor_shift_lt (n m : Nat) (hm : m < 2 ^ (n + 2)) (ht : m.testBit (n + 1) = true) :
    m ^^^ (1 <<< (n + 1)) < 2 ^ (n + 1) := by
  apply lt_two_pow_of_testBit_zero n
  · apply Nat.xor_lt_two_pow hm
    rw [Nat.shiftLeft_eq, one_mul]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  · simp [Nat.testBit_xor, Nat.testBit_shiftLeft, ht]

private theorem or_xor_shift_eq (n m : Nat) (ht : m.testBit (n + 1) = true) :
    (m ^^^ (1 <<< (n + 1))) ||| (1 <<< (n + 1)) = m := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_shiftLeft]
  by_cases hj : j = n + 1
  · subst hj; simp [ht]
  · have hsh : (decide (n < j) && Nat.testBit 1 (j - (n + 1))) = false := by
      by_cases hle : n < j
      · simp [hle, testBit_one_of_pos (show 0 < j - (n + 1) by omega)]
      · simp [hle]
    simp [hsh]

private theorem mem_genMasks (k n m : Nat) (hm : m < 2 ^ (n + 1)) (h0 : m.testBit 0 = false)
    (hc : popcount1 n m = k) : m ∈ genMasks k n := by
  induction n generalizing k m with
  | zero =>
    have hpc : k = 0 := by simpa [popcount1] using hc.symm
    subst hpc
    have hm2 : m < 2 := by simpa using hm
    have hm0 : m = 0 := by
      by_contra hne
      have : m = 1 := by omega
      subst this; simp at h0
    subst hm0; simp [genMasks]
  | succ n ih =>
    have hbit_eq : m.testBit (n + 1) = true ∨ m.testBit (n + 1) = false := by
      cases m.testBit (n + 1)
      · right; rfl
      · left; rfl
    cases k with
    | zero =>
      have hpc0 : popcount1 n m = 0 := by
        simp only [popcount1] at hc; (split_ifs at hc; omega)
      have htop : m.testBit (n + 1) = false := by
        by_contra h; have ht := hbit_eq.resolve_right h
        simp only [popcount1, ht, if_true] at hc; omega
      have hmem := ih 0 m (lt_two_pow_of_testBit_zero n m hm htop) h0 hpc0
      simpa [genMasks] using hmem
    | succ k =>
      rcases hbit_eq with ht | hf
      · rw [genMasks, List.mem_append]; right; rw [List.mem_map]
        let m' := m ^^^ (1 <<< (n + 1))
        refine ⟨m', ?_, or_xor_shift_eq n m ht⟩
        have hpc' : popcount1 n m' = k := by
          have hsame : ∀ r ≤ n, popcount1 r m' = popcount1 r m := by
            intro r hr
            induction r with
            | zero => rfl
            | succ r ihr =>
              simp only [popcount1, ihr (by omega)]
              have hb : m'.testBit (r + 1) = m.testBit (r + 1) := by
                simp only [m', Nat.testBit_xor, Nat.testBit_shiftLeft]
                have hsh : (decide (n ≤ r) && Nat.testBit 1 (r - n)) = false := by
                  by_cases hle : n ≤ r
                  · exact absurd hle (by omega)
                  · simp [hle]
                simp [hsh]
              rw [hb]
          have := hsame n le_rfl
          simp only [popcount1, ht, if_true] at hc; omega
        have h0' : m'.testBit 0 = false := by
          simp only [m', Nat.testBit_xor, Nat.testBit_shiftLeft, h0, Bool.false_xor]; simp
        exact ih k m' (xor_shift_lt n m hm ht) h0' hpc'
      · rw [genMasks, List.mem_append]; left
        have hpc' : popcount1 n m = k + 1 := by
          simp only [popcount1, hf, Bool.false_eq_true, if_false, add_zero] at hc; exact hc
        exact ih (k + 1) m (lt_two_pow_of_testBit_zero n m hm hf) h0 hpc'

private theorem gen6_9_ok :
    (genMasks 6 9).all (fun m => (masksBySS (sumSq23Mask m)).contains m) = true := by decide

private theorem gen5_9_a_ok :
    (genMasks 5 9).all (fun m => (masksBySS (sumSq23Mask (m ||| (1 <<< 10)))).contains (m ||| (1 <<< 10))) = true := by decide

private theorem gen5_9_b_ok :
    (genMasks 5 9).all (fun m => (masksBySS (sumSq23Mask (m ||| (1 <<< 11)))).contains (m ||| (1 <<< 11))) = true := by decide

private theorem gen4_9_ok :
    (genMasks 4 9).all (fun m => (masksBySS (sumSq23Mask ((m ||| (1 <<< 10)) ||| (1 <<< 11)))).contains ((m ||| (1 <<< 10)) ||| (1 <<< 11))) = true := by decide

private theorem popcount_mask_in_all (m : Nat) (hm : m < 4096) (h0 : m.testBit 0 = false)
    (hc : ((List.range 11).filter (fun i => m.testBit (i + 1))).length = 6) :
    m ∈ allMasks6 := by
  have hgen : m ∈ genMasks 6 11 := by
    apply mem_genMasks 6 11 m (by simpa using hm) h0
    rw [popcount1_eq_len]; exact hc
  have hmem_b : m ∈ masksBySS (sumSq23Mask m) := by
    rw [genMasks, List.mem_append, List.mem_map] at hgen
    rcases hgen with h10 | ⟨m10, hm10, rfl⟩
    · rw [genMasks, List.mem_append, List.mem_map] at h10
      rcases h10 with h9 | ⟨m9, hm9, rfl⟩
      · simpa [List.contains_iff_mem] using List.all_eq_true.mp gen6_9_ok m h9
      · simpa [List.contains_iff_mem] using List.all_eq_true.mp gen5_9_a_ok m9 hm9
    · rw [genMasks, List.mem_append, List.mem_map] at hm10
      rcases hm10 with h9 | ⟨m9, hm9, rfl⟩
      · simpa [List.contains_iff_mem] using List.all_eq_true.mp gen5_9_b_ok m10 h9
      · simpa [List.contains_iff_mem] using List.all_eq_true.mp gen4_9_ok m9 hm9
  have hss_lt : sumSq23Mask m < 23 := by
    have hfold : ∀ (l : List ℕ) (acc : Nat), acc < 23 →
        l.foldl (fun a i => if m.testBit (i + 1) then (a + (i + 1) * (i + 1)) % 23 else a) acc < 23 := by
      intro l acc hacc
      induction l generalizing acc with
      | nil => exact hacc
      | cons x xs ih =>
        simp only [List.foldl_cons]
        split_ifs
        · exact ih _ (Nat.mod_lt _ (by omega))
        · exact ih _ hacc
    exact hfold (List.range 11) 0 (by omega)
  exact mem_allMasks6_of_bucket hss_lt hmem_b

private theorem exists_uncovered_from_masks (u v : Nat)
    (hu : u ∈ allMasks6) (hv : v ∈ allMasks6)
    (hss : sumSq23Mask v = (2 * sumSq23Mask u) % 23) :
    ∃ a b : Nat, checkWitness u v a b = true := by
  obtain ⟨ru, hru_lt, hu_b⟩ := List.mem_flatMap.mp hu
  obtain ⟨rv, hrv_lt, hv_b⟩ := List.mem_flatMap.mp hv
  have hru : ru < 23 := List.mem_range.mp hru_lt
  have hrv : rv < 23 := List.mem_range.mp hrv_lt
  have hssu : sumSq23Mask u = ru :=
    beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp all_bucketSumSqOk ru hru_lt) u hu_b)
  have hssv : sumSq23Mask v = rv :=
    beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp all_bucketSumSqOk rv hrv_lt) v hv_b)
  have hsc := List.all_eq_true.mp (List.all_eq_true.mp all_bucketScalesOk ru hru_lt) u hu_b
  simp only [List.any_eq_true, List.mem_range, List.contains_iff_mem] at hsc
  obtain ⟨i, hi, hr_rep⟩ := hsc
  let s := i + 1
  have hs1 : 1 ≤ s := by omega
  have hs11 : s ≤ 11 := by omega
  let r := scaleMask s u
  have hr_ws : ∃ ws, (r, ws) ∈ orbitWitnesses := by
    have : orbitReps = orbitWitnesses.map Prod.fst := by decide
    rw [this, List.mem_map] at hr_rep
    obtain ⟨⟨r', ws⟩, hrw, hreq⟩ := hr_rep
    dsimp only at hreq
    exact ⟨ws, by rw [show r = r' from hreq.symm]; exact hrw⟩
  obtain ⟨ws, hws_mem⟩ := hr_ws
  have hcov : checkCovered r (masksBySS ((2 * sumSq23Mask r) % 23)) ws = true :=
    List.all_eq_true.mp checkAllOrbits_eq_true (r, ws) hws_mem
  have hr_b : r ∈ masksBySS ((s * s * ru) % 23) := by
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp all_bucketClosedOk ru hru_lt) u hu_b
    have h2 := List.all_eq_true.mp h1 i (List.mem_range.mpr hi)
    simpa [List.contains_iff_mem, r, s] using h2
  let vs := scaleMask s v
  have hvs_b : vs ∈ masksBySS ((s * s * rv) % 23) := by
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp all_bucketClosedOk rv hrv_lt) v hv_b
    have h2 := List.all_eq_true.mp h1 i (List.mem_range.mpr hi)
    simpa [List.contains_iff_mem, vs, s] using h2
  have hssr : sumSq23Mask r = (s * s * ru) % 23 :=
    beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp all_bucketSumSqOk _ (List.mem_range.mpr (Nat.mod_lt _ (by omega)))) r hr_b)
  have htarget_eq : (s * s * rv) % 23 = (2 * sumSq23Mask r) % 23 := by
    rw [hssr, ← hssv, hss, hssu]
    calc (s * s * ((2 * ru) % 23)) % 23
        = ((s * s) % 23 * ((2 * ru) % 23 % 23)) % 23 := Nat.mul_mod _ _ _
      _ = ((s * s) % 23 * ((2 * ru) % 23)) % 23 := by rw [Nat.mod_mod]
      _ = (s * s * (2 * ru)) % 23 := (Nat.mul_mod _ _ _).symm
      _ = (2 * (s * s * ru)) % 23 := by congr 1; ring
      _ = (2 % 23 * ((s * s * ru) % 23)) % 23 := Nat.mul_mod _ _ _
      _ = (2 * ((s * s * ru) % 23)) % 23 := by norm_num
  rw [htarget_eq] at hvs_b
  have hfind : ∀ ws req, checkCovered r req ws = true → vs ∈ req →
      ∃ a b, checkWitness r vs a b = true := by
    intro ws
    induction ws with
    | nil =>
      intro req hc hmem
      cases req with
      | nil => simp at hmem
      | cons _ _ => simp [checkCovered] at hc
    | cons w wrest ih =>
      rcases w with ⟨wm, a, b⟩
      intro req hc hmem
      cases req with
      | nil => simp at hmem
      | cons vm vrest =>
        simp only [checkCovered] at hc
        split_ifs at hc with h1 h2
        · simp only [Bool.and_eq_true] at hc
          rcases List.mem_cons.mp hmem with hvm | hrest
          · have : vm = wm := beq_iff_eq.mp h1
            subst hvm; subst this; exact ⟨a, b, hc.1⟩
          · exact ih vrest hc.2 hrest
        · exact ih (vm :: vrest) hc hmem
  obtain ⟨a', b', hw'⟩ := hfind ws _ hcov hvs_b
  have inv_exists : ∀ t : Fin 12, 1 ≤ t.val → ∃ t' : Fin 12, 1 ≤ t'.val ∧
      ((t.val * t'.val) % 23 = 1 ∨ (t.val * t'.val) % 23 = 22) := by decide
  obtain ⟨s', hs'1, hs'inv⟩ := inv_exists ⟨s, by omega⟩ hs1
  have pull_bit (t : Nat) (ht1 : 1 ≤ t) (ht11 : t ≤ 11) (m : Nat) (x : Nat)
      (hb : (scaleMask t m).testBit x = true)
      (t' : Nat) (ht'1 : 1 ≤ t') (ht'11 : t' ≤ 11)
      (hinv : (t * t') % 23 = 1 ∨ (t * t') % 23 = 22) :
      m.testBit (norm23 (t' * x)) = true := by
    have hfold : ∀ (l : List ℕ) (acc : Nat),
        (l.foldl (fun a i =>
          if m.testBit (i + 1) then a ||| (1 <<< norm23 (t * (i + 1))) else a) acc).testBit x =
        (acc.testBit x || l.any (fun i => m.testBit (i + 1) && (x == norm23 (t * (i + 1))))) := by
      intro l acc
      induction l generalizing acc with
      | nil => simp
      | cons y ys ih =>
        simp only [List.foldl_cons, List.any_cons, ih]
        by_cases hmy : m.testBit (y + 1) = true
        · simp only [hmy, if_true, Nat.testBit_or, Nat.testBit_shiftLeft]
          by_cases heq : x = norm23 (t * (y + 1))
          · subst heq; simp
          · have hne : (x == norm23 (t * (y + 1))) = false := beq_false_of_ne heq
            have hsh : (decide (norm23 (t * (y + 1)) ≤ x) &&
                Nat.testBit 1 (x - norm23 (t * (y + 1)))) = false := by
              by_cases hle : norm23 (t * (y + 1)) ≤ x
              · simp [hle, testBit_one_of_pos (Nat.sub_pos_of_lt (Nat.lt_of_le_of_ne hle (Ne.symm heq)))]
              · simp [hle]
            simp [hne, hsh]
        · simp [Bool.eq_false_iff.mpr hmy]
    have hx_any := hfold (List.range 11) 0
    simp only [Nat.zero_testBit, Bool.false_or] at hx_any
    have hx_mem : (List.range 11).any (fun i => m.testBit (i + 1) && (x == norm23 (t * (i + 1)))) = true := by
      rw [← hx_any]; exact hb
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at hx_mem
    obtain ⟨j, hj, hmj, hxj⟩ := hx_mem
    have hnorm_eq : ∀ (a b c : Fin 12), 1 ≤ a.val → 1 ≤ b.val → 1 ≤ c.val →
        ((a.val * b.val) % 23 = 1 ∨ (a.val * b.val) % 23 = 22) →
        norm23 (b.val * norm23 (a.val * c.val)) = c.val := by decide
    have hres := hnorm_eq ⟨t, Nat.lt_succ_of_le ht11⟩ ⟨t', Nat.lt_succ_of_le ht'11⟩
      ⟨j + 1, Nat.succ_lt_succ hj⟩ ht1 ht'1 (Nat.succ_pos j) hinv
    rw [hxj, hres]; exact hmj
  let a := norm23 (s'.val * a')
  let b := norm23 (s'.val * b')
  refine ⟨a, b, ?_⟩
  simp only [checkWitness, Bool.and_eq_true, decide_eq_true_eq] at hw' ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨ha'1, ha'2⟩, hb'1⟩, hb'2⟩, ha'u⟩, hb'u⟩, hdv⟩, hsv⟩ := hw'
  have ha_u : u.testBit a = true := pull_bit s hs1 hs11 u a' ha'u s'.val hs'1 (by omega) hs'inv
  have hb_u : u.testBit b = true := pull_bit s hs1 hs11 u b' hb'u s'.val hs'1 (by omega) hs'inv
  have ha_range : 1 ≤ a ∧ a ≤ 11 := by
    have : ∀ (x y : Fin 12), 1 ≤ x.val → 1 ≤ y.val →
        1 ≤ norm23 (x.val * y.val) ∧ norm23 (x.val * y.val) ≤ 11 := by decide
    exact this s' ⟨a', by omega⟩ hs'1 ha'1
  have hb_range : 1 ≤ b ∧ b ≤ 11 := by
    have : ∀ (x y : Fin 12), 1 ≤ x.val → 1 ≤ y.val →
        1 ≤ norm23 (x.val * y.val) ∧ norm23 (x.val * y.val) ≤ 11 := by decide
    exact this s' ⟨b', by omega⟩ hs'1 hb'1
  have hnorm_diff : norm23 (a + 23 - b) = norm23 (s'.val * norm23 (a' + 23 - b')) ∨
                    norm23 (a + 23 - b) = norm23 (s'.val * norm23 (a' + b')) := by
    have : ∀ (t x y : Fin 12), 1 ≤ t.val → 1 ≤ x.val → 1 ≤ y.val →
        norm23 (norm23 (t.val * x.val) + 23 - norm23 (t.val * y.val)) =
          norm23 (t.val * norm23 (x.val + 23 - y.val)) ∨
        norm23 (norm23 (t.val * x.val) + 23 - norm23 (t.val * y.val)) =
          norm23 (t.val * norm23 (x.val + y.val)) := by decide
    exact this s' ⟨a', by omega⟩ ⟨b', by omega⟩ hs'1 ha'1 hb'1
  have hnorm_sum : norm23 (a + b) = norm23 (s'.val * norm23 (a' + 23 - b')) ∨
                   norm23 (a + b) = norm23 (s'.val * norm23 (a' + b')) := by
    have : ∀ (t x y : Fin 12), 1 ≤ t.val → 1 ≤ x.val → 1 ≤ y.val →
        norm23 (norm23 (t.val * x.val) + norm23 (t.val * y.val)) =
          norm23 (t.val * norm23 (x.val + 23 - y.val)) ∨
        norm23 (norm23 (t.val * x.val) + norm23 (t.val * y.val)) =
          norm23 (t.val * norm23 (x.val + y.val)) := by decide
    exact this s' ⟨a', by omega⟩ ⟨b', by omega⟩ hs'1 ha'1 hb'1
  have hdv_pull := pull_bit s hs1 hs11 v _ hdv s'.val hs'1 (by omega) hs'inv
  have hsv_pull := pull_bit s hs1 hs11 v _ hsv s'.val hs'1 (by omega) hs'inv
  refine ⟨⟨⟨⟨⟨⟨⟨ha_range.1, ha_range.2⟩, hb_range.1⟩, hb_range.2⟩, ha_u⟩, hb_u⟩, ?_⟩, ?_⟩
  · rcases hnorm_diff with h | h <;> rw [h] <;> assumption
  · rcases hnorm_sum with h | h <;> rw [h] <;> assumption

/-! ### Part 5 & Main theorem: No 11-queen dominating set exists -/

private def toMissMask (S : Finset (ZMod 23)) : Nat :=
  (List.range 11).foldl (fun acc i =>
    if decide (((i + 1 : ℕ) : ZMod 23) ∉ S) = true then acc ||| (1 <<< (i + 1)) else acc) 0

private theorem foldl_or_testBit (p : ℕ → Bool) (l : List ℕ) (acc k : Nat) :
    (l.foldl (fun a i => if p i then a ||| (1 <<< (i + 1)) else a) acc).testBit k =
      (acc.testBit k || l.any (fun i => p i && (k == i + 1))) := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.any_cons, ih]
    by_cases hp : p x = true
    · simp only [hp, if_true, Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases hk : k = x + 1
      · subst hk; simp
      · have hne : (k == x + 1) = false := beq_false_of_ne hk
        have hzero : (decide (x < k) && Nat.testBit 1 (k - (x + 1))) = false := by
          by_cases hlt : x < k
          · simp [hlt, testBit_one_of_pos (show 0 < k - (x + 1) by omega)]
          · simp [hlt]
        simp [hne, hzero]
    · have hpf : p x = false := Bool.eq_false_iff.mpr hp
      simp [hpf]

private theorem foldl_or_lt (p : ℕ → Bool) (l : List ℕ) (acc : Nat)
    (hacc : acc < 2 ^ 12) (hl : ∀ i ∈ l, i < 11) :
    l.foldl (fun a i => if p i then a ||| (1 <<< (i + 1)) else a) acc < 2 ^ 12 := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons x xs ih =>
    simp only [List.foldl_cons]
    refine ih _ ?_ (fun i hi => hl i (List.mem_cons_of_mem _ hi))
    have hx : x < 11 := hl x (List.mem_cons_self ..)
    split_ifs
    · have hsh : 1 <<< (x + 1) < 2 ^ 12 := by
        rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
      exact Nat.or_lt_two_pow hacc hsh
    · exact hacc

private theorem toMissMask_testBit (S : Finset (ZMod 23)) (k : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ 11) :
    (toMissMask S).testBit k = decide ((k : ZMod 23) ∉ S) := by
  unfold toMissMask
  have h := foldl_or_testBit (fun i => decide (((i + 1 : ℕ) : ZMod 23) ∉ S)) (List.range 11) 0 k
  simp only [Nat.zero_testBit, Bool.false_or] at h
  have hiff : (List.range 11).any (fun i => decide (((i + 1 : ℕ) : ZMod 23) ∉ S) && (k == i + 1)) =
      decide ((k : ZMod 23) ∉ S) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    constructor
    · rintro ⟨i, _, hi, rfl⟩; exact hi
    · intro hk; exact ⟨k - 1, by omega, by rwa [show k - 1 + 1 = k by omega], by omega⟩
  rw [h, hiff]

private theorem toMissMask_testBit_zero (S : Finset (ZMod 23)) :
    (toMissMask S).testBit 0 = false := by
  unfold toMissMask
  have h := foldl_or_testBit (fun i => decide (((i + 1 : ℕ) : ZMod 23) ∉ S)) (List.range 11) 0 0
  simp only [Nat.zero_testBit, Bool.false_or] at h
  rw [h]
  simp

private theorem toMissMask_lt (S : Finset (ZMod 23)) : toMissMask S < 4096 := by
  unfold toMissMask
  exact foldl_or_lt (fun i => decide (((i + 1 : ℕ) : ZMod 23) ∉ S)) (List.range 11) 0 (by norm_num)
    (fun i hi => List.mem_range.mp hi)

private theorem no_dominating_le_11 (D : Finset (ZMod 23 × ZMod 23))
    (hcard : D.card ≤ 11) (hD : IsDominating 23 D) : False := by
  obtain ⟨hR11, _, _, _⟩ := proj_cards_eq_11 hD hcard
  have hD11 : D.card = 11 := le_antisymm hcard (by rw [← hR11]; exact Finset.card_image_le)
  let x0 : ZMod 23 := (11 : ZMod 23)⁻¹ * ∑ p ∈ D, p.1
  let y0 : ZMod 23 := (11 : ZMod 23)⁻¹ * ∑ p ∈ D, p.2
  let shift (p : ZMod 23 × ZMod 23) : ZMod 23 × ZMod 23 := (p.1 - x0, p.2 - y0)
  have hshift_inj : Function.Injective shift := fun p q h => by
    simp only [shift, Prod.mk.injEq] at h
    exact Prod.ext (sub_left_inj.mp h.1) (sub_left_inj.mp h.2)
  let D' := D.image shift
  have hD'card : D'.card = 11 := by rw [Finset.card_image_of_injective _ hshift_inj, hD11]
  have hD'dom : IsDominating 23 D' := by
    intro ⟨x, y⟩
    obtain ⟨q, hq, hatt⟩ := hD (x + x0, y + y0)
    refine ⟨shift q, Finset.mem_image_of_mem shift hq, ?_⟩
    dsimp only [Attacks, shift] at hatt ⊢
    rcases hatt with h1 | h2 | h3 | h4
    · left; linear_combination h1
    · right; left; linear_combination h2
    · right; right; left; linear_combination h3
    · right; right; right; linear_combination h4
  obtain ⟨hR'11, hC'11, hA'11, hB'11⟩ := proj_cards_eq_11 hD'dom (le_of_eq hD'card)
  let R := D'.image Prod.fst
  let C := D'.image Prod.snd
  let A := D'.image (fun p => p.1 - p.2)
  let B := D'.image (fun p => p.1 + p.2)
  have h11ne : (11 : ZMod 23) ≠ 0 := by decide
  have hinjR : Set.InjOn Prod.fst (D' : Set (ZMod 23 × ZMod 23)) := Finset.injOn_of_card_image_eq (by rw [hR'11, hD'card])
  have hinjC : Set.InjOn Prod.snd (D' : Set (ZMod 23 × ZMod 23)) := Finset.injOn_of_card_image_eq (by rw [hC'11, hD'card])
  have hinjA : Set.InjOn (fun p : ZMod 23 × ZMod 23 => p.1 - p.2) (D' : Set (ZMod 23 × ZMod 23)) :=
    Finset.injOn_of_card_image_eq (by rw [hA'11, hD'card])
  have hinjB : Set.InjOn (fun p : ZMod 23 × ZMod 23 => p.1 + p.2) (D' : Set (ZMod 23 × ZMod 23)) :=
    Finset.injOn_of_card_image_eq (by rw [hB'11, hD'card])
  have hsum_R : ∑ r ∈ R, r = 0 := by
    rw [show R = D'.image Prod.fst from rfl, Finset.sum_image hinjR,
        show D' = D.image shift from rfl, Finset.sum_image (fun p _ q _ h => hshift_inj h)]
    simp only [shift, Finset.sum_sub_distrib, Finset.sum_const, hD11, nsmul_eq_mul, x0]
    linear_combination -(∑ p ∈ D, p.1) * mul_inv_cancel₀ h11ne
  have hsum_C : ∑ c ∈ C, c = 0 := by
    rw [show C = D'.image Prod.snd from rfl, Finset.sum_image hinjC,
        show D' = D.image shift from rfl, Finset.sum_image (fun p _ q _ h => hshift_inj h)]
    simp only [shift, Finset.sum_sub_distrib, Finset.sum_const, hD11, nsmul_eq_mul, y0]
    linear_combination -(∑ p ∈ D, p.2) * mul_inv_cancel₀ h11ne
  have hRsum : ∑ p ∈ D', p.1 = 0 := by
    have := Finset.sum_image (f := id) hinjR
    simpa [id] using this.symm.trans hsum_R
  have hCsum : ∑ p ∈ D', p.2 = 0 := by
    have := Finset.sum_image (f := id) hinjC
    simpa [id] using this.symm.trans hsum_C
  have hsum_A : ∑ a ∈ A, a = 0 := by
    rw [show A = D'.image _ from rfl, Finset.sum_image hinjA, Finset.sum_sub_distrib, hRsum, hCsum, sub_self]
  have hsum_B : ∑ b ∈ B, b = 0 := by
    rw [show B = D'.image _ from rfl, Finset.sum_image hinjB, Finset.sum_add_distrib, hRsum, hCsum, add_zero]
  let cR (i : ℕ) := (linePoly R).coeff (11 - i)
  let cC (i : ℕ) := (linePoly C).coeff (11 - i)
  let cA (i : ℕ) := (linePoly A).coeff (11 - i)
  let cB (i : ℕ) := (linePoly B).coeff (11 - i)
  have hsym := poly_symmetry_step cR cC cA cB
    (linePoly_coeff_11 R hR'11) (linePoly_coeff_11 C hC'11)
    (linePoly_coeff_11 A hA'11) (linePoly_coeff_11 B hB'11)
    (by simp [cR, linePoly_coeff_10 R hR'11, hsum_R])
    (by simp [cC, linePoly_coeff_10 C hC'11, hsum_C])
    (by simp [cA, linePoly_coeff_10 A hA'11, hsum_A])
    (by simp [cB, linePoly_coeff_10 B hB'11, hsum_B])
    (fun x y => by
      rw [← linePoly_eval_eq_sum12 R hR'11 x, ← linePoly_eval_eq_sum12 C hC'11 y,
          ← linePoly_eval_eq_sum12 A hA'11 (x - y), ← linePoly_eval_eq_sum12 B hB'11 (x + y)]
      exact prod_zero_of_dominating hD'dom subset_rfl subset_rfl subset_rfl subset_rfl x y)
  have hpoly_eq (S T : Finset (ZMod 23)) (hS : S.card = 11) (hT : T.card = 11)
      (hcf : ∀ i : ℕ, i ≤ 11 → (linePoly S).coeff (11 - i) = (linePoly T).coeff (11 - i)) :
      S = T := by
    have hP : linePoly S = linePoly T := by
      ext k
      by_cases hk : k ≤ 11
      · simpa [Nat.sub_sub_self hk] using hcf (11 - k) (by omega)
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [linePoly_natDegree, hS]; omega),
            Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [linePoly_natDegree, hT]; omega)]
    ext t
    exact ⟨fun ht => mem_of_linePoly_eval_zero (hP ▸ linePoly_eval_zero_of_mem ht),
           fun ht => mem_of_linePoly_eval_zero (hP.symm ▸ linePoly_eval_zero_of_mem ht)⟩
  have hpoly_sym (S : Finset (ZMod 23)) (hS : S.card = 11)
      (hodd : ∀ i : ℕ, 1 ≤ i → i ≤ 11 → i % 2 = 1 → (linePoly S).coeff (11 - i) = 0) :
      ∀ t : ZMod 23, t ∈ S ↔ -t ∈ S := by
    have heval_odd (t : ZMod 23) : (linePoly S).eval (-t) = -(linePoly S).eval t := by
      rw [linePoly_eval_eq_sum12 S hS (-t), linePoly_eval_eq_sum12 S hS t, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi11 : i ≤ 11 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      by_cases hev : i % 2 = 0
      · rw [neg_eq_neg_one_mul, mul_pow, Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))]; ring
      · rw [hodd i (by omega) hi11 (by omega)]; ring
    intro t
    exact ⟨fun ht => mem_of_linePoly_eval_zero (by rw [heval_odd, linePoly_eval_zero_of_mem ht, neg_zero]),
           fun ht => mem_of_linePoly_eval_zero (by
             have := linePoly_eval_zero_of_mem ht; rw [heval_odd, neg_eq_zero] at this; exact this)⟩
  have hRC : R = C := hpoly_eq R C hR'11 hC'11 fun i hi => by
    by_cases h0 : i = 0
    · subst h0; simp [linePoly_coeff_11 R hR'11, linePoly_coeff_11 C hC'11]
    · have h := hsym i (by omega) hi
      split_ifs at h
      · exact h.1
      · change cR i = cC i; rw [h.1, h.2.1]
  have hAB : A = B := hpoly_eq A B hA'11 hB'11 fun i hi => by
    by_cases h0 : i = 0
    · subst h0; simp [linePoly_coeff_11 A hA'11, linePoly_coeff_11 B hB'11]
    · have h := hsym i (by omega) hi
      split_ifs at h
      · exact h.2
      · change cA i = cB i; rw [h.2.2.1, h.2.2.2]
  have hRsym : ∀ t : ZMod 23, t ∈ R ↔ -t ∈ R := hpoly_sym R hR'11 fun i hi1 hi11 ho => by
    have h := hsym i hi1 hi11; rw [if_neg (by omega)] at h; exact h.1
  have hAsym : ∀ t : ZMod 23, t ∈ A ↔ -t ∈ A := hpoly_sym A hA'11 fun i hi1 hi11 ho => by
    have h := hsym i hi1 hi11; rw [if_neg (by omega)] at h; exact h.2.2.1
  have h0R : (0 : ZMod 23) ∈ R := mem_of_linePoly_eval_zero (by
    rw [← Polynomial.coeff_zero_eq_eval_zero, show (linePoly R).coeff 0 = cR 11 from rfl]
    have h := hsym 11 (by omega) le_rfl; rw [if_neg (by decide)] at h; exact h.1)
  have h0A : (0 : ZMod 23) ∈ A := mem_of_linePoly_eval_zero (by
    rw [← Polynomial.coeff_zero_eq_eval_zero, show (linePoly A).coeff 0 = cA 11 from rfl]
    have h := hsym 11 (by omega) le_rfl; rw [if_neg (by decide)] at h; exact h.2.2.1)
  have hpara : ∑ a ∈ A, a ^ 2 = 2 * ∑ r ∈ R, r ^ 2 := by
    have h1 : (∑ a ∈ A, a ^ 2) + (∑ b ∈ B, b ^ 2) = 2 * ((∑ r ∈ R, r ^ 2) + (∑ c ∈ C, c ^ 2)) := by
      rw [show A = D'.image _ from rfl, show B = D'.image _ from rfl,
          show R = D'.image _ from rfl, show C = D'.image _ from rfl,
          Finset.sum_image hinjA, Finset.sum_image hinjB,
          Finset.sum_image hinjR, Finset.sum_image hinjC,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [← hAB, ← hRC] at h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show (2 : ZMod 23) * (∑ a ∈ A, a ^ 2 - 2 * ∑ r ∈ R, r ^ 2) = 0 by
      linear_combination h1)).resolve_left (by decide))
  have compl_split (S : Finset (ZMod 23)) (hSsym : ∀ t, t ∈ S ↔ -t ∈ S) (h0S : (0 : ZMod 23) ∈ S) :
      let pos := (Finset.univ : Finset (Fin 11)).filter (fun i => ((i.val + 1 : ℕ) : ZMod 23) ∉ S)
      let posImg := pos.image (fun i : Fin 11 => ((i.val + 1 : ℕ) : ZMod 23))
      let negPos := pos.image (fun i : Fin 11 => -((i.val + 1 : ℕ) : ZMod 23))
      Disjoint posImg negPos ∧ Sᶜ = posImg ∪ negPos ∧
      posImg.card = pos.card ∧ negPos.card = pos.card := by
    intro pos posImg negPos
    have hdisj : Disjoint posImg negPos := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hx2
      exact (by decide : ∀ (a b : Fin 11),
        ((a.val + 1 : ℕ) : ZMod 23) ≠ -((b.val + 1 : ℕ) : ZMod 23)) i j hj.symm
    have hunion : Sᶜ = posImg ∪ negPos := by
      ext x
      simp only [Finset.mem_compl, Finset.mem_union, posImg, negPos, Finset.mem_image, pos,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hx
        have hx0 : x ≠ 0 := fun h => hx (h ▸ h0S)
        have hxv : x.val ≠ 0 := fun h => hx0 (by rw [← ZMod.natCast_zmod_val x, h]; simp)
        by_cases hlt : x.val ≤ 11
        · left; refine ⟨⟨x.val - 1, by omega⟩, ?_, ?_⟩
          · rw [show x.val - 1 + 1 = x.val by omega, ZMod.natCast_zmod_val]; exact hx
          · rw [show x.val - 1 + 1 = x.val by omega, ZMod.natCast_zmod_val]
        · right; refine ⟨⟨23 - x.val - 1, by omega⟩, ?_, ?_⟩
          · have : ((23 - x.val - 1 + 1 : ℕ) : ZMod 23) = -x := by
              have hsub : 23 - x.val - 1 + 1 = 23 - x.val := by
                have := x.val_lt; omega
              rw [hsub, Nat.cast_sub (le_of_lt x.val_lt), ZMod.natCast_zmod_val,
                  (by decide : ((23 : ℕ) : ZMod 23) = 0), zero_sub]
            rw [this]; exact fun h => hx ((hSsym x).mpr h)
          · have hsub : 23 - x.val - 1 + 1 = 23 - x.val := by
              have := x.val_lt; omega
            rw [hsub, Nat.cast_sub (le_of_lt x.val_lt), ZMod.natCast_zmod_val,
                (by decide : ((23 : ℕ) : ZMod 23) = 0), zero_sub, neg_neg]
      · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
        · exact hi
        · exact fun h => hi ((hSsym _).mpr (by simpa using h))
    have hc1 : posImg.card = pos.card := Finset.card_image_of_injective _ (by decide)
    have hc2 : negPos.card = pos.card := Finset.card_image_of_injective _ (by decide)
    exact ⟨hdisj, hunion, hc1, hc2⟩
  have mask_in_all (S : Finset (ZMod 23)) (hS11 : S.card = 11)
      (hSsym : ∀ t, t ∈ S ↔ -t ∈ S) (h0S : (0 : ZMod 23) ∈ S) :
      toMissMask S ∈ allMasks6 := by
    refine popcount_mask_in_all _ (toMissMask_lt S) (toMissMask_testBit_zero S) ?_
    obtain ⟨hdisj, hunion, hc1, hc2⟩ := compl_split S hSsym h0S
    have hSc : Sᶜ.card = 12 := by rw [Finset.card_compl, ZMod.card, hS11]
    have hcard : ((Finset.univ : Finset (Fin 11)).filter
        (fun i => ((i.val + 1 : ℕ) : ZMod 23) ∉ S)).card = 6 := by
      rw [hunion, Finset.card_union_of_disjoint hdisj, hc1, hc2] at hSc; omega
    have hlen : ((List.range 11).filter (fun i => (toMissMask S).testBit (i + 1))).length =
        ((Finset.univ : Finset (Fin 11)).filter
          (fun i => ((i.val + 1 : ℕ) : ZMod 23) ∉ S)).card := by
      have heq_f : (List.range 11).filter (fun i => (toMissMask S).testBit (i + 1)) =
          (List.range 11).filter (fun i => decide (((i + 1 : ℕ) : ZMod 23) ∉ S)) := by
        refine List.filter_congr fun i hi => ?_
        have hlt := List.mem_range.mp hi
        exact toMissMask_testBit S (i + 1) (by omega) (by omega)
      rw [heq_f]
      rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
      refine Finset.card_bij (fun i hi => ⟨i, by
          simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hi; exact hi.1⟩)
        (fun i hi => by
          simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq] at hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hi.2)
        (fun _ _ _ _ h => congrArg Fin.val h)
        (fun j hj => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          refine ⟨j.val, ?_, Fin.ext rfl⟩
          simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
          exact ⟨j.isLt, hj⟩)
    omega
  let u := toMissMask R
  let v := toMissMask A
  have hu_mem : u ∈ allMasks6 := mask_in_all R hR'11 hRsym h0R
  have hv_mem : v ∈ allMasks6 := mask_in_all A hA'11 hAsym h0A
  have hss_eq : sumSq23Mask v = (2 * sumSq23Mask u) % 23 := by
    have hsum_all_sq : ∑ x : ZMod 23, x ^ 2 = 0 := by decide
    have hcompl_para : ∑ a ∈ Aᶜ, a ^ 2 = 2 * ∑ r ∈ Rᶜ, r ^ 2 := by
      have h1 : ∑ a ∈ A, a ^ 2 + ∑ a ∈ Aᶜ, a ^ 2 = 0 := by
        rw [Finset.sum_add_sum_compl, hsum_all_sq]
      have h2 : ∑ r ∈ R, r ^ 2 + ∑ r ∈ Rᶜ, r ^ 2 = 0 := by
        rw [Finset.sum_add_sum_compl, hsum_all_sq]
      linear_combination h1 - 2 * h2 - hpara
    have hmask_sq (S : Finset (ZMod 23)) (hSsym : ∀ t, t ∈ S ↔ -t ∈ S) (h0S : (0 : ZMod 23) ∈ S) :
        (2 : ZMod 23) * (sumSq23Mask (toMissMask S) : ZMod 23) = ∑ t ∈ Sᶜ, t ^ 2 := by
      obtain ⟨hdisj, hunion, _, _⟩ := compl_split S hSsym h0S
      have hfold : ∀ (l : List ℕ) (acc : Nat),
          ((l.foldl (fun a i =>
            if (toMissMask S).testBit (i + 1) then (a + (i + 1) * (i + 1)) % 23 else a) acc : Nat) : ZMod 23) =
          (acc : ZMod 23) + (l.map (fun i =>
            if (toMissMask S).testBit (i + 1) then ((i + 1 : ℕ) : ZMod 23) ^ 2 else 0)).sum := by
        intro l acc
        induction l generalizing acc with
        | nil => simp
        | cons x xs ih =>
          simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
          split_ifs
          · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]; ring
          · ring
      have hms : (sumSq23Mask (toMissMask S) : ZMod 23) =
          ∑ i : Fin 11, if ((i.val + 1 : ℕ) : ZMod 23) ∉ S then ((i.val + 1 : ℕ) : ZMod 23) ^ 2 else 0 := by
        unfold sumSq23Mask
        rw [hfold (List.range 11) 0, Nat.cast_zero, zero_add]
        have hmap : (List.range 11).map (fun i =>
            if (toMissMask S).testBit (i + 1) then ((i + 1 : ℕ) : ZMod 23) ^ 2 else 0) =
            (List.range 11).map (fun i =>
              if ((i + 1 : ℕ) : ZMod 23) ∉ S then ((i + 1 : ℕ) : ZMod 23) ^ 2 else 0) := by
          refine List.map_congr_left fun i hi => ?_
          have hlt := List.mem_range.mp hi
          simp [toMissMask_testBit S (i + 1) (by omega) (by omega)]
        rw [hmap, ← List.sum_toFinset _ (List.nodup_range)]
        refine Finset.sum_bij (fun i hi => ⟨i, by
            simp only [List.mem_toFinset, List.mem_range] at hi; exact hi⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Fin.val h)
          (fun j _ => ⟨j.val, by simp [List.mem_toFinset, List.mem_range, j.isLt], Fin.ext rfl⟩)
          (fun _ _ => rfl)
      rw [hms, ← Finset.sum_filter, hunion, Finset.sum_union hdisj]
      have hpos : ∑ x ∈ (Finset.univ.filter (fun i : Fin 11 => ((i.val + 1 : ℕ) : ZMod 23) ∉ S)).image
          (fun i : Fin 11 => ((i.val + 1 : ℕ) : ZMod 23)), x ^ 2 =
          ∑ i ∈ Finset.univ.filter (fun i : Fin 11 => ((i.val + 1 : ℕ) : ZMod 23) ∉ S),
            ((i.val + 1 : ℕ) : ZMod 23) ^ 2 :=
        Finset.sum_image (fun a _ b _ h => (by decide : ∀ x y : Fin 11,
          ((x.val + 1 : ℕ) : ZMod 23) = ((y.val + 1 : ℕ) : ZMod 23) → x = y) a b h)
      have hneg : ∑ x ∈ (Finset.univ.filter (fun i : Fin 11 => ((i.val + 1 : ℕ) : ZMod 23) ∉ S)).image
          (fun i : Fin 11 => -((i.val + 1 : ℕ) : ZMod 23)), x ^ 2 =
          ∑ i ∈ Finset.univ.filter (fun i : Fin 11 => ((i.val + 1 : ℕ) : ZMod 23) ∉ S),
            ((i.val + 1 : ℕ) : ZMod 23) ^ 2 := by
        rw [Finset.sum_image (fun a _ b _ h => (by decide : ∀ x y : Fin 11,
          -((x.val + 1 : ℕ) : ZMod 23) = -((y.val + 1 : ℕ) : ZMod 23) → x = y) a b h)]
        exact Finset.sum_congr rfl fun _ _ => neg_sq _
      rw [hpos, hneg]; ring
    have h2mod : (2 : ZMod 23) * (sumSq23Mask v : ZMod 23) =
        (2 : ZMod 23) * (2 * (sumSq23Mask u : ZMod 23)) := by
      rw [hmask_sq A hAsym h0A, hcompl_para, ← hmask_sq R hRsym h0R]
    have hmod : (sumSq23Mask v : ZMod 23) = 2 * (sumSq23Mask u : ZMod 23) :=
      (mul_left_cancel₀ (by decide : (2 : ZMod 23) ≠ 0) h2mod)
    have hv_lt : sumSq23Mask v < 23 := by
      obtain ⟨rv, hrv_lt, hv_b⟩ := List.mem_flatMap.mp hv_mem
      have hssv := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp all_bucketSumSqOk rv hrv_lt) v hv_b)
      rw [hssv]; exact List.mem_range.mp hrv_lt
    have hval := congrArg ZMod.val hmod
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hv_lt] at hval
    have h2u : ((2 * sumSq23Mask u : ℕ) : ZMod 23) = 2 * (sumSq23Mask u : ZMod 23) := by
      push_cast; rfl
    rw [← h2u, ZMod.val_natCast] at hval
    exact hval
  obtain ⟨a, b, hw⟩ := exists_uncovered_from_masks u v hu_mem hv_mem hss_eq
  simp only [checkWitness, Bool.and_eq_true, decide_eq_true_eq] at hw
  obtain ⟨⟨⟨⟨⟨⟨⟨ha1, ha2⟩, hb1⟩, hb2⟩, hau⟩, hbu⟩, hdv⟩, hsv⟩ := hw
  have bit_not_mem (S : Finset (ZMod 23)) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 11)
      (hb : (toMissMask S).testBit k = true) : (k : ZMod 23) ∉ S := by
    rw [toMissMask_testBit S k hk1 hk2] at hb
    exact of_decide_eq_true hb
  have bit_norm_not_mem (S : Finset (ZMod 23)) (hSsym : ∀ t, t ∈ S ↔ -t ∈ S)
      (h0 : (toMissMask S).testBit 0 = false)
      (n : ℕ) (hn : n < 23) (hb : (toMissMask S).testBit (norm23 n) = true) :
      (n : ZMod 23) ∉ S := by
    by_cases hgt : n > 11
    · have hnorm : norm23 n = 23 - n := by simp [norm23, Nat.mod_eq_of_lt hn, hgt]
      rw [hnorm] at hb
      have h1 := bit_not_mem S (23 - n) (by omega) (by omega) hb
      have heq : ((23 - n : ℕ) : ZMod 23) = -(n : ZMod 23) := by
        rw [Nat.cast_sub (le_of_lt hn), ZMod.natCast_self, zero_sub]
      rw [heq] at h1
      exact fun h => h1 ((hSsym _).mp h)
    · rw [show norm23 n = n by simp [norm23, Nat.mod_eq_of_lt hn, hgt]] at hb
      by_cases hn0 : n = 0
      · subst hn0; exact (Bool.false_ne_true (h0.symm.trans hb)).elim
      · exact bit_not_mem S n (by omega) (by omega) hb
  obtain ⟨q, hq, hatt⟩ := hD'dom ((a : ZMod 23), (b : ZMod 23))
  rcases hatt with h1 | h2 | h3 | h4
  · exact bit_not_mem R a ha1 ha2 hau (Finset.mem_image.mpr ⟨q, hq, h1⟩)
  · exact bit_not_mem R b hb1 hb2 hbu (hRC ▸ Finset.mem_image.mpr ⟨q, hq, h2⟩)
  · have hmem : (((a + 23 - b) % 23 : ℕ) : ZMod 23) ∈ A := by
      have heq : (((a + 23 - b) % 23 : ℕ) : ZMod 23) = (a : ZMod 23) - (b : ZMod 23) := by
        rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]
      rw [heq]; exact Finset.mem_image.mpr ⟨q, hq, h3⟩
    have hnorm_mod : norm23 ((a + 23 - b) % 23) = norm23 (a + 23 - b) := by
      simp [norm23]
    exact bit_norm_not_mem A hAsym (toMissMask_testBit_zero A) ((a + 23 - b) % 23)
      (Nat.mod_lt _ (by omega)) (by rwa [hnorm_mod]) hmem
  · have hmem : ((a + b : ℕ) : ZMod 23) ∈ A := by
      rw [Nat.cast_add]; exact hAB ▸ Finset.mem_image.mpr ⟨q, hq, h4⟩
    exact bit_norm_not_mem A hAsym (toMissMask_testBit_zero A) (a + b) (by omega) hsv hmem

end ToroidalQueens23

theorem OMA.solution : type_of% @OMA.S_toroidal_queen_domination_number.main := by
  unfold OMA.S_toroidal_queen_domination_number.gamma
  have h12 : 12 ∈ {k : ℕ | ∃ D : Finset (ZMod 23 × ZMod 23), D.card = k ∧
      OMA.S_toroidal_queen_domination_number.IsDominating 23 D} :=
    ⟨ToroidalQueens23.cover12, ToroidalQueens23.cover12_card, ToroidalQueens23.cover12_dominates⟩
  apply le_antisymm
  · exact Nat.sInf_le h12
  · refine le_csInf ⟨12, h12⟩ fun k hk => ?_
    rcases hk with ⟨D, hDcard, hDdom⟩
    by_contra hlt
    exact ToroidalQueens23.no_dominating_le_11 D (by omega) hDdom
