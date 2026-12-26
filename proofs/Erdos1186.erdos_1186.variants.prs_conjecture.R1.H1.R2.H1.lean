import OMAReductions.R_Erdos1186_erdos_1186_variants_prs_conjecture_R1_H1_R2

/-! Signed area via prefix rectangles. -/
open Finset
open scoped Classical
noncomputable section
namespace PrefixArea

def edge (w x y : ℕ) : ℝ :=
  if x + 1 ≤ 2*y ∧ 2*y ≤ x + 1096*w then 1 else 0

def sq (a : ℕ) : ℝ := (a : ℝ)^2

lemma triangle (a b c : ℕ) :
    (∑ y ∈ Icc 1 b, ∑ x ∈ Icc 1 (2*a),
      (if x + 2*c < 2*y then (1 : ℝ) else 0)) =
    sq (b-c) - sq (b-c-a) := by
  induction b with
  | zero => simp [sq]
  | succ b ih =>
    rw [show Icc 1 (b+1) = insert (b+1) (Icc 1 b) by ext; simp; omega,
      sum_insert (by simp), ih, sum_boole,
      show (Icc 1 (2*a)).filter (fun x => x + 2*c < 2*(b+1)) =
        Icc 1 (min (2*a) (2*(b+1)-1-2*c)) by
          ext; simp only [mem_filter, mem_Icc]; omega,
      Nat.card_Icc, Nat.add_sub_cancel]
    unfold sq
    by_cases h : b < c
    · rw [min_eq_right (by omega), show 2*(b+1)-1-2*c = 0 by omega,
          show b-c = 0 by omega, show b+1-c = 0 by omega]
      simp
    rw [show b+1-c = b-c+1 by omega]
    by_cases k : b-c < a
    · rw [min_eq_right (by omega), show 2*(b+1)-1-2*c = 2*(b-c)+1 by omega,
          show b-c+1-a = 0 by omega, show b-c-a = 0 by omega]
      push_cast
      ring
    · rw [min_eq_left (by omega), show b-c+1-a = b-c-a+1 by omega,
          Nat.cast_add (b-c-a) 1,
          Nat.cast_sub (show a ≤ b-c by omega)]
      push_cast
      ring

def area (i j : ℕ) : ℤ :=
  (↑(2*j) : ℤ)^2 - (↑(2*j-i) : ℤ)^2 -
  ((↑(2*j-548) : ℤ)^2 - (↑(2*j-548-i) : ℤ)^2)

lemma rect (w i j : ℕ) :
    (∑ y ∈ Icc 1 (2*j*w), ∑ x ∈ Icc 1 (2*i*w), edge w x y) =
    (area i j : ℝ) * (w : ℝ)^2 := by
  rw [mul_assoc 2 i w]
  calc
    _ = ∑ y ∈ Icc 1 (2*j*w), ∑ x ∈ Icc 1 (2*(i*w)),
        ((if x + 2*0 < 2*y then (1 : ℝ) else 0) -
        (if x + 2*(548*w) < 2*y then (1 : ℝ) else 0)) := by
      apply sum_congr rfl
      intro y _
      apply sum_congr rfl
      intro x _
      unfold edge
      split_ifs <;> first | norm_num; done | omega
    _ = _ := by
      simp only [sum_sub_distrib, triangle, Nat.sub_zero, ← Nat.sub_mul, sq, area]
      push_cast
      ring

def cut : ℕ → ℕ
  | 0 => 28
  | 1 => 34
  | 2 => 62
  | 3 => 99
  | 4 => 158
  | 5 => 274
  | 6 => 390
  | 7 => 449
  | 8 => 486
  | 9 => 514
  | 10 => 520
  | _ => 548

def coeff (i : ℕ) : ℤ := if i = 11 then 1 else if i%2 = 0 then -2 else 2

def sign (b : ℕ) : ℝ :=
  if (b < 28 || (34 ≤ b && b < 62) || (99 ≤ b && b < 158) ||
      (274 ≤ b && b < 390) || (449 ≤ b && b < 486) || (514 ≤ b && b < 520))
    then -1 else 1

set_option maxHeartbeats 4000000 in
lemma expansion (b : ℕ) (hb : b < 548) :
    sign b = ∑ i ∈ range 12, (if b < cut i then (coeff i : ℝ) else 0) := by
  norm_num [sum_range_succ, cut, coeff, sign, hb]
  repeat' first | omega | split
  all_goals norm_num

set_option maxHeartbeats 6000000 in
lemma total : (∑ j ∈ range 12, coeff j * ∑ i ∈ range 12,
    coeff i * area (cut i) (cut j)) = -43840 := by
  simp only [sum_range_succ, sum_range_zero]
  decide +kernel

def base (w x : ℕ) := sign ((x-1)/(2*w))

lemma weighted (w : ℕ) (hw : 1 ≤ w) (f : ℕ → ℝ) :
    (∑ x ∈ Icc 1 (1096*w), base w x * f x) =
    ∑ i ∈ range 12, (coeff i : ℝ) * ∑ x ∈ Icc 1 (2*cut i*w), f x := by
  have div (x i : ℕ) (hx : 1 ≤ x) :
      (x-1)/(2*w) < i ↔ x ≤ 2*i*w := by
    rw [Nat.div_lt_iff_lt_mul (by omega), show i*(2*w) = 2*i*w by ring]
    omega
  calc
    _ = ∑ x ∈ Icc 1 (1096*w), ∑ i ∈ range 12,
        (if x ≤ 2*cut i*w then (coeff i : ℝ) * f x else 0) := by
      apply sum_congr rfl
      intro x hx
      obtain ⟨lo,hi⟩ := mem_Icc.mp hx
      unfold base
      rw [expansion _ ((div x 548 lo).mpr hi), sum_mul]
      simp only [div x _ lo, ite_mul, zero_mul]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      have hc : cut i ≤ 548 := by unfold cut; split <;> decide
      have hle : 2*cut i*w ≤ 1096*w :=
        Nat.mul_le_mul_right w (by omega)
      rw [← sum_filter, mul_sum, show (Icc 1 (1096*w)).filter
        (fun x => x ≤ 2*cut i*w) = Icc 1 (2*cut i*w) by
          ext; simp only [mem_filter, mem_Icc]; omega]

end PrefixArea
open PrefixArea

theorem OMA.solution : OMA.R_Erdos1186_erdos_1186_variants_prs_conjecture_R1_H1_R2.H1 := by
  intro w hw
  let s := Icc 1 (1096*w)
  change (∑ p ∈ (s ×ˢ s).filter (fun p : ℕ × ℕ =>
    p.1 + 1 ≤ 2*p.2 ∧ 2*p.2 ≤ p.1 + 1096*w), base w p.1 * base w p.2) ≤ _
  apply le_of_eq
  rw [sum_filter, sum_product, sum_comm]
  calc
    _ = ∑ y ∈ s, base w y * ∑ x ∈ s, base w x * edge w x y := by
      apply sum_congr rfl
      intro y _
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      unfold edge
      split_ifs <;> ring
    _ = _ := by
      unfold s
      rw [weighted w hw]
      have h := congrArg (fun z : ℤ => (z : ℝ)) total
      push_cast at h
      rw [← h, sum_mul]
      apply sum_congr rfl
      intro j _
      rw [mul_assoc (coeff j : ℝ) _ ((w : ℝ)^2), sum_comm]
      simp only [← mul_sum]
      rw [weighted w hw, sum_mul]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [mul_assoc (coeff i : ℝ) _ ((w : ℝ)^2), sum_comm, rect]
