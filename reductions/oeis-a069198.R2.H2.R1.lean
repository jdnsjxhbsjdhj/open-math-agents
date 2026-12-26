import OMAReductions.R_oeis_a069198_R2

-- Reduction oeis-a069198.R2.H2.R1 of step oeis-a069198.R2.H2
-- Credit: @czm111111
-- Source: https://oeis.org/A069198

/-!
# A069198. Pair the two odd sums flanking each even term

Charge 3 for division by three, -5 for no division, and 0 for halving.
For an incoming pair (x,y) with y even, x and the next term are odd.
The two transitions through y divide by three twice precisely when
9 divides x + 4y, and neither time precisely when 3 divides x or y.
Their combined charge is therefore -2, with corrections of +8 or -8.

An even term is produced from two odds by a sum divisible by 6 (net +1
after pairing), or by halving a multiple of 4 prime to 3 (net -2).
The potential below accounts for unfinished pairs, including the seed (1,6).
This gives an exact prefix identity and leaves two residue frequency bounds.
-/

namespace OMA.R_oeis_a069198_R2_H2_R1

open OMA.S_oeis_a069198 Filter Finset

/-- Among even sums, compare multiples of six with residues 4 and 8 modulo 12. -/
def H1 : Prop := ∀ᶠ n : ℕ in atTop,
    ((range n).filter fun i => 6 ∣ a (i+2) + a (i+1)).card ≤
    2 * ((range n).filter fun i => 4 ∣ a (i+2) + a (i+1) ∧ ¬3 ∣ a (i+2) + a (i+1)).card

/-- Among even terms, pairs with zero divisions by three eventually outnumber
those with two. Both tests use only the incoming pair modulo 18. -/
def H2 : Prop := ∀ᶠ n : ℕ in atTop,
    ((range n).filter fun i => 2 ∣ a (i+2) ∧ 9 ∣ a (i+1) + 4*a (i+2)).card <
    ((range n).filter fun i => 2 ∣ a (i+2) ∧ (3 ∣ a (i+1) ∨ 3 ∣ a (i+2))).card

private lemma adjacent (i : ℕ) :
    ¬(2 ∣ a (i+1) ∧ 2 ∣ a (i+2)) ∧ ¬(3 ∣ a (i+1) ∧ 3 ∣ a (i+2)) := by
  induction i with
  | zero => norm_num [a]
  | succ i ih =>
    change ¬(2 ∣ a (i+2) ∧ 2 ∣ a (i+3)) ∧ ¬(3 ∣ a (i+2) ∧ 3 ∣ a (i+3))
    rw [a, step]
    split_ifs <;> omega

/-- A local conservation law. The potential is 1 before a paired block,
3 in the odd-odd state and 3 plus the second charge inside a block. -/
private lemma balance (x y z : ℕ) (hz : z = step (y+x))
    (h : ¬(2 ∣ x ∧ 2 ∣ y) ∧ ¬(3 ∣ x ∧ 3 ∣ y)) :
    let V : ℕ → ℕ → ℤ := fun u v =>
      if 2 ∣ v then 1 else if 2 ∣ u then (if 3 ∣ v+u then 6 else -2) else 3
    3 * (if 3 ∣ y+x then (1 : ℤ) else 0) -
      5 * (if ¬3 ∣ y+x ∧ ¬2 ∣ y+x then 1 else 0) + (V y z - V x y) =
    (if 6 ∣ y+x then 1 else 0) -
      2 * (if 4 ∣ y+x ∧ ¬3 ∣ y+x then 1 else 0) +
      8 * (if 2 ∣ y ∧ 9 ∣ x+4*y then 1 else 0) -
      8 * (if 2 ∣ y ∧ (3 ∣ x ∨ 3 ∣ y) then 1 else 0) := by
  dsimp only
  unfold step at hz
  by_cases hy : 2 ∣ y
  · have ho : ¬2 ∣ y+x := by omega
    have hoz : ¬2 ∣ z := by split_ifs at hz <;> omega
    have h4 : ¬4 ∣ y+x := by omega
    have h6 : ¬6 ∣ y+x := by omega
    simp only [hy, ho, hoz, h4, h6, if_true, if_false, true_and, false_and, not_false_eq_true,
      and_true]
    have hm : 3 ∣ x ∨ 3 ∣ y ∨ 3 ∣ y+x ∨ 3 ∣ y+x+y := by
      simp only [Nat.dvd_iff_mod_eq_zero]
      rw [Nat.add_mod (y+x) y, Nat.add_mod y x]
      have hx3 := Nat.mod_lt x (by decide : 0 < 3)
      have hy3 := Nat.mod_lt y (by decide : 0 < 3)
      interval_cases x % 3 <;> interval_cases y % 3 <;> decide
    split_ifs at hz <;> split_ifs <;> omega
  · simp only [hy, if_false, false_and]
    split_ifs at hz <;> split_ifs <;> omega

theorem main : H1 → H2 → OMA.R_oeis_a069198_R2.H2 := by
  intro h₁ h₂
  unfold H1 at h₁
  unfold H2 at h₂
  unfold OMA.R_oeis_a069198_R2.H2
  filter_upwards [h₁, h₂] with n hs hp
  let V : ℕ → ℕ → ℤ := fun u v =>
    if 2 ∣ v then 1 else if 2 ∣ u then (if 3 ∣ v+u then 6 else -2) else 3
  let P (i : ℕ) := V (a (i+1)) (a (i+2))
  have hi : P 0 = 1 := by norm_num [P, V, a]
  have hf : -2 ≤ P n := by unfold P V; split_ifs <;> norm_num
  have he := Finset.sum_congr (s₁ := range n) rfl
    (fun i _ => balance (a (i+1)) (a (i+2)) (a (i+3)) (a.eq_4 i) (adjacent i))
  rw [sum_add_distrib] at he
  erw [sum_range_sub P n, hi] at he
  simp only [sum_sub_distrib, sum_add_distrib, ← Finset.mul_sum, sum_boole] at he
  omega

end OMA.R_oeis_a069198_R2_H2_R1
