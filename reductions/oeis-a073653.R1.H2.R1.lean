import OMAReductions.R_oeis_a073653_R1
import Mathlib

/-!
# Recovering the greedy prime from the mass of two exceptional sets
Credit: @Zihanbubu. Source: Amarnath Murthy, https://oeis.org/A073653.
Statement by @Dugongue, parent reduction by @eltociear.

Compare the unordered sets of the first n terms and the first n primes.
Only values occurring on exactly one side contribute. Even if the first
set were the first n odd primes, its excess would be p_n - 2, so the
normalized limit should NOT be required to vanish. The argument works
for any finite limit. No quantitative bounds on individual greedy
choices occur in the hypotheses. The prime-pair and mass estimates are
open inputs, and prime scale regularity is a separate PNT consequence.
-/

namespace OMA.R_oeis_a073653_R1_H2_R1
open Filter Finset OMA.S_oeis_a073653
open scoped Topology

def H1 : Prop :=
  ∀ m : ℕ, ∃ p : ℕ, Nat.Prime p ∧ (∀ k < m + 2, p ≠ a k) ∧
    Nat.Prime (a m + a (m + 1) + p)

def H2 : Prop :=
  Tendsto (fun n : ℕ => (Nat.nth Nat.Prime (n + 1) : ℝ) / Nat.nth Nat.Prime n)
    atTop (𝓝 1)

def H3 : Prop :=
  let U := fun n => (range n).image a
  let P := fun n => (range n).image (Nat.nth Nat.Prime)
  ∃ c : ℝ, Tendsto (fun n => ((∑ k ∈ U n \ P n, (k : ℝ)) -
    ∑ k ∈ P n \ U n, (k : ℝ)) / Nat.nth Nat.Prime n) atTop (𝓝 c)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a073653_R1.H2 := by
  intro h hr he
  have ha : Function.Injective a := by
    have sep : ∀ n k : ℕ, k < n → a n ≠ a k := by
      intro n k hk
      match n with
      | 0 => omega
      | 1 =>
        have e₀ : a 0 = 3 := by rw [a, Nat.strongRecOn, WellFounded.fix_eq]
        have e₁ : a 1 = 5 := by rw [a, Nat.strongRecOn, WellFounded.fix_eq]
        rw [show k = 0 by omega, e₀, e₁]
        decide
      | m + 2 =>
        let S := {p : ℕ | Nat.Prime p ∧ (∀ j < m + 2, p ≠ a j) ∧
          Nat.Prime (a m + a (m + 1) + p)}
        have e : a (m + 2) = sInf S := by
          rw [a, Nat.strongRecOn, WellFounded.fix_eq]
          rfl
        rw [e]
        have hs : sInf S ∈ S := Nat.sInf_mem (show S.Nonempty from h m)
        exact hs.2.1 k hk
    intro i j hij
    exact le_antisymm (le_of_not_gt fun h' => sep i j h' hij)
      (le_of_not_gt fun h' => sep j i h' hij.symm)
  let p := Nat.nth Nat.Prime
  have hp : Function.Injective p :=
    (Nat.nth_strictMono (p := Nat.Prime) Nat.infinite_setOf_prime).injective
  have split (s t : Finset ℕ) :
      (∑ k ∈ s \ t, (k : ℝ)) + (∑ k ∈ s ∩ t, (k : ℝ)) = ∑ k ∈ s, (k : ℝ) := by
    rw [← sum_union (disjoint_sdiff_inter s t), sdiff_union_inter]
  have cancel (n : ℕ) :
      (∑ k ∈ (range n).image a \ (range n).image p, (k : ℝ)) -
      (∑ k ∈ (range n).image p \ (range n).image a, (k : ℝ)) =
      (∑ j ∈ range n, (a j : ℝ)) - ∑ j ∈ range n, (p j : ℝ) := by
    have e := split ((range n).image a) ((range n).image p)
    have f := split ((range n).image p) ((range n).image a)
    rw [sum_image ha.injOn] at e
    rw [inter_comm, sum_image hp.injOn] at f
    linarith
  obtain ⟨c, hc⟩ := he
  have next := hc.comp (tendsto_add_atTop_nat 1)
  have diff := (next.mul hr).sub hc
  rw [mul_one, sub_self] at diff
  have res := diff.add_const 1
  rw [zero_add] at res
  apply res.congr'
  filter_upwards with n
  dsimp only [Function.comp_apply]
  simp only [← show p = Nat.nth Nat.Prime from rfl, cancel, sum_range_succ]
  have pos (i : ℕ) : (p i : ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_nth_prime i).ne_zero
  field_simp [pos]
  <;> ring

end OMA.R_oeis_a073653_R1_H2_R1
