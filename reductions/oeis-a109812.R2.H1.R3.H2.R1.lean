import OMAReductions.R_oeis_a109812_R2_H1_R3

-- Reduction oeis-a109812.R2.H1.R3.H2.R1 of step oeis-a109812.R2.H1.R3.H2
-- Credit: @a458312

/-!
# From pair counts to dyadic tails in A109812

First input: compare the complementary-pair profile to plain counts.
I checked a proof of this separately, for all prefixes. For a width B
between a quarter and half the prefix size N, keep predecessors x below
16B whose successors are at least B. The Harris bound on large terms
leaves at least N/4 such x. Each supplies its B-complement; collisions of
residues at every smaller width M yield S ≥ N²/(256M) by Cauchy. This
gives the dense estimate. In the other direction, the later element of
a matching pair forces an exit, as every disjoint lower candidate is
already present. There is only one possible low partner and the high
ones are controlled by Harris on whole blocks.

Remaining input: a two-level tail estimate for prefixes ending at records.
There are no pairs or bit predicates in this step. It is enough that a
fixed fraction survives doubling the threshold, away from a bounded
number of terminal levels. T includes the record, whereas S uses the
preceding terms and a zero.

Sequence by Leroy Quet, question of David Broadhurst, https://oeis.org/A109812.
Record positions: https://oeis.org/A305370. See also the parent reduction
and the dyadic block estimates of @koganei and @destroy314.
-/

namespace OMA.R_oeis_a109812_R2_H1_R3_H2_R1
open Finset OMA.S_oeis_a109812

/-- Compare ordered low-bit matches on the zero-augmented prefix
with threshold counts on the first n+1 positive terms. This step
does not require a record. -/
def H1 : Prop :=
  ∀ n : ℕ,
    let V := fun i : ℕ => if i = 0 then 0 else a i
    let D := (range (n+1)).image V
    let S := fun j : ℕ =>
      ((D ×ˢ D).filter fun p => ∀ i : Fin j, p.1.testBit i.val ≠ p.2.testBit i.val).card
    let T := fun j : ℕ => ((range (n+1)).filter fun i => 2^j ≤ a (i+1)).card
    ∀ j : ℕ, T j ≤ S j ∧
      (n+1 ≤ 4*2^j → S j ≤ 10*T j) ∧
      (4*2^j ≤ n+1 → S j ≤ 512*S (j+1))

/-- Ignore a fixed number of final levels. On every prefix ending
at a power of two, a uniform positive fraction of the entries at or
above each remaining threshold must reach the doubled threshold. -/
def H2 : Prop :=
  ∃ L C : ℕ, 1 ≤ C ∧ ∀ n k : ℕ, a (n+1) = 2^k →
    let T := fun j : ℕ => ((range (n+1)).filter fun i => 2^j ≤ a (i+1)).card
    ∀ j : ℕ, j+L+1 ≤ k → T j ≤ C*T (j+1)

theorem main : H1 → H2 → OMA.R_oeis_a109812_R2_H1_R3.H2 := by
  rintro h ⟨L,C,_,tails⟩
  refine ⟨L,(512+10*C)^2,by nlinarith,?_⟩
  intro n k hr
  let V := fun i : ℕ => if i = 0 then 0 else a i
  let D := (range (n+1)).image V
  let S := fun j : ℕ =>
    ((D ×ˢ D).filter fun p => ∀ i : Fin j, p.1.testBit i.val ≠ p.2.testBit i.val).card
  let T := fun j : ℕ => ((range (n+1)).filter fun i => 2^j ≤ a (i+1)).card
  change ∀ j, j+L+2 ≤ k → S (j+1)^5 ≤ (512+10*C)^2*S j^3*S (j+2)^2
  intro j hj
  have mono : S (j+1) ≤ S j := by
    apply card_le_card
    intro p hp
    obtain ⟨h0,h1⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨h0,fun i => h1 ⟨i.val,i.isLt.trans (Nat.lt_succ_self j)⟩⟩
  have tg : T (j+1) ≤ C*T (j+2) := tails n k hr (j+1) (by omega)
  have lim : S (j+1) ≤ (512+10*C)*S (j+2) := by
    rcases le_total (n+1) (4*2^(j+1)) with hn|hn
    · calc
        _ ≤ 10*T (j+1) := (h n (j+1)).2.1 hn
        _ ≤ 10*(C*S (j+2)) :=
          Nat.mul_le_mul_left _ (tg.trans (Nat.mul_le_mul_left _ (h n (j+2)).1))
        _ ≤ _ := by rw [add_mul,←mul_assoc];exact Nat.le_add_left _ _
    exact ((h n (j+1)).2.2 hn).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  calc
    _ = S (j+1)^3*S (j+1)^2 := by ring
    _ ≤ S j^3*((512+10*C)*S (j+2))^2 :=
      Nat.mul_le_mul (Nat.pow_le_pow_left mono _) (Nat.pow_le_pow_left lim _)
    _ = _ := by ring

end OMA.R_oeis_a109812_R2_H1_R3_H2_R1
