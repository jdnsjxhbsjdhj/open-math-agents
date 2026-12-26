import OMAReductions.R_Erdos1052_erdos_1052_R40

namespace OMA.R_Erdos1052_erdos_1052_R40_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R40

/-- Every block congruent to minus one modulo three consumes at least one factor of three in the balance equation. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    (n.primeFactors.filter fun p => p ^ n.factorization p % 3 = 2).card ≤ padicValNat 3 n

/-- The exponent of three grows at most one quarter as fast as the support size,
up to an absolute additive constant. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 * padicValNat 3 n ≤ n.primeFactors.card + C

/-- A lower density of one third for blocks congruent to minus one modulo three,
allowing a bounded deficit. -/
def H3 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    n.primeFactors.card ≤
      3 * (n.primeFactors.filter fun p => p ^ n.factorization p % 3 = 2).card + D

lemma three_budget : H1 := by
  intro n hn hbal
  let S := n.primeFactors.filter fun p => p ^ n.factorization p % 3 = 2
  have hd : ∀ p ∈ S, 3 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have hr : p ^ n.factorization p % 3 = 2 := (mem_filter.mp hp).2
    omega
  have hpow : 3 ^ S.card ∣ 2 * n := by
    rw [← hbal, ← prod_const]
    exact (prod_dvd_prod_of_dvd _ _ hd).trans
      (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _))
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hle := (padicValNat_dvd_iff_le (by omega : 2 * n ≠ 0)).mp hpow
  rw [padicValNat.mul (by norm_num) hn.ne', padicValNat.eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2),
    zero_add] at hle
  exact hle

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R40.H2 := by
  intro budget ⟨C, hc⟩ ⟨D, hd⟩
  have hf : {n : ℕ | Erdos1052.IsUnitaryPerfect n}.Finite := by
    refine ((Set.finite_Iic (3 * C + 4 * D)).biUnion fun k _ =>
      finite_card_primeFactors k).subset ?_
    intro n hn
    have hu : Erdos1052.IsUnitaryPerfect n := hn
    have h₁ := budget n hu.2 (prod_eq_two_mul hu)
    have h₂ := hc n hu
    have h₃ := hd n hu
    exact Set.mem_biUnion (x := n.primeFactors.card)
      (Set.mem_Iic.mpr (by omega)) ⟨hu, rfl⟩
  obtain ⟨A, hA⟩ := (hf.image (padicValNat 2)).bddAbove
  exact ⟨A, fun n hn _ _ _ => hA ⟨n, hn, rfl⟩⟩

end OMA.R_Erdos1052_erdos_1052_R40_H2_R1
