import OMAReductions.R_Erdos1052_erdos_1052_R42

namespace OMA.R_Erdos1052_erdos_1052_R42_H2_R1

open Finset OMA.R_Erdos1052_erdos_1052_R42

/-- For a fixed number of prime factors the dyadic valuations form a finite set. -/
def H1 : Prop :=
  ∀ k : ℕ, (padicValNat 2 '' {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧
    n.primeFactors.card = k}).Finite

theorem fixed_count : H1 := by
  intro k
  exact (finite_card_primeFactors k).image _

/-- Odd prime powers alone. For product M and shifted product S, require
a positive defect D = 2M - S dividing 2M, with S/D a power of two.
Bound the number of distinct bases in these configurations. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ (P : Finset ℕ) (e : ℕ → ℕ),
    (∀ p ∈ P, Nat.Prime p ∧ Odd p ∧ 0 < e p) →
    let M := ∏ p ∈ P, p ^ e p
    let S := ∏ p ∈ P, (1 + p ^ e p)
    let D := 2 * M - S
    0 < D → D ∣ 2 * M → (∃ b : ℕ, 4 ≤ b ∧ S = 2 ^ b * D) → P.card ≤ K

lemma defect {t m s : ℕ} (hm : 0 < m)
    (h : (1 + t) * s = 2 * (t * m)) :
    0 < 2 * m - s ∧ (2 * m - s) ∣ 2 * m ∧ s = t * (2 * m - s) := by
  have hs : s < 2 * m := by
    by_contra! hle
    nlinarith [Nat.mul_le_mul_left t hle]
  have he : s = t * (2 * m - s) := by
    rw [Nat.mul_sub_left_distrib]
    have hsum : t * (2 * m) = s + t * s := by nlinarith
    rw [hsum, Nat.add_sub_cancel]
  have hd : 2 * m = (1 + t) * (2 * m - s) := by
    rw [add_mul, one_mul, ← he]
    omega
  refine ⟨by omega, ?_, he⟩
  exact ⟨1 + t, hd.trans (mul_comm _ _)⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R42.H2 := by
  intro hf ⟨K, hk⟩
  obtain ⟨A, hA⟩ := ((Set.finite_Iic (K + 1)).biUnion fun k _ => hf k).bddAbove
  refine ⟨A, ?_⟩
  intro n hn ha _ _ _ _ _
  have hn0 : n ≠ 0 := hn.2.ne'
  have hfac : n.factorization 2 = padicValNat 2 n :=
    Nat.factorization_def n Nat.prime_two
  have htwo : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  let P := n.primeFactors.erase 2
  let M := ∏ p ∈ P, p ^ n.factorization p
  let S := ∏ p ∈ P, (1 + p ^ n.factorization p)
  have hm : 2 ^ n.factorization 2 * M = n :=
    (mul_prod_erase _ (fun p => p ^ n.factorization p) htwo).trans
      (prod_primeFactors_pow_self hn0)
  have hs : (1 + 2 ^ n.factorization 2) * S = 2 * n :=
    (mul_prod_erase _ (fun p => 1 + p ^ n.factorization p) htwo).trans
      (prod_eq_two_mul hn)
  have hpos : 0 < M := Nat.pos_of_ne_zero fun hz => hn0 (by rw [← hm, hz, mul_zero])
  have hrel := hs.trans (congrArg (fun x => 2 * x) hm.symm)
  obtain ⟨hd, hdv, he⟩ := defect hpos hrel
  have hp : ∀ p ∈ P, Nat.Prime p ∧ Odd p ∧ 0 < n.factorization p := by
    intro p hp
    obtain ⟨hne, hmem⟩ := mem_erase.mp hp
    have pr := Nat.prime_of_mem_primeFactors hmem
    exact ⟨pr, pr.odd_of_ne_two hne, pr.factorization_pos_of_dvd hn0
      (Nat.dvd_of_mem_primeFactors hmem)⟩
  have hc := hk P n.factorization hp hd hdv ⟨n.factorization 2, by omega, he⟩
  have hb : n.primeFactors.card ≤ K + 1 := by
    unfold P at hc
    rw [card_erase_of_mem htwo] at hc
    omega
  exact hA (Set.mem_biUnion (x := n.primeFactors.card) (Set.mem_Iic.mpr hb)
    ⟨n, ⟨hn, rfl⟩, rfl⟩)

end OMA.R_Erdos1052_erdos_1052_R42_H2_R1
