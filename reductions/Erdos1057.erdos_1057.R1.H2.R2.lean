import OMAReductions.R_Erdos1057_erdos_1057_R1

/-! Count Carmichael products by recovering a prime selection from its product and discards. -/

namespace OMA.R_Erdos1057_erdos_1057_R1_H2_R2

open Finset
open scoped Classical

/-- Sufficiency direction of Korselt's criterion with a common multiple L. -/
def H1 : Prop :=
  ∀ (L : ℕ) (S : Finset ℕ), 2 ≤ S.card →
    (∀ p ∈ S, Nat.Prime p ∧ p - 1 ∣ L) →
    (∏ p ∈ S, p) ≡ 1 [MOD L] → IsCarmichael (∏ p ∈ S, p)

/-- Find a pool of small shifted divisors of L that are prime, with a
product-one threshold d and enough t-subsets to pay for all possible discards. -/
def H2 : Prop :=
  ∀ K : ℕ, 1 ≤ K → ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    ∃ (P : Finset ℕ) (L B t d : ℕ),
      (∀ p ∈ P, Nat.Prime p ∧ p - 1 ∣ L ∧ p ≤ B) ∧
      1 ≤ B ∧ B ^ t ≤ 2 ^ m ∧ d + 2 ≤ t ∧
      (∀ R : Finset ℕ, R ⊆ P → d < R.card →
        ∃ U : Finset ℕ, U ⊆ R ∧ U.Nonempty ∧ (∏ p ∈ U, p) ≡ 1 [MOD L]) ∧
      2 ^ (m * (K - 1)) * (∑ i ∈ range (d + 1), P.card.choose i) ^ K ≤
        (P.card.choose t) ^ K

theorem main : H1 → H2 → OMA.R_Erdos1057_erdos_1057_R1.H2 := by
  intro korselt pools K hK
  obtain ⟨M, hM⟩ := pools K hK
  refine ⟨M, fun m hm => ?_⟩
  obtain ⟨P,L,B,t,d,hP,hB,hBt,ht,extract,hcount⟩ := hM m hm
  let C := (Iic (2 ^ m : ℕ)).filter IsCarmichael
  let D := (range (d + 1)).biUnion fun i => P.powersetCard i
  have cover : P.powersetCard t ⊆ (C ×ˢ D).image
      (fun z : ℕ × Finset ℕ => z.1.primeFactors ∪ z.2) := by
    intro T hT
    obtain ⟨hTP,hsize⟩ := mem_powersetCard.mp hT
    let F := T.powerset.filter fun S => (∏ p ∈ S, p) ≡ 1 [MOD L]
    have hF : F.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset T), by rw [prod_empty]⟩⟩
    obtain ⟨S,hS,hmax⟩ := exists_max_image F Finset.card hF
    obtain ⟨hsub,hmod⟩ := mem_filter.mp hS
    have hST := mem_powerset.mp hsub
    have hrem : (T \ S).card ≤ d := by
      by_contra! h
      obtain ⟨U,hU,hne,hu⟩ := extract (T \ S) (sdiff_subset.trans hTP) h
      have hd : Disjoint S U := by
        exact disjoint_left.mpr fun p hp hpu => (mem_sdiff.mp (hU hpu)).2 hp
      have hmemb : S ∪ U ∈ F := by
        refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset hST (hU.trans sdiff_subset)), ?_⟩
        rw [prod_union hd]
        simpa using hmod.mul hu
      have hh := hmax _ hmemb
      rw [card_union_of_disjoint hd] at hh
      have := card_pos.mpr hne
      omega
    have hSP := hST.trans hTP
    have hs : 2 ≤ S.card := by
      rw [card_sdiff_of_subset hST] at hrem
      omega
    have hc := korselt L S hs (fun p hp => ⟨(hP p (hSP hp)).1,
      (hP p (hSP hp)).2.1⟩) hmod
    have bound : (∏ p ∈ S, p) ≤ 2 ^ m := by
      calc
        _ ≤ ∏ _p ∈ S, B := prod_le_prod (fun _ _ => Nat.zero_le _)
          (fun p hp => (hP p (hSP hp)).2.2)
        _ = B ^ S.card := prod_const _
        _ ≤ B ^ t := Nat.pow_le_pow_right hB ((card_le_card hST).trans_eq hsize)
        _ ≤ _ := hBt
    refine mem_image.mpr ⟨(∏ p ∈ S, p, T \ S), mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_Iic.mpr bound, hc⟩, ?_⟩, ?_⟩
    · exact mem_biUnion.mpr ⟨_, mem_range.mpr (Nat.lt_succ_of_le hrem),
        mem_powersetCard.mpr ⟨sdiff_subset.trans hTP, rfl⟩⟩
    · change (∏ p ∈ S, p).primeFactors ∪ (T \ S) = T
      rw [Nat.primeFactors_prod (fun p hp => (hP p (hSP hp)).1), union_sdiff_of_subset hST]
  let A := ∑ i ∈ range (d + 1), P.card.choose i
  have ha : 0 < A := by
    exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, by simp, by simp⟩
  have hd : D.card ≤ A := by
    apply card_biUnion_le.trans
    simp [A]
  have hle := (card_le_card cover).trans card_image_le
  rw [card_powersetCard, card_product] at hle
  apply Nat.le_of_mul_le_mul_right _ (pow_pos ha K)
  change _ ≤ C.card ^ K * A ^ K
  rw [← mul_pow]
  exact hcount.trans (Nat.pow_le_pow_left (hle.trans (Nat.mul_le_mul_left _ hd)) K)

end OMA.R_Erdos1057_erdos_1057_R1_H2_R2
