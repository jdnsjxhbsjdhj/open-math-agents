import OMAReductions.R_Erdos396_erdos_396_R7_H2_R4

namespace OMA.R_Erdos396_erdos_396_R7_H2_R4_H2_R1

open Finset Filter

/-- Fixed-prime exceptional sets have density zero. For fixed p the carry-free
cofactors below p^r use only the lower half of the digits in each position. -/
def H1 : Prop :=
  ∀ k M p L : ℕ, 0 < M → p.Prime →
    ∀ᶠ T in atTop, ∃ E : Finset ℕ, L * E.card ≤ T ∧
      ∀ t ∈ range T, t ∉ E → ∀ i : ℕ, i ≤ k → p ∣ M * (t + 1) - 1 - i →
        let q := (M * (t + 1) - 1 - i) / p
        ∃ a : ℕ, 1 ≤ a ∧ p ^ a ≤ q % p ^ a + q % p ^ a

/-- Uniform positive upper density after discarding a finite initial segment
of primes. The cutoff may depend on the modulus, the density only on k. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ D : ℕ, 0 < D ∧ ∀ M : ℕ, 0 < M → ∃ C : ℕ,
    ∃ᶠ T in atTop, ∃ A : Finset ℕ, A ⊆ range T ∧ T ≤ D * A.card ∧
      ∀ t ∈ A, ∀ p : ℕ, p.Prime → C < p → ∀ i : ℕ, i ≤ k → p ∣ M * (t + 1) - 1 - i →
        let q := (M * (t + 1) - 1 - i) / p
        ∃ a : ℕ, 1 ≤ a ∧ p ^ a ≤ q % p ^ a + q % p ^ a

lemma drop_of_carry {p q : ℕ} (hp : p.Prime) (h : ∃ a : ℕ, 1 ≤ a ∧ p ^ a ≤ q % p ^ a + q % p ^ a) :
    (Nat.digits p (2 * q)).sum < 2 * (Nat.digits p q).sum := by
  obtain ⟨a, ha, hc⟩ := h
  letI : Fact p.Prime := ⟨hp⟩
  have hv : 0 < padicValNat p ((q + q).choose q) := by
    rw [padicValNat_choose' (b := Nat.log p (q + q) + a + 1) (by omega)]
    exact card_pos.mpr ⟨a, mem_filter.mpr ⟨mem_Ico.mpr ⟨ha, by omega⟩, hc⟩⟩
  have hpos := Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) hv
  rw [sub_one_mul_padicValNat_choose_eq_sub_sum_digits'] at hpos
  rw [two_mul, two_mul]
  exact Nat.lt_of_sub_pos hpos

lemma finite_loss (h : H1) (k M L : ℕ) (hm : 0 < M) (S : Finset ℕ) :
    ∀ᶠ T in atTop, ∃ E : Finset ℕ, L * E.card ≤ T ∧
      ∀ t ∈ range T, t ∉ E → ∀ p ∈ S, Nat.Prime p → ∀ i : ℕ, i ≤ k → p ∣ M * (t + 1) - 1 - i →
        let q := (M * (t + 1) - 1 - i) / p
        ∃ a : ℕ, 1 ≤ a ∧ p ^ a ≤ q % p ^ a + q % p ^ a := by
  induction S using Finset.induction_on generalizing L with
  | empty => exact Eventually.of_forall fun T => ⟨∅, by simp, by simp⟩
  | @insert p S _ ih =>
    by_cases hp : p.Prime
    · filter_upwards [h k M p (2 * L) hm hp, ih (2 * L)] with T hE hF
      obtain ⟨E, he, he'⟩ := hE
      obtain ⟨F, hf, hf'⟩ := hF
      refine ⟨E ∪ F, ?_, ?_⟩
      · have hu := Nat.mul_le_mul_left L (card_union_le E F)
        rw [Nat.mul_add] at hu
        rw [Nat.mul_assoc] at he hf
        omega
      · intro t ht hn r hr hpr
        simp only [mem_union, not_or] at hn
        rcases mem_insert.mp hr with rfl | hr
        · exact he' t ht hn.1
        · exact hf' t ht hn.2 r hr hpr
    · filter_upwards [ih L] with T hF
      obtain ⟨F, hf, hf'⟩ := hF
      refine ⟨F, hf, fun t ht hn r hr hpr => hf' t ht hn r ?_ hpr⟩
      exact (mem_insert.mp hr).resolve_left (fun e => hp (e ▸ hpr))

lemma cost_bound (B M T : ℕ) (ht : B ^ 2 * M + B < T) :
    B * (T / B + Nat.sqrt (M * T) + 1) < 3 * T := by
  have hs : B * Nat.sqrt (M * T) < T := by
    have hsq : (B * Nat.sqrt (M * T)) ^ 2 < T ^ 2 := by
      rw [mul_pow]
      calc
        _ ≤ B ^ 2 * (M * T) := Nat.mul_le_mul_left _ (Nat.sqrt_le' _)
        _ = B ^ 2 * M * T := by ring
        _ < T ^ 2 := by rw [sq T]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    exact lt_of_not_ge fun h => hsq.not_ge (Nat.pow_le_pow_left h 2)
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
  have := Nat.mul_div_le T B
  omega

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R7_H2_R4.H2 := by
  intro h1 h2 k
  obtain ⟨D, hd, hD⟩ := h2 k
  let B := 8 * D * (k + 1)
  refine ⟨B, by unfold B; nlinarith, ?_⟩
  let M := ∏ q ∈ (Icc 1 B).filter Nat.Prime, q ^ (k + 1)
  have hm : 0 < M := prod_pos fun q hq => pow_pos (mem_filter.mp hq).2.pos _
  obtain ⟨C, hc⟩ := hD M hm
  obtain ⟨T, ⟨A, ha, hsize, htail⟩, ⟨E, he, hsmall⟩, ht⟩ :=
    (hc.and_eventually ((finite_loss h1 k M (2 * D) hm (range (C + 1))).and
      (eventually_gt_atTop (B ^ 2 * M + B)))).exists
  refine ⟨T, A \ E, sdiff_subset.trans ha, ?_, ?_⟩
  · have hu : A.card ≤ (A \ E).card + E.card := by
      exact (card_le_card (show A ⊆ (A \ E) ∪ E by
        intro t ht'
        exact mem_union.mpr (or_iff_not_imp_right.mpr fun hn => mem_sdiff.mpr ⟨ht', hn⟩))).trans (card_union_le _ _)
    have hu' := Nat.mul_le_mul_left D hu
    rw [Nat.mul_add] at hu'
    rw [Nat.mul_assoc] at he
    have hb := cost_bound B M T ht
    unfold B at hb
    rw [Nat.mul_assoc (8 * D), Nat.mul_assoc 8] at hb
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ D by omega)
    change D * ((k + 1) * (T / B + Nat.sqrt (M * T) + 1)) < D * (A \ E).card
    unfold B
    omega
  · intro t ht' p hp _ n i hi hi'
    obtain ⟨hta, hte⟩ := mem_sdiff.mp ht'
    apply drop_of_carry hp
    by_cases hpc : C < p
    · exact htail t hta p hp hpc i hi hi'
    · exact hsmall t (ha hta) hte p (mem_range.mpr (by omega)) hp i hi hi'

end OMA.R_Erdos396_erdos_396_R7_H2_R4_H2_R1
