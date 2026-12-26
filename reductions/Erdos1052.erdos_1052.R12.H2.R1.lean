import OMAReductions.R_Erdos1052_erdos_1052_R12

namespace OMA.R_Erdos1052_erdos_1052_R12_H2_R1

open Finset OMA.R_Erdos1052_erdos_1052_R12


/-- Fixed-length multiplicative Egyptian fractions. Proved below. -/
def H1 : Prop :=
  ∀ k : ℕ, {x : Fin k → ℕ | (∀ i, 0 < x i) ∧ ∏ i, (fun z : ℕ => ((1 + z : ℕ) : ℚ) / z) (x i) = 2}.Finite


/-- Bound the exponent of the distinguished odd prime. -/
def H2 : Prop :=
  ∃ b : ℕ, ∀ n : ℕ, (Erdos1052.IsUnitaryPerfect n ∧ 3 ∣ n ∧ 6 ≤ padicValNat 2 n) → padicValNat 3 n ≤ b

/-- Bound the number of blocks invisible to the 3-adic valuation.
Apart from the block at 3 these are precisely the powers congruent to 1 mod 3. -/
def H3 : Prop :=
  ∃ c : ℕ, ∀ n : ℕ, (Erdos1052.IsUnitaryPerfect n ∧ 3 ∣ n ∧ 6 ≤ padicValNat 2 n) →
    (n.primeFactors.filter fun p => ¬ 3 ∣ 1 + p ^ n.factorization p).card ≤ c

theorem fixed_length : H1 := by
  intro k
  apply WellQuasiOrderedLE.finite_of_isAntichain
  intro x hx y hy hne hle
  obtain ⟨px, ex⟩ := hx
  obtain ⟨py, ey⟩ := hy
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have strict : (fun z : ℕ => ((1 + z : ℕ) : ℚ) / z) (y i) < (fun z : ℕ => ((1 + z : ℕ) : ℚ) / z) (x i) := by
    have a : (0 : ℚ) < x i := by exact_mod_cast px i
    have b : (0 : ℚ) < y i := by exact_mod_cast py i
    have d : (x i : ℚ) < y i := by exact_mod_cast lt_of_le_of_ne (hle i) hi
    dsimp only
    rw [div_lt_div_iff₀ b a]
    push_cast
    nlinarith
  have h : ∏ j, (fun z : ℕ => ((1 + z : ℕ) : ℚ) / z) (y j) < ∏ j, (fun z : ℕ => ((1 + z : ℕ) : ℚ) / z) (x j) := by
    refine prod_lt_prod ?_ (fun j _ => ratio_le_of_le (px j) (hle j)) ⟨i, mem_univ i, strict⟩
    intro j _
    have := py j
    dsimp only
    positivity
  exact (ne_of_lt h) (ey.trans ex.symm)

lemma count_contributors {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.filter fun p => 3 ∣ 1 + p ^ n.factorization p).card ≤ padicValNat 3 n := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let f := fun p : ℕ => 1 + p ^ n.factorization p
  have hf (p : ℕ) : f p ≠ 0 := by unfold f; positivity
  have aux (s : Finset ℕ) :
      (s.filter fun p => 3 ∣ f p).card ≤ padicValNat 3 (∏ p ∈ s, f p) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hp ih =>
      rw [prod_insert hp, padicValNat.mul (hf p) (prod_ne_zero_iff.mpr fun i _ => hf i)]
      by_cases h : 3 ∣ f p
      · have := one_le_padicValNat_of_dvd (hf p) h
        simp [filter_insert, h, hp]
        omega
      · simp [filter_insert, h]
        omega
  have h := aux n.primeFactors
  have e : ∏ p ∈ n.primeFactors, f p = 2 * n := prod_eq_two_mul hn
  rw [e, padicValNat.mul (by decide : 2 ≠ 0) hn.2.ne',
    padicValNat.eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2), zero_add] at h
  exact h

lemma reindex {M : Type} [CommMonoid M] (s : Finset ℕ)
    (e : Fin s.card ≃ ↥s) (f : ℕ → M) :
    ∏ i, f (e i) = ∏ p ∈ s, f p := by
  exact (Fintype.prod_equiv e _ (fun p => f p.val) (fun _ => rfl)).trans
    (Finset.prod_finset_coe f s)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R12.H2 := by
  rintro h1 ⟨b, hb⟩ ⟨c, hc⟩
  let S := fun k : ℕ => {x : Fin k → ℕ | (∀ i, 0 < x i) ∧ ∏ i, (fun z : ℕ => ((1 + z : ℕ) : ℚ) / z) (x i) = 2}
  let P := fun k : ℕ => fun x : Fin k → ℕ => ∏ i, x i
  have fin : (⋃ k ∈ Set.Iic (b + c), P k '' S k).Finite :=
    (Set.finite_Iic _).biUnion fun k _ => (h1 k).image (P k)
  apply fin.subset
  rintro n ⟨hn, h3, ha, _⟩
  have hcore : (Erdos1052.IsUnitaryPerfect n ∧ 3 ∣ n ∧ 6 ≤ padicValNat 2 n) := ⟨hn, h3, ha⟩
  have bound : n.primeFactors.card ≤ b + c := by
    have h := (count_contributors hn).trans (hb n hcore)
    have t := hc n hcore
    have eq := card_filter_add_card_filter_not
      (s := n.primeFactors) (fun p => 3 ∣ 1 + p ^ n.factorization p)
    omega
  let e : Fin n.primeFactors.card ≃ ↥n.primeFactors :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe n.primeFactors)).symm
  refine Set.mem_iUnion.mpr ⟨n.primeFactors.card, Set.mem_iUnion.mpr ⟨bound, ?_⟩⟩
  refine ⟨fun i => (e i).val ^ n.factorization (e i).val, ⟨?_, ?_⟩, ?_⟩
  · intro i
    exact pow_pos (Nat.prime_of_mem_primeFactors (e i).property).pos _
  · exact (reindex _ e (fun p => (fun z : ℕ => ((1 + z : ℕ) : ℚ) / z) (p ^ n.factorization p))).trans (prod_ratio_eq_two hn)
  · exact (reindex _ e (fun p => p ^ n.factorization p)).trans (prod_primeFactors_pow_self hn.2.ne')

end OMA.R_Erdos1052_erdos_1052_R12_H2_R1
