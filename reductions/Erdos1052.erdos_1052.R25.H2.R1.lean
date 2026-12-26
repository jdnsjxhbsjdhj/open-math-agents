import OMAReductions.R_Erdos1052_erdos_1052_R25

namespace OMA.R_Erdos1052_erdos_1052_R25_H2_R1

open Finset

/-- Compactness at bounded support, obtained by taking the finite union of
the parent's finite_card_primeFactors sets and bounding the image under v₂. -/
def H1 : Prop :=
  ∀ K : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    n.primeFactors.card ≤ K → padicValNat 2 n ≤ A

/-- A relative upper bound on the valuation at 3. It may grow with the support. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ padicValNat 2 n →
    2 * n.factorization 3 ≤ n.primeFactors.card + C

/-- At most a third of the full prime powers, up to additive error,
are 1 modulo 3. This includes even exponents away from 3. -/
def H3 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ padicValNat 2 n →
    3 * (n.primeFactors.filter (fun p => p ^ n.factorization p % 3 = 1)).card ≤
      n.primeFactors.card + D

/-- Apart from 3 itself, each base either contributes to the residue-one
count or donates at least one factor of 3. -/
lemma support_bound (n : ℕ) :
    n.primeFactors.card ≤
      (n.primeFactors.filter (fun p => p ^ n.factorization p % 3 = 1)).card +
      (n.primeFactors.filter (fun p => 3 ∣ 1 + p ^ n.factorization p)).card + 1 := by
  let S := n.primeFactors.filter (fun p => p ^ n.factorization p % 3 = 1)
  let T := n.primeFactors.filter (fun p => 3 ∣ 1 + p ^ n.factorization p)
  have h3 : Nat.Prime 3 := by decide
  have sub : n.primeFactors ⊆ insert 3 (S ∪ T) := by
    intro p hp
    apply mem_insert.mpr
    by_cases hz : 3 ∣ p ^ n.factorization p
    · exact Or.inl (((Nat.prime_of_mem_primeFactors hp).eq_one_or_self_of_dvd 3
        (h3.dvd_of_dvd_pow hz)).resolve_left (by decide)).symm
    right
    apply mem_union.mpr
    rw [Nat.dvd_iff_mod_eq_zero] at hz
    by_cases he : p ^ n.factorization p % 3 = 1
    · exact Or.inl (mem_filter.mpr ⟨hp, he⟩)
    exact Or.inr (mem_filter.mpr ⟨hp, by omega⟩)
  exact (card_le_card sub).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right (card_union_le S T) 1))

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R25.H2 := by
  rintro compact ⟨C, hc⟩ ⟨D, hd⟩
  obtain ⟨A, ha⟩ := compact (3 * C + 2 * D + 6)
  refine ⟨A, ?_⟩
  intro n hn hv _ _ flow _
  apply ha n hn
  have hdon := (flow 3 (by decide) (by decide)).2.1
  have hval := hc n hn hv
  have hres := hd n hn hv
  have hcard := support_bound n
  omega

end OMA.R_Erdos1052_erdos_1052_R25_H2_R1
