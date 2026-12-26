import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R1

-- Credit: @kumagi
/-!
Erdős 1052, linear 19-supplier case of #48057.
Source: https://www.erdosproblems.com/1052
The fixed-support finiteness principle is classical. Here we give a direct
integer induction with an effective step. The graph argument uses the
unique source lemma from the ancestor reduction for the 19-core.

Let P consist of the simple odd primes. Draw p → q when p divides q+1.
Each vertex has at most one outgoing edge. Call the vertices with no
incoming edge leaves. Every layer of the graph can thus be covered
by the leaves and the image of the preceding layers.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R3

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2
  (prod_eq_two_mul_up factorization_eq_one_of_notMem unique_factor_of_simple_prime)

/-- Uniform count of the repeated odd primes. The sibling R2 has a
stronger numerical bound in its thick_fork_twenty lemma. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → 16 ∣ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    31 ∣ n → 223 ∣ n → ¬ 433 ∣ n → ¬ 607 ∣ n →
    (∀ u ∈ S, ¬ 7 ∣ 1+u^n.factorization u) →
    ∀ z ∈ S, 19 ∣ 1+z^n.factorization z → ¬ 19^2 ∣ 1+z^n.factorization z →
    z % 3 = 1 → Odd (n.factorization z) → ¬ 19 ∣ n.factorization z →
    (∃ r ∈ S, r ≠ z ∧ r % 3 = 2 ∧ Even (n.factorization r) ∧ r ∣ 2^padicValNat 2 n + 1) →
    z % 19 = 18 →
    S.card ≤ K

/-- For bounded repeated support, bound the number of simple odd primes
whose successor has no simple odd prime divisor. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → 16 ∣ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    31 ∣ n → 223 ∣ n → ¬ 433 ∣ n → ¬ 607 ∣ n →
    (∀ u ∈ S, ¬ 7 ∣ 1+u^n.factorization u) →
    ∀ z ∈ S, 19 ∣ 1+z^n.factorization z → ¬ 19^2 ∣ 1+z^n.factorization z →
    z % 3 = 1 → Odd (n.factorization z) → ¬ 19 ∣ n.factorization z →
    (∃ r ∈ S, r ≠ z ∧ r % 3 = 2 ∧ Even (n.factorization r) ∧ r ∣ 2^padicValNat 2 n + 1) →
    z % 19 = 18 →
    S.card ≤ K →
    let P := n.primeFactors \ insert 2 S
    (P.filter (fun q => ∀ p ∈ P, ¬ p ∣ 1+q)).card ≤ L

/-- Bounded height for the relation p divides q+1 on the simple odd primes. -/
def H3 : Prop :=
  ∀ K L : ℕ, ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → 16 ∣ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    31 ∣ n → 223 ∣ n → ¬ 433 ∣ n → ¬ 607 ∣ n →
    (∀ u ∈ S, ¬ 7 ∣ 1+u^n.factorization u) →
    ∀ z ∈ S, 19 ∣ 1+z^n.factorization z → ¬ 19^2 ∣ 1+z^n.factorization z →
    z % 3 = 1 → Odd (n.factorization z) → ¬ 19 ∣ n.factorization z →
    (∃ r ∈ S, r ≠ z ∧ r % 3 = 2 ∧ Even (n.factorization r) ∧ r ∣ 2^padicValNat 2 n + 1) →
    z % 19 = 18 →
    S.card ≤ K →
    let P := n.primeFactors \ insert 2 S
    (P.filter (fun q => ∀ p ∈ P, ¬ p ∣ 1+q)).card ≤ L →
    ∃ rank : ℕ → ℕ, (∀ q ∈ P, rank q < D) ∧
      ∀ p ∈ P, ∀ q ∈ P, p ∣ 1+q → rank p < rank q

/-- A union bound for the gap between the two products, with no division. -/
theorem product_gap (s : Finset ℕ) (x : ℕ → ℕ) (m : ℕ) (lo : ∀ i ∈ s, m ≤ x i) :
    m * (∏ i ∈ s, (1 + x i)) ≤ m * (∏ i ∈ s, x i) + s.card * (∏ i ∈ s, (1 + x i)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h := ih (fun i hi => lo i (mem_insert_of_mem hi))
    have hm := lo a (mem_insert_self a s)
    rw [prod_insert ha, prod_insert ha, card_insert_of_notMem ha]
    have aux := Nat.mul_le_mul_left (x a) h
    have aux' := Nat.mul_le_mul_right (∏ i ∈ s, (1 + x i)) hm
    linarith only [aux, aux', Nat.zero_le (s.card * ∏ i ∈ s, (1 + x i)),
      Nat.zero_le (∏ i ∈ s, (1 + x i))]

theorem min_component {s : Finset ℕ} {x : ℕ → ℕ} {a b m : ℕ}
    (hs : s.Nonempty) (pos : ∀ i ∈ s, 0 < x i) (ha : 0 < a)
    (bal : a * (∏ i ∈ s, (1 + x i)) = b * (∏ i ∈ s, x i))
    (lo : ∀ i ∈ s, m ≤ x i) : m ≤ s.card * b := by
  have lt : a < b := by
    have h := prod_lt_prod_of_nonempty pos (g := fun i => 1 + x i) (fun i _ => by omega) hs
    exact Nat.lt_of_mul_lt_mul_right ((Nat.mul_lt_mul_of_pos_left h ha).trans_eq bal)
  let P := ∏ i ∈ s, x i
  have hP : 0 < P := prod_pos pos
  have h := Nat.mul_le_mul_left a (product_gap s x m lo)
  have gap : m * (b * P) ≤ m * (a * P) + s.card * (b * P) := by
    unfold P
    rw [← bal]
    nlinarith
  have step := Nat.mul_le_mul_left m (Nat.mul_le_mul_right P (show a + 1 ≤ b by omega))
  apply Nat.le_of_mul_le_mul_right _ hP
  nlinarith

/-- Clearing the smallest component costs at most k·B² in the next
denominator bound. The induction works for arbitrary positive integers. -/
theorem bounded_product (k B : ℕ) :
    ∃ M : ℕ, ∀ (s : Finset ℕ) (x : ℕ → ℕ) (a b : ℕ), s.card ≤ k →
      (∀ i ∈ s, 0 < x i) → 0 < a → b ≤ B →
      a * (∏ i ∈ s, (1 + x i)) = b * (∏ i ∈ s, x i) → (∏ i ∈ s, x i) ≤ M := by
  induction k generalizing B with
  | zero =>
    refine ⟨1, fun s x a b hs _ _ _ _ => ?_⟩
    have h := card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
    simp [h]
  | succ k ih =>
    obtain ⟨M, hM⟩ := ih (B * ((k + 1) * B))
    refine ⟨max 1 (((k+1) * B) * M), fun s x a b hs pos ha hb bal => ?_⟩
    rcases s.eq_empty_or_nonempty with h | h
    · simp [h]
    obtain ⟨i, hi, lo⟩ := exists_min_image s x h
    have hx : x i ≤ (k+1)*B := (min_component h pos ha bal lo).trans (Nat.mul_le_mul hs hb)
    rw [← mul_prod_erase s x hi]
    refine le_max_of_le_right (Nat.mul_le_mul hx ?_)
    apply hM (s.erase i) x (a * (1+x i)) (b * x i)
    · rw [card_erase_of_mem hi]; omega
    · exact fun j hj => pos j (mem_erase.mp hj).2
    · positivity
    · exact Nat.mul_le_mul hb hx
    · rw [mul_assoc, mul_assoc b, mul_prod_erase s x hi]
      rw [← mul_prod_erase s (fun j => 1 + x j) hi] at bal
      exact bal

theorem unitary_bound (k : ℕ) :
    ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≤ k →
      padicValNat 2 n ≤ M := by
  obtain ⟨M, hM⟩ := bounded_product k 2
  refine ⟨M, fun n hn hc => ?_⟩
  have hprod : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n := Nat.prod_factorization_pow_eq_self hn.2.ne'
  have h : n ≤ M := by
    rw [← hprod]
    refine hM n.primeFactors (fun p => p ^ n.factorization p) 1 2 hc ?_ (by decide) le_rfl ?_
    · exact fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
    · rw [one_mul, prod_eq_two_mul_up hn, hprod]
  exact (show padicValNat 2 n < 2 ^ padicValNat 2 n from Nat.lt_two_pow_self).le.trans
    ((Nat.le_of_dvd hn.2 pow_padicValNat_dvd).trans h)

/-- Outdegree at most one suffices. There is no bound on indegrees here. -/
theorem layer_count (P : Finset ℕ) (f rank : ℕ → ℕ)
    (edge : ∀ p ∈ P, ∀ q ∈ P, p ∣ 1+q → f p = q)
    (inc : ∀ p ∈ P, ∀ q ∈ P, p ∣ 1+q → rank p < rank q)
    (D : ℕ) (top : ∀ q ∈ P, rank q < D) :
    P.card ≤ D * (P.filter (fun q => ∀ p ∈ P, ¬ p ∣ 1+q)).card := by
  let L := P.filter (fun q => ∀ p ∈ P, ¬ p ∣ 1+q)
  let U (j : ℕ) := P.filter (fun q => rank q < j)
  have layers (j : ℕ) : (U j).card ≤ j * L.card := by
    induction j with
    | zero => simp [U]
    | succ j ih =>
      have sub : U (j+1) ⊆ L ∪ (U j).image f := by
        intro q hq
        obtain ⟨hP, hr⟩ := mem_filter.mp hq
        by_cases h : ∀ p ∈ P, ¬ p ∣ 1+q
        · exact mem_union_left _ (mem_filter.mpr ⟨hP, h⟩)
        push Not at h
        obtain ⟨p, hp, hd⟩ := h
        have lt := inc p hp q hP hd
        exact mem_union_right _ (mem_image.mpr
          ⟨p, mem_filter.mpr ⟨hp, by omega⟩, edge p hp q hP hd⟩)
      apply (card_le_card sub).trans
      apply (card_union_le _ _).trans
      rw [Nat.succ_mul, add_comm L.card]
      exact Nat.add_le_add_right (card_image_le.trans ih) _
  have h : U D = P := filter_true_of_mem top
  simpa only [h] using layers D

theorem simple_source {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) :
    let P := n.primeFactors \ insert 2 S
    ∃ f : ℕ → ℕ, ∀ p ∈ P, ∀ q ∈ P, p ∣ 1+q → f p = q := by
  intro P
  have simple (p : ℕ) (hp : p ∈ P) :
      p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p = 1 := by
    obtain ⟨hm, hout⟩ := mem_sdiff.mp hp
    simp only [mem_insert, not_or] at hout
    exact ⟨hm, hout.1, factorization_eq_one_of_notMem hn.2 hS (Nat.prime_of_mem_primeFactors hm)
      hout.1 (Nat.dvd_of_mem_primeFactors hm) hout.2⟩
  have choose_source (p : ℕ) : ∃ r : ℕ, ∀ q ∈ P, p ∈ P → p ∣ 1+q → r = q := by
    by_cases hp : p ∈ P
    · obtain ⟨hm, h2, he⟩ := simple p hp
      obtain ⟨r, _, _, hu⟩ := unique_factor_of_simple_prime hn (Nat.prime_of_mem_primeFactors hm) h2 he
      refine ⟨r, fun q hq _ hd => ?_⟩
      obtain ⟨hq', _, hqe⟩ := simple q hq
      by_contra hne
      apply hu q (mem_erase.mpr ⟨Ne.symm hne, hq'⟩)
      rwa [hqe, pow_one]
    · exact ⟨0, fun _ _ h => (hp h).elim⟩
  choose f hf using choose_source
  exact ⟨f, fun p hp q hq => hf p q hq hp⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R1.H1 := by
  rintro ⟨K, hK⟩ h₂ h₃
  obtain ⟨L, hL⟩ := h₂ K
  obtain ⟨D, hD⟩ := h₃ K L
  obtain ⟨M, bound⟩ := unitary_bound (D * L + (K + 1))
  refine ⟨M, ?_⟩
  intro n hn ns S hS large prod ha div16 h3 h5 h7 h19 no13 res h31 h223 no433 no607 no7
    z hz source once mod3 odd exp19 other mod19
  have sk := hK n hn ns S hS large prod ha div16 h3 h5 h7 h19 no13 res h31 h223 no433 no607 no7
    z hz source once mod3 odd exp19 other mod19
  have sl := hL n hn ns S hS large prod ha div16 h3 h5 h7 h19 no13 res h31 h223 no433 no607 no7
    z hz source once mod3 odd exp19 other mod19 sk
  obtain ⟨rank, top, inc⟩ := hD n hn ns S hS large prod ha div16 h3 h5 h7 h19 no13 res h31 h223 no433 no607 no7
    z hz source once mod3 odd exp19 other mod19 sk sl
  obtain ⟨f, edge⟩ := simple_source hn hS
  let P := n.primeFactors \ insert 2 S
  have pc : P.card ≤ D * L :=
    (layer_count P f rank edge inc D top).trans (Nat.mul_le_mul_left _ sl)
  have sub : n.primeFactors ⊆ P ∪ insert 2 S := by
    intro p hp
    by_cases h : p ∈ insert 2 S
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hp, h⟩)
  exact bound n hn ((card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add pc ((card_insert_le 2 S).trans (Nat.add_le_add_right sk 1)))))


end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R3
