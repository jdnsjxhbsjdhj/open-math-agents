import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R4

/-!
# Enumerating the residual prime support in the binary-divisible branch

The original squarefreeness, Graham window, valuation and closure conditions
are due to @lettucrisp and the contributors credited in the parent reduction.
For a sorted list of odd primes, the successor of its least element p is
coprime to every remaining prime: each other prime is at least p+2. The
successor must therefore divide the current right coefficient B. Cancelling
it replaces B by (B/(p+1))*p. Repeated division enumerates candidate supports
of every admissible cardinality and determines their exact terminal coefficient.

H1 gives soundness and completeness for the finite enumeration. H2 asks for
finiteness of exponents passing the specified computable test. The equivalence
below preserves every filter on the original residual support.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R4_H2_R1


private theorem products_of_nodup (xs : List ℕ) (nd : xs.Nodup) :
    (∏ p ∈ xs.toFinset, (1+p)) = (xs.map (fun p => 1+p)).prod ∧
    (∏ p ∈ xs.toFinset, p) = xs.prod := by
  refine ⟨List.prod_toFinset _ nd, ?_⟩
  simpa using (List.prod_toFinset (fun p : ℕ => p) nd)

private theorem detected_iff (search : ℕ → ℕ → ℕ → List (ℕ × List ℕ))
    (catalog : ∀ slots B lower C : ℕ, ∀ ps : List ℕ, 0 < B → 3 ≤ lower →
    ((C, ps) ∈ search slots B lower ↔
      ps.length ≤ slots ∧ (∀ p ∈ ps, p.Prime ∧ lower ≤ p) ∧
      ps.Pairwise (· < ·) ∧ C * (ps.map (fun p => 1 + p)).prod = B * ps.prod)) {slots B C F q : ℕ}
    (hB : 0 < B) (T : Finset ℕ) :
    (search slots B 3).any (fun x =>
      decide (x.1 = C ∧ x.2 ≠ [] ∧ F ∣ x.2.prod) &&
      x.2.all (fun p => decide (p ≠ q ∧ p ∉ T))) = true ↔
      ∃ S : Finset ℕ, 1 ≤ S.card ∧ S.card ≤ slots ∧
        (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ p ∉ T) ∧
        F ∣ ∏ p ∈ S, p ∧ C * (∏ p ∈ S, (1+p)) = B * ∏ p ∈ S, p := by
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true]
  constructor
  · rintro ⟨⟨b,xs⟩, mem, ⟨rfl, nonempty, divides⟩, outside⟩
    obtain ⟨size, prime, ordered, balance⟩ := (catalog _ _ _ _ xs hB (by decide)).mp mem
    have nd := ordered.imp Nat.ne_of_lt
    have card : xs.toFinset.card = xs.length := List.toFinset_card_of_nodup nd
    have positive : 0 < xs.length := List.length_pos_iff.mpr nonempty
    obtain ⟨hn, hd⟩ := products_of_nodup xs nd
    refine ⟨xs.toFinset, by omega, by omega, ?_, hd ▸ divides, ?_⟩
    · intro p hp
      have inXs := List.mem_toFinset.mp hp
      obtain ⟨hprime, low⟩ := prime p inXs
      exact ⟨hprime, by omega, outside p inXs⟩
    · rwa [hn, hd]
  · rintro ⟨S, pos, size, member, divides, balance⟩
    have length : S.sort.length = S.card := Finset.length_sort ..
    have nonempty : S.sort ≠ [] := by
      intro eqn
      rw [eqn] at length
      simp at length
      omega
    obtain ⟨hn, hd⟩ := products_of_nodup S.sort (S.sort_nodup (· ≤ ·))
    rw [Finset.sort_toFinset] at hn hd
    refine ⟨(C, S.sort), (catalog _ _ _ _ _ hB (by decide)).mpr ?_,
      ⟨rfl, nonempty, hd ▸ divides⟩, ?_⟩
    · refine ⟨by omega, ?_, S.sortedLT_sort.pairwise, ?_⟩
      · intro p hp
        have good := member p (by simpa using hp)
        have different := good.2.1
        have lower := good.1.two_le
        exact ⟨good.1, by omega⟩
      · rwa [← hn, ← hd]
    · intro p hp
      exact (member p (by simpa using hp)).2.2

/-- A search with the given executable recurrence enumerates exactly the balanced sorted prime supports. -/
def H1 : Prop :=
  ∃ search : ℕ → ℕ → ℕ → List (ℕ × List ℕ),
    (∀ B lower, search 0 B lower = [(B, [])]) ∧
    (∀ n B lower, search (n+1) B lower =
      (B, []) :: ((List.range' lower (B-lower)).filter
        (fun p => decide (p.Prime ∧ p+1 ∣ B))).flatMap
        (fun p => (search n (B/(p+1)*p) (p+1)).map (fun z => (z.1, p :: z.2)))) ∧
    (∀ slots B lower C : ℕ, ∀ ps : List ℕ, 0 < B → 3 ≤ lower →
    ((C, ps) ∈ search slots B lower ↔
      ps.length ≤ slots ∧ (∀ p ∈ ps, p.Prime ∧ lower ≤ p) ∧
      ps.Pairwise (· < ·) ∧ C * (ps.map (fun p => 1 + p)).prod = B * ps.prod))

/-- Finiteness of the binary exponents whose residual search passes the exact test. -/
def H2 : Prop :=
  ∀ search : ℕ → ℕ → ℕ → List (ℕ × List ℕ),
    (∀ B lower, search 0 B lower = [(B, [])]) →
    (∀ n B lower, search (n+1) B lower =
      (B, []) :: ((List.range' lower (B-lower)).filter
        (fun p => decide (p.Prime ∧ p+1 ∣ B))).flatMap
        (fun p => (search n (B/(p+1)*p) (p+1)).map (fun z => (z.1, p :: z.2)))) →
  ∀ q k k₀ j : ℕ, ∀ T : Finset ℕ, q.Prime → q ≠ 2 → 2 ≤ k → q ^ k ≠ 9 →
    q ^ k ∉ ({27, 81, 19321, 39601} : Finset ℕ) →
    T.Nonempty → (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q) →
    (ordCompl[2] (1 + q ^ k)).primeFactors.erase q ⊆ T →
    (∀ p ∈ T, (ordCompl[2] (1 + p)).primeFactors.erase q ⊆ T) →
    2 ≤ k₀ → 1 ≤ j → 2 ^ (k₀ - 1) < q ^ j →
    q ^ j * ((1 + q ^ k) * ∏ p ∈ T, (1 + p)) = 2 ^ k₀ * q ^ k * ∏ p ∈ T, p →
    Even (orderOf (2 : ZMod q)) →
    let d := orderOf (2 : ZMod q) / 2
    let v₀ := (2 ^ d + 1).factorization q
    let D₀ := ordCompl[q] (2 ^ d + 1)
    v₀ ≤ j → Squarefree D₀ → (∀ r ∈ T, ¬ r ∣ D₀) →
    (q : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1) ≤
      ((2048 : ℚ) / 2047) *
        (∏ m ∈ (({3, 7, 31, 127} : Finset ℕ).filter fun m => m ≠ q ∧ m ∉ T),
          (((m : ℚ) + 1) / ((m : ℚ) - 1))) *
        min (((q : ℚ) / ((q : ℚ) - 1)) ^ (j - v₀))
          (if q % 3 = 2 ∧ 5 ≤ q then (((2 * (q : ℚ)) / (2 * (q : ℚ) - 1)) ^ (j - v₀))
           else if q % 3 = 1 ∧ 7 ≤ q ∧ 2 ≤ j - v₀ then
             ((q : ℚ) / ((q : ℚ) - 1)) * ((4 * (q : ℚ)) / (4 * (q : ℚ) - 1)) *
               ((((min (32 * q - 1) (2 * q ^ 2 - 1) : ℕ) : ℚ) + 1) /
                 (((min (32 * q - 1) (2 * q ^ 2 - 1) : ℕ) : ℚ) - 1)) ^ (j - v₀ - 2)
           else ∏ t ∈ Finset.Icc 1 (j - v₀), ((q : ℚ) ^ t / ((q : ℚ) ^ t - 2))) →
    {a : ℕ | 5 ≤ a ∧ k₀ ≤ a ∧ q ∣ 2 ^ a + 1 ∧ (2 ^ a + 1).factorization q ≤ j ∧
      Squarefree (ordCompl[q] (2 ^ a + 1)) ∧ (∀ r ∈ T, ¬ r ∣ 2 ^ a + 1) ∧
      (search (a+1-k₀) (2^(a+1-k₀)*q^j) 3).any (fun x =>
      decide (x.1 = 2^a+1 ∧ x.2 ≠ [] ∧ ordCompl[q] (2^a+1) ∣ x.2.prod) &&
      x.2.all (fun p => decide (p ≠ q ∧ p ∉ T))) = true}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R4.H2 := by
  intro existsCatalog finite q k k₀ j T prime odd hk core outside occupied members forced closed
    hk₀ hj gap identity order
  dsimp only
  intro initial squarefree avoids weight
  obtain ⟨search, zero, step, catalog⟩ := existsCatalog
  have fin := finite search zero step q k k₀ j T prime odd hk core outside occupied members forced closed
    hk₀ hj gap identity order initial squarefree avoids weight
  apply fin.subset
  intro a ha
  obtain ⟨ha₅, ha₀, source, val, sf, disjoint, support⟩ := ha
  exact ⟨ha₅, ha₀, source, val, sf, disjoint,
    (detected_iff search catalog (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos prime.pos)) T).2 support⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R4_H2_R1
