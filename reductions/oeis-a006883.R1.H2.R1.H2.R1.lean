import OMAReductions.R_oeis_a006883_R1_H2_R1

/-!
Credit: @ihor-sokoliuk. A finite sieve for the upper density of
long-period decimal primes. Only the joint natural densities for fixed
nonempty finite families of exclusions are needed.
-/

namespace OMA.R_oeis_a006883_R1_H2_R1_H2_R1

open OMA.S_oeis_a006883 Filter Finset
open scoped Topology Classical

/-- Each fixed nonempty intersection of the excluded prime sets has
the expected relative natural density. No uniformity in T is required. -/
def H1 : Prop :=
  ∀ T : Finset Nat.Primes, T.Nonempty →
    Tendsto (fun n : ℕ =>
      let P := (range (n+1)).filter Nat.Prime
      ((P.filter (fun p => ∀ q ∈ T, (q : ℕ) ∣ p-1 ∧
        (10 : ZMod p)^((p-1)/(q : ℕ)) = 1)).card : ℝ) / P.card)
      atTop (𝓝 (∏ q ∈ T, 1 / (((q : ℕ) : ℝ) * (((q : ℕ) : ℝ) - 1))))

/-- Convergence of the product indexed by finite subsets of the primes. -/
def H2 : Prop :=
  Multipliable (fun q : Nat.Primes => 1 - 1 / (((q : ℕ) : ℝ) * (((q : ℕ) : ℝ) - 1)))

lemma expand {ι : Type*} (S : Finset ι) (w : ι → ℝ) :
    (∏ q ∈ S, (1 - w q)) =
      ∑ T ∈ S.powerset, (-1 : ℝ)^T.card * ∏ q ∈ T, w q := by
  simpa using prod_sub (fun _ => (1 : ℝ)) w S

lemma intersection_indicator {ι : Type*} (S : Finset ι) (B : ι → Prop) [DecidablePred B] :
    (∏ q ∈ S, if B q then (1 : ℝ) else 0) = if ∀ q ∈ S, B q then 1 else 0 := by
  by_cases h : ∀ q ∈ S, B q
  · rw [if_pos h]
    exact prod_eq_one (fun q hq => if_pos (h q hq))
  · rw [if_neg h]
    push Not at h
    obtain ⟨q, hq, bad⟩ := h
    exact prod_eq_zero hq (if_neg bad)

/-- Inclusion-exclusion for relative frequencies in any finite population,
also valid for an empty population with Lean's convention for division by 0. -/
lemma sieve {ι α : Type*} (P : Finset α) (S : Finset ι) (B : α → ι → Prop) [∀ p, DecidablePred (B p)] :
    ((P.filter (fun p => ∀ q ∈ S, ¬B p q)).card : ℝ) / P.card =
      ∑ T ∈ S.powerset, (-1 : ℝ)^T.card *
        (((P.filter (fun p => ∀ q ∈ T, B p q)).card : ℝ) / P.card) := by
  have pointwise (p : α) :
      (if ∀ q ∈ S, ¬B p q then (1 : ℝ) else 0) =
      ∑ T ∈ S.powerset, (-1 : ℝ)^T.card * (if ∀ q ∈ T, B p q then (1 : ℝ) else 0) := by
    rw [← intersection_indicator S (fun q => ¬B p q)]
    have flip (q) : (if ¬B p q then (1 : ℝ) else 0) =
        1 - (if B p q then 1 else 0) := by by_cases h : B p q <;> simp [h]
    simp_rw [flip, expand, intersection_indicator]
  have count (Q : α → Prop) [DecidablePred Q] :
      (∑ p ∈ P, if Q p then (1 : ℝ) else 0) = (P.filter Q).card := by
    rw [← sum_filter]
    simp
  rw [← count (fun p => ∀ q ∈ S, ¬B p q), sum_congr rfl (fun p _ => pointwise p), sum_comm, sum_div]
  refine sum_congr rfl fun T _ => ?_
  rw [← mul_sum, count, mul_div_assoc]

lemma avoids {p : ℕ} (hp : LongPeriodPrime p) (q : Nat.Primes) :
    ¬((q : ℕ) ∣ p-1 ∧ (10 : ZMod p)^((p-1)/(q : ℕ)) = 1) := by
  rintro ⟨dvd, pow⟩
  have pos : 0 < p-1 := Nat.sub_pos_of_lt hp.1.one_lt
  have lo := Nat.le_of_dvd pos dvd
  have hi : 1 < (q : ℕ) := q.property.one_lt
  rcases hp.2 with rfl | ⟨_, ho⟩
  · omega
  · have sub := orderOf_dvd_of_pow_eq_one pow
    rw [ho] at sub
    exact (Nat.div_lt_self pos hi).not_ge (Nat.le_of_dvd (Nat.div_pos lo q.property.pos) sub)

lemma finite_density (joint : H1) (S : Finset Nat.Primes) :
    Tendsto (fun n : ℕ =>
      let P := (range (n+1)).filter Nat.Prime
      ((P.filter (fun p => ∀ q ∈ S, ¬((q : ℕ) ∣ p-1 ∧
        (10 : ZMod p)^((p-1)/(q : ℕ)) = 1))).card : ℝ) / P.card) atTop
      (𝓝 (∏ q ∈ S, (1 - 1 / (((q : ℕ) : ℝ) * (((q : ℕ) : ℝ) - 1))))) := by
  let B := fun (p : ℕ) (q : Nat.Primes) =>
    (q : ℕ) ∣ p-1 ∧ (10 : ZMod p)^((p-1)/(q : ℕ)) = 1
  let P := fun n : ℕ => (range (n+1)).filter Nat.Prime
  let w := fun q : Nat.Primes => 1 / (((q : ℕ) : ℝ) * (((q : ℕ) : ℝ) - 1))
  have incl (T : Finset Nat.Primes) :
      Tendsto (fun n =>
        (((P n).filter (fun p => ∀ q ∈ T, B p q)).card : ℝ) / (P n).card)
        atTop (𝓝 (∏ q ∈ T, w q)) := by
    rcases T.eq_empty_or_nonempty with rfl | ne
    · rw [prod_empty]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop 2] with n hn
      have pos : 0 < (P n).card :=
        card_pos.mpr ⟨2, mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.prime_two⟩⟩
      simp [pos.ne']
    · exact joint T ne
  change Tendsto (fun n =>
      (((P n).filter (fun p => ∀ q ∈ S, ¬B p q)).card : ℝ) / (P n).card)
    atTop (𝓝 (∏ q ∈ S, (1-w q)))
  rw [expand]
  refine (tendsto_finsetSum S.powerset (fun T _ => (incl T).const_mul ((-1 : ℝ)^T.card))).congr' ?_
  exact Eventually.of_forall fun n => (sieve (P n) S B).symm

/-- The full decimal-period proportion has the eventual upper bound,
even in the absence of a limiting proportion. -/
lemma eventually_below (joint : H1) (conv : H2) {y : ℝ}
    (hy : (∏' q : Nat.Primes, (1 - 1 / (((q : ℕ) : ℝ) * (((q : ℕ) : ℝ) - 1)))) < y) :
    ∀ᶠ n in atTop, primeProportion n < y := by
  have limit : Tendsto (fun S : Finset Nat.Primes =>
      ∏ q ∈ S, (1 - 1 / (((q : ℕ) : ℝ) * (((q : ℕ) : ℝ) - 1)))) atTop
      (𝓝 (∏' q : Nat.Primes, (1 - 1 / (((q : ℕ) : ℝ) * (((q : ℕ) : ℝ) - 1))))) :=
    Multipliable.hasProd conv
  obtain ⟨S, hS⟩ := (limit.eventually (gt_mem_nhds hy)).exists
  filter_upwards [(finite_density joint S).eventually (gt_mem_nhds hS)] with n hn
  apply lt_of_le_of_lt _ hn
  unfold primeProportion
  dsimp only
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p hp
  obtain ⟨mem, good⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem, good.1⟩, fun q _ => avoids good q⟩

lemma split_le (n : ℕ) :
    let s := range (n+1)
    ((s.filter (fun p => LongPeriodPrime p ∧
      (p = 2 ∨ p % 40 ∈ ([7, 11, 17, 19] : List ℕ)))).card : ℝ) /
      ((s.filter Nat.Prime).card : ℝ) +
    ((s.filter (fun p => LongPeriodPrime p ∧
      p % 40 ∈ ([21, 23, 29, 33] : List ℕ))).card : ℝ) /
      ((s.filter Nat.Prime).card : ℝ) ≤ primeProportion n := by
  intro s
  let A := s.filter (fun p => LongPeriodPrime p ∧
    (p = 2 ∨ p % 40 ∈ ([7, 11, 17, 19] : List ℕ)))
  let B := s.filter (fun p => LongPeriodPrime p ∧
    p % 40 ∈ ([21, 23, 29, 33] : List ℕ))
  have sep : Disjoint A B := by
    apply disjoint_left.mpr
    intro p ha hb
    have left := (mem_filter.mp ha).2.2
    have right := (mem_filter.mp hb).2.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at left right
    omega
  have sub : A ∪ B ⊆ s.filter LongPeriodPrime := by
    intro p hp
    rcases mem_union.mp hp with h | h
    · exact mem_filter.mpr ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.1⟩
    · exact mem_filter.mpr ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.1⟩
  have c := card_le_card sub
  rw [card_union_of_disjoint sep] at c
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast c) (by positivity)

theorem main : H1 → H2 → OMA.R_oeis_a006883_R1_H2_R1.H2 := by
  intro joint conv x hx
  by_contra! large
  obtain ⟨y, low, high⟩ := exists_between large
  obtain ⟨n, hn, hn'⟩ :=
    ((eventually_below joint conv low).and (hx.eventually (lt_mem_nhds high))).exists
  exact (lt_of_le_of_lt (split_le n) hn).not_ge hn'.le

end OMA.R_oeis_a006883_R1_H2_R1_H2_R1
