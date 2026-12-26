import OMAReductions.R_oeis_a329423_R2_H3_R1

-- Reduction oeis-a329423.R2.H3.R1.H2.R1
-- Credit: @AvPrince26
-- Source: https://oeis.org/A329423
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/372701
-- The interval in the target must work at every sufficiently large time.
-- Small mean variation alone could allow a moving exceptional shift.
-- Cover the late normalized boundary functions by M representative times
-- at precision 1/(4K), with M independent of the number R of shifts.
-- A separate sum estimate then keeps all M sets of exceptions from
-- hitting every possible starting point of a W-term interval.

namespace OMA.R_oeis_a329423_R2_H3_R1_H2_R1

open OMA.S_oeis_a329423 Finset

/-- At each precision, a bounded number of late samples covers each finite
    restriction of the normalized boundary functions. The samples themselves
    may depend on the restriction and the requested starting time. -/
def H1 : Prop :=
  ∀ x l : ℕ → ℕ, x 0 = 1 → l 0 = 1 →
    (∀ i, x (i+1) = nextPosition (x i) (l i)) →
    (∀ i, greedyChoice x l (i+1)) → (∀ a : ℕ, 0 < a → ∃ i, x i = a) →
    let V := fun n : ℕ => (range n).image x
    let B := fun n d : ℕ => (V n \ (V n).image (fun z => z+d)).card
    ∀ A : ℕ, 0 < A → ∃ M : ℕ, 0 < M ∧ ∀ R N : ℕ,
      ∃ (T : Finset ℕ) (N' : ℕ), T.card ≤ M ∧ (∀ t ∈ T, N ≤ t) ∧
        ∀ n : ℕ, N' ≤ n → ∃ t ∈ T, ∀ d : ℕ, d ≤ R →
          A*B n d*t ≤ A*B t d*n + n*t ∧ A*B t d*n ≤ A*B n d*t + n*t

/-- The average positive variation can be made arbitrarily small
    on long initial ranges of shifts, uniformly at sufficiently late times. -/
def H2 : Prop :=
  ∀ x l : ℕ → ℕ, x 0 = 1 → l 0 = 1 →
    (∀ i, x (i+1) = nextPosition (x i) (l i)) →
    (∀ i, greedyChoice x l (i+1)) → (∀ a : ℕ, 0 < a → ∃ i, x i = a) →
    let V := fun n : ℕ => (range n).image x
    let B := fun n d : ℕ => (V n \ (V n).image (fun z => z+d)).card
    ∀ A : ℕ, 0 < A → ∃ R N : ℕ, A ≤ R ∧ ∀ n : ℕ, N ≤ n →
      A * (∑ d ∈ range R, (B n (d+1) - B n d)) < R*n

lemma transfer {a b c d n t K : ℕ} (ht : 0 < t)
    (hi : 4*K*b*t ≤ 4*K*d*n + n*t) (lo : 4*K*c*n ≤ 4*K*a*t + n*t)
    (good : 2*K*d ≤ 2*K*c + t) : K*b ≤ K*a + n := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 4*t by omega)
  calc
    _ = 4*K*b*t := by ring
    _ ≤ 4*K*d*n + n*t := hi
    _ = (2*K*d)*(2*n) + n*t := by ring
    _ ≤ (2*K*c + t)*(2*n) + n*t :=
      Nat.add_le_add_right (Nat.mul_le_mul_right (2*n) good) _
    _ = 4*K*c*n + 3*(n*t) := by ring
    _ ≤ 4*K*a*t + n*t + 3*(n*t) := Nat.add_le_add_right lo _
    _ = _ := by ring

lemma few_bad (B : ℕ → ℕ) {K M W R t : ℕ} (ht : 0 < t)
    (s : (2*M*W*(2*K))*(∑ d ∈ range R, (B (d+1)-B d)) < R*t) :
    2*M*W*((range R).filter fun d => 2*K*B d + t < 2*K*B (d+1)).card < R := by
  let bad := (range R).filter fun d => 2*K*B d + t < 2*K*B (d+1)
  have count : bad.card*t ≤ 2*K*(∑ d ∈ range R, (B (d+1)-B d)) := by
    calc
      _ = ∑ _d ∈ bad, t := by simp
      _ ≤ ∑ d ∈ bad, 2*K*(B (d+1)-B d) := by
        apply Finset.sum_le_sum
        intro d hd
        have h : 2*K*B d + t < 2*K*B (d+1) := (Finset.mem_filter.mp hd).2
        rw [Nat.mul_sub]
        omega
      _ ≤ ∑ d ∈ range R, 2*K*(B (d+1)-B d) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => Nat.zero_le _)
      _ = _ := by rw [Finset.mul_sum]
  have bound : 2*M*W*bad.card*t < R*t := by
    rw [Nat.mul_assoc (2*M*W) bad.card]
    rw [Nat.mul_assoc (2*M*W) (2*K)] at s
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ count) s
  exact (Nat.mul_lt_mul_right ht).mp bound

lemma avoid {T : Finset ℕ} (bad : ℕ → Finset ℕ) {M W R : ℕ} (tm : T.card ≤ M)
    (small : ∀ t ∈ T, 2*M*W*(bad t).card < R) (big : 2*W ≤ R) (pos : 0 < W) :
    ∃ b : ℕ, b+W ≤ R ∧ ∀ t ∈ T, ∀ d ∈ bad t, ¬ (b ≤ d ∧ d < b+W) := by
  rcases T.eq_empty_or_nonempty with hT | hT
  · exact ⟨1, by omega, by simp [hT]⟩
  have hm : 0 < M := (card_pos.mpr hT).trans_le tm
  let F : ℕ → Finset ℕ := fun t =>
    ((bad t) ×ˢ range W).image (fun z => z.1 - z.2)
  have cost (t : ℕ) (ht : t ∈ T) : 2*M*(F t).card ≤ R := by
    calc
      _ ≤ 2*M*((bad t) ×ˢ range W).card := Nat.mul_le_mul_left _ card_image_le
      _ = 2*M*W*(bad t).card := by rw [card_product, card_range]; ring
      _ ≤ R := (small t ht).le
  have count (S : Finset ℕ) : S ⊆ T → 2*M*(S.biUnion F).card ≤ S.card*R := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert t S ht ih =>
      intro sub
      rw [biUnion_insert, card_insert_of_notMem ht, Nat.add_mul S.card 1 R,
          Nat.one_mul R, Nat.add_comm _ R]
      refine (Nat.mul_le_mul_left _ (card_union_le _ _)).trans ?_
      rw [Nat.mul_add]
      exact Nat.add_le_add (cost t (sub (mem_insert_self _ _)))
        (ih fun _ hs => sub (mem_insert_of_mem hs))
  have half : 2*(T.biUnion F).card ≤ R := by
    refine Nat.le_of_mul_le_mul_right ?_ hm
    rw [show 2*(T.biUnion F).card*M = 2*M*(T.biUnion F).card by ring, Nat.mul_comm R M]
    exact (count T (fun _ h => h)).trans (Nat.mul_le_mul_right R tm)
  have gap : (T.biUnion F).card < (range (R-W+1)).card := by
    rw [card_range]
    omega
  obtain ⟨b, hb, free⟩ := exists_mem_notMem_of_card_lt_card gap
  have hb' := mem_range.mp hb
  refine ⟨b, by omega, ?_⟩
  intro t ht d hd h
  apply free
  refine mem_biUnion.mpr ⟨t, ht, ?_⟩
  refine mem_image.mpr ⟨(d, d-b), mem_product.mpr ⟨hd, mem_range.mpr ?_⟩, ?_⟩
  · change d-b < W
    omega
  · change d-(d-b) = b
    omega

-- This selection step applies to any family of natural-valued functions.
lemma selection (B : ℕ → ℕ → ℕ)
    (profiles : ∀ A : ℕ, 0 < A → ∃ M : ℕ, 0 < M ∧ ∀ R N : ℕ,
      ∃ (T : Finset ℕ) (N' : ℕ), T.card ≤ M ∧ (∀ t ∈ T, N ≤ t) ∧
        ∀ n : ℕ, N' ≤ n → ∃ t ∈ T, ∀ d : ℕ, d ≤ R →
          A*B n d*t ≤ A*B t d*n + n*t ∧ A*B t d*n ≤ A*B n d*t + n*t)
    (variation : ∀ A : ℕ, 0 < A → ∃ R N : ℕ, A ≤ R ∧ ∀ n : ℕ, N ≤ n →
      A * (∑ d ∈ range R, (B n (d+1) - B n d)) < R*n)
    (K W : ℕ) (hk : 0 < K) (hw : 0 < W) :
    ∃ b N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ d : ℕ, b ≤ d → d < b+W → K*B n (d+1) ≤ K*B n d + n := by
  obtain ⟨M,hm,atlas⟩ := profiles (4*K) (by omega)
  have size : 2*W ≤ 2*M*W*(2*K) := by
    calc
      _ = 2*1*W*1 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right W
        (Nat.mul_le_mul_left 2 hm)) (by omega)
  obtain ⟨R,N,hr,vary⟩ := variation (2*M*W*(2*K)) (by omega)
  obtain ⟨T,N',tm,late,cover⟩ := atlas R (N+1)
  let bad (t : ℕ) := (range R).filter fun d => 2*K*B t d + t < 2*K*B t (d+1)
  have small (t : ℕ) (ht : t ∈ T) : 2*M*W*(bad t).card < R := by
    have := late t ht
    exact few_bad (B t) (by omega) (vary t (by omega))
  obtain ⟨b,hb,miss⟩ := avoid bad tm small (size.trans hr) hw
  refine ⟨b,N',?_⟩
  intro n hn d lo hi
  obtain ⟨t,ht,close⟩ := cover n hn
  have good : 2*K*B t (d+1) ≤ 2*K*B t d + t := by
    by_contra! h
    exact miss t ht d (mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩) ⟨lo,hi⟩
  have := late t ht
  exact transfer (by omega : 0 < t) (close (d+1) (by omega)).1
    (close d (by omega)).2 good

theorem main : H1 → H2 → OMA.R_oeis_a329423_R2_H3_R1.H2 := by
  intro profiles variation x l x0 l0 step rule visit K W hk hw
  let V := fun n : ℕ => (range n).image x
  let B := fun n d : ℕ => (V n \ (V n).image (fun z => z+d)).card
  exact selection B (profiles x l x0 l0 step rule visit)
    (variation x l x0 l0 step rule visit) K W hk hw

end OMA.R_oeis_a329423_R2_H3_R1_H2_R1
