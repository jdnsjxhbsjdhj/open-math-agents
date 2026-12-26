import OMAReductions.R_oeis_a269740_R1

-- Reduction oeis-a269740.R1.H3.R1 of step oeis-a269740.R1.H3
-- Credit: @MonMothma1ABY

/-!
A finite sieve certificate for a prescribed consecutive prime gap.

Write X = 2^(3j) and t = 2^(j+1). S consists of n in [X,2X) such
that n and n+d have no prime factor below t. H1 asks that on arbitrarily
late blocks more than nine tenths of S survive the removal of every
pair with a t-rough interior value. For each endpoint, H2 and H3 bound
a sum over prime products with a rough shifted neighbour. Neither sum
tests simultaneous primality.

The strict inequality in H1 leaves room for the union bound. Each nonprime
endpoint of a sufficiently late pair in S is a product of two primes
at least t, since 2X+d is below t^3. The quantitative conclusion
in block_bound uses the actual counts, independent of these constants,
and credits the overlap of the two composite endpoint sets.
See also Erdős and Straus, Remarks on the differences between consecutive
primes (1980), p. 116 for the analogous removal of prime triples.
-/

namespace OMA.R_oeis_a269740_R1_H3_R1

open OMA.S_oeis_a269740 Finset
open scoped Classical

/-- Most rough pairs in infinitely many blocks have no rough interior value. -/
def H1 : Prop :=
  ∀ d : ℕ, 0 < d → Even d → ∀ J : ℕ, ∃ j : ℕ, J ≤ j ∧
    let X := 2 ^ (3 * j)
    let t := 2 ^ (j + 1)
    let S := (Ico X (2 * X)).filter fun n : ℕ => t ≤ n.minFac ∧ t ≤ (n + d).minFac
    9 * S.card < 10 * (S.filter fun n => ∀ i ∈ Ioo 0 d, (n + i).minFac < t).card

/-- Eventual upper estimate for the left endpoint product sum. -/
def H2 : Prop :=
  ∀ d : ℕ, 0 < d → Even d → ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
    let X := 2 ^ (3 * j)
    let t := 2 ^ (j + 1)
    let S := (Ico X (2 * X)).filter fun n : ℕ => t ≤ n.minFac ∧ t ≤ (n + d).minFac
    let L := Ico t (2 * X + d)
    20 * ((L ×ˢ L).filter fun z =>
      z.1 ≤ z.2 ∧ z.1.Prime ∧ z.2.Prime ∧ z.1 * z.2 ∈ S).card ≤ 9 * S.card

/-- Eventual upper estimate for the right endpoint product sum. -/
def H3 : Prop :=
  ∀ d : ℕ, 0 < d → Even d → ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
    let X := 2 ^ (3 * j)
    let t := 2 ^ (j + 1)
    let S := (Ico X (2 * X)).filter fun n : ℕ => t ≤ n.minFac ∧ t ≤ (n + d).minFac
    let L := Ico t (2 * X + d)
    20 * ((L ×ˢ L).filter fun z =>
      z.1 ≤ z.2 ∧ z.1.Prime ∧ z.2.Prime ∧ z.1 * z.2 ∈ S.image (· + d)).card ≤ 9 * S.card

-- Adapted from @VestigeClub and @bing2572770813-cell, retaining the lower cutoff and allowing squares.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b69a6153224807f9bb035a0d98b4e5058aa0dbe6/reductions/OeisA38771.conjecture2.R1.H1.R1.lean#L24-L51 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/84c226423ddd826af5e2628977771286bbab725e/reductions/oeis-a367182.R1.lean#L73-L111 (via LTS Wiki)
lemma rough_factor (n t : ℕ) (hn : 1 < n) (hs : n < t ^ 3) (hr : t ≤ n.minFac)
    (hc : ¬ n.Prime) : ∃ a b : ℕ, t ≤ a ∧ a ≤ b ∧ a.Prime ∧ b.Prime ∧ n = a*b := by
  have prime := Nat.minFac_prime (by omega : n ≠ 1)
  obtain ⟨b, eq⟩ := Nat.minFac_dvd n
  have divides : b ∣ n := ⟨n.minFac, eq.trans (Nat.mul_comm _ _)⟩
  have positive : 0 < b := by
    by_contra! bad
    rw [show b = 0 by omega, Nat.mul_zero] at eq
    omega
  have nonunit : b ≠ 1 := by
    intro hb
    have same : n = n.minFac := by simpa only [hb, Nat.mul_one] using eq
    exact hc (same.symm ▸ prime)
  have bprime : b.Prime := by
    by_contra bad
    have factor := Nat.minFac_le_of_dvd (Nat.minFac_prime nonunit).two_le
      ((Nat.minFac_dvd b).trans divides)
    have square := Nat.minFac_sq_le_self positive bad
    have bound : t^2 ≤ b := (Nat.pow_le_pow_left (hr.trans factor) 2).trans square
    apply hs.not_ge
    calc
      t^3 = t * t^2 := by ring
      _ ≤ n.minFac * b := Nat.mul_le_mul hr bound
      _ = n := eq.symm
  exact ⟨n.minFac, b, hr, Nat.minFac_le_of_dvd bprime.two_le divides, prime, bprime, eq⟩

lemma gaps_of_unbounded (d : ℕ) (hd : 0 < d)
    (h : ∀ B : ℕ, ∃ a : ℕ, B < a ∧ a.Prime ∧ (a+d).Prime ∧
      ∀ i : ℕ, 0 < i → i < d → ¬ (a+i).Prime) :
    Set.Infinite {n : ℕ | p (n + 1) - p n = d} := by
  intro hfin
  obtain ⟨M, hM⟩ := hfin.bddAbove
  obtain ⟨a, ha, hp, hq, hno⟩ := h (Nat.nth Nat.Prime M)
  let n := Nat.count Nat.Prime a
  have en : Nat.nth Nat.Prime n = a := Nat.nth_count hp
  have mono : StrictMono (Nat.nth Nat.Prime) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hMn : M < n := mono.lt_iff_lt.mp (en.symm ▸ ha)
  have hlo : a < Nat.nth Nat.Prime (n+1) := en ▸ mono (Nat.lt_succ_self n)
  have hnext : Nat.nth Nat.Prime (n+1) = a+d := by
    apply le_antisymm
    · by_contra! hlt
      have := Nat.le_nth_of_lt_nth_succ hlt hq
      omega
    · by_contra! hlt
      apply hno (Nat.nth Nat.Prime (n+1) - a) (by omega) (by omega)
      rw [Nat.add_sub_of_le hlo.le]
      exact Nat.prime_nth_prime _
  have hmem : n+1 ∈ {m : ℕ | p (m+1) - p m = d} := by
    change Nat.nth Nat.Prime (n+1) - Nat.nth Nat.Prime n = d
    rw [hnext, en, Nat.add_sub_cancel_left]
  exact (Nat.not_le_of_lt (Nat.lt_succ_of_lt hMn)) (hM hmem)

/-- Each composite in U is represented by a prime product counted on the right.
The order a ≤ b also permits prime squares. -/
lemma charge (U : Finset ℕ) (t M : ℕ)
    (hu : ∀ n ∈ U, 1 < n ∧ n < M ∧ n < t ^ 3 ∧ t ≤ n.minFac) :
    (U.filter fun n => ¬ n.Prime).card ≤
      (((Ico t M) ×ˢ (Ico t M)).filter fun z =>
        z.1 ≤ z.2 ∧ z.1.Prime ∧ z.2.Prime ∧ z.1 * z.2 ∈ U).card := by
  refine le_trans ?_ (card_image_le (f := fun z : ℕ × ℕ => z.1 * z.2))
  apply card_le_card
  intro n hn
  obtain ⟨hm, hc⟩ := mem_filter.mp hn
  obtain ⟨h1, hM, hs, hr⟩ := hu n hm
  obtain ⟨a, b, ha, hab, ap, bp, he⟩ := rough_factor n t h1 hs hr hc
  have haM := (Nat.le_mul_of_pos_right a bp.pos).trans_lt (he ▸ hM : a * b < M)
  have hbM := (Nat.le_mul_of_pos_left b ap.pos).trans_lt (he ▸ hM : a * b < M)
  refine mem_image.mpr ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_Ico.mpr ⟨ha, haM⟩, mem_Ico.mpr ⟨ha.trans hab, hbM⟩⟩,
    hab, ap, bp, ?_⟩, he.symm⟩
  exact he ▸ hm

/-- Keep the overlap term for pairs with both endpoints composite. -/
lemma block_bound (S : Finset ℕ) (d t M : ℕ)
    (ht : ∀ n ∈ S, t ≤ n ∧ 1 < n ∧ n + d < M ∧ n + d < t ^ 3 ∧
      t ≤ n.minFac ∧ t ≤ (n + d).minFac) :
    let L := Ico t M
    let F := fun U : Finset ℕ => (L ×ˢ L).filter fun z =>
      z.1 ≤ z.2 ∧ z.1.Prime ∧ z.2.Prime ∧ z.1 * z.2 ∈ U
    let I := S.filter fun n => ∀ i ∈ Ioo 0 d, (n + i).minFac < t
    let G := S.filter fun n => n.Prime ∧ (n + d).Prime ∧
      ∀ i ∈ Ioo 0 d, ¬ (n + i).Prime
    I.card + ((S.filter fun n => ¬ n.Prime) ∩ (S.filter fun n => ¬ (n + d).Prime)).card ≤
      (F S).card + (F (S.image (· + d))).card + G.card := by
  intro L F I G
  let A := S.filter fun n => ¬ n.Prime
  let B := S.filter fun n => ¬ (n + d).Prime
  have hA : A.card ≤ (F S).card := by
    apply charge
    intro n hn
    obtain ⟨_, h1, hM, hc, hr, _⟩ := ht n hn
    exact ⟨h1, by omega, by omega, hr⟩
  have hB : B.card ≤ (F (S.image (· + d))).card := by
    refine le_trans ?_ (charge (S.image (· + d)) t M ?_)
    · apply card_le_card_of_injOn (fun n => n + d)
      · intro n hn
        obtain ⟨hs, hc⟩ := mem_filter.mp hn
        exact mem_filter.mpr ⟨mem_image.mpr ⟨n, hs, rfl⟩, hc⟩
      · exact fun _ _ _ _ h => Nat.add_right_cancel h
    · intro a ha
      obtain ⟨n, hn, rfl⟩ := mem_image.mp ha
      obtain ⟨_, h1, hM, hc, _, hr⟩ := ht n hn
      exact ⟨by omega, hM, hc, hr⟩
  have cov : I ⊆ A ∪ B ∪ G := by
    intro n hn
    simp only [I, mem_filter] at hn
    obtain ⟨hs, hi⟩ := hn
    by_cases h : n.Prime
    · by_cases h' : (n + d).Prime
      · refine mem_union_right _ (mem_filter.mpr ⟨hs, h, h', ?_⟩)
        intro i hmem hprime
        have lo := (ht n hs).1
        have hsmall := hi i hmem
        rw [hprime.minFac_eq] at hsmall
        omega
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hs, h'⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hs, h⟩))
  have hu := (card_le_card cov).trans (card_union_le _ _)
  have eq := card_union_add_card_inter A B
  change I.card + (A ∩ B).card ≤ _
  omega

/- A sufficient route to H1. The sieve input is exactly the bound proved by
@GusEllerm in proofs/wp-de-polignac-s-conjecture.R2.H2.lean. Thus it
suffices for the rough pair count, divided by X/(3j+1)^3, to be
unbounded on every tail. The mass estimate remains open. -/
-- The triple sieve statement and the union bound over shifts are adapted from @zxcipo753.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/124fafd79b1d113b31a26191fd9f2384184c8f24/reductions/wp-de-polignac-s-conjecture.R2.lean#L28-L56 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/124fafd79b1d113b31a26191fd9f2384184c8f24/reductions/wp-de-polignac-s-conjecture.R2.lean#L75-L82 (via LTS Wiki)
lemma isolation_of_sieve
    (sieve : ∀ d : ℕ, 0 < d → Even d → ∃ C : ℝ, 0 ≤ C ∧
      ∀ i : ℕ, 0 < i → i < d → ∀ j : ℕ,
        ((((Ico (2 ^ j) (2 ^ (j + 1))).filter fun p : ℕ =>
          2 ^ (j / 10) ≤ p.minFac ∧ 2 ^ (j / 10) ≤ (p + i).minFac ∧
          2 ^ (j / 10) ≤ (p + d).minFac).card : ℝ) * ((j : ℝ) + 1) ^ 3) ≤ C * 2 ^ j)
    (mass : ∀ d : ℕ, 0 < d → Even d → ∀ (C : ℝ) (J : ℕ), ∃ j : ℕ, J ≤ j ∧
      let X := 2 ^ (3 * j)
      let t := 2 ^ (j + 1)
      let S := (Ico X (2 * X)).filter fun n : ℕ => t ≤ n.minFac ∧ t ≤ (n + d).minFac
      C * (X : ℝ) < (S.card : ℝ) * ((↑(3*j : ℕ) : ℝ) + 1)^3) : H1 := by
  intro d hd he J
  obtain ⟨C, _, upper⟩ := sieve d hd he
  obtain ⟨j, hj, lower⟩ := mass d hd he (10 * ((Ioo 0 d).card : ℝ) * C) J
  refine ⟨j, hj, ?_⟩
  let X : ℕ := 2 ^ (3 * j)
  let t : ℕ := 2 ^ (j + 1)
  let S := (Ico X (2 * X)).filter fun n : ℕ => t ≤ n.minFac ∧ t ≤ (n + d).minFac
  let good := fun n : ℕ => ∀ i ∈ Ioo 0 d, (n + i).minFac < t
  let bad := S.filter fun n => ¬ good n
  let T (i : ℕ) := (Ico (2 ^ (3*j)) (2 ^ (3*j + 1))).filter fun p : ℕ =>
    2 ^ (3*j / 10) ≤ p.minFac ∧ 2 ^ (3*j / 10) ≤ (p + i).minFac ∧
    2 ^ (3*j / 10) ≤ (p + d).minFac
  have ht : 2 ^ (3*j / 10) ≤ t := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have cover : bad ⊆ (Ioo 0 d).biUnion T := by
    intro p hp
    obtain ⟨hS, hng⟩ := mem_filter.mp hp
    obtain ⟨hX, h₀, h₁⟩ := mem_filter.mp hS
    change ¬ (∀ i ∈ Ioo 0 d, (p+i).minFac < t) at hng
    push Not at hng
    obtain ⟨i, hi, hmid⟩ := hng
    refine mem_biUnion.mpr ⟨i, hi, mem_filter.mpr
      ⟨?_, ht.trans h₀, ht.trans hmid, ht.trans h₁⟩⟩
    rw [pow_succ, Nat.mul_comm (2 ^ (3*j)) 2]
    exact hX
  have hcard : (bad.card : ℝ) ≤ ∑ i ∈ Ioo 0 d, ((T i).card : ℝ) := by
    exact_mod_cast (card_le_card cover).trans card_biUnion_le
  let W := ((↑(3*j : ℕ) : ℝ) + 1)^3
  have hcount : (bad.card : ℝ) * W ≤ ((Ioo 0 d).card : ℝ) * (C * 2 ^ (3*j)) := by
    apply le_trans (mul_le_mul_of_nonneg_right hcard (by unfold W; positivity))
    rw [sum_mul]
    simpa only [sum_const, nsmul_eq_mul] using
      (sum_le_sum (s := Ioo 0 d) fun i hi => upper i (mem_Ioo.mp hi).1 (mem_Ioo.mp hi).2 (3*j))
  have hbad : (10 : ℝ) * bad.card < S.card := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ W by unfold W; positivity)
    calc
      _ = 10 * ((bad.card : ℝ) * W) := mul_assoc _ _ _
      _ ≤ 10 * (((Ioo 0 d).card : ℝ) * (C * 2 ^ (3*j))) :=
        mul_le_mul_of_nonneg_left hcount (by norm_num)
      _ = 10 * ((Ioo 0 d).card : ℝ) * C * (X : ℝ) := by
        simp only [X, Nat.cast_pow, Nat.cast_ofNat]
        ring
      _ < _ := lower
  have hsmall : 10 * bad.card < S.card := by exact_mod_cast hbad
  have hpart : (S.filter good).card + bad.card = S.card := by
    simp only [bad, card_filter_add_card_filter_not]
  have heq : (S.filter fun n => ∀ i ∈ Ioo 0 d, (n+i).minFac < t) = S.filter good := by
    ext n
    simp only [mem_filter, good]
  change 9 * S.card < 10 * (S.filter fun n => ∀ i ∈ Ioo 0 d, (n+i).minFac < t).card
  rw [heq]
  omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a269740_R1.H3 := by
  intro iso left right d hd he
  obtain ⟨J, hleft⟩ := left d hd he
  obtain ⟨K, hright⟩ := right d hd he
  apply gaps_of_unbounded d hd
  intro B
  obtain ⟨j, hj, hI⟩ := iso d hd he (B + d + J + K + 1)
  have hA := hleft j (by omega)
  have hB := hright j (by omega)
  let X : ℕ := 2 ^ (3 * j)
  let t : ℕ := 2 ^ (j + 1)
  let S := (Ico X (2 * X)).filter fun n : ℕ => t ≤ n.minFac ∧ t ≤ (n + d).minFac
  have hx : 3 * j < X := Nat.lt_two_pow_self
  have ht : t ≤ X := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hc : t ^ 3 = X * 8 := by
    unfold t X
    rw [← pow_mul, show (j + 1) * 3 = 3 * j + 3 by omega, pow_add]
    norm_num
  have hb := block_bound S d t (2 * X + d) (by
    intro n hn
    obtain ⟨hm, hr⟩ := mem_filter.mp hn
    obtain ⟨hlo, hhi⟩ := mem_Ico.mp hm
    exact ⟨by omega, by omega, by omega, by omega, hr⟩)
  let G := S.filter fun n => n.Prime ∧ (n + d).Prime ∧
    ∀ i ∈ Ioo 0 d, ¬ (n + i).Prime
  have hg : 0 < G.card := by
    dsimp only at hI hA hB
    dsimp only [G, S, X, t] at hb ⊢
    omega
  obtain ⟨n, hn⟩ := card_pos.mp hg
  obtain ⟨hs, hp, hq, hi⟩ := mem_filter.mp hn
  have hlo : X ≤ n := (mem_Ico.mp (mem_filter.mp hs).1).1
  exact ⟨n, by omega, hp, hq, fun i h₁ h₂ => hi i (mem_Ioo.mpr ⟨h₁, h₂⟩)⟩

end OMA.R_oeis_a269740_R1_H3_R1
