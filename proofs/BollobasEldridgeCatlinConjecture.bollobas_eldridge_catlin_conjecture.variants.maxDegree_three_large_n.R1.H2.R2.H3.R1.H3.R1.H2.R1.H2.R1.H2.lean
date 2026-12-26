import OMAReductions.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H3_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Host decomposition: a regular partition of the graph outside the independent set `A`, together with
a triangle factor of the cluster graph.

* Linear programming duality (separation of a compact convex set) gives a fractional triangle factor.
  By the theorem of Caratheodory its support has at most one more triangle than there are clusters.
* The regularity lemma, after deletion of clusters that lose too many edges, gives a cluster graph
  with minimum degree near two thirds and no large sparse set.
* Every cluster is cut into `q` slices. The integral part of `q` times the fractional factor is a
  triangle factor of the graph of slices. Atypical vertices are then removed.
-/

namespace OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H3_R1_H3_R1_H2_R1_H2_R1_H2

/-- Lower bound for a sum from lower bounds on parts. -/
theorem sum_lb {ι : Type} [DecidableEq ι] (y : ι → ℝ) (S A : Finset ι) (hA : A ⊆ S) (p q : ℝ)
    (h1 : ∀ i ∈ A, p ≤ y i) (h2 : ∀ i ∈ S, i ∉ A → q ≤ y i) :
    p * A.card + q * (S.card - A.card : ℝ) ≤ ∑ i ∈ S, y i := by
  rw [← Finset.sum_sdiff hA]
  have a := Finset.card_nsmul_le_sum A y p h1
  have b := Finset.card_nsmul_le_sum (S \ A) y q fun i hi =>
    h2 i (Finset.mem_sdiff.1 hi).1 (Finset.mem_sdiff.1 hi).2
  have c : ((S \ A).card : ℝ) + A.card = S.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hA
  rw [nsmul_eq_mul] at a b
  have d : ((S \ A).card : ℝ) = S.card - A.card := by linarith
  rw [d] at b
  linarith

set_option maxHeartbeats 1000000 in
/-- Dual form of the fractional triangle factor, scaled so that the minimum is `-1`. -/
theorem dual1 {ι : Type} [Fintype ι] [DecidableEq ι] (R : SimpleGraph ι) [DecidableRel R.Adj]
    (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1 / 3000)
    (hd : ∀ i, (2 / 3 - a) * (Fintype.card ι : ℝ) ≤ (Finset.univ.filter fun j => R.Adj i j).card)
    (hx : ∀ S : Finset ι, (1 / 3 - 100 * a) * (Fintype.card ι : ℝ) ≤ S.card →
      ∃ i ∈ S, ∃ j ∈ S, R.Adj i j)
    (y : ι → ℝ) (hy : ∀ i j k, R.Adj i j → R.Adj j k → R.Adj i k → 0 ≤ y i + y j + y k)
    (x : ι) (hx1 : y x = -1) (hmin : ∀ i, -1 ≤ y i) : 0 ≤ ∑ i, y i := by
  classical
  by_contra hneg
  push Not at hneg
  have hK1 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨x⟩
  have huniv : ((Finset.univ : Finset ι).card : ℝ) = Fintype.card ι := by rw [Finset.card_univ]
  generalize hKdef : (Fintype.card ι : ℝ) = K at *
  have haK : 0 < a * K := by positivity
  have haK' : a * K ≤ 1 / 3000 * K := mul_le_mul_of_nonneg_right ha' hK1.le
  let nb : ι → Finset ι := fun i => Finset.univ.filter fun j => R.Adj i j
  have mnb : ∀ i j, j ∈ nb i ↔ R.Adj i j := fun i j => by simp [nb]
  have hd' : ∀ i, (2 / 3 - a) * K ≤ (nb i).card := hd
  -- intersection with a neighborhood
  have hint : ∀ (S : Finset ι) (i : ι),
      (S.card : ℝ) + (nb i).card - K ≤ (S.filter fun j => R.Adj i j).card := by
    intro S i
    have h1 := Finset.card_union_add_card_inter S (nb i)
    have h2 : (S ∪ nb i).card ≤ (Finset.univ : Finset ι).card :=
      Finset.card_le_card (Finset.subset_univ _)
    have h3 : S ∩ nb i = S.filter fun j => R.Adj i j := by
      ext j
      simp [nb]
    rw [h3] at h1
    have h1' : ((S ∪ nb i).card : ℝ) + (S.filter fun j => R.Adj i j).card = S.card + (nb i).card := by
      exact_mod_cast h1
    have h2' : ((S ∪ nb i).card : ℝ) ≤ K := by
      rw [← huniv]
      exact_mod_cast h2
    linarith
  let N := nb x
  let W := Finset.univ \ N
  have hWN : (W.card : ℝ) + N.card = K := by
    rw [← huniv]
    exact_mod_cast Finset.card_sdiff_add_card_eq_card (Finset.subset_univ N)
  have hN := hd' x
  have hNne : N.Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < (nb x).card := lt_of_lt_of_le (by linarith) hN
    exact_mod_cast this
  obtain ⟨v, hv, hvm⟩ := N.exists_min_image y hNne
  let E := N.filter fun j => R.Adj v j
  have hE1 : ∀ j ∈ E, 1 - y v ≤ y j := by
    intro j hj
    obtain ⟨j1, j2⟩ := Finset.mem_filter.1 hj
    have := hy x v j ((mnb _ _).1 hv) j2 ((mnb _ _).1 j1)
    rw [hx1] at this
    linarith
  have hEc : (N.card : ℝ) - (1 / 3 + a) * K ≤ E.card := by
    have := hint N v
    have := hd' v
    show _ ≤ ((N.filter fun j => R.Adj v j).card : ℝ)
    linarith
  have hEN : E ⊆ N := Finset.filter_subset _ _
  have hENc : (E.card : ℝ) ≤ N.card := by exact_mod_cast Finset.card_le_card hEN
  have hsplit : ∑ i ∈ W, y i + ∑ i ∈ N, y i = ∑ i, y i :=
    Finset.sum_sdiff (Finset.subset_univ N)
  -- exceptional vertices in `W` and in `N \ E`
  let W1 := W.filter fun i => -(7 / 8 : ℝ) < y i
  have hW1 := sum_lb y W W1 (Finset.filter_subset _ _) (-(7 / 8)) (-1)
    (fun i hi => (Finset.mem_filter.1 hi).2.le) (fun i _ _ => hmin i)
  let N1 := (N \ E).filter fun i => y v + 1 / 4 < y i
  have hN1 := sum_lb y (N \ E) N1 (Finset.filter_subset _ _) (y v + 1 / 4) (y v)
    (fun i hi => (Finset.mem_filter.1 hi).2.le) (fun i hi _ => hvm i (Finset.mem_sdiff.1 hi).1)
  have hNE : ((N \ E).card : ℝ) + E.card = N.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hEN
  have hEs := Finset.card_nsmul_le_sum E y (1 - y v) hE1
  rw [nsmul_eq_mul] at hEs
  have hNs : ∑ i ∈ N \ E, y i + ∑ i ∈ E, y i = ∑ i ∈ N, y i := Finset.sum_sdiff hEN
  have hyv := hmin v
  have hN1' : (0 : ℝ) ≤ N1.card := Nat.cast_nonneg _
  have hW1' : (0 : ℝ) ≤ W1.card := Nat.cast_nonneg _
  have hE0 : (0 : ℝ) ≤ E.card := Nat.cast_nonneg _
  -- main inequality
  have main : (1 / 2 - y v) * (2 * E.card - N.card) + 3 / 2 * N.card - K + 1 / 8 * W1.card +
      1 / 4 * N1.card < 0 := by
    have e1 : ((N \ E).card : ℝ) = N.card - E.card := by linarith
    have e2 : (W.card : ℝ) = K - N.card := by linarith
    rw [e1] at hN1
    rw [e2] at hW1
    linarith
  have hyv2 : y v < 1 / 2 := by
    by_contra h
    push Not at h
    have : (N.card : ℝ) * (1 / 2) ≤ ∑ i ∈ N, y i := by
      have := Finset.card_nsmul_le_sum N y (1 / 2) fun i hi => h.trans (hvm i hi)
      rwa [nsmul_eq_mul] at this
    have e2 : (W.card : ℝ) = K - N.card := by linarith
    rw [e2] at hW1
    -- here a direct bound is enough after the use of an edge
    have hWl : (1 / 3 - 100 * a) * K ≤ (W \ W1).card ∨ (W \ W1).card < (1 / 3 - 100 * a) * K :=
      le_or_gt _ _
    have e3 : ((W \ W1).card : ℝ) + W1.card = W.card := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ W)
    rcases hWl with hWl | hWl
    · obtain ⟨i, hi, j, hj, hij⟩ := hx _ hWl
      have low : ∀ i ∈ W \ W1, y i ≤ -(7 / 8) := by
        intro i hi
        obtain ⟨i1, i2⟩ := Finset.mem_sdiff.1 hi
        by_contra h
        exact i2 (Finset.mem_filter.2 ⟨i1, not_le.1 h⟩)
      -- the common neighborhood has large values
      let Y := (nb i).filter fun k => R.Adj j k
      have hY : (1 / 3 - 2 * a) * K ≤ Y.card := by
        have := hint (nb i) j
        have := hd' i
        have := hd' j
        show _ ≤ (((nb i).filter fun k => R.Adj j k).card : ℝ)
        linarith
      have hYs := sum_lb y Finset.univ Y (Finset.subset_univ _) (7 / 4) (-1) (by
        intro k hk
        obtain ⟨k1, k2⟩ := Finset.mem_filter.1 hk
        have := hy i j k hij k2 ((mnb _ _).1 k1)
        have := low i hi
        have := low j hj
        linarith) (fun k _ _ => hmin k)
      -- vertices of `Y` lie in `N` up to few
      have hYW : (Y ∩ N).card + (Y ∩ W1).card ≥ Y.card := by
        rw [ge_iff_le]
        refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
        intro k hk
        by_cases hkN : k ∈ N
        · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hk, hkN⟩)
        · refine Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hk, Finset.mem_filter.2
            ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hkN⟩, ?_⟩⟩)
          obtain ⟨k1, k2⟩ := Finset.mem_filter.1 hk
          have := hy i j k hij k2 ((mnb _ _).1 k1)
          have := low i hi
          have := low j hj
          linarith
      have hYW' : (Y.card : ℝ) ≤ (Y ∩ N).card + W1.card := by
        have h1 : (Y ∩ W1).card ≤ W1.card := Finset.card_le_card Finset.inter_subset_right
        have : Y.card ≤ (Y ∩ N).card + W1.card := by omega
        exact_mod_cast this
      have hYN := sum_lb y N (Y ∩ N) Finset.inter_subset_right (7 / 4) (1 / 2) (by
        intro k hk
        obtain ⟨k1, k2⟩ := Finset.mem_filter.1 (Finset.mem_inter.1 hk).1
        have := hy i j k hij k2 ((mnb _ _).1 k1)
        have := low i hi
        have := low j hj
        linarith) (fun k hk _ => h.trans (hvm k hk))
      linarith
    · linarith
  -- the count of exceptions
  have hD : -(9 / 2) * a * K ≤ (1 / 2 - y v) * (2 * E.card - N.card) := by
    have h1 : -(3 * a * K) ≤ 2 * E.card - N.card := by linarith
    have h2 : 0 < 1 / 2 - y v := by linarith
    have h3 : 1 / 2 - y v ≤ 3 / 2 := by linarith
    nlinarith [mul_nonneg h2.le (by linarith : 0 ≤ 2 * (E.card : ℝ) - N.card + 3 * a * K),
      mul_nonneg (by linarith : 0 ≤ 3 / 2 - (1 / 2 - y v)) (by positivity : 0 ≤ 3 * a * K)]
  have hNle : (N.card : ℝ) ≤ (2 / 3 + 3 * a) * K := by linarith
  have hexc : 1 / 8 * (W1.card : ℝ) + 1 / 4 * N1.card ≤ 6 * a * K := by linarith
  have low : ∀ i ∈ W \ W1, y i ≤ -(7 / 8) := by
    intro i hi
    obtain ⟨i1, i2⟩ := Finset.mem_sdiff.1 hi
    by_contra h
    exact i2 (Finset.mem_filter.2 ⟨i1, not_le.1 h⟩)
  have e3 : ((W \ W1).card : ℝ) + W1.card = W.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ W)
  obtain ⟨i, hi, j, hj, hij⟩ := hx (W \ W1) (by linarith)
  let Y := (nb i).filter fun k => R.Adj j k
  have hY : (1 / 3 - 2 * a) * K ≤ Y.card := by
    have := hint (nb i) j
    have := hd' i
    have := hd' j
    show _ ≤ (((nb i).filter fun k => R.Adj j k).card : ℝ)
    linarith
  have hYv : ∀ k ∈ Y, 7 / 4 ≤ y k := by
    intro k hk
    obtain ⟨k1, k2⟩ := Finset.mem_filter.1 hk
    have := hy i j k hij k2 ((mnb _ _).1 k1)
    have := low i hi
    have := low j hj
    linarith
  have hYW : Y.card ≤ (Y ∩ N).card + W1.card := by
    refine le_trans (Finset.card_le_card (t := (Y ∩ N) ∪ W1) ?_) (Finset.card_union_le _ _)
    intro k hk
    by_cases hkN : k ∈ N
    · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hk, hkN⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.2
        ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hkN⟩, ?_⟩)
      linarith [hYv k hk]
  have hYW' : (Y.card : ℝ) ≤ (Y ∩ N).card + W1.card := by exact_mod_cast hYW
  have hYN := sum_lb y N (Y ∩ N) Finset.inter_subset_right (7 / 4) (y v)
    (fun k hk => hYv k (Finset.mem_inter.1 hk).1) (fun k hk _ => hvm k hk)
  have hWs : -(W.card : ℝ) ≤ ∑ i ∈ W, y i := by linarith
  have hm0 : y v ≤ -(1 / 2) := by
    by_contra h
    push Not at h
    have h1 : (1 / 3 - 50 * a) * K ≤ (Y ∩ N).card := by linarith
    have h2 : ((Y ∩ N).card : ℝ) ≤ N.card := by
      exact_mod_cast Finset.card_le_card Finset.inter_subset_right
    have h3 : -(1 / 2) * ((N.card : ℝ) - (Y ∩ N).card) ≤ y v * ((N.card : ℝ) - (Y ∩ N).card) :=
      mul_le_mul_of_nonneg_right h.le (by linarith)
    have h4 : a * K ≤ 1 / 3000 * K := mul_le_mul_of_nonneg_right ha' hK1.le
    linarith
  have hEle : 2 * (E.card : ℝ) - N.card ≤ 3 / 2 * a * K := by
    by_contra h
    push Not at h
    have h1 := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ 1 / 2 - y v)
      (by linarith : 0 ≤ 2 * (E.card : ℝ) - N.card)
    linarith
  -- the low set
  let Lw := (W \ W1) ∪ ((N \ E) \ N1)
  have hLw : ∀ i ∈ Lw, y i < 0 := by
    intro i hi
    rcases Finset.mem_union.1 hi with hi | hi
    · linarith [low i hi]
    · obtain ⟨i1, i2⟩ := Finset.mem_sdiff.1 hi
      by_contra h
      exact i2 (Finset.mem_filter.2 ⟨i1, by linarith⟩)
  have hLc : (2 / 3 - 60 * a) * K ≤ Lw.card := by
    have hdis : Disjoint (W \ W1) ((N \ E) \ N1) := by
      rw [Finset.disjoint_left]
      intro i hi hi'
      exact (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hi).1).2
        (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hi').1).1
    have h1 : (Lw.card : ℝ) = (W \ W1).card + ((N \ E) \ N1).card := by
      exact_mod_cast Finset.card_union_of_disjoint hdis
    have h2 : (((N \ E) \ N1).card : ℝ) + N1.card = (N \ E).card := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ (N \ E))
    have h3 : 0 ≤ a * K := by positivity
    linarith
  have hLne : Lw.Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < Lw.card := lt_of_lt_of_le (by linarith) hLc
    exact_mod_cast this
  obtain ⟨z, hz⟩ := hLne
  obtain ⟨p, hp, q, hq, hpq⟩ := hx (Lw.filter fun j => R.Adj z j) (by
    have := hint Lw z
    have := hd' z
    linarith)
  obtain ⟨p1, p2⟩ := Finset.mem_filter.1 hp
  obtain ⟨q1, q2⟩ := Finset.mem_filter.1 hq
  linarith [hy z p q p2 hpq q2, hLw z hz, hLw p p1, hLw q q1]

/-- Dual form of the fractional triangle factor. -/
theorem dual2 {ι : Type} [Fintype ι] [DecidableEq ι] (R : SimpleGraph ι) [DecidableRel R.Adj]
    (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1 / 3000)
    (hd : ∀ i, (2 / 3 - a) * (Fintype.card ι : ℝ) ≤ (Finset.univ.filter fun j => R.Adj i j).card)
    (hx : ∀ S : Finset ι, (1 / 3 - 100 * a) * (Fintype.card ι : ℝ) ≤ S.card →
      ∃ i ∈ S, ∃ j ∈ S, R.Adj i j)
    (y : ι → ℝ) (hy : ∀ i j k, R.Adj i j → R.Adj j k → R.Adj i k → 0 ≤ y i + y j + y k) :
    0 ≤ ∑ i, y i := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp
  obtain ⟨x, _, hx1⟩ := Finset.univ.exists_min_image y Finset.univ_nonempty
  by_cases h0 : 0 ≤ y x
  · exact Finset.sum_nonneg fun i _ => h0.trans (hx1 i (Finset.mem_univ i))
  push Not at h0
  have h2 := dual1 R a ha ha' hd hx (fun i => y i / (-y x)) (by
    intro i j k h1 h2 h3
    have := hy i j k h1 h2 h3
    show 0 ≤ y i / (-y x) + y j / (-y x) + y k / (-y x)
    rw [← add_div, ← add_div]
    exact div_nonneg this (by linarith)) x (by
      show y x / (-y x) = -1
      rw [div_neg, div_self h0.ne]) (by
      intro i
      show -1 ≤ y i / (-y x)
      rw [le_div_iff₀ (by linarith)]
      linarith [hx1 i (Finset.mem_univ i)])
  rw [← Finset.sum_div] at h2
  by_contra h3
  push Not at h3
  exact absurd h2 (not_le.2 (div_neg_of_neg_of_pos h3 (by linarith)))

/-- Fractional triangle factor. -/
theorem frac {ι : Type} [Fintype ι] [DecidableEq ι] (R : SimpleGraph ι) [DecidableRel R.Adj]
    (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1 / 3000)
    (hd : ∀ i, (2 / 3 - a) * (Fintype.card ι : ℝ) ≤ (Finset.univ.filter fun j => R.Adj i j).card)
    (hx : ∀ S : Finset ι, (1 / 3 - 100 * a) * (Fintype.card ι : ℝ) ≤ S.card →
      ∃ i ∈ S, ∃ j ∈ S, R.Adj i j) :
    ∃ (J : Type) (_ : Fintype J) (t : J → ι × ι × ι) (w : J → ℝ), (∀ j, 0 ≤ w j) ∧
      (∀ j, R.Adj (t j).1 (t j).2.1 ∧ R.Adj (t j).2.1 (t j).2.2 ∧ R.Adj (t j).1 (t j).2.2) ∧
      Fintype.card J ≤ Fintype.card ι + 1 ∧
      ∀ i, ∑ j, w j * ((if (t j).1 = i then 1 else 0) + (if (t j).2.1 = i then 1 else 0) +
        (if (t j).2.2 = i then 1 else 0)) = 1 := by
  classical
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨Empty, inferInstance, fun j => j.elim, fun j => j.elim, fun j => j.elim, fun j => j.elim,
      by simp, fun i => (h.false i).elim⟩
  let K : ℝ := Fintype.card ι
  have hK : 0 < K := Nat.cast_pos.2 Fintype.card_pos
  let e : ι × ι × ι → ι → ℝ := fun t i => (if t.1 = i then 1 else 0) +
    (if t.2.1 = i then 1 else 0) + (if t.2.2 = i then 1 else 0)
  let Tr : Finset (ι × ι × ι) := Finset.univ.filter fun t =>
    R.Adj t.1 t.2.1 ∧ R.Adj t.2.1 t.2.2 ∧ R.Adj t.1 t.2.2
  let C : Set (ι → ℝ) := convexHull ℝ (e '' (Tr : Set (ι × ι × ι)))
  have hmem : (fun _ => 3 / K : ι → ℝ) ∈ C := by
    by_contra hn
    have hcl : IsClosed C := ((Tr.finite_toSet.image e).isCompact_convexHull (𝕜 := ℝ)).isClosed
    obtain ⟨f, u, h1, h2⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hcl hn
    let y : ι → ℝ := fun i => f (Pi.single i 1)
    have hf : ∀ v : ι → ℝ, f v = ∑ i, v i * y i := by
      intro v
      conv_lhs => rw [← Finset.univ_sum_single v]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : (Pi.single i (v i) : ι → ℝ) = v i • Pi.single i (1 : ℝ) := by
        rw [← Pi.single_smul]
        simp
      rw [this, map_smul, smul_eq_mul]
    have h3 : ∀ i j k, R.Adj i j → R.Adj j k → R.Adj i k → u < y i + y j + y k := by
      intro i j k a1 a2 a3
      have := h2 (e (i, j, k)) (subset_convexHull ℝ _ ⟨(i, j, k), by simp [Tr, a1, a2, a3], rfl⟩)
      rw [hf] at this
      simpa [e, add_mul, Finset.sum_add_distrib] using this
    have h4 := dual2 R a ha ha' hd hx (fun i => y i - u / 3) (by
      intro i j k a1 a2 a3
      have := h3 i j k a1 a2 a3
      linarith)
    rw [hf] at h1
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h4
    rw [← Finset.mul_sum] at h1
    have h5 : 3 / K * ∑ i, y i < u := h1
    rw [div_mul_eq_mul_div, div_lt_iff₀ hK] at h5
    have h6 : (0 : ℝ) ≤ ∑ i, y i - K * (u / 3) := h4
    linarith
  obtain ⟨J, hJ, z, w, z1, z2, w1, w2, w3⟩ := eq_pos_convex_span_of_mem_convexHull hmem
  have hz : ∀ j, ∃ t ∈ Tr, e t = z j := fun j => z1 ⟨j, rfl⟩
  choose t ht1 ht2 using hz
  refine ⟨J, hJ, t, fun j => K / 3 * w j, fun j => mul_nonneg (by positivity) (w1 j).le,
    fun j => (Finset.mem_filter.1 (ht1 j)).2, ?_, ?_⟩
  · have h1 := z2.card_le_finrank_succ
    have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
    rw [Module.finrank_fintype_fun_eq_card] at h2
    omega
  · intro i
    have h1 := congrFun w3 i
    rw [Finset.sum_apply] at h1
    have h2 : ∑ j, K / 3 * w j * e (t j) i = K / 3 * ∑ j, (w j • z j) i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ht2, Pi.smul_apply, smul_eq_mul]
      ring
    show ∑ j, K / 3 * w j * e (t j) i = 1
    rw [h2, h1]
    field_simp

/-- Regularity lemma with a cluster graph. -/
theorem regA (d τ ε : ℝ) (hτ : 0 < τ) (hε : 0 < ε) (l : ℕ) (hl : 0 < l) :
    ∃ T : ℕ, ∀ {α : Type} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      T ≤ Fintype.card α → ∃ (k : ℕ) (U : Fin k → Finset α) (R : SimpleGraph (Fin k))
        (Bad : Finset (α × α)), l ≤ k ∧ k ≤ T ∧ (∀ i j, i ≠ j → Disjoint (U i) (U j)) ∧
        (∀ x, ∃ i, x ∈ U i) ∧
        (∀ i, Fintype.card α / k ≤ (U i).card ∧ (U i).card ≤ Fintype.card α / k + 1) ∧
        (∀ i j, R.Adj i j → G.IsUniform ε (U i) (U j) ∧ d ≤ (G.edgeDensity (U i) (U j) : ℝ)) ∧
        (Bad.card : ℝ) ≤ τ * (Fintype.card α : ℝ) ^ 2 ∧
        ∀ i j x y, x ∈ U i → y ∈ U j → G.Adj x y → ¬ R.Adj i j → (x, y) ∈ Bad ∨
          ((G.interedges (U i) (U j)).card : ℝ) ≤ d * (U i).card * (U j).card := by
  classical
  obtain ⟨e, he, he1, he2⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ ε ∧ e ≤ τ / 8 :=
    ⟨min ε (τ / 8), by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨l', hl'⟩ := exists_nat_ge (4 / τ)
  refine ⟨max (max l l') (SzemerediRegularity.bound e (max l l')), ?_⟩
  intro α _ _ G _ hT
  have hc : max l l' ≤ Fintype.card α := (le_max_left _ _).trans hT
  have hpos : 0 < Fintype.card α := lt_of_lt_of_le hl ((le_max_left _ _).trans hc)
  have hne : (Finset.univ : Finset α).Nonempty :=
    Finset.univ_nonempty_iff.2 (Fintype.card_pos_iff.1 hpos)
  obtain ⟨P, hP1, hP2, hP3, hP4⟩ := szemeredi_regularity G he hc
  let f : Fin P.parts.card ≃ P.parts := (Finset.equivFin P.parts).symm
  let U : Fin P.parts.card → Finset α := fun i => (f i).1
  let R : SimpleGraph (Fin P.parts.card) :=
    { Adj := fun i j => i ≠ j ∧ G.IsUniform e (U i) (U j) ∧
        d ≤ (G.edgeDensity (U i) (U j) : ℝ)
      symm := ⟨fun i j ⟨h1, h2, h3⟩ => ⟨h1.symm, h2.symm, by rwa [SimpleGraph.edgeDensity_comm]⟩⟩
      loopless := ⟨fun i h => h.1 rfl⟩ }
  let B1 : Finset (α × α) := (P.nonUniforms G e).biUnion fun p => p.1 ×ˢ p.2
  let B2 : Finset (α × α) := P.parts.biUnion Finset.offDiag
  refine ⟨P.parts.card, U, R, B1 ∪ B2, (le_max_left _ _).trans hP2, hP3.trans (le_max_right _ _),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact P.disjoint (f i).2 (f j).2 fun h => hij (f.injective (Subtype.ext h))
  · intro x
    obtain ⟨V, hV, hxV⟩ := P.exists_mem (Finset.mem_univ x)
    exact ⟨f.symm ⟨V, hV⟩, by simpa [U] using hxV⟩
  · intro i
    have h1 := hP1.average_le_card_part (f i).2
    have h2 := hP1.card_part_le_average_add_one (f i).2
    rw [Finset.card_univ] at h1 h2
    exact ⟨h1, h2⟩
  · intro i j hij
    exact ⟨SimpleGraph.IsUniform.mono he1 hij.2.1, hij.2.2⟩
  · have h1 := hP1.sum_nonUniforms_lt (𝕜 := ℝ) hne he hP4
    have h2 := hP1.card_biUnion_offDiag_le (𝕜 := ℝ) (ε := τ) hτ
      (hl'.trans (Nat.cast_le.2 ((le_max_right _ _).trans hP2)))
    rw [Finset.card_univ] at h1 h2
    have h3 : ((B1 ∪ B2).card : ℝ) ≤ B1.card + B2.card := by
      exact_mod_cast Finset.card_union_le _ _
    have h4 : 4 * e * (Fintype.card α : ℝ) ^ 2 ≤ τ / 2 * (Fintype.card α : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have h5 : (B1.card : ℝ) ≤ 4 * e * (Fintype.card α : ℝ) ^ 2 := h1.le
    have h6 : (B2.card : ℝ) ≤ τ / 2 * (Fintype.card α : ℝ) ^ 2 := h2
    linarith
  · intro i j x y hx hy hxy hR
    by_cases hij : i = j
    · subst hij
      exact Or.inl (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨_, (f i).2,
        Finset.mem_offDiag.2 ⟨hx, hy, hxy.ne⟩⟩))
    · by_cases hu : G.IsUniform e (U i) (U j)
      · right
        have hd : (G.edgeDensity (U i) (U j) : ℝ) < d := by
          by_contra h
          exact hR ⟨hij, hu, not_lt.1 h⟩
        rw [← SimpleGraph.card_interedges_div_card] at hd
        push_cast at hd
        have h1 : (0 : ℝ) < (U i).card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨x, hx⟩)
        have h2 : (0 : ℝ) < (U j).card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨y, hy⟩)
        rw [div_lt_iff₀ (by positivity)] at hd
        linarith
      · left
        refine Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨(U i, U j), ?_,
          Finset.mem_product.2 ⟨hx, hy⟩⟩)
        exact (P.mk_mem_nonUniforms G).2 ⟨(f i).2, (f j).2,
          fun h => hij (f.injective (Subtype.ext h)), hu⟩

set_option maxHeartbeats 1000000 in
/-- Degrees and edges of the cluster graph. -/
theorem core {α : Type} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (ξ σ d g : ℝ) (hσ : 0 < σ) (hσ1 : σ ≤ 1 / 10) (hd : 0 < d) (hg : σ ≤ g) (hg1 : σ ^ 2 + d ≤ g / 2)
    (hg2 : g ≤ 1 / 3) (hξ : 0 ≤ ξ) (hsm : ξ + d + 2 * σ ≤ 2 / 3)
    (k u : ℕ) (hk : 0 < k) (U : Fin k → Finset α) (R : SimpleGraph (Fin k)) [DecidableRel R.Adj]
    (Bad : Finset (α × α)) (h1 : ∀ i j, i ≠ j → Disjoint (U i) (U j)) (h2 : ∀ x, ∃ i, x ∈ U i)
    (h3 : ∀ i, u ≤ (U i).card ∧ (U i).card ≤ u + 1) (hu : ((u : ℝ) + 1) * (1 - σ) ≤ u)
    (hB : (Bad.card : ℝ) ≤ σ ^ 2 * (Fintype.card α : ℝ) ^ 2)
    (hR : ∀ i j x y, x ∈ U i → y ∈ U j → G.Adj x y → ¬ R.Adj i j → (x, y) ∈ Bad ∨
      ((G.interedges (U i) (U j)).card : ℝ) ≤ d * (U i).card * (U j).card)
    (hdeg : ∀ v, (2 / 3 - ξ) * (Fintype.card α : ℝ) ≤ (Finset.univ.filter fun w => G.Adj v w).card)
    (hne : ∀ S : Finset α, (1 / 3 - g) * (Fintype.card α : ℝ) ≤ S.card →
      g * (Fintype.card α : ℝ) ^ 2 ≤ ((S ×ˢ S).filter fun p => G.Adj p.1 p.2).card) :
    ∃ K : Finset (Fin k), (1 - σ) * (k : ℝ) ≤ K.card ∧
      (∀ i ∈ K, (2 / 3 - (ξ + d + 3 * σ)) * (k : ℝ) ≤ (K.filter fun j => R.Adj i j).card) ∧
      ∀ S : Finset (Fin k), (1 / 3 - g / 2) * (k : ℝ) ≤ S.card →
        g / 4 * (k : ℝ) ^ 2 ≤ ((S ×ˢ S).filter fun p => R.Adj p.1 p.2).card := by
  classical
  have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg _
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hsum : ∑ i, (U i).card = Fintype.card α := by
    rw [← Finset.card_univ, ← Finset.card_biUnion fun i _ j _ hij => h1 i j hij]
    congr 1
    ext x
    simpa using h2 x
  have hN1 : (Fintype.card α : ℝ) ≤ k * ((u : ℝ) + 1) := by
    have : ∑ i, (U i).card ≤ k * (u + 1) := by
      refine (Finset.sum_le_card_nsmul _ _ (u + 1) fun i _ => (h3 i).2).trans (by simp)
    rw [hsum] at this
    exact_mod_cast this
  have hN2 : (k : ℝ) * u ≤ Fintype.card α := by
    have : k * u ≤ ∑ i, (U i).card := by
      refine le_trans (by simp) (Finset.card_nsmul_le_sum _ _ u fun i _ => (h3 i).1)
    rw [hsum] at this
    exact_mod_cast this
  have hsumR : ∑ i, ((U i).card : ℝ) = Fintype.card α := by exact_mod_cast hsum
  have hU1 : ∀ i, ((U i).card : ℝ) ≤ u + 1 := fun i => by exact_mod_cast (h3 i).2
  have hU2 : ∀ i, (u : ℝ) ≤ (U i).card := fun i => by exact_mod_cast (h3 i).1
  have hNN : (k : ℝ) * (((u : ℝ) + 1) * (1 - σ)) ≤ Fintype.card α :=
    (mul_le_mul_of_nonneg_left hu hk0.le).trans hN2
  have hN0 : (0 : ℝ) < Fintype.card α := lt_of_lt_of_le (by
    have : (0 : ℝ) < 1 - σ := by linarith
    positivity) hNN
  generalize (Fintype.card α : ℝ) = N at *
  have hu1 : (0 : ℝ) < (u : ℝ) + 1 := by positivity
  let b : Fin k → Finset (α × α) := fun i => Bad.filter fun p => p.1 ∈ U i
  let K : Finset (Fin k) := Finset.univ.filter fun i => ((b i).card : ℝ) ≤ σ * N * (u + 1)
  have hKc : ((Finset.univ \ K).card : ℝ) ≤ σ * k := by
    have e1 : ∑ i ∈ Finset.univ \ K, (b i).card ≤ Bad.card := by
      rw [← Finset.card_biUnion]
      · exact Finset.card_le_card (Finset.biUnion_subset.2 fun i _ => Finset.filter_subset _ _)
      · intro i _ j _ hij
        rw [Function.onFun, Finset.disjoint_left]
        intro p hp hp'
        exact Finset.disjoint_left.1 (h1 i j hij) (Finset.mem_filter.1 hp).2
          (Finset.mem_filter.1 hp').2
    have e2 := Finset.card_nsmul_le_sum (Finset.univ \ K) (fun i => ((b i).card : ℝ))
      (σ * N * (u + 1)) fun i hi => by
        have := (Finset.mem_sdiff.1 hi).2
        by_contra h
        exact this (Finset.mem_filter.2 ⟨Finset.mem_univ _, (not_le.1 h).le⟩)
    rw [nsmul_eq_mul] at e2
    have e3 : ∑ i ∈ Finset.univ \ K, ((b i).card : ℝ) ≤ Bad.card := by exact_mod_cast e1
    have e4 : ((Finset.univ \ K).card : ℝ) * (σ * N * (u + 1)) ≤ σ * k * (σ * N * (u + 1)) := by
      calc _ ≤ σ ^ 2 * N ^ 2 := (e2.trans e3).trans hB
        _ = σ * (σ * N) * N := by ring
        _ ≤ σ * (σ * N) * (k * (u + 1)) := mul_le_mul_of_nonneg_left hN1 (by positivity)
        _ = _ := by ring
    exact le_of_mul_le_mul_right e4 (by positivity)
  have hKc2 : ((Finset.univ \ K).card : ℝ) + K.card = k := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ K)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  refine ⟨K, by linarith, ?_, ?_⟩
  · intro i hi
    have hbi := (Finset.mem_filter.1 hi).2
    let nb := Finset.univ.filter fun j => R.Adj i j
    let E := (U i ×ˢ (Finset.univ : Finset α)).filter fun p => G.Adj p.1 p.2
    let lowj := Finset.univ.filter fun j =>
      ((G.interedges (U i) (U j)).card : ℝ) ≤ d * (U i).card * (U j).card
    have e1 : ((U i).card : ℝ) * ((2 / 3 - ξ) * N) ≤ E.card := by
      have : E.card = ∑ x ∈ U i, (Finset.univ.filter fun w => G.Adj x w).card := by
        rw [Finset.card_filter, Finset.sum_product]
        exact Finset.sum_congr rfl fun x _ => (Finset.card_filter _ _).symm
      rw [this]
      push_cast
      have := Finset.card_nsmul_le_sum (U i) (fun x => ((Finset.univ.filter fun w => G.Adj x w).card : ℝ))
        ((2 / 3 - ξ) * N) fun x _ => hdeg x
      rwa [nsmul_eq_mul] at this
    have e2 : E ⊆ b i ∪ ((nb.biUnion fun j => U i ×ˢ U j) ∪
        lowj.biUnion fun j => G.interedges (U i) (U j)) := by
      intro p hp
      obtain ⟨p1, p2⟩ := Finset.mem_filter.1 hp
      have p1 := (Finset.mem_product.1 p1).1
      obtain ⟨j, hj⟩ := h2 p.2
      by_cases hij : R.Adj i j
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨j,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hij⟩, Finset.mem_product.2 ⟨p1, hj⟩⟩))
      · rcases hR i j p.1 p.2 p1 hj p2 hij with h | h
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h, p1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, G.mem_interedges_iff.2 ⟨p1, hj, p2⟩⟩))
    have e3 : ((nb.biUnion fun j => U i ×ˢ U j).card : ℝ) ≤ nb.card * ((U i).card * (u + 1)) := by
      have := Finset.card_biUnion_le_card_mul nb (fun j => U i ×ˢ U j) ((U i).card * (u + 1))
        fun j _ => by
          rw [Finset.card_product]
          exact Nat.mul_le_mul_left _ (h3 j).2
      exact_mod_cast this
    have e4 : ((lowj.biUnion fun j => G.interedges (U i) (U j)).card : ℝ) ≤ d * (U i).card * N := by
      have a1 : ((lowj.biUnion fun j => G.interedges (U i) (U j)).card : ℝ) ≤
          ∑ j ∈ lowj, ((G.interedges (U i) (U j)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      refine a1.trans ((Finset.sum_le_sum fun j hj => (Finset.mem_filter.1 hj).2).trans ?_)
      rw [← Finset.mul_sum, ← hsumR]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) fun _ _ _ => Nat.cast_nonneg _) (by positivity)
    have e5 : (E.card : ℝ) ≤ (b i).card + ((nb.biUnion fun j => U i ×ˢ U j).card +
        (lowj.biUnion fun j => G.interedges (U i) (U j)).card) := by
      exact_mod_cast (Finset.card_le_card e2).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    have hUi : 9 / 10 * ((u : ℝ) + 1) ≤ (U i).card := by
      refine le_trans ?_ (hU2 i)
      nlinarith
    have hUi0 : (0 : ℝ) < (U i).card := by linarith
    have e6 : ((U i).card : ℝ) * ((2 / 3 - ξ - d - 10 / 9 * σ) * N) ≤
        (U i).card * (nb.card * (u + 1)) := by
      have : σ * N * (u + 1) ≤ σ * N * (10 / 9 * (U i).card) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have e7 := le_of_mul_le_mul_left e6 hUi0
    have e8 : (2 / 3 - ξ - d - 2 * σ) * k ≤ nb.card := by
      have c0 : 0 ≤ 2 / 3 - ξ - d - 10 / 9 * σ := by linarith
      have : ((2 / 3 - ξ - d - 10 / 9 * σ) * (1 - σ) * k) * (u + 1) ≤ nb.card * (u + 1) := by
        refine le_trans ?_ e7
        have := mul_le_mul_of_nonneg_left hNN c0
        linarith
      have := le_of_mul_le_mul_right this hu1
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hk0.le) this
      nlinarith
    have e9 : (nb.card : ℝ) ≤ (K.filter fun j => R.Adj i j).card + (Finset.univ \ K).card := by
      have : nb ⊆ (K.filter fun j => R.Adj i j) ∪ (Finset.univ \ K) := by
        intro j hj
        by_cases hjK : j ∈ K
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hjK, (Finset.mem_filter.1 hj).2⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hjK⟩)
      exact_mod_cast (Finset.card_le_card this).trans (Finset.card_union_le _ _)
    linarith
  · intro S hS
    let X := S.biUnion U
    let ER := (S ×ˢ S).filter fun p => R.Adj p.1 p.2
    let LW := (S ×ˢ S).filter fun p =>
      ((G.interedges (U p.1) (U p.2)).card : ℝ) ≤ d * (U p.1).card * (U p.2).card
    have hXc : (S.card : ℝ) * u ≤ X.card := by
      have : X.card = ∑ i ∈ S, (U i).card := Finset.card_biUnion fun i _ j _ hij => h1 i j hij
      rw [this]
      have := Finset.card_nsmul_le_sum S (fun i => (U i).card) u fun i _ => (h3 i).1
      rw [smul_eq_mul] at this
      exact_mod_cast this
    have f1 := hne X (by
      refine le_trans ?_ hXc
      have a1 : (1 / 3 - g / 2) * k * u ≤ S.card * u := mul_le_mul_of_nonneg_right hS hu0
      refine le_trans ?_ a1
      have c0 : 0 ≤ 1 / 3 - g / 2 := by linarith
      have a2 : (1 / 3 - g / 2) * k * (((u : ℝ) + 1) * (1 - σ)) ≤ (1 / 3 - g / 2) * k * u :=
        mul_le_mul_of_nonneg_left hu (by positivity)
      refine le_trans ?_ a2
      have a3 : (1 / 3 - g / 2) * (1 - σ) * N ≤ (1 / 3 - g / 2) * (1 - σ) * (k * (u + 1)) :=
        mul_le_mul_of_nonneg_left hN1 (mul_nonneg c0 (by linarith))
      have a4 : (1 / 3 - g) * N ≤ (1 / 3 - g / 2) * (1 - σ) * N :=
        mul_le_mul_of_nonneg_right (by nlinarith) hN0.le
      linarith)
    have f2 : ((X ×ˢ X).filter fun p => G.Adj p.1 p.2) ⊆ Bad ∪
        ((ER.biUnion fun p => U p.1 ×ˢ U p.2) ∪
          LW.biUnion fun p => G.interedges (U p.1) (U p.2)) := by
      intro p hp
      obtain ⟨p1, p2⟩ := Finset.mem_filter.1 hp
      obtain ⟨p1, p3⟩ := Finset.mem_product.1 p1
      obtain ⟨i, hi, hi'⟩ := Finset.mem_biUnion.1 p1
      obtain ⟨j, hj, hj'⟩ := Finset.mem_biUnion.1 p3
      by_cases hij : R.Adj i j
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨(i, j),
          Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hi, hj⟩, hij⟩, Finset.mem_product.2 ⟨hi', hj'⟩⟩))
      · rcases hR i j p.1 p.2 hi' hj' p2 hij with h | h
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨(i, j),
            Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hi, hj⟩, h⟩,
            G.mem_interedges_iff.2 ⟨hi', hj', p2⟩⟩))
    have f3 : ((ER.biUnion fun p => U p.1 ×ˢ U p.2).card : ℝ) ≤ ER.card * ((u + 1) * (u + 1)) := by
      have := Finset.card_biUnion_le_card_mul ER (fun p => U p.1 ×ˢ U p.2) ((u + 1) * (u + 1))
        fun p _ => by
          rw [Finset.card_product]
          exact Nat.mul_le_mul (h3 _).2 (h3 _).2
      exact_mod_cast this
    have f4 : ((LW.biUnion fun p => G.interedges (U p.1) (U p.2)).card : ℝ) ≤ d * N ^ 2 := by
      have a1 : ((LW.biUnion fun p => G.interedges (U p.1) (U p.2)).card : ℝ) ≤
          ∑ p ∈ LW, ((G.interedges (U p.1) (U p.2)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      refine a1.trans ((Finset.sum_le_sum fun j hj => (Finset.mem_filter.1 hj).2).trans ?_)
      have a2 : ∑ p ∈ LW, d * ((U p.1).card : ℝ) * (U p.2).card ≤
          ∑ p : Fin k × Fin k, d * ((U p.1).card : ℝ) * (U p.2).card :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
      refine a2.trans (le_of_eq ?_)
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, hsumR]
      rw [← Finset.sum_mul, ← Finset.mul_sum, hsumR]
      ring
    have f5 : (((X ×ˢ X).filter fun p => G.Adj p.1 p.2).card : ℝ) ≤ Bad.card +
        ((ER.biUnion fun p => U p.1 ×ˢ U p.2).card +
          (LW.biUnion fun p => G.interedges (U p.1) (U p.2)).card) := by
      exact_mod_cast (Finset.card_le_card f2).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    have f6 : g / 2 * N ^ 2 ≤ ER.card * ((u + 1) * (u + 1)) := by
      have := mul_le_mul_of_nonneg_right hg1 (sq_nonneg N)
      linarith
    have hg0 : 0 < g := by linarith
    have f7 : (k * (((u : ℝ) + 1) * (9 / 10))) ^ 2 ≤ N ^ 2 := by
      refine pow_le_pow_left₀ (by positivity) (le_trans ?_ hNN) 2
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hu1.le) hk0.le
    have f8 : g / 4 * (k : ℝ) ^ 2 * ((u + 1) * (u + 1)) ≤ ER.card * ((u + 1) * (u + 1)) := by
      refine le_trans ?_ f6
      refine le_trans ?_ (mul_le_mul_of_nonneg_left f7 (by positivity))
      have : 0 ≤ g * (k : ℝ) ^ 2 * ((u + 1) * (u + 1)) := by positivity
      linarith
    exact le_of_mul_le_mul_right f8 (by positivity)

theorem slots {X ι : Type} [Fintype X] [DecidableEq ι] (o : X → ι) (q : ℕ)
    (h : ∀ i, (Finset.univ.filter fun x => o x = i).card ≤ q) :
    ∃ s : X → Fin q, ∀ x y, o x = o y → s x = s y → x = y := by
  classical
  have h1 : ∀ i, Nonempty ({x // o x = i} ↪ Fin q) := fun i => by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_subtype, Fintype.card_fin]
    exact h i
  let f : ∀ i, {x // o x = i} ↪ Fin q := fun i => (h1 i).some
  refine ⟨fun x => f (o x) ⟨x, rfl⟩, ?_⟩
  intro x y hxy hs
  have : ∀ (i : ι) (hx : o x = i) (hy : o y = i), f i ⟨x, hx⟩ = f i ⟨y, hy⟩ → x = y := by
    intro i hx hy h
    exact congrArg Subtype.val ((f i).injective h)
  refine this (o x) rfl hxy.symm (hs.trans ?_)
  have : ∀ (i : ι) (hi : o y = i), f (o y) ⟨y, rfl⟩ = f i ⟨y, hi⟩ := by
    rintro i rfl
    rfl
  exact this _ _

theorem blocks {α : Type} [DecidableEq α] (U : Finset α) (q m : ℕ) (h : q * m ≤ U.card) :
    ∃ P : Fin q → Finset α, (∀ a, P a ⊆ U ∧ (P a).card = m) ∧
      ∀ a b, a ≠ b → Disjoint (P a) (P b) := by
  classical
  obtain ⟨f⟩ : Nonempty (Fin q × Fin m ↪ U) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa using h
  refine ⟨fun a => Finset.univ.image fun b => (f (a, b) : α), fun a => ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hx
    exact (f (a, b)).2
  · rw [Finset.card_image_of_injective]
    · simp
    · intro b c hbc
      have := f.injective (Subtype.ext hbc)
      exact (Prod.ext_iff.1 this).2
  · intro a b hab
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨c', _, h⟩ := Finset.mem_image.1 hx'
    exact hab (Prod.ext_iff.1 (f.injective (Subtype.ext h))).1.symm

theorem slice2 {α : Type} [DecidableEq α] (T : SimpleGraph α) [DecidableRel T.Adj]
    (V₁ V₂ W₁ W₂ : Finset α) (ε ε₀ d : ℝ) (he : ε₀ ≤ ε / 4) (he1 : ε ≤ 1) (hed : ε₀ ≤ d / 4)
    (hW1 : W₁ ⊆ V₁) (hW2 : W₂ ⊆ V₂) (hc1 : (V₁.card : ℝ) * ε₀ ≤ W₁.card * ε)
    (hc2 : (V₂.card : ℝ) * ε₀ ≤ W₂.card * ε) (hu : T.IsUniform ε₀ V₁ V₂)
    (hd : d ≤ (T.edgeDensity V₁ V₂ : ℝ)) (_ : 0 < d) (_ : 0 < ε) :
    T.IsUniform ε W₁ W₂ ∧ d / 2 ≤ (T.edgeDensity W₁ W₂ : ℝ) := by
  have k1 : (W₁.card : ℝ) * ε ≤ W₁.card :=
    mul_le_of_le_one_right (Nat.cast_nonneg _) he1
  have k2 : (W₂.card : ℝ) * ε ≤ W₂.card :=
    mul_le_of_le_one_right (Nat.cast_nonneg _) he1
  have a := hu hW1 hW2 (hc1.trans k1) (hc2.trans k2)
  rw [abs_lt] at a
  refine ⟨?_, by linarith [a.1]⟩
  intro s hs t ht hs' ht'
  have b := hu (hs.trans hW1) (ht.trans hW2) (hc1.trans hs') (hc2.trans ht')
  rw [abs_lt] at b ⊢
  constructor <;> linarith [a.1, a.2, b.1, b.2]

/-- Few vertices of one side of a uniform pair have small degree to a large part of the other. -/
theorem atyp {α : Type} [DecidableEq α] (T : SimpleGraph α) [DecidableRel T.Adj]
    (V₁ V₂ Y₁ Y₂ : Finset α) (ε₀ d b : ℝ) (hε : 0 < ε₀) (hd : ε₀ < d)
    (h1 : Y₁ ⊆ V₁) (h2 : Y₂ ⊆ V₂) (hc1 : (V₁.card : ℝ) * ε₀ ≤ b)
    (hc2 : (V₂.card : ℝ) * ε₀ ≤ Y₂.card) (hY : 0 < Y₂.card) (hu : T.IsUniform ε₀ V₁ V₂)
    (hd' : d ≤ (T.edgeDensity V₁ V₂ : ℝ)) :
    ((Y₁.filter fun a => ((Y₂.filter (T.Adj a)).card : ℝ) < (d - ε₀) * Y₂.card).card : ℝ) ≤ b := by
  classical
  by_contra hcon
  push Not at hcon
  set M := Y₁.filter fun a => ((Y₂.filter (T.Adj a)).card : ℝ) < (d - ε₀) * Y₂.card with hM
  have hb : 0 ≤ b := le_trans (by positivity) hc1
  have hM0 : (0 : ℝ) < M.card := lt_of_le_of_lt hb hcon
  have a := hu ((Finset.filter_subset _ _).trans h1 : M ⊆ V₁) h2 (hc1.trans hcon.le) hc2
  rw [abs_lt] at a
  have a1 : d - ε₀ < (T.edgeDensity M Y₂ : ℝ) := by linarith [a.1]
  rw [← SimpleGraph.card_interedges_div_card] at a1
  push_cast at a1
  have hY' : (0 : ℝ) < Y₂.card := Nat.cast_pos.2 hY
  rw [lt_div_iff₀ (by positivity)] at a1
  have a2 : (T.interedges M Y₂).card = ∑ a ∈ M, (Y₂.filter (T.Adj a)).card := by
    have : T.interedges M Y₂ = (M ×ˢ Y₂).filter fun p => T.Adj p.1 p.2 := by
      ext p
      rw [SimpleGraph.mem_interedges_iff, Finset.mem_filter (s := M ×ˢ Y₂), Finset.mem_product,
        and_assoc]
    rw [this, Finset.card_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun x _ => (Finset.card_filter _ _).symm
  have a3 : ((T.interedges M Y₂).card : ℝ) ≤ M.card * ((d - ε₀) * Y₂.card) := by
    rw [a2]
    push_cast
    have := Finset.sum_le_card_nsmul M (fun a => ((Y₂.filter (T.Adj a)).card : ℝ))
      ((d - ε₀) * Y₂.card) fun a ha => (Finset.mem_filter.1 ha).2.le
    rwa [nsmul_eq_mul] at this
  linarith

/-- The triangle with three corners. -/
theorem corner {ι : Type} [DecidableEq ι] (t : ι × ι × ι) (i : ι) :
    (∑ s : Fin 3, if (![t.1, t.2.1, t.2.2] : Fin 3 → ι) s = i then 1 else 0 : ℕ) =
      (if t.1 = i then 1 else 0) + (if t.2.1 = i then 1 else 0) + (if t.2.2 = i then 1 else 0) := by
  rw [Fin.sum_univ_three]
  rfl

/-- Integral version of the fractional triangle factor in a blow-up with `q` copies. -/
theorem integral {ι : Type} [Fintype ι] [DecidableEq ι] (R : SimpleGraph ι)
    (J : Type) [Fintype J] (t : J → ι × ι × ι) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (ht : ∀ j, R.Adj (t j).1 (t j).2.1 ∧ R.Adj (t j).2.1 (t j).2.2 ∧ R.Adj (t j).1 (t j).2.2)
    (hJ : Fintype.card J ≤ Fintype.card ι + 1) (hι : 0 < Fintype.card ι)
    (hs : ∀ i, ∑ j, w j * ((if (t j).1 = i then 1 else 0) + (if (t j).2.1 = i then 1 else 0) +
        (if (t j).2.2 = i then 1 else 0)) = 1) (q : ℕ) :
    ∃ (r : ℕ) (o : Fin r × Fin 3 → ι), (∀ i, (Finset.univ.filter fun x => o x = i).card ≤ q) ∧
      ((q : ℝ) - 6) * Fintype.card ι ≤ 3 * r ∧ 3 * r ≤ q * Fintype.card ι ∧
      ∀ x a b, a ≠ b → R.Adj (o (x, a)) (o (x, b)) := by
  classical
  let c : J → ℕ := fun j => ⌊w j * q⌋₊
  let Ω := Σ j, Fin (c j)
  let f : Ω ≃ Fin (Fintype.card Ω) := Fintype.equivFin Ω
  let co : ι × ι × ι → Fin 3 → ι := fun t => ![t.1, t.2.1, t.2.2]
  let o : Fin (Fintype.card Ω) × Fin 3 → ι := fun x => co (t (f.symm x.1).1) x.2
  have hfib : ∀ i, (Finset.univ.filter fun x => o x = i).card = ∑ j, c j *
      ((if (t j).1 = i then 1 else 0) + (if (t j).2.1 = i then 1 else 0) +
        (if (t j).2.2 = i then 1 else 0)) := by
    intro i
    rw [Finset.card_filter, Fintype.sum_prod_type]
    have : ∀ x : Fin (Fintype.card Ω), (∑ s : Fin 3, if o (x, s) = i then 1 else 0 : ℕ) =
        (fun ω : Ω => (if (t ω.1).1 = i then 1 else 0) + (if (t ω.1).2.1 = i then 1 else 0) +
          (if (t ω.1).2.2 = i then 1 else 0)) (f.symm x) := fun x => corner (t (f.symm x).1) i
    simp only [this]
    rw [Equiv.sum_comp f.symm (fun ω : Ω => (if (t ω.1).1 = i then 1 else 0) +
      (if (t ω.1).2.1 = i then 1 else 0) + (if (t ω.1).2.2 = i then 1 else 0)), Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    calc _ = ∑ _y : Fin (c j), ((if (t j).1 = i then 1 else 0) + (if (t j).2.1 = i then 1 else 0) +
        (if (t j).2.2 = i then 1 else 0)) := rfl
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hq : ∀ i, (Finset.univ.filter fun x => o x = i).card ≤ q := by
    intro i
    have : ((Finset.univ.filter fun x => o x = i).card : ℝ) ≤ q := by
      rw [hfib]
      push_cast
      calc _ ≤ ∑ j, q * (w j * ((if (t j).1 = i then 1 else 0) + (if (t j).2.1 = i then 1 else 0) +
            (if (t j).2.2 = i then 1 else 0))) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have h1 : (c j : ℝ) ≤ w j * q := Nat.floor_le (mul_nonneg (hw j) (Nat.cast_nonneg _))
            rw [← mul_assoc, mul_comm (q : ℝ)]
            refine mul_le_mul_of_nonneg_right h1 ?_
            positivity
        _ = q := by rw [← Finset.mul_sum, hs, mul_one]
    exact_mod_cast this
  have hcard : Fintype.card Ω = ∑ j, c j := by simp [Ω]
  have hw3 : 3 * ∑ j, w j = Fintype.card ι := by
    have h1 : ∑ i, ∑ j, w j * ((if (t j).1 = i then 1 else 0) + (if (t j).2.1 = i then 1 else 0) +
        (if (t j).2.2 = i then 1 else 0)) = (Fintype.card ι : ℝ) := by
      rw [Finset.sum_congr rfl fun i _ => hs i]
      simp
    rw [← h1, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  refine ⟨Fintype.card Ω, o, hq, ?_, ?_, ?_⟩
  · rw [hcard]
    push_cast
    have h1 : ∑ j, (w j * q - 1) ≤ ∑ j, (c j : ℝ) :=
      Finset.sum_le_sum fun j _ => (Nat.sub_one_lt_floor _).le
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at h1
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h1
    have h2 : (Fintype.card J : ℝ) ≤ Fintype.card ι + 1 := by exact_mod_cast hJ
    have h3 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hι
    have h4 : 3 * ((∑ j, w j) * q) = q * Fintype.card ι := by rw [← hw3]; ring
    linarith
  · have h1 : (∑ i : ι, (Finset.univ.filter fun x => o x = i).card) =
        (Finset.univ : Finset (Fin (Fintype.card Ω) × Fin 3)).card :=
      (Finset.card_eq_sum_card_fiberwise fun x _ => Finset.mem_coe.2 (Finset.mem_univ (o x))).symm
    have h2 := Finset.sum_le_card_nsmul Finset.univ (fun i => (Finset.univ.filter fun x => o x = i).card)
      q fun i _ => hq i
    rw [h1] at h2
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul] at h2
    have h3 : 3 * Fintype.card Ω ≤ q * Fintype.card ι := by
      rw [Nat.mul_comm 3, Nat.mul_comm q]
      exact h2
    exact_mod_cast h3
  · intro x a b hab
    obtain ⟨h1, h2, h3⟩ := ht (f.symm x).1
    show R.Adj (co (t (f.symm x).1) a) (co (t (f.symm x).1) b)
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | skip
    · exact h1
    · exact h3
    · exact h1.symm
    · exact h2
    · exact h3.symm
    · exact h2.symm

set_option maxHeartbeats 1000000 in
/-- Clusters of the blow-up: slicing and cleaning. -/
theorem blow1 {α ι : Type} [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph α) [DecidableRel G.Adj] (R : SimpleGraph ι) (U : ι → Finset α)
    (ε ε' d σ₁ : ℝ) (q u m' m r : ℕ) (hU : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hUc : ∀ i, q * m' ≤ (U i).card ∧ (U i).card ≤ u + 1)
    (hR : ∀ i j, R.Adj i j → G.IsUniform ε' (U i) (U j) ∧ d ≤ (G.edgeDensity (U i) (U j) : ℝ))
    (o : Fin r × Fin 3 → ι) (o1 : ∀ i, (Finset.univ.filter fun x => o x = i).card ≤ q)
    (o4 : ∀ x a b, a ≠ b → R.Adj (o (x, a)) (o (x, b)))
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hε' : 0 < ε') (he1 : ε' ≤ ε / 4) (he2 : ε' ≤ d / 4) (hd : 0 < d)
    (hb : ((u : ℝ) + 1) * ε' ≤ σ₁ * m') (hbm : ((u : ℝ) + 1) * ε' ≤ m * ε) (hσ1 : σ₁ ≤ 1)
    (hm' : 0 < m') (hm : (m : ℝ) + 2 * (σ₁ * m') ≤ m') (hmd : (m' : ℝ) - m ≤ d / 8 * m') :
    ∃ V : Fin r × Fin 3 → Finset α, (∀ x, (V x).card = m) ∧
      (∀ x y, x ≠ y → Disjoint (V x) (V y)) ∧
      (∀ x y, R.Adj (o x) (o y) → G.IsUniform ε (V x) (V y) ∧
        d / 2 ≤ (G.edgeDensity (V x) (V y) : ℝ)) ∧
      ∀ x a b, a ≠ b → ∀ v ∈ V (x, a), d / 2 * (m : ℝ) ≤ ((V (x, b)).filter (G.Adj v)).card := by
  classical
  obtain ⟨s, hs⟩ := slots o q o1
  choose P hP hPd using fun i => blocks (U i) q m' (hUc i).1
  let Y : Fin r × Fin 3 → Finset α := fun x => P (o x) (s x)
  have hYU : ∀ x, Y x ⊆ U (o x) := fun x => (hP _ _).1
  have hYc : ∀ x, (Y x).card = m' := fun x => (hP _ _).2
  have hYd : ∀ x y, x ≠ y → Disjoint (Y x) (Y y) := by
    intro x y hxy
    by_cases h : o x = o y
    · have h1 : s x ≠ s y := fun h' => hxy (hs x y h h')
      show Disjoint (P (o x) (s x)) (P (o y) (s y))
      rw [h]
      exact hPd _ _ _ h1
    · exact (hU _ _ h).mono (hYU x) (hYU y)
  have hm0 : (0 : ℝ) < m' := Nat.cast_pos.2 hm'
  have hUe : ∀ i, ((U i).card : ℝ) * ε' ≤ ((u : ℝ) + 1) * ε' := fun i =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast (hUc i).2) hε'.le
  have hUm : ∀ i, ((U i).card : ℝ) * ε' ≤ m' := fun i =>
    ((hUe i).trans hb).trans (mul_le_of_le_one_left hm0.le hσ1)
  let At : Fin r × Fin 3 → Fin 3 → Finset α := fun x b => (Y x).filter fun a =>
    (((Y (x.1, b)).filter (G.Adj a)).card : ℝ) < (d - ε') * (Y (x.1, b)).card
  have hAt : ∀ x b, x.2 ≠ b → ((At x b).card : ℝ) ≤ σ₁ * m' := by
    intro x b hxb
    have h1 := hR _ _ (o4 x.1 x.2 b hxb)
    refine atyp G (U (o x)) (U (o (x.1, b))) (Y x) (Y (x.1, b)) ε' d (σ₁ * m') hε' (by linarith)
      (hYU _) (hYU _) ((hUe _).trans hb) ?_ ?_ h1.1 h1.2
    · rw [hYc]
      exact hUm _
    · rw [hYc]
      exact hm'
  let Ab : Fin r × Fin 3 → Finset α := fun x => (Finset.univ.erase x.2).biUnion fun b => At x b
  have hAb : ∀ x, ((Ab x).card : ℝ) ≤ 2 * (σ₁ * m') := by
    intro x
    have h1 : ((Ab x).card : ℝ) ≤ ∑ b ∈ Finset.univ.erase x.2, ((At x b).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    refine h1.trans ?_
    have h2 := Finset.sum_le_card_nsmul (Finset.univ.erase x.2) (fun b => ((At x b).card : ℝ))
      (σ₁ * m') fun b hb => hAt x b (Finset.ne_of_mem_erase hb).symm
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), nsmul_eq_mul] at h2
    simpa using h2
  have hV : ∀ x, ∃ V ⊆ Y x \ Ab x, V.card = m := by
    intro x
    apply Finset.exists_subset_card_eq
    have h1 : (Y x).card ≤ (Y x \ Ab x).card + (Ab x).card := by
      have := Finset.card_le_card_sdiff_add_card (s := Y x) (t := Ab x)
      exact this
    rw [hYc] at h1
    have h1' : (m' : ℝ) ≤ (Y x \ Ab x).card + (Ab x).card := by exact_mod_cast h1
    have : (m : ℝ) ≤ (Y x \ Ab x).card := by linarith [hAb x]
    exact_mod_cast this
  choose V hV1 hV2 using hV
  have hVY : ∀ x, V x ⊆ Y x := fun x => (hV1 x).trans Finset.sdiff_subset
  refine ⟨V, hV2, fun x y hxy => (hYd x y hxy).mono (hVY x) (hVY y), ?_, ?_⟩
  · intro x y hxy
    obtain ⟨h1, h2⟩ := hR _ _ hxy
    refine slice2 G _ _ _ _ ε ε' d he1 hε1 he2 ((hVY x).trans (hYU x)) ((hVY y).trans (hYU y))
      ?_ ?_ h1 h2 hd hε
    · rw [hV2]
      exact (hUe _).trans hbm
    · rw [hV2]
      exact (hUe _).trans hbm
  · intro x a b hab v hv
    have h1 := Finset.mem_sdiff.1 (hV1 _ hv)
    have h2 : (d - ε') * (m' : ℝ) ≤ ((Y (x, b)).filter (G.Adj v)).card := by
      by_contra h
      refine h1.2 (Finset.mem_biUnion.2 ⟨b, Finset.mem_erase.2 ⟨Ne.symm hab, Finset.mem_univ _⟩,
        Finset.mem_filter.2 ⟨h1.1, ?_⟩⟩)
      rw [hYc]
      exact not_le.1 h
    have h3 : (Y (x, b)).filter (G.Adj v) ⊆ (V (x, b)).filter (G.Adj v) ∪ (Y (x, b) \ V (x, b)) := by
      intro z hz
      obtain ⟨z1, z2⟩ := Finset.mem_filter.1 hz
      by_cases hzV : z ∈ V (x, b)
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hzV, z2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨z1, hzV⟩)
    have h4 : (((Y (x, b)).filter (G.Adj v)).card : ℝ) ≤ ((V (x, b)).filter (G.Adj v)).card +
        (Y (x, b) \ V (x, b)).card := by
      exact_mod_cast (Finset.card_le_card h3).trans (Finset.card_union_le _ _)
    have h5 : ((Y (x, b) \ V (x, b)).card : ℝ) + m = m' := by
      have := Finset.card_sdiff_add_card_eq_card (hVY (x, b))
      rw [hYc, hV2] at this
      exact_mod_cast this
    have h6 : ε' * m' ≤ d / 4 * m' := mul_le_mul_of_nonneg_right he2 hm0.le
    have h7 : d * (m : ℝ) ≤ d * m' := by
      refine mul_le_mul_of_nonneg_left ?_ hd.le
      have : 0 ≤ ((u : ℝ) + 1) * ε' := by positivity
      linarith
    have h8 : 0 < d * m' := by positivity
    linarith

set_option maxHeartbeats 1000000 in
/-- Degrees and edges of the blow-up of the cluster graph. -/
theorem blow2 {ι : Type} [Fintype ι] [DecidableEq ι] (R : SimpleGraph ι) [DecidableRel R.Adj]
    (κ g a : ℝ) (q r : ℕ) (o : Fin r × Fin 3 → ι)
    (o1 : ∀ i, (Finset.univ.filter fun x => o x = i).card ≤ q)
    (o2 : ((q : ℝ) - 6) * Fintype.card ι ≤ 3 * r) (o3 : 3 * (r : ℝ) ≤ q * Fintype.card ι)
    (hq : 6 < q) (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 1000) (hg : 0 < g)
    (ha : (1 + 3 * a) * q ≤ (1 + κ) * (q - 6))
    (hκ2 : κ / 9 ≤ g / 4 * (g / 8) ^ 2)
    (hκ3 : (1 / 3 - 3 * g / 8 + g / 8) * q ≤ (1 - 100 * κ) * (q - 6) / 3)
    (hd : ∀ i, (2 / 3 - a) * (Fintype.card ι : ℝ) ≤ (Finset.univ.filter fun j => R.Adj i j).card)
    (hne : ∀ S : Finset ι, (1 / 3 - 3 * g / 8) * (Fintype.card ι : ℝ) ≤ S.card →
      g / 4 * (Fintype.card ι : ℝ) ^ 2 ≤ ((S ×ˢ S).filter fun p => R.Adj p.1 p.2).card) :
    (∀ x, (2 - κ) * (r : ℝ) ≤ (Finset.univ.filter fun y => R.Adj (o x) (o y)).card) ∧
    ∀ S : Finset (Fin r × Fin 3), (1 - 100 * κ) * (r : ℝ) ≤ S.card →
      κ * (r : ℝ) ^ 2 ≤ ((S ×ˢ S).filter fun p => R.Adj (o p.1) (o p.2)).card := by
  classical
  have hq0 : (6 : ℝ) < q := by exact_mod_cast hq
  have hk0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hcι : (Fintype.card ι : ℝ) = (Finset.univ : Finset ι).card := by rw [Finset.card_univ]
  generalize hkdef : (Fintype.card ι : ℝ) = k at *
  constructor
  · intro x
    let Nn := Finset.univ.filter fun j => ¬ R.Adj (o x) j
    have h1 : ((Finset.univ.filter fun y => ¬ R.Adj (o x) (o y)).card : ℝ) ≤ q * Nn.card := by
      have := Finset.card_le_mul_card_image_of_maps_to (f := o)
        (s := Finset.univ.filter fun y => ¬ R.Adj (o x) (o y)) (t := Nn)
        (fun y hy => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hy).2⟩) q
        fun i _ => (Finset.card_le_card (Finset.filter_subset_filter _
          (Finset.subset_univ _))).trans (o1 i)
      exact_mod_cast this
    have h2 : ((Finset.univ.filter fun j => R.Adj (o x) j).card : ℝ) + Nn.card = k := by
      rw [hcι]
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
        (fun j => R.Adj (o x) j)
    have h3 : ((Finset.univ.filter fun y => R.Adj (o x) (o y)).card : ℝ) +
        (Finset.univ.filter fun y => ¬ R.Adj (o x) (o y)).card = r * 3 := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin r × Fin 3)))
        (fun y => R.Adj (o x) (o y))
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at this
      exact_mod_cast this
    have h4 := hd (o x)
    have h5 : (Nn.card : ℝ) ≤ (1 / 3 + a) * k := by linarith
    have h6 : (q : ℝ) * Nn.card ≤ q * ((1 / 3 + a) * k) :=
      mul_le_mul_of_nonneg_left h5 (by linarith)
    have h7 := mul_le_mul_of_nonneg_right ha hk0
    have h8 := mul_le_mul_of_nonneg_left o2 (by linarith : 0 ≤ 1 + κ)
    linarith
  · intro S hS
    let sz : ι → Finset (Fin r × Fin 3) := fun i => S.filter fun x => o x = i
    let H := Finset.univ.filter fun i => g / 8 * q ≤ ((sz i).card : ℝ)
    have hsz : ∀ i, ((sz i).card : ℝ) ≤ q := fun i => by
      exact_mod_cast (Finset.card_le_card (Finset.filter_subset_filter _
        (Finset.subset_univ _))).trans (o1 i)
    have h1 : (S.card : ℝ) ≤ q * H.card + g / 8 * q * k := by
      have e1 : S.card = ∑ i, (sz i).card :=
        Finset.card_eq_sum_card_fiberwise fun x _ => Finset.mem_coe.2 (Finset.mem_univ (o x))
      rw [e1]
      push_cast
      have e2 : ∀ i ∈ (Finset.univ : Finset ι), ((sz i).card : ℝ) ≤
          (if i ∈ H then (q : ℝ) else 0) + g / 8 * q := by
        intro i _
        by_cases hi : i ∈ H
        · rw [if_pos hi]
          have : 0 ≤ g / 8 * q := by positivity
          linarith [hsz i]
        · rw [if_neg hi, zero_add]
          by_contra h
          exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, (not_le.1 h).le⟩)
      refine (Finset.sum_le_sum e2).trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.sum_filter, Finset.sum_const,
        Finset.filter_mem_eq_inter, Finset.univ_inter, nsmul_eq_mul, nsmul_eq_mul, ← hcι]
      ring
    have h2 : (1 / 3 - 3 * g / 8) * k ≤ H.card := by
      have e1 : ((1 / 3 - 3 * g / 8) * k) * q ≤ H.card * q := by
        have a1 := mul_le_mul_of_nonneg_right hκ3 hk0
        have a2 := mul_le_mul_of_nonneg_left o2 (by linarith : 0 ≤ (1 - 100 * κ) / 3)
        linarith
      exact le_of_mul_le_mul_right e1 (by linarith)
    have h3 := hne H h2
    let ER := (H ×ˢ H).filter fun p => R.Adj p.1 p.2
    let PP := (S ×ˢ S).filter fun p => R.Adj (o p.1) (o p.2)
    have h4 : ∑ p ∈ ER, ((sz p.1).card * (sz p.2).card) ≤ PP.card := by
      have e1 : ∀ p ∈ ER, (sz p.1 ×ˢ sz p.2).card = (sz p.1).card * (sz p.2).card :=
        fun p _ => Finset.card_product _ _
      rw [← Finset.sum_congr rfl e1, ← Finset.card_biUnion]
      · refine Finset.card_le_card (Finset.biUnion_subset.2 fun p hp x hx => ?_)
        obtain ⟨x1, x2⟩ := Finset.mem_product.1 hx
        obtain ⟨x3, x4⟩ := Finset.mem_filter.1 x1
        obtain ⟨x5, x6⟩ := Finset.mem_filter.1 x2
        refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨x3, x5⟩, ?_⟩
        rw [x4, x6]
        exact (Finset.mem_filter.1 hp).2
      · intro p _ p' _ hpp
        rw [Function.onFun, Finset.disjoint_left]
        intro x hx hx'
        obtain ⟨x1, x2⟩ := Finset.mem_product.1 hx
        obtain ⟨y1, y2⟩ := Finset.mem_product.1 hx'
        exact hpp (Prod.ext ((Finset.mem_filter.1 x1).2.symm.trans (Finset.mem_filter.1 y1).2)
          ((Finset.mem_filter.1 x2).2.symm.trans (Finset.mem_filter.1 y2).2))
    have h5 : (ER.card : ℝ) * ((g / 8 * q) * (g / 8 * q)) ≤ PP.card := by
      have e1 := Finset.card_nsmul_le_sum ER
        (fun p => ((sz p.1).card : ℝ) * (sz p.2).card) ((g / 8 * q) * (g / 8 * q)) (by
          intro p hp
          obtain ⟨p1, p2⟩ := Finset.mem_product.1 (Finset.mem_filter.1 hp).1
          have c1 := (Finset.mem_filter.1 p1).2
          have c2 := (Finset.mem_filter.1 p2).2
          exact mul_le_mul c1 c2 (by positivity) (Nat.cast_nonneg _))
      rw [nsmul_eq_mul] at e1
      refine e1.trans ?_
      exact_mod_cast h4
    have h6 : (3 * (r : ℝ)) ^ 2 ≤ (q * k) ^ 2 := pow_le_pow_left₀ (by positivity) o3 2
    have h7 : κ / 9 * (3 * (r : ℝ)) ^ 2 ≤ g / 4 * (g / 8) ^ 2 * (q * k) ^ 2 :=
      mul_le_mul hκ2 h6 (by positivity) (by positivity)
    have h8 : g / 4 * k ^ 2 * ((g / 8 * q) * (g / 8 * q)) ≤ ER.card * ((g / 8 * q) * (g / 8 * q)) :=
      mul_le_mul_of_nonneg_right h3 (by positivity)
    show κ * (r : ℝ) ^ 2 ≤ PP.card
    linarith

theorem numA (N k K u q m m' r e σ σ₁ : ℝ) (he : 0 < e) (he1 : e ≤ 1) (hσ : 0 < σ) (hs : 0 < σ₁)
    (h1 : N ≤ k * (u + 1)) (h2 : u + 1 ≤ q * (m' + 1)) (h3 : 1 ≤ σ₁ * m')
    (h4 : (1 - 3 * σ₁) * m' ≤ m) (h5 : (q - 6) * K ≤ 3 * r) (h6 : (1 - σ) * k ≤ K)
    (h7 : 100 ≤ e * q) (h8 : σ ≤ e / 20) (h9 : σ₁ ≤ e / 40) (hk : 0 ≤ k) (hq : 6 < q)
    (hm' : 0 < m') (hm : 0 ≤ m) : N - 3 * r * m ≤ e * N := by
  have hq0 : 0 < q := by linarith
  have hX : 0 ≤ k * q * m' := by positivity
  have a1 : N ≤ (1 + σ₁) * (k * q * m') := by
    have b1 : k * (u + 1) ≤ k * (q * (m' + σ₁ * m')) :=
      mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left (by linarith) hq0.le)) hk
    calc N ≤ _ := h1.trans b1
      _ = _ := by ring
  have a2 : (1 - 6 / 100 * e) * q ≤ q - 6 := by linarith
  have a3 : (1 - 6 / 100 * e) * q * ((1 - σ) * k) ≤ (q - 6) * K :=
    mul_le_mul a2 h6 (mul_nonneg (by linarith) hk) (by linarith)
  have a4 : (1 - 6 / 100 * e) * q * ((1 - σ) * k) * ((1 - 3 * σ₁) * m') ≤ 3 * r * m := by
    refine mul_le_mul (a3.trans h5) h4 (mul_nonneg (by linarith) hm'.le) ?_
    refine le_trans ?_ (a3.trans h5)
    exact mul_nonneg (mul_nonneg (by linarith) hq0.le) (mul_nonneg (by linarith) hk)
  have a5 : 1 - 6 / 100 * e - σ - 3 * σ₁ ≤ (1 - 6 / 100 * e) * (1 - σ) * (1 - 3 * σ₁) := by
    have b1 : 1 - 6 / 100 * e - σ ≤ (1 - 6 / 100 * e) * (1 - σ) := by
      have : 0 ≤ e * σ := by positivity
      linarith
    have b2 : (1 - 6 / 100 * e) * (1 - σ) ≤ 1 := by
      have : (1 - 6 / 100 * e) * (1 - σ) ≤ 1 * 1 :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
      linarith
    have b3 : (1 - 6 / 100 * e) * (1 - σ) * (3 * σ₁) ≤ 1 * (3 * σ₁) :=
      mul_le_mul_of_nonneg_right b2 (by linarith)
    linarith
  have a6 := mul_le_mul_of_nonneg_right a5 hX
  have a7 : (1 - e) * N ≤ (1 - e) * ((1 + σ₁) * (k * q * m')) :=
    mul_le_mul_of_nonneg_left a1 (by linarith)
  have a8 : (1 - e) * (1 + σ₁) ≤ 1 - 6 / 100 * e - σ - 3 * σ₁ := by
    have : 0 ≤ e * σ₁ := by positivity
    linarith
  have a9 := mul_le_mul_of_nonneg_right a8 hX
  linarith

theorem numB (g κ e : ℝ) (hg : 0 < g) (hg1 : g ≤ 1 / 8) (hκ : κ = g ^ 3 / 100) (he : 0 < e) :
    0 < κ ∧ κ ≤ g / 6400 ∧ ∃ q : ℕ, 6 < q ∧ 100 ≤ e * q ∧
      (∀ a, a ≤ κ / 10 → (1 + 3 * a) * q ≤ (1 + κ) * (q - 6)) ∧
      κ / 9 ≤ g / 4 * (g / 8) ^ 2 ∧
      (1 / 3 - 3 * g / 8 + g / 8) * q ≤ (1 - 100 * κ) * (q - 6) / 3 := by
  have h0 : 0 < κ := by rw [hκ]; positivity
  have h1 : κ ≤ g / 6400 := by
    have b1 : g ^ 2 ≤ (1 / 8) ^ 2 := pow_le_pow_left₀ hg.le hg1 2
    have b2 := mul_le_mul_of_nonneg_left b1 hg.le
    rw [hκ]
    linarith
  obtain ⟨q, hq⟩ := exists_nat_ge (60 / κ + 100 / e)
  have q1 : 60 ≤ κ * q := by
    have : 60 / κ ≤ q := le_trans (by linarith [show 0 < 100 / e by positivity]) hq
    rw [div_le_iff₀ h0] at this
    linarith
  have q2 : 100 ≤ e * q := by
    have : 100 / e ≤ q := le_trans (by linarith [show 0 < 60 / κ by positivity]) hq
    rw [div_le_iff₀ he] at this
    linarith
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have q3 : κ * q ≤ g / 6400 * q := mul_le_mul_of_nonneg_right h1 q0
  refine ⟨h0, h1, q, ?_, q2, ?_, ?_, ?_⟩
  · have : (6 : ℝ) < q := by
      have := mul_le_mul_of_nonneg_right (show κ ≤ 1 by linarith) q0
      linarith
    exact_mod_cast this
  · intro a ha
    have := mul_le_mul_of_nonneg_right ha q0
    linarith
  · rw [hκ]
    have : 0 < g ^ 3 := by positivity
    linarith
  · linarith

set_option maxHeartbeats 2000000 in
theorem absc (g : ℝ) (hg : 0 < g) (hg1 : g ≤ 1 / 8) : ∃ κ d : ℝ, 0 < κ ∧ κ ≤ 1 / 1000 ∧ 0 < d ∧
    ∀ e : ℝ, 0 < e → e ≤ 1 → ∃ r₀ : ℕ, ∀ m₁ : ℕ, ∃ N₀ : ℕ, ∀ {α : Type} [Fintype α] [DecidableEq α]
      (G : SimpleGraph α) [DecidableRel G.Adj], N₀ ≤ Fintype.card α →
      (∀ v, 2 / 3 * (Fintype.card α : ℝ) - 1 ≤ (Finset.univ.filter fun w => G.Adj v w).card) →
      (∀ S : Finset α, (1 / 3 - g) * (Fintype.card α : ℝ) ≤ S.card →
        g * (Fintype.card α : ℝ) ^ 2 ≤ ((S ×ˢ S).filter fun p => G.Adj p.1 p.2).card) →
      ∃ (r m : ℕ) (V : Fin r × Fin 3 → Finset α) (R : SimpleGraph (Fin r × Fin 3))
        (_ : DecidableRel R.Adj), r * 3 ≤ r₀ ∧ m₁ ≤ m ∧ (∀ x, (V x).card = m) ∧
        (∀ x y, x ≠ y → Disjoint (V x) (V y)) ∧
        ((Finset.univ.filter fun v => ∀ x, v ∉ V x).card : ℝ) ≤ e * Fintype.card α ∧
        (∀ x y, R.Adj x y → G.IsUniform e (V x) (V y) ∧ d ≤ (G.edgeDensity (V x) (V y) : ℝ)) ∧
        (∀ x a b, a ≠ b → R.Adj (x, a) (x, b) ∧
          ∀ v ∈ V (x, a), d * (m : ℝ) ≤ ((V (x, b)).filter (G.Adj v)).card) ∧
        (∀ x, (2 - κ) * (r : ℝ) ≤ (Finset.univ.filter fun y => R.Adj x y).card) ∧
        ∀ S : Finset (Fin r × Fin 3), (1 - 100 * κ) * (r : ℝ) ≤ S.card →
          κ * (r : ℝ) ^ 2 ≤ ((S ×ˢ S).filter fun p => R.Adj p.1 p.2).card := by
  classical
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = g ^ 3 / 100 := ⟨_, rfl⟩
  obtain ⟨h0, h1, -⟩ := numB g κ 1 hg hg1 hκ one_pos
  refine ⟨κ, κ / 40 / 2, h0, by linarith, by positivity, fun e he he1 => ?_⟩
  obtain ⟨-, -, q, hq6, hqe, hqa, hκ2, hκ3⟩ := numB g κ e hg hg1 hκ he
  have hq6' : (6 : ℝ) < q := by exact_mod_cast hq6
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = min (κ / 120) (e / 20) := ⟨_, rfl⟩
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  have hσ1 : σ ≤ κ / 120 := by rw [hσ]; exact min_le_left _ _
  have hσ2 : σ ≤ e / 20 := by rw [hσ]; exact min_le_right _ _
  obtain ⟨σ₁, hs⟩ : ∃ σ₁, σ₁ = min (κ / 40 / 32) (e / 40) := ⟨_, rfl⟩
  have hs0 : 0 < σ₁ := by rw [hs]; positivity
  have hs1 : σ₁ ≤ κ / 40 / 32 := by rw [hs]; exact min_le_left _ _
  have hs2 : σ₁ ≤ e / 40 := by rw [hs]; exact min_le_right _ _
  obtain ⟨ε', hε⟩ : ∃ ε', ε' = σ₁ / (2 * q) := ⟨_, rfl⟩
  have hε0 : 0 < ε' := by rw [hε]; positivity
  have hεq : 2 * q * ε' = σ₁ := by rw [hε]; field_simp
  have hε1 : ε' ≤ σ₁ := by
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 * q by linarith) hε0.le
    linarith
  obtain ⟨T, hT⟩ := regA (κ / 40) (σ ^ 2) ε' (by positivity) hε0 1 one_pos
  refine ⟨q * T, fun m₁ => ?_⟩
  obtain ⟨M, hM⟩ := exists_nat_ge (1 / σ₁ + 1 / σ + 2 * m₁ + 1)
  have p1 : 0 < 1 / σ₁ := by positivity
  have p2 : 0 < 1 / σ := by positivity
  have p3 : (0 : ℝ) ≤ m₁ := Nat.cast_nonneg _
  obtain ⟨L, hL⟩ := exists_nat_ge (1 / (κ / 40))
  refine ⟨T * (q * M) + T + L, fun {α} _ _ G _ hN hdeg hne => ?_⟩
  obtain ⟨k, U, R, Bad, hk1, hkT, hUd, hUcov, hUc, hR, hB, hBad⟩ := hT G (by omega)
  set u := Fintype.card α / k with hu
  have huM : q * M ≤ u := by
    rw [hu, Nat.le_div_iff_mul_le hk1]
    calc q * M * k ≤ q * M * T := Nat.mul_le_mul_left _ hkT
      _ = T * (q * M) := Nat.mul_comm _ _
      _ ≤ _ := by omega
  have hq0 : 0 < q := by omega
  have hmM : M ≤ u / q := by
    rw [Nat.le_div_iff_mul_le hq0, Nat.mul_comm]
    exact huM
  have hq1 : (1 : ℝ) ≤ q := by linarith
  have hM' : (M : ℝ) ≤ ((u / q : ℕ) : ℝ) := by exact_mod_cast hmM
  have huσ : 1 / σ ≤ u := by
    have : (q : ℝ) * M ≤ u := by exact_mod_cast huM
    have h' := mul_le_mul_of_nonneg_right hq1 (Nat.cast_nonneg (α := ℝ) M)
    linarith
  have hN0 : 1 ≤ κ / 40 * (Fintype.card α : ℝ) := by
    have : (L : ℝ) ≤ Fintype.card α := by exact_mod_cast (by omega : L ≤ Fintype.card α)
    have h' : 1 / (κ / 40) ≤ (Fintype.card α : ℝ) := hL.trans this
    rw [div_le_iff₀ (by positivity)] at h'
    linarith
  have hu1 : 1 ≤ σ * u := by
    rw [div_le_iff₀ hσ0] at huσ
    linarith
  have hσg : σ ^ 2 ≤ σ := by
    rw [sq]
    exact mul_le_of_le_one_left hσ0.le (by linarith)
  obtain ⟨K, hK1, hK2, hK3⟩ := core G (κ / 40) σ (κ / 40) g hσ0 (by linarith) (by positivity)
    (by linarith) (by linarith) (by linarith) (by positivity) (by linarith) k u hk1 U R Bad hUd
    hUcov hUc (by linarith) hB hBad (fun v => by linarith [hdeg v]) hne
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk1
  have hKk : (K.card : ℝ) ≤ k := by
    have := Finset.card_le_univ K
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have hKpos : 0 < K.card := by
    have : (0 : ℝ) < K.card := lt_of_lt_of_le (mul_pos (by linarith) hk0) hK1
    exact_mod_cast this
  let Rι : SimpleGraph K := R.comap Subtype.val
  have hcι : Fintype.card K = K.card := Fintype.card_coe K
  obtain ⟨a, ha⟩ : ∃ a, a = κ / 40 + κ / 40 + 3 * σ := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  have ha1 : a ≤ κ / 10 := by rw [ha]; linarith
  have hdι : ∀ i : K, (2 / 3 - a) * (Fintype.card K : ℝ) ≤
      (Finset.univ.filter fun j => Rι.Adj i j).card := by
    intro i
    have e1 : (Finset.univ.filter fun j => Rι.Adj i j).card = (K.filter fun j => R.Adj i j).card := by
      refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_filter.2 ⟨j.2, (Finset.mem_filter.1 hj).2⟩
      · intro j _ j' _ h
        exact Subtype.ext h
      · intro j hj
        obtain ⟨j1, j2⟩ := Finset.mem_filter.1 hj
        exact ⟨⟨j, j1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, j2⟩, rfl⟩
    rw [e1, hcι, ha]
    exact (mul_le_mul_of_nonneg_left hKk (by linarith)).trans (hK2 i.1 i.2)
  have hnι : ∀ S : Finset K, (1 / 3 - 3 * g / 8) * (Fintype.card K : ℝ) ≤ S.card →
      g / 4 * (Fintype.card K : ℝ) ^ 2 ≤ ((S ×ˢ S).filter fun p => Rι.Adj p.1 p.2).card := by
    intro S hS
    have e1 := hK3 (S.map (Function.Embedding.subtype _)) (by
      rw [Finset.card_map]
      refine le_trans ?_ hS
      rw [hcι]
      have b1 := mul_le_mul_of_nonneg_left hK1 (show 0 ≤ 1 / 3 - 3 * g / 8 by linarith)
      have b2 : (1 / 3 - 3 * g / 8) * σ ≤ g / 8 := by
        have := mul_le_mul_of_nonneg_right (show 1 / 3 - 3 * g / 8 ≤ 1 by linarith) hσ0.le
        linarith
      have b3 := mul_le_mul_of_nonneg_right b2 hk0.le
      linarith)
    have e2 : (((S.map (Function.Embedding.subtype _)) ×ˢ (S.map (Function.Embedding.subtype _))).filter
        fun p => R.Adj p.1 p.2).card ≤ ((S ×ˢ S).filter fun p => Rι.Adj p.1 p.2).card := by
      refine Finset.card_le_card_of_surjOn (fun p => (p.1.1, p.2.1)) ?_
      intro p hp
      obtain ⟨p1, p2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hp)
      obtain ⟨p3, p4⟩ := Finset.mem_product.1 p1
      obtain ⟨x, hx, hx'⟩ := Finset.mem_map.1 p3
      obtain ⟨y, hy, hy'⟩ := Finset.mem_map.1 p4
      refine ⟨(x, y), Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hx, hy⟩, ?_⟩),
        Prod.ext hx' hy'⟩
      show R.Adj x.1 y.1
      rw [← hx', ← hy'] at p2
      exact p2
    have e3 : (K.card : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hKk 2
    have e4 := mul_le_mul_of_nonneg_left e3 (show 0 ≤ g / 4 by linarith)
    rw [hcι]
    exact (e4.trans e1).trans (by exact_mod_cast e2)
  have hcpos : 0 < Fintype.card K := by rw [hcι]; exact hKpos
  have hcpos' : (0 : ℝ) < Fintype.card K := Nat.cast_pos.2 hcpos
  obtain ⟨J, hJf, t, w, hw, ht, hJ, hsum⟩ := frac Rι a ha0 (by linarith) hdι (by
    intro S hS
    have e1 := hnι S (le_trans (mul_le_mul_of_nonneg_right (by linarith) hcpos'.le) hS)
    have e2 : (0 : ℝ) < ((S ×ˢ S).filter fun p => Rι.Adj p.1 p.2).card :=
      lt_of_lt_of_le (by positivity) e1
    obtain ⟨p, hp⟩ := Finset.card_pos.1 (Nat.cast_pos.1 e2)
    obtain ⟨p1, p2⟩ := Finset.mem_filter.1 hp
    obtain ⟨p3, p4⟩ := Finset.mem_product.1 p1
    exact ⟨p.1, p3, p.2, p4, p2⟩)
  obtain ⟨r, o, o1, o2, o3, o4⟩ := integral Rι J t w hw ht hJ hcpos hsum q
  obtain ⟨m', hm'⟩ : ∃ m', m' = u / q := ⟨_, rfl⟩
  have m1 : (u : ℝ) + 1 ≤ q * (m' + 1) := by
    have := Nat.lt_mul_div_succ u hq0
    rw [← hm'] at this
    exact_mod_cast this
  have m2 : 1 / σ₁ + 1 / σ + 2 * m₁ + 1 ≤ (m' : ℝ) := by
    rw [hm']
    exact hM.trans hM'
  have m3 : 1 ≤ σ₁ * m' := by
    have : 1 / σ₁ ≤ (m' : ℝ) := by linarith
    rw [div_le_iff₀ hs0] at this
    linarith
  have m0 : (0 : ℝ) < m' := by linarith
  obtain ⟨m, hm⟩ : ∃ m, m = ⌊(1 - 2 * σ₁) * (m' : ℝ)⌋₊ := ⟨_, rfl⟩
  have m4 : (m : ℝ) ≤ (1 - 2 * σ₁) * m' := by
    rw [hm]
    exact Nat.floor_le (mul_nonneg (by linarith) m0.le)
  have m5 : (1 - 3 * σ₁) * (m' : ℝ) ≤ m := by
    have := Nat.lt_floor_add_one ((1 - 2 * σ₁) * (m' : ℝ))
    rw [← hm] at this
    linarith
  have m6 : (m' : ℝ) / 2 ≤ m := by
    have := mul_le_mul_of_nonneg_right (show 1 / 2 ≤ 1 - 3 * σ₁ by linarith) m0.le
    linarith
  have hb : ((u : ℝ) + 1) * ε' ≤ σ₁ * m' := by
    have b1 := mul_le_mul_of_nonneg_right m1 hε0.le
    have b2 : (q : ℝ) * (m' + 1) * ε' ≤ q * (m' + m') * ε' :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) hε0.le
    rw [← hεq]
    linarith
  have hUq : ∀ i : K, q * m' ≤ (U i.1).card ∧ (U i.1).card ≤ u + 1 := fun i =>
    ⟨le_trans (by rw [hm']; exact Nat.mul_div_le _ _) (hUc i.1).1, (hUc i.1).2⟩
  obtain ⟨V, hV1, hV2, hV3, hV4⟩ := blow1 G Rι (fun i => U i.1) e ε' (κ / 40) σ₁ q u m' m r
    (fun i j hij => hUd _ _ fun h => hij (Subtype.ext h)) hUq (fun i j hij => hR _ _ hij) o o1 o4
    he he1 hε0 (by linarith) (by linarith) (by positivity) hb
    (hb.trans (by
      have b1 := mul_le_mul_of_nonneg_right hs2 m0.le
      have b2 := mul_le_mul_of_nonneg_right m6 he.le
      have b3 : 0 < e * m' := by positivity
      linarith)) (by linarith) (by exact_mod_cast m0) (by linarith) (by
      have b1 := mul_le_mul_of_nonneg_right hs1 m0.le
      have b3 : 0 < κ * m' := by positivity
      linarith)
  obtain ⟨hD, hE⟩ := blow2 Rι κ g a q r o o1 o2 (by exact_mod_cast o3) hq6 h0 (by linarith) hg
    (hqa a ha1) hκ2 hκ3 hdι hnι
  refine ⟨r, m, V, Rι.comap o, inferInstance, ?_, ?_, hV1, hV2, ?_, hV3, ?_, hD, hE⟩
  · have e1 : (3 * r : ℕ) ≤ q * Fintype.card K := by exact_mod_cast o3
    have e2 : K.card ≤ T := by
      have := Finset.card_le_univ K
      rw [Fintype.card_fin] at this
      exact this.trans hkT
    rw [hcι] at e1
    calc r * 3 = 3 * r := Nat.mul_comm _ _
      _ ≤ _ := e1
      _ ≤ _ := Nat.mul_le_mul_left _ e2
  · have : (m₁ : ℝ) ≤ m := by linarith
    exact_mod_cast this
  · have e1 : (Finset.univ.filter fun v => ∀ x, v ∉ V x) = (Finset.univ.biUnion V)ᶜ := by
      ext v
      simp
    have e2 : (Finset.univ.biUnion V).card = r * 3 * m := by
      rw [Finset.card_biUnion fun x _ y _ hxy => hV2 x y hxy, Finset.sum_congr rfl fun x _ => hV1 x,
        Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        smul_eq_mul]
    have e3 : ((Finset.univ.biUnion V)ᶜ.card : ℝ) + r * 3 * m = Fintype.card α := by
      have := Finset.card_compl_add_card (Finset.univ.biUnion V)
      rw [e2] at this
      exact_mod_cast this
    have e4 : (Fintype.card α : ℝ) ≤ k * (u + 1) := by
      have := Nat.lt_mul_div_succ (Fintype.card α) hk1
      rw [← hu] at this
      exact_mod_cast this.le
    rw [hcι] at o2
    have := numA (Fintype.card α) k K.card u q m m' r e σ σ₁ he he1 hσ0 hs0 e4 m1 m3 m5 o2 hK1 hqe
      hσ2 hs2 hk0.le hq6' m0 (Nat.cast_nonneg _)
    rw [e1]
    linarith
  · intro x a b hab
    exact ⟨o4 x a b hab, hV4 x a b hab⟩

theorem inter_map {α β : Type} [DecidableEq α] [DecidableEq β] (T : SimpleGraph β) [DecidableRel T.Adj]
    (f : α ↪ β) (s t : Finset α) :
    (T.edgeDensity (s.map f) (t.map f)) = ((T.comap f).edgeDensity s t) := by
  have h : (T.interedges (s.map f) (t.map f)).card = ((T.comap f).interedges s t).card := by
    symm
    refine Finset.card_bij (fun p _ => (f p.1, f p.2)) ?_ ?_ ?_
    · intro p hp
      rw [SimpleGraph.mem_interedges_iff] at hp ⊢
      exact ⟨Finset.mem_map_of_mem _ hp.1, Finset.mem_map_of_mem _ hp.2.1, hp.2.2⟩
    · intro p _ p' _ h
      exact Prod.ext (f.injective (congrArg Prod.fst h)) (f.injective (congrArg Prod.snd h))
    · intro p hp
      rw [SimpleGraph.mem_interedges_iff] at hp
      obtain ⟨x, hx, hx'⟩ := Finset.mem_map.1 hp.1
      obtain ⟨y, hy, hy'⟩ := Finset.mem_map.1 hp.2.1
      refine ⟨(x, y), ?_, Prod.ext hx' hy'⟩
      rw [SimpleGraph.mem_interedges_iff]
      refine ⟨hx, hy, ?_⟩
      show T.Adj (f x) (f y)
      rw [hx', hy']
      exact hp.2.2
  rw [SimpleGraph.edgeDensity_def, SimpleGraph.edgeDensity_def, h, Finset.card_map, Finset.card_map]

theorem unif_map {α β : Type} [DecidableEq α] [DecidableEq β] (T : SimpleGraph β) [DecidableRel T.Adj]
    (f : α ↪ β) (s t : Finset α) (ε : ℝ) (h : (T.comap f).IsUniform ε s t) :
    T.IsUniform ε (s.map f) (t.map f) := by
  intro s' hs' t' ht' h1 h2
  obtain ⟨s'', hs, rfl⟩ := Finset.subset_map_iff.1 hs'
  obtain ⟨t'', ht, rfl⟩ := Finset.subset_map_iff.1 ht'
  rw [Finset.card_map, Finset.card_map] at h1 h2
  rw [inter_map, inter_map]
  exact h hs ht h1 h2

theorem nceq {α β : Type} (e : α ≃ β) (p : β → Prop) : {i | p (e i)}.ncard = {x | p x}.ncard := by
  rw [← Set.ncard_image_of_injective _ e.injective]
  congr 1
  ext x
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact hi
  · intro hx
    exact ⟨e.symm x, by simpa using hx, by simp⟩

theorem ncf {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
    {x | p x}.ncard = (Finset.univ.filter p).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp

set_option maxHeartbeats 1000000 in
theorem host : OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
  classical
  intro γ hγ hγ1
  obtain ⟨κ, d, h1, h2, h3, h4⟩ := absc γ hγ hγ1
  refine ⟨κ, d, h1, h2, h3, fun ε hε => ⟨1, one_pos, ?_⟩⟩
  obtain ⟨r₀, h5⟩ := h4 (min ε 1) (by positivity) (min_le_right _ _)
  refine ⟨r₀, fun m₁ => ?_⟩
  obtain ⟨N₀, h6⟩ := h5 m₁
  obtain ⟨L, hL⟩ := exists_nat_ge (1 / γ)
  refine ⟨2 * N₀ + L + 2, fun n hn T _ A _ hA hdeg hne => ?_⟩
  let f : {v : Fin n // v ∉ A} ↪ Fin n := Function.Embedding.subtype _
  have hc : Fintype.card {v : Fin n // v ∉ A} + A.card = n := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
    have := Finset.card_le_univ A
    rw [Fintype.card_fin] at this
    omega
  have hcR : (Fintype.card {v : Fin n // v ∉ A} : ℝ) + A.card = n := by exact_mod_cast hc
  have hAR : 4 * (A.card : ℝ) ≤ n + 1 := by exact_mod_cast hA
  have hnL : 1 ≤ γ * n := by
    have : (L : ℝ) ≤ n := by exact_mod_cast (by omega : L ≤ n)
    have h' := hL.trans this
    rw [div_le_iff₀ hγ] at h'
    linarith
  have hfA : ∀ x, f x ∉ A := fun x => x.2
  obtain ⟨r, m, V, R, hRd, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := h6 (T.comap f) (by omega) (by
    intro v
    have e1 : (Finset.univ.filter fun w => (T.comap f).Adj v w).card =
        Finset.card {b | b ∉ A ∧ T.Adj (f v) b} := by
      refine Finset.card_bij (fun w _ => f w) ?_ ?_ ?_
      · intro w hw
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hfA w, (Finset.mem_filter.1 hw).2⟩
      · intro w _ w' _ h
        exact f.injective h
      · intro b hb
        obtain ⟨-, b1, b2⟩ := Finset.mem_filter.1 hb
        exact ⟨⟨b, b1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, b2⟩, rfl⟩
    have e2 := hdeg (f v) (hfA v)
    rw [← e1] at e2
    have e3 : 3 * (n : ℝ) ≤ 4 * ((Finset.univ.filter fun w => (T.comap f).Adj v w).card + A.card) + 1 := by
      exact_mod_cast e2
    linarith) (by
    intro S hS
    have e0 : (1 / 4 - γ) * (n : ℝ) ≤ (S.map f).card := by
      rw [Finset.card_map]
      refine le_trans ?_ hS
      have : (3 * (n : ℝ) - 1) / 4 ≤ Fintype.card {v : Fin n // v ∉ A} := by linarith
      have := mul_le_mul_of_nonneg_left this (show 0 ≤ 1 / 3 - γ by linarith)
      linarith
    have e1 := hne (S.map f) (by
      intro v hv
      obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 hv
      exact hfA x) e0
    have e2 : ((S.map f ×ˢ S.map f).filter fun p => T.Adj p.1 p.2).card ≤
        ((S ×ˢ S).filter fun p => (T.comap f).Adj p.1 p.2).card := by
      refine Finset.card_le_card_of_surjOn (fun p => (f p.1, f p.2)) ?_
      intro p hp
      obtain ⟨p1, p2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hp)
      obtain ⟨p3, p4⟩ := Finset.mem_product.1 p1
      obtain ⟨x, hx, hx'⟩ := Finset.mem_map.1 p3
      obtain ⟨y, hy, hy'⟩ := Finset.mem_map.1 p4
      refine ⟨(x, y), Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hx, hy⟩, ?_⟩),
        Prod.ext hx' hy'⟩
      show T.Adj (f x) (f y)
      rw [hx', hy']
      exact p2
    have e3 : (Fintype.card {v : Fin n // v ∉ A} : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) A.card]) 2
    have e4 := mul_le_mul_of_nonneg_left e3 hγ.le
    exact (e4.trans e1.le).trans (by exact_mod_cast e2))
  let e : Fin (r * 3) ≃ Fin r × Fin 3 := finProdFinEquiv.symm
  refine ⟨r * 3, r, m, fun i => (V (e i)).map f, R.comap e, fun i => (e i).1, g1, g2, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨by rw [Finset.card_map, g3], Finset.disjoint_left.2 ?_⟩
    intro v hv
    obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 hv
    exact hfA x
  · intro i j hij
    exact (Finset.disjoint_map f).2 (g4 _ _ fun h => hij (e.injective h))
  · have e1 : {v | v ∉ A ∧ ∀ i, v ∉ (V (e i)).map f} =
        f '' {v | ∀ x, v ∉ V x} := by
      ext v
      constructor
      · rintro ⟨v1, v2⟩
        refine ⟨⟨v, v1⟩, fun x hx => v2 (e.symm x) ?_, rfl⟩
        rw [Equiv.apply_symm_apply]
        exact Finset.mem_map.2 ⟨_, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        refine ⟨hfA x, fun i hi => ?_⟩
        obtain ⟨y, hy, hy'⟩ := Finset.mem_map.1 hi
        rw [f.injective hy'] at hy
        exact hx _ hy
    rw [e1, Set.ncard_image_of_injective _ f.injective, ncf]
    refine g5.trans (mul_le_mul (min_le_left _ _) ?_ (Nat.cast_nonneg _) hε.le)
    linarith [Nat.cast_nonneg (α := ℝ) A.card]
  · intro i j hij
    obtain ⟨u1, u2⟩ := g6 (e i) (e j) hij
    refine ⟨(unif_map T f _ _ _ u1).mono (min_le_left _ _), ?_⟩
    rw [inter_map]
    exact u2
  · intro t
    rw [nceq e fun x => x.1 = t]
    have : {x : Fin r × Fin 3 | x.1 = t} = ({t} : Set (Fin r)) ×ˢ (Set.univ : Set (Fin 3)) := by
      ext x
      simp
    rw [this, Set.ncard_prod, Set.ncard_singleton, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  · intro i j hij hτ
    rcases hx : e i with ⟨x, a⟩
    rcases hy : e j with ⟨y, b⟩
    have hxy : x = y := by
      have : (e i).1 = (e j).1 := hτ
      rw [hx, hy] at this
      exact this
    subst hxy
    have hab : a ≠ b := by
      rintro rfl
      exact hij (e.injective (hx.trans hy.symm))
    obtain ⟨u1, u2⟩ := g7 x a b hab
    refine ⟨?_, ?_⟩
    · show R.Adj (e i) (e j)
      rw [hx, hy]
      exact u1
    · intro v hv
      simp only [hx, hy] at hv ⊢
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 hv
      refine (u2 z hz).trans ?_
      rw [Finset.filter_map, Finset.card_map]
      exact le_of_eq (by congr)
  · intro i
    have := g8 (e i)
    rw [← ncf] at this
    have h' := nceq e fun x => R.Adj (e i) x
    rw [← h'] at this
    exact this
  · intro S hS
    have e1 := g9 (S.map e.toEmbedding) (by rw [Finset.card_map]; exact hS)
    refine e1.trans ?_
    have e2 : {p : Fin (r * 3) × Fin (r * 3) | p.1 ∈ S ∧ p.2 ∈ S ∧ (R.comap e).Adj p.1 p.2}.ncard =
        ((S ×ˢ S).filter fun p => R.Adj (e p.1) (e p.2)).card := by
      rw [ncf]
      congr 1
      ext p
      simp [and_assoc]
    rw [e2]
    have e3 : ((S.map e.toEmbedding ×ˢ S.map e.toEmbedding).filter fun p => R.Adj p.1 p.2).card ≤
        ((S ×ˢ S).filter fun p => R.Adj (e p.1) (e p.2)).card := by
      refine Finset.card_le_card_of_surjOn (fun p => (e p.1, e p.2)) ?_
      intro p hp
      obtain ⟨p1, p2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hp)
      obtain ⟨p3, p4⟩ := Finset.mem_product.1 p1
      obtain ⟨x, hx, hx'⟩ := Finset.mem_map.1 p3
      obtain ⟨y, hy, hy'⟩ := Finset.mem_map.1 p4
      refine ⟨(x, y), Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hx, hy⟩, ?_⟩),
        Prod.ext hx' hy'⟩
      show R.Adj (e x) (e y)
      have hx2 : e x = p.1 := hx'
      have hy2 : e y = p.2 := hy'
      rw [hx2, hy2]
      exact p2
    exact_mod_cast e3


end OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H3_R1_H3_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H3_R1_H3_R1_H2_R1_H2_R1.H2 := OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H3_R1_H3_R1_H2_R1_H2_R1_H2.host
