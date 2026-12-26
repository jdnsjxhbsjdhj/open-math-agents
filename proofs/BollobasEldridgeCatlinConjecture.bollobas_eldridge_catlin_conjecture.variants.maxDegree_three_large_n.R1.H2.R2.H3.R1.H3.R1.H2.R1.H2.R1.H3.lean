import OMAReductions.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H3_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Assembly of the guest pieces on triangles of the cluster graph.

1. `cone`: each weight vector close to a constant is a sum of triangle weights that are positive on
   all triangles (LP duality for a blow-up of the cluster graph).
2. `triWalk`: ordered triangles are connected by changes of one coordinate.
3. `guest`: the pieces are distributed over triangle types in given proportions, and a walk of
   triangles joins the small set `Q` to the pieces.
4. `final`: placement of the special host vertices and exact balance. In pieces of a device type
   each vertex of the first color can move from its cluster to one fixed cluster.
5. `goal`: choice of the constants.
-/

namespace OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H3_R1_H3_R1_H2_R1_H2_R1_H3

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
    (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1 / 2900)
    (hd : ∀ i, (2 / 3 - a) * (Fintype.card ι : ℝ) ≤ (Finset.univ.filter fun j => R.Adj i j).card)
    (hx : ∀ S : Finset ι, (1 / 3 - 90 * a) * (Fintype.card ι : ℝ) ≤ S.card →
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
  have haK' : a * K ≤ 1 / 2900 * K := mul_le_mul_of_nonneg_right ha' hK1.le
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
    have hWl : (1 / 3 - 90 * a) * K ≤ (W \ W1).card ∨ (W \ W1).card < (1 / 3 - 90 * a) * K :=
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
    have h4 : a * K ≤ 1 / 2900 * K := mul_le_mul_of_nonneg_right ha' hK1.le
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
    (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1 / 2900)
    (hd : ∀ i, (2 / 3 - a) * (Fintype.card ι : ℝ) ≤ (Finset.univ.filter fun j => R.Adj i j).card)
    (hx : ∀ S : Finset ι, (1 / 3 - 90 * a) * (Fintype.card ι : ℝ) ≤ S.card →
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

/-- The dual inequality with integer weights, by a blow-up. -/
theorem dualN {N : ℕ} (R : SimpleGraph (Fin N)) [DecidableRel R.Adj] (κ r M : ℝ) (hκ : 0 < κ)
    (hκ1 : κ ≤ 1 / 1000) (hr : 0 < r) (hN : (N : ℝ) = 3 * r) (hM : 0 < M)
    (hd : ∀ i, (2 - κ) * r ≤ (Finset.univ.filter fun j => R.Adj i j).card)
    (hx : ∀ S : Finset (Fin N), (1 - 100 * κ) * r ≤ S.card → ∃ i ∈ S, ∃ j ∈ S, R.Adj i j)
    (w : Fin N → ℕ) (hw : ∀ i, (1 - κ / 1000) * M ≤ w i ∧ (w i : ℝ) ≤ (1 + κ / 1000) * M)
    (y : Fin N → ℝ) (hy : ∀ i j k, R.Adj i j → R.Adj j k → R.Adj i k → 0 ≤ y i + y j + y k) :
    0 ≤ ∑ i, (w i : ℝ) * y i := by
  classical
  let R' : SimpleGraph (Σ i, Fin (w i)) := R.comap Sigma.fst
  have hcard : ∀ S : Finset (Fin N), ((Finset.univ.filter fun p : Σ i, Fin (w i) => p.1 ∈ S).card : ℝ) =
      ∑ i ∈ S, (w i : ℝ) := by
    intro S
    have : (Finset.univ.filter fun p : Σ i, Fin (w i) => p.1 ∈ S) = S.sigma fun _ => Finset.univ := by
      ext p
      simp
    rw [this, Finset.card_sigma]
    simp
  have up : ∀ S : Finset (Fin N), ∑ i ∈ S, (w i : ℝ) ≤ S.card * ((1 + κ / 1000) * M) := by
    intro S
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun i _ => (hw i).2
  have lo : ∀ S : Finset (Fin N), S.card * ((1 - κ / 1000) * M) ≤ ∑ i ∈ S, (w i : ℝ) := by
    intro S
    rw [← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun i _ => (hw i).1
  have hK : (Fintype.card (Σ i, Fin (w i)) : ℝ) = ∑ i, (w i : ℝ) := by
    rw [Fintype.card_sigma]
    simp
  have k1 := up Finset.univ
  rw [Finset.card_univ, Fintype.card_fin, hN, ← hK] at k1
  have hκM : 0 < κ * M := mul_pos hκ hM
  have hrM : 0 < r * M := mul_pos hr hM
  have hκrM : 0 < κ * (r * M) := mul_pos hκ hrM
  have h2 : κ * (κ * (r * M)) ≤ 1 / 1000 * (κ * (r * M)) := mul_le_mul_of_nonneg_right hκ1 hκrM.le
  have h2' : 0 < κ * (κ * (r * M)) := mul_pos hκ hκrM
  have main := dual2 R' (κ * (103 / 300)) (by positivity) (by linarith) (by
    intro i
    have e : (Finset.univ.filter fun j => R'.Adj i j) = Finset.univ.filter fun p : Σ i, Fin (w i) =>
        p.1 ∈ Finset.univ.filter fun j => R.Adj i.1 j := by
      ext p
      simp [R']
    rw [e, hcard]
    refine le_trans ?_ (lo _)
    have g1 := mul_le_mul_of_nonneg_right (hd i.1) (by nlinarith : 0 ≤ (1 - κ / 1000) * M)
    refine le_trans ?_ g1
    refine le_trans (mul_le_mul_of_nonneg_left k1 (by linarith)) ?_
    nlinarith) (by
    intro S hS
    let S' := S.image Sigma.fst
    have g1 : (S.card : ℝ) ≤ S'.card * ((1 + κ / 1000) * M) := by
      refine le_trans ?_ (up S')
      rw [← hcard]
      refine Nat.cast_le.2 (Finset.card_le_card fun p hp => ?_)
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ hp⟩
    have k2 := lo Finset.univ
    rw [Finset.card_univ, Fintype.card_fin, hN, ← hK] at k2
    have g2 : (1 - 100 * κ) * r ≤ S'.card := by
      by_contra hc
      push Not at hc
      have g3 := mul_lt_mul_of_pos_right hc (by positivity : 0 < (1 + κ / 1000) * M)
      have g4 := mul_le_mul_of_nonneg_left k2 (by linarith : 0 ≤ 1 / 3 - 90 * (κ * (103 / 300)))
      nlinarith
    obtain ⟨i, hi, j, hj, hij⟩ := hx S' g2
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hj
    exact ⟨p, hp, q, hq, hij⟩) (fun p => y p.1) (fun i j k h1 h2 h3 => hy _ _ _ h1 h2 h3)
  rw [Fintype.sum_sigma] at main
  simpa using main

/-- The dual inequality with real weights. -/
theorem dualR {N : ℕ} (R : SimpleGraph (Fin N)) [DecidableRel R.Adj] (κ r : ℝ) (hκ : 0 < κ)
    (hκ1 : κ ≤ 1 / 1000) (hr : 0 < r) (hN : (N : ℝ) = 3 * r)
    (hd : ∀ i, (2 - κ) * r ≤ (Finset.univ.filter fun j => R.Adj i j).card)
    (hx : ∀ S : Finset (Fin N), (1 - 100 * κ) * r ≤ S.card → ∃ i ∈ S, ∃ j ∈ S, R.Adj i j)
    (w : Fin N → ℝ) (hw : ∀ i, |w i - 1| ≤ κ / 2000)
    (y : Fin N → ℝ) (hy : ∀ i j k, R.Adj i j → R.Adj j k → R.Adj i k → 0 ≤ y i + y j + y k) :
    0 ≤ ∑ i, w i * y i := by
  by_contra hc
  push Not at hc
  have hY : 0 ≤ ∑ i, |y i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  obtain ⟨q, hq⟩ := exists_nat_gt (max (2000 / κ) ((∑ i, |y i|) / (-∑ i, w i * y i)))
  have q1 := (le_max_left _ _).trans_lt hq
  have q2 := (le_max_right _ _).trans_lt hq
  rw [div_lt_iff₀ hκ] at q1
  rw [div_lt_iff₀ (by linarith)] at q2
  have hq0 : (0 : ℝ) < q := lt_of_lt_of_le (by positivity) ((le_max_left _ _).trans hq.le)
  have hw' : ∀ i, 1 - κ / 2000 ≤ w i ∧ w i ≤ 1 + κ / 2000 := fun i => by
    have := abs_le.1 (hw i)
    constructor <;> linarith [this.1, this.2]
  have fl : ∀ i, (q * w i - 1 : ℝ) ≤ ⌊q * w i⌋₊ ∧ (⌊q * w i⌋₊ : ℝ) ≤ q * w i := fun i =>
    ⟨(Nat.sub_one_lt_floor _).le, Nat.floor_le (mul_nonneg hq0.le (by linarith [(hw' i).1]))⟩
  have := dualN R κ r q hκ hκ1 hr hN hq0 hd hx (fun i => ⌊q * w i⌋₊) (by
    intro i
    have a1 := mul_le_mul_of_nonneg_left (hw' i).1 hq0.le
    have a2 := mul_le_mul_of_nonneg_left (hw' i).2 hq0.le
    have hqκ : 0 < q * κ := mul_pos hq0 hκ
    constructor
    · show _ ≤ (⌊q * w i⌋₊ : ℝ)
      linarith [(fl i).1]
    · show (⌊q * w i⌋₊ : ℝ) ≤ _
      linarith [(fl i).2]) y hy
  have h3 : ∑ i, (⌊q * w i⌋₊ : ℝ) * y i ≤ ∑ i, (q * (w i * y i) + |y i|) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have a1 : ((⌊q * w i⌋₊ : ℝ) - q * w i) * y i ≤ |y i| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      refine mul_le_of_le_one_left (abs_nonneg _) ?_
      rw [abs_le]
      constructor <;> linarith [(fl i).1, (fl i).2]
    linarith
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h3
  linarith

/-- Hahn-Banach step. -/
theorem primal {N : ℕ} (R : SimpleGraph (Fin N)) [DecidableRel R.Adj] (κ r : ℝ) (hκ : 0 < κ)
    (hκ1 : κ ≤ 1 / 1000) (hr : 0 < r) (hN : (N : ℝ) = 3 * r)
    (hd : ∀ i, (2 - κ) * r ≤ (Finset.univ.filter fun j => R.Adj i j).card)
    (hx : ∀ S : Finset (Fin N), (1 - 100 * κ) * r ≤ S.card → ∃ i ∈ S, ∃ j ∈ S, R.Adj i j)
    (w : Fin N → ℝ) (hw : ∀ i, |w i - 1| ≤ κ / 2000) :
    ∃ x : Fin N × Fin N × Fin N → ℝ, (∀ t, 0 ≤ x t) ∧
      (∀ t, x t ≠ 0 → R.Adj t.1 t.2.1 ∧ R.Adj t.2.1 t.2.2 ∧ R.Adj t.1 t.2.2) ∧
      ∀ i, ∑ t, x t * ((if t.1 = i then 1 else 0) + (if t.2.1 = i then 1 else 0) +
        (if t.2.2 = i then 1 else 0)) = 3 * w i := by
  classical
  let e : Fin N × Fin N × Fin N → Fin N → ℝ := fun t i => (if t.1 = i then 1 else 0) +
    (if t.2.1 = i then 1 else 0) + (if t.2.2 = i then 1 else 0)
  let Tr : Finset (Fin N × Fin N × Fin N) := Finset.univ.filter fun t =>
    R.Adj t.1 t.2.1 ∧ R.Adj t.2.1 t.2.2 ∧ R.Adj t.1 t.2.2
  let C : Set (Fin N → ℝ) := convexHull ℝ (e '' (Tr : Set _))
  have hw0 : ∀ i, 1 / 2 ≤ w i := fun i => by
    have := (abs_le.1 (hw i)).1
    linarith
  let K : ℝ := ∑ i, w i
  have hK : 0 < K := by
    have h1 := Finset.card_nsmul_le_sum Finset.univ w (1 / 2) fun i _ => hw0 i
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hN] at h1
    show 0 < ∑ i, w i
    linarith
  have hmem : (fun i => 3 / K * w i : Fin N → ℝ) ∈ C := by
    by_contra hn
    have hcl : IsClosed C := ((Tr.finite_toSet.image e).isCompact_convexHull (𝕜 := ℝ)).isClosed
    obtain ⟨f, u, h1, h2⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hcl hn
    let y : Fin N → ℝ := fun i => f (Pi.single i 1)
    have hf : ∀ v : Fin N → ℝ, f v = ∑ i, v i * y i := by
      intro v
      conv_lhs => rw [← Finset.univ_sum_single v]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : (Pi.single i (v i) : Fin N → ℝ) = v i • Pi.single i (1 : ℝ) := by
        rw [← Pi.single_smul]
        simp
      rw [this, map_smul, smul_eq_mul]
    have h3 : ∀ i j k, R.Adj i j → R.Adj j k → R.Adj i k → u < y i + y j + y k := by
      intro i j k a1 a2 a3
      have := h2 (e (i, j, k)) (subset_convexHull ℝ _ ⟨(i, j, k), by simp [Tr, a1, a2, a3], rfl⟩)
      rw [hf] at this
      simpa [e, add_mul, Finset.sum_add_distrib] using this
    have h4 := dualR R κ r hκ hκ1 hr hN hd hx w hw (fun i => y i - u / 3) (by
      intro i j k a1 a2 a3
      have := h3 i j k a1 a2 a3
      linarith)
    rw [hf] at h1
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at h4
    simp only [mul_assoc, ← Finset.mul_sum] at h1
    rw [div_mul_eq_mul_div, div_lt_iff₀ hK] at h1
    have h6 : (0 : ℝ) ≤ ∑ i, w i * y i - K * (u / 3) := h4
    linarith
  obtain ⟨J, hJ, z, v, z1, z2, w1, w2, w3⟩ := eq_pos_convex_span_of_mem_convexHull hmem
  have hz : ∀ j, ∃ t ∈ Tr, e t = z j := fun j => z1 ⟨j, rfl⟩
  choose t ht1 ht2 using hz
  refine ⟨fun p => ∑ j, if t j = p then K * v j else 0, fun p => Finset.sum_nonneg fun j _ => ?_,
    fun p hp => ?_, fun i => ?_⟩
  · split_ifs
    · exact mul_nonneg hK.le (w1 j).le
    · exact le_rfl
  · obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
    have : t j = p := by
      by_contra h
      exact hj (if_neg h)
    rw [← this]
    exact (Finset.mem_filter.1 (ht1 j)).2
  · have h1 := congrFun w3 i
    rw [Finset.sum_apply] at h1
    show ∑ p, (∑ j, if t j = p then K * v j else 0) * e p i = 3 * w i
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    have h2 : ∀ j, ∑ p, (if t j = p then K * v j else 0) * e p i = K * (v j • z j) i := by
      intro j
      rw [Finset.sum_eq_single (t j)]
      · rw [if_pos rfl, ht2, Pi.smul_apply, smul_eq_mul, mul_assoc]
      · intro p _ hp
        rw [if_neg hp.symm, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    simp only [h2]
    rw [← Finset.mul_sum, h1]
    field_simp

/-- Symmetric weights that are positive on all triangles. -/
theorem cone (κ : ℝ) (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 1000) (r₀ : ℕ) : ∃ ξ : ℝ, 0 < ξ ∧
    ∀ (N : ℕ) (R : SimpleGraph (Fin N)) [DecidableRel R.Adj] (r : ℝ), N ≤ r₀ → 0 < r →
    (N : ℝ) = 3 * r → (∀ i, (2 - κ) * r ≤ (Finset.univ.filter fun j => R.Adj i j).card) →
    (∀ S : Finset (Fin N), (1 - 100 * κ) * r ≤ S.card → ∃ i ∈ S, ∃ j ∈ S, R.Adj i j) →
    ∀ w : Fin N → ℝ, (∀ i, |w i - 1| ≤ κ / 4000) → ∃ x : Fin N → Fin N → Fin N → ℝ,
      (∀ i j k, 0 ≤ x i j k ∧ (x i j k ≠ 0 → R.Adj i j ∧ R.Adj j k ∧ R.Adj i k) ∧
        (R.Adj i j → R.Adj j k → R.Adj i k → ξ ≤ x i j k)) ∧
      ∀ i, ∑ j, ∑ k, x i j k = w i ∧ ∑ j, ∑ k, x j i k = w i ∧ ∑ j, ∑ k, x j k i = w i := by
  refine ⟨κ / 4000 / ((r₀ : ℝ) ^ 2 + 1), by positivity, ?_⟩
  intro N R _ r hNr hr hN hd hx w hw
  set ξ : ℝ := κ / 4000 / ((r₀ : ℝ) ^ 2 + 1) with hξ
  have hξ0 : 0 < ξ := by positivity
  let q : Fin N → Fin N → Fin N → ℝ := fun i j k => if R.Adj i j ∧ R.Adj j k ∧ R.Adj i k then ξ else 0
  have q0 : ∀ i j k, 0 ≤ q i j k ∧ q i j k ≤ ξ := by
    intro i j k
    simp only [q]
    split_ifs
    · exact ⟨hξ0.le, le_rfl⟩
    · exact ⟨le_rfl, hξ0.le⟩
  have qs1 : ∀ i j k, q j i k = q i j k := by
    intro i j k
    simp only [q]
    congr 1
    rw [R.adj_comm j i]
    exact propext (by tauto)
  have qs2 : ∀ i j k, q j k i = q i j k := by
    intro i j k
    simp only [q]
    congr 1
    rw [R.adj_comm j i, R.adj_comm k i]
    exact propext (by tauto)
  let p : Fin N → ℝ := fun i => ∑ j, ∑ k, q i j k
  have p0 : ∀ i, 0 ≤ p i ∧ p i ≤ κ / 4000 := by
    intro i
    refine ⟨Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => (q0 i j k).1, ?_⟩
    have h1 : p i ≤ ∑ _j : Fin N, ∑ _k : Fin N, ξ :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => (q0 i j k).2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have h2 : (N : ℝ) ≤ r₀ := by exact_mod_cast hNr
    have h3 : (N : ℝ) * (N * ξ) ≤ ((r₀ : ℝ) ^ 2 + 1) * ξ := by
      have : (N : ℝ) * N ≤ (r₀ : ℝ) ^ 2 + 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) N]
      nlinarith
    have h4 : ((r₀ : ℝ) ^ 2 + 1) * ξ = κ / 4000 := by
      rw [hξ]
      field_simp
    linarith
  obtain ⟨x, x1, x2, x3⟩ := primal R κ r hκ hκ1 hr hN hd hx (fun i => w i - p i) (by
    intro i
    have := abs_le.1 (hw i)
    rw [abs_le]
    constructor <;> linarith [this.1, this.2, (p0 i).1, (p0 i).2])
  have x4 : ∀ i, ∑ j, ∑ k, x (i, j, k) + ∑ j, ∑ k, x (j, i, k) + ∑ j, ∑ k, x (j, k, i) =
      3 * (w i - p i) := by
    intro i
    rw [← x3 i]
    simp only [Fintype.sum_prod_type, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero]
    have e1 : ∀ a, (∑ b, ∑ c, if a = i then x (a, b, c) else 0) =
        if a = i then ∑ b, ∑ c, x (a, b, c) else 0 := by
      intro a
      split_ifs <;> simp
    have e2 : ∀ a b, (∑ c, if b = i then x (a, b, c) else 0) =
        if b = i then ∑ c, x (a, b, c) else 0 := by
      intro a b
      split_ifs <;> simp
    simp only [e1, e2, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  refine ⟨fun i j k => q i j k + (x (i, j, k) + x (j, k, i) + x (k, i, j)) / 3, ?_, ?_⟩
  · intro i j k
    have y1 := x1 (i, j, k)
    have y2 := x1 (j, k, i)
    have y3 := x1 (k, i, j)
    refine ⟨by linarith [(q0 i j k).1], ?_, ?_⟩
    · intro h
      by_contra hc
      apply h
      have z1 : q i j k = 0 := if_neg hc
      have z2 : x (i, j, k) = 0 := by
        by_contra h
        exact hc (x2 _ h)
      have z3 : x (j, k, i) = 0 := by
        by_contra h
        have := x2 _ h
        exact hc ⟨this.2.2.symm, this.1, this.2.1.symm⟩
      have z4 : x (k, i, j) = 0 := by
        by_contra h
        have := x2 _ h
        exact hc ⟨this.2.1, this.2.2.symm, this.1.symm⟩
      show q i j k + (x (i, j, k) + x (j, k, i) + x (k, i, j)) / 3 = 0
      rw [z1, z2, z3, z4]
      norm_num
    · intro a b c
      have : q i j k = ξ := if_pos ⟨a, b, c⟩
      show ξ ≤ q i j k + (x (i, j, k) + x (j, k, i) + x (k, i, j)) / 3
      rw [this]
      linarith
  · intro i
    have e := x4 i
    have c1 : ∑ j, ∑ k, x (k, i, j) = ∑ j, ∑ k, x (j, i, k) := Finset.sum_comm
    have c2 : ∑ j, ∑ k, x (i, k, j) = ∑ j, ∑ k, x (i, j, k) := Finset.sum_comm
    have c3 : ∑ j, ∑ k, x (k, j, i) = ∑ j, ∑ k, x (j, k, i) := Finset.sum_comm
    have d1 : ∑ j, ∑ k, q j i k = p i :=
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => qs1 i j k
    have d2 : ∑ j, ∑ k, q j k i = p i :=
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => qs2 i j k
    have d0 : ∑ j, ∑ k, q i j k = p i := rfl
    refine ⟨?_, ?_, ?_⟩
    · simp only [Finset.sum_add_distrib, ← Finset.sum_div]
      linarith
    · simp only [Finset.sum_add_distrib, ← Finset.sum_div]
      linarith
    · simp only [Finset.sum_add_distrib, ← Finset.sum_div]
      linarith

/-- Split a finite set in given proportions. -/
theorem split {α J : Type} [DecidableEq α] [Fintype J] [DecidableEq J] [Nonempty J] (S : Finset α)
    (μ : J → ℝ) (h0 : ∀ j, 0 ≤ μ j) (h1 : ∑ j, μ j = 1) :
    ∃ t : α → J, ∀ j, |((S.filter fun a => t a = j).card : ℝ) - μ j * S.card| ≤ Fintype.card J := by
  classical
  obtain ⟨j1⟩ := ‹Nonempty J›
  let a : J → ℕ := fun j => ⌊μ j * S.card⌋₊
  have a1 : ∀ j, (a j : ℝ) ≤ μ j * S.card := fun j =>
    Nat.floor_le (mul_nonneg (h0 j) (Nat.cast_nonneg _))
  have a2 : ∀ j, μ j * S.card - 1 ≤ a j := fun j => (Nat.sub_one_lt_floor _).le
  have a3 : ∑ j, (a j : ℝ) ≤ S.card := by
    refine (Finset.sum_le_sum fun j _ => a1 j).trans ?_
    rw [← Finset.sum_mul, h1, one_mul]
  have a4 : (S.card : ℝ) - Fintype.card J ≤ ∑ j, (a j : ℝ) := by
    refine le_trans ?_ (Finset.sum_le_sum fun j _ => a2 j)
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h1]
    simp
  have a5 : ∑ j, a j ≤ S.card := by exact_mod_cast a3
  let a' : J → ℕ := fun j => a j + if j = j1 then S.card - ∑ j, a j else 0
  have a6 : ∑ j, a' j = S.card := by
    simp only [a', Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    omega
  have a7 : ∀ j, |(a' j : ℝ) - μ j * S.card| ≤ Fintype.card J := by
    intro j
    have hc : (1 : ℝ) ≤ Fintype.card J := by
      exact_mod_cast Fintype.card_pos_iff.2 ⟨j1⟩
    rw [abs_le]
    simp only [a']
    split_ifs
    · push_cast [Nat.cast_sub a5]
      constructor <;> linarith [a1 j, a2 j]
    · push_cast
      constructor <;> linarith [a1 j, a2 j]
  have e : S ≃ Σ j, Fin (a' j) := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact a6.symm)
  refine ⟨fun x => if hx : x ∈ S then (e ⟨x, hx⟩).1 else j1, fun j => ?_⟩
  have : (S.filter fun x => (if hx : x ∈ S then (e ⟨x, hx⟩).1 else j1) = j).card = a' j := by
    have h : (Finset.univ.filter fun p : Σ j, Fin (a' j) => p.1 = j).card = a' j := by
      have : (Finset.univ.filter fun p : Σ j, Fin (a' j) => p.1 = j) =
          ({j} : Finset J).sigma fun _ => Finset.univ := by
        ext p
        simp
      rw [this, Finset.card_sigma]
      simp
    rw [← h]
    refine Finset.card_bij' (fun x hx => e ⟨x, (Finset.mem_filter.1 hx).1⟩) (fun p _ => (e.symm p : α)) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
      rw [dif_pos h1] at h2
      simpa using h2
    · intro p hp
      have := (Finset.mem_filter.1 hp).2
      refine Finset.mem_filter.2 ⟨(e.symm p).2, ?_⟩
      rw [dif_pos (e.symm p).2]
      simpa using this
    · intro x hx
      simp
    · intro p hp
      simp
  rw [this]
  exact a7 j

/-- Distribution of blocks: all vertex classes are spread in the given proportions. -/
theorem distr {α β J L : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype J]
    [DecidableEq J] [Nonempty J] [Fintype L] [DecidableEq L] (C : ℕ) (b : α → β) (K : L → Finset α)
    (hC : ∀ l s, ((K l).filter fun u => b u = s).card ≤ C)
    (μ : J → ℝ) (h0 : ∀ j, 0 ≤ μ j) (h1 : ∑ j, μ j = 1) :
    ∃ t : β → J, ∀ l j, |(((K l).filter fun u => t (b u) = j).card : ℝ) - μ j * (K l).card| ≤
      (Fintype.card (L → Fin (C + 1))) * (C * Fintype.card J) := by
  classical
  let v : β → L → Fin (C + 1) := fun s l => ⟨((K l).filter fun u => b u = s).card, Nat.lt_succ_of_le (hC l s)⟩
  have hv : ∀ s l, ((v s l : ℕ) : ℕ) = ((K l).filter fun u => b u = s).card := fun s l => rfl
  choose t ht using fun z : L → Fin (C + 1) => split (Finset.univ.filter fun s => v s = z) μ h0 h1
  refine ⟨fun s => t (v s) s, fun l j => ?_⟩
  have e1 : (((K l).filter fun u => t (v (b u)) (b u) = j).card : ℝ) =
      ∑ z, ((z l : ℕ) : ℝ) * ((Finset.univ.filter fun s => v s = z).filter fun s => t z s = j).card := by
    have h : ((K l).filter fun u => t (v (b u)) (b u) = j).card =
        ∑ z, (z l : ℕ) * ((Finset.univ.filter fun s => v s = z).filter fun s => t z s = j).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun u => v (b u)) (t := Finset.univ) (by simp)]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.card_eq_sum_card_fiberwise (f := b)
        (t := (Finset.univ.filter fun s => v s = z).filter fun s => t z s = j)]
      · rw [mul_comm]
        refine Finset.sum_const_nat fun s hs => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        rw [← hs.1, hv]
        congr 1
        ext u
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
          exact ⟨h1, h4⟩
        · rintro ⟨h1, h2⟩
          refine ⟨⟨⟨h1, ?_⟩, ?_⟩, h2⟩
          · rw [h2, hs.1]; exact hs.2
          · rw [h2]
      · intro u hu
        simp only [Finset.coe_filter, Finset.mem_filter, Set.mem_setOf_eq, Finset.mem_univ, true_and] at hu ⊢
        refine ⟨hu.2, ?_⟩
        rw [← hu.2]
        exact hu.1.2
    rw [h]
    push_cast
    rfl
  have e2 : ((K l).card : ℝ) = ∑ z, ((z l : ℕ) : ℝ) * (Finset.univ.filter fun s => v s = z).card := by
    have h : (K l).card = ∑ z, (z l : ℕ) * (Finset.univ.filter fun s => v s = z).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun u => v (b u)) (t := Finset.univ) (by simp)]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.card_eq_sum_card_fiberwise (f := b) (t := (Finset.univ.filter fun s => v s = z))]
      · rw [mul_comm]
        refine Finset.sum_const_nat fun s hs => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        rw [← hs, hv]
        congr 1
        ext u
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨h1, h3⟩, h4⟩
          exact ⟨h1, h4⟩
        · rintro ⟨h1, h2⟩
          exact ⟨⟨h1, by rw [h2]⟩, h2⟩
      · intro u hu
        simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_univ, true_and] at hu ⊢
        exact hu.2
    rw [h]
    push_cast
    rfl
  show |(((K l).filter fun u => t (v (b u)) (b u) = j).card : ℝ) - μ j * (K l).card| ≤ _
  rw [e1, e2, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.card_univ]
  refine Finset.sum_le_card_nsmul _ _ _ fun z _ => ?_
  have e3 : ((z l : ℕ) : ℝ) * (((Finset.univ.filter fun s => v s = z).filter fun s => t z s = j).card : ℝ) -
      μ j * (((z l : ℕ) : ℝ) * ((Finset.univ.filter fun s => v s = z).card : ℝ)) = ((z l : ℕ) : ℝ) *
      ((((Finset.univ.filter fun s => v s = z).filter fun s => t z s = j).card : ℝ) -
        μ j * ((Finset.univ.filter fun s => v s = z).card : ℝ)) := by ring
  rw [e3, abs_mul, Nat.abs_cast]
  refine mul_le_mul ?_ (ht z j) (abs_nonneg _) (Nat.cast_nonneg _)
  exact_mod_cast Nat.lt_succ_iff.1 (z l).2

/-- Distance levels from a set. -/
theorem levels {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj] (Q : Finset (Fin n)) (K : ℕ)
    (hF : ∀ u, (Finset.univ.filter fun v => F.Adj u v).card ≤ 3) :
    ∃ (lev : Fin n → ℕ) (Y : Finset (Fin n)), Y.card ≤ 4 ^ K * Q.card ∧ (∀ v, v ∉ Y → lev v = K + 1) ∧
      (∀ v, lev v = 0 ↔ v ∈ Q) ∧ (∀ u v, F.Adj u v → lev v ≤ lev u + 1) ∧ Q ⊆ Y := by
  classical
  let nb : Finset (Fin n) → Finset (Fin n) := fun S => S ∪ S.biUnion fun u => Finset.univ.filter fun v => F.Adj u v
  let Z : ℕ → Finset (Fin n) := fun i => nb^[i] Q
  have Zs : ∀ i, Z (i + 1) = nb (Z i) := fun i => Function.iterate_succ_apply' _ _ _
  have Zc : ∀ i, (Z i).card ≤ 4 ^ i * Q.card := by
    intro i
    induction i with
    | zero => simp [Z]
    | succ i ih =>
      rw [Zs]
      have h1 : (nb (Z i)).card ≤ (Z i).card + (Z i).card * 3 :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left
          (Finset.card_biUnion_le_card_mul _ _ 3 fun u _ => hF u) _)
      rw [pow_succ]
      nlinarith
  have Zm : ∀ i, Z i ⊆ Z (i + 1) := fun i => by rw [Zs]; exact Finset.subset_union_left
  have Zmono : Monotone Z := monotone_nat_of_le_succ Zm
  have Za : ∀ i u v, F.Adj u v → u ∈ Z i → v ∈ Z (i + 1) := by
    intro i u v huv hu
    rw [Zs]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨u, hu, by simpa using huv⟩)
  have ex : ∀ v, ∃ i, i = K + 1 ∨ v ∈ Z i := fun v => ⟨K + 1, Or.inl rfl⟩
  let lev : Fin n → ℕ := fun v => Nat.find (ex v)
  have l1 : ∀ v, lev v ≤ K + 1 := fun v => Nat.find_min' (ex v) (Or.inl rfl)
  have l2 : ∀ v, lev v = K + 1 ∨ v ∈ Z (lev v) := fun v => Nat.find_spec (ex v)
  have l3 : ∀ v i, v ∈ Z i → lev v ≤ i := fun v i hi => Nat.find_min' (ex v) (Or.inr hi)
  refine ⟨lev, Z K, Zc K, ?_, ?_, ?_, ?_⟩
  · intro v hv
    rcases l2 v with h | h
    · exact h
    · by_contra hc
      exact hv (Zmono (by have := l1 v; omega) h)
  · intro v
    constructor
    · intro h
      rcases l2 v with h' | h'
      · omega
      · rw [h] at h'
        exact h'
    · intro h
      exact Nat.le_zero.1 (l3 v 0 h)
  · intro u v huv
    rcases l2 u with h | h
    · have := l1 v
      omega
    · exact l3 v _ (Za _ u v huv h)
  · exact Zmono (Nat.zero_le K)

/-- A chain in a finite type becomes a sequence of fixed length. -/
theorem seqOf {X : Type} [Fintype X] (S : X → X → Prop) (hs : ∀ x y, S x y → S y x) (a b : X)
    (h : Relation.ReflTransGen S a b) (K : ℕ) (hK : Fintype.card X ≤ K) :
    ∃ p : ℕ → X, p 0 = a ∧ p K = b ∧ ∀ i, p i = p (i + 1) ∨ S (p i) (p (i + 1)) := by
  classical
  let G : SimpleGraph X := SimpleGraph.fromRel S
  have hG : ∀ x y, G.Adj x y → S x y := by
    intro x y h
    rcases ((SimpleGraph.fromRel_adj _ _ _).1 h).2 with h | h
    · exact h
    · exact hs _ _ h
  have hr : G.Reachable a b := by
    induction h with
    | refl => exact SimpleGraph.Reachable.refl _
    | @tail x y _ hxy ih =>
      by_cases e : x = y
      · rwa [← e]
      · exact ih.trans (SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2 ⟨e, Or.inl hxy⟩))
  obtain ⟨w, hw⟩ := hr.exists_isPath
  have hl := hw.length_lt
  refine ⟨w.getVert, w.getVert_zero, w.getVert_of_length_le (by omega), fun i => ?_⟩
  by_cases hi : i < w.length
  · exact Or.inr (hG _ _ (w.adj_getVert_succ hi))
  · left
    rw [w.getVert_of_length_le (by omega), w.getVert_of_length_le (by omega)]

/-- A property of edges that passes along triangles holds for all edges. -/
theorem tightConn {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (κ r : ℝ) (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 1000) (hr : 0 < r) (hV : (Fintype.card V : ℝ) = 3 * r)
    (hd : ∀ v, (2 - κ) * r ≤ (Finset.univ.filter (G.Adj v)).card)
    (hS : ∀ S : Finset V, (1 - 100 * κ) * r ≤ S.card → ∃ x ∈ S, ∃ y ∈ S, G.Adj x y)
    (P : V → V → Prop) (hs : ∀ a b, G.Adj a b → P a b → P b a)
    (ht : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj a c → P a b → P a c)
    (a b : V) (hab : G.Adj a b) (hP : P a b) : ∀ c d, G.Adj c d → P c d := by
  have hκr : 0 < κ * r := mul_pos hκ hr
  have two : ∀ A B : Finset V, (A.card : ℝ) + B.card ≤ (A ∩ B).card + 3 * r := by
    intro A B
    rw [← hV]
    have h1 := Finset.card_inter_add_card_union A B
    have h2 := Finset.card_le_univ (A ∪ B)
    exact_mod_cast (by omega : A.card + B.card ≤ (A ∩ B).card + Fintype.card V)
  let N : V → Finset V := fun v => Finset.univ.filter (G.Adj v)
  have mN : ∀ v w, w ∈ N v ↔ G.Adj v w := fun v w => by simp [N]
  have hNN : ∀ v w, (1 - 2 * κ) * r ≤ ((N v ∩ N w).card : ℝ) := fun v w => by
    linarith [two (N v) (N w), hd v, hd w]
  have bad : ∀ (z : V) (B C : Finset V), Disjoint B C → (∀ x ∈ B, ¬ G.Adj z x) →
      (∀ x ∈ C, ¬ G.Adj z x) → (1 - 2 * κ) * r ≤ C.card → (B.card : ℝ) ≤ 3 * κ * r := by
    intro z B C hBC hB hC hc
    have h1 : Disjoint (B ∪ C) (N z) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      rcases Finset.mem_union.1 hx with h | h
      · exact hB x h ((mN _ _).1 hx')
      · exact hC x h ((mN _ _).1 hx')
    have h2 := Finset.card_le_univ ((B ∪ C) ∪ N z)
    rw [Finset.card_union_of_disjoint h1, Finset.card_union_of_disjoint hBC] at h2
    have h3 : (B.card : ℝ) + C.card + (N z).card ≤ 3 * r := by
      rw [← hV]
      exact_mod_cast h2
    linarith [hd z]
  have step : ∀ a b b', G.Adj a b → G.Adj a b' → P a b → P a b' := by
    intro a b b' h1 h2 hP
    by_contra hn
    have p1 : ∀ z ∈ N a ∩ N b, G.Adj a z ∧ G.Adj b z ∧ P a z := by
      intro z hz
      obtain ⟨z1, z2⟩ := Finset.mem_inter.1 hz
      rw [mN] at z1 z2
      exact ⟨z1, z2, ht a b z h1 z2 z1 hP⟩
    have p2 : ∀ z ∈ N a ∩ N b', G.Adj a z ∧ G.Adj b' z ∧ ¬ P a z := by
      intro z hz
      obtain ⟨z1, z2⟩ := Finset.mem_inter.1 hz
      rw [mN] at z1 z2
      exact ⟨z1, z2, fun h => hn (ht a z b' z1 z2.symm h2 h)⟩
    have ne : ∀ A : Finset V, (1 - 2 * κ) * r ≤ A.card → ∃ z, z ∈ A := by
      intro A hA
      have : (0 : ℝ) < A.card := lt_of_lt_of_le (mul_pos (by linarith) hr) hA
      exact Finset.card_pos.1 (Nat.cast_pos.1 this)
    obtain ⟨z, hz⟩ := ne _ (hNN a b)
    obtain ⟨z', hz'⟩ := ne _ (hNN a b')
    have cross : ∀ x ∈ N a ∩ N b, ∀ y ∈ N a ∩ N b', ¬ G.Adj x y := by
      intro x hx y hy h
      obtain ⟨x1, x2, x3⟩ := p1 x hx
      obtain ⟨y1, y2, y3⟩ := p2 y hy
      exact y3 (ht a x y x1 h y1 x3)
    let X := N b ∩ N b'
    have hXa : ∀ x ∈ X, ¬ G.Adj a x := by
      intro x hx h
      obtain ⟨x1, x2⟩ := Finset.mem_inter.1 hx
      exact (p2 x (Finset.mem_inter.2 ⟨(mN _ _).2 h, x2⟩)).2.2
        (p1 x (Finset.mem_inter.2 ⟨(mN _ _).2 h, x1⟩)).2.2
    classical
    let B1 := X.filter fun x => ∀ z ∈ N a ∩ N b, ¬ G.Adj z x
    let B2 := X.filter fun x => ∀ z ∈ N a ∩ N b', ¬ G.Adj z x
    have dis : ∀ (B C : Finset V) (w : V), B ⊆ X → C = N a ∩ N w → Disjoint B C := by
      intro B C w hB hC
      rw [Finset.disjoint_left]
      intro x hx hx'
      rw [hC] at hx'
      exact hXa x (hB hx) ((mN _ _).1 (Finset.mem_inter.1 hx').1)
    have c1 := bad z B1 _ (dis B1 _ b' (Finset.filter_subset _ _) rfl)
      (fun x hx => (Finset.mem_filter.1 hx).2 z hz) (fun x hx => cross z hz x hx) (hNN a b')
    have c2 := bad z' B2 _ (dis B2 _ b (Finset.filter_subset _ _) rfl)
      (fun x hx => (Finset.mem_filter.1 hx).2 z' hz') (fun x hx h => cross x hx z' hz' h.symm)
      (hNN a b)
    have c3 : (X.card : ℝ) ≤ (X \ (B1 ∪ B2)).card + (B1.card + B2.card) := by
      have h3 := Finset.card_le_card_sdiff_add_card (s := X) (t := B1 ∪ B2)
      have h4 := Finset.card_union_le B1 B2
      exact_mod_cast (by omega : X.card ≤ (X \ (B1 ∪ B2)).card + (B1.card + B2.card))
    have c4 : (1 - 2 * κ) * r ≤ (X.card : ℝ) := hNN b b'
    obtain ⟨x, hx, y, hy, hxy⟩ := hS (X \ (B1 ∪ B2)) (by linarith)
    obtain ⟨x1, x2⟩ := Finset.mem_sdiff.1 hx
    obtain ⟨y1, -⟩ := Finset.mem_sdiff.1 hy
    have bx := (mN _ _).1 (Finset.mem_inter.1 x1).1
    have b'x := (mN _ _).1 (Finset.mem_inter.1 x1).2
    have by' := (mN _ _).1 (Finset.mem_inter.1 y1).1
    have b'y := (mN _ _).1 (Finset.mem_inter.1 y1).2
    have u1 : ∃ w ∈ N a ∩ N b, G.Adj w x := by
      by_contra h
      push_neg at h
      exact x2 (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨x1, h⟩))
    have u2 : ∃ w ∈ N a ∩ N b', G.Adj w x := by
      by_contra h
      push_neg at h
      exact x2 (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨x1, h⟩))
    obtain ⟨w, hw, wx⟩ := u1
    obtain ⟨w', hw', wx'⟩ := u2
    obtain ⟨w1, w2, -⟩ := p1 w hw
    obtain ⟨w3, w4, -⟩ := p2 w' hw'
    have q1 := ht b a w h1.symm w1 w2 (hs a b h1 hP)
    have q2 := hs b x bx (ht b w x w2 wx bx q1)
    have q3 := ht x b y bx.symm by' hxy q2
    have q4 := hs x b' b'x.symm (ht x y b' hxy b'y.symm b'x.symm q3)
    have q5 := ht b' x w' b'x wx'.symm w4 q4
    exact hn (hs b' a h2.symm (ht b' w' a w4 w3.symm h2.symm q5))
  intro c d hcd
  obtain ⟨x, hx, -⟩ := hS (N a ∩ N c) (by linarith [hNN a c])
  obtain ⟨x1, x2⟩ := Finset.mem_inter.1 hx
  rw [mN] at x1 x2
  have q1 := hs a x x1 (step a b x hab x1 hP)
  exact step c x d x2 hcd (hs x c x2.symm (step x a c x1.symm x2.symm q1))

/-- One coordinate of an ordered triangle changes. -/
def Stp {V : Type} (G : SimpleGraph V) (p q : V × V × V) : Prop :=
  (G.Adj q.1 q.2.1 ∧ G.Adj q.2.1 q.2.2 ∧ G.Adj q.1 q.2.2) ∧
    ((p.2.1 = q.2.1 ∧ p.2.2 = q.2.2) ∨ (p.1 = q.1 ∧ p.2.2 = q.2.2) ∨ (p.1 = q.1 ∧ p.2.1 = q.2.1))

/-- Any two ordered triangles are joined by changes of one coordinate. -/
theorem triWalk {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (κ r : ℝ) (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 1000) (hr : 0 < r) (hV : (Fintype.card V : ℝ) = 3 * r)
    (hd : ∀ v, (2 - κ) * r ≤ (Finset.univ.filter (G.Adj v)).card)
    (hS : ∀ S : Finset V, (1 - 100 * κ) * r ≤ S.card → ∃ x ∈ S, ∃ y ∈ S, G.Adj x y)
    (a b c a' b' c' : V) (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj a c) (h1' : G.Adj a' b')
    (h2' : G.Adj b' c') (h3' : G.Adj a' c') :
    Relation.ReflTransGen (Stp G) (a, b, c) (a', b', c') := by
  have k4 : ∀ v w, ∃ x y, G.Adj v x ∧ G.Adj w x ∧ G.Adj v y ∧ G.Adj w y ∧ G.Adj x y := by
    intro v w
    have e1 := Finset.card_inter_add_card_union (Finset.univ.filter (G.Adj v))
      (Finset.univ.filter (G.Adj w))
    have e2 := Finset.card_le_univ (Finset.univ.filter (G.Adj v) ∪ Finset.univ.filter (G.Adj w))
    have e3 : ((Finset.univ.filter (G.Adj v)).card : ℝ) + (Finset.univ.filter (G.Adj w)).card ≤
        (Finset.univ.filter (G.Adj v) ∩ Finset.univ.filter (G.Adj w)).card + 3 * r := by
      rw [← hV]
      exact_mod_cast (by omega)
    obtain ⟨x, hx, y, hy, hxy⟩ := hS (Finset.univ.filter (G.Adj v) ∩ Finset.univ.filter (G.Adj w))
      (by linarith [hd v, hd w, mul_pos hκ hr])
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    exact ⟨x, y, hx.1, hx.2, hy.1, hy.2, hxy⟩
  let Q : V → V → Prop := fun u v => ∀ w, G.Adj u w → G.Adj v w →
    Relation.ReflTransGen (Stp G) (a, b, c) (u, v, w)
  have s1 : ∀ {t : V × V × V} {u v w u' : V}, Relation.ReflTransGen (Stp G) t (u, v, w) →
      G.Adj u' v → G.Adj v w → G.Adj u' w → Relation.ReflTransGen (Stp G) t (u', v, w) :=
    fun h i j k => h.tail ⟨⟨i, j, k⟩, Or.inl ⟨rfl, rfl⟩⟩
  have s2 : ∀ {t : V × V × V} {u v w v' : V}, Relation.ReflTransGen (Stp G) t (u, v, w) →
      G.Adj u v' → G.Adj v' w → G.Adj u w → Relation.ReflTransGen (Stp G) t (u, v', w) :=
    fun h i j k => h.tail ⟨⟨i, j, k⟩, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  have s3 : ∀ {t : V × V × V} {u v w w' : V}, Relation.ReflTransGen (Stp G) t (u, v, w) →
      G.Adj u v → G.Adj v w' → G.Adj u w' → Relation.ReflTransGen (Stp G) t (u, v, w') :=
    fun h i j k => h.tail ⟨⟨i, j, k⟩, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  have hs : ∀ u v, G.Adj u v → Q u v → Q v u := by
    intro u v huv h w hw1 hw2
    obtain ⟨x, y, ux, vx, uy, vy, xy⟩ := k4 u v
    have g1 := s1 (h x ux vx) vy.symm vx xy.symm
    have g2 := s2 g1 uy.symm ux xy.symm
    have g3 := s1 g2 huv.symm ux vx
    exact s3 g3 huv.symm hw2 hw1
  have ht : ∀ u v w, G.Adj u v → G.Adj v w → G.Adj u w → Q u v → Q u w := by
    intro u v w uv vw uw h
    obtain ⟨x, y, ux, vx, uy, vy, xy⟩ := k4 u v
    have g1 := s1 (h x ux vx) vy.symm vx xy.symm
    have g2 := s2 g1 uy.symm ux xy.symm
    have g3 := s3 g2 uy.symm uv vy.symm
    have g4 := s1 g3 uw.symm uv vw.symm
    refine hs w u uw.symm fun z z1 z2 => s3 g4 uw.symm z2 z1
  refine tightConn G κ r hκ hκ1 hr hV hd hS Q hs ht a b h1 (fun w w1 w2 => ?_) a' b' h1' c' h3' h2'
  exact s3 Relation.ReflTransGen.refl h1 w2 w1

/-- Assignment of the guest pieces to types, with the walk near the special set. -/
theorem guest (κ : ℝ) (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 1000) (q : ℕ) (ξ : ℝ) (hξ : 0 < ξ) :
    ∃ η : ℝ, 0 < η ∧ ∀ C : ℕ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
      (I Q W : Finset (Fin n)) (c : Fin n → Fin 4) (b : Fin n → Fin n) (N : ℕ) (R : SimpleGraph (Fin N))
      [DecidableRel R.Adj] (r : ℝ) (J : Type) [Fintype J] [DecidableEq J] (T : J → Fin N × Fin N × Fin N)
      (μ : J → ℝ), N ≤ q → Fintype.card J ≤ q → (N : ℝ) = 3 * r → 0 < r →
      (∀ i, (2 - κ) * r ≤ (Finset.univ.filter fun j => R.Adj i j).card) →
      (∀ S : Finset (Fin N), (1 - 100 * κ) * r ≤ S.card → ∃ i ∈ S, ∃ j ∈ S, R.Adj i j) →
      (∀ u, (Finset.univ.filter fun v => F.Adj u v).card ≤ 3) → (Q.card : ℝ) ≤ η * n →
      (∀ u ∉ I, ∀ v ∉ I, F.Adj u v → c u ≠ c v ∧ (u ∉ Q → v ∉ Q → b u = b v)) →
      (∀ v, v ∉ I → v ∉ Q → c v ≠ 3) →
      (∀ s, (Finset.univ.filter fun v => v ∉ I ∧ v ∉ Q ∧ b v = s).card ≤ C) →
      (∀ j, 0 ≤ μ j) → ∑ j, μ j = 1 →
      (∀ j, R.Adj (T j).1 (T j).2.1 ∧ R.Adj (T j).2.1 (T j).2.2 ∧ R.Adj (T j).1 (T j).2.2) →
      ∃ (Y : Finset (Fin n)) (t : Fin n → J) (φ : Fin n → Fin N), (Y.card : ℝ) ≤ ξ * n ∧
        (∀ u, u ∉ I → u ∉ Y → c u ≠ 3 ∧
          φ u = ![(T (t u)).1, (T (t u)).2.1, (T (t u)).2.2, (T (t u)).1] (c u)) ∧
        (∀ u v, u ∉ I → v ∉ I → F.Adj u v → c u ≠ c v ∧ R.Adj (φ u) (φ v) ∧
          (u ∉ Y → v ∉ Y → t u = t v)) ∧
        ∀ a j, |((Finset.univ.filter fun u => u ∉ I ∧ u ∉ Y ∧ c u = a ∧ t u = j).card : ℝ) -
            μ j * (Finset.univ.filter fun u => u ∉ I ∧ u ∉ Y ∧ c u = a).card| ≤ ξ * n ∧
          |((W.filter fun u => u ∉ I ∧ u ∉ Y ∧ c u = a ∧ t u = j).card : ℝ) -
            μ j * (W.filter fun u => u ∉ I ∧ u ∉ Y ∧ c u = a).card| ≤ ξ * n := by
  classical
  let K : ℕ := q ^ 3
  refine ⟨ξ / 4 ^ K, by positivity, fun C => ?_⟩
  let M : ℕ := (C + 1) ^ 8 * (C * q)
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge ((M : ℝ) / ξ)
  refine ⟨n₀, ?_⟩
  intro n hn F _ I Q W c b N R _ r J _ _ T μ hNq hJ hN hr hd hx hF hQ hE hc3 hC h0 h1 hT
  have hM : (M : ℝ) ≤ ξ * n := by
    rw [div_le_iff₀ hξ] at hn₀
    have : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  obtain ⟨lev, Y, Yc, l1, l2, l3, QY⟩ := levels F Q K hF
  have hJne : Nonempty J := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at h1
  have hN0 : 0 < N := by
    have : (0 : ℝ) < N := by rw [hN]; linarith
    exact_mod_cast this
  -- base clique
  obtain ⟨b4, hb4⟩ : ∃ b4 : Fin 4 → Fin N, ∀ x y, x ≠ y → R.Adj (b4 x) (b4 y) := by
    obtain ⟨j⟩ := hJne
    obtain ⟨t1, t2, t3⟩ := hT j
    have k4 : ∀ v w, ∃ x y, R.Adj v x ∧ R.Adj w x ∧ R.Adj v y ∧ R.Adj w y ∧ R.Adj x y := by
      intro v w
      have e1 := Finset.card_inter_add_card_union (Finset.univ.filter (R.Adj v))
        (Finset.univ.filter (R.Adj w))
      have e2 := Finset.card_le_univ (Finset.univ.filter (R.Adj v) ∪ Finset.univ.filter (R.Adj w))
      rw [Fintype.card_fin] at e2
      have e3 : ((Finset.univ.filter (R.Adj v)).card : ℝ) + (Finset.univ.filter (R.Adj w)).card ≤
          (Finset.univ.filter (R.Adj v) ∩ Finset.univ.filter (R.Adj w)).card + 3 * r := by
        rw [← hN]
        exact_mod_cast (by omega)
      obtain ⟨x, hx, y, hy, hxy⟩ := hx (Finset.univ.filter (R.Adj v) ∩ Finset.univ.filter (R.Adj w))
        (by
          have g1 : (2 - κ) * r ≤ ((Finset.univ.filter (R.Adj v)).card : ℝ) := hd v
          have g2 : (2 - κ) * r ≤ ((Finset.univ.filter (R.Adj w)).card : ℝ) := hd w
          linarith [mul_pos hκ hr])
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      exact ⟨x, y, hx.1, hx.2, hy.1, hy.2, hxy⟩
    obtain ⟨x, y, a1, a2, a3, a4, a5⟩ := k4 (T j).1 (T j).2.1
    refine ⟨![(T j).1, (T j).2.1, x, y], ?_⟩
    intro u v huv
    fin_cases u <;> fin_cases v <;> first
      | exact absurd rfl huv
      | exact t1
      | exact t1.symm
      | exact a1
      | exact a1.symm
      | exact a2
      | exact a2.symm
      | exact a3
      | exact a3.symm
      | exact a4
      | exact a4.symm
      | exact a5
      | exact a5.symm
  -- walks
  let Tr : Fin N × Fin N × Fin N → Prop := fun p => R.Adj p.1 p.2.1 ∧ R.Adj p.2.1 p.2.2 ∧ R.Adj p.1 p.2.2
  let S : Fin N × Fin N × Fin N → Fin N × Fin N × Fin N → Prop := fun p p' => Tr p ∧ Tr p' ∧
    ((p.2.1 = p'.2.1 ∧ p.2.2 = p'.2.2) ∨ (p.1 = p'.1 ∧ p.2.2 = p'.2.2) ∨ (p.1 = p'.1 ∧ p.2.1 = p'.2.1))
  have hS : ∀ x y, S x y → S y x := by
    rintro x y ⟨a1, a2, a3⟩
    refine ⟨a2, a1, ?_⟩
    rcases a3 with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact Or.inl ⟨h.symm, h'.symm⟩
    · exact Or.inr (Or.inl ⟨h.symm, h'.symm⟩)
    · exact Or.inr (Or.inr ⟨h.symm, h'.symm⟩)
  let bs : Fin N × Fin N × Fin N := (b4 0, b4 1, b4 2)
  have hbs : Tr bs := ⟨hb4 0 1 (by decide), hb4 1 2 (by decide), hb4 0 2 (by decide)⟩
  have hp : ∀ j, ∃ p : ℕ → Fin N × Fin N × Fin N, p 0 = bs ∧ p K = T j ∧ (∀ i, Tr (p i)) ∧
      ∀ i, p i = p (i + 1) ∨ S (p i) (p (i + 1)) := by
    intro j
    have w := triWalk R κ r hκ hκ1 hr (by rw [Fintype.card_fin]; exact hN) hd hx bs.1 bs.2.1 bs.2.2
      (T j).1 (T j).2.1 (T j).2.2 hbs.1 hbs.2.1 hbs.2.2 (hT j).1 (hT j).2.1 (hT j).2.2
    have w' : Relation.ReflTransGen S bs (T j) ∧ Tr (T j) := by
      have : ∀ z, Relation.ReflTransGen (Stp R) bs z → Relation.ReflTransGen S bs z ∧ Tr z := by
        intro z hz
        induction hz with
        | refl => exact ⟨Relation.ReflTransGen.refl, hbs⟩
        | tail _ h ih => exact ⟨ih.1.tail ⟨ih.2, h.1, h.2⟩, h.1⟩
      exact this _ w
    obtain ⟨p, p1, p2, p3⟩ := seqOf S hS bs (T j) w'.1 K (by
      simp only [Fintype.card_prod, Fintype.card_fin]
      calc N * (N * N) = N ^ 3 := by ring
        _ ≤ q ^ 3 := Nat.pow_le_pow_left hNq 3)
    refine ⟨p, p1, p2, fun i => ?_, p3⟩
    induction i with
    | zero => rw [p1]; exact hbs
    | succ i ih =>
      rcases p3 i with h | h
      · rw [← h]; exact ih
      · exact h.2.1
  choose p p1 p2 p3 p4 using hp
  let fn : Fin N × Fin N × Fin N → Fin 4 → Fin N := fun z => ![z.1, z.2.1, z.2.2, z.1]
  have fn1 : ∀ z, Tr z → ∀ x y : Fin 4, x ≠ y → x ≠ 3 → y ≠ 3 → R.Adj (fn z x) (fn z y) := by
    rintro z ⟨a1, a2, a3⟩ x y h1 h2 h3
    fin_cases x <;> fin_cases y <;> first
      | exact absurd rfl h1
      | exact absurd rfl h2
      | exact absurd rfl h3
      | exact a1
      | exact a1.symm
      | exact a2
      | exact a2.symm
      | exact a3
      | exact a3.symm
  have fn2 : ∀ z z', S z z' → ∀ x y : Fin 4, x ≠ y → x ≠ 3 → y ≠ 3 → R.Adj (fn z x) (fn z' y) := by
    rintro ⟨z1, z2, z3⟩ ⟨z1', z2', z3'⟩ ⟨⟨a1, a2, a3⟩, ⟨a1', a2', a3'⟩, h⟩ x y h1 h2 h3
    simp only at a1 a2 a3 a1' a2' a3' h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases x <;> fin_cases y <;> first
      | exact absurd rfl h1
      | exact absurd rfl h2
      | exact absurd rfl h3
      | exact a1
      | exact a1.symm
      | exact a2
      | exact a2.symm
      | exact a3
      | exact a3.symm
      | exact a1'
      | exact a1'.symm
      | exact a2'
      | exact a2'.symm
      | exact a3'
      | exact a3'.symm
  have fnb : ∀ x : Fin 4, x ≠ 3 → fn bs x = b4 x := by
    intro x hx
    fin_cases x <;> first | rfl | exact absurd rfl hx
  -- distribution
  let Kl : Fin 4 × Bool → Finset (Fin n) := fun l =>
    (if l.2 then W else Finset.univ).filter fun u => u ∉ I ∧ u ∉ Y ∧ c u = l.1
  obtain ⟨t, ht⟩ := distr C b Kl (by
    intro l s
    refine le_trans (Finset.card_le_card ?_) (hC s)
    intro u hu
    obtain ⟨u1, u2⟩ := Finset.mem_filter.1 hu
    obtain ⟨-, u3, u4, -⟩ := Finset.mem_filter.1 u1
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, u3, fun h => u4 (QY h), u2⟩) μ h0 h1
  have hMb : ((Fintype.card (Fin 4 × Bool → Fin (C + 1)) : ℕ) : ℝ) * (C * Fintype.card J) ≤ ξ * n := by
    refine le_trans ?_ hM
    have e : Fintype.card (Fin 4 × Bool → Fin (C + 1)) = (C + 1) ^ 8 := by simp
    rw [e]
    have : (C + 1) ^ 8 * (C * Fintype.card J) ≤ M := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hJ)
    exact_mod_cast this
  let φ : Fin n → Fin N := fun u => if c u = 3 then b4 3 else fn (p (t (b u)) (lev u - 1)) (c u)
  have φ0 : ∀ u, lev u ≤ 1 → φ u = b4 (c u) := by
    intro u hu
    by_cases h : c u = 3
    · simp only [φ, if_pos h, h]
    · have : lev u - 1 = 0 := by omega
      simp only [φ, if_neg h, this, p1]
      exact fnb _ h
  have step : ∀ u v, u ∉ I → v ∉ I → F.Adj u v → lev u ≤ lev v → R.Adj (φ u) (φ v) := by
    intro u v hu hv huv hl
    obtain ⟨e1, e2⟩ := hE u hu v hv huv
    have l4 := l3 u v huv
    by_cases h : lev u = 0
    · rw [φ0 u (by omega), φ0 v (by omega)]
      exact hb4 _ _ e1
    · have uQ : u ∉ Q := fun hq => h ((l2 u).2 hq)
      have vQ : v ∉ Q := fun hq => by have := (l2 v).2 hq; omega
      have cu := hc3 u hu uQ
      have cv := hc3 v hv vQ
      simp only [φ, if_neg cu, if_neg cv, e2 uQ vQ]
      rcases (by omega : lev v - 1 = lev u - 1 ∨ lev v - 1 = lev u - 1 + 1) with h' | h'
      · rw [h']
        exact fn1 _ (p3 _ _) _ _ e1 cu cv
      · rw [h']
        rcases p4 (t (b v)) (lev u - 1) with h2 | h2
        · rw [← h2]
          exact fn1 _ (p3 _ _) _ _ e1 cu cv
        · exact fn2 _ _ h2 _ _ e1 cu cv
  refine ⟨Y, fun u => t (b u), φ, ?_, ?_, ?_, ?_⟩
  · have a1 : (Y.card : ℝ) ≤ 4 ^ K * Q.card := by exact_mod_cast Yc
    refine a1.trans ((mul_le_mul_of_nonneg_left hQ (by positivity)).trans (le_of_eq ?_))
    field_simp
  · intro u hu huY
    have cu := hc3 u hu fun h => huY (QY h)
    refine ⟨cu, ?_⟩
    simp only [φ, if_neg cu, l1 u huY, Nat.add_sub_cancel, p2]
    rfl
  · intro u v hu hv huv
    refine ⟨(hE u hu v hv huv).1, ?_, fun h1 h2 => ?_⟩
    · rcases le_total (lev u) (lev v) with h | h
      · exact step u v hu hv huv h
      · exact (step v u hv hu huv.symm h).symm
    · show t (b u) = t (b v)
      rw [(hE u hu v hv huv).2 (fun h => h1 (QY h)) (fun h => h2 (QY h))]
  · intro a j
    have k1 := (ht (a, false) j).trans hMb
    have k2 := (ht (a, true) j).trans hMb
    simp only [Kl, Finset.filter_filter, and_assoc, if_true, Bool.false_eq_true, if_false] at k1 k2
    exact ⟨k1, k2⟩

theorem f4 : ∀ x : Fin 4, x ≠ 0 → x ≠ 3 → x = 1 ∨ x = 2 := by decide

theorem f4' : ∀ x : Fin 4, x ≠ 3 → x = 0 ∨ x = 1 ∨ x = 2 := by decide

set_option maxHeartbeats 3000000 in
theorem final {n N r : ℕ} {J : Type} [DecidableEq J] (F T : SimpleGraph (Fin n))
    [DecidableRel F.Adj] [DecidableRel T.Adj]
    (A X I Y E W : Finset (Fin n)) (D B : Fin n → Finset (Fin n)) (V : Fin N → Finset (Fin n))
    (R : SimpleGraph (Fin N)) (τ : Fin N → Fin r) (s : Fin N → Fin N) (c : Fin n → Fin 4)
    (t : Fin n → J) (Ty : J → Fin 4 → Fin N) (φ : Fin n → Fin N) (ρ dv : Fin N → J) (f : Fin n → Fin N)
    (j0 : Fin N) (κ β m e1 : ℝ)
    (hF : ∀ u, (Finset.univ.filter fun v => F.Adj u v).card ≤ 3)
    (hB0 : ∀ v, v ∈ B v) (hB1 : ∀ u v, F.Adj u v → v ∈ B u)
    (hB2 : ∀ u v w, F.Adj u v → F.Adj v w → w ∈ B u) (hBs : ∀ u v, v ∈ B u → u ∈ B v)
    (hBc : ∀ u, (B u).card ≤ 16)
    (hIA : I.card = A.card)
    (hVA : ∀ i, Disjoint (V i) A) (hV : ∀ i j, i ≠ j → Disjoint (V i) (V j))
    (hE : ∀ v, v ∈ E ↔ v ∉ A ∧ ((∀ i, v ∉ V i) ∨ v ∈ X)) (hXA : ∀ x ∈ X, x ∉ A)
    (hm : ∀ i, ((V i).card : ℝ) = m) (hEV : ∀ i, ((V i ∩ E).card : ℝ) ≤ e1)
    (hD : ∀ x ∈ X, ((D x).card : ℝ) ≤ e1) (he1 : e1 ≤ κ / 4 * m) (he2 : e1 ≤ β * m) (hκ : 0 < κ)
    (hκ1 : κ ≤ 1 / 1000)
    (hs : ∀ i, τ (s i) = τ i)
    (hf : ∀ e ∈ E, κ * m ≤ ((V (s (f e))).filter fun b => T.Adj e b).card ∧
      κ * m ≤ ((V (s (s (f e)))).filter fun b => T.Adj e b).card)
    (h1 : ∀ u, u ∉ I → u ∉ Y → c u ≠ 3 ∧ φ u = Ty (t u) (c u))
    (h2 : ∀ u v, u ∉ I → v ∉ I → F.Adj u v → c u ≠ c v ∧ R.Adj (φ u) (φ v) ∧ (u ∉ Y → v ∉ Y → t u = t v))
    (hρ : ∀ i, Ty (ρ i) 0 = i ∧ Ty (ρ i) 1 = s i ∧ Ty (ρ i) 2 = s (s i))
    (hWs : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → Disjoint (B u) (B v))
    (hWI : ∀ u ∈ W, ∀ i ∈ I, ∀ j ∈ I, F.Adj u i → F.Adj u j → i = j)
    (hcand : ∀ i, (E.filter fun e => f e = i).card ≤
      (W.filter fun u => u ∉ I ∧ Disjoint (B u) Y ∧ c u = 0 ∧ t u = ρ i).card)
    (hdv : ∀ i, i ≠ j0 → Ty (dv i) 0 = i ∧ R.Adj j0 (Ty (dv i) 1) ∧ R.Adj j0 (Ty (dv i) 2) ∧
      ∀ j, dv i ≠ ρ j)
    (hc1 : ∀ i, i ≠ j0 → (E.filter fun e => f e = i).card + (V i \ E).card ≤
      (Finset.univ.filter fun u => u ∉ I ∧ φ u = i).card)
    (hc2 : ∀ i, i ≠ j0 → (Finset.univ.filter fun u => u ∉ I ∧ φ u = i).card ≤
      (E.filter fun e => f e = i).card + (V i \ E).card +
      (Finset.univ.filter fun u => u ∉ I ∧ Disjoint (B u) Y ∧ c u = 0 ∧ t u = dv i).card)
    (hb1 : 16 * (Y.card : ℝ) ≤ β / 8 * m) (hb2 : 16 * (X.card : ℝ) ≤ β / 8 * m)
    (hb3 : ∀ i, ((Finset.univ.filter fun u => u ∉ I ∧ u ∉ Y ∧ (∀ j, t u ≠ ρ j) ∧ φ u = i).card : ℝ) ≤
      β / 8 * m)
    (hb4 : ∑ i ∈ Finset.univ.erase j0, (((Finset.univ.filter fun u => u ∉ I ∧ φ u = i).card : ℝ) -
      (E.filter fun e => f e = i).card - (V i \ E).card) ≤ β / 8 * m)
    (hb5 : ∀ i, 3 * ((E.filter fun e => τ (f e) = τ i).card : ℝ) ≤ β / 8 * m) (hβm : 0 ≤ β * m) :
    ∃ (P : Finset (Fin n)) (h : Fin n → Fin n) (φ' : Fin n → Fin N) (L : Fin n → Finset (Fin n)),
      (∀ u ∈ P, u ∉ I ∧ h u ∉ A ∧ ∀ v ∈ P, ¬F.Adj u v ∧ (h u = h v → u = v)) ∧ X ⊆ P.image h ∧
      (∀ u ∈ P, h u ∈ X → ∀ i ∈ I, F.Adj u i → (∀ j ∈ I, F.Adj u j → i = j) ∧
        ∀ v ≠ u, F.Adj i v → v ∉ P ∧ Disjoint (L v) (D (h u))) ∧
      (∀ u ∉ I ∪ P, L u ⊆ V (φ' u) \ P.image h ∧ κ / 2 * m ≤ (L u).card ∧
        (∀ w ∈ P, F.Adj w u → ∀ b ∈ L u, T.Adj (h w) b) ∧
        ∀ v ∉ I ∪ P, F.Adj u v → R.Adj (φ' u) (φ' v)) ∧
      ∀ i, (1 - β) * m ≤ (V i \ P.image h).card ∧
        {u | u ∉ I ∪ P ∧ φ' u = i}.ncard = (V i \ P.image h).card ∧
        {u | u ∉ I ∪ P ∧ φ' u = i ∧ (L u ≠ V i \ P.image h ∨ ∃ v ∉ I ∪ P, F.Adj u v ∧
          (τ (φ' v) ≠ τ i ∨ ∃ x ∉ I ∪ P, F.Adj v x ∧ τ (φ' x) ≠ τ i))}.ncard ≤ β * m := by
  classical
  -- the placement
  have hg : ∃ g : Fin n → Fin n, (∀ e ∈ E, g e ∈ W ∧ g e ∉ I ∧ Disjoint (B (g e)) Y ∧ c (g e) = 0 ∧
      t (g e) = ρ (f e)) ∧ ∀ e ∈ E, ∀ e' ∈ E, g e = g e' → e = e' := by
    have : ∀ i, ∃ g : Fin n → Fin n, (∀ e ∈ E.filter (fun e => f e = i), g e ∈
        W.filter fun u => u ∉ I ∧ Disjoint (B u) Y ∧ c u = 0 ∧ t u = ρ i) ∧
        Set.InjOn g (E.filter fun e => f e = i) := by
      intro i
      obtain ⟨K, K1, K2⟩ := Finset.exists_subset_card_eq (hcand i)
      let q := Finset.equivOfCardEq K2.symm
      refine ⟨fun e => if he : e ∈ E.filter (fun e => f e = i) then (q ⟨e, he⟩ : Fin n) else e,
        fun e he => ?_, fun e he e' he' hee => ?_⟩
      · simp only [dif_pos he]
        exact K1 (q ⟨e, he⟩).2
      · have he := Finset.mem_coe.1 he
        have he' := Finset.mem_coe.1 he'
        simp only [dif_pos he, dif_pos he'] at hee
        exact congrArg Subtype.val (q.injective (Subtype.ext hee))
    choose g g1 g2 using this
    refine ⟨fun e => g (f e) e, fun e he => ?_, fun e he e' he' hee => ?_⟩
    · have := g1 (f e) e (Finset.mem_filter.2 ⟨he, rfl⟩)
      simpa using this
    · have k1 := g1 (f e) e (Finset.mem_filter.2 ⟨he, rfl⟩)
      have k2 := g1 (f e') e' (Finset.mem_filter.2 ⟨he', rfl⟩)
      simp only [Finset.mem_filter] at k1 k2
      have hee : g (f e) e = g (f e') e' := hee
      have k3 : f e = f e' := by
        have a1 := (hρ (f e)).1
        have a2 := (hρ (f e')).1
        rw [← k1.2.2.2.2, hee, k2.2.2.2.2, a2] at a1
        exact a1.symm
      rw [← k3] at hee
      exact g2 (f e) (by simp [he]) (by simp [he', k3]) hee
  obtain ⟨g, g1, g2⟩ := hg
  let P : Finset (Fin n) := E.image g
  have hinv : ∃ h : Fin n → Fin n, ∀ e ∈ E, h (g e) = e := by
    refine ⟨fun u => if hu : ∃ e ∈ E, g e = u then hu.choose else u, fun e he => ?_⟩
    have hu : ∃ e' ∈ E, g e' = g e := ⟨e, he, rfl⟩
    simp only [dif_pos hu]
    exact g2 _ hu.choose_spec.1 _ he hu.choose_spec.2
  obtain ⟨h, hh⟩ := hinv
  have hPm : ∀ u, u ∈ P ↔ ∃ e ∈ E, g e = u := fun u => Finset.mem_image
  have hPh : P.image h = E := by
    ext v
    simp only [Finset.mem_image, hPm]
    constructor
    · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
      rwa [hh e he]
    · intro hv
      exact ⟨g v, ⟨v, hv, rfl⟩, hh v hv⟩
  have hEA : ∀ e ∈ E, e ∉ A := fun e he => ((hE e).1 he).1
  have hPp : ∀ u ∈ P, h u ∈ E ∧ u ∈ W ∧ u ∉ I ∧ Disjoint (B u) Y ∧ c u = 0 ∧ t u = ρ (f (h u)) := by
    intro u hu
    obtain ⟨e, he, rfl⟩ := (hPm u).1 hu
    rw [hh e he]
    exact ⟨he, g1 e he⟩
  have hPu : ∀ u ∈ P, ∀ v ∈ P, ∀ w, w ∈ B u → w ∈ B v → u = v := by
    intro u hu v hv w hw hw'
    by_contra huv
    exact Finset.disjoint_left.1 (hWs u (hPp u hu).2.1 v (hPp v hv).2.1 huv) hw hw'
  have hφP : ∀ u ∈ P, φ u = f (h u) := by
    intro u hu
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hPp u hu
    rw [(h1 u a3 (Finset.disjoint_left.1 a4 (hB0 u))).2, a5, a6, (hρ _).1]
  -- the flips
  have hFl : ∀ i, ∃ S : Finset (Fin n), (∀ u ∈ S, i ≠ j0 ∧ u ∉ I ∧ Disjoint (B u) Y ∧ c u = 0 ∧ t u = dv i) ∧
      (i ≠ j0 → S.card + ((E.filter fun e => f e = i).card + (V i \ E).card) =
        (Finset.univ.filter fun u => u ∉ I ∧ φ u = i).card) := by
    intro i
    by_cases hi : i = j0
    · exact ⟨∅, by simp, fun h => absurd hi h⟩
    · obtain ⟨S, S1, S2⟩ := Finset.exists_subset_card_eq (s := Finset.univ.filter fun u => u ∉ I ∧
        Disjoint (B u) Y ∧ c u = 0 ∧ t u = dv i) (n := (Finset.univ.filter fun u => u ∉ I ∧ φ u = i).card -
          ((E.filter fun e => f e = i).card + (V i \ E).card)) (by have := hc2 i hi; omega)
      refine ⟨S, fun u hu => ⟨hi, by simpa using S1 hu⟩, fun _ => ?_⟩
      have := hc1 i hi
      omega
  choose S S1 S2 using hFl
  let Fl := Finset.univ.biUnion S
  have hFlm : ∀ u, u ∈ Fl ↔ ∃ i, u ∈ S i := fun u => by simp [Fl]
  have hSφ : ∀ i, ∀ u ∈ S i, φ u = i := by
    intro i u hu
    obtain ⟨a0, a1, a2, a3, a4⟩ := S1 i u hu
    rw [(h1 u a1 (Finset.disjoint_left.1 a2 (hB0 u))).2, a3, a4, (hdv i a0).1]
  have hSP : ∀ u ∈ Fl, u ∉ P := by
    intro u hu hu'
    obtain ⟨i, hi⟩ := (hFlm u).1 hu
    obtain ⟨a0, a1, a2, a3, a4⟩ := S1 i u hi
    exact (hdv i a0).2.2.2 _ (a4.symm.trans (hPp u hu').2.2.2.2.2)
  let ψ : Fin n → Fin N := fun u => if u ∈ Fl then j0 else φ u
  have ψ1 : ∀ u ∈ Fl, ψ u = j0 := fun u hu => if_pos hu
  have ψ2 : ∀ u, u ∉ Fl → ψ u = φ u := fun u hu => if_neg hu
  have hUm : ∀ u, u ∉ I ∪ P ↔ u ∉ I ∧ u ∉ P := fun u => by simp
  let L : Fin n → Finset (Fin n) := fun u => (V (ψ u) \ E).filter fun b =>
    (∀ w ∈ P, F.Adj w u → T.Adj (h w) b) ∧
    ∀ w ∈ P, h w ∈ X → ∀ i ∈ I, F.Adj w i → F.Adj i u → u ≠ w → b ∉ D (h w)
  -- types near P
  have hnP : ∀ w ∈ P, ∀ u, u ∉ I → F.Adj w u → u ∉ Fl ∧ (φ u = s (f (h w)) ∨ φ u = s (s (f (h w)))) := by
    intro w hw u hu hwu
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hPp w hw
    have b1 := Finset.disjoint_left.1 a4 (hB0 w)
    have b2 := Finset.disjoint_left.1 a4 (hB1 w u hwu)
    obtain ⟨d1, d2, d3⟩ := h2 w u a3 hu hwu
    have d4 := d3 b1 b2
    obtain ⟨d5, d6⟩ := h1 u hu b2
    refine ⟨fun hf => ?_, ?_⟩
    · obtain ⟨i, hi⟩ := (hFlm u).1 hf
      obtain ⟨a0, a1, a2, a3, a4⟩ := S1 i u hi
      exact d1 (a5.trans a3.symm)
    · rw [d6, ← d4, a6]
      rw [a5] at d1
      have : c u = 1 ∨ c u = 2 := by
        exact f4 _ (fun h => d1 h.symm) d5
      rcases this with e | e
      · left; rw [e]; exact (hρ _).2.1
      · right; rw [e]; exact (hρ _).2.2
  have hVE : ∀ i, m - e1 ≤ ((V i \ E).card : ℝ) := by
    intro i
    have a1 := Finset.card_sdiff_add_card_inter (V i) E
    have a2 : ((V i \ E).card : ℝ) + (V i ∩ E).card = (V i).card := by exact_mod_cast a1
    rw [hm] at a2
    linarith [hEV i]
  have hm0 : 0 ≤ m := (hm j0) ▸ Nat.cast_nonneg _
  have he0 : 0 ≤ e1 := le_trans (Nat.cast_nonneg _) (hEV j0)
  refine ⟨P, h, ψ, L, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    refine ⟨(hPp u hu).2.2.1, hEA _ (hPp u hu).1, fun v hv => ⟨fun huv => ?_, fun huv => ?_⟩⟩
    · exact huv.ne (hPu u hu v hv v (hB1 u v huv) (hB0 v))
    · obtain ⟨e, he, rfl⟩ := (hPm u).1 hu
      obtain ⟨e', he', rfl⟩ := (hPm v).1 hv
      rw [hh e he, hh e' he'] at huv
      rw [huv]
  · rw [hPh]
    intro x hx
    exact (hE x).2 ⟨hXA x hx, Or.inr hx⟩
  · intro u hu hux i hi hui
    refine ⟨fun j hj huj => hWI u (hPp u hu).2.1 i hi j hj hui huj, fun v hv hiv => ⟨fun hvP => ?_, ?_⟩⟩
    · exact hv (hPu v hvP u hu v (hB0 v) (hB2 u i v hui hiv))
    · rw [Finset.disjoint_left]
      intro b hb
      exact (Finset.mem_filter.1 hb).2.2 u hu hux i hi hui hiv hv
  · intro u hu
    obtain ⟨hu1, hu2⟩ := (hUm u).1 hu
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hPh]
      exact Finset.filter_subset _ _
    · -- size of the list
      obtain ⟨p, hp⟩ : ∃ p, ∀ w ∈ P, u ∈ B w → w = p := by
        by_cases h : ∃ p ∈ P, u ∈ B p
        · obtain ⟨p, hp, hp'⟩ := h
          exact ⟨p, fun w hw hw' => hPu w hw p hp u hw' hp'⟩
        · push Not at h
          exact ⟨u, fun w hw hw' => absurd hw' (h w hw)⟩
      have hDp : (((V (ψ u) \ E).filter fun b => h p ∈ X ∧ b ∈ D (h p)).card : ℝ) ≤ e1 := by
        by_cases hx : h p ∈ X
        · refine le_trans (Nat.cast_le.2 (Finset.card_le_card ?_)) (hD _ hx)
          intro b hb
          exact (Finset.mem_filter.1 hb).2.2
        · simp [hx, he0]
      by_cases hpu : p ∈ P ∧ F.Adj p u
      · have k1 : κ * m ≤ ((V (ψ u)).filter fun b => T.Adj (h p) b).card := by
          obtain ⟨q1, q2⟩ := hnP p hpu.1 u hu1 hpu.2
          rw [ψ2 u q1]
          rcases q2 with q2 | q2
          · rw [q2]; exact (hf _ (hPp p hpu.1).1).1
          · rw [q2]; exact (hf _ (hPp p hpu.1).1).2
        have k2 : (V (ψ u)).filter (fun b => T.Adj (h p) b) ⊆ L u ∪ ((V (ψ u) ∩ E) ∪
            ((V (ψ u) \ E).filter fun b => h p ∈ X ∧ b ∈ D (h p))) := by
          intro b hb
          obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hb
          by_cases b3 : b ∈ E
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_inter.2 ⟨b1, b3⟩))
          have b4 := Finset.mem_sdiff.2 ⟨b1, b3⟩
          by_cases b5 : h p ∈ X ∧ b ∈ D (h p)
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨b4, b5⟩))
          refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨b4, fun w hw hwu => ?_,
            fun w hw hx i hi hwi hiu _ hbD => ?_⟩)
          · rw [hp w hw (hB1 w u hwu)]; exact b2
          · rw [hp w hw (hB2 w i u hwi hiu)] at hx hbD
            exact b5 ⟨hx, hbD⟩
        have k3 := (Finset.card_le_card k2).trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_left (Finset.card_union_le _ _) _))
        have k4 : (((V (ψ u)).filter fun b => T.Adj (h p) b).card : ℝ) ≤ (L u).card +
          ((V (ψ u) ∩ E).card + ((V (ψ u) \ E).filter fun b => h p ∈ X ∧ b ∈ D (h p)).card) := by
          exact_mod_cast k3
        linarith [hEV (ψ u)]
      · have k2 : V (ψ u) \ E ⊆ L u ∪ ((V (ψ u) \ E).filter fun b => h p ∈ X ∧ b ∈ D (h p)) := by
          intro b b4
          by_cases b5 : h p ∈ X ∧ b ∈ D (h p)
          · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨b4, b5⟩)
          refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨b4, fun w hw hwu => ?_,
            fun w hw hx i hi hwi hiu _ hbD => ?_⟩)
          · have := hp w hw (hB1 w u hwu)
            rw [this] at hw hwu
            exact absurd ⟨hw, hwu⟩ hpu
          · rw [hp w hw (hB2 w i u hwi hiu)] at hx hbD
            exact b5 ⟨hx, hbD⟩
        have k3 := (Finset.card_le_card k2).trans (Finset.card_union_le _ _)
        have k4 : ((V (ψ u) \ E).card : ℝ) ≤ (L u).card +
          ((V (ψ u) \ E).filter fun b => h p ∈ X ∧ b ∈ D (h p)).card := by
          exact_mod_cast k3
        have k5 : κ * m ≤ 1 / 1000 * m := mul_le_mul_of_nonneg_right hκ1 hm0
        linarith [hVE (ψ u)]
    · intro w hw hwu b hb
      exact (Finset.mem_filter.1 hb).2.1 w hw hwu
    · -- edges
      have key : ∀ u v, u ∉ I → v ∉ I → F.Adj u v → u ∈ Fl → R.Adj (ψ u) (ψ v) := by
        intro u v hu hv huv hf
        rw [ψ1 u hf]
        obtain ⟨i, hi⟩ := (hFlm u).1 hf
        obtain ⟨a0, a1, a2, a3, a4⟩ := S1 i u hi
        obtain ⟨d1, d2, d3⟩ := h2 u v hu hv huv
        have b1 := Finset.disjoint_left.1 a2 (hB0 u)
        have b2 := Finset.disjoint_left.1 a2 (hB1 u v huv)
        obtain ⟨d5, d6⟩ := h1 v hv b2
        have hvF : v ∉ Fl := by
          intro hvF
          obtain ⟨i', hi'⟩ := (hFlm v).1 hvF
          exact d1 (a3.trans (S1 i' v hi').2.2.2.1.symm)
        rw [ψ2 v hvF, d6, ← d3 b1 b2, a4]
        rw [a3] at d1
        have : c v = 1 ∨ c v = 2 := by
          exact f4 _ (fun h => d1 h.symm) d5
        rcases this with e | e
        · rw [e]; exact (hdv i a0).2.1
        · rw [e]; exact (hdv i a0).2.2.1
      intro v hv huv
      obtain ⟨hv1, hv2⟩ := (hUm v).1 hv
      by_cases c1 : u ∈ Fl
      · exact key u v hu1 hv1 huv c1
      · by_cases c2 : v ∈ Fl
        · exact (key v u hv1 hu1 huv.symm c2).symm
        · rw [ψ2 u c1, ψ2 v c2]
          exact (h2 u v hu1 hv1 huv).2.1
  · -- counts
    have cnt : ∀ i, i ≠ j0 → (Finset.univ.filter fun u => u ∉ I ∪ P ∧ ψ u = i).card = (V i \ E).card := by
      intro i hi
      have e1 : (Finset.univ.filter fun u => u ∉ I ∧ φ u = i) =
          (Finset.univ.filter fun u => u ∉ I ∪ P ∧ ψ u = i) ∪ ((E.filter fun e => f e = i).image g ∪ S i) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨u1, u2⟩
          by_cases c1 : u ∈ P
          · right; left
            have := hφP u c1
            obtain ⟨e, he, rfl⟩ := (hPm u).1 c1
            rw [hh e he] at this
            exact ⟨e, ⟨he, this.symm.trans u2⟩, rfl⟩
          · by_cases c2 : u ∈ Fl
            · right; right
              obtain ⟨i', hi'⟩ := (hFlm u).1 c2
              have := hSφ i' u hi'
              rw [u2] at this
              rwa [this]
            · left
              exact ⟨by tauto, (ψ2 u c2).trans u2⟩
        · rintro (⟨u1, u2⟩ | ⟨e, ⟨he, u2⟩, rfl⟩ | u1)
          · push Not at u1
            refine ⟨u1.1, ?_⟩
            by_cases c2 : u ∈ Fl
            · rw [ψ1 u c2] at u2
              exact absurd u2.symm hi
            · rwa [ψ2 u c2] at u2
          · refine ⟨(g1 e he).2.1, ?_⟩
            rw [hφP _ ((hPm _).2 ⟨e, he, rfl⟩), hh e he, u2]
          · exact ⟨(S1 i u u1).2.1, hSφ i u u1⟩
      have e2 := congrArg Finset.card e1
      rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_image_of_injOn] at e2
      · have := S2 i hi
        omega
      · intro a ha b hb hab
        exact g2 a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb).1 hab
      · rw [Finset.disjoint_left]
        intro u hu hu'
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hu
        exact hSP _ ((hFlm _).2 ⟨i, hu'⟩) ((hPm _).2 ⟨e, (Finset.mem_filter.1 he).1, rfl⟩)
      · rw [Finset.disjoint_left]
        intro u hu hu'
        obtain ⟨u1, u2⟩ := (Finset.mem_filter.1 hu).2
        rcases Finset.mem_union.1 hu' with hu' | hu'
        · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hu'
          exact ((hUm _).1 u1).2 ((hPm _).2 ⟨e, (Finset.mem_filter.1 he).1, rfl⟩)
        · rw [ψ1 u ((hFlm _).2 ⟨i, hu'⟩)] at u2
          exact hi u2.symm
    have cnt' : ∀ i, (Finset.univ.filter fun u => u ∉ I ∪ P ∧ ψ u = i).card = (V i \ E).card := by
      intro i
      by_cases hi : i = j0
      swap
      · exact cnt i hi
      subst hi
      have t1 : ∑ i, (Finset.univ.filter fun u => u ∉ I ∪ P ∧ ψ u = i).card =
          (Finset.univ.filter fun u => u ∉ I ∪ P).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := ψ) (t := Finset.univ) (by simp)]
        simp [Finset.filter_filter]
      have t2 : ∑ i, (V i \ E).card = (Finset.univ.filter fun v => v ∉ A ∪ E).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext v
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff,
            Finset.mem_filter, Finset.mem_union, not_or]
          constructor
          · rintro ⟨i, v1, v2⟩
            exact ⟨Finset.disjoint_left.1 (hVA i) v1, v2⟩
          · rintro ⟨v1, v2⟩
            by_contra hc
            push Not at hc
            exact v2 ((hE v).2 ⟨v1, Or.inl fun i hi => v2 (hc i hi)⟩)
        · intro i _ j _ hij
          exact (hV i j hij).mono Finset.sdiff_subset Finset.sdiff_subset
      have t3 : (Finset.univ.filter fun u => u ∉ I ∪ P).card = (Finset.univ.filter fun v => v ∉ A ∪ E).card := by
        have q1 : (Finset.univ.filter fun u => u ∉ I ∪ P) = (I ∪ P)ᶜ := by ext; simp
        have q2 : (Finset.univ.filter fun u => u ∉ A ∪ E) = (A ∪ E)ᶜ := by ext; simp
        have q3 : (I ∪ P).card = (A ∪ E).card := by
          rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, hIA,
            Finset.card_image_of_injOn fun a ha b hb hab => g2 a ha b hb hab]
          · rw [Finset.disjoint_right]
            exact hEA
          · rw [Finset.disjoint_right]
            exact fun u hu => (hPp u hu).2.2.1
        rw [q1, q2, Finset.card_compl, Finset.card_compl, q3]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.sum_congr rfl
        (fun j hj => cnt j (Finset.ne_of_mem_erase hj))] at t1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at t2
      omega
    have hFlc : (Fl.card : ℝ) ≤ β / 8 * m := by
      refine le_trans ?_ hb4
      have q1 : Fl.card ≤ ∑ i ∈ Finset.univ.erase j0, (S i).card := by
        have : Fl ⊆ (Finset.univ.erase j0).biUnion S := by
          intro u hu
          obtain ⟨i, hi⟩ := (hFlm u).1 hu
          exact Finset.mem_biUnion.2 ⟨i, Finset.mem_erase.2 ⟨(S1 i u hi).1, Finset.mem_univ _⟩, hi⟩
        exact (Finset.card_le_card this).trans Finset.card_biUnion_le
      refine le_trans (Nat.cast_le.2 q1) ?_
      rw [Nat.cast_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have := S2 i (Finset.ne_of_mem_erase hi)
      rw [← this]
      push_cast
      linarith
    intro i
    rw [hPh]
    have ncf : ∀ (p : Fin n → Prop) [DecidablePred p], {u | p u}.ncard = (Finset.univ.filter p).card := by
      intro p _
      rw [← Set.ncard_coe_finset]
      congr 1
      ext x
      simp
    refine ⟨by linarith [hVE i], by rw [ncf]; exact cnt' i, ?_⟩
    rw [ncf]
    have sub : (Finset.univ.filter fun u => u ∉ I ∪ P ∧ ψ u = i ∧ (L u ≠ V i \ E ∨ ∃ v ∉ I ∪ P,
        F.Adj u v ∧ (τ (ψ v) ≠ τ i ∨ ∃ x ∉ I ∪ P, F.Adj v x ∧ τ (ψ x) ≠ τ i))) ⊆
        Y.biUnion B ∪ (Fl ∪ ((Finset.univ.filter fun u => u ∉ I ∧ u ∉ Y ∧ (∀ j, t u ≠ ρ j) ∧ φ u = i) ∪
          (((E.filter fun e => τ (f e) = τ i).biUnion fun e => Finset.univ.filter fun v => F.Adj (g e) v) ∪
            X.biUnion fun x => B (g x)))) := by
      intro u hu
      obtain ⟨u1, u2, u3⟩ := (Finset.mem_filter.1 hu).2
      obtain ⟨u4, u5⟩ := (hUm u).1 u1
      by_contra hn
      simp only [Finset.mem_union, not_or] at hn
      obtain ⟨n1, n2, n3, n4, n5⟩ := hn
      rw [ψ2 u n2] at u2
      have y0 : ∀ y ∈ Y, y ∉ B u := fun y hy hy' => n1 (Finset.mem_biUnion.2 ⟨y, hy, hBs _ _ hy'⟩)
      have yu : u ∉ Y := fun hy => y0 u hy (hB0 u)
      have : ∃ j, t u = ρ j := by
        by_contra hc
        push Not at hc
        exact n3 (Finset.mem_filter.2 ⟨Finset.mem_univ _, u4, yu, hc, u2⟩)
      obtain ⟨j, hj⟩ := this
      have tyτ : ∀ a : Fin 4, a ≠ 3 → τ (Ty (ρ j) a) = τ j := by
        intro a ha
        obtain ⟨r0, r1, r2⟩ := hρ j
        have : a = 0 ∨ a = 1 ∨ a = 2 := by
          exact f4' _ ha
        rcases this with e | e | e
        · rw [e, r0]
        · rw [e, r1, hs]
        · rw [e, r2, hs, hs]
      have good : ∀ v, v ∉ I → v ∉ Y → t v = ρ j → τ (ψ v) = τ j := by
        intro v v1 v2 v3
        have hvF : v ∉ Fl := by
          intro hvF
          obtain ⟨i', hi'⟩ := (hFlm v).1 hvF
          obtain ⟨a0, a1, a2, a3, a4⟩ := S1 i' v hi'
          exact (hdv i' a0).2.2.2 j (a4.symm.trans v3)
        obtain ⟨d5, d6⟩ := h1 v v1 v2
        rw [ψ2 v hvF, d6, v3]
        exact tyτ _ d5
      have hij : τ i = τ j := by
        have := good u u4 yu hj
        rwa [ψ2 u n2, u2] at this
      rcases u3 with u3 | ⟨v, v1, v2, v3⟩
      · apply u3
        ext b
        simp only [L, Finset.mem_filter]
        rw [ψ2 u n2, u2]
        refine ⟨fun h => h.1, fun hb => ⟨hb, fun w hw hwu => ?_, fun w hw hx i' hi' hwi hiu _ => ?_⟩⟩
        · exfalso
          obtain ⟨-, q2⟩ := hnP w hw u u4 hwu
          obtain ⟨e, he, rfl⟩ := (hPm w).1 hw
          rw [hh e he] at q2
          refine n4 (Finset.mem_biUnion.2 ⟨e, Finset.mem_filter.2 ⟨he, ?_⟩, by simpa using hwu⟩)
          rw [← u2]
          rcases q2 with q2 | q2
          · rw [q2, hs]
          · rw [q2, hs, hs]
        · exfalso
          obtain ⟨e, he, rfl⟩ := (hPm w).1 hw
          rw [hh e he] at hx
          exact n5 (Finset.mem_biUnion.2 ⟨e, hx, hB2 _ _ _ hwi hiu⟩)
      · obtain ⟨v4, v5⟩ := (hUm v).1 v1
        have yv : v ∉ Y := fun hy => y0 v hy (hB1 u v v2)
        have tv : t v = ρ j := ((h2 u v u4 v4 v2).2.2 yu yv).symm.trans hj
        rcases v3 with v3 | ⟨x, x1, x2, x3⟩
        · exact v3 ((good v v4 yv tv).trans hij.symm)
        · obtain ⟨x4, x5⟩ := (hUm x).1 x1
          have yx : x ∉ Y := fun hy => y0 x hy (hB2 u v x v2 x2)
          have tx : t x = ρ j := ((h2 v x v4 x4 x2).2.2 yv yx).symm.trans tv
          exact x3 ((good x x4 yx tx).trans hij.symm)
    have c0 : ∀ (Z : Finset (Fin n)) (q : Fin n → Finset (Fin n)) (k : ℕ), (∀ z, (q z).card ≤ k) →
        ((Z.biUnion q).card : ℝ) ≤ k * Z.card := by
      intro Z q k hk
      have := Finset.card_biUnion_le_card_mul Z q k fun z _ => hk z
      rw [mul_comm] at this
      exact_mod_cast this
    have c1 := c0 Y B 16 hBc
    have c2 := c0 X (fun x => B (g x)) 16 fun x => hBc _
    have c3 := c0 (E.filter fun e => τ (f e) = τ i) (fun e => Finset.univ.filter fun v => F.Adj (g e) v) 3
      fun e => hF _
    have c4 := hb3 i
    have c5 := hb5 i
    have c6 := (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left (Finset.card_union_le _ _) _)) _)) _))
    have c7 := (Nat.cast_le (α := ℝ)).2 c6
    push_cast at c7 c1 c2 c3
    linarith

/-- Greedy choice with bounded loads. -/
theorem greedyCap {α ι : Type} [DecidableEq α] [Fintype ι] [DecidableEq ι] [Nonempty ι] (E : Finset α)
    (G : α → Finset ι) (cap : ℕ) (h : ∀ e ∈ E, E.card < cap * (G e).card) :
    ∃ f : α → ι, (∀ e ∈ E, f e ∈ G e) ∧ ∀ i, (E.filter fun e => f e = i).card ≤ cap := by
  classical
  have key : ∀ S : Finset α, S ⊆ E → ∃ f : α → ι, (∀ e ∈ S, f e ∈ G e) ∧
      ∀ i, (S.filter fun e => f e = i).card ≤ cap := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; exact ⟨fun _ => Classical.arbitrary ι, by simp, by simp⟩
    | @insert a S ha ih =>
      intro hS
      obtain ⟨f, f1, f2⟩ := ih ((Finset.subset_insert _ _).trans hS)
      have : ∃ i ∈ G a, (S.filter fun e => f e = i).card < cap := by
        by_contra hc
        push Not at hc
        have h1 : (G a).card * cap ≤ ∑ i ∈ G a, (S.filter fun e => f e = i).card := by
          rw [← smul_eq_mul]
          exact Finset.card_nsmul_le_sum _ _ _ hc
        have h2 : ∑ i ∈ G a, (S.filter fun e => f e = i).card ≤ S.card := by
          rw [← Finset.card_biUnion]
          · refine Finset.card_le_card fun x hx => ?_
            obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hx
            exact (Finset.mem_filter.1 hi).1
          · intro i _ j _ hij
            rw [Function.onFun, Finset.disjoint_left]
            intro x hx hx'
            exact hij ((Finset.mem_filter.1 hx).2.symm.trans (Finset.mem_filter.1 hx').2)
        have h3 := h a (hS (Finset.mem_insert_self _ _))
        have h4 := Finset.card_le_card ((Finset.subset_insert a S).trans hS)
        rw [mul_comm] at h3
        omega
      obtain ⟨i, hi, hi'⟩ := this
      have hne : ∀ e ∈ S, e ≠ a := fun e he h => ha (h ▸ he)
      refine ⟨Function.update f a i, ?_, ?_⟩
      · intro e he
        rcases Finset.mem_insert.1 he with rfl | he
        · rwa [Function.update_self]
        · rw [Function.update_of_ne (hne e he)]
          exact f1 e he
      · intro j
        have e1 : (S.filter fun e => Function.update f a i e = j) = S.filter fun e => f e = j :=
          Finset.filter_congr fun e he => by rw [Function.update_of_ne (hne e he)]
        rw [Finset.filter_insert, Function.update_self, e1]
        split_ifs with hij
        · rw [← hij]
          exact (Finset.card_insert_le _ _).trans hi'
        · exact f2 j
  exact key E subset_rfl

/-- Balls of radius two. -/
theorem balls {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (hF : ∀ u, (Finset.univ.filter fun v => F.Adj u v).card ≤ 3) :
    ∃ B : Fin n → Finset (Fin n), (∀ v, v ∈ B v) ∧ (∀ u v, F.Adj u v → v ∈ B u) ∧
      (∀ u v w, F.Adj u v → F.Adj v w → w ∈ B u) ∧ (∀ u v, v ∈ B u → u ∈ B v) ∧
      ∀ u, (B u).card ≤ 16 := by
  classical
  let b : Fin n → Finset (Fin n) := fun u => insert u (Finset.univ.filter fun v => F.Adj u v)
  have bm : ∀ u v, v ∈ b u ↔ v = u ∨ F.Adj u v := fun u v => by simp [b]
  have bc : ∀ u, (b u).card ≤ 4 := fun u => (Finset.card_insert_le _ _).trans (by have := hF u; omega)
  have Bm : ∀ u w, w ∈ (b u).biUnion b ↔ ∃ v, v ∈ b u ∧ w ∈ b v := fun u w => Finset.mem_biUnion
  refine ⟨fun u => (b u).biUnion b, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun v => (Bm _ _).2 ⟨v, (bm _ _).2 (Or.inl rfl), (bm _ _).2 (Or.inl rfl)⟩
  · exact fun u v h => (Bm _ _).2 ⟨v, (bm _ _).2 (Or.inr h), (bm _ _).2 (Or.inl rfl)⟩
  · exact fun u v w h h' => (Bm _ _).2 ⟨v, (bm _ _).2 (Or.inr h), (bm _ _).2 (Or.inr h')⟩
  · intro u w h
    obtain ⟨v, h1, h2⟩ := (Bm _ _).1 h
    refine (Bm _ _).2 ⟨v, ?_, ?_⟩
    · rcases (bm _ _).1 h2 with h | h
      · exact (bm _ _).2 (Or.inl h.symm)
      · exact (bm _ _).2 (Or.inr h.symm)
    · rcases (bm _ _).1 h1 with h | h
      · exact (bm _ _).2 (Or.inl h.symm)
      · exact (bm _ _).2 (Or.inr h.symm)
  · intro u
    refine (Finset.card_biUnion_le_card_mul _ _ 4 fun v _ => bc v).trans ?_
    have := bc u
    omega

/-- A separated subset of positive proportion. -/
theorem sepset {n : ℕ} (B : Fin n → Finset (Fin n)) (hB0 : ∀ v, v ∈ B v)
    (hBs : ∀ u v, v ∈ B u → u ∈ B v) (hBc : ∀ u, (B u).card ≤ 16) (W₀ : Finset (Fin n)) :
    ∃ W ⊆ W₀, (∀ u ∈ W, ∀ v ∈ W, u ≠ v → Disjoint (B u) (B v)) ∧ W₀.card ≤ 256 * W.card := by
  classical
  let P : Finset (Finset (Fin n)) := W₀.powerset.filter fun W => ∀ u ∈ W, ∀ v ∈ W, u ≠ v → Disjoint (B u) (B v)
  obtain ⟨W, hW, hm⟩ := P.exists_max_image Finset.card ⟨∅, by simp [P]⟩
  obtain ⟨W1, W2⟩ := Finset.mem_filter.1 hW
  have W1 := Finset.mem_powerset.1 W1
  refine ⟨W, W1, W2, ?_⟩
  have cov : W₀ ⊆ W.biUnion fun w => (B w).biUnion B := by
    intro x hx
    by_contra hc
    have hc' : ∀ w ∈ W, Disjoint (B x) (B w) := by
      intro w hw
      rw [Finset.disjoint_left]
      intro z hz hz'
      exact hc (Finset.mem_biUnion.2 ⟨w, hw, Finset.mem_biUnion.2 ⟨z, hz', hBs _ _ hz⟩⟩)
    have hxW : x ∉ W := fun h => Finset.disjoint_left.1 (hc' x h) (hB0 x) (hB0 x)
    have : insert x W ∈ P := by
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.insert_subset hx W1), ?_⟩
      intro u hu v hv huv
      rcases Finset.mem_insert.1 hu with hu1 | hu1 <;> rcases Finset.mem_insert.1 hv with hv1 | hv1
      · exact absurd (hu1.trans hv1.symm) huv
      · rw [hu1]; exact hc' v hv1
      · rw [hv1]; exact (hc' u hu1).symm
      · exact W2 u hu1 v hv1 huv
    have h1 := hm _ this
    rw [Finset.card_insert_of_notMem hxW] at h1
    omega
  refine (Finset.card_le_card cov).trans ((Finset.card_biUnion_le_card_mul _ _ 256 fun w _ => ?_).trans (by rw [mul_comm]))
  refine (Finset.card_biUnion_le_card_mul _ _ 16 fun v _ => hBc v).trans ?_
  have := hBc w
  omega

/-- Rotation of the triangles. -/
theorem rot {N r : ℕ} (τ : Fin N → Fin r) (h : ∀ t, (Finset.univ.filter fun i => τ i = t).card = 3) :
    ∃ s : Fin N → Fin N, Function.Bijective s ∧ ∀ i, τ (s i) = τ i ∧ s i ≠ i ∧ s (s i) ≠ i := by
  classical
  have e : ∀ t, ∃ g : {i // τ i = t} ≃ Fin 3, True := by
    intro t
    refine ⟨Fintype.equivOfCardEq ?_, trivial⟩
    rw [Fintype.card_subtype, h t, Fintype.card_fin]
  choose g _ using e
  let s : Fin N → Fin N := fun i => ((g (τ i)).symm (g (τ i) ⟨i, rfl⟩ + 1)).1
  have s1 : ∀ i, τ (s i) = τ i := fun i => ((g (τ i)).symm (g (τ i) ⟨i, rfl⟩ + 1)).2
  have s2 : ∀ i t (h1 : τ i = t) (h2 : τ (s i) = t), g t ⟨s i, h2⟩ = g t ⟨i, h1⟩ + 1 := by
    intro i t h1 h2
    subst h1
    show g (τ i) ⟨((g (τ i)).symm (g (τ i) ⟨i, rfl⟩ + 1)).1, h2⟩ = _
    rw [Subtype.coe_eta, Equiv.apply_symm_apply]
  have f1 : ∀ x : Fin 3, x + 1 ≠ x := by decide
  have f2 : ∀ x : Fin 3, x + 1 + 1 ≠ x := by decide
  refine ⟨s, Finite.injective_iff_bijective.1 ?_, fun i => ⟨s1 i, ?_, ?_⟩⟩
  · intro i j hij
    have h1 : τ i = τ j := by rw [← s1 i, hij, s1 j]
    have a1 := s2 i (τ j) h1 ((s1 i).trans h1)
    have a2 := s2 j (τ j) rfl (s1 j)
    have a3 : g (τ j) ⟨s i, (s1 i).trans h1⟩ = g (τ j) ⟨s j, s1 j⟩ := by
      congr 1
      exact Subtype.ext hij
    rw [a1, a2] at a3
    have := (g (τ j)).injective (add_right_cancel a3)
    exact congrArg Subtype.val this
  · intro h
    have a1 := s2 i (τ i) rfl (s1 i)
    apply f1 (g (τ i) ⟨i, rfl⟩)
    rw [← a1]
    congr 1
    exact Subtype.ext h
  · intro h
    have a1 := s2 i (τ i) rfl (s1 i)
    have a2 := s2 (s i) (τ i) (s1 i) ((s1 _).trans (s1 i))
    apply f2 (g (τ i) ⟨i, rfl⟩)
    rw [← a1, ← a2]
    congr 1
    exact Subtype.ext h

/-- Many triangles have two dense classes. -/
theorem dens {N : ℕ} (s : Fin N → Fin N) (hs : Function.Bijective s) (d : Fin N → ℝ) (m κ : ℝ) (hm : 0 < m)
    (hκ1 : κ ≤ 1 / 1000) (h1 : ∀ i, d i ≤ m) (h2 : 64 / 100 * (N * m) ≤ ∑ i, d i) :
    (N : ℝ) ≤ 4 * (Finset.univ.filter fun i => κ * m ≤ d (s i) ∧ κ * m ≤ d (s (s i))).card := by
  classical
  let Lo := Finset.univ.filter fun i => d i < κ * m
  have hLo : ∀ i, i ∈ Lo ↔ d i < κ * m := fun i => by simp [Lo]
  have a1 : ∑ i, d i ≤ ∑ i, (if i ∈ Lo then κ * m else m) := by
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h
    · exact ((hLo i).1 h).le
    · exact h1 i
  have a2 : ∑ i, (if i ∈ Lo then κ * m else m) = Lo.card * (κ * m) + (N - Lo.card) * m := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have b1 : (Finset.univ.filter fun i => i ∈ Lo) = Lo := by ext; simp
    have b2 : (Finset.univ.filter fun i => i ∉ Lo) = Loᶜ := by ext; simp
    rw [b1, b2, Finset.card_compl, Fintype.card_fin, Nat.cast_sub (by simpa using Finset.card_le_univ Lo)]
  have a3 : (Lo.card : ℝ) * (1 - κ) ≤ 36 / 100 * N := by
    have : (Lo.card * (1 - κ) : ℝ) * m ≤ 36 / 100 * N * m := by nlinarith
    exact le_of_mul_le_mul_right this hm
  have hL : (0 : ℝ) ≤ Lo.card := Nat.cast_nonneg _
  have a4 : (Lo.card : ℝ) ≤ 37 / 100 * N := by
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    nlinarith
  have a5 : N ≤ (Finset.univ.filter fun i => κ * m ≤ d (s i) ∧ κ * m ≤ d (s (s i))).card +
      (Lo.card + Lo.card) := by
    have c1 : ∀ g : Fin N → Fin N, Function.Injective g → (Finset.univ.filter fun i => g i ∈ Lo).card ≤ Lo.card :=
      fun g hg => Finset.card_le_card_of_injOn g (fun i hi => by simpa using hi) hg.injOn
    have c2 := c1 s hs.1
    have c3 := c1 (s ∘ s) (hs.1.comp hs.1)
    have c4 : (Finset.univ : Finset (Fin N)) ⊆ (Finset.univ.filter fun i => κ * m ≤ d (s i) ∧ κ * m ≤ d (s (s i))) ∪
        ((Finset.univ.filter fun i => s i ∈ Lo) ∪ Finset.univ.filter fun i => (s ∘ s) i ∈ Lo) := by
      intro i _
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, hLo, Function.comp]
      by_contra hc
      push Not at hc
      exact absurd hc.2.2 (not_le.2 (hc.1 hc.2.1))
    have c5 := (Finset.card_le_card c4).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    rw [Finset.card_univ, Fintype.card_fin] at c5
    omega
  have a6 : (N : ℝ) ≤ (Finset.univ.filter fun i => κ * m ≤ d (s i) ∧ κ * m ≤ d (s (s i))).card +
      (Lo.card + Lo.card) := by exact_mod_cast a5
  linarith

/-- Candidates for the placement. -/
theorem cands {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj] (I Q A : Finset (Fin n))
    (c : Fin n → Fin 4) (B : Fin n → Finset (Fin n)) (hB0 : ∀ v, v ∈ B v)
    (hBs : ∀ u v, v ∈ B u → u ∈ B v) (hBc : ∀ u, (B u).card ≤ 16)
    (hF : ∀ u, (Finset.univ.filter fun v => F.Adj u v).card ≤ 3) (hIA : I.card = A.card)
    (hA : 4 * A.card ≤ n + 1) (hc : ∀ v, v ∉ I → v ∉ Q → c v ≠ 3) (hQ : (Q.card : ℝ) ≤ 1 / 100 * n)
    (hn : 1000 ≤ n) :
    ∃ (a : Fin 4) (W : Finset (Fin n)), a ≠ 3 ∧ (∀ u ∈ W, u ∉ I ∧ u ∉ Q ∧ c u = a) ∧
      (∀ u ∈ W, ∀ v ∈ W, u ≠ v → Disjoint (B u) (B v)) ∧
      (∀ u ∈ W, ∀ i ∈ I, ∀ j ∈ I, F.Adj u i → F.Adj u j → i = j) ∧ n ≤ 4000 * W.card := by
  classical
  let k : Fin n → ℕ := fun u => (I.filter fun i => F.Adj u i).card
  let W₀ := Finset.univ.filter fun u => u ∉ I ∧ u ∉ Q ∧ k u ≤ 1
  let Z := Finset.univ.filter fun u => 2 ≤ k u
  have z1 : Z.card * 2 ≤ I.card * 3 := by
    have h1 : Z.card * 2 ≤ ∑ u ∈ Z, k u := by
      rw [← smul_eq_mul]
      exact Finset.card_nsmul_le_sum _ _ _ fun u hu => (Finset.mem_filter.1 hu).2
    have h2 : ∑ u ∈ Z, k u ≤ ∑ u, k u := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have h3 : ∑ u, k u = ∑ i ∈ I, (Finset.univ.filter fun u => F.Adj u i).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
    have h4 : ∑ i ∈ I, (Finset.univ.filter fun u => F.Adj u i).card ≤ I.card * 3 := by
      rw [← smul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_
      refine le_trans (Finset.card_le_card ?_) (hF i)
      intro u hu
      simpa [F.adj_comm] using hu
    omega
  have z2 : n ≤ W₀.card + (I.card + (Q.card + Z.card)) := by
    have : (Finset.univ : Finset (Fin n)) ⊆ W₀ ∪ (I ∪ (Q ∪ Z)) := by
      intro u _
      simp only [W₀, Z, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h1 : u ∈ I
      · exact Or.inr (Or.inl h1)
      by_cases h2 : u ∈ Q
      · exact Or.inr (Or.inr (Or.inl h2))
      rcases (by omega : k u ≤ 1 ∨ 2 ≤ k u) with h | h
      · exact Or.inl ⟨h1, h2, h⟩
      · exact Or.inr (Or.inr (Or.inr h))
    have := (Finset.card_le_card this).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)) _))
    rwa [Finset.card_univ, Fintype.card_fin] at this
  have hQ' : 100 * Q.card ≤ n := by
    have : (100 * Q.card : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have z3 : n ≤ 3 * W₀.card := by omega
  have z4 : W₀.card = ∑ a, (W₀.filter fun u => c u = a).card :=
    Finset.card_eq_sum_card_fiberwise (f := c) (t := Finset.univ) (by simp)
  have z5 : ∃ a : Fin 4, a ≠ 3 ∧ W₀.card ≤ 3 * (W₀.filter fun u => c u = a).card := by
    by_contra hcon
    push Not at hcon
    rw [Fin.sum_univ_four] at z4
    have e3 : (W₀.filter fun u => c u = 3).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u hu
      obtain ⟨h1, h2, -⟩ := (Finset.mem_filter.1 hu).2
      exact hc u h1 h2
    have := hcon 0 (by decide)
    have := hcon 1 (by decide)
    have := hcon 2 (by decide)
    omega
  obtain ⟨a, ha, ha'⟩ := z5
  obtain ⟨W, W1, W2, W3⟩ := sepset B hB0 hBs hBc (W₀.filter fun u => c u = a)
  have W4 : ∀ u ∈ W, u ∉ I ∧ u ∉ Q ∧ k u ≤ 1 ∧ c u = a := fun u hu => by
    have := W1 hu
    simp only [W₀, Finset.mem_filter, Finset.mem_univ, true_and] at this
    tauto
  refine ⟨a, W, ha, fun u hu => ⟨(W4 u hu).1, (W4 u hu).2.1, (W4 u hu).2.2.2⟩, W2, ?_, by omega⟩
  intro u hu i hi j hj hui huj
  exact Finset.card_le_one.1 (W4 u hu).2.2.1 i (Finset.mem_filter.2 ⟨hi, hui⟩) j (Finset.mem_filter.2 ⟨hj, huj⟩)

/-- Number of vertices in a cluster, from the numbers for the types. -/
theorem loads {n N : ℕ} {J : Type} [Fintype J] [DecidableEq J] (I Y : Finset (Fin n)) (c : Fin n → Fin 4)
    (t : Fin n → J) (φ : Fin n → Fin N) (Ty : J → Fin 4 → Fin N) (μ : J → ℝ) (e : ℝ)
    (h1 : ∀ u, u ∉ I → u ∉ Y → φ u = Ty (t u) (c u))
    (h2 : ∀ a j, |((Finset.univ.filter fun u => u ∉ I ∧ u ∉ Y ∧ c u = a ∧ t u = j).card : ℝ) -
      μ j * (Finset.univ.filter fun u => u ∉ I ∧ u ∉ Y ∧ c u = a).card| ≤ e)
    (p : J → Prop) [DecidablePred p] (i : Fin N) :
    |((Finset.univ.filter fun u => u ∉ I ∧ u ∉ Y ∧ p (t u) ∧ φ u = i).card : ℝ) -
      ∑ a, (∑ j, if Ty j a = i ∧ p j then μ j else 0) *
        (Finset.univ.filter fun u => u ∉ I ∧ u ∉ Y ∧ c u = a).card| ≤ 4 * Fintype.card J * e := by
  classical
  have he : 0 ≤ e ∨ IsEmpty J := by
    rcases isEmpty_or_nonempty J with h | ⟨⟨j⟩⟩
    · exact Or.inr h
    · exact Or.inl ((abs_nonneg _).trans (h2 0 j))
  have e1 : ((Finset.univ.filter fun u => u ∉ I ∧ u ∉ Y ∧ p (t u) ∧ φ u = i).card : ℝ) =
      ∑ a : Fin 4, ∑ j, if Ty j a = i ∧ p j then
        ((Finset.univ.filter fun u => u ∉ I ∧ u ∉ Y ∧ c u = a ∧ t u = j).card : ℝ) else 0 := by
    have : (Finset.univ.filter fun u => u ∉ I ∧ u ∉ Y ∧ p (t u) ∧ φ u = i).card =
        ∑ a : Fin 4, ∑ j, if Ty j a = i ∧ p j then
          (Finset.univ.filter fun u => u ∉ I ∧ u ∉ Y ∧ c u = a ∧ t u = j).card else 0 := by
      rw [Finset.card_eq_sum_card_fiberwise (f := c) (t := Finset.univ) (by simp)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.card_eq_sum_card_fiberwise (f := t) (t := Finset.univ) (by simp)]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with h
      · congr 1
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨⟨b1, b2, b3, b4⟩, b5⟩, b6⟩
          exact ⟨b1, b2, b5, b6⟩
        · rintro ⟨b1, b2, b3, b4⟩
          refine ⟨⟨⟨b1, b2, by rw [b4]; exact h.2, ?_⟩, b3⟩, b4⟩
          rw [h1 u b1 b2, b4, b3]
          exact h.1
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro u hu hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        obtain ⟨⟨b1, b2, b3, b4⟩, b5⟩ := hu
        apply h
        rw [h1 u b1 b2, hj, b5] at b4
        rw [hj] at b3
        exact ⟨b4, b3⟩
    rw [this]
    push_cast
    rfl
  rw [e1, ← Finset.sum_sub_distrib]
  have e2 : ∀ a : Fin 4, |(∑ j, if Ty j a = i ∧ p j then
        ((Finset.univ.filter fun u => u ∉ I ∧ u ∉ Y ∧ c u = a ∧ t u = j).card : ℝ) else 0) -
      (∑ j, if Ty j a = i ∧ p j then μ j else 0) *
        (Finset.univ.filter fun u => u ∉ I ∧ u ∉ Y ∧ c u = a).card| ≤ Fintype.card J * e := by
    intro a
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← nsmul_eq_mul, ← Finset.card_univ]
    refine Finset.sum_le_card_nsmul _ _ _ fun j _ => ?_
    split_ifs
    · exact h2 a j
    · rcases he with he | he
      · simpa using he
      · exact he.elim j
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ => e2 a).trans (le_of_eq ?_))
  simp
  ring

/-- Marginals of the type weights. -/
theorem marg {N : ℕ} (s : Fin N → Fin N) (hs : Function.Bijective s) (x : Fin N → Fin N → Fin N → ℝ)
    (w : Fin N → ℝ) (R : SimpleGraph (Fin N)) (T : Fin N ⊕ (Fin N × Fin N × Fin N) → Fin N × Fin N × Fin N)
    (hT1 : ∀ i, T (Sum.inl i) = (i, s i, s (s i)))
    (hT2 : ∀ p, x p.1 p.2.1 p.2.2 ≠ 0 → T (Sum.inr p) = p)
    (hx : ∀ i, ∑ j, ∑ k, x i j k = w i ∧ ∑ j, ∑ k, x j i k = w i ∧ ∑ j, ∑ k, x j k i = w i)
    (A B : ℝ) (i : Fin N) (a : Fin 4) (ha : a ≠ 3) :
    (∑ j, if ![(T j).1, (T j).2.1, (T j).2.2, (T j).1] a = i then
      Sum.elim (fun _ => A) (fun p => B * x p.1 p.2.1 p.2.2) j else 0) = A + B * w i ∧
    (∑ j, if ![(T j).1, (T j).2.1, (T j).2.2, (T j).1] a = i ∧ (∀ l, j ≠ Sum.inl l) then
      Sum.elim (fun _ => A) (fun p => B * x p.1 p.2.1 p.2.2) j else 0) = B * w i := by
  classical
  have r1 : ∀ g : Fin N → Fin N, Function.Bijective g → (∑ l, if g l = i then A else 0) = A := by
    intro g hg
    obtain ⟨l0, hl0⟩ := hg.2 i
    rw [Finset.sum_eq_single l0]
    · rw [if_pos hl0]
    · intro b _ hb
      rw [if_neg fun h => hb (hg.1 (h.trans hl0.symm))]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have r2 : ∀ (π : Fin N × Fin N × Fin N → Fin N),
      (∑ p, if π (T (Sum.inr p)) = i then B * x p.1 p.2.1 p.2.2 else 0) =
        B * ∑ p : Fin N × Fin N × Fin N, if π p = i then x p.1 p.2.1 p.2.2 else 0 := by
    intro π
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : x p.1 p.2.1 p.2.2 = 0
    · simp [h]
    · rw [hT2 p h, mul_ite, mul_zero]
  have q1 : (∑ p : Fin N × Fin N × Fin N, if p.1 = i then x p.1 p.2.1 p.2.2 else 0) = w i := by
    rw [← (hx i).1]
    simp only [Fintype.sum_prod_type]
    have e1 : ∀ a, (∑ b, ∑ c, if a = i then x a b c else 0) = if a = i then ∑ b, ∑ c, x a b c else 0 := by
      intro a
      split_ifs <;> simp
    simp only [e1, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have q2 : (∑ p : Fin N × Fin N × Fin N, if p.2.1 = i then x p.1 p.2.1 p.2.2 else 0) = w i := by
    rw [← (hx i).2.1]
    simp only [Fintype.sum_prod_type]
    have e2 : ∀ a b, (∑ c, if b = i then x a b c else 0) = if b = i then ∑ c, x a b c else 0 := by
      intro a b
      split_ifs <;> simp
    simp only [e2, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have q3 : (∑ p : Fin N × Fin N × Fin N, if p.2.2 = i then x p.1 p.2.1 p.2.2 else 0) = w i := by
    rw [← (hx i).2.2]
    simp only [Fintype.sum_prod_type, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have s2 := hs.comp hs
  rcases f4' a ha with rfl | rfl | rfl
  · constructor
    · rw [Fintype.sum_sum_type]
      refine congrArg₂ (· + ·) ?_ ((r2 fun p => p.1).trans (by rw [q1]))
      simp only [hT1]
      exact r1 id Function.bijective_id
    · rw [Fintype.sum_sum_type]
      refine Eq.trans (congrArg₂ (· + ·) (x' := 0) ?_ (Eq.trans ?_ ((r2 fun p => p.1).trans (by rw [q1])))) (zero_add _)
      · exact Finset.sum_eq_zero fun l _ => if_neg fun h => h.2 l rfl
      · refine Finset.sum_congr rfl fun p _ => if_congr ?_ rfl rfl
        exact ⟨fun h => h.1, fun h => ⟨h, fun l => Sum.inr_ne_inl⟩⟩
  · constructor
    · rw [Fintype.sum_sum_type]
      refine congrArg₂ (· + ·) ?_ ((r2 fun p => p.2.1).trans (by rw [q2]))
      simp only [hT1]
      exact r1 s hs
    · rw [Fintype.sum_sum_type]
      refine Eq.trans (congrArg₂ (· + ·) (x' := 0) ?_ (Eq.trans ?_ ((r2 fun p => p.2.1).trans (by rw [q2])))) (zero_add _)
      · exact Finset.sum_eq_zero fun l _ => if_neg fun h => h.2 l rfl
      · refine Finset.sum_congr rfl fun p _ => if_congr ?_ rfl rfl
        exact ⟨fun h => h.1, fun h => ⟨h, fun l => Sum.inr_ne_inl⟩⟩
  · constructor
    · rw [Fintype.sum_sum_type]
      refine congrArg₂ (· + ·) ?_ ((r2 fun p => p.2.2).trans (by rw [q3]))
      simp only [hT1]
      exact r1 (s ∘ s) s2
    · rw [Fintype.sum_sum_type]
      refine Eq.trans (congrArg₂ (· + ·) (x' := 0) ?_ (Eq.trans ?_ ((r2 fun p => p.2.2).trans (by rw [q3])))) (zero_add _)
      · exact Finset.sum_eq_zero fun l _ => if_neg fun h => h.2 l rfl
      · refine Finset.sum_congr rfl fun p _ => if_congr ?_ rfl rfl
        exact ⟨fun h => h.1, fun h => ⟨h, fun l => Sum.inr_ne_inl⟩⟩

theorem numA (κ β₁ ε M : ℝ) (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 1000) (hβ0 : 0 < β₁) (hβ2 : β₁ ≤ 1 / 1000)
    (hε : ε = β₁ * κ / 10 ^ 6) (hM : 10 ^ 9 ≤ β₁ * κ * M) (h0 : 0 ≤ M) :
    1000 ≤ ε * M ∧ (10 : ℝ) ^ 6 ≤ M ∧ ε ≤ 1 / 10 ^ 12 ∧ ε ≤ β₁ / 10 ^ 9 ∧ ε ≤ κ / 10 ^ 9 := by
  have h1 : β₁ * κ ≤ 1 / 1000 * κ := mul_le_mul_of_nonneg_right hβ2 hκ.le
  have h2 : β₁ * κ ≤ β₁ * (1 / 1000) := mul_le_mul_of_nonneg_left hκ1 hβ0.le
  have h3 : β₁ * κ * M ≤ 1 / 10 ^ 6 * M := mul_le_mul_of_nonneg_right (by linarith) h0
  subst hε
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem numB (κ β₁ ε ξ₂ δ N r₀ : ℝ) (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 1000) (hβ0 : 0 < β₁)
    (h2 : 0 < ξ₂) (h2' : ξ₂ ≤ 1) (hδ0 : 0 < δ) (hN : 1 ≤ N) (hNR : N ≤ r₀)
    (hε : ε = β₁ * κ / 10 ^ 6) (hδ1 : δ * (10 ^ 7 * (r₀ + 1) ^ 2) = β₁ * ξ₂ * κ) :
    N ^ 2 * δ ≤ ε ∧ 10 ^ 6 * (N * δ) ≤ β₁ * ξ₂ ∧ N * δ ≤ ε ∧ δ ≤ ε := by
  have a1 : N ^ 2 ≤ (r₀ + 1) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have a2 : N ≤ N ^ 2 := by rw [pow_two]; exact le_mul_of_one_le_left (by linarith) hN
  have a3 := mul_le_mul_of_nonneg_left a1 hδ0.le
  have a4 := mul_le_mul_of_nonneg_left a2 hδ0.le
  have a5 := mul_le_mul_of_nonneg_left hN hδ0.le
  have a6 : β₁ * ξ₂ * κ ≤ β₁ * 1 * κ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2' hβ0.le) hκ.le
  have a7 : β₁ * ξ₂ * κ ≤ β₁ * ξ₂ * (1 / 1000) := mul_le_mul_of_nonneg_left hκ1 (by positivity)
  have a8 : 0 < β₁ * ξ₂ := by positivity
  subst hε
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith


theorem nc {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
    {x | p x}.ncard = (Finset.univ.filter p).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp

set_option maxHeartbeats 4000000 in
theorem goal :
  ∀ κ β : ℝ, 0 < κ → κ ≤ 1 / 1000 → 0 < β → ∃ ε : ℝ, 0 < ε ∧ ∀ r₀ : ℕ, ∃ η : ℝ, 0 < η ∧ ∀
 C : ℕ, ∃ m₁ : ℕ, ∀ n N r m : ℕ, N ≤ r₀ → m₁ ≤ m → ∀ (F T : SimpleGraph (Fin n)) [DecidableRel
 T.Adj] (A X I Q : Finset (Fin n)) (D : Fin n → Finset (Fin n)) (c : Fin n → Fin 4) (b : Fin n → Fin
 n) (V : Fin N → Finset (Fin n)) (R : SimpleGraph (Fin N)) (τ : Fin N → Fin r), (∀ u, {v | F.Adj u
 v}.ncard ≤ 3) → (1 / 4 - η) * n ≤ A.card → 4 * A.card ≤ n + 1 → (∀ v ∉ A, 3 * n ≤ 4 * ({b | b ∉ A ∧
 T.Adj v b}.ncard + A.card) + 1) → (∀ x ∈ X, x ∉ A ∧ (D x).card ≤ η * n) → X.card ≤ η * n → I.card =
 A.card → (∀ u ∈ I, ∀ v ∈ I, ¬F.Adj u v) → Q.card ≤ η * n → (∀ u ∉ I, ∀ v ∉ I, F.Adj u v → c u ≠ c v
 ∧ (u ∉ Q → v ∉ Q → b u = b v)) → (∀ v ∉ I ∪ Q, c v ≠ 3) → (∀ t, {v | v ∉ I ∪ Q ∧ b v = t}.ncard ≤
 C) → (∀ i, (V i).card = m ∧ Disjoint (V i) A) → (∀ i j, i ≠ j → Disjoint (V i) (V j)) → {v | v ∉ A
 ∧ ∀ i, v ∉ V i}.ncard ≤ ε * n → (∀ t, {i | τ i = t}.ncard = 3) → (∀ i j, i ≠ j → τ i = τ j → R.Adj
 i j) → (∀ i, (2 - κ) * r ≤ {j | R.Adj i j}.ncard) → (∀ S : Finset (Fin N), (1 - 100 * κ) * r ≤
 S.card → κ * r ^ 2 ≤ {p : Fin N × Fin N | p.1 ∈ S ∧ p.2 ∈ S ∧ R.Adj p.1 p.2}.ncard) → ∃ (P : Finset
 (Fin n)) (h : Fin n → Fin n) (φ : Fin n → Fin N) (L : Fin n → Finset (Fin n)), (∀ u ∈ P, u ∉ I ∧ h
 u ∉ A ∧ ∀ v ∈ P, ¬F.Adj u v ∧ (h u = h v → u = v)) ∧ X ⊆ P.image h ∧ (∀ u ∈ P, h u ∈ X → ∀ i ∈ I,
 F.Adj u i → (∀ j ∈ I, F.Adj u j → i = j) ∧ ∀ v ≠ u, F.Adj i v → v ∉ P ∧ Disjoint (L v) (D (h u))) ∧
 (∀ u ∉ I ∪ P, L u ⊆ V (φ u) \ P.image h ∧ κ / 2 * m ≤ (L u).card ∧ (∀ w ∈ P, F.Adj w u → ∀ b ∈ L u,
 T.Adj (h w) b) ∧ ∀ v ∉ I ∪ P, F.Adj u v → R.Adj (φ u) (φ v)) ∧ ∀ i, (1 - β) * m ≤ (V i \ P.image
 h).card ∧ {u | u ∉ I ∪ P ∧ φ u = i}.ncard = (V i \ P.image h).card ∧ {u | u ∉ I ∪ P ∧ φ u = i ∧ (L
 u ≠ V i \ P.image h ∨ ∃ v ∉ I ∪ P, F.Adj u v ∧ (τ (φ v) ≠ τ i ∨ ∃ x ∉ I ∪ P, F.Adj v x ∧ τ (φ x) ≠
 τ i))}.ncard ≤ β * m := by
  classical
  intro κ β hκ hκ1 hβ
  obtain ⟨β₁, hβ0, hβ1, hβ2⟩ : ∃ b : ℝ, 0 < b ∧ b ≤ β / 1000 ∧ b ≤ 1 / 1000 :=
    ⟨min (β / 1000) (1 / 1000), by positivity, min_le_left _ _, min_le_right _ _⟩
  refine ⟨β₁ * κ / 10 ^ 6, by positivity, fun r₀ => ?_⟩
  set ε : ℝ := β₁ * κ / 10 ^ 6 with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨ξ₁, hξ₁, hcone⟩ := cone κ hκ hκ1 r₀
  obtain ⟨ξ₂, hξ20, hξ21, hξ22⟩ : ∃ b : ℝ, 0 < b ∧ b ≤ ξ₁ ∧ b ≤ 1 :=
    ⟨min ξ₁ 1, by positivity, min_le_left _ _, min_le_right _ _⟩
  let q : ℕ := r₀ + r₀ ^ 3
  obtain ⟨ξ, δ, hξ, hδ, hδ1⟩ : ∃ ξ δ : ℝ, 0 < ξ ∧ δ = (q + 1) * ξ ∧
      δ * (10 ^ 7 * ((r₀ : ℝ) + 1) ^ 2) = β₁ * ξ₂ * κ := by
    refine ⟨β₁ * ξ₂ * κ / (10 ^ 7 * ((r₀ : ℝ) + 1) ^ 2 * (q + 1)), _, by positivity, rfl, ?_⟩
    field_simp
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hqξ : 0 ≤ q * ξ := mul_nonneg hq0 hξ.le
  have hξδ : ξ ≤ δ := by rw [hδ]; linarith only [hqξ]
  have hqδ : q * ξ ≤ δ := by rw [hδ]; linarith only [hξ]
  have hδ0 : 0 < δ := hξ.trans_le hξδ
  obtain ⟨η₂, hη₂, hg⟩ := guest κ hκ hκ1 q ξ hξ
  refine ⟨min η₂ ξ, by positivity, fun C => ?_⟩
  have hη1 := min_le_left η₂ ξ
  have hη2 := min_le_right η₂ ξ
  have hη0 : 0 < min η₂ ξ := by positivity
  set η : ℝ := min η₂ ξ
  obtain ⟨n₀, hg⟩ := hg C
  obtain ⟨m₂, hm₂⟩ := exists_nat_ge (10 ^ 9 / (β₁ * κ))
  refine ⟨max n₀ m₂, ?_⟩
  intro n N r m hNr hmm F T _ A X I Q D c b V R τ hF hA1 hA2 hT hX hXc hIA hI hQ hE hc3 hC hV1 hV2 hEx
    hτ hτR hd hsp
  -- numbers
  have hmn₀ : n₀ ≤ m := (le_max_left _ _).trans hmm
  have hM : 10 ^ 9 ≤ β₁ * κ * m := by
    have h1 : (m₂ : ℝ) ≤ m := by exact_mod_cast (le_max_right _ _).trans hmm
    have h2 := hm₂.trans h1
    rw [div_le_iff₀ (by positivity)] at h2
    linarith only [h2]
  obtain ⟨hεm, hm15, hε9, hεβ, hεκ⟩ := numA κ β₁ ε m hκ hκ1 hβ0 hβ2 hε hM (Nat.cast_nonneg _)
  have hm0 : (0 : ℝ) < m := by linarith only [hm15]
  have hn00 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  let Exc : Finset (Fin n) := Finset.univ.filter fun v => v ∉ A ∧ ∀ i, v ∉ V i
  have hExc : (Exc.card : ℝ) ≤ ε * n := by rw [nc] at hEx; exact hEx
  have hAr : 4 * (A.card : ℝ) ≤ n + 1 := by exact_mod_cast hA2
  have hsum : (Exc.card : ℝ) + N * m = n - A.card := by
    have e1 : Aᶜ = Exc ∪ Finset.univ.biUnion V := by
      ext v
      simp only [Exc, Finset.mem_compl, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion]
      constructor
      · intro hv
        by_cases h : ∃ i, v ∈ V i
        · exact Or.inr h
        · push Not at h
          exact Or.inl ⟨hv, h⟩
      · rintro (h | ⟨i, h⟩)
        · exact h.1
        · exact Finset.disjoint_left.1 (hV1 i).2 h
    have e2 := congrArg Finset.card e1
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint, Finset.card_biUnion] at e2
    · simp only [(hV1 _).1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at e2
      have e3 : A.card ≤ n := by simpa using Finset.card_le_univ A
      have e4 : Exc.card + N * m + A.card = n := by omega
      have e5 : (Exc.card : ℝ) + N * m + A.card = n := by exact_mod_cast e4
      linarith only [e5]
    · intro i _ j _ hij
      exact hV2 i j hij
    · rw [Finset.disjoint_left]
      intro v hv hv'
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hv'
      exact (Finset.mem_filter.1 hv).2.2 i hi
  rcases Nat.eq_zero_or_pos N with hN0 | hN0
  · -- no clusters
    subst hN0
    have : (n : ℝ) < 1 := by
      push_cast at hsum
      have h1 : ε * n ≤ 1 / 10 ^ 12 * n := mul_le_mul_of_nonneg_right hε9 hn00
      linarith only [hsum, h1, hExc, hAr, hn00]
    obtain rfl : n = 0 := by
      have : n < 1 := by exact_mod_cast this
      omega
    exact ⟨∅, id, fun u => u.elim0, fun _ => ∅, fun u => u.elim0, fun u => u.elim0, fun u => u.elim0,
      fun u => u.elim0, fun i => i.elim0⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN0
  have hN00 : (0 : ℝ) < N := by linarith only [hN1]
  have hNR : (N : ℝ) ≤ r₀ := by exact_mod_cast hNr
  have hNm : (m : ℝ) ≤ N * m := le_mul_of_one_le_left hm0.le hN1
  have hExc0 : (0 : ℝ) ≤ Exc.card := Nat.cast_nonneg _
  have hA0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  have hnm : (N : ℝ) * m ≤ n := by linarith only [hsum, hExc0, hA0]
  have hεn : ε * n ≤ 1 / 10 ^ 12 * n := mul_le_mul_of_nonneg_right hε9 hn00
  have hn2 : (n : ℝ) ≤ 2 * (N * m) := by linarith only [hsum, hExc, hεn, hAr, hnm, hNm, hm15]
  have hnn : n₀ ≤ n := by
    have : (m : ℝ) ≤ n := by linarith only [hnm, hNm]
    exact hmn₀.trans (by exact_mod_cast this)
  -- smallness
  obtain ⟨K2, K3, K4, K5⟩ := numB κ β₁ ε ξ₂ δ N r₀ hκ hκ1 hβ0 hξ20 hξ22 hδ0 hN1 hNR hε hδ1
  have K6 : δ * n ≤ 2 * ε * m := by
    have h1 := mul_le_mul_of_nonneg_left hn2 hδ0.le
    have h2 := mul_le_mul_of_nonneg_right K4 hm0.le
    linarith only [h1, h2]
  have hξn : ξ * n ≤ δ * n := mul_le_mul_of_nonneg_right hξδ hn00
  have hηn : η * n ≤ ξ * n := mul_le_mul_of_nonneg_right hη2 hn00
  have hεβm : ε * m ≤ β₁ / 10 ^ 9 * m := mul_le_mul_of_nonneg_right hεβ hm0.le
  have hεκm : ε * m ≤ κ / 10 ^ 9 * m := mul_le_mul_of_nonneg_right hεκ hm0.le
  have hββm : β₁ * m ≤ β / 1000 * m := mul_le_mul_of_nonneg_right hβ1 hm0.le
  have hξε : ξ * n ≤ ε * n := mul_le_mul_of_nonneg_right (hξδ.trans K5) hn00
  have hnbig : (10 : ℝ) ^ 6 ≤ n := by linarith only [hnm, hNm, hm15]
  -- basic conversions
  have hF' : ∀ u, (Finset.univ.filter fun v => F.Adj u v).card ≤ 3 := fun u => by
    have := hF u
    rwa [nc] at this
  have hτ' : ∀ t, (Finset.univ.filter fun i => τ i = t).card = 3 := fun t => by
    have := hτ t
    rwa [nc] at this
  have hd' : ∀ i, (2 - κ) * (r : ℝ) ≤ (Finset.univ.filter fun j => R.Adj i j).card := fun i => by
    have := hd i
    rwa [nc] at this
  have hN3 : (N : ℝ) = 3 * r := by
    have h1 : (Finset.univ : Finset (Fin N)).card = ∑ t, (Finset.univ.filter fun i => τ i = t).card :=
      Finset.card_eq_sum_card_fiberwise (f := τ) (t := Finset.univ) (by simp)
    simp only [hτ', Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    rw [h1]
    push_cast
    ring
  have hr0 : (0 : ℝ) < r := by linarith only [hN3, hN00]
  have hsp' : ∀ S : Finset (Fin N), (1 - 100 * κ) * (r : ℝ) ≤ S.card → ∃ i ∈ S, ∃ j ∈ S, R.Adj i j := by
    intro S hS
    have h1 := hsp S hS
    have h2 : (0 : ℝ) < {p : Fin N × Fin N | p.1 ∈ S ∧ p.2 ∈ S ∧ R.Adj p.1 p.2}.ncard :=
      lt_of_lt_of_le (by positivity) h1
    have h3 : 0 < {p : Fin N × Fin N | p.1 ∈ S ∧ p.2 ∈ S ∧ R.Adj p.1 p.2}.ncard := by exact_mod_cast h2
    obtain ⟨p, p1, p2, p3⟩ := Set.nonempty_of_ncard_ne_zero h3.ne'
    exact ⟨p.1, p1, p.2, p2, p3⟩
  obtain ⟨s, sb, hs⟩ := rot τ hτ'
  let j0 : Fin N := ⟨0, hN0⟩
  have : Nonempty (Fin N) := ⟨j0⟩
  -- the special host vertices
  let E : Finset (Fin n) := Finset.univ.filter fun v => v ∉ A ∧ ((∀ i, v ∉ V i) ∨ v ∈ X)
  have hEm : ∀ v, v ∈ E ↔ v ∉ A ∧ ((∀ i, v ∉ V i) ∨ v ∈ X) := fun v => by simp [E]
  have hXξ : (X.card : ℝ) ≤ ξ * n := hXc.trans hηn
  have hEX : (E.card : ℝ) ≤ Exc.card + X.card := by
    have : E ⊆ Exc ∪ X := by
      intro v hv
      obtain ⟨v1, v2⟩ := (hEm v).1 hv
      rcases v2 with v2 | v2
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, v1, v2⟩)
      · exact Finset.mem_union_right _ v2
    exact_mod_cast (Finset.card_le_card this).trans (Finset.card_union_le _ _)
  have hEE : (Exc.card : ℝ) ≤ E.card := by
    refine Nat.cast_le.2 (Finset.card_le_card fun v hv => ?_)
    obtain ⟨v1, v2⟩ := (Finset.mem_filter.1 hv).2
    exact (hEm v).2 ⟨v1, Or.inl v2⟩
  let G : Fin n → Finset (Fin N) := fun e => Finset.univ.filter fun i =>
    κ * m ≤ (((V (s i)).filter fun b => T.Adj e b).card : ℝ) ∧
    κ * m ≤ (((V (s (s i))).filter fun b => T.Adj e b).card : ℝ)
  let cap : ℕ := 4 * E.card / N + 1
  have hG : ∀ e ∈ E, E.card < cap * (G e).card := by
    intro e he
    have h1 : (N : ℝ) ≤ 4 * (G e).card := by
      refine dens s sb (fun i => (((V i).filter fun b => T.Adj e b).card : ℝ)) m κ hm0 hκ1 ?_ ?_
      · intro i
        have : ((V i).filter fun b => T.Adj e b).card ≤ m := by
          rw [← (hV1 i).1]
          exact Finset.card_filter_le _ _
        exact_mod_cast this
      · have k1 := hT e ((hEm e).1 he).1
        rw [nc] at k1
        have k2 : (Finset.univ.filter fun b => b ∉ A ∧ T.Adj e b) ⊆
            Exc ∪ Finset.univ.biUnion fun i => (V i).filter fun b => T.Adj e b := by
          intro v hv
          obtain ⟨v1, v2⟩ := (Finset.mem_filter.1 hv).2
          by_cases h : ∃ i, v ∈ V i
          · obtain ⟨i, hi⟩ := h
            exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
              Finset.mem_filter.2 ⟨hi, v2⟩⟩)
          · push Not at h
            exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, v1, h⟩)
        have k3 := (Finset.card_le_card k2).trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_left Finset.card_biUnion_le _))
        have k4 : ((Finset.univ.filter fun b => b ∉ A ∧ T.Adj e b).card : ℝ) ≤ Exc.card +
            ∑ i, (((V i).filter fun b => T.Adj e b).card : ℝ) := by exact_mod_cast k3
        have k5 : 3 * (n : ℝ) ≤ 4 * ((Finset.univ.filter fun b => b ∉ A ∧ T.Adj e b).card + A.card) + 1 := by
          exact_mod_cast k1
        have k6 : (1 / 4 - η) * n ≤ A.card := hA1
        have k7 : η * n ≤ 1 / 10 ^ 12 * n := by linarith only [hηn, hξε, hεn]
        linarith only [k4, k5, k6, k7, hsum, hExc, hεn, hAr, hnbig]
    have h2 : N ≤ 4 * (G e).card := by exact_mod_cast h1
    have h3 : 4 * E.card < cap * N := by
      have := Nat.lt_div_mul_add (a := 4 * E.card) hN0
      show _ < (4 * E.card / N + 1) * N
      rw [add_mul, one_mul]
      exact this
    have h4 : cap * N ≤ cap * (4 * (G e).card) := Nat.mul_le_mul_left _ h2
    have h5 : cap * (4 * (G e).card) = 4 * (cap * (G e).card) := by ring
    omega
  obtain ⟨f, f1, f2⟩ := greedyCap E G cap hG
  have hcap : (cap : ℝ) ≤ 20 * ε * m := by
    have h1 : ((4 * E.card / N : ℕ) : ℝ) ≤ ((4 * E.card : ℕ) : ℝ) / N := Nat.cast_div_le
    have h2 : ((4 * E.card : ℕ) : ℝ) / N ≤ 16 * ε * m := by
      rw [div_le_iff₀ hN00]
      push_cast
      have := mul_le_mul_of_nonneg_left hn2 hε0.le
      linarith only [this, hEX, hExc, hXξ, hξε]
    show (((4 * E.card / N + 1 : ℕ)) : ℝ) ≤ _
    push_cast at h1 ⊢
    push_cast at h2
    linarith only [h1, h2, hεm]
  obtain ⟨B, hB0, hB1, hB2, hBs, hBc⟩ := balls F hF'
  obtain ⟨a, W, ha3, W1, W2, W3, W4⟩ := cands F I Q A c B hB0 hBs hBc hF' hIA hA2
    (fun v h1 h2 => hc3 v (by simp [h1, h2])) (by linarith only [hQ, hηn, hξε, hεn, hn00]) (by
      have : (1000 : ℝ) ≤ n := by linarith only [hnbig]
      exact_mod_cast this)
  have W4' : (n : ℝ) ≤ 4000 * W.card := by exact_mod_cast W4
  let c' : Fin n → Fin 4 := fun u => Equiv.swap 0 a (c u)
  have c'0 : ∀ u ∈ W, c' u = 0 := fun u hu => by
    show Equiv.swap 0 a (c u) = 0
    rw [(W1 u hu).2.2, Equiv.swap_apply_right]
  have c'3 : ∀ u, c u ≠ 3 → c' u ≠ 3 := by
    intro u hu h
    apply hu
    have h3 : Equiv.swap 0 a 3 = 3 := Equiv.swap_apply_of_ne_of_ne (by decide) ha3.symm
    exact (Equiv.swap 0 a).injective (h.trans h3.symm)
  have c'n : ∀ u v, c u ≠ c v → c' u ≠ c' v := fun u v h h' => h ((Equiv.swap 0 a).injective h')
  -- weights
  let p : Fin N → ℕ := fun i => (E.filter fun e => f e = i).card
  have hpE : ∑ i, (p i : ℝ) = E.card := by
    have : E.card = ∑ i, p i := Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ) (by simp)
    rw [this]
    push_cast
    rfl
  have hpc : ∀ i, (p i : ℝ) ≤ cap := fun i => by exact_mod_cast f2 i
  have hp0 : ∀ i, (0 : ℝ) ≤ p i := fun i => Nat.cast_nonneg _
  let pb : ℝ := E.card / N
  have hpb : 0 ≤ pb ∧ pb ≤ cap := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hN00, ← hpE]
    have := Finset.sum_le_card_nsmul Finset.univ (fun i => (p i : ℝ)) cap fun i _ => hpc i
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith only [this]
  obtain ⟨n', hn'⟩ : ∃ n' : ℝ, n' = n - A.card := ⟨_, rfl⟩
  have hn'1 : N * m ≤ n' := by linarith only [hsum, hExc0, hn']
  have hn'2 : 7 / 10 * n ≤ n' := by linarith only [hn', hAr, hnbig]
  have hn'3 : n' ≤ 76 / 100 * n := by
    have : (1 / 4 - η) * n ≤ A.card := hA1
    linarith only [this, hn', hηn, hξε, hεn, hn00]
  have hn'0 : 0 < n' := by linarith only [hn'1, hNm, hm0]
  let θ : ℝ := 10 * δ
  let ad : Fin N → ℝ := fun i => (p i - pb) / n' + θ - if i = j0 then N * θ else 0
  let w : Fin N → ℝ := fun i => 1 + N / β₁ * ad i
  have hadb : ∀ i, |N * ad i| ≤ 40 * ε := by
    intro i
    have h1 : |(p i - pb) / n'| ≤ cap / n' := by
      rw [abs_div, abs_of_pos hn'0]
      refine div_le_div_of_nonneg_right ?_ hn'0.le
      rw [abs_le]
      constructor <;> linarith only [hpc i, hp0 i, hpb.1, hpb.2]
    have h2 : N * (cap / n') ≤ 20 * ε := by
      rw [← mul_div_assoc, div_le_iff₀ hn'0]
      have h3 := mul_le_mul_of_nonneg_left hcap hN00.le
      have h4 := mul_le_mul_of_nonneg_left hn'1 (by positivity : 0 ≤ 20 * ε)
      linarith only [h3, h4]
    have h5 : N * |(p i - pb) / n'| ≤ 20 * ε := (mul_le_mul_of_nonneg_left h1 hN00.le).trans h2
    have h6 := abs_le.1 (le_of_eq (rfl : |(p i - pb) / n'| = _))
    have h7 : -(20 * ε) ≤ N * ((p i - pb) / n') ∧ N * ((p i - pb) / n') ≤ 20 * ε := by
      have g1 := mul_le_mul_of_nonneg_left h6.1 hN00.le
      have g2 := mul_le_mul_of_nonneg_left h6.2 hN00.le
      constructor <;> linarith only [g1, g2, h5]
    have h8 : N * (N * θ) ≤ 10 * ε := by
      show N * (N * (10 * δ)) ≤ _
      linarith only [K2]
    have h9 : N * θ ≤ 10 * ε := by
      show N * (10 * δ) ≤ _
      linarith only [K4]
    have h10 : 0 ≤ N * θ := by positivity
    have h11 : N * ad i = N * ((p i - pb) / n') + N * θ - if i = j0 then N * (N * θ) else 0 := by
      show N * ((p i - pb) / n' + θ - if i = j0 then N * θ else 0) = _
      split_ifs <;> ring
    have h12 : 0 ≤ N * (N * θ) := by positivity
    rw [h11, abs_le]
    split_ifs <;> constructor <;> linarith only [h7.1, h7.2, h8, h9, h10, h12]
  have hw : ∀ i, |w i - 1| ≤ κ / 4000 := by
    intro i
    have h1 : w i - 1 = N * ad i / β₁ := by
      show 1 + N / β₁ * ad i - 1 = _
      ring
    rw [h1, abs_div, abs_of_pos hβ0, div_le_iff₀ hβ0]
    refine (hadb i).trans ?_
    rw [hε]
    linarith only [mul_pos hβ0 hκ]
  have hwsum : ∑ i, w i = N := by
    have h1 : ∑ i, ad i = 0 := by
      simp only [ad, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, hpE, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have : (N : ℝ) * pb = E.card := by
        show (N : ℝ) * (E.card / N) = _
        field_simp
      rw [this]
      simp
    simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum, h1, mul_zero, add_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hw2 : ∀ i, 0 ≤ w i ∧ w i ≤ 2 := fun i => by
    have := abs_le.1 (hw i)
    constructor <;> linarith only [this.1, this.2, hκ1]
  obtain ⟨x, x1, x2⟩ := hcone N R r hNr hr0 hN3 hd' hsp' w hw
  let tri : Fin N × Fin N × Fin N → Prop := fun z => R.Adj z.1 z.2.1 ∧ R.Adj z.2.1 z.2.2 ∧ R.Adj z.1 z.2.2
  let Tf : Fin N ⊕ (Fin N × Fin N × Fin N) → Fin N × Fin N × Fin N :=
    Sum.elim (fun i => (i, s i, s (s i))) fun z => if tri z then z else (j0, s j0, s (s j0))
  let μ : Fin N ⊕ (Fin N × Fin N × Fin N) → ℝ :=
    Sum.elim (fun _ => (1 - β₁) / N) fun z => β₁ / N * x z.1 z.2.1 z.2.2
  have hTi : ∀ i, tri (i, s i, s (s i)) := by
    intro i
    have a1 := hs i
    have a2 := hs (s i)
    exact ⟨hτR _ _ a1.2.1.symm a1.1.symm, hτR _ _ a2.2.1.symm a2.1.symm,
      hτR _ _ a1.2.2.symm ((a2.1.trans a1.1).symm)⟩
  have hTf : ∀ j, tri (Tf j) := by
    rintro (i | z)
    · exact hTi i
    · show tri (if tri z then z else (j0, s j0, s (s j0)))
      split_ifs with h
      · exact h
      · exact hTi j0
  have hμ0 : ∀ j, 0 ≤ μ j := by
    rintro (i | z)
    · show 0 ≤ (1 - β₁) / N
      exact div_nonneg (by linarith only [hβ2]) hN00.le
    · exact mul_nonneg (by positivity) (x1 _ _ _).1
  have hμ1 : ∑ j, μ j = 1 := by
    rw [Fintype.sum_sum_type]
    have h1 : ∑ z : Fin N × Fin N × Fin N, x z.1 z.2.1 z.2.2 = N := by
      rw [← hwsum]
      simp only [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ => (x2 i).1
    have h2 : ∑ z : Fin N × Fin N × Fin N, μ (Sum.inr z) = β₁ / N * N := by
      calc ∑ z : Fin N × Fin N × Fin N, μ (Sum.inr z) =
          ∑ z : Fin N × Fin N × Fin N, β₁ / N * x z.1 z.2.1 z.2.2 := rfl
        _ = β₁ / N * N := by rw [← Finset.mul_sum, h1]
    have h3 : ∑ i : Fin N, μ (Sum.inl i) = N * ((1 - β₁) / N) := by
      show ∑ _i : Fin N, (1 - β₁) / (N : ℝ) = _
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [h2, h3]
    field_simp
    ring
  obtain ⟨Y, t, φ, Y1, Y2, Y3, Y4⟩ := hg n hnn F I Q W c' b N R r (Fin N ⊕ (Fin N × Fin N × Fin N)) Tf μ
    (hNr.trans (Nat.le_add_right _ _)) (by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      have h1 : N ^ 3 ≤ r₀ ^ 3 := Nat.pow_le_pow_left hNr 3
      have h2 : N * (N * N) = N ^ 3 := by ring
      show _ ≤ r₀ + r₀ ^ 3
      omega) hN3 hr0 hd' hsp' hF' (hQ.trans (mul_le_mul_of_nonneg_right hη1 hn00))
    (fun u hu v hv huv => ⟨c'n u v (hE u hu v hv huv).1, (hE u hu v hv huv).2⟩)
    (fun v h1 h2 => c'3 v (hc3 v (by simp [h1, h2])))
    (fun k => by
      have h := hC k
      rw [nc] at h
      refine le_trans (Finset.card_le_card fun u hu => ?_) h
      obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.1 hu).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [h1, h2], h3⟩) hμ0 hμ1 hTf
  let J := Fin N ⊕ (Fin N × Fin N × Fin N)
  have hJq : (Fintype.card J : ℝ) ≤ q := by
    have : Fintype.card J ≤ q := by
      simp only [J, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      have h1 : N ^ 3 ≤ r₀ ^ 3 := Nat.pow_le_pow_left hNr 3
      have h2 : N * (N * N) = N ^ 3 := by ring
      show _ ≤ r₀ + r₀ ^ 3
      omega
    exact_mod_cast this
  have hJe : 4 * (Fintype.card J : ℝ) * (ξ * n) ≤ 4 * δ * n := by
    have h1 : (Fintype.card J : ℝ) * ξ ≤ q * ξ := mul_le_mul_of_nonneg_right hJq hξ.le
    have h2 := mul_le_mul_of_nonneg_right (h1.trans hqδ) hn00
    linarith only [h2]
  let Ty : J → Fin 4 → Fin N := fun j => ![(Tf j).1, (Tf j).2.1, (Tf j).2.2, (Tf j).1]
  have mg := marg s sb x w R Tf (fun i => rfl) (fun z hz => if_pos ((x1 _ _ _).2.1 hz)) x2
    ((1 - β₁) / N) (β₁ / N)
  let nn : Fin 4 → ℝ := fun a => ((Finset.univ.filter fun u => u ∉ I ∧ u ∉ Y ∧ c' u = a).card : ℝ)
  obtain ⟨nt, hnt⟩ : ∃ nt : ℝ, nt = ((Finset.univ.filter fun u => u ∉ I ∧ u ∉ Y).card : ℝ) := ⟨_, rfl⟩
  have hnn3 : nn 3 = 0 := by
    show ((Finset.univ.filter fun u => u ∉ I ∧ u ∉ Y ∧ c' u = 3).card : ℝ) = 0
    rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro u - ⟨h1, h2, h3⟩
    exact (Y2 u h1 h2).1 h3
  have hnns : ∑ a, nn a = nt := by
    have : (Finset.univ.filter fun u => u ∉ I ∧ u ∉ Y).card =
        ∑ a, (Finset.univ.filter fun u => u ∉ I ∧ u ∉ Y ∧ c' u = a).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := c') (t := Finset.univ) (by simp)]
      simp only [Finset.filter_filter, and_assoc]
    rw [hnt, this]
    push_cast
    rfl
  have avg : ∀ (g : Fin 4 → ℝ) (K : ℝ), (∀ a, a ≠ 3 → g a = K) → ∑ a, g a * nn a = K * nt := by
    intro g K hgK
    rw [← hnns, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : a = 3
    · rw [h, hnn3, mul_zero, mul_zero]
    · rw [hgK a h]
  have hU : ((Finset.univ.filter fun u => u ∉ I).card : ℝ) = n' := by
    have h1 : (Finset.univ.filter fun u => u ∉ I) = Iᶜ := by ext; simp
    have h2 : I.card ≤ n := by simpa using Finset.card_le_univ I
    rw [h1, Finset.card_compl, Fintype.card_fin, Nat.cast_sub h2, hn', hIA]
  have hnt1 : nt ≤ n' := by
    rw [hnt, ← hU]
    refine Nat.cast_le.2 (Finset.card_le_card fun u hu => ?_)
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hu).2.1⟩
  have hYs : ∀ (pp : Fin n → Prop) [DecidablePred pp], ((Finset.univ.filter fun u => u ∉ I ∧ pp u).card : ℝ) ≤
      (Finset.univ.filter fun u => u ∉ I ∧ u ∉ Y ∧ pp u).card + Y.card := by
    intro pp _
    have : (Finset.univ.filter fun u => u ∉ I ∧ pp u) ⊆
        (Finset.univ.filter fun u => u ∉ I ∧ u ∉ Y ∧ pp u) ∪ Y := by
      intro u hu
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hu).2
      by_cases h : u ∈ Y
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h, h2⟩)
    exact_mod_cast (Finset.card_le_card this).trans (Finset.card_union_le _ _)
  have hnt2 : n' ≤ nt + ξ * n := by
    have := hYs fun _ => True
    simp only [and_true] at this
    rw [← hU, hnt]
    linarith only [this, Y1]
  have hnt0 : 0 ≤ nt := by rw [hnt]; positivity
  -- loads of the clusters
  have ld1 : ∀ i, |((Finset.univ.filter fun u => u ∉ I ∧ u ∉ Y ∧ φ u = i).card : ℝ) -
      (1 / N + ad i) * nt| ≤ 4 * δ * n := by
    intro i
    have h1 := loads I Y c' t φ Ty μ (ξ * n) (fun u hu hu' => (Y2 u hu hu').2) (fun a j => (Y4 a j).1)
      (fun _ => True) i
    rw [avg _ ((1 - β₁) / N + β₁ / N * w i) (fun a ha => by
      simp only [and_true]
      exact (mg i a ha).1)] at h1
    simp only [true_and] at h1
    have h2 : (1 - β₁) / N + β₁ / N * w i = 1 / N + ad i := by
      show (1 - β₁) / N + β₁ / N * (1 + N / β₁ * ad i) = _
      field_simp
      ring
    rw [h2] at h1
    exact h1.trans hJe
  have hlam : ∀ i, 0 ≤ 1 / N + ad i ∧ 1 / N + ad i ≤ 2 := by
    intro i
    have h1 := abs_le.1 (hadb i)
    have h2 : (N : ℝ) * (1 / N + ad i) = 1 + N * ad i := by field_simp
    have h3 : (0 : ℝ) ≤ N * (1 / N + ad i) := by rw [h2]; linarith only [h1.1, hε9]
    have h4 : 0 ≤ 1 / N + ad i := by
      by_contra h
      push Not at h
      exact absurd h3 (not_le.2 (mul_neg_of_pos_of_neg hN00 h))
    refine ⟨h4, ?_⟩
    have h5 : (N : ℝ) * (1 / N + ad i) ≤ 2 := by rw [h2]; linarith only [h1.2, hε9]
    exact (le_mul_of_one_le_left h4 hN1).trans h5
  let ct : Fin N → ℝ := fun i => ((Finset.univ.filter fun u => u ∉ I ∧ φ u = i).card : ℝ)
  have hVE : ∀ i, ((V i \ E).card : ℝ) ≤ m ∧ m - ξ * n ≤ ((V i \ E).card : ℝ) ∧ ((V i ∩ E).card : ℝ) ≤ ξ * n := by
    intro i
    have h1 := Finset.card_sdiff_add_card_inter (V i) E
    rw [(hV1 i).1] at h1
    have h2 : ((V i \ E).card : ℝ) + (V i ∩ E).card = m := by exact_mod_cast h1
    have h3 : ((V i ∩ E).card : ℝ) ≤ X.card := by
      refine Nat.cast_le.2 (Finset.card_le_card fun v hv => ?_)
      obtain ⟨v1, v2⟩ := Finset.mem_inter.1 hv
      rcases ((hEm v).1 v2).2 with h | h
      · exact absurd v1 (h i)
      · exact h
    have h4 : (0 : ℝ) ≤ (V i ∩ E).card := Nat.cast_nonneg _
    refine ⟨?_, ?_, ?_⟩ <;> linarith only [h2, h3, h4, hXξ]
  have ld2 : ∀ i, i ≠ j0 → p i + ((V i \ E).card : ℝ) ≤ ct i ∧ ct i ≤ p i + ((V i \ E).card : ℝ) + 20 * δ * n := by
    intro i hi
    have h1 := abs_le.1 (ld1 i)
    have h2 := hYs fun u => φ u = i
    have h3 : ((Finset.univ.filter fun u => u ∉ I ∧ u ∉ Y ∧ φ u = i).card : ℝ) ≤ ct i := by
      refine Nat.cast_le.2 (Finset.card_le_card fun u hu => ?_)
      obtain ⟨g1, g2, g3⟩ := (Finset.mem_filter.1 hu).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, g1, g3⟩
    have h4 : (1 / N + ad i) * nt ≤ (1 / N + ad i) * n' := mul_le_mul_of_nonneg_left hnt1 (hlam i).1
    have h5 : (1 / N + ad i) * n' ≤ (1 / N + ad i) * nt + 2 * (ξ * n) := by
      have g1 := mul_le_mul_of_nonneg_left hnt2 (hlam i).1
      have g2 := mul_le_mul_of_nonneg_right (hlam i).2 (by positivity : 0 ≤ ξ * n)
      linarith only [g1, g2]
    have h6 : (1 / N + ad i) * n' = n' / N + p i - pb + 10 * δ * n' := by
      show (1 / N + ((p i - pb) / n' + 10 * δ - if i = j0 then N * θ else 0)) * n' = _
      rw [if_neg hi]
      field_simp
      ring
    have h7 : n' / N - pb ≤ m ∧ m - X.card ≤ n' / N - pb := by
      have e1 : n' / N - pb = (n' - E.card) / N := by
        show n' / N - E.card / N = _
        ring
      rw [e1]
      constructor
      · rw [div_le_iff₀ hN00]
        linarith only [hsum, hn', hEE]
      · rw [le_div_iff₀ hN00]
        have : (X.card : ℝ) ≤ X.card * N := by
          exact le_mul_of_one_le_right (Nat.cast_nonneg _) hN1
        linarith only [hsum, hn', hEX, this]
    have h8 := hVE i
    have h9 : 7 * δ * n ≤ 10 * δ * n' := by
      linarith only [mul_le_mul_of_nonneg_left hn'2 hδ0.le]
    have h10 : 10 * δ * n' ≤ 76 / 10 * δ * n := by
      linarith only [mul_le_mul_of_nonneg_left hn'3 hδ0.le]
    have h11 : 0 ≤ δ * n := by positivity
    have h12 : ct i ≤ ((Finset.univ.filter fun u => u ∉ I ∧ u ∉ Y ∧ φ u = i).card : ℝ) + Y.card := h2
    constructor
    · linarith only [h7.1, h7.2, h1.1, h1.2, h8.1, h8.2.1, h3, h4, h5, h6, h9, h10, h11, h12, hXξ, hξn, Y1]
    · linarith only [h7.1, h7.2, h1.1, h1.2, h8.1, h8.2.1, h3, h4, h5, h6, h9, h10, h11, h12, hXξ, hξn, Y1]
  -- device types
  have hdev : ∀ i, ∃ z : Fin N × Fin N, R.Adj i z.1 ∧ R.Adj z.1 z.2 ∧ R.Adj i z.2 ∧ R.Adj j0 z.1 ∧ R.Adj j0 z.2 := by
    intro i
    have e1 := Finset.card_inter_add_card_union (Finset.univ.filter fun j => R.Adj i j)
      (Finset.univ.filter fun j => R.Adj j0 j)
    have e2 := Finset.card_le_univ ((Finset.univ.filter fun j => R.Adj i j) ∪ Finset.univ.filter fun j => R.Adj j0 j)
    rw [Fintype.card_fin] at e2
    have e3 : ((Finset.univ.filter fun j => R.Adj i j).card : ℝ) + (Finset.univ.filter fun j => R.Adj j0 j).card ≤
        ((Finset.univ.filter fun j => R.Adj i j) ∩ Finset.univ.filter fun j => R.Adj j0 j).card + 3 * r := by
      rw [← hN3]
      exact_mod_cast (by omega)
    obtain ⟨y, hy, z, hz, hyz⟩ := hsp' ((Finset.univ.filter fun j => R.Adj i j) ∩
      Finset.univ.filter fun j => R.Adj j0 j) (by linarith only [hd' i, hd' j0, e3, mul_pos hκ hr0])
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hy hz
    exact ⟨(y, z), hy.1, hyz, hz.1, hy.2, hz.2⟩
  choose z hz using hdev
  let dv : Fin N → J := fun i => Sum.inr (i, z i)
  have hdvT : ∀ i, Tf (dv i) = (i, z i) := fun i => if_pos ⟨(hz i).1, (hz i).2.1, (hz i).2.2.1⟩
  have hYB : ((Y.biUnion B).card : ℝ) ≤ 16 * (ξ * n) := by
    have h1 : (Y.biUnion B).card ≤ Y.card * 16 := Finset.card_biUnion_le_card_mul _ _ _ fun y _ => hBc y
    have h2 : ((Y.biUnion B).card : ℝ) ≤ Y.card * 16 := by exact_mod_cast h1
    linarith only [h2, Y1]
  have far : ∀ (Z : Finset (Fin n)) (j : J), ((Z.filter fun u => u ∉ I ∧ u ∉ Y ∧ c' u = 0 ∧ t u = j).card : ℝ) -
      16 * (ξ * n) ≤ (Z.filter fun u => u ∉ I ∧ Disjoint (B u) Y ∧ c' u = 0 ∧ t u = j).card := by
    intro Z j
    have h1 : (Z.filter fun u => u ∉ I ∧ u ∉ Y ∧ c' u = 0 ∧ t u = j) ⊆
        (Z.filter fun u => u ∉ I ∧ Disjoint (B u) Y ∧ c' u = 0 ∧ t u = j) ∪ Y.biUnion B := by
      intro u hu
      obtain ⟨g0, g1, g2, g3, g4⟩ := Finset.mem_filter.1 hu
      by_cases h : Disjoint (B u) Y
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨g0, g1, h, g3, g4⟩)
      · rw [Finset.not_disjoint_iff] at h
        obtain ⟨y, y1, y2⟩ := h
        exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨y, y2, hBs _ _ y1⟩)
    have h2 : ((Z.filter fun u => u ∉ I ∧ u ∉ Y ∧ c' u = 0 ∧ t u = j).card : ℝ) ≤
        (Z.filter fun u => u ∉ I ∧ Disjoint (B u) Y ∧ c' u = 0 ∧ t u = j).card + (Y.biUnion B).card := by
      exact_mod_cast (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    linarith only [h2, hYB]
  have hξ5 : ξ * n ≤ 1 / 10 ^ 12 * n := hξε.trans hεn
  have hWn : (n : ℝ) / 5000 ≤ (W.filter fun u => u ∉ I ∧ u ∉ Y ∧ c' u = 0).card := by
    have h1 : W ⊆ (W.filter fun u => u ∉ I ∧ u ∉ Y ∧ c' u = 0) ∪ Y := by
      intro u hu
      by_cases h : u ∈ Y
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hu, (W1 u hu).1, h, c'0 u hu⟩)
    have h2 : (W.card : ℝ) ≤ (W.filter fun u => u ∉ I ∧ u ∉ Y ∧ c' u = 0).card + Y.card := by
      exact_mod_cast (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    linarith only [h2, W4', Y1, hξ5]
  have hn0 : (n : ℝ) / 5000 ≤ (Finset.univ.filter fun u => u ∉ I ∧ u ∉ Y ∧ c' u = 0).card := by
    refine hWn.trans (Nat.cast_le.2 (Finset.card_le_card ?_))
    exact Finset.filter_subset_filter _ (Finset.subset_univ _)
  have hflip : ∀ i, 20 * δ * n ≤ (Finset.univ.filter fun u => u ∉ I ∧ Disjoint (B u) Y ∧ c' u = 0 ∧ t u = dv i).card := by
    intro i
    have h1 := (abs_le.1 (Y4 0 (dv i)).1).1
    have h2 := far Finset.univ (dv i)
    have h3 : β₁ / N * ξ₂ ≤ μ (dv i) := by
      show _ ≤ β₁ / N * x i (z i).1 (z i).2
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact hξ21.trans ((x1 _ _ _).2.2 (hz i).1 (hz i).2.1 (hz i).2.2.1)
    have h4 : 10 ^ 6 * δ ≤ β₁ / N * ξ₂ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hN00]
      linarith only [K3]
    have h5 : 10 ^ 6 * δ * (n / 5000) ≤ μ (dv i) *
        (Finset.univ.filter fun u => u ∉ I ∧ u ∉ Y ∧ c' u = 0).card :=
      mul_le_mul (h4.trans h3) hn0 (by positivity) (hμ0 _)
    have h6 : 0 ≤ δ * n := by positivity
    linarith only [h1, h2, h5, h6, hξn]
  -- final step
  refine final F T A X I Y E W D B V R τ s c' t Ty φ Sum.inl dv f j0 κ β m (ξ * n) hF' hB0 hB1 hB2 hBs hBc
    hIA (fun i => (hV1 i).2) hV2 hEm (fun y hy => (hX y hy).1) (fun i => by rw [(hV1 i).1])
    (fun i => (hVE i).2.2) (fun y hy => (hX y hy).2.trans hηn) ?_ ?_ hκ hκ1 (fun i => (hs i).1)
    (fun e he => (Finset.mem_filter.1 (f1 e he)).2) Y2 Y3 (fun i => ⟨rfl, rfl, rfl⟩) W2 W3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · linarith only [hξn, K6, hεκm, mul_pos hκ hm0]
  · linarith only [hξn, K6, hεβm, hββm, mul_pos hβ hm0, mul_pos hβ0 hm0]
  · intro i
    have h1 := (abs_le.1 (Y4 0 (Sum.inl i)).2).1
    have h2 := far W (Sum.inl i)
    have h3 : (m : ℝ) / 6000 ≤ μ (Sum.inl i) * (W.filter fun u => u ∉ I ∧ u ∉ Y ∧ c' u = 0).card := by
      have g1 : μ (Sum.inl i) = (1 - β₁) / N := rfl
      have g2 := mul_le_mul_of_nonneg_left hWn (hμ0 (Sum.inl i))
      refine le_trans ?_ g2
      rw [g1, div_mul_eq_mul_div, le_div_iff₀ hN00]
      have g3 : 9 / 10 * ((n : ℝ) / 5000) ≤ (1 - β₁) * (n / 5000) :=
        mul_le_mul_of_nonneg_right (by linarith only [hβ2]) (by positivity)
      linarith only [g3, hnm, hNm, hm0]
    have h4 := hpc i
    have h5 : ε * m ≤ 1 / 10 ^ 12 * m := mul_le_mul_of_nonneg_right hε9 hm0.le
    have h6 : (p i : ℝ) ≤ (W.filter fun u => u ∉ I ∧ Disjoint (B u) Y ∧ c' u = 0 ∧ t u = Sum.inl i).card := by
      linarith only [h1, h2, h3, h4, h5, hcap, hξn, K6, hm0]
    exact_mod_cast h6
  · intro i hi
    have e : Ty (dv i) = ![i, (z i).1, (z i).2, i] := by
      show ![(Tf (dv i)).1, (Tf (dv i)).2.1, (Tf (dv i)).2.2, (Tf (dv i)).1] = _
      rw [hdvT]
    rw [e]
    exact ⟨rfl, (hz i).2.2.2.1, (hz i).2.2.2.2, fun j => Sum.inr_ne_inl⟩
  · intro i hi
    refine (Nat.cast_le (α := ℝ)).1 ?_
    rw [Nat.cast_add]
    exact (ld2 i hi).1
  · intro i hi
    have h1 := (ld2 i hi).2.trans (add_le_add le_rfl (hflip i))
    refine (Nat.cast_le (α := ℝ)).1 ?_
    rw [Nat.cast_add, Nat.cast_add]
    exact h1
  · linarith only [Y1, hξn, K6, hεβm, hββm, mul_pos hβ hm0, mul_pos hβ0 hm0]
  · linarith only [hXξ, hξn, K6, hεβm, hββm, mul_pos hβ hm0, mul_pos hβ0 hm0]
  · intro i
    have h1 := loads I Y c' t φ Ty μ (ξ * n) (fun u hu hu' => (Y2 u hu hu').2) (fun a j => (Y4 a j).1)
      (fun j => ∀ l, j ≠ Sum.inl l) i
    rw [avg _ (β₁ / N * w i) (fun a ha => (mg i a ha).2)] at h1
    have h2 := (abs_le.1 (h1.trans hJe)).2
    have h3 : β₁ / N * w i * nt ≤ 4 * β₁ * m := by
      have g1 : β₁ / N * w i * nt ≤ β₁ / N * 2 * (2 * (N * m)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hw2 i).2 (by positivity)) (by linarith only [hnt1, hn'3, hn2, hn00]) hnt0 (by positivity)
      refine g1.trans (le_of_eq ?_)
      field_simp
      ring
    linarith only [h2, h3, K6, hεβm, hββm, mul_pos hβ hm0, mul_pos hβ0 hm0]
  · have h1 : ∀ i ∈ Finset.univ.erase j0, ct i - p i - ((V i \ E).card : ℝ) ≤ 20 * δ * n := fun i hi => by
      linarith only [(ld2 i (Finset.ne_of_mem_erase hi)).2]
    have h2 := Finset.sum_le_card_nsmul _ _ _ h1
    refine le_trans h2 ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h3 : ((N - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le _ _
    have h4 : ((N - 1 : ℕ) : ℝ) * (20 * δ * n) ≤ N * (20 * δ * n) := mul_le_mul_of_nonneg_right h3 (by positivity)
    have h5 : N * (20 * δ * n) ≤ 40 * (N ^ 2 * δ) * m := by
      have := mul_le_mul_of_nonneg_left hn2 (by positivity : 0 ≤ N * (20 * δ))
      linarith only [this]
    have h6 := mul_le_mul_of_nonneg_right K2 hm0.le
    linarith only [h3, h4, h5, h6, hεβm, hββm, mul_pos hβ hm0, mul_pos hβ0 hm0]
  · intro i
    have h1 : (E.filter fun e => τ (f e) = τ i).card ≤ 3 * cap := by
      rw [← hτ' (τ i)]
      have : (E.filter fun e => τ (f e) = τ i) ⊆ (Finset.univ.filter fun j => τ j = τ i).biUnion fun j =>
          E.filter fun e => f e = j := by
        intro e he
        obtain ⟨g1, g2⟩ := Finset.mem_filter.1 he
        exact Finset.mem_biUnion.2 ⟨f e, Finset.mem_filter.2 ⟨Finset.mem_univ _, g2⟩, Finset.mem_filter.2 ⟨g1, rfl⟩⟩
      exact (Finset.card_le_card this).trans (Finset.card_biUnion_le_card_mul _ _ _ fun j _ => f2 j)
    have h2 : ((E.filter fun e => τ (f e) = τ i).card : ℝ) ≤ 3 * cap := by exact_mod_cast h1
    linarith only [h2, hcap, hεβm, hββm, mul_pos hβ hm0, mul_pos hβ0 hm0]
  · positivity

end OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H3_R1_H3_R1_H2_R1_H2_R1_H3

theorem OMA.solution : OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H3_R1_H3_R1_H2_R1_H2_R1.H3 :=
  OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H3_R1_H3_R1_H2_R1_H2_R1_H3.goal
