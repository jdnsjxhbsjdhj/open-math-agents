import OMAReductions.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @surjray
/-
# Erdős 810 via exact interpolation of two safe matchings

Remove the unbounded price on a subset E. For a fixed E, matrix and
certificate, two safe matchings suffice to meet the hit target exactly
in expectation, and the quadratic budget in expectation. The mixing
probabilities have a common denominator at most the board area.

The finite lemma and both directions of the reduction are proved below.
The existence of the templates in the new H2 remains open.
-/

namespace OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset SimpleGraph

/-- Here h counts hits and f is a signed surplus. A zero-hit option with
nonnegative surplus permits exact interpolation even for a pure response. -/
def H1 : Prop :=
  ∀ (I : Type) [Fintype I] (n s : ℕ) (h : I → ℕ) (f : I → ℤ),
    0 < n → (∀ i, h i ≤ n) → (∃ i, h i = 0 ∧ 0 ≤ f i) →
    ((∀ a c : ℕ, ∃ i, 0 ≤ (a : ℤ) * ((n : ℤ) * h i - s) + (c : ℤ) ^ 2 * f i) ↔
      ∃ (i j : I) (u v d : ℕ), 0 < d ∧ d ≤ n ∧ u + v = n * d ∧
        u * h i + v * h j = d * s ∧ 0 ≤ (u : ℤ) * f i + (v : ℤ) * f j)

/-- Choose the support before the challenges. The two matchings may
depend on the test. Their multiplicities u and v total n*d for n = b*m. -/
def H2 : Prop :=
  ∃ K k : ℕ, 0 < K ∧ 0 < k ∧
    ∀ N b m : ℕ, k ≤ b → k ≤ m → 2 * (b * m) ≤ N → N ≤ 4 * (b * m) →
    ∃ (G : SimpleGraph (Fin N)) (T : Finset (Sym2 (Fin N)))
      (l r : Fin (b * m) → Fin N)
      (x y : Sym2 (Fin N) → Fin (b * m)),
      Function.Injective l ∧ Function.Injective r ∧ (∀ i j, l i ≠ r j) ∧
      (∀ e ∈ T, e = s(l (x e), r (y e))) ∧
      (↑T : Set (Sym2 (Fin N))) ⊆ G.edgeSet ∧ N ^ 2 ≤ K * T.card ∧
      ∀ E : Finset (Sym2 (Fin N)), E ⊆ T →
        ∀ (D : ℕ) (X : Fin (b * m) → Fin (b * m) → ℤ),
        (∀ v : Fin (b * m) → ℤ,
          (∑ j, (∑ i, v i * X i j) ^ 2) ≤ (D : ℤ) * ∑ i, (v i) ^ 2) →
        let safe := fun S : Finset (Sym2 (Fin N)) =>
          S ⊆ T ∧ (∀ i j w, s(i,j) ∈ S → s(i,w) ∈ S → j = w) ∧
          (∀ i j u v, Erdos810.IsC4 G i j u v → s(i,j) ∈ S → s(u,v) ∉ S)
        let f := fun S : Finset (Sym2 (Fin N)) =>
          ((b * m : ℕ) : ℤ) * (∑ e ∈ S, ∑ g ∈ S, X (x e) (y g) * X (x g) (y e)) +
          (m : ℤ) * (∑ i, ∑ j, (X i j) ^ 2) + (b : ℤ) * ((b * m : ℕ) : ℤ) * D
        ∃ (P Q : Finset (Sym2 (Fin N))) (u v d : ℕ), safe P ∧ safe Q ∧
          0 < d ∧ d ≤ b * m ∧ u + v = b * m * d ∧
          u * (P ∩ E).card + v * (Q ∩ E).card = d * E.card ∧
          0 ≤ (u : ℤ) * f P + (v : ℤ) * f Q


/-- A nonnegative scalar price and a squared integer multiplier are dual
to either one feasible response or a mixture of two responses. -/
theorem two_response {α : Type*} [Fintype α] (g f : α → ℤ) :
    (∀ a c : ℕ, ∃ i, 0 ≤ (a : ℤ) * g i + (c : ℤ) ^ 2 * f i) ↔
    (∃ i j, 0 ≤ g i ∧ (0 ≤ f i ∨ (g j < 0 ∧ 0 ≤ g i * f j - g j * f i))) := by
  classical
  constructor
  · intro h
    by_cases good : ∃ i, 0 ≤ g i ∧ 0 ≤ f i
    · obtain ⟨i, hi, fi⟩ := good
      exact ⟨i, i, hi, Or.inl fi⟩
    obtain ⟨e, he⟩ := h 0 1
    have fe : 0 ≤ f e := by simpa using he
    have ge : g e < 0 := lt_of_not_ge fun hg => good ⟨e, hg, fe⟩
    let s := Finset.univ.filter fun i => g i < 0 ∧ 0 ≤ f i
    have se : e ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ge, fe⟩
    obtain ⟨j, hj, hmax⟩ :=
      s.exists_max_image (fun i => (f i : ℚ) / -(g i : ℚ)) ⟨e, se⟩
    obtain ⟨gj, fj⟩ := (Finset.mem_filter.mp hj).2
    obtain ⟨k, _, hk⟩ :=
      Finset.univ.exists_max_image g ⟨e, Finset.mem_univ _⟩
    let B : ℤ := |g k| + 1
    have hB : 0 < B := by unfold B; positivity
    have hb (i : α) : g i < B :=
      lt_of_le_of_lt ((hk i (Finset.mem_univ i)).trans (le_abs_self _))
        (lt_add_one _)
    -- Choose a price slightly above the largest nonnegative break point
    -- among the responses with negative g.
    let c := -g j * B
    let a := c * (B * f j + 1)
    have hc : 0 < c := mul_pos (neg_pos.mpr gj) hB
    have ha : 0 ≤ a := mul_nonneg hc.le (by positivity)
    obtain ⟨i, hi⟩ := h a.toNat c.toNat
    rw [Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hc.le] at hi
    have hs : 0 ≤ B * (g i * f j - g j * f i) + g i := by
      apply nonneg_of_mul_nonneg_right _ hc
      calc
        0 ≤ a * g i + c ^ 2 * f i := hi
        _ = c * (B * (g i * f j - g j * f i) + g i) := by unfold a c; ring
    -- A negative integer determinant would be at most minus one.
    have hd : 0 ≤ g i * f j - g j * f i := by
      by_contra! hneg
      have hle : g i * f j - g j * f i ≤ -1 := by omega
      have hm := mul_le_mul_of_nonneg_left hle hB.le
      linarith only [hm, hs, hb i]
    refine ⟨i, j, ?_, Or.inr ⟨gj, hd⟩⟩
    by_contra! gi
    have fi : 0 ≤ f i := by
      by_contra! hn
      linarith only [hd, mul_nonpos_of_nonpos_of_nonneg gi.le fj,
        mul_pos_of_neg_of_neg gj hn]
    have hr := hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, gi, fi⟩)
    have hiq : 0 < -(g i : ℚ) := neg_pos.mpr (by exact_mod_cast gi)
    have hjq : 0 < -(g j : ℚ) := neg_pos.mpr (by exact_mod_cast gj)
    have hq := (div_le_div_iff₀ hiq hjq).mp hr
    have hcmp : f i * -g j ≤ f j * -g i := by exact_mod_cast hq
    have hle : g i * f j - g j * f i ≤ 0 := by linarith only [hcmp]
    linarith only [hs, mul_nonpos_of_nonneg_of_nonpos hB.le hle, gi]
  · rintro ⟨i, j, gi, hi⟩ a c
    by_cases h : 0 ≤ (a : ℤ) * g i + (c : ℤ) ^ 2 * f i
    · exact ⟨i, h⟩
    rcases hi with fi | ⟨gj, hd⟩
    · exact False.elim (h (by positivity))
    refine ⟨j, ?_⟩
    by_contra! hj
    have hpos := mul_pos_of_neg_of_neg gj (lt_of_not_ge h)
    have hnon := mul_nonpos_of_nonneg_of_nonpos gi hj.le
    have hdet := mul_nonneg (sq_nonneg (c : ℤ)) hd
    linarith only [hpos, hnon, hdet]

/-- Clear the denominators of the interpolated hit count. -/
theorem interpolate : H1 := by
  intro I _ n s h f hn cap empty
  let g := fun i => (n : ℤ) * h i - s
  constructor
  · intro tests
    obtain ⟨i, j, hi, reply⟩ := (two_response g f).mp tests
    have big : s ≤ n * h i := by
      exact_mod_cast (sub_nonneg.mp hi)
    rcases reply with fi | ⟨hj, det⟩
    · obtain ⟨e, he, fe⟩ := empty
      by_cases hzero : h i = 0
      · have hs : s = 0 := by simpa [hzero] using big
        exact ⟨i, e, n, 0, 1, by omega, hn, by simp, by simp [hzero, hs], by positivity⟩
      refine ⟨i, e, s, n * h i - s, h i, by omega, cap i, by omega, ?_, ?_⟩
      · simp [he, mul_comm]
      · positivity
    have small : n * h j < s := by
      exact_mod_cast (sub_neg.mp hj)
    have hji : h j < h i := by
      by_contra! bad
      exact (not_lt.mpr (big.trans (Nat.mul_le_mul_left n bad))) small
    refine ⟨i, j, s - n * h j, n * h i - s, h i - h j, by omega,
      (Nat.sub_le _ _).trans (cap i), ?_, ?_, ?_⟩
    · rw [Nat.mul_sub]
      omega
    · apply Int.ofNat_inj.mp
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
          Nat.cast_sub small.le, Nat.cast_sub big, Nat.cast_sub hji.le]
      push_cast
      ring
    · rw [Nat.cast_sub small.le, Nat.cast_sub big]
      push_cast
      unfold g at det
      linarith only [det]
  · rintro ⟨i, j, u, v, d, hd, _, total, exactHits, favg⟩ a c
    have pos : 0 < u + v := by rw [total]; exact Nat.mul_pos hn hd
    have ht : (u : ℤ) + v = (n : ℤ) * d := by exact_mod_cast total
    have he : (u : ℤ) * h i + (v : ℤ) * h j = (d : ℤ) * s := by exact_mod_cast exactHits
    have balance : (u : ℤ) * g i + (v : ℤ) * g j = 0 := by
      unfold g
      linear_combination (n : ℤ) * he - (s : ℤ) * ht
    by_contra! bad
    have hit (k : I) : (a : ℤ) * g k + (c : ℤ) ^ 2 * f k < 0 := bad k
    have neg : (u : ℤ) * ((a : ℤ) * g i + (c : ℤ) ^ 2 * f i) +
        (v : ℤ) * ((a : ℤ) * g j + (c : ℤ) ^ 2 * f j) < 0 := by
      by_cases hu : 0 < u
      · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (by positivity) (hit i))
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) (hit j).le)
      have hv : 0 < v := by omega
      exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (by positivity) (hit i).le)
        (mul_neg_of_pos_of_neg (by positivity) (hit j))
    linarith only [neg, congrArg (fun z : ℤ => (a : ℤ) * z) balance,
      mul_nonneg (sq_nonneg (c : ℤ)) favg]


/-- On each embedded template the profile condition and the original tests
are equivalent. Only the two shores and their matching property are used
in the upper bound for the number of hits. -/
theorem on_template (bridge : H1) {N b m : ℕ} (hn : 0 < b * m)
    (G : SimpleGraph (Fin N)) (T : Finset (Sym2 (Fin N)))
    (l r : Fin (b * m) → Fin N) (x y : Sym2 (Fin N) → Fin (b * m))
    (coord : ∀ e ∈ T, e = s(l (x e), r (y e))) :
    (
      ∀ E : Finset (Sym2 (Fin N)), E ⊆ T →
        ∀ (a D : ℕ) (X : Fin (b * m) → Fin (b * m) → ℤ),
        (∀ v : Fin (b * m) → ℤ,
          (∑ j, (∑ i, v i * X i j) ^ 2) ≤ (D : ℤ) * ∑ i, (v i) ^ 2) →
        ∃ P : Finset (Sym2 (Fin N)), P ⊆ T ∧
          (∀ i j w, s(i,j) ∈ P → s(i,w) ∈ P → j = w) ∧
          (∀ i j u v, Erdos810.IsC4 G i j u v → s(i,j) ∈ P → s(u,v) ∉ P) ∧
          (a : ℤ) * E.card ≤
            ((b * m : ℕ) : ℤ) * a * (P ∩ E).card +
            ((b * m : ℕ) : ℤ) * (∑ e ∈ P, ∑ f ∈ P, X (x e) (y f) * X (x f) (y e)) +
            (m : ℤ) * (∑ i, ∑ j, (X i j) ^ 2) +
            (b : ℤ) * ((b * m : ℕ) : ℤ) * D) ↔
    (
      ∀ E : Finset (Sym2 (Fin N)), E ⊆ T →
        ∀ (D : ℕ) (X : Fin (b * m) → Fin (b * m) → ℤ),
        (∀ v : Fin (b * m) → ℤ,
          (∑ j, (∑ i, v i * X i j) ^ 2) ≤ (D : ℤ) * ∑ i, (v i) ^ 2) →
        let safe := fun S : Finset (Sym2 (Fin N)) =>
          S ⊆ T ∧ (∀ i j w, s(i,j) ∈ S → s(i,w) ∈ S → j = w) ∧
          (∀ i j u v, Erdos810.IsC4 G i j u v → s(i,j) ∈ S → s(u,v) ∉ S)
        let f := fun S : Finset (Sym2 (Fin N)) =>
          ((b * m : ℕ) : ℤ) * (∑ e ∈ S, ∑ g ∈ S, X (x e) (y g) * X (x g) (y e)) +
          (m : ℤ) * (∑ i, ∑ j, (X i j) ^ 2) + (b : ℤ) * ((b * m : ℕ) : ℤ) * D
        ∃ (P Q : Finset (Sym2 (Fin N))) (u v d : ℕ), safe P ∧ safe Q ∧
          0 < d ∧ d ≤ b * m ∧ u + v = b * m * d ∧
          u * (P ∩ E).card + v * (Q ∩ E).card = d * E.card ∧
          0 ≤ (u : ℤ) * f P + (v : ℤ) * f Q) := by
  classical
  let safe := fun S : Finset (Sym2 (Fin N)) =>
    S ⊆ T ∧ (∀ i j w, s(i,j) ∈ S → s(i,w) ∈ S → j = w) ∧
    (∀ i j u v, Erdos810.IsC4 G i j u v → s(i,j) ∈ S → s(u,v) ∉ S)
  let I := {S : Finset (Sym2 (Fin N)) // safe S}
  let hits := fun (E : Finset (Sym2 (Fin N))) (i : I) => (i.val ∩ E).card
  let score := fun (D : ℕ) (X : Fin (b * m) → Fin (b * m) → ℤ) (i : I) =>
    ((b * m : ℕ) : ℤ) * (∑ e ∈ i.val, ∑ g ∈ i.val, X (x e) (y g) * X (x g) (y e)) +
    (m : ℤ) * (∑ a, ∑ j, (X a j) ^ 2) + (b : ℤ) * ((b * m : ℕ) : ℤ) * D
  have cap (E : Finset (Sym2 (Fin N))) (i : I) : hits E i ≤ b * m := by
    have inj : Set.InjOn x (↑i.val) := by
      intro e he g hg eq
      have ce := coord e (i.property.1 he)
      have cg := coord g (i.property.1 hg)
      have me : s(l (x e), r (y e)) ∈ i.val := by rw [← ce]; exact he
      have mg : s(l (x g), r (y g)) ∈ i.val := by rw [← cg]; exact hg
      rw [eq] at me ce
      have same := i.property.2.1 _ _ _ me mg
      exact ce.trans ((congrArg (fun a => s(l (x g),a)) same).trans cg.symm)
    unfold hits
    apply (card_le_card inter_subset_left).trans
    rw [← card_image_of_injOn inj]
    simpa using card_le_univ (i.val.image x)
  have empty (E : Finset (Sym2 (Fin N))) (D : ℕ)
      (X : Fin (b * m) → Fin (b * m) → ℤ) :
      ∃ i, hits E i = 0 ∧ 0 ≤ score D X i := by
    refine ⟨⟨∅, by simp [safe]⟩, by simp [hits], ?_⟩
    simp only [score, sum_empty, mul_zero, zero_add]
    positivity
  constructor
  · intro tests E hE D X cert
    have priced : ∀ a c : ℕ, ∃ i : I,
        0 ≤ (a : ℤ) * (((b * m : ℕ) : ℤ) * hits E i - E.card) +
          (c : ℤ) ^ 2 * score D X i := by
      intro a c
      let Y := fun i j => (c : ℤ) * X i j
      have scaled : ∀ v : Fin (b * m) → ℤ,
          (∑ j, (∑ i, v i * Y i j) ^ 2) ≤ ((c ^ 2 * D : ℕ) : ℤ) * ∑ i, (v i) ^ 2 := by
        intro v
        have assoc (i j) : v i * Y i j = (c : ℤ) * (v i * X i j) := by unfold Y; ring
        simp only [assoc, ← Finset.mul_sum, mul_pow, Nat.cast_mul, Nat.cast_pow]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (cert v) (sq_nonneg _)
      have scale (i : I) :
          score (c ^ 2 * D) Y i = (c : ℤ) ^ 2 * score D X i := by
        have pair (e g) : Y (x e) (y g) * Y (x g) (y e) =
            (c : ℤ) ^ 2 * (X (x e) (y g) * X (x g) (y e)) := by unfold Y; ring
        have squares (a j) : Y a j ^ 2 = (c : ℤ) ^ 2 * (X a j ^ 2) := by
          exact mul_pow _ _ _
        simp only [score, pair, squares, ← Finset.mul_sum, Nat.cast_mul, Nat.cast_pow]
        ring
      obtain ⟨P, hP, hp, hc, hprice⟩ := tests E hE a (c ^ 2 * D) Y scaled
      let i : I := ⟨P, hP, hp, hc⟩
      refine ⟨i, ?_⟩
      rw [← scale i]
      simp only [hits, score, i]
      linarith only [hprice]
    obtain ⟨i, j, u, v, d, hd, hd', ht, he, hs⟩ :=
      (bridge I (b * m) E.card (hits E) (score D X) hn (cap E) (empty E D X)).mp priced
    exact ⟨i.val, j.val, u, v, d, i.property, j.property, hd, hd', ht, he, hs⟩
  · intro pairs E hE a D X cert
    obtain ⟨P, Q, u, v, d, hp, hq, hd, hd', ht, he, hs⟩ := pairs E hE D X cert
    obtain ⟨i, hi⟩ :=
      (bridge I (b * m) E.card (hits E) (score D X) hn (cap E) (empty E D X)).mpr
        ⟨⟨P, hp⟩, ⟨Q, hq⟩, u, v, d, hd, hd', ht, he, hs⟩ a 1
    refine ⟨i.val, i.property.1, i.property.2.1, i.property.2.2, ?_⟩
    simp only [hits, score, Nat.cast_one, one_pow, one_mul] at hi
    linarith only [hi]

theorem necessary : OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1.H2 → H2 := by
  rintro ⟨K, k, hK, hk, boards⟩
  refine ⟨K, k, hK, hk, ?_⟩
  intro N b m hb hm lo up
  obtain ⟨G, T, l, r, x, y, hl, hr, hdis, coord, hsub, hd, h⟩ :=
    boards N b m hb hm lo up
  have hn := Nat.mul_pos (hk.trans_le hb) (hk.trans_le hm)
  exact ⟨G, T, l, r, x, y, hl, hr, hdis, coord, hsub, hd,
    (on_template interpolate hn G T l r x y coord).mp h⟩

theorem main : H1 → H2 → OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  rintro bridge ⟨K, k, hK, hk, boards⟩
  refine ⟨K, k, hK, hk, ?_⟩
  intro N b m hb hm lo up
  obtain ⟨G, T, l, r, x, y, hl, hr, hdis, coord, hsub, hd, h⟩ :=
    boards N b m hb hm lo up
  have hn := Nat.mul_pos (hk.trans_le hb) (hk.trans_le hm)
  exact ⟨G, T, l, r, x, y, hl, hr, hdis, coord, hsub, hd,
    (on_template bridge hn G T l r x y coord).mpr h⟩

end OMA.R_Erdos810_erdos_810_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
