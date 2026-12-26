import OMAStatements.S_arxiv_1809_10088

-- Problem: Non-monochromatic Triangles in a 2-Edge-Coloured Graph
-- Upstream: formal-conjectures statements/arxiv-1809.10088.lean:0 (declaration OMA.S_arxiv_1809_10088.main)
-- Credit: @LewisCrabtree

/-!
# Proof of Conjectures 1.4 and 1.5 of DeVos, McDonald, and Montejano (arXiv:1809.10088)

Let `G = (V, E)` be a finite simple `k`-edge-coloured graph on `n = |V|` vertices with no
non-monochromatic triangle. We prove the stronger inequality
`2 * ∑_a (2 * Δ - s_a) * |E_a| ≤ Δ * n^2`, where `v ∈ V` maximizes `d(v) = Δ` and `s_a = d_a(v)`
is the colour-`a` degree of `v`. Since `|E_a| ≤ M := max_i |E_i|` and `∑_a s_a = Δ`, this gives
`4 * |E| ≤ n^2 + 2 * M` (Conjecture 1.4), which in turn implies Conjecture 1.5.
-/

namespace OMAProof.NonMonoTriangles

open Finset SimpleGraph OMA.S_arxiv_1809_10088

/-- Pointwise integer algebraic bound at a single colour class `a` and vertex `w ∈ R`. -/
private lemma alg_bound (D r s i j : ℤ)
    (hD : 0 < D) (hr : 0 < r) (hs0 : 0 ≤ s) (hsD : s ≤ D)
    (hi0 : 0 ≤ i) (hj0 : 0 ≤ j) (hij : i + j ≤ s) :
    (2 * D - s) * (s ^ 2 - j ^ 2 - 2 * i * j) +
      2 * r * D * s + 2 * r * (D - s) * i + 2 * r * D * j ≤ (r + D) ^ 2 * s := by
  set H := (2 * D - s) * (s ^ 2 - j ^ 2 - 2 * i * j) +
      2 * r * D * s + 2 * r * (D - s) * i + 2 * r * D * j
  set H0 := (2 * D - s) * (s ^ 2 - j ^ 2) + 2 * r * D * s + 2 * r * D * j
  set H1 := (2 * D - s) * (s - j) ^ 2 + 2 * r * (2 * D - s) * s + 2 * r * s * j
  have m0 : 0 < 2 * D - s := by linarith
  have d0 : H0 ≤ (r + D) ^ 2 * s := by
    by_cases hcase : s * (2 * D - s) ≤ r * D
    · have t5 : (r + D) ^ 2 * s - H0 =
          s * (r - D) ^ 2 + 2 * (s - j) * (r * D - s * (2 * D - s)) +
            (2 * D - s) * (s - j) ^ 2 := by
        simp only [H0]; ring
      nlinarith [sq_nonneg (r - D), sq_nonneg (s - j)]
    · push Not at hcase
      have h1 : s * (2 * D - s) ≤ D ^ 2 := by nlinarith [sq_nonneg (D - s)]
      have h2 : 0 ≤ s * (2 * D - s) := by nlinarith
      have o6 : 0 < r * D := mul_pos hr hD
      have h3 : (r * D) ^ 2 ≤ (s * (2 * D - s)) ^ 2 :=
        pow_le_pow_left₀ o6.le hcase.le 2
      have h4 : (s * (2 * D - s)) ^ 2 ≤ D ^ 2 * (s * (2 * D - s)) := by
        calc (s * (2 * D - s)) ^ 2
            = (s * (2 * D - s)) * (s * (2 * D - s)) := sq _
          _ ≤ D ^ 2 * (s * (2 * D - s)) := mul_le_mul_of_nonneg_right h1 h2
      have h5 : D ^ 2 * r ^ 2 ≤ D ^ 2 * (s * (2 * D - s)) := by
        have n1 : D ^ 2 * r ^ 2 = (r * D) ^ 2 := by ring
        rw [n1]
        exact h3.trans h4
      have g8 : r ^ 2 ≤ s * (2 * D - s) := le_of_mul_le_mul_left h5 (sq_pos_of_pos hD)
      have t5 : (2 * D - s) * ((r + D) ^ 2 * s - H0) =
          ((2 * D - s) * j - r * D) ^ 2 + (s * (2 * D - s) - r ^ 2) * (D - s) ^ 2 := by
        simp only [H0]; ring
      have v0 : 0 ≤ (2 * D - s) * ((r + D) ^ 2 * s - H0) := by
        rw [t5]
        exact add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))
      have k4 : 0 ≤ (r + D) ^ 2 * s - H0 := nonneg_of_mul_nonneg_right v0 m0
      linarith
  have g6 : H1 ≤ (r + D) ^ 2 * s := by
    have t5 : (r + D) ^ 2 * s - H1 =
        (s - j) * (s + r - D) ^ 2 + j * (r - D) ^ 2 + (2 * D - s) * j * (s - j) := by
      simp only [H1]; ring
    have g4 : 0 ≤ (s - j) * (s + r - D) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have g0 : 0 ≤ j * (r - D) ^ 2 := mul_nonneg hj0 (sq_nonneg _)
    have d5 : 0 ≤ (2 * D - s) * j * (s - j) := mul_nonneg (mul_nonneg m0.le hj0) (by linarith)
    linarith
  by_cases hsj : s = j
  · have m9 : i = 0 := by linarith
    have f1 : H = H0 := by simp only [H, H0, m9]; ring
    linarith
  · have o5 : 0 < s - j := by omega
    have t5 : (s - j) * ((r + D) ^ 2 * s - H) =
        (s - j - i) * ((r + D) ^ 2 * s - H0) + i * ((r + D) ^ 2 * s - H1) := by
      simp only [H, H0, H1]; ring
    have v0 : 0 ≤ (s - j) * ((r + D) ^ 2 * s - H) := by
      rw [t5]
      exact add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg hi0 (by linarith))
    have k4 : 0 ≤ (r + D) ^ 2 * s - H := nonneg_of_mul_nonneg_right v0 o5
    linarith

/-- The monochromatic subgraph of edges of colour `a`. -/
private def colorGraph {V : Type} (G : SimpleGraph V) {k : ℕ}
    (c : Sym2 V → Fin k) (a : Fin k) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ c s(u, v) = a
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩

private lemma colorGraph_edgeFinset {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (c : Sym2 V → Fin k) (a : Fin k)
    [DecidableRel (colorGraph G c a).Adj] [DecidableEq V] :
    (colorGraph G c a).edgeFinset = G.edgeFinset.filter (fun e => c e = a) := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeFinset, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet, SimpleGraph.mem_edgeSet]
    rfl

private lemma twice_classSize {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (c : Sym2 V → Fin k) (a : Fin k) :
    2 * classSize G c a =
      ∑ u : V, ∑ x : V, if G.Adj u x ∧ c s(u, x) = a then 1 else 0 := by
  classical
  have h1 : (colorGraph G c a).edgeFinset = G.edgeFinset.filter (fun e => c e = a) :=
    colorGraph_edgeFinset G c a
  have h2 := (colorGraph G c a).sum_degrees_eq_twice_card_edges
  rw [h1] at h2
  change ∑ u : V, (colorGraph G c a).degree u = 2 * classSize G c a at h2
  rw [← h2]
  apply Finset.sum_congr rfl
  intro u _
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
  apply Finset.sum_congr
  · ext x
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
    simp [colorGraph]
  · intro _ _; rfl

private lemma sum_classSize {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (c : Sym2 V → Fin k) :
    ∑ a : Fin k, classSize G c a = G.edgeFinset.card := by
  unfold classSize
  rw [← Finset.card_biUnion]
  · congr 1
    ext e
    simp
  · intro a _ b _ hab
    exact Finset.disjoint_filter.mpr (fun _ _ h1 h2 => hab (h1.symm.trans h2))

/-- Part 1 (Conjecture 1.4): if `G` has no non-monochromatic triangle, then
`4 * |E| ≤ |V|^2 + 2 * max_i |E_i|`. -/
private theorem conj14_le (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (c : Sym2 V → Fin k) (hno : ¬ HasNonMonoTriangle G c) :
    4 * G.edgeFinset.card ≤ Fintype.card V ^ 2 + 2 * Finset.univ.sup (classSize G c) := by
  classical
  by_cases hE0 : G.edgeFinset.card = 0
  · omega
  have v8 : 0 < G.edgeFinset.card := Nat.pos_of_ne_zero hE0
  obtain ⟨e0, he0⟩ := Finset.card_pos.mp v8
  have o8 : ∃ u0 w0 : V, G.Adj u0 w0 := by
    induction e0 using Sym2.ind with
    | _ u0 w0 =>
      exact ⟨u0, w0, (SimpleGraph.mem_edgeFinset.mp he0)⟩
  obtain ⟨u0, w0, huw0⟩ := o8
  have o0 : (Finset.univ : Finset V).Nonempty := ⟨u0, Finset.mem_univ u0⟩
  obtain ⟨v, _, hvmax⟩ := Finset.exists_max_image Finset.univ (fun u : V => G.degree u) o0
  set D : ℕ := G.degree v with hD_def
  have v4 : 0 < D := by
    have p9 : 0 < G.degree u0 := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨w0, (G.mem_neighborFinset u0 w0).mpr huw0⟩
    exact lt_of_lt_of_le p9 (hvmax u0 (Finset.mem_univ u0))
  set N : Finset V := G.neighborFinset v with hN_def
  set R : Finset V := Finset.univ \ N with hR_def
  have w4 : N.card = D := G.card_neighborFinset_eq_degree v
  have p5 : Disjoint N R := disjoint_sdiff_self_right
  have q8 : N ∪ R = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ N)
  have d7 : v ∈ R := by
    simp [R, N, SimpleGraph.mem_neighborFinset]
  set r : ℕ := R.card with hr_def
  have v2 : 0 < r := Finset.card_pos.mpr ⟨v, d7⟩
  have k0 : Fintype.card V = r + D := by
    have h1 := Finset.card_union_of_disjoint p5
    rw [q8, Finset.card_univ, w4, ← hr_def] at h1
    omega
  -- Colour partition of N
  let Na : Fin k → Finset V := fun a => N.filter (fun u => c s(v, u) = a)
  let sa : Fin k → ℕ := fun a => (Na a).card
  have p8 : ∀ a b : Fin k, a ≠ b → Disjoint (Na a) (Na b) := by
    intro a b hab
    exact Finset.disjoint_filter.mpr (fun _ _ h1 h2 => hab (h1.symm.trans h2))
  have q2 : Finset.univ.biUnion Na = N := by
    ext u
    simp [Na]
  have o9 : ∑ a : Fin k, sa a = D := by
    calc ∑ a : Fin k, sa a
        = (Finset.univ.biUnion Na).card :=
          (Finset.card_biUnion (fun a _ b _ hab => p8 a b hab)).symm
      _ = N.card := by rw [q2]
      _ = D := w4
  have u4 : ∀ a : Fin k, sa a ≤ D := by
    intro a
    rw [← o9]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  -- Helper: no non-monochromatic triangle
  have v5 : ∀ x y z : V, G.Adj x y → G.Adj y z → G.Adj x z →
      c s(x, y) = c s(y, z) ∧ c s(y, z) = c s(x, z) := by
    intro x y z h1 h2 h3
    by_contra h
    exact hno ⟨x, y, z, h1, h2, h3, h⟩
  -- Any edge inside N must lie inside a single Na a and have colour a
  have o7 : ∀ u x : V, u ∈ N → x ∈ N → G.Adj u x →
      c s(v, u) = c s(v, x) ∧ c s(u, x) = c s(v, u) := by
    intro u x hu hx hux
    have d9 : G.Adj v u := (G.mem_neighborFinset v u).mp hu
    have d8 : G.Adj v x := (G.mem_neighborFinset v x).mp hx
    have hm := v5 v u x d9 hux d8
    exact ⟨hm.1.trans hm.2, hm.1.symm⟩
  -- Definitions of NN, RN, RR ordered edge counts per colour
  let g9 : Fin k → ℕ := fun a => ∑ u ∈ Na a, ∑ x ∈ Na a, if G.Adj u x then 1 else 0
  let t6 : Fin k → ℕ := fun a => ∑ w ∈ R, ∑ u ∈ N, if G.Adj w u ∧ c s(w, u) = a then 1 else 0
  let g7 : Fin k → ℕ := fun a => ∑ w ∈ R, ∑ w' ∈ R, if G.Adj w w' ∧ c s(w, w') = a then 1 else 0
  -- Split 2 * classSize G c a = g9 a + 2 * t6 a + g7 a
  have u7 : ∀ a : Fin k, 2 * classSize G c a = g9 a + 2 * t6 a + g7 a := by
    intro a
    rw [twice_classSize]
    have h1 : ∀ f : V → ℕ, ∑ u : V, f u = (∑ u ∈ N, f u) + ∑ u ∈ R, f u := by
      intro f
      rw [← Finset.sum_union p5, q8]
    rw [h1]
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have w2 : (∑ u ∈ N, ∑ w ∈ R, if G.Adj u w ∧ c s(u, w) = a then 1 else 0) = t6 a := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro w _
      apply Finset.sum_congr rfl; intro u _
      have : (G.Adj u w ∧ c s(u, w) = a) ↔ (G.Adj w u ∧ c s(w, u) = a) := by
        rw [G.adj_comm, Sym2.eq_swap]
      simp [this]
    have u6 : (∑ u ∈ N, ∑ x ∈ N, if G.Adj u x ∧ c s(u, x) = a then 1 else 0) = g9 a := by
      rw [← q2]
      rw [Finset.sum_biUnion (fun b _ d _ hbd => p8 b d hbd)]
      rw [Finset.sum_eq_single a]
      · apply Finset.sum_congr rfl; intro u hu
        have g5 : u ∈ N := (Finset.mem_filter.mp hu).1
        have d4 : c s(v, u) = a := (Finset.mem_filter.mp hu).2
        rw [Finset.sum_biUnion (fun b _ d _ hbd => p8 b d hbd)]
        rw [Finset.sum_eq_single a]
        · apply Finset.sum_congr rfl; intro x hx
          have t3 : x ∈ N := (Finset.mem_filter.mp hx).1
          by_cases hux : G.Adj u x
          · have he := (o7 u x g5 t3 hux).2
            simp [hux, he, d4]
          · simp [hux]
        · intro b _ hba
          apply Finset.sum_eq_zero; intro x hx
          have t3 : x ∈ N := (Finset.mem_filter.mp hx).1
          have t7 : c s(v, x) = b := (Finset.mem_filter.mp hx).2
          by_cases hux : G.Adj u x
          · exfalso
            have he := (o7 u x g5 t3 hux).1
            exact hba (t7.symm.trans (he.symm.trans d4))
          · simp [hux]
        · intro ha; exact (ha (Finset.mem_univ a)).elim
      · intro b _ hba
        apply Finset.sum_eq_zero; intro u hu
        have g5 : u ∈ N := (Finset.mem_filter.mp hu).1
        have d4 : c s(v, u) = b := (Finset.mem_filter.mp hu).2
        rw [q2]
        apply Finset.sum_eq_zero; intro x hx
        by_cases hux : G.Adj u x
        · have he := (o7 u x g5 hx hux).2
          have g1 : c s(u, x) ≠ a := by rw [he, d4]; exact hba
          simp [hux, g1]
        · simp [hux]
      · intro ha; exact (ha (Finset.mem_univ a)).elim
    rw [u6, w2]
    change g9 a + t6 a + (t6 a + g7 a) = g9 a + 2 * t6 a + g7 a
    omega
  -- For each w ∈ R and a : Fin k, define I(w, a) and J(w, a)
  let g2 : V → Fin k → Finset V := fun w a => (Na a).filter (fun u => G.Adj w u ∧ c s(w, u) = a)
  let t4 : V → Fin k → Finset V := fun w a => (Na a).filter (fun u => G.Adj w u ∧ c s(w, u) ≠ a)
  let f2 : V → Fin k → ℕ := fun w a => (g2 w a).card
  let t2 : V → Fin k → ℕ := fun w a => (t4 w a).card
  have p4 : ∀ w a, Disjoint (g2 w a) (t4 w a) := by
    intro w a
    exact Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2.2 h1.2)
  have u1 : ∀ w a, g2 w a ∪ t4 w a ⊆ Na a := by
    intro w a
    exact Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have u8 : ∀ w a, f2 w a + t2 w a ≤ sa a := by
    intro w a
    rw [← Finset.card_union_of_disjoint (p4 w a)]
    exact Finset.card_le_card (u1 w a)
  -- Fact 1: for every w ∈ R and a : Fin k, g9 a + t2 w a ^ 2 + 2 * f2 w a * t2 w a ≤ sa a ^ 2
  have q7 : ∀ w ∈ R, ∀ a : Fin k,
      g9 a + t2 w a ^ 2 + 2 * f2 w a * t2 w a ≤ sa a ^ 2 := by
    intro w _ a
    let o2 : Finset (V × V) := (Na a ×ˢ Na a).filter (fun p => G.Adj p.1 p.2)
    let m8 : Finset (V × V) := t4 w a ×ˢ t4 w a
    let m5 : Finset (V × V) := t4 w a ×ˢ g2 w a
    let n6 : Finset (V × V) := g2 w a ×ˢ t4 w a
    have q5 : o2.card = g9 a := by
      simp only [o2, g9, Finset.card_filter, Finset.sum_product]
    have o3 : ∀ x ∈ t4 w a, ∀ y ∈ g2 w a ∪ t4 w a, ¬ G.Adj x y := by
      intro x hx y hy hxy
      have w5 := Finset.mem_filter.mp hx
      have n9 : x ∈ Na a := w5.1
      have d6 : G.Adj w x := w5.2.1
      have n4 : c s(w, x) ≠ a := w5.2.2
      have n2 : y ∈ Na a := u1 w a hy
      have f0 : G.Adj w y := by
        rcases Finset.mem_union.mp hy with h | h
        · exact (Finset.mem_filter.mp h).2.1
        · exact (Finset.mem_filter.mp h).2.1
      have t3 : x ∈ N := (Finset.mem_filter.mp n9).1
      have t9 : y ∈ N := (Finset.mem_filter.mp n2).1
      have n7 : c s(v, x) = a := (Finset.mem_filter.mp n9).2
      have n3 : c s(x, y) = a := (o7 x y t3 t9 hxy).2.trans n7
      have hm := v5 w x y d6 hxy f0
      exact n4 (hm.1.trans n3)
    have q3 : Disjoint m8 m5 :=
      Finset.disjoint_product.mpr (Or.inr (p4 w a).symm)
    have q0 : Disjoint (m8 ∪ m5) n6 := by
      apply Finset.disjoint_union_left.mpr
      exact ⟨Finset.disjoint_product.mpr (Or.inl (p4 w a).symm),
             Finset.disjoint_product.mpr (Or.inl (p4 w a).symm)⟩
    have p1 : Disjoint o2 (m8 ∪ m5 ∪ n6) := by
      rw [Finset.disjoint_left]
      intro p hp hbad
      have m1 : G.Adj p.1 p.2 := (Finset.mem_filter.mp hp).2
      rcases Finset.mem_union.mp hbad with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · have hm := Finset.mem_product.mp h1
          exact o3 p.1 hm.1 p.2 (Finset.mem_union_right _ hm.2) m1
        · have hm := Finset.mem_product.mp h2
          exact o3 p.1 hm.1 p.2 (Finset.mem_union_left _ hm.2) m1
      · have hm := Finset.mem_product.mp h3
        exact o3 p.2 hm.2 p.1 (Finset.mem_union_left _ hm.1) m1.symm
    have p6 : o2 ∪ (m8 ∪ m5 ∪ n6) ⊆ Na a ×ˢ Na a := by
      refine Finset.union_subset (Finset.filter_subset _ _) ?_
      refine Finset.union_subset (Finset.union_subset ?_ ?_) ?_
      · exact Finset.product_subset_product (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      · exact Finset.product_subset_product (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      · exact Finset.product_subset_product (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have v3 := Finset.card_le_card p6
    rw [Finset.card_union_of_disjoint p1,
        Finset.card_union_of_disjoint q0,
        Finset.card_union_of_disjoint q3,
        q5] at v3
    simp only [m8, m5, n6, Finset.card_product] at v3
    change g9 a + (t2 w a * t2 w a + t2 w a * f2 w a + f2 w a * t2 w a) ≤ sa a * sa a at v3
    have n8 : t2 w a ^ 2 = t2 w a * t2 w a := sq _
    have m7 : sa a ^ 2 = sa a * sa a := sq _
    have m4 : 2 * f2 w a * t2 w a = t2 w a * f2 w a + f2 w a * t2 w a := by ring
    omega
  -- Bound on ∑_a (2D - sa a) * t6 a
  have q6 : ∑ a : Fin k, (2 * D - sa a) * t6 a ≤
      ∑ w ∈ R, ∑ a : Fin k, ((2 * D - sa a) * f2 w a + 2 * D * t2 w a) := by
    have h1 : ∑ a : Fin k, (2 * D - sa a) * t6 a =
        ∑ w ∈ R, ∑ b : Fin k, ∑ u ∈ Na b, if G.Adj w u then (2 * D - sa (c s(w, u))) else 0 := by
      simp_rw [t6, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro w _
      rw [Finset.sum_comm]
      rw [← q2, Finset.sum_biUnion (fun b _ d _ hbd => p8 b d hbd)]
      apply Finset.sum_congr rfl; intro b _
      apply Finset.sum_congr rfl; intro u _
      by_cases hwu : G.Adj w u
      · rw [Finset.sum_eq_single (c s(w, u))]
        · simp [hwu]
        · intro a _ ha; simp [hwu, ha.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp [hwu]
    rw [h1]
    apply Finset.sum_le_sum; intro w _
    apply Finset.sum_le_sum; intro b _
    have k2 : ∑ u ∈ Na b, (if G.Adj w u then 2 * D - sa (c s(w, u)) else 0) ≤
        ∑ u ∈ Na b, ((if G.Adj w u ∧ c s(w, u) = b then 2 * D - sa b else 0) +
                     (if G.Adj w u ∧ c s(w, u) ≠ b then 2 * D else 0)) := by
      apply Finset.sum_le_sum; intro u _
      by_cases hwu : G.Adj w u
      · by_cases hc : c s(w, u) = b
        · simp [hwu, hc]
        · simp [hwu, hc]
      · simp [hwu]
    refine k2.trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    · rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
  -- Bound on ∑_a (2D - sa a) * g7 a
  let dR : V → ℕ := fun w => ∑ w' ∈ R, if G.Adj w w' then 1 else 0
  have w1 : ∀ w ∈ R, dR w + ∑ a : Fin k, (f2 w a + t2 w a) ≤ D := by
    intro w _
    have q4 : G.degree w = dR w + ∑ a : Fin k, (f2 w a + t2 w a) := by
      rw [← G.card_neighborFinset_eq_degree]
      have hf : G.neighborFinset w = (Finset.univ : Finset V).filter (fun x => G.Adj w x) := by
        ext x; simp [SimpleGraph.mem_neighborFinset]
      rw [hf, Finset.card_filter]
      rw [← q8, Finset.sum_union p5, add_comm]
      congr 1
      rw [← q2, Finset.sum_biUnion (fun a _ b _ hab => p8 a b hab)]
      apply Finset.sum_congr rfl; intro a _
      have p7 : (∑ x ∈ Na a, if G.Adj w x then 1 else 0) =
          (g2 w a ∪ t4 w a).card := by
        have hu : g2 w a ∪ t4 w a = (Na a).filter (fun x => G.Adj w x) := by
          ext x
          simp only [g2, t4, Finset.mem_union, Finset.mem_filter]
          tauto
        rw [hu, Finset.card_filter]
      rw [p7, Finset.card_union_of_disjoint (p4 w a)]
    rw [← q4]
    exact hvmax w (Finset.mem_univ w)
  have p0 : ∑ a : Fin k, (2 * D - sa a) * g7 a ≤ 2 * D * ∑ w ∈ R, dR w := by
    calc ∑ a : Fin k, (2 * D - sa a) * g7 a
        ≤ ∑ a : Fin k, 2 * D * g7 a := by
          apply Finset.sum_le_sum; intro a _
          exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ = 2 * D * ∑ a : Fin k, g7 a := (Finset.mul_sum _ _ _).symm
      _ = 2 * D * ∑ w ∈ R, dR w := by
          congr 1
          simp only [g7, dR]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro w _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro w' _
          by_cases hww' : G.Adj w w'
          · rw [Finset.sum_eq_single (c s(w, w'))]
            · simp [hww']
            · intro a _ ha; simp [hww', ha.symm]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · simp [hww']
  -- Combine everything over ℤ to avoid natural subtraction issues
  have q9 : (r : ℤ) * ∑ a : Fin k, (2 * (D : ℤ) - (sa a : ℤ)) * (2 * (classSize G c a : ℤ)) ≤
      (r : ℤ) * (D : ℤ) * ((r : ℤ) + (D : ℤ)) ^ 2 := by
    have p3 : ∀ a : Fin k,
        (2 * (D : ℤ) - (sa a : ℤ)) * (2 * (classSize G c a : ℤ)) =
          (2 * (D : ℤ) - (sa a : ℤ)) * (g9 a : ℤ) +
          2 * ((2 * (D : ℤ) - (sa a : ℤ)) * (t6 a : ℤ)) +
          (2 * (D : ℤ) - (sa a : ℤ)) * (g7 a : ℤ) := by
      intro a
      have hs := u7 a
      have g3 : (2 * (classSize G c a : ℤ)) = (g9 a : ℤ) + 2 * (t6 a : ℤ) + (g7 a : ℤ) := by
        exact_mod_cast hs
      rw [g3]; ring
    simp_rw [p3, Finset.sum_add_distrib, ← Finset.mul_sum]
    have k7 : (r : ℤ) * ∑ a : Fin k, (2 * (D : ℤ) - (sa a : ℤ)) * (g9 a : ℤ) ≤
        ∑ w ∈ R, ∑ a : Fin k, (2 * (D : ℤ) - (sa a : ℤ)) *
          ((sa a : ℤ) ^ 2 - (t2 w a : ℤ) ^ 2 - 2 * (f2 w a : ℤ) * (t2 w a : ℤ)) := by
      have u3 : (r : ℤ) * ∑ a : Fin k, (2 * (D : ℤ) - (sa a : ℤ)) * (g9 a : ℤ) =
          ∑ w ∈ R, ∑ a : Fin k, (2 * (D : ℤ) - (sa a : ℤ)) * (g9 a : ℤ) := by
        rw [Finset.sum_const, nsmul_eq_mul, hr_def]
      rw [u3]
      apply Finset.sum_le_sum; intro w hw
      apply Finset.sum_le_sum; intro a _
      have v9 : (0 : ℤ) ≤ 2 * (D : ℤ) - (sa a : ℤ) := by
        have := u4 a; omega
      have t8 : (g9 a : ℤ) ≤ (sa a : ℤ) ^ 2 - (t2 w a : ℤ) ^ 2 - 2 * (f2 w a : ℤ) * (t2 w a : ℤ) := by
        have := q7 w hw a
        have : (g9 a : ℤ) + (t2 w a : ℤ) ^ 2 + 2 * (f2 w a : ℤ) * (t2 w a : ℤ) ≤ (sa a : ℤ) ^ 2 := by
          exact_mod_cast this
        linarith
      exact mul_le_mul_of_nonneg_left t8 v9
    have k6 : (r : ℤ) * (2 * ∑ a : Fin k, (2 * (D : ℤ) - (sa a : ℤ)) * (t6 a : ℤ)) ≤
        ∑ w ∈ R, ∑ a : Fin k,
          (2 * (r : ℤ) * (2 * (D : ℤ) - (sa a : ℤ)) * (f2 w a : ℤ) +
           4 * (r : ℤ) * (D : ℤ) * (t2 w a : ℤ)) := by
      have k1 : ∑ a : Fin k, (2 * (D : ℤ) - (sa a : ℤ)) * (t6 a : ℤ) ≤
          ∑ w ∈ R, ∑ a : Fin k, ((2 * (D : ℤ) - (sa a : ℤ)) * (f2 w a : ℤ) +
            2 * (D : ℤ) * (t2 w a : ℤ)) := by
        have w8 : ∀ a : Fin k, ((2 * D - sa a : ℕ) : ℤ) = 2 * (D : ℤ) - (sa a : ℤ) := by
          intro a
          have := u4 a
          omega
        have h := q6
        have h' : ((∑ a : Fin k, (2 * D - sa a) * t6 a : ℕ) : ℤ) ≤
            ((∑ w ∈ R, ∑ a : Fin k, ((2 * D - sa a) * f2 w a + 2 * D * t2 w a) : ℕ) : ℤ) := by
          exact_mod_cast h
        push_cast at h'
        simp_rw [w8] at h'
        exact h'
      have n1 := mul_le_mul_of_nonneg_left k1 (by positivity : (0 : ℤ) ≤ 2 * (r : ℤ))
      calc (r : ℤ) * (2 * ∑ a : Fin k, (2 * (D : ℤ) - (sa a : ℤ)) * (t6 a : ℤ))
          = 2 * (r : ℤ) * ∑ a : Fin k, (2 * (D : ℤ) - (sa a : ℤ)) * (t6 a : ℤ) := by ring
        _ ≤ 2 * (r : ℤ) * ∑ w ∈ R, ∑ a : Fin k, ((2 * (D : ℤ) - (sa a : ℤ)) * (f2 w a : ℤ) +
              2 * (D : ℤ) * (t2 w a : ℤ)) := n1
        _ = ∑ w ∈ R, ∑ a : Fin k,
              (2 * (r : ℤ) * (2 * (D : ℤ) - (sa a : ℤ)) * (f2 w a : ℤ) +
               4 * (r : ℤ) * (D : ℤ) * (t2 w a : ℤ)) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro w _
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
            ring
    have m3 : (r : ℤ) * ∑ a : Fin k, (2 * (D : ℤ) - (sa a : ℤ)) * (g7 a : ℤ) ≤
        ∑ w ∈ R, ∑ a : Fin k,
          2 * (r : ℤ) * (D : ℤ) * ((sa a : ℤ) - (f2 w a : ℤ) - (t2 w a : ℤ)) := by
      have w7 : ∑ a : Fin k, (2 * (D : ℤ) - (sa a : ℤ)) * (g7 a : ℤ) ≤
          2 * (D : ℤ) * ∑ w ∈ R, (dR w : ℤ) := by
        have w8 : ∀ a : Fin k, ((2 * D - sa a : ℕ) : ℤ) = 2 * (D : ℤ) - (sa a : ℤ) := by
          intro a; have := u4 a; omega
        have h' : ((∑ a : Fin k, (2 * D - sa a) * g7 a : ℕ) : ℤ) ≤
            ((2 * D * ∑ w ∈ R, dR w : ℕ) : ℤ) := by exact_mod_cast p0
        push_cast at h'
        simp_rw [w8] at h'
        exact h'
      have n1 := mul_le_mul_of_nonneg_left w7 (by positivity : (0 : ℤ) ≤ (r : ℤ))
      calc (r : ℤ) * ∑ a : Fin k, (2 * (D : ℤ) - (sa a : ℤ)) * (g7 a : ℤ)
          ≤ (r : ℤ) * (2 * (D : ℤ) * ∑ w ∈ R, (dR w : ℤ)) := n1
        _ = ∑ w ∈ R, 2 * (r : ℤ) * (D : ℤ) * (dR w : ℤ) := by
            rw [← mul_assoc, Finset.mul_sum]; apply Finset.sum_congr rfl; intro w _; ring
        _ ≤ ∑ w ∈ R, ∑ a : Fin k,
              2 * (r : ℤ) * (D : ℤ) * ((sa a : ℤ) - (f2 w a : ℤ) - (t2 w a : ℤ)) := by
            apply Finset.sum_le_sum; intro w hw
            rw [← Finset.mul_sum]
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have d3 := w1 w hw
            have n0 : (dR w : ℤ) + ∑ a : Fin k, ((f2 w a : ℤ) + (t2 w a : ℤ)) ≤ (D : ℤ) := by
              exact_mod_cast d3
            have n5 : ∑ a : Fin k, (sa a : ℤ) = (D : ℤ) := by exact_mod_cast o9
            have t1 : ∑ a : Fin k, ((sa a : ℤ) - (f2 w a : ℤ) - (t2 w a : ℤ)) =
                (∑ a : Fin k, (sa a : ℤ)) - ∑ a : Fin k, ((f2 w a : ℤ) + (t2 w a : ℤ)) := by
              rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro a _; ring
            rw [t1, n5]; linarith
    have p2 : (r : ℤ) * (∑ a : Fin k, (2 * (D : ℤ) - (sa a : ℤ)) * (g9 a : ℤ) +
          2 * ∑ a : Fin k, (2 * (D : ℤ) - (sa a : ℤ)) * (t6 a : ℤ) +
          ∑ a : Fin k, (2 * (D : ℤ) - (sa a : ℤ)) * (g7 a : ℤ)) ≤
        ∑ w ∈ R, ∑ a : Fin k, (((r : ℤ) + (D : ℤ)) ^ 2 * (sa a : ℤ)) := by
      have w9 : (r : ℤ) * (∑ a : Fin k, (2 * (D : ℤ) - (sa a : ℤ)) * (g9 a : ℤ) +
          2 * ∑ a : Fin k, (2 * (D : ℤ) - (sa a : ℤ)) * (t6 a : ℤ) +
          ∑ a : Fin k, (2 * (D : ℤ) - (sa a : ℤ)) * (g7 a : ℤ)) =
          (r : ℤ) * ∑ a : Fin k, (2 * (D : ℤ) - (sa a : ℤ)) * (g9 a : ℤ) +
          (r : ℤ) * (2 * ∑ a : Fin k, (2 * (D : ℤ) - (sa a : ℤ)) * (t6 a : ℤ)) +
          (r : ℤ) * ∑ a : Fin k, (2 * (D : ℤ) - (sa a : ℤ)) * (g7 a : ℤ) := by ring
      rw [w9]
      refine (add_le_add (add_le_add k7 k6) m3).trans ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro w _
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro a _
      have m2 : (2 * (D : ℤ) - (sa a : ℤ)) *
            ((sa a : ℤ) ^ 2 - (t2 w a : ℤ) ^ 2 - 2 * (f2 w a : ℤ) * (t2 w a : ℤ)) +
          (2 * (r : ℤ) * (2 * (D : ℤ) - (sa a : ℤ)) * (f2 w a : ℤ) +
            4 * (r : ℤ) * (D : ℤ) * (t2 w a : ℤ)) +
          2 * (r : ℤ) * (D : ℤ) * ((sa a : ℤ) - (f2 w a : ℤ) - (t2 w a : ℤ)) =
          (2 * (D : ℤ) - (sa a : ℤ)) *
            ((sa a : ℤ) ^ 2 - (t2 w a : ℤ) ^ 2 - 2 * (f2 w a : ℤ) * (t2 w a : ℤ)) +
          2 * (r : ℤ) * (D : ℤ) * (sa a : ℤ) +
          2 * (r : ℤ) * ((D : ℤ) - (sa a : ℤ)) * (f2 w a : ℤ) +
          2 * (r : ℤ) * (D : ℤ) * (t2 w a : ℤ) := by ring
      rw [m2]
      exact alg_bound (D : ℤ) (r : ℤ) (sa a : ℤ) (f2 w a : ℤ) (t2 w a : ℤ)
        (by exact_mod_cast v4) (by exact_mod_cast v2)
        (Int.natCast_nonneg _) (by exact_mod_cast u4 a)
        (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        (by exact_mod_cast u8 w a)
    refine p2.trans (le_of_eq ?_)
    have n5 : ∑ a : Fin k, (sa a : ℤ) = (D : ℤ) := by exact_mod_cast o9
    simp_rw [← Finset.mul_sum, n5]
    rw [Finset.sum_const, nsmul_eq_mul, hr_def]
    ring
  -- Divide by r > 0 and bound by M = sup classSize
  set M : ℕ := Finset.univ.sup (classSize G c) with hM_def
  have k3 : ∀ a : Fin k, (classSize G c a : ℤ) ≤ (M : ℤ) := fun a =>
    by exact_mod_cast Finset.le_sup (f := classSize G c) (Finset.mem_univ a)
  have w3 : ∑ a : Fin k, (2 * (D : ℤ) - (sa a : ℤ)) * (2 * (classSize G c a : ℤ)) ≤
      (D : ℤ) * ((r : ℤ) + (D : ℤ)) ^ 2 := by
    have o1 : (0 : ℤ) < (r : ℤ) := by exact_mod_cast v2
    rw [mul_assoc] at q9
    exact le_of_mul_le_mul_left q9 o1
  have u9 : (D : ℤ) * (4 * (G.edgeFinset.card : ℤ) - 2 * (M : ℤ)) ≤
      ∑ a : Fin k, (2 * (D : ℤ) - (sa a : ℤ)) * (2 * (classSize G c a : ℤ)) := by
    have w6 : ∑ a : Fin k, (classSize G c a : ℤ) = (G.edgeFinset.card : ℤ) := by
      exact_mod_cast sum_classSize G c
    have v1 : ∑ a : Fin k, (sa a : ℤ) = (D : ℤ) := by exact_mod_cast o9
    have m2 : ∑ a : Fin k, (2 * (D : ℤ) - (sa a : ℤ)) * (2 * (classSize G c a : ℤ)) =
        4 * (D : ℤ) * (∑ a : Fin k, (classSize G c a : ℤ)) -
        2 * ∑ a : Fin k, (sa a : ℤ) * (classSize G c a : ℤ) := by
      have : ∀ a : Fin k, (2 * (D : ℤ) - (sa a : ℤ)) * (2 * (classSize G c a : ℤ)) =
          4 * (D : ℤ) * (classSize G c a : ℤ) - 2 * ((sa a : ℤ) * (classSize G c a : ℤ)) := by
        intro a; ring
      simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [m2, w6]
    have v7 : ∑ a : Fin k, (sa a : ℤ) * (classSize G c a : ℤ) ≤ (D : ℤ) * (M : ℤ) := by
      calc ∑ a : Fin k, (sa a : ℤ) * (classSize G c a : ℤ)
          ≤ ∑ a : Fin k, (sa a : ℤ) * (M : ℤ) := by
            apply Finset.sum_le_sum; intro a _
            exact mul_le_mul_of_nonneg_left (k3 a) (Int.natCast_nonneg _)
        _ = (∑ a : Fin k, (sa a : ℤ)) * (M : ℤ) := (Finset.sum_mul _ _ _).symm
        _ = (D : ℤ) * (M : ℤ) := by rw [v1]
    linarith
  have o4 : (0 : ℤ) < (D : ℤ) := by exact_mod_cast v4
  have m6 : (Fintype.card V : ℤ) = (r : ℤ) + (D : ℤ) := by exact_mod_cast k0
  have u5 : 4 * (G.edgeFinset.card : ℤ) ≤ (Fintype.card V : ℤ) ^ 2 + 2 * (M : ℤ) := by
    have k2 : (D : ℤ) * (4 * (G.edgeFinset.card : ℤ) - 2 * (M : ℤ)) ≤
        (D : ℤ) * ((r : ℤ) + (D : ℤ)) ^ 2 := u9.trans w3
    have u2 := le_of_mul_le_mul_left k2 o4
    rw [m6]
    linarith
  exact_mod_cast u5

/-- Part 1 (Conjecture 1.4). -/
private theorem part1 (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (c : Sym2 V → Fin k)
    (h : Fintype.card V ^ 2 + 2 * Finset.univ.sup (classSize G c) < 4 * G.edgeFinset.card) :
    HasNonMonoTriangle G c := by
  by_contra hno
  have d3 := conj14_le V G k c hno
  omega

/-- Part 2 (Conjecture 1.5), deduced directly from Part 1. -/
private theorem part2 (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (c : Sym2 V → Fin k) (hk : 1 ≤ k)
    (h : ∀ i : Fin k, Fintype.card V ^ 2 < (4 * k - 2) * classSize G c i) :
    HasNonMonoTriangle G c := by
  classical
  apply part1 V G k c
  have g1 : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i0, _, hi0⟩ := Finset.exists_max_image Finset.univ (classSize G c) g1
  have t0 : Finset.univ.sup (classSize G c) = classSize G c i0 := by
    apply le_antisymm
    · exact Finset.sup_le (fun i hi => hi0 i hi)
    · exact Finset.le_sup (f := classSize G c) (Finset.mem_univ i0)
  rw [t0]
  set M := classSize G c i0
  set N2 := Fintype.card V ^ 2
  have w6 : ∑ i : Fin k, classSize G c i = G.edgeFinset.card := sum_classSize G c
  have u7 : G.edgeFinset.card = M + ∑ i ∈ Finset.univ.erase i0, classSize G c i := by
    rw [← w6, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
  have q1 : (Finset.univ.erase i0).card = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
  have d2 : 4 * k - 2 = 2 * (2 * k - 1) := by omega
  have v6 : (k - 1) * N2 ≤ ∑ i ∈ Finset.univ.erase i0, (4 * k - 2) * classSize G c i := by
    calc (k - 1) * N2
        = ∑ _ ∈ Finset.univ.erase i0, N2 := by
          rw [Finset.sum_const, smul_eq_mul, q1]
      _ ≤ ∑ i ∈ Finset.univ.erase i0, (4 * k - 2) * classSize G c i := by
          apply Finset.sum_le_sum; intro i _
          exact Nat.le_of_lt (h i)
  have hM : N2 < (4 * k - 2) * M := h i0
  have k5 : (2 * k - 1) * (N2 + 2 * M) < (2 * k - 1) * (4 * G.edgeFinset.card) := by
    have hL : (2 * k - 1) * (N2 + 2 * M) = N2 + 2 * ((k - 1) * N2) + (4 * k - 2) * M := by
      have d1 : 1 ≤ 2 * k := by omega
      have k9 : 2 ≤ 4 * k := by omega
      zify [hk, d1, k9]
      ring
    have hR : (2 * k - 1) * (4 * G.edgeFinset.card) =
        2 * ((4 * k - 2) * M) + 2 * ∑ i ∈ Finset.univ.erase i0, (4 * k - 2) * classSize G c i := by
      rw [u7, ← Finset.mul_sum]
      have d1 : 1 ≤ 2 * k := by omega
      have k9 : 2 ≤ 4 * k := by omega
      zify [d1, k9]
      ring
    rw [hL, hR]
    omega
  have k8 : 0 < 2 * k - 1 := by omega
  exact Nat.lt_of_mul_lt_mul_left k5

end OMAProof.NonMonoTriangles

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_10088.main :=
  ⟨OMAProof.NonMonoTriangles.part1, OMAProof.NonMonoTriangles.part2⟩
