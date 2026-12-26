import OMAReductions.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Guests that consist of clique components and a small rest. The part of the guest is not used:
the cluster graph has no large independent set, so the host has no sparse quarter set
(`dense_of_clusters`). For such hosts each guest of maximum degree three embeds:

- H1: a blow-up lemma for guests of maximum degree three.
- H2: regular clusters of the host with a factor by cliques of order four.
- H3: balanced extension of a small partial homomorphism.
-/

namespace OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H3_R1

/-- Blow-up lemma with target sets for maximum degree three. The guest vertices in `U` go to the
clusters `V i` along `φ`. All edges use `ε`-uniform pairs `R` of density at least `d`; the pairs in
`R'` (at most three at each cluster) have minimum degree. The vertices of the buffer `Z` have their
first and second neighborhoods along `R'`. At most `ρ * (V i).card` vertices of each class have a
proper target set `L u`, of relative size at least `ζ`. Here `ε` and `ρ` come before the number of
clusters. -/
def H1 : Prop :=
  ∀ α ζ d : ℝ, 0 < α → 0 < ζ → 0 < d → ∃ ε ρ : ℝ, 0 < ε ∧ 0 < ρ ∧ ∀ r₁ : ℕ, ∃ m₀ : ℕ,
    ∀ (n r : ℕ), r ≤ r₁ → ∀ (F T : SimpleGraph (Fin n)) [DecidableRel F.Adj] [DecidableRel T.Adj]
      (U Z : Finset (Fin n)) (φ : Fin n → Fin r) (V : Fin r → Finset (Fin n))
      (R R' : SimpleGraph (Fin r)) (L : Fin n → Finset (Fin n)),
      F.maxDegree ≤ 3 →
      (∀ i, m₀ ≤ (V i).card) → (∀ i j, (V i).card ≤ 2 * (V j).card) →
      (∀ i j, i ≠ j → Disjoint (V i) (V j)) →
      (∀ i, (U.filter fun u => φ u = i).card = (V i).card) →
      (∀ u ∈ U, ∀ v ∈ U, F.Adj u v → R.Adj (φ u) (φ v)) →
      (∀ i j, R'.Adj i j → R.Adj i j) →
      (∀ i, ∃ N : Finset (Fin r), N.card ≤ 3 ∧ ∀ j, R'.Adj i j → j ∈ N) →
      (∀ i j, R.Adj i j → T.IsUniform ε (V i) (V j) ∧ d ≤ (T.edgeDensity (V i) (V j) : ℝ)) →
      (∀ i j, R'.Adj i j → ∀ a ∈ V i,
        d * ((V j).card : ℝ) ≤ (((V j).filter fun b => T.Adj a b).card : ℝ)) →
      (∀ z ∈ Z, z ∈ U) →
      (∀ i, α * ((V i).card : ℝ) ≤ ((Z.filter fun z => φ z = i).card : ℝ)) →
      (∀ z ∈ Z, ∀ y ∈ U, F.Adj z y → R'.Adj (φ z) (φ y) ∧
        ∀ x ∈ U, F.Adj y x → R'.Adj (φ y) (φ x)) →
      (∀ u ∈ U, L u ⊆ V (φ u) ∧ ζ * ((V (φ u)).card : ℝ) ≤ ((L u).card : ℝ)) →
      (∀ i, ((U.filter fun u => φ u = i ∧ L u ≠ V i).card : ℝ) ≤ ρ * ((V i).card : ℝ)) →
      ∃ g : Fin n → Fin n, (∀ u ∈ U, g u ∈ L u) ∧
        (∀ u ∈ U, ∀ v ∈ U, g u = g v → u = v) ∧
        (∀ u ∈ U, ∀ v ∈ U, F.Adj u v → T.Adj (g u) (g v))

/-- Cluster structure of the host: equal clusters `V i`, few exceptional vertices, a cluster graph
`R` of dense uniform pairs with a perfect factor by cliques with four vertices (the classes of
`τ`) whose pairs have minimum degree. The degree defect of `R` is much smaller than the size
defect of the sets that contain an edge of `R`. -/
def H2 : Prop :=
  ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 8 → ∃ d : ℝ, 0 < d ∧ ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℕ, ∀ m₁ : ℕ,
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (T : SimpleGraph (Fin n)) [DecidableRel T.Adj],
      (∀ v, 3 * n ≤ 4 * T.degree v + 1) →
      (∀ S : Finset (Fin n), (1 / 4 - γ) * (n : ℝ) ≤ S.card →
        γ * (n : ℝ) ^ 2 < ((S ×ˢ S).filter fun p => T.Adj p.1 p.2).card) →
      ∃ (N r m : ℕ) (V : Fin N → Finset (Fin n)) (R : SimpleGraph (Fin N)) (τ : Fin N → Fin r),
        N = 4 * r ∧ N ≤ r₀ ∧ m₁ ≤ m ∧ (∀ i, (V i).card = m) ∧
        (∀ i j, i ≠ j → Disjoint (V i) (V j)) ∧ {v | ∀ i, v ∉ V i}.ncard ≤ ε * n ∧
        (∀ i j, R.Adj i j → T.IsUniform ε (V i) (V j) ∧ d ≤ T.edgeDensity (V i) (V j)) ∧
        (∀ t, {i | τ i = t}.ncard = 4) ∧
        (∀ i j, i ≠ j → τ i = τ j → R.Adj i j ∧ ∀ a ∈ V i, d * m ≤ ((V j).filter (T.Adj a)).card) ∧
        (∀ i, (3 - γ ^ 3 / 10 ^ 6) * r ≤ {j | R.Adj i j}.ncard) ∧
        ∀ S : Finset (Fin N), (1 - γ / 2) * r ≤ S.card → ∃ i ∈ S, ∃ j ∈ S, R.Adj i j

/-- Balanced extension of a small partial homomorphism. The graph `F` has maximum degree three and
`R` has relative degree about three quarters without an independent set of about one quarter of its
vertices. Each homomorphism from a part `U` of `G` with few vertices in each class extends to
a homomorphism from `G` with exactly `m` vertices in each class. -/
def H3 : Prop :=
  ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 8 → ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ ∀ r₀ : ℕ, ∃ m₁ : ℕ, ∀ n N r m : ℕ,
    N = 4 * r → N ≤ r₀ → m₁ ≤ m → ∀ (F : SimpleGraph (Fin n)) (R : SimpleGraph (Fin N))
      (G U : Finset (Fin n)) (φ₀ : Fin n → Fin N),
      (∀ u, {v | F.Adj u v}.ncard ≤ 3) →
      (∀ i, (3 - γ ^ 3 / 10 ^ 6) * r ≤ {j | R.Adj i j}.ncard) →
      (∀ S : Finset (Fin N), (1 - γ / 2) * r ≤ S.card → ∃ i ∈ S, ∃ j ∈ S, R.Adj i j) →
      G.card = N * m → U ⊆ G → (∀ u ∈ U, ∀ v ∈ U, F.Adj u v → R.Adj (φ₀ u) (φ₀ v)) →
      (∀ i, {u | u ∈ U ∧ φ₀ u = i}.ncard ≤ a * m) →
      ∃ φ : Fin n → Fin N, (∀ u ∈ U, φ u = φ₀ u) ∧
        (∀ u ∈ G, ∀ v ∈ G, F.Adj u v → R.Adj (φ u) (φ v)) ∧ ∀ i, {u | u ∈ G ∧ φ u = i}.ncard = m

theorem nc {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
    {x | p x}.ncard = (Finset.univ.filter p).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp

/-- Greedy extension of a homomorphism with capacities. -/
theorem gext {n N : ℕ} (F : SimpleGraph (Fin n)) (R : SimpleGraph (Fin N)) [DecidableRel F.Adj]
    [DecidableRel R.Adj] (A : Fin n → Finset (Fin N)) (cap k : ℕ) (E U : Finset (Fin n))
    (φ₀ : Fin n → Fin N) (hU : ∀ u ∈ U, ∀ v ∈ U, F.Adj u v → R.Adj (φ₀ u) (φ₀ v))
    (hEU : Disjoint E U)
    (hk : ∀ u ∈ E, ((U ∪ E).filter fun v => F.Adj u v).card ≤ k)
    (hA : ∀ u ∈ E, ∀ S : Finset (Fin N), S.card ≤ k →
      E.card < cap * ((A u).filter fun i => ∀ j ∈ S, R.Adj j i).card) :
    ∃ φ : Fin n → Fin N, (∀ u, u ∉ E → φ u = φ₀ u) ∧
      (∀ u ∈ U ∪ E, ∀ v ∈ U ∪ E, F.Adj u v → R.Adj (φ u) (φ v)) ∧ (∀ u ∈ E, φ u ∈ A u) ∧
      ∀ i, (E.filter fun u => φ u = i).card ≤ cap := by
  classical
  have key : ∀ S : Finset (Fin n), S ⊆ E → ∃ φ : Fin n → Fin N, (∀ u, u ∉ S → φ u = φ₀ u) ∧
      (∀ u ∈ U ∪ S, ∀ v ∈ U ∪ S, F.Adj u v → R.Adj (φ u) (φ v)) ∧ (∀ u ∈ S, φ u ∈ A u) ∧
      ∀ i, (S.filter fun u => φ u = i).card ≤ cap := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨φ₀, fun _ _ => rfl, by simpa using hU, by simp, by simp⟩
    | @insert a S ha ih =>
      intro hS
      obtain ⟨f, f0, f1, f2, f3⟩ := ih ((Finset.subset_insert _ _).trans hS)
      have haE := hS (Finset.mem_insert_self _ _)
      have haU : a ∉ U := Finset.disjoint_left.1 hEU haE
      let D := ((U ∪ S).filter fun v => F.Adj a v).image f
      have hD : D.card ≤ k := by
        refine Finset.card_image_le.trans ((Finset.card_le_card ?_).trans (hk a haE))
        exact Finset.filter_subset_filter _
          (Finset.union_subset_union_right ((Finset.subset_insert _ _).trans hS))
      let G := (A a).filter fun i => ∀ j ∈ D, R.Adj j i
      have hG : E.card < cap * G.card := hA a haE D hD
      have : ∃ i ∈ G, (S.filter fun e => f e = i).card < cap := by
        by_contra hc
        push Not at hc
        have h1 : G.card * cap ≤ ∑ i ∈ G, (S.filter fun e => f e = i).card := by
          rw [← smul_eq_mul]
          exact Finset.card_nsmul_le_sum _ _ _ hc
        have h2 : ∑ i ∈ G, (S.filter fun e => f e = i).card ≤ S.card := by
          rw [← Finset.card_biUnion]
          · refine Finset.card_le_card fun x hx => ?_
            obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hx
            exact (Finset.mem_filter.1 hi).1
          · intro i _ j _ hij
            rw [Function.onFun, Finset.disjoint_left]
            intro x hx hx'
            exact hij ((Finset.mem_filter.1 hx).2.symm.trans (Finset.mem_filter.1 hx').2)
        have h4 := Finset.card_le_card ((Finset.subset_insert a S).trans hS)
        rw [mul_comm] at hG
        omega
      obtain ⟨i, hi, hi'⟩ := this
      obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
      have hne : ∀ e ∈ U ∪ S, e ≠ a := by
        intro e he h
        subst h
        rcases Finset.mem_union.1 he with h | h
        · exact haU h
        · exact ha h
      have hmem : ∀ e, e ∈ U ∪ insert a S → e = a ∨ e ∈ U ∪ S := by
        intro e he
        rcases Finset.mem_union.1 he with h | h
        · exact Or.inr (Finset.mem_union_left _ h)
        · rcases Finset.mem_insert.1 h with h | h
          · exact Or.inl h
          · exact Or.inr (Finset.mem_union_right _ h)
      refine ⟨Function.update f a i, ?_, ?_, ?_, ?_⟩
      · intro u hu
        rw [Finset.mem_insert, not_or] at hu
        rw [Function.update_of_ne hu.1]
        exact f0 u hu.2
      · intro u hu v hv huv
        rcases hmem u hu with h1 | h1 <;> rcases hmem v hv with h2 | h2
        · exact absurd (h1.trans h2.symm) huv.ne
        · subst h1
          rw [Function.update_self, Function.update_of_ne (hne v h2)]
          exact (hi2 _ (Finset.mem_image.2 ⟨v, Finset.mem_filter.2 ⟨h2, huv⟩, rfl⟩)).symm
        · subst h2
          rw [Function.update_self, Function.update_of_ne (hne u h1)]
          exact hi2 _ (Finset.mem_image.2 ⟨u, Finset.mem_filter.2 ⟨h1, huv.symm⟩, rfl⟩)
        · rw [Function.update_of_ne (hne u h1), Function.update_of_ne (hne v h2)]
          exact f1 u h1 v h2 huv
      · intro e he
        rcases Finset.mem_insert.1 he with rfl | he
        · rwa [Function.update_self]
        · rw [Function.update_of_ne (hne e (Finset.mem_union_right _ he))]
          exact f2 e he
      · intro j
        have e1 : (S.filter fun e => Function.update f a i e = j) = S.filter fun e => f e = j :=
          Finset.filter_congr fun e he => by
            rw [Function.update_of_ne (hne e (Finset.mem_union_right _ he))]
        rw [Finset.filter_insert, Function.update_self, e1]
        split_ifs with hij
        · rw [← hij]
          exact (Finset.card_insert_le _ _).trans hi'
        · exact f3 j
  exact key E subset_rfl

/-- Balls of radius two and three. -/
theorem balls {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (hF : ∀ u, (Finset.univ.filter fun v => F.Adj u v).card ≤ 3) :
    ∃ B B' : Fin n → Finset (Fin n), (∀ v, v ∈ B v) ∧ (∀ u v, F.Adj u v → v ∈ B u) ∧
      (∀ u v w, F.Adj u v → F.Adj v w → w ∈ B u) ∧ (∀ u, B u ⊆ B' u) ∧
      (∀ u v w, v ∈ B u → F.Adj v w → w ∈ B' u) ∧ (∀ u v, v ∈ B' u → u ∈ B' v) ∧
      (∀ u, (B u).card ≤ 16) ∧ ∀ u, (B' u).card ≤ 64 := by
  classical
  let b : Fin n → Finset (Fin n) := fun u => insert u (Finset.univ.filter fun v => F.Adj u v)
  have bm : ∀ u v, v ∈ b u ↔ v = u ∨ F.Adj u v := fun u v => by simp [b]
  have bs : ∀ u v, v ∈ b u → u ∈ b v := fun u v h => by
    rcases (bm _ _).1 h with h | h
    · exact (bm _ _).2 (Or.inl h.symm)
    · exact (bm _ _).2 (Or.inr h.symm)
  have b0 : ∀ u, u ∈ b u := fun u => (bm _ _).2 (Or.inl rfl)
  have b1 : ∀ u v, F.Adj u v → v ∈ b u := fun u v h => (bm _ _).2 (Or.inr h)
  have bc : ∀ u, (b u).card ≤ 4 := fun u => (Finset.card_insert_le _ _).trans (by have := hF u; omega)
  have c2 : ∀ u, ((b u).biUnion b).card ≤ 16 := by
    intro u
    refine (Finset.card_biUnion_le_card_mul _ _ 4 fun v _ => bc v).trans ?_
    have := bc u
    omega
  refine ⟨fun u => (b u).biUnion b, fun u => ((b u).biUnion b).biUnion b, ?_, ?_, ?_, ?_, ?_, ?_, c2, ?_⟩
  · exact fun v => Finset.mem_biUnion.2 ⟨v, b0 v, b0 v⟩
  · exact fun u v h => Finset.mem_biUnion.2 ⟨v, b1 _ _ h, b0 v⟩
  · exact fun u v w h h' => Finset.mem_biUnion.2 ⟨v, b1 _ _ h, b1 _ _ h'⟩
  · exact fun u v h => Finset.mem_biUnion.2 ⟨v, h, b0 v⟩
  · exact fun u v w h h' => Finset.mem_biUnion.2 ⟨v, h, b1 _ _ h'⟩
  · intro u w h
    obtain ⟨v, h1, h2⟩ := Finset.mem_biUnion.1 h
    obtain ⟨x, h3, h4⟩ := Finset.mem_biUnion.1 h1
    exact Finset.mem_biUnion.2 ⟨x, Finset.mem_biUnion.2 ⟨v, bs _ _ h2, bs _ _ h4⟩, bs _ _ h3⟩
  · intro u
    refine (Finset.card_biUnion_le_card_mul _ _ 4 fun v _ => bc v).trans ?_
    have := c2 u
    omega

/-- A separated subset of positive proportion. -/
theorem sepset {n K : ℕ} (B : Fin n → Finset (Fin n)) (hB0 : ∀ v, v ∈ B v)
    (hBs : ∀ u v, v ∈ B u → u ∈ B v) (hBc : ∀ u, (B u).card ≤ K) (W₀ : Finset (Fin n)) :
    ∃ W ⊆ W₀, (∀ u ∈ W, ∀ v ∈ W, u ≠ v → Disjoint (B u) (B v)) ∧ W₀.card ≤ K * K * W.card := by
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
  refine (Finset.card_le_card cov).trans ((Finset.card_biUnion_le_card_mul _ _ (K * K) fun w _ => ?_).trans (by rw [mul_comm]))
  refine (Finset.card_biUnion_le_card_mul _ _ K fun v _ => hBc v).trans ?_
  exact Nat.mul_le_mul_right _ (hBc w)

/-- Colorings of the classes. -/
theorem cls {N r : ℕ} (τ : Fin N → Fin r) (h : ∀ t, (Finset.univ.filter fun i => τ i = t).card = 4) :
    ∃ s : Fin N → Fin 4 → Fin 4 → Fin N, ∀ i a, s i a a = i ∧ (∀ b, τ (s i a b) = τ i) ∧
      ∀ b b', b ≠ b' → s i a b ≠ s i a b' := by
  classical
  have key : ∀ (i : Fin N) (a : Fin 4), ∃ g : Fin 4 → Fin N, g a = i ∧ (∀ b, τ (g b) = τ i) ∧
      ∀ b b', b ≠ b' → g b ≠ g b' := by
    intro i a
    have e : Fin 4 ≃ {j // τ j = τ i} := Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, h, Fintype.card_fin])
    let e' := (Equiv.swap a (e.symm ⟨i, rfl⟩)).trans e
    refine ⟨fun b => (e' b).1, ?_, fun b => (e' b).2, fun b b' hb hbb => hb (e'.injective (Subtype.ext hbb))⟩
    simp [e']
  choose s hs using key
  exact ⟨s, fun i a => hs i a⟩

/-- Many clusters are dense for a vertex of large degree. -/
theorem dens {N : ℕ} (d : Fin N → ℝ) (m : ℝ) (hm : 0 < m) (h1 : ∀ i, d i ≤ m)
    (h2 : 74 / 100 * (N * m) ≤ ∑ i, d i) :
    73 / 100 * (N : ℝ) ≤ (Finset.univ.filter fun i => 1 / 100 * m ≤ d i).card := by
  classical
  have h3 : ∑ i, d i ≤ ∑ i, ((if 1 / 100 * m ≤ d i then m else 0) + 1 / 100 * m) := by
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h
    · linarith [h1 i]
    · push Not at h
      linarith
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul] at h3
  have h4 : 73 / 100 * (N : ℝ) * m ≤ (Finset.univ.filter fun i => 1 / 100 * m ≤ d i).card * m := by
    linarith
  exact le_of_mul_le_mul_right h4 hm

theorem struct : H2 → H3 →
    (∀ γ : ℝ, 0 < γ → γ ≤ 1 / 8 → ∃ α ζ d : ℝ, 0 < α ∧ 0 < ζ ∧ 0 < d ∧ ∀ ε ρ : ℝ, 0 < ε → 0 < ρ →
    ∃ r₁ : ℕ, ∀ m₀ : ℕ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (F T : SimpleGraph (Fin n))
    [DecidableRel F.Adj] [DecidableRel T.Adj] (c : Fin n → Fin 4), F.maxDegree ≤ 3 →
    (∀ u v, F.Adj u v → c u ≠ c v) →
    (∀ i j, (Finset.univ.filter (c · = i)).card ≤ (Finset.univ.filter (c · = j)).card + 1) →
    (∀ v, 3 * n ≤ 4 * T.degree v + 1) →
    (∀ S : Finset (Fin n), (1 / 4 - γ) * (n : ℝ) ≤ S.card →
      γ * (n : ℝ) ^ 2 < ((S ×ˢ S).filter fun p => T.Adj p.1 p.2).card) →
    ∃ (P Z : Finset (Fin n)) (h : Fin n → Fin n) (r : ℕ) (φ : Fin n → Fin r)
      (V : Fin r → Finset (Fin n)) (R R' : SimpleGraph (Fin r)) (L : Fin n → Finset (Fin n)),
    (∀ u ∈ P, ∀ v ∈ P, (h u = h v → u = v) ∧ (F.Adj u v → T.Adj (h u) (h v))) ∧ r ≤ r₁ ∧
    (∀ i, m₀ ≤ (V i).card ∧ Disjoint (V i) (P.image h)) ∧
    (∀ i j, (V i).card ≤ 2 * (V j).card ∧ (i ≠ j → Disjoint (V i) (V j))) ∧ R' ≤ R ∧
    (∀ i, ∃ N : Finset (Fin r), N.card ≤ 3 ∧ ∀ j, R'.Adj i j → j ∈ N) ∧
    (∀ i j, R.Adj i j → T.IsUniform ε (V i) (V j) ∧ d ≤ T.edgeDensity (V i) (V j)) ∧
    (∀ i j, R'.Adj i j → ∀ a ∈ V i, d * (V j).card ≤ ((V j).filter (T.Adj a)).card) ∧
    (∀ z ∈ Z, z ∉ P) ∧ (∀ u ∉ P, ∀ v ∉ P, F.Adj u v → R.Adj (φ u) (φ v)) ∧
    (∀ z ∈ Z, ∀ y ∉ P, F.Adj z y →
      R'.Adj (φ z) (φ y) ∧ ∀ x ∉ P, F.Adj y x → R'.Adj (φ y) (φ x)) ∧
    (∀ u ∉ P, L u ⊆ V (φ u) ∧ ζ * (V (φ u)).card ≤ (L u).card ∧
      ∀ w ∈ P, F.Adj w u → ∀ b ∈ L u, T.Adj (h w) b) ∧
    ∀ i, (Pᶜ.filter (φ · = i)).card = (V i).card ∧
      α * (V i).card ≤ (Z.filter (φ · = i)).card ∧
      (Pᶜ.filter fun u => φ u = i ∧ L u ≠ V i).card ≤ ρ * (V i).card) := by
  classical
  intro h1 h2 γ hγ hγ'
  obtain ⟨d, hd, h1⟩ := h1 γ hγ hγ'
  obtain ⟨a, ha, ha1, h2⟩ := h2 γ hγ hγ'
  refine ⟨a / 10 ^ 5, 1 / 100, d, by positivity, by norm_num, hd, ?_⟩
  intro ε ρ hε hρ
  obtain ⟨b, hb, hba, hbρ⟩ : ∃ b : ℝ, 0 < b ∧ b ≤ a / 2 ∧ b ≤ ρ :=
    ⟨min (a / 2) ρ, by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨e, he, heε, heb⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ ε ∧ e ≤ b / 10 ^ 4 :=
    ⟨min ε (b / 10 ^ 4), by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨r₀, h1⟩ := h1 e he
  refine ⟨r₀, fun m₀ => ?_⟩
  obtain ⟨m₁, h2⟩ := h2 r₀
  obtain ⟨M, hM⟩ := exists_nat_ge (10 ^ 5 / a + 10 / b)
  obtain ⟨n₀, h1⟩ := h1 (m₀ + m₁ + M + 1)
  refine ⟨n₀ + 1, ?_⟩
  intro n hn F T _ _ c hF hc _ hT hS
  obtain ⟨N, r, m, V, R, τ, hN, hNr, hm, hVc, hVd, hV0, hRu, hτ, hRτ, hRd, hRs⟩ :=
    h1 n (by omega) T hT hS
  have hF3 : ∀ u, (Finset.univ.filter fun v => F.Adj u v).card ≤ 3 := by
    intro u
    refine le_trans (Finset.card_le_card ?_) ((F.degree_le_maxDegree u).trans hF)
    intro v hv
    exact (F.mem_neighborFinset u v).2 (Finset.mem_filter.1 hv).2
  -- numbers
  have hmM : (M : ℝ) ≤ m := by exact_mod_cast (show M ≤ m by omega)
  have p1 : 0 < 10 ^ 5 / a := by positivity
  have p2 : 0 < 10 / b := by positivity
  have ham : 10 ^ 5 ≤ a * m := by
    have : 10 ^ 5 / a ≤ m := by linarith
    rw [div_le_iff₀ ha] at this
    linarith
  have hbm : 10 ≤ b * m := by
    have : 10 / b ≤ m := by linarith
    rw [div_le_iff₀ hb] at this
    linarith
  have hm0 : (0 : ℝ) < m := by
    have : 0 < m := by omega
    exact_mod_cast this
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  -- exceptional vertices
  obtain ⟨X, hX⟩ : ∃ X : Finset (Fin n), X = Finset.univ.filter fun v => ∀ i, v ∉ V i := ⟨_, rfl⟩
  rw [nc, ← hX] at hV0
  have hXn : X.card + N * m = n := by
    have e1 : X = (Finset.univ.biUnion V)ᶜ := by
      rw [hX]
      ext v
      simp
    have e2 : (Finset.univ.biUnion V).card = N * m := by
      rw [Finset.card_biUnion fun x _ y _ hxy => hVd x y hxy, Finset.sum_congr rfl fun x _ => hVc x,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [e1, ← e2, Finset.card_compl_add_card, Fintype.card_fin]
  have hXn' : (X.card : ℝ) + N * m = n := by exact_mod_cast hXn
  have he1 : e ≤ 1 / 20000 := by linarith
  have hen : e * n ≤ 1 / 20000 * n := mul_le_mul_of_nonneg_right he1 (by linarith)
  have hNm : (n : ℝ) ≤ 2 * (N * m) := by linarith
  have hN0 : (0 : ℝ) < N := by
    by_contra h
    push Not at h
    have : (N : ℝ) * m ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hm0.le
    linarith
  have hN0' : 0 < N := by exact_mod_cast hN0
  have hN4 : (N : ℝ) = 4 * r := by exact_mod_cast hN
  -- centers
  obtain ⟨B, B', B0, B1, B2, B3, B4, B5, B6, B7⟩ := balls F hF3
  obtain ⟨W, -, W1, W2⟩ := sepset B' (fun v => B3 v (B0 v)) B5 B7 Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at W2
  have W2' : (n : ℝ) ≤ 4096 * W.card := by exact_mod_cast W2
  have Wu : ∀ u ∈ W, ∀ v ∈ W, ∀ x, x ∈ B' u → x ∈ B' v → u = v := by
    intro u hu v hv x h h'
    by_contra huv
    exact Finset.disjoint_left.1 (W1 u hu v hv huv) h h'
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = ⌈a / 10 ^ 5 * (m : ℝ)⌉₊ := ⟨_, rfl⟩
  have hs1 : a / 10 ^ 5 * (m : ℝ) ≤ s := by rw [hs]; exact Nat.le_ceil _
  have hs2 : (s : ℝ) ≤ 2 * (a / 10 ^ 5 * (m : ℝ)) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ a / 10 ^ 5 * (m : ℝ) by positivity)
    rw [← hs] at this
    linarith
  have hs0 : 0 < s := by
    have : (0 : ℝ) < s := by linarith
    exact_mod_cast this
  have hNs : (N : ℝ) * s ≤ 2 / 10 ^ 5 * n := by
    have k1 := mul_le_mul_of_nonneg_left hs2 hN0.le
    have k2 : (0 : ℝ) ≤ N * m := by positivity
    have k3 := mul_le_mul_of_nonneg_right ha1 k2
    have k4 : (0 : ℝ) ≤ X.card := Nat.cast_nonneg _
    linarith
  have hWc : X.card + N * s ≤ W.card := by
    have : (X.card : ℝ) + N * s ≤ W.card := by linarith
    exact_mod_cast this
  obtain ⟨P, hPW, hPc⟩ := Finset.exists_subset_card_eq (show X.card ≤ W.card by omega)
  have hWP := Finset.card_sdiff_add_card_eq_card hPW
  obtain ⟨ctr⟩ : Nonempty (Fin N × Fin s ↪ {x // x ∈ W \ P}) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe]; omega)
  have hcW : ∀ p, (ctr p).1 ∈ W := fun p => (Finset.mem_sdiff.1 (ctr p).2).1
  have hcP : ∀ p, (ctr p).1 ∉ P := fun p => (Finset.mem_sdiff.1 (ctr p).2).2
  have hci : ∀ p q, (ctr p).1 = (ctr q).1 → p = q := fun p q h => ctr.injective (Subtype.ext h)
  obtain ⟨h, hh1, hh2⟩ : ∃ h : Fin n → Fin n, (∀ u ∈ P, h u ∈ X) ∧
      ∀ u ∈ P, ∀ v ∈ P, h u = h v → u = v := by
    let g := Finset.equivOfCardEq hPc
    refine ⟨fun u => if hu : u ∈ P then (g ⟨u, hu⟩).1 else u, ?_, ?_⟩
    · intro u hu
      simp only [dif_pos hu]
      exact (g _).2
    · intro u hu v hv huv
      simp only [dif_pos hu, dif_pos hv] at huv
      exact congrArg Subtype.val (g.injective (Subtype.ext huv))
  have hXV : ∀ v ∈ X, ∀ i, v ∉ V i := by
    intro v hv
    rw [hX] at hv
    exact (Finset.mem_filter.1 hv).2
  -- balls of the buffer
  have : Nonempty (Fin N × Fin s) := ⟨(⟨0, hN0'⟩, ⟨0, hs0⟩)⟩
  obtain ⟨U, hU⟩ : ∃ U : Finset (Fin n), ∀ u, u ∈ U ↔ ∃ p, u ∈ B (ctr p).1 :=
    ⟨Finset.univ.filter fun u => ∃ p, u ∈ B (ctr p).1, fun u => by simp⟩
  have hpu : ∀ u, ∃ p, u ∈ U → u ∈ B (ctr p).1 := by
    intro u
    by_cases hu : u ∈ U
    · obtain ⟨p, hp⟩ := (hU u).1 hu
      exact ⟨p, fun _ => hp⟩
    · exact ⟨Classical.arbitrary _, fun h => absurd h hu⟩
  choose pu hpu using hpu
  have hpu' : ∀ u p, u ∈ B (ctr p).1 → pu u = p := fun u p hp =>
    hci _ _ (Wu _ (hcW _) _ (hcW _) u (B3 _ (hpu u ((hU u).2 ⟨p, hp⟩))) (B3 _ hp))
  obtain ⟨sg, hsg⟩ := cls τ (fun t => by rw [← nc]; exact hτ t)
  let φ₀ : Fin n → Fin N := fun u => sg (pu u).1 (c (ctr (pu u)).1) (c u)
  have hφ₀ : ∀ u v, u ∈ U → v ∈ U → F.Adj u v → R.Adj (φ₀ u) (φ₀ v) := by
    intro u v hu hv huv
    have e1 : pu u = pu v := hci _ _ (Wu _ (hcW _) _ (hcW _) v (B4 _ u v (hpu u hu) huv) (B3 _ (hpu v hv)))
    show R.Adj (sg (pu u).1 (c (ctr (pu u)).1) (c u)) (sg (pu v).1 (c (ctr (pu v)).1) (c v))
    rw [e1]
    obtain ⟨-, g2, g3⟩ := hsg (pu v).1 (c (ctr (pu v)).1)
    exact (hRτ _ _ (g3 _ _ (hc u v huv)) ((g2 _).trans (g2 _).symm)).1
  -- neighbors of the placed vertices
  obtain ⟨E, hE⟩ : ∃ E : Finset (Fin n), ∀ u, u ∈ E ↔ ∃ w ∈ P, F.Adj w u :=
    ⟨Finset.univ.filter fun u => ∃ w ∈ P, F.Adj w u, fun u => by simp⟩
  have hwt : ∀ u, ∃ w, u ∈ E → w ∈ P ∧ F.Adj w u := by
    intro u
    by_cases hu : u ∈ E
    · obtain ⟨w, hw⟩ := (hE u).1 hu
      exact ⟨w, fun _ => hw⟩
    · exact ⟨u, fun h => absurd h hu⟩
  choose wt hwt using hwt
  have hwu : ∀ u w, w ∈ P → F.Adj w u → wt u = w := by
    intro u w hw hwu
    obtain ⟨k1, k2⟩ := hwt u ((hE u).2 ⟨w, hw, hwu⟩)
    exact Wu _ (hPW k1) _ (hPW hw) u (B3 _ (B1 _ _ k2)) (B3 _ (B1 _ _ hwu))
  have hPU : ∀ w ∈ P, w ∉ U := by
    intro w hw hwU
    obtain ⟨p, hp⟩ := (hU w).1 hwU
    have := Wu _ (hcW p) _ (hPW hw) w (B3 _ hp) (B3 _ (B0 w))
    exact hcP p (this ▸ hw)
  have hPE : ∀ w ∈ P, w ∉ E := by
    intro w hw hwE
    obtain ⟨k1, k2⟩ := hwt w hwE
    have := Wu _ (hPW k1) _ (hPW hw) w (B3 _ (B1 _ _ k2)) (B3 _ (B0 w))
    rw [this] at k2
    exact k2.ne rfl
  have hEU : Disjoint E U := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    obtain ⟨k1, k2⟩ := hwt u hu
    obtain ⟨p, hp⟩ := (hU u).1 hu'
    have := Wu _ (hcW p) _ (hPW k1) u (B3 _ hp) (B3 _ (B1 _ _ k2))
    exact hcP p (this ▸ k1)
  have hEc : (E.card : ℝ) ≤ 3 * X.card := by
    have : E ⊆ P.biUnion fun w => Finset.univ.filter fun v => F.Adj w v := by
      intro u hu
      obtain ⟨k1, k2⟩ := hwt u hu
      exact Finset.mem_biUnion.2 ⟨_, k1, Finset.mem_filter.2 ⟨Finset.mem_univ _, k2⟩⟩
    have := (Finset.card_le_card this).trans (Finset.card_biUnion_le_card_mul _ _ 3 fun w _ => hF3 w)
    rw [hPc] at this
    have : E.card ≤ 3 * X.card := by omega
    exact_mod_cast this
  let A : Fin n → Finset (Fin N) := fun u =>
    Finset.univ.filter fun i => 1 / 100 * (m : ℝ) ≤ (((V i).filter (T.Adj (h (wt u)))).card : ℝ)
  have hAc : ∀ u, 73 / 100 * (N : ℝ) ≤ (A u).card := by
    intro u
    refine dens (fun i => (((V i).filter (T.Adj (h (wt u)))).card : ℝ)) m hm0 ?_ ?_
    · intro i
      have := Finset.card_filter_le (V i) (T.Adj (h (wt u)))
      rw [hVc i] at this
      exact_mod_cast this
    · set v := h (wt u)
      have k1 : T.degree v ≤ X.card + ∑ i, ((V i).filter (T.Adj v)).card := by
        rw [← Finset.card_biUnion fun i _ j _ hij => Finset.disjoint_filter_filter (hVd i j hij),
          ← SimpleGraph.card_neighborFinset_eq_degree]
        refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
        intro x hx
        rw [SimpleGraph.mem_neighborFinset] at hx
        by_cases hxX : x ∈ X
        · exact Finset.mem_union_left _ hxX
        · rw [hX, Finset.mem_filter, not_and] at hxX
          have := hxX (Finset.mem_univ _)
          push Not at this
          obtain ⟨i, hi⟩ := this
          exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
            Finset.mem_filter.2 ⟨hi, hx⟩⟩)
      have k2 : (T.degree v : ℝ) ≤ X.card + ∑ i, (((V i).filter (T.Adj v)).card : ℝ) := by
        exact_mod_cast k1
      have k3 : 3 * (n : ℝ) ≤ 4 * T.degree v + 1 := by exact_mod_cast hT v
      have k4 : (10 : ℝ) ^ 5 ≤ N * m := by
        have g1 : (1 : ℝ) ≤ N := by exact_mod_cast hN0'
        have g2 := mul_le_mul_of_nonneg_right g1 hm0.le
        have g3 := mul_le_mul_of_nonneg_right ha1 hm0.le
        linarith
      linarith
  have hnR : ∀ j, ((Finset.univ.filter fun i => ¬ R.Adj j i).card : ℝ) ≤ 26 / 100 * N := by
    intro j
    have k1 := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => R.Adj j i)
    rw [Finset.card_univ, Fintype.card_fin] at k1
    have k2 : ((Finset.univ.filter fun i => R.Adj j i).card : ℝ) +
      (Finset.univ.filter fun i => ¬ R.Adj j i).card = N := by exact_mod_cast k1
    have k3 := hRd j
    rw [nc] at k3
    have k4 : γ ^ 3 ≤ (1 / 8) ^ 3 := pow_le_pow_left₀ hγ.le hγ' 3
    have k5 : γ ^ 3 / 10 ^ 6 * r ≤ 1 / 100 * r :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    linarith
  obtain ⟨cap, hcap⟩ : ∃ cap : ℕ, cap = ⌊b * (m : ℝ)⌋₊ := ⟨_, rfl⟩
  have hcap1 : (cap : ℝ) ≤ b * m := by rw [hcap]; exact Nat.floor_le (by positivity)
  have hcap2 : b * m - 1 ≤ cap := by
    have := Nat.lt_floor_add_one (b * (m : ℝ))
    rw [← hcap] at this
    linarith
  obtain ⟨φ₁, f1, f2, f3, f4⟩ := gext F R A cap 2 E U φ₀ (fun u hu v hv => hφ₀ u v hu hv) hEU (by
      intro u hu
      obtain ⟨k1, k2⟩ := hwt u hu
      have k3 : ((U ∪ E).filter fun v => F.Adj u v) ⊆
          (Finset.univ.filter fun v => F.Adj u v).erase (wt u) := by
        intro v hv
        obtain ⟨v1, v2⟩ := Finset.mem_filter.1 hv
        refine Finset.mem_erase.2 ⟨?_, Finset.mem_filter.2 ⟨Finset.mem_univ _, v2⟩⟩
        rintro rfl
        rcases Finset.mem_union.1 v1 with v1 | v1
        · exact hPU _ k1 v1
        · exact hPE _ k1 v1
      have k4 := Finset.card_le_card k3
      have k5 : ((Finset.univ.filter fun v => F.Adj u v).erase (wt u)).card =
          (Finset.univ.filter fun v => F.Adj u v).card - 1 :=
        Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, k2.symm⟩)
      have := hF3 u
      omega) (by
      intro u _ S hS
      have k1 : A u ⊆ ((A u).filter fun i => ∀ j ∈ S, R.Adj j i) ∪
          S.biUnion fun j => Finset.univ.filter fun i => ¬ R.Adj j i := by
        intro i hi
        by_cases hi' : ∀ j ∈ S, R.Adj j i
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hi, hi'⟩)
        · push Not at hi'
          obtain ⟨j, hj, hj'⟩ := hi'
          exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, hj,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hj'⟩⟩)
      have k2 : ((A u).card : ℝ) ≤ ((A u).filter fun i => ∀ j ∈ S, R.Adj j i).card +
          (S.biUnion fun j => Finset.univ.filter fun i => ¬ R.Adj j i).card := by
        exact_mod_cast (Finset.card_le_card k1).trans (Finset.card_union_le _ _)
      have k3 : ((S.biUnion fun j => Finset.univ.filter fun i => ¬ R.Adj j i).card : ℝ) ≤
          52 / 100 * N := by
        have g1 : ((S.biUnion fun j => Finset.univ.filter fun i => ¬ R.Adj j i).card : ℝ) ≤
            ∑ j ∈ S, ((Finset.univ.filter fun i => ¬ R.Adj j i).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
        have g2 := Finset.sum_le_card_nsmul S _ _ fun j _ => hnR j
        rw [nsmul_eq_mul] at g2
        have g3 : (S.card : ℝ) ≤ 2 := by exact_mod_cast hS
        have g4 := mul_le_mul_of_nonneg_right g3 (show 0 ≤ 26 / 100 * (N : ℝ) by positivity)
        linarith
      have k4 := hAc u
      have k5 : 21 / 100 * (N : ℝ) ≤ ((A u).filter fun i => ∀ j ∈ S, R.Adj j i).card := by linarith
      have k6 : (0 : ℝ) ≤ cap := Nat.cast_nonneg _
      have k7 := mul_le_mul_of_nonneg_left k5 k6
      have k8 := mul_le_mul_of_nonneg_right (show 9 / 10 * (b * m) ≤ cap by linarith) hN0.le
      have k9 : e * n ≤ b / 10 ^ 4 * (2 * (N * m)) := by
        refine mul_le_mul heb hNm (by linarith) (by positivity)
      have k10 : 0 < b * m * N := by positivity
      have : (E.card : ℝ) < cap * ((A u).filter fun i => ∀ j ∈ S, R.Adj j i).card := by
        linarith
      exact_mod_cast this)
  have hUl : ∀ i, ((U.filter fun u => φ₀ u = i).card : ℝ) ≤ a / 2 * m := by
    intro i
    have k1 : (U.filter fun u => φ₀ u = i) ⊆
        ((Finset.univ.filter fun j => τ j = τ i) ×ˢ (Finset.univ : Finset (Fin s))).biUnion
          fun p => B (ctr p).1 := by
      intro u hu
      obtain ⟨u1, u2⟩ := Finset.mem_filter.1 hu
      refine Finset.mem_biUnion.2 ⟨pu u, Finset.mem_product.2 ⟨Finset.mem_filter.2
        ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩, hpu u u1⟩
      rw [← u2]
      exact ((hsg _ _).2.1 _).symm
    have k2 := (Finset.card_le_card k1).trans
      (Finset.card_biUnion_le_card_mul _ _ 16 fun p _ => B6 _)
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, ← nc, hτ] at k2
    have k3 : ((U.filter fun u => φ₀ u = i).card : ℝ) ≤ 4 * s * 16 := by exact_mod_cast k2
    have k4 : 0 < a * m := by positivity
    linarith
  obtain ⟨φ, q1, q2, q3⟩ := h2 n N r m hN hNr (by omega) F R Pᶜ (U ∪ E) φ₁
    (fun u => by rw [nc]; exact hF3 u) hRd hRs
    (by
      have := Finset.card_compl_add_card P
      rw [Fintype.card_fin, hPc] at this
      omega)
    (by
      intro u hu
      rw [Finset.mem_compl]
      intro huP
      rcases Finset.mem_union.1 hu with hu | hu
      · exact hPU u huP hu
      · exact hPE u huP hu)
    f2 (by
      intro i
      rw [nc]
      have k1 : (Finset.univ.filter fun u => u ∈ U ∪ E ∧ φ₁ u = i) ⊆
          (U.filter fun u => φ₀ u = i) ∪ (E.filter fun u => φ₁ u = i) := by
        intro u hu
        obtain ⟨u1, u2⟩ := (Finset.mem_filter.1 hu).2
        by_cases huE : u ∈ E
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨huE, u2⟩)
        · refine Finset.mem_union_left _ (Finset.mem_filter.2
            ⟨(Finset.mem_union.1 u1).resolve_right huE, ?_⟩)
          rw [← f1 u huE]
          exact u2
      have k2 : ((Finset.univ.filter fun u => u ∈ U ∪ E ∧ φ₁ u = i).card : ℝ) ≤
          (U.filter fun u => φ₀ u = i).card + (E.filter fun u => φ₁ u = i).card := by
        exact_mod_cast (Finset.card_le_card k1).trans (Finset.card_union_le _ _)
      have k3 : ((E.filter fun u => φ₁ u = i).card : ℝ) ≤ cap := by exact_mod_cast f4 i
      have k4 := hUl i
      have k5 := mul_le_mul_of_nonneg_right hba hm0.le
      linarith)
  have qU : ∀ u ∈ U, φ u = φ₀ u := by
    intro u hu
    rw [q1 u (Finset.mem_union_left _ hu), f1 u fun h => Finset.disjoint_left.1 hEU h hu]
  have qE : ∀ u ∈ E, φ u ∈ A u := by
    intro u hu
    rw [q1 u (Finset.mem_union_right _ hu)]
    exact f3 u hu
  have hq2 : ∀ u ∉ P, ∀ v ∉ P, F.Adj u v → R.Adj (φ u) (φ v) := fun u hu v hv =>
    q2 u (Finset.mem_compl.2 hu) v (Finset.mem_compl.2 hv)
  have qB : ∀ p x, x ∈ B (ctr p).1 → φ x = sg p.1 (c (ctr p).1) (c x) := by
    intro p x hx
    rw [qU x ((hU x).2 ⟨p, hx⟩)]
    show sg (pu x).1 (c (ctr (pu x)).1) (c x) = _
    rw [hpu' x p hx]
  have qτ : ∀ p x, x ∈ B (ctr p).1 → τ (φ x) = τ p.1 := by
    intro p x hx
    rw [qB p x hx]
    exact (hsg _ _).2.1 _
  let R' : SimpleGraph (Fin N) := SimpleGraph.fromRel fun i j => τ i = τ j
  have hR' : ∀ i j, R'.Adj i j ↔ i ≠ j ∧ τ i = τ j := by
    intro i j
    simp only [R', SimpleGraph.fromRel_adj]
    exact and_congr_right fun _ => ⟨fun h => h.elim id Eq.symm, Or.inl⟩
  let L : Fin n → Finset (Fin n) := fun u =>
    if u ∈ E then (V (φ u)).filter (T.Adj (h (wt u))) else V (φ u)
  have hLE : ∀ u, u ∈ E → L u = (V (φ u)).filter (T.Adj (h (wt u))) := fun u hu => if_pos hu
  have hLE' : ∀ u, u ∉ E → L u = V (φ u) := fun u hu => if_neg hu
  refine ⟨P, Finset.univ.image fun p => (ctr p).1, h, N, φ, V, R, R', L, ?_, hNr, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, hq2, ?_, ?_, ?_⟩
  · intro u hu v hv
    exact ⟨hh2 u hu v hv, fun huv => absurd ((hE v).2 ⟨u, hu, huv⟩) (hPE v hv)⟩
  · intro i
    refine ⟨by rw [hVc i]; omega, ?_⟩
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hx'
    exact hXV _ (hh1 w hw) i hx
  · intro i j
    exact ⟨by rw [hVc i, hVc j]; omega, hVd i j⟩
  · intro i j hij
    obtain ⟨e1, e2⟩ := (hR' i j).1 hij
    exact (hRτ i j e1 e2).1
  · intro i
    refine ⟨(Finset.univ.filter fun j => τ j = τ i).erase i, ?_, ?_⟩
    · have := hτ (τ i)
      rw [nc] at this
      have k5 : ((Finset.univ.filter fun j => τ j = τ i).erase i).card =
          (Finset.univ.filter fun j => τ j = τ i).card - 1 :=
        Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
      omega
    · intro j hij
      obtain ⟨e1, e2⟩ := (hR' i j).1 hij
      exact Finset.mem_erase.2 ⟨e1.symm, Finset.mem_filter.2 ⟨Finset.mem_univ _, e2.symm⟩⟩
  · intro i j hij
    exact ⟨(hRu i j hij).1.mono heε, (hRu i j hij).2⟩
  · intro i j hij x hx
    obtain ⟨e1, e2⟩ := (hR' i j).1 hij
    rw [hVc j]
    exact (hRτ i j e1 e2).2 x hx
  · intro z hz
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hz
    exact hcP p
  · intro z hz y hy hzy
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hz
    refine ⟨(hR' _ _).2 ⟨(hq2 _ (hcP p) y hy hzy).ne, ?_⟩, fun x hx hyx => (hR' _ _).2
      ⟨(hq2 y hy x hx hyx).ne, ?_⟩⟩
    · rw [qτ p _ (B0 _), qτ p _ (B1 _ _ hzy)]
    · rw [qτ p _ (B1 _ _ hzy), qτ p _ (B2 _ _ _ hzy hyx)]
  · intro u hu
    by_cases huE : u ∈ E
    · rw [hLE u huE]
      refine ⟨Finset.filter_subset _ _, ?_, ?_⟩
      · rw [hVc]
        exact (Finset.mem_filter.1 (qE u huE)).2
      · intro w hw hwu' x hx
        rw [← hwu u w hw hwu']
        exact (Finset.mem_filter.1 hx).2
    · rw [hLE' u huE]
      refine ⟨subset_rfl, ?_, ?_⟩
      · rw [hVc]
        linarith
      · intro w hw hwu'
        exact absurd ((hE u).2 ⟨w, hw, hwu'⟩) huE
  · intro i
    refine ⟨?_, ?_, ?_⟩
    · have := q3 i
      rw [nc] at this
      rw [hVc i]
      refine Eq.trans (congrArg Finset.card ?_) this
      ext u
      simp
    · rw [hVc i]
      refine hs1.trans ?_
      have k1 : (Finset.univ : Finset (Fin s)).image (fun k => (ctr (i, k)).1) ⊆
          (Finset.univ.image fun p => (ctr p).1).filter fun z => φ z = i := by
        intro z hz
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
        refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨(i, k), Finset.mem_univ _, rfl⟩, ?_⟩
        rw [qB (i, k) _ (B0 _)]
        exact (hsg _ _).1
      have k2 := Finset.card_le_card k1
      rw [Finset.card_image_of_injective _ (fun k k' hk => congrArg Prod.snd (hci _ _ hk)),
        Finset.card_univ, Fintype.card_fin] at k2
      exact_mod_cast k2
    · rw [hVc i]
      have k1 : (Pᶜ.filter fun u => φ u = i ∧ L u ≠ V i) ⊆ E.filter fun u => φ₁ u = i := by
        intro u hu
        obtain ⟨-, u2, u3⟩ := Finset.mem_filter.1 hu
        have huE : u ∈ E := by
          by_contra huE
          rw [hLE' u huE, u2] at u3
          exact u3 rfl
        refine Finset.mem_filter.2 ⟨huE, ?_⟩
        rw [← q1 u (Finset.mem_union_right _ huE)]
        exact u2
      have k2 : ((Pᶜ.filter fun u => φ u = i ∧ L u ≠ V i).card : ℝ) ≤ cap := by
        exact_mod_cast (Finset.card_le_card k1).trans (f4 i)
      have k3 := mul_le_mul_of_nonneg_right hbρ hm0.le
      linarith


theorem embed : H1 →
    (∀ γ : ℝ, 0 < γ → γ ≤ 1 / 8 → ∃ α ζ d : ℝ, 0 < α ∧ 0 < ζ ∧ 0 < d ∧ ∀ ε ρ : ℝ, 0 < ε → 0 < ρ →
    ∃ r₁ : ℕ, ∀ m₀ : ℕ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (F T : SimpleGraph (Fin n))
    [DecidableRel F.Adj] [DecidableRel T.Adj] (c : Fin n → Fin 4), F.maxDegree ≤ 3 →
    (∀ u v, F.Adj u v → c u ≠ c v) →
    (∀ i j, (Finset.univ.filter (c · = i)).card ≤ (Finset.univ.filter (c · = j)).card + 1) →
    (∀ v, 3 * n ≤ 4 * T.degree v + 1) →
    (∀ S : Finset (Fin n), (1 / 4 - γ) * (n : ℝ) ≤ S.card →
      γ * (n : ℝ) ^ 2 < ((S ×ˢ S).filter fun p => T.Adj p.1 p.2).card) →
    ∃ (P Z : Finset (Fin n)) (h : Fin n → Fin n) (r : ℕ) (φ : Fin n → Fin r)
      (V : Fin r → Finset (Fin n)) (R R' : SimpleGraph (Fin r)) (L : Fin n → Finset (Fin n)),
    (∀ u ∈ P, ∀ v ∈ P, (h u = h v → u = v) ∧ (F.Adj u v → T.Adj (h u) (h v))) ∧ r ≤ r₁ ∧
    (∀ i, m₀ ≤ (V i).card ∧ Disjoint (V i) (P.image h)) ∧
    (∀ i j, (V i).card ≤ 2 * (V j).card ∧ (i ≠ j → Disjoint (V i) (V j))) ∧ R' ≤ R ∧
    (∀ i, ∃ N : Finset (Fin r), N.card ≤ 3 ∧ ∀ j, R'.Adj i j → j ∈ N) ∧
    (∀ i j, R.Adj i j → T.IsUniform ε (V i) (V j) ∧ d ≤ T.edgeDensity (V i) (V j)) ∧
    (∀ i j, R'.Adj i j → ∀ a ∈ V i, d * (V j).card ≤ ((V j).filter (T.Adj a)).card) ∧
    (∀ z ∈ Z, z ∉ P) ∧ (∀ u ∉ P, ∀ v ∉ P, F.Adj u v → R.Adj (φ u) (φ v)) ∧
    (∀ z ∈ Z, ∀ y ∉ P, F.Adj z y →
      R'.Adj (φ z) (φ y) ∧ ∀ x ∉ P, F.Adj y x → R'.Adj (φ y) (φ x)) ∧
    (∀ u ∉ P, L u ⊆ V (φ u) ∧ ζ * (V (φ u)).card ≤ (L u).card ∧
      ∀ w ∈ P, F.Adj w u → ∀ b ∈ L u, T.Adj (h w) b) ∧
    ∀ i, (Pᶜ.filter (φ · = i)).card = (V i).card ∧
      α * (V i).card ≤ (Z.filter (φ · = i)).card ∧
      (Pᶜ.filter fun u => φ u = i ∧ L u ≠ V i).card ≤ ρ * (V i).card) →
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 8 → ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n →
      ∀ (F H : SimpleGraph (Fin n)) [DecidableRel F.Adj] [DecidableRel H.Adj]
        (c : Fin n → Fin 4),
        F.maxDegree ≤ 3 →
        (∀ u v : Fin n, F.Adj u v → c u ≠ c v) →
        (∀ i j : Fin 4,
          (Finset.univ.filter fun v => c v = i).card ≤
          (Finset.univ.filter fun v => c v = j).card + 1) →
        (∀ v : Fin n, 3 * n ≤ 4 * H.degree v + 1) →
        (∀ S : Finset (Fin n), (1 / 4 - ε) * (n : ℝ) ≤ (S.card : ℝ) →
          ε * (n : ℝ) ^ 2 < (((S ×ˢ S).filter fun p => H.Adj p.1 p.2).card : ℝ)) →
        ∃ f : Fin n → Fin n, Function.Injective f ∧ ∀ u v : Fin n, F.Adj u v → H.Adj (f u) (f v)) := by
  classical
  intro h1 h2 γ hγ hγ'
  obtain ⟨α, ζ, d, hα, hζ, hd, h2⟩ := h2 γ hγ hγ'
  obtain ⟨ε, ρ, hε, hρ, h1⟩ := h1 α ζ d hα hζ hd
  obtain ⟨r₁, h2⟩ := h2 ε ρ hε hρ
  obtain ⟨m₀, h1⟩ := h1 r₁
  obtain ⟨n₀, h2⟩ := h2 m₀
  refine ⟨n₀, ?_⟩
  intro n hn F T _ _ c hF hc hceq hT hS
  obtain ⟨P, Z, h, r, φ, V, R, R', L, hPP, hr, hmV, hVV, hRR, hR2, hreg, hsup, hZ, hhom, hbuf,
    hL, hi⟩ := h2 n hn F T c hF hc hceq hT hS
  have hU : ∀ u, u ∈ Pᶜ ↔ u ∉ P := fun u => Finset.mem_compl
  obtain ⟨g₀, k1, k2, k3⟩ := h1 n r hr F T Pᶜ Z φ V R R' L
    hF (fun i => (hmV i).1) (fun i j => (hVV i j).1) (fun i j => (hVV i j).2)
    (fun i => (hi i).1) (fun u hu v hv => hhom u ((hU u).1 hu) v ((hU v).1 hv))
    (fun i j hij => hRR hij) hR2 hreg hsup (fun z hz => (hU z).2 (hZ z hz))
    (fun i => (hi i).2.1)
    (fun z hz y hy hzy => ⟨(hbuf z hz y ((hU y).1 hy) hzy).1,
      fun x hx => (hbuf z hz y ((hU y).1 hy) hzy).2 x ((hU x).1 hx)⟩)
    (fun u hu => ⟨(hL u ((hU u).1 hu)).1, (hL u ((hU u).1 hu)).2.1⟩) (fun i => (hi i).2.2)
  have hout : ∀ u ∉ P, ∀ w ∈ P, h w ≠ g₀ u := by
    intro u hu w hw he
    have h3 := (hL u hu).1 (k1 u ((hU u).2 hu))
    exact Finset.disjoint_left.1 (hmV _).2 h3 (Finset.mem_image.2 ⟨w, hw, he⟩)
  refine ⟨fun u => if u ∈ P then h u else g₀ u, ?_, ?_⟩
  · intro u v huv
    by_cases hu : u ∈ P <;> by_cases hv : v ∈ P
    · simp only [if_pos hu, if_pos hv] at huv
      exact (hPP u hu v hv).1 huv
    · simp only [if_pos hu, if_neg hv] at huv
      exact absurd huv (hout v hv u hu)
    · simp only [if_neg hu, if_pos hv] at huv
      exact absurd huv.symm (hout u hu v hv)
    · simp only [if_neg hu, if_neg hv] at huv
      exact k2 u ((hU u).2 hu) v ((hU v).2 hv) huv
  · intro u v huv
    by_cases hu : u ∈ P <;> by_cases hv : v ∈ P
    · simp only [if_pos hu, if_pos hv]
      exact (hPP u hu v hv).2 huv
    · simp only [if_pos hu, if_neg hv]
      exact (hL v hv).2.2 u hu huv _ (k1 v ((hU v).2 hv))
    · simp only [if_neg hu, if_pos hv]
      exact ((hL u hu).2.2 v hv huv.symm _ (k1 u ((hU u).2 hu))).symm
    · simp only [if_neg hu, if_neg hv]
      exact k3 u ((hU u).2 hu) v ((hU v).2 hv) huv

/-- A cluster graph without a large independent set excludes sparse quarter sets, with a constant
that depends on the number of clusters. -/
theorem dense_of_clusters {ε : ℝ} (he : 0 < ε) (he1 : ε ≤ 1 / 8) {n r m : ℕ}
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (V : Fin r → Finset (Fin n))
    (Q : SimpleGraph (Fin r)) (hr : 1 ≤ r) (hm : 1 ≤ m)
    (hdis : Pairwise fun i j => Disjoint (V i) (V j)) (hsize : ∀ i, (V i).card = m)
    (hcov : (1 - ε / 16) * (n : ℝ) ≤ (r : ℝ) * (m : ℝ))
    (hreg : ∀ i j, Q.Adj i j → H.IsUniform (ε / 64) (V i) (V j) ∧
      ε / 32 ≤ (H.edgeDensity (V i) (V j) : ℝ))
    (hα : ∀ I : Finset (Fin r), (∀ i ∈ I, ∀ j ∈ I, ¬ Q.Adj i j) →
      (I.card : ℝ) < (1 / 4 - ε / 4) * (r : ℝ)) (S : Finset (Fin n))
    (hS : (1 / 4 - (ε / 64) ^ 3 / (8 * ((r : ℝ) + 1) ^ 2)) * (n : ℝ) ≤ (S.card : ℝ)) :
    (ε / 64) ^ 3 / (8 * ((r : ℝ) + 1) ^ 2) * (n : ℝ) ^ 2 <
      (((S ×ˢ S).filter fun p => H.Adj p.1 p.2).card : ℝ) := by
  classical
  by_contra hcon
  push Not at hcon
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨g, hg⟩ : ∃ g, g = (ε / 64) ^ 3 / (8 * ((r : ℝ) + 1) ^ 2) := ⟨_, rfl⟩
  rw [← hg] at hS hcon
  have hg1 : g * (8 * ((r : ℝ) + 1) ^ 2) = (ε / 64) ^ 3 := by
    rw [hg]; field_simp
  have hg0 : 0 ≤ g := by rw [hg]; positivity
  have hx0 : 0 < ε / 64 := by linarith
  have hx1 : ε / 64 ≤ 1 := by linarith
  have hgle : g ≤ ε / 64 := by
    have k1 : (ε / 64) ^ 3 ≤ ε / 64 := pow_le_of_le_one hx0.le hx1 (by norm_num)
    have k2 : g * 1 ≤ g * (8 * ((r : ℝ) + 1) ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith only [hr', sq_nonneg (r : ℝ)]) hg0
    linarith
  have hnrm : (n : ℝ) ≤ 2 * (r * m) := by
    have : ε / 16 * (n : ℝ) ≤ 1 / 2 * n := mul_le_mul_of_nonneg_right (by linarith) hn0
    linarith
  have hrm : (0 : ℝ) < r * m := by positivity
  -- disjoint clusters
  have hU : ((Finset.univ : Finset (Fin r)).biUnion V).card = r * m := by
    rw [Finset.card_biUnion fun i _ j _ hij => hdis hij]
    simp [hsize]
  have hle : r * m ≤ n := by
    rw [← hU]
    simpa only [Fintype.card_fin] using Finset.card_le_univ ((Finset.univ : Finset (Fin r)).biUnion V)
  have hle' : (r : ℝ) * m ≤ n := by exact_mod_cast hle
  let I : Finset (Fin r) := Finset.univ.filter fun i => ε / 64 * (m : ℝ) ≤ ((V i ∩ S).card : ℝ)
  have hI : (I.card : ℝ) < (1 / 4 - ε / 4) * (r : ℝ) := by
    refine hα I fun i hi j hj hij => ?_
    have hi' := (Finset.mem_filter.1 hi).2
    have hj' := (Finset.mem_filter.1 hj).2
    obtain ⟨hu, hd⟩ := hreg i j hij
    have hab := hu (Finset.inter_subset_left : V i ∩ S ⊆ V i)
      (Finset.inter_subset_left : V j ∩ S ⊆ V j)
      (by rw [hsize]; linarith) (by rw [hsize]; linarith)
    have hd2 : ε / 64 < (H.edgeDensity (V i ∩ S) (V j ∩ S) : ℝ) := by
      have := (abs_lt.1 hab).1
      linarith
    have hap : 0 < ((V i ∩ S).card : ℝ) := lt_of_lt_of_le (by positivity) hi'
    have hbp : 0 < ((V j ∩ S).card : ℝ) := lt_of_lt_of_le (by positivity) hj'
    have hcard : (H.edgeDensity (V i ∩ S) (V j ∩ S) : ℝ) =
        ((H.interedges (V i ∩ S) (V j ∩ S)).card : ℝ) /
          (((V i ∩ S).card : ℝ) * ((V j ∩ S).card : ℝ)) := by
      rw [SimpleGraph.edgeDensity_def]
      push_cast
      rfl
    rw [hcard, lt_div_iff₀ (mul_pos hap hbp)] at hd2
    have hsub : ((H.interedges (V i ∩ S) (V j ∩ S)).card : ℝ) ≤
        (((S ×ˢ S).filter fun p => H.Adj p.1 p.2).card : ℝ) := by
      refine Nat.cast_le.2 (Finset.card_le_card fun p hp => ?_)
      rw [SimpleGraph.mem_interedges_iff] at hp
      exact Finset.mem_filter.2 ⟨Finset.mem_product.2
        ⟨(Finset.mem_inter.1 hp.1).2, (Finset.mem_inter.1 hp.2.1).2⟩, hp.2.2⟩
    have k1 : (ε / 64 * (m : ℝ)) * (ε / 64 * m) ≤ ((V i ∩ S).card : ℝ) * ((V j ∩ S).card : ℝ) :=
      mul_le_mul hi' hj' (by positivity) hap.le
    have k2 : ε / 64 * ((ε / 64 * (m : ℝ)) * (ε / 64 * m)) ≤
        ε / 64 * (((V i ∩ S).card : ℝ) * ((V j ∩ S).card : ℝ)) :=
      mul_le_mul_of_nonneg_left k1 hx0.le
    have k3 : (ε / 64) ^ 3 * (m : ℝ) ^ 2 < g * (n : ℝ) ^ 2 := by
      have : ε / 64 * ((ε / 64 * (m : ℝ)) * (ε / 64 * m)) = (ε / 64) ^ 3 * (m : ℝ) ^ 2 := by ring
      linarith
    have k4 : (n : ℝ) ^ 2 ≤ (2 * (r * m)) ^ 2 := pow_le_pow_left₀ hn0 hnrm 2
    have k5 : g * (n : ℝ) ^ 2 ≤ g * (2 * (r * m)) ^ 2 := mul_le_mul_of_nonneg_left k4 hg0
    have k6 : g * (2 * ((r : ℝ) * m)) ^ 2 ≤ g * (8 * ((r : ℝ) + 1) ^ 2) * (m : ℝ) ^ 2 := by
      have : (2 * ((r : ℝ) * m)) ^ 2 ≤ 8 * ((r : ℝ) + 1) ^ 2 * (m : ℝ) ^ 2 := by
        have h1 : (4 : ℝ) * (r : ℝ) ^ 2 ≤ 8 * ((r : ℝ) + 1) ^ 2 := by nlinarith only [hr', sq_nonneg (r : ℝ)]
        have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (m : ℝ))
        linarith
      have h3 := mul_le_mul_of_nonneg_left this hg0
      linarith
    rw [hg1] at k6
    linarith
  -- count the vertices of `S`
  have hSle : S.card ≤ (∑ i, (V i ∩ S).card) + (n - r * m) := by
    have h1 : S ⊆ ((Finset.univ : Finset (Fin r)).biUnion fun i => V i ∩ S) ∪
        ((Finset.univ : Finset (Fin r)).biUnion V)ᶜ := by
      intro x hx
      by_cases hx' : x ∈ (Finset.univ : Finset (Fin r)).biUnion V
      · obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.1 hx'
        exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_inter.2 ⟨hxi, hx⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_compl.2 hx')
    refine (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans ?_)
    refine Nat.add_le_add Finset.card_biUnion_le ?_
    rw [Finset.card_compl, hU, Fintype.card_fin]
  have hsum : ((∑ i, (V i ∩ S).card : ℕ) : ℝ) ≤ I.card * m + r * (ε / 64 * m) := by
    push_cast
    have h1 : ∀ i : Fin r, ((V i ∩ S).card : ℝ) ≤ (if i ∈ I then (m : ℝ) else 0) + ε / 64 * m := by
      intro i
      by_cases hi : i ∈ I
      · rw [if_pos hi]
        have : ((V i ∩ S).card : ℝ) ≤ m := by
          rw [← hsize i]
          exact Nat.cast_le.2 (Finset.card_le_card Finset.inter_subset_left)
        have : 0 ≤ ε / 64 * (m : ℝ) := by positivity
        linarith
      · rw [if_neg hi]
        have : ¬ ε / 64 * (m : ℝ) ≤ ((V i ∩ S).card : ℝ) := fun h =>
          hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
        linarith
    refine (Finset.sum_le_sum fun i _ => h1 i).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
    simp
  have hSle' : (S.card : ℝ) ≤ ((∑ i, (V i ∩ S).card : ℕ) : ℝ) + (n - r * m) := by
    have : ((n - r * m : ℕ) : ℝ) = n - r * m := by
      rw [Nat.cast_sub hle]; push_cast; rfl
    rw [← this]
    exact_mod_cast hSle
  have hIm : (I.card : ℝ) * m ≤ (1 / 4 - ε / 4) * r * m :=
    mul_le_mul_of_nonneg_right hI.le (by linarith)
  have hnp : (0 : ℝ) < n := lt_of_lt_of_le hrm hle'
  have hgn : g * (n : ℝ) ≤ ε / 64 * n := mul_le_mul_of_nonneg_right hgle hn0
  have hc : (1 / 4 - ε / 4 + ε / 64) * ((r : ℝ) * m) ≤ (1 / 4 - ε / 4 + ε / 64) * n :=
    mul_le_mul_of_nonneg_left hle' (by linarith)
  have hen : 0 < ε * (n : ℝ) := mul_pos he hnp
  linarith

theorem main : H1 → H2 → H3 → 
    OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1.H3 := by
  classical
  intro h1 h2 h3 ε he he1
  have h4 := embed h1 (struct h2 h3)
  have hg : ∀ r : ℕ, 0 < (ε / 64) ^ 3 / (8 * ((r : ℝ) + 1) ^ 2) ∧
      (ε / 64) ^ 3 / (8 * ((r : ℝ) + 1) ^ 2) ≤ 1 / 8 := by
    intro r
    refine ⟨by positivity, ?_⟩
    have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have k1 : (ε / 64) ^ 3 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [k1, hr, sq_nonneg (r : ℝ)]
  choose n₀ hn₀ using fun r : ℕ => h4 _ (hg r).1 (hg r).2
  refine ⟨1 / 64, ε / 16, ε / 64, 1, fun r => max 1 (n₀ r), by norm_num, le_rfl, by linarith,
    le_rfl, by linarith, le_rfl, ?_⟩
  intro n r m F H _ _ c V Q hr hm hF hc _ hceq hdeg _ hdis hsize hcov hreg _ hα _ _
  have hmn : m ≤ n := by
    let i : Fin r := ⟨0, by omega⟩
    rw [← hsize i]
    simpa only [Fintype.card_fin] using Finset.card_le_univ (V i)
  have hm1 : 1 ≤ m := (le_max_left _ _).trans hm
  have hm2 : n₀ r ≤ n := ((le_max_right _ _).trans hm).trans hmn
  exact hn₀ r n hm2 F H c hF.le hc hceq hdeg
    (dense_of_clusters he he1 H V Q hr hm1 hdis hsize hcov hreg hα)

end OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H3_R1
