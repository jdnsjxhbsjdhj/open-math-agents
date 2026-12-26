import OMAReductions.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Structure of host and guest for hosts without a sparse quarter set, in three parts.

- H1 (guest): an independent quarter and a small set split the guest into bounded pieces.
- H2 (host): regularity partition with a perfect factor of the cluster graph by cliques with
  four vertices.
- H3 (assembly): the pieces go to triangles of the cliques, the independent quarter fills the
  rest. Each three clusters have common neighbors, so a partial assignment always extends.

The file proves that the three parts give the required structure.
-/

namespace OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1

/-- Decomposition of the guest: an independent set `I` with exactly `k` vertices (about a quarter)
and a small set `Q` such that the rest of the graph falls into pieces of bounded size (the label `b`
is constant on each piece). The graph outside `I` has a proper coloring `c` with 4 colors, and the
last color occurs only in `Q`. This holds for each graph of maximum degree three, also for
expanders. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℕ, ∀ (n k : ℕ) (F : SimpleGraph (Fin n)) [DecidableRel F.Adj],
    F.maxDegree ≤ 3 → (1 - η) * (n : ℝ) ≤ 4 * (k : ℝ) → 4 * k ≤ n + 1 →
    ∃ (I Q : Finset (Fin n)) (c : Fin n → Fin 4) (b : Fin n → Fin n),
      I.card = k ∧ (∀ u ∈ I, ∀ v ∈ I, ¬ F.Adj u v) ∧ (Q.card : ℝ) ≤ η * n ∧
      (∀ u v, u ∉ I → v ∉ I → F.Adj u v → c u ≠ c v) ∧
      (∀ v, v ∉ I → v ∉ Q → c v ≠ 3) ∧
      (∀ u v, u ∉ I → v ∉ I → u ∉ Q → v ∉ Q → F.Adj u v → b u = b v) ∧
      ∀ t, (Finset.univ.filter fun v => v ∉ I ∧ v ∉ Q ∧ b v = t).card ≤ C

/-- Cluster structure of the host: equal clusters `V i`, few exceptional vertices, a cluster graph
`R` of dense uniform pairs with a perfect factor by cliques with four vertices (the classes of
`τ`) whose pairs have minimum degree. The cluster graph has relative degree about three quarters,
and each set of about one quarter of the clusters contains many edges of `R`. -/
def H2 : Prop :=
  ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 8 → ∃ κ d : ℝ, 0 < κ ∧ κ ≤ 1 / 1000 ∧ 0 < d ∧ ∀ ε : ℝ, 0 < ε →
    ∃ r₀ : ℕ, ∀ m₁ : ℕ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ (T : SimpleGraph (Fin n)) [DecidableRel T.Adj],
      (∀ v, 3 * n ≤ 4 * T.degree v + 1) →
      (∀ S : Finset (Fin n), (1 / 4 - γ) * (n : ℝ) ≤ S.card →
        γ * (n : ℝ) ^ 2 < ((S ×ˢ S).filter fun p => T.Adj p.1 p.2).card) →
      ∃ (N r m : ℕ) (V : Fin N → Finset (Fin n)) (R : SimpleGraph (Fin N)) (τ : Fin N → Fin r),
        N ≤ r₀ ∧ m₁ ≤ m ∧ (∀ i, (V i).card = m) ∧
        (∀ i j, i ≠ j → Disjoint (V i) (V j)) ∧ {v | ∀ i, v ∉ V i}.ncard ≤ ε * n ∧
        (∀ i j, R.Adj i j → T.IsUniform ε (V i) (V j) ∧ d ≤ T.edgeDensity (V i) (V j)) ∧
        (∀ t, {i | τ i = t}.ncard = 4) ∧
        (∀ i j, i ≠ j → τ i = τ j → R.Adj i j ∧ ∀ a ∈ V i, d * m ≤ ((V j).filter (T.Adj a)).card) ∧
        (∀ i, (3 - κ) * r ≤ {j | R.Adj i j}.ncard) ∧
        ∀ S : Finset (Fin N), (1 - 100 * κ) * r ≤ S.card →
          κ * r ^ 2 ≤ {p : Fin N × Fin N | p.1 ∈ S ∧ p.2 ∈ S ∧ R.Adj p.1 p.2}.ncard

/-- Assembly. The set `P` with the placement `h` covers the exceptional host vertices, and `φ` fills
the unused part of each cluster exactly. A fixed proportion `α` of the vertices of each cluster
have their second neighborhood in one clique of the factor. -/
def H3 : Prop :=
  ∀ κ : ℝ, 0 < κ → κ ≤ 1 / 1000 → ∃ α : ℝ, 0 < α ∧ ∀ β : ℝ, 0 < β → ∃ ε : ℝ, 0 < ε ∧ ∀ r₀ : ℕ,
  ∃ η : ℝ, 0 < η ∧ ∀ C : ℕ, ∃ m₁ : ℕ, ∀ n N r m : ℕ, N ≤ r₀ → m₁ ≤ m →
  ∀ (F T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (I Q : Finset (Fin n)) (c : Fin n → Fin 4)
  (b : Fin n → Fin n) (V : Fin N → Finset (Fin n)) (R : SimpleGraph (Fin N)) (τ : Fin N → Fin r),
  (∀ u, {v | F.Adj u v}.ncard ≤ 3) → (∀ v, 3 * n ≤ 4 * T.degree v + 1) → 4 * I.card ≤ n →
  n ≤ 4 * I.card + 3 → (∀ u ∈ I, ∀ v ∈ I, ¬F.Adj u v) → Q.card ≤ η * n →
  (∀ u ∉ I, ∀ v ∉ I, F.Adj u v → c u ≠ c v ∧ (u ∉ Q → v ∉ Q → b u = b v)) →
  (∀ v ∉ I ∪ Q, c v ≠ 3) → (∀ t, {v | v ∉ I ∪ Q ∧ b v = t}.ncard ≤ C) → (∀ i, (V i).card = m) →
  (∀ i j, i ≠ j → Disjoint (V i) (V j)) → {v | ∀ i, v ∉ V i}.ncard ≤ ε * n →
  (∀ t, {i | τ i = t}.ncard = 4) → (∀ i j, i ≠ j → τ i = τ j → R.Adj i j) →
  (∀ i, (3 - κ) * r ≤ {j | R.Adj i j}.ncard) → (∀ S : Finset (Fin N), (1 - 100 * κ) * r ≤ S.card →
    κ * r ^ 2 ≤ {p : Fin N × Fin N | p.1 ∈ S ∧ p.2 ∈ S ∧ R.Adj p.1 p.2}.ncard) →
  ∃ (P : Finset (Fin n)) (h : Fin n → Fin n) (φ : Fin n → Fin N) (L : Fin n → Finset (Fin n)),
  (∀ u ∈ P, ∀ v ∈ P, ¬F.Adj u v ∧ (h u = h v → u = v)) ∧
  (∀ u ∉ P, L u ⊆ V (φ u) \ P.image h ∧ κ / 2 * m ≤ (L u).card ∧
    (∀ w ∈ P, F.Adj w u → ∀ b ∈ L u, T.Adj (h w) b) ∧ ∀ v ∉ P, F.Adj u v → R.Adj (φ u) (φ v)) ∧
  ∀ i, (1 - β) * m ≤ (V i \ P.image h).card ∧
  {u | u ∉ P ∧ φ u = i}.ncard = (V i \ P.image h).card ∧
  {u | u ∉ P ∧ φ u = i ∧ L u ≠ V i \ P.image h}.ncard ≤ β * m ∧
  α * m ≤ {z | z ∉ P ∧ φ z = i ∧ ∀ y ∉ P, F.Adj z y → τ (φ y) = τ i ∧
    ∀ x ∉ P, F.Adj y x → τ (φ x) = τ i}.ncard

theorem nc {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
    {x | p x}.ncard = (Finset.univ.filter p).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp

theorem toFs {α : Type} [Finite α] (s : Set α) (x : ℝ) (h : (s.ncard : ℝ) ≤ x) :
    ∃ B : Finset α, (∀ u, u ∈ B ↔ u ∈ s) ∧ (B.card : ℝ) ≤ x :=
  ⟨(Set.toFinite s).toFinset, fun _ => Set.Finite.mem_toFinset _,
    (Set.ncard_eq_toFinset_card s) ▸ h⟩

/-- Large parts of a uniform pair are uniform, dense and have almost the same density. -/
theorem slice {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (V₁ V₂ W₁ W₂ : Finset (Fin n))
    (ε ε₀ d : ℝ) (m : ℕ) (he : ε₀ ≤ ε / 4) (he1 : ε₀ ≤ 1 / 4) (hed : ε₀ ≤ d / 4) (hε : 0 < ε)
    (h1 : V₁.card = m) (h2 : V₂.card = m)
    (hW1 : W₁ ⊆ V₁) (hW2 : W₂ ⊆ V₂) (hc1 : 3 / 4 * (m : ℝ) ≤ W₁.card)
    (hc2 : 3 / 4 * (m : ℝ) ≤ W₂.card) (hu : T.IsUniform ε₀ V₁ V₂)
    (hd : d ≤ (T.edgeDensity V₁ V₂ : ℝ)) (_ : 0 < d) :
    T.IsUniform ε W₁ W₂ ∧ d / 2 ≤ (T.edgeDensity W₁ W₂ : ℝ) := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have a := hu hW1 hW2 (by rw [h1]; nlinarith) (by rw [h2]; nlinarith)
  rw [abs_lt] at a
  refine ⟨?_, by linarith [a.1]⟩
  intro s hs t ht hs' ht'
  have b := hu (hs.trans hW1) (ht.trans hW2) (by rw [h1]; nlinarith) (by rw [h2]; nlinarith)
  rw [abs_lt] at b ⊢
  constructor <;> linarith [a.1, a.2, b.1, b.2]

theorem main : H1 → H2 → H3 → OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro h1 h2 h3 γ hγ hγ'
  obtain ⟨κ, d, hκ, hκ', hd, h2⟩ := h2 γ hγ hγ'
  obtain ⟨α, hα, h3⟩ := h3 κ hκ hκ'
  refine ⟨α, κ / 2, d / 2, hα, by linarith, by linarith, ?_⟩
  intro ε ρ hε hρ
  obtain ⟨β, hβ, hβ1, hβ2, hβ3⟩ : ∃ β : ℝ, 0 < β ∧ β ≤ 1 / 4 ∧ β ≤ d / 2 ∧ β ≤ ρ / 2 :=
    ⟨min (1 / 4) (min (d / 2) (ρ / 2)), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨ε₃, hε₃, h3⟩ := h3 β hβ
  obtain ⟨ε₀, hε₀, g1, g2, g3, g4⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ ε₃ ∧ e ≤ ε / 4 ∧ e ≤ 1 / 4 ∧ e ≤ d / 4 :=
    ⟨min ε₃ (min (ε / 4) (min (1 / 4) (d / 4))), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨r₀, h2⟩ := h2 ε₀ hε₀
  obtain ⟨η, hη, h3⟩ := h3 r₀
  obtain ⟨C, h1⟩ := h1 η hη
  obtain ⟨m₁, h3⟩ := h3 C
  refine ⟨r₀, ?_⟩
  intro m₀
  obtain ⟨n₀, h2⟩ := h2 (max m₁ (2 * m₀))
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (3 / η)
  refine ⟨max n₀ n₁, ?_⟩
  intro n hn F T _ _ _ hF _ _ hT hS
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  obtain ⟨N, r, m, V, R, τ, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ :=
    h2 n ((le_max_left _ _).trans hn) T hT hS
  have hηn : 3 ≤ η * n := by
    have : (n₁ : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
    have := hn₁.trans this
    rw [div_le_iff₀ hη] at this
    linarith
  have hk : n ≤ 4 * (n / 4) + 3 := by omega
  have hk' : (n : ℝ) ≤ 4 * ((n / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast hk
  obtain ⟨I, Q, c, b, b1, b2, b3, b4, b5, b6, b7⟩ := h1 n (n / 4) F hF (by linarith) (by omega)
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hmem : ∀ (P : Finset (Fin n)) (u : Fin n), u ∉ I ∪ P ↔ u ∉ I ∧ u ∉ P := fun P u => by
    rw [Finset.mem_union, not_or]
  obtain ⟨P, h, φ, L, c1, c4, c5⟩ := h3 n N r m a1 ((le_max_left _ _).trans a2) F T I Q
    c b V R τ
    (by
      intro u
      rw [nc]
      refine le_trans (Finset.card_le_card ?_) ((F.degree_le_maxDegree u).trans hF)
      intro v hv
      exact (F.mem_neighborFinset u v).2 (Finset.mem_filter.1 hv).2)
    hT (by omega) (by omega) b2 b3
    (fun u hu v hv huv => ⟨b4 u v hu hv huv, fun hu' hv' => b6 u v hu hv hu' hv' huv⟩)
    (fun v hv => b5 v ((hmem Q v).1 hv).1 ((hmem Q v).1 hv).2)
    (by
      intro t
      rw [nc]
      refine le_trans (Finset.card_le_card ?_) (b7 t)
      intro v hv
      have hv := (Finset.mem_filter.1 hv).2
      have hv1 := (hmem Q v).1 hv.1
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hv1.1, hv1.2, hv.2⟩)
    a3 a4 (a5.trans (mul_le_mul_of_nonneg_right g1 hn0)) a7 (fun i j hij e => (a8 i j hij e).1) a9 a10
  have hW : ∀ i, 3 / 4 * (m : ℝ) ≤ (V i \ P.image h).card := fun i => by
    have := (c5 i).1
    nlinarith
  have hWm : ∀ i, (V i \ P.image h).card ≤ m := fun i =>
    a3 i ▸ Finset.card_le_card Finset.sdiff_subset
  have hWm' : ∀ i, ((V i \ P.image h).card : ℝ) ≤ m := fun i => by exact_mod_cast hWm i
  let R' : SimpleGraph (Fin N) := SimpleGraph.fromRel fun i j => τ i = τ j
  have hR' : ∀ i j, R'.Adj i j ↔ i ≠ j ∧ τ i = τ j := by
    intro i j
    simp only [R', SimpleGraph.fromRel_adj]
    exact and_congr_right fun _ => ⟨fun h => h.elim id Eq.symm, Or.inl⟩
  let Good : Fin n → Prop := fun z => ∀ y ∉ P, F.Adj z y → τ (φ y) = τ (φ z) ∧
    ∀ x ∉ P, F.Adj y x → τ (φ x) = τ (φ z)
  have hZ : ∃ Z : Finset (Fin n), ∀ u, u ∈ Z ↔ u ∉ P ∧ Good u := by
    classical
    exact ⟨Finset.univ.filter fun u => u ∉ P ∧ Good u, fun u => by simp⟩
  obtain ⟨Z, hZ⟩ := hZ
  refine ⟨P, Z, h, N, φ, fun i => V i \ P.image h, R, R', L,
    fun u hu v hv => ⟨(c1 u hu v hv).2, fun h => absurd h (c1 u hu v hv).1⟩, a1, ?_, ?_, ?_, ?_,
    ?_, ?_, fun z hz => ((hZ z).1 hz).1, fun u hu => (c4 u hu).2.2.2, ?_, ?_, ?_⟩
  · intro i
    refine ⟨?_, Finset.sdiff_disjoint⟩
    have k1 : (2 : ℝ) * m₀ ≤ m := by exact_mod_cast (le_max_right _ _).trans a2
    have k2 : (m₀ : ℝ) ≤ (V i \ P.image h).card := by
      have := hW i
      have : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg _
      linarith
    exact_mod_cast k2
  · intro i j
    constructor
    · have : ((V i \ P.image h).card : ℝ) ≤ 2 * (V j \ P.image h).card := by
        have := hW j
        have := hWm' i
        linarith
      exact_mod_cast this
    · intro hij
      exact (a4 i j hij).mono Finset.sdiff_subset Finset.sdiff_subset
  · intro i j hij
    obtain ⟨e1, e2⟩ := (hR' i j).1 hij
    exact (a8 i j e1 e2).1
  · intro i
    refine ⟨(Finset.univ.filter fun j => τ j = τ i).erase i, ?_, ?_⟩
    · have := a7 (τ i)
      rw [nc] at this
      have hi : i ∈ Finset.univ.filter fun j => τ j = τ i :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
      rw [Finset.card_erase_of_mem hi, this]
    · intro j hij
      obtain ⟨e1, e2⟩ := (hR' i j).1 hij
      exact Finset.mem_erase.2 ⟨e1.symm, Finset.mem_filter.2 ⟨Finset.mem_univ _, e2.symm⟩⟩
  · intro i j hij
    exact slice T (V i) (V j) _ _ ε ε₀ d m g2 g3 g4 hε (a3 i) (a3 j) Finset.sdiff_subset
      Finset.sdiff_subset (hW i) (hW j) (a6 i j hij).1 (a6 i j hij).2 hd
  · intro i j hij a ha
    obtain ⟨e1, e2⟩ := (hR' i j).1 hij
    have k1 := (a8 i j e1 e2).2 a (Finset.mem_sdiff.1 ha).1
    have k2 : ((V j).filter (T.Adj a)).card ≤ ((V j \ P.image h).filter (T.Adj a)).card +
        (V j \ (V j \ P.image h)).card := by
      refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
      intro x hx
      obtain ⟨x1, x2⟩ := Finset.mem_filter.1 hx
      by_cases hx3 : x ∈ V j \ P.image h
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hx3, x2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨x1, hx3⟩)
    have k3 := Finset.card_sdiff_add_card_eq_card (Finset.sdiff_subset (s := V j) (t := P.image h))
    rw [a3 j] at k3
    have k2' : (((V j).filter (T.Adj a)).card : ℝ) ≤ ((V j \ P.image h).filter (T.Adj a)).card +
        (V j \ (V j \ P.image h)).card := by exact_mod_cast k2
    have k3' : ((V j \ (V j \ P.image h)).card : ℝ) + (V j \ P.image h).card = m := by
      exact_mod_cast k3
    have k4 := (c5 j).1
    have k5 := hWm' j
    have k6 : β * m ≤ d / 2 * m := mul_le_mul_of_nonneg_right hβ2 hm
    have k7 : d / 2 * ((V j \ P.image h).card : ℝ) ≤ d / 2 * m :=
      mul_le_mul_of_nonneg_left k5 (by linarith)
    show d / 2 * ((V j \ P.image h).card : ℝ) ≤ ((V j \ P.image h).filter (T.Adj a)).card
    linarith
  · intro z hz y hy hzy
    obtain ⟨z1, z2⟩ := (hZ z).1 hz
    obtain ⟨z3, z4⟩ := z2 y hy hzy
    refine ⟨(hR' _ _).2 ⟨((c4 z z1).2.2.2 y hy hzy).ne, z3.symm⟩, fun x hx hyx => ?_⟩
    exact (hR' _ _).2 ⟨((c4 y hy).2.2.2 x hx hyx).ne, z3.trans (z4 x hx hyx).symm⟩
  · intro u hu
    obtain ⟨u1, u2, u3, u4⟩ := c4 u hu
    refine ⟨u1, le_trans ?_ u2, u3⟩
    exact mul_le_mul_of_nonneg_left (hWm' _) (by linarith)
  · intro i
    obtain ⟨e1, e2, e3, e4⟩ := c5 i
    refine ⟨?_, ?_, ?_⟩
    · rw [← e2, nc]
      congr 1
      ext u
      simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_univ, true_and]
    · refine (mul_le_mul_of_nonneg_left (hWm' i) hα.le).trans (e4.trans (Nat.cast_le.2 ?_))
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard ?_ (Finset.finite_toSet _)
      rintro z ⟨z1, z2, z3⟩
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨(hZ z).2 ⟨z1, ?_⟩, z2⟩)
      intro y hy hzy
      rw [z2]
      exact z3 y hy hzy
    · have f3 : ((Pᶜ.filter fun u => φ u = i ∧ L u ≠ V i \ P.image h).card : ℝ) ≤ β * m := by
        refine le_trans (le_of_eq ?_) e3
        rw [← Set.ncard_coe_finset]
        congr 2
        ext u
        simp
      refine f3.trans ?_
      have k1 := hW i
      have k2 : β * m ≤ ρ / 2 * m := mul_le_mul_of_nonneg_right hβ3 hm
      have k3 : ρ * (3 / 4 * (m : ℝ)) ≤ ρ * (V i \ P.image h).card :=
        mul_le_mul_of_nonneg_left k1 hρ.le
      have k4 : 0 ≤ ρ * m := by positivity
      show β * (m : ℝ) ≤ ρ * (V i \ P.image h).card
      linarith

end OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
