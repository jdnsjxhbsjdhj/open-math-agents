import OMAReductions.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H3_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Structure of host and guest, split into three independent parts.

- H1 (guest): each graph of maximum degree three has an independent set of about a quarter of the
  vertices such that the rest falls into bounded pieces after the removal of few vertices.
- H2 (host): regularity partition with a perfect triangle factor in the cluster graph.
- H3 (assembly): the bounded pieces go to triangles of the cluster graph. This part does not use
  uniform pairs: it only uses the cluster graph and the degrees of the special host vertices.

The file proves that the three parts give the required structure.
-/

namespace OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H3_R1_H3_R1_H2_R1_H2_R1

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

/-- Cluster structure of the host outside `A`: equal clusters `V i`, few exceptional vertices, a
cluster graph `R` of dense uniform pairs with a perfect triangle factor (the classes of `τ`) whose
pairs have minimum degree. The cluster graph has relative degree about two thirds, and each set of
about one third of the clusters contains many edges of `R`. -/
def H2 : Prop :=
  ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 8 → ∃ κ d : ℝ, 0 < κ ∧ κ ≤ 1 / 1000 ∧ 0 < d ∧ ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∃ r₀ : ℕ, ∀ m₁ : ℕ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (A : Finset (Fin n)),
      (1 / 4 - δ) * (n : ℝ) ≤ A.card → 4 * A.card ≤ n + 1 →
      (∀ v ∉ A, 3 * n ≤ 4 * (Finset.card {b | b ∉ A ∧ T.Adj v b} + A.card) + 1) →
      (∀ S : Finset (Fin n), (∀ v ∈ S, v ∉ A) → (1 / 4 - γ) * (n : ℝ) ≤ S.card →
        γ * (n : ℝ) ^ 2 < ((S ×ˢ S).filter fun p => T.Adj p.1 p.2).card) →
      ∃ (N r m : ℕ) (V : Fin N → Finset (Fin n)) (R : SimpleGraph (Fin N)) (τ : Fin N → Fin r),
        N ≤ r₀ ∧ m₁ ≤ m ∧ (∀ i, (V i).card = m ∧ Disjoint (V i) A) ∧
        (∀ i j, i ≠ j → Disjoint (V i) (V j)) ∧ {v | v ∉ A ∧ ∀ i, v ∉ V i}.ncard ≤ ε * n ∧
        (∀ i j, R.Adj i j → T.IsUniform ε (V i) (V j) ∧ d ≤ T.edgeDensity (V i) (V j)) ∧
        (∀ t, {i | τ i = t}.ncard = 3) ∧
        (∀ i j, i ≠ j → τ i = τ j → R.Adj i j ∧ ∀ a ∈ V i, d * m ≤ ((V j).filter (T.Adj a)).card) ∧
        (∀ i, (2 - κ) * r ≤ {j | R.Adj i j}.ncard) ∧
        ∀ S : Finset (Fin N), (1 - 100 * κ) * r ≤ S.card →
          κ * r ^ 2 ≤ {p : Fin N × Fin N | p.1 ∈ S ∧ p.2 ∈ S ∧ R.Adj p.1 p.2}.ncard

/-- Assembly: the pieces of the guest go to triangles of the cluster graph. The set `P` with the
placement `h` covers the special host vertices, `W i` is the unused part of the cluster `V i`, and
`φ` fills each `W i` exactly. Most vertices have their second neighborhood in one triangle. -/
def H3 : Prop :=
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
 τ i))}.ncard ≤ β * m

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

theorem main : H1 → H2 → H3 → OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H3_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 h3 γ hγ hγ'
  obtain ⟨κ, d, hκ, hκ', hd, h2⟩ := h2 γ hγ hγ'
  refine ⟨1 / 2, κ / 2, d / 2, by norm_num, by linarith, by linarith, ?_⟩
  intro ε ρ hε hρ
  obtain ⟨β, hβ, hβ1, hβ2, hβ3⟩ : ∃ β : ℝ, 0 < β ∧ β ≤ 1 / 4 ∧ β ≤ d / 2 ∧ β ≤ ρ / 2 :=
    ⟨min (1 / 4) (min (d / 2) (ρ / 2)), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨ε₃, hε₃, h3⟩ := h3 κ β hκ hκ' hβ
  obtain ⟨ε₀, hε₀, g1, g2, g3, g4⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ ε₃ ∧ e ≤ ε / 4 ∧ e ≤ 1 / 4 ∧ e ≤ d / 4 :=
    ⟨min ε₃ (min (ε / 4) (min (1 / 4) (d / 4))), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨δh, hδh, r₀, h2⟩ := h2 ε₀ hε₀
  obtain ⟨η, hη, h3⟩ := h3 r₀
  obtain ⟨C, h1⟩ := h1 η hη
  obtain ⟨m₁, h3⟩ := h3 C
  obtain ⟨δ, hδ, d1, d2, d3⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ γ ∧ δ ≤ δh ∧ δ ≤ η / 4 :=
    ⟨min γ (min δh (η / 4)), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨δ, hδ, d1, r₀, ?_⟩
  intro m₀
  obtain ⟨n₀, h2⟩ := h2 (max m₁ (2 * m₀))
  refine ⟨n₀, ?_⟩
  intro n hn F T _ _ A X D hF hA1 hA2 hT hS hX hXc
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  obtain ⟨N, r, m, V, R, τ, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ :=
    h2 n hn T A (by nlinarith) hA2 hT hS
  obtain ⟨I, Q, c, b, b1, b2, b3, b4, b5, b6, b7⟩ := h1 n A.card F hF (by nlinarith) hA2
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hδη : δ * n ≤ η * n := by nlinarith
  have hmem : ∀ (P : Finset (Fin n)) (u : Fin n), u ∉ I ∪ P ↔ u ∉ I ∧ u ∉ P := fun P u => by
    rw [Finset.mem_union, not_or]
  obtain ⟨P, h, φ, L, c1, c2, c3, c4, c5⟩ := h3 n N r m a1 ((le_max_left _ _).trans a2) F T A X I Q
    D c b V R τ
    (by
      intro u
      rw [nc]
      refine le_trans (Finset.card_le_card ?_) ((F.degree_le_maxDegree u).trans hF)
      intro v hv
      exact (F.mem_neighborFinset u v).2 (Finset.mem_filter.1 hv).2)
    (by nlinarith) hA2
    (by
      intro v hv
      rw [nc]
      exact hT v hv)
    (fun x hx => ⟨(hX x hx).1, (hX x hx).2.trans hδη⟩) (hXc.trans hδη) b1 b2 b3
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
    (a3 i).1 ▸ Finset.card_le_card Finset.sdiff_subset
  have hWm' : ∀ i, ((V i \ P.image h).card : ℝ) ≤ m := fun i => by exact_mod_cast hWm i
  have hUU : ∀ u, u ∈ Finset.univ.filter (fun u => u ∉ I ∪ P) ↔ u ∉ I ∪ P := fun u => by simp
  let R' : SimpleGraph (Fin N) := SimpleGraph.fromRel fun i j => τ i = τ j
  have hR' : ∀ i j, R'.Adj i j ↔ i ≠ j ∧ τ i = τ j := by
    intro i j
    simp only [R', SimpleGraph.fromRel_adj]
    exact and_congr_right fun _ => ⟨fun h => h.elim id Eq.symm, Or.inl⟩
  let Good : Fin n → Prop := fun u => ∀ v ∉ I ∪ P, F.Adj u v →
    τ (φ v) = τ (φ u) ∧ ∀ x ∉ I ∪ P, F.Adj v x → τ (φ x) = τ (φ u)
  have hZ : ∃ Z : Finset (Fin n), ∀ u, u ∈ Z ↔ u ∉ I ∪ P ∧ Good u := by
    classical
    exact ⟨Finset.univ.filter fun u => u ∉ I ∪ P ∧ Good u, fun u => by simp⟩
  obtain ⟨Z, hZ⟩ := hZ
  refine ⟨I, P, Finset.univ.filter (fun u => u ∉ I ∪ P), Z, h, N, φ, fun i => V i \ P.image h, R, R',
    L, b1, b2, fun u hu => ⟨(c1 u hu).1, (c1 u hu).2.1⟩, ?_, c2, ?_, a1, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu v hv
    exact ⟨((c1 u hu).2.2 v hv).2, fun h => absurd h ((c1 u hu).2.2 v hv).1⟩
  · intro u hu hux i hi hui
    refine ⟨(c3 u hu hux i hi hui).1, fun v hv hiv => ?_⟩
    have := (c3 u hu hux i hi hui).2 v hv hiv
    rw [if_neg this.1]
    exact this.2
  · intro i
    constructor
    · have k1 : (2 : ℝ) * m₀ ≤ m := by exact_mod_cast (le_max_right _ _).trans a2
      have k2 : (m₀ : ℝ) ≤ (V i \ P.image h).card := by
        have := hW i
        have : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg _
        linarith
      exact_mod_cast k2
    · rw [Finset.disjoint_union_right]
      exact ⟨(a3 i).2.mono_left Finset.sdiff_subset, Finset.sdiff_disjoint⟩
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
    exact slice T (V i) (V j) _ _ ε ε₀ d m g2 g3 g4 hε (a3 i).1 (a3 j).1 Finset.sdiff_subset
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
    rw [(a3 j).1] at k3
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
  · intro u
    rw [hUU, hmem]
  · intro z hz
    exact (hUU z).2 ((hZ z).1 hz).1
  · intro u hu v hv huv
    exact (c4 u ((hUU u).1 hu)).2.2.2 v ((hUU v).1 hv) huv
  · intro z hz y hy hzy
    obtain ⟨z1, z2⟩ := (hZ z).1 hz
    have y1 := (hUU y).1 hy
    obtain ⟨z3, z4⟩ := z2 y y1 hzy
    refine ⟨(hR' _ _).2 ⟨((c4 z z1).2.2.2 y y1 hzy).ne, z3.symm⟩, fun x hx hyx => ?_⟩
    have x1 := (hUU x).1 hx
    exact (hR' _ _).2 ⟨((c4 y y1).2.2.2 x x1 hyx).ne, z3.trans (z4 x x1 hyx).symm⟩
  · intro u hu
    obtain ⟨u1, u2, u3, u4⟩ := c4 u ((hUU u).1 hu)
    refine ⟨u1, le_trans ?_ u2, u3⟩
    exact mul_le_mul_of_nonneg_left (hWm' _) (by linarith)
  · intro i
    obtain ⟨e1, e2, e3⟩ := c5 i
    obtain ⟨B, hB, hBc⟩ : ∃ B : Finset (Fin n), (∀ u, u ∈ B ↔ u ∉ I ∪ P ∧ φ u = i ∧
        (L u ≠ V i \ P.image h ∨ ∃ v ∉ I ∪ P, F.Adj u v ∧
          (τ (φ v) ≠ τ i ∨ ∃ x ∉ I ∪ P, F.Adj v x ∧ τ (φ x) ≠ τ i))) ∧ (B.card : ℝ) ≤ β * m := by
      exact toFs _ _ e3
    have f1 : ((Finset.univ.filter fun u => u ∉ I ∪ P).filter fun u => φ u = i).card =
        (V i \ P.image h).card := by
      rw [← e2, nc, Finset.filter_filter]
    have hβm : β * m ≤ 1 / 4 * m := mul_le_mul_of_nonneg_right hβ1 hm
    refine ⟨f1, ?_, ?_⟩
    · have f2 : (((Finset.univ.filter fun u => u ∉ I ∪ P).filter fun u => φ u = i).card : ℝ) ≤
          (Z.filter fun u => φ u = i).card + β * m := by
        refine le_trans ?_ (add_le_add le_rfl hBc)
        rw [← Nat.cast_add, Nat.cast_le]
        refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        by_cases hg : Good u
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨(hZ u).2 ⟨hu.1, hg⟩, hu.2⟩)
        · refine Finset.mem_union_right _ ((hB u).2 ⟨hu.1, hu.2, Or.inr ?_⟩)
          simp only [Good] at hg
          push Not at hg
          obtain ⟨v, v1, v2, v3⟩ := hg
          refine ⟨v, v1, v2, ?_⟩
          by_cases e : τ (φ v) = τ i
          · right
            obtain ⟨x, x1, x2, x3⟩ := v3 (by rw [e, hu.2])
            exact ⟨x, x1, x2, by rw [← hu.2]; exact x3⟩
          · exact Or.inl e
      rw [f1] at f2
      have := hW i
      show 1 / 2 * ((V i \ P.image h).card : ℝ) ≤ _
      linarith
    · have f3 : ((((Finset.univ.filter fun u => u ∉ I ∪ P).filter
          fun u => φ u = i ∧ L u ≠ V i \ P.image h)).card : ℝ) ≤ β * m := by
        refine le_trans (Nat.cast_le.2 (Finset.card_le_card ?_)) hBc
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        exact (hB u).2 ⟨hu.1, hu.2.1, Or.inl hu.2.2⟩
      refine f3.trans ?_
      have k1 := hW i
      have k2 : β * m ≤ ρ / 2 * m := mul_le_mul_of_nonneg_right hβ3 hm
      have k3 : ρ * (3 / 4 * (m : ℝ)) ≤ ρ * (V i \ P.image h).card :=
        mul_le_mul_of_nonneg_left k1 hρ.le
      have k4 : 0 ≤ ρ * m := by positivity
      show β * (m : ℝ) ≤ ρ * (V i \ P.image h).card
      linarith

end OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H3_R1_H3_R1_H2_R1_H2_R1
