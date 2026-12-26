import OMAReductions.R_Erdos743_erdos_743_variants_almost_linear_degree_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Three-way sub-reduction of the near-spanning tree packing step into:
  H1: edge-disjoint packing of strictly non-spanning trees (orders in (7n/8, n - n/M])
      into K_n, leaving a quasirandom complement graph H1 of density 49/64 + 2/M - 1/M^2,
  H2: probabilistic reservoir split U_res disjoint from B keeping buffer n / 200 in
      W = (univ \ B) \ U_res while guaranteeing all left Hall half-size bounds,
  H3: non-spanning core-forest embedding of T \ I into a quasirandom subset W with
      buffer n / 200, guaranteeing only the right Hall half-degree bound on Fin n.

The reduction proves deterministically:
  1. Every finite tree has an independent set I of size k / 8 of degree at most 2.
  2. Combining H2 and H3 yields a core embedding avoiding B with both Hall bounds.
  3. Hall marriage theorem extends each core embedding to a full tree embedding.
  4. Sequential packing of the n / M largest trees into H1 keeps max degree of P2 at most
     (K + 3) * (n / M) <= eta' * n / 100 and transfers degree and codegree quasirandomness. -/

namespace OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Filter Finset SimpleGraph Real
open scoped Classical


/-- Edge-disjoint packing of strictly non-spanning trees (orders in (7n/8, n - n/M]) into K_n,
leaving a quasirandom complement graph H1 of density 49/64 + 2/M - 1/M^2. -/
def H1 : Prop :=
  ∀ M : ℕ, 16 ≤ M → ∀ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
  ∀ T : (k : ℕ) → SimpleGraph (Fin k),
  (∀ k ∈ Finset.Ioc (7 * n / 8) (n - n / M),
    (T k).IsTree ∧ ((T k).maxDegree : ℝ) ≤ c * n / Real.log n) →
  ∃ f : (k : Finset.Ioc (7 * n / 8) (n - n / M)) → Fin k.1 ↪ Fin n,
  let G (k : Finset.Ioc (7 * n / 8) (n - n / M)) := (T k.1).map (f k)
  let H₁ := (⨆ k : Finset.Ioc (7 * n / 8) (n - n / M), G k)ᶜ
  let p₁ : ℝ := 49 / 64 + 2 / (M : ℝ) - 1 / (M : ℝ) ^ 2
  (∀ k l : Finset.Ioc (7 * n / 8) (n - n / M), k.1 < l.1 → Disjoint (G k).edgeSet (G l).edgeSet) ∧
  (∀ u : Fin n, |(H₁.degree u : ℝ) - p₁ * n| ≤ ε * n) ∧
  (∀ u v : Fin n, u ≠ v →
    |((H₁.neighborFinset u ∩ H₁.neighborFinset v).card : ℝ) - p₁ ^ 2 * n| ≤ ε * n)


/-- Probabilistic reservoir split separating U_res (which guarantees all left Hall bounds)
from W = (univ \ B) \ U_res (which retains buffer n / 200 and (p, 4*delta)-quasirandomness). -/
def H2 : Prop :=
  ∀ δ > (0 : ℝ), δ ≤ 1 / 1000 →
  ∀ᶠ n : ℕ in atTop,
  ∀ (G : SimpleGraph (Fin n)) (p : ℝ),
  (49 / 64 : ℝ) ≤ p → p ≤ 1 →
  (∀ u : Fin n, |(G.degree u : ℝ) - p * n| ≤ δ * n) →
  (∀ u v : Fin n, u ≠ v →
    |((G.neighborFinset u ∩ G.neighborFinset v).card : ℝ) - p ^ 2 * n| ≤ δ * n) →
  ∀ (B : Finset (Fin n)), (B.card : ℝ) ≤ δ * n →
  ∀ (m : ℕ), 3 * n / 4 ≤ m → m ≤ 7 * n / 8 + 1 →
  ∃ U_res : Finset (Fin n),
    Disjoint U_res B ∧
    let W : Finset (Fin n) := (Finset.univ \ B) \ U_res
    m + n / 200 ≤ W.card ∧
    (∀ x : Fin n, n - m ≤ 2 * (G.neighborFinset x ∩ U_res).card) ∧
    (∀ x y : Fin n, x ≠ y →
      n - m ≤ 2 * (G.neighborFinset x ∩ G.neighborFinset y ∩ U_res).card) ∧
    (∀ x : Fin n, |((G.neighborFinset x ∩ W).card : ℝ) - p * (W.card : ℝ)| ≤ 4 * δ * n) ∧
    (∀ x y : Fin n, x ≠ y →
      |((G.neighborFinset x ∩ G.neighborFinset y ∩ W).card : ℝ) - p ^ 2 * (W.card : ℝ)| ≤ 4 * δ * n)


/-- Non-spanning core-forest embedding of T \ I into a quasirandom vertex subset W with
buffer n / 200, satisfying only the right Hall half-degree bound on Fin n. -/
def H3 : Prop :=
  ∃ δ₀ > (0 : ℝ), ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
  ∀ (G : SimpleGraph (Fin n)) (p : ℝ),
  (49 / 64 : ℝ) ≤ p → p ≤ 1 →
  ∀ (W : Finset (Fin n)),
  (∀ x : Fin n, |((G.neighborFinset x ∩ W).card : ℝ) - p * (W.card : ℝ)| ≤ δ₀ * n) →
  (∀ x y : Fin n, x ≠ y →
    |((G.neighborFinset x ∩ G.neighborFinset y ∩ W).card : ℝ) - p ^ 2 * (W.card : ℝ)| ≤ δ₀ * n) →
  ∀ (k : ℕ), 7 * n / 8 ≤ k → k ≤ n →
  ∀ (T : SimpleGraph (Fin k)),
  T.IsTree → ((T.maxDegree : ℝ) ≤ c * n / Real.log n) →
  ∀ (I : Finset (Fin k)),
  I.card = k / 8 →
  (∀ u ∈ I, ∀ v ∈ I, ¬ T.Adj u v) →
  (∀ v ∈ I, T.degree v ≤ 2) →
  Fintype.card {v : Fin k // v ∉ I} + n / 200 ≤ W.card →
  ∃ f₀ : {v : Fin k // v ∉ I} ↪ Fin n,
    (∀ x : {v : Fin k // v ∉ I}, f₀ x ∈ W) ∧
    (∀ x y : {v : Fin k // v ∉ I}, T.Adj x.1 y.1 → G.Adj (f₀ x) (f₀ y)) ∧
    (∀ u : Fin n,
      I.card < 2 * (I.filter fun v =>
        ∀ w : {w : Fin k // w ∉ I}, T.Adj v w.1 → G.Adj (f₀ w) u).card)


section Helpers

/-- Single non-spanning core-forest embedding into a dense quasirandom graph avoiding a
small forbidden set B, so that the unused host vertices U satisfy both Hall half-degree
bounds for the independent set I of degree-at-most-2 vertices. -/
private def CoreStep : Prop :=
  ∃ δ > (0 : ℝ), ∃ β > (0 : ℝ), ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
  ∀ (G : SimpleGraph (Fin n)) (p : ℝ),
  (49 / 64 : ℝ) ≤ p → p ≤ 1 →
  (∀ u : Fin n, |(G.degree u : ℝ) - p * n| ≤ δ * n) →
  (∀ u v : Fin n, u ≠ v →
    |((G.neighborFinset u ∩ G.neighborFinset v).card : ℝ) - p ^ 2 * n| ≤ δ * n) →
  ∀ (B : Finset (Fin n)), (B.card : ℝ) ≤ β * n →
  ∀ (k : ℕ), 7 * n / 8 ≤ k → k ≤ n →
  ∀ (T : SimpleGraph (Fin k)),
  T.IsTree → ((T.maxDegree : ℝ) ≤ c * n / Real.log n) →
  ∀ (I : Finset (Fin k)),
  I.card = k / 8 →
  (∀ u ∈ I, ∀ v ∈ I, ¬ T.Adj u v) →
  (∀ v ∈ I, T.degree v ≤ 2) →
  ∃ f₀ : {v : Fin k // v ∉ I} ↪ Fin n,
    (∀ x y : {v : Fin k // v ∉ I}, T.Adj x.1 y.1 → G.Adj (f₀ x) (f₀ y)) ∧
    (∀ x : {v : Fin k // v ∉ I}, f₀ x ∉ B) ∧
    let U : Finset (Fin n) := Finset.univ \ Finset.univ.image f₀
    let A (v : Fin k) : Finset (Fin n) :=
      U.filter fun u => ∀ w : {w : Fin k // w ∉ I}, T.Adj v w.1 → G.Adj (f₀ w) u
    (∀ v ∈ I, U.card ≤ 2 * (A v).card) ∧
    (∀ u ∈ U, I.card < 2 * (I.filter fun v => u ∈ A v).card)


private theorem coreStep_of_split_emb : H2 → H3 → CoreStep := by
  classical
  intro hSplit hEmb
  obtain ⟨δ₀, hδ₀, c, hc, hEmbN⟩ := hEmb
  let δ : ℝ := min (δ₀ / 4) (1 / 1000)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le_1000 : δ ≤ 1 / 1000 := min_le_right _ _
  have h4δ_le : 4 * δ ≤ δ₀ := by
    have : δ ≤ δ₀ / 4 := min_le_left _ _
    linarith
  have hSplitN := hSplit δ hδ_pos hδ_le_1000
  refine ⟨δ, hδ_pos, δ, hδ_pos, c, hc, ?_⟩
  filter_upwards [hSplitN, hEmbN, eventually_ge_atTop 200] with n hSplitn hEmbn hn200
  intro G p hp0 hp1 hGdeg hGcod B hB k hklo hkhi T hT hTdeg I hIcard hIind hIdeg
  let m : ℕ := Fintype.card {v : Fin k // v ∉ I}
  have hm_eq : m + I.card = k := by
    dsimp [m]
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
    have hIk : I.card ≤ k := by simpa only [Fintype.card_fin] using Finset.card_le_univ I
    omega
  have hm_lo : 3 * n / 4 ≤ m := by omega
  have hm_hi : m ≤ 7 * n / 8 + 1 := by omega
  obtain ⟨U_res, hdisj, hWcard, hU1, hU2, hWdeg, hWcod⟩ :=
    hSplitn G p hp0 hp1 hGdeg hGcod B hB m hm_lo hm_hi
  let W : Finset (Fin n) := (Finset.univ \ B) \ U_res
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hWdeg0 : ∀ x : Fin n, |((G.neighborFinset x ∩ W).card : ℝ) - p * (W.card : ℝ)| ≤ δ₀ * n :=
    fun x => (hWdeg x).trans (mul_le_mul_of_nonneg_right h4δ_le hn0)
  have hWcod0 : ∀ x y : Fin n, x ≠ y →
      |((G.neighborFinset x ∩ G.neighborFinset y ∩ W).card : ℝ) - p ^ 2 * (W.card : ℝ)| ≤ δ₀ * n :=
    fun x y hxy => (hWcod x y hxy).trans (mul_le_mul_of_nonneg_right h4δ_le hn0)
  obtain ⟨f₀, hf₀W, hf₀adj, hf₀right⟩ :=
    hEmbn G p hp0 hp1 W hWdeg0 hWcod0 k hklo hkhi T hT hTdeg I hIcard hIind hIdeg hWcard
  refine ⟨f₀, hf₀adj, ?_, ?_, ?_⟩
  · intro x
    have hxW : f₀ x ∈ W := hf₀W x
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxW).1).2
  · intro v hv
    let U : Finset (Fin n) := Finset.univ \ Finset.univ.image f₀
    let Av : Finset (Fin n) :=
      U.filter fun u => ∀ w : {w : Fin k // w ∉ I}, T.Adj v w.1 → G.Adj (f₀ w) u
    change U.card ≤ 2 * Av.card
    have hUres_sub : U_res ⊆ U := by
      intro u hu
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, ?_⟩
      intro himg
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp himg
      exact (Finset.mem_sdiff.mp (hf₀W x)).2 hu
    have hUcard : U.card = n - m := by
      have hsub : Finset.univ.image f₀ ⊆ (Finset.univ : Finset (Fin n)) := Finset.subset_univ _
      have h1 := Finset.card_sdiff_add_card_eq_card hsub
      have h2 : (Finset.univ.image f₀).card = m := by
        rw [Finset.card_image_of_injective _ f₀.injective, Finset.card_univ]
      rw [Finset.card_univ, Fintype.card_fin, h2] at h1
      change U.card + m = n at h1
      omega
    have hdeg_le : (T.neighborFinset v).card ≤ 2 := by
      rw [T.card_neighborFinset_eq_degree]
      exact hIdeg v hv
    have hcases : (T.neighborFinset v).card = 0 ∨ (T.neighborFinset v).card = 1 ∨
        (T.neighborFinset v).card = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · have hAv_eq : Av = U := by
        ext u
        simp only [Av, Finset.mem_filter, and_iff_left_iff_imp]
        intro _ w hvw
        have hmem : w.1 ∈ T.neighborFinset v := (T.mem_neighborFinset v w.1).mpr hvw
        rw [Finset.card_eq_zero.mp h0] at hmem
        exact False.elim (Finset.notMem_empty _ hmem)
      rw [hAv_eq]
      omega
    · obtain ⟨w₀, hw₀_eq⟩ := Finset.card_eq_one.mp h1
      have hw₀_adj : T.Adj v w₀ := (T.mem_neighborFinset v w₀).mp (hw₀_eq ▸ Finset.mem_singleton_self w₀)
      have hw₀_notI : w₀ ∉ I := fun hI => hIind v hv w₀ hI hw₀_adj
      have hsub : G.neighborFinset (f₀ ⟨w₀, hw₀_notI⟩) ∩ U_res ⊆ Av := by
        intro u hu
        obtain ⟨huG, huR⟩ := Finset.mem_inter.mp hu
        refine Finset.mem_filter.mpr ⟨hUres_sub huR, fun w hvw => ?_⟩
        have hmem : w.1 ∈ T.neighborFinset v := (T.mem_neighborFinset v w.1).mpr hvw
        rw [hw₀_eq, Finset.mem_singleton] at hmem
        have hweq : w = ⟨w₀, hw₀_notI⟩ := Subtype.ext hmem
        rw [hweq]
        exact (G.mem_neighborFinset _ _).mp huG
      have hle := Finset.card_le_card hsub
      have hbound := hU1 (f₀ ⟨w₀, hw₀_notI⟩)
      omega
    · obtain ⟨w₁, w₂, hne, hw_eq⟩ := Finset.card_eq_two.mp h2
      have hw₁_adj : T.Adj v w₁ :=
        (T.mem_neighborFinset v w₁).mp (hw_eq ▸ Finset.mem_insert_self w₁ {w₂})
      have hw₂_adj : T.Adj v w₂ :=
        (T.mem_neighborFinset v w₂).mp (hw_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₂))
      have hw₁_notI : w₁ ∉ I := fun hI => hIind v hv w₁ hI hw₁_adj
      have hw₂_notI : w₂ ∉ I := fun hI => hIind v hv w₂ hI hw₂_adj
      have hfne : f₀ ⟨w₁, hw₁_notI⟩ ≠ f₀ ⟨w₂, hw₂_notI⟩ :=
        fun h => hne (congrArg Subtype.val (f₀.injective h))
      have hsub : G.neighborFinset (f₀ ⟨w₁, hw₁_notI⟩) ∩ G.neighborFinset (f₀ ⟨w₂, hw₂_notI⟩) ∩ U_res ⊆ Av := by
        intro u hu
        obtain ⟨hu12, huR⟩ := Finset.mem_inter.mp hu
        obtain ⟨hu1, hu2⟩ := Finset.mem_inter.mp hu12
        refine Finset.mem_filter.mpr ⟨hUres_sub huR, fun w hvw => ?_⟩
        have hmem : w.1 ∈ T.neighborFinset v := (T.mem_neighborFinset v w.1).mpr hvw
        rw [hw_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h
        · have hweq : w = ⟨w₁, hw₁_notI⟩ := Subtype.ext h
          rw [hweq]
          exact (G.mem_neighborFinset _ _).mp hu1
        · have hweq : w = ⟨w₂, hw₂_notI⟩ := Subtype.ext h
          rw [hweq]
          exact (G.mem_neighborFinset _ _).mp hu2
      have hle := Finset.card_le_card hsub
      have hbound := hU2 (f₀ ⟨w₁, hw₁_notI⟩) (f₀ ⟨w₂, hw₂_notI⟩) hfne
      omega
  · intro u huU
    have heq : (I.filter fun v =>
        u ∈ ((Finset.univ : Finset (Fin n)) \ Finset.univ.image f₀).filter
          fun u' => ∀ w : {w : Fin k // w ∉ I}, T.Adj v w.1 → G.Adj (f₀ w) u') =
        (I.filter fun v => ∀ w : {w : Fin k // w ∉ I}, T.Adj v w.1 → G.Adj (f₀ w) u) := by
      ext v
      simp only [Finset.mem_filter, huU, true_and]
    rw [heq]
    exact hf₀right u


/-- Every finite tree on Fin k has an independent set I of size k / 8 whose vertices all
have degree at most 2. -/
private lemma exists_indep_deg_le_two {k : ℕ} (T : SimpleGraph (Fin k)) (hT : T.IsTree) :
    ∃ I : Finset (Fin k), I.card = k / 8 ∧
      (∀ u ∈ I, ∀ v ∈ I, ¬ T.Adj u v) ∧ (∀ v ∈ I, T.degree v ≤ 2) := by
  classical
  let col : T.Coloring (Fin 2) := hT.coloringTwo
  let low : Finset (Fin k) := univ.filter fun v => T.degree v ≤ 2
  let hi : Finset (Fin k) := univ.filter fun v => 3 ≤ T.degree v
  have hpart : low.card + hi.card = k := by
    have hdisj : Disjoint low hi := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [low, hi, mem_filter, mem_univ, true_and] at hv1 hv2
      omega
    have hunion : low ∪ hi = univ := by
      ext v
      simp only [low, hi, mem_union, mem_filter, mem_univ, true_and, iff_true]
      omega
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hsum_hi : 3 * hi.card ≤ ∑ v : Fin k, T.degree v := by
    calc 3 * hi.card = ∑ _v ∈ hi, 3 := by simp [mul_comm]
      _ ≤ ∑ v ∈ hi, T.degree v :=
          Finset.sum_le_sum fun v hv => (mem_filter.mp hv).2
      _ ≤ ∑ v : Fin k, T.degree v :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hsum_edges : ∑ v : Fin k, T.degree v ≤ 2 * k := by
    rw [T.sum_degrees_eq_twice_card_edges]
    have hce := hT.card_edgeFinset
    rw [Fintype.card_fin] at hce
    omega
  have hlow_card : k ≤ 3 * low.card := by omega
  let c0 : Finset (Fin k) := low.filter fun v => col v = 0
  let c1 : Finset (Fin k) := low.filter fun v => col v = 1
  have hc_sum : c0.card + c1.card = low.card := by
    have hdisj : Disjoint c0 c1 := by
      rw [Finset.disjoint_left]
      intro v hv0 hv1
      simp only [c0, c1, mem_filter] at hv0 hv1
      exact absurd (hv0.2.symm.trans hv1.2) (by decide)
    have hunion : c0 ∪ c1 = low := by
      ext v
      simp only [c0, c1, mem_union, mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases h0 : col v = 0
        · exact Or.inl ⟨h, h0⟩
        · refine Or.inr ⟨h, ?_⟩
          apply Fin.ext
          have hlt := (col v).2
          have hne : (col v).1 ≠ 0 := fun hz => h0 (Fin.ext hz)
          simp only [Fin.val_one]
          omega
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hchoose : ∃ S : Finset (Fin k), S ⊆ low ∧ k / 8 ≤ S.card ∧
      (∀ u ∈ S, ∀ v ∈ S, ¬ T.Adj u v) := by
    by_cases h01 : c1.card ≤ c0.card
    · refine ⟨c0, Finset.filter_subset _ _, by omega, ?_⟩
      intro u hu v hv hadj
      have hcu : col u = 0 := (mem_filter.mp hu).2
      have hcv : col v = 0 := (mem_filter.mp hv).2
      exact col.valid hadj (hcu.trans hcv.symm)
    · refine ⟨c1, Finset.filter_subset _ _, by omega, ?_⟩
      intro u hu v hv hadj
      have hcu : col u = 1 := (mem_filter.mp hu).2
      have hcv : col v = 1 := (mem_filter.mp hv).2
      exact col.valid hadj (hcu.trans hcv.symm)
  obtain ⟨S, hSlow, hScard, hSind⟩ := hchoose
  obtain ⟨I, hIS, hIcard⟩ := Finset.exists_subset_card_eq hScard
  refine ⟨I, hIcard, fun u hu v hv => hSind u (hIS hu) v (hIS hv), ?_⟩
  intro v hv
  exact (mem_filter.mp (hSlow (hIS hv))).2

/-- Hall matching under half-degree bounds on both sides of a bipartite graph. -/
private lemma exists_matching_of_half_deg {α β : Type*} [DecidableEq α] [DecidableEq β]
    (I : Finset α) (U : Finset β) (A : α → Finset β)
    (hIU : I.card ≤ U.card)
    (hsub : ∀ v ∈ I, A v ⊆ U)
    (hleft : ∀ v ∈ I, U.card ≤ 2 * (A v).card)
    (hright : ∀ u ∈ U, I.card < 2 * (I.filter fun v => u ∈ A v).card) :
    ∃ g : I → β, Function.Injective g ∧ ∀ v : I, g v ∈ A v.1 := by
  classical
  let t : I → Finset β := fun v => A v.1
  rw [← Finset.all_card_le_biUnion_card_iff_exists_injective (t := t)]
  intro s
  by_cases hs0 : s.card = 0
  · simp [hs0]
  · by_cases hs_half : 2 * s.card ≤ I.card
    · obtain ⟨v, hv⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hs0)
      have h1 : t v ⊆ s.biUnion t := Finset.subset_biUnion_of_mem t hv
      have h2 : (A v.1).card ≤ (s.biUnion t).card := Finset.card_le_card h1
      have h3 : U.card ≤ 2 * (A v.1).card := hleft v.1 v.2
      omega
    · have hUsub : U ⊆ s.biUnion t := by
        intro u hu
        let sI : Finset α := s.map ⟨Subtype.val, Subtype.val_injective⟩
        let Nu : Finset α := I.filter fun v => u ∈ A v
        have hsI_sub : sI ⊆ I := by
          intro x hx
          obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hx
          exact v.2
        have hNu_sub : Nu ⊆ I := Finset.filter_subset _ _
        have hsI_card : sI.card = s.card := Finset.card_map _
        have hsum : I.card < sI.card + Nu.card := by
          have hr : I.card < 2 * Nu.card := hright u hu
          omega
        have hnotdisj : ¬ Disjoint sI Nu := by
          intro hdisj
          have hunion_sub : sI ∪ Nu ⊆ I := Finset.union_subset hsI_sub hNu_sub
          have hc := Finset.card_le_card hunion_sub
          rw [Finset.card_union_of_disjoint hdisj] at hc
          omega
        rw [Finset.not_disjoint_iff] at hnotdisj
        obtain ⟨x, hx1, hx2⟩ := hnotdisj
        obtain ⟨v, hvs, rfl⟩ := Finset.mem_map.mp hx1
        have huA : u ∈ A v.1 := (Finset.mem_filter.mp hx2).2
        exact Finset.mem_biUnion.mpr ⟨v, hvs, huA⟩
      have h1 : U.card ≤ (s.biUnion t).card := Finset.card_le_card hUsub
      have h2 : s.card ≤ I.card := by
        have hsub' : s ⊆ Finset.univ := Finset.subset_univ s
        calc s.card ≤ (Finset.univ : Finset I).card := Finset.card_le_card hsub'
          _ = Fintype.card I := Finset.card_univ
          _ = I.card := Fintype.card_coe I
      omega

/-- Extend a core embedding f0 of T \ I into G avoiding B to a full embedding of T into G
where every vertex in B has degree at most 2 in the embedded tree. -/
private lemma extend_core_emb {n k : ℕ} (hkn : k ≤ n) (G : SimpleGraph (Fin n))
    (B : Finset (Fin n)) (T : SimpleGraph (Fin k)) (I : Finset (Fin k))
    (hI_ind : ∀ u ∈ I, ∀ v ∈ I, ¬ T.Adj u v)
    (hI_deg : ∀ v ∈ I, T.degree v ≤ 2)
    (f₀ : {v : Fin k // v ∉ I} ↪ Fin n)
    (hf₀_adj : ∀ x y : {v : Fin k // v ∉ I}, T.Adj x.1 y.1 → G.Adj (f₀ x) (f₀ y))
    (hf₀_B : ∀ x : {v : Fin k // v ∉ I}, f₀ x ∉ B)
    (hleft : ∀ v ∈ I,
      ((Finset.univ : Finset (Fin n)) \ Finset.univ.image f₀).card ≤
        2 * (((Finset.univ : Finset (Fin n)) \ Finset.univ.image f₀).filter
          fun u => ∀ w : {w : Fin k // w ∉ I}, T.Adj v w.1 → G.Adj (f₀ w) u).card)
    (hright : ∀ u ∈ (Finset.univ : Finset (Fin n)) \ Finset.univ.image f₀,
      I.card < 2 * (I.filter fun v =>
        u ∈ ((Finset.univ : Finset (Fin n)) \ Finset.univ.image f₀).filter
          fun u' => ∀ w : {w : Fin k // w ∉ I}, T.Adj v w.1 → G.Adj (f₀ w) u').card) :
    ∃ f : Fin k ↪ Fin n,
      T.map f ≤ G ∧ (∀ u ∈ B, (T.map f).degree u ≤ 2) := by
  classical
  let U : Finset (Fin n) := Finset.univ \ Finset.univ.image f₀
  let A (v : Fin k) : Finset (Fin n) :=
    U.filter fun u => ∀ w : {w : Fin k // w ∉ I}, T.Adj v w.1 → G.Adj (f₀ w) u
  have hIU : I.card ≤ U.card := by
    have hsub_img : Finset.univ.image f₀ ⊆ (Finset.univ : Finset (Fin n)) := Finset.subset_univ _
    have hU_add : U.card + (Finset.univ.image f₀).card = n := by
      have h1 := Finset.card_sdiff_add_card_eq_card hsub_img
      simpa only [U, Finset.card_univ, Fintype.card_fin] using h1
    have himg_card : (Finset.univ.image f₀).card = Fintype.card {v : Fin k // v ∉ I} := by
      rw [Finset.card_image_of_injective _ f₀.injective, Finset.card_univ]
    have hcomp_card : Fintype.card {v : Fin k // v ∉ I} + I.card = k := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
      have hIk : I.card ≤ k := by
        simpa only [Fintype.card_fin] using Finset.card_le_univ I
      omega
    omega
  obtain ⟨g, hg_inj, hg_mem⟩ :=
    exists_matching_of_half_deg I U A hIU (fun v _ => Finset.filter_subset _ _) hleft hright
  let ffun : Fin k → Fin n := fun v =>
    if hv : v ∈ I then g ⟨v, hv⟩ else f₀ ⟨v, hv⟩
  have hfinj : Function.Injective ffun := by
    intro x y hxy
    dsimp only [ffun] at hxy
    by_cases hx : x ∈ I <;> by_cases hy : y ∈ I
    · rw [dif_pos hx, dif_pos hy] at hxy
      exact congrArg Subtype.val (hg_inj hxy)
    · rw [dif_pos hx, dif_neg hy] at hxy
      have hUmem : g ⟨x, hx⟩ ∈ U := Finset.filter_subset _ _ (hg_mem ⟨x, hx⟩)
      have hnotimg : g ⟨x, hx⟩ ∉ Finset.univ.image f₀ := (Finset.mem_sdiff.mp hUmem).2
      exact False.elim (hnotimg (hxy ▸ Finset.mem_image_of_mem f₀
        (Finset.mem_univ (⟨y, hy⟩ : {v : Fin k // v ∉ I}))))
    · rw [dif_neg hx, dif_pos hy] at hxy
      have hUmem : g ⟨y, hy⟩ ∈ U := Finset.filter_subset _ _ (hg_mem ⟨y, hy⟩)
      have hnotimg : g ⟨y, hy⟩ ∉ Finset.univ.image f₀ := (Finset.mem_sdiff.mp hUmem).2
      exact False.elim (hnotimg (hxy.symm ▸ Finset.mem_image_of_mem f₀
        (Finset.mem_univ (⟨x, hx⟩ : {v : Fin k // v ∉ I}))))
    · rw [dif_neg hx, dif_neg hy] at hxy
      exact congrArg Subtype.val (f₀.injective hxy)
  let f : Fin k ↪ Fin n := ⟨ffun, hfinj⟩
  refine ⟨f, ?_, ?_⟩
  · intro u v huv
    obtain ⟨_, x, y, hxy, rfl, rfl⟩ := (SimpleGraph.map_adj' _ _ _ _).mp huv
    dsimp only [f, Function.Embedding.coeFn_mk, ffun]
    by_cases hx : x ∈ I <;> by_cases hy : y ∈ I
    · exact False.elim (hI_ind x hx y hy hxy)
    · rw [dif_pos hx, dif_neg hy]
      have hA := (Finset.mem_filter.mp (hg_mem ⟨x, hx⟩)).2
      exact (hA ⟨y, hy⟩ hxy).symm
    · rw [dif_neg hx, dif_pos hy]
      have hA := (Finset.mem_filter.mp (hg_mem ⟨y, hy⟩)).2
      exact hA ⟨x, hx⟩ hxy.symm
    · rw [dif_neg hx, dif_neg hy]
      exact hf₀_adj ⟨x, hx⟩ ⟨y, hy⟩ hxy
  · intro u huB
    by_cases hrange : ∃ x : Fin k, f x = u
    · obtain ⟨x, rfl⟩ := hrange
      have hxI : x ∈ I := by
        by_contra hnot
        have hfx : f x = f₀ ⟨x, hnot⟩ := dif_neg hnot
        rw [hfx] at huB
        exact hf₀_B ⟨x, hnot⟩ huB
      have hdeg_le : (T.map f).degree (f x) ≤ T.degree x := by
        rw [← (T.map f).card_neighborFinset_eq_degree, ← T.card_neighborFinset_eq_degree]
        have hsub : (T.map f).neighborFinset (f x) ⊆ (T.neighborFinset x).map f := by
          intro w hw
          rw [SimpleGraph.mem_neighborFinset] at hw
          obtain ⟨_, a, b, hab, ha, hb⟩ := (SimpleGraph.map_adj' _ _ _ _).mp hw
          have hax : a = x := f.injective ha
          rw [hax] at hab
          exact Finset.mem_map.mpr ⟨b, (T.mem_neighborFinset x b).mpr hab, hb⟩
        exact (Finset.card_le_card hsub).trans_eq (Finset.card_map f)
      exact hdeg_le.trans (hI_deg x hxI)
    · have hzero : (T.map f).degree u = 0 := by
        rw [← (T.map f).card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        obtain ⟨_, a, _, _, ha, _⟩ := (SimpleGraph.map_adj' _ _ _ _).mp hw
        exact hrange ⟨a, ha⟩
      omega

private lemma degree_sup_le {n : ℕ} (G₁ G₂ : SimpleGraph (Fin n)) (u : Fin n) :
    (G₁ ⊔ G₂).degree u ≤ G₁.degree u + G₂.degree u := by
  classical
  rw [← (G₁ ⊔ G₂).card_neighborFinset_eq_degree, ← G₁.card_neighborFinset_eq_degree,
    ← G₂.card_neighborFinset_eq_degree]
  have hsub : (G₁ ⊔ G₂).neighborFinset u ⊆ G₁.neighborFinset u ∪ G₂.neighborFinset u := by
    intro w hw
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.sup_adj, Finset.mem_union] at hw ⊢
    exact hw
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

private lemma degree_iSup_le {n : ℕ} {ι : Type*} [Fintype ι] (G : ι → SimpleGraph (Fin n))
    (u : Fin n) :
    (⨆ i : ι, G i).degree u ≤ ∑ i : ι, (G i).degree u := by
  classical
  rw [← (⨆ i : ι, G i).card_neighborFinset_eq_degree]
  have hsub : (⨆ i : ι, G i).neighborFinset u ⊆ Finset.univ.biUnion (fun i : ι => (G i).neighborFinset u) := by
    intro w hw
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.iSup_adj] at hw
    obtain ⟨i, hi⟩ := hw
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, (G i).mem_neighborFinset u w |>.mpr hi⟩
  calc ((⨆ i : ι, G i).neighborFinset u).card
      ≤ (Finset.univ.biUnion (fun i : ι => (G i).neighborFinset u)).card := Finset.card_le_card hsub
    _ ≤ ∑ i : ι, ((G i).neighborFinset u).card := Finset.card_biUnion_le
    _ = ∑ i : ι, (G i).degree u := by simp only [SimpleGraph.card_neighborFinset_eq_degree]

private lemma map_degree_le_maxDegree {n k : ℕ} (T : SimpleGraph (Fin k))
    (f : Fin k ↪ Fin n) (u : Fin n) :
    (T.map f).degree u ≤ T.maxDegree := by
  classical
  by_cases hrange : ∃ x : Fin k, f x = u
  · obtain ⟨x, rfl⟩ := hrange
    have hdeg_le : (T.map f).degree (f x) ≤ T.degree x := by
      rw [← (T.map f).card_neighborFinset_eq_degree, ← T.card_neighborFinset_eq_degree]
      have hsub : (T.map f).neighborFinset (f x) ⊆ (T.neighborFinset x).map f := by
        intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        obtain ⟨_, a, b, hab, ha, hb⟩ := (SimpleGraph.map_adj' _ _ _ _).mp hw
        have hax : a = x := f.injective ha
        rw [hax] at hab
        exact Finset.mem_map.mpr ⟨b, (T.mem_neighborFinset x b).mpr hab, hb⟩
      exact (Finset.card_le_card hsub).trans_eq (Finset.card_map f)
    exact hdeg_le.trans (T.degree_le_maxDegree x)
  · have hzero : (T.map f).degree u = 0 := by
      rw [← (T.map f).card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      obtain ⟨_, a, _, _, ha, _⟩ := (SimpleGraph.map_adj' _ _ _ _).mp hw
      exact hrange ⟨a, ha⟩
    omega

private lemma map_sum_degrees_le {n k : ℕ} (hkn : k ≤ n) (T : SimpleGraph (Fin k))
    (hT : T.IsTree) (f : Fin k ↪ Fin n) :
    (∑ u : Fin n, (T.map f).degree u) ≤ 2 * n := by
  classical
  rw [(T.map f).sum_degrees_eq_twice_card_edges]
  have hsub : (T.map f).edgeFinset ⊆ T.edgeFinset.image (Sym2.map f) := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨_, a, b, hab, rfl, rfl⟩ := (SimpleGraph.map_adj' _ _ _ _).mp he
      exact Finset.mem_image.mpr ⟨s(a, b), (T.mem_edgeFinset).mpr hab, rfl⟩
  have hc1 : (T.map f).edgeFinset.card ≤ T.edgeFinset.card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  have hc2 := hT.card_edgeFinset
  rw [Fintype.card_fin] at hc2
  omega

private lemma sdiff_quasirandom {n : ℕ} (H₁ P : SimpleGraph (Fin n)) (hPH : P ≤ H₁)
    (p ε d : ℝ)
    (hdeg : ∀ u : Fin n, |(H₁.degree u : ℝ) - p * n| ≤ ε * n)
    (hcod : ∀ u v : Fin n, u ≠ v →
      |((H₁.neighborFinset u ∩ H₁.neighborFinset v).card : ℝ) - p ^ 2 * n| ≤ ε * n)
    (hPdeg : ∀ u : Fin n, (P.degree u : ℝ) ≤ d * n) :
    (∀ u : Fin n, |((H₁ \ P).degree u : ℝ) - p * n| ≤ (ε + d) * n) ∧
    (∀ u v : Fin n, u ≠ v →
      |(((H₁ \ P).neighborFinset u ∩ (H₁ \ P).neighborFinset v).card : ℝ) - p ^ 2 * n| ≤
        (ε + 2 * d) * n) := by
  classical
  constructor
  · intro u
    have hdisj : Disjoint ((H₁ \ P).neighborFinset u) (P.neighborFinset u) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.sdiff_adj] at hw1 hw2
      exact hw1.2 hw2
    have hunion : (H₁ \ P).neighborFinset u ∪ P.neighborFinset u = H₁.neighborFinset u := by
      ext w
      simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset, SimpleGraph.sdiff_adj]
      constructor
      · rintro (⟨h1, _⟩ | h2)
        · exact h1
        · exact hPH h2
      · intro h1
        by_cases hp : P.Adj u w
        · exact Or.inr hp
        · exact Or.inl ⟨h1, hp⟩
    have hsum : (H₁ \ P).degree u + P.degree u = H₁.degree u := by
      rw [← (H₁ \ P).card_neighborFinset_eq_degree, ← P.card_neighborFinset_eq_degree,
        ← H₁.card_neighborFinset_eq_degree, ← hunion, Finset.card_union_of_disjoint hdisj]
    have hsumR : ((H₁ \ P).degree u : ℝ) + (P.degree u : ℝ) = (H₁.degree u : ℝ) := by
      exact_mod_cast hsum
    have h1 := abs_le.mp (hdeg u)
    have h2 := hPdeg u
    have h3 : (0 : ℝ) ≤ (P.degree u : ℝ) := Nat.cast_nonneg _
    rw [abs_le]
    constructor <;> nlinarith
  · intro u v huv
    let S₁ := H₁.neighborFinset u ∩ H₁.neighborFinset v
    let S₂ := (H₁ \ P).neighborFinset u ∩ (H₁ \ P).neighborFinset v
    have hsub : S₂ ⊆ S₁ := by
      intro w hw
      simp only [S₁, S₂, Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.sdiff_adj] at hw ⊢
      exact ⟨hw.1.1, hw.2.1⟩
    have hsdiff_sub : S₁ \ S₂ ⊆ P.neighborFinset u ∪ P.neighborFinset v := by
      intro w hw
      simp only [S₁, S₂, Finset.mem_sdiff, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
        SimpleGraph.sdiff_adj, Finset.mem_union] at hw ⊢
      by_cases hu : P.Adj u w
      · exact Or.inl hu
      · by_cases hv : P.Adj v w
        · exact Or.inr hv
        · exact False.elim (hw.2 ⟨⟨hw.1.1, hu⟩, ⟨hw.1.2, hv⟩⟩)
    have hcard_hi : S₂.card ≤ S₁.card := Finset.card_le_card hsub
    have hcard_lo : S₁.card ≤ S₂.card + P.degree u + P.degree v := by
      have h1 := Finset.card_sdiff_add_card_eq_card hsub
      have h2 := Finset.card_le_card hsdiff_sub
      have h3 : (P.neighborFinset u ∪ P.neighborFinset v).card ≤ P.degree u + P.degree v := by
        rw [← P.card_neighborFinset_eq_degree, ← P.card_neighborFinset_eq_degree]
        exact Finset.card_union_le _ _
      omega
    have hhiR : (S₂.card : ℝ) ≤ (S₁.card : ℝ) := by exact_mod_cast hcard_hi
    have hloR : (S₁.card : ℝ) ≤ (S₂.card : ℝ) + (P.degree u : ℝ) + (P.degree v : ℝ) := by
      exact_mod_cast hcard_lo
    have h1 := abs_le.mp (hcod u v huv)
    have hPu := hPdeg u
    have hPv := hPdeg v
    rw [abs_le]
    constructor <;> nlinarith

private lemma degree_eq_of_eq_any {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)} (h : G₁ = G₂) (u : Fin n)
    {inst₁ : Fintype (G₁.neighborSet u)} {inst₂ : Fintype (G₂.neighborSet u)} :
    @SimpleGraph.degree _ G₁ u inst₁ = @SimpleGraph.degree _ G₂ u inst₂ := by
  subst h
  rw [← @SimpleGraph.card_neighborFinset_eq_degree _ G₁ u inst₁,
      ← @SimpleGraph.card_neighborFinset_eq_degree _ G₁ u inst₂]
  congr 1
  ext w
  simp [SimpleGraph.mem_neighborFinset]

private lemma degree_eq_of_eq {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)} (h : G₁ = G₂) (u : Fin n)
    [Fintype (G₁.neighborSet u)] [Fintype (G₂.neighborSet u)] :
    @SimpleGraph.degree _ G₁ u _ = @SimpleGraph.degree _ G₂ u _ := by
  subst h
  rw [← G₁.card_neighborFinset_eq_degree, ← G₁.card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp [SimpleGraph.mem_neighborFinset]

private lemma neighborFinset_eq_of_eq {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)} (h : G₁ = G₂) (u : Fin n)
    [Fintype (G₁.neighborSet u)] [Fintype (G₂.neighborSet u)] :
    @SimpleGraph.neighborFinset _ G₁ u _ = @SimpleGraph.neighborFinset _ G₂ u _ := by
  subst h
  ext w
  simp [SimpleGraph.mem_neighborFinset]

private lemma map_cast_eq {n k₁ k₂ : ℕ} (T : (k : ℕ) → SimpleGraph (Fin k))
    (h : k₁ = k₂) (f : Fin k₂ ↪ Fin n) :
    (T k₁).map ((Equiv.cast (congrArg Fin h)).toEmbedding.trans f) = (T k₂).map f := by
  subst h
  ext u v
  simp [SimpleGraph.map_adj]

/-- Sequential deterministic packing of the r = n / M largest trees into H1 using single-tree
core embedding H2 and Hall matching, keeping max degree of P2 at most (K + 3) * r. -/
private lemma pack_near_spanning {n M K r : ℕ} {p₁ δ β c : ℝ}
    (T : (k : ℕ) → SimpleGraph (Fin k))
    (hr_eq : r = n / M) (hr_pos : 0 < r) (hM16 : 16 ≤ M) (h16M : 16 * M ≤ n)
    (hp_lo : (49 / 64 : ℝ) ≤ p₁) (hp_hi : p₁ ≤ 1)
    (hK_pos : 1 ≤ K) (hK_beta : 2 ≤ β * (K : ℝ))
    (hT : ∀ k ∈ Finset.Ioc (n - r) n,
      (T k).IsTree ∧ ((T k).maxDegree : ℝ) ≤ c * n / Real.log n)
    (hlog_cap : c * (n : ℝ) / Real.log (n : ℝ) ≤ (r : ℝ))
    (H₁ : SimpleGraph (Fin n))
    (hH₁_deg : ∀ u : Fin n, |(H₁.degree u : ℝ) - p₁ * n| ≤ (δ / 2) * n)
    (hH₁_cod : ∀ u v : Fin n, u ≠ v →
      |((H₁.neighborFinset u ∩ H₁.neighborFinset v).card : ℝ) - p₁ ^ 2 * n| ≤ (δ / 2) * n)
    (hdeg_budget : ((K + 3) * r : ℝ) ≤ (δ / 4) * n)
    (hcore : ∀ (G : SimpleGraph (Fin n)) (p : ℝ),
      (49 / 64 : ℝ) ≤ p → p ≤ 1 →
      (∀ u : Fin n, |(G.degree u : ℝ) - p * n| ≤ δ * n) →
      (∀ u v : Fin n, u ≠ v →
        |((G.neighborFinset u ∩ G.neighborFinset v).card : ℝ) - p ^ 2 * n| ≤ δ * n) →
      ∀ (B : Finset (Fin n)), (B.card : ℝ) ≤ β * n →
      ∀ (k : ℕ), 7 * n / 8 ≤ k → k ≤ n →
      ∀ (T' : SimpleGraph (Fin k)),
      T'.IsTree → ((T'.maxDegree : ℝ) ≤ c * n / Real.log n) →
      ∀ (I : Finset (Fin k)),
      I.card = k / 8 →
      (∀ u ∈ I, ∀ v ∈ I, ¬ T'.Adj u v) →
      (∀ v ∈ I, T'.degree v ≤ 2) →
      ∃ f₀ : {v : Fin k // v ∉ I} ↪ Fin n,
        (∀ x y : {v : Fin k // v ∉ I}, T'.Adj x.1 y.1 → G.Adj (f₀ x) (f₀ y)) ∧
        (∀ x : {v : Fin k // v ∉ I}, f₀ x ∉ B) ∧
        let U : Finset (Fin n) := Finset.univ \ Finset.univ.image f₀
        let A (v : Fin k) : Finset (Fin n) :=
          U.filter fun u => ∀ w : {w : Fin k // w ∉ I}, T'.Adj v w.1 → G.Adj (f₀ w) u
        (∀ v ∈ I, U.card ≤ 2 * (A v).card) ∧
        (∀ u ∈ U, I.card < 2 * (I.filter fun v => u ∈ A v).card)) :
    ∀ j : ℕ, j ≤ r →
      ∃ f : (i : Fin j) → Fin (n - r + 1 + i.1) ↪ Fin n,
        let G (i : Fin j) := (T (n - r + 1 + i.1)).map (f i)
        let P := ⨆ i : Fin j, G i
        (∀ i : Fin j, G i ≤ H₁) ∧
        (∀ i₁ i₂ : Fin j, i₁ ≠ i₂ → Disjoint (G i₁).edgeSet (G i₂).edgeSet) ∧
        (∀ u : Fin n, P.degree u ≤ (K + 1) * r + 2 * j) := by
  classical
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
    intro u
    dsimp only
    have hbot : (⨆ i : Fin 0, (T (n - r + 1 + i.1)).map (Fin.elim0 i : Fin (n - r + 1 + i.1) ↪ Fin n)) =
        (⊥ : SimpleGraph (Fin n)) := by
      ext a b
      simp only [SimpleGraph.iSup_adj, SimpleGraph.bot_adj, iff_false, not_exists]
      intro i; exact Fin.elim0 i
    rw [degree_eq_of_eq hbot u, SimpleGraph.bot_degree]
    exact Nat.zero_le _
  | succ j ih =>
    intro hj
    obtain ⟨f_prev, hsub_prev, hdisj_prev, hdeg_prev⟩ := ih (Nat.le_of_succ_le hj)
    let G_prev (i : Fin j) := (T (n - r + 1 + i.1)).map (f_prev i)
    let P_prev : SimpleGraph (Fin n) := ⨆ i : Fin j, G_prev i
    have hP_le : P_prev ≤ H₁ := iSup_le hsub_prev
    have hP_deg_bd : ∀ u : Fin n, (P_prev.degree u : ℝ) ≤ (δ / 4) * n := by
      intro u
      have h1 : P_prev.degree u ≤ (K + 3) * r := by
        have h2 : P_prev.degree u ≤ (K + 1) * r + 2 * j := hdeg_prev u
        have h3 : (K + 1) * r + 2 * r = (K + 3) * r := by ring
        omega
      have h1R : (P_prev.degree u : ℝ) ≤ ((K + 3) * r : ℝ) := by exact_mod_cast h1
      exact h1R.trans hdeg_budget
    have hGrem_qr := sdiff_quasirandom H₁ P_prev hP_le p₁ (δ / 2) (δ / 4)
      hH₁_deg hH₁_cod hP_deg_bd
    have hGrem_deg : ∀ u : Fin n, |((H₁ \ P_prev).degree u : ℝ) - p₁ * n| ≤ δ * n := by
      intro u
      have h1 := hGrem_qr.1 u
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hδ0 : 0 ≤ δ := by
        have h0 := abs_nonneg ((H₁.degree u : ℝ) - p₁ * n)
        have h2 := hH₁_deg u
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        nlinarith
      nlinarith
    have hGrem_cod : ∀ u v : Fin n, u ≠ v →
        |(((H₁ \ P_prev).neighborFinset u ∩ (H₁ \ P_prev).neighborFinset v).card : ℝ) - p₁ ^ 2 * n| ≤
          δ * n := by
      intro u v huv
      have h1 := hGrem_qr.2 u v huv
      have heq : δ / 2 + 2 * (δ / 4) = δ := by ring
      rwa [heq] at h1
    let B : Finset (Fin n) := Finset.univ.filter fun u : Fin n => K * r ≤ P_prev.degree u
    have hB_card : (B.card : ℝ) ≤ β * n := by
      have hsum_P : (∑ u : Fin n, P_prev.degree u) ≤ 2 * r * n := by
        calc (∑ u : Fin n, P_prev.degree u)
            ≤ ∑ u : Fin n, ∑ i : Fin j, (G_prev i).degree u := by
              refine Finset.sum_le_sum fun u _ => ?_
              exact (degree_iSup_le G_prev u).trans_eq
                (Finset.sum_congr rfl fun i _ => degree_eq_of_eq_any rfl u)
          _ = ∑ i : Fin j, ∑ u : Fin n, (G_prev i).degree u := Finset.sum_comm
          _ ≤ ∑ _i : Fin j, 2 * n := by
              refine Finset.sum_le_sum fun i _ => ?_
              have hr_le_n : r ≤ n := hr_eq ▸ Nat.div_le_self n M
              have hki_mem : n - r + 1 + i.1 ∈ Finset.Ioc (n - r) n :=
                Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
              exact (Finset.sum_congr rfl fun u _ => degree_eq_of_eq_any rfl u).trans_le
                (map_sum_degrees_le (by omega) (T (n - r + 1 + i.1)) (hT _ hki_mem).1 (f_prev i))
          _ = j * (2 * n) := by simp
          _ ≤ r * (2 * n) := Nat.mul_le_mul_right _ (Nat.le_of_succ_le hj)
          _ = 2 * r * n := by ring
      have hB_mul : B.card * (K * r) ≤ 2 * r * n := by
        calc B.card * (K * r)
            = ∑ _u ∈ B, (K * r) := by simp
          _ ≤ ∑ u ∈ B, P_prev.degree u := Finset.sum_le_sum fun u hu => (Finset.mem_filter.mp hu).2
          _ ≤ ∑ u : Fin n, P_prev.degree u := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          _ ≤ 2 * r * n := hsum_P
      have hBK : B.card * K ≤ 2 * n := by
        have h1 : (B.card * K) * r ≤ (2 * n) * r := by linarith
        exact Nat.le_of_mul_le_mul_right h1 hr_pos
      have hBK_R : (B.card : ℝ) * (K : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hBK
      have hK_posR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    have hr_le_n : r ≤ n := hr_eq ▸ Nat.div_le_self n M
    let k_new : ℕ := n - r + 1 + j
    have hk_mem : k_new ∈ Finset.Ioc (n - r) n := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    have hk_lo : 7 * n / 8 ≤ k_new := by
      have hr_le : r ≤ n / 16 := by
        rw [hr_eq]
        exact Nat.div_le_div_left hM16 (by omega)
      omega
    have hk_hi : k_new ≤ n := by omega
    obtain ⟨hTk_tree, hTk_deg⟩ := hT k_new hk_mem
    obtain ⟨I, hI_card, hI_ind, hI_deg⟩ := exists_indep_deg_le_two (T k_new) hTk_tree
    have hGrem_ex : ∃ G_rem : SimpleGraph (Fin n), G_rem = H₁ \ P_prev := ⟨_, rfl⟩
    rcases hGrem_ex with ⟨G_rem, hGrem_eq⟩
    have hGrem_deg' : ∀ u : Fin n, |(G_rem.degree u : ℝ) - p₁ * n| ≤ δ * n := fun u => by
      rw [degree_eq_of_eq hGrem_eq u]; exact hGrem_deg u
    have hGrem_cod' : ∀ u v : Fin n, u ≠ v →
        |((G_rem.neighborFinset u ∩ G_rem.neighborFinset v).card : ℝ) - p₁ ^ 2 * n| ≤ δ * n :=
      fun u v huv => by
        rw [neighborFinset_eq_of_eq hGrem_eq u, neighborFinset_eq_of_eq hGrem_eq v]
        exact hGrem_cod u v huv
    obtain ⟨f₀, hf₀_adj, hf₀_B, hleft, hright⟩ :=
      hcore G_rem p₁ hp_lo hp_hi hGrem_deg' hGrem_cod' B hB_card k_new hk_lo hk_hi
        (T k_new) hTk_tree hTk_deg I hI_card hI_ind hI_deg
    obtain ⟨f_new, hf_new_sub', hf_new_B⟩ :=
      extend_core_emb hk_hi G_rem B (T k_new) I hI_ind hI_deg f₀ hf₀_adj hf₀_B hleft hright
    have hf_new_sub : (T k_new).map f_new ≤ H₁ \ P_prev := hGrem_eq ▸ hf_new_sub'
    let f_next : (i : Fin (j + 1)) → Fin (n - r + 1 + i.1) ↪ Fin n := fun i =>
      if hi : i.1 < j then f_prev ⟨i.1, hi⟩
      else
        have heq : n - r + 1 + i.1 = k_new := by dsimp [k_new]; omega
        (Equiv.cast (congrArg Fin heq)).toEmbedding.trans f_new
    have hf_next_lt : ∀ (i : Fin (j + 1)) (hi : i.1 < j),
        (T (n - r + 1 + i.1)).map (f_next i) = G_prev ⟨i.1, hi⟩ := by
      intro i hi
      simp only [f_next, dif_pos hi, G_prev]
    have hf_next_last : ∀ (i : Fin (j + 1)) (hi : ¬ i.1 < j),
        (T (n - r + 1 + i.1)).map (f_next i) = (T k_new).map f_new := by
      intro i hi
      have heq : n - r + 1 + i.1 = k_new := by dsimp [k_new]; omega
      simp only [f_next, dif_neg hi]
      exact map_cast_eq T heq f_new
    refine ⟨f_next, ?_, ?_, ?_⟩
    · intro i
      dsimp only
      by_cases hi : i.1 < j
      · rw [hf_next_lt i hi]; exact hsub_prev ⟨i.1, hi⟩
      · rw [hf_next_last i hi]
        exact hf_new_sub.trans (fun _ _ h => h.1)
    · intro i₁ i₂ hne
      change Disjoint ((T (n - r + 1 + i₁.1)).map (f_next i₁)).edgeSet
        ((T (n - r + 1 + i₂.1)).map (f_next i₂)).edgeSet
      by_cases h1 : i₁.1 < j <;> by_cases h2 : i₂.1 < j
      · have hd : Disjoint (G_prev ⟨i₁.1, h1⟩).edgeSet (G_prev ⟨i₂.1, h2⟩).edgeSet :=
          hdisj_prev ⟨i₁.1, h1⟩ ⟨i₂.1, h2⟩ (fun h => hne (Fin.ext (by injection h)))
        exact (congrArg SimpleGraph.edgeSet (hf_next_lt i₁ h1)).symm ▸
          (congrArg SimpleGraph.edgeSet (hf_next_lt i₂ h2)).symm ▸ hd
      · have hd : Disjoint (G_prev ⟨i₁.1, h1⟩).edgeSet ((T k_new).map f_new).edgeSet := by
          rw [Set.disjoint_left]
          intro e he1 he2
          induction e using Sym2.ind with
          | _ u v =>
            have hP : P_prev.Adj u v := SimpleGraph.iSup_adj.mpr ⟨⟨i₁.1, h1⟩, he1⟩
            have hrem : (H₁ \ P_prev).Adj u v := hf_new_sub he2
            exact hrem.2 hP
        exact (congrArg SimpleGraph.edgeSet (hf_next_lt i₁ h1)).symm ▸
          (congrArg SimpleGraph.edgeSet (hf_next_last i₂ h2)).symm ▸ hd
      · have hd : Disjoint ((T k_new).map f_new).edgeSet (G_prev ⟨i₂.1, h2⟩).edgeSet := by
          rw [Set.disjoint_left]
          intro e he1 he2
          induction e using Sym2.ind with
          | _ u v =>
            have hP : P_prev.Adj u v := SimpleGraph.iSup_adj.mpr ⟨⟨i₂.1, h2⟩, he2⟩
            have hrem : (H₁ \ P_prev).Adj u v := hf_new_sub he1
            exact hrem.2 hP
        exact (congrArg SimpleGraph.edgeSet (hf_next_last i₁ h1)).symm ▸
          (congrArg SimpleGraph.edgeSet (hf_next_lt i₂ h2)).symm ▸ hd
      · exact False.elim (hne (Fin.ext (by omega)))
    · intro u
      dsimp only
      have hsup_eq : (⨆ i : Fin (j + 1), (T (n - r + 1 + i.1)).map (f_next i)) =
          P_prev ⊔ (T k_new).map f_new := by
        ext a b
        simp only [SimpleGraph.iSup_adj, SimpleGraph.sup_adj, P_prev]
        constructor
        · rintro ⟨i, hi⟩
          by_cases hlt : i.1 < j
          · rw [hf_next_lt i hlt] at hi
            exact Or.inl ⟨⟨i.1, hlt⟩, hi⟩
          · rw [hf_next_last i hlt] at hi
            exact Or.inr hi
        · rintro (⟨i, hi⟩ | hnew)
          · refine ⟨⟨i.1, by omega⟩, ?_⟩
            rw [hf_next_lt ⟨i.1, by omega⟩ i.2]
            exact hi
          · refine ⟨⟨j, Nat.lt_succ_self j⟩, ?_⟩
            rw [hf_next_last ⟨j, Nat.lt_succ_self j⟩ (Nat.lt_irrefl j)]
            exact hnew
      have hd_le : (⨆ i : Fin (j + 1), (T (n - r + 1 + i.1)).map (f_next i)).degree u ≤
          P_prev.degree u + ((T k_new).map f_new).degree u := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← P_prev.card_neighborFinset_eq_degree,
          ← ((T k_new).map f_new).card_neighborFinset_eq_degree]
        have hsub : (⨆ i : Fin (j + 1), (T (n - r + 1 + i.1)).map (f_next i)).neighborFinset u ⊆
            P_prev.neighborFinset u ∪ ((T k_new).map f_new).neighborFinset u := by
          intro w hw
          rw [SimpleGraph.mem_neighborFinset, hsup_eq, SimpleGraph.sup_adj] at hw
          exact Finset.mem_union.mpr (hw.imp (P_prev.mem_neighborFinset u w).mpr
            (((T k_new).map f_new).mem_neighborFinset u w).mpr)
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      by_cases huB : u ∈ B
      · have h1 : P_prev.degree u ≤ (K + 1) * r + 2 * j := hdeg_prev u
        have h2 : ((T k_new).map f_new).degree u ≤ 2 :=
          (degree_eq_of_eq rfl u).trans_le (hf_new_B u huB)
        omega
      · have h1 : P_prev.degree u < K * r := by
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at huB
          exact huB
        have h2 : ((T k_new).map f_new).degree u ≤ r := by
          have h2a : ((T k_new).map f_new).degree u ≤ (T k_new).maxDegree :=
            (degree_eq_of_eq rfl u).trans_le (map_degree_le_maxDegree (T k_new) f_new u)
          have h2b : ((T k_new).maxDegree : ℝ) ≤ (r : ℝ) := hTk_deg.trans hlog_cap
          have h2c : (T k_new).maxDegree ≤ r := by exact_mod_cast h2b
          exact h2a.trans h2c
        have h3 : K * r + r = (K + 1) * r := by ring
        omega

end Helpers

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R1_H1_R1_H1_R1_H1_R1.H1 := by
  classical
  intro hPack1 hSplit hEmb
  have hCore2 : CoreStep := coreStep_of_split_emb hSplit hEmb
  intro η hη
  obtain ⟨δ, hδ, β, hβ, c₂, hc₂, hCoreN⟩ := hCore2
  let η' : ℝ := min η (min δ (1 / 1000))
  have hη'_pos : 0 < η' := lt_min hη (lt_min hδ (by norm_num))
  have hη'_le_η : η' ≤ η := min_le_left _ _
  have hη'_le_δ : η' ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  let K : ℕ := max 1 ⌈3 / β⌉₊
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK_beta : 2 ≤ β * (K : ℝ) := by
    have h1_nat : ⌈3 / β⌉₊ ≤ K := le_max_right 1 ⌈3 / β⌉₊
    have h1 : (⌈3 / β⌉₊ : ℝ) ≤ (K : ℝ) := by exact_mod_cast h1_nat
    have h2 : 3 / β ≤ (K : ℝ) := (Nat.le_ceil _).trans h1
    have h3 : 3 ≤ (K : ℝ) * β := (div_le_iff₀ hβ).mp h2
    linarith
  let M : ℕ := max 16 ⌈100 * ((K : ℝ) + 4) / η'⌉₊
  have hM16 : 16 ≤ M := le_max_left _ _
  have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hM_bound : 100 * ((K : ℝ) + 4) ≤ η' * (M : ℝ) := by
    have h1_nat : ⌈100 * ((K : ℝ) + 4) / η'⌉₊ ≤ M := le_max_right 16 ⌈100 * ((K : ℝ) + 4) / η'⌉₊
    have h1 : (⌈100 * ((K : ℝ) + 4) / η'⌉₊ : ℝ) ≤ (M : ℝ) := by exact_mod_cast h1_nat
    have h2 : 100 * ((K : ℝ) + 4) / η' ≤ (M : ℝ) := (Nat.le_ceil _).trans h1
    have h3 := (div_le_iff₀ hη'_pos).mp h2
    linarith
  let ε : ℝ := η' / 4
  have hε_pos : 0 < ε := by positivity
  obtain ⟨c₁, hc₁, hPack1N⟩ := hPack1 M hM16 ε hε_pos
  let c : ℝ := min c₁ c₂
  have hc_pos : 0 < c := lt_min hc₁ hc₂
  refine ⟨c, hc_pos, ?_⟩
  let N_log : ℕ := max (16 * M) ⌈Real.exp (2 * (M : ℝ) * c)⌉₊
  filter_upwards [hPack1N, hCoreN, eventually_ge_atTop N_log] with n hPack1n hCoren hn_ge
  intro T hT
  have h16M : 16 * M ≤ n := (le_max_left _ _).trans hn_ge
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  let r : ℕ := n / M
  have hr_pos : 0 < r := by
    have : 16 * M ≤ n := h16M
    have : 16 ≤ n / M := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      linarith
    omega
  have hlog_cap : c * (n : ℝ) / Real.log (n : ℝ) ≤ (r : ℝ) := by
    have hexp_le : Real.exp (2 * (M : ℝ) * c) ≤ (n : ℝ) := by
      have h1 : (⌈Real.exp (2 * (M : ℝ) * c)⌉₊ : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (le_max_right _ _).trans hn_ge
      exact (Nat.le_ceil _).trans h1
    have hlog_ge : 2 * (M : ℝ) * c ≤ Real.log (n : ℝ) := by
      calc 2 * (M : ℝ) * c = Real.log (Real.exp (2 * (M : ℝ) * c)) := (Real.log_exp _).symm
        _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos _) hexp_le
    have hdiv_r : (n : ℝ) ≤ 2 * (M : ℝ) * (r : ℝ) := by
      have h1 : n < M * r + M := by
        have := Nat.div_add_mod n M
        have := Nat.mod_lt n (show 0 < M by omega)
        dsimp [r]
        omega
      have h2 : M ≤ M * r := Nat.le_mul_of_pos_right M hr_pos
      have h3 : n ≤ 2 * M * r := by linarith
      exact_mod_cast h3
    rw [div_le_iff₀ hlog_pos]
    have hstep1 : c * (n : ℝ) ≤ c * (2 * (M : ℝ) * (r : ℝ)) :=
      mul_le_mul_of_nonneg_left hdiv_r hc_pos.le
    have hstep2 : (r : ℝ) * (2 * (M : ℝ) * c) ≤ (r : ℝ) * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_ge (Nat.cast_nonneg r)
    linarith
  have hT_sub1 : ∀ k ∈ Finset.Ioc (7 * n / 8) (n - r),
      (T k).IsTree ∧ ((T k).maxDegree : ℝ) ≤ c₁ * n / Real.log n := by
    intro k hk
    have hk_mem := Finset.mem_Ioc.mp hk
    have hk_all : k ∈ Finset.Ioc (7 * n / 8) n := Finset.mem_Ioc.mpr ⟨hk_mem.1, by omega⟩
    refine ⟨(hT k hk_all).1, (hT k hk_all).2.trans ?_⟩
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) hn_posR.le) hlog_pos.le
  obtain ⟨f₁, hf₁_disj, hf₁_deg, hf₁_cod⟩ := hPack1n T hT_sub1
  let G₁ (k : Finset.Ioc (7 * n / 8) (n - r)) := (T k.1).map (f₁ k)
  have hH₁_ex : ∃ H₁ : SimpleGraph (Fin n),
      H₁ = (⨆ k : Finset.Ioc (7 * n / 8) (n - r), G₁ k)ᶜ := ⟨_, rfl⟩
  rcases hH₁_ex with ⟨H₁, hH₁_eq⟩
  let p₁ : ℝ := 49 / 64 + 2 / (M : ℝ) - 1 / (M : ℝ) ^ 2
  have hH₁_deg : ∀ u : Fin n, |(H₁.degree u : ℝ) - p₁ * n| ≤ ε * n := by
    intro u
    rw [degree_eq_of_eq hH₁_eq u]
    exact hf₁_deg u
  have hH₁_cod : ∀ u v : Fin n, u ≠ v →
      |((H₁.neighborFinset u ∩ H₁.neighborFinset v).card : ℝ) - p₁ ^ 2 * n| ≤ ε * n := by
    intro u v huv
    rw [neighborFinset_eq_of_eq hH₁_eq u, neighborFinset_eq_of_eq hH₁_eq v]
    exact hf₁_cod u v huv
  have hp₁_lo : (49 / 64 : ℝ) ≤ p₁ := by
    have h1 : 1 / (M : ℝ) ^ 2 ≤ 2 / (M : ℝ) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hM_posR) hM_posR]
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
      nlinarith
    dsimp [p₁]
    linarith
  have hp₁_hi : p₁ ≤ 1 := by
    have h1 : 2 / (M : ℝ) ≤ 2 / 16 := by
      rw [div_le_div_iff₀ hM_posR (by norm_num)]
      have hM16R : (16 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM16
      linarith
    have h2 : 0 ≤ 1 / (M : ℝ) ^ 2 := by positivity
    dsimp [p₁]
    linarith
  have hT_sub2 : ∀ k ∈ Finset.Ioc (n - r) n,
      (T k).IsTree ∧ ((T k).maxDegree : ℝ) ≤ c * n / Real.log n := by
    intro k hk
    have hk_mem := Finset.mem_Ioc.mp hk
    have hr_le : r ≤ n / 16 := Nat.div_le_div_left hM16 (by omega)
    exact hT k (Finset.mem_Ioc.mpr ⟨by omega, hk_mem.2⟩)
  have hr_le_div : (r : ℝ) ≤ (n : ℝ) / (M : ℝ) := by
    rw [le_div_iff₀ hM_posR]
    exact_mod_cast Nat.div_mul_le_self n M
  have hK3r_le : ((K + 3) * r : ℝ) ≤ (η' / 100) * (n : ℝ) := by
    have h1 : ((K + 3) * r : ℝ) ≤ ((K : ℝ) + 4) * ((n : ℝ) / (M : ℝ)) := by
      have hK34 : (K : ℝ) + 3 ≤ (K : ℝ) + 4 := by linarith
      have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      have hstep := mul_le_mul hK34 hr_le_div hr0 (by positivity)
      linarith
    have h2 : ((K : ℝ) + 4) / (M : ℝ) ≤ η' / 100 := by
      rw [div_le_div_iff₀ hM_posR (by norm_num)]
      linarith
    calc ((K + 3) * r : ℝ)
        ≤ ((K : ℝ) + 4) * ((n : ℝ) / (M : ℝ)) := h1
      _ = (((K : ℝ) + 4) / (M : ℝ)) * (n : ℝ) := by ring
      _ ≤ (η' / 100) * (n : ℝ) := mul_le_mul_of_nonneg_right h2 hn_posR.le
  have hH₁_deg_half : ∀ u : Fin n, |(H₁.degree u : ℝ) - p₁ * n| ≤ (δ / 2) * n := by
    intro u
    exact (hH₁_deg u).trans (mul_le_mul_of_nonneg_right (by dsimp only [ε]; linarith) hn_posR.le)
  have hH₁_cod_half : ∀ u v : Fin n, u ≠ v →
      |((H₁.neighborFinset u ∩ H₁.neighborFinset v).card : ℝ) - p₁ ^ 2 * n| ≤ (δ / 2) * n := by
    intro u v huv
    exact (hH₁_cod u v huv).trans (mul_le_mul_of_nonneg_right (by dsimp only [ε]; linarith) hn_posR.le)
  have hcore_c : ∀ (G : SimpleGraph (Fin n)) (p : ℝ),
      (49 / 64 : ℝ) ≤ p → p ≤ 1 →
      (∀ u : Fin n, |(G.degree u : ℝ) - p * n| ≤ δ * n) →
      (∀ u v : Fin n, u ≠ v →
        |((G.neighborFinset u ∩ G.neighborFinset v).card : ℝ) - p ^ 2 * n| ≤ δ * n) →
      ∀ (B : Finset (Fin n)), (B.card : ℝ) ≤ β * n →
      ∀ (k : ℕ), 7 * n / 8 ≤ k → k ≤ n →
      ∀ (T' : SimpleGraph (Fin k)),
      T'.IsTree → ((T'.maxDegree : ℝ) ≤ c * n / Real.log n) →
      ∀ (I : Finset (Fin k)),
      I.card = k / 8 →
      (∀ u ∈ I, ∀ v ∈ I, ¬ T'.Adj u v) →
      (∀ v ∈ I, T'.degree v ≤ 2) →
      ∃ f₀ : {v : Fin k // v ∉ I} ↪ Fin n,
        (∀ x y : {v : Fin k // v ∉ I}, T'.Adj x.1 y.1 → G.Adj (f₀ x) (f₀ y)) ∧
        (∀ x : {v : Fin k // v ∉ I}, f₀ x ∉ B) ∧
        let U : Finset (Fin n) := Finset.univ \ Finset.univ.image f₀
        let A (v : Fin k) : Finset (Fin n) :=
          U.filter fun u => ∀ w : {w : Fin k // w ∉ I}, T'.Adj v w.1 → G.Adj (f₀ w) u
        (∀ v ∈ I, U.card ≤ 2 * (A v).card) ∧
        (∀ u ∈ U, I.card < 2 * (I.filter fun v => u ∈ A v).card) := by
    intro G p hp0 hp1 hd hcB B hB k hklo hkhi T' hT' hdegT' I hIc hIi hId
    apply hCoren G p hp0 hp1 hd hcB B hB k hklo hkhi T' hT' _ I hIc hIi hId
    exact hdegT'.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) hn_posR.le) hlog_pos.le)
  obtain ⟨f₂, hf₂_sub, hf₂_disj, hf₂_deg⟩ :=
    pack_near_spanning T rfl hr_pos hM16 h16M hp₁_lo hp₁_hi hK1 hK_beta hT_sub2 hlog_cap
      H₁ hH₁_deg_half hH₁_cod_half
      (hK3r_le.trans (mul_le_mul_of_nonneg_right (by linarith) hn_posR.le)) hcore_c r le_rfl
  let G₂ (i : Fin r) := (T (n - r + 1 + i.1)).map (f₂ i)
  let P₂ : SimpleGraph (Fin n) := ⨆ i : Fin r, G₂ i
  have hP₂_le_H₁ : P₂ ≤ H₁ := iSup_le hf₂_sub
  have hP₂_deg : ∀ u : Fin n, (P₂.degree u : ℝ) ≤ (η' / 100) * n := by
    intro u
    have h1 : P₂.degree u ≤ (K + 3) * r := by
      have h2 : P₂.degree u ≤ (K + 1) * r + 2 * r := hf₂_deg u
      have h3 : (K + 1) * r + 2 * r = (K + 3) * r := by ring
      omega
    have h1R : (P₂.degree u : ℝ) ≤ ((K + 3) * r : ℝ) := by exact_mod_cast h1
    exact h1R.trans hK3r_le
  let f : (k : Finset.Ioc (7 * n / 8) n) → Fin k.1 ↪ Fin n := fun k =>
    if hk : k.1 ≤ n - r then
      f₁ ⟨k.1, Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp k.2).1, hk⟩⟩
    else
      have hlt : k.1 - (n - r + 1) < r := by
        have hk2 := (Finset.mem_Ioc.mp k.2).2
        omega
      have heq : k.1 = n - r + 1 + (k.1 - (n - r + 1)) := by omega
      (Equiv.cast (congrArg Fin heq)).toEmbedding.trans (f₂ ⟨k.1 - (n - r + 1), hlt⟩)
  have hf_le : ∀ (k : Finset.Ioc (7 * n / 8) n) (hk : k.1 ≤ n - r),
      (T k.1).map (f k) = G₁ ⟨k.1, Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp k.2).1, hk⟩⟩ := by
    intro k hk
    simp only [f, dif_pos hk, G₁]
  have hf_gt : ∀ (k : Finset.Ioc (7 * n / 8) n) (hk : ¬ k.1 ≤ n - r),
      ∃ (hlt : k.1 - (n - r + 1) < r),
        (T k.1).map (f k) = G₂ ⟨k.1 - (n - r + 1), hlt⟩ := by
    intro k hk
    have hlt : k.1 - (n - r + 1) < r := by
      have hk2 := (Finset.mem_Ioc.mp k.2).2
      omega
    have heq : k.1 = n - r + 1 + (k.1 - (n - r + 1)) := by omega
    refine ⟨hlt, ?_⟩
    simp only [f, dif_neg hk, G₂]
    exact map_cast_eq T heq (f₂ ⟨k.1 - (n - r + 1), hlt⟩)
  have hH0_eq : (⨆ k : Finset.Ioc (7 * n / 8) n, (T k.1).map (f k))ᶜ = H₁ \ P₂ := by
    ext u v
    rw [hH₁_eq]
    simp only [SimpleGraph.compl_adj, SimpleGraph.sdiff_adj, SimpleGraph.iSup_adj, P₂,
      not_exists]
    constructor
    · rintro ⟨hne, hall⟩
      refine ⟨⟨hne, ?_⟩, ?_⟩
      · intro k hk
        have hk_big : k.1 ∈ Finset.Ioc (7 * n / 8) n :=
          Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp k.2).1, (Finset.mem_Ioc.mp k.2).2.trans (Nat.sub_le _ _)⟩
        have h1 := hall ⟨k.1, hk_big⟩
        rw [hf_le ⟨k.1, hk_big⟩ (Finset.mem_Ioc.mp k.2).2] at h1
        exact h1 hk
      · intro i hi
        have hr_le : r ≤ n / 16 := Nat.div_le_div_left hM16 (by omega)
        have hki_mem : n - r + 1 + i.1 ∈ Finset.Ioc (7 * n / 8) n :=
          Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
        have hnotle : ¬ (n - r + 1 + i.1 ≤ n - r) := by omega
        obtain ⟨hlt, heqG⟩ := hf_gt ⟨n - r + 1 + i.1, hki_mem⟩ hnotle
        have h1 := hall ⟨n - r + 1 + i.1, hki_mem⟩
        rw [heqG] at h1
        have hidx : (⟨n - r + 1 + i.1 - (n - r + 1), hlt⟩ : Fin r) = i :=
          Fin.ext (by dsimp only; omega)
        rw [hidx] at h1
        exact h1 hi
    · rintro ⟨⟨hne, hnot1⟩, hnot2⟩
      refine ⟨hne, fun k hk => ?_⟩
      by_cases hkle : k.1 ≤ n - r
      · rw [hf_le k hkle] at hk
        exact hnot1 ⟨k.1, Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp k.2).1, hkle⟩⟩ hk
      · obtain ⟨hlt, heqG⟩ := hf_gt k hkle
        rw [heqG] at hk
        exact hnot2 ⟨k.1 - (n - r + 1), hlt⟩ hk
  have hH0_qr := sdiff_quasirandom H₁ P₂ hP₂_le_H₁ p₁ ε (η' / 100) hH₁_deg hH₁_cod hP₂_deg
  have hp₁_diff : p₁ - (49 / 64 : ℝ) ≤ η' / 50 := by
    have h1 : 2 / (M : ℝ) ≤ η' / 50 := by
      rw [div_le_div_iff₀ hM_posR (by norm_num)]
      have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      linarith
    have h2 : 0 ≤ 1 / (M : ℝ) ^ 2 := by positivity
    dsimp [p₁]
    linarith
  have hp₁_sq_diff : p₁ ^ 2 - (49 / 64 : ℝ) ^ 2 ≤ η' / 25 := by
    have hfac : p₁ ^ 2 - (49 / 64 : ℝ) ^ 2 = (p₁ - 49 / 64) * (p₁ + 49 / 64) := by ring
    rw [hfac]
    have hnonneg : 0 ≤ p₁ - 49 / 64 := by linarith
    nlinarith
  refine ⟨f, ?_, ?_, ?_⟩
  · intro k l hkl
    change Disjoint ((T k.1).map (f k)).edgeSet ((T l.1).map (f l)).edgeSet
    by_cases hk : k.1 ≤ n - r <;> by_cases hl : l.1 ≤ n - r
    · rw [hf_le k hk, hf_le l hl]
      exact hf₁_disj ⟨k.1, Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp k.2).1, hk⟩⟩
        ⟨l.1, Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp l.2).1, hl⟩⟩ hkl
    · obtain ⟨hlt, heqG⟩ := hf_gt l hl
      rw [hf_le k hk, heqG, Set.disjoint_left]
      intro e he1 he2
      induction e using Sym2.ind with
      | _ u v =>
        have hH1 : H₁.Adj u v := hf₂_sub ⟨l.1 - (n - r + 1), hlt⟩ he2
        rw [hH₁_eq] at hH1
        have hnot := (SimpleGraph.compl_adj _ _ _).mp hH1 |>.2
        exact hnot (SimpleGraph.iSup_adj.mpr
          ⟨⟨k.1, Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp k.2).1, hk⟩⟩, he1⟩)
    · exfalso; omega
    · obtain ⟨hlt1, heq1⟩ := hf_gt k hk
      obtain ⟨hlt2, heq2⟩ := hf_gt l hl
      have hdisj_G₂ : Disjoint (G₂ ⟨k.1 - (n - r + 1), hlt1⟩).edgeSet
          (G₂ ⟨l.1 - (n - r + 1), hlt2⟩).edgeSet :=
        hf₂_disj ⟨k.1 - (n - r + 1), hlt1⟩ ⟨l.1 - (n - r + 1), hlt2⟩
          (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
      exact (congrArg SimpleGraph.edgeSet heq1).symm ▸
        (congrArg SimpleGraph.edgeSet heq2).symm ▸ hdisj_G₂
  · intro u
    rw [degree_eq_of_eq hH0_eq u]
    have h1 := abs_le.mp (hH0_qr.1 u)
    dsimp only [ε] at h1
    have h2 : 0 ≤ (p₁ - 49 / 64) * (n : ℝ) := mul_nonneg (by linarith) hn_posR.le
    have h3 : (p₁ - 49 / 64) * (n : ℝ) ≤ (η' / 50) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hp₁_diff hn_posR.le
    have h4 : η' * (n : ℝ) ≤ η * (n : ℝ) := mul_le_mul_of_nonneg_right hη'_le_η hn_posR.le
    rw [abs_le]
    constructor <;> linarith
  · intro u v huv
    rw [neighborFinset_eq_of_eq hH0_eq u, neighborFinset_eq_of_eq hH0_eq v]
    have h1 := abs_le.mp (hH0_qr.2 u v huv)
    dsimp only [ε] at h1
    have h2 : 0 ≤ (p₁ ^ 2 - (49 / 64 : ℝ) ^ 2) * (n : ℝ) := by
      have : 0 ≤ p₁ ^ 2 - (49 / 64 : ℝ) ^ 2 := by nlinarith
      exact mul_nonneg this hn_posR.le
    have h3 : (p₁ ^ 2 - (49 / 64 : ℝ) ^ 2) * (n : ℝ) ≤ (η' / 25) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hp₁_sq_diff hn_posR.le
    have h4 : η' * (n : ℝ) ≤ η * (n : ℝ) := mul_le_mul_of_nonneg_right hη'_le_η hn_posR.le
    rw [abs_le]
    constructor <;> linarith

end OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R1_H1_R1_H1_R1_H1_R1_H1_R1
