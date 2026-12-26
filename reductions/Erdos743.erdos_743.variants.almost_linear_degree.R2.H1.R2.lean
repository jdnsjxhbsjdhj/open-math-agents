import OMAReductions.R_Erdos743_erdos_743_variants_almost_linear_degree_R2

-- Credit: @bigdegenenergy

/-!
End-to-end sub-reduction of the leaf-rich tree packing theorem `R2.H1`
(Allen, Böttcher, Clemens, Hladký, Piguet and Taraz, Theorem 5) into four
orthogonal components:
1. `H1`: Stripped almost-perfect core packing into `K_n` tracking only raw
   uncovered host sets `U_k = univ \ image (f k)` and `H = (⨆ k, G k)ᶜ`,
   with fixed `μ = 10^-7` and no `A_k`, `D`, `b`, `M`, `t`, `d`, or `J`.
2. `H2`: Finite-space independent random subsampling of `A_k ⊆ U_k` with
   probabilities `q_k` via Hoeffding concentration and union bound.
3. `H3`: Random orientation concentration on an undirected graph `G`
   via Hoeffding concentration and union bound.
4. `H4`: Colored leaf matching (`MatchLeaves`) into a balanced oriented
   leftover graph.

This reduction proves inline:
- uniform leaf-rich family extraction and deterministic leaf pruning to exact
  total omitted leaf count `⌊p * n^2 / 2⌋₊` with every core a tree and every
  pruned tree of order at most `n / 2`;
- exact leftover edge accounting `H.edgeFinset.card = ∑ u, a u`;
- prescribed out-degree repair via directed 2-path reversals with bounded
  per-vertex edit count and stability of all local estimates;
- deterministic packing completion from leaf assignments;
- calibration of all concentration and reversal-reserve parameters.
-/

namespace OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R2_H1_R2

open Filter Finset SimpleGraph Real
open scoped Classical

/-- Stripped core packing into `K_n` tracking only raw uncovered host sets
`U_k = univ \ image (f k)`, without destination sets `A_k`, orientations `D`,
or external weight-cap parameter `d`. -/
def H1 : Prop :=
  let μ : ℝ := 1 / 10000000
  ∀ q > (0 : ℝ), ∃ p ∈ Set.Ioo 0 (min q ((1 : ℝ) / 1000000000000000)),
  ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
  let S := Set.Icc 2 n
  let V := Fin n
  let m := p * n / 2
  let ε := p ^ 5 * μ ^ 2 / 10000
  ∀ (T : (k : ℕ) → SimpleGraph (Fin k))
    (C : (k : S) → Set (Fin k)) (par : (k : S) → {v : Fin k // v ∉ C k} → C k),
  (∀ k ∈ Set.Icc 2 n, (T k).IsTree ∧ ((T k).maxDegree : ℝ) ≤ c * n / Real.log n) →
  (∀ k x, (T (k : S)).Adj x.val (par k x).val ∧ ∀ y, (T (k : S)).Adj x.val y → y = (par k x).val) →
  (∀ k, ((T (k : S)).induce (C k)).IsTree) →
  (∀ k : S, (Nat.card {v : Fin k // v ∉ C k} : ℝ) ≤ p * n / μ) →
  (∀ k : S, 0 < Nat.card {v : Fin k // v ∉ C k} → (k : ℕ) ≤ n / 2) →
  (∑ k : S, Nat.card {v : Fin k // v ∉ C k}) = ⌊p * (n : ℝ) ^ 2 / 2⌋₊ →
  ∃ (f : (k : S) → C k ↪ V) (H : SimpleGraph V),
  let G (k : S) := ((T k).induce (C k)).map (f k)
  let w (u : V) (k : S) := Nat.card {x : {v : Fin k // v ∉ C k} // f k (par k x) = u}
  let a u := ∑ k, w u k
  let N u := H.neighborFinset u
  let U (k : S) := (univ : Finset V) \ univ.image (f k)
  let α (k : S) : ℝ := ((U k).card : ℝ) / (n : ℝ)
  H = (⨆ k : S, G k)ᶜ ∧
  (∀ k l : S, k.val < l.val → Disjoint (G k).edgeSet (G l).edgeSet) ∧
  (∀ u, |((H.degree u : ℝ) / 2) - (a u : ℝ)| ≤ ε * n) ∧
  (∀ x y, x ≠ y → p ^ 2 * n / 2 ≤ ((N x ∩ N y).card : ℝ)) ∧
  (∀ u, |((H.degree u : ℝ) / 2) - m| ≤ (p / 2) * m) ∧
  (∀ u v, u ≠ v → ((N u ∩ N v).card : ℝ) ≤ 2 * p ^ 2 * n) ∧
  (∀ u k, 0 < w u k → |((N u ∩ U k).card : ℝ) / 2 - α k * m| ≤ (p / 4) * (α k * m)) ∧
  (∀ u k l, k ≠ l → 0 < w u k → 0 < w u l →
    |((N u ∩ (U k ∩ U l)).card : ℝ) / 2 - α k * α l * m| ≤ (p / 4) * (α k * α l * m)) ∧
  (∀ u, ∀ y ∈ N u, |(∑ k, if y ∈ U k then (w u k : ℝ) / α k else 0) - m| ≤ (p / 2) * m) ∧
  (∀ k, ∀ y ∈ U k, (∑ u, if u ∈ N y then (w u k : ℝ) else 0) ≤ 10 * p ^ 2 * n / μ)

/-- Finite-space independent random subsampling of `A k ⊆ U k` with probabilities `q k`,
concentrating single/pair set intersections and weighted row sums simultaneously. -/
def H2 : Prop :=
  ∀ (n : ℕ) (K : Type) [Fintype K] [DecidableEq K]
    (N : Fin n → Finset (Fin n)) (U : K → Finset (Fin n))
    (w : Fin n → K → ℕ) (q : K → ℝ) (S2 t₁ t₂ t₃ : ℝ),
    0 < n → 0 < S2 → 0 ≤ t₁ → 0 ≤ t₂ → 0 ≤ t₃ →
    (∀ k, 0 ≤ q k ∧ q k ≤ 1) →
    (∀ u, (∑ k, (w u k : ℝ) ^ 2) ≤ S2) →
    ((n * Fintype.card K : ℕ) : ℝ) * 2 * Real.exp (-2 * t₁ ^ 2 / (n : ℝ)) +
      ((n * Fintype.card K * Fintype.card K : ℕ) : ℝ) * 2 * Real.exp (-2 * t₂ ^ 2 / (n : ℝ)) +
      ((n * n : ℕ) : ℝ) * 2 * Real.exp (-2 * t₃ ^ 2 / S2) < 1 →
    ∃ A : K → Finset (Fin n),
      (∀ k, A k ⊆ U k) ∧
      (∀ u k, |((N u ∩ A k).card : ℝ) - q k * ((N u ∩ U k).card : ℝ)| < t₁) ∧
      (∀ u k l, k ≠ l →
        |((N u ∩ (A k ∩ A l)).card : ℝ) - q k * q l * ((N u ∩ (U k ∩ U l)).card : ℝ)| < t₂) ∧
      (∀ u y, |(∑ k, if y ∈ A k then (w u k : ℝ) else 0) -
        (∑ k, if y ∈ U k then q k * (w u k : ℝ) else 0)| < t₃)

/-- Random orientation concentration on an undirected graph `G`. -/
def H3 : Prop :=
  ∀ (n : ℕ) (I : Type) [Fintype I] (G : SimpleGraph (Fin n)) (L : I → Finset (Fin n)) (t : ℝ),
    0 ≤ t → ((n * Fintype.card I + n * n : ℕ) : ℝ) * 2 * Real.exp (-t ^ 2 / ((n : ℝ) / 2)) < 1 →
    ∃ D : Fin n → Finset (Fin n),
      (∀ u v, v ∈ D u → u ∉ D v) ∧
      (∀ u v, (v ∈ D u ∨ u ∈ D v) ↔ G.Adj u v) ∧
      (∀ u i, |((D u ∩ L i).card : ℝ) - ((G.neighborFinset u ∩ L i).card : ℝ) / 2| < t) ∧
      ∀ x y, x ≠ y → |((univ.filter fun z => z ∈ D x ∧ y ∈ D z).card : ℝ) -
        ((G.neighborFinset x ∩ G.neighborFinset y).card : ℝ) / 4| < t

/-- Colored leaf matching (`MatchLeaves`) into a balanced oriented leftover graph. -/
def H4 : Prop :=
  ∀ μ : ℝ, 0 < μ → μ ≤ 1 → ∃ q > (0 : ℝ), ∀ p ∈ Set.Ioo 0 q,
  ∃ d > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
  let S := Set.Icc 2 n
  ∀ (C : (k : S) → Set (Fin k)) (host : (k : S) → {v : Fin k // v ∉ C k} → Fin n)
    (D : Fin n → Finset (Fin n)) (A : S → Finset (Fin n)),
    let w (u : Fin n) (k : S) := Nat.card {x : {v : Fin k // v ∉ C k} // host k x = u}
    (let m := p * n / 2
     let near (x y : ℝ) := |x - y| ≤ p * y
     (∀ u, ∑ k, w u k = (D u).card) ∧
     (∀ u, near (D u).card m) ∧
     (∀ u k, (w u k : ℝ) ≤ d * n / Real.log n) ∧
     (∀ u k, 0 < w u k → near ((D u ∩ A k).card) (μ * m)) ∧
     (∀ u, ∀ y ∈ D u, near (∑ k, if y ∈ A k then (w u k : ℝ) else 0) (μ * m)) ∧
     (∀ u k l, k ≠ l → 0 < w u k → 0 < w u l →
       near ((D u ∩ A k ∩ A l).card) (μ ^ 2 * m)) ∧
     (∀ u v, u ≠ v → ((D u ∩ D v).card : ℝ) ≤ 2 * p ^ 2 * n) ∧
     (∀ k, (∑ u, (w u k : ℝ)) ≤ p * n / μ) ∧
     (∀ k, ∀ y ∈ A k, (∑ u, if y ∈ D u then (w u k : ℝ) else 0) ≤ 10 * p ^ 2 * n / μ)) →
    ∃ g : (k : S) → {v : Fin k // v ∉ C k} ↪ Fin n,
      (∀ k x, g k x ∈ D (host k x) ∩ A k) ∧
      ∀ k l x y, host k x = host l y → g k x = g l y → k = l

section Pruning

private lemma select_uniform_family (n : ℕ) (T : (k : ℕ) → SimpleGraph (Fin k))
    (J : Finset ℕ) (medium : J ⊆ Icc ((n + 3) / 4) (n / 2))
    (mass : n ^ 2 ≤ 4000000 * ∑ k ∈ J, (univ.filter fun x => (T k).degree x = 1).card) :
    ∃ B ⊆ J, B.card = n / 8000000 ∧
      ∀ k ∈ B, n / 8000000 ≤ (univ.filter fun x => (T k).degree x = 1).card := by
  let r := n / 8000000
  let leaves k := univ.filter fun x => (T k).degree x = 1
  let rich := J.filter fun k => r ≤ (leaves k).card
  by_cases h : n = 0
  · subst h
    exact ⟨∅, empty_subset _, by simp, by simp⟩
  have hJ : J.card ≤ n := by
    have hsize := card_le_card medium
    rw [Nat.card_Icc] at hsize
    omega
  have cap (k) (hk : k ∈ J) : (leaves k).card ≤ n :=
    (card_filter_le ..).trans ((card_univ.trans (Fintype.card_fin k)).le.trans (by
      have := (mem_Icc.mp (medium hk)).2
      omega))
  have enough : r ≤ rich.card := by
    by_contra! few
    have estimate (k) (hk : k ∈ J) :
        (leaves k).card ≤ r + (if r ≤ (leaves k).card then n else 0) := by
      split <;> first | exact (cap k hk).trans (Nat.le_add_left ..) | omega
    have upper := sum_le_sum estimate
    simp only [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, ← sum_filter] at upper
    change ∑ k ∈ J, (leaves k).card ≤ J.card * r + rich.card * n at upper
    change n ^ 2 ≤ 4000000 * ∑ k ∈ J, (leaves k).card at mass
    have hp : 8000000 * r ≤ n := by dsimp only [r]; omega
    have hq : 8000000 * rich.card < n := by omega
    have pos : 0 < n := by omega
    have e1 := Nat.mul_le_mul_right n hp
    have e2 := Nat.mul_lt_mul_of_pos_right hq pos
    have u := upper.trans (Nat.add_le_add_right (Nat.mul_le_mul_right r hJ) _)
    nlinarith only [mass, u, e1, e2]
  obtain ⟨B, sub, count⟩ := exists_subset_card_eq enough
  exact ⟨B, sub.trans (filter_subset ..), count, fun k hk => (mem_filter.mp (sub hk)).2⟩

private lemma adj_degree_one_ne {k : ℕ} {G : SimpleGraph (Fin k)} (hk : 3 ≤ k) (hG : G.IsTree)
    {x y : Fin k} (hx : G.degree x = 1) (hadj : G.Adj x y) : G.degree y ≠ 1 := by
  intro hy
  have uniq {u v : Fin k} (hu : G.degree u = 1) (huv : G.Adj u v) :
      ∀ w : Fin k, G.Adj u w → w = v := by
    obtain ⟨z, _, hz⟩ := degree_eq_one_iff_existsUnique_adj.mp hu
    exact fun w huw => (hz w huw).trans (hz v huv).symm
  have stay {u v : Fin k} (p : G.Walk u v) : u = x ∨ u = y → v = x ∨ v = y := by
    induction p with
    | nil => exact id
    | @cons u w v huw _ ih =>
      intro hu
      apply ih
      rcases hu with rfl | rfl
      · exact Or.inr (uniq hx hadj w huw)
      · exact Or.inl (uniq hy hadj.symm w huw)
  have all : (univ : Finset (Fin k)) ⊆ {x, y} := by
    intro w _
    obtain ⟨p⟩ := hG.connected.preconnected x w
    simpa only [mem_insert, mem_singleton] using stay p (Or.inl rfl)
  have hc := (Finset.card_le_card all).trans (Finset.card_le_two)
  simp only [Finset.card_univ, Fintype.card_fin] at hc
  omega

private lemma path_internal_degree_ge_two {k : ℕ} {G : SimpleGraph (Fin k)} {a b : Fin k}
    (w : G.Walk a b) (hw : w.IsPath) {z : Fin k} (hz : z ∈ w.support)
    (hza : z ≠ a) (hzb : z ≠ b) : 2 ≤ G.degree z := by
  induction w with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hz
    exact absurd hz hza
  | @cons a c b hac p ih =>
    have hcons := (Walk.cons_isPath_iff hac p).mp hw
    have hp : p.IsPath := hcons.1
    have ha_not : a ∉ p.support := hcons.2
    rw [Walk.support_cons, List.mem_cons] at hz
    have hzp : z ∈ p.support := hz.resolve_left hza
    by_cases hzc : z = c
    · subst hzc
      cases p with
      | nil => exact absurd rfl hzb
      | @cons _ d _ hcd p2 =>
        have had : a ≠ d := by
          intro h
          subst h
          exact ha_not (by simp)
        have hsub : ({a, d} : Finset (Fin k)) ⊆ G.neighborFinset z := by
          intro u hu
          simp only [mem_insert, mem_singleton] at hu
          rw [SimpleGraph.mem_neighborFinset]
          rcases hu with rfl | rfl
          · exact hac.symm
          · exact hcd
        calc 2 = ({a, d} : Finset (Fin k)).card := (Finset.card_pair had).symm
          _ ≤ (G.neighborFinset z).card := Finset.card_le_card hsub
          _ = G.degree z := G.card_neighborFinset_eq_degree z
    · exact ih hp hzp hzc hzb

private lemma lift_walk_induce {V : Type*} {G : SimpleGraph V} {C : Set V} :
    ∀ {x y : V} (w : G.Walk x y) (hx : x ∈ C) (hy : y ∈ C),
      (∀ z ∈ w.support, z ∈ C) → Nonempty ((G.induce C).Walk ⟨x, hx⟩ ⟨y, hy⟩)
  | _, _, Walk.nil, hx, _, _ => ⟨Walk.nil⟩
  | _, _, @Walk.cons _ _ _ c _ h p, hx, hy, hw => by
    have hc : c ∈ C := hw c (by simp)
    obtain ⟨p'⟩ := lift_walk_induce p hc hy (fun z hz => hw z (by simp [hz]))
    exact ⟨Walk.cons (show (G.induce C).Adj ⟨_, hx⟩ ⟨c, hc⟩ from h) p'⟩

private lemma prune_leaves_isTree {k : ℕ} {G : SimpleGraph (Fin k)} (hk : 3 ≤ k) (hG : G.IsTree)
    (R : Finset (Fin k)) (hR : ∀ v ∈ R, G.degree v = 1) :
    (G.induce {v : Fin k | v ∉ R}).IsTree := by
  let C : Set (Fin k) := {v : Fin k | v ∉ R}
  have hnonempty : Nonempty C := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hall : ∀ v : Fin k, v ∈ R := by
      intro v
      by_contra hv
      exact h.false ⟨v, hv⟩
    have hdeg1 : ∀ v : Fin k, G.degree v = 1 := fun v => hR v (hall v)
    have hsum : ∑ v : Fin k, G.degree v = k := by simp [hdeg1]
    have h2e := G.sum_degrees_eq_twice_card_edges
    have hedge := hG.card_edgeFinset
    simp only [Fintype.card_fin] at hedge
    omega
  refine ⟨{ preconnected := ?_, nonempty := hnonempty }, hG.isAcyclic.induce C⟩
  intro a b
  obtain ⟨w, hw, _⟩ := hG.existsUnique_path a.1 b.1
  refine lift_walk_induce w a.2 b.2 (fun z hz => ?_)
  by_cases hza : z = a.1
  · exact hza ▸ a.2
  · by_cases hzb : z = b.1
    · exact hzb ▸ b.2
    · have hdeg2 := path_internal_degree_ge_two w hw hz hza hzb
      intro hzR
      have := hR z hzR
      omega

private lemma induce_univ_isTree {k : ℕ} {G : SimpleGraph (Fin k)} (hG : G.IsTree) :
    (G.induce (Set.univ : Set (Fin k))).IsTree := by
  have hne : Nonempty (Set.univ : Set (Fin k)) := by
    obtain ⟨v⟩ := hG.connected.nonempty
    exact ⟨⟨v, Set.mem_univ v⟩⟩
  refine ⟨{ preconnected := fun a b => ?_, nonempty := hne }, hG.isAcyclic.induce Set.univ⟩
  obtain ⟨w⟩ := hG.connected.preconnected a.1 b.1
  exact lift_walk_induce w a.2 b.2 (fun _ _ => Set.mem_univ _)

private lemma prune_from_leaf_mass (p : ℝ) (hp0 : 0 < p) (hp_hi : p ≤ (1 : ℝ) / 1000000000000000) :
    ∀ᶠ n : ℕ in atTop, ∀ (T : (k : ℕ) → SimpleGraph (Fin k)) (J : Finset ℕ),
      (∀ k ∈ Set.Icc 2 n, (T k).IsTree) →
      J ⊆ Icc ((n + 3) / 4) (n / 2) →
      n ^ 2 ≤ 4000000 * (∑ k ∈ J, (univ.filter fun x : Fin k => (T k).degree x = 1).card) →
      let S := Set.Icc 2 n
      ∃ (C : (k : S) → Set (Fin k)) (par : (k : S) → {v : Fin k // v ∉ C k} → C k),
        (∀ k x, (T (k : S)).Adj x.val (par k x).val ∧ ∀ y, (T (k : S)).Adj x.val y → y = (par k x).val) ∧
        (∀ k, ((T (k : S)).induce (C k)).IsTree) ∧
        (∀ k : S, (Nat.card {v : Fin k // v ∉ C k} : ℝ) ≤ p * n / ((1 : ℝ) / 10000000)) ∧
        (∀ k : S, 0 < Nat.card {v : Fin k // v ∉ C k} → (k : ℕ) ≤ n / 2) ∧
        (∑ k : S, Nat.card {v : Fin k // v ∉ C k}) = ⌊p * (n : ℝ) ^ 2 / 2⌋₊ := by
  let N : ℕ := max 1000000000 ⌈1 / p⌉₊
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
  intro T J hT hJ hmass
  have hn9 : 1000000000 ≤ n := (le_max_left _ _).trans hn
  have hnp_ge1 : 1 ≤ p * (n : ℝ) := by
    have h1 : (⌈1 / p⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right _ _).trans hn
    have h2 : 1 / p ≤ (n : ℝ) := (Nat.le_ceil _).trans h1
    have h3 := (div_le_iff₀ hp0).mp h2
    linarith
  obtain ⟨B, hBJ, hBcard, hBleaves⟩ := select_uniform_family n T J hJ hmass
  let r : ℕ := n / 8000000
  have hr_pos : 0 < r := by dsimp only [r]; omega
  let L : ℕ := ⌊p * (n : ℝ) ^ 2 / 2⌋₊
  have hL_le : (L : ℝ) ≤ p * (n : ℝ) ^ 2 / 2 := Nat.floor_le (by positivity)
  have hr_real : (99 : ℝ) / 100 * ((n : ℝ) / 8000000) ≤ (r : ℝ) := by
    have h1 : 100 * (8000000 * r) ≥ 99 * n := by dsimp only [r]; omega
    have h1' : (99 : ℝ) * (n : ℝ) ≤ 100 * (8000000 * (r : ℝ)) := by exact_mod_cast h1
    linarith
  have hL_lt_r2 : L < r * r := by
    have h1 : (L : ℝ) < ((r : ℝ) * (r : ℝ)) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hsq : ((99 : ℝ) / 100 * ((n : ℝ) / 8000000)) ^ 2 ≤ (r : ℝ) ^ 2 := by
        nlinarith [hr_real]
      have hcmp : p * (n : ℝ) ^ 2 / 2 < ((99 : ℝ) / 100 * ((n : ℝ) / 8000000)) ^ 2 := by
        have hcoeff : p / 2 < ((99 : ℝ) / 100 / 8000000) ^ 2 := by
          norm_num
          linarith
        have hn2 : 0 < (n : ℝ) ^ 2 := by positivity
        nlinarith
      linarith
    exact_mod_cast h1
  let e : Fin r ≃ B := (B.equivFin.trans (finCongr hBcard)).symm
  let q0 : ℕ := L / r
  let rem : ℕ := L % r
  have hq0_lt : q0 < r := Nat.div_lt_of_lt_mul hL_lt_r2
  have hrem_lt : rem < r := Nat.mod_lt L hr_pos
  have hdiv_eq : r * q0 + rem = L := Nat.div_add_mod L r
  let S := Set.Icc 2 n
  let quota (k : S) : ℕ :=
    if hk : k.val ∈ B then q0 + (if (e.symm ⟨k.val, hk⟩).val < rem then 1 else 0) else 0
  have hexR : ∀ k : S, ∃ R : Finset (Fin k),
      R.card = quota k ∧ ∀ v ∈ R, (T k).degree v = 1 := by
    intro k
    dsimp only [quota]
    by_cases hk : k.val ∈ B
    · rw [dif_pos hk]
      have hle : q0 + (if (e.symm ⟨k.val, hk⟩).val < rem then 1 else 0) ≤
          (univ.filter fun v : Fin k => (T k).degree v = 1).card := by
        have h1 : q0 + (if (e.symm ⟨k.val, hk⟩).val < rem then 1 else 0) ≤ r := by
          split_ifs <;> omega
        exact h1.trans (hBleaves k.val hk)
      obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hle
      exact ⟨R, hRcard, fun v hv => (Finset.mem_filter.mp (hRsub hv)).2⟩
    · rw [dif_neg hk]
      exact ⟨∅, Finset.card_empty, fun _ hv => absurd hv (Finset.notMem_empty _)⟩
  choose R hRcard hRleaf using hexR
  let C (k : S) : Set (Fin k) := {v : Fin k | v ∉ R k}
  have hpar_ex : ∀ (k : S) (x : {v : Fin k // v ∉ C k}),
      ∃ y : C k, (T k).Adj x.val y.val ∧ ∀ z, (T k).Adj x.val z → z = y.val := by
    intro k x
    have hxR : x.val ∈ R k := by
      have hx := x.property
      simp only [C, Set.mem_ofPred_eq, not_not] at hx
      exact hx
    have hRne : 0 < (R k).card := Finset.card_pos.mpr ⟨x.val, hxR⟩
    have hkB : k.val ∈ B := by
      by_contra hnot
      have hc := hRcard k
      simp only [quota, dif_neg hnot] at hc
      omega
    have hk_mid := Finset.mem_Icc.mp (hJ (hBJ hkB))
    have hk3 : 3 ≤ (k : ℕ) := by omega
    have hdeg1 : (T k).degree x.val = 1 := hRleaf k x.val hxR
    obtain ⟨y, hadj, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg1
    have hy_not1 : (T k).degree y ≠ 1 := adj_degree_one_ne hk3 (hT k k.property) hdeg1 hadj
    have hyC : y ∈ C k := by
      intro hyR
      exact hy_not1 (hRleaf k y hyR)
    exact ⟨⟨y, hyC⟩, hadj, huniq⟩
  choose par hpar using hpar_ex
  have hcard_omit : ∀ k : S, Nat.card {v : Fin k // v ∉ C k} = quota k := by
    intro k
    rw [Nat.card_eq_fintype_card, ← hRcard k]
    have heq : {v : Fin k // v ∉ C k} ≃ R k :=
      { toFun := fun x => ⟨x.1, by have h := x.2; simp only [C, Set.mem_ofPred_eq, not_not] at h; exact h⟩
        invFun := fun x => ⟨x.1, by simp only [C, Set.mem_ofPred_eq, not_not]; exact x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr heq, Fintype.card_coe]
  refine ⟨C, par, hpar, ?_, ?_, ?_, ?_⟩
  · intro k
    by_cases hk : k.val ∈ B
    · have hk_mid := Finset.mem_Icc.mp (hJ (hBJ hk))
      exact prune_leaves_isTree (by omega) (hT k k.property) (R k) (hRleaf k)
    · have hRemp : R k = ∅ := by
        rw [← Finset.card_eq_zero, hRcard k]
        simp [quota, hk]
      have hCuniv : C k = Set.univ := by
        ext v; simp [C, hRemp]
      rw [hCuniv]
      exact induce_univ_isTree (hT k k.property)
  · intro k
    rw [hcard_omit k]
    have hq_le : quota k ≤ q0 + 1 := by
      dsimp only [quota]
      split_ifs
      · exact le_rfl
      · exact Nat.le_succ _
      · exact Nat.zero_le _
    have hq0_bound : (q0 : ℝ) ≤ 5000000 * p * (n : ℝ) := by
      have h1 : (q0 : ℝ) * (r : ℝ) ≤ (L : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self L r
      have hr_posR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      nlinarith [hL_le, hr_real]
    have hquota_real : (quota k : ℝ) ≤ (q0 : ℝ) + 1 := by exact_mod_cast hq_le
    have hdiv : p * (n : ℝ) / ((1 : ℝ) / 10000000) = 10000000 * p * (n : ℝ) := by ring
    rw [hdiv]
    linarith
  · intro k hpos
    rw [hcard_omit k] at hpos
    have hkB : k.val ∈ B := by
      by_contra hnot
      simp only [quota, dif_neg hnot] at hpos
      omega
    exact (Finset.mem_Icc.mp (hJ (hBJ hkB))).2
  · simp_rw [hcard_omit]
    have hB_in_S : ∀ k ∈ B, k ∈ S := by
      intro k hk
      have hmid := Finset.mem_Icc.mp (hJ (hBJ hk))
      exact ⟨by omega, by omega⟩
    have hsum1 : (∑ k : S, quota k) =
        ∑ i : Fin r, (q0 + if i.val < rem then 1 else 0) := by
      have hfilt : (∑ k : S, quota k) =
          ∑ k ∈ (univ : Finset S).filter (fun k => k.val ∈ B), quota k := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro k _ hk
        simp only [mem_filter, mem_univ, true_and] at hk
        simp [quota, hk]
      rw [hfilt]
      refine Finset.sum_bij (fun k hk => e.symm ⟨k.val, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact mem_univ _
      · intro k1 hk1 k2 hk2 heq
        have := congrArg e heq
        simp only [Equiv.apply_symm_apply, Subtype.mk.injEq] at this
        exact Subtype.ext this
      · intro i _
        let k : S := ⟨(e i).val, hB_in_S (e i).val (e i).property⟩
        refine ⟨k, Finset.mem_filter.mpr ⟨mem_univ _, (e i).property⟩, ?_⟩
        exact e.symm_apply_apply i
      · intro k hk
        have hkB : k.val ∈ B := (Finset.mem_filter.mp hk).2
        simp only [quota, dif_pos hkB]
    rw [hsum1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    have hrem_sum : (∑ i : Fin r, if i.val < rem then 1 else 0) = rem := by
      rw [Finset.sum_boole]
      have heq : (univ.filter fun i : Fin r => i.val < rem).card = rem := by
        have hbij : (univ.filter fun i : Fin r => i.val < rem).card = (Finset.range rem).card := by
          refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
          · intro i hi
            exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
          · intro a _ b _ h; exact Fin.ext h
          · intro b hb
            have hlt : b < rem := Finset.mem_range.mp hb
            exact ⟨⟨b, lt_trans hlt hrem_lt⟩, Finset.mem_filter.mpr ⟨mem_univ _, hlt⟩, rfl⟩
        rw [hbij, Finset.card_range]
      exact_mod_cast heq
    rw [hrem_sum, hdiv_eq]

end Pruning

section Repair

private def ch {n : ℕ} (D E : Fin n → Finset (Fin n)) (v : Fin n) : Finset (Fin n) :=
  univ.filter fun t => (t ∈ D v ↔ t ∉ E v) ∨ (v ∈ D t ↔ v ∉ E t)

private def rev {n : ℕ} (E : Fin n → Finset (Fin n)) (a c : Fin n) : Fin n → Finset (Fin n) :=
  fun u => if u = a then (E a).erase c else if u = c then insert a (E c) else E u

private lemma mem_rev {n : ℕ} (E : Fin n → Finset (Fin n)) {a c : Fin n} (hac : a ≠ c) (u v : Fin n) :
    v ∈ rev E a c u ↔ (v ∈ E u ∧ ¬(u = a ∧ v = c)) ∨ (u = c ∧ v = a) := by
  unfold rev
  by_cases hua : u = a
  · subst hua
    simp only [if_true, Finset.mem_erase]
    constructor
    · rintro ⟨h1, h2⟩; exact Or.inl ⟨h2, fun h => h1 h.2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨fun h => h2 ⟨trivial, h⟩, h1⟩
      · exact absurd h1 hac
  · by_cases huc : u = c
    · subst huc
      simp only [if_neg hua, if_true, Finset.mem_insert]
      constructor
      · rintro (h | h)
        · exact Or.inr ⟨trivial, h⟩
        · exact Or.inl ⟨h, fun h' => hua h'.1⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inr h1
        · exact Or.inl h2
    · simp only [if_neg hua, if_neg huc]
      constructor
      · intro h; exact Or.inl ⟨h, fun h' => hua h'.1⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact h1
        · exact absurd h1 huc

private lemma rev_asym {n : ℕ} {E : Fin n → Finset (Fin n)} {a c : Fin n}
    (has : ∀ u v, v ∈ E u → u ∉ E v) (hc : c ∈ E a) :
    ∀ u v, v ∈ rev E a c u → u ∉ rev E a c v := by
  have hac : a ≠ c := by rintro rfl; exact has _ _ hc hc
  intro u v h1 h2
  rw [mem_rev E hac] at h1 h2
  rcases h1 with ⟨h1, h1'⟩ | ⟨h1a, h1b⟩
  · rcases h2 with ⟨h2, h2'⟩ | ⟨h2a, h2b⟩
    · exact has _ _ h1 h2
    · exact h1' ⟨h2b, h2a⟩
  · rcases h2 with ⟨h2, h2'⟩ | ⟨h2a, h2b⟩
    · exact h2' ⟨h1b, h1a⟩
    · exact hac (h1b.symm.trans h2a)

private lemma rev_sub {n : ℕ} {D E : Fin n → Finset (Fin n)} {a c : Fin n}
    (has : ∀ u v, v ∈ E u → u ∉ E v) (hsub : ∀ u v, v ∈ E u → v ∈ D u ∨ u ∈ D v) (hc : c ∈ E a) :
    ∀ u v, v ∈ rev E a c u → v ∈ D u ∨ u ∈ D v := by
  have hac : a ≠ c := by rintro rfl; exact has _ _ hc hc
  intro u v h1
  rw [mem_rev E hac] at h1
  rcases h1 with ⟨h1, _⟩ | ⟨h1a, h1b⟩
  · exact hsub _ _ h1
  · subst h1a; subst h1b; exact (hsub _ _ hc).symm

private lemma rev_card {n : ℕ} (E : Fin n → Finset (Fin n)) {a c : Fin n} (hac : a ≠ c)
    (hc : c ∈ E a) (ha : a ∉ E c) (v : Fin n) :
    (rev E a c v).card + (if v = a then 1 else 0) = (E v).card + (if v = c then 1 else 0) := by
  unfold rev
  by_cases hva : v = a
  · subst hva
    have := Finset.card_pos.mpr ⟨c, hc⟩
    simp only [if_true, if_neg hac, Finset.card_erase_of_mem hc]
    omega
  · by_cases hvc : v = c
    · subst hvc
      simp only [if_neg hva, if_true, Finset.card_insert_of_notMem ha]
    · simp only [if_neg hva, if_neg hvc]

private lemma ch_rev {n : ℕ} (D E : Fin n → Finset (Fin n)) {a c : Fin n} (hac : a ≠ c) (v : Fin n) :
    (ch D (rev E a c) v).card ≤
      (ch D E v).card + (if v = a then 1 else 0) + (if v = c then 1 else 0) := by
  by_cases hva : v = a
  · subst hva
    have hs : ch D (rev E v c) v ⊆ insert c (ch D E v) := by
      intro t ht
      rw [mem_insert]
      by_cases htc : t = c
      · exact Or.inl htc
      · right
        have e1 : t ∈ rev E v c v ↔ t ∈ E v := by
          rw [mem_rev E hac]
          constructor
          · rintro (h | h)
            · exact h.1
            · exact absurd h.1 hac
          · intro h; exact Or.inl ⟨h, fun h' => htc h'.2⟩
        have e2 : v ∈ rev E v c t ↔ v ∈ E t := by
          rw [mem_rev E hac]
          constructor
          · rintro (h | h)
            · exact h.1
            · exact absurd h.1 htc
          · intro h; exact Or.inl ⟨h, fun h' => hac h'.2⟩
        simp only [ch, mem_filter, mem_univ, true_and, e1, e2] at ht ⊢
        exact ht
    have := (card_le_card hs).trans (card_insert_le _ _)
    simp only [if_true, if_neg hac]
    omega
  · by_cases hvc : v = c
    · subst hvc
      have hs : ch D (rev E a v) v ⊆ insert a (ch D E v) := by
        intro t ht
        rw [mem_insert]
        by_cases hta : t = a
        · exact Or.inl hta
        · right
          have e1 : t ∈ rev E a v v ↔ t ∈ E v := by
            rw [mem_rev E hac]
            constructor
            · rintro (h | h)
              · exact h.1
              · exact absurd h.2 hta
            · intro h; exact Or.inl ⟨h, fun h' => hva h'.1⟩
          have e2 : v ∈ rev E a v t ↔ v ∈ E t := by
            rw [mem_rev E hac]
            constructor
            · rintro (h | h)
              · exact h.1
              · exact absurd h.2 hva
            · intro h; exact Or.inl ⟨h, fun h' => hta h'.1⟩
          simp only [ch, mem_filter, mem_univ, true_and, e1, e2] at ht ⊢
          exact ht
      have := (card_le_card hs).trans (card_insert_le _ _)
      simp only [if_true, if_neg hva]
      omega
    · have hs : ch D (rev E a c) v ⊆ ch D E v := by
        intro t ht
        have e1 : t ∈ rev E a c v ↔ t ∈ E v := by
          rw [mem_rev E hac]
          constructor
          · rintro (h | h)
            · exact h.1
            · exact absurd h.1 hvc
          · intro h; exact Or.inl ⟨h, fun h' => hva h'.1⟩
        have e2 : v ∈ rev E a c t ↔ v ∈ E t := by
          rw [mem_rev E hac]
          constructor
          · rintro (h | h)
            · exact h.1
            · exact absurd h.2 hva
          · intro h; exact Or.inl ⟨h, fun h' => hvc h'.2⟩
        simp only [ch, mem_filter, mem_univ, true_and, e1, e2] at ht ⊢
        exact ht
      have := card_le_card hs
      simp only [if_neg hva, if_neg hvc]
      omega

private lemma repair_step {n : ℕ} (D E : Fin n → Finset (Fin n)) {x y z : Fin n}
    (has : ∀ u v, v ∈ E u → u ∉ E v) (hsub : ∀ u v, v ∈ E u → v ∈ D u ∨ u ∈ D v)
    (hxz : z ∈ E x) (hzy : y ∈ E z) :
    ∃ E' : Fin n → Finset (Fin n),
      (∀ u v, v ∈ E' u → u ∉ E' v) ∧ (∀ u v, v ∈ E' u → v ∈ D u ∨ u ∈ D v) ∧
      (∀ v, (E' v).card + (if v = x then 1 else 0) = (E v).card + (if v = y then 1 else 0)) ∧
      (∀ v, (ch D E' v).card ≤ (ch D E v).card + (if v = x then 1 else 0)
        + (if v = y then 1 else 0) + (if v = z then 2 else 0)) := by
  have hxz' : x ≠ z := by rintro rfl; exact has _ _ hxz hxz
  have hzy' : z ≠ y := by rintro rfl; exact has _ _ hzy hzy
  have h1as := rev_asym has hxz
  have h1sub := rev_sub (D := D) has hsub hxz
  have hzy1 : y ∈ rev E x z z :=
    (mem_rev E hxz' z y).mpr (Or.inl ⟨hzy, fun h => hxz' h.1.symm⟩)
  refine ⟨rev (rev E x z) z y, rev_asym h1as hzy1, rev_sub h1as h1sub hzy1, ?_, ?_⟩
  · intro v
    have e1 := rev_card E hxz' hxz (has _ _ hxz) v
    have e2 := rev_card (rev E x z) hzy' hzy1 (h1as _ _ hzy1) v
    omega
  · intro v
    have c1 := ch_rev D E hxz' v
    have c2 := ch_rev D (rev E x z) hzy' v
    split_ifs at c1 c2 ⊢ <;> omega

private lemma repair_ind {n : ℕ} (D : Fin n → Finset (Fin n)) (w : Fin n → ℕ) (b M : ℕ) (hM : 0 < M)
    (hp : ∀ x y, x ≠ y → 2 * (b + 2 * M) + n * b / M < (univ.filter fun z => z ∈ D x ∧ y ∈ D z).card) :
    ∀ (k : ℕ) (E : Fin n → Finset (Fin n)) (m : Fin n → ℕ),
      (∑ v, ((E v).card - w v)) = k →
      (∀ u v, v ∈ E u → u ∉ E v) → (∀ u v, v ∈ E u → v ∈ D u ∨ u ∈ D v) →
      (∑ u, (E u).card) = ∑ u, w u →
      (∀ v, (ch D E v).card + ((E v).card - w v) + (w v - (E v).card) ≤ b + 2 * m v) →
      (∀ v, m v ≤ M) →
      (∑ v, m v) + (∑ v, ((E v).card - w v)) ≤ n * b →
      ∃ E' : Fin n → Finset (Fin n),
        (∀ u v, v ∈ E' u → u ∉ E' v) ∧ (∀ u v, v ∈ E' u → v ∈ D u ∨ u ∈ D v) ∧
        (∀ v, (E' v).card = w v) ∧ (∀ v, (ch D E' v).card ≤ b + 2 * M) := by
  intro k
  induction k with
  | zero =>
    intro E m hk has hsub htot hinv hm _
    have h0 : ∀ v, (E v).card - w v = 0 := by
      intro v
      exact (Finset.sum_eq_zero_iff.mp hk) v (mem_univ v)
    have hle : ∀ v ∈ (univ : Finset (Fin n)), (E v).card ≤ w v := fun v _ => by
      have := h0 v; omega
    have heq : ∀ v, (E v).card = w v := fun v =>
      (Finset.sum_eq_sum_iff_of_le hle).mp htot v (mem_univ v)
    refine ⟨E, has, hsub, heq, ?_⟩
    intro v
    have := hinv v
    have := hm v
    omega
  | succ k ih =>
    intro E m hk has hsub htot hinv hm hbud
    obtain ⟨x, hx⟩ : ∃ x, w x < (E x).card := by
      by_contra hno
      push Not at hno
      have : (∑ v, ((E v).card - w v)) = 0 :=
        Finset.sum_eq_zero (fun v _ => by have := hno v; omega)
      omega
    obtain ⟨y, hy⟩ : ∃ y, (E y).card < w y := by
      by_contra hno
      push Not at hno
      have : (∑ u, w u) < ∑ u, (E u).card :=
        Finset.sum_lt_sum (fun v _ => hno v) ⟨x, mem_univ x, hx⟩
      omega
    have hxy : x ≠ y := by rintro rfl; omega
    obtain ⟨z, hzx, hzy, hzcx, hzcy, hzm⟩ :
        ∃ z, z ∈ D x ∧ y ∈ D z ∧ z ∉ ch D E x ∧ z ∉ ch D E y ∧ m z < M := by
      by_contra hno
      push Not at hno
      have hsubset : (univ.filter fun z => z ∈ D x ∧ y ∈ D z) ⊆
          ch D E x ∪ ch D E y ∪ (univ.filter fun z => M ≤ m z) := by
        intro z hz
        rw [mem_filter] at hz
        by_cases h1 : z ∈ ch D E x
        · exact mem_union_left _ (mem_union_left _ h1)
        · by_cases h2 : z ∈ ch D E y
          · exact mem_union_left _ (mem_union_right _ h2)
          · exact mem_union_right _
              (mem_filter.mpr ⟨mem_univ z, hno z hz.2.1 hz.2.2 h1 h2⟩)
      have hc1 := card_le_card hsubset
      have hc2 := card_union_le (ch D E x ∪ ch D E y) (univ.filter fun z => M ≤ m z)
      have hc3 := card_union_le (ch D E x) (ch D E y)
      have hsat : (univ.filter fun z => M ≤ m z).card ≤ n * b / M := by
        rw [Nat.le_div_iff_mul_le hM]
        have h1 : (univ.filter fun z => M ≤ m z).card • M ≤
            ∑ z ∈ (univ.filter fun z => M ≤ m z), m z :=
          Finset.card_nsmul_le_sum _ _ _ (fun z hz => (mem_filter.mp hz).2)
        have h2 : (∑ z ∈ (univ.filter fun z => M ≤ m z), m z) ≤ ∑ z, m z :=
          Finset.sum_le_sum_of_subset (subset_univ _)
        rw [smul_eq_mul] at h1
        omega
      have := hp x y hxy
      have := hinv x
      have := hinv y
      have := hm x
      have := hm y
      omega
    have hzEx : z ∈ E x := by
      simp only [ch, mem_filter, mem_univ, true_and, not_or] at hzcx
      by_contra h
      exact hzcx.1 ⟨fun _ => h, fun _ => hzx⟩
    have hyEz : y ∈ E z := by
      simp only [ch, mem_filter, mem_univ, true_and, not_or] at hzcy
      by_contra h
      exact hzcy.2 ⟨fun _ => h, fun _ => hzy⟩
    have hxz' : x ≠ z := by rintro rfl; exact has _ _ hzEx hzEx
    have hzy' : z ≠ y := by rintro rfl; exact has _ _ hyEz hyEz
    obtain ⟨E', has', hsub', hcard, hch⟩ := repair_step D E has hsub hzEx hyEz
    have hpt : ∀ v, ((E' v).card - w v) + (if v = x then 1 else 0) = ((E v).card - w v) := by
      intro v
      have := hcard v
      by_cases hvx : v = x
      · subst hvx
        rw [if_pos rfl, if_neg hxy] at this
        rw [if_pos rfl]
        omega
      · by_cases hvy : v = y
        · subst hvy
          rw [if_neg hvx, if_pos rfl] at this
          rw [if_neg hvx]
          omega
        · rw [if_neg hvx, if_neg hvy] at this
          rw [if_neg hvx]
          omega
    have hsum1 : (∑ v, ((E' v).card - w v)) + 1 = ∑ v, ((E v).card - w v) := by
      rw [← Finset.sum_congr rfl (fun v _ => hpt v), Finset.sum_add_distrib]
      simp
    have hsumc : (∑ v, (E' v).card) + 1 = (∑ v, (E v).card) + 1 := by
      have := Finset.sum_congr (s₁ := (univ : Finset (Fin n))) rfl (fun v _ => hcard v)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at this
      simpa using this
    have hsumm : (∑ v, (if v = z then m v + 1 else m v)) = (∑ v, m v) + 1 := by
      have : ∀ v, (if v = z then m v + 1 else m v) = m v + (if v = z then 1 else 0) := by
        intro v; split_ifs <;> rfl
      rw [Finset.sum_congr rfl (fun v _ => this v), Finset.sum_add_distrib]
      simp
    refine ih E' (fun v => if v = z then m v + 1 else m v) (by omega) has' hsub' (by omega)
      ?_ ?_ (by omega)
    · intro v
      have h1 := hch v
      have h2 := hinv v
      have h3 := hcard v
      by_cases hvx : v = x
      · subst hvx
        rw [if_pos rfl, if_neg hxy, if_neg hxz'] at h1
        rw [if_pos rfl, if_neg hxy] at h3
        simp only [if_neg hxz']
        omega
      · by_cases hvy : v = y
        · subst hvy
          rw [if_neg hvx, if_pos rfl, if_neg (Ne.symm hzy')] at h1
          rw [if_neg hvx, if_pos rfl] at h3
          simp only [if_neg (Ne.symm hzy')]
          omega
        · by_cases hvz : v = z
          · subst hvz
            rw [if_neg hvx, if_neg hvy, if_pos rfl] at h1
            rw [if_neg hvx, if_neg hvy] at h3
            simp only [if_true]
            omega
          · rw [if_neg hvx, if_neg hvy, if_neg hvz] at h1
            rw [if_neg hvx, if_neg hvy] at h3
            simp only [if_neg hvz]
            omega
    · intro v
      have := hm v
      show (if v = z then m v + 1 else m v) ≤ M
      split_ifs with h
      · subst h; omega
      · exact this

private lemma repair_orientation {n : ℕ} (D : Fin n → Finset (Fin n)) (w : Fin n → ℕ) (b M : ℕ)
    (hM : 0 < M) (hasD : ∀ u v, v ∈ D u → u ∉ D v)
    (htot : (∑ u, (D u).card) = ∑ u, w u)
    (hcl : ∀ u, (D u).card ≤ w u + b ∧ w u ≤ (D u).card + b)
    (hp : ∀ x y, x ≠ y → 2 * (b + 2 * M) + n * b / M < (univ.filter fun z => z ∈ D x ∧ y ∈ D z).card) :
    ∃ E : Fin n → Finset (Fin n),
      (∀ u v, v ∈ E u → u ∉ E v) ∧ (∀ u v, v ∈ E u → v ∈ D u ∨ u ∈ D v) ∧
      (∀ v, (E v).card = w v) ∧
      (∀ v, (univ.filter fun t => (t ∈ D v ↔ t ∉ E v) ∨ (v ∈ D t ↔ v ∉ E t)).card ≤ b + 2 * M) := by
  have hch0 : ∀ v, (ch D D v).card = 0 := by
    intro v
    rw [Finset.card_eq_zero]
    ext t
    simp [ch]
  have hbud : (∑ v : Fin n, (0 : ℕ)) + (∑ v, ((D v).card - w v)) ≤ n * b := by
    have : (∑ v, ((D v).card - w v)) ≤ ∑ _v : Fin n, b :=
      Finset.sum_le_sum (fun v _ => by have := hcl v; omega)
    simp at this ⊢
    exact this
  exact repair_ind D w b M hM hp _ D (fun _ => 0) rfl hasD
    (fun u v h => Or.inl h) htot
    (fun v => by have := hch0 v; have := hcl v; omega) (fun _ => Nat.zero_le _) hbud

private lemma inter_changes {V : Type*} [Fintype V] [DecidableEq V] {D E : V → Finset V}
    (v : V) (L : Finset V) :
    ((E v ∩ L).card : ℝ) ≤ (D v ∩ L).card +
      (univ.filter (fun t => (t ∈ D v ↔ t ∉ E v) ∨ (v ∈ D t ↔ v ∉ E t))).card ∧
    ((D v ∩ L).card : ℝ) ≤ (E v ∩ L).card +
      (univ.filter (fun t => (t ∈ D v ↔ t ∉ E v) ∨ (v ∈ D t ↔ v ∉ E t))).card := by
  have up : (E v ∩ L) \ (D v ∩ L) ⊆
      univ.filter (fun t => (t ∈ D v ↔ t ∉ E v) ∨ (v ∈ D t ↔ v ∉ E t)) := by
    intro t ht
    simp only [Finset.mem_sdiff, mem_inter] at ht
    simp only [mem_filter, mem_univ, true_and]
    exact Or.inl (by simp [ht.1.1, show t ∉ D v by tauto])
  have dn : (D v ∩ L) \ (E v ∩ L) ⊆
      univ.filter (fun t => (t ∈ D v ↔ t ∉ E v) ∨ (v ∈ D t ↔ v ∉ E t)) := by
    intro t ht
    simp only [Finset.mem_sdiff, mem_inter] at ht
    simp only [mem_filter, mem_univ, true_and]
    exact Or.inl (by simp [ht.1.1, show t ∉ E v by tauto])
  have hu := (card_le_card_sdiff_add_card : (E v ∩ L).card ≤ _ + (D v ∩ L).card)
  have hd := (card_le_card_sdiff_add_card : (D v ∩ L).card ≤ _ + (E v ∩ L).card)
  have hu' := card_le_card up
  have hd' := card_le_card dn
  constructor <;> exact_mod_cast (by omega : _ ≤ _)

private lemma stable_near {V : Type*} [Fintype V] [DecidableEq V] {D E : V → Finset V}
    (v : V) (L : Finset V) {B : ℕ}
    (edit : (univ.filter (fun t => (t ∈ D v ↔ t ∉ E v) ∨ (v ∈ D t ↔ v ∉ E t))).card ≤ B)
    {y ε : ℝ} (margin : |((D v ∩ L).card : ℝ) - y| + B ≤ ε * y) :
    |((E v ∩ L).card : ℝ) - y| ≤ ε * y := by
  obtain ⟨up, dn⟩ := inter_changes (D := D) (E := E) v L
  have edit' : ((univ.filter (fun t => (t ∈ D v ↔ t ∉ E v) ∨ (v ∈ D t ↔ v ∉ E t))).card : ℝ) ≤ B := by
    exact_mod_cast edit
  have plus := le_abs_self (((D v ∩ L).card : ℝ) - y)
  have minus := neg_le_abs (((D v ∩ L).card : ℝ) - y)
  apply abs_le.mpr
  constructor <;> linarith

private lemma supported_codegree {V : Type*} [Fintype V] [DecidableEq V] {D E : V → Finset V}
    (sub : ∀ u v, v ∈ E u → v ∈ D u ∨ u ∈ D v) (u v : V) :
    (E u ∩ E v).card ≤
      ((univ.filter fun t => t ∈ D u ∨ u ∈ D t) ∩ (univ.filter fun t => t ∈ D v ∨ v ∈ D t)).card := by
  apply card_le_card
  intro t ht
  simp only [mem_inter, mem_filter, mem_univ, true_and] at ht ⊢
  exact ⟨sub _ _ ht.1, sub _ _ ht.2⟩

private lemma incoming_le_shadow {V : Type*} [Fintype V] [DecidableEq V] {D E : V → Finset V}
    (sub : ∀ u v, v ∈ E u → v ∈ D u ∨ u ∈ D v) (w : V → ℕ) (y : V) :
    (∑ u, if y ∈ E u then (w u : ℝ) else 0) ≤
    ∑ u, if u ∈ (univ.filter fun t => t ∈ D y ∨ y ∈ D t) then (w u : ℝ) else 0 := by
  apply sum_le_sum
  intro u _
  by_cases h : y ∈ E u
  · have hr : u ∈ (univ.filter fun t => t ∈ D y ∨ y ∈ D t) :=
      mem_filter.mpr ⟨mem_univ _, (sub u y h).symm⟩
    simp [h, hr]
  · simp [h]
    split <;> positivity

private lemma stable_estimates {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K]
    (D E : V → Finset V) (w : V → K → ℕ) (A : K → Finset V)
    (B : ℕ) (μ p m N : ℝ)
    (sub : ∀ u v, v ∈ E u → v ∈ D u ∨ u ∈ D v)
    (edit : ∀ v, (univ.filter (fun t => (t ∈ D v ↔ t ∉ E v) ∨ (v ∈ D t ↔ v ∉ E t))).card ≤ B)
    (deg : ∀ u, |((D u).card : ℝ) - m| + B ≤ p * m)
    (one : ∀ u k, 0 < w u k → |((D u ∩ A k).card : ℝ) - μ * m| + B ≤ p * (μ * m))
    (two : ∀ u k l, k ≠ l → 0 < w u k → 0 < w u l →
      |((D u ∩ A k ∩ A l).card : ℝ) - μ ^ 2 * m| + B ≤ p * (μ ^ 2 * m))
    (row : ∀ u y, y ∈ (univ.filter fun t => t ∈ D u ∨ u ∈ D t) →
      |(∑ k, if y ∈ A k then (w u k : ℝ) else 0) - μ * m| ≤ p * (μ * m))
    (codeg : ∀ u v, u ≠ v →
      (((univ.filter fun t => t ∈ D u ∨ u ∈ D t) ∩
        (univ.filter fun t => t ∈ D v ∨ v ∈ D t)).card : ℝ) ≤ 2 * p ^ 2 * N)
    (incoming : ∀ k, ∀ y ∈ A k,
      (∑ u, if u ∈ (univ.filter fun t => t ∈ D y ∨ y ∈ D t) then (w u k : ℝ) else 0) ≤
        10 * p ^ 2 * N / μ) :
    (∀ u, |((E u).card : ℝ) - m| ≤ p * m) ∧
    (∀ u k, 0 < w u k → |((E u ∩ A k).card : ℝ) - μ * m| ≤ p * (μ * m)) ∧
    (∀ u, ∀ y ∈ E u, |(∑ k, if y ∈ A k then (w u k : ℝ) else 0) - μ * m| ≤ p * (μ * m)) ∧
    (∀ u k l, k ≠ l → 0 < w u k → 0 < w u l →
      |((E u ∩ A k ∩ A l).card : ℝ) - μ ^ 2 * m| ≤ p * (μ ^ 2 * m)) ∧
    (∀ u v, u ≠ v → ((E u ∩ E v).card : ℝ) ≤ 2 * p ^ 2 * N) ∧
    (∀ k, ∀ y ∈ A k, (∑ u, if y ∈ E u then (w u k : ℝ) else 0) ≤ 10 * p ^ 2 * N / μ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    simpa using stable_near u univ (edit u) (by simpa using deg u)
  · exact fun u k h => stable_near u (A k) (edit u) (one u k h)
  · exact fun u y hy => row u y (mem_filter.mpr ⟨mem_univ _, sub u y hy⟩)
  · intro u k l hkl hk hl
    simpa only [inter_assoc] using stable_near u (A k ∩ A l) (edit u)
      (by simpa only [inter_assoc] using two u k l hkl hk hl)
  · intro u v huv
    exact (by exact_mod_cast supported_codegree sub u v :
      ((E u ∩ E v).card : ℝ) ≤ ((univ.filter fun t => t ∈ D u ∨ u ∈ D t) ∩
        (univ.filter fun t => t ∈ D v ∨ v ∈ D t)).card).trans (codeg u v huv)
  · exact fun k y hy => (incoming_le_shadow sub (fun u => w u k) y).trans (incoming k y hy)

end Repair

section Accounting

private lemma orientation_edge_count {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (D : V → Finset V) (asym : ∀ u v, v ∈ D u → u ∉ D v)
    (cover : ∀ u v, (v ∈ D u ∨ u ∈ D v) ↔ G.Adj u v) :
    ∑ u, (D u).card = G.edgeFinset.card := by
  let incoming (v : V) := univ.filter (fun u => v ∈ D u)
  have degree (u : V) : G.degree u = (D u).card + (incoming u).card := by
    have eq : G.neighborFinset u = D u ∪ incoming u := by ext v; simp [incoming, cover]
    have dis : Disjoint (D u) (incoming u) :=
      Finset.disjoint_left.mpr fun v hv hi => asym u v hv (mem_filter.mp hi).2
    rw [← G.card_neighborFinset_eq_degree, eq, Finset.card_union_of_disjoint dis]
  have swap : (∑ v, (incoming v).card) = ∑ u, (D u).card := by
    have per (v : V) : (incoming v).card = ∑ u : V, if v ∈ D u then 1 else 0 := by
      simp [incoming]
    simp_rw [per]
    rw [Finset.sum_comm]
    simp
  have eq := G.sum_degrees_eq_twice_card_edges
  simp_rw [degree] at eq
  rw [Finset.sum_add_distrib, swap] at eq
  omega

private lemma sum_w_eq_omitted {n : ℕ} {S : Set ℕ} [Fintype S]
    (C : (k : S) → Set (Fin k))
    (par : (k : S) → {v : Fin k // v ∉ C k} → C k)
    (f : (k : S) → C k ↪ Fin n) (k : S) :
    (∑ u : Fin n, Nat.card {x : {v : Fin k // v ∉ C k} // f k (par k x) = u}) =
      Nat.card {v : Fin k // v ∉ C k} := by
  simp_rw [Nat.card_eq_fintype_card]
  have h1 : ∀ u : Fin n,
      Fintype.card {x : {v : Fin k // v ∉ C k} // f k (par k x) = u} =
        ((univ : Finset {v : Fin k // v ∉ C k}).filter fun x => f k (par k x) = u).card :=
    fun u => Fintype.card_subtype _
  simp_rw [h1]
  have := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset {v : Fin k // v ∉ C k}))
    (t := (univ : Finset (Fin n))) (f := fun x => f k (par k x)) (fun _ _ => mem_univ _)
  rw [Finset.card_univ] at this
  exact this.symm

private lemma complement_edgeFinset_card {n : ℕ} (P : SimpleGraph (Fin n)) :
    Pᶜ.edgeFinset.card + P.edgeFinset.card = n.choose 2 := by
  have hdisj : Disjoint Pᶜ.edgeFinset P.edgeFinset := by
    rw [Finset.disjoint_left]
    intro e hec he
    rw [mem_edgeFinset] at hec he
    induction e using Sym2.ind with
    | _ u v => exact ((P.compl_adj u v).mp hec).2 he
  have hunion : Pᶜ.edgeFinset ∪ P.edgeFinset = (⊤ : SimpleGraph (Fin n)).edgeFinset := by
    ext e
    simp only [mem_union, mem_edgeFinset]
    induction e using Sym2.ind with
    | _ u v =>
      simp only [mem_edgeSet, compl_adj, top_adj]
      exact ⟨fun h => h.elim And.left P.ne_of_adj,
        fun h => by by_cases hp : P.Adj u v; exact Or.inr hp; exact Or.inl ⟨h, hp⟩⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]
  simpa using SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n)

private lemma iSup_edgeFinset_card {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : ι → SimpleGraph (Fin n))
    (hdisj : (Set.univ : Set ι).PairwiseDisjoint (fun k => (G k).edgeSet)) :
    (⨆ k, G k).edgeFinset.card = ∑ k, (G k).edgeFinset.card := by
  have heq : (⨆ k, G k).edgeFinset = univ.biUnion (fun k => (G k).edgeFinset) := by
    ext e
    simp only [mem_edgeFinset, mem_biUnion, mem_univ, true_and]
    induction e using Sym2.ind with
    | _ u v => simp [mem_edgeSet, iSup_adj]
  rw [heq, Finset.card_biUnion]
  intro a _ b _ hab
  rw [Function.onFun, Finset.disjoint_left]
  intro e ha hb
  rw [mem_edgeFinset] at ha hb
  exact Set.disjoint_left.mp (hdisj (Set.mem_univ a) (Set.mem_univ b) hab) ha hb

private lemma map_emb_edgeFinset_card {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (G : SimpleGraph α) (f : α ↪ β) :
    (G.map f).edgeFinset.card = G.edgeFinset.card := by
  symm
  refine Finset.card_bij (fun e _ => Sym2.map f e) ?_ ?_ ?_
  · intro e he
    rw [mem_edgeFinset] at he ⊢
    induction e using Sym2.ind with
    | _ a b =>
      rw [Sym2.map_mk]
      exact (map_adj _ _ _ _).mpr ⟨a, b, he, rfl, rfl⟩
  · intro e1 _ e2 _ heq
    exact Sym2.map.injective f.injective heq
  · intro e he
    rw [mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨a, b, hab, rfl, rfl⟩ := (map_adj _ _ _ _).mp he
      exact ⟨s(a, b), mem_edgeFinset.mpr hab, Sym2.map_mk f a b⟩

private lemma core_plus_omitted_edges {k : ℕ} (T : SimpleGraph (Fin k))
    (C : Set (Fin k)) (hCtree : (T.induce C).IsTree) :
    (T.induce C).edgeFinset.card + Nat.card {v : Fin k // v ∉ C} = k - 1 := by
  have hedge : (T.induce C).edgeFinset.card + 1 = Fintype.card C := hCtree.card_edgeFinset
  have hle : Fintype.card C ≤ Fintype.card (Fin k) := Fintype.card_subtype_le _
  have h1 := Fintype.card_subtype_compl (p := fun v : Fin k => v ∈ C)
  change Fintype.card {v : Fin k // v ∉ C} = Fintype.card (Fin k) - Fintype.card C at h1
  rw [Fintype.card_fin] at h1 hle
  rw [Nat.card_eq_fintype_card]
  omega

private lemma leftover_edge_budget {n : ℕ}
    (T : (k : ℕ) → SimpleGraph (Fin k))
    (C : (k : Set.Icc 2 n) → Set (Fin k))
    (par : (k : Set.Icc 2 n) → {v : Fin k // v ∉ C k} → C k)
    (f : (k : Set.Icc 2 n) → C k ↪ Fin n)
    (hCtree : ∀ k : Set.Icc 2 n, ((T k).induce (C k)).IsTree)
    (hdisj : ∀ k l : Set.Icc 2 n, k.val < l.val →
      Disjoint (((T k).induce (C k)).map (f k)).edgeSet
        (((T l).induce (C l)).map (f l)).edgeSet) :
    (⨆ k : Set.Icc 2 n, ((T k).induce (C k)).map (f k))ᶜ.edgeFinset.card =
      ∑ u : Fin n, ∑ k : Set.Icc 2 n,
        Nat.card {x : {v : Fin k // v ∉ C k} // f k (par k x) = u} := by
  let S := Set.Icc 2 n
  let G (k : S) := ((T k).induce (C k)).map (f k)
  have hpw : (Set.univ : Set S).PairwiseDisjoint (fun k => (G k).edgeSet) := by
    intro k _ l _ hne
    have hval : (k : ℕ) ≠ (l : ℕ) := fun h => hne (Subtype.ext h)
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · exact hdisj k l hlt
    · exact (hdisj l k hgt).symm
  have hiSup := iSup_edgeFinset_card G hpw
  have hcompl := complement_edgeFinset_card (⨆ k : S, G k)
  have hsumG : (∑ k : S, (G k).edgeFinset.card) +
      (∑ k : S, Nat.card {v : Fin k // v ∉ C k}) = n.choose 2 := by
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ k : S, (G k).edgeFinset.card + Nat.card {v : Fin k // v ∉ C k} = (k : ℕ) - 1 := by
      intro k
      dsimp only [G]
      rw [show (((T k).induce (C k)).map (f k)).edgeFinset.card = ((T k).induce (C k)).edgeFinset.card by
        convert map_emb_edgeFinset_card ((T k).induce (C k)) (f k)]
      exact core_plus_omitted_edges (T k) (C k) (hCtree k)
    simp_rw [hterm]
    have hcoe : (∑ k : S, ((k : ℕ) - 1)) = ∑ k ∈ Finset.Icc 2 n, (k - 1) := by
      refine Finset.sum_bij (fun (k : S) _ => (k : ℕ)) ?_ ?_ ?_ ?_
      · intro k _; exact Finset.mem_Icc.mpr k.property
      · intro a _ b _ h; exact Subtype.ext h
      · intro b hb; exact ⟨⟨b, Finset.mem_Icc.mp hb⟩, mem_univ _, rfl⟩
      · intro k _; rfl
    rw [hcoe, Erdos743.sum_Icc_two_sub_one n]
  have hswap : (∑ u : Fin n, ∑ k : S,
      Nat.card {x : {v : Fin k // v ∉ C k} // f k (par k x) = u}) =
      ∑ k : S, Nat.card {v : Fin k // v ∉ C k} := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => sum_w_eq_omitted C par f k
  have hcompl' : (⨆ k : S, G k)ᶜ.edgeFinset.card =
      ∑ k : S, Nat.card {v : Fin k // v ∉ C k} := by
    have hsumG' : (∑ k : S, (G k).edgeFinset.card) = (⨆ k : S, G k).edgeFinset.card := by
      convert hiSup.symm
    omega
  rw [hswap]
  convert hcompl'

private lemma packing_of_leaf_assignments {n : ℕ} {S : Set ℕ}
    (T : (k : ℕ) → SimpleGraph (Fin k))
    (C : (k : S) → Set (Fin k))
    (parent : (k : S) → {v : Fin k // v ∉ C k} → C k)
    (neighbor : ∀ (k : S) (x : {v : Fin k // v ∉ C k}) y, (T k).Adj x.val y → y = (parent k x).val)
    (core : (k : S) → C k ↪ Fin n)
    (packed : ∀ k l : S, k.val < l.val →
      Disjoint (((T k).induce (C k)).map (core k)).edgeSet
               (((T l).induce (C l)).map (core l)).edgeSet)
    (dest : (k : S) → {v : Fin k // v ∉ C k} ↪ Fin n)
    (fresh : ∀ (k : S) (x : {v : Fin k // v ∉ C k}) (y : C k), dest k x ≠ core k y)
    (R : Fin n → Fin n → Prop)
    (asymm : ∀ u v, R u v → ¬ R v u)
    (unused : ∀ (k : S) u v, R u v → ¬ (((T k).induce (C k)).map (core k)).Adj u v)
    (allowed : ∀ k x, R (core k (parent k x)) (dest k x))
    (matching : ∀ (k l : S) (x : {v : Fin k // v ∉ C k}) (y : {v : Fin l // v ∉ C l}),
      core k (parent k x) = core l (parent l y) → dest k x = dest l y → k = l) :
    Erdos743.IsPacking n S T := by
  let f (k : S) (x : Fin k) : Fin n :=
    if h : x ∈ C k then core k ⟨x, h⟩ else dest k ⟨x, h⟩
  have fc (k : S) (x : C k) : f k x.val = core k x := by simp [f, x.property]
  have fl (k : S) (x : {v : Fin k // v ∉ C k}) : f k x.val = dest k x := by
    have hx : x.val ∉ C k := x.property
    simp [f, hx]
  have inj (k : S) : Function.Injective (f k) := by
    intro x y he
    by_cases hx : x ∈ C k <;> by_cases hy : y ∈ C k
    · simpa [f, hx, hy] using he
    · exact False.elim (fresh k ⟨y, hy⟩ ⟨x, hx⟩ (by simpa [f, hx, hy] using he.symm))
    · exact False.elim (fresh k ⟨x, hx⟩ ⟨y, hy⟩ (by simpa [f, hx, hy] using he))
    · simpa [f, hx, hy] using he
  let old (k : S) := (((T k).induce (C k)).map (core k)).edgeSet
  let extra (k : S) (x : {v : Fin k // v ∉ C k}) := s(core k (parent k x), dest k x)
  have leaf_edge (k : S) (x : {v : Fin k // v ∉ C k}) {y : Fin k} (h : (T k).Adj x.val y) :
      s(f k x.val, f k y) = extra k x := by
    rw [neighbor k x y h, fl, fc]
    exact Sym2.eq_swap
  have classify (k : S) (e : Sym2 (Fin n)) (he : e ∈ ((T k).map (f k)).edgeSet) :
      e ∈ old k ∨ ∃ x, e = extra k x := by
    induction e using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨_, x, y, hxy, rfl, rfl⟩ := (map_adj' _ _ _ _).mp he
      by_cases hx : x ∈ C k
      · by_cases hy : y ∈ C k
        · left
          exact (map_adj _ _ _ _).mpr ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy, (fc _ _).symm, (fc _ _).symm⟩
        · exact Or.inr ⟨⟨y, hy⟩, Sym2.eq_swap.trans (leaf_edge k ⟨y, hy⟩ hxy.symm)⟩
      · exact Or.inr ⟨⟨x, hx⟩, leaf_edge k ⟨x, hx⟩ hxy⟩
  have avoid (k l : S) (x : {v : Fin l // v ∉ C l}) : extra l x ∉ old k :=
    unused k _ _ (allowed l x)
  refine ⟨f, inj, fun k l hkl => Set.disjoint_left.mpr ?_⟩
  intro e hek hel
  rcases classify k e hek with hk | ⟨x, rfl⟩
  · rcases classify l e hel with hl | ⟨y, rfl⟩
    · exact Set.disjoint_left.mp (packed k l hkl) hk hl
    · exact avoid k l y hk
  · rcases classify l _ hel with hl | ⟨y, equal⟩
    · exact avoid l k x hl
    · rcases Sym2.eq_iff.mp equal with ⟨hp, hd⟩ | ⟨hp, hd⟩
      · exact (ne_of_lt hkl) (congrArg Subtype.val (matching k l x y hp hd))
      · have reversed := allowed k x
        rw [hp, hd] at reversed
        exact asymm _ _ (allowed l y) reversed

end Accounting

section Calibration

private lemma weight_le_maxDegree {n k : ℕ} (T : SimpleGraph (Fin k))
    (C : Set (Fin k)) (par : {v : Fin k // v ∉ C} → C)
    (hpar : ∀ x, T.Adj x.val (par x).val)
    (f : C ↪ Fin n) (u : Fin n) :
    Nat.card {x : {v : Fin k // v ∉ C} // f (par x) = u} ≤ T.maxDegree := by
  rw [Nat.card_eq_fintype_card]
  by_cases hne : Nonempty {x : {v : Fin k // v ∉ C} // f (par x) = u}
  · obtain ⟨⟨x₀, hx₀⟩⟩ := hne
    let v₀ : C := par x₀
    have hcard : Fintype.card {x : {v : Fin k // v ∉ C} // f (par x) = u} ≤
        (T.neighborFinset v₀.val).card := by
      have hinj : Function.Injective
          (fun x : {x : {v : Fin k // v ∉ C} // f (par x) = u} =>
            (⟨x.val.val, by
              rw [SimpleGraph.mem_neighborFinset]
              have hpeq : par x.val = v₀ := f.injective (x.property.trans hx₀.symm)
              have hadj := hpar x.val
              rw [hpeq] at hadj
              exact hadj.symm⟩ : T.neighborFinset v₀.val)) := by
        intro a b hab
        apply Subtype.ext
        apply Subtype.ext
        exact Subtype.mk.inj hab
      exact (Fintype.card_le_of_injective _ hinj).trans_eq (Fintype.card_coe _)
    exact hcard.trans ((T.card_neighborFinset_eq_degree v₀.val).le.trans (T.degree_le_maxDegree v₀.val))
  · rw [Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hne)]
    exact Nat.zero_le _

private lemma pos_weight_implies_pos_omitted {n k : ℕ}
    (C : Set (Fin k)) (par : {v : Fin k // v ∉ C} → C)
    (f : C ↪ Fin n) (u : Fin n)
    (hpos : 0 < Nat.card {x : {v : Fin k // v ∉ C} // f (par x) = u}) :
    0 < Nat.card {v : Fin k // v ∉ C} := by
  rw [Nat.card_eq_fintype_card] at hpos ⊢
  obtain ⟨⟨x, _⟩⟩ := Fintype.card_pos_iff.mp hpos
  exact Fintype.card_pos_iff.mpr ⟨x⟩

private lemma alpha_ge_half {n k : ℕ} (hn : 0 < n) (hk : k ≤ n / 2)
    (C : Set (Fin k)) (f : C ↪ Fin n) :
    (1 : ℝ) / 2 ≤ ((((univ : Finset (Fin n)) \ univ.image f).card : ℝ) / (n : ℝ)) := by
  have himg : (univ.image f).card = Fintype.card C := by
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ]
  have hCle : Fintype.card C ≤ k := by
    simpa [Fintype.card_fin] using Fintype.card_subtype_le (fun v : Fin k => v ∈ C)
  have hsdiff : ((univ : Finset (Fin n)) \ univ.image f).card = n - (univ.image f).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hnat : n ≤ 2 * ((univ : Finset (Fin n)) \ univ.image f).card := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [div_le_div_iff₀ (by positivity) hn_pos]
  exact_mod_cast (by omega : 1 * n ≤ ((univ : Finset (Fin n)) \ univ.image f).card * 2)

private lemma log_bound_eventually (C_log β : ℝ) (hC : 0 < C_log) (hβ : 0 < β) :
    ∀ᶠ n : ℕ in atTop, C_log * Real.log (n : ℝ) ≤ β * (n : ℝ) := by
  let γ : ℝ := β / (2 * C_log)
  have hγ : 0 < γ := by positivity
  let N : ℕ := max 2 ⌈max 0 (-2 * C_log * Real.log γ / β)⌉₊
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h1 : Real.log (γ * (n : ℝ)) ≤ γ * (n : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (mul_pos hγ hn_pos)
  rw [Real.log_mul hγ.ne' hn_pos.ne'] at h1
  have hN2 : (⌈max 0 (-2 * C_log * Real.log γ / β)⌉₊ : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (le_max_right _ _).trans hn
  have h2 : -2 * C_log * Real.log γ / β ≤ (n : ℝ) :=
    (le_max_right 0 _).trans ((Nat.le_ceil _).trans hN2)
  have h3 : -2 * C_log * Real.log γ ≤ β * (n : ℝ) := by
    have := (div_le_iff₀ hβ).mp h2
    linarith
  have h4 : C_log * (Real.log γ + Real.log (n : ℝ)) ≤ C_log * (γ * (n : ℝ) - 1) :=
    mul_le_mul_of_nonneg_left h1 hC.le
  have h5 : C_log * γ = β / 2 := by dsimp only [γ]; field_simp
  nlinarith

private lemma card_Icc_le_n (n : ℕ) : Fintype.card (Set.Icc 2 n) ≤ n := by
  have h1 : Fintype.card (Set.Icc 2 n) = (Finset.Icc 2 n).card := by
    have e : Set.Icc 2 n ≃ (Finset.Icc 2 n) :=
      { toFun := fun x => ⟨x.1, Finset.mem_Icc.mpr x.2⟩
        invFun := fun x => ⟨x.1, Finset.mem_Icc.mp x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, Fintype.card_coe]
  rw [h1, Nat.card_Icc]
  omega

private lemma orientation_budget_ok {n : ℕ} (hn : 4 ≤ n) :
    let S := Set.Icc 2 n
    let sets := Fintype.card (Unit ⊕ (S ⊕ S × S))
    let t := Real.sqrt (3 * (n : ℝ) * Real.log (n : ℝ))
    ((n * sets + n * n : ℕ) : ℝ) * 2 * Real.exp (-t ^ 2 / ((n : ℝ) / 2)) < 1 := by
  intro S sets t
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_ge4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
  have ht2 : t ^ 2 = 3 * (n : ℝ) * Real.log (n : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hexp : Real.exp (-t ^ 2 / ((n : ℝ) / 2)) = ((n : ℝ) ^ 6)⁻¹ := by
    have harg : -t ^ 2 / ((n : ℝ) / 2) = -(((6 : ℕ) : ℝ) * Real.log (n : ℝ)) := by
      rw [ht2]; push_cast; field_simp; ring
    rw [harg, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn_pos]
  have hScard : Fintype.card S ≤ n := card_Icc_le_n n
  have hsets : sets ≤ 1 + n + n * n := by
    dsimp only [sets]
    rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_sum, Fintype.card_prod]
    nlinarith
  have hnum : n * sets + n * n ≤ 4 * n ^ 3 := by
    have h1 : n * sets ≤ n * (1 + n + n * n) := Nat.mul_le_mul_left n hsets
    nlinarith
  have hnumR : ((n * sets + n * n : ℕ) : ℝ) ≤ 4 * (n : ℝ) ^ 3 := by exact_mod_cast hnum
  have hden_pos : (0 : ℝ) < (n : ℝ) ^ 6 := by positivity
  rw [hexp]
  have hmul : ((n * sets + n * n : ℕ) : ℝ) * 2 * ((n : ℝ) ^ 6)⁻¹ ≤
      (8 * (n : ℝ) ^ 3) / (n : ℝ) ^ 6 := by
    rw [div_eq_mul_inv]
    nlinarith [inv_nonneg.mpr hden_pos.le]
  have hlt : (8 * (n : ℝ) ^ 3) / (n : ℝ) ^ 6 < 1 := by
    rw [div_lt_one hden_pos]
    have h3 : (8 : ℝ) < (n : ℝ) ^ 3 := by
      have hnat : 8 < n ^ 3 := by nlinarith
      exact_mod_cast hnat
    nlinarith [pow_pos hn_pos 3]
  linarith

private lemma subsample_budget_lt_one {n cardS : ℕ} {p μ c : ℝ}
    (hn4 : 4 ≤ n) (hSc : cardS ≤ n)
    (hp : 0 < p) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hc : 0 < c)
    (hc_hoeff : c ≤ p ^ 3 * μ ^ 2 / 40)
    (hlog5 : 5 * Real.log (n : ℝ) ≤ (p ^ 4 * μ ^ 4 / 8) * (n : ℝ)) :
    let m := p * (n : ℝ) / 2
    let S2 := c * p * (n : ℝ) ^ 2 / Real.log (n : ℝ)
    let t₁ := (p / 2) * (μ * m)
    let t₂ := (p / 2) * (μ ^ 2 * m)
    let t₃ := (p / 2) * (μ * m)
    ((n * cardS : ℕ) : ℝ) * 2 * Real.exp (-2 * t₁ ^ 2 / (n : ℝ)) +
      ((n * cardS * cardS : ℕ) : ℝ) * 2 * Real.exp (-2 * t₂ ^ 2 / (n : ℝ)) +
      ((n * n : ℕ) : ℝ) * 2 * Real.exp (-2 * t₃ ^ 2 / S2) < 1 := by
  intro m S2 t₁ t₂ t₃
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_ge4R : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hScR : (cardS : ℝ) ≤ (n : ℝ) := by exact_mod_cast hSc
  have hexp5 : Real.exp (-(5 * Real.log (n : ℝ))) = ((n : ℝ) ^ 5)⁻¹ := by
    have harg : -(5 * Real.log (n : ℝ)) = -(((5 : ℕ) : ℝ) * Real.log (n : ℝ)) := by
      push_cast; ring
    rw [harg, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn_posR]
  have hexp_t2 : Real.exp (-2 * t₂ ^ 2 / (n : ℝ)) ≤ ((n : ℝ) ^ 5)⁻¹ := by
    rw [← hexp5]
    apply Real.exp_le_exp.mpr
    have heq : -2 * t₂ ^ 2 / (n : ℝ) = -((p ^ 4 * μ ^ 4 / 8) * (n : ℝ)) := by
      dsimp only [t₂, m]
      field_simp
      ring
    rw [heq]
    linarith only [hlog5]
  have hexp_t1 : Real.exp (-2 * t₁ ^ 2 / (n : ℝ)) ≤ ((n : ℝ) ^ 5)⁻¹ := by
    have ht2_le_t1 : t₂ ≤ t₁ := by
      dsimp only [t₁, t₂, m]
      have hμ2 : μ ^ 2 ≤ μ := by nlinarith
      have hpm : 0 ≤ (p / 2) * (p * (n : ℝ) / 2) := by positivity
      nlinarith
    have ht2_nn : 0 ≤ t₂ := by positivity
    have hsq : t₂ ^ 2 ≤ t₁ ^ 2 := sq_le_sq' (by linarith) ht2_le_t1
    have harg : -2 * t₁ ^ 2 / (n : ℝ) ≤ -2 * t₂ ^ 2 / (n : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hn_posR.le
    exact (Real.exp_le_exp.mpr harg).trans hexp_t2
  have hexp_t3 : Real.exp (-2 * t₃ ^ 2 / S2) ≤ ((n : ℝ) ^ 5)⁻¹ := by
    rw [← hexp5]
    apply Real.exp_le_exp.mpr
    have hrat : -2 * t₃ ^ 2 / S2 = -((p ^ 3 * μ ^ 2 / (8 * c)) * Real.log (n : ℝ)) := by
      dsimp only [t₃, m, S2]
      field_simp
      ring
    rw [hrat]
    have hcoeff : (5 : ℝ) ≤ p ^ 3 * μ ^ 2 / (8 * c) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [hc_hoeff]
    have hmul : 5 * Real.log (n : ℝ) ≤ (p ^ 3 * μ ^ 2 / (8 * c)) * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_right hcoeff hlog_pos.le
    linarith only [hmul]
  have hn5_pos : (0 : ℝ) < (n : ℝ) ^ 5 := by positivity
  have hinv_nonneg : (0 : ℝ) ≤ ((n : ℝ) ^ 5)⁻¹ := inv_nonneg.mpr hn5_pos.le
  have hterm1 : ((n * cardS : ℕ) : ℝ) * 2 * Real.exp (-2 * t₁ ^ 2 / (n : ℝ)) ≤
      2 * (n : ℝ) ^ 2 * ((n : ℝ) ^ 5)⁻¹ := by
    have h1 : ((n * cardS : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by push_cast; nlinarith
    calc ((n * cardS : ℕ) : ℝ) * 2 * Real.exp (-2 * t₁ ^ 2 / (n : ℝ))
        ≤ ((n * cardS : ℕ) : ℝ) * 2 * ((n : ℝ) ^ 5)⁻¹ :=
          mul_le_mul_of_nonneg_left hexp_t1 (by positivity)
      _ ≤ (n : ℝ) ^ 2 * 2 * ((n : ℝ) ^ 5)⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith only [h1]) hinv_nonneg
      _ = 2 * (n : ℝ) ^ 2 * ((n : ℝ) ^ 5)⁻¹ := by ring
  have hterm2 : ((n * cardS * cardS : ℕ) : ℝ) * 2 * Real.exp (-2 * t₂ ^ 2 / (n : ℝ)) ≤
      2 * (n : ℝ) ^ 3 * ((n : ℝ) ^ 5)⁻¹ := by
    have h1 : ((n * cardS * cardS : ℕ) : ℝ) ≤ (n : ℝ) ^ 3 := by
      push_cast
      have hsq : (cardS : ℝ) * (cardS : ℝ) ≤ (n : ℝ) * (n : ℝ) :=
        mul_le_mul hScR hScR (Nat.cast_nonneg _) hn_posR.le
      nlinarith
    calc ((n * cardS * cardS : ℕ) : ℝ) * 2 * Real.exp (-2 * t₂ ^ 2 / (n : ℝ))
        ≤ ((n * cardS * cardS : ℕ) : ℝ) * 2 * ((n : ℝ) ^ 5)⁻¹ :=
          mul_le_mul_of_nonneg_left hexp_t2 (by positivity)
      _ ≤ (n : ℝ) ^ 3 * 2 * ((n : ℝ) ^ 5)⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith only [h1]) hinv_nonneg
      _ = 2 * (n : ℝ) ^ 3 * ((n : ℝ) ^ 5)⁻¹ := by ring
  have hterm3 : ((n * n : ℕ) : ℝ) * 2 * Real.exp (-2 * t₃ ^ 2 / S2) ≤
      2 * (n : ℝ) ^ 2 * ((n : ℝ) ^ 5)⁻¹ := by
    have hcast : ((n * n : ℕ) : ℝ) * 2 = 2 * (n : ℝ) ^ 2 := by push_cast; ring
    rw [hcast]
    exact mul_le_mul_of_nonneg_left hexp_t3 (by positivity)
  have hsum_bound : (4 * (n : ℝ) ^ 2 + 2 * (n : ℝ) ^ 3) * ((n : ℝ) ^ 5)⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one hn5_pos]
    have h4 : (4 : ℝ) * (n : ℝ) ^ 2 + 2 * (n : ℝ) ^ 3 ≤ 3 * (n : ℝ) ^ 3 := by
      have : (n : ℝ) ^ 2 * 4 ≤ (n : ℝ) ^ 2 * (n : ℝ) :=
        mul_le_mul_of_nonneg_left hn_ge4R (sq_nonneg _)
      nlinarith
    have h5 : 3 * (n : ℝ) ^ 3 < (n : ℝ) ^ 5 := by
      have h3pos : (0 : ℝ) < (n : ℝ) ^ 3 := pow_pos hn_posR 3
      have hsq : (3 : ℝ) < (n : ℝ) ^ 2 := by nlinarith
      nlinarith
    linarith only [h4, h5]
  linarith only [hterm1, hterm2, hterm3, hsum_bound]

private lemma scaled_close {x y α μ p m : ℝ} (hα : 0 < α) (hμ : 0 < μ)
    (hbase : |x / 2 - α * m| ≤ (p / 4) * (α * m))
    (hconc : |y - (μ / α) * x| < (p / 2) * (μ * m)) :
    |y / 2 - μ * m| ≤ (p / 2) * (μ * m) := by
  have hs : 0 < μ / α := div_pos hμ hα
  have hscaled : |(μ / α) * x / 2 - μ * m| ≤ (p / 4) * (μ * m) := by
    have heq : (μ / α) * x / 2 - μ * m = (μ / α) * (x / 2 - α * m) := by field_simp
    rw [heq, abs_mul, abs_of_pos hs]
    calc (μ / α) * |x / 2 - α * m|
        ≤ (μ / α) * ((p / 4) * (α * m)) := mul_le_mul_of_nonneg_left hbase hs.le
      _ = (p / 4) * (μ * m) := by field_simp
  have hhalf : |y / 2 - (μ / α) * x / 2| < (p / 4) * (μ * m) := by
    have heq : y / 2 - (μ / α) * x / 2 = (y - (μ / α) * x) / 2 := by ring
    rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [hconc]
  have htr := abs_sub_le (y / 2) ((μ / α) * x / 2) (μ * m)
  linarith only [htr, hscaled, hhalf]

private lemma a_le_pn {dH aU p μ n : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hn : 0 < n)
    (herr : |dH / 2 - aU| ≤ (p ^ 5 * μ ^ 2 / 10000) * n)
    (hdeg : |dH / 2 - p * n / 2| ≤ (p / 2) * (p * n / 2)) :
    aU ≤ p * n := by
  have h1 : aU - dH / 2 ≤ (p ^ 5 * μ ^ 2 / 10000) * n := by
    have := (abs_le.mp herr).1
    linarith only [this]
  have h2 : dH / 2 - p * n / 2 ≤ (p / 2) * (p * n / 2) := (abs_le.mp hdeg).2
  have hp2 : p ^ 2 ≤ p := by nlinarith
  have hp3 : p ^ 3 ≤ p := by nlinarith [sq_nonneg p]
  have hp4 : p ^ 4 ≤ p := by nlinarith [sq_nonneg p]
  have hp5 : p ^ 5 ≤ p := by nlinarith [sq_nonneg p]
  have hμ2 : μ ^ 2 ≤ 1 := by nlinarith
  have hε : p ^ 5 * μ ^ 2 / 10000 ≤ p / 4 := by
    have : p ^ 5 * μ ^ 2 ≤ p := by nlinarith [sq_nonneg μ]
    linarith only [this, hp0]
  have h3 : (p / 2) * (p * n / 2) + (p ^ 5 * μ ^ 2 / 10000) * n ≤ p * n / 2 := by nlinarith
  linarith only [h1, h2, h3]

private lemma repair_B_bound {p μ n t bR MR : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hn : 0 < n)
    (hεn : 1 ≤ (p ^ 5 * μ ^ 2 / 10000) * n)
    (ht : t ≤ (p ^ 5 * μ ^ 2 / 10000) * n)
    (hb : bR ≤ 3 * (p ^ 5 * μ ^ 2 / 10000) * n)
    (hM : MR ≤ p ^ 2 * μ ^ 2 * n / 20 + 1) :
    t + (bR + 2 * MR) ≤ (p / 2) * (μ ^ 2 * (p * n / 2)) := by
  have hp2 : p ^ 2 ≤ 1 := by nlinarith
  have hp3 : p ^ 3 ≤ 1 := by nlinarith [sq_nonneg p]
  have hp5 : p ^ 5 ≤ p ^ 2 := by nlinarith [sq_nonneg p]
  have hε_bound : p ^ 5 * μ ^ 2 / 10000 ≤ p ^ 2 * μ ^ 2 / 10000 := by
    have : p ^ 5 * μ ^ 2 ≤ p ^ 2 * μ ^ 2 := mul_le_mul_of_nonneg_right hp5 (sq_nonneg μ)
    linarith only [this]
  have hεn_bound : (p ^ 5 * μ ^ 2 / 10000) * n ≤ (p ^ 2 * μ ^ 2 / 10000) * n :=
    mul_le_mul_of_nonneg_right hε_bound hn.le
  have h1_le : (1 : ℝ) ≤ p ^ 2 * μ ^ 2 * n / 10000 := by linarith only [hεn, hεn_bound]
  have hp2μ2n : 0 ≤ p ^ 2 * μ ^ 2 * n := by positivity
  linarith only [ht, hb, hM, hεn_bound, h1_le, hp2μ2n]

end Calibration

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R2.H1 := by
  intro corePack subsample orient matchLeaves
  let μ : ℝ := 1 / 10000000
  have hμ_pos : 0 < μ := by norm_num [μ]
  have hμ_le1 : μ ≤ 1 := by norm_num [μ]
  obtain ⟨q, hq, matchAt⟩ := matchLeaves μ hμ_pos hμ_le1
  obtain ⟨p, hp, c₀, hc₀, hpack⟩ := corePack q hq
  have hp_pos : 0 < p := hp.1
  have hp_q : p < q := lt_of_lt_of_le hp.2 (min_le_left _ _)
  have hp_small : p ≤ (1 : ℝ) / 1000000000000000 := le_trans hp.2.le (min_le_right _ _)
  have hp_le1 : p ≤ 1 := by linarith only [hp_small]
  obtain ⟨d, hd, complete⟩ := matchAt p ⟨hp_pos, hp_q⟩
  let c : ℝ := min c₀ (min d (p ^ 3 * μ ^ 2 / 40))
  have hc_pos : 0 < c := lt_min hc₀ (lt_min hd (by positivity))
  have hc_le_c0 : c ≤ c₀ := min_le_left _ _
  have hc_le_d : c ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have hc_le_hoeff : c ≤ p ^ 3 * μ ^ 2 / 40 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c, hc_pos, ?_⟩
  let ε : ℝ := p ^ 5 * μ ^ 2 / 10000
  have hε_pos : 0 < ε := by positivity
  have hprune := prune_from_leaf_mass p hp_pos hp_small
  have hlog3 := log_bound_eventually 3 (ε ^ 2) (by norm_num) (by positivity)
  have hlog5 := log_bound_eventually 5 (p ^ 4 * μ ^ 4 / 8) (by norm_num) (by positivity)
  let N0 : ℕ := max 4 ⌈1 / ε⌉₊
  filter_upwards [hpack, complete, hprune, hlog3, hlog5, eventually_ge_atTop N0] with
    n hpackN completeN hpruneN hlog3N hlog5N hn0
  intro T J hT hJ hmass
  have hn4 : 4 ≤ n := (le_max_left _ _).trans hn0
  have hn_pos : 0 < n := by omega
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hn_ge4R : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  obtain ⟨C, par, hpar_both, hCtree, hguest_mass, hsmall_pruned, htot_leaves⟩ :=
    hpruneN T J (fun k hk => (hT k hk).1) hJ hmass
  have hT0 : ∀ k ∈ Set.Icc 2 n,
      (T k).IsTree ∧ ((T k).maxDegree : ℝ) ≤ c₀ * (n : ℝ) / Real.log (n : ℝ) := by
    intro k hk
    refine ⟨(hT k hk).1, (hT k hk).2.trans ?_⟩
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc_le_c0 hn_posR.le) hlog_pos.le
  obtain ⟨f, H, hHeq, hdisj, herr, hcodeg_lo, hdeg, hcodeg_hi, hU1, hU2, hUrow, hUin⟩ :=
    hpackN T C par hT0 hpar_both hCtree hguest_mass hsmall_pruned htot_leaves
  let S := Set.Icc 2 n
  let G (k : S) := ((T k).induce (C k)).map (f k)
  let w (u : Fin n) (k : S) := Nat.card {x : {v : Fin k // v ∉ C k} // f k (par k x) = u}
  let a u := ∑ k : S, w u k
  let N u := H.neighborFinset u
  let U (k : S) := (univ : Finset (Fin n)) \ univ.image (f k)
  let α (k : S) : ℝ := ((U k).card : ℝ) / (n : ℝ)
  let m : ℝ := p * (n : ℝ) / 2
  -- Phase A: Subsample destination sets A k ⊆ U k
  have hw_le_c : ∀ u (k : S), (w u k : ℝ) ≤ c * (n : ℝ) / Real.log (n : ℝ) := by
    intro u k
    have h1 : w u k ≤ (T k).maxDegree :=
      weight_le_maxDegree (T k) (C k) (par k) (fun x => (hpar_both k x).1) (f k) u
    exact (by exact_mod_cast h1 : (w u k : ℝ) ≤ ((T k).maxDegree : ℝ)).trans (hT k k.2).2
  have hw_le_d : ∀ u (k : S), (w u k : ℝ) ≤ d * (n : ℝ) / Real.log (n : ℝ) := by
    intro u k
    exact (hw_le_c u k).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc_le_d hn_posR.le) hlog_pos.le)
  have hα_ge : ∀ (k : S), (∃ u, 0 < w u k) → (1 : ℝ) / 2 ≤ α k := by
    intro k ⟨u, hpos⟩
    have hom : 0 < Nat.card {v : Fin k // v ∉ C k} :=
      pos_weight_implies_pos_omitted (C k) (par k) (f k) u hpos
    exact alpha_ge_half hn_pos (hsmall_pruned k hom) (C k) (f k)
  let qk (k : S) : ℝ := if ∃ u, 0 < w u k then μ / α k else 0
  have hqk_bounds : ∀ k : S, 0 ≤ qk k ∧ qk k ≤ 1 := by
    intro k
    dsimp only [qk]
    split_ifs with h
    · have hα2 : (1 : ℝ) / 2 ≤ α k := hα_ge k h
      have hα_pos : 0 < α k := by linarith only [hα2]
      refine ⟨by positivity, ?_⟩
      rw [div_le_one hα_pos]
      have hμ2 : μ ≤ (1 : ℝ) / 2 := by norm_num [μ]
      exact hμ2.trans hα2
    · exact ⟨le_rfl, by norm_num⟩
  have ha_le : ∀ u, (a u : ℝ) ≤ p * (n : ℝ) := fun u =>
    a_le_pn hp_pos hp_le1 hμ_pos hμ_le1 hn_posR (herr u) (hdeg u)
  let S2 : ℝ := c * p * (n : ℝ) ^ 2 / Real.log (n : ℝ)
  have hS2_pos : 0 < S2 := by positivity
  have hsum_sq : ∀ u, (∑ k : S, (w u k : ℝ) ^ 2) ≤ S2 := by
    intro u
    calc (∑ k : S, (w u k : ℝ) ^ 2)
        = ∑ k : S, (w u k : ℝ) * (w u k : ℝ) := by simp [sq]
      _ ≤ ∑ k : S, (c * (n : ℝ) / Real.log (n : ℝ)) * (w u k : ℝ) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hw_le_c u k) (Nat.cast_nonneg _)
      _ = (c * (n : ℝ) / Real.log (n : ℝ)) * (∑ k : S, (w u k : ℝ)) := by rw [← Finset.mul_sum]
      _ = (c * (n : ℝ) / Real.log (n : ℝ)) * (a u : ℝ) := by congr 1; simp [a]
      _ ≤ (c * (n : ℝ) / Real.log (n : ℝ)) * (p * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (ha_le u) (by positivity)
      _ = S2 := by dsimp only [S2]; ring
  let t₁ : ℝ := (p / 2) * (μ * m)
  let t₂ : ℝ := (p / 2) * (μ ^ 2 * m)
  let t₃ : ℝ := (p / 2) * (μ * m)
  have hsub_budget :
      ((n * Fintype.card S : ℕ) : ℝ) * 2 * Real.exp (-2 * t₁ ^ 2 / (n : ℝ)) +
        ((n * Fintype.card S * Fintype.card S : ℕ) : ℝ) * 2 * Real.exp (-2 * t₂ ^ 2 / (n : ℝ)) +
        ((n * n : ℕ) : ℝ) * 2 * Real.exp (-2 * t₃ ^ 2 / S2) < 1 :=
    subsample_budget_lt_one hn4 (card_Icc_le_n n) hp_pos hμ_pos hμ_le1 hc_pos hc_le_hoeff hlog5N
  obtain ⟨A, hAsub, hA1, hA2, hArow⟩ :=
    subsample n S N U w qk S2 t₁ t₂ t₃ hn_pos hS2_pos (by positivity) (by positivity) (by positivity)
      hqk_bounds hsum_sq hsub_budget
  have hAfresh : ∀ (k : S) (y : C k), f k y ∉ A k := fun k y hy =>
    (Finset.mem_sdiff.mp (hAsub k hy)).2 (Finset.mem_image_of_mem _ (Finset.mem_univ y))
  have honeA : ∀ u (k : S), 0 < w u k → |((N u ∩ A k).card : ℝ) / 2 - μ * m| ≤ (p / 2) * (μ * m) := by
    intro u k hpos
    have hqk_eq : qk k = μ / α k := if_pos ⟨u, hpos⟩
    have hα_pos : 0 < α k := by linarith only [hα_ge k ⟨u, hpos⟩]
    have hconc := hA1 u k
    rw [hqk_eq] at hconc
    exact scaled_close hα_pos hμ_pos (hU1 u k hpos) hconc
  have htwoA : ∀ u (k l : S), k ≠ l → 0 < w u k → 0 < w u l →
      |((N u ∩ (A k ∩ A l)).card : ℝ) / 2 - μ ^ 2 * m| ≤ (p / 2) * (μ ^ 2 * m) := by
    intro u k l hkl hk hl
    have hqk_eq : qk k = μ / α k := if_pos ⟨u, hk⟩
    have hql_eq : qk l = μ / α l := if_pos ⟨u, hl⟩
    have hαk_pos : 0 < α k := by linarith only [hα_ge k ⟨u, hk⟩]
    have hαl_pos : 0 < α l := by linarith only [hα_ge l ⟨u, hl⟩]
    have hconc := hA2 u k l hkl
    rw [hqk_eq, hql_eq, show (μ / α k) * (μ / α l) = μ ^ 2 / (α k * α l) by ring] at hconc
    exact scaled_close (mul_pos hαk_pos hαl_pos) (sq_pos_of_pos hμ_pos) (hU2 u k l hkl hk hl) hconc
  have hweightA : ∀ u, ∀ y ∈ N u, |(∑ k : S, if y ∈ A k then (w u k : ℝ) else 0) - μ * m| ≤ p * (μ * m) := by
    intro u y hy
    have hsum_eq : (∑ k : S, if y ∈ U k then qk k * (w u k : ℝ) else 0) =
        μ * (∑ k : S, if y ∈ U k then (w u k : ℝ) / α k else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs with hyU
      · by_cases hpos : 0 < w u k
        · have hqk_eq : qk k = μ / α k := if_pos ⟨u, hpos⟩
          rw [hqk_eq]; ring
        · have hw0 : w u k = 0 := Nat.eq_zero_of_not_pos hpos
          simp [hw0]
      · ring
    have hbase := hUrow u y hy
    have hscaled : |(∑ k : S, if y ∈ U k then qk k * (w u k : ℝ) else 0) - μ * m| ≤
        (p / 2) * (μ * m) := by
      rw [hsum_eq, ← mul_sub, abs_mul, abs_of_pos hμ_pos]
      calc μ * |(∑ k : S, if y ∈ U k then (w u k : ℝ) / α k else 0) - m|
          ≤ μ * ((p / 2) * m) := mul_le_mul_of_nonneg_left hbase hμ_pos.le
        _ = (p / 2) * (μ * m) := by ring
    have hconc := hArow u y
    have htr := abs_sub_le (∑ k : S, if y ∈ A k then (w u k : ℝ) else 0)
      (∑ k : S, if y ∈ U k then qk k * (w u k : ℝ) else 0) (μ * m)
    dsimp only [t₃] at hconc
    have hhalf : (p / 2) * (μ * m) + (p / 2) * (μ * m) = p * (μ * m) := by ring
    exact (htr.trans (add_le_add hconc.le hscaled)).trans_eq hhalf
  -- Phase B: Random orientation of H
  let t : ℝ := Real.sqrt (3 * (n : ℝ) * Real.log (n : ℝ))
  let b : ℕ := ⌈2 * ε * (n : ℝ)⌉₊
  let M : ℕ := ⌈p ^ 2 * μ ^ 2 * (n : ℝ) / 20⌉₊
  let B : ℕ := b + 2 * M
  have hεn_ge1 : 1 ≤ ε * (n : ℝ) := by
    have h1 : (⌈1 / ε⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right _ _).trans hn0
    have h2 : 1 / ε ≤ (n : ℝ) := (Nat.le_ceil _).trans h1
    have h3 := (div_le_iff₀ hε_pos).mp h2
    linarith only [h3]
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have h1_sq : 3 * (n : ℝ) * Real.log (n : ℝ) ≤ (ε * (n : ℝ)) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hlog3N hn_posR.le
    have hL : (n : ℝ) * (3 * Real.log (n : ℝ)) = 3 * (n : ℝ) * Real.log (n : ℝ) := by ring
    have hR : (n : ℝ) * (ε ^ 2 * (n : ℝ)) = (ε * (n : ℝ)) ^ 2 := by ring
    linarith only [hmul, hL, hR]
  have ht_le : t ≤ ε * (n : ℝ) := by
    calc t = Real.sqrt (3 * (n : ℝ) * Real.log (n : ℝ)) := rfl
      _ ≤ Real.sqrt ((ε * (n : ℝ)) ^ 2) := Real.sqrt_le_sqrt h1_sq
      _ = ε * (n : ℝ) := Real.sqrt_sq (by positivity)
  have hb_ge : 2 * ε * (n : ℝ) ≤ (b : ℝ) := Nat.le_ceil _
  have hb_le : (b : ℝ) ≤ 3 * ε * (n : ℝ) := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * ε * (n : ℝ))
    dsimp only [b]; linarith only [hlt, hεn_ge1]
  have hM_ge : p ^ 2 * μ ^ 2 * (n : ℝ) / 20 ≤ (M : ℝ) := Nat.le_ceil _
  have hM_pos : 0 < M := by
    have : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (by positivity) hM_ge
    exact_mod_cast this
  have hM_le : (M : ℝ) ≤ p ^ 2 * μ ^ 2 * (n : ℝ) / 20 + 1 := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ p ^ 2 * μ ^ 2 * (n : ℝ) / 20)
    dsimp only [M]; linarith only [hlt]
  have hB_le : t + (B : ℝ) ≤ (p / 2) * (μ ^ 2 * m) := by
    dsimp only [B, m]
    push_cast
    exact repair_B_bound hp_pos hp_le1 hμ_pos hμ_le1 hn_posR hεn_ge1 ht_le hb_le hM_le
  let I := Unit ⊕ (S ⊕ S × S)
  let L : I → Finset (Fin n) := Sum.elim (fun _ => univ)
    (Sum.elim (fun k => A k) (fun pair => A pair.1 ∩ A pair.2))
  obtain ⟨D, hasymD, hcoverD, hlocalD, hpathD⟩ := orient n I H L t ht0 (orientation_budget_ok hn4)
  have hunder : ∀ u : Fin n, (univ.filter fun v => v ∈ D u ∨ u ∈ D v) = N u := by
    intro u; ext v; simp [N, hcoverD]
  have hDall : ∀ u : Fin n, |((D u).card : ℝ) - (H.degree u : ℝ) / 2| < t := fun u => by
    simpa [L] using hlocalD u (Sum.inl ())
  have hHedges : H.edgeFinset.card = ∑ u : Fin n, a u := by
    rw [show H.edgeFinset.card = (⨆ k : S, G k)ᶜ.edgeFinset.card by
      congr 1; ext e; rw [mem_edgeFinset, mem_edgeFinset, hHeq]]
    exact leftover_edge_budget T C par f hCtree hdisj
  have hDtot : (∑ u : Fin n, (D u).card) = ∑ u : Fin n, a u :=
    (orientation_edge_count H D hasymD hcoverD).trans hHedges
  have hDclose : ∀ u : Fin n, (D u).card ≤ a u + b ∧ a u ≤ (D u).card + b := by
    intro u
    have htr := abs_sub_le ((D u).card : ℝ) ((H.degree u : ℝ) / 2) (a u : ℝ)
    have hzz : |((D u).card : ℝ) - (a u : ℝ)| ≤ (b : ℝ) := by
      have h1 := herr u
      have h2 := hDall u
      dsimp only [ε, μ] at h1 hb_ge ht_le ⊢
      linarith only [htr, h1, h2, ht_le, hb_ge]
    obtain ⟨hleft, hright⟩ := abs_le.mp hzz
    constructor
    · exact_mod_cast (by linarith only [hright] : ((D u).card : ℝ) ≤ (a u : ℝ) + (b : ℝ))
    · exact_mod_cast (by linarith only [hleft] : (a u : ℝ) ≤ ((D u).card : ℝ) + (b : ℝ))
  have hDpaths : ∀ x y, x ≠ y →
      2 * B + n * b / M < (univ.filter fun z => z ∈ D x ∧ y ∈ D z).card := by
    intro x y hxy
    have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
    have hnbM : ((n * b / M : ℕ) : ℝ) ≤ (n : ℝ) * (b : ℝ) / (M : ℝ) := by
      rw [le_div_iff₀ hM_posR]
      exact_mod_cast Nat.div_mul_le_self (n * b) M
    have hratio : (n : ℝ) * (b : ℝ) / (M : ℝ) ≤ 60 * ε * (n : ℝ) / (p ^ 2 * μ ^ 2) := by
      rw [div_le_div_iff₀ hM_posR (by positivity)]
      have h1 : (n : ℝ) * (b : ℝ) * (p ^ 2 * μ ^ 2) ≤ (n : ℝ) * (3 * ε * (n : ℝ)) * (p ^ 2 * μ ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb_le hn_posR.le) (by positivity)
      have h2 : 60 * ε * (n : ℝ) * (p ^ 2 * μ ^ 2 * (n : ℝ) / 20) ≤ 60 * ε * (n : ℝ) * (M : ℝ) :=
        mul_le_mul_of_nonneg_left hM_ge (by positivity)
      exact h1.trans ((le_of_eq (by ring)).trans h2)
    have hratio2 : 60 * ε * (n : ℝ) / (p ^ 2 * μ ^ 2) = 60 / 10000 * p ^ 3 * (n : ℝ) := by
      dsimp only [ε]; field_simp
    have hsmall_term : ((2 * B + n * b / M : ℕ) : ℝ) + t < p ^ 2 * (n : ℝ) / 8 := by
      have hcast : ((2 * B + n * b / M : ℕ) : ℝ) = 2 * (B : ℝ) + ((n * b / M : ℕ) : ℝ) := by
        push_cast; ring
      rw [hcast]
      have h2B : 2 * (B : ℝ) + t ≤ 2 * (t + (B : ℝ)) := by linarith only [ht0]
      have hμ2 : μ ^ 2 ≤ 1 / 1000000 := by norm_num [μ]
      have hp3_le : p ^ 3 ≤ p ^ 2 := by
        have hsq : 0 ≤ p ^ 2 := sq_nonneg p
        nlinarith only [hp_le1, hsq]
      have h1 : 2 * ((p / 2) * (μ ^ 2 * m)) ≤ p ^ 2 * (n : ℝ) / 1000000 := by
        have hp2n : 0 ≤ p ^ 2 * (n : ℝ) := by positivity
        have heq : 2 * ((p / 2) * (μ ^ 2 * m)) = (μ ^ 2 / 2) * (p ^ 2 * (n : ℝ)) := by
          dsimp only [m]; ring
        rw [heq]
        have hhalf : μ ^ 2 / 2 ≤ 1 / 1000000 := by linarith only [hμ2]
        have := mul_le_mul_of_nonneg_right hhalf hp2n
        linarith only [this]
      have h2 : 60 / 10000 * p ^ 3 * (n : ℝ) ≤ 60 / 10000 * p ^ 2 * (n : ℝ) := by
        have := mul_le_mul_of_nonneg_right hp3_le hn_posR.le
        linarith only [this]
      have hpos : 0 < p ^ 2 * (n : ℝ) := by positivity
      linarith only [h2B, hB_le, h1, hnbM, hratio, hratio2, h2, hpos]
    have hlow := (abs_lt.mp (hpathD x y hxy)).1
    have hlo : p ^ 2 * (n : ℝ) / 2 ≤ ((N x ∩ N y).card : ℝ) := hcodeg_lo x y hxy
    exact_mod_cast (by linarith only [hlow, hsmall_term, hlo] :
      ((2 * B + n * b / M : ℕ) : ℝ) < ((univ.filter fun z => z ∈ D x ∧ y ∈ D z).card : ℝ))
  -- Phase C: Repair orientation to exact out-degrees a u
  obtain ⟨E, hasymE, hsubE, hdegE, htouchE⟩ :=
    repair_orientation D a b M hM_pos hasymD hDtot hDclose hDpaths
  have hDdeg : ∀ u, |((D u).card : ℝ) - m| + (B : ℝ) ≤ p * m := by
    intro u
    have htr := abs_sub_le ((D u).card : ℝ) ((H.degree u : ℝ) / 2) m
    have hμ_sq : μ ^ 2 ≤ 1 := by norm_num [μ]
    have h1 : (p / 2) * (μ ^ 2 * m) ≤ (p / 2) * m := by
      have hm_nn : 0 ≤ (p / 2) * m := by positivity
      have heq : (p / 2) * (μ ^ 2 * m) = μ ^ 2 * ((p / 2) * m) := by ring
      rw [heq]; nlinarith only [hμ_sq, hm_nn]
    calc |((D u).card : ℝ) - m| + (B : ℝ)
        ≤ (|((D u).card : ℝ) - (H.degree u : ℝ) / 2| + |(H.degree u : ℝ) / 2 - m|) + (B : ℝ) :=
          add_le_add htr le_rfl
      _ ≤ (t + (p / 2) * m) + (B : ℝ) := add_le_add (add_le_add (hDall u).le (hdeg u)) le_rfl
      _ = (t + (B : ℝ)) + (p / 2) * m := by ring
      _ ≤ (p / 2) * m + (p / 2) * m := add_le_add (hB_le.trans h1) le_rfl
      _ = p * m := by ring
  have hDone : ∀ u (k : S), 0 < w u k → |((D u ∩ A k).card : ℝ) - μ * m| + (B : ℝ) ≤ p * (μ * m) := by
    intro u k hpos
    have hloc := hlocalD u (Sum.inr (Sum.inl k))
    change |((D u ∩ A k).card : ℝ) - ((N u ∩ A k).card : ℝ) / 2| < t at hloc
    have htr := abs_sub_le ((D u ∩ A k).card : ℝ) (((N u ∩ A k).card : ℝ) / 2) (μ * m)
    have hμ_sq : μ ^ 2 ≤ μ := by norm_num [μ]
    have h1 : (p / 2) * (μ ^ 2 * m) ≤ (p / 2) * (μ * m) := by
      have hm_nn : 0 ≤ (p / 2) * m := by positivity
      have heq1 : (p / 2) * (μ ^ 2 * m) = μ ^ 2 * ((p / 2) * m) := by ring
      have heq2 : (p / 2) * (μ * m) = μ * ((p / 2) * m) := by ring
      rw [heq1, heq2]; exact mul_le_mul_of_nonneg_right hμ_sq hm_nn
    have h2 := honeA u k hpos
    calc |((D u ∩ A k).card : ℝ) - μ * m| + (B : ℝ)
        ≤ (|((D u ∩ A k).card : ℝ) - ((N u ∩ A k).card : ℝ) / 2| +
           |((N u ∩ A k).card : ℝ) / 2 - μ * m|) + (B : ℝ) :=
          add_le_add htr le_rfl
      _ ≤ (t + (p / 2) * (μ * m)) + (B : ℝ) := add_le_add (add_le_add hloc.le h2) le_rfl
      _ = (t + (B : ℝ)) + (p / 2) * (μ * m) := by ring
      _ ≤ (p / 2) * (μ * m) + (p / 2) * (μ * m) := add_le_add (hB_le.trans h1) le_rfl
      _ = p * (μ * m) := by ring
  have hDtwo : ∀ u (k l : S), k ≠ l → 0 < w u k → 0 < w u l →
      |((D u ∩ A k ∩ A l).card : ℝ) - μ ^ 2 * m| + (B : ℝ) ≤ p * (μ ^ 2 * m) := by
    intro u k l hkl hk hl
    have hloc := hlocalD u (Sum.inr (Sum.inr (k, l)))
    change |((D u ∩ (A k ∩ A l)).card : ℝ) - ((N u ∩ (A k ∩ A l)).card : ℝ) / 2| < t at hloc
    rw [Finset.inter_assoc]
    have htr := abs_sub_le ((D u ∩ (A k ∩ A l)).card : ℝ)
      (((N u ∩ (A k ∩ A l)).card : ℝ) / 2) (μ ^ 2 * m)
    have h2 := htwoA u k l hkl hk hl
    calc |((D u ∩ (A k ∩ A l)).card : ℝ) - μ ^ 2 * m| + (B : ℝ)
        ≤ (|((D u ∩ (A k ∩ A l)).card : ℝ) - ((N u ∩ (A k ∩ A l)).card : ℝ) / 2| +
           |((N u ∩ (A k ∩ A l)).card : ℝ) / 2 - μ ^ 2 * m|) + (B : ℝ) :=
          add_le_add htr le_rfl
      _ ≤ (t + (p / 2) * (μ ^ 2 * m)) + (B : ℝ) := add_le_add (add_le_add hloc.le h2) le_rfl
      _ = (t + (B : ℝ)) + (p / 2) * (μ ^ 2 * m) := by ring
      _ ≤ (p / 2) * (μ ^ 2 * m) + (p / 2) * (μ ^ 2 * m) := add_le_add hB_le le_rfl
      _ = p * (μ ^ 2 * m) := by ring
  have hDrow : ∀ u y, y ∈ (univ.filter fun t => t ∈ D u ∨ u ∈ D t) →
      |(∑ k : S, if y ∈ A k then (w u k : ℝ) else 0) - μ * m| ≤ p * (μ * m) := by
    intro u y hy
    rw [hunder u] at hy
    exact hweightA u y hy
  have hDcodeg : ∀ u v, u ≠ v →
      (((univ.filter fun t => t ∈ D u ∨ u ∈ D t) ∩
        (univ.filter fun t => t ∈ D v ∨ v ∈ D t)).card : ℝ) ≤ 2 * p ^ 2 * (n : ℝ) := by
    intro u v huv
    rw [hunder u, hunder v]
    exact hcodeg_hi u v huv
  have hDin : ∀ k : S, ∀ y ∈ A k,
      (∑ u : Fin n, if u ∈ (univ.filter fun t => t ∈ D y ∨ y ∈ D t) then (w u k : ℝ) else 0) ≤
        10 * p ^ 2 * (n : ℝ) / μ := by
    intro k y hy
    simp_rw [hunder y]
    exact hUin k y (hAsub k hy)
  obtain ⟨hEdeg, hEone, hErow, hEtwo, hEcodeg, hEin⟩ :=
    stable_estimates D E w A B μ p m (n : ℝ) hsubE htouchE hDdeg hDone hDtwo hDrow hDcodeg hDin
  have hEmass : ∀ k : S, (∑ u : Fin n, (w u k : ℝ)) ≤ p * (n : ℝ) / μ := by
    intro k
    have heq : (∑ u : Fin n, (w u k : ℝ)) = (Nat.card {v : Fin k // v ∉ C k} : ℝ) := by
      exact_mod_cast sum_w_eq_omitted C par f k
    rw [heq]
    exact hguest_mass k
  -- Phase D: Colored leaf matching and packing completion
  obtain ⟨g, hperm, huniq⟩ :=
    completeN C (fun k x => f k (par k x)) E A
      ⟨fun u => (hdegE u).symm, hEdeg, hw_le_d, hEone, hErow, hEtwo, hEcodeg, hEmass, hEin⟩
  apply packing_of_leaf_assignments T C par (fun k x y h => (hpar_both k x).2 y h) f hdisj g
    (fun k x y he => hAfresh k y (he ▸ (mem_inter.mp (hperm k x)).2))
    (fun u v => v ∈ E u) hasymE _ (fun k x => (mem_inter.mp (hperm k x)).1) huniq
  intro k u v huv hGk
  have hHadj : H.Adj u v := (hcoverD u v).mp (hsubE u v huv)
  rw [hHeq] at hHadj
  exact ((SimpleGraph.compl_adj _ _ _).mp hHadj).2 (SimpleGraph.iSup_adj.mpr ⟨k, hGk⟩)

end OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R2_H1_R2
