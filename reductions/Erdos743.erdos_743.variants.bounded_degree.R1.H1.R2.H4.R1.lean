import OMAReductions.R_Erdos743_erdos_743_variants_bounded_degree_R1_H1_R2

-- Reduction Erdos743.erdos_743.variants.bounded_degree.R1.H1.R2.H4.R1 of step Erdos743.erdos_743.variants.bounded_degree.R1.H1.R2.H4
-- Credit: @bigdegenenergy

/-!
Decompose the bare-path tree-packing theorem with parity reservoir `R1.H1.R2.H4`
(Allen-Boettcher-Clemens-Hladky-Piguet-Taraz, arXiv:2106.11720, Theorem 10)
into four orthogonal stages:
1. `H1`: Stripped undirected almost-perfect core packing (Stage A) excising `m` bare paths
   of 10 interior vertices (11 edges) from each tree in `J` and two non-adjacent
   leaves from each tree in `K`, tracking only the raw uncovered sets `U k` and leftover
   graph `H` (with no subsampled sets `A k`, orientation `D`, or concentration parameters).
2. `H2`: Finite-space independent random subsampling of `A k ⊆ U k` with probabilities
   `q k = (1/8) / α k` via Hoeffding's inequality and a union bound.
3. `H3`: Stage B parity correction assigning the `2 * K.card` leaves of `K` along edges
   of `H` into `A k` to realize any even-cardinality target parity set `O` with pairwise
   distinct edges, distinct leaves per tree, bounded destination load, and exact incident
   degree accounting.
4. `H4`: Bare-path completion (Stages C-G) decomposing the parity-matched quasirandom
   leftover graph `R` into edge-disjoint 11-edge bare paths connecting prescribed
   endpoint pairs with tree-disjoint interiors in `A k`.
-/

namespace OMA.R_Erdos743_erdos_743_variants_bounded_degree_R1_H1_R2_H4_R1

open Filter Finset SimpleGraph Real Function
open scoped Classical

/-- Stripped undirected almost-perfect core packing with bare-path and parity-leaf reserves
(Stage A), tracking only the raw uncovered host sets `U k` and leftover graph `H`. -/
def H1 : Prop :=
  ∀ q>(0:ℝ), ∃ p∈Set.Ioo 0 q, ∀ ε>(0:ℝ), ∃ c>(0:ℝ),
  ∀ᶠ n:ℕ in atTop, let S:=Set.Icc 2 n; let V:=Fin n
  ∀ (T:∀ k, SimpleGraph (Fin k)) (J K:Finset ℕ) (bp:∀ k:J, Fin (n/1000)×Fin 12→Fin k)
    (L P:∀ k:K, Fin 2→Fin k),
  (∀ k∈S, (T k).IsTree ∧ ((T k).maxDegree:ℝ)≤c*n/log n) →
  J⊆Icc ((n+3)/4) (n/2) → #J=n/1000 →
  (∀ k:J, Injective (bp k) ∧ (∀ i (j:Fin 11), (T k).Adj (bp k (i,j.castSucc)) (bp k (i,j.succ))) ∧
    ∀ i j, (T k).degree (bp k (i,j))=2) →
  K⊆Icc 3 (3*n/4) → Disjoint J K → 4*n≤3*(2*#K) →
  (∀ k:K, L k 0≠L k 1 ∧ P k 0≠L k 1 ∧ ∀ b z, (T k).Adj (L k b) z ↔ z=P k b) →
  ∃ (m:ℕ) (hm:m≤n/1000) (f:∀ k, Fin k→V) (H:SimpleGraph V),
  let F {α} [Fintype α] (Q:α→Prop) := #(univ.filter Q)
  let b (k:J) (i:Fin m) j := bp k (⟨i.1,by omega⟩,j)
  let C k := {x:Fin k | (∀ h:k∈J, ∀ i (j:Fin 10), x≠b ⟨k,h⟩ i ⟨j.1+1,by omega⟩) ∧ ∀ h:k∈K, ∀ r, x≠L ⟨k,h⟩ r}
  let E k x y := ∃ a d, a∈C k ∧ d∈C k ∧ (T k).Adj a d ∧ f k a=x ∧ f k d=y
  let U k:Finset V := univ.filter fun v => ∀ x:Fin k, x∈C k → f k x≠v
  let α k:ℝ := (#(U k):ℝ)/(n:ℝ)
  let pK (s:K×Fin 2) := f s.1 (P s.1 s.2)
  let u k i := f k.1 (b k i 0); let v k i := f k.1 (b k i 11)
  let eJ k x := F (fun i => u k i=x) + F (fun i => v k i=x)
  let nr (x y:ℝ) := |x-y|≤ε*y
  (∀ k∈S, Set.InjOn (f k) (C k)) ∧ (∀ k∈S, ∀ l∈S, k<l → ∀ x y, E k x y → ¬E l x y) ∧
  (∀ k∈S, ∀ x y, H.Adj x y → ¬E k x y) ∧ #H.edgeFinset=2*#K+11*#J*m ∧
  (∀ x, (F (fun s => pK s=x))^4≤n) ∧
  (∀ X:Finset V, 1≤#X → #X≤2 → nr (∑ s:K×Fin 2, if ∀ x∈X, H.Adj (pK s) x ∧ x∈U s.1 then (α s.1)⁻¹^#X else 0) (p^#X*(2*#K))) ∧
  (∀ (X:Finset V) (Y:Finset ℕ), Y⊆J∪K → #X≤2 → #Y≤2 → nr (F fun z => (∀ x∈X, H.Adj x z) ∧ ∀ k∈Y, z∈U k) (p^#X*(∏ k∈Y, α k)*n)) ∧
  (∀ X:Finset V, #X≤2 → nr (∑ k:J, if ∀ x∈X, x∈U k then (α k.1)⁻¹^#X else 0) (#J)) ∧
  (∀ x (Y:Finset V), #Y≤1 → x∉Y → nr (∑ k:J, if ∀ y∈Y, y∈U k then (α k.1)⁻¹^#Y*(eJ k x:ℝ) else 0) (p*n/11)) ∧
  (∀ x y, x≠y → (∑ k:J, (F fun i => s(u k i,v k i)=s(x,y):ℝ))≤ε*p^2*n)

/-- Independent random subsampling of `A k ⊆ U k` with probabilities `q k`, concentrating
the four Stage-A/B/C statistics simultaneously via Hoeffding's inequality. -/
def H2 : Prop :=
  ∀ (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (H : SimpleGraph (Fin n)) (U : ι → Finset (Fin n)) (q : ι → ℝ)
    (Ksub Jsub : Finset ι) (pK : ι → Fin 2 → Fin n) (eJ : ι → Fin n → ℕ)
    (N : ℕ) (t : ℝ),
    0 < N → n ≤ N → Fintype.card ι ≤ N → 0 < t →
    (∀ k, 0 ≤ q k ∧ q k ≤ 1) →
    (∀ k x, eJ k x ≤ 1) →
    ((4 * (N + 1) ^ 4 : ℕ) : ℝ) * 2 * Real.exp (-t ^ 2 / (2 * (N : ℝ))) < 1 →
    ∃ A : ι → Finset (Fin n),
      (∀ k, A k ⊆ U k) ∧
      (∀ X : Finset (Fin n), 1 ≤ X.card → X.card ≤ 2 →
        |(∑ k ∈ Ksub, ∑ b : Fin 2, if ∀ x ∈ X, H.Adj (pK k b) x ∧ x ∈ A k then (1 : ℝ) else 0) -
         (∑ k ∈ Ksub, ∑ b : Fin 2, if ∀ x ∈ X, H.Adj (pK k b) x ∧ x ∈ U k then (q k) ^ X.card else 0)| < t) ∧
      (∀ (X : Finset (Fin n)) (Y : Finset ι), X.card ≤ 2 → Y.card ≤ 2 →
        |((univ.filter fun z => (∀ x ∈ X, H.Adj x z) ∧ ∀ k ∈ Y, z ∈ A k).card : ℝ) -
         (∏ k ∈ Y, q k) * ((univ.filter fun z => (∀ x ∈ X, H.Adj x z) ∧ ∀ k ∈ Y, z ∈ U k).card : ℝ)| < t) ∧
      (∀ X : Finset (Fin n), X.card ≤ 2 →
        |((Jsub.filter fun k => ∀ x ∈ X, x ∈ A k).card : ℝ) -
         (∑ k ∈ Jsub, if ∀ x ∈ X, x ∈ U k then (q k) ^ X.card else 0)| < t) ∧
      (∀ x y : Fin n,
        |(∑ k ∈ Jsub, if y ∈ A k then (eJ k x : ℝ) else 0) -
         (∑ k ∈ Jsub, if y ∈ U k then q k * (eJ k x : ℝ) else 0)| < t)

/-- Stage B parity correction on an undirected graph `H`: assigns the `2 * card ι` leaves
into `A k` along edges of `H` to match any even-cardinality target parity set `O` with
pairwise distinct edges, distinct leaves per tree, bounded destination load, and exact
incident edge accounting. -/
def H3 : Prop :=
  ∀ (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (H : SimpleGraph (Fin n)) (pK : ι × Fin 2 → Fin n) (A : ι → Finset (Fin n))
    (O : Finset (Fin n)) (μ p ε' t : ℝ) (Δ M : ℕ),
    0 < μ → μ ≤ 1 → 0 < p → p < 1 / 2 → 0 < ε' → ε' ≤ 1 / 100 →
    1 ≤ Δ → 1 ≤ M → 0 ≤ t → t ≤ (μ * p) ^ 2 * (n : ℝ) / 400 →
    4 * n ≤ 3 * (2 * Fintype.card ι) → Even O.card →
    10 ≤ (98 / 100 : ℝ) * (μ * p / 2) * (n : ℝ) →
    ((n + n ^ 2 + Fintype.card ι ^ 2 * n ^ 2 : ℕ) : ℝ) * 2 *
      Real.exp (-2 * t ^ 2 / ((Δ : ℝ) ^ 2 * (n : ℝ))) < 1 →
    (∀ x, (univ.filter fun s : ι × Fin 2 => pK s = x).card ≤ Δ) →
    ((Fintype.card ι / M + 2 * Δ + 2 : ℕ) : ℝ) + t ≤ (1 - ε') * p ^ 2 * μ ^ 2 * (n : ℝ) / 4 →
    (∀ X : Finset (Fin n), 1 ≤ X.card → X.card ≤ 2 →
      |((univ.filter fun s : ι × Fin 2 => ∀ x ∈ X, H.Adj (pK s) x ∧ x ∈ A s.1).card : ℝ) -
        (p * μ) ^ X.card * (2 * Fintype.card ι : ℝ)| ≤
        ε' * ((p * μ) ^ X.card * (2 * Fintype.card ι : ℝ))) →
    (∀ (x y : Fin n) (k₁ k₂ : ι), x ≠ y → k₁ ≠ k₂ →
      |((H.neighborFinset x ∩ H.neighborFinset y ∩ (A k₁ ∩ A k₂)).card : ℝ) -
        p ^ 2 * μ ^ 2 * (n : ℝ)| ≤ ε' * (p ^ 2 * μ ^ 2 * (n : ℝ))) →
    ∃ w : ι × Fin 2 → Fin n,
      (∀ s, H.Adj (pK s) (w s) ∧ w s ∈ A s.1) ∧
      (∀ k : ι, w (k, 0) ≠ w (k, 1)) ∧
      (∀ s₁ s₂, s₁ ≠ s₂ → s(pK s₁, w s₁) ≠ s(pK s₂, w s₂)) ∧
      (∀ v : Fin n, Odd (univ.filter fun s : ι × Fin 2 => w s = v).card ↔ v ∈ O) ∧
      (∀ v : Fin n, (univ.filter fun s : ι × Fin 2 => w s = v).card ≤ 2 * M + 1) ∧
      (univ.image fun s : ι × Fin 2 => s(pK s, w s)).card = 2 * Fintype.card ι ∧
      (∀ x : Fin n,
        (univ.filter fun y : Fin n => s(x, y) ∈ (univ.image fun s : ι × Fin 2 => s(pK s, w s))).card =
          (univ.filter fun s : ι × Fin 2 => pK s = x).card +
          (univ.filter fun s : ι × Fin 2 => w s = x).card)

/-- Bare-path completion decomposing a parity-matched quasirandom leftover graph `R` into
edge-disjoint 11-edge bare paths with prescribed endpoints and tree-disjoint interiors (Stages C-G). -/
def H4 : Prop :=
  ∀ μ : ℝ, 0 < μ → μ ≤ 1 → ∃ q > (0 : ℝ), ∀ p ∈ Set.Ioo 0 q, ∃ ε > (0 : ℝ),
  ∀ᶠ n : ℕ in atTop,
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (m : ℕ) (R : SimpleGraph (Fin n))
    (A : ι → Finset (Fin n)) (u v : ι → Fin m → Fin n),
  let eJ (k : ι) x := (univ.filter fun i => u k i = x).card + (univ.filter fun i => v k i = x).card
  let dem x := ∑ k : ι, eJ k x
  let nr (x y : ℝ) := |x - y| ≤ ε * y
  Fintype.card ι = n / 1000 → R.edgeFinset.card = 11 * Fintype.card ι * m →
  (∀ k i, u k i ≠ v k i ∧ u k i ∉ A k ∧ v k i ∉ A k) →
  (∀ k i₁ i₂, i₁ ≠ i₂ → u k i₁ ≠ u k i₂ ∧ v k i₁ ≠ v k i₂ ∧ u k i₁ ≠ v k i₂) →
  (∀ x, Even (R.degree x + dem x)) →
  (∀ (X : Finset (Fin n)) (Y : Finset ι), X.card ≤ 2 → Y.card ≤ 2 →
    nr ((univ.filter fun z => (∀ x ∈ X, R.Adj x z) ∧ ∀ k ∈ Y, z ∈ A k).card) (p ^ X.card * μ ^ Y.card * n)) →
  (∀ X : Finset (Fin n), X.card ≤ 2 →
    nr ((univ.filter fun k : ι => ∀ x ∈ X, x ∈ A k).card) (μ ^ X.card * Fintype.card ι)) →
  (∀ x (Y : Finset (Fin n)), Y.card ≤ 1 → x ∉ Y →
    nr ((∑ k : ι, if ∀ y ∈ Y, y ∈ A k then eJ k x else 0 : ℕ)) (μ ^ Y.card * p * n / 11)) →
  (∀ x y, x ≠ y → (∑ k : ι, ((univ.filter fun i => s(u k i, v k i) = s(x, y)).card : ℝ)) ≤ ε * p ^ 2 * n) →
  ∃ path : ι → Fin m × Fin 10 → Fin n,
    let seq (k : ι) (i : Fin m) (j : Fin 12) : Fin n :=
      if h0 : j.1 = 0 then u k i else if h11 : j.1 = 11 then v k i
      else path k (i, ⟨j.1 - 1, by omega⟩)
    (∀ k i j, path k (i, j) ∈ A k) ∧ (∀ k, Injective (path k)) ∧
    (∀ k i (r : Fin 11), R.Adj (seq k i r.castSucc) (seq k i r.succ)) ∧
    ∀ k₁ i₁ (r₁ : Fin 11) k₂ i₂ (r₂ : Fin 11), (k₁, i₁, r₁) ≠ (k₂, i₂, r₂) →
      s(seq k₁ i₁ r₁.castSucc, seq k₁ i₁ r₁.succ) ≠ s(seq k₂ i₂ r₂.castSucc, seq k₂ i₂ r₂.succ)

section Helpers

private lemma even_card_filter_odd {α : Type*} [Fintype α] (g : α → ℕ)
    (h : Even (∑ a : α, g a)) : Even (univ.filter fun a : α => Odd (g a)).card := by
  have hmod : (∑ a : α, g a) % 2 = (univ.filter fun a : α => Odd (g a)).card % 2 := by
    have h1 : (∑ a : α, g a) % 2 = (∑ a : α, g a % 2) % 2 := Finset.sum_nat_mod univ 2 g
    have h2 : ∑ a : α, g a % 2 = (univ.filter fun a : α => Odd (g a)).card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      rcases Nat.even_or_odd (g a) with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hno : ¬ Odd (g a) := by rw [Nat.not_odd_iff_even]; exact ⟨k, hk⟩
        rw [if_neg hno, hk]; omega
      · have ho : Odd (g a) := ⟨k, hk⟩
        rw [if_pos ho, hk]; omega
    rw [h1, h2]
  rw [Nat.even_iff] at h ⊢
  omega

private lemma stable_sub_near {h r y ε B : ℝ} (hB : |h - y| + B ≤ ε * y)
    (hle : r ≤ h) (hge : h ≤ r + B) : |r - y| ≤ ε * y := by
  have h1 := le_abs_self (h - y)
  have h2 := neg_le_abs (h - y)
  apply abs_le.mpr
  constructor <;> linarith

private lemma filter_card_eq_card {α : Type*} [Fintype α]
    {P : α → Prop} {inst : DecidablePred P} {s : Finset α} (h : ∀ a, P a ↔ a ∈ s) :
    (@Finset.filter α P inst univ).card = s.card := by
  have heq : @Finset.filter α P inst univ = s := by ext a; simp [h]
  rw [heq]

private lemma deleted_graph_props {n : ℕ} (H R : SimpleGraph (Fin n))
    (E : Finset (Sym2 (Fin n))) (hE : E ⊆ H.edgeFinset)
    (hR : ∀ u v, R.Adj u v ↔ H.Adj u v ∧ s(u, v) ∉ E) :
    let inc (x : Fin n) : Finset (Fin n) := univ.filter fun y => s(x, y) ∈ E
    R.edgeFinset.card + E.card = H.edgeFinset.card ∧
    (∀ x, R.degree x + (inc x).card = H.degree x) ∧
    (∀ (X : Finset (Fin n)) (P : Fin n → Prop),
      (univ.filter fun z => (∀ x ∈ X, R.Adj x z) ∧ P z).card ≤
        (univ.filter fun z => (∀ x ∈ X, H.Adj x z) ∧ P z).card ∧
      (univ.filter fun z => (∀ x ∈ X, H.Adj x z) ∧ P z).card ≤
        (univ.filter fun z => (∀ x ∈ X, R.Adj x z) ∧ P z).card + ∑ x ∈ X, (inc x).card) := by
  intro inc
  have hR_edges : R.edgeFinset = H.edgeFinset \ E := by
    ext e
    induction e using Sym2.inductionOn with
    | _ u v => simp [hR, SimpleGraph.mem_edgeFinset, Finset.mem_sdiff]
  have hcard_e : R.edgeFinset.card + E.card = H.edgeFinset.card := by
    rw [hR_edges, Finset.card_sdiff_add_card_eq_card hE]
  have hinc_sub : ∀ x, inc x ⊆ H.neighborFinset x := by
    intro x y hy
    simp only [inc, mem_filter, mem_univ, true_and] at hy
    have hmem := hE hy
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hmem
    exact (SimpleGraph.mem_neighborFinset H x y).mpr hmem
  have hR_nb : ∀ x, R.neighborFinset x = H.neighborFinset x \ inc x := by
    intro x; ext y
    simp [hR, inc, SimpleGraph.mem_neighborFinset, Finset.mem_sdiff]
  refine ⟨hcard_e, ?_, ?_⟩
  · intro x
    rw [← R.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree, hR_nb x,
      Finset.card_sdiff_add_card_eq_card (hinc_sub x)]
  · intro X P
    have hsub : (univ.filter fun z => (∀ x ∈ X, R.Adj x z) ∧ P z) ⊆
        (univ.filter fun z => (∀ x ∈ X, H.Adj x z) ∧ P z) := by
      intro z hz
      simp only [mem_filter, mem_univ, true_and] at hz ⊢
      exact ⟨fun x hx => ((hR x z).mp (hz.1 x hx)).1, hz.2⟩
    have hdiff : (univ.filter fun z => (∀ x ∈ X, H.Adj x z) ∧ P z) \
        (univ.filter fun z => (∀ x ∈ X, R.Adj x z) ∧ P z) ⊆ X.biUnion inc := by
      intro z hz
      simp only [Finset.mem_sdiff, mem_filter, mem_univ, true_and, mem_biUnion, inc] at hz ⊢
      by_contra hnone
      push Not at hnone
      exact hz.2 ⟨fun x hx => (hR x z).mpr ⟨hz.1.1 x hx, hnone x hx⟩, hz.1.2⟩
    refine ⟨Finset.card_le_card hsub, ?_⟩
    have h1 := Finset.card_le_card_sdiff_add_card
      (s := univ.filter fun z => (∀ x ∈ X, H.Adj x z) ∧ P z)
      (t := univ.filter fun z => (∀ x ∈ X, R.Adj x z) ∧ P z)
    have h2 := (Finset.card_le_card hdiff).trans Finset.card_biUnion_le
    omega

private lemma bare_path_interior_neighbors {k m : ℕ} (G : SimpleGraph (Fin k))
    (bp : Fin m × Fin 12 → Fin k)
    (hinj : Injective bp)
    (hadj : ∀ i (j : Fin 11), G.Adj (bp (i, j.castSucc)) (bp (i, j.succ)))
    (hdeg : ∀ i j, G.degree (bp (i, j)) = 2)
    (i : Fin m) (j : Fin 10) {y : Fin k}
    (hxy : G.Adj (bp (i, ⟨j.val + 1, by omega⟩)) y) :
    y = bp (i, ⟨j.val, by omega⟩) ∨ y = bp (i, ⟨j.val + 2, by omega⟩) := by
  let v := bp (i, ⟨j.val + 1, by omega⟩)
  let a := bp (i, ⟨j.val, by omega⟩)
  let b := bp (i, ⟨j.val + 2, by omega⟩)
  have hva : G.Adj v a := (hadj i ⟨j.val, by omega⟩).symm
  have hvb : G.Adj v b := hadj i ⟨j.val + 1, by omega⟩
  have hab : a ≠ b := by
    intro h
    have := hinj h
    simp only [Prod.mk.injEq, Fin.ext_iff] at this
    omega
  have hsub : ({a, b} : Finset (Fin k)) ⊆ G.neighborFinset v := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rw [SimpleGraph.mem_neighborFinset]
    rcases hz with rfl | rfl
    · exact hva
    · exact hvb
  have hcard : ({a, b} : Finset (Fin k)).card = (G.neighborFinset v).card := by
    rw [Finset.card_pair hab, SimpleGraph.card_neighborFinset_eq_degree, hdeg]
  have heq : ({a, b} : Finset (Fin k)) = G.neighborFinset v :=
    Finset.eq_of_subset_of_card_le hsub hcard.ge
  have hy : y ∈ ({a, b} : Finset (Fin k)) := by
    rw [heq, SimpleGraph.mem_neighborFinset]
    exact hxy
  simpa only [mem_insert, mem_singleton] using hy

private lemma leaf_edge_packing_assembly {n m : ℕ}
    (T : ∀ k, SimpleGraph (Fin k)) (J K : Finset ℕ)
    (hdisj : Disjoint J K)
    (bp : ∀ k : J, Fin m × Fin 12 → Fin k)
    (L P : ∀ k : K, Fin 2 → Fin k)
    (C : ∀ k, Set (Fin k))
    (core : ∀ k, Fin k → Fin n)
    (H R : SimpleGraph (Fin n))
    (A : ℕ → Finset (Fin n))
    (w : K × Fin 2 → Fin n)
    (path : J → Fin m × Fin 10 → Fin n)
    (hbp : ∀ k : J, Injective (bp k) ∧
      (∀ i (j : Fin 11), (T k).Adj (bp k (i, j.castSucc)) (bp k (i, j.succ))) ∧
      (∀ i j, (T k).degree (bp k (i, j)) = 2))
    (hKleaf : ∀ k : K, L k 0 ≠ L k 1 ∧ P k 0 ≠ L k 1 ∧ ∀ b z, (T k).Adj (L k b) z ↔ z = P k b)
    (hC : ∀ k ∈ Set.Icc 2 n, ∀ x : Fin k, x ∈ C k ↔
      (∀ hJ : k ∈ J, ∀ (i : Fin m) (j : Fin 10),
        x ≠ bp ⟨k, hJ⟩ (i, ⟨j.val + 1, by omega⟩)) ∧
      (∀ hK : k ∈ K, ∀ r, x ≠ L ⟨k, hK⟩ r))
    (hcore_inj : ∀ k ∈ Set.Icc 2 n, Set.InjOn (core k) (C k))
    (hcore_disj : ∀ k ∈ Set.Icc 2 n, ∀ l ∈ Set.Icc 2 n, k < l →
      ∀ u v, (∃ a d, a ∈ C k ∧ d ∈ C k ∧ (T k).Adj a d ∧ core k a = u ∧ core k d = v) →
      ¬ (∃ a d, a ∈ C l ∧ d ∈ C l ∧ (T l).Adj a d ∧ core l a = u ∧ core l d = v))
    (hH_free : ∀ k ∈ Set.Icc 2 n, ∀ u v, H.Adj u v →
      ¬ (∃ a d, a ∈ C k ∧ d ∈ C k ∧ (T k).Adj a d ∧ core k a = u ∧ core k d = v))
    (hA : ∀ k ∈ Set.Icc 2 n, ∀ x ∈ C k, core k x ∉ A k)
    (hw_mem : ∀ s : K × Fin 2, H.Adj (core s.1 (P s.1 s.2)) (w s) ∧ w s ∈ A s.1)
    (hw_tree : ∀ k : K, w (k, 0) ≠ w (k, 1))
    (hw_uniq : ∀ s₁ s₂ : K × Fin 2, s₁ ≠ s₂ →
      s(core s₁.1 (P s₁.1 s₁.2), w s₁) ≠ s(core s₂.1 (P s₂.1 s₂.2), w s₂))
    (hR_sub : ∀ u v, R.Adj u v → H.Adj u v ∧
      ∀ s : K × Fin 2, s(u, v) ≠ s(core s.1 (P s.1 s.2), w s))
    (hpath_mem : ∀ k i j, path k (i, j) ∈ A k.1)
    (hpath_inj : ∀ k, Injective (path k))
    (hpath_adj : ∀ k i (r : Fin 11),
      let seq (j : Fin 12) : Fin n :=
        if h0 : j.val = 0 then core k.1 (bp k (i, 0))
        else if h11 : j.val = 11 then core k.1 (bp k (i, 11))
        else path k (i, ⟨j.val - 1, by omega⟩)
      R.Adj (seq r.castSucc) (seq r.succ))
    (hpath_uniq : ∀ k₁ i₁ (r₁ : Fin 11) k₂ i₂ (r₂ : Fin 11),
      let seq (k : J) (i : Fin m) (j : Fin 12) : Fin n :=
        if h0 : j.val = 0 then core k.1 (bp k (i, 0))
        else if h11 : j.val = 11 then core k.1 (bp k (i, 11))
        else path k (i, ⟨j.val - 1, by omega⟩)
      (k₁, i₁, r₁) ≠ (k₂, i₂, r₂) →
      s(seq k₁ i₁ r₁.castSucc, seq k₁ i₁ r₁.succ) ≠
        s(seq k₂ i₂ r₂.castSucc, seq k₂ i₂ r₂.succ)) :
    Erdos743.IsPacking n (Set.Icc 2 n) T := by
  have hP_ne_L : ∀ (k : K) (b r : Fin 2), P k b ≠ L k r := by
    intro k b r heq
    have hadj : (T k).Adj (L k b) (P k b) := ((hKleaf k).2.2 b (P k b)).mpr rfl
    rw [heq] at hadj
    fin_cases b <;> fin_cases r
    · exact (T k).ne_of_adj hadj rfl
    · exact (hKleaf k).2.1 (((hKleaf k).2.2 0 (L k 1)).mp hadj).symm
    · exact (hKleaf k).2.1 (((hKleaf k).2.2 0 (L k 1)).mp hadj.symm).symm
    · exact (T k).ne_of_adj hadj rfl
  have hnotC : ∀ (k : Set.Icc 2 n) (x : Fin k.1), x ∉ C k.1 →
      (∃ (hJ : k.1 ∈ J) (i : Fin m) (j : Fin 10), x = bp ⟨k.1, hJ⟩ (i, ⟨j.val + 1, by omega⟩)) ∨
      (∃ (hK : k.1 ∈ K) (b : Fin 2), x = L ⟨k.1, hK⟩ b) := by
    intro k x hx
    rw [hC k.1 k.2] at hx
    by_cases h1 : ∀ hJ : k.1 ∈ J, ∀ (i : Fin m) (j : Fin 10),
        x ≠ bp ⟨k.1, hJ⟩ (i, ⟨j.val + 1, by omega⟩)
    · right
      have h2 : ¬ ∀ hK : k.1 ∈ K, ∀ r, x ≠ L ⟨k.1, hK⟩ r := fun h2 => hx ⟨h1, h2⟩
      push Not at h2
      exact h2
    · left
      push Not at h1
      exact h1
  let parK (s : K × Fin 2) : Fin n := core s.1 (P s.1 s.2)
  let seq (k : J) (i : Fin m) (j : Fin 12) : Fin n :=
    if h0 : j.val = 0 then core k.1 (bp k (i, 0))
    else if h11 : j.val = 11 then core k.1 (bp k (i, 11))
    else path k (i, ⟨j.val - 1, by omega⟩)
  let f (k : Set.Icc 2 n) (x : Fin k.1) : Fin n :=
    if hx : x ∈ C k.1 then core k.1 x
    else if hJ : k.1 ∈ J then
      have hex : ∃ p : Fin m × Fin 10, x = bp ⟨k.1, hJ⟩ (p.1, ⟨p.2.val + 1, by omega⟩) := by
        rcases hnotC k x hx with ⟨_, i, j, hij⟩ | ⟨hK, _⟩
        · exact ⟨(i, j), hij⟩
        · exact False.elim (Finset.disjoint_left.mp hdisj hJ hK)
      path ⟨k.1, hJ⟩ (Classical.choose hex)
    else
      have hK : k.1 ∈ K := by
        rcases hnotC k x hx with ⟨hJ', _⟩ | ⟨hK', _⟩
        · exact False.elim (hJ hJ')
        · exact hK'
      if x = L ⟨k.1, hK⟩ 0 then w (⟨k.1, hK⟩, 0) else w (⟨k.1, hK⟩, 1)
  have hf_core : ∀ (k : Set.Icc 2 n) (x : Fin k.1), x ∈ C k.1 → f k x = core k.1 x := by
    intro k x hx; simp [f, hx]
  have hf_bp : ∀ (k : Set.Icc 2 n) (hJ : k.1 ∈ J) (i : Fin m) (j : Fin 12),
      f k (bp ⟨k.1, hJ⟩ (i, j)) = seq ⟨k.1, hJ⟩ i j := by
    intro k hJ i j
    by_cases h0 : j.val = 0
    · have hj : j = 0 := Fin.ext h0
      subst hj
      have hmem : bp ⟨k.1, hJ⟩ (i, 0) ∈ C k.1 := by
        rw [hC k.1 k.2]
        refine ⟨fun _ i' j' heq => ?_, fun hK => False.elim (Finset.disjoint_left.mp hdisj hJ hK)⟩
        have := (hbp ⟨k.1, hJ⟩).1 heq
        simp only [Prod.mk.injEq, Fin.ext_iff] at this
        omega
      simp [hf_core k _ hmem, seq]
    · by_cases h11 : j.val = 11
      · have hj : j = 11 := Fin.ext h11
        subst hj
        have hmem : bp ⟨k.1, hJ⟩ (i, 11) ∈ C k.1 := by
          rw [hC k.1 k.2]
          refine ⟨fun _ i' j' heq => ?_, fun hK => False.elim (Finset.disjoint_left.mp hdisj hJ hK)⟩
          have := (hbp ⟨k.1, hJ⟩).1 heq
          simp only [Prod.mk.injEq, Fin.ext_iff] at this
          omega
        simp [hf_core k _ hmem, seq]
      · have hnot : bp ⟨k.1, hJ⟩ (i, j) ∉ C k.1 := by
          rw [hC k.1 k.2]
          intro h
          apply h.1 hJ i ⟨j.val - 1, by omega⟩
          congr 1; ext <;> simp <;> omega
        simp only [f, dif_neg hnot, dif_pos hJ, seq, dif_neg h0, dif_neg h11]
        congr 1
        have hspec := Classical.choose_spec (p := fun p : Fin m × Fin 10 =>
          bp ⟨k.1, hJ⟩ (i, j) = bp ⟨k.1, hJ⟩ (p.1, ⟨p.2.val + 1, by omega⟩))
          ⟨(i, ⟨j.val - 1, by omega⟩), by
            exact congrArg (bp ⟨k.1, hJ⟩) (Prod.ext rfl (Fin.ext (by dsimp; omega)))⟩
        have heq := (hbp ⟨k.1, hJ⟩).1 hspec
        have h1 := (congrArg Prod.fst heq).symm
        have h2 := (congrArg (fun p : Fin m × Fin 12 => p.2.val) heq).symm
        dsimp only at h1 h2
        exact Prod.ext h1 (Fin.ext (by dsimp only; omega))
  have hf_L : ∀ (k : Set.Icc 2 n) (hK : k.1 ∈ K) (b : Fin 2),
      f k (L ⟨k.1, hK⟩ b) = w (⟨k.1, hK⟩, b) := by
    intro k hK b
    have hnotJ : k.1 ∉ J := Finset.disjoint_right.mp hdisj hK
    fin_cases b
    · have hnot : L ⟨k.1, hK⟩ 0 ∉ C k.1 := by
        rw [hC k.1 k.2]; intro h; exact h.2 hK 0 rfl
      simp [f, hnot, hnotJ]
    · have hnot : L ⟨k.1, hK⟩ 1 ∉ C k.1 := by
        rw [hC k.1 k.2]; intro h; exact h.2 hK 1 rfl
      have hne : L ⟨k.1, hK⟩ 1 ≠ L ⟨k.1, hK⟩ 0 := (hKleaf ⟨k.1, hK⟩).1.symm
      simp [f, hnot, hnotJ, hne]
  have hf_P : ∀ (k : Set.Icc 2 n) (hK : k.1 ∈ K) (b : Fin 2),
      f k (P ⟨k.1, hK⟩ b) = parK (⟨k.1, hK⟩, b) := by
    intro k hK b
    have hnotJ : k.1 ∉ J := Finset.disjoint_right.mp hdisj hK
    have hmem : P ⟨k.1, hK⟩ b ∈ C k.1 := by
      rw [hC k.1 k.2]
      exact ⟨fun hJ => False.elim (hnotJ hJ), fun _ r => hP_ne_L ⟨k.1, hK⟩ b r⟩
    simp [hf_core k _ hmem, parK]
  have hfinj : ∀ k : Set.Icc 2 n, Injective (f k) := by
    intro k x y heq
    by_cases hx : x ∈ C k.1 <;> by_cases hy : y ∈ C k.1
    · rw [hf_core k x hx, hf_core k y hy] at heq
      exact hcore_inj k.1 k.2 hx hy heq
    · rw [hf_core k x hx] at heq
      by_cases hJ : k.1 ∈ J
      · have hy' : f k y ∈ A k.1 := by
          simp only [f, dif_neg hy, dif_pos hJ]
          exact hpath_mem ⟨k.1, hJ⟩ _ _
        exact False.elim (hA k.1 k.2 x hx (heq ▸ hy'))
      · have hK : k.1 ∈ K := by
          rcases hnotC k y hy with ⟨hJ', _⟩ | ⟨hK', _⟩
          · exact False.elim (hJ hJ')
          · exact hK'
        have hy' : f k y ∈ A k.1 := by
          simp only [f, dif_neg hy, dif_neg hJ]
          split_ifs
          · exact (hw_mem (⟨k.1, hK⟩, 0)).2
          · exact (hw_mem (⟨k.1, hK⟩, 1)).2
        exact False.elim (hA k.1 k.2 x hx (heq ▸ hy'))
    · rw [hf_core k y hy] at heq
      by_cases hJ : k.1 ∈ J
      · have hx' : f k x ∈ A k.1 := by
          simp only [f, dif_neg hx, dif_pos hJ]
          exact hpath_mem ⟨k.1, hJ⟩ _ _
        exact False.elim (hA k.1 k.2 y hy (heq.symm ▸ hx'))
      · have hK : k.1 ∈ K := by
          rcases hnotC k x hx with ⟨hJ', _⟩ | ⟨hK', _⟩
          · exact False.elim (hJ hJ')
          · exact hK'
        have hx' : f k x ∈ A k.1 := by
          simp only [f, dif_neg hx, dif_neg hJ]
          split_ifs
          · exact (hw_mem (⟨k.1, hK⟩, 0)).2
          · exact (hw_mem (⟨k.1, hK⟩, 1)).2
        exact False.elim (hA k.1 k.2 y hy (heq.symm ▸ hx'))
    · by_cases hJ : k.1 ∈ J
      · simp only [f, dif_neg hx, dif_neg hy, dif_pos hJ] at heq
        have hch := hpath_inj ⟨k.1, hJ⟩ heq
        have hsx := Classical.choose_spec (p := fun p : Fin m × Fin 10 =>
          x = bp ⟨k.1, hJ⟩ (p.1, ⟨p.2.val + 1, by omega⟩)) (by
            rcases hnotC k x hx with ⟨_, i, j, hij⟩ | ⟨hK, _⟩
            · exact ⟨(i, j), hij⟩
            · exact False.elim (Finset.disjoint_left.mp hdisj hJ hK))
        have hsy := Classical.choose_spec (p := fun p : Fin m × Fin 10 =>
          y = bp ⟨k.1, hJ⟩ (p.1, ⟨p.2.val + 1, by omega⟩)) (by
            rcases hnotC k y hy with ⟨_, i, j, hij⟩ | ⟨hK, _⟩
            · exact ⟨(i, j), hij⟩
            · exact False.elim (Finset.disjoint_left.mp hdisj hJ hK))
        exact hsx.trans
          ((congrArg (fun p : Fin m × Fin 10 => bp ⟨k.1, hJ⟩ (p.1, ⟨p.2.val + 1, by omega⟩)) hch).trans
            hsy.symm)
      · have hK : k.1 ∈ K := by
          rcases hnotC k x hx with ⟨hJ', _⟩ | ⟨hK', _⟩
          · exact False.elim (hJ hJ')
          · exact hK'
        have hxK : ∃ b : Fin 2, x = L ⟨k.1, hK⟩ b := by
          rcases hnotC k x hx with ⟨hJ', _⟩ | ⟨_, r, hr⟩
          · exact False.elim (hJ hJ')
          · exact ⟨r, hr⟩
        have hyK : ∃ b : Fin 2, y = L ⟨k.1, hK⟩ b := by
          rcases hnotC k y hy with ⟨hJ', _⟩ | ⟨_, r, hr⟩
          · exact False.elim (hJ hJ')
          · exact ⟨r, hr⟩
        obtain ⟨bx, rfl⟩ := hxK
        obtain ⟨by_, rfl⟩ := hyK
        rw [hf_L k hK bx, hf_L k hK by_] at heq
        fin_cases bx <;> fin_cases by_
        · rfl
        · exact False.elim (hw_tree ⟨k.1, hK⟩ heq)
        · exact False.elim (hw_tree ⟨k.1, hK⟩ heq.symm)
        · rfl
  have classify : ∀ (k : Set.Icc 2 n) (e : Sym2 (Fin n)), e ∈ ((T k.1).map (f k)).edgeSet →
      (∃ a d, a ∈ C k.1 ∧ d ∈ C k.1 ∧ (T k.1).Adj a d ∧ e = s(core k.1 a, core k.1 d)) ∨
      (∃ (hK : k.1 ∈ K) (b : Fin 2), e = s(parK (⟨k.1, hK⟩, b), w (⟨k.1, hK⟩, b))) ∨
      (∃ (hJ : k.1 ∈ J) (i : Fin m) (r : Fin 11),
        e = s(seq ⟨k.1, hJ⟩ i r.castSucc, seq ⟨k.1, hJ⟩ i r.succ)) := by
    intro k e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨_, x, y, hxy, rfl, rfl⟩ := (SimpleGraph.map_adj' _ _ _ _).mp he
      by_cases hx : x ∈ C k.1
      · by_cases hy : y ∈ C k.1
        · exact Or.inl ⟨x, y, hx, hy, hxy, by rw [hf_core k x hx, hf_core k y hy]⟩
        · by_cases hJ : k.1 ∈ J
          · rcases hnotC k y hy with ⟨_, i, j, rfl⟩ | ⟨hK, _⟩
            · have hnb := bare_path_interior_neighbors (T k.1) (bp ⟨k.1, hJ⟩)
                (hbp ⟨k.1, hJ⟩).1 (hbp ⟨k.1, hJ⟩).2.1 (hbp ⟨k.1, hJ⟩).2.2 i j hxy.symm
              rcases hnb with rfl | rfl
              · right; right
                refine ⟨hJ, i, ⟨j.val, by omega⟩, ?_⟩
                rw [hf_bp k hJ i ⟨j.val, by omega⟩, hf_bp k hJ i ⟨j.val + 1, by omega⟩]; rfl
              · right; right
                refine ⟨hJ, i, ⟨j.val + 1, by omega⟩, ?_⟩
                rw [hf_bp k hJ i ⟨j.val + 2, by omega⟩, hf_bp k hJ i ⟨j.val + 1, by omega⟩,
                  Sym2.eq_swap]; rfl
            · exact False.elim (Finset.disjoint_left.mp hdisj hJ hK)
          · rcases hnotC k y hy with ⟨hJ', _⟩ | ⟨hK, b, rfl⟩
            · exact False.elim (hJ hJ')
            · right; left
              have hx' : x = P ⟨k.1, hK⟩ b := ((hKleaf ⟨k.1, hK⟩).2.2 b x).mp hxy.symm
              subst hx'
              exact ⟨hK, b, by rw [hf_P k hK b, hf_L k hK b]⟩
      · by_cases hJ : k.1 ∈ J
        · rcases hnotC k x hx with ⟨_, i, j, rfl⟩ | ⟨hK, _⟩
          · have hnb := bare_path_interior_neighbors (T k.1) (bp ⟨k.1, hJ⟩)
              (hbp ⟨k.1, hJ⟩).1 (hbp ⟨k.1, hJ⟩).2.1 (hbp ⟨k.1, hJ⟩).2.2 i j hxy
            rcases hnb with rfl | rfl
            · right; right
              refine ⟨hJ, i, ⟨j.val, by omega⟩, ?_⟩
              rw [hf_bp k hJ i ⟨j.val + 1, by omega⟩, hf_bp k hJ i ⟨j.val, by omega⟩,
                Sym2.eq_swap]; rfl
            · right; right
              refine ⟨hJ, i, ⟨j.val + 1, by omega⟩, ?_⟩
              rw [hf_bp k hJ i ⟨j.val + 1, by omega⟩, hf_bp k hJ i ⟨j.val + 2, by omega⟩]; rfl
          · exact False.elim (Finset.disjoint_left.mp hdisj hJ hK)
        · rcases hnotC k x hx with ⟨hJ', _⟩ | ⟨hK, b, rfl⟩
          · exact False.elim (hJ hJ')
          · right; left
            have hy' : y = P ⟨k.1, hK⟩ b := ((hKleaf ⟨k.1, hK⟩).2.2 b y).mp hxy
            subst hy'
            exact ⟨hK, b, by rw [hf_L k hK b, hf_P k hK b, Sym2.eq_swap]⟩
  refine ⟨f, hfinj, fun k l hkl => Set.disjoint_left.mpr fun e hek hel => ?_⟩
  have hne : k.1 ≠ l.1 := ne_of_lt hkl
  rcases classify k e hek with
      ⟨a₁, d₁, ha₁, hd₁, hadj₁, rfl⟩ | ⟨hKk, bk, rfl⟩ | ⟨hJk, ik, rk, rfl⟩
  · rcases classify l _ hel with
        ⟨a₂, d₂, ha₂, hd₂, hadj₂, heq⟩ | ⟨hKl, bl, heq⟩ | ⟨hJl, il, rl, heq⟩
    · rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hcore_disj k.1 k.2 l.1 l.2 hkl _ _ ⟨a₁, d₁, ha₁, hd₁, hadj₁, rfl, rfl⟩
          ⟨a₂, d₂, ha₂, hd₂, hadj₂, h1.symm, h2.symm⟩
      · exact hcore_disj k.1 k.2 l.1 l.2 hkl _ _ ⟨a₁, d₁, ha₁, hd₁, hadj₁, rfl, rfl⟩
          ⟨d₂, a₂, hd₂, ha₂, hadj₂.symm, h1.symm, h2.symm⟩
    · have hHadj : H.Adj (parK (⟨l.1, hKl⟩, bl)) (w (⟨l.1, hKl⟩, bl)) := (hw_mem _).1
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hH_free k.1 k.2 _ _ hHadj ⟨a₁, d₁, ha₁, hd₁, hadj₁, h1, h2⟩
      · exact hH_free k.1 k.2 _ _ hHadj ⟨d₁, a₁, hd₁, ha₁, hadj₁.symm, h2, h1⟩
    · have hHadj : H.Adj (seq ⟨l.1, hJl⟩ il rl.castSucc) (seq ⟨l.1, hJl⟩ il rl.succ) :=
        (hR_sub _ _ (hpath_adj ⟨l.1, hJl⟩ il rl)).1
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hH_free k.1 k.2 _ _ hHadj ⟨a₁, d₁, ha₁, hd₁, hadj₁, h1, h2⟩
      · exact hH_free k.1 k.2 _ _ hHadj ⟨d₁, a₁, hd₁, ha₁, hadj₁.symm, h2, h1⟩
  · rcases classify l _ hel with
        ⟨a₂, d₂, ha₂, hd₂, hadj₂, heq⟩ | ⟨hKl, bl, heq⟩ | ⟨hJl, il, rl, heq⟩
    · have hHadj : H.Adj (parK (⟨k.1, hKk⟩, bk)) (w (⟨k.1, hKk⟩, bk)) := (hw_mem _).1
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hH_free l.1 l.2 _ _ hHadj ⟨a₂, d₂, ha₂, hd₂, hadj₂, h1.symm, h2.symm⟩
      · exact hH_free l.1 l.2 _ _ hHadj ⟨d₂, a₂, hd₂, ha₂, hadj₂.symm, h1.symm, h2.symm⟩
    · exact hw_uniq (⟨k.1, hKk⟩, bk) (⟨l.1, hKl⟩, bl)
        (fun h => hne (congrArg (fun p => p.1.1) h)) heq
    · exact (hR_sub _ _ (hpath_adj ⟨l.1, hJl⟩ il rl)).2 (⟨k.1, hKk⟩, bk) heq.symm
  · rcases classify l _ hel with
        ⟨a₂, d₂, ha₂, hd₂, hadj₂, heq⟩ | ⟨hKl, bl, heq⟩ | ⟨hJl, il, rl, heq⟩
    · have hHadj : H.Adj (seq ⟨k.1, hJk⟩ ik rk.castSucc) (seq ⟨k.1, hJk⟩ ik rk.succ) :=
        (hR_sub _ _ (hpath_adj ⟨k.1, hJk⟩ ik rk)).1
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hH_free l.1 l.2 _ _ hHadj ⟨a₂, d₂, ha₂, hd₂, hadj₂, h1.symm, h2.symm⟩
      · exact hH_free l.1 l.2 _ _ hHadj ⟨d₂, a₂, hd₂, ha₂, hadj₂.symm, h1.symm, h2.symm⟩
    · exact (hR_sub _ _ (hpath_adj ⟨k.1, hJk⟩ ik rk)).2 (⟨l.1, hKl⟩, bl) heq
    · exact hpath_uniq ⟨k.1, hJk⟩ ik rk ⟨l.1, hJl⟩ il rl
        (fun h => hne (congrArg (fun p => p.1.1) h)) heq

private lemma sqrt_fourth_bounds (n : ℕ) :
    let s := Nat.sqrt (Nat.sqrt n)
    let r := Nat.sqrt s
    s ^ 4 ≤ n ∧ n < (s + 1) ^ 4 ∧ r ^ 2 ≤ s ∧ s < (r + 1) ^ 2 := by
  intro s r
  have hs1 : s ^ 2 ≤ Nat.sqrt n := by
    simpa [sq] using Nat.sqrt_le (Nat.sqrt n)
  have hs2 : Nat.sqrt n < (s + 1) ^ 2 := by
    simpa [sq] using Nat.lt_succ_sqrt (Nat.sqrt n)
  have hn1 : (Nat.sqrt n) ^ 2 ≤ n := by
    simpa [sq] using Nat.sqrt_le n
  have hn2 : n < (Nat.sqrt n + 1) ^ 2 := by
    simpa [sq] using Nat.lt_succ_sqrt n
  have hr1 : r ^ 2 ≤ s := by
    simpa [sq] using Nat.sqrt_le s
  have hr2 : s < (r + 1) ^ 2 := by
    simpa [sq] using Nat.lt_succ_sqrt s
  refine ⟨?_, ?_, hr1, hr2⟩
  · calc s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ ≤ (Nat.sqrt n) ^ 2 := Nat.pow_le_pow_left hs1 2
      _ ≤ n := hn1
  · have hle : Nat.sqrt n + 1 ≤ (s + 1) ^ 2 := by omega
    calc n < (Nat.sqrt n + 1) ^ 2 := hn2
      _ ≤ ((s + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left hle 2
      _ = (s + 1) ^ 4 := by ring

private lemma poly_exp_budget_eventually :
    ∀ᶠ n : ℕ in atTop,
      let s := Nat.sqrt (Nat.sqrt n)
      let r := Nat.sqrt s
      2 ≤ r ∧
      ((4 * (n + 1) ^ 4 : ℕ) : ℝ) * 2 * Real.exp (-((r : ℝ) ^ 2 / 32)) < 1 := by
  let C : ℕ := 8 * 4096 ^ 4 * 32 ^ 17 * Nat.factorial 17 + 4
  refine Filter.eventually_atTop.2 ⟨(C ^ 2 + 1) ^ 4, fun n hn => ?_⟩
  intro s r
  have ⟨hs4, hns4, hr2, hsr2⟩ := sqrt_fourth_bounds n
  change s ^ 4 ≤ n at hs4
  change n < (s + 1) ^ 4 at hns4
  change r ^ 2 ≤ s at hr2
  change s < (r + 1) ^ 2 at hsr2
  have hs_ge : C ^ 2 + 1 ≤ s := by
    by_contra hlt
    have hle : s + 1 ≤ C ^ 2 + 1 := by omega
    have hpow : (s + 1) ^ 4 ≤ (C ^ 2 + 1) ^ 4 := Nat.pow_le_pow_left hle 4
    omega
  have hr_ge : C ≤ r := by
    by_contra hlt
    have hle : r + 1 ≤ C := by omega
    have hpow : (r + 1) ^ 2 ≤ C ^ 2 := Nat.pow_le_pow_left hle 2
    omega
  have hr2_ge : 2 ≤ r := by
    have : 2 ≤ C := by dsimp [C]; omega
    omega
  refine ⟨hr2_ge, ?_⟩
  have hs_lt : s < 4 * r ^ 2 := by
    have h1 : r + 1 ≤ 2 * r := by omega
    have h2 : (r + 1) ^ 2 ≤ (2 * r) ^ 2 := Nat.pow_le_pow_left h1 2
    nlinarith
  have hs_ge2 : 2 ≤ s := by
    have : 4 ≤ r ^ 2 := by nlinarith
    omega
  have hn_lt : n < 16 * s ^ 4 := by
    have h1 : s + 1 ≤ 2 * s := by omega
    have h2 : (s + 1) ^ 4 ≤ (2 * s) ^ 4 := Nat.pow_le_pow_left h1 4
    have h3 : (2 * s) ^ 4 = 16 * s ^ 4 := by ring
    omega
  have hn1_le : n + 1 ≤ 4096 * r ^ 8 := by
    have h1 : s ^ 4 ≤ (4 * r ^ 2) ^ 4 := Nat.pow_le_pow_left (le_of_lt hs_lt) 4
    have h2 : 16 * (4 * r ^ 2) ^ 4 = 4096 * r ^ 8 := by ring
    omega
  have hpoly : ((4 * (n + 1) ^ 4 : ℕ) : ℝ) * 2 ≤
      (8 * (4096 : ℝ) ^ 4) * (r : ℝ) ^ 32 := by
    have hnat : 8 * (n + 1) ^ 4 ≤ 8 * 4096 ^ 4 * r ^ 32 := by
      have hp : (n + 1) ^ 4 ≤ (4096 * r ^ 8) ^ 4 := Nat.pow_le_pow_left hn1_le 4
      have hmul : (4096 * r ^ 8) ^ 4 = 4096 ^ 4 * r ^ 32 := by ring
      rw [hmul] at hp
      nlinarith
    have hcast : ((8 * (n + 1) ^ 4 : ℕ) : ℝ) ≤ ((8 * 4096 ^ 4 * r ^ 32 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hcast ⊢
    linarith
  have hexp_ge : ((r : ℝ) ^ 2 / 32) ^ 17 / (Nat.factorial 17 : ℝ) ≤ Real.exp ((r : ℝ) ^ 2 / 32) :=
    Real.pow_div_factorial_le_exp ((r : ℝ) ^ 2 / 32) (by positivity) 17
  have hlt_exp : ((4 * (n + 1) ^ 4 : ℕ) : ℝ) * 2 < Real.exp ((r : ℝ) ^ 2 / 32) := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    have hr32_pos : (0 : ℝ) < (r : ℝ) ^ 32 := by positivity
    have hden_pos : (0 : ℝ) < (32 : ℝ) ^ 17 * (Nat.factorial 17 : ℝ) := by positivity
    have hr_gt : (8 * (4096 : ℝ) ^ 4) * ((32 : ℝ) ^ 17 * (Nat.factorial 17 : ℝ)) < (r : ℝ) ^ 2 := by
      have hC_lt : (8 * 4096 ^ 4 * 32 ^ 17 * Nat.factorial 17 : ℕ) < r := by
        dsimp [C] at hr_ge; omega
      have hC_real : ((8 * 4096 ^ 4 * 32 ^ 17 * Nat.factorial 17 : ℕ) : ℝ) < (r : ℝ) := by
        exact_mod_cast hC_lt
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
      push_cast at hC_real
      nlinarith
    have hfrac : (8 * (4096 : ℝ) ^ 4) * (r : ℝ) ^ 32 <
        ((r : ℝ) ^ 2 / 32) ^ 17 / (Nat.factorial 17 : ℝ) := by
      have hrew : ((r : ℝ) ^ 2 / 32) ^ 17 / (Nat.factorial 17 : ℝ) =
          (r : ℝ) ^ 32 * (r : ℝ) ^ 2 / ((32 : ℝ) ^ 17 * (Nat.factorial 17 : ℝ)) := by
        ring
      rw [hrew, lt_div_iff₀ hden_pos]
      nlinarith
    linarith
  have hexp_pos : 0 < Real.exp ((r : ℝ) ^ 2 / 32) := Real.exp_pos _
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one hexp_pos]
  exact hlt_exp

private lemma stage_C_qr_from_A {n m Δ M : ℕ} {J K : Finset ℕ} {μ p ε ε' : ℝ}
    (H R : SimpleGraph (Fin n)) (A : ℕ → Finset (Fin n))
    (uJ vJ : J → Fin m → Fin n) (inc : Fin n → Finset (Fin n))
    (hμ : 0 < μ) (hp0 : 0 < p) (hε'_le : ε' ≤ ε)
    (hinc_le : ∀ x : Fin n, (inc x).card ≤ Δ + 2 * M + 1)
    (hRfilt : ∀ (X : Finset (Fin n)) (P : Fin n → Prop),
      (univ.filter fun z => (∀ x ∈ X, R.Adj x z) ∧ P z).card ≤
        (univ.filter fun z => (∀ x ∈ X, H.Adj x z) ∧ P z).card ∧
      (univ.filter fun z => (∀ x ∈ X, H.Adj x z) ∧ P z).card ≤
        (univ.filter fun z => (∀ x ∈ X, R.Adj x z) ∧ P z).card + ∑ x ∈ X, (inc x).card)
    (hHqr : ∀ (X : Finset (Fin n)) (Y : Finset ℕ), Y ⊆ J ∪ K → X.card ≤ 2 → Y.card ≤ 2 →
      |((univ.filter fun z : Fin n => (∀ x ∈ X, H.Adj x z) ∧ ∀ k ∈ Y, z ∈ A k).card : ℝ) -
        p ^ X.card * μ ^ Y.card * (n : ℝ)| + 2 * (Δ + 2 * M + 1 : ℕ) ≤
        ε' * (p ^ X.card * μ ^ Y.card * (n : ℝ)))
    (hJAqr : ∀ X : Finset (Fin n), X.card ≤ 2 →
      |((univ.filter fun k : J => ∀ x ∈ X, x ∈ A k.1).card : ℝ) -
        μ ^ X.card * (J.card : ℝ)| ≤ ε' * (μ ^ X.card * (J.card : ℝ)))
    (hdemqr : ∀ (x : Fin n) (Y : Finset (Fin n)), Y.card ≤ 1 → x ∉ Y →
      |((∑ k : J, if ∀ y ∈ Y, y ∈ A k.1 then
          ((univ.filter fun i : Fin m => uJ k i = x).card +
           (univ.filter fun i : Fin m => vJ k i = x).card)
        else 0 : ℕ) : ℝ) - μ ^ Y.card * p * (n : ℝ) / 11| ≤
        ε' * (μ ^ Y.card * p * (n : ℝ) / 11))
    (hpairdem : ∀ x y : Fin n, x ≠ y →
      (∑ k : J, ((univ.filter fun i : Fin m => s(uJ k i, vJ k i) = s(x, y)).card : ℝ)) ≤
        ε' * p ^ 2 * (n : ℝ)) :
    (∀ (X : Finset (Fin n)) (Y : Finset J), X.card ≤ 2 → Y.card ≤ 2 →
      |((univ.filter fun z => (∀ x ∈ X, R.Adj x z) ∧ ∀ k ∈ Y, z ∈ A k.1).card : ℝ) -
        p ^ X.card * μ ^ Y.card * (n : ℝ)| ≤ ε * (p ^ X.card * μ ^ Y.card * (n : ℝ))) ∧
    (∀ X : Finset (Fin n), X.card ≤ 2 →
      |((univ.filter fun k : J => ∀ x ∈ X, x ∈ A k.1).card : ℝ) -
        μ ^ X.card * (Fintype.card J : ℝ)| ≤ ε * (μ ^ X.card * (Fintype.card J : ℝ))) ∧
    (∀ (x : Fin n) (Y : Finset (Fin n)), Y.card ≤ 1 → x ∉ Y →
      |((∑ k : J, if ∀ y ∈ Y, y ∈ A k.1 then
          ((univ.filter fun i : Fin m => uJ k i = x).card +
           (univ.filter fun i : Fin m => vJ k i = x).card)
        else 0 : ℕ) : ℝ) - μ ^ Y.card * p * (n : ℝ) / 11| ≤
        ε * (μ ^ Y.card * p * (n : ℝ) / 11)) ∧
    (∀ x y : Fin n, x ≠ y →
      (∑ k : J, ((univ.filter fun i : Fin m => s(uJ k i, vJ k i) = s(x, y)).card : ℝ)) ≤
        ε * p ^ 2 * (n : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X Y hX hY
    let Y' : Finset ℕ := Y.image Subtype.val
    have hY'card : Y'.card = Y.card := Finset.card_image_of_injective Y Subtype.val_injective
    have hY'sub : Y' ⊆ J ∪ K := by
      intro k hk; obtain ⟨k', _, rfl⟩ := mem_image.mp hk; exact mem_union_left _ k'.2
    have hqr := hHqr X Y' hY'sub hX (hY'card ▸ hY)
    rw [hY'card, filter_card_eq_card
      (s := univ.filter fun z => (∀ x ∈ X, H.Adj x z) ∧ ∀ k ∈ Y, z ∈ A k.1)
      (fun z => by
        simp only [mem_filter, mem_univ, true_and, Y', mem_image]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, fun k hk => h2 k.1 ⟨k, hk, rfl⟩⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, fun k' hk' => by obtain ⟨k, hk, rfl⟩ := hk'; exact h2 k hk⟩)] at hqr
    have ⟨hle, hge⟩ := hRfilt X (fun z => ∀ k ∈ Y, z ∈ A k.1)
    rw [filter_card_eq_card (P := fun z => (∀ x ∈ X, R.Adj x z) ∧ ∀ k ∈ Y, z ∈ A k.1)
        (s := univ.filter fun z => (∀ x ∈ X, R.Adj x z) ∧ ∀ k ∈ Y, z ∈ A k.1)
        (fun z => by simp only [mem_filter, mem_univ, true_and]),
      filter_card_eq_card (P := fun z => (∀ x ∈ X, H.Adj x z) ∧ ∀ k ∈ Y, z ∈ A k.1)
        (s := univ.filter fun z => (∀ x ∈ X, H.Adj x z) ∧ ∀ k ∈ Y, z ∈ A k.1)
        (fun z => by simp only [mem_filter, mem_univ, true_and])] at hle hge
    have hsum_le : ∑ x ∈ X, (inc x).card ≤ 2 * (Δ + 2 * M + 1) := by
      calc ∑ x ∈ X, (inc x).card ≤ ∑ _x ∈ X, (Δ + 2 * M + 1) :=
            Finset.sum_le_sum fun x _ => hinc_le x
        _ = X.card * (Δ + 2 * M + 1) := by simp
        _ ≤ 2 * (Δ + 2 * M + 1) := Nat.mul_le_mul_right _ hX
    have hpos : 0 ≤ p ^ X.card * μ ^ Y.card * (n : ℝ) := by positivity
    apply stable_sub_near (h := ((univ.filter fun z => (∀ x ∈ X, H.Adj x z) ∧
      ∀ k ∈ Y, z ∈ A k.1).card : ℝ)) (B := (2 * (Δ + 2 * M + 1 : ℕ) : ℝ))
    · exact hqr.trans (mul_le_mul_of_nonneg_right hε'_le hpos)
    · exact_mod_cast hle
    · exact_mod_cast (by omega :
        (univ.filter fun z => (∀ x ∈ X, H.Adj x z) ∧ ∀ k ∈ Y, z ∈ A k.1).card ≤
        (univ.filter fun z => (∀ x ∈ X, R.Adj x z) ∧ ∀ k ∈ Y, z ∈ A k.1).card +
        2 * (Δ + 2 * M + 1))
  · intro X hX
    have h1 := hJAqr X hX
    have hpos : 0 ≤ μ ^ X.card * (J.card : ℝ) := by positivity
    simp only [Fintype.card_coe]
    exact h1.trans (mul_le_mul_of_nonneg_right hε'_le hpos)
  · intro x Y hY hxY
    have h1 := hdemqr x Y hY hxY
    have hpos : 0 ≤ μ ^ Y.card * p * (n : ℝ) / 11 := by positivity
    exact h1.trans (mul_le_mul_of_nonneg_right hε'_le hpos)
  · intro x y hxy
    have h1 := hpairdem x y hxy
    have hpos : 0 ≤ p ^ 2 * (n : ℝ) := by positivity
    nlinarith only [h1, hε'_le, hpos]

private lemma stage_params_bounds {p μ δ : ℝ} {M : ℕ}
    (hp0 : 0 < p) (hμ : 0 < μ) (hδ_pos : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      let s := Nat.sqrt (Nat.sqrt n)
      let r := Nat.sqrt s
      let Δ := s + 1
      let t_sub : ℝ := ((s ^ 3 : ℕ) : ℝ)
      let t_or : ℝ := ((s ^ 3 * r : ℕ) : ℝ)
      1000 ≤ n ∧ 1 ≤ Δ ∧ 0 < t_sub ∧ 0 ≤ t_or ∧
      10 ≤ (98 / 100 : ℝ) * (μ * p / 2) * (n : ℝ) ∧
      t_or ≤ δ * (n : ℝ) ∧ t_sub ≤ δ * (n : ℝ) ∧
      (2 * (Δ + 2 * M + 1 : ℕ) : ℝ) ≤ δ * (n : ℝ) ∧
      ((4 * (n + 1) ^ 4 : ℕ) : ℝ) * 2 * Real.exp (-t_sub ^ 2 / (2 * (n : ℝ))) < 1 ∧
      (∀ k : ℕ, k ≤ n → ((n + n ^ 2 + k ^ 2 * n ^ 2 : ℕ) : ℝ) * 2 *
        Real.exp (-2 * t_or ^ 2 / ((Δ : ℝ) ^ 2 * (n : ℝ))) < 1) ∧
      (∀ a : ℕ, a ^ 4 ≤ n → a ≤ Δ) := by
  let R₀ : ℕ := max 2 (max (Nat.ceil (1 / δ) + 1) (Nat.ceil ((8 * (M + 2) : ℝ) / δ) + 1))
  let N₀ : ℕ := max 1000 (max (Nat.ceil (10 / ((98 / 100 : ℝ) * (μ * p / 2))) + 1)
    ((R₀ ^ 2 + 1) ^ 4))
  filter_upwards [poly_exp_budget_eventually, eventually_ge_atTop N₀] with n hpoly hn
  intro s r Δ t_sub t_or
  have hn1000 : 1000 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ⟨hs4, hns4, hr2, hsr2⟩ := sqrt_fourth_bounds n
  change s ^ 4 ≤ n at hs4
  change n < (s + 1) ^ 4 at hns4
  change r ^ 2 ≤ s at hr2
  change s < (r + 1) ^ 2 at hsr2
  change s ^ 4 ≤ n at hs4
  change n < (s + 1) ^ 4 at hns4
  change r ^ 2 ≤ s at hr2
  change s < (r + 1) ^ 2 at hsr2
  have hr_ge_R0 : R₀ ≤ r := by
    have hn_ge : (R₀ ^ 2 + 1) ^ 4 ≤ n :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
    have hs_ge : R₀ ^ 2 + 1 ≤ s := by
      by_contra hlt
      have hle : s + 1 ≤ R₀ ^ 2 + 1 := by omega
      have hpow : (s + 1) ^ 4 ≤ (R₀ ^ 2 + 1) ^ 4 := Nat.pow_le_pow_left hle 4
      omega
    by_contra hlt
    have hle : r + 1 ≤ R₀ := by omega
    have hpow : (r + 1) ^ 2 ≤ R₀ ^ 2 := Nat.pow_le_pow_left hle 2
    omega
  have hr_ge2 : 2 ≤ r := hpoly.1
  have hr_pos_nat : 0 < r := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos_nat
  have hs_ge4 : 4 ≤ s := by
    have : 4 ≤ r ^ 2 := by nlinarith
    omega
  have hs_ge_r : r ≤ s := by
    have : r ≤ r ^ 2 := by nlinarith
    omega
  have hr_inv : (1 : ℝ) / (r : ℝ) ≤ δ := by
    have h1 : Nat.ceil (1 / δ) ≤ r := by
      have : Nat.ceil (1 / δ) + 1 ≤ R₀ := le_trans (le_max_left _ _) (le_max_right _ _)
      omega
    have h2 : 1 / δ ≤ (r : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h1)
    rw [div_le_iff₀ hr_pos]
    have := (div_le_iff₀ hδ_pos).mp h2
    linarith
  have hM_small : (8 * (M + 2) : ℝ) ≤ δ * (r : ℝ) := by
    have h1 : Nat.ceil ((8 * (M + 2) : ℝ) / δ) ≤ r := by
      have : Nat.ceil ((8 * (M + 2) : ℝ) / δ) + 1 ≤ R₀ := le_trans (le_max_right _ _) (le_max_right _ _)
      omega
    have h2 : (8 * (M + 2) : ℝ) / δ ≤ (r : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h1)
    exact ((div_le_iff₀ hδ_pos).mp h2).trans_eq (mul_comm _ _)
  have hn_alpha : 10 ≤ (98 / 100 : ℝ) * (μ * p / 2) * (n : ℝ) := by
    have h1 : Nat.ceil (10 / ((98 / 100 : ℝ) * (μ * p / 2))) ≤ n := by
      have := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
      omega
    have h2 : 10 / ((98 / 100 : ℝ) * (μ * p / 2)) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hpos : 0 < (98 / 100 : ℝ) * (μ * p / 2) := by positivity
    exact (div_le_iff₀ hpos).mp h2 |>.trans_eq (mul_comm _ _)
  have ht_or_le_δn : t_or ≤ δ * (n : ℝ) := by
    have hnat : r * (s ^ 3 * r) ≤ n := by
      have h1 : r * (s ^ 3 * r) = s ^ 3 * r ^ 2 := by ring
      have h2 : s ^ 3 * r ^ 2 ≤ s ^ 3 * s := Nat.mul_le_mul_left _ hr2
      have h3 : s ^ 3 * s = s ^ 4 := by ring
      omega
    have hreal : (r : ℝ) * t_or ≤ (n : ℝ) := by dsimp [t_or]; exact_mod_cast hnat
    have hdiv : t_or ≤ (n : ℝ) / (r : ℝ) := (le_div_iff₀ hr_pos).mpr (by linarith)
    have hmul : (n : ℝ) / (r : ℝ) ≤ δ * (n : ℝ) := by
      have := mul_le_mul_of_nonneg_right hr_inv (le_of_lt hn_pos)
      rwa [one_div_mul_eq_div] at this
    linarith
  have ht_sub_le_δn : t_sub ≤ δ * (n : ℝ) := by
    have hle : s ^ 3 ≤ s ^ 3 * r := Nat.le_mul_of_pos_right (s ^ 3) hr_pos_nat
    have : t_sub ≤ t_or := by dsimp [t_sub, t_or]; exact_mod_cast hle
    linarith
  have h2M_le_δn : (2 * (Δ + 2 * M + 1 : ℕ) : ℝ) ≤ δ * (n : ℝ) := by
    have hΔ_small : (2 * (Δ + 1) : ℝ) ≤ t_sub := by
      dsimp [Δ, t_sub]
      have hsq : 16 ≤ s ^ 2 := by nlinarith
      have hcu : 4 * s ≤ s ^ 3 := by
        calc 4 * s ≤ 16 * s := by omega
          _ ≤ s ^ 2 * s := Nat.mul_le_mul_right s hsq
          _ = s ^ 3 := by ring
      exact_mod_cast (show 2 * (s + 1 + 1) ≤ s ^ 3 by omega)
    have hM_real : (4 * M : ℝ) ≤ δ * (n : ℝ) / 2 := by
      have hr_le_n : (r : ℝ) ≤ (n : ℝ) := by
        have hsn : s ≤ n := by
          have : s ≤ s ^ 4 := Nat.le_self_pow (by decide) s
          omega
        exact_mod_cast (le_trans hs_ge_r hsn)
      have : (8 * (M + 2) : ℝ) ≤ δ * (n : ℝ) :=
        hM_small.trans (mul_le_mul_of_nonneg_left hr_le_n (le_of_lt hδ_pos))
      linarith
    have hsub_half : t_sub ≤ δ * (n : ℝ) / 2 := by
      have h2r : 2 * r ≤ s := by
        have : 2 * r ≤ r ^ 2 := by nlinarith
        omega
      have hnat : r * (2 * s ^ 3) ≤ n := by
        have h1 : r * (2 * s ^ 3) = (2 * r) * s ^ 3 := by ring
        have h2 : (2 * r) * s ^ 3 ≤ s * s ^ 3 := Nat.mul_le_mul_right _ h2r
        have h3 : s * s ^ 3 = s ^ 4 := by ring
        omega
      have hreal : (r : ℝ) * (2 * t_sub) ≤ (n : ℝ) := by
        dsimp [t_sub]
        have : ((r * (2 * s ^ 3) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
        push_cast at this ⊢; linarith
      have hdiv : 2 * t_sub ≤ (n : ℝ) / (r : ℝ) := (le_div_iff₀ hr_pos).mpr (by linarith)
      have hmul : (n : ℝ) / (r : ℝ) ≤ δ * (n : ℝ) := by
        have := mul_le_mul_of_nonneg_right hr_inv (le_of_lt hn_pos)
        rwa [one_div_mul_eq_div] at this
      linarith
    have hcast : (2 * (Δ + 2 * M + 1 : ℕ) : ℝ) = (2 * (Δ + 1) : ℝ) + (4 * M : ℝ) := by
      push_cast; ring
    linarith
  have hn_le_16s4 : (n : ℝ) ≤ 16 * (s : ℝ) ^ 4 := by
    have h1 : s + 1 ≤ 2 * s := by omega
    have h2 : (s + 1) ^ 4 ≤ (2 * s) ^ 4 := Nat.pow_le_pow_left h1 4
    have h3 : (2 * s) ^ 4 = 16 * s ^ 4 := by ring
    exact_mod_cast (show n ≤ 16 * s ^ 4 by omega)
  have hsub_exp : ((4 * (n + 1) ^ 4 : ℕ) : ℝ) * 2 * Real.exp (-t_sub ^ 2 / (2 * (n : ℝ))) < 1 := by
    have hrat : (r : ℝ) ^ 2 / 32 ≤ t_sub ^ 2 / (2 * (n : ℝ)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have hsr : (r : ℝ) ^ 2 ≤ (s : ℝ) := by exact_mod_cast hr2
      have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
      have ht_eq : t_sub ^ 2 = (s : ℝ) ^ 6 := by dsimp [t_sub]; push_cast; ring
      rw [ht_eq]
      have h1 : (r : ℝ) ^ 2 ≤ (s : ℝ) ^ 2 := by
        have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
        nlinarith
      have h2 : 2 * (n : ℝ) ≤ 32 * (s : ℝ) ^ 4 := by linarith
      have h3 : (r : ℝ) ^ 2 * (2 * (n : ℝ)) ≤ (s : ℝ) ^ 2 * (32 * (s : ℝ) ^ 4) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      linarith
    have hexp_le : Real.exp (-t_sub ^ 2 / (2 * (n : ℝ))) ≤ Real.exp (-((r : ℝ) ^ 2 / 32)) := by
      apply Real.exp_le_exp.mpr
      have : -t_sub ^ 2 / (2 * (n : ℝ)) = -(t_sub ^ 2 / (2 * (n : ℝ))) := by ring
      linarith
    exact (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans_lt hpoly.2
  have hor_exp : ∀ k : ℕ, k ≤ n → ((n + n ^ 2 + k ^ 2 * n ^ 2 : ℕ) : ℝ) * 2 *
      Real.exp (-2 * t_or ^ 2 / ((Δ : ℝ) ^ 2 * (n : ℝ))) < 1 := by
    intro k hk
    have hpoly_le : ((n + n ^ 2 + k ^ 2 * n ^ 2 : ℕ) : ℝ) * 2 ≤
        ((4 * (n + 1) ^ 4 : ℕ) : ℝ) * 2 := by
      have hnat : n + n ^ 2 + k ^ 2 * n ^ 2 ≤ 4 * (n + 1) ^ 4 := by
        have h1 : k ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hk 2
        have h2 : k ^ 2 * n ^ 2 ≤ n ^ 4 := by
          calc k ^ 2 * n ^ 2 ≤ n ^ 2 * n ^ 2 := Nat.mul_le_mul_right _ h1
            _ = n ^ 4 := by ring
        have h3 : n ≤ (n + 1) ^ 4 :=
          (Nat.le_succ n).trans (Nat.le_self_pow (by decide) (n + 1))
        have h4 : n ^ 2 ≤ (n + 1) ^ 4 :=
          (Nat.pow_le_pow_left (Nat.le_succ n) 2).trans (Nat.pow_le_pow_right (by omega) (by decide))
        have h5 : n ^ 4 ≤ (n + 1) ^ 4 := Nat.pow_le_pow_left (by omega) 4
        omega
      have : ((n + n ^ 2 + k ^ 2 * n ^ 2 : ℕ) : ℝ) ≤ ((4 * (n + 1) ^ 4 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      linarith
    have hrat : (r : ℝ) ^ 2 / 32 ≤ 2 * t_or ^ 2 / ((Δ : ℝ) ^ 2 * (n : ℝ)) := by
      have hΔ_le : (Δ : ℝ) ≤ 2 * (s : ℝ) := by
        dsimp [Δ]; exact_mod_cast (show s + 1 ≤ 2 * s by omega)
      have hden : (Δ : ℝ) ^ 2 * (n : ℝ) ≤ 64 * (s : ℝ) ^ 6 := by
        have h1 : (Δ : ℝ) ^ 2 ≤ 4 * (s : ℝ) ^ 2 := by nlinarith
        calc (Δ : ℝ) ^ 2 * (n : ℝ) ≤ (4 * (s : ℝ) ^ 2) * (16 * (s : ℝ) ^ 4) :=
              mul_le_mul h1 hn_le_16s4 (by positivity) (by positivity)
          _ = 64 * (s : ℝ) ^ 6 := by ring
      have hden_pos : 0 < (Δ : ℝ) ^ 2 * (n : ℝ) := by positivity
      rw [div_le_div_iff₀ (by norm_num) hden_pos]
      have ht_eq : 2 * t_or ^ 2 = 2 * (s : ℝ) ^ 6 * (r : ℝ) ^ 2 := by
        dsimp [t_or]; push_cast; ring
      rw [ht_eq]
      have hmul := mul_le_mul_of_nonneg_left hden (sq_nonneg (r : ℝ))
      linarith
    have hexp_le : Real.exp (-2 * t_or ^ 2 / ((Δ : ℝ) ^ 2 * (n : ℝ))) ≤
        Real.exp (-((r : ℝ) ^ 2 / 32)) := by
      apply Real.exp_le_exp.mpr
      have : -2 * t_or ^ 2 / ((Δ : ℝ) ^ 2 * (n : ℝ)) = -(2 * t_or ^ 2 / ((Δ : ℝ) ^ 2 * (n : ℝ))) := by ring
      linarith
    exact (mul_le_mul hpoly_le hexp_le (le_of_lt (Real.exp_pos _)) (by positivity)).trans_lt hpoly.2
  have ha_le : ∀ a : ℕ, a ^ 4 ≤ n → a ≤ Δ := by
    intro a ha
    have hle : a ≤ s := by
      by_contra hgt
      have hge : s + 1 ≤ a := by omega
      have hpow : (s + 1) ^ 4 ≤ a ^ 4 := Nat.pow_le_pow_left hge 4
      omega
    dsimp [Δ]; omega
  refine ⟨hn1000, by dsimp [Δ]; omega, by dsimp [t_sub]; exact_mod_cast (show 0 < s ^ 3 by positivity),
    by positivity, hn_alpha, ht_or_le_δn, ht_sub_le_δn, h2M_le_δn, hsub_exp, hor_exp, ha_le⟩

private lemma scale_near {c x y ε : ℝ} (hc : 0 ≤ c) (h : |x - y| ≤ ε * y) :
    |c * x - c * y| ≤ ε * (c * y) := by
  rw [← mul_sub, abs_mul, abs_of_nonneg hc]
  have := mul_le_mul_of_nonneg_left h hc
  linarith

private lemma subsample_transfer {n m Δ M : ℕ} {J K : Finset ℕ} {μ p ε' δ t_sub : ℝ}
    (H : SimpleGraph (Fin n)) (U : ℕ → Finset (Fin n)) (αk : ℕ → ℝ)
    (pK : K × Fin 2 → Fin n) (uJ vJ : J → Fin m → Fin n)
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hp0 : 0 < p) (hp_half : p < 1 / 2)
    (hε'_pos : 0 < ε') (hδ_pos : 0 < δ) (hn1000 : 1000 ≤ n)
    (hJcard : J.card = n / 1000) (hKcard : 4 * n ≤ 3 * (2 * K.card))
    (hJK_card : (J ∪ K).card ≤ n) (ht_sub_pos : 0 < t_sub)
    (ht_sub_le : t_sub ≤ δ * (n : ℝ))
    (h2M_le : (2 * (Δ + 2 * M + 1 : ℕ) : ℝ) ≤ δ * (n : ℝ))
    (hδ1 : δ ≤ ε' * p ^ 2 * μ ^ 2 / 8)
    (hδ2 : δ ≤ ε' * μ ^ 2 / 4000)
    (hδ3 : δ ≤ ε' * μ * p / 44)
    (hsub_exp : ((4 * (n + 1) ^ 4 : ℕ) : ℝ) * 2 * Real.exp (-t_sub ^ 2 / (2 * (n : ℝ))) < 1)
    (hα_lo : ∀ k ∈ J ∪ K, μ ≤ αk k)
    (heJ_le : ∀ (k : J) (x : Fin n),
      (univ.filter fun i : Fin m => uJ k i = x).card +
      (univ.filter fun i : Fin m => vJ k i = x).card ≤ 1)
    (subsample : H2)
    (hKslotU : ∀ X : Finset (Fin n), 1 ≤ X.card → X.card ≤ 2 →
      |(∑ s : K × Fin 2, if ∀ x ∈ X, H.Adj (pK s) x ∧ x ∈ U s.1 then (αk s.1)⁻¹ ^ X.card else 0) -
        p ^ X.card * (2 * K.card : ℝ)| ≤ (ε' / 4) * (p ^ X.card * (2 * K.card : ℝ)))
    (hHqrU : ∀ (X : Finset (Fin n)) (Y : Finset ℕ), Y ⊆ J ∪ K → X.card ≤ 2 → Y.card ≤ 2 →
      |((univ.filter fun z : Fin n => (∀ x ∈ X, H.Adj x z) ∧ ∀ k ∈ Y, z ∈ U k).card : ℝ) -
        p ^ X.card * (∏ k ∈ Y, αk k) * (n : ℝ)| ≤ (ε' / 4) * (p ^ X.card * (∏ k ∈ Y, αk k) * (n : ℝ)))
    (hJAqrU : ∀ X : Finset (Fin n), X.card ≤ 2 →
      |(∑ k : J, if ∀ x ∈ X, x ∈ U k.1 then (αk k.1)⁻¹ ^ X.card else 0) - (J.card : ℝ)| ≤
        (ε' / 4) * (J.card : ℝ))
    (hdemqrU : ∀ (x : Fin n) (Y : Finset (Fin n)), Y.card ≤ 1 → x ∉ Y →
      |(∑ k : J, if ∀ y ∈ Y, y ∈ U k.1 then
          (αk k.1)⁻¹ ^ Y.card *
            (((univ.filter fun i : Fin m => uJ k i = x).card +
              (univ.filter fun i : Fin m => vJ k i = x).card : ℕ) : ℝ) else 0) -
        p * (n : ℝ) / 11| ≤ (ε' / 4) * (p * (n : ℝ) / 11)) :
    ∃ A : ℕ → Finset (Fin n),
      (∀ k ∈ J ∪ K, A k ⊆ U k) ∧
      (∀ k ∉ J ∪ K, A k = ∅) ∧
      (∀ X : Finset (Fin n), 1 ≤ X.card → X.card ≤ 2 →
        |((univ.filter fun s : K × Fin 2 => ∀ x ∈ X, H.Adj (pK s) x ∧ x ∈ A s.1).card : ℝ) -
          (p * μ) ^ X.card * (2 * Fintype.card K : ℝ)| ≤
          ε' * ((p * μ) ^ X.card * (2 * Fintype.card K : ℝ))) ∧
      (∀ (X : Finset (Fin n)) (Y : Finset ℕ), Y ⊆ J ∪ K → X.card ≤ 2 → Y.card ≤ 2 →
        |((univ.filter fun z : Fin n => (∀ x ∈ X, H.Adj x z) ∧ ∀ k ∈ Y, z ∈ A k).card : ℝ) -
          p ^ X.card * μ ^ Y.card * (n : ℝ)| + 2 * (Δ + 2 * M + 1 : ℕ) ≤
          ε' * (p ^ X.card * μ ^ Y.card * (n : ℝ))) ∧
      (∀ X : Finset (Fin n), X.card ≤ 2 →
        |((univ.filter fun k : J => ∀ x ∈ X, x ∈ A k.1).card : ℝ) -
          μ ^ X.card * (J.card : ℝ)| ≤ ε' * (μ ^ X.card * (J.card : ℝ))) ∧
      (∀ (x : Fin n) (Y : Finset (Fin n)), Y.card ≤ 1 → x ∉ Y →
        |((∑ k : J, if ∀ y ∈ Y, y ∈ A k.1 then
            ((univ.filter fun i : Fin m => uJ k i = x).card +
             (univ.filter fun i : Fin m => vJ k i = x).card)
          else 0 : ℕ) : ℝ) - μ ^ Y.card * p * (n : ℝ) / 11| ≤
          ε' * (μ ^ Y.card * p * (n : ℝ) / 11)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let ι := {k : ℕ // k ∈ J ∪ K}
  let Uι : ι → Finset (Fin n) := fun k => U k.1
  let qι : ι → ℝ := fun k => μ / αk k.1
  let Ksub : Finset ι := univ.filter fun k : ι => k.1 ∈ K
  let Jsub : Finset ι := univ.filter fun k : ι => k.1 ∈ J
  let pKι : ι → Fin 2 → Fin n := fun k b =>
    if hk : k.1 ∈ K then pK (⟨k.1, hk⟩, b) else ⟨0, by omega⟩
  let eJι : ι → Fin n → ℕ := fun k x =>
    if hk : k.1 ∈ J then
      (univ.filter fun i : Fin m => uJ ⟨k.1, hk⟩ i = x).card +
      (univ.filter fun i : Fin m => vJ ⟨k.1, hk⟩ i = x).card
    else 0
  have hqι : ∀ k : ι, 0 ≤ qι k ∧ qι k ≤ 1 := by
    intro k
    have hlo : μ ≤ αk k.1 := hα_lo k.1 k.2
    dsimp [qι]
    exact ⟨div_nonneg (le_of_lt hμ) (by linarith), (div_le_one (by linarith)).mpr hlo⟩
  have heJι : ∀ k x, eJι k x ≤ 1 := by
    intro k x; dsimp [eJι]; split_ifs with hk
    · exact heJ_le ⟨k.1, hk⟩ x
    · omega
  obtain ⟨Aι, hAι_sub, hAι_K, hAι_H, hAι_J, hAι_eJ⟩ :=
    subsample n ι H Uι qι Ksub Jsub pKι eJι n t_sub (by omega) le_rfl
      (by simpa [ι, Fintype.card_coe] using hJK_card) ht_sub_pos hqι heJι hsub_exp
  let A (k : ℕ) : Finset (Fin n) := if hk : k ∈ J ∪ K then Aι ⟨k, hk⟩ else ∅
  have hA_val : ∀ k : ι, A k.1 = Aι k := fun k => dif_pos k.2
  refine ⟨A, fun k hk => by rw [show A k = Aι ⟨k, hk⟩ from dif_pos hk]; exact hAι_sub ⟨k, hk⟩,
    fun k hk => dif_neg hk, ?_, ?_, ?_, ?_⟩
  · intro X hX1 hX2
    let eK : K ≃ Ksub :=
      { toFun := fun k => ⟨⟨k.1, mem_union_right _ k.2⟩, mem_filter.mpr ⟨mem_univ _, k.2⟩⟩
        invFun := fun k => ⟨k.1.1, (mem_filter.mp k.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hsumA : ((univ.filter fun s : K × Fin 2 => ∀ x ∈ X, H.Adj (pK s) x ∧ x ∈ A s.1).card : ℝ) =
        ∑ k ∈ Ksub, ∑ b : Fin 2, if ∀ x ∈ X, H.Adj (pKι k b) x ∧ x ∈ Aι k then (1 : ℝ) else 0 := by
      have hnat : (univ.filter fun s : K × Fin 2 => ∀ x ∈ X, H.Adj (pK s) x ∧ x ∈ A s.1).card =
          ∑ k : K, ∑ b : Fin 2, if ∀ x ∈ X, H.Adj (pK (k, b)) x ∧ x ∈ A k.1 then 1 else 0 := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
      rw [hnat]; push_cast; rw [← Finset.sum_coe_sort Ksub]
      exact Fintype.sum_equiv eK _ _ fun k => Finset.sum_congr rfl fun b _ => by
        have hk : k.1 ∈ K := k.2; simp [eK, pKι, A, hk]
    have hsumU : (∑ k ∈ Ksub, ∑ b : Fin 2, if ∀ x ∈ X, H.Adj (pKι k b) x ∧ x ∈ Uι k then (qι k) ^ X.card else 0) =
        μ ^ X.card * (∑ s : K × Fin 2, if ∀ x ∈ X, H.Adj (pK s) x ∧ x ∈ U s.1 then (αk s.1)⁻¹ ^ X.card else 0) := by
      rw [Finset.mul_sum, Fintype.sum_prod_type, ← Finset.sum_coe_sort Ksub]
      symm
      exact Fintype.sum_equiv eK _ _ fun k => by
        refine Finset.sum_congr rfl fun b _ => ?_
        have hk : k.1 ∈ K := k.2
        have hmem : k.1 ∈ J ∪ K := mem_union_right _ hk
        have heq1 : (eK k).1 = ⟨k.1, hmem⟩ := rfl
        rw [heq1]
        simp only [pKι, Uι, qι, hk, dite_true]
        split_ifs
        · rw [div_eq_mul_inv, mul_pow]
        · rw [mul_zero]
    have h1 := hAι_K X hX1 hX2
    rw [← hsumA, hsumU] at h1
    have h2 := scale_near (show 0 ≤ μ ^ X.card by positivity) (hKslotU X hX1 hX2)
    have hmul_eq : μ ^ X.card * (p ^ X.card * (2 * K.card : ℝ)) = (p * μ) ^ X.card * (2 * K.card : ℝ) := by
      rw [mul_pow]; ring
    rw [hmul_eq] at h2
    have hpm_lo : (p * μ) ^ 2 * (n : ℝ) ≤ (p * μ) ^ X.card * (2 * K.card : ℝ) := by
      have hpm1 : p * μ ≤ 1 := by nlinarith
      have hpow : (p * μ) ^ 2 ≤ (p * μ) ^ X.card := pow_le_pow_of_le_one (by positivity) hpm1 hX2
      have h2K : (n : ℝ) ≤ (2 * K.card : ℝ) := by exact_mod_cast (show n ≤ 2 * K.card by omega)
      exact mul_le_mul hpow h2K (le_of_lt hn_pos) (by positivity)
    have ht_bound : t_sub ≤ (ε' / 4) * ((p * μ) ^ X.card * (2 * K.card : ℝ)) := by
      have h1' : δ * (n : ℝ) ≤ (ε' / 8) * ((p * μ) ^ 2 * (n : ℝ)) := by
        have := mul_le_mul_of_nonneg_right hδ1 (le_of_lt hn_pos); linarith only [this]
      have h2' := mul_le_mul_of_nonneg_left hpm_lo (show 0 ≤ ε' / 8 by positivity)
      have h3' : ε' / 8 * ((p * μ) ^ X.card * (2 * K.card : ℝ)) ≤
          ε' / 4 * ((p * μ) ^ X.card * (2 * K.card : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith only [hε'_pos]) (by positivity)
      linarith only [ht_sub_le, h1', h2', h3']
    have htri := abs_sub_le
      ((univ.filter fun s : K × Fin 2 => ∀ x ∈ X, H.Adj (pK s) x ∧ x ∈ A s.1).card : ℝ)
      (μ ^ X.card * ∑ s : K × Fin 2, if ∀ x ∈ X, H.Adj (pK s) x ∧ x ∈ U s.1 then
        (αk s.1)⁻¹ ^ X.card else 0)
      ((p * μ) ^ X.card * (2 * K.card : ℝ))
    simp only [Fintype.card_coe]
    have hpos : 0 ≤ (p * μ) ^ X.card * (2 * K.card : ℝ) := by positivity
    have hε_le : ε' / 4 * ((p * μ) ^ X.card * (2 * K.card : ℝ)) +
        ε' / 4 * ((p * μ) ^ X.card * (2 * K.card : ℝ)) ≤
        ε' * ((p * μ) ^ X.card * (2 * K.card : ℝ)) := by
      rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by linarith only [hε'_pos]) hpos
    linarith only [h1, h2, ht_bound, htri, hε_le]
  · intro X Y hYsub hX hY
    let Yι : Finset ι := univ.filter fun k : ι => k.1 ∈ Y
    let eY : ↥Y ≃ ↥Yι :=
      { toFun := fun k => ⟨⟨k.1, hYsub k.2⟩, mem_filter.mpr ⟨mem_univ _, k.2⟩⟩
        invFun := fun k => ⟨k.1.1, (mem_filter.mp k.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hYι_card : Yι.card = Y.card := by
      have h1 := Fintype.card_congr eY; simpa [Fintype.card_coe] using h1.symm
    have hsub_conc := hAι_H X Yι hX (hYι_card ▸ hY)
    have hfiltA : (univ.filter fun z : Fin n => (∀ x ∈ X, H.Adj x z) ∧ ∀ k ∈ Yι, z ∈ Aι k).card =
        (univ.filter fun z : Fin n => (∀ x ∈ X, H.Adj x z) ∧ ∀ k ∈ Y, z ∈ A k).card := by
      congr 1; ext z; simp only [mem_filter, mem_univ, true_and, Yι]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun k hk => by rw [hA_val ⟨k, hYsub hk⟩]; exact h2 ⟨k, hYsub hk⟩ hk⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun k hk => by rw [← hA_val k]; exact h2 k.1 hk⟩
    have hfiltU : (univ.filter fun z : Fin n => (∀ x ∈ X, H.Adj x z) ∧ ∀ k ∈ Yι, z ∈ Uι k).card =
        (univ.filter fun z : Fin n => (∀ x ∈ X, H.Adj x z) ∧ ∀ k ∈ Y, z ∈ U k).card := by
      congr 1; ext z; simp only [mem_filter, mem_univ, true_and, Yι, Uι]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun k hk => h2 ⟨k, hYsub hk⟩ hk⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun k hk => h2 k.1 hk⟩
    have hprod_q : (∏ k ∈ Yι, qι k) * (∏ k ∈ Y, αk k) = μ ^ Y.card := by
      have hqeq : ∏ k ∈ Yι, qι k = ∏ k ∈ Y, (μ / αk k) := by
        rw [← Finset.prod_coe_sort Yι, ← Finset.prod_coe_sort Y]; symm
        exact Fintype.prod_equiv eY _ _ fun _ => rfl
      rw [hqeq, ← Finset.prod_mul_distrib]
      have hterm : ∀ k ∈ Y, (μ / αk k) * αk k = μ := fun k hk =>
        div_mul_cancel₀ μ (ne_of_gt (by linarith [hα_lo k (hYsub hk)]))
      rw [Finset.prod_congr rfl hterm, Finset.prod_const]
    have hprod_nn : 0 ≤ ∏ k ∈ Yι, qι k := Finset.prod_nonneg fun k _ => (hqι k).1
    have hU_scaled := scale_near hprod_nn (hHqrU X Y hYsub hX hY)
    have hmul_eq : (∏ k ∈ Yι, qι k) * (p ^ X.card * (∏ k ∈ Y, αk k) * (n : ℝ)) =
        p ^ X.card * μ ^ Y.card * (n : ℝ) := by
      calc (∏ k ∈ Yι, qι k) * (p ^ X.card * (∏ k ∈ Y, αk k) * (n : ℝ))
          = p ^ X.card * ((∏ k ∈ Yι, qι k) * (∏ k ∈ Y, αk k)) * (n : ℝ) := by ring
        _ = p ^ X.card * μ ^ Y.card * (n : ℝ) := by rw [hprod_q]
    rw [hmul_eq] at hU_scaled
    rw [hfiltA, hfiltU] at hsub_conc
    have htri := abs_sub_le
      ((univ.filter fun z : Fin n => (∀ x ∈ X, H.Adj x z) ∧ ∀ k ∈ Y, z ∈ A k).card : ℝ)
      ((∏ k ∈ Yι, qι k) * ((univ.filter fun z : Fin n =>
        (∀ x ∈ X, H.Adj x z) ∧ ∀ k ∈ Y, z ∈ U k).card : ℝ))
      (p ^ X.card * μ ^ Y.card * (n : ℝ))
    have hpm_lo : p ^ 2 * μ ^ 2 * (n : ℝ) ≤ p ^ X.card * μ ^ Y.card * (n : ℝ) := by
      have hp_pow : p ^ 2 ≤ p ^ X.card := pow_le_pow_of_le_one (le_of_lt hp0) (by linarith) hX
      have hμ_pow : μ ^ 2 ≤ μ ^ Y.card := pow_le_pow_of_le_one (le_of_lt hμ) hμ1 hY
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hp_pow hμ_pow (by positivity) (by positivity)) (le_of_lt hn_pos)
    have hδn : δ * (n : ℝ) ≤ (ε' / 8) * (p ^ X.card * μ ^ Y.card * (n : ℝ)) := by
      have h1' : δ * (n : ℝ) ≤ (ε' / 8) * (p ^ 2 * μ ^ 2 * (n : ℝ)) := by
        have := mul_le_mul_of_nonneg_right hδ1 (le_of_lt hn_pos); linarith only [this]
      have h2' := mul_le_mul_of_nonneg_left hpm_lo (show 0 ≤ ε' / 8 by positivity)
      linarith only [h1', h2']
    have hpos : 0 ≤ p ^ X.card * μ ^ Y.card * (n : ℝ) := by positivity
    have hε_le : ε' / 4 * (p ^ X.card * μ ^ Y.card * (n : ℝ)) +
        ε' / 8 * (p ^ X.card * μ ^ Y.card * (n : ℝ)) +
        ε' / 8 * (p ^ X.card * μ ^ Y.card * (n : ℝ)) ≤
        ε' * (p ^ X.card * μ ^ Y.card * (n : ℝ)) := by
      rw [← add_mul, ← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith only [hε'_pos]) hpos
    linarith only [hsub_conc, hU_scaled, htri, ht_sub_le, h2M_le, hδn, hε_le]
  · intro X hX
    let eJ : ↥J ≃ ↥Jsub :=
      { toFun := fun k => ⟨⟨k.1, mem_union_left _ k.2⟩, mem_filter.mpr ⟨mem_univ _, k.2⟩⟩
        invFun := fun k => ⟨k.1.1, (mem_filter.mp k.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hcardA : (Jsub.filter fun k : ι => ∀ x ∈ X, x ∈ Aι k).card =
        (univ.filter fun k : J => ∀ x ∈ X, x ∈ A k.1).card := by
      rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_coe_sort Jsub]; symm
      exact Fintype.sum_equiv eJ _ _ fun k => by simp [eJ, A]
    have hsumU : (∑ k ∈ Jsub, if ∀ x ∈ X, x ∈ Uι k then (qι k) ^ X.card else 0) =
        μ ^ X.card * (∑ k : J, if ∀ x ∈ X, x ∈ U k.1 then (αk k.1)⁻¹ ^ X.card else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_coe_sort Jsub]; symm
      refine Fintype.sum_equiv eJ _ _ fun k => ?_
      have hmem : k.1 ∈ J ∪ K := mem_union_left _ k.2
      have heq1 : (eJ k).1 = ⟨k.1, hmem⟩ := rfl
      rw [heq1]
      simp only [Uι, qι]
      split_ifs
      · rw [div_eq_mul_inv, mul_pow]
      · rw [mul_zero]
    have h1 := hAι_J X hX
    rw [hcardA, hsumU] at h1
    have h2 := scale_near (show 0 ≤ μ ^ X.card by positivity) (hJAqrU X hX)
    have hJ_lo : (n : ℝ) / 2000 ≤ (J.card : ℝ) := by
      have : n ≤ 2000 * (n / 1000) := by omega
      have : (n : ℝ) ≤ 2000 * (J.card : ℝ) := by rw [hJcard]; exact_mod_cast this
      linarith
    have hμ_lo : μ ^ 2 ≤ μ ^ X.card := pow_le_pow_of_le_one (le_of_lt hμ) hμ1 hX
    have ht_bound : t_sub ≤ (ε' / 2) * (μ ^ X.card * (J.card : ℝ)) := by
      have h1' : δ * (n : ℝ) ≤ (ε' / 2) * (μ ^ 2 * ((n : ℝ) / 2000)) := by
        have := mul_le_mul_of_nonneg_right hδ2 (le_of_lt hn_pos); linarith only [this]
      have hmul : μ ^ 2 * ((n : ℝ) / 2000) ≤ μ ^ X.card * (J.card : ℝ) :=
        mul_le_mul hμ_lo hJ_lo (by positivity) (by positivity)
      have h2' := mul_le_mul_of_nonneg_left hmul (show 0 ≤ ε' / 2 by positivity)
      linarith only [ht_sub_le, h1', h2']
    have htri := abs_sub_le
      ((univ.filter fun k : J => ∀ x ∈ X, x ∈ A k.1).card : ℝ)
      (μ ^ X.card * ∑ k : J, if ∀ x ∈ X, x ∈ U k.1 then (αk k.1)⁻¹ ^ X.card else 0)
      (μ ^ X.card * (J.card : ℝ))
    have hpos : 0 ≤ μ ^ X.card * (J.card : ℝ) := by positivity
    have hε_le : ε' / 4 * (μ ^ X.card * (J.card : ℝ)) +
        ε' / 2 * (μ ^ X.card * (J.card : ℝ)) ≤
        ε' * (μ ^ X.card * (J.card : ℝ)) := by
      rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by linarith only [hε'_pos]) hpos
    linarith only [h1, h2, ht_bound, htri, hε_le]
  · intro x Y hY hxY
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    rcases Finset.card_le_one_iff_subset_singleton.mp hY with ⟨y, hsub⟩
    by_cases hYempty : Y = ∅
    · subst hYempty
      have h0 := hdemqrU x ∅ (by simp) (by simp)
      simp only [Finset.card_empty, pow_zero, one_mul, Finset.notMem_empty, false_implies,
        implies_true, ite_true] at h0 ⊢
      rw [Nat.cast_sum]
      have hpos : 0 ≤ p * (n : ℝ) / 11 := by positivity
      have hε_le : ε' / 4 * (p * (n : ℝ) / 11) ≤ ε' * (p * (n : ℝ) / 11) :=
        mul_le_mul_of_nonneg_right (by linarith only [hε'_pos]) hpos
      exact h0.trans hε_le
    · have hYeq : Y = {y} := by
        obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr hYempty
        have hzy : z = y := mem_singleton.mp (hsub hz); subst hzy
        exact Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hz)
      subst hYeq
      let eJ : ↥J ≃ ↥Jsub :=
        { toFun := fun k => ⟨⟨k.1, mem_union_left _ k.2⟩, mem_filter.mpr ⟨mem_univ _, k.2⟩⟩
          invFun := fun k => ⟨k.1.1, (mem_filter.mp k.2).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hsumA : (∑ k ∈ Jsub, if y ∈ Aι k then (eJι k x : ℝ) else 0) =
          ((∑ k : J, if ∀ z ∈ ({y} : Finset (Fin n)), z ∈ A k.1 then
            ((univ.filter fun i : Fin m => uJ k i = x).card +
             (univ.filter fun i : Fin m => vJ k i = x).card) else 0 : ℕ) : ℝ) := by
        rw [← Finset.sum_coe_sort Jsub, Nat.cast_sum]; symm
        refine Fintype.sum_equiv eJ _ _ fun k => ?_
        have hk : k.1 ∈ J := k.2
        have hmem : k.1 ∈ J ∪ K := mem_union_left _ hk
        have heq1 : (eJ k).1 = ⟨k.1, hmem⟩ := rfl
        rw [heq1]
        by_cases hy : y ∈ Aι ⟨k.1, hmem⟩
        · have hyA : ∀ z ∈ ({y} : Finset (Fin n)), z ∈ A k.1 := by
            intro z hz; rw [mem_singleton.mp hz, hA_val ⟨k.1, hmem⟩]; exact hy
          rw [if_pos hyA, if_pos hy]
          simp only [eJι, hk, dite_true]
        · have hyA : ¬ ∀ z ∈ ({y} : Finset (Fin n)), z ∈ A k.1 := by
            intro h; exact hy (by simpa [hA_val ⟨k.1, hmem⟩] using h y (mem_singleton_self y))
          rw [if_neg hyA, if_neg hy, Nat.cast_zero]
      have hsumU : (∑ k ∈ Jsub, if y ∈ Uι k then qι k * (eJι k x : ℝ) else 0) =
          μ * (∑ k : J, if ∀ z ∈ ({y} : Finset (Fin n)), z ∈ U k.1 then
            (αk k.1)⁻¹ ^ ({y} : Finset (Fin n)).card *
              (((univ.filter fun i : Fin m => uJ k i = x).card +
                (univ.filter fun i : Fin m => vJ k i = x).card : ℕ) : ℝ) else 0) := by
        rw [Finset.mul_sum, ← Finset.sum_coe_sort Jsub]; symm
        refine Fintype.sum_equiv eJ _ _ fun k => ?_
        have hk : k.1 ∈ J := k.2
        have hmem : k.1 ∈ J ∪ K := mem_union_left _ hk
        have heq1 : (eJ k).1 = ⟨k.1, hmem⟩ := rfl
        rw [heq1]
        by_cases hy : y ∈ U k.1
        · have hyU : ∀ z ∈ ({y} : Finset (Fin n)), z ∈ U k.1 := by
            intro z hz; rwa [mem_singleton.mp hz]
          rw [if_pos hyU, if_pos hy, Finset.card_singleton, pow_one]
          simp only [qι, eJι, hk, dite_true]
          rw [div_eq_mul_inv]; ring
        · have hyU : ¬ ∀ z ∈ ({y} : Finset (Fin n)), z ∈ U k.1 :=
            fun h => hy (h y (mem_singleton_self y))
          rw [if_neg hyU, if_neg hy, mul_zero]
      have h1 := hAι_eJ x y
      rw [hsumA, hsumU] at h1
      have h2 := scale_near (le_of_lt hμ) (hdemqrU x {y} (by simp) hxY)
      have hmul_eq : μ * (p * (n : ℝ) / 11) = μ ^ ({y} : Finset (Fin n)).card * p * (n : ℝ) / 11 := by
        rw [Finset.card_singleton, pow_one]; ring
      rw [hmul_eq] at h2
      have ht_bound : t_sub ≤ (ε' / 4) * (μ ^ ({y} : Finset (Fin n)).card * p * (n : ℝ) / 11) := by
        have := mul_le_mul_of_nonneg_right hδ3 (le_of_lt hn_pos)
        simp only [card_singleton, pow_one]; linarith only [ht_sub_le, this]
      have htri := abs_sub_le
        ((∑ k : J, if ∀ z ∈ ({y} : Finset (Fin n)), z ∈ A k.1 then
          ((univ.filter fun i : Fin m => uJ k i = x).card +
           (univ.filter fun i : Fin m => vJ k i = x).card) else 0 : ℕ) : ℝ)
        (μ * ∑ k : J, if ∀ z ∈ ({y} : Finset (Fin n)), z ∈ U k.1 then
          (αk k.1)⁻¹ ^ ({y} : Finset (Fin n)).card *
            (((univ.filter fun i : Fin m => uJ k i = x).card +
              (univ.filter fun i : Fin m => vJ k i = x).card : ℕ) : ℝ) else 0)
        (μ ^ ({y} : Finset (Fin n)).card * p * (n : ℝ) / 11)
      have hpos : 0 ≤ μ ^ ({y} : Finset (Fin n)).card * p * (n : ℝ) / 11 := by positivity
      have hε_le : ε' / 4 * (μ ^ ({y} : Finset (Fin n)).card * p * (n : ℝ) / 11) +
          ε' / 4 * (μ ^ ({y} : Finset (Fin n)).card * p * (n : ℝ) / 11) ≤
          ε' * (μ ^ ({y} : Finset (Fin n)).card * p * (n : ℝ) / 11) := by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (by linarith only [hε'_pos]) hpos
      linarith only [h1, h2, ht_bound, htri, hε_le]

end Helpers

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos743_erdos_743_variants_bounded_degree_R1_H1_R2.H4 := by
  intro packCore subsample stageB completePaths
  let μ : ℝ := 1 / 8
  have hμ : 0 < μ := by norm_num
  have hμ1 : μ ≤ 1 := by norm_num
  obtain ⟨q, hq, completeAt⟩ := completePaths μ hμ hμ1
  obtain ⟨p, hp, packAt⟩ := packCore (min q (1 / 2)) (lt_min hq (by norm_num))
  have hpq : p ∈ Set.Ioo 0 q := ⟨hp.1, lt_of_lt_of_le hp.2 (min_le_left _ _)⟩
  have hp_half : p < 1 / 2 := lt_of_lt_of_le hp.2 (min_le_right _ _)
  have hp0 : 0 < p := hp.1
  obtain ⟨ε, hε, completeN⟩ := completeAt p hpq
  let ε' : ℝ := min ε (1 / 100)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hε'_hun : ε' ≤ 1 / 100 := min_le_right _ _
  let ε₁ : ℝ := ε' / 4
  have hε₁_pos : 0 < ε₁ := by positivity
  obtain ⟨c, hc, buildN⟩ := packAt ε₁ hε₁_pos
  let M : ℕ := Nat.ceil (16 / (p ^ 2 * μ ^ 2)) + 1
  have hM1 : 1 ≤ M := by dsimp [M]; omega
  let δ : ℝ := min ((μ * p) ^ 2 / 400)
    (min (ε' * p ^ 2 * μ ^ 2 / 8)
      (min (ε' * μ ^ 2 / 4000) (ε' * μ * p / 44)))
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  refine ⟨c, hc, ?_⟩
  filter_upwards [buildN, completeN, stage_params_bounds (M := M) hp0 hμ hδ_pos]
    with n hbuild hcomp hpar
  obtain ⟨hn1000, hΔ1, ht_sub_pos, ht_or_nonneg, hn_alpha, ht_or_le_δn, ht_sub_le_δn,
    h2M_le_δn, hsub_exp, hor_exp, ha_le⟩ := hpar
  let Δ : ℕ := Nat.sqrt (Nat.sqrt n) + 1
  let t_sub : ℝ := ((Nat.sqrt (Nat.sqrt n) ^ 3 : ℕ) : ℝ)
  let t_or : ℝ := ((Nat.sqrt (Nat.sqrt n) ^ 3 * Nat.sqrt (Nat.sqrt (Nat.sqrt n)) : ℕ) : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  intro T J K hT hJ hJcard hJpaths hK hdisj hKcard _h2le hKleaves
  let bp : ∀ k : J, Fin (n / 1000) × Fin 12 → Fin k := fun k => Classical.choose (hJpaths k.1 k.2)
  have hbp_all : ∀ k : J, Injective (bp k) ∧
      (∀ i (j : Fin 11), (T k).Adj (bp k (i, j.castSucc)) (bp k (i, j.succ))) ∧
      ∀ i j, (T k).degree (bp k (i, j)) = 2 :=
    fun k => Classical.choose_spec (hJpaths k.1 k.2)
  let xK : ∀ k : K, Fin k := fun k => Classical.choose (hKleaves k.1 k.2)
  let yK : ∀ k : K, Fin k := fun k => Classical.choose (Classical.choose_spec (hKleaves k.1 k.2))
  have hxyK : ∀ k : K, xK k ≠ yK k ∧ (T k).degree (xK k) = 1 ∧ (T k).degree (yK k) = 1 ∧
      ¬ (T k).Adj (xK k) (yK k) :=
    fun k => Classical.choose_spec (Classical.choose_spec (hKleaves k.1 k.2))
  let L : ∀ k : K, Fin 2 → Fin k := fun k b => if b = 0 then xK k else yK k
  have hexP : ∀ (k : K) (b : Fin 2), ∃ p : Fin k, ∀ z, (T k).Adj (L k b) z ↔ z = p := by
    intro k b
    have hdeg : (T k).degree (L k b) = 1 := by
      fin_cases b
      · exact (hxyK k).2.1
      · exact (hxyK k).2.2.1
    obtain ⟨p, hp1, hp2⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg
    exact ⟨p, fun z => ⟨fun hz => hp2 z hz, fun hz => hz ▸ hp1⟩⟩
  let P : ∀ k : K, Fin 2 → Fin k := fun k b => Classical.choose (hexP k b)
  have hLP : ∀ k : K, L k 0 ≠ L k 1 ∧ P k 0 ≠ L k 1 ∧ ∀ b z, (T k).Adj (L k b) z ↔ z = P k b := by
    intro k
    have hspec : ∀ b z, (T k).Adj (L k b) z ↔ z = P k b := fun b => Classical.choose_spec (hexP k b)
    refine ⟨(hxyK k).1, ?_, hspec⟩
    intro heq
    have hadj : (T k).Adj (L k 0) (L k 1) := (hspec 0 (L k 1)).mpr heq.symm
    exact (hxyK k).2.2.2 hadj
  obtain ⟨m, hm, core, H, hcore_inj, hcore_disj, hH_free, hHedges, hparLoad4,
    hKslotU, hHqrU, hJAqrU, hdemqrU, hpairdem⟩ :=
    hbuild T J K bp L P hT hJ hJcard hbp_all hK hdisj hKcard hLP
  dsimp only at hcore_inj hcore_disj hH_free hparLoad4 hKslotU hHqrU hJAqrU hdemqrU hpairdem
  let b (k : J) (i : Fin m) (j : Fin 12) : Fin k := bp k (⟨i.1, by omega⟩, j)
  let bp' (k : J) (p : Fin m × Fin 12) : Fin k := b k p.1 p.2
  have hbp'_all : ∀ k : J, Injective (bp' k) ∧
      (∀ i (j : Fin 11), (T k).Adj (bp' k (i, j.castSucc)) (bp' k (i, j.succ))) ∧
      ∀ i j, (T k).degree (bp' k (i, j)) = 2 := by
    intro k
    refine ⟨?_, fun i j => (hbp_all k).2.1 ⟨i.1, by omega⟩ j,
      fun i j => (hbp_all k).2.2 ⟨i.1, by omega⟩ j⟩
    intro p₁ p₂ heq
    have h := (hbp_all k).1 heq
    simp only [Prod.mk.injEq, Fin.ext_iff] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  let C (k : ℕ) : Set (Fin k) :=
    {x | (∀ h : k ∈ J, ∀ (i : Fin m) (j : Fin 10), x ≠ b ⟨k, h⟩ i ⟨j.1 + 1, by omega⟩) ∧
      ∀ h : k ∈ K, ∀ r, x ≠ L ⟨k, h⟩ r}
  let U (k : ℕ) : Finset (Fin n) := univ.filter fun v => ∀ x : Fin k, x ∈ C k → core k x ≠ v
  let αk (k : ℕ) : ℝ := ((U k).card : ℝ) / (n : ℝ)
  let pK (s : K × Fin 2) : Fin n := core s.1 (P s.1 s.2)
  let uJ (k : J) (i : Fin m) : Fin n := core k.1 (b k i 0)
  let vJ (k : J) (i : Fin m) : Fin n := core k.1 (b k i 11)
  have hJ_memS : ∀ k : J, k.1 ∈ Set.Icc 2 n := by
    intro k; have hk := mem_Icc.mp (hJ k.2); exact ⟨by omega, by omega⟩
  have hJK_le : ∀ k ∈ J ∪ K, k ≤ 3 * n / 4 := by
    intro k hk
    rcases mem_union.mp hk with h1 | h2
    · have := mem_Icc.mp (hJ h1); omega
    · have := mem_Icc.mp (hK h2); omega
  have hJK_sub : J ∪ K ⊆ Icc 1 n := by
    intro k hk
    rcases mem_union.mp hk with h1 | h2
    · have := mem_Icc.mp (hJ h1); exact mem_Icc.mpr ⟨by omega, by omega⟩
    · have := mem_Icc.mp (hK h2); exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hJK_card : (J ∪ K).card ≤ n := by
    have h1 := Finset.card_le_card hJK_sub
    rw [Nat.card_Icc] at h1
    omega
  have hK_card_le : K.card ≤ n :=
    (Finset.card_le_card (subset_union_right (s₁ := J))).trans hJK_card
  have hα_bounds : ∀ k ∈ J ∪ K, (1 / 4 : ℝ) ≤ αk k ∧ αk k ≤ 1 := by
    intro k hk
    have hk_le : k ≤ 3 * n / 4 := hJK_le k hk
    have hcomp : (univ : Finset (Fin n)) \ univ.image (core k) ⊆ U k := by
      intro v hv
      simp only [Finset.mem_sdiff, mem_univ, true_and, mem_image, not_exists, not_and] at hv
      simp only [U, mem_filter, mem_univ, true_and]
      intro x _
      exact hv x
    have hcard_im : (univ.image (core k)).card ≤ k :=
      Finset.card_image_le.trans (by simp)
    have hcard_sdiff : n - k ≤ ((univ : Finset (Fin n)) \ univ.image (core k)).card := by
      have h1 := Finset.card_sdiff_add_card_eq_card (subset_univ (univ.image (core k)))
      simp only [card_univ, Fintype.card_fin] at h1
      omega
    have hU_lo : n - k ≤ (U k).card := hcard_sdiff.trans (Finset.card_le_card hcomp)
    have hU_4 : n ≤ 4 * (U k).card := by omega
    have hU_hi : (U k).card ≤ n := by simpa using Finset.card_le_univ (U k)
    constructor
    · dsimp [αk]
      rw [div_le_div_iff₀ (by norm_num) hn_pos]
      have : (n : ℝ) ≤ 4 * ((U k).card : ℝ) := by exact_mod_cast hU_4
      linarith
    · dsimp [αk]
      rw [div_le_one hn_pos]
      exact_mod_cast hU_hi
  have hbp_core : ∀ (k : J) (i : Fin m), b k i 0 ∈ C k.1 ∧ b k i 11 ∈ C k.1 := by
    intro k i
    constructor
    · refine ⟨fun _ i' j' heq => ?_, fun hK' => False.elim (Finset.disjoint_left.mp hdisj k.2 hK')⟩
      have := (hbp_all k).1 heq
      simp only [Prod.mk.injEq, Fin.ext_iff] at this; omega
    · refine ⟨fun _ i' j' heq => ?_, fun hK' => False.elim (Finset.disjoint_left.mp hdisj k.2 hK')⟩
      have := (hbp_all k).1 heq
      simp only [Prod.mk.injEq, Fin.ext_iff] at this; omega
  have heJ_le_one : ∀ (k : J) (x : Fin n),
      (univ.filter fun i : Fin m => uJ k i = x).card +
      (univ.filter fun i : Fin m => vJ k i = x).card ≤ 1 := by
    intro k x
    have hu1 : (univ.filter fun i : Fin m => uJ k i = x).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ => ?_
      have heq : core k.1 (b k i₁ 0) = core k.1 (b k i₂ 0) :=
        (mem_filter.mp hi₁).2.trans (mem_filter.mp hi₂).2.symm
      have h := (hbp_all k).1 (hcore_inj k.1 (hJ_memS k) (hbp_core k i₁).1 (hbp_core k i₂).1 heq)
      simp only [Prod.mk.injEq, Fin.ext_iff] at h
      exact Fin.ext h.1
    have hv1 : (univ.filter fun i : Fin m => vJ k i = x).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ => ?_
      have heq : core k.1 (b k i₁ 11) = core k.1 (b k i₂ 11) :=
        (mem_filter.mp hi₁).2.trans (mem_filter.mp hi₂).2.symm
      have h := (hbp_all k).1 (hcore_inj k.1 (hJ_memS k) (hbp_core k i₁).2 (hbp_core k i₂).2 heq)
      simp only [Prod.mk.injEq, Fin.ext_iff] at h
      exact Fin.ext h.1
    by_cases hu0 : (univ.filter fun i : Fin m => uJ k i = x).card = 0
    · omega
    · obtain ⟨i₁, hi₁⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hu0)
      have hv0 : (univ.filter fun i : Fin m => vJ k i = x).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro i₂ hi₂
        have heq : core k.1 (b k i₁ 0) = core k.1 (b k i₂ 11) :=
          (mem_filter.mp hi₁).2.trans (mem_filter.mp hi₂).2.symm
        have h := (hbp_all k).1 (hcore_inj k.1 (hJ_memS k) (hbp_core k i₁).1 (hbp_core k i₂).2 heq)
        simp only [Prod.mk.injEq, Fin.ext_iff] at h
        omega
      omega
  obtain ⟨A, hA_subU, hA_empty, hKslotA, hHqrA, hJAqrA, hdemqrA⟩ :=
    subsample_transfer (Δ := Δ) (M := M) H U αk pK uJ vJ hμ hμ1 hp0 hp_half hε'_pos hδ_pos
      hn1000 hJcard hKcard hJK_card ht_sub_pos ht_sub_le_δn h2M_le_δn
      ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      hsub_exp (fun k hk => by dsimp only [μ]; linarith only [(hα_bounds k hk).1]) heJ_le_one subsample
      hKslotU
      (fun X Y hYsub hX hY => by
        have h := hHqrU X Y hYsub hX hY
        rw [filter_card_eq_card (s := univ.filter fun z => (∀ x ∈ X, H.Adj x z) ∧ ∀ k ∈ Y, z ∈ U k)
          (fun z => by simp only [mem_filter, mem_univ, true_and, U, C, b])] at h
        exact h)
      hJAqrU
      (fun x Y hY hxY => by
        refine le_trans (le_of_eq ?_) (hdemqrU x Y hY hxY)
        congr 1; congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs
        · congr 1; congr 1; congr 1
          · congr 1; ext i; simp only [mem_filter, mem_univ, true_and, uJ, b]
          · congr 1; ext i; simp only [mem_filter, mem_univ, true_and, vJ, b]
        · rfl)
  clear hKslotU hHqrU hJAqrU hdemqrU
  have hA_disj : ∀ k ∈ Set.Icc 2 n, ∀ x ∈ C k, core k x ∉ A k := by
    intro k _ x hx hmem
    by_cases hk : k ∈ J ∪ K
    · exact (mem_filter.mp (hA_subU k hk hmem)).2 x hx rfl
    · rw [hA_empty k hk] at hmem; exact Finset.notMem_empty _ hmem
  -- Apply H3 (Stage B)
  let AK (k : K) : Finset (Fin n) := A k.1
  let AJ (k : J) : Finset (Fin n) := A k.1
  let dpar (x : Fin n) : ℕ := (univ.filter fun s : K × Fin 2 => pK s = x).card
  let dem (x : Fin n) : ℕ :=
    ∑ k : J, ((univ.filter fun i : Fin m => uJ k i = x).card +
      (univ.filter fun i : Fin m => vJ k i = x).card)
  let O : Finset (Fin n) := univ.filter fun x : Fin n => Odd (H.degree x + dpar x + dem x)
  have hO_even : Even O.card := by
    apply even_card_filter_odd
    have hsum1 : ∑ x : Fin n, H.degree x = 2 * H.edgeFinset.card :=
      H.sum_degrees_eq_twice_card_edges
    have hsum2 : ∑ x : Fin n, dpar x = 2 * K.card := by
      have := Finset.card_eq_sum_card_fiberwise (f := pK) (s := (univ : Finset (K × Fin 2)))
        (t := (univ : Finset (Fin n))) (fun _ _ => mem_univ _)
      simpa [dpar, Fintype.card_prod, Fintype.card_coe, mul_comm] using this.symm
    have hsum3 : ∑ x : Fin n, dem x = 2 * (J.card * m) := by
      dsimp only [dem]
      rw [Finset.sum_comm]
      have hinner : ∀ k : J, ∑ x : Fin n,
          ((univ.filter fun i : Fin m => uJ k i = x).card +
           (univ.filter fun i : Fin m => vJ k i = x).card) = 2 * m := by
        intro k
        rw [Finset.sum_add_distrib]
        have hu := Finset.card_eq_sum_card_fiberwise (f := uJ k) (s := (univ : Finset (Fin m)))
          (t := (univ : Finset (Fin n))) (fun _ _ => mem_univ _)
        have hv := Finset.card_eq_sum_card_fiberwise (f := vJ k) (s := (univ : Finset (Fin m)))
          (t := (univ : Finset (Fin n))) (fun _ _ => mem_univ _)
        simp only [Finset.card_univ, Fintype.card_fin] at hu hv
        omega
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
      ring
    simp only [Finset.sum_add_distrib, hsum1, hsum2, hsum3]
    exact ⟨H.edgeFinset.card + K.card + J.card * m, by ring⟩
  have hparLoad' : ∀ x : Fin n, (univ.filter fun s : K × Fin 2 => pK s = x).card ≤ Δ := fun x => by
    have h4 := hparLoad4 x
    rw [filter_card_eq_card (s := univ.filter fun s : K × Fin 2 => pK s = x)
      (fun s => by simp only [mem_filter, mem_univ, true_and, pK])] at h4
    exact ha_le _ h4
  have ht_or_up : t_or ≤ (μ * p) ^ 2 * (n : ℝ) / 400 := by
    have hδ_le : δ ≤ (μ * p) ^ 2 / 400 := min_le_left _ _
    have h1 := mul_le_mul_of_nonneg_right hδ_le (le_of_lt hn_pos)
    linarith only [ht_or_le_δn, h1]
  have hor_budget : ((n + n ^ 2 + Fintype.card K ^ 2 * n ^ 2 : ℕ) : ℝ) * 2 *
      Real.exp (-2 * t_or ^ 2 / ((Δ : ℝ) ^ 2 * (n : ℝ))) < 1 := by
    rw [Fintype.card_coe]
    exact hor_exp K.card hK_card_le
  have hpairMargin : ((Fintype.card K / M + 2 * Δ + 2 : ℕ) : ℝ) + t_or ≤
      (1 - ε') * p ^ 2 * μ ^ 2 * (n : ℝ) / 4 := by
    have hKM : ((Fintype.card K / M : ℕ) : ℝ) ≤ p ^ 2 * μ ^ 2 * (n : ℝ) / 16 := by
      have hM_gt : 16 / (p ^ 2 * μ ^ 2) ≤ (M : ℝ) := by
        dsimp [M]
        have := Nat.le_ceil (16 / (p ^ 2 * μ ^ 2))
        push_cast; linarith
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
      have h1 : ((Fintype.card K / M : ℕ) : ℝ) * (M : ℝ) ≤ (n : ℝ) := by
        have hnat : K.card / M * M ≤ K.card := Nat.div_mul_le_self K.card M
        simp only [Fintype.card_coe]
        exact_mod_cast (hnat.trans hK_card_le)
      have h2 : ((Fintype.card K / M : ℕ) : ℝ) ≤ (n : ℝ) / (M : ℝ) :=
        (le_div_iff₀ hM_pos).mpr h1
      have h3 : (n : ℝ) / (M : ℝ) ≤ p ^ 2 * μ ^ 2 * (n : ℝ) / 16 := by
        rw [div_le_div_iff₀ hM_pos (by norm_num)]
        have hpm : 0 < p ^ 2 * μ ^ 2 := by positivity
        have := (div_le_iff₀ hpm).mp hM_gt
        nlinarith
      linarith
    have hrest : ((2 * Δ + 2 : ℕ) : ℝ) + t_or ≤ p ^ 2 * μ ^ 2 * (n : ℝ) / 16 := by
      have h2Δ : ((2 * Δ + 2 : ℕ) : ℝ) ≤ (2 * (Δ + 2 * M + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 2 * Δ + 2 ≤ 2 * (Δ + 2 * M + 1) by omega)
      have hδ_le : δ ≤ (μ * p) ^ 2 / 400 := min_le_left _ _
      have hδn : δ * (n : ℝ) ≤ p ^ 2 * μ ^ 2 * (n : ℝ) / 400 := by
        have := mul_le_mul_of_nonneg_right hδ_le (le_of_lt hn_pos)
        linarith
      linarith
    have hcast : ((Fintype.card K / M + 2 * Δ + 2 : ℕ) : ℝ) =
        ((Fintype.card K / M : ℕ) : ℝ) + ((2 * Δ + 2 : ℕ) : ℝ) := by
      push_cast; ring
    have hpmn : 0 ≤ p ^ 2 * μ ^ 2 * (n : ℝ) := by positivity
    nlinarith
  have hHpairA : ∀ (x y : Fin n) (k₁ k₂ : K), x ≠ y → k₁ ≠ k₂ →
      |((H.neighborFinset x ∩ H.neighborFinset y ∩ (AK k₁ ∩ AK k₂)).card : ℝ) -
        p ^ 2 * μ ^ 2 * (n : ℝ)| ≤ ε' * (p ^ 2 * μ ^ 2 * (n : ℝ)) := by
    intro x y k₁ k₂ hxy hk12
    have hne : k₁.1 ≠ k₂.1 := fun h => hk12 (Subtype.ext h)
    have hYsub : ({k₁.1, k₂.1} : Finset ℕ) ⊆ J ∪ K := by
      intro k hk
      simp only [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact mem_union_right _ k₁.2
      · exact mem_union_right _ k₂.2
    have hqr := hHqrA {x, y} {k₁.1, k₂.1} hYsub
      (by rw [Finset.card_pair hxy]) (by rw [Finset.card_pair hne])
    rw [Finset.card_pair hxy, Finset.card_pair hne, filter_card_eq_card
      (s := H.neighborFinset x ∩ H.neighborFinset y ∩ (AK k₁ ∩ AK k₂))
      (fun z => by
        simp only [AK, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, mem_inter,
          SimpleGraph.mem_neighborFinset])] at hqr
    have hBpos : (0 : ℝ) ≤ 2 * (Δ + 2 * M + 1 : ℕ) := by positivity
    linarith
  obtain ⟨w, hw_mem, hw_tree, hw_uniq, hw_odd, hw_load, hEK_card, hinc_eq⟩ :=
    stageB n K H pK AK O μ p ε' t_or Δ M hμ hμ1 hp0 hp_half hε'_pos hε'_hun hΔ1 hM1
      ht_or_nonneg ht_or_up (by simpa [Fintype.card_coe] using hKcard) hO_even hn_alpha
      hor_budget hparLoad' hpairMargin hKslotA hHpairA
  let EK : Finset (Sym2 (Fin n)) := univ.image fun s : K × Fin 2 => s(pK s, w s)
  have hEK_sub : EK ⊆ H.edgeFinset := by
    intro e he
    obtain ⟨s, _, rfl⟩ := mem_image.mp he
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact (hw_mem s).1
  obtain ⟨R, hR_adj⟩ : ∃ R : SimpleGraph (Fin n), ∀ u v, R.Adj u v ↔ H.Adj u v ∧ s(u, v) ∉ EK :=
    ⟨{ Adj := fun u v => H.Adj u v ∧ s(u, v) ∉ EK
       symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
       loopless := ⟨fun _ h => H.ne_of_adj h.1 rfl⟩ }, fun _ _ => Iff.rfl⟩
  let inc (x : Fin n) : Finset (Fin n) := univ.filter fun y => s(x, y) ∈ EK
  obtain ⟨hRedge_sum, hRdeg_sum, hRfilt⟩ := deleted_graph_props H R EK hEK_sub hR_adj
  have hinc_le : ∀ x : Fin n, (inc x).card ≤ Δ + 2 * M + 1 := by
    intro x
    have h1 := hinc_eq x
    have h2 := hparLoad' x
    have h3 := hw_load x
    dsimp [inc, EK]
    omega
  have hRedges : R.edgeFinset.card = 11 * Fintype.card J * m := by
    have hEK_card' : EK.card = 2 * K.card := by simpa [Fintype.card_coe] using hEK_card
    simp only [Fintype.card_coe]
    omega
  have hRparity : ∀ x : Fin n, Even (R.degree x + dem x) := by
    intro x
    have hdeg : R.degree x + (inc x).card = H.degree x := hRdeg_sum x
    have hinc : (inc x).card = dpar x + (univ.filter fun s : K × Fin 2 => w s = x).card := hinc_eq x
    have hodd := hw_odd x
    have hmemO : x ∈ O ↔ Odd (H.degree x + dpar x + dem x) := by simp [O]
    rw [hmemO] at hodd
    have hdest_par : Even ((H.degree x + dpar x + dem x) +
        (univ.filter fun s : K × Fin 2 => w s = x).card) := by
      rw [Nat.even_add, ← Nat.not_odd_iff_even, ← Nat.not_odd_iff_even, hodd]
    have htot : H.degree x + dpar x + dem x +
        (univ.filter fun s : K × Fin 2 => w s = x).card =
        (R.degree x + dem x) + 2 * (inc x).card := by
      omega
    rw [htot, Nat.even_add] at hdest_par
    exact hdest_par.mpr (even_two_mul _)
  have hu_ne_v : ∀ (k : J) (i : Fin m), uJ k i ≠ vJ k i ∧ uJ k i ∉ AJ k ∧ vJ k i ∉ AJ k := by
    intro k i
    have ⟨h0, h11⟩ := hbp_core k i
    refine ⟨?_, hA_disj k.1 (hJ_memS k) _ h0, hA_disj k.1 (hJ_memS k) _ h11⟩
    intro heq
    have := (hbp_all k).1 (hcore_inj k.1 (hJ_memS k) h0 h11 heq)
    simp only [Prod.mk.injEq, Fin.ext_iff] at this; omega
  have hu_disj : ∀ (k : J) (i₁ i₂ : Fin m), i₁ ≠ i₂ →
      uJ k i₁ ≠ uJ k i₂ ∧ vJ k i₁ ≠ vJ k i₂ ∧ uJ k i₁ ≠ vJ k i₂ := by
    intro k i₁ i₂ hne
    have ⟨h01, h111⟩ := hbp_core k i₁
    have ⟨h02, h112⟩ := hbp_core k i₂
    refine ⟨?_, ?_, ?_⟩
    · intro heq
      have h := (hbp_all k).1 (hcore_inj k.1 (hJ_memS k) h01 h02 heq)
      simp only [Prod.mk.injEq, Fin.ext_iff] at h
      exact hne (Fin.ext h.1)
    · intro heq
      have h := (hbp_all k).1 (hcore_inj k.1 (hJ_memS k) h111 h112 heq)
      simp only [Prod.mk.injEq, Fin.ext_iff] at h
      exact hne (Fin.ext h.1)
    · intro heq
      have h := (hbp_all k).1 (hcore_inj k.1 (hJ_memS k) h01 h112 heq)
      simp only [Prod.mk.injEq, Fin.ext_iff] at h
      exact hne (Fin.ext h.1)
  have hpairdem' : ∀ x y : Fin n, x ≠ y →
      (∑ k : J, ((univ.filter fun i : Fin m => s(uJ k i, vJ k i) = s(x, y)).card : ℝ)) ≤
        ε' * p ^ 2 * (n : ℝ) := by
    intro x y hxy
    have h := hpairdem x y hxy
    have hle : ε₁ * p ^ 2 * (n : ℝ) ≤ ε' * p ^ 2 * (n : ℝ) := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (by dsimp [ε₁]; linarith only [hε'_pos]) (by positivity)
    refine le_trans ?_ (h.trans hle)
    refine Finset.sum_le_sum fun k _ => ?_
    exact_mod_cast (filter_card_eq_card
      (s := univ.filter fun i : Fin m => s(uJ k i, vJ k i) = s(x, y))
      (fun i => by simp only [mem_filter, mem_univ, true_and, uJ, vJ, b])).ge
  obtain ⟨hR_qr, hJA_est, hdem_est, hpair_est⟩ :=
    stage_C_qr_from_A H R A uJ vJ inc hμ hp0 hε'_le hinc_le hRfilt hHqrA hJAqrA hdemqrA hpairdem'
  obtain ⟨path, hpath_mem, hpath_inj, hpath_adj, hpath_uniq⟩ :=
    hcomp J m R AJ uJ vJ (by rw [Fintype.card_coe]; exact hJcard) hRedges
      hu_ne_v hu_disj hRparity hR_qr hJA_est hdem_est hpair_est
  exact leaf_edge_packing_assembly T J K hdisj bp' L P C core H R A w path
    hbp'_all hLP (fun _ _ _ => Iff.rfl) hcore_inj hcore_disj hH_free hA_disj
    hw_mem hw_tree hw_uniq
    (fun u v huv =>
      let h := (hR_adj u v).mp huv
      ⟨h.1, fun s heq => h.2 (mem_image.mpr ⟨s, mem_univ _, heq.symm⟩)⟩)
    hpath_mem hpath_inj hpath_adj hpath_uniq

end OMA.R_Erdos743_erdos_743_variants_bounded_degree_R1_H1_R2_H4_R1
