import OMAReductions.R_Erdos743_erdos_743_variants_almost_linear_degree_R1_H1_R1

-- Reduction Erdos743.erdos_743.variants.almost_linear_degree.R1.H1.R1.H2.R1 of step Erdos743.erdos_743.variants.almost_linear_degree.R1.H1.R1.H2
-- Credit: @bigdegenenergy

/-!
Decompose the bare-path tree-packing theorem with parity reservoir `R1.H1.R1.H2`
(Allen-Boettcher-Clemens-Hladky-Piguet-Taraz, arXiv:2106.11720, Theorem 10)
into four orthogonal stages:
1. `H1`: Undirected almost-perfect core packing (Stage A) excising `m` bare paths
   of 10 interior vertices (11 edges) from each tree in `J` and two non-adjacent
   leaves from each tree in `K`, leaving a quasirandom graph `H`.
2. `H2`: Weighted random orientation concentration on an undirected graph `H`
   (Hoeffding bound for weighted in-degrees, weighted common in-neighborhoods,
   and common out-neighborhoods in test sets).
3. `H3`: Deterministic parity correction (Stage B) assigning the `2 * |K|` leaves
   of `K` along an asymmetric orientation `D` to realize any even-cardinality
   target parity set `O` with pairwise distinct edges, distinct leaves per tree,
   and bounded destination load.
4. `H4`: Bare-path completion (Stages C-G) decomposing a parity-matched quasirandom
   leftover graph `R` into edge-disjoint 11-edge bare paths connecting prescribed
   endpoint pairs with tree-disjoint interiors in `A k`.
-/

namespace OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R1_H1_R1_H2_R1

open Filter Finset SimpleGraph Real Function
open scoped Classical

/-- Undirected almost-perfect core packing with bare-path and parity-leaf reserves (Stage A). -/
def H1 : Prop :=
  ∃ μ:ℝ, 0<μ ∧ μ≤1 ∧ ∀ q>(0:ℝ), ∃ p∈Set.Ioo 0 q, ∀ ε>(0:ℝ), ∃ c>(0:ℝ),
  ∀ᶠ n:ℕ in atTop, let S:=Set.Icc 2 n; let V:=Fin n
  ∀ (T:∀ k, SimpleGraph (Fin k)) (J K:Finset ℕ) (bp:∀ k:J, Fin (n/1000)×Fin 12→Fin k)
    (L P:∀ k:K, Fin 2→Fin k),
  (∀ k∈S, (T k).IsTree ∧ ((T k).maxDegree:ℝ)≤c*n/log n) →
  J⊆Icc ((n+3)/4) (n/2) → #J=n/1000 →
  (∀ k:J, Injective (bp k) ∧ (∀ i (j:Fin 11), (T k).Adj (bp k (i,j.castSucc)) (bp k (i,j.succ))) ∧
    ∀ i j, (T k).degree (bp k (i,j))=2) →
  K⊆Icc 3 (3*n/4) → Disjoint J K → 4*n≤3*(2*#K) →
  (∀ k:K, L k 0≠L k 1 ∧ P k 0≠L k 1 ∧ ∀ b z, (T k).Adj (L k b) z ↔ z=P k b) →
  ∃ (m:ℕ) (hm:m≤n/1000) (f:∀ k, Fin k→V) (H:SimpleGraph V) (A:ℕ→Finset V) (Δ M:ℕ) (t:ℝ),
  let F {α} [Fintype α] (Q:α→Prop) := #(univ.filter Q)
  let b (k:J) (i:Fin m) j := bp k (⟨i.1,by omega⟩,j)
  let C k := {x:Fin k | (∀ h:k∈J, ∀ i (j:Fin 10), x≠b ⟨k,h⟩ i ⟨j.1+1,by omega⟩) ∧ ∀ h:k∈K, ∀ r, x≠L ⟨k,h⟩ r}
  let E k x y := ∃ a d, a∈C k ∧ d∈C k ∧ (T k).Adj a d ∧ f k a=x ∧ f k d=y
  let pK (s:K×Fin 2) := f s.1 (P s.1 s.2)
  let u k i := f k.1 (b k i 0); let v k i := f k.1 (b k i 11)
  let eJ k x := F (fun i => u k i=x) + F (fun i => v k i=x)
  let nr (x y:ℝ) := |x-y|+2*(Δ+2*M+1:ℕ)≤ε*y
  (∀ k∈S, Set.InjOn (f k) (C k)) ∧ (∀ k∈S, ∀ l∈S, k<l → ∀ x y, E k x y → ¬E l x y) ∧
  (∀ k∈S, ∀ x y, H.Adj x y → ¬E k x y) ∧ (∀ k∈S, ∀ x∈C k, f k x∉A k) ∧
  #H.edgeFinset=2*#K+11*#J*m ∧ 1≤Δ ∧ 1≤M ∧ 0≤t ∧ t≤(μ*p)^2*n/400 ∧
  ((n+n^2+#K^2*n^2:ℕ):ℝ)*2*exp (-2*t^2/((Δ:ℝ)^2*n))<1 ∧
  (∀ x, F (fun s => pK s=x)≤Δ) ∧ ((#K/M+2*Δ+2:ℕ):ℝ)+t≤(1-ε)*p^2*μ^2*n/4 ∧
  (∀ X:Finset V, 1≤#X → #X≤2 → nr (F fun s => ∀ x∈X, H.Adj (pK s) x ∧ x∈A s.1) ((p*μ)^#X*(2*#K))) ∧
  (∀ (X:Finset V) (Y:Finset ℕ), Y⊆J∪K → #X≤2 → #Y≤2 →
    nr (F fun z => (∀ x∈X, H.Adj x z) ∧ ∀ k∈Y, z∈A k) (p^#X*μ^#Y*n)) ∧
  (∀ X:Finset V, #X≤2 → nr (F fun k:J => ∀ x∈X, x∈A k) (μ^#X*#J)) ∧
  (∀ x (Y:Finset V), #Y≤1 → nr (∑ k:J, if ∀ y∈Y, y∈A k then eJ k x else 0:ℕ) (μ^#Y*p*n/11)) ∧
  (∀ x y, x≠y → (∑ k:J, (F fun i => s(u k i,v k i)=s(x,y):ℝ))≤ε*p^2*n)

/-- Weighted random orientation concentration on an undirected graph `H`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (I : Type) [Fintype I] (H : SimpleGraph (Fin n)) (W : ℝ)
    (w₁ : Fin n → Fin n → ℝ) (w₂ : Fin n → Fin n → Fin n → ℝ)
    (L : I → Finset (Fin n)) (t : ℝ),
    1 ≤ W → 0 ≤ t →
    (∀ v u, 0 ≤ w₁ v u ∧ w₁ v u ≤ W) →
    (∀ x y u, 0 ≤ w₂ x y u ∧ w₂ x y u ≤ W) →
    ((n + n ^ 2 + Fintype.card I * n ^ 2 : ℕ) : ℝ) * 2 *
      Real.exp (-2 * t ^ 2 / (W ^ 2 * (n : ℝ))) < 1 →
    ∃ D : Fin n → Finset (Fin n),
      (∀ u v, v ∈ D u → u ∉ D v) ∧
      (∀ u v, (v ∈ D u ∨ u ∈ D v) ↔ H.Adj u v) ∧
      (∀ v, |(∑ u ∈ H.neighborFinset v, if v ∈ D u then w₁ v u else 0) -
        (∑ u ∈ H.neighborFinset v, w₁ v u) / 2| < t) ∧
      (∀ x y, x ≠ y → |(∑ u ∈ H.neighborFinset x ∩ H.neighborFinset y,
        if x ∈ D u ∧ y ∈ D u then w₂ x y u else 0) -
        (∑ u ∈ H.neighborFinset x ∩ H.neighborFinset y, w₂ x y u) / 4| < t) ∧
      (∀ i x y, x ≠ y → |((D x ∩ D y ∩ L i).card : ℝ) -
        ((H.neighborFinset x ∩ H.neighborFinset y ∩ L i).card : ℝ) / 4| < t)

/-- Deterministic parity correction assigning `2 * |ι|` leaves along an asymmetric orientation `D`
to match any even-cardinality target parity set `O` (Stage B). -/
def H3 : Prop :=
  ∀ (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (D : Fin n → Finset (Fin n))
    (par : ι × Fin 2 → Fin n)
    (A : ι → Finset (Fin n))
    (O : Finset (Fin n))
    (α : ℝ) (Δ M : ℕ),
    (∀ u v, v ∈ D u → u ∉ D v) →
    4 * n ≤ 3 * (2 * Fintype.card ι) →
    Even O.card →
    0 < α → 1 ≤ M →
    10 ≤ α * (2 * Fintype.card ι : ℝ) →
    (∀ u : Fin n, (univ.filter fun s : ι × Fin 2 => par s = u).card ≤ Δ) →
    5 * Δ + 2 ≤ 2 * Fintype.card ι - n →
    (∀ v : Fin n, α * (2 * Fintype.card ι : ℝ) ≤
      ((univ.filter fun s : ι × Fin 2 => v ∈ D (par s) ∧ v ∈ A s.1).card : ℝ)) →
    (∀ x y : Fin n, x ≠ y →
      ((univ.filter fun s : ι × Fin 2 =>
        x ∈ D (par s) ∧ y ∈ D (par s) ∧ x ∈ A s.1 ∧ y ∈ A s.1).card : ℝ) ≤
      (11 / 10 : ℝ) * α ^ 2 * (2 * Fintype.card ι : ℝ)) →
    (∀ s₁ s₂ : ι × Fin 2, s₁.1 ≠ s₂.1 → par s₁ ≠ par s₂ →
      Fintype.card ι / M + 2 * Δ + 2 <
      (D (par s₁) ∩ D (par s₂) ∩ (A s₁.1 ∩ A s₂.1)).card) →
    ∃ w : ι × Fin 2 → Fin n,
      (∀ s, w s ∈ D (par s) ∧ w s ∈ A s.1) ∧
      (∀ k : ι, w (k, 0) ≠ w (k, 1)) ∧
      (∀ s₁ s₂, s₁ ≠ s₂ → s(par s₁, w s₁) ≠ s(par s₂, w s₂)) ∧
      (∀ v : Fin n, Odd (univ.filter fun s : ι × Fin 2 => w s = v).card ↔ v ∈ O) ∧
      (∀ v : Fin n, (univ.filter fun s : ι × Fin 2 => w s = v).card ≤ 2 * M + 1)

/-- Bare-path completion decomposing a parity-matched quasirandom leftover graph `R` into
edge-disjoint 11-edge bare paths with prescribed endpoints and tree-disjoint interiors (Stages C-G). -/
def H4 : Prop :=
  ∀ μ : ℝ, 0 < μ → μ ≤ 1 → ∃ q > (0 : ℝ), ∀ p ∈ Set.Ioo 0 q, ∃ ε > (0 : ℝ),
  ∀ᶠ n : ℕ in atTop,
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (m : ℕ) (R : SimpleGraph (Fin n))
    (A : ι → Finset (Fin n)) (u v : ι → Fin m → Fin n),
  let eJ (k : ι) x := #(univ.filter fun i => u k i = x) + #(univ.filter fun i => v k i = x)
  let dem x := ∑ k : ι, eJ k x
  let nr (x y : ℝ) := |x - y| ≤ ε * y
  Fintype.card ι = n / 1000 → #R.edgeFinset = 11 * Fintype.card ι * m →
  (∀ k i, u k i ≠ v k i ∧ u k i ∉ A k ∧ v k i ∉ A k) →
  (∀ k i₁ i₂, i₁ ≠ i₂ → u k i₁ ≠ u k i₂ ∧ v k i₁ ≠ v k i₂ ∧ u k i₁ ≠ v k i₂) →
  (∀ x, Even (R.degree x + dem x)) →
  (∀ (X : Finset (Fin n)) (Y : Finset ι), #X ≤ 2 → #Y ≤ 2 →
    nr #(univ.filter fun z => (∀ x ∈ X, R.Adj x z) ∧ ∀ k ∈ Y, z ∈ A k) (p ^ #X * μ ^ #Y * n)) →
  (∀ X : Finset (Fin n), #X ≤ 2 →
    nr #(univ.filter fun k : ι => ∀ x ∈ X, x ∈ A k) (μ ^ #X * Fintype.card ι)) →
  (∀ x (Y : Finset (Fin n)), #Y ≤ 1 →
    nr (∑ k : ι, if ∀ y ∈ Y, y ∈ A k then eJ k x else 0 : ℕ) (μ ^ #Y * p * n / 11)) →
  (∀ x y, x ≠ y → (∑ k : ι, (#(univ.filter fun i => s(u k i, v k i) = s(x, y)) : ℝ)) ≤ ε * p ^ 2 * n) →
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

private lemma weighted_sum_slots_one {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : SimpleGraph (Fin n)) (D : Fin n → Finset (Fin n))
    (hcover : ∀ u v, (v ∈ D u ∨ u ∈ D v) ↔ H.Adj u v)
    (par : ι × Fin 2 → Fin n) (A : ι → Finset (Fin n)) (v : Fin n) :
    ((univ.filter fun s : ι × Fin 2 => v ∈ D (par s) ∧ v ∈ A s.1).card : ℝ) =
      ∑ u ∈ H.neighborFinset v,
        if v ∈ D u then
          ((univ.filter fun s : ι × Fin 2 => par s = u ∧ v ∈ A s.1).card : ℝ)
        else 0 := by
  have hnat :
      (univ.filter fun s : ι × Fin 2 => v ∈ D (par s) ∧ v ∈ A s.1).card =
      ∑ u ∈ H.neighborFinset v,
        if v ∈ D u then
          (univ.filter fun s : ι × Fin 2 => par s = u ∧ v ∈ A s.1).card
        else 0 := by
    have hite : ∀ u, (if v ∈ D u then
          (univ.filter fun s : ι × Fin 2 => par s = u ∧ v ∈ A s.1).card
        else 0) =
        (if v ∈ D u then univ.filter fun s : ι × Fin 2 => par s = u ∧ v ∈ A s.1 else ∅).card :=
      fun u => by split_ifs <;> simp
    simp_rw [hite]
    rw [← Finset.card_biUnion]
    · congr 1
      ext s
      simp only [mem_filter, mem_univ, true_and, mem_biUnion, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨hvD, hvA⟩
        have hadj : H.Adj v (par s) := ((hcover (par s) v).mp (Or.inl hvD)).symm
        refine ⟨par s, hadj, ?_⟩
        simp [hvD, hvA]
      · rintro ⟨u, _, hu⟩
        split_ifs at hu with hvD
        · simp only [mem_filter, mem_univ, true_and] at hu
          exact ⟨hu.1 ▸ hvD, hu.2⟩
        · simp at hu
    · intro u₁ _ u₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro s hs₁ hs₂
      split_ifs at hs₁ hs₂
      all_goals simp only [mem_filter, mem_univ, true_and, notMem_empty] at hs₁ hs₂
      exact hne (hs₁.1.symm.trans hs₂.1)
  rw [hnat]
  push_cast
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs <;> simp

private lemma weighted_sum_slots_one_undir {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : SimpleGraph (Fin n)) (par : ι × Fin 2 → Fin n) (A : ι → Finset (Fin n)) (v : Fin n) :
    ((univ.filter fun s : ι × Fin 2 => H.Adj (par s) v ∧ v ∈ A s.1).card : ℝ) =
      ∑ u ∈ H.neighborFinset v,
        ((univ.filter fun s : ι × Fin 2 => par s = u ∧ v ∈ A s.1).card : ℝ) := by
  have hnat :
      (univ.filter fun s : ι × Fin 2 => H.Adj (par s) v ∧ v ∈ A s.1).card =
      ∑ u ∈ H.neighborFinset v,
        (univ.filter fun s : ι × Fin 2 => par s = u ∧ v ∈ A s.1).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext s
      simp only [mem_filter, mem_univ, true_and, mem_biUnion, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨hadj, hvA⟩
        exact ⟨par s, hadj.symm, rfl, hvA⟩
      · rintro ⟨u, hadj, rfl, hvA⟩
        exact ⟨hadj.symm, hvA⟩
    · intro u₁ _ u₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro s hs₁ hs₂
      simp only [mem_filter, mem_univ, true_and] at hs₁ hs₂
      exact hne (hs₁.1.symm.trans hs₂.1)
  rw [hnat]
  push_cast
  rfl

private lemma weighted_sum_slots_two {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : SimpleGraph (Fin n)) (D : Fin n → Finset (Fin n))
    (hcover : ∀ u v, (v ∈ D u ∨ u ∈ D v) ↔ H.Adj u v)
    (par : ι × Fin 2 → Fin n) (A : ι → Finset (Fin n)) (x y : Fin n) :
    ((univ.filter fun s : ι × Fin 2 =>
      x ∈ D (par s) ∧ y ∈ D (par s) ∧ x ∈ A s.1 ∧ y ∈ A s.1).card : ℝ) =
      ∑ u ∈ H.neighborFinset x ∩ H.neighborFinset y,
        if x ∈ D u ∧ y ∈ D u then
          ((univ.filter fun s : ι × Fin 2 => par s = u ∧ x ∈ A s.1 ∧ y ∈ A s.1).card : ℝ)
        else 0 := by
  have hnat :
      (univ.filter fun s : ι × Fin 2 =>
        x ∈ D (par s) ∧ y ∈ D (par s) ∧ x ∈ A s.1 ∧ y ∈ A s.1).card =
      ∑ u ∈ H.neighborFinset x ∩ H.neighborFinset y,
        if x ∈ D u ∧ y ∈ D u then
          (univ.filter fun s : ι × Fin 2 => par s = u ∧ x ∈ A s.1 ∧ y ∈ A s.1).card
        else 0 := by
    have hite : ∀ u, (if x ∈ D u ∧ y ∈ D u then
          (univ.filter fun s : ι × Fin 2 => par s = u ∧ x ∈ A s.1 ∧ y ∈ A s.1).card
        else 0) =
        (if x ∈ D u ∧ y ∈ D u then
          univ.filter fun s : ι × Fin 2 => par s = u ∧ x ∈ A s.1 ∧ y ∈ A s.1 else ∅).card :=
      fun u => by split_ifs <;> simp
    simp_rw [hite]
    rw [← Finset.card_biUnion]
    · congr 1
      ext s
      simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_inter,
        SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨hxD, hyD, hxA, hyA⟩
        have hadjx : H.Adj x (par s) := ((hcover (par s) x).mp (Or.inl hxD)).symm
        have hadjy : H.Adj y (par s) := ((hcover (par s) y).mp (Or.inl hyD)).symm
        refine ⟨par s, ⟨hadjx, hadjy⟩, ?_⟩
        simp [hxD, hyD, hxA, hyA]
      · rintro ⟨u, _, hu⟩
        split_ifs at hu with hxyD
        · simp only [mem_filter, mem_univ, true_and] at hu
          exact ⟨hu.1 ▸ hxyD.1, hu.1 ▸ hxyD.2, hu.2.1, hu.2.2⟩
        · simp at hu
    · intro u₁ _ u₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro s hs₁ hs₂
      split_ifs at hs₁ hs₂
      all_goals simp only [mem_filter, mem_univ, true_and, notMem_empty] at hs₁ hs₂
      exact hne (hs₁.1.symm.trans hs₂.1)
  rw [hnat]
  push_cast
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs <;> simp

private lemma weighted_sum_slots_two_undir {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : SimpleGraph (Fin n)) (par : ι × Fin 2 → Fin n) (A : ι → Finset (Fin n)) (x y : Fin n) :
    ((univ.filter fun s : ι × Fin 2 =>
      H.Adj (par s) x ∧ H.Adj (par s) y ∧ x ∈ A s.1 ∧ y ∈ A s.1).card : ℝ) =
      ∑ u ∈ H.neighborFinset x ∩ H.neighborFinset y,
        ((univ.filter fun s : ι × Fin 2 => par s = u ∧ x ∈ A s.1 ∧ y ∈ A s.1).card : ℝ) := by
  have hnat :
      (univ.filter fun s : ι × Fin 2 =>
        H.Adj (par s) x ∧ H.Adj (par s) y ∧ x ∈ A s.1 ∧ y ∈ A s.1).card =
      ∑ u ∈ H.neighborFinset x ∩ H.neighborFinset y,
        (univ.filter fun s : ι × Fin 2 => par s = u ∧ x ∈ A s.1 ∧ y ∈ A s.1).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext s
      simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_inter,
        SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨hx, hy, hxA, hyA⟩
        exact ⟨par s, ⟨hx.symm, hy.symm⟩, rfl, hxA, hyA⟩
      · rintro ⟨u, ⟨hx, hy⟩, rfl, hxA, hyA⟩
        exact ⟨hx.symm, hy.symm, hxA, hyA⟩
    · intro u₁ _ u₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro s hs₁ hs₂
      simp only [mem_filter, mem_univ, true_and] at hs₁ hs₂
      exact hne (hs₁.1.symm.trans hs₂.1)
  rw [hnat]
  push_cast
  rfl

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

private lemma inc_card_of_oriented_edges {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : Fin n → Finset (Fin n)) (hasym : ∀ u v, v ∈ D u → u ∉ D v)
    (par w : ι × Fin 2 → Fin n)
    (hmem : ∀ s, w s ∈ D (par s))
    (huniq : ∀ s₁ s₂, s₁ ≠ s₂ → s(par s₁, w s₁) ≠ s(par s₂, w s₂)) :
    let E : Finset (Sym2 (Fin n)) := univ.image fun s => s(par s, w s)
    E.card = 2 * Fintype.card ι ∧
    ∀ x : Fin n, (univ.filter fun y : Fin n => s(x, y) ∈ E).card =
      (univ.filter fun s : ι × Fin 2 => par s = x).card +
      (univ.filter fun s : ι × Fin 2 => w s = x).card := by
  intro E
  have hinj_e : Injective (fun s : ι × Fin 2 => s(par s, w s)) := by
    intro s₁ s₂ heq
    by_contra hne
    exact huniq s₁ s₂ hne heq
  have hEcard : E.card = 2 * Fintype.card ι := by
    rw [Finset.card_image_of_injective _ hinj_e, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, mul_comm]
  refine ⟨hEcard, fun x => ?_⟩
  let P := univ.filter fun s : ι × Fin 2 => par s = x
  let Q := univ.filter fun s : ι × Fin 2 => w s = x
  let outE := P.image w
  let inE := Q.image par
  have hdisj_oi : Disjoint outE inE := by
    rw [Finset.disjoint_left]
    intro y hyO hyI
    obtain ⟨s₁, hs₁, rfl⟩ := mem_image.mp hyO
    obtain ⟨s₂, hs₂, hpar2⟩ := mem_image.mp hyI
    have h1 : w s₁ ∈ D x := (mem_filter.mp hs₁).2 ▸ hmem s₁
    have h2 : x ∈ D (w s₁) := by
      have hw2 : w s₂ = x := (mem_filter.mp hs₂).2
      have := hmem s₂
      rwa [hw2, hpar2] at this
    exact hasym x (w s₁) h1 h2
  have hunion : (univ.filter fun y : Fin n => s(x, y) ∈ E) = outE ∪ inE := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_union, outE, inE, mem_image, P, Q, E]
    constructor
    · rintro ⟨s, heq⟩
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨s, h1, h2⟩
      · exact Or.inr ⟨s, h2, h1⟩
    · rintro (⟨s, h1, h2⟩ | ⟨s, h1, h2⟩)
      · exact ⟨s, by rw [h1, h2]⟩
      · exact ⟨s, by rw [h1, h2, Sym2.eq_swap]⟩
  have hinj_out : Set.InjOn w (P : Set (ι × Fin 2)) := by
    intro s₁ hs₁ s₂ hs₂ heq
    apply hinj_e
    have hp1 : par s₁ = x := (mem_filter.mp hs₁).2
    have hp2 : par s₂ = x := (mem_filter.mp hs₂).2
    dsimp only
    rw [hp1, hp2, heq]
  have hinj_in : Set.InjOn par (Q : Set (ι × Fin 2)) := by
    intro s₁ hs₁ s₂ hs₂ heq
    apply hinj_e
    have hw1 : w s₁ = x := (mem_filter.mp hs₁).2
    have hw2 : w s₂ = x := (mem_filter.mp hs₂).2
    dsimp only
    rw [hw1, hw2, heq]
  rw [hunion, Finset.card_union_of_disjoint hdisj_oi,
    Finset.card_image_of_injOn hinj_out, Finset.card_image_of_injOn hinj_in]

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

private lemma stage_B_orient_bounds {n Δ M : ℕ} {K J : Finset ℕ} {μ p ε' t : ℝ}
    (H : SimpleGraph (Fin n)) (D : Fin n → Finset (Fin n))
    (pK : K × Fin 2 → Fin n) (A : ℕ → Finset (Fin n))
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hp0 : 0 < p) (hp_half : p < 1 / 2)
    (hε'_hun : ε' ≤ 1 / 100) (ht_up : t ≤ (μ * p) ^ 2 * (n : ℝ) / 400)
    (hKcard : 4 * n ≤ 3 * (2 * K.card))
    (hpairMargin : ((K.card / M + 2 * Δ + 2 : ℕ) : ℝ) + t ≤ (1 - ε') * p ^ 2 * μ ^ 2 * (n : ℝ) / 4)
    (hDcover : ∀ u v, (v ∈ D u ∨ u ∈ D v) ↔ H.Adj u v)
    (hDw₁ : ∀ v, |(∑ u ∈ H.neighborFinset v,
        if v ∈ D u then ((univ.filter fun s : K × Fin 2 => pK s = u ∧ v ∈ A s.1).card : ℝ) else 0) -
      (∑ u ∈ H.neighborFinset v,
        ((univ.filter fun s : K × Fin 2 => pK s = u ∧ v ∈ A s.1).card : ℝ)) / 2| < t)
    (hDw₂ : ∀ x y, x ≠ y → |(∑ u ∈ H.neighborFinset x ∩ H.neighborFinset y,
        if x ∈ D u ∧ y ∈ D u then
          ((univ.filter fun s : K × Fin 2 => pK s = u ∧ x ∈ A s.1 ∧ y ∈ A s.1).card : ℝ)
        else 0) -
      (∑ u ∈ H.neighborFinset x ∩ H.neighborFinset y,
        ((univ.filter fun s : K × Fin 2 => pK s = u ∧ x ∈ A s.1 ∧ y ∈ A s.1).card : ℝ)) / 4| < t)
    (hDL : ∀ (pair : K × K) (x y : Fin n), x ≠ y →
      |((D x ∩ D y ∩ (A pair.1.1 ∩ A pair.2.1)).card : ℝ) -
        ((H.neighborFinset x ∩ H.neighborFinset y ∩ (A pair.1.1 ∩ A pair.2.1)).card : ℝ) / 4| < t)
    (hKslot : ∀ X : Finset (Fin n), 1 ≤ X.card → X.card ≤ 2 →
      |((univ.filter fun s : K × Fin 2 => ∀ x ∈ X, H.Adj (pK s) x ∧ x ∈ A s.1).card : ℝ) -
        (p * μ) ^ X.card * (2 * K.card : ℝ)| + 2 * (Δ + 2 * M + 1 : ℕ) ≤
        ε' * ((p * μ) ^ X.card * (2 * K.card : ℝ)))
    (hHqr : ∀ (X : Finset (Fin n)) (Y : Finset ℕ), Y ⊆ J ∪ K → X.card ≤ 2 → Y.card ≤ 2 →
      |((univ.filter fun z : Fin n => (∀ x ∈ X, H.Adj x z) ∧ ∀ k ∈ Y, z ∈ A k).card : ℝ) -
        p ^ X.card * μ ^ Y.card * (n : ℝ)| + 2 * (Δ + 2 * M + 1 : ℕ) ≤
        ε' * (p ^ X.card * μ ^ Y.card * (n : ℝ))) :
    let α : ℝ := (98 / 100 : ℝ) * (μ * p / 2)
    (∀ v : Fin n, α * (2 * Fintype.card K : ℝ) ≤
      ((univ.filter fun s : K × Fin 2 => v ∈ D (pK s) ∧ v ∈ A s.1).card : ℝ)) ∧
    (∀ x y : Fin n, x ≠ y →
      ((univ.filter fun s : K × Fin 2 =>
        x ∈ D (pK s) ∧ y ∈ D (pK s) ∧ x ∈ A s.1 ∧ y ∈ A s.1).card : ℝ) ≤
      (11 / 10 : ℝ) * α ^ 2 * (2 * Fintype.card K : ℝ)) ∧
    (∀ s₁ s₂ : K × Fin 2, s₁.1 ≠ s₂.1 → pK s₁ ≠ pK s₂ →
      Fintype.card K / M + 2 * Δ + 2 <
      (D (pK s₁) ∩ D (pK s₂) ∩ (A s₁.1 ∩ A s₂.1)).card) := by
  intro α
  have hBpos : (0 : ℝ) ≤ 2 * (Δ + 2 * M + 1 : ℕ) := by positivity
  have hn_le_2K : (n : ℝ) ≤ (2 * K.card : ℝ) := by exact_mod_cast (show n ≤ 2 * K.card by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro v
    have hrew := weighted_sum_slots_one H D hDcover pK (fun k : K => A k.1) v
    have hund := weighted_sum_slots_one_undir H pK (fun k : K => A k.1) v
    have hconc := (abs_lt.mp (hDw₁ v)).1
    have hslot := hKslot {v} (by simp) (by simp)
    rw [Finset.card_singleton, pow_one, filter_card_eq_card
      (s := univ.filter fun s : K × Fin 2 => H.Adj (pK s) v ∧ v ∈ A s.1)
      (fun s => by simp only [mem_filter, mem_univ, true_and, mem_singleton, forall_eq])] at hslot
    have hpmK : 0 ≤ p * μ * (2 * K.card : ℝ) := by positivity
    have h1 := (abs_le.mp (show |((univ.filter fun s : K × Fin 2 =>
      H.Adj (pK s) v ∧ v ∈ A s.1).card : ℝ) - p * μ * (2 * K.card : ℝ)| ≤
      ε' * (p * μ * (2 * K.card : ℝ)) by linarith only [hslot, hBpos])).1
    have hlo : (99 / 100 : ℝ) * (μ * p * (2 * K.card : ℝ)) ≤
        ((univ.filter fun s : K × Fin 2 => H.Adj (pK s) v ∧ v ∈ A s.1).card : ℝ) := by
      rw [mul_comm μ p]
      nlinarith only [h1, hε'_hun, hpmK]
    have ht_small : t ≤ (1 / 100 : ℝ) * (μ * p / 2) * (2 * K.card : ℝ) := by
      have hmp : μ * p ≤ 1 := by nlinarith only [hp0, hp_half, hμ, hμ1]
      have hmp0 : 0 ≤ μ * p := by positivity
      have hsq : (μ * p) ^ 2 ≤ μ * p := by nlinarith only [hmp, hmp0]
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hstep1 : (μ * p) ^ 2 * (n : ℝ) ≤ (μ * p) * (2 * K.card : ℝ) := by
        nlinarith only [hsq, hn_le_2K, hmp0, hn0]
      have hstep2 : (μ * p) * (2 * K.card : ℝ) / 400 ≤
          (1 / 100 : ℝ) * (μ * p / 2) * (2 * K.card : ℝ) := by
        have h2K0 : (0 : ℝ) ≤ (2 * K.card : ℝ) := by positivity
        have hmul0 : 0 ≤ (μ * p) * (2 * K.card : ℝ) := mul_nonneg hmp0 h2K0
        have heq : (1 / 100 : ℝ) * (μ * p / 2) * (2 * K.card : ℝ) =
            (μ * p) * (2 * K.card : ℝ) / 200 := by ring
        rw [heq]
        linarith only [hmul0]
      linarith only [ht_up, hstep1, hstep2]
    simp only [Fintype.card_coe]
    dsimp only [α]
    rw [← hrew, ← hund] at hconc
    have hdiv2 : (99 / 100 : ℝ) * (μ * p * (2 * K.card : ℝ)) / 2 =
        (99 / 100 : ℝ) * (μ * p / 2) * (2 * K.card : ℝ) := by ring
    linarith only [hconc, hlo, ht_small, hdiv2]
  · intro x y hxy
    have hrew := weighted_sum_slots_two H D hDcover pK (fun k : K => A k.1) x y
    have hund := weighted_sum_slots_two_undir H pK (fun k : K => A k.1) x y
    have hconc := (abs_lt.mp (hDw₂ x y hxy)).2
    have hslot := hKslot {x, y} (by rw [Finset.card_pair hxy]; omega) (by rw [Finset.card_pair hxy])
    rw [Finset.card_pair hxy, filter_card_eq_card
      (s := univ.filter fun s : K × Fin 2 =>
        H.Adj (pK s) x ∧ H.Adj (pK s) y ∧ x ∈ A s.1 ∧ y ∈ A s.1)
      (fun s => by
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton,
          forall_eq_or_imp, forall_eq]; tauto)] at hslot
    have hpmK : 0 ≤ (p * μ) ^ 2 * (2 * K.card : ℝ) := by positivity
    have h1 := (abs_le.mp (show |((univ.filter fun s : K × Fin 2 =>
        H.Adj (pK s) x ∧ H.Adj (pK s) y ∧ x ∈ A s.1 ∧ y ∈ A s.1).card : ℝ) -
        (p * μ) ^ 2 * (2 * K.card : ℝ)| ≤ ε' * ((p * μ) ^ 2 * (2 * K.card : ℝ)) by
      linarith only [hslot, hBpos])).2
    have hhi : ((univ.filter fun s : K × Fin 2 =>
        H.Adj (pK s) x ∧ H.Adj (pK s) y ∧ x ∈ A s.1 ∧ y ∈ A s.1).card : ℝ) ≤
        (101 / 100 : ℝ) * ((μ * p) ^ 2 * (2 * K.card : ℝ)) := by
      rw [mul_comm μ p]
      nlinarith only [h1, hε'_hun, hpmK]
    have ht_small : t ≤ (1 / 100 : ℝ) * (μ * p / 2) ^ 2 * (2 * K.card : ℝ) := by
      have hmp0 : 0 ≤ (μ * p) ^ 2 := by positivity
      nlinarith only [ht_up, hn_le_2K, hmp0]
    have hpmK' : 0 ≤ (μ * p / 2) ^ 2 * (2 * K.card : ℝ) := by positivity
    have hdiv4 : (101 / 100 : ℝ) * ((μ * p) ^ 2 * (2 * K.card : ℝ)) / 4 =
        (101 / 100 : ℝ) * (μ * p / 2) ^ 2 * (2 * K.card : ℝ) := by ring
    have hrhs : (11 / 10 : ℝ) * ((98 / 100 : ℝ) * (μ * p / 2)) ^ 2 * (2 * K.card : ℝ) =
        (11 / 10 * (98 / 100) ^ 2 : ℝ) * (μ * p / 2) ^ 2 * (2 * K.card : ℝ) := by ring
    simp only [Fintype.card_coe]
    dsimp only [α]
    rw [← hrew, ← hund] at hconc
    rw [hrhs]
    linarith only [hconc, hhi, ht_small, hpmK', hdiv4]
  · intro s₁ s₂ hneK hneP
    have hconc := (abs_lt.mp (hDL (s₁.1, s₂.1) (pK s₁) (pK s₂) hneP)).1
    have hneK' : s₁.1.1 ≠ s₂.1.1 := fun h => hneK (Subtype.ext h)
    have hYsub : ({s₁.1.1, s₂.1.1} : Finset ℕ) ⊆ J ∪ K := by
      intro k hk
      simp only [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact mem_union_right _ s₁.1.2
      · exact mem_union_right _ s₂.1.2
    have hqr := hHqr {pK s₁, pK s₂} {s₁.1.1, s₂.1.1} hYsub
      (by rw [Finset.card_pair hneP]) (by rw [Finset.card_pair hneK'])
    rw [Finset.card_pair hneP, Finset.card_pair hneK', filter_card_eq_card
      (s := H.neighborFinset (pK s₁) ∩ H.neighborFinset (pK s₂) ∩ (A s₁.1.1 ∩ A s₂.1.1))
      (fun z => by
        simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, mem_inter,
          SimpleGraph.mem_neighborFinset])] at hqr
    have hlo : (1 - ε') * p ^ 2 * μ ^ 2 * (n : ℝ) ≤
        ((H.neighborFinset (pK s₁) ∩ H.neighborFinset (pK s₂) ∩ (A s₁.1.1 ∩ A s₂.1.1)).card : ℝ) := by
      have h1 := (abs_le.mp (show |((H.neighborFinset (pK s₁) ∩ H.neighborFinset (pK s₂) ∩
        (A s₁.1.1 ∩ A s₂.1.1)).card : ℝ) - p ^ 2 * μ ^ 2 * (n : ℝ)| ≤
        ε' * (p ^ 2 * μ ^ 2 * (n : ℝ)) by linarith only [hqr, hBpos])).1
      linarith only [h1]
    simp only [Fintype.card_coe]
    have hstrict : ((K.card / M + 2 * Δ + 2 : ℕ) : ℝ) <
        ((D (pK s₁) ∩ D (pK s₂) ∩ (A s₁.1.1 ∩ A s₂.1.1)).card : ℝ) := by
      linarith only [hconc, hlo, hpairMargin]
    exact_mod_cast hstrict

private lemma stage_C_qr_bounds {n m Δ M : ℕ} {J K : Finset ℕ} {μ p ε ε' : ℝ}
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
        μ ^ X.card * (J.card : ℝ)| + 2 * (Δ + 2 * M + 1 : ℕ) ≤
        ε' * (μ ^ X.card * (J.card : ℝ)))
    (hdemqr : ∀ (x : Fin n) (Y : Finset (Fin n)), Y.card ≤ 1 →
      |((∑ k : J, if ∀ y ∈ Y, y ∈ A k.1 then
          ((univ.filter fun i : Fin m => uJ k i = x).card +
           (univ.filter fun i : Fin m => vJ k i = x).card)
        else 0 : ℕ) : ℝ) - μ ^ Y.card * p * (n : ℝ) / 11| + 2 * (Δ + 2 * M + 1 : ℕ) ≤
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
    (∀ (x : Fin n) (Y : Finset (Fin n)), Y.card ≤ 1 →
      |((∑ k : J, if ∀ y ∈ Y, y ∈ A k.1 then
          ((univ.filter fun i : Fin m => uJ k i = x).card +
           (univ.filter fun i : Fin m => vJ k i = x).card)
        else 0 : ℕ) : ℝ) - μ ^ Y.card * p * (n : ℝ) / 11| ≤
        ε * (μ ^ Y.card * p * (n : ℝ) / 11)) ∧
    (∀ x y : Fin n, x ≠ y →
      (∑ k : J, ((univ.filter fun i : Fin m => s(uJ k i, vJ k i) = s(x, y)).card : ℝ)) ≤
        ε * p ^ 2 * (n : ℝ)) := by
  have hBpos : (0 : ℝ) ≤ 2 * (Δ + 2 * M + 1 : ℕ) := by positivity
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
    have h2 : ε' * (μ ^ X.card * (J.card : ℝ)) ≤ ε * (μ ^ X.card * (J.card : ℝ)) :=
      mul_le_mul_of_nonneg_right hε'_le hpos
    linarith only [h1, hBpos, h2]
  · intro x Y hY
    have h1 := hdemqr x Y hY
    have hpos : 0 ≤ μ ^ Y.card * p * (n : ℝ) / 11 := by positivity
    have h2 : ε' * (μ ^ Y.card * p * (n : ℝ) / 11) ≤ ε * (μ ^ Y.card * p * (n : ℝ) / 11) :=
      mul_le_mul_of_nonneg_right hε'_le hpos
    linarith only [h1, hBpos, h2]
  · intro x y hxy
    have h1 := hpairdem x y hxy
    have hpos : 0 ≤ p ^ 2 * (n : ℝ) := by positivity
    nlinarith only [h1, hε'_le, hpos]

end Helpers

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R1_H1_R1.H2 := by
  rintro ⟨μ, hμ, hμ1, packCore⟩ orient parityFix completePaths
  obtain ⟨q, hq, completeAt⟩ := completePaths μ hμ hμ1
  obtain ⟨p, hp, packAt⟩ := packCore (min q (1 / 2)) (lt_min hq (by norm_num))
  have hpq : p ∈ Set.Ioo 0 q := ⟨hp.1, lt_of_lt_of_le hp.2 (min_le_left _ _)⟩
  have hp_half : p < 1 / 2 := lt_of_lt_of_le hp.2 (min_le_right _ _)
  obtain ⟨ε, hε, completeN⟩ := completeAt p hpq
  let ε' : ℝ := min ε (1 / 100)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hε'_hun : ε' ≤ 1 / 100 := min_le_right _ _
  obtain ⟨c, hc, buildN⟩ := packAt ε' hε'_pos
  let α : ℝ := (98 / 100 : ℝ) * (μ * p / 2)
  have hα_pos : 0 < α := by have := hp.1; positivity
  refine ⟨c, hc, ?_⟩
  filter_upwards [buildN, completeN, eventually_ge_atTop (max 1000 (Nat.ceil (10 / α) + 1))]
    with n hbuild hcomp hn
  have hn1000 : 1000 ≤ n := le_trans (le_max_left _ _) hn
  have hnα : (10 / α) ≤ (n : ℝ) := by
    have h1 : Nat.ceil (10 / α) ≤ n := le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hn)
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  intro T J K hT hJ hJcard hJpaths hK hdisj hKcard hKleaves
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
  obtain ⟨m, hm, core, H, A, Δ, M, t, hcore_inj, hcore_disj, hH_free, hA,
    hHedges, hΔ1, hM1, ht0, ht_up, hbudget, hparLoad, hpairMargin,
    hKslot, hHqr, hJAqr, hdemqr, hpairdem⟩ :=
    hbuild T J K bp L P hT hJ hJcard hbp_all hK hdisj hKcard hLP
  dsimp only at hcore_inj hcore_disj hH_free hA hparLoad hKslot hHqr hJAqr hdemqr hpairdem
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
  let pK (s : K × Fin 2) : Fin n := core s.1 (P s.1 s.2)
  let uJ (k : J) (i : Fin m) : Fin n := core k.1 (b k i 0)
  let vJ (k : J) (i : Fin m) : Fin n := core k.1 (b k i 11)
  let AK (k : K) : Finset (Fin n) := A k.1
  let AJ (k : J) : Finset (Fin n) := A k.1
  let dem (x : Fin n) : ℕ :=
    ∑ k : J, ((univ.filter fun i : Fin m => uJ k i = x).card +
      (univ.filter fun i : Fin m => vJ k i = x).card)
  let w₁ (v u : Fin n) : ℝ :=
    ((univ.filter fun s : K × Fin 2 => pK s = u ∧ v ∈ AK s.1).card : ℝ)
  let w₂ (x y u : Fin n) : ℝ :=
    ((univ.filter fun s : K × Fin 2 => pK s = u ∧ x ∈ AK s.1 ∧ y ∈ AK s.1).card : ℝ)
  let Lpair (pair : K × K) : Finset (Fin n) := AK pair.1 ∩ AK pair.2
  have hparLoad' : ∀ u : Fin n, (univ.filter fun s : K × Fin 2 => pK s = u).card ≤ Δ := by
    intro u
    have h1 := hparLoad u
    rw [filter_card_eq_card (s := univ.filter fun s : K × Fin 2 => pK s = u)
      (fun s => by simp only [mem_filter, mem_univ, true_and, pK])] at h1
    exact h1
  have hw₁_bound : ∀ v u, 0 ≤ w₁ v u ∧ w₁ v u ≤ (Δ : ℝ) := by
    intro v u
    dsimp only [w₁]
    refine ⟨Nat.cast_nonneg _, ?_⟩
    exact_mod_cast (Finset.card_le_card (show (univ.filter fun s : K × Fin 2 =>
      pK s = u ∧ v ∈ AK s.1) ⊆ univ.filter fun s : K × Fin 2 => pK s = u from
      fun s hs => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hs).2.1⟩)).trans (hparLoad' u)
  have hw₂_bound : ∀ x y u, 0 ≤ w₂ x y u ∧ w₂ x y u ≤ (Δ : ℝ) := by
    intro x y u
    dsimp only [w₂]
    refine ⟨Nat.cast_nonneg _, ?_⟩
    exact_mod_cast (Finset.card_le_card (show (univ.filter fun s : K × Fin 2 =>
      pK s = u ∧ x ∈ AK s.1 ∧ y ∈ AK s.1) ⊆ univ.filter fun s : K × Fin 2 => pK s = u from
      fun s hs => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hs).2.1⟩)).trans (hparLoad' u)
  have hbudget' : ((n + n ^ 2 + Fintype.card (K × K) * n ^ 2 : ℕ) : ℝ) * 2 *
      Real.exp (-2 * t ^ 2 / ((Δ : ℝ) ^ 2 * (n : ℝ))) < 1 := by
    simpa [Fintype.card_prod, Fintype.card_coe, sq] using hbudget
  obtain ⟨D, hDasym, hDcover, hDw₁, hDw₂, hDL⟩ :=
    orient n (K × K) H (Δ : ℝ) w₁ w₂ Lpair t (by exact_mod_cast hΔ1) ht0
      hw₁_bound hw₂_bound hbudget'
  let dpar (x : Fin n) : ℕ := (univ.filter fun s : K × Fin 2 => pK s = x).card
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
  have hn_le_2K : (n : ℝ) ≤ (2 * K.card : ℝ) := by
    have : n ≤ 2 * K.card := by omega
    exact_mod_cast this
  have hα10 : 10 ≤ α * (2 * Fintype.card K : ℝ) := by
    have h1 : 10 ≤ α * (n : ℝ) := by rw [mul_comm]; exact (div_le_iff₀ hα_pos).mp hnα
    simp only [Fintype.card_coe]
    nlinarith only [h1, hn_le_2K, hα_pos]
  have hΔroom : 5 * Δ + 2 ≤ 2 * Fintype.card K - n := by
    have hp0 : 0 < p := hp.1
    have hpm : p ^ 2 * μ ^ 2 ≤ 1 / 4 := by
      have h1 : p ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith only [hp0, hp_half]
      have h2 : μ ^ 2 ≤ 1 := by nlinarith only [hμ, hμ1]
      nlinarith only [h1, h2, hp0]
    have h1e : 1 - ε' ≤ 1 := by linarith only [hε'_pos]
    have hup : ((K.card / M + 2 * Δ + 2 : ℕ) : ℝ) ≤ (n : ℝ) / 16 := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hpm0 : 0 ≤ p ^ 2 * μ ^ 2 * (n : ℝ) := by positivity
      nlinarith only [hpairMargin, ht0, h1e, hpm, hn0, hpm0]
    have hnat : 16 * (2 * Δ + 2) ≤ n := by
      have hle : ((2 * Δ + 2 : ℕ) : ℝ) ≤ ((K.card / M + 2 * Δ + 2 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_add_left (2 * Δ + 2) (K.card / M)
      have hreal : ((16 * (2 * Δ + 2) : ℕ) : ℝ) ≤ (n : ℝ) := by
        have hmul : ((16 * (2 * Δ + 2) : ℕ) : ℝ) = 16 * ((2 * Δ + 2 : ℕ) : ℝ) := by
          push_cast; ring
        rw [hmul]
        linarith only [hle, hup]
      exact_mod_cast hreal
    simp only [Fintype.card_coe]
    omega
  have hBpos : (0 : ℝ) ≤ 2 * (Δ + 2 * M + 1 : ℕ) := by positivity
  obtain ⟨hD_B1, hD_B2, hD_B3⟩ :=
    stage_B_orient_bounds H D pK A hμ hμ1 hp.1 hp_half hε'_hun ht_up hKcard hpairMargin
      hDcover hDw₁ hDw₂ hDL
      (fun X hX1 hX2 => by
        have h := hKslot X hX1 hX2
        rw [filter_card_eq_card (s := univ.filter fun s : K × Fin 2 => ∀ x ∈ X, H.Adj (pK s) x ∧ x ∈ A s.1)
          (fun s => by simp only [mem_filter, mem_univ, true_and, pK])] at h
        exact h)
      (fun X Y hYsub hX hY => by
        have h := hHqr X Y hYsub hX hY
        rw [filter_card_eq_card (s := univ.filter fun z => (∀ x ∈ X, H.Adj x z) ∧ ∀ k ∈ Y, z ∈ A k)
          (fun z => by simp only [mem_filter, mem_univ, true_and])] at h
        exact h)
  obtain ⟨w, hw_memD, hw_tree, hw_uniq, hw_odd, hw_load⟩ :=
    parityFix n K D pK AK O α Δ M hDasym
      (by simpa [Fintype.card_coe] using hKcard) hO_even hα_pos hM1
      hα10 hparLoad' hΔroom hD_B1 hD_B2 hD_B3
  let EK : Finset (Sym2 (Fin n)) := univ.image fun s : K × Fin 2 => s(pK s, w s)
  have hEK_sub : EK ⊆ H.edgeFinset := by
    intro e he
    obtain ⟨s, _, rfl⟩ := mem_image.mp he
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact (hDcover (pK s) (w s)).mp (Or.inl (hw_memD s).1)
  obtain ⟨hEK_card, hinc_eq⟩ := inc_card_of_oriented_edges D hDasym pK w
    (fun s => (hw_memD s).1) hw_uniq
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
    have h1' : (inc x).card = (univ.filter fun s : K × Fin 2 => pK s = x).card +
        (univ.filter fun s : K × Fin 2 => w s = x).card := h1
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
  have hJ_memS : ∀ k : J, k.1 ∈ Set.Icc 2 n := by
    intro k; have hk := mem_Icc.mp (hJ k.2); exact ⟨by omega, by omega⟩
  have hbp_core : ∀ (k : J) (i : Fin m), b k i 0 ∈ C k.1 ∧ b k i 11 ∈ C k.1 := by
    intro k i
    constructor
    · refine ⟨fun _ i' j' heq => ?_, fun hK' => False.elim (Finset.disjoint_left.mp hdisj k.2 hK')⟩
      have := (hbp_all k).1 heq
      simp only [Prod.mk.injEq, Fin.ext_iff] at this; omega
    · refine ⟨fun _ i' j' heq => ?_, fun hK' => False.elim (Finset.disjoint_left.mp hdisj k.2 hK')⟩
      have := (hbp_all k).1 heq
      simp only [Prod.mk.injEq, Fin.ext_iff] at this; omega
  have hu_ne_v : ∀ (k : J) (i : Fin m), uJ k i ≠ vJ k i ∧ uJ k i ∉ AJ k ∧ vJ k i ∉ AJ k := by
    intro k i
    have ⟨h0, h11⟩ := hbp_core k i
    refine ⟨?_, hA k.1 (hJ_memS k) _ h0, hA k.1 (hJ_memS k) _ h11⟩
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
  obtain ⟨hR_qr, hJA_est, hdem_est, hpair_est⟩ :=
    stage_C_qr_bounds H R A uJ vJ inc hμ hp.1 hε'_le hinc_le hRfilt
      (fun X Y hYsub hX hY => by
        have h := hHqr X Y hYsub hX hY
        rw [filter_card_eq_card (s := univ.filter fun z => (∀ x ∈ X, H.Adj x z) ∧ ∀ k ∈ Y, z ∈ A k)
          (fun z => by simp only [mem_filter, mem_univ, true_and])] at h
        exact h)
      (fun X hX => by
        have h := hJAqr X hX
        rw [filter_card_eq_card (s := univ.filter fun k : J => ∀ x ∈ X, x ∈ A k.1)
          (fun k => by simp only [mem_filter, mem_univ, true_and])] at h
        exact h)
      (fun x Y hY => by
        have h := hdemqr x Y hY
        rw [Finset.sum_congr (g := fun k : J => if ∀ y ∈ Y, y ∈ A k.1 then
            (univ.filter fun i : Fin m => uJ k i = x).card +
            (univ.filter fun i : Fin m => vJ k i = x).card else 0) rfl fun k _ => by
          by_cases hk : ∀ y ∈ Y, y ∈ A k.1
          · simp only [if_pos hk]
            exact congrArg₂ (· + ·)
              (filter_card_eq_card (s := univ.filter fun i : Fin m => uJ k i = x)
                (fun i => by simp only [mem_filter, mem_univ, true_and, uJ, b]))
              (filter_card_eq_card (s := univ.filter fun i : Fin m => vJ k i = x)
                (fun i => by simp only [mem_filter, mem_univ, true_and, vJ, b]))
          · simp only [if_neg hk]] at h
        exact h)
      (fun x y hxy => by
        have h := hpairdem x y hxy
        refine le_trans (Finset.sum_le_sum fun k _ => ?_) h
        exact_mod_cast (filter_card_eq_card
          (s := univ.filter fun i : Fin m => s(uJ k i, vJ k i) = s(x, y))
          (fun i => by simp only [mem_filter, mem_univ, true_and, uJ, vJ, b])).ge)
  obtain ⟨path, hpath_mem, hpath_inj, hpath_adj, hpath_uniq⟩ :=
    hcomp J m R AJ uJ vJ (by simpa [Fintype.card_coe] using hJcard) hRedges
      hu_ne_v hu_disj hRparity hR_qr hJA_est hdem_est hpair_est
  exact leaf_edge_packing_assembly T J K hdisj bp' L P C core H R A w path
    hbp'_all hLP (fun _ _ _ => Iff.rfl) hcore_inj hcore_disj hH_free hA
    (fun s => ⟨(hDcover (pK s) (w s)).mp (Or.inl (hw_memD s).1), (hw_memD s).2⟩)
    hw_tree hw_uniq
    (fun u v huv =>
      let h := (hR_adj u v).mp huv
      ⟨h.1, fun s heq => h.2 (mem_image.mpr ⟨s, mem_univ _, heq.symm⟩)⟩)
    hpath_mem hpath_inj hpath_adj hpath_uniq

end OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R1_H1_R1_H2_R1
