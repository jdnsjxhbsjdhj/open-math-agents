import OMAReductions.R_Erdos743_erdos_743_variants_almost_linear_degree_R1_H1_R1_H1_R1

-- Credit: @bigdegenenergy

/-!
Four-way decomposition of the undirected almost-perfect core-packing theorem
`R1.H1.R1.H1.R1.H1` (Allen, Bottcher, Clemens, Hladky, Piguet and Taraz,
arXiv:2106.11720 / arXiv:1906.11558, Lemma 18):
- `H1`: Edge-disjoint packing of the near-spanning trees (orders `7n/8 < k <= n`)
  into `K_n`, leaving a `(49/64, eta)`-quasirandom complement graph `H0`.
- `H2`: Edge-disjoint packing of bounded-order weighted trees (orders `<= 7n/8`)
  into a `(49/64, eta)`-quasirandom host graph `H0`, leaving `H = H0 inf (iSup G)^c`
  of density `p` with uniform `delta`-quasirandomness and weight-distribution bounds.
- `H3`: Finite-space independent random subsampling of `A k <= U k` via Hoeffding
  concentration and the union bound.
- `H4`: Deterministic leaf pruning of the leaf-rich family `J` to exact total omitted
  leaf count `floor(p * n^2 / 2)`, preserving tree cores.
The reduction proves the asymptotic orientation-slack and reversal-budget parameter
selection (`t, b, M`), exact edge-budget accounting, core isomorphisms, and full assembly.
-/

namespace OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R1_H1_R1_H1_R1_H1_R1

open Filter Finset SimpleGraph Real
open scoped Classical

/-- Edge-disjoint packing of the near-spanning trees of orders in `(7n/8, n]` into `K_n`,
leaving a `(49/64, eta)`-quasirandom complement graph `H0`. -/
def H1 : Prop :=
  ∀ η > (0 : ℝ), ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
  ∀ T : (k : ℕ) → SimpleGraph (Fin k),
  (∀ k ∈ Finset.Ioc (7 * n / 8) n, (T k).IsTree ∧ ((T k).maxDegree : ℝ) ≤ c * n / Real.log n) →
  ∃ f : (k : Finset.Ioc (7 * n / 8) n) → Fin k.1 ↪ Fin n,
  let G (k : Finset.Ioc (7 * n / 8) n) := (T k.1).map (f k)
  let H₀ := (⨆ k : Finset.Ioc (7 * n / 8) n, G k)ᶜ
  (∀ k l : Finset.Ioc (7 * n / 8) n, k.1 < l.1 → Disjoint (G k).edgeSet (G l).edgeSet) ∧
  (∀ u : Fin n, |(H₀.degree u : ℝ) - (49 / 64 : ℝ) * n| ≤ η * n) ∧
  (∀ u v : Fin n, u ≠ v →
    |((H₀.neighborFinset u ∩ H₀.neighborFinset v).card : ℝ) - (49 / 64 : ℝ) ^ 2 * n| ≤ η * n)

/-- Edge-disjoint packing of bounded-order weighted trees (order at most `7n/8`) into a
`(49/64, eta)`-quasirandom host graph `H0`, leaving `H = H0 inf (iSup G)^c` of density `p`
with uniform `delta`-quasirandomness and weight-distribution estimates. -/
def H2 : Prop :=
  ∀ p : ℝ, 0 < p → p < (1 : ℝ) / 4 →
  ∀ δ > (0 : ℝ), ∃ η > (0 : ℝ), ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
  ∀ (H₀ : SimpleGraph (Fin n)) (r : ℕ) (m : Fin r → ℕ)
    (F : (i : Fin r) → SimpleGraph (Fin (m i))) (ω : (i : Fin r) → Fin (m i) → ℕ),
  (∀ u : Fin n, |(H₀.degree u : ℝ) - (49 / 64 : ℝ) * n| ≤ η * n) →
  (∀ u v : Fin n, u ≠ v →
    |((H₀.neighborFinset u ∩ H₀.neighborFinset v).card : ℝ) - (49 / 64 : ℝ) ^ 2 * n| ≤ η * n) →
  r ≤ n →
  (∀ i : Fin r, 1 ≤ m i ∧ m i ≤ 7 * n / 8) →
  (∀ i : Fin r, (F i).IsTree ∧ ((F i).maxDegree : ℝ) ≤ c * n / Real.log n) →
  (∀ i : Fin r, ∀ v : Fin (m i), (ω i v : ℝ) ≤ c * n / Real.log n) →
  (∑ i : Fin r, (m i - 1)) + ⌊p * (n : ℝ) ^ 2 / 2⌋₊ = H₀.edgeFinset.card →
  (∑ i : Fin r, ∑ v : Fin (m i), ω i v) = ⌊p * (n : ℝ) ^ 2 / 2⌋₊ →
  ∃ f : (i : Fin r) → Fin (m i) ↪ Fin n,
  let G (i : Fin r) := (F i).map (f i)
  let H := H₀ ⊓ (⨆ i : Fin r, G i)ᶜ
  let N (u : Fin n) := H.neighborFinset u
  let U (i : Fin r) := (univ : Finset (Fin n)) \ univ.image (f i)
  let α (i : Fin r) : ℝ := ((U i).card : ℝ) / (n : ℝ)
  let w (u : Fin n) (i : Fin r) : ℕ := ∑ v : Fin (m i), if f i v = u then ω i v else 0
  let a (u : Fin n) : ℕ := ∑ i : Fin r, w u i
  (∀ i : Fin r, G i ≤ H₀) ∧
  (∀ i j : Fin r, i ≠ j → Disjoint (G i).edgeSet (G j).edgeSet) ∧
  (∀ u : Fin n, |(H.degree u : ℝ) - p * n| ≤ δ * n) ∧
  (∀ u : Fin n, |(a u : ℝ) - p * n / 2| ≤ δ * n) ∧
  (∀ u v : Fin n, u ≠ v → |((N u ∩ N v).card : ℝ) - p ^ 2 * n| ≤ δ * n) ∧
  (∀ u : Fin n, ∀ i : Fin r, |((N u ∩ U i).card : ℝ) - α i * p * n| ≤ δ * n) ∧
  (∀ u : Fin n, ∀ i j : Fin r, i ≠ j →
    |((N u ∩ (U i ∩ U j)).card : ℝ) - α i * α j * p * n| ≤ δ * n) ∧
  (∀ u : Fin n, ∀ y ∈ N u,
    |(∑ i : Fin r, if y ∈ U i then (w u i : ℝ) / α i else 0) - p * n / 2| ≤ δ * n) ∧
  (∀ i : Fin r, ∀ y ∈ U i,
    (∑ u : Fin n, if u ∈ N y then (w u i : ℝ) else 0) ≤
      2 * p * (∑ v : Fin (m i), (ω i v : ℝ)) + δ * n)

/-- Finite-space independent random subsampling of `A k <= U k` with probabilities `q k`,
concentrating single/pair set intersections and weighted row sums simultaneously. -/
def H3 : Prop :=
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

/-- Deterministic leaf pruning of a leaf-rich tree family `J` to exact total omitted leaf count
`floor(p * n^2 / 2)`, keeping every induced core a tree and pruning only trees in `J`. -/
def H4 : Prop :=
  ∀ p : ℝ, 0 < p → p ≤ (1 : ℝ) / 100000000 →
  ∀ᶠ n : ℕ in atTop,
  ∀ (T : (k : ℕ) → SimpleGraph (Fin k)) (J : Finset ℕ),
    (∀ k ∈ Set.Icc 2 n, (T k).IsTree) →
    J ⊆ Icc ((n + 3) / 4) (n / 2) →
    J.card = n / 1000 →
    (∀ k ∈ J, n / 1000 ≤ (univ.filter fun x => (T k).degree x = 1).card) →
    let S := Set.Icc 2 n
    ∃ (C : (k : S) → Set (Fin k)) (par : (k : S) → {v : Fin k // v ∉ C k} → C k),
      (∀ k x, (T (k : S)).Adj x.val (par k x).val ∧
        ∀ y, (T (k : S)).Adj x.val y → y = (par k x).val) ∧
      (∀ k, ((T (k : S)).induce (C k)).IsTree) ∧
      (∀ k : S, k.val ∉ J → C k = Set.univ) ∧
      (∀ k : S, (Nat.card {v : Fin k // v ∉ C k} : ℝ) ≤ 600 * p * (n : ℝ)) ∧
      (∑ k : S, Nat.card {v : Fin k // v ∉ C k}) = ⌊p * (n : ℝ) ^ 2 / 2⌋₊

section Helpers

private def embOfEq {α : Type*} {P : α → Type*} {β : Type*} {a b : α}
    (h : a = b) (g : P a ↪ β) : P b ↪ β :=
  h ▸ g

private def iso_map_equiv {α β : Type*} (G : SimpleGraph α) (e : α ≃ β) :
    G ≃g G.map e.toEmbedding :=
  { toEquiv := e
    map_rel_iff' := by
      intro a b
      constructor
      · intro h
        obtain ⟨x, y, hxy, hx, hy⟩ := (SimpleGraph.map_adj _ _ _ _).mp h
        have h1 : x = a := e.injective hx
        have h2 : y = b := e.injective hy
        subst h1; subst h2
        exact hxy
      · intro h
        exact (SimpleGraph.map_adj _ _ _ _).mpr ⟨a, b, h, rfl, rfl⟩ }

private lemma isTree_map_equiv {α β : Type*} {G : SimpleGraph α} (hG : G.IsTree) (e : α ≃ β) :
    (G.map e.toEmbedding).IsTree :=
  (iso_map_equiv G e).isTree_iff.mp hG

private lemma maxDegree_induce_map_le {k m : ℕ} (T : SimpleGraph (Fin k))
    (C : Set (Fin k)) (e : C ≃ Fin m) :
    ((T.induce C).map e.toEmbedding).maxDegree ≤ T.maxDegree := by
  classical
  let G := (T.induce C).map e.toEmbedding
  have hdeg : ∀ v : Fin m, G.degree v ≤ T.maxDegree := by
    intro v
    let c : C := e.symm v
    have hcard : (G.neighborFinset v).card ≤ (T.neighborFinset c.1).card := by
      have hinj : Function.Injective
          (fun x : G.neighborFinset v =>
            (⟨(e.symm x.1).1, by
              rw [SimpleGraph.mem_neighborFinset]
              have hadj : G.Adj v x.1 := (SimpleGraph.mem_neighborFinset _ _ _).mp x.2
              obtain ⟨a, b, hab, ha, hb⟩ := (SimpleGraph.map_adj _ _ _ _).mp hadj
              have ha' : a = c := by
                have := congrArg e.symm ha
                simpa [c] using this
              have hb' : b = e.symm x.1 := by
                have := congrArg e.symm hb
                simpa using this
              rw [← ha', ← hb']
              exact hab⟩ : T.neighborFinset c.1)) := by
        intro x y hxy
        apply Subtype.ext
        apply e.symm.injective
        apply Subtype.ext
        exact Subtype.mk.inj hxy
      exact (Fintype.card_coe _).symm.trans_le
        ((Fintype.card_le_of_injective _ hinj).trans_eq (Fintype.card_coe _))
    rw [← G.card_neighborFinset_eq_degree v]
    exact hcard.trans ((T.card_neighborFinset_eq_degree c.1).le.trans (T.degree_le_maxDegree c.1))
  exact G.maxDegree_le_of_forall_degree_le _ hdeg

private lemma leaf_weight_le_maxDegree {k : ℕ} (T : SimpleGraph (Fin k))
    (C : Set (Fin k)) (par : {v : Fin k // v ∉ C} → C)
    (hpar : ∀ x, T.Adj x.1 (par x).1) (v : C) :
    Nat.card {x : {w : Fin k // w ∉ C} // par x = v} ≤ T.maxDegree := by
  classical
  rw [Nat.card_eq_fintype_card]
  have hcard : Fintype.card {x : {w : Fin k // w ∉ C} // par x = v} ≤
      (T.neighborFinset v.1).card := by
    have hinj : Function.Injective
        (fun x : {x : {w : Fin k // w ∉ C} // par x = v} =>
          (⟨x.1.1, by
            rw [SimpleGraph.mem_neighborFinset]
            have hadj := hpar x.1
            rw [x.2] at hadj
            exact hadj.symm⟩ : T.neighborFinset v.1)) := by
      intro a b hab
      apply Subtype.ext
      apply Subtype.ext
      exact Subtype.mk.inj hab
    exact (Fintype.card_le_of_injective _ hinj).trans_eq (Fintype.card_coe _)
  exact hcard.trans ((T.card_neighborFinset_eq_degree v.1).le.trans (T.degree_le_maxDegree v.1))

private lemma weight_le_maxDegree {n k : ℕ} (T : SimpleGraph (Fin k))
    (C : Set (Fin k)) (par : {v : Fin k // v ∉ C} → C)
    (hpar : ∀ x, T.Adj x.val (par x).val)
    (f : C ↪ Fin n) (u : Fin n) :
    Nat.card {x : {v : Fin k // v ∉ C} // f (par x) = u} ≤ T.maxDegree := by
  classical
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

private lemma sum_omega_eq_omitted {k m : ℕ} (C : Set (Fin k))
    (par : {v : Fin k // v ∉ C} → C) (e : C ≃ Fin m) :
    (∑ v : Fin m, Nat.card {x : {w : Fin k // w ∉ C} // par x = e.symm v}) =
      Nat.card {w : Fin k // w ∉ C} := by
  classical
  simp_rw [Nat.card_eq_fintype_card]
  have h1 : ∀ v : Fin m,
      Fintype.card {x : {w : Fin k // w ∉ C} // par x = e.symm v} =
        ((univ : Finset {w : Fin k // w ∉ C}).filter fun x => e (par x) = v).card := by
    intro v
    rw [← Fintype.card_subtype]
    refine Fintype.card_congr
      { toFun := fun x => ⟨x.1, by rw [x.2]; exact e.apply_symm_apply v⟩
        invFun := fun x => ⟨x.1, (e.symm_apply_eq.mpr x.2.symm).symm⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  simp_rw [h1]
  have hfib := Finset.card_eq_sum_card_fiberwise
    (s := (univ : Finset {w : Fin k // w ∉ C})) (t := (univ : Finset (Fin m)))
    (f := fun x => e (par x)) (fun _ _ => mem_univ _)
  rw [Finset.card_univ] at hfib
  exact hfib.symm

private lemma weight_eq_sum_omega {n k m : ℕ} (C : Set (Fin k))
    (par : {v : Fin k // v ∉ C} → C) (e : C ≃ Fin m) (f : Fin m ↪ Fin n) (u : Fin n) :
    Nat.card {x : {w : Fin k // w ∉ C} // f (e (par x)) = u} =
      ∑ v : Fin m, if f v = u then
        Nat.card {x : {w : Fin k // w ∉ C} // par x = e.symm v} else 0 := by
  classical
  by_cases hmem : ∃ v₀ : Fin m, f v₀ = u
  · obtain ⟨v₀, hv₀⟩ := hmem
    have hsum : (∑ v : Fin m, if f v = u then
        Nat.card {x : {w : Fin k // w ∉ C} // par x = e.symm v} else 0) =
        Nat.card {x : {w : Fin k // w ∉ C} // par x = e.symm v₀} := by
      rw [Finset.sum_eq_single v₀]
      · simp [hv₀]
      · intro v _ hvne
        have : f v ≠ u := fun h => hvne (f.injective (h.trans hv₀.symm))
        simp [this]
      · intro h; exact absurd (mem_univ v₀) h
    rw [hsum, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    refine Fintype.card_congr
      { toFun := fun x => ⟨x.1, by
          have h1 : e (par x.1) = v₀ := f.injective (x.2.trans hv₀.symm)
          rw [← h1]; exact (e.symm_apply_apply _).symm⟩
        invFun := fun x => ⟨x.1, by
          rw [x.2, e.apply_symm_apply, hv₀]⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  · simp only [not_exists] at hmem
    have hsum : (∑ v : Fin m, if f v = u then
        Nat.card {x : {w : Fin k // w ∉ C} // par x = e.symm v} else 0) = 0 := by
      refine Finset.sum_eq_zero fun v _ => ?_
      simp [hmem v]
    rw [hsum, Nat.card_eq_fintype_card]
    exact Fintype.card_eq_zero_iff.mpr ⟨fun x => hmem (e (par x.1)) x.2⟩

private lemma sum_w_eq_omitted {n : ℕ} {S : Set ℕ} [Fintype S]
    (C : (k : S) → Set (Fin k))
    (par : (k : S) → {v : Fin k // v ∉ C k} → C k)
    (f : (k : S) → C k ↪ Fin n) (k : S) :
    (∑ u : Fin n, Nat.card {x : {v : Fin k // v ∉ C k} // f k (par k x) = u}) =
      Nat.card {v : Fin k // v ∉ C k} := by
  classical
  simp_rw [Nat.card_eq_fintype_card]
  have h1 : ∀ u : Fin n,
      Fintype.card {x : {v : Fin k // v ∉ C k} // f k (par k x) = u} =
        ((univ : Finset {v : Fin k // v ∉ C k}).filter fun x => f k (par k x) = u).card := fun u =>
    Fintype.card_subtype _
  simp_rw [h1]
  have := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset {v : Fin k // v ∉ C k}))
    (t := (univ : Finset (Fin n))) (f := fun x => f k (par k x)) (fun _ _ => mem_univ _)
  rw [Finset.card_univ] at this
  exact this.symm

private lemma complement_edgeFinset_card {n : ℕ} (P : SimpleGraph (Fin n)) :
    Pᶜ.edgeFinset.card + P.edgeFinset.card = n.choose 2 := by
  classical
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
  classical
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
  classical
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

private lemma edgeFinset_card_eq_of_eq {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)} (h : G₁ = G₂)
    [Fintype G₁.edgeSet] [Fintype G₂.edgeSet] :
    G₁.edgeFinset.card = G₂.edgeFinset.card := by
  subst h; congr 1; ext e; simp

private lemma alpha_ge_eighth {n m : ℕ} (hn : 0 < n) (hm : m ≤ 7 * n / 8)
    (f : Fin m ↪ Fin n) :
    (1 : ℝ) / 8 ≤ ((((univ : Finset (Fin n)) \ univ.image f).card : ℝ) / (n : ℝ)) := by
  classical
  have himg : (univ.image f).card = m := by
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]
  have hsdiff : ((univ : Finset (Fin n)) \ univ.image f).card = n - m := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, himg]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [div_le_div_iff₀ (by positivity) hn_pos]
  exact_mod_cast (by omega : 1 * n ≤ ((univ : Finset (Fin n)) \ univ.image f).card * 8)

private lemma alpha_ge_eighth_set {n k : ℕ} (hn : 0 < n) (hk : k ≤ 7 * n / 8)
    (C : Set (Fin k)) (f : C ↪ Fin n) :
    (1 : ℝ) / 8 ≤ ((((univ : Finset (Fin n)) \ univ.image f).card : ℝ) / (n : ℝ)) := by
  classical
  have himg : (univ.image f).card = Fintype.card C := by
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ]
  have hCle : Fintype.card C ≤ k := by
    simpa [Fintype.card_fin] using Fintype.card_subtype_le (fun v : Fin k => v ∈ C)
  have hsdiff : ((univ : Finset (Fin n)) \ univ.image f).card = n - (univ.image f).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [div_le_div_iff₀ (by positivity) hn_pos]
  exact_mod_cast (by omega : 1 * n ≤ ((univ : Finset (Fin n)) \ univ.image f).card * 8)

private lemma pos_weight_implies_mem_J {n : ℕ} {J : Finset ℕ} {k : Set.Icc 2 n}
    (C : (j : Set.Icc 2 n) → Set (Fin j))
    (par : (j : Set.Icc 2 n) → {v : Fin j // v ∉ C j} → C j)
    (f : (j : Set.Icc 2 n) → C j ↪ Fin n)
    (hnotJ : ∀ j : Set.Icc 2 n, j.val ∉ J → C j = Set.univ)
    {u : Fin n} (hpos : 0 < Nat.card {x : {v : Fin k // v ∉ C k} // f k (par k x) = u}) :
    k.val ∈ J := by
  classical
  by_contra hmem
  have hC : C k = Set.univ := hnotJ k hmem
  rw [Nat.card_eq_fintype_card] at hpos
  obtain ⟨⟨⟨v, hv⟩, _⟩⟩ := Fintype.card_pos_iff.mp hpos
  exact hv (hC ▸ Set.mem_univ v)

private lemma omitted_zero_of_eq_univ {k : ℕ} {C : Set (Fin k)} (hC : C = Set.univ) :
    Nat.card {v : Fin k // v ∉ C} = 0 := by
  classical
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_eq_zero_iff.mpr ⟨fun x => x.2 (hC ▸ Set.mem_univ x.1)⟩

private def smallIdx (n : ℕ) (i : Fin (7 * n / 8 - 1)) : Set.Icc 2 n :=
  ⟨i.1 + 2, by omega, by omega⟩

private lemma smallIdx_le (n : ℕ) (i : Fin (7 * n / 8 - 1)) :
    (smallIdx n i).1 ≤ 7 * n / 8 := by
  dsimp only [smallIdx]; omega

private lemma exists_smallIdx {n : ℕ} (k : Set.Icc 2 n) (hk : k.1 ≤ 7 * n / 8) :
    ∃ i : Fin (7 * n / 8 - 1), smallIdx n i = k :=
  ⟨⟨k.1 - 2, by have := k.2.1; omega⟩,
    Subtype.ext (by dsimp only [smallIdx]; have := k.2.1; omega)⟩

private lemma sum_Icc_eq_sum_small {n : ℕ} {M : Type*} [AddCommMonoid M]
    (g : Set.Icc 2 n → M)
    (hzero : ∀ k : Set.Icc 2 n, 7 * n / 8 < k.1 → g k = 0) :
    (∑ k : Set.Icc 2 n, g k) = ∑ i : Fin (7 * n / 8 - 1), g (smallIdx n i) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not (s := (univ : Finset (Set.Icc 2 n)))
    (p := fun k : Set.Icc 2 n => k.1 ≤ 7 * n / 8)]
  have hz : (∑ k ∈ (univ : Finset (Set.Icc 2 n)).filter (fun k : Set.Icc 2 n => ¬ k.1 ≤ 7 * n / 8),
      g k) = 0 :=
    Finset.sum_eq_zero fun k hk => hzero k (Nat.lt_of_not_ge (Finset.mem_filter.mp hk).2)
  rw [hz, add_zero]
  refine Finset.sum_bij (fun k hk => ⟨k.1 - 2, by
    have hle := (Finset.mem_filter.mp hk).2; have hge := k.2.1; omega⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact mem_univ _
  · intro a _ b _ hab
    have ha1 := a.2.1; have hb1 := b.2.1
    have hval : a.1 - 2 = b.1 - 2 := congrArg Fin.val hab
    exact Subtype.ext (by omega)
  · intro i _
    refine ⟨smallIdx n i, Finset.mem_filter.mpr ⟨mem_univ _, smallIdx_le n i⟩, ?_⟩
    ext; dsimp only [smallIdx]; omega
  · intro k hk
    have hle := (Finset.mem_filter.mp hk).2; have hge := k.2.1
    have heq : smallIdx n ⟨k.1 - 2, by omega⟩ = k :=
      Subtype.ext (by dsimp only [smallIdx]; omega)
    rw [heq]

private lemma h0_edge_count {n : ℕ} (hn : 8 ≤ n)
    (T : (k : ℕ) → SimpleGraph (Fin k))
    (f_big : (k : Finset.Ioc (7 * n / 8) n) → Fin k.1 ↪ Fin n)
    (hT_big : ∀ k ∈ Finset.Ioc (7 * n / 8) n, (T k).IsTree)
    (hbig_disj : ∀ k l : Finset.Ioc (7 * n / 8) n, k.1 < l.1 →
      Disjoint ((T k.1).map (f_big k)).edgeSet ((T l.1).map (f_big l)).edgeSet)
    (H₀ : SimpleGraph (Fin n))
    (hH0_eq : H₀ = (⨆ k : Finset.Ioc (7 * n / 8) n, (T k.1).map (f_big k))ᶜ) :
    H₀.edgeFinset.card = ∑ i : Fin (7 * n / 8 - 1), ((smallIdx n i).1 - 1) := by
  classical
  let G_big (k : Finset.Ioc (7 * n / 8) n) : SimpleGraph (Fin n) := (T k.1).map (f_big k)
  have hpw : (Set.univ : Set (Finset.Ioc (7 * n / 8) n)).PairwiseDisjoint
      (fun k => (G_big k).edgeSet) := by
    intro a _ b _ hne
    have hval : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · exact hbig_disj a b hlt
    · exact (hbig_disj b a hgt).symm
  have hcompl := complement_edgeFinset_card (⨆ k : Finset.Ioc (7 * n / 8) n, G_big k)
  have hsup := iSup_edgeFinset_card G_big hpw
  have hbig_sum : (∑ k : Finset.Ioc (7 * n / 8) n, (G_big k).edgeFinset.card) =
      ∑ k ∈ Finset.Ioc (7 * n / 8) n, (k - 1) := by
    have hterm : ∀ k : Finset.Ioc (7 * n / 8) n, (G_big k).edgeFinset.card = k.1 - 1 := by
      intro k
      dsimp only [G_big]
      have hmap := map_emb_edgeFinset_card (T k.1) (f_big k)
      have hcard : ((T k.1).map (f_big k)).edgeFinset.card = (T k.1).edgeFinset.card := by
        convert hmap
      rw [hcard]
      have ht := (hT_big k.1 k.2).card_edgeFinset
      rw [Fintype.card_fin] at ht
      omega
    simp_rw [hterm]
    exact Finset.sum_coe_sort (Finset.Ioc (7 * n / 8) n) (fun k => k - 1)
  have hsmall_sum : (∑ i : Fin (7 * n / 8 - 1), ((smallIdx n i).1 - 1)) =
      ∑ k ∈ Finset.Icc 2 (7 * n / 8), (k - 1) := by
    refine Finset.sum_bij (fun i _ => (smallIdx n i).1) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_Icc.mpr ⟨by dsimp only [smallIdx]; omega, smallIdx_le n i⟩
    · intro a _ b _ hab
      dsimp only [smallIdx] at hab
      exact Fin.ext (by omega)
    · intro k hk
      have hkm := Finset.mem_Icc.mp hk
      exact ⟨⟨k - 2, by omega⟩, mem_univ _, by dsimp only [smallIdx]; omega⟩
    · intro _ _; rfl
  have hpart : (∑ k ∈ Finset.Icc 2 (7 * n / 8), (k - 1)) +
      (∑ k ∈ Finset.Ioc (7 * n / 8) n, (k - 1)) = n.choose 2 := by
    rw [← Finset.sum_union]
    · have hunion : Finset.Icc 2 (7 * n / 8) ∪ Finset.Ioc (7 * n / 8) n = Finset.Icc 2 n := by
        ext k
        simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
        omega
      rw [hunion, Erdos743.sum_Icc_two_sub_one n]
    · rw [Finset.disjoint_left]
      intro k hk1 hk2
      have h1 := (Finset.mem_Icc.mp hk1).2
      have h2 := (Finset.mem_Ioc.mp hk2).1
      omega
  have hH0c : H₀.edgeFinset.card = (⨆ k : Finset.Ioc (7 * n / 8) n, G_big k)ᶜ.edgeFinset.card :=
    edgeFinset_card_eq_of_eq hH0_eq
  have hsup' : (⨆ k : Finset.Ioc (7 * n / 8) n, G_big k).edgeFinset.card =
      ∑ k ∈ Finset.Ioc (7 * n / 8) n, (k - 1) := by
    rw [← hbig_sum]; convert hsup
  omega

private noncomputable def combineEmb {n : ℕ}
    (C : (k : Set.Icc 2 n) → Set (Fin k.1))
    (m_core : Fin (7 * n / 8 - 1) → ℕ)
    (e_core : (i : Fin (7 * n / 8 - 1)) → C (smallIdx n i) ≃ Fin (m_core i))
    (f_big : (k : Finset.Ioc (7 * n / 8) n) → Fin k.1 ↪ Fin n)
    (f_small : (i : Fin (7 * n / 8 - 1)) → Fin (m_core i) ↪ Fin n)
    (k : Set.Icc 2 n) : C k ↪ Fin n :=
  if hk : k.1 ≤ 7 * n / 8 then
    let i : Fin (7 * n / 8 - 1) := ⟨k.1 - 2, by have := k.2.1; omega⟩
    have hi : smallIdx n i = k := Subtype.ext (by dsimp only [smallIdx, i]; have := k.2.1; omega)
    embOfEq (P := fun j : Set.Icc 2 n => C j) hi ((e_core i).toEmbedding.trans (f_small i))
  else
    ⟨fun x => f_big ⟨k.1, Finset.mem_Ioc.mpr ⟨by omega, k.2.2⟩⟩ x.1,
     fun _ _ hxy => Subtype.ext ((f_big _).injective hxy)⟩

private lemma combineEmb_small {n : ℕ}
    (C : (k : Set.Icc 2 n) → Set (Fin k.1))
    (m_core : Fin (7 * n / 8 - 1) → ℕ)
    (e_core : (i : Fin (7 * n / 8 - 1)) → C (smallIdx n i) ≃ Fin (m_core i))
    (f_big : (k : Finset.Ioc (7 * n / 8) n) → Fin k.1 ↪ Fin n)
    (f_small : (i : Fin (7 * n / 8 - 1)) → Fin (m_core i) ↪ Fin n)
    (i : Fin (7 * n / 8 - 1)) :
    combineEmb C m_core e_core f_big f_small (smallIdx n i) =
      (e_core i).toEmbedding.trans (f_small i) := by
  have hk : (smallIdx n i).1 ≤ 7 * n / 8 := smallIdx_le n i
  unfold combineEmb
  rw [dif_pos hk]
  have hfin : (⟨(smallIdx n i).1 - 2, by have := (smallIdx n i).2.1; omega⟩ :
      Fin (7 * n / 8 - 1)) = i := by
    ext; dsimp only [smallIdx]; omega
  generalize_proofs hp1 hp2
  revert hp2
  rw [hfin]
  intro hp2
  rfl

private lemma combineEmb_graph_small {n : ℕ}
    (T : (k : ℕ) → SimpleGraph (Fin k))
    (C : (k : Set.Icc 2 n) → Set (Fin k.1))
    (m_core : Fin (7 * n / 8 - 1) → ℕ)
    (e_core : (i : Fin (7 * n / 8 - 1)) → C (smallIdx n i) ≃ Fin (m_core i))
    (f_big : (k : Finset.Ioc (7 * n / 8) n) → Fin k.1 ↪ Fin n)
    (f_small : (i : Fin (7 * n / 8 - 1)) → Fin (m_core i) ↪ Fin n)
    (i : Fin (7 * n / 8 - 1)) :
    ((T (smallIdx n i).1).induce (C (smallIdx n i))).map
      (combineEmb C m_core e_core f_big f_small (smallIdx n i)) =
      (((T (smallIdx n i).1).induce (C (smallIdx n i))).map (e_core i).toEmbedding).map
        (f_small i) := by
  rw [combineEmb_small, SimpleGraph.map_map]
  rfl

private lemma combineEmb_graph_big {n : ℕ}
    (T : (k : ℕ) → SimpleGraph (Fin k))
    (C : (k : Set.Icc 2 n) → Set (Fin k.1))
    (m_core : Fin (7 * n / 8 - 1) → ℕ)
    (e_core : (i : Fin (7 * n / 8 - 1)) → C (smallIdx n i) ≃ Fin (m_core i))
    (f_big : (k : Finset.Ioc (7 * n / 8) n) → Fin k.1 ↪ Fin n)
    (f_small : (i : Fin (7 * n / 8 - 1)) → Fin (m_core i) ↪ Fin n)
    (hbig_zero : ∀ k : Set.Icc 2 n, 7 * n / 8 < k.1 → Nat.card {v : Fin k.1 // v ∉ C k} = 0)
    (k : Set.Icc 2 n) (hk : 7 * n / 8 < k.1) :
    ((T k.1).induce (C k)).map (combineEmb C m_core e_core f_big f_small k) =
      (T k.1).map (f_big ⟨k.1, Finset.mem_Ioc.mpr ⟨hk, k.2.2⟩⟩) := by
  classical
  have hall : ∀ v : Fin k.1, v ∈ C k := by
    intro v
    by_contra hv
    have hpos : 0 < Nat.card {w : Fin k.1 // w ∉ C k} := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_pos_iff.mpr ⟨⟨v, hv⟩⟩
    exact absurd (hbig_zero k hk) hpos.ne'
  have hnot : ¬ k.1 ≤ 7 * n / 8 := by omega
  ext u v
  unfold combineEmb
  rw [dif_neg hnot]
  simp only [SimpleGraph.map_adj, SimpleGraph.comap_adj]
  constructor
  · rintro ⟨a, b, hab, ha, hb⟩; exact ⟨a.1, b.1, hab, ha, hb⟩
  · rintro ⟨a, b, hab, ha, hb⟩; exact ⟨⟨a, hall a⟩, ⟨b, hall b⟩, hab, ha, hb⟩

private lemma combine_leftover_eq {n : ℕ}
    (G : Set.Icc 2 n → SimpleGraph (Fin n))
    (G_big : Finset.Ioc (7 * n / 8) n → SimpleGraph (Fin n))
    (G_small : Fin (7 * n / 8 - 1) → SimpleGraph (Fin n))
    (H₀ H : SimpleGraph (Fin n))
    (hH0_eq : H₀ = (⨆ k : Finset.Ioc (7 * n / 8) n, G_big k)ᶜ)
    (hH_eq : H = H₀ ⊓ (⨆ i : Fin (7 * n / 8 - 1), G_small i)ᶜ)
    (hGs : ∀ i, G (smallIdx n i) = G_small i)
    (hGb : ∀ (k : Set.Icc 2 n) (hk : 7 * n / 8 < k.1),
      G k = G_big ⟨k.1, Finset.mem_Ioc.mpr ⟨hk, k.2.2⟩⟩) :
    H = (⨆ k : Set.Icc 2 n, G k)ᶜ := by
  ext u v
  rw [hH_eq, hH0_eq]
  simp only [SimpleGraph.inf_adj, SimpleGraph.compl_adj, SimpleGraph.iSup_adj]
  constructor
  · rintro ⟨⟨hne, hnbig⟩, ⟨_, hnsmall⟩⟩
    refine ⟨hne, ?_⟩
    rintro ⟨k, hk⟩
    by_cases hkle : k.1 ≤ 7 * n / 8
    · obtain ⟨i, rfl⟩ := exists_smallIdx k hkle
      exact hnsmall ⟨i, (hGs i) ▸ hk⟩
    · have hgt : 7 * n / 8 < k.1 := by omega
      exact hnbig ⟨⟨k.1, Finset.mem_Ioc.mpr ⟨hgt, k.2.2⟩⟩, (hGb k hgt) ▸ hk⟩
  · rintro ⟨hne, hnall⟩
    refine ⟨⟨hne, ?_⟩, ⟨hne, ?_⟩⟩
    · rintro ⟨k, hk⟩
      have hgt : 7 * n / 8 < k.1 := (Finset.mem_Ioc.mp k.2).1
      have hkS : k.1 ∈ Set.Icc 2 n := ⟨by omega, (Finset.mem_Ioc.mp k.2).2⟩
      have hk' : G ⟨k.1, hkS⟩ = G_big k := hGb ⟨k.1, hkS⟩ hgt
      exact hnall ⟨⟨k.1, hkS⟩, hk'.symm ▸ hk⟩
    · rintro ⟨i, hi⟩
      exact hnall ⟨smallIdx n i, (hGs i).symm ▸ hi⟩

private lemma combine_disjoint {n : ℕ}
    (G : Set.Icc 2 n → SimpleGraph (Fin n))
    (G_big : Finset.Ioc (7 * n / 8) n → SimpleGraph (Fin n))
    (G_small : Fin (7 * n / 8 - 1) → SimpleGraph (Fin n))
    (H₀ : SimpleGraph (Fin n))
    (hH0_eq : H₀ = (⨆ k : Finset.Ioc (7 * n / 8) n, G_big k)ᶜ)
    (hGs : ∀ i, G (smallIdx n i) = G_small i)
    (hGb : ∀ (k : Set.Icc 2 n) (hk : 7 * n / 8 < k.1),
      G k = G_big ⟨k.1, Finset.mem_Ioc.mpr ⟨hk, k.2.2⟩⟩)
    (hbig_disj : ∀ k l : Finset.Ioc (7 * n / 8) n, k.1 < l.1 →
      Disjoint (G_big k).edgeSet (G_big l).edgeSet)
    (hsmall_sub : ∀ i, G_small i ≤ H₀)
    (hsmall_disj : ∀ i j, i ≠ j → Disjoint (G_small i).edgeSet (G_small j).edgeSet) :
    ∀ k l : Set.Icc 2 n, k.1 < l.1 → Disjoint (G k).edgeSet (G l).edgeSet := by
  intro k l hkl
  by_cases hkle : k.1 ≤ 7 * n / 8
  · obtain ⟨i, rfl⟩ := exists_smallIdx k hkle
    by_cases hlle : l.1 ≤ 7 * n / 8
    · obtain ⟨j, rfl⟩ := exists_smallIdx l hlle
      have hij : i ≠ j := fun h => ne_of_lt hkl (by rw [h])
      rw [hGs i, hGs j]
      exact hsmall_disj i j hij
    · have hgt : 7 * n / 8 < l.1 := by omega
      rw [hGs i, hGb l hgt, Set.disjoint_left]
      intro e he1 he2
      induction e using Sym2.ind with
      | _ u v =>
        have hadj1 : H₀.Adj u v := hsmall_sub i he1
        rw [hH0_eq] at hadj1
        exact ((SimpleGraph.compl_adj _ _ _).mp hadj1).2
          (SimpleGraph.iSup_adj.mpr ⟨⟨l.1, Finset.mem_Ioc.mpr ⟨hgt, l.2.2⟩⟩, he2⟩)
  · have hkgt : 7 * n / 8 < k.1 := by omega
    have hlgt : 7 * n / 8 < l.1 := by omega
    rw [hGb k hkgt, hGb l hlgt]
    exact hbig_disj ⟨k.1, Finset.mem_Ioc.mpr ⟨hkgt, k.2.2⟩⟩
      ⟨l.1, Finset.mem_Ioc.mpr ⟨hlgt, l.2.2⟩⟩ hkl

private lemma leftover_edge_budget {n : ℕ}
    (T : (k : ℕ) → SimpleGraph (Fin k))
    (C : (k : Set.Icc 2 n) → Set (Fin k))
    (par : (k : Set.Icc 2 n) → {v : Fin k // v ∉ C k} → C k)
    (f : (k : Set.Icc 2 n) → C k ↪ Fin n)
    (H : SimpleGraph (Fin n))
    (hCtree : ∀ k : Set.Icc 2 n, ((T k).induce (C k)).IsTree)
    (hdisj : ∀ k l : Set.Icc 2 n, k.val < l.val →
      Disjoint (((T k).induce (C k)).map (f k)).edgeSet
               (((T l).induce (C l)).map (f l)).edgeSet)
    (hHeq : H = (⨆ k : Set.Icc 2 n, ((T k).induce (C k)).map (f k))ᶜ) :
    H.edgeFinset.card =
      ∑ u : Fin n, ∑ k : Set.Icc 2 n, Nat.card {x : {v : Fin k // v ∉ C k} // f k (par k x) = u} := by
  classical
  let S := Set.Icc 2 n
  let G (k : S) := ((T k).induce (C k)).map (f k)
  have hpw : (Set.univ : Set S).PairwiseDisjoint (fun k => (G k).edgeSet) := by
    intro a _ b _ hab
    have hne : a.val ≠ b.val := fun h => hab (Subtype.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hdisj a b hlt
    · exact (hdisj b a hgt).symm
  have hcompl := complement_edgeFinset_card (⨆ k : S, G k)
  have hsup := iSup_edgeFinset_card G hpw
  have hHcard : H.edgeFinset.card = (⨆ k : S, G k)ᶜ.edgeFinset.card :=
    edgeFinset_card_eq_of_eq hHeq
  have hGcard : ∀ k : S, (G k).edgeFinset.card + Nat.card {v : Fin k // v ∉ C k} = k.val - 1 := by
    intro k
    have hmap : (G k).edgeFinset.card = ((T k).induce (C k)).edgeFinset.card := by
      convert map_emb_edgeFinset_card ((T k).induce (C k)) (f k)
    have htr := (hCtree k).card_edgeFinset
    have hne : 0 < Fintype.card (C k) := Fintype.card_pos_iff.mpr (hCtree k).connected.nonempty
    have hpart : Fintype.card (C k) + Fintype.card {v : Fin k // v ∉ C k} = k.val := by
      have h1 := Fintype.card_subtype_compl (fun v : Fin k => v ∈ C k)
      have h2 := Fintype.card_subtype_le (fun v : Fin k => v ∈ C k)
      have hceq : Fintype.card {v : Fin k // v ∈ C k} = Fintype.card (C k) :=
        Fintype.card_congr (Equiv.refl _)
      rw [Fintype.card_fin, hceq] at h1 h2
      omega
    rw [hmap, Nat.card_eq_fintype_card]
    omega
  have hsum_G : (∑ k : S, (G k).edgeFinset.card) +
      (∑ k : S, Nat.card {v : Fin k // v ∉ C k}) = n.choose 2 := by
    rw [← Finset.sum_add_distrib]
    have h1 : (∑ k : S, ((G k).edgeFinset.card + Nat.card {v : Fin k // v ∉ C k})) =
        ∑ k : S, (k.val - 1) := Finset.sum_congr rfl fun k _ => hGcard k
    rw [h1]
    have h2 : (∑ k : S, (k.val - 1)) = ∑ k ∈ Finset.Icc 2 n, (k - 1) := by
      let e : S ≃ Finset.Icc 2 n :=
        { toFun := fun k => ⟨k.val, Finset.mem_Icc.mpr k.property⟩
          invFun := fun k => ⟨k.val, Finset.mem_Icc.mp k.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Finset.sum_coe_sort (Finset.Icc 2 n) (fun k => k - 1)]
      exact Equiv.sum_comp e (fun k : Finset.Icc 2 n => k.val - 1)
    rw [h2, Erdos743.sum_Icc_two_sub_one n]
  have hswap : (∑ u : Fin n, ∑ k : S, Nat.card {x : {v : Fin k // v ∉ C k} // f k (par k x) = u}) =
      ∑ k : S, Nat.card {v : Fin k // v ∉ C k} := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => sum_w_eq_omitted C par f k
  have hsup' : (⨆ k : S, G k).edgeFinset.card = ∑ k : S, (G k).edgeFinset.card := by
    convert hsup
  have hEq : H.edgeFinset.card = ∑ k : S, Nat.card {v : Fin k // v ∉ C k} := by omega
  exact hEq.trans hswap.symm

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

private lemma log_bound_eventually_five (β : ℝ) (hβ : 0 < β) :
    ∀ᶠ n : ℕ in atTop, 5 * Real.log (n : ℝ) ≤ β * (n : ℝ) := by
  let γ : ℝ := β / 10
  have hγ : 0 < γ := by positivity
  let N : ℕ := max 2 ⌈max 0 (-10 * Real.log γ / β)⌉₊
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h1 : Real.log (γ * (n : ℝ)) ≤ γ * (n : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (mul_pos hγ hn_pos)
  rw [Real.log_mul hγ.ne' hn_pos.ne'] at h1
  have hN2 : (⌈max 0 (-10 * Real.log γ / β)⌉₊ : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (le_max_right _ _).trans hn
  have h2 : -10 * Real.log γ / β ≤ (n : ℝ) :=
    (le_max_right 0 _).trans ((Nat.le_ceil _).trans hN2)
  have h3 : -10 * Real.log γ ≤ β * (n : ℝ) := by
    have := (div_le_iff₀ hβ).mp h2
    linarith
  dsimp only [γ] at h1
  linarith

private lemma param_selection_eventually (μ p : ℝ) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hp0 : 0 < p) (hp2 : p < 1 / 2) :
    let ε : ℝ := p ^ 5 * μ ^ 2 / 10000
    ∀ᶠ n : ℕ in atTop,
      ∃ (b M : ℕ) (t : ℝ),
        0 < M ∧ 0 ≤ t ∧
        ((n * (1 + n + n * n) + n * n : ℕ) : ℝ) * 2 * exp (-t ^ 2 / ((n : ℝ) / 2)) < 1 ∧
        ε * (n : ℝ) + t ≤ (b : ℝ) ∧
        ((2 * (b + 2 * M) + n * b / M : ℕ) : ℝ) + t < p ^ 2 * (n : ℝ) / 8 ∧
        t + ((b + 2 * M : ℕ) : ℝ) ≤ p * (μ ^ 2 * (p * (n : ℝ) / 2)) / 2 := by
  intro ε
  have hε : 0 < ε := by dsimp [ε]; positivity
  rw [Filter.eventually_atTop]
  let N : ℕ := max 10 (max ⌈2 / ε⌉₊ (max ⌈200 / (p ^ 2 * μ ^ 2)⌉₊ ⌈32 / ε ^ 4⌉₊))
  refine ⟨N, fun n hn => ?_⟩
  have hn10 : 10 ≤ n := (le_max_left _ _).trans hn
  have hnr : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hεn : 2 ≤ ε * (n : ℝ) := by
    have h1 : ⌈2 / ε⌉₊ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
    have h2 : 2 / ε ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h1)
    simpa [mul_comm] using (div_le_iff₀ hε).mp h2
  have hpμn : 200 ≤ p ^ 2 * μ ^ 2 * (n : ℝ) := by
    have h1 : ⌈200 / (p ^ 2 * μ ^ 2)⌉₊ ≤ n :=
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hn
    have h2 : 200 / (p ^ 2 * μ ^ 2) ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h1)
    simpa [mul_comm] using (div_le_iff₀ (by positivity : 0 < p ^ 2 * μ ^ 2)).mp h2
  have hε4n : 32 ≤ ε ^ 4 * (n : ℝ) := by
    have h1 : ⌈32 / ε ^ 4⌉₊ ≤ n :=
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hn
    have h2 : 32 / ε ^ 4 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h1)
    simpa [mul_comm] using (div_le_iff₀ (by positivity : 0 < ε ^ 4)).mp h2
  let t : ℝ := Real.sqrt (2 * (n : ℝ) * Real.log ((n : ℝ) + 2))
  let b : ℕ := ⌈2 * ε * (n : ℝ)⌉₊
  let M : ℕ := ⌊p ^ 2 * μ ^ 2 * (n : ℝ) / 100⌋₊
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hlog_pos : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
  have ht_sq : t ^ 2 = 2 * (n : ℝ) * Real.log ((n : ℝ) + 2) :=
    Real.sq_sqrt (by positivity)
  have hlog_le : Real.log ((n : ℝ) + 2) ≤ 2 * Real.sqrt ((n : ℝ) + 2) := by
    have hpos : 0 < Real.sqrt ((n : ℝ) + 2) := Real.sqrt_pos.mpr (by linarith)
    have hsq : Real.sqrt ((n : ℝ) + 2) ^ 2 = (n : ℝ) + 2 := Real.sq_sqrt (by linarith)
    have h1 : Real.log ((n : ℝ) + 2) = 2 * Real.log (Real.sqrt ((n : ℝ) + 2)) := by
      rw [← hsq, Real.log_pow]
      norm_num
    have h2 : Real.log (Real.sqrt ((n : ℝ) + 2)) ≤ Real.sqrt ((n : ℝ) + 2) - 1 :=
      Real.log_le_sub_one_of_pos hpos
    linarith
  have ht_le : t ≤ ε * (n : ℝ) := by
    have hsq1 : (4 * Real.sqrt ((n : ℝ) + 2)) ^ 2 ≤ (ε ^ 2 * (n : ℝ)) ^ 2 := by
      have hsq : Real.sqrt ((n : ℝ) + 2) ^ 2 = (n : ℝ) + 2 := Real.sq_sqrt (by linarith)
      have h16 : (4 * Real.sqrt ((n : ℝ) + 2)) ^ 2 = 16 * ((n : ℝ) + 2) := by
        calc
          (4 * Real.sqrt ((n : ℝ) + 2)) ^ 2 = 16 * Real.sqrt ((n : ℝ) + 2) ^ 2 := by ring
          _ = 16 * ((n : ℝ) + 2) := by rw [hsq]
      rw [h16]
      have h32 : 16 * ((n : ℝ) + 2) ≤ 32 * (n : ℝ) := by linarith
      have h32' : 32 * (n : ℝ) ≤ (ε ^ 4 * (n : ℝ)) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hε4n hn_pos.le
      linarith only [h32, h32', show (ε ^ 4 * (n : ℝ)) * (n : ℝ) = (ε ^ 2 * (n : ℝ)) ^ 2 by ring]
    have h4 : 4 * Real.sqrt ((n : ℝ) + 2) ≤ ε ^ 2 * (n : ℝ) := by
      have hpos2 : 0 ≤ ε ^ 2 * (n : ℝ) := by positivity
      nlinarith only [hsq1, hpos2, Real.sqrt_nonneg ((n : ℝ) + 2)]
    have ht2 : t ^ 2 ≤ (ε * (n : ℝ)) ^ 2 := by
      calc
        t ^ 2 = 2 * (n : ℝ) * Real.log ((n : ℝ) + 2) := ht_sq
        _ ≤ 2 * (n : ℝ) * (2 * Real.sqrt ((n : ℝ) + 2)) :=
            mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ = (n : ℝ) * (4 * Real.sqrt ((n : ℝ) + 2)) := by ring
        _ ≤ (n : ℝ) * (ε ^ 2 * (n : ℝ)) := mul_le_mul_of_nonneg_left h4 hn_pos.le
        _ = (ε * (n : ℝ)) ^ 2 := by ring
    have hεn0 : 0 ≤ ε * (n : ℝ) := by positivity
    nlinarith only [ht2, ht0, hεn0]
  have hM_le : (M : ℝ) ≤ p ^ 2 * μ ^ 2 * (n : ℝ) / 100 :=
    Nat.floor_le (by positivity)
  have hM_ge : p ^ 2 * μ ^ 2 * (n : ℝ) / 200 ≤ (M : ℝ) := by
    have hlt := Nat.lt_floor_add_one (p ^ 2 * μ ^ 2 * (n : ℝ) / 100)
    linarith
  have hM_pos_r : (0 : ℝ) < (M : ℝ) := by
    have : (0 : ℝ) < p ^ 2 * μ ^ 2 * (n : ℝ) / 200 := by positivity
    linarith
  have hM_pos : 0 < M := by exact_mod_cast hM_pos_r
  have hb_ge : 2 * ε * (n : ℝ) ≤ (b : ℝ) := Nat.le_ceil _
  have hb_le : (b : ℝ) ≤ 3 * ε * (n : ℝ) := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ 2 * ε * (n : ℝ) by positivity)
    linarith
  have hp_le1 : p ≤ 1 := by linarith
  have hμ2 : μ ^ 2 ≤ 1 := by nlinarith only [hμ, hμ1]
  have hp3_le1 : p ^ 3 ≤ 1 := by nlinarith [sq_nonneg p]
  have hε_le_p4 : ε ≤ p ^ 4 * μ ^ 2 / 10000 := by
    dsimp only [ε]
    have : p ^ 5 * μ ^ 2 ≤ p ^ 4 * μ ^ 2 := by
      have h1 : p ^ 5 ≤ p ^ 4 := by nlinarith [pow_nonneg hp0.le 4]
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg μ)
    linarith
  have hε_le_p2mu2 : ε ≤ p ^ 2 * μ ^ 2 / 10000 := by
    dsimp only [ε]
    have h1 : p ^ 5 ≤ p ^ 2 := by
      have : p ^ 5 = p ^ 2 * p ^ 3 := by ring
      nlinarith [sq_nonneg p]
    have h2 : p ^ 5 * μ ^ 2 ≤ p ^ 2 * μ ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg μ)
    linarith
  have hε_le_p2 : ε ≤ p ^ 2 / 10000 := by
    have h1 : p ^ 2 * μ ^ 2 ≤ p ^ 2 := by nlinarith [sq_nonneg p]
    linarith
  refine ⟨b, M, t, hM_pos, ht0, ?_, ?_, ?_, ?_⟩
  · have hexp_eq : exp (-t ^ 2 / ((n : ℝ) / 2)) = (((n : ℝ) + 2) ^ 4)⁻¹ := by
      have harg : -t ^ 2 / ((n : ℝ) / 2) = -(4 * Real.log ((n : ℝ) + 2)) := by
        rw [ht_sq]
        field_simp [hn_pos.ne']
        ring
      rw [harg, Real.exp_neg]
      congr 1
      have h4 : 4 * Real.log ((n : ℝ) + 2) = (4 : ℕ) * Real.log ((n : ℝ) + 2) := by norm_num
      rw [h4, Real.exp_nat_mul, Real.exp_log (by linarith)]
    rw [hexp_eq]
    have hpow_pos : (0 : ℝ) < ((n : ℝ) + 2) ^ 4 := by positivity
    rw [← div_eq_mul_inv, div_lt_one hpow_pos]
    push_cast
    have hdiff : ((n : ℝ) + 2) ^ 4 -
        ((n : ℝ) * (1 + (n : ℝ) + (n : ℝ) * (n : ℝ)) + (n : ℝ) * (n : ℝ)) * 2 =
        (n : ℝ) ^ 4 + 6 * (n : ℝ) ^ 3 + 20 * (n : ℝ) ^ 2 + 30 * (n : ℝ) + 16 := by ring
    have hpos_poly : (0 : ℝ) < (n : ℝ) ^ 4 + 6 * (n : ℝ) ^ 3 + 20 * (n : ℝ) ^ 2 + 30 * (n : ℝ) + 16 := by
      positivity
    linarith only [hdiff, hpos_poly]
  · linarith only [hb_ge, ht_le]
  · have hdiv_le : ((n * b / M : ℕ) : ℝ) ≤ 6 * p ^ 2 * (n : ℝ) / 100 := by
      have h1 : ((n * b / M : ℕ) : ℝ) ≤ ((n * b : ℕ) : ℝ) / (M : ℝ) := Nat.cast_div_le
      refine h1.trans ?_
      rw [div_le_iff₀ hM_pos_r]
      push_cast
      have hnb : (n : ℝ) * (b : ℝ) ≤ 3 * (p ^ 4 * μ ^ 2 / 10000) * (n : ℝ) ^ 2 := by
        have hnb1 : (n : ℝ) * (b : ℝ) ≤ 3 * ε * (n : ℝ) ^ 2 := by
          have := mul_le_mul_of_nonneg_left hb_le hn_pos.le
          linarith only [this, show (n : ℝ) * (3 * ε * (n : ℝ)) = 3 * ε * (n : ℝ) ^ 2 by ring]
        have hnb2 : 3 * ε * (n : ℝ) ^ 2 ≤ 3 * (p ^ 4 * μ ^ 2 / 10000) * (n : ℝ) ^ 2 := by
          have := mul_le_mul_of_nonneg_right hε_le_p4 (sq_nonneg (n : ℝ))
          linarith
        linarith
      have hrhs : (6 * p ^ 2 * (n : ℝ) / 100) * (p ^ 2 * μ ^ 2 * (n : ℝ) / 200) ≤
          (6 * p ^ 2 * (n : ℝ) / 100) * (M : ℝ) :=
        mul_le_mul_of_nonneg_left hM_ge (by positivity)
      have heq : (6 * p ^ 2 * (n : ℝ) / 100) * (p ^ 2 * μ ^ 2 * (n : ℝ) / 200) =
          3 * (p ^ 4 * μ ^ 2 / 10000) * (n : ℝ) ^ 2 := by ring
      linarith only [hnb, hrhs, heq]
    have hcast : ((2 * (b + 2 * M) + n * b / M : ℕ) : ℝ) =
        2 * (b : ℝ) + 4 * (M : ℝ) + ((n * b / M : ℕ) : ℝ) := by
      push_cast; ring
    rw [hcast]
    have hεn_le : ε * (n : ℝ) ≤ (p ^ 2 / 10000) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hε_le_p2 hn_pos.le
    have hM_le' : (M : ℝ) ≤ p ^ 2 * (n : ℝ) / 100 := by
      have h1 : p ^ 2 * μ ^ 2 * (n : ℝ) ≤ p ^ 2 * (n : ℝ) := by
        have := mul_le_mul_of_nonneg_left hμ2 (by positivity : 0 ≤ p ^ 2 * (n : ℝ))
        linarith only [this, show p ^ 2 * (n : ℝ) * μ ^ 2 = p ^ 2 * μ ^ 2 * (n : ℝ) by ring]
      linarith only [hM_le, h1]
    have hp2n_pos : 0 < p ^ 2 * (n : ℝ) := by positivity
    linarith only [hb_le, ht_le, hdiv_le, hεn_le, hM_le', hp2n_pos]
  · have hcast : ((b + 2 * M : ℕ) : ℝ) = (b : ℝ) + 2 * (M : ℝ) := by push_cast; ring
    rw [hcast]
    have hεn_le : ε * (n : ℝ) ≤ (p ^ 2 * μ ^ 2 / 10000) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hε_le_p2mu2 hn_pos.le
    have hrhs : p * (μ ^ 2 * (p * (n : ℝ) / 2)) / 2 = p ^ 2 * μ ^ 2 * (n : ℝ) / 4 := by ring
    have hpos : 0 ≤ p ^ 2 * μ ^ 2 * (n : ℝ) := by positivity
    linarith only [hb_le, ht_le, hM_le, hεn_le, hrhs, hpos]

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

private lemma delta_le_bounds {p μ : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) :
    let δ := (p ^ 5 * μ ^ 2 / 10000) / 2
    δ ≤ p ^ 2 / 512 ∧ δ ≤ p ^ 2 / 64 ∧ δ ≤ p ^ 2 / 4 ∧ δ ≤ p ^ 2 / 2 ∧ δ ≤ p ^ 2 ∧ δ ≤ p ^ 2 / μ := by
  intro δ
  have hp2 : 0 ≤ p ^ 2 := sq_nonneg p
  have hp3 : p ^ 3 ≤ 1 := by nlinarith
  have hμ2 : μ ^ 2 ≤ 1 := by nlinarith
  have hμ3 : μ ^ 3 ≤ 1 := by nlinarith
  have hp5 : p ^ 5 ≤ p ^ 2 := by
    have : p ^ 5 = p ^ 2 * p ^ 3 := by ring
    nlinarith
  have h52 : p ^ 5 * μ ^ 2 ≤ p ^ 2 := by
    have h1 : p ^ 5 * μ ^ 2 ≤ p ^ 5 * 1 := mul_le_mul_of_nonneg_left hμ2 (by positivity)
    linarith
  have h53 : p ^ 5 * μ ^ 3 ≤ p ^ 2 := by
    have h1 : p ^ 5 * μ ^ 3 ≤ p ^ 5 * 1 := mul_le_mul_of_nonneg_left hμ3 (by positivity)
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [δ]; linarith
  · dsimp only [δ]; linarith
  · dsimp only [δ]; linarith
  · dsimp only [δ]; linarith
  · dsimp only [δ]; linarith
  · rw [le_div_iff₀ hμ0]
    dsimp only [δ]
    have hmul : p ^ 5 * μ ^ 2 / 10000 / 2 * μ = p ^ 5 * μ ^ 3 / 20000 := by ring
    linarith

private lemma single_inter_bound {x α p δ n : ℝ}
    (hp : 0 < p) (hn : 0 ≤ n) (hα : (1 : ℝ) / 8 ≤ α) (hδ : δ ≤ p ^ 2 / 64)
    (hx : |x - α * p * n| ≤ δ * n) :
    |x / 2 - α * (p * n / 2)| ≤ (p / 4) * (α * (p * n / 2)) := by
  have hdiv : |x / 2 - α * (p * n / 2)| ≤ (δ / 2) * n := by
    have heq : x / 2 - α * (p * n / 2) = (x - α * p * n) / 2 := by ring
    rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hδn : δ * n ≤ (p ^ 2 / 64) * n := mul_le_mul_of_nonneg_right hδ hn
  have hδnn : 0 ≤ δ * n := le_trans (abs_nonneg _) hx
  have h1 : (p ^ 2 / 64) * n ≤ (p / 4) * (α * (p * n / 2)) := by
    have hcoeff : 0 ≤ p ^ 2 * n / 8 := by positivity
    have heq : (p / 4) * (α * (p * n / 2)) = α * (p ^ 2 * n / 8) := by ring
    rw [heq]
    nlinarith
  linarith

private lemma pair_inter_bound {x α₁ α₂ p δ n : ℝ}
    (hp : 0 < p) (hn : 0 ≤ n) (hα₁ : (1 : ℝ) / 8 ≤ α₁) (hα₂ : (1 : ℝ) / 8 ≤ α₂)
    (hδ : δ ≤ p ^ 2 / 512) (hx : |x - α₁ * α₂ * p * n| ≤ δ * n) :
    |x / 2 - α₁ * α₂ * (p * n / 2)| ≤ (p / 4) * (α₁ * α₂ * (p * n / 2)) := by
  have hdiv : |x / 2 - α₁ * α₂ * (p * n / 2)| ≤ (δ / 2) * n := by
    have heq : x / 2 - α₁ * α₂ * (p * n / 2) = (x - α₁ * α₂ * p * n) / 2 := by ring
    rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hδn : δ * n ≤ (p ^ 2 / 512) * n := mul_le_mul_of_nonneg_right hδ hn
  have hδnn : 0 ≤ δ * n := le_trans (abs_nonneg _) hx
  have hα : (1 : ℝ) / 64 ≤ α₁ * α₂ := by nlinarith
  have h1 : (p ^ 2 / 512) * n ≤ (p / 4) * (α₁ * α₂ * (p * n / 2)) := by
    have hcoeff : 0 ≤ p ^ 2 * n / 8 := by positivity
    have heq : (p / 4) * (α₁ * α₂ * (p * n / 2)) = (α₁ * α₂) * (p ^ 2 * n / 8) := by ring
    rw [heq]
    nlinarith
  linarith

private lemma incoming_bound {s L p μ δ n : ℝ}
    (hp : 0 < p) (hμ : 0 < μ) (hn : 0 ≤ n)
    (hL : L ≤ p * n / μ) (hδ : δ ≤ p ^ 2 / μ)
    (hs : s ≤ 2 * p * L + δ * n) :
    s ≤ 10 * p ^ 2 * n / μ := by
  let B : ℝ := p ^ 2 * n / μ
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have h1 : 2 * p * L ≤ 2 * B := by
    have := mul_le_mul_of_nonneg_left hL (by positivity : (0 : ℝ) ≤ 2 * p)
    have heq : 2 * p * (p * n / μ) = 2 * B := by dsimp only [B]; ring
    linarith
  have h2 : δ * n ≤ B := by
    have := mul_le_mul_of_nonneg_right hδ hn
    have heq : p ^ 2 / μ * n = B := by dsimp only [B]; ring
    linarith
  have h10 : 10 * p ^ 2 * n / μ = 10 * B := by dsimp only [B]; ring
  linarith

private lemma neighborFinset_eq_of_eq {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)} (h : G₁ = G₂)
    (u : Fin n) [Fintype (G₁.neighborSet u)] [Fintype (G₂.neighborSet u)] :
    G₁.neighborFinset u = G₂.neighborFinset u := by
  ext v; simp [h]

private lemma degree_eq_of_eq {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)} (h : G₁ = G₂)
    (u : Fin n) [Fintype (G₁.neighborSet u)] [Fintype (G₂.neighborSet u)] :
    G₁.degree u = G₂.degree u := by
  rw [← G₁.card_neighborFinset_eq_degree, ← G₂.card_neighborFinset_eq_degree,
    neighborFinset_eq_of_eq h u]

private lemma maxDegree_eq_of_eq {m : ℕ} {G₁ G₂ : SimpleGraph (Fin m)} (h : G₁ = G₂)
    {d₁ : DecidableRel G₁.Adj} {d₂ : DecidableRel G₂.Adj} :
    @SimpleGraph.maxDegree _ G₁ _ d₁ = @SimpleGraph.maxDegree _ G₂ _ d₂ := by
  subst h
  have : d₁ = d₂ := Subsingleton.elim _ _
  subst this
  rfl

private lemma assemble_target {n : ℕ} (hn16 : 16 ≤ n) {μ p c d : ℝ}
    (hμ_eq : μ = 1 / 1000) (hp_pos : 0 < p) (hp_le1 : p ≤ 1)
    (hc_pos : 0 < c) (hc_le_d : c ≤ d) (hc_le_hoeff : c ≤ p ^ 3 * μ ^ 2 / 40)
    (hlog5N : 5 * Real.log (n : ℝ) ≤ (p ^ 4 * μ ^ 4 / 8) * (n : ℝ))
    (subsample : H3)
    (T : (k : ℕ) → SimpleGraph (Fin k)) (J : Finset ℕ)
    (hT : ∀ k ∈ Set.Icc 2 n, (T k).IsTree ∧ ((T k).maxDegree : ℝ) ≤ c * (n : ℝ) / Real.log (n : ℝ))
    (hJ : J ⊆ Icc ((n + 3) / 4) (n / 2))
    (C : (k : Set.Icc 2 n) → Set (Fin k))
    (par : (k : Set.Icc 2 n) → {v : Fin k // v ∉ C k} → C k)
    (hpar : ∀ (k : Set.Icc 2 n) (x : {v : Fin k // v ∉ C k}),
      (T k).Adj x.val (par k x).val ∧ ∀ y, (T k).Adj x.val y → y = (par k x).val)
    (hCtree : ∀ k : Set.Icc 2 n, ((T k).induce (C k)).IsTree)
    (hnotJ : ∀ k : Set.Icc 2 n, k.val ∉ J → C k = Set.univ)
    (hmass600 : ∀ k : Set.Icc 2 n, (Nat.card {v : Fin k // v ∉ C k} : ℝ) ≤ 600 * p * (n : ℝ))
    (m_core : Fin (7 * n / 8 - 1) → ℕ)
    (e_core : (i : Fin (7 * n / 8 - 1)) → C (smallIdx n i) ≃ Fin (m_core i))
    (hm_bounds : ∀ i : Fin (7 * n / 8 - 1), 1 ≤ m_core i ∧ m_core i ≤ 7 * n / 8)
    (f_big : (k : Finset.Ioc (7 * n / 8) n) → Fin k.1 ↪ Fin n)
    (f_small : (i : Fin (7 * n / 8 - 1)) → Fin (m_core i) ↪ Fin n)
    (H : SimpleGraph (Fin n))
    (hHeq : H = (⨆ k : Set.Icc 2 n, ((T k).induce (C k)).map (combineEmb C m_core e_core f_big f_small k))ᶜ)
    (hdisj : ∀ k l : Set.Icc 2 n, k.1 < l.1 →
      Disjoint (((T k).induce (C k)).map (combineEmb C m_core e_core f_big f_small k)).edgeSet
               (((T l).induce (C l)).map (combineEmb C m_core e_core f_big f_small l)).edgeSet)
    (hH_deg : ∀ u : Fin n, |(H.degree u : ℝ) - p * (n : ℝ)| ≤ (p ^ 5 * μ ^ 2 / 10000 / 2) * (n : ℝ))
    (ha_est : ∀ u : Fin n,
      |((∑ i : Fin (7 * n / 8 - 1), ∑ v : Fin (m_core i), if f_small i v = u then
          Nat.card {x : {w : Fin (smallIdx n i).1 // w ∉ C (smallIdx n i)} //
            par (smallIdx n i) x = (e_core i).symm v} else 0 : ℕ) : ℝ) - p * (n : ℝ) / 2| ≤
        (p ^ 5 * μ ^ 2 / 10000 / 2) * (n : ℝ))
    (hH_codeg : ∀ u v : Fin n, u ≠ v →
      |((H.neighborFinset u ∩ H.neighborFinset v).card : ℝ) - p ^ 2 * (n : ℝ)| ≤
        (p ^ 5 * μ ^ 2 / 10000 / 2) * (n : ℝ))
    (hU1 : ∀ u : Fin n, ∀ i : Fin (7 * n / 8 - 1),
      |((H.neighborFinset u ∩ ((univ : Finset (Fin n)) \ univ.image (f_small i))).card : ℝ) -
        (((univ : Finset (Fin n)) \ univ.image (f_small i)).card : ℝ) / (n : ℝ) * p * (n : ℝ)| ≤
        (p ^ 5 * μ ^ 2 / 10000 / 2) * (n : ℝ))
    (hU2 : ∀ u : Fin n, ∀ i j : Fin (7 * n / 8 - 1), i ≠ j →
      |((H.neighborFinset u ∩ (((univ : Finset (Fin n)) \ univ.image (f_small i)) ∩
          ((univ : Finset (Fin n)) \ univ.image (f_small j)))).card : ℝ) -
        (((univ : Finset (Fin n)) \ univ.image (f_small i)).card : ℝ) / (n : ℝ) *
        ((((univ : Finset (Fin n)) \ univ.image (f_small j)).card : ℝ) / (n : ℝ)) * p * (n : ℝ)| ≤
        (p ^ 5 * μ ^ 2 / 10000 / 2) * (n : ℝ))
    (hUrow : ∀ u : Fin n, ∀ y ∈ H.neighborFinset u,
      |(∑ i : Fin (7 * n / 8 - 1),
          if y ∈ (univ : Finset (Fin n)) \ univ.image (f_small i) then
            ((∑ v : Fin (m_core i), if f_small i v = u then
              Nat.card {x : {w : Fin (smallIdx n i).1 // w ∉ C (smallIdx n i)} //
                par (smallIdx n i) x = (e_core i).symm v} else 0 : ℕ) : ℝ) /
            ((((univ : Finset (Fin n)) \ univ.image (f_small i)).card : ℝ) / (n : ℝ))
          else 0) - p * (n : ℝ) / 2| ≤
        (p ^ 5 * μ ^ 2 / 10000 / 2) * (n : ℝ))
    (hUin : ∀ i : Fin (7 * n / 8 - 1), ∀ y ∈ (univ : Finset (Fin n)) \ univ.image (f_small i),
      (∑ u : Fin n, if u ∈ H.neighborFinset y then
        ((∑ v : Fin (m_core i), if f_small i v = u then
          Nat.card {x : {w : Fin (smallIdx n i).1 // w ∉ C (smallIdx n i)} //
            par (smallIdx n i) x = (e_core i).symm v} else 0 : ℕ) : ℝ) else 0) ≤
        2 * p * (∑ v : Fin (m_core i),
          (Nat.card {x : {w : Fin (smallIdx n i).1 // w ∉ C (smallIdx n i)} //
            par (smallIdx n i) x = (e_core i).symm v} : ℝ)) +
        (p ^ 5 * μ ^ 2 / 10000 / 2) * (n : ℝ))
    (b M : ℕ) (t : ℝ)
    (hM_pos : 0 < M) (ht0 : 0 ≤ t)
    (hbudget_t : ((n * (1 + n + n * n) + n * n : ℕ) : ℝ) * 2 * exp (-t ^ 2 / ((n : ℝ) / 2)) < 1)
    (hb_ineq : (p ^ 5 * μ ^ 2 / 10000) * (n : ℝ) + t ≤ (b : ℝ))
    (hpaths_ineq : ((2 * (b + 2 * M) + n * b / M : ℕ) : ℝ) + t < p ^ 2 * (n : ℝ) / 8)
    (hslack : t + ((b + 2 * M : ℕ) : ℝ) ≤ p * (μ ^ 2 * (p * (n : ℝ) / 2)) / 2) :
    let S := Set.Icc 2 n
    let V := Fin n
    ∃ (C' : (k : S) → Set (Fin k)) (par' : (k : S) → {v // v ∉ C' k} → C' k)
      (f' : (k : S) → C' k ↪ V) (H' : SimpleGraph V) (A : S → Finset V) (b' M' : ℕ) (t' : ℝ),
    let G (k : S) := ((T k).induce (C' k)).map (f' k)
    let w (u : V) (k : S) := Nat.card {x : {v // v ∉ C' k} // f' k (par' k x) = u}
    let a u := ∑ k, w u k
    let B := b' + 2 * M'
    let m := p * n / 2
    let sets := Fintype.card (Unit ⊕ (S ⊕ S × S))
    (∀ k x y, (T (k : S)).Adj x.val y → y = (par' k x).val) ∧
    (∀ k l : S, k.val < l.val → Disjoint (G k).edgeSet (G l).edgeSet) ∧
    (∀ k u v, H'.Adj u v → ¬ (G k).Adj u v) ∧ (∀ k y, f' k y ∉ A k) ∧
    0 < M' ∧ H'.edgeFinset.card = ∑ u, a u ∧ 0 ≤ t' ∧
    ((n * sets + n * n : ℕ) : ℝ) * 2 * exp (-t' ^ 2 / ((n : ℝ) / 2)) < 1 ∧
    (∀ u, |((H'.degree u : ℝ) / 2) - (a u : ℝ)| + t' ≤ b') ∧
    (∀ x y, x ≠ y → ((2 * B + n * b' / M' : ℕ) : ℝ) + t' <
      ((H'.neighborFinset x ∩ H'.neighborFinset y).card : ℝ) / 4) ∧
    (∀ u, |((H'.degree u : ℝ) / 2) - m| + t' + B ≤ p * m) ∧
    (∀ u k, (w u k : ℝ) ≤ d * n / Real.log n) ∧
    (∀ u k, 0 < w u k → |((H'.neighborFinset u ∩ A k).card : ℝ) / 2 - μ * m| + t' + B ≤ p * (μ * m)) ∧
    (∀ u, ∀ y ∈ H'.neighborFinset u, |(∑ k, if y ∈ A k then (w u k : ℝ) else 0) - μ * m| ≤ p * (μ * m)) ∧
    (∀ u k l, k ≠ l → 0 < w u k → 0 < w u l →
      |((H'.neighborFinset u ∩ (A k ∩ A l)).card : ℝ) / 2 - μ ^ 2 * m| + t' + B ≤ p * (μ ^ 2 * m)) ∧
    (∀ u v, u ≠ v → ((H'.neighborFinset u ∩ H'.neighborFinset v).card : ℝ) ≤ 2 * p ^ 2 * n) ∧
    (∀ k, (∑ u, (w u k : ℝ)) ≤ p * n / μ) ∧
    (∀ k, ∀ y ∈ A k, (∑ u, if u ∈ H'.neighborFinset y then (w u k : ℝ) else 0) ≤ 10 * p ^ 2 * n / μ) := by
  classical
  have hμ_pos : 0 < μ := by rw [hμ_eq]; norm_num
  have hμ_le1 : μ ≤ 1 := by rw [hμ_eq]; norm_num
  have hn_pos : 0 < n := by omega
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  let S := Set.Icc 2 n
  let r := 7 * n / 8 - 1
  let f : (k : S) → C k ↪ Fin n := combineEmb C m_core e_core f_big f_small
  let G (k : S) : SimpleGraph (Fin n) := ((T k).induce (C k)).map (f k)
  let ω (i : Fin r) (v : Fin (m_core i)) : ℕ :=
    Nat.card {x : {w : Fin (smallIdx n i).1 // w ∉ C (smallIdx n i)} //
      par (smallIdx n i) x = (e_core i).symm v}
  let w (u : Fin n) (k : S) : ℕ := Nat.card {x : {v : Fin k // v ∉ C k} // f k (par k x) = u}
  let w_r (u : Fin n) (i : Fin r) : ℕ := ∑ v : Fin (m_core i), if f_small i v = u then ω i v else 0
  let a (u : Fin n) : ℕ := ∑ k : S, w u k
  let N (u : Fin n) : Finset (Fin n) := H.neighborFinset u
  let U (k : S) : Finset (Fin n) := (univ : Finset (Fin n)) \ univ.image (f k)
  let U_r (i : Fin r) : Finset (Fin n) := (univ : Finset (Fin n)) \ univ.image (f_small i)
  let α (k : S) : ℝ := ((U k).card : ℝ) / (n : ℝ)
  let m : ℝ := p * (n : ℝ) / 2
  let ε : ℝ := p ^ 5 * μ ^ 2 / 10000
  let δ : ℝ := ε / 2
  have hbig_zero : ∀ k : S, 7 * n / 8 < k.1 → Nat.card {v : Fin k.1 // v ∉ C k} = 0 := by
    intro k hk
    have hnot : k.1 ∉ J := by
      intro hkJ
      have := (Finset.mem_Icc.mp (hJ hkJ)).2
      omega
    exact omitted_zero_of_eq_univ (hnotJ k hnot)
  have hfree : ∀ (k : S) u v, H.Adj u v → ¬ (G k).Adj u v := by
    intro k u v huv
    rw [hHeq] at huv
    exact fun hgk => ((SimpleGraph.compl_adj _ _ _).mp huv).2 (SimpleGraph.iSup_adj.mpr ⟨k, hgk⟩)
  have hw_big_zero : ∀ u (k : S), 7 * n / 8 < k.1 → w u k = 0 := by
    intro u k hk
    have h0 := hbig_zero k hk
    rw [Nat.card_eq_fintype_card] at h0
    have hempty := Fintype.card_eq_zero_iff.mp h0
    dsimp only [w]
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_eq_zero_iff.mpr ⟨fun x => hempty.false x.1⟩
  have hw_small_eq : ∀ u (i : Fin r), w u (smallIdx n i) = w_r u i := by
    intro u i
    dsimp only [w, f]
    rw [combineEmb_small]
    exact weight_eq_sum_omega (C (smallIdx n i)) (par (smallIdx n i)) (e_core i) (f_small i) u
  have hU_small_eq : ∀ i : Fin r, U (smallIdx n i) = U_r i := by
    intro i
    dsimp only [U, U_r, f]
    rw [combineEmb_small]
    congr 1
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
      Equiv.toEmbedding_apply]
    exact ⟨fun ⟨y, hy⟩ => ⟨e_core i y, hy⟩, fun ⟨v, hv⟩ => ⟨(e_core i).symm v, by simpa using hv⟩⟩
  have ha_eq : ∀ u : Fin n, a u = ∑ i : Fin r, w_r u i := by
    intro u
    dsimp only [a]
    rw [sum_Icc_eq_sum_small (w u) (hw_big_zero u)]
    exact Finset.sum_congr rfl fun i _ => hw_small_eq u i
  have hα_r_ge : ∀ i : Fin r, (1 : ℝ) / 8 ≤ ((U_r i).card : ℝ) / (n : ℝ) := fun i =>
    alpha_ge_eighth hn_pos (hm_bounds i).2 (f_small i)
  obtain ⟨hδ_le_p2_512, hδ_le_p2_64, hδ_le_p2_4, hδ_le_p2_2, hδ_le_p2, hδ_le_mu⟩ :=
    delta_le_bounds hp_pos hp_le1 hμ_pos hμ_le1
  have herr_eps : ∀ u : Fin n, |((H.degree u : ℝ) / 2) - (a u : ℝ)| ≤ ε * (n : ℝ) := by
    intro u
    rw [ha_eq u]
    have hd := hH_deg u
    have ha := ha_est u
    have h1 : |((H.degree u : ℝ) / 2) - p * (n : ℝ) / 2| ≤ (δ / 2) * (n : ℝ) := by
      have heq : (H.degree u : ℝ) / 2 - p * (n : ℝ) / 2 = ((H.degree u : ℝ) - p * (n : ℝ)) / 2 := by ring
      rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      dsimp only [δ, ε]
      linarith only [hd]
    have htr := abs_sub_le ((H.degree u : ℝ) / 2) (p * (n : ℝ) / 2) ((∑ i : Fin r, w_r u i : ℕ) : ℝ)
    rw [abs_sub_comm (p * (n : ℝ) / 2)] at htr
    have hδn : 0 ≤ δ * (n : ℝ) := by dsimp only [δ, ε]; positivity
    dsimp only [δ, ε] at h1 ha hδn ⊢
    linarith only [htr, h1, ha, hδn]
  have hdeg_half : ∀ u : Fin n, |((H.degree u : ℝ) / 2) - m| ≤ (p / 2) * m := by
    intro u
    have hd := hH_deg u
    have h1 : |((H.degree u : ℝ) / 2) - m| ≤ δ * (n : ℝ) / 2 := by
      have heq : (H.degree u : ℝ) / 2 - m = ((H.degree u : ℝ) - p * (n : ℝ)) / 2 := by dsimp only [m]; ring
      rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      dsimp only [δ, ε]
      linarith only [hd]
    have hmul : δ * (n : ℝ) ≤ (p ^ 2 / 4) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hδ_le_p2_4 hn_posR.le
    have hpos : 0 ≤ δ * (n : ℝ) := by dsimp only [δ, ε]; positivity
    have hrhs : (p / 2) * m = (p ^ 2 / 4) * (n : ℝ) := by dsimp only [m]; ring
    linarith only [h1, hmul, hpos, hrhs]
  have hcodeg_lo : ∀ x y : Fin n, x ≠ y → p ^ 2 * (n : ℝ) / 2 ≤ ((N x ∩ N y).card : ℝ) := by
    intro x y hxy
    have h := (abs_le.mp (hH_codeg x y hxy)).1
    have hmul : δ * (n : ℝ) ≤ (p ^ 2 / 2) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hδ_le_p2_2 hn_posR.le
    have heq : (p ^ 2 / 2) * (n : ℝ) = p ^ 2 * (n : ℝ) / 2 := by ring
    dsimp only [δ, ε] at hmul
    linarith only [h, hmul, heq]
  have hcodeg_hi : ∀ u v : Fin n, u ≠ v → ((N u ∩ N v).card : ℝ) ≤ 2 * p ^ 2 * (n : ℝ) := by
    intro u v huv
    have h := (abs_le.mp (hH_codeg u v huv)).2
    have hmul : δ * (n : ℝ) ≤ p ^ 2 * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hδ_le_p2 hn_posR.le
    dsimp only [δ, ε] at hmul
    linarith only [h, hmul]
  have hw_le_c : ∀ u (k : S), (w u k : ℝ) ≤ c * (n : ℝ) / Real.log (n : ℝ) := by
    intro u k
    have h1 : w u k ≤ (T k).maxDegree :=
      weight_le_maxDegree (T k) (C k) (par k) (fun x => (hpar k x).1) (f k) u
    exact (by exact_mod_cast h1 : (w u k : ℝ) ≤ ((T k).maxDegree : ℝ)).trans (hT k k.2).2
  have hw_le_d : ∀ u (k : S), (w u k : ℝ) ≤ d * (n : ℝ) / Real.log (n : ℝ) := fun u k =>
    (hw_le_c u k).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc_le_d hn_posR.le) hlog_pos.le)
  have hmass_mu : ∀ k : S, (Nat.card {v : Fin k // v ∉ C k} : ℝ) ≤ p * (n : ℝ) / μ := by
    intro k
    have h600 := hmass600 k
    have heq : p * (n : ℝ) / μ = 1000 * p * (n : ℝ) := by rw [hμ_eq]; ring
    have hpn : 0 ≤ p * (n : ℝ) := by positivity
    linarith only [h600, heq, hpn]
  have hα_ge_of_pos : ∀ (k : S), (∃ u, 0 < w u k) → (1 : ℝ) / 8 ≤ α k := by
    intro k ⟨u, hpos⟩
    have hkJ : k.1 ∈ J := pos_weight_implies_mem_J C par f hnotJ hpos
    have hkle : k.1 ≤ 7 * n / 8 := by
      have := (Finset.mem_Icc.mp (hJ hkJ)).2
      omega
    exact alpha_ge_eighth_set hn_pos hkle (C k) (f k)
  let qk (k : S) : ℝ := if ∃ u, 0 < w u k then μ / α k else 0
  have hqk_bounds : ∀ k : S, 0 ≤ qk k ∧ qk k ≤ 1 := by
    intro k
    dsimp only [qk]
    split_ifs with h
    · have hα8 : (1 : ℝ) / 8 ≤ α k := hα_ge_of_pos k h
      have hα_pos : 0 < α k := by linarith only [hα8]
      refine ⟨by positivity, ?_⟩
      rw [div_le_one hα_pos]
      have hμ8 : μ ≤ (1 : ℝ) / 8 := by rw [hμ_eq]; norm_num
      exact hμ8.trans hα8
    · exact ⟨le_rfl, by norm_num⟩
  have ha_le_pn : ∀ u : Fin n, (a u : ℝ) ≤ p * (n : ℝ) := by
    intro u
    rw [ha_eq u]
    have h1 := (abs_le.mp (ha_est u)).2
    have h2 : δ * (n : ℝ) ≤ (p ^ 2 / 2) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hδ_le_p2_2 hn_posR.le
    have h3 : (p ^ 2 / 2) * (n : ℝ) ≤ p * (n : ℝ) / 2 := by
      have hp2 : p ^ 2 ≤ p := by nlinarith only [hp_pos, hp_le1]
      nlinarith only [hp2, hn_posR]
    dsimp only [δ, ε] at h2
    linarith only [h1, h2, h3]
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
          mul_le_mul_of_nonneg_left (ha_le_pn u) (by positivity)
      _ = S2 := by dsimp only [S2]; ring
  let t₁ : ℝ := (p / 2) * (μ * m)
  let t₂ : ℝ := (p / 2) * (μ ^ 2 * m)
  let t₃ : ℝ := (p / 2) * (μ * m)
  have hsub_budget :
      ((n * Fintype.card S : ℕ) : ℝ) * 2 * Real.exp (-2 * t₁ ^ 2 / (n : ℝ)) +
        ((n * Fintype.card S * Fintype.card S : ℕ) : ℝ) * 2 * Real.exp (-2 * t₂ ^ 2 / (n : ℝ)) +
        ((n * n : ℕ) : ℝ) * 2 * Real.exp (-2 * t₃ ^ 2 / S2) < 1 :=
    subsample_budget_lt_one (by omega) (card_Icc_le_n n) hp_pos hμ_pos hμ_le1 hc_pos hc_le_hoeff hlog5N
  obtain ⟨A, hAsub, hA1, hA2, hArow⟩ :=
    subsample n S N U w qk S2 t₁ t₂ t₃ hn_pos hS2_pos (by positivity) (by positivity) (by positivity)
      hqk_bounds hsum_sq hsub_budget
  refine ⟨C, par, f, H, A, b, M, t,
    fun k x y hxy => (hpar k x).2 y hxy,
    hdisj, hfree, ?_, hM_pos, ?_, ht0, ?_, ?_, ?_, ?_, hw_le_d, ?_, ?_, ?_, hcodeg_hi, ?_, ?_⟩
  · intro k y hy
    exact (Finset.mem_sdiff.mp (hAsub k hy)).2 (Finset.mem_image_of_mem _ (Finset.mem_univ y))
  · exact leftover_edge_budget T C par f H hCtree hdisj hHeq
  · have hScard : Fintype.card S ≤ n := card_Icc_le_n n
    have hsets : Fintype.card (Unit ⊕ (S ⊕ S × S)) ≤ 1 + n + n * n := by
      simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod]
      have hsq : Fintype.card S * Fintype.card S ≤ n * n := Nat.mul_le_mul hScard hScard
      omega
    have hnat : n * Fintype.card (Unit ⊕ (S ⊕ S × S)) + n * n ≤ n * (1 + n + n * n) + n * n :=
      Nat.add_le_add_right (Nat.mul_le_mul_left n hsets) (n * n)
    have hcast : ((n * Fintype.card (Unit ⊕ (S ⊕ S × S)) + n * n : ℕ) : ℝ) ≤
        ((n * (1 + n + n * n) + n * n : ℕ) : ℝ) := by exact_mod_cast hnat
    have hexp : 0 ≤ 2 * exp (-t ^ 2 / ((n : ℝ) / 2)) := by positivity
    calc
      ((n * Fintype.card (Unit ⊕ (S ⊕ S × S)) + n * n : ℕ) : ℝ) * 2 * exp (-t ^ 2 / ((n : ℝ) / 2))
          = ((n * Fintype.card (Unit ⊕ (S ⊕ S × S)) + n * n : ℕ) : ℝ) *
              (2 * exp (-t ^ 2 / ((n : ℝ) / 2))) := by ring
      _ ≤ ((n * (1 + n + n * n) + n * n : ℕ) : ℝ) *
              (2 * exp (-t ^ 2 / ((n : ℝ) / 2))) := mul_le_mul_of_nonneg_right hcast hexp
      _ < 1 := by linarith only [hbudget_t]
  · intro u
    change |((H.degree u : ℝ) / 2) - (a u : ℝ)| + t ≤ (b : ℝ)
    have hu := herr_eps u
    dsimp only [ε] at hu
    linarith only [hu, hb_ineq]
  · intro x y hxy
    have hlo := hcodeg_lo x y hxy
    dsimp only [N] at hlo
    linarith only [hlo, hpaths_ineq]
  · intro u
    have hpm : 0 ≤ p * m := mul_nonneg hp_pos.le (by positivity)
    have hμ2 : μ ^ 2 ≤ 1 := by nlinarith only [hμ_pos, hμ_le1]
    have hcmp : p * (μ ^ 2 * m) / 2 ≤ p * m / 2 := by nlinarith only [hpm, hμ2]
    have h1 := hdeg_half u
    dsimp only [m] at h1 hcmp
    have heq : (p / 2) * (p * (n : ℝ) / 2) = p * (p * (n : ℝ) / 2) / 2 := by ring
    linarith only [h1, hslack, hcmp, heq]
  · intro u k hpos
    change 0 < w u k at hpos
    have hkle : k.1 ≤ 7 * n / 8 := by
      by_contra hgt; have := hw_big_zero u k (by omega); omega
    obtain ⟨i, rfl⟩ := exists_smallIdx k hkle
    have hbase : |((N u ∩ U (smallIdx n i)).card : ℝ) / 2 - α (smallIdx n i) * m| ≤
        (p / 4) * (α (smallIdx n i) * m) := by
      dsimp only [α]; rw [hU_small_eq i]
      exact single_inter_bound hp_pos hn_posR.le (hα_r_ge i) hδ_le_p2_64 (hU1 u i)
    have hqk_eq : qk (smallIdx n i) = μ / α (smallIdx n i) := if_pos ⟨u, hpos⟩
    have hα_pos : 0 < α (smallIdx n i) := by
      have h8 := hα_ge_of_pos (smallIdx n i) ⟨u, hpos⟩; linarith only [h8]
    have hconc := hA1 u (smallIdx n i)
    rw [hqk_eq] at hconc
    have hhalf := scaled_close hα_pos hμ_pos hbase hconc
    have hpm : 0 ≤ p * m := mul_nonneg hp_pos.le (by positivity)
    have hμ2 : μ ^ 2 ≤ μ := by nlinarith only [hμ_pos, hμ_le1]
    have hcmp : p * (μ ^ 2 * m) / 2 ≤ p * (μ * m) / 2 := by nlinarith only [hpm, hμ2]
    dsimp only [N, m] at hhalf hcmp
    have heq : (p / 2) * (μ * (p * (n : ℝ) / 2)) = p * (μ * (p * (n : ℝ) / 2)) / 2 := by ring
    linarith only [hhalf, hslack, hcmp, heq]
  · intro u y hy
    have hsum_eq : (∑ k : S, if y ∈ U k then qk k * (w u k : ℝ) else 0) =
        μ * (∑ i : Fin r, if y ∈ U_r i then (w_r u i : ℝ) / (((U_r i).card : ℝ) / (n : ℝ)) else 0) := by
      rw [sum_Icc_eq_sum_small
        (fun k => if y ∈ U k then qk k * (w u k : ℝ) else 0)
        (fun k hk => by simp [hw_big_zero u k hk]), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hU_small_eq i]
      split_ifs with hyU
      · by_cases hpos : 0 < w u (smallIdx n i)
        · have hqk_eq : qk (smallIdx n i) = μ / α (smallIdx n i) := if_pos ⟨u, hpos⟩
          rw [hqk_eq, hw_small_eq u i]
          dsimp only [α]
          rw [hU_small_eq i]
          ring
        · have hw0 : w u (smallIdx n i) = 0 := Nat.eq_zero_of_not_pos hpos
          have hwr0 : w_r u i = 0 := by rw [← hw_small_eq u i, hw0]
          simp [hw0, hwr0]
      · ring
    have hrow := hUrow u y hy
    have hmul : δ * (n : ℝ) ≤ (p ^ 2 / 4) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hδ_le_p2_4 hn_posR.le
    have hbase : |(∑ i : Fin r, if y ∈ U_r i then (w_r u i : ℝ) / (((U_r i).card : ℝ) / (n : ℝ)) else 0) - m| ≤
        (p / 2) * m := by
      have hrhs : (p / 2) * m = (p ^ 2 / 4) * (n : ℝ) := by dsimp only [m]; ring
      dsimp only [δ, ε] at hmul
      linarith only [hrow, hmul, hrhs]
    have hscaled : |(∑ k : S, if y ∈ U k then qk k * (w u k : ℝ) else 0) - μ * m| ≤
        (p / 2) * (μ * m) := by
      rw [hsum_eq, ← mul_sub, abs_mul, abs_of_pos hμ_pos]
      calc μ * |(∑ i : Fin r, if y ∈ U_r i then (w_r u i : ℝ) / (((U_r i).card : ℝ) / (n : ℝ)) else 0) - m|
          ≤ μ * ((p / 2) * m) := mul_le_mul_of_nonneg_left hbase hμ_pos.le
        _ = (p / 2) * (μ * m) := by ring
    have hconc := hArow u y
    have htr := abs_sub_le (∑ k : S, if y ∈ A k then (w u k : ℝ) else 0)
      (∑ k : S, if y ∈ U k then qk k * (w u k : ℝ) else 0) (μ * m)
    dsimp only [t₃] at hconc
    have hhalf : (p / 2) * (μ * m) + (p / 2) * (μ * m) = p * (μ * m) := by ring
    exact (htr.trans (add_le_add hconc.le hscaled)).trans_eq hhalf
  · intro u k l hkl hk hl
    change 0 < w u k at hk
    change 0 < w u l at hl
    have hkle : k.1 ≤ 7 * n / 8 := by
      by_contra hgt; have := hw_big_zero u k (by omega); omega
    have hlle : l.1 ≤ 7 * n / 8 := by
      by_contra hgt; have := hw_big_zero u l (by omega); omega
    obtain ⟨i, rfl⟩ := exists_smallIdx k hkle
    obtain ⟨j, rfl⟩ := exists_smallIdx l hlle
    have hij : i ≠ j := fun h => hkl (by rw [h])
    have hbase : |((N u ∩ (U (smallIdx n i) ∩ U (smallIdx n j))).card : ℝ) / 2 -
        α (smallIdx n i) * α (smallIdx n j) * m| ≤
        (p / 4) * (α (smallIdx n i) * α (smallIdx n j) * m) := by
      dsimp only [α]; rw [hU_small_eq i, hU_small_eq j]
      exact pair_inter_bound hp_pos hn_posR.le (hα_r_ge i) (hα_r_ge j) hδ_le_p2_512 (hU2 u i j hij)
    have hqk_eq : qk (smallIdx n i) = μ / α (smallIdx n i) := if_pos ⟨u, hk⟩
    have hql_eq : qk (smallIdx n j) = μ / α (smallIdx n j) := if_pos ⟨u, hl⟩
    have hαk_pos : 0 < α (smallIdx n i) := by
      have h8 := hα_ge_of_pos (smallIdx n i) ⟨u, hk⟩; linarith only [h8]
    have hαl_pos : 0 < α (smallIdx n j) := by
      have h8 := hα_ge_of_pos (smallIdx n j) ⟨u, hl⟩; linarith only [h8]
    have hconc := hA2 u (smallIdx n i) (smallIdx n j) hkl
    rw [hqk_eq, hql_eq, show (μ / α (smallIdx n i)) * (μ / α (smallIdx n j)) =
      μ ^ 2 / (α (smallIdx n i) * α (smallIdx n j)) by ring] at hconc
    have hhalf := scaled_close (mul_pos hαk_pos hαl_pos) (sq_pos_of_pos hμ_pos) hbase hconc
    dsimp only [N, m] at hhalf
    have heq : (p / 2) * (μ ^ 2 * (p * (n : ℝ) / 2)) = p * (μ ^ 2 * (p * (n : ℝ) / 2)) / 2 := by ring
    linarith only [hhalf, hslack, heq]
  · intro k
    change (∑ u : Fin n, (w u k : ℝ)) ≤ p * (n : ℝ) / μ
    have hsum : (∑ u : Fin n, (w u k : ℝ)) = (Nat.card {v : Fin k // v ∉ C k} : ℝ) := by
      exact_mod_cast sum_w_eq_omitted C par f k
    rw [hsum]
    exact hmass_mu k
  · intro k y hy
    change (∑ u : Fin n, if u ∈ N y then (w u k : ℝ) else 0) ≤ 10 * p ^ 2 * (n : ℝ) / μ
    have hyU : y ∈ U k := hAsub k hy
    by_cases hkle : k.1 ≤ 7 * n / 8
    · obtain ⟨i, rfl⟩ := exists_smallIdx k hkle
      have hy' : y ∈ U_r i := by rwa [← hU_small_eq i]
      have hsum_eq : (∑ u : Fin n, if u ∈ N y then (w u (smallIdx n i) : ℝ) else 0) =
          ∑ u : Fin n, if u ∈ N y then (w_r u i : ℝ) else 0 :=
        Finset.sum_congr rfl fun u _ => by rw [hw_small_eq u i]
      rw [hsum_eq]
      have hL : (∑ v : Fin (m_core i), (ω i v : ℝ)) ≤ p * (n : ℝ) / μ := by
        have hcast : (∑ v : Fin (m_core i), (ω i v : ℝ)) =
            ((∑ v : Fin (m_core i), ω i v : ℕ) : ℝ) := by simp
        rw [hcast, sum_omega_eq_omitted (C (smallIdx n i)) (par (smallIdx n i)) (e_core i)]
        exact hmass_mu (smallIdx n i)
      exact incoming_bound hp_pos hμ_pos hn_posR.le hL hδ_le_mu (hUin i y hy')
    · have hzero : (∑ u : Fin n, if u ∈ N y then (w u k : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun u _ => by simp [hw_big_zero u k (by omega)]
      rw [hzero]
      positivity

end Helpers

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R1_H1_R1_H1_R1.H1 := by
  classical
  intro nearPack smallPack subsample pruneLeaves
  let μ : ℝ := 1 / 1000
  have hμ_pos : 0 < μ := by norm_num [μ]
  have hμ_le1 : μ ≤ 1 := by norm_num [μ]
  refine ⟨μ, hμ_pos, hμ_le1, ?_⟩
  intro q hq
  let p : ℝ := min q ((1 : ℝ) / 100000000) / 2
  have hp_pos : 0 < p := by
    dsimp only [p]
    have : 0 < min q ((1 : ℝ) / 100000000) := lt_min hq (by norm_num)
    linarith
  have hp_lt_q : p < q := by
    dsimp only [p]
    have h1 : min q ((1 : ℝ) / 100000000) ≤ q := min_le_left _ _
    linarith
  have hp_small : p ≤ (1 : ℝ) / 100000000 := by
    dsimp only [p]
    have h1 : min q ((1 : ℝ) / 100000000) ≤ (1 : ℝ) / 100000000 := min_le_right _ _
    linarith
  have hp_lt_quarter : p < (1 : ℝ) / 4 := by linarith only [hp_small]
  have hp_lt_half : p < (1 : ℝ) / 2 := by linarith only [hp_small]
  have hp_le1 : p ≤ 1 := by linarith only [hp_small]
  refine ⟨p, ⟨hp_pos, hp_lt_q⟩, ?_⟩
  let ε : ℝ := p ^ 5 * μ ^ 2 / 10000
  let δ : ℝ := ε / 2
  have hδ_pos : 0 < δ := by dsimp only [δ, ε]; positivity
  obtain ⟨η, hη_pos, c₂, hc₂_pos, hpack2⟩ := smallPack p hp_pos hp_lt_quarter δ hδ_pos
  obtain ⟨c₁, hc₁_pos, hpack1⟩ := nearPack η hη_pos
  have hprune := pruneLeaves p hp_pos hp_small
  have hparams := param_selection_eventually μ p hμ_pos hμ_le1 hp_pos hp_lt_half
  have hlog5 := log_bound_eventually_five (p ^ 4 * μ ^ 4 / 8) (by positivity)
  intro d hd
  let c : ℝ := min c₁ (min c₂ (min d (p ^ 3 * μ ^ 2 / 40)))
  have hc_pos : 0 < c := lt_min hc₁_pos (lt_min hc₂_pos (lt_min hd (by positivity)))
  have hc_le_c1 : c ≤ c₁ := min_le_left _ _
  have hc_le_c2 : c ≤ c₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hc_le_d : c ≤ d := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hc_le_hoeff : c ≤ p ^ 3 * μ ^ 2 / 40 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  refine ⟨c, hc_pos, ?_⟩
  filter_upwards [hpack1, hpack2, hprune, hparams, hlog5, eventually_ge_atTop 16] with
    n hpack1N hpack2N hpruneN hparamN hlog5N hn16
  intro T J hT hJ hJcard hJleaves
  have hn_pos : 0 < n := by omega
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  let S := Set.Icc 2 n
  obtain ⟨C, par, hpar, hCtree, hnotJ, hmass600, htot_omit⟩ :=
    hpruneN T J (fun k hk => (hT k hk).1) hJ hJcard hJleaves
  have hbig_notJ : ∀ k : S, 7 * n / 8 < k.1 → k.1 ∉ J := by
    intro k hk hkJ
    have hle : k.1 ≤ n / 2 := (Finset.mem_Icc.mp (hJ hkJ)).2
    omega
  have hbig_zero : ∀ k : S, 7 * n / 8 < k.1 → Nat.card {v : Fin k.1 // v ∉ C k} = 0 := fun k hk =>
    omitted_zero_of_eq_univ (hnotJ k (hbig_notJ k hk))
  have hT_big : ∀ k ∈ Finset.Ioc (7 * n / 8) n,
      (T k).IsTree ∧ ((T k).maxDegree : ℝ) ≤ c₁ * (n : ℝ) / Real.log (n : ℝ) := by
    intro k hk
    have hk_mem := Finset.mem_Ioc.mp hk
    have hkS : k ∈ Set.Icc 2 n := ⟨by omega, hk_mem.2⟩
    refine ⟨(hT k hkS).1, (hT k hkS).2.trans ?_⟩
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc_le_c1 hn_posR.le) hlog_pos.le
  obtain ⟨f_big, hbig_disj, hH0_deg, hH0_codeg⟩ := hpack1N T hT_big
  let G_big (k : Finset.Ioc (7 * n / 8) n) : SimpleGraph (Fin n) := (T k.1).map (f_big k)
  obtain ⟨H₀, hH0_eq⟩ : ∃ H₀ : SimpleGraph (Fin n),
      H₀ = (⨆ k : Finset.Ioc (7 * n / 8) n, G_big k)ᶜ := ⟨_, rfl⟩
  let r : ℕ := 7 * n / 8 - 1
  let m_core (i : Fin r) : ℕ := Fintype.card (C (smallIdx n i))
  let e_core (i : Fin r) : C (smallIdx n i) ≃ Fin (m_core i) :=
    Fintype.equivFin (C (smallIdx n i))
  obtain ⟨F_small, hF_def⟩ : ∃ F_small : (i : Fin r) → SimpleGraph (Fin (m_core i)),
      ∀ i, F_small i = ((T (smallIdx n i).1).induce (C (smallIdx n i))).map (e_core i).toEmbedding :=
    ⟨_, fun _ => rfl⟩
  let ω (i : Fin r) (v : Fin (m_core i)) : ℕ :=
    Nat.card {x : {w : Fin (smallIdx n i).1 // w ∉ C (smallIdx n i)} //
      par (smallIdx n i) x = (e_core i).symm v}
  have hm_bounds : ∀ i : Fin r, 1 ≤ m_core i ∧ m_core i ≤ 7 * n / 8 := by
    intro i
    have htr := hCtree (smallIdx n i)
    have hpos : 0 < m_core i := Fintype.card_pos_iff.mpr htr.connected.nonempty
    have hle1 : m_core i ≤ (smallIdx n i).1 := by
      simpa [m_core, Fintype.card_fin] using
        Fintype.card_subtype_le (fun v : Fin (smallIdx n i).1 => v ∈ C (smallIdx n i))
    have hle2 := smallIdx_le n i
    omega
  have hF_prop : ∀ i : Fin r,
      (F_small i).IsTree ∧ ((F_small i).maxDegree : ℝ) ≤ c₂ * (n : ℝ) / Real.log (n : ℝ) := by
    intro i
    refine ⟨(hF_def i).symm ▸ isTree_map_equiv (hCtree (smallIdx n i)) (e_core i), ?_⟩
    have hmd_eq : (F_small i).maxDegree =
        (((T (smallIdx n i).1).induce (C (smallIdx n i))).map (e_core i).toEmbedding).maxDegree :=
      maxDegree_eq_of_eq (hF_def i)
    have hmd : (F_small i).maxDegree ≤ (T (smallIdx n i).1).maxDegree :=
      hmd_eq.le.trans (maxDegree_induce_map_le (T (smallIdx n i).1) (C (smallIdx n i)) (e_core i))
    have hmdR : ((F_small i).maxDegree : ℝ) ≤ ((T (smallIdx n i).1).maxDegree : ℝ) := by
      exact_mod_cast hmd
    exact hmdR.trans ((hT (smallIdx n i).1 (smallIdx n i).2).2.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc_le_c2 hn_posR.le) hlog_pos.le))
  have hω_bound : ∀ i : Fin r, ∀ v : Fin (m_core i),
      (ω i v : ℝ) ≤ c₂ * (n : ℝ) / Real.log (n : ℝ) := by
    intro i v
    have hle : ω i v ≤ (T (smallIdx n i).1).maxDegree :=
      leaf_weight_le_maxDegree (T (smallIdx n i).1) (C (smallIdx n i)) (par (smallIdx n i))
        (fun x => (hpar (smallIdx n i) x).1) ((e_core i).symm v)
    have hleR : (ω i v : ℝ) ≤ ((T (smallIdx n i).1).maxDegree : ℝ) := by exact_mod_cast hle
    exact hleR.trans ((hT (smallIdx n i).1 (smallIdx n i).2).2.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc_le_c2 hn_posR.le) hlog_pos.le))
  have hsum_ω_each : ∀ i : Fin r,
      (∑ v : Fin (m_core i), ω i v) = Nat.card {w : Fin (smallIdx n i).1 // w ∉ C (smallIdx n i)} :=
    fun i => sum_omega_eq_omitted (C (smallIdx n i)) (par (smallIdx n i)) (e_core i)
  have hsum_ω_tot : (∑ i : Fin r, ∑ v : Fin (m_core i), ω i v) = ⌊p * (n : ℝ) ^ 2 / 2⌋₊ := by
    simp_rw [hsum_ω_each]
    rw [← sum_Icc_eq_sum_small (fun k : S => Nat.card {w : Fin k.1 // w ∉ C k}) hbig_zero]
    exact htot_omit
  have hH0_edges : H₀.edgeFinset.card = ∑ i : Fin r, ((smallIdx n i).1 - 1) :=
    h0_edge_count (by omega) T f_big (fun k hk => (hT_big k hk).1) hbig_disj H₀ hH0_eq
  have hsum_edges : (∑ i : Fin r, (m_core i - 1)) + ⌊p * (n : ℝ) ^ 2 / 2⌋₊ = H₀.edgeFinset.card := by
    rw [hH0_edges, ← hsum_ω_tot]
    simp_rw [hsum_ω_each]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpart : m_core i + Fintype.card {w : Fin (smallIdx n i).1 // w ∉ C (smallIdx n i)} =
        (smallIdx n i).1 := by
      have h1 := Fintype.card_subtype_compl (fun v : Fin (smallIdx n i).1 => v ∈ C (smallIdx n i))
      have h2 := Fintype.card_subtype_le (fun v : Fin (smallIdx n i).1 => v ∈ C (smallIdx n i))
      have hceq : Fintype.card {v : Fin (smallIdx n i).1 // v ∈ C (smallIdx n i)} = m_core i :=
        Fintype.card_congr (Equiv.refl _)
      rw [Fintype.card_fin, hceq] at h1 h2
      omega
    have hm1 := (hm_bounds i).1
    rw [Nat.card_eq_fintype_card]
    omega
  have hH0_deg' : ∀ u : Fin n, |(H₀.degree u : ℝ) - (49 / 64 : ℝ) * (n : ℝ)| ≤ η * (n : ℝ) := by
    intro u
    rw [degree_eq_of_eq hH0_eq u]
    exact hH0_deg u
  have hH0_codeg' : ∀ u v : Fin n, u ≠ v →
      |((H₀.neighborFinset u ∩ H₀.neighborFinset v).card : ℝ) - (49 / 64 : ℝ) ^ 2 * (n : ℝ)| ≤
        η * (n : ℝ) := by
    intro u v hne
    rw [neighborFinset_eq_of_eq hH0_eq u, neighborFinset_eq_of_eq hH0_eq v]
    exact hH0_codeg u v hne
  obtain ⟨f_small, hsmall_sub, hsmall_disj, hH_deg, ha_est, hH_codeg, hU1, hU2, hUrow, hUin⟩ :=
    hpack2N H₀ r m_core F_small ω hH0_deg' hH0_codeg' (by dsimp only [r]; omega)
      hm_bounds hF_prop hω_bound hsum_edges hsum_ω_tot
  let f : (k : S) → C k ↪ Fin n := combineEmb C m_core e_core f_big f_small
  let G (k : S) : SimpleGraph (Fin n) := ((T k).induce (C k)).map (f k)
  let G_small (i : Fin r) : SimpleGraph (Fin n) := (F_small i).map (f_small i)
  obtain ⟨H, hH_def⟩ : ∃ H : SimpleGraph (Fin n),
      H = H₀ ⊓ (⨆ i : Fin r, G_small i)ᶜ := ⟨_, rfl⟩
  have hGs : ∀ i : Fin r, G (smallIdx n i) = G_small i := fun i => by
    dsimp only [G, G_small, f]
    rw [hF_def i]
    exact combineEmb_graph_small T C m_core e_core f_big f_small i
  have hGb : ∀ (k : S) (hk : 7 * n / 8 < k.1),
      G k = G_big ⟨k.1, Finset.mem_Ioc.mpr ⟨hk, k.2.2⟩⟩ := fun k hk =>
    combineEmb_graph_big T C m_core e_core f_big f_small hbig_zero k hk
  have hHeq : H = (⨆ k : S, G k)ᶜ :=
    combine_leftover_eq G G_big G_small H₀ H hH0_eq hH_def hGs hGb
  have hdisj : ∀ k l : S, k.1 < l.1 → Disjoint (G k).edgeSet (G l).edgeSet :=
    combine_disjoint G G_big G_small H₀ hH0_eq hGs hGb hbig_disj hsmall_sub hsmall_disj
  obtain ⟨b, M, t, hM_pos, ht0, hbudget_t, hb_ineq, hpaths_ineq, hslack⟩ := hparamN
  exact assemble_target hn16 rfl hp_pos hp_le1 hc_pos hc_le_d hc_le_hoeff hlog5N subsample
    T J hT hJ C par hpar hCtree hnotJ hmass600 m_core e_core hm_bounds f_big f_small H hHeq hdisj
    (fun u => by rw [degree_eq_of_eq hH_def u]; exact hH_deg u)
    ha_est
    (fun u v hne => by
      rw [neighborFinset_eq_of_eq hH_def u, neighborFinset_eq_of_eq hH_def v]
      exact hH_codeg u v hne)
    (fun u i => by rw [neighborFinset_eq_of_eq hH_def u]; exact hU1 u i)
    (fun u i j hij => by rw [neighborFinset_eq_of_eq hH_def u]; exact hU2 u i j hij)
    (fun u y hy => by
      rw [neighborFinset_eq_of_eq hH_def u] at hy
      exact hUrow u y hy)
    (fun i y hy => by
      simpa only [neighborFinset_eq_of_eq hH_def y] using hUin i y hy)
    b M t hM_pos ht0 hbudget_t hb_ineq hpaths_ineq hslack

end OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R1_H1_R1_H1_R1_H1_R1
