import OMAReductions.R_Erdos743_erdos_743_variants_almost_linear_degree_R2_H1_R1

-- Credit: @bigdegenenergy

/-!
Four-way decomposition of leaf-rich core preparation (Allen, Bottcher, Clemens,
Hladky, Piguet and Taraz, arXiv:1906.11558):
- H1: pure undirected almost-perfect core packing with quasirandom leftover graph H
  and complement sets V k = univ \ image (f k), free of orientation, subsampled lists,
  and concentration parameters.
- H2: random orientation of an undirected graph with prescribed local and two-path
  concentration (Hoeffding bound).
- H3: independent random subsampling of guest lists A k inside V k with prescribed
  neighborhood, pair-neighborhood, and weighted-sum concentration (Hoeffding bound).
- H4: deterministic two-path reversal repair of orientation out-degrees (Lemma 19).
-/

namespace OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R2_H1_R1_H1_R2

open Filter Finset SimpleGraph
open scoped Classical

/-- Pure undirected almost-perfect tree-core packing with quasirandom leftover graph
and complement sets V k. -/
def H1 : Prop :=
  ∀ q > (0 : ℝ), ∃ p ∈ Set.Ioo 0 q, ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
  ∀ (T : (k : ℕ) → SimpleGraph (Fin k)) (J : Finset ℕ),
    (∀ k ∈ Set.Icc 2 n, (T k).IsTree ∧ ((T k).maxDegree : ℝ) ≤ c * n / Real.log n) →
    J ⊆ Icc ((n + 3) / 4) (n / 2) →
    J.card = n / 8000000 →
    (∀ k ∈ J, n / 8000000 ≤ (univ.filter (fun x => (T k).degree x = 1)).card) →
    let S := Set.Icc 2 n
    ∃ (C : (k : S) → Set (Fin k)) (par : (k : S) → {v : Fin k // v ∉ C k} → C k)
      (f : (k : S) → C k ↪ Fin n),
    let G (k : S) := ((T k).induce (C k)).map (f k)
    let w (u : Fin n) (k : S) := Nat.card {x : {v : Fin k // v ∉ C k} // f k (par k x) = u}
    let a (u : Fin n) := ∑ k, w u k
    let NH (u : Fin n) := univ.filter (fun v => u ≠ v ∧ ∀ k : S, ¬ (G k).Adj u v)
    let V (k : S) := (univ : Finset (Fin n)) \ univ.image (f k)
    let α (k : S) := ((V k).card : ℝ) / (n : ℝ)
    (∀ k x y, (T (k : S)).Adj x.val y → y = (par k x).val) ∧
    (∀ k l : S, k.val < l.val → Disjoint (G k).edgeSet (G l).edgeSet) ∧
    (∀ k : S, k.val ∉ J → C k = Set.univ) ∧
    (∀ u, |((NH u).card : ℝ) - p * n| ≤ p ^ 2 * n / 1000000000000000) ∧
    (∀ u, |((NH u).card : ℝ) / 2 - (a u : ℝ)| ≤ p ^ 4 * n / 100000000000000000) ∧
    (∀ u v, u ≠ v → p ^ 2 * n / 2 ≤ ((NH u ∩ NH v).card : ℝ) ∧
      ((NH u ∩ NH v).card : ℝ) ≤ 2 * p ^ 2 * n) ∧
    (∀ u (k : S), k.val ∈ J → |((NH u ∩ V k).card : ℝ) - α k * p * n| ≤ p ^ 2 * n / 20) ∧
    (∀ u (k l : S), k ≠ l → k.val ∈ J → l.val ∈ J →
      |((NH u ∩ V k ∩ V l).card : ℝ) - α k * α l * p * n| ≤ p ^ 2 * n / 40) ∧
    (∀ u y, y ∈ NH u →
      |(∑ k : S, if k.val ∈ J ∧ y ∈ V k then (w u k : ℝ) / α k else 0) - p * n / 2| ≤
        p ^ 2 * n / 8) ∧
    (∀ k : S, (∑ u, (w u k : ℝ)) ≤ 10000000 * p * n) ∧
    (∀ k : S, ∀ y ∈ V k, (∑ u ∈ NH y, (w u k : ℝ)) ≤ 100000000 * p ^ 2 * n)

/-- Balanced random orientation of an undirected graph with local degree and
directed two-path concentration. -/
def H2 : Prop :=
  ∀ (n : ℕ) (I : Type) [Fintype I] (G : SimpleGraph (Fin n)) (L : I → Finset (Fin n)) (t : ℝ),
    0 ≤ t → ((n * Fintype.card I + n * n : ℕ) : ℝ) * 2 * Real.exp (-t ^ 2 / ((n : ℝ) / 2)) < 1 →
    ∃ D : Fin n → Finset (Fin n),
      (∀ u v, v ∈ D u → u ∉ D v) ∧
      (∀ u v, (v ∈ D u ∨ u ∈ D v) ↔ G.Adj u v) ∧
      (∀ u i, |((D u ∩ L i).card : ℝ) - ((G.neighborFinset u ∩ L i).card : ℝ) / 2| < t) ∧
      ∀ x y, x ≠ y → |((univ.filter fun z => z ∈ D x ∧ y ∈ D z).card : ℝ) -
        ((G.neighborFinset x ∩ G.neighborFinset y).card : ℝ) / 4| < t

/-- Independent random subsampling of guest lists A k inside V k with prescribed
neighborhood, pair-neighborhood, and weighted-sum concentration. -/
def H3 : Prop :=
  ∀ (n : ℕ) (K : Type) [Fintype K] [DecidableEq K]
    (V : K → Finset (Fin n)) (N : Fin n → Finset (Fin n))
    (w : Fin n → K → ℝ) (q : K → ℝ) (t₁ t₂ S : ℝ),
    (∀ k, 0 ≤ q k ∧ q k ≤ 1) →
    (∀ u, ∑ k, (w u k) ^ 2 ≤ S) →
    0 < n → 0 < S → 0 < t₁ → 0 < t₂ →
    ((n * Fintype.card K + n * (Fintype.card K * Fintype.card K) : ℕ) : ℝ) *
      2 * Real.exp (-2 * t₁ ^ 2 / (n : ℝ)) +
    ((n * n : ℕ) : ℝ) * 2 * Real.exp (-2 * t₂ ^ 2 / S) < 1 →
    ∃ A : K → Finset (Fin n),
      (∀ k, A k ⊆ V k) ∧
      (∀ u k, |((N u ∩ A k).card : ℝ) - q k * ((N u ∩ V k).card : ℝ)| < t₁) ∧
      (∀ u k l, k ≠ l →
        |((N u ∩ A k ∩ A l).card : ℝ) - q k * q l * ((N u ∩ V k ∩ V l).card : ℝ)| < t₁) ∧
      (∀ u y, |(∑ k, if y ∈ A k then w u k else 0) -
        ∑ k, if y ∈ V k then q k * w u k else 0| < t₂)

/-- Repair orientation out-degrees via directed two-path reversals while bounding
touched edges per vertex. -/
def H4 : Prop :=
  ∀ n (D : Fin n → Finset (Fin n)) (w : Fin n → ℕ) (b M : ℕ), 0 < M →
  (∀ u v, v ∈ D u → u ∉ D v) → (∑ u, (D u).card) = ∑ u, w u →
  (∀ u, (D u).card ≤ w u + b ∧ w u ≤ (D u).card + b) →
  (∀ x y, x ≠ y → 2 * (b + 2 * M) + n * b / M < (univ.filter fun z => z ∈ D x ∧ y ∈ D z).card) →
  ∃ E : Fin n → Finset (Fin n),
    (∀ u v, v ∈ E u → u ∉ E v) ∧ (∀ u v, v ∈ E u → v ∈ D u ∨ u ∈ D v) ∧
    (∀ v, (E v).card = w v) ∧
    (∀ v, (univ.filter fun t => (t ∈ D v ↔ t ∉ E v) ∨ (v ∈ D t ↔ v ∉ E t)).card ≤ b + 2 * M)

section Helpers

private theorem orient_edge_count {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (D : V → Finset V) (asym : ∀ u v, v ∈ D u → u ∉ D v)
    (cover : ∀ u v, (v ∈ D u ∨ u ∈ D v) ↔ G.Adj u v) :
    ∑ u, (D u).card = G.edgeFinset.card := by
  let incoming (v : V) := univ.filter (fun u => v ∈ D u)
  have degree (u : V) : G.degree u = (D u).card + (incoming u).card := by
    have eq : G.neighborFinset u = D u ∪ incoming u := by
      ext v
      simp [incoming, cover]
    have dis : Disjoint (D u) (incoming u) :=
      Finset.disjoint_left.mpr fun v hv hi => asym u v hv (mem_filter.mp hi).2
    rw [← G.card_neighborFinset_eq_degree, eq, Finset.card_union_of_disjoint dis]
  have swap : (∑ v, (incoming v).card) = ∑ u, (D u).card := by
    have per (v : V) : (incoming v).card = ∑ u : V, if v ∈ D u then 1 else 0 := by
      simp [incoming, Finset.sum_boole]
    simp_rw [per]
    rw [Finset.sum_comm]
    simp [Finset.sum_boole]
  have eq := G.sum_degrees_eq_twice_card_edges
  simp_rw [degree] at eq
  rw [Finset.sum_add_distrib, swap] at eq
  omega

private theorem inter_changes {V : Type*} [Fintype V] [DecidableEq V]
    {D E : V → Finset V} (v : V) (L : Finset V) :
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

private theorem stable_near {V : Type*} [Fintype V] [DecidableEq V]
    {D E : V → Finset V} (v : V) (L : Finset V) {B : ℕ}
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

private theorem sum_Icc_pred (n : ℕ) :
    ∑ k ∈ Finset.Icc 2 n, (k - 1) = n * (n - 1) / 2 := by
  have h2 : ∀ m : ℕ, 2 * ∑ k ∈ Finset.Icc 2 m, (k - 1) = m * (m - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ r ih =>
      cases r with
      | zero => simp
      | succ s =>
        rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
        simp only [Nat.add_sub_cancel]
        ring
  have := h2 n
  omega

private theorem tree_core_edge_split {k n : ℕ} (hk : 2 ≤ k) (T : SimpleGraph (Fin k))
    (hT : T.IsTree) (C : Set (Fin k)) (par : {v : Fin k // v ∉ C} → C)
    (hpar : ∀ (x : {v : Fin k // v ∉ C}) (y : Fin k), T.Adj x.val y → y = (par x).val)
    (f : C ↪ Fin n) :
    ((T.induce C).map f).edgeFinset.card + Nat.card {v : Fin k // v ∉ C} = k - 1 := by
  have hnt : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
  have hmin : T.minDegree = 1 := hT.minDegree_eq_one_of_nontrivial
  have hdeg_pos : ∀ v : Fin k, 1 ≤ T.degree v := fun v => hmin ▸ T.minDegree_le_degree v
  have hadj_par : ∀ x : {v : Fin k // v ∉ C}, T.Adj x.val (par x).val := by
    intro x
    have hpos : 0 < (T.neighborFinset x.val).card := by
      rw [T.card_neighborFinset_eq_degree]
      exact hdeg_pos x.val
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
    have hxy : T.Adj x.val y := (T.mem_neighborFinset x.val y).mp hy
    rwa [← hpar x y hxy]
  let E_in := T.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ C)
  let E_out := T.edgeFinset.filter (fun e => ¬ ∀ v ∈ e, v ∈ C)
  have hsplit : E_in.card + E_out.card = T.edgeFinset.card :=
    Finset.card_filter_add_card_filter_not _
  have hTcard : T.edgeFinset.card = k - 1 := by
    have h := hT.card_edgeFinset
    simp only [Fintype.card_fin] at h
    omega
  have hIn : E_in.card = ((T.induce C).map f).edgeFinset.card := by
    have h1 : (T.induce C).edgeFinset.image (Sym2.map Subtype.val) = E_in := by
      ext e
      induction e using Sym2.inductionOn with
      | _ a b =>
        simp only [E_in, Finset.mem_image, mem_edgeFinset, mem_edgeSet, Finset.mem_filter,
          Sym2.mem_iff]
        constructor
        · rintro ⟨e', he', heq⟩
          induction e' using Sym2.inductionOn with
          | _ x y =>
            simp only [Sym2.map_mk] at he' heq
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨he', fun v hv => hv.elim (fun h => h ▸ x.property) (fun h => h ▸ y.property)⟩
            · exact ⟨he'.symm, fun v hv => hv.elim (fun h => h ▸ y.property) (fun h => h ▸ x.property)⟩
        · rintro ⟨hab, hmem⟩
          have ha : a ∈ C := hmem a (Or.inl rfl)
          have hb : b ∈ C := hmem b (Or.inr rfl)
          exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), hab, rfl⟩
    have h2 : (T.induce C).edgeFinset.image (Sym2.map f) = ((T.induce C).map f).edgeFinset := by
      ext e
      induction e using Sym2.inductionOn with
      | _ u v =>
        simp only [Finset.mem_image, mem_edgeFinset, mem_edgeSet, map_adj]
        constructor
        · rintro ⟨e', he', heq⟩
          induction e' using Sym2.inductionOn with
          | _ x y =>
            simp only [Sym2.map_mk] at heq
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨x, y, he', rfl, rfl⟩
            · exact ⟨y, x, he'.symm, rfl, rfl⟩
        · rintro ⟨x, y, hxy, rfl, rfl⟩
          exact ⟨s(x, y), hxy, rfl⟩
    rw [← h1, ← h2, Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
      Finset.card_image_of_injective _ (Sym2.map.injective f.injective)]
  have hOut : E_out.card = Nat.card {v : Fin k // v ∉ C} := by
    let g : {v : Fin k // v ∉ C} → Sym2 (Fin k) := fun x => s(x.val, (par x).val)
    have hg_inj : Function.Injective g := by
      intro x y heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Subtype.ext h1
      · exact False.elim (x.property (h1 ▸ (par y).property))
    have hg_img : univ.image g = E_out := by
      ext e
      induction e using Sym2.inductionOn with
      | _ a b =>
        simp only [E_out, Finset.mem_image, mem_univ, true_and, Finset.mem_filter,
          mem_edgeFinset, mem_edgeSet, Sym2.mem_iff, g]
        constructor
        · rintro ⟨x, heq⟩
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hadj_par x, fun h => x.property (h x.val (Or.inl rfl))⟩
          · exact ⟨(hadj_par x).symm, fun h => x.property (h x.val (Or.inr rfl))⟩
        · rintro ⟨hab, hnot⟩
          by_cases ha : a ∈ C
          · have hb : b ∉ C := by
              intro hb
              exact hnot (fun v hv => hv.elim (fun h => h ▸ ha) (fun h => h ▸ hb))
            refine ⟨⟨b, hb⟩, ?_⟩
            have hpa : a = (par ⟨b, hb⟩).val := hpar ⟨b, hb⟩ a hab.symm
            rw [hpa]
            exact Sym2.eq_swap
          · refine ⟨⟨a, ha⟩, ?_⟩
            have hpb : b = (par ⟨a, ha⟩).val := hpar ⟨a, ha⟩ b hab
            rw [hpb]
    rw [← hg_img, Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Nat.card_eq_fintype_card]
  omega

private theorem leftover_edge_count {n : ℕ} (T : (k : ℕ) → SimpleGraph (Fin k))
    (hT : ∀ k ∈ Set.Icc 2 n, (T k).IsTree)
    (C : (k : Set.Icc 2 n) → Set (Fin k))
    (par : (k : Set.Icc 2 n) → {v : Fin k // v ∉ C k} → C k)
    (f : (k : Set.Icc 2 n) → C k ↪ Fin n)
    (hpar : ∀ (k : Set.Icc 2 n) (x : {v : Fin k // v ∉ C k}) y, (T k).Adj x.val y → y = (par k x).val)
    (hdisj : ∀ k l : Set.Icc 2 n, k.val < l.val →
      Disjoint (((T k).induce (C k)).map (f k)).edgeSet (((T l).induce (C l)).map (f l)).edgeSet)
    (H : SimpleGraph (Fin n))
    (hH : ∀ u v, H.Adj u v ↔ u ≠ v ∧ ∀ k : Set.Icc 2 n, ¬ (((T k).induce (C k)).map (f k)).Adj u v) :
    H.edgeFinset.card = ∑ u : Fin n, ∑ k : Set.Icc 2 n,
      Nat.card {x : {v : Fin k // v ∉ C k} // f k (par k x) = u} := by
  let S := Set.Icc 2 n
  let G (k : S) := ((T k).induce (C k)).map (f k)
  have hG_disj : ∀ k l : S, k ≠ l → Disjoint (G k).edgeFinset (G l).edgeFinset := by
    intro k l hkl
    rw [Finset.disjoint_left]
    intro e hk hl
    rw [mem_edgeFinset] at hk hl
    rcases lt_or_gt_of_ne (Subtype.coe_ne_coe.mpr hkl) with hlt | hgt
    · exact Set.disjoint_left.mp (hdisj k l hlt) hk hl
    · exact Set.disjoint_left.mp (hdisj l k hgt) hl hk
  have hHG_disj : Disjoint H.edgeFinset (univ.biUnion fun k : S => (G k).edgeFinset) := by
    rw [Finset.disjoint_left]
    intro e hHe hGe
    rw [Finset.mem_biUnion] at hGe
    obtain ⟨k, _, hke⟩ := hGe
    induction e using Sym2.inductionOn with
    | _ u v =>
      rw [mem_edgeFinset, mem_edgeSet] at hHe hke
      exact ((hH u v).mp hHe).2 k hke
  have hunion : H.edgeFinset ∪ (univ.biUnion fun k : S => (G k).edgeFinset) =
      (⊤ : SimpleGraph (Fin n)).edgeFinset := by
    ext e
    induction e using Sym2.inductionOn with
    | _ u v =>
      simp only [Finset.mem_union, Finset.mem_biUnion, mem_univ, true_and, mem_edgeFinset,
        mem_edgeSet, top_adj, hH]
      by_cases huv : u = v
      · subst huv
        simp only [ne_eq, not_true_eq_false, false_and, false_or, iff_false, not_exists]
        intro k
        exact (G k).loopless.irrefl u
      · by_cases hex : ∃ k : S, (G k).Adj u v
        · simp only [huv, ne_eq, not_false_eq_true, true_and, iff_true]
          exact Or.inr hex
        · simp only [huv, ne_eq, not_false_eq_true, true_and, iff_true]
          left
          intro k hk
          exact hex ⟨k, hk⟩
  have htop : (⊤ : SimpleGraph (Fin n)).edgeFinset.card = n * (n - 1) / 2 := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, Nat.choose_two_right]
  have hcard_all : H.edgeFinset.card + ∑ k : S, (G k).edgeFinset.card = n * (n - 1) / 2 := by
    rw [← htop, ← hunion, Finset.card_union_of_disjoint hHG_disj,
      Finset.card_biUnion (fun k _ l _ hkl => hG_disj k l hkl)]
  have hfiber (k : S) :
      (∑ u : Fin n, Nat.card {x : {v : Fin k // v ∉ C k} // f k (par k x) = u}) =
      Nat.card {v : Fin k // v ∉ C k} := by
    have h1 : ∀ u : Fin n,
        Nat.card {x : {v : Fin k // v ∉ C k} // f k (par k x) = u} =
        (univ.filter (fun x : {v : Fin k // v ∉ C k} => f k (par k x) = u)).card := by
      intro u
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp_rw [h1]
    rw [← Finset.card_eq_sum_card_fiberwise (fun x _ => mem_univ (f k (par k x))),
      Finset.card_univ, Nat.card_eq_fintype_card]
  have hsum_k :
      (∑ k : S, (G k).edgeFinset.card) +
      (∑ u : Fin n, ∑ k : S, Nat.card {x : {v : Fin k // v ∉ C k} // f k (par k x) = u}) =
      ∑ k : S, (k.val - 1) := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [hfiber k]
    exact tree_core_edge_split k.property.1 (T k) (hT k k.property) (C k) (par k) (hpar k) (f k)
  have hsum_S : ∑ k : S, (k.val - 1) = n * (n - 1) / 2 := by
    have hfin : (∑ k : S, (k.val - 1)) = ∑ k ∈ Finset.Icc 2 n, (k - 1) := by
      rw [← Finset.sum_attach (Finset.Icc 2 n) (fun k => k - 1)]
      refine Finset.sum_bij (fun (k : S) _ => ⟨k.val, Finset.mem_Icc.mpr k.property⟩)
        (fun _ _ => mem_univ _)
        (fun a _ b _ h => Subtype.ext (congrArg (fun x : {x // x ∈ Finset.Icc 2 n} => x.val) h))
        (fun b _ => ⟨⟨b.val, Finset.mem_Icc.mp b.property⟩, mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [hfin, sum_Icc_pred n]
  change H.edgeFinset.card = ∑ u : Fin n, ∑ k : S,
    Nat.card {x : {v : Fin k // v ∉ C k} // f k (par k x) = u}
  omega

private theorem weight_le_maxDegree {n k : ℕ} (hk : 2 ≤ k) (T : SimpleGraph (Fin k))
    (hT : T.IsTree) (C : Set (Fin k)) (par : {v : Fin k // v ∉ C} → C)
    (hpar : ∀ (x : {v : Fin k // v ∉ C}) (y : Fin k), T.Adj x.val y → y = (par x).val)
    (f : C ↪ Fin n) (u : Fin n) :
    Nat.card {x : {v : Fin k // v ∉ C} // f (par x) = u} ≤ T.maxDegree := by
  by_cases hu : ∃ v : C, f v = u
  · obtain ⟨v, hv⟩ := hu
    have hnt : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
    have hmin : T.minDegree = 1 := hT.minDegree_eq_one_of_nontrivial
    have hdeg_pos : ∀ x : Fin k, 1 ≤ T.degree x := fun x => hmin ▸ T.minDegree_le_degree x
    have hsub : (univ.filter (fun x : {v : Fin k // v ∉ C} => f (par x) = u)).image Subtype.val ⊆
        T.neighborFinset v.val := by
      intro a ha
      rw [Finset.mem_image] at ha
      obtain ⟨x, hx, rfl⟩ := ha
      have hfx : f (par x) = u := (Finset.mem_filter.mp hx).2
      have hpx : par x = v := f.injective (hfx.trans hv.symm)
      have hpos : 0 < (T.neighborFinset x.val).card := by
        rw [T.card_neighborFinset_eq_degree]
        exact hdeg_pos x.val
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
      have hxy : T.Adj x.val y := (T.mem_neighborFinset x.val y).mp hy
      have hy_eq : y = v.val := (hpar x y hxy).trans (congrArg Subtype.val hpx)
      rw [hy_eq] at hxy
      exact (T.mem_neighborFinset v.val x.val).mpr hxy.symm
    calc
      Nat.card {x : {v : Fin k // v ∉ C} // f (par x) = u}
        = (univ.filter (fun x : {v : Fin k // v ∉ C} => f (par x) = u)).card := by
            rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      _ = ((univ.filter (fun x : {v : Fin k // v ∉ C} => f (par x) = u)).image Subtype.val).card :=
            (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ (T.neighborFinset v.val).card := Finset.card_le_card hsub
      _ = T.degree v.val := T.card_neighborFinset_eq_degree v.val
      _ ≤ T.maxDegree := T.degree_le_maxDegree v.val
  · have : IsEmpty {x : {v : Fin k // v ∉ C} // f (par x) = u} :=
      ⟨fun x => hu ⟨par x.val, x.property⟩⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
    exact Nat.zero_le _

private theorem sqrt_three_n_log_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Real.sqrt (3 * (n : ℝ) * Real.log (n : ℝ)) ≤ ε * (n : ℝ) := by
  let N : ℕ := Nat.ceil (36 / ε ^ 4) + 2
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hs_pos : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnpos
  have hlog : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hnpos.le
    have h1 : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
      calc
        Real.log (n : ℝ) = Real.log (Real.sqrt (n : ℝ) ^ 2) := by rw [hsq]
        _ = 2 * Real.log (Real.sqrt (n : ℝ)) := by rw [Real.log_pow]; ring
    have h2 : Real.log (Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos hs_pos
    linarith
  have hN_le : 36 / ε ^ 4 ≤ (n : ℝ) := by
    have h1 : (Nat.ceil (36 / ε ^ 4) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show Nat.ceil (36 / ε ^ 4) ≤ n by omega)
    exact (Nat.le_ceil _).trans h1
  have h36 : (6 : ℝ) ≤ ε ^ 2 * Real.sqrt (n : ℝ) := by
    have hmul : (36 : ℝ) ≤ ε ^ 4 * (n : ℝ) := by
      have hε4 : (0 : ℝ) < ε ^ 4 := by positivity
      rwa [div_le_iff₀ hε4, mul_comm] at hN_le
    have hsq_rhs : (ε ^ 2 * Real.sqrt (n : ℝ)) ^ 2 = ε ^ 4 * (n : ℝ) := by
      rw [mul_pow, Real.sq_sqrt hnpos.le]
      ring
    have hrhs_nn : 0 ≤ ε ^ 2 * Real.sqrt (n : ℝ) := by positivity
    nlinarith [sq_nonneg (ε ^ 2 * Real.sqrt (n : ℝ) - 6)]
  have hsq : 3 * (n : ℝ) * Real.log (n : ℝ) ≤ (ε * (n : ℝ)) ^ 2 := by
    have h1 : 3 * (n : ℝ) * Real.log (n : ℝ) ≤ 6 * (n : ℝ) * Real.sqrt (n : ℝ) := by
      nlinarith
    have h2 : 6 * (n : ℝ) * Real.sqrt (n : ℝ) ≤ (ε ^ 2 * Real.sqrt (n : ℝ)) * (n : ℝ) * Real.sqrt (n : ℝ) := by
      have hprod : 0 ≤ (n : ℝ) * Real.sqrt (n : ℝ) := by positivity
      nlinarith
    have h3 : (ε ^ 2 * Real.sqrt (n : ℝ)) * (n : ℝ) * Real.sqrt (n : ℝ) = (ε * (n : ℝ)) ^ 2 := by
      have hss : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hnpos.le
      calc
        (ε ^ 2 * Real.sqrt (n : ℝ)) * (n : ℝ) * Real.sqrt (n : ℝ)
          = ε ^ 2 * (n : ℝ) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
        _ = ε ^ 2 * (n : ℝ) * (n : ℝ) := by rw [hss]
        _ = (ε * (n : ℝ)) ^ 2 := by ring
    linarith
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

private theorem exp_neg_six_log (n : ℕ) (hn : 2 ≤ n) :
    Real.exp (-(Real.sqrt (3 * (n : ℝ) * Real.log (n : ℝ))) ^ 2 / ((n : ℝ) / 2)) =
      ((n : ℝ) ^ 6)⁻¹ := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hsq : (Real.sqrt (3 * (n : ℝ) * Real.log (n : ℝ))) ^ 2 = 3 * (n : ℝ) * Real.log (n : ℝ) :=
    Real.sq_sqrt (by positivity)
  rw [hsq]
  have hdiv : -(3 * (n : ℝ) * Real.log (n : ℝ)) / ((n : ℝ) / 2) = -(6 * Real.log (n : ℝ)) := by
    field_simp [hnpos.ne']
    ring
  rw [hdiv, Real.exp_neg, show 6 * Real.log (n : ℝ) = Real.log ((n : ℝ) ^ 6) by rw [Real.log_pow]; ring,
    Real.exp_log (by positivity)]

private theorem sub_budget_arith {n k : ℕ} (hn : 100 ≤ n) (hk : k ≤ n) {e2 : ℝ}
    (he2 : e2 ≤ ((n : ℝ) ^ 10)⁻¹) :
    ((n * k + n * (k * k) : ℕ) : ℝ) * 2 * ((n : ℝ) ^ 6)⁻¹ +
      ((n * n : ℕ) : ℝ) * 2 * e2 < 1 := by
  have hn100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hk_r : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have h1 : ((n * k + n * (k * k) : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 + (n : ℝ) ^ 3 := by
    push_cast
    have hk2 : (k : ℝ) * (k : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hk_r, hk_nn, hnpos]
    nlinarith only [hk_r, hk2, hnpos]
  have hinv6 : 0 ≤ ((n : ℝ) ^ 6)⁻¹ := by positivity
  have hterm1 : ((n * k + n * (k * k) : ℕ) : ℝ) * 2 * ((n : ℝ) ^ 6)⁻¹ ≤
      2 * ((n : ℝ) ^ 2 + (n : ℝ) ^ 3) / (n : ℝ) ^ 6 := by
    rw [div_eq_mul_inv]
    nlinarith only [h1, hinv6]
  have hterm2 : ((n * n : ℕ) : ℝ) * 2 * e2 ≤ 2 * (n : ℝ) ^ 2 / (n : ℝ) ^ 10 := by
    have hnn : ((n * n : ℕ) : ℝ) * 2 = 2 * (n : ℝ) ^ 2 := by push_cast; ring
    rw [hnn, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left he2 (by positivity)
  have hlt1 : 2 * ((n : ℝ) ^ 2 + (n : ℝ) ^ 3) / (n : ℝ) ^ 6 < 1 / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    have hn2 : (10000 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn100]
    have hn3 : (1000000 : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith only [hn100, hn2]
    have hn6 : (n : ℝ) ^ 3 * (n : ℝ) ^ 3 = (n : ℝ) ^ 6 := by ring
    nlinarith only [hn100, hn2, hn3, hn6]
  have hlt2 : 2 * (n : ℝ) ^ 2 / (n : ℝ) ^ 10 < 1 / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    have h8 : (4 : ℝ) < (n : ℝ) ^ 8 := by
      have h2 : (100 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn100]
      have h4 : (10000 : ℝ) ≤ (n : ℝ) ^ 4 := by nlinarith only [h2]
      have h8' : (n : ℝ) ^ 4 * (n : ℝ) ^ 4 = (n : ℝ) ^ 8 := by ring
      nlinarith only [h4, h8']
    have h10 : (n : ℝ) ^ 10 = (n : ℝ) ^ 2 * (n : ℝ) ^ 8 := by ring
    rw [h10]
    have hn2pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    nlinarith only [h8, hn2pos]
  linarith only [hterm1, hterm2, hlt1, hlt2]

private theorem orient_budget_arith {n cI : ℕ} (hn : 100 ≤ n) (hcI : cI ≤ n * n + 1) :
    ((n * cI + n * n : ℕ) : ℝ) * 2 * ((n : ℝ) ^ 6)⁻¹ < 1 := by
  have hn100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hcI_r : (cI : ℝ) ≤ (n : ℝ) * (n : ℝ) + 1 := by exact_mod_cast hcI
  have hnum : ((n * cI + n * n : ℕ) : ℝ) ≤ (n : ℝ) ^ 3 + (n : ℝ) ^ 2 + (n : ℝ) := by
    push_cast
    nlinarith only [hcI_r, hnpos]
  have hinv6 : 0 ≤ ((n : ℝ) ^ 6)⁻¹ := by positivity
  have hle : ((n * cI + n * n : ℕ) : ℝ) * 2 * ((n : ℝ) ^ 6)⁻¹ ≤
      (2 * ((n : ℝ) ^ 3 + (n : ℝ) ^ 2 + (n : ℝ))) / (n : ℝ) ^ 6 := by
    rw [div_eq_mul_inv]
    nlinarith only [hnum, hinv6]
  have hlt1 : (2 * ((n : ℝ) ^ 3 + (n : ℝ) ^ 2 + (n : ℝ))) / (n : ℝ) ^ 6 < 1 := by
    rw [div_lt_one (by positivity)]
    have hn2 : (10000 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn100]
    have hn3 : (1000000 : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith only [hn100, hn2]
    have hn6 : (n : ℝ) ^ 3 * (n : ℝ) ^ 3 = (n : ℝ) ^ 6 := by ring
    nlinarith only [hn100, hn2, hn3, hn6]
  linarith only [hle, hlt1]

private theorem sum_subtype_of_zero {S : Type*} [Fintype S] (P : S → Prop) [DecidablePred P]
    (f : S → ℝ) (g : {k : S // P k} → ℝ)
    (h0 : ∀ k, ¬ P k → f k = 0) (heq : ∀ k : {k : S // P k}, f k.val = g k) :
    (∑ k : S, f k) = ∑ k : {k : S // P k}, g k := by
  symm
  refine Finset.sum_bij_ne_zero (fun (k : {k : S // P k}) _ _ => k.val)
    (fun _ _ _ => mem_univ _)
    (fun a _ _ b _ _ h => Subtype.ext h)
    (fun k _ hne => by
      have hk : P k := by
        by_contra hnot
        exact hne (h0 k hnot)
      exact ⟨⟨k, hk⟩, mem_univ _, by rwa [← heq ⟨k, hk⟩], rfl⟩)
    (fun k _ _ => (heq k).symm)

private theorem orient_and_repair
    (hOrient : H2) (hRepair : H4)
    {n : ℕ} {S : Type} [Fintype S] [DecidableEq S]
    {p μ t : ℝ} (hp0 : 0 < p) (hphalf : p < 1 / 2)
    (hμ_eq : μ = 1 / 10000000) (hn100 : 100 ≤ n)
    (hn_floor : (1 : ℝ) ≤ p ^ 4 * μ ^ 2 * (n : ℝ) / 1000)
    (ht_pos : 0 < t) (ht_small : t ≤ (p ^ 4 * μ ^ 2 / 1000) * (n : ℝ))
    (hexp_t : Real.exp (-t ^ 2 / ((n : ℝ) / 2)) = ((n : ℝ) ^ 6)⁻¹)
    (hScard : Fintype.card S ≤ n - 1)
    (H : SimpleGraph (Fin n)) (NH : Fin n → Finset (Fin n))
    (hH_nf : ∀ (u : Fin n) {inst : Fintype (H.neighborSet u)},
      @SimpleGraph.neighborFinset (Fin n) H u inst = NH u)
    (hH_adj_NH : ∀ u v, H.Adj u v → v ∈ NH u)
    (w : Fin n → S → ℕ) (a : Fin n → ℕ) (ha_def : ∀ u, a u = ∑ k, w u k)
    (hH_edges : ∀ {inst : Fintype H.edgeSet}, (@SimpleGraph.edgeFinset (Fin n) H inst).card = ∑ u, a u)
    (V : S → Finset (Fin n)) (α : S → ℝ) (A : S → Finset (Fin n)) (P : S → Prop)
    (hw_zero : ∀ u k, ¬ P k → w u k = 0)
    (hα_ge : ∀ k, P k → (1 : ℝ) / 2 ≤ α k)
    (hA_sub_V : ∀ k, A k ⊆ V k)
    (hNH_deg : ∀ u, |((NH u).card : ℝ) - p * (n : ℝ)| ≤ p ^ 2 * (n : ℝ) / 1000000000000000)
    (hNH_a : ∀ u, |((NH u).card : ℝ) / 2 - (a u : ℝ)| ≤ p ^ 4 * (n : ℝ) / 100000000000000000)
    (hNH_codeg : ∀ u v, u ≠ v → p ^ 2 * (n : ℝ) / 2 ≤ ((NH u ∩ NH v).card : ℝ) ∧
      ((NH u ∩ NH v).card : ℝ) ≤ 2 * p ^ 2 * (n : ℝ))
    (hNH_V : ∀ u k, P k → |((NH u ∩ V k).card : ℝ) - α k * p * (n : ℝ)| ≤ p ^ 2 * (n : ℝ) / 20)
    (hNH_VV : ∀ u k l, k ≠ l → P k → P l →
      |((NH u ∩ V k ∩ V l).card : ℝ) - α k * α l * p * (n : ℝ)| ≤ p ^ 2 * (n : ℝ) / 40)
    (hA_one : ∀ u k, P k → |((NH u ∩ A k).card : ℝ) - (μ / α k) * ((NH u ∩ V k).card : ℝ)| < t)
    (hA_two : ∀ u k l, k ≠ l → P k → P l →
      |((NH u ∩ A k ∩ A l).card : ℝ) - (μ / α k) * (μ / α l) * ((NH u ∩ V k ∩ V l).card : ℝ)| < t)
    (hA_row : ∀ u y, y ∈ NH u → |(∑ k : S, if y ∈ A k then (w u k : ℝ) else 0) - μ * (p * (n : ℝ) / 2)| ≤
      p * (μ * (p * (n : ℝ) / 2)))
    (hin_V : ∀ k, ∀ y ∈ V k, (∑ u ∈ NH y, (w u k : ℝ)) ≤ 100000000 * p ^ 2 * (n : ℝ)) :
    ∃ E : Fin n → Finset (Fin n),
      (∀ u v, v ∈ E u → u ∉ E v) ∧
      (∀ u v, v ∈ E u → H.Adj u v) ∧
      (∀ u, ∑ k, w u k = (E u).card) ∧
      (∀ u, |((E u).card : ℝ) - p * (n : ℝ) / 2| ≤ p * (p * (n : ℝ) / 2)) ∧
      (∀ u k, 0 < w u k → |((E u ∩ A k).card : ℝ) - μ * (p * (n : ℝ) / 2)| ≤ p * (μ * (p * (n : ℝ) / 2))) ∧
      (∀ u, ∀ y ∈ E u, |(∑ k, if y ∈ A k then (w u k : ℝ) else 0) - μ * (p * (n : ℝ) / 2)| ≤
        p * (μ * (p * (n : ℝ) / 2))) ∧
      (∀ u k l, k ≠ l → 0 < w u k → 0 < w u l →
        |((E u ∩ A k ∩ A l).card : ℝ) - μ ^ 2 * (p * (n : ℝ) / 2)| ≤ p * (μ ^ 2 * (p * (n : ℝ) / 2))) ∧
      (∀ u v, u ≠ v → ((E u ∩ E v).card : ℝ) ≤ 2 * p ^ 2 * (n : ℝ)) ∧
      (∀ k, ∀ y ∈ A k, (∑ u, if y ∈ E u then (w u k : ℝ) else 0) ≤ 10 * p ^ 2 * (n : ℝ) / μ) := by
  have hμ : 0 < μ := by rw [hμ_eq]; norm_num
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp2_le_p : p ^ 2 ≤ p := by nlinarith only [hp0, hphalf]
  have hp4_le_p2 : p ^ 4 ≤ p ^ 2 := by nlinarith only [hp0, hphalf, hp2_le_p]
  let I := Unit ⊕ (S ⊕ S × S)
  let L : I → Finset (Fin n) := Sum.elim (fun _ => univ)
    (Sum.elim (fun k => A k) (fun pair => A pair.1 ∩ A pair.2))
  have hI_card : Fintype.card I ≤ n * n + 1 := by
    simp only [I, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod]
    have h1 : Fintype.card S * Fintype.card S ≤ (n - 1) * (n - 1) := Nat.mul_le_mul hScard hScard
    have hsq : (n - 1) + (n - 1) * (n - 1) ≤ n * n := by
      cases n with
      | zero => simp
      | succ r =>
        simp only [Nat.add_sub_cancel]
        nlinarith only []
    omega
  have hOrient_budget :
      ((n * Fintype.card I + n * n : ℕ) : ℝ) * 2 * Real.exp (-t ^ 2 / ((n : ℝ) / 2)) < 1 := by
    rw [hexp_t]
    exact orient_budget_arith hn100 hI_card
  obtain ⟨D, hD_asym, hD_cover, hD_local, hD_paths⟩ :=
    hOrient n I H L t ht_pos.le hOrient_budget
  have hD_total : ∑ u : Fin n, (D u).card = ∑ u : Fin n, a u :=
    (orient_edge_count H D hD_asym hD_cover).trans hH_edges
  have hD_deg_err : ∀ u : Fin n, |((D u).card : ℝ) - ((NH u).card : ℝ) / 2| < t := by
    intro u
    have h := hD_local u (Sum.inl ())
    simpa [L, hH_nf] using h
  let M : ℕ := Nat.floor (p ^ 2 * μ ^ 2 * (n : ℝ) / 10)
  let b : ℕ := Nat.floor (p ^ 4 * μ ^ 2 * (n : ℝ) / 200)
  have hM_le : (M : ℝ) ≤ p ^ 2 * μ ^ 2 * (n : ℝ) / 10 := Nat.floor_le (by positivity)
  have hM_ge : p ^ 2 * μ ^ 2 * (n : ℝ) / 10 - 1 < (M : ℝ) := Nat.sub_one_lt_floor _
  have hb_le : (b : ℝ) ≤ p ^ 4 * μ ^ 2 * (n : ℝ) / 200 := Nat.floor_le (by positivity)
  have hb_ge : p ^ 4 * μ ^ 2 * (n : ℝ) / 200 - 1 < (b : ℝ) := Nat.sub_one_lt_floor _
  have hμ2n : 0 ≤ μ ^ 2 * (n : ℝ) := by positivity
  have hp2n_nn : 0 ≤ p ^ 2 * (n : ℝ) := by positivity
  have hM_pos : 0 < M := by
    have h1 : (1 : ℝ) ≤ p ^ 2 * μ ^ 2 * (n : ℝ) / 10 := by
      nlinarith only [hp4_le_p2, hn_floor, hμ2n]
    exact Nat.floor_pos.mpr h1
  have hB_le : ((b + 2 * M : ℕ) : ℝ) ≤ 0.21 * p ^ 2 * μ ^ 2 * (n : ℝ) := by
    push_cast
    nlinarith only [hb_le, hM_le, hp4_le_p2, hμ2n]
  have hD_close : ∀ u : Fin n, (D u).card ≤ a u + b ∧ a u ≤ (D u).card + b := by
    intro u
    have h1 := hD_deg_err u
    have h2 := hNH_a u
    have htr := abs_sub_le ((D u).card : ℝ) (((NH u).card : ℝ) / 2) (a u : ℝ)
    have hμ2 : μ ^ 2 = (1 : ℝ) / 100000000000000 := by rw [hμ_eq]; norm_num
    have hdiff : |((D u).card : ℝ) - (a u : ℝ)| ≤ (b : ℝ) := by
      have hsum : p ^ 4 * (n : ℝ) / 100000000000000000 + (p ^ 4 * μ ^ 2 / 1000) * (n : ℝ) ≤ (b : ℝ) := by
        nlinarith only [hb_ge, hn_floor, hμ2]
      linarith only [htr, h1, h2, ht_small, hsum]
    obtain ⟨hl, hr⟩ := abs_le.mp hdiff
    constructor
    · exact_mod_cast (by linarith only [hr] : ((D u).card : ℝ) ≤ (a u : ℝ) + (b : ℝ))
    · exact_mod_cast (by linarith only [hl] : (a u : ℝ) ≤ ((D u).card : ℝ) + (b : ℝ))
  have hD_2paths : ∀ x y : Fin n, x ≠ y →
      2 * (b + 2 * M) + n * b / M < (univ.filter fun z => z ∈ D x ∧ y ∈ D z).card := by
    intro x y hxy
    have hp1 := (abs_lt.mp (hD_paths x y hxy)).1
    have hco := (hNH_codeg x y hxy).1
    rw [hH_nf x, hH_nf y] at hp1
    have hM_low : 0.09 * p ^ 2 * μ ^ 2 * (n : ℝ) ≤ (M : ℝ) := by
      nlinarith only [hM_ge, hn_floor, hp4_le_p2, hμ2n]
    have hdiv_le : ((n * b / M : ℕ) : ℝ) ≤ (n : ℝ) * (b : ℝ) / (M : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hM_pos)]
      exact_mod_cast Nat.div_mul_le_self (n * b) M
    have hnbM : (n : ℝ) * (b : ℝ) / (M : ℝ) ≤ (1 : ℝ) / 18 * p ^ 2 * (n : ℝ) := by
      rw [div_le_iff₀ (by exact_mod_cast hM_pos)]
      have h1 : (n : ℝ) * (b : ℝ) ≤ (n : ℝ) * (p ^ 4 * μ ^ 2 * (n : ℝ) / 200) :=
        mul_le_mul_of_nonneg_left hb_le hnpos.le
      have h2 : (1 : ℝ) / 18 * p ^ 2 * (n : ℝ) * (0.09 * p ^ 2 * μ ^ 2 * (n : ℝ)) ≤
          (1 : ℝ) / 18 * p ^ 2 * (n : ℝ) * (M : ℝ) :=
        mul_le_mul_of_nonneg_left hM_low (by positivity)
      have h3 : (n : ℝ) * (p ^ 4 * μ ^ 2 * (n : ℝ) / 200) =
          (1 : ℝ) / 18 * p ^ 2 * (n : ℝ) * (0.09 * p ^ 2 * μ ^ 2 * (n : ℝ)) := by ring
      linarith only [h1, h2, h3]
    have hμ2_le : μ ^ 2 ≤ (1 : ℝ) / 100 := by rw [hμ_eq]; norm_num
    have hreal : ((2 * (b + 2 * M) + n * b / M : ℕ) : ℝ) <
        ((univ.filter fun z => z ∈ D x ∧ y ∈ D z).card : ℝ) := by
      have hcast : ((2 * (b + 2 * M) + n * b / M : ℕ) : ℝ) =
          2 * ((b + 2 * M : ℕ) : ℝ) + ((n * b / M : ℕ) : ℝ) := by push_cast; ring
      rw [hcast]
      have hB_tiny : 2 * ((b + 2 * M : ℕ) : ℝ) ≤ 0.01 * p ^ 2 * (n : ℝ) := by
        nlinarith only [hB_le, hμ2_le, hp2n_nn]
      have ht_tiny : t ≤ 0.01 * p ^ 2 * (n : ℝ) := by
        nlinarith only [ht_small, hp4_le_p2, hμ2_le, hp2n_nn, hμ2n]
      linarith only [hp1, hco, hdiv_le, hnbM, hB_tiny, ht_tiny, hp2n_nn]
    exact_mod_cast hreal
  obtain ⟨E, hE_asym, hE_sub, hE_deg, hE_touch⟩ :=
    hRepair n D a b M hM_pos hD_asym hD_total hD_close hD_2paths
  have hE_in_H : ∀ u v : Fin n, v ∈ E u → H.Adj u v := fun u v hv => (hD_cover u v).mp (hE_sub u v hv)
  have hE_in_NH : ∀ u v : Fin n, v ∈ E u → v ∈ NH u := fun u v hv => hH_adj_NH u v (hE_in_H u v hv)
  refine ⟨E, hE_asym, hE_in_H, fun u => (ha_def u).symm.trans (hE_deg u).symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    have hD_m : |((D u).card : ℝ) - p * (n : ℝ) / 2| + ((b + 2 * M : ℕ) : ℝ) ≤
        p * (p * (n : ℝ) / 2) := by
      have h1 := hD_deg_err u
      have h2 := hNH_deg u
      have htr := abs_sub_le ((D u).card : ℝ) (((NH u).card : ℝ) / 2) (p * (n : ℝ) / 2)
      have hhalf : |((NH u).card : ℝ) / 2 - p * (n : ℝ) / 2| ≤ p ^ 2 * (n : ℝ) / 2000000000000000 := by
        have : ((NH u).card : ℝ) / 2 - p * (n : ℝ) / 2 = (((NH u).card : ℝ) - p * (n : ℝ)) / 2 := by ring
        rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith only [h2]
      have hμ2 : μ ^ 2 ≤ (1 : ℝ) / 100 := by rw [hμ_eq]; norm_num
      have hB_m : ((b + 2 * M : ℕ) : ℝ) ≤ 0.01 * p ^ 2 * (n : ℝ) := by
        nlinarith only [hB_le, hμ2, hp2n_nn]
      have ht_m : t ≤ 0.01 * p ^ 2 * (n : ℝ) := by
        nlinarith only [ht_small, hp4_le_p2, hμ2, hp2n_nn, hμ2n]
      linarith only [htr, h1, hhalf, hB_m, ht_m, hp2n_nn]
    simpa using stable_near u univ (hE_touch u) (by simpa using hD_m)
  · intro u k hpos
    have hkP : P k := by
      by_contra hnot; have := hw_zero u k hnot; omega
    have hD_k : |((D u ∩ A k).card : ℝ) - μ * (p * (n : ℝ) / 2)| +
        ((b + 2 * M : ℕ) : ℝ) ≤ p * (μ * (p * (n : ℝ) / 2)) := by
      have hloc := hD_local u (Sum.inr (Sum.inl k))
      simp only [L, Sum.elim_inr, Sum.elim_inl] at hloc
      rw [hH_nf u] at hloc
      have hsub := hA_one u k hkP
      have hV := hNH_V u k hkP
      have hα := hα_ge k hkP
      have hq_le : μ / α k ≤ 2 * μ := by
        rw [div_le_iff₀ (by linarith only [hα])]
        nlinarith only [hα, hμ]
      have hq_nn : 0 ≤ μ / α k := by positivity
      have hprod : (μ / α k) * (α k * p * (n : ℝ)) = μ * p * (n : ℝ) := by
        field_simp [(by linarith only [hα] : (0 : ℝ) < α k).ne']
      have htr1 := abs_sub_le ((NH u ∩ A k).card : ℝ)
        ((μ / α k) * ((NH u ∩ V k).card : ℝ)) (μ * p * (n : ℝ))
      have hmul : |(μ / α k) * ((NH u ∩ V k).card : ℝ) - μ * p * (n : ℝ)| ≤
          2 * μ * (p ^ 2 * (n : ℝ) / 20) := by
        rw [← hprod, ← mul_sub, abs_mul, abs_of_nonneg hq_nn]
        exact mul_le_mul hq_le hV (abs_nonneg _) (by positivity)
      have hNH_err : |((NH u ∩ A k).card : ℝ) / 2 - μ * (p * (n : ℝ) / 2)| ≤
          t / 2 + μ * p ^ 2 * (n : ℝ) / 20 := by
        have heq : ((NH u ∩ A k).card : ℝ) / 2 - μ * (p * (n : ℝ) / 2) =
            (((NH u ∩ A k).card : ℝ) - μ * p * (n : ℝ)) / 2 := by ring
        rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith only [htr1, hsub, hmul]
      have htr2 := abs_sub_le ((D u ∩ A k).card : ℝ)
        (((NH u ∩ A k).card : ℝ) / 2) (μ * (p * (n : ℝ) / 2))
      have hμp2n : 0 ≤ μ * p ^ 2 * (n : ℝ) := by positivity
      have hμ2_le : μ ^ 2 ≤ μ / 100 := by rw [hμ_eq]; norm_num
      have hB_k : ((b + 2 * M : ℕ) : ℝ) ≤ 0.01 * μ * p ^ 2 * (n : ℝ) := by
        nlinarith only [hB_le, hμ2_le, hp2n_nn]
      have ht_k : t ≤ 0.01 * μ * p ^ 2 * (n : ℝ) := by
        nlinarith only [ht_small, hp4_le_p2, hμ2_le, hp2n_nn, hμ2n]
      linarith only [htr2, hloc, hNH_err, hB_k, ht_k, hμp2n]
    exact stable_near u (A k) (hE_touch u) hD_k
  · intro u y hy
    exact hA_row u y (hE_in_NH u y hy)
  · intro u k l hkl hkpos hlpos
    have hkP : P k := by by_contra hnot; have := hw_zero u k hnot; omega
    have hlP : P l := by by_contra hnot; have := hw_zero u l hnot; omega
    rw [Finset.inter_assoc]
    have hD_kl : |((D u ∩ (A k ∩ A l)).card : ℝ) - μ ^ 2 * (p * (n : ℝ) / 2)| +
        ((b + 2 * M : ℕ) : ℝ) ≤ p * (μ ^ 2 * (p * (n : ℝ) / 2)) := by
      have hloc := hD_local u (Sum.inr (Sum.inr (k, l)))
      simp only [L, Sum.elim_inr] at hloc
      rw [hH_nf u] at hloc
      have hsub := hA_two u k l hkl hkP hlP
      have hVV := hNH_VV u k l hkl hkP hlP
      have hαk := hα_ge k hkP
      have hαl := hα_ge l hlP
      have hqk_le : μ / α k ≤ 2 * μ := by
        rw [div_le_iff₀ (by linarith only [hαk])]; nlinarith only [hαk, hμ]
      have hql_le : μ / α l ≤ 2 * μ := by
        rw [div_le_iff₀ (by linarith only [hαl])]; nlinarith only [hαl, hμ]
      have hqk_nn : 0 ≤ μ / α k := by positivity
      have hql_nn : 0 ≤ μ / α l := by positivity
      have hqq_le : (μ / α k) * (μ / α l) ≤ 4 * μ ^ 2 := by
        nlinarith only [hqk_le, hql_le, hqk_nn, hql_nn, hμ]
      have hprod : (μ / α k) * (μ / α l) * (α k * α l * p * (n : ℝ)) = μ ^ 2 * p * (n : ℝ) := by
        field_simp [(by linarith only [hαk] : (0 : ℝ) < α k).ne',
          (by linarith only [hαl] : (0 : ℝ) < α l).ne']
      have htr1 := abs_sub_le ((NH u ∩ A k ∩ A l).card : ℝ)
        ((μ / α k) * (μ / α l) * ((NH u ∩ V k ∩ V l).card : ℝ)) (μ ^ 2 * p * (n : ℝ))
      have hmul : |(μ / α k) * (μ / α l) * ((NH u ∩ V k ∩ V l).card : ℝ) -
          μ ^ 2 * p * (n : ℝ)| ≤ 4 * μ ^ 2 * (p ^ 2 * (n : ℝ) / 40) := by
        rw [← hprod, ← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg hqk_nn hql_nn)]
        exact mul_le_mul hqq_le hVV (abs_nonneg _) (by positivity)
      have hNH_err : |((NH u ∩ (A k ∩ A l)).card : ℝ) / 2 -
          μ ^ 2 * (p * (n : ℝ) / 2)| ≤ t / 2 + μ ^ 2 * p ^ 2 * (n : ℝ) / 20 := by
        rw [← Finset.inter_assoc]
        have heq : ((NH u ∩ A k ∩ A l).card : ℝ) / 2 - μ ^ 2 * (p * (n : ℝ) / 2) =
            (((NH u ∩ A k ∩ A l).card : ℝ) - μ ^ 2 * p * (n : ℝ)) / 2 := by ring
        rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith only [htr1, hsub, hmul]
      have htr2 := abs_sub_le ((D u ∩ (A k ∩ A l)).card : ℝ)
        (((NH u ∩ (A k ∩ A l)).card : ℝ) / 2) (μ ^ 2 * (p * (n : ℝ) / 2))
      have hμ2p2n : 0 ≤ μ ^ 2 * p ^ 2 * (n : ℝ) := by positivity
      have ht_kl : t ≤ 0.01 * μ ^ 2 * p ^ 2 * (n : ℝ) := by
        nlinarith only [ht_small, hp4_le_p2, hμ2n]
      linarith only [htr2, hloc, hNH_err, hB_le, ht_kl, hμ2p2n]
    exact stable_near u (A k ∩ A l) (hE_touch u) hD_kl
  · intro u v huv
    have hsub : E u ∩ E v ⊆ NH u ∩ NH v := by
      intro z hz
      rw [Finset.mem_inter] at hz ⊢
      exact ⟨hE_in_NH u z hz.1, hE_in_NH v z hz.2⟩
    have hcard : ((E u ∩ E v).card : ℝ) ≤ ((NH u ∩ NH v).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact hcard.trans (hNH_codeg u v huv).2
  · intro k y hy
    have hyV : y ∈ V k := hA_sub_V k hy
    have hle : (∑ u : Fin n, if y ∈ E u then (w u k : ℝ) else 0) ≤
        ∑ u ∈ NH y, (w u k : ℝ) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)
      intro u hu
      have hyEu : y ∈ E u := (Finset.mem_filter.mp hu).2
      exact hH_adj_NH y u (hE_in_H u y hyEu).symm
    have hrew : 10 * p ^ 2 * (n : ℝ) / μ = 100000000 * p ^ 2 * (n : ℝ) := by rw [hμ_eq]; ring
    rw [hrew]
    exact hle.trans (hin_V k y hyV)

end Helpers

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R2_H1_R1.H1 := by
  intro hPack hOrient hSub hRepair
  let μ : ℝ := 1 / 10000000
  have hμ : 0 < μ := by norm_num [μ]
  have hμ1 : μ ≤ 1 := by norm_num [μ]
  refine ⟨μ, hμ, hμ1, ?_⟩
  intro q hq
  obtain ⟨p, ⟨hp0, hplt⟩, c₀, hc₀, hpackN⟩ := hPack (min q (1 / 2)) (lt_min hq (by norm_num))
  have hpq : p < q := lt_of_lt_of_le hplt (min_le_left _ _)
  have hphalf : p < 1 / 2 := lt_of_lt_of_le hplt (min_le_right _ _)
  refine ⟨p, ⟨hp0, hpq⟩, ?_⟩
  intro d hd
  let c : ℝ := min c₀ (min d (p ^ 3 * μ ^ 2 / 320))
  have hc : 0 < c := lt_min hc₀ (lt_min hd (by positivity))
  have hc_le_c0 : c ≤ c₀ := min_le_left _ _
  have hc_le_d : c ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have hc_le_hoeff : c ≤ p ^ 3 * μ ^ 2 / 320 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c, hc, ?_⟩
  have hN_big : ∀ᶠ n : ℕ in atTop,
      100 ≤ n ∧ (1 : ℝ) ≤ p ^ 4 * μ ^ 2 * (n : ℝ) / 1000 ∧
      Real.sqrt (3 * (n : ℝ) * Real.log (n : ℝ)) ≤ (p ^ 4 * μ ^ 2 / 1000) * (n : ℝ) := by
    have h1 : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ p ^ 4 * μ ^ 2 * (n : ℝ) / 1000 := by
      filter_upwards [eventually_ge_atTop (Nat.ceil (1000 / (p ^ 4 * μ ^ 2)))] with n hn
      have hceil : 1000 / (p ^ 4 * μ ^ 2) ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
      have hden : 0 < p ^ 4 * μ ^ 2 := by positivity
      rw [div_le_iff₀ hden, mul_comm] at hceil
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000)]
      linarith only [hceil]
    filter_upwards [eventually_ge_atTop 100, h1,
      sqrt_three_n_log_le (by positivity : (0 : ℝ) < p ^ 4 * μ ^ 2 / 1000)] with n hn1 hn2 hn3
    exact ⟨hn1, hn2, hn3⟩
  filter_upwards [hpackN, hN_big] with n hpack ⟨hn100, hn_floor, ht_small⟩
  intro T J hT hJ hJcard hJleaves
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hT0 : ∀ k ∈ Set.Icc 2 n, (T k).IsTree ∧ ((T k).maxDegree : ℝ) ≤ c₀ * n / Real.log n := by
    intro k hk
    refine ⟨(hT k hk).1, (hT k hk).2.trans ?_⟩
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc_le_c0 hnpos.le) hlog_pos.le
  obtain ⟨C, par, f, hpar, hdisj, hC_out, hNH_deg, hNH_a, hNH_codeg, hNH_V, hNH_VV, hsum_V, hmass, hin_V⟩ :=
    hpack T J hT0 hJ hJcard hJleaves
  let S := Set.Icc 2 n
  let G (k : S) := ((T k).induce (C k)).map (f k)
  let w (u : Fin n) (k : S) := Nat.card {x : {v : Fin k // v ∉ C k} // f k (par k x) = u}
  let a (u : Fin n) := ∑ k, w u k
  let NH (u : Fin n) := univ.filter (fun v => u ≠ v ∧ ∀ k : S, ¬ (G k).Adj u v)
  let V (k : S) := (univ : Finset (Fin n)) \ univ.image (f k)
  let α (k : S) := ((V k).card : ℝ) / (n : ℝ)
  let H : SimpleGraph (Fin n) := {
    Adj := fun u v => u ≠ v ∧ ∀ k : S, ¬ (G k).Adj u v
    symm := ⟨by rintro u v ⟨hne, hall⟩; exact ⟨hne.symm, fun k hvu => hall k hvu.symm⟩⟩
    loopless := ⟨by rintro u ⟨hne, _⟩; exact hne rfl⟩
  }
  have hH_nf : ∀ (u : Fin n) {inst : Fintype (H.neighborSet u)},
      @SimpleGraph.neighborFinset (Fin n) H u inst = NH u := by
    intro u inst; ext v; simp [H, NH]
  have hH_deg : ∀ u : Fin n, H.degree u = (NH u).card := by
    intro u; rw [← H.card_neighborFinset_eq_degree, hH_nf]
  have hH_edges : H.edgeFinset.card = ∑ u : Fin n, a u := by
    convert leftover_edge_count T (fun k hk => (hT k hk).1) C par f hpar hdisj H (fun _ _ => Iff.rfl)
  -- Auxiliary bounds for k in J vs k not in J
  have hw_zero_notJ : ∀ (u : Fin n) (k : S), k.val ∉ J → w u k = 0 := by
    intro u k hk
    have hCu : C k = Set.univ := hC_out k hk
    have : IsEmpty {x : {v : Fin k // v ∉ C k} // f k (par k x) = u} :=
      ⟨fun x => x.val.property ((Set.ext_iff.mp hCu x.val.val).mpr (Set.mem_univ _))⟩
    dsimp [w]
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
  have hα_ge : ∀ k : S, k.val ∈ J → (1 : ℝ) / 2 ≤ α k := by
    intro k hk
    have hk_le : k.val ≤ n / 2 := (Finset.mem_Icc.mp (hJ hk)).2
    have himg_le : (univ.image (f k)).card ≤ k.val := by
      calc
        (univ.image (f k)).card = (univ : Finset (C k)).card :=
          Finset.card_image_of_injective _ (f k).injective
        _ = Fintype.card (C k) := Finset.card_univ
        _ ≤ Fintype.card (Fin k) := Fintype.card_subtype_le _
        _ = k.val := Fintype.card_fin k.val
    have hV_card : n - k.val ≤ (V k).card := by
      have hsub : univ.image (f k) ⊆ (univ : Finset (Fin n)) := subset_univ _
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin]
      omega
    have h2V : n ≤ 2 * (V k).card := by omega
    have h2V' : (n : ℝ) ≤ 2 * ((V k).card : ℝ) := by exact_mod_cast h2V
    dsimp [α]
    rw [div_le_div_iff₀ (by norm_num) hnpos]
    linarith
  have hw_cap_c : ∀ (u : Fin n) (k : S), (w u k : ℝ) ≤ c * (n : ℝ) / Real.log (n : ℝ) := by
    intro u k
    have h1 : (w u k : ℝ) ≤ ((T k).maxDegree : ℝ) := by
      exact_mod_cast weight_le_maxDegree k.property.1 (T k) (hT k k.property).1 (C k) (par k) (hpar k) (f k) u
    exact h1.trans (hT k k.property).2
  have hw_cap_d : ∀ (u : Fin n) (k : S), (w u k : ℝ) ≤ d * (n : ℝ) / Real.log (n : ℝ) := fun u k =>
    (hw_cap_c u k).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc_le_d hnpos.le) hlog_pos.le)
  have hp2_le_p : p ^ 2 ≤ p := by nlinarith only [hp0, hphalf]
  have hp4_le_p2 : p ^ 4 ≤ p ^ 2 := by nlinarith only [hp0, hphalf, hp2_le_p]
  have hp4_le_p : p ^ 4 ≤ p := hp4_le_p2.trans hp2_le_p
  have ha_le : ∀ u : Fin n, (a u : ℝ) ≤ p * (n : ℝ) := by
    intro u
    have h1 := (abs_le.mp (hNH_deg u)).2
    have h2 := (abs_le.mp (hNH_a u)).1
    nlinarith only [h1, h2, hp0, hphalf, hp2_le_p, hp4_le_p, hnpos]
  -- Step 1: Random subsampling of A k for k in J
  let K := {k : S // k.val ∈ J}
  let qK (k : K) : ℝ := μ / α k.val
  let t : ℝ := Real.sqrt (3 * (n : ℝ) * Real.log (n : ℝ))
  let t₂ : ℝ := p ^ 2 * μ * (n : ℝ) / 8
  let S₂ : ℝ := c * p * (n : ℝ) ^ 2 / Real.log (n : ℝ)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have ht2_pos : 0 < t₂ := by positivity
  have hS2_pos : 0 < S₂ := by positivity
  have hqK_bnd : ∀ k : K, 0 ≤ qK k ∧ qK k ≤ 1 := by
    intro k
    have hα := hα_ge k.val k.property
    constructor
    · dsimp [qK]; positivity
    · dsimp [qK]
      rw [div_le_one (by linarith only [hα])]
      have hμ_half : μ ≤ 1 / 2 := by norm_num [μ]
      exact hμ_half.trans hα
  have hsum_wsq : ∀ u : Fin n, (∑ k : K, ((w u k.val : ℝ)) ^ 2) ≤ S₂ := by
    intro u
    have hterm : ∀ k : K, ((w u k.val : ℝ)) ^ 2 ≤ (c * (n : ℝ) / Real.log (n : ℝ)) * (w u k.val : ℝ) := by
      intro k
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hw_cap_c u k.val) (Nat.cast_nonneg _)
    have hsub_sum : (∑ k : K, (w u k.val : ℝ)) ≤ (a u : ℝ) := by
      have ha_eq : (a u : ℝ) = ∑ k : S, (w u k : ℝ) := by simp [a]
      rw [ha_eq]
      calc
        (∑ k : K, (w u k.val : ℝ)) = ∑ k ∈ univ.filter (fun k : S => k.val ∈ J), (w u k : ℝ) := by
          refine Finset.sum_bij (fun k _ => k.val)
            (fun k _ => mem_filter.mpr ⟨mem_univ _, k.property⟩)
            (fun a _ b _ h => Subtype.ext h)
            (fun b hb => ⟨⟨b, (mem_filter.mp hb).2⟩, mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        _ ≤ ∑ k : S, (w u k : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)
    calc
      (∑ k : K, ((w u k.val : ℝ)) ^ 2)
        ≤ ∑ k : K, (c * (n : ℝ) / Real.log (n : ℝ)) * (w u k.val : ℝ) :=
          Finset.sum_le_sum (fun k _ => hterm k)
      _ = (c * (n : ℝ) / Real.log (n : ℝ)) * ∑ k : K, (w u k.val : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ (c * (n : ℝ) / Real.log (n : ℝ)) * (p * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (hsub_sum.trans (ha_le u)) (by positivity)
      _ = S₂ := by dsimp [S₂]; ring
  have hK_card_le : Fintype.card K ≤ n := by
    calc
      Fintype.card K ≤ Fintype.card S := Fintype.card_subtype_le _
      _ = (Finset.Icc 2 n).card := by
        have : Fintype.card S = (Finset.Icc 2 n).card := by
          rw [← Finset.card_univ]
          exact Finset.card_bij (fun (k : S) _ => k.val)
            (fun k _ => Finset.mem_Icc.mpr k.property)
            (fun a _ b _ h => Subtype.ext h)
            (fun b hb => ⟨⟨b, Finset.mem_Icc.mp hb⟩, mem_univ _, rfl⟩)
        exact this
      _ ≤ n := by rw [Nat.card_Icc]; omega
  have hexp_t : Real.exp (-2 * t ^ 2 / (n : ℝ)) = ((n : ℝ) ^ 6)⁻¹ := by
    have h1 : -2 * t ^ 2 / (n : ℝ) = -t ^ 2 / ((n : ℝ) / 2) := by ring
    rw [h1]
    exact exp_neg_six_log n (by omega)
  have hexp_t2 : Real.exp (-2 * t₂ ^ 2 / S₂) ≤ ((n : ℝ) ^ 10)⁻¹ := by
    have hratio : 10 * Real.log (n : ℝ) ≤ 2 * t₂ ^ 2 / S₂ := by
      have hrew : 2 * t₂ ^ 2 / S₂ = (p ^ 3 * μ ^ 2 / (32 * c)) * Real.log (n : ℝ) := by
        dsimp [t₂, S₂]
        field_simp [hnpos.ne', hlog_pos.ne', hc.ne', hp0.ne']
        ring
      rw [hrew]
      have hge10 : (10 : ℝ) ≤ p ^ 3 * μ ^ 2 / (32 * c) := by
        rw [le_div_iff₀ (by positivity)]
        have h320 : 320 * c ≤ p ^ 3 * μ ^ 2 := by
          have h := mul_le_mul_of_nonneg_left hc_le_hoeff (by norm_num : (0 : ℝ) ≤ 320)
          rwa [mul_div_cancel₀ _ (by norm_num : (320 : ℝ) ≠ 0)] at h
        rw [show (10 : ℝ) * (32 * c) = 320 * c by ring]
        exact h320
      exact mul_le_mul_of_nonneg_right hge10 hlog_pos.le
    calc
      Real.exp (-2 * t₂ ^ 2 / S₂) ≤ Real.exp (-(10 * Real.log (n : ℝ))) := by
        apply Real.exp_le_exp.mpr
        rw [show -2 * t₂ ^ 2 / S₂ = -(2 * t₂ ^ 2 / S₂) by ring]
        linarith only [hratio]
      _ = ((n : ℝ) ^ 10)⁻¹ := by
        rw [Real.exp_neg, show 10 * Real.log (n : ℝ) = Real.log ((n : ℝ) ^ 10) by rw [Real.log_pow]; ring,
          Real.exp_log (by positivity)]
  have hSub_budget :
      ((n * Fintype.card K + n * (Fintype.card K * Fintype.card K) : ℕ) : ℝ) *
        2 * Real.exp (-2 * t ^ 2 / (n : ℝ)) +
      ((n * n : ℕ) : ℝ) * 2 * Real.exp (-2 * t₂ ^ 2 / S₂) < 1 := by
    rw [hexp_t]
    exact sub_budget_arith hn100 hK_card_le hexp_t2
  obtain ⟨AK, hAK_sub, hAK_one, hAK_two, hAK_sum⟩ :=
    hSub n K (fun k => V k.val) NH (fun u k => (w u k.val : ℝ)) qK t t₂ S₂
      hqK_bnd hsum_wsq (by omega) hS2_pos ht_pos ht2_pos hSub_budget
  let A (k : S) : Finset (Fin n) := if hk : k.val ∈ J then AK ⟨k, hk⟩ else ∅
  have hA_sub_V : ∀ k : S, A k ⊆ V k := by
    intro k
    by_cases hk : k.val ∈ J
    · simp only [A, dif_pos hk]; exact hAK_sub ⟨k, hk⟩
    · simp only [A, dif_neg hk]; exact empty_subset _
  have hA_avoid : ∀ (k : S) (y : C k), f k y ∉ A k := by
    intro k y hy
    have hmemV := hA_sub_V k hy
    exact (Finset.mem_sdiff.mp hmemV).2 (Finset.mem_image.mpr ⟨y, mem_univ _, rfl⟩)
  -- Step 2-4: Delegate orientation, repair, and final estimate assembly
  have hScard : Fintype.card S ≤ n - 1 := by
    rw [← Finset.card_univ]
    have hbij : (univ : Finset S).card = (Finset.Icc 2 n).card :=
      Finset.card_bij (fun (k : S) _ => k.val)
        (fun k _ => Finset.mem_Icc.mpr k.property)
        (fun a _ b _ h => Subtype.ext h)
        (fun b hb => ⟨⟨b, Finset.mem_Icc.mp hb⟩, mem_univ _, rfl⟩)
    rw [hbij, Nat.card_Icc]
    omega
  have hA_one : ∀ u (k : S), k.val ∈ J →
      |((NH u ∩ A k).card : ℝ) - (μ / α k) * ((NH u ∩ V k).card : ℝ)| < t := by
    intro u k hk
    have h := hAK_one u ⟨k, hk⟩
    simpa only [A, dif_pos hk, qK] using h
  have hA_two : ∀ u (k l : S), k ≠ l → k.val ∈ J → l.val ∈ J →
      |((NH u ∩ A k ∩ A l).card : ℝ) - (μ / α k) * (μ / α l) * ((NH u ∩ V k ∩ V l).card : ℝ)| < t := by
    intro u k l hkl hk hl
    have hklK : (⟨k, hk⟩ : K) ≠ ⟨l, hl⟩ := fun h => hkl (congrArg Subtype.val h)
    have h := hAK_two u ⟨k, hk⟩ ⟨l, hl⟩ hklK
    simpa only [A, dif_pos hk, dif_pos hl, qK] using h
  have hA_row : ∀ u y, y ∈ NH u →
      |(∑ k : S, if y ∈ A k then (w u k : ℝ) else 0) - μ * (p * (n : ℝ) / 2)| ≤
        p * (μ * (p * (n : ℝ) / 2)) := by
    intro u y hyNH
    have hsum_eq : (∑ k : S, if y ∈ A k then (w u k : ℝ) else 0) =
        ∑ k : K, if y ∈ AK k then (w u k.val : ℝ) else 0 :=
      sum_subtype_of_zero (fun k : S => k.val ∈ J)
        (fun k => if y ∈ A k then (w u k : ℝ) else 0)
        (fun k => if y ∈ AK k then (w u k.val : ℝ) else 0)
        (fun k hk => by simp [A, hk])
        (fun k => by simp [A, k.property])
    have hexp_eq : (∑ k : K, if y ∈ V k.val then qK k * (w u k.val : ℝ) else 0) =
        μ * ∑ k : S, if k.val ∈ J ∧ y ∈ V k then (w u k : ℝ) / α k else 0 := by
      rw [Finset.mul_sum]
      symm
      exact sum_subtype_of_zero (fun k : S => k.val ∈ J)
        (fun k => μ * if k.val ∈ J ∧ y ∈ V k then (w u k : ℝ) / α k else 0)
        (fun k => if y ∈ V k.val then qK k * (w u k.val : ℝ) else 0)
        (fun k hk => by simp [hk])
        (fun k => by
          by_cases hyV : y ∈ V k.val
          · simp only [hyV, k.property, and_self, if_true, qK]; ring
          · simp [hyV])
    rw [hsum_eq]
    have h1 := hAK_sum u y
    have h2 : |(∑ k : S, if k.val ∈ J ∧ y ∈ V k then (w u k : ℝ) / α k else 0) -
        p * (n : ℝ) / 2| ≤ p ^ 2 * (n : ℝ) / 8 := hsum_V u y hyNH
    have htr := abs_sub_le (∑ k : K, if y ∈ AK k then (w u k.val : ℝ) else 0)
      (∑ k : K, if y ∈ V k.val then qK k * (w u k.val : ℝ) else 0) (μ * (p * (n : ℝ) / 2))
    have h3 : |(∑ k : K, if y ∈ V k.val then qK k * (w u k.val : ℝ) else 0) -
        μ * (p * (n : ℝ) / 2)| ≤ μ * (p ^ 2 * (n : ℝ) / 8) := by
      rw [hexp_eq, ← mul_sub, abs_mul, abs_of_pos hμ]
      exact mul_le_mul_of_nonneg_left h2 hμ.le
    dsimp [t₂] at h1
    have hμp2n : 0 ≤ μ * p ^ 2 * (n : ℝ) := by positivity
    have h1' : |(∑ k : K, if y ∈ AK k then (w u k.val : ℝ) else 0) -
        ∑ k : K, if y ∈ V k.val then qK k * (w u k.val : ℝ) else 0| ≤ μ * p ^ 2 * (n : ℝ) / 8 := by
      have hring1 : p ^ 2 * μ * (n : ℝ) / 8 = μ * p ^ 2 * (n : ℝ) / 8 := by ring
      rw [hring1] at h1
      exact le_of_lt (by convert h1)
    have h3' : |(∑ k : K, if y ∈ V k.val then qK k * (w u k.val : ℝ) else 0) -
        μ * (p * (n : ℝ) / 2)| ≤ μ * p ^ 2 * (n : ℝ) / 8 := by
      have hring2 : μ * (p ^ 2 * (n : ℝ) / 8) = μ * p ^ 2 * (n : ℝ) / 8 := by ring
      rwa [hring2] at h3
    calc
      |(∑ k : K, if y ∈ AK k then (w u k.val : ℝ) else 0) - μ * (p * (n : ℝ) / 2)|
        ≤ |(∑ k : K, if y ∈ AK k then (w u k.val : ℝ) else 0) -
            ∑ k : K, if y ∈ V k.val then qK k * (w u k.val : ℝ) else 0| +
          |(∑ k : K, if y ∈ V k.val then qK k * (w u k.val : ℝ) else 0) -
            μ * (p * (n : ℝ) / 2)| := abs_sub_le _ _ _
      _ ≤ μ * p ^ 2 * (n : ℝ) / 8 + μ * p ^ 2 * (n : ℝ) / 8 := add_le_add h1' h3'
      _ ≤ p * (μ * (p * (n : ℝ) / 2)) := by
          have hring3 : p * (μ * (p * (n : ℝ) / 2)) -
              (μ * p ^ 2 * (n : ℝ) / 8 + μ * p ^ 2 * (n : ℝ) / 8) =
              μ * p ^ 2 * (n : ℝ) / 4 := by ring
          exact sub_nonneg.mp (hring3 ▸ (by positivity))
  obtain ⟨E, hE_asym, hE_in_H, hE_sum, hE_deg, hE_one, hE_row, hE_two, hE_codeg, hE_in⟩ :=
    orient_and_repair hOrient hRepair hp0 hphalf rfl hn100 hn_floor ht_pos ht_small
      (exp_neg_six_log n (by omega)) hScard H NH hH_nf
      (fun u v huv => Finset.mem_filter.mpr ⟨mem_univ _, huv⟩)
      w a (fun _ => rfl) (fun {inst} => by convert hH_edges) V α A (fun k => k.val ∈ J)
      hw_zero_notJ hα_ge hA_sub_V hNH_deg hNH_a hNH_codeg hNH_V hNH_VV hA_one hA_two hA_row hin_V
  refine ⟨C, par, f, E, A, hpar, hdisj, hE_asym, fun k u v hv => (hE_in_H u v hv).2 k, hA_avoid,
    hE_sum, hE_deg, hw_cap_d, hE_one, hE_row, hE_two, hE_codeg, ?_, hE_in⟩
  intro k
  have hrew : p * (n : ℝ) / μ = 10000000 * p * (n : ℝ) := by dsimp [μ]; ring
  rw [hrew]
  exact hmass k

end OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R2_H1_R1_H1_R2
