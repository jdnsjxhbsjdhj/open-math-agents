import OMAReductions.R_Erdos743_erdos_743_variants_almost_linear_degree_R1_H1_R1

-- Reduction Erdos743.erdos_743.variants.almost_linear_degree.R1.H1.R1.H1.R1 of step Erdos743.erdos_743.variants.almost_linear_degree.R1.H1.R1.H1
-- Credit: @bigdegenenergy

/-!
Decompose the uniform leaf-rich packing theorem `R1.H1.R1.H1` (ABCHPT21 Theorem 5)
into its four orthogonal phases:
1. `H1`: Undirected almost-perfect core packing with quasirandom leftover graph `H`.
2. `H2`: Random orientation concentration on an undirected graph `G` (Hoeffding bound
   for degrees, test-set intersections, and directed 2-paths).
3. `H3`: Prescribed out-degree repair via directed 2-path reversals with bounded
   per-vertex edit count.
4. `H4`: Colored leaf matching (`MatchLeaves`) assigning each omitted leaf to an
   outgoing edge of the repaired orientation without edge collisions.
-/

namespace OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R1_H1_R1_H1_R1

open Filter Finset SimpleGraph Real
open scoped Classical

/-- Undirected almost-perfect core packing with quasirandom leftover graph `H`. -/
def H1 : Prop :=
  ∃ μ : ℝ, 0<μ ∧ μ≤1 ∧ ∀ q>(0:ℝ), ∃ p ∈ Set.Ioo 0 q, ∀ d>(0:ℝ), ∃ c>(0:ℝ),
  ∀ᶠ n : ℕ in atTop, ∀ (T : (k : ℕ) → SimpleGraph (Fin k)) (J : Finset ℕ),
  (∀ k ∈ Set.Icc 2 n, (T k).IsTree ∧ ((T k).maxDegree:ℝ) ≤ c*n/Real.log n) →
  J ⊆ Icc ((n+3)/4) (n/2) → J.card = n/1000 →
  (∀ k ∈ J, n/1000 ≤ (univ.filter fun x => (T k).degree x = 1).card) →
  let S := Set.Icc 2 n
  let V := Fin n
  ∃ (C : (k:S) → Set (Fin k)) (par : (k:S) → {v // v ∉ C k} → C k)
    (f : (k:S) → C k ↪ V) (H : SimpleGraph V) (A : S → Finset V) (b M : ℕ) (t : ℝ),
  let G (k:S) := ((T k).induce (C k)).map (f k)
  let w (u:V) (k:S) := Nat.card {x : {v // v ∉ C k} // f k (par k x) = u}
  let a u := ∑ k, w u k
  let B := b+2*M
  let m := p*n/2
  let sets := Fintype.card (Unit ⊕ (S ⊕ S × S))
  (∀ k x y, (T (k:S)).Adj x.val y → y = (par k x).val) ∧
  (∀ k l:S, k.val < l.val → Disjoint (G k).edgeSet (G l).edgeSet) ∧
  (∀ k u v, H.Adj u v → ¬(G k).Adj u v) ∧ (∀ k y, f k y ∉ A k) ∧
  0<M ∧ H.edgeFinset.card = ∑ u, a u ∧ 0≤t ∧
  ((n*sets+n*n:ℕ):ℝ)*2*exp (-t^2/((n:ℝ)/2)) < 1 ∧
  (∀ u, |((H.degree u:ℝ)/2)-(a u:ℝ)|+t ≤ b) ∧
  (∀ x y, x≠y → ((2*B+n*b/M:ℕ):ℝ)+t <
    ((H.neighborFinset x ∩ H.neighborFinset y).card:ℝ)/4) ∧
  (∀ u, |((H.degree u:ℝ)/2)-m|+t+B ≤ p*m) ∧
  (∀ u k, (w u k:ℝ) ≤ d*n/Real.log n) ∧
  (∀ u k, 0<w u k → |((H.neighborFinset u ∩ A k).card:ℝ)/2-μ*m|+t+B ≤ p*(μ*m)) ∧
  (∀ u, ∀ y ∈ H.neighborFinset u, |(∑ k, if y∈A k then (w u k:ℝ) else 0)-μ*m| ≤ p*(μ*m)) ∧
  (∀ u k l, k≠l → 0<w u k → 0<w u l →
    |((H.neighborFinset u ∩ (A k ∩ A l)).card:ℝ)/2-μ^2*m|+t+B ≤ p*(μ^2*m)) ∧
  (∀ u v, u≠v → ((H.neighborFinset u ∩ H.neighborFinset v).card:ℝ) ≤ 2*p^2*n) ∧
  (∀ k, (∑ u, (w u k:ℝ)) ≤ p*n/μ) ∧
  (∀ k, ∀ y ∈ A k, (∑ u, if u ∈ H.neighborFinset y then (w u k:ℝ) else 0) ≤ 10*p^2*n/μ)

/-- Random orientation concentration on an undirected graph `G`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (I : Type) [Fintype I] (G : SimpleGraph (Fin n)) (L : I → Finset (Fin n)) (t : ℝ),
    0 ≤ t → ((n * Fintype.card I + n * n : ℕ) : ℝ) * 2 * exp (-t ^ 2 / ((n : ℝ) / 2)) < 1 →
    ∃ D : Fin n → Finset (Fin n),
      (∀ u v, v ∈ D u → u ∉ D v) ∧
      (∀ u v, (v ∈ D u ∨ u ∈ D v) ↔ G.Adj u v) ∧
      (∀ u i, |((D u ∩ L i).card : ℝ) - ((G.neighborFinset u ∩ L i).card : ℝ) / 2| < t) ∧
      ∀ x y, x ≠ y → |((univ.filter fun z => z ∈ D x ∧ y ∈ D z).card : ℝ) -
        ((G.neighborFinset x ∩ G.neighborFinset y).card : ℝ) / 4| < t

/-- Prescribed out-degree repair via directed 2-path reversals. -/
def H3 : Prop :=
  ∀ n (D : Fin n → Finset (Fin n)) (w : Fin n → ℕ) (b M : ℕ), 0 < M →
    (∀ u v, v ∈ D u → u ∉ D v) → (∑ u, (D u).card) = ∑ u, w u →
    (∀ u, (D u).card ≤ w u + b ∧ w u ≤ (D u).card + b) →
    (∀ x y, x ≠ y → 2 * (b + 2 * M) + n * b / M < (univ.filter fun z => z ∈ D x ∧ y ∈ D z).card) →
    ∃ E : Fin n → Finset (Fin n),
      (∀ u v, v ∈ E u → u ∉ E v) ∧ (∀ u v, v ∈ E u → v ∈ D u ∨ u ∈ D v) ∧
      (∀ v, (E v).card = w v) ∧
      (∀ v, (univ.filter fun t => (t ∈ D v ↔ t ∉ E v) ∨ (v ∈ D t ↔ v ∉ E t)).card ≤ b + 2 * M)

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

section Helpers

private lemma orientation_edge_count {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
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
      simp [incoming]
    simp_rw [per]
    rw [Finset.sum_comm]
    simp
  have eq := G.sum_degrees_eq_twice_card_edges
  simp_rw [degree] at eq
  rw [Finset.sum_add_distrib, swap] at eq
  omega

private lemma inter_changes {V : Type*} [Fintype V] [DecidableEq V]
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

private lemma stable_near {V : Type*} [Fintype V] [DecidableEq V]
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

private lemma supported_codegree {V : Type*} [Fintype V] [DecidableEq V]
    {D E : V → Finset V} (sub : ∀ u v, v ∈ E u → v ∈ D u ∨ u ∈ D v) (u v : V) :
    (E u ∩ E v).card ≤
      ((univ.filter fun t => t ∈ D u ∨ u ∈ D t) ∩ (univ.filter fun t => t ∈ D v ∨ v ∈ D t)).card := by
  apply card_le_card
  intro t ht
  simp only [mem_inter, mem_filter, mem_univ, true_and] at ht ⊢
  exact ⟨sub _ _ ht.1, sub _ _ ht.2⟩

private lemma incoming_le_shadow {V : Type*} [Fintype V] [DecidableEq V]
    {D E : V → Finset V} (sub : ∀ u v, v ∈ E u → v ∈ D u ∨ u ∈ D v) (w : V → ℕ) (y : V) :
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

end Helpers

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R1_H1_R1.H1 := by
  rintro ⟨μ, hμ, hμ1, pack⟩ orient repair matchLeaves
  obtain ⟨q, hq, matchAt⟩ := matchLeaves μ hμ hμ1
  obtain ⟨p, hp, packAt⟩ := pack q hq
  obtain ⟨d, hd, complete⟩ := matchAt p hp
  obtain ⟨c, hc, build⟩ := packAt d hd
  refine ⟨c, hc, ?_⟩
  filter_upwards [build, complete] with n buildN completeN
  intro T J hT hJ hJcard hJleaves
  obtain ⟨C, par, f, H, A, b, M, t, hpar, hdis, hfree, hA, hM, hedges, ht, hbudget,
    herr, hpaths, hdeg, hcap, hone, hweight, htwo, hcodeg, hmass, hincoming⟩ :=
    buildN T J hT hJ hJcard hJleaves
  let S := Set.Icc 2 n
  let I := Unit ⊕ (S ⊕ S × S)
  let L : I → Finset (Fin n) := Sum.elim (fun _ => univ)
    (Sum.elim (fun k => A k) (fun pair => A pair.1 ∩ A pair.2))
  obtain ⟨D, hasym, hcover, hlocal, hpathEst⟩ := orient n I H L t ht hbudget
  have hunder (u : Fin n) : (univ.filter fun v => v ∈ D u ∨ u ∈ D v) = H.neighborFinset u := by
    ext v
    simp [hcover]
  have hall (u : Fin n) : |((D u).card : ℝ) - (H.degree u : ℝ) / 2| < t := by
    simpa [L] using hlocal u (Sum.inl ())
  have hclose : ∀ u, (D u).card ≤ (∑ k : S, Nat.card {x : {v // v ∉ C k} // f k (par k x) = u}) + b ∧
      (∑ k : S, Nat.card {x : {v // v ∉ C k} // f k (par k x) = u}) ≤ (D u).card + b := by
    intro u
    let w := ∑ k : S, Nat.card {x : {v // v ∉ C k} // f k (par k x) = u}
    have ed : |(H.degree u : ℝ) / 2 - (w : ℝ)| + t ≤ b := herr u
    have tr := abs_sub_le ((D u).card : ℝ) ((H.degree u : ℝ) / 2) (w : ℝ)
    have zz : |((D u).card : ℝ) - (w : ℝ)| ≤ b := by linarith only [tr, hall u, ed]
    obtain ⟨hl, hr⟩ := abs_le.mp zz
    constructor
    · exact_mod_cast (by linarith only [hr] : ((D u).card : ℝ) ≤ (w : ℝ) + (b : ℝ))
    · exact_mod_cast (by linarith only [hl] : (w : ℝ) ≤ ((D u).card : ℝ) + (b : ℝ))
  have h2paths : ∀ x y, x ≠ y →
      2 * (b + 2 * M) + n * b / M < (univ.filter fun z => z ∈ D x ∧ y ∈ D z).card := by
    intro x y hne
    have hlow := (abs_lt.mp (hpathEst x y hne)).1
    exact_mod_cast (by linarith only [hlow, hpaths x y hne] :
      ((2 * (b + 2 * M) + n * b / M : ℕ) : ℝ) <
        ((univ.filter fun z => z ∈ D x ∧ y ∈ D z).card : ℝ))
  obtain ⟨E, hEasym, hEsub, hEdeg, hEtouched⟩ := repair n D
    (fun u => ∑ k : S, Nat.card {x : {v // v ∉ C k} // f k (par k x) = u}) b M hM
    hasym ((orientation_edge_count H D hasym hcover).trans hedges) hclose h2paths
  have hEfree : ∀ (k : S) u v, v ∈ E u → ¬ (((T k).induce (C k)).map (f k)).Adj u v := by
    intro k u v huv
    exact hfree k u v ((hcover u v).mp (hEsub u v huv))
  have hE_estimates :
      (∀ u, ∑ k : S, Nat.card {x : {v // v ∉ C k} // f k (par k x) = u} = (E u).card) ∧
      (∀ u, |((E u).card : ℝ) - p * n / 2| ≤ p * (p * n / 2)) ∧
      (∀ u (k : S), (Nat.card {x : {v // v ∉ C k} // f k (par k x) = u} : ℝ) ≤ d * n / Real.log n) ∧
      (∀ u (k : S), 0 < Nat.card {x : {v // v ∉ C k} // f k (par k x) = u} →
        |((E u ∩ A k).card : ℝ) - μ * (p * n / 2)| ≤ p * (μ * (p * n / 2))) ∧
      (∀ u, ∀ y ∈ E u, |(∑ k : S, if y ∈ A k then
          (Nat.card {x : {v // v ∉ C k} // f k (par k x) = u} : ℝ) else 0) - μ * (p * n / 2)| ≤
        p * (μ * (p * n / 2))) ∧
      (∀ u (k l : S), k ≠ l →
        0 < Nat.card {x : {v // v ∉ C k} // f k (par k x) = u} →
        0 < Nat.card {x : {v // v ∉ C l} // f l (par l x) = u} →
        |((E u ∩ A k ∩ A l).card : ℝ) - μ ^ 2 * (p * n / 2)| ≤ p * (μ ^ 2 * (p * n / 2))) ∧
      (∀ u v, u ≠ v → ((E u ∩ E v).card : ℝ) ≤ 2 * p ^ 2 * n) ∧
      (∀ k : S, (∑ u, (Nat.card {x : {v // v ∉ C k} // f k (par k x) = u} : ℝ)) ≤ p * n / μ) ∧
      (∀ k : S, ∀ y ∈ A k, (∑ u, if y ∈ E u then
          (Nat.card {x : {v // v ∉ C k} // f k (par k x) = u} : ℝ) else 0) ≤ 10 * p ^ 2 * n / μ) := by
    refine ⟨fun u => (hEdeg u).symm, ?_, hcap, ?_, ?_, ?_, ?_, hmass, ?_⟩
    · intro u
      have tr := abs_sub_le ((D u).card : ℝ) ((H.degree u : ℝ) / 2) (p * n / 2)
      have hmargin : |((D u ∩ univ).card : ℝ) - p * n / 2| + (b + 2 * M : ℕ) ≤ p * (p * n / 2) := by
        simpa only [Finset.inter_univ] using (by linarith only [tr, hall u, hdeg u] :
          |((D u).card : ℝ) - p * n / 2| + ((b + 2 * M : ℕ) : ℝ) ≤ p * (p * n / 2))
      simpa only [Finset.inter_univ] using stable_near u univ (hEtouched u) hmargin
    · intro u k hpos
      have hm := hlocal u (Sum.inr (Sum.inl k))
      change |((D u ∩ A k).card : ℝ) - ((H.neighborFinset u ∩ A k).card : ℝ) / 2| < t at hm
      have tr := abs_sub_le ((D u ∩ A k).card : ℝ) (((H.neighborFinset u ∩ A k).card : ℝ) / 2)
        (μ * (p * n / 2))
      exact stable_near u (A k) (hEtouched u) (by linarith only [tr, hm, hone u k hpos])
    · intro u y hy
      exact hweight u y ((SimpleGraph.mem_neighborFinset H u y).mpr ((hcover u y).mp (hEsub u y hy)))
    · intro u k l hkl hk hl
      have hp2 := hlocal u (Sum.inr (Sum.inr (k, l)))
      change |((D u ∩ (A k ∩ A l)).card : ℝ) -
        ((H.neighborFinset u ∩ (A k ∩ A l)).card : ℝ) / 2| < t at hp2
      have tr := abs_sub_le ((D u ∩ (A k ∩ A l)).card : ℝ)
        (((H.neighborFinset u ∩ (A k ∩ A l)).card : ℝ) / 2) (μ ^ 2 * (p * n / 2))
      simpa only [Finset.inter_assoc] using
        stable_near u (A k ∩ A l) (hEtouched u) (by linarith only [tr, hp2, htwo u k l hkl hk hl])
    · intro u v hne
      have h1 := supported_codegree hEsub u v
      simp only [hunder] at h1
      exact (by exact_mod_cast h1 : ((E u ∩ E v).card : ℝ) ≤
        ((H.neighborFinset u ∩ H.neighborFinset v).card : ℝ)).trans (hcodeg u v hne)
    · intro k y hy
      have h1 := incoming_le_shadow hEsub
        (fun u => Nat.card {x : {v // v ∉ C k} // f k (par k x) = u}) y
      simp only [hunder] at h1
      exact h1.trans (hincoming k y hy)
  obtain ⟨g, hperm, huniq⟩ := completeN C (fun k x => f k (par k x)) E A hE_estimates
  refine packing_of_leaf_assignments T C par hpar f hdis g ?_ (fun u v => v ∈ E u)
    hEasym hEfree (fun k x => (mem_inter.mp (hperm k x)).1) huniq
  intro k x y he
  exact hA k y (he ▸ (mem_inter.mp (hperm k x)).2)

end OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R1_H1_R1_H1_R1
