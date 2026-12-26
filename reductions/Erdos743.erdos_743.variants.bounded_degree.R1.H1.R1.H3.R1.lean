import OMAReductions.R_Erdos743_erdos_743_variants_bounded_degree_R1_H1_R1

-- Credit: @bigdegenenergy

/-! Sub-reduction of the leaf-rich complete-host packing step (Theorem 5 of
Allen, Böttcher, Clemens, Hladký, Piguet and Taraz, arXiv:2106.11720 / 1906.11558).
Splits the proof cleanly into four modular components:
  H1: undirected almost-perfect packing of cores with quasirandom leftover H,
  H2: random orientation of H with Hoeffding concentration on out-degrees and two-paths,
  H3: prescribed-outdegree repair via directed two-edge reversals,
  H4: guest-colored leaf matching across host vertices. -/

namespace OMA.R_Erdos743_erdos_743_variants_bounded_degree_R1_H1_R1_H3_R1

open Filter Finset SimpleGraph Real
open scoped Classical

/-- Undirected almost-perfect packing of tree cores with quasirandom leftover graph H
and leaf-destination sets A. -/
def H1 : Prop :=
  ∃ μ : ℝ, 0<μ ∧ μ≤1 ∧ ∀ q>(0:ℝ), ∃ p ∈ Set.Ioo 0 q, ∀ d>(0:ℝ), ∃ c>(0:ℝ),
  ∀ᶠ n : ℕ in atTop, ∀ T : (k : ℕ) → SimpleGraph (Fin k),
  (∀ k ∈ Set.Icc 2 n, (T k).IsTree ∧ ((T k).maxDegree:ℝ) ≤ c*n/Real.log n) →
  let r := n/100000000
  r ≤ ((Icc ((n+7)/8) (7*n/8)).filter fun k => r ≤ (univ.filter fun v => (T k).degree v = 1).card).card →
  let S := Set.Icc 2 n
  let V := Fin n
  ∃ (C : (k:S) → Set (Fin k)) (par : (k:S) → {v // v ∉ C k} → C k)
    (f : (k:S) → C k ↪ V) (H : SimpleGraph V) (A : S → Finset V) (b M : ℕ) (t : ℝ),
  let G (k:S) := ((T k).induce (C k)).map (f k)
  let w (u:V) (k:S) := Nat.card {x : {v // v ∉ C k} // f k (par k x) = u}
  let a u := ∑ k, w u k
  let B := b+2*M
  let m := p*n/2
  let N u := H.neighborFinset u
  let sets := Fintype.card (Unit ⊕ (S ⊕ S × S))
  (∀ k x y, (T (k:S)).Adj x.val y → y = (par k x).val) ∧
  (∀ k l:S, k.val<l.val → Disjoint (G k).edgeSet (G l).edgeSet) ∧
  (∀ k u v, H.Adj u v → ¬(G k).Adj u v) ∧ (∀ k y, f k y ∉ A k) ∧
  0<M ∧ H.edgeFinset.card = ∑ u, a u ∧ 0≤t ∧
  ((n*sets+n*n:ℕ):ℝ)*2*exp (-t^2/((n:ℝ)/2)) < 1 ∧
  (∀ u, |((H.degree u:ℝ)/2)-(a u:ℝ)|+t ≤ b) ∧
  (∀ x y, x≠y → ((2*B+n*b/M:ℕ):ℝ)+t < ((N x ∩ N y).card:ℝ)/4) ∧
  (∀ u, |((H.degree u:ℝ)/2)-m|+t+B ≤ p*m) ∧
  (∀ u k, (w u k:ℝ) ≤ d*n/Real.log n) ∧
  (∀ u k, 0<w u k → |((N u ∩ A k).card:ℝ)/2-μ*m|+t+B ≤ p*(μ*m)) ∧
  (∀ u, ∀ y ∈ N u, |(∑ k, if y∈A k then (w u k:ℝ) else 0)-μ*m| ≤ p*(μ*m)) ∧
  (∀ u k l, k≠l → 0<w u k → 0<w u l → |((N u ∩ (A k ∩ A l)).card:ℝ)/2-μ^2*m|+t+B ≤ p*(μ^2*m)) ∧
  (∀ u v, u≠v → ((N u ∩ N v).card:ℝ) ≤ 2*p^2*n) ∧
  (∀ k, (∑ u, (w u k:ℝ)) ≤ p*n/μ) ∧
  (∀ k, ∀ y ∈ A k, (∑ u, if u∈N y then (w u k:ℝ) else 0) ≤ 10*p^2*n/μ)

/-- Random orientation of an undirected graph with concentration for out-degrees into
prescribed sets and directed two-path counts. -/
def H2 : Prop :=
  ∀ (n : ℕ) (I : Type) [Fintype I] (G : SimpleGraph (Fin n)) (L : I → Finset (Fin n)) (t : ℝ),
    0 ≤ t → ((n * Fintype.card I + n * n : ℕ) : ℝ) * 2 * Real.exp (-t ^ 2 / ((n : ℝ) / 2)) < 1 →
    ∃ D : Fin n → Finset (Fin n),
      (∀ u v, v ∈ D u → u ∉ D v) ∧
      (∀ u v, (v ∈ D u ∨ u ∈ D v) ↔ G.Adj u v) ∧
      (∀ u i, |((D u ∩ L i).card : ℝ) - ((G.neighborFinset u ∩ L i).card : ℝ) / 2| < t) ∧
      ∀ x y, x ≠ y → |((univ.filter fun z => z ∈ D x ∧ y ∈ D z).card : ℝ) -
        ((G.neighborFinset x ∩ G.neighborFinset y).card : ℝ) / 4| < t

/-- Repair oriented out-degrees to prescribed targets using directed two-path reversals
with bounded per-vertex edge-change count. -/
def H3 : Prop :=
  ∀ (n : ℕ) (D : Fin n → Finset (Fin n)) (w : Fin n → ℕ) (b M : ℕ), 0 < M →
  (∀ u v, v ∈ D u → u ∉ D v) → (∑ u, (D u).card) = ∑ u, w u →
  (∀ u, (D u).card ≤ w u + b ∧ w u ≤ (D u).card + b) →
  (∀ x y, x ≠ y → 2 * (b + 2 * M) + n * b / M < (univ.filter fun z => z ∈ D x ∧ y ∈ D z).card) →
  ∃ E : Fin n → Finset (Fin n),
    (∀ u v, v ∈ E u → u ∉ E v) ∧ (∀ u v, v ∈ E u → v ∈ D u ∨ u ∈ D v) ∧
    (∀ v, (E v).card = w v) ∧
    (∀ v, (univ.filter fun t => (t ∈ D v ↔ t ∉ E v) ∨ (v ∈ D t ↔ v ∉ E t)).card ≤ b + 2 * M)

/-- Guest-colored leaf matching across host vertices with distinct destinations per guest. -/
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

private theorem orient_edge_count {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (D : V → Finset V) (asym : ∀ u v, v ∈ D u → u ∉ D v)
    (cover : ∀ u v, (v ∈ D u ∨ u ∈ D v) ↔ G.Adj u v) :
    ∑ u, (D u).card = G.edgeFinset.card := by
  classical
  let incoming (v : V) := univ.filter (fun u => v ∈ D u)
  have degree (u : V) : G.degree u = (D u).card + (incoming u).card := by
    have eq : G.neighborFinset u = D u ∪ incoming u := by ext v; simp [incoming, cover]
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
    ((E v ∩ L).card : ℝ) ≤
      (D v ∩ L).card + (univ.filter (fun t => (t ∈ D v ↔ t ∉ E v) ∨ (v ∈ D t ↔ v ∉ E t))).card ∧
    ((D v ∩ L).card : ℝ) ≤
      (E v ∩ L).card + (univ.filter (fun t => (t ∈ D v ↔ t ∉ E v) ∨ (v ∈ D t ↔ v ∉ E t))).card := by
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

private theorem supported_codegree {V : Type*} [Fintype V] [DecidableEq V]
    {D E : V → Finset V} (sub : ∀ u v, v ∈ E u → v ∈ D u ∨ u ∈ D v) (u v : V) :
    (E u ∩ E v).card ≤
      ((univ.filter fun t => t ∈ D u ∨ u ∈ D t) ∩ (univ.filter fun t => t ∈ D v ∨ v ∈ D t)).card := by
  apply card_le_card
  intro t ht
  simp only [mem_inter, mem_filter, mem_univ, true_and] at ht ⊢
  exact ⟨sub _ _ ht.1, sub _ _ ht.2⟩

private theorem incoming_le_shadow {V : Type*} [Fintype V] [DecidableEq V]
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

private theorem stable_estimates {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K]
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
      (((univ.filter fun t => t ∈ D u ∨ u ∈ D t) ∩ (univ.filter fun t => t ∈ D v ∨ v ∈ D t)).card : ℝ) ≤
        2 * p ^ 2 * N)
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
      ((E u ∩ E v).card : ℝ) ≤
        ((univ.filter fun t => t ∈ D u ∨ u ∈ D t) ∩
          (univ.filter fun t => t ∈ D v ∨ v ∈ D t)).card).trans (codeg u v huv)
  · exact fun k y hy => (incoming_le_shadow sub (fun u => w u k) y).trans (incoming k y hy)

private theorem packing_of_leaf_assignments {n : ℕ} {S : Set ℕ}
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
  classical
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

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos743_erdos_743_variants_bounded_degree_R1_H1_R1.H3 := by
  classical
  rintro ⟨μ, hμ, hμ1, pack⟩ orient repair matchLeaves
  obtain ⟨q, hq, matchAt⟩ := matchLeaves μ hμ hμ1
  obtain ⟨p, hp, packP⟩ := pack q hq
  obtain ⟨d, hd, complete⟩ := matchAt p hp
  obtain ⟨c, hc, packN⟩ := packP d hd
  refine ⟨c, hc, ?_⟩
  filter_upwards [packN, complete] with n packN completeN
  intro T hT
  dsimp only
  intro hrich
  obtain ⟨C, par, f, H, A, b, M, t, hpar, hdis, hfree, hA, hM, hedges, nt, budget,
    err, paths, degrees, cap, one, weight, two, codeg, mass, incoming⟩ := packN T hT hrich
  let S := Set.Icc 2 n
  let I := Unit ⊕ (S ⊕ S × S)
  let L : I → Finset (Fin n) := Sum.elim (fun _ => univ)
    (Sum.elim (fun k => A k) (fun pair => A pair.1 ∩ A pair.2))
  obtain ⟨D, asym, cover, localEst, pathEst⟩ := orient n I H L t nt budget
  have underlying (u : Fin n) : (univ.filter fun v => v ∈ D u ∨ u ∈ D v) = H.neighborFinset u := by
    ext v; simp [cover]
  have all (u : Fin n) : |((D u).card : ℝ) - (H.degree u : ℝ) / 2| < t := by
    simpa [L] using localEst u (Sum.inl ())
  have member (u : Fin n) (k : S) := localEst u (Sum.inr (Sum.inl k))
  have pair (u : Fin n) (k l : S) := localEst u (Sum.inr (Sum.inr (k, l)))
  let w (u : Fin n) (k : S) := Nat.card {x : {v : Fin k // v ∉ C k} // f k (par k x) = u}
  let a (u : Fin n) := ∑ k : S, w u k
  have htotal : ∑ u, (D u).card = ∑ u, a u := (orient_edge_count H D asym cover).trans hedges
  have hclose : ∀ u, (D u).card ≤ a u + b ∧ a u ≤ (D u).card + b := by
    intro u
    have ed : |(H.degree u : ℝ) / 2 - (a u : ℝ)| + t ≤ b := err u
    have tr := abs_sub_le ((D u).card : ℝ) ((H.degree u : ℝ) / 2) (a u : ℝ)
    have zz : |((D u).card : ℝ) - (a u : ℝ)| ≤ b := by linarith only [tr, all u, ed]
    obtain ⟨left, right⟩ := abs_le.mp zz
    constructor
    · exact_mod_cast (by linarith only [right] : ((D u).card : ℝ) ≤ (a u : ℝ) + (b : ℝ))
    · exact_mod_cast (by linarith only [left] : (a u : ℝ) ≤ ((D u).card : ℝ) + (b : ℝ))
  have hpaths : ∀ x y, x ≠ y →
      2 * (b + 2 * M) + n * b / M < (univ.filter fun z => z ∈ D x ∧ y ∈ D z).card := by
    intro x y ne
    have low := (abs_lt.mp (pathEst x y ne)).1
    exact_mod_cast (by linarith only [low, paths x y ne] :
      ((2 * (b + 2 * M) + n * b / M : ℕ) : ℝ) <
        ((univ.filter fun z => z ∈ D x ∧ y ∈ D z).card : ℝ))
  obtain ⟨E, hE, hsub, hdeg, htouched⟩ := repair n D a b M hM asym htotal hclose hpaths
  have hd0 : ∀ u, |((D u).card : ℝ) - p * n / 2| + (b + 2 * M : ℕ) ≤ p * (p * n / 2) := by
    intro u
    have tr := abs_sub_le ((D u).card : ℝ) ((H.degree u : ℝ) / 2) (p * n / 2)
    have hdu := degrees u
    push_cast at hdu ⊢
    linarith only [tr, all u, hdu]
  have hone : ∀ u k, 0 < w u k →
      |((D u ∩ A k).card : ℝ) - μ * (p * n / 2)| + (b + 2 * M : ℕ) ≤ p * (μ * (p * n / 2)) := by
    intro u k pos
    have h := member u k
    change |((D u ∩ A k).card : ℝ) - ((H.neighborFinset u ∩ A k).card : ℝ) / 2| < t at h
    have tr := abs_sub_le ((D u ∩ A k).card : ℝ) (((H.neighborFinset u ∩ A k).card : ℝ) / 2)
      (μ * (p * n / 2))
    have hu := one u k pos
    push_cast at hu ⊢
    linarith only [tr, h, hu]
  have htwo : ∀ u k l, k ≠ l → 0 < w u k → 0 < w u l →
      |((D u ∩ A k ∩ A l).card : ℝ) - μ ^ 2 * (p * n / 2)| + (b + 2 * M : ℕ) ≤
        p * (μ ^ 2 * (p * n / 2)) := by
    intro u k l diff pk pl
    have h := pair u k l
    change |((D u ∩ (A k ∩ A l)).card : ℝ) - ((H.neighborFinset u ∩ (A k ∩ A l)).card : ℝ) / 2| < t at h
    rw [Finset.inter_assoc]
    have tr := abs_sub_le ((D u ∩ (A k ∩ A l)).card : ℝ)
      (((H.neighborFinset u ∩ (A k ∩ A l)).card : ℝ) / 2) (μ ^ 2 * (p * n / 2))
    have hu := two u k l diff pk pl
    push_cast at hu ⊢
    linarith only [tr, h, hu]
  have hrow : ∀ u y, y ∈ (univ.filter fun t => t ∈ D u ∨ u ∈ D t) →
      |(∑ k, if y ∈ A k then (w u k : ℝ) else 0) - μ * (p * n / 2)| ≤ p * (μ * (p * n / 2)) := by
    intro u y hy
    rw [underlying] at hy
    exact weight u y hy
  have hco : ∀ u v, u ≠ v →
      (((univ.filter fun t => t ∈ D u ∨ u ∈ D t) ∩
        (univ.filter fun t => t ∈ D v ∨ v ∈ D t)).card : ℝ) ≤ 2 * p ^ 2 * n := by
    intro u v ne
    simp only [underlying]
    exact codeg u v ne
  have hin : ∀ k, ∀ y ∈ A k,
      (∑ u, if u ∈ (univ.filter fun t => t ∈ D y ∨ y ∈ D t) then (w u k : ℝ) else 0) ≤
        10 * p ^ 2 * n / μ := by
    intro k y hy
    simp only [underlying]
    exact incoming k y hy
  obtain ⟨hdegree, hlist, hweight, hlist2, hcodegree, hweightIn⟩ :=
    stable_estimates D E w A (b + 2 * M) μ p (p * n / 2) n
      hsub htouched hd0 hone htwo hrow hco hin
  have hunused : ∀ (k : S) u v, v ∈ E u → ¬ (((T k).induce (C k)).map (f k)).Adj u v := by
    intro k u v huv hused
    rcases hsub u v huv with h | h
    · exact hfree k u v ((cover u v).mp (Or.inl h)) hused
    · exact hfree k u v ((cover u v).mp (Or.inr h)) hused
  obtain ⟨g, permitted, unique⟩ :=
    completeN C (fun k x => f k (par k x)) E A
      ⟨fun u => (hdeg u).symm, hdegree, cap, hlist, hweight, hlist2, hcodegree, mass, hweightIn⟩
  apply packing_of_leaf_assignments T C par hpar f hdis g _ (fun u v => v ∈ E u)
    hE hunused (fun k x => (mem_inter.mp (permitted k x)).1) unique
  intro k x y he
  exact hA k y (he ▸ (mem_inter.mp (permitted k x)).2)

end OMA.R_Erdos743_erdos_743_variants_bounded_degree_R1_H1_R1_H3_R1
