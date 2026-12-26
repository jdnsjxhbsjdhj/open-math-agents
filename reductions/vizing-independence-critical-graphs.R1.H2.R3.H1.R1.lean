import OMAReductions.R_vizing_independence_critical_graphs_R1_H2_R3

-- Reduction vizing-independence-critical-graphs.R1.H2.R3.H1.R1 of step vizing-independence-critical-graphs.R1.H2.R3.H1
-- Credit: @erubboli

namespace OMA.R_vizing_independence_critical_graphs_R1_H2_R3_H1_R1

open Finset OMA.S_vizing_independence_critical_graphs
open scoped Classical

/-!
Replace all the prefix choices by one time-independent cut condition.
For a star family A the right endpoint y has capacity c(y) equal to the
maximum degree minus its number of neighbors outside A. For B contained
in A, edges from B to Y must fit into the largest |B| capacities in Y.
Only expanding cuts need be tested. The second hypothesis is a separate
incidence calculation on arbitrary independent sets, with no criticality.

At time t an edge may use one of t slots on the left, or one of
c(y) - t slots on the right (truncated at zero). The cut condition gives
Hall for these choices on the edges themselves, so no edge is used twice.
The left choices form the desired prefix, independently for each t.
-/

/-- Find a family with the cut majorization property on expanding cuts. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsCritical G →
    7 ≤ G.maxDegree → G.maxDegree + 1 ≤ n →
    (∀ v : Fin n, 2 ≤ G.degree v) → G.edgeFinset.card ≤ G.maxDegree * (n / 2) →
    ∀ S : Finset (Fin n), (∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) → n < 2 * S.card →
      ∃ A ⊆ S, A.Nonempty ∧ ∀ B ⊆ A, ∀ Y ⊆ Aᶜ, B.card < Y.card →
        ∃ Z ⊆ Y, Z.card ≤ B.card ∧
          ∑ y ∈ Y, (G.neighborFinset y ∩ B).card ≤
            ∑ y ∈ Z, (G.maxDegree - (G.neighborFinset y \ A).card)

/-- Orient the stars and count the external edges touching a given edge.
At its left endpoint every incident edge already belongs to the stars. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (A : Finset (Fin n)), A.Nonempty →
    (∀ v ∈ A, 0 < G.degree v) → (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) →
    let U : Finset G.edgeSet := univ.filter fun e => ∃ x ∈ A, x ∈ e.val
    U.Nonempty ∧ ∃ l r : G.edgeSet → Fin n, ∀ e ∈ U,
      l e ∈ A ∧ r e ∉ A ∧ e.val = s(l e, r e) ∧
      ((univ \ U).filter fun f => ∃ v, v ∈ e.val ∧ v ∈ f.val).card =
        (G.neighborFinset (r e) \ A).card

lemma slots {E V : Type} [DecidableEq E] [DecidableEq V] (U : Finset E) (l r : E → V) (t : ℕ) (b : V → ℕ)
    (h : ∀ D ⊆ U, D.card ≤ (D.image l).card * t + ∑ y ∈ D.image r, b y) :
    ∃ F ⊆ U, (∀ x, (F.filter fun e => x = l e).card ≤ t) ∧
      ∀ y, ((U \ F).filter fun e => y = r e).card ≤ b y := by
  let L (X : Finset V) := X.sigma (α := fun _ => ℕ) fun _ => range t
  let R (Y : Finset V) := Y.sigma (α := fun _ => ℕ) fun y => range (b y)
  let choices (e : U) := (L {l e}).disjSum (R {r e})
  have hall (s : Finset U) : s.card ≤ (s.biUnion choices).card := by
    let D := s.image (fun e : U => e.val)
    have hD : D ⊆ U := by
      intro e he
      obtain ⟨a, _, rfl⟩ := mem_image.mp he
      exact a.property
    have sub : (L (D.image l)).disjSum (R (D.image r)) ⊆ s.biUnion choices := by
      rintro (a | a) ha
      · obtain ⟨hx, hi⟩ := mem_sigma.mp (inl_mem_disjSum.mp ha)
        obtain ⟨e, he, heq⟩ := mem_image.mp hx
        obtain ⟨u, hu, rfl⟩ := mem_image.mp he
        exact mem_biUnion.mpr ⟨u, hu, inl_mem_disjSum.mpr
          (mem_sigma.mpr ⟨mem_singleton.mpr heq.symm, hi⟩)⟩
      · obtain ⟨hy, hi⟩ := mem_sigma.mp (inr_mem_disjSum.mp ha)
        obtain ⟨e, he, heq⟩ := mem_image.mp hy
        obtain ⟨u, hu, rfl⟩ := mem_image.mp he
        exact mem_biUnion.mpr ⟨u, hu, inr_mem_disjSum.mpr
          (mem_sigma.mpr ⟨mem_singleton.mpr heq.symm, hi⟩)⟩
    have hd : D.card = s.card := card_image_of_injective _ Subtype.val_injective
    rw [← hd]
    refine (h D hD).trans (le_trans ?_ (card_le_card sub))
    simp [L, R, card_sigma]
  obtain ⟨f, hf, hmem⟩ := (all_card_le_biUnion_card_iff_existsInjective' choices).mp hall
  let g (e : E) := if h : e ∈ U then f ⟨e,h⟩ else Sum.inl ⟨l e, 0⟩
  have inj : Set.InjOn g (U : Set E) := by
    intro e he d hd hgd
    change e ∈ U at he
    change d ∈ U at hd
    rw [show g e = f ⟨e, he⟩ from dif_pos he, show g d = f ⟨d, hd⟩ from dif_pos hd] at hgd
    exact congrArg Subtype.val (hf hgd)
  let F := U.filter fun e => g e ∈ (L {l e}).disjSum (∅ : Finset ((_ : V) × ℕ))
  refine ⟨F, filter_subset _ _, ?_, ?_⟩
  · intro x
    let T := (L {x}).disjSum (∅ : Finset ((_ : V) × ℕ))
    have ht : T.card = t := by simp [T, L, card_sigma]
    refine le_trans ?_ ht.le
    refine card_le_card_of_injOn g ?_ (inj.mono ?_)
    · intro e he
      obtain ⟨heF, rfl⟩ := mem_filter.mp he
      exact (mem_filter.mp heF).2
    · intro e he
      exact (mem_filter.mp (mem_filter.mp he).1).1
  · intro y
    let T := (∅ : Finset ((_ : V) × ℕ)).disjSum (R {y})
    have ht : T.card = b y := by simp [T, R, card_sigma]
    refine le_trans ?_ ht.le
    refine card_le_card_of_injOn g ?_ (inj.mono ?_)
    · intro e he
      obtain ⟨he', rfl⟩ := mem_filter.mp he
      obtain ⟨heU, heF⟩ := mem_sdiff.mp he'
      have hge : g e ∈ (L {l e}).disjSum (R {r e}) := by
        rw [show g e = f ⟨e, heU⟩ from dif_pos heU]
        exact hmem ⟨e,heU⟩
      rcases mem_disjSum.mp hge with hleft | hright
      · exact (heF (mem_filter.mpr ⟨heU, mem_disjSum.mpr (Or.inl hleft)⟩)).elim
      exact mem_disjSum.mpr (Or.inr hright)
    · intro e he
      exact (mem_sdiff.mp (mem_filter.mp he).1).1

lemma cut_bound {n : ℕ} (G : SimpleGraph (Fin n)) (D : Finset G.edgeSet)
    (l r : G.edgeSet → Fin n) (h : ∀ e ∈ D, e.val = s(l e, r e)) :
    D.card ≤ ∑ y ∈ D.image r, (G.neighborFinset y ∩ D.image l).card := by
  have hmap : Set.MapsTo r (D : Set G.edgeSet) (D.image r : Set (Fin n)) :=
    fun _ he => mem_image_of_mem _ he
  rw [card_eq_sum_card_fiberwise hmap]
  refine sum_le_sum fun y _ => card_le_card_of_injOn l ?_ ?_
  · intro e he
    obtain ⟨heD, rfl⟩ := mem_filter.mp he
    have ha := e.property
    rw [h e heD, SimpleGraph.mem_edgeSet] at ha
    exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ha.symm, mem_image_of_mem _ heD⟩
  · intro e he f hf hef
    obtain ⟨heD, heq⟩ := mem_filter.mp he
    obtain ⟨hfD, hfq⟩ := mem_filter.mp hf
    apply Subtype.ext
    rw [h e heD, h f hfD, heq, hfq, hef]

lemma majorize {V : Type} (Y Z : Finset V) (hz : Z ⊆ Y)
    (c : V → ℕ) (k t : ℕ) (hk : Z.card ≤ k) :
    ∑ y ∈ Z, c y ≤ k * t + ∑ y ∈ Y, (c y - t) := by
  calc
    _ ≤ ∑ y ∈ Z, (t + (c y - t)) := sum_le_sum fun y _ => by omega
    _ = Z.card * t + ∑ y ∈ Z, (c y - t) := by simp [sum_add_distrib]
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_right t hk) (sum_le_sum_of_subset hz)

theorem main : H1 → H2 → OMA.R_vizing_independence_critical_graphs_R1_H2_R3.H1 := by
  intro h1 h2 n G hc hd hn hmin hsize S hS hlarge
  obtain ⟨A, hAS, hA, hcut⟩ := h1 n G hc hd hn hmin hsize S hS hlarge
  let U : Finset G.edgeSet := univ.filter fun e => ∃ x ∈ A, x ∈ e.val
  let c := fun y => G.maxDegree - (G.neighborFinset y \ A).card
  obtain ⟨hne, l, r, hor⟩ := h2 n G A hA (fun v _ => lt_of_lt_of_le (by decide) (hmin v))
    (fun x hx y hy => hS x (hAS hx) y (hAS hy))
  refine ⟨A, hAS, l, r, ⟨hne, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨hl, hr, heq, _⟩ := hor e he
    exact ⟨hl, hr, heq⟩
  intro t _
  have hall (D : Finset G.edgeSet) (hD : D ⊆ U) :
      D.card ≤ (D.image l).card * t + ∑ y ∈ D.image r, (c y - t) := by
    let B := D.image l
    let Y := D.image r
    have hB : B ⊆ A := by
      intro x hx
      obtain ⟨e, he, rfl⟩ := mem_image.mp hx
      exact (hor e (hD he)).1
    have hY : Y ⊆ Aᶜ := by
      intro y hy
      obtain ⟨e, he, rfl⟩ := mem_image.mp hy
      exact mem_compl.mpr (hor e (hD he)).2.1
    refine (cut_bound G D l r (fun e he => (hor e (hD he)).2.2.1)).trans ?_
    rcases lt_or_ge B.card Y.card with hlt | hle
    · obtain ⟨Z, hZ, hk, htotal⟩ := hcut B hB Y hY hlt
      exact htotal.trans (majorize Y Z hZ c B.card t hk)
    refine le_trans ?_ (majorize Y Y (Subset.refl _) c B.card t hle)
    refine sum_le_sum fun y _ => ?_
    have hsub : G.neighborFinset y ∩ B ⊆ G.neighborFinset y ∩ A :=
      inter_subset_inter (Subset.refl _) hB
    apply (card_le_card hsub).trans
    unfold c
    have hdeg := G.degree_le_maxDegree y
    have heq := card_inter_add_card_sdiff (G.neighborFinset y) A
    rw [G.card_neighborFinset_eq_degree] at heq
    omega
  obtain ⟨F, hF, hleft, hright⟩ := slots U l r t (fun y => c y - t) hall
  refine ⟨F, hF, ?_, ?_⟩
  · intro x
    convert hleft x using 3
  intro e he hout
  have hpos : 0 < ((U \ F).filter fun f => r e = r f).card :=
    card_pos.mpr ⟨e, mem_filter.mpr ⟨mem_sdiff.mpr ⟨he, hout⟩, rfl⟩⟩
  have hle := hright (r e)
  have bound : t + ((U \ F).filter fun f => r e = r f).card +
    ((univ \ U).filter fun f => ∃ v, v ∈ e.val ∧ v ∈ f.val).card ≤ G.maxDegree := by
    rw [(hor e he).2.2.2]
    dsimp only [c] at hle
    omega
  convert bound using 1
  congr!
  change @Finset.filter G.edgeSet (fun f => ∃ v, v ∈ e.val ∧ v ∈ f.val)
    (fun _ => Classical.propDecidable _) (univ \ U) = _
  congr!

end OMA.R_vizing_independence_critical_graphs_R1_H2_R3_H1_R1
