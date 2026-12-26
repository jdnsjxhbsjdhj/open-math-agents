import OMAReductions.R_ReconstructionConjecture_reconstruction_conjecture_R2

-- Credit: @kumagi
-- Source: https://arxiv.org/abs/1704.01454 (Farhadian, Theorem 1)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8207c8e33f2f43ffba9b20f398f03ac3242cd1ae/reductions/ReconstructionConjecture.reconstruction_conjecture.R2.lean
-- Credit: @cj-55m (extension of a card map in regular_case)

/-!
An anchor of order n-2 is an induced subgraph occurring on just one
vertex set. We represent an isomorphism to another such subgraph by
a permutation of all vertices, ignoring the omitted pair in the test.

Generalizing the fixed-shadow criterion, the anchor automorphism group
may be the product of the stabilizers of the two attachment sets. Indeed,
the discrepancy between two card maps is an anchor automorphism. Factor
it and adjust both maps to agree. Kelly's degree correspondence supplies
the edge between the omitted vertices.
-/

namespace OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R2

open SimpleGraph ReconstructionConjecture Classical
open OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2

/-- There is no unique two-vertex deletion. -/
def H1 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W], 3 ≤ Fintype.card V →
  ∀ (G : SimpleGraph V) (H : SimpleGraph W), (¬ ∃ d, G.IsRegularOfDegree d) →
  G.Connected → Gᶜ.Connected → Hypomorphic G H →
  let anchor (u v : V) := ∀ t : Equiv.Perm V, (∀ x y, x ≠ u → x ≠ v → y ≠ u → y ≠ v →
      (G.Adj (t x) (t y) ↔ G.Adj x y)) →
      (t u = u ∧ t v = v) ∨ (t u = v ∧ t v = u)
  (¬ ∃ u v, u ≠ v ∧ anchor u v) → Nonempty (G ≃g H)

/-- There is an anchor, but at each anchor the product misses an automorphism. -/
def H2 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W], 3 ≤ Fintype.card V →
  ∀ (G : SimpleGraph V) (H : SimpleGraph W), (¬ ∃ d, G.IsRegularOfDegree d) →
  G.Connected → Gᶜ.Connected → Hypomorphic G H →
  let anchor (u v : V) := ∀ t : Equiv.Perm V, (∀ x y, x ≠ u → x ≠ v → y ≠ u → y ≠ v →
      (G.Adj (t x) (t y) ↔ G.Adj x y)) →
      (t u = u ∧ t v = v) ∨ (t u = v ∧ t v = u)
  let factors (u v : V) := ∀ t : Equiv.Perm V, t u = u → t v = v →
    (∀ x y, x ≠ u → x ≠ v → y ≠ u → y ≠ v →
      (G.Adj (t x) (t y) ↔ G.Adj x y)) →
    ∃ a b : Equiv.Perm V, a.trans b = t ∧ a u = u ∧ a v = v ∧ b u = u ∧ b v = v ∧
      (∀ x y, x ≠ u → y ≠ u → (G.Adj (a x) (a y) ↔ G.Adj x y)) ∧
      (∀ x y, x ≠ v → y ≠ v → (G.Adj (b x) (b y) ↔ G.Adj x y))
  (∃ u v, u ≠ v ∧ anchor u v) →
  (∀ u v, u ≠ v → anchor u v → ¬ factors u v) → Nonempty (G ≃g H)

/-- Extend a card map to a bijection. At vertices whose full degree is
preserved, the missing adjacency is also preserved. -/
theorem extend_card {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (σ : V ≃ W) (v : V)
    (φ : G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ) :
    ∃ f : V ≃ W, f v = σ v ∧
      (∀ x y, x ≠ v → y ≠ v → (H.Adj (f x) (f y) ↔ G.Adj x y)) ∧
      (∀ x, x ≠ v → H.degree (f x) = G.degree x → (H.Adj (f x) (f v) ↔ G.Adj x v)) := by
  let f : V → W := fun u => if hu : u = v then σ v else (φ ⟨u, hu⟩ : W)
  have fv : f v = σ v := by simp [f]
  have fu : ∀ u (hu : u ≠ v), f u = φ ⟨u, hu⟩ := fun u hu => by simp [f, hu]
  have fne : ∀ u (hu : u ≠ v), f u ≠ σ v := fun u hu => by
    rw [fu u hu]
    exact (φ ⟨u, hu⟩).2
  have finj : Function.Injective f := by
    intro a b hab
    by_cases ha : a = v <;> by_cases hb : b = v
    · rw [ha, hb]
    · rw [ha] at hab
      exact absurd (hab.symm.trans fv) (fne b hb)
    · rw [hb] at hab
      exact absurd (hab.trans fv) (fne a ha)
    · rw [fu a ha, fu b hb] at hab
      have := φ.injective (Subtype.ext hab)
      exact congrArg Subtype.val this
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨finj, Fintype.card_congr σ⟩
  refine ⟨Equiv.ofBijective f hbij, fv, ?_, ?_⟩
  · intro x y hx hy
    change H.Adj (f x) (f y) ↔ G.Adj x y
    rw [fu x hx, fu y hy]
    exact φ.map_rel_iff
  · intro x hx hd
    change H.degree (f x) = G.degree x at hd
    change H.Adj (f x) (f v) ↔ G.Adj x v
    rw [fu x hx] at hd
    rw [fu x hx, fv]
    let z : ({v}ᶜ : Set V) := ⟨x, hx⟩
    have hg := induce_degree G v z
    have hh := induce_degree H (σ v) (φ z)
    have hφ := iso_degree φ z
    change H.degree (φ z) = G.degree z at hd
    change H.Adj (φ z) (σ v) ↔ G.Adj z v
    by_cases p : G.Adj z v <;> by_cases q : H.Adj (φ z) (σ v) <;>
      simp [p, q] at hg hh ⊢ <;> omega

/-- Reconstruction by alignment at a two-vertex deletion. Neither regularity
nor connectivity of the graphs is needed for this criterion. -/
theorem of_anchor {V W : Type} [Fintype V] [Fintype W] (hn : 3 ≤ Fintype.card V)
    (G : SimpleGraph V) (H : SimpleGraph W) (h : Hypomorphic G H)
    (u v : V) (huv : u ≠ v)
    (anchor : ∀ t : Equiv.Perm V, (∀ x y, x ≠ u → x ≠ v → y ≠ u → y ≠ v →
      (G.Adj (t x) (t y) ↔ G.Adj x y)) →
      (t u = u ∧ t v = v) ∨ (t u = v ∧ t v = u))
    (factors : ∀ t : Equiv.Perm V, t u = u → t v = v →
    (∀ x y, x ≠ u → x ≠ v → y ≠ u → y ≠ v →
      (G.Adj (t x) (t y) ↔ G.Adj x y)) →
    ∃ a b : Equiv.Perm V, a.trans b = t ∧ a u = u ∧ a v = v ∧ b u = u ∧ b v = v ∧
      (∀ x y, x ≠ u → y ≠ u → (G.Adj (a x) (a y) ↔ G.Adj x y)) ∧
      (∀ x y, x ≠ v → y ≠ v → (G.Adj (b x) (b y) ↔ G.Adj x y))) :
    Nonempty (G ≃g H) := by
  obtain ⟨σ, hc⟩ := h
  obtain ⟨φ⟩ := hc u
  obtain ⟨f, fu, fcard, fedge⟩ := extend_card G H σ u φ
  -- Pull the second omitted vertex back through the deck correspondence.
  let w := σ.symm (f v)
  have hw : σ w = f v := σ.apply_symm_apply _
  have hwu : w ≠ u := by
    intro he
    rw [he, ← fu] at hw
    exact huv (f.injective hw)
  obtain ⟨ψ⟩ := hc w
  obtain ⟨g, gw, gcard, _⟩ := extend_card G H σ w ψ
  let t := f.trans g.symm
  have gt (x : V) : g (t x) = f x := g.apply_symm_apply _
  have tv : t v = w := g.injective ((gt v).trans (gw.trans hw).symm)
  have avoid (x : V) (hx : x ≠ v) : t x ≠ w :=
    fun e => hx (t.injective (e.trans tv.symm))
  have ht : ∀ x y, x ≠ u → x ≠ v → y ≠ u → y ≠ v →
      (G.Adj (t x) (t y) ↔ G.Adj x y) := by
    intro x y hxu hxv hyu hyv
    have hxy := gcard (t x) (t y) (avoid x hxv) (avoid y hyv)
    rw [gt, gt] at hxy
    exact hxy.symm.trans (fcard x y hxu hyu)
  obtain ⟨tu, tv'⟩ := (anchor t ht).resolve_right (fun e => hwu (tv.symm.trans e.2))
  have wv : w = v := tv.symm.trans tv'
  have fv : f v = σ v := by rw [← hw, wv]
  have edge := fedge v huv.symm (by rw [fv]; exact deg_hyp hn G H σ hc v)
  -- Adjust the two cards by the two stabilizer factors.
  obtain ⟨a, b, hab, au, av, bu, bv, ha, hb⟩ := factors t tu tv' ht
  let k := b.trans g
  have ka (x : V) : k (a x) = f x := by
    change g ((a.trans b) x) = _
    rw [hab, gt]
  have ku : k u = f u := by simpa only [au] using ka u
  have kv : k v = f v := by simpa only [av] using ka v
  have left (x y : V) (hx : x ≠ u) (hy : y ≠ u) :
      H.Adj (k x) (k y) ↔ G.Adj x y := by
    obtain ⟨x, rfl⟩ := a.surjective x
    obtain ⟨y, rfl⟩ := a.surjective y
    have hxu : x ≠ u := fun e => hx ((congrArg a e).trans au)
    have hyu : y ≠ u := fun e => hy ((congrArg a e).trans au)
    rw [ka, ka]
    exact (fcard x y hxu hyu).trans (ha x y hxu hyu).symm
  have right (x y : V) (hx : x ≠ v) (hy : y ≠ v) :
      H.Adj (k x) (k y) ↔ G.Adj x y := by
    have hbx : b x ≠ w := fun e => hx (b.injective (e.trans (wv.trans bv.symm)))
    have hby : b y ≠ w := fun e => hy (b.injective (e.trans (wv.trans bv.symm)))
    exact (gcard _ _ hbx hby).trans (hb x y hx hy)
  refine ⟨⟨k, ?_⟩⟩
  intro x y
  by_cases xu : x = u
  · subst x
    by_cases yv : y = v
    · subst y
      rw [ku, kv, H.adj_comm, G.adj_comm]
      exact edge
    exact right u y huv yv
  by_cases yu : y = u
  · subst y
    by_cases xv : x = v
    · subst x
      rw [kv, ku]
      exact edge
    exact right x u xv huv
  exact left x y xu yu

theorem main : H1 → H2 → OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2.H2 := by
  intro h1 h2 V W _ _ hn G H nr c cc h
  let anchor (u v : V) := ∀ t : Equiv.Perm V, (∀ x y, x ≠ u → x ≠ v → y ≠ u → y ≠ v →
      (G.Adj (t x) (t y) ↔ G.Adj x y)) →
      (t u = u ∧ t v = v) ∨ (t u = v ∧ t v = u)
  by_cases has : ∃ u v, u ≠ v ∧ anchor u v
  · by_contra no
    apply no
    apply h2 hn G H nr c cc h has
    intro u v huv ha hf
    exact no (of_anchor hn G H h u v huv ha hf)
  · exact h1 hn G H nr c cc h has

end OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R2
