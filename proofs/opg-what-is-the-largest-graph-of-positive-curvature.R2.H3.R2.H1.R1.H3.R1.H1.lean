import OMAReductions.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R2_H1_R1_H3_R1

/-! Proof of step `opg-what-is-the-largest-graph-of-positive-curvature.R2.H3.R2.H1.R1.H3.R1.H1`:
section 11 of L. Ghidelli, arXiv:1708.08502v2 (lines 1967-2007, table 11.1), the charge bound for
a face of size 19, = Proposition 3.4 (vi).

The four rows of table 11.1 are *exactly* the admissible face vectors containing a 19 and a 4 or
a 5, and this is pure curvature arithmetic -- no structural lemma of section 2 is needed.  A
corner of a 19-face has degree 3, 4 or 5 (`deg_le_five`); degree 5 is impossible, degree 4 forces
`(3,3,3,19)` -- which has neither a 4 nor a 5, so the pairing vanishes there -- and degree 3
forces `(19, b, a)` with `1/a + 1/b > 1/2 - 1/19`, leaving `(3,4,19)`, `(3,5,19)`, `(4,4,19)`,
`(4,5,19)` and the vectors with no 4 and no 5 (`sec11_triple`, `sec11_vector`).

Charges (`cv = K(v) - 2/209`, exact rationals):
`(3,4,19)` gives `cv/2 = 317/5016`, `(3,5,19)` gives `cv/2 = 479/12540`, `(4,4,19)` gives
`cv = 9/209` and `(4,5,19)` gives `cv/4 = -29/16720`.  The paper's constants are
`c1 = -0.00175 < -29/16720` and `c2 = 0.038 < 479/12540`.

The estimate is the paper's, in the form that needs no cardinality bookkeeping: *every* corner
carries at least `-29/16720`, and *some* corner carries at least `479/12540`, so splitting that
one corner off the 19-term boundary sum leaves 18 terms and
`c(sigma) >= 479/12540 - 18 * 29/16720 = 35/5016 > 13/2000 = 0.0065`.  (With 19 instead of 18 the
bound would be `0.0052 < 0.0065`, which is why the paper's parity step `2L = A + B` cannot be
skipped: it is what rules out *every* corner being `(4,5,19)`.)

The positive corner is found as the paper finds it.  If some corner of `sigma` is not `(4,5,19)`
but still has a 4 or a 5 then it is one of the three positive rows and we are done; when no
corner is `(4,5,19)` at all, the hypothesis that the pairing does not vanish on `sigma` supplies
such a corner.  Otherwise we walk: a `(4,5,19)` corner has degree 3, so its two `sigma`-edges
carry its 4-face and its 5-face, one each (`sec11_split45`); hence the face across the outgoing
`sigma`-edge of a `(4,5,19)` corner has size 4 or 5 and is incident to the next corner, which
therefore has a 4 or a 5 as well.  If *every* corner were `(4,5,19)`, the sizes of the faces
across consecutive boundary edges would alternate between 4 and 5 around a cycle of odd length 19
(`sec11_parity`, through `alt_odd`), which is impossible; so some `(4,5,19)` corner is followed
by a corner that is not `(4,5,19)` but still has a 4 or a 5.

Everything before `sec11_triple` is the standard toolkit of this tree: the rotation and face
walks, the corner identity (the face vector of a boundary vertex of a face is the face itself
plus the faces across its two boundary edges at that vertex), the curvature layer
(`K(v) = 1 - deg(v)/2 + sum of the reciprocals of f(v)`, paper section 1.1), the parity engine,
and the localisation of a `finsum` over all vertices to the boundary walk of a face of size at
least twelve. -/

namespace OMA.Sec11

open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-! ### Shape lemmas for literal face vectors -/
private theorem mem_triple (p q s j : ℕ) :
    j ∈ ({p, q, s} : Multiset ℕ) ↔ (j = p ∨ j = q ∨ j = s) := by simp

private theorem mem_quad (p q s t j : ℕ) :
    j ∈ ({p, q, s, t} : Multiset ℕ) ↔ (j = p ∨ j = q ∨ j = s ∨ j = t) := by simp

private theorem triple_facts (x y z p q s : ℕ) (h : ({x, y, z} : Multiset ℕ) = {p, q, s}) :
    x + y + z = p + q + s ∧ (x = p ∨ x = q ∨ x = s) ∧ (y = p ∨ y = q ∨ y = s)
      ∧ (z = p ∨ z = q ∨ z = s) ∧ (p = x ∨ p = y ∨ p = z) ∧ (q = x ∨ q = y ∨ q = z)
      ∧ (s = x ∨ s = y ∨ s = z) := by
  have hsum := congrArg Multiset.sum h
  simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hsum
  exact ⟨by omega,
    (mem_triple p q s x).1 (by rw [← h]; simp),
    (mem_triple p q s y).1 (by rw [← h]; simp),
    (mem_triple p q s z).1 (by rw [← h]; simp),
    (mem_triple x y z p).1 (by rw [h]; simp),
    (mem_triple x y z q).1 (by rw [h]; simp),
    (mem_triple x y z s).1 (by rw [h]; simp)⟩

private theorem card_triple (x y z : ℕ) : ({x, y, z} : Multiset ℕ).card = 3 := by simp

private theorem card_quad (x y z t : ℕ) : ({x, y, z, t} : Multiset ℕ).card = 4 := by simp

private theorem count_triple (x y z j : ℕ) :
    ({x, y, z} : Multiset ℕ).count j =
      (if j = x then 1 else 0) + (if j = y then 1 else 0) + (if j = z then 1 else 0) := by
  simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
  ring

private theorem faceSize_const (r : Equiv.Perm G.Dart) (d e : G.Dart)
    (h : (faceSuccessor r).SameCycle d e) : faceSize r d = faceSize r e := by
  unfold faceSize
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun x =>
    ⟨fun hx => h.symm.trans hx, fun hx => h.trans hx⟩))

/-- A smaller face has a larger reciprocal (copied from `work/scratch-lemma2.4-induction.lean`). -/
private theorem one_div_le_inv_of_le (a m : ℕ) (ha : 0 < a) (h : a ≤ m) :
    (1 : ℚ) / (m : ℚ) ≤ (a : ℚ)⁻¹ := by
  have ha' : (0 : ℚ) < (a : ℚ) := by exact_mod_cast ha
  have hm' : (0 : ℚ) < (m : ℚ) := by
    have h0 : 0 < m := lt_of_lt_of_le ha h
    exact_mod_cast h0
  rw [one_div, inv_le_comm₀ hm' (inv_pos.mpr ha'), inv_inv]
  exact_mod_cast h

private theorem card_quint (x y z t u : ℕ) : (({x, y, z, t, u} : Multiset ℕ)).card = 5 := by simp

private theorem inv_sum_triple (x y z : ℕ) :
    ((({x, y, z} : Multiset ℕ)).map (fun j : ℕ => ((j : ℚ))⁻¹)).sum
      = (x : ℚ)⁻¹ + (y : ℚ)⁻¹ + (z : ℚ)⁻¹ := by
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
    Multiset.map_singleton, Multiset.sum_singleton]
  ring

private theorem inv_sum_quad (x y z t : ℕ) :
    ((({x, y, z, t} : Multiset ℕ)).map (fun j : ℕ => ((j : ℚ))⁻¹)).sum
      = (x : ℚ)⁻¹ + (y : ℚ)⁻¹ + (z : ℚ)⁻¹ + (t : ℚ)⁻¹ := by
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
    Multiset.map_singleton, Multiset.sum_singleton]
  ring

private theorem inv_sum_quint (x y z t u : ℕ) :
    ((({x, y, z, t, u} : Multiset ℕ)).map (fun j : ℕ => ((j : ℚ))⁻¹)).sum
      = (x : ℚ)⁻¹ + (y : ℚ)⁻¹ + (z : ℚ)⁻¹ + (t : ℚ)⁻¹ + (u : ℚ)⁻¹ := by
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
    Multiset.map_singleton, Multiset.sum_singleton]
  ring

/-- The curvature expression on a literal three-face vector. -/
private theorem curv_triple_val (x y z : ℕ) :
    (1 : ℚ) - ((({x, y, z} : Multiset ℕ)).card : ℚ) / 2
      + ((({x, y, z} : Multiset ℕ)).map (fun j : ℕ => ((j : ℚ))⁻¹)).sum
      = (x : ℚ)⁻¹ + (y : ℚ)⁻¹ + (z : ℚ)⁻¹ - 1 / 2 := by
  rw [inv_sum_triple, card_triple]
  push_cast
  ring

private theorem curv_quad_val (x y z t : ℕ) :
    (1 : ℚ) - ((({x, y, z, t} : Multiset ℕ)).card : ℚ) / 2
      + ((({x, y, z, t} : Multiset ℕ)).map (fun j : ℕ => ((j : ℚ))⁻¹)).sum
      = (x : ℚ)⁻¹ + (y : ℚ)⁻¹ + (z : ℚ)⁻¹ + (t : ℚ)⁻¹ - 1 := by
  rw [inv_sum_quad, card_quad]
  push_cast
  ring

private theorem curv_quint_val (x y z t u : ℕ) :
    (1 : ℚ) - ((({x, y, z, t, u} : Multiset ℕ)).card : ℚ) / 2
      + ((({x, y, z, t, u} : Multiset ℕ)).map (fun j : ℕ => ((j : ℚ))⁻¹)).sum
      = (x : ℚ)⁻¹ + (y : ℚ)⁻¹ + (z : ℚ)⁻¹ + (t : ℚ)⁻¹ + (u : ℚ)⁻¹ - 3 / 2 := by
  rw [inv_sum_quint, card_quint]
  push_cast
  ring



/-! ### `K(v)` from the face vector -/

/-- The instance bridge of NOTES.md: inside `curvature` the `Fintype G.Dart` instance comes from
the `classical` tactic, so the sum prints identically but is a different atom. -/
private theorem curvature_eq (r : Equiv.Perm G.Dart) (v : Fin n) :
    curvature r v = 1 - (Nat.card (G.neighborSet v) : ℚ) / 2 +
      ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v), (faceSize r d : ℚ)⁻¹ := by
  unfold curvature; congr 1

/-- **The curvature layer.**  `K(v) = 1 - |f(v)|/2 + Sum_{j in f(v)} 1/j` (paper section 1.1). -/
private theorem curvature_vector (r : Equiv.Perm G.Dart) (v : Fin n) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun d : G.Dart => d.fst = v)).val = m) :
    curvature r v = 1 - (m.card : ℚ) / 2 + (m.map (fun j : ℕ => ((j : ℚ))⁻¹)).sum := by
  classical
  have hcard : m.card = Nat.card (G.neighborSet v) := by
    rw [← hm, Multiset.card_map, Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]
    exact SimpleGraph.dart_fst_fiber_card_eq_degree (G := G) v
  have hsum : ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v), (faceSize r d : ℚ)⁻¹
      = (m.map (fun j : ℕ => ((j : ℚ))⁻¹)).sum := by
    rw [← hm, Multiset.map_map]
    rfl
  rw [curvature_eq, hsum, hcard]

/-- `K(v)` at a three-face vertex. -/
private theorem curv_triple (r : Equiv.Perm G.Dart) (v : Fin n) (x y z : ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun d : G.Dart => d.fst = v)).val
      = {x, y, z}) :
    curvature r v = (x : ℚ)⁻¹ + (y : ℚ)⁻¹ + (z : ℚ)⁻¹ - 1 / 2 := by
  rw [curvature_vector r v _ hm, curv_triple_val]

/-- `K(v)` at a four-face vertex. -/
private theorem curv_quad (r : Equiv.Perm G.Dart) (v : Fin n) (x y z t : ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun d : G.Dart => d.fst = v)).val
      = {x, y, z, t}) :
    curvature r v = (x : ℚ)⁻¹ + (y : ℚ)⁻¹ + (z : ℚ)⁻¹ + (t : ℚ)⁻¹ - 1 := by
  rw [curvature_vector r v _ hm, curv_quad_val]

/-- `K(v)` at a five-face vertex. -/
private theorem curv_quint (r : Equiv.Perm G.Dart) (v : Fin n) (x y z t u : ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun d : G.Dart => d.fst = v)).val
      = {x, y, z, t, u}) :
    curvature r v = (x : ℚ)⁻¹ + (y : ℚ)⁻¹ + (z : ℚ)⁻¹ + (t : ℚ)⁻¹ + (u : ℚ)⁻¹ - 3 / 2 := by
  rw [curvature_vector r v _ hm, curv_quint_val]

/-! ### The non-incident clause's shape -/

/-- A larger face has a smaller reciprocal. -/
private theorem inv_le_one_div_of_le (a m : ℕ) (hm : 0 < m) (h : m ≤ a) :
    (a : ℚ)⁻¹ ≤ 1 / (m : ℚ) := by
  have hm' : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
  have ha' : (0 : ℚ) < (a : ℚ) := by
    have h0 : 0 < a := lt_of_lt_of_le hm h
    exact_mod_cast h0
  rw [one_div, inv_le_comm₀ ha' (inv_pos.mpr hm'), inv_inv]
  exact_mod_cast h

/-! ### Sorted presentations of a face vector

`Multiset.sort` gives the sorted list; `List.length_eq_three/_four` (and `length_eq_five`
below) destructure it, and `List.pairwise_cons` reads off the order relations.  The coercion
`(l : Multiset N)` of a literal list is *definitionally* the multiset literal, so the
`{x, y, z}` form the rest of the development uses comes out with no extra work. -/
private theorem length_eq_five {α : Type*} {l : List α} :
    l.length = 5 ↔ ∃ a b c d e, l = [a, b, c, d, e] := by
  constructor
  · intro h
    match l with
    | [] => simp at h
    | a :: t =>
        obtain ⟨b, c, d, e, rfl⟩ := List.length_eq_four.1 (by simpa using h)
        exact ⟨a, b, c, d, e, rfl⟩
  · rintro ⟨a, b, c, d, e, rfl⟩
    rfl

private theorem sorted_triple_of_card (m : Multiset ℕ) (h : m.card = 3) :
    ∃ x y z : ℕ, x ≤ y ∧ y ≤ z ∧ m = {x, y, z} := by
  have hlen : (m.sort (· ≤ ·)).length = 3 := by rw [Multiset.length_sort]; exact h
  obtain ⟨x, y, z, hl⟩ := List.length_eq_three.1 hlen
  have hp : List.Pairwise (· ≤ ·) (m.sort (· ≤ ·)) := by simp
  rw [hl] at hp
  rw [List.pairwise_cons] at hp
  obtain ⟨h1, hp2⟩ := hp
  rw [List.pairwise_cons] at hp2
  refine ⟨x, y, z, h1 y (by simp), hp2.1 z (by simp), ?_⟩
  have hs : m = ((m.sort (· ≤ ·) : List ℕ) : Multiset ℕ) := by simp
  conv_lhs => rw [hs]
  rw [hl]
  rfl

private theorem sorted_quad_of_card (m : Multiset ℕ) (h : m.card = 4) :
    ∃ x y z t : ℕ, x ≤ y ∧ y ≤ z ∧ z ≤ t ∧ m = {x, y, z, t} := by
  have hlen : (m.sort (· ≤ ·)).length = 4 := by rw [Multiset.length_sort]; exact h
  obtain ⟨x, y, z, t, hl⟩ := List.length_eq_four.1 hlen
  have hp : List.Pairwise (· ≤ ·) (m.sort (· ≤ ·)) := by simp
  rw [hl] at hp
  rw [List.pairwise_cons] at hp
  obtain ⟨h1, hp2⟩ := hp
  rw [List.pairwise_cons] at hp2
  obtain ⟨h2, hp3⟩ := hp2
  rw [List.pairwise_cons] at hp3
  refine ⟨x, y, z, t, h1 y (by simp), h2 z (by simp), hp3.1 t (by simp), ?_⟩
  have hs : m = ((m.sort (· ≤ ·) : List ℕ) : Multiset ℕ) := by simp
  conv_lhs => rw [hs]
  rw [hl]
  rfl

private theorem sorted_quint_of_card (m : Multiset ℕ) (h : m.card = 5) :
    ∃ x y z t u : ℕ, x ≤ y ∧ y ≤ z ∧ z ≤ t ∧ t ≤ u ∧ m = {x, y, z, t, u} := by
  have hlen : (m.sort (· ≤ ·)).length = 5 := by rw [Multiset.length_sort]; exact h
  obtain ⟨x, y, z, t, u, hl⟩ := length_eq_five.1 hlen
  have hp : List.Pairwise (· ≤ ·) (m.sort (· ≤ ·)) := by simp
  rw [hl] at hp
  rw [List.pairwise_cons] at hp
  obtain ⟨h1, hp2⟩ := hp
  rw [List.pairwise_cons] at hp2
  obtain ⟨h2, hp3⟩ := hp2
  rw [List.pairwise_cons] at hp3
  obtain ⟨h3, hp4⟩ := hp3
  rw [List.pairwise_cons] at hp4
  refine ⟨x, y, z, t, u, h1 y (by simp), h2 z (by simp), h3 t (by simp),
    hp4.1 u (by simp), ?_⟩
  have hs : m = ((m.sort (· ≤ ·) : List ℕ) : Multiset ℕ) := by simp
  conv_lhs => rw [hs]
  rw [hl]
  rfl


/-- `faceSize` only depends on the `faceSuccessor`-orbit (face) of a dart: it is constant along
every orbit, since the defining set `{e // SameCycle d e}` only changes by which `d` it is phrased
relative to, and `SameCycle` is an equivalence relation. Needed to transfer a face-size bound from
`d0` to any other dart `d`, `e` known to lie on the same face as `d0` (as in Lemma 2.2's proof). -/
theorem faceSize_eq_of_sameCycle {n : ℕ} {G : SimpleGraph (Fin n)}
    (rotation : Equiv.Perm G.Dart) (d d' : G.Dart)
    (h : (faceSuccessor rotation).SameCycle d d') :
    faceSize rotation d = faceSize rotation d' := by
  unfold faceSize
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun x =>
    ⟨fun hx => h.symm.trans hx, fun hx => h.trans hx⟩))

/-- `rotation` preserves the source vertex of every dart, since a dart and its
image under one application of `rotation` are always in the same cycle, hence
(by `hrot`) share the same source. This is the key structural fact used
throughout §2 of the paper (Lemmas 2.2/2.4/2.5): `rotation` only ever permutes
darts *within* a single vertex's star. -/
theorem rotation_preserves_fst {n : ℕ} {G : SimpleGraph (Fin n)}
    (rotation : Equiv.Perm G.Dart)
    (hrot : ∀ d e, rotation.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart) :
    (rotation d).fst = d.fst := by
  have h : rotation.SameCycle d (rotation d) := ⟨1, by simp⟩
  exact ((hrot d (rotation d)).mp h).symm

/-- The source of `faceSuccessor rotation d` is the *target* of `d`: walking one
step along the face boundary from dart `d` lands you at a dart leaving `d`'s
target vertex. This is the formal content of '`V^(f)(σ) = ⟨v1, v2, ...⟩` is the
sequence of darts' source vertices along the face orbit, and consecutive
entries are joined by a graph edge' used throughout §2. -/
theorem faceSuccessor_fst_eq_snd {n : ℕ} {G : SimpleGraph (Fin n)}
    (rotation : Equiv.Perm G.Dart)
    (hrot : ∀ d e, rotation.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart) :
    (faceSuccessor rotation d).fst = d.snd := by
  show (rotation d.symm).fst = d.snd
  rw [rotation_preserves_fst rotation hrot d.symm]
  rfl

/-- The forward orbit of any point under a permutation is itself a cycle: every two points
reachable from `a` are reachable from each other, and the orbit set is permutation-invariant.
General fact about `Equiv.Perm`, not specific to `faceSuccessor`; needed to extract an explicit
bounded power witness (`∃ k < faceSize d0, faceSuccessor^[k] d0 = d`) for two darts known to lie
on the same face, which Lemma 2.2's `7 ≤ |σ|` lower bound (paper lines 325-333) needs for its
cyclic-distance argument. -/
theorem orbit_isCycleOn {α : Type*} (f : Equiv.Perm α) (a : α) :
    f.IsCycleOn {x | f.SameCycle a x} := by
  refine ⟨⟨?_, ?_, ?_⟩, fun x hx y hy => hx.symm.trans hy⟩
  · intro x hx
    exact Equiv.Perm.sameCycle_apply_right.mpr hx
  · intro x _ y _ h
    exact f.injective h
  · intro y hy
    exact ⟨f.symm y, Equiv.Perm.sameCycle_symm_apply_right.mpr hy, Equiv.apply_symm_apply f y⟩

/-- Specializes `orbit_isCycleOn` to a `Finset` (via `classical` for membership decidability)
and identifies its cardinality with `faceSize`: the Finset of darts sharing a face with `d0` has
exactly `faceSize rotation d0` elements, and `faceSuccessor rotation` cycles on it. -/
theorem faceSuccessor_orbit_isCycleOn {n : ℕ} {G : SimpleGraph (Fin n)}
    (rotation : Equiv.Perm G.Dart) (d0 : G.Dart) :
    ∃ S : Finset G.Dart, (↑S : Set G.Dart) = {x | (faceSuccessor rotation).SameCycle d0 x} ∧
      S.card = faceSize rotation d0 := by
  classical
  refine ⟨Finset.univ.filter (fun x => (faceSuccessor rotation).SameCycle d0 x), ?_, ?_⟩
  · ext x; simp
  · show (Finset.univ.filter (fun x => (faceSuccessor rotation).SameCycle d0 x)).card =
      faceSize rotation d0
    unfold faceSize
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- **Cyclic-distance comparison** (companion to `exists_iterate_eq_of_sameCycle`, also needed
for Lemma 2.2's `j`-indexed case split): two powers of `faceSuccessor rotation` applied to `d0`
agree iff their exponents are congruent mod the face size. Lets the paper's 'WLOG `2 ≤ j ≤
|σ|/2 + 1`' relabeling of the cyclic gap between two boundary positions be formalized as ordinary
`Nat.ModEq` arithmetic on the explicit exponents `k1`, `k2` from `exists_iterate_eq_of_sameCycle`.
-/
theorem iterate_eq_iterate_iff_modEq {n : ℕ} {G : SimpleGraph (Fin n)}
    (rotation : Equiv.Perm G.Dart) (d0 : G.Dart) (k1 k2 : ℕ) :
    (faceSuccessor rotation)^[k1] d0 = (faceSuccessor rotation)^[k2] d0 ↔
      k1 ≡ k2 [MOD faceSize rotation d0] := by
  obtain ⟨S, hSeq, hScard⟩ := faceSuccessor_orbit_isCycleOn rotation d0
  have hcyc : (faceSuccessor rotation).IsCycleOn (↑S : Set G.Dart) := by
    rw [hSeq]; exact orbit_isCycleOn _ d0
  have hd0mem : d0 ∈ S := by
    rw [← Finset.mem_coe, hSeq]
    exact Equiv.Perm.SameCycle.rfl
  rw [← Equiv.Perm.coe_pow, ← Equiv.Perm.coe_pow]
  rw [hcyc.pow_apply_eq_pow_apply hd0mem, hScard]

/-- `rotation`'s orbit of `d`, via `hrot`'s defining property (`IsPCC`'s axiom that the darts
based at a common vertex form a single `rotation`-orbit), is exactly the `Finset` of darts based
at `d.fst`, with cardinality `deg(d.fst)`. The `rotation`-analogue of
`faceSuccessor_orbit_isCycleOn` from `scratch-orbit-position.lean`. -/
theorem rotation_orbit_isCycleOn {n : ℕ} {G : SimpleGraph (Fin n)}
    (rotation : Equiv.Perm G.Dart)
    (hrot : ∀ d e, rotation.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart) :
    ∃ S : Finset G.Dart, (↑S : Set G.Dart) = {x | rotation.SameCycle d x} ∧
      S.card = Nat.card (G.neighborSet d.fst) := by
  classical
  refine ⟨Finset.univ.filter (fun x => x.fst = d.fst), ?_, ?_⟩
  · ext x
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    rw [hrot d x, eq_comm]
  · rw [SimpleGraph.dart_fst_fiber_card_eq_degree, Nat.card_eq_fintype_card,
      G.card_neighborSet_eq_degree]

/-- **New general infrastructure, needed for Lemma 2.4's case 1 (and beyond):** two iterates of
`rotation` starting from a common dart `d` agree iff their exponents are congruent mod `deg(d.fst)`.
The `rotation`-analogue of `iterate_eq_iterate_iff_modEq` from `scratch-orbit-position.lean` (there
proved for `faceSuccessor`/face-orbits; here for `rotation`/vertex-stars). Lets later reasoning
conclude, e.g., that a triangle's boundary dart at a degree-≥3 vertex `v`, the next dart in rotation
order, and the one after that, are pairwise distinct — without re-deriving it from endpoints or
sizes every time. -/
theorem rotation_iterate_eq_iterate_iff_modEq {n : ℕ} {G : SimpleGraph (Fin n)}
    (rotation : Equiv.Perm G.Dart)
    (hrot : ∀ d e, rotation.SameCycle d e ↔ d.fst = e.fst)
    (d : G.Dart) (i j : ℕ) :
    rotation^[i] d = rotation^[j] d ↔ i ≡ j [MOD Nat.card (G.neighborSet d.fst)] := by
  obtain ⟨S, hSeq, hScard⟩ := rotation_orbit_isCycleOn rotation hrot d
  have hcyc : rotation.IsCycleOn (↑S : Set G.Dart) := by
    rw [hSeq]; exact orbit_isCycleOn _ d
  have hdmem : d ∈ S := by
    rw [← Finset.mem_coe, hSeq]
    exact Equiv.Perm.SameCycle.rfl
  rw [← Equiv.Perm.coe_pow, ← Equiv.Perm.coe_pow]
  rw [hcyc.pow_apply_eq_pow_apply hdmem, hScard]

/-- The walk `k ↦ dσk` built by `lemma_2_4_case2_induction_exact` (its `dσk = (faceSuccessor
rotation)^[k] dσ` conjunct) lies on `σ`'s own `faceSuccessor`-orbit, so it closes up after
exactly `faceSize rotation dσ` steps: `(faceSuccessor rotation)^[faceSize rotation dσ] dσ = dσ`.
Pure cycle-structure fact (`iterate_eq_iterate_iff_modEq` applied to the trivial congruence
`faceSize dσ ≡ 0 [MOD faceSize dσ]`) — this is what turns 'every `k` gives *a* valid vertex' into
'the walk visits exactly `faceSize dσ` distinct vertices before returning to the start', the
finite-cycle fact Lemma 2.4 case 2's induction needs to conclude 'every boundary vertex of `σ`
has face-vector `(4,4,|σ|)`' (not just infinitely many `k`'s worth of *a* valid vertex, which
could in principle revisit a shorter sub-cycle). -/
theorem dσ_returns_after_faceSize {n : ℕ} {G : SimpleGraph (Fin n)}
    (rotation : Equiv.Perm G.Dart) (dσ : G.Dart) :
    (faceSuccessor rotation)^[faceSize rotation dσ] dσ = dσ := by
  have hmod : faceSize rotation dσ ≡ 0 [MOD faceSize rotation dσ] :=
    Nat.modEq_zero_iff_dvd.mpr dvd_rfl
  have h := (iterate_eq_iterate_iff_modEq rotation dσ (faceSize rotation dσ) 0).mpr hmod
  simpa using h

/-- Iterating `faceSuccessor` from `d0` never leaves `d0`'s own `faceSuccessor`-orbit: the
`Function.iterate`/`SameCycle` bridge needed to transfer `faceSize` from `dσ` to every point the
induction below visits. `SameCycle` unfolds to an integer power (`∃ i : ℤ, (f^i) x = y`); the
natural-number `k` iterate is exactly the case `i = k`. -/
theorem sameCycle_iterate {n : ℕ} {G : SimpleGraph (Fin n)}
    (rotation : Equiv.Perm G.Dart) (d0 : G.Dart) (k : ℕ) :
    (faceSuccessor rotation).SameCycle d0 ((faceSuccessor rotation)^[k] d0) :=
  ⟨(k : ℤ), by simp [zpow_natCast, Equiv.Perm.coe_pow]⟩

/-! ## Lemma 2.4, case 4 (paper lines 397-418): `f(v)=f(v')=(3,3,3,|σ|)`, the antiprism case.

Both `v` and `v'` have degree 4, with the edge `vv'` (`d0`) bordered by two triangles (`htri1`,
`htri2`), plus one more triangle each (`τ3` at `v`, `τ0` at `v'`) and the big face `σ`/`σ'`. The
paper's '2 similar subcases' are exactly the two possible cyclic positions of the extra triangle
relative to `σ` at `v` (and symmetrically at `v'`): going around `v` in `rotation`-order starting
from `d0`, the 4 darts are `d0, rotation d0, rotation² d0, rotation³ d0`; `d0` and `rotation d0`
are pinned to the two triangles bordering `vv'` (sizes 3, matching `htri1`/`hda_size3` below), so
`dσ` (size `≥20`) must be one of the remaining two slots `rotation² d0` / `rotation³ d0` — this is
the base fact this section starts with, proved the same way as every other 'locate the big-face
dart by elimination in a degree-`m` `Finset`' argument in this file, generalized here to degree 4
via the new `rotation_iterate_distinct_lt` helper (the existing `rotation_iterate_distinct3` only
gives 3-way distinctness, not enough for a 4-element elimination). -/
theorem rotation_iterate_distinct_lt {n : ℕ} {G : SimpleGraph (Fin n)}
    (rotation : Equiv.Perm G.Dart)
    (hrot : ∀ d e, rotation.SameCycle d e ↔ d.fst = e.fst)
    (d : G.Dart) (m : ℕ) (hdeg : Nat.card (G.neighborSet d.fst) = m) :
    ∀ i j, i < m → j < m → i ≠ j → rotation^[i] d ≠ rotation^[j] d := by
  intro i j hi hj hij heq
  have hmod : i ≡ j [MOD Nat.card (G.neighborSet d.fst)] :=
    (rotation_iterate_eq_iterate_iff_modEq rotation hrot d i j).mp heq
  rw [hdeg] at hmod
  have hmod' : i % m = j % m := hmod
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmod'
  exact hij hmod'

/-- Iterating `rotation` as many times as the degree of a dart's source returns the dart. -/
theorem rotation_iterate_deg {n : ℕ} {G : SimpleGraph (Fin n)}
    (rotation : Equiv.Perm G.Dart)
    (hrot : ∀ d e, rotation.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart) :
    rotation^[Nat.card (G.neighborSet d.fst)] d = d := by
  have hmod : Nat.card (G.neighborSet d.fst) ≡ 0 [MOD Nat.card (G.neighborSet d.fst)] :=
    (Nat.modEq_zero_iff_dvd).mpr dvd_rfl
  have h := (rotation_iterate_eq_iterate_iff_modEq rotation hrot d _ 0).mpr hmod
  simpa using h


/-! ### The sigma-local engine (ralph 93) -/


/-- The darts out of `v` are counted by `v`'s degree (classical-instance form, matching
`work/dev-curvature.lean`). -/
private theorem darts_card_eq_deg (v : Fin n) :
    (Finset.univ.filter (fun d : G.Dart => d.fst = v)).card = Nat.card (G.neighborSet v) := by
  rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]
  exact SimpleGraph.dart_fst_fiber_card_eq_degree (G := G) v

/-- **The face across an edge, seen from the near endpoint.**  `rotation g` and `g.symm` lie on
the same face, so the slot `rotation g` of `g.fst` carries the size of the face on the other
side of the edge of `g`.  (Paper: the two faces of `F^(e)(e)` are `{face g, face g.symm}`.) -/
private theorem faceSize_rotation_eq_symm (r : Equiv.Perm G.Dart) (g : G.Dart) :
    faceSize r (r g) = faceSize r g.symm := by
  refine (faceSize_eq_of_sameCycle r g.symm (r g) ⟨1, ?_⟩).symm
  simp only [zpow_one]
  exact congrArg (⇑r) (SimpleGraph.Dart.symm_symm g)

/-- **The star of a degree-three vertex, read off one of its darts.**  The face vector of
`g.fst` is `{|face g|, |face (rotation g)|, |face (rotation^2 g)|}`.  This is the bridge between
the *face vector* that every spec extraction speaks about and the *rotation slots* that the
sigma-local arguments of sections 6/7/9 speak about. -/
private theorem star_deg_three (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (g : G.Dart)
    (hdeg : Nat.card (G.neighborSet g.fst) = 3) :
    Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
      = {faceSize r g, faceSize r (r g), faceSize r (r (r g))} := by
  have e1 : (⇑r)^[1] g = r g := rfl
  have e2 : (⇑r)^[2] g = r (r g) := rfl
  have hdist := rotation_iterate_distinct_lt r hrot g 3 hdeg
  have hne01 : g ≠ r g := by
    have := hdist 0 1 (by omega) (by omega) (by omega); rw [e1] at this; exact this
  have hne02 : g ≠ r (r g) := by
    have := hdist 0 2 (by omega) (by omega) (by omega); rw [e2] at this; exact this
  have hne12 : r g ≠ r (r g) := by
    have := hdist 1 2 (by omega) (by omega) (by omega); rw [e1, e2] at this; exact this
  have hnm1 : g ∉ ({r g, r (r g)} : Finset G.Dart) := by simp [hne01, hne02]
  have hnm2 : r g ∉ ({r (r g)} : Finset G.Dart) := by simp [hne12]
  have hcard : ({g, r g, r (r g)} : Finset G.Dart).card = 3 := by
    rw [Finset.card_insert_of_notMem hnm1, Finset.card_insert_of_notMem hnm2,
      Finset.card_singleton]
  have hsub : ({g, r g, r (r g)} : Finset G.Dart)
      ⊆ Finset.univ.filter (fun x : G.Dart => x.fst = g.fst) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with rfl | rfl | rfl
    · rfl
    · exact rotation_preserves_fst r hrot g
    · rw [rotation_preserves_fst r hrot (r g), rotation_preserves_fst r hrot g]
  have hle : (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).card
      ≤ ({g, r g, r (r g)} : Finset G.Dart).card := by
    have hd := darts_card_eq_deg (G := G) g.fst
    omega
  have hfs : ({g, r g, r (r g)} : Finset G.Dart)
      = Finset.univ.filter (fun x : G.Dart => x.fst = g.fst) :=
    Finset.eq_of_subset_of_card_le hsub hle
  have hval : ({g, r g, r (r g)} : Finset G.Dart).val = {g, r g, r (r g)} := by
    rw [Finset.insert_val_of_notMem hnm1, Finset.insert_val_of_notMem hnm2,
      Finset.singleton_val]
    rfl
  rw [← hfs, hval]
  rfl

/-- **The corner identity.**  If the dart `g` of a face lies at a degree-three vertex and `p` is
the previous dart of that face (`faceSuccessor p = g`), then the face vector of `g.fst` is
`{|face g|, |face g.symm|, |face p.symm|}`: the face itself, and the two faces on the other
sides of the two boundary edges of the face at that vertex. -/
private theorem corner_vector_deg3 (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (p g : G.Dart)
    (hpg : faceSuccessor r p = g)
    (hdeg : Nat.card (G.neighborSet g.fst) = 3) :
    Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
      = {faceSize r g, faceSize r g.symm, faceSize r p.symm} := by
  have hprev : r (r g) = p.symm := by
    have h3 : r (r (r g)) = g := by
      have h := rotation_iterate_deg r hrot g
      rw [hdeg] at h
      exact h
    have hps : r p.symm = g := hpg
    apply r.injective
    rw [hps]
    exact h3
  rw [star_deg_three r hrot g hdeg, faceSize_rotation_eq_symm r g, hprev]

/-- **The star of a degree-four vertex, read off one of its darts.** -/
private theorem star_deg_four (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (g : G.Dart)
    (hdeg : Nat.card (G.neighborSet g.fst) = 4) :
    Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
      = {faceSize r (g), faceSize r (r g), faceSize r (r (r g)), faceSize r (r (r (r g)))} := by
  have e0 : (⇑r)^[0] g = g := rfl
  have e1 : (⇑r)^[1] g = r g := rfl
  have e2 : (⇑r)^[2] g = r (r g) := rfl
  have e3 : (⇑r)^[3] g = r (r (r g)) := rfl
  have hdist := rotation_iterate_distinct_lt r hrot g 4 hdeg
  have hne01 : (g) ≠ (r g) := by
    have h := hdist 0 1 (by omega) (by omega) (by omega)
    rw [e0, e1] at h; exact h
  have hne02 : (g) ≠ (r (r g)) := by
    have h := hdist 0 2 (by omega) (by omega) (by omega)
    rw [e0, e2] at h; exact h
  have hne03 : (g) ≠ (r (r (r g))) := by
    have h := hdist 0 3 (by omega) (by omega) (by omega)
    rw [e0, e3] at h; exact h
  have hne12 : (r g) ≠ (r (r g)) := by
    have h := hdist 1 2 (by omega) (by omega) (by omega)
    rw [e1, e2] at h; exact h
  have hne13 : (r g) ≠ (r (r (r g))) := by
    have h := hdist 1 3 (by omega) (by omega) (by omega)
    rw [e1, e3] at h; exact h
  have hne23 : (r (r g)) ≠ (r (r (r g))) := by
    have h := hdist 2 3 (by omega) (by omega) (by omega)
    rw [e2, e3] at h; exact h
  have hnm0 : (g) ∉ ({r g, r (r g), r (r (r g))} : Finset G.Dart) := by
    simp [hne01, hne02, hne03]
  have hnm1 : (r g) ∉ ({r (r g), r (r (r g))} : Finset G.Dart) := by
    simp [hne12, hne13]
  have hnm2 : (r (r g)) ∉ ({r (r (r g))} : Finset G.Dart) := by
    simp [hne23]
  have hcard : (({g, r g, r (r g), r (r (r g))} : Finset G.Dart)).card = 4 := by
    rw [Finset.card_insert_of_notMem hnm0, Finset.card_insert_of_notMem hnm1, Finset.card_insert_of_notMem hnm2, Finset.card_singleton]
  have hsub : (({g, r g, r (r g), r (r (r g))} : Finset G.Dart))
      ⊆ Finset.univ.filter (fun x : G.Dart => x.fst = g.fst) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with rfl | rfl | rfl | rfl
    · rfl
    · rw [rotation_preserves_fst r hrot (g)]
    · rw [rotation_preserves_fst r hrot (r g), rotation_preserves_fst r hrot (g)]
    · rw [rotation_preserves_fst r hrot (r (r g)), rotation_preserves_fst r hrot (r g), rotation_preserves_fst r hrot (g)]
  have hle : (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).card
      ≤ (({g, r g, r (r g), r (r (r g))} : Finset G.Dart)).card := by
    have hd := darts_card_eq_deg (G := G) g.fst
    omega
  have hfs : (({g, r g, r (r g), r (r (r g))} : Finset G.Dart))
      = Finset.univ.filter (fun x : G.Dart => x.fst = g.fst) :=
    Finset.eq_of_subset_of_card_le hsub hle
  have hval : (({g, r g, r (r g), r (r (r g))} : Finset G.Dart)).val = {g, r g, r (r g), r (r (r g))} := by
    rw [Finset.insert_val_of_notMem hnm0, Finset.insert_val_of_notMem hnm1, Finset.insert_val_of_notMem hnm2, Finset.singleton_val]
    rfl
  rw [← hfs, hval]
  rfl

/-- **The star of a degree-five vertex, read off one of its darts.** -/
private theorem star_deg_five (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (g : G.Dart)
    (hdeg : Nat.card (G.neighborSet g.fst) = 5) :
    Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
      = {faceSize r (g), faceSize r (r g), faceSize r (r (r g)), faceSize r (r (r (r g))), faceSize r (r (r (r (r g))))} := by
  have e0 : (⇑r)^[0] g = g := rfl
  have e1 : (⇑r)^[1] g = r g := rfl
  have e2 : (⇑r)^[2] g = r (r g) := rfl
  have e3 : (⇑r)^[3] g = r (r (r g)) := rfl
  have e4 : (⇑r)^[4] g = r (r (r (r g))) := rfl
  have hdist := rotation_iterate_distinct_lt r hrot g 5 hdeg
  have hne01 : (g) ≠ (r g) := by
    have h := hdist 0 1 (by omega) (by omega) (by omega)
    rw [e0, e1] at h; exact h
  have hne02 : (g) ≠ (r (r g)) := by
    have h := hdist 0 2 (by omega) (by omega) (by omega)
    rw [e0, e2] at h; exact h
  have hne03 : (g) ≠ (r (r (r g))) := by
    have h := hdist 0 3 (by omega) (by omega) (by omega)
    rw [e0, e3] at h; exact h
  have hne04 : (g) ≠ (r (r (r (r g)))) := by
    have h := hdist 0 4 (by omega) (by omega) (by omega)
    rw [e0, e4] at h; exact h
  have hne12 : (r g) ≠ (r (r g)) := by
    have h := hdist 1 2 (by omega) (by omega) (by omega)
    rw [e1, e2] at h; exact h
  have hne13 : (r g) ≠ (r (r (r g))) := by
    have h := hdist 1 3 (by omega) (by omega) (by omega)
    rw [e1, e3] at h; exact h
  have hne14 : (r g) ≠ (r (r (r (r g)))) := by
    have h := hdist 1 4 (by omega) (by omega) (by omega)
    rw [e1, e4] at h; exact h
  have hne23 : (r (r g)) ≠ (r (r (r g))) := by
    have h := hdist 2 3 (by omega) (by omega) (by omega)
    rw [e2, e3] at h; exact h
  have hne24 : (r (r g)) ≠ (r (r (r (r g)))) := by
    have h := hdist 2 4 (by omega) (by omega) (by omega)
    rw [e2, e4] at h; exact h
  have hne34 : (r (r (r g))) ≠ (r (r (r (r g)))) := by
    have h := hdist 3 4 (by omega) (by omega) (by omega)
    rw [e3, e4] at h; exact h
  have hnm0 : (g) ∉ ({r g, r (r g), r (r (r g)), r (r (r (r g)))} : Finset G.Dart) := by
    simp [hne01, hne02, hne03, hne04]
  have hnm1 : (r g) ∉ ({r (r g), r (r (r g)), r (r (r (r g)))} : Finset G.Dart) := by
    simp [hne12, hne13, hne14]
  have hnm2 : (r (r g)) ∉ ({r (r (r g)), r (r (r (r g)))} : Finset G.Dart) := by
    simp [hne23, hne24]
  have hnm3 : (r (r (r g))) ∉ ({r (r (r (r g)))} : Finset G.Dart) := by
    simp [hne34]
  have hcard : (({g, r g, r (r g), r (r (r g)), r (r (r (r g)))} : Finset G.Dart)).card = 5 := by
    rw [Finset.card_insert_of_notMem hnm0, Finset.card_insert_of_notMem hnm1, Finset.card_insert_of_notMem hnm2, Finset.card_insert_of_notMem hnm3, Finset.card_singleton]
  have hsub : (({g, r g, r (r g), r (r (r g)), r (r (r (r g)))} : Finset G.Dart))
      ⊆ Finset.univ.filter (fun x : G.Dart => x.fst = g.fst) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · rfl
    · rw [rotation_preserves_fst r hrot (g)]
    · rw [rotation_preserves_fst r hrot (r g), rotation_preserves_fst r hrot (g)]
    · rw [rotation_preserves_fst r hrot (r (r g)), rotation_preserves_fst r hrot (r g), rotation_preserves_fst r hrot (g)]
    · rw [rotation_preserves_fst r hrot (r (r (r g))), rotation_preserves_fst r hrot (r (r g)), rotation_preserves_fst r hrot (r g), rotation_preserves_fst r hrot (g)]
  have hle : (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).card
      ≤ (({g, r g, r (r g), r (r (r g)), r (r (r (r g)))} : Finset G.Dart)).card := by
    have hd := darts_card_eq_deg (G := G) g.fst
    omega
  have hfs : (({g, r g, r (r g), r (r (r g)), r (r (r (r g)))} : Finset G.Dart))
      = Finset.univ.filter (fun x : G.Dart => x.fst = g.fst) :=
    Finset.eq_of_subset_of_card_le hsub hle
  have hval : (({g, r g, r (r g), r (r (r g)), r (r (r (r g)))} : Finset G.Dart)).val = {g, r g, r (r g), r (r (r g)), r (r (r (r g)))} := by
    rw [Finset.insert_val_of_notMem hnm0, Finset.insert_val_of_notMem hnm1, Finset.insert_val_of_notMem hnm2, Finset.insert_val_of_notMem hnm3, Finset.singleton_val]
    rfl
  rw [← hfs, hval]
  rfl

/-- The previous boundary dart of the face, as the last rotation slot (degree four). -/
private theorem corner_vector_deg4 (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (p g : G.Dart)
    (hpg : faceSuccessor r p = g)
    (hdeg : Nat.card (G.neighborSet g.fst) = 4) :
    Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
      = {faceSize r g, faceSize r g.symm, faceSize r (r (r g)), faceSize r p.symm} := by
  have hprev : r (r (r g)) = p.symm := by
    have h4 : r (r (r (r g))) = g := by
      have h := rotation_iterate_deg r hrot g
      rw [hdeg] at h
      exact h
    have hps : r p.symm = g := hpg
    apply r.injective
    rw [hps]
    exact h4
  rw [star_deg_four r hrot g hdeg, faceSize_rotation_eq_symm r g, hprev]

/-- The previous boundary dart of the face, as the last rotation slot (degree five). -/
private theorem corner_vector_deg5 (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (p g : G.Dart)
    (hpg : faceSuccessor r p = g)
    (hdeg : Nat.card (G.neighborSet g.fst) = 5) :
    Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
      = {faceSize r g, faceSize r g.symm, faceSize r (r (r g)), faceSize r (r (r (r g))),
          faceSize r p.symm} := by
  have hprev : r (r (r (r g))) = p.symm := by
    have h5 : r (r (r (r (r g)))) = g := by
      have h := rotation_iterate_deg r hrot g
      rw [hdeg] at h
      exact h
    have hps : r p.symm = g := hpg
    apply r.injective
    rw [hps]
    exact h5
  rw [star_deg_five r hrot g hdeg, faceSize_rotation_eq_symm r g, hprev]

/-- **The face vector of a boundary vertex of a face, in all three admissible degrees.**  `g` is
the boundary dart of the face at the vertex and `p` the previous one; the face vector always
begins with the face itself and the face across the edge of `g`, and ends with the face across
the edge of `p`.  Degrees outside `[3,5]` are excluded by `degree_le_five` (which `main` gets
from `0 < curvature`) and by the hypothesis `3 <= deg`. -/
private theorem corner_cases (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (p g : G.Dart)
    (hpg : faceSuccessor r p = g)
    (hlo : 3 ≤ Nat.card (G.neighborSet g.fst)) (hhi : Nat.card (G.neighborSet g.fst) ≤ 5) :
    Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
        = {faceSize r g, faceSize r g.symm, faceSize r p.symm}
      ∨ (∃ x : ℕ, Multiset.map (faceSize r)
          (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
            = {faceSize r g, faceSize r g.symm, x, faceSize r p.symm})
      ∨ (∃ x y : ℕ, Multiset.map (faceSize r)
          (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val
            = {faceSize r g, faceSize r g.symm, x, y, faceSize r p.symm}) := by
  interval_cases hdeg : Nat.card (G.neighborSet g.fst)
  · exact Or.inl (corner_vector_deg3 r hrot p g hpg hdeg)
  · exact Or.inr (Or.inl ⟨_, corner_vector_deg4 r hrot p g hpg hdeg⟩)
  · exact Or.inr (Or.inr ⟨_, _, corner_vector_deg5 r hrot p g hpg hdeg⟩)

/-! #### Walking around a face -/

/-- Every dart of a face has the same face size. -/
private theorem faceSize_iterate (r : Equiv.Perm G.Dart) (d : G.Dart) (i : ℕ) :
    faceSize r ((faceSuccessor r)^[i] d) = faceSize r d :=
  (faceSize_eq_of_sameCycle r d _ (sameCycle_iterate r d i)).symm

/-- **The corner identity along a face, in index form.**  With
`s j := |face ((faceSuccessor^[j] d).symm)|` the size of the face on the other side of the `j`-th
boundary edge of the face through `d`, a degree-three vertex `v_(i+1)` of that face has face
vector `{|sigma|, s (i+1), s i}`. -/
private theorem corner_vector_index (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (d : G.Dart) (i : ℕ)
    (hdeg : Nat.card (G.neighborSet ((faceSuccessor r)^[i + 1] d).fst) = 3) :
    Multiset.map (faceSize r)
        (Finset.univ.filter (fun x : G.Dart => x.fst = ((faceSuccessor r)^[i + 1] d).fst)).val
      = {faceSize r d, faceSize r (((faceSuccessor r)^[i + 1] d).symm),
          faceSize r (((faceSuccessor r)^[i] d).symm)} := by
  have hstep : faceSuccessor r ((faceSuccessor r)^[i] d) = (faceSuccessor r)^[i + 1] d :=
    (Function.iterate_succ_apply' _ _ _).symm
  rw [corner_vector_deg3 r hrot _ _ hstep hdeg, faceSize_iterate r d (i + 1)]

/-! #### The parity engine

Along a face, write `b i` for the Boolean 'the face on the other side of the `i`-th boundary edge
is one of the sizes we are counting'.  A boundary vertex belongs to the counting set `A u B` of
sections 6/7/9 exactly when `b` *changes* between its two edges; the number of changes around a
cycle is even, which is the paper's `2L = A + B`.  For the extreme cases the sharp form is: on a
face of odd size the Boolean cannot change at every vertex. -/

/-- A Boolean sequence that changes at every step takes the value `b 0` exactly at even indices. -/
private theorem alt_parity (b : ℕ → Bool) (halt : ∀ i, b (i + 1) = !b i) :
    ∀ i, b (2 * i) = b 0 ∧ b (2 * i + 1) = !b 0 := by
  intro i
  induction i with
  | zero => exact ⟨rfl, halt 0⟩
  | succ k ih =>
      have h1 : b (2 * k + 1) = !b 0 := ih.2
      have h2 : b (2 * k + 2) = b 0 := by
        have := halt (2 * k + 1)
        rw [h1] at this
        simpa using this
      have h3 : b (2 * k + 3) = !b 0 := by
        have := halt (2 * k + 2)
        rw [h2] at this
        exact this
      refine ⟨?_, ?_⟩
      · have : 2 * (k + 1) = 2 * k + 2 := by ring
        rw [this]; exact h2
      · have : 2 * (k + 1) + 1 = 2 * k + 3 := by ring
        rw [this]; exact h3

/-- **Odd cycles admit no alternation.**  If a Boolean sequence changes at every step and is
periodic with an odd period, it is contradictory.  This is the parity fact behind the paper's
'`A + B = 2L` is even, hence `A + B < |sigma|`' for faces of odd size. -/
private theorem alt_odd (b : ℕ → Bool) (k : ℕ) (hper : b k = b 0)
    (halt : ∀ i, b (i + 1) = !b i) (hodd : k % 2 = 1) : False := by
  obtain ⟨m, hm⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
  have := (alt_parity b halt m).2
  rw [← hm, hper] at this
  exact (Bool.not_ne_self (b 0)) this.symm


theorem exists_iterate_eq_of_sameCycle {n : ℕ} {G : SimpleGraph (Fin n)}
    (rotation : Equiv.Perm G.Dart) (d0 d : G.Dart)
    (h : (faceSuccessor rotation).SameCycle d0 d) :
    ∃ k < faceSize rotation d0, (faceSuccessor rotation)^[k] d0 = d := by
  obtain ⟨S, hSeq, hScard⟩ := faceSuccessor_orbit_isCycleOn rotation d0
  have hcyc : (faceSuccessor rotation).IsCycleOn (↑S : Set G.Dart) := by
    rw [hSeq]; exact orbit_isCycleOn _ d0
  have hd0mem : d0 ∈ S := by
    rw [← Finset.mem_coe, hSeq]
    exact Equiv.Perm.SameCycle.rfl
  have hdmem : d ∈ S := by
    rw [← Finset.mem_coe, hSeq]
    exact h
  obtain ⟨k, hk, hkeq⟩ := hcyc.exists_pow_eq hd0mem hdmem
  refine ⟨k, by rwa [hScard] at hk, ?_⟩
  rw [Equiv.Perm.coe_pow] at hkeq
  exact hkeq



/-! ### Section 6 base (ralph 94): the pentagon presentation

The five boundary vertices of a pentagon are pairwise distinct, the set of vertices the face
visits is exactly the set of sources of its five boundary darts, and a `finsum` over all vertices
of a function vanishing off that set collapses to a five-term sum over `Finset.range 5`.  Plus the
two local curvature facts that the counting argument of section 6 rests on: a boundary vertex with
a face of size `>= 14` across one of its two `sigma`-edges has degree three and a face of size
`<= 4` across the other one.
-/

/-- Every entry of a face vector is a face size, hence at least three.  Needed because
`corner_vector_deg4` / `_deg5` present the unknown middle slots as bare naturals. -/
private theorem mem_face_vector_ge_three (r : Equiv.Perm G.Dart)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (v : Fin n) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun x : G.Dart => x.fst = v)).val = m)
    (x : ℕ) (hx : x ∈ m) : 3 ≤ x := by
  rw [← hm] at hx
  obtain ⟨d, _, hd⟩ := Multiset.mem_map.1 hx
  rw [← hd]; exact hf d

/-- At most five faces meet at a vertex of positive curvature (the classical-instance form of
`degree_le_five`). -/
private theorem deg_le_five (r : Equiv.Perm G.Dart) (v : Fin n)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hk : 0 < curvature r v) :
    Nat.card (G.neighborSet v) ≤ 5 := by
  classical
  have hbound : ∀ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v),
      (faceSize r d : ℚ)⁻¹ ≤ (1 : ℚ) / 3 := by
    intro d _
    exact inv_le_one_div_of_le (faceSize r d) 3 (by norm_num) (hf d)
  have hsum : ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v), (faceSize r d : ℚ)⁻¹
      ≤ (Nat.card (G.neighborSet v) : ℚ) * ((1 : ℚ) / 3) := by
    calc ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v), (faceSize r d : ℚ)⁻¹
        ≤ ∑ _d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v), (1 : ℚ) / 3 :=
          Finset.sum_le_sum hbound
      _ = ((Finset.univ.filter (fun d : G.Dart => d.fst = v)).card : ℚ) * ((1 : ℚ) / 3) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (Nat.card (G.neighborSet v) : ℚ) * ((1 : ℚ) / 3) := by rw [darts_card_eq_deg]
  rw [curvature_eq] at hk
  have hlt : (Nat.card (G.neighborSet v) : ℚ) < 6 := by linarith
  by_contra hc
  have hc6 : 6 ≤ Nat.card (G.neighborSet v) := by omega
  have h6 : (6 : ℚ) ≤ (Nat.card (G.neighborSet v) : ℚ) := by exact_mod_cast hc6
  linarith

/-! #### Walking a pentagon without revisiting a vertex -/

/-- **The vertices a face visits are exactly the sources of its boundary darts.**  The forward
direction is the only place in this project that needs to undo a `Quot.mk` equality; it goes
through `Quot.eqvGen_exact` and `SameCycle.equivalence`. -/
private theorem face_incident_iff (r : Equiv.Perm G.Dart) (d : G.Dart) (v : Fin n) :
    (∃ e : G.Dart, e.fst = v ∧
        Quot.mk (faceSuccessor r).SameCycle e = Quot.mk (faceSuccessor r).SameCycle d)
      ↔ ∃ i, i < faceSize r d ∧ ((faceSuccessor r)^[i] d).fst = v := by
  constructor
  · rintro ⟨e, hev, hq⟩
    have hsc : (faceSuccessor r).SameCycle d e :=
      ((Equiv.Perm.SameCycle.equivalence (faceSuccessor r)).eqvGen_iff).1
        (Quot.eqvGen_exact hq.symm)
    obtain ⟨k, hk, hke⟩ := exists_iterate_eq_of_sameCycle r d e hsc
    exact ⟨k, hk, by rw [hke]; exact hev⟩
  · rintro ⟨i, _, hi⟩
    exact ⟨(faceSuccessor r)^[i] d, hi, (Quot.sound (sameCycle_iterate r d i)).symm⟩

/-- **No vertex of positive curvature meets two faces of size at least twelve.**  Two faces of
size `>= 12` and `k - 2` faces of size `>= 3` give `K(v) <= 1/2 - k/6 <= 0` for `k >= 3`: no degree
bound and no case analysis are needed.  (The toolkit's `two_large_faces_at_vertex_false` proves the
same statement through `at_most_one_large_face`'s degree-by-degree analysis and in the
`DecidableRel` instance; this proof is shorter and lives in the classical one.) -/
private theorem two_large_at_vertex (r : Equiv.Perm G.Dart) (v : Fin n)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : 0 < curvature r v)
    (hdeg3 : 3 ≤ Nat.card (G.neighborSet v))
    (d1 d2 : G.Dart) (hd1 : d1.fst = v) (hd2 : d2.fst = v)
    (hs1 : 12 ≤ faceSize r d1) (hs2 : 12 ≤ faceSize r d2) (hne : d1 ≠ d2) : False := by
  classical
  have hsub : ({d1, d2} : Finset G.Dart) ⊆
      Finset.univ.filter (fun d : G.Dart => d.fst = v) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd1⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd2⟩
  have hpair : ∑ d ∈ ({d1, d2} : Finset G.Dart), (faceSize r d : ℚ)⁻¹ ≤ 1 / 6 := by
    rw [Finset.sum_pair hne]
    have b1 : (faceSize r d1 : ℚ)⁻¹ ≤ 1 / (12 : ℕ) :=
      inv_le_one_div_of_le (faceSize r d1) 12 (by norm_num) hs1
    have b2 : (faceSize r d2 : ℚ)⁻¹ ≤ 1 / (12 : ℕ) :=
      inv_le_one_div_of_le (faceSize r d2) 12 (by norm_num) hs2
    norm_num at b1 b2
    linarith
  have hrest : ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v)
        \ ({d1, d2} : Finset G.Dart), (faceSize r d : ℚ)⁻¹
      ≤ (((Finset.univ.filter (fun d : G.Dart => d.fst = v)
        \ ({d1, d2} : Finset G.Dart)).card : ℚ)) * (1 / 3) := by
    calc ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v)
            \ ({d1, d2} : Finset G.Dart), (faceSize r d : ℚ)⁻¹
        ≤ ∑ _d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v)
            \ ({d1, d2} : Finset G.Dart), (1 : ℚ) / 3 := by
          refine Finset.sum_le_sum (fun d _ => ?_)
          have := inv_le_one_div_of_le (faceSize r d) 3 (by norm_num) (hf d)
          norm_num at this
          exact this
      _ = (((Finset.univ.filter (fun d : G.Dart => d.fst = v)
            \ ({d1, d2} : Finset G.Dart)).card : ℚ)) * (1 / 3) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hsplit : ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v)
        \ ({d1, d2} : Finset G.Dart), (faceSize r d : ℚ)⁻¹
      + ∑ d ∈ ({d1, d2} : Finset G.Dart), (faceSize r d : ℚ)⁻¹
      = ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v), (faceSize r d : ℚ)⁻¹ :=
    Finset.sum_sdiff hsub
  have hcard : (Finset.univ.filter (fun d : G.Dart => d.fst = v)
      \ ({d1, d2} : Finset G.Dart)).card + 2
      = Nat.card (G.neighborSet v) := by
    rw [← darts_card_eq_deg (G := G) v, ← Finset.card_pair hne]
    exact Finset.card_sdiff_add_card_eq_card hsub
  have hcardq : (((Finset.univ.filter (fun d : G.Dart => d.fst = v)
      \ ({d1, d2} : Finset G.Dart)).card : ℚ)) + 2
      = (Nat.card (G.neighborSet v) : ℚ) := by exact_mod_cast hcard
  have hk3 : (3 : ℚ) ≤ (Nat.card (G.neighborSet v) : ℚ) := by exact_mod_cast hdeg3
  rw [curvature_eq] at hpos
  linarith

/-- **The boundary vertices of a face of size at least twelve are pairwise distinct.**  A repeated
vertex would carry two distinct boundary darts of the same big face, i.e. two faces of size
`>= 12`.  (Section 6's `pent_vertices_distinct` argument -- bounding the two arc lengths -- is not
available here and is not needed.) -/
private theorem big_vertices_distinct (r : Equiv.Perm G.Dart)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (d : G.Dart) (N : ℕ) (hN : 12 ≤ N)
    (hNd : faceSize r d = N) :
    ∀ i j, i < N → j < N → i ≠ j →
      ((faceSuccessor r)^[i] d).fst ≠ ((faceSuccessor r)^[j] d).fst := by
  intro i j hi hj hij heq
  have hdne : (faceSuccessor r)^[i] d ≠ (faceSuccessor r)^[j] d := by
    intro hde
    have hmod : i ≡ j [MOD faceSize r d] := (iterate_eq_iterate_iff_modEq r d i j).1 hde
    rw [hNd] at hmod
    unfold Nat.ModEq at hmod
    rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmod
    exact hij hmod
  refine two_large_at_vertex r (((faceSuccessor r)^[i] d).fst) hf
    (hpos _) (hdeg3 _) ((faceSuccessor r)^[i] d) ((faceSuccessor r)^[j] d) rfl heq.symm
    ?_ ?_ hdne
  · rw [faceSize_iterate, hNd]; exact hN
  · rw [faceSize_iterate, hNd]; exact hN

/-- **Localisation of the charge sum over a face of size at least twelve.**  The analogue of
`finsum` equal to the `N`-term sum along the boundary walk.  The conclusion does not mention which
boundary dart `d` is, so the case analysis may re-base the walk anywhere. -/
private theorem big_sum_localise (r : Equiv.Perm G.Dart)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (d : G.Dart) (N : ℕ) (hN : 12 ≤ N)
    (hNd : faceSize r d = N) (F : Fin n → ℚ)
    (hz : ∀ v, (¬ ∃ e : G.Dart, e.fst = v ∧
        Quot.mk (faceSuccessor r).SameCycle e = Quot.mk (faceSuccessor r).SameCycle d) →
      F v = 0) :
    (∑ᶠ v, F v) = ∑ i ∈ Finset.range N, F ((faceSuccessor r)^[i] d).fst := by
  classical
  have hinj : ∀ x ∈ Finset.range N, ∀ y ∈ Finset.range N,
      ((faceSuccessor r)^[x] d).fst = ((faceSuccessor r)^[y] d).fst → x = y := by
    intro x hx y hy hxy
    by_contra hne
    exact big_vertices_distinct r hf hpos hdeg3 d N hN hNd x y (Finset.mem_range.1 hx)
      (Finset.mem_range.1 hy) hne hxy
  have himg : ∑ v ∈ (Finset.range N).image (fun i => ((faceSuccessor r)^[i] d).fst), F v
      = ∑ i ∈ Finset.range N, F ((faceSuccessor r)^[i] d).fst := Finset.sum_image hinj
  rw [finsum_eq_sum_of_fintype, ← himg]
  refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
  intro x _ hx
  refine hz x ?_
  rintro ⟨e, hev, hq⟩
  obtain ⟨i, hi, hiv⟩ := (face_incident_iff r d x).1 ⟨e, hev, hq⟩
  rw [hNd] at hi
  exact hx (Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, hiv⟩)

/-! ### Section 11 (face size 19), = Proposition 3.4 (vi)

Paper: L. Ghidelli, arXiv:1708.08502v2, section 11 (lines 1967-2007) and table 11.1.

The four rows of table 11.1 are *exactly* the admissible face vectors containing a 19 and a 4
or a 5, and this is pure curvature arithmetic (no structural lemma of section 2 is needed):
a corner of a 19-face has degree 3, 4 or 5; degree 5 is impossible, degree 4 forces
`{3,3,3,19}` (no 4, no 5), and degree 3 forces `{19, b, a}` with `1/a + 1/b > 1/2 - 1/19`.

Charges (`cv = K(v) - 2/209`, exact rationals):
`(3,4,19)`: `cv/2 = 317/5016`;  `(3,5,19)`: `cv/2 = 479/12540`;  `(4,4,19)`: `cv = 9/209`;
`(4,5,19)`: `cv/4 = -29/16720`.  The paper's `c1 = -0.00175 < -29/16720` and
`c2 = 0.038 < 479/12540`.

The estimate is the paper's, in the form that needs no cardinality bookkeeping: *every* corner
carries at least `-29/16720`, and *some* corner carries at least `479/12540`; splitting that one
corner off the 19-term boundary sum leaves 18 terms, so
`c(sigma) >= 479/12540 - 18 * 29/16720 = 35/5016 > 13/2000 = 0.0065`.
(With 19 instead of 18 the bound would be `0.0052 < 0.0065`, which is why the paper's parity
step `2L = A + B` cannot be skipped: it is what rules out *every* corner being `(4,5,19)`.)

The positive corner is found as follows.  If some corner of `sigma` is not `(4,5,19)` but still
has a 4 or a 5, it is one of the three positive rows and we are done; the hypothesis
`phi(sigma) != 0` supplies such a corner when no corner is `(4,5,19)` at all.  Otherwise walk:
a `(4,5,19)` corner has degree 3, so its two `sigma`-edges carry its 4-face and its 5-face, one
each (`sec11_split45`); hence the face across the *outgoing* `sigma`-edge of a `(4,5,19)` corner
has size 4 or 5 and is incident to the next corner, which therefore has a 4 or a 5 as well.  If
every corner were `(4,5,19)` the sizes across consecutive `sigma`-edges would alternate between
4 and 5 around a cycle of odd length 19 (`sec11_parity`, via `alt_odd`) -- impossible.  So some
`(4,5,19)` corner is followed by a corner that is not `(4,5,19)` but has a 4 or a 5. -/

/-- A vertex whose face vector has three entries has degree three. -/
private theorem deg_of_vector_triple (r : Equiv.Perm G.Dart) (v : Fin n) (x y z : ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun d : G.Dart => d.fst = v)).val
      = {x, y, z}) : Nat.card (G.neighborSet v) = 3 := by
  have hc := congrArg Multiset.card hm
  rw [Multiset.card_map, card_triple] at hc
  rw [← darts_card_eq_deg]
  exact hc

/-- **Table 11.1, the arithmetic core.**  The face vector of a degree-three corner of a 19-face
is `{19, b, a}` with `a, b >= 3`; if its curvature is positive then the vector either contains
neither a 4 nor a 5, or is one of the paper's four rows. -/
private theorem sec11_triple (a b : ℕ) (ha : 3 ≤ a) (hb : 3 ≤ b)
    (hK : (0 : ℚ) < ((19 : ℕ) : ℚ)⁻¹ + (b : ℚ)⁻¹ + (a : ℚ)⁻¹ - 1 / 2) :
    (4 ∉ ({19, b, a} : Multiset ℕ) ∧ 5 ∉ ({19, b, a} : Multiset ℕ))
      ∨ ({19, b, a} : Multiset ℕ) = {3, 4, 19}
      ∨ ({19, b, a} : Multiset ℕ) = {3, 5, 19}
      ∨ ({19, b, a} : Multiset ℕ) = {4, 4, 19}
      ∨ ({19, b, a} : Multiset ℕ) = {4, 5, 19} := by
  rw [show ((19 : ℕ) : ℚ)⁻¹ = 1 / 19 by norm_num] at hK
  have hau : a ≤ 8 := by
    by_contra hc
    have h1 : ((a : ℚ))⁻¹ ≤ 1 / 9 := inv_le_one_div_of_le a 9 (by norm_num) (by omega)
    have h2 : ((b : ℚ))⁻¹ ≤ 1 / 3 := inv_le_one_div_of_le b 3 (by norm_num) hb
    linarith
  have hbu : b ≤ 8 := by
    by_contra hc
    have h1 : ((b : ℚ))⁻¹ ≤ 1 / 9 := inv_le_one_div_of_le b 9 (by norm_num) (by omega)
    have h2 : ((a : ℚ))⁻¹ ≤ 1 / 3 := inv_le_one_div_of_le a 3 (by norm_num) ha
    linarith
  interval_cases a <;> interval_cases b <;>
    first
      | decide
      | (exfalso; revert hK; norm_num)

/-- **Table 11.1.**  The face vector of a corner of a 19-face either contains neither a 4 nor a
5 -- in which case the pairing vanishes there -- or is one of the four rows of table 11.1. -/
private theorem sec11_vector (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (p g : G.Dart) (hpg : faceSuccessor r p = g) (h19 : faceSize r g = 19) :
    (4 ∉ Multiset.map (faceSize r)
          (Finset.univ.filter (fun d : G.Dart => d.fst = g.fst)).val
        ∧ 5 ∉ Multiset.map (faceSize r)
          (Finset.univ.filter (fun d : G.Dart => d.fst = g.fst)).val)
      ∨ Multiset.map (faceSize r)
          (Finset.univ.filter (fun d : G.Dart => d.fst = g.fst)).val = {3, 4, 19}
      ∨ Multiset.map (faceSize r)
          (Finset.univ.filter (fun d : G.Dart => d.fst = g.fst)).val = {3, 5, 19}
      ∨ Multiset.map (faceSize r)
          (Finset.univ.filter (fun d : G.Dart => d.fst = g.fst)).val = {4, 4, 19}
      ∨ Multiset.map (faceSize r)
          (Finset.univ.filter (fun d : G.Dart => d.fst = g.fst)).val = {4, 5, 19} := by
  classical
  have hdhi := deg_le_five r g.fst hf (hpos g.fst)
  rcases corner_cases r hrot p g hpg (hdeg3 g.fst) hdhi with h3 | ⟨x, h4⟩ | ⟨x, y, h5⟩
  · -- degree three: the two faces across the two boundary edges
    rw [h19] at h3
    have hKp := hpos g.fst
    rw [curv_triple r g.fst 19 (faceSize r g.symm) (faceSize r p.symm) h3] at hKp
    have hres := sec11_triple (faceSize r p.symm) (faceSize r g.symm) (hf _) (hf _) hKp
    rw [← h3] at hres
    exact hres
  · -- degree four: only `{3,3,3,19}` has positive curvature, and it has no 4 and no 5
    rw [h19] at h4
    have hx3 : 3 ≤ x := mem_face_vector_ge_three r hf g.fst _ h4 x (by simp)
    have hKp := hpos g.fst
    rw [curv_quad r g.fst 19 (faceSize r g.symm) x (faceSize r p.symm) h4] at hKp
    rw [show ((19 : ℕ) : ℚ)⁻¹ = 1 / 19 by norm_num] at hKp
    have hb3 : ((faceSize r g.symm : ℚ))⁻¹ ≤ 1 / 3 :=
      inv_le_one_div_of_le _ 3 (by norm_num) (hf _)
    have ha3 : ((faceSize r p.symm : ℚ))⁻¹ ≤ 1 / 3 :=
      inv_le_one_div_of_le _ 3 (by norm_num) (hf _)
    have hxq3 : ((x : ℚ))⁻¹ ≤ 1 / 3 := inv_le_one_div_of_le _ 3 (by norm_num) hx3
    have heb : faceSize r g.symm = 3 := by
      by_contra hc
      have : ((faceSize r g.symm : ℚ))⁻¹ ≤ 1 / 4 :=
        inv_le_one_div_of_le _ 4 (by norm_num) (by have := hf g.symm; omega)
      linarith
    have hea : faceSize r p.symm = 3 := by
      by_contra hc
      have : ((faceSize r p.symm : ℚ))⁻¹ ≤ 1 / 4 :=
        inv_le_one_div_of_le _ 4 (by norm_num) (by have := hf p.symm; omega)
      linarith
    have hex : x = 3 := by
      by_contra hc
      have : ((x : ℚ))⁻¹ ≤ 1 / 4 := inv_le_one_div_of_le _ 4 (by norm_num) (by omega)
      linarith
    rw [heb, hea, hex] at h4
    exact Or.inl ⟨by rw [h4]; decide, by rw [h4]; decide⟩
  · -- degree five: impossible next to a 19-face
    exfalso
    rw [h19] at h5
    have hx3 : 3 ≤ x := mem_face_vector_ge_three r hf g.fst _ h5 x (by simp)
    have hy3 : 3 ≤ y := mem_face_vector_ge_three r hf g.fst _ h5 y (by simp)
    have hKp := hpos g.fst
    rw [curv_quint r g.fst 19 (faceSize r g.symm) x y (faceSize r p.symm) h5] at hKp
    rw [show ((19 : ℕ) : ℚ)⁻¹ = 1 / 19 by norm_num] at hKp
    have hb3 : ((faceSize r g.symm : ℚ))⁻¹ ≤ 1 / 3 :=
      inv_le_one_div_of_le _ 3 (by norm_num) (hf _)
    have ha3 : ((faceSize r p.symm : ℚ))⁻¹ ≤ 1 / 3 :=
      inv_le_one_div_of_le _ 3 (by norm_num) (hf _)
    have hxq3 : ((x : ℚ))⁻¹ ≤ 1 / 3 := inv_le_one_div_of_le _ 3 (by norm_num) hx3
    have hyq3 : ((y : ℚ))⁻¹ ≤ 1 / 3 := inv_le_one_div_of_le _ 3 (by norm_num) hy3
    linarith

/-- **The two `sigma`-edges of a `(4,5,19)` corner carry its 4-face and its 5-face, one each.**
This is the paper's `2L = A + B` in local form: the face across the outgoing boundary edge has
size 4 or 5, and the other one has the other size. -/
private theorem sec11_split45 (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (p g : G.Dart)
    (hpg : faceSuccessor r p = g) (h19 : faceSize r g = 19)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun d : G.Dart => d.fst = g.fst)).val
      = {4, 5, 19}) :
    (faceSize r p.symm = 4 ∧ faceSize r g.symm = 5)
      ∨ (faceSize r p.symm = 5 ∧ faceSize r g.symm = 4) := by
  have hdeg := deg_of_vector_triple r g.fst 4 5 19 hm
  have h3 := corner_vector_deg3 r hrot p g hpg hdeg
  rw [hm, h19] at h3
  obtain ⟨hsum, m4, m5, -, -, -, -⟩ :=
    triple_facts 4 5 19 19 (faceSize r g.symm) (faceSize r p.symm) h3
  rcases m4 with h | h | h <;> rcases m5 with h' | h' | h' <;> omega

/-- **No alternation around a face of odd size.**  If every corner of the 19-face through `g`
had face vector `(4,5,19)` then the sizes of the faces across consecutive boundary edges would
alternate between 4 and 5 around a cycle of length 19. -/
private theorem sec11_parity (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (g : G.Dart) (h19 : faceSize r g = 19) :
    ¬ ∀ i : ℕ, Multiset.map (faceSize r)
        (Finset.univ.filter (fun d : G.Dart => d.fst = ((faceSuccessor r)^[i + 1] g).fst)).val
      = {4, 5, 19} := by
  intro hall
  have hstep : ∀ i : ℕ,
      (faceSize r (((faceSuccessor r)^[i] g).symm) = 4
          ∧ faceSize r (((faceSuccessor r)^[i + 1] g).symm) = 5)
        ∨ (faceSize r (((faceSuccessor r)^[i] g).symm) = 5
          ∧ faceSize r (((faceSuccessor r)^[i + 1] g).symm) = 4) := by
    intro i
    have hp : faceSuccessor r ((faceSuccessor r)^[i] g) = (faceSuccessor r)^[i + 1] g :=
      (Function.iterate_succ_apply' _ _ _).symm
    have h19' : faceSize r ((faceSuccessor r)^[i + 1] g) = 19 := by
      rw [faceSize_iterate]; exact h19
    exact sec11_split45 r hrot _ _ hp h19' (hall i)
  refine alt_odd (fun j => decide (faceSize r (((faceSuccessor r)^[j] g).symm) = 5)) 19 ?_ ?_
    (by norm_num)
  · have hcl : (faceSuccessor r)^[19] g = g := by
      rw [← h19]; exact dσ_returns_after_faceSize r g
    exact congrArg (fun d : G.Dart => decide (faceSize r d.symm = 5)) hcl
  · intro i
    rcases hstep i with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> decide

/-- A predicate that holds at `1` but not at every positive index fails right after it holds. -/
private theorem alt_find (P : ℕ → Prop) (hbase : P 1) (hno : ¬ ∀ i, P (i + 1)) :
    ∃ k, P (k + 1) ∧ ¬ P (k + 1 + 1) := by
  by_contra hc
  simp only [not_exists, not_and, not_not] at hc
  refine hno (fun i => ?_)
  induction i with
  | zero => exact hbase
  | succ k ih => exact hc k ih
/-- **Section 11 of the paper (lines 1967-2007), the charge bound for a face of size 19**,
= Proposition 3.4 (vi) = `def H1` of `reductions/opg-...R2.H3.R2.H1.R1.H3.R1.lean`
(`work/real-h3-r1.lean`), restated against the locally copied definitions. -/
private theorem sec11_target :
    ∀ {n : ℕ} (G : SimpleGraph (Fin n)), IsPCC G →
    ∀ r : Equiv.Perm G.Dart, (∀ d e, r.SameCycle d e ↔ d.fst = e.fst) →
    n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2 →
    (∀ d, 3 ≤ faceSize r d) → (∀ v, 0 < curvature r v) →
    ∀ (φ : Fin n → Quot (faceSuccessor r).SameCycle ⊕ Bool → ℚ)
      (σ : Quot (faceSuccessor r).SameCycle),
      Quot.lift (faceSize r) (faceSize_const r) σ = 19 →
      (∑ᶠ v, φ v (Sum.inl σ)) ≠ 0 →
      (∀ v (m : Multiset ℕ),
        Multiset.map (faceSize r) (Finset.univ.filter fun d : G.Dart => d.fst = v).val = m →
        (∃ d : G.Dart, d.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle d = σ) →
        (m = {3, 4, 19} → φ v (Sum.inl σ) = 1 / 2) ∧
        (m = {3, 5, 19} → φ v (Sum.inl σ) = 1 / 2) ∧
        (m = {4, 4, 19} → φ v (Sum.inl σ) = 1) ∧
        (m = {4, 5, 19} → φ v (Sum.inl σ) = 1 / 4) ∧
        (4 ∉ m → 5 ∉ m → φ v (Sum.inl σ) = 0)) →
      (∀ v, (¬ ∃ d : G.Dart, d.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle d = σ) →
        φ v (Sum.inl σ) = 0) →
      (0.0065 : ℚ) ≤ ∑ᶠ v, (curvature r v - 2 / 209) * φ v (Sum.inl σ) := by
  classical
  intro n G hG r hrot _heuler hf hpos φ σ hsize hne htab hzero
  have hdeg3 := hG.2.1
  obtain ⟨d0, rfl⟩ := Quot.exists_rep σ
  have h19 : faceSize r d0 = 19 := hsize
  -- every dart of the face is the successor of another one, so every corner is a `corner_cases`
  have hpredf : ∀ e : G.Dart, faceSuccessor r ((faceSuccessor r).symm e) = e :=
    fun e => (faceSuccessor r).apply_symm_apply e
  have hsizeq : ∀ e : G.Dart,
      Quot.mk (faceSuccessor r).SameCycle e = Quot.mk (faceSuccessor r).SameCycle d0 →
      faceSize r e = 19 := by
    intro e hq
    have hsc : (faceSuccessor r).SameCycle d0 e :=
      ((Equiv.Perm.SameCycle.equivalence (faceSuccessor r)).eqvGen_iff).1
        (Quot.eqvGen_exact hq.symm)
    rw [← faceSize_eq_of_sameCycle r d0 e hsc]
    exact h19
  -- table 11.1 at an arbitrary corner of the face
  have hvec : ∀ e : G.Dart, faceSize r e = 19 →
      (4 ∉ Multiset.map (faceSize r)
            (Finset.univ.filter (fun d : G.Dart => d.fst = e.fst)).val
          ∧ 5 ∉ Multiset.map (faceSize r)
            (Finset.univ.filter (fun d : G.Dart => d.fst = e.fst)).val)
        ∨ Multiset.map (faceSize r)
            (Finset.univ.filter (fun d : G.Dart => d.fst = e.fst)).val = {3, 4, 19}
        ∨ Multiset.map (faceSize r)
            (Finset.univ.filter (fun d : G.Dart => d.fst = e.fst)).val = {3, 5, 19}
        ∨ Multiset.map (faceSize r)
            (Finset.univ.filter (fun d : G.Dart => d.fst = e.fst)).val = {4, 4, 19}
        ∨ Multiset.map (faceSize r)
            (Finset.univ.filter (fun d : G.Dart => d.fst = e.fst)).val = {4, 5, 19} :=
    fun e he => sec11_vector r hrot hf hpos hdeg3 _ e (hpredf e) he
  -- every corner carries at least `-29/16720` (the `(4,5,19)` row of table 11.1)
  have hterm : ∀ e : G.Dart,
      Quot.mk (faceSuccessor r).SameCycle e = Quot.mk (faceSuccessor r).SameCycle d0 →
      (-29 / 16720 : ℚ) ≤ (curvature r e.fst - 2 / 209) *
        φ e.fst (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d0)) := by
    intro e hq
    obtain ⟨c1, c2, c3, c4, c0⟩ := htab e.fst _ rfl ⟨e, rfl, hq⟩
    rcases hvec e (hsizeq e hq) with ⟨hn4, hn5⟩ | hm | hm | hm | hm
    · rw [c0 hn4 hn5]; norm_num
    · rw [curv_triple r e.fst 3 4 19 hm, c1 hm]; norm_num
    · rw [curv_triple r e.fst 3 5 19 hm, c2 hm]; norm_num
    · rw [curv_triple r e.fst 4 4 19 hm, c3 hm]; norm_num
    · rw [curv_triple r e.fst 4 5 19 hm, c4 hm]; norm_num
  -- some corner carries at least `479/12540` (the `(3,5,19)` row, the smallest positive one)
  have hgood : ∃ w : Fin n, (∃ e : G.Dart, e.fst = w ∧
        Quot.mk (faceSuccessor r).SameCycle e = Quot.mk (faceSuccessor r).SameCycle d0) ∧
      (479 / 12540 : ℚ) ≤ (curvature r w - 2 / 209) *
        φ w (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d0)) := by
    by_cases hA : ∃ g : G.Dart,
        Quot.mk (faceSuccessor r).SameCycle g = Quot.mk (faceSuccessor r).SameCycle d0 ∧
        Multiset.map (faceSize r)
          (Finset.univ.filter (fun d : G.Dart => d.fst = g.fst)).val = {4, 5, 19}
    · -- walk forward from a `(4,5,19)` corner to the first corner that is not one
      obtain ⟨g, hgq, hgm⟩ := hA
      obtain ⟨p, hpg⟩ : ∃ p, faceSuccessor r p = g :=
        ⟨(faceSuccessor r).symm g, hpredf g⟩
      have hpq : Quot.mk (faceSuccessor r).SameCycle p
          = Quot.mk (faceSuccessor r).SameCycle d0 := by
        rw [← hgq]
        exact Quot.sound ⟨1, by simpa using hpg⟩
      have hp19 : faceSize r p = 19 := hsizeq p hpq
      have hbase : Multiset.map (faceSize r) (Finset.univ.filter (fun d : G.Dart =>
          d.fst = ((faceSuccessor r)^[1] p).fst)).val = {4, 5, 19} := by
        have h1 : (faceSuccessor r)^[1] p = g := by simpa using hpg
        rw [h1]; exact hgm
      obtain ⟨k, hk1, hk2⟩ := alt_find
        (fun i => Multiset.map (faceSize r) (Finset.univ.filter (fun d : G.Dart =>
          d.fst = ((faceSuccessor r)^[i] p).fst)).val = {4, 5, 19})
        hbase (sec11_parity r hrot p hp19)
      -- the `(4,5,19)` corner at index `k+1`: its outgoing edge carries its 4-face or 5-face
      have hstepp : faceSuccessor r ((faceSuccessor r)^[k] p) = (faceSuccessor r)^[k + 1] p :=
        (Function.iterate_succ_apply' (faceSuccessor r) k p).symm
      have h19k : faceSize r ((faceSuccessor r)^[k + 1] p) = 19 := by
        rw [faceSize_iterate]; exact hp19
      have hsplit := sec11_split45 r hrot _ _ hstepp h19k hk1
      have hnextd : (faceSuccessor r)^[k + 1 + 1] p
          = faceSuccessor r ((faceSuccessor r)^[k + 1] p) :=
        Function.iterate_succ_apply' (faceSuccessor r) (k + 1) p
      have hnextfst : (((faceSuccessor r)^[k + 1] p).symm).fst
          = ((faceSuccessor r)^[k + 1 + 1] p).fst := by
        rw [hnextd, faceSuccessor_fst_eq_snd r hrot]
        rfl
      have hmem : faceSize r (((faceSuccessor r)^[k + 1] p).symm)
          ∈ Multiset.map (faceSize r) (Finset.univ.filter (fun d : G.Dart =>
              d.fst = ((faceSuccessor r)^[k + 1 + 1] p).fst)).val :=
        Multiset.mem_map.2 ⟨((faceSuccessor r)^[k + 1] p).symm,
          by rw [Finset.mem_val, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hnextfst⟩, rfl⟩
      have hqnext : Quot.mk (faceSuccessor r).SameCycle ((faceSuccessor r)^[k + 1 + 1] p)
          = Quot.mk (faceSuccessor r).SameCycle d0 := by
        rw [← hpq]
        exact (Quot.sound (sameCycle_iterate r p (k + 1 + 1))).symm
      have h19n : faceSize r ((faceSuccessor r)^[k + 1 + 1] p) = 19 := by
        rw [faceSize_iterate]; exact hp19
      refine ⟨((faceSuccessor r)^[k + 1 + 1] p).fst,
        ⟨(faceSuccessor r)^[k + 1 + 1] p, rfl, hqnext⟩, ?_⟩
      obtain ⟨c1, c2, c3, _c4, _c0⟩ :=
        htab ((faceSuccessor r)^[k + 1 + 1] p).fst _ rfl
          ⟨(faceSuccessor r)^[k + 1 + 1] p, rfl, hqnext⟩
      rcases hvec _ h19n with ⟨hn4, hn5⟩ | hm | hm | hm | hm
      · exfalso
        rcases hsplit with ⟨-, h5⟩ | ⟨-, h4⟩
        · exact hn5 (h5 ▸ hmem)
        · exact hn4 (h4 ▸ hmem)
      · rw [curv_triple r _ 3 4 19 hm, c1 hm]; norm_num
      · rw [curv_triple r _ 3 5 19 hm, c2 hm]; norm_num
      · rw [curv_triple r _ 4 4 19 hm, c3 hm]; norm_num
      · exact absurd hm hk2
    · -- no corner is `(4,5,19)`, so the corner where the pairing is nonzero is a positive row
      simp only [not_exists, not_and] at hA
      rw [finsum_eq_sum_of_fintype] at hne
      obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have hinc : ∃ e : G.Dart, e.fst = w ∧
          Quot.mk (faceSuccessor r).SameCycle e = Quot.mk (faceSuccessor r).SameCycle d0 := by
        by_contra hc
        exact hw (hzero w hc)
      obtain ⟨e, hew, heq⟩ := hinc
      subst hew
      refine ⟨e.fst, ⟨e, rfl, heq⟩, ?_⟩
      obtain ⟨c1, c2, c3, _c4, c0⟩ := htab e.fst _ rfl ⟨e, rfl, heq⟩
      rcases hvec e (hsizeq e heq) with ⟨hn4, hn5⟩ | hm | hm | hm | hm
      · exact absurd (c0 hn4 hn5) hw
      · rw [curv_triple r e.fst 3 4 19 hm, c1 hm]; norm_num
      · rw [curv_triple r e.fst 3 5 19 hm, c2 hm]; norm_num
      · rw [curv_triple r e.fst 4 4 19 hm, c3 hm]; norm_num
      · exact absurd hm (hA e heq)
  -- localise the charge sum to the nineteen boundary corners and split off the positive one
  obtain ⟨w, ⟨e, hew, heq⟩, hwpos⟩ := hgood
  rw [big_sum_localise r hf hpos hdeg3 d0 19 (by norm_num) h19 _
    (fun v hv => by rw [hzero v hv]; ring)]
  obtain ⟨j, hj19, hjw⟩ := (face_incident_iff r d0 w).1 ⟨e, hew, heq⟩
  rw [h19] at hj19
  have hjmem : j ∈ Finset.range 19 := Finset.mem_range.2 hj19
  have hcard : ((Finset.range 19).erase j).card = 18 := by
    rw [Finset.card_erase_of_mem hjmem, Finset.card_range]
  have hrest : (18 : ℚ) * (-29 / 16720) ≤ ∑ i ∈ (Finset.range 19).erase j,
      (curvature r ((faceSuccessor r)^[i] d0).fst - 2 / 209) *
        φ ((faceSuccessor r)^[i] d0).fst (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d0)) := by
    calc (18 : ℚ) * (-29 / 16720)
        = ∑ _i ∈ (Finset.range 19).erase j, (-29 / 16720 : ℚ) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]; norm_num
      _ ≤ _ := Finset.sum_le_sum (fun i _ => hterm ((faceSuccessor r)^[i] d0)
          (Quot.sound (sameCycle_iterate r d0 i)).symm)
  have hjterm : (479 / 12540 : ℚ) ≤
      (curvature r ((faceSuccessor r)^[j] d0).fst - 2 / 209) *
        φ ((faceSuccessor r)^[j] d0).fst
          (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d0)) := by
    rw [hjw]; exact hwpos
  rw [← Finset.add_sum_erase _ _ hjmem]
  have hgoal : (0.0065 : ℚ) = 13 / 2000 := by norm_num
  rw [hgoal]
  linarith

end OMA.Sec11

theorem OMA.solution :
    OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R2_H1_R1_H3_R1.H1 :=
  OMA.Sec11.sec11_target
