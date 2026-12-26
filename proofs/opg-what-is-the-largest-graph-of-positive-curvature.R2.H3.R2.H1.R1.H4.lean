import OMAReductions.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R2_H1_R1

/-! Proof of step `opg-what-is-the-largest-graph-of-positive-curvature.R2.H3.R2.H1.R1.H4`:
section 10 of L. Ghidelli, arXiv:1708.08502v2 (lines 1857-1966, definition 10.1, lemma 10.2 and
table 10.1), the charge bound for a face of size `14 <= N <= 39`, `N /= 19`,
= Proposition 3.4 (v).

The argument is the paper's.  A corner `v` of a face `sigma` of size `N >= 14` has degree three
or four (degree five is impossible next to such a large face), and positive curvature then forces
its face vector to be one of the rows of table 10.1: `(3,3,N)`, `(3,c,N)` with `c <= 6`,
`(3,3,3,N)`, or a row of the paper's set `A`, namely `(3,a,N)` with `7 <= a <= 10` -- or else the
corner has no triangle at all, and the pairing vanishes there (`sec10_vector`).  The rows outside
`A` have charge `cv = K(v) - 2/209` at least `2 * c2 = 0.032` when the pairing is at least one and
at least `c2 = 0.016` when it is `1/2`; the rows of `A` have the pairing exactly one and charge at
least `c1 = -0.0078` (`sec10_charge_one`, `_half`, `_quad`, `_special`; all the extremes are at
`N = 39` except the `A` rows, whose worst admissible case is `a = 8`, `N = 23`, with
`cv = -895/115368`).

Definition 10.1 shares the charge of each corner over those of its two boundary edges whose
opposite face is a triangle -- half each if both are, all of it if one is -- which is well defined
because a corner with no such edge has no triangle at all and so no charge
(`sec10_share_split`).  Lemma 10.2 is the resulting double-counting identity; here the sharing is
phrased on the darts of the face, where the backward edge of a dart is the forward edge of its
predecessor (`sec10_bwd_fwd`), so the identity is a single cyclic shift of a sum over
`Finset.range N` (`sum_range_shift`).

The per-edge estimate (`sec10_edge_bound`, paper lines 1940-1966) is the heart: a boundary edge
whose opposite face is a triangle receives at least `0.0002`.  Its three cases are: no endpoint in
`A` (`0.008 + 0.008`), exactly one (`-0.0078 + 0.008 = 0.0002`, with no slack whatsoever) and both
(`2 * (-0.0078) + 0.023 = 0.0074`), the last using the charge of the triangle's apex.  An
`A`-endpoint has only one triangle on its two boundary edges, so its share is its whole charge.
The apex of such an edge has degree three and face vector `(3,a2,a1)` with both `a1, a2` in
`[7,10]` (`sec10_apex_vector`), so it is not a corner of `sigma` (`sec10_apex_not_corner`) and
distinct edges have distinct apexes (`sec10_apex_ne`): the apex charges may therefore be added to
the boundary sum (`sec10_localise`, the variant of the usual localisation that only needs the
charge to be non-negative off the face).

Everything before `sec10_vector` is the standard toolkit of this tree: the rotation and face
walks, the corner identity (the face vector of a boundary vertex of a face is the face itself plus
the faces across its two boundary edges at that vertex), the curvature layer
(`K(v) = 1 - deg(v)/2 + sum of the reciprocals of f(v)`, paper section 1.1), and the localisation
of a `finsum` over all vertices to the boundary walk of a face of size at least twelve. -/

namespace OMA.Sec10

open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)}
/-! ### Shape lemmas for literal face vectors -/
private theorem mem_triple (p q s j : ℕ) :
    j ∈ ({p, q, s} : Multiset ℕ) ↔ (j = p ∨ j = q ∨ j = s) := by simp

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

/-! ### Section 10 (face sizes 14..39 except 19), = Proposition 3.4 (v)

Paper: L. Ghidelli, arXiv:1708.08502v2, section 10 (lines 1857-1966), definition 10.1, lemma 10.2
and table 10.1.  The design, with the exact charges and the three per-edge cases, is in
`archive/section-10-plan.md`; every numeric claim there is checked by `work/check-sec10.py`.

Part 1 (this block): the corner classification and the charge of each row of table 10.1.  As in
section 11, the classification is pure curvature arithmetic -- no structural lemma of section 2 is
needed -- because a corner of a face of size `N >= 14` has degree 3 or 4, and
* degree 4 forces `{3,3,3,N}` (`K({3,3,4,14}) < 0`), and
* degree 3 forces `{3,c,N}` with `c <= 10` (`K({3,11,14}) < 0`),
so table 10.1's rows `c in {3,4,5,6}` and `c in [7,10]` (the latter under the admissibility side
condition `c * N < 6 * (c + N)`, which *is* `K({3,c,N}) > 0`) exhaust every corner that has a
triangle at all. -/

/-- Rotating a three-element literal. -/
private theorem rot3 (x y z : ℕ) : ({x, y, z} : Multiset ℕ) = {y, z, x} := by
  ext a
  simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
  ring

/-- Swapping the first two entries of a three-element literal. -/
private theorem swap3 (x y z : ℕ) : ({x, y, z} : Multiset ℕ) = {y, x, z} := by
  ext a
  simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
  ring

/-- Rotating a four-element literal. -/
private theorem rot4 (x y z w : ℕ) : ({x, y, z, w} : Multiset ℕ) = {y, z, w, x} := by
  ext a
  simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
  ring

/-- **Table 10.1, the structure of a corner of a face of size `N >= 14`.**  `g` is a boundary dart
of the face at the corner and `p` the previous one, so the faces across the two boundary edges at
the corner have sizes `|face g.symm|` (the forward edge) and `|face p.symm|` (the backward edge).
Either the corner has no triangle at all -- then the pairing vanishes there -- or it is one of the
rows of table 10.1, and then at least one of its two boundary edges carries a triangle.  For the
rows `{3,a,N}` with `a >= 7` (the paper's set `A`, the only rows with possibly negative charge)
*exactly* one of the two boundary edges carries the triangle. -/
private theorem sec10_vector (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (p g : G.Dart) (hpg : faceSuccessor r p = g) (N : ℕ) (hN : 14 ≤ N)
    (hNg : faceSize r g = N) :
    3 ∉ Multiset.map (faceSize r)
          (Finset.univ.filter (fun d : G.Dart => d.fst = g.fst)).val
      ∨ ((Multiset.map (faceSize r)
              (Finset.univ.filter (fun d : G.Dart => d.fst = g.fst)).val = {3, 3, 3, N}
            ∨ ∃ c, 3 ≤ c ∧ c ≤ 6 ∧ Multiset.map (faceSize r)
              (Finset.univ.filter (fun d : G.Dart => d.fst = g.fst)).val = {3, c, N})
          ∧ (faceSize r g.symm = 3 ∨ faceSize r p.symm = 3))
      ∨ (∃ a, 7 ≤ a ∧ a ≤ 10 ∧ Multiset.map (faceSize r)
              (Finset.univ.filter (fun d : G.Dart => d.fst = g.fst)).val = {3, a, N}
          ∧ ((faceSize r g.symm = 3 ∧ faceSize r p.symm = a)
            ∨ (faceSize r g.symm = a ∧ faceSize r p.symm = 3))) := by
  classical
  have hdhi := deg_le_five r g.fst hf (hpos g.fst)
  have hbge := hf g.symm
  have hage := hf p.symm
  have hNi : ((N : ℕ) : ℚ)⁻¹ ≤ 1 / 14 := inv_le_one_div_of_le N 14 (by norm_num) hN
  rcases corner_cases r hrot p g hpg (hdeg3 g.fst) hdhi with h3 | ⟨x, h4⟩ | ⟨x, y, h5⟩
  · -- degree three: the face vector is `{N, |face g.symm|, |face p.symm|}`
    rw [hNg] at h3
    have hKp := hpos g.fst
    rw [curv_triple r g.fst N (faceSize r g.symm) (faceSize r p.symm) h3] at hKp
    by_cases hb : faceSize r g.symm = 3
    · by_cases ha : faceSize r p.symm = 3
      · -- `{3,3,N}`
        refine Or.inr (Or.inl ⟨Or.inr ⟨3, le_refl 3, by norm_num, ?_⟩, Or.inl hb⟩)
        rw [h3, hb, ha]
        exact rot3 N 3 3
      · -- `{3,c,N}` with `c = |face p.symm| /= 3`
        have hbq : ((faceSize r g.symm : ℕ) : ℚ)⁻¹ = 1 / 3 := by rw [hb]; norm_num
        have hau : faceSize r p.symm ≤ 10 := by
          by_contra hc
          have h1 : ((faceSize r p.symm : ℕ) : ℚ)⁻¹ ≤ 1 / 11 :=
            inv_le_one_div_of_le _ 11 (by norm_num) (by omega)
          linarith
        by_cases hsmall : faceSize r p.symm ≤ 6
        · refine Or.inr (Or.inl ⟨Or.inr ⟨faceSize r p.symm, hage, hsmall, ?_⟩, Or.inl hb⟩)
          rw [h3, hb]
          exact rot3 N 3 _
        · refine Or.inr (Or.inr ⟨faceSize r p.symm, by omega, hau, ?_, Or.inl ⟨hb, rfl⟩⟩)
          rw [h3, hb]
          exact rot3 N 3 _
    · by_cases ha : faceSize r p.symm = 3
      · -- `{3,c,N}` with `c = |face g.symm| /= 3`
        have haq : ((faceSize r p.symm : ℕ) : ℚ)⁻¹ = 1 / 3 := by rw [ha]; norm_num
        have hbu : faceSize r g.symm ≤ 10 := by
          by_contra hc
          have h1 : ((faceSize r g.symm : ℕ) : ℚ)⁻¹ ≤ 1 / 11 :=
            inv_le_one_div_of_le _ 11 (by norm_num) (by omega)
          linarith
        by_cases hsmall : faceSize r g.symm ≤ 6
        · refine Or.inr (Or.inl ⟨Or.inr ⟨faceSize r g.symm, hbge, hsmall, ?_⟩, Or.inr ha⟩)
          rw [h3, ha]
          exact (rot3 N _ 3).trans (swap3 _ 3 N)
        · refine Or.inr (Or.inr ⟨faceSize r g.symm, by omega, hbu, ?_, Or.inr ⟨rfl, ha⟩⟩)
          rw [h3, ha]
          exact (rot3 N _ 3).trans (swap3 _ 3 N)
      · -- no triangle at the corner
        refine Or.inl ?_
        rw [h3]
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
        push_neg
        exact ⟨by omega, fun hh => hb hh.symm, fun hh => ha hh.symm⟩
  · -- degree four: every other face is a triangle
    rw [hNg] at h4
    have hx3 : 3 ≤ x := mem_face_vector_ge_three r hf g.fst _ h4 x (by simp)
    have hKp := hpos g.fst
    rw [curv_quad r g.fst N (faceSize r g.symm) x (faceSize r p.symm) h4] at hKp
    have hb3 : ((faceSize r g.symm : ℕ) : ℚ)⁻¹ ≤ 1 / 3 :=
      inv_le_one_div_of_le _ 3 (by norm_num) hbge
    have ha3 : ((faceSize r p.symm : ℕ) : ℚ)⁻¹ ≤ 1 / 3 :=
      inv_le_one_div_of_le _ 3 (by norm_num) hage
    have hx3' : ((x : ℕ) : ℚ)⁻¹ ≤ 1 / 3 := inv_le_one_div_of_le _ 3 (by norm_num) hx3
    have heb : faceSize r g.symm = 3 := by
      by_contra hc
      have : ((faceSize r g.symm : ℕ) : ℚ)⁻¹ ≤ 1 / 4 :=
        inv_le_one_div_of_le _ 4 (by norm_num) (by omega)
      linarith
    have hea : faceSize r p.symm = 3 := by
      by_contra hc
      have : ((faceSize r p.symm : ℕ) : ℚ)⁻¹ ≤ 1 / 4 :=
        inv_le_one_div_of_le _ 4 (by norm_num) (by omega)
      linarith
    have hex : x = 3 := by
      by_contra hc
      have : ((x : ℕ) : ℚ)⁻¹ ≤ 1 / 4 := inv_le_one_div_of_le _ 4 (by norm_num) (by omega)
      linarith
    refine Or.inr (Or.inl ⟨Or.inl ?_, Or.inl heb⟩)
    rw [h4, heb, hea, hex]
    exact rot4 N 3 3 3
  · -- degree five is impossible next to a face of size at least fourteen
    exfalso
    rw [hNg] at h5
    have hx3 : 3 ≤ x := mem_face_vector_ge_three r hf g.fst _ h5 x (by simp)
    have hy3 : 3 ≤ y := mem_face_vector_ge_three r hf g.fst _ h5 y (by simp)
    have hKp := hpos g.fst
    rw [curv_quint r g.fst N (faceSize r g.symm) x y (faceSize r p.symm) h5] at hKp
    have hb3 : ((faceSize r g.symm : ℕ) : ℚ)⁻¹ ≤ 1 / 3 :=
      inv_le_one_div_of_le _ 3 (by norm_num) hbge
    have ha3 : ((faceSize r p.symm : ℕ) : ℚ)⁻¹ ≤ 1 / 3 :=
      inv_le_one_div_of_le _ 3 (by norm_num) hage
    have hx3' : ((x : ℕ) : ℚ)⁻¹ ≤ 1 / 3 := inv_le_one_div_of_le _ 3 (by norm_num) hx3
    have hy3' : ((y : ℕ) : ℚ)⁻¹ ≤ 1 / 3 := inv_le_one_div_of_le _ 3 (by norm_num) hy3
    linarith

/-! #### The charge of each row of table 10.1

`c2 = 0.016` is the amount each non-`A` corner must be able to give to *each* of its (at most two)
boundary edges that carry a triangle, so the bound proved here is `t(v) >= 2 * 0.008 = 0.016` for
the rows with `phi >= 1` and `t(v) >= 0.016` for the rows with `phi >= 1/2` (where the corner has
exactly one such edge, and the row's charge is at least `2 * 0.016`).  `c1 = -0.0078` is the floor
for the rows `{3,a,N}`, `a in [7,10]`.  All the extremes are at `N = 39` except for the `A` rows,
whose worst admissible case is `a = 8`, `N = 23` (`cv = -895/115368 = -0.00775778`). -/

/-- The rows `{3,3,N}` and `{3,6,N}` of table 10.1, where the pairing is at least 1. -/
private theorem sec10_charge_one (c N : ℕ) (hc : c = 3 ∨ c = 6) (hN : 14 ≤ N) (hN39 : N ≤ 39) (q : ℚ)
    (hq : 1 ≤ q) :
    (16 : ℚ) / 1000 ≤
      ((((3 : ℕ) : ℚ)⁻¹ + ((c : ℕ) : ℚ)⁻¹ + ((N : ℕ) : ℚ)⁻¹ - 1 / 2) - 2 / 209) * q := by
  have h3 : ((3 : ℕ) : ℚ)⁻¹ = 1 / 3 := by norm_num
  have hNi : (1 : ℚ) / 39 ≤ ((N : ℕ) : ℚ)⁻¹ := one_div_le_inv_of_le N 39 (by omega) hN39
  have hbr : (16 : ℚ) / 1000 ≤
      (((3 : ℕ) : ℚ)⁻¹ + ((c : ℕ) : ℚ)⁻¹ + ((N : ℕ) : ℚ)⁻¹ - 1 / 2) - 2 / 209 := by
    rcases hc with rfl | rfl
    · have hc' : ((3 : ℕ) : ℚ)⁻¹ = 1 / 3 := by norm_num
      linarith
    · have hc' : ((6 : ℕ) : ℚ)⁻¹ = 1 / 6 := by norm_num
      linarith
  nlinarith [hbr, hq]

/-- The rows `{3,4,N}` and `{3,5,N}` of table 10.1, where the pairing is at least `1/2`. -/
private theorem sec10_charge_half (c N : ℕ) (hc : c = 4 ∨ c = 5) (hN : 14 ≤ N) (hN39 : N ≤ 39) (q : ℚ)
    (hq : 1 / 2 ≤ q) :
    (16 : ℚ) / 1000 ≤
      ((((3 : ℕ) : ℚ)⁻¹ + ((c : ℕ) : ℚ)⁻¹ + ((N : ℕ) : ℚ)⁻¹ - 1 / 2) - 2 / 209) * q := by
  have h3 : ((3 : ℕ) : ℚ)⁻¹ = 1 / 3 := by norm_num
  have hNi : (1 : ℚ) / 39 ≤ ((N : ℕ) : ℚ)⁻¹ := one_div_le_inv_of_le N 39 (by omega) hN39
  have hbr : (32 : ℚ) / 1000 ≤
      (((3 : ℕ) : ℚ)⁻¹ + ((c : ℕ) : ℚ)⁻¹ + ((N : ℕ) : ℚ)⁻¹ - 1 / 2) - 2 / 209 := by
    rcases hc with rfl | rfl
    · have hc' : ((4 : ℕ) : ℚ)⁻¹ = 1 / 4 := by norm_num
      linarith
    · have hc' : ((5 : ℕ) : ℚ)⁻¹ = 1 / 5 := by norm_num
      linarith
  nlinarith [hbr, hq]

/-- The row `{3,3,3,N}` of table 10.1, where the pairing is at least 1. -/
private theorem sec10_charge_quad (N : ℕ) (hN : 14 ≤ N) (hN39 : N ≤ 39) (q : ℚ) (hq : 1 ≤ q) :
    (16 : ℚ) / 1000 ≤
      ((((3 : ℕ) : ℚ)⁻¹ + ((3 : ℕ) : ℚ)⁻¹ + ((3 : ℕ) : ℚ)⁻¹ + ((N : ℕ) : ℚ)⁻¹ - 1) - 2 / 209)
        * q := by
  have h3 : ((3 : ℕ) : ℚ)⁻¹ = 1 / 3 := by norm_num
  have hNi : (1 : ℚ) / 39 ≤ ((N : ℕ) : ℚ)⁻¹ := one_div_le_inv_of_le N 39 (by omega) hN39
  have hbr : (16 : ℚ) / 1000 ≤
      (((3 : ℕ) : ℚ)⁻¹ + ((3 : ℕ) : ℚ)⁻¹ + ((3 : ℕ) : ℚ)⁻¹ + ((N : ℕ) : ℚ)⁻¹ - 1) - 2 / 209 := by
    linarith
  nlinarith [hbr, hq]

/-- **The rows `{3,a,N}` with `a` in `[7,10]`** -- the paper's set `A`, the only corners whose
charge can be negative.  The side condition `a * N < 6 * (a + N)` is `K(v) > 0` cleared of
denominators, i.e. exactly table 4.4's ranges (`a = 7` any `N`, `a = 8` up to 23, `a = 9` up to 17,
`a = 10` only 14); the minimum `-895/115368 = -0.0077578` is at `a = 8`, `N = 23`. -/
private theorem sec10_charge_special (a N : ℕ) (ha : 7 ≤ a) (ha10 : a ≤ 10) (hN : 14 ≤ N)
    (hN39 : N ≤ 39) (hadm : a * N < 6 * (a + N)) :
    (-78 : ℚ) / 10000 ≤
      (((3 : ℕ) : ℚ)⁻¹ + ((a : ℕ) : ℚ)⁻¹ + ((N : ℕ) : ℚ)⁻¹ - 1 / 2) - 2 / 209 := by
  have h3 : ((3 : ℕ) : ℚ)⁻¹ = 1 / 3 := by norm_num
  interval_cases a
  · have hNi : (1 : ℚ) / 39 ≤ ((N : ℕ) : ℚ)⁻¹ := one_div_le_inv_of_le N 39 (by omega) hN39
    have ha' : ((7 : ℕ) : ℚ)⁻¹ = 1 / 7 := by norm_num
    linarith
  · have hNb : N ≤ 23 := by omega
    have hNi : (1 : ℚ) / 23 ≤ ((N : ℕ) : ℚ)⁻¹ := one_div_le_inv_of_le N 23 (by omega) hNb
    have ha' : ((8 : ℕ) : ℚ)⁻¹ = 1 / 8 := by norm_num
    linarith
  · have hNb : N ≤ 17 := by omega
    have hNi : (1 : ℚ) / 17 ≤ ((N : ℕ) : ℚ)⁻¹ := one_div_le_inv_of_le N 17 (by omega) hNb
    have ha' : ((9 : ℕ) : ℚ)⁻¹ = 1 / 9 := by norm_num
    linarith
  · have hNb : N = 14 := by omega
    have hNi : ((N : ℕ) : ℚ)⁻¹ = 1 / 14 := by rw [hNb]; norm_num
    have ha' : ((10 : ℕ) : ℚ)⁻¹ = 1 / 10 := by norm_num
    linarith

/-! #### The apex of an edge both of whose endpoints are special

Paper lines 1940-1960, the third case of the per-edge estimate: if both endpoints of a
`sigma`-edge whose opposite face is a triangle are special corners `{3,a,N}` with `a` in `[7,10]`,
then rule `(R(3,a1,a2))` makes the third vertex `w` of that triangle special and sends
`c3 = 0.023` to `sigma`.  H4's apex clause supplies that charge; what has to be proved here is
that `w` is **not** a corner of `sigma` (so its charge is not already counted in the boundary sum)
and that two different boundary edges never share an apex.  Both follow from `f(w) = {3,a2,a1}`,
which is read off the triangle itself -- the darts `e.symm`, `s1`, `s2` -- through
`corner_vector_deg3`, with no rotation bookkeeping at all. -/

/-- A vertex whose face vector has three entries has degree three. -/
private theorem deg_of_vector_triple (r : Equiv.Perm G.Dart) (v : Fin n) (x y z : ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun d : G.Dart => d.fst = v)).val
      = {x, y, z}) : Nat.card (G.neighborSet v) = 3 := by
  have hc := congrArg Multiset.card hm
  rw [Multiset.card_map, card_triple] at hc
  rw [← darts_card_eq_deg]
  exact hc

/-- Every entry of a face vector is the size of a face at that vertex. -/
private theorem mem_vector_dart (r : Equiv.Perm G.Dart) (v : Fin n) (m : Multiset ℕ)
    (hm : Multiset.map (faceSize r) (Finset.univ.filter (fun d : G.Dart => d.fst = v)).val = m)
    (j : ℕ) (hj : j ∈ m) : ∃ d : G.Dart, d.fst = v ∧ faceSize r d = j := by
  rw [← hm] at hj
  obtain ⟨d, hd, hfd⟩ := Multiset.mem_map.1 hj
  rw [Finset.mem_val, Finset.mem_filter] at hd
  exact ⟨d, hd.2, hfd⟩

/-- Neighbouring darts of a face have the same face size. -/
private theorem faceSize_succ (r : Equiv.Perm G.Dart) (d : G.Dart) :
    faceSize r (faceSuccessor r d) = faceSize r d := faceSize_iterate r d 1

/-- A triangle closes up: the successor of its third dart is its first. -/
private theorem tri_close (r : Equiv.Perm G.Dart) (d s1 s2 : G.Dart)
    (hs1 : faceSuccessor r d = s1) (hs2 : faceSuccessor r s1 = s2) (h3 : faceSize r d = 3) :
    faceSuccessor r s2 = d := by
  have h := dσ_returns_after_faceSize r d
  rw [h3] at h
  rw [← hs2, ← hs1]
  exact h

/-- **The face vector of the apex.**  `e` is a boundary dart of `sigma` whose opposite face is a
triangle, `s1` and `s2` are the other two darts of that triangle (`s1` starts at `e.fst`, `s2` at
the apex), and both endpoints of `e` are special corners.  Then the apex has degree three and face
vector `{3, a2, a1}`; in particular no face at the apex has size `N`, so the apex is not a corner
of `sigma`. -/
private theorem sec10_apex_vector (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (e s1 s2 : G.Dart) (hs1 : faceSuccessor r e.symm = s1) (hs2 : faceSuccessor r s1 = s2)
    (N a1 a2 : ℕ) (hN : 14 ≤ N) (hNe : faceSize r e = N) (htri : faceSize r e.symm = 3)
    (ha1 : 7 ≤ a1) (ha1u : a1 ≤ 10) (ha2 : 7 ≤ a2) (ha2u : a2 ≤ 10)
    (hv1 : Multiset.map (faceSize r) (Finset.univ.filter (fun d : G.Dart => d.fst = e.fst)).val
      = {3, a1, N})
    (hv2 : Multiset.map (faceSize r) (Finset.univ.filter (fun d : G.Dart => d.fst = e.snd)).val
      = {3, a2, N}) :
    Multiset.map (faceSize r) (Finset.univ.filter (fun d : G.Dart => d.fst = s2.fst)).val
      = {3, a2, a1} := by
  classical
  have hclose : faceSuccessor r s2 = e.symm := tri_close r e.symm s1 s2 hs1 hs2 htri
  have hfs1 : faceSize r s1 = 3 := by rw [← hs1, faceSize_succ]; exact htri
  have hfs2 : faceSize r s2 = 3 := by rw [← hs2, faceSize_succ]; exact hfs1
  have hs1fst : s1.fst = e.fst := by
    rw [← hs1, faceSuccessor_fst_eq_snd r hrot e.symm]
    rfl
  have hesymmfst : (e.symm).fst = e.snd := rfl
  have hesymmsymm : (e.symm).symm = e := SimpleGraph.Dart.symm_symm e
  -- the face across the edge `e.fst--apex` has size `a1`
  have hdv1 : Nat.card (G.neighborSet s1.fst) = 3 := by
    rw [hs1fst]; exact deg_of_vector_triple r e.fst 3 a1 N hv1
  have hcv1 := corner_vector_deg3 r hrot e.symm s1 hs1 hdv1
  rw [hs1fst, hfs1, hesymmsymm, hNe, hv1] at hcv1
  have hb1 : faceSize r s1.symm = a1 := by
    obtain ⟨hsum, -, -, -, -, -, -⟩ := triple_facts 3 a1 N 3 (faceSize r s1.symm) N hcv1
    omega
  -- the face across the edge `e.snd--apex` has size `a2`
  have hdv2 : Nat.card (G.neighborSet (e.symm).fst) = 3 := by
    rw [hesymmfst]; exact deg_of_vector_triple r e.snd 3 a2 N hv2
  have hcv2 := corner_vector_deg3 r hrot s2 e.symm hclose hdv2
  rw [hesymmfst, htri, hesymmsymm, hNe, hv2] at hcv2
  have hb2 : faceSize r s2.symm = a2 := by
    obtain ⟨hsum, -, -, -, -, -, -⟩ := triple_facts 3 a2 N 3 N (faceSize r s2.symm) hcv2
    omega
  -- the apex: degrees four and five are excluded by positive curvature
  have hdhi := deg_le_five r s2.fst hf (hpos s2.fst)
  rcases corner_cases r hrot s1 s2 hs2 (hdeg3 s2.fst) hdhi with h3 | ⟨x, h4⟩ | ⟨x, y, h5⟩
  · rw [h3, hfs2, hb1, hb2]
  · exfalso
    rw [hfs2, hb1, hb2] at h4
    have hx3 : 3 ≤ x := mem_face_vector_ge_three r hf s2.fst _ h4 x (by simp)
    have hKp := hpos s2.fst
    rw [curv_quad r s2.fst 3 a2 x a1 h4] at hKp
    have h3i : ((3 : ℕ) : ℚ)⁻¹ = 1 / 3 := by norm_num
    have ha1i : ((a1 : ℕ) : ℚ)⁻¹ ≤ 1 / 7 := inv_le_one_div_of_le _ 7 (by norm_num) ha1
    have ha2i : ((a2 : ℕ) : ℚ)⁻¹ ≤ 1 / 7 := inv_le_one_div_of_le _ 7 (by norm_num) ha2
    have hxi : ((x : ℕ) : ℚ)⁻¹ ≤ 1 / 3 := inv_le_one_div_of_le _ 3 (by norm_num) hx3
    linarith
  · exfalso
    rw [hfs2, hb1, hb2] at h5
    have hx3 : 3 ≤ x := mem_face_vector_ge_three r hf s2.fst _ h5 x (by simp)
    have hy3 : 3 ≤ y := mem_face_vector_ge_three r hf s2.fst _ h5 y (by simp)
    have hKp := hpos s2.fst
    rw [curv_quint r s2.fst 3 a2 x y a1 h5] at hKp
    have h3i : ((3 : ℕ) : ℚ)⁻¹ = 1 / 3 := by norm_num
    have ha1i : ((a1 : ℕ) : ℚ)⁻¹ ≤ 1 / 7 := inv_le_one_div_of_le _ 7 (by norm_num) ha1
    have ha2i : ((a2 : ℕ) : ℚ)⁻¹ ≤ 1 / 7 := inv_le_one_div_of_le _ 7 (by norm_num) ha2
    have hxi : ((x : ℕ) : ℚ)⁻¹ ≤ 1 / 3 := inv_le_one_div_of_le _ 3 (by norm_num) hx3
    have hyi : ((y : ℕ) : ℚ)⁻¹ ≤ 1 / 3 := inv_le_one_div_of_le _ 3 (by norm_num) hy3
    linarith

/-- **The apex is not a corner of `sigma`.**  Its face vector has no entry as large as `N`. -/
private theorem sec10_apex_not_corner (r : Equiv.Perm G.Dart) (w : Fin n) (σ : G.Dart)
    (N b1 b2 : ℕ) (hN : 14 ≤ N) (hNσ : faceSize r σ = N) (hb1 : b1 ≤ 10) (hb2 : b2 ≤ 10)
    (hvec : Multiset.map (faceSize r) (Finset.univ.filter (fun d : G.Dart => d.fst = w)).val
      = {3, b1, b2}) :
    ¬ ∃ d : G.Dart, d.fst = w ∧ Quot.mk (faceSuccessor r).SameCycle d
      = Quot.mk (faceSuccessor r).SameCycle σ := by
  rintro ⟨d, hdw, hdq⟩
  have hsc : (faceSuccessor r).SameCycle σ d :=
    ((Equiv.Perm.SameCycle.equivalence (faceSuccessor r)).eqvGen_iff).1
      (Quot.eqvGen_exact hdq.symm)
  have hdN : faceSize r d = N := by rw [← faceSize_eq_of_sameCycle r σ d hsc]; exact hNσ
  have hmem : faceSize r d ∈ Multiset.map (faceSize r)
      (Finset.univ.filter (fun x : G.Dart => x.fst = w)).val :=
    Multiset.mem_map.2 ⟨d, by rw [Finset.mem_val, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hdw⟩,
      rfl⟩
  rw [hvec, hdN] at hmem
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
  omega

/-- **Two different boundary edges never share an apex.**  The apex's face vector has a single
triangle, so the two triangles coincide, and then the two edges do. -/
private theorem sec10_apex_ne (r : Equiv.Perm G.Dart)
    (d d' s1 s2 t1 t2 : G.Dart) (b1 b2 : ℕ) (hb1 : 7 ≤ b1) (hb2 : 7 ≤ b2)
    (hs1 : faceSuccessor r d.symm = s1) (hs2 : faceSuccessor r s1 = s2)
    (ht1 : faceSuccessor r d'.symm = t1) (ht2 : faceSuccessor r t1 = t2)
    (htri : faceSize r d.symm = 3) (htri' : faceSize r d'.symm = 3)
    (hvec : Multiset.map (faceSize r)
        (Finset.univ.filter (fun x : G.Dart => x.fst = s2.fst)).val = {3, b1, b2})
    (hsame : s2.fst = t2.fst) : d = d' := by
  classical
  have hfs2 : faceSize r s2 = 3 := by
    rw [← hs2, faceSize_succ, ← hs1, faceSize_succ]; exact htri
  have hft2 : faceSize r t2 = 3 := by
    rw [← ht2, faceSize_succ, ← ht1, faceSize_succ]; exact htri'
  by_cases hst : s2 = t2
  · have h1 : faceSuccessor r s2 = d.symm := tri_close r d.symm s1 s2 hs1 hs2 htri
    have h2 : faceSuccessor r t2 = d'.symm := tri_close r d'.symm t1 t2 ht1 ht2 htri'
    rw [hst, h2] at h1
    have := congrArg SimpleGraph.Dart.symm h1
    simpa using this.symm
  · exfalso
    have hmem1 : s2 ∈ Finset.univ.filter (fun x : G.Dart => x.fst = s2.fst) := by
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, rfl⟩
    have hmem2 : t2 ∈ Finset.univ.filter (fun x : G.Dart => x.fst = s2.fst) := by
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hsame.symm⟩
    have hnodup : ({s2, t2} : Multiset G.Dart).Nodup := by simp [hst]
    have hsub : ({s2, t2} : Multiset G.Dart) ≤
        (Finset.univ.filter (fun x : G.Dart => x.fst = s2.fst)).val := by
      refine (Multiset.le_iff_subset hnodup).2 ?_
      intro x hx
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · rw [Finset.mem_val]; exact hmem1
      · rw [Finset.mem_val]; exact hmem2
    have hmap : Multiset.map (faceSize r) ({s2, t2} : Multiset G.Dart) ≤
        Multiset.map (faceSize r)
          (Finset.univ.filter (fun x : G.Dart => x.fst = s2.fst)).val :=
      Multiset.map_le_map hsub
    have hcount := Multiset.count_le_of_le 3 hmap
    have hmapval : Multiset.map (faceSize r) ({s2, t2} : Multiset G.Dart) = {3, 3} := by
      simp [hfs2, hft2]
    have hb1' : (3 : ℕ) ≠ b1 := by omega
    have hb2' : (3 : ℕ) ≠ b2 := by omega
    have hc1 : Multiset.count 3 ({3, 3} : Multiset ℕ) = 2 := by decide
    have hc2 : Multiset.count 3 ({3, b1, b2} : Multiset ℕ) = 1 := by
      simp [Multiset.count_cons, hb1', hb2']
    rw [hmapval, hvec, hc1, hc2] at hcount
    omega

/-! #### The counting layer (definition 10.1 and lemma 10.2)

Paper lines 1890-1939.  Definition 10.1 shares the charge of each corner over the boundary edges
at it whose opposite face is a triangle -- half each if there are two, all of it if there is one --
and lemma 10.2 is the double-counting identity that results.  Here the sharing is phrased on the
darts of the face: for a boundary dart `d` the *forward* edge at `d.fst` is the one `d` traverses,
whose opposite face has size `faceSize r d.symm`, and the *backward* edge is the one the previous
dart traverses, of size `faceSize r ((faceSuccessor r).symm d).symm`.  The backward size at
`faceSuccessor r d` is the forward size at `d` (`sec10_bwd_fwd`), so lemma 10.2 becomes a single
cyclic shift of a sum over `Finset.range N` (`sum_range_shift`). -/

/-- A cyclic sum may be shifted by one: if `g N = g 0` then summing `g (i + 1)` over `i < N` is the
same as summing `g i`. -/
private theorem sum_range_shift (N : ℕ) (g : ℕ → ℚ) (h : g N = g 0) :
    ∑ i ∈ Finset.range N, g (i + 1) = ∑ i ∈ Finset.range N, g i := by
  have h1 : ∑ i ∈ Finset.range (N + 1), g i = ∑ i ∈ Finset.range N, g (i + 1) + g 0 :=
    Finset.sum_range_succ' g N
  have h2 : ∑ i ∈ Finset.range (N + 1), g i = ∑ i ∈ Finset.range N, g i + g N :=
    Finset.sum_range_succ g N
  rw [h] at h2
  linarith

/-- The boundary walk of a face returns to its starting dart after `|face|` steps. -/
private theorem face_iterate_return (r : Equiv.Perm G.Dart) (d : G.Dart) (N : ℕ)
    (hN : faceSize r d = N) : (faceSuccessor r)^[N] d = d := by
  have h := dσ_returns_after_faceSize r d
  rw [hN] at h
  exact h

/-- **The backward edge of a dart is the forward edge of its predecessor.**  This is what turns the
double counting of lemma 10.2 into one cyclic shift. -/
private theorem sec10_bwd_fwd (r : Equiv.Perm G.Dart) (d : G.Dart) :
    faceSize r ((faceSuccessor r).symm (faceSuccessor r d)).symm = faceSize r d.symm := by
  rw [Equiv.symm_apply_apply]

/-- **Definition 10.1, the two shares of a corner's charge.**  `a` is what the corner gives to its
forward boundary edge and `b` what it gives to its backward one; together they are its whole
charge, because a corner with no triangle across either boundary edge has no triangle at all and so
no charge (the third hypothesis, which is the contrapositive of `sec10_vector`'s first branch). -/
private theorem sec10_share_split (fw bw : ℕ) (t a b : ℚ)
    (ha : a = if fw = 3 then (if bw = 3 then t / 2 else t) else 0)
    (hb : b = if bw = 3 then (if fw = 3 then t / 2 else t) else 0)
    (hz : fw ≠ 3 → bw ≠ 3 → t = 0) : a + b = t := by
  subst ha
  subst hb
  split_ifs
  · ring
  · ring
  · ring
  · have ht := hz (by assumption) (by assumption)
    linarith

/-- **A boundary edge whose opposite face is not a triangle receives nothing.** -/
private theorem sec10_edge_zero (fw1 bw1 fw2 bw2 : ℕ) (t1 t2 a b apx : ℚ)
    (hlink : bw2 = fw1) (h3 : fw1 ≠ 3) (hapx : 0 ≤ apx)
    (ha : a = if fw1 = 3 then (if bw1 = 3 then t1 / 2 else t1) else 0)
    (hb : b = if bw2 = 3 then (if fw2 = 3 then t2 / 2 else t2) else 0) :
    (0 : ℚ) ≤ a + b + apx := by
  subst hlink
  rw [if_neg h3] at ha
  rw [if_neg h3] at hb
  rw [ha, hb]
  linarith

/-- **The per-edge estimate** (paper lines 1940-1966).  `fw1`/`bw1` are the forward and backward
face sizes at the first endpoint of a boundary edge whose opposite face is a triangle, `fw2`/`bw2`
those at its second endpoint -- so `bw2 = fw1 = 3` -- `t1`/`t2` are the two charges, `a` is the
first endpoint's forward share, `b` the second endpoint's backward share and `apx` the apex's
charge.  The four alternatives of `hcase` are the paper's three cases: no endpoint in `A`
(`0.008 + 0.008`), exactly one (`-0.0078 + 0.008 = 0.0002`, with no slack at all) and both
(`2 * (-0.0078) + 0.023 = 0.0074`).  An `A`-endpoint has only one triangle on its two boundary
edges, which is why its share is its whole charge. -/
private theorem sec10_edge_bound (fw1 bw1 fw2 bw2 : ℕ) (t1 t2 a b apx : ℚ)
    (hlink : bw2 = fw1) (h3 : fw1 = 3) (hapx : 0 ≤ apx)
    (ha : a = if fw1 = 3 then (if bw1 = 3 then t1 / 2 else t1) else 0)
    (hb : b = if bw2 = 3 then (if fw2 = 3 then t2 / 2 else t2) else 0)
    (hcase : ((16 : ℚ) / 1000 ≤ t1 ∧ (16 : ℚ) / 1000 ≤ t2)
      ∨ ((-78 : ℚ) / 10000 ≤ t1 ∧ bw1 ≠ 3 ∧ (16 : ℚ) / 1000 ≤ t2)
      ∨ ((16 : ℚ) / 1000 ≤ t1 ∧ (-78 : ℚ) / 10000 ≤ t2 ∧ fw2 ≠ 3)
      ∨ ((-78 : ℚ) / 10000 ≤ t1 ∧ bw1 ≠ 3 ∧ (-78 : ℚ) / 10000 ≤ t2 ∧ fw2 ≠ 3
          ∧ (23 : ℚ) / 1000 ≤ apx)) :
    (2 : ℚ) / 10000 ≤ a + b + apx := by
  subst hlink
  rw [if_pos h3] at ha
  rw [if_pos h3] at hb
  rcases hcase with ⟨k1, k2⟩ | ⟨k1, kb, k2⟩ | ⟨k1, k2, kf⟩ | ⟨k1, kb, k2, kf, kapx⟩
  · rw [ha, hb]
    rcases eq_or_ne bw1 3 with e1 | e1 <;> rcases eq_or_ne fw2 3 with e2 | e2
    · rw [if_pos e1, if_pos e2]; linarith
    · rw [if_pos e1, if_neg e2]; linarith
    · rw [if_neg e1, if_pos e2]; linarith
    · rw [if_neg e1, if_neg e2]; linarith
  · rw [ha, hb, if_neg kb]
    rcases eq_or_ne fw2 3 with e2 | e2
    · rw [if_pos e2]; linarith
    · rw [if_neg e2]; linarith
  · rw [ha, hb, if_neg kf]
    rcases eq_or_ne bw1 3 with e1 | e1
    · rw [if_pos e1]; linarith
    · rw [if_neg e1]; linarith
  · rw [ha, hb, if_neg kb, if_neg kf]; linarith

/-- The total apex charge is `c` for each bad edge. -/
private theorem sum_ite_const (N : ℕ) (bad : ℕ → Prop) [DecidablePred bad] (c : ℚ) :
    ∑ i ∈ Finset.range N, (if bad i then c else 0)
      = (((Finset.range N).filter bad).card : ℚ) * c := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]

/-- Distinct bad edges have distinct apexes, so there are as many apexes as bad edges. -/
private theorem sec10_apex_card (N : ℕ) (bad : ℕ → Prop) [DecidablePred bad] (ap : ℕ → Fin n)
    (hinj : ∀ i, i < N → bad i → ∀ j, j < N → bad j → ap i = ap j → i = j) :
    ((((Finset.range N).filter bad).image ap).card : ℚ)
      = (((Finset.range N).filter bad).card : ℚ) := by
  have h : ((((Finset.range N).filter bad).image ap).card)
      = (((Finset.range N).filter bad).card) := by
    refine Finset.card_image_of_injOn ?_
    intro i hi j hj hij
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_range] at hi hj
    exact hinj i hi.1 hi.2 j hj.1 hj.2 hij
  exact_mod_cast h

/-- **Localisation with the apexes.**  The variant of `big_sum_localise` this section needs: the
charge `F` does not vanish off the face -- H4's non-incidence clause only makes it non-negative --
and the apexes of the bad boundary edges, which are not corners, each carry at least `c`.  So the
boundary sum plus `c` for every apex is a lower bound for the total charge. -/
private theorem sec10_localise (r : Equiv.Perm G.Dart)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v)) (d : G.Dart) (N : ℕ) (hN : 12 ≤ N)
    (hNd : faceSize r d = N) (F : Fin n → ℚ) (c : ℚ) (W : Finset (Fin n))
    (hout : ∀ v, (¬ ∃ e : G.Dart, e.fst = v ∧
        Quot.mk (faceSuccessor r).SameCycle e = Quot.mk (faceSuccessor r).SameCycle d) →
      0 ≤ F v)
    (hWc : ∀ v ∈ W, c ≤ F v)
    (hWdisj : ∀ v ∈ W, ∀ i, i < N → ((faceSuccessor r)^[i] d).fst ≠ v) :
    ∑ i ∈ Finset.range N, F ((faceSuccessor r)^[i] d).fst + (W.card : ℚ) * c
      ≤ ∑ᶠ v, F v := by
  classical
  have hinj : ∀ x ∈ Finset.range N, ∀ y ∈ Finset.range N,
      ((faceSuccessor r)^[x] d).fst = ((faceSuccessor r)^[y] d).fst → x = y := by
    intro x hx y hy hxy
    by_contra hne
    exact big_vertices_distinct r hf hpos hdeg3 d N hN hNd x y (Finset.mem_range.1 hx)
      (Finset.mem_range.1 hy) hne hxy
  have himg : ∑ v ∈ (Finset.range N).image (fun i => ((faceSuccessor r)^[i] d).fst), F v
      = ∑ i ∈ Finset.range N, F ((faceSuccessor r)^[i] d).fst := Finset.sum_image hinj
  have hdisj : Disjoint ((Finset.range N).image (fun i => ((faceSuccessor r)^[i] d).fst)) W := by
    refine Finset.disjoint_left.2 ?_
    intro x hx hxW
    obtain ⟨i, hi, hix⟩ := Finset.mem_image.1 hx
    exact hWdisj x hxW i (Finset.mem_range.1 hi) hix
  have hunion : ∑ v ∈ ((Finset.range N).image (fun i => ((faceSuccessor r)^[i] d).fst)) ∪ W, F v
      = ∑ v ∈ (Finset.range N).image (fun i => ((faceSuccessor r)^[i] d).fst), F v
        + ∑ v ∈ W, F v := Finset.sum_union hdisj
  have hWsum : (W.card : ℚ) * c ≤ ∑ v ∈ W, F v := by
    calc (W.card : ℚ) * c = ∑ _v ∈ W, c := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ W, F v := Finset.sum_le_sum hWc
  have hle : ∑ v ∈ ((Finset.range N).image (fun i => ((faceSuccessor r)^[i] d).fst)) ∪ W, F v
      ≤ ∑ v ∈ (Finset.univ : Finset (Fin n)), F v := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_
    intro x _ hx
    rw [Finset.mem_union] at hx
    push_neg at hx
    refine hout x ?_
    rintro ⟨e, hev, hq⟩
    obtain ⟨i, hi, hiv⟩ := (face_incident_iff r d x).1 ⟨e, hev, hq⟩
    rw [hNd] at hi
    exact hx.1 (Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, hiv⟩)
  rw [finsum_eq_sum_of_fintype]
  linarith

/-! #### From the classification to the two numbers the edge estimate needs -/

/-- The size of the face across the forward boundary edge occurs in the corner's face vector:
`rotation g` is a dart at `g.fst` lying on that face. -/
private theorem fwd_mem_vector (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (g : G.Dart) :
    faceSize r g.symm ∈ Multiset.map (faceSize r)
      (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val := by
  classical
  refine Multiset.mem_map.2 ⟨r g, ?_, faceSize_rotation_eq_symm r g⟩
  rw [Finset.mem_val, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, rotation_preserves_fst r hrot g⟩

/-- The size of the face across the backward boundary edge occurs in the corner's face vector:
`p.symm` is itself a dart at `g.fst`. -/
private theorem bwd_mem_vector (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst) (p g : G.Dart)
    (hpg : faceSuccessor r p = g) :
    faceSize r p.symm ∈ Multiset.map (faceSize r)
      (Finset.univ.filter (fun x : G.Dart => x.fst = g.fst)).val := by
  classical
  have hps : r p.symm = g := hpg
  refine Multiset.mem_map.2 ⟨p.symm, ?_, rfl⟩
  rw [Finset.mem_val, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  rw [← hps]
  exact (rotation_preserves_fst r hrot p.symm).symm

/-- **The charge of a corner, in the form the per-edge estimate consumes.**  `q` is the pairing
value at the corner and the four hypotheses `hrow` are table 10.1, i.e. H4's fourth clause
instantiated at this corner.  The conclusion is exactly what `sec10_share_split` and
`sec10_edge_bound` ask for: the charge vanishes if neither boundary edge carries a triangle, and
otherwise the corner is one of three kinds -- charge at least `c2 = 0.016`, no triangle at all (so
neither boundary edge is a triangle, by `fwd_mem_vector`/`bwd_mem_vector`), or a row of the
paper's set `A`, where the charge is at least `c1 = -0.0078`, exactly one of the two boundary edges
carries a triangle and the face vector `{3, a, N}` with `a` in `[7,10]` is exposed, so that H4's
apex clause can be applied to the edge. -/
private theorem sec10_corner_charge (r : Equiv.Perm G.Dart)
    (hrot : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst)
    (hf : ∀ d : G.Dart, 3 ≤ faceSize r d) (hpos : ∀ v, 0 < curvature r v)
    (hdeg3 : ∀ v, 3 ≤ Nat.card (G.neighborSet v))
    (p g : G.Dart) (hpg : faceSuccessor r p = g) (N : ℕ) (hN : 14 ≤ N) (hN39 : N ≤ 39)
    (hNg : faceSize r g = N) (q : ℚ)
    (hrow : ∀ m : Multiset ℕ,
      Multiset.map (faceSize r) (Finset.univ.filter fun d : G.Dart => d.fst = g.fst).val = m →
      (3 ∉ m → q = 0) ∧
      (m = {3, 3, N} ∨ m = {3, 6, N} ∨ m = {3, 3, 3, N} → 1 ≤ q) ∧
      (m = {3, 4, N} ∨ m = {3, 5, N} → 1 / 2 ≤ q) ∧
      (∀ a, 7 ≤ a → a ≤ 10 → m = {3, a, N} → a * N < 6 * (a + N) → q = 1)) :
    (faceSize r g.symm ≠ 3 → faceSize r p.symm ≠ 3 →
        (curvature r g.fst - 2 / 209) * q = 0)
      ∧ ((16 : ℚ) / 1000 ≤ (curvature r g.fst - 2 / 209) * q
          ∨ 3 ∉ Multiset.map (faceSize r)
              (Finset.univ.filter (fun d : G.Dart => d.fst = g.fst)).val
          ∨ (∃ a, 7 ≤ a ∧ a ≤ 10 ∧ Multiset.map (faceSize r)
                (Finset.univ.filter (fun d : G.Dart => d.fst = g.fst)).val = {3, a, N}
              ∧ (-78 : ℚ) / 10000 ≤ (curvature r g.fst - 2 / 209) * q
              ∧ ¬(faceSize r g.symm = 3 ∧ faceSize r p.symm = 3))) := by
  classical
  rcases sec10_vector r hrot hf hpos hdeg3 p g hpg N hN hNg with
    hno | ⟨hrows, hedge⟩ | ⟨a, ha7, ha10, hvec, hab⟩
  · -- the corner has no triangle at all, so the pairing vanishes there
    have hq : q = 0 := (hrow _ rfl).1 hno
    exact ⟨fun _ _ => by rw [hq]; ring, Or.inr (Or.inl hno)⟩
  · -- a row of table 10.1 outside `A`: at least `c2`
    refine ⟨fun h1 h2 => absurd hedge (not_or.2 ⟨h1, h2⟩), Or.inl ?_⟩
    rcases hrows with hq4 | ⟨c, hc3, hc6, hvec⟩
    · rw [curv_quad r g.fst 3 3 3 N hq4]
      exact sec10_charge_quad N hN hN39 q ((hrow _ rfl).2.1 (Or.inr (Or.inr hq4)))
    · rw [curv_triple r g.fst 3 c N hvec]
      interval_cases c
      · exact sec10_charge_one 3 N (Or.inl rfl) hN hN39 q
          ((hrow _ rfl).2.1 (Or.inl hvec))
      · exact sec10_charge_half 4 N (Or.inl rfl) hN hN39 q
          ((hrow _ rfl).2.2.1 (Or.inl hvec))
      · exact sec10_charge_half 5 N (Or.inr rfl) hN hN39 q
          ((hrow _ rfl).2.2.1 (Or.inr hvec))
      · exact sec10_charge_one 6 N (Or.inr rfl) hN hN39 q
          ((hrow _ rfl).2.1 (Or.inr (Or.inl hvec)))
  · -- a row of `A`: at least `c1`, and only one of the two boundary edges is a triangle
    have hAne : ((a : ℕ) : ℚ) ≠ 0 := by
      have : (0 : ℚ) < ((a : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < a)
      exact ne_of_gt this
    have hBne : ((N : ℕ) : ℚ) ≠ 0 := by
      have : (0 : ℚ) < ((N : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < N)
      exact ne_of_gt this
    have hApos : (0 : ℚ) < ((a : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < a)
    have hBpos : (0 : ℚ) < ((N : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < N)
    have hKpos := hpos g.fst
    rw [curv_triple r g.fst 3 a N hvec] at hKpos
    have h3i : (((3 : ℕ)) : ℚ)⁻¹ = 1 / 3 := by norm_num
    have hp1 : ((a : ℕ) : ℚ)⁻¹ * (((a : ℕ) : ℚ) * ((N : ℕ) : ℚ)) = ((N : ℕ) : ℚ) := by
      field_simp
    have hp2 : ((N : ℕ) : ℚ)⁻¹ * (((a : ℕ) : ℚ) * ((N : ℕ) : ℚ)) = ((a : ℕ) : ℚ) := by
      field_simp
    have hadmq : ((a : ℕ) : ℚ) * ((N : ℕ) : ℚ) < 6 * (((a : ℕ) : ℚ) + ((N : ℕ) : ℚ)) := by
      nlinarith [hKpos, mul_pos hApos hBpos, hp1, hp2]
    have hadm : a * N < 6 * (a + N) := by exact_mod_cast hadmq
    have hq : q = 1 := (hrow _ rfl).2.2.2 a ha7 ha10 hvec hadm
    have hcharge : (-78 : ℚ) / 10000 ≤ (curvature r g.fst - 2 / 209) * q := by
      rw [curv_triple r g.fst 3 a N hvec, hq, mul_one]
      exact sec10_charge_special a N ha7 ha10 hN hN39 hadm
    refine ⟨fun h1 h2 => ?_, Or.inr (Or.inr ⟨a, ha7, ha10, hvec, hcharge, ?_⟩)⟩
    · rcases hab with ⟨hb, -⟩ | ⟨-, hb⟩
      · exact absurd hb h1
      · exact absurd hb h2
    · rintro ⟨h1, h2⟩
      rcases hab with ⟨-, hb⟩ | ⟨hb, -⟩
      · omega
      · omega
/-! #### Part 4: the assembly -/

set_option maxHeartbeats 1000000 in

/-- **Section 10 of the paper (lines 1857-1966), the charge bound for the faces of size
`14 <= N <= 39`, `N /= 19`**, = Proposition 3.4 (v) = `def H4` of
`reductions/opg-...R2.H3.R2.H1.R1.lean` (`work/real-main.lean`, lines 3949-3973), restated
against the locally copied definitions. -/
private theorem sec10_target :
    ∀ {n : ℕ} (G : SimpleGraph (Fin n)), IsPCC G →
    ∀ r : Equiv.Perm G.Dart, (∀ d e, r.SameCycle d e ↔ d.fst = e.fst) →
    n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2 →
    (∀ d, 3 ≤ faceSize r d) → (∀ v, 0 < curvature r v) →
    ∀ (φ : Fin n → Quot (faceSuccessor r).SameCycle ⊕ Bool → ℚ)
      (σ : Quot (faceSuccessor r).SameCycle) (N : ℕ), 14 ≤ N → N ≤ 39 → N ≠ 19 →
      Quot.lift (faceSize r) (faceSize_const r) σ = N →
      (∑ᶠ v, φ v (Sum.inl σ)) ≠ 0 →
      (∀ v, (¬ ∃ d : G.Dart, d.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle d = σ) →
        φ v (Sum.inl σ) = 0 ∨ (0.023 : ℚ) ≤ (curvature r v - 2 / 209) * φ v (Sum.inl σ)) →
      (∀ e : G.Dart, Quot.mk (faceSuccessor r).SameCycle e = σ → faceSize r e.symm = 3 →
        (∃ d : G.Dart, d.fst = e.fst ∧ 7 ≤ faceSize r d ∧ faceSize r d ≤ 10) →
        (∃ d : G.Dart, d.fst = e.snd ∧ 7 ≤ faceSize r d ∧ faceSize r d ≤ 10) →
        (0.023 : ℚ) ≤ (curvature r (faceSuccessor r e.symm).snd - 2 / 209) *
          φ (faceSuccessor r e.symm).snd (Sum.inl σ)) →
      (∀ v (m : Multiset ℕ),
        Multiset.map (faceSize r) (Finset.univ.filter fun d : G.Dart => d.fst = v).val = m →
        (∃ d : G.Dart, d.fst = v ∧ Quot.mk (faceSuccessor r).SameCycle d = σ) →
        (3 ∉ m → φ v (Sum.inl σ) = 0) ∧
        (m = {3, 3, N} ∨ m = {3, 6, N} ∨ m = {3, 3, 3, N} → 1 ≤ φ v (Sum.inl σ)) ∧
        (m = {3, 4, N} ∨ m = {3, 5, N} → 1 / 2 ≤ φ v (Sum.inl σ)) ∧
        (∀ a, 7 ≤ a → a ≤ 10 → m = {3, a, N} → a * N < 6 * (a + N) →
          φ v (Sum.inl σ) = 1)) →
      (0.0002 : ℚ) ≤ ∑ᶠ v, (curvature r v - 2 / 209) * φ v (Sum.inl σ) := by
  classical
  intro n G hG r hrot _heuler hf hpos φ σ N hN hN39 _hN19 hsize hne hnon hapexH htab
  have hdeg3 := hG.2.1
  obtain ⟨d0, rfl⟩ := Quot.exists_rep σ
  have hsize' : faceSize r d0 = N := hsize
  -- the boundary walk, the two face sizes at each corner and the charge of each corner
  obtain ⟨D, hD⟩ : ∃ f : ℕ → G.Dart, ∀ i, f i = (faceSuccessor r)^[i] d0 := ⟨_, fun i => rfl⟩
  obtain ⟨fs, hfs⟩ : ∃ f : ℕ → ℕ, ∀ i, f i = faceSize r (D i).symm := ⟨_, fun i => rfl⟩
  obtain ⟨ct, hct⟩ : ∃ f : ℕ → ℚ, ∀ i, f i = (curvature r (D i).fst - 2 / 209) *
      φ (D i).fst (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d0)) := ⟨_, fun i => rfl⟩
  have hstep : ∀ j, faceSuccessor r (D j) = D (j + 1) := by
    intro j
    simp only [hD]
    exact (Function.iterate_succ_apply' (faceSuccessor r) j d0).symm
  have hNg : ∀ j, faceSize r (D j) = N := by
    intro j
    rw [hD, faceSize_iterate]
    exact hsize'
  have hsnd : ∀ j, (D j).snd = (D (j + 1)).fst := by
    intro j
    rw [← hstep j]
    exact (faceSuccessor_fst_eq_snd r hrot (D j)).symm
  have hqD : ∀ j, Quot.mk (faceSuccessor r).SameCycle (D j)
      = Quot.mk (faceSuccessor r).SameCycle d0 := by
    intro j
    rw [hD]
    exact (Quot.sound (sameCycle_iterate r d0 j)).symm
  have hDper : ∀ k, D (k + N) = D k := by
    intro k
    rw [hD, hD, Function.iterate_add_apply, face_iterate_return r d0 N hsize']
  have hD0 : D N = D 0 := by
    have h := hDper 0
    rwa [Nat.zero_add] at h
  have hD1 : D (N + 1) = D 1 := by
    have h := hDper 1
    rwa [Nat.add_comm 1 N] at h
  have hfsper : ∀ k, fs (k + N) = fs k := by
    intro k
    rw [hfs, hfs, hDper k]
  have hfsN : fs N = fs 0 := by rw [hfs, hfs, hD0]
  have hfsN1 : fs (N + 1) = fs 1 := by rw [hfs, hfs, hD1]
  have hctN : ct N = ct 0 := by rw [hct, hct, hD0]
  have hctN1 : ct (N + 1) = ct 1 := by rw [hct, hct, hD1]
  -- `0.023` as a fraction, used throughout
  have h023 : (0.023 : ℚ) = 23 / 1000 := by norm_num
  -- the charge off the face is non-negative (H4's non-incidence clause)
  have hout : ∀ v, (¬ ∃ e : G.Dart, e.fst = v ∧
      Quot.mk (faceSuccessor r).SameCycle e = Quot.mk (faceSuccessor r).SameCycle d0) →
      0 ≤ (curvature r v - 2 / 209) * φ v (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d0)) := by
    intro v hv
    rcases hnon v hv with h | h
    · rw [h, mul_zero]
    · rw [h023] at h
      linarith
  -- **table 10.1 at the corner `D (j+1)`**, whose previous boundary dart is `D j`
  have hcorner : ∀ j : ℕ,
      (fs (j + 1) ≠ 3 → fs j ≠ 3 → ct (j + 1) = 0)
      ∧ ((16 : ℚ) / 1000 ≤ ct (j + 1)
          ∨ 3 ∉ Multiset.map (faceSize r)
              (Finset.univ.filter (fun d : G.Dart => d.fst = (D (j + 1)).fst)).val
          ∨ (∃ a, 7 ≤ a ∧ a ≤ 10 ∧ Multiset.map (faceSize r)
                (Finset.univ.filter (fun d : G.Dart => d.fst = (D (j + 1)).fst)).val = {3, a, N}
              ∧ (-78 : ℚ) / 10000 ≤ ct (j + 1)
              ∧ ¬(fs (j + 1) = 3 ∧ fs j = 3))) := by
    intro j
    have h := sec10_corner_charge r hrot hf hpos hdeg3 (D j) (D (j + 1)) (hstep j) N hN hN39
      (hNg (j + 1)) (φ (D (j + 1)).fst (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d0)))
      (fun m hm => htab (D (j + 1)).fst m hm ⟨D (j + 1), rfl, hqD (j + 1)⟩)
    simp only [hfs, hct]
    exact h
  -- **the `A`-rows at both ends of a boundary edge whose opposite face is a triangle**
  obtain ⟨bad, hbadiff⟩ : ∃ p : ℕ → Prop, ∀ j, p j ↔
      (fs j = 3
        ∧ (∃ a, 7 ≤ a ∧ a ≤ 10 ∧ Multiset.map (faceSize r)
            (Finset.univ.filter (fun d : G.Dart => d.fst = (D j).fst)).val = {3, a, N})
        ∧ (∃ a, 7 ≤ a ∧ a ≤ 10 ∧ Multiset.map (faceSize r)
            (Finset.univ.filter (fun d : G.Dart => d.fst = (D (j + 1)).fst)).val = {3, a, N}))
    := ⟨_, fun j => Iff.rfl⟩
  -- the two shares of each corner, the apex charge of each boundary edge and the apex itself
  obtain ⟨shF, hshF⟩ : ∃ f : ℕ → ℚ, ∀ i, f i =
      if fs (i + 1) = 3 then (if fs i = 3 then ct (i + 1) / 2 else ct (i + 1)) else 0 :=
    ⟨_, fun i => rfl⟩
  obtain ⟨shB, hshB⟩ : ∃ f : ℕ → ℚ, ∀ i, f i =
      if fs i = 3 then (if fs (i + 1) = 3 then ct (i + 1) / 2 else ct (i + 1)) else 0 :=
    ⟨_, fun i => rfl⟩
  obtain ⟨px, hpx⟩ : ∃ f : ℕ → ℚ, ∀ j, f j = if bad j then (23 : ℚ) / 1000 else 0 :=
    ⟨_, fun j => rfl⟩
  obtain ⟨apx, hapx⟩ : ∃ f : ℕ → Fin n, ∀ j, f j = (faceSuccessor r (D j).symm).snd :=
    ⟨_, fun j => rfl⟩
  have hbadN : bad N ↔ bad 0 := by
    rw [hbadiff, hbadiff, hfsN, hD0, hD1]
  have hshBN : shB N = shB 0 := by
    rw [hshB, hshB, hfsN, hfsN1, hctN1]
  have hpxN : px N = px 0 := by
    rw [hpx, hpx]
    exact if_congr hbadN rfl rfl
  -- the apex of a bad boundary edge is `apx j`, and `s2.fst = apx j`
  have hapexfst : ∀ j, (faceSuccessor r (faceSuccessor r (D j).symm)).fst = apx j := by
    intro j
    rw [hapx]
    exact faceSuccessor_fst_eq_snd r hrot (faceSuccessor r (D j).symm)
  -- **the apex of a bad boundary edge has a face vector with two entries in `[7,10]`**
  have hapexfacts : ∀ j, bad j →
      ∃ b1 b2, 7 ≤ b1 ∧ b1 ≤ 10 ∧ 7 ≤ b2 ∧ b2 ≤ 10 ∧
        Multiset.map (faceSize r)
          (Finset.univ.filter (fun d : G.Dart => d.fst = apx j)).val = {3, b1, b2} := by
    intro j hbj
    obtain ⟨h3, ⟨a1, ha1, ha1u, hv1⟩, ⟨a2, ha2, ha2u, hv2⟩⟩ := (hbadiff j).1 hbj
    have htri : faceSize r (D j).symm = 3 := by rw [← hfs j]; exact h3
    have hv2' : Multiset.map (faceSize r)
        (Finset.univ.filter (fun d : G.Dart => d.fst = (D j).snd)).val = {3, a2, N} := by
      rw [hsnd j]; exact hv2
    have h := sec10_apex_vector r hrot hf hpos hdeg3 (D j) (faceSuccessor r (D j).symm)
      (faceSuccessor r (faceSuccessor r (D j).symm)) rfl rfl N a1 a2 hN (hNg j) htri
      ha1 ha1u ha2 ha2u hv1 hv2'
    rw [hapexfst j] at h
    exact ⟨a2, a1, ha2, ha2u, ha1, ha1u, h⟩
  -- **the apexes are not corners of the face**
  have hapexnc : ∀ j, bad j → ¬ ∃ e : G.Dart, e.fst = apx j ∧
      Quot.mk (faceSuccessor r).SameCycle e = Quot.mk (faceSuccessor r).SameCycle d0 := by
    intro j hbj
    obtain ⟨b1, b2, hb1, hb1u, hb2, hb2u, hvec⟩ := hapexfacts j hbj
    have h := sec10_apex_not_corner r (apx j) (D j) N b1 b2 hN (hNg j) hb1u hb2u hvec
    rintro ⟨e, hev, heq⟩
    exact h ⟨e, hev, heq.trans (hqD j).symm⟩
  -- **distinct bad edges have distinct apexes**
  have hinj : ∀ i, i < N → bad i → ∀ j, j < N → bad j → apx i = apx j → i = j := by
    intro i hi hbi j hj hbj hij
    obtain ⟨h3i, ⟨a1, ha1, ha1u, hv1⟩, ⟨a2, ha2, ha2u, hv2⟩⟩ := (hbadiff i).1 hbi
    obtain ⟨h3j, -, -⟩ := (hbadiff j).1 hbj
    have htri_i : faceSize r (D i).symm = 3 := by rw [← hfs i]; exact h3i
    have htri_j : faceSize r (D j).symm = 3 := by rw [← hfs j]; exact h3j
    obtain ⟨b1, b2, hb1, -, hb2, -, hvec⟩ := hapexfacts i hbi
    have hvec' : Multiset.map (faceSize r) (Finset.univ.filter (fun d : G.Dart =>
        d.fst = (faceSuccessor r (faceSuccessor r (D i).symm)).fst)).val = {3, b1, b2} := by
      rw [hapexfst i]; exact hvec
    have hsame : (faceSuccessor r (faceSuccessor r (D i).symm)).fst
        = (faceSuccessor r (faceSuccessor r (D j).symm)).fst := by
      rw [hapexfst i, hapexfst j]; exact hij
    have hdd := sec10_apex_ne r (D i) (D j) (faceSuccessor r (D i).symm)
      (faceSuccessor r (faceSuccessor r (D i).symm)) (faceSuccessor r (D j).symm)
      (faceSuccessor r (faceSuccessor r (D j).symm)) b1 b2 hb1 hb2 rfl rfl rfl rfl
      htri_i htri_j hvec' hsame
    by_contra hne'
    refine big_vertices_distinct r hf hpos hdeg3 d0 N (by omega) hsize' i j hi hj hne' ?_
    rw [← hD i, ← hD j, hdd]
  -- **the per-edge estimate** (the edge between the corners `D (i+1)` and `D (i+1+1)`)
  have hedge : ∀ i, (if fs (i + 1) = 3 then (2 : ℚ) / 10000 else 0)
      ≤ shF i + shB (i + 1) + px (i + 1) := by
    intro i
    have hap0 : (0 : ℚ) ≤ px (i + 1) := by
      rw [hpx]; split_ifs <;> norm_num
    by_cases h3 : fs (i + 1) = 3
    · rw [if_pos h3]
      have htri : faceSize r (D (i + 1)).symm = 3 := by rw [← hfs (i + 1)]; exact h3
      -- neither corner can be free of triangles
      have hmem1 : (3 : ℕ) ∈ Multiset.map (faceSize r)
          (Finset.univ.filter (fun d : G.Dart => d.fst = (D (i + 1)).fst)).val := by
        have h := fwd_mem_vector r hrot (D (i + 1))
        rwa [htri] at h
      have hmem2 : (3 : ℕ) ∈ Multiset.map (faceSize r)
          (Finset.univ.filter (fun d : G.Dart => d.fst = (D (i + 1 + 1)).fst)).val := by
        have h := bwd_mem_vector r hrot (D (i + 1)) (D (i + 1 + 1)) (hstep (i + 1))
        rwa [htri] at h
      have hcase : ((16 : ℚ) / 1000 ≤ ct (i + 1) ∧ (16 : ℚ) / 1000 ≤ ct (i + 1 + 1))
          ∨ ((-78 : ℚ) / 10000 ≤ ct (i + 1) ∧ fs i ≠ 3 ∧ (16 : ℚ) / 1000 ≤ ct (i + 1 + 1))
          ∨ ((16 : ℚ) / 1000 ≤ ct (i + 1) ∧ (-78 : ℚ) / 10000 ≤ ct (i + 1 + 1)
              ∧ fs (i + 1 + 1) ≠ 3)
          ∨ ((-78 : ℚ) / 10000 ≤ ct (i + 1) ∧ fs i ≠ 3
              ∧ (-78 : ℚ) / 10000 ≤ ct (i + 1 + 1) ∧ fs (i + 1 + 1) ≠ 3
              ∧ (23 : ℚ) / 1000 ≤ px (i + 1)) := by
        rcases (hcorner i).2 with k1 | k1 | ⟨a1, ha1, ha1u, hv1, k1, hx1⟩
        · rcases (hcorner (i + 1)).2 with k2 | k2 | ⟨a2, ha2, ha2u, hv2, k2, hx2⟩
          · exact Or.inl ⟨k1, k2⟩
          · exact absurd hmem2 k2
          · exact Or.inr (Or.inr (Or.inl ⟨k1, k2, fun hc => hx2 ⟨hc, h3⟩⟩))
        · exact absurd hmem1 k1
        · have hbw1 : fs i ≠ 3 := fun hc => hx1 ⟨h3, hc⟩
          rcases (hcorner (i + 1)).2 with k2 | k2 | ⟨a2, ha2, ha2u, hv2, k2, hx2⟩
          · exact Or.inr (Or.inl ⟨k1, hbw1, k2⟩)
          · exact absurd hmem2 k2
          · have hfw2 : fs (i + 1 + 1) ≠ 3 := fun hc => hx2 ⟨hc, h3⟩
            have hbj : bad (i + 1) :=
              (hbadiff (i + 1)).2 ⟨h3, ⟨a1, ha1, ha1u, hv1⟩, ⟨a2, ha2, ha2u, hv2⟩⟩
            refine Or.inr (Or.inr (Or.inr ⟨k1, hbw1, k2, hfw2, ?_⟩))
            rw [hpx, if_pos hbj]
      exact sec10_edge_bound (fs (i + 1)) (fs i) (fs (i + 1 + 1)) (fs (i + 1))
          (ct (i + 1)) (ct (i + 1 + 1)) (shF i) (shB (i + 1)) (px (i + 1)) rfl h3 hap0
          (hshF i) (hshB (i + 1)) hcase
    · rw [if_neg h3]
      exact sec10_edge_zero (fs (i + 1)) (fs i) (fs (i + 1 + 1)) (fs (i + 1))
        (ct (i + 1)) (ct (i + 1 + 1)) (shF i) (shB (i + 1)) (px (i + 1)) rfl h3 hap0
        (hshF i) (hshB (i + 1))
  have h00002 : (0.0002 : ℚ) = 2 / 10000 := by norm_num
  by_cases hbad : ∃ i, i < N ∧ fs i = 3
  · -- **the main case: some boundary edge of the face carries a triangle**
    obtain ⟨i0, hi0, hi03⟩ := hbad
    have hex : ∃ i1, i1 < N ∧ fs (i1 + 1) = 3 := by
      rcases Nat.eq_zero_or_pos i0 with rfl | hp0
      · refine ⟨N - 1, by omega, ?_⟩
        have e : N - 1 + 1 = N := by omega
        rw [e, hfsN]
        exact hi03
      · refine ⟨i0 - 1, by omega, ?_⟩
        have e : i0 - 1 + 1 = i0 := by omega
        rw [e]
        exact hi03
    obtain ⟨i1, hi1, hi13⟩ := hex
    have hWc : ∀ v ∈ ((Finset.range N).filter bad).image apx,
        (23 : ℚ) / 1000 ≤ (curvature r v - 2 / 209) *
          φ v (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d0)) := by
      intro v hv
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hv
      rw [Finset.mem_filter, Finset.mem_range] at hj
      obtain ⟨h3, ⟨a1, ha1, ha1u, hv1⟩, ⟨a2, ha2, ha2u, hv2⟩⟩ := (hbadiff j).1 hj.2
      have htri : faceSize r (D j).symm = 3 := by rw [← hfs j]; exact h3
      have hA1 : ∃ d : G.Dart, d.fst = (D j).fst ∧ 7 ≤ faceSize r d ∧ faceSize r d ≤ 10 := by
        obtain ⟨d, hd, hdf⟩ := mem_vector_dart r (D j).fst _ hv1 a1 (by simp)
        exact ⟨d, hd, by omega, by omega⟩
      have hA2 : ∃ d : G.Dart, d.fst = (D j).snd ∧ 7 ≤ faceSize r d ∧ faceSize r d ≤ 10 := by
        rw [hsnd j]
        obtain ⟨d, hd, hdf⟩ := mem_vector_dart r (D (j + 1)).fst _ hv2 a2 (by simp)
        exact ⟨d, hd, by omega, by omega⟩
      have h := hapexH (D j) (hqD j) htri hA1 hA2
      rw [h023] at h
      rw [hapx j]
      exact h
    have hWdisj : ∀ v ∈ ((Finset.range N).filter bad).image apx, ∀ i, i < N →
        ((faceSuccessor r)^[i] d0).fst ≠ v := by
      intro v hv i _ hc
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hv
      rw [Finset.mem_filter, Finset.mem_range] at hj
      exact hapexnc j hj.2 ⟨(faceSuccessor r)^[i] d0, hc,
        (Quot.sound (sameCycle_iterate r d0 i)).symm⟩
    have hloc : ∑ i ∈ Finset.range N, ct i
        + ((((Finset.range N).filter bad).image apx).card : ℚ) * ((23 : ℚ) / 1000)
        ≤ ∑ᶠ v, (curvature r v - 2 / 209) *
            φ v (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d0)) := by
      have h : ∑ i ∈ Finset.range N,
            (curvature r ((faceSuccessor r)^[i] d0).fst - 2 / 209) *
              φ ((faceSuccessor r)^[i] d0).fst
                (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d0))
          + ((((Finset.range N).filter bad).image apx).card : ℚ) * ((23 : ℚ) / 1000)
          ≤ ∑ᶠ v, (curvature r v - 2 / 209) *
              φ v (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d0)) :=
        sec10_localise r hf hpos hdeg3 d0 N (by omega) hsize'
          (fun v => (curvature r v - 2 / 209) *
            φ v (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d0)))
          ((23 : ℚ) / 1000) (((Finset.range N).filter bad).image apx) hout hWc hWdisj
      have hrw : ∑ i ∈ Finset.range N, ct i
          = ∑ i ∈ Finset.range N, (curvature r ((faceSuccessor r)^[i] d0).fst - 2 / 209) *
              φ ((faceSuccessor r)^[i] d0).fst
                (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d0)) :=
        Finset.sum_congr rfl (fun i _ => by rw [hct i, hD i])
      rw [hrw]
      exact h
    have hcard : ((((Finset.range N).filter bad).image apx).card : ℚ)
        = (((Finset.range N).filter bad).card : ℚ) := sec10_apex_card N bad apx hinj
    have hsplit : ∑ i ∈ Finset.range N, (shF i + shB i) = ∑ i ∈ Finset.range N, ct (i + 1) :=
      Finset.sum_congr rfl (fun i _ => sec10_share_split (fs (i + 1)) (fs i) (ct (i + 1))
        (shF i) (shB i) (hshF i) (hshB i) (hcorner i).1)
    have hsum1 : ∑ i ∈ Finset.range N, (shF i + shB (i + 1) + px (i + 1))
        = ∑ i ∈ Finset.range N, ct i
          + ((((Finset.range N).filter bad).image apx).card : ℚ) * ((23 : ℚ) / 1000) := by
      have e1 : ∑ i ∈ Finset.range N, (shF i + shB (i + 1) + px (i + 1))
          = (∑ i ∈ Finset.range N, (shF i + shB (i + 1)))
            + ∑ i ∈ Finset.range N, px (i + 1) := Finset.sum_add_distrib
      have e2 : ∑ i ∈ Finset.range N, (shF i + shB (i + 1))
          = (∑ i ∈ Finset.range N, shF i) + ∑ i ∈ Finset.range N, shB (i + 1) :=
        Finset.sum_add_distrib
      have e3 : ∑ i ∈ Finset.range N, shB (i + 1) = ∑ i ∈ Finset.range N, shB i :=
        sum_range_shift N shB hshBN
      have e4 : ∑ i ∈ Finset.range N, px (i + 1) = ∑ i ∈ Finset.range N, px i :=
        sum_range_shift N px hpxN
      have e5 : (∑ i ∈ Finset.range N, shF i) + ∑ i ∈ Finset.range N, shB i
          = ∑ i ∈ Finset.range N, ct i := by
        rw [← Finset.sum_add_distrib, hsplit, sum_range_shift N ct hctN]
      have e6 : ∑ i ∈ Finset.range N, px i
          = ((((Finset.range N).filter bad).image apx).card : ℚ) * ((23 : ℚ) / 1000) := by
        have e6a : ∑ i ∈ Finset.range N, px i
            = ∑ i ∈ Finset.range N, (if bad i then (23 : ℚ) / 1000 else 0) :=
          Finset.sum_congr rfl (fun i _ => hpx i)
        rw [e6a, sum_ite_const N bad ((23 : ℚ) / 1000), hcard]
      rw [e1, e2, e3, e4, e5, e6]
    have hge : (2 : ℚ) / 10000 ≤ ∑ i ∈ Finset.range N, (shF i + shB (i + 1) + px (i + 1)) := by
      have h1 : ∑ i ∈ Finset.range N, (if fs (i + 1) = 3 then (2 : ℚ) / 10000 else 0)
          ≤ ∑ i ∈ Finset.range N, (shF i + shB (i + 1) + px (i + 1)) :=
        Finset.sum_le_sum (fun i _ => hedge i)
      have hnn : ∀ i ∈ Finset.range N,
          (0 : ℚ) ≤ (if fs (i + 1) = 3 then (2 : ℚ) / 10000 else 0) := by
        intro i _
        split_ifs <;> norm_num
      have h2 := Finset.single_le_sum hnn (Finset.mem_range.2 hi1)
      rw [if_pos hi13] at h2
      linarith
    rw [h00002]
    linarith [hge, hsum1, hloc]
  · -- **the degenerate case: no boundary edge of the face carries a triangle**
    push_neg at hbad
    have hfsall : ∀ j, fs j ≠ 3 := by
      have key : ∀ k j, j ≤ k → fs j ≠ 3 := by
        intro k
        induction k with
        | zero =>
          intro j hj
          have hj0 : j = 0 := by omega
          subst hj0
          exact hbad 0 (by omega)
        | succ k ih =>
          intro j hj
          by_cases hjN : j < N
          · exact hbad j hjN
          · have h2 : fs (j - N + N) = fs (j - N) := hfsper (j - N)
            have h3 : j - N + N = j := by omega
            rw [h3] at h2
            rw [h2]
            exact ih (j - N) (by omega)
      intro j
      exact key j j le_rfl
    have hctz : ∀ i, ct i = 0 := by
      intro i
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · have h := (hcorner (N - 1)).1 (hfsall (N - 1 + 1)) (hfsall (N - 1))
        have e : N - 1 + 1 = N := by omega
        rw [e] at h
        rw [← hctN]
        exact h
      · have h := (hcorner (i - 1)).1 (hfsall (i - 1 + 1)) (hfsall (i - 1))
        have e : i - 1 + 1 = i := by omega
        rwa [e] at h
    have hnotri : ∀ j, 3 ∉ Multiset.map (faceSize r)
        (Finset.univ.filter (fun d : G.Dart => d.fst = (D (j + 1)).fst)).val := by
      intro j
      rcases sec10_vector r hrot hf hpos hdeg3 (D j) (D (j + 1)) (hstep j) N hN
        (hNg (j + 1)) with h | ⟨-, h⟩ | ⟨a, -, -, -, h⟩
      · exact h
      · exfalso
        rcases h with h | h
        · exact hfsall (j + 1) (by rw [hfs]; exact h)
        · exact hfsall j (by rw [hfs]; exact h)
      · exfalso
        rcases h with ⟨h, -⟩ | ⟨-, h⟩
        · exact hfsall (j + 1) (by rw [hfs]; exact h)
        · exact hfsall j (by rw [hfs]; exact h)
    have hnotri' : ∀ i, 3 ∉ Multiset.map (faceSize r)
        (Finset.univ.filter (fun d : G.Dart => d.fst = (D i).fst)).val := by
      intro i
      have h := hnotri (i + N - 1)
      have e : D (i + N - 1 + 1) = D i := by
        have e1 : i + N - 1 + 1 = i + N := by omega
        rw [e1]
        exact hDper i
      rwa [e] at h
    obtain ⟨w, hw0⟩ : ∃ v, φ v (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d0)) ≠ 0 := by
      by_contra hall
      push_neg at hall
      refine hne ?_
      rw [finsum_eq_sum_of_fintype]
      exact Finset.sum_eq_zero (fun v _ => hall v)
    have hwnon : ¬ ∃ e : G.Dart, e.fst = w ∧
        Quot.mk (faceSuccessor r).SameCycle e = Quot.mk (faceSuccessor r).SameCycle d0 := by
      rintro hinc
      obtain ⟨i, -, hiv⟩ := (face_incident_iff r d0 w).1 hinc
      have h := (htab (D i).fst _ rfl ⟨D i, rfl, hqD i⟩).1 (hnotri' i)
      rw [hD i, hiv] at h
      exact hw0 h
    have hwc : (23 : ℚ) / 1000 ≤ (curvature r w - 2 / 209) *
        φ w (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d0)) := by
      rcases hnon w hwnon with h | h
      · exact absurd h hw0
      · rwa [h023] at h
    have hloc : ∑ i ∈ Finset.range N,
          (curvature r ((faceSuccessor r)^[i] d0).fst - 2 / 209) *
            φ ((faceSuccessor r)^[i] d0).fst
              (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d0))
        + ((({w} : Finset (Fin n)).card : ℚ)) * ((23 : ℚ) / 1000)
        ≤ ∑ᶠ v, (curvature r v - 2 / 209) *
            φ v (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d0)) :=
      sec10_localise r hf hpos hdeg3 d0 N (by omega) hsize'
        (fun v => (curvature r v - 2 / 209) *
          φ v (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d0)))
        ((23 : ℚ) / 1000) {w} hout
        (by
          intro v hv
          rw [Finset.mem_singleton] at hv
          subst hv
          exact hwc)
        (by
          intro v hv i _ hc
          rw [Finset.mem_singleton] at hv
          subst hv
          exact hwnon ⟨(faceSuccessor r)^[i] d0, hc,
            (Quot.sound (sameCycle_iterate r d0 i)).symm⟩)
    have hz : ∑ i ∈ Finset.range N,
        (curvature r ((faceSuccessor r)^[i] d0).fst - 2 / 209) *
          φ ((faceSuccessor r)^[i] d0).fst
            (Sum.inl (Quot.mk (faceSuccessor r).SameCycle d0)) = 0 := by
      refine Finset.sum_eq_zero (fun i _ => ?_)
      have h := hctz i
      rw [hct i, hD i] at h
      exact h
    have hc1 : ((({w} : Finset (Fin n)).card : ℚ)) = 1 := by simp
    rw [hz, hc1] at hloc
    rw [h00002]
    linarith

end OMA.Sec10

theorem OMA.solution :
    OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R2_H3_R2_H1_R1.H4 :=
  OMA.Sec10.sec10_target
