import OMAReductions.R_mo_424953_R1_H3_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open Set Topology
open scoped BigOperators

namespace OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H3_R1

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev GeomReal (m : ℕ) (T : Finset (Finset (Fin m))) : Type :=
  {x : Fin m → ℝ // (∀ v, 0 ≤ x v) ∧ (∑ v, x v = 1) ∧
    ∃ t ∈ T, ∀ v, x v ≠ 0 → v ∈ t}

/-- Points of `GeomReal m T` supported on a simplex `t`. -/
private abbrev simplexSet {m : ℕ} {T : Finset (Finset (Fin m))} (t : Finset (Fin m)) :
    Set (GeomReal m T) :=
  {x | ∀ v, x.1 v ≠ 0 → v ∈ t}

/-- A vertex whose link in `T` is a simple cycle of length at least 3. -/
private abbrev IsInteriorVertex {m : ℕ} (T : Finset (Finset (Fin m))) (v : Fin m) : Prop :=
  ∃ (d : ℕ) (_ : 3 ≤ d) (cyc : Fin d → Fin m),
    Function.Injective cyc ∧ (∀ k, cyc k ≠ v) ∧
    (∀ t : Finset (Fin m), (t ∈ T ∧ v ∈ t) ↔
      ∃ k : Fin d, t = {v, cyc k, cyc ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩})

/-- A vertex whose link in `T` is a simple path of length at least 1 (at least 2 neighbors). -/
private abbrev IsBoundaryVertex {m : ℕ} (T : Finset (Finset (Fin m))) (v : Fin m) : Prop :=
  ∃ (d : ℕ) (_ : 2 ≤ d) (pth : Fin d → Fin m),
    Function.Injective pth ∧ (∀ k, pth k ≠ v) ∧
    (∀ t : Finset (Fin m), (t ∈ T ∧ v ∈ t) ↔
      ∃ (k : ℕ) (hk : k + 1 < d),
        t = {v, pth ⟨k, by omega⟩, pth ⟨k + 1, hk⟩})

private noncomputable abbrev affineMap {m : ℕ} {T : Finset (Finset (Fin m))}
    (p : Fin m → E2) (x : GeomReal m T) : E2 :=
  ∑ v : Fin m, x.1 v • p v

private abbrev Side (k : ℕ) := Fin k × Bool

private def boxes {k : ℕ} (a b : Side k → ℝ) : Set E2 :=
  ⋃ i : Fin k, {z | (a (i, false) ≤ z 0 ∧ z 0 ≤ a (i, true)) ∧
    (b (i, false) ≤ z 1 ∧ z 1 ≤ b (i, true))}

private def Ordered {k : ℕ} (a b : Side k → ℝ) : Prop :=
  ∀ i, a (i, false) < a (i, true) ∧ b (i, false) < b (i, true)

private def Generic {k m : ℕ} (p : Fin m → E2) (a b : Side k → ℝ) : Prop :=
  Function.Injective a ∧ Function.Injective b ∧
  (∀ i v, a i ≠ p v 0 ∧ b i ≠ p v 1) ∧
  ∀ i j u v, u ≠ v →
    p u 0 ≠ p v 0 ∨ p u 1 ≠ p v 1 →
    (p v 0 - p u 0) * (b j - p u 1) ≠
      (p v 1 - p u 1) * (a i - p u 0)

private def PuncturedConnected (K : Set E2) (z : E2) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ s : ℝ, 0 < s → s ≤ r →
    IsPreconnected (K ∩ (Metric.ball z s \ {z}))

/-- A compact set in an open set has a finite rectangle cover whose supporting
lines avoid the given vertices and whose crossings avoid their joining lines. -/
def H1 : Prop :=
  ∀ (m : ℕ) (p : Fin m → E2) (A W : Set E2),
    IsCompact A → IsOpen W → A ⊆ W →
    ∃ (k : ℕ) (a b : Side k → ℝ),
      Ordered a b ∧ Generic p a b ∧ A ⊆ boxes a b ∧ boxes a b ⊆ W

/-- A planar constrained triangulation can refine the union of old triangles
and boxes, keeping fixed faces disjoint from the boxes. -/
def H2 : Prop :=
  ∀ (m : ℕ) (T : Finset (Finset (Fin m))) (p : Fin m → E2)
    (F : Finset (Finset (Fin m))) (k : ℕ) (a b : Side k → ℝ),
    (∀ t ∈ T, t.card = 3) → (∀ v, ∃ t ∈ T, v ∈ t) →
    Function.Injective (affineMap (T := T) p) →
    F ⊆ T → Ordered a b →
    (∀ t ∈ F, Disjoint (affineMap (T := T) p '' simplexSet (T := T) t) (boxes a b)) →
    ∃ (m' : ℕ) (hm : m ≤ m') (T' : Finset (Finset (Fin m'))) (q : Fin m' → E2),
      (∀ t ∈ T', t.card = 3) ∧ (∀ v, ∃ t ∈ T', v ∈ t) ∧
      (∀ v, q (Fin.castLE hm v) = p v) ∧ Function.Injective (affineMap (T := T') q) ∧
      range (affineMap (T := T') q) = range (affineMap (T := T) p) ∪ boxes a b ∧
      (∀ v : Fin m', m ≤ v.val → q v ∈ boxes a b) ∧
      (∀ t ∈ F, t.image (Fin.castLE hm) ∈ T') ∧
      (∀ v : Fin m, (∀ t ∈ T, v ∈ t → t ∈ F) →
        ∀ t' ∈ T', Fin.castLE hm v ∈ t' → ∃ t ∈ F, t' = t.image (Fin.castLE hm))

/-- Under generic incidence, adding the boxes preserves local connectedness
of punctured disks wherever the old vertex links were regular. -/
def H3 : Prop :=
  ∀ (m : ℕ) (T : Finset (Finset (Fin m))) (p : Fin m → E2)
    (U : Set E2) (k : ℕ) (a b : Side k → ℝ),
    (∀ t ∈ T, t.card = 3) → Function.Injective (affineMap (T := T) p) →
    (∀ v, p v ∈ U → IsInteriorVertex T v ∨ IsBoundaryVertex T v) →
    Ordered a b → Generic p a b →
    ∀ z ∈ range (affineMap (T := T) p) ∪ boxes a b, z ∈ U →
      PuncturedConnected (range (affineMap (T := T) p) ∪ boxes a b) z

/-- The nonoverlapping triangles at a planar vertex form a path or cycle
when sufficiently small punctured disks meet their union in a connected set. -/
def H4 : Prop :=
  ∀ (m : ℕ) (T : Finset (Finset (Fin m))) (p : Fin m → E2) (v : Fin m),
    (∀ t ∈ T, t.card = 3) → (∃ t ∈ T, v ∈ t) →
    Function.Injective (affineMap (T := T) p) →
    PuncturedConnected (range (affineMap (T := T) p)) (p v) →
    IsInteriorVertex T v ∨ IsBoundaryVertex T v

private theorem vertex_mem_range {m : ℕ} {T : Finset (Finset (Fin m))}
    (p : Fin m → E2) {t : Finset (Fin m)} (ht : t ∈ T) {v : Fin m} (hv : v ∈ t) :
    p v ∈ range (affineMap (T := T) p) := by
  classical
  let x : GeomReal m T := ⟨fun w => if w = v then 1 else 0, by
    refine ⟨fun w => ?_, ?_, t, ht, fun w hw => ?_⟩
    · dsimp only
      split <;> norm_num
    · simp
    · by_cases h : w = v
      · exact h.symm ▸ hv
      · simp [h] at hw⟩
  refine ⟨x, ?_⟩
  simp [x, affineMap, ite_smul]

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1.H3 := by
  classical
  intro h1 h2 h3 h4 m T p A W U htri hused hinj hA hW hU hAW hWU hlinks hfixed
  have ht : ∀ t ∈ T, t.card = 3 := htri
  have hi : Function.Injective (affineMap (T := T) p) := hinj
  obtain ⟨k, a, b, hord, hgen, hab, hbw⟩ := h1 m p A W hA hW hAW
  let F := T.filter (fun t => ∃ v ∈ t, p v ∉ U)
  have hFT : F ⊆ T := Finset.filter_subset _ _
  have hFb : ∀ t ∈ F, Disjoint (affineMap (T := T) p '' simplexSet (T := T) t) (boxes a b) := by
    intro t htF
    obtain ⟨htT, hv⟩ := Finset.mem_filter.mp htF
    exact (hfixed t htT hv).mono_right hbw
  obtain ⟨m', hm, T', q, htri', hused', hq, hinj', hr, hnew, hkeep, hstar⟩ :=
    h2 m T p F k a b ht hused hi hFT hord hFb
  refine ⟨m', hm, T', q, htri', hused', hq, hinj', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change range (affineMap (T := T) p) ∪ A ⊆ range (affineMap (T := T') q)
    rw [hr]
    exact union_subset_union Subset.rfl hab
  · change range (affineMap (T := T') q) ⊆ range (affineMap (T := T) p) ∪ W
    rw [hr]
    exact union_subset_union Subset.rfl hbw
  · intro v hv
    exact hWU (subset_closure (hbw (hnew v hv)))
  · intro t htT hv
    exact hkeep t (Finset.mem_filter.mpr ⟨htT, hv⟩)
  · rintro t ht' ⟨v, hvt, hvU⟩
    have hvlt : v.val < m := by
      by_contra! h
      exact hvU (hWU (subset_closure (hbw (hnew v h))))
    let u : Fin m := ⟨v.val, hvlt⟩
    have huv : Fin.castLE hm u = v := Fin.ext rfl
    have huU : p u ∉ U := by
      rw [← hq u, huv]
      exact hvU
    have huF : ∀ s ∈ T, u ∈ s → s ∈ F :=
      fun s hs hsu => Finset.mem_filter.mpr ⟨hs, u, hsu, huU⟩
    obtain ⟨s, hs, heq⟩ := hstar u huF t ht' (huv.symm ▸ hvt)
    exact ⟨s, hFT hs, heq⟩
  · intro v hv
    change IsInteriorVertex T' v ∨ IsBoundaryVertex T' v
    apply h4 m' T' q v htri' (hused' v) hinj'
    obtain ⟨t, htt, hvt⟩ := hused' v
    have hqv := vertex_mem_range q htt hvt
    rw [hr] at hqv ⊢
    exact h3 m T p U k a b ht hi hlinks hord hgen (q v) hqv hv

end OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H3_R1
