import OMAReductions.R_mo_382292_R1

/-!
# Four independent choices of sides in the anchored two-point problem

-- Credit: @AvPrince26

Source: https://mathoverflow.net/questions/382292
The anchored formulation is from R1 by Deldor14. Related root board
notes #2553313 and #2568301 consider ordered directions and concurrent
lines. Here the two anchors have separate cuts, and the two signs can
be chosen independently for every test of at most eight labels.

The key is a two-domain Helly lemma. When the first point is restricted
to a fixed line, tests on six sets already give a three-point cover.
Index rows and columns by triples, witnessing their pairwise unions.
The maximum of the row minima divides the missed intervals into two
families to which planar Helly applies separately.

In a counterexample every line therefore has a six-label exclusion.
Split the first coordinate at a threshold valid for 49 labels per side.
Adding the exclusion makes the sides strict for 43 labels. On each side,
the convex hulls of the possible second points for tests of size 14
have a common point by Helly, since 3 * 14 ≤ 43. A line through the two
centers splits the second points simultaneously. A second six-label
exclusion makes all four sign choices strict on tests of size eight.

Both resulting cases are open. The first uses parallel cuts. The second
uses crossing cuts and excludes a parallel cut at the first threshold.
-/

namespace OMA.R_mo_382292_R1_H2_R2

/-- Two vertical cuts, with no restriction on the offsets. -/
def H1 : Prop :=
  ∀ (ι : Type) (I : Finset ι) (V : ι → Finset (EuclideanSpace ℝ (Fin 2))),
    let K := fun i => convexHull ℝ (V i : Set (EuclideanSpace ℝ (Fin 2)))
    150 < I.card → ∀ a ∈ I, ∀ b ∈ I, Disjoint (K a) (K b) →
    (∀ s ⊆ I, s.card ≤ 98 → ∃ x ∈ K a, ∃ y ∈ K b, ∀ i ∈ s, x ∈ K i ∨ y ∈ K i) →
    ∀ r v : ℝ, (∀ s ⊆ I, s.card ≤ 8 → ∀ e d : Bool, ∃ x ∈ K a, ∃ y ∈ K b,
      (if e then x 0 < r else r < x 0) ∧
      (if d then y 0 < v else v < y 0) ∧
      ∀ i ∈ s, x ∈ K i ∨ y ∈ K i) →
    ∃ x y z, ∀ i ∈ I, x ∈ K i ∨ y ∈ K i ∨ z ∈ K i

/-- A crossing cut is available but a parallel one is impossible at r. -/
def H2 : Prop :=
  ∀ (ι : Type) (I : Finset ι) (V : ι → Finset (EuclideanSpace ℝ (Fin 2))),
    let K := fun i => convexHull ℝ (V i : Set (EuclideanSpace ℝ (Fin 2)))
    150 < I.card → ∀ a ∈ I, ∀ b ∈ I, Disjoint (K a) (K b) →
    (∀ s ⊆ I, s.card ≤ 98 → ∃ x ∈ K a, ∃ y ∈ K b, ∀ i ∈ s, x ∈ K i ∨ y ∈ K i) →
    ∀ r : ℝ, (¬ ∃ v : ℝ, (∀ s ⊆ I, s.card ≤ 8 → ∀ e d : Bool, ∃ x ∈ K a, ∃ y ∈ K b,
      (if e then x 0 < r else r < x 0) ∧
      (if d then y 0 < v else v < y 0) ∧
      ∀ i ∈ s, x ∈ K i ∨ y ∈ K i)) →
    ∀ u v : ℝ, (∀ s ⊆ I, s.card ≤ 8 → ∀ e d : Bool, ∃ x ∈ K a, ∃ y ∈ K b,
      (if e then x 0 < r else r < x 0) ∧
      (if d then y 1 - u * y 0 < v else v < y 1 - u * y 0) ∧
      ∀ i ∈ s, x ∈ K i ∨ y ∈ K i) →
    ∃ x y z, ∀ i ∈ I, x ∈ K i ∨ y ∈ K i ∨ z ∈ K i

/-!
One ordered point and a Helly family.
The first family has order-convex traces. The second need only have
Helly number h. A local pair on every 2*h indices gives a global triple.
-/

theorem split {ι T X : Type} [LinearOrder T]
    (I : Finset ι) (A : ι → Set T) (B : ι → Set X) (h : ℕ)
    (ord : ∀ i ∈ I, Set.OrdConnected (A i))
    (hel : ∀ S ⊆ I, (∀ s ⊆ S, s.card ≤ h → ∃ x, ∀ i ∈ s, x ∈ B i) →
      ∃ x, ∀ i ∈ S, x ∈ B i)
    (loc : ∀ s ⊆ I, s.card ≤ 2*h → ∃ t x, ∀ i ∈ s, t ∈ A i ∨ x ∈ B i) :
    ∃ t x y, ∀ i ∈ I, t ∈ A i ∨ x ∈ B i ∨ y ∈ B i := by
  classical
  let J := I.powerset.filter (fun s => s.card ≤ h)
  have small (s : J) : s.val ⊆ I ∧ s.val.card ≤ h := by
    obtain ⟨hs,hc⟩ := Finset.mem_filter.mp s.prop
    exact ⟨Finset.mem_powerset.mp hs,hc⟩
  have ne : (Finset.univ : Finset J).Nonempty :=
    ⟨⟨∅,by simp [J]⟩,Finset.mem_univ _⟩
  have pairs (s u : J) :
      ∃ t x, ∀ i ∈ s.val ∪ u.val, t ∈ A i ∨ x ∈ B i := by
    apply loc _ (Finset.union_subset (small s).1 (small u).1)
    have := Finset.card_union_le s.val u.val
    have := (small s).2
    have := (small u).2
    omega
  choose t x cov using pairs
  have rows (s : J) : ∃ u : J, ∀ v : J, t s u ≤ t s v := by
    obtain ⟨u,_,hu⟩ := Finset.exists_min_image Finset.univ (t s) ne
    exact ⟨u,fun v => hu v (Finset.mem_univ _)⟩
  choose m low using rows
  obtain ⟨w,_,high⟩ := Finset.exists_max_image Finset.univ (fun s => t s (m s)) ne
  let r := t w (m w)
  let L := I.filter fun i => ∀ a ∈ A i, a < r
  let R := I.filter fun i => ∀ a ∈ A i, r < a
  obtain ⟨y,hy⟩ : ∃ y, ∀ i ∈ L, y ∈ B i := by
    apply hel L (Finset.filter_subset _ _)
    intro s hs hc
    let j : J := ⟨s,Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (hs.trans (Finset.filter_subset _ _)),hc⟩⟩
    refine ⟨x w j,fun i hi => ?_⟩
    exact (cov w j i (Finset.mem_union_right _ hi)).resolve_left fun ha =>
      (not_lt_of_ge (low w j)) ((Finset.mem_filter.mp (hs hi)).2 _ ha)
  obtain ⟨z,hz⟩ : ∃ z, ∀ i ∈ R, z ∈ B i := by
    apply hel R (Finset.filter_subset _ _)
    intro s hs hc
    let j : J := ⟨s,Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (hs.trans (Finset.filter_subset _ _)),hc⟩⟩
    refine ⟨x j (m j),fun i hi => ?_⟩
    exact (cov j (m j) i (Finset.mem_union_left _ hi)).resolve_left fun ha =>
      (not_lt_of_ge (high j (Finset.mem_univ _))) ((Finset.mem_filter.mp (hs hi)).2 _ ha)
  refine ⟨r,y,z,fun i hi => ?_⟩
  by_cases left : ∀ a ∈ A i, a < r
  · exact Or.inr (Or.inl (hy i (Finset.mem_filter.mpr ⟨hi,left⟩)))
  by_cases right : ∀ a ∈ A i, r < a
  · exact Or.inr (Or.inr (hz i (Finset.mem_filter.mpr ⟨hi,right⟩)))
  push Not at left right
  obtain ⟨a,ha,ra⟩ := left
  obtain ⟨b,hb,br⟩ := right
  exact Or.inl ((ord i hi).out hb ha ⟨br,ra⟩)

theorem on_line {ι : Type} (I : Finset ι)
    (K : ι → Set (EuclideanSpace ℝ (Fin 2))) (cv : ∀ i ∈ I, Convex ℝ (K i))
    (p : ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (loc : ∀ s ⊆ I, s.card ≤ 6 → ∃ t y, ∀ i ∈ s, p t ∈ K i ∨ y ∈ K i) :
    ∃ t y z, ∀ i ∈ I, p t ∈ K i ∨ y ∈ K i ∨ z ∈ K i := by
  refine split I (fun i => p ⁻¹' K i) K 3
    (fun i hi => ((cv i hi).affine_preimage p).ordConnected) ?_ loc
  intro S hS small
  have inter : (⋂ i ∈ S, K i).Nonempty := by
    apply Convex.helly_theorem' (𝕜 := ℝ) (fun i hi => cv i (hS hi))
    intro s hs hc
    obtain ⟨x,hx⟩ := small s hs (by simpa using hc)
    exact ⟨x,by simpa only [Set.mem_iInter] using hx⟩
  obtain ⟨x,hx⟩ := inter
  exact ⟨x,by simpa only [Set.mem_iInter] using hx⟩

open Finset

/-- The weak split costs a factor of two. This needs neither compactness
nor continuity, since the finite sample can be chosen before the cut. -/
theorem threshold {ι : Type} (I : Finset ι) (P : Finset ι → ℝ → Prop)
    (down : ∀ s t, s ⊆ t → ∀ r, P t r → P s r)
    (loc : ∀ s ⊆ I, s.card ≤ 98 → ∃ r, P s r) :
    ∃ r, ∀ s ⊆ I, s.card ≤ 49 →
      (∃ t, t ≤ r ∧ P s t) ∧ (∃ t, r ≤ t ∧ P s t) := by
  classical
  let J := I.powerset.filter (fun s => s.card ≤ 49)
  have small (s : J) : s.val ⊆ I ∧ s.val.card ≤ 49 := by
    obtain ⟨hs,hc⟩ := Finset.mem_filter.mp s.prop
    exact ⟨Finset.mem_powerset.mp hs,hc⟩
  have ne : (univ : Finset J).Nonempty :=
    ⟨⟨∅,by simp [J]⟩,mem_univ _⟩
  have pairs (s u : J) : ∃ t, P (s.val ∪ u.val) t := by
    apply loc _ (union_subset (small s).1 (small u).1)
    have := card_union_le s.val u.val
    have := (small s).2
    have := (small u).2
    omega
  choose t cov using pairs
  have rows (s : J) : ∃ u : J, ∀ v : J, t s u ≤ t s v := by
    obtain ⟨u,_,hu⟩ := exists_min_image univ (t s) ne
    exact ⟨u,fun v => hu v (mem_univ _)⟩
  choose m low using rows
  obtain ⟨w,_,high⟩ := exists_max_image univ (fun s => t s (m s)) ne
  refine ⟨t w (m w),?_⟩
  intro s hs hc
  let j : J := ⟨s,mem_filter.mpr ⟨mem_powerset.mpr hs,hc⟩⟩
  exact ⟨⟨_,high j (mem_univ _),down _ _ subset_union_left _ (cov j (m j))⟩,
    ⟨_,low w j,down _ _ subset_union_right _ (cov w j)⟩⟩

/-- A common center for the convexified second-coordinate choices.
Any three test sets together involve at most 42 labels. -/
theorem center {ι : Type} (I : Finset ι) (P : Finset ι → (EuclideanSpace ℝ (Fin 2)) → Prop)
    (down : ∀ s t, s ⊆ t → ∀ y, P t y → P s y)
    (loc : ∀ s ⊆ I, s.card ≤ 43 → ∃ y, P s y) :
    ∃ c : (EuclideanSpace ℝ (Fin 2)), ∀ s ⊆ I, s.card ≤ 14 → c ∈ convexHull ℝ {y | P s y} := by
  classical
  let J := I.powerset.filter (fun s => s.card ≤ 14)
  have small (s : Finset ι) (hs : s ∈ J) : s ⊆ I ∧ s.card ≤ 14 := by
    obtain ⟨h,hc⟩ := mem_filter.mp hs
    exact ⟨mem_powerset.mp h,hc⟩
  have inter : (⋂ s ∈ J, convexHull ℝ {y | P s y}).Nonempty := by
    apply Convex.helly_theorem' (𝕜 := ℝ) (fun s _ => convex_convexHull ℝ _)
    intro U hU hcard
    have hn : U.card ≤ 3 := by simpa using hcard
    have sub : U.biUnion id ⊆ I := by
      intro i hi
      obtain ⟨s,hs,hi⟩ := mem_biUnion.mp hi
      exact (small s (hU hs)).1 hi
    have bound : (U.biUnion id).card ≤ 43 := calc
      _ ≤ ∑ s ∈ U, (id s).card := card_biUnion_le
      _ ≤ ∑ _s ∈ U, 14 := sum_le_sum fun s hs => (small s (hU hs)).2
      _ = U.card * 14 := by simp
      _ ≤ 43 := by omega
    obtain ⟨y,hy⟩ := loc _ sub bound
    refine ⟨y,Set.mem_iInter.mpr fun s => Set.mem_iInter.mpr fun hs => ?_⟩
    exact subset_convexHull ℝ _ (down s _ (fun i hi => mem_biUnion.mpr ⟨s,hs,hi⟩) y hy)
  obtain ⟨c,hc⟩ := inter
  exact ⟨c,fun s hs hn => Set.mem_iInter₂.mp hc s
    (mem_filter.mpr ⟨mem_powerset.mpr hs,hn⟩)⟩

theorem sides {P : (EuclideanSpace ℝ (Fin 2)) → Prop} {c : (EuclideanSpace ℝ (Fin 2))} (hc : c ∈ convexHull ℝ {y | P y})
    (f : (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] ℝ) (v : ℝ) (eq : f c = v)
    (avoid : ∀ y, P y → f y ≠ v) (b : Bool) :
    ∃ y, P y ∧ (if b then f y < v else v < f y) := by
  cases b
  · simp only [Bool.false_eq_true, if_false]
    by_contra! h
    have sub : {y | P y} ⊆ {y | f y < v} := fun y hy =>
      lt_of_le_of_ne (h y hy) (avoid y hy)
    exact (ne_of_lt (show f c < v from
      convexHull_min sub (convex_halfSpace_lt f.isLinear v) hc)) eq
  · simp only [if_true]
    by_contra! h
    have sub : {y | P y} ⊆ {y | v < f y} := fun y hy =>
      lt_of_le_of_ne (h y hy) (avoid y hy).symm
    exact (ne_of_gt (show v < f c from
      convexHull_min sub (convex_halfSpace_gt f.isLinear v) hc)) eq

/-- The vertical lines and all graphs of affine functions exhaust the
two types of cuts that will be needed. -/
theorem vertical (r : ℝ) :
    ∃ p : ℝ →ᵃ[ℝ] (EuclideanSpace ℝ (Fin 2)), ∀ z : (EuclideanSpace ℝ (Fin 2)), z 0 = r → z ∈ Set.range p := by
  refine ⟨AffineMap.lineMap (!₂[r,(0:ℝ)] : (EuclideanSpace ℝ (Fin 2))) (!₂[r,(1:ℝ)] : (EuclideanSpace ℝ (Fin 2))),?_⟩
  intro z hz
  refine ⟨z 1,?_⟩
  rw [AffineMap.lineMap_apply_module']
  ext i
  fin_cases i
  · change z 1 * (r - r) + r = z 0
    rw [hz,sub_self,mul_zero,zero_add]
  · change z 1 * (1 - 0) + 0 = z 1
    ring

theorem sloping (u v : ℝ) :
    ∃ p : ℝ →ᵃ[ℝ] (EuclideanSpace ℝ (Fin 2)), ∀ z : (EuclideanSpace ℝ (Fin 2)), z 1 - u * z 0 = v → z ∈ Set.range p := by
  refine ⟨AffineMap.lineMap (!₂[(0:ℝ),v] : (EuclideanSpace ℝ (Fin 2))) (!₂[(1:ℝ),v+u] : (EuclideanSpace ℝ (Fin 2))),?_⟩
  intro z hz
  refine ⟨z 0,?_⟩
  rw [AffineMap.lineMap_apply_module']
  ext i
  fin_cases i
  · change z 0 * (1 - 0) + 0 = z 0
    ring
  · change z 0 * (v + u - v) + v = z 1
    rw [← hz]
    ring

theorem joining (a b : (EuclideanSpace ℝ (Fin 2))) :
    ∃ (f : (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] ℝ) (v : ℝ), f a = v ∧ f b = v ∧
      ((∀ z, f z = z 0) ∨ ∃ u : ℝ, ∀ z, f z = z 1 - u * z 0) ∧
      ∃ p : ℝ →ᵃ[ℝ] (EuclideanSpace ℝ (Fin 2)), ∀ z : (EuclideanSpace ℝ (Fin 2)), f z = v → z ∈ Set.range p := by
  by_cases h : a 0 = b 0
  · exact ⟨EuclideanSpace.projₗ 0,b 0,h,rfl,Or.inl (fun _ => rfl),vertical (b 0)⟩
  let u := (a 1 - b 1) / (a 0 - b 0)
  let f : (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] ℝ := EuclideanSpace.projₗ 1 - u • EuclideanSpace.projₗ 0
  refine ⟨f,b 1 - u * b 0,?_,rfl,Or.inr ⟨u,fun _ => rfl⟩,sloping u _⟩
  change a 1 - u * a 0 = b 1 - u * b 0
  have he : u * (a 0 - b 0) = a 1 - b 1 := div_mul_cancel₀ _ (sub_ne_zero.mpr h)
  rw [mul_sub] at he
  linarith only [he]

open Finset

/-- A line that cannot serve as one coordinate of a global triple is
excluded as a local coordinate by a test on at most six labels. -/
theorem exclusion {ι : Type} (I : Finset ι) (K : ι → Set (EuclideanSpace ℝ (Fin 2)))
    (cv : ∀ i ∈ I, Convex ℝ (K i))
    (bad : ¬ ∃ x y z, ∀ i ∈ I, x ∈ K i ∨ y ∈ K i ∨ z ∈ K i)
    (p : ℝ →ᵃ[ℝ] (EuclideanSpace ℝ (Fin 2))) :
    ∃ S ⊆ I, S.card ≤ 6 ∧ ∀ x y, (∀ i ∈ S, x ∈ K i ∨ y ∈ K i) → x ∉ Set.range p := by
  classical
  by_contra! h
  apply bad
  have loc : ∀ S ⊆ I, S.card ≤ 6 → ∃ t y, ∀ i ∈ S, p t ∈ K i ∨ y ∈ K i := by
    intro S hS hc
    obtain ⟨x,y,hxy,t,rfl⟩ := h S hS hc
    exact ⟨t,y,hxy⟩
  obtain ⟨t,y,z,ok⟩ := on_line I K cv p loc
  exact ⟨p t,y,z,ok⟩

theorem four {ι : Type} (I : Finset ι) (K : ι → Set (EuclideanSpace ℝ (Fin 2)))
    (cv : ∀ i ∈ I, Convex ℝ (K i)) (A B : Set (EuclideanSpace ℝ (Fin 2)))
    (loc : ∀ s ⊆ I, s.card ≤ 98 → ∃ x ∈ A, ∃ y ∈ B, ∀ i ∈ s, x ∈ K i ∨ y ∈ K i)
    (bad : ¬ ∃ x y z, ∀ i ∈ I, x ∈ K i ∨ y ∈ K i ∨ z ∈ K i) :
    ∃ (r v : ℝ) (f : (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] ℝ),
      ((∀ z, f z = z 0) ∨ ∃ u : ℝ, ∀ z, f z = z 1 - u * z 0) ∧
      ∀ s ⊆ I, s.card ≤ 8 → ∀ e d : Bool, ∃ x ∈ A, ∃ y ∈ B,
        (if e then x 0 < r else r < x 0) ∧ (if d then f y < v else v < f y) ∧
        ∀ i ∈ s, x ∈ K i ∨ y ∈ K i := by
  classical
  let P (s : Finset ι) (t : ℝ) := ∃ x ∈ A, ∃ y ∈ B,
    x 0 = t ∧ ∀ i ∈ s, x ∈ K i ∨ y ∈ K i
  have downP (s t) (h : s ⊆ t) (r) : P t r → P s r := by
    rintro ⟨x,hx,y,hy,eq,hit⟩
    exact ⟨x,hx,y,hy,eq,fun i hi => hit i (h hi)⟩
  obtain ⟨r,cut⟩ := threshold I P downP (by
    intro s hs hc
    obtain ⟨x,hx,y,hy,hit⟩ := loc s hs hc
    exact ⟨x 0,x,hx,y,hy,rfl,hit⟩)
  obtain ⟨p,hp⟩ := vertical r
  obtain ⟨D,hD,cD,avoidD⟩ := exclusion I K cv bad p
  let Q (e : Bool) (s : Finset ι) (y : (EuclideanSpace ℝ (Fin 2))) := y ∈ B ∧ ∃ x ∈ A,
    (if e then x 0 < r else r < x 0) ∧ ∀ i ∈ s, x ∈ K i ∨ y ∈ K i
  have down (e s t) (h : s ⊆ t) (y) : Q e t y → Q e s y := by
    rintro ⟨hy,x,hx,lr,hit⟩
    exact ⟨hy,x,hx,lr,fun i hi => hit i (h hi)⟩
  have both (e : Bool) (s) (hs : s ⊆ I) (hc : s.card ≤ 43) : ∃ y, Q e s y := by
    have hu := cut (s ∪ D) (union_subset hs hD) (by have := card_union_le s D; omega)
    have supply : ∃ t, (if e then t ≤ r else r ≤ t) ∧ P (s ∪ D) t := by
      cases e
      · exact hu.2
      · exact hu.1
    obtain ⟨t,ht,x,hx,y,hy,rfl,hit⟩ := supply
    have ne : x 0 ≠ r := fun eq =>
      avoidD x y (fun i hi => hit i (mem_union_right _ hi)) (hp x eq)
    refine ⟨y,hy,x,hx,?_,fun i hi => hit i (mem_union_left _ hi)⟩
    cases e
    · exact lt_of_le_of_ne ht ne.symm
    · exact lt_of_le_of_ne ht ne
  choose c hc using fun e => center I (Q e) (down e) (both e)
  obtain ⟨f,v,h₀,h₁,kind,q,hq⟩ := joining (c false) (c true)
  obtain ⟨E,hE,cE,avoidE⟩ := exclusion I K cv bad q
  refine ⟨r,v,f,kind,?_⟩
  intro s hs cs e d
  have h := hc e (s ∪ E) (union_subset hs hE) (by have := card_union_le s E; omega)
  have he : f (c e) = v := by cases e; exact h₀; exact h₁
  have avoid (y) (hy : Q e (s ∪ E) y) : f y ≠ v := by
    obtain ⟨_,x,_,_,hit⟩ := hy
    intro eq
    exact avoidE y x (fun i hi => (hit i (mem_union_right _ hi)).symm) (hq y eq)
  obtain ⟨y,⟨hy,x,hx,lr,hit⟩,ud⟩ := sides h f v he avoid d
  exact ⟨x,hx,y,hy,lr,ud,fun i hi => hit i (mem_union_left _ hi)⟩

theorem main : H1 → H2 → OMA.R_mo_382292_R1.H2 := by
  intro parallel crossing ι I V large a ha b hb sep loc
  let K := fun i => convexHull ℝ (V i : Set (EuclideanSpace ℝ (Fin 2)))
  have triple : ∃ x y z, ∀ i ∈ I, x ∈ K i ∨ y ∈ K i ∨ z ∈ K i := by
    by_contra bad
    obtain ⟨r,v,f,kind,placements⟩ :=
      four I K (fun _ _ => convex_convexHull _ _) (K a) (K b) loc bad
    rcases kind with h|⟨u,h⟩
    · apply bad
      apply parallel ι I V large a ha b hb sep loc r v
      simpa only [h] using placements
    · apply bad
      refine crossing ι I V large a ha b hb sep loc r ?_ u v ?_
      · rintro ⟨t,ht⟩
        exact bad (parallel ι I V large a ha b hb sep loc r t ht)
      · simpa only [h] using placements
  obtain ⟨x,y,z,hit⟩ := triple
  refine ⟨![x,y,z],fun i hi => ?_⟩
  rcases hit i hi with h|h|h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩

end OMA.R_mo_382292_R1_H2_R2
