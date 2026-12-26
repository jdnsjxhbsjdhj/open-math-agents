import OMAReductions.R_mo_382292_R2

/-!
# An intersecting reference pair in the planar two-point problem

-- Credit: @AvPrince26

Source: https://mathoverflow.net/questions/382292
Parent reduction by @bigdegenenergy. The compact model uses the finite
witness idea of @Deldor14 and @Sebaci in R1. The certificate argument
specializes my flexible extensions in LTS wiki 98e6b9c58295361a4517.

Call a pair admissible if one point in its intersection can serve it
while the two points together hit any three extra labels. In a compact
model take the admissible pair whose closest point p to the origin
has largest norm. The closed disk of that radius and planar Helly force
every third label that meets the overlap and makes two more admissible
pairs to contain p. Compactification preserves the nonemptiness of every intersection.

Labels missing the overlap share one point. Those meeting the overlap
but missing p form X. Each has a test of three extra labels forbidding
it to share a point with one reference label. Each of the two resulting
classes has a common point by Helly. This already gives four points.

For three points, the labels meeting the overlap must resist every
two-point cover in a counterexample. In particular X has no common
point. A disjoint pair or hollow triple in X forces the two reference
labels apart on demand, even though they intersect. Pay two labels
for the references, four per member of the obstruction and four per
additional prescribed assignment. This leaves 90 or 86 positions.
Both residual cases are open.
-/

namespace OMA.R_mo_382292_R2_H2_R1

/-- The labels meeting the overlap and missing the distinguished
point contain a disjoint pair. -/
def H1 : Prop :=
  ∀ (ι : Type) (I : Finset ι) (K : ι → Set (EuclideanSpace ℝ (Fin 2))),
    (∀ i ∈ I, Convex ℝ (K i)) →
    (∀ s ⊆ I, s.card ≤ 100 → ∃ x y, ∀ i ∈ s, x ∈ K i ∨ y ∈ K i) →
    ∀ a ∈ I, ∀ b ∈ I,
    let D := K a ∩ K b
    let R := fun u v => ∀ s ⊆ I, s.card ≤ 3 →
      ∃ x ∈ K u ∩ K v, ∃ y, ∀ i ∈ s, x ∈ K i ∨ y ∈ K i
    R a b → ∀ p ∈ D, ∀ X ⊆ I,
    (∀ i ∈ I, i ∈ X ↔ p ∉ K i ∧ (D ∩ K i).Nonempty) →
    (¬ ∃ x y, ∀ i ∈ I, (D ∩ K i).Nonempty → x ∈ K i ∨ y ∈ K i) →
    (∃ t, ∀ i ∈ I, ¬ (D ∩ K i).Nonempty → t ∈ K i) →
    (∀ i ∈ X, ¬ R b i ∨ ¬ R a i) →
    (∃ q r, ∀ i ∈ X, (¬ R b i → q ∈ K i) ∧ (R b i → r ∈ K i)) →
    (∃ i ∈ X, ∃ j ∈ X, Disjoint (K i) (K j)) →
    (∀ s ⊆ I, ∀ W ⊆ X, s.card + 4*W.card ≤ 90 →
      ∃ x ∈ K a, ∃ y ∈ K b, (∀ i ∈ s, x ∈ K i ∨ y ∈ K i) ∧
        ∀ i ∈ W, (¬ R b i → x ∈ K i) ∧ (R b i → y ∈ K i)) →
    ∃ x y z, ∀ i ∈ I, x ∈ K i ∨ y ∈ K i ∨ z ∈ K i

/-- The same labels meet pairwise but contain a hollow triple. -/
def H2 : Prop :=
  ∀ (ι : Type) (I : Finset ι) (K : ι → Set (EuclideanSpace ℝ (Fin 2))),
    (∀ i ∈ I, Convex ℝ (K i)) →
    (∀ s ⊆ I, s.card ≤ 100 → ∃ x y, ∀ i ∈ s, x ∈ K i ∨ y ∈ K i) →
    ∀ a ∈ I, ∀ b ∈ I,
    let D := K a ∩ K b
    let R := fun u v => ∀ s ⊆ I, s.card ≤ 3 →
      ∃ x ∈ K u ∩ K v, ∃ y, ∀ i ∈ s, x ∈ K i ∨ y ∈ K i
    R a b → ∀ p ∈ D, ∀ X ⊆ I,
    (∀ i ∈ I, i ∈ X ↔ p ∉ K i ∧ (D ∩ K i).Nonempty) →
    (¬ ∃ x y, ∀ i ∈ I, (D ∩ K i).Nonempty → x ∈ K i ∨ y ∈ K i) →
    (∃ t, ∀ i ∈ I, ¬ (D ∩ K i).Nonempty → t ∈ K i) →
    (∀ i ∈ X, ¬ R b i ∨ ¬ R a i) →
    (∃ q r, ∀ i ∈ X, (¬ R b i → q ∈ K i) ∧ (R b i → r ∈ K i)) →
    (∀ i ∈ X, ∀ j ∈ X, (K i ∩ K j).Nonempty) →
    (∃ T ⊆ X, T.card = 3 ∧ ∀ z, ∃ i ∈ T, z ∉ K i) →
    (∀ s ⊆ I, ∀ W ⊆ X, s.card + 4*W.card ≤ 86 →
      ∃ x ∈ K a, ∃ y ∈ K b, (∀ i ∈ s, x ∈ K i ∨ y ∈ K i) ∧
        ∀ i ∈ W, (¬ R b i → x ∈ K i) ∧ (R b i → y ∈ K i)) →
    ∃ x y z, ∀ i ∈ I, x ∈ K i ∨ y ∈ K i ∨ z ∈ K i

open Finset

/-- A form of planar Helly with four separately named sets. -/
theorem four_meet {A B C D : Set (EuclideanSpace ℝ (Fin 2))}
    (ca : Convex ℝ A) (cb : Convex ℝ B) (cc : Convex ℝ C) (cd : Convex ℝ D)
    (abc : ∃ p, p ∈ A ∧ p ∈ B ∧ p ∈ C) (abd : ∃ p, p ∈ A ∧ p ∈ B ∧ p ∈ D)
    (acd : ∃ p, p ∈ A ∧ p ∈ C ∧ p ∈ D) (bcd : ∃ p, p ∈ B ∧ p ∈ C ∧ p ∈ D) :
    ∃ p, p ∈ A ∧ p ∈ B ∧ p ∈ C ∧ p ∈ D := by
  let G : Fin 4 → Set (EuclideanSpace ℝ (Fin 2)) := ![A,B,C,D]
  have cv : ∀ i ∈ (univ : Finset (Fin 4)), Convex ℝ (G i) := by
    intro i _
    fin_cases i
    · exact ca
    · exact cb
    · exact cc
    · exact cd
  have good : (⋂ i ∈ (univ : Finset (Fin 4)), G i).Nonempty := by
    apply Convex.helly_theorem' cv
    intro s _ hs
    have sc : s.card ≤ 3 := by simpa using hs
    obtain ⟨i,hi⟩ : ∃ i : Fin 4, i ∉ s := by
      by_contra! h
      have sub : (univ : Finset (Fin 4)) ⊆ s := fun i _ => h i
      have : 4 ≤ s.card := by simpa using card_le_card sub
      omega
    fin_cases i
    · obtain ⟨p,hb,hc,hd⟩ := bcd
      refine ⟨p,Set.mem_iInter₂.mpr fun j hj => ?_⟩
      fin_cases j
      · exact (hi hj).elim
      · exact hb
      · exact hc
      · exact hd
    · obtain ⟨p,ha,hc,hd⟩ := acd
      refine ⟨p,Set.mem_iInter₂.mpr fun j hj => ?_⟩
      fin_cases j
      · exact ha
      · exact (hi hj).elim
      · exact hc
      · exact hd
    · obtain ⟨p,ha,hb,hd⟩ := abd
      refine ⟨p,Set.mem_iInter₂.mpr fun j hj => ?_⟩
      fin_cases j
      · exact ha
      · exact hb
      · exact (hi hj).elim
      · exact hd
    · obtain ⟨p,ha,hb,hc⟩ := abc
      refine ⟨p,Set.mem_iInter₂.mpr fun j hj => ?_⟩
      fin_cases j
      · exact ha
      · exact hb
      · exact hc
      · exact (hi hj).elim
  obtain ⟨p,hp⟩ := good
  have hit (i : Fin 4) := Set.mem_iInter₂.mp hp i (mem_univ i)
  exact ⟨p,hit 0,hit 1,hit 2,hit 3⟩

/-- Two points in a convex set cannot both minimize norm unless they agree. -/
theorem closest_unique {S : Set (EuclideanSpace ℝ (Fin 2))} (cv : Convex ℝ S) {x y : (EuclideanSpace ℝ (Fin 2))} (hx : x ∈ S)
    (hy : y ∈ S) (mn : ∀ p ∈ S, ‖x‖ ≤ ‖p‖) (h : ‖y‖ ≤ ‖x‖) : x = y := by
  by_contra ne
  have mid := cv hx hy (show (0:ℝ) ≤ 1 / 2 by norm_num) (show (0:ℝ) ≤ 1 / 2 by norm_num)
    (show (1:ℝ)/2 + 1/2 = 1 by norm_num)
  rw [← smul_add] at mid
  exact (not_lt_of_ge (mn _ mid)) ((norm_midpoint_lt_iff (le_antisymm (mn _ hy) h)).mpr ne)

variable {ι : Type} (I : Finset ι) (K : ι → Set (EuclideanSpace ℝ (Fin 2)))

/-- Reduce arbitrary convex sets to compact subsets preserving the nerve.
One witness per nonempty subfamily suffices. -/
theorem compact_model (cv : ∀ i ∈ I, Convex ℝ (K i)) :
    ∃ C : ι → Set (EuclideanSpace ℝ (Fin 2)), (∀ i ∈ I, C i ⊆ K i) ∧ (∀ i, Convex ℝ (C i)) ∧
      (∀ i, IsCompact (C i)) ∧
      ∀ S ⊆ I, (∃ x, ∀ i ∈ S, x ∈ K i) → ∃ x, ∀ i ∈ S, x ∈ C i := by
  classical
  choose! w hw using (show ∀ S : Finset ι, (∃ x, ∀ i ∈ S, x ∈ K i) →
    ∃ x, ∀ i ∈ S, x ∈ K i from fun _ h => h)
  let W := I.powerset.image w
  let V (i : ι) := W.filter (· ∈ K i)
  refine ⟨fun i => convexHull ℝ (V i : Set (EuclideanSpace ℝ (Fin 2))),?_,fun i => convex_convexHull ℝ _,
    fun i => (V i).finite_toSet.isCompact_convexHull ℝ,?_⟩
  · intro i hi
    apply convexHull_min _ (cv i hi)
    exact fun _ hp => (mem_filter.mp hp).2
  · intro S hs h
    refine ⟨w S,fun i hi => subset_convexHull ℝ _ ?_⟩
    exact mem_filter.mpr ⟨mem_image_of_mem w (mem_powerset.mpr hs),hw S h i hi⟩

/-- A restricted extreme pair. Only pairs in R compete for the maximum.
The third set must make two more admissible pairs and have a genuine
triple intersection with the winners. -/
theorem extreme_pair {ι : Type} (I : Finset ι) (K : ι → Set (EuclideanSpace ℝ (Fin 2)))
    (cv : ∀ i ∈ I, Convex ℝ (K i)) (R : ι → ι → Prop)
    (edge : ∃ a ∈ I, ∃ b ∈ I, R a b)
    (meet : ∀ a ∈ I, ∀ b ∈ I, R a b → ∃ x, x ∈ K a ∧ x ∈ K b) :
    ∃ a ∈ I, ∃ b ∈ I, R a b ∧ ∃ p ∈ K a ∩ K b,
      ∀ i ∈ I, R a i → R b i → (∃ x, x ∈ K a ∧ x ∈ K b ∧ x ∈ K i) → p ∈ K i := by
  classical
  obtain ⟨C,sub,conv,compact,keep⟩ := compact_model I K cv
  let J := (I ×ˢ I).filter fun e => R e.1 e.2
  have good (a b : ι) (ha : a ∈ I) (hb : b ∈ I) (hab : R a b) :
      (a,b) ∈ J := mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,hab⟩
  have nearest (e : ι × ι) (he : e ∈ J) :
      ∃ p ∈ C e.1 ∩ C e.2, ∀ w ∈ C e.1 ∩ C e.2, ‖p‖ ≤ ‖w‖ := by
    obtain ⟨h,hr⟩ := mem_filter.mp he
    obtain ⟨ha,hb⟩ := mem_product.mp h
    obtain ⟨x,hx,hy⟩ := meet _ ha _ hb hr
    obtain ⟨y,h⟩ := keep {e.1,e.2} (insert_subset ha (singleton_subset_iff.mpr hb))
      ⟨x,by simp [hx,hy]⟩
    obtain ⟨p,hp,hm⟩ := ((compact e.1).inter_right (compact e.2).isClosed).exists_isMinOn
      ⟨y,h _ (by simp),h _ (by simp)⟩ continuous_norm.continuousOn
    exact ⟨p,hp,fun w hw => hm hw⟩
  choose! p mem mn using nearest
  obtain ⟨u,hu,v,hv,uv⟩ := edge
  obtain ⟨⟨a,b⟩,hab,mx⟩ := exists_max_image J (fun e => ‖p e‖) ⟨_,good _ _ hu hv uv⟩
  obtain ⟨h,hr⟩ := mem_filter.mp hab
  obtain ⟨ha,hb⟩ := mem_product.mp h
  have pm := mem (a,b) hab
  refine ⟨a,ha,b,hb,hr,p (a,b),⟨sub a ha pm.1,sub b hb pm.2⟩,?_⟩
  rintro i hi ai bi ⟨x,xa,xb,xi⟩
  obtain ⟨y,hy⟩ := keep {a,b,i} (insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hi))) ⟨x,by simp [xa,xb,xi]⟩
  let D := Metric.closedBall (0 : (EuclideanSpace ℝ (Fin 2))) ‖p (a,b)‖
  have bound (e : ι × ι) (he : e ∈ J) : p e ∈ D := by
    rw [show D = Metric.closedBall (0 : (EuclideanSpace ℝ (Fin 2))) ‖p (a,b)‖ from rfl,Metric.mem_closedBall,dist_zero_right]
    exact mx e he
  have aj := good a i ha hi ai
  have bj := good b i hb hi bi
  obtain ⟨w,wa,wb,wi,wd⟩ := four_meet (conv a) (conv b) (conv i)
    (show Convex ℝ D from convex_closedBall _ _)
    ⟨y,hy a (by simp),hy b (by simp),hy i (by simp)⟩
    ⟨p (a,b),pm.1,pm.2,bound _ hab⟩
    ⟨p (a,i),(mem _ aj).1,(mem _ aj).2,bound _ aj⟩
    ⟨p (b,i),(mem _ bj).1,(mem _ bj).2,bound _ bj⟩
  have nw : ‖w‖ ≤ ‖p (a,b)‖ := by simpa [D,Metric.mem_closedBall] using wd
  have eq := closest_unique ((conv a).inter (conv b)) pm ⟨wa,wb⟩ (mn _ hab) nw
  exact sub i hi (eq.symm ▸ wi)

/-- All failed extensions of a single constraint are hit by one point.
For each failure use its test together with that label. A union of
three such certificates fits the original budget. -/
theorem failed_extensions (cv : ∀ i ∈ I, Convex ℝ (K i)) (D : Set (EuclideanSpace ℝ (Fin 2)))
    (k : ℕ) (loc : ∀ s ⊆ I, s.card ≤ 3*(k+1) →
      ∃ x ∈ D, ∃ y, ∀ i ∈ s, x ∈ K i ∨ y ∈ K i) :
    ∃ y, ∀ i ∈ I, (¬ ∀ s ⊆ I, s.card ≤ k →
      ∃ x ∈ D ∩ K i, ∃ w, ∀ j ∈ s, x ∈ K j ∨ w ∈ K j) → y ∈ K i := by
  classical
  let J := I.filter fun i => ¬ ∀ s ⊆ I, s.card ≤ k →
    ∃ x ∈ D ∩ K i, ∃ w, ∀ j ∈ s, x ∈ K j ∨ w ∈ K j
  have cert (i : ι) (hi : i ∈ J) :
      ∃ t ⊆ I, t.card ≤ k+1 ∧ ∀ x ∈ D, ∀ y, (∀ j ∈ t, x ∈ K j ∨ y ∈ K j) → y ∈ K i := by
    obtain ⟨hiI,bad⟩ := mem_filter.mp hi
    push Not at bad
    obtain ⟨s,hs,hc,hn⟩ := bad
    refine ⟨insert i s,insert_subset hiI hs,(card_insert_le _ _).trans (by omega),?_⟩
    intro x hx y hxy
    apply (hxy i (mem_insert_self _ _)).resolve_left
    intro hxi
    obtain ⟨j,hj,hxj,hyj⟩ := hn x ⟨hx,hxi⟩ y
    exact hyj ((hxy j (mem_insert_of_mem hj)).resolve_left hxj)
  choose! t sub size hit using cert
  have inter : (⋂ i ∈ J, K i).Nonempty := by
    apply Convex.helly_theorem' (𝕜 := ℝ) (fun i hi => cv i (mem_filter.mp hi).1)
    intro s hs hc
    have ns : s.card ≤ 3 := by simpa using hc
    have si : s.biUnion t ⊆ I := by
      intro i hi
      obtain ⟨j,hj,hij⟩ := mem_biUnion.mp hi
      exact sub j (hs hj) hij
    have cost : (s.biUnion t).card ≤ 3*(k+1) := calc
      _ ≤ ∑ j ∈ s, (t j).card := card_biUnion_le
      _ ≤ ∑ _j ∈ s, (k+1) := sum_le_sum fun j hj => size j (hs hj)
      _ = s.card * (k+1) := by simp
      _ ≤ 3*(k+1) := Nat.mul_le_mul_right _ ns
    obtain ⟨x,hx,y,hxy⟩ := loc _ si cost
    exact ⟨y,Set.mem_iInter₂.mpr fun i hi => hit i (hs hi) x hx y
      (fun j hj => hxy j (mem_biUnion.mpr ⟨i,hi,hj⟩))⟩
  obtain ⟨y,hy⟩ := inter
  exact ⟨y,fun i hi hf => Set.mem_iInter₂.mp hy i (mem_filter.mpr ⟨hi,hf⟩)⟩

theorem orient (a : ι) (ha : a ∈ I) {n : ℕ}
    (loc : ∀ s ⊆ I, s.card ≤ n+1 → ∃ x y, ∀ i ∈ s, x ∈ K i ∨ y ∈ K i) :
    ∀ s ⊆ I, s.card ≤ n → ∃ x ∈ K a, ∃ y, ∀ i ∈ s, x ∈ K i ∨ y ∈ K i := by
  classical
  intro s hs hc
  obtain ⟨x,y,hxy⟩ := loc (insert a s) (insert_subset ha hs)
    ((card_insert_le _ _).trans (by omega))
  rcases hxy a (mem_insert_self _ _) with h|h
  · exact ⟨x,h,y,fun i hi => hxy i (mem_insert_of_mem hi)⟩
  · exact ⟨y,h,x,fun i hi => (hxy i (mem_insert_of_mem hi)).symm⟩

/-- A rejection on three other labels forces opposite assignments
on any cover of a certificate of size at most four. The reference label
is paid for separately. -/
theorem exclusion_cert {a i : ι} (hi : i ∈ I)
    (bad : ¬ ∀ s ⊆ I, s.card ≤ 3 →
      ∃ x ∈ K a ∩ K i, ∃ y, ∀ j ∈ s, x ∈ K j ∨ y ∈ K j) :
    ∃ t ⊆ I, t.card ≤ 4 ∧
      ∀ x y, (∀ j ∈ t, x ∈ K j ∨ y ∈ K j) →
        (x ∈ K a → y ∈ K i) ∧ (y ∈ K a → x ∈ K i) := by
  classical
  push Not at bad
  obtain ⟨s,hs,hc,hn⟩ := bad
  refine ⟨insert i s,insert_subset hi hs,(card_insert_le _ _).trans (by omega),?_⟩
  intro x y h
  have hh := h i (mem_insert_self _ _)
  constructor
  · intro hx
    apply hh.resolve_left
    intro hxi
    obtain ⟨j,hj,hxj,hyj⟩ := hn x ⟨hx,hxi⟩ y
    exact hyj ((h j (mem_insert_of_mem hj)).resolve_left hxj)
  · intro hy
    apply hh.resolve_right
    intro hyi
    obtain ⟨j,hj,hyj,hxj⟩ := hn y ⟨hy,hyi⟩ x
    exact hyj ((h j (mem_insert_of_mem hj)).resolve_left hxj)

/-- The reference sets can intersect. A hollow family of tagged labels
forces a pair to use a different point for each reference set. -/
theorem oriented_tests {a b : ι} (ha : a ∈ I) (hb : b ∈ I)
    (loc : ∀ s ⊆ I, s.card ≤ 100 → ∃ x y, ∀ i ∈ s, x ∈ K i ∨ y ∈ K i)
    (X : Finset ι) (sub : X ⊆ I) (L : ι → Prop)
    (chooseSide : ∀ i ∈ X, ∃ c : ι, (L i → c = b) ∧ (¬ L i → c = a) ∧
      ¬ ∀ s ⊆ I, s.card ≤ 3 → ∃ x ∈ K c ∩ K i, ∃ y, ∀ j ∈ s, x ∈ K j ∨ y ∈ K j)
    {T : Finset ι} (tx : T ⊆ X) (hollow : ∀ w, ∃ i ∈ T, w ∉ K i) :
    ∀ s ⊆ I, ∀ W ⊆ X, s.card + 4*(T.card + W.card) + 2 ≤ 100 →
      ∃ x ∈ K a, ∃ y ∈ K b, (∀ i ∈ s, x ∈ K i ∨ y ∈ K i) ∧
        ∀ i ∈ W, (L i → x ∈ K i) ∧ (¬ L i → y ∈ K i) := by
  classical
  choose! c left right bad using chooseSide
  have cert (i : ι) (hi : i ∈ X) := exclusion_cert I K (sub hi) (bad i hi)
  choose! t small cost force using cert
  intro s hs W hw hn
  let J := T ∪ W
  have jx : J ⊆ X := union_subset tx hw
  let G := insert a (insert b (s ∪ J.biUnion t))
  have subG : G ⊆ I := by
    refine insert_subset ha (insert_subset hb (union_subset hs ?_))
    intro i hi
    obtain ⟨j,hj,hij⟩ := mem_biUnion.mp hi
    exact small j (jx hj) hij
  have costJ : (J.biUnion t).card ≤ 4*(T.card + W.card) := calc
    _ ≤ ∑ j ∈ J, (t j).card := card_biUnion_le
    _ ≤ ∑ _j ∈ J, 4 := sum_le_sum fun j hj => cost j (jx hj)
    _ = 4*J.card := by simp [Nat.mul_comm]
    _ ≤ 4*(T.card + W.card) := Nat.mul_le_mul_left _ (card_union_le _ _)
  have size : G.card ≤ 100 := by
    have := card_union_le s (J.biUnion t)
    have := card_insert_le b (s ∪ J.biUnion t)
    have := card_insert_le a (insert b (s ∪ J.biUnion t))
    unfold G
    omega
  have each (x y : (EuclideanSpace ℝ (Fin 2))) (h : ∀ j ∈ G, x ∈ K j ∨ y ∈ K j) (i : ι) (hi : i ∈ J) :
      (x ∈ K (c i) → y ∈ K i) ∧ (y ∈ K (c i) → x ∈ K i) := by
    exact force i (jx hi) x y (fun j hj => h j (mem_insert_of_mem (mem_insert_of_mem
      (mem_union_right _ (mem_biUnion.mpr ⟨i,hi,hj⟩)))))
  have sep (x y : (EuclideanSpace ℝ (Fin 2))) (h : ∀ j ∈ G, x ∈ K j ∨ y ∈ K j)
      (xa : x ∈ K a) (xb : x ∈ K b) : False := by
    obtain ⟨i,hi,hy⟩ := hollow y
    apply hy
    apply (each x y h i (mem_union_left _ hi)).1
    by_cases li : L i
    · rwa [left i (tx hi) li]
    · rwa [right i (tx hi) li]
  obtain ⟨u,v,h⟩ := loc G subG size
  have ordered : ∃ x ∈ K a, ∃ y ∈ K b, ∀ j ∈ G, x ∈ K j ∨ y ∈ K j := by
    rcases h a (mem_insert_self _ _) with h1|h1
    · have h2 := (h b (mem_insert_of_mem (mem_insert_self _ _))).resolve_left (sep u v h h1)
      exact ⟨u,h1,v,h2,h⟩
    · have h2 := (h b (mem_insert_of_mem (mem_insert_self _ _))).resolve_right
        (sep v u (fun i hi => (h i hi).symm) h1)
      exact ⟨v,h1,u,h2,fun i hi => (h i hi).symm⟩
  obtain ⟨x,xa,y,yb,hit⟩ := ordered
  refine ⟨x,xa,y,yb,fun i hi =>
    hit i (mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ hi))),?_⟩
  intro i hi
  have flip := each x y hit i (mem_union_right _ hi)
  exact ⟨fun li => flip.2 (by rwa [left i (hw hi) li]),
         fun li => flip.1 (by rwa [right i (hw hi) li])⟩

theorem reduce_overlap (disjointCase : H1) (hollowCase : H2)
    {ι : Type} (I : Finset ι) (K : ι → Set (EuclideanSpace ℝ (Fin 2))) (ne : I.Nonempty)
    (cv : ∀ i ∈ I, Convex ℝ (K i))
    (loc : ∀ s ⊆ I, s.card ≤ 100 → ∃ x y, ∀ i ∈ s, x ∈ K i ∨ y ∈ K i) :
    ∃ x y z, ∀ i ∈ I, x ∈ K i ∨ y ∈ K i ∨ z ∈ K i := by
  classical
  by_contra hard
  let R := fun a b => ∀ s ⊆ I, s.card ≤ 3 →
    ∃ x ∈ K a ∩ K b, ∃ y, ∀ i ∈ s, x ∈ K i ∨ y ∈ K i
  have oriented (a : ι) (ha : a ∈ I) : ∀ s ⊆ I, s.card ≤ 12 →
      ∃ x ∈ K a, ∃ y, ∀ i ∈ s, x ∈ K i ∨ y ∈ K i :=
    orient I K a ha (fun s hs hc => loc s hs (by omega))
  obtain ⟨u,hu⟩ := ne
  have diag : R u u := by
    intro s hs hc
    obtain ⟨x,hx,y,hxy⟩ := oriented u hu s hs (by omega)
    exact ⟨x,⟨hx,hx⟩,y,hxy⟩
  have meet (a : ι) (_ : a ∈ I) (b : ι) (_ : b ∈ I) (h : R a b) :
      ∃ x, x ∈ K a ∧ x ∈ K b := by
    obtain ⟨x,hx,_⟩ := h ∅ (empty_subset _) (by simp)
    exact ⟨x,hx⟩
  obtain ⟨a,ha,b,hb,ab,p,pm,hp⟩ := extreme_pair I K cv R ⟨u,hu,u,hu,diag⟩ meet
  let D := K a ∩ K b
  let X := I.filter fun i => p ∉ K i ∧ (D ∩ K i).Nonempty
  have sub : X ⊆ I := filter_subset _ _
  have eqX (i : ι) (hi : i ∈ I) : i ∈ X ↔ p ∉ K i ∧ (D ∩ K i).Nonempty :=
    ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨hi,h⟩⟩
  obtain ⟨t,ht⟩ := failed_extensions I K cv D 0 ab
  have outside (i : ι) (hi : i ∈ I) (h : ¬ (D ∩ K i).Nonempty) : t ∈ K i := by
    apply ht i hi
    intro yes
    obtain ⟨w,hw,_⟩ := yes ∅ (empty_subset _) (by simp)
    exact h ⟨w,hw⟩
  have residual : ¬ ∃ x y, ∀ i ∈ I, (D ∩ K i).Nonempty → x ∈ K i ∨ y ∈ K i := by
    rintro ⟨x,y,h⟩
    apply hard
    exact ⟨t,x,y,fun i hi => or_iff_not_imp_left.mpr fun hti =>
      h i hi (not_not.mp (mt (outside i hi) hti))⟩
  have misses (z : (EuclideanSpace ℝ (Fin 2))) : ∃ i ∈ X, z ∉ K i := by
    by_contra! h
    exact residual ⟨p,z,fun i hi hn => or_iff_not_imp_left.mpr fun npi =>
      h i ((eqX i hi).mpr ⟨npi,hn⟩)⟩
  have tag (i : ι) (hi : i ∈ X) : ¬ R b i ∨ ¬ R a i := by
    obtain ⟨miss,x,⟨xa,xb⟩,xi⟩ := (eqX i (sub hi)).mp hi
    exact or_iff_not_imp_left.mpr fun bi ai =>
      miss (hp i (sub hi) ai (not_not.mp bi) ⟨x,xa,xb,xi⟩)
  have grouped : ∃ q r, ∀ i ∈ X, (¬ R b i → q ∈ K i) ∧ (R b i → r ∈ K i) := by
    obtain ⟨q,hq⟩ := failed_extensions I K cv (K b) 3 (oriented b hb)
    obtain ⟨r,hr⟩ := failed_extensions I K cv (K a) 3 (oriented a ha)
    exact ⟨q,r,fun i hi => ⟨hq i (sub hi),fun bi =>
      hr i (sub hi) ((tag i hi).resolve_left (not_not.mpr bi))⟩⟩
  have side (i : ι) (hi : i ∈ X) : ∃ c : ι,
      (¬ R b i → c = b) ∧ (¬ ¬ R b i → c = a) ∧ ¬ R c i := by
    by_cases h : R b i
    · exact ⟨a,fun e => (e h).elim,fun _ => rfl,(tag i hi).resolve_left (not_not.mpr h)⟩
    exact ⟨b,fun _ => rfl,fun e => (e h).elim,h⟩
  have prescribed {T : Finset ι} (tx : T ⊆ X) (hT : ∀ z, ∃ i ∈ T, z ∉ K i)
      (s : Finset ι) (hs : s ⊆ I) (W : Finset ι) (hw : W ⊆ X)
      (c : s.card + 4*(T.card + W.card) + 2 ≤ 100) :
      ∃ x ∈ K a, ∃ y ∈ K b, (∀ i ∈ s, x ∈ K i ∨ y ∈ K i) ∧
        ∀ i ∈ W, (¬ R b i → x ∈ K i) ∧ (R b i → y ∈ K i) := by
    obtain ⟨x,hx,y,hy,hit,lr⟩ := oriented_tests I K ha hb loc X sub
      (fun i => ¬ R b i) side tx hT s hs W hw c
    exact ⟨x,hx,y,hy,hit,fun i hi =>
      ⟨(lr i hi).1,fun h => (lr i hi).2 (not_not.mpr h)⟩⟩
  by_cases pair : ∀ i ∈ X, ∀ j ∈ X, (K i ∩ K j).Nonempty
  · have triple : ∃ T ⊆ X, T.card = 3 ∧ ∀ z, ∃ i ∈ T, z ∉ K i := by
      by_contra! no
      have all : (⋂ i ∈ X, K i).Nonempty := by
        apply Convex.helly_theorem' (𝕜 := ℝ) (fun i hi => cv i (sub hi))
        intro T tx hc
        have h3 : T.card ≤ 3 := by simpa using hc
        by_cases e : T.card = 3
        · obtain ⟨z,hz⟩ := no T tx e
          exact ⟨z,Set.mem_iInter₂.mpr hz⟩
        obtain ⟨i,hi,_⟩ := misses p
        obtain ⟨a',h1,b',h2,inc⟩ : ∃ a' ∈ X, ∃ b' ∈ X, T ⊆ ({a',b'} : Finset ι) := by
          by_cases two : T.card = 2
          · obtain ⟨j,l,_,rfl⟩ := card_eq_two.mp two
            exact ⟨j,tx (by simp),l,tx (by simp),Subset.rfl⟩
          by_cases one : T.card = 1
          · obtain ⟨j,rfl⟩ := card_eq_one.mp one
            exact ⟨j,tx (by simp),j,tx (by simp),by simp⟩
          have empty : T = ∅ := card_eq_zero.mp (by omega)
          exact ⟨i,hi,i,hi,by simp [empty]⟩
        obtain ⟨z,za,zb⟩ := pair a' h1 b' h2
        refine ⟨z,Set.mem_iInter₂.mpr fun j hj => ?_⟩
        rcases mem_insert.mp (inc hj) with rfl|e'
        · exact za
        rwa [mem_singleton.mp e']
      obtain ⟨z,hz⟩ := all
      obtain ⟨i,hi,hn⟩ := misses z
      exact hn (Set.mem_iInter₂.mp hz i hi)
    obtain ⟨T,tx,nT,ht'⟩ := triple
    apply hard
    apply hollowCase ι I K cv loc a ha b hb ab p pm X sub eqX residual
      ⟨t,outside⟩ tag grouped pair ⟨T,tx,nT,ht'⟩
    intro s hs W hw hc
    exact prescribed tx ht' s hs W hw (by omega)
  push Not at pair
  obtain ⟨i,hi,j,hj,d⟩ := pair
  have dis : Disjoint (K i) (K j) :=
    Set.disjoint_iff_inter_eq_empty.mpr d
  have tx : ({i,j} : Finset ι) ⊆ X := insert_subset hi (singleton_subset_iff.mpr hj)
  have ht' (z : (EuclideanSpace ℝ (Fin 2))) : ∃ l ∈ ({i,j} : Finset ι), z ∉ K l := by
    by_cases zi : z ∈ K i
    · exact ⟨j,by simp,fun zj => Set.disjoint_left.mp dis zi zj⟩
    exact ⟨i,by simp,zi⟩
  apply hard
  apply disjointCase ι I K cv loc a ha b hb ab p pm X sub eqX residual
    ⟨t,outside⟩ tag grouped ⟨i,hi,j,hj,dis⟩
  intro s hs W hw hc
  have two : ({i,j} : Finset ι).card ≤ 2 :=
    (card_insert_le _ _).trans (by simp)
  exact prescribed tx ht' s hs W hw (by omega)

theorem main : H1 → H2 → OMA.R_mo_382292_R2.H2 := by
  classical
  intro disj hollow F lo cv loc _
  have small : ∀ s ⊆ F, s.card ≤ 100 →
      ∃ x y, ∀ i ∈ s, x ∈ i ∨ y ∈ i := by
    intro s hs hc
    obtain ⟨G,inc,sub,c⟩ := Finset.exists_subsuperset_card_eq hs hc lo
    obtain ⟨p,hp⟩ := loc G sub c
    refine ⟨p 0,p 1,fun i hi => ?_⟩
    obtain ⟨j,hj⟩ := hp i (inc hi)
    fin_cases j
    · exact Or.inl hj
    · exact Or.inr hj
  have ne : F.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x,y,z,hit⟩ := reduce_overlap disj hollow F id ne cv small
  refine ⟨![x,y,z],fun i hi => ?_⟩
  rcases hit i hi with h|h|h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩

end OMA.R_mo_382292_R2_H2_R1
