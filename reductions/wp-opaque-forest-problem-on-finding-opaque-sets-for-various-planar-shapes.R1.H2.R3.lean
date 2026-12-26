import OMAReductions.R_wp_opaque_forest_problem_on_finding_opaque_sets_for_various_planar_shapes_R1

-- Reduction wp-opaque-forest-problem-on-finding-opaque-sets-for-various-planar-shapes.R1.H2.R3 of step wp-opaque-forest-problem-on-finding-opaque-sets-for-various-planar-shapes.R1.H2
-- Credit: @marksbuild

/-!
# A finite rational test for the opaque square

The problem is the rectifiable square barrier question described in
Dumitrescu and Jiang, The opaque square (arXiv 1311.3323).
Parent reduction by @gdyan2022, PR 176749.

If any countable system of arcs is opaque at cost strictly below L,
finiteCertificate gives finitely many rational polygonal paths and a
finite certificate at a rational price still below L. This works even
without separately assuming continuity or connectedness.

* Parametrize a line meeting the square by a level z in [0,1] of
  (1-t)x + ty or (1-t)x + t(1-y), with t in [0,1].
* Dilate from the initial point of each arc by 1+δ. Add a tiny square
  there with size δ/2^i. Every such line now has points strictly on both
  sides on one path. This includes lines through the centre of dilation.
* Use compactness in the two charts to keep finitely many witnesses and
  a uniform positive margin. Sort their sample times and join the points
  in this order to control the cost by variation. Round the vertices and
  strictly overestimate each length with rational numbers.
* A mesh of m by m cells in each chart suffices. For each cell one path
  has a low and high vertex witnessing the inequalities at both ends of
  its direction interval. Linearity gives the whole cell (fromMesh).
  The projected path passes through all intermediate values.
* Counting the offset bins on both diagonals gives a strict bound
  2 < sum max(abs dx,abs dy) on the certificates. Thus two_le proves
  the classical length bound 2 for the original countable barriers.

The remaining problems concern finite data only. H1 asks for localization
to the box [-1,2]^2 without a higher rational price. H2 asks for a purely
rational lower bound in this window. Above 2, the positive threshold
sqrt(2)+sqrt(6)/2 is identified by (2 price^2 - 7)^2 = 48. Both H1 and H2
are open here. Together they would give the full square bound, including
the assigned disconnected case.
-/

namespace OMA.R_wp_opaque_forest_problem_on_finding_opaque_sets_for_various_planar_shapes_R1_H2_R3

section
open OMA.S_wp_opaque_forest_problem_on_finding_opaque_sets_for_various_planar_shapes
open scoped ENNReal
open Finset

/-- The two slope charts. Each maps the square onto the unit interval. -/
theorem hitLine (C : ℕ → Arc) (h : Opaque (⋃ i, Set.range (C i)))
    (b : Bool) (t z : Set.Icc (0:ℝ) 1) :
    let P := fun (b : Bool) (t : ℝ) (p : Plane) => (1-t)*p 0 + t*(if b then p 1 else 1-p 1)
    ∃ i s, P b t (C i s) = z := by
  intro P
  let x : Plane := !₂[z.val, if b then z.val else 1-z.val]
  let d : Plane := !₂[t.val, if b then t.val-1 else 1-t.val]
  have nd : d ≠ 0 := by
    intro he
    have e := congrArg (fun p : Plane => p 0) he
    have f := congrArg (fun p : Plane => p 1) he
    cases b <;> simp [d] at e f <;> subst t <;> norm_num at f
  have xs : x ∈ square := by
    intro j
    have := z.property.1
    have := z.property.2
    fin_cases j <;> cases b <;> simp [x,Set.mem_Icc]; constructor <;> linarith
  obtain ⟨r, hr⟩ := h x d nd ⟨0, by simpa using xs⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hr
  obtain ⟨s, hs⟩ := hi
  refine ⟨i,s,?_⟩
  rw [hs]
  cases b <;> simp [P,x,d] <;> ring

/-- Dilate from the base. The four corners of a tiny square at the base
handle lines passing through it, including curves consisting of one point. -/
theorem strictPair (δ h : ℝ) (hd : 0 < δ) (hh : 0 < h) (p q : Plane)
    (b : Bool) (t : ℝ) :
    let P := fun (b : Bool) (t : ℝ) (p : Plane) => (1-t)*p 0 + t*(if b then p 1 else 1-p 1)
    let V := fun (p : Plane) (h : ℝ) (j : ℕ) =>
    p + !₂[if j = 0 ∨ j = 2 then -h else h, if j = 0 ∨ j = 3 then -h else h]
    let w := fun j : ℕ => if j < 4 then V p h j else p + (1+δ) • (q-p)
    ∃ j k : ℕ, j ≤ 4 ∧ k ≤ 4 ∧ P b t (w j) < P b t q ∧ P b t q < P b t (w k) := by
  intro P V w
  have e : P b t (w 4) = P b t q + δ * (P b t q - P b t p) := by
    cases b <;> norm_num [w,P] <;> ring
  have corners : ∃ j k : ℕ, j < 4 ∧ k < 4 ∧ P b t (w j) = P b t p - h ∧ P b t (w k) = P b t p + h := by
    cases b
    · refine ⟨2,3,by decide,by decide,?_ ,?_⟩ <;> norm_num [w,P,V] <;> ring
    · refine ⟨0,1,by decide,by decide,?_ ,?_⟩ <;> norm_num [w,P,V] <;> ring
  obtain ⟨j,k,hj,hk,left,right⟩ := corners
  rcases lt_trichotomy (P b t q) (P b t p) with a|a|a
  · exact ⟨4,k,le_rfl,hk.le,by nlinarith,by linarith⟩
  · exact ⟨j,k,hj.le,hk.le,by linarith,by linarith⟩
  · exact ⟨j,4,hj.le,le_rfl,by linarith,by nlinarith⟩

end

section
open OMA.S_wp_opaque_forest_problem_on_finding_opaque_sets_for_various_planar_shapes
open scoped ENNReal
open Finset

theorem finiteSample (C : ℕ → Arc) (o : Opaque (⋃ i, Set.range (C i)))
    (δ : ℝ) (hd : 0 < δ) (h : ℕ → ℝ) (pos : ∀ i, 0 < h i) :
    let P := fun (b : Bool) (t : ℝ) (p : Plane) => (1-t)*p 0 + t*(if b then p 1 else 1-p 1)
    let V := fun (p : Plane) (h : ℝ) (j : ℕ) =>
    p + !₂[if j = 0 ∨ j = 2 then -h else h, if j = 0 ∨ j = 3 then -h else h]
    let W := fun (i : ℕ) (s : (Set.Icc (0:ℝ) 1)) (j : ℕ) =>
      if j < 4 then V (C i 0) (h i) j else C i 0 + (1+δ) • (C i s - C i 0)
    ∃ (I : Finset ℕ) (S : Finset (Set.Icc (0:ℝ) 1)) (ε : ℝ), 0 < ε ∧
      ∀ (b : Bool) (t z : Set.Icc (0:ℝ) 1), ∃ i ∈ I, ∃ s ∈ S, ∃ j k : ℕ, j ≤ 4 ∧ k ≤ 4 ∧
        P b t (W i s j) + ε < z ∧ z.val + ε < P b t (W i s k) := by
  intro P V W
  let U (a : ℕ × (Set.Icc (0:ℝ) 1) × {r : ℝ // 0 < r}) : Set (Bool × (Set.Icc (0:ℝ) 1) × (Set.Icc (0:ℝ) 1)) :=
    ⋃ (j : ℕ) (_ : j ≤ 4) (k : ℕ) (_ : k ≤ 4),
      {x | P x.1 x.2.1 (W a.1 a.2.1 j) + a.2.2.val < x.2.2.val ∧
           x.2.2.val + a.2.2.val < P x.1 x.2.1 (W a.1 a.2.1 k)}
  have co (p : Plane) : Continuous (fun x : (Bool × (Set.Icc (0:ℝ) 1) × (Set.Icc (0:ℝ) 1)) => P x.1 x.2.1 p) := by
    refine continuous_prod_of_discrete_left.mpr ?_
    intro b
    dsimp [P]
    fun_prop
  have op : ∀ a, IsOpen (U a) := by
    intro a
    refine isOpen_iUnion (fun j => isOpen_iUnion (fun _ =>
      isOpen_iUnion (fun k => isOpen_iUnion (fun _ => ?_))))
    exact (isOpen_lt ((co _).add continuous_const) (by fun_prop)).inter
      (isOpen_lt (by fun_prop) (co _))
  have cov : Set.univ ⊆ ⋃ a, U a := by
    rintro ⟨b,t,z⟩ _
    obtain ⟨i,s,e⟩ := hitLine C o b t z
    obtain ⟨j,k,hj,hk,l,r⟩ := strictPair δ (h i) hd (pos i) (C i 0) (C i s) b t
    rw [e] at l r
    let u := P b t (W i s j)
    let v := P b t (W i s k)
    change u < z.val at l
    change z.val < v at r
    let a := min (z.val-u) (v-z.val) / 2
    have ap : 0 < a := half_pos (lt_min (by linarith) (by linarith))
    refine Set.mem_iUnion.mpr ⟨(i,s,⟨a,ap⟩),?_⟩
    simp only [U,Set.mem_iUnion,Set.mem_ofPred_eq]
    refine ⟨j,hj,k,hk,?_⟩
    change u+a < z.val ∧ z.val+a < v
    unfold a
    constructor <;> linarith [min_le_left (z.val-u) (v-z.val),min_le_right (z.val-u) (v-z.val)]
  obtain ⟨A,ha⟩ := isCompact_univ.elim_finite_subcover U op cov
  have found := ha (Set.mem_univ (false,(0:Set.Icc (0:ℝ) 1),(0:Set.Icc (0:ℝ) 1)))
  obtain ⟨a,mem,_⟩ := Set.mem_iUnion₂.mp found
  obtain ⟨m,_,least⟩ := A.exists_min_image (fun a => a.2.2.val) ⟨a,mem⟩
  refine ⟨A.image Prod.fst,A.image (fun a => a.2.1),m.2.2.val,m.2.2.property,?_⟩
  intro b t z
  obtain ⟨x,hx,data⟩ := Set.mem_iUnion₂.mp (ha (Set.mem_univ (b,t,z)))
  simp only [U,Set.mem_iUnion,Set.mem_ofPred_eq] at data
  obtain ⟨j,hj,k,hk,l,r⟩ := data
  refine ⟨x.1,mem_image_of_mem _ hx,x.2.1,mem_image_of_mem _ hx,j,k,hj,hk,?_,?_⟩
  · exact lt_of_le_of_lt (add_le_add_right (least x hx) _) l
  · exact lt_of_le_of_lt (add_le_add_right (least x hx) _) r

end

section
open OMA.S_wp_opaque_forest_problem_on_finding_opaque_sets_for_various_planar_shapes
open scoped ENNReal
open Finset

theorem sortedTimes (S : Finset (Set.Icc (0:ℝ) 1)) :
    ∃ (n : ℕ) (u : ℕ → Set.Icc (0:ℝ) 1), Monotone u ∧ u 0 = 0 ∧ ∀ s ∈ S, ∃ l ≤ n, u l = s := by
  let T := insert (0 : Set.Icc (0:ℝ) 1) S
  have z : (0 : Set.Icc (0:ℝ) 1) ∈ T := mem_insert_self _ _
  have tp : 0 < T.card := card_pos.mpr ⟨_,z⟩
  let e := T.orderEmbOfFin rfl
  let f (i : ℕ) : Fin T.card := ⟨min i (T.card-1),by omega⟩
  have mon : Monotone f := fun _ _ h => Fin.mk_le_mk.mpr (min_le_min_right _ h)
  have get (t) (ht : t ∈ T) : ∃ j ≤ T.card-1, e (f j) = t := by
    obtain ⟨j,rfl⟩ := Set.mem_range.mp (show t ∈ Set.range e by
      rw [show Set.range e = ↑T from range_orderEmbOfFin T rfl]; exact ht)
    refine ⟨j.val, by omega, congrArg e (Fin.ext ?_)⟩
    exact min_eq_left (by omega)
  refine ⟨T.card-1,fun j => e (f j),e.monotone.comp mon,?_,fun t ht =>
    get _ (mem_insert_of_mem ht)⟩
  obtain ⟨j,_,hj⟩ := get _ z
  exact le_antisymm ((e.monotone (mon (Nat.zero_le j))).trans hj.le) (e (f 0)).property.1

theorem pathLength (C : Arc) (finite : eVariationOn C Set.univ ≠ ⊤)
    (u : ℕ → Set.Icc (0:ℝ) 1) (hu : Monotone u) (n : ℕ) :
    (∑ j ∈ range n, dist (C (u (j+1))) (C (u j))) ≤ (eVariationOn C Set.univ).toReal := by
  have sum := eVariationOn.sum_le (f:=C) (s:=Set.univ) (n:=n) hu (fun _ => Set.mem_univ _)
  have q := ENNReal.toReal_mono finite sum
  rw [ENNReal.toReal_sum (fun j _ => edist_ne_top _ _)] at q
  simpa only [edist_dist, ENNReal.toReal_ofReal dist_nonneg] using q

end

section
open OMA.S_wp_opaque_forest_problem_on_finding_opaque_sets_for_various_planar_shapes
open scoped ENNReal
open Finset

theorem cornerDistance (p : Plane) (h : ℝ) (hh : 0 < h) (j : ℕ) :
    let V := fun (p : Plane) (h : ℝ) (j : ℕ) =>
    p + !₂[if j = 0 ∨ j = 2 then -h else h, if j = 0 ∨ j = 3 then -h else h]
    dist (V p h j) p ≤ 2*h := by
  intro V
  unfold V
  rw [dist_eq_norm,add_sub_cancel_left,EuclideanSpace.norm_eq,Fin.sum_univ_two]
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  simp only [Real.norm_eq_abs,sq_abs]
  split_ifs <;> norm_num <;> nlinarith [sq_nonneg h]

theorem chainBound (C : Arc) (finite : eVariationOn C Set.univ ≠ ⊤)
    (u : ℕ → Set.Icc (0:ℝ) 1) (hu : Monotone u) (u0 : u 0 = 0)
    (n : ℕ) (δ h : ℝ) (hd : 0 < δ) (hh : 0 < h) :
    let V := fun (p : Plane) (h : ℝ) (j : ℕ) =>
    p + !₂[if j = 0 ∨ j = 2 then -h else h, if j = 0 ∨ j = 3 then -h else h]
    let v := fun (j : ℕ) =>
    if j < 4 then V (C 0) h j else C 0 + (1+δ) • (C (u (j-4)) - C 0)
    (∑ j ∈ range (4+n), dist (v (j+1)) (v j)) ≤ 16*h + (1+δ)*(eVariationOn C Set.univ).toReal := by
  intro V v
  have short (j : ℕ) (hj : j ≤ 4) : dist (v j) (C 0) ≤ 2*h := by
    rcases lt_or_eq_of_le hj with hj|rfl
    · simpa only [v, if_pos hj] using cornerDistance (C 0) h hh j
    · simp [v,u0]; positivity
  rw [sum_range_add]
  apply add_le_add
  · have step (j) (hj : j ∈ range 4) : dist (v (j+1)) (v j) ≤ 4*h := by
      have := mem_range.mp hj
      linarith [short (j+1) (by omega),short j (by omega),dist_triangle_right (v (j+1)) (v j) (C 0)]
    refine (sum_le_sum step).trans ?_
    simp
    linarith
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (pathLength C finite u hu n) (by positivity : 0 ≤ 1 + δ))
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    have a : 4+j+1-4 = j+1 := by omega
    have b : 4+j-4 = j := by omega
    simp only [v,if_neg (by omega : ¬4+j+1 < 4),if_neg (by omega : ¬4+j < 4),a,b]
    rw [dist_add_left,dist_smul₀,dist_sub_right,Real.norm_eq_abs,abs_of_pos (by positivity)]

end

section
open OMA.S_wp_opaque_forest_problem_on_finding_opaque_sets_for_various_planar_shapes
open scoped ENNReal
open Finset

/-- A strict length budget leaves a uniform positive margin in both
slope charts. In particular no closedness of the entire barrier is needed. -/
theorem polygon (C : ℕ → Arc) (L : ℝ) (o : Opaque (⋃ i, Set.range (C i)))
    (budget : totalLength C < ENNReal.ofReal L) :
    let P := fun (b : Bool) (t : ℝ) (p : Plane) => (1-t)*p 0 + t*(if b then p 1 else 1-p 1)
    let cost := fun (I : Finset ℕ) (n : ℕ) (v : ℕ → ℕ → Plane) => ∑ i ∈ I, ∑ j ∈ range n, dist (v i (j+1)) (v i j)
    ∃ (I : Finset ℕ) (n : ℕ) (v : ℕ → ℕ → Plane) (ε : ℝ), 0 < ε ∧ cost I n v < L ∧
      ∀ (b : Bool) (t z : (Set.Icc (0:ℝ) 1)), ∃ i ∈ I, ∃ j k : ℕ, j ≤ n ∧ k ≤ n ∧
        P b t (v i j) + ε < z ∧ z.val + ε < P b t (v i k) := by
  intro P cost
  let T := (totalLength C).toReal
  have tn : 0 ≤ T := ENNReal.toReal_nonneg
  have fin : totalLength C ≠ ⊤ := ne_of_lt (budget.trans_le le_top)
  have length : T < L := by
    have pos := ENNReal.ofReal_pos.mp (bot_le.trans_lt budget)
    simpa [T,ENNReal.toReal_ofReal pos.le] using
      (ENNReal.toReal_lt_toReal fin ENNReal.ofReal_ne_top).mpr budget
  let δ := (L-T)/(T+33)
  have dp : 0 < δ := div_pos (by linarith) (by linarith)
  have room : 16*(δ*2)+(1+δ)*T < L := by
    have : δ*(T+33) = L-T := div_mul_cancel₀ _ (by linarith)
    linarith
  let h (i : ℕ) := δ*(1/2:ℝ)^i
  have hp (i) : 0 < h i := by unfold h; positivity
  obtain ⟨I,S,ε,ep,wit⟩ := finiteSample C o δ dp h hp
  obtain ⟨n,u,mon,start,got⟩ := sortedTimes S
  let V := fun (p : Plane) (h : ℝ) (j : ℕ) =>
    p + !₂[if j = 0 ∨ j = 2 then -h else h, if j = 0 ∨ j = 3 then -h else h]
  let v (i j : ℕ) := if j < 4 then V (C i 0) (h i) j else C i 0 + (1+δ) • (C i (u (j-4)) - C i 0)
  refine ⟨I,4+n,v,ε,ep,?_,?_⟩
  · have each (i) : eVariationOn (C i) Set.univ ≠ ⊤ :=
      ne_top_of_le_ne_top fin (ENNReal.le_tsum (f:=fun i => eVariationOn (C i) Set.univ) i)
    have tot : (∑ i ∈ I, (eVariationOn (C i) Set.univ).toReal) ≤ T := by
      rw [← ENNReal.toReal_sum (fun i _ => each i)]
      exact ENNReal.toReal_mono fin (ENNReal.sum_le_tsum I)
    have cheap : ∑ i ∈ I, h i ≤ δ*2 := by
      unfold h
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ((summable_geometric_two.sum_le_tsum I (fun i _ => by positivity)).trans_eq tsum_geometric_two) dp.le
    refine lt_of_le_of_lt ?_ room
    unfold cost
    refine (sum_le_sum (s:=I) (fun i _ => chainBound (C i) (each i) u mon start n δ (h i) dp (hp i))).trans ?_
    rw [sum_add_distrib,← mul_sum,← mul_sum (a:=1+δ)]
    exact add_le_add (mul_le_mul_of_nonneg_left cheap (by norm_num)) (mul_le_mul_of_nonneg_left tot (by linarith))
  · intro b t z
    obtain ⟨i,hi,s,hs,j,k,hj,hk,l,r⟩ := wit b t z
    obtain ⟨a,ha,ua⟩ := got _ hs
    let w := fun (i : ℕ) (s : (Set.Icc (0:ℝ) 1)) (j : ℕ) =>
      if j < 4 then V (C i 0) (h i) j else C i 0 + (1+δ) • (C i s - C i 0)
    let f (m : ℕ) := if m < 4 then m else 4+a
    have small (m : ℕ) : f m ≤ 4+n := by unfold f; split <;> omega
    have eq (m : ℕ) : v i (f m) = w i s m := by
      by_cases mm : m < 4
      · simp [v,f,w,mm]
      · simp [v,f,w,mm,ua]
    refine ⟨i,hi,f j,f k,small _,small _,?_,?_⟩
    · rw [eq]; exact l
    · rw [eq]; exact r

end

section
open OMA.S_wp_opaque_forest_problem_on_finding_opaque_sets_for_various_planar_shapes
open scoped ENNReal
open Finset

theorem roundPoint (x : Plane) (r : ℝ) (rp : 0 < r) :
    ∃ q : Fin 2 → ℚ, dist (!₂[(q 0:ℝ),(q 1:ℝ)] : Plane) x < r := by
  obtain ⟨a,la,ra⟩ := exists_rat_btwn (show x 0-r/2 < x 0+r/2 by linarith)
  obtain ⟨b,lb,rb⟩ := exists_rat_btwn (show x 1-r/2 < x 1+r/2 by linarith)
  refine ⟨![a,b],?_⟩
  rw [EuclideanSpace.dist_eq,Fin.sum_univ_two,Real.sqrt_lt' rp]
  simp [Real.dist_eq]
  nlinarith [mul_pos (sub_pos.mpr la) (sub_pos.mpr ra),mul_pos (sub_pos.mpr lb) (sub_pos.mpr rb)]

theorem moveProjection (x y : Plane) (r : ℝ) (h : dist x y < r)
    (b : Bool) (t : Set.Icc (0:ℝ) 1) :
    let P := fun (b : Bool) (t : ℝ) (p : Plane) => (1-t)*p 0 + t*(if b then p 1 else 1-p 1)
    |P b t x - P b t y| < r := by
  intro P
  have coord (i : Fin 2) : |x i - y i| < r := by
    rw [← Real.dist_eq]
    exact (PiLp.dist_apply_le x y i).trans_lt h
  have h0 := abs_lt.mp (coord 0)
  have h1 := abs_lt.mp (coord 1)
  have tt := t.property.1
  have ts := t.property.2
  have mid (u v : ℝ) (hu : u < r) (hv : v < r) : (1-t.val)*u+t.val*v < r := by
    rcases lt_or_eq_of_le tt with a|a
    · nlinarith [mul_lt_mul_of_pos_left hv a, mul_le_mul_of_nonneg_left hu.le (sub_nonneg.mpr ts)]
    · rw [← a]; simpa using hu
  cases b <;> apply abs_lt.mpr <;> dsimp [P] <;> constructor <;>
    linarith only [mid _ _ h0.2 h1.2, mid _ _ (neg_lt.mp h0.1) h1.2,
      mid _ _ h0.2 (neg_lt.mp h1.1),mid _ _ (neg_lt.mp h0.1) (neg_lt.mp h1.1)]

theorem perturbCost (I : Finset ℕ) (n : ℕ) (v w : ℕ → ℕ → Plane) (r : ℝ)
    (near : ∀ i j, dist (w i j) (v i j) < r) :
    let cost := fun (I : Finset ℕ) (n : ℕ) (v : ℕ → ℕ → Plane) => ∑ i ∈ I, ∑ j ∈ range n, dist (v i (j+1)) (v i j)
    cost I n w ≤ cost I n v + I.card * (n * (2*r)) := by
  intro cost
  have aux (i : ℕ) (j : ℕ) :
      dist (w i (j+1)) (w i j) ≤ dist (v i (j+1)) (v i j) + 2*r := by
    linarith [near i j,near i (j+1),dist_triangle (w i (j+1)) (v i (j+1)) (w i j),
      dist_triangle_right (v i (j+1)) (w i j) (v i j)]
  have sum := sum_le_sum (s:=I) fun i _ => sum_le_sum (s:=range n) (fun j _ => aux i j)
  simpa only [cost,sum_add_distrib,sum_const,nsmul_eq_mul,card_range] using sum

end

section
open OMA.S_wp_opaque_forest_problem_on_finding_opaque_sets_for_various_planar_shapes
open scoped ENNReal
open Finset

theorem smallRadius (I : Finset ℕ) (n : ℕ) (a : ℝ) (ha : 0 < a) :
    ∃ r : ℝ, 0 < r ∧ I.card*(n*(3*r)) < a := by
  let d : ℝ := I.card * (n * 3 : ℝ) + 1
  have pos : 0 < d := by unfold d; positivity
  have h := div_pos ha pos
  refine ⟨a/d,h,?_⟩
  have id := div_mul_cancel₀ a pos.ne'
  unfold d at *
  linarith

theorem rationalCharge (I : Finset ℕ) (n : ℕ) (q : ℕ → ℕ → Fin 2 → ℚ)
    (r : ℝ) (hr : 0 < r) :
    let w := fun (i j : ℕ) => (!₂[(q i j 0:ℝ),(q i j 1:ℝ)] : Plane)
    let cost := fun (I : Finset ℕ) (n : ℕ) (v : ℕ → ℕ → Plane) => ∑ i ∈ I, ∑ j ∈ range n, dist (v i (j+1)) (v i j)
    let charge := fun (I : Finset ℕ) (n : ℕ) (d : ℕ → ℕ → ℚ) => ∑ i ∈ I, ∑ j ∈ range n, d i j
    ∃ d : ℕ → ℕ → ℚ, (∀ i ∈ I, ∀ j ∈ range n, 0 < d i j ∧
        (q i (j+1) 0 - q i j 0)^2 + (q i (j+1) 1 - q i j 1)^2 < (d i j)^2) ∧
      (charge I n d : ℝ) ≤ cost I n w + I.card * (n*r) := by
  intro w cost charge
  have get (i j : ℕ) := exists_rat_btwn (show dist (w i (j+1)) (w i j) <
    dist (w i (j+1)) (w i j) + r by linarith)
  choose d hd using get
  refine ⟨d,?_,?_⟩
  · intro i _ j _
    have dp := dist_nonneg.trans_lt (hd i j).1
    have e := (hd i j).1
    rw [EuclideanSpace.dist_eq,Fin.sum_univ_two,Real.sqrt_lt' dp] at e
    simp [w,Real.dist_eq] at e
    constructor
    · exact_mod_cast dp
    · exact_mod_cast e
  · have s := sum_le_sum (s:=I) fun i _ => sum_le_sum (s:=range n) (fun j _ => (hd i j).2.le)
    simpa [charge,cost,sum_add_distrib] using s

theorem rationalPolygon (C : ℕ → Arc) (L : ℝ) (o : Opaque (⋃ i, Set.range (C i)))
    (budget : totalLength C < ENNReal.ofReal L) :
    let P := fun (b : Bool) (t : ℝ) (p : Plane) => (1-t)*p 0 + t*(if b then p 1 else 1-p 1)
    let charge := fun (I : Finset ℕ) (n : ℕ) (d : ℕ → ℕ → ℚ) => ∑ i ∈ I, ∑ j ∈ range n, d i j
    ∃ (I : Finset ℕ) (n : ℕ) (q : ℕ → ℕ → Fin 2 → ℚ) (d : ℕ → ℕ → ℚ) (ε : ℝ),
      let v := fun (i j : ℕ) => (!₂[(q i j 0:ℝ),(q i j 1:ℝ)] : Plane)
      0 < ε ∧ (charge I n d : ℝ) < L ∧ (∀ i ∈ I, ∀ j ∈ range n, 0 < d i j ∧
        (q i (j+1) 0 - q i j 0)^2 + (q i (j+1) 1 - q i j 1)^2 < (d i j)^2) ∧
      ∀ (b : Bool) (t z : (Set.Icc (0:ℝ) 1)), ∃ i ∈ I, ∃ j k : ℕ, j ≤ n ∧ k ≤ n ∧
        P b t (v i j) + ε < z ∧ z.val + ε < P b t (v i k) := by
  intro P charge
  let cost := fun (I : Finset ℕ) (n : ℕ) (v : ℕ → ℕ → Plane) => ∑ i ∈ I, ∑ j ∈ range n, dist (v i (j+1)) (v i j)
  obtain ⟨I,n,u,e,ep,lt,test⟩ := polygon C L o budget
  obtain ⟨a,ap,ha⟩ := smallRadius I n (L - cost I n u) (sub_pos.mpr lt)
  let r := min a (e/2)
  have rp : 0 < r := lt_min ap (by positivity)
  have re : r ≤ e/2 := min_le_right _ _
  choose q close using fun (i j : ℕ) => roundPoint (u i j) r rp
  let w := fun (i j : ℕ) => (!₂[(q i j 0:ℝ),(q i j 1:ℝ)] : Plane)
  obtain ⟨d,steps,price⟩ := rationalCharge I n q r rp
  refine ⟨I,n,q,d,e/2,by positivity,?_,steps,?_⟩
  · have near : ∀ i j, dist (w i j) (u i j) < r := close
    have first : cost I n w ≤ cost I n u + I.card * (n * (2*r)) := perturbCost I n u w r near
    change (charge I n d : ℝ) ≤ cost I n w + I.card * (n*r) at price
    have low : (I.card:ℝ)*(n*(3*r)) ≤ I.card*(n*(3*a):ℝ) := by
      have : r ≤ a := min_le_left _ _
      gcongr
    linarith
  · intro b t z
    obtain ⟨i,hi,j,k,hj,hk,l,h⟩ := test b t z
    have err (m) : |P b t (w i m) - P b t (u i m)| < r :=
      moveProjection _ _ r (close i m) b t
    refine ⟨i,hi,j,k,hj,hk,?_,?_⟩
    · change P b t (w i j) + e/2 < z.val
      change P b t (u i j) + e < z.val at l
      linarith [(abs_lt.mp (err j)).2]
    · change z.val + e/2 < P b t (w i k)
      change z.val + e < P b t (u i k) at h
      linarith [(abs_lt.mp (err k)).1]

end

section
open OMA.S_wp_opaque_forest_problem_on_finding_opaque_sets_for_various_planar_shapes
open scoped ENNReal
open Finset

theorem gridIdentity (m l : ℕ) (hm : 0 < (m:ℝ)) (b : Bool) (x : Fin 2 → ℚ) :
    let P := fun (b : Bool) (t : ℝ) (p : Plane) => (1-t)*p 0 + t*(if b then p 1 else 1-p 1)
    let Q := fun (m l : ℕ) (b : Bool) (x : Fin 2 → ℚ) =>
      ((m:ℚ)-l) * x 0 + (l:ℚ) * (if b then x 1 else 1 - x 1)
    let p := fun (q : Fin 2 → ℚ) => (!₂[(q 0:ℝ),(q 1:ℝ)] : Plane)
    let d := (if b then p x 1 else 1 - p x 1) - p x 0
    (Q m l b x : ℝ) = P b (l/(m:ℝ)) (p x) * m ∧
    (Q m (l+1) b x : ℝ) = P b (l/(m:ℝ)) (p x) * m + d := by
  intro P Q p d
  cases b <;> constructor <;> simp [Q,P,d,p] <;> field_simp <;> ring

/-- A common rational mesh certifies every direction and offset. The two
endpoints of a direction cell have the same strict witnesses for each
offset cell. All checks on the resulting data are rational comparisons. -/
theorem mesh (I : Finset ℕ) (n : ℕ) (q : ℕ → ℕ → Fin 2 → ℚ) (ε : ℝ) (ep : 0 < ε) :
    let P := fun (b : Bool) (t : ℝ) (p : Plane) => (1-t)*p 0 + t*(if b then p 1 else 1-p 1)
    let v := fun (i j : ℕ) => (!₂[(q i j 0:ℝ),(q i j 1:ℝ)] : Plane)
    let Q := fun (m l : ℕ) (b : Bool) (x : Fin 2 → ℚ) =>
      ((m:ℚ)-l) * x 0 + (l:ℚ) * (if b then x 1 else 1 - x 1)
    (∀ (b : Bool) (t z : (Set.Icc (0:ℝ) 1)), ∃ i ∈ I, ∃ j k : ℕ, j ≤ n ∧ k ≤ n ∧
        P b t (v i j) + ε < z ∧ z.val + ε < P b t (v i k)) →
    ∃ m : ℕ, 0 < m ∧ (∀ (b : Bool) (l a : ℕ), l < m → a < m →
      ∃ i ∈ I, ∃ j k : ℕ, j ≤ n ∧ k ≤ n ∧
        Q m l b (q i j) < a ∧ Q m (l+1) b (q i j) < a ∧
        (a:ℚ)+1 < Q m l b (q i k) ∧ (a:ℚ)+1 < Q m (l+1) b (q i k)) := by
  intro P v Q cover
  let d (b : Bool) (p : Plane) := (if b then p 1 else 1-p 1) - p 0
  let S := (univ : Finset Bool) ×ˢ I ×ˢ range (n+1)
  let f (z : Bool × ℕ × ℕ) := |d z.1 (v z.2.1 z.2.2)|
  let B := ∑ x ∈ S, f x
  have bn : 0 ≤ B := sum_nonneg (fun _ _ => abs_nonneg _)
  have bd (b : Bool) (i : ℕ) (hi : i ∈ I) (j : ℕ) (hj : j ≤ n) : |d b (v i j)| ≤ B :=
    single_le_sum (f:=f) (fun _ _ => abs_nonneg _)
      (show (b,i,j) ∈ S by simp [S,hi,hj])
  obtain ⟨m,hm⟩ := exists_nat_gt ((B+1)/ε)
  have mp : 0 < (m:ℝ) := lt_trans (by positivity) hm
  have high := (div_lt_iff₀ ep).mp hm
  refine ⟨m,by exact_mod_cast mp,?_⟩
  intro b l a hl ha
  have ok (j : ℕ) (hj : j < m) : (j:ℝ)/m ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_one mp).mpr (by exact_mod_cast hj.le)⟩
  obtain ⟨i,hi,j,k,hj,hk,low,top⟩ := cover b ⟨_,ok l hl⟩ ⟨_,ok a ha⟩
  have lo : P b (l/(m:ℝ)) (v i j) * m + ε*m < a := by
    rw [← add_mul]
    exact (lt_div_iff₀ mp).mp low
  have up : (a:ℝ)+ε*m < P b (l/(m:ℝ)) (v i k) * m := by
    have e := (div_lt_iff₀ mp).mp (lt_sub_iff_add_lt.mpr top)
    linarith
  have id (c) : (Q m l b (q i c) : ℝ) = P b (l/(m:ℝ)) (v i c) * m ∧
      (Q m (l+1) b (q i c) : ℝ) = P b (l/(m:ℝ)) (v i c) * m + d b (v i c) :=
    gridIdentity m l mp b (q i c)
  have dj := abs_le.mp (bd b i hi j hj)
  have dk := abs_le.mp (bd b i hi k hk)
  refine ⟨i,hi,j,k,hj,hk,?_,?_,?_,?_⟩
  · exact_mod_cast (show (Q m l b (q i j):ℝ) < a by linarith [(id j).1])
  · exact_mod_cast (show (Q m (l+1) b (q i j):ℝ) < a by linarith [(id j).2])
  · exact_mod_cast (show (a:ℝ)+1 < (Q m l b (q i k):ℝ) by linarith [(id k).1])
  · exact_mod_cast (show (a:ℝ)+1 < (Q m (l+1) b (q i k):ℝ) by linarith [(id k).2])

end

section
open OMA.S_wp_opaque_forest_problem_on_finding_opaque_sets_for_various_planar_shapes
open scoped ENNReal
open Finset

theorem gridCell (m : ℕ) (hm : 0 < m) (x : Set.Icc (0:ℝ) 1) :
    ∃ a : ℕ, a < m ∧ a ≤ x.val*m ∧ x.val*m ≤ (a:ℝ)+1 := by
  have pm : 0 < (m:ℝ) := by exact_mod_cast hm
  rcases lt_or_eq_of_le x.property.2 with l|l
  · have xp : 0 ≤ x.val := x.property.1
    refine ⟨⌊x.val*m⌋₊,?_,Nat.floor_le (by positivity),(Nat.lt_floor_add_one _).le⟩
    exact (Nat.floor_lt (by positivity)).mpr (by nlinarith)
  · refine ⟨m-1,by omega,?_,?_⟩ <;> rw [l,Nat.cast_sub hm, Nat.cast_one] <;> linarith

theorem affineEnds (m l : ℕ) (t a c d : ℝ)
    (lo : (l:ℝ) ≤ t*m) (hi : t*m ≤ (l:ℝ)+1)
    (left : c+d*l < a) (right : c+d*(l+1:ℝ) < a) :
    c+d*(t*m) < a := by
  rcases le_total d 0 with h|h
  · linarith [mul_le_mul_of_nonpos_left lo h]
  · linarith [mul_le_mul_of_nonneg_left hi h]

theorem gridSlice (I : Finset ℕ) (n m : ℕ) (q : ℕ → ℕ → Fin 2 → ℚ) (hm : 0 < m) :
    let P := fun (b : Bool) (t : ℝ) (p : Plane) => (1-t)*p 0 + t*(if b then p 1 else 1-p 1)
    let v := fun (i j : ℕ) => (!₂[(q i j 0:ℝ),(q i j 1:ℝ)] : Plane)
    let Q := fun (m l : ℕ) (b : Bool) (x : Fin 2 → ℚ) =>
      ((m:ℚ)-l) * x 0 + (l:ℚ) * (if b then x 1 else 1 - x 1)
    (∀ (b : Bool) (l a : ℕ), l < m → a < m →
      ∃ i ∈ I, ∃ j k : ℕ, j ≤ n ∧ k ≤ n ∧
        Q m l b (q i j) < a ∧ Q m (l+1) b (q i j) < a ∧
        (a:ℚ)+1 < Q m l b (q i k) ∧ (a:ℚ)+1 < Q m (l+1) b (q i k)) →
    ∀ (b : Bool) (t : Set.Icc (0:ℝ) 1) (a : ℕ), a < m → ∃ i ∈ I, ∃ j k : ℕ, j ≤ n ∧ k ≤ n ∧
        P b t (v i j)*m < a ∧ (a:ℝ)+1 < P b t (v i k)*m := by
  intro P v Q cover b t a ha
  obtain ⟨l,hl,l1,l2⟩ := gridCell m hm t
  obtain ⟨i,hi,j,k,hj,hk,c1,c2,c3,c4⟩ := cover b l a hl ha
  let c (r : ℕ) := (v i r 0) * m
  let d (r : ℕ) := (if b then v i r 1 else 1 - v i r 1) - v i r 0
  have id (r) : (Q m l b (q i r) : ℝ) = c r + d r*l ∧
      (Q m (l+1) b (q i r) : ℝ) = c r + d r*(l+1:ℝ) := by
    cases b <;> constructor <;> simp [Q,c,d,v] <;> ring
  have eq (r) : P b t (v i r)*m = c r + d r*(t.val*m) := by
    unfold c d P; ring
  have lo : c j + d j * (t.val*m) < a := by
    apply affineEnds m l _ _ _ _ l1 l2
    · rw [← (id j).1]; exact_mod_cast c1
    · rw [← (id j).2]; exact_mod_cast c2
  have up : -c k + -d k * (t.val*m) < -((a:ℝ)+1) := by
    apply affineEnds m l _ _ _ _ l1 l2
    · have h : (a:ℝ)+1 < (Q m l b (q i k) : ℝ) := by exact_mod_cast c3
      linarith [(id k).1]
    · have h : (a:ℝ)+1 < (Q m (l+1) b (q i k) : ℝ) := by exact_mod_cast c4
      linarith [(id k).2]
  refine ⟨i,hi,j,k,hj,hk,?_,?_⟩
  · rw [eq]; exact lo
  · rw [eq]; linarith

theorem fromMesh (I : Finset ℕ) (n m : ℕ) (q : ℕ → ℕ → Fin 2 → ℚ) (hm : 0 < m) :
    let P := fun (b : Bool) (t : ℝ) (p : Plane) => (1-t)*p 0 + t*(if b then p 1 else 1-p 1)
    let v := fun (i j : ℕ) => (!₂[(q i j 0:ℝ),(q i j 1:ℝ)] : Plane)
    let Q := fun (m l : ℕ) (b : Bool) (x : Fin 2 → ℚ) =>
      ((m:ℚ)-l) * x 0 + (l:ℚ) * (if b then x 1 else 1 - x 1)
    (∀ (b : Bool) (l a : ℕ), l < m → a < m →
      ∃ i ∈ I, ∃ j k : ℕ, j ≤ n ∧ k ≤ n ∧
        Q m l b (q i j) < a ∧ Q m (l+1) b (q i j) < a ∧
        (a:ℚ)+1 < Q m l b (q i k) ∧ (a:ℚ)+1 < Q m (l+1) b (q i k)) →
    ∀ (b : Bool) (t z : Set.Icc (0:ℝ) 1), ∃ i ∈ I, ∃ j k : ℕ, j ≤ n ∧ k ≤ n ∧
        P b t (v i j) < z ∧ z.val < P b t (v i k) := by
  intro P v Q cover b t z
  have mp : 0 < (m:ℝ) := by exact_mod_cast hm
  obtain ⟨a,ha,a1,a2⟩ := gridCell m hm z
  obtain ⟨i,hi,j,k,hj,hk,l,r⟩ := gridSlice I n m q hm cover b t a ha
  exact ⟨i,hi,j,k,hj,hk,lt_of_mul_lt_mul_right (l.trans_le a1) mp.le,
    lt_of_mul_lt_mul_right (a2.trans_lt r) mp.le⟩

end

section
open OMA.S_wp_opaque_forest_problem_on_finding_opaque_sets_for_various_planar_shapes
open scoped ENNReal
open Finset

theorem travel (x : ℕ → ℝ) (n i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) :
    x j - x i ≤ ∑ t ∈ range n, |x (t+1) - x t| := by
  induction n generalizing i j with
  | zero =>
    rw [show i = 0 by omega,show j = 0 by omega]
    simp
  | succ n ih =>
    rw [sum_range_succ]
    rcases Nat.eq_or_lt_of_le hi with rfl|a
    · rcases Nat.eq_or_lt_of_le hj with rfl|b
      · rw [sub_self]
        positivity
      · have tmp := ih n j le_rfl (by omega)
        linarith [neg_le_abs (x (n+1)-x n)]
    · rcases Nat.eq_or_lt_of_le hj with rfl|b
      · have tmp := ih i n (by omega) le_rfl
        linarith [le_abs_self (x (n+1)-x n)]
      · exact le_add_of_le_of_nonneg (ih i j (by omega) (by omega)) (abs_nonneg _)

/-- Count offset bins, charging even a nonconsecutive set of bins on
one path to the span between its outermost witnesses. -/
theorem bins (I : Finset ℕ) (n m : ℕ) (x : ℕ → ℕ → ℝ) (mp : 0 < m)
    (test : ∀ a : ℕ, a < m → ∃ i ∈ I, ∃ j k : ℕ, j ≤ n ∧ k ≤ n ∧
      x i j * m < a ∧ (a:ℝ)+1 < x i k * m) :
    1 < ∑ i ∈ I, ∑ j ∈ range n, |x i (j+1) - x i j| := by
  classical
  let A (i : ℕ) := (range m).filter fun a : ℕ =>
    ∃ j k : ℕ, j ≤ n ∧ k ≤ n ∧ x i j * m < a ∧ (a:ℝ)+1 < x i k * m
  let w (i : ℕ) := ∑ j ∈ range n, |x i (j+1) - x i j|
  have sub : range m ⊆ I.biUnion A := by
    intro a ha
    obtain ⟨i,hi,c⟩ := test a (mem_range.mp ha)
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨ha,c⟩⟩
  have count : m ≤ ∑ i ∈ I, (A i).card := by
    simpa only [card_range] using (card_le_card sub).trans card_biUnion_le
  have lt (i) (hne : (A i).Nonempty) : ((A i).card:ℝ) < w i * m := by
    let a := (A i).min' hne
    let b := (A i).max' hne
    have left : a ∈ A i := min'_mem _ _
    have right : b ∈ A i := max'_mem _ _
    have ab : a ≤ b := min'_le (A i) _ right
    have inside : A i ⊆ Icc a b :=
      fun c hc => mem_Icc.mpr ⟨min'_le _ _ hc,le_max' _ _ hc⟩
    have sz := card_le_card inside
    rw [Nat.card_Icc] at sz
    obtain ⟨j,_,hj,_,l,_⟩ := (mem_filter.mp left).2
    obtain ⟨_,k,_,hk,_,r⟩ := (mem_filter.mp right).2
    have low : ((A i).card:ℝ) + a ≤ (b:ℝ)+1 := by exact_mod_cast (show (A i).card+a ≤ b+1 by omega)
    have diff : (x i k - x i j) * m ≤ w i * m :=
      mul_le_mul_of_nonneg_right (travel (x i) n j k hj hk) (by positivity)
    linarith
  have weak (i) : ((A i).card:ℝ) ≤ w i * m := by
    rcases (A i).eq_empty_or_nonempty with h|h
    · rw [h,card_empty,Nat.cast_zero]; unfold w; positivity
    · exact (lt i h).le
  obtain ⟨i,hi,h⟩ := mem_biUnion.mp (sub (mem_range.mpr mp))
  have strict := sum_lt_sum (s:=I) (fun i _ => weak i) ⟨i,hi,lt i ⟨0,h⟩⟩
  rw [← sum_mul,← Nat.cast_sum] at strict
  have goal : (m:ℝ) < (∑ i ∈ I, w i)*m := (Nat.cast_le.mpr count).trans_lt strict
  apply lt_of_mul_lt_mul_right _ (Nat.cast_nonneg (α:=ℝ) m)
  rw [one_mul]
  exact goal

end

section
open OMA.S_wp_opaque_forest_problem_on_finding_opaque_sets_for_various_planar_shapes
open scoped ENNReal
open Finset

theorem diagonals (x y : Fin 2 → ℚ) :
    let P := fun (b : Bool) (t : ℝ) (p : Plane) => (1-t)*p 0 + t*(if b then p 1 else 1-p 1)
    let p := fun (q : Fin 2 → ℚ) => (!₂[(q 0:ℝ),(q 1:ℝ)] : Plane)
    |P true (1/2) (p x) - P true (1/2) (p y)| + |P false (1/2) (p x) - P false (1/2) (p y)| =
      ((max |x 0-y 0| |x 1-y 1| : ℚ) : ℝ) := by
  intro P p
  let a := (x 0:ℝ) - y 0
  let b := (x 1:ℝ) - y 1
  have plus : P true (1/2) (p x) - P true (1/2) (p y) = (a+b)/2 := by simp [P,p,a,b]; ring
  have minus : P false (1/2) (p x) - P false (1/2) (p y) = (a-b)/2 := by simp [P,p,a,b]; ring
  rw [plus,minus]
  push_cast
  change |(a+b)/2| + |(a-b)/2| = max |a| |b|
  rcases le_total 0 ((a+b)/2) with hp|hp <;> rcases le_total 0 ((a-b)/2) with hm|hm
  · rw [abs_of_nonneg hp,abs_of_nonneg hm,max_eq_left (abs_le.mpr ⟨by linarith [le_abs_self a],by linarith [le_abs_self a]⟩ : |b| ≤ |a|),abs_of_nonneg (by linarith : 0 ≤ a)]
    ring
  · rw [abs_of_nonneg hp,abs_of_nonpos hm,max_eq_right (abs_le.mpr ⟨by linarith [le_abs_self b],by linarith [le_abs_self b]⟩ : |a| ≤ |b|),abs_of_nonneg (by linarith : 0 ≤ b)]
    ring
  · rw [abs_of_nonpos hp,abs_of_nonneg hm,max_eq_right (abs_le.mpr ⟨by linarith [neg_le_abs b],by linarith [neg_le_abs b]⟩ : |a| ≤ |b|),abs_of_nonpos (by linarith : b ≤ 0)]
    ring
  · rw [abs_of_nonpos hp,abs_of_nonpos hm,max_eq_left (abs_le.mpr ⟨by linarith [neg_le_abs a],by linarith [neg_le_abs a]⟩ : |b| ≤ |a|),abs_of_nonpos (by linarith : a ≤ 0)]
    ring

theorem digitalBound (I : Finset ℕ) (n m : ℕ) (q : ℕ → ℕ → Fin 2 → ℚ) (hm : 0 < m) :
    let Q := fun (m l : ℕ) (b : Bool) (x : Fin 2 → ℚ) =>
      ((m:ℚ)-l) * x 0 + (l:ℚ) * (if b then x 1 else 1 - x 1)
    let G := fun (I : Finset ℕ) (n : ℕ) (q : ℕ → ℕ → Fin 2 → ℚ) =>
      ∑ i ∈ I, ∑ j ∈ range n, max |q i (j+1) 0 - q i j 0| |q i (j+1) 1 - q i j 1|
    (∀ (b : Bool) (l a : ℕ), l < m → a < m →
      ∃ i ∈ I, ∃ j k : ℕ, j ≤ n ∧ k ≤ n ∧
        Q m l b (q i j) < a ∧ Q m (l+1) b (q i j) < a ∧
        (a:ℚ)+1 < Q m l b (q i k) ∧ (a:ℚ)+1 < Q m (l+1) b (q i k)) → 2 < G I n q := by
  intro Q G cover
  let P := fun (b : Bool) (t : ℝ) (p : Plane) => (1-t)*p 0 + t*(if b then p 1 else 1-p 1)
  let v := fun (i j : ℕ) => (!₂[(q i j 0:ℝ),(q i j 1:ℝ)] : Plane)
  let f (b : Bool) (i j : ℕ) := P b (1/2) (v i j)
  have both (b : Bool) : 1 < ∑ i ∈ I, ∑ j ∈ range n, |f b i (j+1) - f b i j| :=
    bins I n m (f b) hm (gridSlice I n m q hm cover b ⟨1/2, by norm_num⟩)
  have g : (G I n q : ℝ) =
      (∑ i ∈ I, ∑ j ∈ range n, |f true i (j+1)-f true i j|) +
      (∑ i ∈ I, ∑ j ∈ range n, |f false i (j+1)-f false i j|) := by
    unfold G
    rw [Rat.cast_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [Rat.cast_sum, ← sum_add_distrib]
    exact sum_congr rfl (fun j _ => (diagonals (q i (j+1)) (q i j)).symm)
  exact_mod_cast (show (2:ℝ) < (G I n q:ℝ) by linarith [both false,both true])

theorem charged (I : Finset ℕ) (n : ℕ) (q : ℕ → ℕ → Fin 2 → ℚ) (d : ℕ → ℕ → ℚ) :
    let G := fun (I : Finset ℕ) (n : ℕ) (q : ℕ → ℕ → Fin 2 → ℚ) =>
      ∑ i ∈ I, ∑ j ∈ range n, max |q i (j+1) 0 - q i j 0| |q i (j+1) 1 - q i j 1|
    let charge := fun (I : Finset ℕ) (n : ℕ) (d : ℕ → ℕ → ℚ) => ∑ i ∈ I, ∑ j ∈ range n, d i j
    (∀ i ∈ I, ∀ j ∈ range n, 0 < d i j ∧
        (q i (j+1) 0 - q i j 0)^2 + (q i (j+1) 1 - q i j 1)^2 < (d i j)^2) → G I n q ≤ charge I n d := by
  intro G charge h
  refine sum_le_sum (fun i hi => sum_le_sum (fun j hj => ?_))
  obtain ⟨dp,l⟩ := h i hi j hj
  apply max_le <;> apply abs_le.mpr <;> constructor <;>
    nlinarith [sq_nonneg (q i (j+1) 0 - q i j 0),sq_nonneg (q i (j+1) 1 - q i j 1)]

end

section
open OMA.S_wp_opaque_forest_problem_on_finding_opaque_sets_for_various_planar_shapes
open scoped ENNReal
open Finset

/-- Every putative improvement, however small, produces rational data
strictly below the same price ceiling. -/
theorem finiteCertificate (C : ℕ → Arc) (L : ℝ) (o : Opaque (⋃ i, Set.range (C i)))
    (budget : totalLength C < ENNReal.ofReal L) :
    let Q := fun (m l : ℕ) (b : Bool) (x : Fin 2 → ℚ) =>
      ((m:ℚ)-l) * x 0 + (l:ℚ) * (if b then x 1 else 1 - x 1)
    let charge := fun (I : Finset ℕ) (n : ℕ) (d : ℕ → ℕ → ℚ) => ∑ i ∈ I, ∑ j ∈ range n, d i j
    let cert := fun (I : Finset ℕ) (n m : ℕ) (q : ℕ → ℕ → Fin 2 → ℚ) (d : ℕ → ℕ → ℚ) =>
      0 < m ∧ (∀ i ∈ I, ∀ j ∈ range n, 0 < d i j ∧
        (q i (j+1) 0 - q i j 0)^2 + (q i (j+1) 1 - q i j 1)^2 < (d i j)^2) ∧
      (∀ (b : Bool) (l a : ℕ), l < m → a < m →
      ∃ i ∈ I, ∃ j k : ℕ, j ≤ n ∧ k ≤ n ∧
        Q m l b (q i j) < a ∧ Q m (l+1) b (q i j) < a ∧
        (a:ℚ)+1 < Q m l b (q i k) ∧ (a:ℚ)+1 < Q m (l+1) b (q i k))
    ∃ (I : Finset ℕ) (n m : ℕ) (q : ℕ → ℕ → Fin 2 → ℚ) (d : ℕ → ℕ → ℚ), cert I n m q d ∧ (charge I n d : ℝ) < L := by
  intro Q charge cert
  obtain ⟨I,n,q,d,ε,ep,lt,steps,cover⟩ := rationalPolygon C L o budget
  obtain ⟨m,hm,test⟩ := mesh I n q ε ep cover
  exact ⟨I,n,m,q,d,⟨hm,steps,test⟩,lt⟩

/-- The diagonal lower bound for all countable barriers. -/
theorem two_le (C : ℕ → Arc) (o : Opaque (⋃ i, Set.range (C i))) :
    ENNReal.ofReal 2 ≤ totalLength C := by
  by_contra! h
  obtain ⟨I,n,m,q,d,⟨hm,steps,test⟩,low⟩ := finiteCertificate C 2 o h
  have high := (digitalBound I n m q hm test).trans_le (charged I n q d steps)
  exact (not_lt_of_ge (le_of_lt (by exact_mod_cast high : (2:ℝ) < ((∑ i ∈ I, ∑ j ∈ range n, d i j : ℚ) : ℝ)))) low

theorem priceBound (c : ℚ) (high : 2 < c) (bound : 48 ≤ (2*c^2-7)^2) :
    Real.sqrt 2 + Real.sqrt 6 / 2 ≤ (c:ℝ) := by
  let L := Real.sqrt 2 + Real.sqrt 6 / 2
  have pos : 0 ≤ L := by unfold L; positivity
  have u := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have v := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)
  have t : 2*L^2-7 = 2*Real.sqrt 2*Real.sqrt 6 := by unfold L; linarith
  have e : (2*L^2-7)^2 = 48 := by rw [t,mul_pow,mul_pow,u,v]; norm_num
  have hc : (2:ℝ) < c := by exact_mod_cast high
  have hb : (48:ℝ) ≤ (2*(c:ℝ)^2-7)^2 := by exact_mod_cast bound
  have cp : 0 ≤ 2*(c:ℝ)^2-7 := by nlinarith
  have lower : 2*L^2-7 ≤ 2*(c:ℝ)^2-7 := le_of_sq_le_sq (e.le.trans hb) cp
  exact le_of_sq_le_sq (by linarith : L^2 ≤ (c:ℝ)^2) (by linarith)

end

open OMA.S_wp_opaque_forest_problem_on_finding_opaque_sets_for_various_planar_shapes
open scoped ENNReal
open Finset

/-- Localization for finite rational certificates only. Moving into the
expanded square may change the mesh, the paths and the number of paths. -/
def H1 : Prop :=
    let Q := fun (m l : ℕ) (b : Bool) (x : Fin 2 → ℚ) =>
      ((m:ℚ)-l) * x 0 + (l:ℚ) * (if b then x 1 else 1 - x 1)
    let charge := fun (I : Finset ℕ) (n : ℕ) (d : ℕ → ℕ → ℚ) => ∑ i ∈ I, ∑ j ∈ range n, d i j
    let cert := fun (I : Finset ℕ) (n m : ℕ) (q : ℕ → ℕ → Fin 2 → ℚ) (d : ℕ → ℕ → ℚ) =>
      0 < m ∧ (∀ i ∈ I, ∀ j ∈ range n, 0 < d i j ∧
        (q i (j+1) 0 - q i j 0)^2 + (q i (j+1) 1 - q i j 1)^2 < (d i j)^2) ∧
      (∀ (b : Bool) (l a : ℕ), l < m → a < m →
      ∃ i ∈ I, ∃ j k : ℕ, j ≤ n ∧ k ≤ n ∧
        Q m l b (q i j) < a ∧ Q m (l+1) b (q i j) < a ∧
        (a:ℚ)+1 < Q m l b (q i k) ∧ (a:ℚ)+1 < Q m (l+1) b (q i k))
    let box := fun (I : Finset ℕ) (n : ℕ) (q : ℕ → ℕ → Fin 2 → ℚ) =>
      ∀ i ∈ I, ∀ j ≤ n, ∀ r, -1 ≤ q i j r ∧ q i j r ≤ 2
    ∀ (I : Finset ℕ) (n m : ℕ) (q : ℕ → ℕ → Fin 2 → ℚ) (d : ℕ → ℕ → ℚ), cert I n m q d →
      ∃ (J : Finset ℕ) (k s : ℕ) (p : ℕ → ℕ → Fin 2 → ℚ) (e : ℕ → ℕ → ℚ),
        cert J k s p e ∧ box J k p ∧ charge J k e ≤ charge I n d

/-- Bounded window inequality in rational arithmetic. The diagonal
estimate is supplied, so the quartic uses only its upper branch. -/
def H2 : Prop :=
    let Q := fun (m l : ℕ) (b : Bool) (x : Fin 2 → ℚ) =>
      ((m:ℚ)-l) * x 0 + (l:ℚ) * (if b then x 1 else 1 - x 1)
    let charge := fun (I : Finset ℕ) (n : ℕ) (d : ℕ → ℕ → ℚ) => ∑ i ∈ I, ∑ j ∈ range n, d i j
    let cert := fun (I : Finset ℕ) (n m : ℕ) (q : ℕ → ℕ → Fin 2 → ℚ) (d : ℕ → ℕ → ℚ) =>
      0 < m ∧ (∀ i ∈ I, ∀ j ∈ range n, 0 < d i j ∧
        (q i (j+1) 0 - q i j 0)^2 + (q i (j+1) 1 - q i j 1)^2 < (d i j)^2) ∧
      (∀ (b : Bool) (l a : ℕ), l < m → a < m →
      ∃ i ∈ I, ∃ j k : ℕ, j ≤ n ∧ k ≤ n ∧
        Q m l b (q i j) < a ∧ Q m (l+1) b (q i j) < a ∧
        (a:ℚ)+1 < Q m l b (q i k) ∧ (a:ℚ)+1 < Q m (l+1) b (q i k))
    let box := fun (I : Finset ℕ) (n : ℕ) (q : ℕ → ℕ → Fin 2 → ℚ) =>
      ∀ i ∈ I, ∀ j ≤ n, ∀ r, -1 ≤ q i j r ∧ q i j r ≤ 2
    let G := fun (I : Finset ℕ) (n : ℕ) (q : ℕ → ℕ → Fin 2 → ℚ) =>
      ∑ i ∈ I, ∑ j ∈ range n, max |q i (j+1) 0 - q i j 0| |q i (j+1) 1 - q i j 1|
    ∀ (I : Finset ℕ) (n m : ℕ) (q : ℕ → ℕ → Fin 2 → ℚ) (d : ℕ → ℕ → ℚ), cert I n m q d →
      box I n q → 2 < G I n q → G I n q ≤ charge I n d →
        48 ≤ (2*(charge I n d)^2-7)^2

theorem allBarriers (h₁ : H1) (h₂ : H2) (C : ℕ → Arc)
    (o : Opaque (⋃ i, Set.range (C i))) :
    ENNReal.ofReal (Real.sqrt 2 + Real.sqrt 6 / 2) ≤ totalLength C := by
  by_contra! h
  obtain ⟨I,n,m,q,d,y,low⟩ := finiteCertificate C _ o h
  obtain ⟨J,k,s,p,e,c,box,le⟩ := h₁ I n m q d y
  have high := digitalBound J k s p c.1 c.2.2
  have upper := charged J k p e c.2.1
  have lower := priceBound _ (high.trans_le upper) (h₂ J k s p e c box high upper)
  exact (not_lt_of_ge (lower.trans (Rat.cast_le.mpr le))) low

theorem main : H1 → H2 → OMA.R_wp_opaque_forest_problem_on_finding_opaque_sets_for_various_planar_shapes_R1.H2 := by
  intro h₁ h₂ C _ _ _ o _ _
  exact allBarriers h₁ h₂ C o

end OMA.R_wp_opaque_forest_problem_on_finding_opaque_sets_for_various_planar_shapes_R1_H2_R3
