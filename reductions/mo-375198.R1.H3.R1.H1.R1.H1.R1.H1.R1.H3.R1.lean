import OMAReductions.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Reduce polygon vertex orbits by collapsing a paired edge with distinct endpoints. -/

open Set Topology
open scoped ContDiff Manifold

namespace OMA.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1

noncomputable section

private abbrev Disk := Metric.closedBall (0 : ℂ) 1
private abbrev Sphere := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private def point (t : ℝ) : Disk := ⟨t.fourierChar, t.fourierChar.2.le⟩

private def PairRel {n : ℕ} (partner : Fin n → Fin n) (u v : Disk) : Prop :=
  ∃ (i : Fin n) (t : Icc (0 : ℝ) 1),
    u = point ((i.val + t.val) / n) ∧
    v = point (((partner i).val + 1 - t.val) / n)

private abbrev Polygon {n : ℕ} (partner : Fin n → Fin n) := Quot (PairRel partner)

private def nextIndex {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩

private def vertexStep {n : ℕ} (hn : 0 < n) (partner : Fin n → Fin n) (i : Fin n) : Fin n :=
  nextIndex hn (partner i)

private def edgeImage {n : ℕ} (partner : Fin n → Fin n) (i : Fin n) : Set (Polygon partner) :=
  Set.range (fun t : Icc (0 : ℝ) 1 => Quot.mk (PairRel partner) (point ((i.val + t.val) / n)))

private def rectangle : Set (ℝ × ℝ) := Icc (-2) 2 ×ˢ Icc (-1) 1

private def core : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ ({0} : Set ℝ)

private def Collapse {X : Type*} (A : Set X) (x y : X) : Prop := x ∈ A ∧ y ∈ A

private def vertex {n : ℕ} (i : Fin n) : Disk := point ((i.val : ℝ) / n)

private def side {n : ℕ} (i : Fin n) (t : ℝ) : Disk := point ((i.val + t) / n)

theorem scaled_point_inj {n : ℕ} (hn : 0 < n) :
    InjOn (fun x : ℝ => point (x / n)) (Ico 0 (n : ℝ)) := by
  have hpos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hp : 0 < 2 * Real.pi := by positivity
  have hm : MapsTo (fun x : ℝ => 2 * Real.pi * (x / n))
      (Ico 0 (n : ℝ)) (Ico 0 (2 * Real.pi)) := by
    intro x hx
    refine ⟨mul_nonneg hp.le (div_nonneg hx.1 hpos.le), ?_⟩
    exact mul_lt_of_lt_one_right hp ((div_lt_one hpos).mpr hx.2)
  intro x hx y hy h
  have he : Circle.exp (2 * Real.pi * (x / n)) =
      Circle.exp (2 * Real.pi * (y / n)) :=
    Subtype.ext (congrArg (fun (z : Disk) => z.val) h)
  have he' := (Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by simp))
    (hm hx) (hm hy) he
  exact (div_left_inj' hpos.ne').mp (mul_left_cancel₀ hp.ne' he')

theorem side_mem {n : ℕ} (i : Fin n) {t : ℝ} (h : t ∈ Ico (0 : ℝ) 1) :
    (i.val : ℝ) + t ∈ Ico 0 (n : ℝ) := by
  have hi : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  exact ⟨by linarith [h.1, Nat.cast_nonneg (α := ℝ) i.val], by linarith [h.2]⟩

theorem side_inj {n : ℕ} (hn : 0 < n) {i j : Fin n} {s t : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1)
    (h : side i s = side j t) : i = j ∧ s = t := by
  have he := scaled_point_inj hn (side_mem i hs) (side_mem j ht) h
  have hi : i.val = j.val := by
    rcases lt_trichotomy i.val j.val with hl | heq | hr
    · have hc : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hl
      linarith [hs.2, ht.1]
    · exact heq
    · have hc : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast hr
      linarith [ht.2, hs.1]
  exact ⟨Fin.ext hi, by rw [hi] at he; linarith⟩

theorem side_zero {n : ℕ} (i : Fin n) : side i 0 = vertex i := by simp [side, vertex]

theorem side_one {n : ℕ} (hn : 0 < n) (i : Fin n) : side i 1 = vertex (nextIndex hn i) := by
  have hi : i.val + 1 ≤ n := i.isLt
  rcases lt_or_eq_of_le hi with h | h
  · simp [side, vertex, nextIndex, Nat.mod_eq_of_lt h]
  · have hc : (i.val : ℝ) + 1 = n := by exact_mod_cast h
    have hpos : 0 < (n : ℝ) := by exact_mod_cast hn
    simp only [side, hc, div_self hpos.ne', vertex, nextIndex, h, Nat.mod_self, Nat.cast_zero, zero_div]
    apply Subtype.ext
    change (Real.fourierChar 1 : ℂ) = (Real.fourierChar 0 : ℂ)
    simp [Real.fourierChar_apply']

theorem vertex_inj {n : ℕ} (hn : 0 < n) : Function.Injective (@vertex n) := by
  intro i j h
  rw [← side_zero i, ← side_zero j] at h
  exact (side_inj hn (by norm_num) (by norm_num) h).1

theorem is_vertex_iff_endpoint {n : ℕ} (hn : 0 < n) {i : Fin n} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : side i t ∈ range (@vertex n) ↔ t = 0 ∨ t = 1 := by
  constructor
  · rintro ⟨j,hj⟩
    by_cases he : t = 1
    · exact Or.inr he
    · rw [← side_zero] at hj
      exact Or.inl (side_inj hn (by norm_num) ⟨ht.1, lt_of_le_of_ne ht.2 he⟩ hj).2.symm
  · rintro (rfl | rfl)
    · exact ⟨i,(side_zero i).symm⟩
    · exact ⟨nextIndex hn i,(side_one hn i).symm⟩

theorem pair_iff {n : ℕ} (p : Fin n → Fin n) (u v : Disk) :
    PairRel p u v ↔ ∃ (i : Fin n) (t : ℝ), t ∈ Icc (0 : ℝ) 1 ∧
      u = side i t ∧ v = side (p i) (1-t) := by
  constructor
  · rintro ⟨i,t,rfl,rfl⟩
    refine ⟨i,t,t.2,rfl,?_⟩
    unfold side
    congr 2
    ring
  · rintro ⟨i,t,ht,rfl,rfl⟩
    refine ⟨i,⟨t,ht⟩,rfl,?_⟩
    unfold side
    congr 2
    ring

theorem pair_symm {n : ℕ} (p : Fin n → Fin n) (hp : Function.Involutive p) :
    ∀ ⦃u v⦄, PairRel p u v → PairRel p v u := by
  intro u v h
  obtain ⟨i,t,ht,rfl,rfl⟩ := (pair_iff p u v).mp h
  apply (pair_iff p _ _).mpr
  refine ⟨p i,1-t,⟨by linarith [ht.2], by linarith [ht.1]⟩,rfl,?_⟩
  rw [hp, show 1 - (1 - t) = t by ring]

theorem pair_vertices {n : ℕ} (hn : 0 < n) (p : Fin n → Fin n) {u v : Disk}
    (h : PairRel p u v) : u ∈ range (@vertex n) ↔ v ∈ range (@vertex n) := by
  obtain ⟨i,t,ht,rfl,rfl⟩ := (pair_iff p u v).mp h
  rw [is_vertex_iff_endpoint hn ht,
    is_vertex_iff_endpoint hn (show 1-t ∈ Icc (0 : ℝ) 1 from
      ⟨by linarith [ht.2], by linarith [ht.1]⟩)]
  constructor <;> rintro (h | h)
  · right; linarith
  · left; linarith
  · right; linarith
  · left; linarith

theorem pair_unique {n : ℕ} (hn : 0 < n) (p : Fin n → Fin n) {u v w : Disk}
    (hu : u ∉ range (@vertex n)) (h : PairRel p u v) (h' : PairRel p u w) : v = w := by
  obtain ⟨i,t,ht,hit,rfl⟩ := (pair_iff p u v).mp h
  obtain ⟨j,s,hs,hjs,rfl⟩ := (pair_iff p u w).mp h'
  have hlt : t < 1 := lt_of_le_of_ne ht.2 (fun ht' => hu
    (hit ▸ (is_vertex_iff_endpoint hn ht).mpr (Or.inr ht')))
  have hls : s < 1 := lt_of_le_of_ne hs.2 (fun hs' => hu
    (hjs ▸ (is_vertex_iff_endpoint hn hs).mpr (Or.inr hs')))
  obtain ⟨rfl,rfl⟩ := side_inj hn ⟨ht.1,hlt⟩ ⟨hs.1,hls⟩ (hit.symm.trans hjs)
  rfl

theorem quotient_t2 {D : Type*} [TopologicalSpace D] [CompactSpace D] [NormalSpace D]
    (r : D → D → Prop) (hc : IsClosed {xy : D × D | Quot.mk r xy.1 = Quot.mk r xy.2}) :
    T2Space (Quot r) := by
  let f : D → Quot r := Quot.mk r
  have hq : IsQuotientMap f := isQuotientMap_quot_mk
  have hclosed : IsClosedMap f := by
    intro U hU
    rw [← hq.isCoinducing.isClosed_preimage]
    have hproj : f ⁻¹' (f '' U) =
        Prod.fst '' ({xy : D × D | f xy.1 = f xy.2} ∩ Prod.snd ⁻¹' U) := by
      ext x
      simp only [mem_preimage, mem_image, mem_inter_iff, mem_ofPred_eq, Prod.exists]
      exact ⟨fun ⟨u,hu,hux⟩ => ⟨x,u,⟨hux.symm,hu⟩,rfl⟩,
        fun ⟨a,b,⟨hab,hb⟩,ha⟩ => ⟨b,hb,ha ▸ hab.symm⟩⟩
    rw [hproj]
    exact isClosedMap_fst_of_compactSpace _ (hc.inter (hU.preimage continuous_snd))
  refine ⟨?_⟩
  intro q s hne
  obtain ⟨x,rfl⟩ := hq.surjective q
  obtain ⟨y,rfl⟩ := hq.surjective s
  let A : Set D := f ⁻¹' {f x}
  let B : Set D := f ⁻¹' {f y}
  have hA : IsClosed A := hc.preimage (continuous_id.prodMk continuous_const)
  have hB : IsClosed B := hc.preimage (continuous_id.prodMk continuous_const)
  have hd : Disjoint A B := by
    refine Set.disjoint_left.mpr ?_
    intro z hzA hzB
    exact hne ((show f z = f x from hzA).symm.trans (show f z = f y from hzB))
  obtain ⟨U,V,hU,hV,hAU,hBV,hUV⟩ := normal_separation hA hB hd
  refine ⟨(f '' Uᶜ)ᶜ,(f '' Vᶜ)ᶜ,(hclosed _ hU.isClosed_compl).isOpen_compl,
    (hclosed _ hV.isClosed_compl).isOpen_compl, ?_, ?_, ?_⟩
  · rintro ⟨z,hz,h⟩
    exact hz (hAU (show z ∈ A from h))
  · rintro ⟨z,hz,h⟩
    exact hz (hBV (show z ∈ B from h))
  · refine Set.disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨a,rfl⟩ := hq.surjective z
    have ha : a ∈ U := by
      by_contra h
      exact hz ⟨a,h,rfl⟩
    have hb : a ∈ V := by
      by_contra h
      exact hz' ⟨a,h,rfl⟩
    exact Set.disjoint_left.mp hUV ha hb

private abbrev VertexPairs {n : ℕ} (p : Fin n → Fin n) :=
  {ij : Fin n × Fin n // Quot.mk (PairRel p) (vertex ij.1) =
    Quot.mk (PairRel p) (vertex ij.2)}

private def Related {n : ℕ} (p : Fin n → Fin n) (u v : Disk) : Prop :=
  u = v ∨ PairRel p u v ∨
    ∃ ij : VertexPairs p, vertex ij.val.1 = u ∧ vertex ij.val.2 = v

private theorem related_sound {n : ℕ} (p : Fin n → Fin n) {u v : Disk}
    (h : Related p u v) : Quot.mk (PairRel p) u = Quot.mk (PairRel p) v := by
  rcases h with rfl | h | ⟨ij,rfl,rfl⟩
  · rfl
  · exact Quot.sound h
  · exact ij.property

private theorem related_symm {n : ℕ} (p : Fin n → Fin n) (hp : Function.Involutive p)
    {u v : Disk} (h : Related p u v) : Related p v u := by
  rcases h with rfl | h | ⟨ij,hu,hv⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (pair_symm p hp h))
  · exact Or.inr (Or.inr ⟨⟨(ij.val.2,ij.val.1),ij.property.symm⟩,hv,hu⟩)

private theorem related_vertex {n : ℕ} (hn : 0 < n) (p : Fin n → Fin n)
    {u v : Disk} (h : Related p u v) (hu : u ∈ range (@vertex n)) :
    v ∈ range (@vertex n) := by
  rcases h with rfl | h | ⟨ij,_,hv⟩
  · exact hu
  · exact (pair_vertices hn p h).mp hu
  · exact ⟨ij.val.2,hv⟩

private theorem related_trans {n : ℕ} (hn : 0 < n) (p : Fin n → Fin n)
    (hp : Function.Involutive p) {u v w : Disk} (huv : Related p u v)
    (hvw : Related p v w) : Related p u w := by
  by_cases hv : v ∈ range (@vertex n)
  · obtain ⟨i,hi⟩ := related_vertex hn p (related_symm p hp huv) hv
    obtain ⟨j,hj⟩ := related_vertex hn p hvw hv
    have h := (related_sound p huv).trans (related_sound p hvw)
    rw [← hi, ← hj] at h
    exact Or.inr (Or.inr ⟨⟨(i,j),h⟩,hi,hj⟩)
  · rcases huv with rfl | huv | ⟨ij,_,hj⟩
    · exact hvw
    · rcases hvw with rfl | hvw | ⟨ij,hi,_⟩
      · exact Or.inr (Or.inl huv)
      · exact Or.inl (pair_unique hn p hv (pair_symm p hp huv) hvw)
      · exact (hv ⟨ij.val.1,hi⟩).elim
    · exact (hv ⟨ij.val.2,hj⟩).elim

private theorem related_exact {n : ℕ} (hn : 0 < n) (p : Fin n → Fin n)
    (hp : Function.Involutive p) {u v : Disk}
    (h : Quot.mk (PairRel p) u = Quot.mk (PairRel p) v) : Related p u v := by
  have hr := Quot.eqvGen_exact h
  clear h
  induction hr with
  | rel _ _ hr => exact Or.inr (Or.inl hr)
  | refl => exact Or.inl rfl
  | symm _ _ _ ih => exact related_symm p hp ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact related_trans hn p hp ih₁ ih₂

theorem polygon_t2 {n : ℕ} (hn : 0 < n) (p : Fin n → Fin n)
    (hp : Function.Involutive p) : T2Space (Polygon p) := by
  apply quotient_t2
  let edgePairs (i : Fin n) (t : Icc (0 : ℝ) 1) :=
    (side i t.val,side (p i) (1 - t.val))
  let vertexPairs (ij : VertexPairs p) := (vertex ij.val.1,vertex ij.val.2)
  have hc : IsClosed (⋃ i, range (edgePairs i)) := by
    apply isClosed_iUnion_of_finite
    intro i
    have hcont : Continuous (edgePairs i) := by
      apply Continuous.prodMk
      all_goals
        apply Continuous.subtype_mk
        exact continuous_subtype_val.comp (Real.continuous_fourierChar.comp (by fun_prop))
    exact (isCompact_range hcont).isClosed
  have hv : IsClosed (range vertexPairs) := (Set.finite_range _).isClosed
  have he : {xy : Disk × Disk | Quot.mk (PairRel p) xy.1 = Quot.mk (PairRel p) xy.2} =
      diagonal Disk ∪ (⋃ i, range (edgePairs i)) ∪ range vertexPairs := by
    ext ⟨u,v⟩
    simp only [mem_ofPred_eq, mem_union, mem_diagonal_iff, mem_iUnion, mem_range]
    constructor
    · intro h
      rcases related_exact hn p hp h with h | h | ⟨ij,hi,hj⟩
      · exact Or.inl (Or.inl h)
      · obtain ⟨i,t,ht,hu,hv⟩ := (pair_iff p u v).mp h
        exact Or.inl (Or.inr ⟨i,⟨t,ht⟩,Prod.ext hu.symm hv.symm⟩)
      · exact Or.inr ⟨ij,Prod.ext hi hj⟩
    · rintro ((h | ⟨i,t,ht⟩) | ⟨ij,h⟩)
      · rw [h]
      · exact Quot.sound ((pair_iff p u v).mpr
          ⟨i,t,t.2,(congrArg Prod.fst ht).symm,(congrArg Prod.snd ht).symm⟩)
      · exact related_sound p (Or.inr (Or.inr ⟨ij,congrArg Prod.fst h,congrArg Prod.snd h⟩))
  rw [he]
  exact (isClosed_diagonal.union hc).union hv

theorem next_iterate {n : ℕ} (hn : 0 < n) (i : Fin n) (k : ℕ) :
    ((nextIndex hn)^[k] i).val = (i.val + k) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change ((((nextIndex hn)^[k] i).val + 1) % n) = _
    rw [ih, Nat.mod_add_mod]
    congr 1

theorem next_inj {n : ℕ} (hn : 0 < n) : Function.Injective (nextIndex hn) := by
  have hleft (x : Fin n) : (nextIndex hn)^[n - 1] (nextIndex hn x) = x := by
    rw [← Function.iterate_succ_apply, show (n - 1).succ = n by omega]
    apply Fin.ext
    rw [next_iterate, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
  exact Function.LeftInverse.injective hleft

theorem reverse_vertex_step {n : ℕ} (hn : 0 < n) (p : Fin n → Fin n)
    (hp : Function.Involutive p) (j : Fin n) :
    ∃ k, (vertexStep hn p)^[k] (vertexStep hn p j) = j := by
  have hi : Function.Injective (vertexStep hn p) := (next_inj hn).comp hp.injective
  have he := Function.injective_iff_iterate_factorial_card_eq_id.mp hi
  have hpos : 0 < (Fintype.card (Fin n)).factorial := Nat.factorial_pos _
  refine ⟨(Fintype.card (Fin n)).factorial - 1, ?_⟩
  rw [← Function.iterate_succ_apply,
    show ((Fintype.card (Fin n)).factorial - 1).succ = (Fintype.card (Fin n)).factorial by omega,
    he]
  rfl

theorem step_reach {n : ℕ} (hn : 0 < n) (p : Fin n → Fin n)
    (hp : Function.Involutive p) {i : Fin n} {v : Disk}
    (h : PairRel p (vertex i) v) :
    ∃ j k, vertex j = v ∧ (vertexStep hn p)^[k] i = j := by
  obtain ⟨a,t,ht,ha,rfl⟩ := (pair_iff p _ _).mp h
  have ht' : side a t ∈ range (@vertex n) := ⟨i,ha⟩
  rcases (is_vertex_iff_endpoint hn ht).mp ht' with rfl | rfl
  · rw [side_zero] at ha
    have hi := vertex_inj hn ha
    subst a
    exact ⟨vertexStep hn p i,1,by simpa only [sub_zero, vertexStep] using (side_one hn (p i)).symm, rfl⟩
  · rw [side_one hn] at ha
    have hi : i = nextIndex hn a := vertex_inj hn ha
    subst i
    have he : vertexStep hn p (p a) = nextIndex hn a := by rw [vertexStep, hp a]
    obtain ⟨k,hk⟩ := reverse_vertex_step hn p hp (p a)
    exact ⟨p a,k,by rw [sub_self,side_zero], by rw [← he]; exact hk⟩

theorem vertex_eq_implies_reach {n : ℕ} (hn : 0 < n) (p : Fin n → Fin n)
    (hp : Function.Involutive p) (i j : Fin n)
    (h : Quot.mk (PairRel p) (vertex i) = Quot.mk (PairRel p) (vertex j)) :
    ∃ k, (vertexStep hn p)^[k] i = j := by
  have : Std.Symm (PairRel p) := ⟨pair_symm p hp⟩
  have hh := Quot.eqvGen_exact h
  rw [Relation.EqvGen.eqvGen_eq_reflTransGen] at hh
  have transport {v : Disk} (hpath : Relation.ReflTransGen (PairRel p) (vertex i) v) :
      ∃ a k, vertex a = v ∧ (vertexStep hn p)^[k] i = a := by
    induction hpath with
    | refl => exact ⟨i,0,rfl,rfl⟩
    | tail _ hr ih =>
      obtain ⟨a,k,ha,hk⟩ := ih
      rw [← ha] at hr
      obtain ⟨b,l,hb,hl⟩ := step_reach hn p hp hr
      exact ⟨b,l+k,hb,by rw [Function.iterate_add_apply,hk,hl]⟩
  obtain ⟨a,k,ha,hk⟩ := transport hh
  exact ⟨k,hk.trans (vertex_inj hn ha)⟩

private def edgeParam {n : ℕ} (p : Fin n → Fin n) (i : Fin n) (t : Icc (0 : ℝ) 1) :
    Polygon p := Quot.mk (PairRel p) (side i t.val)

theorem edgeParam_cont {n : ℕ} (p : Fin n → Fin n) (i : Fin n) :
    Continuous (edgeParam p i) := by
  apply continuous_quot_mk.comp
  apply Continuous.subtype_mk
  exact continuous_subtype_val.comp (Real.continuous_fourierChar.comp (by
    fun_prop : Continuous (fun t : Icc (0 : ℝ) 1 => (i.val + t.val) / n)))

theorem edgeParam_inj {n : ℕ} (hn : 0 < n) (p : Fin n → Fin n)
    (hp : Function.Involutive p) (i : Fin n) (hi : p i ≠ i)
    (hd : ¬ ∃ k, (vertexStep hn p)^[k] i = nextIndex hn i) :
    Function.Injective (edgeParam p i) := by
  intro s t h
  have hforbid : Quot.mk (PairRel p) (vertex i) ≠
      Quot.mk (PairRel p) (vertex (nextIndex hn i)) :=
    fun hq => hd (vertex_eq_implies_reach hn p hp _ _ hq)
  have hleft (s' t' : Icc (0 : ℝ) 1) (hs' : s'.val ∈ Ioo (0 : ℝ) 1)
      (heq : edgeParam p i s' = edgeParam p i t') : s' = t' := by
    have hs : side i s'.val ∉ range (@vertex n) := by
      rw [is_vertex_iff_endpoint hn s'.2]
      exact fun h => h.elim hs'.1.ne' hs'.2.ne
    have hr := related_exact hn p hp heq
    have ht : side i t'.val ∉ range (@vertex n) :=
      fun h => hs (related_vertex hn p (related_symm p hp hr) h)
    have ht' : t'.val < 1 := lt_of_le_of_ne t'.2.2
      (fun he => ht ((is_vertex_iff_endpoint hn t'.2).mpr (Or.inr he)))
    rcases hr with he | he | ⟨ij,hi',_⟩
    · exact Subtype.ext (side_inj hn ⟨s'.2.1,hs'.2⟩ ⟨t'.2.1,ht'⟩ he).2
    · have hm : PairRel p (side i s'.val) (side (p i) (1 - s'.val)) :=
        (pair_iff p _ _).mpr ⟨i,s'.val,s'.2,rfl,rfl⟩
      have he' := pair_unique hn p hs hm he
      have hj := (side_inj hn
        ⟨by linarith [hs'.2], by linarith [hs'.1]⟩ ⟨t'.2.1,ht'⟩ he').1
      exact (hi hj).elim
    · exact (hs ⟨ij.val.1,hi'⟩).elim
  by_cases hs : s.val ∈ Ioo (0 : ℝ) 1
  · exact hleft s t hs h
  by_cases ht : t.val ∈ Ioo (0 : ℝ) 1
  · exact (hleft t s ht h.symm).symm
  have hend (u : Icc (0 : ℝ) 1) (hu : u.val ∉ Ioo (0 : ℝ) 1) : u.val = 0 ∨ u.val = 1 := by
    have hb := u.2
    simp only [mem_Ioo, not_and_or, not_lt] at hu
    exact hu.elim (fun he => Or.inl (le_antisymm he hb.1)) (fun he => Or.inr (le_antisymm hb.2 he))
  change Quot.mk (PairRel p) (side i s.val) = Quot.mk (PairRel p) (side i t.val) at h
  rcases hend s hs with h0 | h1 <;> rcases hend t ht with h0' | h1'
  · exact Subtype.ext (h0.trans h0'.symm)
  · rw [h0,h1',side_zero,side_one hn] at h
    exact (hforbid h).elim
  · rw [h1,h0',side_one hn,side_zero] at h
    exact (hforbid h.symm).elim
  · exact Subtype.ext (h1.trans h1'.symm)

theorem edge_isEmbedding {n : ℕ} (hn : 0 < n) (p : Fin n → Fin n)
    (hp : Function.Involutive p) (i : Fin n) (hi : p i ≠ i)
    (hd : ¬ ∃ k, (vertexStep hn p)^[k] i = nextIndex hn i) :
    IsEmbedding (edgeParam p i) := by
  have := polygon_t2 hn p hp
  exact ((edgeParam_cont p i).isClosedEmbedding (edgeParam_inj hn p hp i hi hd)).isEmbedding


/-- The paired sides of the bigon identify the two semicircles by reflection. -/
def H1 : Prop :=
  ∀ partner : Fin 2 → Fin 2, (∀ i, partner i ≠ i) →
    Nonempty (Polygon partner ≃ₜ Sphere)

/-- An embedded paired edge has a planar chart containing the whole edge. -/
def H2 : Prop :=
  ∀ (n : ℕ), 2 < n → ∀ (partner : Fin n → Fin n),
    Function.Involutive partner → (∀ i, partner i ≠ i) →
    ∀ i, IsEmbedding (edgeParam partner i) →
      ∃ e : OpenPartialHomeomorph (Polygon partner) (ℝ × ℝ),
        rectangle ⊆ e.target ∧ edgeImage partner i = e.symm '' core

/-- Collapsing a straight arc in a planar chart preserves the homeomorphism type. -/
def H3 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (e : OpenPartialHomeomorph X (ℝ × ℝ)),
    rectangle ⊆ e.target → Nonempty (Quot (Collapse (e.symm '' core)) ≃ₜ X)

private def collapsedPoint {n : ℕ} (p : Fin n → Fin n) (i : Fin n) (u : Disk) :
    Quot (Collapse (edgeImage p i)) :=
  Quot.mk _ (Quot.mk (PairRel p) u)

/-- Deleting the paired sides is realized by a continuous map of disks.
The map collapses the two deleted sides and rescales the surviving sides. -/
def H4 : Prop :=
  ∀ (n : ℕ), 2 < n → ∀ (p : Fin n → Fin n),
    Function.Involutive p → (∀ i, p i ≠ i) →
    ∀ i, IsEmbedding (edgeParam p i) →
      ∃ (m : ℕ) (_ : 0 < m) (_ : m < n) (short : Fin m → Fin m) (F : Disk → Disk),
        Function.Involutive short ∧ (∀ j, short j ≠ j) ∧
        Continuous F ∧ Function.Surjective F ∧
        (∀ u v, PairRel p u v →
          Quot.mk (PairRel short) (F u) = Quot.mk (PairRel short) (F v)) ∧
        (∀ s t : Icc (0 : ℝ) 1,
          Quot.mk (PairRel short) (F (side i s.val)) =
            Quot.mk (PairRel short) (F (side i t.val))) ∧
        (∀ u v, F u = F v → collapsedPoint p i u = collapsedPoint p i v) ∧
        (∀ a b, PairRel short a b →
          ∃ u v, F u = a ∧ F v = b ∧ collapsedPoint p i u = collapsedPoint p i v)

end

noncomputable section

private theorem homeomorph_of_disk_map {n m : ℕ}
    (hm : 0 < m) (p : Fin n → Fin n) (i : Fin n) (short : Fin m → Fin m)
    (hshort : Function.Involutive short) (F : Disk → Disk)
    (hc : Continuous F) (hs : Function.Surjective F)
    (hpair : ∀ u v, PairRel p u v →
      Quot.mk (PairRel short) (F u) = Quot.mk (PairRel short) (F v))
    (harc : ∀ s t : Icc (0 : ℝ) 1,
      Quot.mk (PairRel short) (F (side i s.val)) =
        Quot.mk (PairRel short) (F (side i t.val)))
    (hfiber : ∀ u v, F u = F v → collapsedPoint p i u = collapsedPoint p i v)
    (hlift : ∀ a b, PairRel short a b →
      ∃ u v, F u = a ∧ F v = b ∧ collapsedPoint p i u = collapsedPoint p i v) :
    Nonempty (Quot (Collapse (edgeImage p i)) ≃ₜ Polygon short) := by
  let g : Polygon p → Polygon short := Quot.lift (fun u => Quot.mk (PairRel short) (F u)) hpair
  have hg : Continuous g := continuous_quot_lift _ (continuous_quot_mk.comp hc)
  have hcollapse : ∀ u v, Collapse (edgeImage p i) u v → g u = g v := by
    rintro _ _ ⟨⟨s,rfl⟩,⟨t,rfl⟩⟩
    exact harc s t
  let G : Quot (Collapse (edgeImage p i)) → Polygon short := Quot.lift g hcollapse
  have hGi : Function.Injective G := by
    have ha {a b : Disk} (h : Relation.EqvGen (PairRel short) a b) :
        ∀ u v, F u = a → F v = b → collapsedPoint p i u = collapsedPoint p i v := by
      induction h with
      | rel _ _ h =>
        intro u v hu hv
        obtain ⟨u',v',hu',hv',h'⟩ := hlift _ _ h
        exact (hfiber u u' (hu.trans hu'.symm)).trans
          (h'.trans (hfiber v' v (hv'.trans hv.symm)))
      | refl => exact fun u v hu hv => hfiber u v (hu.trans hv.symm)
      | symm _ _ _ ih => exact fun u v hu hv => (ih v u hv hu).symm
      | trans _ b _ _ _ ihu ihv =>
        intro u v hu hv
        obtain ⟨w,hw⟩ := hs b
        exact (ihu u w hu hw).trans (ihv w v hw hv)
    intro U V hUV
    obtain ⟨u,rfl⟩ := Quot.exists_rep U
    obtain ⟨v,rfl⟩ := Quot.exists_rep V
    obtain ⟨x,rfl⟩ := Quot.exists_rep u
    obtain ⟨y,rfl⟩ := Quot.exists_rep v
    exact ha (Quot.eqvGen_exact hUV) x y rfl rfl
  have hGs : Function.Surjective G := by
    intro V
    obtain ⟨v,rfl⟩ := Quot.exists_rep V
    obtain ⟨u,hu⟩ := hs v
    exact ⟨collapsedPoint p i u, by change Quot.mk (PairRel short) (F u) = _; rw [hu]⟩
  have := polygon_t2 hm short hshort
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective G ⟨hGi,hGs⟩)
    (continuous_quot_lift hcollapse hg)⟩

private theorem reach_of_adjacent {n : ℕ} (hn : 0 < n) (p : Fin n → Fin n)
    (h : ∀ i, ∃ k, (vertexStep hn p)^[k] i = nextIndex hn i) :
    ∀ i j, ∃ k, (vertexStep hn p)^[k] i = j := by
  intro i j
  have hiter (k : ℕ) : ∃ l, (vertexStep hn p)^[l] i = (nextIndex hn)^[k] i := by
    induction k with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨l, hl⟩ := ih
      obtain ⟨m, hm⟩ := h ((nextIndex hn)^[k] i)
      exact ⟨m + l, by rw [Function.iterate_add_apply, hl, hm, Function.iterate_succ_apply']⟩
  obtain ⟨l, hl⟩ := hiter (n + j.val - i.val)
  refine ⟨l, hl.trans (Fin.ext ?_)⟩
  rw [next_iterate]
  have he : i.val + (n + j.val - i.val) = j.val + n := by omega
  rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]

private def Result {n : ℕ} (partner : Fin n → Fin n) : Prop :=
  Nonempty (Polygon partner ≃ₜ Sphere) ∨
    ∃ (m : ℕ) (hm : 0 < m) (short : Fin m → Fin m),
      Function.Involutive short ∧ (∀ i, short i ≠ i) ∧
      (∀ i j, ∃ k, (vertexStep hm short)^[k] i = j) ∧
      Nonempty (Polygon partner ≃ₜ Polygon short)

private theorem reduce (hs : H1) (hc : H2) (ha : H3) (hp : H4) (n : ℕ) :
    ∀ (_hn : 0 < n) (partner : Fin n → Fin n),
      Function.Involutive partner → (∀ i, partner i ≠ i) → Result partner := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn partner hinv hfixed
    by_cases h : n ≤ 2
    · interval_cases n
      · exact (hfixed 0 (Subsingleton.elim _ _)).elim
      · exact Or.inl (hs partner hfixed)
    · have hn2 : 2 < n := by omega
      by_cases hnear : ∀ i, ∃ k, (vertexStep hn partner)^[k] i = nextIndex hn i
      · exact Or.inr ⟨n, hn, partner, hinv, hfixed, reach_of_adjacent hn partner hnear,
          ⟨Homeomorph.refl _⟩⟩
      · push Not at hnear
        obtain ⟨i, hi⟩ := hnear
        have hno : ¬ ∃ k, (vertexStep hn partner)^[k] i = nextIndex hn i :=
          fun ⟨k, hk⟩ => hi k hk
        have := polygon_t2 hn partner hinv
        have hem := edge_isEmbedding hn partner hinv i (hfixed i) hno
        obtain ⟨e, hrect, hedge⟩ := hc n hn2 partner hinv hfixed i hem
        obtain ⟨esh⟩ := ha (Polygon partner) e hrect
        rw [← hedge] at esh
        obtain ⟨m, hm, hmn, short, F, hsinv, hsfixed, hcont, hsurj, hpair, harc, hfiber, hlift⟩ :=
          hp n hn2 partner hinv hfixed i hem
        obtain ⟨eshort⟩ := homeomorph_of_disk_map hm partner i short hsinv F
          hcont hsurj hpair harc hfiber hlift
        let eqv : Polygon partner ≃ₜ Polygon short := esh.symm.trans eshort
        rcases ih m hmn hm short hsinv hsfixed with ⟨⟨e'⟩⟩ | ⟨k, hk, p, hi, hf, ho, ⟨e'⟩⟩
        · exact Or.inl ⟨eqv.trans e'⟩
        · exact Or.inr ⟨k, hk, p, hi, hf, ho, ⟨eqv.trans e'⟩⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro hs hc ha hp n hn partner hinv hfixed
  exact reduce hs hc ha hp n hn partner hinv hfixed


end

end OMA.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
