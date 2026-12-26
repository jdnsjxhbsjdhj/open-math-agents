import OMAStatements.S_arxiv_2604_01061

/-!
# Two skew pencils disprove the proposed chamber boundary bound

Source problem: Tilen Marc, Edge-Isoperimetric Inequalities in Chamber Graphs
of Hyperplane Arrangements, arXiv:2604.01061, Conjecture 1.
Credit: @asieke.

Start in dimension three with m planes of each kind
  y = a x,     1 ≤ a < 2,
  z = b (x - 1),     4 ≤ b < 5.
Four more planes encode the bent separator 100 x - 50 + |y| - |z| = 0.
Use their signs to select a side, even after perturbing the arrangement.

We perturb to general position without introducing new weak joint sign patterns
in the closed upper hemisphere of homogeneous coordinates. This step controls
boundary facets arbitrarily far from the origin as well as those near the axes.
Every triple with two planes of the first kind has its vertex on the negative
side, and the analogous triples of the second kind lie on the positive side.
The full cubes around these vertices and an elementary strong shattering bound
give at least C(m,3) + m C(m,2) chambers on each side.

On a boundary edge each pencil has monotone signs. If both pencils have mixed
signs then the wall signs are forced at each end. These edges are encoded by
two integers in [0,m]. In all other cases one pencil is constant, so storing
even all the wall signs costs only a linear term. At m = 10000 this gives a
strict violation for the smaller side. The argument concerns arbitrary chamber
sets and leaves the convex case intact.
-/

/-! ## Closed incidence in homogeneous coordinates -/

namespace SkewPencils

open OMA.S_arxiv_2604_01061
open Filter Topology

abbrev Space := Fin 3 → ℝ
abbrev HomSpace := Fin 4 → ℝ
abbrev Data (n : ℕ) := (Fin n → Space) × (Fin n → ℝ)
abbrev Word (n : ℕ) := Fin n → Bool

variable {n : ℕ}

noncomputable def hom (L : Data n) (i : Fin n) (q : HomSpace) : ℝ :=
  L.1 i 0 * q 0 + L.1 i 1 * q 1 + L.1 i 2 * q 2 - L.2 i * q 3

def Weak (b : Bool) (v : ℝ) : Prop := if b then 0 ≤ v else v ≤ 0
def Strong (b : Bool) (v : ℝ) : Prop := if b then 0 < v else v < 0

theorem Strong.weak {b : Bool} {v : ℝ} (h : Strong b v) : Weak b v := by
  cases b <;> simp_all [Weak, Strong] <;> exact h.le

theorem weak_agree {b c : Bool} {v : ℝ} (hb : Weak b v) (hc : Weak c v)
    (hne : b ≠ c) : v = 0 := by
  cases b <;> cases c <;> simp_all [Weak] <;> linarith

/-- A possible common point in the closed upper hemisphere. -/
def Meet (L : Data n) (s t : Word n) : Prop :=
  ∃ q : HomSpace, q ≠ 0 ∧ 0 ≤ q 3 ∧
    ∀ i, Weak (s i) (hom L i q) ∧ Weak (t i) (hom L i q)

theorem normalized (L : Data n) (s t : Word n) :
    Meet L s t ↔ ∃ q : Metric.sphere (0 : HomSpace) 1, 0 ≤ q.val 3 ∧
      ∀ i, Weak (s i) (hom L i q.val) ∧ Weak (t i) (hom L i q.val) := by
  constructor
  · rintro ⟨q,hq,ht,hs⟩
    have hn : 0 < ‖q‖ := norm_pos_iff.mpr hq
    have hu : 0 < ‖q‖⁻¹ := inv_pos.mpr hn
    have hnorm : ‖q‖⁻¹ • q ∈ Metric.sphere (0 : HomSpace) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hu.le,
        inv_mul_cancel₀ hn.ne']
    refine ⟨⟨_,hnorm⟩, mul_nonneg hu.le ht, ?_⟩
    intro i
    have he : hom L i (‖q‖⁻¹ • q) = ‖q‖⁻¹ * hom L i q := by
      simp [hom]; ring
    change Weak (s i) (hom L i (‖q‖⁻¹ • q)) ∧ Weak (t i) (hom L i (‖q‖⁻¹ • q))
    rw [he]
    have aux : ∀ b, Weak b (hom L i q) → Weak b (‖q‖⁻¹ * hom L i q) := by
      intro b hb
      cases b <;> simp only [Weak, Bool.false_eq_true, if_false, if_true] at *
      · exact mul_nonpos_of_nonneg_of_nonpos hu.le hb
      · exact mul_nonneg hu.le hb
    exact ⟨aux _ (hs i).1, aux _ (hs i).2⟩
  · rintro ⟨q,ht,hs⟩
    refine ⟨q.val, ?_, ht, hs⟩
    have hn := q.property
    intro he
    simp [he] at hn

theorem meet_closed (s t : Word n) : IsClosed {L | Meet L s t} := by
  let X := ↥(Metric.sphere (0 : HomSpace) 1)
  let _ : CompactSpace X := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let B : Set (Data n × X) := {p | 0 ≤ p.2.val 3 ∧
    ∀ i, Weak (s i) (hom p.1 i p.2.val) ∧ Weak (t i) (hom p.1 i p.2.val)}
  have hp (j : Fin 4) : Continuous (fun p : Data n × X => p.2.val j) :=
    (continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)
  have aux (i : Fin n) (b : Bool) :
      IsClosed {p : Data n × X | Weak b (hom p.1 i p.2.val)} := by
    have h : Continuous (fun p : Data n × X => hom p.1 i p.2.val) := by
      have hv (j : Fin 3) : Continuous (fun p : Data n × X => p.1.1 i j) :=
        (continuous_apply j).comp ((continuous_apply i).comp (continuous_fst.comp continuous_fst))
      have hb : Continuous (fun p : Data n × X => p.1.2 i) :=
        (continuous_apply i).comp (continuous_snd.comp continuous_fst)
      exact ((((hv 0).mul (hp 0)).add ((hv 1).mul (hp 1))).add
        ((hv 2).mul (hp 2))).sub (hb.mul (hp 3))
    cases b
    · exact isClosed_le h continuous_const
    · exact isClosed_le continuous_const h
  have hc : IsClosed B := by
    unfold B
    rw [Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_le continuous_const (hp 3)).inter (isClosed_iInter fun i =>
      (aux i (s i)).inter (aux i (t i)))
  have he : {L | Meet L s t} = Prod.fst '' B := by
    ext L
    simp only [Set.mem_ofPred_eq, normalized, Set.mem_image]
    constructor
    · rintro ⟨q,hq⟩
      exact ⟨(L,q),hq,rfl⟩
    · rintro ⟨⟨L,q⟩,hq,rfl⟩
      exact ⟨q,hq⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ hc

theorem stable_near (L : Data n) :
    ∀ᶠ M in 𝓝 L, ∀ s t, Meet M s t → Meet L s t := by
  rw [Filter.eventually_all]
  intro s
  rw [Filter.eventually_all]
  intro t
  by_cases h : Meet L s t
  · exact Eventually.of_forall fun _ _ => h
  · exact ((meet_closed s t).isOpen_compl.eventually_mem h).mono fun _ hm he => (hm he).elim

end SkewPencils

/-! ## Perturbation to general position -/

namespace SkewPencils

open OMA.S_arxiv_2604_01061
open Filter Topology Module

variable {n : ℕ}

theorem dense_away {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : Submodule ℝ E) (h : V ≠ ⊤) : Dense ((V : Set E)ᶜ) := by
  rw [← interior_eq_empty_iff_dense_compl]
  by_contra he
  exact h (V.eq_top_of_nonempty_interior' (Set.nonempty_iff_ne_empty.mpr he))

theorem span_small (a : Fin n → Space) (I : Finset (Fin n)) (hc : I.card < 3) :
    Submodule.span ℝ (a '' (I : Set (Fin n))) ≠ ⊤ := by
  classical
  intro ht
  have h : finrank ℝ (Submodule.span ℝ ((I.image a : Finset Space) : Set Space)) ≤ I.card :=
    (finrank_span_finset_le_card (R := ℝ) (I.image a)).trans Finset.card_image_le
  rw [Finset.coe_image, ht] at h
  simpa [Space, finrank_pi] using h.trans_lt hc

theorem generic_normals (U : Set (Fin n → Space)) (ho : IsOpen U)
    (hu : U.Nonempty) (J : Finset (Fin n)) :
    ∃ a ∈ U, ∀ I : Finset (Fin n), I ⊆ J → I.card ≤ 3 →
      LinearIndepOn ℝ a (I : Set (Fin n)) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    obtain ⟨a,ha⟩ := hu
    refine ⟨a,ha,?_⟩
    intro I hs _
    have hi : I = ∅ := Finset.subset_empty.mp hs
    simp [hi]
  | @insert i J hi ih =>
    obtain ⟨a,ha,hgood⟩ := ih
    let B := {I : Finset (Fin n) // I.card < 3}
    let W (I : B) := Submodule.span ℝ (a '' (I.val : Set (Fin n)))
    have hden : Dense (⋂ I : B, ((W I : Set Space)ᶜ)) :=
      dense_iInter_of_isOpen (fun I => (W I).closed_of_finiteDimensional.isOpen_compl)
        fun I => dense_away _ (span_small a I.val I.property)
    have hc : Continuous (fun x : Space => Function.update a i x) :=
      (continuous_update (A := fun _ : Fin n => Space) i).comp
        ((continuous_const (y := a)).prodMk continuous_id)
    obtain ⟨x,hx,hu'⟩ := hden.exists_mem_open (ho.preimage hc) ⟨a i, by simpa using ha⟩
    refine ⟨Function.update a i x,hu',?_⟩
    intro I hJ hI
    by_cases h : i ∈ I
    · let K := I.erase i
      have hK : K.card < 3 := by
        rw [show K = I.erase i from rfl, Finset.card_erase_of_mem h]
        omega
      have hsub : K ⊆ J := by
        intro j hj
        obtain ⟨hj,hm⟩ := Finset.mem_erase.mp hj
        exact (Finset.mem_insert.mp (hJ hm)).resolve_left hj
      have he : (I : Set (Fin n)) = insert i (K : Set (Fin n)) := by
        rw [← Finset.coe_insert, Finset.insert_erase h]
      have heq : Set.EqOn a (Function.update a i x) (K : Set (Fin n)) := by
        intro j hj
        exact (Function.update_of_ne (Finset.mem_erase.mp hj).1 x a).symm
      rw [he, linearIndepOn_insert (by simp [K])]
      refine ⟨(hgood K hsub hK.le).congr heq, ?_⟩
      rw [← heq.image_eq, Function.update_self]
      exact Set.mem_iInter.mp hx (⟨K,hK⟩ : B)
    · have hs : I ⊆ J := fun j hj =>
        (Finset.mem_insert.mp (hJ hj)).resolve_left (by rintro rfl; contradiction)
      exact (hgood I hs hI).congr fun j hj =>
        (Function.update_of_ne (by rintro rfl; contradiction) x a).symm

noncomputable def normalsMap (a : Fin n → Space) (I : Finset (Fin n)) :
    Space →ₗ[ℝ] (I → ℝ) :=
  LinearMap.pi fun i => ∑ j, (a i.val j) • LinearMap.proj j

noncomputable def restrictMap (I : Finset (Fin n)) :
    (Fin n → ℝ) →ₗ[ℝ] (I → ℝ) :=
  LinearMap.pi fun i => LinearMap.proj i.val

theorem no_four_dense (a : Fin n → Space) (I : Finset (Fin n)) (hI : I.card = 4) :
    (LinearMap.range (normalsMap a I)).comap (restrictMap I) ≠ ⊤ := by
  intro he
  have hs : LinearMap.range (normalsMap a I) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    let b : Fin n → ℝ := fun i => if h : i ∈ I then y ⟨i,h⟩ else 0
    have hb : restrictMap I b = y := by
      ext i
      change b i.val = _
      simp [b]
    have he' : b ∈ (LinearMap.range (normalsMap a I)).comap (restrictMap I) :=
      he.symm ▸ Submodule.mem_top
    rw [Submodule.mem_comap, hb] at he'
    exact he'
  have h := LinearMap.finrank_range_le (normalsMap a I)
  rw [hs] at h
  simp [Space, hI] at h

theorem perturb (L : Data n) : ∃ M : Data n, GeneralPosition M.1 M.2 ∧
    ∀ s t, Meet M s t → Meet L s t := by
  classical
  obtain ⟨U,hU,hopen,hmem⟩ := mem_nhds_iff.mp (stable_near L)
  have hopen' : IsOpen {a | (a,L.2) ∈ U} :=
    hopen.preimage (continuous_id.prodMk continuous_const)
  obtain ⟨a,ha,ha'⟩ := generic_normals _ hopen' ⟨L.1,hmem⟩ Finset.univ
  let B := {I : Finset (Fin n) // I.card = 4}
  let W (I : B) := (LinearMap.range (normalsMap a I.val)).comap (restrictMap I.val)
  have hd : Dense (⋂ I : B, (W I : Set (Fin n → ℝ))ᶜ) :=
    dense_iInter_of_isOpen (fun I => (W I).closed_of_finiteDimensional.isOpen_compl)
      fun I => dense_away _ (no_four_dense a I.val I.property)
  have ho : IsOpen {b | (a,b) ∈ U} := hopen.preimage (continuous_const.prodMk continuous_id)
  obtain ⟨b,hb,hab⟩ := hd.exists_mem_open ho ⟨L.2,ha⟩
  refine ⟨(a,b),⟨fun I h => ha' I (Finset.subset_univ _) h, ?_⟩,hU hab⟩
  rintro I hI ⟨x,hx⟩
  apply Set.mem_iInter.mp hb (⟨I,hI⟩ : B)
  change restrictMap I b ∈ LinearMap.range (normalsMap a I)
  refine ⟨x,?_⟩
  ext i
  simpa [normalsMap, restrictMap, LinearMap.sum_apply] using
    sub_eq_zero.mp (hx i.val i.property)

end SkewPencils

/-! ## Common points on edges and full cubes around triple vertices -/

namespace SkewPencils

open OMA.S_arxiv_2604_01061
open Filter Topology

variable {n : ℕ} {L : Data n} {s t : Word n}

noncomputable def liftPoint (x : Space) : HomSpace := ![x 0, x 1, x 2, 1]

theorem hom_lift (x : Space) (i : Fin n) :
    hom L i (liftPoint x) = affineForm L.1 L.2 i x := by
  simp [hom, liftPoint, affineForm, Fin.sum_univ_succ, add_assoc]

theorem meet_point (x : Space) (h : ∀ i, Weak (s i) (affineForm L.1 L.2 i x) ∧
    Weak (t i) (affineForm L.1 L.2 i x)) : Meet L s t := by
  refine ⟨liftPoint x, ?_, by simp [liftPoint], ?_⟩
  · intro h0
    simpa [liftPoint] using congrFun h0 3
  · intro i
    rw [hom_lift]
    exact h i

theorem Meet.symm (h : Meet L s t) : Meet L t s := by
  obtain ⟨q,hq,h3,he⟩ := h
  exact ⟨q,hq,h3,fun i => (he i).symm⟩

theorem meet_edge_aux (x y : Space) (hx : ∀ j, Strong (s j) (affineForm L.1 L.2 j x))
    (hy : ∀ j, Strong (t j) (affineForm L.1 L.2 j y)) (i : Fin n)
    (hs : s i = true) (ht : t i = false) (ha : ∀ j, j ≠ i → s j = t j) :
    Meet L s t := by
  let a := affineForm L.1 L.2 i x
  let b := -affineForm L.1 L.2 i y
  have hp : 0 < a := by simpa [Strong, hs, a] using hx i
  have hq : 0 < b := by simpa [Strong, ht, b] using hy i
  let q := b • liftPoint x + a • liftPoint y
  have hv : 0 < q 3 := by simpa [q,liftPoint] using add_pos hq hp
  refine ⟨q,fun he => hv.ne' (by rw [he]; rfl),hv.le,?_⟩
  intro j
  have he : hom L j q = b * affineForm L.1 L.2 j x + a * affineForm L.1 L.2 j y := by
    rw [← hom_lift, ← hom_lift]
    simp [q,hom]
    ring
  rw [he]
  by_cases hij : j = i
  · subst j
    have hz : b * affineForm L.1 L.2 i x + a * affineForm L.1 L.2 i y = 0 := by
      unfold a b; ring
    simp [hz, Weak, hs, ht]
  · have h1 := (hx j).weak
    have h2 := (hy j).weak
    rw [← ha j hij] at h2 ⊢
    suffices hh : Weak (s j) (b * affineForm L.1 L.2 j x + a * affineForm L.1 L.2 j y) from
      ⟨hh,hh⟩
    cases hb : s j <;> rw [hb] at h1 h2
    · exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hq.le h1)
        (mul_nonpos_of_nonneg_of_nonpos hp.le h2)
    · exact add_nonneg (mul_nonneg hq.le h1) (mul_nonneg hp.le h2)

theorem meet_edge (hs : s ∈ chambers L.1 L.2) (ht : t ∈ chambers L.1 L.2)
    (he : ∃! i, s i ≠ t i) : Meet L s t := by
  classical
  obtain ⟨x,hx⟩ := (Finset.mem_filter.mp hs).2
  obtain ⟨y,hy⟩ := (Finset.mem_filter.mp ht).2
  obtain ⟨i,hi,hu⟩ := he
  have ha : ∀ j, j ≠ i → s j = t j := fun j h => by_contra fun h' => h (hu j h')
  cases h1 : s i <;> cases h2 : t i
  · exact (hi (h1.trans h2.symm)).elim
  · exact (meet_edge_aux y x hy hx i h2 h1 fun j h => (ha j h).symm).symm
  · exact meet_edge_aux x y hx hy i h1 h2 ha
  · exact (hi (h1.trans h2.symm)).elim

theorem triple_solve (hgp : GeneralPosition L.1 L.2) (I : Finset (Fin n))
    (hc : I.card = 3) (f : Fin n → ℝ) :
    ∃ x : Space, ∀ i ∈ I, (∑ j, L.1 i j * x j) = f i := by
  let e : Fin 3 ≃ I := (Fintype.equivFinOfCardEq (by simp [hc])).symm
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => L.1 (e i).val j
  have hi : LinearIndependent ℝ A.row := (hgp.1 I hc.le).comp e e.injective
  have hu : IsUnit A := by
    rw [← Matrix.isUnit_transpose, ← Matrix.mulVec_injective_iff_isUnit,
      Matrix.mulVec_injective_iff, Matrix.col_transpose]
    exact hi
  obtain ⟨x,hx⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hu (fun i => f (e i).val)
  refine ⟨x,?_⟩
  intro i hi
  obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
  have hh : (∑ k, L.1 (e j).val k * x k) = f (e j).val := congrFun hx j
  simpa only [hj] using hh

def Cube (S : Finset (Word n)) (I : Finset (Fin n)) : Prop :=
  ∃ u : Word n, ∀ v, (∀ i, i ∉ I → v i = u i) → v ∈ S

theorem triple_cube (hgp : GeneralPosition L.1 L.2) (I : Finset (Fin n)) (hc : I.card = 3)
    (S : Finset (Word n))
    (hside : ∀ s t, Meet L s t → (∀ i ∈ I, s i ≠ t i) →
      s ∈ chambers L.1 L.2 → s ∈ S) : Cube S I := by
  classical
  obtain ⟨x,hx⟩ := triple_solve hgp I hc L.2
  have hz : ∀ i ∈ I, affineForm L.1 L.2 i x = 0 := fun i hi => sub_eq_zero.mpr (hx i hi)
  let u : Word n := fun i => decide (0 < affineForm L.1 L.2 i x)
  have hu : ∀ i, i ∉ I → Strong (u i) (affineForm L.1 L.2 i x) := by
    intro i hi
    have hne : affineForm L.1 L.2 i x ≠ 0 := by
      intro he
      apply hgp.2 (insert i I) (by rw [Finset.card_insert_of_notMem hi,hc])
      refine ⟨x,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact he
      · exact hz _ hj
    simp only [u, Strong, decide_eq_true_eq]
    split
    · assumption
    · exact lt_of_le_of_ne (le_of_not_gt ‹_›) hne
  refine ⟨u,?_⟩
  intro v hv
  let w : Word n := fun i => if i ∈ I then !(v i) else u i
  apply hside v w
  · apply meet_point x
    intro i
    by_cases hi : i ∈ I
    · simp [hz i hi, Weak]
    · rw [hv i hi, show w i = u i from if_neg hi]
      exact ⟨(hu i hi).weak,(hu i hi).weak⟩
  · intro i hi
    simp [w,hi]
  · let f : Fin n → ℝ := fun i => if v i then 1 else -1
    obtain ⟨y,hy⟩ := triple_solve hgp I hc f
    have he (i : Fin n) : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
        Strong (v i) (affineForm L.1 L.2 i (x + r • y)) := by
      have eq (r : ℝ) : affineForm L.1 L.2 i (x + r • y) =
          affineForm L.1 L.2 i x + r * (∑ j, L.1 i j * y j) := by
        simp [affineForm, Fin.sum_univ_succ]; ring
      by_cases hi : i ∈ I
      · filter_upwards [self_mem_nhdsWithin] with r hr
        change 0 < r at hr
        rw [eq,hz i hi,hy i hi]
        cases hvi : v i <;> simp [Strong,f,hvi,hr]
      · have ht : Tendsto (fun r : ℝ => affineForm L.1 L.2 i x +
            r * (∑ j, L.1 i j * y j)) (𝓝[>] (0 : ℝ)) (𝓝 (affineForm L.1 L.2 i x)) := by
          simpa using (show Continuous (fun r : ℝ => affineForm L.1 L.2 i x +
            r * (∑ j, L.1 i j * y j)) from by fun_prop).continuousWithinAt
              (s := Set.Ioi (0 : ℝ)) (x := 0) |>.tendsto
        have h := hu i hi
        rw [hv i hi]
        cases hb : u i <;> rw [hb] at h
        · filter_upwards [ht.eventually (gt_mem_nhds h)] with r hr
          rw [eq]; exact hr
        · filter_upwards [ht.eventually (lt_mem_nhds h)] with r hr
          rw [eq]; exact hr
    obtain ⟨r,hr⟩ := (Filter.eventually_all.mpr he).exists
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x + r • y,hr⟩

end SkewPencils

/-! ## Counting strongly shattered coordinate sets -/

namespace SkewPencils

variable {n : ℕ} {S : Finset (Word n)} {I : Finset (Fin n)} {i : Fin n}

def flatten (i : Fin n) (s : Word n) := Function.update s i false

def slice (S : Finset (Word n)) (i : Fin n) (b : Bool) :=
  (S.filter fun s => s i = b).image (flatten i)

theorem slice_mem {b : Bool} {s : Word n} (hf : s i = false) :
    s ∈ slice S i b ↔ Function.update s i b ∈ S := by
  constructor
  · intro hs
    obtain ⟨t,ht,he⟩ := Finset.mem_image.mp hs
    obtain ⟨ht,hb⟩ := Finset.mem_filter.mp ht
    rw [← he, flatten, Function.update_idem, ← hb, Function.update_eq_self]
    exact ht
  · intro hs
    refine Finset.mem_image.mpr ⟨Function.update s i b,
      Finset.mem_filter.mpr ⟨hs,Function.update_self ..⟩, ?_⟩
    rw [flatten, Function.update_idem, ← hf, Function.update_eq_self]

theorem slice_card (S : Finset (Word n)) (i : Fin n) (b : Bool) :
    (slice S i b).card = (S.filter fun s => s i = b).card := by
  apply Finset.card_image_of_injOn
  intro s hs t ht he
  have h₁ := (Finset.mem_filter.mp hs).2
  have h₂ := (Finset.mem_filter.mp ht).2
  funext j
  by_cases hj : j = i
  · exact hj.symm ▸ h₁.trans h₂.symm
  · simpa [flatten, hj] using congrFun he j

theorem cube_union (hc : Cube S I) (hi : i ∉ I) :
    Cube (slice S i false ∪ slice S i true) I := by
  obtain ⟨u,hu⟩ := hc
  refine ⟨flatten i u, ?_⟩
  intro v hv
  have h0 : v i = false := (hv i hi).trans (Function.update_self ..)
  have hs : v ∈ slice S i (u i) := by
    rw [slice_mem h0]
    apply hu
    intro j hj
    by_cases hji : j = i
    · simp [hji]
    · simpa [flatten,hji] using hv j hj
  cases he : u i <;> rw [he] at hs
  · exact Finset.mem_union_left _ hs
  · exact Finset.mem_union_right _ hs

theorem cube_inter (hc : Cube S I) (hi : i ∈ I) :
    Cube (slice S i false ∩ slice S i true) (I.erase i) := by
  obtain ⟨u,hu⟩ := hc
  refine ⟨flatten i u, ?_⟩
  intro v hv
  have h0 : v i = false :=
    (hv i (by simp)).trans (Function.update_self ..)
  have hs (b : Bool) : v ∈ slice S i b := by
    rw [slice_mem h0]
    apply hu
    intro j hj
    by_cases hji : j = i
    · subst j
      exact (hj hi).elim
    · simpa [flatten,hji] using hv j (by simp [hj])
  exact Finset.mem_inter.mpr ⟨hs _,hs _⟩

/-- The lower half of the shattering sandwich, for an arbitrary collection of full cubes. -/
theorem cube_bound (D : Finset (Finset (Fin n))) (S : Finset (Word n))
    (h : ∀ I ∈ D, Cube S I) : D.card ≤ S.card := by
  induction hn : D.card using Nat.strong_induction_on generalizing S D with
  | h n' ih =>
    rw [← hn]
    by_cases hs : D.card ≤ 1
    · by_cases hd : D.Nonempty
      · obtain ⟨I,hI⟩ := hd
        obtain ⟨u,hu⟩ := h I hI
        exact hs.trans (Finset.card_pos.mpr ⟨u,hu u fun _ _ => rfl⟩)
      · simp [Finset.not_nonempty_iff_eq_empty.mp hd]
    obtain ⟨I,hI,J,hJ,hIJ⟩ := Finset.one_lt_card.mp (lt_of_not_ge hs)
    have hex : ∃ i, (∃ A ∈ D, i ∈ A) ∧ ∃ B ∈ D, i ∉ B := by
      by_contra he
      apply hIJ
      ext i
      exact ⟨fun hi => by_contra fun hj => he ⟨i,⟨I,hI,hi⟩,J,hJ,hj⟩,
        fun hj => by_contra fun hi => he ⟨i,⟨J,hJ,hj⟩,I,hI,hi⟩⟩
    obtain ⟨i,⟨A,hA,ha⟩,B,hB,hb⟩ := hex
    let D₀ := D.filter fun K => i ∉ K
    let D₁ := D.filter fun K => i ∈ K
    let E := D₁.image fun K => K.erase i
    have he : E.card = D₁.card := by
      apply Finset.card_image_of_injOn
      intro X hx Y hy he
      have hm := congrArg (insert i : Finset (Fin n) → _) he
      simpa [Finset.insert_erase (Finset.mem_filter.mp hx).2,
        Finset.insert_erase (Finset.mem_filter.mp hy).2] using hm
    have hd : D₁.card + D₀.card = D.card :=
      Finset.card_filter_add_card_filter_not (fun K => i ∈ K)
    have h₀ : 0 < D₀.card := Finset.card_pos.mpr ⟨B, Finset.mem_filter.mpr ⟨hB,hb⟩⟩
    have h₁ : 0 < D₁.card := Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hA,ha⟩⟩
    have l : D₀.card ≤ (slice S i false ∪ slice S i true).card := by
      refine ih _ (by omega : D₀.card < n') D₀ _ ?_ rfl
      intro K hK
      obtain ⟨hk,hn⟩ := Finset.mem_filter.mp hK
      exact cube_union (h _ hk) hn
    have r : E.card ≤ (slice S i false ∩ slice S i true).card := by
      refine ih _ (by omega : E.card < n') E _ ?_ rfl
      intro K hK
      obtain ⟨J,hj,rfl⟩ := Finset.mem_image.mp hK
      obtain ⟨hj,hi⟩ := Finset.mem_filter.mp hj
      exact cube_inter (h J hj) hi
    have hu := Finset.card_union_add_card_inter (slice S i false) (slice S i true)
    rw [slice_card,slice_card] at hu
    have hf := Finset.card_filter_add_card_filter_not (s := S) (fun s : Word n => s i = false)
    simp only [Bool.not_eq_false] at hf
    omega

end SkewPencils

/-! ## The nominal pencils and the four wall signs -/

namespace SkewPencils

abbrev Index (m : ℕ) := (Fin m ⊕ Fin m) ⊕ (Bool × Bool)
abbrev Labels (m n : ℕ) := Index m ≃ Fin n

variable {m n : ℕ} (e : Labels m n)

def first (i : Fin m) := e (.inl (.inl i))
def second (i : Fin m) := e (.inl (.inr i))
def wall (a b : Bool) := e (.inr (a,b))

def group₁ := Finset.univ.image (first e)
def group₂ := Finset.univ.image (second e)

theorem first_inj : Function.Injective (first e) := by
  intro i j h
  simpa [first] using h

theorem second_inj : Function.Injective (second e) := by
  intro i j h
  simpa [second] using h

theorem card_first : (group₁ e).card = m := by
  rw [group₁, Finset.card_image_of_injective _ (first_inj e)]
  simp

theorem card_second : (group₂ e).card = m := by
  rw [group₂, Finset.card_image_of_injective _ (second_inj e)]
  simp

theorem separate : Disjoint (group₁ e) (group₂ e) := by
  rw [Finset.disjoint_left]
  intro i ha hb
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨k,_,he⟩ := Finset.mem_image.mp hb
  simp [first,second] at he

noncomputable def slope (i : Fin m) : ℝ := (i.val : ℝ) / m

theorem slope_bounds (i : Fin m) : 0 ≤ slope i ∧ slope i < 1 := by
  have h : 0 < m := i.pos
  unfold slope
  exact ⟨by positivity, (div_lt_one (by positivity : (0:ℝ) < m)).mpr (by exact_mod_cast i.isLt)⟩

theorem slope_strict {i j : Fin m} (h : i < j) : slope i < slope j := by
  have hm : 0 < m := i.pos
  exact div_lt_div_of_pos_right (by exact_mod_cast (show i.val < j.val from h))
    (by positivity : (0:ℝ) < m)

theorem slope_ne {i j : Fin m} (h : i ≠ j) : slope i ≠ slope j := by
  rcases lt_or_gt_of_ne h with hl|hl
  · exact (slope_strict hl).ne
  · exact (slope_strict hl).ne'

noncomputable def nominalRow : Index m → Space × ℝ
  | .inl (.inl i) => (![-(1 + slope i), 1, 0], 0)
  | .inl (.inr i) => (![-(4 + slope i), 0, 1], -(4 + slope i))
  | .inr (a,b) => (![100, if a then 1 else -1, if b then 1 else -1], 50)

noncomputable def nominal : Data n :=
  (fun i => (nominalRow (e.symm i)).1, fun i => (nominalRow (e.symm i)).2)

def above (s : Word n) : Bool :=
  (s (wall e true true) || s (wall e false true)) &&
  (s (wall e true false) || s (wall e false false))

theorem first_hom (i : Fin m) (q : HomSpace) :
    hom (nominal e) (first e i) q = q 1 - (1 + slope i) * q 0 := by
  simp [hom,nominal,first,nominalRow]
  ring

theorem second_hom (i : Fin m) (q : HomSpace) :
    hom (nominal e) (second e i) q = q 2 - (4 + slope i) * (q 0 - q 3) := by
  simp [hom,nominal,second,nominalRow]
  ring

theorem wall_hom (a b : Bool) (q : HomSpace) :
    hom (nominal e) (wall e a b) q =
      100 * q 0 - 50 * q 3 + (if a then q 1 else -(q 1)) + (if b then q 2 else -(q 2)) := by
  cases a <;> cases b <;> simp [hom,nominal,wall,nominalRow] <;> ring

noncomputable def separator (q : HomSpace) : ℝ :=
  100 * q 0 - 50 * q 3 + |q 1| - |q 2|

variable {e} {q : HomSpace} {s : Word n}

/-- The four signs implement the max in the second coordinate and min in the third. -/
theorem side_pos (hs : ∀ i, Weak (s i) (hom (nominal e) i q)) (hp : above e s = true) :
    0 ≤ separator q := by
  simp only [above,Bool.and_eq_true,Bool.or_eq_true] at hp
  have hh (a b : Bool) (h : s (wall e a b) = true) :
      0 ≤ 100 * q 0 - 50 * q 3 + |q 1| + (if b then q 2 else -(q 2)) := by
    have h' := hs (wall e a b)
    rw [wall_hom, h] at h'
    have hm : (if a then q 1 else -(q 1)) ≤ |q 1| := by
      split
      · exact le_abs_self _
      · exact neg_le_abs _
    exact le_trans (show 0 ≤ _ from h') (add_le_add_left (add_le_add_right hm _) _)
  have h₁ := hp.1.elim (hh true true) (hh false true)
  have h₂ := hp.2.elim (hh true false) (hh false false)
  simp only [Bool.false_eq_true, if_false, if_true] at h₁ h₂
  unfold separator
  rcases le_total 0 (q 2) with hz|hz
  · rw [abs_of_nonneg hz]; linarith
  · rw [abs_of_nonpos hz]; linarith

theorem side_neg (hs : ∀ i, Weak (s i) (hom (nominal e) i q)) (hp : above e s = false) :
    separator q ≤ 0 := by
  have hh (b : Bool) (h : (s (wall e true b) || s (wall e false b)) = false) :
      separator q ≤ 0 := by
    simp only [Bool.or_eq_false_iff] at h
    have h₁ := hs (wall e true b)
    have h₂ := hs (wall e false b)
    rw [wall_hom, h.1] at h₁
    rw [wall_hom, h.2] at h₂
    simp only [Weak,Bool.false_eq_true,if_false,if_true] at h₁ h₂
    have hm : -|q 2| ≤ (if b then q 2 else -(q 2)) := by
      split
      · exact neg_abs_le _
      · exact neg_le_neg (le_abs_self _)
    unfold separator
    rcases le_total 0 (q 1) with hy|hy
    · rw [abs_of_nonneg hy]; linarith
    · rw [abs_of_nonpos hy]; linarith
  unfold above at hp
  rcases Bool.and_eq_false_iff.mp hp with h|h
  · exact hh true h
  · exact hh false h

theorem nonzero_coords (hn : q ≠ 0) (hx : q 0 = 0) (hy : q 1 = 0)
    (hz : q 2 = 0) (ht : q 3 = 0) : False := by
  apply hn
  funext i
  fin_cases i
  · exact hx
  · exact hy
  · exact hz
  · exact ht

end SkewPencils

/-! ## A large family of cubes on either side -/

namespace SkewPencils

open OMA.S_arxiv_2604_01061

variable {m n : ℕ} {e : Labels m n} {s t : Word n}

theorem first_side (h : Meet (nominal e) s t) {i j : Fin m} (hne : i ≠ j)
    (hi : s (first e i) ≠ t (first e i)) (hj : s (first e j) ≠ t (first e j)) :
    above e s = false := by
  obtain ⟨q,hn,ht,hs⟩ := h
  have hz (k : Fin m) (hk : s (first e k) ≠ t (first e k)) :
      q 1 = (1 + slope k) * q 0 := by
    have hh := weak_agree (hs _).1 (hs _).2 hk
    rw [first_hom] at hh
    exact sub_eq_zero.mp hh
  have hx : q 0 = 0 := by
    have he : (slope i - slope j) * q 0 = 0 := by
      linarith [hz i hi,hz j hj]
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (slope_ne hne))
  have hy : q 1 = 0 := by simp [hz i hi,hx]
  by_contra! ha
  have hg := side_pos (fun k => (hs k).1) (by simpa using ha)
  simp only [separator,hx,hy,abs_zero] at hg
  have ht0 : q 3 = 0 := by linarith [abs_nonneg (q 2)]
  have hq : |q 2| = 0 := by linarith [abs_nonneg (q 2)]
  exact nonzero_coords hn hx hy (abs_eq_zero.mp hq) ht0

theorem second_side (h : Meet (nominal e) s t) {i j : Fin m} (hne : i ≠ j)
    (hi : s (second e i) ≠ t (second e i)) (hj : s (second e j) ≠ t (second e j)) :
    above e s = true := by
  obtain ⟨q,hn,ht,hs⟩ := h
  have hz (k : Fin m) (hk : s (second e k) ≠ t (second e k)) :
      q 2 = (4 + slope k) * (q 0 - q 3) := by
    have hh := weak_agree (hs _).1 (hs _).2 hk
    rw [second_hom] at hh
    exact sub_eq_zero.mp hh
  have hx : q 0 - q 3 = 0 := by
    have he : (slope i - slope j) * (q 0 - q 3) = 0 := by
      linarith [hz i hi,hz j hj]
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (slope_ne hne))
  have hy : q 2 = 0 := by simp [hz i hi,hx]
  by_contra! ha
  have hg := side_neg (fun k => (hs k).1) (by simpa using ha)
  simp only [separator,hy,abs_zero] at hg
  have ht0 : q 3 = 0 := by linarith [abs_nonneg (q 1)]
  have hq : |q 1| = 0 := by linarith [abs_nonneg (q 1)]
  exact nonzero_coords hn (by linarith) (abs_eq_zero.mp hq) hy ht0

/-- Triples containing a majority from a fixed group. -/
def triples (A B : Finset (Fin n)) :=
  A.powersetCard 3 ∪ ((A.powersetCard 2 ×ˢ B).image (fun p => insert p.2 p.1))

theorem triples_card {A B : Finset (Fin n)} (hd : Disjoint A B) :
    (triples A B).card = A.card.choose 3 + A.card.choose 2 * B.card := by
  classical
  have he (i : Fin n) (hi : i ∈ B) (X : Finset (Fin n)) (hx : X ⊆ A) :
      (insert i X) ∩ A = X := by
    have ha : i ∉ A := fun h => Finset.disjoint_left.mp hd h hi
    ext j
    by_cases hj : j = i
    · exact iff_of_false (fun h => ha (hj ▸ (Finset.mem_inter.mp h).2))
        (fun h => ha (hj ▸ hx h))
    · exact ⟨fun h => (Finset.mem_insert.mp (Finset.mem_inter.mp h).1).resolve_left hj,
        fun h => Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem h,hx h⟩⟩
  unfold triples
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injOn,
    Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard]
  · rintro ⟨X,i⟩ hx ⟨Y,j⟩ hy heq
    obtain ⟨hX,hi⟩ := Finset.mem_product.mp hx
    obtain ⟨hY,hj⟩ := Finset.mem_product.mp hy
    have hu := (Finset.mem_powersetCard.mp hX).1
    have hv := (Finset.mem_powersetCard.mp hY).1
    change insert i X = insert j Y at heq
    have hij : i = j := by
      have ht : i ∈ insert j Y := heq ▸ Finset.mem_insert_self i X
      exact (Finset.mem_insert.mp ht).resolve_right fun h => Finset.disjoint_left.mp hd (hv h) hi
    exact Prod.ext ((he i hi X hu).symm.trans ((congrArg (· ∩ A) heq).trans (he j hj Y hv))) hij
  · rw [Finset.disjoint_left]
    intro X hx hy
    obtain ⟨⟨Y,j⟩,hj,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.disjoint_left.mp hd ((Finset.mem_powersetCard.mp hx).1
      (Finset.mem_insert_self j Y)) (Finset.mem_product.mp hj).2

theorem triples_properties {A B I : Finset (Fin n)} (hd : Disjoint A B)
    (h : I ∈ triples A B) : I.card = 3 ∧ 1 < (I ∩ A).card := by
  rcases Finset.mem_union.mp h with h|h
  · obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp h
    rw [Finset.inter_eq_left.mpr hs,hc]
    simp
  · obtain ⟨⟨X,i⟩,hp,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hx,hi⟩ := Finset.mem_product.mp hp
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hx
    have hn : i ∉ X := fun h => Finset.disjoint_left.mp hd (hs h) hi
    change (insert i X).card = 3 ∧ 1 < (insert i X ∩ A).card
    refine ⟨by rw [Finset.card_insert_of_notMem hn,hc], ?_⟩
    have hl : X ⊆ insert i X ∩ A :=
      fun j hj => Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hj, hs hj⟩
    change X.card = 2 at hc
    exact lt_of_lt_of_le (by omega : 1 < X.card) (Finset.card_le_card hl)

theorem side_bound (L : Data n) (hgp : GeneralPosition L.1 L.2)
    (hnear : ∀ s t, Meet L s t → Meet (nominal e) s t)
    (b : Bool) (f : Fin m → Fin n) (B : Finset (Fin n)) (hf : Function.Injective f)
    (hb : B.card = m) (hd : Disjoint (Finset.univ.image f) B)
    (hs : ∀ s t, Meet (nominal e) s t → ∀ i j : Fin m, i ≠ j →
      s (f i) ≠ t (f i) → s (f j) ≠ t (f j) → above e s = b) :
    m.choose 3 + m.choose 2 * m ≤ ((chambers L.1 L.2).filter fun v => above e v = b).card := by
  have hA : (Finset.univ.image f).card = m := by
    rw [Finset.card_image_of_injective _ hf]
    simp
  have hc := triples_card hd
  rw [hA,hb] at hc
  rw [← hc]
  apply cube_bound
  intro I hI
  obtain ⟨hcard,ht⟩ := triples_properties hd hI
  apply triple_cube hgp I hcard
  intro x y hxy hdif hx
  obtain ⟨a,ha,c,hc,hac⟩ := Finset.one_lt_card.mp ht
  obtain ⟨ha,ha'⟩ := Finset.mem_inter.mp ha
  obtain ⟨hc,hc'⟩ := Finset.mem_inter.mp hc
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha'
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hc'
  exact Finset.mem_filter.mpr ⟨hx,hs x y (hnear x y hxy) i j
    (fun h => hac (congrArg _ h)) (hdif _ ha) (hdif _ hc)⟩

end SkewPencils

/-! ## Sign restrictions along the separator -/

namespace SkewPencils

variable {m n : ℕ} {e : Labels m n} {q : HomSpace} {s t : Word n}

def Mixed (u : Word m) : Prop := (∃ i, u i = true) ∧ ∃ j, u j = false

def Fits (s : Word n) (e : Labels m n) (q : HomSpace) : Prop :=
  ∀ i, Weak (s i) (hom (nominal e) i q)

theorem first_bounds (hs : Fits s e q) (hm : Mixed (s ∘ first e))
    (hn : q ≠ 0) (ht : 0 ≤ q 3) (hc : separator q = 0) :
    0 < q 0 ∧ q 0 ≤ q 1 ∧ q 1 ≤ 2 * q 0 := by
  obtain ⟨⟨i,hi⟩,j,hj⟩ := hm
  have ha := hs (first e i)
  have hb := hs (first e j)
  rw [first_hom,show s (first e i) = true from hi] at ha
  rw [first_hom,show s (first e j) = false from hj] at hb
  simp only [Weak,Bool.false_eq_true,if_true,if_false] at ha hb
  have hp : 0 < q 0 := by
    by_contra! hx
    have hy : 2 * q 0 ≤ q 1 := by
      linarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (slope_bounds i).2.le) hx]
    have hy' : q 1 ≤ 0 := by
      linarith [mul_nonpos_of_nonneg_of_nonpos (slope_bounds j).1 hx]
    rw [separator, abs_of_nonpos hy'] at hc
    have hu : q 0 = 0 := by linarith [abs_nonneg (q 2)]
    have hz : |q 2| = 0 := by linarith [abs_nonneg (q 2)]
    exact nonzero_coords hn hu (by linarith) (abs_eq_zero.mp hz) (by linarith)
  exact ⟨hp,by linarith [mul_nonneg (slope_bounds i).1 hp.le],
    by linarith [mul_le_mul_of_nonneg_right (slope_bounds j).2.le hp.le]⟩

theorem second_bounds (hs : Fits s e q) (hm : Mixed (s ∘ second e))
    (hn : q ≠ 0) (ht : 0 ≤ q 3) (hc : separator q = 0) :
    q 0 < q 3 ∧ 5 * (q 0 - q 3) ≤ q 2 ∧ q 2 ≤ 4 * (q 0 - q 3) := by
  obtain ⟨⟨i,hi⟩,j,hj⟩ := hm
  have ha := hs (second e i)
  have hb := hs (second e j)
  rw [second_hom,show s (second e i) = true from hi] at ha
  rw [second_hom,show s (second e j) = false from hj] at hb
  simp only [Weak,Bool.false_eq_true,if_true,if_false] at ha hb
  have hp : q 0 < q 3 := by
    by_contra! hx
    have hy : q 2 ≤ 5 * (q 0 - q 3) := by
      linarith [mul_le_mul_of_nonneg_right (slope_bounds j).2.le (sub_nonneg.mpr hx)]
    have hy' : 0 ≤ q 2 := by
      linarith [mul_nonneg (slope_bounds i).1 (sub_nonneg.mpr hx)]
    rw [separator, abs_of_nonneg hy'] at hc
    have hu : q 0 = 0 := by linarith [abs_nonneg (q 1)]
    have hz : |q 1| = 0 := by linarith [abs_nonneg (q 1)]
    exact nonzero_coords hn hu (abs_eq_zero.mp hz) (by linarith) (by linarith)
  have hz := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (slope_bounds i).2.le)
    (sub_nonpos.mpr hp.le)
  exact ⟨hp,by linarith,
    by linarith [mul_nonpos_of_nonneg_of_nonpos (slope_bounds j).1 (sub_nonpos.mpr hp.le)]⟩

theorem first_order (hs : Fits s e q) (hn : q ≠ 0) (ht : 0 ≤ q 3)
    (hc : separator q = 0) {i j : Fin m} (hij : i < j)
    (hi : s (first e i) = false) (hj : s (first e j) = true) : False := by
  have ha := hs (first e i)
  have hb := hs (first e j)
  rw [first_hom,hi] at ha
  rw [first_hom,hj] at hb
  simp only [Weak,Bool.false_eq_true,if_true,if_false] at ha hb
  have hp := (first_bounds hs ⟨⟨j,hj⟩,i,hi⟩ hn ht hc).1
  linarith [mul_lt_mul_of_pos_right (slope_strict hij) hp]

theorem second_order (hs : Fits s e q) (hn : q ≠ 0) (ht : 0 ≤ q 3)
    (hc : separator q = 0) {i j : Fin m} (hij : i < j)
    (hi : s (second e i) = true) (hj : s (second e j) = false) : False := by
  have ha := hs (second e i)
  have hb := hs (second e j)
  rw [second_hom,hi] at ha
  rw [second_hom,hj] at hb
  simp only [Weak,Bool.false_eq_true,if_true,if_false] at ha hb
  have hp := (second_bounds hs ⟨⟨i,hi⟩,j,hj⟩ hn ht hc).1
  linarith [mul_lt_mul_of_pos_right (slope_strict hij) (sub_pos.mpr hp)]

theorem both_pencils (hs : Fits s e q) (ha : Mixed (s ∘ first e))
    (hb : Mixed (s ∘ second e)) (hn : q ≠ 0) (ht : 0 ≤ q 3)
    (hc : separator q = 0) :
    0 < q 1 ∧ q 1 + q 2 < 0 ∧ 100 * q 0 - 50 * q 3 + q 1 + q 2 = 0 := by
  obtain ⟨hx,hx₁,hx₂⟩ := first_bounds hs ha hn ht hc
  obtain ⟨hz,hz₁,hz₂⟩ := second_bounds hs hb hn ht hc
  rw [separator,abs_of_nonneg (by linarith : 0 ≤ q 1),
    abs_of_nonpos (by linarith : q 2 ≤ 0)] at hc
  exact ⟨by linarith,by linarith,by linarith⟩

theorem unique_walls (hs : Fits s e q) (h : 0 < q 1 ∧ q 1 + q 2 < 0 ∧
    100 * q 0 - 50 * q 3 + q 1 + q 2 = 0) :
    ∀ a b, s (wall e a b) = (if a && b then above e s else !b) := by
  obtain ⟨hp,hn,hz⟩ := h
  have h₁ : s (wall e false true) = false := by
    by_contra! ha
    have he := hs (wall e false true)
    simp [Weak,wall_hom,ha] at he
    linarith
  have h₂ : s (wall e true false) = true := by
    by_contra! ha
    have he := hs (wall e true false)
    simp [Weak,wall_hom,ha] at he
    linarith
  have h₃ : s (wall e false false) = true := by
    by_contra! ha
    have he := hs (wall e false false)
    simp [Weak,wall_hom,ha] at he
    linarith
  intro a b
  cases a <;> cases b <;> simp [above,h₁,h₂,h₃]

end SkewPencils

/-! ## Reconstructing a boundary edge from the sign counts -/

namespace SkewPencils

variable {m n : ℕ} {e : Labels m n} {s t : Word n}

def ones (u : Word m) := Finset.univ.filter fun i => u i = true

def amount (u : Word m) : Fin (m+1) := ⟨(ones u).card, Nat.lt_succ_of_le
  (by simpa using (Finset.card_le_univ (ones u)))⟩

theorem different_positions {u v : Word m} (he : amount u = amount v) (hne : u ≠ v) :
    ∃ i j, u i = true ∧ v i = false ∧ u j = false ∧ v j = true := by
  have hc : (ones u).card = (ones v).card := congrArg Fin.val he
  have hd : ones u ≠ ones v := by
    intro h
    apply hne
    funext i
    have hx : u i = true ↔ v i = true := by
      simpa [ones] using (show i ∈ ones u ↔ i ∈ ones v by rw [h])
    exact Bool.eq_iff_iff.mpr hx
  obtain ⟨i,hi,hv⟩ := Finset.not_subset.mp
    (show ¬ ones u ⊆ ones v from fun h => hd (Finset.eq_of_subset_of_card_le h hc.ge))
  obtain ⟨j,hj,hu⟩ := Finset.not_subset.mp
    (show ¬ ones v ⊆ ones u from fun h => hd.symm (Finset.eq_of_subset_of_card_le h hc.le))
  simp only [ones, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true] at hi hj hu hv
  exact ⟨i,j,hi,hv,hu,hj⟩

theorem cut_point (h : Meet (nominal e) s t) (hd : above e s ≠ above e t) :
    ∃ q, Fits s e q ∧ Fits t e q ∧ q ≠ 0 ∧ 0 ≤ q 3 ∧ separator q = 0 := by
  obtain ⟨q,hn,ht,hf⟩ := h
  have f : Fits s e q := fun i => (hf i).1
  have g : Fits t e q := fun i => (hf i).2
  refine ⟨q,f,g,hn,ht,?_⟩
  cases h₁ : above e s <;> cases h₂ : above e t
  · exact (hd (h₁.trans h₂.symm)).elim
  · exact le_antisymm (side_neg f h₁) (side_pos g h₂)
  · exact le_antisymm (side_neg g h₂) (side_pos f h₁)
  · exact (hd (h₁.trans h₂.symm)).elim

def Valid (e : Labels m n) (b : Bool) (p : Word n × Word n) : Prop :=
  Meet (nominal e) p.1 p.2 ∧ above e p.1 = b ∧ above e p.2 ≠ b ∧
    ∃! i, p.1 i ≠ p.2 i

variable {b : Bool} {p p' : Word n × Word n}

theorem Valid.cross (h : Valid e b p) : above e p.1 ≠ above e p.2 :=
  fun he => h.2.2.1 (he.symm.trans h.2.1)

theorem Valid.same (h : Valid e b p) :
    (p.1 ∘ first e = p.2 ∘ first e) ∧ (p.1 ∘ second e = p.2 ∘ second e) := by
  obtain ⟨i,_,hu⟩ := h.2.2.2
  have aux (g : Fin m → Fin n) (hd : ∀ j a c, g j ≠ wall e a c) : p.1 ∘ g = p.2 ∘ g := by
    funext j
    change p.1 (g j) = p.2 (g j)
    by_contra hj
    have h₀ := hu (g j) hj
    have hh (a c : Bool) : p.1 (wall e a c) = p.2 (wall e a c) := by
      by_contra he
      exact hd j a c (h₀.trans (hu _ he).symm)
    apply h.cross
    simp [above,hh]
  exact ⟨aux _ (by simp [first,wall]),aux _ (by simp [second,wall])⟩

theorem amount_first (h : Valid e b p) (h' : Valid e b p')
    (he : amount (p.1 ∘ first e) = amount (p'.1 ∘ first e)) :
    p.1 ∘ first e = p'.1 ∘ first e := by
  obtain ⟨q,hq,_,hn,ht,hc⟩ := cut_point h.1 h.cross
  obtain ⟨q',hq',_,hn',ht',hc'⟩ := cut_point h'.1 h'.cross
  by_contra hne
  obtain ⟨i,j,hi,hi',hj,hj'⟩ := different_positions he hne
  rcases lt_trichotomy i j with hij|rfl|hij
  · exact first_order hq' hn' ht' hc' hij hi' hj'
  · exact (by decide : true ≠ false) (hi.symm.trans hj)
  · exact first_order hq hn ht hc hij hj hi

theorem amount_second (h : Valid e b p) (h' : Valid e b p')
    (he : amount (p.1 ∘ second e) = amount (p'.1 ∘ second e)) :
    p.1 ∘ second e = p'.1 ∘ second e := by
  obtain ⟨q,hq,_,hn,ht,hc⟩ := cut_point h.1 h.cross
  obtain ⟨q',hq',_,hn',ht',hc'⟩ := cut_point h'.1 h'.cross
  by_contra hne
  obtain ⟨i,j,hi,hi',hj,hj'⟩ := different_positions he hne
  rcases lt_trichotomy i j with hij|rfl|hij
  · exact second_order hq hn ht hc hij hi hj
  · exact (by decide : true ≠ false) (hi.symm.trans hj)
  · exact second_order hq' hn' ht' hc' hij hj' hi'

abbrev Walls := Bool × Bool → Bool

def readWall (e : Labels m n) (s : Word n) : Walls := fun x => s (wall e x.1 x.2)

theorem word_ext (ha : s ∘ first e = t ∘ first e) (hb : s ∘ second e = t ∘ second e)
    (hw : readWall e s = readWall e t) : s = t := by
  funext i
  obtain ⟨((j|j)|⟨a,c⟩),rfl⟩ := e.surjective i
  · exact congrFun ha j
  · exact congrFun hb j
  · exact congrFun hw (a,c)

theorem edge_ext (h : Valid e b p) (h' : Valid e b p')
    (ha : p.1 ∘ first e = p'.1 ∘ first e)
    (hb : p.1 ∘ second e = p'.1 ∘ second e)
    (hw : readWall e p.1 = readWall e p'.1)
    (hw' : readWall e p.2 = readWall e p'.2) : p = p' := by
  exact Prod.ext (word_ext ha hb hw)
    (word_ext (h.same.1.symm.trans (ha.trans h'.same.1))
      (h.same.2.symm.trans (hb.trans h'.same.2)) hw')

theorem edge_mixed (h : Valid e b p) (h' : Valid e b p')
    (ha : p.1 ∘ first e = p'.1 ∘ first e)
    (hb : p.1 ∘ second e = p'.1 ∘ second e)
    (hm : Mixed (p.1 ∘ first e)) (hm' : Mixed (p.1 ∘ second e)) : p = p' := by
  obtain ⟨q,hs,ht,hn,h₃,hc⟩ := cut_point h.1 h.cross
  obtain ⟨q',hs',ht',hn',h₃',hc'⟩ := cut_point h'.1 h'.cross
  have ha₁ := both_pencils hs hm hm' hn h₃ hc
  have ha₂ := both_pencils hs' (ha ▸ hm) (hb ▸ hm') hn' h₃' hc'
  have he : above e p.2 = above e p'.2 := by
    have h₁ := h.2.2.1
    have h₂ := h'.2.2.1
    cases b <;> simp only [Bool.not_eq_true, Bool.not_eq_false] at h₁ h₂ <;> exact h₁.trans h₂.symm
  apply edge_ext h h' ha hb
  · funext a
    exact (unique_walls hs ha₁ _ _).trans (by
      rw [h.2.1,← h'.2.1]; exact (unique_walls hs' ha₂ _ _).symm)
  · funext a
    exact (unique_walls ht ha₁ _ _).trans (by
      rw [he]; exact (unique_walls ht' ha₂ _ _).symm)

end SkewPencils

/-! ## The boundary bound, including constant pencils -/

namespace SkewPencils

open OMA.S_arxiv_2604_01061

variable {m n : ℕ} {e : Labels m n} {s t : Word n}

abbrev Aux (m : ℕ) := Bool × Fin (m+1) × Walls × Walls
abbrev Record (m : ℕ) := (Fin (m+1) × Fin (m+1)) ⊕ (Aux m ⊕ Aux m)

theorem record_card (m : ℕ) : Fintype.card (Record m) = (m+1)^2 + 1024 * (m+1) := by
  simp [Record,Aux,Walls]
  ring

def allYes (u : Word m) := decide (∀ i, u i = true)

theorem uniform_word {u v : Word m} (hu : ¬Mixed u) (hv : ¬Mixed v)
    (he : allYes u = allYes v) : u = v := by
  have aux (w : Word m) (h : ¬ Mixed w) (i : Fin m) : w i = allYes w := by
    apply Bool.eq_iff_iff.mpr
    simp only [allYes,decide_eq_true_eq]
    constructor
    · intro hi j
      by_contra! hj
      exact h ⟨⟨i,hi⟩,j,by simpa using hj⟩
    · exact fun h => h i
  funext i
  exact (aux u hu i).trans (he.trans (aux v hv i).symm)

open Classical in
noncomputable def encode (e : Labels m n) (p : Word n × Word n) : Record m :=
  if Mixed (p.1 ∘ first e) then
    if Mixed (p.1 ∘ second e) then .inl (amount (p.1 ∘ first e),amount (p.1 ∘ second e))
    else .inr (.inl (allYes (p.1 ∘ second e),amount (p.1 ∘ first e),
      readWall e p.1,readWall e p.2))
  else .inr (.inr (allYes (p.1 ∘ first e),amount (p.1 ∘ second e),
    readWall e p.1,readWall e p.2))

theorem encode_inj {b : Bool} {p p' : Word n × Word n}
    (h : Valid e b p) (h' : Valid e b p') (he : encode e p = encode e p') : p = p' := by
  classical
  by_cases ha : Mixed (p.1 ∘ first e)
  · by_cases ha' : Mixed (p'.1 ∘ first e)
    · by_cases hb : Mixed (p.1 ∘ second e)
      · by_cases hb' : Mixed (p'.1 ∘ second e)
        · simp [encode,ha,ha',hb,hb'] at he
          exact edge_mixed h h' (amount_first h h' he.1) (amount_second h h' he.2) ha hb
        · simp [encode,ha,ha',hb,hb'] at he
      · by_cases hb' : Mixed (p'.1 ∘ second e)
        · simp [encode,ha,ha',hb,hb'] at he
        · simp [encode,ha,ha',hb,hb'] at he
          exact edge_ext h h' (amount_first h h' he.2.1) (uniform_word hb hb' he.1)
            he.2.2.1 he.2.2.2
    · unfold encode at he
      rw [if_pos ha,if_neg ha'] at he
      split at he <;> simp at he
  · by_cases ha' : Mixed (p'.1 ∘ first e)
    · unfold encode at he
      rw [if_neg ha,if_pos ha'] at he
      split at he <;> simp at he
    · simp [encode,ha,ha'] at he
      exact edge_ext h h' (uniform_word ha ha' he.1) (amount_second h h' he.2.1)
        he.2.2.1 he.2.2.2

theorem upper (L : Data n) (hnear : ∀ s t, Meet L s t → Meet (nominal e) s t)
    (b : Bool) :
    boundaryCard (chambers L.1 L.2) ((chambers L.1 L.2).filter fun s => above e s = b) ≤
      (m+1)^2 + 1024 * (m+1) := by
  classical
  let C := chambers L.1 L.2
  let S := C.filter fun s => above e s = b
  let D := (S ×ˢ (C \ S)).filter fun p => ∃! i, p.1 i ≠ p.2 i
  have valid (p : Word n × Word n) (hp : p ∈ D) : Valid e b p := by
    obtain ⟨hp,hd⟩ := Finset.mem_filter.mp hp
    obtain ⟨hs,ht⟩ := Finset.mem_product.mp hp
    obtain ⟨hs,hb⟩ := Finset.mem_filter.mp hs
    obtain ⟨ht,hn⟩ := Finset.mem_sdiff.mp ht
    exact ⟨hnear _ _ (meet_edge hs ht hd),hb,
      fun he => hn (Finset.mem_filter.mpr ⟨ht,he⟩),hd⟩
  have hh : Set.InjOn (encode e) (D : Set (Word n × Word n)) :=
    fun x hx y hy h => encode_inj (valid x hx) (valid y hy) h
  change D.card ≤ _
  rw [← Finset.card_image_of_injOn hh, ← record_card]
  exact Finset.card_le_univ _

end SkewPencils

/-! ## Strict comparison at a fixed arrangement size -/

namespace SkewPencils

open OMA.S_arxiv_2604_01061

theorem volume_eq (x : ℝ) :
    binomialSum x 4 = (x ^ 3 + 5 * x + 6) / 6 := by
  norm_num [binomialSum, realChoose, Finset.sum_range_succ, Finset.prod_range_succ,
    Nat.factorial]
  ring

theorem area_eq (x : ℝ) :
    binomialSum x 3 = (x ^ 2 + x + 2) / 2 := by
  norm_num [binomialSum, realChoose, Finset.sum_range_succ, Finset.prod_range_succ,
    Nat.factorial]
  ring

theorem numeric_gap {s b : ℕ} (hs : 666566670000 ≤ s) (hb : b ≤ 110261025) :
    ∃ k : ℝ, 2 ≤ k ∧ (s : ℝ) = binomialSum k 4 ∧ (b : ℝ) < binomialSum k 3 := by
  have hs' : (666566670000 : ℝ) ≤ s := by exact_mod_cast hs
  have hb' : (b : ℝ) ≤ 110261025 := by exact_mod_cast hb
  have hc : Continuous (fun x : ℝ => binomialSum x 4) := by
    simp_rw [volume_eq]
    fun_prop
  have hle : (15000 : ℝ) ≤ s := by linarith
  have hlo : binomialSum 15000 4 ≤ s := by rw [volume_eq]; linarith
  have hhi : (s : ℝ) ≤ binomialSum s 4 := by
    rw [volume_eq]
    have hm : (1 : ℝ) ≤ (s : ℝ)^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) s)]
  obtain ⟨k,hk,he⟩ := intermediate_value_Icc hle hc.continuousOn (show (s : ℝ) ∈
    Set.Icc (binomialSum 15000 4) (binomialSum s 4) from ⟨hlo,hhi⟩)
  refine ⟨k,by linarith [hk.1],he.symm,?_⟩
  rw [area_eq]
  nlinarith [hk.1]

theorem choose_small {m n : ℕ} (e : Labels m n) (C : Finset (Word n)) :
    ∃ b : Bool, 2 * (C.filter fun s => above e s = b).card ≤ C.card := by
  have eq := Finset.card_filter_add_card_filter_not (s := C)
    (fun s => above e s = true)
  simp only [Bool.not_eq_true] at eq
  by_cases h : 2 * (C.filter fun s => above e s = true).card ≤ C.card
  · exact ⟨true,h⟩
  · exact ⟨false,by omega⟩

theorem gap_for_size {m n : ℕ} (e : Labels m n)
    (hlo : 666566670000 ≤ m.choose 3 + m.choose 2 * m)
    (hhi : (m+1)^2 + 1024 * (m+1) ≤ 110261025) :
    ∃ (L : Data n), GeneralPosition L.1 L.2 ∧
      ∃ S ⊆ chambers L.1 L.2, 2 * S.card ≤ (chambers L.1 L.2).card ∧
        ∃ k : ℝ, 2 ≤ k ∧ (S.card : ℝ) = binomialSum k 4 ∧
          (boundaryCard (chambers L.1 L.2) S : ℝ) < binomialSum k 3 := by
  obtain ⟨L,hgp,hn⟩ := perturb (nominal e)
  obtain ⟨b,hb⟩ := choose_small e (chambers L.1 L.2)
  refine ⟨L,hgp,_,Finset.filter_subset _ _,hb,numeric_gap (hlo.trans ?_)
    ((upper L hn b).trans hhi)⟩
  cases b
  · exact side_bound L hgp hn false (first e) (group₂ e) (first_inj e) (card_second e)
      (separate e) fun _ _ h _ _ => first_side h
  · exact side_bound L hgp hn true (second e) (group₁ e) (second_inj e) (card_first e)
      (separate e).symm fun _ _ h _ _ => second_side h

theorem counterexample :
    ∃ (n : ℕ) (L : Data n), GeneralPosition L.1 L.2 ∧
      ∃ S ⊆ chambers L.1 L.2, 2 * S.card ≤ (chambers L.1 L.2).card ∧
        ∃ k : ℝ, 2 ≤ k ∧ (S.card : ℝ) = binomialSum k 4 ∧
          (boundaryCard (chambers L.1 L.2) S : ℝ) < binomialSum k 3 := by
  refine ⟨_,gap_for_size (Fintype.equivFin (Index 10000)) ?_ ?_⟩
  · norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ, Nat.factorial]
  · norm_num

end SkewPencils

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2604_01061.main) := by
  intro h
  obtain ⟨n,L,hgp,S,hs,hh,k,hk,he,hb⟩ := SkewPencils.counterexample
  exact hb.not_ge (h 3 n (by decide) L.1 L.2 hgp S hs hh k (by norm_num; exact hk) he)
