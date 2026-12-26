import OMAStatements.S_mo_408708
import Mathlib

open scoped LinearAlgebra.Projectivization
open Projectivization Configuration Topology OMA.S_mo_408708

namespace PlaneProof

lemma disconnected (P L : Type*) [Membership P L] [ProjectivePlane P L]
    [TopologicalSpace P] [DiscreteTopology P] : ¬ ConnectedSpace P := by
  intro h
  obtain ⟨p, q, _, _, l, _, hp, _, _, hq, _⟩ :=
    ProjectivePlane.exists_config (P := P) (L := L)
  have he : q ∈ ({p} : Set P) := by
    rw [(isClopen_discrete {p}).eq_univ (Set.singleton_nonempty p)]
    trivial
  exact hp ((show q = p from he) ▸ hq)

lemma chartInfinite (P E : Type*) [TopologicalSpace P] [TopologicalSpace E]
    [ConnectedSpace E] [T2Space E] [Infinite E] [ChartedSpace E P] (p : P) :
    Infinite P := by
  by_contra! h
  let e := chartAt E p
  have hf : e.target.Finite := (Set.finite_range e).subset fun y hy =>
    ⟨e.symm y, e.right_inv hy⟩
  have hc : IsClopen e.target := ⟨hf.isClosed, e.open_target⟩
  rw [hc.eq_univ ⟨e p, e.map_source (mem_chart_source E p)⟩] at hf
  exact Set.infinite_univ hf

abbrev V (K : Type*) := Fin 3 → K
abbrev P (K : Type*) [Field K] := ℙ K (V K)
abbrev NZ (K : Type*) [Field K] := {v : V K // v ≠ 0}

variable {K : Type*} [NontriviallyNormedField K]

local instance projTopology : TopologicalSpace (P K) := instTopologicalSpaceQuotient

def q (x : NZ K) : P K := mk K x.val x.property

lemma oq : IsOpenQuotientMap (q (K := K)) := by
  refine ⟨Quotient.mk_surjective, continuous_quotient_mk', ?_⟩
  intro U hU
  change IsOpen ((Quotient.mk (projectivizationSetoid K (V K))) '' U)
  rw [isOpen_coinduced]
  let f : Kˣ → NZ K → NZ K := fun a x =>
    ⟨(a : K) • x.val, smul_ne_zero a.ne_zero x.property⟩
  have he : q ⁻¹' (q '' U) = ⋃ a : Kˣ, f a ⁻¹' U := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨y, hy, h⟩
      obtain ⟨a, ha⟩ := (mk_eq_mk_iff K _ _ y.property x.property).mp h
      have hyx : f a x = y := Subtype.ext ha
      exact ⟨a, hyx.symm ▸ hy⟩
    · rintro ⟨a, ha⟩
      exact ⟨f a x, ha, (mk_eq_mk_iff K _ _ (f a x).property x.property).mpr ⟨a, rfl⟩⟩
  change IsOpen (q ⁻¹' (q '' U))
  rw [he]
  refine isOpen_iUnion fun a => hU.preimage ?_
  unfold f
  apply Continuous.subtype_mk
  exact (continuous_const (y := (a : K))).smul (continuous_subtype_val (p := fun v : V K => v ≠ 0))

lemma hausdorff : T2Space (P K) := by
  rw [t2Space_iff_of_isOpenQuotientMap oq]
  have he : {x : NZ K × NZ K | q x.1 = q x.2} =
      {x | crossProduct x.1.val x.2.val = 0} :=
    Set.ext fun x => mk_eq_mk_iff_crossProduct_eq_zero x.1.property x.2.property
  rw [he]
  apply isClosed_eq _ continuous_const
  apply continuous_pi
  intro i
  have h (i j : Fin 3) : Continuous (fun x : NZ K × NZ K => x.1.val i * x.2.val j) :=
    ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd))
  fin_cases i <;> simp [crossProduct] <;> exact (h _ _).sub (h _ _)

def patch (i : Fin 3) : Set (P K) := {p | p.rep i ≠ 0}

noncomputable def normRep (i : Fin 3) (p : P K) : V K := (p.rep i)⁻¹ • p.rep

lemma q_mem (i : Fin 3) (x : NZ K) : q x ∈ patch i ↔ x.val i ≠ 0 := by
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep K x.val x.property
  change (mk K x.val x.property).rep i ≠ 0 ↔ _
  rw [← ha]
  simp [Units.smul_def, a.ne_zero]

lemma patch_open (i : Fin 3) : IsOpen (patch (K := K) i) := by
  rw [← oq.isQuotientMap.isOpen_preimage]
  simp only [Set.preimage, q_mem]
  exact isOpen_ne_fun ((continuous_apply i).comp continuous_subtype_val) continuous_const

lemma normal_q (i : Fin 3) (x : NZ K) : normRep i (q x) = (x.val i)⁻¹ • x.val := by
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep K x.val x.property
  unfold normRep q
  rw [← ha]
  simp [Units.smul_def, ← smul_assoc, a.ne_zero]

lemma normal_cont (i : Fin 3) : ContinuousOn (normRep (K := K) i) (patch i) := by
  rw [oq.isQuotientMap.continuousOn_isOpen_iff (patch_open i)]
  simp only [Function.comp_def, normal_q]
  exact (((continuous_apply i).comp continuous_subtype_val).continuousOn.inv₀
    (fun x hx => (q_mem i x).mp hx)).smul continuous_subtype_val.continuousOn

lemma normal_spec (i : Fin 3) {p : P K} (hp : p ∈ patch i) :
    normRep i p i = 1 ∧ ∀ h : normRep i p ≠ 0, q ⟨normRep i p, h⟩ = p := by
  change p.rep i ≠ 0 at hp
  refine ⟨inv_mul_cancel₀ hp, fun h => ?_⟩
  exact ((mk_eq_mk_iff' K _ _ h p.rep_nonzero).mpr ⟨_, rfl⟩).trans (mk_rep p)

section Charts

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace K E]
  {g : X → P K}

structure Frame (g : X → P K) (E : Type*) [NormedAddCommGroup E] [NormedSpace K E] where
  i : Fin 3
  put : E → V K
  get : V K → E
  put_smooth : ContDiff K ⊤ put
  get_smooth : ContDiff K ⊤ get
  one : ∀ t, put t i = 1
  mem : ∀ t h, q ⟨put t, h⟩ ∈ Set.range g
  read : ∀ t, get (put t) = t
  rebuild : ∀ (v : V K) (h : v ≠ 0), q ⟨v, h⟩ ∈ Set.range g →
    v i = 1 → put (get v) = v

namespace Frame

variable (a b : Frame g E)

omit [TopologicalSpace X] in
lemma nz (t : E) : a.put t ≠ 0 := by
  intro h
  have he := a.one t
  rw [h, Pi.zero_apply] at he
  exact zero_ne_one he

noncomputable def back (t : E) : X := (a.mem t (a.nz t)).choose

omit [TopologicalSpace X] in
lemma back_eq (t : E) : g (a.back t) = q ⟨a.put t, a.nz t⟩ :=
  (a.mem t (a.nz t)).choose_spec

omit [TopologicalSpace X] in
lemma back_mem (t : E) : g (a.back t) ∈ patch a.i := by
  rw [a.back_eq, q_mem]
  exact (a.one t).trans_ne one_ne_zero

noncomputable def chart (hg : IsEmbedding g) : OpenPartialHomeomorph X E where
  source := g ⁻¹' patch a.i
  target := Set.univ
  toFun x := a.get (normRep a.i (g x))
  invFun := a.back
  map_source' _ _ := trivial
  map_target' t _ := a.back_mem t
  left_inv' x hx := by
    obtain ⟨h1, hq⟩ := normal_spec a.i (p := g x) hx
    have hn : normRep a.i (g x) ≠ 0 := fun h =>
      one_ne_zero (h1.symm.trans (congrFun h a.i))
    have hr := a.rebuild _ hn ⟨x, (hq hn).symm⟩ h1
    apply hg.injective
    rw [a.back_eq]
    exact (congrArg q (Subtype.ext hr)).trans (hq hn)
  right_inv' t _ := by
    rw [a.back_eq, normal_q]
    simp only [a.one t, inv_one, one_smul, a.read]
  open_source := (patch_open _).preimage hg.continuous
  open_target := isOpen_univ
  continuousOn_toFun := a.get_smooth.continuous.comp_continuousOn
    ((normal_cont _).comp hg.continuous.continuousOn (fun _ hx => hx))
  continuousOn_invFun := by
    apply Continuous.continuousOn
    rw [hg.isInducing.continuous_iff]
    simp only [Function.comp_def, a.back_eq]
    exact oq.continuous.comp (a.put_smooth.continuous.subtype_mk _)

lemma smooth (hg : IsEmbedding g) :
    ContDiffOn K ⊤ ((a.chart hg).symm.trans (b.chart hg))
      ((a.chart hg).symm.trans (b.chart hg)).source := by
  let s := ((a.chart hg).symm.trans (b.chart hg)).source
  have hn : ∀ t ∈ s, a.put t b.i ≠ 0 := by
    intro t ht
    have h : g (a.back t) ∈ patch b.i := ht.2
    rw [a.back_eq, q_mem] at h
    exact h
  have hd : ContDiffOn K ⊤ (fun t => a.put t b.i) s :=
    ((contDiff_apply K K b.i).comp a.put_smooth).contDiffOn
  have he : ContDiffOn K ⊤ (fun t => (a.put t b.i)⁻¹ • a.put t) s :=
    (hd.inv hn).smul a.put_smooth.contDiffOn
  refine (b.get_smooth.comp_contDiffOn he).congr ?_
  intro t _
  change b.get (normRep b.i (g (a.back t))) = b.get ((a.put t b.i)⁻¹ • a.put t)
  rw [a.back_eq, normal_q]

end Frame

lemma fromFrames [ConnectedSpace E] {ι : Type*}
    (hg : IsEmbedding g) (A : ι → Frame g E)
    (cover : ∀ x, ∃ i, g x ∈ patch (A i).i)
    (common : ∃ x, ∀ i, g x ∈ patch (A i).i) :
    ConnectedSpace X ∧ ∃ _c : ChartedSpace E X, IsManifold (modelWithCornersSelf K E) ⊤ X := by
  let c : ChartedSpace E X :=
    { atlas := Set.range fun i => (A i).chart hg
      chartAt := fun x => (A (cover x).choose).chart hg
      mem_chart_source := fun x => (cover x).choose_spec
      chart_mem_atlas := fun _ => ⟨_, rfl⟩ }
  constructor
  · obtain ⟨x, hx⟩ := common
    rw [connectedSpace_iff_univ]
    refine ⟨⟨x, trivial⟩, isPreconnected_of_forall x ?_⟩
    intro y _
    obtain ⟨i, hi⟩ := cover y
    let e := (A i).chart hg
    have hc : Continuous e.symm := continuousOn_univ.mp e.continuousOn_symm
    exact ⟨Set.range e.symm, Set.subset_univ _, ⟨e x, e.left_inv (hx i)⟩,
      ⟨e y, e.left_inv hi⟩, isPreconnected_range hc⟩
  · refine ⟨c, isManifold_of_contDiffOn _ _ _ ?_⟩
    rintro e e' ⟨i, rfl⟩ ⟨j, rfl⟩
    exact ((A i).smooth (A j) hg).mono (fun _ hx => hx.1)

end Charts

lemma smoothInsert {E : Type*} [NormedAddCommGroup E] [NormedSpace K E]
    {n : ℕ} (i : Fin (n+1)) {f : E → K} {u : E → Fin n → K}
    (hf : ContDiff K ⊤ f) (hu : ContDiff K ⊤ u) :
    ContDiff K ⊤ (fun t => i.insertNth (α := fun _ => K) (f t) (u t)) := by
  apply contDiff_pi.mpr
  intro j
  rcases i.eq_self_or_eq_succAbove j with rfl | ⟨j, rfl⟩
  · simpa only [Fin.insertNth_apply_same] using hf
  · simpa only [Fin.insertNth_apply_succAbove] using contDiff_pi.mp hu j

lemma restore {n : ℕ} (i : Fin (n+1)) (v : Fin (n+1) → K) (h : v i = 1) :
    i.insertNth (1 : K) (fun j => v (i.succAbove j)) = v := by
  funext j
  rcases i.eq_self_or_eq_succAbove j with rfl | ⟨j, rfl⟩
  · simp [h]
  · simp

noncomputable def planeFrame (i : Fin 3) : Frame (id : P K → P K) (Fin 2 → K) where
  i := i
  put t := i.insertNth (1 : K) t
  get v j := v (i.succAbove j)
  put_smooth := smoothInsert i contDiff_const contDiff_id
  get_smooth := contDiff_pi.mpr fun j => contDiff_apply K K _
  one t := by simp
  mem _ _ := ⟨_, rfl⟩
  read t := by ext j; simp
  rebuild v _ _ h := restore i v h

lemma plane [ConnectedSpace K] : ConnectedSpace (P K) ∧
    ∃ _c : ChartedSpace (Fin 2 → K) (P K),
      IsManifold (modelWithCornersSelf K (Fin 2 → K)) ⊤ (P K) := by
  refine fromFrames IsEmbedding.id planeFrame (fun x => Function.ne_iff.mp x.rep_nonzero) ?_
  refine ⟨q ⟨1, one_ne_zero⟩, fun i => (q_mem i _).mpr one_ne_zero⟩

def locus (v : V K) : Set (P K) := {p | v ⬝ᵥ p.rep = 0}

lemma mem_q (v : V K) (x : NZ K) : q x ∈ locus v ↔ v ⬝ᵥ x.val = 0 := by
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep K x.val x.property
  change v ⬝ᵥ (mk K x.val x.property).rep = 0 ↔ _
  rw [← ha, Units.smul_def, dotProduct_smul, smul_eq_mul, mul_eq_zero, or_iff_right a.ne_zero]

lemma closed_locus (v : V K) : IsClosed (locus v) := by
  rw [← oq.isQuotientMap.isClosed_preimage]
  simp only [Set.preimage, mem_q]
  apply isClosed_eq _ continuous_const
  exact continuous_finsetSum _ fun i _ =>
    continuous_const.mul ((continuous_apply i).comp continuous_subtype_val)

section Line

variable (v : V K) (k : Fin 3)

noncomputable def extendVec (u : Fin 2 → K) : V K :=
  k.insertNth (-(∑ j, v (k.succAbove j) * u j) / v k) u

lemma extend_get (u : Fin 2 → K) (j : Fin 2) :
    extendVec v k u (k.succAbove j) = u j := by simp [extendVec]

lemma extend_smooth : ContDiff K ⊤ (extendVec v k) := by
  apply smoothInsert k _ contDiff_id
  simp only [Fin.sum_univ_two]
  fun_prop

variable (hk : v k ≠ 0)
include hk

lemma extend_dot (u : Fin 2 → K) : v ⬝ᵥ extendVec v k u = 0 := by
  rw [dotProduct, Fin.sum_univ_succAbove _ k]
  simp only [extendVec, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  rw [mul_div_cancel₀ _ hk, neg_add_cancel]

lemma recover (w : V K) (hw : v ⬝ᵥ w = 0) :
    extendVec v k (fun j => w (k.succAbove j)) = w := by
  funext i
  rcases k.eq_self_or_eq_succAbove i with rfl | ⟨j, rfl⟩
  · rw [dotProduct, Fin.sum_univ_succAbove _ i] at hw
    simp only [extendVec, Fin.insertNth_apply_same]
    rw [div_eq_iff hk, mul_comm, ← eq_neg_of_add_eq_zero_left hw]
  · exact extend_get v k _ j

noncomputable def lineFrame (i : Fin 2) :
    Frame (Subtype.val : locus v → P K) K where
  i := k.succAbove i
  put t := extendVec v k (i.insertNth (1 : K) (fun _ => t))
  get w := w (k.succAbove (i.succAbove 0))
  put_smooth := (extend_smooth v k).comp
    (smoothInsert i contDiff_const (contDiff_pi.mpr fun _ => contDiff_id))
  get_smooth := contDiff_apply K K _
  one t := by simp [extend_get]
  mem t h := ⟨⟨_, (mem_q v _).mpr (extend_dot v k hk _)⟩, rfl⟩
  read t := by simp [extend_get]
  rebuild w h hw h1 := by
    obtain ⟨p, hp⟩ := hw
    have hw' : v ⬝ᵥ w = 0 := (mem_q v ⟨w, h⟩).mp (hp ▸ p.property)
    let u : Fin 2 → K := fun j => w (k.succAbove j)
    have hu : (fun _ : Fin 1 => u (i.succAbove 0)) = fun j => u (i.succAbove j) := by
      funext j
      rw [Subsingleton.elim j 0]
    change extendVec v k (i.insertNth (1 : K) (fun _ => u (i.succAbove 0))) = w
    rw [hu, restore i u h1]
    exact recover v k hk w hw'

end Line

lemma line [ConnectedSpace K] (v : V K) (hv : v ≠ 0) :
    ConnectedSpace (locus v) ∧ ∃ _c : ChartedSpace K (locus v),
      IsManifold (modelWithCornersSelf K K) ⊤ (locus v) := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
  change v k ≠ 0 at hk
  refine fromFrames IsEmbedding.subtypeVal (lineFrame v k hk) ?_ ?_
  · intro p
    change ∃ i : Fin 2, p.val.rep (k.succAbove i) ≠ 0
    by_contra! h
    have hr := recover v k hk p.val.rep p.property
    apply p.val.rep_nonzero
    rw [← hr, show (fun j => p.val.rep (k.succAbove j)) = 0 from funext h]
    funext j
    rcases k.eq_self_or_eq_succAbove j with rfl | ⟨j, rfl⟩ <;> simp [extendVec]
  · have hn (i : Fin 2) : extendVec v k 1 (k.succAbove i) ≠ 0 := by
      rw [extend_get]; exact one_ne_zero
    have hn' : extendVec v k 1 ≠ 0 := fun h => hn 0 (congrFun h _)
    let x : NZ K := ⟨extendVec v k 1, hn'⟩
    exact ⟨⟨q x, (mem_q v x).mpr (extend_dot v k hk _)⟩,
      fun i => (q_mem _ x).mpr (hn i)⟩

lemma lines [ConnectedSpace K] (l : projLines K) :
    Infinite {p : P K // p ∈ l.val} ∧ IsClosed l.val ∧ IsConnected l.val ∧
    ∃ _c : ChartedSpace K {p : P K // p ∈ l.val},
      IsManifold (modelWithCornersSelf K K) ⊤ {p : P K // p ∈ l.val} := by
  rcases l with ⟨_, v, hv, rfl⟩
  obtain ⟨hc, c, hm⟩ := line v hv
  exact ⟨chartInfinite (locus v) K (Classical.arbitrary _), closed_locus v,
    isConnected_iff_connectedSpace.mpr hc, c, hm⟩

lemma transfer {A B C : Type*} [Membership A B] [Membership A C] [ProjectivePlane A B]
    (e : B ≃ C) (he : ∀ (p : A) (b : B), p ∈ e b ↔ p ∈ b) :
    Nonempty (ProjectivePlane A C) := by
  have hm (p : A) (c : C) : p ∈ c ↔ p ∈ e.symm c := by
    rw [← he p (e.symm c), e.apply_symm_apply]
  refine ⟨{
    exists_point := fun l => by
      obtain ⟨p, hp⟩ := Nondegenerate.exists_point (P := A) (e.symm l)
      exact ⟨p, mt (hm p l).mp hp⟩
    exists_line := fun p => by
      obtain ⟨b, hb⟩ := Nondegenerate.exists_line (L := B) p
      exact ⟨e b, mt (he p b).mp hb⟩
    eq_or_eq := fun {p q l m} a b c d =>
      (Nondegenerate.eq_or_eq ((hm p l).mp a) ((hm q l).mp b)
        ((hm p m).mp c) ((hm q m).mp d)).imp_right (fun h' => e.symm.injective h')
    mkPoint := fun h => HasPoints.mkPoint (P := A) (mt (fun h' => e.symm.injective h') h)
    mkPoint_ax := fun h => by
      have ha := HasPoints.mkPoint_ax (P := A) (mt (fun h' => e.symm.injective h') h)
      exact ⟨(hm _ _).mpr ha.1, (hm _ _).mpr ha.2⟩
    mkLine := fun h => e (HasLines.mkLine h)
    mkLine_ax := fun h => by
      have ha := HasLines.mkLine_ax (L := B) h
      exact ⟨(he _ _).mpr ha.1, (he _ _).mpr ha.2⟩
    exists_config := ?_ }⟩
  obtain ⟨p, q, r, a, b, c, h⟩ := ProjectivePlane.exists_config (P := A) (L := B)
  exact ⟨p, q, r, e a, e b, e c, by simpa only [he] using h⟩

lemma polar_eq (w : P K) : {p : P K | p ∈ w} = locus w.rep := by
  ext p
  change p.orthogonal w ↔ w.rep ⬝ᵥ p.rep = 0
  conv_lhs => rw [← mk_rep p, ← mk_rep w]
  rw [orthogonal_mk, dotProduct_comm]

noncomputable def polar (w : P K) : projLines K :=
  ⟨{p : P K | p ∈ w}, w.rep, w.rep_nonzero, polar_eq w⟩

lemma incidence [ConnectedSpace K] :
    letI : Membership (P K) (projLines K) := ⟨fun l p => p ∈ l.val⟩
    Nonempty (ProjectivePlane (P K) (projLines K)) := by
  classical
  let _ : Membership (P K) (projLines K) := ⟨fun l p => p ∈ l.val⟩
  have hi : Function.Injective (polar (K := K)) := by
    intro w z hw
    have := (lines (polar w)).1
    obtain ⟨p, r, h⟩ := exists_pair_ne {p : P K // p ∈ (polar w).val}
    have hp : p.val ∈ z := (show p.val ∈ (polar z).val from hw ▸ p.property)
    have hr : r.val ∈ z := (show r.val ∈ (polar z).val from hw ▸ r.property)
    exact (Nondegenerate.eq_or_eq (show p.val ∈ w from p.property)
      (show r.val ∈ w from r.property) hp hr).resolve_left (mt Subtype.ext h)
  have hs : Function.Surjective (polar (K := K)) := by
    rintro ⟨_, v, hv, rfl⟩
    refine ⟨mk K v hv, Subtype.ext ?_⟩
    ext p
    change p.orthogonal (mk K v hv) ↔ v ⬝ᵥ p.rep = 0
    conv_lhs => rw [← mk_rep p]
    rw [orthogonal_mk, dotProduct_comm]
  exact transfer (Equiv.ofBijective polar ⟨hi, hs⟩) (fun _ _ => Iff.rfl)

end PlaneProof

open PlaneProof

theorem OMA.solution : type_of% @OMA.S_mo_408708.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P L _ _ _ _
    exact disconnected P L
  · intro P L _ _ _ _ _
    exact disconnected P L
  · intro P L _ _ _ d _
    obtain ⟨p, _⟩ := ProjectivePlane.exists_config (P := P) (L := L)
    exact chartInfinite P (Fin (d + 1) → ℝ) p
  · intro K _ _
    obtain ⟨hc, c, hm⟩ := plane (K := K)
    exact ⟨incidence, fun l => (lines l).1, projTopology, c, hausdorff, hc, hm,
      fun l => (lines l).2⟩
