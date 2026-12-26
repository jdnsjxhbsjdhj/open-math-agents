import OMAReductions.R_opg_hamiltonian_cycles_in_powers_of_infinite_graphs_R1
import Mathlib

-- Credit: @rongou

-- Credit: @bigdegenenergy

/-!
A spanning cycle `e : ZMod n ≃ V` of a finite graph gives a Hamilton circle.

* `F : ℝ → Point G` walks along the cycle with unit speed: an integer `k` goes to the vertex
  `e k`, and `k + t` with `0 < t < 1` goes to the inner point of the edge `e k`, `e (k + 1)` at
  distance `t` from `e k`.
* `F` is continuous for the end topology, and `F` has period `n`.
* `F` gives a continuous bijection from `AddCircle n` onto `Set.range F`. `AddCircle n` is
  compact and `Point G` is Hausdorff (a finite graph has no ray, thus no end), so the bijection
  is a homeomorphism.
* `AddCircle n` is homeomorphic to the unit circle of `ℂ`, and thus to the unit sphere of
  `EuclideanSpace ℝ (Fin 2)`.
-/

namespace OMA.HamCircleAux

open OMA.S_opg_hamiltonian_cycles_in_powers_of_infinite_graphs

noncomputable section

variable {V : Type} [LinearOrder V] {G : SimpleGraph V} {n : ℕ}

/-- A finite graph has no ray. -/
theorem no_ray {W : Type} {H : SimpleGraph W} [Finite W] (r : Ray H) : False :=
  not_injective_infinite_finite r.vertex r.vertex.injective

theorem mem_vn_vertex (v w : V) (ε : Edge G → OpenUnitInterval) :
    (Point.vertex w : Point G) ∈ vertexNeighborhood v ε ↔ w = v := Iff.rfl

theorem mem_vn_interior (v : V) (ε : Edge G → OpenUnitInterval) (ed : Edge G)
    (t : OpenUnitInterval) :
    (Point.interior ed t : Point G) ∈ vertexNeighborhood v ε ↔
      (ed.val.1 = v ∧ t.val < (ε ed).val) ∨ (ed.val.2 = v ∧ 1 - (ε ed).val < t.val) := Iff.rfl

theorem mem_oe (p : Point G) (ed : Edge G) (a b : ℝ) :
    p ∈ openEdgeInterval ed a b ↔
      ∃ t : OpenUnitInterval, p = Point.interior ed t ∧ a < t.val ∧ t.val < b := Iff.rfl

theorem isOpen_oe (ed : Edge G) (a b : ℝ) :
    @IsOpen (Point G) (graphEndTopology G) (openEdgeInterval ed a b) :=
  TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨ed, a, b, rfl⟩)

theorem isOpen_vn (v : V) (ε : Edge G → OpenUnitInterval) :
    @IsOpen (Point G) (graphEndTopology G) (vertexNeighborhood v ε) :=
  TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr (Or.inl ⟨v, ε, rfl⟩))

/-! ### The space of a finite graph is Hausdorff -/

theorem sepVV (v w : V) (hvw : v ≠ w) :
    ∃ u u' : Set (Point G), @IsOpen _ (graphEndTopology G) u ∧
      @IsOpen _ (graphEndTopology G) u' ∧
      Point.vertex v ∈ u ∧ Point.vertex w ∈ u' ∧ Disjoint u u' := by
  have hh : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨vertexNeighborhood v (fun _ => ⟨1 / 2, hh⟩), vertexNeighborhood w (fun _ => ⟨1 / 2, hh⟩),
    isOpen_vn _ _, isOpen_vn _ _, (mem_vn_vertex _ _ _).mpr rfl, (mem_vn_vertex _ _ _).mpr rfl, ?_⟩
  rw [Set.disjoint_left]
  intro p hp hq
  cases p with
  | vertex x =>
    exact hvw (((mem_vn_vertex _ _ _).mp hp).symm.trans ((mem_vn_vertex _ _ _).mp hq))
  | interior ed t =>
    rcases (mem_vn_interior _ _ _ _).mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases (mem_vn_interior _ _ _ _).mp hq with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact hvw (h1.symm.trans h3)
    · have h2' : t.val < 1 / 2 := h2
      have h4' : 1 - (1 / 2 : ℝ) < t.val := h4
      linarith
    · have h2' : 1 - (1 / 2 : ℝ) < t.val := h2
      have h4' : t.val < 1 / 2 := h4
      linarith
    · exact hvw (h1.symm.trans h3)
  | endPoint ω => exact hp

theorem sepVI (v : V) (ed : Edge G) (t : OpenUnitInterval) :
    ∃ u u' : Set (Point G), @IsOpen _ (graphEndTopology G) u ∧
      @IsOpen _ (graphEndTopology G) u' ∧
      Point.vertex v ∈ u ∧ Point.interior ed t ∈ u' ∧ Disjoint u u' := by
  have ht0 : 0 < t.val := t.2.1
  have ht1 : t.val < 1 := t.2.2
  have hc : min (t.val / 2) ((1 - t.val) / 2) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_min (by linarith) (by linarith), lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
  have hc1 : min (t.val / 2) ((1 - t.val) / 2) ≤ t.val / 2 := min_le_left _ _
  have hc2 : min (t.val / 2) ((1 - t.val) / 2) ≤ (1 - t.val) / 2 := min_le_right _ _
  refine ⟨vertexNeighborhood v (fun _ => ⟨min (t.val / 2) ((1 - t.val) / 2), hc⟩),
    openEdgeInterval ed (t.val / 2) ((1 + t.val) / 2), isOpen_vn _ _, isOpen_oe _ _ _,
    (mem_vn_vertex _ _ _).mpr rfl, (mem_oe _ _ _ _).mpr ⟨t, rfl, by linarith, by linarith⟩, ?_⟩
  rw [Set.disjoint_left]
  intro p hp hq
  obtain ⟨s, rfl, hs1, hs2⟩ := (mem_oe _ _ _ _).mp hq
  rcases (mem_vn_interior _ _ _ _).mp hp with ⟨_, h⟩ | ⟨_, h⟩
  · have h' : s.val < min (t.val / 2) ((1 - t.val) / 2) := h
    linarith
  · have h' : 1 - min (t.val / 2) ((1 - t.val) / 2) < s.val := h
    linarith

theorem sepII (ed : Edge G) (t t' : OpenUnitInterval) (h : t.val < t'.val) :
    ∃ u u' : Set (Point G), @IsOpen _ (graphEndTopology G) u ∧
      @IsOpen _ (graphEndTopology G) u' ∧
      Point.interior ed t ∈ u ∧ Point.interior ed t' ∈ u' ∧ Disjoint u u' := by
  have ht0 : 0 < t.val := t.2.1
  have ht1 : t'.val < 1 := t'.2.2
  refine ⟨openEdgeInterval ed (-1) ((t.val + t'.val) / 2),
    openEdgeInterval ed ((t.val + t'.val) / 2) 2, isOpen_oe _ _ _, isOpen_oe _ _ _,
    (mem_oe _ _ _ _).mpr ⟨t, rfl, by linarith, by linarith⟩,
    (mem_oe _ _ _ _).mpr ⟨t', rfl, by linarith, by linarith⟩, ?_⟩
  rw [Set.disjoint_left]
  intro p hp hq
  obtain ⟨s, rfl, _, hs⟩ := (mem_oe _ _ _ _).mp hp
  obtain ⟨s', hs', hs'', _⟩ := (mem_oe _ _ _ _).mp hq
  have hss : s = s' := (Point.interior.inj hs').2
  rw [hss] at hs
  linarith

theorem sepII' (ed ed' : Edge G) (t t' : OpenUnitInterval) (h : ed ≠ ed') :
    ∃ u u' : Set (Point G), @IsOpen _ (graphEndTopology G) u ∧
      @IsOpen _ (graphEndTopology G) u' ∧
      Point.interior ed t ∈ u ∧ Point.interior ed' t' ∈ u' ∧ Disjoint u u' := by
  refine ⟨openEdgeInterval ed 0 1, openEdgeInterval ed' 0 1, isOpen_oe _ _ _, isOpen_oe _ _ _,
    (mem_oe _ _ _ _).mpr ⟨t, rfl, t.2.1, t.2.2⟩, (mem_oe _ _ _ _).mpr ⟨t', rfl, t'.2.1, t'.2.2⟩, ?_⟩
  rw [Set.disjoint_left]
  intro p hp hq
  obtain ⟨s, rfl, _, _⟩ := (mem_oe _ _ _ _).mp hp
  obtain ⟨s', hs', _, _⟩ := (mem_oe _ _ _ _).mp hq
  exact h (Point.interior.inj hs').1

theorem t2 [Finite V] : @T2Space (Point G) (graphEndTopology G) := by
  let _ : TopologicalSpace (Point G) := graphEndTopology G
  refine ⟨fun p q hpq => ?_⟩
  cases p with
  | vertex v =>
    cases q with
    | vertex w => exact sepVV v w (fun h => hpq (by rw [h]))
    | interior ed t => exact sepVI v ed t
    | endPoint ω =>
      obtain ⟨r, _⟩ := Quot.exists_rep ω
      exact (no_ray r).elim
  | interior ed t =>
    cases q with
    | vertex w =>
      obtain ⟨u, u', hu, hu', h1, h2, hd⟩ := sepVI w ed t
      exact ⟨u', u, hu', hu, h2, h1, hd.symm⟩
    | interior ed' t' =>
      by_cases hed : ed = ed'
      · subst hed
        have htt : t.val ≠ t'.val := fun h => hpq (by rw [Subtype.ext h])
        rcases lt_or_gt_of_ne htt with hlt | hgt
        · exact sepII ed t t' hlt
        · obtain ⟨u, u', hu, hu', h1, h2, hd⟩ := sepII ed t' t hgt
          exact ⟨u', u, hu', hu, h2, h1, hd.symm⟩
      · exact sepII' ed ed' t t' hed
    | endPoint ω =>
      obtain ⟨r, _⟩ := Quot.exists_rep ω
      exact (no_ray r).elim
  | endPoint ω =>
    obtain ⟨r, _⟩ := Quot.exists_rep ω
    exact (no_ray r).elim

/-! ### The walk along the cycle -/

/-- A real number as a point of the open unit interval (the value `1 / 2` out of range). -/
def mkT (t : ℝ) : OpenUnitInterval :=
  if h : 0 < t ∧ t < 1 then ⟨t, h⟩ else ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩

theorem mkT_val {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : (mkT t).val = t := by
  unfold mkT
  rw [dif_pos ⟨h0, h1⟩]

/-- The edge coordinate of the point at distance `t` from `e k` on the edge `e k`, `e (k + 1)`. -/
def par (e : ZMod n ≃ V) (k : ZMod n) (t : ℝ) : ℝ :=
  if e k < e (k + 1) then t else 1 - t

theorem par_mem (e : ZMod n ≃ V) (k : ZMod n) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    0 < par e k t ∧ par e k t < 1 := by
  unfold par
  split_ifs <;> constructor <;> linarith

theorem par_inj (e : ZMod n ≃ V) (k : ZMod n) {t t' : ℝ} (h : par e k t = par e k t') :
    t = t' := by
  unfold par at h
  split_ifs at h <;> linarith

theorem par_continuous (e : ZMod n ≃ V) (k : ZMod n) (c : ℝ) :
    Continuous (fun y : ℝ => par e k (y - c)) := by
  unfold par
  split_ifs
  · exact continuous_id.sub continuous_const
  · exact continuous_const.sub (continuous_id.sub continuous_const)

theorem mkT_par (e : ZMod n ≃ V) (c : ZMod n) {k : ℤ} {y : ℝ} (h1 : (k : ℝ) < y)
    (h2 : y < (k : ℝ) + 1) : (mkT (par e c (y - k))).val = par e c (y - k) := by
  obtain ⟨a, b⟩ := par_mem e c (t := y - k) (by linarith) (by linarith)
  exact mkT_val a b

theorem piece_open (e : ZMod n ≃ V) (c : ZMod n) (k : ℤ) {S : Set ℝ} (hS : IsOpen S) :
    IsOpen {y : ℝ | (k : ℝ) < y ∧ y < (k : ℝ) + 1 ∧ par e c (y - k) ∈ S} :=
  IsOpen.and (isOpen_lt continuous_const continuous_id)
    (IsOpen.and (isOpen_lt continuous_id continuous_const)
      (hS.preimage (par_continuous e c k)))

/-- The edge of the cycle between `e k` and `e (k + 1)`. -/
def edge (e : ZMod n ≃ V) (hadj : ∀ i : ZMod n, G.Adj (e i) (e (i + 1))) (k : ZMod n) :
    Edge G :=
  if h : e k < e (k + 1) then ⟨(e k, e (k + 1)), h, hadj k⟩
  else ⟨(e (k + 1), e k),
    lt_of_le_of_ne (not_lt.mp h) (fun h' => (hadj k).ne h'.symm), (hadj k).symm⟩

theorem edge_cases (e : ZMod n ≃ V) (hadj : ∀ i : ZMod n, G.Adj (e i) (e (i + 1)))
    (k : ZMod n) :
    (e k < e (k + 1) ∧ (edge e hadj k).val = (e k, e (k + 1)) ∧ ∀ t : ℝ, par e k t = t) ∨
    (e (k + 1) < e k ∧ (edge e hadj k).val = (e (k + 1), e k) ∧
      ∀ t : ℝ, par e k t = 1 - t) := by
  by_cases h : e k < e (k + 1)
  · left
    refine ⟨h, ?_, fun t => ?_⟩
    · unfold edge
      rw [dif_pos h]
    · unfold par
      rw [if_pos h]
  · right
    have h' : e (k + 1) < e k :=
      lt_of_le_of_ne (not_lt.mp h) (fun h' => (hadj k).ne h'.symm)
    refine ⟨h', ?_, fun t => ?_⟩
    · unfold edge
      rw [dif_neg h]
    · unfold par
      rw [if_neg h]

theorem edge_inj (e : ZMod n ≃ V) (hadj : ∀ i : ZMod n, G.Adj (e i) (e (i + 1)))
    (hn : 3 ≤ n) {k k' : ZMod n} (h : edge e hadj k = edge e hadj k') : k = k' := by
  have h2 : (2 : ZMod n) ≠ 0 := by
    intro h0
    have h0' : ((2 : ℕ) : ZMod n) = 0 := by exact_mod_cast h0
    have h3 : n ∣ 2 := (CharP.cast_eq_zero_iff (ZMod n) n 2).mp h0'
    have h4 := Nat.le_of_dvd (by norm_num) h3
    omega
  have hv := congrArg Subtype.val h
  rcases edge_cases e hadj k with ⟨_, hk, _⟩ | ⟨_, hk, _⟩ <;>
    rcases edge_cases e hadj k' with ⟨_, hk', _⟩ | ⟨_, hk', _⟩
  · rw [hk, hk'] at hv
    exact e.injective (Prod.mk.inj hv).1
  · rw [hk, hk'] at hv
    have h1 : k = k' + 1 := e.injective (Prod.mk.inj hv).1
    have h3 : k + 1 = k' := e.injective (Prod.mk.inj hv).2
    have h4 : (2 : ZMod n) = 0 := by linear_combination (-1 : ZMod n) * h1 + h3
    exact absurd h4 h2
  · rw [hk, hk'] at hv
    have h1 : k + 1 = k' := e.injective (Prod.mk.inj hv).1
    have h3 : k = k' + 1 := e.injective (Prod.mk.inj hv).2
    have h4 : (2 : ZMod n) = 0 := by linear_combination h1 - h3
    exact absurd h4 h2
  · rw [hk, hk'] at hv
    exact e.injective (Prod.mk.inj hv).2

/-- The walk along the cycle. -/
def F (e : ZMod n ≃ V) (hadj : ∀ i : ZMod n, G.Adj (e i) (e (i + 1))) (x : ℝ) : Point G :=
  if Int.fract x = 0 then Point.vertex (e ((⌊x⌋ : ℤ) : ZMod n))
  else Point.interior (edge e hadj ((⌊x⌋ : ℤ) : ZMod n))
    (mkT (par e ((⌊x⌋ : ℤ) : ZMod n) (Int.fract x)))

theorem F_vert (e : ZMod n ≃ V) (hadj : ∀ i : ZMod n, G.Adj (e i) (e (i + 1))) (k : ℤ) :
    F e hadj (k : ℝ) = Point.vertex (e (k : ZMod n)) := by
  unfold F
  rw [if_pos (Int.fract_intCast k), Int.floor_intCast]

theorem F_int (e : ZMod n ≃ V) (hadj : ∀ i : ZMod n, G.Adj (e i) (e (i + 1))) (k : ℤ)
    (y : ℝ) (h1 : (k : ℝ) < y) (h2 : y < (k : ℝ) + 1) :
    F e hadj y =
      Point.interior (edge e hadj (k : ZMod n)) (mkT (par e (k : ZMod n) (y - k))) := by
  have hf : ⌊y⌋ = k := Int.floor_eq_iff.mpr ⟨le_of_lt h1, h2⟩
  have hfr : Int.fract y = y - k := by rw [← Int.self_sub_floor, hf]
  have hne : Int.fract y ≠ 0 := by
    rw [hfr]
    intro h
    linarith
  unfold F
  rw [if_neg hne, hf, hfr]

theorem x_cases (x : ℝ) :
    (∃ k : ℤ, x = (k : ℝ)) ∨ (∃ k : ℤ, (k : ℝ) < x ∧ x < (k : ℝ) + 1) := by
  have h1 := Int.self_sub_floor x
  by_cases h : Int.fract x = 0
  · left
    exact ⟨⌊x⌋, by rw [h] at h1; linarith⟩
  · right
    have h0 : 0 < Int.fract x := lt_of_le_of_ne (Int.fract_nonneg x) (Ne.symm h)
    exact ⟨⌊x⌋, by linarith, Int.lt_floor_add_one x⟩

theorem F_periodic (e : ZMod n ≃ V) (hadj : ∀ i : ZMod n, G.Adj (e i) (e (i + 1))) :
    Function.Periodic (F e hadj) (n : ℝ) := by
  intro x
  have hk : ((⌊x + (n : ℝ)⌋ : ℤ) : ZMod n) = ((⌊x⌋ : ℤ) : ZMod n) := by
    rw [Int.floor_add_natCast]
    simp
  unfold F
  rw [Int.fract_add_natCast, hk]

theorem F_inj (e : ZMod n ≃ V) (hadj : ∀ i : ZMod n, G.Adj (e i) (e (i + 1))) (hn : 3 ≤ n)
    {x y : ℝ} (h : F e hadj x = F e hadj y) :
    ((⌊x⌋ : ℤ) : ZMod n) = ((⌊y⌋ : ℤ) : ZMod n) ∧ Int.fract x = Int.fract y := by
  unfold F at h
  by_cases hx : Int.fract x = 0
  · by_cases hy : Int.fract y = 0
    · rw [if_pos hx, if_pos hy] at h
      exact ⟨e.injective (Point.vertex.inj h), hx.trans hy.symm⟩
    · rw [if_pos hx, if_neg hy] at h
      cases h
  · by_cases hy : Int.fract y = 0
    · rw [if_neg hx, if_pos hy] at h
      cases h
    · rw [if_neg hx, if_neg hy] at h
      obtain ⟨h1, h2⟩ := Point.interior.inj h
      have hk := edge_inj e hadj hn h1
      refine ⟨hk, ?_⟩
      rw [hk] at h2
      have hx0 : 0 < Int.fract x := lt_of_le_of_ne (Int.fract_nonneg x) (Ne.symm hx)
      have hy0 : 0 < Int.fract y := lt_of_le_of_ne (Int.fract_nonneg y) (Ne.symm hy)
      have hx1 := Int.fract_lt_one x
      have hy1 := Int.fract_lt_one y
      obtain ⟨a1, a2⟩ := par_mem e ((⌊y⌋ : ℤ) : ZMod n) hx0 hx1
      obtain ⟨b1, b2⟩ := par_mem e ((⌊y⌋ : ℤ) : ZMod n) hy0 hy1
      have h3 := congrArg Subtype.val h2
      rw [mkT_val a1 a2, mkT_val b1 b2] at h3
      exact par_inj e _ h3

theorem F_continuous [Finite V] (e : ZMod n ≃ V)
    (hadj : ∀ i : ZMod n, G.Adj (e i) (e (i + 1))) :
    @Continuous ℝ (Point G) _ (graphEndTopology G) (F e hadj) := by
  refine continuous_generateFrom_iff.mpr ?_
  intro U hU
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  rcases hU with ⟨ed, a, b, rfl⟩ | ⟨v, ε, rfl⟩ | ⟨_, _, _, _, ⟨r, _⟩, _⟩
  · -- an open piece of an edge
    have hx' : F e hadj x ∈ openEdgeInterval ed a b := hx
    obtain ⟨t, ht, hat, htb⟩ := (mem_oe _ _ _ _).mp hx'
    rcases x_cases x with ⟨k, rfl⟩ | ⟨k, hk1, hk2⟩
    · rw [F_vert] at ht
      cases ht
    · rw [F_int e hadj k x hk1 hk2] at ht
      obtain ⟨h1, h2⟩ := Point.interior.inj ht
      have hmx := mkT_par e (k : ZMod n) hk1 hk2
      rw [h2] at hmx
      refine ⟨{y : ℝ | (k : ℝ) < y ∧ y < (k : ℝ) + 1 ∧
          par e (k : ZMod n) (y - k) ∈ Set.Ioo a b}, ?_,
        piece_open e _ k isOpen_Ioo, ⟨hk1, hk2, ?_⟩⟩
      · rintro y ⟨hy1, hy2, hy3⟩
        show F e hadj y ∈ openEdgeInterval ed a b
        refine (mem_oe _ _ _ _).mpr ⟨mkT (par e (k : ZMod n) (y - k)), ?_, ?_⟩
        · rw [F_int e hadj k y hy1 hy2, h1]
        · rw [mkT_par e _ hy1 hy2]
          exact hy3
      · rw [← hmx]
        exact ⟨hat, htb⟩
  · -- a neighbourhood of a vertex
    have hx' : F e hadj x ∈ vertexNeighborhood v ε := hx
    rcases x_cases x with ⟨k, rfl⟩ | ⟨k, hk1, hk2⟩
    · rw [F_vert] at hx'
      have hv : e (k : ZMod n) = v := (mem_vn_vertex _ _ _).mp hx'
      obtain ⟨km, hkmd⟩ : ∃ km : ℤ, km = k - 1 := ⟨_, rfl⟩
      have hc : (km : ℝ) = (k : ℝ) - 1 := by
        rw [hkmd]
        push_cast
        ring
      have hkm : (km : ZMod n) + 1 = (k : ZMod n) := by
        rw [hkmd]
        push_cast
        ring
      have hε1 := (ε (edge e hadj (km : ZMod n))).2
      have hε2 := (ε (edge e hadj (k : ZMod n))).2
      have hε1a : 0 < (ε (edge e hadj (km : ZMod n))).val := hε1.1
      have hε1b : (ε (edge e hadj (km : ZMod n))).val < 1 := hε1.2
      have hε2a : 0 < (ε (edge e hadj (k : ZMod n))).val := hε2.1
      have hε2b : (ε (edge e hadj (k : ZMod n))).val < 1 := hε2.2
      refine ⟨Set.Ioo ((k : ℝ) - (ε (edge e hadj (km : ZMod n))).val)
          ((k : ℝ) + (ε (edge e hadj (k : ZMod n))).val), ?_, isOpen_Ioo,
        ⟨by linarith, by linarith⟩⟩
      rintro y ⟨hy1, hy2⟩
      show F e hadj y ∈ vertexNeighborhood v ε
      rcases lt_trichotomy y (k : ℝ) with hlt | heq | hgt
      · have hy1' : (km : ℝ) < y := by linarith
        have hy2' : y < (km : ℝ) + 1 := by linarith
        rw [F_int e hadj km y hy1' hy2', mem_vn_interior]
        have hmk := mkT_par e (km : ZMod n) hy1' hy2'
        rcases edge_cases e hadj (km : ZMod n) with ⟨_, hval, hpar⟩ | ⟨_, hval, hpar⟩
        · right
          refine ⟨?_, ?_⟩
          · rw [hval]
            show e ((km : ZMod n) + 1) = v
            rw [hkm]
            exact hv
          · rw [hmk, hpar]
            linarith
        · left
          refine ⟨?_, ?_⟩
          · rw [hval]
            show e ((km : ZMod n) + 1) = v
            rw [hkm]
            exact hv
          · rw [hmk, hpar]
            linarith
      · rw [heq, F_vert]
        exact (mem_vn_vertex _ _ _).mpr hv
      · have hy2' : y < (k : ℝ) + 1 := by linarith
        rw [F_int e hadj k y hgt hy2', mem_vn_interior]
        have hmk := mkT_par e (k : ZMod n) hgt hy2'
        rcases edge_cases e hadj (k : ZMod n) with ⟨_, hval, hpar⟩ | ⟨_, hval, hpar⟩
        · left
          refine ⟨?_, ?_⟩
          · rw [hval]
            exact hv
          · rw [hmk, hpar]
            linarith
        · right
          refine ⟨?_, ?_⟩
          · rw [hval]
            exact hv
          · rw [hmk, hpar]
            linarith
    · rw [F_int e hadj k x hk1 hk2] at hx'
      have hmx := mkT_par e (k : ZMod n) hk1 hk2
      rcases (mem_vn_interior _ _ _ _).mp hx' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hmx] at h2
        refine ⟨{y : ℝ | (k : ℝ) < y ∧ y < (k : ℝ) + 1 ∧
            par e (k : ZMod n) (y - k) ∈ Set.Iio (ε (edge e hadj (k : ZMod n))).val}, ?_,
          piece_open e _ k isOpen_Iio, ⟨hk1, hk2, h2⟩⟩
        rintro y ⟨hy1, hy2, hy3⟩
        show F e hadj y ∈ vertexNeighborhood v ε
        rw [F_int e hadj k y hy1 hy2, mem_vn_interior]
        left
        refine ⟨h1, ?_⟩
        rw [mkT_par e _ hy1 hy2]
        exact hy3
      · rw [hmx] at h2
        refine ⟨{y : ℝ | (k : ℝ) < y ∧ y < (k : ℝ) + 1 ∧
            par e (k : ZMod n) (y - k) ∈ Set.Ioi (1 - (ε (edge e hadj (k : ZMod n))).val)}, ?_,
          piece_open e _ k isOpen_Ioi, ⟨hk1, hk2, h2⟩⟩
        rintro y ⟨hy1, hy2, hy3⟩
        show F e hadj y ∈ vertexNeighborhood v ε
        rw [F_int e hadj k y hy1 hy2, mem_vn_interior]
        right
        refine ⟨h1, ?_⟩
        rw [mkT_par e _ hy1 hy2]
        exact hy3
  · exact (no_ray r).elim

/-! ### The circle -/

theorem circleSphere :
    Nonempty (Circle ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  ⟨Homeomorph.subtype (p := fun x : ℂ => x ∈ Submonoid.unitSphere ℂ)
    (q := fun y : EuclideanSpace ℝ (Fin 2) => y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    Complex.orthonormalBasisOneI.repr.toHomeomorph
    (fun x => by
      show x ∈ Metric.sphere (0 : ℂ) 1 ↔
        Complex.orthonormalBasisOneI.repr x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
      rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm]
      rw [LinearIsometryEquiv.norm_map])⟩

theorem main [Finite V] (e : ZMod n ≃ V) (hadj : ∀ i : ZMod n, G.Adj (e i) (e (i + 1)))
    (hn : 3 ≤ n) : HasHamiltonCircle G := by
  let _ : TopologicalSpace (Point G) := graphEndTopology G
  have _ : T2Space (Point G) := t2
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have _ : Fact ((0 : ℝ) < (n : ℝ)) := ⟨hn0⟩
  have hcont : Continuous (F e hadj) := F_continuous e hadj
  have hper : Function.Periodic (F e hadj) (n : ℝ) := F_periodic e hadj
  have hLc : Continuous hper.lift := by
    exact hcont.quotient_liftOn' _
  have hmem : ∀ a : AddCircle (n : ℝ), hper.lift a ∈ Set.range (F e hadj) := by
    intro a
    refine QuotientAddGroup.induction_on a (fun x => ?_)
    exact ⟨x, rfl⟩
  have hφc : Continuous
      (fun a : AddCircle (n : ℝ) => (⟨hper.lift a, hmem a⟩ : Set.range (F e hadj))) :=
    hLc.subtype_mk hmem
  have hφi : Function.Injective
      (fun a : AddCircle (n : ℝ) => (⟨hper.lift a, hmem a⟩ : Set.range (F e hadj))) := by
    intro a b
    refine QuotientAddGroup.induction_on a (fun x => ?_)
    refine QuotientAddGroup.induction_on b (fun y => ?_)
    intro hab
    have h' : F e hadj x = F e hadj y := congrArg Subtype.val hab
    obtain ⟨hk, hf⟩ := F_inj e hadj hn h'
    obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ⌊x⌋ ⌊y⌋ n).mp hk
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    refine ⟨m, ?_⟩
    have hx := Int.floor_add_fract x
    have hy := Int.floor_add_fract y
    have hm' : ((⌊y⌋ : ℤ) : ℝ) - ((⌊x⌋ : ℤ) : ℝ) = (m : ℝ) * (n : ℝ) := by
      rw [mul_comm]
      exact_mod_cast hm
    rw [zsmul_eq_mul]
    linarith
  have hφs : Function.Surjective
      (fun a : AddCircle (n : ℝ) => (⟨hper.lift a, hmem a⟩ : Set.range (F e hadj))) := by
    rintro ⟨p, x, rfl⟩
    exact ⟨(x : AddCircle (n : ℝ)), rfl⟩
  have Φ : Nonempty (AddCircle (n : ℝ) ≃ₜ Set.range (F e hadj)) :=
    ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ ⟨hφi, hφs⟩) hφc⟩
  obtain ⟨Φ⟩ := Φ
  obtain ⟨cs⟩ := circleSphere
  show ∃ C : Set (Point G), (∀ v : V, Point.vertex v ∈ C) ∧
    Nonempty ((Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ≃ₜ C)
  refine ⟨Set.range (F e hadj), ?_,
    ⟨cs.symm.trans ((AddCircle.homeomorphCircle hn0.ne').symm.trans Φ)⟩⟩
  intro v
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective (e.symm v)
  exact ⟨(k : ℝ), by rw [F_vert, hk, Equiv.apply_symm_apply]⟩

end

end OMA.HamCircleAux

theorem OMA.solution :
    OMA.R_opg_hamiltonian_cycles_in_powers_of_infinite_graphs_R1.H1 := by
  intro V _ _ G h
  obtain ⟨n, hn, e, hadj⟩ := h
  exact OMA.HamCircleAux.main e hadj hn
