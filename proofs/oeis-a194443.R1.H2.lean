import OMAReductions.R_oeis_a194443_R1

namespace OMA_A194443_H2

open OMA.S_oeis_a194443

/-! ### Section 1: Basic Geometry and Graph Lemmas -/

def isUnitStep (d : ℤ × ℤ) : Prop :=
  d ≠ (0, 0) ∧ -1 ≤ d.1 ∧ d.1 ≤ 1 ∧ -1 ≤ d.2 ∧ d.2 ≤ 1

def isDiagStep (d : ℤ × ℤ) : Bool :=
  d.1 != 0 && d.2 != 0

def isUnitEdge (e : Edge) : Prop :=
  ptLe e.1 e.2 = true ∧ isUnitStep (e.2.1 - e.1.1, e.2.2 - e.1.2)

lemma bne_eq_bne {α β : Type*} [BEq α] [BEq β] [LawfulBEq α] [LawfulBEq β]
    {a b : α} {c d : β} (h : a = b ↔ c = d) : (a != b) = (c != d) := by
  by_cases hab : a = b
  · have hcd : c = d := h.mp hab
    subst hab hcd; simp
  · have hcd : c ≠ d := fun hc => hab (h.mpr hc)
    simp [bne, hab, hcd]

lemma ptLe_iff (u v : Point) :
    ptLe u v = true ↔ u.1 < v.1 ∨ (u.1 = v.1 ∧ u.2 ≤ v.2) := by
  simp [ptLe]

lemma ptLe_refl (u : Point) : ptLe u u = true := by
  simp [ptLe]

lemma ptLe_antisymm {u v : Point} (h1 : ptLe u v = true) (h2 : ptLe v u = true) : u = v := by
  rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
  rw [ptLe_iff] at h1 h2
  simp only [Prod.mk.injEq]
  omega

lemma ptLe_total (u v : Point) : ptLe u v = true ∨ ptLe v u = true := by
  rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
  simp only [ptLe_iff]
  omega

lemma ptLe_false_iff (u v : Point) :
    ptLe u v = false ↔ v.1 < u.1 ∨ (v.1 = u.1 ∧ v.2 < u.2) := by
  have h : ptLe u v = false ↔ ¬ (ptLe u v = true) := by cases ptLe u v <;> simp
  rw [h, ptLe_iff]
  omega

lemma mkEdge_ptLe (u v : Point) : ptLe (mkEdge u v).1 (mkEdge u v).2 = true := by
  unfold mkEdge
  split_ifs with h
  · exact h
  · have h' : ptLe u v = false := by cases h0 : ptLe u v <;> simp_all
    rw [ptLe_false_iff] at h'
    rw [ptLe_iff]
    simp only
    omega

lemma mkEdge_comm (u v : Point) : mkEdge u v = mkEdge v u := by
  unfold mkEdge
  by_cases h1 : ptLe u v = true
  · by_cases h2 : ptLe v u = true
    · have := ptLe_antisymm h1 h2; subst this; simp [h1]
    · simp [h1, h2]
  · have h2 : ptLe v u = true := (ptLe_total u v).resolve_left h1
    simp [h1, h2]

lemma mkEdge_eq_self {e : Edge} (h : ptLe e.1 e.2 = true) : mkEdge e.1 e.2 = e := by
  rcases e with ⟨u, v⟩
  simp [mkEdge, h]

lemma mkEdge_eq_iff {u v a b : Point} :
    mkEdge u v = mkEdge a b ↔ (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
  constructor
  · intro h
    unfold mkEdge at h
    split_ifs at h with h1 h2 h2 <;> simp only [Prod.mk.injEq] at h <;> tauto
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact mkEdge_comm u v

lemma mkEdge_endpoints (u v : Point) :
    ((mkEdge u v).1 = u ∧ (mkEdge u v).2 = v) ∨
    ((mkEdge u v).1 = v ∧ (mkEdge u v).2 = u) := by
  unfold mkEdge
  split_ifs <;> simp

lemma mkEdge_unit {v nd : Point} (hnd : isUnitStep nd) :
    isUnitEdge (mkEdge v (v.1 + nd.1, v.2 + nd.2)) := by
  refine ⟨mkEdge_ptLe _ _, ?_⟩
  rcases mkEdge_endpoints v (v.1 + nd.1, v.2 + nd.2) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  · rw [h1, h2]
    rcases v with ⟨vx, vy⟩; rcases nd with ⟨dx, dy⟩
    rcases hnd with ⟨hne, h1', h2', h3', h4'⟩
    refine ⟨?_, by omega, by omega, by omega, by omega⟩
    intro heq
    apply hne
    simp only [Prod.mk.injEq] at heq ⊢
    omega

lemma isUnitEdge_ne {e : Edge} (he : isUnitEdge e) : e.1 ≠ e.2 := by
  rcases e with ⟨⟨x1, y1⟩, ⟨x2, y2⟩⟩
  intro h
  simp only [Prod.mk.injEq] at h
  apply he.2.1
  simp only [Prod.mk.injEq]
  omega

lemma isDiag_mkEdge (u v : Point) :
    isDiag (mkEdge u v) = (u.1 != v.1 && u.2 != v.2) := by
  rcases mkEdge_endpoints u v with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [isDiag, h1, h2]
  · simp only [isDiag, h1, h2]
    congr 1
    · exact bne_eq_bne eq_comm
    · exact bne_eq_bne eq_comm

lemma isDiag_mkEdge_step (v nd : Point) :
    isDiag (mkEdge v (v.1 + nd.1, v.2 + nd.2)) = isDiagStep nd := by
  rw [isDiag_mkEdge]
  simp only [isDiagStep]
  congr 1
  · exact bne_eq_bne (by omega)
  · exact bne_eq_bne (by omega)

lemma isDiag_eq_step {e : Edge} :
    isDiag e = isDiagStep (e.2.1 - e.1.1, e.2.2 - e.1.2) := by
  simp only [isDiag, isDiagStep]
  congr 1
  · exact bne_eq_bne (by omega)
  · exact bne_eq_bne (by omega)

lemma isDiagStep_iff {d : ℤ × ℤ} : isDiagStep d = true ↔ d.1 ≠ 0 ∧ d.2 ≠ 0 := by
  simp [isDiagStep]

lemma branchDirs_spec {d nd : ℤ × ℤ} (hd : isUnitStep d) (hnd : nd ∈ branchDirs d) :
    isUnitStep nd ∧ isDiagStep nd = !isDiagStep d := by
  rcases d with ⟨dx, dy⟩
  rcases hd with ⟨hne, h1, h2, h3, h4⟩
  simp only at h1 h2 h3 h4
  unfold branchDirs at hnd
  simp only at hnd
  split_ifs at hnd with hx hy
  · subst hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
    have hdy0 : dy ≠ 0 := by intro h0; apply hne; simp [h0]
    have hdy : dy = 1 ∨ dy = -1 := by omega
    rcases hnd with rfl | rfl <;> rcases hdy with rfl | rfl <;>
      refine ⟨⟨by decide, by omega, by omega, by omega, by omega⟩, by decide⟩
  · subst hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
    have hdx : dx = 1 ∨ dx = -1 := by omega
    rcases hnd with rfl | rfl <;> rcases hdx with rfl | rfl <;>
      refine ⟨⟨by decide, by omega, by omega, by omega, by omega⟩, by decide⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
    have hdx : dx = 1 ∨ dx = -1 := by omega
    have hdy : dy = 1 ∨ dy = -1 := by omega
    rcases hnd with rfl | rfl <;> rcases hdx with rfl | rfl <;> rcases hdy with rfl | rfl <;>
      refine ⟨⟨by decide, by omega, by omega, by omega, by omega⟩, by decide⟩

lemma oppDiag_mkEdge (u v : Point) :
    oppDiag (mkEdge u v) = mkEdge (u.1, v.2) (v.1, u.2) := by
  rcases mkEdge_endpoints u v with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [oppDiag, h1, h2]
  · simp [oppDiag, h1, h2, mkEdge_comm]

lemma oppDiag_ptLe (e : Edge) : ptLe (oppDiag e).1 (oppDiag e).2 = true :=
  mkEdge_ptLe _ _

lemma oppDiag_parity {e : Edge} (he : isUnitEdge e) (hd : isDiag e = true) :
    ((oppDiag e).1.1 + (oppDiag e).1.2) % 2 = (e.1.1 + e.1.2 + 1) % 2 := by
  rcases e with ⟨⟨x1, y1⟩, ⟨x2, y2⟩⟩
  rw [isDiag_eq_step, isDiagStep_iff] at hd
  rcases he.2 with ⟨_, h1, h2, h3, h4⟩
  simp only at hd h1 h2 h3 h4
  have hdx : x2 - x1 = 1 ∨ x2 - x1 = -1 := by omega
  have hdy : y2 - y1 = 1 ∨ y2 - y1 = -1 := by omega
  unfold oppDiag
  rcases mkEdge_endpoints (x1, y2) (x2, y1) with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
  · rw [ha]; simp only; omega

lemma mem_vertices_iff (S : Finset Edge) (v : Point) :
    v ∈ vertices S ↔ ∃ e ∈ S, e.1 = v ∨ e.2 = v := by
  simp [vertices, eq_comm]

lemma mem_vertices_of_mem {S : Finset Edge} {e : Edge} (he : e ∈ S) :
    e.1 ∈ vertices S ∧ e.2 ∈ vertices S :=
  ⟨(mem_vertices_iff S e.1).mpr ⟨e, he, Or.inl rfl⟩,
   (mem_vertices_iff S e.2).mpr ⟨e, he, Or.inr rfl⟩⟩

lemma mem_vertices_of_mkEdge {S : Finset Edge} {u v : Point} (h : mkEdge u v ∈ S) :
    u ∈ vertices S ∧ v ∈ vertices S := by
  have h1 := mem_vertices_of_mem h
  rcases mkEdge_endpoints u v with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [ha, hb] at h1; exact h1
  · rw [ha, hb] at h1; exact ⟨h1.2, h1.1⟩

lemma mem_neighbors_iff {S : Finset Edge} (hS : ∀ e ∈ S, ptLe e.1 e.2 = true ∧ e.1 ≠ e.2)
    (v u : Point) :
    u ∈ neighbors S v ↔ mkEdge v u ∈ S := by
  constructor
  · intro hu
    simp only [neighbors, Finset.mem_image, Finset.mem_filter] at hu
    rcases hu with ⟨e, ⟨heS, hve⟩, heu⟩
    obtain ⟨hle, _⟩ := hS e heS
    by_cases hv1 : e.1 = v
    · simp only [hv1, ↓reduceIte] at heu
      subst hv1 heu
      rwa [mkEdge_eq_self hle]
    · simp only [hv1, ↓reduceIte] at heu
      have hv2 : e.2 = v := hve.resolve_left hv1
      subst heu hv2
      rw [mkEdge_comm, mkEdge_eq_self hle]
      exact heS
  · intro hmk
    have hne : v ≠ u := by
      intro heq; subst heq
      have := (hS _ hmk).2
      simp [mkEdge] at this
    simp only [neighbors, Finset.mem_image, Finset.mem_filter]
    refine ⟨mkEdge v u, ⟨hmk, ?_⟩, ?_⟩
    · rcases mkEdge_endpoints v u with ⟨h1, _⟩ | ⟨_, h2⟩
      · left; exact h1
      · right; exact h2
    · rcases mkEdge_endpoints v u with ⟨h1, h2⟩ | ⟨h1, _⟩
      · simp [h1, h2]
      · simp [h1, hne.symm]

lemma mem_rawCandidates_iff (S : Finset Edge) (e : Edge) :
    e ∈ rawCandidates S ↔
      ∃ v u nd, neighbors S v = {u} ∧ v ≠ (0, 0) ∧ v.1 ≤ 2 * v.2 ∧ v.2 ≤ 2 * v.1 ∧
        nd ∈ branchDirs (v.1 - u.1, v.2 - u.2) ∧ e = mkEdge v (v.1 + nd.1, v.2 + nd.2) := by
  constructor
  · intro he
    simp only [rawCandidates, Finset.mem_biUnion] at he
    rcases he with ⟨v, _hv, h⟩
    split_ifs at h with hact
    · simp only [Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset] at h
      rcases h with ⟨u, hu, nd, hnd, rfl⟩
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hact.1
      have huw : u = w := by rw [hw, Finset.mem_singleton] at hu; exact hu
      subst huw
      exact ⟨v, u, nd, hw, hact.2.1, hact.2.2.1, hact.2.2.2, hnd, rfl⟩
    · simp at h
  · rintro ⟨v, u, nd, hnbr, hne, h1, h2, hnd, rfl⟩
    have hv : v ∈ vertices S := by
      have hu : u ∈ neighbors S v := by rw [hnbr]; simp
      simp only [neighbors, Finset.mem_image, Finset.mem_filter] at hu
      rcases hu with ⟨e', ⟨he'S, hv'⟩, _⟩
      exact (mem_vertices_iff S v).mpr ⟨e', he'S, hv'⟩
    simp only [rawCandidates, Finset.mem_biUnion]
    refine ⟨v, hv, ?_⟩
    have hcard : (neighbors S v).card = 1 := by rw [hnbr]; simp
    rw [if_pos ⟨hcard, hne, h1, h2⟩]
    simp only [Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset]
    exact ⟨u, by rw [hnbr]; simp, nd, hnd, rfl⟩

lemma structureAt_step (n : ℕ) (hn : 1 ≤ n) :
    structureAt (n + 1) = step (structureAt n) := by
  cases n with
  | zero => omega
  | succ m => rfl

lemma structureAt_subset_succ (n : ℕ) : structureAt n ⊆ structureAt (n + 1) := by
  cases n with
  | zero => simp [structureAt]
  | succ m =>
    rw [structureAt_step (m + 1) (by omega), step]
    exact Finset.subset_union_left

lemma structureAt_mono {m n : ℕ} (h : m ≤ n) : structureAt m ⊆ structureAt n := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact Finset.Subset.trans ih (structureAt_subset_succ _)

lemma vertices_mono {S T : Finset Edge} (h : S ⊆ T) : vertices S ⊆ vertices T := by
  intro v hv
  rw [mem_vertices_iff] at hv ⊢
  rcases hv with ⟨e, he, hve⟩
  exact ⟨e, h he, hve⟩

lemma neighbors_mono {S T : Finset Edge} (h : S ⊆ T) (v : Point) :
    neighbors S v ⊆ neighbors T v := by
  intro u hu
  simp only [neighbors, Finset.mem_image, Finset.mem_filter] at hu ⊢
  rcases hu with ⟨e, ⟨he, hve⟩, heu⟩
  exact ⟨e, ⟨h he, hve⟩, heu⟩

lemma unitStep_of_mkEdge {v u : Point} (h : isUnitEdge (mkEdge v u)) :
    isUnitStep (v.1 - u.1, v.2 - u.2) := by
  rcases mkEdge_endpoints v u with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases h.2 with ⟨hne, a1, a2, a3, a4⟩
    rw [h1, h2] at hne a1 a2 a3 a4
    refine ⟨?_, by omega, by omega, by omega, by omega⟩
    intro heq; apply hne; simp only [Prod.mk.injEq] at heq ⊢; omega
  · rcases h.2 with ⟨hne, a1, a2, a3, a4⟩
    rw [h1, h2] at hne a1 a2 a3 a4
    exact ⟨hne, a1, a2, a3, a4⟩

lemma structureAt_unit (n : ℕ) : ∀ e ∈ structureAt n, isUnitEdge e := by
  induction n with
  | zero => intro e he; simp [structureAt] at he
  | succ m ih =>
    cases m with
    | zero =>
      intro e he
      simp only [structureAt, seed, Finset.mem_singleton] at he
      subst he
      exact mkEdge_unit (v := (0, 0)) (nd := (1, 1)) ⟨by decide, by omega, by omega, by omega, by omega⟩
    | succ k =>
      intro e he
      rw [structureAt_step (k + 1) (by omega), step, Finset.mem_union] at he
      rcases he with he | he
      · exact ih e he
      · simp only [addedEdges, freeCandidates, Finset.mem_filter] at he
        rw [mem_rawCandidates_iff] at he
        rcases he.1.1 with ⟨v, u, nd, hnbr, _, _, _, hnd, rfl⟩
        have hS : ∀ e' ∈ structureAt (k + 1), ptLe e'.1 e'.2 = true ∧ e'.1 ≠ e'.2 :=
          fun e' he' => ⟨(ih e' he').1, isUnitEdge_ne (ih e' he')⟩
        have hmk : mkEdge v u ∈ structureAt (k + 1) := by
          rw [← mem_neighbors_iff hS, hnbr]; simp
        exact mkEdge_unit (branchDirs_spec (unitStep_of_mkEdge (ih _ hmk)) hnd).1

lemma structureAt_canon (n : ℕ) :
    ∀ e ∈ structureAt n, ptLe e.1 e.2 = true ∧ e.1 ≠ e.2 :=
  fun e he => ⟨(structureAt_unit n e he).1, isUnitEdge_ne (structureAt_unit n e he)⟩

lemma mem_neighbors_structureAt (n : ℕ) (v u : Point) :
    u ∈ neighbors (structureAt n) v ↔ mkEdge v u ∈ structureAt n :=
  mem_neighbors_iff (structureAt_canon n) v u

lemma neighbors_nonempty_of_mem_vertices {S : Finset Edge}
    (hS : ∀ e ∈ S, ptLe e.1 e.2 = true ∧ e.1 ≠ e.2) {v : Point} (hv : v ∈ vertices S) :
    (neighbors S v).Nonempty := by
  rw [mem_vertices_iff] at hv
  rcases hv with ⟨e, he, hve | hve⟩
  · refine ⟨e.2, (mem_neighbors_iff hS v e.2).mpr ?_⟩
    rw [← hve, mkEdge_eq_self (hS e he).1]; exact he
  · refine ⟨e.1, (mem_neighbors_iff hS v e.1).mpr ?_⟩
    rw [← hve, mkEdge_comm, mkEdge_eq_self (hS e he).1]; exact he

lemma no_edge_both_out_wedge (n : ℕ) :
    ∀ e ∈ structureAt n, e.1.1 - 2 * e.1.2 ≤ 0 ∨ e.2.1 - 2 * e.2.2 ≤ 0 := by
  induction n with
  | zero => intro e he; simp [structureAt] at he
  | succ m ih =>
    cases m with
    | zero =>
      intro e he
      simp only [structureAt, seed, Finset.mem_singleton] at he
      subst he; left; decide
    | succ k =>
      intro e he
      rw [structureAt_step (k + 1) (by omega), step, Finset.mem_union] at he
      rcases he with he | he
      · exact ih e he
      · simp only [addedEdges, freeCandidates, Finset.mem_filter] at he
        rw [mem_rawCandidates_iff] at he
        rcases he.1.1 with ⟨v, _, nd, _, _, hv1, _, _, rfl⟩
        rcases mkEdge_endpoints v (v.1 + nd.1, v.2 + nd.2) with ⟨ha, _⟩ | ⟨_, hb⟩
        · left; rw [ha]; omega
        · right; rw [hb]; omega

/-! ### Section 2: Diagonal Swap Symmetry -/

def swapPt (p : Point) : Point := (p.2, p.1)

def swapEdge (e : Edge) : Edge := mkEdge (swapPt e.1) (swapPt e.2)

lemma swapPt_invol (p : Point) : swapPt (swapPt p) = p := by
  rcases p with ⟨x, y⟩; rfl

lemma swapEdge_mkEdge (u v : Point) :
    swapEdge (mkEdge u v) = mkEdge (swapPt u) (swapPt v) := by
  rcases mkEdge_endpoints u v with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [swapEdge, h1, h2]
  · simp [swapEdge, h1, h2, mkEdge_comm]

lemma swapEdge_invol {e : Edge} (he : ptLe e.1 e.2 = true) :
    swapEdge (swapEdge e) = e := by
  unfold swapEdge
  rw [show mkEdge (swapPt (mkEdge (swapPt e.1) (swapPt e.2)).1)
      (swapPt (mkEdge (swapPt e.1) (swapPt e.2)).2) =
      swapEdge (mkEdge (swapPt e.1) (swapPt e.2)) from rfl]
  rw [swapEdge_mkEdge, swapPt_invol, swapPt_invol, mkEdge_eq_self he]

lemma isDiag_swapEdge (e : Edge) : isDiag (swapEdge e) = isDiag e := by
  rw [swapEdge, isDiag_mkEdge]
  simp only [isDiag, swapPt, Bool.and_comm]

lemma oppDiag_swapEdge (e : Edge) : oppDiag (swapEdge e) = swapEdge (oppDiag e) := by
  rw [swapEdge, oppDiag_mkEdge, oppDiag, swapEdge_mkEdge]
  simp [swapPt, mkEdge_comm]

lemma branchDirs_swap {d : ℤ × ℤ} (hd : d ≠ (0, 0)) :
    (branchDirs (swapPt d)).toFinset = (branchDirs d).toFinset.image swapPt := by
  rcases d with ⟨dx, dy⟩
  unfold swapPt branchDirs
  simp only
  by_cases hx : dx = 0 <;> by_cases hy : dy = 0
  · exfalso; apply hd; simp [hx, hy]
  · subst hx; simp [hy]
  · subst hy; simp [hx]
  · simp [hx, hy, Finset.pair_comm]

lemma swap_neighbors {S : Finset Edge} (hS : ∀ e ∈ S, ptLe e.1 e.2 = true ∧ e.1 ≠ e.2)
    (hswap : ∀ e ∈ S, swapEdge e ∈ S) (v u : Point) :
    u ∈ neighbors S (swapPt v) ↔ swapPt u ∈ neighbors S v := by
  rw [mem_neighbors_iff hS, mem_neighbors_iff hS]
  constructor
  · intro h
    have h1 := hswap _ h
    rwa [swapEdge_mkEdge, swapPt_invol] at h1
  · intro h
    have h1 := hswap _ h
    rwa [swapEdge_mkEdge, swapPt_invol] at h1

lemma swap_neighbors_eq {S : Finset Edge} (hS : ∀ e ∈ S, ptLe e.1 e.2 = true ∧ e.1 ≠ e.2)
    (hswap : ∀ e ∈ S, swapEdge e ∈ S) (v : Point) :
    neighbors S (swapPt v) = (neighbors S v).image swapPt := by
  ext u
  simp only [Finset.mem_image]
  rw [swap_neighbors hS hswap]
  constructor
  · intro h; exact ⟨swapPt u, h, swapPt_invol u⟩
  · rintro ⟨w, hw, rfl⟩; rwa [swapPt_invol]

lemma swap_rawCandidates {S : Finset Edge} (hS : ∀ e ∈ S, ptLe e.1 e.2 = true ∧ e.1 ≠ e.2)
    (hswap : ∀ e ∈ S, swapEdge e ∈ S) (e : Edge) :
    e ∈ rawCandidates S → swapEdge e ∈ rawCandidates S := by
  intro he
  rw [mem_rawCandidates_iff] at he ⊢
  rcases he with ⟨v, u, nd, hnbr, hne, h1, h2, hnd, rfl⟩
  have hdne : (v.1 - u.1, v.2 - u.2) ≠ (0, 0) := by
    have hmk : mkEdge v u ∈ S := by rw [← mem_neighbors_iff hS, hnbr]; simp
    have hvu : v ≠ u := by
      intro h; subst h
      have := (hS _ hmk).2; simp [mkEdge] at this
    intro h0; apply hvu
    rcases v with ⟨vx, vy⟩; rcases u with ⟨ux, uy⟩
    simp only [Prod.mk.injEq] at h0 ⊢; omega
  refine ⟨swapPt v, swapPt u, swapPt nd, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [swap_neighbors_eq hS hswap, hnbr]; simp
  · intro h; apply hne; rw [← swapPt_invol v, h]; rfl
  · exact h2
  · exact h1
  · have hmem : swapPt nd ∈ (branchDirs (swapPt (v.1 - u.1, v.2 - u.2))).toFinset := by
      rw [branchDirs_swap hdne, Finset.mem_image]
      exact ⟨nd, List.mem_toFinset.mpr hnd, rfl⟩
    exact List.mem_toFinset.mp hmem
  · rw [swapEdge_mkEdge]; rfl

lemma rawCandidates_ptLe {S : Finset Edge} {e : Edge} (he : e ∈ rawCandidates S) :
    ptLe e.1 e.2 = true := by
  rw [mem_rawCandidates_iff] at he
  rcases he with ⟨_, _, _, _, _, _, _, _, rfl⟩
  exact mkEdge_ptLe _ _

lemma swap_freeCandidates {S : Finset Edge} (hS : ∀ e ∈ S, ptLe e.1 e.2 = true ∧ e.1 ≠ e.2)
    (hswap : ∀ e ∈ S, swapEdge e ∈ S) (e : Edge) :
    e ∈ freeCandidates S → swapEdge e ∈ freeCandidates S := by
  intro he
  simp only [freeCandidates, Finset.mem_filter] at he ⊢
  have hpt : ptLe e.1 e.2 = true := rawCandidates_ptLe he.1
  refine ⟨swap_rawCandidates hS hswap e he.1, ?_, ?_⟩
  · intro hmem
    apply he.2.1
    have h1 := hswap _ hmem
    rwa [swapEdge_invol hpt] at h1
  · rw [isDiag_swapEdge, oppDiag_swapEdge]
    rintro ⟨hd, hmem⟩
    apply he.2.2
    refine ⟨hd, ?_⟩
    have h1 := hswap _ hmem
    rwa [swapEdge_invol (oppDiag_ptLe e)] at h1

lemma swap_addedEdges {S : Finset Edge} (hS : ∀ e ∈ S, ptLe e.1 e.2 = true ∧ e.1 ≠ e.2)
    (hswap : ∀ e ∈ S, swapEdge e ∈ S) (e : Edge) :
    e ∈ addedEdges S → swapEdge e ∈ addedEdges S := by
  intro he
  simp only [addedEdges, Finset.mem_filter] at he ⊢
  refine ⟨swap_freeCandidates hS hswap e he.1, ?_⟩
  rintro ⟨hd, hopp⟩
  apply he.2
  rw [isDiag_swapEdge] at hd
  refine ⟨hd, ?_⟩
  have h1 := swap_freeCandidates hS hswap _ hopp
  rw [oppDiag_swapEdge, swapEdge_invol (oppDiag_ptLe e)] at h1
  exact h1

lemma swap_structureAt (n : ℕ) : ∀ e ∈ structureAt n, swapEdge e ∈ structureAt n := by
  induction n with
  | zero => intro e he; simp [structureAt] at he
  | succ m ih =>
    cases m with
    | zero =>
      intro e he
      simp only [structureAt, seed, Finset.mem_singleton] at he
      subst he
      simp [structureAt, seed, swapEdge_mkEdge, swapPt]
    | succ k =>
      intro e he
      rw [structureAt_step (k + 1) (by omega), step, Finset.mem_union] at he ⊢
      rcases he with he | he
      · left; exact ih e he
      · right; exact swap_addedEdges (structureAt_canon (k + 1)) ih e he

lemma swap_structureAt_iff (n : ℕ) {e : Edge} (he : ptLe e.1 e.2 = true) :
    e ∈ structureAt n ↔ swapEdge e ∈ structureAt n := by
  constructor
  · exact swap_structureAt n e
  · intro h; have h1 := swap_structureAt n _ h; rwa [swapEdge_invol he] at h1

lemma swap_neighbors_structureAt (n : ℕ) (v : Point) :
    neighbors (structureAt n) (swapPt v) = (neighbors (structureAt n) v).image swapPt :=
  swap_neighbors_eq (structureAt_canon n) (swap_structureAt n) v

/-! ### Section 3: Global Parity, No-Same-Stage-Crossings, and Speed Limit (Layer 1) -/

def Layer1 (n : ℕ) : Prop :=
  (∀ e ∈ structureAt n \ structureAt (n - 1), isDiag e = true ↔ n % 2 = 1) ∧
  (∀ v ∈ vertices (structureAt n) \ vertices (structureAt (n - 1)),
    (v.1 + v.2) % 2 = ((n / 2 : ℕ) : ℤ) % 2) ∧
  (∀ v ∈ vertices (structureAt n),
    0 ≤ v.1 ∧ 0 ≤ v.2 ∧ v.1 ≤ (n : ℤ) ∧ v.2 ≤ (n : ℤ) ∧
    v.1 ≤ 2 * v.2 + 3 ∧ v.2 ≤ 2 * v.1 + 3 ∧
    2 * (v.1 + v.2) ≤ 3 * (n : ℤ) + ((n % 2 : ℕ) : ℤ)) ∧
  (∀ v ∈ vertices (structureAt n),
    2 * (v.1 + v.2) = 3 * (n : ℤ) + ((n % 2 : ℕ) : ℤ) →
    v.1 ≤ 2 * v.2 - ((n % 2 : ℕ) : ℤ) ∧ v.2 ≤ 2 * v.1 - ((n % 2 : ℕ) : ℤ)) ∧
  (∀ e ∈ freeCandidates (structureAt n),
    ∃ v u nd, neighbors (structureAt n) v = {u} ∧ v ∉ vertices (structureAt (n - 1)) ∧
      v ≠ (0, 0) ∧ v.1 ≤ 2 * v.2 ∧ v.2 ≤ 2 * v.1 ∧
      nd ∈ branchDirs (v.1 - u.1, v.2 - u.2) ∧ e = mkEdge v (v.1 + nd.1, v.2 + nd.2)) ∧
  addedEdges (structureAt n) = freeCandidates (structureAt n)

lemma layer1_one : Layer1 1 := by
  have hS1 : structureAt 1 = {((0, 0), (1, 1))} := by decide
  have hV1 : vertices (structureAt 1) = {(0, 0), (1, 1)} := by decide
  have hV0 : vertices (structureAt 0) = ∅ := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    simp only [Finset.mem_sdiff, hS1, Finset.mem_singleton] at he
    rw [he.1]; decide
  · intro v hv
    simp only [Finset.mem_sdiff, hV1, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv.1 with rfl | rfl <;> decide
  · intro v hv
    simp only [hV1, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · intro v hv hwf
    simp only [hV1, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp at hwf ⊢
  · intro e he
    simp only [freeCandidates, Finset.mem_filter] at he
    rw [mem_rawCandidates_iff] at he
    rcases he.1 with ⟨v, u, nd, hnbr, hne, h1, h2, hnd, rfl⟩
    exact ⟨v, u, nd, hnbr, by simp [hV0], hne, h1, h2, hnd, rfl⟩
  · decide

lemma layer1_succ {n : ℕ} (hn : 1 ≤ n) (ih : Layer1 n) : Layer1 (n + 1) := by
  rcases ih with ⟨hdiag, hpar, hbd, hwf, hfresh, hadd⟩
  have hstep : structureAt (n + 1) = structureAt n ∪ freeCandidates (structureAt n) := by
    rw [structureAt_step n hn, step, hadd]
  have hsub : structureAt n ⊆ structureAt (n + 1) := structureAt_subset_succ n
  have hsdiff_sub : ∀ e ∈ structureAt (n + 1) \ structureAt n, e ∈ freeCandidates (structureAt n) := by
    intro e he
    rw [Finset.mem_sdiff, hstep, Finset.mem_union] at he
    exact he.1.resolve_left he.2
  have hdiag_free : ∀ e ∈ freeCandidates (structureAt n),
      isDiag e = true ↔ (n + 1) % 2 = 1 := by
    intro e he
    obtain ⟨v, u, nd, hnbr, hv_new, _, _, _, hnd, rfl⟩ := hfresh e he
    have hmk : mkEdge v u ∈ structureAt n := by
      rw [← mem_neighbors_structureAt, hnbr]; simp
    have hmk_new : mkEdge v u ∈ structureAt n \ structureAt (n - 1) := by
      rw [Finset.mem_sdiff]
      exact ⟨hmk, fun hmem => hv_new (mem_vertices_of_mkEdge hmem).1⟩
    have hd_in : isDiag (mkEdge v u) = true ↔ n % 2 = 1 := hdiag _ hmk_new
    have hstep_in : isDiagStep (v.1 - u.1, v.2 - u.2) = isDiag (mkEdge v u) := by
      rw [isDiag_mkEdge]
      simp only [isDiagStep]
      congr 1
      · exact bne_eq_bne (by omega)
      · exact bne_eq_bne (by omega)
    have hspec := branchDirs_spec (unitStep_of_mkEdge (structureAt_unit n _ hmk)) hnd
    rw [isDiag_mkEdge_step, hspec.2, hstep_in]
    cases h : isDiag (mkEdge v u)
    · simp only [Bool.not_false, true_iff]
      have : n % 2 ≠ 1 := by intro h1; have := hd_in.mpr h1; simp [h] at this
      omega
    · simp only [Bool.not_true, Bool.false_eq_true, false_iff]
      have : n % 2 = 1 := hd_in.mp h
      omega
  have hdiag' : ∀ e ∈ structureAt (n + 1) \ structureAt n, isDiag e = true ↔ (n + 1) % 2 = 1 :=
    fun e he => hdiag_free e (hsdiff_sub e he)
  have hnew_vert : ∀ w ∈ vertices (structureAt (n + 1)) \ vertices (structureAt n),
      ∃ v u nd, neighbors (structureAt n) v = {u} ∧ v ∈ vertices (structureAt n) \ vertices (structureAt (n - 1)) ∧
        v ≠ (0, 0) ∧ v.1 ≤ 2 * v.2 ∧ v.2 ≤ 2 * v.1 ∧
        isUnitStep nd ∧ (isDiagStep nd = true ↔ (n + 1) % 2 = 1) ∧
        w = (v.1 + nd.1, v.2 + nd.2) := by
    intro w hw
    rw [Finset.mem_sdiff, mem_vertices_iff] at hw
    rcases hw with ⟨⟨e, he1, hwe⟩, hw0⟩
    have he_new : e ∈ structureAt (n + 1) \ structureAt n := by
      rw [Finset.mem_sdiff]
      refine ⟨he1, fun hmem => hw0 ?_⟩
      exact (mem_vertices_iff _ _).mpr ⟨e, hmem, hwe⟩
    have he_free : e ∈ freeCandidates (structureAt n) := hsdiff_sub e he_new
    obtain ⟨v, u, nd, hnbr, hv_not, hne, h1, h2, hnd, rfl⟩ := hfresh e he_free
    have hmk : mkEdge v u ∈ structureAt n := by
      rw [← mem_neighbors_structureAt, hnbr]; simp
    have hv_in : v ∈ vertices (structureAt n) := (mem_vertices_of_mkEdge hmk).1
    have hspec := branchDirs_spec (unitStep_of_mkEdge (structureAt_unit n _ hmk)) hnd
    have hdw : w = (v.1 + nd.1, v.2 + nd.2) := by
      rcases mkEdge_endpoints v (v.1 + nd.1, v.2 + nd.2) with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rcases hwe with hwe | hwe
        · exfalso; apply hw0; rw [← hwe, ha]; exact hv_in
        · rw [← hwe, hb]
      · rcases hwe with hwe | hwe
        · rw [← hwe, ha]
        · exfalso; apply hw0; rw [← hwe, hb]; exact hv_in
    refine ⟨v, u, nd, hnbr, Finset.mem_sdiff.mpr ⟨hv_in, hv_not⟩, hne, h1, h2, hspec.1, ?_, hdw⟩
    rw [← isDiag_mkEdge_step v nd]
    exact hdiag_free _ he_free
  have hpar' : ∀ w ∈ vertices (structureAt (n + 1)) \ vertices (structureAt n),
      (w.1 + w.2) % 2 = (((n + 1) / 2 : ℕ) : ℤ) % 2 := by
    intro w hw
    obtain ⟨v, _, nd, _, hv_diff, _, _, _, hnd_u, hnd_d, rfl⟩ := hnew_vert w hw
    have hpv := hpar v hv_diff
    rcases hnd_u with ⟨hne, a1, a2, a3, a4⟩
    by_cases hodd : (n + 1) % 2 = 1
    · have hd : nd.1 ≠ 0 ∧ nd.2 ≠ 0 := isDiagStep_iff.mp (hnd_d.mpr hodd)
      simp only
      omega
    · have hd : ¬ (nd.1 ≠ 0 ∧ nd.2 ≠ 0) := by
        intro h; exact hodd (hnd_d.mp (isDiagStep_iff.mpr h))
      have hne' : nd.1 ≠ 0 ∨ nd.2 ≠ 0 := by
        by_contra h; push Not at h; apply hne; ext <;> [exact h.1; exact h.2]
      simp only
      omega
  have hbd' : ∀ w ∈ vertices (structureAt (n + 1)),
      0 ≤ w.1 ∧ 0 ≤ w.2 ∧ w.1 ≤ ((n + 1 : ℕ) : ℤ) ∧ w.2 ≤ ((n + 1 : ℕ) : ℤ) ∧
      w.1 ≤ 2 * w.2 + 3 ∧ w.2 ≤ 2 * w.1 + 3 ∧
      2 * (w.1 + w.2) ≤ 3 * ((n + 1 : ℕ) : ℤ) + (((n + 1) % 2 : ℕ) : ℤ) := by
    intro w hw
    by_cases hw0 : w ∈ vertices (structureAt n)
    · obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hbd w hw0
      refine ⟨b1, b2, by omega, by omega, b5, b6, by omega⟩
    · obtain ⟨v, _, nd, _, hv_diff, hne, h1, h2, hnd_u, hnd_d, rfl⟩ :=
        hnew_vert w (Finset.mem_sdiff.mpr ⟨hw, hw0⟩)
      obtain ⟨b1, b2, b3, b4, _, _, b7⟩ := hbd v (Finset.mem_sdiff.mp hv_diff).1
      rcases hnd_u with ⟨_, a1, a2, a3, a4⟩
      have hvpos : 1 ≤ v.1 ∧ 1 ≤ v.2 := by
        by_contra h
        have : v = (0, 0) := by
          rcases v with ⟨vx, vy⟩; simp only [Prod.mk.injEq]; omega
        exact hne this
      refine ⟨by simp; omega, by simp; omega, by simp; omega, by simp; omega,
              by simp; omega, by simp; omega, ?_⟩
      by_cases hodd : (n + 1) % 2 = 1
      · simp only; omega
      · have hd : ¬ (nd.1 ≠ 0 ∧ nd.2 ≠ 0) := by
          intro h; exact hodd (hnd_d.mp (isDiagStep_iff.mpr h))
        simp only; omega
  have hwf' : ∀ w ∈ vertices (structureAt (n + 1)),
      2 * (w.1 + w.2) = 3 * ((n + 1 : ℕ) : ℤ) + (((n + 1) % 2 : ℕ) : ℤ) →
      w.1 ≤ 2 * w.2 - (((n + 1) % 2 : ℕ) : ℤ) ∧ w.2 ≤ 2 * w.1 - (((n + 1) % 2 : ℕ) : ℤ) := by
    intro w hw heq
    have hw0 : w ∉ vertices (structureAt n) := by
      intro hmem
      have := (hbd w hmem).2.2.2.2.2.2
      omega
    obtain ⟨v, _, nd, _, hv_diff, _, h1, h2, hnd_u, hnd_d, rfl⟩ :=
      hnew_vert w (Finset.mem_sdiff.mpr ⟨hw, hw0⟩)
    have bv := (hbd v (Finset.mem_sdiff.mp hv_diff).1).2.2.2.2.2.2
    rcases hnd_u with ⟨_, a1, a2, a3, a4⟩
    by_cases hodd : (n + 1) % 2 = 1
    · have hnd11 : nd.1 = 1 ∧ nd.2 = 1 := by simp only at heq; omega
      simp only; omega
    · have hd : ¬ (nd.1 ≠ 0 ∧ nd.2 ≠ 0) := by
        intro h; exact hodd (hnd_d.mp (isDiagStep_iff.mpr h))
      have hveq : 2 * (v.1 + v.2) = 3 * (n : ℤ) + ((n % 2 : ℕ) : ℤ) := by
        simp only at heq; omega
      obtain ⟨w1, w2⟩ := hwf v (Finset.mem_sdiff.mp hv_diff).1 hveq
      simp only at heq ⊢
      omega
  have hfresh' : ∀ e ∈ freeCandidates (structureAt (n + 1)),
      ∃ v u nd, neighbors (structureAt (n + 1)) v = {u} ∧ v ∉ vertices (structureAt n) ∧
        v ≠ (0, 0) ∧ v.1 ≤ 2 * v.2 ∧ v.2 ≤ 2 * v.1 ∧
        nd ∈ branchDirs (v.1 - u.1, v.2 - u.2) ∧ e = mkEdge v (v.1 + nd.1, v.2 + nd.2) := by
    intro e he
    simp only [freeCandidates, Finset.mem_filter] at he
    rw [mem_rawCandidates_iff] at he
    rcases he.1 with ⟨v, u, nd, hnbr, hne, h1, h2, hnd, rfl⟩
    refine ⟨v, u, nd, hnbr, ?_, hne, h1, h2, hnd, rfl⟩
    intro hv_old
    have hne_old := neighbors_nonempty_of_mem_vertices (structureAt_canon n) hv_old
    have hsub_n : neighbors (structureAt n) v ⊆ {u} := by
      rw [← hnbr]; exact neighbors_mono hsub v
    have hnbr_old : neighbors (structureAt n) v = {u} := by
      rcases hne_old with ⟨w, hw⟩
      have hwu : w = u := Finset.mem_singleton.mp (hsub_n hw)
      subst hwu
      exact Finset.Subset.antisymm hsub_n (Finset.singleton_subset_iff.mpr hw)
    have hraw_old : mkEdge v (v.1 + nd.1, v.2 + nd.2) ∈ rawCandidates (structureAt n) :=
      (mem_rawCandidates_iff _ _).mpr ⟨v, u, nd, hnbr_old, hne, h1, h2, hnd, rfl⟩
    have hfree_old : mkEdge v (v.1 + nd.1, v.2 + nd.2) ∈ freeCandidates (structureAt n) := by
      simp only [freeCandidates, Finset.mem_filter]
      refine ⟨hraw_old, fun h => he.2.1 (hsub h), fun ⟨hd, hopp⟩ => he.2.2 ⟨hd, hsub hopp⟩⟩
    have hin : mkEdge v (v.1 + nd.1, v.2 + nd.2) ∈ structureAt (n + 1) := by
      rw [hstep, Finset.mem_union]; right; exact hfree_old
    exact he.2.1 hin
  have hadd' : addedEdges (structureAt (n + 1)) = freeCandidates (structureAt (n + 1)) := by
    apply Finset.Subset.antisymm
    · exact Finset.filter_subset _ _
    · intro e he
      simp only [addedEdges, Finset.mem_filter]
      refine ⟨he, ?_⟩
      rintro ⟨hd, hopp⟩
      have hpar_edge : ∀ e' ∈ freeCandidates (structureAt (n + 1)), isDiag e' = true →
          (e'.1.1 + e'.1.2) % 2 = (((n + 1) / 2 : ℕ) : ℤ) % 2 ∧ isUnitEdge e' := by
        intro e' he' hd'
        obtain ⟨v, u, nd, hnbr, hv_new, _, _, _, hnd, rfl⟩ := hfresh' e' he'
        have hmk : mkEdge v u ∈ structureAt (n + 1) := by
          rw [← mem_neighbors_structureAt, hnbr]; simp
        have hv_in : v ∈ vertices (structureAt (n + 1)) := (mem_vertices_of_mkEdge hmk).1
        have hpv := hpar' v (Finset.mem_sdiff.mpr ⟨hv_in, hv_new⟩)
        have hspec := branchDirs_spec (unitStep_of_mkEdge (structureAt_unit (n + 1) _ hmk)) hnd
        have hunit := mkEdge_unit (v := v) hspec.1
        rw [isDiag_mkEdge_step, isDiagStep_iff] at hd'
        rcases hspec.1 with ⟨_, a1, a2, a3, a4⟩
        refine ⟨?_, hunit⟩
        rcases mkEdge_endpoints v (v.1 + nd.1, v.2 + nd.2) with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
        · rw [ha]; omega
      obtain ⟨hp1, hu1⟩ := hpar_edge e he hd
      have hd_opp : isDiag (oppDiag e) = true := by
        rw [oppDiag, isDiag_mkEdge]
        simp only [isDiag, Bool.and_eq_true] at hd ⊢
        exact ⟨hd.1, (bne_eq_bne eq_comm).trans hd.2⟩
      obtain ⟨hp2, _⟩ := hpar_edge (oppDiag e) hopp hd_opp
      have hopp_p := oppDiag_parity hu1 hd
      omega
  have hsub1 : n + 1 - 1 = n := Nat.add_sub_cancel n 1
  refine ⟨?_, ?_, hbd', hwf', ?_, hadd'⟩
  · rw [hsub1]; exact hdiag'
  · rw [hsub1]; exact hpar'
  · rw [hsub1]; exact hfresh'

lemma layer1_all (n : ℕ) (hn : 1 ≤ n) : Layer1 n := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => exact layer1_one
    | succ k => exact layer1_succ (by omega) (ih (by omega))

lemma addedEdges_eq_freeCandidates (n : ℕ) (hn : 1 ≤ n) :
    addedEdges (structureAt n) = freeCandidates (structureAt n) :=
  (layer1_all n hn).2.2.2.2.2

lemma structureAt_step_free (n : ℕ) (hn : 1 ≤ n) :
    structureAt (n + 1) = structureAt n ∪ freeCandidates (structureAt n) := by
  rw [structureAt_step n hn, step, addedEdges_eq_freeCandidates n hn]

lemma structureAt_bounds (n : ℕ) (v : Point) (hv : v ∈ vertices (structureAt n)) :
    0 ≤ v.1 ∧ 0 ≤ v.2 ∧ v.1 ≤ (n : ℤ) ∧ v.2 ≤ (n : ℤ) ∧
    v.1 ≤ 2 * v.2 + 3 ∧ v.2 ≤ 2 * v.1 + 3 ∧
    2 * (v.1 + v.2) ≤ 3 * (n : ℤ) + ((n % 2 : ℕ) : ℤ) := by
  cases n with
  | zero => simp [structureAt, vertices] at hv
  | succ m => exact (layer1_all (m + 1) (by omega)).2.2.1 v hv

lemma structureAt_wf_wedge (n : ℕ) (hn : 1 ≤ n) (v : Point) (hv : v ∈ vertices (structureAt n))
    (hwf : 2 * (v.1 + v.2) = 3 * (n : ℤ) + ((n % 2 : ℕ) : ℤ)) :
    v.1 ≤ 2 * v.2 - ((n % 2 : ℕ) : ℤ) ∧ v.2 ≤ 2 * v.1 - ((n % 2 : ℕ) : ℤ) :=
  (layer1_all n hn).2.2.2.1 v hv hwf

lemma structureAt_diag_parity (n : ℕ) (hn : 1 ≤ n) (e : Edge)
    (he : e ∈ structureAt n \ structureAt (n - 1)) :
    isDiag e = true ↔ n % 2 = 1 :=
  (layer1_all n hn).1 e he

lemma origin_neighbors_subset (n : ℕ) :
    ∀ u ∈ neighbors (structureAt n) (0, 0), u = (1, 1) := by
  induction n with
  | zero => intro u hu; simp [structureAt, neighbors] at hu
  | succ m ih =>
    cases m with
    | zero =>
      intro u hu
      rw [mem_neighbors_structureAt] at hu
      have hS1 : structureAt 1 = {mkEdge (0, 0) (1, 1)} := rfl
      rw [hS1, Finset.mem_singleton, mkEdge_eq_iff] at hu
      rcases hu with ⟨_, rfl⟩ | ⟨h1, _⟩
      · rfl
      · simp at h1
    | succ k =>
      intro u hu
      rw [mem_neighbors_structureAt, structureAt_step_free (k + 1) (by omega), Finset.mem_union] at hu
      rcases hu with hold | hnew
      · exact ih u ((mem_neighbors_structureAt (k + 1) (0, 0) u).mpr hold)
      · simp only [freeCandidates, Finset.mem_filter] at hnew
        rw [mem_rawCandidates_iff] at hnew
        rcases hnew.1 with ⟨v, w, nd, hnbr, hv0, hv1, hv2, hnd, heq⟩
        have hmk : mkEdge v w ∈ structureAt (k + 1) := by
          rw [← mem_neighbors_structureAt, hnbr]; simp
        have hspec := branchDirs_spec (unitStep_of_mkEdge (structureAt_unit (k + 1) _ hmk)) hnd
        have hv_bd := structureAt_bounds (k + 1) v (mem_vertices_of_mkEdge hmk).1
        rw [mkEdge_eq_iff] at heq
        rcases heq with ⟨hv_eq, _⟩ | ⟨hw_eq, huv⟩
        · exfalso; exact hv0 hv_eq.symm
        · exfalso
          subst huv
          rcases hspec.1 with ⟨_, a1, a2, a3, a4⟩
          have hu11 : u = (1, 1) := by
            rcases u with ⟨ux, uy⟩
            simp only [Prod.mk.injEq] at hw_eq hv0 hv1 hv2 hv_bd ⊢
            have : ¬ (ux = 0 ∧ uy = 0) := fun h => hv0 (by ext <;> [exact h.1; exact h.2])
            omega
          rw [hu11] at hnew
          apply hnew.2.1
          exact structureAt_mono (by omega : 1 ≤ k + 1) (by simp [structureAt, seed])

/-! ### Section 4: The Staircase Theorem and No-Gap Wedge Lemma -/

lemma neighbors_even_staircase (i : ℕ) (hi : 1 ≤ i)
    (hmem : mkEdge (2 * (i : ℤ) - 1, (i : ℤ)) (2 * (i : ℤ), (i : ℤ)) ∈ structureAt (2 * i)) :
    neighbors (structureAt (2 * i)) (2 * (i : ℤ), (i : ℤ)) = {(2 * (i : ℤ) - 1, (i : ℤ))} := by
  have hnot : (2 * (i : ℤ), (i : ℤ)) ∉ vertices (structureAt (2 * i - 1)) := by
    intro h
    have hb := (structureAt_bounds (2 * i - 1) _ h).2.2.2.2.2.2
    omega
  ext u
  rw [Finset.mem_singleton, mem_neighbors_structureAt]
  constructor
  · intro hmk
    have hnew : mkEdge (2 * (i : ℤ), (i : ℤ)) u ∈ structureAt (2 * i) \ structureAt (2 * i - 1) := by
      rw [Finset.mem_sdiff]
      exact ⟨hmk, fun hold => hnot (mem_vertices_of_mkEdge hold).1⟩
    have hnd_even : isDiag (mkEdge (2 * (i : ℤ), (i : ℤ)) u) = false := by
      have hd := structureAt_diag_parity (2 * i) (by omega) _ hnew
      cases h : isDiag (mkEdge (2 * (i : ℤ), (i : ℤ)) u)
      · rfl
      · exfalso; have := hd.mp h; omega
    have hfree : mkEdge (2 * (i : ℤ), (i : ℤ)) u ∈ freeCandidates (structureAt (2 * i - 1)) := by
      rw [Finset.mem_sdiff, show 2 * i = (2 * i - 1) + 1 by omega,
          structureAt_step_free (2 * i - 1) (by omega), Finset.mem_union] at hnew
      exact hnew.1.resolve_left hnew.2
    obtain ⟨v, w, _, hnbr, _, _, _, _, _, heq⟩ := (layer1_all (2 * i - 1) (by omega)).2.2.2.2.1 _ hfree
    have hv_in : v ∈ vertices (structureAt (2 * i - 1)) := by
      have hmk' : mkEdge v w ∈ structureAt (2 * i - 1) := by rw [← mem_neighbors_structureAt, hnbr]; simp
      exact (mem_vertices_of_mkEdge hmk').1
    have huv : u = v := by
      rw [mkEdge_eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exfalso; apply hnot; rw [h1]; exact hv_in
      · exact h2
    subst huv
    have hu_bd := (structureAt_bounds (2 * i - 1) u hv_in).2.2.2.2.2.2
    have hu_step := unitStep_of_mkEdge (structureAt_unit (2 * i) _ hmk)
    rw [isDiag_mkEdge] at hnd_even
    have haxis : (2 * (i : ℤ) = u.1 ∨ (i : ℤ) = u.2) := by
      by_contra h; push Not at h
      simp [h.1, h.2] at hnd_even
    rcases hu_step with ⟨_, a1, a2, a3, a4⟩
    simp only at a1 a2 a3 a4
    rcases haxis with hx | hy
    · have hu2 : u.2 = (i : ℤ) - 1 := by omega
      have hwf_u : 2 * (u.1 + u.2) = 3 * ((2 * i - 1 : ℕ) : ℤ) + (((2 * i - 1) % 2 : ℕ) : ℤ) := by omega
      have hw := (structureAt_wf_wedge (2 * i - 1) (by omega) u hv_in hwf_u).1
      omega
    · rcases u with ⟨ux, uy⟩
      simp only [Prod.mk.injEq] at hy ⊢
      omega
  · rintro rfl
    rw [mkEdge_comm]
    exact hmem

lemma neighbors_odd_staircase (i : ℕ)
    (hmem : mkEdge (2 * (i : ℤ), (i : ℤ)) (2 * (i : ℤ) + 1, (i : ℤ) + 1) ∈ structureAt (2 * i + 1)) :
    neighbors (structureAt (2 * i + 1)) (2 * (i : ℤ) + 1, (i : ℤ) + 1) = {(2 * (i : ℤ), (i : ℤ))} := by
  have hnot : (2 * (i : ℤ) + 1, (i : ℤ) + 1) ∉ vertices (structureAt (2 * i)) := by
    intro h
    have hb := (structureAt_bounds (2 * i) _ h).2.2.2.2.2.2
    omega
  ext u
  rw [Finset.mem_singleton, mem_neighbors_structureAt]
  constructor
  · intro hmk
    cases i with
    | zero =>
      have hS1 : structureAt 1 = {mkEdge (0, 0) (1, 1)} := rfl
      simp only [Nat.cast_zero, mul_zero, zero_add] at hmk ⊢
      rw [hS1, Finset.mem_singleton, mkEdge_eq_iff] at hmk
      rcases hmk with ⟨h1, _⟩ | ⟨_, h2⟩
      · exfalso; simp at h1
      · exact h2
    | succ k =>
      have hnew : mkEdge (2 * ((k + 1 : ℕ) : ℤ) + 1, ((k + 1 : ℕ) : ℤ) + 1) u ∈
          structureAt (2 * (k + 1) + 1) \ structureAt (2 * (k + 1)) := by
        rw [Finset.mem_sdiff]
        exact ⟨hmk, fun hold => hnot (mem_vertices_of_mkEdge hold).1⟩
      have hfree : mkEdge (2 * ((k + 1 : ℕ) : ℤ) + 1, ((k + 1 : ℕ) : ℤ) + 1) u ∈
          freeCandidates (structureAt (2 * (k + 1))) := by
        rw [Finset.mem_sdiff, structureAt_step_free (2 * (k + 1)) (by omega), Finset.mem_union] at hnew
        exact hnew.1.resolve_left hnew.2
      obtain ⟨v, w, _, hnbr, _, _, _, _, _, heq⟩ :=
        (layer1_all (2 * (k + 1)) (by omega)).2.2.2.2.1 _ hfree
      have hv_in : v ∈ vertices (structureAt (2 * (k + 1))) := by
        have hmk' : mkEdge v w ∈ structureAt (2 * (k + 1)) := by
          rw [← mem_neighbors_structureAt, hnbr]; simp
        exact (mem_vertices_of_mkEdge hmk').1
      have huv : u = v := by
        rw [mkEdge_eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exfalso; apply hnot; rw [h1]; exact hv_in
        · exact h2
      subst huv
      have hu_bd := (structureAt_bounds (2 * (k + 1)) u hv_in).2.2.2.2.2.2
      have hu_step := unitStep_of_mkEdge (structureAt_unit (2 * (k + 1) + 1) _ hmk)
      rcases hu_step with ⟨_, a1, a2, a3, a4⟩
      rcases u with ⟨ux, uy⟩
      simp only [Prod.mk.injEq] at a1 a2 a3 a4 ⊢
      omega
  · rintro rfl
    rw [mkEdge_comm]
    exact hmem

lemma staircase_all (i : ℕ) :
    mkEdge (2 * (i : ℤ), (i : ℤ)) (2 * (i : ℤ) + 1, (i : ℤ) + 1) ∈ structureAt (2 * i + 1) ∧
    mkEdge (2 * (i : ℤ) + 1, (i : ℤ) + 1) (2 * (i : ℤ) + 2, (i : ℤ) + 1) ∈ structureAt (2 * i + 2) ∧
    (1 ≤ i → mkEdge (2 * (i : ℤ), (i : ℤ)) (2 * (i : ℤ) + 1, (i : ℤ) - 1) ∈ structureAt (2 * i + 1)) := by
  induction i with
  | zero =>
    refine ⟨by decide, by decide, by omega⟩
  | succ m ih =>
    obtain ⟨_, hhoriz, _⟩ := ih
    have hmem_in : mkEdge (2 * ((m + 1 : ℕ) : ℤ) - 1, ((m + 1 : ℕ) : ℤ))
        (2 * ((m + 1 : ℕ) : ℤ), ((m + 1 : ℕ) : ℤ)) ∈ structureAt (2 * (m + 1)) := by
      have heq1 : (2 * ((m + 1 : ℕ) : ℤ) - 1, ((m + 1 : ℕ) : ℤ)) = (2 * (m : ℤ) + 1, (m : ℤ) + 1) := by
        simp only [Prod.mk.injEq]; push_cast; omega
      have heq2 : (2 * ((m + 1 : ℕ) : ℤ), ((m + 1 : ℕ) : ℤ)) = (2 * (m : ℤ) + 2, (m : ℤ) + 1) := by
        simp only [Prod.mk.injEq]; push_cast; omega
      rw [heq1, heq2, show 2 * (m + 1) = 2 * m + 2 by omega]
      exact hhoriz
    have hnbr_even := neighbors_even_staircase (m + 1) (by omega) hmem_in
    have hstep_even : ∀ nd ∈ branchDirs (1, 0),
        mkEdge (2 * ((m + 1 : ℕ) : ℤ), ((m + 1 : ℕ) : ℤ))
          (2 * ((m + 1 : ℕ) : ℤ) + nd.1, ((m + 1 : ℕ) : ℤ) + nd.2) ∈ structureAt (2 * (m + 1) + 1) := by
      intro nd hnd
      rw [structureAt_step_free (2 * (m + 1)) (by omega), Finset.mem_union]
      right
      simp only [freeCandidates, Finset.mem_filter]
      refine ⟨?_, ?_, ?_⟩
      · rw [mem_rawCandidates_iff]
        refine ⟨(2 * ((m + 1 : ℕ) : ℤ), ((m + 1 : ℕ) : ℤ)),
                (2 * ((m + 1 : ℕ) : ℤ) - 1, ((m + 1 : ℕ) : ℤ)), nd, hnbr_even,
                by simp only [ne_eq, Prod.mk.injEq]; omega,
                by simp only; omega, by simp only; omega, ?_, rfl⟩
        convert hnd using 2; simp only [Prod.mk.injEq]; omega
      · intro hin
        have hv_in := (mem_vertices_of_mkEdge hin).2
        have hnd' : nd = (1, 1) ∨ nd = (1, -1) := by
          simp [branchDirs] at hnd; exact hnd
        rcases hnd' with rfl | rfl
        · have hb := (structureAt_bounds (2 * (m + 1)) _ hv_in).2.2.2.2.2.2
          simp only at hb; omega
        · have hb := (structureAt_bounds (2 * (m + 1)) _ hv_in).2.2.1
          simp only at hb; omega
      · rintro ⟨_, hopp⟩
        rw [oppDiag_mkEdge] at hopp
        have hnd' : nd = (1, 1) ∨ nd = (1, -1) := by
          simp [branchDirs] at hnd; exact hnd
        have hv_opp : (2 * ((m + 1 : ℕ) : ℤ) + 1, ((m + 1 : ℕ) : ℤ)) ∈
            vertices (structureAt (2 * (m + 1))) := by
          rcases hnd' with rfl | rfl <;> exact (mem_vertices_of_mkEdge hopp).2
        have hb := (structureAt_bounds (2 * (m + 1)) _ hv_opp).2.2.2.2.2.2
        simp only at hb; omega
    have hdiag_cur : mkEdge (2 * ((m + 1 : ℕ) : ℤ), ((m + 1 : ℕ) : ℤ))
        (2 * ((m + 1 : ℕ) : ℤ) + 1, ((m + 1 : ℕ) : ℤ) + 1) ∈ structureAt (2 * (m + 1) + 1) :=
      hstep_even (1, 1) (by decide)
    have htooth_cur : mkEdge (2 * ((m + 1 : ℕ) : ℤ), ((m + 1 : ℕ) : ℤ))
        (2 * ((m + 1 : ℕ) : ℤ) + 1, ((m + 1 : ℕ) : ℤ) - 1) ∈ structureAt (2 * (m + 1) + 1) := by
      simpa [sub_eq_add_neg] using hstep_even (1, -1) (by decide)
    have hnbr_odd := neighbors_odd_staircase (m + 1) hdiag_cur
    have hhoriz_cur : mkEdge (2 * ((m + 1 : ℕ) : ℤ) + 1, ((m + 1 : ℕ) : ℤ) + 1)
        (2 * ((m + 1 : ℕ) : ℤ) + 2, ((m + 1 : ℕ) : ℤ) + 1) ∈ structureAt (2 * (m + 1) + 2) := by
      rw [show 2 * (m + 1) + 2 = (2 * (m + 1) + 1) + 1 by omega,
          structureAt_step_free (2 * (m + 1) + 1) (by omega), Finset.mem_union]
      right
      simp only [freeCandidates, Finset.mem_filter]
      refine ⟨?_, ?_, ?_⟩
      · rw [mem_rawCandidates_iff]
        refine ⟨(2 * ((m + 1 : ℕ) : ℤ) + 1, ((m + 1 : ℕ) : ℤ) + 1),
                (2 * ((m + 1 : ℕ) : ℤ), ((m + 1 : ℕ) : ℤ)), (1, 0), hnbr_odd,
                by simp only [ne_eq, Prod.mk.injEq]; omega,
                by simp only; omega, by simp only; omega, ?_, ?_⟩
        · have : (2 * ((m + 1 : ℕ) : ℤ) + 1 - 2 * ((m + 1 : ℕ) : ℤ),
                  ((m + 1 : ℕ) : ℤ) + 1 - ((m + 1 : ℕ) : ℤ)) = (1, 1) := by
            simp only [Prod.mk.injEq]; omega
          rw [this]; decide
        · apply congrArg (mkEdge _); ext <;> dsimp only <;> omega
      · intro hin
        have hv_in := (mem_vertices_of_mkEdge hin).2
        have hb := (structureAt_bounds (2 * (m + 1) + 1) _ hv_in).2.2.2.2.2.2
        simp only at hb; omega
      · rintro ⟨hd, _⟩
        rw [isDiag_mkEdge] at hd
        simp at hd
    exact ⟨hdiag_cur, hhoriz_cur, fun _ => htooth_cur⟩

lemma card_neighbors_even_staircase_ge_two (i j : ℕ) (hi : 1 ≤ i) (hj : 2 * i + 1 ≤ j) :
    2 ≤ (neighbors (structureAt j) (2 * (i : ℤ), (i : ℤ))).card := by
  have h1 : (2 * (i : ℤ) + 1, (i : ℤ) + 1) ∈ neighbors (structureAt j) (2 * (i : ℤ), (i : ℤ)) := by
    rw [mem_neighbors_structureAt]
    exact structureAt_mono hj (staircase_all i).1
  have h2 : (2 * (i : ℤ) + 1, (i : ℤ) - 1) ∈ neighbors (structureAt j) (2 * (i : ℤ), (i : ℤ)) := by
    rw [mem_neighbors_structureAt]
    exact structureAt_mono hj ((staircase_all i).2.2 hi)
  have hne : (2 * (i : ℤ) + 1, (i : ℤ) + 1) ≠ (2 * (i : ℤ) + 1, (i : ℤ) - 1) := by
    intro h; simp only [Prod.mk.injEq] at h; omega
  have hsub : {(2 * (i : ℤ) + 1, (i : ℤ) + 1), (2 * (i : ℤ) + 1, (i : ℤ) - 1)} ⊆
      neighbors (structureAt j) (2 * (i : ℤ), (i : ℤ)) := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  calc 2 = ({(2 * (i : ℤ) + 1, (i : ℤ) + 1), (2 * (i : ℤ) + 1, (i : ℤ) - 1)} : Finset Point).card := by
        rw [Finset.card_pair hne]
    _ ≤ (neighbors (structureAt j) (2 * (i : ℤ), (i : ℤ))).card := Finset.card_le_card hsub

lemma card_neighbors_odd_staircase_ge_two (i j : ℕ) (hj : 2 * i + 2 ≤ j) :
    2 ≤ (neighbors (structureAt j) (2 * (i : ℤ) + 1, (i : ℤ) + 1)).card := by
  have h1 : (2 * (i : ℤ), (i : ℤ)) ∈ neighbors (structureAt j) (2 * (i : ℤ) + 1, (i : ℤ) + 1) := by
    rw [mem_neighbors_structureAt, mkEdge_comm]
    exact structureAt_mono (by omega) (staircase_all i).1
  have h2 : (2 * (i : ℤ) + 2, (i : ℤ) + 1) ∈ neighbors (structureAt j) (2 * (i : ℤ) + 1, (i : ℤ) + 1) := by
    rw [mem_neighbors_structureAt]
    exact structureAt_mono hj (staircase_all i).2.1
  have hne : (2 * (i : ℤ), (i : ℤ)) ≠ (2 * (i : ℤ) + 2, (i : ℤ) + 1) := by
    intro h; simp only [Prod.mk.injEq] at h; omega
  have hsub : {(2 * (i : ℤ), (i : ℤ)), (2 * (i : ℤ) + 2, (i : ℤ) + 1)} ⊆
      neighbors (structureAt j) (2 * (i : ℤ) + 1, (i : ℤ) + 1) := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  calc 2 = ({(2 * (i : ℤ), (i : ℤ)), (2 * (i : ℤ) + 2, (i : ℤ) + 1)} : Finset Point).card := by
        rw [Finset.card_pair hne]
    _ ≤ (neighbors (structureAt j) (2 * (i : ℤ) + 1, (i : ℤ) + 1)).card := Finset.card_le_card hsub

lemma active_even_staircase_unique {n : ℕ} {i : ℕ} (hi : 1 ≤ i) {u : Point}
    (hnbr : neighbors (structureAt n) (2 * (i : ℤ), (i : ℤ)) = {u}) :
    n = 2 * i ∧ u = (2 * (i : ℤ) - 1, (i : ℤ)) := by
  have hmk : mkEdge (2 * (i : ℤ), (i : ℤ)) u ∈ structureAt n := by
    rw [← mem_neighbors_structureAt, hnbr]; simp
  have hv_in : (2 * (i : ℤ), (i : ℤ)) ∈ vertices (structureAt n) := (mem_vertices_of_mkEdge hmk).1
  have hge : 2 * i ≤ n := by
    have hb := (structureAt_bounds n _ hv_in).2.2.2.2.2.2
    omega
  have hle : n ≤ 2 * i := by
    by_contra h
    have hcard := card_neighbors_even_staircase_ge_two i n hi (by omega)
    rw [hnbr, Finset.card_singleton] at hcard; omega
  have hn_eq : n = 2 * i := by omega
  subst hn_eq
  have hmem_in : mkEdge (2 * (i : ℤ) - 1, (i : ℤ)) (2 * (i : ℤ), (i : ℤ)) ∈ structureAt (2 * i) := by
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    have h1 := (staircase_all m).2.1
    have heq1 : (2 * ((m + 1 : ℕ) : ℤ) - 1, ((m + 1 : ℕ) : ℤ)) = (2 * (m : ℤ) + 1, (m : ℤ) + 1) := by
      simp only [Prod.mk.injEq]; push_cast; omega
    have heq2 : (2 * ((m + 1 : ℕ) : ℤ), ((m + 1 : ℕ) : ℤ)) = (2 * (m : ℤ) + 2, (m : ℤ) + 1) := by
      simp only [Prod.mk.injEq]; push_cast; omega
    rw [heq1, heq2, show 2 * (m + 1) = 2 * m + 2 by omega]
    exact h1
  have hne := neighbors_even_staircase i hi hmem_in
  rw [hnbr, Finset.singleton_inj] at hne
  exact ⟨rfl, hne⟩

lemma active_odd_staircase_unique {n : ℕ} {i : ℕ} {u : Point}
    (hnbr : neighbors (structureAt n) (2 * (i : ℤ) + 1, (i : ℤ) + 1) = {u}) :
    n = 2 * i + 1 ∧ u = (2 * (i : ℤ), (i : ℤ)) := by
  have hmk : mkEdge (2 * (i : ℤ) + 1, (i : ℤ) + 1) u ∈ structureAt n := by
    rw [← mem_neighbors_structureAt, hnbr]; simp
  have hv_in : (2 * (i : ℤ) + 1, (i : ℤ) + 1) ∈ vertices (structureAt n) := (mem_vertices_of_mkEdge hmk).1
  have hge : 2 * i + 1 ≤ n := by
    have hb := (structureAt_bounds n _ hv_in).2.2.2.2.2.2
    omega
  have hle : n ≤ 2 * i + 1 := by
    by_contra h
    have hcard := card_neighbors_odd_staircase_ge_two i n (by omega)
    rw [hnbr, Finset.card_singleton] at hcard; omega
  have hn_eq : n = 2 * i + 1 := by omega
  subst hn_eq
  have hne := neighbors_odd_staircase i (staircase_all i).1
  rw [hnbr, Finset.singleton_inj] at hne
  exact ⟨rfl, hne⟩

lemma no_gap_wedge (n : ℕ) (v : Point) (hv : v ∈ vertices (structureAt n)) :
    v.1 - 2 * v.2 ≠ 1 ∧ v.1 - 2 * v.2 ≠ 2 := by
  induction n generalizing v with
  | zero => simp [structureAt, vertices] at hv
  | succ m ih =>
    cases m with
    | zero =>
      have hV1 : vertices (structureAt 1) = {(0, 0), (1, 1)} := by decide
      rw [hV1] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> omega
    | succ k =>
      by_cases hv0 : v ∈ vertices (structureAt (k + 1))
      · exact ih v hv0
      · rw [mem_vertices_iff] at hv
        rcases hv with ⟨e, he, hve⟩
        have he_new : e ∈ structureAt (k + 2) \ structureAt (k + 1) := by
          rw [Finset.mem_sdiff]
          exact ⟨he, fun hold => hv0 ((mem_vertices_iff _ _).mpr ⟨e, hold, hve⟩)⟩
        have he_free : e ∈ freeCandidates (structureAt (k + 1)) := by
          rw [Finset.mem_sdiff, structureAt_step_free (k + 1) (by omega), Finset.mem_union] at he_new
          exact he_new.1.resolve_left he_new.2
        have he_f := he_free
        simp only [freeCandidates, Finset.mem_filter] at he_f
        rw [mem_rawCandidates_iff] at he_f
        rcases he_f.1 with ⟨p, u, nd, hnbr, hne, h1, h2, hnd, rfl⟩
        have hmk : mkEdge p u ∈ structureAt (k + 1) := by
          rw [← mem_neighbors_structureAt, hnbr]; simp
        have hp_in : p ∈ vertices (structureAt (k + 1)) := (mem_vertices_of_mkEdge hmk).1
        have hv_eq : v = (p.1 + nd.1, p.2 + nd.2) := by
          rcases mkEdge_endpoints p (p.1 + nd.1, p.2 + nd.2) with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · rcases hve with hve | hve
            · exfalso; apply hv0; rw [← hve, ha]; exact hp_in
            · rw [← hve, hb]
          · rcases hve with hve | hve
            · rw [← hve, ha]
            · exfalso; apply hv0; rw [← hve, hb]; exact hp_in
        subst hv_eq
        have hspec := branchDirs_spec (unitStep_of_mkEdge (structureAt_unit (k + 1) _ hmk)) hnd
        rcases hspec.1 with ⟨_, a1, a2, a3, a4⟩
        have hp_bd := structureAt_bounds (k + 1) p hp_in
        have hp_pos : 1 ≤ p.1 ∧ 1 ≤ p.2 := by
          by_contra h
          have : p = (0, 0) := by rcases p with ⟨px, py⟩; simp only [Prod.mk.injEq]; omega
          exact hne this
        by_cases hg0 : p.1 - 2 * p.2 = 0
        · obtain ⟨i, hi⟩ : ∃ i : ℕ, p.2 = (i : ℤ) := ⟨p.2.toNat, by omega⟩
          have hp_eq : p = (2 * (i : ℤ), (i : ℤ)) := by
            rcases p with ⟨px, py⟩; simp only [Prod.mk.injEq] at hi ⊢; omega
          rw [hp_eq] at hnbr
          obtain ⟨_, hu_eq⟩ := active_even_staircase_unique (by omega) hnbr
          rw [hp_eq, hu_eq] at hnd
          have hnd' : nd = (1, 1) ∨ nd = (1, -1) := by
            have : (2 * (i : ℤ) - (2 * (i : ℤ) - 1), (i : ℤ) - (i : ℤ)) = (1, 0) := by
              simp only [Prod.mk.injEq]; omega
            rw [this] at hnd; simp [branchDirs] at hnd; exact hnd
          rcases hnd' with rfl | rfl <;> simp <;> omega
        · by_cases hg1 : p.1 - 2 * p.2 = -1
          · obtain ⟨i, hi⟩ : ∃ i : ℕ, p.2 - 1 = (i : ℤ) := ⟨(p.2 - 1).toNat, by omega⟩
            have hp_eq : p = (2 * (i : ℤ) + 1, (i : ℤ) + 1) := by
              rcases p with ⟨px, py⟩; simp only [Prod.mk.injEq] at hi ⊢; omega
            rw [hp_eq] at hnbr
            obtain ⟨_, hu_eq⟩ := active_odd_staircase_unique hnbr
            rw [hp_eq, hu_eq] at hnd
            have hnd' : nd = (1, 0) ∨ nd = (0, 1) := by
              have : (2 * (i : ℤ) + 1 - 2 * (i : ℤ), (i : ℤ) + 1 - (i : ℤ)) = (1, 1) := by
                simp only [Prod.mk.injEq]; omega
              rw [this] at hnd; simp [branchDirs] at hnd; exact hnd
            rcases hnd' with rfl | rfl <;> simp <;> omega
          · by_cases hg2 : p.1 - 2 * p.2 = -2
            · constructor
              · intro heq1
                have hnd1 : nd = (1, -1) := by
                  rcases nd with ⟨nx, ny⟩; simp only [Prod.mk.injEq] at heq1 a1 a2 a3 a4 ⊢; omega
                subst hnd1
                obtain ⟨i, hi⟩ : ∃ i : ℕ, p.2 - 1 = (i : ℤ) := ⟨(p.2 - 1).toNat, by omega⟩
                have hp_eq : p = (2 * (i : ℤ), (i : ℤ) + 1) := by
                  rcases p with ⟨px, py⟩; simp only [Prod.mk.injEq] at hi ⊢; omega
                have hdiag_e : isDiag (mkEdge p (p.1 + (1, -1).1, p.2 + (1, -1).2)) = true := by
                  rw [isDiag_mkEdge_step]; decide
                have hk_even : (k + 2) % 2 = 1 :=
                  (structureAt_diag_parity (k + 2) (by omega) _ he_new).mp hdiag_e
                have hle_i : 2 * i + 1 ≤ k + 1 := by
                  have hb := hp_bd.2.2.2.2.2.2
                  rw [hp_eq] at hb; dsimp only at hb
                  have hmod0 : (k + 1) % 2 = 0 := by omega
                  rw [hmod0] at hb
                  omega
                have hopp_in : oppDiag (mkEdge p (p.1 + (1, -1).1, p.2 + (1, -1).2)) ∈ structureAt (k + 1) := by
                  rw [oppDiag_mkEdge, hp_eq]
                  have heq_opp : mkEdge (2 * (i : ℤ), (i : ℤ) + 1 + -1) (2 * (i : ℤ) + 1, (i : ℤ) + 1) =
                      mkEdge (2 * (i : ℤ), (i : ℤ)) (2 * (i : ℤ) + 1, (i : ℤ) + 1) := by
                    congr 1; ext <;> omega
                  exact heq_opp ▸ structureAt_mono hle_i (staircase_all i).1
                exact he_f.2.2 ⟨hdiag_e, hopp_in⟩
              · simp; omega
            · simp; omega

lemma no_gap_wedge_sym (n : ℕ) (v : Point) (hv : v ∈ vertices (structureAt n)) :
    v.2 - 2 * v.1 ≠ 1 ∧ v.2 - 2 * v.1 ≠ 2 := by
  have hv' : swapPt v ∈ vertices (structureAt n) := by
    rw [mem_vertices_iff] at hv ⊢
    rcases hv with ⟨e, he, hve⟩
    refine ⟨swapEdge e, swap_structureAt n e he, ?_⟩
    rcases mkEdge_endpoints (swapPt e.1) (swapPt e.2) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases hve with hve | hve
      · left; rw [swapEdge, h1, hve]
      · right; rw [swapEdge, h2, hve]
    · rcases hve with hve | hve
      · right; rw [swapEdge, h2, hve]
      · left; rw [swapEdge, h1, hve]
  exact no_gap_wedge n (swapPt v) hv'

lemma two_pow_eq_double (k : ℕ) (hk : 1 ≤ k) : 2 ^ k = 2 * 2 ^ (k - 1) := by
  conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']

lemma top_unique (k : ℕ) (hk : 1 ≤ k) (v : Point) (hv : v ∈ vertices (structureAt (2 ^ k)))
    (hy : v.2 = ((2 ^ k : ℕ) : ℤ)) :
    v = (((2 ^ (k - 1) : ℕ) : ℤ), ((2 ^ k : ℕ) : ℤ)) := by
  have hM : 2 ^ k = 2 * 2 ^ (k - 1) := two_pow_eq_double k hk
  have hM_int : ((2 ^ k : ℕ) : ℤ) = 2 * ((2 ^ (k - 1) : ℕ) : ℤ) := by exact_mod_cast hM
  have hb := structureAt_bounds (2 ^ k) v hv
  have hng := no_gap_wedge_sym (2 ^ k) v hv
  have heven : (2 ^ k) % 2 = 0 := by rw [hM]; omega
  rcases v with ⟨vx, vy⟩
  simp only at hy hb hng
  simp only [Prod.mk.injEq]
  omega

lemma top_neighbors (k : ℕ) (hk : 1 ≤ k) :
    neighbors (structureAt (2 ^ k)) (((2 ^ (k - 1) : ℕ) : ℤ), ((2 ^ k : ℕ) : ℤ)) =
      {(((2 ^ (k - 1) : ℕ) : ℤ), ((2 ^ k : ℕ) : ℤ) - 1)} := by
  have hM : 2 ^ k = 2 * 2 ^ (k - 1) := two_pow_eq_double k hk
  have hM_int : ((2 ^ k : ℕ) : ℤ) = 2 * ((2 ^ (k - 1) : ℕ) : ℤ) := by exact_mod_cast hM
  have hhpos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
  have hmem : mkEdge (2 * ((2 ^ (k - 1) : ℕ) : ℤ) - 1, ((2 ^ (k - 1) : ℕ) : ℤ))
      (2 * ((2 ^ (k - 1) : ℕ) : ℤ), ((2 ^ (k - 1) : ℕ) : ℤ)) ∈ structureAt (2 * 2 ^ (k - 1)) := by
    obtain ⟨m, hm⟩ : ∃ m, 2 ^ (k - 1) = m + 1 := ⟨2 ^ (k - 1) - 1, by omega⟩
    rw [hm]
    have h1 := (staircase_all m).2.1
    have heq1 : (2 * ((m + 1 : ℕ) : ℤ) - 1, ((m + 1 : ℕ) : ℤ)) = (2 * (m : ℤ) + 1, (m : ℤ) + 1) := by
      simp only [Prod.mk.injEq]; push_cast; omega
    have heq2 : (2 * ((m + 1 : ℕ) : ℤ), ((m + 1 : ℕ) : ℤ)) = (2 * (m : ℤ) + 2, (m : ℤ) + 1) := by
      simp only [Prod.mk.injEq]; push_cast; omega
    rw [heq1, heq2, show 2 * (m + 1) = 2 * m + 2 by omega]
    exact h1
  have hev := neighbors_even_staircase (2 ^ (k - 1)) hhpos hmem
  rw [← hM] at hev
  have hsw := swap_neighbors_structureAt (2 ^ k) (2 * ((2 ^ (k - 1) : ℕ) : ℤ), ((2 ^ (k - 1) : ℕ) : ℤ))
  rw [hev] at hsw
  simp only [Finset.image_singleton, swapPt] at hsw
  have hp1 : (((2 ^ (k - 1) : ℕ) : ℤ), 2 * ((2 ^ (k - 1) : ℕ) : ℤ)) =
      (((2 ^ (k - 1) : ℕ) : ℤ), ((2 ^ k : ℕ) : ℤ)) := by
    ext
    · rfl
    · exact hM_int.symm
  have hp2 : (((2 ^ (k - 1) : ℕ) : ℤ), 2 * ((2 ^ (k - 1) : ℕ) : ℤ) - 1) =
      (((2 ^ (k - 1) : ℕ) : ℤ), ((2 ^ k : ℕ) : ℤ) - 1) := by
    ext
    · rfl
    · dsimp only; omega
  rw [hp1, hp2] at hsw
  exact hsw

/-! ### Section 5: Shift Lemmas, Wavefront Dichotomy, Copy Lemma, and Outer Induction -/

def shiftPt (c d : ℤ) (p : Point) : Point := (p.1 + c, p.2 + d)

def shiftEdge (c d : ℤ) (e : Edge) : Edge := (shiftPt c d e.1, shiftPt c d e.2)

lemma shiftEdge_ptLe (c d : ℤ) (u v : Point) :
    ptLe (shiftPt c d u) (shiftPt c d v) = ptLe u v := by
  by_cases h : ptLe u v = true
  · rw [h]; rw [ptLe_iff] at h ⊢; simp only [shiftPt]; omega
  · have hf : ptLe u v = false := by cases h0 : ptLe u v <;> simp_all
    rw [hf]; rw [ptLe_false_iff] at hf ⊢; simp only [shiftPt]; omega

lemma shiftEdge_mkEdge (c d : ℤ) (u v : Point) :
    shiftEdge c d (mkEdge u v) = mkEdge (shiftPt c d u) (shiftPt c d v) := by
  unfold mkEdge
  rw [shiftEdge_ptLe]
  split_ifs <;> rfl

lemma shiftEdge_isDiag (c d : ℤ) (e : Edge) :
    isDiag (shiftEdge c d e) = isDiag e := by
  simp only [isDiag, shiftEdge, shiftPt]
  congr 1
  · exact bne_eq_bne (by omega)
  · exact bne_eq_bne (by omega)

lemma shiftEdge_oppDiag (c d : ℤ) (e : Edge) :
    oppDiag (shiftEdge c d e) = shiftEdge c d (oppDiag e) := by
  unfold oppDiag
  rw [shiftEdge_mkEdge]
  rfl

lemma shiftEdge_cancel (c d : ℤ) (e : Edge) :
    shiftEdge (-c) (-d) (shiftEdge c d e) = e := by
  rcases e with ⟨⟨a, b⟩, ⟨p, q⟩⟩
  simp [shiftEdge, shiftPt]

lemma shiftEdge_cancel' (c d : ℤ) (e : Edge) :
    shiftEdge c d (shiftEdge (-c) (-d) e) = e := by
  rcases e with ⟨⟨a, b⟩, ⟨p, q⟩⟩
  simp [shiftEdge, shiftPt]

lemma shiftEdge_injective (c d : ℤ) : Function.Injective (shiftEdge c d) := by
  intro e1 e2 h
  have := congrArg (shiftEdge (-c) (-d)) h
  simpa [shiftEdge_cancel] using this

lemma mem_image_shiftEdge (c d : ℤ) (S : Finset Edge) (e : Edge) :
    e ∈ S.image (shiftEdge c d) ↔ shiftEdge (-c) (-d) e ∈ S := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨e0, he0, rfl⟩; rwa [shiftEdge_cancel]
  · intro h; exact ⟨shiftEdge (-c) (-d) e, h, shiftEdge_cancel' c d e⟩

def WF (k : ℕ) : Prop :=
  ∀ r : ℤ, 1 ≤ r → r < ((2 ^ (k - 1) : ℕ) : ℤ) →
    2 ≤ (neighbors (structureAt (2 ^ k)) (((2 ^ (k - 1) : ℕ) : ℤ) + r, ((2 ^ k : ℕ) : ℤ) - r)).card

lemma wf_dichotomy (k : ℕ) (hk : 1 ≤ k) (hWF : WF k) :
    ∀ j : ℕ, 1 ≤ j → ∀ v ∈ vertices (structureAt (2 ^ k + j)),
      2 * (v.1 + v.2) = 3 * ((2 ^ k + j : ℕ) : ℤ) + (((2 ^ k + j) % 2 : ℕ) : ℤ) →
      (v.1 - ((2 ^ (k - 1) : ℕ) : ℤ)) - 2 * (v.2 - ((2 ^ k : ℕ) : ℤ)) ≤ -((j % 2 : ℕ) : ℤ) ∨
      v.2 - ((2 ^ k : ℕ) : ℤ) ≤ (j : ℤ) - ((2 ^ (k - 1) : ℕ) : ℤ) := by
  have hM : 2 ^ k = 2 * 2 ^ (k - 1) := two_pow_eq_double k hk
  have hM_int : ((2 ^ k : ℕ) : ℤ) = 2 * ((2 ^ (k - 1) : ℕ) : ℤ) := by exact_mod_cast hM
  have hM_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hMeven : (2 ^ k) % 2 = 0 := by rw [hM]; omega
  intro j hj
  induction j with
  | zero => omega
  | succ m ih =>
    intro v hv hwf_v
    have hmod_succ : (2 ^ k + (m + 1)) % 2 = (m + 1) % 2 := by omega
    have hmod_m : (2 ^ k + m) % 2 = m % 2 := by omega
    have hcast_succ : ((2 ^ k + (m + 1) : ℕ) : ℤ) = ((2 ^ k : ℕ) : ℤ) + (m : ℤ) + 1 := by push_cast; omega
    have hcast_m : ((2 ^ k + m : ℕ) : ℤ) = ((2 ^ k : ℕ) : ℤ) + (m : ℤ) := by push_cast; omega
    have hv_not : v ∉ vertices (structureAt (2 ^ k + m)) := by
      intro hold
      have hb := (structureAt_bounds (2 ^ k + m) v hold).2.2.2.2.2.2
      rw [hcast_m, hmod_m] at hb
      rw [hcast_succ, hmod_succ] at hwf_v
      omega
    rw [mem_vertices_iff] at hv
    rcases hv with ⟨e, he, hve⟩
    have he_new : e ∈ structureAt (2 ^ k + m + 1) \ structureAt (2 ^ k + m) := by
      rw [Finset.mem_sdiff]
      exact ⟨by rwa [Nat.add_assoc], fun hold => hv_not ((mem_vertices_iff _ _).mpr ⟨e, hold, hve⟩)⟩
    have he_free : e ∈ freeCandidates (structureAt (2 ^ k + m)) := by
      rw [Finset.mem_sdiff, structureAt_step_free (2 ^ k + m) (by omega), Finset.mem_union] at he_new
      exact he_new.1.resolve_left he_new.2
    have he_f := he_free
    simp only [freeCandidates, Finset.mem_filter] at he_f
    rw [mem_rawCandidates_iff] at he_f
    rcases he_f.1 with ⟨p, u, nd, hnbr, _, _, _, hnd, rfl⟩
    have hmk : mkEdge p u ∈ structureAt (2 ^ k + m) := by
      rw [← mem_neighbors_structureAt, hnbr]; simp
    have hp_in : p ∈ vertices (structureAt (2 ^ k + m)) := (mem_vertices_of_mkEdge hmk).1
    have hv_eq : v = (p.1 + nd.1, p.2 + nd.2) := by
      rcases mkEdge_endpoints p (p.1 + nd.1, p.2 + nd.2) with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rcases hve with hve | hve
        · exfalso; apply hv_not; rw [← hve, ha]; exact hp_in
        · rw [← hve, hb]
      · rcases hve with hve | hve
        · rw [← hve, ha]
        · exfalso; apply hv_not; rw [← hve, hb]; exact hp_in
    subst hv_eq
    have hspec := branchDirs_spec (unitStep_of_mkEdge (structureAt_unit (2 ^ k + m) _ hmk)) hnd
    rcases hspec.1 with ⟨_, a1, a2, a3, a4⟩
    have hdiag_e : isDiagStep nd = true ↔ (m + 1) % 2 = 1 := by
      rw [← isDiag_mkEdge_step p nd]
      have hdp := structureAt_diag_parity (2 ^ k + m + 1) (by omega) _ he_new
      have : (2 ^ k + m + 1) % 2 = (m + 1) % 2 := by omega
      rwa [this] at hdp
    have hp_bd := structureAt_bounds (2 ^ k + m) p hp_in
    rw [hcast_m, hmod_m] at hp_bd
    rw [hcast_succ, hmod_succ] at hwf_v
    simp only at hwf_v
    have hp_wf : 2 * (p.1 + p.2) = 3 * ((2 ^ k + m : ℕ) : ℤ) + (((2 ^ k + m) % 2 : ℕ) : ℤ) := by
      rw [hcast_m, hmod_m]
      by_cases hodd : (m + 1) % 2 = 1
      · omega
      · have hd : ¬ (nd.1 ≠ 0 ∧ nd.2 ≠ 0) := fun h => hodd (hdiag_e.mp (isDiagStep_iff.mpr h))
        omega
    cases m with
    | zero =>
      have hp_sum : p.1 + p.2 = ((2 ^ k : ℕ) : ℤ) + ((2 ^ (k - 1) : ℕ) : ℤ) := by
        rw [hcast_m, hmod_m] at hp_wf; simp only [Nat.cast_zero, add_zero, Nat.zero_mod] at hp_wf; omega
      have hnd11 : nd.1 = 1 ∧ nd.2 = 1 := by omega
      simp only [Nat.cast_zero, add_zero] at hp_bd
      by_cases hpx : p.1 = ((2 ^ (k - 1) : ℕ) : ℤ)
      · left; simp only; omega
      · by_cases hpx2 : p.1 = ((2 ^ k : ℕ) : ℤ)
        · right; simp only; omega
        · exfalso
          have hr1 : 1 ≤ p.1 - ((2 ^ (k - 1) : ℕ) : ℤ) := by omega
          have hr2 : p.1 - ((2 ^ (k - 1) : ℕ) : ℤ) < ((2 ^ (k - 1) : ℕ) : ℤ) := by omega
          have hcard := hWF (p.1 - ((2 ^ (k - 1) : ℕ) : ℤ)) hr1 hr2
          have hpeq : (((2 ^ (k - 1) : ℕ) : ℤ) + (p.1 - ((2 ^ (k - 1) : ℕ) : ℤ)),
              ((2 ^ k : ℕ) : ℤ) - (p.1 - ((2 ^ (k - 1) : ℕ) : ℤ))) = p := by
            rcases p with ⟨px, py⟩; simp only [Prod.mk.injEq] at hp_sum ⊢; omega
          rw [hpeq] at hcard
          rw [Nat.add_zero] at hnbr
          rw [hnbr, Finset.card_singleton] at hcard
          omega
    | succ m' =>
      have hp_dich := ih (by omega) p hp_in hp_wf
      rw [hcast_m, hmod_m] at hp_wf
      rcases hp_dich with hL | hR
      · left
        by_cases hodd : (m' + 1 + 1) % 2 = 1
        · have hmod_m' : (m' + 1) % 2 = 0 := by omega
          rw [hmod_m'] at hp_wf hL
          have hnd11 : nd.1 = 1 ∧ nd.2 = 1 := by omega
          dsimp only; omega
        · have hd : ¬ (nd.1 ≠ 0 ∧ nd.2 ≠ 0) := fun h => hodd (hdiag_e.mp (isDiagStep_iff.mpr h))
          have hmod_m' : (m' + 1) % 2 = 1 := by omega
          have hmod_s : (m' + 1 + 1) % 2 = 0 := by omega
          rw [hmod_m'] at hp_wf hL
          rw [hmod_s] at hwf_v ⊢
          have hsum : nd.1 + nd.2 = 1 := by omega
          have h0 : nd.1 = 0 ∨ nd.2 = 0 := by
            by_cases hx : nd.1 = 0
            · exact Or.inl hx
            · right; by_contra hy; exact hd ⟨hx, hy⟩
          have hdiff : nd.1 - 2 * nd.2 ≤ 1 := by rcases h0 with h0 | h0 <;> omega
          dsimp only; linarith
      · right
        have hsucc : ((m' + 1 + 1 : ℕ) : ℤ) = ((m' + 1 : ℕ) : ℤ) + 1 := by omega
        dsimp only; linarith

def CopyInv (k j : ℕ) : Prop :=
  let h : ℤ := ((2 ^ (k - 1) : ℕ) : ℤ)
  let M : ℤ := ((2 ^ k : ℕ) : ℤ)
  (structureAt j).image (shiftEdge h M) ⊆ structureAt (2 ^ k + j) ∧
  (∀ e ∈ structureAt (2 ^ k + j) \ (structureAt j).image (shiftEdge h M),
    shiftEdge (-h) (-M) e ∉ structureAt (2 ^ k)) ∧
  (∀ e ∈ structureAt (2 ^ k + j) \ (structureAt j).image (shiftEdge h M),
    ∀ p ∈ ({e.1, e.2} : Finset Point),
      h ≤ p.1 → M ≤ p.2 →
      (p.1 - h) - 2 * (p.2 - M) ≥ -1 ∧
      ((p.1 - h) - 2 * (p.2 - M) ≤ 0 →
        (p.1 - h = 0 ∧ p.2 - M = 0) ∨
        (j = 2 ^ k ∧ p.1 - h = M ∧ p.2 - M = h) ∨
        (∃ i : ℕ, 1 ≤ i ∧ 2 * i + 1 ≤ j ∧ p.1 - h = 2 * (i : ℤ) ∧ p.2 - M = (i : ℤ)) ∨
        (∃ i : ℕ, 2 * i + 2 ≤ j ∧ p.1 - h = 2 * (i : ℤ) + 1 ∧ p.2 - M = (i : ℤ) + 1)))

lemma copyInv_one (k : ℕ) (hk : 1 ≤ k) : CopyInv k 1 := by
  have hM : 2 ^ k = 2 * 2 ^ (k - 1) := two_pow_eq_double k hk
  have hM_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  set h : ℤ := ((2 ^ (k - 1) : ℕ) : ℤ)
  set M : ℤ := ((2 ^ k : ℕ) : ℤ)
  have hh_pos : (1 : ℤ) ≤ h := by change (1 : ℤ) ≤ ((2 ^ (k - 1) : ℕ) : ℤ); exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ (k - 1))
  have hM_int : M = 2 * h := by change ((2 ^ k : ℕ) : ℤ) = 2 * ((2 ^ (k - 1) : ℕ) : ℤ); exact_mod_cast hM
  have hS1 : structureAt 1 = {mkEdge (0, 0) (1, 1)} := rfl
  have htop := top_neighbors k hk
  have hseed_in : shiftEdge h M (mkEdge (0, 0) (1, 1)) ∈ structureAt (2 ^ k + 1) := by
    rw [structureAt_step_free (2 ^ k) hM_pos, Finset.mem_union]
    right
    simp only [freeCandidates, Finset.mem_filter]
    rw [shiftEdge_mkEdge]
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_rawCandidates_iff]
      refine ⟨(h, M), (h, M - 1), (1, 1), htop,
              by simp only [ne_eq, Prod.mk.injEq]; omega,
              by dsimp only; omega, by dsimp only; omega, ?_, ?_⟩
      · have : (h - h, M - (M - 1)) = (0, 1) := by ext <;> dsimp only <;> omega
        rw [this]; decide
      · congr 1 <;> (ext <;> simp only [shiftPt] <;> omega)
    · intro hin
      have hv := (mem_vertices_of_mkEdge hin).2
      have hb := (structureAt_bounds (2 ^ k) _ hv).2.2.2.1
      simp only [shiftPt] at hb; omega
    · rintro ⟨_, hopp⟩
      rw [oppDiag_mkEdge] at hopp
      have hv := (mem_vertices_of_mkEdge hopp).1
      have hb := (structureAt_bounds (2 ^ k) _ hv).2.2.2.1
      simp only [shiftPt] at hb; omega
  have hsub1 : (structureAt 1).image (shiftEdge h M) ⊆ structureAt (2 ^ k + 1) := by
    rw [hS1, Finset.image_singleton, Finset.singleton_subset_iff]
    exact hseed_in
  have hE1 : ∀ e ∈ structureAt (2 ^ k + 1) \ (structureAt 1).image (shiftEdge h M),
      shiftEdge (-h) (-M) e ∉ structureAt (2 ^ k) ∧
      (∀ p ∈ ({e.1, e.2} : Finset Point), h ≤ p.1 → M ≤ p.2 → p.2 = M) := by
    intro e he
    rw [Finset.mem_sdiff, structureAt_step_free (2 ^ k) hM_pos, Finset.mem_union] at he
    rcases he with ⟨heM | heF, heNotL⟩
    · have hpt_e : ∀ p ∈ ({e.1, e.2} : Finset Point), p.2 ≤ M ∧ (p.2 = M → p = (h, M)) := by
        intro p hp
        have hpin : p ∈ vertices (structureAt (2 ^ k)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl
          · exact (mem_vertices_of_mem heM).1
          · exact (mem_vertices_of_mem heM).2
        exact ⟨(structureAt_bounds (2 ^ k) p hpin).2.2.2.1, top_unique k hk p hpin⟩
      have hne := isUnitEdge_ne (structureAt_unit (2 ^ k) e heM)
      refine ⟨?_, ?_⟩
      · intro hun
        have hb1 := (structureAt_bounds (2 ^ k) _ (mem_vertices_of_mem hun).1).2.1
        have hb2 := (structureAt_bounds (2 ^ k) _ (mem_vertices_of_mem hun).2).2.1
        simp only [shiftEdge, shiftPt] at hb1 hb2
        have h1eq := (hpt_e e.1 (by simp)).2 (by have := (hpt_e e.1 (by simp)).1; omega)
        have h2eq := (hpt_e e.2 (by simp)).2 (by have := (hpt_e e.2 (by simp)).1; omega)
        exact hne (h1eq.trans h2eq.symm)
      · intro p hp _ hpM
        have := (hpt_e p hp).1; omega
    · simp only [freeCandidates, Finset.mem_filter] at heF
      rw [mem_rawCandidates_iff] at heF
      rcases heF.1 with ⟨v, u, nd, hnbr, _, _, _, hnd, rfl⟩
      have hmk : mkEdge v u ∈ structureAt (2 ^ k) := by
        rw [← mem_neighbors_structureAt, hnbr]; simp
      have hv_in : v ∈ vertices (structureAt (2 ^ k)) := (mem_vertices_of_mkEdge hmk).1
      have hvy := (structureAt_bounds (2 ^ k) v hv_in).2.2.2.1
      by_cases hvtop : v.2 = M
      · have hveq := top_unique k hk v hv_in hvtop
        rw [hveq] at hnbr hnd
        rw [htop, Finset.singleton_inj] at hnbr
        subst hnbr
        have hnd' : nd = (1, 1) ∨ nd = (-1, 1) := by
          have : (h - h, M - (M - 1)) = (0, 1) := by simp only [Prod.mk.injEq]; omega
          rw [this] at hnd; simp [branchDirs] at hnd; exact hnd
        rcases hnd' with rfl | rfl
        · exfalso; apply heNotL
          rw [hS1, Finset.image_singleton, Finset.mem_singleton, shiftEdge_mkEdge, hveq]
          congr 1 <;> (ext <;> simp only [shiftPt] <;> omega)
        · refine ⟨?_, ?_⟩
          · intro hun
            rw [shiftEdge_mkEdge] at hun
            have hb := (structureAt_bounds (2 ^ k) _ (mem_vertices_of_mkEdge hun).2).1
            rw [hveq] at hb; simp only [shiftPt] at hb; omega
          · intro p hp hp1 hp2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp
            rcases mkEdge_endpoints v (v.1 + (-1, 1).1, v.2 + (-1, 1).2) with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · rcases hp with rfl | rfl
              · rw [ha, hveq]
              · rw [hb, hveq] at hp1; dsimp only at hp1; omega
            · rcases hp with rfl | rfl
              · rw [ha, hveq] at hp1; dsimp only at hp1; omega
              · rw [hb, hveq]
      · have hspec := branchDirs_spec (unitStep_of_mkEdge (structureAt_unit (2 ^ k) _ hmk)) hnd
        rcases hspec.1 with ⟨_, a1, a2, a3, a4⟩
        refine ⟨?_, ?_⟩
        · intro hun
          rw [shiftEdge_mkEdge] at hun
          have hb := (structureAt_bounds (2 ^ k) _ (mem_vertices_of_mkEdge hun).1).2.1
          simp [shiftPt] at hb; omega
        · intro p hp _ hp2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases mkEdge_endpoints v (v.1 + nd.1, v.2 + nd.2) with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · rcases hp with rfl | rfl
            · rw [ha] at hp2; omega
            · rw [hb] at hp2 ⊢; simp at hp2 ⊢; omega
          · rcases hp with rfl | rfl
            · rw [ha] at hp2 ⊢; simp at hp2 ⊢; omega
            · rw [hb] at hp2; omega
  refine ⟨hsub1, fun e he => (hE1 e he).1, fun e he p hp hp1 hp2 => ?_⟩
  have hpy := (hE1 e he).2 p hp hp1 hp2
  refine ⟨by omega, fun hle => Or.inl ⟨by omega, by omega⟩⟩

lemma copyInv_succ (k j : ℕ) (hk : 1 ≤ k) (hWF : WF k) (hj1 : 1 ≤ j) (hjlt : j < 2 ^ k)
    (ih : CopyInv k j) : CopyInv k (j + 1) := by
  have hM : 2 ^ k = 2 * 2 ^ (k - 1) := two_pow_eq_double k hk
  have hM_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hMeven : (2 ^ k) % 2 = 0 := by rw [hM]; omega
  set h : ℤ := ((2 ^ (k - 1) : ℕ) : ℤ)
  set M : ℤ := ((2 ^ k : ℕ) : ℤ)
  have hh_pos : (1 : ℤ) ≤ h := by change (1 : ℤ) ≤ ((2 ^ (k - 1) : ℕ) : ℤ); exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ (k - 1))
  have hM_int : M = 2 * h := by change ((2 ^ k : ℕ) : ℤ) = 2 * ((2 ^ (k - 1) : ℕ) : ℤ); exact_mod_cast hM
  have hjlt_int : (j : ℤ) < M := by change (j : ℤ) < ((2 ^ k : ℕ) : ℤ); exact_mod_cast hjlt
  rcases ih with ⟨hsub, hdisj, hpt⟩
  set Lj := (structureAt j).image (shiftEdge h M)
  set Lj1 := (structureAt (j + 1)).image (shiftEdge h M)
  -- Helper A: every active tip of S_j shifts to an active tip of S_{M+j} with shifted unique neighbor
  have hactive_shift : ∀ v u : Point,
      neighbors (structureAt j) v = {u} → v ≠ (0, 0) → v.1 ≤ 2 * v.2 → v.2 ≤ 2 * v.1 →
      neighbors (structureAt (2 ^ k + j)) (shiftPt h M v) = {shiftPt h M u} := by
    intro v u hnbr hv0 hv1 hv2
    have hmk : mkEdge v u ∈ structureAt j := by rw [← mem_neighbors_structureAt, hnbr]; simp
    have hv_bd := structureAt_bounds j v (mem_vertices_of_mkEdge hmk).1
    have hv_pos : 1 ≤ v.1 ∧ 1 ≤ v.2 := by
      by_contra hc
      have : v = (0, 0) := by rcases v with ⟨vx, vy⟩; simp only [Prod.mk.injEq]; omega
      exact hv0 this
    have hnotE : ∀ e ∈ structureAt (2 ^ k + j) \ Lj, shiftPt h M v ∉ ({e.1, e.2} : Finset Point) := by
      intro e he hmem
      have hcond := (hpt e he (shiftPt h M v) hmem
        (by dsimp only [shiftPt]; omega) (by dsimp only [shiftPt]; omega)).2
        (by dsimp only [shiftPt]; omega)
      dsimp only [shiftPt] at hcond
      rcases hcond with ⟨h0, _⟩ | ⟨hj_eq, _, _⟩ | ⟨i, hi1, hi_le, hx, hy⟩ | ⟨i, hi_le, hx, hy⟩
      · omega
      · omega
      · have hveq : v = (2 * (i : ℤ), (i : ℤ)) := by rcases v with ⟨vx, vy⟩; simp only [Prod.mk.injEq]; omega
        have hcard := card_neighbors_even_staircase_ge_two i j hi1 hi_le
        rw [← hveq, hnbr, Finset.card_singleton] at hcard; omega
      · have hveq : v = (2 * (i : ℤ) + 1, (i : ℤ) + 1) := by rcases v with ⟨vx, vy⟩; simp only [Prod.mk.injEq]; omega
        have hcard := card_neighbors_odd_staircase_ge_two i j hi_le
        rw [← hveq, hnbr, Finset.card_singleton] at hcard; omega
    ext w
    rw [Finset.mem_singleton, mem_neighbors_structureAt]
    constructor
    · intro hmkS
      have hmkL : mkEdge (shiftPt h M v) w ∈ Lj := by
        by_contra hnotL
        apply hnotE _ (Finset.mem_sdiff.mpr ⟨hmkS, hnotL⟩)
        rcases mkEdge_endpoints (shiftPt h M v) w with ⟨ha, _⟩ | ⟨_, hb⟩
        · simp [ha]
        · simp [hb]
      rw [mem_image_shiftEdge, shiftEdge_mkEdge] at hmkL
      have hpt_cancel : shiftPt (-h) (-M) (shiftPt h M v) = v := by rcases v with ⟨vx, vy⟩; simp [shiftPt]
      rw [hpt_cancel, ← mem_neighbors_structureAt, hnbr, Finset.mem_singleton] at hmkL
      rcases w with ⟨wx, wy⟩; rcases u with ⟨ux, uy⟩
      simp only [shiftPt, Prod.mk.injEq] at hmkL ⊢; omega
    · rintro rfl
      apply hsub
      rw [mem_image_shiftEdge, shiftEdge_mkEdge]
      have h1 : shiftPt (-h) (-M) (shiftPt h M v) = v := by rcases v with ⟨vx, vy⟩; simp [shiftPt]
      have h2 : shiftPt (-h) (-M) (shiftPt h M u) = u := by rcases u with ⟨ux, uy⟩; simp [shiftPt]
      rw [h1, h2]; exact hmk
  -- Helper B: freeCandidates S_j shifts into freeCandidates S_{M+j}
  have hfree_shift : ∀ e0 ∈ freeCandidates (structureAt j),
      shiftEdge h M e0 ∈ freeCandidates (structureAt (2 ^ k + j)) := by
    intro e0 he0
    have he0_f := he0
    simp only [freeCandidates, Finset.mem_filter] at he0_f
    rw [mem_rawCandidates_iff] at he0_f
    rcases he0_f.1 with ⟨v, u, nd, hnbr, hv0, hv1, hv2, hnd, rfl⟩
    have hmk : mkEdge v u ∈ structureAt j := by rw [← mem_neighbors_structureAt, hnbr]; simp
    have hv_bd := structureAt_bounds j v (mem_vertices_of_mkEdge hmk).1
    have hv_pos : 1 ≤ v.1 ∧ 1 ≤ v.2 := by
      by_contra hc
      have : v = (0, 0) := by rcases v with ⟨vx, vy⟩; simp only [Prod.mk.injEq]; omega
      exact hv0 this
    have hspec := branchDirs_spec (unitStep_of_mkEdge (structureAt_unit j _ hmk)) hnd
    simp only [freeCandidates, Finset.mem_filter]
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_rawCandidates_iff]
      refine ⟨shiftPt h M v, shiftPt h M u, nd, hactive_shift v u hnbr hv0 hv1 hv2,
              by simp only [shiftPt, ne_eq, Prod.mk.injEq]; omega,
              by simp only [shiftPt]; omega, by simp only [shiftPt]; omega, ?_, ?_⟩
      · convert hnd using 2; simp only [shiftPt, Prod.mk.injEq]; omega
      · rw [shiftEdge_mkEdge]; congr 1; ext <;> dsimp only [shiftPt] <;> omega
    · intro hinS
      have hnotL : shiftEdge h M (mkEdge v (v.1 + nd.1, v.2 + nd.2)) ∉ Lj := by
        rw [mem_image_shiftEdge, shiftEdge_cancel]; exact he0_f.2.1
      have hnotM := hdisj _ (Finset.mem_sdiff.mpr ⟨hinS, hnotL⟩)
      rw [shiftEdge_cancel] at hnotM
      have hinj1 : mkEdge v (v.1 + nd.1, v.2 + nd.2) ∈ structureAt (j + 1) := by
        rw [structureAt_step_free j hj1, Finset.mem_union]; right; exact he0
      exact hnotM (structureAt_mono (by omega : j + 1 ≤ 2 ^ k) hinj1)
    · rintro ⟨hd, hopp⟩
      rw [shiftEdge_isDiag] at hd
      rw [shiftEdge_oppDiag] at hopp
      have hnotL : shiftEdge h M (oppDiag (mkEdge v (v.1 + nd.1, v.2 + nd.2))) ∉ Lj := by
        rw [mem_image_shiftEdge, shiftEdge_cancel]
        exact fun hmem => he0_f.2.2 ⟨hd, hmem⟩
      have hoppE : shiftEdge h M (oppDiag (mkEdge v (v.1 + nd.1, v.2 + nd.2))) ∈
          structureAt (2 ^ k + j) \ Lj := Finset.mem_sdiff.mpr ⟨hopp, hnotL⟩
      rw [oppDiag_mkEdge, shiftEdge_mkEdge] at hoppE hopp
      rcases hspec.1 with ⟨_, a1, a2, a3, a4⟩
      rw [isDiag_mkEdge_step, isDiagStep_iff] at hd
      have hp1_in : shiftPt h M (v.1, v.2 + nd.2) ∈
          ({(mkEdge (shiftPt h M (v.1, v.2 + nd.2)) (shiftPt h M (v.1 + nd.1, v.2))).1,
            (mkEdge (shiftPt h M (v.1, v.2 + nd.2)) (shiftPt h M (v.1 + nd.1, v.2))).2} : Finset Point) := by
        rcases mkEdge_endpoints (shiftPt h M (v.1, v.2 + nd.2)) (shiftPt h M (v.1 + nd.1, v.2)) with ⟨ha, _⟩ | ⟨_, hb⟩
        · simp [ha]
        · simp [hb]
      have hp2_in : shiftPt h M (v.1 + nd.1, v.2) ∈
          ({(mkEdge (shiftPt h M (v.1, v.2 + nd.2)) (shiftPt h M (v.1 + nd.1, v.2))).1,
            (mkEdge (shiftPt h M (v.1, v.2 + nd.2)) (shiftPt h M (v.1 + nd.1, v.2))).2} : Finset Point) := by
        rcases mkEdge_endpoints (shiftPt h M (v.1, v.2 + nd.2)) (shiftPt h M (v.1 + nd.1, v.2)) with ⟨_, hb⟩ | ⟨ha, _⟩
        · simp [hb]
        · simp [ha]
      have hge1 := (hpt _ hoppE _ hp1_in (by dsimp only [shiftPt]; omega) (by dsimp only [shiftPt]; omega)).1
      have hge2 := (hpt _ hoppE _ hp2_in (by dsimp only [shiftPt]; omega) (by dsimp only [shiftPt]; omega)).1
      dsimp only [shiftPt] at hge1 hge2
      have hnd2 : nd.2 = -1 := by omega
      by_cases hnd1 : nd.1 = -1
      · have hvg0 : v.1 - 2 * v.2 = 0 := by omega
        obtain ⟨i, hi⟩ : ∃ i : ℕ, v.2 = (i : ℤ) := ⟨v.2.toNat, by omega⟩
        have hveq : v = (2 * (i : ℤ), (i : ℤ)) := by rcases v with ⟨vx, vy⟩; simp only [Prod.mk.injEq] at hi ⊢; omega
        rw [hveq] at hnbr
        obtain ⟨_, hu_eq⟩ := active_even_staircase_unique (by omega) hnbr
        rw [hveq, hu_eq] at hnd
        have : (2 * (i : ℤ) - (2 * (i : ℤ) - 1), (i : ℤ) - (i : ℤ)) = (1, 0) := by simp only [Prod.mk.injEq]; omega
        rw [this] at hnd; simp [branchDirs] at hnd
        rcases hnd with rfl | rfl <;> simp at hnd1
      · have hnd1' : nd.1 = 1 := by omega
        by_cases hvg0 : v.1 - 2 * v.2 = 0
        · obtain ⟨i, hi⟩ : ∃ i : ℕ, v.2 = (i : ℤ) := ⟨v.2.toNat, by omega⟩
          have hveq : v = (2 * (i : ℤ), (i : ℤ)) := by rcases v with ⟨vx, vy⟩; simp only [Prod.mk.injEq] at hi ⊢; omega
          rw [hveq] at hnbr
          obtain ⟨hj_eq, _⟩ := active_even_staircase_unique (by omega) hnbr
          have hp2_v := (mem_vertices_of_mkEdge hopp).2
          have hb_p2 := (structureAt_bounds (2 ^ k + j) _ hp2_v).2.2.2.2.2.2
          rw [hveq, hj_eq] at hb_p2
          have hmod_e : (2 ^ k + 2 * i) % 2 = 0 := by omega
          have hcast_e : ((2 ^ k + 2 * i : ℕ) : ℤ) = M + 2 * (i : ℤ) := by push_cast; rfl
          rw [hcast_e, hmod_e] at hb_p2
          dsimp only [shiftPt] at hb_p2
          omega
        · by_cases hvg1 : v.1 - 2 * v.2 = -1
          · obtain ⟨i, hi⟩ : ∃ i : ℕ, v.2 - 1 = (i : ℤ) := ⟨(v.2 - 1).toNat, by omega⟩
            have hveq : v = (2 * (i : ℤ) + 1, (i : ℤ) + 1) := by rcases v with ⟨vx, vy⟩; simp only [Prod.mk.injEq] at hi ⊢; omega
            rw [hveq] at hnbr
            obtain ⟨_, hu_eq⟩ := active_odd_staircase_unique hnbr
            rw [hveq, hu_eq] at hnd
            have : (2 * (i : ℤ) + 1 - 2 * (i : ℤ), (i : ℤ) + 1 - (i : ℤ)) = (1, 1) := by simp only [Prod.mk.injEq]; omega
            rw [this] at hnd; simp [branchDirs] at hnd
            rcases hnd with rfl | rfl <;> simp at hnd2
          · have hvg2 : v.1 - 2 * v.2 = -2 := by omega
            obtain ⟨i, hi⟩ : ∃ i : ℕ, v.2 - 1 = (i : ℤ) := ⟨(v.2 - 1).toNat, by omega⟩
            have hveq : v = (2 * (i : ℤ), (i : ℤ) + 1) := by rcases v with ⟨vx, vy⟩; simp only [Prod.mk.injEq] at hi ⊢; omega
            have he0_new : mkEdge v (v.1 + nd.1, v.2 + nd.2) ∈ structureAt (j + 1) \ structureAt j := by
              rw [Finset.mem_sdiff, structureAt_step_free j hj1, Finset.mem_union]
              exact ⟨Or.inr he0, he0_f.2.1⟩
            have hj_odd : (j + 1) % 2 = 1 :=
              (structureAt_diag_parity (j + 1) (by omega) _ he0_new).mp (by rw [isDiag_mkEdge_step, isDiagStep_iff]; omega)
            have hle_i : 2 * i + 1 ≤ j := by
              have hb := hv_bd.2.2.2.2.2.2
              rw [hveq] at hb; dsimp only at hb
              have hmod0 : j % 2 = 0 := by omega
              rw [hmod0] at hb
              omega
            have hopp_in : oppDiag (mkEdge v (v.1 + nd.1, v.2 + nd.2)) ∈ structureAt j := by
              rw [oppDiag_mkEdge, hveq]
              have heq_opp : mkEdge (2 * (i : ℤ), (i : ℤ) + 1 + nd.2) (2 * (i : ℤ) + nd.1, (i : ℤ) + 1) =
                  mkEdge (2 * (i : ℤ), (i : ℤ)) (2 * (i : ℤ) + 1, (i : ℤ) + 1) := by
                congr 1 <;> (ext <;> omega)
              rw [heq_opp]
              exact structureAt_mono hle_i (staircase_all i).1
            exact he0_f.2.2 ⟨by rw [isDiag_mkEdge_step, isDiagStep_iff]; omega, hopp_in⟩
  -- Conjunct 1 at j + 1
  have hsub1 : Lj1 ⊆ structureAt (2 ^ k + (j + 1)) := by
    intro e he
    rw [mem_image_shiftEdge, structureAt_step_free j hj1, Finset.mem_union] at he
    rw [← Nat.add_assoc, structureAt_step_free (2 ^ k + j) (by omega), Finset.mem_union]
    rcases he with he | he
    · left; exact hsub ((mem_image_shiftEdge h M (structureAt j) e).mpr he)
    · right
      have hf := hfree_shift _ he
      rwa [shiftEdge_cancel'] at hf
  -- Helper C: any edge in freeCandidates S_{M+j} \ Lj1 satisfies both (C1) and (C2)
  have hnewE : ∀ e ∈ freeCandidates (structureAt (2 ^ k + j)), e ∉ Lj1 →
      shiftEdge (-h) (-M) e ∉ structureAt (2 ^ k) ∧
      (∀ p ∈ ({e.1, e.2} : Finset Point),
        h ≤ p.1 → M ≤ p.2 →
        (p.1 - h) - 2 * (p.2 - M) ≥ -1 ∧
        ((p.1 - h) - 2 * (p.2 - M) ≤ 0 →
          (p.1 - h = 0 ∧ p.2 - M = 0) ∨
          (j + 1 = 2 ^ k ∧ p.1 - h = M ∧ p.2 - M = h) ∨
          (∃ i : ℕ, 1 ≤ i ∧ 2 * i + 1 ≤ j + 1 ∧ p.1 - h = 2 * (i : ℤ) ∧ p.2 - M = (i : ℤ)) ∨
          (∃ i : ℕ, 2 * i + 2 ≤ j + 1 ∧ p.1 - h = 2 * (i : ℤ) + 1 ∧ p.2 - M = (i : ℤ) + 1))) := by
    intro e he heNotL1
    have he_f := he
    simp only [freeCandidates, Finset.mem_filter] at he_f
    rw [mem_rawCandidates_iff] at he_f
    rcases he_f.1 with ⟨p, u, nd, hnbr, hp0, hp1, hp2, hnd, rfl⟩
    have hmk : mkEdge p u ∈ structureAt (2 ^ k + j) := by rw [← mem_neighbors_structureAt, hnbr]; simp
    have hp_in : p ∈ vertices (structureAt (2 ^ k + j)) := (mem_vertices_of_mkEdge hmk).1
    have hspec := branchDirs_spec (unitStep_of_mkEdge (structureAt_unit (2 ^ k + j) _ hmk)) hnd
    rcases hspec.1 with ⟨_, a1, a2, a3, a4⟩
    -- Prove p is outside {h ≤ p.1 ∧ M ≤ p.2 ∧ (p.1 - h) - 2*(p.2 - M) ≤ 0}
    have hp_out : p.1 < h ∨ p.2 < M ∨ 1 ≤ (p.1 - h) - 2 * (p.2 - M) := by
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨hph, hpM, hpf⟩
      -- First: p ≠ (h, M) because (h, M) has deg ≥ 2 in S_{M+j} (since j ≥ 1)
      have hp_ne_top : ¬ (p.1 = h ∧ p.2 = M) := by
        rintro ⟨hx, hy⟩
        have hpeq : p = (h, M) := by rcases p with ⟨px, py⟩; simp only [Prod.mk.injEq]; exact ⟨hx, hy⟩
        have hn1 : (h, M - 1) ∈ neighbors (structureAt (2 ^ k + j)) (h, M) := by
          have := neighbors_mono (structureAt_mono (by omega : 2 ^ k ≤ 2 ^ k + j)) (h, M)
          exact this (by change (h, M - 1) ∈ neighbors (structureAt (2 ^ k)) (h, M); dsimp only [h, M]; rw [top_neighbors k hk]; simp)
        have hn2 : (h + 1, M + 1) ∈ neighbors (structureAt (2 ^ k + j)) (h, M) := by
          rw [mem_neighbors_structureAt]
          have h1 : shiftEdge h M (mkEdge (0, 0) (1, 1)) ∈ Lj := by
            rw [mem_image_shiftEdge, shiftEdge_cancel]
            exact structureAt_mono hj1 (by simp [structureAt, seed])
          have h2 := hsub h1
          rw [shiftEdge_mkEdge] at h2
          convert h2 using 1
          congr 1 <;> (ext <;> dsimp only [shiftPt] <;> omega)
        have hne12 : (h, M - 1) ≠ (h + 1, M + 1) := by intro hc; simp only [Prod.mk.injEq] at hc; omega
        rw [← hpeq, hnbr, Finset.mem_singleton] at hn1 hn2
        exact hne12 (hn1.trans hn2.symm)
      -- Second: mkEdge p u must be in Lj (if in S_{M+j} \ Lj, hpt forces deg(Lj, p) ≥ 2)
      have hmkL : mkEdge p u ∈ Lj := by
        by_contra hnotL
        have hp_in_e : p ∈ ({(mkEdge p u).1, (mkEdge p u).2} : Finset Point) := by
          rcases mkEdge_endpoints p u with ⟨ha, _⟩ | ⟨_, hb⟩
          · simp [ha]
          · simp [hb]
        have hcond := (hpt _ (Finset.mem_sdiff.mpr ⟨hmk, hnotL⟩) p hp_in_e hph hpM).2 (by omega)
        rcases hcond with ⟨h0, h0'⟩ | ⟨hj_eq, _, _⟩ | ⟨i, hi1, hi_le, hx, hy⟩ | ⟨i, hi_le, hx, hy⟩
        · exact hp_ne_top ⟨by omega, by omega⟩
        · omega
        · have hcard0 := card_neighbors_even_staircase_ge_two i j hi1 hi_le
          have hsub_n : (neighbors (structureAt j) (2 * (i : ℤ), (i : ℤ))).image (shiftPt h M) ⊆
              neighbors (structureAt (2 ^ k + j)) p := by
            intro x hx'
            simp only [Finset.mem_image] at hx'
            rcases hx' with ⟨y, hy', rfl⟩
            rw [mem_neighbors_structureAt] at hy' ⊢
            have hpeq : p = shiftPt h M (2 * (i : ℤ), (i : ℤ)) := by
              rcases p with ⟨px, py⟩; simp only [shiftPt, Prod.mk.injEq]; omega
            rw [hpeq, ← shiftEdge_mkEdge]
            exact hsub ((mem_image_shiftEdge h M (structureAt j) _).mpr (by rwa [shiftEdge_cancel]))
          have hinj : Function.Injective (shiftPt h M) := fun a b hab => by
            rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; simp only [shiftPt, Prod.mk.injEq] at hab ⊢; omega
          have hcard1 := Finset.card_le_card hsub_n
          rw [Finset.card_image_of_injective _ hinj, hnbr, Finset.card_singleton] at hcard1
          omega
        · have hcard0 := card_neighbors_odd_staircase_ge_two i j hi_le
          have hsub_n : (neighbors (structureAt j) (2 * (i : ℤ) + 1, (i : ℤ) + 1)).image (shiftPt h M) ⊆
              neighbors (structureAt (2 ^ k + j)) p := by
            intro x hx'
            simp only [Finset.mem_image] at hx'
            rcases hx' with ⟨y, hy', rfl⟩
            rw [mem_neighbors_structureAt] at hy' ⊢
            have hpeq : p = shiftPt h M (2 * (i : ℤ) + 1, (i : ℤ) + 1) := by
              rcases p with ⟨px, py⟩; simp only [shiftPt, Prod.mk.injEq]; omega
            rw [hpeq, ← shiftEdge_mkEdge]
            exact hsub ((mem_image_shiftEdge h M (structureAt j) _).mpr (by rwa [shiftEdge_cancel]))
          have hinj : Function.Injective (shiftPt h M) := fun a b hab => by
            rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; simp only [shiftPt, Prod.mk.injEq] at hab ⊢; omega
          have hcard1 := Finset.card_le_card hsub_n
          rw [Finset.card_image_of_injective _ hinj, hnbr, Finset.card_singleton] at hcard1
          omega
      -- Third: since mkEdge p u ∈ Lj, p0 = shiftPt (-h) (-M) p is an active tip of S_j!
      set p0 := shiftPt (-h) (-M) p
      set u0 := shiftPt (-h) (-M) u
      have hmk0 : mkEdge p0 u0 ∈ structureAt j := by
        rw [mem_image_shiftEdge, shiftEdge_mkEdge] at hmkL; exact hmkL
      have hnbr0 : neighbors (structureAt j) p0 = {u0} := by
        ext x
        rw [Finset.mem_singleton, mem_neighbors_structureAt]
        constructor
        · intro hx
          have hxS : shiftPt h M x ∈ neighbors (structureAt (2 ^ k + j)) p := by
            rw [mem_neighbors_structureAt]
            have hp_c : p = shiftPt h M p0 := by rcases p with ⟨px, py⟩; simp [p0, shiftPt]
            rw [hp_c, ← shiftEdge_mkEdge]
            exact hsub ((mem_image_shiftEdge h M (structureAt j) _).mpr (by rwa [shiftEdge_cancel]))
          rw [hnbr, Finset.mem_singleton] at hxS
          rcases x with ⟨x1, x2⟩; rcases u with ⟨u1, u2⟩
          simp only [u0, shiftPt, Prod.mk.injEq] at hxS ⊢; omega
        · rintro rfl; exact hmk0
      have he0_raw : mkEdge p0 (p0.1 + nd.1, p0.2 + nd.2) ∈ rawCandidates (structureAt j) := by
        rw [mem_rawCandidates_iff]
        refine ⟨p0, u0, nd, hnbr0, ?_, ?_, ?_, ?_, rfl⟩
        · intro h0; apply hp_ne_top; rcases p with ⟨px, py⟩; simp only [p0, shiftPt, Prod.mk.injEq] at h0; omega
        · simp only [p0, shiftPt]; omega
        · simp only [p0, shiftPt]; omega
        · convert hnd using 2; simp only [p0, u0, shiftPt, Prod.mk.injEq]; omega
      have he0_eq : shiftEdge h M (mkEdge p0 (p0.1 + nd.1, p0.2 + nd.2)) = mkEdge p (p.1 + nd.1, p.2 + nd.2) := by
        rw [shiftEdge_mkEdge]; congr 1 <;> (ext <;> dsimp only [p0, shiftPt] <;> omega)
      have he0_free : mkEdge p0 (p0.1 + nd.1, p0.2 + nd.2) ∈ freeCandidates (structureAt j) := by
        simp only [freeCandidates, Finset.mem_filter]
        refine ⟨he0_raw, ?_, ?_⟩
        · intro hin
          apply he_f.2.1
          rw [← he0_eq]
          exact hsub ((mem_image_shiftEdge h M (structureAt j) _).mpr (by rwa [shiftEdge_cancel]))
        · rintro ⟨hd, hopp⟩
          apply he_f.2.2
          refine ⟨by rw [← he0_eq, shiftEdge_isDiag]; exact hd, ?_⟩
          rw [← he0_eq, shiftEdge_oppDiag]
          exact hsub ((mem_image_shiftEdge h M (structureAt j) _).mpr (by rwa [shiftEdge_cancel]))
      apply heNotL1
      rw [← he0_eq, mem_image_shiftEdge, shiftEdge_cancel, structureAt_step_free j hj1, Finset.mem_union]
      right; exact he0_free
    -- Now check (C1) and (C2) in the 3 cases of hp_out!
    set w : Point := (p.1 + nd.1, p.2 + nd.2)
    have hpt_p : h ≤ p.1 → M ≤ p.2 → (p.1 - h) - 2 * (p.2 - M) ≥ -1 ∧
        ((p.1 - h) - 2 * (p.2 - M) ≤ 0 → False) := by
      intro hph hpM
      rcases hp_out with h1 | h2 | h3
      · omega
      · omega
      · exact ⟨by omega, by omega⟩
    have hwrap : shiftEdge (-h) (-M) (mkEdge p w) ∉ structureAt (2 ^ k) →
        (h ≤ w.1 → M ≤ w.2 →
          (w.1 - h) - 2 * (w.2 - M) ≥ -1 ∧
          ((w.1 - h) - 2 * (w.2 - M) ≤ 0 →
            (w.1 - h = 0 ∧ w.2 - M = 0) ∨
            (j + 1 = 2 ^ k ∧ w.1 - h = M ∧ w.2 - M = h) ∨
            (∃ i : ℕ, 1 ≤ i ∧ 2 * i + 1 ≤ j + 1 ∧ w.1 - h = 2 * (i : ℤ) ∧ w.2 - M = (i : ℤ)) ∨
            (∃ i : ℕ, 2 * i + 2 ≤ j + 1 ∧ w.1 - h = 2 * (i : ℤ) + 1 ∧ w.2 - M = (i : ℤ) + 1))) →
        shiftEdge (-h) (-M) (mkEdge p w) ∉ structureAt (2 ^ k) ∧
        (∀ q ∈ ({(mkEdge p w).1, (mkEdge p w).2} : Finset Point),
          h ≤ q.1 → M ≤ q.2 →
          (q.1 - h) - 2 * (q.2 - M) ≥ -1 ∧
          ((q.1 - h) - 2 * (q.2 - M) ≤ 0 →
            (q.1 - h = 0 ∧ q.2 - M = 0) ∨
            (j + 1 = 2 ^ k ∧ q.1 - h = M ∧ q.2 - M = h) ∨
            (∃ i : ℕ, 1 ≤ i ∧ 2 * i + 1 ≤ j + 1 ∧ q.1 - h = 2 * (i : ℤ) ∧ q.2 - M = (i : ℤ)) ∨
            (∃ i : ℕ, 2 * i + 2 ≤ j + 1 ∧ q.1 - h = 2 * (i : ℤ) + 1 ∧ q.2 - M = (i : ℤ) + 1))) := by
      intro hc1 hc2
      refine ⟨hc1, fun q hq hq1 hq2 => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      have hqpw : q = p ∨ q = w := by
        rcases mkEdge_endpoints p w with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rcases hq with rfl | rfl
          · exact Or.inl ha
          · exact Or.inr hb
        · rcases hq with rfl | rfl
          · exact Or.inr ha
          · exact Or.inl hb
      rcases hqpw with rfl | rfl
      · exact ⟨(hpt_p hq1 hq2).1, fun hle => False.elim ((hpt_p hq1 hq2).2 hle)⟩
      · exact hc2 hq1 hq2
    apply hwrap
    · -- (C1): shiftEdge (-h) (-M) (mkEdge p w) ∉ structureAt (2 ^ k)
      intro hun
      rw [shiftEdge_mkEdge] at hun
      have hvp := (mem_vertices_of_mkEdge hun).1
      have hvw := (mem_vertices_of_mkEdge hun).2
      have hbp := structureAt_bounds (2 ^ k) _ hvp
      have hbw := structureAt_bounds (2 ^ k) _ hvw
      have hngp := no_gap_wedge (2 ^ k) _ hvp
      have hboth := no_edge_both_out_wedge (2 ^ k) _ hun
      simp only [shiftPt] at hbp hbw hngp
      rcases hp_out with h1 | h2 | h3
      · omega
      · omega
      · -- h ≤ p.1, M ≤ p.2, 1 ≤ (p.1 - h) - 2*(p.2 - M), and shiftPt (-h) (-M) p ∈ V(S_{2^k})
        -- By hngp, fp ≠ 1 and fp ≠ 2, so fp = 3!
        have hfp3 : (p.1 - h) - 2 * (p.2 - M) = 3 := by omega
        -- By hboth, at least one endpoint has x - 2y ≤ 0; since fp = 3 > 0, fw ≤ 0!
        have hfw0 : (w.1 - h) - 2 * (w.2 - M) ≤ 0 := by
          rcases mkEdge_endpoints (shiftPt (-h) (-M) p) (shiftPt (-h) (-M) w) with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · rw [ha, hb] at hboth; simp only [shiftPt] at hboth; omega
          · rw [ha, hb] at hboth; simp only [shiftPt] at hboth; omega
        -- Since fp = 3 and fw ≤ 0, nd = (-1, 1) and fw = 0!
        have hnd_nw : nd.1 = -1 ∧ nd.2 = 1 := by simp only [w] at hfw0; omega
        have hfw_eq : (w.1 - h) - 2 * (w.2 - M) = 0 := by simp only [w] at hfw0 ⊢; omega
        -- Write shiftPt (-h) (-M) w = (2i, i)
        obtain ⟨i, hi⟩ : ∃ i : ℕ, w.2 - M = (i : ℤ) := ⟨(w.2 - M).toNat, by omega⟩
        by_cases hi0 : i = 0
        · -- shiftPt (-h) (-M) w = (0, 0), so shiftPt (-h) (-M) p must be (1, 1) by origin_neighbors_subset!
          have hw0 : shiftPt (-h) (-M) w = (0, 0) := by
            simp only [shiftPt, Prod.mk.injEq]; omega
          rw [hw0, mkEdge_comm, ← mem_neighbors_structureAt] at hun
          have hp11 := origin_neighbors_subset (2 ^ k) _ hun
          simp only [shiftPt, Prod.mk.injEq] at hp11; omega
        · -- i ≥ 1, p_L = (2i + 1, i - 1), w_L = (2i, i)
          have hbp_cur := (structureAt_bounds (2 ^ k + j) p hp_in).2.2.2.2.2.2
          have hmod_j : (2 ^ k + j) % 2 = j % 2 := by omega
          have hcast_j : ((2 ^ k + j : ℕ) : ℤ) = M + (j : ℤ) := by push_cast; rfl
          rw [hcast_j, hmod_j] at hbp_cur
          dsimp only [w] at hi hfw_eq
          have h2i_le : 2 * i ≤ j := by omega
          have htooth := (staircase_all i).2.2 (by omega)
          have htooth_eq : mkEdge (shiftPt (-h) (-M) p) (shiftPt (-h) (-M) w) =
              mkEdge (2 * (i : ℤ), (i : ℤ)) (2 * (i : ℤ) + 1, (i : ℤ) - 1) := by
            rw [mkEdge_comm]
            congr 1 <;> (ext <;> dsimp only [w, shiftPt] <;> omega)
          apply heNotL1
          rw [mem_image_shiftEdge, shiftEdge_mkEdge, htooth_eq]
          exact structureAt_mono (by omega : 2 * i + 1 ≤ j + 1) htooth
    · -- (C2): point invariant for w = (p.1 + nd.1, p.2 + nd.2)
      intro hw1 hw2
      rcases hp_out with h1 | h2 | h3
      · -- p.1 < h → p.1 = h - 1, p.2 ≤ 2*p.1 = M - 2, so w.2 ≤ M - 1 < M, contradiction!
        dsimp only [w] at hw1 hw2; omega
      · -- p.2 < M → p.2 = M - 1, w.2 = M!
        have hwy : w.2 = M := by dsimp only [w] at hw2 ⊢; omega
        refine ⟨by omega, fun hle => Or.inl ⟨by omega, by omega⟩⟩
      · -- h ≤ p.1, M ≤ p.2, fp ≥ 1
        have hfw_ge : (w.1 - h) - 2 * (w.2 - M) ≥ -2 := by dsimp only [w]; omega
        by_cases hfw2 : (w.1 - h) - 2 * (w.2 - M) = -2
        · -- Impossible: blocked by staircase!
          exfalso
          have hnd_nw : nd.1 = -1 ∧ nd.2 = 1 := by dsimp only [w] at hfw2; omega
          have hwy_pos : 1 ≤ w.2 - M := by omega
          obtain ⟨i, hi⟩ : ∃ i : ℕ, w.2 - M - 1 = (i : ℤ) := ⟨(w.2 - M - 1).toNat, by omega⟩
          have hbp_cur := (structureAt_bounds (2 ^ k + j) p hp_in).2.2.2.2.2.2
          have hmod_j : (2 ^ k + j) % 2 = j % 2 := by omega
          have hcast_j : ((2 ^ k + j : ℕ) : ℤ) = M + (j : ℤ) := by push_cast; rfl
          rw [hcast_j, hmod_j] at hbp_cur
          dsimp only [w] at hi hfw2
          have h2i1_le : 2 * i + 1 ≤ j := by omega
          have hdiag_e : isDiag (mkEdge p w) = true := by
            show isDiag (mkEdge p (p.1 + nd.1, p.2 + nd.2)) = true
            rw [isDiag_mkEdge_step, isDiagStep_iff]; omega
          have hopp_in : oppDiag (mkEdge p w) ∈ structureAt (2 ^ k + j) := by
            apply hsub
            rw [mem_image_shiftEdge, oppDiag_mkEdge, shiftEdge_mkEdge]
            have heq_opp : mkEdge (shiftPt (-h) (-M) (p.1, w.2)) (shiftPt (-h) (-M) (w.1, p.2)) =
                mkEdge (2 * (i : ℤ), (i : ℤ)) (2 * (i : ℤ) + 1, (i : ℤ) + 1) := by
              rw [mkEdge_comm]
              congr 1 <;> (ext <;> dsimp only [w, shiftPt] <;> omega)
            rw [heq_opp]
            exact structureAt_mono h2i1_le (staircase_all i).1
          exact he_f.2.2 ⟨hdiag_e, hopp_in⟩
        · refine ⟨by omega, fun hle => ?_⟩
          by_cases hfw1 : (w.1 - h) - 2 * (w.2 - M) = -1
          · have hwy_pos : 1 ≤ w.2 - M := by omega
            obtain ⟨i, hi⟩ : ∃ i : ℕ, w.2 - M - 1 = (i : ℤ) := ⟨(w.2 - M - 1).toNat, by omega⟩
            have hbp_cur := (structureAt_bounds (2 ^ k + j) p hp_in).2.2.2.2.2.2
            have hmod_j : (2 ^ k + j) % 2 = j % 2 := by omega
            have hcast_j : ((2 ^ k + j : ℕ) : ℤ) = M + (j : ℤ) := by push_cast; rfl
            rw [hcast_j, hmod_j] at hbp_cur
            have hnd_up : nd.1 + nd.2 ≤ 1 := by dsimp only [w] at hfw1; omega
            have h2i1_le : 2 * i + 1 ≤ j := by dsimp only [w] at hi hfw1; omega
            right; right; right
            exact ⟨i, by omega, by omega, by omega⟩
          · have hfw0 : (w.1 - h) - 2 * (w.2 - M) = 0 := by omega
            obtain ⟨i, hi⟩ : ∃ i : ℕ, w.2 - M = (i : ℤ) := ⟨(w.2 - M).toNat, by omega⟩
            by_cases hi0 : i = 0
            · left; omega
            · have hbp_cur := (structureAt_bounds (2 ^ k + j) p hp_in).2.2.2.2.2.2
              have hmod_j : (2 ^ k + j) % 2 = j % 2 := by omega
              have hcast_j : ((2 ^ k + j : ℕ) : ℤ) = M + (j : ℤ) := by push_cast; rfl
              rw [hcast_j, hmod_j] at hbp_cur
              by_cases h2i_le : 2 * i ≤ j
              · right; right; left
                exact ⟨i, by omega, by omega, by omega, hi⟩
              · -- Only possible if nd = (0, 1), j = 2*i - 1, and p is on the wavefront!
                have hnd_not11 : ¬ (nd.1 = 1 ∧ nd.2 = 1) := by
                  rintro ⟨h11, h12⟩
                  have he_new : mkEdge p w ∈ structureAt (2 ^ k + j + 1) \ structureAt (2 ^ k + j) := by
                    rw [Finset.mem_sdiff, structureAt_step_free (2 ^ k + j) (by omega), Finset.mem_union]
                    exact ⟨Or.inr he, he_f.2.1⟩
                  have hdiag_w : isDiag (mkEdge p w) = true := by
                    show isDiag (mkEdge p (p.1 + nd.1, p.2 + nd.2)) = true
                    rw [isDiag_mkEdge_step, isDiagStep_iff]; omega
                  have hodd1 := (structureAt_diag_parity (2 ^ k + j + 1) (by omega) _ he_new).mp hdiag_w
                  have hj0 : j % 2 = 0 := by omega
                  rw [hj0] at hbp_cur
                  dsimp only [w] at hfw0 hi
                  omega
                have hnd01 : nd.1 = 0 ∧ nd.2 = 1 := by dsimp only [w] at hfw0 hi; omega
                have hj_eq : j = 2 * i - 1 := by dsimp only [w] at hfw0 hi; omega
                have hwf_p : 2 * (p.1 + p.2) = 3 * ((2 ^ k + j : ℕ) : ℤ) + (((2 ^ k + j) % 2 : ℕ) : ℤ) := by
                  rw [hcast_j, hmod_j]; dsimp only [w] at hfw0 hi; omega
                have hdich := wf_dichotomy k hk hWF j hj1 p hp_in hwf_p
                rcases hdich with hL | hR
                · exfalso
                  change p.1 - h - 2 * (p.2 - M) ≤ -((j % 2 : ℕ) : ℤ) at hL
                  dsimp only [w] at hfw0; omega
                · -- p.2 - M ≤ j - h → h ≤ i, and 2*i - 1 = j < 2^k = 2*h → i = h!
                  change p.2 - M ≤ (j : ℤ) - h at hR
                  dsimp only [w] at hi hfw0
                  have hi_eq : (i : ℤ) = h := by omega
                  right; left
                  exact ⟨by omega, by dsimp only [w]; omega, by dsimp only [w]; omega⟩
  -- Assemble CopyInv k (j + 1)
  refine ⟨hsub1, ?_, ?_⟩
  · intro e he
    rw [Finset.mem_sdiff, ← Nat.add_assoc, structureAt_step_free (2 ^ k + j) (by omega), Finset.mem_union] at he
    rcases he with ⟨heOld | heNew, heNotL1⟩
    · have heNotL : e ∉ Lj := fun hmem => heNotL1 (by
        rw [mem_image_shiftEdge] at hmem ⊢
        exact structureAt_subset_succ j hmem)
      exact hdisj e (Finset.mem_sdiff.mpr ⟨heOld, heNotL⟩)
    · exact (hnewE e heNew heNotL1).1
  · intro e he p hp hp1 hp2
    rw [Finset.mem_sdiff, ← Nat.add_assoc, structureAt_step_free (2 ^ k + j) (by omega), Finset.mem_union] at he
    rcases he with ⟨heOld | heNew, heNotL1⟩
    · have heNotL : e ∉ Lj := fun hmem => heNotL1 (by
        rw [mem_image_shiftEdge] at hmem ⊢
        exact structureAt_subset_succ j hmem)
      obtain ⟨hg, hle⟩ := hpt e (Finset.mem_sdiff.mpr ⟨heOld, heNotL⟩) p hp hp1 hp2
      refine ⟨hg, fun h0 => ?_⟩
      rcases hle h0 with hA | ⟨hj_eq, _, _⟩ | ⟨i, hi1, hi_le, hx, hy⟩ | ⟨i, hi_le, hx, hy⟩
      · exact Or.inl hA
      · omega
      · exact Or.inr (Or.inr (Or.inl ⟨i, hi1, by omega, hx, hy⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨i, by omega, hx, hy⟩))
    · exact (hnewE e heNew heNotL1).2 p hp hp1 hp2

lemma copy_left_of_WF (k : ℕ) (hk : 1 ≤ k) (hWF : WF k) :
    ∀ j : ℕ, j ≤ 2 ^ k →
      (structureAt (2 ^ k + j)).filter (fun e : Edge =>
        shiftEdge (-((2 ^ (k - 1) : ℕ) : ℤ)) (-((2 ^ k : ℕ) : ℤ)) e ∈ structureAt (2 ^ k)) =
      (structureAt j).image (shiftEdge ((2 ^ (k - 1) : ℕ) : ℤ) ((2 ^ k : ℕ) : ℤ)) := by
  intro j hj
  set h : ℤ := ((2 ^ (k - 1) : ℕ) : ℤ)
  set M : ℤ := ((2 ^ k : ℕ) : ℤ)
  cases j with
  | zero =>
    ext e
    simp only [Nat.add_zero, Finset.mem_filter, structureAt, Finset.image_empty, Finset.notMem_empty,
               iff_false, not_and]
    intro heM hun
    have hb1 := (structureAt_bounds (2 ^ k) _ (mem_vertices_of_mem hun).1).2.1
    have hb2 := (structureAt_bounds (2 ^ k) _ (mem_vertices_of_mem hun).2).2.1
    simp only [shiftEdge, shiftPt] at hb1 hb2
    have h1 := top_unique k hk e.1 (mem_vertices_of_mem heM).1
      (by have := (structureAt_bounds (2 ^ k) e.1 (mem_vertices_of_mem heM).1).2.2.2.1; omega)
    have h2 := top_unique k hk e.2 (mem_vertices_of_mem heM).2
      (by have := (structureAt_bounds (2 ^ k) e.2 (mem_vertices_of_mem heM).2).2.2.2.1; omega)
    exact isUnitEdge_ne (structureAt_unit (2 ^ k) e heM) (h1.trans h2.symm)
  | succ m =>
    have hinv : CopyInv k (m + 1) := by
      induction m with
      | zero => exact copyInv_one k hk
      | succ m' ih => exact copyInv_succ k (m' + 1) hk hWF (by omega) (by omega) (ih (by omega))
    rcases hinv with ⟨hsub, hdisj, _⟩
    ext e
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨heS, hun⟩
      by_contra hnotL
      exact hdisj e (Finset.mem_sdiff.mpr ⟨heS, hnotL⟩) hun
    · intro heL
      refine ⟨hsub heL, ?_⟩
      rw [mem_image_shiftEdge] at heL
      exact structureAt_mono hj heL

lemma wf_succ (k : ℕ) (hk : 1 ≤ k) (hWF : WF k) : WF (k + 1) := by
  have hcopy := copy_left_of_WF k hk hWF (2 ^ k) le_rfl
  have hM : 2 ^ k = 2 * 2 ^ (k - 1) := two_pow_eq_double k hk
  have hM_int : ((2 ^ k : ℕ) : ℤ) = 2 * ((2 ^ (k - 1) : ℕ) : ℤ) := by exact_mod_cast hM
  have h2M : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
  have h2M_int : ((2 ^ (k + 1) : ℕ) : ℤ) = 2 * ((2 ^ k : ℕ) : ℤ) := by exact_mod_cast (by omega : 2 ^ (k + 1) = 2 * 2 ^ k)
  have hsubL : (structureAt (2 ^ k)).image (shiftEdge ((2 ^ (k - 1) : ℕ) : ℤ) ((2 ^ k : ℕ) : ℤ)) ⊆
      structureAt (2 ^ (k + 1)) := by
    rw [h2M, ← hcopy]
    exact Finset.filter_subset _ _
  have hsubR : (structureAt (2 ^ k)).image (shiftEdge ((2 ^ k : ℕ) : ℤ) ((2 ^ (k - 1) : ℕ) : ℤ)) ⊆
      structureAt (2 ^ (k + 1)) := by
    intro e he
    rw [mem_image_shiftEdge] at he
    have hsw : swapEdge (shiftEdge (-((2 ^ k : ℕ) : ℤ)) (-((2 ^ (k - 1) : ℕ) : ℤ)) e) ∈ structureAt (2 ^ k) :=
      swap_structureAt (2 ^ k) _ he
    have hpt_e : ptLe e.1 e.2 = true := by
      have h1 := (structureAt_canon (2 ^ k) _ he).1
      simpa [shiftEdge, shiftEdge_ptLe] using h1
    have hcomm : shiftEdge ((2 ^ (k - 1) : ℕ) : ℤ) ((2 ^ k : ℕ) : ℤ)
        (swapEdge (shiftEdge (-((2 ^ k : ℕ) : ℤ)) (-((2 ^ (k - 1) : ℕ) : ℤ)) e)) = swapEdge e := by
      rw [swapEdge, shiftEdge_mkEdge, swapEdge]
      congr 1 <;> (simp only [shiftEdge, shiftPt, swapPt, Prod.mk.injEq]; omega)
    have hmem_sw : swapEdge e ∈ structureAt (2 ^ (k + 1)) := by
      rw [← hcomm]
      exact hsubL ((mem_image_shiftEdge _ _ _ _).mpr (by rwa [shiftEdge_cancel]))
    exact (swap_structureAt_iff (2 ^ (k + 1)) hpt_e).mpr hmem_sw
  intro r hr1 hr2
  simp only [Nat.add_sub_cancel] at hr2 ⊢
  set h : ℤ := ((2 ^ (k - 1) : ℕ) : ℤ)
  set M : ℤ := ((2 ^ k : ℕ) : ℤ)
  by_cases hr_lt : r < h
  · -- Left copy!
    have hcard0 := hWF r hr1 hr_lt
    have hsub_n : (neighbors (structureAt (2 ^ k)) (h + r, M - r)).image (shiftPt h M) ⊆
        neighbors (structureAt (2 ^ (k + 1))) (M + r, ((2 ^ (k + 1) : ℕ) : ℤ) - r) := by
      intro x hx
      simp only [Finset.mem_image] at hx
      rcases hx with ⟨y, hy, rfl⟩
      rw [mem_neighbors_structureAt] at hy ⊢
      have hpeq : (M + r, ((2 ^ (k + 1) : ℕ) : ℤ) - r) = shiftPt h M (h + r, M - r) := by
        simp only [shiftPt, Prod.mk.injEq]; omega
      rw [hpeq, ← shiftEdge_mkEdge]
      exact hsubL ((mem_image_shiftEdge h M (structureAt (2 ^ k)) _).mpr (by rwa [shiftEdge_cancel]))
    have hinj : Function.Injective (shiftPt h M) := fun a b hab => by
      rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; simp only [shiftPt, Prod.mk.injEq] at hab ⊢; omega
    calc 2 ≤ (neighbors (structureAt (2 ^ k)) (h + r, M - r)).card := hcard0
      _ = ((neighbors (structureAt (2 ^ k)) (h + r, M - r)).image (shiftPt h M)).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (neighbors (structureAt (2 ^ (k + 1))) (M + r, ((2 ^ (k + 1) : ℕ) : ℤ) - r)).card :=
          Finset.card_le_card hsub_n
  · by_cases hr_eq : r = h
    · -- Midpoint (M + h, M + h): receives horizontal edge from L and vertical edge from R!
      have hL_in : (M + h - 1, M + h) ∈ neighbors (structureAt (2 ^ (k + 1))) (M + h, M + h) := by
        rw [mem_neighbors_structureAt]
        have hmk : mkEdge (M, h) (M - 1, h) ∈ structureAt (2 ^ k) := by
          have htop := top_neighbors k hk
          have hsw := swap_neighbors_structureAt (2 ^ k) (h, M)
          dsimp only [h, M] at hsw
          rw [htop, Finset.image_singleton] at hsw
          have hmem : swapPt (((2 ^ (k - 1) : ℕ) : ℤ), ((2 ^ k : ℕ) : ℤ) - 1) ∈
              neighbors (structureAt (2 ^ k)) (swapPt (((2 ^ (k - 1) : ℕ) : ℤ), ((2 ^ k : ℕ) : ℤ))) := by
            rw [hsw]; simp
          rw [mem_neighbors_structureAt] at hmem
          simpa [swapPt, h, M] using hmem
        have heq_e : mkEdge (M + h, M + h) (M + h - 1, M + h) =
            shiftEdge h M (mkEdge (M, h) (M - 1, h)) := by
          rw [shiftEdge_mkEdge]; congr 1 <;> (ext <;> dsimp only [shiftPt] <;> omega)
        rw [heq_e]
        exact hsubL ((mem_image_shiftEdge h M (structureAt (2 ^ k)) _).mpr (by rwa [shiftEdge_cancel]))
      have hR_in : (M + h, M + h - 1) ∈ neighbors (structureAt (2 ^ (k + 1))) (M + h, M + h) := by
        rw [mem_neighbors_structureAt]
        have hmk : mkEdge (h, M) (h, M - 1) ∈ structureAt (2 ^ k) := by
          rw [← mem_neighbors_structureAt]
          dsimp only [h, M]
          rw [top_neighbors k hk]; simp
        have heq_e : mkEdge (M + h, M + h) (M + h, M + h - 1) =
            shiftEdge M h (mkEdge (h, M) (h, M - 1)) := by
          rw [shiftEdge_mkEdge]; congr 1 <;> (ext <;> dsimp only [shiftPt] <;> omega)
        rw [heq_e]
        exact hsubR ((mem_image_shiftEdge M h (structureAt (2 ^ k)) _).mpr (by rwa [shiftEdge_cancel]))
      have hpt_eq : (M + r, ((2 ^ (k + 1) : ℕ) : ℤ) - r) = (M + h, M + h) := by
        simp only [Prod.mk.injEq]; omega
      rw [hpt_eq]
      have hne : (M + h - 1, M + h) ≠ (M + h, M + h - 1) := by intro hc; simp only [Prod.mk.injEq] at hc; omega
      have hsub_p : {(M + h - 1, M + h), (M + h, M + h - 1)} ⊆
          neighbors (structureAt (2 ^ (k + 1))) (M + h, M + h) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      calc 2 = ({(M + h - 1, M + h), (M + h, M + h - 1)} : Finset Point).card := by
            rw [Finset.card_pair hne]
        _ ≤ (neighbors (structureAt (2 ^ (k + 1))) (M + h, M + h)).card := Finset.card_le_card hsub_p
    · -- Right copy! r' = r - h satisfies 1 ≤ r' < h
      have hr'1 : 1 ≤ r - h := by omega
      have hr'2 : r - h < h := by omega
      have hcard0 := hWF (r - h) hr'1 hr'2
      have hsub_n : (neighbors (structureAt (2 ^ k)) (h + (r - h), M - (r - h))).image (shiftPt M h) ⊆
          neighbors (structureAt (2 ^ (k + 1))) (M + r, ((2 ^ (k + 1) : ℕ) : ℤ) - r) := by
        intro x hx
        simp only [Finset.mem_image] at hx
        rcases hx with ⟨y, hy, rfl⟩
        rw [mem_neighbors_structureAt] at hy ⊢
        have hpeq : (M + r, ((2 ^ (k + 1) : ℕ) : ℤ) - r) = shiftPt M h (h + (r - h), M - (r - h)) := by
          simp only [shiftPt, Prod.mk.injEq]; omega
        rw [hpeq, ← shiftEdge_mkEdge]
        exact hsubR ((mem_image_shiftEdge M h (structureAt (2 ^ k)) _).mpr (by rwa [shiftEdge_cancel]))
      have hinj : Function.Injective (shiftPt M h) := fun a b hab => by
        rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; simp only [shiftPt, Prod.mk.injEq] at hab ⊢; omega
      calc 2 ≤ (neighbors (structureAt (2 ^ k)) (h + (r - h), M - (r - h))).card := hcard0
        _ = ((neighbors (structureAt (2 ^ k)) (h + (r - h), M - (r - h))).image (shiftPt M h)).card :=
            (Finset.card_image_of_injective _ hinj).symm
        _ ≤ (neighbors (structureAt (2 ^ (k + 1))) (M + r, ((2 ^ (k + 1) : ℕ) : ℤ) - r)).card :=
            Finset.card_le_card hsub_n

lemma wf_all (k : ℕ) (hk : 1 ≤ k) : WF k := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      intro r hr1 hr2; simp at hr2; omega
    | succ k' =>
      exact wf_succ (k' + 1) (by omega) (ih (by omega))

lemma swapEdge_shiftEdge (c d : ℤ) (e : Edge) :
    swapEdge (shiftEdge c d e) = shiftEdge d c (swapEdge e) := by
  unfold swapEdge
  rw [shiftEdge_mkEdge]
  rfl

end OMA_A194443_H2

private lemma h1_proof : OMA.R_oeis_a194443_R1.H1 := by
  intro k j hk hj
  open OMA.S_oeis_a194443 OMA_A194443_H2 in
  have hL := copy_left_of_WF k hk (wf_all k hk) j hj
  have hcast1 : ((2 ^ (k - 1) : ℕ) : ℤ) = (2 : ℤ) ^ (k - 1) := by push_cast; rfl
  have hcast2 : ((2 ^ k : ℕ) : ℤ) = (2 : ℤ) ^ k := by push_cast; rfl
  have hL' :
      (structureAt (2 ^ k + j)).filter (fun e : Edge =>
        ((e.1.1 - 2 ^ (k - 1), e.1.2 - 2 ^ k), (e.2.1 - 2 ^ (k - 1), e.2.2 - 2 ^ k)) ∈
          structureAt (2 ^ k)) =
      (structureAt j).image (fun e : Edge =>
        ((e.1.1 + 2 ^ (k - 1), e.1.2 + 2 ^ k), (e.2.1 + 2 ^ (k - 1), e.2.2 + 2 ^ k))) := by
    ext e
    have hLe := Finset.ext_iff.mp hL e
    simp only [Finset.mem_filter, Finset.mem_image, shiftEdge, shiftPt, hcast1, hcast2,
               ← sub_eq_add_neg] at hLe ⊢
    exact hLe
  refine ⟨hL', ?_⟩
  ext e
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨heS, hun⟩
    have hpt_e : ptLe e.1 e.2 = true := (structureAt_canon (2 ^ k + j) e heS).1
    have hswS : swapEdge e ∈ structureAt (2 ^ k + j) := swap_structureAt (2 ^ k + j) e heS
    have hun_sh : shiftEdge (-((2 : ℤ) ^ k)) (-((2 : ℤ) ^ (k - 1))) e ∈ structureAt (2 ^ k) := by
      simpa [shiftEdge, shiftPt, sub_eq_add_neg] using hun
    have hsw_un : shiftEdge (-((2 : ℤ) ^ (k - 1))) (-((2 : ℤ) ^ k)) (swapEdge e) ∈ structureAt (2 ^ k) := by
      rw [← swapEdge_shiftEdge]
      exact swap_structureAt (2 ^ k) _ hun_sh
    have hmemL : swapEdge e ∈ (structureAt (2 ^ k + j)).filter (fun e : Edge =>
        ((e.1.1 - 2 ^ (k - 1), e.1.2 - 2 ^ k), (e.2.1 - 2 ^ (k - 1), e.2.2 - 2 ^ k)) ∈
          structureAt (2 ^ k)) := by
      rw [Finset.mem_filter]
      exact ⟨hswS, by simpa [shiftEdge, shiftPt, sub_eq_add_neg] using hsw_un⟩
    rw [hL', Finset.mem_image] at hmemL
    rcases hmemL with ⟨e0, he0, heq⟩
    refine ⟨swapEdge e0, swap_structureAt j e0 he0, ?_⟩
    have hsw_eq := congrArg swapEdge heq
    rw [swapEdge_invol hpt_e] at hsw_eq
    rw [← hsw_eq]
    have hshift_eq : ((e0.1.1 + 2 ^ (k - 1), e0.1.2 + 2 ^ k), (e0.2.1 + 2 ^ (k - 1), e0.2.2 + 2 ^ k)) =
        shiftEdge ((2 : ℤ) ^ (k - 1)) ((2 : ℤ) ^ k) e0 := rfl
    rw [hshift_eq, swapEdge_shiftEdge]; rfl
  · rintro ⟨e0, he0, rfl⟩
    have hsw0 : swapEdge e0 ∈ structureAt j := swap_structureAt j e0 he0
    have hmemL : shiftEdge ((2 : ℤ) ^ (k - 1)) ((2 : ℤ) ^ k) (swapEdge e0) ∈
        (structureAt (2 ^ k + j)).filter (fun e : Edge =>
          ((e.1.1 - 2 ^ (k - 1), e.1.2 - 2 ^ k), (e.2.1 - 2 ^ (k - 1), e.2.2 - 2 ^ k)) ∈
            structureAt (2 ^ k)) := by
      rw [hL', Finset.mem_image]
      exact ⟨swapEdge e0, hsw0, rfl⟩
    rw [Finset.mem_filter] at hmemL
    have hpt_e0 : ptLe e0.1 e0.2 = true := (structureAt_canon j e0 he0).1
    have hcomm3 : swapEdge (shiftEdge ((2 : ℤ) ^ (k - 1)) ((2 : ℤ) ^ k) (swapEdge e0)) =
        ((e0.1.1 + 2 ^ k, e0.1.2 + 2 ^ (k - 1)), (e0.2.1 + 2 ^ k, e0.2.2 + 2 ^ (k - 1))) := by
      rw [swapEdge_shiftEdge, swapEdge_invol hpt_e0]; rfl
    refine ⟨?_, ?_⟩
    · rw [← hcomm3]; exact swap_structureAt (2 ^ k + j) _ hmemL.1
    · have hcancel : ((e0.1.1 + 2 ^ k - 2 ^ k, e0.1.2 + 2 ^ (k - 1) - 2 ^ (k - 1)),
          (e0.2.1 + 2 ^ k - 2 ^ k, e0.2.2 + 2 ^ (k - 1) - 2 ^ (k - 1))) = e0 := by
        rcases e0 with ⟨⟨a, b⟩, ⟨c, d⟩⟩; simp
      rw [hcancel]
      exact structureAt_mono hj he0


section H2Proof

open OMA.S_oeis_a194443 OMA_A194443_H2

private lemma overlap_vertex_cases (h : ℕ) (p : Point)
    (hp : p ∈ vertices (structureAt (2 * h)))
    (hp' : (p.1 - (h : ℤ), p.2 + (h : ℤ)) ∈ vertices (structureAt (2 * h))) :
    p = (2 * (h : ℤ), (h : ℤ)) ∨
    p = (2 * (h : ℤ) - 1, (h : ℤ) - 2) ∨
    p = (2 * (h : ℤ) - 2, (h : ℤ) - 1) ∨
    p = (2 * (h : ℤ) - 3, (h : ℤ) - 3) := by
  have hb := structureAt_bounds (2 * h) p hp
  have hb' := structureAt_bounds (2 * h) (p.1 - (h : ℤ), p.2 + (h : ℤ)) hp'
  have hng := no_gap_wedge (2 * h) p hp
  have hng' := no_gap_wedge_sym (2 * h) (p.1 - (h : ℤ), p.2 + (h : ℤ)) hp'
  rcases p with ⟨x, y⟩
  dsimp only at hb hb' hng hng'
  have hM : ((2 * h : ℕ) : ℤ) = 2 * (h : ℤ) := by push_cast; rfl
  rw [hM] at hb hb'
  set a : ℤ := x - 2 * y
  set b : ℤ := y - 2 * x + 3 * (h : ℤ)
  have ha : a ≤ 0 ∨ a = 3 := by omega
  have hb_cases : b ≤ 0 ∨ b = 3 := by omega
  have h2ab : 0 ≤ 2 * a + b := by omega
  have ha2b : 0 ≤ a + 2 * b := by omega
  rcases ha with ha0 | ha3 <;> rcases hb_cases with hb0 | hb3
  · left; simp only [Prod.mk.injEq]; omega
  · right; right; left; simp only [Prod.mk.injEq]; omega
  · right; left; simp only [Prod.mk.injEq]; omega
  · right; right; right; simp only [Prod.mk.injEq]; omega

private lemma overlap_edge_unique (k : ℕ) (hk : 1 ≤ k) (e : Edge)
    (h1 : shiftEdge (-((2 ^ (k - 1) : ℕ) : ℤ)) (-((2 ^ k : ℕ) : ℤ)) e ∈ structureAt (2 ^ k))
    (h2 : shiftEdge (-((2 ^ k : ℕ) : ℤ)) (-((2 ^ (k - 1) : ℕ) : ℤ)) e ∈ structureAt (2 ^ k)) :
    2 ≤ k ∧
    e = mkEdge (((2 ^ k : ℕ) : ℤ) + ((2 ^ (k - 1) : ℕ) : ℤ) - 2,
                ((2 ^ k : ℕ) : ℤ) + ((2 ^ (k - 1) : ℕ) : ℤ) - 1)
               (((2 ^ k : ℕ) : ℤ) + ((2 ^ (k - 1) : ℕ) : ℤ) - 1,
                ((2 ^ k : ℕ) : ℤ) + ((2 ^ (k - 1) : ℕ) : ℤ) - 2) := by
  set h : ℕ := 2 ^ (k - 1)
  have hM : 2 ^ k = 2 * h := two_pow_eq_double k hk
  have hM_int : ((2 ^ k : ℕ) : ℤ) = 2 * (h : ℤ) := by exact_mod_cast hM
  set e1 : Edge := shiftEdge (-(h : ℤ)) (-((2 ^ k : ℕ) : ℤ)) e
  set e2 : Edge := shiftEdge (-((2 ^ k : ℕ) : ℤ)) (-(h : ℤ)) e
  have he1_in : e1 ∈ structureAt (2 * h) := hM ▸ h1
  have he2_in : e2 ∈ structureAt (2 * h) := hM ▸ h2
  have hv1 := overlap_vertex_cases h e1.1 (mem_vertices_of_mem he1_in).1 (by
    have hpt := (mem_vertices_of_mem he2_in).1
    have heq : (e1.1.1 - (h : ℤ), e1.1.2 + (h : ℤ)) = e2.1 := by
      simp only [e1, e2, shiftEdge, shiftPt, Prod.mk.injEq]; omega
    rwa [heq])
  have hv2 := overlap_vertex_cases h e1.2 (mem_vertices_of_mem he1_in).2 (by
    have hpt := (mem_vertices_of_mem he2_in).2
    have heq : (e1.2.1 - (h : ℤ), e1.2.2 + (h : ℤ)) = e2.2 := by
      simp only [e1, e2, shiftEdge, shiftPt, Prod.mk.injEq]; omega
    rwa [heq])
  have hunit := structureAt_unit (2 * h) e1 he1_in
  have he1_eq : e1 = mkEdge (2 * (h : ℤ) - 2, (h : ℤ) - 1) (2 * (h : ℤ) - 1, (h : ℤ) - 2) := by
    rcases hunit with ⟨hpt, hne, h1', h2', h3', h4'⟩
    have hmk : mkEdge (2 * (h : ℤ) - 2, (h : ℤ) - 1) (2 * (h : ℤ) - 1, (h : ℤ) - 2) =
        ((2 * (h : ℤ) - 2, (h : ℤ) - 1), (2 * (h : ℤ) - 1, (h : ℤ) - 2)) := by
      unfold mkEdge; rw [if_pos]; rw [ptLe_iff]; omega
    rw [hmk]
    rcases hv1 with hp1 | hp1 | hp1 | hp1 <;> rcases hv2 with hp2 | hp2 | hp2 | hp2
    · exfalso; rw [hp1, hp2] at hne; exact hne (by simp)
    · exfalso; rw [hp1, hp2] at h3'; dsimp only at h3'; omega
    · exfalso; rw [hp1, hp2] at h1'; dsimp only at h1'; omega
    · exfalso; rw [hp1, hp2] at h1'; dsimp only at h1'; omega
    · exfalso; rw [hp1, hp2] at h4'; dsimp only at h4'; omega
    · exfalso; rw [hp1, hp2] at hne; exact hne (by simp)
    · exfalso; rw [hp1, hp2] at hpt; rw [ptLe_iff] at hpt; dsimp only at hpt; omega
    · exfalso; rw [hp1, hp2] at h1'; dsimp only at h1'; omega
    · exfalso; rw [hp1, hp2] at h2'; dsimp only at h2'; omega
    · exact Prod.ext hp1 hp2
    · exfalso; rw [hp1, hp2] at hne; exact hne (by simp)
    · exfalso; rw [hp1, hp2] at h3'; dsimp only at h3'; omega
    · exfalso; rw [hp1, hp2] at h2'; dsimp only at h2'; omega
    · exfalso; rw [hp1, hp2] at h2'; dsimp only at h2'; omega
    · exfalso; rw [hp1, hp2] at h4'; dsimp only at h4'; omega
    · exfalso; rw [hp1, hp2] at hne; exact hne (by simp)
  have hk2 : 2 ≤ k := by
    have hb := (structureAt_bounds (2 * h) e1.2 (mem_vertices_of_mem he1_in).2).2.1
    have he2y : e1.2.2 = (h : ℤ) - 2 := by
      rw [he1_eq]
      have : mkEdge (2 * (h : ℤ) - 2, (h : ℤ) - 1) (2 * (h : ℤ) - 1, (h : ℤ) - 2) =
          ((2 * (h : ℤ) - 2, (h : ℤ) - 1), (2 * (h : ℤ) - 1, (h : ℤ) - 2)) := by
        unfold mkEdge; rw [if_pos]; rw [ptLe_iff]; omega
      rw [this]
    have hh2 : 2 ≤ h := by omega
    by_contra hlt
    have hk1 : k = 1 := by omega
    subst hk1
    simp [h] at hh2
  refine ⟨hk2, ?_⟩
  have he_from_e1 : e = shiftEdge (h : ℤ) ((2 ^ k : ℕ) : ℤ) e1 := by
    rcases e with ⟨⟨a, b⟩, ⟨c, d⟩⟩
    simp only [e1, shiftEdge, shiftPt, Prod.mk.injEq]; omega
  rw [he_from_e1, he1_eq, shiftEdge_mkEdge]
  congr 1 <;> (simp only [shiftPt, Prod.mk.injEq]; omega)

end H2Proof

theorem OMA.solution : OMA.R_oeis_a194443_R1.H2 := by
  intro k j hk hj1 hj
  open OMA.S_oeis_a194443 OMA_A194443_H2 in
  obtain ⟨hL, hR⟩ := h1_proof k j hk hj
  obtain ⟨hL', hR'⟩ := h1_proof k (j - 1) hk (by omega)
  have hcast1 : ((2 ^ (k - 1) : ℕ) : ℤ) = (2 : ℤ) ^ (k - 1) := by push_cast; rfl
  have hcast2 : ((2 ^ k : ℕ) : ℤ) = (2 : ℤ) ^ k := by push_cast; rfl
  set eStar : Edge :=
    mkEdge (((2 ^ k : ℕ) : ℤ) + ((2 ^ (k - 1) : ℕ) : ℤ) - 2,
            ((2 ^ k : ℕ) : ℤ) + ((2 ^ (k - 1) : ℕ) : ℤ) - 1)
           (((2 ^ k : ℕ) : ℤ) + ((2 ^ (k - 1) : ℕ) : ℤ) - 1,
            ((2 ^ k : ℕ) : ℤ) + ((2 ^ (k - 1) : ℕ) : ℤ) - 2)
  set P : Edge → Prop := fun e =>
    ((e.1.1 - 2 ^ (k - 1), e.1.2 - 2 ^ k), (e.2.1 - 2 ^ (k - 1), e.2.2 - 2 ^ k)) ∈
      structureAt (2 ^ k)
  set Q : Edge → Prop := fun e =>
    ((e.1.1 - 2 ^ k, e.1.2 - 2 ^ (k - 1)), (e.2.1 - 2 ^ k, e.2.2 - 2 ^ (k - 1))) ∈
      structureAt (2 ^ k)
  have hsub_star :
      ((structureAt (2 ^ k + j) \ structureAt (2 ^ k + j - 1)).filter (fun e => P e ∧ Q e)) ⊆
        {eStar} := by
    intro e he
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_singleton] at he ⊢
    have hp : shiftEdge (-((2 ^ (k - 1) : ℕ) : ℤ)) (-((2 ^ k : ℕ) : ℤ)) e ∈ structureAt (2 ^ k) := by
      simpa [P, shiftEdge, shiftPt, hcast1, hcast2, sub_eq_add_neg] using he.2.1
    have hq : shiftEdge (-((2 ^ k : ℕ) : ℤ)) (-((2 ^ (k - 1) : ℕ) : ℤ)) e ∈ structureAt (2 ^ k) := by
      simpa [Q, shiftEdge, shiftPt, hcast1, hcast2, sub_eq_add_neg] using he.2.2
    exact (overlap_edge_unique k hk e hp hq).2
  by_cases hcond : 2 ≤ k ∧ j = 2 ^ k - 1
  · rcases hcond with ⟨hk2, hj_eq⟩
    rw [if_pos ⟨hk2, hj_eq⟩]
    set h : ℕ := 2 ^ (k - 1)
    have hM : 2 ^ k = 2 * h := two_pow_eq_double k hk
    have hh2 : 2 ≤ h := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    set e1 : Edge := mkEdge (2 * ((h - 1 : ℕ) : ℤ), ((h - 1 : ℕ) : ℤ))
                            (2 * ((h - 1 : ℕ) : ℤ) + 1, ((h - 1 : ℕ) : ℤ) - 1)
    have he1_in : e1 ∈ structureAt j := by
      have hj_eq' : j = 2 * (h - 1) + 1 := by omega
      rw [hj_eq']
      exact (staircase_all (h - 1)).2.2 (by omega)
    have he1_notin : e1 ∉ structureAt (j - 1) := by
      intro hmem
      have hv := (mem_vertices_of_mem hmem).2
      have hpt : e1.2 = (2 * ((h - 1 : ℕ) : ℤ) + 1, ((h - 1 : ℕ) : ℤ) - 1) := by
        dsimp only [e1]; unfold mkEdge; rw [if_pos]; rw [ptLe_iff]; omega
      have hb := (structureAt_bounds (j - 1) e1.2 hv).2.2.1
      rw [hpt] at hb
      omega
    have heStar_eq_L : eStar =
        ((e1.1.1 + 2 ^ (k - 1), e1.1.2 + 2 ^ k), (e1.2.1 + 2 ^ (k - 1), e1.2.2 + 2 ^ k)) := by
      dsimp only [eStar, e1]
      have : mkEdge (2 * ((h - 1 : ℕ) : ℤ), ((h - 1 : ℕ) : ℤ))
          (2 * ((h - 1 : ℕ) : ℤ) + 1, ((h - 1 : ℕ) : ℤ) - 1) =
          ((2 * ((h - 1 : ℕ) : ℤ), ((h - 1 : ℕ) : ℤ)),
           (2 * ((h - 1 : ℕ) : ℤ) + 1, ((h - 1 : ℕ) : ℤ) - 1)) := by
        unfold mkEdge; rw [if_pos]; rw [ptLe_iff]; omega
      have h2s : mkEdge (((2 ^ k : ℕ) : ℤ) + (h : ℤ) - 2, ((2 ^ k : ℕ) : ℤ) + (h : ℤ) - 1)
          (((2 ^ k : ℕ) : ℤ) + (h : ℤ) - 1, ((2 ^ k : ℕ) : ℤ) + (h : ℤ) - 2) =
          ((((2 ^ k : ℕ) : ℤ) + (h : ℤ) - 2, ((2 ^ k : ℕ) : ℤ) + (h : ℤ) - 1),
           (((2 ^ k : ℕ) : ℤ) + (h : ℤ) - 1, ((2 ^ k : ℕ) : ℤ) + (h : ℤ) - 2)) := by
        unfold mkEdge; rw [if_pos]; rw [ptLe_iff]; omega
      rw [this, h2s]
      simp only [Prod.mk.injEq]
      have hc1 : (2 : ℤ) ^ (k - 1) = (h : ℤ) := by exact_mod_cast (rfl : 2 ^ (k - 1) = h)
      have hc2 : (2 : ℤ) ^ k = 2 * (h : ℤ) := by exact_mod_cast hM
      have hM_int : ((2 ^ k : ℕ) : ℤ) = 2 * (h : ℤ) := by exact_mod_cast hM
      omega
    have heStar_eq_R : eStar =
        (((swapEdge e1).1.1 + 2 ^ k, (swapEdge e1).1.2 + 2 ^ (k - 1)),
         ((swapEdge e1).2.1 + 2 ^ k, (swapEdge e1).2.2 + 2 ^ (k - 1))) := by
      dsimp only [eStar, e1, swapEdge]
      have h1_mk : mkEdge (2 * ((h - 1 : ℕ) : ℤ), ((h - 1 : ℕ) : ℤ))
          (2 * ((h - 1 : ℕ) : ℤ) + 1, ((h - 1 : ℕ) : ℤ) - 1) =
          ((2 * ((h - 1 : ℕ) : ℤ), ((h - 1 : ℕ) : ℤ)),
           (2 * ((h - 1 : ℕ) : ℤ) + 1, ((h - 1 : ℕ) : ℤ) - 1)) := by
        unfold mkEdge; rw [if_pos]; rw [ptLe_iff]; omega
      have hsw_mk : mkEdge (swapPt (2 * ((h - 1 : ℕ) : ℤ), ((h - 1 : ℕ) : ℤ)))
          (swapPt (2 * ((h - 1 : ℕ) : ℤ) + 1, ((h - 1 : ℕ) : ℤ) - 1)) =
          ((((h - 1 : ℕ) : ℤ) - 1, 2 * ((h - 1 : ℕ) : ℤ) + 1),
           (((h - 1 : ℕ) : ℤ), 2 * ((h - 1 : ℕ) : ℤ))) := by
        unfold mkEdge swapPt; rw [if_neg]; · simp; · rw [ptLe_false_iff]; omega
      have h2s : mkEdge (((2 ^ k : ℕ) : ℤ) + (h : ℤ) - 2, ((2 ^ k : ℕ) : ℤ) + (h : ℤ) - 1)
          (((2 ^ k : ℕ) : ℤ) + (h : ℤ) - 1, ((2 ^ k : ℕ) : ℤ) + (h : ℤ) - 2) =
          ((((2 ^ k : ℕ) : ℤ) + (h : ℤ) - 2, ((2 ^ k : ℕ) : ℤ) + (h : ℤ) - 1),
           (((2 ^ k : ℕ) : ℤ) + (h : ℤ) - 1, ((2 ^ k : ℕ) : ℤ) + (h : ℤ) - 2)) := by
        unfold mkEdge; rw [if_pos]; rw [ptLe_iff]; omega
      rw [h1_mk, hsw_mk, h2s]
      simp only [Prod.mk.injEq]
      have hc1 : (2 : ℤ) ^ (k - 1) = (h : ℤ) := by exact_mod_cast (rfl : 2 ^ (k - 1) = h)
      have hc2 : (2 : ℤ) ^ k = 2 * (h : ℤ) := by exact_mod_cast hM
      have hM_int : ((2 ^ k : ℕ) : ℤ) = 2 * (h : ℤ) := by exact_mod_cast hM
      omega
    have hmem_star : eStar ∈ (structureAt (2 ^ k + j) \ structureAt (2 ^ k + j - 1)).filter (fun e => P e ∧ Q e) := by
      have hinL : eStar ∈ (structureAt (2 ^ k + j)).filter P := by
        rw [hL, Finset.mem_image]; exact ⟨e1, he1_in, heStar_eq_L.symm⟩
      have hinR : eStar ∈ (structureAt (2 ^ k + j)).filter Q := by
        rw [hR, Finset.mem_image]; exact ⟨swapEdge e1, swap_structureAt j e1 he1_in, heStar_eq_R.symm⟩
      have hnotin : eStar ∉ structureAt (2 ^ k + j - 1) := by
        intro hmem
        have hmemL' : eStar ∈ (structureAt (2 ^ k + (j - 1))).filter P := by
          rw [Finset.mem_filter]
          exact ⟨by rwa [show 2 ^ k + (j - 1) = 2 ^ k + j - 1 by omega], (Finset.mem_filter.mp hinL).2⟩
        rw [hL', Finset.mem_image] at hmemL'
        rcases hmemL' with ⟨e0, he0, heq⟩
        have : e0 = e1 := OMA.R_oeis_a194443_R1.shift_injective (2 ^ (k - 1)) (2 ^ k) (heq.trans heStar_eq_L)
        exact he1_notin (this ▸ he0)
      rw [Finset.mem_filter, Finset.mem_sdiff]
      exact ⟨⟨(Finset.mem_filter.mp hinL).1, hnotin⟩, (Finset.mem_filter.mp hinL).2, (Finset.mem_filter.mp hinR).2⟩
    have heq_set :
        (structureAt (2 ^ k + j) \ structureAt (2 ^ k + j - 1)).filter (fun e => P e ∧ Q e) = {eStar} :=
      Finset.Subset.antisymm hsub_star (Finset.singleton_subset_iff.mpr hmem_star)
    rw [heq_set, Finset.card_singleton]
  · rw [if_neg hcond]
    have hempty :
        (structureAt (2 ^ k + j) \ structureAt (2 ^ k + j - 1)).filter (fun e => P e ∧ Q e) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      have he_eq : e = eStar := Finset.mem_singleton.mp (hsub_star he)
      subst he_eq
      simp only [Finset.mem_filter, Finset.mem_sdiff] at he
      have hp : shiftEdge (-((2 ^ (k - 1) : ℕ) : ℤ)) (-((2 ^ k : ℕ) : ℤ)) eStar ∈ structureAt (2 ^ k) := by
        simpa [P, shiftEdge, shiftPt, hcast1, hcast2, sub_eq_add_neg] using he.2.1
      have hq : shiftEdge (-((2 ^ k : ℕ) : ℤ)) (-((2 ^ (k - 1) : ℕ) : ℤ)) eStar ∈ structureAt (2 ^ k) := by
        simpa [Q, shiftEdge, shiftPt, hcast1, hcast2, sub_eq_add_neg] using he.2.2
      have hk2 : 2 ≤ k := (overlap_edge_unique k hk eStar hp hq).1
      have hj_ne : j ≠ 2 ^ k - 1 := fun hj_eq => hcond ⟨hk2, hj_eq⟩
      set h : ℕ := 2 ^ (k - 1)
      have hM : 2 ^ k = 2 * h := two_pow_eq_double k hk
      have hh2 : 2 ≤ h := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      set e1 : Edge := mkEdge (2 * ((h - 1 : ℕ) : ℤ), ((h - 1 : ℕ) : ℤ))
                              (2 * ((h - 1 : ℕ) : ℤ) + 1, ((h - 1 : ℕ) : ℤ) - 1)
      have heStar_eq_L : eStar =
          ((e1.1.1 + 2 ^ (k - 1), e1.1.2 + 2 ^ k), (e1.2.1 + 2 ^ (k - 1), e1.2.2 + 2 ^ k)) := by
        dsimp only [eStar, e1]
        have : mkEdge (2 * ((h - 1 : ℕ) : ℤ), ((h - 1 : ℕ) : ℤ))
            (2 * ((h - 1 : ℕ) : ℤ) + 1, ((h - 1 : ℕ) : ℤ) - 1) =
            ((2 * ((h - 1 : ℕ) : ℤ), ((h - 1 : ℕ) : ℤ)),
             (2 * ((h - 1 : ℕ) : ℤ) + 1, ((h - 1 : ℕ) : ℤ) - 1)) := by
          unfold mkEdge; rw [if_pos]; rw [ptLe_iff]; omega
        have h2s : mkEdge (((2 ^ k : ℕ) : ℤ) + (h : ℤ) - 2, ((2 ^ k : ℕ) : ℤ) + (h : ℤ) - 1)
            (((2 ^ k : ℕ) : ℤ) + (h : ℤ) - 1, ((2 ^ k : ℕ) : ℤ) + (h : ℤ) - 2) =
            ((((2 ^ k : ℕ) : ℤ) + (h : ℤ) - 2, ((2 ^ k : ℕ) : ℤ) + (h : ℤ) - 1),
             (((2 ^ k : ℕ) : ℤ) + (h : ℤ) - 1, ((2 ^ k : ℕ) : ℤ) + (h : ℤ) - 2)) := by
          unfold mkEdge; rw [if_pos]; rw [ptLe_iff]; omega
        rw [this, h2s]
        simp only [Prod.mk.injEq]
        have hc1 : (2 : ℤ) ^ (k - 1) = (h : ℤ) := by exact_mod_cast (rfl : 2 ^ (k - 1) = h)
        have hc2 : (2 : ℤ) ^ k = 2 * (h : ℤ) := by exact_mod_cast hM
        have hM_int : ((2 ^ k : ℕ) : ℤ) = 2 * (h : ℤ) := by exact_mod_cast hM
        omega
      rcases Nat.lt_or_gt_of_ne hj_ne with hj_lt | hj_gt
      · have hmemL : eStar ∈ (structureAt (2 ^ k + j)).filter P := Finset.mem_filter.mpr ⟨he.1.1, he.2.1⟩
        rw [hL, Finset.mem_image] at hmemL
        rcases hmemL with ⟨e0, he0, heq⟩
        have : e0 = e1 := OMA.R_oeis_a194443_R1.shift_injective (2 ^ (k - 1)) (2 ^ k) (heq.trans heStar_eq_L)
        subst this
        have hv := (mem_vertices_of_mem he0).2
        have hpt : e1.2 = (2 * ((h - 1 : ℕ) : ℤ) + 1, ((h - 1 : ℕ) : ℤ) - 1) := by
          dsimp only [e1]; unfold mkEdge; rw [if_pos]; rw [ptLe_iff]; omega
        have hb := (structureAt_bounds j e1.2 hv).2.2.1
        rw [hpt] at hb
        omega
      · have hj_eq : j = 2 ^ k := by omega
        have he1_in : e1 ∈ structureAt (j - 1) := by
          have : j - 1 = 2 * (h - 1) + 1 := by omega
          rw [this]; exact (staircase_all (h - 1)).2.2 (by omega)
        have hmemL' : eStar ∈ (structureAt (2 ^ k + (j - 1))).filter P := by
          rw [hL', Finset.mem_image]; exact ⟨e1, he1_in, heStar_eq_L.symm⟩
        have : eStar ∈ structureAt (2 ^ k + j - 1) := by
          rw [show 2 ^ k + j - 1 = 2 ^ k + (j - 1) by omega]
          exact (Finset.mem_filter.mp hmemL').1
        exact he.1.2 this
    rw [hempty, Finset.card_empty]
