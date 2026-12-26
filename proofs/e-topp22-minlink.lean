import OMAStatements.S_e_topp22_minlink
import Mathlib

namespace OMA.S_e_topp22_minlink

/-! ### Section 1: Segment & Visibility Lemmas -/

lemma left_mem_seg (p q : Pt) : p ∈ seg p q :=
  ⟨0, le_rfl, zero_le_one, by ring, by ring⟩

lemma right_mem_seg (p q : Pt) : q ∈ seg p q :=
  ⟨1, zero_le_one, le_rfl, by ring, by ring⟩

lemma seg_symm (p q : Pt) : seg p q = seg q p := by
  ext r
  constructor <;> rintro ⟨t, h0, h1, hx, hy⟩
  · exact ⟨1 - t, by linarith, by linarith, by linarith, by linarith⟩
  · exact ⟨1 - t, by linarith, by linarith, by linarith, by linarith⟩

lemma visible_symm (D : Set Pt) (p q : Pt) : Visible D p q ↔ Visible D q p := by
  unfold Visible
  rw [seg_symm]

lemma visible_self_of_mem {D : Set Pt} {p : Pt} (hp : p ∈ D) : Visible D p p := by
  intro r hr
  rcases hr with ⟨t, _, _, hx, hy⟩
  have h1 : r.1 = p.1 := by linarith
  have h2 : r.2 = p.2 := by linarith
  have heq : r = p := Prod.ext h1 h2
  rwa [heq]

lemma visible_left_mem {D : Set Pt} {p q : Pt} (h : Visible D p q) : p ∈ D :=
  h (left_mem_seg p q)

lemma visible_right_mem {D : Set Pt} {p q : Pt} (h : Visible D p q) : q ∈ D :=
  h (right_mem_seg p q)

lemma visible_mono {D₁ D₂ : Set Pt} (hsub : D₁ ⊆ D₂) {p q : Pt} (h : Visible D₁ p q) :
    Visible D₂ p q :=
  Set.Subset.trans h hsub

/-! ### Section 2: Link Paths & Link-Distance Metric Axioms -/

lemma hasLinkPath_right_mem {D : Set Pt} :
    ∀ {k : ℕ} {s t : Pt}, HasLinkPath D k s t → t ∈ D
  | 0, _, _, ⟨rfl, hs⟩ => hs
  | _ + 1, _, _, ⟨_, _, hvis⟩ => visible_right_mem hvis

lemma hasLinkPath_left_mem {D : Set Pt} :
    ∀ {k : ℕ} {s t : Pt}, HasLinkPath D k s t → s ∈ D
  | 0, _, _, ⟨_, hs⟩ => hs
  | _ + 1, _, _, ⟨_, hw, _⟩ => hasLinkPath_left_mem hw

lemma hasLinkPath_step_mono {D : Set Pt} {k : ℕ} {s t : Pt}
    (h : HasLinkPath D k s t) : HasLinkPath D (k + 1) s t :=
  ⟨t, h, visible_self_of_mem (hasLinkPath_right_mem h)⟩

lemma hasLinkPath_le_mono {D : Set Pt} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) {s t : Pt}
    (h : HasLinkPath D k₁ s t) : HasLinkPath D k₂ s t := by
  induction hle with
  | refl => exact h
  | step _ ih => exact hasLinkPath_step_mono ih

lemma hasLinkPath_trans {D : Set Pt} {k₁ k₂ : ℕ} {s t u : Pt}
    (h1 : HasLinkPath D k₁ s t) (h2 : HasLinkPath D k₂ t u) :
    HasLinkPath D (k₁ + k₂) s u := by
  induction k₂ generalizing u with
  | zero =>
      rcases h2 with ⟨rfl, _⟩
      simpa using h1
  | succ k ih =>
      rcases h2 with ⟨w, hw, hwu⟩
      exact ⟨w, ih hw, hwu⟩

lemma hasLinkPath_symm {D : Set Pt} :
    ∀ {k : ℕ} {s t : Pt}, HasLinkPath D k s t → HasLinkPath D k t s
  | 0, _, _, ⟨rfl, hs⟩ => ⟨rfl, hs⟩
  | k + 1, s, t, ⟨w, hsw, hwt⟩ => by
      have h1 : HasLinkPath D 1 t w :=
        ⟨t, ⟨rfl, visible_right_mem hwt⟩, (visible_symm D w t).mp hwt⟩
      have h2 : HasLinkPath D k w s := hasLinkPath_symm hsw
      have htot := hasLinkPath_trans h1 h2
      simpa [Nat.add_comm] using htot

lemma hasLinkPath_mono_domain {D₁ D₂ : Set Pt} (hsub : D₁ ⊆ D₂) :
    ∀ {k : ℕ} {s t : Pt}, HasLinkPath D₁ k s t → HasLinkPath D₂ k s t
  | 0, _, _, ⟨rfl, hs⟩ => ⟨rfl, hsub hs⟩
  | _ + 1, _, _, ⟨w, hw, hwt⟩ => ⟨w, hasLinkPath_mono_domain hsub hw, visible_mono hsub hwt⟩

lemma linkDist_le_of_hasLinkPath {D : Set Pt} {m : ℕ} {s t : Pt}
    (h : HasLinkPath D m s t) : linkDist D s t ≤ (m : ENat) :=
  sInf_le ⟨m, rfl, h⟩

lemma hasLinkPath_of_linkDist_le {D : Set Pt} {k : ℕ} {s t : Pt}
    (h : linkDist D s t ≤ (k : ENat)) : HasLinkPath D k s t := by
  have hne : ({x : ENat | ∃ m : ℕ, x = (m : ENat) ∧ HasLinkPath D m s t}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    unfold linkDist at h
    rw [hemp, sInf_empty] at h
    exact (ENat.coe_ne_top k) (top_unique h)
  have hmem : linkDist D s t ∈ {x : ENat | ∃ m : ℕ, x = (m : ENat) ∧ HasLinkPath D m s t} :=
    csInf_mem hne
  rcases hmem with ⟨m, hm_eq, hm_path⟩
  have hmk : m ≤ k := by
    have : (m : ENat) ≤ (k : ENat) := hm_eq ▸ h
    exact Nat.cast_le.mp this
  exact hasLinkPath_le_mono hmk hm_path

lemma linkDist_le_iff_hasLinkPath (D : Set Pt) (s t : Pt) (k : ℕ) :
    linkDist D s t ≤ (k : ENat) ↔ HasLinkPath D k s t :=
  ⟨hasLinkPath_of_linkDist_le, linkDist_le_of_hasLinkPath⟩

lemma linkDist_self_of_mem (D : Set Pt) (s : Pt) (hs : s ∈ D) : linkDist D s s = 0 :=
  le_antisymm (linkDist_le_of_hasLinkPath (m := 0) ⟨rfl, hs⟩) zero_le

lemma linkDist_symm (D : Set Pt) (s t : Pt) : linkDist D s t = linkDist D t s := by
  unfold linkDist
  congr 1
  ext x
  constructor <;> rintro ⟨m, rfl, hm⟩
  · exact ⟨m, rfl, hasLinkPath_symm hm⟩
  · exact ⟨m, rfl, hasLinkPath_symm hm⟩

lemma linkDist_triangle (D : Set Pt) (s t u : Pt) :
    linkDist D s u ≤ linkDist D s t + linkDist D t u := by
  cases h1 : linkDist D s t with
  | top => simp
  | coe m₁ =>
      cases h2 : linkDist D t u with
      | top => simp
      | coe m₂ =>
          have hp1 : HasLinkPath D m₁ s t := (linkDist_le_iff_hasLinkPath D s t m₁).mp (le_of_eq h1)
          have hp2 : HasLinkPath D m₂ t u := (linkDist_le_iff_hasLinkPath D t u m₂).mp (le_of_eq h2)
          have hp := hasLinkPath_trans hp1 hp2
          simpa [Nat.cast_add] using linkDist_le_of_hasLinkPath hp

lemma linkDist_mono_domain (D₁ D₂ : Set Pt) (s t : Pt) (hsub : D₁ ⊆ D₂) :
    linkDist D₂ s t ≤ linkDist D₁ s t := by
  apply le_sInf
  rintro x ⟨m, rfl, hm⟩
  exact linkDist_le_of_hasLinkPath (hasLinkPath_mono_domain hsub hm)

/-! ### Section 3: Convex & Star-Shaped Domain Characterizations -/

lemma convex_iff_linkDist_le_one (D : Set Pt) :
    IsConvexDomain D ↔ ∀ s ∈ D, ∀ t ∈ D, linkDist D s t ≤ 1 := by
  constructor
  · intro hconv s hs t ht
    have h1 : HasLinkPath D 1 s t := ⟨s, ⟨rfl, hs⟩, hconv s hs t ht⟩
    simpa using linkDist_le_of_hasLinkPath h1
  · intro hle s hs t ht
    have h1 : HasLinkPath D 1 s t :=
      (linkDist_le_iff_hasLinkPath D s t 1).mp (by simpa using hle s hs t ht)
    rcases h1 with ⟨w, ⟨rfl, _⟩, hvis⟩
    exact hvis

lemma starShaped_linkDist_le_two (D : Set Pt) (c : Pt) (hc : c ∈ D)
    (hstar : ∀ p ∈ D, Visible D c p) (s : Pt) (hs : s ∈ D) (t : Pt) (ht : t ∈ D) :
    linkDist D s t ≤ 2 := by
  have hsc : Visible D s c := (visible_symm D c s).mp (hstar s hs)
  have hct : Visible D c t := hstar t ht
  have h2 : HasLinkPath D 2 s t := ⟨c, ⟨s, ⟨rfl, hs⟩, hsc⟩, hct⟩
  simpa using linkDist_le_of_hasLinkPath h2

/-! ### Section 4: Suri / MRW Visibility-Wavefront Layering -/

lemma mem_visRegion_iff (D : Set Pt) (s t : Pt) :
    ∀ k : ℕ, t ∈ visRegion D s k ↔ HasLinkPath D k s t
  | 0 => by
      simp only [visRegion, Set.mem_setOf_eq, HasLinkPath]
      constructor
      · rintro ⟨rfl, hs⟩; exact ⟨rfl, hs⟩
      · rintro ⟨rfl, hs⟩; exact ⟨rfl, hs⟩
  | k + 1 => by
      simp only [visRegion, Set.mem_setOf_eq, HasLinkPath]
      constructor
      · rintro ⟨w, hw, hwt⟩
        exact ⟨w, (mem_visRegion_iff D s w k).mp hw, hwt⟩
      · rintro ⟨w, hw, hwt⟩
        exact ⟨w, (mem_visRegion_iff D s w k).mpr hw, hwt⟩

lemma visRegion_theorem (D : Set Pt) (s t : Pt) (k : ℕ) :
    (t ∈ visRegion D s k ↔ HasLinkPath D k s t) ∧
    visRegion D s k ⊆ visRegion D s (k + 1) ∧
    (linkDist D s t ≤ (k : ENat) ↔ t ∈ visRegion D s k) := by
  refine ⟨mem_visRegion_iff D s t k, ?_, ?_⟩
  · intro p hp
    exact (mem_visRegion_iff D s p (k + 1)).mpr
      (hasLinkPath_step_mono ((mem_visRegion_iff D s p k).mp hp))
  · rw [linkDist_le_iff_hasLinkPath, mem_visRegion_iff]

/-! ### Section 5: Finite Visibility-Graph Upper Bound -/

lemma visGraphWalk_implies_hasLinkPath {n : ℕ} (D : Set Pt) (V : Fin n → Pt) :
    ∀ {k : ℕ} {i j : Fin n}, VisGraphWalk D V k i j → HasLinkPath D k (V i) (V j)
  | 0, _, _, ⟨rfl, hi⟩ => ⟨rfl, hi⟩
  | _ + 1, _, _, ⟨r, hr, hrj⟩ => ⟨V r, visGraphWalk_implies_hasLinkPath D V hr, hrj⟩

lemma visGraphWalk_linkDist_le {n k : ℕ} (D : Set Pt) (V : Fin n → Pt) (i j : Fin n)
    (hw : VisGraphWalk D V k i j) : linkDist D (V i) (V j) ≤ (k : ENat) :=
  linkDist_le_of_hasLinkPath (visGraphWalk_implies_hasLinkPath D V hw)

/-! ### Section 6: Exact `Θ(k)` Alternating Comb-Maze Separation -/

lemma seg_sample_at_x {a b : Pt} {x : ℝ} (h1 : a.1 ≤ x) (h2 : x ≤ b.1) (hlt : a.1 < b.1) :
    let t : ℝ := (x - a.1) / (b.1 - a.1)
    ((x, (1 - t) * a.2 + t * b.2) : Pt) ∈ seg a b := by
  intro t
  have hden : 0 < b.1 - a.1 := by linarith
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hden)
  have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
  refine ⟨t, ht0, ht1, ?_, rfl⟩
  dsimp only [t]
  field_simp [ne_of_gt hden]
  ring

lemma combDomain_two_wall_bound (k j : ℕ) (hj : j + 2 < k) {a b : Pt}
    (hvis : Visible (combDomain k) a b) (ha : a.1 ≤ (j + 1 : ℝ)) :
    b.1 < (j + 3 : ℝ) := by
  by_contra hge
  have hb : (j + 3 : ℝ) ≤ b.1 := le_of_not_gt hge
  have hab : a.1 < b.1 := by linarith
  let t1 : ℝ := ((j + 1 : ℝ) - a.1) / (b.1 - a.1)
  let t2 : ℝ := ((j + 2 : ℝ) - a.1) / (b.1 - a.1)
  let t3 : ℝ := ((j + 3 : ℝ) - a.1) / (b.1 - a.1)
  let p1 : Pt := ((j + 1 : ℝ), (1 - t1) * a.2 + t1 * b.2)
  let p2 : Pt := ((j + 2 : ℝ), (1 - t2) * a.2 + t2 * b.2)
  let p3 : Pt := ((j + 3 : ℝ), (1 - t3) * a.2 + t3 * b.2)
  have hp1 : p1 ∈ combDomain k := hvis (seg_sample_at_x ha (by linarith) hab)
  have hp2 : p2 ∈ combDomain k := hvis (seg_sample_at_x (by linarith) (by linarith) hab)
  have hp3 : p3 ∈ combDomain k := hvis (seg_sample_at_x (by linarith) hb hab)
  have hmid_t : t2 = (t1 + t3) / 2 := by
    dsimp only [t1, t2, t3]
    have hden : b.1 - a.1 ≠ 0 := ne_of_gt (by linarith)
    field_simp [hden]
    ring
  have hmid_y : p2.2 = (p1.2 + p3.2) / 2 := by
    dsimp only [p1, p2, p3]
    rw [hmid_t]
    ring
  have h1 := hp1 j (by omega) (by norm_num [p1])
  have h2 := hp2 (j + 1) (by omega) (by dsimp [p2]; push_cast; ring)
  have h3 := hp3 (j + 2) (by omega) (by dsimp [p3]; push_cast; ring)
  rcases Nat.even_or_odd j with hev | hodd
  · have hodd1 : Odd (j + 1) := hev.add_one
    have hev2 : Even (j + 2) := hodd1.add_one
    have hy1 : 1 < p1.2 := h1.1 hev
    have hy2 : p2.2 < 0 := h2.2 hodd1
    have hy3 : 1 < p3.2 := h3.1 hev2
    linarith
  · have hev1 : Even (j + 1) := hodd.add_one
    have hodd2 : Odd (j + 2) := hev1.add_one
    have hy1 : p1.2 < 0 := h1.2 hodd
    have hy2 : 1 < p2.2 := h2.1 hev1
    have hy3 : p3.2 < 0 := h3.2 hodd2
    linarith

lemma combDomain_progress_bound (k : ℕ) :
    ∀ (m : ℕ) (w : Pt),
      HasLinkPath (combDomain k) m (0, 0) w → 2 * m < k →
      w.1 < (2 * m + 1 : ℝ)
  | 0, w, hw, _ => by
      rcases hw with ⟨rfl, _⟩
      norm_num
  | m + 1, w, ⟨u, hu, huw⟩, hmk => by
      have ih := combDomain_progress_bound k m u hu (by omega)
      have hbound := combDomain_two_wall_bound k (2 * m) (by omega) huw (by
        have : ((2 * m : ℕ) + 1 : ℝ) = (2 * m + 1 : ℝ) := by push_cast; ring
        linarith)
      have hcast : ((2 * (m + 1) : ℕ) + 1 : ℝ) = ((2 * m : ℕ) + 3 : ℝ) := by push_cast; ring
      have hgoal : (2 * (m + 1 : ℕ) + 1 : ℝ) = ((2 * m : ℕ) + 3 : ℝ) := by push_cast; ring
      linarith

lemma combDomain_lower_bound (k m : ℕ)
    (h : HasLinkPath (combDomain k) m (0, 0) ((k + 1 : ℝ), 0)) : k ≤ 2 * m := by
  by_contra hlt
  have hmk : 2 * m < k := lt_of_not_ge hlt
  have hbd := combDomain_progress_bound k m ((k + 1 : ℝ), 0) h hmk
  have hle : (2 * m + 1 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast (by omega : 2 * m + 1 ≤ k + 1)
  linarith

/-- Explicit zigzag waypoint `i` (`0 ≤ i ≤ k + 1`) for the `(k + 1)`-link path in `combDomain k`. -/
def combWaypoint (k i : ℕ) : Pt :=
  if i = 0 then (0, 0)
  else if i ≤ k then ((i : ℝ), if Even (i - 1) then 2 else -1)
  else ((k + 1 : ℝ), 0)

lemma combWaypoint_mem (k i : ℕ) : combWaypoint k i ∈ combDomain k := by
  intro j hj hxj
  unfold combWaypoint at hxj ⊢
  split_ifs at hxj ⊢ with h0 hle hev
  · exfalso
    have : (0 : ℝ) < (j + 1 : ℝ) := by positivity
    linarith
  · dsimp only at hxj
    have hij : i = j + 1 := by exact_mod_cast hxj
    have hsub : i - 1 = j := by omega
    rw [hsub] at hev
    refine ⟨fun _ => by norm_num, fun hodd => False.elim ((Nat.not_odd_iff_even.mpr hev) hodd)⟩
  · dsimp only at hxj
    have hij : i = j + 1 := by exact_mod_cast hxj
    have hsub : i - 1 = j := by omega
    rw [hsub] at hev
    refine ⟨fun he => False.elim (hev he), fun _ => by norm_num⟩
  · exfalso
    have : (j + 1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ k)
    linarith

lemma combWaypoint_x (k i : ℕ) (hi : i ≤ k + 1) : (combWaypoint k i).1 = (i : ℝ) := by
  unfold combWaypoint
  by_cases h0 : i = 0
  · subst h0; simp
  · by_cases hle : i ≤ k
    · simp [h0, hle]
    · have : i = k + 1 := by omega
      subst this; simp [h0, hle]

lemma combWaypoint_visible_succ (k i : ℕ) (hi : i ≤ k) :
    Visible (combDomain k) (combWaypoint k i) (combWaypoint k (i + 1)) := by
  intro r hr
  rcases hr with ⟨t, ht0, ht1, hrx, hry⟩
  by_cases ht_eq0 : t = 0
  · subst ht_eq0
    have heq : r = combWaypoint k i := Prod.ext (by linarith) (by linarith)
    rw [heq]
    exact combWaypoint_mem k i
  · by_cases ht_eq1 : t = 1
    · subst ht_eq1
      have heq : r = combWaypoint k (i + 1) := Prod.ext (by linarith) (by linarith)
      rw [heq]
      exact combWaypoint_mem k (i + 1)
    · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_eq0)
      have ht_lt1 : t < 1 := lt_of_le_of_ne ht1 ht_eq1
      have hx1 : (combWaypoint k i).1 = (i : ℝ) := combWaypoint_x k i (by omega)
      have hx2 : (combWaypoint k (i + 1)).1 = (i + 1 : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_one] using combWaypoint_x k (i + 1) (by omega)
      have hrx' : r.1 = (i : ℝ) + t := by
        rw [hx1, hx2] at hrx
        linarith
      intro j _ hxj
      exfalso
      have h1 : (i : ℝ) < (j + 1 : ℝ) := by linarith
      have h2 : (j + 1 : ℝ) < (i + 1 : ℝ) := by linarith
      have h1' : i < j + 1 := by exact_mod_cast h1
      have h2' : j + 1 < i + 1 := by exact_mod_cast h2
      omega

lemma combDomain_upper_bound (k : ℕ) :
    HasLinkPath (combDomain k) (k + 1) (0, 0) ((k + 1 : ℝ), 0) := by
  have hbuild : ∀ i ≤ k + 1, HasLinkPath (combDomain k) i (0, 0) (combWaypoint k i) := by
    intro i
    induction i with
    | zero =>
        intro _
        have hw0 : combWaypoint k 0 = (0, 0) := by simp [combWaypoint]
        rw [hw0]
        exact ⟨rfl, hw0 ▸ combWaypoint_mem k 0⟩
    | succ m ih =>
        intro hm
        exact ⟨combWaypoint k m, ih (by omega), combWaypoint_visible_succ k m (by omega)⟩
  have hlast : combWaypoint k (k + 1) = ((k + 1 : ℝ), 0) := by
    unfold combWaypoint
    simp
  rw [← hlast]
  exact hbuild (k + 1) le_rfl

lemma combDomain_separation (k : ℕ) :
    (∀ m : ℕ, HasLinkPath (combDomain k) m (0, 0) ((k + 1 : ℝ), 0) → k ≤ 2 * m) ∧
    HasLinkPath (combDomain k) (k + 1) (0, 0) ((k + 1 : ℝ), 0) ∧
    ((((k + 1) / 2 : ℕ) : ENat) ≤ linkDist (combDomain k) (0, 0) ((k + 1 : ℝ), 0)) ∧
    linkDist (combDomain k) (0, 0) ((k + 1 : ℝ), 0) ≤ ((k + 1 : ℕ) : ENat) := by
  refine ⟨combDomain_lower_bound k, combDomain_upper_bound k, ?_,
    linkDist_le_of_hasLinkPath (combDomain_upper_bound k)⟩
  apply le_sInf
  rintro x ⟨m, rfl, hm⟩
  have hkm : k ≤ 2 * m := combDomain_lower_bound k m hm
  have hdiv : (k + 1) / 2 ≤ m := by omega
  exact Nat.cast_le.mpr hdiv

/-! ### Section 7: Main Theorem Assembly -/

theorem main_proof :
    (∀ (D : Set Pt) (p q : Pt), Visible D p q ↔ Visible D q p) ∧
    (∀ (D : Set Pt) (s : Pt), s ∈ D → linkDist D s s = 0) ∧
    (∀ (D : Set Pt) (s t : Pt), linkDist D s t = linkDist D t s) ∧
    (∀ (D : Set Pt) (s t u : Pt), linkDist D s u ≤ linkDist D s t + linkDist D t u) ∧
    (∀ (D₁ D₂ : Set Pt) (s t : Pt), D₁ ⊆ D₂ → linkDist D₂ s t ≤ linkDist D₁ s t) ∧
    (∀ (D : Set Pt), IsConvexDomain D ↔ ∀ s ∈ D, ∀ t ∈ D, linkDist D s t ≤ 1) ∧
    (∀ (D : Set Pt) (c : Pt), c ∈ D → (∀ p ∈ D, Visible D c p) →
      ∀ s ∈ D, ∀ t ∈ D, linkDist D s t ≤ 2) ∧
    (∀ (D : Set Pt) (s t : Pt) (k : ℕ),
      (t ∈ visRegion D s k ↔ HasLinkPath D k s t) ∧
      visRegion D s k ⊆ visRegion D s (k + 1) ∧
      (linkDist D s t ≤ (k : ENat) ↔ t ∈ visRegion D s k)) ∧
    (∀ (n k : ℕ) (D : Set Pt) (V : Fin n → Pt) (i j : Fin n),
      VisGraphWalk D V k i j → linkDist D (V i) (V j) ≤ (k : ENat)) ∧
    (∀ (k : ℕ),
      (∀ m : ℕ, HasLinkPath (combDomain k) m (0, 0) ((k + 1 : ℝ), 0) → k ≤ 2 * m) ∧
      HasLinkPath (combDomain k) (k + 1) (0, 0) ((k + 1 : ℝ), 0) ∧
      ((((k + 1) / 2 : ℕ) : ENat) ≤ linkDist (combDomain k) (0, 0) ((k + 1 : ℝ), 0)) ∧
      linkDist (combDomain k) (0, 0) ((k + 1 : ℝ), 0) ≤ ((k + 1 : ℕ) : ENat)) :=
  ⟨visible_symm, linkDist_self_of_mem, linkDist_symm, linkDist_triangle,
   linkDist_mono_domain, convex_iff_linkDist_le_one, starShaped_linkDist_le_two,
   visRegion_theorem, fun _ _ D V i j hw => visGraphWalk_linkDist_le D V i j hw,
   combDomain_separation⟩

end OMA.S_e_topp22_minlink

theorem OMA.solution :
    type_of% @OMA.S_e_topp22_minlink.main :=
  OMA.S_e_topp22_minlink.main_proof
