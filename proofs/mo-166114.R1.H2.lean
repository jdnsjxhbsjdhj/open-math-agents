import OMAReductions.R_mo_166114_R1

/-!
Step mo-166114.R1.H2. Source: https://mathoverflow.net/questions/166114
Credit: @PianothShaveck (GPT-6.3 Astra).
Thanks to @samuelmichelich for the statement, @romechenko for the reduction
and hemisphere lemmas, and @Deldor14 for the circuit and balanced core ideas
in the parent desk note of Dec 14 (see also @perturbedmuffin, Dec 18).

Crux: transport the hemisphere test on all subsets of a finite labeling.
In a minimal obstruction to reducing diameter, each center and its contacts
fail this test. Replacing the center x by any z ≠ x makes the test pass,
with separating vector z - x. Thus its label must be unique.
-/

open OMA.S_mo_166114 OMA.R_mo_166114_R1.SphericalDiameterMinima
open TopologicalSpace Topology Set Metric Filter
open scoped Topology

namespace ContactPattern

noncomputable section

def pts (Z : Hyperspace) : Set E := Z.1

def hemi (s : Set E) : Prop :=
  ∃ u : sphere (0 : E) 1, ∀ x ∈ s, 0 ≤ inner ℝ (u : E) x

theorem unit {Z : Hyperspace} {x : E} (hx : x ∈ pts Z) : ‖x‖ = 1 := by
  simpa [mem_sphere, dist_zero_right] using Z.2.1 hx

def sub (Z : Hyperspace) (s : Set E) (hs : s.Finite) (hn : s.Nonempty)
    (hi : s ⊆ pts Z) : Hyperspace :=
  ⟨⟨⟨s, hs.isCompact⟩, hn⟩, hi.trans Z.2.1,
    lt_of_le_of_lt (diam_mono hi Z.1.isCompact.isBounded) Z.2.2⟩

variable {I : Type} [Fintype I]

def inside (x : I → E) (Z : Hyperspace) : Prop := ∀ i, x i ∈ pts Z

def same (x y : I → E) : Prop := ∀ A : Set I, hemi (x '' A) ↔ hemi (y '' A)

theorem image_bound (x y : I → E) (A : Set I) :
    hausdorffDist (x '' A) (y '' A) ≤ dist x y := by
  apply hausdorffDist_le_of_mem_dist dist_nonneg
  · rintro _ ⟨i, hi, rfl⟩
    exact ⟨y i, ⟨i, hi, rfl⟩, dist_le_pi_dist x y i⟩
  · rintro _ ⟨i, hi, rfl⟩
    exact ⟨x i, ⟨i, hi, rfl⟩, (dist_comm _ _).trans_le (dist_le_pi_dist x y i)⟩

theorem near_tuple {X Y : Hyperspace} {x : I → E} {r : ℝ} (hx : inside x X)
    (h : dist X Y < r) : ∃ y : I → E, inside y Y ∧ dist x y < r := by
  have H (i : I) := exists_dist_lt_of_hausdorffDist_lt (s := pts X) (t := pts Y)
    (hx i) (show hausdorffDist (pts X) (pts Y) < r from h) (edist_ne_top X.1 Y.1)
  choose y hy hyd using H
  exact ⟨y, hy, (dist_pi_lt_iff (dist_nonneg.trans_lt h)).mpr hyd⟩

def part (x : I → E) (Z : Hyperspace) (hx : inside x Z) (A : Set I) (hn : A.Nonempty) :
    Hyperspace :=
  sub Z (x '' A) ((toFinite A).image x) (hn.image x) (image_subset_iff.mpr fun i _ => hx i)

/-- The hemisphere pattern of any fixed finite configuration is locally constant
among configurations lying in admissible sets. Collisions are allowed. -/
theorem stable {x : I → E} {X : Hyperspace} (hx : inside x X) :
    ∀ᶠ y in 𝓝 x, ∀ Y : Hyperspace, inside y Y → same x y := by
  have H : ∀ᶠ y in 𝓝 x, ∀ A : Set I, ∀ Y : Hyperspace, inside y Y →
      (hemi (x '' A) ↔ hemi (y '' A)) := by
    refine eventually_all.mpr fun A => ?_
    rcases A.eq_empty_or_nonempty with h|hn
    · subst A
      simp
    let P := part x X hx A hn
    have hc : IsClopen {Z : Hyperspace | hemi (pts Z)} := isClopen_hemispherical
    have he : ∀ᶠ Q in 𝓝 P, hemi (pts P) ↔ hemi (pts Q) := by
      by_cases hp : hemi (pts P)
      · exact (hc.isOpen.eventually_mem hp).mono fun _ h => iff_of_true hp h
      · exact (hc.isClosed.isOpen_compl.eventually_mem hp).mono fun _ h => iff_of_false hp h
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp he
    filter_upwards [Metric.ball_mem_nhds x hr] with y hy Y hY
    apply hb (y := part y Y hY A hn)
    exact lt_of_le_of_lt (image_bound y x A) hy
  exact H.mono fun y hy Y hY A => hy A Y hY

def realizes (p : I → E) (Z : Hyperspace) : Prop :=
  ∃ x : I → E, inside x Z ∧ same p x

theorem clopen (p : I → E) : IsClopen {Z : Hyperspace | realizes p Z} := by
  constructor
  · rw [← isOpen_compl_iff]
    refine Metric.isOpen_iff.mpr fun X hX => ?_
    let T : Set (I → E) := Set.pi univ (fun _ => pts X)
    have hT : IsCompact T :=
      isCompact_univ_pi (s := fun _ : I => pts X) fun _ => X.1.isCompact
    let V : Set (I → E) := {y | ∀ Y : Hyperspace, inside y Y → ¬ same p y}
    have hV : T ⊆ interior V := by
      intro x hx
      have hx' : inside x X := fun i => hx i (mem_univ i)
      apply mem_interior_iff_mem_nhds.mpr
      filter_upwards [stable hx'] with y hy Y hY hpy
      exact hX ⟨x, hx', fun A => (hpy A).trans (hy Y hY A).symm⟩
    obtain ⟨r, hr, hsub⟩ := hT.exists_thickening_subset_open isOpen_interior hV
    refine ⟨r, hr, ?_⟩
    rintro Y hY ⟨y, hy, hp⟩
    obtain ⟨x, hx, hxy⟩ := near_tuple hy (show dist Y X < r from hY)
    have hv : y ∈ V := interior_subset (hsub (mem_thickening_iff.mpr
      ⟨x, fun i _ => hx i, hxy⟩))
    exact hv Y hy hp
  · refine Metric.isOpen_iff.mpr ?_
    rintro X ⟨x, hx, hp⟩
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp (stable hx)
    refine ⟨r, hr, ?_⟩
    intro Y hY
    obtain ⟨y, hy, hxy⟩ := near_tuple hx (show dist X Y < r from (dist_comm _ _).trans_lt hY)
    exact ⟨y, hy, fun A => (hp A).trans (hb ((dist_comm _ _).trans_lt hxy) Y hy A)⟩

theorem transport {p : I → E} {K L : Hyperspace} (hp : inside p L)
    (h : L ∈ connectedComponent K) : realizes p K := by
  by_contra hn
  have he : L ∉ {Z : Hyperspace | realizes p Z} :=
    (clopen p).compl.connectedComponent_subset hn h
  exact he ⟨p, hp, fun _ => Iff.rfl⟩

/-- A subsystem already obstructs every small improvement of the full diameter. -/
def obstructs (p : I → E) (d : ℝ) (s : Set I) : Prop :=
  ∀ᶠ f in 𝓝 p, (∀ i ∈ s, ‖f i‖ = 1) →
    ∃ i ∈ s, ∃ j ∈ s, d ≤ dist (f i) (f j)

theorem initial [Nonempty I] {p : I → E} {L : Hyperspace}
    (hrange : range p = pts L) (hm : IsLocalMin diameter L) :
    obstructs p (diameter L) univ := by
  have he : ∀ᶠ Y in 𝓝 L, diameter L ≤ diameter Y := hm
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp he
  filter_upwards [Metric.ball_mem_nhds p hr] with f hf hu
  obtain ⟨a, _, ha⟩ := Set.exists_max_image (univ : Set (I × I))
    (fun ij => dist (f ij.1) (f ij.2)) finite_univ univ_nonempty
  have hd : diam (f '' univ) ≤ dist (f a.1) (f a.2) := by
    refine diam_le_of_forall_dist_le dist_nonneg ?_
    rintro _ ⟨i, _, rfl⟩ _ ⟨j, _, rfl⟩
    exact ha (i, j) (mem_univ _)
  refine ⟨a.1, mem_univ _, a.2, mem_univ _, ?_⟩
  by_contra! h
  have hsub : f '' univ ⊆ sphere (0 : E) 1 := by
    rintro _ ⟨i, hi, rfl⟩
    simpa [mem_sphere, dist_zero_right] using hu i hi
  let Y : Hyperspace :=
    ⟨⟨⟨f '' univ, (finite_univ.image f).isCompact⟩, univ_nonempty.image f⟩, hsub,
      hd.trans_lt (h.trans L.2.2)⟩
  have hclose : dist Y L ≤ dist f p := by
    change hausdorffDist (f '' univ) (pts L) ≤ dist f p
    rw [← hrange, ← image_univ]
    exact image_bound f p univ
  exact (not_lt_of_ge (hb (y := Y) (hclose.trans_lt hf))) (hd.trans_lt h)

theorem move_one {p : I → E} {d : ℝ} {s : Set I} (hs : obstructs p d s)
    (a : I) (hm : ∃ᶠ u in 𝓝 (p a), ‖u‖ = 1 ∧ ∀ j ∈ s, dist u (p j) < d) :
    obstructs p d (s \ {a}) := by
  classical
  unfold obstructs at hs ⊢
  have hc : Continuous (fun u : E => Function.update p a u) :=
    continuous_const.update a continuous_id
  have ht : Tendsto (fun u : E => Function.update p a u) (𝓝 (p a)) (𝓝 p) := by
    simpa using hc.tendsto (p a)
  obtain ⟨u, ⟨hu, hlu⟩, hhu⟩ := (hm.and_eventually (ht.eventually hs.eventually_nhds)).exists
  have hc' : Continuous (fun f : I → E => Function.update f a u) :=
    continuous_id.update a continuous_const
  have hcros : ∀ᶠ f in 𝓝 p, ∀ j ∈ s, dist u (f j) < d := by
    refine (eventually_all_finite (toFinite s)).mpr fun j hj => ?_
    exact ((continuous_const.dist (continuous_apply j)).tendsto p).eventually
      (gt_mem_nhds (hlu j hj))
  filter_upwards [(hc'.tendsto p).eventually hhu, hcros] with f h hf hnorm
  have hu' (i : I) (hi : i ∈ s) : ‖Function.update f a u i‖ = 1 := by
    by_cases hia : i = a
    · simpa [hia] using hu
    · simpa [Function.update_of_ne hia] using hnorm i ⟨hi, hia⟩
  obtain ⟨i, hi, j, hj, hij⟩ := h hu'
  by_cases hia : i = a
  · subst i
    by_cases hja : j = a
    · subst j
      simp only [dist_self] at hij
      exact False.elim ((not_lt_of_ge hij) (dist_nonneg.trans_lt (hf a hj)))
    · rw [Function.update_self, Function.update_of_ne hja] at hij
      exact False.elim ((not_lt_of_ge hij) (hf j hj))
  by_cases hja : j = a
  · subst j
    rw [Function.update_self, Function.update_of_ne hia, dist_comm] at hij
    exact False.elim ((not_lt_of_ge hij) (hf i hi))
  rw [Function.update_of_ne hia, Function.update_of_ne hja] at hij
  exact ⟨i, ⟨hi, hia⟩, j, ⟨hj, hja⟩, hij⟩

theorem chord {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    dist x y ^ 2 = 2 - 2 * inner ℝ x y := by
  rw [dist_eq_norm, norm_sub_sq_real, hx, hy]
  ring

theorem wide {L : Hyperspace} (hn : ¬ hemi (pts L)) : 2 < diameter L ^ 2 := by
  obtain ⟨x, hx⟩ := show (pts L).Nonempty from L.1.nonempty
  by_contra! h
  apply hn
  refine ⟨⟨x, L.2.1 hx⟩, ?_⟩
  intro y hy
  have hd : dist x y ≤ diameter L := dist_le_diam_of_mem L.1.isCompact.isBounded hx hy
  change 0 ≤ inner ℝ x y
  have hs := pow_le_pow_left₀ dist_nonneg hd 2
  rw [chord (unit hx) (unit hy)] at hs
  linarith

open NormedSpace

theorem longer {x v : E} {t : ℝ} (hx : ‖x‖ = 1) (hv : 0 < inner ℝ v x)
    (ht : 0 < t) : 1 < ‖x + t • v‖ := by
  have h := real_inner_le_norm (x + t • v) x
  rw [inner_add_left, real_inner_self_eq_norm_sq, real_inner_smul_left, hx, mul_one] at h
  linarith [mul_pos ht hv]

theorem improve {x y v : E} {t : ℝ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxy : 2 < dist x y ^ 2) (hv : 0 < inner ℝ v x) (hw : 0 < inner ℝ v y)
    (ht : 0 < t) : dist (NormedSpace.normalize (x + t • v)) y < dist x y := by
  have hl := longer hx hv ht
  have hp := zero_lt_one.trans hl
  have hneg : inner ℝ x y < 0 := by linarith [chord hx hy]
  have hi : inner ℝ x y < inner ℝ (NormedSpace.normalize (x + t • v)) y := by
    rw [NormedSpace.normalize, real_inner_smul_left, inv_mul_eq_div, lt_div_iff₀ hp,
      inner_add_left, real_inner_smul_left]
    have h := mul_lt_mul_of_neg_left hl hneg
    linarith [mul_pos ht hw]
  have hu := norm_normalize (norm_pos_iff.mp hp)
  have he : dist (NormedSpace.normalize (x + t • v)) y ^ 2 < dist x y ^ 2 := by
    rw [chord hu hy, chord hx hy]
    linarith
  exact lt_of_not_ge fun h => he.not_ge (pow_le_pow_left₀ dist_nonneg h 2)

def contacts (p : I → E) (d : ℝ) (s : Set I) (a : I) :=
  {j ∈ s | dist (p a) (p j) = d}

theorem movable {p : I → E} {L : Hyperspace} (hp : inside p L) (hl : ¬ hemi (pts L))
    {s : Set I} {a : I} (hh : hemi (p '' insert a (contacts p (diameter L) s a))) :
    ∃ᶠ u in 𝓝 (p a), ‖u‖ = 1 ∧ ∀ j ∈ s, dist u (p j) < diameter L := by
  let A := insert a (contacts p (diameter L) s a)
  obtain ⟨u, hu⟩ := hh
  have hu' : ‖(u : E)‖ = 1 := by simp
  obtain ⟨v, c, hc, _, hv⟩ := exists_strict_linear_hemisphere
    (K := part p L hp A (insert_nonempty _ _)) hu' hu
  have hv' (i : I) (hi : i ∈ A) : 0 < inner ℝ v (p i) :=
    hc.trans_le (hv _ ⟨i, hi, rfl⟩)
  have hva := hv' a (mem_insert _ _)
  have ha := unit (hp a)
  let f (t : ℝ) := NormedSpace.normalize (p a + t • v)
  have hfc : ContinuousAt f 0 := by
    have H : Continuous (fun t : ℝ => p a + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hne : ‖p a + (0 : ℝ) • v‖ ≠ 0 := by simp [ha]
    exact (H.norm.continuousAt.inv₀ hne).smul H.continuousAt
  have hft : Tendsto f (𝓝[>] 0) (𝓝 (p a)) := by
    have h0 : f 0 = p a := by simp [f, normalize_eq_self_of_norm_eq_one ha]
    simpa only [h0] using (hfc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  apply hft.frequently
  apply Eventually.frequently
  refine Eventually.and ?_ ((eventually_all_finite (toFinite s)).mpr ?_)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact norm_normalize (norm_pos_iff.mp (zero_lt_one.trans (longer ha hva ht)))
  intro j hj
  have hd : dist (p a) (p j) ≤ diameter L :=
    dist_le_diam_of_mem L.1.isCompact.isBounded (hp a) (hp j)
  rcases hd.eq_or_lt with he|hlt
  · have hb := hv' j (mem_insert_of_mem _ ⟨hj, he⟩)
    have hw : 2 < dist (p a) (p j) ^ 2 := by rw [he]; exact wide hl
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (improve ha (unit (hp j)) hw hva hb ht).trans_eq he
  · exact (hft.dist (tendsto_const_nhds (x := p j))).eventually (gt_mem_nhds hlt)

theorem core [Nonempty I] {p : I → E} {L : Hyperspace} (hp : inside p L)
    (hrange : range p = pts L) (hl : ¬ hemi (pts L)) (hm : IsLocalMin diameter L) :
    ∃ s : Set I, s.Nonempty ∧ ∀ a ∈ s, ¬ hemi (p '' insert a (contacts p (diameter L) s a)) := by
  let R := {s : Set I | obstructs p (diameter L) s}
  obtain ⟨s, hs, hleast⟩ := Set.exists_min_image R Set.ncard (toFinite R)
    ⟨univ, initial hrange hm⟩
  change obstructs p (diameter L) s at hs
  have he : s.Nonempty := by
    obtain ⟨i, hi, _⟩ := (show ∀ᶠ f in 𝓝 p, (∀ i ∈ s, ‖f i‖ = 1) →
      ∃ i ∈ s, ∃ j ∈ s, diameter L ≤ dist (f i) (f j) from hs).self_of_nhds
        (fun i _ => unit (hp i))
    exact ⟨i, hi⟩
  refine ⟨s, he, ?_⟩
  intro a ha hh
  have hm' := hleast (s \ {a}) (move_one hs a (movable hp hl hh))
  exact hm'.not_gt (ncard_lt_ncard ⟨sdiff_subset, fun he => (he ha).2 rfl⟩)

theorem replace_center {p : I → E} {L : Hyperspace} (hp : inside p L) (s : Set I)
    {a b : I} (hne : p b ≠ p a) :
    hemi (p '' insert b (contacts p (diameter L) s a)) := by
  let v := p b - p a
  have hn : v ≠ 0 := sub_ne_zero.mpr hne
  refine ⟨⟨NormedSpace.normalize v, ?_⟩, ?_⟩
  · simpa [mem_sphere, dist_zero_right] using norm_normalize hn
  rintro _ ⟨i, hi, rfl⟩
  have hd : dist (p b) (p i) ≤ dist (p a) (p i) := by
    rcases hi with h|h
    · subst i
      rw [dist_self]
      exact dist_nonneg
    · rw [h.2]
      exact dist_le_diam_of_mem L.1.isCompact.isBounded (hp b) (hp i)
  have he := pow_le_pow_left₀ dist_nonneg hd 2
  rw [chord (unit (hp b)) (unit (hp i)), chord (unit (hp a)) (unit (hp i))] at he
  change 0 ≤ inner ℝ (NormedSpace.normalize v) (p i)
  rw [NormedSpace.normalize, real_inner_smul_left]
  apply mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
  dsimp [v]
  rw [inner_sub_left]
  linarith

theorem single {p q : I → E} {L : Hyperspace} (hp : inside p L)
    (hi : Function.Injective p) (h : same p q) {s : Set I} {a : I}
    (hstar : ¬ hemi (p '' insert a (contacts p (diameter L) s a))) {b : I}
    (he : q a = q b) : a = b := by
  by_contra hab
  have hb := (h _).mp (replace_center hp s (hi.ne (Ne.symm hab)))
  apply hstar
  apply (h _).mpr
  rw [image_insert_eq, he, ← image_insert_eq]
  exact hb

theorem count [Nonempty I] {p : I → E} {K L : Hyperspace} (hp : inside p L)
    (hi : Function.Injective p) (hr : range p = pts L) (hl : ¬ hemi (pts L))
    (hm : IsLocalMin diameter L) (hkl : L ∈ connectedComponent K)
    (hk : (pts K).ncard = 5) : (pts L).ncard ≤ 5 := by
  obtain ⟨q, hq, he⟩ := transport hp hkl
  obtain ⟨s, ⟨a, ha⟩, hs⟩ := core hp hr hl hm
  have hn : ¬ hemi (q '' s) := by
    intro hc
    obtain ⟨u, hu⟩ := (he s).mpr hc
    apply hs a ha
    refine ⟨u, ?_⟩
    rintro _ ⟨i, hi', rfl⟩
    refine hu _ ⟨i, ?_, rfl⟩
    rcases hi' with h|h
    · exact h.symm ▸ ha
    · exact h.1
  have hf : (pts K).Finite := finite_of_ncard_ne_zero (hk.trans_ne (by decide))
  have hsub : q '' s ⊆ pts K := image_subset_iff.mpr fun i _ => hq i
  have hall : q '' s = pts K := by
    refine eq_of_subset_of_ncard_le hsub ?_ hf
    obtain ⟨z, _, hz, hz', _⟩ := exists_balanced_five
      (K := part q K hq s ⟨a, ha⟩) hn
    have H : range z ⊆ q '' s := range_subset_iff.mpr hz'
    have hcard := ncard_le_ncard H ((toFinite s).image q)
    rw [ncard_range_of_injective hz.injective, Nat.card_fin] at hcard
    exact hk.trans_le hcard
  have hmem (i : I) : i ∈ s := by
    obtain ⟨b, hb, hbi⟩ := (show q i ∈ q '' s by rw [hall]; exact hq i)
    exact single hp hi he (hs b hb) hbi ▸ hb
  have hqi : Function.Injective q := fun i _ h => single hp hi he (hs i (hmem i)) h
  have hb := ncard_le_ncard (range_subset_iff.mpr hq : range q ⊆ pts K) hf
  rw [← hr, ncard_range_of_injective hi]
  rwa [ncard_range_of_injective hqi, hk] at hb


end

end ContactPattern

open ContactPattern

theorem OMA.solution : OMA.R_mo_166114_R1.H2 := by
  intro K L hKL _ hmin _ hn hK hL
  change (pts K).ncard = 5 at hK
  change 5 < (pts L).ncard at hL
  have hf : (pts L).Finite := finite_of_ncard_ne_zero (ne_of_gt (lt_trans (by decide) hL))
  letI : Fintype (pts L) := hf.fintype
  letI : Nonempty (pts L) := (show (pts L).Nonempty from L.1.nonempty).to_subtype
  exact hL.not_ge (ContactPattern.count (p := fun i : pts L => (i : E)) (fun i => i.2)
    Subtype.val_injective Subtype.range_coe hn hmin hKL hK)
