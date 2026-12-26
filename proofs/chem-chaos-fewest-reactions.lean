import OMAStatements.S_chem_chaos_fewest_reactions

/-!
Problem: Is there a chaotic mixture simpler than four reactions with three quadratic ones?
Upstream: statements/chem-chaos-fewest-reactions.lean (declaration OMA.S_chem_chaos_fewest_reactions.main)
Credit: @agi2029

DISPROOF. The conjectured answer is no; the answer is yes. The network

  `2X → 6X + Z` (rate 1/4),  `X + Y → 2Y` (3/2),  `Z → X` (1/2),  `Y → ∅` (3/2)

has four reactions, two of them quadratic, and is chaotic in the sense of the problem: its flow has a
compact invariant set in the nonnegative octant on which the time-one map has positive entropy.

Outline.
1. (`Sym`, `Link`) On the section `x = 1` take six thin boxes with return maps
   `A0 → A1 → {A0, B0}` and `B0 → B1 → B2 → B3 → {A0, B0}`, each stretching a box across its targets.
   Then every sequence of the two blocks `A`, `B` is realised by a complete orbit, orbits with different
   sequences separate, and `coverEntropy` of the time-one map is positive.
2. (`Flow`, `Fld`) The field is cut off outside `[0,64]³` to get a global flow.
3. (`Pack`, `Rp`) Polynomials in three variables with bounded degree and small integer coefficients are
   packed into one integer; masks certify the digits and the sum of their absolute values.
4. (`StepR`, `Eng`, `StepS`, `RunS`) One time step: a Taylor polynomial in time and in the two box
   coordinates, with a residual bound and a growing error box which the orbit cannot leave.
5. (`EndD`, `Cross`, `EndS`, `Bxs`) End checks of a run: exact arrival on the section, position in the
   strip around the target box, stretching across it.
6. Data for the six runs (305 or so time steps), checked by kernel computation (`decide +kernel`).

Scope. This settles the question as stated: its case of four reactions, two of them quadratic, does contain
a chaotic network. It says nothing about the other two cases (at most three reactions, or at most one
quadratic reaction), which stay open here. One reaction makes six molecules `X` from two at once; whether
this can be done with smaller steps is not treated.

Credit. The question is from T. Plesa and J. C. Sprott, arXiv:2601.02787. The Lean statement is by
@nlhoahiep. Numerical evidence for chaos in networks of this shape was posted on the problem's board by
@Harry-Jing and @mrcoven94 before this proof.
-/

namespace Chem
open Set Filter Topology Dynamics

/-- a continuous function which is positive on a compact set is bounded below there -/
lemma cpt_pos {Z : Type*} [TopologicalSpace Z] {C : Set Z} (hC : IsCompact C) {f : Z → ℝ}
    (hf : ContinuousOn f C) (hp : ∀ z ∈ C, 0 < f z) : ∃ ε > 0, ∀ z ∈ C, ε ≤ f z := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  · obtain ⟨z, hz, h⟩ := hC.exists_isMinOn hne hf
    exact ⟨f z, hp z hz, fun w hw => h hw⟩

structure Flw {X : Type*} [TopologicalSpace X] (Φ : ℝ → X → X) : Prop where
  cont : Continuous (fun p : ℝ × X => Φ p.1 p.2)
  zero : ∀ v, Φ 0 v = v
  add : ∀ s t v, Φ (s + t) v = Φ s (Φ t v)

section
variable {X : Type*} [MetricSpace X] {Φ : ℝ → X → X}

lemma Flw.cont' (F : Flw Φ) {Y : Type*} [TopologicalSpace Y] {f : Y → ℝ} {g : Y → X}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun y => Φ (f y) (g y) :=
  F.cont.comp (hf.prodMk hg)

lemma Flw.contOn (F : Flw Φ) {Y : Type*} [TopologicalSpace Y] {f : Y → ℝ} {g : Y → X} {s : Set Y}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) : ContinuousOn (fun y => Φ (f y) (g y)) s :=
  F.cont.comp_continuousOn (hf.prodMk hg)

/-- itinerary sets -/
def Wd (Φ : ℝ → X → X) (S : Bool → Set X) (τ : Bool → X → ℝ) : List Bool → Set X
  | [] => univ
  | a :: l => {p | p ∈ S a ∧ Φ (τ a p) p ∈ Wd Φ S τ l}

variable {N : Set X} {S : Bool → Set X} {τ : Bool → X → ℝ}

lemma Wd_closed (F : Flw Φ) (hS : ∀ a, IsClosed (S a)) (hc : ∀ a, ContinuousOn (τ a) (S a)) :
    ∀ l, IsClosed (Wd Φ S τ l)
  | [] => isClosed_univ
  | a :: l => (F.contOn (hc a) continuousOn_id).preimage_isClosed_of_isClosed (hS a)
      (Wd_closed F hS hc l)

lemma Wd_orbit (F : Flw Φ) {c : ℝ} (hc : ∀ a, ∀ p ∈ S a, c ≤ τ a p) (hc0 : 0 < c)
    (seg : ∀ a, ∀ p ∈ S a, ∀ t ∈ Icc 0 (τ a p), Φ t p ∈ N) (l' : List Bool) :
    ∀ l p, p ∈ Wd Φ S τ (l ++ l') → ∃ T, c * l.length ≤ T ∧ Φ T p ∈ Wd Φ S τ l' ∧
      ∀ t ∈ Ico 0 T, Φ t p ∈ N
  | [], p, h => ⟨0, by simp, by rw [F.zero]; exact h, by simp⟩
  | a :: l, p, h => by
    obtain ⟨T, h1, h2, h3⟩ := Wd_orbit F hc hc0 seg l' l _ h.2
    have h4 := hc a p h.1
    refine ⟨T + τ a p, by push_cast [List.length_cons]; linarith, by rw [F.add]; exact h2, ?_⟩
    intro t ht
    by_cases h5 : t ≤ τ a p
    · exact seg a p h.1 t ⟨ht.1, h5⟩
    · have := h3 (t - τ a p) ⟨by linarith, by linarith [ht.2]⟩
      rwa [← F.add, sub_add_cancel] at this

lemma sep_one (F : Flw Φ) (hS : ∀ a, IsCompact (S a)) (disj : Disjoint (S true) (S false))
    (hc : ∀ a, ContinuousOn (τ a) (S a)) {h : X → ℝ} (h0 : ∀ a, ∀ p ∈ S a, h p = 0)
    {η : ℝ} (hη : 0 < η) (tr : ∀ a, ∀ p ∈ S a, ∀ t, |t| ≤ η → h (Φ t p) = 0 → t = 0) :
    ∃ ε > 0, ∀ a a', ∀ p ∈ S a, ∀ p' ∈ S a', ∀ θ, |θ| ≤ η → dist p (Φ θ p') < ε →
      a = a' ∧ |θ + τ a p - τ a' p'| ≤ η := by
  have key : ∀ a a', ∃ ε > 0, ∀ p ∈ S a, ∀ p' ∈ S a', ∀ θ, |θ| ≤ η → dist p (Φ θ p') < ε →
      a = a' ∧ |θ + τ a p - τ a' p'| ≤ η := by
    intro a a'
    have hz : ∀ p ∈ S a, ∀ p' ∈ S a', ∀ θ, |θ| ≤ η → dist p (Φ θ p') = 0 → θ = 0 ∧ p = p' := by
      intro p hp p' hp' θ hθ hd
      have h1 := dist_eq_zero.1 hd
      have h2 := tr a' p' hp' θ hθ (by rw [← h1]; exact h0 a p hp)
      refine ⟨h2, ?_⟩
      rw [h1, h2, F.zero]
    have hcp : IsCompact ((S a ×ˢ S a') ×ˢ Icc (-η) η) := ((hS a).prod (hS a')).prod isCompact_Icc
    have hdc : Continuous fun z : (X × X) × ℝ => dist z.1.1 (Φ z.2 z.1.2) :=
      (continuous_fst.comp continuous_fst).dist
        (F.cont' continuous_snd (continuous_snd.comp continuous_fst))
    by_cases haa : a = a'
    · subst haa
      have hgc : ContinuousOn (fun z : (X × X) × ℝ => z.2 + τ a z.1.1 - τ a z.1.2)
          ((S a ×ˢ S a) ×ˢ Icc (-η) η) := by
        exact (continuousOn_snd.add ((hc a).comp (continuous_fst.comp continuous_fst).continuousOn
          (fun z hz => hz.1.1))).sub ((hc a).comp (continuous_snd.comp continuous_fst).continuousOn
          (fun z hz => hz.1.2))
      have hcl : IsCompact (((S a ×ˢ S a) ×ˢ Icc (-η) η) ∩
          (fun z : (X × X) × ℝ => |z.2 + τ a z.1.1 - τ a z.1.2|) ⁻¹' Ici η) :=
        hcp.of_isClosed_subset (hgc.abs.preimage_isClosed_of_isClosed hcp.isClosed isClosed_Ici)
          inter_subset_left
      obtain ⟨ε, he, h1⟩ := cpt_pos hcl hdc.continuousOn (by
        rintro ⟨⟨p, p'⟩, θ⟩ ⟨⟨⟨hp, hp'⟩, hθ⟩, hb⟩
        refine lt_of_le_of_ne dist_nonneg fun h2 => ?_
        obtain ⟨h3, h4⟩ := hz p hp p' hp' θ (abs_le.2 hθ) h2.symm
        simp only [mem_preimage, mem_Ici] at hb
        subst h4
        rw [h3] at hb
        simp at hb
        linarith)
      refine ⟨ε, he, fun p hp p' hp' θ hθ hd => ⟨rfl, ?_⟩⟩
      by_contra hb
      exact absurd (h1 ((p, p'), θ) ⟨⟨⟨hp, hp'⟩, abs_le.1 hθ⟩, (not_le.1 hb).le⟩) (not_le.2 hd)
    · obtain ⟨ε, he, h1⟩ := cpt_pos hcp hdc.continuousOn (by
        rintro ⟨⟨p, p'⟩, θ⟩ ⟨⟨hp, hp'⟩, hθ⟩
        refine lt_of_le_of_ne dist_nonneg fun h2 => ?_
        obtain ⟨h3, h4⟩ := hz p hp p' hp' θ (abs_le.2 hθ) h2.symm
        simp only at h4 hp hp'
        subst h4
        cases a <;> cases a' <;> simp at haa
        · exact Set.disjoint_left.1 disj hp' hp
        · exact Set.disjoint_left.1 disj hp hp')
      exact ⟨ε, he, fun p hp p' hp' θ hθ hd =>
        absurd (h1 ((p, p'), θ) ⟨⟨hp, hp'⟩, abs_le.1 hθ⟩) (not_le.2 hd)⟩
  choose e he h1 using key
  refine ⟨min (min (e true true) (e true false)) (min (e false true) (e false false)),
    by simp [he], fun a a' p hp p' hp' θ hθ hd => h1 a a' p hp p' hp' θ hθ (hd.trans_le ?_)⟩
  cases a <;> cases a' <;> simp

lemma sep_word (F : Flw Φ) {ε η Tm : ℝ}
    (h1 : ∀ a a', ∀ p ∈ S a, ∀ p' ∈ S a', ∀ θ, |θ| ≤ η → dist p (Φ θ p') < ε →
      a = a' ∧ |θ + τ a p - τ a' p'| ≤ η) (hT : ∀ a, ∀ p ∈ S a, τ a p ≤ Tm)
    (hp : ∀ a, ∀ p ∈ S a, 0 < τ a p) :
    ∀ l l' : List Bool, l.length = l'.length → ∀ v ∈ Wd Φ S τ l, ∀ v' ∈ Wd Φ S τ l', ∀ θ, |θ| ≤ η →
      (∀ t, 0 ≤ t → t ≤ Tm * l.length → dist (Φ t v) (Φ (t + θ) v') < ε) → l = l'
  | [], [], _, _, _, _, _, _, _, _ => rfl
  | [], _ :: _, h, _, _, _, _, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _, _, _, _, _ => by simp at h
  | a :: l, a' :: l', h, v, hv, v', hv', θ, hθ, hd => by
    have hT0 : 0 < Tm := (hp a v hv.1).trans_le (hT a v hv.1)
    have h2 := hd 0 le_rfl (by positivity)
    rw [F.zero, zero_add] at h2
    obtain ⟨h3, h4⟩ := h1 a a' v hv.1 v' hv'.1 θ hθ h2
    subst h3
    have := sep_word F h1 hT hp l l' (by simpa using h) _ hv.2 _ hv'.2 _ h4 (by
      intro t ht htl
      have h5 := hT a v hv.1
      have h6 := hp a v hv.1
      have := hd (t + τ a v) (by linarith) (by push_cast [List.length_cons]; linarith)
      rw [F.add] at this
      rwa [← F.add _ _ v', show t + (θ + τ a v - τ a v') + τ a v' = t + τ a v + θ by ring])
    rw [this]

lemma Flw.iter (F : Flw Φ) (v : X) : ∀ k : ℕ, (Φ 1)^[k] v = Φ k v
  | 0 => by simp [F.zero]
  | k + 1 => by rw [Function.iterate_succ_apply', F.iter v k, ← F.add]; push_cast; ring_nf

lemma close_all (F : Flw Φ) (hN : IsCompact N) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ N, ∀ y ∈ N, dist x y < δ → ∀ t ∈ Icc (0 : ℝ) 1, dist (Φ t x) (Φ t y) < ε := by
  have hf : Continuous fun z : (X × X) × ℝ => dist (Φ z.2 z.1.1) (Φ z.2 z.1.2) :=
    (F.cont' continuous_snd (continuous_fst.comp continuous_fst)).dist
      (F.cont' continuous_snd (continuous_snd.comp continuous_fst))
  have hcp : IsCompact (((N ×ˢ N) ×ˢ Icc (0 : ℝ) 1) ∩
      (fun z : (X × X) × ℝ => dist (Φ z.2 z.1.1) (Φ z.2 z.1.2)) ⁻¹' Ici ε) :=
    ((hN.prod hN).prod isCompact_Icc).inter_right (isClosed_Ici.preimage hf)
  obtain ⟨δ, hδ, h⟩ := cpt_pos hcp (f := fun z => dist z.1.1 z.1.2)
    ((continuous_fst.comp continuous_fst).dist (continuous_snd.comp continuous_fst)).continuousOn (by
      rintro ⟨⟨x, y⟩, t⟩ ⟨_, hb⟩
      refine lt_of_le_of_ne dist_nonneg fun h2 => ?_
      have h3 := dist_eq_zero.1 h2.symm
      simp only at h3
      subst h3
      simp only [mem_preimage, dist_self, mem_Ici] at hb
      linarith)
  refine ⟨δ, hδ, fun x hx y hy hd t ht => ?_⟩
  by_contra hb
  exact absurd (h ((x, y), t) ⟨⟨⟨hx, hy⟩, ht⟩, not_lt.1 hb⟩) (not_le.2 hd)

/-- the invariant set -/
def Kinv (Φ : ℝ → X → X) (N : Set X) : Set X := {v | ∀ t, Φ t v ∈ N}

lemma Kinv_compact (F : Flw Φ) (hN : IsCompact N) : IsCompact (Kinv Φ N) := by
  refine hN.of_isClosed_subset ?_ (fun v hv => by simpa [F.zero] using hv 0)
  have : Kinv Φ N = ⋂ t, (Φ t) ⁻¹' N := by ext; simp [Kinv]
  rw [this]
  exact isClosed_iInter fun t => hN.isClosed.preimage (F.cont' continuous_const continuous_id)

/-- every word is realised by a complete orbit in `N` -/
lemma word_full (F : Flw Φ) (hN : IsCompact N) (hS : ∀ a, IsCompact (S a))
    (hτ : ∀ a, ContinuousOn (τ a) (S a)) {c : ℝ} (hc : ∀ a, ∀ p ∈ S a, c ≤ τ a p) (hc0 : 0 < c)
    (seg : ∀ a, ∀ p ∈ S a, ∀ t ∈ Icc 0 (τ a p), Φ t p ∈ N)
    (hW : ∀ l, (Wd Φ S τ l).Nonempty) (l : List Bool) :
    ∃ v ∈ Wd Φ S τ l, v ∈ Kinv Φ N := by
  let Y : ℕ → Set X := fun M => (Wd Φ S τ l ∩ N) ∩ {v | ∀ t ∈ Ioo (-(c * M)) (c * M), Φ t v ∈ N}
  have hYc : ∀ M, IsClosed (Y M) := by
    intro M
    refine ((Wd_closed F (fun a => (hS a).isClosed) hτ l).inter hN.isClosed).inter ?_
    have : {v | ∀ t ∈ Ioo (-(c * M)) (c * M), Φ t v ∈ N} =
      ⋂ t ∈ Ioo (-(c * M)) (c * M), (Φ t) ⁻¹' N := by ext; simp
    rw [this]
    exact isClosed_biInter fun t _ => hN.isClosed.preimage (F.cont' continuous_const continuous_id)
  have hYn : ∀ M, (Y M).Nonempty := by
    intro M
    obtain ⟨p, hp⟩ := hW (List.replicate (M + 1) true ++ (l ++ List.replicate (M + 1) true))
    obtain ⟨T, h1, h2, h3⟩ := Wd_orbit F hc hc0 seg _ _ _ hp
    obtain ⟨T', h1', h2', h3'⟩ := Wd_orbit F hc hc0 seg _ _ _ h2
    obtain ⟨T'', h1'', -, h3''⟩ := Wd_orbit F hc hc0 seg [] _ _ (by rw [List.append_nil]; exact h2')
    simp only [List.length_replicate] at h1 h1''
    push_cast at h1 h1''
    have hT' : 0 ≤ T' := le_trans (by positivity) h1'
    have hall : ∀ t, -(c * (M + 1)) ≤ t → t < c * (M + 1) → Φ t (Φ T p) ∈ N := by
      intro t ht1 ht2
      by_cases h4 : t < 0
      · rw [← F.add]; exact h3 _ ⟨by linarith, by linarith⟩
      · by_cases h5 : t < T'
        · exact h3' t ⟨by linarith, h5⟩
        · have := h3'' (t - T') ⟨by linarith, by linarith⟩
          rwa [← F.add, sub_add_cancel] at this
    refine ⟨Φ T p, ⟨?_, ?_⟩, ?_⟩
    · have : ∀ (l l' : List Bool) q, q ∈ Wd Φ S τ (l ++ l') → q ∈ Wd Φ S τ l := by
        intro l
        induction l with
        | nil => intros; exact mem_univ _
        | cons a l ih => intro l' q hq; exact ⟨hq.1, ih l' _ hq.2⟩
      exact this _ _ _ h2
    · simpa [F.zero] using hall 0 (by have : 0 < c * (M + 1) := by positivity
                                      linarith) (by positivity)
    · intro t ht
      exact hall t (by linarith [ht.1]) (by linarith [ht.2])
  obtain ⟨v, hv⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed Y
    (fun M v hv => ⟨hv.1, fun t ht => hv.2 t ⟨by push_cast; linarith [ht.1], by push_cast; linarith [ht.2]⟩⟩)
    hYn (hN.of_isClosed_subset (hYc 0) (fun v hv => hv.1.2)) hYc
  rw [mem_iInter] at hv
  refine ⟨v, (hv 0).1.1, fun t => ?_⟩
  obtain ⟨M, hM⟩ := exists_nat_gt (|t| / c)
  rw [div_lt_iff₀ hc0] at hM
  exact (hv M).2 t (by rw [mem_Ioo, ← abs_lt]; linarith)

theorem ent_pos (F : Flw Φ) (hN : IsCompact N) (hS : ∀ a, IsCompact (S a))
    (disj : Disjoint (S true) (S false))
    (hτ : ∀ a, ContinuousOn (τ a) (S a)) (hp : ∀ a, ∀ p ∈ S a, 0 < τ a p)
    (seg : ∀ a, ∀ p ∈ S a, ∀ t ∈ Icc 0 (τ a p), Φ t p ∈ N)
    {h : X → ℝ} (h0 : ∀ a, ∀ p ∈ S a, h p = 0)
    {η : ℝ} (hη : 0 < η) (tr : ∀ a, ∀ p ∈ S a, ∀ t, |t| ≤ η → h (Φ t p) = 0 → t = 0)
    (hW : ∀ l, (Wd Φ S τ l).Nonempty) : 0 < coverEntropy (Φ 1) (Kinv Φ N) := by
  obtain ⟨c, hc0, hc⟩ : ∃ c > 0, ∀ a, ∀ p ∈ S a, c ≤ τ a p := by
    choose e he h1 using fun a => cpt_pos (hS a) (hτ a) (hp a)
    exact ⟨min (e true) (e false), by simp [he], fun a p hq => le_trans (by cases a <;> simp) (h1 a p hq)⟩
  obtain ⟨T1, hT1⟩ : ∃ T1 : ℝ, ∀ a, ∀ p ∈ S a, τ a p ≤ T1 := by
    choose C hC using fun a => ((hS a).image_of_continuousOn (hτ a)).bddAbove
    refine ⟨max (C true) (C false), fun a p hq => le_trans (hC a (mem_image_of_mem _ hq)) ?_⟩
    cases a <;> simp
  obtain ⟨L, hT1L⟩ := exists_nat_gt T1
  have hL : ∀ a, ∀ p ∈ S a, τ a p < L := fun a p hq => (hT1 a p hq).trans_lt hT1L
  have hL0 : L ≠ 0 := by
    rintro rfl
    obtain ⟨p, hq⟩ := hW [true]
    have := hL true p hq.1
    have := hp true p hq.1
    simp at *
    linarith
  obtain ⟨ε, hε, h1⟩ := sep_one F hS disj hτ h0 hη tr
  obtain ⟨δ, hδ, h2⟩ := close_all F hN hε
  choose v hv hvK using word_full F hN hS hτ hc hc0 seg hW
  let U : SetRel X X := {z | dist z.1 z.2 < δ / 2}
  have hU : U ∈ uniformity X := Metric.dist_mem_uniformity (half_pos hδ)
  have hcard : ∀ n, n ≠ 0 → ((2 ^ n : ℕ) : ℕ∞) ≤ netMaxcard (Φ 1) (Kinv Φ N) U (L * n) := by
    intro n hn
    let f : (Fin n → Bool) → X := fun w => v (List.ofFn w)
    have hf : ∀ w w', (∀ j < L * n, dist (Φ j (f w)) (Φ j (f w')) < δ) → w = w' := by
      intro w w' hd
      have := sep_word F h1 hT1 hp (List.ofFn w) (List.ofFn w') (by simp) _ (hv _) _ (hv _) 0
        (by simpa using hη.le) (by
          intro t ht0 ht
          have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
          have h3 : t < L * n := by
            rw [List.length_ofFn] at ht
            nlinarith
          have h4 := hd ⌊t⌋₊ (by rw [Nat.floor_lt ht0]; exact_mod_cast h3)
          have := h2 _ (hvK _ _) _ (hvK _ _) h4 (t - ⌊t⌋₊)
            ⟨by linarith [Nat.floor_le ht0], by linarith [Nat.lt_floor_add_one t]⟩
          rw [← F.add, ← F.add, sub_add_cancel] at this
          simpa using this)
      exact List.ofFn_injective this
    have hinj : Function.Injective f := fun w w' he => hf w w' (by intro j _; rw [he]; simpa using hδ)
    have hnet : IsDynNetIn (Φ 1) (Kinv Φ N) U (L * n) (Finset.univ.map ⟨f, hinj⟩ : Finset X) := by
      refine ⟨by intro x hx; simp only [Finset.coe_map, Function.Embedding.coeFn_mk,
          Finset.coe_univ, image_univ, mem_range] at hx; obtain ⟨w, rfl⟩ := hx; exact hvK _, ?_⟩
      intro x hx y hy hxy
      simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Finset.coe_univ, image_univ,
        mem_range] at hx hy
      obtain ⟨w, rfl⟩ := hx
      obtain ⟨w', rfl⟩ := hy
      refine Set.disjoint_left.2 fun z hz hz' => hxy ?_
      rw [hf w w' ?_]
      intro j hj
      have h3 := (mem_ball_dynEntourage.1 hz) j hj
      have h4 := (mem_ball_dynEntourage.1 hz') j hj
      rw [F.iter, F.iter] at h3 h4
      have h3' : dist (Φ j (f w)) (Φ j z) < δ / 2 := h3
      have h4' : dist (Φ j (f w')) (Φ j z) < δ / 2 := h4
      calc _ ≤ _ := dist_triangle_right _ _ (Φ j z)
        _ < δ := by linarith
    have := hnet.card_le_netMaxcard
    simpa using this
  refine lt_of_lt_of_le ?_ (netEntropyEntourage_le_coverEntropy _ _ hU)
  have hm : Monotone fun n : ℕ => ((netMaxcard (Φ 1) (Kinv Φ N) U n : ℕ∞) : ENNReal) := fun a b hab =>
    ENat.toENNReal_le.2 (netMaxcard_monotone_time _ _ _ hab)
  have h5 := hm.expGrowthSup_comp_mul hL0
  have h6 : ExpGrowth.expGrowthSup (fun n => (2 : ENNReal) ^ n) ≤
      ExpGrowth.expGrowthSup fun n => ((netMaxcard (Φ 1) (Kinv Φ N) U (L * n) : ℕ∞) : ENNReal) := by
    refine ExpGrowth.expGrowthSup_eventually_monotone ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have := ENat.toENNReal_le.2 (hcard n hn)
    simpa using this
  rw [ExpGrowth.expGrowthSup_pow, h5] at h6
  have h7 : 0 < ENNReal.log 2 := by
    rw [ENNReal.zero_lt_log_iff]; norm_num
  by_contra hb
  have h8 := EReal.mul_nonpos_iff.2 (Or.inl ⟨(by positivity : (0 : EReal) ≤ (L : EReal)), not_lt.1 hb⟩)
  exact absurd (h7.trans_le h6) (not_lt.2 h8)
end
end Chem

namespace Chem
open Set Filter Topology Dynamics

section
variable {X : Type*} [MetricSpace X] {Φ : ℝ → X → X}

/-- a path in the square `[-1,1]²` joining the left and right sides -/
structure Crs (a b : ℝ) (γ : ℝ → ℝ × ℝ) : Prop where
  le : a ≤ b
  cont : ContinuousOn γ (Icc a b)
  one : ∀ t ∈ Icc a b, |(γ t).1| ≤ 1
  two : ∀ t ∈ Icc a b, |(γ t).2| ≤ 1
  ends : ((γ a).1 = -1 ∧ (γ b).1 = 1) ∨ ((γ a).1 = 1 ∧ (γ b).1 = -1)

/-- the flow carries (part of) every crossing path of box `P` to a crossing path of box `Q` -/
def Link (Φ : ℝ → X → X) (P Q : ℝ × ℝ → X) (S : Set X) (τ : X → ℝ) : Prop :=
  ∀ a b γ, Crs a b γ → ∃ a' b' γ', a ≤ a' ∧ b' ≤ b ∧ Crs a' b' γ' ∧
    ∀ t ∈ Icc a' b', P (γ t) ∈ S ∧ Φ (τ (P (γ t))) (P (γ t)) = Q (γ' t)

/-- a compact piece of section with a return time -/
structure Pc (Φ : ℝ → X → X) (N : Set X) (h : X → ℝ) (η : ℝ) (S : Set X) (τ : X → ℝ) : Prop where
  cpt : IsCompact S
  cont : ContinuousOn τ S
  pos : ∀ p ∈ S, 0 < τ p
  seg : ∀ p ∈ S, ∀ t ∈ Icc 0 (τ p), Φ t p ∈ N
  h0 : ∀ p ∈ S, h p = 0
  tr : ∀ p ∈ S, ∀ t, |t| ≤ η → h (Φ t p) = 0 → t = 0

def cS (Φ : ℝ → X → X) (S S' : Set X) (τ : X → ℝ) : Set X := {p | p ∈ S ∧ Φ (τ p) p ∈ S'}
def cT (Φ : ℝ → X → X) (τ τ' : X → ℝ) : X → ℝ := fun p => τ' (Φ (τ p) p) + τ p

variable {N : Set X} {h : X → ℝ} {η : ℝ} {S S' : Set X} {τ τ' : X → ℝ} {P Q R : ℝ × ℝ → X}

lemma Pc.comp (F : Flw Φ) (A : Pc Φ N h η S τ) (B : Pc Φ N h η S' τ') :
    Pc Φ N h η (cS Φ S S' τ) (cT Φ τ τ') where
  cpt := A.cpt.of_isClosed_subset ((F.contOn A.cont continuousOn_id).preimage_isClosed_of_isClosed
    A.cpt.isClosed B.cpt.isClosed) (fun _ hp => hp.1)
  cont := (B.cont.comp ((F.contOn A.cont continuousOn_id).mono fun _ hp => hp.1)
    (fun _ hp => hp.2)).add (A.cont.mono fun _ hp => hp.1)
  pos := fun p hp => add_pos (B.pos _ hp.2) (A.pos _ hp.1)
  seg := by
    intro p hp t ht
    by_cases h5 : t ≤ τ p
    · exact A.seg p hp.1 t ⟨ht.1, h5⟩
    · have := B.seg _ hp.2 (t - τ p) ⟨by linarith, by have := ht.2; unfold cT at this; linarith⟩
      rwa [← F.add, sub_add_cancel] at this
  h0 := fun p hp => A.h0 p hp.1
  tr := fun p hp => A.tr p hp.1

lemma Link.comp (F : Flw Φ) (A : Link Φ P Q S τ) (B : Link Φ Q R S' τ') :
    Link Φ P R (cS Φ S S' τ) (cT Φ τ τ') := by
  intro a b γ hγ
  obtain ⟨a1, b1, γ1, h1, h2, h3, h4⟩ := A a b γ hγ
  obtain ⟨a2, b2, γ2, k1, k2, k3, k4⟩ := B a1 b1 γ1 h3
  refine ⟨a2, b2, γ2, h1.trans k1, k2.trans h2, k3, fun t ht => ?_⟩
  obtain ⟨u1, u2⟩ := h4 t ⟨k1.trans ht.1, ht.2.trans k2⟩
  obtain ⟨v1, v2⟩ := k4 t ht
  refine ⟨⟨u1, by rw [u2]; exact v1⟩, ?_⟩
  unfold cT
  rw [F.add, u2, v2]

omit [MetricSpace X] in
lemma word_ne {S : Bool → Set X} {τ : Bool → X → ℝ} {P : Bool → ℝ × ℝ → X}
    (hl : ∀ a b, Link Φ (P a) (P b) (S a) (τ a)) :
    ∀ (l : List Bool) (c : Bool) (a b : ℝ) (γ : ℝ → ℝ × ℝ), Crs a b γ →
      ∃ t ∈ Icc a b, P c (γ t) ∈ Wd Φ S τ (c :: l)
  | [], c, a, b, γ, hγ => by
    obtain ⟨a1, b1, γ1, h1, h2, h3, h4⟩ := hl c c a b γ hγ
    exact ⟨a1, ⟨h1, h3.le.trans h2⟩, (h4 a1 ⟨le_rfl, h3.le⟩).1, mem_univ _⟩
  | d :: l, c, a, b, γ, hγ => by
    obtain ⟨a1, b1, γ1, h1, h2, h3, h4⟩ := hl c d a b γ hγ
    obtain ⟨t, ht, h5⟩ := word_ne hl l d a1 b1 γ1 h3
    exact ⟨t, ⟨h1.trans ht.1, ht.2.trans h2⟩, (h4 t ht).1, by rw [(h4 t ht).2]; exact h5⟩

theorem links_ent (F : Flw Φ) (hN : IsCompact N) (hη : 0 < η) {S : Bool → Set X}
    {τ : Bool → X → ℝ} {P : Bool → ℝ × ℝ → X} (hP : ∀ a, Pc Φ N h η (S a) (τ a))
    (disj : Disjoint (S true) (S false)) (hl : ∀ a b, Link Φ (P a) (P b) (S a) (τ a)) :
    0 < coverEntropy (Φ 1) (Kinv Φ N) := by
  refine ent_pos F hN (fun a => (hP a).cpt) disj (fun a => (hP a).cont) (fun a => (hP a).pos)
    (fun a => (hP a).seg) (fun a => (hP a).h0) hη (fun a => (hP a).tr) (fun l => ?_)
  have hc : Crs (-1) 1 (fun t => (t, 0)) :=
    ⟨by norm_num, by fun_prop, fun t ht => abs_le.2 ht, by simp, by simp⟩
  cases l with
  | nil => obtain ⟨t, _⟩ := word_ne hl [] true _ _ _ hc; exact ⟨P true (t, 0), mem_univ _⟩
  | cons c l => obtain ⟨t, _, h⟩ := word_ne hl l c _ _ _ hc; exact ⟨_, h⟩

lemma two_ent (F : Flw Φ) (hN : IsCompact N) (hη : 0 < η) {SA SB : Set X} {tA tB : X → ℝ}
    {A B : ℝ × ℝ → X} (hA : Pc Φ N h η SA tA) (hB : Pc Φ N h η SB tB) (disj : Disjoint SA SB)
    (l1 : Link Φ A A SA tA) (l2 : Link Φ A B SA tA) (l3 : Link Φ B A SB tB)
    (l4 : Link Φ B B SB tB) : 0 < coverEntropy (Φ 1) (Kinv Φ N) :=
  links_ent F hN hη (h := h) (S := fun a => cond a SA SB) (τ := fun a => cond a tA tB)
    (P := fun a => cond a A B) (fun a => by cases a <;> assumption) disj
    (fun a b => by cases a <;> cases b <;> assumption)

/-- the chain of boxes `A0 → A1 → {A0,B0}`, `B0 → B1 → B2 → B3 → {A0,B0}` -/
theorem chain_ent (F : Flw Φ) (hN : IsCompact N) (hη : 0 < η) {SA0 SA1 SB0 SB1 SB2 SB3 : Set X}
    {tA0 tA1 tB0 tB1 tB2 tB3 : X → ℝ} {A0 A1 B0 B1 B2 B3 : ℝ × ℝ → X}
    (pA0 : Pc Φ N h η SA0 tA0) (pA1 : Pc Φ N h η SA1 tA1) (pB0 : Pc Φ N h η SB0 tB0)
    (pB1 : Pc Φ N h η SB1 tB1) (pB2 : Pc Φ N h η SB2 tB2) (pB3 : Pc Φ N h η SB3 tB3)
    (disj : Disjoint SA0 SB0)
    (l1 : Link Φ A0 A1 SA0 tA0) (l2 : Link Φ A1 A0 SA1 tA1) (l3 : Link Φ A1 B0 SA1 tA1)
    (l4 : Link Φ B0 B1 SB0 tB0) (l5 : Link Φ B1 B2 SB1 tB1) (l6 : Link Φ B2 B3 SB2 tB2)
    (l7 : Link Φ B3 A0 SB3 tB3) (l8 : Link Φ B3 B0 SB3 tB3) :
    0 < coverEntropy (Φ 1) (Kinv Φ N) := by
  have qA := pA0.comp F pA1
  have qB := ((pB0.comp F pB1).comp F pB2).comp F pB3
  have m1 := l1.comp F l2
  have m2 := l1.comp F l3
  have m3 := (((l4.comp F l5).comp F l6).comp F l7)
  have m4 := (((l4.comp F l5).comp F l6).comp F l8)
  exact two_ent F hN hη qA qB ((disj.mono_left (fun p hp => hp.1)).mono_right
    (fun p hp => hp.1.1.1)) m1 m2 m3 m4

/-- a continuous map which stretches the square across the square gives a link -/
lemma link_of_map (f : ℝ × ℝ → ℝ × ℝ)
    (hf : ContinuousOn f {s | |s.1| ≤ 1 ∧ |s.2| ≤ 1})
    (hS : ∀ s : ℝ × ℝ, |s.1| ≤ 1 → |s.2| ≤ 1 → P s ∈ S)
    (hm : ∀ s : ℝ × ℝ, |s.1| ≤ 1 → |s.2| ≤ 1 → |(f s).1| ≤ 1 →
      |(f s).2| ≤ 1 ∧ Φ (τ (P s)) (P s) = Q (f s))
    (he : (∀ y, |y| ≤ 1 → (f (-1, y)).1 ≤ -1 ∧ 1 ≤ (f (1, y)).1) ∨
      (∀ y, |y| ≤ 1 → (f (1, y)).1 ≤ -1 ∧ 1 ≤ (f (-1, y)).1)) :
    Link Φ P Q S τ := by
  -- a scalar path from ≤ -1 to ≥ 1 has a subinterval crossing exactly
  have key : ∀ (g : ℝ → ℝ) (a b : ℝ), a ≤ b → ContinuousOn g (Icc a b) → g a ≤ -1 → 1 ≤ g b →
      ∃ a' b', a ≤ a' ∧ a' ≤ b' ∧ b' ≤ b ∧ g a' = -1 ∧ g b' = 1 ∧ ∀ t ∈ Icc a' b', |g t| ≤ 1 := by
    intro g a b hab hg ha hb
    have hZ : IsCompact (Icc a b ∩ g ⁻¹' Ici 1) :=
      isCompact_Icc.of_isClosed_subset (hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
        inter_subset_left
    obtain ⟨b', ⟨hb1, hb2⟩, hb3⟩ := hZ.exists_isLeast ⟨b, ⟨hab, le_rfl⟩, hb⟩
    have hg1 : ContinuousOn g (Icc a b') := hg.mono (Icc_subset_Icc_right hb1.2)
    have hZ' : IsCompact (Icc a b' ∩ g ⁻¹' Iic (-1)) :=
      isCompact_Icc.of_isClosed_subset (hg1.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
        inter_subset_left
    obtain ⟨a', ⟨ha1, ha2⟩, ha3⟩ := hZ'.exists_isGreatest ⟨a, ⟨le_rfl, hb1.1⟩, ha⟩
    simp only [mem_preimage, mem_Ici, mem_Iic] at hb2 ha2
    have hg2 : ContinuousOn g (Icc a' b') := hg1.mono (Icc_subset_Icc_left ha1.1)
    have e1 : g b' = 1 := by
      refine le_antisymm ?_ hb2
      by_contra hlt
      obtain ⟨t, ht, ht1⟩ := intermediate_value_Icc ha1.2 hg2 ⟨by linarith, (not_le.1 hlt).le⟩
      have := hb3 ⟨⟨ha1.1.trans ht.1, ht.2.trans hb1.2⟩, ht1.ge⟩
      have : t = b' := le_antisymm ht.2 this
      subst this; linarith
    have e2 : g a' = -1 := by
      refine le_antisymm ha2 ?_
      by_contra hlt
      obtain ⟨t, ht, ht1⟩ := intermediate_value_Icc ha1.2 hg2 ⟨(not_le.1 hlt).le, by linarith⟩
      have := ha3 ⟨⟨ha1.1.trans ht.1, ht.2⟩, ht1.le⟩
      have : t = a' := le_antisymm this ht.1
      subst this; linarith
    refine ⟨a', b', ha1.1, ha1.2, hb1.2, e2, e1, fun t ht => abs_le.2 ⟨?_, ?_⟩⟩
    · by_contra hlt
      have := ha3 ⟨⟨ha1.1.trans ht.1, ht.2⟩, (not_le.1 hlt).le⟩
      have : t = a' := le_antisymm this ht.1
      subst this; linarith
    · by_contra hlt
      have := hb3 ⟨⟨ha1.1.trans ht.1, ht.2.trans hb1.2⟩, (not_le.1 hlt).le⟩
      have : t = b' := le_antisymm ht.2 this
      subst this; linarith
  intro a b γ hγ
  have hc : ContinuousOn (fun t => f (γ t)) (Icc a b) :=
    hf.comp hγ.cont fun t ht => ⟨hγ.one t ht, hγ.two t ht⟩
  have hc1 : ContinuousOn (fun t => (f (γ t)).1) (Icc a b) := continuous_fst.comp_continuousOn hc
  have ma : a ∈ Icc a b := ⟨le_rfl, hγ.le⟩
  have mb : b ∈ Icc a b := ⟨hγ.le, le_rfl⟩
  have hea : γ a = ((γ a).1, (γ a).2) := rfl
  have heb : γ b = ((γ b).1, (γ b).2) := rfl
  have fin : ∀ a' b', a ≤ a' → a' ≤ b' → b' ≤ b → (∀ t ∈ Icc a' b', |(f (γ t)).1| ≤ 1) →
      (((f (γ a')).1 = -1 ∧ (f (γ b')).1 = 1) ∨ ((f (γ a')).1 = 1 ∧ (f (γ b')).1 = -1)) →
      ∃ a' b' γ', a ≤ a' ∧ b' ≤ b ∧ Crs a' b' γ' ∧
        ∀ t ∈ Icc a' b', P (γ t) ∈ S ∧ Φ (τ (P (γ t))) (P (γ t)) = Q (γ' t) := by
    intro a' b' h1 h2 h3 h4 h5
    have sub : ∀ t ∈ Icc a' b', t ∈ Icc a b := fun t ht => ⟨h1.trans ht.1, ht.2.trans h3⟩
    refine ⟨a', b', fun t => f (γ t), h1, h3, ⟨h2, hc.mono sub, h4, fun t ht => ?_, h5⟩, fun t ht => ⟨?_, ?_⟩⟩
    · exact (hm _ (hγ.one t (sub t ht)) (hγ.two t (sub t ht)) (h4 t ht)).1
    · exact hS _ (hγ.one t (sub t ht)) (hγ.two t (sub t ht))
    · exact (hm _ (hγ.one t (sub t ht)) (hγ.two t (sub t ht)) (h4 t ht)).2
  have up : (f (γ a)).1 ≤ -1 → 1 ≤ (f (γ b)).1 → (∃ a' b' γ', a ≤ a' ∧ b' ≤ b ∧ Crs a' b' γ' ∧
        ∀ t ∈ Icc a' b', P (γ t) ∈ S ∧ Φ (τ (P (γ t))) (P (γ t)) = Q (γ' t)) := fun u v => by
    obtain ⟨a', b', h1, h2, h3, h4, h5, h6⟩ := key _ a b hγ.le hc1 u v
    exact fin a' b' h1 h2 h3 h6 (Or.inl ⟨h4, h5⟩)
  have dn : 1 ≤ (f (γ a)).1 → (f (γ b)).1 ≤ -1 → (∃ a' b' γ', a ≤ a' ∧ b' ≤ b ∧ Crs a' b' γ' ∧
        ∀ t ∈ Icc a' b', P (γ t) ∈ S ∧ Φ (τ (P (γ t))) (P (γ t)) = Q (γ' t)) := fun u v => by
    obtain ⟨a', b', h1, h2, h3, h4, h5, h6⟩ := key (fun t => -(f (γ t)).1) a b hγ.le hc1.neg
      (by linarith) (by linarith)
    exact fin a' b' h1 h2 h3 (fun t ht => by simpa using h6 t ht)
      (Or.inr ⟨by linarith, by linarith⟩)
  rcases hγ.ends with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1] at hea <;> rw [e2] at heb <;>
    rcases he with he | he
  · exact up (by rw [hea]; exact (he _ (hγ.two a ma)).1) (by rw [heb]; exact (he _ (hγ.two b mb)).2)
  · exact dn (by rw [hea]; exact (he _ (hγ.two a ma)).2) (by rw [heb]; exact (he _ (hγ.two b mb)).1)
  · exact dn (by rw [hea]; exact (he _ (hγ.two a ma)).2) (by rw [heb]; exact (he _ (hγ.two b mb)).1)
  · exact up (by rw [hea]; exact (he _ (hγ.two a ma)).1) (by rw [heb]; exact (he _ (hγ.two b mb)).2)
end
end Chem

namespace Chem
open Set Filter Topology Metric
open scoped NNReal

theorem flow_exists {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {V : E → E} {K C : ℝ≥0} (hK : LipschitzWith K V) (hC : ∀ v, ‖V v‖ ≤ C) :
    ∃ Φ : ℝ → E → E, Flw Φ ∧ ∀ v t, HasDerivAt (fun τ => Φ τ v) (V (Φ t v)) t := by
  have hloc : ∀ (v : E) (n : ℕ), ∃ α : ℝ → E, α 0 = v ∧
      ∀ t ∈ Ioo (-((n : ℝ) + 1)) (n + 1), HasDerivAt α (V (α t)) t := by
    intro v n
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    let t0 : Icc (-((n : ℝ) + 1)) (n + 1) := ⟨0, by constructor <;> linarith⟩
    have hP : IsPicardLindelof (fun _ => V) t0 v (C * (n + 1)) 0 C K :=
      IsPicardLindelof.of_time_independent (fun x _ => hC x) hK.lipschitzOnWith (by simp [t0])
    obtain ⟨α, h1, h2⟩ := hP.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨α, h1, fun t ht => (h2 t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩
  choose α h0 hd using hloc
  have agree : ∀ v n m, n ≤ m → EqOn (α v n) (α v m) (Ioo (-((n : ℝ) + 1)) (n + 1)) := by
    intro v n m hnm
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
    refine ODE_solution_unique_of_mem_Ioo (v := fun _ => V) (s := fun _ => univ) (K := K) (t₀ := 0)
      (fun _ _ => hK.lipschitzOnWith) (by constructor <;> linarith)
      (fun t ht => ⟨hd v n t ht, mem_univ _⟩)
      (fun t ht => ⟨hd v m t ⟨by linarith [ht.1], by linarith [ht.2]⟩, mem_univ _⟩) (by rw [h0, h0])
  let Φ : ℝ → E → E := fun t v => α v ⌈|t|⌉₊ t
  have hΦ : ∀ v (n : ℕ), EqOn (fun t => Φ t v) (α v n) (Ioo (-((n : ℝ) + 1)) (n + 1)) := by
    intro v n t ht
    have h1 : |t| < (⌈|t|⌉₊ : ℝ) + 1 := by linarith [Nat.le_ceil |t|]
    rcases le_total ⌈|t|⌉₊ n with h | h
    · exact agree v _ _ h (abs_lt.1 h1)
    · exact (agree v _ _ h ht).symm
  have hder : ∀ v t, HasDerivAt (fun τ => Φ τ v) (V (Φ t v)) t := by
    intro v t
    have h1 : |t| < (⌈|t|⌉₊ : ℝ) + 1 := by linarith [Nat.le_ceil |t|]
    have ht := abs_lt.1 h1
    have h2 := hd v _ t ht
    exact h2.congr_of_eventuallyEq ((hΦ v _).eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2))
  have hz : ∀ v, Φ 0 v = v := fun v => h0 v _
  have huniq : ∀ (f g : ℝ → E), (∀ t, HasDerivAt f (V (f t)) t) → (∀ t, HasDerivAt g (V (g t)) t) →
      f 0 = g 0 → f = g := fun f g hf hg h =>
    ODE_solution_unique_univ (v := fun _ => V) (s := fun _ => univ) (K := K) (t₀ := 0)
      (fun _ => hK.lipschitzOnWith) (fun t => ⟨hf t, mem_univ _⟩) (fun t => ⟨hg t, mem_univ _⟩) h
  have hadd : ∀ s t v, Φ (s + t) v = Φ s (Φ t v) := by
    intro s t v
    have := huniq (fun s => Φ (s + t) v) (fun s => Φ s (Φ t v)) (fun s => by
      simpa using (hder v (s + t)).comp_add_const s t) (hder _) (by simp [hz])
    exact congrFun this s
  have hcd : ∀ v, Continuous fun t => Φ t v := fun v =>
    continuous_iff_continuousAt.2 fun t => (hder v t).continuousAt
  have hpos : ∀ v w t, 0 ≤ t → dist (Φ t v) (Φ t w) ≤ dist v w * Real.exp (K * t) := by
    intro v w t ht
    have := dist_le_of_trajectories_ODE (v := fun _ => V) (K := K) (a := 0) (b := t) (δ := dist v w)
      (fun _ => hK) (hcd v).continuousOn (fun t _ => (hder v t).hasDerivWithinAt)
      (hcd w).continuousOn (fun t _ => (hder w t).hasDerivWithinAt) (by simp [hz]) t ⟨ht, le_rfl⟩
    simpa using this
  have hneg : ∀ v w t, 0 ≤ t → dist (Φ (-t) v) (Φ (-t) w) ≤ dist v w * Real.exp (K * t) := by
    intro v w t ht
    have hr : ∀ v t, HasDerivAt (fun τ => Φ (-τ) v) (-V (Φ (-t) v)) t := fun v t => by
      have := (hder v (-t)).scomp t (hasDerivAt_neg t)
      rw [neg_one_smul] at this
      exact this
    have := dist_le_of_trajectories_ODE (v := fun _ x => -V x) (K := K) (a := 0) (b := t)
      (δ := dist v w) (f := fun t => Φ (-t) v) (g := fun t => Φ (-t) w)
      (fun _ => hK.neg) ((hcd v).comp continuous_neg).continuousOn
      (fun t _ => (hr v t).hasDerivWithinAt)
      ((hcd w).comp continuous_neg).continuousOn (fun t _ => (hr w t).hasDerivWithinAt)
      (by simp [hz]) t ⟨ht, le_rfl⟩
    simpa using this
  have hall : ∀ v w t, dist (Φ t v) (Φ t w) ≤ dist v w * Real.exp (K * |t|) := by
    intro v w t
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h]; exact hpos v w t h
    · rw [abs_of_nonpos h]; simpa using hneg v w (-t) (by linarith)
  refine ⟨Φ, ⟨?_, hz, hadd⟩, hder⟩
  rw [continuous_iff_continuousAt]
  rintro ⟨t, v⟩
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have h1 : Tendsto (fun p : ℝ × E => dist p.2 v * Real.exp (K * |p.1|) + dist (Φ p.1 v) (Φ t v))
      (𝓝 (t, v)) (𝓝 0) := by
    have : Continuous fun p : ℝ × E =>
        dist p.2 v * Real.exp (K * |p.1|) + dist (Φ p.1 v) (Φ t v) :=
      ((continuous_snd.dist continuous_const).mul (by fun_prop)).add
        (((hcd v).comp continuous_fst).dist continuous_const)
    simpa using this.tendsto (t, v)
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun p => (dist_triangle _ (Φ p.1 v) _).trans (by gcongr; exact hall _ _ _)) h1

/-- a scalar function whose derivative is nonnegative whenever it is nonpositive stays nonnegative -/
lemma stay_nonneg {g g' : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t) (h0 : 0 ≤ g 0)
    (h : ∀ t, g t ≤ 0 → 0 ≤ g' t) : ∀ t, 0 ≤ t → 0 ≤ g t := by
  intro t ht
  by_contra hlt
  push Not at hlt
  have hc : Continuous g := continuous_iff_continuousAt.2 fun t => (hg t).continuousAt
  have hZ : IsCompact (Icc 0 t ∩ g ⁻¹' Ici 0) := isCompact_Icc.inter_right (isClosed_Ici.preimage hc)
  obtain ⟨s, ⟨hs1, hs2⟩, hs3⟩ := hZ.exists_isGreatest ⟨0, ⟨le_rfl, ht⟩, h0⟩
  have hm : MonotoneOn g (Icc s t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc s t) hc.continuousOn
      (fun x _ => (hg x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hg x).deriv]
    refine h x (le_of_lt (not_le.1 fun hx0 => ?_))
    exact absurd (hs3 ⟨⟨hs1.1.trans hx.1.le, hx.2.le⟩, hx0⟩) (not_le.2 hx.1)
  have := hm ⟨le_rfl, hs1.2⟩ ⟨hs1.2, le_rfl⟩ hs1.2
  simp only [mem_preimage, mem_Ici] at hs2
  linarith

lemma right_pos {φ : ℝ → ℝ} {d x : ℝ} (hφ : HasDerivAt φ d x) (h0 : 0 ≤ φ x) (h : φ x = 0 → 0 < d) :
    ∀ᶠ t in 𝓝[>] x, 0 ≤ φ t := by
  rcases h0.eq_or_lt with h1 | h1
  · have hd := h h1.symm
    have h2 := hasDerivAt_iff_tendsto_slope.1 hφ
    have h3 : ∀ᶠ t in 𝓝[≠] x, 0 < slope φ x t := h2.eventually (lt_mem_nhds hd)
    have h4 := h3.filter_mono (nhdsWithin_mono x (fun t (ht : x < t) => ht.ne'))
    filter_upwards [h4, self_mem_nhdsWithin] with t ht hxt
    rw [slope_def_field, ← h1, sub_zero, div_pos_iff_of_pos_right (sub_pos.2 hxt)] at ht
    exact ht.le
  · exact ((hφ.continuousAt.eventually (lt_mem_nhds h1)).filter_mono nhdsWithin_le_nhds).mono
      fun t ht => le_of_lt ht

/-- first exit lemma: a box growing like `exp (lam τ)` is not left -/
lemma no_exit {e e' : Fin 3 → ℝ → ℝ} {E : Fin 3 → ℝ} {lam : ℝ}
    (hd : ∀ i τ, HasDerivAt (e i) (e' i τ) τ) (h0 : ∀ i, |e i 0| ≤ E i)
    (h : ∀ τ ∈ Ico (0 : ℝ) 1, (∀ j, |e j τ| ≤ E j * Real.exp (lam * τ)) → ∀ i,
      (e i τ = E i * Real.exp (lam * τ) → e' i τ < lam * (E i * Real.exp (lam * τ))) ∧
      (-e i τ = E i * Real.exp (lam * τ) → -e' i τ < lam * (E i * Real.exp (lam * τ)))) :
    ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i, |e i τ| ≤ E i * Real.exp (lam * τ) := by
  have hc : ∀ i, Continuous (e i) := fun i =>
    continuous_iff_continuousAt.2 fun t => (hd i t).continuousAt
  have hG : ∀ i τ, HasDerivAt (fun τ => E i * Real.exp (lam * τ)) (lam * (E i * Real.exp (lam * τ))) τ := by
    intro i τ
    have := (((hasDerivAt_id τ).const_mul lam).exp).const_mul (E i)
    refine this.congr_deriv ?_
    simp; ring
  have hcl : IsClosed {τ | ∀ i, |e i τ| ≤ E i * Real.exp (lam * τ)} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (hc i).abs (by fun_prop)
  refine fun τ hτ => (IsClosed.Icc_subset_of_forall_mem_nhdsWithin (hcl.inter isClosed_Icc)
    (by simpa using h0) ?_ hτ)
  rintro x ⟨hx, hx1⟩
  have hx' := h x hx1 hx
  have : ∀ i, ∀ᶠ t in 𝓝[>] x, |e i t| ≤ E i * Real.exp (lam * t) := by
    intro i
    have a1 := right_pos ((hG i x).sub (hd i x)) (sub_nonneg.2 (le_of_abs_le (hx i)))
      (fun h1 => sub_pos.2 ((hx' i).1 (sub_eq_zero.1 h1).symm))
    have a2 := right_pos ((hG i x).add (hd i x)) (by have := neg_le_of_abs_le (hx i); simp; linarith)
      (fun h1 => by have := (hx' i).2 (by simp at h1; linarith); linarith)
    filter_upwards [a1, a2] with t h1 h2
    simp at h1 h2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  exact eventually_all.2 this
end Chem

namespace Chem
open Set Filter Topology Metric
open scoped NNReal

/-- the polynomial field -/
noncomputable def pf3 (x y z : ℝ) : Fin 3 → ℝ :=
  ![x ^ 2 - 3 / 2 * (x * y) + 1 / 2 * z, 3 / 2 * (x * y - y), 1 / 4 * x ^ 2 - 1 / 2 * z]

noncomputable def cl (x : ℝ) : ℝ := max 0 (min 64 x)

lemma cl_nonneg (x : ℝ) : 0 ≤ cl x := le_max_left _ _
lemma cl_le (x : ℝ) : cl x ≤ 64 := max_le (by norm_num) (min_le_left _ _)
lemma cl_eq {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 64) : cl x = x := by
  rw [cl, min_eq_right h1, max_eq_right h0]
lemma cl_zero {x : ℝ} (h0 : x ≤ 0) : cl x = 0 := by
  rw [cl, min_eq_right (by linarith), max_eq_left h0]
lemma cl_lip (x y : ℝ) : |cl x - cl y| ≤ |x - y| := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  simp only [sub_self, abs_zero]
  refine max_le (abs_nonneg _) ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  simp

/-- the cut-off field -/
noncomputable def cfld (v : Fin 3 → ℝ) : Fin 3 → ℝ := pf3 (cl (v 0)) (cl (v 1)) (cl (v 2))

lemma cfld_lip : LipschitzWith 400 cfld := by
  refine LipschitzWith.of_dist_le_mul fun v w => ?_
  have hc : ∀ i, |cl (v i) - cl (w i)| ≤ dist v w := fun i =>
    (cl_lip _ _).trans (by simpa [Real.dist_eq] using dist_le_pi_dist v w i)
  have hx := abs_le.1 (hc 0)
  have hy := abs_le.1 (hc 1)
  have hz := abs_le.1 (hc 2)
  have h1 := cl_nonneg (v 0)
  have h2 := cl_nonneg (w 0)
  have h3 := cl_nonneg (v 1)
  have h4 := cl_nonneg (w 1)
  have k1 := cl_le (v 0)
  have k2 := cl_le (w 0)
  have k3 := cl_le (v 1)
  have k4 := cl_le (w 1)
  have hD : (0 : ℝ) ≤ dist v w := dist_nonneg
  unfold cfld
  generalize cl (v 0) = a at *
  generalize cl (w 0) = a' at *
  generalize cl (v 1) = b at *
  generalize cl (w 1) = b' at *
  generalize cl (v 2) = c at *
  generalize cl (w 2) = c' at *
  generalize dist v w = D at *
  have e1 : |a ^ 2 - a' ^ 2| ≤ 128 * D := by
    rw [show a ^ 2 - a' ^ 2 = (a + a') * (a - a') by ring, abs_mul]
    exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 hx) (abs_nonneg _) (by norm_num)
  have e2 : |a * b - a' * b'| ≤ 128 * D := by
    rw [show a * b - a' * b' = a * (b - b') + b' * (a - a') by ring]
    have f1 : |a * (b - b')| ≤ 64 * D := by
      rw [abs_mul]
      exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 hy) (abs_nonneg _) (by norm_num)
    have f2 : |b' * (a - a')| ≤ 64 * D := by
      rw [abs_mul]
      exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 hx) (abs_nonneg _) (by norm_num)
    exact (abs_add_le _ _).trans (by linarith)
  have e1' := abs_le.1 e1
  have e2' := abs_le.1 e2
  refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
  rw [Real.dist_eq, abs_le]
  fin_cases i <;> simp only [pf3, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
    norm_num <;> constructor <;> linarith [hx.1, hx.2, hy.1, hy.2, hz.1, hz.2]

lemma cfld_bdd (v : Fin 3 → ℝ) : ‖cfld v‖ ≤ (20000 : ℝ≥0) := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  have h1 := cl_nonneg (v 0)
  have h3 := cl_nonneg (v 1)
  have h5 := cl_nonneg (v 2)
  have k1 := cl_le (v 0)
  have k3 := cl_le (v 1)
  have k5 := cl_le (v 2)
  unfold cfld
  generalize cl (v 0) = a at *
  generalize cl (v 1) = b at *
  generalize cl (v 2) = c at *
  have e1 : 0 ≤ a * b := by positivity
  have e2 : a * b ≤ 64 * 64 := by gcongr
  have e3 : a ^ 2 ≤ 64 ^ 2 := by gcongr
  have e4 := sq_nonneg a
  rw [Real.norm_eq_abs, abs_le]
  fin_cases i <;> simp only [pf3, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
    norm_num <;> constructor <;> linarith

/-- data of the global flow of the cut-off field -/
structure CF (Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) : Prop where
  F : Flw Φ
  der : ∀ v t, HasDerivAt (fun τ => Φ τ v) (cfld (Φ t v)) t

lemma exists_CF : ∃ Φ, CF Φ := by
  obtain ⟨Φ, h1, h2⟩ := flow_exists cfld_lip cfld_bdd
  exact ⟨Φ, h1, h2⟩

def Box : Set (Fin 3 → ℝ) := Icc 0 (fun _ => 64)

lemma mem_Box {v : Fin 3 → ℝ} : v ∈ Box ↔ ∀ i, 0 ≤ v i ∧ v i ≤ 64 := by
  simp [Box, Pi.le_def, forall_and]

lemma cfld_eq {v : Fin 3 → ℝ} (h : v ∈ Box) : cfld v = pf3 (v 0) (v 1) (v 2) := by
  rw [mem_Box] at h
  rw [cfld, cl_eq (h 0).1 (h 0).2, cl_eq (h 1).1 (h 1).2, cl_eq (h 2).1 (h 2).2]

lemma CF.comp {Φ} (C : CF Φ) (v : Fin 3 → ℝ) (t : ℝ) (i : Fin 3) :
    HasDerivAt (fun τ => Φ τ v i) (cfld (Φ t v) i) t := hasDerivAt_pi.1 (C.der v t) i

lemma CF.nonneg {Φ} (C : CF Φ) {v : Fin 3 → ℝ} (hv : ∀ i, 0 ≤ v i) (i : Fin 3) :
    ∀ t, 0 ≤ t → 0 ≤ Φ t v i := by
  refine stay_nonneg (fun t => C.comp v t i) (by rw [C.F.zero]; exact hv i) fun t ht => ?_
  have h0 := cl_nonneg (Φ t v 0)
  have h2 := cl_nonneg (Φ t v 2)
  have h3 := cl_zero ht
  fin_cases i <;> simp only [cfld, pf3, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] at h3 ⊢ <;>
    rw [h3]
  · nlinarith
  · norm_num
  · nlinarith [sq_nonneg (cl (Φ t v 0))]

lemma CF.move {Φ} (C : CF Φ) (v : Fin 3 → ℝ) (s t : ℝ) (i : Fin 3) :
    |Φ t v i - Φ s v i| ≤ 20000 * |t - s| := by
  have := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun τ => Φ τ v i) (C := 20000) (fun x _ => (C.comp v x i).hasDerivWithinAt)
    (fun x _ => (norm_le_pi_norm _ i).trans (by simpa using cfld_bdd (Φ x v))) (mem_univ s) (mem_univ t)
  simpa [Real.norm_eq_abs] using this
end Chem

namespace Chem
open Finset Polynomial

def ones (w L : ℕ) : ℕ := (2 ^ (w * L) - 1) / (2 ^ w - 1)

/-- positive part of a packed integer (a guess, checked later) -/
def pos (w U : ℕ) (r : ℤ) : ℕ :=
  let W := (r + (U * 2 ^ (w - 1) : ℕ)).toNat
  W &&& (((W >>> (w - 1)) &&& U) * (2 ^ (w - 1) - 1))

def neg (w U : ℕ) (r : ℤ) : ℕ := ((pos w U r : ℤ) - r).toNat

/-- the sum of the absolute values of the digits, if `nok` holds -/
def nv (w U : ℕ) (r : ℤ) : ℕ := pos w U r % (2 ^ w - 1) + neg w U r % (2 ^ w - 1)

def nok (w m U : ℕ) (r : ℤ) : Bool :=
  ((pos w U r : ℤ) - (neg w U r : ℤ) == r) &&
  ((pos w U r &&& (U * (2 ^ m - 1))) == pos w U r) &&
  ((neg w U r &&& (U * (2 ^ m - 1))) == neg w U r)

/-- the central digit (a guess) -/
def cen (w : ℕ) (r : ℤ) : ℤ := ((r + (2 ^ (w - 1) : ℕ)) % (2 ^ w : ℕ)) - (2 ^ (w - 1) : ℕ)

/-- mask of the allowed slots -/
def allow (w a D : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => ones w (D + 1) + 2 ^ (w * a) * allow w a D j

/-! digits -/

lemma digit_sum {B : ℕ} (hB : 0 < B) : ∀ (L : ℕ) (f : ℕ → ℕ), (∀ i, f i < B) → ∀ j,
    (∑ i ∈ range L, f i * B ^ i) / B ^ j % B = if j < L then f j else 0
  | 0, f, _, j => by simp
  | L + 1, f, hf, j => by
    have hs : ∑ i ∈ range (L + 1), f i * B ^ i = f 0 + B * ∑ i ∈ range L, f (i + 1) * B ^ i := by
      rw [sum_range_succ', mul_sum, add_comm]
      congr 1
      · simp
      · exact sum_congr rfl fun i _ => by ring
    rw [hs]
    cases j with
    | zero => simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0)]
    | succ j =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB,
        Nat.div_eq_of_lt (hf 0), zero_add, digit_sum hB L (fun i => f (i + 1)) (fun i => hf _) j]
      simp

lemma sum_digits {B : ℕ} (hB : 0 < B) : ∀ (L n : ℕ), n < B ^ L →
    ∑ i ∈ range L, (n / B ^ i % B) * B ^ i = n
  | 0, n, h => by simp at h; simp [h]
  | L + 1, n, h => by
    have h1 : n / B < B ^ L := by
      rw [Nat.div_lt_iff_lt_mul hB]; rwa [pow_succ] at h
    have := sum_digits hB L (n / B) h1
    rw [sum_range_succ']
    have h2 : ∑ i ∈ range L, n / B ^ (i + 1) % B * B ^ (i + 1) = B * (n / B) := by
      conv_rhs => rw [← this]
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by rw [pow_succ' B i, ← Nat.div_div_eq_div_mul]; ring
    rw [h2]; simp [Nat.div_add_mod]

/-- the mask `U` has digits `u i ∈ {0,1}` -/
structure Msk (w L : ℕ) (u : ℕ → ℕ) (U : ℕ) : Prop where
  eq : U = ∑ i ∈ range L, u i * (2 ^ w) ^ i
  le : ∀ i, u i ≤ 1

lemma ones_eq {w : ℕ} (hw : 0 < w) (L : ℕ) : ones w L = ∑ i ∈ range L, (2 ^ w) ^ i := by
  rw [Nat.geomSum_eq (Nat.one_lt_two_pow hw.ne'), ones, pow_mul]

lemma msk_ones {w : ℕ} (hw : 0 < w) (L : ℕ) : Msk w L (fun _ => 1) (ones w L) :=
  ⟨by rw [ones_eq hw]; simp, by simp⟩

lemma msk_allow {w a D : ℕ} (hw : 0 < w) (hD : D < a) :
    ∀ J, Msk w (a * J) (fun i => if i % a ≤ D then 1 else 0) (allow w a D J)
  | 0 => ⟨by simp [allow], fun i => by split_ifs <;> simp⟩
  | J + 1 => by
    refine ⟨?_, fun i => by split_ifs <;> simp⟩
    rw [allow, (msk_allow hw hD J).eq, ones_eq hw, mul_add, mul_one, add_comm (a * J) a,
      sum_range_add (fun i => (if i % a ≤ D then 1 else 0) * (2 ^ w) ^ i) a (a * J)]
    congr 1
    · have : range (D + 1) ⊆ range a := range_subset_range.2 hD
      rw [← sum_subset_zero_on_sdiff this (f := fun i => (2 ^ w) ^ i) (fun x hx => ?_) (fun x hx => ?_)]
      · simp only [mem_sdiff, mem_range] at hx
        rw [Nat.mod_eq_of_lt hx.1, if_neg (by omega), zero_mul]
      · simp only [mem_range] at hx
        rw [Nat.mod_eq_of_lt (by omega), if_pos (by omega), one_mul]
    · rw [mul_sum]
      exact sum_congr rfl fun i _ => by rw [Nat.add_mod_left, pow_mul]; ring

lemma masked {w m L U n : ℕ} {u : ℕ → ℕ} (hU : Msk w L u U) (hm : m ≤ w)
    (h : n &&& (U * (2 ^ m - 1)) = n) :
    n < (2 ^ w) ^ L ∧ ∀ i, n / (2 ^ w) ^ i % 2 ^ w ≤ if i < L then u i * (2 ^ m - 1) else 0 := by
  have hB : 0 < 2 ^ w := by positivity
  have hmw : 2 ^ m ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hm
  have hm0 : 0 < 2 ^ m := by positivity
  have hf : ∀ i, u i * (2 ^ m - 1) < 2 ^ w := fun i => by
    have := hU.le i
    calc _ ≤ 1 * (2 ^ m - 1) := Nat.mul_le_mul_right _ this
      _ < _ := by omega
  have hE : U * (2 ^ m - 1) = ∑ i ∈ range L, (u i * (2 ^ m - 1)) * (2 ^ w) ^ i := by
    rw [hU.eq, sum_mul]
    exact sum_congr rfl fun i _ => by ring
  have hd : ∀ i, n / (2 ^ w) ^ i % 2 ^ w ≤ if i < L then u i * (2 ^ m - 1) else 0 := by
    intro i
    rw [← digit_sum hB L _ hf i, ← hE]
    have : n / (2 ^ w) ^ i % 2 ^ w =
        (n / (2 ^ w) ^ i % 2 ^ w) &&& (U * (2 ^ m - 1) / (2 ^ w) ^ i % 2 ^ w) := by
      rw [← Nat.and_mod_two_pow, ← pow_mul, ← Nat.and_div_two_pow, h]
    rw [this]
    exact Nat.and_le_right
  refine ⟨?_, hd⟩
  have h1 : n ≤ U * (2 ^ m - 1) := by rw [← h]; exact Nat.and_le_right
  refine h1.trans_lt ?_
  rw [hE]
  have : ∀ L, ∑ i ∈ range L, (u i * (2 ^ m - 1)) * (2 ^ w) ^ i < (2 ^ w) ^ L := by
    intro L
    induction L with
    | zero => simp
    | succ L ih =>
      rw [sum_range_succ, pow_succ]
      have := hf L
      calc _ < (2 ^ w) ^ L + (u L * (2 ^ m - 1)) * (2 ^ w) ^ L := by omega
        _ = (2 ^ w) ^ L * (u L * (2 ^ m - 1) + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ this
  exact this L

/-! polynomials -/

noncomputable def l1 (p : ℤ[X]) : ℤ := ∑ i ∈ p.support, |p.coeff i|

lemma l1_eq {p : ℤ[X]} {s : Finset ℕ} (h : p.support ⊆ s) : l1 p = ∑ i ∈ s, |p.coeff i| :=
  sum_subset h fun i _ hi => by rw [notMem_support_iff.1 hi, abs_zero]

lemma l1_nonneg (p : ℤ[X]) : 0 ≤ l1 p := sum_nonneg fun _ _ => abs_nonneg _

lemma l1_add (p q : ℤ[X]) : l1 (p + q) ≤ l1 p + l1 q := by
  rw [l1_eq (support_add : (p + q).support ⊆ _), l1_eq (subset_union_left : p.support ⊆ p.support ∪ q.support),
    l1_eq (subset_union_right : q.support ⊆ p.support ∪ q.support), ← sum_add_distrib]
  exact sum_le_sum fun i _ => by rw [coeff_add]; exact abs_add_le _ _

lemma l1_neg (p : ℤ[X]) : l1 (-p) = l1 p := by simp [l1, support_neg]

lemma l1_sub (p q : ℤ[X]) : l1 (p - q) ≤ l1 p + l1 q := by
  rw [sub_eq_add_neg, ← l1_neg q]; exact l1_add _ _

lemma l1_monomial (i : ℕ) (c : ℤ) : l1 (monomial i c) = |c| := by
  rw [l1_eq (support_monomial_subset i c)]; simp

lemma l1_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) : l1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha]; exact (l1_add _ _).trans (by linarith)

lemma l1_mul (p q : ℤ[X]) : l1 (p * q) ≤ l1 p * l1 q := by
  rw [mul_eq_sum_sum]
  refine (l1_sum _ _).trans ?_
  unfold l1
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [Polynomial.sum, mul_sum]
  refine (l1_sum _ _).trans (sum_le_sum fun j _ => ?_)
  rw [l1_monomial, abs_mul]

/-- a polynomial with small coefficients is determined by its value at `B` -/
lemma eval_inj {B : ℤ} {p : ℤ[X]} (h : p.eval B = 0) (h1 : l1 p < B) : p = 0 := by
  by_contra hp
  have hB : 0 < B := (l1_nonneg p).trans_lt h1
  obtain ⟨q, hq⟩ : X ^ p.natTrailingDegree ∣ p := X_pow_dvd_iff.2 fun d hd =>
    coeff_eq_zero_of_lt_natTrailingDegree hd
  have h2 : q.coeff 0 = p.coeff p.natTrailingDegree := by
    have := coeff_X_pow_mul q p.natTrailingDegree 0
    rw [zero_add, ← hq] at this; exact this.symm
  have h3 : q.eval B = 0 := by
    rw [hq, eval_mul, eval_pow, eval_X] at h
    exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hB.ne')
  have h4 : B ∣ q.coeff 0 := by
    have := (X_sub_C_mul_divByMonic_eq_sub_modByMonic q B)
    have h5 : (X - C B) ∣ q := dvd_iff_isRoot.2 h3
    obtain ⟨r, hr⟩ := h5
    rw [hr, mul_coeff_zero]
    simp
  have h6 : p.coeff p.natTrailingDegree ≠ 0 := by
    have := trailingCoeff_nonzero_iff_nonzero.2 hp
    exact this
  rw [h2] at h4
  have h7 := Int.le_of_dvd (abs_pos.2 h6) ((dvd_abs _ _).2 h4)
  have h8 : |p.coeff p.natTrailingDegree| ≤ l1 p :=
    single_le_sum (f := fun i => |p.coeff i|) (fun _ _ => abs_nonneg _) (mem_support_iff.2 h6)
  linarith

noncomputable def mon (a b : ℕ) (s1 s2 t : ℝ) (i : ℕ) : ℝ :=
  s1 ^ (i % a) * s2 ^ (i / a % b) * t ^ (i / a / b)

noncomputable def ev (a b : ℕ) (s1 s2 t : ℝ) (p : ℤ[X]) : ℝ :=
  ∑ i ∈ p.support, (p.coeff i : ℝ) * mon a b s1 s2 t i

section
variable {a b : ℕ} {s1 s2 t : ℝ}

lemma ev_eq {p : ℤ[X]} {s : Finset ℕ} (h : p.support ⊆ s) :
    ev a b s1 s2 t p = ∑ i ∈ s, (p.coeff i : ℝ) * mon a b s1 s2 t i :=
  sum_subset h fun i _ hi => by rw [notMem_support_iff.1 hi, Int.cast_zero, zero_mul]

lemma ev_add (p q : ℤ[X]) : ev a b s1 s2 t (p + q) = ev a b s1 s2 t p + ev a b s1 s2 t q := by
  rw [ev_eq (support_add : (p + q).support ⊆ _), ev_eq (subset_union_left : p.support ⊆ p.support ∪ q.support),
    ev_eq (subset_union_right : q.support ⊆ p.support ∪ q.support), ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [coeff_add]; push_cast; ring

lemma ev_neg (p : ℤ[X]) : ev a b s1 s2 t (-p) = -ev a b s1 s2 t p := by
  simp [ev, support_neg]

lemma ev_sub (p q : ℤ[X]) : ev a b s1 s2 t (p - q) = ev a b s1 s2 t p - ev a b s1 s2 t q := by
  rw [sub_eq_add_neg, ev_add, ev_neg, sub_eq_add_neg]

lemma ev_monomial (i : ℕ) (c : ℤ) : ev a b s1 s2 t (monomial i c) = c * mon a b s1 s2 t i := by
  rw [ev_eq (support_monomial_subset i c)]; simp

lemma ev_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) :
    ev a b s1 s2 t (∑ i ∈ s, f i) = ∑ i ∈ s, ev a b s1 s2 t (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ev]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, ev_add, ih]

/-- degree condition -/
def Fit (a b D J : ℕ) (p : ℤ[X]) : Prop := ∀ i ∈ p.support, i % a ≤ D ∧ i / a % b ≤ J

lemma mon_add {i j : ℕ} (h1 : i % a + j % a < a) (h2 : i / a % b + j / a % b < b) :
    (i + j) % a = i % a + j % a ∧ (i + j) / a % b = i / a % b + j / a % b ∧
      mon a b s1 s2 t (i + j) = mon a b s1 s2 t i * mon a b s1 s2 t j := by
  have ha : 0 < a := by omega
  have e1 : (i + j) % a = i % a + j % a := by rw [Nat.add_mod, Nat.mod_eq_of_lt h1]
  have e2 : (i + j) / a = i / a + j / a := by
    rw [Nat.add_div ha, if_neg (by omega), add_zero]
  have hb : 0 < b := by omega
  have e3 : (i + j) / a % b = i / a % b + j / a % b := by rw [e2, Nat.add_mod, Nat.mod_eq_of_lt h2]
  have e4 : (i + j) / a / b = i / a / b + j / a / b := by
    rw [e2, Nat.add_div hb, if_neg (by omega), add_zero]
  refine ⟨e1, e3, ?_⟩
  unfold mon
  rw [e1, e3, e4, pow_add, pow_add, pow_add]; ring

lemma ev_mul {D J D' J' : ℕ} {p q : ℤ[X]} (hp : Fit a b D J p) (hq : Fit a b D' J' q)
    (h1 : D + D' < a) (h2 : J + J' < b) :
    ev a b s1 s2 t (p * q) = ev a b s1 s2 t p * ev a b s1 s2 t q ∧ Fit a b (D + D') (J + J') (p * q) := by
  constructor
  · rw [mul_eq_sum_sum, ev_sum]
    unfold ev
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have := ev_sum (a := a) (b := b) (s1 := s1) (s2 := s2) (t := t) q.support
      (fun j => (monomial (i + j)) (p.coeff i * q.coeff j))
    unfold ev at this
    rw [Polynomial.sum, this, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have h3 := ev_monomial (a := a) (b := b) (s1 := s1) (s2 := s2) (t := t) (i + j)
      (p.coeff i * q.coeff j)
    unfold ev at h3
    have h4 := hp i hi
    have h5 := hq j hj
    rw [h3, (mon_add (by omega) (by omega)).2.2]; push_cast; ring
  · intro k hk
    obtain ⟨i, hi, j, hj, rfl⟩ : ∃ i ∈ p.support, ∃ j ∈ q.support, i + j = k := by
      rw [mem_support_iff, coeff_mul] at hk
      obtain ⟨⟨i, j⟩, h3, h4⟩ := exists_ne_zero_of_sum_ne_zero hk
      exact ⟨i, mem_support_iff.2 (left_ne_zero_of_mul h4), j,
        mem_support_iff.2 (right_ne_zero_of_mul h4), mem_antidiagonal.1 h3⟩
    have h4 := hp i hi
    have h5 := hq j hj
    have h6 := mon_add (a := a) (b := b) (s1 := 0) (s2 := 0) (t := 0) (i := i) (j := j)
      (by omega) (by omega)
    omega

lemma mon_abs (h1 : |s1| ≤ 1) (h2 : |s2| ≤ 1) (h3 : |t| ≤ 1) (i : ℕ) : |mon a b s1 s2 t i| ≤ 1 := by
  unfold mon
  rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_pow]
  exact mul_le_one₀ (mul_le_one₀ (pow_le_one₀ (abs_nonneg _) h1) (by positivity)
    (pow_le_one₀ (abs_nonneg _) h2)) (by positivity) (pow_le_one₀ (abs_nonneg _) h3)

lemma ev_abs (h1 : |s1| ≤ 1) (h2 : |s2| ≤ 1) (h3 : |t| ≤ 1) (p : ℤ[X]) :
    |ev a b s1 s2 t p| ≤ l1 p := by
  unfold ev l1
  push_cast
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (mon_abs h1 h2 h3 i)

lemma ev_cont (p : ℤ[X]) : Continuous fun s : ℝ × ℝ => ev a b s.1 s.2 t p := by
  unfold ev mon; fun_prop
end

/-! the polynomial of a checked packed integer -/

noncomputable def nd (w L n : ℕ) : ℤ[X] :=
  ∑ i ∈ range L, monomial i ((n / (2 ^ w) ^ i % 2 ^ w : ℕ) : ℤ)

noncomputable def dig (w L U : ℕ) (r : ℤ) : ℤ[X] := nd w L (pos w U r) - nd w L (neg w U r)

lemma nd_eval {w L n : ℕ} (h : n < (2 ^ w) ^ L) : (nd w L n).eval ((2 : ℤ) ^ w) = n := by
  unfold nd
  rw [eval_finsetSum]
  simp only [eval_monomial]
  have := sum_digits (B := 2 ^ w) (by positivity) L n h
  conv_rhs => rw [← this]
  push_cast; rfl

lemma nd_coeff (w L n i : ℕ) : (nd w L n).coeff i = if i < L then ((n / (2 ^ w) ^ i % 2 ^ w : ℕ) : ℤ) else 0 := by
  unfold nd
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  rw [sum_ite_eq' (range L) i]; simp

lemma nd_l1 {w m L U n : ℕ} {u : ℕ → ℕ} (hU : Msk w L u U) (hm : m ≤ w)
    (h : n &&& (U * (2 ^ m - 1)) = n) (hw : L * 2 ^ m < 2 ^ w - 1) :
    l1 (nd w L n) ≤ (n % (2 ^ w - 1) : ℕ) ∧ l1 (nd w L n) ≤ L * 2 ^ m := by
  obtain ⟨h1, h2⟩ := masked hU hm h
  have hm0 : 0 < 2 ^ m := by positivity
  have h3 : l1 (nd w L n) ≤ ((∑ i ∈ range L, n / (2 ^ w) ^ i % 2 ^ w : ℕ) : ℤ) := by
    unfold nd
    refine (l1_sum _ _).trans ?_
    push_cast
    refine sum_le_sum fun i _ => ?_
    rw [l1_monomial]
    exact le_of_eq (abs_of_nonneg (Int.natCast_nonneg _))
  have h4 : ∑ i ∈ range L, n / (2 ^ w) ^ i % 2 ^ w ≤ L * 2 ^ m := by
    calc _ ≤ ∑ i ∈ range L, 2 ^ m := sum_le_sum fun i hi => (h2 i).trans (by
            rw [if_pos (mem_range.1 hi)]
            calc _ ≤ 1 * (2 ^ m - 1) := Nat.mul_le_mul_right _ (hU.le i)
              _ ≤ _ := by omega)
      _ = _ := by simp
  refine ⟨h3.trans ?_, h3.trans (by exact_mod_cast h4)⟩
  have h5 : n % (2 ^ w - 1) = ∑ i ∈ range L, n / (2 ^ w) ^ i % 2 ^ w := by
    have h6 : n ≡ ∑ i ∈ range L, n / (2 ^ w) ^ i % 2 ^ w [MOD (2 ^ w - 1)] := by
      conv_lhs => rw [← sum_digits (B := 2 ^ w) (by positivity) L n h1]
      have hB : 2 ^ w ≡ 1 [MOD (2 ^ w - 1)] := by
        have : (2 ^ w - 1) + 1 = 2 ^ w := Nat.sub_add_cancel Nat.one_le_two_pow
        have h7 : (2 ^ w - 1) + 1 ≡ 1 [MOD (2 ^ w - 1)] := Nat.add_modEq_left
        rwa [this] at h7
      have : ∀ s : Finset ℕ, ∑ i ∈ s, n / (2 ^ w) ^ i % 2 ^ w * (2 ^ w) ^ i ≡
          ∑ i ∈ s, n / (2 ^ w) ^ i % 2 ^ w [MOD (2 ^ w - 1)] := by
        intro s
        induction s using Finset.induction_on with
        | empty => rfl
        | insert j s hj ih =>
          rw [sum_insert hj, sum_insert hj]
          refine Nat.ModEq.add ?_ ih
          simpa using (Nat.ModEq.refl (n / (2 ^ w) ^ j % 2 ^ w)).mul (hB.pow j)
      exact this _
    rw [h6]
    exact Nat.mod_eq_of_lt (by omega)
  rw [h5]

lemma dig_spec {w m L U : ℕ} {u : ℕ → ℕ} {r : ℤ} (hU : Msk w L u U) (hm : m ≤ w)
    (hw : L * 2 ^ m < 2 ^ w - 1) (h : nok w m U r = true) :
    (dig w L U r).eval ((2 : ℤ) ^ w) = r ∧ (∀ i ∈ (dig w L U r).support, i < L ∧ u i ≠ 0) ∧
      l1 (dig w L U r) ≤ nv w U r ∧ l1 (dig w L U r) ≤ 2 * (L * 2 ^ m) := by
  simp only [nok, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have a1 := masked hU hm h2
  have a2 := masked hU hm h3
  have b1 := nd_l1 hU hm h2 hw
  have b2 := nd_l1 hU hm h3 hw
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [dig, eval_sub, nd_eval a1.1, nd_eval a2.1, h1]
  · intro i hi
    rw [mem_support_iff, dig, coeff_sub, nd_coeff, nd_coeff] at hi
    by_cases hL : i < L
    · refine ⟨hL, fun hu => hi ?_⟩
      have c1 := a1.2 i
      have c2 := a2.2 i
      rw [if_pos hL, hu, zero_mul] at c1 c2
      rw [if_pos hL, if_pos hL, Nat.le_zero.1 c1, Nat.le_zero.1 c2]; simp
    · rw [if_neg hL, if_neg hL] at hi; simp at hi
  · refine (l1_sub _ _).trans ?_
    unfold nv; push_cast
    have := b1.1; have := b2.1
    push_cast at *; linarith
  · refine (l1_sub _ _).trans ?_
    have := b1.2; have := b2.2; linarith

end Chem

namespace Chem
open Finset Polynomial

/-- evaluation point: slot width and strides, and the real arguments -/
structure Pt where
  w : ℕ
  a : ℕ
  b : ℕ
  s1 : ℝ
  s2 : ℝ
  t : ℝ
  ha : 1 < a
  hb : 1 < b
  hw : 2 < w
  h1 : |s1| ≤ 1
  h2 : |s2| ≤ 1
  h3 : |t| ≤ 1

/-- the packed integer `r` represents the real number `v` -/
def Rp (P : Pt) (D J : ℕ) (M r : ℤ) (v : ℝ) : Prop :=
  ∃ p : ℤ[X], p.eval ((2 : ℤ) ^ P.w) = r ∧ Fit P.a P.b D J p ∧ l1 p ≤ M ∧
    ev P.a P.b P.s1 P.s2 P.t p = v

variable {P : Pt} {D J D' J' : ℕ} {M M' r r' : ℤ} {v v' : ℝ}

lemma Rp.nonneg (h : Rp P D J M r v) : 0 ≤ M := by
  obtain ⟨p, -, -, h, -⟩ := h; exact (l1_nonneg p).trans h

lemma Rp.mono (h : Rp P D J M r v) (hD : D ≤ D') (hJ : J ≤ J') (hM : M ≤ M') : Rp P D' J' M' r v := by
  obtain ⟨p, h1, h2, h3, h4⟩ := h
  exact ⟨p, h1, fun i hi => ⟨(h2 i hi).1.trans hD, (h2 i hi).2.trans hJ⟩, h3.trans hM, h4⟩

lemma Rp.add (h : Rp P D J M r v) (h' : Rp P D J M' r' v') : Rp P D J (M + M') (r + r') (v + v') := by
  obtain ⟨p, h1, h2, h3, h4⟩ := h
  obtain ⟨q, k1, k2, k3, k4⟩ := h'
  refine ⟨p + q, by rw [eval_add, h1, k1], fun i hi => ?_, (l1_add _ _).trans (by linarith),
    by rw [ev_add, h4, k4]⟩
  rcases mem_union.1 (support_add hi) with h | h
  · exact h2 i h
  · exact k2 i h

lemma Rp.neg (h : Rp P D J M r v) : Rp P D J M (-r) (-v) := by
  obtain ⟨p, h1, h2, h3, h4⟩ := h
  exact ⟨-p, by rw [eval_neg, h1], by rw [Fit, support_neg]; exact h2, by rwa [l1_neg],
    by rw [ev_neg, h4]⟩

lemma Rp.sub (h : Rp P D J M r v) (h' : Rp P D J M' r' v') : Rp P D J (M + M') (r - r') (v - v') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact h.add h'.neg

lemma Rp.mul (h : Rp P D J M r v) (h' : Rp P D' J' M' r' v') (hD : D + D' < P.a) (hJ : J + J' < P.b) :
    Rp P (D + D') (J + J') (M * M') (r * r') (v * v') := by
  obtain ⟨p, h1, h2, h3, h4⟩ := h
  obtain ⟨q, k1, k2, k3, k4⟩ := h'
  have := ev_mul (s1 := P.s1) (s2 := P.s2) (t := P.t) h2 k2 hD hJ
  exact ⟨p * q, by rw [eval_mul, h1, k1], this.2,
    (l1_mul _ _).trans (mul_le_mul h3 k3 (l1_nonneg _) ((l1_nonneg _).trans h3)), by rw [this.1, h4, k4]⟩

lemma Rp.mon (P : Pt) (i : ℕ) (c : ℤ) :
    Rp P (i % P.a) (i / P.a % P.b) |c| (c * 2 ^ (P.w * i)) (c * mon P.a P.b P.s1 P.s2 P.t i) :=
  ⟨monomial i c, by rw [eval_monomial, pow_mul], fun j hj => by
    have := support_monomial_subset i c hj
    rw [mem_singleton] at this
    subst this; exact ⟨le_rfl, le_rfl⟩, (l1_monomial _ _).le, ev_monomial _ _⟩

lemma Rp.const (P : Pt) (c : ℤ) : Rp P 0 0 |c| c c := by
  have := Rp.mon P 0 c
  simpa [Chem.mon] using this

lemma Rp.smul (h : Rp P D J M r v) (c : ℤ) : Rp P D J (|c| * M) (c * r) (c * v) := by
  obtain ⟨p, h1, h2, h3, h4⟩ := h
  refine ⟨C c * p, by simp [h1], fun i hi => h2 i ?_, ?_, ?_⟩
  · rw [mem_support_iff, coeff_C_mul] at hi
    exact mem_support_iff.2 (right_ne_zero_of_mul hi)
  · refine (l1_mul _ _).trans ?_
    have := l1_monomial 0 c
    rw [monomial_zero_left] at this
    rw [this]
    exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
  · rw [← h4, ev_eq (p := C c * p) (s := p.support), ev, mul_sum]
    · exact sum_congr rfl fun i _ => by rw [coeff_C_mul]; push_cast; ring
    · intro i hi
      rw [mem_support_iff, coeff_C_mul] at hi
      exact mem_support_iff.2 (right_ne_zero_of_mul hi)

lemma Rp.time (P : Pt) : Rp P 0 0 1 (2 ^ (P.w * (P.a * P.b))) P.t := by
  have ha : 0 < P.a := by have := P.ha; omega
  have hb : 0 < P.b := by have := P.hb; omega
  have h := Rp.mon P (P.a * P.b) 1
  simpa [Chem.mon, ha, hb] using h

lemma Rp.fst (P : Pt) : Rp P 1 0 1 (2 ^ P.w) P.s1 := by
  have ha := P.ha
  have h := Rp.mon P 1 1
  rw [Nat.mod_eq_of_lt ha, Nat.div_eq_of_lt ha] at h
  simpa [Chem.mon, Nat.mod_eq_of_lt ha, Nat.div_eq_of_lt ha] using h

lemma Rp.snd (P : Pt) : Rp P 0 1 1 (2 ^ (P.w * P.a)) P.s2 := by
  have ha : 0 < P.a := by have := P.ha; omega
  have h := Rp.mon P P.a 1
  rw [Nat.mod_self, Nat.div_self ha, Nat.mod_eq_of_lt P.hb] at h
  simpa [Chem.mon, ha, Nat.mod_eq_of_lt P.hb, Nat.div_eq_of_lt P.hb] using h

/-- the value of a checked packed integer -/
noncomputable def vl (P : Pt) (L U : ℕ) (r : ℤ) : ℝ := ev P.a P.b P.s1 P.s2 P.t (dig P.w L U r)

lemma cen_abs (w : ℕ) (hw : 0 < w) (r : ℤ) : 2 * |cen w r| ≤ 2 ^ w := by
  have h2 : (2 : ℤ) ^ w = 2 * 2 ^ (w - 1) := by rw [← pow_succ']; congr 1; omega
  have hp : (0 : ℤ) < 2 ^ (w - 1) := by positivity
  unfold cen
  push_cast
  have h3 := Int.emod_nonneg (r + 2 ^ (w - 1)) (show (2 : ℤ) ^ w ≠ 0 by positivity)
  have h4 := Int.emod_lt_of_pos (r + 2 ^ (w - 1)) (show (0 : ℤ) < 2 ^ w by positivity)
  rw [h2] at *
  generalize (r + 2 ^ (w - 1)) % (2 * 2 ^ (w - 1)) = x at *
  have : |x - 2 ^ (w - 1)| ≤ 2 ^ (w - 1) := abs_le.2 ⟨by linarith, by linarith⟩
  linarith

section
variable {m L U : ℕ} {u : ℕ → ℕ}

/-- size condition on the masks -/
structure Sz (P : Pt) (m L : ℕ) (u : ℕ → ℕ) (U : ℕ) : Prop where
  msk : Msk P.w L u U
  hm : m ≤ P.w
  hL : 16 * (L * 2 ^ m) ≤ 2 ^ P.w

lemma Sz.lt (S : Sz P m L u U) : L * 2 ^ m < 2 ^ P.w - 1 := by
  have := S.hL
  have h2 : 2 ^ 3 ≤ 2 ^ P.w := Nat.pow_le_pow_right (by norm_num) P.hw
  omega

lemma vl_abs (S : Sz P m L u U) (h : nok P.w m U r = true) : |vl P L U r| ≤ nv P.w U r := by
  have := dig_spec S.msk S.hm S.lt h
  refine (ev_abs P.h1 P.h2 P.h3 _).trans ?_
  exact_mod_cast this.2.2.1

lemma vl_eq (S : Sz P m L u U) (h : nok P.w m U r = true) {c : ℤ} (hr : Rp P D J M (r + c) v)
    (hM : 8 * M ≤ 2 ^ P.w) (hc : 2 * |c| ≤ 2 ^ P.w) : v = vl P L U r + c := by
  obtain ⟨p, h1, -, h3, rfl⟩ := hr
  obtain ⟨k1, -, -, k4⟩ := dig_spec S.msk S.hm S.lt h
  have hL := S.hL
  have hL' : 16 * ((L : ℤ) * 2 ^ m) ≤ 2 ^ P.w := by exact_mod_cast hL
  have hpos : (0 : ℤ) < 2 ^ P.w := by positivity
  have : p - (dig P.w L U r + monomial 0 c) = 0 := by
    refine eval_inj (B := 2 ^ P.w) (by rw [eval_sub, eval_add, h1, k1]; simp) ?_
    refine (l1_sub _ _).trans_lt ?_
    have h5 := l1_add (dig P.w L U r) (monomial 0 c)
    rw [l1_monomial] at h5
    linarith
  have h6 := sub_eq_zero.1 this
  rw [h6, ev_add, ev_monomial]
  simp [Chem.mon, vl]

lemma vl_eq0 (S : Sz P m L u U) (h : nok P.w m U r = true) (hr : Rp P D J M r v)
    (hM : 8 * M ≤ 2 ^ P.w) : v = vl P L U r := by
  have := vl_eq S h (c := 0) (by simpa using hr) hM (by simp)
  simpa using this

lemma Rp.abs_le (S : Sz P m L u U) (h : nok P.w m U r = true) (hr : Rp P D J M r v)
    (hM : 8 * M ≤ 2 ^ P.w) : |v| ≤ nv P.w U r := by
  rw [vl_eq0 S h hr hM]; exact vl_abs S h

lemma Rp.cen_le (S : Sz P m L u U) (h : nok P.w m U (r - cen P.w r) = true) (hr : Rp P D J M r v)
    (hM : 8 * M ≤ 2 ^ P.w) : |v - cen P.w r| ≤ nv P.w U (r - cen P.w r) := by
  have := vl_eq S h (c := cen P.w r) (by simpa using hr) hM (cen_abs _ (by have := P.hw; omega) _)
  rw [this, add_sub_cancel_right]; exact vl_abs S h

lemma Rp.of_nok (S : Sz P m L u U) (h : nok P.w m U r = true)
    (hu : ∀ i, u i ≠ 0 → i % P.a ≤ D ∧ i / P.a % P.b ≤ J) : Rp P D J (nv P.w U r) r (vl P L U r) := by
  obtain ⟨k1, k2, k3, -⟩ := dig_spec S.msk S.hm S.lt h
  exact ⟨_, k1, fun i hi => hu i (k2 i hi).2, k3, rfl⟩

lemma Rp.of_nok' (S : Sz P m L (fun i => if i % P.a ≤ D then 1 else 0) U) (h : nok P.w m U r = true)
    (hL : L ≤ P.a * (J + 1)) :
    Rp P D J (min (nv P.w U r) (2 * (L * 2 ^ m))) r (vl P L U r) := by
  obtain ⟨k1, k2, k3, k4⟩ := dig_spec S.msk S.hm S.lt h
  refine ⟨_, k1, fun i hi => ⟨?_, ?_⟩, le_min k3 k4, rfl⟩
  · by_contra hc; exact (k2 i hi).2 (if_neg hc)
  · refine (Nat.mod_le _ _).trans (Nat.lt_succ_iff.1 ?_)
    exact Nat.div_lt_of_lt_mul ((k2 i hi).1.trans_le hL)
end

/-! lists of Taylor coefficients -/

/-- oldest first Horner value and derivative -/
def ho (C : ℤ) : List ℤ → ℤ
  | [] => 0
  | x :: l => x + C * ho C l
def dh (C : ℤ) : List ℤ → ℤ
  | [] => 0
  | _ :: l => ho C l + C * dh C l
def sm : List ℤ → ℤ
  | [] => 0
  | x :: l => x + sm l

noncomputable def rho (t : ℝ) : List ℝ → ℝ
  | [] => 0
  | x :: l => x + t * rho t l
noncomputable def rdh (t : ℝ) : List ℝ → ℝ
  | [] => 0
  | _ :: l => rho t l + t * rdh t l

lemma rho_der : ∀ (l : List ℝ) (t : ℝ), HasDerivAt (fun t => rho t l) (rdh t l) t
  | [], t => hasDerivAt_const t 0
  | x :: l, t => by
    have := ((hasDerivAt_id t).mul (rho_der l t)).const_add x
    simpa [rho, rdh, one_mul] using this

lemma rho_zero (x : ℝ) (l : List ℝ) : rho 0 (x :: l) = x := by simp [rho]

lemma Rp.ho {l : List ℤ} {f : ℤ → ℝ} {n : ℤ → ℤ} (h : ∀ x ∈ l, Rp P D J (n x) x (f x)) (hD : D < P.a)
    (hJ : J < P.b) : Rp P D J (l.map n).sum (ho (2 ^ (P.w * (P.a * P.b))) l) (rho P.t (l.map f)) := by
  induction l with
  | nil => simpa [Chem.ho, rho] using (Rp.const P 0).mono (Nat.zero_le D) (Nat.zero_le J) (by simp)
  | cons x l ih =>
    have h1 := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have h2 := (Rp.time P).mul h1 (by omega) (by omega)
    rw [zero_add, zero_add, one_mul] at h2
    exact (h x List.mem_cons_self).add h2

lemma Rp.dh {l : List ℤ} {f : ℤ → ℝ} {n : ℤ → ℤ} (h : ∀ x ∈ l, Rp P D J (n x) x (f x)) (hD : D < P.a)
    (hJ : J < P.b) (hn : ∀ x ∈ l, 0 ≤ n x) :
    Rp P D J (l.length * (l.map n).sum) (dh (2 ^ (P.w * (P.a * P.b))) l) (rdh P.t (l.map f)) := by
  induction l with
  | nil => simpa [Chem.dh, rdh] using (Rp.const P 0).mono (Nat.zero_le D) (Nat.zero_le J) (by simp)
  | cons x l ih =>
    have h1 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) (fun y hy => hn y (List.mem_cons_of_mem _ hy))
    have h2 := (Rp.time P).mul h1 (by omega) (by omega)
    rw [zero_add, zero_add, one_mul] at h2
    have h3 := (Rp.ho (fun y hy => h y (List.mem_cons_of_mem _ hy)) hD hJ).add h2
    refine h3.mono le_rfl le_rfl ?_
    have := hn x List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    nlinarith [(Int.natCast_nonneg l.length : (0 : ℤ) ≤ l.length)]

lemma Rp.sm {l : List ℤ} {f : ℤ → ℝ} {n : ℤ → ℤ} (h : ∀ x ∈ l, Rp P D J (n x) x (f x)) :
    Rp P D J (l.map n).sum (sm l) (rho 1 (l.map f)) := by
  induction l with
  | nil => simpa [Chem.sm, rho] using (Rp.const P 0).mono (Nat.zero_le D) (Nat.zero_le J) (by simp)
  | cons x l ih =>
    have h1 := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    simpa [Chem.sm, rho] using (h x List.mem_cons_self).add h1
end Chem

namespace Chem
open Set

lemma exp_gro {m : ℕ} {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    1 ≤ Real.exp ((m / 64 : ℝ) * t) ∧ Real.exp ((m / 64 : ℝ) * t) ≤ (64 / 63 : ℝ) ^ m := by
  constructor
  · exact Real.one_le_exp (by positivity)
  · have h2 : Real.exp (1 / 64) ≤ 64 / 63 := by
      have := Real.add_one_le_exp (-(1 / 64 : ℝ))
      rw [Real.exp_neg] at this
      have h3 := Real.exp_pos (1 / 64)
      rw [le_inv_comm₀ (by norm_num) h3] at this
      refine this.trans (by norm_num)
    calc Real.exp ((m / 64 : ℝ) * t) ≤ Real.exp (m * (1 / 64)) := by
          apply Real.exp_le_exp.2
          have : (0 : ℝ) ≤ m / 64 := by positivity
          nlinarith
      _ = Real.exp (1 / 64) ^ m := by rw [Real.exp_nat_mul]
      _ ≤ _ := by gcongr

/-- core estimate: `D ≤ H·(G·A) + r`, with `64 hM max(0,A) + 64 r < m E K` -/
lemma core_est {H hM G A r m E K x : ℝ} (hH : 0 ≤ H) (hHM : H ≤ hM) (hG : 1 ≤ G) (hr : 0 ≤ r)
    (h : 64 * hM * max 0 A + 64 * r < m * E * K) (hx : K * x ≤ H * (G * A) + r) (hK : 0 < K) :
    x < m / 64 * (E * G) := by
  have h1 : H * (G * A) ≤ G * (hM * max 0 A) := by
    calc H * (G * A) = G * (H * A) := by ring
      _ ≤ G * (H * max 0 A) := by gcongr; exact le_max_right _ _
      _ ≤ G * (hM * max 0 A) := by gcongr
  have h2 : r ≤ G * r := le_mul_of_one_le_left hr hG
  have h3 : K * x < K * (m / 64 * (E * G)) := by
    have h4 : hM * max 0 A + r < m * E * K / 64 := by linarith
    calc K * x ≤ G * (hM * max 0 A + r) := by linarith
      _ < G * (m * E * K / 64) := by gcongr
      _ = _ := by ring
  exact lt_of_mul_lt_mul_left h3 hK.le

set_option maxHeartbeats 1600000 in
theorem step_real {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} (C : CF Φ) {v : Fin 3 → ℝ}
    (hv : ∀ i, 0 ≤ v i) {t0 Q Qh H hM : ℝ} (ht0 : 0 ≤ t0) (hQ : 0 < Q) (hQh : 0 < Qh) (hH : 0 ≤ H)
    (hHM : H ≤ hM) {X X' Y Y' Z Z' : ℝ → ℝ}
    (dX : ∀ t, HasDerivAt X (X' t) t) (dY : ∀ t, HasDerivAt Y (Y' t) t)
    (dZ : ∀ t, HasDerivAt Z (Z' t) t) {rx ry rz sD sX nX nY nZ E1 E2 E3 F1 F2 F3 : ℝ} {m : ℕ}
    (hrx : ∀ t ∈ Icc (0 : ℝ) 1, |4 * (Q * Qh) * X' t - H * (4 * (X t * X t) - 6 * (X t * Y t) + 2 * Q * Z t)| ≤ rx)
    (hry : ∀ t ∈ Icc (0 : ℝ) 1, |4 * (Q * Qh) * Y' t - H * (6 * (X t * Y t - Q * Y t))| ≤ ry)
    (hrz : ∀ t ∈ Icc (0 : ℝ) 1, |4 * (Q * Qh) * Z' t - H * (X t * X t - 2 * Q * Z t)| ≤ rz)
    (hsD : ∀ t ∈ Icc (0 : ℝ) 1, 8 * X t - 6 * Y t ≤ sD) (hsX : ∀ t ∈ Icc (0 : ℝ) 1, X t ≤ sX)
    (hnX : ∀ t ∈ Icc (0 : ℝ) 1, |X t| ≤ nX) (hnY : ∀ t ∈ Icc (0 : ℝ) 1, |Y t| ≤ nY)
    (hnZ : ∀ t ∈ Icc (0 : ℝ) 1, |Z t| ≤ nZ)
    (i1 : |Q * Φ t0 v 0 - X 0| ≤ E1) (i2 : |Q * Φ t0 v 1 - Y 0| ≤ E2) (i3 : |Q * Φ t0 v 2 - Z 0| ≤ E3)
    (g1 : E1 * (64 / 63) ^ m ≤ F1) (g2 : E2 * (64 / 63) ^ m ≤ F2) (g3 : E3 * (64 / 63) ^ m ≤ F3)
    (q1 : 64 * hM * max 0 ((sD + 4 * F1 + 6 * F2) * E1 + 6 * nX * E2 + 2 * Q * E3) + 64 * rx
      < m * E1 * (4 * (Q * Qh)))
    (q2 : 64 * hM * max 0 (6 * ((sX - Q + F1) * E2 + nY * E1)) + 64 * ry < m * E2 * (4 * (Q * Qh)))
    (q3 : 64 * hM * max 0 ((2 * nX + F1) * E1 - 2 * Q * E3) + 64 * rz < m * E3 * (4 * (Q * Qh)))
    (b1 : nX + F1 ≤ 64 * Q) (b2 : nY + F2 ≤ 64 * Q) (b3 : nZ + F3 ≤ 64 * Q) :
    ∀ t ∈ Icc (0 : ℝ) 1, |Q * Φ (t0 + t * (H / Qh)) v 0 - X t| ≤ F1 ∧
      |Q * Φ (t0 + t * (H / Qh)) v 1 - Y t| ≤ F2 ∧ |Q * Φ (t0 + t * (H / Qh)) v 2 - Z t| ≤ F3 ∧
      Φ (t0 + t * (H / Qh)) v ∈ Box := by
  have hE1 : 0 ≤ E1 := (abs_nonneg _).trans i1
  have hE2 : 0 ≤ E2 := (abs_nonneg _).trans i2
  have hE3 : 0 ≤ E3 := (abs_nonneg _).trans i3
  have hK : 0 < 4 * (Q * Qh) := by positivity
  let e : Fin 3 → ℝ → ℝ := ![fun t => Q * Φ (t0 + t * (H / Qh)) v 0 - X t,
    fun t => Q * Φ (t0 + t * (H / Qh)) v 1 - Y t, fun t => Q * Φ (t0 + t * (H / Qh)) v 2 - Z t]
  let e' : Fin 3 → ℝ → ℝ := ![fun t => Q * (H / Qh * cfld (Φ (t0 + t * (H / Qh)) v) 0) - X' t,
    fun t => Q * (H / Qh * cfld (Φ (t0 + t * (H / Qh)) v) 1) - Y' t,
    fun t => Q * (H / Qh * cfld (Φ (t0 + t * (H / Qh)) v) 2) - Z' t]
  let E : Fin 3 → ℝ := ![E1, E2, E3]
  have hu : ∀ i t, HasDerivAt (fun t => Q * Φ (t0 + t * (H / Qh)) v i)
      (Q * (H / Qh * cfld (Φ (t0 + t * (H / Qh)) v) i)) t := by
    intro i t
    have h1 : HasDerivAt (fun t : ℝ => t0 + t * (H / Qh)) (H / Qh) t := by
      simpa using ((hasDerivAt_id t).mul_const (H / Qh)).const_add t0
    have h2 := (C.comp v (t0 + t * (H / Qh)) i).comp t h1
    refine (h2.const_mul Q).congr_deriv ?_
    ring
  have hF : ∀ {E F : ℝ} {t x : ℝ}, 0 ≤ E → E * (64 / 63) ^ m ≤ F → t ∈ Icc (0 : ℝ) 1 →
      |x| ≤ E * Real.exp ((m / 64 : ℝ) * t) → |x| ≤ F := by
    intro E F t x hE hEF ht hx
    exact hx.trans ((mul_le_mul_of_nonneg_left (exp_gro ht.1 ht.2).2 hE).trans hEF)
  have hbox : ∀ t ∈ Icc (0 : ℝ) 1, |Q * Φ (t0 + t * (H / Qh)) v 0 - X t| ≤ F1 →
      |Q * Φ (t0 + t * (H / Qh)) v 1 - Y t| ≤ F2 → |Q * Φ (t0 + t * (H / Qh)) v 2 - Z t| ≤ F3 →
      Φ (t0 + t * (H / Qh)) v ∈ Box := by
    intro t ht h1 h2 h3
    have hp : 0 ≤ t0 + t * (H / Qh) := by have := ht.1; positivity
    have k1 := abs_le.1 (hnX t ht); have k2 := abs_le.1 (hnY t ht); have k3 := abs_le.1 (hnZ t ht)
    rw [abs_le] at h1 h2 h3
    refine mem_Box.2 fun i => ⟨C.nonneg hv i _ hp, ?_⟩
    refine le_of_mul_le_mul_left ?_ hQ
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
  have main := no_exit (e := e) (e' := e') (E := E) (lam := m / 64)
    (fun i t => by
      fin_cases i
      · exact (hu 0 t).sub (dX t)
      · exact (hu 1 t).sub (dY t)
      · exact (hu 2 t).sub (dZ t))
    (fun i => by
      fin_cases i
      · simpa [e, E] using i1
      · simpa [e, E] using i2
      · simpa [e, E] using i3) ?_
  · intro t ht
    have h1 := hF hE1 g1 ht (main t ht 0)
    have h2 := hF hE2 g2 ht (main t ht 1)
    have h3 := hF hE3 g3 ht (main t ht 2)
    exact ⟨h1, h2, h3, hbox t ht h1 h2 h3⟩
  · intro t ht' hin
    have ht : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht'
    have j1 := hin 0
    have j2 := hin 1
    have j3 := hin 2
    have f1 := hF hE1 g1 ht j1
    have f2 := hF hE2 g2 ht j2
    have f3 := hF hE3 g3 ht j3
    have hB := hbox t ht f1 f2 f3
    have hG := (exp_gro (m := m) ht.1 ht.2).1
    have r1 := hrx t ht; have r2 := hry t ht; have r3 := hrz t ht
    have s1 := hsD t ht; have s2 := hsX t ht
    have n1 := hnX t ht; have n2 := hnY t ht
    have nX0 := (abs_nonneg _).trans n1
    have nY0 := (abs_nonneg _).trans n2
    have rx0 := (abs_nonneg _).trans r1
    have ry0 := (abs_nonneg _).trans r2
    have rz0 := (abs_nonneg _).trans r3
    have hc := cfld_eq hB
    have hF1 : 0 ≤ F1 := (abs_nonneg _).trans f1
    have hF2 : 0 ≤ F2 := (abs_nonneg _).trans f2
    simp only [e, E, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at j1 j2 j3 f1 f2 f3
    have hG0 : 0 < Real.exp ((m / 64 : ℝ) * t) := Real.exp_pos _
    intro i
    fin_cases i
    · simp only [e, e', E, Fin.zero_eta, Matrix.cons_val_zero, hc, pf3]
      generalize Real.exp ((m / 64 : ℝ) * t) = G at *
      generalize Φ (t0 + t * (H / Qh)) v 0 = a at *
      generalize Φ (t0 + t * (H / Qh)) v 1 = b at *
      generalize Φ (t0 + t * (H / Qh)) v 2 = c at *
      generalize X' t = x' at *
      generalize X t = x at *
      generalize Y t = y at *
      generalize Z t = z at *
      have key : 4 * (Q * Qh) * (Q * (H / Qh * (a ^ 2 - 3 / 2 * (a * b) + 1 / 2 * c)) - x') =
          H * ((Q * a - x) * (8 * x - 6 * y + 4 * (Q * a - x) - 6 * (Q * b - y)) - 6 * (x * (Q * b - y))
            + 2 * Q * (Q * c - z)) - (4 * (Q * Qh) * x' - H * (4 * (x * x) - 6 * (x * y) + 2 * Q * z)) := by
        field_simp; ring
      have p1 : |x * (Q * b - y)| ≤ nX * (E2 * G) := by rw [abs_mul]; gcongr
      have p2 := abs_le.1 p1
      have p3 := abs_le.1 f1; have p4 := abs_le.1 f2
      have p5 := abs_le.1 r1; have p6 := abs_le.1 j3
      have p7 : (0 : ℝ) ≤ E1 * G := by positivity
      constructor
      · intro he
        refine core_est hH hHM hG rx0 q1 ?_ hK
        rw [key]
        have : (Q * a - x) * (8 * x - 6 * y + 4 * (Q * a - x) - 6 * (Q * b - y)) - 6 * (x * (Q * b - y))
            + 2 * Q * (Q * c - z) ≤ G * ((sD + 4 * F1 + 6 * F2) * E1 + 6 * nX * E2 + 2 * Q * E3) := by
          have w1 : (Q * a - x) * (8 * x - 6 * y + 4 * (Q * a - x) - 6 * (Q * b - y)) ≤
              E1 * G * (sD + 4 * F1 + 6 * F2) := by
            rw [he]; refine mul_le_mul_of_nonneg_left ?_ p7; rw [← he]; linarith
          have w2 := mul_le_mul_of_nonneg_left p6.2 hQ.le
          linarith
        linarith [mul_le_mul_of_nonneg_left this hH]
      · intro he
        refine core_est hH hHM hG rx0 q1 ?_ hK
        rw [mul_neg, key]
        have : -((Q * a - x) * (8 * x - 6 * y + 4 * (Q * a - x) - 6 * (Q * b - y)) - 6 * (x * (Q * b - y))
            + 2 * Q * (Q * c - z)) ≤ G * ((sD + 4 * F1 + 6 * F2) * E1 + 6 * nX * E2 + 2 * Q * E3) := by
          have w1 : -(Q * a - x) * (8 * x - 6 * y + 4 * (Q * a - x) - 6 * (Q * b - y)) ≤
              E1 * G * (sD + 4 * F1 + 6 * F2) := by
            rw [he]; refine mul_le_mul_of_nonneg_left ?_ p7; linarith
          have w2 := mul_le_mul_of_nonneg_left p6.1 hQ.le
          linarith
        linarith [mul_le_mul_of_nonneg_left this hH]
    · simp only [e, e', E, Fin.mk_one, Matrix.cons_val, hc, pf3]
      generalize Real.exp ((m / 64 : ℝ) * t) = G at *
      generalize Φ (t0 + t * (H / Qh)) v 0 = a at *
      generalize Φ (t0 + t * (H / Qh)) v 1 = b at *
      generalize Φ (t0 + t * (H / Qh)) v 2 = c at *
      generalize Y' t = y' at *
      generalize X t = x at *
      generalize Y t = y at *
      generalize Z t = z at *
      have key : 4 * (Q * Qh) * (Q * (H / Qh * (3 / 2 * (a * b - b))) - y') =
          H * (6 * ((Q * b - y) * (x - Q + (Q * a - x)) + y * (Q * a - x)))
            - (4 * (Q * Qh) * y' - H * (6 * (x * y - Q * y))) := by
        field_simp; ring
      have p1 : |y * (Q * a - x)| ≤ nY * (E1 * G) := by rw [abs_mul]; gcongr
      have p2 := abs_le.1 p1
      have p3 := abs_le.1 f1; have p4 := abs_le.1 f2
      have p5 := abs_le.1 r2
      have p7 : (0 : ℝ) ≤ E2 * G := by positivity
      constructor
      · intro he
        refine core_est hH hHM hG ry0 q2 ?_ hK
        rw [key]
        have : (6 * ((Q * b - y) * (x - Q + (Q * a - x)) + y * (Q * a - x))) ≤
            G * (6 * ((sX - Q + F1) * E2 + nY * E1)) := by
          have w1 : (Q * b - y) * (x - Q + (Q * a - x)) ≤ E2 * G * (sX - Q + F1) := by
            rw [he]; refine mul_le_mul_of_nonneg_left ?_ p7; linarith
          linarith
        linarith [mul_le_mul_of_nonneg_left this hH]
      · intro he
        refine core_est hH hHM hG ry0 q2 ?_ hK
        rw [mul_neg, key]
        have : -(6 * ((Q * b - y) * (x - Q + (Q * a - x)) + y * (Q * a - x))) ≤
            G * (6 * ((sX - Q + F1) * E2 + nY * E1)) := by
          have w1 : -(Q * b - y) * (x - Q + (Q * a - x)) ≤ E2 * G * (sX - Q + F1) := by
            rw [he]; refine mul_le_mul_of_nonneg_left ?_ p7; linarith
          linarith
        linarith [mul_le_mul_of_nonneg_left this hH]
    · simp only [e, e', E, Fin.reduceFinMk, Matrix.cons_val, hc, pf3]
      generalize Real.exp ((m / 64 : ℝ) * t) = G at *
      generalize Φ (t0 + t * (H / Qh)) v 0 = a at *
      generalize Φ (t0 + t * (H / Qh)) v 1 = b at *
      generalize Φ (t0 + t * (H / Qh)) v 2 = c at *
      generalize Z' t = z' at *
      generalize X t = x at *
      generalize Y t = y at *
      generalize Z t = z at *
      have key : 4 * (Q * Qh) * (Q * (H / Qh * (1 / 4 * a ^ 2 - 1 / 2 * c)) - z') =
          H * ((Q * a - x) * (2 * x + (Q * a - x)) - 2 * Q * (Q * c - z))
            - (4 * (Q * Qh) * z' - H * (x * x - 2 * Q * z)) := by
        field_simp; ring
      have p0 : |2 * x + (Q * a - x)| ≤ 2 * nX + F1 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_two]; linarith
      have p1 : |(Q * a - x) * (2 * x + (Q * a - x))| ≤ (E1 * G) * (2 * nX + F1) := by
        rw [abs_mul]; gcongr
      have p2 := abs_le.1 p1
      have p5 := abs_le.1 r3
      constructor
      · intro he
        refine core_est hH hHM hG rz0 q3 ?_ hK
        rw [key]
        have : ((Q * a - x) * (2 * x + (Q * a - x)) - 2 * Q * (Q * c - z)) ≤
            G * ((2 * nX + F1) * E1 - 2 * Q * E3) := by
          rw [he]; linarith
        linarith [mul_le_mul_of_nonneg_left this hH]
      · intro he
        refine core_est hH hHM hG rz0 q3 ?_ hK
        rw [mul_neg, key]
        have : -((Q * a - x) * (2 * x + (Q * a - x)) - 2 * Q * (Q * c - z)) ≤
            G * ((2 * nX + F1) * E1 - 2 * Q * E3) := by
          have : 2 * Q * (Q * c - z) = -(2 * Q * (E3 * G)) := by rw [← he]; ring
          linarith
        linarith [mul_le_mul_of_nonneg_left this hH]
end Chem

namespace Chem

/-- configuration: slot bits `w`, strides `a b`, digit bits `m`, precision `q`, time precision `h`,
number of Taylor terms `N`, allowed degrees `D J` (state) and `DH JH` (time steps). -/
structure Cfg where
  w : ℕ
  a : ℕ
  b : ℕ
  m : ℕ
  q : ℕ
  h : ℕ
  N : ℕ
  D : ℕ
  J : ℕ
  DH : ℕ
  JH : ℕ

def cfgOk (c : Cfg) : Bool :=
  decide (2 * c.D + c.DH < c.a) && decide (2 * c.J + c.JH < c.b) && decide (1 < c.a) &&
  decide (1 < c.b) && decide (2 < c.w) && decide (c.m ≤ c.w) &&
  decide (16 * (c.a * c.b * (2 * c.N + 1) * 2 ^ c.m) ≤ 2 ^ c.w)

def Cfg.V (c : Cfg) : ℕ := allow c.w c.a c.D (c.J + 1)
def Cfg.VH (c : Cfg) : ℕ := allow c.w c.a c.DH (c.JH + 1)
def Cfg.UU (c : Cfg) : ℕ := ones c.w (c.a * c.b * (2 * c.N + 1))

def rnd (w U V k : ℕ) (c : ℤ) : ℤ :=
  (((c + (U * 2 ^ (w - 1) : ℕ)).toNat >>> k &&& (V * (2 ^ (w - k) - 1)) : ℕ) : ℤ) - (V * 2 ^ (w - 1 - k) : ℕ)

def conv : List ℤ → List ℤ → ℤ
  | [], _ => 0
  | _ :: _, [] => 0
  | x :: xs, y :: ys => x * y + conv xs ys

/-- Taylor coefficients (a guess): lists newest first -/
def gen (w q h U V : ℕ) (H : ℤ) : ℕ → ℕ → List ℤ → List ℤ → List ℤ → List ℤ × List ℤ × List ℤ
  | 0, _, xs, ys, zs => (xs, ys, zs)
  | n + 1, i, xs, ys, zs =>
    let rx := xs.reverse
    let cx := rnd w U V q (conv xs rx)
    let cy := rnd w U V q (conv ys rx)
    let y := ys.headD 0
    let z := zs.headD 0
    let hi := H * ((2 ^ q / (4 * (i + 1)) : ℕ) : ℤ)
    gen w q h U V H n (i + 1) (rnd w U V (q + h) ((4 * cx - 6 * cy + 2 * z) * hi) :: xs)
      (rnd w U V (q + h) ((6 * (cy - y)) * hi) :: ys) (rnd w U V (q + h) ((cx - 2 * z) * hi) :: zs)

structure SD where
  H : ℤ
  wy : ℕ
  wz : ℕ
  m : ℕ

structure St where
  x : ℤ
  y : ℤ
  z : ℤ
  e1 : ℕ
  e2 : ℕ
  e3 : ℕ

def allOk (w m V : ℕ) (l : List ℤ) : Bool := l.all fun x => nok w m V x
def allNv (w V : ℕ) (l : List ℤ) : ℤ := (l.map fun x => (nv w V x : ℤ)).sum

def eps (c : Cfg) (r : ℕ) : ℕ := r / (4 * 2 ^ c.q * 2 ^ c.h) + 1

def bB (c : Cfg) (s : St) (d : SD) (rx ry rz : ℕ) : ℕ :=
  max (s.e1 / 1024 + 1) (max (s.e2 / d.wy + 1) (s.e3 / d.wz + 1)) +
    64 * max (eps c rx / 1024 + 1) (max (eps c ry / d.wy + 1) (eps c rz / d.wz + 1))

def gro (m E : ℕ) : ℕ := E * 64 ^ m / 63 ^ m + 1

/-- the inequalities which trap the error -/
def ineqs (Q Qh : ℕ) (s : St) (m E1 E2 E3 F1 F2 F3 rx ry rz : ℕ) (sD sX : ℤ) (nX nY nZ hM : ℕ) : Bool :=
  decide (s.e1 ≤ E1) && decide (s.e2 ≤ E2) && decide (s.e3 ≤ E3) &&
  decide (64 * (hM : ℤ) * max 0 ((sD + 4 * F1 + 6 * F2) * E1 + 6 * nX * E2 + 2 * Q * E3)
    + 64 * rx < m * E1 * (4 * (Q * Qh))) &&
  decide (64 * (hM : ℤ) * max 0 (6 * ((sX - Q + F1) * E2 + nY * E1))
    + 64 * ry < m * E2 * (4 * (Q * Qh))) &&
  decide (64 * (hM : ℤ) * max 0 ((2 * (nX : ℤ) + F1) * E1 - 2 * Q * E3)
    + 64 * rz < m * E3 * (4 * (Q * Qh))) &&
  decide (nX + F1 ≤ 64 * Q) && decide (nY + F2 ≤ 64 * Q) && decide (nZ + F3 ≤ 64 * Q)

def okx (w m U : ℕ) (r : ℤ) : Bool := nok w m U (r - cen w r)
def upx (w U : ℕ) (r : ℤ) : ℤ := cen w r + nv w U (r - cen w r)

/-- conditions of one step, for given Taylor coefficients (oldest first) -/
def stepOk (c : Cfg) (s : St) (d : SD) (xs ys zs : List ℤ) : Bool × St :=
  let w := c.w
  let m := c.m
  let V := c.V
  let VH := c.VH
  let UU := c.UU
  let C : ℤ := 2 ^ (w * (c.a * c.b))
  let Q : ℤ := 2 ^ c.q
  let K : ℤ := 4 * (Q * 2 ^ c.h)
  let X := ho C xs
  let Y := ho C ys
  let Z := ho C zs
  let XX := X * X
  let XY := X * Y
  let Rx := K * dh C xs - d.H * (4 * XX - 6 * XY + 2 * Q * Z)
  let Ry := K * dh C ys - d.H * (6 * (XY - Q * Y))
  let Rz := K * dh C zs - d.H * (XX - 2 * Q * Z)
  let Dg := 8 * X - 6 * Y
  let rx := nv w UU Rx
  let ry := nv w UU Ry
  let rz := nv w UU Rz
  let nX := nv w UU X
  let hM := nv w VH d.H
  let M : ℤ := allNv w V xs + allNv w V ys + allNv w V zs
  let L : ℤ := xs.length + ys.length + zs.length
  let B := bB c s d rx ry rz
  let E1 := 1024 * B
  let E2 := d.wy * B
  let E3 := d.wz * B
  let F1 := gro d.m E1
  let F2 := gro d.m E2
  let F3 := gro d.m E3
  let s' : St := ⟨sm xs, sm ys, sm zs, F1, F2, F3⟩
  (allOk w m V xs && allOk w m V ys && allOk w m V zs && nok w m VH d.H &&
    nok w m UU Rx && nok w m UU Ry && nok w m UU Rz && okx w m UU Dg && okx w m UU X &&
    nok w m UU X && nok w m UU Y && nok w m UU Z && okx w m VH d.H &&
    decide ((nv w VH (d.H - cen w d.H) : ℤ) + 2 ^ 20 ≤ cen w d.H) &&
    decide (8 * (K * (L * M) + hM * (10 * (M * M) + 8 * (Q * M)) + 14 * M) ≤ 2 ^ w) &&
    nok w m V s'.x && nok w m V s'.y && nok w m V s'.z &&
    ineqs (2 ^ c.q) (2 ^ c.h) s d.m E1 E2 E3 F1 F2 F3 rx ry rz (upx w UU Dg) (upx w UU X)
      nX (nv w UU Y) (nv w UU Z) hM, s')

/-- one verified time step -/
def step (c : Cfg) (s : St) (d : SD) : Bool × St :=
  let g := gen c.w c.q c.h (ones c.w (c.a * c.b)) c.V d.H c.N 0 [s.x] [s.y] [s.z]
  stepOk c s d (s.x :: g.1.reverse.tail) (s.y :: g.2.1.reverse.tail) (s.z :: g.2.2.reverse.tail)

/-- pack a list of digits -/
def pk (w : ℕ) : List ℤ → ℤ
  | [] => 0
  | x :: l => x + (2 ^ w : ℕ) * pk w l
def pk2 (w a : ℕ) : List (List ℤ) → ℤ
  | [] => 0
  | x :: l => pk w x + (2 ^ (w * a) : ℕ) * pk2 w a l

def St.beq (s s' : St) : Bool :=
  s.x == s'.x && s.y == s'.y && s.z == s'.z && s.e1 == s'.e1 && s.e2 == s'.e2 && s.e3 == s'.e3

/-- `runs c l s s'`: all steps in `l` are valid and lead from `s` to `s'` -/
def runs (c : Cfg) : List SD → St → St → Bool
  | [], s, s' => s.beq s'
  | d :: l, s, s' =>
    let r := step c s d
    r.1 && runs c l r.2 s'
end Chem

namespace Chem
open Set

lemma ev_t0 {a b : ℕ} {s1 s2 t : ℝ} {p : Polynomial ℤ} (h : ∀ i ∈ p.support, i < a * b) :
    ev a b s1 s2 t p = ev a b s1 s2 0 p := by
  refine Finset.sum_congr rfl fun i hi => ?_
  have : i / a / b = 0 := by
    rw [Nat.div_div_eq_div_mul]; exact Nat.div_eq_of_lt (h i hi)
  simp [mon, this]

/-- the square of parameters -/
def Sq (s : ℝ × ℝ) : Prop := |s.1| ≤ 1 ∧ |s.2| ≤ 1

noncomputable def Cfg.val (c : Cfg) (s : ℝ × ℝ) (r : ℤ) : ℝ :=
  ev c.a c.b s.1 s.2 0 (dig c.w (c.a * (c.J + 1)) c.V r)
noncomputable def Cfg.vH (c : Cfg) (s : ℝ × ℝ) (r : ℤ) : ℝ :=
  ev c.a c.b s.1 s.2 0 (dig c.w (c.a * (c.JH + 1)) c.VH r)

lemma Cfg.val_cont (c : Cfg) (r : ℤ) : Continuous fun s => c.val s r := ev_cont _
lemma Cfg.vH_cont (c : Cfg) (r : ℤ) : Continuous fun s => c.vH s r := ev_cont _

structure CfgOk (c : Cfg) : Prop where
  D : 2 * c.D + c.DH < c.a
  J : 2 * c.J + c.JH < c.b
  a : 1 < c.a
  b : 1 < c.b
  w : 2 < c.w
  m : c.m ≤ c.w
  L : 16 * (c.a * c.b * (2 * c.N + 1) * 2 ^ c.m) ≤ 2 ^ c.w

lemma cfgOk_spec {c : Cfg} (h : cfgOk c = true) : CfgOk c := by
  simp only [cfgOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

variable {c : Cfg} {s : ℝ × ℝ}

def Cfg.pt (c : Cfg) (hc : CfgOk c) (s : ℝ × ℝ) (hs : Sq s) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : Pt :=
  ⟨c.w, c.a, c.b, s.1, s.2, t, hc.a, hc.b, hc.w, hs.1, hs.2, abs_le.2 ⟨by linarith [ht.1], ht.2⟩⟩

section
variable (hc : CfgOk c) (hs : Sq s) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
include hc

lemma Cfg.szV : Sz (c.pt hc s hs t ht) c.m (c.a * (c.J + 1)) (fun i => if i % c.a ≤ c.D then 1 else 0) c.V := by
  have := hc.D; have h2 := hc.J; have h3 := hc.w
  have h4 : 0 < c.w := by omega
  have h5 : c.D < c.a := by omega
  refine ⟨msk_allow h4 h5 _, hc.m, le_trans ?_ hc.L⟩
  have h6 : c.a * (c.J + 1) ≤ c.a * c.b := Nat.mul_le_mul_left _ (by omega)
  have h7 : c.a * c.b * 1 ≤ c.a * c.b * (2 * c.N + 1) := Nat.mul_le_mul_left _ (by omega)
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))

lemma Cfg.szH : Sz (c.pt hc s hs t ht) c.m (c.a * (c.JH + 1)) (fun i => if i % c.a ≤ c.DH then 1 else 0) c.VH := by
  have := hc.D; have h2 := hc.J; have h3 := hc.w
  have h4 : 0 < c.w := by omega
  have h5 : c.DH < c.a := by omega
  refine ⟨msk_allow h4 h5 _, hc.m, le_trans ?_ hc.L⟩
  have h6 : c.a * (c.JH + 1) ≤ c.a * c.b := Nat.mul_le_mul_left _ (by omega)
  have h7 : c.a * c.b * 1 ≤ c.a * c.b * (2 * c.N + 1) := Nat.mul_le_mul_left _ (by omega)
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))

lemma Cfg.szU : Sz (c.pt hc s hs t ht) c.m (c.a * c.b * (2 * c.N + 1)) (fun _ => 1) c.UU := by
  have h3 := hc.w
  have h4 : 0 < c.w := by omega
  exact ⟨msk_ones h4 _, hc.m, hc.L⟩

lemma Cfg.rpV {r : ℤ} (h : nok c.w c.m c.V r = true) :
    Rp (c.pt hc s hs t ht) c.D c.J (nv c.w c.V r) r (c.val s r) ∧ (8 : ℤ) * (2 * (↑(c.a * (c.J + 1)) * 2 ^ c.m)) ≤ 2 ^ c.w ∧
      Rp (c.pt hc s hs t ht) c.D c.J (2 * (↑(c.a * (c.J + 1)) * 2 ^ c.m)) r (c.val s r) := by
  have h1 := Rp.of_nok' (J := c.J) (Cfg.szV hc hs ht) h le_rfl
  have h2 := dig_spec (Cfg.szV hc hs ht).msk (Cfg.szV hc hs ht).hm (Cfg.szV hc hs ht).lt h
  have h3 : vl (c.pt hc s hs t ht) (c.a * (c.J + 1)) c.V r = c.val s r := by
    refine ev_t0 fun i hi => (h2.2.1 i hi).1.trans_le ?_
    have := hc.J
    exact Nat.mul_le_mul_left _ (by show c.J + 1 ≤ c.b; omega)
  rw [h3] at h1
  refine ⟨h1.mono le_rfl le_rfl (min_le_left _ _), ?_, h1.mono le_rfl le_rfl (min_le_right _ _)⟩
  have h4 := (Cfg.szV hc hs ht).hL
  have h5 : (16 : ℤ) * (↑(c.a * (c.J + 1)) * 2 ^ c.m) ≤ 2 ^ c.w := by exact_mod_cast h4
  linarith

lemma Cfg.rpH {r : ℤ} (h : nok c.w c.m c.VH r = true) :
    Rp (c.pt hc s hs t ht) c.DH c.JH (nv c.w c.VH r) r (c.vH s r) ∧ (8 : ℤ) * (2 * (↑(c.a * (c.JH + 1)) * 2 ^ c.m)) ≤ 2 ^ c.w ∧
      Rp (c.pt hc s hs t ht) c.DH c.JH (2 * (↑(c.a * (c.JH + 1)) * 2 ^ c.m)) r (c.vH s r) := by
  have h1 := Rp.of_nok' (J := c.JH) (Cfg.szH hc hs ht) h le_rfl
  have h2 := dig_spec (Cfg.szH hc hs ht).msk (Cfg.szH hc hs ht).hm (Cfg.szH hc hs ht).lt h
  have h3 : vl (c.pt hc s hs t ht) (c.a * (c.JH + 1)) c.VH r = c.vH s r := by
    refine ev_t0 fun i hi => (h2.2.1 i hi).1.trans_le ?_
    have := hc.J
    exact Nat.mul_le_mul_left _ (by show c.JH + 1 ≤ c.b; omega)
  rw [h3] at h1
  refine ⟨h1.mono le_rfl le_rfl (min_le_left _ _), ?_, h1.mono le_rfl le_rfl (min_le_right _ _)⟩
  have h4 := (Cfg.szH hc hs ht).hL
  have h5 : (16 : ℤ) * (↑(c.a * (c.JH + 1)) * 2 ^ c.m) ≤ 2 ^ c.w := by exact_mod_cast h4
  linarith
end

/-- the state encloses the orbit at time `t0` -/
structure Enc (c : Cfg) (Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (v : Fin 3 → ℝ) (s : ℝ × ℝ) (S : St)
    (t0 : ℝ) : Prop where
  x : |2 ^ c.q * Φ t0 v 0 - c.val s S.x| ≤ S.e1
  y : |2 ^ c.q * Φ t0 v 1 - c.val s S.y| ≤ S.e2
  z : |2 ^ c.q * Φ t0 v 2 - c.val s S.z| ≤ S.e3

lemma gro_ge (m E : ℕ) : (E : ℝ) * (64 / 63) ^ m ≤ (gro m E : ℕ) := by
  unfold gro
  have h1 := Nat.lt_div_mul_add (a := E * 64 ^ m) (b := 63 ^ m) (by positivity)
  have h2 : (E : ℝ) * 64 ^ m ≤ ((E * 64 ^ m / 63 ^ m : ℕ) : ℝ) * 63 ^ m + 63 ^ m := by
    exact_mod_cast h1.le
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  push_cast
  linarith

lemma sum_nv_nonneg (w V : ℕ) (l : List ℤ) : 0 ≤ allNv w V l := by
  unfold allNv
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
  positivity

lemma ineqs_cast {q h : ℕ} {S : St} {m E1 E2 E3 F1 F2 F3 rx ry rz : ℕ} {sD sX : ℤ} {nX nY nZ hM : ℕ}
    (hin : ineqs (2 ^ q) (2 ^ h) S m E1 E2 E3 F1 F2 F3 rx ry rz sD sX nX nY nZ hM = true) :
    ((S.e1 : ℝ) ≤ E1 ∧ (S.e2 : ℝ) ≤ E2 ∧ (S.e3 : ℝ) ≤ E3) ∧
    (64 * (hM : ℝ) * max 0 (((sD : ℝ) + 4 * F1 + 6 * F2) * E1 + 6 * nX * E2 + 2 * 2 ^ q * E3)
      + 64 * rx < m * E1 * (4 * (2 ^ q * 2 ^ h))) ∧
    (64 * (hM : ℝ) * max 0 (6 * (((sX : ℝ) - 2 ^ q + F1) * E2 + nY * E1))
      + 64 * ry < m * E2 * (4 * (2 ^ q * 2 ^ h))) ∧
    (64 * (hM : ℝ) * max 0 ((2 * (nX : ℝ) + F1) * E1 - 2 * 2 ^ q * E3)
      + 64 * rz < m * E3 * (4 * (2 ^ q * 2 ^ h))) ∧
    (nX : ℝ) + F1 ≤ 64 * 2 ^ q ∧ (nY : ℝ) + F2 ≤ 64 * 2 ^ q ∧ (nZ : ℝ) + F3 ≤ 64 * 2 ^ q := by
  simp only [ineqs, Bool.and_eq_true, decide_eq_true_eq] at hin
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨i1, i2⟩, i3⟩, q1⟩, q2⟩, q3⟩, b1⟩, b2⟩, b3⟩ := hin
  refine ⟨⟨by exact_mod_cast i1, by exact_mod_cast i2, by exact_mod_cast i3⟩, by exact_mod_cast q1,
    by exact_mod_cast q2, ?_, by exact_mod_cast b1, by exact_mod_cast b2,
    by exact_mod_cast b3⟩
  obtain ⟨A, hA⟩ : ∃ A : ℤ, A = (2 * nX + F1) * E1 - 2 * ((2 ^ q : ℕ) : ℤ) * E3 := ⟨_, rfl⟩
  rw [← hA] at q3
  have hA' : (A : ℝ) = (2 * (nX : ℝ) + F1) * E1 - 2 * 2 ^ q * E3 := by
    rw [hA, Int.cast_sub]; push_cast; ring
  rw [← hA']
  exact_mod_cast q3

set_option maxHeartbeats 1600000 in
theorem stepOk_sound (hc : CfgOk c) (hs : Sq s) {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} (C : CF Φ)
    {v : Fin 3 → ℝ} (hv : ∀ i, 0 ≤ v i) {S : St} {d : SD} {xs ys zs : List ℤ}
    (h : (stepOk c S d (S.x :: xs) (S.y :: ys) (S.z :: zs)).1 = true) {t0 : ℝ} (ht0 : 0 ≤ t0)
    (he : Enc c Φ v s S t0) :
    2 ^ 20 / 2 ^ c.h ≤ c.vH s d.H / 2 ^ c.h ∧
    (∀ σ ∈ Icc 0 (c.vH s d.H / 2 ^ c.h), Φ (t0 + σ) v ∈ Box) ∧
    Enc c Φ v s (stepOk c S d (S.x :: xs) (S.y :: ys) (S.z :: zs)).2 (t0 + c.vH s d.H / 2 ^ c.h) := by
  unfold stepOk at h ⊢
  generalize hxs : S.x :: xs = lx at *
  generalize hys : S.y :: ys = ly at *
  generalize hzs : S.z :: zs = lz at *
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ax, ay⟩, az⟩, aH⟩, aRx⟩, aRy⟩, aRz⟩, aDg⟩, aXu⟩, aX⟩, aY⟩, aZ⟩, aHu⟩, hlow⟩,
    hbig⟩, nx⟩, ny⟩, nz⟩, hin⟩ := h
  simp only [allOk, List.all_eq_true] at ax ay az
  have hw0 : 0 < c.w := by have := hc.w; omega
  have hDa := hc.D
  have hJb := hc.J
  -- abbreviations
  set M : ℤ := allNv c.w c.V lx + allNv c.w c.V ly + allNv c.w c.V lz with hM
  set L : ℤ := lx.length + ly.length + lz.length with hL
  have mx := sum_nv_nonneg c.w c.V lx
  have my := sum_nv_nonneg c.w c.V ly
  have mz := sum_nv_nonneg c.w c.V lz
  have M0 : 0 ≤ M := by positivity
  have hQ1 : (1 : ℤ) ≤ 2 ^ c.q := one_le_pow₀ (by norm_num)
  have hQh1 : (1 : ℤ) ≤ 2 ^ c.h := one_le_pow₀ (by norm_num)
  have hK0 : (0 : ℤ) ≤ 4 * (2 ^ c.q * 2 ^ c.h) := by positivity
  have L0 : 0 ≤ L := by positivity
  have hMnn : (0 : ℤ) ≤ nv c.w c.VH d.H := by positivity
  have t1 : (0 : ℤ) ≤ 4 * (2 ^ c.q * 2 ^ c.h) * (L * M) := by positivity
  have t2 : (0 : ℤ) ≤ nv c.w c.VH d.H * (10 * (M * M) + 8 * (2 ^ c.q * M)) := by positivity
  have hMM : 0 ≤ M * M := by positivity
  have hQM : 0 ≤ 2 ^ c.q * M := by positivity
  -- representations
  have rX : ∀ t (ht : t ∈ Icc (0 : ℝ) 1), Rp (c.pt hc s hs t ht) c.D c.J M (ho (2 ^ (c.w * (c.a * c.b))) lx)
      (rho t (lx.map (c.val s))) := fun t ht =>
    (Rp.ho (P := c.pt hc s hs t ht) (fun x hx => (Cfg.rpV hc hs ht (ax x hx)).1)
      (by show c.D < c.a; omega) (by show c.J < c.b; omega)).mono le_rfl le_rfl
      (by rw [hM]; unfold allNv at *; linarith)
  have rY : ∀ t (ht : t ∈ Icc (0 : ℝ) 1), Rp (c.pt hc s hs t ht) c.D c.J M (ho (2 ^ (c.w * (c.a * c.b))) ly)
      (rho t (ly.map (c.val s))) := fun t ht =>
    (Rp.ho (P := c.pt hc s hs t ht) (fun x hx => (Cfg.rpV hc hs ht (ay x hx)).1)
      (by show c.D < c.a; omega) (by show c.J < c.b; omega)).mono le_rfl le_rfl
      (by rw [hM]; unfold allNv at *; linarith)
  have rZ : ∀ t (ht : t ∈ Icc (0 : ℝ) 1), Rp (c.pt hc s hs t ht) c.D c.J M (ho (2 ^ (c.w * (c.a * c.b))) lz)
      (rho t (lz.map (c.val s))) := fun t ht =>
    (Rp.ho (P := c.pt hc s hs t ht) (fun x hx => (Cfg.rpV hc hs ht (az x hx)).1)
      (by show c.D < c.a; omega) (by show c.J < c.b; omega)).mono le_rfl le_rfl
      (by rw [hM]; unfold allNv at *; linarith)
  have dlem : ∀ l : List ℤ, (∀ x ∈ l, nok c.w c.m c.V x = true) → allNv c.w c.V l ≤ M →
      (l.length : ℤ) ≤ L → ∀ t (ht : t ∈ Icc (0 : ℝ) 1),
      Rp (c.pt hc s hs t ht) c.D c.J (L * M) (dh (2 ^ (c.w * (c.a * c.b))) l)
      (rdh t (l.map (c.val s))) := fun l hl h1 h2 t ht =>
    (Rp.dh (P := c.pt hc s hs t ht) (fun x hx => (Cfg.rpV hc hs ht (hl x hx)).1)
      (by show c.D < c.a; omega) (by show c.J < c.b; omega) (fun _ _ => by positivity)).mono le_rfl le_rfl
      (mul_le_mul h2 h1 (sum_nv_nonneg c.w c.V l) L0)
  have rdX := dlem lx ax (by linarith) (by rw [hL]; linarith [(Int.natCast_nonneg ly.length), (Int.natCast_nonneg lz.length)])
  have rdY := dlem ly ay (by linarith) (by rw [hL]; linarith [(Int.natCast_nonneg lx.length), (Int.natCast_nonneg lz.length)])
  have rdZ := dlem lz az (by linarith) (by rw [hL]; linarith [(Int.natCast_nonneg lx.length), (Int.natCast_nonneg ly.length)])
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the time step
  have hHabs : |c.vH s d.H| ≤ nv c.w c.VH d.H := by
    obtain ⟨-, h1, h2⟩ := Cfg.rpH hc hs h01 aH
    have h3 := h2.abs_le (Cfg.szH hc hs h01) aH h1
    exact h3
  have hHlow : (2 : ℝ) ^ 20 ≤ c.vH s d.H := by
    obtain ⟨-, h1, h2⟩ := Cfg.rpH hc hs h01 aH
    have h3 := abs_le.1 (h2.cen_le (Cfg.szH hc hs h01) aHu h1)
    have h4 : ((nv c.w c.VH (d.H - cen c.w d.H) : ℕ) : ℝ) + 2 ^ 20 ≤ cen c.w d.H := by exact_mod_cast hlow
    have h5 : -((nv c.w c.VH (d.H - cen c.w d.H) : ℕ) : ℝ) ≤ c.vH s d.H - cen c.w d.H := h3.1
    linarith
  have hMw : 8 * M ≤ 2 ^ c.w := by linarith
  have U := fun t ht => Cfg.szU (t := t) hc hs ht
  -- residuals
  have ab : ∀ {D J : ℕ} {M' r : ℤ} {v : ℝ} (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1),
      Rp (c.pt hc s hs t ht) D J M' r v → nok c.w c.m c.UU r = true → 8 * M' ≤ 2 ^ c.w →
      |v| ≤ (nv c.w c.UU r : ℕ) := fun t ht h1 h2 h3 => by
    have h4 := h1.abs_le (Cfg.szU hc hs ht) h2 h3
    exact h4
  have rH := fun t ht => (Cfg.rpH (t := t) hc hs ht aH).1
  have rXX := fun t ht => (rX t ht).mul (rX t ht) (by show c.D + c.D < c.a; omega) (by show c.J + c.J < c.b; omega)
  have rXY := fun t ht => (rX t ht).mul (rY t ht) (by show c.D + c.D < c.a; omega) (by show c.J + c.J < c.b; omega)
  have md : ∀ {M' r : ℤ} {v : ℝ} {P : Pt}, Rp P c.D c.J M' r v → Rp P (c.D + c.D) (c.J + c.J) M' r v :=
    fun h => h.mono (by omega) (by omega) le_rfl
  have md2 : ∀ {M' r : ℤ} {v : ℝ} {P : Pt}, Rp P c.D c.J M' r v →
      Rp P (c.DH + (c.D + c.D)) (c.JH + (c.J + c.J)) M' r v :=
    fun h => h.mono (by omega) (by omega) le_rfl
  have a4 : |(4 : ℤ)| = 4 := rfl
  have a6 : |(6 : ℤ)| = 6 := rfl
  have a8 : |(8 : ℤ)| = 8 := rfl
  have aQ : |(2 : ℤ) ^ c.q| = 2 ^ c.q := abs_of_nonneg (by positivity)
  have a2Q : |2 * (2 : ℤ) ^ c.q| = 2 * 2 ^ c.q := abs_of_nonneg (by positivity)
  have aK : |4 * ((2 : ℤ) ^ c.q * 2 ^ c.h)| = 4 * (2 ^ c.q * 2 ^ c.h) := abs_of_nonneg hK0
  have hrx : ∀ t ∈ Icc (0 : ℝ) 1, |4 * ((2 : ℝ) ^ c.q * 2 ^ c.h) * rdh t (lx.map (c.val s)) - c.vH s d.H *
      (4 * (rho t (lx.map (c.val s)) * rho t (lx.map (c.val s))) - 6 * (rho t (lx.map (c.val s)) *
        rho t (ly.map (c.val s))) + 2 * 2 ^ c.q * rho t (lz.map (c.val s)))| ≤ (nv c.w c.UU
      (4 * (2 ^ c.q * 2 ^ c.h) * dh (2 ^ (c.w * (c.a * c.b))) lx - d.H * (4 * (ho (2 ^ (c.w * (c.a * c.b))) lx * ho (2 ^ (c.w * (c.a * c.b))) lx) -
        6 * (ho (2 ^ (c.w * (c.a * c.b))) lx * ho (2 ^ (c.w * (c.a * c.b))) ly) + 2 * 2 ^ c.q * ho (2 ^ (c.w * (c.a * c.b))) lz)) : ℕ) := by
    intro t ht
    have h1 := ((md2 ((rdX t ht).smul (4 * (2 ^ c.q * 2 ^ c.h)))).sub ((rH t ht).mul
      ((((rXX t ht).smul 4).sub ((rXY t ht).smul 6)).add (md ((rZ t ht).smul (2 * 2 ^ c.q))))
      (by show c.DH + (c.D + c.D) < c.a; omega) (by show c.JH + (c.J + c.J) < c.b; omega)))
    have h2 := ab t ht h1 aRx (by rw [a4, a6, a2Q, aK]; nlinarith)
    push_cast at h2
    exact h2
  have hry : ∀ t ∈ Icc (0 : ℝ) 1, |4 * ((2 : ℝ) ^ c.q * 2 ^ c.h) * rdh t (ly.map (c.val s)) - c.vH s d.H *
      (6 * (rho t (lx.map (c.val s)) * rho t (ly.map (c.val s)) - 2 ^ c.q * rho t (ly.map (c.val s))))| ≤ (nv c.w c.UU
      (4 * (2 ^ c.q * 2 ^ c.h) * dh (2 ^ (c.w * (c.a * c.b))) ly - d.H * (6 * (ho (2 ^ (c.w * (c.a * c.b))) lx * ho (2 ^ (c.w * (c.a * c.b))) ly -
        2 ^ c.q * ho (2 ^ (c.w * (c.a * c.b))) ly))) : ℕ) := by
    intro t ht
    have h1 := ((md2 ((rdY t ht).smul (4 * (2 ^ c.q * 2 ^ c.h)))).sub ((rH t ht).mul
      (((rXY t ht).sub (md ((rY t ht).smul (2 ^ c.q)))).smul 6)
      (by show c.DH + (c.D + c.D) < c.a; omega) (by show c.JH + (c.J + c.J) < c.b; omega)))
    have h2 := ab t ht h1 aRy (by rw [a6, aQ, aK]; nlinarith)
    push_cast at h2
    exact h2
  have hrz : ∀ t ∈ Icc (0 : ℝ) 1, |4 * ((2 : ℝ) ^ c.q * 2 ^ c.h) * rdh t (lz.map (c.val s)) - c.vH s d.H *
      (rho t (lx.map (c.val s)) * rho t (lx.map (c.val s)) - 2 * 2 ^ c.q * rho t (lz.map (c.val s)))| ≤ (nv c.w c.UU
      (4 * (2 ^ c.q * 2 ^ c.h) * dh (2 ^ (c.w * (c.a * c.b))) lz - d.H * (ho (2 ^ (c.w * (c.a * c.b))) lx * ho (2 ^ (c.w * (c.a * c.b))) lx -
        2 * 2 ^ c.q * ho (2 ^ (c.w * (c.a * c.b))) lz)) : ℕ) := by
    intro t ht
    have h1 := ((md2 ((rdZ t ht).smul (4 * (2 ^ c.q * 2 ^ c.h)))).sub ((rH t ht).mul
      ((rXX t ht).sub (md ((rZ t ht).smul (2 * 2 ^ c.q))))
      (by show c.DH + (c.D + c.D) < c.a; omega) (by show c.JH + (c.J + c.J) < c.b; omega)))
    have h2 := ab t ht h1 aRz (by rw [a2Q, aK]; nlinarith)
    push_cast at h2
    exact h2
  have hsD : ∀ t ∈ Icc (0 : ℝ) 1, 8 * rho t (lx.map (c.val s)) - 6 * rho t (ly.map (c.val s)) ≤
      (upx c.w c.UU (8 * ho (2 ^ (c.w * (c.a * c.b))) lx - 6 * ho (2 ^ (c.w * (c.a * c.b))) ly) : ℤ) := by
    intro t ht
    have h1 := (((rX t ht).smul 8).sub ((rY t ht).smul 6)).cen_le (Cfg.szU hc hs ht) aDg
      (by rw [a8, a6]; show 8 * (8 * M + 6 * M) ≤ 2 ^ c.w; linarith)
    have h2 := (abs_le.1 h1).2
    unfold upx
    push_cast at h2 ⊢
    exact sub_le_iff_le_add'.1 h2
  have hsX : ∀ t ∈ Icc (0 : ℝ) 1, rho t (lx.map (c.val s)) ≤
      (upx c.w c.UU (ho (2 ^ (c.w * (c.a * c.b))) lx) : ℤ) := by
    intro t ht
    have h1 := (rX t ht).cen_le (Cfg.szU hc hs ht) aXu hMw
    have h2 := (abs_le.1 h1).2
    unfold upx
    push_cast at h2 ⊢
    exact sub_le_iff_le_add'.1 h2
  have hnX := fun t ht => ab t ht (rX t ht) aX hMw
  have hnY := fun t ht => ab t ht (rY t ht) aY hMw
  have hnZ := fun t ht => ab t ht (rZ t ht) aZ hMw
  obtain ⟨⟨i1, i2, i3⟩, q1, q2, q3, b1, b2, b3⟩ := ineqs_cast hin
  have z1 : rho 0 (lx.map (c.val s)) = c.val s S.x := by rw [← hxs]; exact rho_zero _ _
  have z2 : rho 0 (ly.map (c.val s)) = c.val s S.y := by rw [← hys]; exact rho_zero _ _
  have z3 : rho 0 (lz.map (c.val s)) = c.val s S.z := by rw [← hzs]; exact rho_zero _ _
  have hH0 : 0 < c.vH s d.H := lt_of_lt_of_le (by positivity) hHlow
  have main := step_real C hv ht0 (Q := 2 ^ c.q) (Qh := 2 ^ c.h) (H := c.vH s d.H)
    (by positivity) (by positivity) hH0.le ((le_abs_self _).trans hHabs)
    (fun t => rho_der (lx.map (c.val s)) t) (fun t => rho_der (ly.map (c.val s)) t)
    (fun t => rho_der (lz.map (c.val s)) t) hrx hry hrz hsD hsX hnX hnY hnZ
    (by rw [z1]; exact he.x.trans i1)
    (by rw [z2]; exact he.y.trans i2)
    (by rw [z3]; exact he.z.trans i3)
    (gro_ge _ _) (gro_ge _ _) (gro_ge _ _) q1 q2 q3 b1 b2 b3
  have hT : 0 < c.vH s d.H / 2 ^ c.h := by positivity
  have sv : ∀ l : List ℤ, (∀ x ∈ l, nok c.w c.m c.V x = true) → allNv c.w c.V l ≤ M →
      nok c.w c.m c.V (sm l) = true → c.val s (sm l) = rho 1 (l.map (c.val s)) := by
    intro l hl h1 h2
    have h3 := Rp.sm (P := c.pt hc s hs 0 h01) (fun x hx => (Cfg.rpV hc hs h01 (hl x hx)).1)
    exact (vl_eq0 (Cfg.szV hc hs h01) h2 h3 (by unfold allNv at h1; show 8 * _ ≤ (2 : ℤ) ^ c.w; linarith)).symm
  refine ⟨by gcongr, fun σ hσ => ?_, ?_⟩
  · have := (main (σ / (c.vH s d.H / 2 ^ c.h)) ⟨div_nonneg hσ.1 hT.le, (div_le_one hT).2 hσ.2⟩).2.2.2
    rwa [div_mul_cancel₀ _ hT.ne'] at this
  · obtain ⟨m1, m2, m3, -⟩ := main 1 h11
    rw [one_mul] at m1 m2 m3
    refine ⟨?_, ?_, ?_⟩
    · show |_ - c.val s (sm lx)| ≤ _
      rw [sv lx ax (by linarith) nx]; exact m1
    · show |_ - c.val s (sm ly)| ≤ _
      rw [sv ly ay (by linarith) ny]; exact m2
    · show |_ - c.val s (sm lz)| ≤ _
      rw [sv lz az (by linarith) nz]; exact m3
end Chem

namespace Chem
open Set

lemma St.beq_eq {s s' : St} (h : s.beq s' = true) : s = s' := by
  cases s; cases s'
  simp only [St.beq, Bool.and_eq_true, beq_iff_eq] at h
  simp only [St.mk.injEq]
  tauto

/-- total time of a list of steps -/
noncomputable def tot (c : Cfg) : List SD → ℝ × ℝ → ℝ
  | [], _ => 0
  | d :: l, s => c.vH s d.H / 2 ^ c.h + tot c l s

lemma tot_cont (c : Cfg) : ∀ l, Continuous (tot c l)
  | [] => continuous_const
  | d :: l => ((c.vH_cont d.H).div_const _).add (tot_cont c l)

/-- the orbits of the enclosed points stay in the big box and arrive in `S'` after time `T` -/
def Good (c : Cfg) (S S' : St) (T : ℝ × ℝ → ℝ) : Prop :=
  Continuous T ∧ ∀ Φ, CF Φ → ∀ s, Sq s → ∀ v : Fin 3 → ℝ, (∀ i, 0 ≤ v i) → ∀ t0, 0 ≤ t0 →
    Enc c Φ v s S t0 → 2 ^ 20 / 2 ^ c.h ≤ T s ∧ (∀ σ ∈ Icc 0 (T s), Φ (t0 + σ) v ∈ Box) ∧
      Enc c Φ v s S' (t0 + T s)

lemma Good.comp {c : Cfg} {S S' S'' : St} {T T' : ℝ × ℝ → ℝ} (h : Good c S S' T) (h' : Good c S' S'' T') :
    Good c S S'' (fun s => T s + T' s) := by
  refine ⟨h.1.add h'.1, fun Φ C s hs v hv t0 ht0 he => ?_⟩
  obtain ⟨a1, a2, a3⟩ := h.2 Φ C s hs v hv t0 ht0 he
  have hp : (0 : ℝ) < 2 ^ 20 / 2 ^ c.h := by positivity
  obtain ⟨b1, b2, b3⟩ := h'.2 Φ C s hs v hv (t0 + T s) (by linarith) a3
  refine ⟨by linarith, fun σ hσ => ?_, by rw [← add_assoc]; exact b3⟩
  by_cases h1 : σ ≤ T s
  · exact a2 σ ⟨hσ.1, h1⟩
  · have := b2 (σ - T s) ⟨by linarith, by linarith [hσ.2]⟩
    rwa [show t0 + T s + (σ - T s) = t0 + σ by ring] at this

lemma step_good {c : Cfg} (hc : CfgOk c) {S : St} {d : SD} (h : (step c S d).1 = true) :
    Good c S (step c S d).2 (fun s => c.vH s d.H / 2 ^ c.h) :=
  ⟨(c.vH_cont d.H).div_const _, fun _ C _ hs _ hv _ ht0 he => stepOk_sound hc hs C hv h ht0 he⟩

lemma runs_good {c : Cfg} (hc : CfgOk c) : ∀ (l : List SD) (d : SD) (S S' : St),
    runs c (d :: l) S S' = true → Good c S S' (tot c (d :: l))
  | [], d, S, S', h => by
    simp only [runs, Bool.and_eq_true] at h
    rw [← St.beq_eq h.2]
    have := step_good hc h.1
    simpa [tot] using this
  | e :: l, d, S, S', h => by
    rw [runs] at h
    simp only [Bool.and_eq_true] at h
    exact (step_good hc h.1).comp (runs_good hc l e _ S' h.2)

/-- there is a continuous arrival time -/
def Goes (c : Cfg) (S S' : St) : Prop := ∃ T, Good c S S' T

lemma goes_of_runs {c : Cfg} (hc : cfgOk c = true) {l : List SD} {S S' : St} (hl : l ≠ [])
    (h : runs c l S S' = true) : Goes c S S' := by
  cases l with
  | nil => exact absurd rfl hl
  | cons d l => exact ⟨_, runs_good (cfgOk_spec hc) l d S S' h⟩

lemma Goes.trans {c : Cfg} {S S' S'' : St} (h : Goes c S S') (h' : Goes c S' S'') : Goes c S S'' := by
  obtain ⟨T, h⟩ := h
  obtain ⟨T', h'⟩ := h'
  exact ⟨_, h.comp h'⟩
end Chem

namespace Chem

def smod (r M : ℤ) : ℤ := (r + M / 2) % M - M / 2

/-- Horner evaluation of a curve along a packed polynomial, with an error bound -/
def hor (c : Cfg) (S : ℤ) : List ℤ → ℤ × ℕ × Bool
  | [] => (0, 0, nok c.w c.m c.V 0)
  | g :: l =>
    let r := hor c S l
    let P := r.1 * S
    let W := rnd c.w (ones c.w (c.a * c.b)) c.V c.q P + g
    let R := P - 2 ^ c.q * (W - g)
    (W, 2 * r.2.1 + nv c.w c.UU R / 2 ^ c.q + 1, r.2.2 && nok c.w c.m c.V W && nok c.w c.m c.UU R &&
      decide (8 * ((nv c.w c.V r.1 : ℤ) * nv c.w c.V S + 2 ^ c.q * (nv c.w c.V W + |g|)) ≤ 2 ^ c.w))

/-- a curve `Z = γ(Y)`, given by a polynomial in `κ (Y - C)` -/
structure Crv where
  C : ℤ
  k : ℕ
  G : List ℤ

/-- distance between the packed graph `(y, z)` and the curve -/
def strip (c : Cfg) (g : Crv) (y z : ℤ) : ℕ × Bool :=
  let S := g.k * (y - g.C)
  let r := hor c S g.G
  let R := z - r.1
  (nv c.w c.V R + r.2.1, r.2.2 && nok c.w c.m c.V y && nok c.w c.m c.V z && nok c.w c.m c.V S &&
    nok c.w c.m c.V R && decide (nv c.w c.V S ≤ 2 * 2 ^ c.q) &&
    decide (8 * ((nv c.w c.V z : ℤ) + nv c.w c.V r.1) ≤ 2 ^ c.w) &&
    decide (8 * (g.k * ((nv c.w c.V y : ℤ) + |g.C|)) ≤ 2 ^ c.w))

/-- size and Lipschitz bounds of a curve on `|ξ| ≤ 3` -/
def lp : List ℤ → ℕ × ℕ
  | [] => (0, 0)
  | g :: l => let r := lp l; (g.natAbs + 3 * r.1, r.1 + 3 * r.2)

/-- value at `s1 = σ` (`σ = ±1`): centre and radius -/
def edge (c : Cfg) (y σ : ℤ) : ℤ × ℕ × Bool :=
  let M := 2 ^ c.w - σ
  let Y0 := smod y (2 ^ (c.w * c.a))
  let p := smod Y0 M
  let K := (Y0 - p) / M
  let R := y - p - M * K
  (p, nv c.w c.UU R, nok c.w c.m c.V y && nok c.w c.m c.V K && nok c.w c.m c.UU R &&
    decide (8 * ((nv c.w c.V y : ℤ) + |p| + 2 * nv c.w c.V K) ≤ 2 ^ c.w))

/-- rough bounds for the section coordinates -/
def bnd (c : Cfg) (y z : ℤ) : Bool :=
  let L := 2 * z - 6 * y
  let f := fun r : ℤ => (nv c.w c.UU (r - cen c.w r) : ℤ)
  nok c.w c.m c.V y && nok c.w c.m c.V z && okx c.w c.m c.UU y && okx c.w c.m c.UU z && okx c.w c.m c.UU L &&
  decide (8 * (2 * (nv c.w c.V z : ℤ) + 6 * nv c.w c.V y) ≤ 2 ^ c.w) &&
  decide (2 ^ c.q ≤ 10 * (cen c.w y - f y)) && decide (cen c.w y + f y ≤ 2 ^ c.q) &&
  decide (2 ^ c.q ≤ 10 * (cen c.w z - f z)) && decide (cen c.w z + f z ≤ 3 * 2 ^ c.q) &&
  decide (-(28 * 2 ^ c.q) ≤ 10 * (cen c.w L - f L))

/-- the starting box: `x = 1`, `y = cI + rI s₁`, `z = z'(s₁) + dI s₂` -/
structure Bx where
  cI : ℤ
  rI : ℕ
  dI : ℕ

def Bx.z' (c : Cfg) (b : Bx) (S : St) : ℤ := S.z - b.dI * 2 ^ (c.w * c.a)

def iniOk (c : Cfg) (b : Bx) (S : St) : Bool :=
  let z' := b.z' c S
  let V0 := allow c.w c.a c.D 1
  S.x == 2 ^ c.q && S.y == b.cI + b.rI * 2 ^ c.w && nok c.w c.m c.V S.x && nok c.w c.m c.V S.y &&
  nok c.w c.m c.V S.z && nok c.w c.m V0 z' && nok c.w c.m c.V z' && decide (0 < b.rI) && decide (0 < b.dI) &&
  decide (8 * (|b.cI| + b.rI) ≤ 2 ^ c.w) && decide (8 * ((nv c.w V0 z' : ℤ) + b.dI) ≤ 2 ^ c.w) &&
  decide (8 * (2 : ℤ) ^ c.q ≤ 2 ^ c.w) && bnd c S.y S.z && decide (1 ≤ c.D) && decide (1 ≤ c.J)

/-- the starting box of configuration `c` lies around the curve `g` -/
def cmpt (c : Cfg) (b : Bx) (S : St) (g : Crv) (B0 : ℕ) : Bool :=
  let r := strip c g S.y (b.z' c S)
  r.2 && decide (r.1 ≤ B0)

/-- end checks of a run: `x` close to one, `z` close to the curve -/
def finOk (c : Cfg) (S : St) (g : Crv) (B0 d : ℕ) : Bool :=
  let r := strip c g S.y S.z
  let ex := nv c.w c.UU (S.x - 2 ^ c.q) + S.e1
  nok c.w c.m c.V S.x && nok c.w c.m c.UU (S.x - 2 ^ c.q) &&
  decide (8 * ((nv c.w c.V S.x : ℤ) + 2 ^ c.q) ≤ 2 ^ c.w) &&
  r.2 && bnd c S.y S.z &&
  decide (500000000 * ex ≤ 2 ^ c.q) && decide (1000000000 * S.e2 ≤ 2 ^ c.q) &&
  decide (1000000000 * S.e3 ≤ 2 ^ c.q) &&
  decide (g.k ≤ 1000000) &&
  decide (r.1 + S.e3 + 7 * ex + ((lp g.G).2 * g.k * (S.e2 + 2 ^ c.q / 100000000000 + 1)) / 2 ^ c.q + 1 + B0 ≤ d)

/-- the image stretches over the target box -/
def cov (c : Cfg) (S : St) (b : Bx) : Bool :=
  let p := edge c S.y 1
  let n := edge c S.y (-1)
  let mg : ℤ := S.e2 + 2 ^ c.q / 100000000000 + 1
  p.2.2 && n.2.2 &&
  ((decide (n.1 + n.2.1 + mg ≤ b.cI - b.rI) && decide (b.cI + b.rI ≤ p.1 - p.2.1 - mg)) ||
   (decide (p.1 + p.2.1 + mg ≤ b.cI - b.rI) && decide (b.cI + b.rI ≤ n.1 - n.2.1 - mg)))
end Chem

namespace Chem
open Set Filter Topology

/-- close to the section `x = 1`, with rough bounds on the other coordinates -/
structure Nr (w : Fin 3 → ℝ) : Prop where
  x : |w 0 - 1| ≤ 21 / 10000000000
  y0 : 9 / 100 ≤ w 1
  y1 : w 1 ≤ 101 / 100
  z0 : 9 / 100 ≤ w 2
  z1 : w 2 ≤ 301 / 100
  d : 29 / 100 ≤ 1 - 3 / 2 * w 1 + 1 / 2 * w 2

noncomputable def rh : ℝ := 1 / 100000000

variable {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {w : Fin 3 → ℝ}

lemma Nr.near (C : CF Φ) (h : Nr w) {t : ℝ} (ht : |t| ≤ rh) :
    Φ t w ∈ Box ∧ 1 / 4 ≤ cfld (Φ t w) 0 ∧ |cfld (Φ t w) 1| ≤ 5 / 10000 ∧ |cfld (Φ t w) 2| ≤ 8 / 5 := by
  have hm : ∀ i, |Φ t w i - w i| ≤ 2 / 10000 := by
    intro i
    have := C.move w 0 t i
    rw [C.F.zero, sub_zero] at this
    unfold rh at ht
    linarith
  have h0 := abs_le.1 (hm 0); have h1 := abs_le.1 (hm 1); have h2 := abs_le.1 (hm 2)
  have hx := abs_le.1 h.x
  have := h.y0; have := h.y1; have := h.z0; have := h.z1; have hd := h.d
  have hB : Φ t w ∈ Box := by
    refine mem_Box.2 fun i => ?_
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> constructor <;> linarith
  refine ⟨hB, ?_⟩
  rw [cfld_eq hB]
  simp only [pf3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  generalize Φ t w 0 = a at *
  generalize Φ t w 1 = b at *
  generalize Φ t w 2 = c at *
  obtain ⟨e, rfl⟩ : ∃ e, a = 1 + e := ⟨a - 1, by ring⟩
  have he : |e| ≤ 21 / 100000 := abs_le.2 ⟨by linarith, by linarith⟩
  have hb : |b| ≤ 102 / 100 := abs_le.2 ⟨by linarith, by linarith⟩
  have heb : |e * b| ≤ 21 / 100000 * (102 / 100) := by rw [abs_mul]; gcongr
  have e1 := abs_le.1 he
  have e2 := abs_le.1 heb
  have e3 := sq_nonneg e
  have e4 : e ^ 2 ≤ 1 / 1000 := by nlinarith
  refine ⟨by nlinarith, abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by nlinarith, by nlinarith⟩⟩

lemma slope_ge {g g' : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t) {r c : ℝ}
    (h : ∀ t, |t| ≤ r → c ≤ g' t) {s t : ℝ} (hs : |s| ≤ r) (ht : |t| ≤ r) (hst : s ≤ t) :
    c * (t - s) ≤ g t - g s := by
  refine (convex_Icc (-r) r).mul_sub_le_image_sub_of_le_deriv
    (fun x _ => (hg x).continuousAt.continuousWithinAt)
    (fun x _ => (hg x).differentiableAt.differentiableWithinAt) (fun x hx => ?_) s (abs_le.1 hs) t
    (abs_le.1 ht) hst
  rw [(hg x).deriv]
  have hx' : x ∈ Icc (-r) r := interior_subset hx
  exact h x (abs_le.2 hx')

lemma Nr.mono (C : CF Φ) (h : Nr w) {s t : ℝ} (hs : |s| ≤ rh) (ht : |t| ≤ rh) :
    |t - s| ≤ 4 * |Φ t w 0 - Φ s w 0| := by
  have key : ∀ s t, |s| ≤ rh → |t| ≤ rh → s ≤ t → t - s ≤ 4 * (Φ t w 0 - Φ s w 0) := by
    intro s t hs ht hst
    have := slope_ge (fun t => C.comp w t 0) (fun t ht => (h.near C ht).2.1) hs ht hst
    linarith
  rcases le_total s t with h1 | h1
  · rw [abs_of_nonneg (by linarith)]
    have := le_abs_self (Φ t w 0 - Φ s w 0)
    linarith [key s t hs ht h1]
  · rw [abs_of_nonpos (by linarith)]
    have := neg_abs_le (Φ t w 0 - Φ s w 0)
    linarith [key t s ht hs h1]

lemma Nr.cross (C : CF Φ) (h : Nr w) : ∃ t, |t| ≤ 4 * |w 0 - 1| ∧ |t| ≤ rh ∧ Φ t w 0 = 1 := by
  have hx := h.x
  set e := |w 0 - 1| with he
  have he0 : 0 ≤ e := abs_nonneg _
  have her : 4 * e ≤ rh := by unfold rh; linarith
  have a1 : |4 * e| ≤ rh := by rw [abs_of_nonneg (by linarith)]; exact her
  have a2 : |-(4 * e)| ≤ rh := by rw [abs_neg]; exact a1
  have a0 : |(0 : ℝ)| ≤ rh := by unfold rh; norm_num
  have b1 := slope_ge (fun t => C.comp w t 0) (fun t ht => (h.near C ht).2.1) a0 a1 (by linarith)
  have b2 := slope_ge (fun t => C.comp w t 0) (fun t ht => (h.near C ht).2.1) a2 a0 (by linarith)
  rw [C.F.zero] at b1 b2
  have hc : Continuous fun t => Φ t w 0 :=
    continuous_iff_continuousAt.2 fun t => (C.comp w t 0).continuousAt
  have h1 := abs_le.1 (le_of_eq he.symm)
  obtain ⟨t, ht, h2⟩ := intermediate_value_Icc (show -(4 * e) ≤ 4 * e by linarith) hc.continuousOn
    (show (1 : ℝ) ∈ Icc _ _ from ⟨by linarith, by linarith⟩)
  exact ⟨t, abs_le.2 ht, (abs_le.2 ht).trans her, h2⟩

lemma Nr.shift (C : CF Φ) (h : Nr w) {t : ℝ} (ht : |t| ≤ rh) :
    |Φ t w 1 - w 1| ≤ 5 / 10000 * |t| ∧ |Φ t w 2 - w 2| ≤ 8 / 5 * |t| := by
  have a0 : |(0 : ℝ)| ≤ rh := by unfold rh; norm_num
  constructor
  · have := (convex_Icc (-rh) rh).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun τ => Φ τ w 1) (C := 5 / 10000) (fun x _ => (C.comp w x 1).hasDerivWithinAt)
      (fun x hx => (h.near C (abs_le.2 hx)).2.2.1) (abs_le.1 a0) (abs_le.1 ht)
    simpa [C.F.zero] using this
  · have := (convex_Icc (-rh) rh).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun τ => Φ τ w 2) (C := 8 / 5) (fun x _ => (C.comp w x 2).hasDerivWithinAt)
      (fun x hx => (h.near C (abs_le.2 hx)).2.2.2) (abs_le.1 a0) (abs_le.1 ht)
    simpa [C.F.zero] using this

/-- the small correction which brings `w` exactly to the section -/
noncomputable def th (Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (w : Fin 3 → ℝ) : ℝ :=
  open Classical in if h : ∃ t, |t| ≤ rh ∧ Φ t w 0 = 1 then h.choose else 0

lemma th_spec (C : CF Φ) (h : Nr w) : |th Φ w| ≤ 4 * |w 0 - 1| ∧ |th Φ w| ≤ rh ∧ Φ (th Φ w) w 0 = 1 := by
  obtain ⟨t, h1, h2, h3⟩ := h.cross C
  have hex : ∃ t, |t| ≤ rh ∧ Φ t w 0 = 1 := ⟨t, h2, h3⟩
  have hs : |th Φ w| ≤ rh ∧ Φ (th Φ w) w 0 = 1 := by
    unfold th; rw [dif_pos hex]; exact hex.choose_spec
  have := h.mono C hs.1 h2
  rw [h3, hs.2, sub_self, abs_zero, mul_zero] at this
  have h4 : t = th Φ w := sub_eq_zero.1 (abs_nonpos_iff.1 this)
  exact ⟨h4 ▸ h1, hs⟩

lemma th_cont (C : CF Φ) {Y : Type*} [TopologicalSpace Y] {A : Set Y} {f : Y → Fin 3 → ℝ}
    (hf : ContinuousOn f A) (h : ∀ y ∈ A, Nr (f y)) : ContinuousOn (fun y => th Φ (f y)) A := by
  intro y0 hy0
  have h0 := th_spec C (h y0 hy0)
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  have hg : ContinuousOn (fun y => 4 * |1 - Φ (th Φ (f y0)) (f y) 0|) A := by
    have := (continuous_apply (0 : Fin 3)).comp_continuousOn (C.F.contOn (s := A)
      (continuousOn_const (c := th Φ (f y0))) hf)
    exact continuousOn_const.mul (continuousOn_const.sub this).abs
  have h1 := hg y0 hy0
  rw [ContinuousWithinAt] at h1
  simp only [h0.2.2, sub_self, abs_zero, mul_zero] at h1
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h1
  filter_upwards [self_mem_nhdsWithin] with y hy
  have h2 := th_spec C (h y hy)
  have := (h y hy).mono C h0.2.1 h2.2.1
  rwa [h2.2.2] at this
end Chem

namespace Chem
open Set

/-! curves -/

noncomputable def hr (ξ : ℝ) : List ℤ → ℝ
  | [] => 0
  | g :: l => g + ξ * hr ξ l

/-- the curve, in units `2^-q` -/
noncomputable def gam (g : Crv) (Q Y : ℝ) : ℝ := hr (g.k * (Y - g.C) / Q) g.G

lemma lp_sound {ξ ξ' : ℝ} (h : |ξ| ≤ 3) (h' : |ξ'| ≤ 3) : ∀ l : List ℤ, |hr ξ l| ≤ (lp l).1 ∧
    |hr ξ' l| ≤ (lp l).1 ∧ |hr ξ l - hr ξ' l| ≤ (lp l).2 * |ξ - ξ'|
  | [] => by simp [hr, lp]
  | g :: l => by
    obtain ⟨h1, h2, h3⟩ := lp_sound h h' l
    have hg : |(g : ℝ)| = (g.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
    simp only [hr, lp]
    push_cast
    refine ⟨?_, ?_, ?_⟩
    · refine (abs_add_le _ _).trans ?_
      rw [hg, abs_mul]; gcongr
    · refine (abs_add_le _ _).trans ?_
      rw [hg, abs_mul]; gcongr
    · rw [show (g : ℝ) + ξ * hr ξ l - (g + ξ' * hr ξ' l) = (ξ - ξ') * hr ξ l + ξ' * (hr ξ l - hr ξ' l) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have a1 : |ξ - ξ'| * |hr ξ l| ≤ |ξ - ξ'| * (lp l).1 := by gcongr
      have a2 : |ξ'| * |hr ξ l - hr ξ' l| ≤ 3 * ((lp l).2 * |ξ - ξ'|) := by gcongr
      linarith

variable {c : Cfg} {s : ℝ × ℝ}

lemma h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩

/-- the evaluation point used for the end checks -/
noncomputable abbrev Cfg.p0 (c : Cfg) (hc : CfgOk c) (s : ℝ × ℝ) (hs : Sq s) : Pt := c.pt hc s hs 0 h01

lemma Cfg.rv (hc : CfgOk c) (hs : Sq s) {r : ℤ} (h : nok c.w c.m c.V r = true) :
    Rp (c.p0 hc s hs) c.D c.J (nv c.w c.V r) r (c.val s r) := (Cfg.rpV hc hs h01 h).1

lemma Cfg.val_abs (hc : CfgOk c) (hs : Sq s) {r : ℤ} (h : nok c.w c.m c.V r = true) :
    |c.val s r| ≤ nv c.w c.V r := by
  have := vl_abs (Cfg.szV hc hs h01) h
  exact this

lemma Cfg.val_eq (hc : CfgOk c) (hs : Sq s) {r M : ℤ} {D J : ℕ} {v : ℝ} (h : nok c.w c.m c.V r = true)
    (hr : Rp (c.p0 hc s hs) D J M r v) (hM : 8 * M ≤ 2 ^ c.w) : c.val s r = v := by
  have := vl_eq0 (Cfg.szV hc hs h01) h hr hM
  exact this.symm

lemma Cfg.uu_abs (hc : CfgOk c) (hs : Sq s) {r M : ℤ} {D J : ℕ} {v : ℝ} (h : nok c.w c.m c.UU r = true)
    (hr : Rp (c.p0 hc s hs) D J M r v) (hM : 8 * M ≤ 2 ^ c.w) : |v| ≤ nv c.w c.UU r := by
  have := hr.abs_le (Cfg.szU hc hs h01) h hM
  exact this

lemma Cfg.uu_cen (hc : CfgOk c) (hs : Sq s) {r M : ℤ} {D J : ℕ} {v : ℝ} (h : okx c.w c.m c.UU r = true)
    (hr : Rp (c.p0 hc s hs) D J M r v) (hM : 8 * M ≤ 2 ^ c.w) :
    |v - cen c.w r| ≤ nv c.w c.UU (r - cen c.w r) := by
  have := hr.cen_le (Cfg.szU hc hs h01) h hM
  exact this

lemma hor_sound (hc : CfgOk c) (hs : Sq s) {S : ℤ} (hS : nok c.w c.m c.V S = true)
    (hx : |c.val s S / 2 ^ c.q| ≤ 2) : ∀ l : List ℤ, (hor c S l).2.2 = true →
    nok c.w c.m c.V (hor c S l).1 = true ∧
    |hr (c.val s S / 2 ^ c.q) l - c.val s (hor c S l).1| ≤ (hor c S l).2.1
  | [], h => by
    refine ⟨h, ?_⟩
    have : c.val s 0 = 0 := by
      have := Cfg.val_eq hc hs (r := 0) h (Rp.const _ 0) (by simp)
      simpa using this
    simp [hor, hr, this]
  | g :: l, h => by
    have hD := hc.D; have hJ := hc.J
    simp only [hor, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    obtain ⟨k1, k2⟩ := hor_sound hc hs hS hx l h1
    refine ⟨h2, ?_⟩
    generalize (hor c S l).1 = W' at *
    generalize (hor c S l).2.1 = e' at *
    generalize rnd c.w (ones c.w (c.a * c.b)) c.V c.q (W' * S) + g = W at *
    have hQ : (0 : ℝ) < 2 ^ c.q := by positivity
    have r1 := (Cfg.rv hc hs k1).mul (Cfg.rv hc hs hS) (by show c.D + c.D < c.a; omega)
      (by show c.J + c.J < c.b; omega)
    have r2 := (((Cfg.rv hc hs h2).sub ((Rp.const _ g).mono (Nat.zero_le _) (Nat.zero_le _) le_rfl)).smul
      (2 ^ c.q)).mono (D' := c.D + c.D) (J' := c.J + c.J) (by omega) (by omega) le_rfl
    have r3 := Cfg.uu_abs hc hs h3 (r1.sub r2) (by
      rw [abs_of_nonneg (by positivity)]; exact h4)
    push_cast at r3
    set ρ := nv c.w c.UU (W' * S - 2 ^ c.q * (W - g)) with hρ
    have r4 : |c.val s W' * (c.val s S / 2 ^ c.q) + g - c.val s W| ≤ (ρ / 2 ^ c.q : ℕ) + 1 := by
      have e1 : c.val s W' * (c.val s S / 2 ^ c.q) + g - c.val s W =
          (c.val s W' * c.val s S - 2 ^ c.q * (c.val s W - g)) / 2 ^ c.q := by field_simp; ring
      rw [e1, abs_div, abs_of_pos hQ, div_le_iff₀ hQ]
      refine r3.trans ?_
      have := Nat.lt_div_mul_add (a := ρ) (b := 2 ^ c.q) (by positivity)
      have h5 : (ρ : ℝ) ≤ ((ρ / 2 ^ c.q : ℕ) : ℝ) * 2 ^ c.q + 2 ^ c.q := by exact_mod_cast this.le
      linarith
    simp only [hr]
    have e2 : (g : ℝ) + c.val s S / 2 ^ c.q * hr (c.val s S / 2 ^ c.q) l - c.val s W =
        c.val s S / 2 ^ c.q * (hr (c.val s S / 2 ^ c.q) l - c.val s W') +
        (c.val s W' * (c.val s S / 2 ^ c.q) + g - c.val s W) := by ring
    rw [e2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have : |c.val s S / 2 ^ c.q| * |hr (c.val s S / 2 ^ c.q) l - c.val s W'| ≤ 2 * e' := by gcongr
    push_cast at r4 ⊢
    linarith

lemma strip_sound (hc : CfgOk c) (hs : Sq s) {g : Crv} {y z : ℤ} (h : (strip c g y z).2 = true) :
    |c.val s z - gam g (2 ^ c.q) (c.val s y)| ≤ (strip c g y z).1 ∧
      |g.k * (c.val s y - g.C) / 2 ^ c.q| ≤ 2 := by
  simp only [strip, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, hy⟩, hz⟩, hS⟩, hR⟩, h2⟩, h3⟩, h4⟩ := h
  have hQ : (0 : ℝ) < 2 ^ c.q := by positivity
  have vS : c.val s (g.k * (y - g.C)) = g.k * (c.val s y - g.C) := by
    have := Cfg.val_eq hc hs hS (((Cfg.rv hc hs hy).sub ((Rp.const _ g.C).mono (Nat.zero_le _)
      (Nat.zero_le _) le_rfl)).smul g.k) (by
        rw [abs_of_nonneg (by positivity)]; exact h4)
    simpa using this
  have hx : |c.val s (g.k * (y - g.C)) / 2 ^ c.q| ≤ 2 := by
    rw [abs_div, abs_of_pos hQ, div_le_iff₀ hQ]
    exact (Cfg.val_abs hc hs hS).trans (by exact_mod_cast h2)
  obtain ⟨k1, k2⟩ := hor_sound hc hs hS hx g.G h1
  have vR := Cfg.val_eq hc hs hR ((Cfg.rv hc hs hz).sub (Cfg.rv hc hs k1)) h3
  have vR' := Cfg.val_abs hc hs hR
  rw [vR] at vR'
  rw [vS] at hx k2
  refine ⟨?_, hx⟩
  unfold gam
  push_cast
  rw [abs_le] at *
  constructor <;> linarith

lemma edge_sound (hc : CfgOk c) (hs : Sq s) {y σ : ℤ} (h : (edge c y σ).2.2 = true) (h1 : s.1 = σ)
    (hσ : |σ| ≤ 1) : |c.val s y - (edge c y σ).1| ≤ (edge c y σ).2.1 := by
  simp only [edge, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨⟨⟨hy, hK⟩, hR⟩, h2⟩ := h
  generalize smod (smod y (2 ^ (c.w * c.a))) (2 ^ c.w - σ) = p at *
  generalize (smod y (2 ^ (c.w * c.a)) - p) / (2 ^ c.w - σ) = K at *
  have hD := hc.D; have hJ := hc.J
  by_cases hD1 : 1 + c.D < c.a
  · have r1 := (((Rp.fst (c.p0 hc s hs)).sub ((Rp.const _ σ).mono (Nat.zero_le _) (Nat.zero_le _) le_rfl))).mul
      (Cfg.rv hc hs hK) hD1 (by show 0 + c.J < c.b; omega)
    have r2 := ((Cfg.rv hc hs hy).sub ((Rp.const _ p).mono (Nat.zero_le _) (Nat.zero_le _) le_rfl)).mono
      (D' := 1 + c.D) (J' := 0 + c.J) (by omega) (by omega) le_rfl
    have hKn : (0 : ℤ) ≤ nv c.w c.V K := by positivity
    have r3 := Cfg.uu_abs hc hs hR (r2.sub r1) (by nlinarith)
    have e : (c.p0 hc s hs).s1 = σ := h1
    rw [e, sub_self, zero_mul, sub_zero] at r3
    exact r3
  · exfalso
    have := hc.a
    omega

lemma bnd_sound (hc : CfgOk c) (hs : Sq s) {y z : ℤ} (h : bnd c y z = true) :
    2 ^ c.q / 10 ≤ c.val s y ∧ c.val s y ≤ 2 ^ c.q ∧ 2 ^ c.q / 10 ≤ c.val s z ∧
      c.val s z ≤ 3 * 2 ^ c.q ∧ -(28 / 10 * 2 ^ c.q) ≤ 2 * c.val s z - 6 * c.val s y := by
  simp only [bnd, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hy, hz⟩, oy⟩, oz⟩, oL⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have ny : (0 : ℤ) ≤ nv c.w c.V y := by positivity
  have nz : (0 : ℤ) ≤ nv c.w c.V z := by positivity
  have a1 := abs_le.1 (Cfg.uu_cen hc hs oy (Cfg.rv hc hs hy) (by linarith))
  have a2 := abs_le.1 (Cfg.uu_cen hc hs oz (Cfg.rv hc hs hz) (by linarith))
  have a3 := abs_le.1 (Cfg.uu_cen hc hs oL (((Cfg.rv hc hs hz).smul 2).sub ((Cfg.rv hc hs hy).smul 6))
    (by rw [show |(2 : ℤ)| = 2 from rfl, show |(6 : ℤ)| = 6 from rfl]; linarith))
  have b2 := (Int.cast_le (R := ℝ)).2 h2
  have b3 := (Int.cast_le (R := ℝ)).2 h3
  have b4 := (Int.cast_le (R := ℝ)).2 h4
  have b5 := (Int.cast_le (R := ℝ)).2 h5
  have b6 := (Int.cast_le (R := ℝ)).2 h6
  push_cast at a1 a2 a3 b2 b3 b4 b5 b6
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
end Chem

namespace Chem
open Set

/-- value of the first-variable part of `z` -/
noncomputable def Cfg.v0 (c : Cfg) (r : ℤ) (s1 : ℝ) : ℝ :=
  ev c.a c.b s1 0 0 (dig c.w (c.a * 1) (allow c.w c.a c.D 1) r)

lemma Cfg.v0_cont (c : Cfg) (r : ℤ) : Continuous (c.v0 r) := by
  unfold Cfg.v0 ev mon; fun_prop

noncomputable def Q (c : Cfg) : ℝ := 2 ^ c.q

/-- the starting box -/
noncomputable def chart (c : Cfg) (b : Bx) (S : St) (s : ℝ × ℝ) : Fin 3 → ℝ :=
  ![1, (b.cI + b.rI * s.1) / Q c, (c.v0 (b.z' c S) s.1 + b.dI * s.2) / Q c]

noncomputable def inv (c : Cfg) (b : Bx) (S : St) (p : Fin 3 → ℝ) : ℝ × ℝ :=
  ((Q c * p 1 - b.cI) / b.rI, (Q c * p 2 - c.v0 (b.z' c S) ((Q c * p 1 - b.cI) / b.rI)) / b.dI)

lemma Q_pos (c : Cfg) : 0 < Q c := by unfold Q; positivity

lemma chart_cont (c : Cfg) (b : Bx) (S : St) : Continuous (chart c b S) := by
  refine continuous_pi fun i => ?_
  have := c.v0_cont (b.z' c S)
  fin_cases i <;> simp only [chart, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;> fun_prop

lemma inv_cont (c : Cfg) (b : Bx) (S : St) : Continuous (inv c b S) := by
  have := c.v0_cont (b.z' c S)
  unfold inv; fun_prop

lemma Sq_compact : IsCompact {s : ℝ × ℝ | Sq s} := by
  have : {s : ℝ × ℝ | Sq s} = Icc (-1) 1 ×ˢ Icc (-1) 1 := by
    ext s; simp only [Sq, abs_le, mem_prod, mem_Icc, mem_ofPred_eq]
  rw [this]; exact isCompact_Icc.prod isCompact_Icc

/-- facts about the starting box -/
structure Ini (c : Cfg) (b : Bx) (S : St) : Prop where
  hc : CfgOk c
  r : 0 < (b.rI : ℝ)
  d : 0 < (b.dI : ℝ)
  vx : ∀ s, Sq s → c.val s S.x = Q c
  vy : ∀ s, Sq s → c.val s S.y = b.cI + b.rI * s.1
  vz : ∀ s, Sq s → c.val s S.z = c.v0 (b.z' c S) s.1 + b.dI * s.2
  vz' : ∀ s, Sq s → c.val s (b.z' c S) = c.v0 (b.z' c S) s.1
  bd : ∀ s, Sq s → 2 ^ c.q / 10 ≤ c.val s S.y ∧ c.val s S.y ≤ 2 ^ c.q ∧ 2 ^ c.q / 10 ≤ c.val s S.z ∧
      c.val s S.z ≤ 3 * 2 ^ c.q ∧ -(28 / 10 * 2 ^ c.q) ≤ 2 * c.val s S.z - 6 * c.val s S.y

lemma ini_of {c : Cfg} {b : Bx} {S : St} (hc : CfgOk c) (h : iniOk c b S = true) : Ini c b S := by
  simp only [iniOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hx, hy⟩, nx⟩, ny⟩, nz⟩, nz0⟩, nz'⟩, hr⟩, hd⟩, h1⟩, h2⟩, h3⟩, hb⟩, hD⟩, hJ⟩ := h
  have h2D := hc.D
  have h2J := hc.J
  have hw := hc.w
  have key : ∀ s (hs : Sq s), Rp (c.p0 hc s hs) c.D 0 (nv c.w (allow c.w c.a c.D 1) (b.z' c S))
      (b.z' c S) (c.v0 (b.z' c S) s.1) := by
    intro s hs
    have h4 : 0 < c.w := by omega
    have h5 : c.D < c.a := by omega
    have Z : Sz (c.p0 hc s hs) c.m (c.a * 1) (fun i => if i % c.a ≤ c.D then 1 else 0)
        (allow c.w c.a c.D 1) := by
      refine ⟨msk_allow h4 h5 _, hc.m, le_trans ?_ hc.L⟩
      have h6 : c.a * 1 ≤ c.a * c.b := Nat.mul_le_mul_left _ (by omega)
      have h7 : c.a * c.b * 1 ≤ c.a * c.b * (2 * c.N + 1) := Nat.mul_le_mul_left _ (by omega)
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    have r1 := (Rp.of_nok' (J := 0) Z nz0 (by rw [zero_add]; exact le_rfl)).mono le_rfl le_rfl (min_le_left _ _)
    have e : vl (c.p0 hc s hs) (c.a * 1) (allow c.w c.a c.D 1) (b.z' c S) = c.v0 (b.z' c S) s.1 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have h6 := (dig_spec Z.msk Z.hm Z.lt nz0).2.1 i hi
      have h7 : i / c.a = 0 := Nat.div_eq_of_lt (by omega)
      have h8 : i / (c.p0 hc s hs).a = 0 := h7
      simp only [mon, h7, h8, Nat.zero_mod, Nat.zero_div, pow_zero]
      rfl
    rwa [e] at r1
  have nn : (0 : ℤ) ≤ nv c.w (allow c.w c.a c.D 1) (b.z' c S) := by positivity
  refine ⟨hc, by exact_mod_cast hr, by exact_mod_cast hd, ?_, ?_, ?_, ?_, fun s hs => bnd_sound hc hs hb⟩
  · intro s hs
    have r1 : Rp (c.p0 hc s hs) 0 0 |(2 : ℤ) ^ c.q| S.x ((2 ^ c.q : ℤ) : ℝ) := by
      rw [hx]; exact Rp.const _ _
    have := Cfg.val_eq hc hs nx r1 (by rwa [abs_of_nonneg (by positivity)])
    rw [this]; unfold Q; push_cast; rfl
  · intro s hs
    have r1 := ((Rp.const (c.p0 hc s hs) b.cI).mono (D' := 1) (J' := 0) (Nat.zero_le _) le_rfl le_rfl).add
      ((Rp.fst (c.p0 hc s hs)).smul b.rI)
    have := Cfg.val_eq hc hs ny (hy ▸ r1) (by rw [abs_of_nonneg (by positivity : (0 : ℤ) ≤ b.rI), mul_one]; exact h1)
    rw [this]; push_cast; rfl
  · intro s hs
    have r1 := ((key s hs).mono (J' := 1) le_rfl (Nat.zero_le _) le_rfl).add
      (((Rp.snd (c.p0 hc s hs)).smul b.dI).mono (D' := c.D) (Nat.zero_le _) le_rfl le_rfl)
    have e : b.z' c S + b.dI * 2 ^ (c.w * c.a) = S.z := by unfold Bx.z'; ring
    have r2 : Rp (c.p0 hc s hs) c.D 1 _ S.z _ := e ▸ r1
    have := Cfg.val_eq hc hs nz r2 (by rw [abs_of_nonneg (by positivity : (0 : ℤ) ≤ b.dI), mul_one]; exact h2)
    rw [this]; push_cast; rfl
  · intro s hs
    exact Cfg.val_eq hc hs nz' (key s hs) (by
      have : (0 : ℤ) ≤ b.dI := by positivity
      linarith)

variable {c : Cfg} {b : Bx} {S : St} {s : ℝ × ℝ}

lemma inv_chart (I : Ini c b S) (s : ℝ × ℝ) : inv c b S (chart c b S s) = s := by
  have h1 := Q_pos c; have h2 := I.r; have h3 := I.d
  have e : (Q c * ((b.cI + b.rI * s.1) / Q c) - b.cI) / b.rI = s.1 := by field_simp; ring
  ext
  · simp only [inv, chart, Matrix.cons_val_one, Matrix.cons_val_zero, e]
  · simp only [inv, chart, Matrix.cons_val, e]
    field_simp; ring

lemma chart_inv (I : Ini c b S) {p : Fin 3 → ℝ} (hp : p 0 = 1) : chart c b S (inv c b S p) = p := by
  have h1 := Q_pos c; have h2 := I.r; have h3 := I.d
  ext i
  fin_cases i
  · simp [chart, hp]
  · simp only [inv, chart, Fin.mk_one, Matrix.cons_val]; field_simp; ring
  · simp only [inv, chart, Fin.reduceFinMk, Matrix.cons_val]; field_simp; ring

lemma chart_vals (I : Ini c b S) (hs : Sq s) : chart c b S s 0 = 1 ∧
    2 ^ c.q * chart c b S s 1 = c.val s S.y ∧ 2 ^ c.q * chart c b S s 2 = c.val s S.z := by
  have h1 := Q_pos c
  rw [I.vy s hs, I.vz s hs]
  refine ⟨rfl, ?_, ?_⟩
  · simp only [chart, Matrix.cons_val]; unfold Q at *; field_simp
  · simp only [chart, Matrix.cons_val]; unfold Q at *; field_simp

/-- from enclosures to closeness to the section -/
lemma nr_of {c : Cfg} {w : Fin 3 → ℝ} {y z e : ℝ} (hx : |w 0 - 1| ≤ 2 / 1000000000)
    (b1 : 2 ^ c.q / 10 ≤ y ∧ y ≤ 2 ^ c.q ∧ 2 ^ c.q / 10 ≤ z ∧ z ≤ 3 * 2 ^ c.q ∧
      -(28 / 10 * 2 ^ c.q) ≤ 2 * z - 6 * y)
    (hy : |2 ^ c.q * w 1 - y| ≤ e) (hz : |2 ^ c.q * w 2 - z| ≤ e) (he : 1000000000 * e ≤ 2 ^ c.q) : Nr w := by
  have hQ : (0 : ℝ) < 2 ^ c.q := by positivity
  generalize (2 : ℝ) ^ c.q = q at *
  obtain ⟨h1, h2, h3, h4, h5⟩ := b1
  have a1 := abs_le.1 hy
  have a2 := abs_le.1 hz
  refine ⟨hx.trans (by norm_num), ?_, ?_, ?_, ?_, ?_⟩
  all_goals refine le_of_mul_le_mul_left ?_ hQ; linarith

lemma chart_nr (I : Ini c b S) (hs : Sq s) : Nr (chart c b S s) := by
  obtain ⟨h0, h1, h2⟩ := chart_vals I hs
  exact nr_of (e := 0) (by rw [h0]; norm_num) (I.bd s hs) (by rw [h1]; simp) (by rw [h2]; simp)
    (by simp)

lemma chart_nonneg (I : Ini c b S) (hs : Sq s) (i : Fin 3) : 0 ≤ chart c b S s i := by
  have h := chart_nr I hs
  have hx := abs_le.1 h.x; have := h.y0; have := h.z0
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

lemma chart_enc {Φ} (C : CF Φ) (I : Ini c b S) (hs : Sq s) : Enc c Φ (chart c b S s) s S 0 := by
  obtain ⟨h0, h1, h2⟩ := chart_vals I hs
  refine ⟨?_, ?_, ?_⟩ <;> rw [C.F.zero]
  · rw [h0, I.vx s hs]; simp [Q]
  · rw [h1]; simp
  · rw [h2]; simp

/-- a run together with its end facts -/
structure Fin' (c : Cfg) (b : Bx) (S S' : St) (T : ℝ × ℝ → ℝ) (g : Crv) (B0 d ex : ℝ) : Prop where
  I : Ini c b S
  G : Good c S S' T
  hh : (1 : ℝ) / 1000000 ≤ 2 ^ 20 / 2 ^ c.h
  x : ∀ s, Sq s → |c.val s S'.x - 2 ^ c.q| + S'.e1 ≤ ex
  exb : 500000000 * ex ≤ 2 ^ c.q
  e2 : 1000000000 * (S'.e2 : ℝ) ≤ 2 ^ c.q
  e3 : 1000000000 * (S'.e3 : ℝ) ≤ 2 ^ c.q
  bd : ∀ s, Sq s → 2 ^ c.q / 10 ≤ c.val s S'.y ∧ c.val s S'.y ≤ 2 ^ c.q ∧ 2 ^ c.q / 10 ≤ c.val s S'.z ∧
      c.val s S'.z ≤ 3 * 2 ^ c.q ∧ -(28 / 10 * 2 ^ c.q) ≤ 2 * c.val s S'.z - 6 * c.val s S'.y
  st : ∃ r : ℝ, (∀ s, Sq s → |c.val s S'.z - gam g (2 ^ c.q) (c.val s S'.y)| ≤ r ∧
      |g.k * (c.val s S'.y - g.C) / 2 ^ c.q| ≤ 2) ∧
      r + S'.e3 + 7 * ex + (lp g.G).2 * g.k * (S'.e2 + 2 ^ c.q / 100000000000) / 2 ^ c.q + B0 ≤ d
  k : (g.k : ℝ) ≤ 1000000

lemma fin_of {c : Cfg} {b : Bx} {S S' : St} {T : ℝ × ℝ → ℝ} {g : Crv} {B0 d : ℕ} (I : Ini c b S)
    (G : Good c S S' T) (hh : 2 ^ c.h ≤ 2 ^ 20 * 1000000) (h : finOk c S' g B0 d = true) :
    Fin' c b S S' T g B0 d ((nv c.w c.UU (S'.x - 2 ^ c.q) + S'.e1 : ℕ)) := by
  have hc := I.hc
  simp only [finOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  refine ⟨I, G, ?_, ?_, by exact_mod_cast h6, by exact_mod_cast h7, by exact_mod_cast h8,
    fun s hs => bnd_sound hc hs h5, ⟨(strip c g S'.y S'.z).1, fun s hs => strip_sound hc hs h4, ?_⟩,
    by exact_mod_cast h9⟩
  · rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have : (2 : ℝ) ^ c.h ≤ 2 ^ 20 * 1000000 := by exact_mod_cast hh
    linarith
  · intro s hs
    have := Cfg.uu_abs hc hs h2 ((Cfg.rv hc hs h1).sub ((Rp.const _ (2 ^ c.q)).mono (Nat.zero_le _)
      (Nat.zero_le _) le_rfl)) (by rwa [abs_of_nonneg (by positivity)])
    push_cast at this ⊢
    linarith
  · have hQ : (0 : ℝ) < 2 ^ c.q := by positivity
    have a1 : ((lp g.G).2 : ℝ) * g.k * (S'.e2 + 2 ^ c.q / 100000000000) / 2 ^ c.q ≤
        (((lp g.G).2 * g.k * (S'.e2 + 2 ^ c.q / 100000000000 + 1)) / 2 ^ c.q : ℕ) + 1 := by
      have k1 := Nat.lt_div_mul_add (a := 2 ^ c.q) (b := 100000000000) (by norm_num)
      have k2 : (2 : ℝ) ^ c.q / 100000000000 ≤ ((2 ^ c.q / 100000000000 + 1 : ℕ) : ℝ) := by
        rw [div_le_iff₀ (by norm_num)]
        have : ((2 ^ c.q : ℕ) : ℝ) ≤ ((2 ^ c.q / 100000000000 * 100000000000 + 100000000000 : ℕ) : ℝ) := by
          exact_mod_cast k1.le
        push_cast at this ⊢
        linarith
      rw [div_le_iff₀ hQ]
      have k3 := Nat.lt_div_mul_add (a := (lp g.G).2 * g.k * (S'.e2 + 2 ^ c.q / 100000000000 + 1))
        (b := 2 ^ c.q) (by positivity)
      have k4 : (((lp g.G).2 * g.k * (S'.e2 + 2 ^ c.q / 100000000000 + 1) : ℕ) : ℝ) ≤
        (((lp g.G).2 * g.k * (S'.e2 + 2 ^ c.q / 100000000000 + 1) / 2 ^ c.q * 2 ^ c.q + 2 ^ c.q : ℕ) : ℝ) := by
          exact_mod_cast k3.le
      have k5 : ((lp g.G).2 : ℝ) * g.k * (S'.e2 + 2 ^ c.q / 100000000000) ≤
          (((lp g.G).2 * g.k * (S'.e2 + 2 ^ c.q / 100000000000 + 1) : ℕ) : ℝ) := by
        push_cast at k2 ⊢
        rw [add_assoc (S'.e2 : ℝ)]
        gcongr
      push_cast at k4 k5 ⊢
      linarith
    have h10' : (((strip c g S'.y S'.z).1 + S'.e3 + 7 * (nv c.w c.UU (S'.x - 2 ^ c.q) + S'.e1) +
      ((lp g.G).2 * g.k * (S'.e2 + 2 ^ c.q / 100000000000 + 1)) / 2 ^ c.q + 1 + B0 : ℕ) : ℝ) ≤ d := by
      exact_mod_cast h10
    push_cast at h10' a1 ⊢
    linarith

/-- the return time as a function on phase space -/
noncomputable def tm (Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (c : Cfg) (b : Bx) (S : St) (T : ℝ × ℝ → ℝ)
    (s : ℝ × ℝ) : ℝ := T s + th Φ (Φ (T s) (chart c b S s))

section
variable {S' : St} {T : ℝ × ℝ → ℝ} {g : Crv} {B0 d ex : ℝ} {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)}

lemma Fin'.arr (F : Fin' c b S S' T g B0 d ex) (C : CF Φ) (hs : Sq s) :
    Enc c Φ (chart c b S s) s S' (T s) ∧ 1 / 1000000 ≤ T s ∧
    (∀ σ ∈ Icc 0 (T s), Φ σ (chart c b S s) ∈ Box) ∧
    2 ^ c.q * |Φ (T s) (chart c b S s) 0 - 1| ≤ ex ∧ Nr (Φ (T s) (chart c b S s)) := by
  obtain ⟨h1, h2, h3⟩ := F.G.2 Φ C s hs _ (chart_nonneg F.I hs) 0 le_rfl (chart_enc C F.I hs)
  rw [zero_add] at h3
  have hQ : (0 : ℝ) < 2 ^ c.q := by positivity
  have h4 : 2 ^ c.q * |Φ (T s) (chart c b S s) 0 - 1| ≤ ex := by
    refine le_trans ?_ (F.x s hs)
    rw [← abs_of_pos hQ, ← abs_mul, abs_of_pos hQ]
    rw [show (2 : ℝ) ^ c.q * (Φ (T s) (chart c b S s) 0 - 1) = (c.val s S'.x - 2 ^ c.q) +
      (2 ^ c.q * Φ (T s) (chart c b S s) 0 - c.val s S'.x) by ring]
    exact (abs_add_le _ _).trans (by linarith [h3.x])
  have h5 : 1 / 1000000 ≤ T s := F.hh.trans h1
  refine ⟨h3, h5, fun σ hσ => by simpa using h2 σ hσ, h4, ?_⟩
  refine nr_of (e := max S'.e2 S'.e3) ?_ (F.bd s hs) (h3.y.trans (le_max_left _ _))
    (h3.z.trans (le_max_right _ _)) ?_
  · refine le_of_mul_le_mul_left ?_ hQ
    have := F.exb
    linarith
  · rw [mul_max_of_nonneg _ _ (by norm_num)]
    exact max_le F.e2 F.e3

lemma Fin'.contT (F : Fin' c b S S' T g B0 d ex) (C : CF Φ) :
    ContinuousOn (tm Φ c b S T) {s | Sq s} := by
  have h1 : Continuous fun s => Φ (T s) (chart c b S s) := C.F.cont' F.G.1 (chart_cont c b S)
  exact F.G.1.continuousOn.add (th_cont C h1.continuousOn fun s hs => (F.arr C hs).2.2.2.2)

lemma Fin'.land (F : Fin' c b S S' T g B0 d ex) (C : CF Φ) (hs : Sq s) :
    0 < tm Φ c b S T s ∧ (∀ σ ∈ Icc 0 (tm Φ c b S T s), Φ σ (chart c b S s) ∈ Box) ∧
    Φ (tm Φ c b S T s) (chart c b S s) 0 = 1 ∧
    |2 ^ c.q * Φ (tm Φ c b S T s) (chart c b S s) 1 - c.val s S'.y| ≤ S'.e2 + 2 ^ c.q / 100000000000 ∧
    |2 ^ c.q * Φ (tm Φ c b S T s) (chart c b S s) 2 - c.val s S'.z| ≤ S'.e3 + 7 * ex := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := F.arr C hs
  obtain ⟨k1, k2, k3⟩ := th_spec C h5
  have hQ : (0 : ℝ) < 2 ^ c.q := by positivity
  have k4 := h5.shift C k2
  have hx := h5.x
  have hadd : Φ (tm Φ c b S T s) (chart c b S s) = Φ (th Φ (Φ (T s) (chart c b S s))) (Φ (T s) (chart c b S s)) := by
    unfold tm; rw [add_comm, C.F.add]
  have hr := abs_le.1 k2
  unfold rh at hr
  refine ⟨by unfold tm; linarith, ?_, by rw [hadd]; exact k3, ?_, ?_⟩
  · intro σ hσ
    by_cases h6 : σ ≤ T s
    · exact h3 σ ⟨hσ.1, h6⟩
    · have h7 : |σ - T s| ≤ rh := by
        have := hσ.2
        unfold tm at this
        unfold rh
        exact abs_le.2 ⟨by linarith, by linarith⟩
      have := (h5.near C h7).1
      rwa [← C.F.add, sub_add_cancel] at this
  · rw [hadd]
    have ey := h1.y
    generalize Φ (T s) (chart c b S s) = w at *
    rw [show 2 ^ c.q * Φ (th Φ w) w 1 - c.val s S'.y = (2 ^ c.q * w 1 - c.val s S'.y) +
      2 ^ c.q * (Φ (th Φ w) w 1 - w 1) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · exact ey
    · rw [abs_mul, abs_of_pos hQ, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left (k4.1.trans ?_) hQ.le
      norm_num
      linarith
  · rw [hadd]
    have ez := h1.z
    generalize Φ (T s) (chart c b S s) = w at *
    rw [show 2 ^ c.q * Φ (th Φ w) w 2 - c.val s S'.z = (2 ^ c.q * w 2 - c.val s S'.z) +
      2 ^ c.q * (Φ (th Φ w) w 2 - w 2) by ring]
    refine (abs_add_le _ _).trans (add_le_add ez ?_)
    rw [abs_mul, abs_of_pos hQ]
    have a1 : |Φ (th Φ w) w 2 - w 2| ≤ 7 * |w 0 - 1| := by
      have := abs_nonneg (w 0 - 1)
      linarith [k4.2]
    calc 2 ^ c.q * |Φ (th Φ w) w 2 - w 2| ≤ 2 ^ c.q * (7 * |w 0 - 1|) := by gcongr
      _ = 7 * (2 ^ c.q * |w 0 - 1|) := by ring
      _ ≤ 7 * ex := by gcongr

/-- the return time on the starting box -/
noncomputable def rt (Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (c : Cfg) (b : Bx) (S : St) (T : ℝ × ℝ → ℝ)
    (p : Fin 3 → ℝ) : ℝ := tm Φ c b S T (inv c b S p)

def bset (c : Cfg) (b : Bx) (S : St) : Set (Fin 3 → ℝ) := chart c b S '' {s | Sq s}

lemma Fin'.pc (F : Fin' c b S S' T g B0 d ex) (C : CF Φ) :
    Pc Φ Box (fun p => p 0 - 1) rh (bset c b S) (rt Φ c b S T) where
  cpt := Sq_compact.image (chart_cont c b S)
  cont := (F.contT C).comp (inv_cont c b S).continuousOn (by
    rintro _ ⟨s, hs, rfl⟩
    rw [inv_chart F.I]; exact hs)
  pos := by
    rintro _ ⟨s, hs, rfl⟩
    unfold rt; rw [inv_chart F.I]; exact (F.land C hs).1
  seg := by
    rintro _ ⟨s, hs, rfl⟩
    unfold rt; rw [inv_chart F.I]; exact (F.land C hs).2.1
  h0 := by
    rintro _ ⟨s, hs, rfl⟩
    exact sub_self _
  tr := by
    rintro _ ⟨s, hs, rfl⟩ t ht h
    have := (chart_nr F.I hs).mono C (s := 0) (by unfold rh; norm_num) ht
    rw [C.F.zero, sub_eq_zero.1 h, show chart c b S s 0 = 1 from rfl, sub_self, abs_zero, mul_zero,
      sub_zero] at this
    exact abs_nonpos_iff.1 this

/-- a run links its starting box to a target box -/
lemma Fin'.link (F : Fin' c b S S' T g B0 d ex) (C : CF Φ) {c' : Cfg} {b' : Bx} {S1 : St}
    (I' : Ini c' b' S1) (hq : c'.q = c.q) (hd : d ≤ b'.dI)
    (hB : ∀ s, Sq s → |c'.val s (b'.z' c' S1) - gam g (2 ^ c'.q) (c'.val s S1.y)| ≤ B0 ∧
      |g.k * (c'.val s S1.y - g.C) / 2 ^ c'.q| ≤ 2)
    (hcov : (∀ s, Sq s → (s.1 = -1 → c.val s S'.y + (S'.e2 + 2 ^ c.q / 100000000000) ≤ b'.cI - b'.rI) ∧
        (s.1 = 1 → b'.cI + b'.rI ≤ c.val s S'.y - (S'.e2 + 2 ^ c.q / 100000000000))) ∨
      (∀ s, Sq s → (s.1 = 1 → c.val s S'.y + (S'.e2 + 2 ^ c.q / 100000000000) ≤ b'.cI - b'.rI) ∧
        (s.1 = -1 → b'.cI + b'.rI ≤ c.val s S'.y - (S'.e2 + 2 ^ c.q / 100000000000)))) :
    Link Φ (chart c b S) (chart c' b' S1) (bset c b S) (rt Φ c b S T) := by
  have hQ : (0 : ℝ) < 2 ^ c.q := by positivity
  have hQ' : Q c' = 2 ^ c.q := by unfold Q; rw [hq]
  have hr := I'.r
  have hdI := I'.d
  have e1 : |(-1 : ℝ)| ≤ 1 := by norm_num
  have e2 : |(1 : ℝ)| ≤ 1 := by norm_num
  have hhi : ∀ s, Sq s → b'.cI + b'.rI ≤ c.val s S'.y - (S'.e2 + 2 ^ c.q / 100000000000) →
      1 ≤ (inv c' b' S1 (Φ (tm Φ c b S T s) (chart c b S s))).1 := by
    intro s hs h
    have := abs_le.1 (F.land C hs).2.2.2.1
    simp only [inv, hQ']
    rw [le_div_iff₀ hr]
    linarith
  have hlo : ∀ s, Sq s → c.val s S'.y + (S'.e2 + 2 ^ c.q / 100000000000) ≤ b'.cI - b'.rI →
      (inv c' b' S1 (Φ (tm Φ c b S T s) (chart c b S s))).1 ≤ -1 := by
    intro s hs h
    have := abs_le.1 (F.land C hs).2.2.2.1
    simp only [inv, hQ']
    rw [div_le_iff₀ hr]
    linarith
  refine link_of_map (fun s => inv c' b' S1 (Φ (tm Φ c b S T s) (chart c b S s))) ?_ ?_ ?_ ?_
  · exact (inv_cont c' b' S1).comp_continuousOn
      (C.F.contOn (F.contT C) (chart_cont c b S).continuousOn)
  · exact fun s h1 h2 => ⟨s, ⟨h1, h2⟩, rfl⟩
  · intro s h1 h2 h3
    have hs : Sq s := ⟨h1, h2⟩
    obtain ⟨-, -, l0, l1, l2⟩ := F.land C hs
    refine ⟨?_, by unfold rt; rw [inv_chart F.I]; exact (chart_inv I' l0).symm⟩
    obtain ⟨r, st, hsum⟩ := F.st
    obtain ⟨m1, m2⟩ := st s hs
    generalize Φ (tm Φ c b S T s) (chart c b S s) = p at *
    set σ := (Q c' * p 1 - b'.cI) / b'.rI with hσ
    have hsσ : Sq (σ, 0) := ⟨h3, by simp⟩
    obtain ⟨n1, n2⟩ := hB _ hsσ
    rw [I'.vz' _ hsσ] at n1
    have hy : c'.val (σ, 0) S1.y = 2 ^ c.q * p 1 := by
      rw [I'.vy _ hsσ, hσ, hQ']; field_simp; ring
    rw [hy, hq] at n1 n2
    -- Lipschitz estimate along the curve
    have hE : (0 : ℝ) ≤ S'.e2 + 2 ^ c.q / 100000000000 := by positivity
    have L1 : |gam g (2 ^ c.q) (2 ^ c.q * p 1) - gam g (2 ^ c.q) (c.val s S'.y)| ≤
        (lp g.G).2 * g.k * (S'.e2 + 2 ^ c.q / 100000000000) / 2 ^ c.q := by
      unfold gam
      refine ((lp_sound (n2.trans (by norm_num)) (m2.trans (by norm_num)) g.G).2.2).trans ?_
      rw [show (g.k : ℝ) * (2 ^ c.q * p 1 - g.C) / 2 ^ c.q - g.k * (c.val s S'.y - g.C) / 2 ^ c.q =
        g.k * (2 ^ c.q * p 1 - c.val s S'.y) / 2 ^ c.q by ring, abs_div, abs_mul, abs_of_pos hQ,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ g.k), mul_div_assoc, mul_div_assoc, mul_assoc]
      gcongr
    show |(Q c' * p 2 - c'.v0 (b'.z' c' S1) σ) / b'.dI| ≤ 1
    rw [abs_div, abs_of_pos hdI, div_le_one hdI, hQ']
    refine le_trans ?_ hd
    refine le_trans ?_ hsum
    rw [abs_le] at *
    constructor <;> linarith [l2.1, l2.2, m1.1, m1.2, n1.1, n1.2, L1.1, L1.2]
  · rcases hcov with h | h
    · exact Or.inl fun y hy => ⟨hlo (-1, y) ⟨e1, hy⟩ ((h _ ⟨e1, hy⟩).1 rfl),
        hhi (1, y) ⟨e2, hy⟩ ((h _ ⟨e2, hy⟩).2 rfl)⟩
    · exact Or.inr fun y hy => ⟨hlo (1, y) ⟨e2, hy⟩ ((h _ ⟨e2, hy⟩).1 rfl),
        hhi (-1, y) ⟨e1, hy⟩ ((h _ ⟨e1, hy⟩).2 rfl)⟩
end

/-- packaged version for the data -/
theorem link_of {Φ} (C : CF Φ) {c c' : Cfg} {b b' : Bx} {S S' S1 : St} {g : Crv} {B0 : ℕ} (hc : cfgOk c = true)
    (hc' : cfgOk c' = true) (h1 : iniOk c b S = true) (h2 : iniOk c' b' S1 = true) (hq : c'.q = c.q)
    (hh : 2 ^ c.h ≤ 2 ^ 20 * 1000000) {T : ℝ × ℝ → ℝ} (hG : Good c S S' T) (h3 : finOk c S' g B0 b'.dI = true)
    (h4 : cmpt c' b' S1 g B0 = true) (h5 : cov c S' b' = true) :
    Link Φ (chart c b S) (chart c' b' S1) (bset c b S) (rt Φ c b S T) := by
  have hC := cfgOk_spec hc
  have hC' := cfgOk_spec hc'
  have I := ini_of hC h1
  have I' := ini_of hC' h2
  have F := fin_of I hG hh h3
  refine F.link C I' hq le_rfl ?_ ?_
  · intro s hs
    simp only [cmpt, Bool.and_eq_true, decide_eq_true_eq] at h4
    have := strip_sound hC' hs h4.1
    exact ⟨this.1.trans (by exact_mod_cast h4.2), this.2⟩
  · simp only [cov, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h5
    obtain ⟨⟨k1, k2⟩, h5⟩ := h5
    have mg : (S'.e2 + 2 ^ c.q / 100000000000 : ℝ) ≤ ((S'.e2 + 2 ^ c.q / 100000000000 + 1 : ℤ) : ℝ) := by
      have : (2 : ℤ) ^ c.q < (2 ^ c.q / 100000000000 + 1) * 100000000000 :=
        Int.lt_ediv_add_one_mul_self _ (by norm_num)
      have h6 : ((2 ^ c.q : ℤ) : ℝ) ≤ (((2 ^ c.q / 100000000000 + 1) * 100000000000 : ℤ) : ℝ) := by
        exact_mod_cast this.le
      rw [add_assoc]
      push_cast at h6 ⊢
      rw [add_le_add_iff_left, div_le_iff₀ (by norm_num)]
      exact h6
    have P : ∀ s, Sq s → s.1 = 1 → |c.val s S'.y - (edge c S'.y 1).1| ≤ (edge c S'.y 1).2.1 :=
      fun s hs h => edge_sound hC hs k1 (by simpa using h) (by simp)
    have N : ∀ s, Sq s → s.1 = -1 → |c.val s S'.y - (edge c S'.y (-1)).1| ≤ (edge c S'.y (-1)).2.1 :=
      fun s hs h => edge_sound hC hs k2 (by simpa using h) (by simp)
    rcases h5 with ⟨j1, j2⟩ | ⟨j1, j2⟩
    · left
      have j1' := (Int.cast_le (R := ℝ)).2 j1
      have j2' := (Int.cast_le (R := ℝ)).2 j2
      rw [Int.cast_add] at j1'
      rw [Int.cast_sub _ (_ + _)] at j2'
      push_cast at j1' j2' mg
      refine fun s hs => ⟨fun h => ?_, fun h => ?_⟩
      · have := abs_le.1 (N s hs h); linarith
      · have := abs_le.1 (P s hs h); linarith
    · right
      have j1' := (Int.cast_le (R := ℝ)).2 j1
      have j2' := (Int.cast_le (R := ℝ)).2 j2
      push_cast at j1' j2' mg
      refine fun s hs => ⟨fun h => ?_, fun h => ?_⟩
      · have := abs_le.1 (P s hs h); linarith
      · have := abs_le.1 (N s hs h); linarith
end Chem

namespace Chem
open Set OMA.S_chem_chaos_fewest_reactions

/-- the network `2X → 6X + Z`, `X + Y → 2Y`, `Z → X`, `Y → ∅` -/
noncomputable def net : List Reaction :=
  [⟨![2, 0, 0], ![6, 0, 1], 1 / 4⟩, ⟨![1, 1, 0], ![0, 2, 0], 3 / 2⟩,
    ⟨![0, 0, 1], ![1, 0, 0], 1 / 2⟩, ⟨![0, 1, 0], ![0, 0, 0], 3 / 2⟩]

lemma net_field (v : Fin 3 → ℝ) : field net v = pf3 (v 0) (v 1) (v 2) := by
  ext i
  fin_cases i <;> simp [field, net, pf3, Fin.prod_univ_three] <;> ring

lemma chaotic_of {Φ} (C : CF Φ) (h : 0 < Dynamics.coverEntropy (Φ 1) (Kinv Φ Box)) : Chaotic (field net) := by
  have hB : IsCompact Box := isCompact_Icc
  have hK : ∀ v ∈ Kinv Φ Box, ∀ t, Φ t v ∈ Box := fun v hv t => hv t
  refine ⟨Kinv Φ Box, Φ, Kinv_compact C.F hB, fun v hv i => ?_, fun v hv => ⟨C.F.zero v, fun t => ⟨?_, ?_⟩⟩, h⟩
  · have := hK v hv 0
    rw [C.F.zero] at this
    exact (mem_Box.1 this i).1
  · intro s; rw [← C.F.add]; exact hv _
  · rw [net_field, ← cfld_eq (hK v hv t)]; exact C.der v t

lemma not_main (h : Chaotic (field net)) : ¬ (type_of% @OMA.S_chem_chaos_fewest_reactions.main) := by
  intro H
  refine H net ?_ (Or.inr (Or.inr ?_)) h
  · intro r hr
    simp only [net, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩
  · refine ⟨rfl, ?_⟩
    simp [net, List.filter, Fin.sum_univ_three]

/-- one run of the chain, with everything that is checked by computation -/
structure RunOk (c : Cfg) (b : Bx) (S S' : St) : Prop where
  k : cfgOk c = true
  i : iniOk c b S = true
  h : 2 ^ c.h ≤ 2 ^ 20 * 1000000
  g : Goes c S S'

/-- arrow between two boxes -/
structure ArOk (c : Cfg) (S' : St) (c' : Cfg) (b' : Bx) (S1 : St) (g : Crv) (B0 : ℕ) : Prop where
  q : c'.q = c.q
  f : finOk c S' g B0 b'.dI = true
  m : cmpt c' b' S1 g B0 = true
  v : cov c S' b' = true

lemma pc_of {Φ} (C : CF Φ) {c : Cfg} {b : Bx} {S S' : St} (R : RunOk c b S S') {T : ℝ × ℝ → ℝ}
    (hT : Good c S S' T) {g : Crv} {B0 d : ℕ} (f : finOk c S' g B0 d = true) :
    Pc Φ Box (fun p => p 0 - 1) rh (bset c b S) (rt Φ c b S T) :=
  (fin_of (ini_of (cfgOk_spec R.k) R.i) hT R.h f).pc C

lemma disj_of {c c' : Cfg} {b b' : Bx} {S S1 : St} (I : Ini c b S) (I' : Ini c' b' S1) (hq : c'.q = c.q)
    (h : b.cI + b.rI < b'.cI - b'.rI) : Disjoint (bset c b S) (bset c' b' S1) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨s, hs, rfl⟩ ⟨s', hs', he⟩
  have h1 := congrFun he 1
  have hQ := Q_pos c
  have hQ' : Q c' = Q c := by unfold Q; rw [hq]
  simp only [chart, Matrix.cons_val, hQ'] at h1
  rw [div_left_inj' hQ.ne'] at h1
  have h2 : (b.cI : ℝ) + b.rI < b'.cI - b'.rI := by exact_mod_cast h
  have h3 := abs_le.1 hs.1
  have h4 := abs_le.1 hs'.1
  nlinarith [I.r, I'.r]

theorem from_data {cA0 cA1 cB0 cB1 cB2 cB3 : Cfg} {bA0 bA1 bB0 bB1 bB2 bB3 : Bx}
    {sA0 sA1 sB0 sB1 sB2 sB3 eA0 eA1 eB0 eB1 eB2 eB3 : St} {gH gA1 gB1 gB2 gB3 : Crv} {B0 : ℕ}
    (A0 : RunOk cA0 bA0 sA0 eA0) (A1 : RunOk cA1 bA1 sA1 eA1) (B0' : RunOk cB0 bB0 sB0 eB0)
    (B1 : RunOk cB1 bB1 sB1 eB1) (B2 : RunOk cB2 bB2 sB2 eB2) (B3 : RunOk cB3 bB3 sB3 eB3)
    (l1 : ArOk cA0 eA0 cA1 bA1 sA1 gA1 B0) (l2 : ArOk cA1 eA1 cA0 bA0 sA0 gH B0)
    (l3 : ArOk cA1 eA1 cB0 bB0 sB0 gH B0) (l4 : ArOk cB0 eB0 cB1 bB1 sB1 gB1 B0)
    (l5 : ArOk cB1 eB1 cB2 bB2 sB2 gB2 B0) (l6 : ArOk cB2 eB2 cB3 bB3 sB3 gB3 B0)
    (l7 : ArOk cB3 eB3 cA0 bA0 sA0 gH B0) (l8 : ArOk cB3 eB3 cB0 bB0 sB0 gH B0)
    (hq : cB0.q = cA0.q) (hd : bA0.cI + bA0.rI < bB0.cI - bB0.rI) :
    ¬ (type_of% @OMA.S_chem_chaos_fewest_reactions.main) := by
  obtain ⟨Φ, C⟩ := exists_CF
  obtain ⟨T1, g1⟩ := A0.g
  obtain ⟨T2, g2⟩ := A1.g
  obtain ⟨T3, g3⟩ := B0'.g
  obtain ⟨T4, g4⟩ := B1.g
  obtain ⟨T5, g5⟩ := B2.g
  obtain ⟨T6, g6⟩ := B3.g
  refine not_main (chaotic_of C ?_)
  refine chain_ent C.F isCompact_Icc (η := rh) (by unfold rh; norm_num) (pc_of C A0 g1 l1.f)
    (pc_of C A1 g2 l2.f) (pc_of C B0' g3 l4.f) (pc_of C B1 g4 l5.f) (pc_of C B2 g5 l6.f)
    (pc_of C B3 g6 l7.f)
    (disj_of (ini_of (cfgOk_spec A0.k) A0.i) (ini_of (cfgOk_spec B0'.k) B0'.i) hq hd)
    (link_of C A0.k A1.k A0.i A1.i l1.q A0.h g1 l1.f l1.m l1.v)
    (link_of C A1.k A0.k A1.i A0.i l2.q A1.h g2 l2.f l2.m l2.v)
    (link_of C A1.k B0'.k A1.i B0'.i l3.q A1.h g2 l3.f l3.m l3.v)
    (link_of C B0'.k B1.k B0'.i B1.i l4.q B0'.h g3 l4.f l4.m l4.v)
    (link_of C B1.k B2.k B1.i B2.i l5.q B1.h g4 l5.f l5.m l5.v)
    (link_of C B2.k B3.k B2.i B3.i l6.q B2.h g5 l6.f l6.m l6.v)
    (link_of C B3.k A0.k B3.i A0.i l7.q B3.h g6 l7.f l7.m l7.v)
    (link_of C B3.k B0'.k B3.i B0'.i l8.q B3.h g6 l8.f l8.m l8.v)
end Chem

namespace Chem
set_option maxRecDepth 100000 in
def cfgA0 : Cfg := ⟨256,69,6,232,100,38,24,28,2,12,1⟩
set_option maxRecDepth 100000 in
def stA0_0 : St := ⟨pk2 256 69 [[1267650600228229401496703205376],[],[]],pk2 256 69 [[884858485235904214688153468928,32790333642063712471694180352],[],[]],pk2 256 69 [[1347936969586230631294336850905,37992368999022941483542342767,-422395686418350838752386729,-26151558949782594621847353,-1446358266766224438291842,-86330466959860000086639,-5594704067443084818690,-375304316462944835659,-25905385933662116227,-1932051604973920175,-176391750953780632,49280680431125823,-30458824677034256,8335745723351266,-1412394990984368,131632162939109,-5395337505497],[12676506002282294280192],[]],0,0,4096⟩
set_option maxRecDepth 100000 in
def stA0_1 : St := ⟨pk2 256 69 [[1690439654030627281956080405717,-41261359284126302347435969972,1699934518797374463555049607,-57698040354622560383034702,1502416742817922420844715,-68603871090384961082019,2016848753715163116356,-29272006628599192605,-1615935118025749668588,-4020381977562838745,1289511315998139624813,-124118010388744437368,-382057852434512949189,66116698202508980095,-5442366228778336391,367400521219027507,-20576590056605854,1091201412224188,-49397257376113,2815255600109,-1136772071136,-70531935459,362827228840,-4628097595,-56464750968,5008396199,182000165,-72839428,9241478],[3012904484438044334779,4041344490393834971,-2062145290929042543,-2426359781588689948,763690016620734566,-64862955118390275,4597559584872947,-262374688288073,-3290219620782,-1983950433485,13761532710258,-333196021240,-4126260020995,411217369043,-25881816587,680446889,93021832,4920279,-1476372,224152,-26224,-460,2739,800,-232,204,259,219,261],[32188357175865,-5379623109069,21302209924,-50198321960,5836439321,-297588146,21840916,359502,63601,-5318,-11245,-31,4423,-33,110,252,228,265,235,253,265,229,269,230,259,257,231,218,256]],pk2 256 69 [[2339994576034580674330530959988,-157821590092130174985762703440,9898164510500190896084408000,-521607341837405000469357399,23585684418907075859992222,-1091821275792271514269810,42266952660376456429855,-2152498266501378284885,1137741795689872861249,5211645043786884675,-856893080544905242057,76895052350131957965,253401795845241962810,-42218495868728377318,3801718423486365177,-267354295041171159,15779257604255622,-852035041776116,45205427157997,-1958843403254,-1923831382562,146983772353,682972847574,-110158802017,-94073771853,23682082269,-2976132572,285913599,-22825999],[11536049099689865669778,-488525803339103247615,23348605934624311266,404385356976438579,-463348655690267777,39786989442562117,-3478306191956782,176433544019351,606567367257,1435196268168,-10322933657862,213023274590,3092298092841,-293520435780,17902325809,-2276074812,534740392,-68215516,6779845,-548582,9221,-1983,10509,-1116,-1483,281,-31,16,-2],[-24502095990457,3107584523139,-36172740492,40145548669,-3829865565,280046992,-16744165,3031821,-289390,39753,-90251,8053,25947,-4167,181,-32,31,0,11,5,-5,15,1,18,-5,-2,-3,67,-6]],pk2 256 69 [[1337750602936256320784206180065,-35182454491224623826548057696,3003817348305468325361517115,-123896779651424104044792145,7086653045496982541584276,-211461112560878306494528,16651647984439760448752,-86367177114917926570,-42135969606714936580,-23962661971658093358,74366750034422511993,12922034882531669523,-22445897863846171536,-2154668446617051121,-7240566939882143,-745495682025484,-228905522810997,-283104672042,-152226262879,12946073981,-533206937153,25270254364,181008093402,-24126018351,-25857427676,5589089727,-541964055,42335432,-2733147],[9113836224828418476669,-82386459493569832934,7771431597874286081,-696136201765895467,-13826477223129025,-71204118967052,41216860850487,-544769792154,-2037967242262,-403075211297,1830179674519,140903093732,-553251732165,34395122,-1056534344,-272721458,121056303,-12533754,1030982,-67330,-2196,-358,2155,-145,-320,54,-10,3,5],[9554106001419,-55952485938,-44747312601,-8774369765,51756151,2461075,715712,631898,-55390,5228,-14254,1923,4160,-858,8,1,9,8,7,9,2,4,6,4,5,-1,-1,22]],383355402008372442,383355402008372442,85356476228426677⟩
set_option maxRecDepth 100000 in
def stA0_2 : St := ⟨pk2 256 69 [[463391973837865010181687357921,31309891746324337263014275570,1841888579686403222606538761,849712141229829889280450,-2848544707825006169089608,-63003070656703540327396,8648003178137034651490,603130572692520426803,-10737318259953961070,-9298232652078717308,7122078380011202691,3159758364399953740,-2131117248977295621,-2700471852139010,6182050557532139,559916088944464,-6230060049033,-2919448483504,-10354308071,5260336081,-7254917427,564723677,1427287321,52762274,-7936755,-1021448,-4744,5330,223],[-1220074104201318980666,-370454581815774507955,-26439903830377316819,-46238914805841262,78281312819161912,7406960337017825,325124299878589,-4064576074790,-369565926414,-276720697203,15798247068,132049654007,12388401375,149554893,-167500319,-23885517,-662312,75862,5951,-120,-52,-57,-67,-67,-66,-67,-65,-63,-69],[14893643813114,3861357623332,242380662806,-4648160254,-2180486613,-229074743,-11162587,-31150,24117,2385,-301,-969,-147,-62,-57,-66,-68,-68,-65,-65,-67,-62,-66,-66,-66,-62,-59,-72,-65]],pk2 256 69 [[895843842874490585412037542837,18600198336183870613915386527,2198069906011284471563715996,-203293376914921622815205734,1706819981414021887775719,160747068112794408847417,15723202147603683796532,-1032224263736812382516,26232896417325889634,224673155242548110891,-38138838435944921119,-80242423690102457805,4509519510117068706,9141292735645204,27951889234150854,-1876348690478133,-37860297129406,2095981911694,364333066680,-22676169481,-20219292506,5694025066,3460458045,-593126737,13607321,-590456,240307,-6427,-699],[1705846118849944213118,-453967280529653393710,8025951683128980002,1868989238350902260,240757169372641697,2146133895698089,-584425146012125,1526444372418,3103307573185,867252203895,-136237930665,-256872227414,16291247609,-6078808638,-150206193,9806322,2841824,68676,-10098,-580,-97,23,46,24,13,26,22,11,34],[27329296877921,-22403604561,-178159691901,-46349575189,-2993880239,25071713,16046244,856973,-13918,663,-1869,-1170,568,50,40,27,15,36,25,30,36,21,33,19,28,25,20,8,29]],pk2 256 69 [[723327898527123892098656386882,-109763899877777137352699957,1819958261029169785123507182,-94083976825402981134341821,2669847198860727400225915,-35421569143452457734093,4803806620175711149321,-188759380616151719372,38801640049593449771,82937595363804776273,-14272591817082870163,-29877978916584915542,1668711086288730765,-52213604295181880,7654744529695131,-332600744791352,-688273177625,-168000748572,41408557091,-3299075521,-3839813383,935200249,699040786,-83466359,2053464,-193515,23171,13,-92],[3742896478245379558551,-197862984429390980314,2198815903232635247,115595386509840522,66786105744799474,2234931668175338,-42987599282229,1420334688635,796468892865,579248296585,-86053277395,-194306665313,8828634016,-1141869257,-24858234,-1028541,293414,19880,-349,-156,-78,-46,-40,-39,-45,-41,-48,-49,-42],[14926951539205,-23904315591,-25383496876,-10432669309,-898295780,-26084709,1130704,137567,3070,798,-532,-476,73,-36,-43,-38,-46,-39,-41,-40,-41,-43,-38,-44,-41,-44,-43,-44,-45]],13047601845049884673,16755465260000584321,2905130098311888385⟩
set_option maxRecDepth 100000 in
def stA0_3 : St := ⟨pk2 256 69 [[1053936427180685519991059136139,7172314372878400983448017660,466762106719794470040690021,-9291370500547529534346104,-199857315812706345608315,33702565278656390489301,-540288040936246583956,38855431798136207055,3982503805072154447,-23017071692991474834,198518721291784661,8830768220459268464,-117776873660670066,-10379336320915373,-1791310700447831,93513726407570,-2130202474601,-485126120955,52692688946,-1307111930,-580681169,18614404,73163900,-1331891,-110867,-22021,1383,-258,-323],[-31985092394631325456,-101704291633299107055,-6124108479187026946,152024471821051425,-250526019650502966,-15412386128472962,1516873996237255,8595037986058,-6263382432935,56534489923,6362491322,2118205320,1445400422,285118255,32820030,-5297176,-178173,28285,-586,-371,-340,-300,-325,-399,-334,-367,-342,-332,-390],[13942498212873,5487220526074,-245343330434,-17905816749,5545588464,101904116,-29952226,-168004,144485,4539,-1148,-200,-234,-359,-360,-376,-377,-387,-389,-371,-374,-380,-376,-343,-396,-343,-377,-384,-388]],pk2 256 69 [[223132950104813987105246085250,19342683769036140357688684952,1995253642551283057719758275,24848614753072291110107298,46133015454820234935633,-127539443662491536717925,5889306994549951856812,553121570420523908684,5666908900811355617,1922994406817230772,177037379071791060,-604267164221083142,-34173865681949663,-1912660350202943,86006546352621,27683509602315,-577122650260,-27496240227,-3282166242,431925289,-36467191,-6547702,13073563,957206,89030,-5048,-345,-158,-142],[239580179149687713225,-298544637048522123428,-27097578504046412027,-1345635128338911009,43674516010473991,6401525262373856,-8473767267320,-11869804767624,-19287650111,68444049396,1351585874,-713545349,535221973,15919057,-4488958,-1221127,-127995,-4409,-36,-138,-145,-142,-136,-149,-152,-143,-144,-150,-155],[12619850154252,2691967735855,379791531296,19884651666,-779049565,-127899325,-4224596,111951,2588,-687,-197,-143,-136,-149,-137,-149,-154,-149,-150,-150,-143,-154,-152,-143,-149,-146,-147,-154,-148]],pk2 256 69 [[403705043503496038178600944804,8258045608413701538845052605,1219751623282019929821410914,-31920512316556033612014405,790140257573433986195412,-16954836073905203233609,2238541115878252779174,80674244904556547033,2690160034113509461,-214792797079029670,68763748909445069,208392000143427897,-16947490885787128,-3064293897126104,-119631768185465,25173859168762,-1255822800756,-56531561268,7054729939,-50011355,-126137182,1573598,19574458,-91632,-2508,-5585,122,-143,-150],[1356584287017069443366,-170622413339935512182,-6308968447061340680,-147099849405754670,-5454190845478694,151254441496740,121347365150402,1224642637216,-672214287704,53684064993,1010900180,-7651223080,444235138,11143852,1389635,-1246484,-64527,5202,-169,-161,-153,-147,-142,-154,-152,-150,-153,-152,-158],[10082216937642,1258000754762,59298351723,894477803,428301225,-8603848,-4924691,46029,21807,409,-314,-141,-126,-153,-150,-154,-153,-154,-156,-155,-152,-157,-153,-149,-157,-150,-155,-157,-158]],383308785582048386911,232455816256300828391,66629847493754504756⟩
set_option maxRecDepth 100000 in
def stA0_4 : St := ⟨pk2 256 69 [[1267650600228497100270679649030,564111532310842094,2022951150398130720,168160931224686871,203706804359646646,-1860863328939434006,1642260738645801952,-1186491464387231551,-1493060490003758236,-22931876234174409,-177495016876383641,90309795233609268,-17104996892852906,6196024583677337,-1293322833744642,153320934817998,-6535510418440,-668274182280,98686804002,-2373283165,-357075300,28967193,199448,-119296,4867,-415,-312,-305,-413],[-125210067144792068,-906305039494352082,-961159694857849898,532638650331407476,-381209324306234773,-20135628959693752,2681917870112059,-6193765317079,-11385249569025,280608475150,20749725983,-2076480121,-27484882,-10677221,8748351,-1935136,195154,-3165,-1657,-308,-454,-397,-434,-538,-441,-496,-460,-443,-524],[16446301196679,6808347540137,-541393704701,-29235673759,9210498796,45878673,-55602678,627610,278171,4037,-1937,-421,-374,-461,-487,-501,-506,-518,-524,-494,-506,-508,-507,-458,-536,-458,-512,-516,-528]],pk2 256 69 [[216567529891170458554860251281,19107648947133905102563998162,1980065254601276914900062126,27163436326650494595710152,113159184033645959685767,-128033860128678829576845,5611366740919799390550,555724229494641154686,6533990143587093335,299709527746256419,80473297404912008,9226284665080080,-1413247324637065,739229898454299,-160687201645649,20605431484813,-1076640225893,1554574579,-2531271508,333885708,35000900,-1370934,-77270,1840,289,-230,-159,-164,-182],[232813958283885481861,-294125690687022667758,-27250272949621324343,-1391659910102840453,22968779418850991,4221440434634795,-76252280017981,-10533715457885,252637542827,43969102766,477134325,12126914,-25611793,7582008,-481953,7826,-4172,28,-7,-187,-182,-178,-171,-191,-188,-184,-183,-186,-197],[13110328801224,3035939343469,388432878892,20211123832,-573536489,-84781779,-948763,-19954,-13817,174,-89,-182,-182,-189,-176,-189,-195,-192,-191,-193,-185,-198,-193,-183,-192,-187,-190,-199,-191]],pk2 256 69 [[416892372518760415354425326326,7541402018226968097312576557,1115872010218131685253471056,-26104663262357160551970748,679160545855812753392432,-24781235296100624930881,2432514205284679032737,94619673247279466255,350263236380957786,292099223453501813,20435742683046328,15335781383084269,-5037234815895963,1715689806893795,-344751745903008,39933415126395,-1896479184312,-93125183294,14933892514,-275071571,-52119410,4418164,16229,-20118,894,-207,-158,-162,-176],[1210344131164614626106,-152637698181706456756,-6215391235853032402,-146271963314575947,-34364384123093756,-1182514129081238,339053037010381,-2129259231118,-1631570350515,71744811455,3777526019,-355861398,-18297402,3621525,811032,-280145,29972,-560,-335,-162,-190,-178,-178,-197,-187,-191,-191,-188,-201],[10498758109804,1679765060886,13443099309,-965716077,1172046531,-14385610,-9326919,170226,45066,592,-438,-185,-173,-187,-188,-195,-194,-196,-199,-195,-193,-198,-195,-188,-202,-190,-199,-201,-203]],731080713289441547116,443360471633538281991,127082389614766206433⟩
set_option maxRecDepth 100000 in
def dtA0_0 : List SD := [
⟨pk2 256 69 [[65931830149,-8854453176,-464803112,-30899289,-2038761,-146588,-10885,-836,-72,-7,5,1,-2],[-555,29,7,1]],621,228,44⟩,
⟨pk2 256 69 [[65931794657,-3327143188,-565105259,-65608965,-8185253,-1064606,-144028,-20031,-2868,-472,-70,6,1],[-247,-24]],621,228,48⟩,
⟨pk2 256 69 [[65931785159,888270253,-90408806,-12425544,-2136626,-365358,-62960,-10955,-1866,-286,-94,-25,11],[-67,-4,-1]],621,228,52⟩,
⟨pk2 256 69 [[62026287460,2279228044,152561999,26198408,3991856,634797,103377,17096,2944,478,9,23,28],[-25,5,1]],621,228,55⟩,
⟨pk2 256 69 [[53436991781,2196617602,152485250,23525027,3118333,433827,61892,9303,1380,-43,-41,71,27],[-26,4]],797,228,54⟩,
⟨pk2 256 69 [[47552445891,2049481059,115291984,16382268,1848029,219643,26879,3016,216,306,215,-77,-74],[-42]],797,228,49⟩,
⟨pk2 256 69 [[43987673472,2108367646,86045299,11466396,1135307,114290,12088,1489,63,-180,58,68,-15],[-69,-3,-1]],1024,228,50⟩,
⟨pk2 256 69 [[42219829261,2258368761,69138806,8056817,742512,63651,5590,287,405,244,-280,-82,84],[-93,-6]],1024,228,45⟩]
set_option maxRecDepth 100000 in
def dtA0_1 : List SD := [
⟨pk2 256 69 [[42409435448,2350975058,57860453,5653449,497016,37064,3120,408,-263,-163,218,59,-63],[-107,-8,-1,-1]],1315,228,43⟩,
⟨pk2 256 69 [[44436458684,-740178761,-25302217,3483089,18103,-11722,662,16,-1,5,-1,-2],[-8,11]],1315,228,35⟩,
⟨pk2 256 69 [[47734688089,-795117418,-27180235,3741616,19447,-12593,712,18,0,6,-1,-2],[-7,11]],1688,228,32⟩,
⟨pk2 256 69 [[53088355955,-884293544,-30228625,4161255,21627,-14004,792,20,0,7,-2,-3,1],[-9,13]],1688,228,25⟩,
⟨pk2 256 69 [[60611344089,-1009604071,-34512232,4750935,24693,-15989,904,22,-1,7,0,-2],[-10,15]],1688,228,22⟩,
⟨pk2 256 69 [[65931776142,-1098226588,-37541696,5167969,26859,-17393,983,24,-1,8,-2,-3],[-10,15,1]],1688,228,16⟩,
⟨pk2 256 69 [[65931776141,-1098226588,-37541697,5167969,26860,-17393,983,25,0,8,-2,-3],[-11,16]],1688,228,14⟩,
⟨pk2 256 69 [[65931776141,-1098226587,-37541697,5167968,26860,-17393,984,25,-1,9,-1,-3,1],[-11,16]],1315,228,12⟩]
set_option maxRecDepth 100000 in
def dtA0_2 : List SD := [
⟨pk2 256 69 [[65931776142,-1098226588,-37541697,5167969,26860,-17392,983,24,0,8,-1,-3],[-10,16]],1024,178,11⟩,
⟨pk2 256 69 [[65931776141,-1098226588,-37541697,5167969,26860,-17393,983,25,-1,8,-2,-3],[-11,16]],797,178,13⟩,
⟨pk2 256 69 [[65931776142,-1098226588,-37541697,5167969,26860,-17393,984,24,-1,8,-1,-3],[-11,16]],621,178,14⟩,
⟨pk2 256 69 [[65931776141,-1098226587,-37541697,5167969,26859,-17392,983,24,-1,9,-1,-3],[-10,15,0,-1]],621,178,17⟩,
⟨pk2 256 69 [[65931776142,-1098226588,-37541696,5167969,26860,-17393,983,25,0,8,-2,-3,1],[-11,16]],621,178,21⟩,
⟨pk2 256 69 [[65931776141,-1098226588,-37541697,5167969,26860,-17393,983,25,0,8,-1,-2],[-11,16]],621,178,25⟩,
⟨pk2 256 69 [[65931776141,-1098226588,-37541697,5167969,26860,-17393,983,24,-1,8,-2,-3],[-10,16]],621,178,30⟩,
⟨pk2 256 69 [[65931776142,-1098226587,-37541697,5167969,26860,-17392,984,24,-1,8,-1,-3],[-11,16]],621,178,36⟩]
set_option maxRecDepth 100000 in
def dtA0_3 : List SD := [
⟨pk2 256 69 [[61213590141,-1019617933,-34855968,4798088,24957,-16148,914,23,-2,8,0,-3],[-10,14]],621,178,41⟩]
end Chem

namespace Chem
set_option maxRecDepth 100000 in
def cfgA1 : Cfg := ⟨256,91,6,232,100,38,30,38,2,14,1⟩
set_option maxRecDepth 100000 in
def stA1_0 : St := ⟨pk2 256 91 [[1267650600228229401496703205376],[],[]],pk2 256 91 [[218544661607536050721804779520,18737493486503422933667414016],[],[]],pk2 256 91 [[417676172145105338271547785216,7459946645974860869894001579,291583275587655627192314414,-89511271750254779425384580,23283749498910514596461192,-6249924198615827250614878,1755066684827452239228482,-511967551868990924582657,153855236318309929454691,-47274161235600100763214,14831081157776332537908,-4817495658319177320773,1531834661625914327067,-405379784782854198722,148369121223017381487,-95430263642722089613,27359294952002476031],[12676506002282294280192],[]],0,0,4096⟩
set_option maxRecDepth 100000 in
def stA1_1 : St := ⟨pk2 256 91 [[4768761473978489405552933759219,-289754026889374069440393841284,19287736804204741633853342074,-1408972475913284139393507672,111239729727537085094661865,-9962326564522185134932531,1158918827309363959856045,-199150215769450720942169,60504729971234726578477,-20895619415989037610490,-8722739948579594918969,3656846103094909478291,8859512890409547692646,-1848824790762048561334,-2194198884862814838680,114473856079083406250,48713866061785127692,-5036999221464911655,447489447963884442,-32515948318065384,795544200015854,476766434306901,-262284568726669,96646561477513,4318462994382,-3957773046502,-9212829117843,2149165112030,1037159074081,-55200369423,-56619242468,7355757040,-335003687,-6014351,3853325,-670861,229195,-85447,-12959],[3227483022547207881866,-108206377331675983629,18064676392730912896,-902622592418764836,-179121704470078938,87344947351191457,-27848755309623854,8332449550414288,-2477162220306909,750756451182862,-261084496441400,83863755704865,-8714285484568,4493210080582,-6427813812417,1329078964652,-355283880587,32751391795,-2528112058,151611377,2592864,-4506204,1433008,-399735,209778,-74062,-4214,1694,3648,-1191,1148,-38,888,-117,888,-118,882,-108,881],[-73510203983953,6164032190445,-564185188910,48504219004,-3669227195,162950564,29945182,-15557369,4900016,-1443016,884634,-322138,-182043,41303,67190,-8794,789,67,878,-104,899,-118,900,-118,882,-108,881,-108,881,-108,881,-118,882,-108,881,-118,882,753,-113]],pk2 256 91 [[602771548404721298287614867276,15509452356855851845475792349,-361685672221445504825685597,19044984945407030537770849,-1321437498743427017171270,137798536604433679289111,-25198534214902053306261,6792211898477280056297,62082392426663489077,-403729938188621512831,-2423482913729906065675,716610717821801238095,1438475480730738837199,-167784143952434333955,-393881655524891690474,-5629658200635618775,8182315651977823689,-246608478330848402,10308308469189100,315536844068384,-262952279120414,78529003955893,-38435385803793,13454405347124,4036770139550,-1133252443816,-2123878970485,284430240891,288249799217,4937115949,-12374754349,531908907,53188392,-6654095,716667,-74303,47531,-18823,-7126],[-169710119797806542744,-4807002142604021950,1927761965034034948,72753208406384479,-38878642463110220,11579832714386221,-3321225937041686,971373967046282,-290159304014059,88834279199889,-29455316638066,9387784283113,-1937747791046,726594780832,-526905239474,153714341350,-49057450202,686079945,26888804,-13176358,3779460,-1079577,288043,-80174,35451,-12277,-189,-445,224,-599,-295,-463,-348,-477,-347,-477,-346,-478,-346],[-11566178161582,75298390661,-15175737431,384679015,98194287,-39298380,12071469,-3623873,1014717,-296624,195567,-62792,-47609,4483,16428,-1056,-468,-453,-349,-485,-347,-477,-347,-477,-346,-478,-346,-478,-346,-478,-346,-477,-346,-478,-346,-477,-346,-356,-477]],pk2 256 91 [[1168431370648464142380939062371,-56588536024526994474083375117,4534050898562911793949992392,-380339100602096795593848828,40162013240741427342584381,-6133044511628048578998444,1336340526255422028707961,-356960294453628940133916,107707560587052650813058,-33698521065402767766458,6630664049839305625815,-1964944097539752607426,3211018254617806772537,-707257891365719087541,-479318337887357304528,-31207655917047636595,29131527012433932266,-1200251166027535126,110685986088132376,-8568674559380576,378342217565410,63583958687936,-52228731736046,20744369372401,3499505887941,-1710461382008,-2529621767362,554991025092,319445016601,-19209172333,-14298321492,1870507971,-67294871,-3005683,1101856,-180709,66969,-25317,-4886],[8486957474223723980655,-9279585749783416600,4493767110661441916,-279035696189693852,-24180173611055531,15818509594283713,-5229310313543363,1572944884832285,-469604447982150,142156339272972,-45853572612110,15070181435603,-3615706860041,906441698244,-657813102648,289998759312,-77956090820,8347738483,-596713990,33199968,1552071,-1353331,415716,-116003,59900,-21095,-1292,227,905,-531,160,-208,84,-229,95,-228,95,-228,94],[-11585320617100,1699740637765,-138201294887,11747054939,-862805903,30112903,10156510,-4650819,1435014,-422792,263422,-93444,-56460,10810,20420,-2409,28,-177,82,-226,101,-230,100,-230,94,-221,95,-221,95,-227,95,-222,95,-228,95,-228,95,40,-225]],473288161758,82270793743,105380567267⟩
set_option maxRecDepth 100000 in
def stA1_2 : St := ⟨pk2 256 91 [[15892436830307662766731391985796,-2061408423889869500336395689726,214993706463460158727587908010,-20895692068632266372821957078,1991697555419325044921096521,-194884913208785960663285650,21356605928719729180525064,-2988372094791589343731557,517156262243270354447699,-168640726475882917426178,142373139843826915268547,-23979224332911182866424,-50313966745573369172209,14129542416913349432867,10680053935248596460177,-5133419431910133950622,1539751895977423140447,-283674874120283938590,41943158108300901303,-5438419099332445789,644861190144838001,-70810101471857731,6735284117816263,-429721286541414,126057322481913,-76818925934516,-11097730143522,23079754762671,-6194199517439,-1071651741894,1337800562351,-535775760690,144930016518,-30818039177,5482203735,-857421728,123526776,-16144023,1242142],[25798147501677131032830,-2720559906554672953926,380747750067674750985,-49011370665635517235,4001566540681524415,323749142096414126,-282831691884436651,104669695054344337,-33650915006437604,10224233057256987,-2819948018126526,984009309555491,-528036983512537,144500456911189,10552309889688,-2897169646440,-332478657395,122110102952,-14196751731,747895204,-178177559,137469524,-65783913,23292386,-6176533,1795132,-903531,386001,-75553,15984,16369,8769,16689,7684,16922,7729,16744,7877,16720],[-546523843065859,132940683080557,-21462665524360,2913225352318,-358483906024,41556520821,-4698806449,546224729,-69967050,11690973,-4955361,1854209,867314,-762350,-70075,207479,-70611,32420,11625,8831,16802,7752,16984,7728,16743,7879,16719,7885,16712,7885,16716,7773,16732,7879,16719,7768,16732,14280,8097]],pk2 256 91 [[4854192734573938911834370148763,-379722832444855907274365801828,29828165364356823223954590138,-2400554076387126151261425752,201217678961738299186076219,-18467711355965980798196268,2126854670665683764967285,-326553603749246535948321,18528530737598573007328,-37710004922620407678688,79533562033030414218854,-3609388854718165722633,-41596854405772033708819,8204916356328764755581,8765013189653443631832,-3133475277563350489057,833614308512333267892,-124945227065163740577,15518799558959696763,-1734123798333150588,179428029134930705,-16029846100593162,-72037642268261,194553142107482,415603280115833,-130630412636152,-95791046850035,53122716145017,-2616026970882,-4970486282977,2778161830859,-800550699808,173422733119,-29958434180,4454830066,-590624128,65529726,-5091690,1169287],[4672700439754211766193,-302847728647185398365,107206021456697648594,-13122862529063415777,69174282457672518,481875124991287079,-195664017369664583,62958692917908718,-19397586465886451,5826239501612473,-1622770324953802,579473132968269,-297614847467201,72789088074132,5900530342646,1280339427396,-896561539828,82678958682,2748431176,-595485057,-481573215,295500325,-115550253,36145412,-9006998,3015399,-1565387,508723,-85096,16438,-2636,-3,3243,-2340,3686,-2379,3637,-2324,3628],[-415505098142536,68082949149841,-8722375949479,996688992652,-104968225388,10374445345,-962405437,74967444,5113949,-234482,-8237467,737781,5126419,-1513265,-908336,452718,-137380,26347,-1043,-1710,3643,-2374,3725,-2383,3637,-2324,3628,-2325,3631,-2325,3633,-2371,3634,-2324,3628,-2371,3634,2364,-2230]],pk2 256 91 [[4813383007809883183248468551501,-584760143428047531621777905308,60327567710893644592163634642,-5815173972962849351803247645,556914834239747563884174436,-56363503780918541933600014,6768333002712204801063016,-1094326379032172642223551,214750670968652401790133,-75927030422875495462031,62164209270466913459477,-9413119396218871787429,-21579826177013991928391,5271845473167784061354,4809884361642564592987,-2075547415429429632104,597663946367520439976,-100984680834205883074,14238982676021426583,-1781526897051771704,205164612463344613,-21672462124909405,1674535588825169,-63931063329367,137171560754882,-51908751207482,-26811439988109,18973456369423,-2159652666403,-1510298436427,1025894313467,-332854010132,79268887854,-15128773674,2474090054,-360634894,47067954,-5285013,607421],[14064098646876619454414,-795785928689200055547,121591180668542879304,-15508798370825033315,1050846111604443523,187622471063927504,-115273616611394958,40599197409694852,-12864037266944613,3894470510119247,-1079009229594047,377923305550714,-199063976134180,53147957845817,3669338431291,-487784902327,-272831856136,48699394047,-2609708773,22825213,-164124955,108057889,-45247961,14828707,-3789999,1201358,-616086,222581,-40250,7927,3113,1967,4687,1085,4865,1092,4798,1154,4799],[-227536040520614,49668899236561,-7469848115790,970039177002,-115190797705,12927868396,-1411994490,155429983,-16341166,2921484,-3324274,645561,1503621,-565728,-247175,164476,-52124,14391,2363,1525,4835,1107,4894,1102,4798,1160,4792,1162,4793,1156,4799,1123,4801,1160,4793,1117,4797,3872,1235]],55550122482743,26256112579734,12368581959049⟩
set_option maxRecDepth 100000 in
def stA1_3 : St := ⟨pk2 256 91 [[15606495267252229841612516212441,-2153817297778201435590017338657,241536022968465196985928934075,-25102829690967672696626519805,2533982187266072182823481801,-258512684582885307768852427,28602043764054371057154722,-3887328638583762200150134,708824084286978781367934,-183189244349270273154330,81800203490340060011029,-10160560118971075490488,-21913215841943077032401,-5129248339251886695502,12197221841237801973616,-37612874671098778490,-1571603355694121724306,474776478704012169520,-92178872440067620183,14538926974990249081,-2004133860797056220,245423439914345044,-25384197699345328,1642417975253339,181538968076684,-169693599916632,69315596645345,-3791800023449,-2395168443047,-3220322728363,1564920916417,-37316651081,-98866986029,30095686236,-5664953657,814866481,-91987491,7120611,137108],[27681555453333491342411,-3138311267766661033707,36249312671636523179,46924632391706449645,-6454455165316169288,-978448436577411492,838272273092511902,-329958813588438693,108978598083998381,-34202079975527070,10752375061079707,-3319670321444303,947299883681596,-337272774572804,150040288601445,-41553200536655,9700145930280,-1715177979819,230010769528,-27602219964,3777727701,-728197655,182274557,-49688306,13824046,-4093085,1293211,-327729,86233,-16476,8978,12340,-3805,18701,-5357,18936,-5261,18761,-5188],[1513642973079769,-435590245116267,82320606052417,-12865465068774,1799994284002,-235940644940,30147435921,-3958871085,581398295,-103468561,20484825,-6980893,4656233,-177317,-1014536,-79357,196935,-39971,5975,17297,-5286,18948,-5489,18977,-5263,18754,-5188,18756,-5207,18758,-5211,18888,-5235,18750,-5190,18890,-5236,2255,17453]],pk2 256 91 [[26841682722454478224572674743074,-4773521997557778941431524456696,630388532642146996674498989298,-73847463094590514476647913962,8164823468800554637258571383,-887661897686931248175802958,100315471282792000251464482,-13023820644929178097057199,2225755765378833078163491,-491399897077858438856478,91241411601035378263070,-51816501243646475715807,54314581201661363566068,2485480214120951616811,-16566177669013435890144,-1257962609423209833565,2758182837162446535516,-731294466115638392894,133434536358794906155,-20206814719374597335,2699556455154869397,-320962639030602809,31847728933507126,-1650126494251834,-420550536506509,214018938174608,-64475655753079,20839766244301,-8173640546174,2110764043298,-123661073444,-46465675738,-13456557548,14143029509,-4962674103,1203829304,-236882095,40096366,-5947286],[60008486713431232767527,-9518700237664033199834,1684416873908155391349,-256708139157247966474,27928987793678866278,-281214669922173437,-1061858201034537991,462158876495398473,-155420360964690534,48988484903191233,-15428774954561209,4764389196192774,-1357718947973019,487209095135769,-217691486758104,59178125955449,-13570999149928,2462126591223,-391196937482,59733607992,-8937329335,1263146170,-152933685,10782953,1952214,-1334159,594570,-142157,70246,10447,73894,26461,67250,26292,66498,26946,65636,27644,65496],[-2297720243926371,625589065740445,-113932149688597,17339198440180,-2381068342151,307656351986,-38689695636,4947329590,-691717927,117476371,-26770143,7029068,-1060626,535889,-600332,215059,73880,7002,73081,26144,66695,26956,66653,26959,65637,27652,65489,27688,65460,27691,65476,27225,65565,27653,65487,27201,65564,54103,29033]],pk2 256 91 [[10249738735351593566068422162638,-1703147059292993406085042220855,216814811097849527939156516491,-24711046935230814013434927487,2681919532912422657101635446,-289368374190772018095287007,33084153450306463928383669,-4481496324113073473374238,810374144168147781873956,-192090803477202134959860,50275694955150573701069,-18014581644543662227541,9180912952738151582943,-770974049916917716439,-1154270249953165074535,-393885494416259531916,329556060606362959181,-67284654483359646684,10692901602086972425,-1459015662758768444,177990291540199561,-19194040597136371,1611986971105079,6936020516006,-62572834938005,12903754176479,446863343076,4095889158893,-2538485085172,-217302482428,333741124177,-22428109473,-25969412842,10549370436,-2568846919,491978281,-80630482,11640228,-1443406],[27981150712285422493562,-3235376515028517127442,435015668612728645839,-52989327988519443439,5385012100194434731,-300495113752094593,-62249612308928403,35128720875680879,-12248101401948197,3891376491607940,-1229769387151998,380122571159161,-108235970177941,39348083370712,-17669370438848,4667625280495,-1045084046601,197762075156,-40743105038,7987578344,-1284278623,136424257,5721208,-9139606,3759331,-1298202,452133,-112451,37599,-1419,20387,9451,15729,10850,15195,11073,14987,11218,14972],[-207366262768443,50318791671107,-8232669620459,1155243771731,-149050935918,18289565573,-2166642288,249059853,-27488290,3369228,-1449924,13458,839555,74146,-375269,35569,63715,-7693,19493,10490,15265,11085,15202,11095,14984,11220,14967,11230,14959,11227,14962,11142,14976,11217,14963,11131,14973,13919,11238]],5347267368548147,6866852138321106,1190602500028299⟩
set_option maxRecDepth 100000 in
def stA1_4 : St := ⟨pk2 256 91 [[616147785931809285225031508928,77168386125624850262103164176,-6196277054311413871649040773,263935130363434061160553287,22283623417267217558626044,-7117862551813403779204115,1053385769106082249068006,-89010746250593517147622,-18431589595650234304632,-18719498735082376955579,32970534196617864979044,16742872551017320731964,-27053496065496364697271,-5000356612005573432924,8448406933957822835297,157603069167331854184,-239701265056163350588,21234306452302344352,-707980881363124424,-147963682797494754,39754674091491035,-3271167682281902,-1391146593921868,-1309982944032464,1307188263660474,352965809683006,-479660606997591,-22185879038467,80788367574124,-8635070314530,-1868402527357,443572034214,-38013545489,447061819,526429031,-44626545,-30937945,-18606510,18947841],[-982895683805015488729,47373737724027547724,-26251038742384424071,-4387119726099922424,1545158092198929641,-262205461943571953,37589030441031648,-6452355745686176,1641731007464936,-536051216367172,173237403702582,-39068902671467,17544049147000,-19387549143317,4837251771487,2525733465088,-756518354668,96031084553,15960241742,-5934604876,1089423587,-166948777,29619694,-13117843,5696206,503947,-827026,-352320,267354,-18821,-12983,-209,-4556,-2768,-4248,-2764,-4218,-2788,-4222],[127801025384128,4535108741030,-2066018067277,307905635702,-29984699372,2074947266,-123262927,28258305,-16687726,-357641,7580645,3556610,-7285515,-390284,2159867,-208235,-43195,6809,-5435,-2720,-4275,-2767,-4278,-2766,-4220,-2787,-4223,-2788,-4222,-2787,-4223,-2762,-4221,-2788,-4223,-2762,-4220,-4195,-2706]],pk2 256 91 [[40812890848183676749931742318515,-6983790092965314869240985155074,872131655312219634521264681944,-97270969691438504269204374745,10275303673768554948205672966,-1067308743447239575123622873,115616446174825979207107174,-14702731341383258524536835,2528348884662033206984239,-633287794954988408051561,227176444018959750756425,-47667713705927367804810,-19887838251402769187496,-1692831432133090110103,12143489754431567502995,-3524060294219318660856,612796255691455128331,-64704374156782471526,5564817964640182101,-392931148879673776,26011336368264278,-6537507486302228,3287165390925250,822944669465117,-1135471844214602,-401828749050807,480513902340878,23582608613590,-78416099270979,7240863219790,2114705225728,-458951536287,39496654693,-690480483,-491996257,34208569,33705811,20432694,-19813668],[88732853792766564563225,-12532108479629186452043,1452310871028829176036,-151584470279017931546,15480726014828737349,-1722381566966891033,240631669024774374,-45707723524897709,11040162400472377,-3198674861236232,1116681169535055,-256924693047131,-42106930433475,-20470016532790,46449215026304,-12411993452816,2719326801009,-315089954359,7152421679,3517398026,-853713459,147389165,-28848879,13049199,-5477812,-422994,771823,403462,-233216,54954,56110,43142,46276,45697,45907,45941,45456,46260,45431],[177347826111965,-39530800607989,5901761677013,-700156719960,66980942027,-5070506876,237104102,10376553,-1417954,6347814,-9216915,-2945018,6948474,549385,-2110132,232604,83035,36834,46704,46679,45715,46016,45967,45985,45456,46257,45426,46294,45378,46296,45384,46094,45428,46254,45423,46075,45429,45540,45848]],pk2 256 91 [[10629127075304517130035335959052,-1751229316105545142491056472664,220723756996607543359252567414,-24935582422476976257505837174,2681470520656517721775038525,-286174743974865717217872824,32314144336362503247769835,-4334737912196734875220650,779025299047620414790332,-193040909775048072427593,62040370864852384738301,-14565887239619002688315,-725534318797073601862,-1692133405237539518166,2287355900681907531932,-500167319290581217841,98164400747662108457,-11012896239629278506,1257394068595656015,-139485922101227787,15712107346561482,-1971135946150087,308858357419570,-57094421867296,14677868476515,-7662113555599,2118228764374,420453017233,-53525077500,-150663128968,30662330067,-774916770,38846895,-26092704,4926620,-1482724,327931,285725,-106340],[28368314160270258638352,-3284705361034480493206,381973850388843465264,-42264480206700006987,4530756492873397103,-490352653792875043,57981728260252169,-8515474669820861,1695909809797451,-451922336488166,150730531525498,-33244630874649,-3334249794396,-5070503708949,6071772455089,-1033031466145,215602168270,-21967002237,2385066748,-257438514,24217333,-1477915,-131400,75210,-2014,22241,-2312,12986,6834,10098,11866,11367,11659,11260,11652,11342,11516,11435,11510],[37775524612498,-3339680251633,390096904172,-40766168022,3905710006,-322697128,12293113,4475161,-2101415,742720,-233664,65434,-7591,28468,514,9010,11150,11496,11514,11554,11603,11363,11663,11360,11514,11435,11509,11443,11501,11443,11499,11394,11511,11433,11503,11381,11510,11423,11348]],64383768726555435,784362807484159227,14335448505522109⟩
set_option maxRecDepth 100000 in
def stA1_5 : St := ⟨pk2 256 91 [[129088977176375384435651855652,-931221906853721993291102638,233065862623432119061016140,13339973754657098257790188,12564349253807152086473328,92300688483894349073864,-22513539838279219460931,-42405033905408582234818,7037363433146302680267,-301405144463303901081,-46390828103738087153,-116897166131837419649,127187145859322108098,17087728543244258019,-33665404471336936311,-1986046371122741160,871870566078754199,313586763076211680,58233783507776495,-2656477888231959,-2714107623386000,-103088823287366,70092807646162,1731760787673,-2048184686498,148121862788,62451373941,3210993790,-11703008847,-5859036742,1018565363,1370070549,221338452,-51061277,-16208921,1083836,570988,-39643,-15405],[85936235480557934648,5022255856275830155,-726826018308504746,-620962447169639630,-99115988279813889,2747804394663547,2202157545757084,-112711298428725,-72724910881311,12535911826049,-125468483040,-90605953187,-100058530448,92460652538,4221611037,6401885181,-12615237739,-4427262629,-297461070,179299995,25960368,-5177854,-566175,201489,3794,-6992,-423,82,295,46,-56,-35,-7,-15,-9,-16,-9,-16,-9],[-603756294701,1868939813,27675008942,10003562143,1419546276,-59564650,-28963267,2114293,509209,-115333,5967,2901,261,-919,-471,-2,187,56,-6,-18,-9,-16,-10,-16,-10,-16,-10,-16,-10,-16,-9,-16,-9,-16,-10,-16,-10,-10,-17]],pk2 256 91 [[30525862316857798075010814449457,-4749632019187850970267787500494,530863534877757695622588948869,-48762656061250708744859712223,3449614523051837827499503656,-88240275716655412933960510,-31768730028756684312129360,8980344172526602207401005,-1585977301564138901159225,142084030612189349883774,67708319254317045415453,2663342681198733034169,-38047501822346926750584,-4005603005029906878408,14062068843835120374733,-2044918933038607158492,198885133944131701789,-20719302714531852187,1480339920588371129,-63362081439829698,-3884055801659539,2336518020636758,-365782312550530,-110145510639300,96234927079103,340449176270,-14634795213531,-2992691894902,3725326871555,-502036066564,53682249891,-12817631125,1479084644,-80224217,24305208,-261527,-884685,88172,44008],[60287615346171445367759,-6578905989607890111219,423549291882317954995,-21795429863454745130,350917640514889100,154495864943359075,-20832359515778680,-4539236632574274,3660738041804547,-1622592693523827,672800290476373,-157185572362140,-19041960259200,-25862515373191,31636550688655,-5494214796262,1056480070673,-89961988862,8184338818,-415057378,-97644129,28744229,-4833974,805351,-97767,107068,-26257,33710,22285,27678,31653,31773,30832,31691,30786,31879,30473,32090,30453],[216724942653044,-18014345541795,1395458247487,-95286403827,-2257578610,1925670321,-513537604,128625004,-31807317,7701837,-1672446,807681,-498415,46950,99177,33450,26370,32152,30504,32453,30629,31925,30813,31908,30474,32086,30453,32111,30418,32115,30421,31984,30449,32080,30449,31968,30451,30510,31848]],pk2 256 91 [[9509526029702220342323951314236,-1526267961549846261173835048383,184806997296174962916820345918,-19599947743054711172641664754,1899698106958695599872474176,-169291627048567710594811192,14109310785602149695394010,-1336364115480989430230867,249690760783026383722837,-90386564527917244181187,39116456166861458058334,-9673183071173571116523,-1217901387196157674596,-1332589124837578028421,1921658097083275095825,-410684949236187251761,81981134431400956456,-8851331879243452032,930374221284010284,-91473914993378650,8425334717816904,-793134019581346,103859820007389,-28526568617235,10918320256060,-2396752851567,134092389796,-276474000834,208144410280,-57047185965,13390950627,-1879248253,259004307,-26050096,2429315,-141954,1854,12975,4476],[24801756218290064767552,-2603332691792742311324,262266270310883152055,-25551107649568456299,2309200653349421801,-191930596979865929,15615449111764795,-1945376112800628,556485602396362,-224328890695945,96066849005124,-21755481878852,-3879127981961,-3872674954245,4881933378284,-815372117687,166467390773,-14976725459,1489028781,-116772861,4377849,1117972,-447894,126116,-20577,19941,1232,11224,5543,9057,10510,10081,10344,9989,10337,10063,10215,10148,10208],[32638288991440,-2202217299117,217653264049,-19550417421,1316632716,6160769,-30798317,10350527,-2948663,830124,-217010,93842,-35461,14369,8426,10147,9610,10173,10216,10256,10294,10081,10345,10081,10212,10148,10208,10154,10201,10152,10198,10108,10207,10143,10200,10095,10206,10127,10068]],96966173961672282,1947656509808276849,21590124671153595⟩
set_option maxRecDepth 100000 in
def stA1_6 : St := ⟨pk2 256 91 [[226573198662264230236104111705,-6516091912960990113293493698,978507643786572574152222558,-152735343552005494026968363,24850479788800892939948587,-4221930434636423732726725,738706062124712210404949,-133424057251138483162046,25134437660868282909255,-4840927012956565508524,875400082499854269875,-320306984347328705031,195239103822477925919,6540580758822845368,-35168358889282735897,-2202778063154174820,713790495146605663,50923504355852990,1458139785402826,32851142262916,-18414590287596,6251571633931,-1906787835963,492955653127,-123582601539,68229696970,-28111522117,295146221,1089836069,649147366,-159672496,14040136,-3247252,14746,-11725,843,161,-108,29],[203904780793788306565,-7237600290952442239,4421460269322874520,-743363201171773775,32664118147254563,-3848263260646933,476574144148911,-43897136367797,-2182963234641,3134989206236,-1483895044371,459452039388,-85867034933,62237682763,-42963989721,11682700004,-3539703592,-111637971,-4653905,207010,-201184,-5581,5329,-2453,839,-279,76,-26,-2,-12,8,-2,8,-4,8,-4,7,-3,7],[-936889818716,-58161952396,-1883952193,-220557362,-18509488,-841487,-339788,93189,10984,-9179,4582,-1290,129,-252,161,-36,15,-2,7,-3,8,-3,8,-3,8,-3,7,-3,7,-3,7,-3,7,-3,7,-3,7,7,-3]],pk2 256 91 [[11868038598351859333173759198976,-1460078678411597513177920794413,93762777432042024622775131247,2357377111823917989140742180,-2060835731324187000231705368,471352027729561565633939482,-85388429992930500116244746,14117185255600825176500871,-2239796827597186929341031,333680721155033404177795,-34107914688933496350138,12322690460534647890065,-13552122969549327104973,-693561520300076640157,3813970118406821776448,-436982731406883900848,23686910482595822632,-138291896200407620,-468505851526490449,118481344554460768,-22287044842144144,3684883142132104,-564854441396791,58483426185645,5663929107347,3390774114082,-3931708154154,-508614643483,746085418114,-79696814775,6235673372,-1999291243,254642861,18026997,-7595072,1741541,-317866,62217,174],[18909480051837619224280,261561146181794959286,-425422365520238650714,102343138685599935818,-9270109411976056540,242631952497353259,98710753920760185,-29347853968181727,6199635031845927,-1270795888444044,293778885160882,-55834641817431,1203411547247,-8583449729429,7018513730999,-682884050397,111830669412,22235409242,-3760985837,531905577,-83432597,13063471,-2311831,460589,-86056,45123,-5408,14382,7362,11290,12574,12644,12376,12587,12360,12661,12237,12743,12229],[68959551404082,-772397966517,-396400907422,95688004158,1095274576,-1037046486,30592617,50893510,-17626000,4512477,-1058502,378512,-164985,24054,22484,15991,10361,12815,12255,12880,12309,12678,12373,12678,12233,12741,12229,12748,12219,12751,12220,12699,12225,12740,12229,12693,12228,12208,12652]],pk2 256 91 [[6604193753639310787884779665142,-968886442160596361027151946731,100297568597879997706359021404,-7839277144490422674927801065,296249689478131290852858681,52964883941337981952352521,-18124042603319547151583890,3686561620978006180382543,-613347712759434820881173,79569711646820312635632,-1444122264753329078322,-1006489596407764480734,-1585903358038131251085,-519437751018995086107,1013640866363376515382,-222634909825186175853,45842892927769455286,-4063455025659039527,296542219714826396,-7358719358674215,-3129386752885449,909973427463266,-175185094011779,25620477798516,-1779466333118,92241941317,-163032754318,-69358176420,81650930094,-25184397630,6337305091,-870170446,113251869,-7490129,17498,158694,-39905,16322,1654],[15937791428910639608999,-1046429351203715528686,5487263900651430156,18903280102381401429,-3186537490446296295,410575011059506686,-48138123915033205,5280561152571392,-485497419536365,-395031238408,27226617318317,-5686757241361,-3449927669133,-1696130470575,2393470555686,-351520056250,66451495900,230321640,-649022098,157410156,-23556242,3811409,-680918,143106,-26025,15768,734,7951,3704,6256,7270,6990,7163,6922,7158,6973,7075,7030,7071],[19399013682149,-119532788814,-115659661437,39661530597,-3154661067,230169409,-21965606,6162107,-1985828,614050,-174500,70829,-23292,10714,4498,7252,6599,7052,7078,7105,7132,6985,7164,6985,7074,7030,7071,7036,7065,7034,7064,7003,7070,7027,7065,6994,7069,7016,6974]],139292495272290467,2797820354258271793,31014344650470925⟩
set_option maxRecDepth 100000 in
def stA1_7 : St := ⟨pk2 256 91 [[419382899620318908343002147769,-17981274876289685361921597465,2577718595086549496673355743,-385983154862731657511882148,60172882416389803150987504,-9757910831684710245974708,1633304989189796597238196,-283244237237868747733409,51509505411680920293806,-9850784346649813335064,1929811685230439955156,-560423928308575827891,255496620325617000110,-16298163729607597292,-27333141477036032685,-3609860270149672112,1004106481267275847,93604178123715885,-919949244109325,762489065671827,-167086547958901,35743726091917,-7724745200364,1692279691046,-384419962722,104495486909,-29081457874,4712047007,-940505661,619238829,-143318895,26436563,-4484335,-261303,24585,-7328,1919,-483,99],[412839594142402856512,-33304873535781126121,9894060433203925764,-1639067125136406686,-12300395552192100,9648910686179712,-2412449407675053,540382687749414,-117465363559836,26045540014720,-6104527972944,1491059486618,-361677591911,110740833231,-46434322637,18504112853,-5108671121,-239328044,-15125105,2332232,-570809,-16890,12617,-5017,1571,-512,140,-45,-4,-20,10,-3,10,-5,10,-5,10,-5,10],[-1400983948627,-95287385571,-5822999698,405865451,-260097073,42038857,-9100038,1533892,-167024,7163,4410,-2054,516,-312,160,-70,24,-4,10,-5,11,-5,11,-5,10,-5,10,-5,10,-5,10,-4,10,-5,10,-5,10,9,-5]],pk2 256 91 [[3896729242483941672626868848728,-371174412722668679528527132885,3816609202787098004326540951,4700764333902545512584016345,-1096567935922384147241485757,184688425683527078573391467,-27659399073235318549240675,3948201395489219630534501,-559380662418695208769516,78948474367139967869957,-9326633519641494287410,3075381325052898175562,-2731581828885235454404,-19151871634004373713,650980104760253848586,-70940251061949544715,5992361742678618315,-195997567668987325,-75961636089925704,21682181328215433,-4197837631161231,694851642764829,-106348032744367,12980320597146,-307034726233,504143702581,-479735473261,-28452447553,72646352069,-7361814332,1106926024,-441617097,42200961,10175392,-2454268,442973,-67402,14583,541],[5302914405740708755918,741555527894280152930,-220499613189094872360,37569116790028092223,-121419770762119148,-669469102244722418,149485551706409909,-24086695734918435,3475201986190924,-502045002355906,82359108882906,-14225796966757,2284440951324,-1972468193224,998715727274,-51564843774,14782671012,9898852165,-1289231275,147472893,-19918321,2412660,-377445,88237,-20928,11544,-3,4815,2197,3699,4222,4194,4168,4164,4161,4189,4122,4218,4122],[16745820685214,895151691418,-98512783890,-7054994831,11069654801,-1172848497,-81985032,66554530,-15317596,2777283,-494977,122223,-38100,9227,3256,5209,3618,4211,4133,4264,4151,4196,4170,4197,4121,4218,4122,4222,4117,4222,4118,4204,4119,4218,4120,4200,4120,4096,4188]],pk2 256 91 [[4041099436899830352069929935868,-517176673825642373368520529264,39495734852943472740198529107,-617037067411994861790921358,-498603902589377304258684633,135340465474850963535309561,-26286033887401839210150703,4520044107596433988242354,-728523163549936673397367,109766776998867031107933,-13638041905550266941045,1927758343421370986158,-1137971900457834872056,-55748319152279782906,376596495832614245516,-96101099381428641229,21953588649342279112,-1394956132681426997,15566563388304168,19059226624251593,-5192370811845953,1019418459197046,-176791174107274,28142182833934,-3936080128335,584340015495,-150013724249,9968620836,16418295798,-7282127157,2203168618,-333015120,42617925,-853492,-473934,157594,-31841,10935,781],[8690433595137497107777,-63988810363328222505,-113864670265869811108,31217331127667723950,-3645706708918965413,300476796089178244,-13520568256964823,-1421974943768986,580738333090755,-133710025776325,30273960982959,-4586004485025,-1099097021859,-573461139072,840684287293,-116321064593,19431445409,4384292864,-990005887,159819076,-16079661,1744612,-242220,54334,-11185,8518,784,4811,2183,3755,4400,4237,4339,4193,4335,4223,4284,4256,4283],[9308171133125,809648258279,-183473543545,34716000485,710422135,-527779493,88546687,-6711938,-374548,335485,-112465,43646,-12404,6790,2014,4426,3987,4266,4288,4304,4321,4231,4340,4231,4284,4256,4283,4261,4280,4259,4280,4241,4282,4255,4280,4236,4282,4250,4223]],561412393581837503,3230862534548601954,160638507147928114⟩
set_option maxRecDepth 100000 in
def stA1_8 : St := ⟨pk2 256 91 [[672299197340740371908510204100,-26951334024003698272040833651,3435912034870229223759019015,-458786442067681119193706502,64160609199321670248479951,-9466734951427538193022898,1468887526565461108540268,-241869364242644814527858,43122386312669711322672,-8433305060266338111119,1774353650190796550371,-517156327497868027144,221802616408606521735,-31764442973198976693,-12883951127009145634,-3252165106807533128,565075358170439580,270690404841997234,-18147858433635963,4013290134921067,-699211385081574,123818495230793,-22574092562139,4284237355646,-855828758724,186388174314,-44213984218,10049974870,-2259152691,585210543,-139231112,34936246,-1831024,-1701505,232655,-45934,9352,-1914,349],[557301148714028890013,-40889255251598669408,10343305144342178520,-1317113875746885482,661156971391575469,91301747421523369,-16238522725144765,2663684014998738,-450974345322804,79961238015723,-15315160855558,3326534039545,-837940510808,201276674432,-55858419463,30517769343,-7528731807,-420664685,-91314793,5314586,-1492315,45664,133632,-29691,7046,-1722,386,-144,4,-62,-17,-42,1,-52,-31,-42,-32,-54,-34],[-2144761239304,-143819372530,-24779724212,3775643852,-1086456813,231110253,-26696415,4231744,-226280,49428,29978,-10563,2556,-771,250,-153,-12,-38,-16,-32,-26,-41,-31,-13,-33,-35,-38,-36,-34,-32,-37,-34,-36,-23,-40,-37,-40,-18,-57]],pk2 256 91 [[1661786711768401082958890424942,-149895747844771160748984265610,348600853132446843148174579,1901092916785727700178217422,-398072221545525723889041257,61819879956364256461531238,-8617591649438057926467079,1151320776001911068389623,-153156490383327606604374,20592021224997861054502,-2506397048865786902219,577173662347227821155,-458622459466600841016,45456001476214333744,95882438436953708605,-24797981309123750220,5989037811031050886,-398636430739442431,-5776800933426540,8370936324696368,-2091663369569626,399996330470332,-69248081656761,11322012394535,-1721524018109,303130909973,-87914724631,15717615659,944710032,-314567960,246645308,-93727359,2762812,4489090,-750720,111084,-13584,3561,506],[2470131554001831951842,363642132252487549617,-85290488275198471260,12275956346286813106,-3408242611202382186,-186495299147894447,103177420665879669,-17983758792186981,2330814805845815,-263532787749773,29327356884960,-3801224728048,735949749056,-390567584289,173466718194,-32548628674,6765790303,4263943410,-1156515289,161744435,-20709441,2724152,-223063,20955,-3402,3246,278,1901,814,1459,1720,1695,1710,1648,1715,1682,1697,1689,1698],[4590244587942,522597970348,1559617292,-12142849508,2724012334,-1897503053,146342167,18978052,-7609404,3181550,-614231,96913,-16344,4435,463,1921,1498,1698,1701,1708,1700,1685,1709,1702,1653,1713,1680,1706,1668,1705,1673,1698,1683,1699,1680,1689,1682,1675,1676]],pk2 256 91 [[2510063818876248440017861086342,-274706281947608250141095118476,12454822705867255666543619826,1667086772201406202641898827,-596896024128998033266927102,119744977398758516554697348,-20346080785910883669760615,3218811818435560358044294,-492243761979849650991166,73557155059319957213289,-10327089660288820394885,1568710907818495648408,-557152595246514428019,81072103930075401787,95699561703971636620,-42115358734043408484,11659603460174399539,-519905571813355889,-31884835784347654,16063730472847921,-3539820579742630,637991522774554,-105969577983745,16932294166659,-2613381087023,407386077723,-80773734100,17418194530,-1225558225,-1099449659,616652167,-138962281,19411610,80172,-307915,86981,-15973,5719,600],[4748562298114295781637,277239814580331598488,-123518873377167493470,26093358797955441107,-6456370012229426984,507881790578452363,8812173206054912,-10785834009000262,2501579058846457,-450450447066621,74382977671416,-11281459761322,1111884183226,-294662477552,256675284595,-54078597351,8187321473,3534653081,-959608512,187070505,-28632498,1545940,27923,-16049,2772,3238,840,2798,1277,2206,2626,2526,2590,2498,2587,2515,2555,2535,2555],[4123144797552,868395590803,-122505259727,13571318172,-3767432381,-1491410066,348993055,-53154142,6841948,19222,-159362,51124,-11433,4995,806,2611,2377,2539,2560,2565,2579,2520,2589,2526,2554,2536,2554,2539,2552,2539,2552,2527,2554,2537,2552,2523,2553,2534,2514]],4051551550274414135,6678729508655479551,902103274865787523⟩
set_option maxRecDepth 100000 in
def stA1_9 : St := ⟨pk2 256 91 [[1019372083537603886587003793538,-21257434816182794151228925378,2246709546750932829459920845,-248259573754369064329261892,29324514670146846845851026,-3868772379408459682318883,574278244356067521839566,-96681769116862854794033,18610236956227999111761,-4089120531612278700977,970453522008924595281,-246734753806662991228,105191898915148468655,-50099969422264689367,5627330835417204785,4386938379002035410,-1532976820709546551,609468912743562464,-18990007858515610,3835884658919575,-394199463339772,32759315712033,-995709790903,-362397470296,94166700066,-8331583485,-3274589919,2863272936,-1307926969,330999888,-18701610,-43885497,32446738,-8961155,1000229,-145586,23261,-3806,420],[421303750908861872652,-16769156764098676014,4589860717841996480,-1373964775209371233,201667048256315886,283746971797206334,-28799489304844518,2870281164701859,-314779343054964,41892057344772,-8038452564733,2269128860518,-786025760264,256902290635,-92347974042,44006576643,-7289724570,-2485202060,-9209365,-28495543,13555658,-4855421,1114870,-171596,29740,-5818,1006,-517,-85,-257,-226,-276,-250,-262,-264,-278,-240,-272,-255],[-3878800377628,-358475628239,-62157995033,8704067772,-2096600218,-87575965,56444635,-14289199,3293908,-817189,260622,-53556,10249,-2237,493,-603,-176,-270,-245,-258,-244,-271,-251,-277,-247,-281,-274,-285,-264,-282,-256,-277,-258,-271,-258,-266,-259,-248,-271]],pk2 256 91 [[999557239462353049998961828758,-101800179175763800006930397344,3138236523344875683277059074,616516261424662056912267387,-159539666802438843460261701,26143484888003963801175650,-3702206005429324774341857,485123563326444751438936,-59033434440610094810605,6199753002244326840373,-309140628265330374982,-142894921366725166705,47770081901922259628,10545103987337082230,6248558243920808988,-14906440227843193976,4346414305864524704,65088110487949211,-67081686420650646,15859233474441191,-3013565121096405,521202891743305,-87013568127185,14533801810066,-2499647322094,452064530700,-87899867816,20359039536,-5989997675,1710922629,-365788438,58022214,-6734646,-240501,565061,-141611,31858,-5724,1531],[1834920670325784148126,158079622724453159004,-38015792987111602959,6706315377233612433,-1064271189636175593,-56741968863332707,23611243017810874,-2839272490348486,138240673843956,25007257174398,-9936602407567,2416326272353,-564630789557,131072527748,-17219309228,4041612861,-7600398185,3559620187,-723616653,148747303,-21985263,1691411,280315,-113232,26427,-4354,1239,628,364,619,808,745,819,732,806,750,808,742,799],[293391295606,409181798670,-19496398288,1204699587,611820791,-267310299,-50112973,23216803,-6553875,1549725,-176778,8603,868,794,200,719,712,771,803,784,801,770,803,772,772,774,765,782,769,784,778,776,780,787,775,778,777,798,750]],pk2 256 91 [[1641913789337643036287078574002,-149033776073571363614742414163,1897554417896513681008342512,1929433662818268875863564561,-471532955245210444886255358,82143358263637810108867872,-12626427351256553985298027,1832153176502929017724099,-259592191786989358892043,36828869171891667943236,-5311113271941315940685,758147187996471215193,-169215076412760317793,94617381450608258260,-14038328245617761839,-18996554760709320029,6725886660168195896,-147892898794878392,-34833682429862124,11551974578667370,-2300472838723773,394865565556352,-63846783809199,10180063796389,-1654806027773,278374022917,-48371548457,10714374328,-3775440424,1068787709,-56539364,-54105266,13892151,-1477380,150853,-15860,4188,660,790],[2671989331412596419402,332363764554025223631,-97293112567236133135,19853699958390082672,-3525301684267061941,132271360141971757,44878411197675446,-12688630642498602,2306973560991064,-358755443600160,51630527451984,-7092965711287,805427455945,-1590482611,21242211872,-32726299169,3193518225,2166409207,-614798972,136803397,-18151813,288785,263709,-60448,11888,-264,895,1482,710,1219,1501,1429,1478,1413,1471,1423,1457,1435,1454],[1104003114882,644217344490,-62374410517,4000841518,1686622639,-1666216330,286041162,-33176035,1004529,837832,-214370,42890,-7280,2955,382,1378,1360,1434,1460,1456,1470,1426,1474,1429,1452,1436,1447,1435,1448,1436,1451,1432,1451,1441,1449,1431,1449,1444,1420]],29815300105871504308,29815300105871504308,6638562914197952131⟩
set_option maxRecDepth 100000 in
def stA1_10 : St := ⟨pk2 256 91 [[1267650600227271629905533991059,429379912379055955,-659999219024483853,1561555585009168931,103326004005103657,-7075720748500496531,2049295328873113142,34150374761856379819,-10858962215829781227,-81527564091817925153,22105153931947993607,106810037374112984005,-23867582552329577713,-69252964678379887447,13979895825461626673,16953902000668775769,-3513281196211885674,616748906093473524,59097240663974202,-6715884533205129,1441722191939258,-289170764237085,57005191940190,-11068170706459,2106518509278,-398216525709,84042587572,-18123550134,1477791627,44143314,452861564,-274067202,86712815,-13109480,119855,94509,-24437,5581,-1587],[-868306891598308858,132724750225690827,-740120287915486050,16252752476342004,23103851146690579,412657696092338142,-15024636932209163,-1348410770905982,429468700183475,-76358449838640,10636864772807,-1024941835481,-119333776181,277967916974,-138628963974,24189328032,3116431319,-6623270206,192172443,-110217660,40841101,-10151641,1491636,-94756,6629,-1333,-28,-645,-256,-508,-533,-568,-586,-544,-593,-578,-572,-558,-580],[-5322393346562,-805897315919,-87130215438,4432835716,-1080541214,-1073531906,203375039,-37972663,7450518,-1517344,412553,-63028,9714,-2159,587,-1122,-453,-575,-564,-570,-562,-582,-572,-591,-552,-595,-580,-604,-570,-602,-567,-588,-570,-588,-564,-578,-570,-570,-571]],pk2 256 91 [[926238095150022780463021355417,-98503196174985725759265099962,3868742379336195887155298193,424425776279816016732292969,-129144738158221705861123206,22025806974630156736447371,-3165535828282257593427646,412197363616987436102932,-47899886995775824140041,4189566148492464230263,92948288953546380734,-223736656688994599694,90662540632593618643,-18985318440871336750,9679528465046470226,-9912523758884490376,2228501833322534748,622128582948479945,-125629796924228298,20101910197870166,-3033201225419142,439174528620945,-62315899028415,8936082934703,-1390076700715,259599050211,-51821079631,10569987134,-4933300903,2377608947,-600161549,63230878,23547302,-11401996,2749853,-462347,76911,-12141,2151],[1797331293985253364404,125305492844698149603,-31963999530199292696,5338940438734182355,-829929794402327280,122239678646360100,-17384615763193906,2432998467589369,-345761019058777,53719854813779,-10329262130983,2659679623529,-826382932957,248606684833,-84248566510,43750951528,-16440790046,2711427683,-393849615,82674579,-1247268,-4529567,1866385,-405477,74112,-12446,2436,29,240,306,514,421,504,423,483,430,496,427,480],[-1962841207260,421988095566,-46620525351,8765080107,-1391449288,200604174,-24698639,1377351,353908,-153885,207268,-67037,14648,-1572,356,156,487,432,494,468,492,451,490,451,467,451,448,454,455,457,470,455,468,469,464,464,463,489,434]],pk2 256 91 [[1395152071555830806646827526045,-110513838689021194850900538090,-507316966990973706848847152,1808250459083474984646935847,-398306617709683941365567839,65503879591727337302289658,-9582492363807872152585963,1324459934644595914791965,-178886814433944158408718,24451911238352471295047,-3552909109062014288205,499951451968359247845,-79982400180575308150,80043480792760214851,-29444541832520188156,-11263715218167961674,4735480766231682352,41412030397068780,-32243357636241319,9424386741285138,-1710232054539720,272058621928000,-40421463682555,5839031161146,-872202029830,146604974531,-21079006714,1853283184,-2596309405,1543688270,-168830148,-69988019,27665679,-4836759,582603,-72721,11889,-680,652],[2017056566996179314840,317230287654954457717,-81998249635392191821,14703646310768142184,-2355312570253520946,80453507805711694,42395297790768946,-10959890984046776,1900193384988978,-282747184719465,38483600969642,-4973595480160,524072100071,110737342081,-37142344042,-23654324853,1591007752,1010479686,-433924725,93440216,-6830553,-2077160,704232,-119582,20743,-2276,989,948,487,822,1054,987,1027,982,1019,981,1012,994,1005],[-294724508364,460983128778,-47237828736,-1469189347,2098017556,-1472033137,228423779,-23630621,520100,590275,-97460,15992,-2001,1648,360,818,959,988,1018,1011,1025,985,1025,986,1009,991,1002,989,1004,991,1009,991,1007,998,1008,992,1006,1003,982]],106765901643283342681,106765901643283342681,23772095287762306769⟩
set_option maxRecDepth 100000 in
def dtA1_0 : List SD := [
⟨pk2 256 91 [[34040706850,-1047024853,45153500,-1723689,-119290,68986,-21964,6584,-1990,617,-193,56,-18,10,-3],[-162,1]],139,228,20⟩,
⟨pk2 256 91 [[34040702750,-827407257,29919027,-969869,-92656,45591,-14220,4252,-1286,400,-126,35,-11,6,-2],[-113,-3]],139,228,23⟩,
⟨pk2 256 91 [[34040700643,-533216932,12084959,-94709,-89583,29237,-8534,2519,-761,237,-76,22,-6,4,-2],[-74,-3]],139,228,27⟩,
⟨pk2 256 91 [[34040699783,-178038896,-4771232,634327,-92490,18760,-4811,1430,-478,71,28,54,-46,-10,10],[-45,-3]],139,228,32⟩,
⟨pk2 256 91 [[29676095984,169702548,-14877617,937245,-82098,11510,-2528,630,-179,164,-65,-73,35,25,-12],[-23,-2]],178,228,34⟩,
⟨pk2 256 91 [[24498136880,384535671,-17169121,918469,-68242,7856,-1551,400,-38,19,-91,14,42,-2,-9],[-13,-1]],178,228,35⟩,
⟨pk2 256 91 [[20333150430,496054478,-16046122,809121,-56906,6106,-1100,357,-117,-75,14,80,-9,-23,1],[-9,-1]],178,228,35⟩,
⟨pk2 256 91 [[16675215216,533544713,-13594400,673073,-46631,5050,-1038,259,122,-7,-222,26,128,-7,-32],[-7]],178,228,36⟩]
set_option maxRecDepth 100000 in
def dtA1_1 : List SD := [
⟨pk2 256 91 [[13850219182,536495350,-11208437,552312,-38446,4391,-782,16,-180,308,145,-201,-104,56,28],[-7,-1]],228,228,35⟩,
⟨pk2 256 91 [[11790109842,529874045,-9283039,453695,-32080,3783,-665,242,-302,-17,280,16,-170,0,40],[-6]],228,228,36⟩,
⟨pk2 256 91 [[10210275358,519711444,-7731637,368296,-26755,3316,-784,402,102,-315,-207,262,125,-79,-32],[-7,-1]],293,228,39⟩,
⟨pk2 256 91 [[8322191228,471083605,-6025778,271203,-20597,2849,-610,55,-89,189,39,-123,-27,36,7],[-5]],293,228,37⟩,
⟨pk2 256 91 [[6989388630,433427397,-4830974,196370,-15895,2362,-594,176,44,15,-125,-14,75,8,-18],[-5,-1]],377,228,38⟩,
⟨pk2 256 91 [[6202254567,417874693,-4083199,139261,-12455,2107,-503,153,-134,-1,139,17,-107,-5,30],[-6]],377,228,39⟩,
⟨pk2 256 91 [[5119058109,372013371,-3198103,80923,-8560,1714,-450,118,-29,44,-35,-29,27,10,-9],[-4]],484,228,39⟩,
⟨pk2 256 91 [[4574511813,356341993,-2682340,38211,-5822,1459,-344,207,-212,-98,202,73,-123,-18,30],[-5,-1]],484,228,39⟩]
set_option maxRecDepth 100000 in
def dtA1_2 : List SD := [
⟨pk2 256 91 [[3842564852,319394833,-2054609,648,-3118,1190,-367,163,-9,-86,-77,84,76,-27,-28],[-4]],621,228,38⟩,
⟨pk2 256 91 [[3439649556,303927535,-1573847,-30069,-1094,1075,-391,-44,54,240,-62,-173,6,52,6],[-3]],621,228,37⟩,
⟨pk2 256 91 [[3070269251,288135202,-1034291,-58080,598,870,-333,109,15,-17,-52,24,28,-8,-6],[-4,-1]],797,228,37⟩,
⟨pk2 256 91 [[2758033397,274847932,-426689,-84728,1976,752,-322,88,58,9,-120,4,79,-1,-21],[-4]],797,228,36⟩,
⟨pk2 256 91 [[2577822867,272982043,284533,-114421,3125,678,-333,101,125,-10,-218,13,148,-3,-40],[-3,-1]],1024,228,37⟩,
⟨pk2 256 91 [[2429771511,273450507,1165522,-143986,3859,646,-191,104,-250,-29,306,34,-210,-11,55],[-3]],1024,228,35⟩,
⟨pk2 256 91 [[2353650842,280690513,2262107,-171644,4059,679,-303,56,54,61,-118,-42,83,13,-23],[-4]],1315,228,35⟩,
⟨pk2 256 91 [[2339036506,293576796,3589405,-190276,3453,735,-266,89,-73,5,69,2,-55,0,16],[-4,-1]],1315,228,35⟩]
set_option maxRecDepth 100000 in
def dtA1_3 : List SD := [
⟨pk2 256 91 [[2319142643,302855753,4929541,-187101,2158,799,-274,77,-55,25,41,-13,-33,4,10],[-3]],1688,228,31⟩,
⟨pk2 256 91 [[2366983252,317159070,6231277,-167840,879,845,-293,95,-21,1,-13,7,8,-1,-3],[-5,-1]],2168,228,29⟩,
⟨pk2 256 91 [[2510030876,340505462,7480896,-141210,124,897,-307,108,-44,-13,31,18,-34,-5,11],[-4,-1]],2168,228,28⟩,
⟨pk2 256 91 [[2693906718,365839753,8443773,-114575,38,955,-332,76,-14,52,-34,-34,27,11,-8],[-4]],2784,228,24⟩,
⟨pk2 256 91 [[2888580838,389531245,8976066,-98583,440,992,-347,114,-34,-4,-11,15,11,-5,-5],[-5,-1]],4589,228,18⟩,
⟨pk2 256 91 [[3149427683,419484503,9255118,-101942,1048,1056,-391,110,1,23,-56,-10,36,4,-10],[-6,-1]],5893,228,13⟩,
⟨pk2 256 91 [[3535704299,462079316,9340525,-127369,1639,1188,-472,-7,160,222,-333,-153,257,44,-77],[-5,-1]],9715,228,9⟩,
⟨pk2 256 91 [[3910417784,-147226048,22847097,-3310293,519427,-85356,14542,-2563,470,-92,20,-4,0,-1,1],[2]],12475,228,6⟩]
set_option maxRecDepth 100000 in
def dtA1_4 : List SD := [
⟨pk2 256 91 [[4493789344,-169189810,26255516,-3804135,596916,-98090,16713,-2947,540,-106,23,-4,1],[2,-1]],20568,228,4⟩,
⟨pk2 256 91 [[5015378610,-188827489,29302967,-4245677,666199,-109475,18652,-3288,603,-118,26,-4,0,-1,1],[3]],20568,228,3⟩,
⟨pk2 256 91 [[5788924179,-217951245,33822501,-4900508,768951,-126360,21530,-3795,696,-136,30,-6,0,-1],[3,-1]],20568,228,3⟩,
⟨pk2 256 91 [[6791894110,-255712761,39682477,-5749554,902177,-148252,25259,-4453,817,-160,35,-6,0,-1,1],[4,-1]],20568,228,3⟩,
⟨pk2 256 91 [[7594380689,-285926137,44371103,-6428884,1008772,-165769,28244,-4978,913,-179,39,-7,0,-1,1],[4,-1]],20568,228,3⟩,
⟨pk2 256 91 [[8847358506,-333100373,51691780,-7489569,1175206,-193119,32903,-5801,1064,-209,46,-8,0,-1,1],[4,-1]],20568,228,3⟩,
⟨pk2 256 91 [[10564361521,-397745018,61723582,-8943067,1403279,-230597,39289,-6925,1270,-249,55,-9,0,-2,1],[6,-2,1]],20568,228,3⟩,
⟨pk2 256 91 [[12180174189,-458579876,71164166,-10310904,1617909,-265867,45299,-7986,1465,-287,63,-11,1,-2,1],[7,-1]],20568,228,4⟩]
set_option maxRecDepth 100000 in
def dtA1_5 : List SD := [
⟨pk2 256 91 [[13866417392,-522066424,81016249,-11738362,1841895,-302674,51570,-9091,1666,-326,72,-13,-1,-2,2],[7,-2]],20568,228,4⟩,
⟨pk2 256 91 [[16120241231,-606922209,94184492,-13646295,2141274,-351870,59951,-10568,1939,-381,83,-15,1,-2,1],[9,-3]],20568,228,4⟩,
⟨pk2 256 91 [[18919363712,-712308325,110538709,-16015841,2513085,-412969,70362,-12403,2274,-445,99,-17,0,-3,2],[10,-2,1]],20568,228,4⟩,
⟨pk2 256 91 [[22510112266,-847498922,131518100,-19055524,2990049,-491347,83716,-14757,2707,-531,116,-20,0,-3,2],[12,-3,0,-1]],20568,228,3⟩,
⟨pk2 256 91 [[27316574961,-1028460790,159600449,-23124346,3628498,-596262,101591,-17909,3284,-644,142,-25,1,-4,3],[14,-4,1]],20568,228,3⟩,
⟨pk2 256 91 [[33945385913,-1278033519,198330092,-28735846,4509012,-740955,126244,-22254,4081,-800,175,-31,1,-5,4],[19,-4]],20568,228,3⟩,
⟨pk2 256 91 [[34040699677,-1281622052,198886975,-28816531,4521672,-743035,126598,-22317,4093,-802,177,-31,0,-5,3],[18,-5,1]],20568,228,1⟩,
⟨pk2 256 91 [[34040699677,-1281622053,198886974,-28816532,4521673,-743035,126599,-22317,4092,-803,177,-30,0,-5,4],[18,-5,1]],20568,228,1⟩]
set_option maxRecDepth 100000 in
def dtA1_6 : List SD := [
⟨pk2 256 91 [[34040699678,-1281622053,198886975,-28816531,4521672,-743035,126598,-22317,4093,-801,175,-32,1,-5,3],[18,-4]],20568,228,1⟩,
⟨pk2 256 91 [[34040699677,-1281622053,198886974,-28816532,4521673,-743035,126598,-22317,4093,-802,177,-31,1,-5,4],[18,-5,1]],20568,228,1⟩,
⟨pk2 256 91 [[34040699677,-1281622053,198886975,-28816531,4521673,-743036,126599,-22316,4093,-803,175,-30,1,-5,3],[18,-4,0,-1]],12475,293,1⟩,
⟨pk2 256 91 [[34040699678,-1281622053,198886975,-28816531,4521672,-743035,126598,-22317,4092,-802,178,-31,-1,-5,4],[19,-5,1]],12475,293,1⟩,
⟨pk2 256 91 [[34040699677,-1281622053,198886974,-28816532,4521673,-743035,126598,-22317,4094,-803,175,-31,2,-5,3],[18,-5,1]],9715,293,1⟩,
⟨pk2 256 91 [[34040699677,-1281622053,198886975,-28816531,4521672,-743035,126599,-22317,4092,-802,177,-31,0,-5,4],[18,-4]],9715,293,1⟩,
⟨pk2 256 91 [[34040699677,-1281622053,198886974,-28816532,4521673,-743035,126598,-22316,4093,-802,176,-31,1,-5,3],[18,-5,1]],7566,377,1⟩,
⟨pk2 256 91 [[34040699678,-1281622053,198886975,-28816531,4521673,-743035,126599,-22317,4092,-802,178,-31,-1,-5,4],[18,-4,1]],5893,293,2⟩]
set_option maxRecDepth 100000 in
def dtA1_7 : List SD := [
⟨pk2 256 91 [[34040699677,-1281622053,198886975,-28816532,4521672,-743035,126598,-22317,4093,-802,176,-31,1,-5,4],[19,-5]],4589,228,3⟩,
⟨pk2 256 91 [[34040699677,-1281622052,198886974,-28816531,4521673,-743036,126599,-22317,4092,-803,177,-31,0,-5,3],[18,-4,1,-1,1]],4589,228,4⟩,
⟨pk2 256 91 [[34040699678,-1281622053,198886975,-28816532,4521672,-743035,126598,-22316,4094,-803,174,-30,2,-5,4],[18,-5,1]],3574,293,4⟩,
⟨pk2 256 91 [[34040699677,-1281622053,198886974,-28816531,4521673,-743035,126599,-22317,4092,-802,177,-31,0,-5,3],[18,-5]],2784,228,6⟩,
⟨pk2 256 91 [[34040699677,-1281622053,198886975,-28816532,4521673,-743035,126598,-22317,4093,-801,176,-31,0,-5,4],[18,-4,1]],2784,228,6⟩,
⟨pk2 256 91 [[34040699678,-1281622053,198886975,-28816531,4521672,-743035,126598,-22317,4092,-803,177,-31,1,-5,3],[19,-5]],2168,228,7⟩,
⟨pk2 256 91 [[34040699677,-1281622053,198886974,-28816531,4521673,-743035,126599,-22317,4092,-802,177,-31,-1,-5,4],[18,-4,1]],2168,228,8⟩,
⟨pk2 256 91 [[34040699677,-1281622053,198886975,-28816532,4521673,-743035,126598,-22316,4094,-803,176,-31,1,-5,3],[18,-5,1]],1688,228,8⟩]
set_option maxRecDepth 100000 in
def dtA1_8 : List SD := [
⟨pk2 256 91 [[34040699677,-1281622053,198886974,-28816531,4521672,-743035,126599,-22318,4092,-801,177,-31,0,-5,4],[18,-5,0,-1]],1688,228,9⟩,
⟨pk2 256 91 [[34040699678,-1281622053,198886975,-28816532,4521673,-743035,126598,-22317,4093,-802,176,-31,2,-5,3],[18,-4,1]],1315,228,10⟩,
⟨pk2 256 91 [[34040699677,-1281622053,198886975,-28816531,4521672,-743036,126599,-22316,4093,-804,176,-30,0,-5,4],[19,-5,1]],1315,228,10⟩,
⟨pk2 256 91 [[34040699677,-1281622052,198886974,-28816532,4521673,-743035,126598,-22318,4093,-800,176,-33,1,-5,3],[18,-4]],1024,228,12⟩,
⟨pk2 256 91 [[34040699678,-1281622053,198886975,-28816531,4521673,-743035,126598,-22316,4092,-803,176,-30,1,-5,4],[18,-5,1]],1024,228,11⟩,
⟨pk2 256 91 [[34040699677,-1281622053,198886974,-28816532,4521672,-743035,126599,-22317,4093,-802,177,-31,-1,-5,4],[18,-5,1]],1024,228,13⟩,
⟨pk2 256 91 [[34040699677,-1281622053,198886975,-28816531,4521673,-743036,126598,-22315,4094,-804,174,-29,2,-5,3],[18,-4]],1024,228,14⟩,
⟨pk2 256 91 [[34040699678,-1281622053,198886975,-28816532,4521672,-743035,126599,-22318,4090,-802,180,-32,-1,-5,4],[19,-5,1,-1]],1024,228,16⟩]
set_option maxRecDepth 100000 in
def dtA1_9 : List SD := [
⟨pk2 256 91 [[34040699677,-1281622053,198886974,-28816531,4521673,-743035,126598,-22316,4094,-803,174,-30,2,-5,3],[18,-4]],1024,228,18⟩,
⟨pk2 256 91 [[34040699677,-1281622053,198886975,-28816532,4521672,-743035,126599,-22317,4090,-801,181,-32,-3,-5,4],[18,-5,1]],1024,228,19⟩,
⟨pk2 256 91 [[34040699678,-1281622053,198886974,-28816531,4521673,-743035,126599,-22316,4092,-803,177,-30,0,-5,4],[18,-5,1]],1024,228,21⟩,
⟨pk2 256 91 [[34040674260,-1281621813,198886242,-28816376,4521635,-743026,126594,-22318,4098,-800,169,-32,6,-5,2],[18,-4]],1024,228,23⟩]
end Chem

namespace Chem
set_option maxRecDepth 100000 in
def cfgB0 : Cfg := ⟨256,61,6,232,100,38,24,24,2,12,1⟩
set_option maxRecDepth 100000 in
def stB0_0 : St := ⟨pk2 256 61 [[1267650600228229401496703205376],[],[]],pk2 256 61 [[1002171042746206115433648488448,9712149832129932490816094208],[],[]],pk2 256 61 [[1476953520116653677841550970998,9952787114929155926325639455,-76703305613286177686860840,-1729179331348647394035832,-40037173026690843632891,-1024998235167561453370,-28059465383070378186,-802653986894143283,-23839740228018780,-751712297642697,-27703216628810,-1316316771412,-70188661996,-3221102033,-105393893,-2099097,-18929],[12676506002282294280192],[]],0,0,4096⟩
set_option maxRecDepth 100000 in
def stB0_1 : St := ⟨pk2 256 61 [[1310751531967772141373596370860,-1180973756632289527525309066,10142573722724446086523920,-76823787928052420800998,-324433286804534569842,-17480715192748632428,14666880750732463,1154832535619908911,-138916940867608118,2016446674563067,-43037379654740,287159235252,-9311483827,-320077805,-32963173,-1589883,-38564,-922,91,122,104,96,130,134,108],[396766377861654800771,1787446025211286611,1449541265723639216,124792960508812583,-1218467050977706,45564062632983,-21859600726,27854226862,-1083059526,-8322241,-648340,-13637,312,121,138,126,117,122,144,136,144,185,188,187,190],[21717246768568,-1824055554400,-20522487366,664817805,6348909,502465,8828,291,167,164,133,139,180,151,141,192,192,193,193,190,153,141,193,189,190]],pk2 256 61 [[1975571036404729423639006826661,-33326849922514292187630635518,552295728308267064453578466,-8075116015170803340775224,84133879188469993219172,-1341779974285271188171,4281162763355714822,-457109024217390200,7183501900265169,-458449541062492,-4524158016203,-736055821262,-41521468721,-1978555287,-56138807,-228332,1624,1012,-72,-66,-49,-29,-44,-32,-4],[11200242894302757150468,-115850710653650285279,831434665207477292,-43879990161365907,-323232470689904,-27055973043868,-564405575049,-22500679559,-450029843,-22575806,-505084,15760,-582,-42,-60,-2,-1,-2,32,42,56,14,6,31,23],[-2952024272624,139824960631,4987743677,245010335,13011900,75828,-5762,70,-2,9,59,53,26,80,43,29,27,26,26,26,87,49,38,30,30]],pk2 256 61 [[1197411648139915753086586941214,-5992770852380022892214492508,162701222015572069987187732,-1545011782225076819657484,30645960796820305302020,-40091657323149613980,9532930951174246474,438609825005210563,-16521884122385989,-194992173708763,-17733318244774,-715550281562,-40835824247,-1884396232,-64549330,-1383918,-22807,-324,-57,-41,-35,-34,-37,-35,-19],[8235550651154823078522,-23159014437267292032,269096724024674340,7511443690088543,81069873485303,6783365969404,117516450348,8494658173,-199880866,-5355343,-165432,2071,-96,-37,-36,-15,-20,-19,-3,-2,5,-6,-10,-3,-3],[11971385080202,-333568927080,-9837472042,141814591,4183591,94406,-133,11,-16,-9,0,0,-8,10,0,-3,-4,-3,-3,-5,16,6,-2,-4,-1]],87448289437514116,87448289437514116,19470908195071503⟩
set_option maxRecDepth 100000 in
def stB0_2 : St := ⟨pk2 256 61 [[628892196514355235741716919583,9859777205308252271829365797,135878092860492664087729635,5071775686431504083661,-397401874363752789096,409793616254506993326,13823080808923805087,134285285950701598,23211577054209484,403003990726981,6940677404408,312602634894,23027730084,1330250290,59752606,1862517,33751,45,-42,-37,-35,-40,-44,-37,-45],[-1971085970283387884829,-137175657612141831645,-2091392468539699701,-14757564979812535,195681264976609,18679979361139,426566656065,6503153075,331870919,15609885,656922,16061,-44,-66,-42,-55,-58,-42,-66,-57,-57,-67,-53,-75,-76],[27441974587660,1619238373389,26421830128,-171260886,-30406460,-1312250,-33815,-758,-78,-65,-71,-73,-75,-84,-71,-73,-75,-64,-73,-75,-73,-61,-80,-75,-80]],pk2 256 61 [[634187244550976015737696924247,11229271651895115774216931576,121598917166734550387963985,-2395832408463238023956167,6894354488092746348004,641766212181466326132,10444848656248790088,763335397516392534,-21706865894659878,-916670090286870,-21719879338493,-38525725838,4321110589,267930259,6203151,-487186,-42385,-1776,-87,-35,-43,-55,-37,-37,-53],[-955909280350525222076,-146858375336688302919,-475135679471050573,104144835393749649,3165815537104055,38937293888183,626138485251,30078652840,935069371,29316844,527196,19,-335,-49,-29,-42,-44,-44,-50,-46,-45,-35,-19,-32,-23],[26799565764305,385775525425,-36843849817,-2495818473,-63339982,-606592,3834,61,-34,-25,-52,-47,-29,-47,-45,-23,-22,-21,-33,-20,-43,-43,-24,-20,-20]],pk2 256 61 [[597020088258920134494705841410,4099054565631236829552294313,90179714682337891964168368,-1114342180573285999505961,15972128263211666907388,156040529980382439656,5431271619452609174,443294119334796700,-10029885377522625,-271333497025226,-10070475223532,-234663372706,-10550432133,-420239560,-13934067,-438308,-14862,-618,-91,-70,-71,-74,-71,-71,-69],[1985117200975918269088,-63560865528245418586,-330461001271316059,23453303168686787,867565371927773,14287394839504,310553568894,13262287619,260416754,8024953,173516,2060,-121,-75,-69,-66,-69,-68,-64,-67,-63,-59,-59,-60,-58],[13934352735874,69886924079,-10644884384,-610190701,-16541264,-276433,-4286,-158,-66,-63,-69,-68,-63,-66,-64,-60,-60,-59,-59,-60,-63,-62,-60,-60,-60]],2681998615386327476,2087454000452053709,466206790565201456⟩
set_option maxRecDepth 100000 in
def stB0_3 : St := ⟨pk2 256 61 [[1267650600229163464601075110569,564799025516110763,-1738038294974814650,709489936515673860,144635308295772230,94299814417427706,-559695011085835632,-1593293622952309340,74952619218118696,1292930021230641,20931860954422,542050414854,24320000939,1280608126,61998979,1965123,54486,1130,-177,-150,-152,-224,-253,-155,-179],[1744298120408995186,-406911455583729369,-1149213306649948137,-67567722697255343,-4276825119795115,4568436580281,-349924597649,-46665947826,-800136463,-8068202,-40474,1696,-1137,-218,-291,-206,-262,-275,-289,-241,-272,-343,-239,-354,-348],[34092375485878,1048303706127,-14146429023,2326493256,43392934,-947444,5172,329,-281,-358,-300,-339,-380,-372,-304,-330,-297,-358,-348,-330,-362,-281,-354,-342,-404]],pk2 256 61 [[311475796285248215813595137528,10148337487613592368878972748,196766529434800130039944577,548366040702186257400626,-393382910594469468096,426937399833799545596,19631346497237853962,416310492045629733,11656746957702362,388330917373083,12761240581883,501528095600,25510705095,1389258829,65326438,2238309,51104,473,-152,-127,-124,-165,-160,-137,-161],[-1225978438462457265881,-158544110875247274164,-3402062888947100244,-16535170357819236,564650256775718,3224814872718,-32018190745,5023748476,196353211,6055124,197662,3376,-498,-180,-161,-162,-177,-171,-191,-174,-176,-191,-157,-191,-182],[29722443513501,1898893638429,45415933906,-30202639,-21531309,-535933,-15187,-679,-185,-187,-189,-197,-195,-210,-198,-180,-182,-188,-194,-178,-197,-186,-188,-189,-204]],pk2 256 61 [[457062874319298518503501074998,4335507469655747192440580864,77534981417450264217321827,-433296049943661046022048,6957945206676929078453,155239463627093884370,5449141741161874048,-10275864937433216,11964412305550012,200691453634914,2365242566831,102816772772,4536791224,298458581,17344255,611534,15251,72,-140,-111,-116,-148,-141,-119,-137],[577665172808769530750,-60322825739876332276,-807831478292748975,-9421164581504254,-309024734783273,3564428915606,28527254427,-2212441555,-17914445,2442464,67420,1333,-410,-143,-152,-139,-152,-152,-160,-144,-152,-163,-142,-167,-164],[16784528705658,562728923998,5988705513,200677143,-354581,-314442,-2982,-192,-151,-168,-161,-169,-173,-176,-166,-161,-160,-167,-169,-160,-171,-159,-167,-170,-179]],46273368751478113571,28062267572917879422,8043612927503031461⟩
set_option maxRecDepth 100000 in
def dtB0_0 : List SD := [
⟨pk2 256 61 [[66354522998,-8046213770,-390459230,-25829677,-2132753,-200542,-20381,-2178,-240,-27,-5],[-603,45,5]],621,228,40⟩,
⟨pk2 256 61 [[66354467307,-596294231,-127750012,-17270278,-2428207,-349012,-51038,-7546,-1180,-199,15,3,-14],[-98,-4,-1]],621,228,39⟩,
⟨pk2 256 61 [[66354458609,1755639585,169592714,21473913,2867259,398071,56765,8270,1257,163,-22,14,21],[11,4,1]],621,228,46⟩,
⟨pk2 256 61 [[66354456812,1744768761,128278624,11969063,1170102,119280,12504,1300,153,64,11,-18,-7],[-19,-2,-1]],797,228,51⟩,
⟨pk2 256 61 [[65561742047,1439228841,72857657,4879621,334500,23929,1760,135,8,-1,2,1],[-65,-7,-1]],797,228,52⟩,
⟨pk2 256 61 [[59374753931,1163515838,39456981,2017293,100784,5235,274,35,20,-17,-20,6,6],[-110,-6,-1]],797,228,49⟩,
⟨pk2 256 61 [[56199544355,1050941344,24284045,1009932,39420,1581,108,-7,-76,11,64,-5,-19],[-149,-7]],1024,228,47⟩,
⟨pk2 256 61 [[56414052233,981883969,16246064,574107,18690,619,-16,-10,58,6,-45,-1,13],[-161,-6,-1]],1024,228,42⟩]
set_option maxRecDepth 100000 in
def dtB0_1 : List SD := [
⟨pk2 256 61 [[57624353673,-343794445,1011820,99868,-683,13,1,0,-1],[42,4]],1315,228,38⟩,
⟨pk2 256 61 [[61765495103,-368501037,1084535,107043,-732,14,1,0,1],[46,3]],1315,228,31⟩,
⟨pk2 256 61 [[66354452048,-395879355,1165111,114997,-787,14,1,0,-1],[49,5]],1315,228,28⟩,
⟨pk2 256 61 [[66354452048,-395879356,1165112,114997,-787,15,1,0,1],[49,4]],1315,228,20⟩,
⟨pk2 256 61 [[66354452049,-395879356,1165111,114997,-786,14,1,0,-1],[49,4]],1315,228,16⟩,
⟨pk2 256 61 [[66354452048,-395879355,1165111,114997,-787,15,1],[49,4]],1024,228,15⟩,
⟨pk2 256 61 [[66354452048,-395879356,1165112,114997,-787,15,1],[49,5]],1024,228,15⟩,
⟨pk2 256 61 [[66354452048,-395879355,1165111,114997,-786,14,1,0,1],[49,4]],797,178,15⟩]
set_option maxRecDepth 100000 in
def dtB0_2 : List SD := [
⟨pk2 256 61 [[66354452048,-395879356,1165112,114997,-787,15,1],[49,4]],621,178,17⟩,
⟨pk2 256 61 [[66354452048,-395879356,1165111,114997,-787,15,1,0,-1,0,1],[49,4]],621,178,20⟩,
⟨pk2 256 61 [[66354452048,-395879355,1165112,114997,-786,14,1,0,1,0,-1],[49,4]],621,178,24⟩,
⟨pk2 256 61 [[66354452048,-395879356,1165111,114997,-787,15,1,0,-1],[49,5,-1]],621,178,28⟩,
⟨pk2 256 61 [[66354452048,-395879355,1165111,114997,-787,14,1,0,0,0,1],[49,4]],621,178,34⟩,
⟨pk2 256 61 [[66354543113,-395875399,1165153,115006,-786,15,0,0,1,0,-1],[49,4]],621,178,42⟩]
end Chem

namespace Chem
set_option maxRecDepth 100000 in
def cfgB1 : Cfg := ⟨256,83,6,232,100,38,28,34,2,14,1⟩
set_option maxRecDepth 100000 in
def stB1_0 : St := ⟨pk2 256 83 [[1267650600228229401496703205376],[],[]],pk2 256 83 [[311672259160242427756898418688,9938239791383613382997311488],[],[]],pk2 256 83 [[457146803475891185781506572288,4245502970308901756947838268,-6281932872279728409354660,-386778807913960657067420,31442737452521436089560,-1919772185504423797039,111269878517752463470,-9918518763677404877,-2653761998714156934,9810876027616058116,6619772999916903569,-14518422935452028981,-7906183992365142480,10873869125713837661,4940605365872210185,-3239278769289217166,-1269650464851736713],[12676506002282294280192],[]],0,0,4096⟩
set_option maxRecDepth 100000 in
def stB1_1 : St := ⟨pk2 256 83 [[4827447698295085456318424674987,-144509619010481800416444020852,4008387172175214978243617896,-114241257215034817903948180,3345520732480106535518104,-99855222314429481255508,3376836590195527021562,-282759807079592727080,-869897590219966207604,183881241691735328784,1127974237453960776895,-115765574452177226935,-697352800742209513339,75968932072580243283,203788609057850706864,-22268779886745937474,-2063185265637335592,110368557928919389,-4614075138738694,173783279294101,-5731199028747,88308728066,-351006931336,74999221165,169621576143,-33910640666,-51532546849,10412975274,7813769499,-1576607552,-117901158,20312013,-358297,-18982,2831],[4938733941371013409888,-96056818964590791991,8692640819357619691,-426228913351928794,16638711544744859,-585381779258818,19951334968829,-995040189759,-2323582344077,296278720796,2976969516763,-23956850696,-1786815884583,-3248194371,488338439363,3076692053,10626358150,-511862197,15389055,-322268,5698,56,-667,750,1686,300,190,728,1059,243,1108,255,739,1032,432],[-87202063157645,3392020819748,-125681753121,4517160858,-149768114,4700922,-152693,10975,26128,-5323,-33123,3859,20884,-1629,-5377,1106,478,1058,261,755,1032,434,1062,428,720,273,1063,449,720,273,739,1032,432,1062,428]],pk2 256 83 [[982045878106547240485042844236,1604062973469563227280300486,-19174326269821793007669797,382556994115433267778033,-8965368768897172398294,247921608560241153909,100086057674565916219,-54229247737045416507,-270578044611896906475,46793585549376854572,348687525000438334101,-22647337176584290248,-215078648551219410062,15129083187993831934,62919101555037639099,-4438121324195981930,-686144890617792421,15096376972501251,-405055472144056,11524391201661,-84796488134,-41405694759,-176362229785,28046779536,86789226686,-12281751449,-26411938748,3775506589,4047116149,-570438700,-73310297,6846234,159205,-12172,287],[-51839261446392963258,-4711932738178017119,1865993033871320816,-47973022237227616,1196570562395078,-28568078523431,661030822863,-53316238538,-350908447339,15517900541,438821832330,37898422388,-254537014855,-29747979369,63763908012,9045029831,4272542725,-57355426,-303076,54059,-2366,-418,-775,-402,-64,-438,-516,-384,-274,-503,-279,-505,-379,-291,-452],[-25843336536878,216632061842,-10170699823,252769489,-4183032,41716,-4929,2353,13242,-2702,-17988,554,10412,-995,-3497,-245,-441,-288,-505,-379,-291,-455,-290,-454,-382,-500,-285,-454,-382,-500,-379,-291,-452,-290,-453]],pk2 256 83 [[1288944692326814998412089309154,-29607871112650183883795670475,924924863797034555475293815,-27264931254232930635626980,818629498536764269002484,-25152119795542294192454,899156736090475106405,-83503235126551741267,-258078668313269898196,58202241690434604128,336117780580740366468,-40343843814788862093,-209910428581500375476,27290670778592123631,62863050859730476488,-8029963564168171794,-1344456582372738884,29454435108177393,-1197042068966997,44636015802645,-1414288043568,13166589796,-126437663518,23964600160,61319908957,-10692476003,-18570680467,3283669602,2800685804,-497613818,-38798870,6530925,-45820,-7574,688],[8481836618667492919304,-24399176591348897973,2440897868647643214,-111957019762034042,4309700205843519,-150679070054556,5022449220595,-208428311151,-322982785225,47443481195,415084110342,-8815621780,-246809971957,1105536770,65268384400,246385753,2522382998,-147626128,3612470,-65078,772,-178,-428,10,331,-111,-165,21,128,-147,150,-135,31,120,-82],[-17240483635581,1004893551481,-32745417372,1152196362,-37430638,1159061,-38798,3236,9692,-2022,-12763,968,7688,-695,-2284,139,-72,124,-133,35,122,-83,136,-86,19,-129,141,-76,26,-123,33,121,-81,137,-80]],229770863076358,65744983282591,51159918731846⟩
set_option maxRecDepth 100000 in
def stB1_2 : St := ⟨pk2 256 83 [[10062360742923222558138395982738,-564383670959744758740113730630,25245227690958036891030629895,-1026600265511332121706470105,39667879566772796091836689,-1484499708578716933282920,54444866544392195510657,-1021178230172538895757,-190121905155647877577,-1377815140988681370691,447161689921391678158,1079894736766019736710,-252162246196626406847,-334147605760718397370,18558226735277637794,17890072782619642531,4567045053769264754,-755954784861081753,61517686086463217,-3911966558586360,218335954266474,-11623362509424,-410319922898,264481398522,368479710825,-52481898249,-85061137838,-4785548172,9647295571,2375016225,-402749116,-150907029,-13154346,3037368,-305828],[21544414062529042725574,-1044418662134929767618,34328626571707698837,-330071544240889111,-50188046792712195,5001947561076324,-321641026532356,21748413568383,-2087578398273,-6379501417242,2230890667423,4800200358873,-1329445965526,-1243027229903,177006022051,-46262874205,-5068055054,1412418465,-35079353,-5737612,880593,-72425,6641,8866,7122,6842,7260,6809,5813,8037,5832,8124,6684,6016,7556],[276801265451289,-28347315257890,1947167196104,-112504765118,5779083928,-271217008,11814605,-690449,87586,317560,-97523,-239426,64506,84948,2877,1803,6066,6128,8048,6720,6017,7627,5929,7591,6768,7936,5816,7633,6771,7942,6741,6010,7554,5943,7586]],pk2 256 83 [[10371725563127386316550583822343,-641436626428119380223229947125,30537964805852446793516718904,-1300940603564765246156958004,52161099391202274601191624,-2011428128555485966212428,75367892225427276431214,-5278843311812936892325,749592466383419300248,3667261290085586402229,-1108398535157833612938,-2931090919858767266382,596114383661274906462,951144859955902445149,-14629120392560702773,-69109661668494063910,-19406211382065198975,2214229910240408719,-160385288159766024,9513639363987218,-502867646036001,24789544062128,-693944828652,-69847369003,-181184752023,19605830185,43956740386,3448977442,-5408551661,-1328843738,213872875,80771977,7436671,-1572748,165107],[24243900764620502819813,-1088304828737521740547,82399732386681697508,-6004508129429524604,377204310757885519,-20918368213531277,1053267565438957,-60674761096499,5377945699649,16295791364406,-5713166449386,-12264783665444,3422669734177,3183750614029,-472025181303,113784605118,17662095404,-2666630366,154708599,-4941548,-15270,23101,10825,7366,10295,5943,6808,9248,11561,4913,12701,5010,9417,11619,6487],[-717681263204249,68978696764448,-4522492954329,251403394321,-12620685849,590024991,-26149314,1205167,-65679,-110217,46857,99421,-17908,-22589,8775,9526,7798,11908,5068,9615,11612,6549,12055,6446,9207,5312,12101,6654,9193,5320,9448,11620,6478,12072,6444]],pk2 256 83 [[4837416049644036098101373275882,-290196862199871266061192738534,13737566786039499597015608950,-577772152734583087263116989,22872655815274313212474526,-872413254885659226693876,32440808216424486403940,-1598031548813702364470,142720941405258026783,606436533880952752732,-169602007536531012089,-493229658219401693215,85952688616636321819,166956078081804235729,3463199848927854188,-14801549695493014208,-4450057951807594387,375938319031623833,-25117646199065112,1416933678124134,-71834244412799,3329389848514,-257526749309,43613005430,39178792190,-7458409107,-8554736591,-170966156,880799729,207526285,-41694415,-14242422,-1027633,320670,-32181],[17236330867243696320870,-561342838713738669969,29653028371469703019,-1600603801618271049,82537348987492091,-4012511664223672,184225816131131,-9741767587038,818901650548,2424164472111,-859268738840,-1823424408943,517382787298,473009755963,-73323106319,16887198842,2925869463,-359389771,29816345,-2555063,205909,-11899,4199,3801,4148,2947,3263,3808,4153,2963,4454,3020,3805,4215,3259],[-107848348198826,10478943994164,-654120933734,35139767568,-1725327233,80162143,-3594823,133285,4139,44784,-10976,-29816,10424,13648,2685,2714,3245,4316,3011,3869,4217,3290,4313,3255,3776,3055,4300,3323,3782,3059,3836,4221,3257,4323,3260]],50748824500109169,50748824500109169,11299542955102432⟩
set_option maxRecDepth 100000 in
def stB1_3 : St := ⟨pk2 256 83 [[434311860885723542976029342889,32977062651257499500631163353,-103121664084143305905533143,-39414951266362070123086558,1941351878164851263414803,-36221430390848114189645,-1443606671031086730943,235926353134569382081,156633265112117801298,-138095835927361638115,-222704456663833998022,117413323383078167785,172565224349596976183,-36135533443774609716,-61487345045184039057,2666084764789189300,2373700097709659341,86366247817786129,-6270299023020246,74086495180151,9027858607119,-896598442796,-72648935687,131264910628,65783527001,-53188773882,-27572211116,12287994891,5866767356,-1358287074,-319235692,40128885,6999443,-142237,-16983],[-1098080743554982281600,-27022841619190787983,472978806034709723,-349098165205602294,13536682833110343,372111923294925,-60443926078274,2988007801101,-272860631666,300099271392,280028722247,-331137222148,-237328229934,184597557266,104666033453,-47028123453,-12597815792,-118522174,3056716,-1212214,127178,-5374,-1497,-1157,-1139,-867,-1009,-1190,-1327,-896,-1377,-928,-1146,-1342,-1013],[52584436402487,3424159435391,-116287199795,-1705966282,282233955,-10693553,51292,24730,24975,-24758,-36639,20207,26984,-8394,-10999,-58,-601,-1345,-924,-1163,-1344,-1021,-1346,-1016,-1146,-903,-1329,-1030,-1149,-904,-1153,-1342,-1012,-1347,-1016]],pk2 256 83 [[19267386355161288554172198945800,-1235965547098219216329287479582,55868209945549428637840210987,-2245448727992229333423566679,85879792886912245251943451,-3198139105708075587963934,116311509682784389832456,-3891318261904580567384,533627482616720497182,-391896179833239889578,-512941456790543135117,331517077792873334933,380595301115901568071,-110593007048256555441,-127051637232937909947,14193693328709771203,-1278400781391703813,-114978381081598155,6090571103334441,-56685110424915,-9541568889561,884833381674,62309665536,-117214541663,-59534537752,47896526819,25237003003,-11179080736,-5517575068,1238601699,341890850,-31909215,-6533781,60884,30287],[47665948145945636659433,-2158012545823739915899,78431085991018746877,-2535353838216653766,92225055001644717,-4127669828318829,189012356103673,-6672840658901,1726710894173,-1339129797158,-1956837627259,1066575565983,1443114149685,-273495986394,-471472293088,5444587159,-8726552318,944333757,-34513899,2682648,-163778,19319,13579,13832,12688,13261,13979,13929,13362,14031,13896,14196,13858,13697,13939],[140023859341890,-9555189887037,337080155546,-6825548839,37501378,-854782,336395,-21458,-9139,32061,43079,-3872,-12760,18017,21456,13248,13818,13698,14145,13986,13693,14078,13760,13975,13885,14059,13623,14126,13884,14073,13953,13682,13937,13796,13970]],pk2 256 83 [[5287953640928290478463109023652,-318401167469864508488213048737,14894176997454578149880306441,-618636498791948228162582042,24149364265942603046194067,-906931523108919901163798,33126343666235239664213,-1159823977187103369757,94637307656151188393,-43511289699418946865,-67016247986984431199,29359427060570060182,47641850809677649066,-2977662445849813727,-14114360052569579620,-1878812592220588291,-1087854038990744418,36145655824723335,-1588011461305119,63290575301882,-2376704806961,88782961461,-3104231834,-390589394,-212300123,277822569,127670653,-86822443,-46248440,10916903,7401474,524227,17811,-7456,3318],[17799969921092002859607,-638388506286881652334,25007550690959068186,-984158637529587634,37624423121758850,-1387637062394978,49815011379913,-1675967802245,250995405327,-147750945330,-241757477706,101827178474,173611249888,-10100662766,-52367732391,-6753028449,-3240591770,75722774,-2933893,156324,-1337,3531,3512,3571,3390,3392,3570,3648,3547,3549,3721,3595,3622,3638,3569],[27991091573271,-510421614023,22939241516,-989518619,38336020,-1372902,46609,2363,3376,2967,2992,3517,2930,3159,3281,3586,3638,3655,3580,3665,3641,3604,3675,3577,3628,3579,3644,3617,3639,3587,3656,3646,3569,3688,3583]],1129916524249422892,10719862336995257214,251582976102410566⟩
set_option maxRecDepth 100000 in
def stB1_4 : St := ⟨pk2 256 83 [[177541826369845139133402210743,-818744750390692377694647224,39130738215201089072960255,-555283835988992943335864,177346608768317920555179,1427906502187850900446,50781571282554175783,-22357495894054216609,-2751976198376464734,1893843145769138509,4106427640838025166,-2050048458880935553,-3204230022836996090,933627836237153249,1168079111344324043,-133096624683560784,-55037290613799078,-1421875078739138,19628399932979,5576773952615,388967212506,5872029680,-1025544897,23207974,39881000,-22142255,-15458647,5156569,3517477,-325906,-241399,-48843,-7620,255,98],[191842761388058747417,5226782597717099236,61205332290894493,-22268035417076398,-1493186878627492,-21220189368197,4029780795935,82956164944,-16025090243,-315420712,3105465747,965978264,-1841214467,-1348412432,231564249,554107367,212097617,2584222,-807119,-105470,-4934,110,10,-8,-4,-11,-11,-6,-4,-12,-2,-12,-7,-3,-10],[-1128074523004,-31569819190,1303338041,259664835,14790391,-71844,-39666,588,128,-22,-33,-12,1,-5,-14,-12,-11,-3,-12,-7,-3,-10,-2,-10,-7,-12,-3,-10,-7,-12,-7,-3,-10,-3,-10]],pk2 256 83 [[8819399823458897324585081451044,-499864883963325701482185402209,20194422893538713344149472039,-663062888063666126764843381,18124508142097227600113292,-352296663509982409219432,-2464078836826746443878,856990884111757249110,209860179756811918096,-141610454766079662693,-326903303106453747375,149523042940184268913,244565506314832963268,-60318533339486797821,-82366151901909083006,6108161730730898798,449732374772136717,7496128793285081,-101626651239384,15287513523140,-1218406181601,9668575702,-11314225601,8743558761,6254130427,-3633354920,-2362222692,833119679,436476264,-78721577,-9131395,3638259,659454,-377,5593],[21240596779650455730969,-602747344278132012899,7605874270409997427,-10482990417925610,-6260140134595261,538621617894376,-30072505356646,1263870557731,528171225040,-208887061705,-677135125417,172621245592,482387503113,-13553279637,-142424384299,-23413910229,-10121997539,227667971,-12436170,340690,5548,5437,5329,5535,5060,5434,5693,5594,5289,5754,5515,5814,5587,5434,5670],[84602311343274,-1105927213509,45040627150,-1041813771,-1221088,647109,-42642,11976,7687,3228,1218,7384,7450,4059,4132,5770,5823,5439,5794,5639,5431,5726,5463,5682,5597,5770,5411,5745,5598,5778,5628,5432,5670,5481,5683]],pk2 256 83 [[3919831841485755573718102306957,-228830048852121333970429986690,10165479408389945339743325435,-393040442796755438958611573,13974360140706213960926262,-461073749763546802197865,13838043607484900388146,-344296071835713311726,49572817613172152632,-17506622940628239197,-51340745819989510302,14855767104088609747,36355849731969347193,-2191357004544406597,-10674194098880741659,-1432876825278074884,-799173395048025076,27027017821127773,-964636481320651,37733757902678,-1325465150515,42814860064,-1854417660,196494968,315363205,-20503070,-98295912,-17089241,7871476,5482728,2715773,301321,74653,1168,2452],[13097179619564728899178,-396091712401002896343,12901214993138721816,-447063254141510700,14358815476604960,-426757545455333,10571557581460,-122173001919,142995548546,-56085702674,-174826240731,47686661576,124778317434,-5995973441,-37042258673,-5200810773,-2509335328,27309673,-2115144,65698,223,2487,2509,2546,2415,2420,2553,2607,2532,2536,2661,2569,2589,2600,2551],[20635305014001,-124422030709,10706156019,-339123866,11291101,-283469,6799,2772,2550,2063,1886,2564,2258,2225,2272,2560,2605,2612,2560,2621,2602,2576,2628,2558,2594,2558,2605,2588,2600,2563,2612,2606,2550,2638,2560]],1573534624865585185,19169769966013842947,350357318817727952⟩
set_option maxRecDepth 100000 in
def stB1_5 : St := ⟨pk2 256 83 [[342086974305078313042761329223,-3087956209691505377339080945,127705438945958781662026011,-5933380347309685324183334,254399852524992902248086,-11024752043149967659471,569705726827794029418,-24011409085887365554,-2232739822054322344,1374157839892647511,4840115523860923231,-1695115200160189730,-3467346330427502653,711953748796266105,1074804581304638310,-205730770221193040,-88712503914839215,-2609208455088649,-28636179711130,80794793529,13640402876,1696352643,101705169,16513386,21563490,-5140122,-8222460,495158,1744107,255109,-112460,-75243,-14278,-158,-9],[351030335889410109021,2481319243771238230,446780614801244754,-1095770510314391,-28433957497255,-12037265193235,-1025928510110,-13674112725,117840213,-1997823919,1490388398,3480704834,15333475,-2986016776,-881025137,860062703,373783176,11940037,189662,-5314,-529,-77,-14,-14,-9,-21,-20,-12,-8,-22,-5,-21,-13,-7,-18],[-1902266382894,-75310502125,-1638999597,4064195,1622659,202455,8869,-115,-51,-18,-34,-32,-20,-8,-17,-20,-19,-7,-21,-12,-7,-18,-6,-18,-13,-21,-6,-17,-12,-21,-13,-7,-18,-6,-17]],pk2 256 83 [[2699363322369812558609459474625,-140299180075725375898192634965,4477260981439136378850955198,-88354470227568833797533820,-358698718687386466385085,161002927929523281507950,-11640193611449405716638,661185540660602806474,13657754069875177791,-12019699212515228565,-63907420203944724281,13624732776981004967,42381035688367923709,-1871755025579901226,-10690024130513140815,447489400608501096,-13229510219465180,6927149469913278,-223794888658969,13286281248875,-398535231820,13405186268,-1882177153,495493072,720065004,-185442612,-211885631,48556467,29631225,-9991734,-1077178,902455,176012,1127,1572],[7114794090715980504190,-24984318904604944572,-6733723292284648763,270200953506073387,-7599321422450476,87464750173078,3797461089652,-286930783551,119281824177,-2944182242,-130660528230,-11282298874,79461697022,26637439313,-13241419674,-8010146935,-2811825259,47672315,-1800443,-44213,4300,1414,1588,1621,1489,1576,1661,1649,1565,1671,1641,1693,1644,1612,1655],[22772808196457,227907987451,-1733886525,25967857,-1906306,579812,-52059,3998,1899,1219,720,1829,1802,1335,1351,1679,1702,1615,1686,1663,1611,1673,1624,1659,1649,1680,1608,1680,1649,1683,1658,1613,1655,1630,1659]],pk2 256 83 [[2403572651257798384249404639293,-133028613281327337422811958955,5347432388888819537121853358,-178449271557860105205669951,4963915497042792603562319,-97273418573402635993546,-465104996649302860352,204447757963214333842,1670411260679424486,-624883193763569555,-22891767654241881994,-278879308088388037,13812662473132023293,3576877923161641793,-2372734336302082214,-1138988740016248797,-485485974546242128,14803556160018107,-444505097409562,14800055947366,-373853351169,5708299776,48217005,-76206792,67824247,35259369,-7559250,-11105021,-3352013,570649,797923,213599,45019,800,1402],[7931252992051916280281,-157813374388928334470,2325287157316706661,-15305085900645883,-1977995718019398,157675445686890,-9649818920925,531418941445,32231298194,-3354277255,-77302195086,-1456839462,47254740587,11912249545,-8336889914,-3604439659,-1518388564,993894,-583910,10305,1221,1377,1449,1468,1388,1391,1471,1505,1459,1462,1539,1483,1495,1502,1471],[12194388593786,151419623782,-821969572,15677227,-886227,126917,-6562,1926,1408,1220,1110,1429,1246,1294,1324,1476,1503,1509,1476,1515,1503,1485,1518,1475,1498,1475,1505,1494,1501,1477,1508,1506,1470,1525,1477]],4851926356239257666,21743642625763626392,1388295334353615719⟩
set_option maxRecDepth 100000 in
def stB1_6 : St := ⟨pk2 256 83 [[582910804254454093597189629009,-5513361382108786960148279028,213805734459283781691387512,-9180103333743698666975606,366490603567399513199815,-15404267083579920375461,681780636053661431753,-27561757159793267627,-174465348773084229,-140297031561090479,2818323611577164716,-1308500654142838049,-1874879884609007432,967580928362316214,501012630524496593,-277070464913911579,-130463694062631600,-5475655773931662,-44895661852834,-1044214561016,43368890426,-1882739542,200382280,-5062629,8316904,5001703,-2972269,-3073730,579788,1033828,49997,-139070,-29424,-350,31],[490394264558906227351,1610645379873355536,584933672332369257,17775596270003188,-693990366436151,34917399059641,-2550409695266,35713559316,-3843656970,-4750411307,-3100492353,7209783158,4019123410,-5307183229,-2692762229,1507035288,700136208,28275191,527172,-4093,-448,-82,9,-43,5,-43,-9,-37,17,-47,10,-39,-8,0,-51],[-3234988110613,-156975269532,-4075739448,-24773480,406999,135611,13003,470,-52,0,-28,-51,-51,-18,-10,-31,-7,-31,-11,-33,23,-42,9,-25,-13,-33,-15,-21,-33,-18,-34,6,-29,11,-44]],pk2 256 83 [[1044362213008637706703897490871,-53846182273409560164243038011,1553315417986564967300871040,-23038137505092504221026397,-574476061726799233495715,71966022047845267053225,-4351154013965400492298,221080239152658378566,-6987004279786154625,4055948574924999567,-5651466203657104879,-1223047349077280686,2337424508287160795,995298913132767430,454547590068256050,-346435519528612141,-114023500123554840,4930786898739900,-138126149143037,5373784717405,-99515880497,1399395129,170890818,4881951,2636745,-14809901,2754024,6825355,-616710,-1969284,-87892,271372,56323,1048,489],[3200815352540406024383,10859793159530355250,-3442725990585156371,93345769140614691,-772083657989721,-92885736434928,5597475981245,-250471031827,17355265466,13994489526,-9209328915,-11565409902,1245918937,8548427078,3741043806,-2488107518,-965264804,2820020,-10046,-39959,2086,383,537,512,500,499,543,531,533,534,553,543,532,524,535],[7104605218061,228576886256,-1148050519,-87028663,1157687,383023,-23848,1436,441,443,360,545,430,416,471,532,555,511,553,545,549,523,549,541,524,528,535,535,546,542,540,548,535,547,534]],pk2 256 83 [[1501104984523507181003165667177,-77803679574282201441086190494,2786999161110404071067011328,-75455436897905030826377082,1175986165799188142843500,30381946211487457350320,-4303145038063933745856,293015762017141526345,-14328291127843887875,5492539212258121387,-3460937225017263812,-3543941442896978398,514644307800132530,2744625347662981146,1218609201165126606,-874366468498464269,-308526974304729552,7805503326226572,-197616150388028,4697007799217,-15204006750,-6108543653,578464937,-40224151,-7935342,42544,4792691,1911450,-928425,-988669,-24668,139986,26542,597,765],[4852784536597894508162,-49521559570096910946,-1441722994287403964,107458861016347670,-5135773237476496,208856290793883,-8671435559332,341183407716,-6190974714,14706505045,-12350935139,-9657857295,2976396494,7258542189,3410377939,-2175140166,-879678090,-6444866,43382,-7139,1079,726,798,804,759,756,808,827,804,800,851,814,823,830,805],[6931934964812,207881417257,-3449651394,26432277,-234063,65873,-1339,1015,725,682,644,767,629,699,734,810,829,831,810,835,831,814,839,812,823,810,828,821,824,812,830,830,807,844,810]],26748273453560812613,34349589444758270103,5955670261144399684⟩
set_option maxRecDepth 100000 in
def stB1_7 : St := ⟨pk2 256 83 [[993186765413219353825956206000,-4543886105220775284540282041,154719419684120252754361349,-5931389423104690565000723,203265187255408168654501,-7427289979159914675316,283067119090024085596,-8183435295750322114,-4095027292183388885,-2883524155114384268,7505998265311459260,2640909152795585550,-5555157150371230732,-915646139202491578,2955070277282813329,-331938761051289320,-211249959692704033,-16253374259235078,-171328305323354,-2806827702683,55524500334,-3695133579,179234825,-82671297,50999599,50205926,-24785725,-17910749,7320687,3210968,-217620,-456767,-84312,-1088,174],[369991453049550560801,3111711739738013225,363305844701352757,98180776546326331,-2736685775210754,107928510399038,-4210642638699,-989536231,-1340880041,-8080881255,-15720433758,13768873491,15619964543,-11110137054,-9341333268,3764336098,1857752608,107955338,2189726,9268,-2991,-95,-97,-96,-86,-115,-115,-104,-88,-115,-87,-102,-92,-68,-143],[-7364452330793,-470607654415,-13611223942,-244802174,3001442,-102967,43924,620,1,-6,-145,-256,-97,-13,-107,-129,-110,-89,-105,-116,-57,-128,-90,-111,-64,-105,-94,-89,-134,-102,-112,-83,-97,-61,-131]],pk2 256 83 [[579883911961711278451154538782,-31738745935206953878161508268,984861553917142005374483980,-19869145295109452676089189,56163859791473444881267,21122913024715983400679,-1525119447783637079895,84221678049869626672,-3050052032105279672,2693361659712238440,-1259657898514986853,-3208513520688924302,415666414699902991,2074306695829046689,-85784768705275971,-408513373041537532,-159886209044451201,2600942061968559,-79064090318,-1583392843544,164847461425,-9691070555,615226890,-72519343,35251012,15932145,-16797771,-2198445,5390163,-1072643,-362710,79715,30688,2227,159],[2075675265061060372228,-167505587075731891,-1533596058616561148,48665044786322301,-1371699851340343,42790515770706,-3457169176035,174948234719,-7220874892,5577641812,-3054218167,-6002322613,1179401432,3676910717,-349633426,-639821016,-286092756,-17480234,181713,-36694,1135,61,155,132,140,121,150,144,163,134,170,151,143,161,124],[1675591944677,164257800836,-591487173,16208173,-3661199,474278,-14012,587,102,112,37,99,101,102,93,142,163,139,159,150,182,124,168,152,143,132,151,147,132,158,131,169,147,172,131]],pk2 256 83 [[1012077087700743921891358210190,-46653126959122235553405857545,1476111178069418586330562997,-29528729052167968834730128,-168880893522948008454292,58432367795815368609846,-4226945647920727769236,237429862606282883268,-10196881075206714173,4351211510236284527,-2344359930964036000,-4744711014997135267,971107212062073250,3012736363297000937,-307604267257782241,-531867283706813311,-232456408648353676,2300946390097984,-89252008498607,-539807081096,145209013705,-10760986525,670682294,-83813975,5663149,23834402,-2374972,-6264795,1195897,150588,131314,14931,9492,775,417],[3047045456022868166879,-2954489281466908401,-2431467439679833349,131595415851156837,-4799032994241114,156154128626361,-5165333728588,127865090402,4320296794,11665315058,-13571490985,-13245151326,8310779577,7430971022,-3938556798,-722672562,-277174835,1952461,546737,-13941,341,337,384,387,363,353,389,401,389,380,420,391,401,412,379],[2919859815128,148089429818,-4624431690,-49629385,1751380,-3286,6743,540,365,340,267,321,292,348,328,388,399,406,387,403,415,388,410,392,408,389,405,402,392,394,401,410,388,423,383]],173697320918814998445,135192153097944876719,38674794110829901998⟩
set_option maxRecDepth 100000 in
def stB1_8 : St := ⟨pk2 256 83 [[1267650600228406214699687348815,-614940606386084714,594560417956778218,212259791688410999,-552543964753296044,1199543984893695333,535695175230317952,-1892961669718005273,-1197146225464338731,1984595688180891076,1238750508240242913,-2127488005817095635,-1551339799969224815,1526915921162637141,1007218612880046045,-396494682323552813,-267475505993528478,-28668390738278301,-443780864308663,-1887610679165,-100376363602,618879193,-29017662,-6802698,18099044,30156361,-7970105,-15438426,1449767,4702155,325112,-642259,-148775,-2539,461],[-1157808526362311806,-949800081614748647,15331547208872814,175520919986637781,-3114572801542170,77381413468126,-515419403670,-270184942426,3512698523,-21209060896,-15311102869,29094419192,18871254587,-21272163046,-12078992876,5879586767,3166925247,224573492,5077511,54167,-7292,-154,-193,-163,-165,-200,-207,-180,-174,-205,-173,-190,-169,-140,-243],[-11338248091302,-859558137675,-25625585092,-674088593,6441454,-506360,82373,1250,-40,-98,-100,-334,-243,-66,-130,-228,-200,-161,-195,-213,-135,-214,-180,-208,-125,-187,-177,-167,-220,-201,-183,-172,-181,-133,-220]],pk2 256 83 [[543773235414286158552925081323,-30201697304970829353762936389,958552892502227137364168565,-20623612386316666544764554,147655593340164398904755,15710144370766645976068,-1265725336839045590789,73464512369488814067,-3990674425870020641,1706247958888978857,1032877172098694268,-2287981623082310785,-1242399023183725327,1715257286346098691,776336047521544947,-512216990728178618,-199671252921376935,625591452766192,112137825882523,-6015063831281,313349753680,-14848147881,844983896,-28535718,1180814,-3055086,-275790,1450535,344204,-414203,-164392,41521,30389,4408,134],[1995881774963955874449,-2663133835920346949,-1310296933043753207,69845685402940265,-3604899147810905,173592709152321,-9441556049442,376792506025,-16817570735,277020178,-267536220,1120249163,216548512,-901214121,-96033518,323454062,14887118,-26927450,55577,-45710,302,29,49,41,44,18,47,43,70,31,72,50,49,73,14],[-425800013179,138239063072,-846819419,103888705,-5222341,420580,4055,-538,41,-20,-4,39,-16,-10,12,43,63,43,59,44,96,16,71,46,55,29,55,49,25,54,34,69,49,84,22]],pk2 256 83 [[925842992256830402841159838464,-38697269101293236582703838540,1168709473134435548330709439,-19874852007882085775028732,-386599045685849387374200,59152728686407358758281,-3903944764616032850456,210974060396217848188,-10618437718063638298,2104763025625654353,1173004112503675649,-2559390576674339321,-1410022125003084120,1913623805783536731,882504852247068002,-567272991432768425,-226980380627047553,-1367287592238410,-93478759794766,-2012385815794,160162495127,-10910737913,635251674,-27221465,2513375,1158218,-478014,-640559,130830,203483,-6595,-31472,-3709,1143,393],[2557495747089249150129,4569392916458507783,-2514808250070861999,144232359451133962,-4757617332042932,146141136948065,-4328277849502,65779401557,-1819413213,-1213832179,-506012346,767161303,693078504,-524173425,-457228152,111014453,121753272,22201656,1099350,-10066,-776,225,251,267,241,225,258,273,261,250,288,260,272,284,241],[1006155688281,60141944714,-6607214984,-130736882,2440842,-77212,17408,378,248,205,207,222,152,225,231,258,268,275,259,264,290,253,279,255,283,256,275,272,257,257,271,276,259,292,249]],446846737907889422952,347789892688074091887,99493218987303504329⟩
set_option maxRecDepth 100000 in
def dtB1_0 : List SD := [
⟨pk2 256 83 [[33919866751,-429321790,7378615,-160783,3478,-73,1],[-181]],228,228,19⟩,
⟨pk2 256 83 [[33919861763,-335741918,4697647,-91142,1724,-31,-2,-1,6,1,-7,0,5,0,-1],[-130,-2]],228,228,22⟩,
⟨pk2 256 83 [[33919859105,-210839272,1692016,-22450,133,3,2,1,-7,-1,8,0,-6,0,1],[-86,-2]],228,228,25⟩,
⟨pk2 256 83 [[33919857966,-61982413,-978342,27616,-884,26,2,0,-7,-2,8,2,-4,-1,1],[-54,-2]],228,228,30⟩,
⟨pk2 256 83 [[33919857607,101738148,-2819148,54311,-1346,33,-4,0,8,2,-9,-2,5,1,-1],[-32,-1]],228,228,36⟩,
⟨pk2 256 83 [[33586436114,268868331,-3636049,63201,-1452,31,3,11,-16,-15,25,10,-18,-3,5],[-21,-1]],228,228,44⟩,
⟨pk2 256 83 [[27574013730,348061622,-3048771,52407,-1154,30,-19,-12,48,19,-64,-14,43,4,-11],[-15]],293,228,46⟩,
⟨pk2 256 83 [[22009111569,362479793,-2287270,39378,-849,22,21,-2,-50,-2,62,4,-39,-1,10],[-13,-1]],293,228,45⟩]
set_option maxRecDepth 100000 in
def dtB1_1 : List SD := [
⟨pk2 256 83 [[17469839997,344147655,-1711321,27422,-581,12,-18,3,43,0,-54,-2,34,1,-9],[-12]],377,228,45⟩,
⟨pk2 256 83 [[14690314982,331167647,-1415737,18228,-392,8,3,4,-10,-6,14,4,-10,-2,2],[-12]],377,228,46⟩,
⟨pk2 256 83 [[11764524705,295429291,-1173805,9805,-205,1,6,4,-15,4,11,-10,-1,5],[-10,-1]],484,228,43⟩,
⟨pk2 256 83 [[9940534596,273058413,-1052099,3993,-52,-2,-45,7,99,-13,-114,13,66,-5,-16],[-10]],621,228,44⟩,
⟨pk2 256 83 [[8491201935,253063316,-927398,-473,51,1,48,8,-113,-21,145,20,-94,-6,24],[-9]],621,228,43⟩,
⟨pk2 256 83 [[7403789563,239407662,-755393,-4698,160,1,-9,-18,32,29,-49,-23,35,7,-9],[-9,-1]],797,228,41⟩,
⟨pk2 256 83 [[6583204528,232555861,-495649,-9854,245,-16,39,27,-100,-34,136,22,-93,-6,25],[-9]],797,228,41⟩,
⟨pk2 256 83 [[6046035182,235015581,-113577,-16382,338,10,-32,-38,83,48,-114,-31,78,8,-21],[-9]],1024,228,38⟩]
set_option maxRecDepth 100000 in
def dtB1_2 : List SD := [
⟨pk2 256 83 [[5772369594,246524526,440770,-23067,355,-8,15,6,-31,-8,32,5,-16,-1,3],[-9,-1]],1315,228,39⟩,
⟨pk2 256 83 [[5612588777,259137742,1134679,-25934,286,-1,-18,-6,37,8,-38,-5,20,1,-4],[-10]],1315,228,37⟩,
⟨pk2 256 83 [[5708271083,277433406,1860646,-23181,171,-5,-3,6,9,-8,-11,6,7,-1,-2],[-10,-1]],1688,228,33⟩,
⟨pk2 256 83 [[6009786145,298913989,2465387,-16601,119,13,-18,-52,50,78,-72,-55,51,14,-14],[-11,-1]],2168,228,29⟩,
⟨pk2 256 83 [[6481639592,322145319,2822400,-10931,141,-17,-5,43,9,-65,-10,45,6,-12,-2],[-12]],2784,228,24⟩,
⟨pk2 256 83 [[7120331214,347089599,2868439,-10218,180,-6,32,6,-81,-9,109,7,-75,-2,21],[-13,-1]],4589,228,16⟩,
⟨pk2 256 83 [[8004664600,-46589875,3242327,-123740,5458,-236,11],[1]],5893,228,12⟩,
⟨pk2 256 83 [[9158797150,-53307321,3709815,-141582,6244,-269,13,-1],[0,-1]],9715,228,7⟩]
set_option maxRecDepth 100000 in
def dtB1_3 : List SD := [
⟨pk2 256 83 [[10630452936,-61872858,4305916,-164332,7248,-313,14,0,0,0,1],[1]],12475,228,5⟩,
⟨pk2 256 83 [[12310194310,-71649526,4986304,-190297,8393,-362,17,-1,0,-1,-1],[1,-1]],12475,228,4⟩,
⟨pk2 256 83 [[14699042414,-85553435,5953917,-227226,10022,-433,20,-1,0,1,0,0,1],[1,-1]],12475,228,3⟩,
⟨pk2 256 83 [[17338205298,-100914263,7022924,-268024,11821,-510,24,-1,0,-1,1,0,-1],[1]],12475,228,3⟩,
⟨pk2 256 83 [[20599565676,-119896492,8343953,-318440,14044,-606,28,-1,0,1,-1],[2,-1]],12475,228,2⟩,
⟨pk2 256 83 [[25321739871,-147381155,10256692,-391437,17265,-745,34,-2,0,-1,0,1,1,0,-1],[2,-1]],12475,228,2⟩,
⟨pk2 256 83 [[30194321624,-175741240,12230355,-466761,20586,-889,41,-1,1,-1],[2,-2]],12475,228,1⟩,
⟨pk2 256 83 [[33919857763,-197425131,13739402,-524352,23126,-998,46,-2,-1,0,0,0,-1,0,1],[2,-1]],12475,228,1⟩]
set_option maxRecDepth 100000 in
def dtB1_4 : List SD := [
⟨pk2 256 83 [[33919857764,-197425131,13739401,-524352,23127,-998,46,-2,1,0,0,1,1,0,-1],[3,-2]],12475,228,1⟩,
⟨pk2 256 83 [[33919857764,-197425130,13739401,-524352,23126,-998,46,-3,1,1,-1,-1,1],[2,-2]],9715,178,1⟩,
⟨pk2 256 83 [[33919857764,-197425131,13739402,-524352,23126,-998,46,-2,0,-1,0,0,-1],[3,-1]],9715,228,1⟩,
⟨pk2 256 83 [[33919857764,-197425130,13739401,-524353,23127,-998,47,-2,-1,0,0,1],[2,-2]],7566,228,1⟩,
⟨pk2 256 83 [[33919857764,-197425131,13739402,-524352,23126,-998,46,-2,1,-1],[3,-1]],7566,228,1⟩,
⟨pk2 256 83 [[33919857764,-197425131,13739401,-524352,23127,-998,46,-2,1,1,-2,0,2],[2,-2]],5893,293,1⟩,
⟨pk2 256 83 [[33919857764,-197425130,13739401,-524352,23126,-998,46,-2,0,-2,1,1,-1,-1],[3,-1]],5893,293,1⟩,
⟨pk2 256 83 [[33919857764,-197425131,13739402,-524352,23126,-998,46,-2],[2,-2]],4589,293,1⟩]
set_option maxRecDepth 100000 in
def dtB1_5 : List SD := [
⟨pk2 256 83 [[33919857764,-197425131,13739401,-524352,23127,-998,46,-2,1,1,-1,0,1],[3,-2]],3574,293,1⟩,
⟨pk2 256 83 [[33919857764,-197425130,13739402,-524352,23126,-999,46,-2,0,-1,-1],[2,-1]],3574,293,2⟩,
⟨pk2 256 83 [[33919857764,-197425131,13739401,-524352,23126,-998,47,-2,-1,-1,2,1,-1],[3,-2]],2784,293,2⟩,
⟨pk2 256 83 [[33919857764,-197425130,13739401,-524352,23127,-998,46,-2,1,1,0,-1],[2,-1]],2168,293,3⟩,
⟨pk2 256 83 [[33919857763,-197425131,13739402,-524353,23126,-998,46,-2,1,-1,-2,1,1],[3,-2]],1688,228,4⟩,
⟨pk2 256 83 [[33919857764,-197425131,13739401,-524352,23126,-998,46,-3,-1,1,1],[2,-1]],1688,228,5⟩,
⟨pk2 256 83 [[33919857764,-197425130,13739402,-524352,23127,-998,46,-1,2,-1,-2,0,1],[3,-2]],1315,228,5⟩,
⟨pk2 256 83 [[33919857764,-197425131,13739401,-524352,23126,-998,46,-2,1,-1,-1,0,1,0,-1],[2,-1]],1315,228,7⟩]
set_option maxRecDepth 100000 in
def dtB1_6 : List SD := [
⟨pk2 256 83 [[33919857764,-197425131,13739401,-524352,23127,-998,46,-2,-1,0,0,1,-1],[3,-2]],1024,228,7⟩,
⟨pk2 256 83 [[33919857764,-197425130,13739402,-524352,23126,-998,46,-2,-1,0,2,0,-1,0,1],[2,-2]],797,228,8⟩,
⟨pk2 256 83 [[33919857764,-197425131,13739401,-524352,23126,-998,46,-2,1,-1],[2,-1]],797,228,8⟩,
⟨pk2 256 83 [[33919857764,-197425130,13739402,-524352,23127,-998,46,-3,0,1,-1,0,1],[3,-2]],797,228,10⟩,
⟨pk2 256 83 [[33919857764,-197425131,13739401,-524352,23126,-999,46,-1,1,-2,-1,1,1,-1,-1],[2,-1]],797,228,11⟩,
⟨pk2 256 83 [[33919857764,-197425131,13739401,-524352,23126,-997,47,-3,-1,1,1,-1,-1,1],[3,-2]],797,228,13⟩,
⟨pk2 256 83 [[33919857764,-197425130,13739402,-524353,23127,-999,46,-1,1,0,-1,1,0,-1],[2,-1]],797,228,14⟩,
⟨pk2 256 83 [[33919857764,-197425131,13739401,-524352,23126,-998,46,-3,0,0,1,0,0,0,1],[3,-2]],797,228,16⟩]
set_option maxRecDepth 100000 in
def dtB1_7 : List SD := [
⟨pk2 256 83 [[33919857764,-197425130,13739402,-524352,23126,-998,47,-1,-2,-1,2,1,-2],[2,-2]],797,228,18⟩,
⟨pk2 256 83 [[33919857763,-197425131,13739401,-524352,23127,-998,45,-2,2,-1,-1,0,1],[3,-1]],797,228,20⟩,
⟨pk2 256 83 [[33919823693,-197426752,13739339,-524352,23126,-997,46,-5,2,4,-4,-3,3,1,-1],[2,-2]],797,228,22⟩]
end Chem

namespace Chem
set_option maxRecDepth 100000 in
def cfgB2 : Cfg := ⟨256,79,6,232,100,38,28,32,2,14,1⟩
set_option maxRecDepth 100000 in
def stB2_0 : St := ⟨pk2 256 79 [[1267650600228229401496703205376],[],[]],pk2 256 79 [[544730456796235737375484936192,29594993653435974998982393856],[],[]],pk2 256 79 [[927069414926401668717375127552,37916200269842357348344214283,-57367717924108749344228560,-2630994923373715332067270,-157201849433420435865091,-188246086188766715318,-250630642967926201007,6688217802247394047,-6917911186054355239,9040360483417056132,12430878250340732173,-14798184290849199172,-15138695957819520499,11787253720688512345,9751113493049759732,-3644630891514761711,-2576480656661214569],[12676506002282294280192],[]],0,0,4096⟩
set_option maxRecDepth 100000 in
def stB2_1 : St := ⟨pk2 256 79 [[3422291514170352187730083978003,-225163519803249339739189270900,13116692144041148641047770573,-715550724902116169606416802,37795611412941080059921386,-2026022334868451535572002,106962389440545222828844,-8103885897682274519850,-196179257287495879862,3075232704439577595477,1850128154430537753190,-2278856801256519474904,-1759742815746302767606,846816855270960535275,539733104180494865596,-109197266090557501389,8512876291295446020,-632141638576980722,42398219677948638,-2657154985453165,164435419861099,-11795753794176,1386455135661,1252572931743,-219707979372,-573193441294,40168465210,144174708077,-10975777251,-14770168824,2726404368,-302912558,24764498],[5769080537896164167653,-227810045867400790464,12091920818179895491,-1378449322670047640,106674926948486283,-8487000095504791,568541723582016,-51411496419021,-1116473597881,16390633862325,11083199466901,-11556600426459,-10251863268016,3824235056068,3137614901679,-347916350619,36226475044,-3056132507,264079618,-20144329,1475388,-141528,11001,23261,3146,-8784,-1344,2454,840,96,644,499,332],[-46175627526394,4286409151990,-361853131925,23890752574,-1624125896,101564289,-6224288,374795,-24742,-12651,641,14891,1823,-8031,144,2255,253,630,305,547,325,528,331,540,321,512,331,536,330,480,436,504,326]],pk2 256 79 [[1364861131662682544983295439845,-23165994029880101856983203940,784031178369489173197227837,-29340318514054806807059773,1176810325923720197425158,-55419836890287027326660,2292919940519869434353,-2009368852103088312983,-495065030741291757747,2433781098277978996980,1603370273174825280044,-1726649601949093091600,-1495912141630405317576,592578619086348077056,464205473352894692141,-62037248934393174790,2533784072037907112,-117556415587687160,7459456563766596,-354444369203042,17358744948270,-11241163581849,301983235820,6196674196429,1100296758635,-2321878882696,-611515499917,463176336696,104167654113,-33135165217,2775219106,-164121733,10074031],[591002845692599009802,10011361098059977872,2135324036278808353,-509865028104990185,28003682743474910,-1901143041683910,103360271820161,-12001773770622,-1542651294704,7389254581865,5377301980830,-4961223674953,-4885172835437,1476035404127,1491859677230,-77154516146,13411371142,-1153170621,90231116,-6164333,375100,-85150,-1192,34640,8402,-12853,-4560,2068,518,-521,-152,-238,-361],[-34186944476049,1565390602488,-81719928275,5332509308,-266393764,15401782,-641151,118435,20007,-110564,-71388,78620,66210,-27779,-20717,2644,-435,-176,-369,-210,-362,-212,-362,-210,-363,-216,-361,-208,-362,-277,-284,-215,-362]],pk2 256 79 [[1328748768432535532438861195633,-33084251768229518818877224584,3271701871068858014681438522,-169625848670481527755126950,9589262897936497522608498,-491317547026380154345465,27000053618678240448198,-2292586960905377415114,-116817469219753349580,1164759552084793416127,705445520328136805351,-865610799732822557966,-673585548470185627595,324851963710597423048,210629154659577735398,-43073878182541040434,1185850319622657106,-185258102050983653,11629848630857274,-755121994723431,43646718347788,-5924526580715,370262166548,1954463347016,267554268009,-749176117420,-162230974672,153697910845,26204685712,-11552675416,1462360723,-112349538,8590550],[8816704943251006867447,-1722372563929371526,6748816575753245193,-344387881134577632,36316137022857446,-2302484528755746,171147740458362,-12257341157613,432490000653,2376365824526,1263699051027,-1852764360437,-1243235196706,738206167299,379768558886,-109069563149,9505106617,-1101372295,83952034,-6466439,447782,-57515,1947,15080,3208,-5663,-1707,1076,298,-182,69,-14,-77],[-7907446930107,1783626249243,-99653710348,7369885889,-446159208,28948256,-1656906,126495,813,-36106,-22393,26463,20983,-9671,-6452,1081,-106,44,-96,17,-80,11,-78,16,-81,9,-76,14,-80,-22,-42,-1,-81]],30025721003526,14191844693073,6685414442192⟩
set_option maxRecDepth 100000 in
def stB2_2 : St := ⟨pk2 256 79 [[1756075737599925220871709183821,-35546308406507467920533355239,1339466453429568484071242600,-49862431600362186354887350,2271259833082842361566153,-112265238049284096379340,4222918457855642626288,1350379097932864330089,3553374719116639799068,-1869658888500515334078,-5337315533994411482327,1312287135504406333923,3979727646814358896503,-683088639163741326560,-1142372818334452742110,198470645787757823502,-13365783114950318687,773007939914485865,-53681225539211386,3485550923862700,-209282689749950,5507375638333,-10021668078376,5096748951306,5099588557049,-2292135679592,-1581287774574,679524229035,173661844473,-93821530914,16713331638,-1635377878,128645124],[1081796566183964517576,25292696664704172908,622537037553410200,1213936302934208003,-159887251786915382,14202401064909142,-1060499298984088,81156037954790,11981686536410,-7322987954867,-25380013256949,4441359925893,18777242043888,-1904272417967,-5372908624939,544571175346,-56395861152,4775238779,-185365726,-4260080,1571214,-247984,-85945,42620,57370,-18353,-18128,5216,2189,-231,-151,-16,366],[107924675362889,-9998298009854,682636537210,-45269685063,3016969085,-194592325,12423402,-758579,217921,-109841,-239900,88466,179125,-51671,-48839,15245,-2071,-16,396,-91,381,-66,375,-83,387,-45,376,-80,375,82,144,-34,376]],pk2 256 79 [[6474742669447844380257797746068,-729089963874874640891705194631,61144423166096273166983946738,-4369769438342122650912819969,290861649233460024972378187,-18652936800663462884462087,1167719672026013513519751,-72361500978191370340277,3009856892348848919996,495495303058948978132,2040533190557535963985,-573175130371785436943,-1519309052480200407308,316857310810407434423,441354373239758533114,-92839331871257237641,3071745026034829119,-189103545339332089,11387955677370101,-716707988947418,23243627065244,10562569406364,18000817879360,-7930715210564,-9956221904758,3462362652670,3170223260312,-1010199696868,-399985560064,142087088219,-18815858833,1653286425,-134169374],[22509149276579136813873,-1616594450889904360132,117049280409124842757,-8501987805514702282,601555433827901447,-40947518986891587,2678345870640255,-174402020088949,3004815419894,3004740353317,11619963967963,-2283098214255,-8587992290411,1058286401820,2454990849651,-305335030991,29417988575,-1704461628,-54492991,19555670,-2606790,337641,131804,-51214,-81211,25156,29203,-3637,-652,3218,2834,2762,2541],[-40089551308511,4526734934953,-364595493161,24743363972,-1720070890,113462282,-7770089,442442,-335369,174189,444226,-124853,-326652,71912,94513,-17568,4942,2801,2498,2820,2545,2750,2573,2790,2533,2698,2569,2763,2570,2801,2663,2669,2552]],pk2 256 79 [[2283079863705867099425312662733,-179583206451069820675336379520,15327423955897019271656894811,-1089839138367174200898911602,72929925588712929613986707,-4679207458027970069833858,292658008563097825871542,-17891694093841337915200,1277843181089403681577,-150124466068435238953,-277028434099673624479,45423398178257797674,203975644846905888462,-17281655854412731448,-54325898727472872246,4667411693049659777,-2608249390941742061,111534823371943614,-7689054449559129,481087920275910,-33227402417194,2985148923815,1586682623533,-564844927876,-959690179960,233485242734,314007481920,-66023982882,-44708034840,9617264195,-422335716,8635798,-1410474],[11282755376486647798366,-436458045524396075572,32584496476602380029,-1961722757171117667,125989978406863930,-7806676766927504,482167454432803,-28548288898642,3588570240827,-800023593704,-2706285871257,301620932682,1996709829434,-77339960970,-571537973679,21710489870,-4263194679,293883213,-30173461,1953966,-140327,13643,8947,-1685,-4413,1381,2163,411,412,600,649,618,613],[14372028159384,-269855263904,29955744138,-1801785705,128041398,-8029168,450729,-33627,-22978,12345,37649,-7090,-27096,4114,8449,-445,665,655,599,633,619,625,626,632,619,610,626,623,627,652,618,601,623]],12682188018586198,20905794311888186,2823768426013334⟩
set_option maxRecDepth 100000 in
def stB2_3 : St := ⟨pk2 256 79 [[214427656299957474510083529218,10749672838892469109241639677,1518852324695206246780939059,35414047528630169175814000,-3715177744663973052714128,179525807849364160159808,11664373020220030854439,-3252834233142463284146,149174475450307777722,17776425929384118075,3697071538597660657,-5912274479982903346,-5247507111755526606,3721028146379496710,1905194238368224058,-1184481988668607613,-88361722108362275,47783199564734333,5127504151925327,-65950633022305,-6750661714077,1315803959811,-134744244378,-5099405369,7708626949,624004388,-2186631554,-340812619,387448910,59473040,-24191433,-4754354,474642],[83172714311164816404,-76314541650110460537,-9587966852893150564,-183591889987985551,7252686000146252,-1166402357843149,235704289535407,-2641446770523,-1761014694116,249436763351,143234137614,818950519,-110963063752,-17168434497,33583001080,5044082094,-1573211169,-553578333,-39073927,-250443,-53102,6551,1122,-204,-113,-87,-83,-95,-100,-100,-94,-98,-100],[558307334706,790600539541,101256554913,2425916079,-76816476,2946767,-799722,-49332,143,-129,-1533,-161,983,99,-413,-148,-73,-91,-100,-96,-99,-96,-100,-96,-98,-95,-99,-96,-100,-99,-99,-96,-97]],pk2 256 79 [[3070236615128995930063868250598,-264628793048622731188075223270,22952074793078589186419459259,-1450795862766383766643944874,90340230022500160722346323,-6086377457700002954944898,308138697903999845598962,-7531016766310230820368,318226260855892125239,-306045152490556582437,-573540995657132856542,129891748916388024022,439336800181099541640,-31929141081103020009,-126571596664894104954,13120791839336293876,-67180734097019109,48007187288430752,-6552948589350595,209536439263679,-8749096611404,-1717932460420,-32643115430,47693198109,55906337027,-9844260726,-19046069824,2389702941,2853241201,-461074226,-23306296,10103282,1759548],[11512622620096823115594,-594702141052386521864,8475349683800036980,2103117466670326551,-173118426667767098,10811190034776992,-883611732571633,80697679677411,-2391888636526,-1035878254682,-2099567042267,283817941103,1562012592535,34257856678,-422200461046,2890022916,-10393187029,242403361,-14730733,2282526,78543,7677,-909,921,866,777,602,625,677,825,653,692,820],[54832783622556,-531335813743,-47849089322,2170381328,92658379,-51909590,975942,131093,10031,-5542,-9591,2570,8633,282,-1853,990,751,677,816,693,831,679,834,685,827,676,833,677,832,767,749,662,830]],pk2 256 79 [[1577086957468329810254171224155,-120830504938326746522997932290,10681023226357270368302766886,-698988912469618782917547149,46501186515695591876324992,-3071123336225959324200418,178781069990646409829995,-9103754207059474357879,529527772884787109197,-81399642865350144155,-111147160325691153927,17278895855217189624,83191856558548644323,733665386062850313,-21556234212543168887,388126372020365979,-1103296833319435811,55200618467617721,-3046231721633321,155867340088688,-12318005831144,732340732112,-50597775839,2724859257,3827889598,91293817,-1102619727,-86451387,93909633,4964158,15209451,-182174,256859],[8109474428529661346927,-304650333055887946963,13717416093063527332,-428619141603985292,25131830484515581,-1677136835738661,30131990433714,7791729919509,-120748437863,-277579617059,-603486650120,73721397237,444096804905,15484041550,-117158121503,-545039443,-4215577787,-46885361,-5381082,69980,4559,2747,270,261,269,286,261,287,300,286,310,295,308],[17770835743640,269578082058,-3421165024,1057043277,-2944524,-5187085,-214171,16055,1286,-430,-1198,422,1378,226,-148,317,315,316,302,306,316,300,318,304,315,292,319,298,317,320,304,283,317]],52195070018112301,233909351868278661,11621558558720317⟩
set_option maxRecDepth 100000 in
def stB2_4 : St := ⟨pk2 256 79 [[348361800007748732275095815591,299674001739416512148261094,639108033688865945040042801,31713788112181635971994356,145436522285975989706496,-166045818164189334365311,18574547740262782408085,-348527508869150316115,-133192300442726719826,19546505523422956047,20195012457818475366,-3527346084149193197,-15976617827296631640,920355728388046493,5222355998205513288,-478575034437830377,-303392264295217726,-3646299726798458,2619958238835602,151665766044946,-7575385789301,-102555996095,70018786188,-5137005846,454664654,3533409,-251673836,9113926,52451745,185766,-4317590,-674314,21554],[454857508759590105321,-9657756620401243253,-5874872321596601925,-79767397662894604,5396364261707710,554971325892809,-251138383518601,18483518979545,218439957937,-257418210456,58846110200,8215730808,-25192373345,-9903781236,4967928060,2828283210,957758376,-139610569,-32842594,-1331121,15542,-13743,-134,34,-91,-76,-67,-57,-68,-78,-57,-55,-65],[-3340114203544,67932414187,71135199046,5281814867,-25657280,9097377,231998,-155293,27776,-59,-638,-28,175,-43,-144,-78,-57,-54,-74,-61,-70,-59,-67,-65,-70,-60,-69,-65,-79,-68,-65,-62,-75]],pk2 256 79 [[962101681081757242173990436282,-78817807447197144697855455357,7757298086322422853234932122,-353410860319029799935534520,20375154344687910578886918,-1428569247401237809061332,75453043972379019935534,-238111308483694300519,-311330939794609507559,-21525438022586593195,-100650166761495399252,15849077887828055437,78944983673136911954,-2690811404489785085,-22823231790495431538,1831259661549577581,-97996001058633733,34388983825092870,148354655993558,43165232790808,-13915178787,348653993307,-76537728604,3656083846,7478980447,-758216934,-2416397465,186724038,384658256,-46500986,-9294857,1082531,613261],[4952715897491964669960,-198577723683409696777,-8802398241338303899,-1819317021324810499,173688029074252626,-25900226291251262,1158625943688157,-18134520511062,814561537731,-299678560782,-449729636147,31064606963,350502883009,21516803533,-93889720952,-1479580130,-3383633392,-31354396,-25144404,-882705,-186161,4985,728,-15,74,77,38,33,47,81,47,56,88],[20903949692619,550802582812,-44675532609,-11960289009,958614306,5837595,-1142401,93783,36340,-5306,-2202,244,2019,78,-598,98,81,55,82,55,90,54,98,52,84,52,96,49,89,77,74,48,95]],pk2 256 79 [[976107965379647539304917987070,-73706810072011864833644177865,6557736783577743291413159616,-377577529262766442774914189,25241619446000950487014029,-1724103291957636616170173,92705488413501692611921,-3083285939832358430008,61817971785606672294,-22309779025378099009,-40715209770896220499,3048606734759328315,31327531845721612816,1982778661370430218,-7760978287313819590,-201331417746774831,-658615366475997339,31559969975034572,-1446017150118074,72825619217824,-4964679972692,491985547629,-22448630042,-816565271,1145350839,122425029,-291083725,-44943901,19978684,3016879,5113484,-11148,157632],[5401726412941496928103,-170151189349349772719,2832344376894286220,-1339989362271462771,107956379505556902,-11136682258933822,538690525842715,-20282062706467,1807994659376,-269531921674,-235170673918,12242881102,184934817749,14976099322,-47489244246,-1702791477,-2762917193,-51571468,-2533060,588934,-74618,3393,137,61,58,77,66,79,86,77,94,83,91],[12961488227664,384906737299,-22090690913,-6889575566,337915889,-10698433,426731,-54503,11308,-1000,-659,99,642,61,-157,94,95,96,88,91,96,87,97,90,95,81,98,86,96,99,91,76,97]],213214155874437269,273805288061411141,47473464393917673⟩
set_option maxRecDepth 100000 in
def stB2_5 : St := ⟨pk2 256 79 [[590019598969747094472731269967,-2909098506253883369957790359,541506036143176401455023370,16096155256448452565485940,1345130315094225584779903,-209905490640089048412472,10873508491730007063009,331219880809234225467,-97749056651195760419,9428495334879893228,16354258720826920915,-3012913105513492447,-12763279018873135602,1062423561441033296,4491071834552421184,-643870194488513878,-566053052528939233,-25704718504964621,3215969421225403,292009842248823,-8620618638467,-1342527246430,108825194969,1365396142,-628516478,48423313,-137410584,2010293,33001868,1787133,-3290053,-727253,21420],[621717394514131415411,7664385199128730261,-3666509869886124763,-382936440279983762,6643212069147594,7807392454063488,-286580823186155,-19515166452271,3798650871070,-300917583503,-6988251206,21674565815,5249483766,-15487719528,-8255499094,4356612186,2992622387,-29710558,-53921185,-3041551,216564,-4859,-2154,132,-100,-97,-74,-52,-64,-102,-68,-47,-72],[-7894224467316,-292152997645,118852664821,11308751473,-372482408,-38259222,3362355,-243733,-4774,4267,-739,-85,187,-36,-150,-83,-65,-56,-77,-49,-69,-59,-76,-62,-68,-55,-61,-66,-93,-77,-66,-55,-69]],pk2 256 79 [[374691269380087828506526268169,-31428477066346568474288341871,3289589520131781494847640466,-119534408446127726644518318,7205302176463456079592421,-551622954616097371824953,39926258600606557917111,-153539433247264050596,-272676817339636374151,16308750142970010117,-10359421334036072120,-211735326263075597,7873091181626913446,1194592438978111233,-1706955998273734102,-99693612483940262,-146213116544393169,17785791280461570,367459773643797,22885647980071,-756054225782,652377556560,-15607178490,-4512456114,746005509,-20582163,-114791205,15559623,21357962,-5387728,-2297919,480081,266941],[2485664160856107330891,-87948471737454564652,-6744694328244780710,-8656351857310548,24032365248936409,-9808728742173677,160199656568882,32579961440581,-2080065548193,-218418543104,-23565033839,-8113542477,40302639120,11876749161,-6497216574,-1664469204,-1630233530,-86081455,-6294454,-262805,-139150,-9821,827,-142,-132,-113,-120,-117,-111,-107,-113,-108,-95],[8912173904439,449689564309,-38140743218,-3624666113,521120492,18114748,-3364632,167273,34543,-3590,-542,-54,195,-111,-228,-102,-102,-107,-105,-114,-100,-109,-98,-110,-99,-112,-99,-106,-105,-103,-96,-109,-91]],pk2 256 79 [[630999856383739098648354075817,-45372016718768523180778930352,4063479646354534543744864264,-202040099213391189911618755,13626143528823010203288293,-984296166143180296465762,49606488393890362440177,-465505748361489401579,-130642311273889445370,2228697395260151338,-6410594774863135450,-1893602205313588068,4589901633480959275,2389110107882802628,-208182762641630183,-523104722127343419,-436049922728877639,15549712113120175,-445975611092168,48311825334762,-2603155188425,245125151116,-85681469,-1751297879,181127966,41469107,-27532992,-6006607,1831631,-570436,-64113,108372,123235],[3621541790455222811404,-94741141935572506059,-2682461775856004644,-340405582688995964,36391785878341597,-5132737286442461,130084945845588,4475680177681,476873906424,-171311957450,-46113348860,-6481682907,39109553921,11398387577,-6261360482,-1627848135,-1598129517,-54538355,-3554544,-167669,-32569,-568,-63,-43,-71,-56,-59,-48,-46,-55,-40,-45,-43],[8618593740914,355430220808,-25567260707,-2427964774,200483238,-5596323,-419120,190,8218,-414,-370,-59,151,-56,-146,-42,-38,-33,-45,-41,-39,-43,-37,-43,-41,-47,-36,-47,-41,-39,-42,-50,-35]],931673443329251510,565008992487758973,161951047766217548⟩
set_option maxRecDepth 100000 in
def stB2_6 : St := ⟨pk2 256 79 [[1135571490004621123775064280442,-1523399283269290492614849261,178741496728139280154280500,4576279914613874510538738,606609510143852412413185,-78757143325192699311989,1305018556087608424357,256285459643601420410,-13779966298256877640,-735151287325478902,-1951989790162045278,-401109817120203875,-1663086618753599698,2089393904379319761,2204245191021962036,-1519348299975692893,-1565871152542245838,-116933179065309127,9063518341846095,1148566931629809,-10443819100318,-7181942653312,131946187308,30033759017,-2795805653,216862187,50698928,-67967647,-18012823,15470131,4916889,-367771,557825],[243355942614571658689,6616933769867552479,-1385736155364486274,-1349844093452194029,-25235188593973277,32723631894163872,-84490224093191,-164991770003222,11099074355364,-235340000110,-142377797126,71802120290,69612489032,-48022821143,-46815105522,14530666467,13544472824,528661007,-188002539,-14922530,1017412,27986,-13438,385,-61,-360,-286,-273,-309,-407,-308,-273,-347],[-26824608615130,-1753437896848,365152580321,46331514150,-1184693817,-329632892,8846789,572558,-123665,11851,750,-692,-539,-35,-140,-307,-301,-283,-344,-263,-314,-267,-300,-303,-322,-278,-295,-311,-387,-345,-323,-300,-335]],pk2 256 79 [[220873670455035100489138380878,-19338953144949879477843246401,2107348884634549873518268247,-73091686086633340944099614,4778423134480599316629863,-382262431763968393150288,33064078955751593670231,-456549406507945970254,-201412557667416472954,17307382598450588246,2249134064594795518,-2240946212150947046,-1916229546683130349,1600380542184391621,1197615822881292451,-486395399316235218,-284050752224894954,13832676498664824,601562662516122,-6917824964850,-2525512310879,754230260376,38523515076,-9520786621,293624473,54692769,-11492846,7994313,2713761,-3194244,-1272799,713991,417606],[1711585508053430807738,-62364951080463544497,-3834763621665577510,63333990763624199,15730404806010844,-3929228002077881,-253242213511599,48510354502482,-826170170679,-401415030166,47591195968,-5983936792,-8576013017,4459584085,5184141651,-844568906,-1209223824,-154124356,515459,1009705,-120951,-31890,1268,-84,-255,-244,-244,-232,-229,-245,-236,-229,-233],[3125239409000,415599127720,-4941738432,-2029103226,228964328,50538351,-2521546,-304024,48233,-778,-653,-156,-195,-263,-265,-215,-229,-223,-231,-231,-231,-222,-224,-227,-227,-225,-222,-223,-234,-227,-218,-225,-218]],pk2 256 79 [[496508048986501955205928758562,-28513197841363725552577647513,2580963849703977675196587491,-111138052063833289515750879,7444085733515989252894229,-572539332236859523939259,28487184133621258935935,406973443322680053744,-177444705978921094416,9541651534007656694,3112749286178374552,-3049985815489223985,-2849908318193472653,2329442810433393028,1865196085061927823,-730646929447502454,-513832854912544674,-7204686313496613,1160025449155248,184183614203796,-2582816303913,-818747981401,22761519800,1781049977,-266218046,26666211,668860,-689522,-3522,-207842,-138518,330786,297139],[2435005353067703645841,-56728034153800943418,-3560922845699965243,-152849692464716378,7673208766727985,1836867581825054,-44324730062773,-7430871626979,1454097627771,-187341997798,8761517756,-2539791671,-3590647275,1318336384,967078150,749591785,851415421,25816459,-27925766,-2164940,121242,-4175,-2114,-27,-153,-190,-189,-204,-201,-205,-183,-201,-209],[2024554968578,79657597690,28963534800,5559273934,-12688198,-46479402,317303,60959,-8420,1350,-50,-264,-238,-153,-165,-164,-196,-198,-191,-169,-198,-203,-174,-181,-201,-198,-190,-188,-204,-203,-188,-186,-179]],5698985308800664400,3456122926528527923,990643930631365492⟩
set_option maxRecDepth 100000 in
def stB2_7 : St := ⟨pk2 256 79 [[1267650600226825085767778018289,-1219731006523955472,917666879451926312,-2131792391264278437,-226753235028850492,2616093665153802496,3036150920124131991,-3726952330579177751,-6569025711520340422,10508160635434861184,10515814664197003766,-13111587443070833860,-10698528572171610699,6632004139057241493,6991717798333517366,-1754844101815186384,-1904660166905862414,-150812077537705281,11148225871273178,1502225864545648,-8522703343262,-9552258849183,92659243703,42642938761,-3026951665,-19994978,-12578804,15856221,22255377,319652,-6843669,-1368607,975338],[-173383066068695385,-1840746494954481316,-1288183418758338323,-1641961523742609413,-39063066951750284,41179603733717036,81195869033082,-219598270978560,12680157259338,-197455063557,-191500402565,104517083362,96859925411,-65728918093,-64228109393,18770327941,17706476817,801267391,-236679380,-19695519,1293919,40950,-18098,481,-20,-405,-324,-320,-360,-476,-353,-318,-405],[-33137421749048,-2302783023036,450949748315,60176356133,-1348647693,-458044467,8631809,1049704,-158709,12584,606,-264,-175,-182,-373,-372,-337,-321,-397,-299,-361,-305,-344,-359,-376,-319,-340,-365,-453,-401,-376,-351,-392]],pk2 256 79 [[218688177356752625907800767894,-19174305092540882264772066227,2091601350730539286842003322,-72595137167532403352945335,4757332425987654521493812,-380843936619680673330469,33037683178206840397286,-465963467090952774212,-199711705695452692648,17181354245153050537,2154913595709838641,-2224142338596698321,-1952578056742089470,1660715897643824288,1254869160678011344,-540325235029987874,-330722374394718647,13750891877352815,774510907127123,-12407086721694,-3047624284803,770409534736,53798813803,-10822108744,246755446,30015876,-19398408,25161647,8024849,-7176418,-3075590,877353,530201],[1700739618143050127029,-62117425111080715265,-3784120756826227611,21474041703873396,18336507160202345,-3106270587259673,-342758354207088,52542212260481,-360839644891,-467160036096,46086669936,-3245227611,-6699228157,3064174004,4169436511,-584914823,-1139043853,-181376104,1241288,1455780,-123869,-40644,1372,-42,-289,-277,-275,-264,-263,-281,-269,-261,-269],[2188417161749,430988950580,3942615911,-1985776259,173665222,61146547,-2203274,-447525,50794,40,-872,-80,-146,-333,-337,-239,-256,-256,-265,-261,-263,-251,-255,-260,-262,-258,-255,-257,-271,-262,-253,-259,-253]],pk2 256 79 [[500807809878300384002709663922,-26856262027901255752872092613,2433133463977252040042614130,-104586606164307028387336467,6855659126868105909978699,-527132689713106412754965,26828171143638441462623,410088741781029734262,-176994534093227457172,10195231780239519839,3655860565574156304,-3479314018192881319,-3422386816239357745,2475125287110957496,2188152022320243749,-736723671049801898,-584926640272562461,-14101518507809855,1641096217346514,252509538364205,-2343244473631,-1281793244159,19861378382,3829938527,-327513128,-9300761,-10805099,14550146,7708473,-3386037,-2655663,178838,421364],[2293177754563139639887,-55150684764960258644,-3501507945228789262,-204356662509397226,4836092251815417,3763937780210785,-41459874630128,-16427893040302,1850947491496,-207201730600,-11031496710,14849841515,8997350401,-6175433021,-6156775317,1772596927,1732622619,71680069,-37495317,-2969929,175901,-4702,-3054,-1,-157,-214,-212,-229,-225,-236,-208,-226,-236],[333556096972,-25699191755,49383939937,8383067794,-59584466,-68522886,326859,118577,-14570,1627,-168,-135,-136,-216,-249,-192,-213,-219,-218,-193,-223,-224,-198,-211,-226,-221,-213,-215,-234,-230,-214,-214,-207]],8058697929787606593,4887159584373148139,1400828351076361303⟩
set_option maxRecDepth 100000 in
def dtB2_0 : List SD := [
⟨pk2 256 79 [[33819632019,-1686413088,14234548,-1650049,34180,-2509,76,0,10,-6,-14,4,9,-1,-2],[-209,3]],377,228,20⟩,
⟨pk2 256 79 [[33819626127,-1297890543,-10062863,-1025772,-6150,-1037,3,-6,-9,6,14,-4,-9,1,2],[-157,-4]],377,228,22⟩,
⟨pk2 256 79 [[33819622497,-810293985,-29300837,-841717,-36035,-687,-43,-6,-9,13,6,-14,0,5,-1],[-108,-6]],377,228,24⟩,
⟨pk2 256 79 [[33819620771,-292790623,-36760281,-905978,-57477,-1252,-124,43,116,-70,-172,52,120,-14,-32],[-69,-6]],377,228,28⟩,
⟨pk2 256 79 [[33819620135,192079597,-33079214,-800727,-63746,-1700,124,-106,-655,80,869,-25,-576,0,151],[-43,-4]],377,228,32⟩,
⟨pk2 256 79 [[33819619933,604707543,-23905090,-414795,-48277,-1291,-134,-188,-15,243,72,-162,-67,43,21],[-30,-3]],377,228,37⟩,
⟨pk2 256 79 [[33819619853,930216706,-15357013,51609,-20568,-319,-70,162,42,40,-28,-164,6,73],[-24,-1]],484,228,46⟩,
⟨pk2 256 79 [[32963792117,1138284280,-11071319,381204,4892,976,-162,-64,462,-120,-598,194,384,-76,-98],[-26,-1]],484,228,52⟩]
set_option maxRecDepth 100000 in
def dtB2_1 : List SD := [
⟨pk2 256 79 [[27331791196,1067314581,-10035281,463792,17437,1013,65,201,25,-253,-118,165,119,-44,-39],[-24,-1]],621,228,52⟩,
⟨pk2 256 79 [[23187003432,977208914,-10682246,465796,20920,941,-55,-100,208,147,-237,-102,138,28,-32],[-23,-1]],621,228,51⟩,
⟨pk2 256 79 [[20194414092,925613527,-10737452,412938,21939,701,479,-97,-1142,180,1551,-148,-1055,46,283],[-22]],797,228,48⟩,
⟨pk2 256 79 [[18097431819,940093860,-9650876,273834,25405,446,-331,111,977,-194,-1338,153,914,-45,-246],[-25,-1]],1024,228,48⟩,
⟨pk2 256 79 [[16953387716,1028526248,-6489286,33382,30605,375,24,61,61,-100,-131,77,123,-23,-41],[-27,-2]],1024,228,45⟩,
⟨pk2 256 79 [[16186150114,1128582536,-170728,-221275,29876,606,25,-2,-17,16,51,-16,-56,5,21],[-32,-2]],1315,228,41⟩,
⟨pk2 256 79 [[16180855363,1232363525,7182069,-328625,22143,827,61,-30,-109,48,166,-35,-123,10,35],[-34,-3]],1688,228,39⟩,
⟨pk2 256 79 [[16868464439,1324267938,12096718,-305500,15067,780,50,-23,-50,5,62,14,-41,-8,11],[-36,-4]],1688,228,34⟩]
set_option maxRecDepth 100000 in
def dtB2_2 : List SD := [
⟨pk2 256 79 [[18126413288,1387551473,11653403,-297104,12575,597,-4,17,74,-13,-102,4,74,-1,-22],[-37,-4]],2168,228,27⟩,
⟨pk2 256 79 [[19885315716,4665305,2443812,-1773356,-14015,5340,460,-64,2,0,-1,1,1],[-18,-2]],2784,228,20⟩,
⟨pk2 256 79 [[22332666690,5239480,2744579,-1991610,-15741,5998,517,-71,2,0,-1,0,1,0,-1],[-20,-2]],4589,228,14⟩,
⟨pk2 256 79 [[26198445662,6146432,3219666,-2336356,-18465,7035,607,-83,3,0,-1,0,1],[-24,-3,1]],4589,228,10⟩,
⟨pk2 256 79 [[29970234063,7031333,3683200,-2672722,-21124,8048,693,-95,3,-1,-2,0,1],[-27,-3]],4589,228,8⟩,
⟨pk2 256 79 [[33819620808,7934441,4156272,-3016006,-23837,9082,783,-107,3,0,-3,1,2,0,-1],[-30,-4]],4589,228,5⟩,
⟨pk2 256 79 [[33819620808,7934440,4156272,-3016007,-23837,9082,783,-108,3,-1],[-30,-4]],4589,228,3⟩,
⟨pk2 256 79 [[33819620808,7934440,4156272,-3016007,-23837,9082,783,-108,3,0,-2,0,2],[-31,-4,1]],4589,228,1⟩]
set_option maxRecDepth 100000 in
def dtB2_3 : List SD := [
⟨pk2 256 79 [[33819620808,7934440,4156273,-3016006,-23836,9082,782,-107,4,0,-3,0,1,0,-1],[-30,-3]],4589,228,1⟩,
⟨pk2 256 79 [[33819620808,7934441,4156272,-3016007,-23837,9082,783,-107,5,-1,-3,1,3],[-30,-4]],3574,228,1⟩,
⟨pk2 256 79 [[33819620808,7934440,4156272,-3016007,-23837,9082,783,-108,2],[-31,-4,1]],3574,228,1⟩,
⟨pk2 256 79 [[33819620809,7934440,4156272,-3016007,-23837,9082,782,-107,4,-1,-2,0,2,0,-1],[-30,-4]],2784,228,1⟩,
⟨pk2 256 79 [[33819620808,7934441,4156272,-3016006,-23837,9082,783,-107,3,0,-3,1,1],[-30,-3,0,1]],2784,228,1⟩,
⟨pk2 256 79 [[33819620808,7934440,4156272,-3016007,-23837,9082,783,-108,2,0,0,-1],[-31,-4,1]],2168,228,1⟩,
⟨pk2 256 79 [[33819620808,7934440,4156272,-3016007,-23837,9082,783,-107,3,0,-1,1,1],[-30,-4]],1688,228,2⟩,
⟨pk2 256 79 [[33819620808,7934440,4156272,-3016007,-23837,9082,782,-107,5,-2,-4,1,3,0,-1],[-30,-4]],1315,228,2⟩]
set_option maxRecDepth 100000 in
def dtB2_4 : List SD := [
⟨pk2 256 79 [[33819620808,7934441,4156272,-3016006,-23837,9082,783,-108,3,0,-1,0,1],[-31,-3]],1024,178,3⟩,
⟨pk2 256 79 [[33819620808,7934440,4156272,-3016007,-23836,9082,783,-107,4,-1,-3,1,2,0,-1],[-30,-4,1]],1024,178,4⟩,
⟨pk2 256 79 [[33819620809,7934440,4156272,-3016007,-23837,9082,783,-108,3,1,-1,-1,1],[-30,-4]],797,178,4⟩,
⟨pk2 256 79 [[33819620808,7934440,4156272,-3016007,-23837,9082,782,-107,3,-1,-1,0,1],[-31,-4]],621,178,5⟩,
⟨pk2 256 79 [[33819620808,7934441,4156272,-3016006,-23837,9082,783,-107,4,-1,-4,1,2,0,-1],[-30,-4,1]],621,178,6⟩,
⟨pk2 256 79 [[33819620808,7934440,4156272,-3016007,-23837,9082,783,-108,2],[-30,-3]],621,178,7⟩,
⟨pk2 256 79 [[33819620808,7934440,4156272,-3016007,-23837,9082,783,-108,4,0,-2,0,2,0,-1],[-31,-4]],621,178,8⟩,
⟨pk2 256 79 [[33819620808,7934441,4156272,-3016007,-23837,9082,782,-106,6,-1,-5,1,4,0,-1],[-30,-4,1]],621,178,9⟩]
set_option maxRecDepth 100000 in
def dtB2_5 : List SD := [
⟨pk2 256 79 [[33819620808,7934440,4156273,-3016006,-23837,9082,783,-108,1,0,1,0,-1],[-30,-4]],621,178,10⟩,
⟨pk2 256 79 [[33819620809,7934440,4156272,-3016007,-23837,9082,783,-107,3,-1,-2,1,1],[-31,-3]],621,178,11⟩,
⟨pk2 256 79 [[33819620808,7934440,4156272,-3016007,-23836,9082,782,-107,5,-1,-3,1,3,0,-1],[-30,-4]],621,178,12⟩,
⟨pk2 256 79 [[33819620808,7934441,4156272,-3016007,-23837,9082,783,-108,3,1,-2,-1,1],[-30,-4,1]],621,178,13⟩,
⟨pk2 256 79 [[33819620808,7934440,4156272,-3016006,-23837,9082,783,-108,4,0,-2,0,1],[-31,-4]],621,178,15⟩,
⟨pk2 256 79 [[33819620808,7934440,4156272,-3016007,-23837,9082,782,-108,4,0,-3,0,3,1,-1],[-30,-3]],621,178,16⟩,
⟨pk2 256 79 [[33819620808,7934440,4156272,-3016007,-23837,9081,783,-106,3,-3,-2,2,1,-1],[-30,-4,1]],621,178,18⟩,
⟨pk2 256 79 [[33819620808,7934441,4156272,-3016007,-23837,9083,783,-108,4,2,-1,-1,1,0,-1],[-31,-4]],621,178,20⟩]
set_option maxRecDepth 100000 in
def dtB2_6 : List SD := [
⟨pk2 256 79 [[33819544265,7930102,4157243,-3015888,-23840,9082,784,-110,-1,3,3,-3,-2,1,1],[-30,-4]],621,178,22⟩]
end Chem

namespace Chem
set_option maxRecDepth 100000 in
def cfgB3 : Cfg := ⟨256,91,6,232,100,38,30,38,2,14,1⟩
set_option maxRecDepth 100000 in
def stB3_0 : St := ⟨pk2 256 91 [[1267650600228229401496703205376],[],[]],pk2 256 91 [[220781330218834578420944338944,18847682994310922977467695104],[],[]],pk2 256 91 [[503733784464684107703710121984,26296018351154984901303462320,-446231416502078348316809956,95367625190482004595466971,-21517290724892651936102692,5349468178949756956286353,-1434921253175558837913326,402955090878436358223876,-116707652702324765889857,34587928819011385648189,-10423761312469538112990,3225713711594640844264,-1033354600058796088708,287739850470816749929,-69235259994841982351,46731754241465068355,-21157455744388596804],[12676506002282294280192],[]],0,0,4096⟩
set_option maxRecDepth 100000 in
def stB3_1 : St := ⟨pk2 256 91 [[4797229947386749164929433205929,-287202050819000061277533705268,19021159683008013882690536098,-1346396319851719231214082922,96541439175942303173677738,-6300215699694348869043272,186722202755709749590952,77168924256992637525751,-39953363463084045493781,5479209386217259967518,8737920337514300446084,3331142692089835099210,-8501915505753236050259,-27947490744439796897,2250743639025636283425,-207323073771700137670,-25984001929413506580,3215883625134950878,-332140342629179676,35564399088127314,-4438942077494191,776642911089415,-203725164816152,26253866420710,12689890814385,5989857680829,-8509769731892,403253705610,1081053054397,-117932797684,-30221381417,5399026500,-424334791,27810409,-2139936,419651,-160221,7789,17913],[3229478786610219355841,-133944045337331165781,18772269048372128290,-2900998562890194112,506528405651298651,-106572816700285783,25962108814664725,-6925471611815351,1940258428133932,-579416834148324,190950476295088,-46906478100897,2076715651272,-5642774036301,5230767416481,-839238941460,253997271900,-27205088661,2698342496,-289391422,39366571,-7251855,1653555,-520309,197299,-32871,-5553,-3176,4082,-964,1074,-247,904,-115,558,795,-81,867,-82],[-70327826561106,6703251021897,-636350898751,59574444189,-5798931479,639128333,-90803929,17584339,-4130619,1331703,-683403,59037,189575,3496,-63730,10074,-544,819,-91,899,-115,558,795,-81,867,-82,867,-82,867,-105,867,-105,867,-82,867,-105,867,-105,867]],pk2 256 91 [[610336687837615161235828739898,15061777731378893211508402020,-360821570956523148345224746,16921983878958701988634920,-824964303161500141783597,8977214703077812521353,11876865745706535838764,-3484484275606008423823,-87914772719024880647,-1271933780111001099574,2029576450490046000987,513243026461224472138,-1321786470835562190915,-129940677937291809219,377568217684375363446,-7429786206228772665,-5931951340135009160,237141233265946954,-14167821793403956,1536561858218120,-241254752836443,64885109607971,-23847076527263,-361376490450,4155162886990,1477081863464,-1799631283290,-97576761424,261791615340,-7557907245,-8123767756,609002845,1259618,-1086985,9620,63042,-33685,-4038,5585],[-167976464042675941978,-6947709267796010278,1799628717429266243,-239988079190774907,45747655092532557,-10815320170412181,2837832362369343,-788424368740434,226466714239221,-67770275138422,21387827850856,-5826966581320,1167378872430,-683024935857,366371142060,-78297118022,37413377099,-1389190447,115626368,-17375278,3865737,-1001190,270846,-88565,30815,-6108,-171,-1152,92,-597,-292,-492,-349,-479,-402,-350,-480,-346,-480],[-11136828684343,236813282027,-20301021142,1906479873,-239172634,44515250,-10684885,2858271,-772063,275477,-147907,3433,43959,5133,-15410,778,-429,-361,-481,-349,-479,-402,-350,-480,-346,-480,-346,-480,-346,-481,-346,-481,-346,-480,-346,-481,-346,-481,-346]],pk2 256 91 [[1229626047218782439518566582818,-44305632605902723884231879857,4060633424018089508973024156,-254044988144828303168712441,9701047663541801238105212,1735574330312549074152520,-821290862804290837404453,261687626690700489500757,-80153981060040115837536,22111558816324612851754,-4005163130908771186260,2795006177592110279885,-2798178560917864523196,159069827154153516273,536151519389331219730,-23275723824572748459,-19690366984165000920,737846078514240669,-78787461179338104,8181729312280763,-961483831854452,159056580397171,-42659269325385,2996403691522,4885256913834,1482468831195,-2357091068518,60144925723,320812884042,-33871823618,-7713555961,1427871473,-101322901,6494668,-520884,117135,-47009,858,5585],[8572640083962788723022,7390566320284052112,4371177597326438566,-599906430263810907,104180648533147924,-21293288637609311,5072606626426386,-1335978369479134,372773977482334,-108884250002149,33805863907674,-9844782294880,2056614158540,-726208301073,514302612083,-191900513064,55155161937,-6999025281,671515890,-73886589,10449586,-1996806,465232,-147933,55537,-9404,-1559,-1149,977,-475,145,-277,97,-228,-8,53,-219,94,-221],[-10975249552416,1804224809388,-156034786347,14797203886,-1457819104,165519615,-24604347,4958590,-1189577,390819,-202570,14572,57005,2334,-19418,2522,-325,62,-225,97,-228,-8,55,-219,92,-221,92,-221,91,-225,91,-219,97,-220,91,-225,92,-225,91]],439084095299,97764818094,97764818094⟩
set_option maxRecDepth 100000 in
def stB3_2 : St := ⟨pk2 256 91 [[15582017354778469417857247798137,-1951825930108488966641153020571,199680582618394034588408507687,-18832231906670667158579860505,1689633127334792092531041126,-141530809387106358098007013,9648378752859193570588832,-20474506926776103302915,-229128893537444858133388,90812197655379833842977,-41882342077373038048432,16135058517870322189262,1704424956622563233309,-3450509007623654079303,326370231828352493374,750178646319476595631,-542435837898059450126,118690985305976919153,-18980608096063781885,2594006194423979282,-326124536104760315,39743206422739591,-4993060980473285,707914101327397,-122223300346406,23807296565485,-4519015512375,1214340557947,-648886055013,278928315908,-53839366725,-10055065908,10837347770,-3794193442,873684753,-160460991,25731936,-3794029,550039],[25006728451611562379247,-2492238169531442040627,309474809884826480680,-48475747815088170329,8823733420516656291,-1793849642211634802,405276673965474983,-100758866108585043,27013839638244013,-7609944467394584,2173814681678962,-642667631200631,224509430040429,-76962799262136,18392609862448,-4365625127122,1333667287968,-272723301680,40573020118,-4471493322,269010758,37888290,-21118424,6640344,-1858638,514098,-134040,53044,-1760,11361,14274,6472,16254,7343,13728,14186,7925,15667,7737],[-504918619127708,125041619804220,-20488271646069,2791155125949,-341901602488,38890439876,-4138416760,400578945,-30323855,-201036,1336932,-682575,107635,98858,-33000,-6909,27904,7411,9347,15691,7377,13728,14200,7925,15736,7676,15706,7742,15706,7533,15778,7531,15778,7727,15782,7526,15800,7524,15800]],pk2 256 91 [[4662250746510439238966315976739,-345578088248675478189715150043,26517975824307439294537788106,-2045918894997451860222682425,156441763362339435848754712,-10978845187878071166266576,449419656834272781651350,84518695552837475719701,-34636095927146507792715,13309947641980795489257,-13366283568208175023855,5679294333499881793442,3354389057852137124149,-2759588703820936212503,126771781477889785299,512640073118286170227,-329996606933070124634,55905030415780746088,-7346881328973101805,869019047480473329,-99185469003529221,11689156339752185,-1577385387766465,276140288414425,-57078815453073,8764452502265,-670376109509,971796893301,-997186051450,382354805508,-20980219085,-39945088624,20308332540,-4824714019,854311686,-129824328,18192722,-2497540,361560],[4476197703694556715148,-203041424159712807459,67048500582493637501,-16603530806790897178,3634372937747988397,-814835331086647899,196923297968939146,-51344790425024451,14201441178606892,-4077904765982439,1179991901541486,-354321125438864,124679707426818,-41077659878184,9207965030494,-2730489076890,1045755941921,-163340725158,15603447193,-302587134,-312418840,112752476,-31377484,8438604,-2285494,623141,-183317,57842,-16855,2976,1474,-2453,3179,-2333,1516,2401,-2123,3086,-2182],[-368787690012856,62805263633402,-8186553253068,949430868061,-103269661635,10829636232,-1122805891,120359152,-15386171,2394944,539769,-472681,-403304,372321,-58957,-49195,39010,-7677,-352,2917,-2312,1507,2407,-2127,3106,-2202,3098,-2183,3097,-2311,3118,-2312,3118,-2186,3115,-2312,3118,-2312,3118]],pk2 256 91 [[4737078485043417761376586547593,-539754622139281778836081213926,55279664996042694637293453460,-5114830610509022770586191864,446905137777566156721109413,-35106195938127249203456351,1759734573370974921652163,227336819271220736603043,-126984000645304294120229,44066243640664219168910,-19103395938022564585876,7072237023622730657484,665945911453140524863,-1360506889638111980422,76538840054993142969,332170745733181968876,-224443456368588942214,43028039960751743510,-6509801762202496630,858189056546918251,-105496327148587892,12749054750072935,-1623894108275407,241915917148343,-43787448986230,7870020229279,-1229535620841,529013920824,-405827688639,163554098382,-18319267747,-12545265321,7773330652,-2145419173,429995347,-72257883,10938382,-1567742,227018],[13916608814337042860306,-691642417912333409360,93830695416643790563,-15971372711406817701,3049334657092291787,-636925123111213968,146666697447329964,-36969452166205730,10002924286486223,-2834076521108728,812960815830012,-241432610749613,84346699192086,-28578958522101,6739384363734,-1713432318741,568543735767,-106882380707,13793892760,-1171399420,-12392252,37694680,-13105265,3762659,-1034295,283592,-79414,27406,-4904,3332,3675,754,4594,1024,3552,3845,1245,4406,1155],[-205957158741245,46329652290664,-7088262599319,927315723457,-110536702299,12355751502,-1307328163,129180682,-11239511,503350,482156,-292193,-73979,117261,-22899,-14310,16497,-331,2008,4389,1037,3535,3864,1232,4430,1135,4419,1156,4429,1082,4446,1088,4447,1149,4464,1071,4456,1072,4458]],44610796266714,21085571672939,9932872606261⟩
set_option maxRecDepth 100000 in
def stB3_3 : St := ⟨pk2 256 91 [[16384187758678951287154927716937,-2272165069171773315776439227983,257395968983497917257321569114,-26606678735022553426564131688,2595827143093478687230487751,-237335831436850811972966659,18777465153958233300970616,-708686125419659529932193,-271225609872629372105886,135323436638596201891179,3982161737118905216592,-17426553376324356783802,-29940256210263840849353,18787031201057442398748,3365902858513846726310,-3584501009764125176449,1783346452290483325265,-445439096428425977054,81959206144352071021,-12791742380284905190,1803469959522317488,-238391780106008521,30649962934682182,-4087123229537332,508708918222708,-12421654788539,7004286409726,-16423474005668,7183526761098,-799891698218,-994728151613,562532337139,-190558222868,44096490279,-8140410985,1299952975,-188644620,25619686,-3351137],[28933124542523338139164,-3358138313025166596132,153921754105382983743,51537684359280731423,-20906282531104344903,5597544719471943586,-1383294787191864400,347586462134851260,-91767375568745378,25461074289522849,-7114544573742115,2044358423670099,-781990185237057,274039939837380,-38618111813190,5390276549610,-1354256989355,242526322424,-7448391078,-9058442885,3725327562,-1077308339,285212876,-75608168,19983437,-5274830,1676005,-563475,167615,-21814,8615,19364,-1268,20296,4475,3256,19077,-931,19789],[1312615650553481,-390825105531147,75953160829700,-12070275206040,1693870630116,-216687420410,25357675629,-2598064577,185446017,10815280,-16898282,8369948,1727888,-1945855,-468820,544427,-262061,74923,4925,1100,19988,4568,3243,19070,-972,19863,-1068,19835,-1053,20243,-1157,20273,-1162,19850,-1070,20262,-1143,20270,-1146]],pk2 256 91 [[25331457770084458100869853606050,-4361386203817000047755395720068,567104719548921779134990365996,-65057913193577729154966157445,6916281628058890824170503049,-686472995370998625307069991,60906202745520704365734613,-3700380430313892828788747,-250212951833511644861087,187550816557642650577842,-149320051157798617527998,72844234304522254803380,35929065294567233541284,-26086630090185510424452,-7190057255916758678545,6358925624659055133592,-3083382540211278182155,713668295115253187519,-125119080685735463799,18864879281129470375,-2592888555970687365,336806081158405785,-42692199725823944,5490578683069921,-755402456268684,120692838139756,-23278614391430,4511041870535,-652370686150,-146906036284,133780338879,-1886847029,-17020640678,9323203309,-2900597395,678794311,-133320444,23679987,-3911409],[56733576838117280326689,-8939963989839492241036,1492867358545250518600,-270869265742298597064,51813197304659964151,-10483125768809693265,2291245724281507722,-547264237230201145,141993300340377116,-39235808611051562,10959937694930611,-3158792254697335,1216435922320372,-422265559276414,56012490233869,-8279672336545,2733326504215,-653932023637,120881736860,-20503967953,3524628500,-641403854,125053397,-26280732,5982788,-1383491,386087,-78180,87629,9884,63300,18456,63577,23773,52218,53024,26818,60274,25609],[-2157841570572008,606414702452649,-113387216229251,17511403913186,-2407306595525,304289546039,-35684072235,3794456137,-321532002,3391887,8927053,-3411596,1437589,-676069,223618,8002,16582,70850,20023,63090,23646,52353,53058,26765,60555,25388,60520,25665,60500,24786,60840,24762,60837,25579,60822,24738,60932,24723,60930]],pk2 256 91 [[10100877030203293695693188649894,-1620460930383462288646233685845,204493825195130710200708858787,-22793944544059051439022341138,2362672687793631052464608756,-227966470753162030380003526,19182477465256009389114174,-899695055859718013160917,-188235881493001891404493,97727892929390425923434,-42038496973096148093954,15726880014297463614656,1335255914572581776573,-1841770025435667782642,-1061497621269723019729,752825419143053148473,-350834538352357327737,69484847446357695186,-11085386208823498732,1552529034027384147,-201206152516127529,25041250856150625,-3068173199177465,362018881849278,-62545470749546,26232945490069,-4163293965640,-2691417640396,1532112829279,-233068988432,-197207617534,132043818085,-49453926695,12870179521,-2681119158,483108978,-78891482,12104441,-1784012],[27573456361965213448036,-3121787703913277611669,414947044756326281309,-55408048938805197134,7851197632522034313,-1248320776116090228,233267079564191413,-51515405200668313,12991037816024365,-3567702089113700,997080013968155,-289136295480225,112401622384799,-38339748494798,4574247085054,-779101021389,369962688690,-106955233819,28214430016,-7221037570,1759772259,-416119981,99135589,-24569770,6252875,-1600772,493834,-153426,61681,-2900,17692,9043,15453,10624,13954,13880,11101,14691,10940],[-219622484922570,56351436066114,-9655068915265,1394643937385,-182097669626,22289965965,-2620807938,302942681,-34477890,3642920,-1893662,1174229,722737,-615919,-50431,129302,-57715,35379,5988,15897,10518,14000,13878,11067,14762,10909,14715,10977,14722,10861,14776,10872,14775,10953,14815,10843,14816,10842,14809]],3727853663946466,4787233953212503,830029917363081⟩
set_option maxRecDepth 100000 in
def stB3_4 : St := ⟨pk2 256 91 [[679828042738636223078165045429,82269144419407494097776004413,-7076357311953706413300364373,319267149031446880782579579,24201996849594704269917680,-8506791008836216719928758,1399306145553024105571132,-192242744125091659247566,36477253887779572172931,1211390772007058810435,-11803823362527605848522,-5438506690837791663534,7642927068950766738646,1915595019509845563622,-1898710698987631424022,-147463285492004224128,119234093049473857691,-2902144937122272193,-1190563362297967883,249776659041041348,-29792900332407761,2399350917018760,-167027028603883,-151113044159669,101650464012486,30782853850715,-26682579338158,-5261266030743,4777744183750,102960102083,-359866438166,30580042280,8550474930,-1810419722,154575757,2073221,-2881882,1135337,-365306],[-1033714132593042148831,77670686279640965597,-22594950764727369115,-968959682188403779,678350715447398076,-95907457229251449,876988083514386,3693524859786653,-1508038221809269,490555553002288,-150302393442174,38385706742211,-13749183269049,8381995561111,-1423980308773,-175755547334,-183050282691,-1064825890,-2035992326,374938295,25668975,-19718367,4347404,-1100148,264346,99040,-46361,-23559,4086,-2499,-4500,-2487,-4646,-2946,-4005,-4505,-2983,-4522,-3015],[135450457862886,2398205104173,-2089432646608,331935606542,-31671943268,1182167760,290186553,-101144982,26746044,-4874727,-1588991,-1272617,2026833,176110,-471453,19405,24737,-8619,-2718,-4553,-2945,-4010,-4511,-2979,-4539,-3006,-4519,-3021,-4522,-2966,-4527,-2969,-4527,-3019,-4543,-2969,-4534,-2969,-4533]],pk2 256 91 [[40649384797726410635567862900287,-6783464224542075690733394958674,835683611271450941720829404709,-91160623587916998629526213392,9214611604490972877817175441,-859892542606960525565497618,68495026579319976220571176,-2586713588495386746418221,-824019374386927407763479,387156378855106146188771,-139827240240739404671887,37435034169337094015192,-3686127640071950174702,3234394661287140871549,-2953089700813921699493,861626680701926887590,-171664677234598131510,8609413827110615525,566175083958390476,-200640340031331352,29654991374435764,-3712624582695647,650657137522426,7529104164790,-59152253109425,-43111674623009,29492625962957,4679186107054,-4488565440991,-236748031236,385651925699,-31863255719,-8048769834,1655601332,-132297670,-4389992,3116822,-1163553,418598],[87577520030026687765114,-12248211485941461908860,1419181791440539187123,-143906082992438730051,12973101098003426761,-955542157156913824,20904090317287187,16247546321311404,-6587685267235970,2121171025873198,-695528401478587,187035971606937,-28109557743405,18196453457295,-12647577601603,3335650530209,-782025383463,122818580604,-11575693493,1147867578,-196812940,40420629,-7350401,1697362,-363875,-16770,54814,70982,32341,44751,44075,44909,46180,46082,46480,45046,46606,45258,46525],[151093100871778,-38355343348928,6144047984473,-764998533441,76804550337,-6006574926,285238287,14246277,-8859993,298955,2907821,920681,-1833598,-209244,518393,806,23426,48325,45742,45876,45982,46663,45054,46552,45422,46458,45291,46631,45294,46510,45424,46531,45419,46578,45518,46493,45512,46492,45510]],pk2 256 91 [[10624125629616039349602282500886,-1689907123272965801435737936319,210740279737910536506951711805,-23261208570287961454517134805,2385644161325805301954769313,-226883645272782051183583204,18561347223103764699397216,-753603268874781896408862,-222106125828159645588195,108517835788037114473438,-38520472043338642035925,10674271313054510070332,-2070842560470050339449,1204371331638783893063,-641814079182006951264,159176658992864019055,-47959065692634763258,5121948061818062963,-585881851260940439,61604539206775352,-5816792521039755,427542705672315,-107695260369,-10524457996004,4009613042136,-1542269181583,414377153842,-32099385807,16765519454,-17867563714,3976069670,-39423019,34300180,-19179349,2660718,-216557,19849,2466,11819],[28131589745572223040839,-3184669977552551487004,371442433892706905803,-40007106420384948987,4031372723858226592,-371624172601327867,27474473111427858,-164080561965590,-688633724374141,276184312638928,-94891457964328,25294967917460,-4636147843456,3187235609072,-1636323300080,343497964512,-111727188108,12580021716,-1441755408,166534455,-19197547,2389475,-355985,80877,-10629,16434,4201,12179,10023,10994,11030,10981,11607,11308,11610,11195,11480,11335,11409],[35551179922608,-3502404916589,414469720959,-45234013574,4845452921,-540721257,68211604,-10796345,2256402,-576481,182334,-36021,22191,-2472,13515,5288,12356,11078,11265,11532,11280,11642,11191,11448,11399,11398,11354,11449,11358,11422,11386,11436,11391,11426,11436,11409,11431,11410,11422]],55958423406687093,681720050779708472,12459492711645173⟩
set_option maxRecDepth 100000 in
def stB3_5 : St := ⟨pk2 256 91 [[129734910855461431838185328622,-777074588332676255124723318,237545881822502658241118661,13552391034796068709120315,11454062771696886400381487,129886754072799797982124,-42401643119203874965945,-31450759421386739111891,4397900318740541331510,153350477689048744778,-30445485274965333384,25289218384741070161,-30737644726996836236,-5982636717977716138,6317434691774301880,1077984751734670598,-460141284470335688,-71964021402936488,-8650279854441714,2500340977682494,985200925267850,44989013472787,-26358880840617,-997348626103,640169794697,4363552267,-17139575070,3479749086,-458031740,-384741393,-11230623,71268322,8399519,-4953619,-1384752,161257,80541,-2047,-2436],[86711400395209454741,4843930107883730230,-725006806668357284,-598078723470300277,-85520173101471972,2524592680999880,2315811030583737,-176004727187533,-45304694834459,4629836220598,1855306645394,-534352146530,94778311718,-29012569433,-2657029537,-5193095553,3485711460,843819598,-21131625,-75538270,-11418000,1561536,319418,-63486,-4686,2189,-153,-89,19,-12,-12,-19,-9,-16,-12,-11,-16,-10,-17],[-579336424056,7529628836,25627572402,8970463644,1149890218,-72650021,-26086822,2597775,366853,-89075,-571,2689,-927,250,133,6,-53,-22,-15,-8,-16,-13,-11,-17,-10,-17,-11,-16,-11,-16,-11,-16,-11,-16,-10,-17,-10,-17,-10]],pk2 256 91 [[30298479163529480873548789192297,-4578192849622679128128928941758,505270803142163798993956910481,-45382701713079690300615441329,3008124936958425360030666679,-19706424548901635957438255,-46570737046850916280118019,13153937440821902682220066,-2869775050403019839915301,612459943271336725301945,-151428922403678980820456,26672393789992696924517,2809422641867480482861,3459714268001379993225,-3151999744445526358921,403285496974658823096,-20739387726238935491,2680220420971094939,-126536959995463804,-16121793254440519,6289911035311386,-2037704800003138,501687463312025,-119363724268398,31516288245518,-6241394692230,1156518199032,-730375239391,278397618855,-40286840628,6297812741,-2736892900,690857036,-62691539,8066782,-631116,-29289,26140,32228],[59112673800358367914575,-6359142147117472982315,419161329839281334885,-17949317027131666529,-1186814569368594561,624230074059713378,-157423456073872338,35279789092186270,-8114179348669556,2051273969364466,-583680358966559,146314135226802,-27045080239251,16816357242096,-8297848974631,1842891363025,-618276677082,64885464273,-6624469031,587251078,-16085329,-946884,-396757,201592,-34281,53618,8206,35054,26367,30950,29098,31134,30515,31662,31202,29761,32018,29934,31922],[202618100402795,-18872298840387,1577870388720,-131609738505,5602522858,159408109,-65120899,6657370,2856521,-2017720,789445,-342619,214943,-3695,22301,10340,36513,29327,31548,30362,31587,31331,29760,31974,30040,31886,29958,32001,29961,31958,30048,31967,30043,31960,30108,31937,30108,31934,30105]],pk2 256 91 [[9486974329568287568686199370860,-1469041119970420003174709664558,176097874242994957927410670983,-18238580558867454539328506269,1675580531808036942493080688,-126467282489639365337488445,4265517730608461163652462,1273463572922527738189787,-498607354945255804839287,141060331165932145277870,-40102664067209680904461,10060462221246978872880,-1856368714163608736009,1026620694891828779270,-527740525264655019311,130514668645142150054,-40857629640768533447,4243993671005337387,-447169545873466823,41856248679610719,-3076665447982610,56695041754502,47946730023421,-17084715028668,4723194406259,-1169688453757,290451923102,-85305594828,25368730735,-7810118761,2118523016,-382363670,77582183,-8861173,1009313,-97933,19677,6676,9558],[24542208181784262917944,-2514684474363808905871,254985035000249967602,-24109529311302891076,1992003787518653451,-114423608058717763,-5044961748594022,3909686811285259,-1162200145079201,313500803246298,-89623388149016,22085729123534,-3888418230860,2553529584323,-1272503365897,273142095873,-91815280911,8883031078,-977382642,99855922,-10122647,1205400,-195882,56690,-8363,14137,3978,10821,8808,9714,9765,9719,10270,10010,10275,9909,10165,10031,10100],[30659167184458,-2353128145634,240889945219,-24320084909,2288512694,-217768727,25606291,-4909266,1407736,-434481,144331,-42180,28282,1281,10238,4016,11065,9832,9970,10207,9986,10303,9905,10134,10086,10090,10046,10135,10050,10111,10073,10123,10079,10115,10119,10100,10114,10100,10104]],85619436166421854,1719746643623988957,19063702583929866⟩
set_option maxRecDepth 100000 in
def stB3_6 : St := ⟨pk2 256 91 [[228612790507548465237067087152,-6206141959941633379188082986,957273991165354186530172940,-142316931855763668208437754,22287135319742518946128272,-3588217105050360749705397,580949759918376733698412,-93162006681334198030111,14412878365418899783642,-2088503128614446906710,289909603912882036585,19450657121104889044,-44339399260333540591,-2527787353869077796,5829862484326952217,1347320475084830971,-646606055166467758,-29862614410031323,-2199349993965031,222867321813597,-35683749398852,6642709116551,-1374729107605,305081031134,-73000434793,20979117999,-5813363518,1108218632,-290883131,138728467,-35296591,7434099,-1964667,33932,-12437,2171,-403,71,-23],[206372925233510950954,-7034641942668944813,3702051942781240940,-751285073176939412,34333098905130181,-4712058053285520,759349152731746,-135854818144460,27003484757876,-6187881376552,1593871172790,-419429623236,111557410423,-40975549693,12679404099,-5791050525,2604562406,88148538,7201436,-725352,356376,-51065,10682,-2361,528,-147,26,-14,4,-8,4,-7,6,-5,3,6,-4,6,-4],[-901102340024,-47158360743,-2132390412,-146627765,-40078589,4013784,-1341265,395170,-83229,20455,-5331,1334,-349,133,-55,4,-13,4,-5,7,-4,2,6,-4,7,-4,6,-3,6,-4,7,-4,7,-4,7,-5,6,-4,6]],pk2 256 91 [[11692540075846807088950753294372,-1393038505503985995359919222747,89589925614616798519589416402,2041891760933714501407125988,-1874666435972853409580189047,424301162981761645000646207,-75805916168051886415871518,12363247300538487979403903,-1937562978016976541062672,304467306210886035771272,-53332123970746266826506,6615705361775599522722,1529267535821907149723,689410216602560667278,-754303818243820613496,74221612124920731369,-1200235368571280526,203670566188020646,38721945359039117,-15139757371727647,3664801153281994,-749882699515149,148949586038339,-32200050529440,7649113723144,-1415646809016,250046030248,-149313065439,55586593927,-7836728375,1425773372,-738409547,185860512,-7172479,-655751,287227,-41957,17719,10741],[18330497841820586846706,230222078218617942413,-344971281386872843670,93136994842465508864,-8882823967653793022,385271926548628297,45653653104139301,-15198168305624967,2566077742402502,-270123191706141,-14991324450513,14641500377123,-4196357446233,3798459564702,-1608189340503,347162888238,-162237138186,7320613143,133348123,-140912222,37150765,-5777931,656843,-7327,-14127,22340,3217,13779,10467,12155,11582,12228,12150,12470,12380,11830,12608,11926,12561],[63448935038691,-1465158094384,-218268308470,82711297525,1430535428,-1156443002,181049849,-5321789,-518709,-376388,285107,-136136,77675,-4837,12336,3700,14187,11733,12404,12096,12441,12428,11831,12585,11968,12551,11932,12598,11933,12579,11968,12585,11967,12583,11994,12571,11996,12569,11992]],pk2 256 91 [[6566935224197845107143685318247,-928175345856122060914194005476,95445359866327954646641042311,-7289880356106961103581171493,239432373777480049580066967,60038308857143352429726943,-19820580895493545466376758,4303366648331686522381535,-842402049338679917650174,164809416975094713628621,-34921553251495180928641,7284530010397780630708,-1220524547319682825934,554513961754221003286,-272283274293518001468,72795256201689535876,-25010897761130931678,2161740705187398174,-168968764970676878,6029251371172432,1419058594567998,-488421933629493,108539882469397,-21763709767583,4338097450493,-870173953134,182553171436,-44336919586,11895808925,-3750913101,1047983488,-200651143,42638615,-4051970,343967,-11609,5066,5870,6396],[15697064349250760454319,-1007272624940822714275,20112108211633534243,16590861141940542543,-2894762485177331211,392437799437861962,-50418029722983018,6807384935855708,-1038259710283177,190248256676544,-43916864932125,9486416318743,-1363841872413,1091213180608,-557843811986,122242275635,-46170625355,1973035002,32885078,-47695058,5770894,-562411,8259,26451,-5270,9831,2684,7452,6075,6692,6736,6704,7086,6911,7092,6841,7015,6926,6969],[17972955774683,-293641225330,-61143261543,33139595638,-2300161508,93727892,15465503,-4924476,1346999,-383420,121678,-34470,20265,273,7372,2697,7603,6799,6877,7045,6894,7110,6839,6993,6962,6965,6934,6995,6938,6979,6954,6985,6956,6981,6985,6971,6982,6970,6973]],121071073224433795,2431826009843900660,26957231147627837⟩
set_option maxRecDepth 100000 in
def stB3_7 : St := ⟨pk2 256 91 [[421467876820321896722131806652,-17218259382476643962177371909,2475093699171685210471377330,-356894344634523608264447341,53496369835849021202530550,-8204997263008063390624582,1263693408721552503125361,-191893073893736573469242,27795692809839251219903,-3597034776548011030849,352023274797104803012,56756112766189323006,-65006893475765602943,8432314589078465971,1422219541314029134,2042933976023668776,-893430987358797407,-62140375780284114,-250869457436891,-298532611193447,66311358062408,-12162285939333,1971702655316,-262340167018,16578144688,6887608916,-3987075079,1367029364,-454695126,141791187,-37835516,13654578,-3244443,-34155,-8407,1034,-149,18,-21],[413415553127503915037,-32420797491725947615,8845019062179735143,-1673846046190487366,-3436779547314781,6570160743271788,-1568712925009296,304741122131012,-51464296704616,7089278232277,-473831131113,-166793198975,111401297262,-44750425818,12578432386,-8991696543,4031506145,147193425,22473437,-3450660,907796,-98025,17903,-3452,730,-200,32,-22,3,-13,6,-12,7,-7,3,7,-6,7,-7],[-1347837975467,-78547852457,-5654641811,446602002,-266116995,43644906,-9426735,1832157,-288270,49972,-10189,2334,-619,173,-65,9,-23,6,-8,8,-7,3,6,-7,7,-7,7,-7,7,-8,7,-7,8,-7,8,-8,7,-8,7]],pk2 256 91 [[3863452770251296022914377488386,-356081872277571494993236382623,4648438399256551932625562677,4250436613219962875981420812,-990483465428095601084534746,163928451168148767515384580,-23831970761164833824066857,3238584224160627675853628,-419645160881620224497568,52348751190685685268896,-6887145563192546057999,323067960426845239076,510280335896309918664,26664852767633813389,-82286472405172486088,12653868819965592829,-3757103420801559198,492230735143839439,-39619790388333365,646191535610145,633994391533327,-185595862247285,40576031946093,-8483285284077,1836164168022,-374665469517,76834203940,-23640543055,6968211975,-1339700235,346013137,-159423103,35379860,1834820,-677737,125687,-12782,4952,3765],[5198207511485309920144,701055560908520455949,-195813141220594032579,36394983919430326037,-434318984143504679,-543631559786373435,122367279427903481,-18751283923240685,2369242314315818,-240344484653990,10912025081726,3373723384446,-1700701231475,888837720535,-250712301329,86476961726,-42818961044,-380046209,514638614,-112873438,19656447,-2283304,169467,16536,-8465,7730,1090,4522,3537,4014,3914,4042,4109,4144,4164,3992,4192,4033,4171],[15408980057815,605229948323,-65176846029,-3869819018,10247683726,-1213402724,2506656,40267115,-8654459,1100821,-50660,-25683,20187,-2009,4815,1286,4607,3989,4115,4093,4133,4178,3992,4182,4049,4171,4035,4186,4037,4179,4047,4181,4048,4181,4058,4176,4057,4176,4057]],pk2 256 91 [[4025418798507931376342666337356,-496021539017733658995661632186,38100554211394692971591466043,-643904910945718120115085490,-458585403060903429150477933,124563338244170618876816656,-24171624166639702337456850,4195343868809078718757478,-699729092700862618394718,117168789647143863629700,-20800398329447460712759,3735626548941900327483,-553991898120447258708,189553313818124277782,-81761633415456181799,31492442172551433624,-13296440863299892080,842535377042006259,-23092679062944662,-8137845784291219,2472486859820467,-499766777052369,88557380494525,-14962418256588,2523561018051,-435260389451,78669788993,-15025908433,3290343543,-1078463642,327852360,-84439185,20108631,-1389935,38642,17913,-368,3976,3811],[8579164440403521666968,-64974887707344007669,-99440309797594840147,29159146645993353818,-3400439476928461677,288439853686852588,-15101851353570372,-644356319876690,359248607136228,-71017690271712,9185527095269,-1088579039244,355515514791,182027561235,-120236605516,42765308648,-19511619761,-881023873,360257655,-74684609,5885393,-238856,-58296,30534,-5941,6362,1550,4496,3685,4046,4081,4060,4295,4192,4301,4150,4250,4200,4224],[8527134609833,654578290267,-149976881470,32366820114,778394481,-523961830,101261832,-12479297,1591356,-276758,74594,-20216,11729,14,4575,1614,4572,4135,4166,4271,4180,4311,4149,4236,4222,4222,4205,4239,4208,4229,4217,4234,4219,4231,4235,4226,4232,4225,4229]],487971738045991882,2808220168266631014,139624725827612912⟩
set_option maxRecDepth 100000 in
def stB3_8 : St := ⟨pk2 256 91 [[673955634504890108620815880538,-25807690708970490824140862479,3291366168405772682717965767,-423653163248906766032885452,56733259887147264418134947,-7817997708422784571324911,1083674493107916265553775,-146331304642021945866866,17905258266799841884336,-1541218918728260660276,-87345619798116596859,133872147176827028868,-72214784190426051323,20189892923691417393,-3233152186093693934,1703364313797274572,-696783401836470518,-181468279022378178,10383594089030545,-2216625233773583,367204307798140,-58069730968197,8786633932204,-1217541204288,134625581314,-3708319122,-4498790266,2188778257,-749297282,198689634,-54632471,20970012,-3678606,-569670,59647,-10755,1974,-372,3],[555101076369418007755,-39262488463175403228,9361692127753660535,-1533052989018867890,706295921506900984,80747142617693797,-13646280343290262,2058772546925153,-298339127258693,39700644024435,-4171627967284,30222794967,199582094469,-80947697571,22798736986,-15792053150,6448524492,269159553,67078393,-9752865,2114045,-347842,-27245,5057,-988,57,-22,-74,-23,-58,-23,-64,-21,-59,-27,-43,-36,-41,-35],[-2070303495332,-118314699443,-22473529432,3709335018,-1073067932,227808725,-28262630,4580198,-512868,147835,-1438,-1213,-22,50,-80,16,-80,-24,-50,-31,-40,-37,-34,-47,-38,-44,-32,-48,-29,-22,-40,-47,-42,-47,-41,-47,-41,-47,-42]],pk2 256 91 [[1656119369171284823983516850868,-144105748246855464820744189226,841216707232917122818209070,1727198362237070607478276087,-362580303525716546067063974,55473557331823550855034399,-7526564344529842244561333,960946211136967397109209,-117910152726678476737288,14013442285718729529710,-1714331276976744760967,157301850161613548322,48204568997163252680,-18373572453645531706,-1320704379668988503,8125339282574699867,-4104432497381326540,321227605078446486,-11665692988595608,-2848745081970007,964597410719727,-202793462725118,37088910679439,-6470960110230,1127200969537,-200580653133,36314788322,-6585398270,1155508069,-163067029,40480248,-28158299,5550006,1528913,-272810,38670,-2335,1489,1543],[2443578318175283532305,342492825911877065207,-77731304171608285476,12433434488829294470,-3578788901536704814,-141577329151061023,90812761544784011,-15780709521715098,1939708314505553,-183020134995879,9241635320832,1562656411314,-805349591226,262910732464,-70554067818,35461622853,-12612789224,-1202660143,408973406,-86565694,14498223,-2079098,151350,6619,-4610,3272,359,1788,1439,1599,1592,1608,1695,1659,1711,1624,1698,1653,1684],[4194990541029,410407944942,4536483223,-9930523323,2616937446,-1908135497,174020016,3716035,-3789414,2316910,-405930,39699,2684,-818,2075,455,1850,1629,1655,1672,1675,1687,1642,1676,1672,1668,1650,1681,1642,1684,1630,1695,1654,1695,1659,1693,1658,1693,1656]],pk2 256 91 [[2504894962528711772770602505647,-263729756052391638946549389524,12419576546486128131909397088,1483144590677821665451878513,-542096021663072559383969264,107729066374524063341957999,-18014968376156016722092207,2795231021145675078363920,-418826212371297618872205,62102623067871398671310,-9430207142248951258814,1459809526620058546242,-194978286968222518945,22434789466430788195,-6278437757279242590,14210499414320463126,-7591805291433470275,316076547177403127,16745558484677499,-9060541131481218,1968567649546566,-345319004232125,55254411119945,-8463141092661,1274738988080,-193361485953,30070702086,-4512998667,585008817,-98997667,56750201,-36216979,9795799,-433738,-35766,18358,-1019,2404,2260],[4699823974228086685386,259980596268949042577,-112373663709456033401,24833713170229168294,-6351112540989944911,500659044329670678,3987200274635822,-9336639194961850,2183477442924024,-386563144721421,60931434604290,-9139407969426,1404973284703,-203304886527,18460247071,18829061419,-8779234694,-1296827000,358363682,-85284441,16273075,-545547,-117777,42499,-8169,4487,798,2668,2196,2405,2433,2417,2562,2498,2567,2475,2534,2506,2519],[3698345896240,747770342090,-106356732784,14093463229,-4040430448,-1402649376,333156633,-54862962,8015640,-385042,-32940,11219,2275,659,2618,956,2700,2474,2482,2548,2493,2571,2477,2524,2521,2517,2509,2527,2512,2523,2516,2524,2517,2524,2527,2521,2525,2520,2524]],3521551491178410097,5805057536239410394,784095449207692873⟩
set_option maxRecDepth 100000 in
def stB3_9 : St := ⟨pk2 256 91 [[1020231164852272581110387802467,-20334377300832730822782095765,2161918884652239236653806058,-229412594365232222962641142,25645835291082264472463195,-3053178664510777357937204,377140037649370837150146,-45480261373186288625501,4494545829168890559163,-21357864698922080333,-185443504002181201545,73140061711433576034,-33790417234213919281,25667469765006615036,-6965575267104107617,-1781617969240713312,483317414928073639,-424356472511759072,11908419585015145,-2207758435580984,209840906295136,-6991288408627,-3647321407475,1516237003730,-437451924452,112168871953,-27007961585,6357266880,-1587323781,383842938,-76299684,13660928,3989160,-3370953,320945,-39298,5296,-789,-203],[417967967285504224652,-15336191067309130614,4160391619237432777,-434467316786310218,436599060128667130,249893402534611406,-24089773635366709,2014831447160467,-117634483118414,-10461438564705,7146539590278,-2400224409482,739374916257,-220495201144,58322306428,-25946221276,9039186076,1589605730,35671526,5893703,-3733809,1826195,-518693,67377,-9080,709,-143,-298,-230,-254,-221,-273,-266,-280,-272,-266,-281,-280,-269],[-3741879102774,-305104899824,-54522124414,6945920549,-2086399127,-42308265,41081631,-9748871,2375741,-345502,131662,-19936,1183,-8,-381,67,-364,-245,-273,-266,-272,-276,-249,-271,-258,-277,-245,-288,-225,-247,-258,-267,-268,-264,-268,-266,-271,-266,-273]],pk2 256 91 [[999429469941304419924814336891,-97865508149149609182267216768,3265782640506492745444085114,555930110453546085741058389,-147246482618357567014012129,24089410749732739162062503,-3410339861454649468312174,454687599335408077255065,-59580915206345781918095,8033091867755601856337,-1212957029246193071745,244718888924417841011,-63262216451915634321,2462676266751257561,2686815572245319433,6305341652701904227,-3144974849268170102,-26339001500790074,38357873782254884,-9092836504624852,1688636618658721,-280448381397405,43687179037353,-6474214017233,898809452062,-109429457016,9321768001,564479629,-879137757,432312714,-128011381,26887065,-4556082,739837,88872,-31204,8572,-1131,981],[1822577197052201333298,148596693507255842682,-35160288911521784963,5603967546879357635,-1064730692532367929,-37781723947050164,19961686270367370,-2594745148196421,173868094676476,5107984358143,-3680059586837,607681160791,-11343828821,-34276486924,9630226592,-455078023,2869118516,-1902880507,364498356,-77575815,12391690,-1391504,-76914,53673,-13337,3572,-230,811,639,718,735,690,805,733,805,736,779,748,779],[179814220454,360157739333,-19522093545,1206440908,185266947,-252299235,-33736234,17181365,-3822680,1024642,-93048,-7751,6116,-1366,1091,162,788,776,736,779,751,775,769,746,785,749,782,751,795,750,746,786,750,786,753,785,754,786,755]],pk2 256 91 [[1641393466740650748874604366272,-143170007795621953227411015765,2270271994137477887488066338,1748429520787094570862931000,-428197731828418562224179685,73486661685076193560704441,-11010952193903623123899175,1534525937223513935760379,-203411522384346264636050,25658665205938413606608,-3019960662757125105870,339775800734426146786,-33437619777608389549,-28867088775722239226,17190785568805746285,6815145063981518883,-4530084877505832703,41479181712707607,29233697982623559,-8154570359974853,1500894252733519,-238746051596142,35129569539801,-4892804037565,641313340133,-75352258112,7272511989,-418932224,-379429439,305511809,-65711239,-9293726,4756939,-517096,40715,-1617,2020,854,1356],[2651461123187307038962,313873849236327987479,-89990933708680404452,16972697619089740684,-3281373582480570600,144028549956646370,35015313104184315,-10484209504447295,1917659709316305,-297395879433408,42703958200569,-5878936046051,823416382394,-170960572035,32544858222,11782420422,-2939412879,-987534527,269078289,-61635606,9723506,17177,-203243,48522,-8832,3186,337,1503,1239,1355,1387,1357,1460,1410,1462,1400,1436,1418,1430],[891400945977,567386883956,-56488395445,1442297761,654977362,-1401489282,244100752,-29238770,2115172,445520,-114633,18041,7,377,1471,534,1506,1413,1402,1448,1411,1460,1409,1431,1435,1426,1430,1428,1437,1435,1429,1435,1427,1437,1433,1433,1431,1432,1430]],25510116056913403358,25510116056913403358,5679986778297124967⟩
set_option maxRecDepth 100000 in
def stB3_10 : St := ⟨pk2 256 91 [[1267650600228285413881472319910,914886022409997534,541528003688141262,-1101314674670154093,602102197763031788,4170468667893454233,-2128920771284279495,-14974611449813239895,6371805430657063034,37728901195233408164,-11504738412593537741,-46521218737919088836,12016048881398046954,29960383925522278731,-7053920251689538875,-6859682462139019663,1783307869387583482,-498004659169557220,-33068709241789290,3850700514053059,-799513937895162,164576204315494,-32876197047913,6466209084216,-1258672995419,242048226645,-44225451583,7515675285,-1628524626,389357014,2924848,-38885049,20871854,-6328160,119421,36618,-9639,1929,-1008],[517147080980666471,188275299358179022,-936634102314408416,-948591884528363860,107987075170489031,398596682537974359,-14635735579352127,-1483234835164097,498681280023551,-105045122091716,21299979745397,-4410120887295,1011259842598,-313709023255,80440808785,-20697058412,6069582508,4311279312,-33845493,39741642,-15966082,5268464,-872255,37682,2975,-2418,301,-663,-477,-545,-509,-545,-593,-574,-599,-563,-599,-583,-589],[-5122324607271,-701750135525,-72773912522,7551156854,-1633064057,-912431303,165321918,-28509766,4487122,-848774,245468,-16951,-3779,1162,-1009,119,-686,-573,-561,-577,-573,-585,-560,-564,-575,-579,-551,-594,-544,-538,-549,-585,-558,-580,-559,-585,-565,-585,-570]],pk2 256 91 [[926620728798902280515437062642,-94682889758882608618535913899,3929497784087930797146634911,379709580029995349512307846,-119776352304134436360567488,20498550321245561503280226,-2975845828471622460663773,404034640718179011793206,-53904329617534934197782,7483305359048966968458,-1186819077308725173221,244346810207205825836,-67933905778049609329,15140162497814597861,-2087515927400501863,4474564026611623055,-2154731838551697260,-366421927862309178,76101797371104941,-12048213351389337,1746016462731032,-233294813942484,27758445431542,-2536437531464,12259872621,84230837051,-31669287508,8911777816,-2758957342,908750651,-241729232,49116546,-2423473,-2083253,762522,-127729,20724,-2749,790],[1785719768954868847647,118260884205426144563,-29671738893322388966,4925986602002522475,-742641888980494045,104346277862852788,-13570879000374409,1559433301875390,-127732937650031,-5361219512816,6777407550275,-2570723550964,821692763381,-237931027538,62575520737,-25079868593,10962045115,-1838088056,264289938,-55876625,5829268,1005979,-814603,189861,-33756,5791,-619,489,359,413,450,379,484,419,482,430,457,431,466],[-1973901927386,392959320752,-45693441083,8165507594,-1282211822,183770707,-21592562,611536,-241506,103325,138114,-50013,11259,-2085,777,121,394,479,421,459,435,454,464,431,473,432,479,425,501,451,442,466,440,467,442,464,441,465,441]],pk2 256 91 [[1395581287094146901865358233873,-106191473611757121415134535057,-82178154050073180082666944,1645751083631979601311802022,-362063978247318917886308599,58543082097083753203533120,-8310364327874692236363741,1090094818187276663616663,-133461943462205547988431,14821839315586314002250,-1308799013670050451638,60928798629276869334,9345806688646924509,-34046745747445884150,18360569775475674768,4133535073876736280,-3284841017809738209,-97309987382008109,30129662571760984,-7181673992426083,1189315055597624,-170805369830573,21967307474012,-2445553724106,188897216756,9808671285,-8337885277,2143952997,-951728736,489338195,-100666300,-6456302,6640915,-1588636,167261,-14979,3116,476,926],[2002429464537024132444,301947828811219998449,-76392184839167476104,14167726851985516103,-2357218065283318057,92483114027218215,37057969941915032,-9880411672912491,1723192354078535,-259217118534164,36686665420317,-5074595680849,749344301004,-186473851053,38387902892,6687889598,-319232724,-428688660,226858376,-50099503,5069728,1158154,-432058,73316,-11512,2837,165,1039,853,933,963,933,1012,972,1012,967,991,979,990],[-422565693500,413911836255,-42449898708,437291346,1692230424,-1387663985,220517982,-25048824,866791,497294,-73867,9958,252,177,999,398,1020,982,967,1003,974,1010,977,987,996,983,997,982,1003,999,993,993,992,995,995,991,992,990,991]],88517058255911436099,88517058255911436099,19708876252292780694⟩
set_option maxRecDepth 100000 in
def dtB3_0 : List SD := [
⟨pk2 256 91 [[33923035300,-1299049906,56823172,-4329888,483010,-85053,20130,-5441,1558,-462,139,-40,13,-6,2],[-156,3]],139,228,21⟩,
⟨pk2 256 91 [[33923031490,-1007552530,33870767,-2470051,273731,-50525,12377,-3399,980,-292,88,-24,7,-4,1],[-110,-1]],139,228,23⟩,
⟨pk2 256 91 [[33923029507,-647608386,11040564,-896035,114953,-25758,6860,-1938,564,-170,53,-15,4,-2,1],[-71,-3]],139,228,27⟩,
⟨pk2 256 91 [[33923028694,-239184791,-7814124,186900,15229,-10669,3461,-964,290,-175,36,51,-1,-18,1],[-43,-3]],139,228,33⟩,
⟨pk2 256 91 [[29081771825,141665925,-17007752,660165,-29239,-2802,1528,-527,65,36,117,-67,-64,19,17],[-23,-2]],178,228,34⟩,
⟨pk2 256 91 [[24016235693,365669812,-18140457,727028,-37356,-384,720,-264,231,-52,-193,22,139,-8,-39],[-12,-1]],178,228,34⟩,
⟨pk2 256 91 [[19888652638,477191761,-16310825,663008,-33674,32,648,-172,-142,-63,260,38,-169,-13,47],[-9,-1]],178,228,34⟩,
⟨pk2 256 91 [[16346584302,514923967,-13620308,558500,-26812,-115,462,-137,55,-37,36,2,-36,1,12],[-7]],228,228,35⟩]
set_option maxRecDepth 100000 in
def dtB3_1 : List SD := [
⟨pk2 256 91 [[13603350800,518038128,-11197658,457117,-20358,-345,305,-130,418,-72,-461,49,296,-16,-75],[-7]],228,228,35⟩,
⟨pk2 256 91 [[11624976570,512713830,-9336933,371007,-15128,-538,476,-308,-12,228,67,-176,-35,49,8],[-6,-1]],228,228,36⟩,
⟨pk2 256 91 [[10010576098,498978279,-7798769,291363,-10587,-800,572,-144,-253,9,379,-30,-241,11,62],[-6]],293,228,38⟩,
⟨pk2 256 91 [[8165470567,451529845,-6159794,205998,-6230,-914,339,-95,217,-69,-242,42,173,-12,-48],[-5,-1]],293,228,36⟩,
⟨pk2 256 91 [[6886650087,416313760,-5034725,140494,-3002,-974,432,-146,-63,9,125,0,-79,-4,21],[-6]],377,228,37⟩,
⟨pk2 256 91 [[6040960063,395833218,-4281769,87917,-275,-1102,340,-58,132,-77,-140,42,101,-12,-28],[-5]],377,228,37⟩,
⟨pk2 256 91 [[5032924858,354837035,-3455034,39454,2003,-1079,371,-128,-77,33,173,-33,-129,10,38],[-4,-1]],484,228,37⟩,
⟨pk2 256 91 [[4472623803,337229242,-2954811,1886,4014,-1148,297,-79,108,-44,-106,35,73,-12,-19],[-4]],484,228,37⟩]
set_option maxRecDepth 100000 in
def dtB3_2 : List SD := [
⟨pk2 256 91 [[3797351835,304826886,-2371006,-28999,5503,-1160,107,-1,468,-132,-530,91,325,-27,-80],[-4]],621,228,37⟩,
⟨pk2 256 91 [[3412267140,290613927,-1936552,-55891,6806,-1150,483,-120,-432,63,566,-62,-354,21,89],[-4,-1]],621,228,35⟩,
⟨pk2 256 91 [[3076225346,277752275,-1460879,-80977,7996,-1175,296,-81,-11,-6,25,3,-2,-3,-2],[-3]],797,228,37⟩,
⟨pk2 256 91 [[2737581114,261940764,-907651,-103466,8767,-1143,246,-111,50,60,-30,-51,18,15,-4],[-4]],797,228,34⟩,
⟨pk2 256 91 [[2566069236,260350719,-306949,-131250,9717,-1168,243,-77,48,3,-40,-7,31,1,-9],[-3,-1]],797,228,36⟩,
⟨pk2 256 91 [[2424047748,261031275,442243,-160667,10428,-1177,191,-28,188,-66,-238,46,166,-13,-45],[-3]],1024,228,33⟩,
⟨pk2 256 91 [[2341506723,267232939,1376672,-191070,10779,-1138,294,-89,-115,29,189,-28,-127,8,34],[-4]],1315,228,35⟩,
⟨pk2 256 91 [[2321233758,279391444,2534233,-217858,10589,-1109,259,-62,-20,-17,57,9,-37,-3,10],[-3,-1]],1315,228,34⟩]
set_option maxRecDepth 100000 in
def dtB3_3 : List SD := [
⟨pk2 256 91 [[2352127380,295841023,3879859,-232536,9707,-1070,260,-69,-13,-6,52,-1,-38,-1,11],[-4]],1688,228,33⟩,
⟨pk2 256 91 [[2386599230,309623076,5178794,-225457,8371,-1041,245,-76,36,3,-16,-9,10,4,-2],[-4,-1]],1688,228,32⟩,
⟨pk2 256 91 [[2510642758,331279556,6429076,-208463,7549,-1080,277,-73,-14,-9,58,1,-41,-1,12],[-4,-1]],2168,228,28⟩,
⟨pk2 256 91 [[2711328416,359356850,7512088,-189287,7552,-1164,374,-109,-226,26,358,-16,-250,1,69],[-5]],2784,228,25⟩,
⟨pk2 256 91 [[2920290578,385103583,8163947,-174853,8247,-1290,200,-65,332,-28,-441,6,317,1,-89],[-5,-1]],3574,228,21⟩,
⟨pk2 256 91 [[3182203756,414946810,8497185,-177015,9433,-1413,343,-91,4,-12,32,1,-20,0,6],[-5,-1]],5893,228,15⟩,
⟨pk2 256 91 [[3588532664,459918448,8682138,-202785,11181,-1610,425,-69,-91,-73,148,54,-84,-18,19],[-6,-1]],7566,228,11⟩,
⟨pk2 256 91 [[3973201509,-145188495,21913651,-3119907,469879,-73356,11613,-1832,281,-39,4],[2]],12475,228,7⟩]
set_option maxRecDepth 100000 in
def dtB3_4 : List SD := [
⟨pk2 256 91 [[4585230184,-167553211,25289212,-3600495,542259,-84654,13403,-2113,325,-46,5,-1],[3,-1]],20568,228,4⟩,
⟨pk2 256 91 [[5095081325,-186184161,28101227,-4000850,602555,-94068,14892,-2349,361,-51,6],[2]],20568,228,3⟩,
⟨pk2 256 91 [[5896092194,-215454653,32519093,-4629833,697284,-108856,17235,-2718,417,-59,6,-1,0,1],[3,-1]],20568,228,3⟩,
⟨pk2 256 91 [[6855245131,-250503962,37809170,-5382996,810716,-126565,20037,-3159,486,-69,7,0,0,0,-1],[4,-1]],20568,228,3⟩,
⟨pk2 256 91 [[7722049993,-282178695,42589915,-6063644,913226,-142568,22571,-3560,547,-77,8,-1],[4,-1]],20568,228,3⟩,
⟨pk2 256 91 [[9007602935,-329155295,49680206,-7073108,1065258,-166302,26329,-4152,638,-91,9,-1,1,1],[5,-1]],20568,228,3⟩,
⟨pk2 256 91 [[10818181775,-395317360,59666208,-8494843,1279381,-199730,31621,-4986,766,-108,12,-1],[6,-2,1]],20568,228,4⟩,
⟨pk2 256 91 [[12355054058,-451477656,68142617,-9701652,1461134,-228105,36114,-5695,875,-124,13,-1,0,1,-1],[6,-1]],20568,228,4⟩]
set_option maxRecDepth 100000 in
def dtB3_5 : List SD := [
⟨pk2 256 91 [[14106067856,-515463099,77800094,-11076615,1668213,-260432,41231,-6502,999,-141,15,-2,0,1],[8,-2]],20568,228,4⟩,
⟨pk2 256 91 [[16429136303,-600352529,90612663,-12900775,1942945,-303322,48022,-7573,1164,-165,17,-1,1,1,-1],[8,-2]],20568,228,4⟩,
⟨pk2 256 91 [[19294525062,-705059396,106416323,-15150786,2281811,-356225,56397,-8894,1366,-193,20,-2,0,1],[11,-3,1]],20568,228,4⟩,
⟨pk2 256 91 [[23000621601,-840487357,126856795,-18060952,2720101,-424647,67230,-10601,1629,-231,25,-2,1,1,-1],[12,-3,0,-1]],20568,228,3⟩,
⟨pk2 256 91 [[27974499113,-1022242495,154289537,-21966628,3308324,-516478,81768,-12895,1982,-280,28,-3,1,1,-1],[15,-3,1]],20568,228,3⟩,
⟨pk2 256 91 [[33923028595,-1239613308,187097841,-26637637,4011808,-626302,99156,-15636,2402,-340,37,-3,0,2],[18,-5]],20568,228,2⟩,
⟨pk2 256 91 [[33923028594,-1239613309,187097842,-26637636,4011809,-626303,99156,-15637,2402,-341,37,-3,0,2,-1],[18,-4,1]],20568,228,1⟩,
⟨pk2 256 91 [[33923028595,-1239613308,187097841,-26637637,4011808,-626302,99156,-15636,2403,-340,34,-3,2,1,-1],[18,-5]],20568,228,1⟩]
set_option maxRecDepth 100000 in
def dtB3_6 : List SD := [
⟨pk2 256 91 [[33923028595,-1239613309,187097842,-26637637,4011809,-626302,99155,-15637,2403,-339,36,-4,0,2,-1],[18,-4,1]],20568,228,1⟩,
⟨pk2 256 91 [[33923028594,-1239613308,187097841,-26637636,4011809,-626302,99156,-15636,2403,-340,35,-3,2,2,-1],[17,-4,1]],20568,228,1⟩,
⟨pk2 256 91 [[33923028595,-1239613309,187097841,-26637637,4011808,-626303,99155,-15636,2403,-340,35,-4,2,2,-1],[18,-5]],12475,293,1⟩,
⟨pk2 256 91 [[33923028594,-1239613308,187097842,-26637636,4011809,-626302,99157,-15637,2402,-340,38,-3,-1,1,-1],[18,-4,1,-1]],12475,293,1⟩,
⟨pk2 256 91 [[33923028595,-1239613308,187097841,-26637637,4011809,-626302,99155,-15636,2403,-341,33,-3,2,2,-1],[18,-5,1]],9715,293,1⟩,
⟨pk2 256 91 [[33923028594,-1239613309,187097841,-26637637,4011808,-626302,99156,-15636,2402,-339,38,-4,-1,2,-1],[18,-4]],9715,293,1⟩,
⟨pk2 256 91 [[33923028595,-1239613308,187097842,-26637636,4011809,-626302,99156,-15637,2402,-340,36,-3,1,2,-1],[18,-4,1]],7566,377,1⟩,
⟨pk2 256 91 [[33923028595,-1239613309,187097841,-26637637,4011808,-626303,99155,-15636,2403,-340,35,-3,1,1,-1],[18,-5]],5893,293,2⟩]
set_option maxRecDepth 100000 in
def dtB3_7 : List SD := [
⟨pk2 256 91 [[33923028594,-1239613308,187097841,-26637637,4011809,-626302,99156,-15637,2403,-340,36,-4,1,2,-1],[18,-4,1]],4589,228,3⟩,
⟨pk2 256 91 [[33923028595,-1239613309,187097842,-26637636,4011809,-626302,99156,-15636,2402,-341,36,-2,0,2],[18,-5,1]],4589,228,4⟩,
⟨pk2 256 91 [[33923028594,-1239613308,187097841,-26637637,4011808,-626302,99156,-15636,2404,-340,35,-3,2,1,-2],[18,-4]],3574,293,4⟩,
⟨pk2 256 91 [[33923028595,-1239613308,187097841,-26637636,4011809,-626303,99155,-15637,2403,-339,35,-4,1,2],[18,-4,1,-1]],2784,228,6⟩,
⟨pk2 256 91 [[33923028595,-1239613309,187097842,-26637637,4011809,-626302,99156,-15636,2401,-341,37,-3,0,2,-1],[18,-5,0,0,1]],2784,228,6⟩,
⟨pk2 256 91 [[33923028594,-1239613308,187097841,-26637637,4011808,-626302,99156,-15636,2403,-340,36,-3,1,2,-1],[18,-4,1]],2168,228,7⟩,
⟨pk2 256 91 [[33923028595,-1239613309,187097841,-26637636,4011809,-626302,99155,-15637,2405,-339,32,-4,3,2,-2],[18,-5,1]],2168,228,8⟩,
⟨pk2 256 91 [[33923028594,-1239613308,187097842,-26637637,4011809,-626302,99156,-15637,2402,-339,37,-4,0,2],[18,-4]],1688,228,8⟩]
set_option maxRecDepth 100000 in
def dtB3_8 : List SD := [
⟨pk2 256 91 [[33923028595,-1239613309,187097841,-26637637,4011808,-626302,99156,-15636,2402,-341,36,-3,0,1,-1],[18,-5,1]],1688,228,9⟩,
⟨pk2 256 91 [[33923028595,-1239613308,187097841,-26637636,4011809,-626303,99156,-15637,2401,-339,37,-3,0,2,-1],[18,-4]],1315,228,9⟩,
⟨pk2 256 91 [[33923028594,-1239613308,187097842,-26637637,4011808,-626302,99155,-15636,2404,-341,35,-3,2,2,-1],[18,-4,1]],1315,228,10⟩,
⟨pk2 256 91 [[33923028595,-1239613309,187097841,-26637636,4011809,-626302,99156,-15636,2403,-341,36,-3,0,1,-1],[18,-5,1,-1]],1024,228,12⟩,
⟨pk2 256 91 [[33923028594,-1239613308,187097841,-26637637,4011809,-626303,99156,-15636,2402,-339,35,-4,1,2,-1],[18,-4]],1024,228,11⟩,
⟨pk2 256 91 [[33923028595,-1239613309,187097842,-26637637,4011808,-626302,99156,-15637,2402,-339,37,-4,1,2,-1],[18,-5,1]],1024,228,13⟩,
⟨pk2 256 91 [[33923028595,-1239613308,187097841,-26637636,4011809,-626302,99155,-15636,2403,-342,36,-1,0,1],[18,-4]],1024,228,14⟩,
⟨pk2 256 91 [[33923028594,-1239613309,187097841,-26637637,4011809,-626302,99156,-15636,2403,-340,35,-4,1,2,-1],[18,-4,1]],1024,228,16⟩]
set_option maxRecDepth 100000 in
def dtB3_9 : List SD := [
⟨pk2 256 91 [[33923028595,-1239613308,187097842,-26637637,4011808,-626302,99156,-15637,2402,-339,36,-4,0,2,-1],[18,-5,1]],1024,228,17⟩,
⟨pk2 256 91 [[33923028594,-1239613309,187097841,-26637636,4011809,-626302,99155,-15637,2404,-340,34,-3,2,2,-1],[18,-4]],1024,228,19⟩,
⟨pk2 256 91 [[33923028595,-1239613308,187097841,-26637637,4011809,-626303,99156,-15636,2402,-340,37,-4,1,2,-1],[18,-5,1]],1024,228,21⟩,
⟨pk2 256 91 [[33923004137,-1239612880,187097163,-26637492,4011774,-626294,99154,-15635,2401,-341,39,-1,-3,1],[18,-4,0,-1]],1024,228,22⟩]
end Chem

namespace Chem
set_option maxRecDepth 100000 in
def gA0 : Crv := ⟨931975672085511814318158512128,16,[1401572602336645106155424579584,88426435290928072525391227810,-3246081735435022300968486161,-516922636794879988739134929,-77993705028600365134153187,-12881562242812417236025954,-2287361177174149673173281,-422870358838468890775598,-80845515182593532102972,-15845457381029031191720,-3127668229755346714969,-608341379008295580248,-169959671652892014092,-48189311291146726767,20336258912226527567,4238405016411595421,-7280456087606564721]⟩
set_option maxRecDepth 100000 in
def bA0 : Bx := ⟨884858485235904214688153468928,32790333642063712471694180352,12676506002282294280192⟩
set_option maxRecDepth 100000 in
def gA1 : Crv := ⟨218544661607536050721804779520,68,[417676172145105338271547785216,7421896268673486745189716768,288616348653235236381715821,-88148556322583502327824104,22812325169694692296627986,-6092149385373077093374316,1702035347690346912097663,-493965421096049511267356,147688116568537575120853,-45147765572893917143449,14091732791791794302396,-4553990064502325204809,1440660994603425035551,-379307257370527915673,138118466449853861595,-88383970113111711011,25209918537156958815]⟩
set_option maxRecDepth 100000 in
def bA1 : Bx := ⟨218544661607536050721804779520,18737493486503422933667414016,12676506002282294280192⟩
set_option maxRecDepth 100000 in
def bB0 : Bx := ⟨1002171042746206115433648488448,9712149832129932490816094208,12676506002282294280192⟩
set_option maxRecDepth 100000 in
def gB1 : Crv := ⟨311672259160242427756898418688,128,[457146803475891185781506572288,4230671204699277094467907565,-6238117377618180773549108,-382739290094531664677648,31005650786584046523585,-1886471822022258767430,108957810323654969760,-9678492050445212492,-2580494719574256077,9506680913886676411,6392111649754208895,-13970142113053200630,-7581033624450926001,10390243678985671008,4704374882982301491,-3073620236873667726,-1200511110853934628]⟩
set_option maxRecDepth 100000 in
def bB1 : Bx := ⟨311672259160242427756898418688,9938239791383613382997311488,12676506002282294280192⟩
set_option maxRecDepth 100000 in
def gB2 : Crv := ⟨544730456796235737375484936192,43,[927069414926401668717375127552,37769189749789913781141422913,-56923722571541162816915283,-2600510364525445070618165,-154777949796490007411297,-184624891799741392986,-244856324517815069274,6508792477844580276,-6706220969175893579,8729743535030924403,11957225217605780161,-14179139902988672763,-14449166066760358097,11206753183916246341,9234943574141873834,-3438321211994966973,-2421211012561607887]⟩
set_option maxRecDepth 100000 in
def bB2 : Bx := ⟨544730456796235737375484936192,29594993653435974998982393856,12676506002282294280192⟩
set_option maxRecDepth 100000 in
def gB3 : Crv := ⟨220781330218834578420944338944,67,[503733784464684107703710121984,26397134741134627755367084716,-449669812542233160933639228,96472015817994358313930483,-21850167374683096798767471,5453114087301872894414256,-1468347467789851208121549,413927435215097335616034,-120346563907464141156712,35803518855155153312633,-10831594896171154329056,3364810155679061502022,-1082058941258856630489,302460279807716642560,-73057104979660902626,49501004308772058041,-22497391312513602376]⟩
set_option maxRecDepth 100000 in
def bB3 : Bx := ⟨220781330218834578420944338944,18847682994310922977467695104,12676506002282294280192⟩
end Chem

namespace Chem
set_option maxRecDepth 100000 in
def runA0_0 : runs cfgA0 dtA0_0 stA0_0 stA0_1 = true := by decide +kernel
end Chem

namespace Chem
set_option maxRecDepth 100000 in
def runA0_1 : runs cfgA0 dtA0_1 stA0_1 stA0_2 = true := by decide +kernel
end Chem

namespace Chem
set_option maxRecDepth 100000 in
def runA0_2 : runs cfgA0 dtA0_2 stA0_2 stA0_3 = true := by decide +kernel
end Chem

namespace Chem
set_option maxRecDepth 100000 in
def runA0_3 : runs cfgA0 dtA0_3 stA0_3 stA0_4 = true := by decide +kernel
end Chem

namespace Chem
set_option maxRecDepth 100000 in
def runA1_0 : runs cfgA1 dtA1_0 stA1_0 stA1_1 = true := by decide +kernel
end Chem

namespace Chem
set_option maxRecDepth 100000 in
def runA1_1 : runs cfgA1 dtA1_1 stA1_1 stA1_2 = true := by decide +kernel
end Chem

namespace Chem
set_option maxRecDepth 100000 in
def runA1_2 : runs cfgA1 dtA1_2 stA1_2 stA1_3 = true := by decide +kernel
end Chem

namespace Chem
set_option maxRecDepth 100000 in
def runA1_3 : runs cfgA1 dtA1_3 stA1_3 stA1_4 = true := by decide +kernel
end Chem

namespace Chem
set_option maxRecDepth 100000 in
def runA1_4 : runs cfgA1 dtA1_4 stA1_4 stA1_5 = true := by decide +kernel
end Chem

namespace Chem
set_option maxRecDepth 100000 in
def runA1_5 : runs cfgA1 dtA1_5 stA1_5 stA1_6 = true := by decide +kernel
end Chem

namespace Chem
set_option maxRecDepth 100000 in
def runA1_6 : runs cfgA1 dtA1_6 stA1_6 stA1_7 = true := by decide +kernel
end Chem

namespace Chem
set_option maxRecDepth 100000 in
def runA1_7 : runs cfgA1 dtA1_7 stA1_7 stA1_8 = true := by decide +kernel
end Chem

namespace Chem
set_option maxRecDepth 100000 in
def runA1_8 : runs cfgA1 dtA1_8 stA1_8 stA1_9 = true := by decide +kernel
end Chem

namespace Chem
set_option maxRecDepth 100000 in
def runA1_9 : runs cfgA1 dtA1_9 stA1_9 stA1_10 = true := by decide +kernel
end Chem

namespace Chem
set_option maxRecDepth 100000 in
def runB0_0 : runs cfgB0 dtB0_0 stB0_0 stB0_1 = true := by decide +kernel
end Chem

namespace Chem
set_option maxRecDepth 100000 in
def runB0_1 : runs cfgB0 dtB0_1 stB0_1 stB0_2 = true := by decide +kernel
end Chem

namespace Chem
set_option maxRecDepth 100000 in
def runB0_2 : runs cfgB0 dtB0_2 stB0_2 stB0_3 = true := by decide +kernel
end Chem

namespace Chem
set_option maxRecDepth 100000 in
def runB1_0 : runs cfgB1 dtB1_0 stB1_0 stB1_1 = true := by decide +kernel
end Chem

namespace Chem
set_option maxRecDepth 100000 in
def runB1_1 : runs cfgB1 dtB1_1 stB1_1 stB1_2 = true := by decide +kernel
end Chem

namespace Chem
set_option maxRecDepth 100000 in
def runB1_2 : runs cfgB1 dtB1_2 stB1_2 stB1_3 = true := by decide +kernel
end Chem

namespace Chem
set_option maxRecDepth 100000 in
def runB1_3 : runs cfgB1 dtB1_3 stB1_3 stB1_4 = true := by decide +kernel
end Chem

namespace Chem
set_option maxRecDepth 100000 in
def runB1_4 : runs cfgB1 dtB1_4 stB1_4 stB1_5 = true := by decide +kernel
end Chem

namespace Chem
set_option maxRecDepth 100000 in
def runB1_5 : runs cfgB1 dtB1_5 stB1_5 stB1_6 = true := by decide +kernel
end Chem

namespace Chem
set_option maxRecDepth 100000 in
def runB1_6 : runs cfgB1 dtB1_6 stB1_6 stB1_7 = true := by decide +kernel
end Chem

namespace Chem
set_option maxRecDepth 100000 in
def runB1_7 : runs cfgB1 dtB1_7 stB1_7 stB1_8 = true := by decide +kernel
end Chem

namespace Chem
set_option maxRecDepth 100000 in
def runB2_0 : runs cfgB2 dtB2_0 stB2_0 stB2_1 = true := by decide +kernel
end Chem

namespace Chem
set_option maxRecDepth 100000 in
def runB2_1 : runs cfgB2 dtB2_1 stB2_1 stB2_2 = true := by decide +kernel
end Chem

namespace Chem
set_option maxRecDepth 100000 in
def runB2_2 : runs cfgB2 dtB2_2 stB2_2 stB2_3 = true := by decide +kernel
end Chem

namespace Chem
set_option maxRecDepth 100000 in
def runB2_3 : runs cfgB2 dtB2_3 stB2_3 stB2_4 = true := by decide +kernel
end Chem

namespace Chem
set_option maxRecDepth 100000 in
def runB2_4 : runs cfgB2 dtB2_4 stB2_4 stB2_5 = true := by decide +kernel
end Chem

namespace Chem
set_option maxRecDepth 100000 in
def runB2_5 : runs cfgB2 dtB2_5 stB2_5 stB2_6 = true := by decide +kernel
end Chem

namespace Chem
set_option maxRecDepth 100000 in
def runB2_6 : runs cfgB2 dtB2_6 stB2_6 stB2_7 = true := by decide +kernel
end Chem

namespace Chem
set_option maxRecDepth 100000 in
def runB3_0 : runs cfgB3 dtB3_0 stB3_0 stB3_1 = true := by decide +kernel
end Chem

namespace Chem
set_option maxRecDepth 100000 in
def runB3_1 : runs cfgB3 dtB3_1 stB3_1 stB3_2 = true := by decide +kernel
end Chem

namespace Chem
set_option maxRecDepth 100000 in
def runB3_2 : runs cfgB3 dtB3_2 stB3_2 stB3_3 = true := by decide +kernel
end Chem

namespace Chem
set_option maxRecDepth 100000 in
def runB3_3 : runs cfgB3 dtB3_3 stB3_3 stB3_4 = true := by decide +kernel
end Chem

namespace Chem
set_option maxRecDepth 100000 in
def runB3_4 : runs cfgB3 dtB3_4 stB3_4 stB3_5 = true := by decide +kernel
end Chem

namespace Chem
set_option maxRecDepth 100000 in
def runB3_5 : runs cfgB3 dtB3_5 stB3_5 stB3_6 = true := by decide +kernel
end Chem

namespace Chem
set_option maxRecDepth 100000 in
def runB3_6 : runs cfgB3 dtB3_6 stB3_6 stB3_7 = true := by decide +kernel
end Chem

namespace Chem
set_option maxRecDepth 100000 in
def runB3_7 : runs cfgB3 dtB3_7 stB3_7 stB3_8 = true := by decide +kernel
end Chem

namespace Chem
set_option maxRecDepth 100000 in
def runB3_8 : runs cfgB3 dtB3_8 stB3_8 stB3_9 = true := by decide +kernel
end Chem

namespace Chem
set_option maxRecDepth 100000 in
def runB3_9 : runs cfgB3 dtB3_9 stB3_9 stB3_10 = true := by decide +kernel
end Chem

namespace Chem
set_option maxRecDepth 100000 in
theorem kA0 : cfgOk cfgA0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem iA0 : iniOk cfgA0 bA0 stA0_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem goA0 : Goes cfgA0 stA0_0 stA0_4 :=
  ((((goes_of_runs kA0 (by simp [dtA0_0]) runA0_0).trans
    (goes_of_runs kA0 (by simp [dtA0_1]) runA0_1)).trans
    (goes_of_runs kA0 (by simp [dtA0_2]) runA0_2)).trans
    (goes_of_runs kA0 (by simp [dtA0_3]) runA0_3))
set_option maxRecDepth 100000 in
theorem okA0 : RunOk cfgA0 bA0 stA0_0 stA0_4 := ⟨kA0, iA0, by decide +kernel, goA0⟩
set_option maxRecDepth 100000 in
theorem kA1 : cfgOk cfgA1 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem iA1 : iniOk cfgA1 bA1 stA1_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem goA1 : Goes cfgA1 stA1_0 stA1_10 :=
  ((((((((((goes_of_runs kA1 (by simp [dtA1_0]) runA1_0).trans
    (goes_of_runs kA1 (by simp [dtA1_1]) runA1_1)).trans
    (goes_of_runs kA1 (by simp [dtA1_2]) runA1_2)).trans
    (goes_of_runs kA1 (by simp [dtA1_3]) runA1_3)).trans
    (goes_of_runs kA1 (by simp [dtA1_4]) runA1_4)).trans
    (goes_of_runs kA1 (by simp [dtA1_5]) runA1_5)).trans
    (goes_of_runs kA1 (by simp [dtA1_6]) runA1_6)).trans
    (goes_of_runs kA1 (by simp [dtA1_7]) runA1_7)).trans
    (goes_of_runs kA1 (by simp [dtA1_8]) runA1_8)).trans
    (goes_of_runs kA1 (by simp [dtA1_9]) runA1_9))
set_option maxRecDepth 100000 in
theorem okA1 : RunOk cfgA1 bA1 stA1_0 stA1_10 := ⟨kA1, iA1, by decide +kernel, goA1⟩
set_option maxRecDepth 100000 in
theorem kB0 : cfgOk cfgB0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem iB0 : iniOk cfgB0 bB0 stB0_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem goB0 : Goes cfgB0 stB0_0 stB0_3 :=
  (((goes_of_runs kB0 (by simp [dtB0_0]) runB0_0).trans
    (goes_of_runs kB0 (by simp [dtB0_1]) runB0_1)).trans
    (goes_of_runs kB0 (by simp [dtB0_2]) runB0_2))
set_option maxRecDepth 100000 in
theorem okB0 : RunOk cfgB0 bB0 stB0_0 stB0_3 := ⟨kB0, iB0, by decide +kernel, goB0⟩
set_option maxRecDepth 100000 in
theorem kB1 : cfgOk cfgB1 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem iB1 : iniOk cfgB1 bB1 stB1_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem goB1 : Goes cfgB1 stB1_0 stB1_8 :=
  ((((((((goes_of_runs kB1 (by simp [dtB1_0]) runB1_0).trans
    (goes_of_runs kB1 (by simp [dtB1_1]) runB1_1)).trans
    (goes_of_runs kB1 (by simp [dtB1_2]) runB1_2)).trans
    (goes_of_runs kB1 (by simp [dtB1_3]) runB1_3)).trans
    (goes_of_runs kB1 (by simp [dtB1_4]) runB1_4)).trans
    (goes_of_runs kB1 (by simp [dtB1_5]) runB1_5)).trans
    (goes_of_runs kB1 (by simp [dtB1_6]) runB1_6)).trans
    (goes_of_runs kB1 (by simp [dtB1_7]) runB1_7))
set_option maxRecDepth 100000 in
theorem okB1 : RunOk cfgB1 bB1 stB1_0 stB1_8 := ⟨kB1, iB1, by decide +kernel, goB1⟩
set_option maxRecDepth 100000 in
theorem kB2 : cfgOk cfgB2 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem iB2 : iniOk cfgB2 bB2 stB2_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem goB2 : Goes cfgB2 stB2_0 stB2_7 :=
  (((((((goes_of_runs kB2 (by simp [dtB2_0]) runB2_0).trans
    (goes_of_runs kB2 (by simp [dtB2_1]) runB2_1)).trans
    (goes_of_runs kB2 (by simp [dtB2_2]) runB2_2)).trans
    (goes_of_runs kB2 (by simp [dtB2_3]) runB2_3)).trans
    (goes_of_runs kB2 (by simp [dtB2_4]) runB2_4)).trans
    (goes_of_runs kB2 (by simp [dtB2_5]) runB2_5)).trans
    (goes_of_runs kB2 (by simp [dtB2_6]) runB2_6))
set_option maxRecDepth 100000 in
theorem okB2 : RunOk cfgB2 bB2 stB2_0 stB2_7 := ⟨kB2, iB2, by decide +kernel, goB2⟩
set_option maxRecDepth 100000 in
theorem kB3 : cfgOk cfgB3 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem iB3 : iniOk cfgB3 bB3 stB3_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem goB3 : Goes cfgB3 stB3_0 stB3_10 :=
  ((((((((((goes_of_runs kB3 (by simp [dtB3_0]) runB3_0).trans
    (goes_of_runs kB3 (by simp [dtB3_1]) runB3_1)).trans
    (goes_of_runs kB3 (by simp [dtB3_2]) runB3_2)).trans
    (goes_of_runs kB3 (by simp [dtB3_3]) runB3_3)).trans
    (goes_of_runs kB3 (by simp [dtB3_4]) runB3_4)).trans
    (goes_of_runs kB3 (by simp [dtB3_5]) runB3_5)).trans
    (goes_of_runs kB3 (by simp [dtB3_6]) runB3_6)).trans
    (goes_of_runs kB3 (by simp [dtB3_7]) runB3_7)).trans
    (goes_of_runs kB3 (by simp [dtB3_8]) runB3_8)).trans
    (goes_of_runs kB3 (by simp [dtB3_9]) runB3_9))
set_option maxRecDepth 100000 in
theorem okB3 : RunOk cfgB3 bB3 stB3_0 stB3_10 := ⟨kB3, iB3, by decide +kernel, goB3⟩
set_option maxRecDepth 100000 in
theorem ar1 : ArOk cfgA0 stA0_4 cfgA1 bA1 stA1_0 gA1 (2 ^ 40) := ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
theorem ar2 : ArOk cfgA1 stA1_10 cfgA0 bA0 stA0_0 gA0 (2 ^ 40) := ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
theorem ar3 : ArOk cfgA1 stA1_10 cfgB0 bB0 stB0_0 gA0 (2 ^ 40) := ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
theorem ar4 : ArOk cfgB0 stB0_3 cfgB1 bB1 stB1_0 gB1 (2 ^ 40) := ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
theorem ar5 : ArOk cfgB1 stB1_8 cfgB2 bB2 stB2_0 gB2 (2 ^ 40) := ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
theorem ar6 : ArOk cfgB2 stB2_7 cfgB3 bB3 stB3_0 gB3 (2 ^ 40) := ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
theorem ar7 : ArOk cfgB3 stB3_10 cfgA0 bA0 stA0_0 gA0 (2 ^ 40) := ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
theorem ar8 : ArOk cfgB3 stB3_10 cfgB0 bB0 stB0_0 gA0 (2 ^ 40) := ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩
end Chem

theorem OMA.disproof : ¬ (type_of% @OMA.S_chem_chaos_fewest_reactions.main) :=
  Chem.from_data Chem.okA0 Chem.okA1 Chem.okB0 Chem.okB1 Chem.okB2 Chem.okB3 Chem.ar1 Chem.ar2 Chem.ar3
    Chem.ar4 Chem.ar5 Chem.ar6 Chem.ar7 Chem.ar8 rfl (by decide +kernel)
