import OMAStatements.S_chem_chaos_no_positive_nonlinear_term

/-!
Problem: Can a chemical system be chaotic when every nonlinear term is negative?
Upstream: statements/chem-chaos-no-positive-nonlinear-term.lean (declaration OMA.S_chem_chaos_no_positive_nonlinear_term.main)
Credit: @agi2029

DISPROOF. The conjectured answer is no; the answer is yes. The system

  x' = (-1254 x + 1413 y - 102 x z) / 1000
  y' = (1183 + 1365 x + 27200 y + 145 z - 29083 x y - 616 y z) / 1000
  z' = (42055 z - 42194 y z) / 1000

is a quadratic chemical system, all its quadratic terms are negative, and it is chaotic in the sense of the
problem: its flow has a compact invariant set in the nonnegative octant on which the time-one map has
positive entropy.

Outline.
1. (`Sym`, `Link`) On the section `x = 1` take four thin boxes with return maps `A → {A, B}` and
   `B → D → E → {A, B}`, each stretching a box across its targets. Then every sequence of the two blocks
   `A` and `B D E` is realised by a complete orbit, orbits with different sequences separate, and
   `coverEntropy` of the time-one map is positive.
2. (`Flow`, `GFld`) The field is cut off outside `[0,8]³` to get a global flow.
3. (`Pack`, `Rp`) Polynomials in three variables with bounded degree and small integer coefficients are
   packed into one integer; masks certify the digits and the sum of their absolute values.
4. (`GStepR`, `GEng`, `GStepS`, `GRunS`) One time step: a Taylor polynomial in time and in the two box
   coordinates, with a residual bound and a growing error box which the orbit cannot leave. This works for
   every quadratic chemical system in three variables with rational coefficients.
5. (`GEndD`, `GCross`, `GEndS`, `GBxs`) End checks of a run: exact arrival on the section, position in the
   strip around the target box, stretching across it.
6. (`GPoly`) The field as a system of polynomials.
7. Data for the four runs (129 time steps), checked by kernel computation (`decide +kernel`).

Scope. This settles the question as stated, with one explicit system. The system has 11 terms, four of them
quadratic; no attempt is made to find the smallest one.

Credit. The question is from T. Plesa and J. C. Sprott, arXiv:2601.02787. The Lean statement is by
@nlhoahiep. Numerical evidence for chaos in systems of this form was posted on the problem's board by
@Harry-Jing and rechecked by @mrcoven94 before this proof; the system used here was found by a search
which started from that example.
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

/-- integer coefficients of one quadratic equation -/
structure Row where
  c0 : ℤ
  cx : ℤ
  cy : ℤ
  cz : ℤ
  cxx : ℤ
  cxy : ℤ
  cxz : ℤ
  cyy : ℤ
  cyz : ℤ
  czz : ℤ

def Row.sz (r : Row) : ℕ := r.c0.natAbs + r.cx.natAbs + r.cy.natAbs + r.cz.natAbs + r.cxx.natAbs +
  r.cxy.natAbs + r.cxz.natAbs + r.cyy.natAbs + r.cyz.natAbs + r.czz.natAbs

/-- value of the equation -/
noncomputable def Row.ev (r : Row) (x y z : ℝ) : ℝ := r.c0 + r.cx * x + r.cy * y + r.cz * z +
  r.cxx * (x * x) + r.cxy * (x * y) + r.cxz * (x * z) + r.cyy * (y * y) + r.cyz * (y * z) + r.czz * (z * z)

/-- a quadratic field with common denominator `d` -/
structure Fd where
  d : ℕ
  f0 : Row
  f1 : Row
  f2 : Row

def Fd.row (F : Fd) : Fin 3 → Row := ![F.f0, F.f1, F.f2]

/-- size bounds and the chemical sign condition -/
def Fd.ok (F : Fd) : Bool :=
  decide (0 < F.d) && decide (F.f0.sz ≤ 90 * F.d) && decide (F.f1.sz ≤ 90 * F.d) && decide (F.f2.sz ≤ 90 * F.d) &&
  (decide (0 ≤ F.f0.c0) && decide (0 ≤ F.f0.cy) && decide (0 ≤ F.f0.cz) && decide (0 ≤ F.f0.cyy) &&
    decide (0 ≤ F.f0.cyz) && decide (0 ≤ F.f0.czz)) &&
  (decide (0 ≤ F.f1.c0) && decide (0 ≤ F.f1.cx) && decide (0 ≤ F.f1.cz) && decide (0 ≤ F.f1.cxx) &&
    decide (0 ≤ F.f1.cxz) && decide (0 ≤ F.f1.czz)) &&
  (decide (0 ≤ F.f2.c0) && decide (0 ≤ F.f2.cx) && decide (0 ≤ F.f2.cy) && decide (0 ≤ F.f2.cxx) &&
    decide (0 ≤ F.f2.cxy) && decide (0 ≤ F.f2.cyy))

/-- the polynomial field -/
noncomputable def pf (F : Fd) (v : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => (F.row i).ev (v 0) (v 1) (v 2) / F.d

noncomputable def cl (x : ℝ) : ℝ := max 0 (min 8 x)

lemma cl_nonneg (x : ℝ) : 0 ≤ cl x := le_max_left _ _
lemma cl_le (x : ℝ) : cl x ≤ 8 := max_le (by norm_num) (min_le_left _ _)
lemma cl_eq {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 8) : cl x = x := by
  rw [cl, min_eq_right h1, max_eq_right h0]
lemma cl_zero {x : ℝ} (h0 : x ≤ 0) : cl x = 0 := by
  rw [cl, min_eq_right (by linarith), max_eq_left h0]
lemma cl_lip (x y : ℝ) : |cl x - cl y| ≤ |x - y| := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  simp only [sub_self, abs_zero]
  refine max_le (abs_nonneg _) ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  simp

/-- the cut-off field -/
noncomputable def cfld (F : Fd) (v : Fin 3 → ℝ) : Fin 3 → ℝ := pf F fun i => cl (v i)

lemma cast_sz (r : Row) : (r.sz : ℝ) = |(r.c0 : ℝ)| + |(r.cx : ℝ)| + |(r.cy : ℝ)| + |(r.cz : ℝ)| +
    |(r.cxx : ℝ)| + |(r.cxy : ℝ)| + |(r.cxz : ℝ)| + |(r.cyy : ℝ)| + |(r.cyz : ℝ)| + |(r.czz : ℝ)| := by
  have h : ∀ n : ℤ, ((n.natAbs : ℕ) : ℝ) = |(n : ℝ)| := fun n => by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
  unfold Row.sz
  push_cast
  simp only [h]

lemma tm_le {c t B : ℝ} (h : |t| ≤ B) : -(|c| * B) ≤ c * t ∧ c * t ≤ |c| * B := by
  rw [← abs_le, abs_mul]; gcongr

lemma row_bdd (r : Row) {x y z : ℝ} (hx : 0 ≤ x ∧ x ≤ 8) (hy : 0 ≤ y ∧ y ≤ 8) (hz : 0 ≤ z ∧ z ≤ 8) :
    |r.ev x y z| ≤ r.sz * 64 := by
  have p : ∀ {a b : ℝ}, 0 ≤ a ∧ a ≤ 8 → 0 ≤ b ∧ b ≤ 8 → |a * b| ≤ 64 := by
    rintro a b ⟨a0, a1⟩ ⟨b0, b1⟩
    rw [abs_mul, abs_of_nonneg a0, abs_of_nonneg b0]
    calc a * b ≤ 8 * 8 := by gcongr
      _ = 64 := by norm_num
  have q : ∀ {a : ℝ}, 0 ≤ a ∧ a ≤ 8 → |a| ≤ 64 := fun h => abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩
  have t0 := tm_le (c := r.c0) (t := 1) (B := 64) (by norm_num)
  have t1 := tm_le (c := r.cx) (q hx)
  have t2 := tm_le (c := r.cy) (q hy)
  have t3 := tm_le (c := r.cz) (q hz)
  have t4 := tm_le (c := r.cxx) (p hx hx)
  have t5 := tm_le (c := r.cxy) (p hx hy)
  have t6 := tm_le (c := r.cxz) (p hx hz)
  have t7 := tm_le (c := r.cyy) (p hy hy)
  have t8 := tm_le (c := r.cyz) (p hy hz)
  have t9 := tm_le (c := r.czz) (p hz hz)
  rw [cast_sz, Row.ev, abs_le]
  constructor <;> linarith [t0.1, t0.2, t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2, t6.1, t6.2,
    t7.1, t7.2, t8.1, t8.2, t9.1, t9.2]

lemma row_lip (r : Row) {x y z x' y' z' D : ℝ} (hx : 0 ≤ x ∧ x ≤ 8) (hy : 0 ≤ y ∧ y ≤ 8) (hz : 0 ≤ z ∧ z ≤ 8)
    (hx' : 0 ≤ x' ∧ x' ≤ 8) (hy' : 0 ≤ y' ∧ y' ≤ 8) (hz' : 0 ≤ z' ∧ z' ≤ 8)
    (dx : |x - x'| ≤ D) (dy : |y - y'| ≤ D) (dz : |z - z'| ≤ D) :
    |r.ev x y z - r.ev x' y' z'| ≤ r.sz * (16 * D) := by
  have hD : 0 ≤ D := (abs_nonneg _).trans dx
  have p : ∀ {a b a' b' : ℝ}, 0 ≤ a ∧ a ≤ 8 → 0 ≤ b' ∧ b' ≤ 8 → |a - a'| ≤ D → |b - b'| ≤ D →
      |a * b - a' * b'| ≤ 16 * D := by
    rintro a b a' b' ⟨a0, a1⟩ ⟨b0, b1⟩ h1 h2
    rw [show a * b - a' * b' = a * (b - b') + b' * (a - a') by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg a0, abs_of_nonneg b0]
    calc a * |b - b'| + b' * |a - a'| ≤ 8 * D + 8 * D := by gcongr
      _ = 16 * D := by ring
  have q : ∀ {a a' : ℝ}, |a - a'| ≤ D → |a - a'| ≤ 16 * D := fun h => h.trans (by linarith)
  have t0 : 0 ≤ |(r.c0 : ℝ)| * (16 * D) := by positivity
  have t1 := tm_le (c := r.cx) (q dx)
  have t2 := tm_le (c := r.cy) (q dy)
  have t3 := tm_le (c := r.cz) (q dz)
  have t4 := tm_le (c := r.cxx) (p hx hx' dx dx)
  have t5 := tm_le (c := r.cxy) (p hx hy' dx dy)
  have t6 := tm_le (c := r.cxz) (p hx hz' dx dz)
  have t7 := tm_le (c := r.cyy) (p hy hy' dy dy)
  have t8 := tm_le (c := r.cyz) (p hy hz' dy dz)
  have t9 := tm_le (c := r.czz) (p hz hz' dz dz)
  rw [cast_sz, Row.ev, Row.ev, abs_le]
  constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2, t6.1, t6.2,
    t7.1, t7.2, t8.1, t8.2, t9.1, t9.2]

structure FdOk (F : Fd) : Prop where
  d : 0 < (F.d : ℝ)
  s : ∀ i, ((F.row i).sz : ℝ) ≤ 90 * F.d
  s0 : (0 ≤ F.f0.c0 ∧ 0 ≤ F.f0.cy ∧ 0 ≤ F.f0.cz ∧ 0 ≤ F.f0.cyy ∧ 0 ≤ F.f0.cyz ∧ 0 ≤ F.f0.czz)
  s1 : (0 ≤ F.f1.c0 ∧ 0 ≤ F.f1.cx ∧ 0 ≤ F.f1.cz ∧ 0 ≤ F.f1.cxx ∧ 0 ≤ F.f1.cxz ∧ 0 ≤ F.f1.czz)
  s2 : (0 ≤ F.f2.c0 ∧ 0 ≤ F.f2.cx ∧ 0 ≤ F.f2.cy ∧ 0 ≤ F.f2.cxx ∧ 0 ≤ F.f2.cxy ∧ 0 ≤ F.f2.cyy)

lemma Fd.ok_spec {F : Fd} (h : F.ok = true) : FdOk F := by
  simp only [Fd.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  refine ⟨by exact_mod_cast h1, fun i => ?_, by tauto, by tauto, by tauto⟩
  fin_cases i
  · exact_mod_cast h2
  · exact_mod_cast h3
  · exact_mod_cast h4

variable {F : Fd}

lemma cfld_lip (hF : FdOk F) : LipschitzWith 1440 (cfld F) := by
  refine LipschitzWith.of_dist_le_mul fun v w => ?_
  have hc : ∀ i, |cl (v i) - cl (w i)| ≤ dist v w := fun i =>
    (cl_lip _ _).trans (by simpa [Real.dist_eq] using dist_le_pi_dist v w i)
  have b : ∀ x, 0 ≤ cl x ∧ cl x ≤ 8 := fun x => ⟨cl_nonneg x, cl_le x⟩
  have hD : (0 : ℝ) ≤ dist v w := dist_nonneg
  refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
  have h1 := row_lip (F.row i) (b (v 0)) (b (v 1)) (b (v 2)) (b (w 0)) (b (w 1)) (b (w 2)) (hc 0) (hc 1) (hc 2)
  rw [Real.dist_eq]
  simp only [cfld, pf]
  rw [← sub_div, abs_div, abs_of_pos hF.d, div_le_iff₀ hF.d]
  refine h1.trans ?_
  have := hF.s i
  calc ((F.row i).sz : ℝ) * (16 * dist v w) ≤ 90 * F.d * (16 * dist v w) := by gcongr
    _ = _ := by push_cast; ring

lemma cfld_bdd (hF : FdOk F) (v : Fin 3 → ℝ) : ‖cfld F v‖ ≤ (5760 : ℝ≥0) := by
  have b : ∀ x, 0 ≤ cl x ∧ cl x ≤ 8 := fun x => ⟨cl_nonneg x, cl_le x⟩
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  have h1 := row_bdd (F.row i) (b (v 0)) (b (v 1)) (b (v 2))
  rw [Real.norm_eq_abs]
  simp only [cfld, pf]
  rw [abs_div, abs_of_pos hF.d, div_le_iff₀ hF.d]
  refine h1.trans ?_
  have := hF.s i
  push_cast
  linarith

/-- data of the global flow of the cut-off field -/
structure CF (F : Fd) (Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) : Prop where
  o : FdOk F
  der : ∀ v t, HasDerivAt (fun τ => Φ τ v) (cfld F (Φ t v)) t
  F : Flw Φ

lemma exists_CF (hF : FdOk F) : ∃ Φ, CF F Φ := by
  obtain ⟨Φ, h1, h2⟩ := flow_exists (cfld_lip hF) (cfld_bdd hF)
  exact ⟨Φ, hF, h2, h1⟩

def Box : Set (Fin 3 → ℝ) := Icc 0 (fun _ => 8)

lemma mem_Box {v : Fin 3 → ℝ} : v ∈ Box ↔ ∀ i, 0 ≤ v i ∧ v i ≤ 8 := by
  simp [Box, Pi.le_def, forall_and]

lemma cfld_eq {v : Fin 3 → ℝ} (h : v ∈ Box) : cfld F v = pf F v := by
  rw [mem_Box] at h
  rw [cfld]
  congr 1
  funext i
  exact cl_eq (h i).1 (h i).2

lemma CF.comp {Φ} (C : CF F Φ) (v : Fin 3 → ℝ) (t : ℝ) (i : Fin 3) :
    HasDerivAt (fun τ => Φ τ v i) (cfld F (Φ t v) i) t := hasDerivAt_pi.1 (C.der v t) i

lemma CF.nonneg {Φ} (C : CF F Φ) {v : Fin 3 → ℝ} (hv : ∀ i, 0 ≤ v i) (i : Fin 3) :
    ∀ t, 0 ≤ t → 0 ≤ Φ t v i := by
  refine stay_nonneg (fun t => C.comp v t i) (by rw [C.F.zero]; exact hv i) fun t ht => ?_
  have a0 := cl_nonneg (Φ t v 0)
  have a1 := cl_nonneg (Φ t v 1)
  have a2 := cl_nonneg (Φ t v 2)
  have h3 := cl_zero ht
  have hd := C.o.d
  simp only [cfld, pf]
  refine div_nonneg ?_ hd.le
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := C.o.s0
  obtain ⟨u1, u2, u3, u4, u5, u6⟩ := C.o.s1
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ := C.o.s2
  have c : ∀ {n : ℤ}, 0 ≤ n → (0 : ℝ) ≤ n := fun h => by exact_mod_cast h
  fin_cases i
  · have h4 : cl (Φ t v 0) = 0 := h3
    have := c s1; have := c s2; have := c s3; have := c s4; have := c s5; have := c s6
    show 0 ≤ F.f0.ev (cl (Φ t v 0)) (cl (Φ t v 1)) (cl (Φ t v 2))
    simp only [Row.ev, h4, mul_zero, zero_mul, add_zero]
    positivity
  · have h4 : cl (Φ t v 1) = 0 := h3
    have := c u1; have := c u2; have := c u3; have := c u4; have := c u5; have := c u6
    show 0 ≤ F.f1.ev (cl (Φ t v 0)) (cl (Φ t v 1)) (cl (Φ t v 2))
    simp only [Row.ev, h4, mul_zero, zero_mul, add_zero]
    positivity
  · have h4 : cl (Φ t v 2) = 0 := h3
    have := c w1; have := c w2; have := c w3; have := c w4; have := c w5; have := c w6
    show 0 ≤ F.f2.ev (cl (Φ t v 0)) (cl (Φ t v 1)) (cl (Φ t v 2))
    simp only [Row.ev, h4, mul_zero, zero_mul, add_zero]
    positivity

lemma CF.move {Φ} (C : CF F Φ) (v : Fin 3 → ℝ) (s t : ℝ) (i : Fin 3) :
    |Φ t v i - Φ s v i| ≤ 5760 * |t - s| := by
  have := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun τ => Φ τ v i) (C := 5760) (fun x _ => (C.comp v x i).hasDerivWithinAt)
    (fun x _ => (norm_le_pi_norm _ i).trans (by simpa using cfld_bdd C.o (Φ x v))) (mem_univ s) (mem_univ t)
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

/-- homogenised value: `Q² f(x/Q)` -/
noncomputable def Row.hom (r : Row) (Q x y z : ℝ) : ℝ := r.c0 * (Q * Q) + Q * (r.cx * x + r.cy * y + r.cz * z) +
  (r.cxx * (x * x) + r.cxy * (x * y) + r.cxz * (x * z) + r.cyy * (y * y) + r.cyz * (y * z) + r.czz * (z * z))

/-- gradient of the homogenised value -/
noncomputable def Row.J (r : Row) (Q x y z : ℝ) : Fin 3 → ℝ :=
  ![r.cx * Q + 2 * r.cxx * x + r.cxy * y + r.cxz * z, r.cy * Q + r.cxy * x + 2 * r.cyy * y + r.cyz * z,
    r.cz * Q + r.cxz * x + r.cyz * y + 2 * r.czz * z]

/-- bound for the quadratic remainder -/
noncomputable def Row.qb (r : Row) (F E : Fin 3 → ℝ) : ℝ := |(r.cxx : ℝ)| * (F 0 * E 0) + |(r.cxy : ℝ)| * (F 0 * E 1) +
  |(r.cxz : ℝ)| * (F 0 * E 2) + |(r.cyy : ℝ)| * (F 1 * E 1) + |(r.cyz : ℝ)| * (F 1 * E 2) + |(r.czz : ℝ)| * (F 2 * E 2)

lemma row_step (r : Row) {Q x y z G σ : ℝ} {e E F n : Fin 3 → ℝ} (i : Fin 3) (hG : 0 ≤ G)
    (hσ : σ = 1 ∨ σ = -1) (hE : ∀ j, |e j| ≤ E j * G) (hF : ∀ j, |e j| ≤ F j) (h0 : ∀ j, 0 ≤ E j)
    (he : σ * e i = E i * G) (hJ : ∀ j, r.J Q x y z j ≤ n j) (hJ' : ∀ j, j ≠ i → -n j ≤ r.J Q x y z j) :
    σ * (r.hom Q (x + e 0) (y + e 1) (z + e 2) - r.hom Q x y z) ≤
      G * (n 0 * E 0 + n 1 * E 1 + n 2 * E 2 + r.qb F E) := by
  have hs : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have lin : ∀ j, σ * (r.J Q x y z j * e j) ≤ G * (n j * E j) := by
    intro j
    have k : 0 ≤ E j * G := mul_nonneg (h0 j) hG
    by_cases hj : j = i
    · subst hj
      calc σ * (r.J Q x y z j * e j) = r.J Q x y z j * (σ * e j) := by ring
        _ = r.J Q x y z j * (E j * G) := by rw [he]
        _ ≤ n j * (E j * G) := mul_le_mul_of_nonneg_right (hJ j) k
        _ = _ := by ring
    · have h1 : |r.J Q x y z j| ≤ n j := abs_le.2 ⟨hJ' j hj, hJ j⟩
      calc σ * (r.J Q x y z j * e j) ≤ |σ * (r.J Q x y z j * e j)| := le_abs_self _
        _ = |r.J Q x y z j| * |e j| := by rw [abs_mul, abs_mul, hs, one_mul]
        _ ≤ n j * (E j * G) := mul_le_mul h1 (hE j) (abs_nonneg _) ((abs_nonneg _).trans h1)
        _ = _ := by ring
  have qd : ∀ (c : ℝ) (j k : Fin 3), σ * (c * (e j * e k)) ≤ G * (|c| * (F j * E k)) := by
    intro c j k
    calc σ * (c * (e j * e k)) ≤ |σ * (c * (e j * e k))| := le_abs_self _
      _ = |c| * (|e j| * |e k|) := by rw [abs_mul, abs_mul, abs_mul, hs, one_mul]
      _ ≤ |c| * (F j * (E k * G)) := by
        gcongr
        · exact (abs_nonneg _).trans (hF j)
        · exact hF j
        · exact hE k
      _ = _ := by ring
  have a0 := lin 0; have a1 := lin 1; have a2 := lin 2
  have b1 := qd r.cxx 0 0; have b2 := qd r.cxy 0 1; have b3 := qd r.cxz 0 2
  have b4 := qd r.cyy 1 1; have b5 := qd r.cyz 1 2; have b6 := qd r.czz 2 2
  have key : σ * (r.hom Q (x + e 0) (y + e 1) (z + e 2) - r.hom Q x y z) =
      σ * (r.J Q x y z 0 * e 0) + σ * (r.J Q x y z 1 * e 1) + σ * (r.J Q x y z 2 * e 2) +
      (σ * (r.cxx * (e 0 * e 0)) + σ * (r.cxy * (e 0 * e 1)) + σ * (r.cxz * (e 0 * e 2)) +
       σ * (r.cyy * (e 1 * e 1)) + σ * (r.cyz * (e 1 * e 2)) + σ * (r.czz * (e 2 * e 2))) := by
    simp only [Row.hom, Row.J, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  rw [key]
  unfold Row.qb
  linarith

set_option maxHeartbeats 1600000 in
theorem step_real {F : Fd} {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} (C : CF F Φ) {v : Fin 3 → ℝ}
    (hv : ∀ i, 0 ≤ v i) {t0 Q Qh H hM : ℝ} (ht0 : 0 ≤ t0) (hQ : 0 < Q) (hQh : 0 < Qh) (hH : 0 ≤ H)
    (hHM : H ≤ hM) {X X' : Fin 3 → ℝ → ℝ} (dX : ∀ i t, HasDerivAt (X i) (X' i t) t)
    {r N E B : Fin 3 → ℝ} {n : Fin 3 → Fin 3 → ℝ} {m : ℕ}
    (hr : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, |F.d * (Q * Qh) * X' i t - H * (F.row i).hom Q (X 0 t) (X 1 t) (X 2 t)| ≤ r i)
    (hJ : ∀ i j, ∀ t ∈ Icc (0 : ℝ) 1, (F.row i).J Q (X 0 t) (X 1 t) (X 2 t) j ≤ n i j)
    (hJ' : ∀ i j, j ≠ i → ∀ t ∈ Icc (0 : ℝ) 1, -n i j ≤ (F.row i).J Q (X 0 t) (X 1 t) (X 2 t) j)
    (hN : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, |X i t| ≤ N i)
    (hi : ∀ i, |Q * Φ t0 v i - X i 0| ≤ E i) (g : ∀ i, E i * (64 / 63) ^ m ≤ B i)
    (q : ∀ i, 64 * hM * max 0 (n i 0 * E 0 + n i 1 * E 1 + n i 2 * E 2 + (F.row i).qb B E) + 64 * r i
      < m * E i * (F.d * (Q * Qh)))
    (b : ∀ i, N i + B i ≤ 8 * Q) :
    ∀ t ∈ Icc (0 : ℝ) 1, (∀ i, |Q * Φ (t0 + t * (H / Qh)) v i - X i t| ≤ B i) ∧
      Φ (t0 + t * (H / Qh)) v ∈ Box := by
  have hE : ∀ i, 0 ≤ E i := fun i => (abs_nonneg _).trans (hi i)
  have hd := C.o.d
  have hK : 0 < F.d * (Q * Qh) := by positivity
  let e : Fin 3 → ℝ → ℝ := fun i t => Q * Φ (t0 + t * (H / Qh)) v i - X i t
  let e' : Fin 3 → ℝ → ℝ := fun i t => Q * (H / Qh * cfld F (Φ (t0 + t * (H / Qh)) v) i) - X' i t
  have hu : ∀ i t, HasDerivAt (fun t => Q * Φ (t0 + t * (H / Qh)) v i)
      (Q * (H / Qh * cfld F (Φ (t0 + t * (H / Qh)) v) i)) t := by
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
  have hbox : ∀ t ∈ Icc (0 : ℝ) 1, (∀ i, |e i t| ≤ B i) → Φ (t0 + t * (H / Qh)) v ∈ Box := by
    intro t ht h1
    have hp : 0 ≤ t0 + t * (H / Qh) := by have := ht.1; positivity
    refine mem_Box.2 fun i => ⟨C.nonneg hv i _ hp, ?_⟩
    refine le_of_mul_le_mul_left ?_ hQ
    have k1 := abs_le.1 (hN i t ht)
    have k2 : |Q * Φ (t0 + t * (H / Qh)) v i - X i t| ≤ B i := h1 i
    have k2 := abs_le.1 k2
    linarith [b i]
  have main := no_exit (e := e) (e' := e') (E := E) (lam := m / 64)
    (fun i t => (hu i t).sub (dX i t)) (fun i => by simpa [e] using hi i) ?_
  · intro t ht
    have h1 := fun i => hF (hE i) (g i) ht (main t ht i)
    exact ⟨h1, hbox t ht h1⟩
  · intro t ht' hin i
    have ht : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht'
    have f := fun j => hF (hE j) (g j) ht (hin j)
    have hB := hbox t ht f
    have hG := (exp_gro (m := m) ht.1 ht.2).1
    have r1 := hr i t ht
    have rx0 := (abs_nonneg _).trans r1
    have hG0 : 0 ≤ Real.exp ((m / 64 : ℝ) * t) := (Real.exp_pos _).le
    have key : F.d * (Q * Qh) * e' i t = H * ((F.row i).hom Q (X 0 t + e 0 t) (X 1 t + e 1 t) (X 2 t + e 2 t) -
        (F.row i).hom Q (X 0 t) (X 1 t) (X 2 t)) -
        (F.d * (Q * Qh) * X' i t - H * (F.row i).hom Q (X 0 t) (X 1 t) (X 2 t)) := by
      simp only [e', cfld_eq hB, pf, e]
      simp only [Row.hom, Row.ev]
      field_simp
      ring
    have fin : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → σ * e i t = E i * Real.exp ((m / 64 : ℝ) * t) →
        σ * e' i t < m / 64 * (E i * Real.exp ((m / 64 : ℝ) * t)) := by
      intro σ hσ he
      have h1 := row_step (F.row i) (Q := Q) (x := X 0 t) (y := X 1 t) (z := X 2 t) (n := n i) (F := B)
        (e := fun j => e j t) i hG0 hσ hin f hE he (fun j => hJ i j t ht) (fun j hj => hJ' i j hj t ht)
      refine core_est hH hHM hG rx0 (q i) ?_ hK
      have h2 := mul_le_mul_of_nonneg_left h1 hH
      have h3 : -σ * (F.d * (Q * Qh) * X' i t - H * (F.row i).hom Q (X 0 t) (X 1 t) (X 2 t)) ≤ r i := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        have : |-σ| = 1 := by rcases hσ with rfl | rfl <;> simp
        rw [this, one_mul]; exact r1
      calc F.d * (Q * Qh) * (σ * e' i t) = σ * (F.d * (Q * Qh) * e' i t) := by ring
        _ = H * (σ * ((F.row i).hom Q (X 0 t + e 0 t) (X 1 t + e 1 t) (X 2 t + e 2 t) -
              (F.row i).hom Q (X 0 t) (X 1 t) (X 2 t))) +
            -σ * (F.d * (Q * Qh) * X' i t - H * (F.row i).hom Q (X 0 t) (X 1 t) (X 2 t)) := by rw [key]; ring
        _ ≤ _ := add_le_add h2 h3
    refine ⟨fun he => ?_, fun he => ?_⟩
    · have := fin 1 (Or.inl rfl) (by rw [one_mul]; exact he)
      rwa [one_mul] at this
    · have := fin (-1) (Or.inr rfl) (by rw [neg_one_mul]; exact he)
      rwa [neg_one_mul] at this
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

/-- product with a coefficient which is often zero -/
def cm (c x : ℤ) : ℤ := if c = 0 then 0 else c * x
def sel (b : Bool) (x : ℤ) : ℤ := cond b x 0

/-- homogenised value from the variables and their products -/
def Row.hz (r : Row) (Q X Y Z XX XY XZ YY YZ ZZ : ℤ) : ℤ := r.c0 * (Q * Q) + Q * (cm r.cx X + cm r.cy Y + cm r.cz Z) +
  (cm r.cxx XX + cm r.cxy XY + cm r.cxz XZ + cm r.cyy YY + cm r.cyz YZ + cm r.czz ZZ)

def Fd.use (F : Fd) (g : Row → ℤ) : Bool := !(g F.f0 == 0 && g F.f1 == 0 && g F.f2 == 0)

/-- Taylor coefficients (a guess): lists newest first -/
def gen (F : Fd) (w q h U V : ℕ) (H : ℤ) : ℕ → ℕ → List ℤ → List ℤ → List ℤ → List ℤ × List ℤ × List ℤ
  | 0, _, xs, ys, zs => (xs, ys, zs)
  | n + 1, i, xs, ys, zs =>
    let rx := xs.reverse
    let ry := ys.reverse
    let rz := zs.reverse
    let XX := sel (F.use Row.cxx) (rnd w U V q (conv xs rx))
    let XY := sel (F.use Row.cxy) (rnd w U V q (conv ys rx))
    let XZ := sel (F.use Row.cxz) (rnd w U V q (conv zs rx))
    let YY := sel (F.use Row.cyy) (rnd w U V q (conv ys ry))
    let YZ := sel (F.use Row.cyz) (rnd w U V q (conv zs ry))
    let ZZ := sel (F.use Row.czz) (rnd w U V q (conv zs rz))
    let x := xs.headD 0
    let y := ys.headD 0
    let z := zs.headD 0
    let o : ℤ := if i = 0 then 2 ^ q else 0
    let hi := H * ((2 ^ q / (F.d * (i + 1)) : ℕ) : ℤ)
    let f := fun r : Row => rnd w U V (q + h) ((r.c0 * o + (cm r.cx x + cm r.cy y + cm r.cz z) +
      (cm r.cxx XX + cm r.cxy XY + cm r.cxz XZ + cm r.cyy YY + cm r.cyz YZ + cm r.czz ZZ)) * hi)
    gen F w q h U V H n (i + 1) (f F.f0 :: xs) (f F.f1 :: ys) (f F.f2 :: zs)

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

/-- largest row size -/
def Fd.S (F : Fd) : ℕ := max F.f0.sz (max F.f1.sz F.f2.sz)

def allOk (w m V : ℕ) (l : List ℤ) : Bool := l.all fun x => nok w m V x
def allNv (w V : ℕ) (l : List ℤ) : ℤ := (l.map fun x => (nv w V x : ℤ)).sum

def eps (F : Fd) (c : Cfg) (r : ℕ) : ℕ := r / (F.d * 2 ^ c.q * 2 ^ c.h) + 1

def bB (F : Fd) (c : Cfg) (s : St) (d : SD) (rx ry rz : ℕ) : ℕ :=
  max (s.e1 / 1024 + 1) (max (s.e2 / d.wy + 1) (s.e3 / d.wz + 1)) +
    64 * max (eps F c rx / 1024 + 1) (max (eps F c ry / d.wy + 1) (eps F c rz / d.wz + 1))

def gro (m E : ℕ) : ℕ := E * 64 ^ m / 63 ^ m + 1

/-- bound for the quadratic remainder -/
def Row.qz (r : Row) (F1 F2 F3 E1 E2 E3 : ℕ) : ℕ := r.cxx.natAbs * (F1 * E1) + r.cxy.natAbs * (F1 * E2) +
  r.cxz.natAbs * (F1 * E3) + r.cyy.natAbs * (F2 * E2) + r.cyz.natAbs * (F2 * E3) + r.czz.natAbs * (F3 * E3)

/-- one inequality which traps the error -/
def trap (r : Row) (K : ℕ) (m E F1 F2 F3 E1 E2 E3 rs hM : ℕ) (n1 n2 n3 : ℤ) : Bool :=
  decide (64 * (hM : ℤ) * max 0 (n1 * E1 + n2 * E2 + n3 * E3 + r.qz F1 F2 F3 E1 E2 E3) + 64 * rs < m * E * K)

def okx (w m U : ℕ) (r : ℤ) : Bool := nok w m U (r - cen w r)
def upx (w U : ℕ) (r : ℤ) : ℤ := cen w r + nv w U (r - cen w r)

/-- packed derivatives of an equation -/
def Row.jx (r : Row) (Q X Y Z : ℤ) : ℤ := r.cx * Q + cm (2 * r.cxx) X + cm r.cxy Y + cm r.cxz Z
def Row.jy (r : Row) (Q X Y Z : ℤ) : ℤ := r.cy * Q + cm r.cxy X + cm (2 * r.cyy) Y + cm r.cyz Z
def Row.jz (r : Row) (Q X Y Z : ℤ) : ℤ := r.cz * Q + cm r.cxz X + cm r.cyz Y + cm (2 * r.czz) Z

/-- conditions of one step, for given Taylor coefficients (oldest first) -/
def stepOk (F : Fd) (c : Cfg) (s : St) (d : SD) (xs ys zs : List ℤ) : Bool × St :=
  let w := c.w
  let m := c.m
  let V := c.V
  let VH := c.VH
  let UU := c.UU
  let C : ℤ := 2 ^ (w * (c.a * c.b))
  let Q : ℤ := 2 ^ c.q
  let K : ℕ := F.d * (2 ^ c.q * 2 ^ c.h)
  let X := ho C xs
  let Y := ho C ys
  let Z := ho C zs
  let XX := X * X
  let XY := X * Y
  let XZ := X * Z
  let YY := Y * Y
  let YZ := Y * Z
  let ZZ := Z * Z
  let Rx := K * dh C xs - d.H * F.f0.hz Q X Y Z XX XY XZ YY YZ ZZ
  let Ry := K * dh C ys - d.H * F.f1.hz Q X Y Z XX XY XZ YY YZ ZZ
  let Rz := K * dh C zs - d.H * F.f2.hz Q X Y Z XX XY XZ YY YZ ZZ
  let rx := nv w UU Rx
  let ry := nv w UU Ry
  let rz := nv w UU Rz
  let nX := nv w UU X
  let nY := nv w UU Y
  let nZ := nv w UU Z
  let hM := nv w VH d.H
  let M : ℤ := allNv w V xs + allNv w V ys + allNv w V zs
  let L : ℤ := xs.length + ys.length + zs.length
  let B := bB F c s d rx ry rz
  let E1 := 1024 * B
  let E2 := d.wy * B
  let E3 := d.wz * B
  let F1 := gro d.m E1
  let F2 := gro d.m E2
  let F3 := gro d.m E3
  let s' : St := ⟨sm xs, sm ys, sm zs, F1, F2, F3⟩
  (allOk w m V xs && allOk w m V ys && allOk w m V zs && nok w m VH d.H &&
    nok w m UU Rx && nok w m UU Ry && nok w m UU Rz && nok w m UU X && nok w m UU Y && nok w m UU Z && okx w m VH d.H &&
    decide ((nv w VH (d.H - cen w d.H) : ℤ) + 2 ^ 20 ≤ cen w d.H) &&
    decide (8 * (K * (L * M) + hM * ((F.S : ℤ) * ((M + Q) * (M + Q))) + 2 * F.S * (M + Q) + M) ≤ 2 ^ w) &&
    nok w m V s'.x && nok w m V s'.y && nok w m V s'.z &&
    (decide (s.e1 ≤ E1) && decide (s.e2 ≤ E2) && decide (s.e3 ≤ E3)) &&
    (decide (nX + F1 ≤ 8 * 2 ^ c.q) && decide (nY + F2 ≤ 8 * 2 ^ c.q) && decide (nZ + F3 ≤ 8 * 2 ^ c.q)) &&
    (okx w m UU (F.f0.jx Q X Y Z) && nok w m UU (F.f0.jy Q X Y Z) && nok w m UU (F.f0.jz Q X Y Z)) &&
    (nok w m UU (F.f1.jx Q X Y Z) && okx w m UU (F.f1.jy Q X Y Z) && nok w m UU (F.f1.jz Q X Y Z)) &&
    (nok w m UU (F.f2.jx Q X Y Z) && nok w m UU (F.f2.jy Q X Y Z) && okx w m UU (F.f2.jz Q X Y Z)) &&
    trap F.f0 K d.m E1 F1 F2 F3 E1 E2 E3 rx hM (upx w UU (F.f0.jx Q X Y Z)) (nv w UU (F.f0.jy Q X Y Z)) (nv w UU (F.f0.jz Q X Y Z)) &&
    trap F.f1 K d.m E2 F1 F2 F3 E1 E2 E3 ry hM (nv w UU (F.f1.jx Q X Y Z)) (upx w UU (F.f1.jy Q X Y Z)) (nv w UU (F.f1.jz Q X Y Z)) &&
    trap F.f2 K d.m E3 F1 F2 F3 E1 E2 E3 rz hM (nv w UU (F.f2.jx Q X Y Z)) (nv w UU (F.f2.jy Q X Y Z)) (upx w UU (F.f2.jz Q X Y Z)), s')

/-- one verified time step -/
def step (F : Fd) (c : Cfg) (s : St) (d : SD) : Bool × St :=
  let g := gen F c.w c.q c.h (ones c.w (c.a * c.b)) c.V d.H c.N 0 [s.x] [s.y] [s.z]
  stepOk F c s d (s.x :: g.1.reverse.tail) (s.y :: g.2.1.reverse.tail) (s.z :: g.2.2.reverse.tail)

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
def runs (F : Fd) (c : Cfg) : List SD → St → St → Bool
  | [], s, s' => s.beq s'
  | d :: l, s, s' =>
    let r := step F c s d
    r.1 && runs F c l r.2 s'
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

lemma cm_eq (c x : ℤ) : cm c x = c * x := by unfold cm; split <;> simp_all

lemma cast_szZ (r : Row) : (r.sz : ℤ) = |r.c0| + |r.cx| + |r.cy| + |r.cz| +
    |r.cxx| + |r.cxy| + |r.cxz| + |r.cyy| + |r.cyz| + |r.czz| := by
  unfold Row.sz; push_cast; rfl

lemma Rp.row {P : Pt} {D J : ℕ} {M Q X Y Z : ℤ} {x y z : ℝ} (r : Row) (hQ : 0 ≤ Q)
    (hX : Rp P D J M X x) (hY : Rp P D J M Y y) (hZ : Rp P D J M Z z) (hD : D + D < P.a) (hJ : J + J < P.b) :
    Rp P (D + D) (J + J) (r.sz * ((M + Q) * (M + Q)))
      (r.hz Q X Y Z (X * X) (X * Y) (X * Z) (Y * Y) (Y * Z) (Z * Z)) (r.hom Q x y z) := by
  have hM := hX.nonneg
  have u : ∀ {X : ℤ} {x : ℝ}, Rp P D J M X x → Rp P (D + D) (J + J) M X x := fun h => h.mono (by omega) (by omega) le_rfl
  have p := fun {X Y : ℤ} {x y : ℝ} (h : Rp P D J M X x) (h' : Rp P D J M Y y) => h.mul h' hD hJ
  have k := (((Rp.const P (r.c0 * (Q * Q))).mono (D' := D + D) (J' := J + J) (Nat.zero_le _) (Nat.zero_le _) le_rfl).add
    ((((((u hX).smul r.cx).add ((u hY).smul r.cy)).add ((u hZ).smul r.cz))).smul Q)).add
    (((((((p hX hX).smul r.cxx).add ((p hX hY).smul r.cxy)).add ((p hX hZ).smul r.cxz)).add ((p hY hY).smul r.cyy)).add
      ((p hY hZ).smul r.cyz)).add ((p hZ hZ).smul r.czz))
  have e1 : r.hz Q X Y Z (X * X) (X * Y) (X * Z) (Y * Y) (Y * Z) (Z * Z) =
      r.c0 * (Q * Q) + Q * (r.cx * X + r.cy * Y + r.cz * Z) + (r.cxx * (X * X) + r.cxy * (X * Y) +
        r.cxz * (X * Z) + r.cyy * (Y * Y) + r.cyz * (Y * Z) + r.czz * (Z * Z)) := by
    unfold Row.hz; simp only [cm_eq]
  rw [e1]
  have e2 : r.hom Q x y z = ((r.c0 * (Q * Q) : ℤ) : ℝ) + Q * (r.cx * x + r.cy * y + r.cz * z) +
      (r.cxx * (x * x) + r.cxy * (x * y) + r.cxz * (x * z) + r.cyy * (y * y) + r.cyz * (y * z) + r.czz * (z * z)) := by
    unfold Row.hom; push_cast; ring
  rw [e2]
  refine k.mono le_rfl le_rfl ?_
  rw [cast_szZ, abs_mul, abs_of_nonneg (mul_nonneg hQ hQ), abs_of_nonneg hQ]
  have h1 : Q * Q ≤ (M + Q) * (M + Q) := by nlinarith
  have h2 : Q * M ≤ (M + Q) * (M + Q) := by nlinarith
  have h3 : M * M ≤ (M + Q) * (M + Q) := by nlinarith
  have a := fun c : ℤ => mul_le_mul_of_nonneg_left h1 (abs_nonneg c)
  have b := fun c : ℤ => mul_le_mul_of_nonneg_left h2 (abs_nonneg c)
  have d := fun c : ℤ => mul_le_mul_of_nonneg_left h3 (abs_nonneg c)
  linarith [a r.c0, b r.cx, b r.cy, b r.cz, d r.cxx, d r.cxy, d r.cxz, d r.cyy, d r.cyz, d r.czz]

lemma Rp.lin4 {P : Pt} {D J : ℕ} {M Q X Y Z : ℤ} {x y z : ℝ} (a b c d : ℤ) (hQ : 0 ≤ Q)
    (hX : Rp P D J M X x) (hY : Rp P D J M Y y) (hZ : Rp P D J M Z z) :
    Rp P D J (|a| * Q + |b| * M + |c| * M + |d| * M) (a * Q + cm b X + cm c Y + cm d Z)
      (a * Q + b * x + c * y + d * z) := by
  have k := (((Rp.const P (a * Q)).mono (D' := D) (J' := J) (Nat.zero_le _) (Nat.zero_le _) le_rfl).add
    (hX.smul b)).add (hY.smul c) |>.add (hZ.smul d)
  simp only [cm_eq]
  rw [abs_mul, abs_of_nonneg hQ] at k
  push_cast at k
  exact k

lemma Rp.jac {P : Pt} {D J : ℕ} {M Q X Y Z : ℤ} {x y z : ℝ} (r : Row) (hQ : 0 ≤ Q)
    (hX : Rp P D J M X x) (hY : Rp P D J M Y y) (hZ : Rp P D J M Z z) :
    Rp P D J (2 * r.sz * (M + Q)) (r.jx Q X Y Z) (r.J Q x y z 0) ∧
    Rp P D J (2 * r.sz * (M + Q)) (r.jy Q X Y Z) (r.J Q x y z 1) ∧
    Rp P D J (2 * r.sz * (M + Q)) (r.jz Q X Y Z) (r.J Q x y z 2) := by
  have hM := hX.nonneg
  have a := fun c : ℤ => mul_nonneg (abs_nonneg c) hM
  have b := fun c : ℤ => mul_nonneg (abs_nonneg c) hQ
  have k2 : ∀ c : ℤ, |2 * c| = 2 * |c| := fun c => by rw [abs_mul]; rfl
  refine ⟨?_, ?_, ?_⟩
  · have := (Rp.lin4 r.cx (2 * r.cxx) r.cxy r.cxz hQ hX hY hZ).mono le_rfl le_rfl
      (M' := 2 * r.sz * (M + Q)) (by
        rw [cast_szZ, k2]
        linarith [a r.c0, a r.cx, a r.cy, a r.cz, a r.cxx, a r.cxy, a r.cxz, a r.cyy, a r.cyz, a r.czz,
          b r.c0, b r.cx, b r.cy, b r.cz, b r.cxx, b r.cxy, b r.cxz, b r.cyy, b r.cyz, b r.czz])
    push_cast at this
    exact this
  · have := (Rp.lin4 r.cy r.cxy (2 * r.cyy) r.cyz hQ hX hY hZ).mono le_rfl le_rfl
      (M' := 2 * r.sz * (M + Q)) (by
        rw [cast_szZ, k2]
        linarith [a r.c0, a r.cx, a r.cy, a r.cz, a r.cxx, a r.cxy, a r.cxz, a r.cyy, a r.cyz, a r.czz,
          b r.c0, b r.cx, b r.cy, b r.cz, b r.cxx, b r.cxy, b r.cxz, b r.cyy, b r.cyz, b r.czz])
    push_cast at this
    exact this
  · have := (Rp.lin4 r.cz r.cxz r.cyz (2 * r.czz) hQ hX hY hZ).mono le_rfl le_rfl
      (M' := 2 * r.sz * (M + Q)) (by
        rw [cast_szZ, k2]
        linarith [a r.c0, a r.cx, a r.cy, a r.cz, a r.cxx, a r.cxy, a r.cxz, a r.cyy, a r.cyz, a r.czz,
          b r.c0, b r.cx, b r.cy, b r.cz, b r.cxx, b r.cxy, b r.cxz, b r.cyy, b r.cyz, b r.czz])
    push_cast at this
    exact this

lemma Fd.S_le (F : Fd) (i : Fin 3) : (F.row i).sz ≤ F.S := by
  unfold Fd.S
  fin_cases i <;> simp [Fd.row]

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

lemma trap_cast {F : Fd} {i : Fin 3} {r : Row} (hr : F.row i = r) {K m E F1 F2 F3 E1 E2 E3 rs hM : ℕ} {n1 n2 n3 : ℤ}
    (h : trap r K m E F1 F2 F3 E1 E2 E3 rs hM n1 n2 n3 = true) :
    64 * (hM : ℝ) * max 0 (n1 * E1 + n2 * E2 + n3 * E3 + (F.row i).qb ![F1, F2, F3] ![E1, E2, E3]) + 64 * rs < m * E * K := by
  simp only [trap, decide_eq_true_eq] at h
  have e : (F.row i).qb ![F1, F2, F3] ![E1, E2, E3] = (r.qz F1 F2 F3 E1 E2 E3 : ℕ) := by
    have h : ∀ n : ℤ, |(n : ℝ)| = ((n.natAbs : ℕ) : ℝ) := fun n => by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
    rw [hr]
    simp only [Row.qb, Row.qz, h, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast; ring
  rw [e]
  exact_mod_cast h

set_option maxHeartbeats 3200000 in
theorem stepOk_sound {F : Fd} (hc : CfgOk c) (hs : Sq s) {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} (C : CF F Φ)
    {v : Fin 3 → ℝ} (hv : ∀ i, 0 ≤ v i) {S : St} {d : SD} {xs ys zs : List ℤ}
    (h : (stepOk F c S d (S.x :: xs) (S.y :: ys) (S.z :: zs)).1 = true) {t0 : ℝ} (ht0 : 0 ≤ t0)
    (he : Enc c Φ v s S t0) :
    2 ^ 20 / 2 ^ c.h ≤ c.vH s d.H / 2 ^ c.h ∧
    (∀ σ ∈ Icc 0 (c.vH s d.H / 2 ^ c.h), Φ (t0 + σ) v ∈ Box) ∧
    Enc c Φ v s (stepOk F c S d (S.x :: xs) (S.y :: ys) (S.z :: zs)).2 (t0 + c.vH s d.H / 2 ^ c.h) := by
  unfold stepOk at h ⊢
  generalize hxs : S.x :: xs = lx at *
  generalize hys : S.y :: ys = ly at *
  generalize hzs : S.z :: zs = lz at *
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ax, ay⟩, az⟩, aH⟩, aRx⟩, aRy⟩, aRz⟩, aX⟩, aY⟩, aZ⟩, aHu⟩, hlow⟩,
    hbig⟩, nx⟩, ny⟩, nz⟩, ⟨i1, i2⟩, i3⟩, ⟨b1, b2⟩, b3⟩, ⟨j00, j01⟩, j02⟩, ⟨j10, j11⟩, j12⟩, ⟨j20, j21⟩, j22⟩,
    q1⟩, q2⟩, q3⟩ := h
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
  have L0 : 0 ≤ L := by positivity
  have hMnn : (0 : ℤ) ≤ nv c.w c.VH d.H := by positivity
  have hS0 : (0 : ℤ) ≤ F.S := by positivity
  have hMQ : 0 ≤ M + 2 ^ c.q := by positivity
  have t1 : (0 : ℤ) ≤ ((F.d * (2 ^ c.q * 2 ^ c.h) : ℕ) : ℤ) * (L * M) := by positivity
  have t2 : (0 : ℤ) ≤ nv c.w c.VH d.H * ((F.S : ℤ) * ((M + 2 ^ c.q) * (M + 2 ^ c.q))) := by positivity
  have t3 : (0 : ℤ) ≤ 2 * F.S * (M + 2 ^ c.q) := by positivity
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
  have md2 : ∀ {M' r : ℤ} {v : ℝ} {P : Pt}, Rp P c.D c.J M' r v →
      Rp P (c.DH + (c.D + c.D)) (c.JH + (c.J + c.J)) M' r v :=
    fun h => h.mono (by omega) (by omega) le_rfl
  have aK : |((F.d * (2 ^ c.q * 2 ^ c.h) : ℕ) : ℤ)| = ((F.d * (2 ^ c.q * 2 ^ c.h) : ℕ) : ℤ) := abs_of_nonneg (by positivity)
  generalize hK : F.d * (2 ^ c.q * 2 ^ c.h) = K at *
  have hKr : (K : ℝ) = F.d * (2 ^ c.q * 2 ^ c.h) := by rw [← hK]; push_cast; ring
  generalize hXX : ho (2 ^ (c.w * (c.a * c.b))) lx = X at *
  generalize hYY : ho (2 ^ (c.w * (c.a * c.b))) ly = Y at *
  generalize hZZ : ho (2 ^ (c.w * (c.a * c.b))) lz = Z at *
  have hres : ∀ (i : Fin 3) (l : List ℤ), (∀ t (ht : t ∈ Icc (0 : ℝ) 1),
      Rp (c.pt hc s hs t ht) c.D c.J (L * M) (dh (2 ^ (c.w * (c.a * c.b))) l) (rdh t (l.map (c.val s)))) →
      nok c.w c.m c.UU (K * dh (2 ^ (c.w * (c.a * c.b))) l -
        d.H * (F.row i).hz (2 ^ c.q) X Y Z (X * X) (X * Y) (X * Z) (Y * Y) (Y * Z) (Z * Z)) = true →
      ∀ t ∈ Icc (0 : ℝ) 1, |F.d * ((2 : ℝ) ^ c.q * 2 ^ c.h) * rdh t (l.map (c.val s)) - c.vH s d.H *
        (F.row i).hom (2 ^ c.q) (rho t (lx.map (c.val s))) (rho t (ly.map (c.val s))) (rho t (lz.map (c.val s)))| ≤
        (nv c.w c.UU (K * dh (2 ^ (c.w * (c.a * c.b))) l -
        d.H * (F.row i).hz (2 ^ c.q) X Y Z (X * X) (X * Y) (X * Z) (Y * Y) (Y * Z) (Z * Z)) : ℕ) := by
    intro i l hl hn t ht
    have r1 := (rX t ht).row (F.row i) (Q := 2 ^ c.q) (by positivity) (rY t ht) (rZ t ht)
      (by show c.D + c.D < c.a; omega) (by show c.J + c.J < c.b; omega)
    have h1 := ((md2 ((hl t ht).smul K)).sub ((rH t ht).mul r1
      (by show c.DH + (c.D + c.D) < c.a; omega) (by show c.JH + (c.J + c.J) < c.b; omega)))
    have k1 : ((F.row i).sz : ℤ) ≤ F.S := by exact_mod_cast F.S_le i
    have k2 : (nv c.w c.VH d.H : ℤ) * (((F.row i).sz : ℤ) * ((M + 2 ^ c.q) * (M + 2 ^ c.q))) ≤
        nv c.w c.VH d.H * ((F.S : ℤ) * ((M + 2 ^ c.q) * (M + 2 ^ c.q))) := by gcongr
    have h2 := ab t ht h1 hn (by rw [aK]; linarith)
    push_cast at h2
    rw [hKr] at h2
    exact h2
  have hjac := fun (i : Fin 3) t ht => (rX t ht).jac (F.row i) (Q := 2 ^ c.q) (by positivity) (rY t ht) (rZ t ht)
  have hQc : (((2 : ℤ) ^ c.q : ℤ) : ℝ) = 2 ^ c.q := by push_cast; rfl
  simp only [hQc] at hjac
  have hjb : ∀ i : Fin 3, 8 * (2 * ((F.row i).sz : ℤ) * (M + 2 ^ c.q)) ≤ 2 ^ c.w := by
    intro i
    have k1 : ((F.row i).sz : ℤ) ≤ F.S := by exact_mod_cast F.S_le i
    have k2 : 2 * ((F.row i).sz : ℤ) * (M + 2 ^ c.q) ≤ 2 * F.S * (M + 2 ^ c.q) := by gcongr
    linarith
  have up : ∀ {D J : ℕ} {M' r : ℤ} {v : ℝ} (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1),
      Rp (c.pt hc s hs t ht) D J M' r v → okx c.w c.m c.UU r = true → 8 * M' ≤ 2 ^ c.w →
      v ≤ (upx c.w c.UU r : ℤ) := fun t ht h1 h2 h3 => by
    have h4 := (abs_le.1 (h1.cen_le (Cfg.szU hc hs ht) h2 h3)).2
    unfold upx
    push_cast at h4 ⊢
    exact sub_le_iff_le_add'.1 h4
  have hnX := fun t ht => ab t ht (rX t ht) aX hMw
  have hnY := fun t ht => ab t ht (rY t ht) aY hMw
  have hnZ := fun t ht => ab t ht (rZ t ht) aZ hMw
  have z1 : rho 0 (lx.map (c.val s)) = c.val s S.x := by rw [← hxs]; exact rho_zero _ _
  have z2 : rho 0 (ly.map (c.val s)) = c.val s S.y := by rw [← hys]; exact rho_zero _ _
  have z3 : rho 0 (lz.map (c.val s)) = c.val s S.z := by rw [← hzs]; exact rho_zero _ _
  have hH0 : 0 < c.vH s d.H := lt_of_lt_of_le (by positivity) hHlow
  generalize 1024 * bB F c S d _ _ _ = E1 at *
  generalize d.wy * bB F c S d _ _ _ = E2 at *
  generalize d.wz * bB F c S d _ _ _ = E3 at *
  have main := step_real C hv ht0 (Q := 2 ^ c.q) (Qh := 2 ^ c.h) (H := c.vH s d.H)
    (by positivity) (by positivity) hH0.le ((le_abs_self _).trans hHabs)
    (X := ![fun t => rho t (lx.map (c.val s)), fun t => rho t (ly.map (c.val s)), fun t => rho t (lz.map (c.val s))])
    (X' := ![fun t => rdh t (lx.map (c.val s)), fun t => rdh t (ly.map (c.val s)), fun t => rdh t (lz.map (c.val s))])
    (fun i t => by fin_cases i <;> exact rho_der _ t)
    (E := ![(E1 : ℝ), E2, E3]) (B := ![(gro d.m E1 : ℝ), gro d.m E2, gro d.m E3]) (m := d.m)
    (N := ![(nv c.w c.UU X : ℝ), nv c.w c.UU Y, nv c.w c.UU Z])
    (r := ![_, _, _]) (n := ![![_, _, _], ![_, _, _], ![_, _, _]])
    (by intro i; fin_cases i
        · exact hres 0 lx rdX aRx
        · exact hres 1 ly rdY aRy
        · exact hres 2 lz rdZ aRz)
    (by intro i j t ht; fin_cases i <;> fin_cases j
        · exact up t ht (hjac 0 t ht).1 j00 (hjb 0)
        · exact (le_abs_self _).trans (ab t ht (hjac 0 t ht).2.1 j01 (hjb 0))
        · exact (le_abs_self _).trans (ab t ht (hjac 0 t ht).2.2 j02 (hjb 0))
        · exact (le_abs_self _).trans (ab t ht (hjac 1 t ht).1 j10 (hjb 1))
        · exact up t ht (hjac 1 t ht).2.1 j11 (hjb 1)
        · exact (le_abs_self _).trans (ab t ht (hjac 1 t ht).2.2 j12 (hjb 1))
        · exact (le_abs_self _).trans (ab t ht (hjac 2 t ht).1 j20 (hjb 2))
        · exact (le_abs_self _).trans (ab t ht (hjac 2 t ht).2.1 j21 (hjb 2))
        · exact up t ht (hjac 2 t ht).2.2 j22 (hjb 2))
    (by intro i j hij t ht; fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact (abs_le.1 (ab t ht (hjac 0 t ht).2.1 j01 (hjb 0))).1
        · exact (abs_le.1 (ab t ht (hjac 0 t ht).2.2 j02 (hjb 0))).1
        · exact (abs_le.1 (ab t ht (hjac 1 t ht).1 j10 (hjb 1))).1
        · exact absurd rfl hij
        · exact (abs_le.1 (ab t ht (hjac 1 t ht).2.2 j12 (hjb 1))).1
        · exact (abs_le.1 (ab t ht (hjac 2 t ht).1 j20 (hjb 2))).1
        · exact (abs_le.1 (ab t ht (hjac 2 t ht).2.1 j21 (hjb 2))).1
        · exact absurd rfl hij)
    (by intro i; fin_cases i
        · exact hnX
        · exact hnY
        · exact hnZ)
    (by intro i; fin_cases i
        · show |_ - rho 0 (lx.map (c.val s))| ≤ (E1 : ℝ)
          rw [z1]; exact he.x.trans (by exact_mod_cast i1)
        · show |_ - rho 0 (ly.map (c.val s))| ≤ (E2 : ℝ)
          rw [z2]; exact he.y.trans (by exact_mod_cast i2)
        · show |_ - rho 0 (lz.map (c.val s))| ≤ (E3 : ℝ)
          rw [z3]; exact he.z.trans (by exact_mod_cast i3))
    (by intro i; fin_cases i <;> exact gro_ge _ _)
    (by intro i; rw [← hKr]; fin_cases i
        · have := trap_cast (F := F) (i := 0) rfl q1; push_cast at this; exact this
        · have := trap_cast (F := F) (i := 1) rfl q2; push_cast at this; exact this
        · have := trap_cast (F := F) (i := 2) rfl q3; push_cast at this; exact this)
    (by intro i; fin_cases i
        · show (nv c.w c.UU X : ℝ) + gro d.m E1 ≤ 8 * 2 ^ c.q
          exact_mod_cast b1
        · show (nv c.w c.UU Y : ℝ) + gro d.m E2 ≤ 8 * 2 ^ c.q
          exact_mod_cast b2
        · show (nv c.w c.UU Z : ℝ) + gro d.m E3 ≤ 8 * 2 ^ c.q
          exact_mod_cast b3)
  have hT : 0 < c.vH s d.H / 2 ^ c.h := by positivity
  have sv : ∀ l : List ℤ, (∀ x ∈ l, nok c.w c.m c.V x = true) → allNv c.w c.V l ≤ M →
      nok c.w c.m c.V (sm l) = true → c.val s (sm l) = rho 1 (l.map (c.val s)) := by
    intro l hl h1 h2
    have h3 := Rp.sm (P := c.pt hc s hs 0 h01) (fun x hx => (Cfg.rpV hc hs h01 (hl x hx)).1)
    exact (vl_eq0 (Cfg.szV hc hs h01) h2 h3 (by unfold allNv at h1; show 8 * _ ≤ (2 : ℤ) ^ c.w; linarith)).symm
  refine ⟨by gcongr, fun σ hσ => ?_, ?_⟩
  · have := (main (σ / (c.vH s d.H / 2 ^ c.h)) ⟨div_nonneg hσ.1 hT.le, (div_le_one hT).2 hσ.2⟩).2
    rwa [div_mul_cancel₀ _ hT.ne'] at this
  · obtain ⟨m0, -⟩ := main 1 h11
    have m1 := m0 0; have m2 := m0 1; have m3 := m0 2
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
def Good (F : Fd) (c : Cfg) (S S' : St) (T : ℝ × ℝ → ℝ) : Prop :=
  Continuous T ∧ ∀ Φ, CF F Φ → ∀ s, Sq s → ∀ v : Fin 3 → ℝ, (∀ i, 0 ≤ v i) → ∀ t0, 0 ≤ t0 →
    Enc c Φ v s S t0 → 2 ^ 20 / 2 ^ c.h ≤ T s ∧ (∀ σ ∈ Icc 0 (T s), Φ (t0 + σ) v ∈ Box) ∧
      Enc c Φ v s S' (t0 + T s)

lemma Good.comp {F : Fd} {c : Cfg} {S S' S'' : St} {T T' : ℝ × ℝ → ℝ} (h : Good F c S S' T) (h' : Good F c S' S'' T') :
    Good F c S S'' (fun s => T s + T' s) := by
  refine ⟨h.1.add h'.1, fun Φ C s hs v hv t0 ht0 he => ?_⟩
  obtain ⟨a1, a2, a3⟩ := h.2 Φ C s hs v hv t0 ht0 he
  have hp : (0 : ℝ) < 2 ^ 20 / 2 ^ c.h := by positivity
  obtain ⟨b1, b2, b3⟩ := h'.2 Φ C s hs v hv (t0 + T s) (by linarith) a3
  refine ⟨by linarith, fun σ hσ => ?_, by rw [← add_assoc]; exact b3⟩
  by_cases h1 : σ ≤ T s
  · exact a2 σ ⟨hσ.1, h1⟩
  · have := b2 (σ - T s) ⟨by linarith, by linarith [hσ.2]⟩
    rwa [show t0 + T s + (σ - T s) = t0 + σ by ring] at this

lemma step_good {F : Fd} {c : Cfg} (hc : CfgOk c) {S : St} {d : SD} (h : (step F c S d).1 = true) :
    Good F c S (step F c S d).2 (fun s => c.vH s d.H / 2 ^ c.h) :=
  ⟨(c.vH_cont d.H).div_const _, fun _ C _ hs _ hv _ ht0 he => stepOk_sound hc hs C hv h ht0 he⟩

lemma runs_good {F : Fd} {c : Cfg} (hc : CfgOk c) : ∀ (l : List SD) (d : SD) (S S' : St),
    runs F c (d :: l) S S' = true → Good F c S S' (tot c (d :: l))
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
def Goes (F : Fd) (c : Cfg) (S S' : St) : Prop := ∃ T, Good F c S S' T

lemma goes_of_runs {F : Fd} {c : Cfg} (hc : cfgOk c = true) {l : List SD} {S S' : St} (hl : l ≠ [])
    (h : runs F c l S S' = true) : Goes F c S S' := by
  cases l with
  | nil => exact absurd rfl hl
  | cons d l => exact ⟨_, runs_good (cfgOk_spec hc) l d S S' h⟩

lemma Goes.trans {F : Fd} {c : Cfg} {S S' S'' : St} (h : Goes F c S S') (h' : Goes F c S' S'') : Goes F c S S'' := by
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

/-- lower and upper bound of a packed polynomial -/
def lo (c : Cfg) (r : ℤ) : ℤ := cen c.w r - nv c.w c.UU (r - cen c.w r)
def hi (c : Cfg) (r : ℤ) : ℤ := cen c.w r + nv c.w c.UU (r - cen c.w r)

/-- the field on the section `x = 1`, packed -/
def Row.sec (r : Row) (Q y z : ℤ) : ℤ := r.hz Q Q y z (Q * Q) (Q * y) (Q * z) (y * y) (y * z) (z * z)

/-- rough bounds for the coordinates and the field on the section -/
def bnd (F : Fd) (c : Cfg) (y z : ℤ) : Bool :=
  let Q : ℤ := 2 ^ c.q
  let M : ℤ := nv c.w c.V y + nv c.w c.V z + Q
  let D : ℤ := F.d * (Q * Q)
  nok c.w c.m c.V y && nok c.w c.m c.V z && okx c.w c.m c.UU y && okx c.w c.m c.UU z &&
  (okx c.w c.m c.UU (F.f0.sec Q y z) && okx c.w c.m c.UU (F.f1.sec Q y z) && okx c.w c.m c.UU (F.f2.sec Q y z)) &&
  decide (8 * ((F.S : ℤ) * ((M + Q) * (M + Q)) + M) ≤ 2 ^ c.w) &&
  (decide (Q ≤ 50 * lo c y) && decide (10 * hi c y ≤ 78 * Q) && decide (Q ≤ 50 * lo c z) && decide (10 * hi c z ≤ 78 * Q)) &&
  (decide (10 * D ≤ 100 * lo c (F.f0.sec Q y z)) && decide (hi c (F.f0.sec Q y z) ≤ 30 * D)) &&
  (decide (-(30 * D) ≤ lo c (F.f1.sec Q y z)) && decide (hi c (F.f1.sec Q y z) ≤ 30 * D)) &&
  (decide (-(30 * D) ≤ lo c (F.f2.sec Q y z)) && decide (hi c (F.f2.sec Q y z) ≤ 30 * D))

/-- the starting box: `x = 1`, `y = cI + rI s₁`, `z = z'(s₁) + dI s₂` -/
structure Bx where
  cI : ℤ
  rI : ℕ
  dI : ℕ

def Bx.z' (c : Cfg) (b : Bx) (S : St) : ℤ := S.z - b.dI * 2 ^ (c.w * c.a)

def iniOk (F : Fd) (c : Cfg) (b : Bx) (S : St) : Bool :=
  let z' := b.z' c S
  let V0 := allow c.w c.a c.D 1
  S.x == 2 ^ c.q && S.y == b.cI + b.rI * 2 ^ c.w && nok c.w c.m c.V S.x && nok c.w c.m c.V S.y &&
  nok c.w c.m c.V S.z && nok c.w c.m V0 z' && nok c.w c.m c.V z' && decide (0 < b.rI) && decide (0 < b.dI) &&
  decide (8 * (|b.cI| + b.rI) ≤ 2 ^ c.w) && decide (8 * ((nv c.w V0 z' : ℤ) + b.dI) ≤ 2 ^ c.w) &&
  decide (8 * (2 : ℤ) ^ c.q ≤ 2 ^ c.w) && bnd F c S.y S.z && decide (1 ≤ c.D) && decide (1 ≤ c.J)

/-- the starting box of configuration `c` lies around the curve `g` -/
def cmpt (c : Cfg) (b : Bx) (S : St) (g : Crv) (B0 : ℕ) : Bool :=
  let r := strip c g S.y (b.z' c S)
  r.2 && decide (r.1 ≤ B0)

/-- distance of the end point to the section -/
def exn (c : Cfg) (S : St) : ℕ := nv c.w c.UU (S.x - 2 ^ c.q) + S.e1

/-- end checks of a run: `x` close to one, `z` close to the curve -/
def finOk (F : Fd) (c : Cfg) (S : St) (g : Crv) (B0 d : ℕ) : Bool :=
  let r := strip c g S.y S.z
  let ex := exn c S
  nok c.w c.m c.V S.x && nok c.w c.m c.UU (S.x - 2 ^ c.q) &&
  decide (8 * ((nv c.w c.V S.x : ℤ) + 2 ^ c.q) ≤ 2 ^ c.w) &&
  r.2 && bnd F c S.y S.z &&
  decide (5000000000 * ex ≤ 2 ^ c.q) && decide (1000000000 * S.e2 ≤ 2 ^ c.q) &&
  decide (1000000000 * S.e3 ≤ 2 ^ c.q) &&
  decide (r.1 + S.e3 + 800 * ex + ((lp g.G).2 * g.k * (S.e2 + 800 * ex)) / 2 ^ c.q + 1 + B0 ≤ d)

/-- the image stretches over the target box -/
def cov (c : Cfg) (S : St) (b : Bx) : Bool :=
  let p := edge c S.y 1
  let n := edge c S.y (-1)
  let mg : ℤ := S.e2 + 800 * exn c S
  p.2.2 && n.2.2 &&
  ((decide (n.1 + n.2.1 + mg ≤ b.cI - b.rI) && decide (b.cI + b.rI ≤ p.1 - p.2.1 - mg)) ||
   (decide (p.1 + p.2.1 + mg ≤ b.cI - b.rI) && decide (b.cI + b.rI ≤ n.1 - n.2.1 - mg)))
end Chem

namespace Chem
open Set Filter Topology

/-- close to the section `x = 1`, with rough bounds on the coordinates and the field -/
structure Nr (F : Fd) (w : Fin 3 → ℝ) : Prop where
  x : |w 0 - 1| ≤ 2 / 10000000000
  b : ∀ i, 1 / 100 ≤ w i ∧ w i ≤ 79 / 10
  s : 9 / 100 ≤ pf F w 0
  m : ∀ i, |pf F w i| ≤ 31

noncomputable def rh : ℝ := 1 / 200000000

variable {F : Fd} {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {w : Fin 3 → ℝ}

lemma pf_lip (hF : FdOk F) {v w : Fin 3 → ℝ} (hv : v ∈ Box) (hw : w ∈ Box) {D : ℝ} (h : ∀ i, |v i - w i| ≤ D)
    (i : Fin 3) : |pf F v i - pf F w i| ≤ 1440 * D := by
  rw [mem_Box] at hv hw
  have h1 := row_lip (F.row i) (hv 0) (hv 1) (hv 2) (hw 0) (hw 1) (hw 2) (h 0) (h 1) (h 2)
  have hD : 0 ≤ D := (abs_nonneg _).trans (h 0)
  simp only [pf]
  rw [← sub_div, abs_div, abs_of_pos hF.d, div_le_iff₀ hF.d]
  refine h1.trans ?_
  have := hF.s i
  calc ((F.row i).sz : ℝ) * (16 * D) ≤ 90 * F.d * (16 * D) := by gcongr
    _ = _ := by ring

lemma Nr.near (C : CF F Φ) (h : Nr F w) {t : ℝ} (ht : |t| ≤ rh) :
    Φ t w ∈ Box ∧ 1 / 25 ≤ cfld F (Φ t w) 0 ∧ ∀ i, |cfld F (Φ t w) i| ≤ 32 := by
  have hm : ∀ i, |Φ t w i - w i| ≤ 30 / 1000000 := by
    intro i
    have := C.move w 0 t i
    rw [C.F.zero, sub_zero] at this
    unfold rh at ht
    linarith
  have hw : w ∈ Box := mem_Box.2 fun i => ⟨by linarith [(h.b i).1], by linarith [(h.b i).2]⟩
  have hB : Φ t w ∈ Box := mem_Box.2 fun i => by
    have := abs_le.1 (hm i)
    exact ⟨by linarith [(h.b i).1], by linarith [(h.b i).2]⟩
  have hl := pf_lip C.o hB hw hm
  rw [cfld_eq hB]
  refine ⟨hB, ?_, fun i => ?_⟩
  · have := abs_le.1 (hl 0); linarith [h.s]
  · have h1 := abs_le.1 (hl i); have h2 := abs_le.1 (h.m i)
    exact abs_le.2 ⟨by linarith, by linarith⟩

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

lemma Nr.mono (C : CF F Φ) (h : Nr F w) {s t : ℝ} (hs : |s| ≤ rh) (ht : |t| ≤ rh) :
    |t - s| ≤ 25 * |Φ t w 0 - Φ s w 0| := by
  have key : ∀ s t, |s| ≤ rh → |t| ≤ rh → s ≤ t → t - s ≤ 25 * (Φ t w 0 - Φ s w 0) := by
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

lemma Nr.cross (C : CF F Φ) (h : Nr F w) : ∃ t, |t| ≤ 25 * |w 0 - 1| ∧ |t| ≤ rh ∧ Φ t w 0 = 1 := by
  have hx := h.x
  set e := |w 0 - 1| with he
  have he0 : 0 ≤ e := abs_nonneg _
  have her : 25 * e ≤ rh := by unfold rh; linarith
  have a1 : |25 * e| ≤ rh := by rw [abs_of_nonneg (by linarith)]; exact her
  have a2 : |-(25 * e)| ≤ rh := by rw [abs_neg]; exact a1
  have a0 : |(0 : ℝ)| ≤ rh := by unfold rh; norm_num
  have b1 := slope_ge (fun t => C.comp w t 0) (fun t ht => (h.near C ht).2.1) a0 a1 (by linarith)
  have b2 := slope_ge (fun t => C.comp w t 0) (fun t ht => (h.near C ht).2.1) a2 a0 (by linarith)
  rw [C.F.zero] at b1 b2
  have hc : Continuous fun t => Φ t w 0 :=
    continuous_iff_continuousAt.2 fun t => (C.comp w t 0).continuousAt
  have h1 := abs_le.1 (le_of_eq he.symm)
  obtain ⟨t, ht, h2⟩ := intermediate_value_Icc (show -(25 * e) ≤ 25 * e by linarith) hc.continuousOn
    (show (1 : ℝ) ∈ Icc _ _ from ⟨by linarith, by linarith⟩)
  exact ⟨t, abs_le.2 ht, (abs_le.2 ht).trans her, h2⟩

lemma Nr.shift (C : CF F Φ) (h : Nr F w) {t : ℝ} (ht : |t| ≤ rh) (i : Fin 3) :
    |Φ t w i - w i| ≤ 32 * |t| := by
  have a0 : |(0 : ℝ)| ≤ rh := by unfold rh; norm_num
  have := (convex_Icc (-rh) rh).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun τ => Φ τ w i) (C := 32) (fun x _ => (C.comp w x i).hasDerivWithinAt)
    (fun x hx => (h.near C (abs_le.2 hx)).2.2 i) (abs_le.1 a0) (abs_le.1 ht)
  simpa [C.F.zero] using this

/-- the small correction which brings `w` exactly to the section -/
noncomputable def th (Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (w : Fin 3 → ℝ) : ℝ :=
  open Classical in if h : ∃ t, |t| ≤ rh ∧ Φ t w 0 = 1 then h.choose else 0

lemma th_spec (C : CF F Φ) (h : Nr F w) : |th Φ w| ≤ 25 * |w 0 - 1| ∧ |th Φ w| ≤ rh ∧ Φ (th Φ w) w 0 = 1 := by
  obtain ⟨t, h1, h2, h3⟩ := h.cross C
  have hex : ∃ t, |t| ≤ rh ∧ Φ t w 0 = 1 := ⟨t, h2, h3⟩
  have hs : |th Φ w| ≤ rh ∧ Φ (th Φ w) w 0 = 1 := by
    unfold th; rw [dif_pos hex]; exact hex.choose_spec
  have := h.mono C hs.1 h2
  rw [h3, hs.2, sub_self, abs_zero, mul_zero] at this
  have h4 : t = th Φ w := sub_eq_zero.1 (abs_nonpos_iff.1 this)
  exact ⟨h4 ▸ h1, hs⟩

lemma th_cont (C : CF F Φ) {Y : Type*} [TopologicalSpace Y] {A : Set Y} {f : Y → Fin 3 → ℝ}
    (hf : ContinuousOn f A) (h : ∀ y ∈ A, Nr F (f y)) : ContinuousOn (fun y => th Φ (f y)) A := by
  intro y0 hy0
  have h0 := th_spec C (h y0 hy0)
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  have hg : ContinuousOn (fun y => 25 * |1 - Φ (th Φ (f y0)) (f y) 0|) A := by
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

lemma lohi (hc : CfgOk c) (hs : Sq s) {r M : ℤ} {D J : ℕ} {v : ℝ} (h : okx c.w c.m c.UU r = true)
    (hr : Rp (c.p0 hc s hs) D J M r v) (hM : 8 * M ≤ 2 ^ c.w) : (lo c r : ℝ) ≤ v ∧ v ≤ hi c r := by
  have a := abs_le.1 (Cfg.uu_cen hc hs h hr hM)
  unfold lo hi
  push_cast
  exact ⟨by linarith [a.1], by linarith [a.2]⟩

/-- rough bounds for the coordinates and the field on the section -/
structure BD (F : Fd) (Q y z : ℝ) : Prop where
  hy : Q / 50 ≤ y ∧ y ≤ 78 / 10 * Q
  hz : Q / 50 ≤ z ∧ z ≤ 78 / 10 * Q
  s : 1 / 10 * (F.d * (Q * Q)) ≤ (F.row 0).hom Q Q y z
  m : ∀ i, |(F.row i).hom Q Q y z| ≤ 30 * (F.d * (Q * Q))

lemma bnd_sound {F : Fd} (hc : CfgOk c) (hs : Sq s) {y z : ℤ} (h : bnd F c y z = true) :
    BD F (2 ^ c.q) (c.val s y) (c.val s z) := by
  simp only [bnd, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hy, hz⟩, oy⟩, oz⟩, ⟨o0, o1⟩, o2⟩, hM⟩, ⟨⟨y1, y2⟩, z1⟩, z2⟩, a1, a2⟩, b1, b2⟩, c1, c2⟩ := h
  have hD := hc.D; have hJ := hc.J
  have ny : (0 : ℤ) ≤ nv c.w c.V y := by positivity
  have nz : (0 : ℤ) ≤ nv c.w c.V z := by positivity
  have hQ0 : (0 : ℤ) ≤ 2 ^ c.q := by positivity
  generalize hMM : (nv c.w c.V y : ℤ) + nv c.w c.V z + 2 ^ c.q = M at *
  have hS0 : (0 : ℤ) ≤ (F.S : ℤ) * ((M + 2 ^ c.q) * (M + 2 ^ c.q)) := mul_nonneg (by positivity) (mul_self_nonneg _)
  have hM0 : 0 ≤ M := by linarith
  have rQ : Rp (c.p0 hc s hs) c.D c.J M (2 ^ c.q) (2 ^ c.q : ℝ) := by
    have := (Rp.const (c.p0 hc s hs) (2 ^ c.q)).mono (D' := c.D) (J' := c.J) (M' := M) (Nat.zero_le _)
      (Nat.zero_le _) (by rw [abs_of_nonneg hQ0]; linarith)
    push_cast at this; exact this
  have ry := (Cfg.rv hc hs hy).mono (M' := M) le_rfl le_rfl (by linarith)
  have rz := (Cfg.rv hc hs hz).mono (M' := M) le_rfl le_rfl (by linarith)
  have hr : ∀ i : Fin 3, okx c.w c.m c.UU ((F.row i).sec (2 ^ c.q) y z) = true →
      (lo c ((F.row i).sec (2 ^ c.q) y z) : ℝ) ≤ (F.row i).hom (2 ^ c.q) (2 ^ c.q) (c.val s y) (c.val s z) ∧
      (F.row i).hom (2 ^ c.q) (2 ^ c.q) (c.val s y) (c.val s z) ≤ hi c ((F.row i).sec (2 ^ c.q) y z) := by
    intro i ho
    have h1 := rQ.row (F.row i) hQ0 ry rz (by show c.D + c.D < c.a; omega) (by show c.J + c.J < c.b; omega)
    have k1 : ((F.row i).sz : ℤ) ≤ F.S := by exact_mod_cast F.S_le i
    have k2 : ((F.row i).sz : ℤ) * ((M + 2 ^ c.q) * (M + 2 ^ c.q)) ≤
        (F.S : ℤ) * ((M + 2 ^ c.q) * (M + 2 ^ c.q)) := by gcongr
    have h2 := lohi hc hs ho h1 (by linarith)
    push_cast at h2
    exact h2
  have r0 := hr 0 o0
  have r1 := hr 1 o1
  have r2 := hr 2 o2
  have ly := lohi hc hs oy ry (by linarith)
  have lz := lohi hc hs oz rz (by linarith)
  have c' : ∀ {a b : ℤ}, a ≤ b → (a : ℝ) ≤ b := fun h => by exact_mod_cast h
  have y1 := c' y1; have y2 := c' y2; have z1 := c' z1; have z2 := c' z2
  have a1 := c' a1; have a2 := c' a2; have b1 := c' b1; have b2 := c' b2; have c1 := c' c1; have c2 := c' c2
  change ((_ : ℤ) : ℝ) ≤ ((100 * lo c ((F.row 0).sec (2 ^ c.q) y z) : ℤ) : ℝ) at a1
  change ((hi c ((F.row 0).sec (2 ^ c.q) y z) : ℤ) : ℝ) ≤ _ at a2
  change _ ≤ ((lo c ((F.row 1).sec (2 ^ c.q) y z) : ℤ) : ℝ) at b1
  change ((hi c ((F.row 1).sec (2 ^ c.q) y z) : ℤ) : ℝ) ≤ _ at b2
  change _ ≤ ((lo c ((F.row 2).sec (2 ^ c.q) y z) : ℤ) : ℝ) at c1
  change ((hi c ((F.row 2).sec (2 ^ c.q) y z) : ℤ) : ℝ) ≤ _ at c2
  push_cast at y1 y2 z1 z2 a1 a2 b1 b2 c1 c2
  have hDn : (0 : ℝ) ≤ F.d * (2 ^ c.q * 2 ^ c.q) := by positivity
  refine ⟨⟨by linarith [ly.1], by linarith [ly.2]⟩, ⟨by linarith [lz.1], by linarith [lz.2]⟩, by linarith [r0.1], fun i => ?_⟩
  fin_cases i
  · show |(F.row 0).hom _ _ _ _| ≤ _
    exact abs_le.2 ⟨by linarith [r0.1], by linarith [r0.2]⟩
  · show |(F.row 1).hom _ _ _ _| ≤ _
    exact abs_le.2 ⟨by linarith [r1.1], by linarith [r1.2]⟩
  · show |(F.row 2).hom _ _ _ _| ≤ _
    exact abs_le.2 ⟨by linarith [r2.1], by linarith [r2.2]⟩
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
structure Ini (F : Fd) (c : Cfg) (b : Bx) (S : St) : Prop where
  hc : CfgOk c
  r : 0 < (b.rI : ℝ)
  d : 0 < (b.dI : ℝ)
  vx : ∀ s, Sq s → c.val s S.x = Q c
  vy : ∀ s, Sq s → c.val s S.y = b.cI + b.rI * s.1
  vz : ∀ s, Sq s → c.val s S.z = c.v0 (b.z' c S) s.1 + b.dI * s.2
  vz' : ∀ s, Sq s → c.val s (b.z' c S) = c.v0 (b.z' c S) s.1
  bd : ∀ s, Sq s → BD F (2 ^ c.q) (c.val s S.y) (c.val s S.z)

lemma ini_of {F : Fd} {c : Cfg} {b : Bx} {S : St} (hc : CfgOk c) (h : iniOk F c b S = true) : Ini F c b S := by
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

variable {F : Fd} {c : Cfg} {b : Bx} {S : St} {s : ℝ × ℝ}

lemma inv_chart (I : Ini F c b S) (s : ℝ × ℝ) : inv c b S (chart c b S s) = s := by
  have h1 := Q_pos c; have h2 := I.r; have h3 := I.d
  have e : (Q c * ((b.cI + b.rI * s.1) / Q c) - b.cI) / b.rI = s.1 := by field_simp; ring
  ext
  · simp only [inv, chart, Matrix.cons_val_one, Matrix.cons_val_zero, e]
  · simp only [inv, chart, Matrix.cons_val, e]
    field_simp; ring

lemma chart_inv (I : Ini F c b S) {p : Fin 3 → ℝ} (hp : p 0 = 1) : chart c b S (inv c b S p) = p := by
  have h1 := Q_pos c; have h2 := I.r; have h3 := I.d
  ext i
  fin_cases i
  · simp [chart, hp]
  · simp only [inv, chart, Fin.mk_one, Matrix.cons_val]; field_simp; ring
  · simp only [inv, chart, Fin.reduceFinMk, Matrix.cons_val]; field_simp; ring

lemma chart_vals (I : Ini F c b S) (hs : Sq s) : chart c b S s 0 = 1 ∧
    2 ^ c.q * chart c b S s 1 = c.val s S.y ∧ 2 ^ c.q * chart c b S s 2 = c.val s S.z := by
  have h1 := Q_pos c
  rw [I.vy s hs, I.vz s hs]
  refine ⟨rfl, ?_, ?_⟩
  · simp only [chart, Matrix.cons_val]; unfold Q at *; field_simp
  · simp only [chart, Matrix.cons_val]; unfold Q at *; field_simp

/-- from enclosures to closeness to the section -/
lemma nr_of {F : Fd} (hF : FdOk F) {c : Cfg} {w : Fin 3 → ℝ} {y z e : ℝ} (hx : |w 0 - 1| ≤ 2 / 10000000000)
    (b1 : BD F (2 ^ c.q) y z)
    (hy : |2 ^ c.q * w 1 - y| ≤ e) (hz : |2 ^ c.q * w 2 - z| ≤ e) (he : 1000000000 * e ≤ 2 ^ c.q) : Nr F w := by
  have hQ : (0 : ℝ) < 2 ^ c.q := by positivity
  generalize (2 : ℝ) ^ c.q = q at *
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := b1
  have a0 := abs_le.1 hx
  have a1 := abs_le.1 hy
  have a2 := abs_le.1 hz
  have hb : ∀ i, 1 / 100 ≤ w i ∧ w i ≤ 79 / 10 := by
    intro i
    fin_cases i
    · constructor <;> simp only [Fin.zero_eta] <;> linarith
    · constructor <;> refine le_of_mul_le_mul_left ?_ hQ <;> simp only [Fin.mk_one] <;> linarith
    · constructor <;> refine le_of_mul_le_mul_left ?_ hQ <;> simp only [Fin.reduceFinMk] <;> linarith
  have hw : w ∈ Box := mem_Box.2 fun i => ⟨by linarith [(hb i).1], by linarith [(hb i).2]⟩
  have qy : q * (y / q) = y := by field_simp
  have qz : q * (z / q) = z := by field_simp
  have hu : (![1, y / q, z / q] : Fin 3 → ℝ) ∈ Box := by
    refine mem_Box.2 fun i => ?_
    fin_cases i
    · show (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 8
      norm_num
    · show 0 ≤ y / q ∧ y / q ≤ 8
      constructor <;> refine le_of_mul_le_mul_left ?_ hQ <;> rw [qy] <;> linarith
    · show 0 ≤ z / q ∧ z / q ≤ 8
      constructor <;> refine le_of_mul_le_mul_left ?_ hQ <;> rw [qz] <;> linarith
  have hl := pf_lip hF hw hu (D := 2 / 1000000000) (fun i => by
    fin_cases i
    · exact hx.trans (by norm_num)
    · show |w 1 - y / q| ≤ _
      refine le_of_mul_le_mul_left ?_ hQ
      rw [← abs_of_pos hQ, ← abs_mul, abs_of_pos hQ, mul_sub, qy]; linarith
    · show |w 2 - z / q| ≤ _
      refine le_of_mul_le_mul_left ?_ hQ
      rw [← abs_of_pos hQ, ← abs_mul, abs_of_pos hQ, mul_sub, qz]; linarith)
  have hd := hF.d
  have hv : ∀ i, F.d * (q * q) * pf F ![1, y / q, z / q] i = (F.row i).hom q q y z := by
    intro i
    simp only [pf, Row.ev, Row.hom, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp
    try ring
  have hD : 0 < F.d * (q * q) := by positivity
  refine ⟨hx.trans (by norm_num), hb, ?_, fun i => ?_⟩
  · have k1 : 1 / 10 ≤ pf F ![1, y / q, z / q] 0 := by
      refine le_of_mul_le_mul_left ?_ hD
      rw [hv]; linarith
    linarith [(abs_le.1 (hl 0)).1]
  · have k1 : |pf F ![1, y / q, z / q] i| ≤ 30 := by
      refine le_of_mul_le_mul_left ?_ hD
      rw [← abs_of_pos hD, ← abs_mul, abs_of_pos hD, hv]; linarith [h6 i]
    have k2 := abs_le.1 k1
    have k3 := abs_le.1 (hl i)
    exact abs_le.2 ⟨by linarith, by linarith⟩

lemma chart_nr (hF : FdOk F) (I : Ini F c b S) (hs : Sq s) : Nr F (chart c b S s) := by
  obtain ⟨h0, h1, h2⟩ := chart_vals I hs
  exact nr_of hF (e := 0) (by rw [h0]; norm_num) (I.bd s hs) (by rw [h1]; simp) (by rw [h2]; simp)
    (by simp)

lemma chart_nonneg (hF : FdOk F) (I : Ini F c b S) (hs : Sq s) (i : Fin 3) : 0 ≤ chart c b S s i := by
  have h := chart_nr hF I hs
  linarith [(h.b i).1]

lemma chart_enc {Φ} (C : CF F Φ) (I : Ini F c b S) (hs : Sq s) : Enc c Φ (chart c b S s) s S 0 := by
  obtain ⟨h0, h1, h2⟩ := chart_vals I hs
  refine ⟨?_, ?_, ?_⟩ <;> rw [C.F.zero]
  · rw [h0, I.vx s hs]; simp [Q]
  · rw [h1]; simp
  · rw [h2]; simp

/-- a run together with its end facts -/
structure Fin' (F : Fd) (c : Cfg) (b : Bx) (S S' : St) (T : ℝ × ℝ → ℝ) (g : Crv) (B0 d ex : ℝ) : Prop where
  I : Ini F c b S
  G : Good F c S S' T
  hh : (1 : ℝ) / 1000000 ≤ 2 ^ 20 / 2 ^ c.h
  x : ∀ s, Sq s → |c.val s S'.x - 2 ^ c.q| + S'.e1 ≤ ex
  exb : 5000000000 * ex ≤ 2 ^ c.q
  e2 : 1000000000 * (S'.e2 : ℝ) ≤ 2 ^ c.q
  e3 : 1000000000 * (S'.e3 : ℝ) ≤ 2 ^ c.q
  bd : ∀ s, Sq s → BD F (2 ^ c.q) (c.val s S'.y) (c.val s S'.z)
  st : ∃ r : ℝ, (∀ s, Sq s → |c.val s S'.z - gam g (2 ^ c.q) (c.val s S'.y)| ≤ r ∧
      |g.k * (c.val s S'.y - g.C) / 2 ^ c.q| ≤ 2) ∧
      r + S'.e3 + 800 * ex + (lp g.G).2 * g.k * (S'.e2 + 800 * ex) / 2 ^ c.q + B0 ≤ d

lemma fin_of {F : Fd} {c : Cfg} {b : Bx} {S S' : St} {T : ℝ × ℝ → ℝ} {g : Crv} {B0 d : ℕ} (I : Ini F c b S)
    (G : Good F c S S' T) (hh : 2 ^ c.h ≤ 2 ^ 20 * 1000000) (h : finOk F c S' g B0 d = true) :
    Fin' F c b S S' T g B0 d (exn c S') := by
  have hc := I.hc
  simp only [finOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h10⟩ := h
  refine ⟨I, G, ?_, ?_, by exact_mod_cast h6, by exact_mod_cast h7, by exact_mod_cast h8,
    fun s hs => bnd_sound hc hs h5, ⟨(strip c g S'.y S'.z).1, fun s hs => strip_sound hc hs h4, ?_⟩⟩
  · rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have : (2 : ℝ) ^ c.h ≤ 2 ^ 20 * 1000000 := by exact_mod_cast hh
    linarith
  · intro s hs
    have := Cfg.uu_abs hc hs h2 ((Cfg.rv hc hs h1).sub ((Rp.const _ (2 ^ c.q)).mono (Nat.zero_le _)
      (Nat.zero_le _) le_rfl)) (by rwa [abs_of_nonneg (by positivity)])
    unfold exn
    push_cast at this ⊢
    linarith
  · have hQ : (0 : ℝ) < 2 ^ c.q := by positivity
    generalize exn c S' = ex at *
    have a1 : ((lp g.G).2 : ℝ) * g.k * (S'.e2 + 800 * ex) / 2 ^ c.q ≤
        (((lp g.G).2 * g.k * (S'.e2 + 800 * ex)) / 2 ^ c.q : ℕ) + 1 := by
      rw [div_le_iff₀ hQ]
      have k3 := Nat.lt_div_mul_add (a := (lp g.G).2 * g.k * (S'.e2 + 800 * ex))
        (b := 2 ^ c.q) (by positivity)
      have k4 : (((lp g.G).2 * g.k * (S'.e2 + 800 * ex) : ℕ) : ℝ) ≤
        (((lp g.G).2 * g.k * (S'.e2 + 800 * ex) / 2 ^ c.q * 2 ^ c.q + 2 ^ c.q : ℕ) : ℝ) := by
          exact_mod_cast k3.le
      push_cast at k4 ⊢
      linarith
    have h10' : (((strip c g S'.y S'.z).1 + S'.e3 + 800 * ex +
      ((lp g.G).2 * g.k * (S'.e2 + 800 * ex)) / 2 ^ c.q + 1 + B0 : ℕ) : ℝ) ≤ d := by
      exact_mod_cast h10
    push_cast at h10' a1 ⊢
    linarith

/-- the return time as a function on phase space -/
noncomputable def tm (Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (c : Cfg) (b : Bx) (S : St) (T : ℝ × ℝ → ℝ)
    (s : ℝ × ℝ) : ℝ := T s + th Φ (Φ (T s) (chart c b S s))

section
variable {S' : St} {T : ℝ × ℝ → ℝ} {g : Crv} {B0 d ex : ℝ} {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)}

lemma Fin'.arr (R : Fin' F c b S S' T g B0 d ex) (C : CF F Φ) (hs : Sq s) :
    Enc c Φ (chart c b S s) s S' (T s) ∧ 1 / 1000000 ≤ T s ∧
    (∀ σ ∈ Icc 0 (T s), Φ σ (chart c b S s) ∈ Box) ∧
    2 ^ c.q * |Φ (T s) (chart c b S s) 0 - 1| ≤ ex ∧ Nr F (Φ (T s) (chart c b S s)) := by
  obtain ⟨h1, h2, h3⟩ := R.G.2 Φ C s hs _ (chart_nonneg C.o R.I hs) 0 le_rfl (chart_enc C R.I hs)
  rw [zero_add] at h3
  have hQ : (0 : ℝ) < 2 ^ c.q := by positivity
  have h4 : 2 ^ c.q * |Φ (T s) (chart c b S s) 0 - 1| ≤ ex := by
    refine le_trans ?_ (R.x s hs)
    rw [← abs_of_pos hQ, ← abs_mul, abs_of_pos hQ]
    rw [show (2 : ℝ) ^ c.q * (Φ (T s) (chart c b S s) 0 - 1) = (c.val s S'.x - 2 ^ c.q) +
      (2 ^ c.q * Φ (T s) (chart c b S s) 0 - c.val s S'.x) by ring]
    exact (abs_add_le _ _).trans (by linarith [h3.x])
  have h5 : 1 / 1000000 ≤ T s := R.hh.trans h1
  refine ⟨h3, h5, fun σ hσ => by simpa using h2 σ hσ, h4, ?_⟩
  refine nr_of C.o (e := max S'.e2 S'.e3) ?_ (R.bd s hs) (h3.y.trans (le_max_left _ _))
    (h3.z.trans (le_max_right _ _)) ?_
  · refine le_of_mul_le_mul_left ?_ hQ
    have := R.exb
    linarith
  · rw [mul_max_of_nonneg _ _ (by norm_num)]
    exact max_le R.e2 R.e3

lemma Fin'.contT (R : Fin' F c b S S' T g B0 d ex) (C : CF F Φ) :
    ContinuousOn (tm Φ c b S T) {s | Sq s} := by
  have h1 : Continuous fun s => Φ (T s) (chart c b S s) := C.F.cont' R.G.1 (chart_cont c b S)
  exact R.G.1.continuousOn.add (th_cont C h1.continuousOn fun s hs => (R.arr C hs).2.2.2.2)

lemma Fin'.land (R : Fin' F c b S S' T g B0 d ex) (C : CF F Φ) (hs : Sq s) :
    0 < tm Φ c b S T s ∧ (∀ σ ∈ Icc 0 (tm Φ c b S T s), Φ σ (chart c b S s) ∈ Box) ∧
    Φ (tm Φ c b S T s) (chart c b S s) 0 = 1 ∧
    |2 ^ c.q * Φ (tm Φ c b S T s) (chart c b S s) 1 - c.val s S'.y| ≤ S'.e2 + 800 * ex ∧
    |2 ^ c.q * Φ (tm Φ c b S T s) (chart c b S s) 2 - c.val s S'.z| ≤ S'.e3 + 800 * ex := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := R.arr C hs
  obtain ⟨k1, k2, k3⟩ := th_spec C h5
  have hQ : (0 : ℝ) < 2 ^ c.q := by positivity
  have k4 := h5.shift C k2
  have k5 : ∀ i, 2 ^ c.q * abs (Φ (th Φ (Φ (T s) (chart c b S s))) (Φ (T s) (chart c b S s)) i - Φ (T s) (chart c b S s) i) ≤ 800 * ex := by
    intro i
    generalize Φ (T s) (chart c b S s) = w at *
    have a1 : |Φ (th Φ w) w i - w i| ≤ 800 * |w 0 - 1| := by linarith [k4 i]
    calc 2 ^ c.q * |Φ (th Φ w) w i - w i| ≤ 2 ^ c.q * (800 * |w 0 - 1|) := by gcongr
      _ = 800 * (2 ^ c.q * |w 0 - 1|) := by ring
      _ ≤ 800 * ex := by gcongr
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
    exact (abs_add_le _ _).trans (add_le_add ey (by rw [abs_mul, abs_of_pos hQ]; exact k5 1))
  · rw [hadd]
    have ez := h1.z
    generalize Φ (T s) (chart c b S s) = w at *
    rw [show 2 ^ c.q * Φ (th Φ w) w 2 - c.val s S'.z = (2 ^ c.q * w 2 - c.val s S'.z) +
      2 ^ c.q * (Φ (th Φ w) w 2 - w 2) by ring]
    exact (abs_add_le _ _).trans (add_le_add ez (by rw [abs_mul, abs_of_pos hQ]; exact k5 2))

/-- the return time on the starting box -/
noncomputable def rt (Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (c : Cfg) (b : Bx) (S : St) (T : ℝ × ℝ → ℝ)
    (p : Fin 3 → ℝ) : ℝ := tm Φ c b S T (inv c b S p)

def bset (c : Cfg) (b : Bx) (S : St) : Set (Fin 3 → ℝ) := chart c b S '' {s | Sq s}

lemma Fin'.pc (R : Fin' F c b S S' T g B0 d ex) (C : CF F Φ) :
    Pc Φ Box (fun p => p 0 - 1) rh (bset c b S) (rt Φ c b S T) where
  cpt := Sq_compact.image (chart_cont c b S)
  cont := (R.contT C).comp (inv_cont c b S).continuousOn (by
    rintro _ ⟨s, hs, rfl⟩
    rw [inv_chart R.I]; exact hs)
  pos := by
    rintro _ ⟨s, hs, rfl⟩
    unfold rt; rw [inv_chart R.I]; exact (R.land C hs).1
  seg := by
    rintro _ ⟨s, hs, rfl⟩
    unfold rt; rw [inv_chart R.I]; exact (R.land C hs).2.1
  h0 := by
    rintro _ ⟨s, hs, rfl⟩
    exact sub_self _
  tr := by
    rintro _ ⟨s, hs, rfl⟩ t ht h
    have := (chart_nr C.o R.I hs).mono C (s := 0) (by unfold rh; norm_num) ht
    rw [C.F.zero, sub_eq_zero.1 h, show chart c b S s 0 = 1 from rfl, sub_self, abs_zero, mul_zero,
      sub_zero] at this
    exact abs_nonpos_iff.1 this

/-- a run links its starting box to a target box -/
lemma Fin'.link (R : Fin' F c b S S' T g B0 d ex) (C : CF F Φ) {c' : Cfg} {b' : Bx} {S1 : St}
    (I' : Ini F c' b' S1) (hq : c'.q = c.q) (hd : d ≤ b'.dI)
    (hB : ∀ s, Sq s → |c'.val s (b'.z' c' S1) - gam g (2 ^ c'.q) (c'.val s S1.y)| ≤ B0 ∧
      |g.k * (c'.val s S1.y - g.C) / 2 ^ c'.q| ≤ 2)
    (hcov : (∀ s, Sq s → (s.1 = -1 → c.val s S'.y + (S'.e2 + 800 * ex) ≤ b'.cI - b'.rI) ∧
        (s.1 = 1 → b'.cI + b'.rI ≤ c.val s S'.y - (S'.e2 + 800 * ex))) ∨
      (∀ s, Sq s → (s.1 = 1 → c.val s S'.y + (S'.e2 + 800 * ex) ≤ b'.cI - b'.rI) ∧
        (s.1 = -1 → b'.cI + b'.rI ≤ c.val s S'.y - (S'.e2 + 800 * ex)))) :
    Link Φ (chart c b S) (chart c' b' S1) (bset c b S) (rt Φ c b S T) := by
  have hQ : (0 : ℝ) < 2 ^ c.q := by positivity
  have hQ' : Q c' = 2 ^ c.q := by unfold Q; rw [hq]
  have hr := I'.r
  have hdI := I'.d
  have e1 : |(-1 : ℝ)| ≤ 1 := by norm_num
  have e2 : |(1 : ℝ)| ≤ 1 := by norm_num
  have hhi : ∀ s, Sq s → b'.cI + b'.rI ≤ c.val s S'.y - (S'.e2 + 800 * ex) →
      1 ≤ (inv c' b' S1 (Φ (tm Φ c b S T s) (chart c b S s))).1 := by
    intro s hs h
    have := abs_le.1 (R.land C hs).2.2.2.1
    simp only [inv, hQ']
    rw [le_div_iff₀ hr]
    linarith
  have hlo : ∀ s, Sq s → c.val s S'.y + (S'.e2 + 800 * ex) ≤ b'.cI - b'.rI →
      (inv c' b' S1 (Φ (tm Φ c b S T s) (chart c b S s))).1 ≤ -1 := by
    intro s hs h
    have := abs_le.1 (R.land C hs).2.2.2.1
    simp only [inv, hQ']
    rw [div_le_iff₀ hr]
    linarith
  refine link_of_map (fun s => inv c' b' S1 (Φ (tm Φ c b S T s) (chart c b S s))) ?_ ?_ ?_ ?_
  · exact (inv_cont c' b' S1).comp_continuousOn
      (C.F.contOn (R.contT C) (chart_cont c b S).continuousOn)
  · exact fun s h1 h2 => ⟨s, ⟨h1, h2⟩, rfl⟩
  · intro s h1 h2 h3
    have hs : Sq s := ⟨h1, h2⟩
    obtain ⟨-, -, l0, l1, l2⟩ := R.land C hs
    refine ⟨?_, by unfold rt; rw [inv_chart R.I]; exact (chart_inv I' l0).symm⟩
    obtain ⟨r, st, hsum⟩ := R.st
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
    have hE : (0 : ℝ) ≤ S'.e2 + 800 * ex := (abs_nonneg _).trans l1
    have L1 : |gam g (2 ^ c.q) (2 ^ c.q * p 1) - gam g (2 ^ c.q) (c.val s S'.y)| ≤
        (lp g.G).2 * g.k * (S'.e2 + 800 * ex) / 2 ^ c.q := by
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
theorem link_of {F : Fd} {Φ} (C : CF F Φ) {c c' : Cfg} {b b' : Bx} {S S' S1 : St} {g : Crv} {B0 : ℕ} (hc : cfgOk c = true)
    (hc' : cfgOk c' = true) (h1 : iniOk F c b S = true) (h2 : iniOk F c' b' S1 = true) (hq : c'.q = c.q)
    (hh : 2 ^ c.h ≤ 2 ^ 20 * 1000000) {T : ℝ × ℝ → ℝ} (hG : Good F c S S' T) (h3 : finOk F c S' g B0 b'.dI = true)
    (h4 : cmpt c' b' S1 g B0 = true) (h5 : cov c S' b' = true) :
    Link Φ (chart c b S) (chart c' b' S1) (bset c b S) (rt Φ c b S T) := by
  have hC := cfgOk_spec hc
  have hC' := cfgOk_spec hc'
  have I := ini_of hC h1
  have I' := ini_of hC' h2
  have R := fin_of I hG hh h3
  refine R.link C I' hq le_rfl ?_ ?_
  · intro s hs
    simp only [cmpt, Bool.and_eq_true, decide_eq_true_eq] at h4
    have := strip_sound hC' hs h4.1
    exact ⟨this.1.trans (by exact_mod_cast h4.2), this.2⟩
  · simp only [cov, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h5
    obtain ⟨⟨k1, k2⟩, h5⟩ := h5
    have mg : (S'.e2 + 800 * (exn c S' : ℝ)) ≤ ((S'.e2 + 800 * exn c S' : ℤ) : ℝ) := by
      push_cast; exact le_rfl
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
open Set

/-- one run of the chain, with everything that is checked by computation -/
structure RunOk (F : Fd) (c : Cfg) (b : Bx) (S S' : St) : Prop where
  k : cfgOk c = true
  i : iniOk F c b S = true
  h : 2 ^ c.h ≤ 2 ^ 20 * 1000000
  g : Goes F c S S'

/-- arrow between two boxes -/
structure ArOk (F : Fd) (c : Cfg) (S' : St) (c' : Cfg) (b' : Bx) (S1 : St) (g : Crv) (B0 : ℕ) : Prop where
  q : c'.q = c.q
  f : finOk F c S' g B0 b'.dI = true
  m : cmpt c' b' S1 g B0 = true
  v : cov c S' b' = true

lemma pc_of {F : Fd} {Φ} (C : CF F Φ) {c : Cfg} {b : Bx} {S S' : St} (R : RunOk F c b S S') {T : ℝ × ℝ → ℝ}
    (hT : Good F c S S' T) {g : Crv} {B0 d : ℕ} (f : finOk F c S' g B0 d = true) :
    Pc Φ Box (fun p => p 0 - 1) rh (bset c b S) (rt Φ c b S T) :=
  (fin_of (ini_of (cfgOk_spec R.k) R.i) hT R.h f).pc C

lemma disj_of {F : Fd} {c c' : Cfg} {b b' : Bx} {S S1 : St} (I : Ini F c b S) (I' : Ini F c' b' S1) (hq : c'.q = c.q)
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

/-- the chain `A → {A, B}`, `B → B' → {A, B}` -/
theorem ent_of {F : Fd} {Φ} (C : CF F Φ) {cA cB cD : Cfg} {bA bB bD : Bx} {sA sB sD eA eB eD : St} {gH gD : Crv}
    {B0 : ℕ} (A : RunOk F cA bA sA eA) (B : RunOk F cB bB sB eB) (D : RunOk F cD bD sD eD)
    (l1 : ArOk F cA eA cA bA sA gH B0) (l2 : ArOk F cA eA cB bB sB gH B0)
    (l3 : ArOk F cB eB cD bD sD gD B0) (l4 : ArOk F cD eD cA bA sA gH B0) (l5 : ArOk F cD eD cB bB sB gH B0)
    (hq : cB.q = cA.q) (hd : (bA.cI + bA.rI < bB.cI - bB.rI) ∨ (bB.cI + bB.rI < bA.cI - bA.rI)) :
    0 < Dynamics.coverEntropy (Φ 1) (Kinv Φ Box) := by
  obtain ⟨T1, g1⟩ := A.g
  obtain ⟨T2, g2⟩ := B.g
  obtain ⟨T3, g3⟩ := D.g
  have pB := (pc_of C B g2 l3.f).comp C.F (pc_of C D g3 l4.f)
  have hdis : Disjoint (bset cA bA sA) (bset cB bB sB) := by
    rcases hd with hd | hd
    · exact disj_of (ini_of (cfgOk_spec A.k) A.i) (ini_of (cfgOk_spec B.k) B.i) hq hd
    · exact (disj_of (ini_of (cfgOk_spec B.k) B.i) (ini_of (cfgOk_spec A.k) A.i) hq.symm hd).symm
  have m1 := link_of C A.k A.k A.i A.i l1.q A.h g1 l1.f l1.m l1.v
  have m2 := link_of C A.k B.k A.i B.i l2.q A.h g1 l2.f l2.m l2.v
  have m3 := (link_of C B.k D.k B.i D.i l3.q B.h g2 l3.f l3.m l3.v).comp C.F
    (link_of C D.k A.k D.i A.i l4.q D.h g3 l4.f l4.m l4.v)
  have m4 := (link_of C B.k D.k B.i D.i l3.q B.h g2 l3.f l3.m l3.v).comp C.F
    (link_of C D.k B.k D.i B.i l5.q D.h g3 l5.f l5.m l5.v)
  exact two_ent C.F isCompact_Icc (by unfold rh; norm_num) (pc_of C A g1 l1.f) pB
    (hdis.mono_right (fun p hp => hp.1)) m1 m2 m3 m4

/-- the chain `A → {A, B}`, `B → D → E → {A, B}` -/
theorem ent4_of {F : Fd} {Φ} (C : CF F Φ) {cA cB cD cE : Cfg} {bA bB bD bE : Bx} {sA sB sD sE eA eB eD eE : St}
    {gH gD gE : Crv} {B0 : ℕ} (A : RunOk F cA bA sA eA) (B : RunOk F cB bB sB eB) (D : RunOk F cD bD sD eD)
    (E : RunOk F cE bE sE eE)
    (l1 : ArOk F cA eA cA bA sA gH B0) (l2 : ArOk F cA eA cB bB sB gH B0)
    (l3 : ArOk F cB eB cD bD sD gD B0) (l4 : ArOk F cD eD cE bE sE gE B0)
    (l5 : ArOk F cE eE cA bA sA gH B0) (l6 : ArOk F cE eE cB bB sB gH B0)
    (hq : cB.q = cA.q) (hd : (bA.cI + bA.rI < bB.cI - bB.rI) ∨ (bB.cI + bB.rI < bA.cI - bA.rI)) :
    0 < Dynamics.coverEntropy (Φ 1) (Kinv Φ Box) := by
  obtain ⟨T1, g1⟩ := A.g
  obtain ⟨T2, g2⟩ := B.g
  obtain ⟨T3, g3⟩ := D.g
  obtain ⟨T4, g4⟩ := E.g
  have pB := ((pc_of C B g2 l3.f).comp C.F (pc_of C D g3 l4.f)).comp C.F (pc_of C E g4 l5.f)
  have hdis : Disjoint (bset cA bA sA) (bset cB bB sB) := by
    rcases hd with hd | hd
    · exact disj_of (ini_of (cfgOk_spec A.k) A.i) (ini_of (cfgOk_spec B.k) B.i) hq hd
    · exact (disj_of (ini_of (cfgOk_spec B.k) B.i) (ini_of (cfgOk_spec A.k) A.i) hq.symm hd).symm
  have m1 := link_of C A.k A.k A.i A.i l1.q A.h g1 l1.f l1.m l1.v
  have m2 := link_of C A.k B.k A.i B.i l2.q A.h g1 l2.f l2.m l2.v
  have m0 := (link_of C B.k D.k B.i D.i l3.q B.h g2 l3.f l3.m l3.v).comp C.F
    (link_of C D.k E.k D.i E.i l4.q D.h g3 l4.f l4.m l4.v)
  exact two_ent C.F isCompact_Icc (by unfold rh; norm_num) (pc_of C A g1 l1.f) pB
    (hdis.mono_right (fun p hp => hp.1.1)) m1 m2
    (m0.comp C.F (link_of C E.k A.k E.i A.i l5.q E.h g4 l5.f l5.m l5.v))
    (m0.comp C.F (link_of C E.k B.k E.i B.i l6.q E.h g4 l6.f l6.m l6.v))

/-- the horseshoe `A → {A, B}`, `B → {A, B}` -/
theorem ent2_of {F : Fd} {Φ} (C : CF F Φ) {cA cB : Cfg} {bA bB : Bx} {sA sB eA eB : St}
    {gH : Crv} {B0 : ℕ} (A : RunOk F cA bA sA eA) (B : RunOk F cB bB sB eB)
    (l1 : ArOk F cA eA cA bA sA gH B0) (l2 : ArOk F cA eA cB bB sB gH B0)
    (l3 : ArOk F cB eB cA bA sA gH B0) (l4 : ArOk F cB eB cB bB sB gH B0)
    (hq : cB.q = cA.q) (hd : (bA.cI + bA.rI < bB.cI - bB.rI) ∨ (bB.cI + bB.rI < bA.cI - bA.rI)) :
    0 < Dynamics.coverEntropy (Φ 1) (Kinv Φ Box) := by
  obtain ⟨T1, g1⟩ := A.g
  obtain ⟨T2, g2⟩ := B.g
  have hdis : Disjoint (bset cA bA sA) (bset cB bB sB) := by
    rcases hd with hd | hd
    · exact disj_of (ini_of (cfgOk_spec A.k) A.i) (ini_of (cfgOk_spec B.k) B.i) hq hd
    · exact (disj_of (ini_of (cfgOk_spec B.k) B.i) (ini_of (cfgOk_spec A.k) A.i) hq.symm hd).symm
  exact two_ent C.F isCompact_Icc (by unfold rh; norm_num) (pc_of C A g1 l1.f) (pc_of C B g2 l3.f) hdis
    (link_of C A.k A.k A.i A.i l1.q A.h g1 l1.f l1.m l1.v)
    (link_of C A.k B.k A.i B.i l2.q A.h g1 l2.f l2.m l2.v)
    (link_of C B.k A.k B.i A.i l3.q B.h g2 l3.f l3.m l3.v)
    (link_of C B.k B.k B.i B.i l4.q B.h g2 l4.f l4.m l4.v)
end Chem

namespace Chem
open Set MvPolynomial

/-! the field as a system of polynomials -/

/-- exponents of the ten monomials -/
def en : Fin 10 → Fin 3 → ℕ := ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![2, 0, 0], ![1, 1, 0],
  ![1, 0, 1], ![0, 2, 0], ![0, 1, 1], ![0, 0, 2]]

noncomputable def em (m : Fin 10) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm (en m)

lemma em_apply (m : Fin 10) (j : Fin 3) : em m j = en m j := rfl

def Row.co (r : Row) : Fin 10 → ℤ :=
  ![r.c0, r.cx, r.cy, r.cz, r.cxx, r.cxy, r.cxz, r.cyy, r.cyz, r.czz]

/-- the polynomial system of `F` -/
noncomputable def sysP (F : Fd) (i : Fin 3) : MvPolynomial (Fin 3) ℝ :=
  ∑ m, monomial (em m) (((F.row i).co m : ℝ) / F.d)

lemma ev_mon (v : Fin 3 → ℝ) (m : Fin 10) (c : ℝ) : eval v (monomial (em m) c) = c * ∏ j, v j ^ en m j := by
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl

lemma sysP_eval (F : Fd) (v : Fin 3 → ℝ) (i : Fin 3) : eval v (sysP F i) = pf F v i := by
  rw [sysP, map_sum]
  simp only [ev_mon, pf, Row.ev, Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero]
  simp [Row.co, en]
  ring

lemma sysP_coeff (F : Fd) (i : Fin 3) (d : Fin 3 →₀ ℕ) :
    (sysP F i).coeff d = ∑ m, if em m = d then ((F.row i).co m : ℝ) / F.d else 0 := by
  classical
  simp only [sysP, coeff_sum, coeff_monomial]

lemma sysP_ne {F : Fd} {i : Fin 3} {d : Fin 3 →₀ ℕ} (h : (sysP F i).coeff d ≠ 0) :
    ∃ m, em m = d ∧ (F.row i).co m ≠ 0 := by
  rw [sysP_coeff] at h
  obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  by_cases h1 : em m = d
  · refine ⟨m, h1, fun h0 => hm ?_⟩
    simp [h1, h0]
  · simp [h1] at hm

lemma sysP_neg {F : Fd} {i : Fin 3} {d : Fin 3 →₀ ℕ} (h : (sysP F i).coeff d < 0) :
    ∃ m, em m = d ∧ (F.row i).co m < 0 := by
  by_contra hc
  push Not at hc
  refine absurd h (not_lt.2 ?_)
  rw [sysP_coeff]
  refine Finset.sum_nonneg fun m _ => ?_
  split_ifs with h1
  · have : (0 : ℝ) ≤ (F.row i).co m := by exact_mod_cast hc m h1
    positivity
  · exact le_rfl

lemma sysP_lt {F : Fd} {i : Fin 3} {d : Fin 3 →₀ ℕ} (h : (sysP F i).coeff d ≠ 0)
    (hn : ∀ m, em m = d → (F.row i).co m ≤ 0) : (sysP F i).coeff d < 0 := by
  refine lt_of_le_of_ne ?_ h
  rw [sysP_coeff]
  refine Finset.sum_nonpos fun m _ => ?_
  split_ifs with h1
  · have : ((F.row i).co m : ℝ) ≤ 0 := by exact_mod_cast hn m h1
    exact div_nonpos_of_nonpos_of_nonneg this (by positivity)
  · exact le_rfl

lemma em_sum (m : Fin 10) : ∑ j, em m j = ∑ j, en m j := rfl

lemma en_two (m : Fin 10) : ∑ j, en m j ≤ 2 := by revert m; decide

lemma sysP_c2 {F : Fd} (h : ∀ i m, ∑ j, en m j = 2 → (F.row i).co m ≤ 0) (i : Fin 3) (m : Fin 10)
    (hm : ∑ j, em m j = 2) : (F.row i).co m ≤ 0 := h i m hm

lemma sysP_c1 {F : Fd} (h : ∀ i m, (F.row i).co m ≠ 0 → ∑ j, en m j ≠ 1) (i : Fin 3) (d : Fin 3 →₀ ℕ)
    (hd : d ∈ (sysP F i).support) : ∑ j, d j ≠ 1 := by
  obtain ⟨m, rfl, hm⟩ := sysP_ne (mem_support_iff.1 hd)
  exact h i m hm

lemma sysP_cds {F : Fd} (h : ∀ i m, (F.row i).co m < 0 → 1 ≤ en m i) (i : Fin 3) (d : Fin 3 →₀ ℕ)
    (hd : (sysP F i).coeff d < 0) : 1 ≤ d i := by
  obtain ⟨m, rfl, hm⟩ := sysP_neg hd
  exact h i m hm

lemma sysP_deg {F : Fd} (i : Fin 3) (d : Fin 3 →₀ ℕ) (hd : d ∈ (sysP F i).support) : ∑ j, d j ≤ 2 := by
  obtain ⟨m, rfl, hm⟩ := sysP_ne (mem_support_iff.1 hd)
  exact en_two m

/-- the invariant set in the box, for the original field -/
lemma chaos_data {F : Fd} {Φ} (C : CF F Φ) : IsCompact (Kinv Φ Box) ∧ (∀ v ∈ Kinv Φ Box, ∀ i, 0 ≤ v i) ∧
    (∀ v ∈ Kinv Φ Box, Φ 0 v = v ∧ ∀ t, Φ t v ∈ Kinv Φ Box ∧
      HasDerivAt (fun τ => Φ τ v) (fun i => eval (Φ t v) (sysP F i)) t) := by
  have hB : IsCompact Box := isCompact_Icc
  have hK : ∀ v ∈ Kinv Φ Box, ∀ t, Φ t v ∈ Box := fun v hv t => hv t
  refine ⟨Kinv_compact C.F hB, fun v hv i => ?_, fun v hv => ⟨C.F.zero v, fun t => ⟨?_, ?_⟩⟩⟩
  · have := hK v hv 0
    rw [C.F.zero] at this
    exact (mem_Box.1 this i).1
  · intro s; rw [← C.F.add]; exact hv _
  · have h1 := C.der v t
    rw [cfld_eq (hK v hv t)] at h1
    have e : (fun i => eval (Φ t v) (sysP F i)) = pf F (Φ t v) := funext fun i => sysP_eval F _ i
    rw [e]; exact h1
set_option maxRecDepth 100000 in
def fd : Fd := ⟨1000,⟨0,-1254,1413,0,0,0,-102,0,0,0⟩,⟨1183,1365,27200,145,0,-29083,0,0,-616,0⟩,⟨0,0,0,42055,0,0,0,0,-42194,0⟩⟩
set_option maxRecDepth 100000 in
def cfgA : Cfg := ⟨256,67,9,232,96,39,24,26,3,14,2⟩
set_option maxRecDepth 100000 in
def bxA : Bx := ⟨102501435252815075242839900160,3188933541200292509644750848,1901475900342344150417408⟩
set_option maxRecDepth 100000 in
def ggA : Crv := ⟨107789915100656631296016544432,9,[25951944891783417839094857728,-12467883572243368925330407424,2972695976298821049626132480,-438323530275381509460328448,36226565031700038582009856,1482120920300930734227456,-1178407791965550027997184]⟩
set_option maxRecDepth 100000 in
def stA_0 : St := ⟨pk2 256 67 [[79228162514264337593543950336]],pk2 256 67 [[102501435252815075242839900160,3188933541200292509644750848]],pk2 256 67 [[34614454082834456604913110085,-5993082191653241277534839043,503326060167615614299152249,-24477245132393856581132186,437307908145394180536796,35741537698923280562536,-2662845507701434024895],[1901475900342344150417408]],0,0,256⟩
set_option maxRecDepth 100000 in
def stA_1 : St := ⟨pk2 256 67 [[85042851611922148407870954964,521917898153794054322363110,-16164897551812649906538609,1146779641931327069659376,-213106189022848476539840,22475494332218077514972,-4335317060053489226669,119088362699961710704,26882081345540364805,-31979434029139945580,7037497675600613263,-1535044591579529036,154739134678540824,5754046719068959,-1379740038008612,-253346110965825,52558364662599,526283745960,-1592137556825,632011007855,-119952251476,19116895247,-1405675005,-51226200,49719536,-7113678,282202],[-20024966774328577099659,1923609722827593856024,-154164823370222821907,11466699182204511595,-874017928448780349,-41921599888896788,23609603204661661,-6578260560941889,989278068042716,-84051041978202,-16769738407684,9243785071006,-2521903916754,476900570246,-59150166201,8057200546,-1253783434,174684221,-17577718,-158366,574155,-171179,32736,-4787,460,-69,-33],[-17841301318867310,3097913684433111,-345582379953298,34063430455559,-1917617334516,-220320435284,121428379963,-26798064706,3998712362,-164289671,-114580701,48349109,-11786492,1955790,-253633,29583,-3248,226,-35,-44,-31,-35,-34,-30,-35,-35,-32],[-17713398837,4180237311,-592627580,70173931,-5108235,-308640,256264,-64415,10808,-885,-225,68,-67,-26,-31,-37,-31,-37,-33,-30,-38,-27,-33,-28,-34,-36,-31]],pk2 256 67 [[82325882445019476288376290321,134263839332262635281087950,-24470423518787818021422325,3739030839061939912008435,1759035838942195744561435,24394468438718676710025,35762061329377635887473,4818626005425665593834,-482785722064983271140,374428317958699500651,-51704542442154715257,9474592496307426647,27463409877699908,-361443009632928141,7578458347951742,44828088508540,60683575114157,-27889032174472,3850104405425,-647375029467,-3678729604,12862263938,-5462393295,1003650944,-154441791,12833886,-344331],[5276742806020422262369,1917303242795608088448,-240664318710339858875,14239585755519000459,-6118155339253105288,963607241511609897,-230736871956078743,20179475794185064,-488876150838693,-1189048048992706,371429145208342,-87309916313521,12893609826810,-624611094558,-4903050442,3272925043,-1096795468,390938468,-89750481,17044279,-2215354,156728,28432,-12971,3222,-480,148],[-28027596258693861,7025829557559727,-913917977509913,86782357470903,-10977372295575,861598169900,-44943979376,-24359762881,7770989974,-1929957306,311611018,-29359879,-3931023,2830407,-618954,111171,-19860,3363,-335,109,80,82,90,75,73,87,67],[-48700237786,13005599546,-1918552875,216503089,-19246187,-185300,614949,-186733,36606,-4488,94,275,14,93,74,79,72,83,71,61,72,56,73,61,74,74,64]],pk2 256 67 [[6349326760218845227165189063,-2378467636870445671079181916,458930972232145655786772821,-60726823919575439800196571,6369806801089835114084516,-598455538089998572668380,59269222000239611481179,-6378571129308140281153,630369608490394376206,-12104820375099892216,-16478590398478499777,5913593746034597930,-1301643524838916321,196296236662997934,-22619016558312829,3337945074195228,-787269094805045,162957134605635,-21570931523494,270041750295,752129382395,-251382619272,52820696985,-8137006331,878757562,-47683671,-3199417],[364372440957138300206372,-77149624581167674147254,9561225671645981924721,-942666479838222069445,93998268143733258568,-9912334304607815143,1202724936237554952,-115301063714617835,6006296651392012,2420886767569171,-889917259586987,218028292406589,-34440158417332,2812025739602,-83960422366,34668589493,-12959144291,1516727278,181662713,-142802569,39956284,-7888896,1101707,-92782,-3114,2478,-472],[886159342785791513,-245172393580021654,39144367807857364,-4799010574432960,552478681099828,-58736248026912,5700301173334,-234229485331,-68575248922,28738889470,-6293789087,953948692,-52266799,-24607526,8675987,-1802843,328373,-58546,9735,-1440,96,-42,-50,-42,-41,-47,-33],[1701323639926,-588194368501,114520587477,-16771960864,2109779024,-219240674,14223663,1322753,-713136,159776,-21776,400,774,-352,27,-55,-38,-40,-42,-36,-38,-34,-48,-36,-44,-40,-43]],2841392043,12733543052,20994113474⟩
set_option maxRecDepth 100000 in
def stA_2 : St := ⟨pk2 256 67 [[82168552650297939466723392071,118271077634313764997729842,-17208704602287407244271905,2441710214931175339136009,447990196205473766438984,-24248376473119993651523,17015322731679823622999,109245969181711076562,-77870901804441826015,134323899626968280005,-28649035202733684979,6243731325621579616,-668460463208830523,-44420733916371455,5294690562418099,-1697168714200605,412491621939938,-77052054196194,8912692324701,-407182121456,-202646527103,70556072635,-15327818569,2244247001,-204627272,-2976846,4853914],[-22324657715454911026950,2362429843192084312243,-154387096731774786672,14316961054070429725,3269111209716911167,-242533458266412131,62409483402283300,10656777985112157,-4770974995236168,1454892471613678,-295513520565702,36238137944127,-174005117390,-2063608763910,404212701503,-66178368499,8699177205,-312229012,-144362442,60851733,-12653829,1893283,-128985,-21211,9860,-2034,229],[30613886116377335,-3203317846770001,-38971313150640,21734557882465,-29705471106791,7494379321173,-1856379501386,294506141980,-28188502585,-3620301442,2549009272,-732019486,145897624,-16238690,816912,203310,-84074,17089,-2341,80,44,-29,1,-5,-7,-5,-6],[-28343362554,13229655537,-3312513253,615133554,-97509455,13659308,-1735117,193351,-18722,1776,-346,93,-41,1,-11,-5,-7,-7,-9,-11,-7,-12,-4,-10,-6,-5,-10]],pk2 256 67 [[64025137031980771995151040343,-955418792505059198472193441,42651305578262023058479243,-4396313200941975660853996,131579810406891380493631,-123492119157919089849923,10222906176239939782119,-3285084227453800460709,300308529040181847581,-24311561436961354391,-7425211386562303814,3987380431553692858,-940735578980238888,221601391092899704,-10566098835736406,3896706368305861,-758902142747177,54166811434675,5063688835355,-4440429711970,1023258508388,-197036630020,23654547890,-2414520582,139811172,-37245443,12782302],[26564793584918327315416,-5264419410742764847335,700698589480734264721,-65644293271707164723,13957376485224091965,-1184600668155516988,182897649087811877,12800395898095417,-6895579386818815,2358242820944696,-465120687626478,61820921815535,-1237752603737,-2896235511919,532733246024,-84091893996,12379590838,-1298813902,95325827,12029077,-4460349,888239,-83070,-76,1408,245,-61],[111769822077344672,-24246677715060080,3393036457338849,-438441345370667,27963759148721,1304735781635,-1396604060537,317475005880,-46148022490,974689831,1789869854,-664771702,155990988,-22906117,2693236,-213824,2562,897,442,-126,191,93,116,106,121,111,101],[135847463132,-45287184838,8913237209,-1382731201,174766262,-14728103,-533747,595823,-158355,27448,-2425,-145,322,48,119,116,91,120,112,112,123,109,104,107,111,115,114]],pk2 256 67 [[32659110890414904961473901859,-7345030484080050294533784461,772547124558697667242416766,-54084498808982018776686391,-7006005110695112834537178,2533694372129343457319977,-570468434211445860398407,71155766699852056916948,-1227774769382122779356,-2890823138447225704289,1072324925673285398108,-246992754911007033264,39423315462982545108,-2085361863347545571,-432906697809708605,149025754566752004,-28821641535312245,3735881654679580,-229329733918331,-55305289838492,23978670231467,-5489317460942,854932207213,-79379619459,-2523053864,2740522268,-592477967],[1697758939908848733417609,-62005207205230684812759,-4843853364609171896294,330232424940651164914,-555271422987942239562,39912396987421079708,-10051041333744181092,-808448937663315660,386967756791737608,-140203331126961514,28238246610156648,-3805351783751890,94753045114328,179760999787429,-29539417439845,4175038517443,-428455701502,-15941336385,14827887710,-4454480253,762283338,-89128909,-733347,2985041,-847383,141402,-13959],[-5296604901232171281,775761592770580971,-66542274957261462,7025187565985868,1773728754477115,-555822429826944,152988770669836,-23220336951016,2002871371114,432398683105,-239782022436,65794219381,-12578025153,1278043710,-42956436,-22355116,7811482,-1539316,198796,-6464,-6337,1092,-1366,-773,-944,-927,-779],[-154492965539,-349486584067,136865694007,-27188380688,5435652115,-690589045,43874060,11260866,-5802296,1386938,-229919,9223,6667,-4380,-2,-1101,-784,-898,-837,-828,-931,-744,-897,-763,-910,-869,-843]],81884326411,285795490811,4470772270767⟩
set_option maxRecDepth 100000 in
def stA_3 : St := ⟨pk2 256 67 [[76942083467233176139396712110,505118621766553280938998392,-26691617094139066076399956,-2675463769253352239315690,1764643238992689148305974,-406874054139748471328718,72411849533610716773124,-7515440896531421952783,-258485402320328223384,447509943826114887674,-141927210124617003698,30777371425122163818,-4331778610752569305,101321059235892988,93544866899606938,-23264395348353997,3826601424468769,-438442921118713,10557694721886,10826938518439,-3700823954029,754599537988,-104265482152,5650571759,1729826117,-675726441,132463398],[-191888829742529364995229,-7762535385529921101905,2455560269986468796312,-239201706967133223085,93454927254212294667,-5349515791427394151,806325526585141682,311422307068056227,-90598992492462803,25485563682840902,-4043582582368918,358288036321283,68579410657914,-44244362210245,7473540903103,-904240679394,47678271530,15653231415,-6469924957,1490497707,-232934804,19421286,2638064,-1528589,383753,-62555,5811],[674379179241052839,-252286191645049505,27743341453415848,-904718872367535,-125085392204348,191337769270007,-44262863283561,8972044463765,-1062994811533,-29189735489,58700780254,-20896666037,4640160378,-725298635,30174446,13020497,-5075781,1222178,-198082,19100,1876,-1174,516,59,162,144,122],[4234891029270,-636353255948,-114506609536,45854789834,-10311141312,2315031325,-279295990,-1278685,13080953,-5137044,1192500,-199805,12512,5531,-2386,745,19,159,138,133,150,125,133,126,142,136,136]],pk2 256 67 [[71270541723523197873957744354,253928407141678679841177903,27971733448412527705339965,-10825025863685239731194626,-336974018180543847981101,-152397581586709191216030,-20885319141309971948943,-3163986015067916962444,-211103789387443537324,-179095333978900751691,18583218416325019416,-6537766915474632330,421436463359163562,64607575200651535,64634950628364626,-14529185752727602,1571657549894613,-5648592689950,-39587720835464,13637086672037,-2696069864128,408455696039,-27765638480,-5685653883,3090225483,-813218632,155730513],[-95225856611415928810377,-11337094071586838016322,2734217108727309533169,-395377237856606292181,61317452104199057700,-6916604972430652713,135195033951082853,272315832573249122,-80790168639510908,21142430029419710,-2947446334744301,235857893501312,82849280158366,-38073971461606,8767107435792,-1091479608593,48274301509,19252781870,-9064345856,2091627175,-357359057,33133724,2958388,-2327051,647026,-119015,13848],[-477026395597634977,-344152863795304972,52813456976696229,-1731538706793837,790888931892058,203394817567758,-49253907777064,15092651229786,-2507052281840,255757320121,28156254910,-24499509398,7251130081,-1604650889,133173238,11196281,-8244825,2439590,-468692,60918,-645,-1919,936,14,219,189,179],[11747635637058,-2547219127065,-81028482117,86811736825,-20822201345,6129896115,-895889121,57159539,19741412,-11450495,3007553,-594299,61602,6706,-5170,1615,-59,219,189,193,198,207,185,184,195,185,205]],pk2 256 67 [[236964594203148460039459077232,-39925849685308660452917581525,1681974179878355563866967909,312398965460974601660765882,-130873489636102764391684190,26500002722438155522652060,-4448003652688988258187542,407225355271811402388155,28445752247608188335486,-29294581850353596121543,8823005367572398364963,-1842393121036300865255,248318671777403640745,-1992891519594537535,-7153717197331194537,1862354684704646783,-296994355749444077,30653913625900462,192448653572213,-1049534828529706,317406598926854,-61529950181082,7869972379603,-241721282584,-205134855362,70622586246,-14009383200],[13363162269723535579002508,406617933189705445750393,-213694095247792510340664,30699847314302828525352,-6871732336157339704532,583430107281610185405,-29715403302946175497,-27780888344576559568,8702232772398771852,-2222862678203645410,347606413405132802,-28189540367171680,-7125341631056350,3981401470675859,-830930108159773,106291635695596,-5075841153776,-1984675809935,826941077440,-190686680976,30638043855,-2596045770,-344066472,213301733,-55662205,9630490,-967603],[11897998332792359850,28124392522888979160,-4543777768708342557,224084163051286520,-15535229369760983,-20644013696643762,5530793146610933,-1363610215943539,201334956755975,-14405618414692,-4859442758674,2481804406788,-674183965376,131094376703,-10677098474,-1490680438,855971613,-226007699,41190189,-4685208,-132921,220440,-84932,4374,-14119,-11502,-10100],[-502785195823866,279654506508404,-6264300181149,-9434714346092,2032689722057,-612662111771,90358243306,-7157491502,-1833850739,1079703416,-300416193,61075941,-7046094,-403213,530717,-170436,19681,-15390,-11026,-10876,-12020,-10549,-10932,-10358,-11556,-11059,-11352]],6701632535369,18220063455534,365899974042901⟩
set_option maxRecDepth 100000 in
def stA_4 : St := ⟨pk2 256 67 [[72077169188101067713664029497,1799732712875171811459274515,-90075018357191876721786375,-20552162784162291605240747,7198678269200863156644302,-1500143656239083533078711,216565035642952445092965,-16743682049922882428657,-2920975051844535825061,1654081546953645818722,-450514392182388228241,84717816067400007834,-9702588906526677828,-460083154013171206,560291433500280832,-153012587401857699,25687810644993537,-2281464529153413,-254733351437768,171325741657762,-45978753609313,8268813522151,-859733993394,-60174966649,58004559463,-17454101827,3507593866],[-582842456719306282415364,5347839424349050024594,10178158527305560667384,-3037776845861022456545,634276630690753146157,-82446666752090656325,3110946581925850937,2874526839069107083,-1096438545704308989,273825486959028046,-45352027876263959,3659468417886032,947009291617113,-531005907000222,144669423725786,-25452185615994,2149632806201,389977678190,-230423636516,61883797518,-11142551020,1091887187,120393140,-91130811,26315805,-5049270,569603],[-5494472297547190813,-684832076914944837,564585453320176228,-133612861721480564,17586220914309289,305522061490044,-1027147187670495,366232036083261,-82116085112098,12127036648681,-211951568706,-550336139581,223127417660,-55756978166,9081779984,-407049990,-311848351,131401576,-31919886,5049624,-270567,-144662,65324,-15711,3261,343,420],[-161049880286174,-45014833740285,20595433647187,-2671212116542,-118325373167,232413662901,-76634875280,16282695246,-1800370438,-221479803,188278634,-60660616,12980535,-1649272,-106211,134357,-44103,10019,-659,468,644,487,520,488,545,511,546]],pk2 256 67 [[80909116324349920408847162224,88286374090083366415565673,-109133167716538487538460198,-5106043541688890356850361,3528468488905599691132093,-847994058345760757264164,99694936118564282507728,-3018861740556854459550,-3198062974206606810794,967984239818945296937,-201656475396134023333,24231804468547896546,-120583663284790880,-975768990341893928,689005286636571323,-259986251734985458,55485012043785025,-6203212055990253,-425375794960950,418552851912559,-123277268460612,23853497225649,-2770916575645,-103347424099,162670707534,-52933474996,11334888424],[75955243066956700401775,108877310897345463825243,-4175674228039987365549,-5230701196331686366409,1186549370691467460294,-233176075671469633082,13873647689496867026,4279952551163532160,-2384099313585702728,628679083774455177,-117094145520171396,11786946403576850,1538884941804274,-1169519750837911,386420070535501,-79208811281353,8502814575492,812841926737,-672759385778,195053637196,-36990655450,3995639087,285664335,-281235453,85187859,-16958619,2043005],[-20443633582688020735,2498977623514489751,1166109553739250317,-464386200329800197,73043082525704440,-3655196101989490,-2643237016436789,1112236998952066,-270942760472088,43443611216482,-2037680465504,-1487167013741,679117641754,-178766767873,31500765718,-1972419291,-930365473,427745533,-105889821,16780644,-894087,-474098,208316,-50876,8342,-396,-43],[-630274665119294,-83998725684029,78255443863759,-14320987673108,-45445740909,817420416865,-284384721959,58922750663,-6002638380,-913532537,673351277,-204375855,41312519,-4642741,-537289,469256,-144928,27986,-2449,-318,410,93,155,143,161,143,179]],pk2 256 67 [[386185136999713120298238254561,-86146549704753664437868093858,7802883546342680176023130201,685597367339201010135466124,-442741233742805150769992492,107806686189357720506676927,-17387992654816599401000003,1428168110377965751426574,220195008554943938822417,-132999205331293544215885,35721633826883120121626,-6540796292837599398456,682713802013279198565,56526929780392375831,-54206058631680280604,17235826836585605426,-3541694282202266117,424036146483299073,18149251494079467,-25947747889035896,8191000045588541,-1663213433630659,204807885390806,4997510778346,-11318079307670,3790670506022,-819947759629],[26208994031422482161485255,-2871720214247953886124026,-89356794782709911638376,236782953622370004471664,-73848378366925910648514,14384173525454127606179,-1384115536731238328377,-216282044873293076242,146521354357461763292,-42769213578919638147,8299247220707165035,-907031175118008257,-89647759399056570,80131417759623185,-25805076023077568,5447845384803843,-664065523722989,-35627666515615,46196697362507,-14856144055973,3067048778678,-374836341989,-14725026995,23472563868,-7707975507,1629704908,-211967575],[685672886704983026394,-128500064096525234354,-37336021535253223801,22816631529824382969,-5322602992436708328,638655673264595851,87403437070712687,-68660790435212431,21096950693202501,-4155085833212850,403577916619596,76696889149082,-52171292498017,15817708178028,-3199444351718,340212845538,47993627640,-36658611218,11148308763,-2203858587,231803927,29021577,-22722118,6839096,-1390946,123858,-10727],[33065948322143354,-771969808679496,-3300083736224502,1204468671806290,-190289110586336,-15473375662315,18816772139018,-6344998914355,1279152071399,-107278360337,-36319695899,20785234479,-6022114779,1139011348,-91316677,-31794148,17825739,-5122852,917455,-100517,-52419,-13165,-29595,-24300,-28027,-25971,-28237]],485165200239330,1319042888150677,26489356621270172⟩
set_option maxRecDepth 100000 in
def stA_5 : St := ⟨pk2 256 67 [[73057768504266432278502853514,1782356036787280245016823784,-135874744335465771400758397,-16135323720461423656550481,8236970784700275931800009,-2038993303268212513825435,343882922138750909518656,-33090163509775787789059,-3415899241685852761705,2586484601353225256284,-747817408101043264855,143911997376281304842,-16041250417286518691,-1048045727754564565,1319854378253254104,-476333427379381998,111253351348361941,-16431266816736848,272698776529154,757163864440748,-295663760370180,70749459680618,-11041242616118,457321816167,399755094573,-172650352080,43754952392],[-512110263108364506005519,52209980553332327571400,-3621404161692983434597,-4434696463343132311240,1681677474541476795627,-420173749110346665057,61404449043480527714,-89504779812654205,-3444496039334202792,1336231081879543944,-321672517696816479,49859006965215355,-1207308569010563,-2297522296037005,978151576489544,-249680280018483,41215921595426,-1961915992697,-1522643442382,688699152465,-179461986698,30834310049,-1982604328,-918965242,456831118,-123921334,22398849],[-13458792361885852316,5135552255920156826,375529015677995020,-527171331828204715,169950581178544671,-35960544738117957,2333206636592071,1425562591080981,-753804574162448,215567147171321,-39612896911195,2429581628571,1514975368129,-765930685739,216646857229,-40078465891,2876530759,1276718672,-682654545,195290870,-36965561,3105502,943597,-552180,163040,-31178,3606],[-980943836745719,119026918671359,48404301004955,-35176446216756,11414953872246,-1766980169329,-179605369843,225573845084,-84499082700,19581746946,-2208244453,-466600287,354885370,-118013672,25453558,-2705374,-570055,416647,-134381,29280,-2551,39,971,402,636,556,616]],pk2 256 67 [[96757783300189713771864143511,-4422153968984964279986198084,167508737375075407899519277,63951447623817508503731961,-18570807975358904810040793,2943759174940982260585008,-210902432508798263686380,-30597510522064792784955,14435473466347230334028,-2813590336421268660109,268164215407895179435,26133709469024816267,-16292506954036038384,3416947972265472006,482874937555384143,-664005664305957560,257010853062861973,-58540354205201425,6491608762293346,1105868553954138,-823737732881755,254622106424965,-50848089841125,5118293462915,884264675010,-621083675564,187956932140],[1578999321936898675581184,52513250586700871800222,-65922422989158320437651,9284200485258370027126,539361565833027376646,-833597370841200794691,242387922970710242830,-38702331029586620315,-1075542469031170005,2759223500044498588,-1011440317445136184,224525195591513522,-26796133739070323,-2913038243945873,2815286972087770,-945721827597915,204105487006550,-23568118605828,-2904469727768,2530077309844,-817648809162,171383056216,-19411895171,-2295210771,1992777216,-639082515,133862471],[3182111298591704026,18676329181576139627,-4465731596517144786,-302436629679100080,460872762313800420,-167801125692984212,31403390443475936,-505217953749859,-2104568551780037,899350914397136,-225384236192334,31662350097966,2011894218727,-2891642319353,1051309066352,-242326916305,31377484000,2637128542,-3032697311,1055319791,-235815224,29625325,2512127,-2781133,948134,-210234,25404],[-1790441519235183,1092647105553281,-136934150340812,-91819440668347,54298715330729,-14838487085260,1496411455161,631073582333,-399621639241,122530900514,-21923947602,194306602,1520268972,-656884557,169783599,-25692354,-886703,2104735,-813860,195106,-28463,-2392,1403,-1736,-807,-953,-970]],pk2 256 67 [[178436156911903356761234836797,-14985993867528771812781057057,889975735342345239179754677,-6989857968824326665005303,-48744837930710925809371193,22221865235948793835149879,-5811937160534194697172610,943412177002324349223887,-45050546835069375876338,-31761303346791994294137,13794911478805458301514,-3440739798779080043590,540368049949841021135,-21808981221527362634,-30888416835042104667,16291737209071893495,-4831646710290600517,935624584537534285,-81494876874366481,-22965348806194914,13809277133103709,-4107773580060905,819955351944096,-86648988756291,-12716495983043,9856168166497,-3117120053821],[1962216746520085898524738,-861802542866333393773211,637561605850051993599855,35578307866780380441008,-41216097261535347505927,15625100668153104307947,-3341418078731335658404,377488423777678720988,64096213353373179647,-49671514197574241208,16172727711272038946,-3460383035110099907,398020686172786506,50526205038426875,-45597858002959896,15284592563745271,-3378528586549756,433132333337253,31492948583552,-39324371097675,14005185776657,-3263053140112,464795691320,10704824289,-32418635178,12375221259,-3014173180],[208692054211936057303,-288093908519240795202,14447539269007841980,10722443379090775640,-6150658690756573410,2218283342678281809,-440042146017968455,21141786961639310,27169671841389908,-13536490621821483,3907179286472066,-701551853335327,22230557159476,39822498371720,-18479286419698,5100384203819,-904097999790,37573863478,44559750384,-21124303971,5878321814,-1064784952,60263486,43659835,-21868570,6196840,-1171656],[38343501046768046,-6908889003624634,1872234746452042,671114720355796,-694100212421488,243207389991700,-45892908708111,-2447898786706,5436253689752,-2302439331203,591509592995,-77658875262,-12643206448,11741561760,-4228357086,976558611,-113683470,-21921176,17670803,-6069742,1344537,-167397,-36933,12119,-18348,-8607,-11641]],7004811006446391,40311866465809163,382453104061925072⟩
set_option maxRecDepth 100000 in
def stA_6 : St := ⟨pk2 256 67 [[79228162514251478853137180867,9322338595377944,-26337141693538182,4317269261806493,-41746453205186662,35479263131533927,-58711045374917750,-278420174576194285,168689977629846017,638716136038079361,-347724589399057275,-770069347606678724,420751998226246020,445734412722068870,-296114830577309297,-79564177198618001,64588365844417067,-16101660295093356,1933726034440825,205202215153250,-193650109216095,63116520903501,-13275609553810,1523243708203,163126438636,-148349285974,47967022886],[-34388307698460412,42132667053947121,23830613727387186,-39366105885358634,-5364598983676750,9435073885511361,41411953454876329,3367078748695502,31338658762077755,16231900553160816,-14441841755454482,13032613562201840,-3746492463347121,-138915299472783,396731774713194,-165389358611510,39639627774430,-5381052651506,-351189665451,492735738029,-178137338360,41480898809,-5765089309,-204123098,429295701,-159267260,37989536],[39827549504433959,9611879242766520,26041104563095423,14857548639369750,-9681701713490544,30287958315963053,1592128786049596,-9939496926156,-123193255345894,95833540592732,-27450530224844,5674564988314,-124594203418,-410693199828,182643558663,-50754194908,8714292081,-190151020,-526238919,234467655,-63264684,10926705,-432749,-530466,248690,-68913,12776],[135601102981841,45199504205029,-82063710262704,-38962925766962,-5189665264292,-1465918435905,422581832311,56362504013,-39027144488,19113762223,-4363663831,566523091,158422639,-111749376,39603808,-8731100,898237,267405,-181348,60303,-13029,1573,427,-116,217,114,153]],pk2 256 67 [[107028637486121770496503898689,-8711936804326596110130846152,816589215602060332916539395,57784143250917044986098011,-41790641211343931820421261,11170519459876566339431143,-2010174414264049025911161,218905495222923759104815,12355129242809655010573,-14015350553564560914449,4373324576304816683834,-897432492844074856971,114061846906897857115,1760112966155991162,-6076286638736501646,2170548015150007337,-515935984873608724,84023545952478885,-4320372290428913,-2949442033974015,1349448023323905,-350867070311698,60501917439598,-4243431637117,-1599609415754,829539641283,-229205005913],[2725384489670061653703965,-278293152878009245526186,-9923150413179254182426,18133700111689914680147,-6957546951844296154951,1620521079450464414858,-246858880430061019014,1028312667719079436,13229993388055811554,-5283726686339560266,1301738258824159706,-213996091517915408,10232226695929628,8377385706986350,-3999360553315947,1124643369200571,-214164686101841,18446239622846,5377128505212,-3196779212244,947312803204,-188331190383,19576713878,3148596036,-2370663979,752660102,-158666001],[66594314462539605803,-10262910773363922328,-1267825144618919109,1690455771377839788,-593458073123507594,130675114975986007,-11133757937892528,-4028834595520204,2713339966792051,-906696415184361,207641289919780,-25056075806751,-3504236227593,3260745794117,-1144430904511,263976745741,-34819897140,-2684952455,3333171006,-1206906625,288935167,-42245034,-964177,3030159,-1166528,279887,-44391],[2691423404621142,-615494547059776,-75624285630365,115789014706751,-47482503082373,8999293837285,-695458082402,-632060341933,355430846225,-120975253186,22956250562,-1151093785,-1375255597,680619835,-201421601,37884096,-2150519,-1838636,946939,-281520,51011,-5755,-4262,-986,-2735,-2128,-2418]],pk2 256 67 [[27052678717411551622090242379,12857408860286653130847329596,1819183509266391400611037962,-215587717680693232680996624,-40502443505239913298418249,4807336338733885151171665,610551141592941006594445,-205003134419521131419930,10628862866190248703934,1952303544580820128076,-413297833080848464882,-2984096789793215921,8755425479376479797,-5990511592871205665,472357883096607059,1609308547253341232,-81378333477249030,-88636476088685736,5735571272817719,3000396441274834,-501224296048317,-23681659581808,17355484156066,-2144961905148,-10820804753,35207860178,-2929264404],[-4023403269348007346263521,-1482907609940674784420639,-25394242290663037021646,50190282326489871280281,799185816336867798213,-1008381613750791501124,146610261555998312342,16460997949928978386,-3341202021496150884,76126482157243679,154504364845313766,-71019062969688990,-7948511985359184,9336019011258853,-522176748439754,-383385999392416,86176810808147,15645296542268,-6054250644021,299797493131,120795593478,-26013191942,1228789996,186790258,-4510265,-7854556,-4458431],[197747537503775866236,36932979169052149128,-13863557758575242795,-2857203189061259449,255278430639403199,-249012209125231982,-138607619449441825,-19672815267313227,2429251581997573,-59859914640276,-131242733039680,5549661654170,219852168733,-1354109045084,337613912889,25599004419,-20603830225,2928288738,293872388,-96434630,-6244255,634456,1089741,-78928,-82264,31390,486],[-4088357641105358,536552013167233,1320994900700179,704896426218872,232420251968128,82264609687478,14901736153021,-1272363107020,-584035874773,68990952956,9461488577,-4712353284,478766993,-21888905,-42679514,4661363,288550,-64750,-49930,1307,8301,1563,2365,2760,2869,2785,2815]],52629551654699861,302876902247213160,2873501565881459450⟩
set_option maxRecDepth 100000 in
def dtA_0 : List SD := [
⟨pk2 256 67 [[16237613877,-15128058,2744653,-1664567,-1009401,105560,-37838,1776,15,-229,60,-13,2]],4589,7566,17⟩,
⟨pk2 256 67 [[17097364019,-15929060,2889978,-1752703,-1062847,111150,-39842,1871,16,-241,63,-14,2]],4589,7566,16⟩,
⟨pk2 256 67 [[17906499285,-16682905,3026746,-1835650,-1113146,116410,-41727,1959,16,-253,66,-15,2]],4589,7566,15⟩,
⟨pk2 256 67 [[19386826941,-18062078,3276967,-1987403,-1205170,126033,-45177,2121,18,-274,72,-16,2]],4589,7566,15⟩,
⟨pk2 256 67 [[20842554188,-19418332,3523029,-2136634,-1295665,135497,-48569,2280,19,-294,77,-17,2]],4589,7566,15⟩,
⟨pk2 256 67 [[22352940736,-20825510,3778331,-2291468,-1389557,145316,-52089,2446,20,-316,83,-19,2]],4589,7566,16⟩]
set_option maxRecDepth 100000 in
def dtA_1 : List SD := [
⟨pk2 256 67 [[24769362555,-23076812,4186780,-2539183,-1539772,161025,-57720,2710,23,-350,92,-21,3]],4589,7566,18⟩,
⟨pk2 256 67 [[27044797611,-25196761,4571398,-2772444,-1681223,175818,-63022,2959,25,-382,100,-22,3]],3574,12475,21⟩,
⟨pk2 256 67 [[30306986774,-28236037,5122808,-3106861,-1884015,197025,-70624,3316,28,-428,112,-25,3]],3574,26409,29⟩,
⟨pk2 256 67 [[33026861098,-30770055,5582550,-3385684,-2053094,214707,-76962,3613,30,-466,122,-27,4]],3574,43542,38⟩,
⟨pk2 256 67 [[32133256972,-29937513,5431503,-3294078,-1997544,208898,-74880,3516,29,-454,119,-27,4]],3574,55909,39⟩,
⟨pk2 256 67 [[30609532729,-28517909,5173947,-3137876,-1902823,198992,-71329,3349,28,-432,113,-25,3]],3574,55909,38⟩]
set_option maxRecDepth 100000 in
def dtA_2 : List SD := [
⟨pk2 256 67 [[29745117399,-27712561,5027835,-3049262,-1849087,193372,-69315,3254,27,-420,110,-25,3]],3574,55909,39⟩,
⟨pk2 256 67 [[28672343162,-26713092,4846503,-2939289,-1782399,186398,-66815,3137,26,-405,106,-24,3]],2784,43542,40⟩,
⟨pk2 256 67 [[28252964630,-26322371,4775615,-2896297,-1756328,183672,-65837,3091,26,-399,105,-23,3]],2784,43542,41⟩,
⟨pk2 256 67 [[28422922031,-26480715,4804343,-2913720,-1766893,184777,-66233,3110,26,-401,105,-24,3]],2784,43542,44⟩,
⟨pk2 256 67 [[28694209176,-26733464,4850199,-2941531,-1783758,186540,-66866,3139,26,-405,106,-24,3]],2784,43542,48⟩,
⟨pk2 256 67 [[29191971256,-27197213,4934336,-2992558,-1814701,189776,-68026,3194,27,-412,108,-24,3]],2784,55909,51⟩]
set_option maxRecDepth 100000 in
def dtA_3 : List SD := [
⟨pk2 256 67 [[29496966165,-27481367,4985890,-3023824,-1833661,191759,-68736,3227,27,-417,109,-25,3]],2784,55909,53⟩,
⟨pk2 256 67 [[25925877631,-24154299,4382266,-2657741,-1611666,168544,-60415,2836,24,-366,96,-22,3]],2784,55909,48⟩,
⟨pk2 256 67 [[24032963069,-22390732,4062306,-2463692,-1493994,156238,-56004,2629,22,-339,89,-20,3]],2784,55909,46⟩,
⟨pk2 256 67 [[21521569781,-20050949,3637804,-2206242,-1337875,139911,-50151,2355,20,-304,80,-18,2]],2784,55909,43⟩,
⟨pk2 256 67 [[19977666903,-18612544,3376837,-2047971,-1241899,129874,-46554,2186,18,-282,74,-17,2]],2784,55909,41⟩,
⟨pk2 256 67 [[18086214504,-16850340,3057124,-1854073,-1124318,117578,-42146,1979,17,-255,67,-15,2]],2784,55909,39⟩]
set_option maxRecDepth 100000 in
def dtA_4 : List SD := [
⟨pk2 256 67 [[17028464535,-15864868,2878331,-1745640,-1058564,110702,-39681,1863,16,-240,63,-14,2]],3574,55909,36⟩,
⟨pk2 256 67 [[15882791547,-14797482,2684678,-1628193,-987344,103254,-37011,1738,15,-224,59,-13,2]],3574,55909,31⟩,
⟨pk2 256 67 [[14734394826,-13727558,2490563,-1510468,-915955,95788,-34335,1612,13,-208,55,-12,2]],3574,55909,29⟩,
⟨pk2 256 67 [[14127883560,-13162491,2388044,-1448292,-878251,91845,-32922,1546,13,-199,52,-12,2]],4589,55909,28⟩,
⟨pk2 256 67 [[13497859853,-12575518,2281551,-1383707,-839086,87749,-31454,1477,12,-191,50,-11,2]],4589,55909,24⟩,
⟨pk2 256 67 [[13084214592,-12190138,2211633,-1341303,-813372,85060,-30490,1431,12,-185,48,-11,1]],5893,55909,21⟩]
set_option maxRecDepth 100000 in
def dtA_5 : List SD := [
⟨pk2 256 67 [[12926193485,-12042915,2184922,-1325103,-803549,84033,-30122,1414,12,-183,48,-11,1]],5893,55909,20⟩,
⟨pk2 256 67 [[12744753231,-11873873,2154253,-1306503,-792270,82853,-29699,1394,12,-180,47,-11,1]],5893,55909,20⟩,
⟨pk2 256 67 [[12820863404,-11944783,2167118,-1314306,-797001,83348,-29876,1403,12,-181,47,-11,1]],5893,55909,21⟩,
⟨pk2 256 67 [[13158552466,-12259397,2224198,-1348923,-817993,85543,-30663,1440,12,-186,49,-11,1]],5893,55909,22⟩,
⟨pk2 256 67 [[13412329594,-12495833,2267094,-1374939,-833769,87193,-31255,1467,12,-189,50,-11,1]],5893,55909,22⟩,
⟨pk2 256 67 [[13884159559,-12935421,2346848,-1423306,-863103,90261,-32350,1515,5,-194,61,-13,-2,7,-6],[-860168,-527250,37883,41098,2260,2599,117,51,18,-2,1],[138,10,-7,-3,-2]],5893,55909,23⟩]
set_option maxRecDepth 100000 in
def cfgB : Cfg := ⟨256,41,9,232,96,39,24,15,3,10,2⟩
set_option maxRecDepth 100000 in
def bxB : Bx := ⟨115494853905135403403355095040,772474584527335888840032256,1901475900342344150417408⟩
set_option maxRecDepth 100000 in
def ggB : Crv := ⟨107789915100656631296016544432,9,[25951944891783417839094857728,-12467883572243368925330407424,2972695976298821049626132480,-438323530275381509460328448,36226565031700038582009856,1482120920300930734227456,-1178407791965550027997184]⟩
set_option maxRecDepth 100000 in
def stB_0 : St := ⟨pk2 256 41 [[79228162514264337593543950336]],pk2 256 41 [[115494853905135403403355095040,772474584527335888840032256]],pk2 256 41 [[17044297740775852509429432375,-717238020311791400660192289,15306516584549328205268547,-213476325293019138966059,1729617300454980228883,-24485788220354885932,-537995144863268174],[1901475900342344150417408]],0,0,256⟩
set_option maxRecDepth 100000 in
def stB_1 : St := ⟨pk2 256 41 [[86687828855375155298999489361,88063336143349007992622689,-2860259150614205435352249,-217239784781815639623101,-15398764627127345445862,-623399758514138242344,28130375615652324915,9167923363825841743,1107952588035668929,71405538464094866,6021211703104740,331716867970585,7102601917114,-897838013600,-141089427937,-11485626374],[-14361979983930361082439,235771275817858838630,-4498411868913981332,19829138473980734,4989954247142652,1005375407008325,91445044133583,4161853019326,-264252080972,-82033438233,-9460526844,-455998086,-12228896,1085576,195158,17621],[-8308176540038598,328800103889219,-1243603050044,392422722726,10970237921,-393941531,-162950153,-19861416,-1512400,-7962,-7270,-124,-24,-37,-38,-35],[-5736574734,335534122,-1597006,434653,3082,-1405,-291,-71,-37,-30,-31,-27,-20,-29,-31,-34]],pk2 256 41 [[87316379486230402378415568638,334492534971275495946979711,33861243351656023218914352,2803438220147979478057202,143079603460691321675260,425066090989412470137,-993551886938439561672,-140819176890682165156,-11620572685406209048,-288686914085024557,-9866881418993499,-358290767045210,18850117617372,4224560090390,375102741740,18038127291],[2204863346265257775877,-159623060214695013247,-54535886215265635517,-3465295264760431983,-171427507125066582,1171442987891416,1469073727970875,198071830088147,16053870353531,322129205975,36122376958,1285836513,-47497978,-12598230,-1199269,-66786],[-14601847640087858,467499287034681,-35925770949404,-764878382690,-3681155453,7555489208,1034444049,81824631,2506779,-506251,-39686,-2037,-20,80,77,67],[-16830346237,911024923,-20505326,911279,45205,3784,126,72,67,59,56,57,51,56,69,73]],pk2 256 41 [[1546924292586701729188615690,-124582704068812239662259421,6455472019901212203045326,-129873794918989821274002,6985607099656968943174,-30709058392625168089,-15399871912660484265,-2869223151159502447,-282869458951411893,-11265054318939807,-2061298927895220,-58063039127630,-1719721596516,198582827614,30750510217,2756423594],[175697307501570339163751,-6918087305230039638201,302124221556056546685,5209022584612785493,676516247687874554,23244765248109886,-1315598510031989,-392424050391271,-46800047404478,-2873184926658,-316815279509,-17686533927,-683853254,5836353,4126134,470114],[352640185081936430,-17239131078280718,816300625077041,710361119660,963441819124,-10653512445,-6125790921,-833702969,-68111684,-1265040,-300221,-16027,-349,14,-19,-31],[500876487294,-31881216069,1444626851,-24486342,955040,-59145,-7319,-740,-64,-23,-30,-34,-34,-36,-26,-19]],134240265852,601590410150,364965722784⟩
set_option maxRecDepth 100000 in
def stB_2 : St := ⟨pk2 256 41 [[83484027062157322798706252637,91825973300076265264440557,9061391740082078658270445,738623032219162116771085,35622720986990346334987,-199723859433341244688,-298596677427835826922,-40379041415277845042,-3206694981002544196,-67138844150486999,-1039004793028083,191102971250923,34901550893063,3287943696177,187259019110,1599909435],[-10763503611989152991168,478195754521373605924,5884218819441414608,-79185196039763228,-113750684672021964,-13231504780069415,-831072347364659,3876925908161,8422467381038,1275744603142,48483666322,-1916001669,-467696178,-38879061,-1334303,97691],[3628094064487818,-753663964979920,-45061334760948,-291076979294,220407707085,30048100085,2076594282,19937054,-16117172,-2819994,-691,10739,1266,56,-16,-20],[-5916140279,426098718,-39782829,-84091,-76175,2756,768,84,-13,-19,-24,-24,-23,-22,-23,-19]],pk2 256 41 [[60264414306301889233652897582,-197916636708197937228630681,3075407601426024568851242,500503479835275009786163,77002027766845736033654,7700648937855724375862,501790396496165259460,6292497816772403200,-3757027572132285949,-633374043661122357,-61561307256816132,-3882026266673986,-150400619839837,2381269085867,1091513907032,118421193503],[21322657045739417566358,-87253873990603919437,52800115857137539073,1547597523286708298,-53199465222142041,-19258500658152211,-2088329469597216,-124201144676378,1073978190539,1506328871472,67972586577,-494919457,-365173563,-33152758,-1087274,98838],[36905747725259885,-2249011595975911,12539290312890,-810180598548,231685886272,23052226190,1168020751,-58077304,-18928950,-2414512,69233,17362,1879,195,113,119],[36452743599,-2521748568,57160698,-4428021,-112696,-4302,1187,326,128,103,119,109,86,99,109,113]],pk2 256 41 [[7681989522991942443832715143,-735587793684697026809311893,1231334267095963212092032,-429223479700691511282625,78269829972226866841183,10164733287008478058888,781322417420541161850,18412814751160317668,-4537465733311980117,-959374405248063903,-3635445885701191,2134353803793495,317535522928714,21538721359759,398216197105,-94531305056],[844673120463280609352986,-44327840779536285349105,-2587211120402485130274,-103430692615355538028,5749107361288805402,1428740892210650570,140347529300806470,6819047983049043,-312992831567212,-122726532889516,-5355350917545,115664594646,42764535888,4017553802,178100386,-5771431],[-1376555312195618007,128554475608978713,4497349446097525,108478326646584,-25932829511315,-3919837449358,-309381453909,-7604490517,1817814621,376441566,9304228,-692243,-151518,-13295,-905,-401],[-32416887297,-1189266168,326102321,-65625725,1465304,749778,100451,4702,-857,-528,-427,-427,-392,-441,-418,-387]],3747762307084,16795391823446,204622698073006⟩
set_option maxRecDepth 100000 in
def stB_3 : St := ⟨pk2 256 41 [[79024768992126827405707591831,78979847282022953418558941,3421725381361953641419596,403717694714879629872069,29876071475476639588199,1684243641513448550562,16172150097718327215,-11455596551446565134,-1833059901402114236,-152902364238282700,-22582044401437178,-1490866849099482,-67875189156184,136406785458,432071642950,55319877697],[-124859041678255052449303,5583875005588678123665,557221582746235162043,26155409181058482967,-384974862811064540,-247335680287820591,-30371342697519513,-2090316111194785,-16517348525329,19903625304440,1483309596572,61851101223,-1409397607,-602692513,-67865101,-4566505],[208485103700469671,-9246569704767511,619781678561296,-86684090648584,-12733179568512,-776652799530,30353036769,12649272606,1538362302,93644094,-4083895,-1481951,-137439,-4952,566,179],[957726590785,-109801967098,-4155597075,-164384240,24547521,6714466,725308,27645,-4584,-1011,-15,67,62,68,66,67]],pk2 256 41 [[69643065519457931837770502724,-221592315078281700241338941,-33638083588813756732782668,-2725241617160273973668820,-141527326790257374333283,-143931851038205658613,1109739087462999208031,162493415420789049482,13925059756794130339,461392723085330423,6214809646454606,-2138939173223561,-373368295364966,-35915059511065,-2132895150529,-22503567968],[-88909689539823723239268,2144325530045652713156,412184942049994018681,32478052090780835624,1753445633803189499,-41382854695630574,-22982515927360442,-3072845843876903,-232714580897843,-2493113504680,1203873652825,201311135889,16701722655,519384223,-69554580,-13570750],[-157644628925784468,36704372890350303,3849323063748252,-162292050206911,-45461601086780,-4064243630080,-90238686261,28703404972,5100906563,462348188,-2705508,-4206579,-477089,-25561,834,462],[2708649535340,-296630592845,-12550808538,-856679420,62081243,22752736,2648324,110742,-15911,-3714,-165,165,164,168,167,150]],pk2 256 41 [[83774816895068159384080201502,-6097897986217174585853001916,-83752599822149471704867392,-10043365465943076737687212,-77750543041887554920803,64171279375627502022126,10227206134583860744789,942089795091518489466,43244890786472164815,-3647784564816975425,-234534809421229625,-39806111981805072,-2986683459155760,-103914162149473,9730146738266,2232696653720],[9492825455600666563135947,-310924618006296637752545,-31734951067321227425402,-1915433578482014334710,-54880080995473901825,7355417338971551066,1500368895310368150,153752306131193708,8666782709091832,-302490922175528,-41812448945709,-5057042452426,-415253962079,-17949932763,751151928,248208438],[15465595119277716383,-1916433317782901212,-318066317099488180,-98684557323525,2034177432605870,266094297798006,17029934769994,-205255774103,-207122760311,-30106241855,-1340056028,66795971,17854820,1839003,94725,-8215],[-110425659781892,4453503587119,-450960629489,154725788191,17176127078,153512279,-177752882,-26490951,-1784782,35179,22680,-3009,-5808,-6669,-6404,-6029]],132412887941440,593401115979751,7229562648357351⟩
set_option maxRecDepth 100000 in
def stB_4 : St := ⟨pk2 256 41 [[77500969559007432400674338495,209091212098580441767401036,-8000836527356834118792801,-79854129442466656736159,-6536486303296601079296,239178054015222126039,77973574456058228916,8602281129896684502,571594960598806481,2319418798507497,-2503513732965079,-249055095861420,-50814429499581,-4966362392386,-339203752682,-8909083409],[-506616331030153743648190,9064674324388820196511,623781297090351644738,94520236794600404316,8457090304536731465,410126147388581411,-16432085576184098,-6568192383882521,-845006822244226,-62141178399447,-1813126404817,217725624740,36747047365,3254800440,157818657,-2473403],[-4655988162137443647,182641932290076778,4095216315797901,2405384332060807,273206700705884,10333772689485,-1439620015984,-339465371119,-36161617320,-1788224726,111515930,35978365,3457120,156291,-8151,-2079],[-184030205343090,18821287236804,943012456889,22852084319,-3915851839,-883487892,-91253645,-5160913,188399,95934,8472,1027,373,397,391,363]],pk2 256 41 [[80344879696551347874705023209,-277695998513221080453009740,-8219657265293915172804705,-764329349509206299326175,-84382498112663680500782,-6429769865976593841872,-327003683956933332822,4539335296824451966,3544926651665702890,414170280352136821,100488385963439299,6454675093040258,384476007649965,12447588414472,-778474386763,-186735718203],[384021818496992359535849,-31829056181373162906446,-3872343670946956725488,-132528255251793648672,4942369472295065863,1932490346579154421,235044389016554351,16550797899373298,180827204024634,-157660838755541,-13107766218836,-998215854312,-44191155825,2036825295,619072665,71173528],[-6992935744609347968,-97443685705766468,-69180566393866844,5651453955039706,1035456630970136,90979164546440,2547658596036,-619272674067,-123988413077,-12799731693,-362802055,61984159,10700404,996499,45512,-2327],[-456712943686132,37468288410095,732858502135,258088479744,18081551510,-708574388,-320291834,-43978835,-3153317,35107,38759,5934,328,-106,-111,-93]],pk2 256 41 [[153878091573725908793576633271,-7298628551995686274028722468,173023037510005601208904626,-11142401390868693594117706,-659120532560509521809137,-63111836013844135391726,-3278423263043425909938,62140472924296148127,40913748339345426729,6277765722725009943,200591293031133394,43434495939376991,2905948431373648,136896999998979,-3235385222232,-1707876024447],[17575290824106221178058088,76950219066782740400033,15221156527905962751585,-2203258360044126265320,-299540706701145803858,-28863189746928626088,-1476916055868957098,54186692513716555,22773117400761092,3106558218471370,109691879926606,1032127344589,-548153967675,-76026034965,-5551710932,-212627512],[172419716974738179889,7749216326974625271,2832953322462291808,-88021126231404949,-26747438625467940,-3129767978062133,-181457914976985,5899986020125,2850122162624,390168867193,20675242186,-449513537,-215620570,-25898261,-1728467,-38167],[17532602065344586,-1228081047485042,-8681626690901,-5943269614003,-461083194900,-27596449923,1353811690,678467461,102565655,8819002,304316,-77273,-27585,-17528,-15686,-14545]],4831435929243402,21651815897751925,263789796257880222⟩
set_option maxRecDepth 100000 in
def stB_5 : St := ⟨pk2 256 41 [[79228162514268236836542783858,3549150401551261,3183992795168095,-6669930633453230,-106011733470004,3904060876218418,-3596927306607894,20086754948995884,2457134156526124,-18304795220296522,6928954756350506,3418135214025216,-99682718088255,-6425219356790,-811184623560,-54173486320],[7191732639152816,4713980312191329,3246113244322742,4103252820930605,1126294856686650,7602520565673715,-8394398203091287,8799007527076089,5168328574490609,-923546378342850,-42161990545235,-1238323349848,121398541871,26596654293,2685135149,153496879],[9274246338362728,-9375398199184313,5445951831338457,-7681398428965206,-3451965747327969,-5518483184812059,-360045648637312,-7429324925064,4638992153540,470016660784,31045538704,162164552,-279822415,-43952152,-3860538,-148713],[-15158430587687618,-4337939157177124,-407933267397087,32250804366366,15983002504675,1134412838797,6440992602,-14359625815,-2630668809,-275715887,-13730382,1083702,340566,40945,3085,274]],pk2 256 41 [[84265375728433138032404641124,-719440512288998381534824116,32146818498434555957774068,-41635641275972988339988,16587250383497077521767,-1905994028714626366140,-343854456344059787107,-33883311592950733420,-2023095634479633718,10990576031609362,17964789026460090,2155804159433246,311655425377534,23811124705478,1409336017542,-15530237374],[1712654017204770235085945,-67931681342833409096165,-3102450140895032020636,-257993348671216004557,8400160471759812719,4568577140248060817,701448449286896791,63826129808542401,1875804261645607,258932608515,-56837213253034,-9061393794122,-1079790448075,-87881913181,-3746888370,236461298],[62969531064814486239,7733051148859759415,1195213291327470795,28160741266980967,-20758665408906551,-4188205762208721,-724155463862163,-82592755224369,-6735978585925,-76750824334,68710129316,14279269875,1722217129,135828754,3865033,-851703],[-1426516275359106,-1162982010639937,-174389532940275,11766616239939,12075853719673,3538470137190,614954586520,77935356059,6359062933,98787667,-74600201,-15397103,-1748907,-80102,-1650,-557]],pk2 256 41 [[89202318605333146729058389982,2888964238690259387957014867,-146128699432756450488844053,-8753675359182295216667174,-452364730790597249172959,-30821189004911094245252,-810821003164392288258,100554361818880784501,19814122551861730082,2497115925882126941,-18441625755797942,-83019035365295255,352060663691923,351162965270533,25880927798413,1809693217715],[-7025567176753785306290420,304214984261522756184041,70621157937618641497943,6653379182442624887367,599480233487713426071,36866364943311751129,393489848916992832,-529000173721301915,-181281636932080586,14642238302812540,1581380004851471,26170872964740,-5527131435031,-926544982249,-93717010811,-5967978744],[-243919209239917978651,-151743420191541277805,-27882503573110313260,-3651483924678509951,-297819140249219863,111313027598326731,12157476505694756,431495905488060,-91233436275353,-15277182048748,-924942945781,1830269456,9439019749,1545715476,155358920,9537041],[461599600828496209,154156333223719760,21099221846104319,661646731489740,-296563699751581,-38833090305441,-597279793626,409478348434,86560945061,9649316570,591280953,-18484347,-11462734,-1979349,-160215,-6337]],77590631949161932,347718173842484477,3299268844072664869⟩
set_option maxRecDepth 100000 in
def dtB_0 : List SD := [
⟨pk2 256 41 [[13986230918,-102273830,-11949190,-861949,-35739,1044,409,48,3]],4589,2784,15⟩,
⟨pk2 256 41 [[14823407493,-108395655,-12664435,-913543,-37878,1107,434,51,4]],4589,2784,14⟩,
⟨pk2 256 41 [[15713508637,-114904489,-13424897,-968399,-40152,1173,460,54,4]],4589,2784,14⟩,
⟨pk2 256 41 [[16831320339,-123078448,-14379903,-1037287,-43009,1257,493,58,4]],4589,2784,13⟩,
⟨pk2 256 41 [[18198700069,-133077365,-15548129,-1121557,-46503,1359,533,63,4]],4589,2784,12⟩,
⟨pk2 256 41 [[19927809823,-145721421,-17025401,-1228119,-50921,1488,583,69,5]],4589,2784,13⟩]
set_option maxRecDepth 100000 in
def dtB_1 : List SD := [
⟨pk2 256 41 [[21606814809,-157999086,-18459865,-1331594,-55211,1613,633,75,5]],4589,2784,14⟩,
⟨pk2 256 41 [[24240240991,-177255924,-20709743,-1493887,-61940,1810,710,84,6]],4589,2784,16⟩,
⟨pk2 256 41 [[26536552886,-194047626,-22671606,-1635405,-67808,1981,777,92,6]],4589,20568,23⟩,
⟨pk2 256 41 [[29210877307,-213603531,-24956425,-1800220,-74642,2181,855,101,7]],4589,33910,34⟩,
⟨pk2 256 41 [[31323797908,-229054190,-26761607,-1930436,-80041,2339,917,109,8]],4589,43542,41⟩,
⟨pk2 256 41 [[30153958829,-220499782,-25762151,-1858340,-77052,2251,883,105,7]],4589,55909,40⟩]
set_option maxRecDepth 100000 in
def dtB_2 : List SD := [
⟨pk2 256 41 [[28832682219,-210837992,-24633313,-1776912,-73675,2153,844,100,7]],4589,55909,38⟩,
⟨pk2 256 41 [[27848450245,-203640830,-23792431,-1716256,-71160,2079,815,97,7]],4589,55909,38⟩,
⟨pk2 256 41 [[26890865044,-196638521,-22974314,-1657241,-68714,2008,787,93,6]],4589,55909,38⟩,
⟨pk2 256 41 [[26545200220,-194110859,-22678994,-1635938,-67830,1982,777,92,6]],4589,55909,37⟩,
⟨pk2 256 41 [[26637589655,-194786454,-22757927,-1641632,-68066,1989,780,92,6]],4589,55909,37⟩,
⟨pk2 256 41 [[26741647208,-195547371,-22846829,-1648045,-68332,1997,783,93,6]],4589,55909,36⟩]
set_option maxRecDepth 100000 in
def dtB_3 : List SD := [
⟨pk2 256 41 [[27331178368,-199858297,-23350497,-1684377,-69839,2041,800,95,7]],4589,55909,36⟩,
⟨pk2 256 41 [[28287030127,-206847930,-24167133,-1743285,-72281,2112,828,98,7]],4589,55909,37⟩,
⟨pk2 256 41 [[29523307001,-215888162,-25223351,-1819474,-75440,2204,864,102,7]],4589,55909,38⟩,
⟨pk2 256 41 [[31359221843,-229313226,-26791872,-1932619,-80131,2341,918,109,8]],4589,55909,39⟩,
⟨pk2 256 41 [[32413074222,-237019485,-27692235,-1997566,-82824,2420,949,112,8]],4589,55909,40⟩,
⟨pk2 256 41 [[31019075555,-226825918,-26501267,-1911656,-79262,2316,908,108,7]],4589,55909,38⟩]
set_option maxRecDepth 100000 in
def dtB_4 : List SD := [
⟨pk2 256 41 [[29414777539,-215094544,-25130628,-1812786,-75163,2196,861,102,7]],4589,43542,35⟩,
⟨pk2 256 41 [[28654002645,-209531404,-24480657,-1765901,-73219,2139,839,99,7]],4589,43542,31⟩,
⟨pk2 256 41 [[28430001246,-207893401,-24289281,-1752096,-72646,2123,832,99,7]],4589,43542,31⟩,
⟨pk2 256 41 [[28155265583,-205884406,-24054559,-1735164,-71944,2102,824,98,7]],4589,43542,31⟩,
⟨pk2 256 41 [[28378134568,-207514129,-24244970,-1748901,-72516,2117,832,98,8,2,-1],[7094827,2892360,432322,37113,1218,-216,-49,-5],[-2809,-1078,-181,-16]],4589,43542,32⟩]
set_option maxRecDepth 100000 in
def cfgD : Cfg := ⟨256,45,8,232,96,39,24,17,3,10,1⟩
set_option maxRecDepth 100000 in
def bxD : Bx := ⟨84298764915201466551127506944,673439381364329340517482496,475368975085586037604352⟩
set_option maxRecDepth 100000 in
def ggD : Crv := ⟨84298764915177255199530763158,117,[89068206297357596426864951296,-2720624963890183941415501824,-13828533438141509889163264,8442985585859529229205504,-1322092410761284495081472,202960138471950799339520,-30867154636543671402496,4832926691483374845952,-699461502836049444864]⟩
set_option maxRecDepth 100000 in
def stD_0 : St := ⟨pk2 256 45 [[79228162514264337593543950336]],pk2 256 45 [[84298764915201466551127506944,673439381364329340517482496]],pk2 256 45 [[89068206297260323050323398629,-2705661526561978950062426077,-13676837882281803156730147,8304441119491150775525069,-1293245458765759103948103,197439793341932028330974,-29862442214235723985913,4649901141554147238044,-669271168273320739786],[475368975085586037604352]],0,0,256⟩
set_option maxRecDepth 100000 in
def stD_1 : St := ⟨pk2 256 45 [[81440100104236352779789554109,206779816820349225099264859,-5336886865640302640435407,-122993757855226091915407,42629544956287476784233,-6937009132052924798298,1079218327287063053245,-166394492768536097977,24385088680774419584,-1067971809442238671,23904937250150840,1714667369990383,-232414658246156,27141944937254,-2976000570247,280357625593,-17865724468,-522089543],[-12371724475817352750080,603436360983687202018,-19038294575265461573,251959305565103711,49050992151481754,-10511692564466684,1637594902864309,-245271049069055,35030121020366,-1579526365062,998249414,2666426131,-125769023,-8239396,3943443,-790343,121213,-14984],[-8597976587899964,714570268532420,-33768907471894,1013879406438,30919368560,-12345036263,1993683849,-287783571,39177794,-1509820,-44882,4020,284,-132,11,-11,-9,-6],[-7288256201,797901018,-49905325,2191829,-24903,-10282,1840,-261,20,-10,-10,-10,-8,-5,-9,-7,-9,-6]],pk2 256 45 [[75805923626376705271100043513,-364935417063471022091755333,-4759884531768763267743620,492466700200769910466015,-36641848692684996594492,6446573032742323605581,-959174761162390290964,150741296917863873491,-21574589057916067619,-841995773816062505,132089929308839741,3187249095030447,-1279209184801347,187436237025878,-24069070673715,2817474601788,-279081790594,18510378103],[13739539373434611814298,143758972121000198971,-24887443315196863200,389577469898354574,93462358653164629,-24410665853074324,4627812555718019,-789919280218803,126379128142964,-13147598882236,524292273527,9450360791,-3607011992,515812546,-63554524,6935030,-616547,29138],[-2442326675333635,1079010220969051,-78987936409505,2532742905852,120373091592,-46935024756,8729890976,-1429415602,219720923,-19887875,763873,3882,-2697,320,42,48,51,36],[-11438188662,2003385210,-155002836,7028821,-22327,-52956,10507,-1576,285,17,43,47,51,28,41,22,41,35]],pk2 256 45 [[62560230490714039661564367691,-4534716148665819856325018572,176635760737672157564706494,210409037836357288748457,-1195728333671430480700459,218693449685237964432472,-34280227716100778215268,5295810033368170995900,-776756625572528483327,40364045603613029648,-1851616020099367802,-11089232027472576,14383292398129145,-2314113524432453,299142151532488,-33995987013794,3274407120285,-211362104895],[374946749543743412488549,-20761923586448636632474,1056020604652741846956,-31850420951081945354,-1674686166268581372,519238379834223878,-92265981085229370,14636620496173515,-2209749272133028,212664918142666,-11535420598095,-39170226537,82900806420,-13922184843,1797203778,-201955148,18938522,-1136337],[286284218571982261,-41157504680784564,2853273970429847,-120188141345926,-1495752501930,1412220480144,-276705074168,45536788885,-6966162061,658723513,-36492519,894029,106295,-23043,2696,-549,-194,-159],[445910860874,-71873067368,6276968891,-361385471,7817040,1853715,-448168,75333,-11681,1027,-309,-190,-224,-126,-157,-101,-140,-156]],389903728016,1747332234240,10055632376122⟩
set_option maxRecDepth 100000 in
def stD_2 : St := ⟨pk2 256 45 [[77262438063869705111350458179,-153030049610248486514672660,3798089680675802241267562,139005117591337788777567,-8773269997181823639122,3688364467514934593005,-557094086319517621872,82638501057967027560,-12616461533720254273,1222626744435773853,221367151381571598,-2623715751726420,-515398269543355,84829920814993,-13758901704762,1792354195686,-218944097375,20725379157],[-5283544824921326749801,-1640222506986567248760,-36921400703808732058,1599600951762849880,-178691993428704832,31409741762204800,-2987751661911891,410372108377016,-41246004750945,-21347431613462,215500911517,132907763781,-13062365602,1736540866,-204784390,21779581,-1841133,61632],[76535521709867737,2505275913674499,-58786653285993,-10707144081117,1000916776483,-229012658417,36424261435,-5790088051,881095810,-28211897,-2431660,-345671,58473,-6924,945,-33,68,45],[-85566801173,6367424758,238672898,6513982,-1473315,259153,-59099,9857,-1546,263,60,57,57,33,51,33,49,40]],pk2 256 45 [[73255283186773909309285126747,-439327858548036263050293944,22109277977805062110858862,135724784505297251757261,-120752696040695653704441,19574601429990478131601,-2994862884283179911520,453164334480135651307,-66780640875855971789,4525083236902239933,-115642847735297845,-2177168063225475,1566002706778796,-290808734538265,39564665297956,-4719498986726,460451285641,-30673225457],[30874498854101945414899,-3121438310263814145651,36113256556233776671,124303802206327045,-329550520010117906,71093810058103560,-11014285920142297,1818443255185761,-273570548767459,8852156106705,-1823910339790,167878544887,213228999,-922739824,166030047,-22576171,2601545,-257930],[85367066089919295,227936881476639,3044098165577,-20518542498480,849532273175,-85377934754,3935937430,481387686,-158846892,86875737,-13700350,19185,81287,-12122,1752,-131,74,42],[-67714712491,10374590643,966864053,-36403310,-73744,364235,-123730,22041,-3616,672,34,42,54,53,55,55,58,54]],pk2 256 45 [[237292541206555203277091371826,11166801389672055988746273751,-260447018076012583708136365,-20174320356287071726802835,1508508458150474007974548,-297645108456181508019943,41438174740472849038435,-6084655528357612353544,923689566369432796472,-66576654061829204893,-14266383812676382836,-109501822418259308,42619217895658094,-3731500423960509,534539573237070,-63500792935166,7670087374126,-654186669552],[32808090217067887224086,116356753129214040019538,5123694541974648113429,-166161916892768094509,6649544567312393004,-1328406630072938547,100408086959172701,-17891548794772739,1774036638651658,1565094378305881,35802685575476,-13096845971040,644777756931,-70801060343,7614092261,-676054765,35232020,4174419],[-5382086237724325376,-382434816780659494,13755357113777894,1581194852097221,-105101488685043,19195348889705,-2794002451299,407092623304,-59798593026,-775332149,562856179,46077582,-7549222,725473,-95329,5165,-5015,-3114],[10988921730665,-1007615306040,-83969881874,322893511,316303176,-37945340,8577917,-1305844,201599,-34858,-5134,-3590,-3961,-2732,-3606,-2772,-3506,-3177]],49015231094724,171074644465373,2676164604760642⟩
set_option maxRecDepth 100000 in
def stD_3 : St := ⟨pk2 256 45 [[72931858742418484984001627908,-724223126997739679098024840,3688815818285724181764466,1787604205316644252045258,-74576483085525209311762,16019116721548170361725,-2392135480774065388711,358996556591267076591,-53955410631786669531,1090951834733370502,524105184368524403,41990728508580136,-1776110791003808,79625455063852,-22193009787062,2036021553060,-218086505056,10433759952],[26946776351645456566778,-4007889149665978926831,-476612305819933457747,-12669201199392546369,594539148802314567,28263957942529384,6598220718304325,-443457618316797,111023448746471,-75881992515860,-9130808607984,329534051536,47382617871,2864866754,-108575277,-5471364,463981,-257345],[216039538171787048,43616530571285442,1362506208874460,-222837401329632,-13230860028443,-975309646120,102594776156,-9237968569,1780542806,539893138,-9237017,-12067130,-148254,3136,7378,-7,202,140],[-1271702257322,-43050430965,20142912581,2316939393,-22036418,-5346048,-1509659,99156,-16414,907,810,213,165,140,163,138,163,151]],pk2 256 45 [[81854971194065504707621054288,-22294483622461830919544791,-27305358749988361989686684,1297001083499290146794249,73633122136154253913387,-8759564362810031955896,1158511078049187498876,-178025380903437809200,26514706119702130139,-5864507998657005547,-606852064134085518,79582087191513322,4290204481898395,-573487717712065,41390413416647,-6984846702493,830783668501,-80907000351],[49025871046547369111057,5252132098371985630200,-553697051070746456244,-56101721565235281794,1709275341289731915,-13006374401114000,23993114920966513,-2187868296112272,300589321446868,29125779821995,-18195085018556,-1130838537196,214734398265,2882090982,592741774,-109961375,5136628,-128181],[-151170197408823207,61552222626886001,5634541004796444,-370157628053985,-63615628717891,-583813275875,-42362604028,30927810406,-2919476165,1168420871,63237637,-27789919,-2270615,141441,12476,869,-66,42],[-1789780288688,-237709233493,48579801574,8003696486,26531807,-37459755,-3319032,60452,-5244,-2397,1830,215,2,82,32,93,48,76]],pk2 256 45 [[337713861331189957452168543414,31908603939365299170515925431,608952142989523825658020596,-84489725572967306128602421,-462833480349081088698494,-557573056418471412928187,80257188672579028916106,-11543448257452007125081,1765675890595110280249,65024072751695499912,-10090100443102649831,-3009100541893633003,-82571696122785269,-779352906258061,1359683987342699,-38807800515371,5869177724565,-116092345606],[-1838861721393721592948018,26233226945693100782960,27771058952314234618485,2460471400623846733119,10877419253993027259,-3500594665390046213,-980195052548359395,48474038544981506,-10884620192813055,2441431687891017,723872202365420,43165334378689,-4434231753741,-564918929005,-18977786655,1464171891,114151731,6165273],[-4539735585387518043,-2968053409729175739,-307328111327940833,4508993686101966,2747784788885845,188236689098770,564842981707,-573405813100,-52857701031,-47638864087,-4771864761,880986931,132758497,3338121,-815623,-79161,-10467,-7330],[93556133172966,15744161212409,-977312751738,-410645208114,-25100973107,752831239,276921622,9155886,719371,129873,-65446,-22973,-8778,-7830,-8381,-8147,-8666,-8485]],2900197670368689,10122369603415714,158346827688127911⟩
set_option maxRecDepth 100000 in
def stD_4 : St := ⟨pk2 256 45 [[74881631387528749379528790444,-584036768343703252156695196,-6902428775633866222199680,1374243801732599727874008,-22091970526645251293743,12359496393115578017143,-1602163093479487007205,240615955490446449790,-36681034886520297590,-769295065308749244,-183763625538683898,37647402578105651,4344113673356208,-61842191675627,5671331780395,-2993097077110,141584583716,-14009958117],[51502530293038558578750,1288603795995074242539,-405542159687545004390,-55452796921909461098,-1788187885202357123,-23861632161522419,21018306134977837,-131176231846568,200371351241053,-12212767426510,-13243068689363,-1494555046113,22768831160,9784371998,992345849,30054005,-2166551,-144771],[-19235940102133775,50357072596808898,7797300903552888,304627217004952,-37641857686415,-5530764223552,-410244955699,622576732,389887622,1065655903,174730348,-4009292,-2896215,-270003,-6597,1802,334,141],[-1799230318607,-480065474782,-18984361574,6650275436,1035838964,65006777,-2108791,-593794,-67669,-9393,350,466,184,161,149,163,153,165]],pk2 256 45 [[97387221891397079059631556803,2260182273088365635568803627,1159247203455556183056195,-6017583050712986512158012,138759413534702582412630,-44161320378691461348797,7058102262766452068512,-1020309974000895539820,154052934222250642252,-2041414340465245777,-2732716599117379167,-215371237800429767,13766429598896307,-148502492618107,147927686830773,-15090751675104,1107843220029,-62455000211],[-30417992094720707414385,19353826839907178484006,1939856981152071074103,4300002082606185274,-8365218983360520797,-454529533410020708,-14262827594419748,4274758370020123,-285422318814104,340668532958446,32801515201607,-3631840716085,-462122544863,-11652321813,2496430122,295495240,2180094,677222],[-1075145990827453021,-158790997684500265,4832820101857387,2426420279747387,110677423895085,-4907568507470,-1954451208090,-48042095543,-7730386976,-1093531369,416168651,97007376,-586590,-921236,-122942,-863,104,-267],[3684193035560,-738594261398,-238130476267,-12796969042,2478885194,381339219,23652873,-1709631,-211826,-39478,-6966,-372,-250,-278,-395,-266,-370,-324]],pk2 256 45 [[128326558531084775568411615081,477698763028126326937662341,-4002057034460880272274348,8226904822451433439164695,19696080517256619441972,-82693831018592743852407,7694924430097489743196,-1212902223019952172570,178942573149530848058,-2584181035390339927,21344699656865127040,54797506967821623,-188773693246395829,11452456174980944,-1578870738969185,203094926469201,-17120122589277,1138860608693],[-1030678193147680050022635,-102690651519075518917538,-1124355642777206029295,1050346338941875918513,53137956571481515060,1247965108618751700,-138318775203246642,-27221338641809944,639084721015356,-1872878164293007,25236944726882,30080761182015,1107875196235,90002154549,-14009898143,-2455994692,-18111499,-14445921],[7967296619901027975,345670953830948742,-121415158452012497,-17654648002048588,-530186291296081,44494842649996,16951872838610,568188327494,87048918313,-6177993216,-3706316257,-521466444,-7617615,5263101,1091191,34071,-2224,-2041],[-15639192721105,8233172098795,1914325185471,121757159097,-15616952737,-3605118433,-318016274,-323324,1856347,444921,62574,2151,-2361,-2429,-1434,-2541,-1785,-2222]],35475214766266676,204155703728134297,1936898224967972235⟩
set_option maxRecDepth 100000 in
def stD_5 : St := ⟨pk2 256 45 [[79228162514274886148015041434,27647348141546695,-37601464811024569,26865322828263253,-5348659309466563,-125605055187015208,2812526984345365,189905497608235422,18239716861624160,-261234580737051847,-5850331296689107,84683388413724133,6235869633947046,-585069460962326,64965238984680,-9590920147799,892966309139,-81671300664],[-20126416092059074,-37465595369274043,-32134965676300717,3646210706253660,-18051024781884725,-10783206197710530,-503596239809394,4209255191019088,-542027566853261,88818327031870,-9507237736811,-427508172505,18834945399,6131012820,575316819,81734482,-10157269,1132946],[-7526691685998792,-8547290285004525,3036742435924344,79388909970503,5958305203635,-2098765426474,-305200372354,-1015338704,662818737,-95443119,105009762,-3906293,-1198299,-171145,-16838,1696,27,45],[315528001676,-89546435998,-16355037483,1752057365,407961380,49691861,1765748,-408532,-26694,-8184,175,84,43,54,24,60,34,48]],pk2 256 45 [[102483241030734871427489723411,3272162663288032950899145522,48378778235174874922192851,-7734910258053529978685048,50157755074206129453212,-64717592362715272963116,8304997176687616755240,-1247256417984621370896,191477477957934115732,3923038459224307337,-1682711798902202403,-265663005352015026,-6593502530621823,-1077767696506017,169312365295615,-7612487836440,1359286854477,-54211725503],[-147795762153682827614552,6563629538637999238012,2343870451476156561827,185982226590612785849,4599210057850002516,54127161245850158,-86376882186215756,1833049915226078,-1199663159737221,269660108050412,48493162181120,3456451811756,-24597192753,-43161361301,-2740932530,-272345946,23113928,-942717],[-349120784840784162,-212672483358533145,-24494106466596697,-924505037643314,96334134821048,19377993915989,1266792100818,85237644452,-10987240144,-3119946254,-536083501,26410834,7263803,1043863,5626,-1454,-1820,-566],[5752492760052,1293604661445,69824486824,-17422137493,-3207140531,-302005604,-536399,1568505,317675,23190,199,-1804,-827,-656,-696,-629,-686,-679]],pk2 256 45 [[34702854989501078840833643329,-6182795154978933082742587042,446222075178537083626672298,2672193046153681705013947,-3069592064869446534321882,347141149031815180144547,-37426581709970680202695,5411016389694600684454,-833552608652454839438,65943566454657094465,3225393214315448992,-1554327003910355921,101136629826878593,10901185783930758,-2982942574767490,372189578538949,-38889796087339,3849713121154],[279300967830432250940673,-60977044380672828735598,783852142611023515855,385704747065893612483,-29537678584561272940,-191966447132802499,86116886092909412,-45314542914702274,13054040908797781,-3078389056780863,398484189067978,-24489661724129,-1266699099906,468116027794,-56067748381,5314513761,-481125758,28076127],[1839472062455858595,99895673444000469,-75566652800459178,8223132281316311,-46244088279576,-17899207253824,3710844836768,-1190863516397,236621373554,-27666355171,1552215999,165683238,-30642618,1568121,244554,-66260,12591,-1360],[-5988707803513,3071391056744,-596098991051,-10607351722,3789652196,-21250750,-5853497,-3693353,-140826,187500,-47290,6386,452,269,758,148,633,378]],148702148414749975,855763438093868752,8118933999726812837⟩
set_option maxRecDepth 100000 in
def dtD_0 : List SD := [
⟨pk2 256 45 [[29231890677,119984533,3193869,-359624,28457,-8018,1465,-258,42,-3]],4589,26409,28⟩,
⟨pk2 256 45 [[29858196313,122555252,3262299,-367329,29066,-8189,1497,-264,42,-3]],4589,26409,27⟩,
⟨pk2 256 45 [[31189690106,128020471,3407778,-383709,30363,-8555,1563,-276,44,-3]],4589,26409,29⟩,
⟨pk2 256 45 [[32819490082,134710109,3585849,-403760,31949,-9002,1645,-290,47,-3]],4589,26409,30⟩,
⟨pk2 256 45 [[34650128830,142224106,3785865,-426281,33731,-9504,1737,-306,49,-3]],4589,26409,32⟩,
⟨pk2 256 45 [[37872872296,155452104,4137981,-465929,36869,-10388,1898,-335,54,-4]],4589,26409,37⟩]
set_option maxRecDepth 100000 in
def dtD_1 : List SD := [
⟨pk2 256 45 [[40819071106,167545002,4459882,-502174,39737,-11196,2046,-361,58,-4]],3574,26409,43⟩,
⟨pk2 256 45 [[41880569593,171902004,4575861,-515233,40770,-11487,2099,-370,60,-4]],3574,33910,47⟩,
⟨pk2 256 45 [[40300520594,165416572,4403225,-495795,39232,-11053,2020,-356,57,-4]],3574,43542,46⟩,
⟨pk2 256 45 [[39180317794,160818614,4280832,-482013,38141,-10746,1964,-346,56,-4]],3574,55909,51⟩,
⟨pk2 256 45 [[36855352096,151275614,4026807,-453411,35878,-10108,1847,-326,52,-4]],3574,55909,48⟩,
⟨pk2 256 45 [[34021025029,139641902,3717129,-418542,33119,-9331,1705,-301,48,-3]],3574,55909,50⟩]
set_option maxRecDepth 100000 in
def dtD_2 : List SD := [
⟨pk2 256 45 [[30230662991,124084070,3302995,-371911,29429,-8291,1515,-267,43,-3]],3574,55909,49⟩,
⟨pk2 256 45 [[27950086484,114723270,3053820,-343854,27209,-7666,1401,-247,40,-3]],3574,55909,49⟩,
⟨pk2 256 45 [[25072253267,102910983,2739388,-308450,24407,-6877,1257,-222,36,-2]],3574,55909,46⟩,
⟨pk2 256 45 [[23251869656,95439079,2540494,-286055,22635,-6377,1166,-205,33,-2]],3574,55909,43⟩,
⟨pk2 256 45 [[21090789675,86568761,2304375,-259468,20531,-5785,1057,-186,30,-2]],3574,55909,38⟩,
⟨pk2 256 45 [[19919384332,81760638,2176387,-245057,19391,-5463,998,-176,28,-2]],3574,55909,34⟩]
set_option maxRecDepth 100000 in
def dtD_3 : List SD := [
⟨pk2 256 45 [[18481184861,75857438,2019250,-227364,17991,-5069,926,-163,26,-2]],3574,55909,32⟩,
⟨pk2 256 45 [[17238022681,70754784,1883422,-212070,16781,-4728,864,-152,25,-2]],3574,55909,32⟩,
⟨pk2 256 45 [[16449048968,67516381,1797219,-202363,16013,-4512,825,-145,23,-2]],4589,55909,26⟩,
⟨pk2 256 45 [[15867118236,65127801,1733637,-195204,15446,-4352,795,-140,23,-2]],4589,55909,25⟩,
⟨pk2 256 45 [[15310971051,62845053,1672873,-188362,14905,-4199,767,-135,22,-1]],5893,55909,22⟩,
⟨pk2 256 45 [[15149204028,62181068,1655198,-186372,14747,-4155,759,-134,22,-1]],5893,55909,22⟩]
set_option maxRecDepth 100000 in
def dtD_4 : List SD := [
⟨pk2 256 45 [[15069267574,61852962,1646464,-185389,14670,-4133,755,-133,21,-1]],5893,55909,22⟩,
⟨pk2 256 45 [[15090955751,61941983,1648834,-185656,14691,-4139,756,-133,21,-1]],5893,55909,22⟩,
⟨pk2 256 45 [[15466532467,63483566,1689870,-190276,15056,-4242,775,-137,22,-2]],5893,55909,23⟩,
⟨pk2 256 45 [[15869355726,65136985,1733880,-195230,15449,-4352,801,-142,23,-2,9],[-452156,10260,-885,432,-28,2]],5893,55909,24⟩]
set_option maxRecDepth 100000 in
def cfgE : Cfg := ⟨256,67,6,232,96,39,24,26,2,14,1⟩
set_option maxRecDepth 100000 in
def bxE : Bx := ⟨102501435252815075242839900160,3188933541200292509644750848,118842243771396509401088⟩
set_option maxRecDepth 100000 in
def ggE : Crv := ⟨102505396660955199978527162945,24,[34661016269312445142674702336,-6230270129946163684933894144,546634539352170498478833664,-28568870670279900127035392,709822742584185017335808,27299443240758214131712,-4783093950775744790528,406537166597475532800,-30715731177373929472,2460904386405605888,-237865128265580160]⟩
set_option maxRecDepth 100000 in
def stE_0 : St := ⟨pk2 256 67 [[79228162514264337593543950336]],pk2 256 67 [[102501435252815075242839900160,3188933541200292509644750848]],pk2 256 67 [[34668493380698690123231164352,-6019708382276880667275534175,510191279093999909131054538,-25755870782059050502823263,617956812344324942318476,22992549758919566502078,-3889392194666191950875,319341357415551186766,-23310613936010810321,1804647235592474212,-168306946926834560],[118842243771396509401088]],0,0,256⟩
set_option maxRecDepth 100000 in
def stE_1 : St := ⟨pk2 256 67 [[85043123352933827314205774390,522225229140351249652827593,-16261075979932667179751694,1168603171991694386777250,-217205499018510330589843,23285333364894038052269,-4469815266025604992149,145215632578321400361,23800123475158720928,-32164130615693442603,7341952021837170927,-1636280733492760716,153798899627956058,6821374454730893,-1427009945987061,-285319356125829,56208427826998,-384835939752,-1638999909233,658720506013,-130633379350,20772836928,-1578695203,-68323313,56018310,-7254730,282822],[-1251665598436849201879,120317555228761852722,-9657673777567643566,721788127568877662,-55614898706754542,-2516043262572785,1487094585800474,-421019945989662,64905571668635,-5883415220482,-977310151318,586851322895,-163810212933,30563047402,-3783533767,522776492,-82459091,11754195,-1217871,546,37016,-11382,2163,-348,1,-39,-34],[-69736783583199,12116626998188,-1353890303990,133945683523,-7640190502,-854683919,481267555,-107909711,16485829,-795596,-438597,194177,-47597,7838,-1064,80,-52,-35,-36,-34,-37,-34,-35,-36,-33,-32,-32]],pk2 256 67 [[82314414976636247966926981641,133005955905537167531506927,-24624122968944057319197688,3748017820919141660430470,1763991478908420256594775,21079626063797102604432,36708399089964071213915,4629834927727025519602,-476320844331505980945,381724153821371837033,-55553702575639769352,10399975958171183505,197251067709131852,-365614787580637062,7673491557471224,74359288598754,68099861033959,-28330722877200,4261875110407,-694266374675,5618809567,13334458270,-5777777128,1100428321,-165935884,12583804,-575338],[331897088862909941521,119735224943537736424,-15032349112541005645,891235705126640802,-384304840999587548,61330128481837855,-14796726692644194,1358439278406919,-46720224970361,-73464281453694,23913004590866,-5767367249114,825543840084,-39535348169,-265262039,180647137,-68300591,24982404,-5923434,1140391,-153419,11697,1789,-787,283,42,84],[-109420682959452,27462167529933,-3576675783146,340727063911,-43326618594,3465103736,-192774823,-93561658,30716755,-7775585,1295251,-131456,-15240,11381,-2377,534,2,88,70,63,76,83,79,75,72,66,67]],pk2 256 67 [[6358619355318871605983579744,-2385396474986308749472577856,461525534829131175316807754,-61399882524625305007994192,6505308037372768251979751,-619920830562180647814631,61850221868377244992372,-6635492054332078154505,659171758011593653742,-15561604242250834054,-16502295530540410478,6125146323972652338,-1355272152992454800,202575056196968582,-23012101854976624,3452542690137704,-837734404188046,177331556885958,-24277428065093,581795048781,759649949142,-265577232632,56897389349,-8847573688,954910879,-51784651,-3269182],[22772512296693290161806,-4823579607340022157552,598448672339403435739,-59176697677408255658,5933584024007082128,-631382407262123724,77273963792841208,-7563878694787933,426875139304198,147395041656715,-56864280127161,14296388419197,-2230733201947,175928910469,-4656480759,2410495784,-896494018,113216429,9751173,-9139543,2647433,-531357,75172,-6354,-272,132,-70],[3461206669214965,-958111954804490,153127396334313,-18814668045471,2175116537081,-233055500830,22908326937,-1003677585,-262698157,114347533,-25657751,4020942,-232772,-96984,34529,-7247,1279,-278,0,-47,-45,-54,-41,-49,-44,-38,-40]],49867127083,223476802911,368451839360⟩
set_option maxRecDepth 100000 in
def stE_2 : St := ⟨pk2 256 67 [[82164200648263338273066461707,118520233098109096531830446,-17384923327016502952980370,2472320693225220855067992,445440903946773426135449,-25185232468603353230644,17469723000905410187643,-7661641120014776149,-63107032560525449798,135120270571171675438,-29989849117614399023,6702896863854579389,-629418276222815592,-41352692505207664,5217828256015210,-1732519509874757,437036854050208,-81757402512687,9861913447948,-492352932368,-204891855939,75094643338,-16512990341,2434701564,-217421047,-5035353,5249363],[-1396823967451268100836,147538946937514929724,-9629728787968741173,890907821643413254,207048150055366219,-15892080035077431,4096921017321126,637273681918999,-299478118711183,93491557780463,-19509214799711,2526716918910,10152317431,-133008088150,26081907271,-4401684009,576032964,-24342683,-9295863,4005058,-854567,129238,-9049,-1456,673,-145,10],[120235788478630,-12617558124166,-134073018992,81909017065,-116386108137,29651761091,-7415596603,1198342069,-120036783,-13002717,10117069,-2993637,588572,-65778,3407,824,-356,66,-24,-8,-5,-4,-5,-8,-9,-11,-8]],pk2 256 67 [[64026987434194246769123409431,-955244108725460434259747197,42841826078687026995562285,-4440485753819316173870442,137712041199502938690284,-124973509201144508114288,10472283451037717448209,-3363248816258514020730,320181718556517362123,-28537319976790322368,-6881685639969852643,4022676099200873981,-1028603524095182836,215223056882678897,-10553812724655894,4265851335766645,-792174460552885,64737532803125,5183282257361,-4528755781349,1097752129051,-206980105090,24877138382,-2256169306,108390335,-46078310,14817048],[1657938072803819041588,-329401752181215395261,43898213942346874634,-4131524993509790733,881427780506825983,-76212366942823584,11902649556346966,730010833622754,-429888159372343,151047690235936,-30689985569733,4283137879649,-41796459294,-185898362720,34005107966,-5483860364,803109850,-87166585,6252958,780611,-304206,59770,-5212,-57,241,128,97],[437279495045012,-94880367865839,13299904824587,-1723911198494,110939551139,5050502724,-5554141552,1282732933,-191224387,5571432,6969415,-2694583,625128,-91626,10908,-690,133,122,123,119,114,112,110,117,119,110,106]],pk2 256 67 [[32767767344038852130426253231,-7380913838223774429500519459,780876869243621784169850399,-55619024572051353841865586,-6863848826706948272607778,2560950785277737536828300,-588210035960244761641813,75982085422731568621225,-2054639716628193361217,-2840495121225798149463,1102285936188910829981,-261874399956340133694,41196222506225619843,-2170386070234061037,-442399924270597400,155882517670920130,-30525626021397612,4073553376582344,-269868332437687,-54584321509617,25322516610059,-5916521348549,934117500521,-87281802606,-2858250186,2972497649,-644535430],[106280354273862255894687,-3856943516220114928208,-305962744767695029334,21500342833407923830,-35069839840848197130,2589789664584889935,-652021791864688694,-46715571496439072,24125040566486219,-8980731695745734,1863562723359414,-263600842711282,2982398961124,11610475826949,-1912865946248,279406950612,-28409197255,-800306148,977599282,-295684062,52127981,-6187504,-19437,201943,-59019,8628,-1765],[-20751679015409440,3039893798661254,-261791066826874,27769418131092,6943185118546,-2202303409330,611771377214,-94845321820,8661352071,1602508088,-954542421,269570298,-50710968,5181165,-184095,-92119,31174,-7358,-33,-917,-943,-954,-898,-911,-894,-804,-815]],1241024164231,4331465198205,67758222654285⟩
set_option maxRecDepth 100000 in
def stE_3 : St := ⟨pk2 256 67 [[76929607597872844817739860633,508945757555274323002092088,-27356711940789866777135438,-2594991165686977920198499,1769553090526177922941069,-414400941231095099798308,75078718345865751679530,-8126830101445760785988,-168295489651904536386,445572575134478590854,-146612598438387554943,32712200491773568031,-4579786255635004469,106602533153487826,96716319128885147,-24355909181987431,4097173087504238,-483862568084629,15685938916251,10989145903905,-3935511599966,825050620104,-117086893714,6979505363,1806646425,-739714063,147055558],[-12017048588196548898648,-488398686192216772157,154387861679222175781,-15207167459047149189,5917391710925508323,-352224257455263528,53709821734944224,19161456521991648,-5749491836569054,1648166462034334,-270970056766024,26161456271021,4744722600271,-2879996977987,490203340235,-60958767973,3490383266,969209313,-425048152,100184177,-16146007,1437643,155490,-101803,26442,-4228,552],[2636258039121586,-990139613323870,109177111683226,-3641665815804,-477307921787,754557296817,-176557930925,36279621928,-4444070115,-68375608,228615809,-84275049,19216175,-2993148,134504,50692,-20572,5217,-699,231,152,141,144,148,145,132,130]],pk2 256 67 [[71277809184002738327375043227,255960190552901946338349319,27988956290091127799337444,-10864989928499319269741028,-324422719394947323858825,-154121385951872170989806,-20743453645753268408817,-3101568397213513466117,-220984867133867764088,-179979740555397058740,20119634971298079878,-6934415959246289135,166700765821308637,61832293695119680,68328913696350927,-15491902840069713,1711757663789496,-27865094321552,-39440127865092,14199527997133,-2928946334398,459860096082,-36547458203,-4835528694,3158552433,-874544386,174771842],[-5963202262289270456473,-707970752453162245729,171670275130522641890,-24994180640122752955,3899929403980420250,-450371108424680011,11150811091818067,16852232248677817,-5152084102032126,1372019308916377,-199350460547962,17777313754346,5203992542301,-2508071634203,579478321905,-73440841878,3911185934,1183683283,-589773408,140934235,-24775229,2479950,151560,-151972,44309,-8190,1175],[-1883740892754621,-1352580244674378,207959942998082,-7018711227163,3151089956043,793699012636,-195167147581,60422003299,-10250621863,1103089633,94899500,-96374403,30351287,-6629710,568343,38863,-33070,10251,-1761,451,180,175,189,208,201,201,197]],pk2 256 67 [[237698714087402926822428894604,-40176647211723281341240409894,1728258028196748371524980426,307854591400987389874167408,-131498414441410714555970273,27043052323819629993605147,-4626194235624104741241580,445315365303338142803890,23277637245026124927296,-29302858102441062702639,9129292649787630731929,-1962265509152645756756,265707110945483831690,-2701198312143796691,-7427675229790412209,1958676642116229750,-319084455652226978,34314498464364433,-176991127580991,-1071891197568746,339194013262264,-67762397572365,9030822235420,-367098687685,-210886252225,77159613456,-15731279522],[836761360362868308272227,25460220138147638618661,-13428013190479412760424,1944198814918044124100,-436537974212732088395,38156505474940966773,-2143532788247153486,-1716566581625364126,553570100059339329,-144106951808362074,23334691877149237,-2091814894523026,-460129993163592,260846856355712,-54873799914360,7178266623763,-388790347276,-122498338236,54143735245,-12852608495,2131291510,-195990664,-19398794,14072001,-3827820,669142,-82316],[47430846496851254,110379213863018143,-17895187299041600,901090460177282,-64603401570871,-80850341459338,21965553819453,-5477843286805,828854738482,-64809558156,-18038302800,9856638783,-2797043055,546213718,-46263025,-5552875,3449655,-948841,163109,-32279,-11738,-10815,-11666,-11958,-11687,-10908,-10805]],104068796006363,282937039142299,5682013980390356⟩
set_option maxRecDepth 100000 in
def stE_4 : St := ⟨pk2 256 67 [[72056488944099200124335194751,1809828240216693993425695816,-92264631926703003527185175,-20337668297257959407169720,7240835296912956076724501,-1530157977340299581112253,225872608296791235959369,-18606868241478267343755,-2703353251909891591511,1666924483539464905575,-467231538726835021528,90521160084571672716,-10846676797170913788,-366596394466105545,577334657756050717,-162214180549564841,28084570681026737,-2706053693172285,-213248661035891,175931915343066,-49497125533762,9308223838288,-1067384005036,-34525148705,58682078307,-18950065854,4008982403],[-36475375686183217307049,348049047952529523551,636140858117774458245,-191423161943903610472,40315274656804779638,-5348068224043340108,232139231258133270,176481840785886918,-69631168819267032,17763570201012882,-3035634765758378,271296758839635,55298047037765,-34133749507138,9595808797384,-1739178131454,161085097851,22117371035,-14903068273,4165797604,-780498990,84200853,5876345,-5887096,1797247,-360809,45061],[-21602141283567356,-2645952767715593,2216229770140354,-529093018743334,70836496566564,791607551135,-4003755212484,1457011141505,-332994529318,50812706204,-1478293439,-2103073715,898759047,-231912529,39206016,-2192336,-1194135,538225,-134549,22876,-962,3,794,503,564,523,516]],pk2 256 67 [[80933833422653927092922250054,86733144411780614687668939,-110299106749496438700315269,-4898159476985552070967168,3546085657067644349458285,-864303234312862048965070,104758557631619573675009,-3923347931293910263795,-3141606700114889956241,992173079124652811224,-210799750349681190276,26497236480394633037,-1533665164274947857,-651471929508932866,686522909345300327,-276554651096731532,61065784377067431,-7356257844717490,-288434393144877,424871602088256,-132279523554755,26811688469542,-3412788035649,-13732175177,161622014791,-57109041522,12919584715],[4753420507186518403402,6870128787937784117788,-274153062362117528885,-327918436511814920211,75440355402882517855,-15029816022198662288,968276483645296219,256077537967565574,-150788474691673199,40724141627401771,-7791254044130304,845584509040666,77276034406623,-73989427827325,25617028541820,-5415963652165,622979902038,41482629417,-43271964056,13109673749,-2585651560,303870144,11769169,-18058592,5805254,-1211064,158516],[-80243430207862625,9945927284114329,4566126085299361,-1836852945913044,293252592179048,-15933339255569,-10213626610302,4416086023570,-1096734598163,181076971351,-10226316569,-5598726800,2721291213,-743313200,136025944,-9886849,-3537838,1753622,-448919,74392,-4754,-1669,957,-61,167,152,163]],pk2 256 67 [[386791427340311607037145110425,-86569091521979048020503437378,7938481678122621270040178555,664594788821868685632858243,-443910999470215486581110082,109690489671888775816993699,-18057166660076884445022263,1574108344173717932134980,202033829531208294368425,-133944362124676610147437,37034622271197455087528,-6989445166400596245785,790097315079698828250,40042507470956564363,-54265820220956607013,18176628465374182810,-3884056251917981156,500181735953298663,7858318441696563,-26059426006505948,8754264128871100,-1864880735942136,250612800634582,-1694576927527,-11174454533227,4081314930942,-934998754504],[1639577835969289270699869,-181506165264710335491965,-5036831437340136441240,14822605607632308954514,-4677876016845098403871,925141875174303751105,-93104649954352036599,-12585413138927080217,9219826899325483852,-2760065702558811262,550481302611799918,-64285558570483269,-4432833190941500,5029472264326149,-1695983453371817,371210088640412,-48490066044496,-1298847761730,2921442425200,-992167877591,213848428522,-28351202041,-253317017,1478554820,-521517616,116124434,-16518422],[2692752211355453546,-511448566341494772,-144908491340575939,89923525318032979,-21248157480170639,2629217031981261,320828757993255,-270020883812524,84805675925140,-17133570790613,1793270617021,269805262366,-206111591731,64894711707,-13621440233,1581702368,156685925,-146477020,46622045,-9654467,1095355,60778,-117022,-24,-33441,-25881,-26425]],7443497680015662,20237009317542580,406404796671870715⟩
set_option maxRecDepth 100000 in
def stE_5 : St := ⟨pk2 256 67 [[73048455539700716639996047464,1789487242354955398896311470,-138203085390970480498051174,-15755982424024014343474683,8249839133830540784451462,-2071092160836000195096448,356115159786540733945990,-35929889082459897669753,-3017448019699467141449,2591234401753583807322,-771221438476685304525,152706733828803716088,-18707873179794459923,-500861791817043859,1281643927306410086,-495119996695896532,120813325994419415,-19059979158814996,744855189575593,723680655576629,-309511779081897,78034122164182,-13091761281885,843876962599,364947522889,-180883591438,48881240859],[-32022410261078352615629,3304934362352736372869,-240295840541358796486,-276174780355136487725,106111670102200981346,-26855888702202546936,4029111641498979095,-44250730397309706,-212857978148561625,85298848471427716,-21046063879725158,3397101409481652,-134256593946843,-138673893611427,63049403203953,-16691888272629,2898594267803,-185426427737,-89693564764,44691564912,-12210600691,2226131466,-183765056,-51398881,29702779,-8557993,1655009],[-52896466096723395,20294219041700202,1415835030355844,-2064939683629354,673709037641721,-144917955287124,10302179164264,5420963442367,-2982209613006,872310670890,-165532653457,11982632394,5633011458,-3056149425,894893358,-172978397,14866508,4578299,-2739392,821707,-163352,17004,3704,-1596,1274,429,586]],pk2 256 67 [[96825285167508901169182928866,-4452191992864127499678907426,173097387419505120010832685,63715407599756677458902678,-18776079510599095542064325,3028795733050388861314334,-229592712840215751774764,-28586846432845730693857,14623300282296994102338,-2953326540302206681958,306150241957958644952,19849404017577881325,-18388900845141239233,4857648246755015192,145995053593838712,-644851476887325505,272820283036564752,-66035680373486606,8422834055188037,818609430842908,-831217336781083,275411001820870,-58640092146326,6945846787116,628917779334,-629074404899,206241038615],[98868765928013868104461,3304478449876524133284,-4159281044108050056667,594857139717583476502,31601904862382635052,-52603038285824040361,15574151521061417906,-2562784509751920045,-39683084258441680,172030398459567058,-65144236344495485,14898772274634184,-1923671729910035,-139264724083473,175970802373443,-62175404728287,14038225395719,-1797835361718,-132697812807,159350753318,-54758616600,12122250806,-1554648150,-93700560,125680994,-43464387,9708368],[12267840433558676,73569188310046437,-17758496775594011,-1116642475259531,1812382046546045,-669695415027548,128386087632121,-3281496254973,-8149515476878,3598631217048,-925924928114,137262395939,5364554618,-11255640951,4282525246,-1026962851,144498274,6670606,-11853500,4377069,-1029509,142342,4430,-11937,2941,-1869,-790]],pk2 256 67 [[178178948029517468900059664950,-14925247842804560660002877897,898477133360506877112767429,-12640841523495764882024447,-47702219165155361077494256,22296069464645772357352115,-5925628654565031365790080,985577164330233856424927,-54682156334103996788627,-30645228196885774020862,13929531193780814168801,-3564645476195110040861,615926168063233918625,-46611146312076068119,-26927223082844522370,16425491396148674867,-5144762502383379494,1054703585565932283,-110185818245651115,-18800033989383164,13923768634713983,-4417034359755862,938881880281470,-115807773257965,-8223914232136,9824935448364,-3378630911839],[121437506807885124584195,-54965969788587952712979,40373508321971040650006,2109088334523933383768,-2577433353289329199777,990234168113607558194,-215562639604315507391,25562329758612628101,3671454259912856143,-3114069643879391479,1041684078488844595,-229439530543514061,28592656725718134,2529928813645619,-2843312230968186,997011034096455,-229988677017185,32313763061019,1021227668394,-2415041721264,922196453434,-226812828691,35580856272,-557870523,-1943610229,819640707,-213105190],[825141991773901886,-1132345710595360125,59146433072279963,41191054674401482,-24136947680091868,8830952460755221,-1794941145390620,103280994955127,103691971815400,-53730877752237,15908134815573,-2971890738444,140103893403,150122715544,-74016023051,21211856736,-3973009511,245808886,163359825,-85197259,24918036,-4836051,375696,142066,-98395,16062,-16070]],106735150992916155,614248285938725486,5827593317248973895⟩
set_option maxRecDepth 100000 in
def stE_6 : St := ⟨pk2 256 67 [[79228162514275322752238649250,-13701749559103408,-34483258681341668,5455394521501147,-14041342486495273,76061805182002540,-42016600678373790,-235280533372681795,170283396280668893,657949055332118178,-392302595078821829,-783216765524741381,406120571491006564,499579404638419098,-317365305593113312,-81932482719086966,68591604209408882,-17690030052576885,2321402809216823,151028732113595,-196956765265307,68034100247843,-15086786897587,1953786705393,100545013664,-149459498537,52224159824],[3870087424986065,10710887278100948,25513179051374218,14907845148164874,38190192200419042,-309158023982445,20839904249498404,-30472761528577559,-1054626277159259,15059736243033618,-10233919707808999,2748539261354987,-358802224128329,-28082662922397,35260785516573,-13467093499552,3154449340822,-437828404331,-17960106365,34688473199,-12928158586,3099544084,-463094206,-567679,28033825,-11240581,2844111],[-48083602546069052,9953893862230535,2526265303265699,259475996996432,467431766197409,-62702807987135,22119880509313,577558239759,-1157515703865,643698153380,-188038713017,31360613152,-569690612,-2108994936,931955384,-255013592,44402623,-1584176,-2329619,1085418,-302999,55820,-3432,-2016,1235,-194,198]],pk2 256 67 [[107106145846973564622507196700,-8758070518022621813963293568,830078001283821722262108098,55589952356517777230533914,-41830474383545447078980456,11341968261715135639145388,-2078512290286426397643261,235546280273076442806857,9824204751563823192963,-13977970418792334255374,4503822046086147865822,-950754649908291562641,127505612379702678598,-486428407270073725,-5956196592668949925,2253512330901648680,-556822677493735715,95685158700064267,-6580211866867617,-2739193654204942,1399475390254912,-383132034415296,70378402104215,-6277058111824,-1368299644765,855910296101,-253041574409],[170573570497538872412930,-17546876092066171923758,-576369038042649478711,1131256279865086454993,-438860066270138477114,103544699697272459682,-16164658283526796089,227552011529560187,814340883116886209,-341917775210372237,89813393229243729,-16195163048785759,1148884842308390,509884088556658,-271674588417587,78555210419780,-15417258124394,1516974616940,304479859029,-208949265043,65019288957,-13618998740,1618647822,151595954,-153151491,50912215,-11038265],[279011205984481725,-48725851443839025,-4271436643866434,6764825367670900,-2599561893994321,638293950793919,-75098700533798,-13114743354848,11568931302139,-4016383121689,952862060668,-125006704076,-12142903213,13734938008,-4940969699,1164395554,-162719486,-7460081,13509659,-5033569,1198644,-177112,-5141,9280,-6857,-1140,-2374]],pk2 256 67 [[26938494869380644406960947275,12871476977364295735595824191,1824739292625106861500707470,-216458193041326064479564474,-40660276524452927364324593,4852312209783987964451474,608034889789311510183517,-205549342868021357846078,11078035318511002227857,1840756433321081141647,-408673015825106323876,-461995313677867979,8678239340204956652,-6398568568928608688,454583936922760509,1680080116099605813,-89619615390282233,-91159014693253450,6191285452046657,3081485245776887,-536986885030173,-19062745427261,17479271523751,-2310288957413,23226619967,31694912402,-2709000236],[-250759556685651124753555,-92895860275934004820728,-1611623885335696653018,3151272557866905729904,48121533358508717574,-63466877530283512144,9104213065601017593,1199340438268905641,-80054700555033115,-84185207279632964,33862307902809460,7206986691068525,-1421320725389155,-228177152898931,51255793248686,-6433710417055,2289641808692,758999126042,-266935462077,9983922199,6029369524,-1189334112,75530619,-7227560,-2563061,4212952,-1264067],[1166930856361859789,239735161603102105,-89654749762934610,-29678718378512917,-4533277903101279,-1052713803513025,-206972611575966,-31190237764343,-4159090352709,-376372538378,-386350680016,6171150370,31343907776,-2856323751,-279717182,151526695,-40209096,2327430,1371122,-566937,123403,-780,-2272,5253,2784,2890,2658]],801330028273658798,4611560406852218060,43751523975343739946⟩
set_option maxRecDepth 100000 in
def dtE_0 : List SD := [
⟨pk2 256 67 [[16245116655,-15199599,2859691,-1680132,-1012003,108164,-38809,2023,-22,-229,62,-14,2]],4589,7566,17⟩,
⟨pk2 256 67 [[17104880558,-16004030,3011039,-1769052,-1065563,113888,-40863,2130,-23,-241,66,-15,2]],4589,7566,16⟩,
⟨pk2 256 67 [[17914499878,-16761543,3153559,-1852786,-1115999,119279,-42797,2231,-24,-252,69,-16,2]],4589,7566,15⟩,
⟨pk2 256 67 [[19395987388,-18147683,3414352,-2006007,-1208289,129143,-46337,2415,-26,-273,74,-17,2]],4589,7566,15⟩,
⟨pk2 256 67 [[20852149021,-19510128,3670685,-2156609,-1299002,138839,-49815,2597,-28,-294,80,-18,2]],4589,7566,15⟩,
⟨pk2 256 67 [[22362650415,-20923415,3936585,-2312830,-1393100,148896,-53424,2785,-30,-315,86,-20,2]],4589,7566,16⟩]
set_option maxRecDepth 100000 in
def dtE_1 : List SD := [
⟨pk2 256 67 [[24780137918,-23185316,4362145,-2562856,-1543699,164992,-59199,3086,-34,-349,95,-22,3]],4589,7566,18⟩,
⟨pk2 256 67 [[27056137547,-25314835,4762798,-2798249,-1685484,180146,-64637,3369,-37,-381,104,-24,3]],3574,12475,21⟩,
⟨pk2 256 67 [[30319376774,-28368056,5337238,-3135745,-1888771,201874,-72432,3776,-41,-427,116,-27,3]],3574,26409,29⟩,
⟨pk2 256 67 [[33041886098,-30915347,5816492,-3417318,-2058372,220001,-78937,4115,-45,-466,127,-29,4]],3574,43542,38⟩,
⟨pk2 256 67 [[32146840189,-30077906,5658934,-3324749,-2002614,214041,-76798,4003,-44,-453,123,-28,3]],3574,55909,39⟩,
⟨pk2 256 67 [[30622430459,-28651605,5390586,-3167088,-1907650,203891,-73156,3813,-42,-432,118,-27,3]],3574,55909,38⟩]
set_option maxRecDepth 100000 in
def dtE_2 : List SD := [
⟨pk2 256 67 [[29757653917,-27842485,5238356,-3077650,-1853778,198133,-71091,3706,-40,-419,114,-26,3]],3574,55909,39⟩,
⟨pk2 256 67 [[28684408986,-26838313,5049429,-2966651,-1786919,190988,-68527,3572,-39,-404,110,-25,3]],2784,43542,40⟩,
⟨pk2 256 67 [[28264869208,-26445774,4975575,-2923260,-1760783,188194,-67524,3520,-38,-398,109,-25,3]],2784,43542,42⟩,
⟨pk2 256 67 [[28434927545,-26604888,5005512,-2940848,-1771377,189326,-67931,3541,-39,-401,109,-25,3]],2784,43542,44⟩,
⟨pk2 256 67 [[28706198658,-26858700,5053264,-2968904,-1788276,191133,-68579,3575,-39,-405,110,-25,3]],2784,43542,48⟩,
⟨pk2 256 67 [[29204114670,-27324571,5140915,-3020401,-1819294,194448,-69768,3637,-40,-412,112,-26,3]],2784,55909,51⟩]
set_option maxRecDepth 100000 in
def dtE_3 : List SD := [
⟨pk2 256 67 [[29505755720,-27606798,5194014,-3051598,-1838085,196456,-70489,3674,-40,-416,113,-26,3]],2784,55909,53⟩,
⟨pk2 256 67 [[25929963180,-24261140,4564553,-2681776,-1615328,172648,-61946,3229,-35,-365,100,-23,3]],2784,55909,48⟩,
⟨pk2 256 67 [[24002228272,-22457472,4225206,-2482402,-1495239,159812,-57341,2989,-33,-338,92,-21,3]],2784,55909,46⟩,
⟨pk2 256 67 [[21527525545,-20142038,3789575,-2226459,-1341075,143335,-51429,2681,-29,-303,83,-19,2]],2784,55909,43⟩,
⟨pk2 256 67 [[19985460345,-18699219,3518119,-2066972,-1245011,133068,-47745,2489,-27,-282,77,-18,2]],2784,55909,41⟩,
⟨pk2 256 67 [[18080022778,-16916413,3182697,-1869905,-1126310,120381,-43193,2252,-25,-255,69,-16,2]],2784,55909,39⟩]
set_option maxRecDepth 100000 in
def dtE_4 : List SD := [
⟨pk2 256 67 [[17007883854,-15913276,2993964,-1759020,-1059520,113242,-40632,2118,-23,-240,65,-15,2]],3574,55909,36⟩,
⟨pk2 256 67 [[15857309019,-14836750,2791424,-1640023,-987844,105582,-37883,1975,-22,-224,61,-14,2]],3574,55909,31⟩,
⟨pk2 256 67 [[14723962264,-13776345,2591917,-1522808,-917241,98036,-35175,1834,-20,-208,57,-13,2]],3574,55909,29⟩,
⟨pk2 256 67 [[14120244415,-13211481,2485642,-1460369,-879632,94016,-33733,1758,-19,-199,54,-12,2]],4589,55909,28⟩,
⟨pk2 256 67 [[13479529597,-12612002,2372854,-1394104,-839718,89750,-32202,1679,-18,-190,52,-12,1]],4589,55909,24⟩,
⟨pk2 256 67 [[13078405563,-12236694,2302243,-1352619,-814730,87079,-31244,1629,-18,-184,50,-12,1]],5893,55909,21⟩]
set_option maxRecDepth 100000 in
def dtE_5 : List SD := [
⟨pk2 256 67 [[12910331998,-12079438,2272656,-1335236,-804260,85960,-30843,1608,-18,-182,50,-11,1]],5893,55909,20⟩,
⟨pk2 256 67 [[12721729404,-11902973,2239456,-1315730,-792511,84704,-30392,1584,-17,-179,49,-11,1]],5893,55909,20⟩,
⟨pk2 256 67 [[12807038821,-11982792,2254473,-1324553,-797825,85272,-30596,1595,-17,-181,49,-11,1]],5893,55909,21⟩,
⟨pk2 256 67 [[13131692348,-12286551,2311623,-1358130,-818050,87434,-31371,1635,-18,-185,50,-12,1]],5893,55909,22⟩,
⟨pk2 256 67 [[13380682179,-12519516,2355454,-1383881,-833561,89092,-31966,1666,-18,-189,51,-12,1]],5893,55909,22⟩,
⟨pk2 256 67 [[13869477353,-12976853,2441498,-1434433,-864011,92347,-33136,1727,-13,-195,47,-13,9,6,-6],[-53272,-33159,2387,2563,138,164,7,3,1]],5893,55909,23⟩]
set_option maxRecDepth 100000 in
def runA_0 : runs fd cfgA dtA_0 stA_0 stA_1 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_1 : runs fd cfgA dtA_1 stA_1 stA_2 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_2 : runs fd cfgA dtA_2 stA_2 stA_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_3 : runs fd cfgA dtA_3 stA_3 stA_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_4 : runs fd cfgA dtA_4 stA_4 stA_5 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_5 : runs fd cfgA dtA_5 stA_5 stA_6 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runB_0 : runs fd cfgB dtB_0 stB_0 stB_1 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runB_1 : runs fd cfgB dtB_1 stB_1 stB_2 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runB_2 : runs fd cfgB dtB_2 stB_2 stB_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runB_3 : runs fd cfgB dtB_3 stB_3 stB_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runB_4 : runs fd cfgB dtB_4 stB_4 stB_5 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_0 : runs fd cfgD dtD_0 stD_0 stD_1 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_1 : runs fd cfgD dtD_1 stD_1 stD_2 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_2 : runs fd cfgD dtD_2 stD_2 stD_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_3 : runs fd cfgD dtD_3 stD_3 stD_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runD_4 : runs fd cfgD dtD_4 stD_4 stD_5 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runE_0 : runs fd cfgE dtE_0 stE_0 stE_1 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runE_1 : runs fd cfgE dtE_1 stE_1 stE_2 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runE_2 : runs fd cfgE dtE_2 stE_2 stE_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runE_3 : runs fd cfgE dtE_3 stE_3 stE_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runE_4 : runs fd cfgE dtE_4 stE_4 stE_5 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runE_5 : runs fd cfgE dtE_5 stE_5 stE_6 = true := by decide +kernel
set_option maxRecDepth 100000 in
def kA : cfgOk cfgA = true := by decide +kernel
set_option maxRecDepth 100000 in
def iA : iniOk fd cfgA bxA stA_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem goA : Goes fd cfgA stA_0 stA_6 :=
  (((((goes_of_runs kA (by simp [dtA_0]) runA_0).trans
    (goes_of_runs kA (by simp [dtA_1]) runA_1)).trans
    (goes_of_runs kA (by simp [dtA_2]) runA_2)).trans
    (goes_of_runs kA (by simp [dtA_3]) runA_3)).trans
    (goes_of_runs kA (by simp [dtA_4]) runA_4)).trans
    (goes_of_runs kA (by simp [dtA_5]) runA_5)
set_option maxRecDepth 100000 in
theorem okA : RunOk fd cfgA bxA stA_0 stA_6 := ⟨kA, iA, by decide +kernel, goA⟩
set_option maxRecDepth 100000 in
def kB : cfgOk cfgB = true := by decide +kernel
set_option maxRecDepth 100000 in
def iB : iniOk fd cfgB bxB stB_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem goB : Goes fd cfgB stB_0 stB_5 :=
  ((((goes_of_runs kB (by simp [dtB_0]) runB_0).trans
    (goes_of_runs kB (by simp [dtB_1]) runB_1)).trans
    (goes_of_runs kB (by simp [dtB_2]) runB_2)).trans
    (goes_of_runs kB (by simp [dtB_3]) runB_3)).trans
    (goes_of_runs kB (by simp [dtB_4]) runB_4)
set_option maxRecDepth 100000 in
theorem okB : RunOk fd cfgB bxB stB_0 stB_5 := ⟨kB, iB, by decide +kernel, goB⟩
set_option maxRecDepth 100000 in
def kD : cfgOk cfgD = true := by decide +kernel
set_option maxRecDepth 100000 in
def iD : iniOk fd cfgD bxD stD_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem goD : Goes fd cfgD stD_0 stD_5 :=
  ((((goes_of_runs kD (by simp [dtD_0]) runD_0).trans
    (goes_of_runs kD (by simp [dtD_1]) runD_1)).trans
    (goes_of_runs kD (by simp [dtD_2]) runD_2)).trans
    (goes_of_runs kD (by simp [dtD_3]) runD_3)).trans
    (goes_of_runs kD (by simp [dtD_4]) runD_4)
set_option maxRecDepth 100000 in
theorem okD : RunOk fd cfgD bxD stD_0 stD_5 := ⟨kD, iD, by decide +kernel, goD⟩
set_option maxRecDepth 100000 in
def kE : cfgOk cfgE = true := by decide +kernel
set_option maxRecDepth 100000 in
def iE : iniOk fd cfgE bxE stE_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem goE : Goes fd cfgE stE_0 stE_6 :=
  (((((goes_of_runs kE (by simp [dtE_0]) runE_0).trans
    (goes_of_runs kE (by simp [dtE_1]) runE_1)).trans
    (goes_of_runs kE (by simp [dtE_2]) runE_2)).trans
    (goes_of_runs kE (by simp [dtE_3]) runE_3)).trans
    (goes_of_runs kE (by simp [dtE_4]) runE_4)).trans
    (goes_of_runs kE (by simp [dtE_5]) runE_5)
set_option maxRecDepth 100000 in
theorem okE : RunOk fd cfgE bxE stE_0 stE_6 := ⟨kE, iE, by decide +kernel, goE⟩
set_option maxRecDepth 100000 in
def f0 : finOk fd cfgA stA_6 ggA (2 ^ 40) bxA.dI = true := by decide +kernel
set_option maxRecDepth 100000 in
def m0 : cmpt cfgA bxA stA_0 ggA (2 ^ 40) = true := by decide +kernel
set_option maxRecDepth 100000 in
def v0 : cov cfgA stA_6 bxA = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ar0 : ArOk fd cfgA stA_6 cfgA bxA stA_0 ggA (2 ^ 40) := ⟨rfl, f0, m0, v0⟩
set_option maxRecDepth 100000 in
def f1 : finOk fd cfgA stA_6 ggA (2 ^ 40) bxB.dI = true := by decide +kernel
set_option maxRecDepth 100000 in
def m1 : cmpt cfgB bxB stB_0 ggA (2 ^ 40) = true := by decide +kernel
set_option maxRecDepth 100000 in
def v1 : cov cfgA stA_6 bxB = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ar1 : ArOk fd cfgA stA_6 cfgB bxB stB_0 ggA (2 ^ 40) := ⟨rfl, f1, m1, v1⟩
set_option maxRecDepth 100000 in
def f2 : finOk fd cfgB stB_5 ggD (2 ^ 40) bxD.dI = true := by decide +kernel
set_option maxRecDepth 100000 in
def m2 : cmpt cfgD bxD stD_0 ggD (2 ^ 40) = true := by decide +kernel
set_option maxRecDepth 100000 in
def v2 : cov cfgB stB_5 bxD = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ar2 : ArOk fd cfgB stB_5 cfgD bxD stD_0 ggD (2 ^ 40) := ⟨rfl, f2, m2, v2⟩
set_option maxRecDepth 100000 in
def f3 : finOk fd cfgD stD_5 ggE (2 ^ 40) bxE.dI = true := by decide +kernel
set_option maxRecDepth 100000 in
def m3 : cmpt cfgE bxE stE_0 ggE (2 ^ 40) = true := by decide +kernel
set_option maxRecDepth 100000 in
def v3 : cov cfgD stD_5 bxE = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ar3 : ArOk fd cfgD stD_5 cfgE bxE stE_0 ggE (2 ^ 40) := ⟨rfl, f3, m3, v3⟩
set_option maxRecDepth 100000 in
def f4 : finOk fd cfgE stE_6 ggA (2 ^ 40) bxA.dI = true := by decide +kernel
set_option maxRecDepth 100000 in
def m4 : cmpt cfgA bxA stA_0 ggA (2 ^ 40) = true := by decide +kernel
set_option maxRecDepth 100000 in
def v4 : cov cfgE stE_6 bxA = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ar4 : ArOk fd cfgE stE_6 cfgA bxA stA_0 ggA (2 ^ 40) := ⟨rfl, f4, m4, v4⟩
set_option maxRecDepth 100000 in
def f5 : finOk fd cfgE stE_6 ggA (2 ^ 40) bxB.dI = true := by decide +kernel
set_option maxRecDepth 100000 in
def m5 : cmpt cfgB bxB stB_0 ggA (2 ^ 40) = true := by decide +kernel
set_option maxRecDepth 100000 in
def v5 : cov cfgE stE_6 bxB = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ar5 : ArOk fd cfgE stE_6 cfgB bxB stB_0 ggA (2 ^ 40) := ⟨rfl, f5, m5, v5⟩

set_option maxRecDepth 100000 in
theorem fd_ok : FdOk fd := Fd.ok_spec (by decide +kernel)

set_option maxRecDepth 100000 in
theorem chaotic : OMA.S_chem_chaos_no_positive_nonlinear_term.Chaotic (OMA.S_chem_chaos_no_positive_nonlinear_term.field (sysP fd)) := by
  obtain ⟨Φ, C⟩ := exists_CF fd_ok
  obtain ⟨h1, h2, h3⟩ := chaos_data C
  exact ⟨_, Φ, h1, h2, h3, ent4_of C okA okB okD okE ar0 ar1 ar2 ar3 ar4 ar5 rfl (by decide +kernel)⟩
end Chem

set_option maxRecDepth 100000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_chem_chaos_no_positive_nonlinear_term.main) := fun H =>
  H (Chem.sysP Chem.fd) (Chem.sysP_cds (by decide +kernel)) Chem.sysP_deg (fun i d hd h2 => Chem.sysP_lt (MvPolynomial.mem_support_iff.1 hd) fun m hm => by
    subst hm; exact Chem.sysP_c2 (by decide +kernel) i m h2) Chem.chaotic

