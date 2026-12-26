import OMAStatements.S_chem_chaos_no_linear_term

/-!
Problem: Can a chemical system with only constant and quadratic terms be chaotic?
Upstream: statements/chem-chaos-no-linear-term.lean (declaration OMA.S_chem_chaos_no_linear_term.main)
Credit: @agi2029

DISPROOF. The conjectured answer is no; the answer is yes. The system

  x' = (420 + 507 x^2 - 2999 x y + 1049 x z + 45 y^2 + 1099 y z) / 1000
  y' = (4823 - 19807 x y - 2859 y^2 + 18806 y z) / 1000
  z' = (-3000 y z + 3194 z^2) / 1000

is a chemical system, each of its terms is constant or quadratic, and it is chaotic in the sense of the
problem: its flow has a compact invariant set in the nonnegative octant on which the time-one map has
positive entropy.

Outline.
1. (`Sym`, `Link`) On the section `x = 1` take two thin boxes `A`, `B` around one curve, with return maps
   `A → {A, B}` and `B → {A, B}`, each stretching a box across its targets. Then every sequence of `A` and
   `B` is realised by a complete orbit, orbits with different sequences separate, and `coverEntropy` of the
   time-one map is positive.
2. (`Flow`, `GFld`) The field is cut off outside `[0,8]³` to get a global flow.
3. (`Pack`, `Rp`) Polynomials in three variables with bounded degree and small integer coefficients are
   packed into one integer; masks certify the digits and the sum of their absolute values.
4. (`GStepF`, `GEngF`, `GStepG`, `GRunF`) One time step: a Taylor polynomial in time and in the two box
   coordinates, with a residual bound and an error box which the orbit cannot leave. The box sits in a
   frame which moves with the orbit (integer matrices close to eigenvectors of the linearised field); this
   keeps the growth of the error close to the true growth.
5. (`GEndD`, `GCross`, `GEndS`, `GBxs`) End checks of a run: exact arrival on the section, position in the
   strip around the target box, stretching across it.
6. (`GPoly`) The field as a system of polynomials.
7. Data for the two runs, checked by kernel computation (`decide +kernel`).

Scope. This settles the question as stated, with one explicit system of 11 terms; no attempt is made to
find the smallest one.

Credit. The question is from T. Plesa and J. C. Sprott, arXiv:2601.02787. The Lean statement is by
@nlhoahiep. Numerical evidence for chaos in this family of problems was posted on the problem board by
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

def gro (m E : ℕ) : ℕ := E * 64 ^ m / 63 ^ m + 1

/-- bound for the quadratic remainder -/
def Row.qz (r : Row) (F1 F2 F3 E1 E2 E3 : ℕ) : ℕ := r.cxx.natAbs * (F1 * E1) + r.cxy.natAbs * (F1 * E2) +
  r.cxz.natAbs * (F1 * E3) + r.cyy.natAbs * (F2 * E2) + r.cyz.natAbs * (F2 * E3) + r.czz.natAbs * (F3 * E3)

def okx (w m U : ℕ) (r : ℤ) : Bool := nok w m U (r - cen w r)
def upx (w U : ℕ) (r : ℤ) : ℤ := cen w r + nv w U (r - cen w r)

/-- packed derivatives of an equation -/
def Row.jx (r : Row) (Q X Y Z : ℤ) : ℤ := r.cx * Q + cm (2 * r.cxx) X + cm r.cxy Y + cm r.cxz Z
def Row.jy (r : Row) (Q X Y Z : ℤ) : ℤ := r.cy * Q + cm r.cxy X + cm (2 * r.cyy) Y + cm r.cyz Z
def Row.jz (r : Row) (Q X Y Z : ℤ) : ℤ := r.cz * Q + cm r.cxz X + cm r.cyz Y + cm (2 * r.czz) Z

/-- pack a list of digits -/
def pk (w : ℕ) : List ℤ → ℤ
  | [] => 0
  | x :: l => x + (2 ^ w : ℕ) * pk w l
def pk2 (w a : ℕ) : List (List ℤ) → ℤ
  | [] => 0
  | x :: l => pk w x + (2 ^ (w * a) : ℕ) * pk2 w a l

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

end Chem

namespace Chem
open Set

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

/-- there is a continuous arrival time -/
def Goes (F : Fd) (c : Cfg) (S S' : St) : Prop := ∃ T, Good F c S S' T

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
  (decide (10 * D ≤ 100 * lo c (F.f0.sec Q y z)) && decide (hi c (F.f0.sec Q y z) ≤ 2 * D)) &&
  (decide (-(2 * D) ≤ lo c (F.f1.sec Q y z)) && decide (hi c (F.f1.sec Q y z) ≤ 2 * D)) &&
  (decide (-(2 * D) ≤ lo c (F.f2.sec Q y z)) && decide (hi c (F.f2.sec Q y z) ≤ 2 * D))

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
  decide (r.1 + S.e3 + 100 * ex + ((lp g.G).2 * g.k * (S.e2 + 100 * ex)) / 2 ^ c.q + 1 + B0 ≤ d)

/-- the image stretches over the target box -/
def cov (c : Cfg) (S : St) (b : Bx) : Bool :=
  let p := edge c S.y 1
  let n := edge c S.y (-1)
  let mg : ℤ := S.e2 + 100 * exn c S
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
  m : ∀ i, |pf F w i| ≤ 3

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
    Φ t w ∈ Box ∧ 1 / 25 ≤ cfld F (Φ t w) 0 ∧ ∀ i, |cfld F (Φ t w) i| ≤ 4 := by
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
    |Φ t w i - w i| ≤ 4 * |t| := by
  have a0 : |(0 : ℝ)| ≤ rh := by unfold rh; norm_num
  have := (convex_Icc (-rh) rh).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun τ => Φ τ w i) (C := 4) (fun x _ => (C.comp w x i).hasDerivWithinAt)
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
  m : ∀ i, |(F.row i).hom Q Q y z| ≤ 2 * (F.d * (Q * Q))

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
  · have k1 : |pf F ![1, y / q, z / q] i| ≤ 2 := by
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
  hh : (1 : ℝ) / 20000000 ≤ 2 ^ 20 / 2 ^ c.h
  x : ∀ s, Sq s → |c.val s S'.x - 2 ^ c.q| + S'.e1 ≤ ex
  exb : 5000000000 * ex ≤ 2 ^ c.q
  e2 : 1000000000 * (S'.e2 : ℝ) ≤ 2 ^ c.q
  e3 : 1000000000 * (S'.e3 : ℝ) ≤ 2 ^ c.q
  bd : ∀ s, Sq s → BD F (2 ^ c.q) (c.val s S'.y) (c.val s S'.z)
  st : ∃ r : ℝ, (∀ s, Sq s → |c.val s S'.z - gam g (2 ^ c.q) (c.val s S'.y)| ≤ r ∧
      |g.k * (c.val s S'.y - g.C) / 2 ^ c.q| ≤ 2) ∧
      r + S'.e3 + 100 * ex + (lp g.G).2 * g.k * (S'.e2 + 100 * ex) / 2 ^ c.q + B0 ≤ d

lemma fin_of {F : Fd} {c : Cfg} {b : Bx} {S S' : St} {T : ℝ × ℝ → ℝ} {g : Crv} {B0 d : ℕ} (I : Ini F c b S)
    (G : Good F c S S' T) (hh : 2 ^ c.h ≤ 2 ^ 20 * 20000000) (h : finOk F c S' g B0 d = true) :
    Fin' F c b S S' T g B0 d (exn c S') := by
  have hc := I.hc
  simp only [finOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h10⟩ := h
  refine ⟨I, G, ?_, ?_, by exact_mod_cast h6, by exact_mod_cast h7, by exact_mod_cast h8,
    fun s hs => bnd_sound hc hs h5, ⟨(strip c g S'.y S'.z).1, fun s hs => strip_sound hc hs h4, ?_⟩⟩
  · rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have : (2 : ℝ) ^ c.h ≤ 2 ^ 20 * 20000000 := by exact_mod_cast hh
    linarith
  · intro s hs
    have := Cfg.uu_abs hc hs h2 ((Cfg.rv hc hs h1).sub ((Rp.const _ (2 ^ c.q)).mono (Nat.zero_le _)
      (Nat.zero_le _) le_rfl)) (by rwa [abs_of_nonneg (by positivity)])
    unfold exn
    push_cast at this ⊢
    linarith
  · have hQ : (0 : ℝ) < 2 ^ c.q := by positivity
    generalize exn c S' = ex at *
    have a1 : ((lp g.G).2 : ℝ) * g.k * (S'.e2 + 100 * ex) / 2 ^ c.q ≤
        (((lp g.G).2 * g.k * (S'.e2 + 100 * ex)) / 2 ^ c.q : ℕ) + 1 := by
      rw [div_le_iff₀ hQ]
      have k3 := Nat.lt_div_mul_add (a := (lp g.G).2 * g.k * (S'.e2 + 100 * ex))
        (b := 2 ^ c.q) (by positivity)
      have k4 : (((lp g.G).2 * g.k * (S'.e2 + 100 * ex) : ℕ) : ℝ) ≤
        (((lp g.G).2 * g.k * (S'.e2 + 100 * ex) / 2 ^ c.q * 2 ^ c.q + 2 ^ c.q : ℕ) : ℝ) := by
          exact_mod_cast k3.le
      push_cast at k4 ⊢
      linarith
    have h10' : (((strip c g S'.y S'.z).1 + S'.e3 + 100 * ex +
      ((lp g.G).2 * g.k * (S'.e2 + 100 * ex)) / 2 ^ c.q + 1 + B0 : ℕ) : ℝ) ≤ d := by
      exact_mod_cast h10
    push_cast at h10' a1 ⊢
    linarith

/-- the return time as a function on phase space -/
noncomputable def tm (Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (c : Cfg) (b : Bx) (S : St) (T : ℝ × ℝ → ℝ)
    (s : ℝ × ℝ) : ℝ := T s + th Φ (Φ (T s) (chart c b S s))

section
variable {S' : St} {T : ℝ × ℝ → ℝ} {g : Crv} {B0 d ex : ℝ} {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)}

lemma Fin'.arr (R : Fin' F c b S S' T g B0 d ex) (C : CF F Φ) (hs : Sq s) :
    Enc c Φ (chart c b S s) s S' (T s) ∧ 1 / 20000000 ≤ T s ∧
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
  have h5 : 1 / 20000000 ≤ T s := R.hh.trans h1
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
    |2 ^ c.q * Φ (tm Φ c b S T s) (chart c b S s) 1 - c.val s S'.y| ≤ S'.e2 + 100 * ex ∧
    |2 ^ c.q * Φ (tm Φ c b S T s) (chart c b S s) 2 - c.val s S'.z| ≤ S'.e3 + 100 * ex := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := R.arr C hs
  obtain ⟨k1, k2, k3⟩ := th_spec C h5
  have hQ : (0 : ℝ) < 2 ^ c.q := by positivity
  have k4 := h5.shift C k2
  have k5 : ∀ i, 2 ^ c.q * abs (Φ (th Φ (Φ (T s) (chart c b S s))) (Φ (T s) (chart c b S s)) i - Φ (T s) (chart c b S s) i) ≤ 100 * ex := by
    intro i
    generalize Φ (T s) (chart c b S s) = w at *
    have a1 : |Φ (th Φ w) w i - w i| ≤ 100 * |w 0 - 1| := by linarith [k4 i]
    calc 2 ^ c.q * |Φ (th Φ w) w i - w i| ≤ 2 ^ c.q * (100 * |w 0 - 1|) := by gcongr
      _ = 100 * (2 ^ c.q * |w 0 - 1|) := by ring
      _ ≤ 100 * ex := by gcongr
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
    (hcov : (∀ s, Sq s → (s.1 = -1 → c.val s S'.y + (S'.e2 + 100 * ex) ≤ b'.cI - b'.rI) ∧
        (s.1 = 1 → b'.cI + b'.rI ≤ c.val s S'.y - (S'.e2 + 100 * ex))) ∨
      (∀ s, Sq s → (s.1 = 1 → c.val s S'.y + (S'.e2 + 100 * ex) ≤ b'.cI - b'.rI) ∧
        (s.1 = -1 → b'.cI + b'.rI ≤ c.val s S'.y - (S'.e2 + 100 * ex)))) :
    Link Φ (chart c b S) (chart c' b' S1) (bset c b S) (rt Φ c b S T) := by
  have hQ : (0 : ℝ) < 2 ^ c.q := by positivity
  have hQ' : Q c' = 2 ^ c.q := by unfold Q; rw [hq]
  have hr := I'.r
  have hdI := I'.d
  have e1 : |(-1 : ℝ)| ≤ 1 := by norm_num
  have e2 : |(1 : ℝ)| ≤ 1 := by norm_num
  have hhi : ∀ s, Sq s → b'.cI + b'.rI ≤ c.val s S'.y - (S'.e2 + 100 * ex) →
      1 ≤ (inv c' b' S1 (Φ (tm Φ c b S T s) (chart c b S s))).1 := by
    intro s hs h
    have := abs_le.1 (R.land C hs).2.2.2.1
    simp only [inv, hQ']
    rw [le_div_iff₀ hr]
    linarith
  have hlo : ∀ s, Sq s → c.val s S'.y + (S'.e2 + 100 * ex) ≤ b'.cI - b'.rI →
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
    have hE : (0 : ℝ) ≤ S'.e2 + 100 * ex := (abs_nonneg _).trans l1
    have L1 : |gam g (2 ^ c.q) (2 ^ c.q * p 1) - gam g (2 ^ c.q) (c.val s S'.y)| ≤
        (lp g.G).2 * g.k * (S'.e2 + 100 * ex) / 2 ^ c.q := by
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
    (hh : 2 ^ c.h ≤ 2 ^ 20 * 20000000) {T : ℝ × ℝ → ℝ} (hG : Good F c S S' T) (h3 : finOk F c S' g B0 b'.dI = true)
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
    have mg : (S'.e2 + 100 * (exn c S' : ℝ)) ≤ ((S'.e2 + 100 * exn c S' : ℤ) : ℝ) := by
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
  h : 2 ^ c.h ≤ 2 ^ 20 * 20000000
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

/-! one step with an error box in a moving frame -/
namespace Chem
open Set

/-- quadratic part of an equation -/
noncomputable def Row.qd (r : Row) (e : Fin 3 → ℝ) : ℝ := r.cxx * (e 0 * e 0) + r.cxy * (e 0 * e 1) +
  r.cxz * (e 0 * e 2) + r.cyy * (e 1 * e 1) + r.cyz * (e 1 * e 2) + r.czz * (e 2 * e 2)

lemma Row.qd_le (r : Row) {G : ℝ} {e E F : Fin 3 → ℝ} (hE : ∀ j, |e j| ≤ E j * G) (hF : ∀ j, |e j| ≤ F j) :
    |r.qd e| ≤ G * r.qb F E := by
  have qd : ∀ (c : ℝ) (j k : Fin 3), |c * (e j * e k)| ≤ G * (|c| * (F j * E k)) := by
    intro c j k
    calc |c * (e j * e k)| = |c| * (|e j| * |e k|) := by rw [abs_mul, abs_mul]
      _ ≤ |c| * (F j * (E k * G)) := by
        gcongr
        · exact (abs_nonneg _).trans (hF j)
        · exact hF j
        · exact hE k
      _ = _ := by ring
  have b1 := abs_le.1 (qd r.cxx 0 0); have b2 := abs_le.1 (qd r.cxy 0 1); have b3 := abs_le.1 (qd r.cxz 0 2)
  have b4 := abs_le.1 (qd r.cyy 1 1); have b5 := abs_le.1 (qd r.cyz 1 2); have b6 := abs_le.1 (qd r.czz 2 2)
  unfold Row.qd Row.qb
  exact abs_le.2 ⟨by linarith [b1.1, b2.1, b3.1, b4.1, b5.1, b6.1], by linarith [b1.2, b2.2, b3.2, b4.2, b5.2, b6.2]⟩

lemma Row.hom_add (r : Row) (Q x y z : ℝ) (e : Fin 3 → ℝ) : r.hom Q (x + e 0) (y + e 1) (z + e 2) - r.hom Q x y z =
    r.J Q x y z 0 * e 0 + r.J Q x y z 1 * e 1 + r.J Q x y z 2 * e 2 + r.qd e := by
  simp only [Row.hom, Row.J, Row.qd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- entry of the Jacobian in the frame -/
noncomputable def jf (J : Fin 3 → Fin 3 → ℝ) (U V : Fin 3 → Fin 3 → ℝ) (i k : Fin 3) : ℝ :=
  U i 0 * (J 0 0 * V 0 k + J 0 1 * V 1 k + J 0 2 * V 2 k) + U i 1 * (J 1 0 * V 0 k + J 1 1 * V 1 k + J 1 2 * V 2 k) +
  U i 2 * (J 2 0 * V 0 k + J 2 1 * V 1 k + J 2 2 * V 2 k)

noncomputable def sm3 (a b : Fin 3 → ℝ) : ℝ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2

lemma sm3_abs {a b B : Fin 3 → ℝ} (h : ∀ j, |b j| ≤ B j) : |sm3 a b| ≤ sm3 (fun j => |a j|) B := by
  have q : ∀ j, |a j * b j| ≤ |a j| * B j := fun j => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _)
  unfold sm3
  have q0 := abs_le.1 (q 0); have q1 := abs_le.1 (q 1); have q2 := abs_le.1 (q 2)
  exact abs_le.2 ⟨by linarith [q0.1, q1.1, q2.1], by linarith [q0.2, q1.2, q2.2]⟩

lemma frame_step (R : Fin 3 → Row) {U V : Fin 3 → Fin 3 → ℝ} {Δ : ℝ} (hΔ : 0 < Δ)
    (hVU : ∀ l j, V l 0 * U 0 j + V l 1 * U 1 j + V l 2 * U 2 j = if l = j then Δ else 0)
    {Q x y z G σ : ℝ} {e E F Eb n : Fin 3 → ℝ} (i : Fin 3) (hG : 0 ≤ G)
    (hσ : σ = 1 ∨ σ = -1) (hf : ∀ k, |sm3 (U k) e| ≤ Δ * E k * G)
    (hEb : ∀ j, |e j| ≤ Eb j * G) (hF : ∀ j, |e j| ≤ F j)
    (he : σ * sm3 (U i) e = Δ * E i * G) (hJ : ∀ k, jf (fun j => (R j).J Q x y z) U V i k ≤ n k)
    (hJ' : ∀ k, k ≠ i → -n k ≤ jf (fun j => (R j).J Q x y z) U V i k) :
    σ * sm3 (U i) (fun j => (R j).hom Q (x + e 0) (y + e 1) (z + e 2) - (R j).hom Q x y z) ≤
      G * (sm3 n E + sm3 (fun j => |U i j|) (fun j => (R j).qb F Eb)) := by
  have hs : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  set A := jf (fun j => (R j).J Q x y z) U V i with hA
  have lin : ∀ k, σ * (A k * sm3 (U k) e) ≤ Δ * (G * (n k * E k)) := by
    intro k
    have k0 : 0 ≤ Δ * E k * G := (abs_nonneg _).trans (hf k)
    by_cases hj : k = i
    · subst hj
      calc σ * (A k * sm3 (U k) e) = A k * (σ * sm3 (U k) e) := by ring
        _ = A k * (Δ * E k * G) := by rw [he]
        _ ≤ n k * (Δ * E k * G) := mul_le_mul_of_nonneg_right (hJ k) k0
        _ = _ := by ring
    · have h1 : |A k| ≤ n k := abs_le.2 ⟨hJ' k hj, hJ k⟩
      calc σ * (A k * sm3 (U k) e) ≤ |σ * (A k * sm3 (U k) e)| := le_abs_self _
        _ = |A k| * |sm3 (U k) e| := by rw [abs_mul, abs_mul, hs, one_mul]
        _ ≤ n k * (Δ * E k * G) := mul_le_mul h1 (hf k) (abs_nonneg _) ((abs_nonneg _).trans h1)
        _ = _ := by ring
  -- the frame inverts
  have inv : ∀ l, Δ * e l = V l 0 * sm3 (U 0) e + V l 1 * sm3 (U 1) e + V l 2 * sm3 (U 2) e := by
    intro l
    have h0 := hVU l 0; have h1 := hVU l 1; have h2 := hVU l 2
    have : V l 0 * sm3 (U 0) e + V l 1 * sm3 (U 1) e + V l 2 * sm3 (U 2) e =
        (V l 0 * U 0 0 + V l 1 * U 1 0 + V l 2 * U 2 0) * e 0 + (V l 0 * U 0 1 + V l 1 * U 1 1 + V l 2 * U 2 1) * e 1 +
        (V l 0 * U 0 2 + V l 1 * U 1 2 + V l 2 * U 2 2) * e 2 := by unfold sm3; ring
    rw [this, h0, h1, h2]
    fin_cases l <;> simp
  have qpart : |sm3 (U i) (fun j => (R j).qd e)| ≤ G * sm3 (fun j => |U i j|) (fun j => (R j).qb F Eb) := by
    refine (sm3_abs (B := fun j => G * (R j).qb F Eb) fun j => (R j).qd_le hEb hF).trans (le_of_eq ?_)
    unfold sm3; ring
  have i0 := inv 0; have i1 := inv 1; have i2 := inv 2
  have hl : Δ * (sm3 (U i) (fun j => (R j).hom Q (x + e 0) (y + e 1) (z + e 2) - (R j).hom Q x y z) -
      sm3 (U i) (fun j => (R j).qd e)) = A 0 * sm3 (U 0) e + A 1 * sm3 (U 1) e + A 2 * sm3 (U 2) e := by
    have h1 : Δ * (sm3 (U i) (fun j => (R j).hom Q (x + e 0) (y + e 1) (z + e 2) - (R j).hom Q x y z) -
        sm3 (U i) (fun j => (R j).qd e)) =
        U i 0 * ((R 0).J Q x y z 0 * (Δ * e 0) + (R 0).J Q x y z 1 * (Δ * e 1) + (R 0).J Q x y z 2 * (Δ * e 2)) +
        U i 1 * ((R 1).J Q x y z 0 * (Δ * e 0) + (R 1).J Q x y z 1 * (Δ * e 1) + (R 1).J Q x y z 2 * (Δ * e 2)) +
        U i 2 * ((R 2).J Q x y z 0 * (Δ * e 0) + (R 2).J Q x y z 1 * (Δ * e 1) + (R 2).J Q x y z 2 * (Δ * e 2)) := by
      simp only [Row.hom_add, sm3]; ring
    rw [h1, i0, i1, i2, hA]
    unfold jf; ring
  have qp : σ * sm3 (U i) (fun j => (R j).qd e) ≤ G * sm3 (fun j => |U i j|) (fun j => (R j).qb F Eb) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, hs, one_mul]; exact qpart
  have l0 := lin 0; have l1 := lin 1; have l2 := lin 2
  have fin : Δ * (σ * (sm3 (U i) (fun j => (R j).hom Q (x + e 0) (y + e 1) (z + e 2) - (R j).hom Q x y z) -
      sm3 (U i) (fun j => (R j).qd e))) ≤ Δ * (G * sm3 n E) := by
    calc _ = σ * (Δ * (sm3 (U i) (fun j => (R j).hom Q (x + e 0) (y + e 1) (z + e 2) - (R j).hom Q x y z) -
          sm3 (U i) (fun j => (R j).qd e))) := by ring
      _ = σ * (A 0 * sm3 (U 0) e) + σ * (A 1 * sm3 (U 1) e) + σ * (A 2 * sm3 (U 2) e) := by rw [hl]; ring
      _ ≤ _ := by unfold sm3 at *; linarith
  have := le_of_mul_le_mul_left fin hΔ
  linarith

set_option maxHeartbeats 1600000 in
theorem step_realF {F : Fd} {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} (C : CF F Φ) {v : Fin 3 → ℝ}
    (hv : ∀ i, 0 ≤ v i) {t0 Q Qh H hM : ℝ} (ht0 : 0 ≤ t0) (hQ : 0 < Q) (hQh : 0 < Qh) (hH : 0 ≤ H)
    (hHM : H ≤ hM) {X X' : Fin 3 → ℝ → ℝ} (dX : ∀ i t, HasDerivAt (X i) (X' i t) t)
    {U V : Fin 3 → Fin 3 → ℝ} {Δ : ℝ} (hΔ : 0 < Δ)
    (hVU : ∀ l j, V l 0 * U 0 j + V l 1 * U 1 j + V l 2 * U 2 j = if l = j then Δ else 0)
    {r N E Eb B : Fin 3 → ℝ} {n : Fin 3 → Fin 3 → ℝ} {m : ℕ}
    (hr : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, |F.d * (Q * Qh) * X' i t - H * (F.row i).hom Q (X 0 t) (X 1 t) (X 2 t)| ≤ r i)
    (hJ : ∀ i k, ∀ t ∈ Icc (0 : ℝ) 1, jf (fun j => (F.row j).J Q (X 0 t) (X 1 t) (X 2 t)) U V i k ≤ n i k)
    (hJ' : ∀ i k, k ≠ i → ∀ t ∈ Icc (0 : ℝ) 1, -n i k ≤ jf (fun j => (F.row j).J Q (X 0 t) (X 1 t) (X 2 t)) U V i k)
    (hN : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, |X i t| ≤ N i)
    (hi : ∀ i, |sm3 (U i) (fun j => Q * Φ t0 v j - X j 0)| ≤ Δ * E i)
    (hEb : ∀ l, Eb l = sm3 (fun k => |V l k|) E)
    (g : ∀ i, Eb i * (64 / 63) ^ m ≤ B i)
    (q : ∀ i, 64 * hM * max 0 (sm3 (n i) E + sm3 (fun j => |U i j|) (fun j => (F.row j).qb B Eb)) +
      64 * sm3 (fun j => |U i j|) r < m * (Δ * E i) * (F.d * (Q * Qh)))
    (b : ∀ i, N i + B i ≤ 8 * Q) :
    ∀ t ∈ Icc (0 : ℝ) 1, (∀ i, |sm3 (U i) (fun j => Q * Φ (t0 + t * (H / Qh)) v j - X j t)| ≤
        Δ * (E i * (64 / 63) ^ m)) ∧ Φ (t0 + t * (H / Qh)) v ∈ Box := by
  have hE' : ∀ i, 0 ≤ Δ * E i := fun i => (abs_nonneg _).trans (hi i)
  have hE : ∀ i, 0 ≤ E i := fun i => nonneg_of_mul_nonneg_right (hE' i) hΔ
  have hEb0 : ∀ i, 0 ≤ Eb i := fun i => by
    rw [hEb]; unfold sm3
    have := hE 0; have := hE 1; have := hE 2
    positivity
  have hd := C.o.d
  have hK : 0 < F.d * (Q * Qh) := by positivity
  let e : Fin 3 → ℝ → ℝ := fun i t => Q * Φ (t0 + t * (H / Qh)) v i - X i t
  let e' : Fin 3 → ℝ → ℝ := fun i t => Q * (H / Qh * cfld F (Φ (t0 + t * (H / Qh)) v) i) - X' i t
  let f : Fin 3 → ℝ → ℝ := fun i t => sm3 (U i) (fun j => e j t)
  let f' : Fin 3 → ℝ → ℝ := fun i t => sm3 (U i) (fun j => e' j t)
  have hu : ∀ i t, HasDerivAt (fun t => Q * Φ (t0 + t * (H / Qh)) v i)
      (Q * (H / Qh * cfld F (Φ (t0 + t * (H / Qh)) v) i)) t := by
    intro i t
    have h1 : HasDerivAt (fun t : ℝ => t0 + t * (H / Qh)) (H / Qh) t := by
      simpa using ((hasDerivAt_id t).mul_const (H / Qh)).const_add t0
    have h2 := (C.comp v (t0 + t * (H / Qh)) i).comp t h1
    refine (h2.const_mul Q).congr_deriv ?_
    ring
  have he : ∀ i t, HasDerivAt (e i) (e' i t) t := fun i t => (hu i t).sub (dX i t)
  have hfd : ∀ i t, HasDerivAt (f i) (f' i t) t := fun i t =>
    (((he 0 t).const_mul (U i 0)).add ((he 1 t).const_mul (U i 1))).add ((he 2 t).const_mul (U i 2))
  -- from frame bounds to componentwise bounds
  have comp : ∀ (t G : ℝ), (∀ k, |f k t| ≤ Δ * E k * G) → ∀ l, |e l t| ≤ Eb l * G := by
    intro t G h l
    have h0 := hVU l 0; have h1 := hVU l 1; have h2 := hVU l 2
    have k1 : Δ * e l t = sm3 (V l) (fun k => f k t) := by
      have : sm3 (V l) (fun k => f k t) =
        (V l 0 * U 0 0 + V l 1 * U 1 0 + V l 2 * U 2 0) * e 0 t + (V l 0 * U 0 1 + V l 1 * U 1 1 + V l 2 * U 2 1) * e 1 t +
        (V l 0 * U 0 2 + V l 1 * U 1 2 + V l 2 * U 2 2) * e 2 t := by simp only [f, sm3]; ring
      rw [this, h0, h1, h2]
      fin_cases l <;> simp
    have k2 := sm3_abs (a := V l) (B := fun k => Δ * E k * G) h
    rw [← k1, abs_mul, abs_of_pos hΔ] at k2
    refine le_of_mul_le_mul_left (k2.trans (le_of_eq ?_)) hΔ
    rw [hEb]; unfold sm3; ring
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
  have main := no_exit (e := f) (e' := f') (E := fun i => Δ * E i) (lam := m / 64)
    hfd (fun i => by simpa [f, e] using hi i) ?_
  · intro t ht
    have h2 := comp t _ (main t ht)
    refine ⟨fun i => ?_, hbox t ht fun i => hF (hEb0 i) (g i) ht (h2 i)⟩
    rw [← mul_assoc]
    exact hF (hE' i) le_rfl ht (main t ht i)
  · intro t ht' hin i
    have ht : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht'
    have hc := comp t _ hin
    have fB := fun j => hF (hEb0 j) (g j) ht (hc j)
    have hB := hbox t ht fB
    have hG := (exp_gro (m := m) ht.1 ht.2).1
    have hG0 : 0 ≤ Real.exp ((m / 64 : ℝ) * t) := (Real.exp_pos _).le
    have r0 : ∀ j, 0 ≤ r j := fun j => (abs_nonneg _).trans (hr j t ht)
    have rx0 : 0 ≤ sm3 (fun j => |U i j|) r := by
      have := r0 0; have := r0 1; have := r0 2
      unfold sm3; positivity
    have key : ∀ j, F.d * (Q * Qh) * e' j t = H * ((F.row j).hom Q (X 0 t + e 0 t) (X 1 t + e 1 t) (X 2 t + e 2 t) -
        (F.row j).hom Q (X 0 t) (X 1 t) (X 2 t)) -
        (F.d * (Q * Qh) * X' j t - H * (F.row j).hom Q (X 0 t) (X 1 t) (X 2 t)) := by
      intro j
      simp only [e', cfld_eq hB, pf, e]
      simp only [Row.hom, Row.ev]
      field_simp
      ring
    have fin : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → σ * f i t = Δ * E i * Real.exp ((m / 64 : ℝ) * t) →
        σ * f' i t < m / 64 * (Δ * E i * Real.exp ((m / 64 : ℝ) * t)) := by
      intro σ hσ hee
      have h1 := frame_step F.row hΔ hVU (Q := Q) (x := X 0 t) (y := X 1 t) (z := X 2 t) (n := n i) (F := B)
        (e := fun j => e j t) (Eb := Eb) (E := E) i hG0 hσ hin hc fB hee (fun k => hJ i k t ht) (fun k hk => hJ' i k hk t ht)
      refine core_est hH hHM hG rx0 (q i) ?_ hK
      have h2 := mul_le_mul_of_nonneg_left h1 hH
      have h3 : -σ * sm3 (U i) (fun j => F.d * (Q * Qh) * X' j t - H * (F.row j).hom Q (X 0 t) (X 1 t) (X 2 t)) ≤
          sm3 (fun j => |U i j|) r := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        have : |-σ| = 1 := by rcases hσ with rfl | rfl <;> simp
        rw [this, one_mul]; exact sm3_abs fun j => hr j t ht
      have k0 := key 0; have k1 := key 1; have k2 := key 2
      calc F.d * (Q * Qh) * (σ * f' i t) = σ * sm3 (U i) (fun j => F.d * (Q * Qh) * e' j t) := by
            simp only [f', sm3]; ring
        _ = H * (σ * sm3 (U i) (fun j => (F.row j).hom Q (X 0 t + e 0 t) (X 1 t + e 1 t) (X 2 t + e 2 t) -
              (F.row j).hom Q (X 0 t) (X 1 t) (X 2 t))) +
            -σ * sm3 (U i) (fun j => F.d * (Q * Qh) * X' j t - H * (F.row j).hom Q (X 0 t) (X 1 t) (X 2 t)) := by
              simp only [sm3]; rw [k0, k1, k2]; ring
        _ ≤ _ := add_le_add h2 h3
    refine ⟨fun he => ?_, fun he => ?_⟩
    · have := fin 1 (Or.inl rfl) (by rw [one_mul]; exact he)
      rwa [one_mul] at this
    · have := fin (-1) (Or.inr rfl) (by rw [neg_one_mul]; exact he)
      rwa [neg_one_mul] at this
end Chem

/-! steps whose error box sits in a moving frame -/
namespace Chem

/-- a row of three integers -/
structure Tr where
  a : ℤ
  b : ℤ
  c : ℤ

/-- a frame: the error is `V ε` -/
structure Fm where
  r0 : Tr
  r1 : Tr
  r2 : Tr

def Tr.dot (u v : Tr) : ℤ := u.a * v.a + u.b * v.b + u.c * v.c
def Tr.adot (u : Tr) (x y z : ℕ) : ℕ := u.a.natAbs * x + u.b.natAbs * y + u.c.natAbs * z
def Tr.crs (u v : Tr) : Tr := ⟨u.b * v.c - u.c * v.b, u.c * v.a - u.a * v.c, u.a * v.b - u.b * v.a⟩

/-- transposed matrix -/
def Fm.T (V : Fm) : Fm := ⟨⟨V.r0.a, V.r1.a, V.r2.a⟩, ⟨V.r0.b, V.r1.b, V.r2.b⟩, ⟨V.r0.c, V.r1.c, V.r2.c⟩⟩
/-- adjugate and determinant -/
def Fm.adj (V : Fm) : Fm := Fm.T ⟨V.r1.crs V.r2, V.r2.crs V.r0, V.r0.crs V.r1⟩
def Fm.det (V : Fm) : ℤ := V.r0.dot (V.r1.crs V.r2)

/-- `a Q + b X + c Y + d Z` -/
structure Q4 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def Q4.pk (l : Q4) (Q X Y Z : ℤ) : ℤ := l.a * Q + cm l.b X + cm l.c Y + cm l.d Z
def Q4.sz (l : Q4) (Q M : ℤ) : ℤ := |l.a| * Q + |l.b| * M + |l.c| * M + |l.d| * M

/-- derivative of an equation in the direction `v` -/
def Row.dv (r : Row) (v : Tr) : Q4 := ⟨r.cx * v.a + r.cy * v.b + r.cz * v.c,
  2 * r.cxx * v.a + r.cxy * v.b + r.cxz * v.c, r.cxy * v.a + 2 * r.cyy * v.b + r.cyz * v.c,
  r.cxz * v.a + r.cyz * v.b + 2 * r.czz * v.c⟩

/-- entry of the Jacobian in a frame -/
def Fd.jq (F : Fd) (u v : Tr) : Q4 :=
  let p := F.f0.dv v
  let q := F.f1.dv v
  let r := F.f2.dv v
  ⟨u.a * p.a + u.b * q.a + u.c * r.a, u.a * p.b + u.b * q.b + u.c * r.b,
    u.a * p.c + u.b * q.c + u.c * r.c, u.a * p.d + u.b * q.d + u.c * r.d⟩

structure SF where
  H : ℤ
  V : Fm
  E1 : ℕ
  E2 : ℕ
  E3 : ℕ
  m : ℕ

/-- state with a frame -/
structure Sf where
  s : St
  V : Fm

/-- one inequality which traps the error in the frame -/
def trF (u : Tr) (K D m E E1 E2 E3 z0 z1 z2 r0 r1 r2 hM : ℕ) (n1 n2 n3 : ℤ) : Bool :=
  decide (64 * (hM : ℤ) * max 0 (n1 * E1 + n2 * E2 + n3 * E3 + u.adot z0 z1 z2) + 64 * u.adot r0 r1 r2 < m * (D * E) * K)

/-- conditions of one step in a frame, for given Taylor coefficients (oldest first) -/
def stF (F : Fd) (c : Cfg) (S : Sf) (d : SF) (xs ys zs : List ℤ) : Bool × Sf :=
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
  let U := d.V.adj
  let D := d.V.det.toNat
  let T := d.V.T
  let T' := S.V.T
  let G1 := d.V.r0.adot d.E1 d.E2 d.E3
  let G2 := d.V.r1.adot d.E1 d.E2 d.E3
  let G3 := d.V.r2.adot d.E1 d.E2 d.E3
  let F1 := gro d.m G1
  let F2 := gro d.m G2
  let F3 := gro d.m G3
  let z0 := F.f0.qz F1 F2 F3 G1 G2 G3
  let z1 := F.f1.qz F1 F2 F3 G1 G2 G3
  let z2 := F.f2.qz F1 F2 F3 G1 G2 G3
  let j := fun u v => (F.jq u v).pk Q X Y Z
  let js := fun u v => decide (8 * (F.jq u v).sz Q M ≤ 2 ^ w)
  let j00 := j U.r0 T.r0
  let j01 := j U.r0 T.r1
  let j02 := j U.r0 T.r2
  let j10 := j U.r1 T.r0
  let j11 := j U.r1 T.r1
  let j12 := j U.r1 T.r2
  let j20 := j U.r2 T.r0
  let j21 := j U.r2 T.r1
  let j22 := j U.r2 T.r2
  let ini := fun u : Tr => (Tr.mk (u.dot T'.r0) (u.dot T'.r1) (u.dot T'.r2)).adot S.s.e1 S.s.e2 S.s.e3
  let s' : St := ⟨sm xs, sm ys, sm zs, gro d.m d.E1, gro d.m d.E2, gro d.m d.E3⟩
  (allOk w m V xs && allOk w m V ys && allOk w m V zs && nok w m VH d.H &&
    nok w m UU Rx && nok w m UU Ry && nok w m UU Rz && nok w m UU X && nok w m UU Y && nok w m UU Z && okx w m VH d.H &&
    decide ((nv w VH (d.H - cen w d.H) : ℤ) + 2 ^ 20 ≤ cen w d.H) &&
    decide (8 * (K * (L * M) + hM * ((F.S : ℤ) * ((M + Q) * (M + Q))) + 2 * F.S * (M + Q) + M) ≤ 2 ^ w) &&
    nok w m V s'.x && nok w m V s'.y && nok w m V s'.z &&
    decide (0 < d.V.det) &&
    (decide (ini U.r0 ≤ D * d.E1) && decide (ini U.r1 ≤ D * d.E2) && decide (ini U.r2 ≤ D * d.E3)) &&
    (decide (nX + F1 ≤ 8 * 2 ^ c.q) && decide (nY + F2 ≤ 8 * 2 ^ c.q) && decide (nZ + F3 ≤ 8 * 2 ^ c.q)) &&
    ((js U.r0 T.r0 && js U.r0 T.r1 && js U.r0 T.r2) && (js U.r1 T.r0 && js U.r1 T.r1 && js U.r1 T.r2) &&
      (js U.r2 T.r0 && js U.r2 T.r1 && js U.r2 T.r2)) &&
    (okx w m UU j00 && nok w m UU j01 && nok w m UU j02) &&
    (nok w m UU j10 && okx w m UU j11 && nok w m UU j12) &&
    (nok w m UU j20 && nok w m UU j21 && okx w m UU j22) &&
    trF U.r0 K D d.m d.E1 d.E1 d.E2 d.E3 z0 z1 z2 rx ry rz hM (upx w UU j00) (nv w UU j01) (nv w UU j02) &&
    trF U.r1 K D d.m d.E2 d.E1 d.E2 d.E3 z0 z1 z2 rx ry rz hM (nv w UU j10) (upx w UU j11) (nv w UU j12) &&
    trF U.r2 K D d.m d.E3 d.E1 d.E2 d.E3 z0 z1 z2 rx ry rz hM (nv w UU j20) (nv w UU j21) (upx w UU j22), ⟨s', d.V⟩)

/-- one verified time step -/
def stepF (F : Fd) (c : Cfg) (s : Sf) (d : SF) : Bool × Sf :=
  let g := gen F c.w c.q c.h (ones c.w (c.a * c.b)) c.V d.H c.N 0 [s.s.x] [s.s.y] [s.s.z]
  stF F c s d (s.s.x :: g.1.reverse.tail) (s.s.y :: g.2.1.reverse.tail) (s.s.z :: g.2.2.reverse.tail)

def Tr.beq (u v : Tr) : Bool := u.a == v.a && u.b == v.b && u.c == v.c

/-- `s'` is a rounded copy of `s` with a wider error box -/
def Sf.rnd (c : Cfg) (s s' : Sf) : Bool :=
  let D := s.V.det.toNat
  let U := s.V.adj
  let n := nv c.w c.V
  let ok := nok c.w c.m c.V
  let p := n (s.s.x - s'.s.x)
  let q := n (s.s.y - s'.s.y)
  let r := n (s.s.z - s'.s.z)
  s.V.r0.beq s'.V.r0 && s.V.r1.beq s'.V.r1 && s.V.r2.beq s'.V.r2 && decide (0 < s.V.det) &&
  (ok s.s.x && ok s'.s.x && ok (s.s.x - s'.s.x) && decide (8 * ((n s.s.x : ℤ) + n s'.s.x) ≤ 2 ^ c.w)) &&
  (ok s.s.y && ok s'.s.y && ok (s.s.y - s'.s.y) && decide (8 * ((n s.s.y : ℤ) + n s'.s.y) ≤ 2 ^ c.w)) &&
  (ok s.s.z && ok s'.s.z && ok (s.s.z - s'.s.z) && decide (8 * ((n s.s.z : ℤ) + n s'.s.z) ≤ 2 ^ c.w)) &&
  decide (D * s.s.e1 + U.r0.adot p q r ≤ D * s'.s.e1) && decide (D * s.s.e2 + U.r1.adot p q r ≤ D * s'.s.e2) &&
  decide (D * s.s.e3 + U.r2.adot p q r ≤ D * s'.s.e3)

/-- `runF c l s s'`: all steps in `l` are valid and lead from `s` to `s'`, up to rounding -/
def runF (F : Fd) (c : Cfg) : List SF → Sf → Sf → Bool
  | [], s, s' => s.rnd c s'
  | d :: l, s, s' =>
    let r := stepF F c s d
    r.1 && runF F c l r.2 s'

def idF : Fm := ⟨⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 1⟩⟩

/-- the same state with componentwise error bounds -/
def Sf.out (s : Sf) : St := ⟨s.s.x, s.s.y, s.s.z, s.V.r0.adot s.s.e1 s.s.e2 s.s.e3, s.V.r1.adot s.s.e1 s.s.e2 s.s.e3,
  s.V.r2.adot s.s.e1 s.s.e2 s.s.e3⟩
end Chem

/-! soundness of a step with a moving frame -/
namespace Chem
open Set
variable {c : Cfg} {s : ℝ × ℝ}

def Tr.v (u : Tr) : Fin 3 → ℝ := ![u.a, u.b, u.c]
def Fm.mt (V : Fm) : Fin 3 → Fin 3 → ℝ := ![V.r0.v, V.r1.v, V.r2.v]

lemma natAbs_cast (n : ℤ) : ((n.natAbs : ℕ) : ℝ) = |(n : ℝ)| := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp

lemma adot_cast (u : Tr) (x y z : ℕ) : ((u.adot x y z : ℕ) : ℝ) = sm3 (fun j => |u.v j|) ![(x : ℝ), y, z] := by
  simp only [Tr.adot, sm3, Tr.v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast [natAbs_cast]; ring

lemma adj_inv (V : Fm) (l j : Fin 3) : V.mt l 0 * V.adj.mt 0 j + V.mt l 1 * V.adj.mt 1 j + V.mt l 2 * V.adj.mt 2 j =
    if l = j then ((V.det : ℤ) : ℝ) else 0 := by
  obtain ⟨⟨a, b, c⟩, ⟨d, e, f⟩, ⟨g, h, i⟩⟩ := V
  fin_cases l <;> fin_cases j <;>
    simp [Fm.mt, Tr.v, Fm.adj, Fm.T, Tr.crs, Fm.det, Tr.dot] <;> ring

lemma Rp.jq {P : Pt} {D J : ℕ} {M Q X Y Z : ℤ} {x y z : ℝ} (F : Fd) (u v : Tr) (hQ : 0 ≤ Q)
    (hX : Rp P D J M X x) (hY : Rp P D J M Y y) (hZ : Rp P D J M Z z) :
    Rp P D J ((F.jq u v).sz Q M) ((F.jq u v).pk Q X Y Z)
      (sm3 u.v (fun j => sm3 ((F.row j).J Q x y z) v.v)) := by
  have h := Rp.lin4 (F.jq u v).a (F.jq u v).b (F.jq u v).c (F.jq u v).d hQ hX hY hZ
  have e : sm3 u.v (fun j => sm3 ((F.row j).J Q x y z) v.v) =
      (F.jq u v).a * Q + (F.jq u v).b * x + (F.jq u v).c * y + (F.jq u v).d * z := by
    simp only [sm3, Tr.v, Row.J, Fd.row, Fd.jq, Row.dv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast; ring
  rw [e]; exact h

lemma trF_cast {F : Fd} {u : Tr} {K D m E E1 E2 E3 F1 F2 F3 G1 G2 G3 r0 r1 r2 hM : ℕ} {n1 n2 n3 : ℤ}
    (h : trF u K D m E E1 E2 E3 (F.f0.qz F1 F2 F3 G1 G2 G3) (F.f1.qz F1 F2 F3 G1 G2 G3) (F.f2.qz F1 F2 F3 G1 G2 G3)
      r0 r1 r2 hM n1 n2 n3 = true) :
    64 * (hM : ℝ) * max 0 (sm3 ![(n1 : ℝ), n2, n3] ![(E1 : ℝ), E2, E3] +
      sm3 (fun j => |u.v j|) (fun j => (F.row j).qb ![(F1 : ℝ), F2, F3] ![(G1 : ℝ), G2, G3])) +
      64 * sm3 (fun j => |u.v j|) ![(r0 : ℝ), r1, r2] < m * (D * E) * K := by
  have qe : ∀ r : Row, r.qb ![(F1 : ℝ), F2, F3] ![(G1 : ℝ), G2, G3] = (r.qz F1 F2 F3 G1 G2 G3 : ℕ) := by
    intro r
    simp only [Row.qb, Row.qz, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast [natAbs_cast]; ring
  have e : (fun j => (F.row j).qb ![(F1 : ℝ), F2, F3] ![(G1 : ℝ), G2, G3]) =
      ![((F.f0.qz F1 F2 F3 G1 G2 G3 : ℕ) : ℝ), (F.f1.qz F1 F2 F3 G1 G2 G3 : ℕ), (F.f2.qz F1 F2 F3 G1 G2 G3 : ℕ)] := by
    funext j; fin_cases j <;> exact qe _
  rw [e, ← adot_cast, ← adot_cast]
  simp only [trF, decide_eq_true_eq] at h
  simp only [sm3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  exact_mod_cast h

/-- the framed state encloses the orbit at time `t0` -/
def EnF (c : Cfg) (Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (v : Fin 3 → ℝ) (s : ℝ × ℝ) (S : Sf) (t0 : ℝ) : Prop :=
  ∃ ε : Fin 3 → ℝ, |ε 0| ≤ S.s.e1 ∧ |ε 1| ≤ S.s.e2 ∧ |ε 2| ≤ S.s.e3 ∧
    2 ^ c.q * Φ t0 v 0 - c.val s S.s.x = S.V.r0.a * ε 0 + S.V.r0.b * ε 1 + S.V.r0.c * ε 2 ∧
    2 ^ c.q * Φ t0 v 1 - c.val s S.s.y = S.V.r1.a * ε 0 + S.V.r1.b * ε 1 + S.V.r1.c * ε 2 ∧
    2 ^ c.q * Φ t0 v 2 - c.val s S.s.z = S.V.r2.a * ε 0 + S.V.r2.b * ε 1 + S.V.r2.c * ε 2

lemma EnF.of_frame {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {v : Fin 3 → ℝ} {S : Sf} {t0 : ℝ} (hd : 0 < S.V.det)
    (h0 : |sm3 S.V.adj.r0.v (fun j => (2 : ℝ) ^ c.q * Φ t0 v j - ![c.val s S.s.x, c.val s S.s.y, c.val s S.s.z] j)| ≤
      S.V.det.toNat * S.s.e1)
    (h1 : |sm3 S.V.adj.r1.v (fun j => (2 : ℝ) ^ c.q * Φ t0 v j - ![c.val s S.s.x, c.val s S.s.y, c.val s S.s.z] j)| ≤
      S.V.det.toNat * S.s.e2)
    (h2 : |sm3 S.V.adj.r2.v (fun j => (2 : ℝ) ^ c.q * Φ t0 v j - ![c.val s S.s.x, c.val s S.s.y, c.val s S.s.z] j)| ≤
      S.V.det.toNat * S.s.e3) : EnF c Φ v s S t0 := by
  set b : Fin 3 → ℝ := fun j => (2 : ℝ) ^ c.q * Φ t0 v j - ![c.val s S.s.x, c.val s S.s.y, c.val s S.s.z] j with hb
  have hD : ((S.V.det.toNat : ℕ) : ℝ) = (S.V.det : ℤ) := by
    have : ((S.V.det.toNat : ℕ) : ℤ) = S.V.det := Int.toNat_of_nonneg hd.le
    exact_mod_cast congrArg (Int.cast (R := ℝ)) this
  have hD0 : (0 : ℝ) < S.V.det := by exact_mod_cast hd
  rw [hD] at h0 h1 h2
  have dv : ∀ {x E : ℝ}, |x| ≤ S.V.det * E → |x / S.V.det| ≤ E := fun h => by
    rw [abs_div, abs_of_pos hD0, div_le_iff₀ hD0]; linarith
  have key : ∀ l, b l = S.V.mt l 0 * (sm3 S.V.adj.r0.v b / S.V.det) + S.V.mt l 1 * (sm3 S.V.adj.r1.v b / S.V.det) +
      S.V.mt l 2 * (sm3 S.V.adj.r2.v b / S.V.det) := by
    intro l
    have a0 := adj_inv S.V l 0; have a1 := adj_inv S.V l 1; have a2 := adj_inv S.V l 2
    have e : S.V.mt l 0 * (sm3 S.V.adj.r0.v b / S.V.det) + S.V.mt l 1 * (sm3 S.V.adj.r1.v b / S.V.det) +
      S.V.mt l 2 * (sm3 S.V.adj.r2.v b / S.V.det) =
      ((S.V.mt l 0 * S.V.adj.mt 0 0 + S.V.mt l 1 * S.V.adj.mt 1 0 + S.V.mt l 2 * S.V.adj.mt 2 0) * b 0 +
       (S.V.mt l 0 * S.V.adj.mt 0 1 + S.V.mt l 1 * S.V.adj.mt 1 1 + S.V.mt l 2 * S.V.adj.mt 2 1) * b 1 +
       (S.V.mt l 0 * S.V.adj.mt 0 2 + S.V.mt l 1 * S.V.adj.mt 1 2 + S.V.mt l 2 * S.V.adj.mt 2 2) * b 2) / S.V.det := by
      simp only [sm3, Fm.mt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    rw [e, a0, a1, a2, eq_div_iff hD0.ne']
    fin_cases l <;> simp <;> ring
  exact ⟨![_, _, _], dv h0, dv h1, dv h2, key 0, key 1, key 2⟩

lemma EnF.of_enc {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {v : Fin 3 → ℝ} {S : St} {t0 : ℝ} (h : Enc c Φ v s S t0) :
    EnF c Φ v s ⟨S, idF⟩ t0 :=
  ⟨![_, _, _], h.x, h.y, h.z, by simp [idF], by simp [idF], by simp [idF]⟩

lemma EnF.out {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {v : Fin 3 → ℝ} {S : Sf} {t0 : ℝ} (h : EnF c Φ v s S t0) :
    Enc c Φ v s S.out t0 := by
  obtain ⟨ε, e0, e1, e2, w0, w1, w2⟩ := h
  have k : ∀ u : Tr, |(u.a : ℝ) * ε 0 + u.b * ε 1 + u.c * ε 2| ≤ (u.adot S.s.e1 S.s.e2 S.s.e3 : ℕ) := by
    intro u
    rw [adot_cast]
    exact sm3_abs (a := u.v) (b := ε) (B := ![(S.s.e1 : ℝ), S.s.e2, S.s.e3]) (by intro j; fin_cases j; exacts [e0, e1, e2])
  exact ⟨by rw [Sf.out, w0]; exact k _, by rw [Sf.out, w1]; exact k _, by rw [Sf.out, w2]; exact k _⟩

set_option maxHeartbeats 3200000 in
theorem stF_sound {F : Fd} (hc : CfgOk c) (hs : Sq s) {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} (C : CF F Φ)
    {v : Fin 3 → ℝ} (hv : ∀ i, 0 ≤ v i) {S : Sf} {d : SF} {xs ys zs : List ℤ}
    (h : (stF F c S d (S.s.x :: xs) (S.s.y :: ys) (S.s.z :: zs)).1 = true) {t0 : ℝ} (ht0 : 0 ≤ t0)
    (he : EnF c Φ v s S t0) :
    2 ^ 20 / 2 ^ c.h ≤ c.vH s d.H / 2 ^ c.h ∧
    (∀ σ ∈ Icc 0 (c.vH s d.H / 2 ^ c.h), Φ (t0 + σ) v ∈ Box) ∧
    EnF c Φ v s (stF F c S d (S.s.x :: xs) (S.s.y :: ys) (S.s.z :: zs)).2 (t0 + c.vH s d.H / 2 ^ c.h) := by
  unfold stF at h ⊢
  generalize hxs : S.s.x :: xs = lx at *
  generalize hys : S.s.y :: ys = ly at *
  generalize hzs : S.s.z :: zs = lz at *
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ax, ay⟩, az⟩, aH⟩, aRx⟩, aRy⟩, aRz⟩, aX⟩, aY⟩, aZ⟩, aHu⟩, hlow⟩,
    hbig⟩, nx⟩, ny⟩, nz⟩, hdet⟩, ⟨i1, i2⟩, i3⟩, ⟨b1, b2⟩, b3⟩, ⟨⟨⟨s00, s01⟩, s02⟩, ⟨s10, s11⟩, s12⟩, ⟨s20, s21⟩, s22⟩,
    ⟨j00, j01⟩, j02⟩, ⟨j10, j11⟩, j12⟩, ⟨j20, j21⟩, j22⟩, q1⟩, q2⟩, q3⟩ := h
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
  have hQc : (((2 : ℤ) ^ c.q : ℤ) : ℝ) = 2 ^ c.q := by push_cast; rfl
  have hj := fun (u v : Tr) t ht => (rX t ht).jq F u v (Q := 2 ^ c.q) (by positivity) (rY t ht) (rZ t ht)
  simp only [hQc] at hj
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
  have z1 : rho 0 (lx.map (c.val s)) = c.val s S.s.x := by rw [← hxs]; exact rho_zero _ _
  have z2 : rho 0 (ly.map (c.val s)) = c.val s S.s.y := by rw [← hys]; exact rho_zero _ _
  have z3 : rho 0 (lz.map (c.val s)) = c.val s S.s.z := by rw [← hzs]; exact rho_zero _ _
  have hH0 : 0 < c.vH s d.H := lt_of_lt_of_le (by positivity) hHlow
  obtain ⟨ε, e1, e2, e3, w1, w2, w3⟩ := he
  have hD : ((d.V.det.toNat : ℕ) : ℝ) = (d.V.det : ℤ) := by
    have : ((d.V.det.toNat : ℕ) : ℤ) = d.V.det := Int.toNat_of_nonneg hdet.le
    exact_mod_cast congrArg (Int.cast (R := ℝ)) this
  have hD0 : (0 : ℝ) < d.V.det.toNat := by rw [hD]; exact_mod_cast hdet
  have hini : ∀ (u : Tr) (E : ℕ), (Tr.mk (u.dot S.V.T.r0) (u.dot S.V.T.r1) (u.dot S.V.T.r2)).adot S.s.e1 S.s.e2 S.s.e3 ≤
      d.V.det.toNat * E → |sm3 u.v (fun j => (2 : ℝ) ^ c.q * Φ t0 v j - ![c.val s S.s.x, c.val s S.s.y, c.val s S.s.z] j)| ≤
        d.V.det.toNat * E := by
    intro u E h
    have h1 : sm3 u.v (fun j => (2 : ℝ) ^ c.q * Φ t0 v j - ![c.val s S.s.x, c.val s S.s.y, c.val s S.s.z] j) =
        sm3 (Tr.mk (u.dot S.V.T.r0) (u.dot S.V.T.r1) (u.dot S.V.T.r2)).v ε := by
      simp only [sm3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Tr.v, w1, w2, w3, Tr.dot, Fm.T]
      push_cast; ring
    rw [h1]
    have h2 := sm3_abs (a := (Tr.mk (u.dot S.V.T.r0) (u.dot S.V.T.r1) (u.dot S.V.T.r2)).v) (b := ε)
      (B := ![(S.s.e1 : ℝ), S.s.e2, S.s.e3]) (by intro j; fin_cases j; exacts [e1, e2, e3])
    refine h2.trans ?_
    rw [← adot_cast]
    exact_mod_cast h
  have main := step_realF C hv ht0 (Q := 2 ^ c.q) (Qh := 2 ^ c.h) (H := c.vH s d.H)
    (by positivity) (by positivity) hH0.le ((le_abs_self _).trans hHabs)
    (X := ![fun t => rho t (lx.map (c.val s)), fun t => rho t (ly.map (c.val s)), fun t => rho t (lz.map (c.val s))])
    (X' := ![fun t => rdh t (lx.map (c.val s)), fun t => rdh t (ly.map (c.val s)), fun t => rdh t (lz.map (c.val s))])
    (fun i t => by fin_cases i <;> exact rho_der _ t)
    (U := d.V.adj.mt) (V := d.V.mt) hD0 (by
      intro l j
      have := adj_inv d.V l j
      rw [hD]; exact this)
    (E := ![(d.E1 : ℝ), d.E2, d.E3])
    (Eb := ![(d.V.r0.adot d.E1 d.E2 d.E3 : ℕ), (d.V.r1.adot d.E1 d.E2 d.E3 : ℕ), (d.V.r2.adot d.E1 d.E2 d.E3 : ℕ)])
    (B := ![(gro d.m (d.V.r0.adot d.E1 d.E2 d.E3) : ℝ), gro d.m (d.V.r1.adot d.E1 d.E2 d.E3),
      gro d.m (d.V.r2.adot d.E1 d.E2 d.E3)]) (m := d.m)
    (N := ![(nv c.w c.UU X : ℝ), nv c.w c.UU Y, nv c.w c.UU Z])
    (r := ![_, _, _]) (n := ![![_, _, _], ![_, _, _], ![_, _, _]])
    (by intro i; fin_cases i
        · exact hres 0 lx rdX aRx
        · exact hres 1 ly rdY aRy
        · exact hres 2 lz rdZ aRz)
    (by intro i j t ht; fin_cases i <;> fin_cases j
        · exact up t ht (hj d.V.adj.r0 d.V.T.r0 t ht) j00 s00
        · exact (le_abs_self _).trans (ab t ht (hj d.V.adj.r0 d.V.T.r1 t ht) j01 s01)
        · exact (le_abs_self _).trans (ab t ht (hj d.V.adj.r0 d.V.T.r2 t ht) j02 s02)
        · exact (le_abs_self _).trans (ab t ht (hj d.V.adj.r1 d.V.T.r0 t ht) j10 s10)
        · exact up t ht (hj d.V.adj.r1 d.V.T.r1 t ht) j11 s11
        · exact (le_abs_self _).trans (ab t ht (hj d.V.adj.r1 d.V.T.r2 t ht) j12 s12)
        · exact (le_abs_self _).trans (ab t ht (hj d.V.adj.r2 d.V.T.r0 t ht) j20 s20)
        · exact (le_abs_self _).trans (ab t ht (hj d.V.adj.r2 d.V.T.r1 t ht) j21 s21)
        · exact up t ht (hj d.V.adj.r2 d.V.T.r2 t ht) j22 s22)
    (by intro i j hij t ht; fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact (abs_le.1 (ab t ht (hj d.V.adj.r0 d.V.T.r1 t ht) j01 s01)).1
        · exact (abs_le.1 (ab t ht (hj d.V.adj.r0 d.V.T.r2 t ht) j02 s02)).1
        · exact (abs_le.1 (ab t ht (hj d.V.adj.r1 d.V.T.r0 t ht) j10 s10)).1
        · exact absurd rfl hij
        · exact (abs_le.1 (ab t ht (hj d.V.adj.r1 d.V.T.r2 t ht) j12 s12)).1
        · exact (abs_le.1 (ab t ht (hj d.V.adj.r2 d.V.T.r0 t ht) j20 s20)).1
        · exact (abs_le.1 (ab t ht (hj d.V.adj.r2 d.V.T.r1 t ht) j21 s21)).1
        · exact absurd rfl hij)
    (by intro i; fin_cases i
        · exact hnX
        · exact hnY
        · exact hnZ)
    (by
      have hz : (fun j : Fin 3 => (2 : ℝ) ^ c.q * Φ t0 v j - (![fun t => rho t (lx.map (c.val s)), fun t => rho t (ly.map (c.val s)),
          fun t => rho t (lz.map (c.val s))] : Fin 3 → ℝ → ℝ) j 0) =
          fun j => (2 : ℝ) ^ c.q * Φ t0 v j - ![c.val s S.s.x, c.val s S.s.y, c.val s S.s.z] j := by
        funext j; fin_cases j
        · show _ - rho 0 (lx.map (c.val s)) = _; rw [z1]; rfl
        · show _ - rho 0 (ly.map (c.val s)) = _; rw [z2]; rfl
        · show _ - rho 0 (lz.map (c.val s)) = _; rw [z3]; rfl
      rw [hz]
      intro i; fin_cases i
      · exact hini d.V.adj.r0 d.E1 i1
      · exact hini d.V.adj.r1 d.E2 i2
      · exact hini d.V.adj.r2 d.E3 i3)
    (by intro l; fin_cases l <;> exact adot_cast _ _ _ _)
    (by intro i; fin_cases i <;> exact gro_ge _ _)
    (by intro i; rw [← hKr]; fin_cases i
        · exact trF_cast (F := F) (u := d.V.adj.r0) q1
        · exact trF_cast (F := F) (u := d.V.adj.r1) q2
        · exact trF_cast (F := F) (u := d.V.adj.r2) q3)
    (by intro i; fin_cases i
        · show (nv c.w c.UU X : ℝ) + gro d.m _ ≤ 8 * 2 ^ c.q
          exact_mod_cast b1
        · show (nv c.w c.UU Y : ℝ) + gro d.m _ ≤ 8 * 2 ^ c.q
          exact_mod_cast b2
        · show (nv c.w c.UU Z : ℝ) + gro d.m _ ≤ 8 * 2 ^ c.q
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
    simp only [one_mul] at m0
    refine EnF.of_frame (S := ⟨⟨sm lx, sm ly, sm lz, gro d.m d.E1, gro d.m d.E2, gro d.m d.E3⟩, d.V⟩) hdet ?_ ?_ ?_
    · refine (le_of_eq ?_).trans ((m0 0).trans (mul_le_mul_of_nonneg_left (gro_ge d.m d.E1) hD0.le))
      show |sm3 d.V.adj.r0.v _| = |sm3 d.V.adj.r0.v _|
      congr 2; funext j; fin_cases j
      · show _ - c.val s (sm lx) = _; rw [sv lx ax (by linarith) nx]; rfl
      · show _ - c.val s (sm ly) = _; rw [sv ly ay (by linarith) ny]; rfl
      · show _ - c.val s (sm lz) = _; rw [sv lz az (by linarith) nz]; rfl
    · refine (le_of_eq ?_).trans ((m0 1).trans (mul_le_mul_of_nonneg_left (gro_ge d.m d.E2) hD0.le))
      show |sm3 d.V.adj.r1.v _| = |sm3 d.V.adj.r1.v _|
      congr 2; funext j; fin_cases j
      · show _ - c.val s (sm lx) = _; rw [sv lx ax (by linarith) nx]; rfl
      · show _ - c.val s (sm ly) = _; rw [sv ly ay (by linarith) ny]; rfl
      · show _ - c.val s (sm lz) = _; rw [sv lz az (by linarith) nz]; rfl
    · refine (le_of_eq ?_).trans ((m0 2).trans (mul_le_mul_of_nonneg_left (gro_ge d.m d.E3) hD0.le))
      show |sm3 d.V.adj.r2.v _| = |sm3 d.V.adj.r2.v _|
      congr 2; funext j; fin_cases j
      · show _ - c.val s (sm lx) = _; rw [sv lx ax (by linarith) nx]; rfl
      · show _ - c.val s (sm ly) = _; rw [sv ly ay (by linarith) ny]; rfl
      · show _ - c.val s (sm lz) = _; rw [sv lz az (by linarith) nz]; rfl
end Chem

namespace Chem
open Set

lemma Tr.beq_eq {u v : Tr} (h : u.beq v = true) : u = v := by
  cases u; cases v
  simp only [Tr.beq, Bool.and_eq_true, beq_iff_eq] at h
  simp only [Tr.mk.injEq]; tauto

lemma val_sub_le {c : Cfg} (hc : CfgOk c) {s : ℝ × ℝ} (hs : Sq s) {a b : ℤ} (ha : nok c.w c.m c.V a = true)
    (hb : nok c.w c.m c.V b = true) (hd : nok c.w c.m c.V (a - b) = true)
    (h8 : 8 * ((nv c.w c.V a : ℤ) + nv c.w c.V b) ≤ 2 ^ c.w) : |c.val s a - c.val s b| ≤ nv c.w c.V (a - b) := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 := ((Cfg.rpV hc hs h01 ha).1).sub (Cfg.rpV hc hs h01 hb).1
  have h2 := vl_eq0 (Cfg.szV hc hs h01) hd h1 (by show 8 * _ ≤ (2 : ℤ) ^ c.w; exact h8)
  rw [h2]
  exact vl_abs (Cfg.szV hc hs h01) hd

lemma adj_mul (V : Fm) (ε : Fin 3 → ℝ) (k : Fin 3) :
    sm3 (V.adj.mt k) (fun l => V.mt l 0 * ε 0 + V.mt l 1 * ε 1 + V.mt l 2 * ε 2) = (V.det : ℤ) * ε k := by
  obtain ⟨⟨a, b, c⟩, ⟨d, e, f⟩, ⟨g, h, i⟩⟩ := V
  fin_cases k <;> simp [sm3, Fm.mt, Tr.v, Fm.adj, Fm.T, Tr.crs, Fm.det, Tr.dot] <;> ring

lemma EnF.rnd {c : Cfg} (hc : CfgOk c) {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {v : Fin 3 → ℝ} {s : ℝ × ℝ} (hs : Sq s)
    {S S' : Sf} {t0 : ℝ} (he : EnF c Φ v s S t0) (h : S.rnd c S' = true) : EnF c Φ v s S' t0 := by
  simp only [Sf.rnd, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨v0, v1⟩, v2⟩, hdet⟩, ⟨⟨x1, x2⟩, x3⟩, x4⟩, ⟨⟨y1, y2⟩, y3⟩, y4⟩, ⟨⟨z1, z2⟩, z3⟩, z4⟩, g1⟩, g2⟩, g3⟩ := h
  have hV : S'.V = S.V := by
    have a0 := Tr.beq_eq v0; have a1 := Tr.beq_eq v1; have a2 := Tr.beq_eq v2
    cases hS : S'.V; cases hS' : S.V; simp_all
  have dx := val_sub_le hc hs x1 x2 x3 x4
  have dy := val_sub_le hc hs y1 y2 y3 y4
  have dz := val_sub_le hc hs z1 z2 z3 z4
  obtain ⟨ε, e1, e2, e3, w1, w2, w3⟩ := he
  have hD : ((S.V.det.toNat : ℕ) : ℝ) = (S.V.det : ℤ) := by
    have : ((S.V.det.toNat : ℕ) : ℤ) = S.V.det := Int.toNat_of_nonneg hdet.le
    exact_mod_cast congrArg (Int.cast (R := ℝ)) this
  have hD0 : (0 : ℝ) < S.V.det.toNat := by rw [hD]; exact_mod_cast hdet
  set δ : Fin 3 → ℝ := ![c.val s S.s.x - c.val s S'.s.x, c.val s S.s.y - c.val s S'.s.y, c.val s S.s.z - c.val s S'.s.z] with hδ
  have key : ∀ (i : Fin 3) (E E' : ℕ), |ε i| ≤ E → S.V.det.toNat * E + (match i with | 0 => S.V.adj.r0 | 1 => S.V.adj.r1 | 2 => S.V.adj.r2).adot
      (nv c.w c.V (S.s.x - S'.s.x)) (nv c.w c.V (S.s.y - S'.s.y)) (nv c.w c.V (S.s.z - S'.s.z)) ≤ S.V.det.toNat * E' →
      |sm3 (S.V.adj.mt i) (fun j => (2 : ℝ) ^ c.q * Φ t0 v j - ![c.val s S'.s.x, c.val s S'.s.y, c.val s S'.s.z] j)| ≤
        S.V.det.toNat * E' := by
    intro i E E' hE hg
    have e : sm3 (S.V.adj.mt i) (fun j => (2 : ℝ) ^ c.q * Φ t0 v j - ![c.val s S'.s.x, c.val s S'.s.y, c.val s S'.s.z] j) =
        S.V.det.toNat * ε i + sm3 (S.V.adj.mt i) δ := by
      have q0 : (2 : ℝ) ^ c.q * Φ t0 v 0 - c.val s S'.s.x = S.V.mt 0 0 * ε 0 + S.V.mt 0 1 * ε 1 + S.V.mt 0 2 * ε 2 + δ 0 := by
        simp only [hδ, Fm.mt, Tr.v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
      have q1 : (2 : ℝ) ^ c.q * Φ t0 v 1 - c.val s S'.s.y = S.V.mt 1 0 * ε 0 + S.V.mt 1 1 * ε 1 + S.V.mt 1 2 * ε 2 + δ 1 := by
        simp only [hδ, Fm.mt, Tr.v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
      have q2 : (2 : ℝ) ^ c.q * Φ t0 v 2 - c.val s S'.s.z = S.V.mt 2 0 * ε 0 + S.V.mt 2 1 * ε 1 + S.V.mt 2 2 * ε 2 + δ 2 := by
        simp only [hδ, Fm.mt, Tr.v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
      rw [hD, ← adj_mul S.V ε i]
      simp only [sm3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [q0, q1, q2]; ring
    rw [e]
    have h2 := sm3_abs (a := S.V.adj.mt i) (b := δ)
      (B := ![(nv c.w c.V (S.s.x - S'.s.x) : ℝ), nv c.w c.V (S.s.y - S'.s.y), nv c.w c.V (S.s.z - S'.s.z)])
      (by intro j; fin_cases j; exacts [dx, dy, dz])
    have h3 : |(S.V.det.toNat : ℝ) * ε i| ≤ S.V.det.toNat * E := by
      rw [abs_mul, abs_of_pos hD0]; gcongr
    have h4 : (S.V.det.toNat : ℝ) * E + sm3 (fun j => |S.V.adj.mt i j|)
        ![(nv c.w c.V (S.s.x - S'.s.x) : ℝ), nv c.w c.V (S.s.y - S'.s.y), nv c.w c.V (S.s.z - S'.s.z)] ≤ S.V.det.toNat * E' := by
      have h5 : ((S.V.det.toNat * E + (match i with | 0 => S.V.adj.r0 | 1 => S.V.adj.r1 | 2 => S.V.adj.r2).adot
        (nv c.w c.V (S.s.x - S'.s.x)) (nv c.w c.V (S.s.y - S'.s.y)) (nv c.w c.V (S.s.z - S'.s.z)) : ℕ) : ℝ) ≤
          ((S.V.det.toNat * E' : ℕ) : ℝ) := by exact_mod_cast hg
      rw [Nat.cast_add, adot_cast] at h5
      push_cast at h5
      refine le_trans (le_of_eq ?_) h5
      congr 1
      fin_cases i <;> rfl
    exact (abs_add_le _ _).trans ((add_le_add h3 h2).trans h4)
  refine EnF.of_frame (by rw [hV]; exact hdet) ?_ ?_ ?_ <;> rw [hV]
  · exact key 0 _ _ e1 g1
  · exact key 1 _ _ e2 g2
  · exact key 2 _ _ e3 g3

/-- as `Good`, for states with frames -/
def GoodF (F : Fd) (c : Cfg) (S S' : Sf) (T : ℝ × ℝ → ℝ) : Prop :=
  Continuous T ∧ ∀ Φ, CF F Φ → ∀ s, Sq s → ∀ v : Fin 3 → ℝ, (∀ i, 0 ≤ v i) → ∀ t0, 0 ≤ t0 →
    EnF c Φ v s S t0 → 2 ^ 20 / 2 ^ c.h ≤ T s ∧ (∀ σ ∈ Icc 0 (T s), Φ (t0 + σ) v ∈ Box) ∧
      EnF c Φ v s S' (t0 + T s)

lemma GoodF.comp {F : Fd} {c : Cfg} {S S' S'' : Sf} {T T' : ℝ × ℝ → ℝ} (h : GoodF F c S S' T) (h' : GoodF F c S' S'' T') :
    GoodF F c S S'' (fun s => T s + T' s) := by
  refine ⟨h.1.add h'.1, fun Φ C s hs v hv t0 ht0 he => ?_⟩
  obtain ⟨a1, a2, a3⟩ := h.2 Φ C s hs v hv t0 ht0 he
  have hp : (0 : ℝ) < 2 ^ 20 / 2 ^ c.h := by positivity
  obtain ⟨b1, b2, b3⟩ := h'.2 Φ C s hs v hv (t0 + T s) (by linarith) a3
  refine ⟨by linarith, fun σ hσ => ?_, by rw [← add_assoc]; exact b3⟩
  by_cases h1 : σ ≤ T s
  · exact a2 σ ⟨hσ.1, h1⟩
  · have := b2 (σ - T s) ⟨by linarith, by linarith [hσ.2]⟩
    rwa [show t0 + T s + (σ - T s) = t0 + σ by ring] at this

lemma stepF_good {F : Fd} {c : Cfg} (hc : CfgOk c) {S : Sf} {d : SF} (h : (stepF F c S d).1 = true) :
    GoodF F c S (stepF F c S d).2 (fun s => c.vH s d.H / 2 ^ c.h) :=
  ⟨(c.vH_cont d.H).div_const _, fun _ C _ hs _ hv _ ht0 he => stF_sound hc hs C hv h ht0 he⟩

lemma runF_good {F : Fd} {c : Cfg} (hc : CfgOk c) : ∀ (l : List SF) (d : SF) (S S' : Sf),
    runF F c (d :: l) S S' = true → ∃ T, GoodF F c S S' T
  | [], d, S, S', h => by
    simp only [runF, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := stepF_good hc h.1
    refine ⟨_, h1, fun Φ C s hs v hv t0 ht0 he => ?_⟩
    obtain ⟨a1, a2, a3⟩ := h2 Φ C s hs v hv t0 ht0 he
    exact ⟨a1, a2, a3.rnd hc hs h.2⟩
  | e :: l, d, S, S', h => by
    rw [runF] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨T, hT⟩ := runF_good hc l e _ S' h.2
    exact ⟨_, (stepF_good hc h.1).comp hT⟩

def GoesF (F : Fd) (c : Cfg) (S S' : Sf) : Prop := ∃ T, GoodF F c S S' T

lemma goesF_of {F : Fd} {c : Cfg} (hc : cfgOk c = true) {l : List SF} {S S' : Sf} (hl : l ≠ [])
    (h : runF F c l S S' = true) : GoesF F c S S' := by
  cases l with
  | nil => exact absurd rfl hl
  | cons d l => exact runF_good (cfgOk_spec hc) l d S S' h

lemma GoesF.trans {F : Fd} {c : Cfg} {S S' S'' : Sf} (h : GoesF F c S S') (h' : GoesF F c S' S'') : GoesF F c S S'' := by
  obtain ⟨T, h⟩ := h
  obtain ⟨T', h'⟩ := h'
  exact ⟨_, h.comp h'⟩

lemma GoesF.goes {F : Fd} {c : Cfg} {S : St} {S' : Sf} (h : GoesF F c ⟨S, idF⟩ S') : Goes F c S S'.out := by
  obtain ⟨T, h1, h2⟩ := h
  refine ⟨T, h1, fun Φ C s hs v hv t0 ht0 he => ?_⟩
  obtain ⟨a1, a2, a3⟩ := h2 Φ C s hs v hv t0 ht0 (EnF.of_enc he)
  exact ⟨a1, a2, a3.out⟩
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
def fd : Fd := ⟨1000,⟨420,0,0,0,507,-2999,1049,45,1099,0⟩,⟨4823,0,0,0,0,-19807,0,-2859,18806,0⟩,⟨0,0,0,0,0,0,0,0,-3000,3194⟩⟩
set_option maxRecDepth 100000 in
def cfgA : Cfg := ⟨280,149,8,256,106,44,24,60,3,28,1⟩
set_option maxRecDepth 100000 in
def bxA : Bx := ⟨50422070274693990660812551749632,1582027949111983900344386060288,4056481920730333901225984⟩
set_option maxRecDepth 100000 in
def ggA : Crv := ⟨55249283760347150234832312503108,12,[63205977159244798714453105311744,5182055333758041136844586876928,-533263342423734631957727805440,50089313633900513593619644416,-5840786345207205668107321344,673172761956901591984373760,-83102648219145322069229568,10072106845226917724946432,-1262936561293523612073984,155415839450596653400064,-19663088438895261515776,2327616333538565292032,-213913732730963918848,61957081594322747392,-50836044475448844288]⟩
set_option maxRecDepth 100000 in
def stA_0 : St := ⟨pk2 280 149 [[81129638414606681695789005144064]],pk2 280 149 [[50422070274693990660812551749632,1582027949111983900344386060288]],pk2 280 149 [[59214246959122342348543738868466,1410936490634826050018462199048,-36206809039927774511991493189,908615673547064076327115496,-27089066936186953864458187,820105013129669401222353,-25863707835091809623355,816676674309260587258,-26204432463335158829,859495175676167687,-31903983762207414,1538745210293601,-84827413045230,3595572010934,-75022883951],[4056481920730333901225984]],0,0,262144⟩
set_option maxRecDepth 100000 in
def fsA_0 : Sf := ⟨stA_0, idF⟩
set_option maxRecDepth 100000 in
def fsA_1 : Sf := ⟨⟨(2 : ℤ) ^ 8 * pk2 280 149 [[352079125874459143521724814351,-2999626734193940138619483025,-478289140933357343712758176,16203514057813290855387289,-22703336478398578045408290,782543424791138413347517,4045317739596889518356248,1153106515321869271821152,347501178449032215061061,55567146834697934243950,-26527457048064851319443,-21660184991510293388954,-9121514254097527145859,-2559146964225777640513,-196575655779158143294,263283333154301719381,190211246202153466577,78387542514126687213,19774663594869657076,165096507819895703,-2933619070104954320,-1769363792966858949,-669006992745440041,-219251006018302045,-13501642592756015,58087845781244603,38820445315161926,-3134543335357829,-370221589226827,-50619112553737,-24983866167503,2225170764615,3897950508549,1527383332584,499274466317,79737756664,-25177026983,-24034367888,-10649756063,-3007350353,-283222872,245429119,180603356,71513393,16631353,-189791,-2271047,-1235514,-435484,-95806,22505,29968,8158,-1429,-200,-52,-15,2,2,1],[1392950880670643715842,-141250161971677132965,37850742039686268221,4681754921630394603,413524820212628091,158698495057907646,-190510259984462810,-94547515249814263,-23018570991649596,-3944679202746587,1297134802674852,1402496070185535,611749534972560,170773429786561,14817677023452,-17026528687498,-12640037505253,-5202128154971,-1298337133896,-1146726587,201416128710,122195836875,44597057816,11937324987,576409240,-3031205033,-2357700318,-273688119,118784774,29507824,8755381,1378321,-587574,-438227,-176137,-48268,-3903,4185,2911,1141,272,3,-35,-21,-8,-2],[-175174836252330,13985916258618,8524056911103,-18585049924,234959284313,-4124344693,-67616241967,-19833974010,-4673461662,-543915473,560472193,385974018,143606824,33956063,-844666,-5715443,-3347153,-1204429,-236519,40578,61794,30882,9871,2498,-232,-1047,-638,45,26,5,1,0,-1],[-10207187,1705050,409789,-46673,17036,-1590,-4232,-812,-187,-12,38,20,6,1,-1,-1,-1]],(2 : ℤ) ^ 8 * pk2 280 149 [[196626560486806429639359044939,7745278152369196322118246494,-160324606106173363655234255,-27172923817517351466535953,-1509615652393281708326866,-909499458607665171846237,636347500861843672880368,367093047566772092234560,95064273450210588203958,19725443779479365057378,-3004196637118840363153,-4834134603989638691905,-2290838221540041383136,-701840444543079540266,-94746794475078164946,48375907815136663521,43509213198165052864,19413546445530868721,5410533823714525786,365020350784714228,-610455292675444198,-423187256505273850,-166602174759422203,-49108978094937073,-5965206606218580,9373807672056559,8461288727949124,1341875257264761,-433437418162078,-90470010654033,-23951606309687,-937836914901,3228506870702,1622919999530,543591657203,109448185824,-13209591313,-21995702911,-10840524834,-3364742202,-473648664,186532760,172312515,74343434,19347150,946414,-2030653,-1250904,-459562,-106821,12871,27117,10026,-158,-482,-134,-33,0,4,2,1],[21829570638410662853703,690835371519316722339,-204606557015841635922,-15788333409932703593,-7359257613979013282,-845153892636219078,1086853545652015099,470958573036500413,154877630322460871,35914652967840256,-2615356023113321,-6373363158952943,-3367093738206442,-1162863310863902,-216091192605475,40820242243351,57010260614194,29192518899737,9508793410882,1429456902130,-567937931517,-548642515479,-256855499917,-98028874813,-18772032897,13333436409,12622573935,629761087,-36531446,28625382,12723968,4980006,1368592,20075,-150329,-91879,-36539,-8730,-76,1161,717,268,59,-2,-10,-6,-2],[1842905566218031,-18466802026900,-30780374033490,-615809626225,-1144398645092,-70325327887,185482843012,64871409632,21055871350,4587909726,-724760737,-999402600,-488823743,-160706370,-25690968,8236342,8848349,4262487,1309898,158458,-102176,-84076,-37399,-14040,-2277,2345,1936,-21,0,7,1],[88663502,-7651509,-1095324,212551,-74945,1162,7771,1115,707,200,-13,-24,-15,-6,-1]],(2 : ℤ) ^ 8 * pk2 280 149 [[271787397336590474060795386684,3767251844788881752464941718,-967688430857856223633403002,7299501371438383014301964,-26802372886401165766196034,-93884955601940351142537,5425138054850365075305531,1688613809344564172089712,483013452908429614921796,80947888030381173370765,-34823711710586946274797,-30015771532373137839301,-12726145642533723661150,-3590454959476063180273,-294102226824123335661,359944869083338113508,263466760887574726798,109025715900524299337,27649344862682941345,321042017006691598,-4051574096897418403,-2462113740557945612,-928834476014350953,-297651385842040071,-19718350153742613,77430936167151357,53424271658401225,-2660613576874590,-964712959959018,-119968778392418,-49772898736081,3017463243692,8000887426560,3271694356833,1054148282797,175802847336,-49668828041,-50152415156,-22415950163,-6380106751,-626944055,508124781,379049470,150719041,35191424,-366195,-4814017,-2621986,-913333,-196544,46117,62579,18265,-2491,-703,-165,-44,4,7,3,1],[23660993168022584783988,-655482891899848492485,-68968794486901778745,12358428315842597144,-3894238442421754999,362129430843644663,624619068645066340,107210760235916967,36277056847668351,4999870198226193,-4315704875077434,-2695183555469639,-1031811382147922,-271871383345426,-7225642585651,35900250455680,22886937643696,8905368452610,2066072723255,-95819953748,-372960990076,-204312528041,-74502213608,-26811969247,-831342917,8492135830,4941403871,-1167000024,39149862,33215089,5092715,2699826,314161,-211763,-113294,-46378,-12628,-595,1245,796,304,68,-2,-11,-6,-2,-1],[-36906369781498,-46463948223881,18468583739401,1672301154426,234718073447,54808523423,-109416472584,-45177944840,-10242712358,-1531145400,838910170,729555250,293018660,75204701,2813886,-9833526,-6400025,-2449705,-543123,42765,110907,60296,20350,5118,-107,-1725,-1202,-50,67,13,3,0,-1,-1,-1],[-64841078,3580957,2883586,-50659,71898,-268,-22227,-6078,-1368,-163,182,121,43,10,-1,-2,-1,-1]],9379,6269,13939⟩,⟨⟨-361,-760,204⟩,⟨-630,1024,1024⟩,⟨-1024,73,195⟩⟩⟩
set_option maxRecDepth 100000 in
def fsA_2 : Sf := ⟨⟨(2 : ℤ) ^ 10 * pk2 280 149 [[98070610637864381792916947954,-1932286231959373798284706386,-285712375083052567375095006,22227056556687481193271432,-14609875753894083328756997,913169596659340785545227,2715881745344839964514647,649781606009739777107554,189711038576351573947894,25983916533322654728943,-20104053421944424174729,-13768224374641476937362,-5343816833525706680275,-1378119662001158514653,-29062056443712281737,189085650063124391272,119243944720359926146,45563169377642411501,10138208605148574134,-772307166198153898,-2033294492398933842,-1089210342224108584,-376893815525260773,-117497530862165254,-4102861243500568,41700036527069064,28473998930162862,-3731269812871254,-379420551417218,-27531248044851,-29500005325692,5521364955052,5389341716414,1650136704477,511067398110,53019638995,-46537655064,-30935959618,-11982120179,-2892160607,2612885,395684255,228521864,79144673,14263307,-2726115,-3396458,-1522158,-469577,-88320,43132,46692,11060,-3830,-289,-73,-28,11,6,2],[-296266305011363959852,-128342059061782002967,53337133161100662207,4296634615748027798,414648702700375791,206046264279548555,-283255218931575075,-120011254986897290,-25404056321744466,-4202293373195460,1999849207286948,1858333439024782,742773679203993,193036291668444,9632779705289,-24023751223825,-15950170403249,-6165595011647,-1401570903868,84821594036,269671147682,148708239381,50477222826,13208127967,547120164,-4332137302,-3504697469,-176387492,215109899,28251618,6679812,-76040,-1674368,-675446,-178381,-26133,12705,10579,4179,1036,25,-131,-78,-27,-5,1,1],[-286801801404388,25555249086299,12190869010046,-849939786514,342093718493,-6268131036,-102181516296,-21970087259,-4635613627,-543769474,847851071,500140686,165541033,35667111,-3937394,-7936871,-4157321,-1381649,-224279,77214,82155,37078,10739,2678,-350,-1543,-968,155,41,1,2,0,-1],[-17665352,4559221,120082,-198825,53736,-5162,-4684,541,-188,-53,31,8,3,1]],(2 : ℤ) ^ 10 * pk2 280 149 [[51888980440700391265529874003,2195993419782112918926739263,-217219756768385562479060438,-12929334582696519437816427,-2463702711321417041170578,-471455695312587940813374,1311601191654298716702754,456861715557149733872827,94056474455041470716179,12929849721393719875558,-10477200961324746022611,-7895233815766182481120,-2921760204989678276626,-693462374536382000087,9704720001489811022,113419494625229690624,66803110315782812117,23956657693367922193,4690494528362038867,-811909541676208961,-1227690336717534561,-610079240963830815,-189963034554198487,-45925426966106349,2051519521958638,20387245705774068,14793571449435134,-314322954641111,-910932862773764,-110322194905314,-30888644430880,4670321340903,8605719149942,3043269729812,774293510323,75554909658,-78228374650,-52828773844,-19326452973,-4254372010,222971131,724106482,384102769,122625545,17605191,-7025513,-6328038,-2557337,-652901,-64759,85179,75745,21009,-5121,-2255,-397,-67,35,28,9,2],[8317393812392370057504,96456698582182886711,-135492545746096731265,3311514649737346726,-3269146729099531765,-136733720792199953,909749874576405105,237666402011909174,57090300754635184,9681526789003766,-6349581670090649,-4585282095380956,-1718981575150829,-441762640984971,-8916952382052,62013070456788,38428610097193,14470553377303,3150296481039,-292867891978,-662792147540,-347316751521,-116624237495,-35326699840,-1365237646,13148481043,9327131261,-1009651784,-326818127,8930843,-7253245,4775414,3843491,844279,160094,-19398,-44474,-20434,-5796,-751,409,344,141,35,1,-4,-3,-1],[889571881050271,-67804694436732,-12302289707417,3593907051070,-759593356991,32374154903,105834284696,2032759304,3587377143,1174588025,-586390506,-275067263,-100187870,-34507004,-2545178,3326527,2282936,996338,272976,12839,-32361,-20139,-8617,-4245,-547,1270,760,-323,43,22,0,1,0,-1],[11185768,-11729584,3845940,521636,-105417,18152,-22670,-10476,-635,93,245,167,46,5,-3,-3,-1,-1]],(2 : ℤ) ^ 10 * pk2 280 149 [[82515208297055846362882881141,-344358411839902922298815353,-630730031840730507176629693,31469130213798543603537573,-19974643040300334025174702,715199166289435901564972,4567198098260373217080578,1129760959122269286594416,293775660100843745202171,39769055386480734303689,-34819657230703320675739,-23404783117444117937966,-8758149813666709730252,-2168128185165922061085,7870935673167321278,333135882915114477364,200297117930157913889,73966872616442957211,15420081161539245307,-1919454768579721834,-3555728391646721199,-1821042560127505622,-601572747160665159,-175579239272012491,-710197319845766,69456449094929930,47159324508798093,-5655526792763033,-1260700908227840,-75440542029992,-64951106175679,12881949237096,14249740692571,4313935543253,1223753213872,108800671325,-129885809944,-81716958326,-30088338476,-6763822424,314059836,1110371250,596017780,194599513,30034407,-9770400,-9441459,-3926717,-1097320,-159975,129501,122721,29033,-10287,-1754,-307,-90,42,27,8,2],[7333495456880282792542,-637300610406767012797,3235845867716681195,17791270662493109683,-3342531942386982613,588638242078328416,271615626896648226,-59782168910073322,613502550477925,-892616318764152,-2237752977829161,-314935760379543,-26155086852341,2269405346421,18656529982115,9182845810274,2756279084802,617494418366,-45358609806,-132213194889,-69762773557,-18055550728,-5239767027,-6079147247,598920793,3818349342,1311229688,-1575519106,286428471,62427327,612084,2136721,-1414522,-884589,-182405,-32180,9512,11364,4478,1080,33,-140,-84,-28,-5,1,1],[-472352539541761,-19234325664047,35930588914179,-82355084623,296203863301,81999407409,-240853585164,-67458660151,-10621555039,-1278323788,2015805520,1303487324,422295342,86603004,-10670706,-20481620,-10591620,-3432912,-523129,213062,212551,94125,26011,5535,-1034,-3627,-2395,230,170,8,4,-1,-2,-1,-1],[-104569562,14906626,3991907,-853188,183675,-6240,-40073,-3439,-988,-208,318,146,41,9,-2,-3,-1,-1]],37051,24831,54349⟩,⟨⟨321,755,226⟩,⟨696,-1024,1024⟩,⟨1024,24,233⟩⟩⟩
set_option maxRecDepth 100000 in
def fsA_3 : Sf := ⟨⟨(2 : ℤ) ^ 12 * pk2 280 149 [[27232294188354580535379111706,-907737677573291967892638745,-114544024517586578503771478,15736432525720188882903760,-7196938970984000544765067,636834203501106005127117,1270417933756400388735132,239724045955294428400735,73995701757411889023962,8667349675342314455084,-10163271402911815506079,-5977064579010613898511,-2169558700958135102369,-522029888863610003702,20364425774405022769,89991637296286736723,51393165521517997118,18456731228101003866,3608432272923332896,-632767028653519918,-942589946282216917,-462787028917019172,-149569086780802028,-45142349478347953,-909191330292824,21655927913362028,10046259915119863,-2085405882332437,-114023492602598,-11143236024188,-17468026848067,4828529340442,2901296057488,775760947183,267567267731,14622702643,-29651191589,-16541753631,-6183991671,-1362354004,93753801,232750834,122679959,39817258,5933322,-2066683,-1901553,-781620,-234220,-38012,32643,26394,2370,-2041,55,-66,-22,6,2,1],[-396234520287301318007,-50145447309163878268,39844538069073049014,353254682090024219,110518665302645087,148593687150082134,-248300031260500731,-72683875850234212,-9695687874004444,-1531784296931258,2008448442409794,1346494512433431,420655887953237,86198466194637,-10699448798674,-20838217961630,-10619314826559,-3398227153982,-505779978408,220383729430,213723936608,93457216825,25298673964,5211262657,-676081710,-3831511906,-2132067030,235777196,177551346,6658100,4149592,-1676038,-1970396,-478593,-90952,3673,21871,10378,2882,378,-209,-173,-68,-16,0,2,1],[-190818420512813,28392306921173,7319581954112,-1625364475021,388605440439,-19855538239,-81516420453,-5719210748,-1942734890,-373397341,697199593,289714591,78588363,16374127,-4983520,-5335897,-2348730,-701225,-71009,68383,52081,20389,5131,1308,-303,-1235,-458,183,7,-3,2,-1,-1],[-7242729,4278308,-1057294,-119406,87875,-16193,3535,2482,-600,-69,-27,-31,-1,2,1,1]],(2 : ℤ) ^ 12 * pk2 280 149 [[14575365126222152017987962350,487846980702637231268210002,-161478897695018961429067208,3937984069097288334649518,-1743297841800238749864975,-204457958709657194546389,1207073900961752483150777,276849419208572604916244,36387768306768671965921,3217018830446070219700,-10687505345828713360492,-6030997889424990205688,-1729383083924621961725,-300275502056753404580,84987355402013246371,101922548295612966543,47116614830549355299,13739900318750481631,1394748753767286230,-1306064086360063990,-1017579114672271474,-404188588664675605,-96999517877207803,-17350996824914317,5896302303775013,19314090694909748,9266291407411443,-1885462621781661,-725768936595587,-24501146273998,-19429364317267,11298066790827,9521131025446,2117933613844,377093891191,-54015326344,-113775911980,-49517205797,-12767958454,-1181779532,1224531328,866988713,317329424,64832419,-7144275,-13399770,-6382797,-1670438,-168397,98420,131391,73694,3561,-10292,-2105,-198,13,94,40,8,1],[3102708486166065932430,-129604510431252435418,-73274986792448201804,11765033436564881843,-2605618440374406295,45020762708707180,664962005602288220,67198398841929489,15796612223507550,3552295027370042,-5375904492499747,-2478124791494278,-685881639411026,-148624180896959,33479600712160,42691830751619,19582482381693,6048622707269,754556541679,-499677592937,-416240104740,-169094638646,-44744185938,-12364895447,1568866108,9927197584,3961413632,-1426540857,-103475012,36517468,-13907246,5887340,2846419,153277,110761,-17221,-36406,-11144,-2908,-341,349,221,78,17,-1,-3,-2],[309361474401538,-69196347021025,6252955563573,3557093559317,-1104995744448,142874652392,9291594652,-34136807097,4130566975,1092937869,-12876150,286467266,31592989,-18419743,-7068679,-4323564,-1290711,43004,166943,101023,39300,7274,-2388,-2717,-714,34,-286,-101,146,6,-5,0,-1,-1],[-41680594,-2395574,7372155,-707700,-101882,64758,-61524,-8253,2130,-203,480,242,22,-1,-6,-5,-1]],(2 : ℤ) ^ 12 * pk2 280 149 [[25414860227914674786645518105,-767330132060161399956304568,-293664283925815150847153502,33631039256975474064213653,-11906652176910711220602366,840504109537078119664046,2625903114919343033839886,457297304642354649391831,118701929328109650551014,13005706890988242787846,-21985082215415235896125,-11949812217889406638224,-3952404136556233775953,-861494190824379716500,104307812646312028763,193078755791758083006,99920605632470399370,33189155973990662286,5328523117307385032,-1888074319554132185,-1976173389249767769,-884415460782008400,-257877693440232533,-69574239554220058,4354111357456312,43410742133022742,19485680959635034,-4597424689456318,-557286155800261,-13849501435676,-45173866348237,15739640335963,9998278236308,2306455494858,686067258743,-6568516896,-113254340330,-54059295831,-17579853717,-3040123646,818304701,862934277,384014812,105650995,7082120,-10633062,-6742454,-2303103,-530734,-21935,130132,86560,5451,-8702,-665,-269,-63,51,20,6,2],[2033489510871359144948,-355031088311786988568,43982238477058701119,9027050741875236213,-2844707722730745902,596476727578017672,-91085607637894657,-102698030305781311,5000192566287178,48883351390442,730573162576133,1087955978923785,225447930059807,12206255219782,-15380447502331,-16283300567043,-6586756627877,-1365103719344,78022442218,273326540343,158919265316,52712480010,5767791894,-4007865549,-1635908803,-892726694,-1450942324,-296513339,417451255,14071251,-2217094,-1493164,-3825798,-894061,-52950,25182,44191,19298,3885,36,-576,-351,-111,-16,6,6,2],[-427426560419113,31501163677294,30380599405947,-4268831496215,592506526978,71633119464,-271038178186,-27772245492,-1756657068,-1013592225,2297902853,1010217857,220958170,36234140,-20919970,-18791702,-7436121,-1930543,-62544,278736,177556,62255,12522,2055,-1431,-3836,-1501,579,96,-15,7,-3,-2],[-69809264,20826217,-307843,-1215921,423851,-51276,-23397,8501,-2085,-389,231,-7,14,10,0,-1]],138844,84198,184987⟩,⟨⟨-323,-658,262⟩,⟨-788,1024,1024⟩,⟨-1024,-136,293⟩⟩⟩
set_option maxRecDepth 100000 in
def fsA_4 : Sf := ⟨⟨(2 : ℤ) ^ 13 * pk2 280 149 [[14959337503109563954783035989,-720798798196640129284586573,-69891672215208868060454265,15005884510065359831340818,-6286885321766237053220876,738919632340798721034007,947041703385268626893060,136290243390085609175722,53672475151731349051030,4814406624168783729733,-8104823404991249266453,-4167353001751533016506,-1498731533577399175335,-345166585625837349167,30389413337889145295,67423244381236333721,36629238484442391172,12717871548237279802,2246541841358048644,-580736463894697466,-701982364335376016,-328755512657098628,-101794034713601402,-30316653243649428,2711367413433780,16916054423483985,5439864692437331,-1584547505443965,-884787902701,-21936868796858,-14569827310964,4617675061155,1722641924475,628126542354,248678172361,9508683932,-19696380952,-12540706417,-5387013502,-1205534897,23844453,172987289,102925639,35220191,5993446,-1335861,-1557784,-708341,-227515,-30961,30383,18643,1539,-356,105,-145,-38,-9,-1,2,1],[-472155289029908370142,-7244916930270747738,43442918125391415994,-3690377696436640964,445482288872446833,156656032584336395,-349079479481383912,-48656169727838090,-2926483069261645,-1546713094536827,2995494542578102,1392197707053436,311340283659204,53905475220125,-26925429581108,-25213440081698,-10043778514869,-2649815125568,-105286495070,368285031682,236709999313,84030809124,16768422377,2357317392,-2299161095,-4932559670,-1633784157,629007362,145360197,-8702106,6728333,-4620573,-2562971,-293648,-75761,30294,36172,10990,2376,-41,-463,-233,-69,-9,5,4,1],[-183007899796579,42148800115905,3471638573955,-2446689792716,814775833964,-109722742160,-79195709285,9538868327,-4481694991,-356572393,847844874,146653290,67586611,18530349,-6331852,-4214709,-1871287,-634518,-49864,60725,43643,17480,4548,1332,-539,-1241,-193,174,-34,4,3,-1],[3542518,2734014,-2910161,452070,72828,-48680,28922,420,-2014,329,-222,-73,16,2,3,2]],(2 : ℤ) ^ 13 * pk2 280 149 [[8706879728331094355241745621,39146139577402916173065073,-176002716187969700667964370,22708206620207326094009829,-3601530330637804375178417,-167300557895046865964954,1709317023943140009727501,168898583654374338423477,4588858388275976432620,3373778170450234835836,-15511831826359519669574,-6402023641835906745727,-1220139310618231387721,-146813232624084856759,161201159793161869900,124200527781516767614,44809321056306224232,10208724193910495334,-485477738827490372,-2013026523549118495,-1131303125160637490,-358848656471288877,-56377415032271410,-4879266374630209,13495299378530289,24952165260568581,6798676561108833,-3773799315875243,-574109658805516,57518868144279,-27260471512193,26521557385088,12755533066136,1046997670778,183829015367,-204637414291,-189683947161,-51161495069,-8013648103,1594660733,2623918120,1156315567,283679173,12990343,-35561971,-22207073,-6966078,-819057,315249,298163,219561,69828,-23306,-16391,-1080,-27,174,209,47,3,-1],[2277417463777430135176,-278513987576697365032,-45320371093908868510,20903721041145839209,-5796832678361164380,595188802373305183,730002467755622803,-70395067223005317,25736127424007347,4632665656505417,-7248008925233314,-1397025412863540,-448783284244699,-141573998914998,54260073767211,36951654436585,14480753249218,4719218526931,273130765497,-544685096959,-353311801320,-132552948465,-32083585397,-9820913024,4291944333,10363230860,1624914018,-1627007221,230543065,2976388,-29330247,11559386,351336,-135886,404272,-39576,-25720,-3816,-5585,-914,242,134,97,33,3,-2,-2,-1],[119145428858407,-67579324343137,30362513474501,-1154767310108,-1730029443864,619270678128,-244034522612,-39408756021,25683836290,-2798431208,1484322183,978095614,-160024833,-36128419,-19753451,-16442557,-1652794,635835,477726,319294,94926,4140,-9594,-4816,-1648,-1884,-588,590,193,-61,3,-4,-4],[-100052433,22397729,9867004,-4387056,838221,40428,-179767,32442,66,-2603,1951,102,-42,27,-17,-8]],(2 : ℤ) ^ 13 * pk2 280 149 [[15533861699798858506054367486,-959690665749747838215801835,-208289723702229127144620092,41989984721616560088137049,-13244902070072996809767102,1450446485167982225906562,2355467645763376134345592,238945598813392404568767,91963662863818673580753,6683307625556671986139,-21401446236733473832055,-9338459643883620219865,-2918633907399911049203,-577834077812616668581,149987399381091252633,169156178424735153933,79404294914836404199,24446908191324666205,2825826709336845286,-2067489905740397944,-1696336624222779770,-692147941101411038,-181179631102398612,-46350309879557542,13309693114060660,39808943345999054,11434334226555420,-4572947765445516,-192150791665107,-36119442750467,-44765496961985,21322473319323,8053554093112,1950913450517,694255103591,-68246894708,-112609129729,-49120803266,-16698808297,-2231757386,1044525449,859325407,370930222,93506201,1192420,-11982605,-6816287,-2213470,-462309,49714,162327,73482,-2097,-5894,-491,-593,-78,35,17,11,3],[870829737931238837990,-257080109686437741607,84138807051479562309,-2235715021002839529,-2465262531887484848,964411854848648466,-550723976225151512,-86240599565421920,25692716930768800,-2961493796748159,4428332301648642,2078462948992632,89394477679878,-20208077303756,-58784291974930,-39254100837984,-9961787431942,-1053404100877,802178415822,752573150961,314686798343,69881786343,-4235654643,-7959034747,-4647927105,-5630157696,-2022618969,1088440905,441872307,-59694903,8009538,-10989073,-7084152,-188426,27574,108410,104168,22428,1608,-1445,-1555,-583,-106,11,24,12,3],[-515596389610749,100304777254550,25736471191585,-10128651598943,2504327341684,-201040010919,-384004179921,39029072666,-9433402031,-2028402251,3989477940,661184552,172297582,49898621,-37517882,-19996499,-6696523,-1855784,147068,359826,186106,59613,9606,1621,-2931,-5030,-749,853,-62,0,16,-8,-1],[-46450832,26103734,-8809152,329854,738687,-267527,69849,9699,-10949,1571,-312,-246,105,12,4,3]],474544,281976,612907⟩,⟨⟨-345,-521,325⟩,⟨-934,1024,1024⟩,⟨-1024,-286,383⟩⟩⟩
set_option maxRecDepth 100000 in
def fsA_5 : Sf := ⟨⟨(2 : ℤ) ^ 15 * pk2 280 149 [[4048723284361699528386130977,-252726059648396641221836397,-16258565044741588429028499,4975589619576875272570865,-2348710378232368466211550,370421963912650706476364,277976018635725560328723,38998559406238949808830,19964858512480708919561,550509442435216352990,-2537932613460692080875,-1277684589594056342461,-504697527663626166414,-104896004316542493751,11397686735683265884,21374883629692757421,12007837962656829289,4094913671317537475,691745244652867578,-195280397822248521,-231027288906180293,-107630552909257140,-32799180714291482,-9549655602171837,1531387646448949,4986226156882719,1522350806959558,-450460912634313,13823497455567,-17357665044823,-4206126494806,815816155085,267864025308,348555021745,101249176144,10177312006,-1121239285,-5153806042,-2435536117,-587672612,-81189600,55134451,45033691,16759864,3915290,-133482,-661364,-352230,-116290,-17310,8627,7096,2448,419,-101,-104,-34,-15,0,2,1],[-223272598569336988813,19060081616881944457,17636757877756420330,-3554174329258325971,701959396617926667,-11141005630380285,-190314940038193933,1251889485108510,-2237506294424521,-702080176756940,1880950478637822,476633061118192,99384070551129,17560792093015,-19504072704374,-11324769447315,-3822475677510,-898822264035,111417952353,201868666699,102960698780,31267923268,3877923080,161797880,-1591573745,-2241321281,-453500809,380675749,27133505,-3659442,4396779,-3647961,-964045,-68746,-53635,31590,18179,4227,1168,-231,-284,-108,-32,-1,4,2,1],[-69398756805448,21639518421707,-1619314277140,-606373652683,478606793344,-135456261577,629939873,4028617084,-4983080581,834845178,126410492,-8197055,65592885,2878653,-1762550,-508372,-1032226,-292167,-30821,7888,17609,8289,2370,675,-275,-361,-51,16,-18,10],[8757904,-2109896,-1561808,725100,-141850,-369,29197,-7697,414,288,-372,31,6,-3,4,1]],(2 : ℤ) ^ 15 * pk2 280 149 [[2737693302972845241944685318,-135493983206655546189841590,-72663241560238771288806582,20241425293638675591550472,-4076142994287279870946918,233627323255830375919286,994866488464890142527772,-41605497394207633542362,1130311606917427795289,3302755262387723838102,-9976138789548238436999,-2273243928874712524495,-262197529794826548114,-35594596878473900969,108364643179411128898,57623573825615102377,15983159081303735322,2889752836535575949,-1022324861544540732,-1099163005332668944,-483865143537458638,-121861779579235281,-5165457145617722,1884577315374104,8664629036091600,11494373602193572,1654619916378192,-2313189927203788,-58624839097489,45547591659255,-20057615622658,21159175313074,5313325301915,-260355407290,113896121591,-188245534954,-104475026818,-15467012742,-1847210002,2162114444,1688918048,505386016,88368190,-22599660,-27923999,-11652290,-2569860,192436,378507,205133,112278,16605,-20961,-8146,118,-19,190,137,17,1,-2],[784753460373191351169,-168150602193052558039,4845900452907895479,7814243811412199480,-4206013135519830621,1027230945987541520,108992140762334000,-62948242331989637,39405293882803344,-5320566274549615,-2316051028849964,208797273647139,-472145453429685,-27175210418249,29125747520567,5315356934392,7663067890616,2138918092890,-4566569522,-133985473088,-145061851070,-60807667294,-13757601522,-4200222349,2723844444,3420948729,254927564,-367002986,168943528,-67598836,-4947252,3755526,-2143235,1091945,227749,-47903,26012,-12801,-6361,-140,-292,133,127,25,6,-1,-2,-1],[-46772101436292,2463960468740,21587019939360,-7524958313326,890250097808,272250914496,-377697747430,78020565513,5826307205,-6431839673,4453765380,-177951281,-207374987,52475194,-46783689,-8275290,1728238,-74418,623173,256059,26971,-2454,-10564,-2978,-1493,-1948,187,687,-50,-38,15,-12,-1,1],[-67292253,30060637,-1743803,-2414902,1473608,-427393,-13072,40119,-20515,4375,849,-522,250,-27,-20,4,-3]],(2 : ℤ) ^ 15 * pk2 280 149 [[4642109996197498927468180843,-437282689546432224608289271,-55817517380922679148472778,17128104640148011144249791,-6122231814324705950412457,1009494402385036808371091,792203275402852122329214,55124376028505024959077,41407874228898243828718,-1587517088481771976050,-7864093201046875235608,-3081759921822586680863,-1089930382126311257702,-163873982391180260832,68098624306011154315,60576542972724248668,28885887015625524732,8285253515007729548,661182824894496153,-836332049280857368,-632256656601264618,-246197928809209582,-59236365650132278,-14102297280768358,7331255702977729,13439118070268768,3330883395301562,-1619053031324868,-16177070474173,-45110077384748,-13513936169076,7470480424379,2256855152762,1239508328086,286033711935,-32219793630,-31611307571,-24107312187,-8179285601,-925403428,292324492,381228510,182830554,44634852,2358069,-5194838,-3401611,-1156670,-228338,35709,69494,31141,3828,-1375,-895,-436,-77,-12,16,10,2],[59830973327808643959,-38632949557688868587,44718459423419376435,-9188551530529695900,850431739056280911,256967416477911812,-488494228685198416,42099440140598283,6716002332157830,-3199421296376793,4981060376421311,624540190113259,-42156995151963,688064200602,-59217152947158,-21952798001606,-3853254106883,-234669654921,839986344672,511867312775,167295422504,26219726068,-10095169233,-5082840799,-3798817302,-4092291191,-399039930,1033329260,72307701,-36302356,11746316,-12992321,-2857765,301045,-84355,140148,61778,6348,1074,-1806,-1127,-280,-47,22,20,7,1],[-237077929556359,72808456613068,222505216825,-4071576204105,2089169028859,-545676990602,-58742803370,28675068347,-20206082524,4068396467,1161063723,-46464709,267107354,-10645744,-18709688,-4100775,-4662008,-826601,135986,117806,95440,30991,4431,835,-1945,-1946,-156,241,-56,37,1,-3,1,-1],[6735729,1096656,-6795661,2791460,-404630,-78102,129723,-37255,553,2062,-1704,255,55,-19,20,0,-1]],2138260,1264241,2219834⟩,⟨⟨-304,-418,431⟩,⟨-1024,1024,1024⟩,⟨-881,-505,496⟩⟩⟩
set_option maxRecDepth 100000 in
def fsA_6 : Sf := ⟨⟨(2 : ℤ) ^ 17 * pk2 280 149 [[1077466285028296616345334376,-79083127698247807957325808,-2768222979767111569643651,980229857656298409187497,-653083300080004385732100,136631900046656125133464,58412421771751212820573,17927907480010876870346,6323170441158646659958,-355121102062772371601,-503821505863078206667,-411539103918058382126,-169805174358391409059,-28061524539374006618,1649103295155588193,6309489888617028114,3864186681538177196,1271450017279146282,231526041232130518,-54155085813482129,-72292436484404544,-34280841793358474,-10607804247222029,-2917271762544273,559188318819313,1338768093333438,459633294626300,-87356442975450,-3634838367201,-9202490710633,-450934894820,-596769025984,70884525321,202496967312,29204773513,11665798119,1686655863,-2664190645,-1026998711,-322053730,-67533241,24374001,20547926,8525508,2232901,-15616,-327634,-186383,-58343,-8217,2636,3738,1971,259,-142,-56,-26,-10,1,1,1],[-91933907808824086437,16235755662468907149,5124646621451909676,-1780646211785096527,521625487087447241,-87993443066017614,-67275260171865947,6788518311220547,-3111517782502615,516889888539301,743977105130736,119724553246414,55721441586565,-2428374050393,-9284578189340,-3890451543442,-1609485100903,-231695746699,95801652778,83490501063,42026629809,10572461354,403695646,-124953343,-861920596,-858827113,-95633741,162682646,149328,2408183,936333,-1718253,-245562,-105502,-9229,19383,5509,2915,457,-229,-111,-61,-16,1,2,1],[-20323671169979,7093303885894,-1688333299710,373392703763,45843321954,-53797941078,25323662794,-7988776127,-873519028,684964361,-310003918,83045188,26951768,-3794582,3152469,-693738,-506490,-88662,-56440,2459,8074,3692,1619,201,-81,-47,-58,-27,4,5,-1,1],[6514846,-3011757,-105885,341184,-154060,45479,2579,-3808,1726,-593,-32,27,-21,8,1]],(2 : ℤ) ^ 17 * pk2 280 149 [[888330107564994342742817850,-109689168838743513965935685,-21193074283573640337015550,11243927091184844360492372,-3093220609791958544435570,473770125280156357423287,417461499500818518971100,-65495138957507722765648,9655594415456627636381,-1115112918724827806144,-4557159754685748668746,-511573149895699983452,-121022482366701856212,27040732753020808777,53687554774181600148,20090863567046998867,6077376674057287893,333283281417926954,-723434455157753069,-456572269725404619,-188349819371808873,-33025983412407981,5805382753281505,1369323164396978,4570040998371057,4545871093040206,118466116671488,-1085399400592747,61135530434631,10911059482999,-6120785088411,11432857678521,1458596811539,-26199811480,-33147213019,-121141442286,-35505667567,-8811640397,572828945,1910637064,686733695,242374302,23588937,-28711479,-15026488,-5575769,-907801,397095,268941,117610,48363,-568,-11801,-4005,-15,80,145,68,14,-1,-3],[235019198743558747343,-64373199298835597702,12248525145507047641,-1634706231606950697,-835242772506703211,560597227436155266,-189116334149413745,52082334356159607,11493078645113617,-7482679921499863,2363125048199444,-589270596916409,-273376532105806,60505631281389,-19379417487415,5555470204006,4812360672827,383656848907,277575016945,-62537501713,-79387389397,-26496814147,-9421500840,-493920864,1247124036,622912636,367762478,112175579,-33508864,-45441331,9662223,-5701329,262759,1239261,-132083,67684,7468,-19105,-1367,-1097,-112,247,69,30,3,-4,-2,-1],[-65417309175219,30554663687451,4201000513666,-5282052277266,1974542036866,-452408453858,-107145506807,72568930643,-21220888515,5257203345,1307633169,-599100725,224461969,-86062606,-18183917,3736354,-3162245,1213608,418567,36337,53213,-14231,-8720,-428,-1716,-929,394,363,-80,7,-1,-7,1],[-25613031,14081397,-4943304,1587366,-36543,-236889,143651,-54453,3776,4607,-2579,869,-10,-65,31,-11,-1,1]],(2 : ℤ) ^ 17 * pk2 280 149 [[1342269894136795726773483820,-160775440706123454855818259,-11384502755000345483320760,4227900255986632093635818,-1872435926213892291064360,439187500252336876623075,176914453568053557923742,40896155562848058774581,13356832344173315119372,-2846875742557576092890,-1648182967925775828811,-1168811741312166378458,-408698308157711727558,-28076010635518674734,18072748918257264180,20628839836454372890,10390797592279445945,2651575051291173752,210950188326840616,-295005439021550669,-223743743111635353,-85087372186122087,-19904168140675497,-3884955974458218,3017815978032464,4033021006369297,1094268080137893,-423457049521695,-41252344834346,-27706067407052,-293015895454,-218441904852,1017771605201,813541684437,56284376800,12666415972,-8460933317,-13807448358,-3558399761,-646958307,62338624,197098262,89760662,25110246,2058236,-2709984,-1809486,-664815,-115751,24995,30607,17281,5036,-653,-901,-246,-76,-15,16,7,2],[-67305185796599791995,21944499076889022105,14129924521670673802,-5920060217797262393,1522980932708980777,-256899614995300762,-192197257832894449,43979795237350556,-8123802404368169,2331366581104692,2120342329257571,35577947281972,87187387928061,-45020740012476,-29877582943069,-7468028622694,-2781048689375,412447361859,531954853822,231280232160,86512744750,5338756658,-8015358417,-2408910802,-2488974830,-1933173477,97799155,539279246,-16428465,-1712207,1048417,-7100984,-648333,-208685,59557,93499,18181,8943,-482,-1568,-465,-209,-20,23,11,5,1],[-81779378020973,29249042655326,-4736586963429,878918339154,273230112864,-248516622313,90578438852,-36265060556,-1699234144,3358124937,-1249453047,505348305,86186572,-28040249,10495670,-6212837,-2098870,-219771,-139751,86668,45726,15210,4715,-514,-837,-476,-238,-19,33,21,-5,3,-1,-1],[17907338,-10013900,-619088,1574742,-692133,210494,4595,-18399,8131,-3252,150,116,-96,53,-1,0,1,-1]],11388689,5626899,7539416⟩,⟨⟨224,392,545⟩,⟨1024,-1024,1024⟩,⟨655,786,589⟩⟩⟩
set_option maxRecDepth 100000 in
def fsA_7 : Sf := ⟨⟨(2 : ℤ) ^ 19 * pk2 280 149 [[281581290288929355366313751,-21931891909722103141582176,-402176436886828149217403,-31553654290106158935675,-91173114188154124873094,26067398295235463082305,7626425448450068053482,9694556212093253994156,1294843125263700804348,-143566987755782926042,-34439798443871709910,-145048738129386137703,-52555300103066243984,-8836025503176738457,-283650402447163072,1885327555720355854,1181300468404945627,416539857018611405,81720423006930292,-14507462020983911,-21683198325152855,-11130307802303659,-3527778324117151,-792078765358841,142239260479432,336930144706504,155898323169330,-2894125143093,-8249883234817,-3573718422096,104447133353,-590533502854,62411735822,90907371813,12362878858,7338098300,612551474,-1049910157,-516133016,-174473230,-24624150,9042663,10030069,4517965,990046,-19622,-171577,-98932,-27647,-3254,1393,2097,1130,120,-100,-34,-16,-5,1,1],[-33848796817214708730,8240251778990212136,1011446920423691160,-527594294927747739,197142219067746333,-54935930038778258,-12430730066070816,-780581709884382,-877637484941238,562826623763369,100935750124197,83065573421058,20934705360537,-6370100597165,-2213011733285,-1725241065789,-620119042073,-33797664159,38472888744,36323788470,15972510446,3495142729,-59585769,-247919234,-364619520,-285180933,-29641489,57384378,3061920,1859481,-478746,-341066,-170012,-84352,15139,4422,2824,1894,54,-84,-65,-34,-7,0,1,1],[-3862390167100,754321177422,-534092806687,358533998673,-97546505890,14534983822,8855813191,-5939524921,926251534,-177799129,-73527830,45905135,-1223731,5515515,255152,-319633,-56893,-132292,-18584,760,1943,2686,784,48,12,-3,-43,-22,7,1,0,1],[3015644,-1598722,225449,-5293,-20056,17947,-6100,2813,-436,-227,107,-54,6,3,-1,1]],(2 : ℤ) ^ 19 * pk2 280 149 [[289590885602803781026337861,-57659344747048341457614015,-3824428366847915293894160,4301354906157923317058066,-1369024430946123546475887,293875965939473592012168,117335597219251697133577,-16018837088025826287738,1635443413916535618244,-2053541685231433843749,-893170109816373984891,-376574469341801352140,-33077458169018486161,47254479620769345335,13232503714016677084,8260835142838697976,2354485995199246178,-339469829458720720,-329828560001123409,-185150608283922787,-67482125141512949,-6478105936873488,4670864366008994,1337331367402133,1870158184357904,1557286656744663,-53766763892018,-441807139351188,23773573102603,5898026176904,1618588490283,3146256889454,968548312464,118029052029,-159605279205,-33602602609,-14139064623,-7044277063,1850563079,1056745117,319528032,118005666,-2673928,-18211256,-9462175,-2654791,-168534,283902,199204,66904,14975,-2241,-5926,-2643,-136,186,85,36,15,-2,-3],[52464184241449046355,-9439234595549682699,4442337528809381663,-2988166715288518159,804804713611023395,-66235207734669038,-95990696119164855,59300009703963977,-7742195990916505,-140542356891028,913966831552685,-459614858453553,-18321045573349,-27591032054201,1471713325082,3678963800577,711960881838,1011198661166,44671922306,-58205824660,-24380961464,-21418519444,-4521323661,935936808,267915179,76176472,364818553,148270159,-90059182,-15333624,4661343,-4559158,1074720,493801,62549,24629,-13989,-3638,-4289,-698,355,73,81,24,-3,-3,-2,-1],[-38461246773913,21911242051538,-2117284401168,-869228530860,519775439985,-257071662940,56171321724,-23142758988,4365884997,3328789487,-1434060674,612719575,-71577907,-54468971,9086182,-6735568,727748,388673,170907,119973,-9071,-2567,-5020,-2123,-403,-299,113,178,4,-3,-9,1,-1],[-1161890,-2455984,-276529,1491434,-736695,202981,-4883,-25674,9503,-3258,941,-30,-40,65,-27,3,0,-1]],(2 : ℤ) ^ 19 * pk2 280 149 [[372702353686245936279393977,-48087741954821161189033040,-2464357295241801571768618,268182872645616495194031,-195295354691456677929678,76975158113472893576364,26175727258514657063693,30377672233565436851595,1354500853239584269012,-1031877195694824632068,-183493183290448151409,-469715108139658057930,-134489058099346457503,-10996894726637366440,5376376693134380482,7022529268714663711,3419597397524547709,1002484370061948219,74226438396888553,-104739306589093297,-75042900419385528,-30879828714328268,-7094657088859358,-637358582728805,986868244813852,1129398683329892,429748611028071,-69085978219649,-46458739854816,-11578147453354,1206701079139,-1453539928071,598768545363,396016739770,35345700876,11237159826,-4979122986,-5622523940,-2214180065,-419323951,78007188,84289000,48790541,15178171,672501,-1473564,-1021343,-384328,-57723,17573,16879,10069,3483,-336,-656,-171,-49,-7,9,5,2],[-47289326832528140919,19646052776508400977,2570364574782056895,-1862974664767207973,595907419330295526,-182619242570090921,-27103269721692855,-1344427388638960,-285766522084172,2283851095300481,50453822044632,263626996806172,18787230209624,-38493516102942,-7012022098328,-4937528350619,-1026949710411,298181851168,240595281801,126278165101,33644266094,1360368539,-4246315832,-1858273278,-1122314318,-702446772,40716802,224149747,10531130,520789,-3860402,-1387299,-787828,-251631,129055,26993,13418,6269,-841,-760,-383,-111,-8,11,9,3],[-18641789913338,3844677302487,-1296347702368,1291732826958,-418572437751,71697171079,22654922931,-24283487522,4218740850,-893608164,34294174,158368688,2681813,27027858,-5834291,-1549799,-514502,-600433,9678,27442,20965,12319,2186,-330,-305,-149,-192,-62,44,8,0,2,-1],[10453965,-6279544,870660,-33402,-25927,57920,-26356,15476,-4162,-559,425,-254,56,4,2,3,-1]],50238231,19956389,24913864⟩,⟨⟨-169,-386,622⟩,⟨-1024,918,1024⟩,⟨-474,-1024,657⟩⟩⟩
set_option maxRecDepth 100000 in
def fsA_8 : Sf := ⟨⟨(2 : ℤ) ^ 21 * pk2 280 149 [[72191947357939606548872217,-5246888572260982925451809,-134302444975829699850066,-125003806074457889806462,20212280670565207924242,-2362996544118186700904,123093469364052467452,3997214814000180765006,297454171378098885684,-19405881592898369735,-1708962388205656808,-39302794096424869804,-17612641993592576418,-3955212943868968262,30188045365212657,501299530697233859,353826146435906443,149187879619329200,29441169078494254,-3640992469374397,-6628354722144223,-3704693950205699,-1222684783796813,-218351529086723,31644034755202,81772454306497,55646930148764,8599339178097,-5343191372690,-1495628023938,11700886726,-260720557775,13013303934,37023180099,11033313295,2317090401,206972138,-301577298,-302256690,-88247330,-7566916,4317749,4875756,2295536,509880,-43541,-95296,-49847,-14430,-1114,1110,1112,575,74,-58,-25,-8,-2,0,1],[-11238545654124611879,2996463470466101387,185338695415047879,-73442231602712685,23013232816088189,-11669538600330914,-1302699830290572,-2590874332131545,257679937532179,189371008348492,7127589145691,40908649909991,6231487565070,-1764781057754,-1320367922094,-620918667625,-196697394294,-33343449373,22753194563,15785682153,5762195903,1413799742,-108984456,-194493598,-141485979,-87711241,-17055658,17362940,5394550,642461,-499099,20332,-117742,-45010,5750,3143,1719,702,173,-55,-51,-15,-4,0,1,1],[55126348706,-615295555251,-24167268791,134603725614,-45307505144,12364730790,200032390,-577087094,-178147468,-115090345,42098864,-12630664,5501676,3281979,-154574,-1893,-83057,-45832,-18015,-1412,2208,1066,484,60,-2,-3,-20,-13,3,1],[888364,-325134,32042,-53137,27730,-5108,-486,1426,-356,24,-27,0,-1,-1,1]],(2 : ℤ) ^ 21 * pk2 280 149 [[92340601638656411673467072,-23043606306616321381210218,-691089599727202927220051,1229100047178661756463487,-272277914621521168837663,55332665815694829144043,29765161705757043018423,7638509588500377149196,-3579282909352594993573,-948580950226776539360,13456732961483070710,-219310586101503510531,-9681441863490495436,24660442664120888912,7173709760977204960,2360275863553122425,678617923226358103,-82765375422498272,-196798412332645331,-80451603678768582,-19059241438220979,-1070609172156417,2739251293958307,1069553983428216,655441139033031,463947268335963,-4300043862435,-164849917908694,-13243660806643,7246671904941,3341983763576,61899547765,695592661288,122320815411,-112877000086,-25257130901,-5080699863,-2236822569,321798288,776585220,273763095,20827086,-5573061,-10010298,-6678456,-1652172,94237,249839,133784,43116,4666,-3176,-3311,-1801,-248,190,83,22,9,-1,-2],[4011766974322714719,5552430700482602744,98958579351216036,-1495516057368237679,500490661267486083,-88175475997308108,-17775854763228601,11343516758231685,2227661676920475,290301602036611,-468865538786550,112868527099678,-52604845590266,-32058522477832,6132603863084,1762203175273,612353869660,373998739070,110918783002,-29957266562,-30703618571,-8977028465,-2570375306,453085048,313666886,48768778,185548972,107763419,-49519739,-15957601,-314709,111098,-55049,236235,203180,-17762,-13685,-2185,-2676,-773,168,194,48,12,1,-4,-2],[-13817494416383,6111617569437,-216634263227,379425371232,-326087152310,53732118148,11320092178,-20481380313,5365040218,493379503,144930585,-25895925,12363971,3125295,-16913961,192839,497954,-3922,167234,70722,10135,-7946,-3565,-1357,-356,10,3,66,48,-5,-8,0,-1],[4092906,-4629327,805268,326638,-63707,10079,-14236,12427,-6838,232,562,-117,40,2,6,-4,-1]],(2 : ℤ) ^ 21 * pk2 280 149 [[98901041341065279614224038,-11252223409120158312613755,-981568077614356788062243,-314590156532973409475909,109261777074677373920142,-9874164067841897273191,2073474432299688417258,12833115805600942058935,622247212949372252708,-309594101012353157055,-106540891049688241196,-117029501580126669808,-53299293096802425797,-9497085048284516311,3042576901619146721,2268472644646934838,1125735206385586513,403945647226718568,40294019898627885,-37035818892332718,-27439765398541644,-11362200735823542,-2762681328399490,-39154302954212,340880815501237,314519228937053,172716145523776,10547598318063,-27435463866167,-6498306390541,331905874915,-538185410677,152576867685,177481264990,52131029853,541457567,-3136190096,-2022997478,-1355155712,-298299098,47104710,52850353,25489710,8499073,852049,-963153,-641950,-221347,-35340,12037,11554,5979,2037,-63,-417,-155,-29,-1,5,4,1],[-20112899786555314811,7887403997896686011,618436538084491654,-248544072886384693,-1791953833614985,-24610228166194181,-1436231404978570,-9888718835492608,1990225889097987,845110349530568,33483828942603,99356043085368,11007281437496,-9684981671803,-7510556805059,-1787043811967,-264473177362,23947206877,135639567827,66223049877,15761807926,192136525,-2254934074,-1210667657,-511863821,-217059076,-13744403,77800753,26772693,-34156,-3481662,-218402,-497326,-167361,38071,31151,9768,1818,382,-497,-334,-72,-4,7,6,3],[-1228012366707,-2215145076814,152303840307,486457902062,-141675737654,33885754012,-2746760447,91883614,-2012277898,-337469643,276371341,-40130316,26796543,12055555,153515,-1146201,-643362,-145827,-73770,7257,17586,6784,1829,-91,-191,-102,-93,-49,14,9,2],[3045007,-925494,-79513,-222845,141322,-24928,346,4232,-625,-94,-248,55,-12,-2,6,1]],169077201,72269340,74526914⟩,⟨⟨-142,-330,671⟩,⟨-1024,690,1024⟩,⟨-360,-1024,727⟩⟩⟩
set_option maxRecDepth 100000 in
def fsA_9 : Sf := ⟨⟨(2 : ℤ) ^ 22 * pk2 280 149 [[36241758839089310674384749,-2006105853828633144311274,-138572991291756558191066,-142579734620049330771614,32354159588024173993307,-4291221335745943063306,-1132005315015607211708,2273868610898687943492,452003291116293269993,6785826921036844473,-19410974613283663399,-15291301755565063843,-11523488121749430478,-3896305666106253351,-117059598928940466,351822951269689667,225159895248901118,100172360414299333,26282531576119489,-965582457094087,-4647295925791713,-2623074885318812,-886288381661280,-138943122263992,15068788319380,42337431318582,38973397425603,12695772108872,-4119454086791,-1750888138261,-175089205383,-124467293884,-17588057148,25497535952,16535651803,2528239369,-195637033,-280617516,-254791444,-109180754,-13869905,7970317,5447449,2221273,591184,-36711,-121243,-60192,-15546,-669,1673,1300,609,107,-59,-40,-11,-2,0,1],[-6698250968695432487,1520792164516887192,168628227874223278,40607950104496643,-25848005421941156,-1023310928228071,179086765440580,-2332750508157870,-16870994282781,161892824214648,51236744874851,13319846901617,6469476967748,561306715273,-1539979417241,-631893871880,-136105053245,-17915563696,13085999678,14179592589,6114399138,1103869447,-199438583,-237536330,-118797914,-57014829,-18387536,7741935,8029593,1345129,-546828,-96977,-74899,-45887,-8819,5945,3027,598,172,-16,-62,-30,-5,1,1,1],[817614629384,-761381084774,-5520414296,59442012260,1851625007,1256963741,-664206366,988648951,-449504794,-142216628,11551807,6952788,1960521,1529580,1184272,-24662,-154552,-49172,-15398,-4411,1037,1764,679,82,-15,-12,-15,-13,-1,2,1],[230795,149052,-51012,-52897,16325,-407,445,-229,335,0,-58,-3]],(2 : ℤ) ^ 22 * pk2 280 149 [[56191125954608597975020585,-14019298314881260813357170,-1135482653634188878875914,466526976188902743869662,113824718773610107305698,-15358448392159183785975,8645234163396067051441,13139897409689559499423,-2322645364804509703850,-1464309598063411035165,-120476700664165464151,-42346232191658059752,-22546232841517502541,10524255407222203850,11114917825526196361,2487974965249718278,36418402834146719,-149305414782176362,-146940521368490174,-81136396965025087,-19771758057128554,2389418125771420,3718787974294914,1397578995540301,457090689779746,237534885202500,16846386003648,-108646817789179,-40395369386826,4935919225424,6401051207339,485711602775,334314194387,172214546310,-49071893540,-59783910757,-13472840485,737568492,736887576,691016626,432423452,91158951,-25959270,-22194154,-8388454,-2414915,-44225,470163,272057,71735,1242,-7830,-5395,-2687,-621,241,210,61,8,-2,-3],[-6587484658986570167,8337581851271043639,133156528221964516,-1015297054400224612,22585185854801683,26802788163518796,2063846370817140,-9372781852790493,5657466181950891,1553174262103688,-490843398174247,-137846357496136,-7880674846779,-15159686078172,-9015246339241,2690335642972,2225870982866,394682423894,37593961153,-7731985085,-30441416580,-20381367551,-4526893534,1029660625,777745344,194674887,138437390,116152581,-13584095,-30241503,-9256733,1814380,604500,157741,209620,70380,-18778,-17730,-3607,-588,-36,262,177,38,-6,-7,-4,-1],[-5297099317054,-888265755968,935461288120,731987121472,-279965565994,-20902158199,1210047024,2411515914,-4151413711,318999665,1018302687,35702604,-48159598,-6837789,-1992084,-5734854,-1304204,681166,317760,68428,21920,1836,-7348,-4431,-685,181,68,35,67,19,-7,-6,-1],[3828512,-2002921,-534968,-96617,302190,-23202,-16477,1819,984,-1172,-620,281,82,-3,0,2,-1,-1]],(2 : ℤ) ^ 22 * pk2 280 149 [[49958819313778288113071880,-3556654605192533674835882,-793731956815409674707211,-437089039134993064434310,108696052188298286005813,-4323011585738546203149,-1837663518141519282654,6276782141133115793790,1796708527604256209269,-34883417229148360981,-177181411435612344153,-63713043943450264189,-34134893625650216097,-11285608119151913387,658432947950071568,1940888976133400403,932432260523726198,296601246674433451,50857051354489061,-20774989973314058,-22283421130130504,-9962500791400910,-2420580012561983,51168043488610,281334054500097,204273971252955,132056947072396,34569224669616,-19769537195324,-9274449089497,-1135396041275,-27709417265,71375391313,128662764081,78338396553,10762436333,-4682303946,-3074331247,-1298372233,-420820857,-13478838,71056953,38660323,11056658,1159901,-1034882,-879627,-355116,-60823,18446,18513,8617,2726,130,-498,-290,-70,1,9,6,2],[-12955092335329629442,3469158520271838253,766975205982620337,196490068899584897,-137849274373854420,-9354699546255346,1784459228344228,-6394840111563586,-522661015714301,693050373729264,347445551217412,33909235031219,6004344214997,-1278931594585,-6422917378593,-3044243490257,-478052925571,131872104874,118493970098,64851236852,23566618800,1993655872,-2826575692,-1775955120,-561641831,-146851768,-25326025,42882253,39779740,7367338,-3249148,-1534608,-452573,-161661,-31875,37011,22657,4685,-97,-547,-415,-189,-28,15,11,5,1],[1960960745045,-2405364788351,-127718556204,173708148242,74782896519,-1215471991,-6261323377,3179642794,-1335012459,-725614571,-81107674,86161521,26978656,5511490,4192623,115167,-911854,-443247,-81683,1198,12268,10745,4426,480,-380,-221,-94,-54,-8,10,7,1],[538518,844657,-203666,-222364,18790,13437,5895,-2137,1302,167,-214,-94,-3,7,1,2,1]],552514633,231139291,218190184⟩,⟨⟨133,295,721⟩,⟨1024,-578,1024⟩,⟨302,1024,818⟩⟩⟩
set_option maxRecDepth 100000 in
def fsA_10 : Sf := ⟨⟨(2 : ℤ) ^ 24 * pk2 280 149 [[8872857442218398020050453,-234118745819172044755440,-37678833076874156356382,-59246745682419818318581,6981289563470965947415,-365048685230164709780,-398492124903563732847,394147625416784585913,226587514138587222615,42308687145346402351,-7518928293742905507,-6469286128991443457,-3594032851919106551,-1487705198099649119,-271712904762626440,92924514467060112,94305133899676855,41264231276845768,11237400721870912,522626494968622,-1576811487747027,-1097709382764014,-403544324609820,-60893031705560,9542657095984,14818862935629,13606284598728,6634213253365,-645708863366,-952219849807,-298754996111,-42612601672,-1460401960,8649347320,8031807199,2725980657,141734272,-283202540,-165034973,-60590575,-12137323,3267190,4033066,1775828,397899,-34078,-82488,-44958,-13448,-633,1672,1067,406,79,-29,-32,-13,-2,1,1],[-1756294187373127413,205096986323609724,67727470556121477,45776204256980427,-9279209413737909,-2186529821444910,-217299066448875,-392135751522603,-173260105144796,6589881982264,36843849485919,12075495228413,2141654368392,62878426792,-381045242261,-315054735129,-122186099092,-15189126200,9240401335,7420615255,3215413439,839244487,-43934658,-173011465,-84591555,-25285366,-6687622,871482,3671509,1569554,82159,-167819,-77474,-22963,-6580,1007,2189,1023,182,-41,-46,-23,-7,0,1,1],[373911837730,-183225507495,-38506093376,-7344702383,10144241501,2152454523,-153495006,35629006,-18161705,-47633557,-31519658,-1945103,3386320,1607442,462371,103757,-21261,-43228,-21450,-4582,654,1044,562,180,8,-23,-14,-6,-2,0,1],[-49165,98261,7763,-10586,-6562,-158,806,117,46,21,5,-8,-5,-1]],(2 : ℤ) ^ 24 * pk2 280 149 [[15910234615452256540271435,-2986258809034107197523452,-702890072285688937778161,-73991467149843606416623,97975177752565912209270,8864165111011969506789,-11117982155349508179,3073549318519150744813,395488640601379809047,-454998012845553701869,-241678736000869798209,-38885466677765556713,2372474016034636197,5186570931578760084,4081320158787229355,1805679120217821948,309037322455141264,-124635639407509914,-113070129525158934,-47406761363974250,-11801461992194408,565026656477628,2492536302970737,1366565380029084,367270720686777,44389642082702,-16032351459246,-36850861390492,-26111255958240,-4099130766115,2801896583697,1606751455989,406582239094,53067599430,-18616178922,-32072492416,-17299181065,-3768723538,743809897,926488725,422098249,117834869,1467451,-20754332,-12886271,-4124725,-340408,465922,343549,132314,21503,-9151,-8863,-3948,-1021,71,240,133,36,-1,-6],[-3983257395849322305,2370124620565547097,611990318906150775,-73587138744601522,-147861311029103644,-15195367194744579,7981060284614348,-152537216846882,427010743399745,760098757472193,276729419820847,-54022706156615,-57528904794193,-17131305785547,-3171645929965,173532419854,928772703951,639374744394,197848230226,2342247576,-28894505740,-17507324293,-6326675073,-865595241,634870282,490960594,178844865,53985800,6579971,-13248659,-10851344,-2888728,332679,549632,233491,74704,9333,-10677,-8784,-3096,-295,301,229,95,19,-5,-7,-3,-1],[74688989540,-1259569231502,-75640380623,225040667563,96592720458,-7316670420,-16765632875,-2267578429,-357054800,-200387655,41638720,167118125,70376471,1513689,-8744707,-4365602,-1464939,-304884,123412,151906,67136,12499,-3591,-4347,-2148,-548,44,105,61,26,6,-3,-3,-1],[551181,421026,-184119,-207957,-12665,30590,15860,-384,-1075,-434,-203,-120,-7,28,15,3,0,-1]],(2 : ℤ) ^ 24 * pk2 280 149 [[11961813496398545474863227,-104272515479360756036927,-168145819298831510023636,-178979332294656780860106,7768371491699677587013,1744385258300787123352,403762605562122439088,1069124910487537370625,750869532795217246907,176091561460430770037,-31751809166014213696,-34272892254034340097,-15530699961440464013,-4995626290059286917,-651639117713073476,515491733542339604,435867391629643967,177080543663554634,38039173801181799,-4665856962633171,-9229807814883297,-5139945657420044,-1639497967489623,-127088482537394,148038907973828,106732469700671,58128853588845,21992191474263,-3030556856811,-4849851645301,-1910559431375,-268230068837,63747549889,77123930224,45438974100,15067488555,719944997,-2110002764,-1281004434,-424572410,-57910795,34493659,31703868,13586931,2883051,-497050,-768370,-386144,-108301,-1316,17134,10521,3640,516,-318,-295,-123,-23,7,7,3],[-3274630779808453189,180506513933007833,229945264758387351,176086358628484903,-15598505569895010,-11767423963376744,-3547731991115434,-1072663374687509,-553376834867617,-17479948724896,143150119059173,69017716899921,14193315954317,-1320355278666,-2651663936064,-1634270401873,-618140028060,-81642470187,60363451123,49394643861,19990901997,4305856060,-737737981,-1248756742,-618446199,-168870324,-15377397,17984818,21084432,9564255,1344266,-982211,-686063,-231333,-43330,11033,16362,8552,2148,-187,-450,-240,-74,-5,10,7,3],[887639541997,-379568939642,-164575654831,-66712304422,31651939232,14290282060,2484014938,-307872897,-259573535,-207440604,-149191518,-33794344,11017333,11482134,4283238,858525,-130682,-264664,-154438,-46980,-623,7666,4846,1728,219,-168,-137,-59,-17,0,4,3,1],[-206882,290863,74793,-8963,-33222,-7971,1459,1469,524,137,36,-26,-27,-10,-1,1,1]],1900842601,743117225,644866010⟩,⟨⟨133,270,797⟩,⟨1024,-529,1024⟩,⟨276,1024,943⟩⟩⟩
set_option maxRecDepth 100000 in
def fsA_11 : Sf := ⟨⟨(2 : ℤ) ^ 26 * pk2 280 149 [[2109720667462859041466466,15970393286330594561197,3407433545471671289788,-17041677659760132470095,-1045847886180978023444,-394314101173863822061,-84518701027859417133,69005974732294068869,71407567429435913419,28736350458320832115,4544100819746854358,-1490605900659336198,-1625871172960819063,-784670313402103262,-226985661426634295,-9371699838073058,33052658810102794,22334547815913097,8428881843101822,1533757398282494,-463529366586527,-560883433945191,-271551922172366,-70221184064798,-2030049113642,9376532308802,7495088300853,3780844486514,505718047569,-327125989920,-264059893686,-91986988308,-15452817473,5137440149,6013804614,2912199081,749783456,-46612318,-155517583,-86885508,-26937764,-1774470,3541020,2500707,934605,145026,-72269,-69968,-30787,-6877,1098,1871,972,281,4,-48,-31,-11,-1,1,1],[-393539761315620207,-15370496387593898,4272714745199798,16925425779177752,2342885356885155,-70820132315348,-360414013766613,-183334984432330,-87365866022075,-22791309954743,4148090140492,6614771264245,3251608976333,849041483206,-20955996165,-161958829701,-100528230882,-35211724967,-4292282142,3601841923,3053875485,1300023496,277814838,-59561980,-84738226,-42208121,-12635786,-1005687,2085417,1569078,593005,65138,-63829,-49726,-19785,-3712,1222,1471,709,179,-16,-42,-24,-7,0,1,1],[98646009352,-10776404350,-7860484592,-9243164546,-931968015,606653749,559745388,184024909,31635274,-11046118,-14969737,-7972400,-2186313,199260,537552,302428,93248,3388,-15575,-10813,-4051,-566,406,371,162,34,-8,-11,-6,-2],[-27721,12026,6641,3737,-493,-795,-425,-81,28,33,16,4,-1,-1,-1]],(2 : ℤ) ^ 26 * pk2 280 149 [[4093439894605960319506878,-324498674526695652648930,-201807357310682068373419,-92955039957325714920905,8808126071886111306838,6167135838085080074684,2522774393595270034861,1164485165476224757327,355693862198477867284,-24661692929086868889,-88107555915729166805,-46478863750103832291,-13219277256991980152,-429317063193812217,1996257509934562455,1367126775777311295,523650123436084056,88767690214592364,-37744112861549906,-40098921122758550,-18911398871826202,-4931399228474510,264224613991412,1065562973565731,616593286402229,206074678928610,28533151942659,-19318800910120,-20913618242679,-9481969527639,-1911453946443,548076946378,653398573312,310704774600,83839691420,-2099499202,-16885590442,-10528634875,-3639986823,-404197204,401440714,329502086,138172567,28713781,-6738587,-9557855,-4905713,-1406720,-8709,250883,162515,58574,8053,-5480,-5005,-2226,-516,77,144,78,24],[-1254294053103832707,198752755596092626,214308353399721883,105358681090606119,-12176624274234458,-15466884273337403,-5958751226474897,-1215268397267456,50503911904142,286069919425712,209633606667686,78187934919460,7799800513948,-10016527658739,-7706942185930,-3078072469779,-557659536739,220831021850,252663897997,123480278757,32450406448,-2347066964,-7741689337,-4625355249,-1536003682,-128275340,199330121,155038065,67609930,14836850,-3747951,-5464890,-2801229,-760883,32445,162693,100120,34865,3780,-4177,-3445,-1453,-296,81,109,55,16,0,-3,-2,-1],[291521742460,-175745973146,-120814322200,-49145100659,17151809384,16749436952,5836279867,133586398,-872192159,-561547870,-221743105,-35704825,24226784,24465677,11103060,2293536,-718773,-932892,-477253,-131449,8291,32045,19755,6765,559,-972,-753,-310,-60,21,26,14,4,0,-1,-1],[-49859,127673,56393,5390,-19808,-12243,-2766,1142,1290,565,108,-47,-56,-29,-8,1,3,1]],(2 : ℤ) ^ 26 * pk2 280 149 [[2712675411202804753024429,145421532857447324620427,9737076644634275554521,-41590952024767080690242,-7660650390919175879728,-1999381557221985922372,-180669664664607119119,230697587806247777388,239486404163627609211,110403039447530918673,24897892229428384019,-3139478345361069979,-6181149695721730285,-3401076582889518393,-1125566713373359329,-128128920614339804,117992984192228433,99472910389928266,43384600985128539,10395505932243766,-994605899477237,-2516870001736849,-1448451107507075,-476047239977014,-58122071560825,43389216202489,40977151142030,20737984617199,4903614843156,-680696643347,-1292233061050,-654091664903,-191137165124,-8786488429,28122255433,19819163236,7688711421,1355049054,-509099760,-565346203,-270113218,-71973329,2151068,14252022,8745150,3049269,386538,-298961,-260872,-113465,-25895,3733,7038,3854,1209,80,-167,-121,-47,-9,3],[-645293192088935411,-125345952278057461,-6785703362462887,43894750625395849,13679302512078343,2289963163247534,-897722133701668,-745172863141993,-401606598932146,-135599854369310,-9297384018280,21069548495744,15412661560999,5949208413351,1014511657545,-439326587150,-479307779344,-233916403292,-63808075869,2124321710,13426236344,8448505894,3032163403,397914579,-301394496,-268941843,-122138121,-31926840,2703805,8096381,4842956,1574705,112115,-217421,-160881,-64648,-12320,4056,4965,2480,688,-14,-137,-86,-31,-4,3,3,1],[188618648193,18062687327,-9690899311,-27897024147,-9141745108,-708153285,1669977966,994240103,349099718,43841194,-40066646,-37776744,-17623589,-3990402,925299,1414352,757963,226632,1380,-44256,-30033,-11376,-1675,1130,1083,501,123,-15,-34,-20,-7,-1,1,1],[-70814,11232,16143,15638,3156,-1079,-1711,-790,-162,62,75,39,11,-1,-3,-2,-1]],6076494280,2161357664,1816401156⟩,⟨⟨-137,-255,839⟩,⟨-1024,522,955⟩,⟨-273,-1024,1024⟩⟩⟩
set_option maxRecDepth 100000 in
def fsA_12 : Sf := ⟨⟨(2 : ℤ) ^ 27 * pk2 280 149 [[975078690752390014875528,32280732278934352795848,12698676906898888788159,-5027273074407254881037,-1239717060385991001368,-647404978383100768645,-233652788630609336930,-36022347306534244849,22649370512582534228,20860521566220567996,9372474175574933448,2523127196451681341,-3457815346853373,-455318657112770987,-303396843394049601,-119810880215357389,-24729950636498135,5368979739507276,8133558151080387,4473684246193319,1505469333087531,182151003411124,-154976067240492,-135056374830437,-63485809638629,-18451353039493,-291027496570,3618907219833,2308060149480,860058378560,146901385944,-54328274246,-63631886130,-32766783421,-10216037570,-760890514,1390546261,1075187165,463746756,111486584,-11557293,-28651418,-17159097,-6206082,-968993,511647,528114,260798,76931,2904,-12547,-9052,-3766,-841,143,256,147,51,7,-5,-5],[-149164019964771889,-24739399762803374,-10557152503879808,3360821364441778,2049825542685038,936743768147695,234478759229245,8798925286356,-45466627338703,-33786514451583,-14228923844780,-3136315803346,633931790184,1045328100952,596939978189,207231838517,25922787789,-22861260944,-20919355949,-9974435534,-2782632728,41146442,576507975,389193368,156425670,32232822,-8589937,-12577422,-6950171,-2300511,-210802,300980,247841,111802,28621,-2171,-7112,-4480,-1696,-292,131,148,76,24,2,-4,-3,-1],[34519890389,5041016046,3471795842,-1540763014,-1295153712,-691942418,-155968597,22299349,50956458,31907317,12200942,1878268,-1302337,-1338942,-681250,-202667,-440,42630,30578,12856,2742,-746,-1106,-631,-219,-24,28,25,12,3,0,-1,-1],[-10938,-781,-140,1043,633,331,63,-33,-42,-23,-8,0,1,1]],(2 : ℤ) ^ 27 * pk2 280 149 [[1888608964142946584211513,62852611364005036865815,-37291270626933712179085,-49793915529838620809385,-10384129613802109570480,-2234648415134796022135,257574644860222293997,648240922911807132068,431659101079318188321,169692566726714978826,31367988188329048874,-10562789864725989115,-13148056361009870116,-6998676171237833571,-2296829219551103640,-235544351533198433,280777322230252880,239197371277948745,110805443396846531,30247698261684130,-562372656937270,-6261786843684518,-4212289185967242,-1688984509580730,-359310759302343,76729084987209,125113468022019,72901634789370,25014770401159,3080420705010,-2676438561388,-2396483431948,-1135759387164,-322116374442,-3115690290,60071294677,41994589658,17336429595,3845213172,-692772439,-1218734126,-706432167,-251922945,-37413056,22804554,22943809,11422739,3450869,176067,-544351,-409458,-177448,-43407,4305,11348,6997,2638,471,-184,-218,-115],[-509386067518269671,-110952709778908068,13795052574946197,50320504734061831,19100031232351114,4428584062695653,-683147736144446,-1225386152128951,-775698873369186,-305377120791634,-53579282078124,26303516330135,29887966461604,15715505580431,4971602812481,282581446610,-827009920506,-646433884540,-288811158254,-71993924004,8302893431,20701114592,12983346989,4958851837,864410298,-397696715,-459681189,-246057566,-79883075,-6180849,11901309,9600811,4350699,1126477,-83503,-285867,-184448,-72248,-13720,4870,6177,3364,1125,117,-144,-124,-59,-16,0,3,2,1],[123684591047,28228881794,-3145751064,-25235895885,-13749637587,-4145494082,565225882,1256943470,798484683,304996680,44249119,-37563568,-38188700,-19705003,-5918979,55402,1357071,983283,421264,92337,-24676,-38136,-22433,-8070,-1028,989,938,468,139,1,-29,-21,-9,-2,0,1],[-41834,4331,8136,11729,6116,1938,-503,-931,-600,-220,-18,42,37,18,5,-1,-2,-1,-1]],(2 : ℤ) ^ 27 * pk2 280 149 [[1177838079514739782650790,106295275338694247330024,32514336484382801847944,-7059532191019675794287,-3445240396468224013514,-1971020649381242954881,-787600392989620533287,-195669648313725513597,22672803389806189308,51704270398298995049,30601598512072782576,11359631478974206856,2088591242068968639,-679682685580155731,-858775176288229811,-463355720670756689,-157369185285461110,-21015355389202978,15239091723102765,14491098154486100,7110807005179284,2151887706592301,137053320388964,-307773016092882,-240462842102066,-109274060378086,-29277125578764,1405268139566,6263722231125,3987591017681,1538506393155,315600411411,-72636076576,-109525769315,-61644672488,-21635285639,-3199214637,1894455037,1906636922,951476954,292796846,20939464,-41125080,-32249117,-14371656,-3761402,142226,812258,531635,211341,44340,-9686,-15102,-8547,-3006,-442,268,268,134,41,3],[-199421405613431191,-76233916564929921,-33865116750388228,1014837558282597,4396674923963429,2943943237649036,1131763523925698,280723627343692,-36069519524360,-84227478840493,-53169849438607,-20699723709852,-3902369888970,1413893927248,1795495512018,991148939422,341737763049,42498188898,-38863238867,-36186982497,-17848641709,-5365438545,-210277253,926440479,698846634,310088932,79370676,-6592938,-20546689,-13134001,-5119575,-993255,316859,419218,231890,79808,10083,-8735,-8126,-3973,-1179,-42,204,151,66,16,-2,-4,-3,-1],[46718318236,19296842834,13695285540,803454239,-2294389704,-2146106706,-940311733,-233443995,41225680,82533689,53083524,21127561,3825562,-1862935,-2221544,-1229196,-419782,-41247,60625,53283,25916,7496,-73,-1649,-1183,-510,-120,21,40,25,9,1,-1,-1,-1],[-19744,-5978,-2917,764,1246,1113,524,126,-43,-65,-41,-16,-2,2,2,1]],17814177985,6043804815,5245728540⟩,⟨⟨148,259,819⟩,⟨1024,-557,855⟩,⟨290,1024,1024⟩⟩⟩
set_option maxRecDepth 100000 in
def fsA_13 : Sf := ⟨⟨(2 : ℤ) ^ 28 * pk2 280 149 [[443905746195809680528846,17611097430109875972097,9633395595750922924963,-7987549688001918217,-110579647372523744586,-233773065145389771298,-151219283117702164807,-61485667619055056557,-14222953419243431467,966177211257249379,3079326133034798131,1950427139534577400,789608908265256617,195108646418565047,-7287438228949853,-40232066238309946,-26528218553554910,-11086975412137076,-2868827240072003,29493468410497,544491697348109,371986511464724,159438792696977,44205013471269,1209077596392,-7540928708301,-5413364387021,-2243420525113,-618398596271,-29322568129,89623360991,69478868829,32309871807,9911070586,1018191145,-1102414324,-959737561,-471148453,-154405919,-21793769,13106665,13226298,6884868,2404200,421589,-147007,-181363,-100597,-37367,-7735,1462,2463,1466,579,137,-11,-33,-21,-9,-2],[-51188653832634122,-8853167407930363,-7076599041983617,-1177361339534649,-15375730728755,214484739575745,149782642937822,73666610340988,23273743654107,2498352416825,-2717133103813,-2455688460476,-1243632574145,-421186883161,-61993603388,37411412222,39176194869,21024104678,7550070320,1351744310,-497225731,-622385458,-352413846,-133694546,-27837474,6086036,9832229,5838764,2299292,529402,-59701,-145647,-93471,-39261,-10228,211,2124,1489,662,190,9,-30,-23,-11,-3,-1],[10026167217,892152821,2050928033,699367536,156015768,-67671653,-77398835,-47055549,-19049355,-4530065,706938,1537577,1022252,448776,122477,-2678,-28001,-20570,-9602,-2904,-171,477,393,195,64,7,-8,-7,-4,-1],[-3096,-454,-397,-107,-48,15,27,20,10,3,0,-1,-1]],(2 : ℤ) ^ 28 * pk2 280 149 [[796556584696383235518323,84838945634608376183268,15581282489481558388655,-9758225531462527704040,-4055758329718921472430,-2117078632050835361397,-816947372367032283518,-186905554084869728776,28032626441365771036,55209393444341384870,33617067462527975120,13617844332374306557,3359222278757071630,-178672596349577404,-764959799754621513,-512409457658364257,-220647500016663076,-60212925186797702,-1062631292408246,10695862960191207,7840354879104933,3558804400289369,1051755868101370,79591235145951,-145378957325937,-120073088217495,-57671120397789,-17761202772647,-2010287427079,1885231978251,1714637890531,877035499197,303105843050,50892212102,-20888528372,-24502528288,-13551734313,-5056028488,-1054880122,200172399,341872487,206387868,82922077,20302144,-1136416,-4639809,-3099729,-1339321,-372300,-13424,60619,45837,21318,6592,691,-749,-666,-335,-113,-18,9],[-142213697127963563,-72653342205780622,-26845262617949262,1123417934866760,3805089284663198,2760028275291726,1261527018582968,421609794451513,50501174726286,-50707189187414,-48541465173065,-25842826834298,-9296021388084,-1633839632410,685445108667,843091666466,486300924875,189184359745,41454777398,-7638976544,-14021017648,-8804171424,-3668655376,-936386186,47516190,223532277,154848155,68635638,19521612,692557,-3343295,-2588190,-1233791,-391339,-42434,46209,42122,21659,7524,1232,-579,-665,-370,-140,-30,6,10,6,2,1],[22055250784,15292127587,12231933718,2894194769,-595240111,-1386650232,-895621444,-401754354,-110331676,5219634,29960600,22523688,10889496,3449039,256928,-564225,-492810,-256481,-89940,-13430,9110,9833,5540,2116,430,-122,-183,-112,-47,-11,1,3,2,1],[-10366,-2149,-1797,-554,-66,360,348,209,82,14,-9,-12,-7,-3]],(2 : ℤ) ^ 28 * pk2 280 149 [[504294806913871043353322,45517129296166936892465,20248718103905604124586,2021345496156229473986,154250690378627604246,-384934515330979846462,-322438076409137147797,-160002299133950959954,-52149901144001281606,-8062062334339199527,3590066436306553043,3985993686214020777,2146814909439145309,788450346241326544,164570432046108967,-27986443873398330,-49885114325292706,-30095294470235095,-12098832233150631,-3011350996742019,100471379900192,623973613378616,422934573134228,186387426741692,53382119132496,2829045214440,-7808643192324,-5784408374397,-2707609153156,-868169934601,-123556426512,74550208822,76048523004,40336955106,14601077272,2919822950,-625330118,-985486981,-585226221,-233740384,-57823049,2195614,12286747,8336742,3653446,1053049,71314,-144817,-116386,-55976,-18229,-2577,1553,1586,842,305,60,-14,-21,-12,-5],[-53669801276237120,-20368258485037701,-15299078011639641,-4605957526584615,-926915997989230,142589063061684,271213043294547,185389870319166,83010295955988,25067147023256,2076900536560,-3452870178995,-2961804738811,-1506376984985,-526134814382,-90013231337,37731913547,45572589645,26076749014,10175355443,2332563300,-290917752,-671605311,-435697049,-187320261,-51393167,-782403,9388209,6986001,3269968,1031304,116040,-116024,-107289,-55652,-19710,-3555,1234,1586,915,358,83,-9,-22,-14,-6,-2],[8925060801,1638162740,3934330373,2211567977,885681616,146725652,-75768356,-96701582,-59296294,-25725210,-7027979,209230,1713730,1289133,627376,206323,24110,-25594,-24724,-13455,-5029,-993,301,435,266,110,28,-2,-7,-5,-2,-1],[-4378,-1289,-809,-390,-257,-87,2,29,25,14,5,1,0,-1,-1]],47456467207,15145930869,14508726443⟩,⟨⟨-169,-287,791⟩,⟨-1024,644,847⟩,⟨-328,-1024,1024⟩⟩⟩
set_option maxRecDepth 100000 in
def fsA_14 : Sf := ⟨⟨(2 : ℤ) ^ 29 * pk2 280 149 [[203150451220044810165009,6069724071506181086086,4745775162001447022026,606796653523327551642,176573427456651202387,-5441315408953775046,-37597262195265334845,-23868782237511727407,-9603233509180932666,-2633298389500864975,-224552564592266975,286319536123057138,230576354799153131,109024766790175053,35601068268483193,5936123913351072,-1948377209737013,-2330702649581876,-1261161079995602,-465841911214656,-104276590646894,7245684225558,22597788079031,14660104264392,6101330697356,1607948216487,79862714297,-167193757190,-136823406107,-68450191224,-25140135222,-5511872317,468866779,1265006426,796677773,337705810,98869002,11128402,-9106503,-8219448,-4158348,-1489079,-326334,26981,74442,47213,20172,5986,721,-522,-488,-251,-92,-21,1,4,3,1],[-18511596388275419,-804243983802778,-2472599339748736,-769838024137267,-230655179048962,-46304053732246,6334254112516,14100823850309,8706606963418,3769958205309,1149009907417,144554844854,-102248109970,-99384403277,-52760803241,-19830948768,-4664013548,242831874,1013675511,678942619,301184928,92423087,11695730,-8392453,-8100823,-4228876,-1542337,-351462,22395,79487,53369,23864,7478,1053,-588,-608,-329,-126,-31,0,6,4,2,1],[3604164179,-651408211,353337022,210546942,111120753,41858578,10500731,-537636,-2423731,-1821465,-913860,-333040,-71946,11532,22964,15055,6821,2176,300,-197,-205,-114,-45,-11,0,2,1,1],[-1001,-53,-71,-11,-13,-9,-4,-1]],(2 : ℤ) ^ 29 * pk2 280 149 [[323359909889963067908220,41887336883638316157025,13520233655868555511202,626407088263201012091,-141322498075397415531,-401578258585985831916,-283990508576036421255,-130983234374216962327,-41118737435704630615,-6144699106868392450,2754103539085672088,3034000592343768698,1647919104365187722,626828365553563615,151271482918710158,-3814218997116939,-29217233107708541,-19814621319759198,-8758715664555260,-2656292074732600,-323544489043749,236700308491221,222106987944795,115709355213974,41484948221258,8426466122852,-1284023221511,-2156436659112,-1337784469280,-573911045339,-174893855275,-21212481953,15773849688,14862991188,7722719064,2851190888,662392769,-30906202,-137471091,-91549200,-40565298,-12632089,-1831720,911316,961997,519508,198672,49533,279,-8447,-6008,-2767,-906,-156,48,62,35,13,4],[-28746679014716080,-21874223162077728,-12006249697176828,-3484607172614181,-762335083682049,59883511363755,181988258418277,133497589139539,64397043154429,22608569297050,4574185122251,-901779134160,-1525647895921,-955397002106,-416059596246,-126204793330,-14616949175,12860428153,12102440009,6422958411,2425507396,573161409,-32157871,-129733731,-87988233,-39589153,-12386231,-1764366,986594,1038721,574864,225545,57822,457,-10245,-7487,-3538,-1190,-214,62,83,48,20,6],[869274630,955096569,2519390735,1604559963,748843316,216985024,19696252,-32827651,-30475738,-17534430,-7411374,-2132735,-124423,344062,291635,154495,59474,14365,-956,-3581,-2516,-1191,-402,-69,27,34,20,8,2,0,0,-1],[-2402,-371,-72,-48,-126,-82,-36,-9,2,4,3,2,1,0,-1]],(2 : ℤ) ^ 29 * pk2 280 149 [[220097984970615300587548,14409453299001921192626,8575793631240779604888,1676720129998766102816,485036286371182620035,65642335812399058095,-45777335265517775262,-41495490892276730614,-20183593386166551356,-7163953573334453026,-1620667935331620961,76027028787794400,318351393901638523,206403213368355515,88877803537788712,26591478730062034,3393628976860534,-2131846440271761,-2038713635341536,-1043385699505667,-374252396087257,-82435302842086,6260473799657,18929972587011,11918052579385,4887092670550,1367587592782,199704685707,-99564324402,-107841731894,-60283812758,-23500433365,-6134665621,-269445471,859279451,648894085,308253445,105155562,21005988,-3263917,-5885618,-3570900,-1497965,-439628,-51881,38980,36308,18828,6995,1680,-21,-304,-211,-96,-31,-5,1,2,1,1],[-16395102661106457,-1630692147501149,-4077508811791904,-1709698813757276,-598373420668800,-189304740592137,-32459718808798,11844820704090,13904678071644,8184422607955,3469014548253,1044658473935,135807736661,-90213445262,-90064426027,-48931288210,-19129806072,-4988935562,-149312832,790944322,595675953,285924867,98395597,19140691,-4046364,-6312803,-3776083,-1587730,-472043,-53331,47402,43887,23123,8739,2131,-38,-410,-288,-134,-44,-8,2,3,2,1],[2899727348,-1349607621,255228723,327249476,217601967,113091174,43964439,11640888,500793,-2125921,-1774228,-949194,-379242,-102252,-2956,17967,14249,7278,2718,632,-51,-160,-110,-51,-17,-3,1,1,1],[-1282,-240,-101,-3,-9,-15,-11,-6,-2,-1]],117668017989,34493775813,41577154374⟩,⟨⟨-203,-342,746⟩,⟨-1024,793,946⟩,⟨-387,-1024,1024⟩⟩⟩
set_option maxRecDepth 100000 in
def fsA_15 : Sf := ⟨⟨(2 : ℤ) ^ 30 * pk2 280 149 [[94299750460748130309002,1097003774138425937204,1936216802960351961574,326772786826567782879,110404674710727659214,23026141075093282614,-3862978364969643825,-5633252577389481627,-2966335119300973983,-1115614038073410195,-284926077377831248,-15351000036128513,33414361609228026,24324197091494619,10800888420489639,3305075645535832,481966149490266,-202042983864389,-208691200474195,-105148450009489,-36085075989182,-7244945349252,920985223874,1883211848698,1078809547277,391877988492,91027421729,13360257189,-6388532170,-7151048799,-4061817411,-1561984509,-408875560,-29895015,43563730,33866421,15891879,5355607,1110330,-90284,-232970,-141865,-58763,-17301,-2452,1053,1094,572,214,55,3,-6,-5,-2,-1],[-7928921094035609,1068431956525072,-651975507617308,-225088180620439,-79819668818600,-29840587036268,-7592312048647,-251062120341,914384513122,694578103114,333350392417,116428287087,26167069242,-973330984,-4952603793,-3238690687,-1407232265,-432449967,-65032280,26412079,28584476,15119606,5627369,1345729,-27260,-235569,-153012,-67093,-22910,-4512,746,1283,772,323,97,14,-6,-7,-4,-2],[1834018163,-565012545,18891964,12329669,12197173,9195706,4159600,1488638,428962,35394,-51117,-43642,-23011,-9055,-2500,-209,289,245,125,47,11,0,-2,-1,-1],[-415,25,-29,0,2]],(2 : ℤ) ^ 30 * pk2 280 149 [[131254660082133888612818,15022270575653608312050,5989173666253792268662,1114922430746128164551,317036761543861303574,27633382004676740007,-41471328807959115456,-32034033397787433307,-14575163770303140833,-4854456978922952531,-983487858362351701,116538046838054034,233972593424377273,139175132848289218,56187535808788013,15410994802044039,1319428570306358,-1594594116562963,-1281699979751685,-600773823648245,-195311003596551,-34501568096816,8310042409895,11655222720636,6355862093189,2287980648655,521730506803,44313385630,-61226482800,-51695584356,-26639417301,-9556221278,-2206266324,41594962,383382620,255114931,112543411,35757160,6325776,-1414718,-1973971,-1117226,-444989,-124433,-13636,10606,9420,4729,1715,412,7,-62,-44,-20,-6,0,0,0,0,1],[-3721737899299047,-3820468630459925,-3105542466179690,-1250844579654513,-429339720905297,-134329607016211,-24036337748281,6512763650444,8312338841326,4922204709602,2091282755239,646229166446,105796390845,-34646750694,-42210314020,-23731650822,-9501414958,-2645144469,-248112407,270277708,228709626,113270492,40236264,8790217,-702250,-1932260,-1206745,-525215,-168409,-28580,9059,11261,6395,2573,725,74,-70,-61,-32,-11,-3],[-491174411,-886636894,39401343,165427323,122325236,67622649,28518003,9518552,2140554,-254950,-592534,-397578,-189686,-68020,-15694,787,3421,2357,1103,378,78,-11,-22,-14,-6,-2],[-691,-164,-7,41,18,2,-2,-3,-1,-1]],(2 : ℤ) ^ 30 * pk2 280 149 [[98983999359372908186359,2978886226978592338213,3163347823876028905718,673737642566388578497,217997825162852754365,61205298706643397716,1967508246876373705,-7146180018267821889,-4660230132378312609,-2070694111755936419,-664834486250618692,-122717157462606463,19147895692390670,31343124048077915,17712304132756034,6825230935554371,1756799143017421,99943969247807,-206436323120144,-150726320220133,-66681942503916,-20506316882227,-3135304028773,1323211111043,1360975889824,655191325255,221942576410,66819728217,10704605248,-4830130861,-5328014800,-2821097132,-1072893236,-283333227,-24275899,27850906,22626767,10930529,3853243,897736,5749,-136068,-92862,-41552,-13604,-2704,307,636,384,161,49,8,-3,-3,-2,-1],[-7345785483160343,1894903802580298,-869619939104713,-383943608804749,-137531826352252,-64437116493541,-20735835149654,-4073876420963,122207198741,812011523684,544870354214,245231267153,82941757343,17773605222,-1176943287,-3681543490,-2339968747,-1010554156,-313605592,-50953711,15850951,19003930,10435216,4053148,1020523,42292,-131650,-96846,-49927,-18095,-4323,39,765,530,245,83,18,-1,-4,-2,-1],[1911139393,-997780743,-60510536,-11878947,2191595,12838158,7094115,3250419,1365691,397814,54053,-29969,-32472,-18634,-7901,-2480,-411,138,172,99,41,12,2,-1,-1,-1],[-531,0,-59,-4,6,2,1]],406981012369,97009241040,229237144601⟩,⟨⟨260,434,573⟩,⟨1024,-1024,1024⟩,⟨479,982,867⟩⟩⟩
set_option maxRecDepth 100000 in
def fsA_16 : Sf := ⟨⟨(2 : ℤ) ^ 34 * pk2 280 149 [[5572975561817389828601,-51359853476099253251,91129514171828836244,14584726355564835361,5227847926371281955,1479528903066449696,83305520018640399,-137463256370249997,-92526624363099515,-40315175320210459,-12489488778133615,-2079330421994823,498872168509171,623204989897474,324575529889627,114385427829152,24227055706957,-1825265183289,-4861825869308,-2834911245921,-1069577288600,-254910910061,-73850957,43941741952,28385339391,10385813025,2562708872,583522673,3170394,-122459886,-87681377,-38585020,-12035623,-2212147,316327,526286,292095,111376,29256,2667,-2506,-1990,-916,-301,-62,4,11,7,3,1],[-515492513559238,128280741317721,-20086106930894,-5195974629990,-1830424839630,-989383968957,-348074388694,-74193034841,-4472333212,8736755179,6645285354,3040272957,990103600,195522610,-23332698,-45559040,-26143770,-10108423,-2580692,-119482,319815,224905,97929,29955,2991,-2723,-1959,-856,-368,-101,-11,9,8,4,1],[140039704,-42904911,890562,-861861,-308578,71461,59264,26959,12652,4391,914,-31,-157,-109,-49,-16,-4,0,1],[-27,6,-2]],(2 : ℤ) ^ 34 * pk2 280 149 [[6874304092235632516150,494893169123283645830,265676531175196873835,59478588661449777349,18706750019143252538,5116629694921845132,-32628725729225772,-694694127014050502,-416434628346474716,-176098707308698461,-52466000601755455,-7614399741034093,2800992151534326,2975698208420803,1506688017030052,522638125998658,108624482165872,-9771957979046,-23059151281738,-13395004881973,-5090716269472,-1238392516564,-16621918970,200116654303,132299065657,50181022229,13014570950,2782064098,-166363866,-684675461,-454589254,-193530472,-58989619,-9655079,2430130,3034391,1627525,612150,158408,12759,-15073,-11702,-5403,-1797,-376,20,69,43,18,5,1],[-78562150881548,56664228533447,-79413769655721,-33044252477163,-11231711866905,-5335973207928,-1550216998218,-275231913246,17813690250,63722155686,39070914729,16296551412,5072140952,867385611,-206077482,-269627271,-147498362,-56087522,-14220561,-684996,1753467,1260240,561543,174215,22487,-11853,-10635,-5492,-2340,-652,-78,56,52,26,10,3],[27460008,-81632288,-5015160,-3009064,-810581,773912,353263,183379,90641,27641,5943,-254,-1277,-844,-382,-129,-27,3,6,4,2],[-34,1,-7,0,1]],(2 : ℤ) ^ 34 * pk2 280 149 [[5756053723960897107633,-46354021224616765239,143849954052045173891,25809021786192916306,8420410603206266495,2995112631969355517,357030122412202703,-147653662728748850,-125041342112536657,-63006067083682768,-22196641220363585,-4990333112388805,-6577260367053,718373836504011,460313594527514,186969511965612,50658469017484,4386328309431,-4812989841544,-3727735621346,-1644263924099,-489218051855,-65425154421,38597640175,36187227527,15516690742,4580429000,1390665605,321721606,-77802972,-104340739,-57556635,-22213736,-6171510,-805359,368272,352819,174721,61987,14858,695,-1682,-1186,-525,-169,-34,2,7,4,2],[-584465156598381,230800953562248,-27001661873859,-7237779027819,-1765962203706,-1746290343335,-650207993195,-168359296270,-37481012759,3639586056,8046010703,4575354093,1821300995,522964768,66518136,-34862247,-32311008,-15787318,-5373083,-1089200,102313,225105,132256,54593,12026,-484,-1451,-822,-564,-207,-60,-7,5,5,2,1],[186662077,-81281367,2120065,-1898042,-1220912,54654,45208,23284,19888,8491,2706,703,62,-81,-64,-32,-12,-3],[-41,13,-5,-1]],6451751091651,1370451793242,7286307625393⟩,⟨⟨374,445,304⟩,⟨1024,-1024,1024⟩,⟨688,545,487⟩⟩⟩
set_option maxRecDepth 100000 in
def fsA_17 : Sf := ⟨⟨(2 : ℤ) ^ 36 * pk2 280 149 [[1343924678188454043434,-37170679717780112588,17031290545243834951,2026612647990205636,804202894997046741,241190097815531267,31362275422243330,-13196203117985052,-11310248151216324,-5168016285720512,-1749449888394126,-359032082916627,30223549831786,68694741578709,39133942249213,14711001400069,3446398261635,-19545203614,-531508827095,-335273440606,-131957573636,-33279161974,-1196204093,4919516033,3444566985,1277827306,307847493,74295704,9099231,-10643411,-9564970,-4542667,-1487454,-330797,2367,48087,29469,11800,3265,387,-212,-186,-87,-28,-6,0,1,1],[-150083288162672,40958091068441,-2749380512373,-216413124077,-65681942354,-73112118574,-51541179607,-12988804506,-2429951994,-116201382,500911574,319930368,117920949,32573038,2707991,-3424090,-2510683,-1088035,-315278,-32308,27758,22095,9980,3361,389,-369,-203,-53,-26,-9,-1],[44113192,-11919061,281010,-102986,-77581,-22677,10558,1538,367,499,53,-13,-3,-4,-2],[-8,2]],(2 : ℤ) ^ 36 * pk2 280 149 [[1536703641738297911475,21263577754344323550,46644323552468696627,8390539887425895455,2740003492534109514,1053405368392852020,102922830135413638,-54752455683917081,-42373258621813994,-21605582729939629,-7370160279085183,-1528386513245092,74439759637437,273494822127178,164075826987466,63368388442922,15761377002531,496278736442,-2087049365870,-1408634546083,-578501167779,-155245856864,-11424363230,18559638278,14518274507,5709420071,1403582085,343049565,46682296,-55095139,-41982802,-19758258,-6608645,-1405546,39090,223353,136137,54497,15128,1843,-969,-871,-413,-138,-28,1,5,3,1],[-74920811902481,70475802114808,-13553032642727,-1535932068501,-391031979125,-645378509362,-175942347893,-41671580281,-10711489407,2371137585,2720163022,1311954309,485857139,119105795,1849625,-15832464,-10395208,-4350298,-1207743,-112436,108891,85310,39270,13329,1230,-1252,-607,-264,-161,-38,-8,2,2,2,1],[42335364,-36242914,5265419,-1341339,-537851,96719,-7640,-2086,5872,1619,494,221,32,-13,-11,-6,-2],[-16,10,-4]],(2 : ℤ) ^ 36 * pk2 280 149 [[1385713161471756081884,-59646964324091573458,28483740045151520542,3208146840694845403,1081368653467378586,454034245031723126,68379863723942596,-16354049860336978,-14730316813286916,-7570654737699376,-2812645513277592,-649826354096691,-7169271789151,83761075218049,54782631413037,22299122091013,5880711105084,414276245078,-617824575186,-455101602327,-193904791630,-54282326583,-5565478724,5312060521,4705905252,1925910197,447670007,118671090,38766635,-8576669,-11749335,-6364340,-2351183,-650549,-76068,41768,36035,16981,5617,1153,-52,-191,-113,-44,-12,-1,1,1],[-208262602296856,79991862563057,-5735245916001,-207538940759,207554078651,-147030092612,-95607708711,-20186130466,-5970699593,-936546600,738952267,491696004,188576277,59146768,7251364,-4421009,-3607519,-1645931,-500185,-61270,35808,30144,14084,5356,573,-633,-217,-15,-37,-12,-2],[71798224,-27433827,1687210,-42599,-264197,-18379,25755,-1791,48,767,-81,-32,12,0,1,1],[-16,7,-1]],15965953861360,3866817639208,21096734708795⟩,⟨⟨-391,-450,284⟩,⟨-1024,1024,1024⟩,⟨-758,-472,433⟩⟩⟩
set_option maxRecDepth 100000 in
def fsA_18 : Sf := ⟨⟨(2 : ℤ) ^ 38 * pk2 280 149 [[328136463955939647780,-12637431209880093424,2918140454019469113,304350971003279282,114917022773899236,20892396155183915,7390338736500093,-1308618895997038,-1581066021837080,-550571524745165,-206156225702774,-48986372115703,3470783900559,7689851333173,4306369321010,1687520905065,403327256746,2483088780,-56754092750,-36619024709,-14668679524,-3795544362,-181684045,540579942,363790044,139142951,35085107,7334037,-279696,-296891,-1158301,-574907,-178268,-47323,-3389,5042,3330,1398,418,60,-20,-21,-10,-3,-1],[-43103004354102,9398685344358,409617172547,-140944613944,7080325557,20987678525,-12336980720,-2860046065,-120416764,-277981091,16998055,52847903,17577245,6193701,1493385,-299542,-362841,-174369,-60699,-10410,3196,3433,1640,594,146,-54,-52,-7,1,-2],[12096358,-1223830,-900916,194429,1483,-28340,7532,1484,-547,190,23,-29,-3,-1,-1],[-2,-1,1]],(2 : ℤ) ^ 38 * pk2 280 149 [[369835837830508401662,-17284734005777463688,9951938414704956885,676891783398908396,282307867423458714,164219201551379990,22739117129591935,-5968849802178115,-3790007625390499,-2285174122548679,-929851720938073,-207783014320879,-7043532598242,23466967461969,17184578877396,7233512556913,1968798163974,189851877696,-180317114088,-145130504102,-64104806321,-18684004059,-2382086615,1449234286,1545192552,682290702,137938344,20220370,13725672,-4828404,-4482187,-2165445,-777600,-205818,-10870,19799,13672,6041,1801,272,-78,-87,-44,-15,-3,1,1],[-51709050744959,32913326164808,-4793919779898,166794915058,218528472386,-87576741755,-36322764398,-76543074,-2517702458,-409166855,419928809,139831079,47096498,18510327,342141,-2135400,-1137656,-488137,-129085,-367,17018,10115,4215,1557,-18,-324,-73,21,-17,-3,1],[27600217,-17063886,2475160,242782,-307232,37484,26764,-9524,592,677,-346,-8,23,-4,2,1],[-10,7,-1,-1]],(2 : ℤ) ^ 38 * pk2 280 149 [[340860315935272748412,-23040469877572558675,5562989347806359025,519574531145465880,109817793725409588,44008919931926238,16170698856257869,-2952842326233086,-2267549342763369,-742480195619959,-343255229857706,-81789014324917,4740106518069,10502263949910,6282933266946,2600939482388,632146683946,17709551733,-78505548546,-53590901270,-21943136216,-5702368917,-366971569,675526797,538388594,231920827,44982978,1621797,2402273,530549,-1654218,-786786,-249654,-81518,-10141,5698,4194,1951,651,119,-14,-24,-14,-5,-1],[-70197820288221,21199428910423,408636262624,-487110699656,121433982638,33272939158,-33178941866,-3516119712,-28750461,-685866345,105017570,118200389,28415134,10942527,2204458,-1047778,-763027,-312841,-97950,-8619,10220,7005,2865,1008,156,-187,-98,6,4,-4,1],[23368960,-4566710,-1986062,717881,-68234,-62163,27329,1585,-1802,607,-23,-94,0,0,-1,1],[-4,-1,2]],42403531191387,12716576594048,57093677326148⟩,⟨⟨382,450,292⟩,⟨1024,-1024,1024⟩,⟨754,485,440⟩⟩⟩
set_option maxRecDepth 100000 in
def fsA_19 : Sf := ⟨⟨(2 : ℤ) ^ 40 * pk2 280 149 [[80096989243530136316,-2789051159607818895,248762756970492322,101406128961310222,24787456168695917,-4802692949385509,1639055772518558,169826812453447,-388283873254171,-56848598260347,-11026461180231,-7639281471716,797665719349,1325772593981,431016403879,159220707264,40378080238,-5064612241,-7644408859,-3738187507,-1403316579,-339943827,28031035,86598875,29065708,8065907,5295396,2380005,-1479287,316490,-107618,-97791,-19560,-4204,-1514,485,447,149,51,11,-2,-2,-1],[-10387834988224,556020352523,750688463340,-83209843245,-30428725142,19806827913,-1474133471,-2104299938,240447692,-27180236,-53725295,13773419,6640840,557486,605474,124917,-87890,-42414,-14478,-5090,-160,773,388,133,70,7,-18,-7,3,-1],[1775365,1366173,-685197,-4430,63454,-18933,-3005,3042,-238,-166,92,-5,-11,1],[0,-1]],(2 : ℤ) ^ 40 * pk2 280 149 [[92727049736160292633,-7543062812492342968,2009974925236500592,199598379669617658,-15809288541068274,18055365109191370,9030640565154929,-1914020121683290,-687388198524902,-80233143888003,-132194122187056,-33969653974477,3368708672956,2247375586305,1537127211000,900838174061,223249381122,13603770625,-16017165319,-14895522645,-7117333059,-1975937085,-256137910,113601146,149792478,84961793,15647199,-2999529,1238127,981908,-765585,-252866,-61081,-35348,-5698,2589,1268,618,270,48,-5,-7,-5,-2],[-21164333163218,9035115335125,218544062393,-589282825928,155262768208,23704175038,-27584996278,1053235198,1232732620,-737088160,69590548,94930239,-5115669,1658946,2165743,-831620,-389745,-47892,-30903,-2937,6507,2661,740,336,42,-108,-44,12,5,-4,1],[9908833,-2254548,-2020733,970086,-82411,-90772,38344,2312,-4556,1045,174,-199,18,13,-5,1,1],[-2,-2,2]],(2 : ℤ) ^ 40 * pk2 280 149 [[83449265101952654803,-5604889624895898611,554500109948562340,246311464706479228,17411065509721460,-9537426880730871,5081201732695243,66623273869428,-795184159774986,-45542286076678,-15730149274609,-17568582643905,2139311937855,2492033068423,597418741725,265159006682,73710206208,-12529078269,-13520845408,-6000774325,-2315590226,-507477664,84030678,132087853,45569158,20033084,8407515,582102,-2521713,991224,-180447,-168748,-17325,-5921,-3987,743,682,170,78,23,-2,-3,-1,-1],[-18798832570850,2097830467155,1722254189702,-340559010691,-43444630018,50419775175,-8343532174,-4919690308,1038881154,-89375716,-128272878,50522350,15193244,-763353,1179186,146865,-289556,-91077,-21133,-7489,1503,2222,792,237,113,-20,-45,-9,7,-2],[3899589,2754664,-1925260,114144,170514,-62645,-4243,9360,-1321,-503,305,-32,-34,7,0,-1],[1,-3,1]],161912833687927,40064066393044,189969903922465⟩,⟨⟨-373,-449,300⟩,⟨-1024,1024,1024⟩,⟨-727,-513,459⟩⟩⟩
set_option maxRecDepth 100000 in
def fsA_20 : Sf := ⟨⟨(2 : ℤ) ^ 41 * pk2 280 149 [[38715315425065335998,-734240126539632612,-128045025196421349,40797052770670943,26143252030174044,-5757286441186286,-705370254041362,583817347088471,-137255003684784,-63901774568286,10171253294293,1412788583444,-893928257894,485316535107,224067350252,-6200888382,-4599515820,-686338587,-2689239315,-1078672218,-97359723,-4780076,26846484,43155767,2785371,-5879942,1550911,2901698,-1341109,-24620,77526,-34496,-15432,2143,288,-308,134,74,0,0,1],[-3836131144552,-1029297457881,486949613043,87438833688,-55035586818,4478211042,5984260551,-1599404363,-483068955,166463546,-13522716,-21122802,6039269,2463389,-275697,80477,62644,-31722,-15649,-1757,-652,-24,248,90,38,22,-5,-9,1],[-412806,1307278,2355,-235399,38765,20685,-10406,-780,1558,-141,-128,50,5,-8,0,1],[0,0,-1]],(2 : ℤ) ^ 41 * pk2 280 149 [[45882802230494978578,-3561575059336965170,287030268679999945,249488581069572525,-3029726060834709,-15125345292519857,6167751105899310,746958799960972,-930452639911110,-11051608933301,38133344031986,-22758773273451,-2204248963905,3163788514347,300562372381,-15178224576,92366438993,7196373022,-13044025622,-3211453471,-842395416,-504698556,-12003443,80530507,17156358,13760258,8339194,-497339,-2774586,1242828,8836,-204918,-5069,7493,-6541,-574,1002,87,-9,37,5,-5,0,-1],[-11510600074201,1481009386750,1844079011039,-425594669429,-107462786140,76150064107,-3611750235,-10057488536,1755243458,607477647,-342936401,15775210,48050621,-5773605,-2670963,1249948,-126383,-231669,9761,10876,-3005,1437,1198,38,23,-2,-44,-11,11,-1,-1],[2821622,3264124,-2292653,-147499,391420,-67341,-42369,20272,2205,-3048,362,298,-120,-17,17,-2,-2,1],[2,-4,1,1]],(2 : ℤ) ^ 41 * pk2 280 149 [[39894928498595711852,-1721557678834303646,-242588584113396558,129245814978226647,43635362625912843,-14036309088109637,-600500960933626,1380869940668751,-356228372319017,-140670308324782,30319039343075,2709173242738,-2873378508618,1130166020757,543581726607,-39076206354,-13582832801,1925397252,-5822747298,-2641373716,-146826092,34730719,54291738,78180350,6532065,-7452476,3603617,3789829,-2813722,143325,219016,-79973,-30046,7657,404,-1066,268,158,-17,-2,4,-1,-1],[-7543667293587,-1711185951159,1282275984809,122351549140,-138854919257,15878029681,13766254872,-4787042265,-1130629834,535298309,-24245332,-56460720,18201613,6613481,-1519886,-16518,168491,-87926,-39787,1438,482,53,609,214,52,25,-18,-18,3,1,-1],[-766314,3098617,-239879,-590250,129752,54278,-30281,-1570,4665,-507,-431,154,20,-26,1,2,-1],[1,-1,-1]],577292915217676,134027177693171,618317295816999⟩,⟨⟨-385,-449,289⟩,⟨-1024,1024,1024⟩,⟨-735,-495,448⟩⟩⟩
set_option maxRecDepth 100000 in
def fsA_21 : Sf := ⟨⟨(2 : ℤ) ^ 43 * pk2 280 149 [[9240889276795443708,18685714053732577,-57443569568734886,-8066312339374445,9287905986299464,-30760768227099,-760229860811996,50476300311748,43106008064743,-13079267164975,-3793939975944,1541172269851,385299319285,-80179853343,1632655057,12102784802,-2545879993,-2400399202,-249850775,54610988,2261281,4640027,11597289,10945634,-200103,-3036262,-240735,1166555,-201463,-132038,13112,9541,-4021,-1170,528,117,-44,0,7,-1,-1],[-447819785351,-441615088496,-620386960,65725080788,-2087009213,-5876349499,1116836506,642666312,-193064289,-73883402,16662010,3092803,-2539972,104110,462439,43277,-23964,526,-204,-2184,-719,51,66,14,11,10,2,-3,-1],[-346287,129777,199225,-34598,-31284,5970,3471,-1296,-369,218,40,-26,-1,3]],(2 : ℤ) ^ 43 * pk2 280 149 [[10934647068882668279,-486925583631721582,-113458548531556650,46987031770478554,20430810761399409,-5487416239894216,-1236897330071267,708728350097645,6635071485429,-93143626790530,733815947408,7759256238355,-751536813002,-484462212872,247637170038,70739192596,-22416171941,-5888839099,1064320791,-422136095,-386025779,6621623,50862485,20470685,-2002387,-2252321,1613515,1500300,-1135525,-65505,149787,-7542,-23470,1307,2317,-479,-227,96,28,-10,-1,1],[-2177961846226,-700622255082,494669953498,108141598886,-67559267218,-7248688286,9457544854,-219092445,-1334553547,88481061,139396192,-22309011,-11707257,5120299,1378166,-617989,-118212,54064,-5420,-10062,830,1343,72,-41,40,17,-10,-9,1,1],[-437745,1268424,122617,-348501,-8960,58710,-3837,-8664,1565,1201,-307,-135,51,11,-8,-1,1],[1,0,-1]],(2 : ℤ) ^ 43 * pk2 280 149 [[9264927564306423800,-67295581634072938,-120496429373266313,-3617969847261093,19136332923648708,-518468125319856,-1589953645771626,138867313692992,95886298193455,-32005098400423,-9916162162713,3444746926311,1001867712350,-191581877629,-3217851524,36752895564,-2780373213,-6161069493,-895358982,105008189,-27676054,-4004050,28514177,23856316,57480,-5169565,-170523,1976095,-493856,-248063,47663,22095,-9460,-2712,1228,264,-128,-8,18,0,-2],[-1043703414659,-865954538276,86633453872,141734957983,-10657140086,-13982826177,2612940430,1468203357,-485173381,-183215089,49129250,12956801,-6099931,-171003,1134045,91540,-99966,-8040,2880,-3841,-1489,321,234,26,12,17,2,-6,-2],[-751899,413554,417094,-105268,-74233,16977,9258,-3312,-1049,578,125,-76,-9,10,0,-1],[0,1,-1]],1732246052851930,439078816734863,1823881041223663⟩,⟨⟨427,450,257⟩,⟨1024,-1024,1024⟩,⟨803,410,393⟩⟩⟩
set_option maxRecDepth 100000 in
def fsA_22 : Sf := ⟨⟨(2 : ℤ) ^ 45 * pk2 280 149 [[2187534708518576037,43865568433282057,-8130220952658789,-6436272440263522,1127990172242723,429582151868369,-82285324690186,-37937892559354,3108788239373,2919575377029,-68224694062,-165297346387,35547822949,24814583407,-1570830753,-3174165049,-685032306,-41123287,-11216831,7356046,13589039,4814384,972945,1660158,88692,-803647,-227117,275398,29216,-33396,-10809,1773,946,-167,-77,30,15,-1,-1],[11516505103,-85837657653,-40654224326,8942546546,5169590908,-246546853,-406860432,48446215,47271342,-6507053,-7825339,-841859,431590,86489,1698,18805,11116,1027,-1153,-606,-188,-48,-1,7,5,3,1],[-72313,-62880,40737,20701,-3386,-3586,5,387,-1,-49,0,7,1,-1]],(2 : ℤ) ^ 45 * pk2 280 149 [[2499463254183524376,-5344126478004693,-36359654672859911,-4268718250797253,5907177107535870,643708159879349,-505991962221632,-73942834884720,33435547708149,4287301797971,-3844293444731,-598771177879,418927110815,124360970534,-13754403433,-6943092349,1004079300,-77425385,-530102230,-159290792,14580083,15423599,6061906,6172370,750806,-1608270,-239849,636554,-81384,-104630,-1998,12670,487,-1659,-133,194,28,-19,-3,2,1],[-266183272044,-274546216538,1468005106,50909288169,5953990101,-5422911603,-963348755,578226700,105343201,-77889715,-20242896,7059976,2798792,-339381,-165234,71942,24152,-10467,-6026,-542,215,51,32,26,9,3,0,-2,-1],[-263052,76176,173409,5456,-35663,-6305,4733,1217,-571,-174,78,30,-8,-4,0,1],[0,1]],(2 : ℤ) ^ 45 * pk2 280 149 [[2096496692294979367,58211505546604184,-20759836727908779,-10260951321888048,2846135721136989,847548385191385,-185577996301080,-78925343744623,4165697109810,5358119539331,-203222048160,-412216964597,68673212882,72182277433,5610386000,-5661139548,-1682326538,-216476363,-107307484,-35557055,12969354,10624797,4402406,4250893,413743,-1463891,-403327,506327,27822,-67307,-17872,4342,1963,-379,-200,52,34,-1,-4,-1],[-48958736809,-191791029926,-61304615777,23639895833,10276837689,-930396781,-983521561,67509731,100442048,-11322837,-16670297,-1547995,1362481,334758,-13926,16021,17165,832,-3011,-1341,-261,-12,22,17,9,4,2,-1,-1],[-184868,-91467,96582,40006,-9719,-8224,103,979,36,-118,-6,18,3,-2]],5018983228214966,1480071716976918,5968001978667329⟩,⟨⟨-492,-453,226⟩,⟨-1024,1024,1024⟩,⟨-928,-296,325⟩⟩⟩
set_option maxRecDepth 100000 in
def fsA_23 : Sf := ⟨⟨(2 : ℤ) ^ 47 * pk2 280 149 [[519186988748290835,15697146170072322,618620202781141,-1710524001253299,-135154967062642,51899605285691,11521348706910,-1077942624107,-626142852278,159130201069,136123790844,26543862659,-5172886981,-4676512869,-1654579475,-441639958,-74828700,20687007,27252106,14509212,4702161,290430,-465279,-13285,-23591,-139644,-52220,43507,15378,-1945,-3020,-673,86,75,15,1],[25489624142,-4875345516,-12999999255,-1798014420,728054601,370415225,49053052,-8230048,-2561732,20910,-433262,-424123,-149930,-10220,15579,9732,3537,815,-13,-142,-91,-35,-7,1,2,1],[247,-25099,-3378,4019,2064,96,-238,-81,-1,5,1]],(2 : ℤ) ^ 47 * pk2 280 149 [[552925320045019036,18013119201580106,-4033018885199520,-3089345679241399,415712836063572,258750478988126,4871871958790,-17636626338071,-4722403745939,204211636519,357562541777,49218043297,-4424865771,3444243951,2875299854,277251696,-383208238,-220659157,-59623037,-3603538,5017397,2303834,1070303,1297964,267316,-395925,-145528,126695,20298,-13951,-7497,-390,661,168,-21,-13,2,2,0,-1],[-9108048708,-48284851390,-20984570055,3069901690,3447982113,633629669,-184012545,-91149390,-3610929,4180654,-593986,-918848,-119286,115058,65238,15158,404,-1290,-846,-399,-132,-16,13,10,4,1,1],[-49876,-37666,16555,15790,2508,-2032,-1010,-37,99,26,-3,-1,1]],(2 : ℤ) ^ 47 * pk2 280 149 [[466671218362419359,26138524528532065,-646472683602476,-3155418054281480,-27011087795957,126935603931928,15483877813254,-3161418102036,-2016381118247,-96515514680,212974719969,64006990972,316019974,-4143315126,-1575814945,-534798804,-189818836,-41624386,9914369,14918573,7373438,1272807,-130192,452990,52905,-308617,-108707,96440,22566,-6249,-5543,-1144,187,149,29,0,0,1],[29083942014,-22461644197,-23231418657,-1614283363,1787463454,719250848,66753923,-31421051,-10781222,-1091047,-684176,-625273,-203488,12393,39475,19320,5405,580,-403,-351,-166,-50,-4,5,4,2,1],[-17711,-46226,-1358,9126,3922,-40,-558,-179,0,14,3]],15393038188631411,5232612263864656,20344057481282686⟩,⟨⟨540,462,204⟩,⟨949,-1024,1024⟩,⟨1024,175,266⟩⟩⟩
set_option maxRecDepth 100000 in
def fsA_24 : Sf := ⟨⟨(2 : ℤ) ^ 49 * pk2 280 149 [[125844472942549732,4026529283923525,617401869358768,-303757844984185,-77698816122843,-9777364573919,902893105815,1066499943789,466461637374,144846750877,26807582795,-1506953573,-4506439949,-2567857672,-908784259,-182252959,19255744,37986980,20299492,6822467,1182916,-308420,-372972,-167169,-43783,-10488,-1628,4395,3417,582,-297,-170,-39,0,4,2],[10599893202,3213637529,-2480742162,-853056680,-133026474,20818151,28306297,10922533,2448793,166772,-224599,-164782,-68976,-18905,-1369,2113,1548,646,165,2,-25,-16,-6,-1],[5884,-4448,-2458,-447,176,175,56,5,-4,-3,-1]],(2 : ℤ) ^ 49 * pk2 280 149 [[119476742688754130,7198727505382646,328800313604052,-741357261504917,-67933020081311,9278315109566,3904489642611,1397247619580,196365987632,-5822443742,4658956169,3259428417,-510037247,-1050949690,-594542925,-202663251,-32385702,10383451,11287152,5730222,1836512,23474,-216968,61482,10397,-82637,-32552,27106,7321,-840,-1441,-514,-62,27,19,6,1],[7718380355,-4004673849,-5648049424,-1191331033,141296269,207112390,70972536,11539368,-1796232,-2185027,-975287,-302744,-56765,8834,14761,8135,2862,527,-121,-161,-83,-27,-4,2,2,1],[-2709,-11416,-3283,863,1225,417,17,-50,-28,-7,0,1]],(2 : ℤ) ^ 49 * pk2 280 149 [[103986225854202678,8325884307997726,765549228457074,-715868774785323,-94420166384581,-8384292188856,69370929904,1893881801921,749282171819,189483950932,40744250584,-792911944,-6494805071,-3714375039,-1372511082,-309378892,12132176,52222712,30104827,10926585,2226976,-404112,-553292,-166657,-56588,-55096,-12795,20232,5815,-85,-804,-364,-75,5,11,5,1],[16402945930,1758940509,-5378495828,-1363606133,-111398843,83291446,58053771,19250316,3210593,-459275,-666640,-342654,-115656,-21640,3936,5863,3099,1040,170,-57,-63,-31,-9,-1,1,1],[5750,-10271,-4097,-359,547,345,93,0,-13,-7,-2]],72339865173282716,24963666471311921,99068710509806108⟩,⟨⟨-534,-485,191⟩,⟨-778,1024,1024⟩,⟨-1024,-48,219⟩⟩⟩
set_option maxRecDepth 100000 in
def fsA_25 : Sf := ⟨⟨(2 : ℤ) ^ 52 * pk2 280 149 [[16106845292585054,390028911892892,84174039633357,-22178510930203,-9332644551958,-1935028818289,-77875498813,108343745499,69761778559,25983013198,5174456276,-255874534,-791274039,-427785384,-141106089,-23575276,5704251,6745151,3224488,949045,105557,-61272,-57483,-37800,-9860,4082,2241,-1125,114,168,48,7,-1,-2,-1],[1881623037,885973254,-213623419,-76920243,-28112039,-11120247,31741,1103076,574849,228736,50515,-4640,-9840,-5472,-1927,-347,83,107,55,18,2,-1,-1],[1506,-210,-196,-102,-50,-4,4,4,2]],(2 : ℤ) ^ 52 * pk2 280 149 [[13036055649935895,1162313689936408,157732093023533,-85066835837266,-17852663752089,-3435061617069,-400114650519,246592518990,162328621990,56915652445,12679100743,76425376,-1629691306,-948693644,-334275812,-66839687,7128291,13783460,7278024,2423010,399594,-138635,-138061,-44818,-13858,-9443,-1067,4096,978,-59,-129,-54,-14,-1,1,1],[2100648603,492141292,-563072571,-248227888,-54518649,4544587,7359036,3791063,1266139,184132,-69444,-68166,-31673,-9203,-843,893,690,294,76,2,-11,-7,-3,-1],[1204,-794,-735,-275,14,41,22,8,1,-1,-1]],(2 : ℤ) ^ 52 * pk2 280 149 [[12360990688193278,1206822977377500,149215045480405,-89880460912010,-14327941026785,-2833195578020,-502307300767,258026886589,156725496186,50484859927,11178526330,-252503946,-1658618242,-896445283,-299746558,-53729563,10397066,13836983,6802061,2096774,272353,-142312,-125369,-57334,-18040,-1519,2598,1469,251,33,19,-4,-5,-2,-1],[3539890465,1196809196,-630194081,-184520838,-44526874,-10441111,2247159,2634008,1179190,340736,38003,-28550,-23421,-10140,-2725,-133,345,239,96,23,-1,-4,-2,-1],[2434,-799,-539,-204,-48,2,10,7,3]],388659422558813719,137551790121460429,567290521832516879⟩,⟨⟨512,540,186⟩,⟨655,-1024,1024⟩,⟨1024,-61,189⟩⟩⟩
set_option maxRecDepth 100000 in
def fsA_26 : Sf := ⟨⟨(2 : ℤ) ^ 54 * pk2 280 149 [[4312999719694557,41598676502320,9865681326958,-2365139279540,-1172113748440,-208759024315,12169091782,15358209723,7205336487,2493364184,409274777,-76178748,-91483258,-43242635,-12868282,-1565846,867846,741650,319224,75810,1482,-346,-3345,-9936,-2602,3130,1067,-1126,-100,95,45,10,1,-1,-1],[622249766,292168375,-61650430,684773,-2228835,-5387362,-919253,19249,83250,72171,30177,6599,-245,-1196,-728,-266,-52,9,14,8,2],[526,-52,8,6,-18,-8,-2,1,1]],(2 : ℤ) ^ 54 * pk2 280 149 [[3047027375104861,361517615068091,56201184336020,-25697295875027,-6620896350063,-1152372786031,-32363682932,95531838991,51910360350,17335423064,3312668064,-268216297,-579307350,-299489434,-96500288,-15614885,4213328,4730184,2238559,668564,75474,-56152,-42903,-15236,-5328,-2006,672,1152,81,-85,-16,5,2,0,-1],[862541352,372060646,-126190943,-85821367,-23059806,-444473,1133426,766892,399519,124821,16257,-8855,-8167,-3771,-1091,-93,116,89,38,10,0,-2,-1,-1],[812,55,-225,-134,-13,3,2,2,1]],(2 : ℤ) ^ 54 * pk2 280 149 [[3271879116365128,322213051139907,27650164834658,-27817582742241,-2350523967778,-78761268709,-64591268465,58611161147,30265325877,7755110675,1323190478,-232212139,-331752791,-156744006,-46376347,-6031849,2937063,2632184,1159548,310294,18748,-25169,-18654,-15315,-5736,2199,1945,-549,-298,30,74,21,1,-2,-1],[1373133168,511703574,-211715204,-36374129,-3655772,-5157613,-1306164,166494,277359,130845,41729,6086,-2985,-2811,-1289,-371,-29,41,31,13,3],[1125,-164,-123,-21,-10,-13,-4,1,1]],1369845664769636635,514844079089943328,2137685552616730881⟩,⟨⟨469,606,190⟩,⟨625,-1024,1024⟩,⟨1024,-93,185⟩⟩⟩
set_option maxRecDepth 100000 in
def fsA_27 : Sf := ⟨⟨pk2 280 149 [[81129638414595333417692985067341,-364036401811998568,-2033925560169253178,725139766699522236,585974530416049839,806606959314183033,-466882048617816388,-230597907043057780,-172191488325285229,331026479917411264,-226560354057646520,-3309281818529103263,-1390885444139302298,18043927043179513522,7787443305054129746,-59213659615753102203,-21428968751711751729,132564357522668724699,43274572822097604660,-215654905272178014926,-64478326982023511332,245430915582841954205,70760020259698013670,-194788101739720893813,-54023726905321996588,101280430315761895373,28820639715758471497,-31651687959352551630,-9481916390159610775,4029100064636329012,1632535151054030316,163626644281084208,-42117569397183747,-35317735197420816,-18524219107504245,809053643664269,165699648666861,46232015323823,21104823885020,4551135961937,-465901103444,-911289097268,-490490203191,-164643143449,-29716872960,5997901919,9152827482,4813839422,815564276,-359825490,36496169,181104546,-57471477,-105026042,-9931203,26785008,5356234,-2669468,-1057481,27825,91131],[-518784708803589194,228910912151293686,-498804857086836690,-373438510167908227,182753188035587060,42737579782972264,54881712073720931,-126751393777560328,-243188203332384470,607207685782020335,-106740291215477888,237605780684077146,409590668644837171,-293425024446158082,-171827906676758206,-336207807367915587,-607886979220727873,430291444118090562,-599615278693756029,417954646091493973,262812974477475301,60719748181841154,4278311592039555,-927617036658335,-2128787309523228,-819579205942985,-216717084444376,34321086342600,51118724401093,15867733940872,3319201351768,-95679503215,-719567026979,-370086648539,-103621329277,-11267617796,8765870872,8093799303,3124815727,617929463,-75348816,-140561647,-76530495,-30702735,-3832060,5777745,2969849,78323,-230412,-47641,7107,2387,967,-296,-208,-145,-81,-43,-33,-41,-41],[11237851295030545613,441940274585836783,2178488503933172263,-180962972654588422,-1293311434940455074,-442466394092534277,-101755328485459223,11987344324691038,41276961700302223,14848396105763139,5251206578294441,1017365924453092,-320645830758813,-429901043079886,-229422584746094,-75811527213573,-9008716319096,7663136677623,7078835475607,3242112566360,658683319540,-136088943196,-171101538288,-80713752833,-23969558668,-2223810149,1734110696,1491076480,655893464,162750771,43808,-22412961,-12807555,-4564576,-836413,103309,210717,83495,20339,5797,2470,445,155,10,-40,-57,-50,-48,-42,-42,-42,-48,-48,-47,-47,-47,-47,-42,-40,-40,-46],[-2836252986535,232746110001,-3276921733928,-4881325196170,-938167101343,409825748404,241741290857,169347268943,70193967171,10108930327,-5719298811,-7448258296,-3765843786,-1112766206,-71562917,177874090,139833838,62533776,15932664,-515083,-3647649,-2219560,-705399,-131477,13493,30925,16621,6206,1692,155,-166,-147,-95,-64,-48,-48,-44,-42,-42,-42,-46,-48,-47,-46,-46,-46,-46,-45,-43,-42,-47,-46,-45,-45,-48,-47,-45,-44,-42,-47,-47]],pk2 280 149 [[54237185390936168031195375658381,7287182497171733553974036787683,1099253171805271093835491146350,-560741720449617680200394427102,-142363699151357122463297078355,-16193195586249544047614159441,2933243158056889559123579588,2142275800930167408514127263,785931215490988461029634300,239905063299383608928919180,41834206944772337571609024,-7128610462554129721588992,-9805275145359029416231443,-4760805462188172540912904,-1457810708345522894861747,-205155160168623366152334,81998912715740970527698,78432185431236401769453,35558495654148121192679,10157550259751320717062,905029297564832296982,-969560565064208672217,-664752651407393886028,-250739275534317716345,-109031324799547391832,-34448971530938511235,26437166943163343356,22753504869276838180,-1453088899800288553,-4339948713382338996,-73571086727664472,663129654590412780,167072592778448434,-38364174205084841,-27634529781667581,-3918614892847193,892711362222846,464344198421906,68763133698211,5206831531828,345496812339,-994856240881,-947500870284,-436872844649,-116525373875,-7342413853,12343337433,9013891825,3503561985,445120911,-223956302,-6802430,52158048,-41995953,-57579823,-8274258,12988302,6489086,-447266,-1175350,-285008],[20696033027504418345729124,7193924638085061745851057,-4486436054732205785940189,-1834991841782261851106882,-305071973424283044624784,39109853597331417521221,44828611175264597517512,19816713123288268386283,6958702381837224627069,1472828902068478067550,-166735851267034992535,-344067251729895698037,-191114191576558487400,-65960463127155874242,-11461419125701973315,3286607742275342262,3924473278780688596,1814973256840703902,740459219788995752,-48969817527857288,-19178394444745173,37330773384569680,18157111983113500,-2549526814480145,-2706363692982013,-1214893153146637,-279624256857793,-25323227286018,26030344480626,21041317964157,9778527763096,1652898216953,-958378308580,-823560174549,-291226203764,-38697628309,21472251856,16566742043,7180800378,1932046506,6026521,-304659704,-189761884,-74199465,-17450139,3472499,6184512,2851561,385839,-240654,-136974,-26055,5490,3785,912,97,-16,-35,-25,-9,-4],[9161454385336736033,-10074598595170777261,-7771074820449066499,-1660592261133775879,309151834428920299,104876358755954561,46790739960105232,34695994211094507,14076334528638476,2420964825719909,-388487091211176,-885081707117309,-570637270652076,-250799001503284,-70330642570957,287511229593,14470142902353,10809249994871,4513216930319,1303518721152,296032365172,-174678500766,-262270201533,-167296389761,-55658214268,-2817565060,5439339196,3915397761,1664675775,416315700,-10885311,-77020288,-46020112,-15846072,-2554045,803556,900954,426411,117643,8641,-7757,-4755,-314,616,407,132,8,-17,-15,-8,-6,-3,-1,-1,-2,0,2,-3,-4,-4,-4],[-8517495287917,-10754540991653,-1978823087412,618391772533,-330266399963,47130000944,450803921767,323775101378,134086246620,24980053331,-10477348864,-11845313517,-6632381395,-2109216677,-27748973,411512629,289698118,118845869,23313291,-6976810,-9524523,-5514801,-1986695,-272402,169709,152584,60462,9903,-2326,-3010,-1515,-400,-5,53,25,7,-2,-3,-3,-2,-4,-2,-1,-1,-2,-1,0,-3,-4,-4,-4,-4,-4,-4,-2,-1,-1,-2,-3,-1,-2]],pk2 280 149 [[62418097125650084509221093445221,5761324090284782399545841949617,222474421244626596096170668734,-571107300773070835780212399034,-5903422078544476115266772047,12435646516923125303836619110,-1073942101012689326936891470,331898430303382604021660001,302030392192900003233211190,73878773172106961806795271,10191262827227485607284945,-2827340859776005100234079,-3313539348705471867752687,-1547527852543190702222373,-446573100053029089908683,-52783984500807110480404,31059579980511362413348,26681817895137352178156,11649390877238702921241,2918562533673362089210,95844362597943548165,-82626143911630166881,-105229965288398061095,-291963593078958824262,-128783033584955758848,96019107469151246796,60289718321091061091,-23786331425180319807,-18003289265855330328,1470545611910602921,3157794901120186803,776374513264373451,-98702912945210821,-99061009448150141,-24195141984894440,2721923049203216,680715150785140,53180798813969,17535182023455,12211190838675,966039049180,-1721266466614,-1012601553956,-347755249192,-71633609322,6774549607,16780728368,9906107510,2258889517,-649643452,-126140209,356329530,-5630286,-195633620,-58522083,42282011,20456010,-2141184,-3420079,-530410,247615],[16362503517511491196603169,2014789658988322863223195,-4804321250585395666050917,-289971255816024512798177,172532169581649285358574,-10208346229067921158206,5790976626306624708431,7159591703463776540255,2204007141079160043913,378075961181370610668,-74623685559724436145,-116638771613148903124,-61841571109948781419,-20620443691727026603,-3326849952017206751,892707595544353672,605632056917604988,992703786626733334,-368743118740909618,365195914266770022,345618072484199276,133997453210538388,16383928439548268,-3953302580531820,-3829555147422649,-1362462477668615,-400983680429859,17992336079677,80120370998713,35903592810501,8497347755788,-955729513560,-1653078744197,-741907707308,-193353805953,-10983937401,22299794416,17521054796,6859253213,1317470030,-257782384,-353757692,-180605562,-67934182,-10429125,10921940,7684590,1270329,-477922,-249959,-17623,11494,3915,-501,-363,-186,-111,-64,-39,-42,-45],[15114566704361233840,-10673123014821764229,845058836648002458,973732605661586101,-1485625417243188201,-763269911500871207,-138656393962929009,25651846634988325,49909784177592682,20246794949508746,7425144917498427,1110864451667493,-616359137852442,-649668514073374,-331935775843399,-102984776102145,-7749972851656,14117010381960,10786529779709,4903182599181,1231176789953,-275949811911,-377447774501,-165365265377,-40106242018,-158426669,5228298033,3393209119,1318356158,266274661,-49667320,-67557876,-31591420,-9204500,-865248,774742,649798,243155,46101,241,-1355,-417,152,118,32,-40,-60,-54,-48,-45,-50,-53,-52,-52,-52,-50,-49,-48,-46,-45,-52],[-11261600226611,-590677542079,333351324665,-6642163660387,-2938042369008,492886115400,735439767485,358033221026,121351045009,18735317524,-15609398733,-17380881709,-8298164143,-2272533030,21077342,474029271,329339453,137675529,30084909,-4494327,-9623463,-5625178,-1708022,-151697,143573,108521,45306,12764,1293,-1102,-877,-392,-142,-60,-48,-45,-46,-47,-46,-45,-50,-51,-52,-52,-52,-50,-50,-51,-49,-49,-52,-52,-52,-52,-52,-51,-49,-48,-46,-49,-51]],2517903092597486732,1005732221987246320,3986219939622078472⟩,⟨⟨443,635,195⟩,⟨633,-1024,1024⟩,⟨1024,-83,191⟩⟩⟩
set_option maxRecDepth 100000 in
def stA_27 : St := fsA_27.out
set_option maxRecDepth 100000 in
def dtA_0 : List SF := [
⟨pk2 280 149 [[1216744208263,-44896891230,-13813475505,-540445416,-682411530,-19791652,103212501,37647255,12295409,2461883,-466091,-592241,-286373,-91504,-13525,5370,5316,2491,741,77,-66,-51,-22,-8,-1,2,1]],⟨⟨-410,-714,193⟩,⟨-596,1024,1024⟩,⟨-1024,126,178⟩⟩,1083,709,1554,28⟩,
⟨pk2 280 149 [[1120856553716,-41358713224,-12724880418,-497854671,-628632896,-18231936,95078659,34680397,11326447,2267870,-429360,-545568,-263805,-84292,-12459,4947,4897,2295,683,71,-61,-47,-20,-7,-1,1,1]],⟨⟨-392,-733,196⟩,⟨-605,1024,1024⟩,⟨-1024,112,183⟩⟩,2565,1697,3703,21⟩,
⟨pk2 280 149 [[1037202425332,-38271942580,-11775170327,-460697732,-581715441,-16871212,87982548,32092057,10481108,2098610,-397315,-504850,-244116,-78001,-11529,4578,4531,2123,632,66,-56,-43,-19,-7,-1,1,1]],⟨⟨-376,-748,200⟩,⟨-617,1024,1024⟩,⟨-1024,94,188⟩⟩,4451,2978,6525,19⟩,
⟨pk2 280 149 [[964301453778,-35581954850,-10947538867,-428317059,-540828899,-15685399,81798593,29836429,9744431,1951107,-369389,-469366,-226958,-72519,-10719,4256,4213,1974,587,61,-52,-40,-17,-6,-1,1,1]],⟨⟨-361,-760,204⟩,⟨-630,1024,1024⟩,⟨-1024,73,195⟩⟩,7042,4700,10458,18⟩]
set_option maxRecDepth 100000 in
def dtA_1 : List SF := [
⟨pk2 280 149 [[883048616114,-32583789920,-10025090192,-392226709,-495258209,-14363735,74906176,27322387,8923357,1786705,-338264,-429817,-207835,-66408,-9815,3897,3858,1808,538,56,-48,-37,-16,-6,-1,1,1]],⟨⟨-347,-768,209⟩,⟨-645,1024,1024⟩,⟨-1024,50,203⟩⟩,10418,7015,15619,17⟩,
⟨pk2 280 149 [[802620379515,-29616052111,-9112003063,-356502626,-450149997,-13055483,68083707,24833859,8110616,1623971,-307455,-390669,-188905,-60360,-8921,3542,3506,1643,489,51,-43,-33,-14,-5,-1,1,1]],⟨⟨-336,-770,214⟩,⟨-661,1024,1024⟩,⟨-1024,26,212⟩⟩,14817,9976,22115,17⟩,
⟨pk2 280 149 [[736179238394,-27164426974,-8357708883,-326991238,-412886453,-11974746,62447719,22778105,7439217,1489539,-282004,-358330,-173267,-55363,-8183,3249,3216,1507,448,47,-40,-31,-13,-5,-1,1,1]],⟨⟨327,765,219⟩,⟨678,-1024,1024⟩,⟨1024,-1,221⟩⟩,20806,14000,30825,16⟩,
⟨pk2 280 149 [[680762457606,-25119591944,-7728572258,-302376578,-381805927,-11073333,57746892,21063456,6879221,1377412,-260775,-331356,-160224,-51196,-7567,3005,2974,1394,415,43,-37,-28,-12,-4,-1,1,1]],⟨⟨321,755,226⟩,⟨696,-1024,1024⟩,⟨1024,24,233⟩⟩,28731,19243,42121,16⟩]
set_option maxRecDepth 100000 in
def dtA_2 : List SF := [
⟨pk2 280 149 [[633936727775,-23391759846,-7196968271,-281577834,-355543696,-10311662,53774815,19614622,6406039,1282668,-242838,-308564,-149204,-47674,-7046,2798,2769,1298,386,40,-34,-26,-11,-4,-1,1,1]],⟨⟨-318,-739,233⟩,⟨-716,1024,1024⟩,⟨-1024,-50,245⟩⟩,39684,26432,57727,16⟩,
⟨pk2 280 149 [[592550168378,-21864628800,-6727114196,-263195025,-332332025,-9638465,50264127,18334081,5987821,1198929,-226985,-288419,-139463,-44562,-6586,2615,2589,1213,361,38,-32,-25,-11,-4,-1,1]],⟨⟨317,717,241⟩,⟨738,-1024,1024⟩,⟨1024,77,259⟩⟩,54841,36312,79288,15⟩,
⟨pk2 280 149 [[552458792583,-20385288996,-6271964105,-245387502,-309846759,-8986336,46863304,17093615,5582691,1117810,-211627,-268905,-130027,-41547,-6141,2438,2414,1131,336,35,-30,-23,-10,-4,-1,1]],⟨⟨-319,-690,251⟩,⟨-762,1024,1024⟩,⟨-1024,-106,275⟩⟩,81375,49373,108036,15⟩,
⟨pk2 280 149 [[498704122268,-18401784517,-5661697118,-221511107,-279698429,-8111958,42303468,15430393,5039491,1009046,-191036,-242740,-117375,-37504,-5543,2201,2179,1021,304,32,-27,-21,-9,-3,-1,1]],⟨⟨-323,-658,262⟩,⟨-788,1024,1024⟩,⟨-1024,-136,293⟩⟩,111058,67314,147853,14⟩]
set_option maxRecDepth 100000 in
def dtA_3 : List SF := [
⟨pk2 280 149 [[456720165868,-16852609998,-5185060904,-202862951,-256151708,-7429044,38742104,14131368,4615235,924099,-174953,-222305,-107494,-34347,-5077,2016,1995,935,278,29,-25,-19,-8,-3,0,1]],⟨⟨328,625,274⟩,⟨817,-1024,1024⟩,⟨1024,167,312⟩⟩,150228,90890,200427,13⟩,
⟨pk2 280 149 [[425574772607,-15703369818,-4831472924,-189028995,-238683800,-6922431,36100140,13167699,4300506,861081,-163022,-207145,-100163,-32005,-4730,1878,1859,871,259,27,-23,-18,-8,-3,0,1]],⟨⟨-334,-591,289⟩,⟨-851,1024,1024⟩,⟨-1024,-202,334⟩⟩,201481,121631,268327,13⟩,
⟨pk2 280 149 [[403620256937,-14893265693,-4582227304,-179277383,-226370601,-6565317,34237809,12488405,4078652,816660,-154612,-196459,-94996,-30354,-4486,1781,1763,826,246,26,-22,-17,-7,-3,0,1]],⟨⟨-340,-556,305⟩,⟨-889,1024,1024⟩,⟨-1024,-242,357⟩⟩,279800,164237,362289,13⟩,
⟨pk2 280 149 [[374386778640,-13814573650,-4250344946,-166292650,-209974991,-6089803,31758027,11583893,3783243,757511,-143414,-182230,-88116,-28155,-4161,1652,1636,766,228,24,-20,-16,-7,-2]],⟨⟨-345,-521,325⟩,⟨-934,1024,1024⟩,⟨-1024,-286,383⟩⟩,379855,225733,490397,14⟩]
set_option maxRecDepth 100000 in
def dtA_4 : List SF := [
⟨pk2 280 149 [[339098197683,-12512453147,-3849720110,-150618401,-190183375,-5515797,28764610,10492030,3426645,686110,-129896,-165053,-79810,-25501,-3769,1497,1481,694,207,22,-18,-14,-6,-2]],⟨⟨349,490,347⟩,⟨986,-1024,1024⟩,⟨1024,334,410⟩⟩,524719,317452,673845,14⟩,
⟨pk2 280 149 [[317428548042,-11712860351,-3603708523,-140993319,-178029942,-5163316,26926444,9821550,3207670,642265,-121595,-154506,-74710,-23872,-3528,1401,1387,650,193,20,-17,-13,-6,-2]],⟨⟨-345,-462,372⟩,⟨-1024,1024,1024⟩,⟨-1004,-386,439⟩⟩,735806,448181,918431,15⟩,
⟨pk2 280 149 [[304378127787,-11231310248,-3455549477,-135196669,-170710608,-4951037,25819418,9417757,3075793,615859,-116596,-148154,-71639,-22890,-3383,1343,1330,623,185,19,-16,-13,-5,-2]],⟨⟨325,438,401⟩,⟨1024,-1024,1024⟩,⟨942,443,468⟩⟩,1091252,652029,1253761,16⟩,
⟨pk2 280 149 [[276565064368,-10205030382,-3139792831,-122842846,-155111639,-4498628,23460126,8557193,2794737,559584,-105942,-134616,-65092,-20799,-3074,1221,1208,566,168,18,-15,-12,-5,-2]],⟨⟨-304,-418,431⟩,⟨-1024,1024,1024⟩,⟨-881,-505,496⟩⟩,1657707,980953,1720099,16⟩]
set_option maxRecDepth 100000 in
def dtA_5 : List SF := [
⟨pk2 280 149 [[259143820341,-9562200367,-2942012619,-115104793,-145340927,-4215253,21982337,8018163,2618693,524335,-99269,-126136,-60992,-19489,-2880,1144,1132,531,158,16,-14,-11,-5,-2]],⟨⟨283,404,461⟩,⟨1024,-1024,1024⟩,⟨822,569,522⟩⟩,2520157,1464688,2335867,16⟩,
⟨pk2 280 149 [[248359495302,-9164267371,-2819580140,-110314682,-139292533,-4039834,21067538,7684486,2509715,502515,-95138,-120887,-58454,-18678,-2761,1096,1085,508,151,16,-13,-10,-4,-2]],⟨⟨262,395,491⟩,⟨1024,-1024,1024⟩,⟨764,637,547⟩⟩,3806017,2144714,3135873,17⟩,
⟨pk2 280 149 [[228777523270,-8441708215,-2597269576,-101616891,-128309976,-3721312,19406462,7078600,2311836,462894,-87636,-111356,-53845,-17205,-2543,1010,999,468,139,15,-12,-10,-4,-2]],⟨⟨-242,-391,519⟩,⟨-1024,1024,1024⟩,⟨-708,-710,569⟩⟩,5792434,3056951,4257513,17⟩,
⟨pk2 280 149 [[217666552853,-8031722265,-2471128751,-96681694,-122078383,-3540580,18463954,6734816,2199558,440413,-83380,-105948,-51230,-16369,-2419,961,951,446,133,14,-12,-9,-4,-1]],⟨⟨224,392,545⟩,⟨1024,-1024,1024⟩,⟨655,786,589⟩⟩,8692975,4300266,5750864,17⟩]
set_option maxRecDepth 100000 in
def dtA_6 : List SF := [
⟨pk2 280 149 [[206659523541,-7625571658,-2346167951,-91792664,-115905086,-3361539,17530263,6394248,2088330,418142,-79164,-100590,-48639,-15542,-2297,912,903,423,126,13,-11,-9,-4,-1]],⟨⟨207,397,568⟩,⟨1024,-1024,1024⟩,⟨604,869,607⟩⟩,12922037,5904096,7793723,17⟩,
⟨pk2 280 149 [[195193205687,-7202473671,-2215992932,-86699631,-109474196,-3175027,16557612,6039469,1972461,394942,-74771,-95009,-45941,-14679,-2170,861,853,400,119,12,-11,-8,-4,-1]],⟨⟨193,406,588⟩,⟨1024,-1024,1024⟩,⟨557,956,624⟩⟩,18911917,7911256,10567613,17⟩,
⟨pk2 280 149 [[188534745255,-6956781790,-2140400643,-83742120,-105739796,-3066720,15992797,5833449,1905176,381469,-72221,-91768,-44374,-14178,-2096,832,824,386,115,12,-10,-8,-3,-1]],⟨⟨180,408,606⟩,⟨1024,-1001,1024⟩,⟨513,1024,641⟩⟩,27309891,10759355,14294946,17⟩,
⟨pk2 280 149 [[178030386746,-6569179335,-2021146573,-79076363,-99848422,-2895856,15101746,5508434,1799028,360215,-68197,-86655,-41901,-13389,-1979,786,778,364,108,11,-10,-7,-3,-1]],⟨⟨-169,-386,622⟩,⟨-1024,918,1024⟩,⟨-474,-1024,657⟩⟩,38958424,15486743,19302785,16⟩]
set_option maxRecDepth 100000 in
def dtA_7 : List SF := [
⟨pk2 280 149 [[172948225551,-6381651639,-1963449722,-76819002,-96998089,-2813189,14670642,5351187,1747671,349933,-66250,-84181,-40705,-13006,-1922,763,756,354,105,11,-9,-7,-3,-1]],⟨⟨-160,-368,636⟩,⟨-1024,846,1024⟩,⟨-439,-1024,674⟩⟩,54236521,21816631,25805847,16⟩,
⟨pk2 280 149 [[165619313145,-6111220614,-1880245913,-73563694,-92887665,-2693976,14048954,5124423,1673612,335104,-63443,-80614,-38980,-12455,-1841,731,724,339,101,11,-9,-7,-3,-1]],⟨⟨152,354,648⟩,⟨1024,-785,1024⟩,⟨409,1024,691⟩⟩,74251435,31181719,34177850,15⟩,
⟨pk2 280 149 [[162144008361,-5982984638,-1840791411,-72020056,-90938539,-2637447,13754155,5016894,1638493,328072,-62112,-78922,-38162,-12194,-1802,716,708,332,99,10,-9,-7,-3,-1]],⟨⟨146,341,660⟩,⟨1024,-734,1024⟩,⟨383,1024,708⟩⟩,99721538,42194348,44655494,15⟩,
⟨pk2 280 149 [[157425058728,-5808859159,-1787218035,-69924024,-88291914,-2560688,13353862,4870885,1590807,318524,-60304,-76625,-37052,-11839,-1750,695,688,322,96,10,-9,-7,-3,-1]],⟨⟨-142,-330,671⟩,⟨-1024,690,1024⟩,⟨-360,-1024,727⟩⟩,133172575,56935062,58644841,15⟩]
set_option maxRecDepth 100000 in
def dtA_8 : List SF := [
⟨pk2 280 149 [[154707370364,-5708578625,-1756364613,-68716899,-86767697,-2516482,13123329,4786797,1563344,313025,-59263,-75303,-36412,-11635,-1720,683,676,317,94,10,-8,-6,-3,-1]],⟨⟨139,320,683⟩,⟨1024,-654,1024⟩,⟨342,1024,747⟩⟩,176976006,76689948,76683022,15⟩,
⟨pk2 280 149 [[152233011022,-5617276738,-1728273662,-67617855,-85379952,-2476233,12913437,4710238,1538341,308019,-58315,-74098,-35830,-11448,-1692,672,665,312,93,10,-8,-6,-3,-1]],⟨⟨136,311,694⟩,⟨1024,-624,1024⟩,⟨326,1024,769⟩⟩,235755383,101835948,99697972,15⟩,
⟨pk2 280 149 [[150819324960,-5565112850,-1712224342,-66989933,-84587085,-2453238,12793519,4666497,1524055,305158,-57773,-73410,-35497,-11342,-1676,666,659,309,92,10,-8,-6,-3,-1]],⟨⟨134,303,707⟩,⟨1024,-599,1024⟩,⟨312,1024,792⟩⟩,309486948,134592801,128988371,16⟩,
⟨pk2 280 149 [[150829230800,-5565478367,-1712336801,-66994333,-84592641,-2453399,12794359,4666804,1524155,305178,-57777,-73415,-35499,-11343,-1677,666,659,309,92,10,-8,-6,-3,-1]],⟨⟨133,295,721⟩,⟨1024,-578,1024⟩,⟨302,1024,818⟩⟩,428781549,179351407,169191213,16⟩]
set_option maxRecDepth 100000 in
def dtA_9 : List SF := [
⟨pk2 280 149 [[150774163694,-5563446435,-1711711634,-66969873,-84561757,-2452504,12789688,4665100,1523599,305067,-57756,-73388,-35486,-11339,-1676,665,659,309,92,10,-8,-6,-3,-1]],⟨⟨133,288,737⟩,⟨1024,-561,1024⟩,⟨293,1024,846⟩⟩,569597000,239431960,222043904,16⟩,
⟨pk2 280 149 [[151382012465,-5585875570,-1718612431,-67239864,-84902669,-2462391,12841250,4683907,1529741,306297,-57989,-73684,-35629,-11384,-1683,668,661,310,92,10,-8,-6,-3,-1]],⟨⟨132,281,755⟩,⟨1024,-548,1024⟩,⟨286,1024,876⟩⟩,751110737,316079377,286972797,17⟩,
⟨pk2 280 149 [[153709899887,-5671772760,-1745040513,-68273849,-86208266,-2500257,13038717,4755935,1553265,311007,-58881,-74817,-36177,-11560,-1709,678,672,315,94,10,-8,-6,-3,-1]],⟨⟨-133,-275,775⟩,⟨-1024,537,1024⟩,⟨-280,-1024,909⟩⟩,1049562157,425359902,378571216,17⟩,
⟨pk2 280 149 [[156031928593,-5757453768,-1771402082,-69305233,-87510577,-2538027,13235687,4827780,1576729,315705,-59770,-75947,-36724,-11734,-1734,689,682,319,95,10,-8,-6,-3,-1]],⟨⟨133,270,797⟩,⟨1024,-529,1024⟩,⟨276,1024,943⟩⟩,1451809549,567252171,491947073,17⟩]
set_option maxRecDepth 100000 in
def dtA_10 : List SF := [
⟨pk2 280 149 [[160643298783,-5927609651,-1823754128,-71353481,-90096866,-2613036,13626855,4970461,1623328,325036,-61537,-78192,-37809,-12081,-1786,709,702,329,98,10,-9,-7,-3,-1]],⟨⟨134,265,820⟩,⟨1024,-524,1024⟩,⟨274,1024,980⟩⟩,2025881389,756874293,642854376,16⟩,
⟨pk2 280 149 [[164252702781,-6060793781,-1864731035,-72956682,-92121201,-2671747,13933029,5082139,1659802,332339,-62919,-79949,-38659,-12352,-1826,725,718,336,100,10,-9,-7,-3,-1]],⟨⟨134,260,846⟩,⟨1024,-521,1024⟩,⟨272,1024,1019⟩⟩,2710537963,986838305,815745338,16⟩,
⟨pk2 280 149 [[171147060122,-6315190071,-1943001419,-76018972,-95987905,-2783891,14517855,5295457,1729470,346288,-65560,-83305,-40281,-12871,-1902,755,748,350,104,11,-9,-7,-3,-1]],⟨⟨-136,-257,844⟩,⟨-1024,520,991⟩,⟨-272,-1024,1024⟩⟩,3601181783,1289727430,1075250384,16⟩,
⟨pk2 280 149 [[175672104663,-6482160607,-1994373426,-78028877,-98525778,-2857496,14901700,5435467,1775197,355444,-67294,-85507,-41346,-13211,-1953,775,767,360,107,11,-10,-7,-3,-1]],⟨⟨-137,-255,839⟩,⟨-1024,522,955⟩,⟨-273,-1024,1024⟩⟩,4713014738,1674125153,1406150228,16⟩]
set_option maxRecDepth 100000 in
def dtA_11 : List SF := [
⟨pk2 280 149 [[184802163273,-6819052490,-2098025319,-82084206,-103646375,-3006006,15676174,5717960,1867458,373917,-70791,-89951,-43495,-13898,-2054,816,807,378,113,12,-10,-8,-3,-1]],⟨⟨-139,-254,833⟩,⟨-1024,526,923⟩,⟨-276,-1024,1024⟩⟩,6285437697,2192988278,1853786255,16⟩,
⟨pk2 280 149 [[190500929477,-7029332420,-2162722374,-84615446,-106842531,-3098702,16159582,5894285,1925045,385448,-72974,-92725,-44836,-14326,-2117,841,832,390,116,12,-10,-8,-3,-1]],⟨⟨142,254,829⟩,⟨1024,-534,895⟩,⟨279,1024,1024⟩⟩,8286030317,2858711144,2445782894,15⟩,
⟨pk2 280 149 [[202742675096,-7481043073,-2301700684,-90052904,-113708319,-3297827,17198010,6273057,2048749,410217,-77663,-98683,-47718,-15247,-2254,895,886,415,123,13,-11,-8,-4,-1]],⟨⟨-144,-255,824⟩,⟨-1024,544,872⟩,⟨-284,-1024,1024⟩⟩,10862046207,3716969048,3167056649,15⟩,
⟨pk2 280 149 [[210436318862,-7764932395,-2389045221,-93470216,-118023303,-3422973,17850637,6511105,2126495,425784,-80611,-102428,-49528,-15826,-2339,929,919,431,128,13,-11,-9,-4,-1]],⟨⟨148,259,819⟩,⟨1024,-557,855⟩,⟨290,1024,1024⟩⟩,14267896618,4834905066,4194786663,14⟩]
set_option maxRecDepth 100000 in
def dtA_12 : List SF := [
⟨pk2 280 149 [[221780991394,-8183541766,-2517839223,-98509218,-124385968,-3607506,18812969,6862121,2241135,448738,-84956,-107950,-52198,-16679,-2465,979,969,454,135,14,-12,-9,-4,-1]],⟨⟨-152,-263,813⟩,⟨-1024,574,843⟩,⟨-298,-1024,1024⟩⟩,18999985553,6259740519,5488126036,13⟩,
⟨pk2 280 149 [[231979913581,-8559873864,-2633625730,-103039308,-130106038,-3773403,19678111,7177685,2344197,469374,-88863,-112914,-54599,-17446,-2579,1024,1013,475,141,15,-13,-10,-4,-2]],⟨⟨157,269,807⟩,⟨1024,-594,838⟩,⟨307,1024,1024⟩⟩,24455372176,7953515143,7121263077,13⟩,
⟨pk2 280 149 [[240902062610,-8889094050,-2734917264,-107002289,-135110029,-3918531,20434948,7453745,2434357,487426,-92281,-117257,-56699,-18117,-2678,1063,1052,493,147,15,-13,-10,-4,-2]],⟨⟨-163,-277,799⟩,⟨-1024,617,839⟩,⟨-317,-1024,1024⟩⟩,31456262110,10117040596,9371443153,12⟩,
⟨pk2 280 149 [[247528948976,-9133620874,-2810151099,-109945776,-138826721,-4026324,20997085,7658788,2501322,500834,-94819,-120483,-58258,-18615,-2751,1092,1081,507,151,16,-13,-10,-4,-2]],⟨⟨-169,-287,791⟩,⟨-1024,644,847⟩,⟨-328,-1024,1024⟩⟩,39856802119,12708323894,12168899762,11⟩]
set_option maxRecDepth 100000 in
def dtA_13 : List SF := [
⟨pk2 280 149 [[259127502566,-9561598254,-2941827366,-115097545,-145331775,-4214987,21980953,8017658,2618528,524302,-99262,-126128,-60988,-19487,-2880,1144,1132,531,158,16,-14,-11,-5,-2]],⟨⟨-176,-298,782⟩,⟨-1024,675,862⟩,⟨-341,-1024,1024⟩⟩,49236376953,15802779823,15730772731,11⟩,
⟨pk2 280 149 [[268213887477,-9896878613,-3044983440,-119133475,-150427878,-4362787,22751722,8298800,2710347,542687,-102743,-130551,-63127,-20171,-2981,1184,1172,549,163,17,-15,-11,-5,-2]],⟨⟨-184,-310,771⟩,⟨-1024,709,883⟩,⟨-355,-1024,1024⟩⟩,61288429550,19644106840,20579444048,10⟩,
⟨pk2 280 149 [[281235464600,-10377364427,-3192815035,-124917314,-157731035,-4574597,23856301,8701700,2841933,569034,-107731,-136889,-66192,-21150,-3126,1241,1229,576,171,18,-15,-12,-5,-2]],⟨⟨193,325,759⟩,⟨1024,-748,911⟩,⟨370,1024,1024⟩⟩,76109363983,24138127084,27014467011,10⟩,
⟨pk2 280 149 [[297001367134,-10959113661,-3371802456,-131920108,-166573349,-4831046,25193672,9189513,3001250,600934,-113770,-144563,-69902,-22336,-3301,1311,1298,608,181,19,-16,-12,-5,-2]],⟨⟨-203,-342,746⟩,⟨-1024,793,946⟩,⟨-387,-1024,1024⟩⟩,101989782552,29880663694,36003816559,9⟩]
set_option maxRecDepth 100000 in
def dtA_14 : List SF := [
⟨pk2 280 149 [[309982597517,-11438110713,-3519176002,-137686025,-173853878,-5042200,26294828,9591165,3132427,627199,-118743,-150882,-72958,-23312,-3446,1368,1354,635,189,20,-17,-13,-6,-2]],⟨⟨214,362,731⟩,⟨1024,-844,991⟩,⟨406,1024,1024⟩⟩,128409812899,36935974521,48554849194,9⟩,
⟨pk2 280 149 [[333698378110,-12313204110,-3788416942,-148219944,-187154884,-5427963,28306561,10324954,3372079,675184,-127828,-162425,-78539,-25095,-3709,1473,1458,683,203,21,-18,-14,-6,-2]],⟨⟨227,386,700⟩,⟨1024,-904,1024⟩,⟨427,1024,1002⟩⟩,166380117413,45814891453,69167724624,9⟩,
⟨pk2 280 149 [[347565737339,-12824898609,-3945850547,-154379457,-194932398,-5653530,29482885,10754024,3512211,703243,-133140,-169175,-81803,-26138,-3863,1534,1518,712,212,22,-19,-14,-6,-2]],⟨⟨242,415,639⟩,⟨1024,-977,1024⟩,⟨451,1024,939⟩⟩,225804204343,58848989138,108290054865,10⟩,
⟨pk2 280 149 [[369107598719,-13619776120,-4190411377,-163947778,-207014161,-6003932,31310211,11420550,3729895,746829,-141392,-179660,-86873,-27758,-4103,1629,1613,756,225,23,-20,-15,-7,-2]],⟨⟨260,434,573⟩,⟨1024,-1024,1024⟩,⟨479,982,867⟩⟩,336395119131,80179024657,189399600101,12⟩]
set_option maxRecDepth 100000 in
def dtA_15 : List SF := [
⟨pk2 280 149 [[402629126430,-14856693767,-4570975179,-178837150,-225814725,-6549195,34153735,12457739,4068636,814654,-154233,-195977,-94763,-30279,-4475,1777,1759,824,245,26,-22,-17,-7,-3,0,1]],⟨⟨-283,-435,498⟩,⟨-1024,1024,1024⟩,⟨-516,-876,779⟩⟩,595637066408,126661336410,402977987834,18⟩,
⟨pk2 280 149 [[418765149151,-15452100141,-4754164508,-186004342,-234864620,-6811665,35522502,12957003,4231694,847303,-160414,-203831,-98561,-31493,-4655,1848,1829,857,255,27,-23,-17,-8,-3,0,1]],⟨⟨-318,-438,407⟩,⟨-1024,1024,1024⟩,⟨-573,-739,659⟩⟩,1459420589860,269691593975,1230292498141,25⟩,
⟨pk2 280 149 [[446134963658,-16462024476,-5064889030,-198161285,-250214993,-7256865,37844195,13803852,4508270,902681,-170898,-217153,-105002,-33551,-4959,1969,1949,913,272,28,-24,-19,-8,-3,0,1]],⟨⟨356,443,332⟩,⟨1024,-1024,1024⟩,⟨643,608,541⟩⟩,2945063625352,634508828377,3022281218371,26⟩,
⟨pk2 280 149 [[495492758106,-18283287740,-5625239085,-220084705,-277897334,-8059722,42031058,15331030,5007039,1002549,-189805,-241177,-116619,-37263,-5508,2187,2165,1014,302,31,-27,-21,-9,-3,-1,1]],⟨⟨374,445,304⟩,⟨1024,-1024,1024⟩,⟨688,545,487⟩⟩,4850699421978,1030769679671,5477723832132,18⟩]
set_option maxRecDepth 100000 in
def dtA_16 : List SF := [
⟨pk2 280 149 [[519108375647,-19154685200,-5893342892,-230574134,-291142163,-8443855,44034295,16061721,5245679,1050331,-198852,-252672,-122178,-39039,-5770,2291,2268,1063,316,33,-28,-22,-9,-3,-1,1]],⟨⟨-383,-447,292⟩,⟨-1024,1024,1024⟩,⟨-717,-511,460⟩⟩,6734109258661,1387596862209,7977459491492,14⟩,
⟨pk2 280 149 [[548605339400,-20243099646,-6228216552,-243675901,-307685548,-8923655,46536428,16974385,5543751,1110013,-210151,-267030,-129120,-41257,-6098,2421,2397,1123,334,35,-30,-23,-10,-4,-1,1]],⟨⟨-388,-448,287⟩,⟨-1024,1024,1024⟩,⟨-736,-491,446⟩⟩,8437288878572,1900947444988,10431541096712,12⟩,
⟨pk2 280 149 [[589178445510,-21740214914,-6688835640,-261697396,-330440993,-9583620,49978114,18229757,5953749,1192106,-225693,-286778,-138669,-44308,-6549,2600,2574,1206,359,37,-32,-25,-11,-4,-1,1]],⟨⟨391,449,285⟩,⟨1024,-1024,1024⟩,⟨750,479,437⟩⟩,10235821911111,2341974996796,12932889835898,14⟩,
⟨pk2 280 149 [[649872197703,-23979765981,-7377880761,-288655946,-364481111,-10570870,55126570,20107681,6567070,1314910,-248943,-316320,-152954,-48873,-7224,2868,2839,1330,396,41,-35,-27,-12,-4,-1,1,1]],⟨⟨-391,-450,284⟩,⟨-1024,1024,1024⟩,⟨-758,-472,433⟩⟩,12588789756595,3048141055810,16634386988835,15⟩]
set_option maxRecDepth 100000 in
def dtA_17 : List SF := [
⟨pk2 280 149 [[708802092112,-26154232103,-8046901124,-314831038,-397531968,-11529428,60125404,21931030,7162567,1434145,-271516,-345004,-166824,-53304,-7879,3128,3097,1451,432,45,-38,-29,-13,-5,-1,1,1]],⟨⟨390,450,285⟩,⟨1024,-1024,1024⟩,⟨762,471,432⟩⟩,15805361455295,4071013473482,21321198661366,15⟩,
⟨pk2 280 149 [[740118701846,-27309790035,-8402432894,-328741043,-415095903,-12038826,62781891,22899996,7479026,1497509,-283513,-360247,-174195,-55660,-8227,3267,3233,1515,451,47,-40,-31,-13,-5,-1,1,1]],⟨⟨388,451,287⟩,⟨1024,-1024,1024⟩,⟨763,473,433⟩⟩,19891199786020,5350910047348,27163321355902,15⟩,
⟨pk2 280 149 [[790555396351,-29170863851,-8975031505,-351143681,-443383345,-12859233,67060274,24460557,7988698,1599560,-302833,-384797,-186065,-59453,-8787,3489,3454,1618,481,50,-43,-33,-14,-5,-1,1,1]],⟨⟨385,451,289⟩,⟨1024,-1024,1024⟩,⟨759,478,436⟩⟩,25482597767878,6977043940737,34657349706888,16⟩,
⟨pk2 280 149 [[851043605846,-31402830557,-9661743137,-378010935,-477308185,-13843139,72191294,26332121,8599941,1721948,-326004,-414239,-200302,-64002,-9460,3756,3718,1742,518,54,-46,-35,-15,-6,-1,1,1]],⟨⟨382,450,292⟩,⟨1024,-1024,1024⟩,⟨754,485,440⟩⟩,33417295300721,10023909364637,44997902577365,15⟩]
set_option maxRecDepth 100000 in
def dtA_18 : List SF := [
⟨pk2 280 149 [[876685207699,-32348985222,-9952847575,-389400253,-491689288,-14260227,74366389,27125497,8859054,1773830,-335826,-426720,-206337,-65930,-9745,3869,3830,1795,534,56,-47,-36,-16,-6,-1,1,1]],⟨⟨378,450,295⟩,⟨1024,-1024,1024⟩,⟨747,493,446⟩⟩,45905699452194,13114203510091,58404550880051,16⟩,
⟨pk2 280 149 [[865706146847,-31943866630,-9828204296,-384523646,-485531677,-14081641,73435070,26785794,8748109,1751615,-331621,-421376,-203753,-65104,-9623,3821,3782,1772,527,55,-47,-36,-16,-6,-1,1,1]],⟨⟨376,450,298⟩,⟨1024,-1024,1024⟩,⟨739,502,451⟩⟩,63597676192999,17230443933098,77981789786384,17⟩,
⟨pk2 280 149 [[863455797248,-31860830524,-9802656486,-383524100,-484269568,-14045036,73244180,26716166,8725369,1747062,-330759,-420281,-203223,-64935,-9598,3811,3772,1768,526,55,-47,-36,-16,-6,-1,1,1]],⟨⟨-374,-449,299⟩,⟨-1024,1024,1024⟩,⟨-732,-509,456⟩⟩,90467351749800,23244318417133,107325443928595,17⟩,
⟨pk2 280 149 [[863245544794,-31853072376,-9800269529,-383430712,-484151648,-14041616,73226345,26709661,8723244,1746637,-330678,-420178,-203174,-64919,-9595,3810,3771,1767,526,55,-47,-36,-16,-6,-1,1,1]],⟨⟨-373,-449,300⟩,⟨-1024,1024,1024⟩,⟨-727,-513,459⟩⟩,123596550928728,30592703563624,144996853199451,17⟩]
set_option maxRecDepth 100000 in
def dtA_19 : List SF := [
⟨pk2 280 149 [[870966778250,-32137979735,-9887927286,-386860278,-488482105,-14167210,73881313,26948563,8801268,1762259,-333636,-423937,-204991,-65500,-9681,3844,3805,1783,530,55,-47,-36,-16,-6,-1,1,1]],⟨⟨-374,-449,300⟩,⟨-1024,1024,1024⟩,⟨-725,-515,460⟩⟩,168933558620800,40755656937027,195447721397685,17⟩,
⟨pk2 280 149 [[888503914366,-32785086076,-10087023200,-394649808,-498317815,-14452471,75368932,27491180,8978484,1797743,-340354,-432473,-209119,-66819,-9876,3921,3882,1819,541,56,-48,-37,-16,-6,-1,1,1]],⟨⟨376,449,298⟩,⟨1024,-1024,1024⟩,⟨725,513,459⟩⟩,233075539849289,55104480550253,264069336103394,17⟩,
⟨pk2 280 149 [[901183229060,-33252942680,-10230969152,-400281622,-505429015,-14658713,76444477,27883490,9106611,1823397,-345211,-438644,-212103,-67772,-10017,3977,3937,1845,549,57,-49,-37,-16,-6,-1,1,1]],⟨⟨380,448,294⟩,⟨1024,-1024,1024⟩,⟨728,506,455⟩⟩,329634063788473,76102022002948,358812654715179,17⟩,
⟨pk2 280 149 [[927038501946,-34206981636,-10524499358,-411765847,-519929956,-15079277,78637697,28683477,9367883,1875711,-355115,-451229,-218188,-69717,-10304,4091,4050,1898,565,59,-50,-39,-17,-6,-1,1,1]],⟨⟨-385,-449,289⟩,⟨-1024,1024,1024⟩,⟨-735,-495,448⟩⟩,448125910160302,104033944710427,479857785270912,16⟩]
set_option maxRecDepth 100000 in
def dtA_20 : List SF := [
⟨pk2 280 149 [[961202505096,-35467606115,-10912357067,-426940588,-539090852,-15634991,81535719,29740545,9713116,1944836,-368202,-467858,-226229,-72286,-10684,4242,4199,1968,585,61,-52,-40,-17,-6,-1,1,1]],⟨⟨-393,-449,282⟩,⟨-1024,1024,1024⟩,⟨-746,-479,438⟩⟩,611251278040367,143171629528709,636312332725207,16⟩,
⟨pk2 280 149 [[986475804358,-36400170708,-11199280233,-438166316,-553265393,-16046089,83679572,30522526,9968507,1995973,-377883,-480160,-232177,-74187,-10965,4354,4310,2020,601,63,-53,-41,-18,-7,-1,1,1]],⟨⟨403,449,275⟩,⟨1024,-1024,1024⟩,⟨761,459,424⟩⟩,819311676516376,192849877702268,824926359976571,15⟩,
⟨pk2 280 149 [[1037907448087,-38297957358,-11783174322,-461010884,-582110854,-16882680,88042353,32113871,10488232,2100036,-397585,-505194,-244282,-78054,-11537,4581,4534,2125,632,66,-56,-43,-19,-7,-1,1,1]],⟨⟨-414,-449,266⟩,⟨-1024,1024,1024⟩,⟨-780,-436,409⟩⟩,1057771667580075,256036634253303,1086760161969087,15⟩,
⟨pk2 280 149 [[1074255979730,-39639189196,-12195832585,-477155935,-602496944,-17473928,91125682,33238530,10855541,2173582,-411509,-522886,-252837,-80788,-11941,4741,4693,2199,654,68,-58,-45,-19,-7,-1,1,1]],⟨⟨427,450,257⟩,⟨1024,-1024,1024⟩,⟨803,410,393⟩⟩,1366130913573332,346048689131741,1437754791333343,15⟩]
set_option maxRecDepth 100000 in
def dtA_21 : List SF := [
⟨pk2 280 149 [[1147142688730,-42328650649,-13023302124,-509530273,-643375487,-18659508,97308428,35493716,11592073,2321056,-439429,-558363,-269992,-86269,-12751,5063,5012,2349,699,73,-62,-48,-21,-8,-1,1,1]],⟨⟨441,450,249⟩,⟨1024,-1024,1024⟩,⟨830,383,375⟩⟩,1766242577783532,439738801750527,1889188343736975,17⟩,
⟨pk2 280 149 [[1193568989138,-44041744120,-13550371461,-530151600,-669413698,-19414682,101246622,36930191,12061219,2414992,-457213,-580961,-280919,-89761,-13267,5268,5214,2444,727,76,-65,-50,-22,-8,-1,2,1]],⟨⟨-457,-451,241⟩,⟨-1024,1024,1024⟩,⟨-859,-354,358⟩⟩,2344441985695399,621152579561603,2560952959307524,16⟩,
⟨pk2 280 149 [[1265090265892,-46680822212,-14362339497,-561919449,-709526438,-20578052,107313542,39143129,12783954,2559704,-484610,-615773,-297752,-95139,-14062,5583,5527,2590,770,80,-68,-53,-23,-8,-1,2,1]],⟨⟨-474,-452,233⟩,⟨-1024,1024,1024⟩,⟨-892,-326,341⟩⟩,3028879081789962,849685354660169,3441221324524301,16⟩,
⟨pk2 280 149 [[1352507908057,-49906463514,-15354776075,-600748041,-758554661,-21999994,114728899,41847917,13667324,2736579,-518097,-658323,-318327,-101713,-15034,5969,5909,2769,824,86,-73,-56,-24,-9,-1,2,1]],⟨⟨-492,-453,226⟩,⟨-1024,1024,1024⟩,⟨-928,-296,325⟩⟩,3897658158859644,1148152890527210,4632666947267277,16⟩]
set_option maxRecDepth 100000 in
def dtA_22 : List SF := [
⟨pk2 280 149 [[1418531861296,-52342694750,-16104333998,-630074125,-795584225,-23073945,120329499,43890762,14334507,2870168,-543388,-690460,-333866,-106679,-15768,6261,6197,2904,864,90,-77,-59,-26,-9,-1,2,1]],⟨⟨-512,-454,220⟩,⟨-1024,1024,1024⟩,⟨-966,-266,309⟩⟩,5033016064966220,1551861883716563,6176532651214476,16⟩,
⟨pk2 280 149 [[1554725736358,-57368140159,-17650518269,-690567822,-871968620,-25289285,131882388,48104734,15710770,3145734,-595559,-756751,-365921,-116921,-17281,6862,6792,3183,947,99,-84,-65,-28,-10,-2,2,1]],⟨⟨534,456,214⟩,⟨1024,-1024,1024⟩,⟨1009,236,294⟩⟩,6430006434736932,2091046326126618,8283140928193076,17⟩,
⟨pk2 280 149 [[1630530740616,-60165284380,-18511118683,-724238389,-914483891,-26522334,138312683,50450215,16476792,3299113,-624597,-793649,-383762,-122622,-18124,7196,7123,3338,993,104,-88,-68,-29,-11,-2,2,1]],⟨⟨541,459,209⟩,⟨994,-1024,1024⟩,⟨1024,206,280⟩⟩,8573430108513866,2821510641021772,11265608546786976,17⟩,
⟨pk2 280 149 [[1730691914238,-63861151833,-19648230255,-768727318,-970659329,-28151563,146809033,53549299,17488938,3501773,-662965,-842401,-407336,-130154,-19237,7638,7561,3543,1054,110,-94,-72,-31,-11,-2,2,1]],⟨⟨540,462,204⟩,⟨949,-1024,1024⟩,⟨1024,175,266⟩⟩,11586501465176532,3933964726976362,15307452601632967,18⟩]
set_option maxRecDepth 100000 in
def dtA_23 : List SF := [
⟨pk2 280 149 [[1910797927198,-70506920120,-21692941034,-848725619,-1071671867,-31081181,162086847,59121956,19308940,3866188,-731958,-930067,-449726,-143699,-21239,8433,8348,3912,1164,121,-103,-80,-35,-13,-2,2,2]],⟨⟨-539,-465,200⟩,⟨-905,1024,1024⟩,⟨-1024,-144,253⟩⟩,15889349528315213,5212758393566996,21105891422055097,21⟩,
⟨pk2 280 149 [[2033074837148,-75018840612,-23081128534,-903037770,-1140250926,-33070147,172459205,62905323,20544569,4113595,-778797,-989584,-478505,-152895,-22598,8973,8882,4162,1238,129,-110,-85,-37,-13,-2,3,2]],⟨⟨-537,-471,197⟩,⟨-861,1024,1024⟩,⟨-1024,-112,241⟩⟩,22771852854506243,7564428624877365,30544589071548853,22⟩,
⟨pk2 280 149 [[2151222351853,-79378389711,-24422435761,-955515754,-1206514012,-34991943,182481279,66560922,21738470,4352648,-824055,-1047091,-506312,-161780,-23912,9494,9398,4404,1310,137,-116,-90,-39,-14,-2,3,2]],⟨⟨536,477,193⟩,⟨818,-1024,1024⟩,⟨1024,80,229⟩⟩,33115912255886823,11070134270837145,44843526128419033,23⟩,
⟨pk2 280 149 [[2327468477396,-85881731230,-26423325941,-1033799596,-1305361730,-37858775,197431671,72014150,23519468,4709253,-891569,-1132878,-547794,-175034,-25871,10272,10168,4765,1417,148,-126,-97,-42,-15,-2,3,2]],⟨⟨-534,-485,191⟩,⟨-778,1024,1024⟩,⟨-1024,-48,219⟩⟩,48780622912432905,16819132674258966,66789648067464157,25⟩]
set_option maxRecDepth 100000 in
def dtA_24 : List SF := [
⟨pk2 280 149 [[2588848376920,-95526441136,-29390724360,-1149897595,-1451956763,-42110400,219603688,80101499,26160756,5238112,-991694,-1260102,-609312,-194691,-28776,11426,11310,5300,1577,164,-140,-108,-47,-17,-3,3,2]],⟨⟨-531,-496,188⟩,⟨-739,1024,1024⟩,⟨-1024,-16,209⟩⟩,74103716194835410,25771781518718824,103057487012383824,27⟩,
⟨pk2 280 149 [[2574670718604,-95003296847,-29229767986,-1143600256,-1444005217,-41879786,218401043,79662829,26017488,5209426,-986263,-1253202,-605975,-193625,-28619,11363,11248,5271,1568,164,-139,-107,-46,-17,-3,3,2]],⟨⟨-526,-509,187⟩,⟨-704,1024,1024⟩,⟨-1024,15,200⟩⟩,115947800328548039,40467647114064382,163447373102855452,27⟩,
⟨pk2 280 149 [[2369054376308,-87416217745,-26895443082,-1052270946,-1328685200,-38535215,200959269,73300858,23939700,4793395,-907499,-1153119,-557581,-178161,-26333,10456,10350,4850,1443,151,-128,-99,-43,-16,-2,3,2]],⟨⟨-520,-524,186⟩,⟨-676,1024,1024⟩,⟨-1024,40,193⟩⟩,180438904047273196,61114279173889051,258335636087658389,25⟩,
⟨pk2 280 149 [[2171586424365,-80129807751,-24653625369,-964560933,-1217935211,-35323186,184208698,67191007,21944253,4393851,-831856,-1057003,-511105,-163311,-24138,9584,9487,4446,1323,138,-117,-90,-39,-14,-2,3,2]],⟨⟨512,540,186⟩,⟨655,-1024,1024⟩,⟨1024,-61,189⟩⟩,270467475231801352,95618187908369379,394673800382383249,23⟩]
set_option maxRecDepth 100000 in
def dtA_25 : List SF := [
⟨pk2 280 149 [[1992046377274,-73504923153,-22615339898,-884814020,-1117240096,-32402775,168978892,61635862,20129970,4030581,-763081,-969614,-468849,-149809,-22142,8792,8703,4078,1213,127,-108,-83,-36,-13,-2,3,2]],⟨⟨503,556,186⟩,⟨640,-1024,1024⟩,⟨1024,-76,186⟩⟩,391800119888644119,138321929680416148,582078415123598459,21⟩,
⟨pk2 280 149 [[1829272104596,-67498682263,-20767393211,-812514017,-1025948073,-29755076,155171274,56599467,18485108,3701234,-700728,-890384,-430538,-137568,-20333,8073,7992,3745,1114,116,-99,-76,-33,-12,-2,2,1]],⟨⟨493,573,187⟩,⟨631,-1024,1024⟩,⟨1024,-86,184⟩⟩,548391338879728104,195783475874687921,826964883200889388,20⟩,
⟨pk2 280 149 [[1681889356601,-62060376364,-19094183702,-747050520,-943288393,-27357737,142669269,52039301,16995780,3403029,-644271,-818647,-395850,-126484,-18695,7423,7348,3443,1024,107,-91,-70,-30,-11,-2,2,1]],⟨⟨481,590,188⟩,⟨626,-1024,1024⟩,⟨1024,-92,184⟩⟩,752131280790706973,274370822518302205,1156475677676579668,19⟩,
⟨pk2 280 149 [[1548749576760,-57147624634,-17582672017,-687913371,-868616889,-25192076,131375449,47919826,15650380,3133642,-593270,-753842,-364514,-116472,-17215,6835,6766,3171,943,98,-84,-64,-28,-10,-2,2,1]],⟨⟨469,606,190⟩,⟨625,-1024,1024⟩,⟨1024,-93,185⟩⟩,1015265501761226433,381261240550390368,1584055610613233575,19⟩]
set_option maxRecDepth 100000 in
def dtA_26 : List SF := [
⟨pk2 280 149 [[1429012596482,-52729425523,-16223319876,-634729389,-801462350,-23244425,121218546,44215046,14440417,2891374,-547403,-695561,-336333,-107467,-15884,6307,6243,2926,870,91,-77,-59,-26,-9,-1,2,1]],⟨⟨456,621,193⟩,⟨627,-1024,1024⟩,⟨1024,-90,188⟩⟩,1375089307727371020,534158262604270540,2167092964649441827,19⟩,
⟨pk2 280 149 [[1313907328556,-48482132906,-14916550730,-583602689,-736905510,-21372116,111454535,40653575,13277259,2658477,-503310,-639540,-309245,-98809,-14607,5802,5736,2694,796,81,-68,-52,-27,-12,-7,13,7,2,-4],[-8758475,-5496443,-534475,-515479,-41214,112624,53533,20279,4901,-664,-1233,-685,-247,-45,13,16,8,3]],⟨⟨443,635,195⟩,⟨633,-1024,1024⟩,⟨1024,-83,191⟩⟩,1866766270086039087,745647040294814439,2955372250150566023,19⟩]
set_option maxRecDepth 100000 in
def cfgB : Cfg := ⟨280,137,8,256,106,44,24,54,3,28,1⟩
set_option maxRecDepth 100000 in
def bxB : Bx := ⟨59021811946623409454634707714048,2555583610064242544089864601600,4056481920730333901225984⟩
set_option maxRecDepth 100000 in
def ggB : Crv := ⟨55249283760347150234832312503108,12,[63205977159244798714453105311744,5182055333758041136844586876928,-533263342423734631957727805440,50089313633900513593619644416,-5840786345207205668107321344,673172761956901591984373760,-83102648219145322069229568,10072106845226917724946432,-1262936561293523612073984,155415839450596653400064,-19663088438895261515776,2327616333538565292032,-213913732730963918848,61957081594322747392,-50836044475448844288]⟩
set_option maxRecDepth 100000 in
def stB_0 : St := ⟨pk2 280 137 [[81129638414606681695789005144064]],pk2 280 137 [[59021811946623409454634707714048,2555583610064242544089864601600]],pk2 280 137 [[65939695417761162660556855636993,1750126256261596057319087933585,-65621806691423719989639671573,2100489231111536870008525212,-87729671843174733042542354,3474088362685715825410335,-154171764923035418592522,6430780730542916011118,-292505950030371949051,12000630223459294825,-692435186327216520,-18347036446540543,-10252799302048478,-1078111918056888,-61809744548479],[4056481920730333901225984]],0,0,262144⟩
set_option maxRecDepth 100000 in
def fsB_0 : Sf := ⟨stB_0, idF⟩
set_option maxRecDepth 100000 in
def fsB_1 : Sf := ⟨⟨(2 : ℤ) ^ 21 * pk2 280 137 [[43956097279670000306675340,-436070172894328205405294,34691015533843060893196,-43715057194176113257110,14520400287339546345989,-4439282699015665992143,1354326998151737810710,-324986665458835938011,42417789140349185098,14239650071056075380,-15891577008280020534,9125785252309101922,-4140293521376137242,1598871014483833870,-523991973132117226,134169319249152083,-16376982585322604,-9042642273014201,9221130697551595,-5355823008119312,2497188473938407,-990017651509736,317508704286690,-73693714689511,13215884100097,-412248985180,-7913946450166,6398180463670,-691574046472,56443648130,-51954455292,22872402402,-8089368365,2687075791,-764299350,159802492,-6633879,-17193134,12731651,-6379652,2625196,-920376,267966,-56136,1322,6843,-4857,2379,-946,307,-81,18,-1,-3,2],[-314879918720389175,-119702955817210408,-14183419104556834,6183833635599546,-818562442507477,379599790766778,-122758239032061,22529020564310,-1098193727225,-2458236507620,1968491092555,-1038271143380,453095346957,-170899134322,54749818414,-13485644768,1314287543,1165251860,-1070003667,607141846,-282114283,111253214,-34179189,7895204,-2474498,470706,1439196,-842808,-182704,-30579,19044,-5165,1866,-614,150,-23,-5,6,-4,2,-1],[-87341920151,-5184234103,-1256164493,1446812485,-366766809,115133348,-40899630,10608772,-1851427,-107386,347947,-232178,114264,-47442,16968,-5038,1041,28,-186,133,-69,30,-11,3,-1],[-2041,1021,143,44,-29,5,-2,1]],(2 : ℤ) ^ 21 * pk2 280 137 [[30485531753898842668510654,1722907310523739413911981,5072432118190819304365,-29771493785004557733122,3937540181604165418213,-1440786065163639710109,530819581148289805212,-110748695981446536698,11489850184511050819,6952117526156466747,-6887783248047325813,3884548114611948442,-1765419039986610256,691549032496574731,-232555358018918155,62790835552740317,-9685904819479034,-2782605254974873,3595692915976821,-2222906802819568,1085975410697315,-447954097108534,146716918991791,-37961683073148,12602753698693,-3290760859786,-4812204890445,3246236863751,594782737811,54610073292,-85633368103,25767770232,-9310543023,3283262345,-917403682,192266794,-9128349,-20546889,15495685,-7875555,3302700,-1191009,364496,-86457,9254,5470,-5026,2712,-1145,393,-124,42,-8,-3,1],[4198079088231518075,195728335465665904,-8240585146216439,-18236594957642676,4636242486839255,-1155348925492883,389328904408606,-88104180071922,6831866248556,6268067009991,-5401484505182,2917929101990,-1275633079213,478133918187,-151660046734,36665394219,-3233456030,-3357636687,2969213714,-1653464021,753195063,-292917103,90361204,-19224212,3742860,-571529,-2693949,2221647,-46776,-66671,-21028,10382,-3404,1446,-518,150,-34,3,3,-2,1,-1],[295123571351,-32077241668,-7361776810,-1409183046,890610242,-129420832,39749890,-12678208,1222178,607883,-537761,297378,-129612,47435,-14447,3168,-69,-440,330,-172,73,-27,8,-1],[-11189,-9392,-1164,471,21,13,-9,2]],(2 : ℤ) ^ 21 * pk2 280 137 [[39415252399942751918394700,568172747134175868453787,-13492206217818142955196,-71305120166750956553834,21914121460300241952570,-6647063339556859181632,2092746994145776373162,-504785275649539416627,67827953630851673804,20658663369993373640,-24160970221824245310,14068860347251106692,-6450555820173130906,2520553222791540174,-839763709457889445,221984084640223076,-31410925295083932,-11811805631837069,13642686695836221,-8185270740286099,3897606586890010,-1574580708949517,515224360696399,-125964494462605,27831712564528,-3886608200269,-12569645303485,10235293437663,-620119536578,73415314741,-124442287230,52303309249,-18515401258,6294328525,-1826560381,399956136,-28643943,-34985958,28083967,-14524069,6124206,-2206448,669564,-154498,13455,12030,-10079,5256,-2182,741,-214,59,-10,-6,4],[2414284895506848413,-301626741963171984,-23202400961271635,283133958795812,2522726633701078,-461362061327804,131593493305475,-48988889817888,10949442911897,-1435943664494,-330233102208,434461453684,-250455258494,111145711620,-41630823149,13030910012,-3048630171,212869593,312515572,-257222574,135632274,-59939510,24230494,-6719791,-323172,406904,743574,128255,-548276,-54416,20023,-1107,702,-255,21,11,-11,6,-3,1],[-227364863787,-41543903503,-3895139834,3899290562,-695314868,236958033,-91276561,22098800,-3516602,-422778,849765,-545948,264972,-109450,39084,-11616,2414,54,-423,305,-161,70,-25,7,-2,1,1],[-24377,1770,392,437,-162,35,-13,4,-1]],60032787,34991131,106086636⟩,⟨⟨-418,-574,228⟩,⟨-785,1024,1024⟩,⟨-1024,-86,259⟩⟩⟩
set_option maxRecDepth 100000 in
def fsB_2 : Sf := ⟨⟨(2 : ℤ) ^ 23 * pk2 280 137 [[12356015839116197164517683,-310508619913963718211549,23709474298031344730292,-26601549365152155129813,10458168409979362077961,-3231720571651410837647,1008750905187824040908,-274668244467027508508,51837553558488313775,1173563678812626498,-7940981242076809232,5417583442851240880,-2681584651264256843,1110549331930485248,-394314249504263046,115547628553187175,-23046794687896091,-1223554677645026,4534847986940447,-3149122875501678,1612062533987425,-690827411814457,244654344374486,-68115886602207,17444969726505,-2941755157960,-3257026848588,4002125203876,-728496624055,62219606975,-47165562599,27540143157,-10148582868,3366158821,-1040169025,253516629,-30590419,-13515647,13628227,-7588917,3356932,-1262543,402887,-101047,12988,5350,-5577,3132,-1390,516,-160,42,-8,-1,2],[-533454109752083576,-83195370502714452,-7659598272584572,9679184418002869,-2128287759746807,687122810315343,-275216969875233,80794439570436,-18674369276487,2594809454196,841432573475,-987855750087,581656317704,-271883499236,109290751575,-38018754658,10912658294,-2080503009,-182958415,465824121,-320551317,163605284,-66265720,23122346,-9708869,3159303,473100,-1038620,-212502,13533,34391,-14418,5368,-2344,900,-294,85,-20,2,2,-1,1],[-73271966258,14195228614,1128170588,1098687709,-721737122,171633258,-51240039,18905749,-4645012,576747,172751,-207638,124520,-57963,22946,-7780,2114,-327,-95,123,-76,37,-15,5,-2],[9396,2917,11,-425,66,-13,13,-5,1]],(2 : ℤ) ^ 23 * pk2 280 137 [[9396474615093391403830884,539874993146362508567869,4461960625994817217174,-44497913881742760063520,10787741531730839794418,-3351038541465010359239,1372026322152976305216,-424858005285979111473,107905039127513532864,-20448325258519355960,-891346817306501307,3628847116624593852,-2451976303193348539,1225832657654332446,-518748682042503792,190525954973976083,-59262981598181260,13825967818528215,-881230342839384,-1539017285127195,1298808288547004,-719528015883720,310528017608297,-115235436239320,48863510415491,-16985884067860,-465674852245,4022279173381,782095426813,-107782734495,-148122683450,65678673764,-25940767830,11661095800,-4588750620,1571058853,-484969229,125950468,-20996830,-2711192,4800871,-2995091,1435400,-590951,215426,-69310,18745,-3485,-109,507,-361,214,-96,29,-9],[1481292306871149814,-131920962155476609,-26487991029216908,-9227905083763545,6740269453232235,-1434878326077135,427861479980268,-165588209739930,40636618427884,-5416257007618,-1135284917361,1609853959917,-992946338382,467307706278,-186734520235,64130847287,-17868108371,3062274816,564092388,-902402739,579934909,-288130912,119326592,-39802133,11524258,-4000276,425243,1204487,-742253,-110937,-90,29139,-8850,2457,-1048,337,-71,6,6,-5,3,-1],[-82269082606,-71355594231,-2518538018,6378137992,-358321453,28214834,-137502111,50250199,-12989437,4654890,-1454520,274805,6247,-43772,32220,-17174,7701,-3033,1044,-296,50,9,-13,9,-6,3],[-46450,5513,3008,1352,-850,128,-45,27,-8,2]],(2 : ℤ) ^ 23 * pk2 280 137 [[12624129157465233733099990,-154137565060184627830080,15648323178920311067166,-57071512294112494898143,21802825448255094217753,-6716992610766445172355,2211498270052212971729,-644798345307869811362,141836318136127613498,-11557328272147277070,-11480894928701645317,9770156570007780660,-5271227972824048309,2323216861002045641,-880072072669802386,283160952491641868,-70299091414659858,7232770286668555,5759478006562562,-5400979785511421,3098291815862239,-1435839242982705,548849097228185,-172601888785759,54643892936618,-14434345554525,-4203148247257,7729798124329,-1011905587227,66330994810,-145020280194,85194909512,-32766853212,11882423724,-4072403261,1183989088,-259024785,18071976,23348437,-18851272,9874374,-4239175,1568147,-496762,125549,-17674,-5319,6216,-3572,1583,-600,214,-68,13,1],[10753760726287954,-274217726224078528,-11372399673840049,15271198674336114,-1256540679614932,449540226652090,-325123076978772,104887938082179,-29063989441749,8074270185616,-1444457474414,-205687969472,360692483689,-233707396414,117491643607,-50667771564,19172327718,-6257015599,1616196019,-203376398,-116140022,119449477,-63978749,29962770,-17839963,7151738,-227741,-965978,-928376,83501,66956,-22103,8245,-4588,2008,-737,254,-79,20,-3,-1,1,-1],[-265185771718,18952919474,4141307802,5042630088,-2557774895,607709546,-205618260,79785208,-21739474,4140456,-151476,-500513,388562,-203777,88697,-33469,10753,-2661,264,228,-214,123,-56,21,-8,3],[11971,13783,111,-1149,-21,32,23,-10,3,-1,1]],509592053,272990596,763754013⟩,⟨⟨414,491,286⟩,⟨1012,-1024,1024⟩,⟨1024,294,362⟩⟩⟩
set_option maxRecDepth 100000 in
def fsB_3 : Sf := ⟨⟨(2 : ℤ) ^ 26 * pk2 280 137 [[1675553154267597799435728,-74384507113393174680082,5907261706137028983629,-4365538057302480388894,2096686024921453461182,-666369521329690736824,185886617638018860055,-46198602908091264968,6503052360433578966,2180265251887927918,-2488731609526661244,1458993441315129171,-680858838543114647,272551341277624898,-93960824428788438,26398234924568263,-4636205811475485,-772390971414736,1318228015695667,-858013670968942,428447509283374,-181403169967068,64838155431223,-18463643310855,4125021270505,-366512364562,-803228157735,908985356816,-315458207438,62137009296,-19203355221,10054865645,-3686744541,904132041,-122874096,-43188596,53925198,-34180331,17106024,-7422033,2865684,-977202,280662,-56675,-1451,9835,-7042,3685,-1642,648,-224,64,-14,1,2],[-153091897525609112,-6037384889738324,-1034225074593744,3124016749253852,-1201349138454496,363370315537643,-131055582342391,47106056121740,-13934766494571,3178733238962,-338303215891,-218927283199,212742044684,-122807398062,57655120691,-23555563742,8444815998,-2564079126,570685824,-16684080,-80361251,63194579,-33410438,14696561,-6517161,2590463,-493676,-180365,-36678,21860,9348,-9646,4316,-1790,761,-289,94,-25,4,1,-1,1],[-3502197450,7225400355,-66833029,-427356261,-10912782,14829371,12195347,-8619028,3711520,-1696622,767788,-308398,110574,-35211,9038,-1130,-629,670,-411,204,-88,34,-11,3],[4724,-1083,-132,-123,124,-36,9,-4,2]],(2 : ℤ) ^ 26 * pk2 280 137 [[1569192751379830782210315,35537608093349678627527,3079956638896451084466,-16692823661147397508611,6404921557394783972900,-2047856369025977102580,799243488292796032433,-299841009419466818927,97254456816756535190,-27630598470399843908,6323751288384745976,-587751072968870699,-506665391663700707,454824215624440300,-255434944300630965,118102047917280005,-47686064411987576,16906695123660799,-5074892835858589,1109799568599378,-17459039160305,-164380691212439,120132032145516,-62640726452359,32153668392127,-14393317838748,3612557973921,253962810377,514985600858,-233135799211,-5059756070,29617906191,-15963556063,8127161240,-4005226096,1732453912,-667144162,234427339,-73414484,18731070,-2665211,-888568,1071644,-662832,329607,-143882,56558,-19977,6180,-1546,194,111,-115,65,-30],[130279876918554487,-75838920823072984,-3175763370042336,3972022792528590,638798659197002,-233939367686431,-88039535104736,60129455304081,-26473010022647,13476864339535,-6537943939642,2784757695441,-1080991053724,386306883333,-121985708068,30573382081,-3523538577,-2296194963,2340316609,-1416716046,698180120,-301796560,117715288,-39358640,8873837,-1022692,39973,344417,-835532,247751,-54351,33454,-16197,4413,-693,-61,173,-136,78,-38,16,-7,2,-1],[-71933963869,5455436363,2930844837,2629822327,-1841617493,470959357,-144790739,75574559,-30006893,8738273,-2216324,410806,65074,-124955,85352,-45222,20941,-8720,3263,-1072,283,-39,-16,19,-12,7,-3,1],[3354,8039,-878,-1044,142,56,22,-27,11,-4,2,-1]],(2 : ℤ) ^ 26 * pk2 280 137 [[1914778397898850162120105,-99151586875432677714618,9077857505519307952129,-11560078478706814182633,5597343377143978252276,-1829378788229382609955,547652986485759389167,-154182245175187577948,32168142880899226181,-117596110826126242,-4637013257958688453,3360393756551428626,-1748971422631919191,766598715476690914,-292641412827913082,95971879337688786,-24852186660262520,3177087777513292,1622498313139993,-1728294971882354,1036413629940735,-498028203114578,201875750564441,-69179075960637,21605479792745,-5638622161809,-468074056118,1920954047653,-669943595752,158912695774,-74945245512,43170236601,-17875206415,5823598013,-1644088276,341997421,10303898,-64253796,46709771,-24898283,11315579,-4557289,1630026,-502605,119718,-10623,-10795,9706,-5559,2630,-1087,399,-131,36,-5],[-186803251802499023,-35798612094978694,-213340665075049,7449231464946952,-2786029323122962,829629096680576,-330184472685287,135000738786511,-46130374784293,13464083171340,-3259985525523,395808172139,217468049573,-225634079322,134782374836,-65567476971,27909146929,-10538763770,3461330444,-910051507,122646454,56388009,-60404652,36382217,-20016303,9351471,-2802736,302896,-422045,160673,585,-21556,11669,-5713,2825,-1233,468,-159,46,-10,0,2,-1,1],[-33697431636,21775572699,-435464040,-767385884,-336890998,164303297,2641368,-17503579,9197988,-5088115,2726389,-1255533,513063,-191278,63360,-17021,2513,925,-1146,734,-375,167,-66,23,-6,1],[14738,-2428,-614,-483,470,-142,37,-18,8,-2]],5711195707,2565616987,5539256086⟩,⟨⟨289,433,405⟩,⟨1024,-1024,1024⟩,⟨704,637,526⟩⟩⟩
set_option maxRecDepth 100000 in
def fsB_4 : Sf := ⟨⟨(2 : ℤ) ^ 29 * pk2 280 137 [[216845688919092398745263,-13190088496922285365192,1066099189789242895997,-299255053926503608528,169108610288817507761,-46224940330172244696,369298104538324451,6443109331581586122,-4722001306519609217,2569688311498974498,-1197044492026637699,490831873792322464,-176184450096716540,52758188894568414,-10781855478368684,-683592529568670,2389538375993021,-1742649215912816,944435558995115,-434328534427684,174948197511943,-61118467365444,17251062214209,-2777212766722,-808586710266,1069757404919,-707332063424,390851235594,-176621260035,60548444288,-18062302368,5109311711,-968264027,-198108815,338237901,-231175216,123081075,-56997044,23621814,-8736645,2789165,-684179,56458,73626,-67565,40373,-20056,8787,-3444,1191,-341,61,11,-19,13],[-28900652017452956,2097997127431074,-331543690408679,440916125212434,-246294859059822,79197444381706,-18389994256132,3024442961629,559363382003,-1054570629870,756469866231,-413535933803,194297893666,-81332923544,30270105349,-9624968937,2262491427,-80056607,-342665915,288463302,-169176488,83426184,-36128019,13800986,-4623200,1256866,-121410,-152526,120855,-64075,32526,-15715,6565,-2329,687,-137,-13,36,-27,15,-7,3,-1],[2788551055,467059836,-45819722,-191218817,107728364,-35752769,12876173,-5636289,2151711,-603306,84940,39926,-49094,33532,-18550,8978,-3894,1509,-506,130,-11,-16,15,-9,5,-2,1],[214,-400,53,44,-17,4,-3,3,-1,1]],(2 : ℤ) ^ 29 * pk2 280 137 [[258862410341628550892313,-11858630874143288764165,2605442547650881106138,-3728820493177957543386,1871011948633953477129,-661205355319763624717,218982484267550135158,-70851628841393344761,19209066055871545390,-2705319734840471362,-1191832319295304336,1388078410292731859,-885629243346712168,458904866984694634,-208709228452300582,84928594229061289,-30639484931829525,9335059715653196,-1994262756746461,-71508206821060,413471783908583,-317346974233451,178219775857165,-85105840115172,36901349870937,-14475363275055,4489348613157,-876020262754,99606406791,76653089975,-99914682372,69748900077,-36798394483,16618584927,-6764499410,2464287566,-758568661,162685660,6651339,-34799810,26823142,-15307293,7472823,-3246700,1261591,-428151,116395,-16224,-8006,9380,-6099,3213,-1484,613,-224],[-21089299559638747,-9011555148226942,-273013726925924,2517118599937100,-1106903794154440,383738741292609,-169092017612462,80119822552368,-32866188889868,11429997384117,-3345828882916,663667200699,83966480125,-199547518188,150569539769,-87075204809,43591804560,-19575626905,7924309123,-2835571943,837449630,-153020609,-31795158,55185230,-40264160,22805155,-10742943,4509024,-1867885,650761,-162087,12054,18247,-17208,10931,-5776,2676,-1107,406,-125,26,2,-7,5,-3,1,-1],[-7618787803,6647539146,-406383499,-439237191,6713836,22572871,29644412,-31251855,17500843,-8458000,3980627,-1754365,686086,-226721,54387,-452,-10773,9365,-5836,3090,-1456,617,-233,74,-16,-1,4,-3,2,-1],[4300,-1731,-5,-123,220,-98,20,-2,0,1,-1,1]],(2 : ℤ) ^ 29 * pk2 280 137 [[263975062401745446426926,-22906162540952861027996,2267581193857284800099,-1018806653884241758491,538588609670883412374,-158657213014331920802,13107665220599256191,14791809487331856722,-12816289468455862376,7450426588333287062,-3642835610962072906,1562491290913542376,-588747738078539090,188214735633884100,-44395772667215672,1705586749748904,6540694727524362,-5479192851197419,3171484011236434,-1533717296815392,648655570732748,-239917815304213,73887519592569,-15464532667284,-819918231436,3304148106025,-2552760592754,1494961086232,-694467437533,264569788498,-89696506423,27715809977,-6302006292,-143164417,1289680805,-1000657080,565591217,-272393769,116355579,-44153656,14423913,-3616461,309526,397846,-371916,225247,-113077,49896,-19586,6710,-1852,276,109,-136,89],[-49516620709198868,3025646031712408,-703443702504957,1182524973594632,-682807561656787,229451656460396,-54087037752898,8402881680146,2043728320141,-3458820704079,2523698836540,-1414845352989,680639896553,-291212370909,110687382641,-35907496010,8579258390,-271366379,-1387493908,1183510111,-706040333,354293639,-156285714,60877235,-20616092,5526191,-504428,-684172,588040,-337607,172502,-80972,33340,-11706,3308,-536,-176,244,-166,90,-42,18,-6,2],[4374241957,1637053277,-208852119,-524491698,324266051,-113130269,40297105,-17738768,6986971,-1937046,179129,223967,-223372,145865,-79407,38073,-16306,6168,-1954,419,36,-113,88,-51,26,-11,4,-1],[907,-1218,200,134,-63,16,-12,10,-5,2,-1]],52656223982,18435014323,30628034535⟩,⟨⟨208,445,534⟩,⟨1024,-1015,1024⟩,⟨489,1024,675⟩⟩⟩
set_option maxRecDepth 100000 in
def fsB_5 : Sf := ⟨⟨(2 : ℤ) ^ 32 * pk2 280 137 [[26710356050215016047877,-1737093359736432513900,90014004842277139487,52888027672503825559,-27169765354732176796,13603199319278783845,-7406950154860305931,3543646501834322738,-1452139765577888948,502551530900666701,-133628065982233944,14235029762742822,13330803403423817,-13335788788265703,8212493740570318,-4098047804030860,1751805888236962,-637839054417850,183011162483931,-26828013233536,-13094467760768,15686830533932,-10172057546083,5239735181901,-2318602099100,877502556745,-257165380497,42964222999,10927711461,-18428487519,13014322549,-6871575879,3045455341,-1159549659,362480846,-73607011,-9327973,21563185,-15677445,8583576,-3962214,1572004,-517230,118784,2660,-24929,19737,-11251,5353,-2189,750,-189,10,29,-25],[-3864765402678851,524546404681061,-40499789928572,-11790265318445,4033841309457,-4698060809396,4528653474307,-2808033812647,1357314659029,-550215426401,184831660193,-43651606848,-865071700,9559766676,-7798521970,4566581857,-2228812105,934290591,-328149292,84667638,-4252586,-13551240,12136090,-7374085,3697891,-1588004,571683,-158455,17910,18289,-18819,11774,-5968,2602,-969,284,-41,-23,27,-18,9,-4,2,-1],[596046710,-128482853,11773181,-5950005,6465837,-1397907,-956054,1047325,-631097,307847,-130122,45803,-11011,-601,2951,-2420,1446,-721,308,-109,27,0,-6,5,-3,2,-1],[-95,22,-2,6,-5,2]],(2 : ℤ) ^ 32 * pk2 280 137 [[38642949023181949532840,-4026982146224131625913,668742671642478683590,-379206082514844470395,175412124374246094843,-46482900635609132426,-61498576610062669,8289986489731539220,-6373877875759354054,3563016240409529534,-1683200110632398411,686470230334874642,-233702592872887378,57016810545858142,-833881685893136,-10569595526000616,8873455766993501,-5223098804933098,2549305849490292,-1067158413004294,374616057256724,-97207292152852,5660855087557,14722793071094,-13224416908526,7961358314561,-3985782243348,1719699332067,-611988281477,159908926032,-11733499607,-21118255231,19676062213,-12098756454,6091732731,-2623605826,954304115,-266488098,30577776,27573449,-28769253,18237197,-9323339,4066580,-1502354,431696,-57880,-37870,42657,-27625,14298,-6301,2355,-691,102],[-8734563885235324,943982107076782,-330507734004823,351709530802312,-184039424635381,55001250466598,-4608498903833,-6142462550027,5768454033092,-3661899873109,1943726513124,-890611149992,347463879384,-107006188219,17423141292,7881962824,-10438930381,7240283643,-3963812862,1845853261,-734140523,235076910,-45009987,-11295602,18978501,-13695253,7675801,-3646114,1464828,-474504,97261,15637,-33457,25072,-14208,6767,-2753,917,-203,-19,58,-44,26,-12,5,-2],[1435591951,117555121,36781487,-157610851,101778507,-35762261,7399697,198543,-1680893,1572849,-1064600,588834,-275121,107447,-31775,3439,4249,-4543,3041,-1647,760,-296,89,-12,-10,11,-8,4,-2,1],[-32,-171,26,55,-42,17,-6,2,-1]],(2 : ℤ) ^ 32 * pk2 280 137 [[32762026434014387493006,-3094482346054979382799,168440814638180594337,102962998954126154812,-62984697121042950242,34035868651262323742,-18901299394290028815,9160065319270950686,-3744556097332131842,1251807422407783808,-292413266698444295,-2614936112570372,57848969826592627,-46238953989407203,26288881856196189,-12376200403769581,4952100967028639,-1621267258830904,355857981042015,25828446006946,-90291360103587,68456797687612,-38096453887543,17668508646547,-6987920854656,2245953271209,-447111482760,-71176964779,139373102102,-101913511418,56208538726,-25573578386,9772288658,-2979317350,533295130,142226088,-218867521,150334800,-79720957,35611283,-13464419,4027011,-656688,-249601,331179,-221081,115528,-51012,19031,-5556,814,420,-502,327,-169],[-6883282343201751,976952188224788,-77507399675447,-46927352610652,25355031144389,-18794177700905,14423798731361,-8365434224406,3848302253786,-1436773936652,402016082946,-40486150051,-49249053982,49855288403,-31682382242,16257681781,-7072453586,2563562982,-685242413,43977830,104892542,-97002355,59590035,-29897802,12764440,-4520153,1142989,-31588,-204742,180205,-108747,53416,-22202,7611,-1827,-26,394,-322,188,-91,37,-13,3,0,-1,1],[1115571612,-292488613,26801980,424866,6719667,757262,-4627987,3817248,-2091462,914089,-325133,79074,4587,-22162,18393,-11055,5497,-2308,780,-164,-30,62,-47,27,-13,5,-2],[-204,76,-8,11,-12,4,0,-1,1]],398535521129,140442627631,172460738761⟩,⟨⟨181,366,631⟩,⟨1024,-792,1024⟩,⟨392,1024,808⟩⟩⟩
set_option maxRecDepth 100000 in
def fsB_6 : Sf := ⟨⟨(2 : ℤ) ^ 34 * pk2 280 137 [[6268118510891317793276,-333141124214036448861,-11238501719172531590,35717570537469180309,-16684485955362276376,6160412321918411972,-2033819740905576111,521449502376193028,-48938544370084439,-54476927499576287,50683806528364178,-29169103118615535,13289354724954047,-4947751798314928,1396525751886231,-173801279698547,-122280866019073,127048740762267,-76131286185470,35672427795522,-13641430347851,3991814471724,-558460332427,-312437180787,339403507116,-204315033183,101584574911,-40374439937,10959009801,-1230578500,-1007752615,1019562687,-609441454,283627564,-105865209,28867593,-2506717,-3487445,3186806,-1824202,819983,-294687,74843,-2664,-12077,9926,-5460,2381,-824,192,6,-41,31,-16,7],[-724320773123667,84842751641699,11197183331882,-21492276355264,9693609781430,-3480711537463,1054837297985,-194405426395,-49824625677,80434675552,-55097344135,28133271035,-11525851804,3613823197,-596453071,-241535072,311693643,-201290004,99071797,-39262887,11739342,-1596854,-1059223,1165228,-715902,340249,-133795,38943,-3668,-4577,4327,-2551,1184,-440,116,-5,-19,16,-9,4,-2],[73422162,-28477056,-1897069,6076437,-2691268,888316,-210044,-1293,50008,-44517,26820,-12572,4529,-993,-168,356,-259,137,-58,18,-3,-2,2,-1,1],[-13,9,-1,-1,1]],(2 : ℤ) ^ 34 * pk2 280 137 [[9917237844644512669958,-1092421516423246344163,65873070427670949247,40852781794755720769,-32131139173870052725,18910726630887348384,-10017319606522192458,4407189194705158439,-1522771348826259231,339197743703939678,28850777322987767,-88371187290191782,64112096577247304,-33529066165888956,14086465076478671,-4643384527542233,942620994871689,154660589570024,-305309324917068,211697475246690,-108375387319378,44733786148713,-14381859017601,2704338838414,641595593358,-1029839706331,695072710279,-349487876169,140411681539,-43762137220,7408220078,2765534873,-3652385751,2342174910,-1134586599,439023086,-125930207,14179433,13210722,-13150265,7799451,-3596379,1322015,-344664,15392,54641,-46016,25656,-11293,3924,-902,-50,214,-159,83],[-2396522703309242,328645530224248,8137986041368,-52217616438881,32462732145046,-17408401715361,8799837063223,-3603728065201,1029494188924,-55664015582,-176109499364,155369218923,-89585049801,40484879953,-14291631251,3212249643,353205519,-952426755,700629170,-372226816,157683087,-51318932,9207267,3062065,-4350463,2889968,-1454739,585025,-174436,22485,17204,-18575,11514,-5503,2091,-566,32,89,-78,44,-20,7,-2],[373417117,-67000837,-14995312,27523356,-13319782,6365513,-3073891,1142570,-191614,-131627,161424,-106473,52838,-20287,5115,274,-1381,1098,-613,270,-90,16,6,-9,6,-3,1],[-27,28,1,-6,2,-1]],(2 : ℤ) ^ 34 * pk2 280 137 [[7401209322786030807351,-522956714275781073717,-42763657116331237100,74678762809356706363,-35618219319578494808,12911517096241908239,-3919721266955352562,786317234564464983,80876745968857318,-201560785216604813,139804478183361207,-70395018826232208,28393142509682575,-8865879843522485,1581236119284790,422999810977507,-620104174875826,400511625213140,-194209650032309,75570051487980,-22251811993311,3104981761326,1784790041545,-1975446674670,1182328055351,-542001814510,209271915467,-59866222104,4135175222,7768218756,-6647119808,3692301819,-1617115954,558241347,-126339150,-8252947,30539584,-22190190,11445926,-4679485,1461813,-246597,-86450,114275,-72507,34687,-13195,3664,-338,-436,404,-232,104,-37,9],[-1133139337745824,87011108987517,37109174041391,-50892565447061,22775969993416,-7432166231528,1674319724280,65009715981,-371370143577,285612512182,-154339813397,65682057493,-21238789303,3684235793,1339413257,-1806881575,1170167642,-569705074,219349572,-60683156,4480244,8555313,-7723439,4447062,-1987853,693133,-163957,-8367,41482,-31039,16312,-6789,2161,-370,-137,183,-118,58,-22,6,-1,-1,1,-1],[50474074,-39933080,-7288669,15092862,-6396236,1682841,-26324,-302346,254184,-148983,68662,-23925,4471,1654,-2372,1601,-804,314,-85,2,17,-14,8,-3,1],[-9,20,-1,-2,1]],2049681499192,657474292398,716028946768⟩,⟨⟨-182,-340,709⟩,⟨-1024,744,1024⟩,⟨-369,-1024,935⟩⟩⟩
set_option maxRecDepth 100000 in
def fsB_7 : Sf := ⟨⟨(2 : ℤ) ^ 35 * pk2 280 137 [[2831542650152491752387,-96485046601350842962,-14515960033551786830,17484577656306721035,-6560366959863498113,1724552818108328221,-244477533194174654,-83485553788168448,91639197374947663,-50577358324644600,21193626061955543,-6982907725146204,1576740018298905,442312273885,-257003058489245,185215767380035,-91662721577734,35879089633756,-10892209614949,1977170368162,361516524131,-590703177122,376189327240,-177845007844,62619458911,-14836941139,3485918872,464471408,-1609187151,999435397,-417321430,126663678,-20925204,-5938393,7769588,-4611266,2021617,-681709,150499,6755,-30438,20888,-9956,3662,-962,74,110,-92,48,-19,5,-1,0,1],[-193634952868152,14381450016324,5338137346544,-6338112249853,1819132484167,-178538632489,-189630405712,158715652069,-78308769616,28912544941,-7421667970,409269096,980664198,-785041924,403052682,-158402433,45920700,-6105456,-3514647,3645289,-2065687,885040,-294586,63496,6575,-16249,9370,-4427,1916,-586,79,53,-53,30,-13,4,-1],[951404,-9976060,970201,55131,66741,-120892,97423,-44171,13011,-1022,-1743,1486,-778,300,-78,2,13,-11,5,-2],[-5,2,-1]],(2 : ℤ) ^ 35 * pk2 280 137 [[4345905371854307001199,-298001703792477406822,-49046401546100715719,56763160785644127460,-25531670871617445146,8277510954844534260,-1956886925928295843,87343950756077935,251140544122654280,-194732774194385101,98888941679627300,-38893785148512464,11517082830948232,-1775485411056615,-667564592923884,790882040743670,-464580632109163,205062473523199,-70879552157889,16937104056153,-335260303994,-2639641882710,2007935501236,-1029445130861,401905098080,-114832174416,23417601018,2915872464,-8030036907,5316310042,-2422784166,847489461,-200432778,-922079,36290358,-26739333,13327184,-5097834,1401485,-133340,-147973,131812,-70693,28748,-8710,1363,520,-618,361,-157,52,-11,-1,2,-2],[-605339040887585,-18530042186896,43558289451296,-36702866088570,13168825941013,-2642111258096,-300196024373,657276826684,-414858251716,185924463536,-62297158694,12431375211,2064323474,-3772447180,2417813586,-1108672505,385124674,-85735650,-5674926,19573827,-13469419,6475821,-2404259,630104,-29046,-93366,67835,-34642,15100,-4875,830,286,-366,221,-99,34,-7,0,2,-2,1,0,0,-1],[-66765177,2026879,-4060205,5567966,-694030,-635551,658127,-344531,121702,-23501,-6259,9359,-5886,2643,-858,136,64,-75,45,-19,7,-1,0,1,-1],[20,15,-2,1,-1]],(2 : ℤ) ^ 35 * pk2 280 137 [[3138997948137715365760,-119992202209242444890,-35673447825740626396,31623615977069677145,-11333349479403678975,2663999987790395927,-174343874912997753,-269061118165821119,203177612839446164,-97306703292214570,35783984258534771,-9681063631602345,1127024695441889,749398486626514,-711123232027440,384046348829909,-158329464834397,50645745110452,-10448199628725,-771242661683,2247748274539,-1485705253529,709871172237,-270365107648,70163113546,-3829169653,-3288891380,3865418808,-3479620911,1721066424,-586950055,114675469,18903876,-32527373,19983080,-8797823,2922244,-604348,-62803,148170,-95985,43880,-15255,3515,66,-647,455,-218,80,-21,1,3,-2,1],[-230681886910764,-11338524561361,10905013650041,-10260549777260,2263141477589,220864914322,-572934794488,355731804613,-147378765015,43141081635,-5470101682,-3437584781,3379780067,-1831335546,735619693,-215015827,28583376,16360408,-16762601,9324161,-3869029,1201850,-211261,-52546,78337,-48505,19219,-6286,1758,-93,-273,236,-127,51,-14,1,2,-1,1],[-41108728,-16296709,2936841,-1011748,598507,-331629,183826,-61589,7445,6999,-6679,3565,-1351,318,21,-77,53,-25,9,-2],[-9,5,-1,1]],7040790163835,1973033954425,2493216104029⟩,⟨⟨-206,-364,709⟩,⟨-1024,828,1024⟩,⟨-400,-1024,980⟩⟩⟩
set_option maxRecDepth 100000 in
def fsB_8 : Sf := ⟨⟨(2 : ℤ) ^ 37 * pk2 280 137 [[632946876921409010030,-14644460645638430214,-1998820900756253533,2441197633562200320,-695259315424256898,116924599610658114,13976646285549401,-24581951703596925,13704855822196262,-5562938173855612,1765808395177150,-389667468812113,7516181905648,52548399775925,-37561469318518,18270806789890,-7099223097684,2202614751669,-462798609102,-13496277890,81269717303,-56179180137,28580638016,-11874446182,3197095958,-312685769,239645470,-31880895,-155661648,88086801,-30895745,6148516,609430,-1286097,760116,-317085,100452,-20664,-1017,3809,-2457,1111,-391,100,-10,-9,8,-4,2],[-26525754472400,5351689656565,-633899448938,8710654913,-116445210378,69543351046,-36673007657,13982464287,-3796955418,437542553,291669691,-269974618,142681556,-57770966,18315194,-3882637,-120744,693999,-474419,228937,-88698,27446,-5819,-196,1190,-794,304,-133,62,-14,0,3,-2,1],[3881688,-2940360,448975,-257038,56959,-13394,2561,288,-491,303,-131,42,-9,0,1,-1],[-3]],(2 : ℤ) ^ 37 * pk2 280 137 [[864783845690789339740,-21998964117463345575,-13095604613301471963,9104966307090961821,-2904488955383918087,553070143607159958,28128624188630990,-93455684018628993,56015979554433974,-23671088203302197,7763373226202056,-1783011110966694,64043449556664,224643216212035,-166042288742793,81748388383206,-31869952150368,9825786786810,-1994813593569,-121108713537,398281883007,-266171431060,131237443983,-52996817688,14784538241,-1659638413,415906945,109828873,-597892367,361960250,-136002206,31031622,723573,-5170702,3366311,-1490008,498710,-111882,-196,17458,-12025,5609,-2018,528,-52,-46,40,-21,8,-3,1],[-30586939980244,-12225637968548,2198992918729,-1607554975201,3713094357,223077803142,-163073247573,73884127717,-23759274504,4708697411,449398935,-1020167483,625977977,-272342695,91115254,-20935133,412335,2969150,-2142603,1039900,-395587,116206,-21098,-3304,6564,-4134,1340,-455,247,-62,-3,17,-12,5,-1],[-22436488,-5561936,1542005,-791597,257437,-55582,12129,1962,-2998,1723,-668,161,5,-32,22,-10,4],[-4,1]],(2 : ℤ) ^ 37 * pk2 280 137 [[657157954707097001283,-15954597181686696083,-4775283571652101007,3901399659934575298,-983584331215155886,121438235197865442,46731018564479103,-46336391871059450,22915196374795844,-8509645927344064,2414420802126847,-405464555079068,-73033186957512,108527011029178,-63663138927172,27853439605977,-9825377697767,2664045443768,-377252218722,-141500060876,156979566354,-89845213261,41396299836,-15851521013,3492255772,128439838,230539378,-16225116,-255234611,131992772,-41963648,5895928,2562362,-2496856,1247623,-452213,115903,-10542,-10095,8360,-4144,1559,-438,64,22,-25,14,-6,2],[-25681652212427,3688391834409,-1490798287755,411482415501,-379588612297,167269356330,-71172553030,23190604978,-5032116597,-30663528,776185159,-523239896,241779114,-87719435,24242202,-3619067,-1122427,1321184,-751110,325546,-114643,31493,-4976,-1357,1829,-990,345,-165,70,-8,-4,5,-3,1],[696714,-5431671,750993,-535817,122283,-26641,4835,263,-491,256,-81,13,3,-3,1],[-5,-1]],33856106740373,7634428850480,20602983294180⟩,⟨⟨274,434,532⟩,⟨1024,-1024,1024⟩,⟨500,919,822⟩⟩⟩
set_option maxRecDepth 100000 in
def fsB_9 : Sf := ⟨⟨(2 : ℤ) ^ 41 * pk2 280 137 [[35999179072533497969,-887187253666137123,29046303830303922,62610627543500040,-13405613972701794,1460963886149228,644418508948937,-596510740040271,287495192530501,-105772994759684,30246849311709,-5419136039764,-634347691104,1213133582176,-741525625219,334419323245,-122437152254,35431600182,-6324562542,-961261635,1633364580,-1021489296,511010876,-208369307,39866382,3879939,7813422,-2502445,-4555185,2048646,-561095,46686,46538,-36011,16874,-5987,1575,-197,-94,92,-49,20,-6,1],[-1662005275413,606795994144,-83698982793,27763863163,-10479285246,2929365410,-755629708,81472427,52914565,-50448423,28221630,-12554619,4696234,-1445261,313971,-1014,-48998,36063,-18651,7938,-2852,825,-144,-31,43,-25,14,-7,2],[657142,-150815,23783,-11158,2000,-521,-10,73,-52,28,-13,5,-2,1]],(2 : ℤ) ^ 41 * pk2 280 137 [[43311640060192931787,-675242139452334339,-326259892560927810,212546659527854927,-41959407401097684,1650307642069803,4011160447989870,-2820630466312747,1256956114292215,-436342682878082,114947899521053,-15531368642901,-5949361593933,6334340231089,-3496836651923,1487363016447,-514114241911,135595397809,-16942527796,-8977317782,8988024421,-5055855809,2323320774,-883399410,184326622,8258100,13571532,-1562694,-16114302,7637021,-2265518,265092,158777,-137940,66563,-23819,6203,-696,-436,398,-207,82,-26,5,0,-1,1],[-644613973019,171300444971,-166677225339,74696438653,-40396038710,14501503775,-5073650900,1450080812,-291668642,-2960350,43278632,-29305256,14044262,-5507270,1789276,-441449,44072,35510,-32167,17678,-7801,2915,-893,183,1,-21,19,-14,6,-1],[58720,-396300,61661,-46918,13946,-4920,1611,-508,153,-37,4,3,-3,2,-1]],(2 : ℤ) ^ 41 * pk2 280 137 [[35172532250707150603,-1186045943199993646,-9960696452952000,98406724739515148,-15203873050865469,110798217702773,1621766698504976,-1090782314623511,476227197035443,-164592171577753,44096458821052,-6685928887118,-1685180927221,2102422582830,-1200992347185,523394703264,-186797833877,52601826284,-8814593119,-1774339788,2562780060,-1563614368,780165350,-316055963,53943645,7862229,15125447,-4341792,-7872444,3099531,-755335,30846,80731,-55032,24286,-8124,1939,-140,-182,142,-69,26,-8,1],[-2110253183308,847443497643,-173543529365,67045418965,-27317639645,8205134727,-2301580328,426374764,21566920,-76000678,50480062,-24552062,9955531,-3421209,942338,-153714,-35171,49900,-31039,14891,-6029,2068,-546,63,33,-30,22,-13,4,-1],[921307,-304519,45411,-28037,7348,-2500,566,-63,-39,40,-24,12,-5,2,-1]],587703560408867,113150729477301,679843560868551⟩,⟨⟨463,448,236⟩,⟨1024,-1024,1024⟩,⟨849,356,357⟩⟩⟩
set_option maxRecDepth 100000 in
def fsB_10 : Sf := ⟨⟨(2 : ℤ) ^ 44 * pk2 280 137 [[4193821676399660909,-127806041004920814,15277228530214043,3521977011778183,-988033134148395,262314165830342,-58161756551565,7523197222912,1061870533000,-1296070512985,625830621509,-223748229899,62271555179,-11516370312,-437472019,1712573097,-1037989916,449075465,-156081487,43773829,-10826591,1626924,2468018,-1977949,-954642,1011682,533214,-318533,-212019,82885,-14913,-3058,3492,-1816,723,-231,55,-5,-4,3,-2,1],[-254721634737,92770384102,-7242126736,1520017758,95799452,-251719758,161318413,-84308273,37626427,-14826753,5130427,-1479133,288306,20259,-60888,41990,-21443,9186,-3369,1017,-208,-12,44,-31,16,-7,3,-1],[105891,-9058,731,923,-787,406,-196,84,-33,12,-4,1]],(2 : ℤ) ^ 44 * pk2 280 137 [[4545599507895010248,-156753462246013476,4285796065505829,9120179875936310,-884311445092731,-158163562283135,176441678726282,-96926219570188,38598522594170,-12418174162485,3035550005746,-326207304180,-202569017991,183874552186,-97113535799,40437388671,-13893328403,3740317557,-557386293,-164948528,192684886,-111897625,57029983,-23210833,1711705,2007003,1769362,-679339,-876317,293961,-51195,-7280,10236,-5457,2153,-661,139,-1,-19,13,-6,2,-1],[-263138725202,133824589927,-35827368883,12895427138,-4737455993,1422097357,-349934576,41070127,21057846,-21229362,12162265,-5596283,2207816,-745803,201492,-30565,-9492,11929,-7328,3520,-1433,496,-134,17,8,-8,5,-3,1],[152965,-65401,15640,-6133,1836,-503,51,43,-43,26,-13,6,-2,1]],(2 : ℤ) ^ 44 * pk2 280 137 [[3818550353188725371,-211275524464329980,21064850680381738,6446853490223160,-1130404807442127,250523527998585,-41309902771293,-6084111416363,6979951159589,-3418282717788,1268903238751,-364857531254,68122773160,4850401205,-12888836416,8144028859,-3774967046,1446087386,-458564070,111038206,-16054938,-5323794,11012153,-6826670,-1112092,1578918,1488780,-657925,-516587,154546,-21716,-6166,5990,-2989,1170,-375,92,-11,-5,5,-3,1],[-406662994185,161612199503,-21297995777,6335300525,-1444115105,109700900,114931995,-106345034,60633514,-28246818,11412956,-4008552,1167112,-229516,-15610,48314,-33412,17072,-7304,2670,-801,161,13,-37,25,-12,6,-2,1],[186094,-32075,4365,-104,-809,564,-326,159,-70,28,-10,3,-1]],2309270617087896,641813054241301,3292274557730900⟩,⟨⟨541,459,208⟩,⟨986,-1024,1024⟩,⟨1024,200,277⟩⟩⟩
set_option maxRecDepth 100000 in
def fsB_11 : Sf := ⟨⟨(2 : ℤ) ^ 47 * pk2 280 137 [[503735273913093828,-15329778175928838,2221084402283916,317935499971891,-167045846564165,64754129089449,-22362589523966,7104861146217,-2010640710300,470055784585,-62800017023,-18431726567,20981686061,-11982521052,5425861980,-2107636960,706182408,-193250106,33275902,5153972,-8826224,5645584,-2725299,1088388,-390396,135670,-27700,-10133,6920,-810,440,-480,255,-105,36,-10,1],[-33392770241,7883698517,1850057094,-788769804,434348806,-187764405,69885695,-23693925,6805328,-1362136,-47300,248575,-177084,92070,-40188,15131,-4786,1112,-48,-148,120,-66,30,-12,4,-1],[9288,5025,-1993,942,-382,131,-37,6,2,-2,1,-1]],(2 : ℤ) ^ 47 * pk2 280 137 [[474158806511097026,-29480559874704254,3568304395947150,692858309578947,-205131462412616,76053906589195,-25706256802165,7347918982652,-1891027160189,379694764625,-21734943813,-31846879735,23837183463,-11865814778,4866191290,-1708912485,499287213,-103307856,-51157,15567058,-11865764,6122591,-1910596,461171,-630029,350780,169805,-102555,-57553,18471,-1589,-1368,971,-445,169,-55,14,-2,0,1],[-54603814794,25870972585,-4429425368,623336905,80626776,-134582796,87587585,-44095038,19145735,-7336887,2432025,-643208,89622,37062,-42408,25800,-12441,5114,-1796,506,-83,-22,31,-20,10,-4,2],[29906,-7653,-320,1139,-728,377,-169,66,-23,6,-1]],(2 : ℤ) ^ 47 * pk2 280 137 [[414498127957707435,-32921020015731199,3823151613605994,815724378730454,-265150742714341,106503956349001,-38082633947651,11692322303941,-3270627986231,749281178441,-89506936568,-35588913127,35996994582,-19913639711,8814929013,-3345899637,1087631214,-281974602,40119873,13582813,-16258631,9655483,-4136488,1539477,-798183,314094,69908,-53500,-26724,4602,1229,-1310,684,-284,101,-30,6,0,-1],[-66916799931,20215844108,1200581328,-869118085,584068205,-290188095,121922914,-46460974,15675930,-4394567,806421,95157,-199591,133762,-67800,29055,-10724,3288,-705,-14,128,-95,50,-22,8,-3,1],[24194,5250,-3884,1951,-837,325,-108,28,-3,-2,2,-1,1]],16761537278459773,5648158223820798,24329739328825824⟩,⟨⟨-533,-486,191⟩,⟨-775,1024,1024⟩,⟨-1024,-46,218⟩⟩⟩
set_option maxRecDepth 100000 in
def fsB_12 : Sf := ⟨⟨(2 : ℤ) ^ 51 * pk2 280 137 [[33102944614748456,-564861363037780,83493067691962,14732872200564,-8703268052003,3154037400415,-1061251331842,348343133943,-102568717927,25504349324,-4152624631,-551527622,954717777,-593185096,283432164,-115795268,41249071,-12446858,2767096,-120100,-300675,245019,-171075,81917,-1840,-6793,-11740,5181,3445,-1259,147,27,-27,14,-6,2,-1],[-1888199472,-547184224,597047403,-130214319,49015902,-16114351,3575214,-341129,-303595,282746,-160632,74124,-29338,9862,-2581,312,194,-199,118,-56,23,-8,2],[-559,1435,-214,-21,29,-19,10,-5,2,-1]],(2 : ℤ) ^ 51 * pk2 280 137 [[25217710999336423,-2457948820399843,335513921210714,57367252180110,-27343080005927,10866514653053,-3816335117246,1212369887826,-347581554385,83006238655,-11674430707,-2965614410,3630903221,-2120596974,976821469,-386194506,132340994,-37614014,7269827,441894,-1460822,988722,-466180,195099,-95488,33070,4517,-3497,-2456,169,440,-236,79,-22,5],[-4916406771,1856957391,149599349,-230464988,107451029,-40865792,14870222,-4730645,1199243,-148406,-81462,85100,-50637,24149,-9852,3435,-957,150,47,-61,39,-19,8,-3,1],[2313,625,-1015,452,-120,23,1,-5,4,-2,1]],(2 : ℤ) ^ 51 * pk2 280 137 [[25171112682511187,-2373094039838569,199501794894816,82463038585405,-22192882741159,8149329914284,-2921588619268,918634275184,-268547103120,66810622226,-10606778930,-1563453447,2525032231,-1548816431,733066610,-296600585,104389845,-30931123,6633761,-116082,-907495,677245,-378559,175909,-50394,6276,-7361,5007,1309,-1633,549,-76,-8,11,-6,3,-1],[-5621212951,165768829,1027894371,-298941214,101164804,-34753721,10192117,-2211545,64186,300283,-233610,125810,-56176,21567,-6974,1687,-115,-195,167,-94,43,-17,6,-1],[497,2696,-951,128,26,-27,17,-9,4,-1]],138918636786739349,51111537204359389,211676013117827709⟩,⟨⟨498,564,187⟩,⟨638,-1024,1024⟩,⟨1024,-79,186⟩⟩⟩
set_option maxRecDepth 100000 in
def fsB_13 : Sf := ⟨⟨pk2 280 137 [[81129638414611088822774816511962,-5057452998577000485,1304203869948084498,-614547050849058789,-412013502491337083,413654054061385048,-613769061298379367,272254526478683319,-340015009113198417,-58641984482561376,-647100139816156482,221206574956592594,3953834336271725479,-2888654210310223888,-18760354889067839602,13603686573417362895,53573054744025066313,-35316043938873463410,-109164064551585452582,69606246342214472769,159282061052764889093,-100136775236465312851,-160893765537216562574,101212501293779670385,110006644226382559172,-70165536595622760212,-46074794693030357343,31639284103558529989,9633703502816571649,-7479317072024488953,336369876004664416,475836308694983257,-237365927049813753,90071987496352557,-33071908928060683,9818079562146832,-4564946255435437,171307132817272,-83986888359466,16893768001253,2227732919758,-3520533466329,2055727363439,-920706493159,349173884630,-112784551068,27748500126,-2282848295,-2125085105,1406834117,-825283382,643685353,-335420490,25046887,47211134],[-131356529578144730,-349968507659297092,90660076303868952,264272483209434910,88488728279294262,-690755683910471370,-352167070142807580,-91656767351682880,-295157569779539340,-164876894387888537,356991670218716856,316885924215017005,452855414470468753,633709948208159387,323732797698141895,382203855437154225,-169969663007440461,-197025909638496134,-672192332881437386,388427949130936156,455612744484854468,-49984703767625572,-24081229587045060,16251561489575136,-5487136165885036,1581703345915385,-571624638200458,171661786985615,-29057307562497,1997214070926,1302239553725,-1973997062182,1357568371532,-688525654760,299862761525,-115672829687,37970607504,-10619938722,1713244745,478526555,-571863198,341518465,-178548597,85229106,-25212346,2137320,-1999865,2146881,-64177,-502322,229410,-56242,8756,-1002,-26],[-3966627335671214434,5567377837068245899,-1290950752142672957,695320894729315244,-188945006430679775,-28609469009228372,51256591800192376,-39810956352418503,21979510214127458,-11573619411046786,3298279686269213,-1498098021847645,397819717950487,-28172996167800,-52701051543526,47600591120919,-28202545217363,13428511262100,-5686724495680,2130116321092,-350431405451,-133291692643,116354760922,-58866918604,28296211742,-12365349805,4500450642,-1366538632,306459957,-3834069,-47355571,35195741,-18798967,8427937,-3221025,1085636,-275339,8936,4621,-1364,16490,-8987,2630,-498,6,-58,-52,-55,-73,-65,-68,-64,-65,-72,-56],[-1254561203914,-190249863151,2148126277007,-855338806442,-72421437139,159065509961,-117475063702,71034982426,-36191758815,15496302726,-6360759412,1830965354,-234416756,-128993096,173399781,-122249435,67806413,-31842032,13127949,-4701380,867313,307298,-318153,216059,-117322,51391,-19068,5576,-1049,-386,322,-315,79,-114,-35,-68,-59,-69,-65,-49,-52,-69,-55,-70,-64,-73,-72,-65,-70,-63,-73,-55,-73,-72,-65]],pk2 280 137 [[54513434573196010869587366515358,-6949511505839606921132285927017,885952569900240281496821769230,214450767020383644817608968315,-89367100696145081735166728313,27809589131780197934830358320,-8519129508893443232551708608,2708597898092702882106295655,-806676376151245051953890579,202711307547276578391545252,-33224742335708590492302799,-4097518236617026170424037,7344854272111767609621298,-4561549479151818847471105,2171972322860262092146055,-883102299801812081510772,312592749777055998705881,-93517475650471259218177,20625532606122247518361,-768946349617902926048,-2600985307574996564587,1971965753283125194821,-1019800828392792948777,485523820515827051431,-212491271881551334874,45028873781171090012,9208704052077660518,4121551314094192249,-8119305379617974692,-615029773619579006,2612260822727228107,-915512292666263108,85915099999729516,45825178194466071,-28216916517733985,13164787273587898,-3647697107596082,748563420275566,-82139852345827,-2791953284970,7227159361570,-6184726342979,3714090458368,-1785205918427,731109899052,-261520282751,79285234560,-17091806057,11913052,2337047822,-1538320796,913770251,-574263193,243695912,-22322734],[-15323992337990768412721760,2965033338811778246340947,1654190545016739124991990,-700065579111467164390139,258595183569420127260204,-94161975617501438146241,34988961296832505617293,-11700236512199989591429,3162389984392650222214,-489907337350171068424,-143206817206294173854,187966841308477364042,-118957030729036214396,58974532423801107643,-25264685429325674952,9197356537563650095,-2888031802138870271,670879059498367290,92497077143366031,-19072558062041645,-57032649512961587,-112311031648874317,58602461165414008,-8825352082460884,-2703551959596520,1709167024692346,-527078615318996,126029573039874,-18013731792861,1102710344056,-600992935570,-34852379406,395925011318,-359654924094,223675025911,-118062500040,54105089872,-21656568894,7344326623,-1799576444,84145427,240148406,-206653582,128984297,-61895376,20111065,-5407206,2769258,-1299698,40167,324665,-215243,78552,-18549,2360],[3855640712577243034,4275961360013865607,-3365204737274994405,1507542317574763003,-638478051369341121,252781727595380329,-71683342194531209,7710056597175237,8323320415075086,-5591085375154556,3523157431664577,-1997842578948629,1022832144916393,-430402102555327,142002329468151,-31104949511427,-1953309621225,7550850825151,-5277486170116,2728071120521,-1551576772422,650305324704,-139686677227,-5392972494,19668637484,-12558355491,6526897499,-2923672092,1108550569,-343521600,70659912,5826684,-16840937,11978454,-6292487,2775173,-1037854,296298,-60296,8802,9726,-13079,8179,-3262,799,-153,-39,2,-31,-8,-22,-15,-17,-17,-26],[-191459331114,-1571483779900,2976541915255,-2814742939731,1495489149309,-457126362811,43107453978,57896000701,-59072351603,37768105279,-19655843542,8640215983,-3156988120,901447359,-119541153,-86056364,98771569,-65805612,34988107,-16290883,6607760,-1850741,160813,192985,-176991,107213,-52772,21611,-7230,1737,-147,-256,186,-142,28,-40,-19,-16,-19,-32,-30,-17,-27,-17,-17,-17,-14,-19,-17,-16,-17,-27,-17,-14,-19]],pk2 280 137 [[62635576872899490601076896290589,-5447879715546619742100449703727,113341304022361648481819602978,259041989153751907319172998776,-28684215518306381138237589653,7493931609568123808097775074,-3509836097820615254745765378,1173859683901209707550961912,-352071383441117476386312263,93798242947331934547687702,-18568690978123418530936694,431781554190985375284874,2170604195070578428908692,-1562946370973929425294877,789300406091036593971299,-333446782377233219327109,122369017691072845518059,-38405971698818091762668,9238738404010609306407,-885286562656100066082,-541425015027029507912,516845585993968590740,-529538538189436837618,315573851144161354404,32919268282402210417,-78469793410534606284,-40787311320060884241,45427867259305282911,3515670447353713154,-10648461478613608379,2517527706535292996,322667634868838542,-379544301923614352,148210619626513489,-50859108429449882,17362500171815333,-6199395069545628,310459500222370,-66735889640767,8304060528477,5793385864685,-7000631497880,3880240810569,-1665359577509,618817999316,-198215435132,48702166675,-3620212576,-4352219617,2743316211,-1404111604,1126107927,-687619127,107356769,92529020],[-12012825364081630364352821,-238687568655956539825194,1740694010129845104641938,-147677778470409470637824,67563032024842439887884,-41480906792579573680058,15293580797011199639367,-5113348226121020234989,1485626881370972111188,-297214773570345321401,-13683299927192856480,58243651926711574217,-40840272941770919060,22257574232766562391,-9310830566144266634,4015012464641156191,-1435093106780849409,104844379008546237,-725134635366233538,529866657186149116,448442540119749917,-165596542842529941,861266141544873,23413944893659048,-9885475082011240,2524436526703132,-748405875010661,216712844416933,-32828146876262,-833610973225,3218163767852,-3012137272102,1926276599515,-1014536110524,465686466690,-190006493175,67991697679,-21302873215,4736069753,54302217,-757139397,539902563,-308873347,161919944,-56942725,8295288,-3555320,4366618,-977654,-718722,528476,-168351,30103,-2964,-90],[-4427350854599094469,10880088755517978050,-2885467762974544221,1319623883731359951,-521586499670388833,79924864742178683,36585714594651776,-47132618159832228,31037894258778866,-15541856913187846,5412030488657859,-2660074795646875,935166240212137,-215191433536309,-10797165047258,48182136807862,-36455943404659,20040539891756,-9005327600700,3642124928630,-1262128154407,82065863615,151117708103,-86993097711,40785523139,-19150858014,7916651265,-2733070720,746232925,-107420473,-44403131,50619843,-31138956,15304081,-6369167,2337250,-692142,94863,-8604,5853,23637,-18340,6976,-1565,78,-84,-87,-72,-100,-80,-91,-84,-87,-93,-85],[-547506720584,-103801736630,3700168522519,-2655004818973,625264946452,65078816909,-149322714222,113358646426,-68276926020,34588645607,-15689147989,5639824567,-1472110593,150565568,181360650,-188776566,123380590,-64740853,29461530,-12110300,3505447,-81970,-409657,339221,-208553,102959,-42219,14097,-3560,40,362,-488,158,-188,-41,-97,-89,-91,-87,-82,-83,-94,-84,-93,-84,-94,-94,-86,-93,-84,-94,-84,-94,-94,-86]],521649856199402482,200920680506147486,784514950641165800⟩,⟨⟨-446,-628,195⟩,⟨-635,1024,1024⟩,⟨-1024,81,191⟩⟩⟩
set_option maxRecDepth 100000 in
def stB_13 : St := fsB_13.out
set_option maxRecDepth 100000 in
def dtB_0 : List SF := [
⟨pk2 280 137 [[1856393168869,44224085467,17358071440,-9547179534,2549483047,-805899124,220001525,-39628407,-1383486,6354751,-4240671,2059647,-836050,289137,-81001,14142,2311,-3911,2503,-1220,504,-176,46,-5,-1,1,-2,2]],⟨⟨-447,-586,205⟩,⟨-704,1024,1024⟩,⟨-1024,5,218⟩⟩,3346151,1930687,6118800,43⟩,
⟨pk2 280 137 [[1657008971141,39474238318,15493743771,-8521773514,2275658169,-719342271,196372464,-35372155,-1234894,5672225,-3785206,1838433,-746255,258082,-72301,12623,2063,-3491,2234,-1089,450,-158,41,-5,-1,1,-2,1]],⟨⟨435,588,211⟩,⟨724,-1024,1024⟩,⟨1024,19,229⟩⟩,10228531,5909633,18660537,32⟩,
⟨pk2 280 137 [[1481692670610,35297750714,13854461253,-7620145440,2034887010,-643233796,175595694,-31629679,-1104239,5072087,-3384720,1643921,-667299,230776,-64651,11288,1845,-3122,1998,-974,402,-141,36,-4,-1,1,-2,1]],⟨⟨425,584,219⟩,⟨751,-1024,1024⟩,⟨1024,50,242⟩⟩,21741109,12628906,39225576,29⟩,
⟨pk2 280 137 [[1296916774366,30895911079,12126727462,-6669867943,1781124486,-563018713,153697866,-27685270,-966534,4439568,-2962625,1438915,-584083,201997,-56589,9880,1615,-2732,1749,-853,352,-123,32,-4,0,1,-2,1]],⟨⟨-418,-574,228⟩,⟨-785,1024,1024⟩,⟨-1024,-86,259⟩⟩,39141411,22778039,69148697,27⟩]
set_option maxRecDepth 100000 in
def dtB_1 : List SF := [
⟨pk2 280 137 [[1174634928948,27982841330,10983339819,-6040988915,1613188352,-509933605,139206220,-25074921,-875403,4020976,-2683289,1303244,-529011,182952,-51253,8948,1462,-2475,1584,-772,319,-112,29,-3,0,1,-1,1]],⟨⟨-414,-558,238⟩,⟨-826,1024,1024⟩,⟨-1024,-128,279⟩⟩,72622644,39673159,118470227,25⟩,
⟨pk2 280 137 [[1059512519146,25240327850,9906895967,-5448929897,1455084650,-459956557,125563040,-22617404,-789607,3626893,-2420308,1175517,-477165,165021,-46230,8071,1319,-2232,1429,-697,288,-101,26,-3,0,1,-1,1]],⟨⟨412,537,251⟩,⟨876,-1024,1024⟩,⟨1024,176,302⟩⟩,121768591,67168636,196051428,25⟩,
⟨pk2 280 137 [[933166560676,22230440419,8725507127,-4799149684,1281567055,-405107133,110589755,-19920298,-695447,3194389,-2131689,1035338,-420263,145342,-40717,7109,1162,-1966,1258,-613,253,-89,23,-3,0,1,-1,1]],⟨⟨413,514,267⟩,⟨937,-1024,1024⟩,⟨1024,231,330⟩⟩,205235694,113350888,324646003,23⟩,
⟨pk2 280 137 [[862292025091,20542025717,8062799855,-4434651513,1184231302,-374339014,102190400,-18407340,-642628,2951773,-1969786,956703,-388344,134304,-37625,6569,1074,-1817,1163,-567,234,-82,21,-2,0,1,-1,1]],⟨⟨414,491,286⟩,⟨1012,-1024,1024⟩,⟨1024,294,362⟩⟩,354007543,189582844,530427178,23⟩]
set_option maxRecDepth 100000 in
def dtB_2 : List SF := [
⟨pk2 280 137 [[762157147058,18156553997,7126495846,-3919671349,1046710771,-330868367,90323396,-16269761,-568001,2608994,-1741042,845605,-343247,118707,-33256,5806,949,-1606,1028,-501,207,-72,19,-2,0,1,-1,1]],⟨⟨386,470,309⟩,⟨1024,-1024,1024⟩,⟨950,367,399⟩⟩,639613033,322871586,878516253,23⟩,
⟨pk2 280 137 [[707342116884,16850718240,6613951830,-3637765046,971430387,-307072016,83827255,-15099625,-527150,2421353,-1615824,784788,-318560,110170,-30864,5389,881,-1490,954,-465,192,-67,17,-2,0,1,-1,1]],⟨⟨-353,-452,337⟩,⟨-1024,1024,1024⟩,⟨-864,-449,439⟩⟩,1175761745,576314735,1453829861,24⟩,
⟨pk2 280 137 [[633594596930,15093861622,5924380924,-3258491504,870149013,-275056674,75087422,-13525338,-472190,2168903,-1447358,702966,-285347,98683,-27646,4827,789,-1335,854,-417,172,-60,16,-2,0,0,-1,1]],⟨⟨-320,-439,370⟩,⟨-1024,1024,1024⟩,⟨-780,-540,483⟩⟩,2184066414,1028087220,2420672943,23⟩,
⟨pk2 280 137 [[590629219554,14070315234,5522636239,-3037526367,811142385,-256404505,69995587,-12608156,-440169,2021825,-1349210,655296,-265997,91992,-25771,4499,735,-1244,796,-388,160,-56,14,-2,0,0,-1]],⟨⟨289,433,405⟩,⟨1024,-1024,1024⟩,⟨704,637,526⟩⟩,3964443205,1783609462,3843864102,23⟩]
set_option maxRecDepth 100000 in
def dtB_3 : List SF := [
⟨pk2 280 137 [[545748736310,13001146073,5102984493,-2806712098,749505640,-236920948,64676792,-11650093,-406722,1868191,-1246687,605502,-245785,85001,-23813,4158,679,-1150,736,-359,148,-52,13,-2,0,0,-1]],⟨⟨-262,-431,441⟩,⟨-1024,1024,1024⟩,⟨-637,-738,568⟩⟩,7165256643,3041455265,5985655530,23⟩,
⟨pk2 280 137 [[507123229174,12080986617,4741819453,-2608066328,696459186,-220152807,60099275,-10825555,-377936,1735970,-1158452,562648,-228389,78985,-22128,3863,631,-1068,684,-333,138,-48,12,-1,0,0,-1]],⟨⟨240,435,474⟩,⟨1024,-1024,1024⟩,⟨579,839,606⟩⟩,12599370387,5051786073,9186822932,23⟩,
⟨pk2 280 137 [[481960041407,11481534419,4506532867,-2478655449,661901248,-209228940,57117181,-10288396,-359183,1649832,-1100970,534729,-217057,75066,-21030,3672,600,-1015,650,-317,131,-46,12,-1,0,0,-1]],⟨⟨-222,-441,505⟩,⟨-1024,1024,1024⟩,⟨-530,-938,641⟩⟩,21678047869,8131213698,13975618473,23⟩,
⟨pk2 280 137 [[457824783295,10906570162,4280857864,-2354531074,628755020,-198751319,54256906,-9773181,-341196,1567213,-1045837,507951,-206187,71307,-19976,3488,570,-965,617,-301,124,-44,11,-1,0,0,-1]],⟨⟨208,445,534⟩,⟨1024,-1015,1024⟩,⟨489,1024,675⟩⟩,36552912298,12810895777,21244837847,23⟩]
set_option maxRecDepth 100000 in
def dtB_4 : List SF := [
⟨pk2 280 137 [[441182483805,10510107556,4125245234,-2268941974,605899268,-191526549,52284624,-9417918,-328793,1510243,-1007820,489487,-198692,68715,-19250,3361,549,-929,595,-290,120,-42,11,-1,0,0,-1]],⟨⟨198,417,560⟩,⟨1024,-936,1024⟩,⟨455,1024,708⟩⟩,61304971551,21357067801,32826037693,23⟩,
⟨pk2 280 137 [[426948261175,10171011566,3992149154,-2195737288,586350657,-185347175,50597724,-9114060,-318185,1461517,-975304,473694,-192281,66498,-18629,3253,532,-900,576,-281,116,-41,10,-1,0,0,-1]],⟨⟨-190,-396,584⟩,⟨-1024,874,1024⟩,⟨-429,-1024,741⟩⟩,102368811941,35525154195,50672323462,23⟩,
⟨pk2 280 137 [[424467244331,10111907330,3968950584,-2182977753,582943345,-184270114,50303698,-9061098,-316336,1453024,-969636,470942,-191164,66112,-18521,3234,528,-894,572,-279,115,-40,10,-1,0,0,-1]],⟨⟨185,379,608⟩,⟨1024,-827,1024⟩,⟨408,1024,774⟩⟩,173132775513,61268933494,79760065637,22⟩,
⟨pk2 280 137 [[420906545307,10027082272,3935656522,-2164665558,578053248,-182724340,49881719,-8985088,-313683,1440835,-961502,466991,-189560,65557,-18366,3206,524,-887,568,-277,114,-40,10,-1,0,0,-1]],⟨⟨181,366,631⟩,⟨1024,-792,1024⟩,⟨392,1024,808⟩⟩,285533535734,100628247304,123391306632,21⟩]
set_option maxRecDepth 100000 in
def dtB_5 : List SF := [
⟨pk2 280 137 [[422883770580,10074184891,3954144426,-2174834161,580768677,-183582695,50116040,-9027296,-315156,1447603,-966019,469185,-190451,65865,-18452,3222,526,-891,570,-278,115,-40,10,-1,0,0,-1]],⟨⟨-179,-355,653⟩,⟨-1024,767,1024⟩,⟨-381,-1024,841⟩⟩,468339977457,160226938256,188089489622,20⟩,
⟨pk2 280 137 [[435393644502,10372202435,4071117106,-2239170754,597949149,-189013493,51598588,-9294344,-324479,1490427,-994596,483064,-196085,67813,-18998,3317,542,-917,587,-286,118,-41,11,-1,0,0,-1]],⟨⟨-179,-348,674⟩,⟨-1024,751,1024⟩,⟨-373,-1024,875⟩⟩,720850627642,245139097613,277526471014,19⟩,
⟨pk2 280 137 [[445337525415,10609091391,4164096653,-2290310792,611605607,-193330340,52777039,-9506616,-331890,1524467,-1017311,494097,-200563,69362,-19432,3393,554,-938,600,-293,121,-42,11,-1,0,0,-1]],⟨⟨-179,-343,694⟩,⟨-1024,744,1024⟩,⟨-369,-1024,906⟩⟩,1063355830683,353862213533,388369668861,18⟩,
⟨pk2 280 137 [[467387323290,11134374592,4370271710,-2403709927,641887762,-202902618,55390165,-9977313,-348323,1599947,-1067681,518561,-210494,72796,-20394,3561,582,-985,630,-307,127,-44,11,-1,0,0,-1]],⟨⟨-182,-340,709⟩,⟨-1024,744,1024⟩,⟨-369,-1024,935⟩⟩,1540755689159,493974604662,537459566066,18⟩]
set_option maxRecDepth 100000 in
def dtB_6 : List SF := [
⟨pk2 280 137 [[486052179463,11579019728,4544796111,-2499700763,667521198,-211005423,57602141,-10375751,-362233,1663840,-1110318,539269,-218900,75704,-21208,3703,605,-1024,655,-320,132,-46,12,-1,0,0,-1]],⟨⟨-185,-341,721⟩,⟨-1024,752,1024⟩,⟨-372,-1024,958⟩⟩,2162105049890,674105424483,729801389679,17⟩,
⟨pk2 280 137 [[522187219227,12439849812,4882674214,-2685538396,717147361,-226692400,61884512,-11147126,-389163,1787536,-1192864,579361,-235173,81332,-22785,3978,650,-1100,704,-343,142,-50,13,-1,0,0,-1]],⟨⟨-190,-345,725⟩,⟨-1024,768,1024⟩,⟨-378,-1024,975⟩⟩,3009251807907,903998240537,1003006284929,16⟩,
⟨pk2 280 137 [[559385801135,13326016220,5230496891,-2876845682,768234144,-242841083,66292923,-11941203,-416885,1914873,-1277839,620632,-251926,87125,-24408,4261,696,-1179,754,-368,152,-53,14,-2,0,0,-1]],⟨⟨-197,-352,722⟩,⟨-1024,793,1024⟩,⟨-387,-1024,982⟩⟩,4120279169843,1194060900838,1394987192290,15⟩,
⟨pk2 280 137 [[592244733816,14108800961,5537741989,-3045834739,813361056,-257105833,70187042,-12642643,-441373,2027355,-1352900,657089,-266725,92243,-25842,4512,737,-1248,799,-389,161,-56,15,-2,0,0,-1]],⟨⟨-206,-364,709⟩,⟨-1024,828,1024⟩,⟨-400,-1024,980⟩⟩,5639793687178,1579724364108,1994989878491,14⟩]
set_option maxRecDepth 100000 in
def dtB_7 : List SF := [
⟨pk2 280 137 [[649557949549,15474149958,6073645110,-3340588872,892072330,-281986699,76979242,-13866107,-484086,2223548,-1483824,720677,-292536,101170,-28342,4948,809,-1369,876,-427,176,-62,16,-2,0,0,-1,1]],⟨⟨-217,-380,685⟩,⟨-1024,875,1024⟩,⟨-417,-1024,965⟩⟩,7804992961606,2090262909224,2940109726089,13⟩,
⟨pk2 280 137 [[697141344880,16607709474,6518570242,-3585303853,957421127,-302643647,82618360,-14881870,-519548,2386434,-1592522,773470,-313966,108581,-30419,5311,868,-1469,940,-458,189,-66,17,-2,0,1,-1,1]],⟨⟨231,402,649⟩,⟨1024,-936,1024⟩,⟨438,1024,936⟩⟩,10779209517561,2758447622341,4567691152072,12⟩,
⟨pk2 280 137 [[776588024521,18500334813,7261430733,-3993887404,1066529459,-337133113,92033602,-16577817,-578756,2658394,-1774007,861616,-349746,120955,-33885,5916,967,-1636,1047,-511,211,-74,19,-2,0,1,-1,1]],⟨⟨-249,-434,600⟩,⟨-1024,1018,1024⟩,⟨-464,-1024,892⟩⟩,15766088820799,3770425949589,7810213122987,12⟩,
⟨pk2 280 137 [[834904516674,19889584449,7806714918,-4293801253,1146618586,-362449523,98944701,-17822699,-622217,2858021,-1907223,926317,-376010,130038,-36430,6360,1039,-1759,1126,-549,227,-79,20,-2,0,1,-1,1]],⟨⟨274,434,532⟩,⟨1024,-1024,1024⟩,⟨500,919,822⟩⟩,27093034176893,6109875614222,16477608487631,14⟩]
set_option maxRecDepth 100000 in
def dtB_8 : List SF := [
⟨pk2 280 137 [[937724133840,22339013596,8768122389,-4822588668,1287826211,-407085671,111129874,-20017588,-698844,3209990,-2142100,1040394,-422316,146052,-40916,7144,1167,-1976,1264,-616,255,-89,23,-3,0,1,-1,1]],⟨⟨323,436,410⟩,⟨1024,-1024,1024⟩,⟨571,736,673⟩⟩,101427750546334,14792914168933,86771044266371,36⟩,
⟨pk2 280 137 [[1023861327410,24391024277,9573542051,-5265580630,1406122981,-444479629,121338010,-21856358,-763038,3504852,-2338868,1135963,-461109,159468,-44675,7800,1275,-2157,1380,-673,278,-97,25,-3,0,1,-1,1]],⟨⟨406,444,275⟩,⟨1024,-1024,1024⟩,⟨720,487,449⟩⟩,246758885977435,38538771450622,240267146257900,17⟩,
⟨pk2 280 137 [[1122053353021,26730212228,10491679558,-5770568966,1540975290,-487106842,132974767,-23952462,-836216,3840981,-2563174,1244906,-505331,174762,-48959,8548,1397,-2364,1513,-738,305,-107,28,-3,0,1,-1,1]],⟨⟨-438,-446,249⟩,⟨-1024,1024,1024⟩,⟨-791,-409,391⟩⟩,332636006043700,63326949960494,354664113639682,16⟩,
⟨pk2 280 137 [[1263144396905,30091365721,11810941264,-6496181163,1734743092,-548357417,149695495,-26964331,-941365,4323959,-2885477,1401445,-568873,196737,-55115,9623,1573,-2661,1703,-830,343,-120,31,-4,0,1,-2,1]],⟨⟨463,448,236⟩,⟨1024,-1024,1024⟩,⟨849,356,357⟩⟩,428586329881438,82417776555560,495647717751201,20⟩]
set_option maxRecDepth 100000 in
def dtB_9 : List SF := [
⟨pk2 280 137 [[1396224669280,33261681922,13055298824,-7180595044,1917509277,-606130348,165466864,-29805195,-1040544,4779516,-3189480,1549096,-628807,217465,-60922,10637,1738,-2942,1883,-918,379,-133,34,-4,0,1,-2,1]],⟨⟨-486,-450,227⟩,⟨-1024,1024,1024⟩,⟨-902,-312,332⟩⟩,581827941520475,124828486371594,721903809660379,20⟩,
⟨pk2 280 137 [[1536688027909,36607882329,14368691405,-7902979141,2110415046,-667108432,182113205,-32803665,-1145225,5260346,-3510349,1704938,-692067,239342,-67051,11707,1913,-3238,2072,-1010,417,-146,38,-4,-1,1,-2,1]],⟨⟨510,453,220⟩,⟨1024,-1024,1024⟩,⟨954,273,312⟩⟩,787195110837895,182596959448705,1038590450403744,21⟩,
⟨pk2 280 137 [[1715679500492,40871922035,16042338356,-8823508128,2356233514,-744812376,203325520,-36624594,-1278619,5873064,-3919230,1903527,-772678,267220,-74861,13070,2136,-3615,2313,-1128,466,-163,42,-5,-1,1,-2,1]],⟨⟨535,455,213⟩,⟨1024,-1024,1024⟩,⟨1007,237,294⟩⟩,1076672560171410,274540825406260,1511124151875871,23⟩,
⟨pk2 280 137 [[1911508116419,45537066032,17873419812,-9830628272,2625175323,-829825676,226533208,-40804945,-1424561,6543419,-4366573,2120797,-860871,297721,-83406,14562,2380,-4027,2577,-1257,519,-182,47,-5,-1,1,-2,2]],⟨⟨541,459,208⟩,⟨986,-1024,1024⟩,⟨1024,200,277⟩⟩,1581542807007705,438973477231141,2254196122636362,24⟩]
set_option maxRecDepth 100000 in
def dtB_10 : List SF := [
⟨pk2 280 137 [[2156856334909,51381895007,20167530766,-11092421048,2962125024,-936336472,255609475,-46042391,-1607408,7383288,-4927037,2393008,-971367,335934,-94111,16431,2685,-4544,2908,-1418,585,-205,53,-6,-1,2,-3,2]],⟨⟨539,463,203⟩,⟨932,-1024,1024⟩,⟨1024,163,261⟩⟩,2396137799290970,706100585531338,3418363744019121,26⟩,
⟨pk2 280 137 [[2402023455819,57222409770,22459948380,-12353282464,3298826014,-1042768650,284664279,-51275972,-1790120,8222537,-5487087,2665018,-1081781,374119,-104808,18299,2990,-5061,3239,-1579,652,-228,59,-7,-1,2,-3,2]],⟨⟨-538,-468,198⟩,⟨-878,1024,1024⟩,⟨-1024,-125,246⟩⟩,3737946805522714,1137981077430489,5353670955970775,28⟩,
⟨pk2 280 137 [[2653381792790,63210415309,24810256517,-13645984468,3644029729,-1151888565,314452806,-56641716,-1977446,9082980,-6061280,2943897,-1194983,413269,-115776,20214,3303,-5590,3578,-1744,720,-252,65,-7,-1,2,-3,2]],⟨⟨536,476,194⟩,⟨826,-1024,1024⟩,⟨1024,86,232⟩⟩,6007403733386906,1899257212652141,8664776375666473,30⟩,
⟨pk2 280 137 [[2981614286131,71029762030,27879370950,-15334039884,4094808795,-1294381159,353351704,-63648491,-2222063,10206576,-6811081,3308068,-1342807,464392,-130098,22714,3712,-6282,4020,-1960,809,-283,73,-8,-1,2,-4,2,-1]],⟨⟨-533,-486,191⟩,⟨-775,1024,1024⟩,⟨-1024,-46,218⟩⟩,9964139840528669,3354071979534576,14459718723215487,33⟩]
set_option maxRecDepth 100000 in
def dtB_11 : List SF := [
⟨pk2 280 137 [[3267522505543,77840835107,30552735290,-16804427271,4487461693,-1418499900,387234744,-69751771,-2435138,11185288,-7464199,3625280,-1471569,508923,-142573,24892,4068,-6884,4406,-2148,887,-311,80,-9,-1,2,-4,3,-1]],⟨⟨-529,-500,188⟩,⟨-727,1024,1024⟩,⟨-1024,-6,206⟩⟩,17269648058202650,6708073186505148,25422036302166122,33⟩,
⟨pk2 280 137 [[3430352128261,81719857758,32075262021,-17641838046,4711084237,-1489187647,406531715,-73227694,-2556487,11742682,-7836160,3805937,-1544902,534284,-149678,26133,4271,-7227,4625,-2255,931,-326,84,-10,-1,3,-4,3,-1]],⟨⟨-522,-519,186⟩,⟨-686,1024,1024⟩,⟨-1024,31,196⟩⟩,29944209270035051,11436358586542553,44761054822756033,35⟩,
⟨pk2 280 137 [[3046489059945,72575246893,28485977879,-15667682091,4183904757,-1322544656,361040027,-65033373,-2270411,10428653,-6959279,3380045,-1372024,474496,-132929,23208,3793,-6418,4108,-2003,827,-290,75,-9,-1,2,-4,3,-1]],⟨⟨511,541,186⟩,⟨656,-1024,1024⟩,⟨1024,-60,189⟩⟩,52992128771592612,19790451185825309,80828826781144676,31⟩,
⟨pk2 280 137 [[2691740055765,64124208318,25168922709,-13843255838,3696709163,-1168540689,318998651,-57460549,-2006033,9214287,-6148904,2986455,-1212259,419243,-117450,20506,3351,-5671,3629,-1770,731,-256,66,-8,-1,2,-3,2]],⟨⟨498,564,187⟩,⟨638,-1024,1024⟩,⟨1024,-79,186⟩⟩,89340262360431658,32831051064287493,136096737387033563,28⟩]
set_option maxRecDepth 100000 in
def dtB_12 : List SF := [
⟨pk2 280 137 [[2384242334927,56798817493,22293687282,-12261836559,3274406259,-1035049493,282557035,-50896398,-1776869,8161669,-5446469,2645290,-1073773,371350,-104033,18163,2968,-5023,3215,-1567,647,-227,58,-7,-1,2,-3,2]],⟨⟨482,587,189⟩,⟨630,-1024,1024⟩,⟨1024,-88,185⟩⟩,139402827486358740,52802468994957760,217330262385121567,27⟩,
⟨pk2 280 137 [[2118980289259,50479589662,19813373512,-10897629657,2910107845,-919893688,251120777,-45233852,-1579181,7253632,-4840515,2350985,-954309,330035,-92458,16143,2638,-4464,2857,-1393,575,-201,52,-6,-1,2,-3,2]],⟨⟨465,609,191⟩,⟨629,-1024,1024⟩,⟨1024,-88,187⟩⟩,218491960774838655,83722636080381787,340166081763885364,26⟩,
⟨pk2 280 137 [[1880501068087,44798397960,17583490627,-9671163207,2582591701,-816364866,222858555,-40143035,-1401456,6437276,-4295744,2086397,-846907,292891,-82050,14326,2342,-3966,2534,-1231,511,-189,47,-1,-6,3,2,5,-7],[2397351,2650536,-2021364,635264,-257759,81162,-14911,-2092,4259,-2936,1515,-653,238,-68,11,4,-5,3,-2,1]],⟨⟨-446,-628,195⟩,⟨-635,1024,1024⟩,⟨-1024,81,191⟩⟩,346380994034617365,133413446220194416,520926182972495278,26⟩]
set_option maxRecDepth 100000 in
def runA_0 : runF fd cfgA dtA_0 fsA_0 fsA_1 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_1 : runF fd cfgA dtA_1 fsA_1 fsA_2 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_2 : runF fd cfgA dtA_2 fsA_2 fsA_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_3 : runF fd cfgA dtA_3 fsA_3 fsA_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_4 : runF fd cfgA dtA_4 fsA_4 fsA_5 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_5 : runF fd cfgA dtA_5 fsA_5 fsA_6 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_6 : runF fd cfgA dtA_6 fsA_6 fsA_7 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_7 : runF fd cfgA dtA_7 fsA_7 fsA_8 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_8 : runF fd cfgA dtA_8 fsA_8 fsA_9 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_9 : runF fd cfgA dtA_9 fsA_9 fsA_10 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_10 : runF fd cfgA dtA_10 fsA_10 fsA_11 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_11 : runF fd cfgA dtA_11 fsA_11 fsA_12 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_12 : runF fd cfgA dtA_12 fsA_12 fsA_13 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_13 : runF fd cfgA dtA_13 fsA_13 fsA_14 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_14 : runF fd cfgA dtA_14 fsA_14 fsA_15 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_15 : runF fd cfgA dtA_15 fsA_15 fsA_16 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_16 : runF fd cfgA dtA_16 fsA_16 fsA_17 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_17 : runF fd cfgA dtA_17 fsA_17 fsA_18 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_18 : runF fd cfgA dtA_18 fsA_18 fsA_19 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_19 : runF fd cfgA dtA_19 fsA_19 fsA_20 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_20 : runF fd cfgA dtA_20 fsA_20 fsA_21 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_21 : runF fd cfgA dtA_21 fsA_21 fsA_22 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_22 : runF fd cfgA dtA_22 fsA_22 fsA_23 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_23 : runF fd cfgA dtA_23 fsA_23 fsA_24 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_24 : runF fd cfgA dtA_24 fsA_24 fsA_25 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_25 : runF fd cfgA dtA_25 fsA_25 fsA_26 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runA_26 : runF fd cfgA dtA_26 fsA_26 fsA_27 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runB_0 : runF fd cfgB dtB_0 fsB_0 fsB_1 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runB_1 : runF fd cfgB dtB_1 fsB_1 fsB_2 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runB_2 : runF fd cfgB dtB_2 fsB_2 fsB_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runB_3 : runF fd cfgB dtB_3 fsB_3 fsB_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runB_4 : runF fd cfgB dtB_4 fsB_4 fsB_5 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runB_5 : runF fd cfgB dtB_5 fsB_5 fsB_6 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runB_6 : runF fd cfgB dtB_6 fsB_6 fsB_7 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runB_7 : runF fd cfgB dtB_7 fsB_7 fsB_8 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runB_8 : runF fd cfgB dtB_8 fsB_8 fsB_9 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runB_9 : runF fd cfgB dtB_9 fsB_9 fsB_10 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runB_10 : runF fd cfgB dtB_10 fsB_10 fsB_11 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runB_11 : runF fd cfgB dtB_11 fsB_11 fsB_12 = true := by decide +kernel
set_option maxRecDepth 100000 in
def runB_12 : runF fd cfgB dtB_12 fsB_12 fsB_13 = true := by decide +kernel
set_option maxRecDepth 100000 in
def kA : cfgOk cfgA = true := by decide +kernel
set_option maxRecDepth 100000 in
def iA : iniOk fd cfgA bxA stA_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem goA : Goes fd cfgA stA_0 stA_27 :=
  GoesF.goes (((((((((((((((((((((((((((goesF_of kA (by simp [dtA_0]) runA_0).trans
    (goesF_of kA (by simp [dtA_1]) runA_1)).trans
    (goesF_of kA (by simp [dtA_2]) runA_2)).trans
    (goesF_of kA (by simp [dtA_3]) runA_3)).trans
    (goesF_of kA (by simp [dtA_4]) runA_4)).trans
    (goesF_of kA (by simp [dtA_5]) runA_5)).trans
    (goesF_of kA (by simp [dtA_6]) runA_6)).trans
    (goesF_of kA (by simp [dtA_7]) runA_7)).trans
    (goesF_of kA (by simp [dtA_8]) runA_8)).trans
    (goesF_of kA (by simp [dtA_9]) runA_9)).trans
    (goesF_of kA (by simp [dtA_10]) runA_10)).trans
    (goesF_of kA (by simp [dtA_11]) runA_11)).trans
    (goesF_of kA (by simp [dtA_12]) runA_12)).trans
    (goesF_of kA (by simp [dtA_13]) runA_13)).trans
    (goesF_of kA (by simp [dtA_14]) runA_14)).trans
    (goesF_of kA (by simp [dtA_15]) runA_15)).trans
    (goesF_of kA (by simp [dtA_16]) runA_16)).trans
    (goesF_of kA (by simp [dtA_17]) runA_17)).trans
    (goesF_of kA (by simp [dtA_18]) runA_18)).trans
    (goesF_of kA (by simp [dtA_19]) runA_19)).trans
    (goesF_of kA (by simp [dtA_20]) runA_20)).trans
    (goesF_of kA (by simp [dtA_21]) runA_21)).trans
    (goesF_of kA (by simp [dtA_22]) runA_22)).trans
    (goesF_of kA (by simp [dtA_23]) runA_23)).trans
    (goesF_of kA (by simp [dtA_24]) runA_24)).trans
    (goesF_of kA (by simp [dtA_25]) runA_25)).trans
    (goesF_of kA (by simp [dtA_26]) runA_26))
set_option maxRecDepth 100000 in
theorem okA : RunOk fd cfgA bxA stA_0 stA_27 := ⟨kA, iA, by decide +kernel, goA⟩
set_option maxRecDepth 100000 in
def kB : cfgOk cfgB = true := by decide +kernel
set_option maxRecDepth 100000 in
def iB : iniOk fd cfgB bxB stB_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem goB : Goes fd cfgB stB_0 stB_13 :=
  GoesF.goes (((((((((((((goesF_of kB (by simp [dtB_0]) runB_0).trans
    (goesF_of kB (by simp [dtB_1]) runB_1)).trans
    (goesF_of kB (by simp [dtB_2]) runB_2)).trans
    (goesF_of kB (by simp [dtB_3]) runB_3)).trans
    (goesF_of kB (by simp [dtB_4]) runB_4)).trans
    (goesF_of kB (by simp [dtB_5]) runB_5)).trans
    (goesF_of kB (by simp [dtB_6]) runB_6)).trans
    (goesF_of kB (by simp [dtB_7]) runB_7)).trans
    (goesF_of kB (by simp [dtB_8]) runB_8)).trans
    (goesF_of kB (by simp [dtB_9]) runB_9)).trans
    (goesF_of kB (by simp [dtB_10]) runB_10)).trans
    (goesF_of kB (by simp [dtB_11]) runB_11)).trans
    (goesF_of kB (by simp [dtB_12]) runB_12))
set_option maxRecDepth 100000 in
theorem okB : RunOk fd cfgB bxB stB_0 stB_13 := ⟨kB, iB, by decide +kernel, goB⟩
set_option maxRecDepth 100000 in
def f0 : finOk fd cfgA stA_27 ggA (2 ^ 40) bxA.dI = true := by decide +kernel
set_option maxRecDepth 100000 in
def m0 : cmpt cfgA bxA stA_0 ggA (2 ^ 40) = true := by decide +kernel
set_option maxRecDepth 100000 in
def v0 : cov cfgA stA_27 bxA = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ar0 : ArOk fd cfgA stA_27 cfgA bxA stA_0 ggA (2 ^ 40) := ⟨rfl, f0, m0, v0⟩
set_option maxRecDepth 100000 in
def f1 : finOk fd cfgA stA_27 ggA (2 ^ 40) bxB.dI = true := by decide +kernel
set_option maxRecDepth 100000 in
def m1 : cmpt cfgB bxB stB_0 ggA (2 ^ 40) = true := by decide +kernel
set_option maxRecDepth 100000 in
def v1 : cov cfgA stA_27 bxB = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ar1 : ArOk fd cfgA stA_27 cfgB bxB stB_0 ggA (2 ^ 40) := ⟨rfl, f1, m1, v1⟩
set_option maxRecDepth 100000 in
def f2 : finOk fd cfgB stB_13 ggA (2 ^ 40) bxA.dI = true := by decide +kernel
set_option maxRecDepth 100000 in
def m2 : cmpt cfgA bxA stA_0 ggA (2 ^ 40) = true := by decide +kernel
set_option maxRecDepth 100000 in
def v2 : cov cfgB stB_13 bxA = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ar2 : ArOk fd cfgB stB_13 cfgA bxA stA_0 ggA (2 ^ 40) := ⟨rfl, f2, m2, v2⟩
set_option maxRecDepth 100000 in
def f3 : finOk fd cfgB stB_13 ggA (2 ^ 40) bxB.dI = true := by decide +kernel
set_option maxRecDepth 100000 in
def m3 : cmpt cfgB bxB stB_0 ggA (2 ^ 40) = true := by decide +kernel
set_option maxRecDepth 100000 in
def v3 : cov cfgB stB_13 bxB = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ar3 : ArOk fd cfgB stB_13 cfgB bxB stB_0 ggA (2 ^ 40) := ⟨rfl, f3, m3, v3⟩

set_option maxRecDepth 100000 in
theorem fd_ok : FdOk fd := Fd.ok_spec (by decide +kernel)

set_option maxRecDepth 100000 in
theorem chaotic : OMA.S_chem_chaos_no_linear_term.Chaotic (OMA.S_chem_chaos_no_linear_term.field (sysP fd)) := by
  obtain ⟨Φ, C⟩ := exists_CF fd_ok
  obtain ⟨h1, h2, h3⟩ := chaos_data C
  exact ⟨_, Φ, h1, h2, h3, ent2_of C okA okB ar0 ar1 ar2 ar3 rfl (by decide +kernel)⟩
end Chem

set_option maxRecDepth 100000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_chem_chaos_no_linear_term.main) := fun H =>
  H (Chem.sysP Chem.fd) (Chem.sysP_cds (by decide +kernel)) (fun i d hd => by
    have h1 := Chem.sysP_c1 (F := Chem.fd) (by decide +kernel) i d hd
    have h2 := Chem.sysP_deg (F := Chem.fd) i d hd
    omega) Chem.chaotic

